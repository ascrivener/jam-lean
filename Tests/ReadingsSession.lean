import JamTarget.CraftCli
import JamTarget.Replay

/-!
# Readings block-import sessions (test-only)

`readingssession gen SEED OUTDIR` writes a readings session from a description, and
`readingssession test [DIR …]` replays every session under each DIR (default
`vectors/readings/session`) and checks each answer against the recorded one.

The crafting, the session format and the replay are the fuzzer target's own
(`JamTarget.Craft.craftBlock`, `JamTarget.CraftCli.craftSession`, `JamTarget.replaySessionWith`,
all through `JamTarget.Session.handle`, i.e. the model's Υ). This file adds only what the readings
need on top: a genesis of dev-key validators built from nothing (the crafter's own front end starts
from a recorded Initialize), edits to it, and descriptions with their data inline in hex.

The expected answers come from the model. Both commands use the tiny chain and the full crypto
(`JamTarget.newSession Params.tiny`: v0.8.1's, ring domain for 6 validators).

The description, one directive per line, `#` comments:

```
service S CODEHASH BALANCE   genesis: a service account
solicit S DATA               genesis: service S solicits the preimage DATA
block                        start a block (on top of the previous accepted one)
slot N                       H_T (default τ + 1)
assure V BITS                an assurance by validator V, BITS one 0/1 per core
preimage S DATA              a preimage for service S
guarantee C S N [FORGE]      a guarantee of a report on core C for service S (see `GuaranteeDir`)
```

A `guarantee` is resolved against the chain crafted so far, so the description stays free of
hashes: the generator first crafts and imports the blocks one by one through the session handler
(`resolve`), then hands the resolved block specs to `craftSession`, which crafts the same blocks
again and writes the session (`gen` checks that the header hashes agree).
-/

namespace JAM.Tests.ReadingsSession

open JAM JamCrypto JamTarget JamTarget.Craft

/-! ## The dev-key genesis -/

/-- A validator key k = k_b ⌢ k_e ⌢ k_l ⌢ k_m (GP §6.3, eq. 6.8) of a dev key, with zero BLS key
    and metadata (neither is read by block import). -/
def validatorKey (k : DevKeys.DevKey) : ValidatorKey :=
  k.bs ++ k.ed ++ List.replicate 144 0 ++ List.replicate 128 0

/-- A change to the genesis state. -/
inductive GenesisEdit where
  /-- A service account `s` with code hash `h` and balance `b`. -/
  | service (s : Nat) (h : List UInt8) (b : Nat)
  /-- Service `s` solicits the preimage `d`: l[(ℋ(d), |d|)] = [] (GP §9.2, §12.4); `requestSet`
      counts it in a_i and a_o (GP eq. `deposits`). -/
  | solicit (s : Nat) (d : List UInt8)

def GenesisEdit.apply (σ : State) : GenesisEdit → Except String State
  | .service s h b =>
    let a : ServiceAccount := { codeHash := h, balance := b, minAccGas := 0, minMemoGas := 0 }
    .ok { σ with accounts := σ.accounts.insert s a }
  | .solicit s d =>
    match σ.accounts.get? s with
    | none => .error s!"solicit: no service {s}"
    | some a =>
      .ok { σ with accounts := σ.accounts.insert s (a.requestSet (hashL d) d.length []) }

/-- The genesis header: slot 0, zero hashes, no markers, zero signatures (96 octets each, so that
    the Initialize message decodes). -/
def genesisHeader : Header :=
  { parent := ba (List.replicate 32 0), priorStateRoot := ba (List.replicate 32 0),
    extrinsicHash := ba (List.replicate 32 0), slot := 0, epochMark := none, winnersMark := none,
    offendersMark := [], authorIndex := 0, vrfSig := ba (List.replicate 96 0),
    sealSig := ba (List.replicate 96 0) }

/-- The genesis state for `n` validators (dev keys 0 … n−1), with γ_Z from `c`. -/
def genesis (p : Params) (c : Crypto) (n : Nat) : State :=
  let vks := (devKeys n).map validatorKey
  let C := p.coreCount
  let E := p.epochLen
  let z := List.replicate 32 (0 : UInt8)
  { authPools := List.replicate C [], authQueue := List.replicate C (List.replicate p.authQueueSize z),
    recent := default, lastAccOut := [], pending := vks,
    ringRoot := c.bsRingRoot (vks.map ValidatorKey.bs),
    sealKeys := .keys ((List.range E).map fun i => (vks.getD (i % n) ValidatorKey.null).bs),
    accumulator := [], accounts := ∅, eta := List.replicate 4 z, staging := vks, active := vks,
    prev := vks, avail := List.replicate C none, tau := 0, manager := 0,
    assigners := List.replicate C 0, delegator := 0, registrar := 0, alwaysAcc := ∅,
    disputes := {}, valStats := List.replicate n default, valStatsLast := List.replicate n default,
    coreStats := List.replicate C default, serviceStats := ∅, ready := List.replicate E [],
    accumulated := List.replicate E ∅ }

/-! ## Descriptions -/

def unhex (s : String) : Except String (List UInt8) := do
  let s := if s.startsWith "0x" then (s.drop 2).toString else s
  let cs := s.toList
  if cs.length % 2 != 0 then throw s!"odd hex length: {s}"
  let dig (c : Char) : Except String Nat :=
    if c.isDigit then pure (c.toNat - '0'.toNat)
    else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then pure (c.toLower.toNat - 'a'.toNat + 10)
    else throw s!"bad hex digit {c}"
  let rec go : List Char → Except String (List UInt8)
    | a :: b :: rest => do return UInt8.ofNat (16 * (← dig a) + (← dig b)) :: (← go rest)
    | _ => pure []
  go cs

def num (w : String) : Except String Nat :=
  match w.toNat? with | some n => .ok n | none => .error s!"not a number: {w}"

/-- `guarantee C S N [FORGE]`: a work report on core `C` with one digest for service `S` (its code
    hash as in δ, accumulate gas 0, result ok([])), guaranteed at the block's slot by the
    validators M assigns to `C` (GP §11.3), signed with their dev keys. Its context (GP §11.1.1):
    the anchor is the parent block, with x_s = the block's H_R and x_b, x_t from its β_H entry;
    the lookup anchor is the `N`-th crafted block (1-based) h, with x_l = ℋ(h), x_t = h_T and
    x_lookupanchorpoststate = the state root after h, i.e. h'_R of its child h' (GP v0.8.1
    eq. 11.38). `FORGE` breaks the lookup anchor alone:
    * `forge-hash`: x_l is the hash of no header (x_t and the state root unchanged);
    * `forge-root`: x_lookupanchorpoststate is h's own prior state root h_R instead of h'_R. -/
structure GuaranteeDir where
  core : Nat
  service : Nat
  lookupBlock : Nat
  forge : Option String := none

/-- A crafted block's description: its spec and the guarantees still to resolve. -/
abbrev BlockDesc := BlockSpec × List GuaranteeDir

/-- Parse a description into genesis edits and block specs. -/
def parseSpec (text : String) : Except String (List GenesisEdit × List BlockDesc) := do
  let mut edits : List GenesisEdit := []
  let mut specs : List BlockDesc := []
  for raw in text.splitOn "\n" do
    let line := ((raw.splitOn "#").headD "").trimAscii.toString
    if line.isEmpty then continue
    let ws := (line.splitOn " ").filter (· ≠ "")
    let upd (f : BlockDesc → Except String BlockDesc) : Except String (List BlockDesc) := do
      match specs.getLast? with
      | none => throw s!"'{line}' before any 'block'"
      | some b => return specs.dropLast ++ [← f b]
    match ws with
    | ["service", s, h, b] => edits := edits ++ [.service (← num s) (← unhex h) (← num b)]
    | ["solicit", s, d] => edits := edits ++ [.solicit (← num s) (← unhex d)]
    | ["block"] => specs := specs ++ [(({} : BlockSpec), [])]
    | ["slot", n] => let n ← num n; specs ← upd fun (b, g) => pure ({ b with slot := some n }, g)
    | ["assure", v, bits] =>
      let v ← num v
      specs ← upd fun (b, g) =>
        pure ({ b with assurances := b.assurances ++ [(v, bits.toList.map (· == '1'))] }, g)
    | ["preimage", s, d] =>
      let s ← num s; let d ← unhex d
      specs ← upd fun (b, g) => pure ({ b with preimages := b.preimages ++ [(s, d)] }, g)
    | "guarantee" :: c :: sv :: n :: rest =>
      let forge ← match rest with
        | [] => pure none
        | [f] => if f == "forge-hash" || f == "forge-root" then pure (some f)
                 else throw s!"unknown guarantee option {f}"
        | _ => throw s!"cannot parse '{line}'"
      let d : GuaranteeDir := { core := ← num c, service := ← num sv, lookupBlock := ← num n, forge }
      specs ← upd fun (b, g) => pure (b, g ++ [d])
    | _ => throw s!"cannot parse '{line}'"
  return (edits, specs)

/-- The tiny chain of the readings sessions, with 6 validators (3 per core). -/
def params : Params := Params.tiny

/-! ## Resolving guarantees -/

/-- The report and guarantors of `d` in a block with spec `spec` on `parent` (posterior state σ),
    given the crafted blocks so far as (header, posterior state), oldest first. -/
def resolveGuarantee (p : Params) (c : Crypto) (parent : Header) (σ : State)
    (done : List (Header × State)) (spec : BlockSpec) (d : GuaranteeDir) :
    Except String (WorkReport × Nat × List Nat) := do
  let slot := spec.slot.getD (σ.tau + 1)
  -- κ', λ', η'_2, η'_3 for the slot (they do not depend on the block's entropy contribution).
  let sIn : SafroleInput :=
    { slot, entropy := List.replicate 32 0, tickets := [], offenders := σ.disputes.offenders.toList }
  let (saf', _) ← match safrole p c σ.safrole sIn with
    | .ok x => pure x
    | .error e => throw s!"safrole: {reprStr e}"
  let rIn : ReportsInput :=
    { slot, activeEd := saf'.active.map ValidatorKey.ed, previousEd := saf'.prev.map ValidatorKey.ed,
      entropy2 := ba (saf'.eta.getD 2 []), entropy3 := ba (saf'.eta.getD 3 []),
      offenders := σ.disputes.offenders, recent := [], authPools := [], known := ∅,
      lookupAnchorKnown := fun _ => true }
  let m := assignments p rIn
  let who := ((List.range m.cores.length).filter (m.cores.getD · 0 == d.core)).take 3
  -- The anchor: the parent, as β_H records it.
  let some y := σ.recent.history.getLast? | throw "guarantee: no block to anchor on"
  unless y.headerHash == parent.hash do throw "guarantee: β_H's last entry is not the parent"
  -- The lookup anchor: the N-th crafted block and the state root after it.
  if d.lookupBlock == 0 then throw "guarantee: blocks are numbered from 1"
  let some (h, σh) := done[d.lookupBlock - 1]? | throw s!"guarantee: no block {d.lookupBlock}"
  let lookupHash := if d.forge == some "forge-hash"
    then hashL "jam-lean readings: the hash of no header".toUTF8.toList else h.hash
  let lookupRoot := if d.forge == some "forge-root" then h.priorStateRoot.toList else σh.root
  let some a := σ.accounts.get? d.service | throw s!"guarantee: no service {d.service}"
  let ctx : RefineContext :=
    { anchorHash := ba parent.hash, anchorSlot := y.slot, anchorStateRoot := ba σ.root,
      anchorAccOutLog := ba y.accRoot, lookupAnchorHash := ba lookupHash,
      lookupAnchorSlot := h.slot, lookupAnchorStateRoot := ba lookupRoot }
  let r : WorkReport :=
    { spec := { packageHash := ba (hashL s!"jam-lean readings package, slot {slot}, core {d.core}".toUTF8.toList),
                bundleLength := 0, erasureRoot := ba (List.replicate 32 0),
                erasureShards := saf'.active.length, segmentRoot := ba (List.replicate 32 0),
                segmentCount := 0 },
      context := ctx, core := d.core,
      authorizerHash := ba ((σ.authPools.getD d.core []).headD (List.replicate 32 0)),
      authTrace := ByteArray.empty,
      digests := [{ service := d.service, codeHash := ba a.codeHash, payloadHash := ba (hashL []),
                    gasLimit := 0, result := .ok ByteArray.empty, gasUsed := 0,
                    importCount := 0, extrinsicCount := 0, extrinsicSize := 0, exportCount := 0 }],
      authGasUsed := 0 }
  return (r, slot, who)

/-- Craft and import the blocks one by one through the session handler, resolving each block's
    guarantees against the blocks accepted before it. A rejected block leaves the chain as it was
    (as `craftSession` does). Returns the resolved specs and each block's header hash. -/
def resolve (s0 : Session) (genesis : Header) (σ0 : State) (descs : List BlockDesc) :
    IO (List BlockSpec × List (List UInt8)) := do
  let p := s0.params
  let keys := devKeys σ0.active.length
  let (s1, r1, log1) := s0.handle (.initialize genesis σ0.serializeList [])
  let some _ := r1 | throw (IO.userError s!"Initialize refused: {log1}")
  let mut s := s1
  let mut parent := genesis
  let mut σ := (s1.entries.head?.map (·.state)).getD σ0
  let mut done : List (Header × State) := []
  let mut specs := []
  let mut hashes := []
  for (spec, gs) in descs do
    let extra ← match gs.mapM (resolveGuarantee p s.crypto parent σ done spec) with
      | .ok x => pure x
      | .error e => throw (IO.userError e)
    let spec := { spec with guarantees := spec.guarantees ++ extra }
    let b ← match craftBlock p s.crypto keys parent σ spec with
      | .ok b => pure b
      | .error e => throw (IO.userError e)
    let (s', r, _) := s.handle (.importBlock b)
    specs := specs ++ [spec]
    hashes := hashes ++ [b.header.hash]
    if let some (.stateRoot _) := r then
      s := s'
      parent := b.header
      σ := ((s'.entries.find? (·.hash == b.header.hash)).map (·.state)).getD σ
      done := done ++ [(b.header, σ)]
  return (specs, hashes)

/-! ## The two commands -/

/-- `gen SEED OUT`: the genesis, its edits, then the crafted blocks, imported by the target's
    session handler; writes the session and `messages.txt` (one line per answer). -/
def gen (seed out : String) : IO UInt32 := do
  let (edits, descs) ← match parseSpec (← IO.FS.readFile seed) with
    | .ok x => pure x
    | .error e => IO.eprintln s!"{seed}: {e}"; return 1
  let s0 ← newSession params
  let σ0 ← match edits.foldlM GenesisEdit.apply (genesis params s0.crypto (validatorsOf params)) with
    | .ok σ => pure σ
    | .error e => IO.eprintln s!"{seed}: {e}"; return 1
  let (specs, hashes) ← resolve s0 genesisHeader σ0 descs
  let r ← CraftCli.craftSession s0 genesisHeader σ0 specs out
  if !r.sigsOk then IO.eprintln s!"{seed}: a crafted signature does not verify"; return 1
  if r.steps.map (·.1) != hashes then
    IO.eprintln s!"{seed}: craftSession crafted other blocks than the resolution pass"; return 1
  let line (i : Nat) (b : Block) (resp : Response) : String :=
    match resp with
    | .stateRoot root => s!"{i + 2} import_block (slot {b.header.slot}): state_root {hex root}"
    | .error e => s!"{i + 2} import_block (slot {b.header.slot}): error {e}"
    | _ => s!"{i + 2} import_block (slot {b.header.slot}): {hex (resp.encode.take 1)}"
  let lines := s!"1 initialize: state_root {hex σ0.root}" ::
    ((r.blocks.zip (r.steps.map (·.2))).zipIdx.map fun ((b, resp), i) => line i b resp)
  IO.FS.writeFile (System.FilePath.mk out / "messages.txt") (String.intercalate "\n" lines ++ "\n")
  IO.println s!"wrote {out} ({specs.length} blocks)"
  return 0

/-- `test [DIR …]`: replay every session directory under each DIR. -/
def test (roots : List String) : IO UInt32 := do
  let roots := if roots.isEmpty then ["vectors/readings/session"] else roots
  let s0 ← newSession params
  let mut total := 0
  let mut failed := 0
  for root in roots do
    let dirs := (← System.FilePath.readDir root).toList
    for d in dirs.mergeSort (·.fileName ≤ ·.fileName) do
      if !(← d.path.isDir) then continue
      total := total + 1
      let r ← replaySessionWith params s0 d.path
      if r.bad == 0 then IO.println s!"ok   {d.path} ({r.ok} answers)"
      else
        failed := failed + 1
        IO.println s!"FAIL {d.path}"
        for l in r.lines do IO.println s!"     {l}"
  IO.println s!"readingssession test: {total - failed} of {total} sessions pass"
  return if failed == 0 then 0 else 1

end JAM.Tests.ReadingsSession

def main (args : List String) : IO UInt32 :=
  match args with
  | ["gen", seed, out] => JAM.Tests.ReadingsSession.gen seed out
  | "test" :: dirs => JAM.Tests.ReadingsSession.test dirs
  | _ => do IO.eprintln "usage: readingssession gen SEED OUTDIR | readingssession test [DIR …]"; return 2
