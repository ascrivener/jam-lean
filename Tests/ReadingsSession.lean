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
```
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

/-- Parse a description into genesis edits and block specs. -/
def parseSpec (text : String) : Except String (List GenesisEdit × List BlockSpec) := do
  let mut edits : List GenesisEdit := []
  let mut specs : List BlockSpec := []
  for raw in text.splitOn "\n" do
    let line := ((raw.splitOn "#").headD "").trimAscii.toString
    if line.isEmpty then continue
    let ws := (line.splitOn " ").filter (· ≠ "")
    let upd (f : BlockSpec → Except String BlockSpec) : Except String (List BlockSpec) := do
      match specs.getLast? with
      | none => throw s!"'{line}' before any 'block'"
      | some b => return specs.dropLast ++ [← f b]
    match ws with
    | ["service", s, h, b] => edits := edits ++ [.service (← num s) (← unhex h) (← num b)]
    | ["solicit", s, d] => edits := edits ++ [.solicit (← num s) (← unhex d)]
    | ["block"] => specs := specs ++ [({} : BlockSpec)]
    | ["slot", n] => let n ← num n; specs ← upd fun b => pure { b with slot := some n }
    | ["assure", v, bits] =>
      let v ← num v
      specs ← upd fun b => pure { b with assurances := b.assurances ++ [(v, bits.toList.map (· == '1'))] }
    | ["preimage", s, d] =>
      let s ← num s; let d ← unhex d
      specs ← upd fun b => pure { b with preimages := b.preimages ++ [(s, d)] }
    | _ => throw s!"cannot parse '{line}'"
  return (edits, specs)

/-- The tiny chain of the readings sessions, with 6 validators (3 per core). -/
def params : Params := Params.tiny

/-! ## The two commands -/

/-- `gen SEED OUT`: the genesis, its edits, then the crafted blocks, imported by the target's
    session handler; writes the session and `messages.txt` (one line per answer). -/
def gen (seed out : String) : IO UInt32 := do
  let (edits, specs) ← match parseSpec (← IO.FS.readFile seed) with
    | .ok x => pure x
    | .error e => IO.eprintln s!"{seed}: {e}"; return 1
  let s0 ← newSession params
  let σ0 ← match edits.foldlM GenesisEdit.apply (genesis params s0.crypto (validatorsOf params)) with
    | .ok σ => pure σ
    | .error e => IO.eprintln s!"{seed}: {e}"; return 1
  let r ← CraftCli.craftSession s0 genesisHeader σ0 specs out
  if !r.sigsOk then IO.eprintln s!"{seed}: a crafted signature does not verify"; return 1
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
