import JamTarget.CraftCli
import JamTarget.Replay

/-!
# Ping-pong accumulation: cost per round (measurement)

A service in χ_z whose accumulate code reads its gas left (`gas`, Ω_G) and makes a deferred
transfer (Ω_T, o ≠ 0) of (gas left − M) to itself, then halts. Each round of Δ_+ (GP v0.8.1 eq.
`accseq`) then hands the gas on to the next round, burning only about C_T plus a few instructions,
so a block runs about χ_z[s] / (burn per round) rounds.

`pingpong time GAS…`  imports, for each GAS, one block on a genesis with χ_z = {1 ↦ GAS}, and
                      prints the rounds (T(1) in π'_S) and the import time; then the same with a
                      service that burns all its gas in a loop, for time per gas.
`pingpong gen GAS OUT` writes the session (genesis with χ_z = {1 ↦ GAS}, one block).

Tiny chain, full crypto (`newSession Params.tiny`), as the readings sessions.
-/

namespace JAM.Tests.PingPong

open JAM JamCrypto JamTarget JamTarget.Craft

def validatorKey (k : DevKeys.DevKey) : ValidatorKey :=
  k.bs ++ k.ed ++ List.replicate 144 0 ++ List.replicate 128 0

def genesisHeader : Header :=
  { parent := ba (List.replicate 32 0), priorStateRoot := ba (List.replicate 32 0),
    extrinsicHash := ba (List.replicate 32 0), slot := 0, epochMark := none, winnersMark := none,
    offendersMark := [], authorIndex := 0, vrfSig := ba (List.replicate 96 0),
    sealSig := ba (List.replicate 96 0) }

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

/-- E_n(x), little-endian. -/
def le (n x : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (x / 256 ^ i % 256)

/-- deblob encoding (GP v0.8.1 eq. `deblob`) of code `c` with instruction starts `starts`, no jump
    table. Lengths < 128, so E(x) is one octet. -/
def pvmBlob (c : List UInt8) (starts : List Nat) : List UInt8 :=
  let enc (x : Nat) : List UInt8 :=
    if x < 128 then [UInt8.ofNat x] else [UInt8.ofNat (128 + x / 256), UInt8.ofNat (x % 256)]
  let k := (List.range ((c.length + 7) / 8)).map fun i =>
    UInt8.ofNat (((List.range 8).filter fun j => starts.contains (8 * i + j)).foldl (fun a j => a + 2 ^ j) 0)
  [0, 0] ++ enc c.length ++ c ++ k

/-- A standard program (GP v0.8.1 eq. `jamblobformat`): no metadata, 128 zero octets of RO data
    (the memo, at 𝖹_Z = 0x10000), no RW data, no heap, no stack. -/
def jamBlob (c : List UInt8) (starts : List Nat) (ro : Nat := 128) : List UInt8 :=
  let o := List.replicate ro (0 : UInt8)
  let w := List.replicate 32 (0 : UInt8)
  let p := pvmBlob c starts
  [0] ++ le 3 o.length ++ le 3 w.length ++ le 2 0 ++ le 3 0 ++ o ++ w ++ le 4 p.length ++ p

/-- Ping-pong code, accumulate entry at ı = 5 (ı = 0 … 4 trap):
    5  ecalli 0                 φ7 ← gas left (Ω_G)
    6  add_imm_64 φ11, φ7, −M   l = gas left − M
    10 load_imm φ7, −1          s = x_s
    13 load_imm φ8, −1          d = x_s
    16 load_imm φ12, 0x10000    o = the memo (RO data); mode φ9 = amount φ10 = 0 from Y
    21 ecalli 22                Ω_T
    23 jump_ind φ0, 0           halt -/
def pingCode (M : Nat) (yieldOut : Bool := false) : List UInt8 × List Nat :=
  let m := le 2 (2 ^ 16 - M)
  if yieldOut then
    -- after Ω_T: 23 store_u64 [0x30000] ← φ11; 28 load_imm φ7, 0x30000; 33 load_imm φ8, 32;
    -- 36 jump_ind φ0: output the 32 octets at the RW section, so the round yields l (distinct
    -- every round).
    ([0, 0, 0, 0, 0, 10, 149, 0x7B] ++ m ++ [51, 7, 0xFF, 51, 8, 0xFF, 51, 12, 0, 0, 1, 10, 22,
      62, 11, 0, 0, 3, 51, 7, 0, 0, 3, 51, 8, 32, 50, 0],
     [0, 1, 2, 3, 4, 5, 6, 10, 13, 16, 21, 23, 28, 33, 36])
  else
  ([0, 0, 0, 0, 0, 10, 149, 0x7B] ++ m ++ [51, 7, 0xFF, 51, 8, 0xFF, 51, 12, 0, 0, 1, 10, 22, 50, 0],
   [0, 1, 2, 3, 4, 5, 6, 10, 13, 16, 21, 23])

/-- Ping-pong code padded with `pad` trap instructions after the halt (code size |c| grows). -/
def padded (pad : Nat) (code : List UInt8 × List Nat) : List UInt8 × List Nat :=
  (code.1 ++ List.replicate pad 0, code.2 ++ (List.range pad).map (code.1.length + ·))

/-- Burn loop: 5 add_imm_64 φ2, φ2, 1; 8 jump 5 (until out of gas). -/
def burnCode : List UInt8 × List Nat :=
  ([0, 0, 0, 0, 0, 149, 0x22, 1, 40, 0xFD], [0, 1, 2, 3, 4, 5, 8])

def withService (σ : State) (code : List UInt8 × List Nat) (gas : Nat) (ro : Nat := 128) : State :=
  let blob := jamBlob code.1 code.2 ro
  let h := hashL blob
  let a : ServiceAccount := { codeHash := h, balance := 10 ^ 12, minAccGas := 0, minMemoGas := 0,
                              preimages := (∅ : Std.ExtTreeMap _ _).insert h blob }
  { σ with accounts := σ.accounts.insert 1 a,
           alwaysAcc := if gas = 0 then ∅ else (∅ : Std.ExtTreeMap Nat Nat).insert 1 gas }

def params : Params := Params.tiny

/-- Import one empty block on genesis σ0; returns (ms, response ok, (N, T, G) of service 1). -/
def importOne (s0 : Session) (σ0 : State) : IO (Float × Bool × (Nat × Nat × Nat)) := do
  let (s1, r1, l1) := s0.handle (.initialize genesisHeader σ0.serializeList [])
  let some _ := r1 | throw (IO.userError s!"Initialize refused: {l1}")
  let σ := (s1.entries.head?.map (·.state)).getD σ0
  let b ← match craftBlock params s1.crypto (devKeys σ0.active.length) genesisHeader σ {} with
    | .ok b => pure b
    | .error e => throw (IO.userError e)
  let t0 ← IO.monoNanosNow
  let (s2, r, _) ← IO.lazyPure fun _ => s1.handle (.importBlock b)
  let ok := match r with | some (.stateRoot _) => true | _ => false
  let t1 ← IO.monoNanosNow
  let σ' := ((s2.entries.find? (·.hash == b.header.hash)).map (·.state)).getD σ
  let st := ((σ'.serviceStats.get? 1).map (·.accumulation)).getD (0, 0, 0)
  return ((t1 - t0).toFloat / 1e6, ok, st)

/-- |θ'| after importing one block on σ0. -/
def lastOut (σ0 : State) : IO Nat := do
  let s0 ← newSession params
  let (s1, _, _) := s0.handle (.initialize genesisHeader σ0.serializeList [])
  let σ := (s1.entries.head?.map (·.state)).getD σ0
  let b ← match craftBlock params s1.crypto (devKeys σ0.active.length) genesisHeader σ {} with
    | .ok b => pure b
    | .error e => throw (IO.userError e)
  let (s2, _, _) := s1.handle (.importBlock b)
  let σ' := ((s2.entries.find? (·.hash == b.header.hash)).map (·.state)).getD σ
  return σ'.lastAccOut.length

def time (gases : List Nat) (M : Nat) : IO Unit := do
  let s0 ← newSession params
  let g0 := genesis params s0.crypto (validatorsOf params)
  let (tE, okE, _) ← importOne s0 g0
  IO.println s!"empty block (no service): {tE} ms ok={okE}"
  let (tN, okN, _) ← importOne s0 (withService g0 (pingCode M) 0)
  IO.println s!"empty block (service, not in χ_z): {tN} ms ok={okN}"
  for g in gases do
    let (t, ok, (n, x, gu)) ← importOne s0 (withService g0 (pingCode M) g)
    IO.println s!"ping  χ_z={g} M={M}: {t} ms ok={ok} N={n} T(rounds-1)={x} G={gu} ms/round={t / (x + 1).toFloat}"
    let (tb, okb, (_, _, gb)) ← importOne s0 (withService g0 burnCode g)
    IO.println s!"burn  χ_z={g}: {tb} ms ok={okb} G={gb} ns/gas={tb * 1e6 / gb.toFloat}"
    (← IO.getStdout).flush

/-- Variants at a fixed χ_z: RO data size, code padding, yield. -/
def variantState (g0 : State) (name : String) (gas M : Nat) : State :=
  match name with
  | "ro=64KiB" => withService g0 (pingCode M) gas (2 ^ 16)
  | "ro=1MiB" => withService g0 (pingCode M) gas (2 ^ 20)
  | "code+16000traps" => withService g0 (padded 16000 (pingCode M)) gas
  | "yield" => withService g0 (pingCode M true) gas
  | _ => withService g0 (pingCode M) gas

/-- One named variant. Small `gas` keeps the round count low so a per-round blow-up shows up
    without a long run. -/
def variant (name : String) (gas M : Nat) : IO Unit := do
  let s0 ← newSession params
  let g0 := genesis params s0.crypto (validatorsOf params)
  let σ := variantState g0 name gas M
  let (t, ok, (_, x, _)) ← importOne s0 σ
  IO.println s!"{name}: {t} ms ok={ok} rounds={x + 1} ms/round={t / (x + 1).toFloat} |θ'|={(← lastOut σ)}"

/-- The genesis of mode `mode`: `burn` (the same-gas control: one service burns χ_z in one
    round) or any `variantState` name (`base` is the plain ping-pong). -/
def modeState (g0 : State) (mode : String) (gas M : Nat) : State :=
  if mode == "burn" then withService g0 burnCode gas else variantState g0 mode gas M

/-- `gen MODE GAS M OUT`: write a fuzzer session (genesis with χ_z = {1 ↦ GAS}, one block). Prints
    the rounds (T(1) + 1), the gas G, and the post-state root the session records. -/
def gen (mode : String) (gas M : Nat) (out : String) : IO UInt32 := do
  let s0 ← newSession params
  let σ0 := modeState (genesis params s0.crypto (validatorsOf params)) mode gas M
  let r ← CraftCli.craftSession s0 genesisHeader σ0 [{}] out
  let (n, x, g) := ((r.post.serviceStats.get? 1).map (·.accumulation)).getD (0, 0, 0)
  let root := match r.steps.getLast? with
    | some (_, .stateRoot rt) => hex rt
    | some (_, resp) => s!"not-a-root {hex (resp.encode.take 1)}"
    | none => "none"
  IO.println s!"{mode} χ_z={gas} M={M} sigsOk={r.sigsOk} N={n} rounds={x + 1} G={g} root={root}"
  return if r.sigsOk then 0 else 1

end JAM.Tests.PingPong

def main (args : List String) : IO UInt32 :=
  match args with
  | "time" :: m :: gs => do
    JAM.Tests.PingPong.time (gs.filterMap String.toNat?) m.toNat!; return 0
  | ["variant", name, m, g] => do JAM.Tests.PingPong.variant name g.toNat! m.toNat!; return 0
  | ["gen", mode, g, m, out] => JAM.Tests.PingPong.gen mode g.toNat! m.toNat! out
  | _ => do
    IO.eprintln "usage: pingpong time M GAS… | pingpong variant NAME M GAS | pingpong gen MODE GAS M OUT"
    return 2
