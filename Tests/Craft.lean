import JAM.Model
import JamCrypto.DevKeys

/-!
# Crafting valid blocks for readings sessions (test-only)

Ported from jam-lean-target's `JamTarget/Craft.lean` at commit `15f6305` (Adam's direction: a
reading's vector is a block-import session whenever a block can tell the readings apart, CLAUDE.md
"Every reading gets a vector"). Nothing under `JAM/`, `PVM/` or `JamCrypto/` imports this module;
it only builds inputs, and the expected outputs come from the model's Υ (`Tests/Session.lean`).

Given a state σ, the parent header and a description of the extrinsic, `craftBlock` builds a block
that GP v0.8.1 accepts, signed with the JIP-5 development keys (`JamCrypto.DevKeys`):

* H_P = ℋ(parent), H_R = M_σ(σ), H_X = the extrinsic hash (GP eq. `extrinsichash`);
* H_E and H_W as Safrole gives them for the slot, H_O = [] (no disputes);
* the author: in fallback mode the slot's key γ_S'[H_T mod 𝖤]; in ticket mode the validator whose
  VRF output for the slot's ticket context equals the ticket's identifier; H_I its index in κ';
* H_V ∈ 𝔹̄_{H_A}⟨X_E ⌢ Y(H_S)⟩⟨[]⟩, then H_S ∈ 𝔹̄_{H_A}⟨X_F ⌢ η'_3⟩⟨ℰ_U(H)⟩ (or the ticket
  context) (GP v0.8.1 §6.4, eqs. 6.15–6.17): Y(H_S) depends only on the key and the context, so
  H_V is signed first. The signatures are the Thin VRF of GP v0.8.1 (96 octets O ⌢ R ⌢ s,
  graypaper#593, v0.8.1-A6), in the VRF spec Draft 35 vectors' reading `rd`;
* assurances (§11.2.1, eq. 11.13): a_s over X_A ⌢ ℋ(ℰ(H_P, a_f)) by κ[a_v]'s Ed25519 key;
* guarantees (§11.4, eq. 11.26): each credential over X_G ⌢ ℋ(ℰ(r)) by κ'[v].

`genesis` builds the starting state of a readings session (a test configuration, not the paper's:
GP §4 leaves the genesis state to the chain): the tiny chain's 6 validators are dev keys 0–5 in
ι, κ, λ and γ_P, γ_S is the fallback sequence of their Bandersnatch keys in turn, η is zero and
there are no services. `GenesisEdit`s add services and solicited preimages.
-/

namespace JAM.Tests.Craft

open JAM JamCrypto

/-- The reading of the VRF spec's Draft 35 the crafter signs with (the model's, `JAM.cryptoFor`). -/
def rd : Reading := .vectors

def hex (l : List UInt8) : String :=
  "0x" ++ String.join (l.map fun b =>
    (if b < 16 then "0" else "") ++ String.ofList (Nat.toDigits 16 b.toNat))

def ba (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- What the caller chooses for one block. -/
structure BlockSpec where
  /-- H_T; default τ + 1. -/
  slot : Option Nat := none
  /-- (a_v, a_f) per assurance, in ascending a_v. -/
  assurances : List (Nat × List Bool) := []
  /-- (report, t, validator indices) per guarantee. -/
  guarantees : List (WorkReport × Nat × List Nat) := []
  /-- (s, p) per preimage. -/
  preimages : List (Nat × List UInt8) := []

/-- The development keys of the first `n` validators. -/
def devKeys (n : Nat) : List DevKeys.DevKey := (List.range n).map DevKeys.dev

/-- The dev key whose Ed25519 key is `ed`. -/
def byEd (keys : List DevKeys.DevKey) (ed : List UInt8) : Except String DevKeys.DevKey :=
  match keys.find? (·.ed == ed) with
  | some k => .ok k
  | none => .error s!"no development key for Ed25519 key {hex ed}"

/-- The dev key whose Bandersnatch key is `bs`. -/
def byBs (keys : List DevKeys.DevKey) (bs : List UInt8) : Except String DevKeys.DevKey :=
  match keys.find? (·.bs == bs) with
  | some k => .ok k
  | none => .error s!"no development key for Bandersnatch key {hex bs}"

/-- The message of an Ed25519 credential on a report: X_G ⌢ ℋ(ℰ(r)) (GP v0.8.1 eq. 11.26). -/
def guaranteeMessage (r : WorkReport) : List UInt8 := Xguarantee ++ hashL r.encode

/-- A guarantee of `r` at slot `t`, signed by the given validators of `vals` (κ' or λ'). -/
def signGuarantee (keys : List DevKeys.DevKey) (vals : List ValidatorKey) (r : WorkReport) (t : Nat)
    (who : List Nat) : Except String Guarantee := do
  let cred ← who.mapM fun v => do
    let k ← byEd keys (vals.getD v ValidatorKey.null).ed
    return (v, ba (Ed25519.sign k.edSeed (guaranteeMessage r)))
  return { report := r, slot := t, credential := cred }

/-- Build a block on `parent` (whose posterior state is σ). -/
def craftBlock (p : Params) (c : Crypto) (keys : List DevKeys.DevKey) (parent : Header) (σ : State)
    (spec : BlockSpec) : Except String Block := do
  let slot := spec.slot.getD (σ.tau + 1)
  let parentHash := parent.hash
  -- Safrole for the slot. Its γ_S', κ', η'_3 and markers do not depend on the block's entropy
  -- contribution, so a placeholder is used here; Υ recomputes them with the real one.
  let sIn : SafroleInput :=
    { slot, entropy := List.replicate 32 0, tickets := [], offenders := σ.disputes.offenders.toList }
  let (saf', sOut) ← match safrole p c σ.safrole sIn with
    | .ok x => pure x
    | .error e => throw s!"safrole: {reprStr e}"
  let eta3 := saf'.eta.getD 3 []
  -- The author and its seal context.
  let (author, sealCtx) ← match saf'.sealKeys with
    | .keys ks =>
      let bs := ks.getD (slot % p.epochLen) []
      pure (← byBs keys bs, Xfallback ++ eta3)
    | .tickets ts =>
      let some tk := ts[slot % p.epochLen]? | throw "no ticket for the slot"
      let ctx := ticketContext eta3 tk.attempt
      match keys.find? (fun k => Bandersnatch.Thin.signOutput k.bsSecret ctx rd == some tk.id.toList) with
      | some k => pure (k, ctx)
      | none => throw "the slot's ticket belongs to no development key"
  let some authorIndex := saf'.active.findIdx? (·.bs == author.bs)
    | throw "the author is not in κ'"
  let some yS := Bandersnatch.Thin.signOutput author.bsSecret sealCtx rd | throw "hash-to-curve failed"
  let some vrfSig := Bandersnatch.Thin.sign author.bsSecret (Xentropy ++ yS) [] rd
    | throw "hash-to-curve failed"
  -- The extrinsic.
  let assurances ← spec.assurances.mapM fun (v, bits) => do
    let k ← byEd keys (σ.active.getD v ValidatorKey.null).ed
    return ({ bitfield := bits, assurer := v,
              signature := ba (Ed25519.sign k.edSeed (assuranceMessage (ba parentHash) bits)) } : Assurance)
  let guarantees ← spec.guarantees.mapM fun (r, t, who) => signGuarantee keys saf'.active r t who
  let X : Extrinsic :=
    { tickets := [], disputes := { verdicts := [], culprits := [], faults := [] },
      preimages := spec.preimages.map fun (s, d) => { requester := s, blob := ba d },
      assurances, guarantees }
  let H0 : Header :=
    { parent := ba parentHash, priorStateRoot := ba σ.root, extrinsicHash := ba X.hash, slot,
      epochMark := sOut.epochMark, winnersMark := sOut.ticketsMark, offendersMark := [],
      authorIndex, vrfSig := ba vrfSig, sealSig := ByteArray.empty }
  let some sealSig := Bandersnatch.Thin.sign author.bsSecret sealCtx H0.encodeUnsigned rd
    | throw "hash-to-curve failed"
  return { header := { H0 with sealSig := ba sealSig }, extrinsic := X }

/-! ## The genesis of a readings session -/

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

end JAM.Tests.Craft
