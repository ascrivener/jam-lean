import Lean.Data.Json
import JamTarget.Replay

/-! # Block import, stage by stage (`blockviz`, `docs/blockviz.md`)

The exporter for the "One block through the Gray Paper" page. For one block it writes JSON: the
stages of `JAM.importBlockWith` in the order its body runs them, with what each stage computed and
the state entries it changed, the final state root, and for a rejected block the stage and the
error. Its inputs:

* `blockviz [OPTIONS] TRACE.bin`: a trace step ℰ(pre-state, block, post-state) (the fuzz-reports
  trace format of `vectors/readings/trace`); the headers of `genesis.bin` and the earlier steps in
  the same directory are the chain's ancestors;
* `blockviz [OPTIONS] --session DIR --step N`: request N of a fuzzer session directory, replayed
  through the target's session handler;
* `blockviz --examples OUTDIR [SESSIONS]`: the four committed examples (`docs/blockviz/`), from the
  official GP v0.8.1 fuzzer sessions (jam-fuzzing `fuzz-proto/examples/0.8.1`, pinned by
  `target/scripts/fetch-jam-fuzzing.sh`).

`stagedImport` repeats `JAM.importBlockWith`'s body step by step, calling the same section
functions with the same arguments, and keeps the intermediate states. It is not trusted: for every
exported block the exporter also runs `JAM.importBlockWith` itself and checks that the result is the
same (the same posterior state root and serialized state, or the same error); a mismatch is fatal.
Υ's answer is compared with the one the input recorded (the session's response, or the trace step's
post-state root) and the comparison is reported in the output's `recorded` field. Only the examples
require agreement.

When the block is imported and accumulation runs a service, it also writes a PVM step trace of one
accumulate invocation (Ψ_A of the first service accumulated in the first round), run by
`traceRun`, a copy of `PVM.psiHFuel` and `PVM.runFuel` that records each step. The traced run's gas
used and output are checked against `JAM.accOne` and `PVM.psiM` on the same arguments (fatal).

Nothing in `JAM/`, `PVM/` or `JamCrypto/` imports this.
-/

namespace BlockViz

open Lean (Json)
open JAM JamTarget

/-! ## JSON helpers -/

def hx (l : List UInt8) : String := JamTarget.hex l
def hxB (b : ByteArray) : String := hx b.toList

/-- Hex of at most `n` octets, with the length. -/
def bytesJ (l : List UInt8) (n : Nat := 48) : Json :=
  Json.mkObj [("hex", Json.str (hx (l.take n))), ("len", Json.num l.length),
    ("truncated", Json.bool (l.length > n))]

def str (s : String) : Json := Json.str s
def num (n : Nat) : Json := Json.num n
def arr (l : List Json) : Json := Json.arr l.toArray
def obj (l : List (String × Json)) : Json := Json.mkObj l

/-! ## State entries, labelled -/

def componentNames : List String :=
  ["α authorizer pools", "φ authorizer queues", "β recent history", "γ Safrole state",
   "ψ judgments", "η entropy", "ι staging validators", "κ active validators",
   "λ previous validators", "ρ pending reports", "τ timeslot", "χ privileges",
   "π statistics", "ω ready queue", "ξ accumulated", "θ last accumulation outputs"]

/-- T(σ) with a label for each key: C(1)…C(16) by name, and for each service its info, its storage
    or request items and its preimages. -/
def labelled (s : State) : List (String × List UInt8 × List UInt8) :=
  let comps := (componentNames.zip (List.range 16)).map fun (n, i) => (n, Trie.keyOfIndex (i + 1))
  let kvs := s.serializeList
  let svc : List (List UInt8 × String) := s.accounts.toList.flatMap fun (i, a) =>
    (Trie.keyOfService 255 i, s!"δ[{i}] service info") ::
      (a.entries.toList.map fun (k, _) => (Trie.keyOfServiceHash i k, s!"δ[{i}] storage or request item")) ++
      (a.preimages.toList.map fun (h, _) =>
        (Trie.keyOfServiceData i (Codec.fixed 4 (2 ^ 32 - 2) ++ h), s!"δ[{i}] preimage"))
  kvs.map fun (k, v) =>
    let l := match comps.find? (·.2 == k) with
      | some (n, _) => n
      | none => (svc.lookup k).getD "state entry"
    (l, k, v)

/-- The entries that differ between two states: (label, key, before, after). -/
def diff (a b : State) : List (String × List UInt8 × Option (List UInt8) × Option (List UInt8)) :=
  let la := labelled a
  let lb := labelled b
  let lookup (l : List (String × List UInt8 × List UInt8)) (k : List UInt8) :=
    (l.find? (·.2.1 == k)).map (·.2.2)
  let changed := lb.filterMap fun (n, k, v) =>
    match lookup la k with
    | some v0 => if v0 == v then none else some (n, k, some v0, some v)
    | none => some (n, k, none, some v)
  let removed := la.filterMap fun (n, k, v) =>
    if (lookup lb k).isNone then some (n, k, some v, none) else none
  changed ++ removed

def diffJ (a b : State) : Json :=
  arr ((diff a b).map fun (n, k, v0, v1) =>
    obj [("entry", str n), ("key", str (hx k)),
         ("before", match v0 with | some v => bytesJ v | none => Json.null),
         ("after", match v1 with | some v => bytesJ v | none => Json.null)])

/-! ## Summaries -/

def sealKeysJ : SealKeys → Json
  | .tickets t => obj [("kind", str "tickets"), ("count", num t.length)]
  | .keys k => obj [("kind", str "fallback keys"), ("count", num k.length),
      ("first", str (hx ((k.headD []).take 8)))]

/-- The sums of `JAM.checkReportLoad` (GP v0.8.1 eq. `reportrefineload`) with their limits. -/
def refineLoadJ (params : Params) (r : WorkReport) : Json :=
  let ds := r.digests
  let sum (f : WorkDigest → Nat) := (ds.map f).sum
  let row (n : String) (v lim : Nat) : Json :=
    obj [("what", str n), ("value", num v), ("limit", num lim), ("ok", Json.bool (decide (v ≤ lim)))]
  arr [row "Σ u (refine gas), 𝖦_R" (sum (·.gasUsed)) params.packageRefGas,
       row "Σ i (imports), 𝖶_M" (sum (·.importCount)) params.maxPackageImports,
       row "Σ e (exports), 𝖶_X" (sum (·.exportCount)) params.maxPackageExports,
       row "Σ x (extrinsics), 𝖳" (sum (·.extrinsicCount)) params.maxPackageXts,
       row "Σ (z + i·𝖶_F) (input size), 𝖶_I"
         (sum fun d => d.extrinsicSize + d.importCount * Constants.Csegmentfootprint) params.maxInputSize]

def reportJ (r : WorkReport) : Json :=
  obj [("core", num r.core), ("package", str (hxB r.spec.packageHash)),
       ("services", arr (r.digests.map fun d => num d.service)),
       ("accumulateGas", arr (r.digests.map fun d => num d.gasLimit)),
       ("result", arr (r.digests.map fun d => str (match d.result with
          | .ok o => s!"ok ({o.size} octets)"
          | .err e => s!"error {reprStr e}")))]

def coresPending (a : AvailAssignments) : List Nat :=
  (List.range a.length).filter fun c => (a.getD c none).isSome

def recJ (r : ValidatorRecord) : Json :=
  obj [("blocks", num r.blocks), ("tickets", num r.tickets), ("preimages", num r.preimages),
       ("preimagesSize", num r.preimagesSize), ("guarantees", num r.guarantees),
       ("assurances", num r.assurances)]

/-! ## Υ, stage by stage -/

structure Stage where
  id : String
  name : String
  /-- GP v0.8.1 section(s) and equation labels, as `JAM.importBlockWith`'s comments give them. -/
  gp : String
  /-- What the stage computed. -/
  summary : List (String × Json)
  /-- The state after the stage: σ with the components this stage produced. -/
  after : State

structure Staged where
  stages : Array Stage := #[]
  /-- The stage that rejected the block and its error. -/
  failed : Option (String × String × BlockError) := none
  /-- What the rejecting stage had computed before its error, where that explains the error. -/
  failedSummary : List (String × Json) := []
  final : Option State := none

/-- `JAM.importBlockWith`'s body, step by step (JAM/BlockImport.lean), keeping the intermediate
    states. Checked against `JAM.importBlockWith` by `exportBlock`. -/
def stagedImport (params : Params) (c : Crypto) (chain : Chain) (σ : State) (B : Block) : Staged := Id.run do
  let mut out : Staged := {}
  let H := B.header
  let X := B.extrinsic
  let xh := X.hash
  let fail (o : Staged) (id name : String) (e : BlockError) : Staged :=
    { o with failed := some (id, name, e) }
  -- §5: the parent, the prior state root and the extrinsic hash.
  let parentOk := match chain.ancestors.getLast? with
    | some p => H.parent.toList == p.hash
    | none => true
  if !parentOk then return fail out "header" "Header: parent, prior state root, extrinsic hash" (.header "H_P is not the parent header's hash")
  if !(H.priorStateRoot.toList == σ.root) then return fail out "header" "Header: parent, prior state root, extrinsic hash" (.header "H_R ≠ M_σ(σ)")
  if !(H.extrinsicHash.toList == xh) then return fail out "header" "Header: parent, prior state root, extrinsic hash" (.header "H_X does not commit to the extrinsic")
  out := { out with stages := out.stages.push (
    { id := "header", name := "Header: parent, prior state root, extrinsic hash"
      gp := "§5 (eq. extrinsichash); H_R = M_σ(σ)"
      summary := [("H_P", str (hxB H.parent)), ("parentKnown", Json.bool chain.ancestors.getLast?.isSome),
        ("H_R", str (hxB H.priorStateRoot)), ("M_σ(σ)", str (hx σ.root)),
        ("H_X", str (hxB H.extrinsicHash))]
      after := σ }) }
  -- τ' = H_T; β_H^†.
  let slot := H.slot
  let recentDagger := Recent.withParentRoot σ.recent.history H.priorStateRoot.toList
  let σ2 := { σ with tau := slot, recent := { σ.recent with history := recentDagger } }
  out := { out with stages := out.stages.push (
    { id := "time", name := "Timeslot τ′ and β†_H"
      gp := "§4 eq. timeslotindex (τ′ = H_T); §7 eq. betadagger"
      summary := [("τ", num σ.tau), ("τ′", num slot), ("epoch", num (σ.tau / params.epochLen)),
        ("epoch′", num (slot / params.epochLen)), ("β_H entries", num σ.recent.history.length)]
      after := σ2 }) }
  -- §10: ψ' and ρ^†.
  let dIn : DisputesInput :=
    { slot := σ.tau, activeEd := σ.active.map ValidatorKey.ed,
      previousEd := σ.prev.map ValidatorKey.ed }
  let dOut ← match disputesTransition params c dIn σ.disputes σ.avail X.disputes with
    | .error e => return fail out "disputes" "Judgments (disputes)" (.disputes e)
    | .ok d => pure d
  let psi' := dOut.state
  if !(H.offendersMark.map (·.toList) == dOut.offendersMark) then
    return fail out "disputes" "Judgments (disputes)" (.header "H_O is not the offenders marker")
  let σ3 := { σ2 with disputes := psi', avail := dOut.assignments }
  out := { out with stages := out.stages.push (
    { id := "disputes", name := "Judgments (disputes)", gp := "§10 (ψ′, ρ†); H_O"
      summary := [("verdicts", num X.disputes.verdicts.length), ("culprits", num X.disputes.culprits.length),
        ("faults", num X.disputes.faults.length), ("offenders", num psi'.offenders.toList.length),
        ("H_O", num H.offendersMark.length)]
      after := σ3 }) }
  -- §6: Safrole.
  let sIn : SafroleInput :=
    { slot, entropy := c.bsOut H.vrfSig.toList, tickets := X.tickets,
      offenders := psi'.offenders.toList }
  let (saf', sOut) ← match safrole params c σ.safrole sIn with
    | .error e => return fail out "safrole" "Safrole: entropy, validators, tickets" (.safrole e)
    | .ok r => pure r
  let emOk := match H.epochMark, sOut.epochMark with
       | none, none => true
       | some a, some b => a.entropy == b.entropy && a.ticketsEntropy == b.ticketsEntropy &&
           a.validators.map (fun (x, y) => (x.toList, y.toList)) ==
             b.validators.map (fun (x, y) => (x.toList, y.toList))
       | _, _ => false
  if !emOk then return fail out "safrole" "Safrole: entropy, validators, tickets" (.header "H_E is not the epoch marker")
  let wmOk := match H.winnersMark, sOut.ticketsMark with
       | none, none => true
       | some a, some b => a.map (fun t => (t.id.toList, t.attempt)) ==
           b.map (fun t => (t.id.toList, t.attempt))
       | _, _ => false
  if !wmOk then return fail out "safrole" "Safrole: entropy, validators, tickets" (.header "H_W is not the winning-tickets marker")
  let σ4 :=
    { σ3 with
      pending := saf'.pending, ringRoot := saf'.ringRoot, sealKeys := saf'.sealKeys,
      accumulator := saf'.accumulator, eta := saf'.eta, active := saf'.active, prev := saf'.prev }
  out := { out with stages := out.stages.push (
    { id := "safrole", name := "Safrole: entropy, validators, tickets"
      gp := "§6 (γ′, η′, κ′, λ′); H_E, H_W"
      summary := [("η′₀", str (hx (saf'.eta.getD 0 []))), ("η₀", str (hx (σ.eta.getD 0 []))),
        ("epochChange", Json.bool (slot / params.epochLen != σ.tau / params.epochLen)),
        ("H_E", Json.bool H.epochMark.isSome), ("H_W", Json.bool H.winnersMark.isSome),
        ("ticketsSubmitted", num X.tickets.length), ("γ_A", num saf'.accumulator.length),
        ("γ_Z", str (hx (σ.ringRoot.take 16))), ("γ′_Z", str (hx (saf'.ringRoot.take 16))),
        ("ringRootChanged", Json.bool (σ.ringRoot != saf'.ringRoot)),
        ("γ′_S", sealKeysJ saf'.sealKeys),
        ("κ changed", Json.bool (σ.active != saf'.active)),
        ("validators", num saf'.active.length)]
      after := σ4 }) }
  -- §5, §6.4: the author and the seal.
  if !(H.authorIndex < saf'.active.length) then
    return fail out "seal" "Block author and seal" (.header "H_I is not an index of κ'")
  let author := (saf'.active.getD H.authorIndex ValidatorKey.null).bs
  if !(sealValid params c saf'.sealKeys (saf'.eta.getD 3 []) author H) then
    return fail out "seal" "Block author and seal" (.header "the seal or the entropy source is invalid")
  out := { out with stages := out.stages.push (
    { id := "seal", name := "Block author and seal", gp := "§5 (H_I), §6.4 (H_S, H_V)"
      summary := [("H_I", num H.authorIndex), ("author key", str (hx (author.take 16))),
        ("sealedBy", str (match saf'.sealKeys with | .tickets _ => "ticket" | .keys _ => "fallback key"))]
      after := σ4 }) }
  -- §11.2: assurances.
  let aIn : AssurancesInput :=
    { slot, parent := H.parent, activeEd := σ.active.map ValidatorKey.ed,
      postActiveCount := saf'.active.length }
  let (avail, rhoDD) ← match assurances params c aIn dOut.assignments X.assurances with
    | .error e => return fail out "assurances" "Availability assurances" (.assurances e)
    | .ok r => pure r
  let σ6 := { σ4 with avail := rhoDD }
  out := { out with stages := out.stages.push (
    { id := "assurances", name := "Availability assurances", gp := "§11.2 (R, ρ‡)"
      summary := [("assurances", num X.assurances.length),
        ("assurers", arr (X.assurances.map fun a => num a.assurer)),
        ("newlyAvailable", arr (avail.map reportJ)),
        ("coresPendingBefore", arr ((coresPending dOut.assignments).map num)),
        ("coresPendingAfter", arr ((coresPending rhoDD).map num)),
        ("|κ|", num σ.active.length),
        ("assurancesPerCore", arr ((List.range dOut.assignments.length).map fun c =>
          num (X.assurances.filter fun a => a.bitfield.getD c false).length))]
      after := σ6 }) }
  -- §11.3–§11.5: guarantees.
  let anc := chain.ancestors ++ [H]
  let rIn : ReportsInput :=
    { slot, activeEd := saf'.active.map ValidatorKey.ed, previousEd := saf'.prev.map ValidatorKey.ed,
      entropy2 := ⟨(saf'.eta.getD 2 []).toArray⟩, entropy3 := ⟨(saf'.eta.getD 3 []).toArray⟩,
      offenders := psi'.offenders, recent := recentDagger, authPools := σ.authPools,
      known := knownPackages σ.recent.history σ.accumulated (σ.ready.flatten.map (·.1)) σ.avail,
      lookupAnchorKnown := lookupAnchorKnown anc }
  let gOut ← match guarantees params c rIn σ.accounts rhoDD X.guarantees with
    | .error e => return { fail out "guarantees" "Work-report guarantees" (.reports e) with
        failedSummary := [("guarantees", num X.guarantees.length),
          ("reports", arr (X.guarantees.map fun g => reportJ g.report)),
          ("refineLoad", arr (X.guarantees.map fun g => refineLoadJ params g.report))] }
    | .ok g => pure g
  let σ7 := { σ6 with avail := gOut.assignments }
  out := { out with stages := out.stages.push (
    { id := "guarantees", name := "Work-report guarantees", gp := "§11.3–§11.5 (ρ′)"
      summary := [("guarantees", num X.guarantees.length),
        ("reports", arr (X.guarantees.map fun g => reportJ g.report)),
        ("refineLoad", arr (X.guarantees.map fun g => refineLoadJ params g.report)),
        ("signers", arr (X.guarantees.map fun g => arr (g.credential.map fun (v, _) => num v))),
        ("reporters", num gOut.reporters.toList.length),
        ("coresPendingAfter", arr ((coresPending gOut.assignments).map num))]
      after := σ7 }) }
  -- §12: accumulation of R.
  let accPre : AccState :=
    { slot := σ.tau, entropy := saf'.eta.getD 0 [], ready := σ.ready,
      accumulated := σ.accumulated, pstate := σ.partialState }
  let acc ← match accumulate params accPre slot avail with
    | .error e => return fail out "accumulation" "Accumulation" (.accumulation e)
    | .ok a => pure a
  let ps := acc.state.pstate
  let σ8 :=
    { σ7 with
      accounts := ps.accounts, staging := ps.staging, authQueue := ps.authQueue,
      manager := ps.manager, assigners := ps.assigners, delegator := ps.delegator,
      registrar := ps.registrar, alwaysAcc := ps.alwaysAcc, ready := acc.state.ready,
      accumulated := acc.state.accumulated, lastAccOut := acc.outputs }
  let accRoot := accOutRoot acc.outputs
  out := { out with stages := out.stages.push (
    { id := "accumulation", name := "Accumulation", gp := "§12 (eq. accseq, accpar, accone; ω′, ξ′, δ‡, χ′, ι′, φ′, θ′)"
      summary := [("available", num avail.length),
        ("gas", obj [("𝖦_T", num params.blockAccGas), ("𝖦_A", num params.reportAccGas),
          ("𝖢", num params.coreCount), ("Σ χ_Z", num accPre.pstate.alwaysAcc.values.sum),
          ("g", num (max params.blockAccGas
            (params.reportAccGas * params.coreCount + accPre.pstate.alwaysAcc.values.sum)))]),
        ("serviceStats", arr (acc.stats.map fun (s, (n, t, g)) =>
          obj [("service", num s), ("reports", num n), ("transfers", num t), ("gasUsed", num g)])),
        ("outputs", arr (acc.outputs.map fun (s, h) => obj [("service", num s), ("hash", str (hx h))])),
        ("accumulationRoot", str (hx accRoot)),
        ("readyQueued", num (acc.state.ready.map List.length).sum)]
      after := σ8 }) }
  -- §7: recent history.
  let recent' := recentHistoryOf params recentDagger σ.recent.belt
    { headerHash := H.hash, parentStateRoot := H.priorStateRoot.toList, accRoot, slot,
      reported := X.guarantees.map fun g =>
        (g.report.spec.packageHash.toList, g.report.spec.segmentRoot.toList) }
  let σ9 := { σ8 with recent := recent' }
  out := { out with stages := out.stages.push (
    { id := "history", name := "Recent history", gp := "§7 (eq. recenthistorydef; β′)"
      summary := [("header hash", str (hx H.hash)), ("accumulationRoot", str (hx accRoot)),
        ("β′_H entries", num recent'.history.length),
        ("reportedPackages", num X.guarantees.length)]
      after := σ9 }) }
  -- §12.4: preimages.
  let xp := X.preimages.map fun p => (p.requester, p.blob.toList)
  let accounts' ← match preimages σ.accounts ps.accounts xp slot with
    | .error e => return fail out "preimages" "Preimages" (.preimages e)
    | .ok a => pure a
  let σ10 := { σ9 with accounts := accounts' }
  out := { out with stages := out.stages.push (
    { id := "preimages", name := "Preimages", gp := "§12.4 (δ′)"
      summary := [("preimages", arr (xp.map fun (s, b) =>
          obj [("service", num s), ("hash", str (hx (hashL b))), ("len", num b.length)]))]
      after := σ10 }) }
  -- §8: authorizations.
  let authPools' := authorizations params σ.authPools ps.authQueue slot
    (X.guarantees.map fun g => (g.report.core, g.report.authorizerHash.toList))
  let σ11 := { σ10 with authPools := authPools' }
  out := { out with stages := out.stages.push (
    { id := "authorizations", name := "Authorizer pools", gp := "§8 (α′)"
      summary := [("authorizersUsed", arr (X.guarantees.map fun g =>
          obj [("core", num g.report.core), ("authorizer", str (hxB g.report.authorizerHash))])),
        ("poolSizes", arr (authPools'.map fun p => num p.length))]
      after := σ11 }) }
  -- §13: statistics.
  let incoming := X.guarantees.map (·.report)
  let (valStats', valStatsLast') := validatorStats params σ.valStats σ.valStatsLast
    { priorSlot := σ.tau, slot, author := H.authorIndex, ticketCount := X.tickets.length,
      preimages := xp, assurers := X.assurances.map (·.assurer),
      activeEd := saf'.active.map ValidatorKey.ed, reporters := gOut.reporters }
  let σ12 :=
    { σ11 with
      valStats := valStats', valStatsLast := valStatsLast',
      coreStats := coreStats params incoming avail (X.assurances.map (·.bitfield)),
      serviceStats := serviceStats incoming xp acc.stats }
  out := { out with stages := out.stages.push (
    { id := "statistics", name := "Statistics", gp := "§13 (π′)"
      summary := [("author", num H.authorIndex),
        ("π_V[author]", recJ (σ.valStats.getD H.authorIndex {})),
        ("π′_V[author]", recJ (valStats'.getD H.authorIndex {})),
        ("epochRollover", Json.bool (slot / params.epochLen != σ.tau / params.epochLen))]
      after := σ12 }) }
  return { out with final := some σ12 }

/-! ## The PVM step trace of one accumulate invocation -/

def regName (r : Nat) : String := s!"r{r}"

def immS (x : UInt64) : String :=
  if x.toNat ≥ 2 ^ 63 then s!"-{2 ^ 64 - x.toNat}" else s!"{x.toNat}"

def instrS : PVM.Instr → String
  | .noArgs op => op.name
  | .oneImm op x => s!"{op.name} {immS x}"
  | .regExtImm op a x => s!"{op.name} {regName a}, {immS x}"
  | .twoImm op x y => s!"{op.name} {immS x}, {immS y}"
  | .oneOffset op x => s!"{op.name} @{x}"
  | .regImm op a x => s!"{op.name} {regName a}, {immS x}"
  | .regTwoImm op a x y => s!"{op.name} {regName a}, {immS x}, {immS y}"
  | .regImmOffset op a x y => s!"{op.name} {regName a}, {immS x}, @{y}"
  | .twoReg op d a => s!"{op.name} {regName d}, {regName a}"
  | .twoRegImm op a b x => s!"{op.name} {regName a}, {regName b}, {immS x}"
  | .twoRegOffset op a b x => s!"{op.name} {regName a}, {regName b}, @{x}"
  | .twoRegTwoImm op a b x y => s!"{op.name} {regName a}, {regName b}, {immS x}, {immS y}"
  | .threeReg op a b d => s!"{op.name} {regName d}, {regName a}, {regName b}"

/-- The accumulate host functions by index (`JAM.AccHost.dispatch`). -/
def hostName (n : Nat) : String :=
  match n with
  | 0 => "gas" | 1 => "grow_heap" | 2 => "fetch" | 3 => "lookup" | 4 => "read" | 5 => "write"
  | 6 => "info" | 16 => "bless" | 17 => "assign" | 18 => "designate" | 19 => "checkpoint"
  | 20 => "new" | 21 => "upgrade" | 22 => "transfer" | 23 => "eject" | 24 => "query"
  | 25 => "solicit" | 26 => "forget" | 27 => "yield" | 28 => "provide" | 29 => "supervisor"
  | _ => s!"unknown ({n}): ω₇ = WHAT"

def statusS : PVM.Status → String
  | .cont => "continue" | .halt => "halt" | .panic => "panic" | .oog => "out of gas"
  | .fault a => s!"page fault at {a.toNat}" | .host h => s!"host call {h.toNat}"

def regDiff (a b : PVM.Regs) : List Json :=
  (List.range 13).filterMap fun r =>
    let x := a.toArray.getD r 0
    let y := b.toArray.getD r 0
    if x == y then none else some (obj [("reg", num r), ("before", num x.toNat), ("after", num y.toNat)])

/-- One recorded step. -/
def stepJ (n pc : Nat) (ins : String) (g0 g1 : UInt64) (ω ω' : PVM.Regs) (st : String)
    (host : Option (Nat × UInt64 × PVM.Regs)) : Json :=
  obj ([("n", num n), ("pc", num pc), ("instr", str ins), ("gasBefore", num g0.toNat),
        ("gasAfter", num g1.toNat), ("regs", arr (regDiff ω ω')), ("status", str st),
        ("regsAfter", arr ((List.range 13).map fun k =>
          num ((match host with | some (_, _, ωh) => ωh | none => ω').toArray.getD k 0).toNat))] ++
    match host with
    | none => []
    | some (h, gh, ωh) => [("host", obj [("index", num h), ("name", str (hostName h)),
        ("gasAfter", num gh.toNat), ("regs", arr (regDiff ω' ωh))])])

/-- Keep the first `cap` steps in `acc` and the last `tailN` of the rest in `tl`. -/
def record (cap tailN : Nat) (acc tl : Array Json) (j : Json) : Array Json × Array Json :=
  if acc.size < cap then (acc.push j, tl)
  else
    let tl := tl.push j
    (acc, if tl.size > tailN then tl.extract 1 tl.size else tl)

def tailN : Nat := 40

/-- What `traceRun` records: the first `cap` steps and the last `tailN` (`record`), every host
    call, and the gas at every step where it changed (gas is charged once per basic block, and by
    host calls). -/
structure Rec where
  acc : Array Json := #[]
  tl : Array Json := #[]
  hosts : Array Json := #[]
  gas : Array (Nat × Nat) := #[]

def Rec.step (cap : Nat) (r : Rec) (j : Json) (n : Nat) (g0 g1 : UInt64) : Rec :=
  let (acc, tl) := record cap tailN r.acc r.tl j
  { r with acc, tl, gas := if g0 != g1 then r.gas.push (n, g1.toNat) else r.gas }

def Rec.host (r : Rec) (n pc h : Nat) (g0 g1 : UInt64) (st : String) : Rec :=
  let j := obj [("n", num n), ("pc", num pc), ("index", num h), ("name", str (hostName h)),
    ("gasBefore", num g0.toNat), ("gasAfter", num g1.toNat), ("status", str st)]
  let gas := if g0 != g1 then r.gas.push (n, g1.toNat) else r.gas
  { r with hosts := r.hosts.push j, gas }

/-- At most `k` points of a series, evenly spaced, always keeping the first and the last. -/
def downsample (xs : Array (Nat × Nat)) (k : Nat) : Array (Nat × Nat) :=
  if xs.size ≤ k || k < 2 then xs
  else
    let idx := (List.range k).map fun i => i * (xs.size - 1) / (k - 1)
    (idx.eraseDups.map fun i => xs[i]!).toArray

/-- `PVM.psiHFuel` with `PVM.runFuel` inlined, recording at most `cap` steps (and counting all).
    Each step is `PVM.runFuel`'s on the program prepared once (`PVM.Prepared.run`, equal to
    `PVM.runFuel` by `PVM.run_prepare`): `deblob p i` is `some P` exactly when
    $\mathfrak{v}_{\text{blob}}$ and $\mathfrak{v}_{\text{inst}}(\imath)$ hold, and `Prepared.step` is
    `Program.step` (`PVM.Prepared.step_prepare`). -/
def traceRun {X : Type} (p : ByteArray) (Q : PVM.Prepared) (f : PVM.HostFn X) (cap : Nat) :
    Nat → Nat → UInt64 → Bool → PVM.Regs → PVM.Memory → X → Rec → Nat →
      Rec × Nat × PVM.HostRunResult X
  | 0, i, gas, ch, ω, μ, x, acc, n =>
    (acc, n, { status := .panic, pc := i, gas, charged := ch, regs := ω, mem := μ, ctx := x })
  | fuel + 1, i, gas, ch, ω, μ, x, acc, n =>
    if !(Q.valid && Q.prog.vInst i) then
      (acc, n, { status := .panic, pc := 0, gas, charged := false, regs := ω, mem := μ, ctx := x })
    else
      let r := Q.step i gas ch ω μ
      let ins := instrS (Q.infoAt i).instr
      match r.status with
      | .cont =>
        let acc := acc.step cap (stepJ n i ins gas r.gas ω r.regs "continue" none) n gas r.gas
        traceRun p Q f cap fuel r.pc r.gas r.charged r.regs r.mem x acc (n + 1)
      | .halt | .panic =>
        let acc := acc.step cap (stepJ n i ins gas r.gas ω r.regs (statusS r.status) none) n gas r.gas
        (acc, n + 1, { status := r.status, pc := 0, gas := r.gas, charged := false,
                       regs := r.regs, mem := r.mem, ctx := x })
      | .host h =>
        -- Ψ returns ⟨ħ, ı, ϱ', ϱ̃, ω, μ⟩; Ψ_H runs the handler and continues at ı + 1 + skip(ı).
        let y := f h.toNat r.gas ω μ x
        let acc := acc.step cap (stepJ n i ins gas r.gas ω ω (statusS r.status) (some (h.toNat, y.gas, y.regs))) n gas r.gas
        let acc := acc.host n i h.toNat r.gas y.gas (statusS y.status.toStatus)
        match y.status with
        | .cont => traceRun p Q f cap fuel (PVM.blobNext p i) y.gas r.charged y.regs y.mem y.ctx acc (n + 1)
        | s => (acc, n + 1, { status := s.toStatus, pc := i, gas := y.gas, charged := r.charged,
                              regs := y.regs, mem := y.mem, ctx := y.ctx })
      | s =>
        let acc := acc.step cap (stepJ n i ins gas r.gas ω ω (statusS s) none) n gas r.gas
        (acc, n + 1, { status := s, pc := i, gas := r.gas, charged := r.charged, regs := ω, mem := μ, ctx := x })

def outS : PVM.InvOutput → String
  | .ok b => s!"ok ({b.size} octets)"
  | .panic => "panic"
  | .oog => "out of gas"

/-- The PVM trace of Ψ_A for the first service accumulated in Δ+'s first round (GP v0.8.1 eq.
    `accseq`, `accpar`, `accone`): the same i, f and reports as `JAM.accumulate` and `JAM.accSeq`
    compute, with no deferred transfers (the first round has none). `none` when there is nothing to
    trace (no service in the first round, or its code is missing or not a program); an error when the
    traced run differs from `JAM.accOne` or `PVM.psiM`. -/
def pvmTrace (params : Params) (σ : State) (entropy : List UInt8) (slot : Nat)
    (reports : List WorkReport) (cap : Nat) : Except String (Option Json) := do
  -- JAM.accumulate: R*, g, f
  let E := params.epochLen
  let m := slot % E
  let pre : AccState :=
    { slot := σ.tau, entropy := entropy, ready := σ.ready, accumulated := σ.accumulated,
      pstate := σ.partialState }
  let accumulatedAll : OctetSet := pre.accumulated.foldl .union ∅
  let rBang := reports.filter fun r => r.context.prerequisites.isEmpty ∧ r.segmentRootLookup.isEmpty
  let rQ := editQueue ((reports.filter fun r => !(r.context.prerequisites.isEmpty ∧ r.segmentRootLookup.isEmpty)).map deps)
    accumulatedAll
  let q := editQueue ((pre.ready.drop m).flatten ++ (pre.ready.take m).flatten ++ rQ) (pkgs rBang)
  let rStar := rBang ++ readyOrder q
  let e := pre.pstate
  let g : Nat := max params.blockAccGas (params.reportAccGas * params.coreCount + e.alwaysAcc.values.sum)
  let f := e.alwaysAcc
  -- JAM.accSeq, first round, t = []
  let gI : Int := g
  let fixedGas : Int := (f.values.sum : Nat)
  let prefixGas (k : Nat) : Int := ((rStar.take k).flatMap fun w => w.digests.map (·.gasLimit)).sum
  let i := ((List.range (rStar.length + 1)).filter fun k => prefixGas k + fixedGas ≤ gI).getLast?.getD 0
  let r := rStar.take i
  let ss := ((r.flatMap fun w => w.digests.map (·.service)) ++ f.keys).eraseDups.mergeSort
  let some s := ss.head? | return none
  -- JAM.accOne / psiA / psiARun with no transfers
  let iU := r.flatMap fun w => (w.digests.filter (·.service == s)).map fun d =>
    AccumulateInput.operand
      { packageHash := w.spec.packageHash, segmentRoot := w.spec.segmentRoot,
        authorizer := w.authorizerHash, payloadHash := d.payloadHash, gasLimit := d.gasLimit,
        authTrace := w.authTrace, result := d.result }
  let gas := f.getD s 0 + (r.flatMap fun w => (w.digests.filter (·.service == s)).map (·.gasLimit)).sum
  let some a := e.accounts.get? s | return none
  let some code := a.code | return none
  let env : AccEnv := { params := params, slot := slot, entropy := entropy, inputs := iU, code := code }
  let x := initImplications e s slot entropy ∅
  let args : ByteArray := ⟨(Codec.nat slot ++ Codec.nat s ++ Codec.nat iU.length).toArray⟩
  let g64 := UInt64.ofNat (min gas (2 ^ 64 - 1))
  let some (p, ω, μ) := PVM.standardInit code args | return none
  let some P := PVM.Blob.parse? p | return none
  let (steps, total, res) := traceRun p P.prepare (accHostFn env) cap (PVM.runMeasure p 5 g64 false + 10 ^ 7)
    5 g64 false ω μ (x, x) {} 0
  let (u, o, _) := PVM.invocationResult g64 res
  -- the model's own answer
  let want := accOne params entropy slot e [] r f s
  if u != want.gasUsed then throw s!"traced gas used {u} ≠ accOne's {want.gasUsed}"
  let (u', o', _) := PVM.psiM code 5 g64 args (accHostFn env) (x, x)
  if u != u' || outS o != outS o' then throw "traced run differs from psiM"
  return some <| obj [("service", num s), ("gasLimit", num gas), ("inputs", num iU.length),
    ("codeHash", str (hx a.codeHash)), ("codeSize", num code.size),
    ("programSize", num p.size),
    ("initialRegs", arr ((List.range 13).map fun k => num (ω.toArray.getD k 0).toNat)),
    ("steps", Json.arr steps.acc), ("lastSteps", Json.arr steps.tl), ("totalSteps", num total),
    ("hostCalls", Json.arr steps.hosts),
    ("gasChanges", num steps.gas.size),
    ("gasSeries", arr ((downsample (#[(0, g64.toNat)] ++ steps.gas ++ #[(total, (g64 - u.toUInt64).toNat)]) 1200).toList.map
      fun (n, g) => arr [num n, num g])),
    ("cap", num cap),
    ("gasUsed", num u), ("output", str (outS o)), ("exit", str (statusS res.status)),
    ("checkedAgainst", str "JAM.accOne (gas used) and PVM.psiM (gas used, output)")]

/-! ## One block -/

def errS (e : BlockError) : String := reprStr e

structure Pick where
  id : String
  label : String
  session : String
  file : String

def blockJ (B : Block) : Json :=
  let H := B.header
  let X := B.extrinsic
  obj [("slot", num H.slot), ("headerHash", str (hx H.hash)), ("parent", str (hxB H.parent)),
    ("priorStateRoot", str (hxB H.priorStateRoot)), ("author", num H.authorIndex),
    ("epochMark", Json.bool H.epochMark.isSome), ("winnersMark", Json.bool H.winnersMark.isSome),
    ("extrinsic", obj [("tickets", num X.tickets.length), ("preimages", num X.preimages.length),
      ("guarantees", num X.guarantees.length), ("assurances", num X.assurances.length),
      ("verdicts", num X.disputes.verdicts.length), ("culprits", num X.disputes.culprits.length),
      ("faults", num X.disputes.faults.length)])]

/-- What the input recorded for a block, to compare the model's answer with. -/
inductive Recorded where
  /-- A fuzzer session's response to the import request (tag 2: a state root; 255: an error). -/
  | response (bytes : List UInt8)
  /-- A trace step's post-state root; equal to the pre-state root when the block is rejected. -/
  | postRoot (pre post : List UInt8)

/-- The comparison of the model's answer with the recorded one, as a field (not a failure):
    `agrees`, what was recorded, and what the model gave. -/
def compareJ (rec : Recorded) (real : Except BlockError (State × ImportTrace)) : Json × Bool :=
  let model := match real with
    | .ok (σ', _) => obj [("kind", str "stateRoot"), ("stateRoot", str (hx σ'.root))]
    | .error e => obj [("kind", str "error"), ("error", str (errS e))]
  match rec with
  | .response b =>
    let recJ := if tagOf b == 255 then
        obj [("kind", str "error"),
          ("error", str (String.fromUTF8? ⟨(b.drop 2).toArray⟩ |>.getD "(not UTF-8)"))]
      else if tagOf b == 2 then obj [("kind", str "stateRoot"), ("stateRoot", str (hx (b.drop 1)))]
      else obj [("kind", str "other"), ("bytes", bytesJ b)]
    let agrees := match real with
      | .ok (σ', _) => tagOf b == 2 && b.drop 1 == σ'.root
      | .error _ => tagOf b == 255
    (obj [("source", str "the session's recorded response"), ("agrees", Json.bool agrees),
      ("recorded", recJ), ("model", model),
      ("note", str "an error matches any recorded error: the text of an error is not specified")], agrees)
  | .postRoot pre post =>
    let rejected := pre == post
    let recJ := if rejected then
        obj [("kind", str "error"), ("error", str "rejected (post-state root = pre-state root)"),
          ("stateRoot", str (hx post))]
      else obj [("kind", str "stateRoot"), ("stateRoot", str (hx post))]
    let agrees := match real with
      | .ok (σ', _) => !rejected && σ'.root == post
      | .error _ => rejected
    (obj [("source", str "the trace step's post-state root"), ("agrees", Json.bool agrees),
      ("recorded", recJ), ("model", model)], agrees)

/-- Export one block: run `stagedImport` and `JAM.importBlockWith`, check that they agree with each
    other (a mismatch is fatal: the stages would not be Υ's), compare Υ's answer with the recorded
    one (`compareJ`, reported in `recorded`), and build the JSON. With `pvm`, add the PVM trace of
    the first accumulate invocation when the block is imported and accumulation runs a service. -/
def exportBlock (id label : String) (source : Json) (specName : String) (p : Params) (c : Crypto)
    (chain : Chain) (σ : State) (B : Block) (rec : Recorded) (pvm : Option Nat) :
    Except String (Json × Bool) := do
  let st := stagedImport p c chain σ B
  let real := importBlockWith p c chain σ B
  -- agreement with Υ itself
  match real, st.final, st.failed with
  | .ok (σ', _), some s, none =>
    if s.root != σ'.root || s.serializeList != σ'.serializeList then
      throw s!"{id}: staged state differs from importBlockWith"
  | .error e, none, some (_, _, e') =>
    if !(e == e') then throw s!"{id}: staged error {errS e'} ≠ importBlockWith's {errS e}"
  | _, _, _ => throw s!"{id}: staged and importBlockWith disagree on acceptance"
  let (cmp, agrees) := compareJ rec real
  let mut prev := σ
  let mut stages : Array Json := #[]
  for s in st.stages do
    stages := stages.push (obj [("id", str s.id), ("name", str s.name), ("gp", str s.gp),
      ("status", str "ok"), ("summary", obj s.summary), ("changes", diffJ prev s.after)])
    prev := s.after
  match st.failed with
  | some (id, name, e) =>
    stages := stages.push (obj [("id", str id), ("name", str name), ("status", str "rejected"),
      ("error", str (errS e)), ("summary", obj st.failedSummary)])
  | none => pure ()
  let (post, total) := match st.final with
    | some s => (Json.str (hx s.root), diffJ σ s)
    | none => (Json.null, arr [])
  let base := obj [("format", str "jam-lean blockviz 2"), ("id", str id), ("label", str label),
    ("source", source), ("params", str specName),
    ("ancestors", num chain.ancestors.length), ("block", blockJ B),
    ("preStateRoot", str (hx σ.root)), ("postStateRoot", post),
    ("result", str (if st.failed.isSome then "rejected" else "imported")),
    ("error", match st.failed with
      | some (id, _, e) => obj [("stage", str id), ("error", str (errS e))]
      | none => Json.null),
    ("recorded", cmp),
    ("checks", arr [str "staged stages agree with JAM.importBlockWith (state root and T(σ′), or the error)"]),
    ("stages", Json.arr stages), ("stateChanges", total)]
  -- Ψ_A's inputs: η′₀ (Safrole's posterior entropy) and R (the reports made available)
  match pvm, real, st.final with
  | some cap, .ok (_, t), some σ' =>
    match ← pvmTrace p σ (σ'.eta.getD 0 []) B.header.slot t.available cap with
    | some tr => return (base.setObjVal! "pvm" tr, agrees)
    | none => return (base, agrees)
  | _, _, _ => return (base, agrees)

/-! ## The committed examples (`blockviz --examples OUTDIR`) -/

def jamFuzzingCommit : String := "15f206d7e79b3db5f70eea6512766bf7aed665fb"

def picks : List Pick :=
  [{ id := "ordinary", label := "Ordinary block", session := "no_forks",
     file := "00000002_fuzzer_import_block.bin" },
   { id := "epoch", label := "Epoch change", session := "no_forks",
     file := "00000013_fuzzer_import_block.bin" },
   { id := "rejected", label := "Rejected block", session := "forks",
     file := "00000002_fuzzer_import_block.bin" }]

def pickSource (session file : String) : Json :=
  obj [("repo", str "jam-conformance/jam-fuzzing"), ("commit", str jamFuzzingCommit),
    ("path", str s!"fuzz-proto/examples/0.8.1/{session}/{file}")]

/-- The request files of a session directory, in order. -/
def sessionRequests (dir : System.FilePath) : IO (Array String × Array String) := do
  let files := ((← dir.readDir).map (·.fileName)).filter (·.endsWith ".bin") |>.qsort (· < ·)
  return (files, files.filter (fun f => (f.splitOn "_fuzzer_").length == 2))

/-- Replay a session; at each request in `want` (by file name) export the block into `outDir`.
    With `accFirst`, also export the first block that makes reports available (so accumulation
    runs a service), with its PVM trace. The examples must agree with the recorded responses.
    Returns the ids written. -/
def runSession (p : Params) (s0 : Session) (dir outDir : System.FilePath) (session : String)
    (want : List Pick) (accFirst : Bool) (cap : Nat) : IO (List String) := do
  let (files, reqs) ← sessionRequests dir
  let lastWanted := (want.map (·.file)).foldl max ""
  let mut s := s0
  let mut out : List String := []
  let mut accDone := !accFirst
  let err ← IO.getStderr
  let write (id : String) (j : Json) : IO Unit := do
    IO.FS.writeFile (outDir / s!"{id}.json") (j.pretty 100 ++ "\n")
    err.putStrLn s!"exported {id} ({session})"; err.flush
  let export1 (id label f : String) (chain : Chain) (σ : State) (b : Block) (recorded : List UInt8)
      (pvm : Option Nat) : IO Json := do
    match exportBlock id label (pickSource session f) "tiny" p s.crypto chain σ b (.response recorded) pvm with
    | .ok (j, true) => pure j
    | .ok (_, false) => throw (IO.userError s!"{id}: the model's answer differs from the recorded response")
    | .error e => throw (IO.userError e)
  for f in reqs do
    if accDone && f > lastWanted then break
    let idx := (f.splitOn "_").headD ""
    let some exp := files.find? (fun g => g.startsWith (idx ++ "_target_"))
      | throw (IO.userError s!"{f}: no recorded response")
    let msg ← IO.FS.readBinFile (dir / f)
    let recorded := (← IO.FS.readBinFile (dir / exp)).toList
    let r ← match Decoder.run (Request.decode p) msg with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"{f}: {e}")
    if let .importBlock b := r then
      err.putStrLn s!"{session}/{f}: slot {b.header.slot}"; err.flush
      if let some par := s.entries.find? (·.hash == b.header.parent.toList) then
        let chain : Chain := { ancestors := par.ancestors }
        if let some pk := want.find? (·.file == f) then
          write pk.id (← export1 pk.id pk.label f chain par.state b recorded none)
          out := out ++ [pk.id]
        if !accDone then
          if let .ok (_, t) := importBlockWith p s.crypto chain par.state b then
            if !t.available.isEmpty then
              err.putStrLn s!"{f}: reports available; exporting with the PVM trace"; err.flush
              let j ← export1 "accumulation" "Accumulation of a work report" f chain par.state b
                recorded (some cap)
              if (j.getObjVal? "pvm").toOption.isNone then
                throw (IO.userError s!"{f}: no PVM trace")
              write "accumulation" j
              out := out ++ ["accumulation"]
              accDone := true
    let (s', _, _) := s.handle r
    s := s'
  return out

def examplesMain (outDir root : System.FilePath) : IO UInt32 := do
  let cap := 400
  let p := Params.tiny
  IO.FS.createDirAll outDir
  let a ← runSession p (← newSession p) (root / "no_forks") outDir "no_forks"
    (picks.filter (·.session == "no_forks")) true cap
  let b ← runSession p (← newSession p) (root / "forks") outDir "forks"
    (picks.filter (·.session == "forks")) false cap
  let all := a ++ b
  let ids := ["ordinary", "epoch", "accumulation", "rejected"]
  let missing := ids.filter fun i => !(all.contains i)
  if !missing.isEmpty then
    IO.eprintln s!"missing: {missing}"; return 1
  IO.println s!"wrote {all.length} blocks to {outDir}"
  return 0

/-! ## Your own block (`blockviz [OPTIONS] TRACE.bin`, `blockviz [OPTIONS] --session DIR --step N`) -/

structure Opts where
  out : Option String := none
  spec : String := "tiny"
  srs : Option String := none
  cap : Nat := 400
  session : Option String := none
  step : Option Nat := none
  ancestors : Bool := true
  file : Option String := none

def usage : String :=
  "usage: blockviz [OPTIONS] TRACE.bin              a trace step ℰ(pre-state, block, post-state)\n" ++
  "       blockviz [OPTIONS] --session DIR --step N  request N of a fuzzer session directory\n" ++
  "       blockviz --examples OUTDIR [SESSIONS]      the four committed examples (docs/blockviz)\n" ++
  "options: -o FILE (default: stdout)  --spec tiny|fuzz|full (default tiny)\n" ++
  "         --srs FILE (default: $JAM_LEAN_SRS, else JamCrypto's SRS)\n" ++
  "         --steps N (PVM steps recorded, default 400)  --no-ancestors"

def parseOpts : List String → Opts → Except String Opts
  | [], o => .ok o
  | "-o" :: v :: r, o => parseOpts r { o with out := some v }
  | "--spec" :: v :: r, o => parseOpts r { o with spec := v }
  | "--srs" :: v :: r, o => parseOpts r { o with srs := some v }
  | "--steps" :: v :: r, o => match v.toNat? with
    | some n => parseOpts r { o with cap := n }
    | none => .error s!"--steps {v}: not a number"
  | "--session" :: v :: r, o => parseOpts r { o with session := some v }
  | "--step" :: v :: r, o => match v.toNat? with
    | some n => parseOpts r { o with step := some n }
    | none => .error s!"--step {v}: not a number"
  | "--no-ancestors" :: r, o => parseOpts r { o with ancestors := false }
  | a :: r, o =>
    if a.startsWith "-" then .error s!"unknown option {a}"
    else if o.file.isSome then .error s!"more than one input file ({a})"
    else parseOpts r { o with file := some a }

/-- The headers that precede a trace step: `genesis.bin`'s header and the blocks of the steps
    before it in the same directory (oldest first), as `JAM.Chain.ancestors`. -/
def traceAncestors (p : Params) (file : System.FilePath) : IO (List Header) := do
  let some dir := file.parent | return []
  let some name := file.fileName | return []
  let dir : System.FilePath := if dir.toString.isEmpty then "." else dir
  let mut hs : List Header := []
  if ← (dir / "genesis.bin").pathExists then
    if let .ok h := Decoder.run (do let h ← Header.decode p; let _ ← rawStateR; return h)
        (← IO.FS.readBinFile (dir / "genesis.bin")) then
      hs := [h]
  let earlier := ((← dir.readDir).map (·.fileName)).filter
    (fun f => f.endsWith ".bin" && f != "genesis.bin" && f != "report.bin" && f < name) |>.qsort (· < ·)
  for f in earlier do
    match Decoder.run (do let _ ← rawStateR; let b ← Block.decode p; let _ ← rawStateR; return b)
        (← IO.FS.readBinFile (dir / f)) with
    | .ok b => hs := hs ++ [b.header]
    | .error _ => return []  -- not a trace directory: no ancestors
  return hs

def emit (o : Opts) (j : Json) : IO Unit := do
  let s := j.pretty 100 ++ "\n"
  match o.out with
  | some f => IO.FS.writeFile f s
  | none => IO.print s

def cliMain (o : Opts) : IO UInt32 := do
  let some p := paramsOf o.spec | IO.eprintln s!"--spec {o.spec}: tiny, fuzz or full"; return 2
  if let some f := o.srs then
    unless ← System.FilePath.pathExists f do IO.eprintln s!"--srs {f}: no such file"; return 2
  let srs ← try
      match o.srs with
      | some f => pure (JamCrypto.Ring.withSelectors (← JamCrypto.Ring.Srs.load f))
      | none => loadSrs
    catch e =>
      IO.eprintln s!"blockviz: cannot load the ring SRS ({e}); pass --srs FILE or set JAM_LEAN_SRS (JamCrypto's is JamCryptoTest/data/bls12-381-srs-2-11-uncompressed-zcash.bin)"
      return 2
  let c := sessionCrypto srs p
  let fail (e : String) : IO UInt32 := do IO.eprintln s!"blockviz: {e}"; return 1
  match o.session, o.step, o.file with
  | none, none, some file =>
    let bytes ← IO.FS.readBinFile file
    let d : Decoder TraceStep := do
      return { pre := ← rawStateR, block := ← Block.decode p, post := ← rawStateR }
    let st ← match Decoder.run d bytes with
      | .ok s => pure s
      | .error e =>
        IO.eprintln s!"{file}: not a trace step ℰ(pre-state, block, post-state) at --spec {o.spec}: {e}"
        return 2
    let σ ← match JAM.StateDecode.decodeState p st.pre.2 with
      | .ok s => pure s
      | .error e => IO.eprintln s!"{file}: pre-state: {e}"; return 2
    if σ.root != st.pre.1 then
      IO.eprintln s!"{file}: the pre-state's key-values do not give its recorded root"; return 2
    let anc ← if o.ancestors then traceAncestors p file else pure []
    let chain : Chain := { ancestors := anc }
    let name := (System.FilePath.mk file).fileName.getD file
    let source := obj [("file", str name), ("kind", str "trace step"),
      ("ancestors", str (if anc.isEmpty then "none: the H_P check is skipped and only this block is a lookup anchor"
        else s!"{anc.length} headers from genesis.bin and the earlier steps in the same directory"))]
    match exportBlock "file" name source o.spec p c chain σ st.block (.postRoot st.pre.1 st.post.1) (some o.cap) with
    | .ok (j, _) => emit o j; return 0
    | .error e => fail e
  | some dir, some n, none =>
    let (files, reqs) ← sessionRequests dir


    let idx := "".pushn (Char.ofNat 48) (8 - (toString n).length) ++ toString n

    let some target := reqs.find? (·.startsWith (idx ++ "_")) | IO.eprintln s!"{dir}: no request {idx}"; return 2
    let mut s ← pure ({ params := p, crypto := c } : Session)
    for f in reqs do
      if f > target then break
      let r ← match Decoder.run (Request.decode p) (← IO.FS.readBinFile (System.FilePath.mk dir / f)) with
        | .ok r => pure r
        | .error e => IO.eprintln s!"{f}: {e}"; return 2
      if f == target then
        let .importBlock b := r | IO.eprintln s!"{f}: not an import_block request"; return 2
        let some par := s.entries.find? (·.hash == b.header.parent.toList)
          | IO.eprintln s!"{f}: the session holds no state for the block's parent"; return 2
        let recorded ← match files.find? (·.startsWith (idx ++ "_target_")) with
          | some g => pure (some (← IO.FS.readBinFile (System.FilePath.mk dir / g)).toList)
          | none => pure none
        let source := obj [("file", str f), ("kind", str "session request"),
          ("session", str ((System.FilePath.mk dir).fileName.getD dir))]
        let rec_ := match recorded with
          | some b => Recorded.response b
          | none => .response []
        match exportBlock "file" f source o.spec p c { ancestors := par.ancestors } par.state b rec_ (some o.cap) with
        | .ok (j, _) =>
          let j := if recorded.isNone then j.setObjVal! "recorded" Json.null else j
          emit o j; return 0
        | .error e => return ← fail e
      let (s', _, _) := s.handle r
      s := s'
    IO.eprintln s!"{dir}: request {idx} not reached"; return 2
  | _, _, _ => IO.eprintln usage; return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | "--examples" :: outDir :: rest =>
    examplesMain outDir ((rest.headD "target/vendor/jam-fuzzing/fuzz-proto/examples/0.8.1" : String))
  | ["--help"] | ["-h"] | [] => IO.println usage; return (if args.isEmpty then 2 else 0)
  | _ =>
    match parseOpts args {} with
    | .ok o => cliMain o
    | .error e => IO.eprintln s!"blockviz: {e}\n{usage}"; return 2

end BlockViz

def main (args : List String) : IO UInt32 := BlockViz.main args
