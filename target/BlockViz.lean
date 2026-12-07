import Lean.Data.Json
import JamTarget.Replay

/-! # Block import, stage by stage (`lake exe blockviz OUTDIR`)

A test-only exporter for the "One block, proved" page. It replays the official GP v0.8.1 fuzzer
sessions (jam-fuzzing `fuzz-proto/examples/0.8.1`, pinned by `scripts/fetch-jam-fuzzing.sh`)
through the session handler, and for a few chosen blocks writes one JSON file each: the stages of
`JAM.importBlockWith` in the order its body runs them, with what each stage computed and the state
entries it changed, the final state root, and for a rejected block the stage and the error.

`stagedImport` repeats `JAM.importBlockWith`'s body step by step, calling the same section
functions with the same arguments, and keeps the intermediate states. It is not trusted: for every
exported block the exporter also runs `JAM.importBlockWith` itself and checks that the result is the
same (the same posterior state root and serialized state, or the same error), and that the session
recorded the same response; a mismatch is fatal.

For the accumulation block it also writes a PVM step trace of one accumulate invocation (Ψ_A of the
first service accumulated in the first round), run by `traceRun`, a copy of `PVM.psiHFuel` and
`PVM.runFuel` that records each step. The traced run's gas used and output are checked against
`JAM.accOne` on the same arguments.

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
        ("coresPendingAfter", arr ((coresPending rhoDD).map num))]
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
  | _ => s!"unknown ({n}): WHAT"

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

/-- `PVM.psiHFuel` with `PVM.runFuel` inlined, recording at most `cap` steps (and counting all).
    Each step is `PVM.runFuel`'s on the program prepared once (`PVM.Prepared.run`, equal to
    `PVM.runFuel` by `PVM.run_prepare`): `deblob p i` is `some P` exactly when
    $\mathfrak{v}_{\text{blob}}$ and $\mathfrak{v}_{\text{inst}}(\imath)$ hold, and `Prepared.step` is
    `Program.step` (`PVM.Prepared.step_prepare`). -/
def traceRun {X : Type} (p : ByteArray) (Q : PVM.Prepared) (f : PVM.HostFn X) (cap : Nat) :
    Nat → Nat → UInt64 → Bool → PVM.Regs → PVM.Memory → X → Array Json × Array Json → Nat →
      (Array Json × Array Json) × Nat × PVM.HostRunResult X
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
        let acc := record cap tailN acc.1 acc.2 (stepJ n i ins gas r.gas ω r.regs "continue" none)
        traceRun p Q f cap fuel r.pc r.gas r.charged r.regs r.mem x acc (n + 1)
      | .halt | .panic =>
        let acc := record cap tailN acc.1 acc.2 (stepJ n i ins gas r.gas ω r.regs (statusS r.status) none)
        (acc, n + 1, { status := r.status, pc := 0, gas := r.gas, charged := false,
                       regs := r.regs, mem := r.mem, ctx := x })
      | .host h =>
        -- Ψ returns ⟨ħ, ı, ϱ', ϱ̃, ω, μ⟩; Ψ_H runs the handler and continues at ı + 1 + skip(ı).
        let y := f h.toNat r.gas ω μ x
        let acc := record cap tailN acc.1 acc.2 (stepJ n i ins gas r.gas ω ω (statusS r.status) (some (h.toNat, y.gas, y.regs)))
        match y.status with
        | .cont => traceRun p Q f cap fuel (PVM.blobNext p i) y.gas r.charged y.regs y.mem y.ctx acc (n + 1)
        | s => (acc, n + 1, { status := s.toStatus, pc := i, gas := y.gas, charged := r.charged,
                              regs := y.regs, mem := y.mem, ctx := y.ctx })
      | s =>
        let acc := record cap tailN acc.1 acc.2 (stepJ n i ins gas r.gas ω ω (statusS s) none)
        (acc, n + 1, { status := s, pc := i, gas := r.gas, charged := r.charged, regs := ω, mem := μ, ctx := x })

def outS : PVM.InvOutput → String
  | .ok b => s!"ok ({b.size} octets)"
  | .panic => "panic"
  | .oog => "out of gas"

/-- The PVM trace of Ψ_A for the first service accumulated in Δ+'s first round (GP v0.8.1 eq.
    `accseq`, `accpar`, `accone`): the same i, f and reports as `JAM.accumulate` and `JAM.accSeq`
    compute, with no deferred transfers (the first round has none). -/
def pvmTrace (params : Params) (σ : State) (entropy : List UInt8) (slot : Nat)
    (reports : List WorkReport) (cap : Nat) : Except String Json := do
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
  let some s := ss.head? | throw "no service accumulated in the first round"
  -- JAM.accOne / psiA / psiARun with no transfers
  let iU := r.flatMap fun w => (w.digests.filter (·.service == s)).map fun d =>
    AccumulateInput.operand
      { packageHash := w.spec.packageHash, segmentRoot := w.spec.segmentRoot,
        authorizer := w.authorizerHash, payloadHash := d.payloadHash, gasLimit := d.gasLimit,
        authTrace := w.authTrace, result := d.result }
  let gas := f.getD s 0 + (r.flatMap fun w => (w.digests.filter (·.service == s)).map (·.gasLimit)).sum
  let some a := e.accounts.get? s | throw s!"service {s} is not an account"
  let some code := a.code | throw s!"service {s} has no code"
  let env : AccEnv := { params := params, slot := slot, entropy := entropy, inputs := iU, code := code }
  let x := initImplications e s slot entropy ∅
  let args : ByteArray := ⟨(Codec.nat slot ++ Codec.nat s ++ Codec.nat iU.length).toArray⟩
  let g64 := UInt64.ofNat (min gas (2 ^ 64 - 1))
  let some (p, ω, μ) := PVM.standardInit code args | throw "Y(p, a) = ∅"
  let some P := PVM.Blob.parse? p | throw "the program does not parse"
  let (steps, total, res) := traceRun p P.prepare (accHostFn env) cap (PVM.runMeasure p 5 g64 false + 10 ^ 7)
    5 g64 false ω μ (x, x) (#[], #[]) 0
  let (u, o, _) := PVM.invocationResult g64 res
  -- the model's own answer
  let want := accOne params entropy slot e [] r f s
  if u != want.gasUsed then throw s!"traced gas used {u} ≠ accOne's {want.gasUsed}"
  let (u', o', _) := PVM.psiM code 5 g64 args (accHostFn env) (x, x)
  if u != u' || outS o != outS o' then throw "traced run differs from psiM"
  return obj [("service", num s), ("gasLimit", num gas), ("inputs", num iU.length),
    ("codeHash", str (hx a.codeHash)), ("codeSize", num code.size),
    ("programSize", num p.size),
    ("initialRegs", arr ((List.range 13).map fun k => num (ω.toArray.getD k 0).toNat)),
    ("steps", Json.arr steps.1), ("lastSteps", Json.arr steps.2), ("totalSteps", num total),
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

/-- Export one block: run `stagedImport` and `JAM.importBlockWith`, check they agree with each other
    and with the session's recorded response, and build the JSON. -/
def exportBlock (pk : Pick) (p : Params) (c : Crypto) (chain : Chain) (σ : State) (B : Block)
    (recorded : List UInt8) : Except String Json := do
  let st := stagedImport p c chain σ B
  let real := importBlockWith p c chain σ B
  -- agreement with Υ itself
  match real, st.final, st.failed with
  | .ok (σ', _), some s, none =>
    if s.root != σ'.root || s.serializeList != σ'.serializeList then
      throw s!"{pk.id}: staged state differs from importBlockWith"
  | .error e, none, some (_, _, e') =>
    if !(e == e') then throw s!"{pk.id}: staged error {errS e'} ≠ importBlockWith's {errS e}"
  | _, _, _ => throw s!"{pk.id}: staged and importBlockWith disagree on acceptance"
  -- agreement with the recorded session response (tag 2 = state root, 255 = error)
  let recOk := match real with
    | .ok (σ', _) => tagOf recorded == 2 && recorded.drop 1 == σ'.root
    | .error _ => tagOf recorded == 255
  if !recOk then throw s!"{pk.id}: model's answer differs from the recorded response"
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
  let recordedResp := if tagOf recorded == 255 then
      str (String.fromUTF8? ⟨(recorded.drop 2).toArray⟩ |>.getD "(error)")
    else str (hx (recorded.drop 1))
  return obj [("id", str pk.id), ("label", str pk.label),
    ("source", obj [("repo", str "jam-conformance/jam-fuzzing"),
      ("commit", str "15f206d7e79b3db5f70eea6512766bf7aed665fb"),
      ("path", str s!"fuzz-proto/examples/0.8.1/{pk.session}/{pk.file}")]),
    ("params", str "tiny"), ("block", blockJ B),
    ("preStateRoot", str (hx σ.root)), ("postStateRoot", post),
    ("result", str (if st.failed.isSome then "rejected" else "imported")),
    ("error", match st.failed with
      | some (id, _, e) => obj [("stage", str id), ("error", str (errS e))]
      | none => Json.null),
    ("recordedResponse", recordedResp),
    ("checks", arr [str "staged stages agree with JAM.importBlockWith (state root and T(σ′), or the error)",
      str "JAM.importBlockWith agrees with the response recorded in the session"]),
    ("stages", Json.arr stages), ("stateChanges", total)]

/-! ## Driver -/

def picks : List Pick :=
  [{ id := "ordinary", label := "Ordinary block", session := "no_forks",
     file := "00000002_fuzzer_import_block.bin" },
   { id := "epoch", label := "Epoch change", session := "no_forks",
     file := "00000013_fuzzer_import_block.bin" },
   { id := "rejected", label := "Rejected block", session := "forks",
     file := "00000002_fuzzer_import_block.bin" }]

/-- Replay a session; at each request in `want` (by file name) export the block into `outDir`.
    With `accFirst`, also export the first block that makes reports available (so accumulation
    runs a service), with its PVM trace. Returns the ids written. -/
def runSession (p : Params) (s0 : Session) (dir outDir : System.FilePath) (session : String)
    (want : List Pick) (accFirst : Bool) (cap : Nat) : IO (List String) := do
  let files := ((← dir.readDir).map (·.fileName)).filter (·.endsWith ".bin") |>.qsort (· < ·)
  let reqs := files.filter (fun f => (f.splitOn "_fuzzer_").length == 2)
  let lastWanted := (want.map (·.file)).foldl max ""
  let mut s := s0
  let mut out : List String := []
  let mut accDone := !accFirst
  let err ← IO.getStderr
  let write (id : String) (j : Json) : IO Unit := do
    IO.FS.writeFile (outDir / s!"{id}.json") (j.pretty 100 ++ "\n")
    err.putStrLn s!"exported {id} ({session})"; err.flush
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
          match exportBlock pk p s.crypto chain par.state b recorded with
          | .ok j => write pk.id j; out := out ++ [pk.id]
          | .error e => throw (IO.userError e)
        if !accDone then
          if let .ok (_, t) := importBlockWith p s.crypto chain par.state b then
            if !t.available.isEmpty then
              let pk : Pick :=
                { id := "accumulation", label := "Accumulation of a work report",
                  session := session, file := f }
              err.putStrLn s!"{f}: reports available; exporting"; err.flush
              let j ← match exportBlock pk p s.crypto chain par.state b recorded with
                | .ok j => pure j
                | .error e => throw (IO.userError e)
              -- Ψ_A's inputs: η′₀ (Safrole's posterior entropy) and R, from Υ's own stages
              let st := stagedImport p s.crypto chain par.state b
              let entropy := match st.final with
                | some σ' => σ'.eta.getD 0 []
                | none => []
              err.putStrLn s!"{f}: tracing Ψ_A"; err.flush
              match pvmTrace p par.state entropy b.header.slot t.available cap with
              | .ok tr => write "accumulation" (j.setObjVal! "pvm" tr); out := out ++ ["accumulation"]
              | .error e => throw (IO.userError s!"pvm trace: {e}")
              accDone := true
    let (s', _, _) := s.handle r
    s := s'
  return out

def main (args : List String) : IO UInt32 := do
  let outDir : System.FilePath := args.headD "blockviz-out"
  let root : System.FilePath := (args.drop 1).headD "target/vendor/jam-fuzzing/fuzz-proto/examples/0.8.1"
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

end BlockViz

def main (args : List String) : IO UInt32 := BlockViz.main args

