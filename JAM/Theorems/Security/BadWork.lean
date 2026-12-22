import JAM.Theorems.Security.Authorization

/-!
# Bad work (GP v0.8.1 §10, §11, §12)

Security theorems, tier 1: what the disputes system does to a work report judged bad, stated over
the parametric core `JAM.importBlockWith params c` (and `JAM.importChainWith` for chains of
blocks), for **any** crypto `c`, with no hypothesis but acceptance.

* **Same block** (`newly_judged_cleared`, eq. 10.14): a report newly judged bad or wonky is not
  among the reports the block makes available ($\mathbf{R}$, which §12 accumulates); it is in
  $\rho'$ only if this same block guarantees it; and if it was pending in $\rho$ it is gone from
  $\rho'$ (the duplicate-package check of eqs. 11.40–11.41 keeps the block from guaranteeing it again).
* **Permanent** (`judged_permanent`, eqs. 10.10, 10.15–10.18): along a chain, $\psi_G$, $\psi_B$,
  $\psi_W$ and $\psi_O$ only grow, and no verdict is ever accepted on an already judged report.
* **Offenders** (`culprits_punished`, `offender_never_guarantees`, eqs. 10.6, 10.7, 10.18,
  6.16, 11.21–11.22): every culprit and fault key becomes a new offender; $\psi'_O$ is exactly $\psi_O$
  with them; nobody is punished over a wonky verdict; and a key in $\psi_O$ is the key of no
  guarantee credential in any later block.
* **Honest judge** (`newly_bad_has_honest_judge`, `bad_has_honest_judge`, eq. 10.12): a report
  enters $\psi_B$ only through a bad verdict in which, with at most a third of the judging set
  malicious (quantified inside the conclusion), a validator outside the malicious set signed
  $\mathsf{X}_\bot \frown r$.

**What GP v0.8.1 does not give**, so these theorems do not claim it (`docs/security.md`, "Bad
work"; `docs/upstream-candidates.md`, v0.8.1-A83, A84, A85):
* No equation of §11 or §12 reads $\psi_B$: a report judged bad that was not pending in $\rho$ can be
  guaranteed and accumulated by a later block (or the same one). §10's prose says recording bad
  reports ensures they "are not allowed to be resubmitted".
* Eq. 10.14 clears only $\rho$: a report already in the ready queue $\omega$ is accumulated despite
  a bad verdict. §10's prose says a non-positive verdict cancels "its imminent accumulation".
* A bad verdict needs no culprits: eq. 10.13 asks a fault for each good verdict, and nothing asks a
  culprit for a bad one.

The paper's backstop for both gaps is off-chain: §17.3 and §19 disregard chains that accumulate a
report at least a third of validators judge invalid (`JAM/BestChain.lean`).
-/

namespace JAM.Security

/-! ## Plumbing -/

/-- An accepted block's posterior $\psi'$, $\rho'$ and $\mathbf{R}$ are the ones its transitions gave. -/
theorem importBlockWith_post {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State} {B : Block}
    {t : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', t)) :
    ∃ dOut, disputesTransition params c (disputesInputOf σ) σ.disputes σ.avail
        B.extrinsic.disputes = .ok dOut ∧
      ∃ saf' sOut, safrole params c σ.safrole (safroleInputOf c B dOut.state) = .ok (saf', sOut) ∧
      ∃ avail rhoDD, assurances params c (assurancesInputOf σ B saf') dOut.assignments
        B.extrinsic.assurances = .ok (avail, rhoDD) ∧
      ∃ gOut, guarantees params c (reportsInputOf chain σ B dOut.state saf') σ.accounts rhoDD
        B.extrinsic.guarantees = .ok gOut ∧
      σ'.disputes = dOut.state ∧ σ'.avail = gOut.assignments ∧ t.available = avail := by
  unfold importBlockWith at h
  dsimp only at h
  split at h
  case' h_1 => obtain ⟨_, -, h⟩ := bind_ok h
  all_goals
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨dOut, hd, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨⟨saf', sOut⟩, hs, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨⟨avail, rhoDD⟩, hav, h⟩ := bind_ok h
    obtain ⟨gOut, hg, h⟩ := bind_ok h
    obtain ⟨acc, -, h⟩ := bind_ok h
    obtain ⟨acc2, -, h⟩ := bind_ok h
    cases h
    exact ⟨dOut, mapError_ok hd, saf', sOut, mapError_ok hs, avail, rhoDD, mapError_ok hav, gOut,
      mapError_ok hg, rfl, rfl, rfl⟩

/-- What an accepting disputes transition outputs, and the culprit and fault conditions it checked
    against $\psi'$. -/
theorem disputes_out {params : Params} {crypto : Crypto} {i : DisputesInput} {ψ : DisputesState}
    {ρ : AvailAssignments} {x : Disputes} {o : DisputesOutput}
    (h : disputesTransition params crypto i ψ ρ x = .ok o) :
    ∃ v, verdicts params i x.verdicts = some v ∧
      o.state = disputesPosterior ψ v x ∧ o.assignments = clearNonPositive ρ v ∧
      orderedUniqBy (·.target.toList) x.verdicts = true ∧
      (∀ w ∈ x.verdicts, checkVerdict params crypto i ψ w = .ok ()) ∧
      (∀ cu ∈ x.culprits, (disputesPosterior ψ v x).bad.contains cu.target.toList = true) ∧
      (∀ fl ∈ x.faults,
        ((disputesPosterior ψ v x).bad.contains fl.target.toList ==
          !(disputesPosterior ψ v x).good.contains fl.target.toList) = true ∧
        ((!(disputesPosterior ψ v x).good.contains fl.target.toList) == fl.valid) = true) := by
  unfold disputesTransition at h
  dsimp only at h
  obtain ⟨-, h⟩ := ite_ok_neg h (fun _ h => nomatch h)
  obtain ⟨-, h⟩ := ite_ok_neg h (fun _ h => nomatch h)
  obtain ⟨-, h⟩ := ite_ok_neg h (fun _ h => nomatch h)
  obtain ⟨hord, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨_, hv, h⟩ := bind_ok h
  split at h
  case' h_2 => exact nomatch h
  rename_i v hvs
  obtain ⟨-, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨_, hc, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨_, hf, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  refine ⟨v, hvs, rfl, rfl, hord, forM_ok_mem hv, ?_, ?_⟩
  · intro cu hcu
    have key := forIn_ok_mem (r := _) ?_ hc cu hcu
    · obtain ⟨b, s, hs⟩ := key
      obtain ⟨h0, -⟩ := ite_ok_pos hs (fun _ h => nomatch h)
      exact h0
    · intro x b s hs
      repeat' (first | (split at hs) | (obtain ⟨_, -, hs⟩ := bind_ok hs))
      all_goals first | exact ⟨_, (Except.ok.inj hs).symm⟩ | cases hs
  · intro fl hfl
    have key := forIn_ok_mem (r := _) ?_ hf fl hfl
    · obtain ⟨b, s, hs⟩ := key
      obtain ⟨h0, -⟩ := ite_ok_pos hs (fun _ h => nomatch h)
      simp only [Bool.and_eq_true] at h0
      exact h0
    · intro x b s hs
      repeat' (first | (split at hs) | (obtain ⟨_, -, hs⟩ := bind_ok hs))
      all_goals first | exact ⟨_, (Except.ok.inj hs).symm⟩ | cases hs


theorem mem_of_getD_some {α : Type} {l : List (Option α)} {c : Nat} {p : α}
    (h : l.getD c none = some p) : some p ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hc : l[c]? with
  | none => simp [hc] at h
  | some q =>
    simp only [hc, Option.getD_some] at h
    subst h
    exact List.mem_of_getElem? hc

/-- The assurances transition makes available only reports of $\availassignmentspostjudgment$, and
    $\availassignmentspostassurances$ only keeps entries of it. -/
theorem assurances_out {params : Params} {crypto : Crypto} {i : AssurancesInput}
    {ρ : AvailAssignments} {xs : List Assurance} {R : List WorkReport} {ρ' : AvailAssignments}
    (h : assurances params crypto i ρ xs = .ok (R, ρ')) :
    (∀ w ∈ R, ∃ p, some p ∈ ρ ∧ p.guarantee.report = w) ∧ (∀ p, some p ∈ ρ' → some p ∈ ρ) := by
  unfold assurances at h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  refine ⟨fun w hw => ?_, fun p hp => ?_⟩
  · obtain ⟨c, -, hc⟩ := List.mem_filterMap.1 hw
    split at hc
    · cases hg : ρ.getD c none with
      | none => rw [hg] at hc; cases hc
      | some p =>
        rw [hg] at hc
        simp only [Option.map_some, Option.some.injEq] at hc
        exact ⟨p, mem_of_getD_some hg, hc⟩
    · cases hc
  · obtain ⟨c, -, hc⟩ := List.mem_map.1 hp
    revert hc
    cases hg : ρ.getD c none with
    | none => simp
    | some q =>
      dsimp only
      split
      · simp
      · intro he; cases he; exact mem_of_getD_some hg


/-- An accepting guarantees transition: no guaranteed report's package is in the known set
    (prior $\rho$, $\beta$, $\xi$, $\omega$), and every entry of $\availassignmentspostguarantees$ is
    either a guarantee of the extrinsic or an entry of $\availassignmentspostassurances$. -/
theorem guarantees_out {params : Params} {crypto : Crypto} {i : ReportsInput} {δ : Accounts}
    {ρ : AvailAssignments} {xs : List Guarantee} {o : ReportsOutput}
    (h : guarantees params crypto i δ ρ xs = .ok o) :
    (∀ g ∈ xs, i.known.contains g.report.spec.packageHash.toList = false) ∧
    (∀ a, some a ∈ o.assignments → a.guarantee ∈ xs ∨ some a ∈ ρ) := by
  unfold guarantees at h
  dsimp only at h
  obtain ⟨-, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨_, hl, h⟩ := bind_ok h
  cases h
  refine ⟨fun g hg => ?_, fun a ha => ?_⟩
  · have key := forIn_ok_mem (r := _) ?_ hl g.report (List.mem_map_of_mem hg)
    · obtain ⟨b, s, hs⟩ := key
      obtain ⟨_, -, hs⟩ := bind_ok hs
      obtain ⟨-, hs⟩ := ite_ok_pos hs (fun _ h => nomatch h)
      obtain ⟨-, hs⟩ := ite_ok_pos hs (fun _ h => nomatch h)
      revert hs
      cases i.known.contains g.report.spec.packageHash.toList
      · intro; rfl
      · intro hs; exact nomatch hs
    · intro x b s hs
      repeat' (first | (split at hs) | (obtain ⟨_, -, hs⟩ := bind_ok hs))
      all_goals first | exact ⟨_, (Except.ok.inj hs).symm⟩ | cases hs
  · obtain ⟨c, hc, he⟩ := List.mem_mapIdx.1 ha
    revert he
    split
    · rename_i g hf
      intro he; cases he
      exact .inl (List.mem_of_find?_eq_some hf)
    · intro he; rw [← he]; exact .inr (List.getElem_mem _)


theorem octetSet_contains_false {s : OctetSet} {k : List UInt8} :
    s.contains k = false ↔ k ∉ s := by
  rw [← Std.ExtTreeSet.contains_iff_mem]; cases s.contains k <;> simp

/-! ## Verdicts -/

theorem outcome_beq_iff {a b : Outcome} : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h

/-- $\{r \mid (r, o) \in \mathbf{v}\}$, as membership. -/
theorem mem_judgedAs {v : List (List UInt8 × Outcome)} {o : Outcome} {r : List UInt8} :
    r ∈ judgedAs v o ↔ (r, o) ∈ v := by
  unfold judgedAs
  rw [Std.ExtTreeSet.mem_ofList, List.contains_iff_mem]
  simp only [List.mem_map, List.mem_filter, outcome_beq_iff]
  constructor
  · rintro ⟨⟨r', o'⟩, ⟨hm, rfl⟩, rfl⟩; exact hm
  · intro hm; exact ⟨(r, o), ⟨hm, rfl⟩, rfl⟩

theorem mem_posterior_bad {ψ : DisputesState} {v : List (List UInt8 × Outcome)} {x : Disputes}
    {r : List UInt8} : r ∈ (disputesPosterior ψ v x).bad ↔ r ∈ ψ.bad ∨ (r, .bad) ∈ v := by
  simp only [disputesPosterior, Std.ExtTreeSet.union_eq, Std.ExtTreeSet.mem_union_iff, mem_judgedAs]

theorem mem_posterior_good {ψ : DisputesState} {v : List (List UInt8 × Outcome)} {x : Disputes}
    {r : List UInt8} : r ∈ (disputesPosterior ψ v x).good ↔ r ∈ ψ.good ∨ (r, .good) ∈ v := by
  simp only [disputesPosterior, Std.ExtTreeSet.union_eq, Std.ExtTreeSet.mem_union_iff, mem_judgedAs]

theorem mem_posterior_wonky {ψ : DisputesState} {v : List (List UInt8 × Outcome)} {x : Disputes}
    {r : List UInt8} : r ∈ (disputesPosterior ψ v x).wonky ↔ r ∈ ψ.wonky ∨ (r, .wonky) ∈ v := by
  simp only [disputesPosterior, Std.ExtTreeSet.union_eq, Std.ExtTreeSet.mem_union_iff, mem_judgedAs]

theorem mem_posterior_offenders {ψ : DisputesState} {v : List (List UInt8 × Outcome)} {x : Disputes}
    {k : List UInt8} : k ∈ (disputesPosterior ψ v x).offenders ↔
      k ∈ ψ.offenders ∨ (∃ cu ∈ x.culprits, cu.key.toList = k) ∨
        (∃ fl ∈ x.faults, fl.key.toList = k) := by
  simp only [disputesPosterior, Std.ExtTreeSet.union_eq, Std.ExtTreeSet.mem_union_iff,
    Std.ExtTreeSet.mem_ofList, List.contains_iff_mem, List.mem_map, or_assoc]

/-- Each entry $(r, o)$ of $\mathbf{v}$ comes from a verdict of $\mathbf{E}_V$ for $r$ with outcome $o$. -/
theorem verdicts_mem {params : Params} {i : DisputesInput} {xv : List Verdict}
    {v : List (List UInt8 × Outcome)} (h : verdicts params i xv = some v) :
    ∀ p ∈ v, ∃ w ∈ xv, w.target.toList = p.1 ∧
      verdictOutcome (judgeKeys params i w.age).length w.votes = some p.2 := by
  unfold verdicts at h
  induction xv generalizing v with
  | nil => simp at h; subst h; simp
  | cons w ws ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hw : verdictOutcome (judgeKeys params i w.age).length w.votes with
    | none => simp [hw] at h
    | some o =>
      simp only [hw, Option.map_some] at h
      cases hws : ws.mapM (fun v => (verdictOutcome (judgeKeys params i v.age).length v.votes).map
          (v.target.toList, ·)) with
      | none => simp [hws] at h
      | some vs =>
        simp only [hws, pure, Option.some.injEq] at h
        subst h
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨w, List.mem_cons_self .., rfl, hw⟩
        · obtain ⟨w', hw', h1, h2⟩ := ih hws p hp
          exact ⟨w', List.mem_cons_of_mem _ hw', h1, h2⟩

theorem orderedUniqBy_pairwise {α : Type} {key : α → List UInt8} {l : List α}
    (h : orderedUniqBy key l = true) : l.Pairwise (fun a b => key a < key b) := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => exact List.pairwise_singleton _ _
    | cons y ys =>
      simp only [orderedUniqBy, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih' := ih h.2
      refine List.Pairwise.cons (fun b hb => ?_) ih'
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h.1
      · exact List.lt_trans h.1 (List.rel_of_pairwise_cons ih' hb)

/-- Two members of a list ordered and unique by a key, with the same key, are equal. -/
theorem eq_of_orderedUniqBy {α : Type} {key : α → List UInt8} {l : List α}
    (h : orderedUniqBy key l = true) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (he : key a = key b) :
    a = b := by
  have hp := orderedUniqBy_pairwise h
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have hxs := hp.of_cons
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      · have := List.rel_of_pairwise_cons hp hb'
        rw [he] at this; exact absurd this (List.lt_irrefl _)
    rcases List.mem_cons.1 hb with rfl | hb'
    · have := List.rel_of_pairwise_cons hp ha'
      rw [he] at this; exact absurd this (List.lt_irrefl _)
    · cases xs with
      | nil => cases ha'
      | cons y ys =>
        simp only [orderedUniqBy, Bool.and_eq_true] at h
        exact ih h.2 ha' hb' hxs

/-- In an accepted disputes extrinsic, a report hash has at most one outcome in $\mathbf{v}$. -/
theorem verdicts_outcome_unique {params : Params} {i : DisputesInput} {xv : List Verdict}
    {v : List (List UInt8 × Outcome)} (h : verdicts params i xv = some v)
    (hord : orderedUniqBy (·.target.toList) xv = true) {r : List UInt8} {o₁ o₂ : Outcome}
    (h₁ : (r, o₁) ∈ v) (h₂ : (r, o₂) ∈ v) : o₁ = o₂ := by
  obtain ⟨w₁, hw₁, ht₁, ho₁⟩ := verdicts_mem h _ h₁
  obtain ⟨w₂, hw₂, ht₂, ho₂⟩ := verdicts_mem h _ h₂
  have := eq_of_orderedUniqBy hord hw₁ hw₂ (ht₁.trans ht₂.symm)
  subst this
  rw [ho₁] at ho₂; exact Option.some.inj ho₂

/-- An accepted verdict's report was not judged before: $r \notin \psi_G \cup \psi_B \cup \psi_W$
    (GP v0.8.1 eq. 10.10). -/
theorem checkVerdict_fresh {params : Params} {crypto : Crypto} {i : DisputesInput}
    {ψ : DisputesState} {w : Verdict} (h : checkVerdict params crypto i ψ w = .ok ()) :
    w.target.toList ∉ ψ.good ∧ w.target.toList ∉ ψ.bad ∧ w.target.toList ∉ ψ.wonky := by
  unfold checkVerdict at h
  dsimp only at h
  obtain ⟨-, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨-, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨-, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨h4, -⟩ := ite_ok_neg h (fun _ h => nomatch h)
  simp only [Bool.or_eq_true, Std.ExtTreeSet.contains_iff_mem, not_or] at h4
  exact ⟨h4.1.1, h4.1.2, h4.2⟩

/-- $\availassignmentspostjudgment$ keeps only entries of $\rho$ whose report has no bad or wonky
    verdict in $\mathbf{v}$ (GP v0.8.1 eq. 10.14). -/
theorem clearNonPositive_mem {ρ : AvailAssignments} {v : List (List UInt8 × Outcome)}
    {a : AvailAssignment} (h : some a ∈ clearNonPositive ρ v) :
    some a ∈ ρ ∧ (hashL a.guarantee.report.encode, .bad) ∉ v ∧
      (hashL a.guarantee.report.encode, .wonky) ∉ v := by
  unfold clearNonPositive at h
  obtain ⟨b, hb, he⟩ := List.mem_map.1 h
  cases b with
  | none => cases he
  | some a' =>
    dsimp only at he
    split at he
    · cases he
    · rename_i hn
      cases he
      refine ⟨hb, fun hm => hn ?_, fun hm => hn ?_⟩
      · exact List.any_eq_true.2 ⟨_, hm, by simp [hashL]; exact .inl rfl⟩
      · exact List.any_eq_true.2 ⟨_, hm, by simp [hashL]; exact .inr rfl⟩


/-- A report hash newly in $\psi'_B$ (or $\psi'_W$) has a bad (or wonky) verdict in the block's $\mathbf{v}$. -/
theorem newly_judged_verdict {ψ : DisputesState} {v : List (List UInt8 × Outcome)} {x : Disputes}
    {r : List UInt8}
    (hr : (r ∈ (disputesPosterior ψ v x).bad ∧ r ∉ ψ.bad) ∨
      (r ∈ (disputesPosterior ψ v x).wonky ∧ r ∉ ψ.wonky)) :
    (r, .bad) ∈ v ∨ (r, .wonky) ∈ v := by
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases mem_posterior_bad.1 h1 with h | h
    · exact absurd h h2
    · exact .inl h
  · rcases mem_posterior_wonky.1 h1 with h | h
    · exact absurd h h2
    · exact .inr h

/-! ## 1. A bad or wonky verdict clears the report from $\rho$ (GP v0.8.1 eq. 10.14) -/

/-- **A non-positive verdict cancels the report's pending availability.** Let `r` be a report hash
    that an accepted block newly puts in $\psi'_B$ or $\psi'_W$ (so the block has a bad or wonky
    verdict on it). Then:
    * (a) no report the block makes available ($\mathbf{R}$, which §12 accumulates) has hash `r`;
    * (b) an entry of $\rho'$ whose report has hash `r` is a guarantee of this same block;
    * (c) a report pending in the prior $\rho$ with hash `r` is not in $\rho'$: the verdict removes
      it (eq. 10.14), and the same block cannot guarantee it again, because its package is in the
      known set of eqs. 11.40–11.41 (prior $\rho$).

    Not claimed (the paper does not give it): that `r` cannot be guaranteed by a later block, or in
    this block when it was not pending (v0.8.1-A83); and that a report with hash `r` already waiting
    in the ready queue $\omega$ is not accumulated (eq. 10.14 clears only $\rho$; v0.8.1-A84). See
    `docs/security.md`. -/
theorem newly_judged_cleared {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State}
    {B : Block} {t : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', t))
    (r : List UInt8)
    (hr : (r ∈ σ'.disputes.bad ∧ r ∉ σ.disputes.bad) ∨
      (r ∈ σ'.disputes.wonky ∧ r ∉ σ.disputes.wonky)) :
    (∀ w ∈ t.available, hashL w.encode ≠ r) ∧
    (∀ a, some a ∈ σ'.avail → hashL a.guarantee.report.encode = r →
      a.guarantee ∈ B.extrinsic.guarantees) ∧
    (∀ a, some a ∈ σ.avail → hashL a.guarantee.report.encode = r →
      ∀ a', some a' ∈ σ'.avail → a'.guarantee.report ≠ a.guarantee.report) := by
  obtain ⟨dOut, hd, saf', sOut, -, avail, rhoDD, hav, gOut, hg, hσd, hσa, ht⟩ :=
    importBlockWith_post h
  obtain ⟨v, -, hst, hasg, -, -, -, -⟩ := disputes_out hd
  rw [hσd, hst] at hr
  have hrv := newly_judged_verdict hr
  have cleared : ∀ a, some a ∈ dOut.assignments → hashL a.guarantee.report.encode ≠ r := by
    intro a ha he
    rw [hasg] at ha
    obtain ⟨-, hb, hw⟩ := clearNonPositive_mem ha
    rw [he] at hb hw
    rcases hrv with h' | h'
    · exact hb h'
    · exact hw h'
  obtain ⟨hR, hρ⟩ := assurances_out hav
  obtain ⟨hknown, hnew⟩ := guarantees_out hg
  have hb : ∀ a, some a ∈ σ'.avail → hashL a.guarantee.report.encode = r →
      a.guarantee ∈ B.extrinsic.guarantees := by
    intro a ha he
    rw [hσa] at ha
    rcases hnew a ha with h' | h'
    · exact h'
    · exact absurd he (cleared a (hρ a h'))
  refine ⟨fun w hw he => ?_, hb, fun a ha he a' ha' heq => ?_⟩
  · rw [ht] at hw
    obtain ⟨p, hp, rfl⟩ := hR w hw
    exact cleared p hp he
  · have hg' := hb a' ha' (by rw [heq]; exact he)
    have hk := hknown _ hg'
    rw [heq] at hk
    simp [reportsInputOf, knownPackages] at hk
    exact hk.2.2.2 (some a) ha a rfl rfl


/-! ## Chains of blocks -/

/-- The state after importing the blocks `pre` from `σ` with the retained headers `ch`, or `none`
    if one is rejected. -/
def stateAfter (params : Params) (c : Crypto) (ch : Chain) (σ : State) (pre : List Block) :
    Option State :=
  match importChainWith params c ch σ pre with
  | .ok (σ', _) => some σ'
  | .error _ => none

/-- The retained headers after importing `pre`. -/
def chainAfter (ch : Chain) (pre : List Block) : Chain := ⟨ch.ancestors ++ pre.map (·.header)⟩

theorem importChainWith_cons_ok_iff {params : Params} {c : Crypto} {ch : Chain} {σ : State}
    {B : Block} {Bs : List Block} {r : State × List ImportTrace}
    (h : importChainWith params c ch σ (B :: Bs) = .ok r) :
    ∃ σ' t, importBlockWith params c ch σ B = .ok (σ', t) ∧
      ∃ ts, importChainWith params c ⟨ch.ancestors ++ [B.header]⟩ σ' Bs = .ok (r.1, ts) := by
  cases hB : importBlockWith params c ch σ B with
  | error e => rw [importChainWith_cons_error Bs hB] at h; cases h
  | ok p =>
    obtain ⟨σ', t⟩ := p
    rw [importChainWith_cons_ok Bs hB] at h
    cases hr : importChainWith params c ⟨ch.ancestors ++ [B.header]⟩ σ' Bs with
    | error e => rw [hr] at h; cases h
    | ok q =>
      rw [hr] at h; cases h
      exact ⟨σ', t, rfl, q.2, by rw [hr]⟩

/-- An accepted chain splits at any point: its prefix is accepted, and the rest is accepted from
    the prefix's state. -/
theorem importChainWith_append_ok {params : Params} {c : Crypto} :
    ∀ {ch : Chain} {σ : State} {pre post : List Block} {r : State × List ImportTrace},
    importChainWith params c ch σ (pre ++ post) = .ok r →
    ∃ σp tp, importChainWith params c ch σ pre = .ok (σp, tp) ∧
      ∃ ts, importChainWith params c (chainAfter ch pre) σp post = .ok (r.1, ts)
  | ch, σ, [], post, r, h => ⟨σ, [], rfl, r.2, by simpa [chainAfter] using h⟩
  | ch, σ, B :: pre, post, r, h => by
    obtain ⟨σ', t, hB, ts, hr⟩ := importChainWith_cons_ok_iff h
    obtain ⟨σp, tp, hp, ts', hq⟩ := importChainWith_append_ok hr
    refine ⟨σp, t :: tp, ?_, ts', ?_⟩
    · rw [importChainWith_cons_ok pre hB, hp]; rfl
    · simpa [chainAfter] using hq

/-- $\psi \subseteq \psi'$ componentwise: every judged report and every offender stays. -/
def judgedGrows (ψ ψ' : DisputesState) : Prop :=
  (∀ r ∈ ψ.good, r ∈ ψ'.good) ∧ (∀ r ∈ ψ.bad, r ∈ ψ'.bad) ∧ (∀ r ∈ ψ.wonky, r ∈ ψ'.wonky) ∧
    (∀ k ∈ ψ.offenders, k ∈ ψ'.offenders)

theorem judgedGrows.trans {ψ₁ ψ₂ ψ₃ : DisputesState} (h₁ : judgedGrows ψ₁ ψ₂)
    (h₂ : judgedGrows ψ₂ ψ₃) : judgedGrows ψ₁ ψ₃ :=
  ⟨fun r hr => h₂.1 r (h₁.1 r hr), fun r hr => h₂.2.1 r (h₁.2.1 r hr),
    fun r hr => h₂.2.2.1 r (h₁.2.2.1 r hr), fun k hk => h₂.2.2.2 k (h₁.2.2.2 k hk)⟩

theorem judgedGrows.refl (ψ : DisputesState) : judgedGrows ψ ψ :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- One accepted block: $\psi$ grows (eqs. 10.15–10.18), and none of its verdicts is on a report
    already judged (eq. 10.10). -/
theorem block_judged {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State} {B : Block}
    {t : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', t)) :
    judgedGrows σ.disputes σ'.disputes ∧
    ∀ w ∈ B.extrinsic.disputes.verdicts, w.target.toList ∉ σ.disputes.good ∧
      w.target.toList ∉ σ.disputes.bad ∧ w.target.toList ∉ σ.disputes.wonky := by
  obtain ⟨dOut, hd, -, -, -, -, -, -, -, -, hσd, -, -⟩ := importBlockWith_post h
  obtain ⟨v, -, hst, -, -, hcv, -, -⟩ := disputes_out hd
  rw [hσd, hst]
  refine ⟨⟨fun r hr => mem_posterior_good.2 (.inl hr), fun r hr => mem_posterior_bad.2 (.inl hr),
    fun r hr => mem_posterior_wonky.2 (.inl hr), fun k hk => mem_posterior_offenders.2 (.inl hk)⟩,
    fun w hw => checkVerdict_fresh (hcv w hw)⟩

/-! ## 2. Judgments are permanent -/

/-- **Once judged, always judged.** Along an accepted chain of blocks, the good, bad and wonky sets
    and the offenders only grow, and no block carries a verdict on a report that was already judged
    at the start (GP v0.8.1 eqs. 10.10, 10.15–10.18). So a report in $\psi_B$ stays there and can
    never be judged good or wonky later; a key in $\psi_O$ stays there. -/
theorem judged_permanent {params : Params} {c : Crypto} :
    ∀ {ch : Chain} {σ σn : State} {Bs : List Block} {ts : List ImportTrace},
    importChainWith params c ch σ Bs = .ok (σn, ts) →
    judgedGrows σ.disputes σn.disputes ∧
    ∀ B ∈ Bs, ∀ w ∈ B.extrinsic.disputes.verdicts, w.target.toList ∉ σ.disputes.good ∧
      w.target.toList ∉ σ.disputes.bad ∧ w.target.toList ∉ σ.disputes.wonky
  | ch, σ, σn, [], ts, h => by
    cases h; exact ⟨judgedGrows.refl _, fun _ h => nomatch h⟩
  | ch, σ, σn, B :: Bs, ts, h => by
    obtain ⟨σ', t, hB, ts', hr⟩ := importChainWith_cons_ok_iff h
    obtain ⟨hg, hf⟩ := block_judged hB
    obtain ⟨hg', hf'⟩ := judged_permanent hr
    refine ⟨judgedGrows.trans hg hg', fun B' hB' w hw => ?_⟩
    rcases List.mem_cons.1 hB' with rfl | hB'
    · exact hf w hw
    · obtain ⟨h1, h2, h3⟩ := hf' B' hB' w hw
      exact ⟨fun h => h1 (hg.1 _ h), fun h => h2 (hg.2.1 _ h), fun h => h3 (hg.2.2.1 _ h)⟩


/-! ## 3. Offenders (GP v0.8.1 eqs. 10.6, 10.7, 10.18) -/

/-- A report with a wonky verdict in the block is in neither $\psi'_B$ nor $\psi'_G$. -/
theorem wonky_not_bad_good {params : Params} {crypto : Crypto} {i : DisputesInput}
    {ψ : DisputesState} {x : Disputes} {v : List (List UInt8 × Outcome)}
    (hvs : verdicts params i x.verdicts = some v)
    (hord : orderedUniqBy (·.target.toList) x.verdicts = true)
    (hcv : ∀ w ∈ x.verdicts, checkVerdict params crypto i ψ w = .ok ())
    {r : List UInt8} (hw : (r, .wonky) ∈ v) :
    r ∉ (disputesPosterior ψ v x).bad ∧ r ∉ (disputesPosterior ψ v x).good := by
  obtain ⟨w, hwm, hwt, -⟩ := verdicts_mem hvs _ hw
  obtain ⟨hfg, hfb, -⟩ := checkVerdict_fresh (hcv w hwm)
  dsimp only at hwt
  rw [hwt] at hfg hfb
  refine ⟨fun hb => ?_, fun hg => ?_⟩
  · rcases mem_posterior_bad.1 hb with h | h
    · exact hfb h
    · exact nomatch verdicts_outcome_unique hvs hord h hw
  · rcases mem_posterior_good.1 hg with h | h
    · exact hfg h
    · exact nomatch verdicts_outcome_unique hvs hord h hw

/-- **Culprits and faults are punished.** In an accepted block:
    * every culprit $(r, f, s)$ names a report in $\psi'_B$, and its key $f$ is a new offender: in
      $\psi'_O$, not in $\psi_O$, an Ed25519 key of $\lambda \cup \kappa$, and $s$ verifies over
      $\mathsf{X}_G \frown r$ (a guarantee of $r$);
    * every fault's key is likewise a new offender of $\lambda \cup \kappa$, and its signature
      verifies over $\mathsf{X}_v \frown r$;
    * $\psi'_O$ is exactly $\psi_O$ with the culprits' and faults' keys (eq. 10.18);
    * no culprit or fault names a report this block judges wonky: nobody is punished over a wonky
      verdict.

    Not claimed: that a bad verdict comes with culprits. GP v0.8.1 requires a fault for each good
    verdict (eq. 10.13) but no culprit for a bad one (v0.8.1-A85). -/
theorem culprits_punished {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State}
    {B : Block} {t : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', t)) :
    (∀ x ∈ B.extrinsic.disputes.culprits,
      x.target.toList ∈ σ'.disputes.bad ∧ x.key.toList ∈ σ'.disputes.offenders ∧
      x.key.toList ∉ σ.disputes.offenders ∧
      x.key.toList ∈ σ.prev.map ValidatorKey.ed ++ σ.active.map ValidatorKey.ed ∧
      c.edVerify x.key.toList (Xguarantee ++ x.target.toList) x.signature.toList = true) ∧
    (∀ x ∈ B.extrinsic.disputes.faults,
      x.key.toList ∈ σ'.disputes.offenders ∧ x.key.toList ∉ σ.disputes.offenders ∧
      x.key.toList ∈ σ.prev.map ValidatorKey.ed ++ σ.active.map ValidatorKey.ed ∧
      c.edVerify x.key.toList (Xvalidif x.valid ++ x.target.toList) x.signature.toList = true) ∧
    (∀ k, k ∈ σ'.disputes.offenders ↔ k ∈ σ.disputes.offenders ∨
      (∃ x ∈ B.extrinsic.disputes.culprits, x.key.toList = k) ∨
      (∃ x ∈ B.extrinsic.disputes.faults, x.key.toList = k)) ∧
    (∀ r, r ∈ σ'.disputes.wonky → r ∉ σ.disputes.wonky →
      (∀ x ∈ B.extrinsic.disputes.culprits, x.target.toList ≠ r) ∧
      (∀ x ∈ B.extrinsic.disputes.faults, x.target.toList ≠ r)) := by
  obtain ⟨dOut, hd, -, -, -, -, -, -, -, -, hσd, -, -⟩ := importBlockWith_post h
  obtain ⟨v, hvs, hst, -, hord, hcv, hcul, hflt⟩ := disputes_out hd
  obtain ⟨-, hc, hf⟩ := disputes_ok hd
  rw [hσd, hst]
  have hkeys : ∀ k, (offenceKeys (disputesInputOf σ) σ.disputes).contains k = true →
      k ∉ σ.disputes.offenders ∧
        k ∈ σ.prev.map ValidatorKey.ed ++ σ.active.map ValidatorKey.ed := by
    intro k hk
    simp only [offenceKeys, disputesInputOf, List.contains_iff_mem, List.mem_filter,
      Bool.not_eq_true', octetSet_contains_false] at hk
    exact ⟨hk.2, hk.1⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun k => mem_posterior_offenders, fun r hr hr' => ?_⟩
  · obtain ⟨h1, h2⟩ := hc x hx
    obtain ⟨h3, h4⟩ := hkeys _ h1
    exact ⟨Std.ExtTreeSet.contains_iff_mem.1 (hcul x hx),
      mem_posterior_offenders.2 (.inr (.inl ⟨x, hx, rfl⟩)), h3, h4, h2⟩
  · obtain ⟨h1, h2⟩ := hf x hx
    obtain ⟨h3, h4⟩ := hkeys _ h1
    exact ⟨mem_posterior_offenders.2 (.inr (.inr ⟨x, hx, rfl⟩)), h3, h4, h2⟩
  · have hw : (r, .wonky) ∈ v := by
      rcases mem_posterior_wonky.1 hr with h | h
      · exact absurd h hr'
      · exact h
    obtain ⟨hnb, hng⟩ := wonky_not_bad_good hvs hord hcv hw
    refine ⟨fun x hx he => ?_, fun x hx he => ?_⟩
    · have := hcul x hx
      rw [he, Std.ExtTreeSet.contains_iff_mem] at this
      exact hnb this
    · have := (hflt x hx).1
      rw [he] at this
      rw [octetSet_contains_false.2 hnb,
        octetSet_contains_false.2 hng] at this
      exact nomatch this


/-- In an accepted block, no guarantee credential's key (as `guaranteeClaims` extracts it) is a
    prior offender: $\mathbf{M}$ and $\mathbf{M}^\ast$ are built with $\Phi(\cdot)$ against
    $\psi'_O \supseteq \psi_O$ (GP v0.8.1 eqs. 6.16, 11.21–11.22). -/
theorem guarantor_not_offender {params : Params} {c : Crypto} {chain : Chain} {σ : State}
    {B : Block} {r : State × ImportTrace} (h : importBlockWith params c chain σ B = .ok r) :
    ∀ t ∈ guaranteeClaims params c chain σ B, t.key ∉ σ.disputes.offenders := by
  obtain ⟨dOut, saf', hmid, hall⟩ := guarantees_authorized h
  obtain ⟨dOut', saf'', -, hmid', hd, -⟩ := midState_of_import h
  rw [hmid] at hmid'
  cases hmid'
  obtain ⟨v, -, hst, -⟩ := disputes_out hd
  intro t ht hk
  simp only [guaranteeClaims, hmid, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨g, hg, ⟨vi, s⟩, hvs, rfl⟩ := ht
  obtain ⟨-, -, -, hc⟩ := hall g hg
  obtain ⟨-, -, hkey, hno, -⟩ := hc (vi, s) hvs
  dsimp only at hk hkey hno
  rw [hkey] at hk
  apply hno
  rw [Std.ExtTreeSet.contains_iff_mem, hst]
  exact mem_posterior_offenders.2 (.inl hk)

/-- **Offenders never guarantee again.** Along an accepted chain, a key in $\psi_O$ at the start
    is the key of no guarantee credential in any later block: for every split
    `Bs = pre ++ B :: post`, the state $\sigma_p$ after `pre` exists and no claim that
    `guaranteeClaims` extracts from $(\sigma_p, B)$ has that key. (With `guaranteeClaims_valid`:
    every credential's signature verifies under its claim's key.) -/
theorem offender_never_guarantees {params : Params} {c : Crypto} {ch : Chain} {σ σn : State}
    {Bs : List Block} {ts : List ImportTrace} (h : importChainWith params c ch σ Bs = .ok (σn, ts))
    {k : List UInt8} (hk : k ∈ σ.disputes.offenders) :
    ∀ pre B post, Bs = pre ++ B :: post →
      ∃ σp, stateAfter params c ch σ pre = some σp ∧
        ∀ t ∈ guaranteeClaims params c (chainAfter ch pre) σp B, t.key ≠ k := by
  intro pre B post hs
  subst hs
  obtain ⟨σp, tp, hp, ts', hq⟩ := importChainWith_append_ok h
  obtain ⟨σ', t, hB, -, -⟩ := importChainWith_cons_ok_iff hq
  refine ⟨σp, by simp [stateAfter, hp], fun t' ht' he => ?_⟩
  have hk' := (judged_permanent hp).1.2.2.2 k hk
  exact guarantor_not_offender hB t' ht' (he ▸ hk')

/-! ## 4. Bad verdicts have an honest judge -/

/-- The honest-judge conclusion for a report hash `r` newly bad in an accepted block $(\sigma, B)$:
    a verdict of $\mathbf{E}_V$ on `r` with outcome bad, which for every set `bad` of at most a third
    of its judging set's validator indices has a judgment "invalid" from a validator outside `bad`,
    whose signature verifies under that validator's key over $\mathsf{X}_\bot \frown r$. -/
def HonestlyJudgedBad (params : Params) (c : Crypto) (σ : State) (B : Block) (r : List UInt8) :
    Prop :=
  ∃ w ∈ B.extrinsic.disputes.verdicts, w.target.toList = r ∧
    verdictOutcome (judgeKeys params (disputesInputOf σ) w.age).length w.votes = some .bad ∧
    ∀ bad : List Nat, 3 * bad.length ≤ (judgeKeys params (disputesInputOf σ) w.age).length →
      ∃ j ∈ w.votes, j.valid = false ∧ j.index ∉ bad ∧
        c.edVerify ((judgeKeys params (disputesInputOf σ) w.age).getD j.index [])
          (Xinvalid ++ r) j.signature.toList = true

/-- **A report becomes bad only through an honest negative judgment.** If an accepted block newly
    puts `r` in $\psi'_B$, the block has a bad verdict on `r`, and with at most a third of that
    verdict's judging set malicious (any `bad` list of indices, quantified in the conclusion), some
    validator outside `bad` signed $\mathsf{X}_\bot \frown r$. Read with the reduction: either an honest
    validator judged `r` invalid, or that signature is a forgery (GP v0.8.1 §10.2, eq. 10.12). -/
theorem newly_bad_has_honest_judge {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State}
    {B : Block} {t : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', t))
    {r : List UInt8} (hr : r ∈ σ'.disputes.bad) (hr' : r ∉ σ.disputes.bad) :
    HonestlyJudgedBad params c σ B r := by
  obtain ⟨dOut, hd, -, -, -, -, -, -, -, -, hσd, -, -⟩ := importBlockWith_post h
  obtain ⟨v, hvs, hst, -⟩ := disputes_out hd
  rw [hσd, hst] at hr
  have hb : (r, .bad) ∈ v := by
    rcases mem_posterior_bad.1 hr with h' | h'
    · exact absurd h' hr'
    · exact h'
  obtain ⟨w, hw, hwt, hwo⟩ := verdicts_mem hvs _ hb
  dsimp only at hwt hwo
  refine ⟨w, hw, hwt, hwo, fun bad hbad => ?_⟩
  obtain ⟨j, hj, hjv, hjb⟩ := (verdict_has_honest_judge h w hw bad hbad).2 hwo
  obtain ⟨-, -, -, -, hsig⟩ := verdicts_authorized h w hw
  obtain ⟨-, hs⟩ := hsig j hj
  rw [hjv, hwt] at hs
  exact ⟨j, hj, hjv, hjb, hs⟩

/-- Chain form: if `r` is in $\psi_B$ at the end of an accepted chain but not at the start, some
    block `B` of it (after the prefix `pre`, on the state $\sigma_p$) newly put `r` in $\psi_B$, and
    `HonestlyJudgedBad` holds for it. -/
theorem bad_has_honest_judge {params : Params} {c : Crypto} :
    ∀ {ch : Chain} {σ σn : State} {Bs : List Block} {ts : List ImportTrace},
    importChainWith params c ch σ Bs = .ok (σn, ts) →
    ∀ {r : List UInt8}, r ∈ σn.disputes.bad → r ∉ σ.disputes.bad →
    ∃ pre B post σp, Bs = pre ++ B :: post ∧ stateAfter params c ch σ pre = some σp ∧
      r ∉ σp.disputes.bad ∧ HonestlyJudgedBad params c σp B r
  | ch, σ, σn, [], ts, h, r, hr, hr' => by cases h; exact absurd hr hr'
  | ch, σ, σn, B :: Bs, ts, h, r, hr, hr' => by
    obtain ⟨σ', t, hB, ts', hq⟩ := importChainWith_cons_ok_iff h
    by_cases hm : r ∈ σ'.disputes.bad
    · exact ⟨[], B, Bs, σ, rfl, by simp [stateAfter, importChainWith_nil], hr',
        newly_bad_has_honest_judge hB hm hr'⟩
    · obtain ⟨pre, B', post, σp, hs, hp, hn, hj⟩ := bad_has_honest_judge hq hr hm
      refine ⟨B :: pre, B', post, σp, by rw [hs]; rfl, ?_, hn, hj⟩
      simp only [stateAfter] at hp ⊢
      rw [importChainWith_cons_ok pre hB]
      revert hp
      cases importChainWith params c ⟨ch.ancestors ++ [B.header]⟩ σ' pre with
      | error e => intro hp; cases hp
      | ok q => intro hp; exact hp

end JAM.Security
