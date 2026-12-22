import AuditProofs.Soundness

/-!
# Audit soundness under adaptive crashes: the later tranches (GP v0.8.1 §17.3)

`audit_escape_tranche0` assumes synchrony (H2): every honest tranche-0 auditor's negative judgment
arrives. ELVES's adversary (ePrint 2024/961, 2024-06-14, §4 p. 8) can also crash honest validators
*fully adaptively*: an honest auditor "will make the announce and become crash corrupted
immediately, thus becoming a no-show" (§6.3.3, proof of Lemma 3, p. 14). GP's later tranches (eq.
`latertranches`) answer this. Each validator draws $\mathcal{E}_2^{-1}(\mathcal{Y}(s_n(w))_{0\ldots+2})$
and audits $w$ in tranche $n$ when
$|\kappa| \cdot \mathcal{E}_2^{-1}(\ldots) < 65536 \cdot \mathsf{F} \cdot m$, with $m$ the no-shows of
tranche $n - 1$ and $\mathsf{F} = 2$ (`JAM.Auditing.laterSelected`).

This module bounds the probability that a bad report counts as audited when crashes are adaptive.
The proof follows ELVES Lemma 3's chain reaction, made exact and finite for GP's rule:

* `chain … n` is a set of honest validators that certainly announce $w$ in tranche $n$, defined from
  the draws and the crash sets alone (`chain_subset_ann`). It starts with the honest tranche-0
  auditors. Each later tranche uses the number of honest announcers of the tranche before as its
  no-show count. Honest validators never judge a bad report valid, so every honest announcer of
  tranche $n - 1$ is a no-show at tranche $n$.
* If a view counts $w$ as audited, then `chain` is empty at the current tranche, and every earlier
  chain fits in the crash budget $\beta$ (`escape_of_audited`).
* The chain is a branching process. An empty tranche is absorbing. For any $x$ with
  $(1 - p_k (1 - x))^{|H| - \beta} \le x^k$ for $1 \le k \le \beta$, the expectation of
  $x^{|\text{chain}_n|}$ (on the paths within budget) does not grow from one tranche to the next
  (`sum_F_succ_le`). This is the generating-function argument of ELVES Lemma 3,
  $q = E[q^X] = e^{-\lambda(1-q)}$, here without the Poisson approximation.

**Idealisation (heuristic, flagged).** The same as tranche 0's (`AuditProofs.Soundness`), extended
to the later tranches. The numbers $\mathcal{E}_2^{-1}(\mathcal{Y}(s_n(w))_{0\ldots+2})$ are uniform
on $[0, 65536)$, independent across validators and tranches and of the tranche-0 draws
(`laterSelected_eq_num` shows only their source changes). This holds for an ideal VRF. ELVES makes
the same idealisation: its committee election $\mathcal{F}_{\text{ce}}^p$ "flips a fresh $p$-biased
bit" (§6.1, p. 11).
-/

namespace JAM.Auditing.Proofs

open JAM.Auditing MeasureTheory

/-! ## The later-tranche draws -/

/-- The range of $\mathcal{E}_2^{-1}$ of two octets (eq. `latertranches`). -/
abbrev Mu : ℕ := 65536

/-- $a_n(w)$ (GP §17.3 eq. `latertranches`) with the number
    $\mathcal{E}_2^{-1}(\mathcal{Y}(s_n(w))_{0\ldots+2})$ given directly as `x`, and `m` no-shows. -/
def laterSelectedNum (V x m : ℕ) : Bool :=
  decide (V * x < 65536 * Constants.Cauditbiasfactor * m)

/-- `laterSelected` is `laterSelectedNum` at $\mathcal{E}_2^{-1}(\mathcal{Y}(s_n(w))_{0\ldots+2})$:
    the idealisation changes only where the number comes from. -/
theorem laterSelected_eq_num (V : ℕ) (y : List UInt8) (m : ℕ) :
    laterSelected V y m = laterSelectedNum V (PVM.Num.decodeLE (y.take 2)) m := rfl

/-- The sample space: each validator's tranche-0 shuffle numbers, then, for each tranche
    $n = 1, \ldots, T$ and validator, $\mathcal{E}_2^{-1}(\mathcal{Y}(s_n(w))_{0\ldots+2})$. -/
abbrev Draws (V C T : ℕ) := (Fin V → Fin C → Fin Mw) × (Fin T → Fin V → Fin Mu)

/-- Validator `i`'s later-tranche number for tranche `n` ($1 \le n \le T$; 0 elsewhere). -/
def Draws.later {V C T : ℕ} (ω : Draws V C T) (n : ℕ) (i : Fin V) : ℕ :=
  if h : 1 ≤ n ∧ n ≤ T then (ω.2 ⟨n - 1, by omega⟩ i : ℕ) else 0

/-- `ω` and `ω'` carry the same information before tranche `n`: the tranche-0 draws if
    $n \ge 1$, and the later draws of the tranches before `n`. -/
def AgreeBefore {V C T : ℕ} (n : ℕ) (ω ω' : Draws V C T) : Prop :=
  (1 ≤ n → ω.1 = ω'.1) ∧ ∀ j : Fin T, j.val + 1 < n → ω.2 j = ω'.2 j

/-- The probability that a validator is drawn in a later tranche with `m` no-shows:
    $\lvert\{u < 65536 \mid |\kappa| u < 65536 \cdot \mathsf{F} \cdot m\}\rvert / 65536$, about
    $\mathsf{F} m / |\kappa|$. -/
noncomputable def pLater (V m : ℕ) : ℝ :=
  ((Finset.univ.filter fun u : Fin Mu => laterSelectedNum V u m = true).card : ℝ) / Mu

theorem laterSelectedNum_zero (V x : ℕ) : laterSelectedNum V x 0 = false := by
  simp [laterSelectedNum]

theorem laterSelectedNum_mono {V x m m' : ℕ} (h : m ≤ m') (hs : laterSelectedNum V x m = true) :
    laterSelectedNum V x m' = true := by
  simp only [laterSelectedNum, decide_eq_true_eq] at hs ⊢
  exact lt_of_lt_of_le hs (Nat.mul_le_mul_left _ h)

theorem pLater_nonneg (V m : ℕ) : 0 ≤ pLater V m := by unfold pLater; positivity

theorem pLater_le_one (V m : ℕ) : pLater V m ≤ 1 := by
  unfold pLater
  rw [div_le_one (by norm_num)]
  have := Finset.card_filter_le (Finset.univ : Finset (Fin Mu))
    (fun u : Fin Mu => laterSelectedNum V u m = true)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

theorem pLater_zero (V : ℕ) : pLater V 0 = 0 := by
  simp [pLater, laterSelectedNum_zero]

/-! ## The chain of honest announcers -/

section Chain

variable {V C T : ℕ} (q : List (Option WorkReport)) (w : WorkReport) (H : Finset (Fin V))
  (crashed : ℕ → Draws V C T → Finset (Fin V))

/-- The honest validators that certainly announce $w$ in tranche $n$ (a lower bound,
    `chain_subset_ann`): those not crashed before tranche $n$ whose draw selects them, in tranche 0
    by the shuffle, later with the previous chain's size as the no-show count. -/
def chain (ω : Draws V C T) : ℕ → Finset (Fin V)
  | 0 => (H \ crashed 0 ω).filter fun i => w ∈ selOf q (ω.1 i)
  | n + 1 => (H \ crashed (n + 1) ω).filter fun i =>
      laterSelectedNum V (ω.later (n + 1) i) (chain ω n).card = true

theorem chain_subset_H (ω : Draws V C T) (n : ℕ) : chain q w H crashed ω n ⊆ H := by
  cases n <;> exact (Finset.filter_subset _ _).trans Finset.sdiff_subset

theorem chain_succ_eq_empty (ω : Draws V C T) (n : ℕ) (h : chain q w H crashed ω n = ∅) :
    chain q w H crashed ω (n + 1) = ∅ := by
  simp [chain, h, laterSelectedNum_zero]

theorem chain_eq_empty_of_le (ω : Draws V C T) {n m : ℕ} (hnm : n ≤ m)
    (h : chain q w H crashed ω n = ∅) : chain q w H crashed ω m = ∅ := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact chain_succ_eq_empty q w H crashed ω m ih

/-- Every validator of the chain announces $w$, given the protocol hypotheses. -/
theorem chain_subset_ann (ann : ℕ → Draws V C T → Finset (Fin V))
    (hA0 : ∀ ω : Draws V C T, ∀ i ∈ H, i ∉ crashed 0 ω → w ∈ selOf q (ω.1 i) → i ∈ ann 0 ω)
    (hAn : ∀ (ω : Draws V C T) (n : ℕ), 1 ≤ n → n ≤ T → ∀ i ∈ H, i ∉ crashed n ω →
      laterSelectedNum V (ω.later n i) (H ∩ ann (n - 1) ω).card = true → i ∈ ann n ω)
    (ω : Draws V C T) : ∀ n, n ≤ T → chain q w H crashed ω n ⊆ H ∩ ann n ω
  | 0, _ => by
    intro i hi
    simp only [chain, Finset.mem_filter, Finset.mem_sdiff] at hi
    exact Finset.mem_inter.mpr ⟨hi.1.1, hA0 ω i hi.1.1 hi.1.2 hi.2⟩
  | n + 1, hn => by
    intro i hi
    simp only [chain, Finset.mem_filter, Finset.mem_sdiff] at hi
    have ih := chain_subset_ann ann hA0 hAn ω n (by omega)
    refine Finset.mem_inter.mpr ⟨hi.1.1, hAn ω (n + 1) (by omega) hn i hi.1.1 hi.1.2 ?_⟩
    exact laterSelectedNum_mono (Finset.card_le_card ih) hi.2

end Chain

/-! ## Audited implies an escape of the chain -/

theorem crashed_mono_le {V C T : ℕ} (crashed : ℕ → Draws V C T → Finset (Fin V))
    (hmono : ∀ (ω : Draws V C T) n, crashed n ω ⊆ crashed (n + 1) ω) (ω : Draws V C T)
    {n m : ℕ} (h : n ≤ m) : crashed n ω ⊆ crashed m ω := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (hmono ω m)

/-- **The deterministic half.** If the view counts the bad report $w$ as audited at tranche $T$,
    then the chain is empty at $T$ and each earlier chain lies in the crash set, so has at most
    $\beta$ members. -/
theorem escape_of_audited {V C T β : ℕ} (q : List (Option WorkReport)) (w : WorkReport)
    (H : Finset (Fin V)) (hmal : 3 * (V - H.card + β) ≤ V)
    (crashed : ℕ → Draws V C T → Finset (Fin V))
    (hmono : ∀ (ω : Draws V C T) n, crashed n ω ⊆ crashed (n + 1) ω)
    (hbudget : ∀ ω : Draws V C T, (crashed T ω).card ≤ β)
    (ann : ℕ → Draws V C T → Finset (Fin V))
    (hA0 : ∀ ω : Draws V C T, ∀ i ∈ H, i ∉ crashed 0 ω → w ∈ selOf q (ω.1 i) → i ∈ ann 0 ω)
    (hAn : ∀ (ω : Draws V C T) (n : ℕ), 1 ≤ n → n ≤ T → ∀ i ∈ H, i ∉ crashed n ω →
      laterSelectedNum V (ω.later n i) (H ∩ ann (n - 1) ω).card = true → i ∈ ann n ω)
    (view : Draws V C T → View)
    (hV1 : ∀ (ω : Draws V C T) n, n ≤ T → ∀ i ∈ H, i ∈ ann n ω →
      (view ω).announced n (reportHash w) i.val = true)
    (hV2 : ∀ (ω : Draws V C T) n, n + 1 ≤ T → ∀ i ∈ H, i ∈ ann n ω → i ∉ crashed (n + 1) ω →
      (view ω).negative (reportHash w) i.val = true)
    (hV3 : ∀ ω : Draws V C T, ∀ i ∈ H, (view ω).positive (reportHash w) i.val = false)
    (ω : Draws V C T) (hU : Audited V (view ω) T (reportHash w)) :
    chain q w H crashed ω T = ∅ ∧ ∀ m < T, (chain q w H crashed ω m).card ≤ β := by
  have hsub := chain_subset_ann q w H crashed ann hA0 hAn ω
  rcases hU with ⟨hneg, n, hn, hsubset⟩ | hsup
  · refine ⟨?_, ?_⟩
    · refine chain_eq_empty_of_le q w H crashed ω hn ?_
      refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
      have hi' := Finset.mem_inter.mp (hsub n hn hi)
      have := hsubset i.val i.isLt (hV1 ω n hn i hi'.1 hi'.2)
      simp [hV3 ω i hi'.1] at this
    · intro m hm
      have hneg' := (VSet.isEmptyB_iff V _).mp hneg
      have hcr : chain q w H crashed ω m ⊆ crashed T ω := by
        intro i hi
        have hi' := Finset.mem_inter.mp (hsub m hm.le hi)
        by_contra hnot
        have hnc : i ∉ crashed (m + 1) ω := fun h =>
          hnot (crashed_mono_le crashed hmono ω (by omega) h)
        have := hneg' i.val i.isLt
        simp [hV2 ω m (by omega) i hi'.1 hi'.2 hnc] at this
      exact (Finset.card_le_card hcr).trans (hbudget ω)
  · have := card_le_of_disjoint V ((view ω).positive (reportHash w)) H (hV3 ω)
    omega

/-- **The deterministic half, at any tranche $t \le T$.** If a view (any view: it need not be the
    same for every $t$) counts the bad report $w$ as audited at tranche $t \le T$, under the view
    hypotheses up to $t$, then the chain is empty at $T$ and every chain before $T$ fits in the
    budget $\beta$: before $t$ by the crash set, from $t$ on because it is empty. -/
theorem escape_of_audited_le {V C T β : ℕ} (q : List (Option WorkReport)) (w : WorkReport)
    (H : Finset (Fin V)) (hmal : 3 * (V - H.card + β) ≤ V)
    (crashed : ℕ → Draws V C T → Finset (Fin V))
    (hmono : ∀ (ω : Draws V C T) n, crashed n ω ⊆ crashed (n + 1) ω)
    (hbudget : ∀ ω : Draws V C T, (crashed T ω).card ≤ β)
    (ann : ℕ → Draws V C T → Finset (Fin V))
    (hA0 : ∀ ω : Draws V C T, ∀ i ∈ H, i ∉ crashed 0 ω → w ∈ selOf q (ω.1 i) → i ∈ ann 0 ω)
    (hAn : ∀ (ω : Draws V C T) (n : ℕ), 1 ≤ n → n ≤ T → ∀ i ∈ H, i ∉ crashed n ω →
      laterSelectedNum V (ω.later n i) (H ∩ ann (n - 1) ω).card = true → i ∈ ann n ω)
    (ω : Draws V C T) (t : ℕ) (ht : t ≤ T) (view : View)
    (hV1 : ∀ n, n ≤ t → ∀ i ∈ H, i ∈ ann n ω → view.announced n (reportHash w) i.val = true)
    (hV2 : ∀ n, n + 1 ≤ t → ∀ i ∈ H, i ∈ ann n ω → i ∉ crashed (n + 1) ω →
      view.negative (reportHash w) i.val = true)
    (hV3 : ∀ i ∈ H, view.positive (reportHash w) i.val = false)
    (hU : Audited V view t (reportHash w)) :
    chain q w H crashed ω T = ∅ ∧ ∀ m < T, (chain q w H crashed ω m).card ≤ β := by
  have hsub := chain_subset_ann q w H crashed ann hA0 hAn ω
  rcases hU with ⟨hneg, n, hn, hsubset⟩ | hsup
  · have hn_empty : chain q w H crashed ω n = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
      have hi' := Finset.mem_inter.mp (hsub n (by omega) hi)
      have := hsubset i.val i.isLt (hV1 n hn i hi'.1 hi'.2)
      simp [hV3 i hi'.1] at this
    refine ⟨chain_eq_empty_of_le q w H crashed ω (by omega) hn_empty, fun m hm => ?_⟩
    by_cases hmt : m < t
    · have hneg' := (VSet.isEmptyB_iff V _).mp hneg
      have hcr : chain q w H crashed ω m ⊆ crashed T ω := by
        intro i hi
        have hi' := Finset.mem_inter.mp (hsub m (by omega) hi)
        by_contra hnot
        have hnc : i ∉ crashed (m + 1) ω := fun h =>
          hnot (crashed_mono_le crashed hmono ω (by omega) h)
        have := hneg' i.val i.isLt
        simp [hV2 m (by omega) i hi'.1 hi'.2 hnc] at this
      exact (Finset.card_le_card hcr).trans (hbudget ω)
    · rw [chain_eq_empty_of_le q w H crashed ω (by omega) hn_empty]
      simp
  · have := card_le_of_disjoint V (view.positive (reportHash w)) H hV3
    omega

/-! ## Sums over independent coordinates -/

/-- Averaging over one coordinate: $|X| \sum_u g(u) = \sum_u \sum_v g(u[j \mapsto v])$. -/
theorem card_mul_sum_eq_sum_update {T : ℕ} {X : Type} [Fintype X] [DecidableEq X] (j : Fin T)
    (g : (Fin T → X) → ℝ) :
    (Fintype.card X : ℝ) * ∑ u, g u = ∑ u, ∑ v, g (Function.update u j v) := by
  let e : (Fin T → X) × X ≃ (Fin T → X) × X :=
    { toFun := fun p => (Function.update p.1 j p.2, p.1 j)
      invFun := fun p => (Function.update p.1 j p.2, p.1 j)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 : ∑ u, ∑ v, g (Function.update u j v) = ∑ p, g (e p).1 := by
    rw [Fintype.sum_prod_type (fun p => g (e p).1)]; rfl
  rw [h1, e.sum_comp (fun p => g p.1), Fintype.sum_prod_type (fun p => g p.1)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

/-- $\sum_{r : \mathbb{N}_V \to Y} x^{|\{i \in A \mid P(r_i)\}|} \le |Y|^V b^{|A|}$ when one
    coordinate gives $\sum_y (x \text{ if } P(y) \text{ else } 1) \le |Y| b$. -/
theorem sum_pow_card_filter_le {V : ℕ} {Y : Type} [Fintype Y] (A : Finset (Fin V)) (P : Y → Prop)
    [DecidablePred P] (x b : ℝ) (hx : 0 ≤ x) (_hb : 0 ≤ b)
    (h : ∑ y, (if P y then x else 1) ≤ Fintype.card Y * b) :
    ∑ r : Fin V → Y, x ^ (A.filter fun i => P (r i)).card
      ≤ (Fintype.card Y : ℝ) ^ V * b ^ A.card := by
  classical
  have hrw : ∀ r : Fin V → Y, x ^ (A.filter fun i => P (r i)).card
      = ∏ i, (if i ∈ A ∧ P (r i) then x else 1) := by
    intro r
    rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_filter_mul_prod_filter_not
      Finset.univ (· ∈ A)]
    rw [Finset.prod_eq_one (s := Finset.univ.filter (· ∉ A)) (fun i hi => by
      simp only [Finset.mem_filter] at hi; simp [hi.2])]
    rw [mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [hi]
  simp_rw [hrw]
  rw [← Fintype.prod_sum (fun i y => if i ∈ A ∧ P y then x else (1 : ℝ))]
  have hfac : ∀ i, ∑ y, (if i ∈ A ∧ P y then x else (1 : ℝ))
      ≤ Fintype.card Y * (if i ∈ A then b else 1) := by
    intro i
    by_cases hi : i ∈ A
    · simpa [hi] using h
    · simp [hi]
  calc ∏ i, ∑ y, (if i ∈ A ∧ P y then x else (1 : ℝ))
      ≤ ∏ i : Fin V, ((Fintype.card Y : ℝ) * (if i ∈ A then b else 1)) :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun y _ => by split_ifs <;> positivity)
          fun i _ => hfac i
    _ = (Fintype.card Y : ℝ) ^ V * b ^ A.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- One coordinate's sum: $\sum_y (x \text{ if } P(y) \text{ else } 1) = |Y| - |P| (1 - x)$. -/
theorem sum_ite_eq {Y : Type} [Fintype Y] (P : Y → Prop) [DecidablePred P] (x : ℝ) :
    ∑ y, (if P y then x else (1 : ℝ))
      = Fintype.card Y - ((Finset.univ.filter P).card : ℝ) * (1 - x) := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Y)) P
  rw [Finset.card_univ] at this
  have h' : ((Finset.univ.filter fun y => ¬ P y).card : ℝ)
      = Fintype.card Y - (Finset.univ.filter P).card := by
    rw [← this]; push_cast; ring
  rw [h']; ring

theorem aux_eq (M c x : ℝ) (hM : M ≠ 0) : M - c * (1 - x) = M * (1 - c / M * (1 - x)) := by
  field_simp

/-! ## The bound -/

section Bound

variable {V C T β : ℕ} (q : List (Option WorkReport)) (w : WorkReport) (H : Finset (Fin V))
  (crashed : ℕ → Draws V C T → Finset (Fin V)) (x : ℝ)

open Classical in
/-- $x^{|\text{chain}_n|}$ on the paths whose earlier chains fit in the budget, 0 elsewhere. -/
noncomputable def F (n : ℕ) (ω : Draws V C T) : ℝ :=
  if ∀ m < n, (chain q w H crashed ω m).card ≤ β then x ^ (chain q w H crashed ω n).card else 0

theorem F_nonneg (hx0 : 0 ≤ x) (n : ℕ) (ω : Draws V C T) : 0 ≤ F (β := β) q w H crashed x n ω := by
  unfold F; split_ifs <;> positivity

/-- Replacing the draws of tranche $n + 1$ changes nothing before it. -/
theorem chain_update (hpred : ∀ n ≤ T, ∀ ω ω' : Draws V C T, AgreeBefore n ω ω' →
      crashed n ω = crashed n ω')
    (n : ℕ) (hn : n < T) (ω : Draws V C T) (v : Fin V → Fin Mu) :
    ∀ m ≤ n, chain q w H crashed (ω.1, Function.update ω.2 ⟨n, hn⟩ v) m
      = chain q w H crashed ω m := by
  have hcr : ∀ m ≤ n + 1, crashed m (ω.1, Function.update ω.2 ⟨n, hn⟩ v) = crashed m ω := by
    intro m hm
    refine hpred m (by omega) _ _ ⟨fun _ => rfl, fun j hj => ?_⟩
    have : j ≠ ⟨n, hn⟩ := fun h => by subst h; simp at hj; omega
    simp [Function.update_of_ne this]
  intro m hm
  induction m with
  | zero => simp [chain, hcr 0 (by omega)]
  | succ m ih =>
    simp only [chain]
    rw [ih (by omega), hcr (m + 1) (by omega)]
    refine Finset.filter_congr fun i _ => ?_
    have hne : (⟨m, by omega⟩ : Fin T) ≠ ⟨n, hn⟩ := by simp [Fin.ext_iff]; omega
    simp [Draws.later, show 1 ≤ m + 1 ∧ m + 1 ≤ T from ⟨by omega, by omega⟩,
      Function.update_of_ne hne]

/-- **One tranche.** Summing over the draws of tranche $n + 1$ does not increase $F$. -/
theorem sum_F_succ_le (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hmono : ∀ (ω : Draws V C T) n, crashed n ω ⊆ crashed (n + 1) ω)
    (hbudget : ∀ ω : Draws V C T, (crashed T ω).card ≤ β)
    (hpred : ∀ n ≤ T, ∀ ω ω' : Draws V C T, AgreeBefore n ω ω' → crashed n ω = crashed n ω')
    (hx : ∀ k, 1 ≤ k → k ≤ β → (1 - pLater V k * (1 - x)) ^ (H.card - β) ≤ x ^ k)
    (n : ℕ) (hn : n < T) :
    ∑ ω : Draws V C T, F (β := β) q w H crashed x (n + 1) ω
      ≤ ∑ ω : Draws V C T, F (β := β) q w H crashed x n ω := by
  classical
  set j : Fin T := ⟨n, hn⟩
  -- the fiber bound
  have hfib : ∀ ω : Draws V C T, ∑ v : Fin V → Fin Mu,
      F (β := β) q w H crashed x (n + 1) (ω.1, Function.update ω.2 j v)
      ≤ (Fintype.card (Fin V → Fin Mu) : ℝ) * F (β := β) q w H crashed x n ω := by
    intro ω
    have hch := chain_update q w H crashed hpred n hn ω
    set k := (chain q w H crashed ω n).card
    set A := H \ crashed (n + 1) ω
    by_cases hok : (∀ m < n, (chain q w H crashed ω m).card ≤ β) ∧ k ≤ β
    · have hFn : F (β := β) q w H crashed x n ω = x ^ k := by unfold F; rw [ite_eq_left hok.1]
      rw [hFn]
      have hterm : ∀ v : Fin V → Fin Mu,
          F (β := β) q w H crashed x (n + 1) (ω.1, Function.update ω.2 j v)
            = x ^ (A.filter fun i => laterSelectedNum V (v i) k = true).card := by
        intro v
        have hpre : ∀ m < n + 1, (chain q w H crashed (ω.1, Function.update ω.2 j v) m).card ≤ β := by
          intro m hm
          rw [hch v m (by omega)]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
          · exact hok.1 m h
          · subst h; exact hok.2
        have hcrv : crashed (n + 1) (ω.1, Function.update ω.2 j v) = crashed (n + 1) ω := by
          refine hpred (n + 1) (by omega) _ _ ⟨fun _ => rfl, fun i hi => ?_⟩
          have : i ≠ j := fun h => by subst h; simp [j] at hi
          simp [Function.update_of_ne this]
        unfold F; rw [ite_eq_left hpre]
        congr 1
        simp only [chain]
        rw [hcrv, hch v n le_rfl]
        refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
        simp [Draws.later, show 1 ≤ n + 1 ∧ n + 1 ≤ T from ⟨by omega, by omega⟩, j]
        rfl
      simp_rw [hterm]
      set p := pLater V k
      have hp0 := pLater_nonneg V k
      have hp1 := pLater_le_one V k
      set b := 1 - p * (1 - x)
      have hb0 : 0 ≤ b := by nlinarith
      have hb1 : b ≤ 1 := by nlinarith
      have hone : ∑ u : Fin Mu, (if laterSelectedNum V u k = true then x else (1 : ℝ))
          ≤ Fintype.card (Fin Mu) * b := by
        rw [sum_ite_eq, Fintype.card_fin Mu]
        exact le_of_eq (aux_eq _ _ _ (by norm_num))
      have := sum_pow_card_filter_le (V := V) A (fun u : Fin Mu => laterSelectedNum V u k = true)
        x b hx0 hb0 hone
      refine this.trans ?_
      rw [Fintype.card_fun, Fintype.card_fin V, Nat.cast_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      -- b ^ |A| ≤ x ^ k
      have hA : H.card - β ≤ A.card := by
        show H.card - β ≤ (H \ crashed (n + 1) ω).card
        have h1 : (crashed (n + 1) ω).card ≤ β :=
          (Finset.card_le_card (crashed_mono_le crashed hmono ω (by omega))).trans (hbudget ω)
        have h2 := Finset.le_card_sdiff (crashed (n + 1) ω) H
        omega
      refine (pow_le_pow_of_le_one hb0 hb1 hA).trans ?_
      rcases Nat.eq_zero_or_pos k with hk | hk
      · simp [b, p, hk, pLater_zero]
      · exact hx k hk hok.2
    · -- off budget: every term is 0
      have hzero : ∀ v : Fin V → Fin Mu,
          F (β := β) q w H crashed x (n + 1) (ω.1, Function.update ω.2 j v) = 0 := by
        intro v
        simp only [F]
        rw [ite_eq_right]
        intro hall
        apply hok
        refine ⟨fun m hm => ?_, ?_⟩
        · have := hall m (by omega); rwa [hch v m (by omega)] at this
        · have := hall n (by omega); rwa [hch v n le_rfl] at this
      simp only [hzero, Finset.sum_const_zero]
      exact mul_nonneg (by positivity) (F_nonneg q w H crashed x hx0 n ω)
  -- average over coordinate j
  have hsplit : ∀ f : Draws V C T → ℝ, ∑ ω, f ω = ∑ r, ∑ u, f (r, u) :=
    fun f => Fintype.sum_prod_type f
  have hcard : (0 : ℝ) < Fintype.card (Fin V → Fin Mu) := by positivity
  rw [← mul_le_mul_iff_of_pos_left hcard, hsplit, hsplit, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [card_mul_sum_eq_sum_update j (fun u => F (β := β) q w H crashed x (n + 1) (r, u)),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ => hfib (r, u)

/-- **Tranche 0.** $\sum_\omega F_0(\omega) \le |\Omega| \cdot (e + (1 - e) x)^{|H| - \beta}$, with
    $e = \varepsilon_0(C)$. -/
theorem sum_F_zero_le (hC : q.length = C) (c : ℕ) (hqc : q[c]? = some (some w))
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hmono : ∀ (ω : Draws V C T) n, crashed n ω ⊆ crashed (n + 1) ω)
    (hbudget : ∀ ω : Draws V C T, (crashed T ω).card ≤ β)
    (hpred : ∀ n ≤ T, ∀ ω ω' : Draws V C T, AgreeBefore n ω ω' → crashed n ω = crashed n ω') :
    ∑ ω : Draws V C T, F (β := β) q w H crashed x 0 ω
      ≤ (Fintype.card (Draws V C T) : ℝ)
        * ((eps0 C).toReal + (1 - (eps0 C).toReal) * x) ^ (H.card - β) := by
  classical
  set k := min tranche0Size C
  set e := (eps0 C).toReal
  have he : e = (missBound Mw C k : ℝ) / (Mw : ℝ) ^ k := by
    simp [e, eps0, k, ENNReal.toReal_div, ENNReal.toReal_pow]
  have hkC : k ≤ C := Nat.min_le_right _ _
  have hMk : (0 : ℝ) < (Mw : ℝ) ^ k := pow_pos (by unfold Mw; positivity) _
  have he0 : 0 ≤ e := by rw [he]; positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one hMk]
    have : missBound Mw C k ≤ Mw ^ k := by
      unfold missBound
      have := Finset.prod_le_pow_card (Finset.range k) (fun j => Mw - Mw / (C - j)) Mw
        (fun j _ => Nat.sub_le _ _)
      simpa using this
    exact_mod_cast this
  set b := e + (1 - e) * x
  have hb0 : 0 ≤ b := by have : 0 ≤ (1 - e) * x := mul_nonneg (by linarith) hx0; linarith
  have hb1 : b ≤ 1 := by nlinarith
  -- crash set of tranche 0 is fixed
  let ω₀ : Draws V C T := (fun _ _ => 0, fun _ _ => 0)
  set K := crashed 0 ω₀
  have hK : ∀ ω : Draws V C T, crashed 0 ω = K := fun ω =>
    hpred 0 (Nat.zero_le _) ω ω₀ ⟨fun h => absurd h (by omega), fun j hj => absurd hj (by omega)⟩
  have hKβ : K.card ≤ β :=
    (Finset.card_le_card (crashed_mono_le crashed hmono ω₀ (Nat.zero_le T))).trans (hbudget ω₀)
  set A := H \ K
  have hA : H.card - β ≤ A.card := by
    have := Finset.le_card_sdiff K H
    show H.card - β ≤ (H \ K).card
    omega
  have hF : ∀ ω : Draws V C T, F (β := β) q w H crashed x 0 ω
      = x ^ (A.filter fun i => w ∈ selOf q (ω.1 i)).card := by
    intro ω
    simp only [F, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, ite_true, chain, hK ω, A]
  simp_rw [hF]
  -- one validator's draw
  set Y := Fin C → Fin Mw
  have hone : ∑ g : Y, (if w ∈ selOf q g then x else (1 : ℝ)) ≤ Fintype.card Y * b := by
    rw [sum_ite_eq]
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Y))
      (fun g => w ∈ selOf q g)
    rw [Finset.card_univ] at hcomp
    have hmiss := card_sel_miss_le q C hC c w hqc
    have hY : (Fintype.card Y : ℝ) = (Mw : ℝ) ^ C := by simp [Y]
    have hmiss' : ((Finset.univ.filter fun g : Y => w ∉ selOf q g).card : ℝ)
        ≤ e * Fintype.card Y := by
      rw [hY, he]
      have h1 : ((Finset.univ.filter fun g : Y => w ∉ selOf q g).card : ℝ)
          ≤ (Mw : ℝ) ^ (C - k) * missBound Mw C k := by exact_mod_cast hmiss
      have h2 : (Mw : ℝ) ^ C = (Mw : ℝ) ^ k * (Mw : ℝ) ^ (C - k) := by
        rw [← pow_add]; congr 1; omega
      rw [h2]
      calc _ ≤ (Mw : ℝ) ^ (C - k) * missBound Mw C k := h1
        _ = (missBound Mw C k : ℝ) / (Mw : ℝ) ^ k * ((Mw : ℝ) ^ k * (Mw : ℝ) ^ (C - k)) := by
            field_simp
    have hP : ((Finset.univ.filter fun g : Y => w ∈ selOf q g).card : ℝ)
        = Fintype.card Y - (Finset.univ.filter fun g : Y => w ∉ selOf q g).card := by
      rw [← hcomp]; push_cast; ring
    rw [hP]
    have hx1' : 0 ≤ 1 - x := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hmiss' hx1']
  have hsum := sum_pow_card_filter_le (V := V) A (fun g : Y => w ∈ selOf q g) x b hx0 hb0 hone
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_comm]
  have hcardΩ : (Fintype.card (Draws V C T) : ℝ)
      = (Fintype.card Y : ℝ) ^ V * Fintype.card (Fin T → Fin V → Fin Mu) := by
    rw [Fintype.card_prod, show Fintype.card (Fin V → Y) = Fintype.card Y ^ V by rw [Fintype.card_fun, Fintype.card_fin]]; push_cast; ring
  rw [hcardΩ]
  have hpow : b ^ A.card ≤ b ^ (H.card - β) := pow_le_pow_of_le_one hb0 hb1 hA
  calc (∑ r : Fin V → Y, x ^ (A.filter fun i => w ∈ selOf q (r i)).card)
        * (Fintype.card (Fin T → Fin V → Fin Mu) : ℝ)
      ≤ (Fintype.card Y : ℝ) ^ V * b ^ A.card * Fintype.card (Fin T → Fin V → Fin Mu) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ ≤ (Fintype.card Y : ℝ) ^ V * b ^ (H.card - β) * Fintype.card (Fin T → Fin V → Fin Mu) := by
        gcongr
    _ = _ := by ring

end Bound

/-! ## The theorems -/

/-- **The counting half.** Any event on which the chain is empty at $T$ and every earlier chain fits
    in the budget has probability at most $(\varepsilon_0 + (1 - \varepsilon_0) x)^{|H| - \beta}$.
    `audit_escape_adaptive` and `audit_escape_adaptive_upto` apply it to their events. -/
theorem prob_escape_le (V C T β : ℕ) (q : List (Option WorkReport)) (hC : q.length = C)
    (c : ℕ) (w : WorkReport) (hqc : q[c]? = some (some w)) (H : Finset (Fin V))
    (crashed : ℕ → Draws V C T → Finset (Fin V))
    (hmono : ∀ (ω : Draws V C T) n, crashed n ω ⊆ crashed (n + 1) ω)
    (hbudget : ∀ ω : Draws V C T, (crashed T ω).card ≤ β)
    (hpred : ∀ n ≤ T, ∀ ω ω' : Draws V C T, AgreeBefore n ω ω' → crashed n ω = crashed n ω')
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx : ∀ k, 1 ≤ k → k ≤ β → (1 - pLater V k * (1 - x)) ^ (H.card - β) ≤ x ^ k)
    (P : Draws V C T → Prop)
    (hP : ∀ ω, P ω → chain q w H crashed ω T = ∅ ∧ ∀ m < T, (chain q w H crashed ω m).card ≤ β) :
    Measure.uniformOfFinset (Finset.univ : Finset (Draws V C T)) {ω | P ω}
      ≤ ENNReal.ofReal (((eps0 C).toReal + (1 - (eps0 C).toReal) * x) ^ (H.card - β)) := by
  classical
  set B := ((eps0 C).toReal + (1 - (eps0 C).toReal) * x) ^ (H.card - β)
  have hcount : ((Finset.univ.filter fun ω : Draws V C T =>
      ω ∈ {ω | P ω}).card : ℝ)
      ≤ Fintype.card (Draws V C T) * B := by
    have h1 : ((Finset.univ.filter fun ω : Draws V C T =>
        ω ∈ {ω | P ω}).card : ℝ)
        ≤ ∑ ω : Draws V C T, F (β := β) q w H crashed x T ω := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs with hω
      · obtain ⟨h0, hle⟩ := hP ω hω
        simp only [F, ite_eq_left hle, h0, Finset.card_empty, pow_zero, le_refl]
      · exact F_nonneg q w H crashed x hx0 T ω
    have h2 : ∀ n ≤ T, ∑ ω : Draws V C T, F (β := β) q w H crashed x n ω
        ≤ ∑ ω : Draws V C T, F (β := β) q w H crashed x 0 ω := by
      intro n hn
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        exact (sum_F_succ_le q w H crashed x hx0 hx1 hmono hbudget hpred hx n (by omega)).trans
          (ih (by omega))
    exact h1.trans ((h2 T le_rfl).trans
      (sum_F_zero_le q w H crashed x hC c hqc hx0 hx1 hmono hbudget hpred))
  have hB : 0 ≤ B := by
    have he0 : 0 ≤ (eps0 C).toReal := ENNReal.toReal_nonneg
    have he1 : (eps0 C).toReal ≤ 1 := by
      have : eps0 C ≤ 1 := by
        unfold eps0
        rw [ENNReal.div_le_iff (pow_ne_zero _ (by simp [Mw])) (ENNReal.pow_ne_top (by simp)),
          one_mul]
        have : missBound Mw C (min tranche0Size C) ≤ Mw ^ (min tranche0Size C) := by
          unfold missBound
          simpa using Finset.prod_le_pow_card (Finset.range (min tranche0Size C))
            (fun j => Mw - Mw / (C - j)) Mw (fun j _ => Nat.sub_le _ _)
        exact_mod_cast this
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    have : 0 ≤ (1 - (eps0 C).toReal) * x := mul_nonneg (by linarith) hx0
    exact pow_nonneg (by linarith) _
  rw [Measure.uniformOfFinset_apply, Finset.card_univ]
  have hΩ : (0 : ℝ) < Fintype.card (Draws V C T) := by
    have : Nonempty (Draws V C T) := ⟨(fun _ _ => 0, fun _ _ => 0)⟩
    exact_mod_cast Fintype.card_pos
  rw [ENNReal.div_le_iff (by exact_mod_cast hΩ.ne') (ENNReal.natCast_ne_top _),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card _),
    ← ENNReal.ofReal_mul hB]
  exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact hcount)

/-- **Audit soundness under adaptive crashes** (GP v0.8.1 §17.3, eqs. `initialaudit` and
    `latertranches`; tier 2 of `docs/security.md`).

    A bad report $w$ sits at core $c$ of $\mathbf{q}$ ($C$ cores), fixed before any draw. $H$ is the
    validators not statically corrupted ($\alpha = V - |H|$). At most $\beta$ of them are crashed, and
    $3(\alpha + \beta) \le V$ (`hmal`; ELVES's $\alpha + \beta \le \gamma \le 1/3$). The view is
    evaluated at tranche $T$, the last tranche drawn; $T$ is arbitrary.

    * **Crashes (adaptive).** `crashed n ω` is the set of honest validators crashed before they would
      announce in tranche $n$. Crashed validators stay crashed (`hmono`), and there are at most
      $\beta$ (`hbudget`). The set may depend on every draw before tranche $n$ (`hpred`): the
      adversary may crash an auditor right after it announces (it is then in `ann n ω` and in
      `crashed (n + 1) ω`).
    * **Protocol and delivery** (`hA0`, `hAn`). `ann n ω` is the honest validators that announce $w$
      in tranche $n$. An honest validator that has not crashed announces in tranche 0 if its shuffle
      selects $w$, and in tranche $n \ge 1$ if its number selects it with as many no-shows as there
      were honest announcers of tranche $n - 1$. This follows from: it follows eq. `latertranches`
      (with or without the prose escalation on negative judgments, which only adds audits); every
      honest announcement reaches it within a tranche, even when the sender crashes right after
      (ELVES §4.1, $\mathcal{F}_{\text{flood}}$ property 1); and no honest validator is in its
      $J_\top(w)$ (as `hV3`).
    * **hV1** (as H1): honest announcements of tranches up to $T$ are in the view's $A_n(w)$.
    * **hV2** (replaces H2): an honest auditor *not crashed* by the next tranche has its negative
      judgment in $J_\bot(w)$ from that tranche on.
    * **hV3** (H3, Ed25519 unforgeability through tier 1): no honest validator is in $J_\top(w)$.
    * **hx**: $x \in [0, 1]$ with $(1 - p_k (1 - x))^{|H| - \beta} \le x^k$ for $1 \le k \le \beta$
      (`hx_of_linear` gives it from one inequality). The least such $x$ is about the extinction
      probability $q$ of ELVES Lemma 3.

    Then, with all draws independent and uniform (**idealised**: ideal VRF, Blake2b a random
    oracle), the probability that the view counts $w$ as audited is at most
    $(\varepsilon_0 + (1 - \varepsilon_0) x)^{|H| - \beta}$, $\varepsilon_0 = \varepsilon_0(C)$:
    each honest validator alive at tranche 0 starts, with probability at least
    $1 - \varepsilon_0$, a chain of no-shows that dies out with probability at most $x$.

    Not covered: crash decisions inside a tranche after seeing other validators' announcements of
    that tranche (`hpred` fixes them at the tranche boundary), suppression of announcements
    already sent, adaptive Byzantine corruption, and the view before the current tranche's
    announcements arrive. -/
theorem audit_escape_adaptive (V C T β : ℕ) (q : List (Option WorkReport)) (hC : q.length = C)
    (c : ℕ) (w : WorkReport) (hqc : q[c]? = some (some w)) (H : Finset (Fin V))
    (hmal : 3 * (V - H.card + β) ≤ V)
    (crashed : ℕ → Draws V C T → Finset (Fin V))
    (hmono : ∀ (ω : Draws V C T) n, crashed n ω ⊆ crashed (n + 1) ω)
    (hbudget : ∀ ω : Draws V C T, (crashed T ω).card ≤ β)
    (hpred : ∀ n ≤ T, ∀ ω ω' : Draws V C T, AgreeBefore n ω ω' → crashed n ω = crashed n ω')
    (ann : ℕ → Draws V C T → Finset (Fin V))
    (hA0 : ∀ ω : Draws V C T, ∀ i ∈ H, i ∉ crashed 0 ω → w ∈ selOf q (ω.1 i) → i ∈ ann 0 ω)
    (hAn : ∀ (ω : Draws V C T) (n : ℕ), 1 ≤ n → n ≤ T → ∀ i ∈ H, i ∉ crashed n ω →
      laterSelectedNum V (ω.later n i) (H ∩ ann (n - 1) ω).card = true → i ∈ ann n ω)
    (view : Draws V C T → View)
    (hV1 : ∀ (ω : Draws V C T) n, n ≤ T → ∀ i ∈ H, i ∈ ann n ω →
      (view ω).announced n (reportHash w) i.val = true)
    (hV2 : ∀ (ω : Draws V C T) n, n + 1 ≤ T → ∀ i ∈ H, i ∈ ann n ω → i ∉ crashed (n + 1) ω →
      (view ω).negative (reportHash w) i.val = true)
    (hV3 : ∀ ω : Draws V C T, ∀ i ∈ H, (view ω).positive (reportHash w) i.val = false)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx : ∀ k, 1 ≤ k → k ≤ β → (1 - pLater V k * (1 - x)) ^ (H.card - β) ≤ x ^ k) :
    Measure.uniformOfFinset (Finset.univ : Finset (Draws V C T))
        {ω | Audited V (view ω) T (reportHash w)}
      ≤ ENNReal.ofReal (((eps0 C).toReal + (1 - (eps0 C).toReal) * x) ^ (H.card - β)) :=
  prob_escape_le V C T β q hC c w hqc H crashed hmono hbudget hpred x hx0 hx1 hx _
    fun ω hω => escape_of_audited q w H hmal crashed hmono hbudget ann hA0 hAn view hV1 hV2 hV3 ω hω

/-- **Audited at some tranche up to $T$** (strengthens `audit_escape_adaptive`). The event is a
    union over tranches: some view `view t ω`, one for each tranche $t \le T$ (they may differ, and
    depend on all draws), counts $w$ as audited at tranche $t$. Each `view t` satisfies `hV1` and
    `hV2` up to its own tranche $t$, and `hV3`. The bound is the same as for a single tranche,
    $(\varepsilon_0 + (1 - \varepsilon_0) x)^{|H| - \beta}$, with no union-bound loss: every such
    event implies the one chain escape that `prob_escape_le` bounds (`escape_of_audited_le`). Other
    hypotheses as in `audit_escape_adaptive`. -/
theorem audit_escape_adaptive_upto (V C T β : ℕ) (q : List (Option WorkReport)) (hC : q.length = C)
    (c : ℕ) (w : WorkReport) (hqc : q[c]? = some (some w)) (H : Finset (Fin V))
    (hmal : 3 * (V - H.card + β) ≤ V)
    (crashed : ℕ → Draws V C T → Finset (Fin V))
    (hmono : ∀ (ω : Draws V C T) n, crashed n ω ⊆ crashed (n + 1) ω)
    (hbudget : ∀ ω : Draws V C T, (crashed T ω).card ≤ β)
    (hpred : ∀ n ≤ T, ∀ ω ω' : Draws V C T, AgreeBefore n ω ω' → crashed n ω = crashed n ω')
    (ann : ℕ → Draws V C T → Finset (Fin V))
    (hA0 : ∀ ω : Draws V C T, ∀ i ∈ H, i ∉ crashed 0 ω → w ∈ selOf q (ω.1 i) → i ∈ ann 0 ω)
    (hAn : ∀ (ω : Draws V C T) (n : ℕ), 1 ≤ n → n ≤ T → ∀ i ∈ H, i ∉ crashed n ω →
      laterSelectedNum V (ω.later n i) (H ∩ ann (n - 1) ω).card = true → i ∈ ann n ω)
    (view : ℕ → Draws V C T → View)
    (hV1 : ∀ (ω : Draws V C T) t, t ≤ T → ∀ n, n ≤ t → ∀ i ∈ H, i ∈ ann n ω →
      (view t ω).announced n (reportHash w) i.val = true)
    (hV2 : ∀ (ω : Draws V C T) t, t ≤ T → ∀ n, n + 1 ≤ t → ∀ i ∈ H, i ∈ ann n ω →
      i ∉ crashed (n + 1) ω → (view t ω).negative (reportHash w) i.val = true)
    (hV3 : ∀ (ω : Draws V C T) t, t ≤ T → ∀ i ∈ H, (view t ω).positive (reportHash w) i.val = false)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx : ∀ k, 1 ≤ k → k ≤ β → (1 - pLater V k * (1 - x)) ^ (H.card - β) ≤ x ^ k) :
    Measure.uniformOfFinset (Finset.univ : Finset (Draws V C T))
        {ω | ∃ t ≤ T, Audited V (view t ω) t (reportHash w)}
      ≤ ENNReal.ofReal (((eps0 C).toReal + (1 - (eps0 C).toReal) * x) ^ (H.card - β)) :=
  prob_escape_le V C T β q hC c w hqc H crashed hmono hbudget hpred x hx0 hx1 hx _
    fun ω ⟨t, ht, hU⟩ => escape_of_audited_le q w H hmal crashed hmono hbudget ann hA0 hAn ω t ht
      (view t ω) (hV1 ω t ht) (hV2 ω t ht) (hV3 ω t ht) hU

/-- $p_k \ge 2k/|\kappa|$ when $2k \le |\kappa|$: the quantisation of $a_n$ rounds the
    probability up. -/
theorem pLater_ge (V k : ℕ) (hk : 2 * k ≤ V) (hV : 0 < V) :
    2 * (k : ℝ) / V ≤ pLater V k := by
  obtain ⟨a, ha⟩ : ∃ a, a = 131072 * k + V - 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = a / V := ⟨_, rfl⟩
  have h1 := Nat.div_add_mod a V
  have h2 := Nat.mod_lt a hV
  rw [← hN] at h1
  have hNV : 131072 * k ≤ V * N := by omega
  have hNup : V * N ≤ 131072 * k + V - 1 := by omega
  have hNlt : N < 65537 := by
    rw [hN]; exact (Nat.div_lt_iff_lt_mul hV).mpr (by omega)
  have hNle : N ≤ Mu := by show N ≤ 65536; omega
  have hcard : N ≤ (Finset.univ.filter fun u : Fin Mu => laterSelectedNum V u k = true).card := by
    have hsub : (Finset.univ : Finset (Fin N)).map (Fin.castLEEmb hNle)
        ⊆ Finset.univ.filter fun u : Fin Mu => laterSelectedNum V u k = true := by
      intro u hu
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at hu
      obtain ⟨i, rfl⟩ := hu
      have h3 : V * (i.val + 1) ≤ V * N := Nat.mul_le_mul_left _ i.isLt
      rw [Nat.mul_succ] at h3
      have h4 : V * i.val < 65536 * 2 * k := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [laterSelectedNum, Constants.Cauditbiasfactor] using h4
    have := Finset.card_le_card hsub
    rwa [Finset.card_map, Finset.card_univ, Fintype.card_fin] at this
  have hNr : (131072 * k : ℝ) ≤ V * N := by exact_mod_cast hNV
  have hcr : (N : ℝ) ≤ (Finset.univ.filter fun u : Fin Mu => laterSelectedNum V u k = true).card := by
    exact_mod_cast hcard
  have hVr : (0 : ℝ) < V := by exact_mod_cast hV
  unfold pLater
  generalize ((Finset.univ.filter fun u : Fin Mu => laterSelectedNum V u k = true).card : ℝ) = c at hcr ⊢
  have hMu : (0 : ℝ) < (Mu : ℕ) := by unfold Mu; norm_num
  rw [div_le_div_iff₀ hVr hMu]
  have hMu' : ((Mu : ℕ) : ℝ) * 2 = 131072 := by unfold Mu; norm_num
  calc 2 * (k : ℝ) * ((Mu : ℕ) : ℝ) = 131072 * k := by rw [← hMu']; ring
    _ ≤ V * N := hNr
    _ ≤ V * c := mul_le_mul_of_nonneg_left hcr hVr.le
    _ = c * V := mul_comm _ _

/-- `hx` of `audit_escape_adaptive` from a single inequality,
    $(1 - 2(1 - x)/|\kappa|)^h \le x$, by Bernoulli's inequality and `pLater_ge`. -/
theorem hx_of_linear (V β h : ℕ) (x : ℝ) (h2 : 2 * β ≤ V) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hlin : (1 - 2 * (1 - x) / V) ^ h ≤ x) :
    ∀ k, 1 ≤ k → k ≤ β → (1 - pLater V k * (1 - x)) ^ h ≤ x ^ k := by
  intro k hk1 hkβ
  have hV : 0 < V := by omega
  have hVr : (2 : ℝ) ≤ V := by exact_mod_cast (show 2 ≤ V by omega)
  have hp := pLater_ge V k (by omega) hV
  have hp1 := pLater_le_one V k
  set t := 2 * (1 - x) / V
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hbase0 : 0 ≤ 1 - pLater V k * (1 - x) := by nlinarith
  have hstep : 1 - pLater V k * (1 - x) ≤ (1 - t) ^ k := by
    have hb := one_add_mul_le_pow (a := -t) (by linarith) k
    have : 2 * (k : ℝ) / V * (1 - x) = k * t := by simp only [t]; ring
    have hle : 2 * (k : ℝ) / V * (1 - x) ≤ pLater V k * (1 - x) :=
      mul_le_mul_of_nonneg_right hp (by linarith)
    have e1 : (1 : ℝ) + (k : ℝ) * -t = 1 - k * t := by ring
    have e2 : (1 : ℝ) + -t = 1 - t := by ring
    rw [e1, e2] at hb
    linarith
  calc (1 - pLater V k * (1 - x)) ^ h ≤ ((1 - t) ^ k) ^ h := pow_le_pow_left₀ hbase0 hstep h
    _ = ((1 - t) ^ h) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ x ^ k := pow_le_pow_left₀ (pow_nonneg (by linarith) _) hlin k

/-- The condition on $x$ for the full chain at $x = 11/20$, for any $\beta \le 511$ and at least 682
    validators drawing. -/
theorem hx_full (β h : ℕ) (hβ : 2 * β ≤ 1023) (hh : 682 ≤ h) :
    ∀ k, 1 ≤ k → k ≤ β → (1 - pLater 1023 k * (1 - 11 / 20)) ^ h ≤ (11 / 20 : ℝ) ^ k := by
  set x : ℝ := 11 / 20
  have hbase : (0 : ℝ) ≤ 1 - 2 * (1 - x) / (1023 : ℕ) := by norm_num [x]
  have hbase1 : 1 - 2 * (1 - x) / ((1023 : ℕ) : ℝ) ≤ 1 := by norm_num [x]
  have hlin : (1 - 2 * (1 - x) / ((1023 : ℕ) : ℝ)) ^ h ≤ x := by
    refine (pow_le_pow_of_le_one hbase hbase1 hh).trans ?_
    have : (1 - 2 * (1 - x) / ((1023 : ℕ) : ℝ)) = 10221 / 10230 := by norm_num [x]
    rw [this, div_pow, show x = 11 / 20 from rfl, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (10221 ^ 682 * 20 : ℕ) ≤ 11 * 10230 ^ 682 := by decide +kernel
    exact_mod_cast this
  exact hx_of_linear 1023 β h x hβ (by norm_num [x]) (by norm_num [x]) hlin

/-- The full chain's number: $(\varepsilon_0(341) + (1 - \varepsilon_0(341)) \cdot 11/20)^h < 2^{-13}$ for
    $h \ge 682$. -/
theorem bound_full (h : ℕ) (hh : 682 ≤ h) :
    ENNReal.ofReal (((eps0 341).toReal + (1 - (eps0 341).toReal) * (11 / 20)) ^ h)
      ≤ (2 ^ 13 : ENNReal)⁻¹ := by
  set x : ℝ := 11 / 20
  set e := (eps0 341).toReal
  have he : e ≤ 9707 / 10000 := by
    have hne : (9707 / 10000 : ENNReal) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
    simpa [e, ENNReal.toReal_div] using ENNReal.toReal_mono hne eps0_341_le
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have hb : e + (1 - e) * x ≤ 197363 / 200000 := by simp only [x]; linarith
  have hb0 : 0 ≤ e + (1 - e) * x := by simp only [x]; linarith
  have hb1 : (197363 / 200000 : ℝ) ≤ 1 := by norm_num
  have key : (e + (1 - e) * x) ^ h ≤ (2 ^ 13 : ℝ)⁻¹ := by
    calc (e + (1 - e) * x) ^ h ≤ (197363 / 200000 : ℝ) ^ h :=
          pow_le_pow_left₀ hb0 hb _
      _ ≤ (197363 / 200000 : ℝ) ^ 682 := pow_le_pow_of_le_one (by norm_num) hb1 hh
      _ ≤ (2 ^ 13 : ℝ)⁻¹ := by
          rw [div_pow, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by norm_num)]
          have : (197363 ^ 682 * 2 ^ 13 : ℕ) ≤ 200000 ^ 682 := by decide +kernel
          exact_mod_cast this
  calc ENNReal.ofReal ((e + (1 - e) * x) ^ h) ≤ ENNReal.ofReal ((2 ^ 13 : ℝ)⁻¹) :=
        ENNReal.ofReal_le_ofReal key
    _ = (2 ^ 13 : ENNReal)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity)]
        simp

/-- **The full chain** ($V = 1023$ validators, $C = 341$ cores), under adaptive crashes: with
    $\alpha + \beta \le 341$, a bad report counts as audited with probability at most
    $(0.9707 + 0.0293 \cdot 0.55)^{682} \approx 1.17 \cdot 10^{-4} < 2^{-13}$ ($x = 11/20$; $1.16 \cdot
    10^{-4}$ with the exact $\varepsilon_0$; the exact fixed point $x^* \approx 0.5456$ gives about
    $1.06 \cdot 10^{-4}$). Not tight: the ELVES §6.3.3 attack within the budget escapes with about
    $1.7 \cdot 10^{-5}$ (`docs/security.md`, "The bound is not tight"). ELVES Lemma 3 with
    GP's parameters ($s_0 \approx 30$, $s_\delta = \mathsf{F} = 2$, $\gamma = 1/3$) gives the same
    order, $q^{s_0/s_\delta} \approx 1.1 \cdot 10^{-4}$; ELVES's own choice for a rational adversary is
    $\varepsilon = 1/20001$ (§9, p. 20). Hypotheses as in `audit_escape_adaptive`. -/
theorem audit_escape_adaptive_full (T β : ℕ) (q : List (Option WorkReport))
    (hC : q.length = 341) (c : ℕ) (w : WorkReport) (hqc : q[c]? = some (some w))
    (H : Finset (Fin 1023)) (hmal : 3 * (1023 - H.card + β) ≤ 1023)
    (crashed : ℕ → Draws 1023 341 T → Finset (Fin 1023))
    (hmono : ∀ (ω : Draws 1023 341 T) n, crashed n ω ⊆ crashed (n + 1) ω)
    (hbudget : ∀ ω : Draws 1023 341 T, (crashed T ω).card ≤ β)
    (hpred : ∀ n ≤ T, ∀ ω ω' : Draws 1023 341 T, AgreeBefore n ω ω' →
      crashed n ω = crashed n ω')
    (ann : ℕ → Draws 1023 341 T → Finset (Fin 1023))
    (hA0 : ∀ ω : Draws 1023 341 T, ∀ i ∈ H, i ∉ crashed 0 ω → w ∈ selOf q (ω.1 i) →
      i ∈ ann 0 ω)
    (hAn : ∀ (ω : Draws 1023 341 T) (n : ℕ), 1 ≤ n → n ≤ T → ∀ i ∈ H, i ∉ crashed n ω →
      laterSelectedNum 1023 (ω.later n i) (H ∩ ann (n - 1) ω).card = true → i ∈ ann n ω)
    (view : Draws 1023 341 T → View)
    (hV1 : ∀ (ω : Draws 1023 341 T) n, n ≤ T → ∀ i ∈ H, i ∈ ann n ω →
      (view ω).announced n (reportHash w) i.val = true)
    (hV2 : ∀ (ω : Draws 1023 341 T) n, n + 1 ≤ T → ∀ i ∈ H, i ∈ ann n ω →
      i ∉ crashed (n + 1) ω → (view ω).negative (reportHash w) i.val = true)
    (hV3 : ∀ ω : Draws 1023 341 T, ∀ i ∈ H, (view ω).positive (reportHash w) i.val = false) :
    Measure.uniformOfFinset (Finset.univ : Finset (Draws 1023 341 T))
        {ω | Audited 1023 (view ω) T (reportHash w)}
      ≤ (2 ^ 13 : ENNReal)⁻¹ := by
  have hh : 682 ≤ H.card - β := by omega
  exact (audit_escape_adaptive 1023 341 T β q hC c w hqc H hmal crashed hmono hbudget hpred ann
    hA0 hAn view hV1 hV2 hV3 (11 / 20) (by norm_num) (by norm_num)
    (hx_full β _ (by omega) hh)).trans (bound_full _ hh)

/-- **The full chain, audited at some tranche up to $T$** (strengthens `audit_escape_adaptive_full`
    as `audit_escape_adaptive_upto` strengthens `audit_escape_adaptive`): below $2^{-13}$.
    Hypotheses as in `audit_escape_adaptive_upto`. -/
theorem audit_escape_adaptive_upto_full (T β : ℕ) (q : List (Option WorkReport))
    (hC : q.length = 341) (c : ℕ) (w : WorkReport) (hqc : q[c]? = some (some w))
    (H : Finset (Fin 1023)) (hmal : 3 * (1023 - H.card + β) ≤ 1023)
    (crashed : ℕ → Draws 1023 341 T → Finset (Fin 1023))
    (hmono : ∀ (ω : Draws 1023 341 T) n, crashed n ω ⊆ crashed (n + 1) ω)
    (hbudget : ∀ ω : Draws 1023 341 T, (crashed T ω).card ≤ β)
    (hpred : ∀ n ≤ T, ∀ ω ω' : Draws 1023 341 T, AgreeBefore n ω ω' →
      crashed n ω = crashed n ω')
    (ann : ℕ → Draws 1023 341 T → Finset (Fin 1023))
    (hA0 : ∀ ω : Draws 1023 341 T, ∀ i ∈ H, i ∉ crashed 0 ω → w ∈ selOf q (ω.1 i) →
      i ∈ ann 0 ω)
    (hAn : ∀ (ω : Draws 1023 341 T) (n : ℕ), 1 ≤ n → n ≤ T → ∀ i ∈ H, i ∉ crashed n ω →
      laterSelectedNum 1023 (ω.later n i) (H ∩ ann (n - 1) ω).card = true → i ∈ ann n ω)
    (view : ℕ → Draws 1023 341 T → View)
    (hV1 : ∀ (ω : Draws 1023 341 T) t, t ≤ T → ∀ n, n ≤ t → ∀ i ∈ H, i ∈ ann n ω →
      (view t ω).announced n (reportHash w) i.val = true)
    (hV2 : ∀ (ω : Draws 1023 341 T) t, t ≤ T → ∀ n, n + 1 ≤ t → ∀ i ∈ H, i ∈ ann n ω →
      i ∉ crashed (n + 1) ω → (view t ω).negative (reportHash w) i.val = true)
    (hV3 : ∀ (ω : Draws 1023 341 T) t, t ≤ T → ∀ i ∈ H,
      (view t ω).positive (reportHash w) i.val = false) :
    Measure.uniformOfFinset (Finset.univ : Finset (Draws 1023 341 T))
        {ω | ∃ t ≤ T, Audited 1023 (view t ω) t (reportHash w)}
      ≤ (2 ^ 13 : ENNReal)⁻¹ := by
  have hh : 682 ≤ H.card - β := by omega
  exact (audit_escape_adaptive_upto 1023 341 T β q hC c w hqc H hmal crashed hmono hbudget hpred
    ann hA0 hAn view hV1 hV2 hV3 (11 / 20) (by norm_num) (by norm_num)
    (hx_full β _ (by omega) hh)).trans (bound_full _ hh)

end JAM.Auditing.Proofs
