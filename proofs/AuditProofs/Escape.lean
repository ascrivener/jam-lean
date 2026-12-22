import Mathlib
import JAM.Theorems.Auditing

/-!
# A bad report that some honest validator audits in tranche 0 is never audited (GP v0.8.1 §17.3)

The deterministic half of the tranche-0 escape bound: if an honest validator's view counts a bad
report $w$ as audited ($U(w)$, `JAM.Auditing.Audited`), then no honest validator selected $w$ in
tranche 0, under the hypotheses H1–H3 and an honest supermajority. Probability enters only in
`AuditProofs.Soundness`.
-/

namespace JAM.Auditing.Proofs

open JAM.Auditing

/-- $|J_\top(w)| \le |\kappa| - |H|$ when no validator of $H$ is in $J_\top(w)$. -/
theorem card_le_of_disjoint (V : ℕ) (s : VSet) (H : Finset (Fin V))
    (hH : ∀ i ∈ H, s i.val = false) : VSet.card V s ≤ V - H.card := by
  unfold VSet.card VSet.members
  have h1 : ((List.range V).filter s).length = ((Finset.range V).filter fun i => s i).card := by
    rw [Finset.card_def, Finset.filter_val]
    simp [Finset.range_val, Multiset.range, Multiset.filter_coe]
  rw [h1]
  have hsub : ((Finset.range V).filter fun i => s i = true) ⊆
      Finset.range V \ H.map Fin.valEmbedding := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_map, Fin.valEmbedding_apply]
    refine ⟨hi.1, ?_⟩
    rintro ⟨j, hj, rfl⟩
    simp [hH j hj] at hi
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_sdiff_of_subset, Finset.card_range, Finset.card_map]
  intro i hi
  simp only [Finset.mem_map, Fin.valEmbedding_apply] at hi
  obtain ⟨j, -, rfl⟩ := hi
  simp

/-- **Tranche-0 audits block $U$.** Let $H$ be the honest validators, with at most a third of the
    $V$ validators outside it, and let `sel i` be honest validator $i$'s tranche-0 selection
    $\mathbf{a}_0$. Let `view` be any validator's view (GP §17.3: $A_n$, $J_\top$, $J_\bot$) of a
    report $w$ that is bad: its evaluation $e(w)$ (eq. 17.16) is false, so an honest validator
    that audits it judges it invalid. Assume:

    * **H1** (announcements): every honest validator that selected $w$ in tranche 0 is in
      $A_0(w)$;
    * **H2** (synchrony; a named network hypothesis, see below): once tranche 1 has begun, the
      negative judgment of every honest validator that selected $w$ in tranche 0 is in
      $J_\bot(w)$;
    * **H3** (no honest positive judgment): no honest validator is in $J_\top(w)$. An honest
      validator never signs a positive judgment on a bad report, so a positive judgment
      attributed to it verifies only if it is an Ed25519 forgery (`docs/security.md`, tier 1).

    Then if $U(w)$ holds in the view (`Audited`, the paper's condition with $n$ bounded by the
    current tranche), no honest validator selected $w$ in tranche 0.

    **H2 is a network assumption, not a cryptographic one.** It is the delivery guarantee of
    ELVES's diffusion functionality $\mathcal{F}_{\text{flood}}$ with delay $\Delta$ (ePrint
    2024/961 §4.1), taken here with $\Delta$ below one tranche (8 s), and it excludes ELVES's
    adaptive crash corruptions (its §4): an honest auditor that announces and is then crashed
    breaks H2. Against that adversary the later tranches are what restore soundness (ELVES §6.3.3,
    Lemma 3); this result does not cover them. -/
theorem no_honest_tranche0_of_audited (V current : ℕ) (view : View) (w : WorkReport)
    (H : Finset (Fin V)) (sel : Fin V → List WorkReport)
    (hmal : 3 * (V - H.card) ≤ V)
    (hH1 : ∀ i ∈ H, w ∈ sel i → view.announced 0 (reportHash w) i.val = true)
    (hH2 : 1 ≤ current → ∀ i ∈ H, w ∈ sel i → view.negative (reportHash w) i.val = true)
    (hH3 : ∀ i ∈ H, view.positive (reportHash w) i.val = false)
    (hU : Audited V view current (reportHash w)) :
    ∀ i ∈ H, w ∉ sel i := by
  intro i hi hsel
  rcases hU with ⟨hneg, n, hn, hsub⟩ | hsup
  · rcases Nat.eq_zero_or_pos current with h0 | hpos
    · subst h0
      have hn0 : n = 0 := by omega
      subst hn0
      have := hsub i.val i.isLt (hH1 i hi hsel)
      simp [hH3 i hi] at this
    · have hneg' := (VSet.isEmptyB_iff V _).mp hneg i.val i.isLt
      simp [hH2 hpos i hi hsel] at hneg'
  · have := card_le_of_disjoint V (view.positive (reportHash w)) H hH3
    omega

end JAM.Auditing.Proofs
