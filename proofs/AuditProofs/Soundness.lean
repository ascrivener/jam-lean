import AuditProofs.Escape
import AuditProofs.ShuffleMiss

/-!
# Audit soundness, tranche 0 (GP v0.8.1 §17.3)

A bad report escapes tranche-0 auditing with probability at most $\varepsilon_0(C)^{|H|}$, where
$H$ is the honest validators, $C$ the number of cores and
$\varepsilon_0(C) = \prod_{j<\min(10, C)} (1 - \lfloor 2^{32}/(C-j) \rfloor / 2^{32})$, about
$1 - 10/C$ (exactly 0 when $C \le 10$).

**Idealisation (heuristic, flagged).** Each validator's tranche-0 selection is
$\mathcal{F}(\mathbf{q}, \mathcal{Q}_C(\mathcal{Y}(s_0)))_{\ldots+10}$ (`JAM.Auditing.tranche0`,
eq. `initialaudit`, Appendix F). We replace the numbers $\mathcal{Q}_C(\mathcal{Y}(s_0))$ by
independent uniform 32-bit numbers, one sequence per validator, drawn after the adversary has
fixed the report and its core (`tranche0_eq_seq` shows that is the only change). This holds if the
honest validators' VRF outputs $\mathcal{Y}(s_0)$ are independent and uniform (an *ideal VRF*) and
Blake2b, which $\mathcal{Q}$ applies to them, is a *random oracle*. Neither is a hardness
assumption; both are idealisations. ELVES makes the same one: its committee election is an ideal
functionality $\mathcal{F}_{\text{ce}}^p$ "realized in a standard way assuming a trusted PKI for a
verifiable random function" (ePrint 2024/961 §6.1).

The view-level hypotheses (H1–H3, the synchrony hypothesis H2 among them) are those of
`no_honest_tranche0_of_audited`; they may depend on the draws in any way.
-/

namespace JAM.Auditing.Proofs

open JAM.Shuffle JAM.Auditing MeasureTheory

/-- The range of the shuffle's numbers: $\mathcal{E}_4^{-1}$ of four octets (eq.
    `sequencefromhash`). -/
def Mw : ℕ := 2 ^ 32

instance : NeZero Mw := ⟨by unfold Mw; positivity⟩

/-- $\mathbf{a}_0$ (GP §17.3) with the shuffle's numbers given directly. -/
def tranche0Seq (q : List (Option WorkReport)) (r : List ℕ) : List WorkReport :=
  ((shuffle q r).take tranche0Size).filterMap id

/-- `tranche0` is `tranche0Seq` at $\mathcal{Q}_{|\mathbf{q}|}(\mathcal{Y}(s_0))$: the idealisation
    changes only where the numbers come from. -/
theorem tranche0_eq_seq (q : List (Option WorkReport)) (y : List UInt8) :
    tranche0 q y = tranche0Seq q (seqFromHash q.length ⟨y.toArray⟩) := rfl

/-- The selection of a validator with draw `g`. -/
def selOf {C : ℕ} (q : List (Option WorkReport)) (g : Fin C → Fin Mw) : List WorkReport :=
  tranche0Seq q (List.ofFn fun j => (g j : ℕ))

/-- $\varepsilon_0(C) = \prod_{j<\min(10,C)} (2^{32} - \lfloor 2^{32}/(C-j) \rfloor) / 2^{32 \min(10,C)}$:
    the probability bound for one honest validator missing a given core in tranche 0. -/
noncomputable def eps0 (C : ℕ) : ENNReal :=
  (missBound Mw C (min tranche0Size C) : ENNReal) / (Mw : ENNReal) ^ (min tranche0Size C)

private def indexedQ (q : List (Option WorkReport)) : List (ℕ × Option WorkReport) :=
  q.zipIdx.map fun (w, c) => (c, w)

/-- For one validator: the draws that miss $w$ at core $c$ number at most
    $M^{C - k} \prod_{j<k} (M - \lfloor M/(C-j) \rfloor)$, $k = \min(10, C)$. -/
theorem card_sel_miss_le (q : List (Option WorkReport)) (C : ℕ) (hC : q.length = C) (c : ℕ)
    (w : WorkReport) (hqc : q[c]? = some (some w)) :
    (Finset.univ.filter fun g : Fin C → Fin Mw => w ∉ selOf q g).card
      ≤ Mw ^ (C - min tranche0Size C) * missBound Mw C (min tranche0Size C) := by
  have hmem : ((c, some w) : ℕ × Option WorkReport) ∈ indexedQ q := by
    unfold indexedQ
    exact List.mem_map.mpr ⟨(some w, c), List.mk_mem_zipIdx_iff_getElem?.mpr hqc, rfl⟩
  have hlen : (indexedQ q).length = C := by simp [indexedQ, hC]
  have hsnd : (indexedQ q).map Prod.snd = q := by
    simp [indexedQ, List.map_map, Function.comp_def]
  refine le_trans (Finset.card_le_card ?_)
    (missCount_le Mw _ (min tranche0Size C) C (indexedQ q) hlen hmem (Nat.min_le_right _ _))
  intro g hg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  intro hin
  apply hg
  unfold selOf tranche0Seq
  rw [← hsnd, shuffle_map, ← List.map_take]
  have h10 : (c, some w) ∈ (shuffle (indexedQ q) (List.ofFn fun j => (g j : ℕ))).take tranche0Size := by
    exact (List.take_sublist_take_left (Nat.min_le_left _ _)).subset hin
  simp only [List.mem_filterMap, List.mem_map, id_eq]
  exact ⟨some w, ⟨(c, some w), h10, rfl⟩, rfl⟩

/-- **Tranche-0 escape.** Over independent uniform draws for all $V$ validators (the
    idealisation of the module docstring), the probability that every honest validator misses a
    report $w$ at core $c$ in tranche 0 is at most $\varepsilon_0(C)^{|H|}$. -/
theorem prob_no_honest_tranche0_le (V C : ℕ) (q : List (Option WorkReport)) (hC : q.length = C)
    (c : ℕ) (w : WorkReport) (hqc : q[c]? = some (some w)) (H : Finset (Fin V)) :
    Measure.uniformOfFinset (Finset.univ : Finset (Fin V → Fin C → Fin Mw))
        {r | ∀ i ∈ H, w ∉ selOf q (r i)}
      ≤ eps0 C ^ H.card := by
  classical
  set A := Finset.univ.filter fun g : Fin C → Fin Mw => w ∉ selOf q g
  set k := min tranche0Size C
  rw [Measure.uniformOfFinset_apply]
  suffices h : ((Fintype.piFinset fun i => if i ∈ H then A else Finset.univ).card : ENNReal) /
      ((Finset.univ : Finset (Fin V → Fin C → Fin Mw)).card : ENNReal) ≤ eps0 C ^ H.card by
    convert h using 4
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Fintype.mem_piFinset]
    constructor
    · intro h i
      split_ifs with hi
      · simpa [A] using h i hi
      · exact Finset.mem_univ _
    · intro h i hi
      have := h i
      simp only [hi, ite_true, A, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
  set B := missBound Mw C k
  set X := (Finset.univ : Finset (Fin C → Fin Mw)).card
  have hX : X = Mw ^ C := by simp [X]
  have hprod : (∏ i : Fin V, (if i ∈ H then A else (Finset.univ : Finset (Fin C → Fin Mw))).card)
      = A.card ^ H.card * X ^ (V - H.card) := by
    rw [show (fun i : Fin V => (if i ∈ H then A else (Finset.univ : Finset (Fin C → Fin Mw))).card)
        = fun i => if i ∈ H then A.card else X from funext fun i => by split_ifs <;> rfl]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · simp
    · rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      simp
  have hden : (Finset.univ : Finset (Fin V → Fin C → Fin Mw)).card = X ^ V := by
    simp [X]
  have hA : A.card ≤ Mw ^ (C - k) * B := card_sel_miss_le q C hC c w hqc
  have hHV : H.card ≤ V := by simpa using Finset.card_le_univ H
  rw [Fintype.card_piFinset, hprod, hden]
  have hM : (Mw : ENNReal) ^ k ≠ 0 := pow_ne_zero _ (by simp [NeZero.ne])
  have hMt : (Mw : ENNReal) ^ k ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  have hkC : k ≤ C := Nat.min_le_right _ _
  have key : eps0 C * (X : ENNReal) = ((Mw ^ (C - k) * B : ℕ) : ENNReal) := by
    have hsplit : (Mw : ENNReal) ^ C = (Mw : ENNReal) ^ k * (Mw : ENNReal) ^ (C - k) := by
      rw [← pow_add]; congr 1; omega
    rw [hX]
    show (B : ENNReal) / (Mw : ENNReal) ^ k * ((Mw ^ C : ℕ) : ENNReal) = ((Mw ^ (C - k) * B : ℕ) : ENNReal)
    rw [Nat.cast_pow, hsplit, ← mul_assoc, ENNReal.div_mul_cancel hM hMt, mul_comm, Nat.cast_mul,
      Nat.cast_pow]
  -- (A^h X^(V-h)) / X^V ≤ eps0^h
  rw [ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (by simp))]
  have hXV : X ^ V = X ^ H.card * X ^ (V - H.card) := by rw [← pow_add]; congr 1; omega
  rw [hXV, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, ← mul_assoc,
    ← mul_pow, key]
  gcongr

/-- **Audit soundness, tranche 0** (GP v0.8.1 §17.3; tier 2 of `docs/security.md`).

    A bad report $w$ sits at core $c$ of $\mathbf{q}$ (`q`, $C$ cores; GP eq. `auditselection`),
    fixed before the tranche-0 draws. At most a third of the $V$ validators are outside the honest
    set $H$. `view r` is the view of some validator, which may depend on the draws `r` in any way,
    subject to H1–H3 of `no_honest_tranche0_of_audited` for every `r`: honest tranche-0 auditors
    of $w$ are in $A_0(w)$ (H1), their negative judgments are in $J_\bot(w)$ once tranche 1 has
    begun (H2, synchrony), and no honest validator is in $J_\top(w)$ (H3).

    Then, with each validator's shuffle numbers independent and uniform (**idealised**: ideal VRF
    and Blake2b as a random oracle, see the module docstring), the probability that the view counts
    $w$ as audited ($U(w)$) is at most $\varepsilon_0(C)^{|H|}$.

    Assumptions by kind: the idealisation (heuristic); honest supermajority (`hmal`); synchrony
    (H2, a network assumption; it excludes ELVES's adaptive crash corruptions, so this is a weaker
    adversary than ELVES's, whose later tranches this result does not cover); H3 rests on the
    classical hardness of Ed25519 forgery through tier 1's reduction. -/
theorem audit_escape_tranche0 (V C current : ℕ) (q : List (Option WorkReport)) (hC : q.length = C)
    (c : ℕ) (w : WorkReport) (hqc : q[c]? = some (some w)) (H : Finset (Fin V))
    (hmal : 3 * (V - H.card) ≤ V) (view : (Fin V → Fin C → Fin Mw) → View)
    (hH1 : ∀ r, ∀ i ∈ H, w ∈ selOf q (r i) → (view r).announced 0 (reportHash w) i.val = true)
    (hH2 : ∀ r, 1 ≤ current → ∀ i ∈ H, w ∈ selOf q (r i) →
      (view r).negative (reportHash w) i.val = true)
    (hH3 : ∀ r, ∀ i ∈ H, (view r).positive (reportHash w) i.val = false) :
    Measure.uniformOfFinset (Finset.univ : Finset (Fin V → Fin C → Fin Mw))
        {r | Audited V (view r) current (reportHash w)}
      ≤ eps0 C ^ H.card := by
  refine le_trans (measure_mono ?_) (prob_no_honest_tranche0_le V C q hC c w hqc H)
  intro r hr
  exact no_honest_tranche0_of_audited V current (view r) w H (fun i => selOf q (r i)) hmal
    (hH1 r) (hH2 r) (hH3 r) hr

/-- **Audited at some tranche up to $T$** (strengthens `audit_escape_tranche0`). The event is a
    union over tranches: some view `view t r`, one for each tranche $t \le T$ (they may differ, and
    depend on the draws in any way), counts $w$ as audited at tranche $t$, each under H1–H3 at its
    own tranche. The bound is the same, $\varepsilon_0(C)^{|H|}$, with no union-bound loss: each
    such event implies that no honest validator selected $w$ in tranche 0. -/
theorem audit_escape_tranche0_upto (V C T : ℕ) (q : List (Option WorkReport)) (hC : q.length = C)
    (c : ℕ) (w : WorkReport) (hqc : q[c]? = some (some w)) (H : Finset (Fin V))
    (hmal : 3 * (V - H.card) ≤ V) (view : ℕ → (Fin V → Fin C → Fin Mw) → View)
    (hH1 : ∀ t ≤ T, ∀ r, ∀ i ∈ H, w ∈ selOf q (r i) →
      (view t r).announced 0 (reportHash w) i.val = true)
    (hH2 : ∀ t ≤ T, ∀ r, 1 ≤ t → ∀ i ∈ H, w ∈ selOf q (r i) →
      (view t r).negative (reportHash w) i.val = true)
    (hH3 : ∀ t ≤ T, ∀ r, ∀ i ∈ H, (view t r).positive (reportHash w) i.val = false) :
    Measure.uniformOfFinset (Finset.univ : Finset (Fin V → Fin C → Fin Mw))
        {r | ∃ t ≤ T, Audited V (view t r) t (reportHash w)}
      ≤ eps0 C ^ H.card := by
  refine le_trans (measure_mono ?_) (prob_no_honest_tranche0_le V C q hC c w hqc H)
  rintro r ⟨t, ht, hr⟩
  exact no_honest_tranche0_of_audited V t (view t r) w H (fun i => selOf q (r i)) hmal
    (hH1 t ht r) (hH2 t ht r) (hH3 t ht r) hr

/-- The tiny chain ($C = 2$ cores): tranche 0 takes every core, so $\varepsilon_0 = 0$. -/
theorem eps0_two : eps0 2 = 0 := by
  simp [eps0, missBound, tranche0Size, Finset.prod_range_succ]

/-- The full chain ($C = 341$): $\varepsilon_0(341) \le 0.9707$ (the uniform shuffle's
    $331/341 \approx 0.97067$, plus the modulo bias). -/
theorem eps0_341_le : eps0 341 ≤ 9707 / 10000 := by
  have hB : 10000 * missBound Mw 341 10 ≤ 9707 * Mw ^ 10 := by
    simp only [missBound, Mw, Finset.prod_range_succ, Finset.prod_range_zero]
    decide
  unfold eps0
  rw [show min tranche0Size 341 = 10 from rfl]
  rw [ENNReal.div_le_iff_le_mul (Or.inl (pow_ne_zero _ (by simp [NeZero.ne])))
    (Or.inl (ENNReal.pow_ne_top (by simp)))]
  rw [← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num))
    (Or.inl (by norm_num)), mul_comm]
  exact_mod_cast hB

/-- $\varepsilon_0(341)^h < 2^{-29}$ for $h \ge 682$. -/
theorem eps0_341_pow_le (h : ℕ) (hH : 682 ≤ h) : eps0 341 ^ h ≤ (2 ^ 29 : ENNReal)⁻¹ := by
  calc eps0 341 ^ h ≤ (9707 / 10000 : ENNReal) ^ h := by gcongr; exact eps0_341_le
    _ ≤ (9707 / 10000 : ENNReal) ^ 682 :=
        pow_le_pow_of_le_one (by positivity) (ENNReal.div_le_of_le_mul (by norm_num)) hH
    _ ≤ (2 ^ 29 : ENNReal)⁻¹ := by
        rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv,
          ENNReal.div_le_iff_le_mul (Or.inl (by simp)) (Or.inl (by simp)),
          ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl (by simp))
          (Or.inl (by simp))]
        have : 9707 ^ 682 * 2 ^ 29 ≤ (10000 : ℕ) ^ 682 := by decide +kernel
        exact_mod_cast this

/-- **The full chain** ($V = 1023$ validators, $C = 341$ cores): with at most 341 malicious
    validators, a bad report escapes tranche 0 with probability at most $0.9707^{682}$, below
    $2^{-29}$ (about $1.5 \cdot 10^{-9}$). This is not negligible in the cryptographic sense; ELVES
    (ePrint 2024/961, §8) likewise accepts a non-negligible $\varepsilon$ against a rational
    adversary, and sizes committees for $\varepsilon = 2^{-60}$ with later tranches. -/
theorem audit_escape_tranche0_full (current : ℕ) (q : List (Option WorkReport))
    (hC : q.length = 341) (c : ℕ) (w : WorkReport) (hqc : q[c]? = some (some w))
    (H : Finset (Fin 1023)) (hmal : 3 * (1023 - H.card) ≤ 1023)
    (view : (Fin 1023 → Fin 341 → Fin Mw) → View)
    (hH1 : ∀ r, ∀ i ∈ H, w ∈ selOf q (r i) → (view r).announced 0 (reportHash w) i.val = true)
    (hH2 : ∀ r, 1 ≤ current → ∀ i ∈ H, w ∈ selOf q (r i) →
      (view r).negative (reportHash w) i.val = true)
    (hH3 : ∀ r, ∀ i ∈ H, (view r).positive (reportHash w) i.val = false) :
    Measure.uniformOfFinset (Finset.univ : Finset (Fin 1023 → Fin 341 → Fin Mw))
        {r | Audited 1023 (view r) current (reportHash w)}
      ≤ (2 ^ 29 : ENNReal)⁻¹ :=
  (audit_escape_tranche0 1023 341 current q hC c w hqc H hmal view hH1 hH2 hH3).trans
    (eps0_341_pow_le _ (by omega))

/-- **The full chain, audited at some tranche up to $T$** (strengthens `audit_escape_tranche0_full`
    as `audit_escape_tranche0_upto` strengthens `audit_escape_tranche0`): below $2^{-29}$. -/
theorem audit_escape_tranche0_upto_full (T : ℕ) (q : List (Option WorkReport))
    (hC : q.length = 341) (c : ℕ) (w : WorkReport) (hqc : q[c]? = some (some w))
    (H : Finset (Fin 1023)) (hmal : 3 * (1023 - H.card) ≤ 1023)
    (view : ℕ → (Fin 1023 → Fin 341 → Fin Mw) → View)
    (hH1 : ∀ t ≤ T, ∀ r, ∀ i ∈ H, w ∈ selOf q (r i) →
      (view t r).announced 0 (reportHash w) i.val = true)
    (hH2 : ∀ t ≤ T, ∀ r, 1 ≤ t → ∀ i ∈ H, w ∈ selOf q (r i) →
      (view t r).negative (reportHash w) i.val = true)
    (hH3 : ∀ t ≤ T, ∀ r, ∀ i ∈ H, (view t r).positive (reportHash w) i.val = false) :
    Measure.uniformOfFinset (Finset.univ : Finset (Fin 1023 → Fin 341 → Fin Mw))
        {r | ∃ t ≤ T, Audited 1023 (view t r) t (reportHash w)}
      ≤ (2 ^ 29 : ENNReal)⁻¹ :=
  (audit_escape_tranche0_upto 1023 341 T q hC c w hqc H hmal view hH1 hH2 hH3).trans
    (eps0_341_pow_le _ (by omega))

end JAM.Auditing.Proofs
