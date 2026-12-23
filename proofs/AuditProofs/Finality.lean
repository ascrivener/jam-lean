import AuditProofs.Soundness
import JAM.Theorems.Consensus

/-!
# A finalized block's unfinalized ancestors carry no audited bad report, except with small probability (GP v0.8.1 §17.3, §19)

The composition of tier 1's `JAM.Consensus.finality_honest_audit` (a GRANDPA commit for $B$ has an
honest voter whose view, at its vote, held every unfinalized block of $\mathrm{chain}(B)$ audited)
with tier 2's tranche-0 bound (`no_honest_tranche0_of_audited`, `prob_no_honest_tranche0_le`).

**What is fixed before the draws, and what may be chosen after.** The adversary fixes, before any
tranche-0 draw, a list of $K$ entries, each one block's availability of a bad report: entry $k$ is
$w_k$, at core $c_k$ of the availability set $\mathbf{q}_k$ ($C$ cores) of the block in slot
$\sigma(k)$. The list covers every (block, bad report) occurrence the adversary makes available; a
report made available in $n$ blocks (forks, equivocations) takes $n$ entries, one per block, each
with that block's draws. An occurrence outside the list is not covered. Several entries may share a
slot (a block), and then share its draws. A block $a$ matches entry $k$ when it is in slot $\sigma(k)$
with availability set $\mathbf{q}_k$ (`slotOf`, `availOf`, which may depend on the draws). Everything on the finality side may depend on the draws `r` in any way: the
block order, the voter set and who among the voters is honest, $f$ and the threshold, the block $B$
and the commit, each voter's view (finalized blocks, report-level view and tranche at its vote), and
which reports each block makes available. In particular $\mathrm{chain}(B)$ may be chosen after the
draws: the union bound is over the $K$ fixed entries, not over $\mathrm{chain}(B)$, which is why the
bound is $K \cdot \varepsilon_0(C)^{|H|}$ (`docs/security.md`, the composition section).

**The draws.** `r : SlotDraws S V C` gives each slot $s$ and validator $i$ its own tranche-0 shuffle
numbers, uniform and independent: the idealisation of `AuditProofs.Soundness` (ideal VRF, Blake2b as
a random oracle), applied per block. The proof uses only that each slot's draws are uniform
(`uniformOfFinset_eval`), not that slots are independent.

**A voter's view** (`paperView`) is the tier-1 `AuditView` whose $\mathbf{U}$ for a block $a$ is GP's
(§17.3): every report $a$ makes available is audited (`JAM.Auditing.blockAudited`), in the voter's
report-level view of that block at its tranche. The report-level view is per block (`rv p a`):
announcements and judgments are made in a block's context, so a report available in two blocks is
judged twice, against each block's draws. Its `finalized` is unconstrained, as in tier 1.
-/

namespace JAM.Auditing.Proofs

open JAM.Auditing JAM.Consensus MeasureTheory

/-- One tranche-0 draw per slot (block) and validator: `r s i` is validator $i$'s shuffle numbers for
    the block in slot $s$ (the idealisation of `AuditProofs.Soundness`, per block). -/
abbrev SlotDraws (S : Type) (V C : ℕ) : Type := S → Fin V → Fin C → Fin Mw

/-- The uniform distribution on `S → Y` has uniform marginals: the event that coordinate $s$ lies in
    $A$ has the probability of $A$. -/
theorem uniformOfFinset_eval {S Y : Type} [Fintype S] [DecidableEq S] [Fintype Y] [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (s : S) (A : Set Y) :
    Measure.uniformOfFinset (Finset.univ : Finset (S → Y)) {r | r s ∈ A}
      = Measure.uniformOfFinset (Finset.univ : Finset Y) A := by
  classical
  rw [Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply]
  have hfilt : (Finset.univ.filter fun r : S → Y => r ∈ {r : S → Y | r s ∈ A}) =
      Fintype.piFinset fun t => if t = s then Finset.univ.filter (· ∈ A) else Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Fintype.mem_piFinset]
    constructor
    · intro h t
      split_ifs with ht
      · subst ht; simpa using h
      · exact Finset.mem_univ _
    · intro h
      simpa using h s
  rw [hfilt, Fintype.card_piFinset, Fintype.prod_eq_mul_prod_compl s]
  simp only [ite_true]
  have hrest : (∏ t ∈ ({s} : Finset S)ᶜ,
      (if t = s then Finset.univ.filter (· ∈ A) else (Finset.univ : Finset Y)).card)
      = Fintype.card Y ^ (Fintype.card S - 1) := by
    rw [Finset.prod_congr rfl (g := fun _ => Fintype.card Y)]
    · rw [Finset.prod_const, Finset.card_compl, Finset.card_singleton]
    · intro t ht
      rw [Finset.mem_compl, Finset.mem_singleton] at ht
      simp [ht]
  have hS : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨s⟩
  have hden : (Finset.univ : Finset (S → Y)).card
      = Fintype.card Y * Fintype.card Y ^ (Fintype.card S - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, ← pow_succ']
    congr 1
    omega
  rw [hrest, hden, Finset.card_univ, Nat.cast_mul, Nat.cast_mul]
  have hY : (Fintype.card Y : ENNReal) ^ (Fintype.card S - 1) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  have hYt : (Fintype.card Y : ENNReal) ^ (Fintype.card S - 1) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  rw [Nat.cast_pow, ENNReal.mul_div_mul_right _ _ hY hYt]

/-- A voter's view as tier 1 sees it, with $\mathbf{U}$ given by GP (§17.3): at precommit `p`, block
    `a` is finalized when `fin p a`, and audited when every report it makes available (`R a`) is
    audited in the voter's report-level view of that block, `rv p a`, at its tranche `cur p`
    (`blockAudited`). The report-level view is per block: a report available in two blocks is
    judged in each block's own context (its announcements and tranches). -/
def paperView {Vt Hb : Type} (V : ℕ) (fin : Precommit Vt Hb → Hb → Bool)
    (rv : Precommit Vt Hb → Hb → View) (cur : Precommit Vt Hb → ℕ) (R : Hb → List WorkReport) :
    Precommit Vt Hb → AuditView Hb :=
  fun p => ⟨fin p, fun a => blockAudited V (rv p a) (cur p) (R a)⟩

/-- **Finality and audit soundness composed** (GP v0.8.1 §17.3, §19; tiers 1 and 2 of
    `docs/security.md`).

    Bounded event (over the draws `r`): there are a block $B$ and a commit `c` for $B$
    (`IsCommit`) whose honest precommits meet the voting discipline (`Disciplined`) in the voters'
    views (`paperView`), and an ancestor $a \le B$ that matches some entry $k$ (it is in slot
    `slot k` with availability set `q k`, and makes $w_k$ available: $w_k \in R(a)$) and that no
    honest voter of `c` counts as finalized in its view at its vote.
    Its probability is at most $K \cdot \varepsilon_0(C)^{|H|}$.

    **Fixed before the draws** (arguments not depending on `r`): the validator count $V$, the honest
    validators $H$, and the $K$ entries, each one block's availability of a bad report: entry $k$ is
    $w_k$ (`w k`) at core `core k` of the availability set `q k` ($C$ cores) of the block in slot
    `slot k`. These are all the (block, bad report) occurrences the adversary makes available: a
    report made available in $n$ blocks takes $n$ entries.

    **May depend on the draws** (functions of `r`, any way): the block order `le`, the voters, their
    honesty `honest`, `f`, `threshold`, each precommit's view (`fin`, and `rv` per block, `cur`),
    which reports each block makes available (`R`), each block's slot and availability set
    (`slotOf`, `availOf`), and, inside the event, $B$, the commit and the ancestor $a$.

    Hypotheses, all explicit:
    * **Idealisation** (heuristic, as in `audit_escape_tranche0`): the draws are uniform on
      `SlotDraws S V C`, i.e. each block's tranche-0 shuffle numbers are uniform per validator (ideal
      VRF, Blake2b as a random oracle). Only each slot's marginal is used.
    * **Tier 2, validators**: `hmal`, at most a third of the $V$ validators are outside $H$:
      $3(V - |H|) \le V$.
    * **Tier 2, the view of every honest voter at every precommit, for every block $a$ matching an
      entry $k$** (`rv r p a` at tranche `cur r p`; the voter need not be a validator): **H1**
      honest tranche-0 auditors of $w_k$ (for slot `slot k`'s draws) are in $A_0(w_k)$; **H2** (synchrony, a network
      assumption; it excludes ELVES's adaptive crash corruptions) once tranche 1 has begun, their
      negative judgments are in $J_\bot(w_k)$; **H3** no validator of $H$ is in $J_\top(w_k)$ (via
      tier 1's Ed25519 reduction).
    * **Tier 1, voters**: `htrans`, the block order is transitive; `hbad`, at most $f$ voters of the
      voter set are not honest; `hth`, $2f + 1 \le \mathit{threshold}$. (A second honesty assumption,
      separate from `hmal`: the voter set is a parameter, not assumed to be the validator set.)
    * **The voting discipline** of §17.3 with the chain reading of (19.2) (A21) is part of the event,
      not a hypothesis: the bound holds for commits whose honest precommits meet it, and says nothing
      of others.
    * Signatures are abstracted as in tier 1: a precommit's voter is its attribution.

    Not covered: an ancestor that some honest voter of the commit already counts as finalized in its
    view (the view's `finalized` is unconstrained; relating it to earlier commits is not proved);
    (block, bad report) occurrences outside the fixed list, e.g. reports chosen after seeing some
    draws; later tranches under
    adaptive crashes (see `audit_escape_adaptive`). -/
theorem finality_bad_report_le {S Vt Hb : Type} [Fintype S] [DecidableEq S] (V C K : ℕ)
    (H : Finset (Fin V)) (hmal : 3 * (V - H.card) ≤ V)
    (slot : Fin K → S) (q : Fin K → List (Option WorkReport)) (hC : ∀ k, (q k).length = C)
    (core : Fin K → ℕ) (w : Fin K → WorkReport) (hqc : ∀ k, (q k)[core k]? = some (some (w k)))
    (le : SlotDraws S V C → Hb → Hb → Prop)
    (htrans : ∀ r a b t, le r a b → le r b t → le r a t)
    (voters : SlotDraws S V C → List Vt) (honest : SlotDraws S V C → Vt → Bool)
    (f threshold : SlotDraws S V C → ℕ)
    (hbad : ∀ r, ((voters r).filter fun v => !honest r v).length ≤ f r)
    (hth : ∀ r, 2 * f r + 1 ≤ threshold r)
    (fin : SlotDraws S V C → Precommit Vt Hb → Hb → Bool)
    (rv : SlotDraws S V C → Precommit Vt Hb → Hb → View) (cur : SlotDraws S V C → Precommit Vt Hb → ℕ)
    (R : SlotDraws S V C → Hb → List WorkReport)
    (slotOf : SlotDraws S V C → Hb → S) (availOf : SlotDraws S V C → Hb → List (Option WorkReport))
    (hH1 : ∀ r (p : Precommit Vt Hb) a k, honest r p.voter = true →
      slotOf r a = slot k → availOf r a = q k →
      ∀ i ∈ H, w k ∈ selOf (q k) (r (slot k) i) →
        (rv r p a).announced 0 (reportHash (w k)) i.val = true)
    (hH2 : ∀ r (p : Precommit Vt Hb) a k, honest r p.voter = true →
      slotOf r a = slot k → availOf r a = q k → 1 ≤ cur r p →
      ∀ i ∈ H, w k ∈ selOf (q k) (r (slot k) i) →
        (rv r p a).negative (reportHash (w k)) i.val = true)
    (hH3 : ∀ r (p : Precommit Vt Hb) a k, honest r p.voter = true →
      slotOf r a = slot k → availOf r a = q k →
      ∀ i ∈ H, (rv r p a).positive (reportHash (w k)) i.val = false) :
    Measure.uniformOfFinset (Finset.univ : Finset (SlotDraws S V C))
        {r | ∃ (B : Hb) (c : List (Precommit Vt Hb)),
          IsCommit (le r) (voters r) (threshold r) B c ∧
          Disciplined (le r) (honest r) (paperView V (fin r) (rv r) (cur r) (R r)) c ∧
          ∃ (a : Hb) (k : Fin K), le r a B ∧ w k ∈ R r a ∧
            slotOf r a = slot k ∧ availOf r a = q k ∧
            ∀ p ∈ c, honest r p.voter = true → fin r p a = false}
      ≤ K * eps0 C ^ H.card := by
  classical
  have hsub : {r : SlotDraws S V C | ∃ (B : Hb) (c : List (Precommit Vt Hb)),
          IsCommit (le r) (voters r) (threshold r) B c ∧
          Disciplined (le r) (honest r) (paperView V (fin r) (rv r) (cur r) (R r)) c ∧
          ∃ (a : Hb) (k : Fin K), le r a B ∧ w k ∈ R r a ∧
            slotOf r a = slot k ∧ availOf r a = q k ∧
            ∀ p ∈ c, honest r p.voter = true → fin r p a = false}
      ⊆ ⋃ k : Fin K, {r | ∀ i ∈ H, w k ∉ selOf (q k) (r (slot k) i)} := by
    rintro r ⟨B, c, hc, hdis, a, k, hle, hmem, hslot, hav, hfin⟩
    obtain ⟨hs, hsl, -, hlen, hhs⟩ := finality_honest_audit (htrans r) (hbad r) (hth r) hc hdis
    obtain ⟨p, hp⟩ : ∃ p, p ∈ hs := List.exists_mem_of_length_pos (by omega)
    obtain ⟨hhon, hca⟩ := hhs p hp
    have haud := hca a hle (hfin p (hsl.subset hp) hhon)
    simp only [paperView, blockAudited, List.all_eq_true] at haud
    have hA := (audited_iff V (rv r p a) (cur r p) (reportHash (w k))).mp (haud (w k) hmem)
    exact Set.mem_iUnion.mpr ⟨k, no_honest_tranche0_of_audited V (cur r p) (rv r p a) (w k) H
      (fun i => selOf (q k) (r (slot k) i)) hmal (hH1 r p a k hhon hslot hav)
      (hH2 r p a k hhon hslot hav) (hH3 r p a k hhon hslot hav) hA⟩
  calc _ ≤ Measure.uniformOfFinset (Finset.univ : Finset (SlotDraws S V C))
          (⋃ k : Fin K, {r | ∀ i ∈ H, w k ∉ selOf (q k) (r (slot k) i)}) := measure_mono hsub
    _ ≤ ∑ k : Fin K, Measure.uniformOfFinset (Finset.univ : Finset (SlotDraws S V C))
          {r | ∀ i ∈ H, w k ∉ selOf (q k) (r (slot k) i)} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _k : Fin K, eps0 C ^ H.card := Finset.sum_le_sum fun k _ => by
        exact (le_of_eq (uniformOfFinset_eval (slot k)
          {g : Fin V → Fin C → Fin Mw | ∀ i ∈ H, w k ∉ selOf (q k) (g i)})).trans
          (prob_no_honest_tranche0_le V C (q k) (hC k) (core k) (w k) (hqc k) H)
    _ = K * eps0 C ^ H.card := by simp

/-! ## Non-vacuity

H1–H3 can hold for any draws: the view whose announced and negative sets for $w_k$ are the honest
tranche-0 selectors of $w_k$ and whose positive sets are empty meets them for every draw, report
and tranche (`fallbackView_H123`), whatever the voter. -/

open Classical in
/-- The view in which $A_0(w_k)$ and $J_\bot(w_k)$ are the honest tranche-0 selectors of $w_k$, and
    $J_\top$ is empty. -/
noncomputable def fallbackView {S : Type} {V C K : ℕ} (H : Finset (Fin V)) (slot : Fin K → S)
    (q : Fin K → List (Option WorkReport)) (w : Fin K → WorkReport) (r : SlotDraws S V C) : View where
  announced _ h i := decide (∃ k, h = reportHash (w k) ∧ ∃ hi : i < V,
    (⟨i, hi⟩ : Fin V) ∈ H ∧ w k ∈ selOf (q k) (r (slot k) ⟨i, hi⟩))
  negative h i := decide (∃ k, h = reportHash (w k) ∧ ∃ hi : i < V,
    (⟨i, hi⟩ : Fin V) ∈ H ∧ w k ∈ selOf (q k) (r (slot k) ⟨i, hi⟩))
  positive _ _ := false

/-- `fallbackView` meets H1–H3 of `finality_bad_report_le` for every draw, report and tranche. -/
theorem fallbackView_H123 {S : Type} {V C K : ℕ} (H : Finset (Fin V)) (slot : Fin K → S)
    (q : Fin K → List (Option WorkReport)) (w : Fin K → WorkReport) (r : SlotDraws S V C)
    (k : Fin K) :
    (∀ i ∈ H, w k ∈ selOf (q k) (r (slot k) i) →
        (fallbackView H slot q w r).announced 0 (reportHash (w k)) i.val = true) ∧
    (∀ i ∈ H, w k ∈ selOf (q k) (r (slot k) i) →
        (fallbackView H slot q w r).negative (reportHash (w k)) i.val = true) ∧
    (∀ i ∈ H, (fallbackView H slot q w r).positive (reportHash (w k)) i.val = false) := by
  refine ⟨fun i hi hs => ?_, fun i hi hs => ?_, fun _ _ => rfl⟩ <;>
    (simp only [fallbackView, decide_eq_true_eq]; exact ⟨k, rfl, i.isLt, hi, hs⟩)

/-- All hypotheses of `finality_bad_report_le` hold together, beyond tier 2's own data (`hC`, `hqc`):
    one honest voter, $f = 0$, threshold 1, the discrete order, every view `fallbackView`. -/
example {S : Type} [Fintype S] [DecidableEq S] (V C K : ℕ) (H : Finset (Fin V))
    (hmal : 3 * (V - H.card) ≤ V) (slot : Fin K → S) (q : Fin K → List (Option WorkReport))
    (hC : ∀ k, (q k).length = C) (core : Fin K → ℕ) (w : Fin K → WorkReport)
    (hqc : ∀ k, (q k)[core k]? = some (some (w k)))
    (fin : SlotDraws S V C → Precommit Unit Unit → Unit → Bool)
    (cur : SlotDraws S V C → Precommit Unit Unit → ℕ) (R : SlotDraws S V C → Unit → List WorkReport)
    (slotOf : SlotDraws S V C → Unit → S)
    (availOf : SlotDraws S V C → Unit → List (Option WorkReport)) :
    Measure.uniformOfFinset (Finset.univ : Finset (SlotDraws S V C))
        {r | ∃ (B : Unit) (c : List (Precommit Unit Unit)),
          IsCommit (fun _ _ => True) [()] 1 B c ∧
          Disciplined (fun _ _ => True) (fun _ => true)
            (paperView V (fin r) (fun _ _ => fallbackView H slot q w r) (cur r) (R r)) c ∧
          ∃ (a : Unit) (k : Fin K), True ∧ w k ∈ R r a ∧
            slotOf r a = slot k ∧ availOf r a = q k ∧
            ∀ p ∈ c, (fun _ => true) p.voter = true → fin r p a = false}
      ≤ K * eps0 C ^ H.card :=
  finality_bad_report_le V C K H hmal slot q hC core w hqc (fun _ _ _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun _ => [()]) (fun _ _ => true) (fun _ => 0) (fun _ => 1)
    (fun _ => by simp) (fun _ => le_rfl) fin (fun r _ _ => fallbackView H slot q w r) cur R
    slotOf availOf
    (fun r _ _ k _ _ _ => (fallbackView_H123 H slot q w r k).1)
    (fun r _ _ k _ _ _ _ => (fallbackView_H123 H slot q w r k).2.1)
    (fun r _ _ k _ _ _ => (fallbackView_H123 H slot q w r k).2.2)

/-- **The full chain** ($V = 1023$ validators, $C = 341$ cores, at most 341 validators outside $H$):
    `finality_bad_report_le` gives at most $K \cdot 2^{-29}$. Same hypotheses. -/
theorem finality_bad_report_le_full {S Vt Hb : Type} [Fintype S] [DecidableEq S] (K : ℕ)
    (H : Finset (Fin 1023)) (hmal : 3 * (1023 - H.card) ≤ 1023)
    (slot : Fin K → S) (q : Fin K → List (Option WorkReport)) (hC : ∀ k, (q k).length = 341)
    (core : Fin K → ℕ) (w : Fin K → WorkReport) (hqc : ∀ k, (q k)[core k]? = some (some (w k)))
    (le : SlotDraws S 1023 341 → Hb → Hb → Prop)
    (htrans : ∀ r a b t, le r a b → le r b t → le r a t)
    (voters : SlotDraws S 1023 341 → List Vt) (honest : SlotDraws S 1023 341 → Vt → Bool)
    (f threshold : SlotDraws S 1023 341 → ℕ)
    (hbad : ∀ r, ((voters r).filter fun v => !honest r v).length ≤ f r)
    (hth : ∀ r, 2 * f r + 1 ≤ threshold r)
    (fin : SlotDraws S 1023 341 → Precommit Vt Hb → Hb → Bool)
    (rv : SlotDraws S 1023 341 → Precommit Vt Hb → Hb → View)
    (cur : SlotDraws S 1023 341 → Precommit Vt Hb → ℕ)
    (R : SlotDraws S 1023 341 → Hb → List WorkReport)
    (slotOf : SlotDraws S 1023 341 → Hb → S) (availOf : SlotDraws S 1023 341 → Hb → List (Option WorkReport))
    (hH1 : ∀ r (p : Precommit Vt Hb) a k, honest r p.voter = true →
      slotOf r a = slot k → availOf r a = q k →
      ∀ i ∈ H, w k ∈ selOf (q k) (r (slot k) i) →
        (rv r p a).announced 0 (reportHash (w k)) i.val = true)
    (hH2 : ∀ r (p : Precommit Vt Hb) a k, honest r p.voter = true →
      slotOf r a = slot k → availOf r a = q k → 1 ≤ cur r p →
      ∀ i ∈ H, w k ∈ selOf (q k) (r (slot k) i) →
        (rv r p a).negative (reportHash (w k)) i.val = true)
    (hH3 : ∀ r (p : Precommit Vt Hb) a k, honest r p.voter = true →
      slotOf r a = slot k → availOf r a = q k →
      ∀ i ∈ H, (rv r p a).positive (reportHash (w k)) i.val = false) :
    Measure.uniformOfFinset (Finset.univ : Finset (SlotDraws S 1023 341))
        {r | ∃ (B : Hb) (c : List (Precommit Vt Hb)),
          IsCommit (le r) (voters r) (threshold r) B c ∧
          Disciplined (le r) (honest r) (paperView 1023 (fin r) (rv r) (cur r) (R r)) c ∧
          ∃ (a : Hb) (k : Fin K), le r a B ∧ w k ∈ R r a ∧
            slotOf r a = slot k ∧ availOf r a = q k ∧
            ∀ p ∈ c, honest r p.voter = true → fin r p a = false}
      ≤ K * (2 ^ 29 : ENNReal)⁻¹ :=
  (finality_bad_report_le 1023 341 K H hmal slot q hC core w hqc le htrans voters honest f
    threshold hbad hth fin rv cur R slotOf availOf hH1 hH2 hH3).trans
    (by gcongr; exact eps0_341_pow_le _ (by omega))

end JAM.Auditing.Proofs
