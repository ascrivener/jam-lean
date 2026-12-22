import Mathlib
import JAM.Theorems.Auditing

/-!
# How often the shuffle misses an element (GP v0.8.1 Appendix F)

$\mathcal{F}(\mathbf{s}, \mathbf{r})$ (eq. `suffle`) draws index $r_j \bmod l$ at step $j$, with $l$
the length left. With the $r_j$ uniform on $[0, M)$, a given element of $\mathbf{s}$ is missed at a
step with probability at most $1 - \lfloor M / l \rfloor / M$, and is still in the list if missed.
`missCount_le` counts this exactly, in naturals: of the $M^n$ sequences, at most
$M^{n-k} \prod_{j<k} (M - \lfloor M / (n-j) \rfloor)$ leave $x$ out of the first $k$ outputs. When
$M$ is a multiple of every $l$ the bound is the uniform shuffle's $1 - k/n$; otherwise it includes
the modulo bias.
-/

namespace JAM.Auditing.Proofs

open JAM.Shuffle JAM.Auditing

variable {α : Type} [DecidableEq α]

/-- The sequences $\mathbf{r} \in [0, M)^n$ for which $x$ is not among the first $k$ items of
    $\mathcal{F}(\mathbf{s}, \mathbf{r})$. -/
def missCount (M n : ℕ) (x : α) (s : List α) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun r : Fin n → Fin M =>
    x ∉ (shuffle s (List.ofFn fun j => (r j : ℕ))).take k).card

/-- $\prod_{j<k} (M - \lfloor M / (n-j) \rfloor)$. -/
def missBound (M n k : ℕ) : ℕ := ∏ j ∈ Finset.range k, (M - M / (n - j))

theorem missBound_succ (M n k : ℕ) :
    missBound M (n + 1) (k + 1) = (M - M / (n + 1)) * missBound M n k := by
  unfold missBound
  rw [Finset.prod_range_succ']
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 2
  omega

/-- The values $a \in [0, M)$ with $\mathbf{s}_{a \bmod l} \neq x$ number at most
    $M - \lfloor M / l \rfloor$ when $x \in \mathbf{s}$. -/
theorem card_miss_le (M : ℕ) (s : List α) (x : α) (y : α) (hx : x ∈ s) :
    (Finset.univ.filter fun a : Fin M => ¬ s.getD (a.val % s.length) y = x).card
      ≤ M - M / s.length := by
  obtain ⟨p, hp, hpx⟩ := List.getElem_of_mem hx
  set l := s.length
  have hl : 0 < l := by omega
  -- the multiples p + l t, t < M / l, all hit x
  have hhit : M / l ≤ (Finset.univ.filter fun a : Fin M => s.getD (a.val % l) y = x).card := by
    have hinj : ∀ t : Fin (M / l), p + l * t.val < M := by
      intro t
      have h1 : l * (t.val + 1) ≤ l * (M / l) := Nat.mul_le_mul_left _ t.isLt
      have h2 : l * (M / l) ≤ M := Nat.mul_div_le M l
      nlinarith
    let f : Fin (M / l) ↪ Fin M :=
      ⟨fun t => ⟨p + l * t.val, hinj t⟩, by
        intro t u h
        simp only [Fin.mk.injEq] at h
        ext
        exact Nat.eq_of_mul_eq_mul_left hl (by omega)⟩
    have hsub : (Finset.univ.map f) ⊆
        (Finset.univ.filter fun a : Fin M => s.getD (a.val % l) y = x) := by
      intro a ha
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at ha
      obtain ⟨t, rfl⟩ := ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      show s.getD ((p + l * t.val) % l) y = x
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
      simp [hpx]
    have := Finset.card_le_card hsub
    simpa using this
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin M))) (fun a : Fin M => s.getD (a.val % l) y = x)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  omega

omit [DecidableEq α] in
/-- One step of $\mathcal{F}$, written out. -/
theorem shuffle_cons_cons (y : α) (ys : List α) (a : ℕ) (r : List ℕ) :
    shuffle (y :: ys) (a :: r) =
      (y :: ys).getD (a % (ys.length + 1)) y ::
        shuffle (((y :: ys).set (a % (ys.length + 1))
          ((y :: ys).getLast (List.cons_ne_nil y ys))).take ys.length) r := by
  rw [shuffle]; simp

omit [DecidableEq α] in
/-- If step 0 of $\mathcal{F}$ did not draw $x$, then $x$ is still in the list. -/
theorem mem_rest (y : α) (ys : List α) (i : ℕ) (x : α) (hx : x ∈ y :: ys)
    (hi : (y :: ys).getD (i % (ys.length + 1)) y ≠ x) :
    x ∈ ((y :: ys).set (i % (ys.length + 1))
      ((y :: ys).getLast (List.cons_ne_nil y ys))).take ys.length := by
  have hlt : i % (ys.length + 1) < (y :: ys).length := Nat.mod_lt _ (by simp)
  have hp := perm_swap_step (y :: ys) (List.cons_ne_nil y ys) _ hlt
  have hg : (y :: ys).getD (i % (ys.length + 1)) y = (y :: ys)[i % (ys.length + 1)] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  rw [hg] at hi
  have := hp.mem_iff.mp hx
  simp only [List.length_cons, Nat.add_sub_cancel, List.mem_cons] at this
  rcases this with h | h
  · exact absurd h.symm hi
  · exact h

/-- **The miss count.** For $x \in \mathbf{s}$ with $|\mathbf{s}| = n$ and $k \le n$, at most
    $M^{n-k} \prod_{j<k} (M - \lfloor M/(n-j) \rfloor)$ of the $M^n$ sequences $\mathbf{r} \in [0, M)^n$
    leave $x$ out of the first $k$ items of $\mathcal{F}(\mathbf{s}, \mathbf{r})$. -/
theorem missCount_le (M : ℕ) (x : α) :
    ∀ (k n : ℕ) (s : List α), s.length = n → x ∈ s → k ≤ n →
      missCount M n x s k ≤ M ^ (n - k) * missBound M n k := by
  intro k
  induction k with
  | zero =>
    intro n s _ _ _
    unfold missCount missBound
    simp only [List.take_zero, List.not_mem_nil, not_false_eq_true, Finset.filter_true,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.sub_zero, Finset.range_zero,
      Finset.prod_empty, mul_one, le_refl]
  | succ k ih =>
    intro n s hn hx hk
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨y, ys, rfl⟩ : ∃ y ys, s = y :: ys := by
      cases s with
      | nil => simp at hx
      | cons y ys => exact ⟨y, ys, rfl⟩
    have hys : ys.length = n' := by simpa using hn
    -- split r into its head a and tail g
    unfold missCount
    rw [Finset.card_filter]
    rw [← (Fin.consEquiv fun _ : Fin (n' + 1) => Fin M).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [shuffle_cons_cons, List.take_succ_cons, List.mem_cons, not_or, hys]
    -- each a contributes the tail's miss count, or 0 if it draws x
    have hstep : ∀ a : Fin M,
        (∑ g : Fin n' → Fin M,
          if ¬x = (y :: ys).getD (a.val % (n' + 1)) y ∧
              x ∉ List.take k (shuffle (((y :: ys).set (a.val % (n' + 1))
                ((y :: ys).getLast (List.cons_ne_nil y ys))).take n')
                (List.ofFn fun j => (g j : ℕ))) then 1 else 0)
          ≤ if (y :: ys).getD (a.val % (n' + 1)) y ≠ x
            then M ^ (n' - k) * missBound M n' k else 0 := by
      intro a
      by_cases ha : (y :: ys).getD (a.val % (n' + 1)) y = x
      · have ha' := ha
        simp only [List.getD_eq_getElem?_getD] at ha'
        simp [ha']
      · simp only [ne_eq, ha, not_false_eq_true, ite_true]
        have hne : ¬x = (y :: ys).getD (a.val % (n' + 1)) y := fun h => ha h.symm
        simp only [hne, not_false_eq_true, true_and]
        rw [← Finset.card_filter]
        have hmem := mem_rest y ys a.val x hx (by rw [hys]; exact ha)
        rw [hys] at hmem
        exact ih n' _ (by simp [hys]) hmem (by omega)
    refine (Finset.sum_le_sum fun a _ => hstep a).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hc := card_miss_le M (y :: ys) x y hx
    simp only [List.length_cons, hys] at hc
    rw [missBound_succ, show n' + 1 - (k + 1) = n' - k by omega]
    calc _ ≤ (M - M / (n' + 1)) * (M ^ (n' - k) * missBound M n' k) :=
          Nat.mul_le_mul_right _ hc
      _ = _ := by ring

end JAM.Auditing.Proofs
