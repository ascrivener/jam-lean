import JAM.Theorems.Confinement

namespace JAM.Security

/-- $2^{32} - 2^8 - \mathsf{S}$: the number of public service ids, $[\mathsf{S}, 2^{32} - 2^8)$
    (GP v0.8.1 eq. `newserviceindex`). -/
def publicIds : Nat := 2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex

/-- The $j$-th id `check` tries from $i$: $\mathsf{S} + ((i - \mathsf{S} + j) \bmod P)$. -/
def cand (i j : Nat) : Nat := Constants.Cminpublicindex + (i - Constants.Cminpublicindex + j) % publicIds

theorem cand_succ (i j : Nat) (_hi : Constants.Cminpublicindex ≤ i) :
    cand ((i - Constants.Cminpublicindex + 1) % (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex) +
      Constants.Cminpublicindex) j = cand i (j + 1) := by
  simp only [cand, publicIds, Constants.Cminpublicindex] at *
  rw [Nat.add_sub_cancel]
  omega

theorem cand_zero (i : Nat) (hi : Constants.Cminpublicindex ≤ i)
    (hi' : i < Constants.Cminpublicindex + publicIds) : cand i 0 = i := by
  simp only [cand, publicIds, Constants.Cminpublicindex] at *
  omega

theorem cand_inj (i : Nat) {j k : Nat} (hj : j < publicIds) (hk : k < publicIds)
    (h : cand i j = cand i k) : j = k := by
  simp only [cand, publicIds, Constants.Cminpublicindex] at *
  omega

theorem cand_range (i j : Nat) :
    Constants.Cminpublicindex ≤ cand i j ∧ cand i j < Constants.Cminpublicindex + publicIds := by
  simp only [cand, publicIds, Constants.Cminpublicindex]
  omega

/-- `checkId` returns the first id it tries that is not an account, or, when every one of its
    `n` tries is an account, the next candidate. -/
theorem checkId_cases (d : Accounts) : ∀ (n i : Nat), Constants.Cminpublicindex ≤ i →
    i < Constants.Cminpublicindex + publicIds →
    (∃ j < n, checkId d n i = cand i j ∧ d.contains (cand i j) = false) ∨
      ((∀ j < n, d.contains (cand i j) = true) ∧ checkId d n i = cand i n) := by
  intro n
  induction n with
  | zero => intro i hi hi'; right; exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), by
      simp only [checkId]; exact (cand_zero i hi hi').symm⟩
  | succ n ih =>
    intro i hi hi'
    simp only [checkId]
    split
    · rename_i hc
      have h1 : Constants.Cminpublicindex ≤ (i - Constants.Cminpublicindex + 1) %
          (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex) + Constants.Cminpublicindex := by
        simp only [Constants.Cminpublicindex]; omega
      have h2 : (i - Constants.Cminpublicindex + 1) % (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex) +
          Constants.Cminpublicindex < Constants.Cminpublicindex + publicIds := by
        simp only [Constants.Cminpublicindex, publicIds]; omega
      rcases ih _ h1 h2 with ⟨j, hj, hr, hnc⟩ | ⟨hall, hr⟩
      · left
        refine ⟨j + 1, by omega, ?_, ?_⟩
        · rw [hr, cand_succ i j hi]
        · rw [← cand_succ i j hi]; exact hnc
      · right
        refine ⟨fun j hj => ?_, by rw [hr, cand_succ i n hi]⟩
        cases j with
        | zero => rw [cand_zero i hi hi']; exact hc
        | succ j => rw [← cand_succ i j hi]; exact hall j (by omega)
    · rename_i hc
      left
      exact ⟨0, by omega, (cand_zero i hi hi').symm, by rw [cand_zero i hi hi']; exact Bool.eq_false_iff.mpr hc⟩

/-- A duplicate-free list inside another is no longer. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ a ∈ l₁, a ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l₁, l₂, hn, hs => by
    have ha : a ∈ l₂ := hs a (by simp)
    have hn' := List.nodup_cons.1 hn
    have := nodup_length_le_of_subset l₁ (l₂.erase a) hn'.2 (fun b hb => by
      have hba : b ≠ a := fun h => hn'.1 (h ▸ hb)
      exact (List.mem_erase_of_ne hba).2 (hs b (by simp [hb])))
    rw [List.length_erase_of_mem ha] at this
    have : 0 < l₂.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- **`check` finds a fresh id** (GP v0.8.1 eq. `newserviceindex`): from a public id $i$, with
    fewer than $P$ accounts, `checkId d (|d| + 1) i` is not an account, and it is among the first
    $|\mathbf{d}| + 1$ ids tried. -/
theorem checkId_fresh (d : Accounts) (i : Nat) (hi : Constants.Cminpublicindex ≤ i)
    (hi' : i < Constants.Cminpublicindex + publicIds) (hd : d.size + 1 ≤ publicIds) :
    ∃ j ≤ d.size, checkId d (d.size + 1) i = cand i j ∧ d.contains (cand i j) = false := by
  rcases checkId_cases d (d.size + 1) i hi hi' with ⟨j, hj, hr, hnc⟩ | ⟨hall, -⟩
  · exact ⟨j, by omega, hr, hnc⟩
  · exfalso
    have hle := nodup_length_le_of_subset ((List.range (d.size + 1)).map (cand i)) d.keys
      (by
        refine List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem ?_)
        intro j k hj hk hjk h
        simp only [List.mem_range] at hj hk
        have := cand_inj i (by omega) (by omega) h
        omega)
      (by
        intro a ha
        simp only [List.mem_map, List.mem_range] at ha
        obtain ⟨j, hj, rfl⟩ := ha
        exact Std.ExtTreeMap.mem_keys.2 (Std.ExtTreeMap.contains_iff_mem.1 (hall j hj)))
    simp only [List.length_map, List.length_range, Std.ExtTreeMap.length_keys] at hle
    omega

end JAM.Security
