import JAM.Theorems.Security.Round

/-!
# Conservation for one parallel round $\Delta_*$ (GP v0.8.1 eq. `accpar`)
-/

namespace JAM.Security

open PVM

/-! ## Sums over maps -/

theorem nodup_eraseDups (l : List Nat) : l.eraseDups.Nodup := by
  match l with
  | [] => exact List.nodup_nil
  | a :: as =>
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨?_, nodup_eraseDups _⟩
    rw [List.mem_eraseDups, List.mem_filter]
    simp
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- `X` without the keys `L`. -/
def dropKeys (L : List Nat) (X : Accounts) : Accounts := L.foldl (fun d k => d.erase k) X

theorem dropKeys_get (L : List Nat) (X : Accounts) (k : Nat) :
    (dropKeys L X).get? k = if k ∈ L then none else X.get? k := by
  unfold dropKeys
  induction L generalizing X with
  | nil => simp
  | cons x L ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hx : k = x
    · subst hx; by_cases hl : k ∈ L <;> simp only [hl, true_or, ↓reduceIte, get?_erase_same]
    · by_cases hl : k ∈ L <;> simp only [hl, hx, false_or, or_false, ↓reduceIte, get?_erase_ne _ hx]

theorem fundsAt_erase_ne {X : Accounts} {k k' : Nat} (h : k' ≠ k) :
    fundsAt (X.erase k) k' = fundsAt X k' := by
  unfold fundsAt; rw [get?_erase_ne _ h]

theorem totalBalance_split (L : List Nat) (hL : L.Nodup) (X : Accounts) :
    totalBalance X = (L.map (fundsAt X)).sum + totalBalance (dropKeys L X) := by
  unfold dropKeys
  induction L generalizing X with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hx, hL⟩ := List.nodup_cons.1 hL
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [totalBalance_erase X x, ih hL (X.erase x)]
    have : L.map (fundsAt (X.erase x)) = L.map (fundsAt X) :=
      List.map_congr_left fun k hk => fundsAt_erase_ne (fun h => hx (h ▸ hk))
    rw [this]; omega

theorem totalBalance_of_none {X : Accounts} (h : ∀ k, X.get? k = none) : totalBalance X = 0 := by
  have : X.toList = [] := by
    cases hl : X.toList with
    | nil => rfl
    | cons p l =>
      have := mem_toList.1 (show (p.1, p.2) ∈ X.toList by rw [hl]; exact .head _)
      rw [h] at this; cases this
  unfold totalBalance; rw [this]; rfl

theorem totalBalance_keys (X : Accounts) :
    totalBalance X = (X.keys.map (fundsAt X)).sum := by
  rw [totalBalance_split X.keys Std.ExtTreeMap.nodup_keys X,
    totalBalance_of_none (X := dropKeys _ _) (fun k => ?_), Nat.add_zero]
  rw [dropKeys_get]
  split
  · rfl
  · rename_i hk
    cases hX : X.get? k with
    | none => rfl
    | some a =>
      exact absurd (Std.ExtTreeMap.mem_keys.2 (Std.ExtTreeMap.mem_iff_contains.2 (contains_of_get? hX))) hk

/-- A map that is the disjoint union of `A` and `B` has their total funds. -/
theorem totalBalance_union {X A B : Accounts} (hX : ∀ k, X.get? k = (A.get? k).or (B.get? k))
    (hd : ∀ k, A.contains k = true → B.get? k = none) :
    totalBalance X = totalBalance A + totalBalance B := by
  rw [totalBalance_split A.keys Std.ExtTreeMap.nodup_keys X, totalBalance_keys A]
  have h1 : A.keys.map (fundsAt X) = A.keys.map (fundsAt A) := by
    apply List.map_congr_left
    intro k hk
    have hc := Std.ExtTreeMap.mem_iff_contains.1 (Std.ExtTreeMap.mem_keys.1 hk)
    unfold fundsAt; rw [hX]
    cases hA : A.get? k with
    | none => rw [contains_eq, hA] at hc; cases hc
    | some a => rfl
  have h2 : dropKeys A.keys X = B := by
    apply Std.ExtTreeMap.ext_getElem?
    intro k
    rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, dropKeys_get, hX]
    split
    · rename_i hk
      exact (hd k (Std.ExtTreeMap.mem_iff_contains.1 (Std.ExtTreeMap.mem_keys.1 hk))).symm
    · rename_i hk
      cases hA : A.get? k with
      | none => rfl
      | some a =>
        exact absurd (Std.ExtTreeMap.mem_keys.2 (Std.ExtTreeMap.mem_iff_contains.2 (contains_of_get? hA))) hk
  rw [h1, h2]

/-! ## The new accounts' funds -/

theorem collectInner_pure (d n0 : Accounts) (L : List (Nat × ServiceAccount)) (n' n1 : Accounts)
    (h : L.foldlM (fun a b => collectStep d n0 a b.1 b.2) n' = .ok n1) :
    n1 = (L.filter (fun p => !d.contains p.1)).foldl (fun a b => a.insert b.1 b.2) n' ∧
      ∀ p ∈ L, d.contains p.1 = false → n0.contains p.1 = false := by
  induction L generalizing n' with
  | nil => cases h; exact ⟨rfl, fun _ h => nomatch h⟩
  | cons x L ih =>
    simp only [List.foldlM_cons, collectStep] at h
    by_cases hd : d.contains x.1 = true
    · simp only [hd, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := ih n' h
      refine ⟨by rw [h1]; simp [List.filter_cons, hd], fun p hp hpd => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [hd] at hpd; cases hpd
      · exact h2 p hp hpd
    · by_cases hn : n0.contains x.1 = true
      · simp only [hd, hn, ↓reduceIte] at h; cases h
      · simp only [hd, hn, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨h1, h2⟩ := ih _ h
        refine ⟨by rw [h1]; simp [List.filter_cons, hd], fun p hp hpd => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact Bool.eq_false_iff.2 hn
        · exact h2 p hp hpd

/-- The total funds of $\mathbf{n}$ (`collectNew`): the sum, over the services' post-state accounts,
    of the funds of their accounts outside $\mathbf{d}$. -/
theorem collectNew_total {d : Accounts} {outs : List Accounts} {n : Accounts}
    (h : collectNew d outs = .ok n) :
    totalBalance n = (outs.map fun acc => totalBalance (dropKeys d.keys acc)).sum := by
  unfold collectNew at h
  suffices H : ∀ (n0 : Accounts), (∀ k, n0.contains k = true → d.contains k = false) →
      ∀ (os : List Accounts) n1, os.foldlM (fun (n : Accounts) (acc : Accounts) =>
        acc.foldlM (collectStep d n) n) n0 = Except.ok n1 →
      totalBalance n1 = totalBalance n0 + (os.map fun acc => totalBalance (dropKeys d.keys acc)).sum by
    have := H ∅ (fun k hk => by simp at hk) outs n h
    rw [this, totalBalance_of_none (fun k => by simp)]; simp
  intro n0 h0 os
  induction os generalizing n0 with
  | nil => intro n1 h; cases h; simp
  | cons acc os ih =>
    intro n1 h
    simp only [List.foldlM_cons] at h
    cases hi : acc.foldlM (collectStep d n0) n0 with
    | error err => rw [hi] at h; cases h
    | ok n2 =>
      rw [hi] at h
      rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList] at hi
      obtain ⟨hn2, hnc⟩ := collectInner_pure d n0 acc.toList n0 n2 hi
      have hpw : (acc.toList.filter (fun p => !d.contains p.1)).Pairwise (fun a b => a.1 ≠ b.1) :=
        (toList_pairwise_ne acc).filter _
      have hget : ∀ k, n2.get? k = ((dropKeys d.keys acc).get? k).or (n0.get? k) := by
        intro k
        have hfl := foldl_insert_get _ hpw n0 k
        rw [← hn2] at hfl
        rw [dropKeys_get]
        have hkd : (k ∈ d.keys) ↔ d.contains k = true := by
          rw [Std.ExtTreeMap.mem_keys]; exact Std.ExtTreeMap.mem_iff_contains
        by_cases hk : d.contains k = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (hkd.2 hk)), Option.none_or]
          exact hfl.2 fun a ha => by
            rw [List.mem_filter] at ha; rw [hk] at ha; simp at ha
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hk (hkd.1 h)))]
          cases ha : acc.get? k with
          | none =>
            rw [Option.none_or]
            exact hfl.2 fun a h' => by
              rw [List.mem_filter, mem_toList, ha] at h'; cases h'.1
          | some a =>
            rw [Option.some_or]
            exact hfl.1 a (by
              rw [List.mem_filter, mem_toList]; exact ⟨ha, by simp only [Bool.not_eq_true'] ; exact Bool.eq_false_iff.2 hk⟩)
      have hdisj : ∀ k, (dropKeys d.keys acc).contains k = true → n0.get? k = none := by
        intro k hk
        rw [contains_eq, dropKeys_get] at hk
        split at hk
        · cases hk
        · rename_i hkd
          cases ha : acc.get? k with
          | none => rw [ha] at hk; cases hk
          | some a =>
            have hdk : d.contains k = false := by
              cases hc : d.contains k
              · rfl
              · exact absurd (Std.ExtTreeMap.mem_keys.2 (Std.ExtTreeMap.mem_iff_contains.2 hc)) hkd
            have := hnc (k, a) (mem_toList.2 ha) hdk
            cases hg : n0.get? k with
            | none => rfl
            | some b => rw [contains_eq, hg] at this; cases this
      have htot := totalBalance_union hget hdisj
      have h0' : ∀ k, n2.contains k = true → d.contains k = false := by
        intro k hk
        rw [contains_eq, hget] at hk
        cases hdk : (dropKeys d.keys acc).get? k with
        | some a =>
          rw [dropKeys_get] at hdk
          split at hdk
          · cases hdk
          · rename_i hkd
            cases hc : d.contains k
            · rfl
            · exact absurd (Std.ExtTreeMap.mem_keys.2 (Std.ExtTreeMap.mem_iff_contains.2 hc)) hkd
        | none =>
          rw [hdk, Option.none_or] at hk
          exact h0 k (by rw [contains_eq]; exact hk)
      rw [ih n2 h0' n1 h, htot]
      simp only [List.map_cons, List.sum_cons]
      omega

end JAM.Security
