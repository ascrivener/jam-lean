import JAM.Theorems.Confinement

namespace JAM.Security

/-- What an account holds: its balance $b$ and its supervisor balance (GP v0.8.1 eq.
    `serviceaccount`). -/
def _root_.JAM.ServiceAccount.funds (a : ServiceAccount) : Nat := a.balance + a.supervisorBalance

/-- The total funds of all accounts, $\sum_{a \in \mathcal{V}(\mathbf{d})} (a_b + a_{b'})$. -/
def totalBalance (d : Accounts) : Nat := (d.toList.map fun p => p.2.funds).sum

/-- The funds at `k`, 0 if `k` is not an account. -/
def fundsAt (d : Accounts) (k : Nat) : Nat := ((d.get? k).map ServiceAccount.funds).getD 0

theorem toList_nodup (d : Accounts) : d.toList.Nodup := by
  have h := Std.ExtTreeMap.distinct_keys_toList (t := d)
  refine h.imp ?_
  intro a b hab heq
  apply hab
  rw [heq]; exact Std.ReflCmp.compare_self

theorem mem_toList {d : Accounts} {k : Nat} {a : ServiceAccount} :
    (k, a) ∈ d.toList ↔ d.get? k = some a := by
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.get?_eq_getElem?]

/-- `toList` of a map is, up to order, the entry at `k` (if any) followed by `toList` of the
    map without `k`. -/
theorem toList_perm_erase (d : Accounts) (k : Nat) :
    d.toList.Perm (((d.get? k).map (k, ·)).toList ++ (d.erase k).toList) := by
  apply (List.perm_ext_iff_of_nodup (toList_nodup d) ?_).2
  · intro ⟨k', a'⟩
    rw [mem_toList, List.mem_append, mem_toList]
    by_cases hk : k' = k
    · subst hk
      simp only [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_erase_self]
      cases d[k']? <;> simp [eq_comm]
    · have hne : ¬ compare k k' = .eq := fun hc => hk (Nat.compare_eq_eq.1 hc).symm
      simp only [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_erase, hne]
      cases d[k]? <;> simp [hk]
  · rw [List.nodup_append]
    refine ⟨?_, toList_nodup _, ?_⟩
    · cases d.get? k <;> simp
    · intro p hp q hq hpq
      subst hpq
      cases h : d.get? k with
      | none => simp only [h, Option.map_none, Option.toList_none, List.not_mem_nil] at hp
      | some a =>
        simp only [h, Option.map_some, Option.toList_some, List.mem_singleton] at hp
        subst hp
        rw [mem_toList] at hq
        simp [Std.ExtTreeMap.get?_eq_getElem?] at hq

theorem totalBalance_erase (d : Accounts) (k : Nat) :
    totalBalance d = fundsAt d k + totalBalance (d.erase k) := by
  unfold totalBalance fundsAt
  rw [((toList_perm_erase d k).map _).sum_nat]
  cases d.get? k <;> simp

theorem totalBalance_insert (d : Accounts) (k : Nat) (a : ServiceAccount) :
    totalBalance (d.insert k a) + fundsAt d k = totalBalance d + a.funds := by
  rw [totalBalance_erase (d.insert k a) k, totalBalance_erase d k]
  have : (d.insert k a).erase k = d.erase k := by
    apply Std.ExtTreeMap.ext_getElem?
    intro k'
    by_cases hk : k = k'
    · subst hk; simp
    · have hne : ¬ compare k k' = .eq := fun hc => hk (Nat.compare_eq_eq.1 hc)
      simp [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, hne]
  rw [this]
  simp only [fundsAt, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert_self,
    Option.map_some, Option.getD_some]
  omega

end JAM.Security
