import JAM.Theorems.Security.RoundFunds

/-!
# Isolation and accounting for a block's accumulation (GP v0.8.1 eq. `accseq`, §12)
-/

namespace JAM.Security

open PVM

theorem effectiveSupervisor_ne {d : Accounts} {k : Nat} (h : effectiveSupervisor d k ≠ k) :
    d.contains (effectiveSupervisor d k) = true := by
  obtain ⟨a, b, -, -, hb, -⟩ := effectiveSupervisor_eq rfl (Ne.symm h)
  exact contains_of_get? hb

/-- What $\Delta_+$'s partition $T$ (eq. `accseq`) guarantees of the transfers it lets through
    ($\mathbf{t}^!$): a destination is its own effective supervisor, or its effective supervisor
    is not accumulated this round (not in `s`, not a destination of $\mathbf{t}^!$). -/
theorem partitionXfers_bang (s : List Nat) (d : Accounts) (t : List DeferredTransfer) (i : List Nat) :
    (∀ x ∈ (partitionXfers s d t i).1, effectiveSupervisor d x.dest = x.dest ∨
      (effectiveSupervisor d x.dest ∉ s ∧ effectiveSupervisor d x.dest ∉ i ∧
        ∀ y ∈ (partitionXfers s d t i).1, y.dest ≠ effectiveSupervisor d x.dest)) ∧
    (∀ y ∈ (partitionXfers s d t i).1, ∀ z ∈ i, z ≠ y.dest → effectiveSupervisor d z ≠ y.dest) := by
  induction t generalizing i with
  | nil => simp [partitionXfers]
  | cons x ts ih =>
    simp only [partitionXfers]
    split
    · rename_i h
      simp only [h, Bool.true_or, ↓reduceIte]
      exact ih i
    · rename_i h
      have hq1 : d.contains x.dest = true → effectiveSupervisor d x.dest ≠ x.dest →
          effectiveSupervisor d x.dest ∉ s ∧ effectiveSupervisor d x.dest ∉ i := by
        intro hc hne
        constructor <;> intro hm <;> apply h <;> simp [hc, hm, hne, List.contains_iff_mem]
      have hq2 : ∀ z ∈ i, z ≠ x.dest → effectiveSupervisor d z ≠ x.dest := by
        intro z hz hzx hez
        apply h
        simp only [Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨z, hz, by simp [hzx, hez]⟩
      have hif : ((false || !d.contains x.dest) = true) ↔ d.contains x.dest = false := by simp
      simp only [show ((d.contains x.dest && (s.contains (effectiveSupervisor d x.dest) ||
          i.contains (effectiveSupervisor d x.dest)) && effectiveSupervisor d x.dest != x.dest ||
          i.any fun z => z != x.dest && effectiveSupervisor d z == x.dest) = false) from
            Bool.eq_false_iff.2 h]
      generalize hi' : (if (false || !d.contains x.dest) = true then i else x.dest :: i) = i'
      have hii' : ∀ z ∈ i, z ∈ i' := by
        intro z hz; rw [← hi']; split
        · exact hz
        · exact .tail _ hz
      have hxi' : d.contains x.dest = true → x.dest ∈ i' := by
        intro hc; rw [← hi']; split
        · rename_i hh; simp [hc] at hh
        · exact .head _
      obtain ⟨ih1, ih2⟩ := ih i'
      simp only [List.mem_cons]
      refine ⟨fun y hy => ?_, fun y hy z hz hzy => ?_⟩
      · rcases hy with rfl | hy
        · by_cases hne : effectiveSupervisor d y.dest = y.dest
          · exact .inl hne
          · have hc : d.contains y.dest = true := by
              cases hc : d.contains y.dest
              · exfalso; apply hne; unfold effectiveSupervisor
                rw [contains_eq] at hc
                cases hg : d.get? y.dest with
                | none => rfl
                | some _ => rw [hg] at hc; cases hc
              · rfl
            obtain ⟨h1, h2⟩ := hq1 hc hne
            refine .inr ⟨h1, h2, fun w hw => ?_⟩
            rcases hw with rfl | hw
            · exact Ne.symm hne
            · intro hwe
              exact ih2 w hw y.dest (hxi' hc) (fun h' => hne (h' ▸ hwe.symm)) hwe.symm
        · rcases ih1 y hy with h1 | ⟨h1, h2, h3⟩
          · exact .inl h1
          · refine .inr ⟨h1, fun hm => h2 (hii' _ hm), fun w hw => ?_⟩
            rcases hw with rfl | hw
            · intro hwe
              by_cases hc : d.contains w.dest = true
              · exact h2 (hwe ▸ hxi' hc)
              · have : d.contains (effectiveSupervisor d y.dest) = true := by
                  by_cases hne : effectiveSupervisor d y.dest = y.dest
                  · exact absurd (hne ▸ h3 y (by exact hy)) (fun h => h rfl)
                  · exact effectiveSupervisor_ne hne
                rw [← hwe] at this; exact hc this
            · exact h3 w hw
      · rcases hy with rfl | hy
        · exact hq2 z hz hzy
        · exact ih2 y hy z (hii' z hz) hzy

/-- `hpart` of `accPar_conserves` holds for the transfers $\Delta_+$ lets through. -/
theorem accSeq_hpart (d : Accounts) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat)
    (t : List DeferredTransfer) :
    let tBang := (partitionXfers ((r.flatMap fun w => w.digests.map (·.service)) ++ f.keys) d t []).1
    ∀ x ∈ tBang, effectiveSupervisor d x.dest = x.dest ∨
      effectiveSupervisor d x.dest ∉ roundServices tBang r f := by
  intro tBang x hx
  rcases (partitionXfers_bang _ d t []).1 x hx with h | ⟨h1, -, h3⟩
  · exact .inl h
  · refine .inr fun hm => ?_
    rw [mem_roundServices] at hm
    rcases hm with ⟨w, hw, dg, hdg, hs⟩ | hf | ⟨y, hy, hyd⟩
    · apply h1; rw [← hs]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map]
      exact .inl ⟨w, hw, dg, hdg, rfl⟩
    · apply h1
      simp only [List.mem_append]
      exact .inr (Std.ExtTreeMap.mem_keys.2 hf)
    · exact h3 y hy hyd

end JAM.Security

