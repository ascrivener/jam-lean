import JAM.Theorems.Security.RoundFunds
import JAM.Theorems.Security.ZeroUsed

/-!
# A parallel round $\Delta_*$ with room for the gas it used

The facts about one round that the block's accumulation $\Delta_+$ (GP v0.8.1 eq. `accseq`) chains
round by round, with room in the public id range for the gas the round's services used
(`RoundRoom`'s second case):

* which services act in the round (`RoundActive`): a service of $\mathbf{s}$ with work digests,
  incoming transfers or gas used; every other service's outcome leaves the accounts alone;
* isolation with the acting services (`accPar_isolation_active`);
* where each account of the result comes from (`accPar_origin`);
* how many accounts the round adds (`accPar_size`).
-/

namespace JAM.Security

open PVM

/-! ## One run -/

theorem psiA_origin_room (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput)
    (hroom : RunRoom e.accounts.size g (psiA params entropy e t s g inputs).gasUsed)
    (k : Nat) (b : ServiceAccount)
    (hb : (psiA params entropy e t s g inputs).state.accounts.get? k = some b) :
    Origin e.accounts s t k b := by
  cases hs : e.accounts.get? s with
  | none =>
    unfold psiA at hb; rw [hs] at hb
    exact .inl ⟨b, hb, rfl, rfl⟩
  | some a =>
    obtain ⟨a', m, heq, hc, -, -, hp, -, -⟩ := psiA_some (params := params) (entropy := entropy)
      (t := t) (g := g) (inputs := inputs) hs
    obtain ⟨x, g', G', L', hx, hst, -, -, -⟩ := psiA_runOK hs heq hroom
    rw [hst] at hb
    rcases hx.origin k b hb with ⟨a0, h0, h1, h2⟩ | h
    · by_cases hks : k = s
      · subst hks
        rw [get?_insert_same] at h0; cases h0
        exact .inl ⟨a, hs, h1.trans hc, h2.trans hp⟩
      · rw [get?_insert_ne _ _ hks] at h0
        exact .inl ⟨a0, h0, h1, h2⟩
    · exact .inr h

theorem psiA_count_room (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput)
    (hroom : RunRoom e.accounts.size g (psiA params entropy e t s g inputs).gasUsed) :
    ∃ l : List Nat, (∀ k, (psiA params entropy e t s g inputs).state.accounts.contains k = true →
        e.accounts.contains k = false → k ∈ l) ∧
      l.length * Constants.CgasN ≤ (psiA params entropy e t s g inputs).gasUsed := by
  cases hs : e.accounts.get? s with
  | none =>
    refine ⟨[], fun k hk h0 => ?_, by simp⟩
    unfold psiA at hk; rw [hs] at hk
    rw [hk] at h0; cases h0
  | some a =>
    obtain ⟨a', m, heq, -, -, -, -, -, -⟩ := psiA_some (params := params) (entropy := entropy)
      (t := t) (g := g) (inputs := inputs) hs
    obtain ⟨x, g', G', L', hx, hst, -, -, l, hl, hlen⟩ := psiA_runOK hs heq hroom
    refine ⟨l, fun k hk h0 => hl k hk ?_, hlen⟩
    have hks : k ≠ s := fun h => by rw [h, contains_of_get? hs] at h0; cases h0
    rw [contains_insert_ne _ _ hks]; exact h0

/-! ## The services that act in a round -/

section
variable (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
  (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat)

/-- $s$ acts in the round: it is in $\mathbf{s}$ and has a work digest in $\mathbf{r}$, an incoming
    transfer in $\mathbf{t}$, or used gas. -/
def RoundActive (s : Nat) : Prop :=
  s ∈ roundServices t r f ∧ ((∃ w ∈ r, ∃ d ∈ w.digests, d.service = s) ∨ (∃ x ∈ t, x.dest = s) ∨
    0 < (roundAcc params entropy slot e t r f s).gasUsed)

/-- The gas the round's services used. -/
def roundUsed : Nat :=
  ((roundServices t r f).map fun s => (roundAcc params entropy slot e t r f s).gasUsed).sum

end

theorem accOne_inputs_nil {t : List DeferredTransfer} {r : List WorkReport} {s : Nat}
    (ht : ¬ ∃ x ∈ t, x.dest = s) (hr : ¬ ∃ w ∈ r, ∃ d ∈ w.digests, d.service = s)
    (G : WorkReport → WorkDigest → OperandTuple) :
    (t.filter (·.dest == s)).map AccumulateInput.transfer ++
      (r.flatMap fun w => (w.digests.filter (·.service == s)).map fun d =>
        AccumulateInput.operand (G w d)) = [] := by
  have h1 : t.filter (·.dest == s) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx hxs
    exact ht ⟨x, hx, by simpa using hxs⟩
  have h2 : (r.flatMap fun w => (w.digests.filter (·.service == s)).map fun d =>
      AccumulateInput.operand (G w d)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro w hw
    have : w.digests.filter (·.service == s) = [] := by
      rw [List.filter_eq_nil_iff]
      intro d hd hds
      exact hr ⟨w, hw, d, hd, by simpa using hds⟩
    rw [this]; rfl
  rw [h1, h2]; rfl

/-- The outcome `acc(s)` of a service in the round: it leaves the accounts as they were with nothing
    modified, or $s$ acts in the round and it is $\Psi_A$ for $s$ within the round's gas. -/
theorem roundAcc_view_active (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (s : Nat) :
    ((roundAcc params entropy slot e t r f s).state.accounts = e.accounts ∧
      (roundAcc params entropy slot e t r f s).modified = ∅) ∨
    (RoundActive params entropy slot e t r f s ∧ ∃ g inputs, g ≤ roundGas t r f ∧
      inSum inputs = xferSum (t.filter (·.dest == s)) ∧
      roundAcc params entropy slot e t r f s = psiA params entropy e slot s g inputs) := by
  rcases roundAcc_view params entropy slot e t r f s with h | ⟨hs, g, inputs, hg, hin, hpsi⟩
  · exact .inl h
  · by_cases hact : RoundActive params entropy slot e t r f s
    · exact .inr ⟨hact, g, inputs, hg, hin, hpsi⟩
    · left
      simp only [RoundActive, not_and, not_or, Nat.not_lt] at hact
      obtain ⟨hr, ht, hu⟩ := hact hs
      have hu0 : (roundAcc params entropy slot e t r f s).gasUsed = 0 := Nat.le_zero.1 hu
      rcases roundAcc_cases params entropy slot e t r f s with hacc | ⟨h1, h2, -⟩
      · rcases roundOut_cases params entropy slot e t r f s with ho | ho
        · rw [hacc, ho] at hu0 ⊢
          unfold accOne at hu0 ⊢
          dsimp only at hu0 ⊢
          rw [accOne_inputs_nil ht hr] at hu0 ⊢
          have := psiA_unused params entropy e slot s _ hu0
          exact ⟨by rw [this.1], this.2.1⟩
        · rw [hacc, ho]; exact ⟨rfl, rfl⟩
      · exact ⟨by rw [h1], h2⟩

theorem accPar_u {params : Params} {entropy : List UInt8} {slot : Nat} {e : PartialState}
    {t : List DeferredTransfer} {r : List WorkReport} {f : Std.ExtTreeMap Nat Nat}
    {st : PartialState} {t' : List DeferredTransfer} {b : List (Nat × List UInt8)}
    {u : List (Nat × Nat)}
    (h : accPar params entropy slot e t r f = .ok (st, t', b, u)) :
    u = (roundServices t r f).map fun s => (s, (roundAcc params entropy slot e t r f s).gasUsed) := by
  unfold accPar at h
  dsimp only at h
  cases hn : collectNew e.accounts ((roundServices t r f).map fun s =>
      (roundAcc params entropy slot e t r f s).state.accounts) with
  | error err =>
    simp only [roundServices, roundAcc, roundOut, roundNeeded] at hn
    rw [hn] at h
    cases h
  | ok n =>
    simp only [roundServices, roundAcc, roundOut, roundNeeded] at hn
    rw [hn] at h
    cases h
    rfl

theorem roundUsed_eq {params : Params} {entropy : List UInt8} {slot : Nat} {e : PartialState}
    {t : List DeferredTransfer} {r : List WorkReport} {f : Std.ExtTreeMap Nat Nat}
    {st : PartialState} {t' : List DeferredTransfer} {b : List (Nat × List UInt8)}
    {u : List (Nat × Nat)}
    (h : accPar params entropy slot e t r f = .ok (st, t', b, u)) :
    roundUsed params entropy slot e t r f = (u.map (·.2)).sum := by
  rw [accPar_u h, List.map_map]; rfl

/-- **Isolation of a parallel round, with the services that act** (GP v0.8.1 eq. `accpar`): as
    `accPar_isolation`, where the service that is $k$ or its effective supervisor, or that created
    $k$, acts in the round (`RoundActive`). Hypothesis: `IdRoom` for the gas the round used. -/
theorem accPar_isolation_active {params : Params} {entropy : List UInt8} {slot : Nat}
    {e : PartialState} {t : List DeferredTransfer} {r : List WorkReport} {f : Std.ExtTreeMap Nat Nat}
    {st : PartialState} {t' : List DeferredTransfer} {b : List (Nat × List UInt8)}
    {u : List (Nat × Nat)}
    (h : accPar params entropy slot e t r f = .ok (st, t', b, u))
    (hroom : IdRoom e.accounts.size (roundUsed params entropy slot e t r f)) (k : Nat) :
    st.accounts.get? k = e.accounts.get? k ∨
    (∃ s, RoundActive params entropy slot e t r f s ∧ Supervises e.accounts s k) ∨
    (∃ a a', e.accounts.get? k = some a ∧ st.accounts.get? k = some a' ∧ Provided slot a a') ∨
    (e.accounts.get? k = none ∧ ∃ s, RoundActive params entropy slot e t r f s ∧ ∃ a,
      st.accounts.get? k = some a ∧ a.created = slot ∧ a.parent = s) := by
  obtain ⟨n, hn, hst, -⟩ := accPar_ok h
  have hP := (integrateProvisions_from slot
    (n.foldl (fun mm k a => mm.insert k a) (roundMerged params entropy slot e t r f))
    ((roundServices t r f).foldl
      (fun p s => p.union (roundAcc params entropy slot e t r f s).provisions) ∅)).1 k
  rw [← hst, foldl_override_get, roundMerged_get] at hP
  by_cases hk : e.accounts.contains k = true
  · have hnk : n.get? k = none := by
      cases hnk : n.get? k with
      | none => rfl
      | some a => rw [(collectNew_iso hn k a hnk).1] at hk; cases hk
    rw [hnk, hk] at hP
    simp only [↓reduceIte, Option.none_or] at hP
    -- the run whose view M takes
    have key : ∀ π, (π = k ∨ π = effectiveSupervisor e.accounts k) →
        roundM params entropy slot e t r f k =
          (roundAcc params entropy slot e t r f π).state.accounts.get? k →
        st.accounts.get? k = e.accounts.get? k ∨
        (∃ s, RoundActive params entropy slot e t r f s ∧ Supervises e.accounts s k) ∨
        (∃ a a', e.accounts.get? k = some a ∧ st.accounts.get? k = some a' ∧ Provided slot a a') := by
      intro π hπ hM
      rcases roundAcc_view_active params entropy slot e t r f π with ⟨hv, -⟩ | ⟨hπs, -⟩
      · rw [hM, hv] at hP
        rcases hP with hP | ⟨a, a', h1, h2, h3⟩
        · exact .inl hP
        · exact .inr (.inr ⟨a, a', h1, h2, h3⟩)
      · refine .inr (.inl ⟨π, hπs, ?_⟩)
        rcases hπ with hπ | hπ
        · exact .inl hπ.symm
        · exact .inr hπ.symm
    have hcases : roundM params entropy slot e t r f k =
          (roundAcc params entropy slot e t r f k).state.accounts.get? k ∨
        roundM params entropy slot e t r f k = (roundAcc params entropy slot e t r f
          (effectiveSupervisor e.accounts k)).state.accounts.get? k := by
      unfold roundM; split
      · exact .inl rfl
      · exact .inr rfl
    rcases hcases with hM | hM
    · rcases key k (.inl rfl) hM with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inl h1))
    · rcases key _ (.inr rfl) hM with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inl h1))
  · have hke : e.accounts.get? k = none := by
      cases hg : e.accounts.get? k with
      | none => rfl
      | some a => exact absurd (contains_of_get? hg) hk
    have hk' : e.accounts.contains k = false := Bool.eq_false_iff.2 hk
    rw [hk'] at hP
    simp only [Bool.false_eq_true, ↓reduceIte, Option.or_none] at hP
    cases hnk : n.get? k with
    | none =>
      rw [hnk] at hP
      rcases hP with hP | ⟨a, a', h1, -, -⟩
      · exact .inl (hP.trans hke.symm)
      · cases h1
    | some a =>
      rw [hnk] at hP
      obtain ⟨-, acc, hacc, hka⟩ := collectNew_iso hn k a hnk
      rw [List.mem_map] at hacc
      obtain ⟨s, hs, rfl⟩ := hacc
      rcases roundAcc_view_active params entropy slot e t r f s with ⟨hv, -⟩ | ⟨hact, g, inputs, hg, -, hpsi⟩
      · rw [hv, hke] at hka; cases hka
      · rw [hpsi] at hka
        have hfresh : a.created = slot ∧ a.parent = s := by
          by_cases hsup : Supervises e.accounts s k
          · have hks := Supervises_of_none hke hsup
            subst hks
            unfold psiA at hka
            rw [hke] at hka
            rw [hke] at hka; cases hka
          · rcases psiA_isolation_room params entropy e slot s g inputs
              (RoundRoom.run (.inr hroom) hs hg hpsi) k hsup with h1 | ⟨-, a0, h1, h2, h3⟩
            · rw [hka, hke] at h1; cases h1
            · rw [hka] at h1; cases h1; exact ⟨h2, h3⟩
        refine .inr (.inr (.inr ⟨hke, s, hact, ?_⟩))
        rcases hP with hP | ⟨a1, a', h1, h2, h3⟩
        · exact ⟨a, hP, hfresh⟩
        · cases h1
          exact ⟨a', h2, by rw [h3.created.1, hfresh.1], by rw [h3.created.2, hfresh.2]⟩

/-- **Where an account after a round comes from**: the account $\mathbf{e}$ had at the same id, with
    its creation slot and parent, or a new account created in this slot by a service that acts in
    the round. -/
theorem accPar_origin {params : Params} {entropy : List UInt8} {slot : Nat} {e : PartialState}
    {t : List DeferredTransfer} {r : List WorkReport} {f : Std.ExtTreeMap Nat Nat}
    {st : PartialState} {t' : List DeferredTransfer} {b : List (Nat × List UInt8)}
    {u : List (Nat × Nat)}
    (h : accPar params entropy slot e t r f = .ok (st, t', b, u))
    (hroom : IdRoom e.accounts.size (roundUsed params entropy slot e t r f))
    (k : Nat) (a' : ServiceAccount) (hb : st.accounts.get? k = some a') :
    (∃ a, e.accounts.get? k = some a ∧ a'.created = a.created ∧ a'.parent = a.parent) ∨
      (a'.created = slot ∧ ∃ s, RoundActive params entropy slot e t r f s ∧ a'.parent = s) := by
  obtain ⟨n, hn, hst, -⟩ := accPar_ok h
  have hP := (integrateProvisions_from slot
    (n.foldl (fun mm k a => mm.insert k a) (roundMerged params entropy slot e t r f))
    ((roundServices t r f).foldl
      (fun p s => p.union (roundAcc params entropy slot e t r f s).provisions) ∅)).1 k
  rw [← hst] at hP
  obtain ⟨b0, hb0, hcr, hpa⟩ : ∃ b0, (n.foldl (fun mm k a => mm.insert k a)
      (roundMerged params entropy slot e t r f)).get? k = some b0 ∧
      a'.created = b0.created ∧ a'.parent = b0.parent := by
    rcases hP with hP | ⟨a, a'', h1, h2, h3⟩
    · exact ⟨a', hP ▸ hb, rfl, rfl⟩
    · rw [hb] at h2; cases h2; exact ⟨a, h1, h3.created.1, h3.created.2⟩
  rw [foldl_override_get, roundMerged_get] at hb0
  cases hnk : n.get? k with
  | some a =>
    have hab : a = b0 := by rw [hnk, Option.some_or] at hb0; exact Option.some.inj hb0
    subst hab
    obtain ⟨he, acc, hacc, hka⟩ := collectNew_iso hn k a hnk
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hacc
    rcases roundAcc_view_active params entropy slot e t r f s with
      ⟨hv, -⟩ | ⟨hact, g, inputs, hg, -, hpsi⟩
    · rw [hv] at hka; rw [contains_of_get? hka] at he; cases he
    · rw [hpsi] at hka
      rcases psiA_origin_room params entropy e slot s g inputs (RoundRoom.run (.inr hroom) hs hg hpsi)
        k a hka with ⟨a0, h0, -⟩ | ⟨h1, h2⟩
      · rw [contains_of_get? h0] at he; cases he
      · exact .inr ⟨hcr.trans h1, s, hact, hpa.trans h2⟩
  | none =>
    rw [hnk, Option.none_or] at hb0
    split at hb0
    · rw [roundM_pi] at hb0
      rcases roundAcc_view_active params entropy slot e t r f (roundPi params entropy slot e t r f k) with
        ⟨hv, -⟩ | ⟨hact, g, inputs, hg, -, hpsi⟩
      · rw [hv] at hb0; exact .inl ⟨b0, hb0, hcr, hpa⟩
      · rw [hpsi] at hb0
        rcases psiA_origin_room params entropy e slot _ g inputs
          (RoundRoom.run (.inr hroom) hact.1 hg hpsi) k b0 hb0 with ⟨a0, h0, h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨a0, h0, hcr.trans h1, hpa.trans h2⟩
        · exact .inr ⟨hcr.trans h1, _, hact, hpa.trans h2⟩
    · cases hb0

theorem sum_map_le_sum_map {α : Type} {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x (.head _)
    have := ih fun y hy => h y (.tail _ hy)
    omega

theorem sum_map_div_le {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map fun x => f x / c).sum ≤ (l.map f).sum / c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_trans (Nat.add_le_add_left ih _) Nat.div_add_div_le_add_div

/-- **How many accounts a round adds**: at most one per $\mathsf{M}_N$ of the gas the round used
    (each `new` costs $\mathsf{M}_N$). -/
theorem accPar_size {params : Params} {entropy : List UInt8} {slot : Nat} {e : PartialState}
    {t : List DeferredTransfer} {r : List WorkReport} {f : Std.ExtTreeMap Nat Nat}
    {st : PartialState} {t' : List DeferredTransfer} {b : List (Nat × List UInt8)}
    {u : List (Nat × Nat)}
    (h : accPar params entropy slot e t r f = .ok (st, t', b, u))
    (hroom : IdRoom e.accounts.size (roundUsed params entropy slot e t r f)) :
    st.accounts.size ≤
      e.accounts.size + roundUsed params entropy slot e t r f / Constants.CgasN := by
  have hL : ∀ s, ∃ l : List Nat, s ∈ roundServices t r f →
      (∀ k, (roundAcc params entropy slot e t r f s).state.accounts.contains k = true →
        e.accounts.contains k = false → k ∈ l) ∧
      l.length * Constants.CgasN ≤ (roundAcc params entropy slot e t r f s).gasUsed := by
    intro s
    rcases roundAcc_view_active params entropy slot e t r f s with
      ⟨hv, -⟩ | ⟨hact, g, inputs, hg, -, hpsi⟩
    · exact ⟨[], fun _ => ⟨fun k hk h0 => (by rw [hv] at hk; rw [hk] at h0; cases h0), by simp⟩⟩
    · obtain ⟨l, hl, hlen⟩ := psiA_count_room params entropy e slot s g inputs
        (RoundRoom.run (.inr hroom) hact.1 hg hpsi)
      exact ⟨l, fun _ => ⟨by rw [hpsi]; exact hl, by rw [hpsi]; exact hlen⟩⟩
  let L := fun s => Classical.choose (hL s)
  have hLs : ∀ s ∈ roundServices t r f,
      (∀ k, (roundAcc params entropy slot e t r f s).state.accounts.contains k = true →
        e.accounts.contains k = false → k ∈ L s) ∧
      (L s).length * Constants.CgasN ≤ (roundAcc params entropy slot e t r f s).gasUsed :=
    fun s hs => Classical.choose_spec (hL s) hs
  obtain ⟨n, hn, hst, -⟩ := accPar_ok h
  have hcover : ∀ k, st.accounts.contains k = true → e.accounts.contains k = false →
      k ∈ (roundServices t r f).flatMap L := by
    intro k hk h0
    have hP := (integrateProvisions_from slot
      (n.foldl (fun mm k a => mm.insert k a) (roundMerged params entropy slot e t r f))
      ((roundServices t r f).foldl
        (fun p s => p.union (roundAcc params entropy slot e t r f s).provisions) ∅)).1 k
    rw [← hst] at hP
    have hm : (n.foldl (fun mm k a => mm.insert k a)
        (roundMerged params entropy slot e t r f)).get? k ≠ none := by
      rw [contains_eq] at hk
      rcases hP with hP | ⟨a, a'', h1, -, -⟩
      · rw [← hP]; intro hh; rw [hh] at hk; cases hk
      · rw [h1]; exact Option.some_ne_none _
    rw [foldl_override_get, roundMerged_get, h0] at hm
    cases ha : n.get? k with
    | none => rw [ha] at hm; exact absurd rfl hm
    | some a =>
      obtain ⟨-, acc, hacc, hka⟩ := collectNew_iso hn k a ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hacc
      exact List.mem_flatMap.2 ⟨s, hs, (hLs s hs).1 k (contains_of_get? hka) h0⟩
  have h1 := size_le_cover hcover
  have h2 : ((roundServices t r f).flatMap L).length ≤
      roundUsed params entropy slot e t r f / Constants.CgasN := by
    rw [List.length_flatMap]
    refine Nat.le_trans (sum_map_le_sum_map fun s hs =>
      (Nat.le_div_iff_mul_le (by decide)).2 (hLs s hs).2) ?_
    exact sum_map_div_le _ _ _
  omega

end JAM.Security
