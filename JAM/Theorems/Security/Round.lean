import JAM.Theorems.Security.ZeroGas
import JAM.Accumulation

/-!
# Isolation and accounting for one parallel round $\Delta_*$ (GP v0.8.1 eq. `accpar`)
-/

namespace JAM.Security

open PVM

section
variable (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
  (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat)

/-- $\mathbf{s}$ of eq. `accpar`, as `accPar` orders it. -/
def roundServices : List Nat :=
  ((r.flatMap fun w => w.digests.map (·.service)) ++ f.keys ++ t.map (·.dest)).eraseDups.mergeSort

/-- The services whose $\Delta_1$ outcome `accPar` computes. -/
def roundNeeded : List Nat :=
  let ss := roundServices t r f
  let E := effectiveSupervisor e.accounts
  (ss ++ ss.map E ++ e.accounts.keys.map E ++ [e.manager, e.delegator, e.registrar] ++
    e.assigners).eraseDups

/-- $\Delta_1(s)$ as `accPar` looks it up. -/
def roundOut (s : Nat) : AccOut :=
  (((roundNeeded e t r f).map fun s => (s, accOne params entropy slot e t r f s)).lookup s).getD
    ⟨e, ∅, [], none, 0, ∅⟩

/-- $\text{acc}(s)$ of eq. `accpar`. -/
def roundAcc (s : Nat) : AccOut :=
  discardIfBoth e s (effectiveSupervisor e.accounts s) (roundOut params entropy slot e t r f s)
    (roundOut params entropy slot e t r f (effectiveSupervisor e.accounts s))

/-- $M(s)$ of eq. `accpar`. -/
def roundM (s : Nat) : Option ServiceAccount :=
  if (roundAcc params entropy slot e t r f s).modified.contains s then
    (roundAcc params entropy slot e t r f s).state.accounts.get? s
  else (roundAcc params entropy slot e t r f (effectiveSupervisor e.accounts s)).state.accounts.get? s

/-- $\mathbf{m}$ of eq. `accpar`. -/
def roundMerged : Accounts :=
  e.accounts.keys.foldl (fun mm s => match roundM params entropy slot e t r f s with
    | some a => mm.insert s a
    | none => mm) ∅

end

/-! ## The round's services -/

theorem mem_roundServices {t : List DeferredTransfer} {r : List WorkReport}
    {f : Std.ExtTreeMap Nat Nat} {s : Nat} :
    s ∈ roundServices t r f ↔
      (∃ w ∈ r, ∃ d ∈ w.digests, d.service = s) ∨ s ∈ f ∨ ∃ x ∈ t, x.dest = s := by
  unfold roundServices
  rw [List.mem_mergeSort, List.mem_eraseDups]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, Std.ExtTreeMap.mem_keys]
  constructor
  · rintro ((⟨w, hw, d, hd, hs⟩ | h) | ⟨x, hx, hs⟩)
    · exact .inl ⟨w, hw, d, hd, hs⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨x, hx, hs⟩)
  · rintro (⟨w, hw, d, hd, hs⟩ | h | ⟨x, hx, hs⟩)
    · exact .inl (.inl ⟨w, hw, d, hd, hs⟩)
    · exact .inl (.inr h)
    · exact .inr ⟨x, hx, hs⟩

/-- A service outside $\mathbf{s}$ has no inputs and gas 0 in $\Delta_1$ (eq. `accone`). -/
theorem accOne_not_mem (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) {s : Nat}
    (hs : s ∉ roundServices t r f) :
    accOne params entropy slot e t r f s = psiA params entropy e slot s 0 [] := by
  rw [mem_roundServices] at hs
  simp only [not_or, not_exists, not_and] at hs
  obtain ⟨hr, hf, ht⟩ := hs
  have h1 : t.filter (·.dest == s) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; simpa using ht x hx
  have h2 : ∀ w ∈ r, w.digests.filter (·.service == s) = [] := by
    intro w hw; rw [List.filter_eq_nil_iff]; intro d hd; simpa using hr w hw d hd
  have h3 : f.getD s 0 = 0 := Std.ExtTreeMap.getD_eq_fallback hf
  unfold accOne
  simp only [h1, h3, List.map_nil, List.sum_nil, Nat.add_zero, List.nil_append]
  rw [List.flatMap_eq_nil_iff.2 (fun w hw => by rw [h2 w hw]; rfl)]
  rw [List.flatMap_eq_nil_iff.2 (fun w hw => by rw [h2 w hw]; rfl)]
  rfl

/-- The default outcome is idle. -/
theorem roundOut_cases (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (s : Nat) :
    roundOut params entropy slot e t r f s = accOne params entropy slot e t r f s ∨
      roundOut params entropy slot e t r f s = ⟨e, ∅, [], none, 0, ∅⟩ := by
  unfold roundOut
  generalize roundNeeded e t r f = l
  induction l with
  | nil => exact .inr rfl
  | cons x l ih =>
    simp only [List.map_cons, List.lookup_cons]
    split
    · rename_i h; simp at h; subst h; exact .inl rfl
    · exact ih

/-- $\Delta_1$ of a service outside $\mathbf{s}$ is idle. -/
theorem roundOut_idle (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) {s : Nat}
    (hs : s ∉ roundServices t r f) : Idle e ∅ (roundOut params entropy slot e t r f s) := by
  rcases roundOut_cases params entropy slot e t r f s with h | h <;> rw [h]
  · rw [accOne_not_mem params entropy slot e t r f hs]; exact psiA_zero ..
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Provisions -/

/-- One provision of preimage `i` to account `a` (GP v0.8.1 §12.2, $I$ of eq. `accpar`): the request
    $(\mathcal{H}(i), |i|)$ was `[]`; it becomes `[slot]` and the preimage is added. -/
def provideOne (slot : Nat) (a : ServiceAccount) (i : List UInt8) : ServiceAccount :=
  let h := (Blake2b.hash256 ⟨i.toArray⟩).toList
  { a.requestSet h i.length [slot] with preimages := a.preimages.insert h i }

/-- `a'` is `a` with zero or more preimages provided in slot `slot`, each to a request that was
    `[]` (GP v0.8.1 §12.2, $I$ of eq. `accpar`). -/
inductive Provided (slot : Nat) : ServiceAccount → ServiceAccount → Prop
  | refl (a : ServiceAccount) : Provided slot a a
  | step {a b : ServiceAccount} (i : List UInt8) : Provided slot a b →
      b.requestGet (Blake2b.hash256 ⟨i.toArray⟩).toList i.length = some [] →
      Provided slot a (provideOne slot b i)

theorem Provided.funds {slot : Nat} {a b : ServiceAccount} (h : Provided slot a b) :
    b.funds = a.funds := by
  induction h with
  | refl => rfl
  | step i _ _ ih =>
    rw [← ih]; unfold provideOne ServiceAccount.requestSet; rfl

theorem Provided.created {slot : Nat} {a b : ServiceAccount} (h : Provided slot a b) :
    b.created = a.created ∧ b.parent = a.parent := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | step i _ _ ih =>
    rw [← ih.1, ← ih.2]; unfold provideOne ServiceAccount.requestSet; exact ⟨rfl, rfl⟩

theorem totalBalance_insert_funds {d : Accounts} {k : Nat} {a a' : ServiceAccount}
    (ha : d.get? k = some a) (hf : a'.funds = a.funds) :
    totalBalance (d.insert k a') = totalBalance d := by
  have := totalBalance_insert d k a'
  rw [fundsAt_some ha] at this
  omega

/-- How `d` relates to `d0` after integrating provisions: each account is as in `d0`, or `d0`'s with
    preimages provided. -/
def ProvidedFrom (slot : Nat) (d0 d : Accounts) : Prop :=
  ∀ k, d.get? k = d0.get? k ∨
    ∃ a a', d0.get? k = some a ∧ d.get? k = some a' ∧ Provided slot a a'

theorem integrateProvisions_from (slot : Nat) (d : Accounts) (p : Provisions) :
    ProvidedFrom slot d (integrateProvisions slot d p) ∧
      totalBalance (integrateProvisions slot d p) = totalBalance d := by
  unfold integrateProvisions
  rw [Std.ExtTreeSet.foldl_eq_foldl_toList]
  generalize p.toList = l
  suffices h : ∀ d', ProvidedFrom slot d d' → totalBalance d' = totalBalance d →
      ProvidedFrom slot d (l.foldl (fun d (s, i) =>
        let h := (Blake2b.hash256 ⟨i.toArray⟩).toList
        match d.get? s with
        | some a =>
          if a.requestGet h i.length == some [] then
            d.insert s { a.requestSet h i.length [slot] with preimages := a.preimages.insert h i }
          else d
        | none => d) d') ∧
      totalBalance (l.foldl (fun d (s, i) =>
        let h := (Blake2b.hash256 ⟨i.toArray⟩).toList
        match d.get? s with
        | some a =>
          if a.requestGet h i.length == some [] then
            d.insert s { a.requestSet h i.length [slot] with preimages := a.preimages.insert h i }
          else d
        | none => d) d') = totalBalance d from
    h d (fun k => .inl rfl) rfl
  induction l with
  | nil => intro d' h1 h2; exact ⟨h1, h2⟩
  | cons x l ih =>
    intro d' h1 h2
    obtain ⟨s, i⟩ := x
    simp only [List.foldl_cons]
    apply ih
    · split
      · rename_i a ha
        split
        · rename_i hreq
          intro k
          by_cases hks : k = s
          · subst hks
            rw [get?_insert_same]
            right
            rcases h1 k with h | ⟨a0, a1, h0, h1', hp⟩
            · rw [ha] at h
              exact ⟨a, _, h.symm, rfl, .step i (.refl a) (by simpa using hreq)⟩
            · rw [ha] at h1'; cases h1'
              exact ⟨a0, _, h0, rfl, .step i hp (by simpa using hreq)⟩
          · rw [get?_insert_ne _ _ hks]; exact h1 k
        · exact h1
      · exact h1
    · split
      · rename_i a ha
        split
        · rw [totalBalance_insert_funds ha (by unfold ServiceAccount.requestSet; rfl)]; exact h2
        · exact h2
      · exact h2

/-! ## Folds that build maps -/

theorem foldl_insertM_get (M : Nat → Option ServiceAccount) (l : List Nat) (acc : Accounts) (k : Nat) :
    (l.foldl (fun mm s => match M s with
      | some a => mm.insert s a
      | none => mm) acc).get? k = if k ∈ l then (M k).or (acc.get? k) else acc.get? k := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hx : x = k
    · subst hx
      have hgi : ∀ a : ServiceAccount, (acc.insert x a).get? x = some a := fun a => get?_insert_same _ _ _
      cases hM : M x with
      | none => by_cases hl : x ∈ l <;> simp only [hM, hl, true_or, ↓reduceIte, Option.none_or]
      | some a =>
        by_cases hl : x ∈ l <;> simp only [hM, hl, hgi, true_or, ↓reduceIte, Option.some_or]
    · have hx' : k ≠ x := fun h => hx h.symm
      have hgi : ∀ a : ServiceAccount, (acc.insert x a).get? k = acc.get? k :=
        fun a => get?_insert_ne _ _ hx'
      cases hM : M x with
      | none => by_cases hl : k ∈ l <;> simp only [hM, hl, hx, hx', false_or, or_false, or_true, ↓reduceIte]
      | some a => by_cases hl : k ∈ l <;> simp only [hM, hl, hx, hx', hgi, false_or, or_false, or_true, ↓reduceIte]

theorem foldl_insert_get (L : List (Nat × ServiceAccount))
    (hL : L.Pairwise (fun a b => a.1 ≠ b.1)) (m : Accounts) (k : Nat) :
    (∀ a, (k, a) ∈ L → (L.foldl (fun a b => a.insert b.1 b.2) m).get? k = some a) ∧
    ((∀ a, (k, a) ∉ L) → (L.foldl (fun a b => a.insert b.1 b.2) m).get? k = m.get? k) := by
  induction L generalizing m with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hx, hL⟩ := List.pairwise_cons.1 hL
    simp only [List.foldl_cons, List.mem_cons]
    by_cases hk : x.1 = k
    · have hn : ∀ a, (k, a) ∉ L := fun a ha => hx _ ha (by rw [hk])
      refine ⟨fun a ha => ?_, fun h => absurd (.inl (by rw [← hk])) (h x.2)⟩
      rcases ha with ha | ha
      · rw [(ih hL _).2 hn, ← ha]; exact get?_insert_same _ _ _
      · exact absurd ha (hn a)
    · have hk' : k ≠ x.1 := fun h => hk h.symm
      refine ⟨fun a ha => ?_, fun h => ?_⟩
      · rcases ha with ha | ha
        · rw [← ha] at hk'; exact absurd rfl hk'
        · exact (ih hL _).1 a ha
      · rw [(ih hL _).2 (fun a ha => h a (.inr ha)), get?_insert_ne _ _ hk']

theorem toList_pairwise_ne (d : Accounts) : d.toList.Pairwise (fun a b => a.1 ≠ b.1) :=
  (Std.ExtTreeMap.distinct_keys_toList (t := d)).imp fun hab heq => hab (by rw [heq]; exact Std.ReflCmp.compare_self)

/-- `n` overriding `m`. -/
theorem foldl_override_get (n m : Accounts) (k : Nat) :
    (n.foldl (fun mm k a => mm.insert k a) m).get? k = (n.get? k).or (m.get? k) := by
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  have h := foldl_insert_get n.toList (toList_pairwise_ne n) m k
  cases hn : n.get? k with
  | some a => rw [h.1 a (mem_toList.2 hn)]; rfl
  | none =>
    rw [h.2 (fun a ha => by rw [mem_toList, hn] at ha; cases ha)]; rfl

theorem roundMerged_get (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (k : Nat) :
    (roundMerged params entropy slot e t r f).get? k =
      if e.accounts.contains k then roundM params entropy slot e t r f k else none := by
  unfold roundMerged
  rw [foldl_insertM_get]
  have : (k ∈ e.accounts.keys) = (e.accounts.contains k = true) := by
    rw [Std.ExtTreeMap.mem_keys]; exact propext Std.ExtTreeMap.mem_iff_contains
  simp only [this]
  split
  · cases roundM params entropy slot e t r f k <;> rfl
  · rfl

theorem accPar_ok {params : Params} {entropy : List UInt8} {slot : Nat} {e : PartialState}
    {t : List DeferredTransfer} {r : List WorkReport} {f : Std.ExtTreeMap Nat Nat}
    {st : PartialState} {t' : List DeferredTransfer} {b : List (Nat × List UInt8)}
    {u : List (Nat × Nat)}
    (h : accPar params entropy slot e t r f = .ok (st, t', b, u)) :
    ∃ n, collectNew e.accounts ((roundServices t r f).map fun s =>
          (roundAcc params entropy slot e t r f s).state.accounts) = .ok n ∧
      st.accounts = integrateProvisions slot
        (n.foldl (fun mm k a => mm.insert k a) (roundMerged params entropy slot e t r f))
        ((roundServices t r f).foldl
          (fun p s => p.union (roundAcc params entropy slot e t r f s).provisions) ∅) ∧
      t' = (roundServices t r f).flatMap fun s => (roundAcc params entropy slot e t r f s).xfers := by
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
    exact ⟨n, rfl, rfl, rfl⟩

end JAM.Security
