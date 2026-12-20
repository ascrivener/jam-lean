import JAM.Theorems.Security.ZeroGas
import JAM.Accumulation

/-!
# Isolation for one parallel round $\Delta_*$ (GP v0.8.1 eq. `accpar`)

The structure of `accPar` (the round's services $\mathbf{s}$, each service's outcome, $M$,
$\mathbf{n}$ and $I$) and `accPar_isolation`: an account changes in a round only if a service of
the round is it or its effective supervisor, by provided preimages, or as a new account created
by a service of the round. Conservation is in `RoundFunds.lean`.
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

/-! ## New accounts -/

theorem collectInner_iso (d n0 : Accounts) (L : List (Nat × ServiceAccount)) (n' n1 : Accounts)
    (h : L.foldlM (fun (a : Accounts) (b : Nat × ServiceAccount) =>
      (if d.contains b.1 then .ok a
       else if n0.contains b.1 then .error (AccumulationError.newServiceConflict b.1)
       else .ok (a.insert b.1 b.2) : Except AccumulationError Accounts)) n' = .ok n1) :
    ∀ k a, n1.get? k = some a → n'.get? k = some a ∨ ((k, a) ∈ L ∧ d.contains k = false) := by
  induction L generalizing n' with
  | nil => intro k a hk; cases h; exact .inl hk
  | cons x L ih =>
    intro k a hk
    simp only [List.foldlM_cons] at h
    by_cases hd : d.contains x.1 = true
    · simp only [hd, ↓reduceIte] at h
      rcases ih n' h k a hk with h' | ⟨h1, h2⟩
      · exact .inl h'
      · exact .inr ⟨.tail _ h1, h2⟩
    · by_cases hn : n0.contains x.1 = true
      · simp only [hd, hn, ↓reduceIte] at h; cases h
      · simp only [hd, hn, Bool.false_eq_true, ↓reduceIte] at h
        rcases ih _ h k a hk with h' | ⟨h1, h2⟩
        · by_cases hkx : k = x.1
          · subst hkx
            rw [get?_insert_same] at h'; cases h'
            exact .inr ⟨.head _, Bool.eq_false_iff.2 hd⟩
          · rw [get?_insert_ne _ _ hkx] at h'; exact .inl h'
        · exact .inr ⟨.tail _ h1, h2⟩

/-- One step of `collectNew`. -/
def collectStep (d n0 n' : Accounts) (k : Nat) (a : ServiceAccount) : Except AccumulationError Accounts :=
  if d.contains k then .ok n' else if n0.contains k then .error (.newServiceConflict k)
  else .ok (n'.insert k a)

/-- Every new account of $\mathbf{n}$ (`collectNew`) is outside $\mathbf{d}$ and is in one of the
    services' post-state accounts. -/
theorem collectNew_iso {d : Accounts} {outs : List Accounts} {n : Accounts}
    (h : collectNew d outs = .ok n) (k : Nat) (a : ServiceAccount) (hk : n.get? k = some a) :
    d.contains k = false ∧ ∃ acc ∈ outs, acc.get? k = some a := by
  unfold collectNew at h
  suffices H : ∀ (n0 : Accounts), (∀ k a, n0.get? k = some a →
      d.contains k = false ∧ ∃ acc ∈ outs, acc.get? k = some a) →
      ∀ (os : List Accounts), (∀ acc ∈ os, acc ∈ outs) →
      ∀ n1, os.foldlM (fun (n : Accounts) (acc : Accounts) => acc.foldlM (collectStep d n) n) n0 =
        Except.ok n1 →
      ∀ k a, n1.get? k = some a → d.contains k = false ∧ ∃ acc ∈ outs, acc.get? k = some a from
    H ∅ (fun k a h => by simp at h) outs (fun _ h => h) n h k a hk
  intro n0 h0 os
  induction os generalizing n0 with
  | nil => intro _ n1 h k a hk; cases h; exact h0 k a hk
  | cons acc os ih =>
    intro hos n1 h
    simp only [List.foldlM_cons] at h
    cases hi : acc.foldlM (collectStep d n0) n0 with
    | error err => rw [hi] at h; cases h
    | ok n2 =>
      rw [hi] at h
      apply ih n2 _ (fun a ha => hos a (.tail _ ha)) n1 h
      intro k a hk
      rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList] at hi
      rcases collectInner_iso d n0 acc.toList n0 n2 (by simpa [collectStep] using hi) k a hk with h' | ⟨h1, h2⟩
      · exact h0 k a h'
      · exact ⟨h2, acc, hos acc (.head _), mem_toList.1 h1⟩

/-! ## The round's gas -/

/-- The round's gas: the free gas $\mathbf{f}$, the transfers' gas and the work digests' gas limits.
    It bounds the gas $g$ of every service's $\Delta_1$ (eq. `accone`). -/
def roundGas (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) : Nat :=
  (f.toList.map (·.2)).sum + (t.map (·.gas)).sum + (r.flatMap fun w => w.digests.map (·.gasLimit)).sum

theorem sum_map_filter_le {α : Type} (l : List α) (p : α → Bool) (g : α → Nat) :
    ((l.filter p).map g).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih => by_cases hp : p x <;> simp [List.filter_cons, hp] <;> omega

theorem le_sum_of_mem' {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rcases List.mem_cons.1 h with h | h
    · subst h; simp
    · have := ih h; simp; omega

theorem accOne_gas_le (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat)
    (s : Nat) :
    f.getD s 0 + ((t.filter (·.dest == s)).map (·.gas)).sum +
      (r.flatMap fun w => (w.digests.filter (·.service == s)).map (·.gasLimit)).sum ≤ roundGas t r f := by
  unfold roundGas
  have h1 : f.getD s 0 ≤ (f.toList.map (·.2)).sum := by
    by_cases hs : s ∈ f
    · apply le_sum_of_mem'
      rw [List.mem_map]
      refine ⟨(s, f.getD s 0), ?_, rfl⟩
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
      exact Std.ExtTreeMap.getElem?_eq_some_getD hs
    · rw [Std.ExtTreeMap.getD_eq_fallback hs]; exact Nat.zero_le _
  have h2 := sum_map_filter_le t (·.dest == s) (·.gas)
  have h3 : (r.flatMap fun w => (w.digests.filter (·.service == s)).map (·.gasLimit)).sum ≤
      (r.flatMap fun w => w.digests.map (·.gasLimit)).sum := by
    induction r with
    | nil => exact Nat.le_refl _
    | cons w r ih =>
      simp only [List.flatMap_cons, List.sum_append]
      have := sum_map_filter_le w.digests (·.service == s) (·.gasLimit)
      omega
  omega

theorem IdRoom.mono {n g g' : Nat} (h : IdRoom n g) (hg : g' ≤ g) : IdRoom n g' := by
  unfold IdRoom at *
  have := Nat.div_le_div_right (c := Constants.CgasN) hg
  omega

theorem inSum_cons_operand (o : OperandTuple) (l : List AccumulateInput) :
    inSum (.operand o :: l) = inSum l := rfl

theorem inSum_cons_transfer (x : DeferredTransfer) (l : List AccumulateInput) :
    inSum (.transfer x :: l) = x.amount + inSum l := rfl

theorem inSum_append (a b : List AccumulateInput) : inSum (a ++ b) = inSum a + inSum b := by
  induction a with
  | nil => simp [inSum, xferSum]
  | cons x a ih =>
    cases x with
    | operand o => rw [List.cons_append, inSum_cons_operand, inSum_cons_operand, ih]
    | transfer x => rw [List.cons_append, inSum_cons_transfer, inSum_cons_transfer, ih]; omega

theorem inSum_map_transfer (l : List DeferredTransfer) :
    inSum (l.map AccumulateInput.transfer) = xferSum l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, inSum_cons_transfer, ih]; rfl

theorem inSum_flatMap_operand {X Y : Type} (l : List X) (L : X → List Y) (G : X → Y → OperandTuple) :
    inSum (l.flatMap fun w => (L w).map fun d => AccumulateInput.operand (G w d)) = 0 := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [List.flatMap_cons, inSum_append, ih, Nat.add_zero]
    induction L w with
    | nil => rfl
    | cons d ds ih' => rw [List.map_cons, inSum_cons_operand, ih']

/-- $\Delta_1$ of $s$ is $\Psi_A$ with some gas within the round's gas. -/
theorem accOne_eq (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (s : Nat) :
    ∃ g inputs, g ≤ roundGas t r f ∧
      inSum inputs = xferSum (t.filter (·.dest == s)) ∧
      accOne params entropy slot e t r f s = psiA params entropy e slot s g inputs := by
  refine ⟨_, _, accOne_gas_le t r f s, ?_, rfl⟩
  rw [inSum_append, inSum_flatMap_operand, inSum_map_transfer, Nat.add_zero]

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

/-! ## Each service's outcome in the round -/

theorem roundAcc_cases (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (s : Nat) :
    roundAcc params entropy slot e t r f s = roundOut params entropy slot e t r f s ∨
      ((roundAcc params entropy slot e t r f s).state = e ∧
        (roundAcc params entropy slot e t r f s).modified = ∅ ∧
        (roundAcc params entropy slot e t r f s).xfers = []) := by
  unfold roundAcc discardIfBoth
  split
  · exact .inr ⟨rfl, rfl, rfl⟩
  · exact .inl rfl

/-- The outcome `acc(s)` of a service in the round: it leaves the accounts as they were with nothing
    modified, or $s \in \mathbf{s}$ and it is $\Psi_A$ for $s$ within the round's gas. -/
theorem roundAcc_view (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (s : Nat) :
    ((roundAcc params entropy slot e t r f s).state.accounts = e.accounts ∧
      (roundAcc params entropy slot e t r f s).modified = ∅) ∨
    (s ∈ roundServices t r f ∧ ∃ g inputs, g ≤ roundGas t r f ∧
      inSum inputs = xferSum (t.filter (·.dest == s)) ∧
      roundAcc params entropy slot e t r f s = psiA params entropy e slot s g inputs) := by
  rcases roundAcc_cases params entropy slot e t r f s with h | ⟨h1, h2, -⟩
  · rw [h]
    rcases roundOut_cases params entropy slot e t r f s with h' | h'
    · by_cases hs : s ∈ roundServices t r f
      · rw [h']; exact .inr ⟨hs, accOne_eq params entropy slot e t r f s⟩
      · have := roundOut_idle params entropy slot e t r f hs
        exact .inl ⟨by rw [this.1], this.2.1⟩
    · rw [h']; exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨by rw [h1], h2⟩

/-- Room in the public id range for a round: `IdRoom` for the round's gas, or for the gas its
    services used. -/
def RoundRoom (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) : Prop :=
  IdRoom e.accounts.size (roundGas t r f) ∨
    IdRoom e.accounts.size (((roundServices t r f).map fun s =>
      (roundAcc params entropy slot e t r f s).gasUsed).sum)

theorem RoundRoom.run {params : Params} {entropy : List UInt8} {slot : Nat} {e : PartialState}
    {t : List DeferredTransfer} {r : List WorkReport} {f : Std.ExtTreeMap Nat Nat}
    (h : RoundRoom params entropy slot e t r f) {s : Nat} (hs : s ∈ roundServices t r f)
    {g : Nat} {inputs : List AccumulateInput} (hg : g ≤ roundGas t r f)
    (hpsi : roundAcc params entropy slot e t r f s = psiA params entropy e slot s g inputs) :
    RunRoom e.accounts.size g (psiA params entropy e slot s g inputs).gasUsed := by
  rcases h with h | h
  · exact .inl (h.mono (Nat.le_trans (Nat.min_le_left _ _) hg))
  · refine .inr (h.mono ?_)
    rw [← hpsi]
    exact le_sum_of_mem' (List.mem_map.2 ⟨s, hs, rfl⟩)

theorem Supervises_of_none {d : Accounts} {s k : Nat} (hk : d.get? k = none)
    (h : Supervises d s k) : k = s := by
  rcases h with h | h
  · exact h
  · unfold effectiveSupervisor at h; rw [hk] at h; exact h

/-- `accPar_isolation` with room for the round's gas or for the gas it used (`RoundRoom`). -/
theorem accPar_isolation_room {params : Params} {entropy : List UInt8} {slot : Nat}
    {e : PartialState} {t : List DeferredTransfer} {r : List WorkReport} {f : Std.ExtTreeMap Nat Nat}
    {st : PartialState} {t' : List DeferredTransfer} {b : List (Nat × List UInt8)}
    {u : List (Nat × Nat)}
    (h : accPar params entropy slot e t r f = .ok (st, t', b, u))
    (hroom : RoundRoom params entropy slot e t r f) (k : Nat) :
    st.accounts.get? k = e.accounts.get? k ∨
    (∃ s ∈ roundServices t r f, Supervises e.accounts s k) ∨
    (∃ a a', e.accounts.get? k = some a ∧ st.accounts.get? k = some a' ∧ Provided slot a a') ∨
    (e.accounts.get? k = none ∧ ∃ s ∈ roundServices t r f, ∃ a,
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
        (∃ s ∈ roundServices t r f, Supervises e.accounts s k) ∨
        (∃ a a', e.accounts.get? k = some a ∧ st.accounts.get? k = some a' ∧ Provided slot a a') := by
      intro π hπ hM
      rcases roundAcc_view params entropy slot e t r f π with ⟨hv, -⟩ | ⟨hπs, -⟩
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
      rcases roundAcc_view params entropy slot e t r f s with ⟨hv, -⟩ | ⟨-, g, inputs, hg, -, hpsi⟩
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
              (hroom.run hs hg hpsi) k hsup with h1 | ⟨-, a0, h1, h2, h3⟩
            · rw [hka, hke] at h1; cases h1
            · rw [hka] at h1; cases h1; exact ⟨h2, h3⟩
        refine .inr (.inr (.inr ⟨hke, s, hs, ?_⟩))
        rcases hP with hP | ⟨a1, a', h1, h2, h3⟩
        · exact ⟨a, hP, hfresh⟩
        · cases h1
          exact ⟨a', h2, by rw [h3.created.1, hfresh.1], by rw [h3.created.2, hfresh.2]⟩

/-- **Isolation of a parallel round** (GP v0.8.1 eq. `accpar`). After one round $\Delta_*$ that
    succeeds, an account $k$ is unchanged, or some service $s$ of the round ($\mathbf{s}$) is $k$ or
    its effective supervisor, or the only change is preimages provided to $k$'s requests (§12.2,
    $I$), or $k$ is new: an account created in this slot by a service of the round (possibly with
    preimages provided since).

    Hypothesis: `IdRoom` for the round's gas (excludes GP gap v0.8.1-A77). -/
theorem accPar_isolation {params : Params} {entropy : List UInt8} {slot : Nat} {e : PartialState}
    {t : List DeferredTransfer} {r : List WorkReport} {f : Std.ExtTreeMap Nat Nat}
    {st : PartialState} {t' : List DeferredTransfer} {b : List (Nat × List UInt8)}
    {u : List (Nat × Nat)}
    (h : accPar params entropy slot e t r f = .ok (st, t', b, u))
    (hroom : IdRoom e.accounts.size (roundGas t r f)) (k : Nat) :
    st.accounts.get? k = e.accounts.get? k ∨
    (∃ s ∈ roundServices t r f, Supervises e.accounts s k) ∨
    (∃ a a', e.accounts.get? k = some a ∧ st.accounts.get? k = some a' ∧ Provided slot a a') ∨
    (e.accounts.get? k = none ∧ ∃ s ∈ roundServices t r f, ∃ a,
      st.accounts.get? k = some a ∧ a.created = slot ∧ a.parent = s) :=
  accPar_isolation_room h (.inl hroom) k

end JAM.Security
