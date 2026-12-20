import JAM.Theorems.Security.Round
import JAM.Theorems.Security.Accounting

/-!
# Conservation for one parallel round $\Delta_*$ (GP v0.8.1 eq. `accpar`)

`accPar_conserves`: in a round that succeeds, total funds plus the round's outgoing transfers equal
total funds before plus the incoming transfers to accounts. The proof sums each service's
`psiA_conserves` and shows the merge $M$ loses nothing: for each account, every run other than the
one $M$ takes it from left it unchanged (`roundAcc_other`); new accounts are summed by
`collectNew_total`.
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

/-! ## Each service's run in the round -/

theorem roundServices_needed {e : PartialState} {t : List DeferredTransfer} {r : List WorkReport}
    {f : Std.ExtTreeMap Nat Nat} {s : Nat} (hs : s ∈ roundServices t r f) :
    s ∈ roundNeeded e t r f := by
  unfold roundNeeded
  rw [List.mem_eraseDups]
  simp only [List.mem_append]
  exact .inl (.inl (.inl (.inl hs)))

theorem roundOut_mem (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) {s : Nat}
    (hs : s ∈ roundNeeded e t r f) :
    roundOut params entropy slot e t r f s = accOne params entropy slot e t r f s := by
  unfold roundOut
  generalize roundNeeded e t r f = l at hs
  induction l with
  | nil => cases hs
  | cons x l ih =>
    simp only [List.map_cons, List.lookup_cons]
    split
    · rename_i h; simp at h; subst h; rfl
    · rename_i h
      exact ih ((List.mem_cons.1 hs).resolve_left (fun h' => by subst h'; simp at h))

/-- A service of the round: discarded (as $\mathbf{e}$, nothing modified, no transfers), or its
    outcome is its own $\Psi_A$ within the round's gas. -/
theorem roundAcc_view' (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) {s : Nat}
    (hs : s ∈ roundServices t r f) :
    ((roundAcc params entropy slot e t r f s).state = e ∧
      (roundAcc params entropy slot e t r f s).modified = ∅ ∧
      (roundAcc params entropy slot e t r f s).xfers = [] ∧
      s ∈ (roundOut params entropy slot e t r f s).modified ∧
      effectiveSupervisor e.accounts s ≠ s ∧
      s ∈ (roundOut params entropy slot e t r f (effectiveSupervisor e.accounts s)).modified) ∨
    (roundAcc params entropy slot e t r f s = roundOut params entropy slot e t r f s ∧
      ∃ g inputs, g ≤ roundGas t r f ∧ inSum inputs = xferSum (t.filter (·.dest == s)) ∧
        roundOut params entropy slot e t r f s = psiA params entropy e slot s g inputs) := by
  have ho : roundOut params entropy slot e t r f s = accOne params entropy slot e t r f s :=
    roundOut_mem params entropy slot e t r f (roundServices_needed hs)
  unfold roundAcc discardIfBoth
  split
  · rename_i hc
    exact .inl ⟨rfl, rfl, rfl, by simpa using hc.1, hc.2.1, by simpa using hc.2.2⟩
  · exact .inr ⟨rfl, by rw [ho]; exact accOne_eq params entropy slot e t r f s⟩

/-- $\pi(k)$: the service whose outcome $M$ takes $k$'s account from. -/
def roundPi (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (k : Nat) : Nat :=
  if (roundAcc params entropy slot e t r f k).modified.contains k then k
  else effectiveSupervisor e.accounts k

theorem roundM_pi (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (k : Nat) :
    roundM params entropy slot e t r f k =
      (roundAcc params entropy slot e t r f (roundPi params entropy slot e t r f k)).state.accounts.get? k := by
  unfold roundM roundPi; split <;> rfl

/-- Only the run $M$ takes $k$'s account from changes it: every other service of the round leaves
    $k$ (an account of $\mathbf{e}$) as it was. -/
theorem roundAcc_other {params : Params} {entropy : List UInt8} {slot : Nat} {e : PartialState}
    {t : List DeferredTransfer} {r : List WorkReport} {f : Std.ExtTreeMap Nat Nat}
    (hroom : RoundRoom params entropy slot e t r f) {k : Nat} (hk : e.accounts.contains k = true)
    {s : Nat} (hs : s ∈ roundServices t r f) (hπ : s ≠ roundPi params entropy slot e t r f k) :
    (roundAcc params entropy slot e t r f s).state.accounts.get? k = e.accounts.get? k := by
  rcases roundAcc_view' params entropy slot e t r f hs with ⟨h1, -⟩ | ⟨hacc, g, inputs, hg, -, hpsi⟩
  · rw [h1]
  · have hroom' := hroom.run hs hg (hacc.trans hpsi)
    have hsound := psiA_modified_sound_room params entropy e slot s g inputs hroom' k hk
    rw [hacc, hpsi]
    by_cases hsup : Supervises e.accounts s k
    · rcases hsup with hks | hes
      · subst hks
        apply hsound
        have : ¬ (roundAcc params entropy slot e t r f k).modified.contains k = true := by
          intro h; apply hπ; unfold roundPi; simp [h]
        rw [hacc, hpsi] at this
        exact Bool.eq_false_iff.2 this
      · -- k ≠ s, and M takes k from k's own run
        have hks : k ≠ s := fun h => by
          apply hπ; unfold roundPi; split
          · exact h.symm
          · exact hes.symm
        have hmk : (roundAcc params entropy slot e t r f k).modified.contains k = true := by
          cases hc : (roundAcc params entropy slot e t r f k).modified.contains k
          · exfalso; apply hπ; unfold roundPi; rw [hc]; exact hes.symm
          · rfl
        apply hsound
        have hmk' := hmk
        unfold roundAcc discardIfBoth at hmk'
        split at hmk'
        · simp at hmk'
        · rename_i hc
          rw [← hpsi, ← hes]
          cases h' : (roundOut params entropy slot e t r f (effectiveSupervisor e.accounts k)).modified.contains k
          · rfl
          · exact absurd ⟨hmk', (by rw [hes]; exact Ne.symm hks), h'⟩ hc
    · rcases psiA_isolation_room params entropy e slot s g inputs hroom' k hsup with h1 | ⟨h0, -⟩
      · exact h1
      · rw [contains_eq, h0] at hk; cases hk

/-! ## List sums -/

theorem sum_map_add' {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mul_left' {α : Type} (l : List α) (a : Nat) (f : α → Nat) :
    (l.map fun x => a * f x).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_map_const' {α : Type} (l : List α) (c : Nat) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem sum_map_congr {α : Type} {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by rw [List.map_congr_left h]

theorem sum_swap {α β : Type} (S : List α) (K : List β) (F : α → β → Nat) :
    (S.map fun s => (K.map (F s)).sum).sum = (K.map fun k => (S.map fun s => F s k).sum).sum := by
  induction S with
  | nil => simp [sum_map_const']
  | cons s S ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_map_add']

theorem xferSum_flatMap {α : Type} (S : List α) (X : α → List DeferredTransfer) :
    xferSum (S.flatMap X) = (S.map fun s => xferSum (X s)).sum := by
  induction S with
  | nil => rfl
  | cons s S ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    unfold xferSum; simp

/-- In a list without duplicates, everything but `p` contributes `c`. -/
theorem sum_pick {S : List Nat} (hS : S.Nodup) {p : Nat} {F : Nat → Nat} {c : Nat}
    (h : ∀ s ∈ S, s ≠ p → F s = c) :
    (S.map F).sum + (if p ∈ S then c else 0) = (if p ∈ S then F p else 0) + S.length * c := by
  induction S with
  | nil => simp
  | cons x S ih =>
    obtain ⟨hx, hS⟩ := List.nodup_cons.1 hS
    have ih' := ih hS (fun s hs hsp => h s (.tail _ hs) hsp)
    simp only [List.map_cons, List.sum_cons, List.mem_cons, List.length_cons, Nat.succ_mul]
    by_cases hxp : x = p
    · subst hxp
      have : x ∉ S := hx
      simp only [this, ↓reduceIte, true_or] at ih' ⊢
      omega
    · rw [h x (.head _) hxp]
      have : ¬ p = x := fun h' => hxp h'.symm
      by_cases hp : p ∈ S
      · simp only [hp, this, false_or, or_true, ↓reduceIte] at ih' ⊢; omega
      · simp only [hp, this, false_or, or_false, ↓reduceIte] at ih' ⊢; omega

/-- Sum over a list without duplicates of a function that is `a` at `d` and 0 elsewhere. -/
theorem sum_single {S : List Nat} (hS : S.Nodup) {d : Nat} (hd : d ∈ S) (a : Nat) :
    (S.map fun s => if d = s then a else 0).sum = a := by
  induction S with
  | nil => cases hd
  | cons x S ih =>
    obtain ⟨hx, hS⟩ := List.nodup_cons.1 hS
    simp only [List.map_cons, List.sum_cons]
    by_cases hdx : d = x
    · subst hdx
      rw [sum_map_congr (g := fun _ => 0) (fun s hs => by
        have : d ≠ s := fun h => hx (h ▸ hs)
        simp [this])]
      simp [sum_map_const']
    · simp only [hdx, ↓reduceIte, Nat.zero_add]
      exact ih hS ((List.mem_cons.1 hd).resolve_left hdx)

/-- Transfers summed per destination: each transfer to an account of $\mathbf{d}$ is counted once. -/
theorem sum_xfers_by_dest (d : Accounts) (S : List Nat) (hS : S.Nodup) (t : List DeferredTransfer)
    (ht : ∀ x ∈ t, x.dest ∈ S) :
    (S.map fun s => if d.contains s = true then xferSum (t.filter (·.dest == s)) else 0).sum =
      xferSum (t.filter (d.contains ·.dest)) := by
  induction t with
  | nil => simp [xferSum, sum_map_const']
  | cons x t ih =>
    have ih' := ih (fun y hy => ht y (.tail _ hy))
    have hsplit : ∀ s, (if d.contains s = true then xferSum ((x :: t).filter (·.dest == s)) else 0) =
        (if x.dest = s then (if d.contains x.dest = true then x.amount else 0) else 0) +
        (if d.contains s = true then xferSum (t.filter (·.dest == s)) else 0) := by
      intro s
      by_cases hxs : x.dest = s
      · subst hxs
        by_cases hc : d.contains x.dest = true <;> simp [hc, List.filter_cons, xferSum]
      · by_cases hc : d.contains s = true <;> simp [hc, hxs, List.filter_cons]
    rw [sum_map_congr (fun s _ => hsplit s), sum_map_add', ih',
      sum_single hS (ht x (.head _))]
    by_cases hc : d.contains x.dest = true <;> simp [hc, List.filter_cons, xferSum]

/-! ## Conservation -/

/-- One service's outcome in the round conserves funds, crediting its incoming transfers when it
    has an account. A discarded outcome has no incoming transfers, by `hpart`. -/
theorem roundAcc_conserves {params : Params} {entropy : List UInt8} {slot : Nat} {e : PartialState}
    {t : List DeferredTransfer} {r : List WorkReport} {f : Std.ExtTreeMap Nat Nat}
    (hroom : RoundRoom params entropy slot e t r f)
    (hpart : ∀ x ∈ t, effectiveSupervisor e.accounts x.dest = x.dest ∨
      effectiveSupervisor e.accounts x.dest ∉ roundServices t r f)
    {s : Nat} (hs : s ∈ roundServices t r f) :
    totalBalance (roundAcc params entropy slot e t r f s).state.accounts +
        xferSum (roundAcc params entropy slot e t r f s).xfers =
      totalBalance e.accounts +
        (if e.accounts.contains s = true then xferSum (t.filter (·.dest == s)) else 0) := by
  rcases roundAcc_view' params entropy slot e t r f hs with
    ⟨h1, -, h3, -, hes, hmod⟩ | ⟨hacc, g, inputs, hg, hin, hpsi⟩
  · rw [h1, h3]
    have : t.filter (·.dest == s) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx hxs
      simp only [beq_iff_eq] at hxs
      subst hxs
      rcases hpart x hx with h | h
      · exact hes h
      · have := (roundOut_idle params entropy slot e t r f h).2.1
        rw [this] at hmod
        simp at hmod
    rw [this]
    simp [xferSum]
  · rw [hacc, hpsi]
    have := psiA_conserves_room params entropy e slot s g inputs (hroom.run hs hg (hacc.trans hpsi))
    simp only at this
    rw [this, hin]

theorem roundServices_nodup (t : List DeferredTransfer) (r : List WorkReport)
    (f : Std.ExtTreeMap Nat Nat) : (roundServices t r f).Nodup := by
  unfold roundServices
  exact (nodup_eraseDups _).perm (List.mergeSort_perm _ _).symm

/-- `accPar_conserves` with room for the round's gas or for the gas it used (`RoundRoom`). -/
theorem accPar_conserves_room {params : Params} {entropy : List UInt8} {slot : Nat}
    {e : PartialState} {t : List DeferredTransfer} {r : List WorkReport} {f : Std.ExtTreeMap Nat Nat}
    {st : PartialState} {t' : List DeferredTransfer} {b : List (Nat × List UInt8)}
    {u : List (Nat × Nat)}
    (h : accPar params entropy slot e t r f = .ok (st, t', b, u))
    (hroom : RoundRoom params entropy slot e t r f)
    (hpart : ∀ x ∈ t, effectiveSupervisor e.accounts x.dest = x.dest ∨
      effectiveSupervisor e.accounts x.dest ∉ roundServices t r f) :
    totalBalance st.accounts + xferSum t' =
      totalBalance e.accounts + xferSum (t.filter (e.accounts.contains ·.dest)) := by
  obtain ⟨n, hn, hst, ht'⟩ := accPar_ok h
  -- abbreviations
  generalize hS : roundServices t r f = S at hn hst ht' hpart
  have hSn : S.Nodup := hS ▸ roundServices_nodup t r f
  let A := fun s => (roundAcc params entropy slot e t r f s).state.accounts
  let X := fun s => (roundAcc params entropy slot e t r f s).xfers
  let K := e.accounts.keys
  have hK : K.Nodup := Std.ExtTreeMap.nodup_keys
  have hmemK : ∀ k, k ∈ K ↔ e.accounts.contains k = true := fun k => by
    rw [Std.ExtTreeMap.mem_keys]; exact Std.ExtTreeMap.mem_iff_contains
  let merged := n.foldl (fun mm k a => mm.insert k a) (roundMerged params entropy slot e t r f)
  -- the state's funds are the merged map's
  have h1 : totalBalance st.accounts = totalBalance merged := by
    rw [hst]; exact (integrateProvisions_from slot _ _).2
  -- per-run conservation, summed
  have h2 : (S.map fun s => totalBalance (A s) + xferSum (X s)).sum =
      (S.map fun s => totalBalance e.accounts +
        (if e.accounts.contains s = true then xferSum (t.filter (·.dest == s)) else 0)).sum :=
    sum_map_congr fun s hs => roundAcc_conserves hroom (hS ▸ hpart) (hS ▸ hs)
  rw [sum_map_add', sum_map_add', sum_map_const'] at h2
  have h3 : (S.map fun s => if e.accounts.contains s = true then
      xferSum (t.filter (·.dest == s)) else 0).sum = xferSum (t.filter (e.accounts.contains ·.dest)) :=
    sum_xfers_by_dest e.accounts S hSn t (fun x hx => by
      rw [← hS, mem_roundServices]; exact .inr (.inr ⟨x, hx, rfl⟩))
  -- each run's funds split into old ids and new ids
  have h4 : (S.map fun s => totalBalance (A s)).sum =
      (S.map fun s => (K.map (fundsAt (A s))).sum).sum +
        (S.map fun s => totalBalance (dropKeys K (A s))).sum := by
    rw [← sum_map_add']
    exact sum_map_congr fun s _ => totalBalance_split K hK (A s)
  -- the new accounts
  have h5 : totalBalance n = (S.map fun s => totalBalance (dropKeys K (A s))).sum := by
    rw [collectNew_total hn, List.map_map]; rfl
  have hnK : ∀ k a, n.get? k = some a → e.accounts.contains k = false := fun k a hk =>
    (collectNew_iso hn k a hk).1
  have hnone : ∀ k, e.accounts.contains k = true → n.get? k = none := by
    intro k hk
    cases hg : n.get? k with
    | none => rfl
    | some a => rw [hnK k a hg] at hk; cases hk
  have h6 : totalBalance merged = (K.map (fundsAt merged)).sum + totalBalance n := by
    rw [totalBalance_split K hK merged]
    congr 2
    apply Std.ExtTreeMap.ext_getElem?
    intro k
    rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, dropKeys_get]
    split
    · rename_i hk; exact (hnone k ((hmemK k).1 hk)).symm
    · rename_i hk
      simp only [merged]
      rw [foldl_override_get, roundMerged_get]
      have : e.accounts.contains k = false := Bool.eq_false_iff.2 (fun h => hk ((hmemK k).2 h))
      rw [this]; simp
  -- per old id: only the run M takes it from changes it
  have h7 : ∀ k ∈ K, (S.map fun s => fundsAt (A s) k).sum + fundsAt e.accounts k =
      fundsAt merged k + S.length * fundsAt e.accounts k := by
    intro k hk
    have hkc := (hmemK k).1 hk
    have hpick := sum_pick hSn (p := roundPi params entropy slot e t r f k)
      (F := fun s => fundsAt (A s) k) (c := fundsAt e.accounts k)
      (fun s hs hsp => by
        unfold fundsAt
        rw [roundAcc_other hroom hkc (hS ▸ hs) hsp])
    have hm : fundsAt merged k = fundsAt (A (roundPi params entropy slot e t r f k)) k := by
      unfold fundsAt
      simp only [merged]
      rw [foldl_override_get, hnone k hkc, Option.none_or, roundMerged_get, hkc]
      simp only [↓reduceIte]
      rw [roundM_pi]
    by_cases hp : roundPi params entropy slot e t r f k ∈ S
    · simp only [hp, ↓reduceIte] at hpick
      rw [hm]; omega
    · simp only [hp, ↓reduceIte, Nat.add_zero, Nat.zero_add] at hpick
      have hidle : fundsAt (A (roundPi params entropy slot e t r f k)) k = fundsAt e.accounts k := by
        rcases roundAcc_view params entropy slot e t r f (roundPi params entropy slot e t r f k) with
          ⟨hv, -⟩ | ⟨hv, -⟩
        · unfold fundsAt; simp only [A]; rw [hv]
        · exact absurd (hS ▸ hv) hp
      rw [hm, hidle]; omega
  have h8 : (K.map fun k => (S.map fun s => fundsAt (A s) k).sum).sum + totalBalance e.accounts =
      (K.map (fundsAt merged)).sum + S.length * totalBalance e.accounts := by
    rw [totalBalance_keys e.accounts, ← sum_map_add', ← sum_map_mul_left', ← sum_map_add']
    exact sum_map_congr h7
  have h9 : xferSum t' = (S.map fun s => xferSum (X s)).sum := by
    rw [ht', xferSum_flatMap]
  rw [sum_swap] at h4
  rw [h1, h6, h5, h9, ← h3]
  generalize S.length * totalBalance e.accounts = Z at h2 h8
  omega

/-- **Conservation in a parallel round** (GP v0.8.1 eq. `accpar`). After one round $\Delta_*$ that
    succeeds, the total funds of the accounts plus the amounts of the deferred transfers the round
    makes equal the total funds before plus the amounts of the incoming transfers addressed to
    accounts of $\mathbf{e}$.

    Named loss: transfers to an id with no account are dropped (eq. `accinvocation`, first case).

    Hypotheses: `IdRoom` for the round's gas (excludes GP gap v0.8.1-A77), and `hpart`: no transfer
    of the round is addressed to a service whose effective supervisor (another service) also runs
    in it. `hpart` is what $\Delta_+$'s partition $T$ (eq. `accseq`) ensures; without it a
    discarded run ($N$) would drop that service's incoming transfers. -/
theorem accPar_conserves {params : Params} {entropy : List UInt8} {slot : Nat} {e : PartialState}
    {t : List DeferredTransfer} {r : List WorkReport} {f : Std.ExtTreeMap Nat Nat}
    {st : PartialState} {t' : List DeferredTransfer} {b : List (Nat × List UInt8)}
    {u : List (Nat × Nat)}
    (h : accPar params entropy slot e t r f = .ok (st, t', b, u))
    (hroom : IdRoom e.accounts.size (roundGas t r f))
    (hpart : ∀ x ∈ t, effectiveSupervisor e.accounts x.dest = x.dest ∨
      effectiveSupervisor e.accounts x.dest ∉ roundServices t r f) :
    totalBalance st.accounts + xferSum t' =
      totalBalance e.accounts + xferSum (t.filter (e.accounts.contains ·.dest)) :=
  accPar_conserves_room h (.inl hroom) hpart

end JAM.Security
