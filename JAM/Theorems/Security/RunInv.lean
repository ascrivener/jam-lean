import JAM.Theorems.Security.FreshIds
import JAM.Theorems.Security.Funds
import JAM.Theorems.Security.GasInv
import JAM.Theorems.HostGas

/-!
# The run invariant of $\Psi_A$ for isolation and accounting

One invariant, `IsoX`, of the implications of a run of service $s$ that starts from accounts
$\mathbf{d}_0$ in timeslot $t$, carried through every host call:

* accounts $s$ has no authority over in $\mathbf{d}_0$ (`Supervises`) are as in $\mathbf{d}_0$, or new
  accounts $s$ created in slot $t$;
* $s$'s account stays, with its creation slot;
* the next free id is a public id that is not an account, and the accounts and the gas left leave
  room for every `new` the run can still make (`room`, which excludes GP gap v0.8.1-A77);
* every account of $\mathbf{d}_0$ outside the modified set $x_\mathbf{w}$ is as in $\mathbf{d}_0$;
* the total funds plus the amounts of the deferred transfers made equal $\mathbf{d}_0$'s total.
-/

namespace JAM.Security

open PVM JAM.AccHost

/-- $s$ has authority over $k$ in $\mathbf{d}$: $k = s$ or $s = E(\mathbf{d}, k)$ (GP v0.8.1 §9
    "Supervisors", eq. `effectivesupervisor`). -/
def Supervises (d : Accounts) (s k : Nat) : Prop := k = s ∨ effectiveSupervisor d k = s

/-- $k$ holds an account created in slot $t$ with parent $s$. -/
def FreshAt (d : Accounts) (s t k : Nat) : Prop :=
  ∃ a, d.get? k = some a ∧ a.created = t ∧ a.parent = s

/-- Where the account $a'$ at $k$ comes from: $\mathbf{d}_0$'s account at $k$, with the same creation
    slot and parent, or a new account created in slot $t$ with parent $s$. -/
def Origin (D0 : Accounts) (s t k : Nat) (a' : ServiceAccount) : Prop :=
  (∃ a, D0.get? k = some a ∧ a'.created = a.created ∧ a'.parent = a.parent) ∨
    (a'.created = t ∧ a'.parent = s)

/-- The sum of the amounts of a list of deferred transfers. -/
def xferSum (ts : List DeferredTransfer) : Nat := (ts.map (·.amount)).sum

/-- The run invariant (see the module docstring), at `gas` left. -/
structure IsoX (D0 : Accounts) (M0 : Std.ExtTreeSet Nat) (s t G L : Nat) (x : Implications)
    (gas : Nat) : Prop where
  id : x.id = s
  outside : ∀ k, ¬ Supervises D0 s k →
    x.state.accounts.get? k = D0.get? k ∨ (D0.get? k = none ∧ FreshAt x.state.accounts s t k)
  self : ∃ a0 a, D0.get? s = some a0 ∧ x.state.accounts.get? s = some a ∧ a.created = a0.created
  nextRange : Constants.Cminpublicindex ≤ x.nextFree ∧
    x.nextFree < Constants.Cminpublicindex + publicIds
  nextFresh : x.state.accounts.contains x.nextFree = false
  room : ∃ l : List Nat, (∀ k, x.state.accounts.contains k = true → D0.contains k = false → k ∈ l) ∧
    l.length * Constants.CgasN + gas ≤ G
  modified : ∀ k, D0.contains k = true → x.modified.contains k = false →
    x.state.accounts.get? k = D0.get? k
  funds : totalBalance x.state.accounts + xferSum x.xfers = totalBalance D0
  keep : ∀ k, M0.contains k = true → x.modified.contains k = true
  budget : D0.size + (G - L) / Constants.CgasN + 44 < publicIds
  origin : ∀ k a', x.state.accounts.get? k = some a' → Origin D0 s t k a'

/-- Both dimensions satisfy `IsoX`. -/
def IsoCtx (D0 : Accounts) (M0 : Std.ExtTreeSet Nat) (s t G L : Nat) (gas : Nat) (c : AccCtx) : Prop :=
  IsoX D0 M0 s t G L c.1 gas ∧ IsoX D0 M0 s t G L c.2 gas

variable {D0 : Accounts} {M0 : Std.ExtTreeSet Nat} {s t G L : Nat}

theorem IsoX.mono {x : Implications} {g g' : Nat} (h : IsoX D0 M0 s t G L x g) (hg : g' ≤ g) :
    IsoX D0 M0 s t G L x g' :=
  { h with room := by obtain ⟨l, hl, hg'⟩ := h.room; exact ⟨l, hl, by omega⟩ }

theorem IsoCtx.mono {c : AccCtx} {g g' : Nat} (h : IsoCtx D0 M0 s t G L g c) (hg : g' ≤ g) :
    IsoCtx D0 M0 s t G L g' c := ⟨h.1.mono hg, h.2.mono hg⟩

/-- An account the run has not touched keeps its effective supervisor, as long as $s$ keeps its
    creation slot. -/
theorem IsoX.eff {x : Implications} {g k : Nat} (hx : IsoX D0 M0 s t G L x g)
    (hk : x.state.accounts.get? k = D0.get? k) (hks : k ≠ s)
    (he : effectiveSupervisor x.state.accounts k = s) : effectiveSupervisor D0 k = s := by
  obtain ⟨a, b, ha, hsup, hb, hcr⟩ := effectiveSupervisor_eq he hks
  obtain ⟨a0, a1, h0, h1, hc⟩ := hx.self
  rw [h1] at hb; cases hb
  rw [hk] at ha
  unfold effectiveSupervisor
  rw [ha]; dsimp only; rw [hsup, h0]; dsimp only
  rw [← hc, hcr]; simp

/-- What the run may modify ($x_s \in \{d, E(\mathbf{d}, d)\}$) is an account $s$ has authority over in
    $\mathbf{d}_0$, or one it created. -/
theorem IsoX.mod_cases {x : Implications} {g d : Nat} (hx : IsoX D0 M0 s t G L x g)
    (hm : mayModify x d = true) :
    Supervises D0 s d ∨ (D0.get? d = none ∧ FreshAt x.state.accounts s t d) := by
  by_cases ha : Supervises D0 s d
  · exact .inl ha
  · rcases hx.outside d ha with hk | hf
    · exfalso
      apply ha
      unfold AccHost.mayModify at hm
      simp only [Bool.or_eq_true, beq_iff_eq] at hm
      rw [hx.id] at hm
      rcases hm with h | h
      · exact .inl h.symm
      · by_cases hds : d = s
        · exact .inl hds
        · exact .inr (hx.eff hk hds h.symm)
    · exact .inr hf

theorem get?_insert {α : Type} (m : Std.ExtTreeMap Nat α) (k k' : Nat) (a : α) :
    (m.insert k a).get? k' = if k = k' then some a else m.get? k' := by
  by_cases h : k = k'
  · subst h; simp only [↓reduceIte]; exact get?_insert_same _ _ _
  · simp only [h, ↓reduceIte]; exact get?_insert_ne _ _ (Ne.symm h)

theorem contains_eq {α : Type} (d : Std.ExtTreeMap Nat α) (k : Nat) :
    d.contains k = (d.get? k).isSome := by
  rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]

theorem contains_of_get? {d : Accounts} {k : Nat} {a : ServiceAccount} (h : d.get? k = some a) :
    d.contains k = true := by
  rw [contains_eq, h]; rfl

theorem contains_insert_ne {α : Type} (d : Std.ExtTreeMap Nat α) {k k' : Nat} (a : α) (h : k' ≠ k) :
    (d.insert k a).contains k' = d.contains k' := by
  rw [contains_eq, contains_eq, get?_insert_ne _ _ h]

theorem size_insert_of_contains {d : Accounts} {k : Nat} (a : ServiceAccount)
    (h : d.contains k = true) : (d.insert k a).size = d.size := by
  rw [Std.ExtTreeMap.size_insert]; simp [h]

theorem fundsAt_some {d : Accounts} {k : Nat} {a : ServiceAccount} (h : d.get? k = some a) :
    fundsAt d k = a.funds := by simp only [fundsAt, h, Option.map_some, Option.getD_some]

theorem set_contains_insert (m : Std.ExtTreeSet Nat) (a k : Nat) :
    (m.insert a).contains k = (a == k || m.contains k) := by
  rw [Std.ExtTreeSet.contains_insert]
  by_cases h : a = k
  · subst h; simp
  · have : ¬ compare a k = .eq := fun hc => h (Nat.compare_eq_eq.1 hc)
    have h' : (a == k) = false := by simp [h]
    rw [h']
    cases hc : compare a k <;> simp_all

/-- The `room` of the invariant for implications whose accounts are among those of `x`. -/
theorem IsoX.room_of {x : Implications} {g : Nat} (hx : IsoX D0 M0 s t G L x g) {X : Accounts}
    (hs : ∀ k, X.contains k = true → x.state.accounts.contains k = true) :
    ∃ l : List Nat, (∀ k, X.contains k = true → D0.contains k = false → k ∈ l) ∧
      l.length * Constants.CgasN + g ≤ G := by
  obtain ⟨l, hl, hg⟩ := hx.room
  exact ⟨l, fun k hk h0 => hl k (hs k hk) h0, hg⟩

/-- Accounts whose ids outside $\mathbf{d}_0$ are all in `l` number at most $|\mathbf{d}_0| + |l|$. -/
theorem size_le_cover {D0 X : Accounts} {l : List Nat}
    (h : ∀ k, X.contains k = true → D0.contains k = false → k ∈ l) : X.size ≤ D0.size + l.length := by
  rw [← Std.ExtTreeMap.length_keys, ← Std.ExtTreeMap.length_keys, ← List.length_append]
  apply nodup_length_le_of_subset _ _ Std.ExtTreeMap.nodup_keys
  intro k hk
  have hc : X.contains k = true := Std.ExtTreeMap.mem_iff_contains.1 (Std.ExtTreeMap.mem_keys.1 hk)
  cases h0 : D0.contains k
  · exact List.mem_append_right _ (h k hc h0)
  · exact List.mem_append_left _ (Std.ExtTreeMap.mem_keys.2 (Std.ExtTreeMap.mem_iff_contains.2 h0))

theorem contains_insert_of {X : Accounts} {d : Nat} {a : ServiceAccount} (hd : X.contains d = true)
    (k : Nat) (h : (X.insert d a).contains k = true) : X.contains k = true := by
  by_cases hk : k = d
  · rw [hk]; exact hd
  · rwa [contains_insert_ne _ _ hk] at h

/-- The origin of an account replaced by one with the same creation slot and parent. -/
theorem IsoX.origin_insert {x : Implications} {g d : Nat} {a a' : ServiceAccount}
    (hx : IsoX D0 M0 s t G L x g) (ha : x.state.accounts.get? d = some a)
    (hcr : a'.created = a.created) (hp : a'.parent = a.parent) {X : Accounts}
    (hX : ∀ k, k ≠ d → X.get? k = x.state.accounts.get? k) :
    ∀ k b, (X.insert d a').get? k = some b → Origin D0 s t k b := by
  intro k b hb
  by_cases hkd : k = d
  · subst hkd
    rw [get?_insert_same] at hb; cases hb
    rcases hx.origin _ _ ha with ⟨a0, h0, h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨a0, h0, hcr.trans h1, hp.trans h2⟩
    · exact .inr ⟨hcr.trans h1, hp.trans h2⟩
  · rw [get?_insert_ne _ _ hkd, hX k hkd] at hb
    exact hx.origin k b hb

/-- **Replacing an account the run may modify**, keeping its creation slot, parent and funds. -/
theorem IsoX.put {x : Implications} {g d : Nat} {a a' : ServiceAccount} (hx : IsoX D0 M0 s t G L x g)
    (hm : mayModify x d = true) (ha : x.state.accounts.get? d = some a)
    (hcr : a'.created = a.created) (hp : a'.parent = a.parent) (hf : a'.funds = a.funds) :
    IsoX D0 M0 s t G L (putAcct x d a') g := by
  have hcd := contains_of_get? ha
  have hmd := hx.mod_cases hm
  refine ⟨hx.id, fun k hk => ?_, ?_, hx.nextRange, ?_, ?_, fun k hk hkm => ?_, ?_, ?keep, hx.budget,
    hx.origin_insert ha hcr hp (fun _ _ => rfl)⟩
  case keep => exact fun k hk => by simp only [putAcct, set_contains_insert, hx.keep k hk, Bool.or_true]
  · by_cases hkd : k = d
    · subst hkd
      rcases hmd with h | ⟨h0, a2, h2, h3, h4⟩
      · exact absurd h hk
      · rw [ha] at h2; cases h2
        exact .inr ⟨h0, a', get?_insert_same _ _ _, hcr ▸ h3, hp ▸ h4⟩
    · simp only [putAcct, get?_insert_ne _ _ hkd]
      rcases hx.outside k hk with h | ⟨h0, a2, h2, h3, h4⟩
      · exact .inl h
      · exact .inr ⟨h0, a2, by rw [get?_insert_ne _ _ hkd]; exact h2, h3, h4⟩
  · obtain ⟨a0, a1, h0, h1, hc⟩ := hx.self
    refine ⟨a0, ?_, h0, ?_, ?_⟩
    · exact if d = s then a' else a1
    · simp only [putAcct, get?_insert]; split <;> simp_all
    · split
      · subst_vars; rw [ha] at h1; cases h1; rw [hcr, hc]
      · exact hc
  · have hnd : x.nextFree ≠ d := fun h => by
      have := hx.nextFresh; rw [h, hcd] at this; cases this
    simp only [putAcct, contains_insert_ne _ _ hnd]; exact hx.nextFresh
  · exact hx.room_of (contains_insert_of hcd)
  · simp only [putAcct, Std.ExtTreeSet.contains_insert, Bool.or_eq_false_iff] at hkm
    by_cases hkd : k = d
    · subst hkd; simp at hkm
    · simp only [putAcct, get?_insert_ne _ _ hkd]
      exact hx.modified k hk hkm.2
  · have := totalBalance_insert x.state.accounts d a'
    rw [fundsAt_some ha, hf] at this
    have := hx.funds
    simp only [putAcct]
    omega

end JAM.Security

namespace JAM.Security
open PVM JAM.AccHost

/-! ## Frame facts of the account mutators -/

@[simp] theorem storageWrite_parent (a : ServiceAccount) (k v : List UInt8) :
    (a.storageWrite k v).parent = a.parent := by unfold ServiceAccount.storageWrite; split <;> split <;> rfl
@[simp] theorem storageWrite_funds (a : ServiceAccount) (k v : List UInt8) :
    (a.storageWrite k v).funds = a.funds := by unfold ServiceAccount.storageWrite; split <;> split <;> rfl
@[simp] theorem requestSet_parent (a : ServiceAccount) (h : List UInt8) (z : Nat) (l : List Nat) :
    (a.requestSet h z l).parent = a.parent := by unfold ServiceAccount.requestSet; split <;> rfl
@[simp] theorem requestSet_funds (a : ServiceAccount) (h : List UInt8) (z : Nat) (l : List Nat) :
    (a.requestSet h z l).funds = a.funds := by unfold ServiceAccount.requestSet; split <;> rfl
@[simp] theorem requestErase_parent (a : ServiceAccount) (h : List UInt8) (z : Nat) :
    (a.requestErase h z).parent = a.parent := by unfold ServiceAccount.requestErase; split <;> rfl
@[simp] theorem requestErase_funds (a : ServiceAccount) (h : List UInt8) (z : Nat) :
    (a.requestErase h z).funds = a.funds := by unfold ServiceAccount.requestErase; split <;> rfl
@[simp] theorem requestSet_balance (a : ServiceAccount) (h : List UInt8) (z : Nat) (l : List Nat) :
    (a.requestSet h z l).balance = a.balance := by unfold ServiceAccount.requestSet; split <;> rfl
@[simp] theorem requestSet_supervisorBalance (a : ServiceAccount) (h : List UInt8) (z : Nat)
    (l : List Nat) : (a.requestSet h z l).supervisorBalance = a.supervisorBalance := by
  unfold ServiceAccount.requestSet; split <;> rfl

@[simp] theorem requestErase_balance (a : ServiceAccount) (h : List UInt8) (z : Nat) :
    (a.requestErase h z).balance = a.balance := by unfold ServiceAccount.requestErase; split <;> rfl
@[simp] theorem requestErase_supervisorBalance (a : ServiceAccount) (h : List UInt8) (z : Nat) :
    (a.requestErase h z).supervisorBalance = a.supervisorBalance := by
  unfold ServiceAccount.requestErase; split <;> rfl

/-! ## Host calls -/

variable {D0 : Accounts} {M0 : Std.ExtTreeSet Nat} {s t G L : Nat}

theorem charged_iso {cost gas : Nat} {ω : Regs} {μ : Memory} {c : AccCtx}
    {body : HostOut AccCtx → HostOut AccCtx} (hc : IsoCtx D0 M0 s t G L gas c)
    (hb : IsoCtx D0 M0 s t G L (gas - cost) c →
      IsoCtx D0 M0 s t G L (body ⟨.cont, gas - cost, ω, μ, c⟩).gas (body ⟨.cont, gas - cost, ω, μ, c⟩).ctx) :
    IsoCtx D0 M0 s t G L (charged cost gas ω μ c body).gas (charged cost gas ω μ c body).ctx := by
  unfold charged
  split
  · exact hc.mono (Nat.zero_le _)
  · exact hb (hc.mono (Nat.sub_le _ _))

theorem mayModify_of_not {x : Implications} {d : Nat} (h : ¬ (!mayModify x d) = true) :
    mayModify x d = true := by simpa using h

/-- Close `IsoCtx … (f … c).gas (f … c).ctx` for `write`, `upgrade`, `solicit`, `forget`,
    `supervisor`: every branch leaves the context alone or replaces an account under
    `mayModify`, keeping its creation slot, parent and funds. -/
macro "iso_put_tac" hc:term : tactic =>
  `(tactic| (
    apply charged_iso $hc
    intro hc'
    dsimp only
    (repeat' split) <;> (try simp only [r7, panic, updX]) <;>
      first
      | exact hc'
      | exact ⟨hc'.1.put (mayModify_of_not ‹_›) ‹_› (by first | rfl | simp) (by first | rfl | simp)
          (by first | rfl | simp), hc'.2⟩))

theorem write_iso (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (hc : IsoCtx D0 M0 s t G L gas c) :
    IsoCtx D0 M0 s t G L (write gas ω μ c).gas (write gas ω μ c).ctx := by
  unfold write; iso_put_tac hc

theorem IsoX.put' {x : Implications} {g d : Nat} {a a' : ServiceAccount} (hx : IsoX D0 M0 s t G L x g)
    (hm : mayModify x d = true) (ha : x.state.accounts.get? d = some a)
    (h : a'.created = a.created ∧ a'.parent = a.parent ∧ a'.funds = a.funds) :
    IsoX D0 M0 s t G L (putAcct x d a') g := hx.put hm ha h.1 h.2.1 h.2.2

theorem upgrade_iso (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (hc : IsoCtx D0 M0 s t G L gas c) :
    IsoCtx D0 M0 s t G L (upgrade gas ω μ c).gas (upgrade gas ω μ c).ctx := by
  unfold upgrade; iso_put_tac hc

theorem supervisor_iso (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hc : IsoCtx D0 M0 s t G L gas c) :
    IsoCtx D0 M0 s t G L (supervisor gas ω μ c).gas (supervisor gas ω μ c).ctx := by
  unfold supervisor
  apply charged_iso hc
  intro hc'
  dsimp only
  (repeat' split) <;> (try simp only [r7, panic, updX]) <;>
    first
    | exact hc'
    | (rename_i a _ ha _ hsup
       simp only [ne_eq, Decidable.not_not] at hsup
       refine ⟨hc'.1.put ?_ ha (by simp) (by simp) (by simp [ServiceAccount.funds]), hc'.2⟩
       unfold AccHost.mayModify; simp [← hsup])

theorem solicit_iso (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hc : IsoCtx D0 M0 s t G L gas c) :
    IsoCtx D0 M0 s t G L (solicit env gas ω μ c).gas (solicit env gas ω μ c).ctx := by
  unfold solicit
  apply charged_iso hc
  intro hc'
  dsimp only
  (repeat' split) <;> (try simp only [r7, panic, updX]) <;>
    first
    | exact hc'
    | (rename_i heq hm _
       exact ⟨hc'.1.put' (mayModify_of_not hm) ‹_› (by
         revert heq; split <;> intro heq <;> (try split at heq) <;>
           (try simp only [Option.some.injEq] at heq) <;>
           (first | (rw [← heq]; simp) | simp at heq)), hc'.2⟩)

theorem forget_iso (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hc : IsoCtx D0 M0 s t G L gas c) :
    IsoCtx D0 M0 s t G L (forget env gas ω μ c).gas (forget env gas ω μ c).ctx := by
  unfold forget
  apply charged_iso hc
  intro hc'
  dsimp only
  (repeat' split) <;> (try simp only [r7, panic, updX]) <;>
    first
    | exact hc'
    | (rename_i heq hm
       exact ⟨hc'.1.put' (mayModify_of_not hm) ‹_› (by
         revert heq; split <;> intro heq <;> (try split at heq) <;>
           (try simp only [Option.some.injEq] at heq) <;>
           (first | (rw [← heq]; simp [ServiceAccount.funds]) | simp at heq)), hc'.2⟩)


/-- **Updating accounts the run may modify**, keeping each one's creation slot and parent, and
    adding it to $x_\mathbf{w}$; the next free id and $s$'s identity stay, no account is added, and the
    funds plus the outgoing transfers do not change. -/
theorem IsoX.update {x x' : Implications} {g : Nat} (hx : IsoX D0 M0 s t G L x g)
    (hid : x'.id = x.id) (hnf : x'.nextFree = x.nextFree)
    (hk : ∀ k, x'.state.accounts.get? k = x.state.accounts.get? k ∨
      (mayModify x k = true ∧ x'.modified.contains k = true ∧ ∃ a a',
        x.state.accounts.get? k = some a ∧ x'.state.accounts.get? k = some a' ∧
        a'.created = a.created ∧ a'.parent = a.parent))
    (hmod : ∀ k, x.modified.contains k = true → x'.modified.contains k = true)
    (hfunds : totalBalance x'.state.accounts + xferSum x'.xfers =
      totalBalance x.state.accounts + xferSum x.xfers) :
    IsoX D0 M0 s t G L x' g := by
  refine ⟨hid.trans hx.id, fun k hka => ?_, ?_, hnf ▸ hx.nextRange, ?_, ?_, fun k hk0 hkm => ?_, ?_, ?keep,
    hx.budget, fun k b hb => ?_⟩
  case keep => exact fun k hk => hmod k (hx.keep k hk)
  · rcases hk k with h | ⟨hm, -, a, a', ha, ha', hcr, hp⟩
    · rw [h]
      rcases hx.outside k hka with h' | ⟨h0, a2, h2, h3, h4⟩
      · exact .inl h'
      · exact .inr ⟨h0, a2, h.trans h2, h3, h4⟩
    · rcases hx.mod_cases hm with h | ⟨h0, a2, h2, h3, h4⟩
      · exact absurd h hka
      · rw [ha] at h2; cases h2
        exact .inr ⟨h0, a', ha', hcr ▸ h3, hp ▸ h4⟩
  · obtain ⟨a0, a1, h0, h1, hc⟩ := hx.self
    rcases hk s with h | ⟨-, -, a, a', ha, ha', hcr, -⟩
    · exact ⟨a0, a1, h0, h ▸ h1, hc⟩
    · rw [h1] at ha; cases ha
      exact ⟨a0, a', h0, ha', hcr.trans hc⟩
  · rw [hnf, contains_eq]
    rcases hk x.nextFree with h | ⟨-, -, a, a', ha, -⟩
    · rw [h, ← contains_eq]; exact hx.nextFresh
    · have := hx.nextFresh; rw [contains_of_get? ha] at this; cases this
  · refine hx.room_of fun k hc => ?_
    rcases hk k with h | ⟨-, -, a, a', ha, -⟩
    · rw [contains_eq, ← h, ← contains_eq]; exact hc
    · exact contains_of_get? ha
  · rcases hk k with h | ⟨-, hm', -⟩
    · rw [h]
      apply hx.modified k hk0
      cases hc : x.modified.contains k
      · rfl
      · rw [hmod k hc] at hkm; cases hkm
    · rw [hm'] at hkm; cases hkm
  · rw [hfunds]; exact hx.funds
  · rcases hk k with h | ⟨-, -, a, a', ha, ha', hcr, hp⟩
    · rw [h] at hb; exact hx.origin k b hb
    · rw [ha'] at hb; cases hb
      rcases hx.origin _ _ ha with ⟨a0, h0, h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨a0, h0, hcr.trans h1, hp.trans h2⟩
      · exact .inr ⟨hcr.trans h1, hp.trans h2⟩

theorem IsoX.put_of_update {x : Implications} {g d : Nat} {a a' : ServiceAccount}
    (hx : IsoX D0 M0 s t G L x g) (hm : mayModify x d = true) (ha : x.state.accounts.get? d = some a)
    (hcr : a'.created = a.created) (hp : a'.parent = a.parent) (hf : a'.funds = a.funds) :
    IsoX D0 M0 s t G L (putAcct x d a') g := hx.put hm ha hcr hp hf

/-! ### `transfer` -/

theorem transferDebit_shape {d d' : Accounts} {src mode amount : Nat}
    (h : transferDebit d src mode amount = some d') (hs : d.contains src = true) :
    (∀ k, k ≠ src → d'.get? k = d.get? k) ∧
    (∃ a a', d.get? src = some a ∧ d'.get? src = some a' ∧ a'.created = a.created ∧
      a'.parent = a.parent ∧ a'.funds + amount = a.funds) := by
  refine ⟨fun k hk => transferDebit_get?_ne h k hk, ?_⟩
  unfold transferDebit at h
  split at h
  · rename_i sa hsa
    split at h
    · split at h
      · cases h
        refine ⟨sa, _, hsa, get?_insert_same _ _ _, rfl, rfl, ?_⟩
        simp only [ServiceAccount.funds]; omega
      · cases h
    · split at h
      · cases h
        refine ⟨sa, _, hsa, get?_insert_same _ _ _, rfl, rfl, ?_⟩
        simp only [ServiceAccount.funds]; omega
      · cases h
  · rename_i hn
    rw [contains_eq, hn] at hs; cases hs

theorem transferCredit_shape (d : Accounts) (dst mode amount o : Nat) (hd : d.contains dst = true)
    (ho : o = 0) :
    (∀ k, k ≠ dst → (transferCredit d dst mode amount o).get? k = d.get? k) ∧
    (∃ a a', d.get? dst = some a ∧ (transferCredit d dst mode amount o).get? dst = some a' ∧
      a'.created = a.created ∧ a'.parent = a.parent ∧ a'.funds = a.funds + amount) := by
  refine ⟨fun k hk => transferCredit_get?_ne d dst mode amount o k hk, ?_⟩
  unfold transferCredit
  simp only [ho, ne_eq, not_true_eq_false, ↓reduceIte]
  split
  · rename_i da hda
    refine ⟨da, _, hda, get?_insert_same _ _ _, ?_, ?_, ?_⟩ <;> split <;>
      simp only [ServiceAccount.funds] <;> omega
  · rename_i hn
    rw [contains_eq, hn] at hd; cases hd

theorem transferCredit_ne_zero (d : Accounts) (dst mode amount o : Nat) (ho : o ≠ 0) :
    transferCredit d dst mode amount o = d := by
  unfold transferCredit; simp [ho]


/-- Two account maps that agree away from $k$ differ in total funds by the difference at $k$. -/
theorem totalBalance_off {d d' : Accounts} (k : Nat) (h : ∀ k', k' ≠ k → d'.get? k' = d.get? k') :
    totalBalance d' + fundsAt d k = totalBalance d + fundsAt d' k := by
  rw [totalBalance_erase d' k, totalBalance_erase d k]
  have : d'.erase k = d.erase k := by
    apply Std.ExtTreeMap.ext_getElem?
    intro k'
    by_cases hk : k = k'
    · subst hk; simp
    · have hne : ¬ compare k k' = .eq := fun hc => hk (Nat.compare_eq_eq.1 hc)
      simp only [Std.ExtTreeMap.getElem?_erase, hne, ↓reduceIte]
      rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
      exact h k' (Ne.symm hk)
  rw [this]; omega

theorem transferPs_mayModify {x : Implications} {src mode : Nat}
    (h : transferPs x src mode = true) : mayModify x src = true := by
  unfold transferPs at h
  split at h
  · exact h
  · unfold AccHost.mayModify; simp only [Bool.or_eq_true]; exact .inr h

theorem transferPd_mayModify {x : Implications} {src dst mode o : Nat}
    (h : transferPd x src dst mode o = true) (ho : o = 0) : mayModify x dst = true := by
  unfold transferPd at h
  simp only [ho, ne_eq, not_true_eq_false, decide_false, Bool.false_or, Bool.and_eq_true] at h
  exact h.1

theorem transferCode_contains {x : Implications} {src dst mode amount l o : Nat} {d' : Accounts}
    (h : transferCode x src dst mode amount l o = .ok d') :
    x.state.accounts.contains src = true ∧ x.state.accounts.contains dst = true := by
  unfold transferCode at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hh
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hh
    exact hh

theorem transfer_iso (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hc : IsoCtx D0 M0 s t G L gas c) :
    IsoCtx D0 M0 s t G L (transfer env gas ω μ c).gas (transfer env gas ω μ c).ctx := by
  unfold transfer
  apply charged_iso hc
  intro hc'
  dsimp only
  split
  · exact hc'
  · exact hc'
  · rename_i d' tt hres
    simp only [r7, updX]
    refine ⟨?_, hc'.2⟩
    obtain ⟨tt0, htt, hpair⟩ := Option.map_eq_some_iff.1 hres
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨hcode, rfl⟩ := hpair
    obtain ⟨hps, hpd, hdc⟩ := transferCode_ok hcode
    obtain ⟨hcs, hcd⟩ := transferCode_contains hcode
    obtain ⟨d1, hd1, hcr⟩ := Option.map_eq_some_iff.1 hdc
    obtain ⟨hdo, a, a', ha, ha', hacr, hap, haf⟩ := transferDebit_shape hd1 hcs
    have hd1c : d1.contains (tgt (reg ω 8) c.1.id) = true := by
      rw [contains_eq] at hcd ⊢
      by_cases hds : tgt (reg ω 8) c.1.id = tgt (reg ω 7) c.1.id
      · rw [hds, ha']; rfl
      · rw [hdo _ hds]; exact hcd
    have hx := hc'.1
    dsimp only
    refine hx.update rfl rfl ?_ ?_ ?_
    · -- the accounts that change are src and, for o = 0, dst
      intro k
      by_cases hks : k = tgt (reg ω 7) c.1.id
      · subst hks
        right
        refine ⟨transferPs_mayModify hps, ?_, ?_⟩
        · split <;> simp
        · by_cases ho : reg ω 12 = 0
          · obtain ⟨hco, b, b', hb, hb', hbcr, hbp, -⟩ :=
              transferCredit_shape d1 (tgt (reg ω 8) c.1.id) (reg ω 9) (reg ω 10) (reg ω 12) hd1c ho
            by_cases hds : tgt (reg ω 8) c.1.id = tgt (reg ω 7) c.1.id
            · rw [hds] at hb; rw [ha'] at hb; cases hb
              refine ⟨a, b', ha, ?_, hbcr.trans hacr, hbp.trans hap⟩
              show d'.get? _ = _
              rw [← hcr, ← hds]; exact hb'
            · refine ⟨a, a', ha, ?_, hacr, hap⟩
              rw [← hcr, hco _ (Ne.symm hds)]; exact ha'
          · refine ⟨a, a', ha, ?_, hacr, hap⟩
            rw [← hcr, transferCredit_ne_zero _ _ _ _ _ ho]; exact ha'
      · by_cases hkd : reg ω 12 = 0 ∧ k = tgt (reg ω 8) c.1.id
        · obtain ⟨ho, rfl⟩ := hkd
          right
          obtain ⟨hco, b, b', hb, hb', hbcr, hbp, -⟩ :=
            transferCredit_shape d1 (tgt (reg ω 8) c.1.id) (reg ω 9) (reg ω 10) (reg ω 12) hd1c ho
          refine ⟨transferPd_mayModify hpd ho, ?_, b, b', ?_, ?_, hbcr, hbp⟩
          · simp [ho]
          · rw [← hdo _ hks]; exact hb
          · rw [← hcr]; exact hb'
        · left
          show d'.get? k = _
          rw [← hcr, ← hdo _ hks]
          by_cases ho : reg ω 12 = 0
          · exact (transferCredit_shape d1 _ _ _ _ hd1c ho).1 k (fun h => hkd ⟨ho, h⟩)
          · rw [transferCredit_ne_zero _ _ _ _ _ ho]
    · intro k hk
      split <;> simp [hk]
    · -- funds: the debit leaves with the deferred transfer, or lands at dst
      show totalBalance d' + xferSum (c.1.xfers ++ tt0) = _
      have hdeb := totalBalance_off (tgt (reg ω 7) c.1.id) hdo
      rw [fundsAt_some ha, fundsAt_some ha'] at hdeb
      simp only [xferSum, List.map_append, List.sum_append] at *
      by_cases ho : reg ω 12 = 0
      · simp only [ho, ↓reduceIte, Option.some.injEq] at htt
        subst htt
        obtain ⟨hco, b, b', hb, hb', -, -, hbf⟩ :=
          transferCredit_shape d1 (tgt (reg ω 8) c.1.id) (reg ω 9) (reg ω 10) (reg ω 12) hd1c ho
        have hcre := totalBalance_off (tgt (reg ω 8) c.1.id) hco
        rw [fundsAt_some hb, fundsAt_some hb'] at hcre
        rw [← hcr]
        simp only [List.map_nil, List.sum_nil]
        omega
      · simp only [ho, ↓reduceIte] at htt
        obtain ⟨memo, -, rfl⟩ := Option.map_eq_some_iff.1 htt
        rw [← hcr, transferCredit_ne_zero _ _ _ _ _ ho]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega


/-! ### `eject` -/

theorem get?_erase_ne {α : Type} (m : Std.ExtTreeMap Nat α) {k k' : Nat} (h : k' ≠ k) :
    (m.erase k).get? k' = m.get? k' := by
  have hne : ¬ compare k k' = .eq := fun hc => h (Nat.compare_eq_eq.1 hc).symm
  simp only [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_erase, hne, ↓reduceIte]

theorem get?_erase_same {α : Type} (m : Std.ExtTreeMap Nat α) (k : Nat) :
    (m.erase k).get? k = none := by
  simp only [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_erase_self]

theorem self_eq {x : Implications} {a : ServiceAccount} (h : x.state.accounts.get? x.id = some a) :
    x.self = a := by
  simp only [Implications.self, Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, h,
    Option.getD_some]

theorem eject_iso (env : AccEnv) (henv : env.slot = t) (gas : Nat) (ω : Regs) (μ : Memory)
    (c : AccCtx) (hc : IsoCtx D0 M0 s t G L gas c) :
    IsoCtx D0 M0 s t G L (eject env gas ω μ c).gas (eject env gas ω μ c).ctx := by
  unfold eject
  apply charged_iso hc
  intro hc'
  dsimp only
  split
  · exact hc'
  · rename_i da hda
    split
    · exact hc'
    · rename_i hcond
      simp only [not_or, ne_eq, Decidable.not_not] at hcond
      obtain ⟨hne, hsup, hcr, -⟩ := hcond
      simp only [r7, updX]
      refine ⟨?_, hc'.2⟩
      have hx := hc'.1
      obtain ⟨a0, a1, h0, h1, hc1⟩ := hx.self
      have hid := hx.id
      rw [← hid] at h1
      have hself := self_eq h1
      rw [hself]
      generalize hd : reg ω 7 = dId at *
      have hds : dId ≠ c.1.id := hne
      -- dId is one $s$ has authority over in D0
      have hauth : Supervises D0 s dId := by
        refine Classical.byContradiction fun ha => ?_
        rcases hx.outside dId ha with h | ⟨-, a2, h2, h3, -⟩
        · exact ha (.inr (hx.eff h (hid ▸ hds) (hid ▸ hsup.symm)))
        · rw [hda] at h2; cases h2; exact hcr (h3.trans henv.symm)
      refine ⟨hid, fun k hk => ?_, ?_, hx.nextRange, ?_, ?_, fun k hk0 hkm => ?_, ?_, ?keep, hx.budget,
        fun k b hb => ?_⟩
      case keep => exact fun k hk => by simp only [set_contains_insert, hx.keep k hk, Bool.or_true]
      · have hkd : k ≠ dId := fun h => hk (h ▸ hauth)
        have hks : k ≠ c.1.id := fun h => hk (.inl (h.trans hid))
        simp only [get?_insert_ne _ _ hks, get?_erase_ne _ hkd]
        rcases hx.outside k hk with h | ⟨h0, a2, h2, h3, h4⟩
        · exact .inl h
        · exact .inr ⟨h0, a2, by rw [get?_insert_ne _ _ hks, get?_erase_ne _ hkd]; exact h2, h3, h4⟩
      · exact ⟨a0, { a1 with balance := a1.balance + da.balance + da.supervisorBalance }, h0,
          by rw [← hid]; exact get?_insert_same _ _ _, hc1⟩
      · have hn : c.1.nextFree ≠ c.1.id := fun h => by
          have := hx.nextFresh; rw [h, contains_of_get? h1] at this; cases this
        rw [contains_insert_ne _ _ hn, contains_eq]
        by_cases hnd : c.1.nextFree = dId
        · rw [hnd, get?_erase_same]; rfl
        · rw [get?_erase_ne _ hnd, ← contains_eq]; exact hx.nextFresh
      · refine hx.room_of fun k hc => ?_
        by_cases hkid : k = c.1.id
        · rw [hkid]; exact contains_of_get? h1
        rw [contains_insert_ne _ _ hkid] at hc
        by_cases hkd : k = dId
        · rw [hkd, contains_eq, get?_erase_same] at hc; cases hc
        · rwa [contains_eq, get?_erase_ne _ hkd, ← contains_eq] at hc
      · simp only [set_contains_insert, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hkm
        obtain ⟨hks, hkd, hkm⟩ := hkm
        rw [get?_insert_ne _ _ (Ne.symm hks), get?_erase_ne _ (Ne.symm hkd)]
        exact hx.modified k hk0 hkm
      · have h3 := totalBalance_insert (c.1.state.accounts.erase dId) c.1.id
          { a1 with balance := a1.balance + da.balance + da.supervisorBalance }
        have h4 := totalBalance_erase c.1.state.accounts dId
        rw [fundsAt_some (by rw [get?_erase_ne _ (Ne.symm hds)]; exact h1)] at h3
        rw [fundsAt_some hda] at h4
        have h5 := hx.funds
        simp only [ServiceAccount.funds] at *
        omega
      · by_cases hkid : k = c.1.id
        · rw [hkid, get?_insert_same] at hb; cases hb
          rcases hx.origin _ _ h1 with ⟨a2, h2, h3, h4⟩ | ⟨h3, h4⟩
          · exact .inl ⟨a2, by rw [hkid]; exact h2, h3, h4⟩
          · exact .inr ⟨h3, h4⟩
        · rw [get?_insert_ne _ _ hkid] at hb
          by_cases hkd : k = dId
          · rw [hkd, get?_erase_same] at hb; cases hb
          · rw [get?_erase_ne _ hkd] at hb; exact hx.origin k b hb


/-! ### `new` -/

/-- The accounts after `new`: a new account `a` (created in slot $t$ with parent $s$) at the fresh
    id $i'$, its funds taken from service `sf`'s account, which the run may modify, and a fresh
    next id. -/
theorem IsoX.newAcct {x : Implications} {g : Nat} (hx : IsoX D0 M0 s t G L x (g + Constants.CgasN))
    {sf i' iStar : Nat} {sa sa' a : ServiceAccount}
    (hsa : x.state.accounts.get? sf = some sa) (hm : mayModify x sf = true)
    (hcr : sa'.created = sa.created) (hp : sa'.parent = sa.parent)
    (hf : sa'.funds + a.funds = sa.funds)
    (hacr : a.created = t) (hap : a.parent = s)
    (hi' : x.state.accounts.contains i' = false)
    (hnf : (x.state.accounts.insert i' a).contains iStar = false)
    (hnr : Constants.Cminpublicindex ≤ iStar ∧ iStar < Constants.Cminpublicindex + publicIds) :
    IsoX D0 M0 s t G L
      (putAcct { x with state := { x.state with accounts := x.state.accounts.insert i' a },
                        nextFree := iStar } sf sa') g := by
  have hsi : sf ≠ i' := fun h => by rw [← h, contains_of_get? hsa] at hi'; cases hi'
  have hi'g : x.state.accounts.get? i' = none := by
    cases h : x.state.accounts.get? i'
    · rfl
    · rw [contains_eq, h] at hi'; cases hi'
  have hmd := hx.mod_cases hm
  refine ⟨hx.id, fun k hk => ?_, ?_, hnr, ?_, ?_, fun k hk0 hkm => ?_, ?_, ?keep, hx.budget,
    fun k b hb => ?_⟩
  case keep => exact fun k hk => by simp only [putAcct, set_contains_insert, hx.keep k hk, Bool.or_true]
  · simp only [putAcct]
    by_cases hks : k = sf
    · subst hks
      rw [get?_insert_same]
      rcases hmd with h | ⟨h0, a2, h2, h3, h4⟩
      · exact absurd h hk
      · rw [hsa] at h2; cases h2
        exact .inr ⟨h0, sa', get?_insert_same _ _ _, hcr ▸ h3, hp ▸ h4⟩
    · rw [get?_insert_ne _ _ hks]
      by_cases hki : k = i'
      · subst hki
        rw [get?_insert_same]
        rcases hx.outside k hk with h | ⟨-, a2, h2, -⟩
        · rw [hi'g] at h
          exact .inr ⟨h.symm, a, by rw [get?_insert_ne _ _ hks, get?_insert_same], hacr, hap⟩
        · rw [hi'g] at h2; cases h2
      · rw [get?_insert_ne _ _ hki]
        rcases hx.outside k hk with h | ⟨h0, a2, h2, h3, h4⟩
        · exact .inl h
        · exact .inr ⟨h0, a2, by rw [get?_insert_ne _ _ hks, get?_insert_ne _ _ hki]; exact h2, h3, h4⟩
  · obtain ⟨a0, a1, h0, h1, hc⟩ := hx.self
    have hsi' : s ≠ i' := fun h => by rw [h, hi'g] at h1; cases h1
    by_cases hss : s = sf
    · subst hss
      rw [hsa] at h1; cases h1
      exact ⟨a0, sa', h0, get?_insert_same _ _ _, hcr.trans hc⟩
    · refine ⟨a0, a1, h0, ?_, hc⟩
      simp only [putAcct]
      rw [get?_insert_ne _ _ hss, get?_insert_ne _ _ hsi']; exact h1
  · have hn : iStar ≠ sf := fun h => by
      rw [h, contains_insert_ne _ _ hsi, contains_of_get? hsa] at hnf; cases hnf
    simp only [putAcct]
    rw [contains_insert_ne _ _ hn]; exact hnf
  · obtain ⟨l, hl, hg⟩ := hx.room
    refine ⟨i' :: l, fun k hk h0 => ?_, by simp only [List.length_cons, Nat.succ_mul]; omega⟩
    simp only [putAcct] at hk
    by_cases hki : k = i'
    · simp [hki]
    · refine List.mem_cons_of_mem _ (hl k ?_ h0)
      by_cases hks : k = sf
      · rw [hks]; exact contains_of_get? hsa
      · rwa [contains_insert_ne _ _ hks, contains_insert_ne _ _ hki] at hk
  · simp only [putAcct, set_contains_insert, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hkm
    obtain ⟨hks, hkm⟩ := hkm
    simp only [putAcct]
    rw [get?_insert_ne _ _ (Ne.symm hks)]
    by_cases hki : k = i'
    · subst hki
      have := hx.modified k hk0 hkm
      rw [hi'g] at this
      rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, ← this] at hk0
      cases hk0
    · rw [get?_insert_ne _ _ hki]; exact hx.modified k hk0 hkm
  · have h3 := totalBalance_insert x.state.accounts i' a
    have h4 := totalBalance_insert (x.state.accounts.insert i' a) sf sa'
    have h5 : fundsAt x.state.accounts i' = 0 := by simp only [fundsAt, hi'g]; rfl
    rw [fundsAt_some (by rw [get?_insert_ne _ _ hsi]; exact hsa)] at h4
    have h6 := hx.funds
    simp only [putAcct]
    omega
  · simp only [putAcct] at hb
    by_cases hks : k = sf
    · rw [hks, get?_insert_same] at hb; cases hb
      rcases hx.origin _ _ hsa with ⟨a0, h0, h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨a0, by rw [hks]; exact h0, hcr.trans h1, hp.trans h2⟩
      · exact .inr ⟨hcr.trans h1, hp.trans h2⟩
    · rw [get?_insert_ne _ _ hks] at hb
      by_cases hki : k = i'
      · rw [hki, get?_insert_same] at hb; cases hb
        exact .inr ⟨hacr, hap⟩
      · rw [get?_insert_ne _ _ hki] at hb; exact hx.origin k b hb

theorem cand_add (i a b : Nat) : cand (cand i a) b = cand i (a + b) := by
  simp only [cand, publicIds, Constants.Cminpublicindex]
  omega

/-- The next id `new` picks after using $i' = $ the next free id: it is not an account, not $i'$,
    and public, while the accounts leave room. -/
theorem next_fresh (d : Accounts) (nf : Nat) (a : ServiceAccount)
    (hr : Constants.Cminpublicindex ≤ nf ∧ nf < Constants.Cminpublicindex + publicIds)
    (hroom : d.size + 44 < publicIds) :
    (d.insert nf a).contains (checkId d (d.size + 1) (Constants.Cminpublicindex +
        (nf - Constants.Cminpublicindex + 42) % (2 ^ 32 - Constants.Cminpublicindex - 2 ^ 8))) = false ∧
      Constants.Cminpublicindex ≤ checkId d (d.size + 1) (Constants.Cminpublicindex +
        (nf - Constants.Cminpublicindex + 42) % (2 ^ 32 - Constants.Cminpublicindex - 2 ^ 8)) ∧
      checkId d (d.size + 1) (Constants.Cminpublicindex +
        (nf - Constants.Cminpublicindex + 42) % (2 ^ 32 - Constants.Cminpublicindex - 2 ^ 8)) <
        Constants.Cminpublicindex + publicIds := by
  have hstart : Constants.Cminpublicindex +
      (nf - Constants.Cminpublicindex + 42) % (2 ^ 32 - Constants.Cminpublicindex - 2 ^ 8) =
      cand nf 42 := by simp only [cand, publicIds, Constants.Cminpublicindex]
  rw [hstart]
  have hP : publicIds = 4294901504 := rfl
  have hcr := cand_range nf 42
  obtain ⟨j, hj, hres, hnc⟩ := checkId_fresh d (cand nf 42) hcr.1 hcr.2 (by omega)
  rw [hres, cand_add]
  have hne : cand nf (42 + j) ≠ nf := by
    intro h
    have h' : cand nf (42 + j) = cand nf 0 := h.trans (cand_zero nf hr.1 hr.2).symm
    have := cand_inj nf (by omega) (by rw [hP]; decide) h'
    omega
  refine ⟨?_, cand_range _ _⟩
  rw [contains_insert_ne _ _ hne, ← cand_add, ← hnc]

theorem allowed_of3 {A B C : Bool} (h : ¬ ((A || !B || C) = true)) : B = true := by
  cases A <;> cases B <;> simp_all

/-- **No overwrite** (GP gap v0.8.1-A77 excluded). If the next free id is not an account, as the run
    invariant guarantees before every host call (`IsoX.nextFresh`, which needs `IdRoom`), then `new`
    keeps every existing account, changing at most the balance and supervisor balance of the one
    paying for the new service: the new account goes to an id that had none. -/
theorem new_no_overwrite (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hnf : c.1.state.accounts.contains c.1.nextFree = false) (k : Nat) (a0 : ServiceAccount)
    (hk : c.1.state.accounts.get? k = some a0) :
    ∃ a, (new env gas ω μ c).ctx.1.state.accounts.get? k = some a ∧
      { a with balance := a0.balance, supervisorBalance := a0.supervisorBalance } = a0 := by
  unfold new
  apply charged_ctx (fun c' : AccCtx => ∃ a, c'.1.state.accounts.get? k = some a ∧
      { a with balance := a0.balance, supervisorBalance := a0.supervisorBalance } = a0)
  · exact ⟨a0, hk, rfl⟩
  dsimp only
  (repeat' split) <;> (try simp only [r7, AccHost.panic, updX]) <;> (try exact ⟨a0, hk, rfl⟩)
  all_goals (
    rename_i hsa _ _ _ hfull hreg _
    simp only [putAcct]
    by_cases hks : k = tgt (reg ω 7) c.1.id
    · rw [← hks, get?_insert_same]
      rw [← hks, hk] at hsa; cases hsa
      exact ⟨_, rfl, rfl⟩
    · rw [get?_insert_ne _ _ hks]
      first
      | (rw [get?_insert_ne _ _ (fun h => by rw [← h, contains_eq, hk] at hnf; cases hnf)])
      | (rw [get?_insert_ne _ _ (fun h => by
            simp only [not_and, Bool.not_eq_true] at hfull
            have := hfull hreg.1 hreg.2; rw [← h, contains_eq, hk] at this; cases this)])
      exact ⟨a0, hk, rfl⟩)


set_option maxRecDepth 8000 in
theorem new_iso (env : AccEnv) (henv : env.slot = t) (gas : Nat) (ω : Regs) (μ : Memory)
    (c : AccCtx) (hc : IsoCtx D0 M0 s t G L gas c) :
    L ≤ (new env gas ω μ c).gas → IsoCtx D0 M0 s t G L (new env gas ω μ c).gas (new env gas ω μ c).ctx := by
  unfold new charged
  split
  · exact fun _ => hc.mono (Nat.zero_le _)
  rename_i hgas
  have hc' := hc.mono (Nat.sub_le gas Constants.CgasN)
  have hx' : IsoX D0 M0 s t G L c.1 ((gas - Constants.CgasN) + Constants.CgasN) := by
    rw [Nat.sub_add_cancel (by omega)]; exact hc.1
  have hroom := hc.1.room
  have hid := hc.1.id
  have hnf := hc.1.nextFresh
  have hnr := hc.1.nextRange
  have hroom' : L ≤ gas - Constants.CgasN → c.1.state.accounts.size + 44 < publicIds := by
    intro hL
    obtain ⟨l, hl, hg⟩ := hroom
    have hb := hc.1.budget
    have hsz := size_le_cover hl
    have : l.length + 1 ≤ (G - L) / Constants.CgasN :=
      (Nat.le_div_iff_mul_le (by decide)).2 (by rw [Nat.succ_mul]; omega)
    omega
  dsimp only
  (repeat' split) <;> (try simp only [r7, AccHost.panic, updX]) <;> (try exact fun _ => hc')
  all_goals (
    intro hL
    have hroom' := hroom' hL
    rename_i hsa _ hal hcash hfull hreg _
    refine ⟨?_, hc'.2⟩
    dsimp only
    refine hx'.newAcct hsa ?_ rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
    · first
      | exact allowed_of3 hal
      | (unfold AccHost.mayModify; simp only [Bool.or_eq_true]; exact .inr (allowed_of3 hal))
    · simp only [not_or, Int.not_lt] at hcash
      simp only [ServiceAccount.funds]
      omega
    · simp [henv]
    · simp [hid]
    · first
      | exact hnf
      | (simp only [not_and, Bool.not_eq_true] at hfull; exact hfull hreg.1 hreg.2)
    · first
      | exact (next_fresh _ _ _ hnr hroom').1
      | (rw [contains_insert_ne _ _ (by have := hreg.2; omega)]; exact hnf)
    · first
      | exact (next_fresh _ _ default hnr hroom').2
      | exact hnr)

/-! ### The other host calls -/

theorem IsoX.congr {x x' : Implications} {g : Nat} (hx : IsoX D0 M0 s t G L x g) (hid : x'.id = x.id)
    (hacc : x'.state.accounts = x.state.accounts) (hnf : x'.nextFree = x.nextFree)
    (hmod : x'.modified = x.modified) (hxf : x'.xfers = x.xfers) : IsoX D0 M0 s t G L x' g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hx
  refine ⟨hid ▸ h1, ?_, ?_, hnf ▸ h4, ?_, ?_, ?_, ?_, ?_, h10, ?_⟩ <;> simp only [hacc, hnf, hmod, hxf] <;>
    assumption

theorem writeValue_gas {X : Type} (out : HostOut X) (v : Except Unit (Option (List UInt8)))
    (o f z : Nat) : (writeValue out v o f z).gas = out.gas := by
  unfold writeValue; dsimp only; repeat' split
  all_goals rfl

/-- A host call that, after charging, leaves the context alone. -/
theorem charged_keep {cost gas : Nat} {ω : Regs} {μ : Memory} {c : AccCtx}
    {body : HostOut AccCtx → HostOut AccCtx} (hc : IsoCtx D0 M0 s t G L gas c)
    (hb : ∀ out, (body out).ctx = out.ctx ∧ (body out).gas = out.gas) :
    IsoCtx D0 M0 s t G L (charged cost gas ω μ c body).gas (charged cost gas ω μ c body).ctx := by
  apply charged_iso hc
  intro hc'
  rw [(hb _).1, (hb _).2]; exact hc'

/-- Close `IsoCtx … (f … c).gas (f … c).ctx` for `bless`, `assign`, `designate`, `yield`, `provide`,
    `query`: every branch leaves the context alone or changes neither the accounts, the next free
    id, the modified set nor the transfers. -/
macro "iso_keep_tac" hc:term : tactic =>
  `(tactic| (
    apply charged_iso $hc
    intro hc'
    dsimp only
    (repeat' split) <;> (try simp only [r7, panic, updX]) <;>
      first
      | exact hc'
      | exact ⟨hc'.1.congr rfl rfl rfl rfl rfl, hc'.2⟩))

theorem dispatch_iso (env : AccEnv) (henv : env.slot = t) (n gas : Nat) (ω : Regs) (μ : Memory)
    (c : AccCtx) (hc : IsoCtx D0 M0 s t G L gas c) (hL : L ≤ (dispatch env n gas ω μ c).gas) :
    IsoCtx D0 M0 s t G L (dispatch env n gas ω μ c).gas (dispatch env n gas ω μ c).ctx := by
  revert hL
  unfold dispatch
  split
  all_goals (try exact new_iso env henv gas ω μ c hc)
  all_goals intro _
  · unfold hostGas; exact charged_keep hc fun _ => ⟨rfl, rfl⟩
  · unfold hostGrowHeap; exact charged_keep hc fun _ => ⟨rfl, rfl⟩
  · unfold hostFetch; exact charged_keep hc fun _ => ⟨writeValue_ctx .., writeValue_gas ..⟩
  · unfold hostLookup; exact charged_keep hc fun _ => ⟨writeValue_ctx .., writeValue_gas ..⟩
  · unfold hostRead; exact charged_keep hc fun _ => ⟨writeValue_ctx .., writeValue_gas ..⟩
  · exact write_iso gas ω μ c hc
  · unfold hostInfo; exact charged_keep hc fun _ => ⟨writeValue_ctx .., writeValue_gas ..⟩
  · unfold bless; iso_keep_tac hc
  · unfold assign; iso_keep_tac hc
  · unfold designate; iso_keep_tac hc
  · unfold checkpoint
    apply charged_iso hc
    intro hc'
    exact ⟨hc'.1, hc'.1⟩
  · exact upgrade_iso gas ω μ c hc
  · exact transfer_iso env gas ω μ c hc
  · exact eject_iso env henv gas ω μ c hc
  · unfold query; iso_keep_tac hc
  · exact solicit_iso env gas ω μ c hc
  · exact forget_iso env gas ω μ c hc
  · unfold yield; iso_keep_tac hc
  · unfold provide; iso_keep_tac hc
  · exact supervisor_iso gas ω μ c hc
  · split
    · exact hc.mono (Nat.zero_le _)
    · exact hc.mono (Nat.sub_le _ _)

/-! ## The whole run -/

/-- The initial implications $I(\mathbf{e}, \mathbf{m}, s)$ satisfy the invariant at gas $G$, with a
    budget that leaves room. -/
theorem init_iso (st : PartialState) (s t G L : Nat) (entropy : List UInt8) (m : Std.ExtTreeSet Nat)
    (hs : ∃ a, st.accounts.get? s = some a)
    (hroom : st.accounts.size + (G - L) / Constants.CgasN + 44 < publicIds) :
    IsoX st.accounts m s t G L (initImplications st s t entropy m) G := by
  obtain ⟨a, ha⟩ := hs
  have hP : publicIds = 4294901504 := rfl
  have := Nat.zero_le ((G - L) / Constants.CgasN)
  have hfr := checkId_fresh st.accounts (Num.decodeLE ((Blake2b.hash256
      ⟨(Codec.nat s ++ entropy ++ Codec.nat t).toArray⟩).toList.take 4) %
      (2 ^ 32 - Constants.Cminpublicindex - 2 ^ 8) + Constants.Cminpublicindex)
    (by omega) (by simp only [Constants.Cminpublicindex]; omega) (by omega)
  obtain ⟨j, -, hres, hnc⟩ := hfr
  refine ⟨rfl, fun k _ => .inl rfl, ⟨a, a, ha, ha, rfl⟩, ?_, ?_, ?_, fun k _ _ => rfl, ?_, ?_, hroom,
    fun k b hb => .inl ⟨b, hb, rfl, rfl⟩⟩
  · simp only [initImplications]; rw [hres]; exact cand_range _ _
  · simp only [initImplications]; rw [hres]; exact hnc
  · refine ⟨[], fun k hk h0 => ?_, by simp⟩
    simp only [initImplications] at hk; rw [hk] at h0; cases h0
  · simp [initImplications, xferSum]
  · intro k hk; exact hk

/-- What a run of $\Psi_A$ ends with: the state, modified set and transfers of implications that
    satisfy the invariant, and a list `l` of every id it added to $\mathbf{d}_0$, each paid for with
    $\mathsf{M}_N$ of the gas it used. -/
def RunOK (D0 : Accounts) (M0 : Std.ExtTreeSet Nat) (s t : Nat) (o : AccOut) : Prop :=
  ∃ x g G L, IsoX D0 M0 s t G L x g ∧ o.state = x.state ∧ o.modified = x.modified ∧
    o.xfers = x.xfers ∧ ∃ l : List Nat,
      (∀ k, o.state.accounts.contains k = true → D0.contains k = false → k ∈ l) ∧
      l.length * Constants.CgasN ≤ o.gasUsed

theorem IsoX.runOK {x : Implications} {g G' L' u : Nat} {o : AccOut}
    (hx : IsoX D0 M0 s t G' L' x g) (hg : G' - u ≤ g) (hu : o.gasUsed = u) (hst : o.state = x.state)
    (hm : o.modified = x.modified) (hxf : o.xfers = x.xfers) : RunOK D0 M0 s t o := by
  refine ⟨x, g, G', L', hx, hst, hm, hxf, ?_⟩
  obtain ⟨l, hl, hlg⟩ := hx.room
  exact ⟨l, fun k hk h0 => hl k (hst ▸ hk) h0, by omega⟩

/-- The run invariant for any budget: with $L$ no more than the gas left at the end, the run keeps
    the invariant. -/
theorem psiARun_iso_core (params : Params) (entropy : List UInt8) (st : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (m : Std.ExtTreeSet Nat) (L : Nat)
    (hs : ∃ a, st.accounts.get? s = some a)
    (hroom : st.accounts.size + (min g (2 ^ 64 - 1) - L) / Constants.CgasN + 44 < publicIds) :
    L ≤ min g (2 ^ 64 - 1) - (psiARun params entropy st t s g inputs m).gasUsed →
      RunOK st.accounts m s t (psiARun params entropy st t s g inputs m) := by
  have hinit := init_iso st s t _ L entropy m hs hroom
  unfold psiARun
  dsimp only
  split
  · exact fun _ => hinit.runOK (u := 0) (by omega) rfl rfl rfl rfl
  · rename_i code _
    split
    · exact fun _ => hinit.runOK (u := 0) (by omega) rfl rfl rfl rfl
    · have hgas : (UInt64.ofNat (min g (2 ^ 64 - 1))).toNat = min g (2 ^ 64 - 1) := by
        exact UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
      have hinv := psiM_ctx_gas_inv code 5 (UInt64.ofNat (min g (2 ^ 64 - 1)))
        ⟨(Codec.nat t ++ Codec.nat s ++ Codec.nat inputs.length).toArray⟩
        (initImplications st s t entropy m, initImplications st s t entropy m)
        (fun gg c => L ≤ gg → IsoCtx st.accounts m s t (min g (2 ^ 64 - 1)) L gg c)
        (accHostFn { params, slot := t, entropy, inputs, code })
        (fun _ _ _ h hh hL => (hh (Nat.le_trans hL h)).mono h)
        (fun h _ g ω μ x hx hL => by
          simp only [accHostFn] at hL ⊢
          generalize hE : ({ params, slot := t, entropy, inputs, code } : AccEnv) = env at hL ⊢
          have hle := JAM.AccHost.dispatch_gas env h g.toNat ω μ x
          have hle' := UInt64.toNat_ofNat_le (n := (AccHost.dispatch env h g.toNat ω μ x).gas)
          have := dispatch_iso env (by rw [← hE]) h g.toNat ω μ x (hx (by omega)) (by omega)
          exact this.mono hle')
        (by rw [hgas]; exact fun _ => ⟨hinit, hinit⟩)
      generalize psiM code 5 _ _ _ _ = r at hinv ⊢
      obtain ⟨u, o, x, y⟩ := r
      rw [hgas] at hinv
      dsimp only at hinv ⊢
      split
      · exact fun hL => (hinv hL).2.runOK (u := u) (by omega) rfl rfl rfl rfl
      · exact fun hL => (hinv hL).2.runOK (u := u) (by omega) rfl rfl rfl rfl
      · split
        · exact fun hL => (hinv hL).1.runOK (u := u) (by omega) rfl rfl rfl rfl
        · exact fun hL => (hinv hL).1.runOK (u := u) (by omega) rfl rfl rfl rfl

theorem psiARun_iso (params : Params) (entropy : List UInt8) (st : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (m : Std.ExtTreeSet Nat)
    (hs : ∃ a, st.accounts.get? s = some a)
    (hroom : st.accounts.size + min g (2 ^ 64 - 1) / Constants.CgasN + 44 < publicIds) :
    RunOK st.accounts m s t (psiARun params entropy st t s g inputs m) :=
  psiARun_iso_core params entropy st t s g inputs m 0 hs (by simpa using hroom) (Nat.zero_le _)

/-- The run invariant when the accounts leave room for the gas the run actually used. -/
theorem psiARun_iso_used (params : Params) (entropy : List UInt8) (st : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (m : Std.ExtTreeSet Nat)
    (hs : ∃ a, st.accounts.get? s = some a)
    (hroom : st.accounts.size + (psiARun params entropy st t s g inputs m).gasUsed / Constants.CgasN +
      44 < publicIds) :
    RunOK st.accounts m s t (psiARun params entropy st t s g inputs m) := by
  apply psiARun_iso_core params entropy st t s g inputs m _ hs _ (Nat.le_refl _)
  have : min g (2 ^ 64 - 1) - (min g (2 ^ 64 - 1) - (psiARun params entropy st t s g inputs m).gasUsed) ≤
      (psiARun params entropy st t s g inputs m).gasUsed := by omega
  have := Nat.div_le_div_right (c := Constants.CgasN) this
  omega

end JAM.Security
