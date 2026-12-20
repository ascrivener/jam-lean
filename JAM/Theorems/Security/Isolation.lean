import JAM.Theorems.Confinement
import JAM.Theorems.Security.RunInv

/-!
# Service isolation (security theorems, tier 1)

Which parts of the accumulation state one service's accumulation can change (GP v0.8.1 §12,
Appendix B.7). These hold for every crypto parameter: they are properties of the state
transition alone.

* `psiA_privileges`: the privileged services $m$, $v$, $r$, $\mathbf{a}$, the always-accumulate map
  $\mathbf{z}$, the staging set $\mathbf{i}$ and the authorizer queue $\mathbf{q}$ change in a run of
  $\Psi_A$ for $s$ only if $s$ is the manager or holds the role in question at the start.
-/

namespace JAM.Security

open PVM

/-! ## Privileges -/

/-- The privileges of `st`, compared with those of $\mathbf{e}$, for a run of service $s$ with $C$
    cores. The first clauses are what `psiA_privileges` states; the role-holder clauses (`s` holds a
    role in `st` only if it held it in $\mathbf{e}$ or is the manager there) are what keeps them
    true from one host call to the next. -/
def PrivInv (e : PartialState) (s C : Nat) (st : PartialState) : Prop :=
  (st.manager ≠ e.manager ∨ st.alwaysAcc ≠ e.alwaysAcc → s = e.manager) ∧
  (st.delegator ≠ e.delegator → s = e.manager ∨ s = e.delegator) ∧
  (st.registrar ≠ e.registrar → s = e.manager ∨ s = e.registrar) ∧
  (st.staging ≠ e.staging → s = e.manager ∨ s = e.delegator) ∧
  (∀ c, c < C → st.assigners.getD c 0 ≠ e.assigners.getD c 0 ∨
      st.authQueue.getD c [] ≠ e.authQueue.getD c [] → s = e.manager ∨ s = e.assigners.getD c 0) ∧
  (st.manager = s → e.manager = s) ∧
  (st.delegator = s → s = e.manager ∨ s = e.delegator) ∧
  (st.registrar = s → s = e.manager ∨ s = e.registrar) ∧
  (∀ c, c < C → st.assigners.getD c 0 = s → s = e.manager ∨ s = e.assigners.getD c 0)

theorem PrivInv.refl (e : PartialState) (s C : Nat) : PrivInv e s C e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all

/-- A state with the same privileges, staging set and queue as one satisfying `PrivInv`. -/
theorem PrivInv.congr {e st st' : PartialState} {s C : Nat} (h : PrivInv e s C st)
    (h1 : st'.manager = st.manager) (h2 : st'.alwaysAcc = st.alwaysAcc)
    (h3 : st'.delegator = st.delegator) (h4 : st'.registrar = st.registrar)
    (h5 : st'.staging = st.staging) (h6 : st'.assigners = st.assigners)
    (h7 : st'.authQueue = st.authQueue) : PrivInv e s C st' := by
  unfold PrivInv at h ⊢; rw [h1, h2, h3, h4, h5, h6, h7]; exact h

/-- Both dimensions of the context belong to $s$ and satisfy `PrivInv`. -/
def PrivCtx (e : PartialState) (s C : Nat) (c : AccCtx) : Prop :=
  c.1.id = s ∧ PrivInv e s C c.1.state ∧ c.2.id = s ∧ PrivInv e s C c.2.state

theorem PrivInv.accounts {e st : PartialState} {s C : Nat} (h : PrivInv e s C st) (d : Accounts) :
    PrivInv e s C { st with accounts := d } := h.congr rfl rfl rfl rfl rfl rfl rfl

namespace AccHost
open JAM.AccHost

variable {e : PartialState} {s C : Nat}

/-- Close `PrivCtx e s C (f … c).ctx` for a host function whose every branch leaves the context
    alone, writes registers, or changes only the accounts of $x$. -/
macro "priv_tac" hc:term : tactic =>
  `(tactic| (
    apply charged_ctx _ _ _ _ _ _ _ $hc
    dsimp only
    (repeat' split) <;> (try simp only [r7, panic, updX, putAcct] at *) <;>
      first | exact $hc | exact ⟨($hc).1, ($hc).2.1.accounts _, ($hc).2.2⟩))

theorem write_priv (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (hc : PrivCtx e s C c) :
    PrivCtx e s C (write gas ω μ c).ctx := by unfold write; priv_tac hc

theorem upgrade_priv (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (hc : PrivCtx e s C c) :
    PrivCtx e s C (upgrade gas ω μ c).ctx := by unfold upgrade; priv_tac hc

theorem query_priv (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (hc : PrivCtx e s C c) :
    PrivCtx e s C (query gas ω μ c).ctx := by unfold query; priv_tac hc

theorem solicit_priv (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hc : PrivCtx e s C c) : PrivCtx e s C (solicit env gas ω μ c).ctx := by
  unfold solicit; priv_tac hc

theorem forget_priv (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hc : PrivCtx e s C c) : PrivCtx e s C (forget env gas ω μ c).ctx := by
  unfold forget; priv_tac hc

theorem supervisor_priv (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (hc : PrivCtx e s C c) :
    PrivCtx e s C (supervisor gas ω μ c).ctx := by unfold supervisor; priv_tac hc

theorem new_priv (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hc : PrivCtx e s C c) : PrivCtx e s C (new env gas ω μ c).ctx := by
  unfold new; priv_tac hc

theorem eject_priv (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hc : PrivCtx e s C c) : PrivCtx e s C (eject env gas ω μ c).ctx := by
  unfold eject; priv_tac hc

theorem transfer_priv (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hc : PrivCtx e s C c) : PrivCtx e s C (transfer env gas ω μ c).ctx := by
  unfold transfer; priv_tac hc

theorem yield_priv (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (hc : PrivCtx e s C c) :
    PrivCtx e s C (yield gas ω μ c).ctx := by
  unfold yield; priv_tac hc

theorem provide_priv (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (hc : PrivCtx e s C c) :
    PrivCtx e s C (provide gas ω μ c).ctx := by
  unfold provide; priv_tac hc

theorem checkpoint_priv (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (hc : PrivCtx e s C c) :
    PrivCtx e s C (checkpoint gas ω μ c).ctx := by
  unfold checkpoint
  apply charged_ctx _ _ _ _ _ _ _ hc
  exact ⟨hc.1, hc.2.1, hc.1, hc.2.1⟩

theorem designate_priv (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hc : PrivCtx e s C c) : PrivCtx e s C (designate env gas ω μ c).ctx := by
  unfold designate
  apply charged_ctx _ _ _ _ _ _ _ hc
  dsimp only
  split
  · exact hc
  · split
    · exact hc
    · rename_i hcond
      obtain ⟨hid, hp, hid2, hp2⟩ := hc
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
        Bool.not_eq_false] at hcond
      have hdel : c.1.state.delegator = s := by
        have := hcond.2; simp only [ne_eq, Decidable.not_not] at this; rw [← this, hid]
      obtain ⟨g1, g2, g3, -, g5, g6, g7, g8, g9⟩ := hp
      refine ⟨hid, ⟨g1, g2, g3, fun _ => g7 hdel, g5, g6, g7, g8, g9⟩, hid2, hp2⟩

theorem getD_set_ne {α : Type} (l : List α) {i j : Nat} (v d : α) (h : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem assign_priv (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hc : PrivCtx e s C c) :
    PrivCtx e s C (assign env gas ω μ c).ctx := by
  unfold assign
  apply charged_ctx _ _ _ _ _ _ _ hc
  dsimp only
  split
  · exact hc
  · split
    · exact hc
    · split
      · exact hc
      · split
        · exact hc
        · rename_i _ q _ _ hholder _
          simp only [ne_eq, Decidable.not_not] at hholder
          simp only [r7, updX]
          obtain ⟨hid, hp, hid2, hp2⟩ := hc
          have hcore : c.1.state.assigners.getD (reg ω 7) 0 = s := by rw [← hholder, hid]
          obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hp
          refine ⟨hid, ⟨g1, g2, g3, g4, fun c' hc' hch => ?_, g6, g7, g8, fun c' hc' hca => ?_⟩, hid2, hp2⟩
          · by_cases hcc : reg ω 7 = c'
            · subst hcc; exact g9 _ hc' hcore
            · simp only [getD_set_ne _ _ _ hcc] at hch
              exact g5 c' hc' hch
          · by_cases hcc : reg ω 7 = c'
            · subst hcc; exact g9 _ hc' hcore
            · simp only [getD_set_ne _ _ _ hcc] at hca
              exact g9 c' hc' hca

theorem allowed_of {A B : Bool} (h : ¬ ((!A || B) = true)) : A = true := by
  cases A <;> simp_all

/-- The privileges `bless` commits when its permission check passes. -/
theorem bless_ok_inv {x : Implications} (hid : x.id = s) (hp : PrivInv e s C x.state)
    (m' v' r' : Nat) (as : List Nat) (z : Std.ExtTreeMap Nat Nat)
    (hall : (x.id == x.state.manager ||
      (m' == x.state.manager &&
        (List.range C).all (fun i => as.getD i 0 == x.state.assigners.getD i 0 ||
          x.id == x.state.assigners.getD i 0) &&
        (v' == x.state.delegator || x.id == x.state.delegator) &&
        (r' == x.state.registrar || x.id == x.state.registrar) && z == x.state.alwaysAcc)) = true) :
    PrivInv e s C { x.state with manager := m', assigners := as, delegator := v', registrar := r',
                                 alwaysAcc := z } := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hall
  rcases hall with hm | ⟨⟨⟨⟨hm, ha⟩, hv⟩, hr⟩, hz⟩
  · -- the manager may set anything
    have hme : e.manager = s := g6 (by rw [← hm, hid])
    refine ⟨fun _ => hme.symm, fun _ => .inl hme.symm, fun _ => .inl hme.symm,
      fun _ => .inl hme.symm, fun _ _ _ => .inl hme.symm, fun _ => hme, fun _ => .inl hme.symm,
      fun _ => .inl hme.symm, fun _ _ _ => .inl hme.symm⟩
  · rw [hid] at ha hv hr
    refine ⟨?_, ?_, ?_, g4, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact g1 (by simpa [hm, hz] using h)
    · intro h
      rcases hv with hv | hv
      · exact g2 (by simpa [hv] using h)
      · exact g7 hv.symm
    · intro h
      rcases hr with hr | hr
      · exact g3 (by simpa [hr] using h)
      · exact g8 hr.symm
    · intro c' hc' h
      rcases ha c' hc' with hac | hac
      · have h' : as.getD c' 0 ≠ e.assigners.getD c' 0 ∨
            x.state.authQueue.getD c' [] ≠ e.authQueue.getD c' [] := h
        rw [hac] at h'; exact g5 c' hc' h'
      · exact g9 c' hc' hac.symm
    · intro h; exact g6 (by simpa [hm] using h)
    · intro h
      rcases hv with hv | hv
      · exact g7 (by simpa [hv] using h)
      · exact g7 hv.symm
    · intro h
      rcases hr with hr | hr
      · exact g8 (by simpa [hr] using h)
      · exact g8 hr.symm
    · intro c' hc' h
      rcases ha c' hc' with hac | hac
      · have h' : as.getD c' 0 = s := h
        rw [hac] at h'; exact g9 c' hc' h'
      · exact g9 c' hc' hac.symm

theorem bless_priv (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hC : env.params.coreCount = C) (hc : PrivCtx e s C c) :
    PrivCtx e s C (bless env gas ω μ c).ctx := by
  unfold bless
  apply charged_ctx _ _ _ _ _ _ _ hc
  dsimp only
  subst hC
  (repeat' split) <;> (try simp only [r7, updX, panic]) <;>
    first
    | exact hc
    | exact ⟨hc.1, bless_ok_inv hc.1 hc.2.1 _ _ _ _ _ (allowed_of ‹_›), hc.2.2⟩

/-- Every accumulate host call keeps `PrivCtx`. -/
theorem dispatch_priv (env : AccEnv) (hC : env.params.coreCount = C) (n gas : Nat) (ω : Regs)
    (μ : Memory) (c : AccCtx) (hc : PrivCtx e s C c) :
    PrivCtx e s C (dispatch env n gas ω μ c).ctx := by
  unfold dispatch
  split
  · exact charged_ctx _ _ _ _ _ _ _ hc hc
  · unfold hostGrowHeap; exact charged_ctx _ _ _ _ _ _ _ hc hc
  · exact charged_ctx _ _ _ _ _ _ _ hc (by rw [writeValue_ctx]; exact hc)
  · exact charged_ctx _ _ _ _ _ _ _ hc (by rw [writeValue_ctx]; exact hc)
  · exact charged_ctx _ _ _ _ _ _ _ hc (by rw [writeValue_ctx]; exact hc)
  · exact write_priv gas ω μ c hc
  · exact charged_ctx _ _ _ _ _ _ _ hc (by rw [writeValue_ctx]; exact hc)
  · exact bless_priv env gas ω μ c hC hc
  · exact assign_priv env gas ω μ c hc
  · exact designate_priv env gas ω μ c hc
  · exact checkpoint_priv gas ω μ c hc
  · exact new_priv env gas ω μ c hc
  · exact upgrade_priv gas ω μ c hc
  · exact transfer_priv env gas ω μ c hc
  · exact eject_priv env gas ω μ c hc
  · exact query_priv gas ω μ c hc
  · exact solicit_priv env gas ω μ c hc
  · exact forget_priv env gas ω μ c hc
  · exact yield_priv gas ω μ c hc
  · exact provide_priv gas ω μ c hc
  · exact supervisor_priv gas ω μ c hc
  · split <;> exact hc

end AccHost

/-- `psiARun` keeps `PrivInv` from its starting state. -/
theorem psiARun_priv (params : Params) (entropy : List UInt8) (e st : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (m : Std.ExtTreeSet Nat)
    (hst : PrivInv e s params.coreCount st) :
    PrivInv e s params.coreCount (psiARun params entropy st t s g inputs m).state := by
  unfold psiARun
  dsimp only
  split
  · exact hst
  · rename_i code _
    split
    · exact hst
    · have init : PrivCtx e s params.coreCount
          (initImplications st s t entropy m, initImplications st s t entropy m) :=
        ⟨rfl, hst, rfl, hst⟩
      have hinv := psiM_ctx_inv code 5 (UInt64.ofNat (min g (2 ^ 64 - 1)))
        ⟨(Codec.nat t ++ Codec.nat s ++ Codec.nat inputs.length).toArray⟩ _
        (PrivCtx e s params.coreCount) (accHostFn { params, slot := t, entropy, inputs, code })
        (fun h _ g ω μ x hx => by
          simp only [accHostFn]
          exact AccHost.dispatch_priv _ rfl h _ ω μ x hx) init
      generalize psiM code 5 _ _ _ _ = r at hinv ⊢
      obtain ⟨u, o, x, y⟩ := r
      dsimp only at hinv ⊢
      split
      · exact hinv.2.2.2
      · exact hinv.2.2.2
      · split
        · exact hinv.2.1
        · exact hinv.2.1

/-- **Privileges** (GP v0.8.1 Appendix B.7, $\Omega_B$, $\Omega_A$, $\Omega_D$). In one accumulation of
    service $s$ ($\Psi_A$), from partial state $\mathbf{e}$ with $C$ cores:
    * the manager $m$ and the always-accumulate map $\mathbf{z}$ change only if $s$ is the manager;
    * the delegator $v$ and the registrar $r$ change only if $s$ is the manager or holds that role;
    * the staging set $\mathbf{i}$ changes only if $s$ is the manager or the delegator;
    * core $c$'s assigner and authorizer queue change only if $s$ is the manager or $c$'s assigner.
    All roles are those of $\mathbf{e}$. The manager appears in each because it may `bless` itself
    into any role during the run and then use it. -/
theorem psiA_privileges (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) :
    let o := (psiA params entropy e t s g inputs).state
    (o.manager ≠ e.manager ∨ o.alwaysAcc ≠ e.alwaysAcc → s = e.manager) ∧
    (o.delegator ≠ e.delegator → s = e.manager ∨ s = e.delegator) ∧
    (o.registrar ≠ e.registrar → s = e.manager ∨ s = e.registrar) ∧
    (o.staging ≠ e.staging → s = e.manager ∨ s = e.delegator) ∧
    (∀ c, c < params.coreCount →
      o.assigners.getD c 0 ≠ e.assigners.getD c 0 ∨ o.authQueue.getD c [] ≠ e.authQueue.getD c [] →
        s = e.manager ∨ s = e.assigners.getD c 0) := by
  suffices h : PrivInv e s params.coreCount (psiA params entropy e t s g inputs).state by
    obtain ⟨g1, g2, g3, g4, g5, -⟩ := h
    exact ⟨g1, g2, g3, g4, g5⟩
  unfold psiA
  split
  · exact PrivInv.refl e s _
  · exact psiARun_priv params entropy e _ t s g inputs _ ((PrivInv.refl e s _).accounts _)

/-! ## Accounts -/

/-- **IdRoom**, the one hypothesis of the account theorems: the accounts $\mathbf{d}$ and the gas
    $g$ leave room in the public id range for every `new` the run can make,
    $|\mathbf{d}| + \lfloor g / \mathsf{M}_N \rfloor + 44 < 2^{32} - 2^8 - \mathsf{S}$. It excludes exactly
    the case the paper leaves undefined, GP gap v0.8.1-A77 (`docs/upstream-candidates.md`: with the
    public id range full, $\text{check}$ does not terminate and the model's `new` overwrites an
    account). It is decidable from the inputs. -/
def IdRoom (n g : Nat) : Prop := n + g / Constants.CgasN + 44 < publicIds

instance (n g : Nat) : Decidable (IdRoom n g) := inferInstanceAs (Decidable (_ < _))

/-- The total amount of the deferred transfers among the inputs of $\Psi_A$. -/
def inSum (inputs : List AccumulateInput) : Nat :=
  xferSum (inputs.filterMap fun | .transfer x => some x | _ => none)

/-- Replacing an account by one with the same creation slot and supervisor fields keeps every
    effective supervisor (GP v0.8.1 eq. `effectivesupervisor`). -/
theorem effectiveSupervisor_congr {d : Accounts} {s : Nat} {a a' : ServiceAccount}
    (ha : d.get? s = some a) (hc : a'.created = a.created) (hsu : a'.supervisor = a.supervisor)
    (hsc : a'.supervisorCreated = a.supervisorCreated) (k : Nat) :
    effectiveSupervisor (d.insert s a') k = effectiveSupervisor d k := by
  have h1 : ∀ u, (d.insert s a').get? u = if s = u then some a' else d.get? u :=
    fun u => get?_insert _ _ _ _
  unfold effectiveSupervisor
  rw [h1 k]
  by_cases hk : s = k
  · subst hk
    simp only [↓reduceIte, ha]
    rw [hsu, hsc, h1]
    by_cases hu : s = a.supervisor
    · rw [← hu]; simp only [↓reduceIte, ha, hc]
    · simp only [hu, ↓reduceIte]
  · simp only [hk, ↓reduceIte]
    cases d.get? k with
    | none => rfl
    | some b =>
      dsimp only
      rw [h1]
      by_cases hu : s = b.supervisor
      · rw [← hu]; simp only [↓reduceIte, ha, hc]
      · simp only [hu, ↓reduceIte]

theorem sum_filter_split (xs : List DeferredTransfer) :
    ((xs.filter (!·.destSupervisor)).map (·.amount)).sum +
      ((xs.filter (·.destSupervisor)).map (·.amount)).sum = xferSum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold xferSum at *
    cases hx : x.destSupervisor <;> simp [hx] <;> omega

/-- $\Psi_A$ for a service $s$ with an account: credit the incoming transfers to $s$'s account (same
    creation slot and supervisor fields, funds up by `inSum inputs`), then run. If the modified set
    the run starts with does not contain $s$, no transfer came in and the account is unchanged. -/
theorem psiA_some {params : Params} {entropy : List UInt8} {e : PartialState} {t s g : Nat}
    {inputs : List AccumulateInput} {a : ServiceAccount} (ha : e.accounts.get? s = some a) :
    ∃ a' m, psiA params entropy e t s g inputs =
        psiARun params entropy { e with accounts := e.accounts.insert s a' } t s g inputs m ∧
      a'.created = a.created ∧ a'.supervisor = a.supervisor ∧
      a'.supervisorCreated = a.supervisorCreated ∧ a'.parent = a.parent ∧
      a'.funds = a.funds + inSum inputs ∧ (m.contains s = false → a' = a) := by
  unfold psiA
  rw [ha]
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · have h := sum_filter_split (inputs.filterMap fun | .transfer x => some x | _ => none)
    show a.balance + ((List.filter (!·.destSupervisor)
        (inputs.filterMap fun | .transfer x => some x | _ => none)).map (·.amount)).sum +
      (a.supervisorBalance + ((List.filter (·.destSupervisor)
        (inputs.filterMap fun | .transfer x => some x | _ => none)).map (·.amount)).sum) =
      a.balance + a.supervisorBalance + inSum inputs
    unfold inSum
    omega
  · intro hm
    split at hm
    · rename_i hxs
      rw [List.isEmpty_iff] at hxs
      rw [hxs]
      simp
    · simp at hm

/-- Room in the public id range for one run of $\Psi_A$ with gas limit $g$ that used $u$: `IdRoom`
    for its gas limit, or for the gas it used. -/
def RunRoom (n g u : Nat) : Prop := IdRoom n (min g (2 ^ 64 - 1)) ∨ IdRoom n u

theorem psiA_runOK {params : Params} {entropy : List UInt8} {e : PartialState} {t s g : Nat}
    {inputs : List AccumulateInput} {a a' : ServiceAccount} {m : Std.ExtTreeSet Nat}
    (ha : e.accounts.get? s = some a)
    (heq : psiA params entropy e t s g inputs =
      psiARun params entropy { e with accounts := e.accounts.insert s a' } t s g inputs m)
    (hroom : RunRoom e.accounts.size g (psiA params entropy e t s g inputs).gasUsed) :
    RunOK (e.accounts.insert s a') m s t (psiA params entropy e t s g inputs) := by
  have hsz : (e.accounts.insert s a').size = e.accounts.size := size_insert_of_contains _ (contains_of_get? ha)
  rw [heq] at hroom ⊢
  rcases hroom with h | h
  · exact psiARun_iso params entropy { e with accounts := e.accounts.insert s a' } t s g inputs m
      ⟨a', get?_insert_same _ _ _⟩ (by dsimp only; rw [hsz]; exact h)
  · exact psiARun_iso_used params entropy { e with accounts := e.accounts.insert s a' } t s g inputs m
      ⟨a', get?_insert_same _ _ _⟩ (by dsimp only; rw [hsz]; exact h)

/-- `psiA_isolation` with room for the gas limit or for the gas used (`RunRoom`). -/
theorem psiA_isolation_room (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput)
    (hroom : RunRoom e.accounts.size g (psiA params entropy e t s g inputs).gasUsed)
    (k : Nat) (hk : ¬ Supervises e.accounts s k) :
    let o := (psiA params entropy e t s g inputs).state
    o.accounts.get? k = e.accounts.get? k ∨
      (e.accounts.get? k = none ∧ ∃ a, o.accounts.get? k = some a ∧ a.created = t ∧ a.parent = s) := by
  intro o
  cases hs : e.accounts.get? s with
  | none =>
    left
    simp only [o]; unfold psiA; rw [hs]
  | some a =>
    obtain ⟨a', m, heq, hc, hsu, hsc, -, -, -⟩ := psiA_some (params := params) (entropy := entropy)
      (t := t) (g := g) (inputs := inputs) hs
    have hks : k ≠ s := fun h => hk (.inl h)
    have hsup : ¬ Supervises (e.accounts.insert s a') s k := by
      unfold Supervises at *; rw [effectiveSupervisor_congr hs hc hsu hsc]; exact hk
    obtain ⟨x, g', G', L', hx, hst, -, -, -⟩ := psiA_runOK hs heq hroom
    have hget : (e.accounts.insert s a').get? k = e.accounts.get? k := get?_insert_ne _ _ hks
    simp only [o, hst]
    rcases hx.outside k hsup with h | ⟨h0, h1⟩
    · left; rw [h]; exact hget
    · right; rw [← hget]; exact ⟨h0, h1⟩

/-- **Isolation of one accumulation** (GP v0.8.1 §12, eq. `accinvocation`, Appendix B.7). In one
    accumulation of service $s$ ($\Psi_A$) from partial state $\mathbf{e}$ in timeslot $t$, an
    account $k$ that is not $s$ and whose effective supervisor in $\mathbf{e}$ is not $s$ is unchanged
    (kept, or still absent), except that an id with no account in $\mathbf{e}$ may now hold a new
    account created by $s$ in slot $t$. Transfers $s$ makes to $k$ are deferred: they reach $k$ in
    $k$'s own accumulation.

    Hypothesis: `IdRoom` (excludes GP gap v0.8.1-A77; see its docstring). -/
theorem psiA_isolation (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (hroom : IdRoom e.accounts.size (min g (2 ^ 64 - 1)))
    (k : Nat) (hk : ¬ Supervises e.accounts s k) :
    let o := (psiA params entropy e t s g inputs).state
    o.accounts.get? k = e.accounts.get? k ∨
      (e.accounts.get? k = none ∧ ∃ a, o.accounts.get? k = some a ∧ a.created = t ∧ a.parent = s) :=
  psiA_isolation_room params entropy e t s g inputs (.inl hroom) k hk

/-- `psiA_modified_sound` with room for the gas limit or for the gas used (`RunRoom`). -/
theorem psiA_modified_sound_room (params : Params) (entropy : List UInt8) (e : PartialState)
    (t s g : Nat) (inputs : List AccumulateInput)
    (hroom : RunRoom e.accounts.size g (psiA params entropy e t s g inputs).gasUsed)
    (k : Nat) (hk : e.accounts.contains k = true)
    (hm : (psiA params entropy e t s g inputs).modified.contains k = false) :
    (psiA params entropy e t s g inputs).state.accounts.get? k = e.accounts.get? k := by
  cases hs : e.accounts.get? s with
  | none =>
    unfold psiA; rw [hs]
  | some a =>
    obtain ⟨a', m, heq, hc, hsu, hsc, -, -, hma⟩ := psiA_some (params := params) (entropy := entropy)
      (t := t) (g := g) (inputs := inputs) hs
    obtain ⟨x, g', G', L', hx, hst, hmod, -, -⟩ := psiA_runOK hs heq hroom
    rw [heq] at hm hst hmod ⊢
    rw [hst]
    rw [hmod] at hm
    have hk' : (e.accounts.insert s a').contains k = true := by
      rw [Std.ExtTreeMap.contains_insert]; simp [hk]
    have := hx.modified k hk' hm
    rw [this]
    by_cases hks : k = s
    · subst hks
      have hms : m.contains k = false := by
        cases h : m.contains k
        · rfl
        · rw [hx.keep k h] at hm; cases hm
      rw [hma hms, get?_insert_same, hs]
    · exact get?_insert_ne _ _ hks

/-- **The modified set is sound** (GP v0.8.1 eq. `accinvocation`, $x_\mathbf{w}$). Every account of
    $\mathbf{e}$ that one accumulation of $s$ changed or removed is in the modified set it returns.
    (The parallel accumulation $\Delta_*$ relies on this when it merges the runs' accounts.)

    Hypothesis: `IdRoom` (excludes GP gap v0.8.1-A77). -/
theorem psiA_modified_sound (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (hroom : IdRoom e.accounts.size (min g (2 ^ 64 - 1)))
    (k : Nat) (hk : e.accounts.contains k = true)
    (hm : (psiA params entropy e t s g inputs).modified.contains k = false) :
    (psiA params entropy e t s g inputs).state.accounts.get? k = e.accounts.get? k :=
  psiA_modified_sound_room params entropy e t s g inputs (.inl hroom) k hk hm

end JAM.Security
