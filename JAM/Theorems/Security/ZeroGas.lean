import JAM.Theorems.Security.Isolation

/-!
# An accumulation with no gas and no inputs changes nothing

$\Delta_*$ (GP v0.8.1 eq. `accpar`) uses the $\Delta_1$ outcome of effective supervisors and
privileged services that may have no work in the round. Such a service runs with no inputs and gas
$g = 0$ (eq. `accone`). Every host call costs gas, so with $g = 0$ none of them changes the
context, and $\Psi_A$ returns $\mathbf{e}$ with nothing modified and no transfers.
-/

namespace JAM.Security

open PVM JAM.AccHost

theorem charged_zero_pos {X : Type} {g : Nat} (hg : 0 < g) (ω : Regs) (μ : Memory) (x : X)
    (body : HostOut X → HostOut X) : charged g 0 ω μ x body = ⟨.oog, 0, ω, μ, x⟩ := by
  unfold charged; simp [hg]

theorem charged_zero_keep {X : Type} (g : Nat) (ω : Regs) (μ : Memory) (x : X)
    (body : HostOut X → HostOut X) (hb : ∀ out, (body out).ctx = out.ctx ∧ (body out).gas = out.gas) :
    (charged g 0 ω μ x body).ctx = x ∧ (charged g 0 ω μ x body).gas = 0 := by
  unfold charged
  split
  · exact ⟨rfl, rfl⟩
  · rw [(hb _).1, (hb _).2]; exact ⟨rfl, Nat.zero_sub _⟩

macro "zero_tac" : tactic =>
  `(tactic| (dsimp only
             rw [charged_zero_pos (by simp only [Constants.CgasBconst, Constants.CgasDconst,
               Constants.CgasT, Constants.CgasAriesconst, Constants.CgasWconst, Constants.CgasA,
               Constants.CgasC, Constants.CgasN, Constants.CgasV, Constants.CgasU, Constants.CgasJ,
               Constants.CgasQ, Constants.CgasS, Constants.CgasF, Constants.CgasTaurus]; omega)]
             exact ⟨rfl, rfl⟩))

/-- Every host call of $\Psi_A$ at gas 0 leaves the context alone and the gas at 0. -/
theorem dispatch_zero (env : AccEnv) (n : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    (dispatch env n 0 ω μ c).ctx = c ∧ (dispatch env n 0 ω μ c).gas = 0 := by
  unfold dispatch
  split
  · unfold hostGas; exact charged_zero_keep _ _ _ _ _ fun _ => ⟨rfl, rfl⟩
  · unfold hostGrowHeap; exact charged_zero_keep _ _ _ _ _ fun _ => ⟨rfl, rfl⟩
  · unfold hostFetch; exact charged_zero_keep _ _ _ _ _ fun _ => ⟨writeValue_ctx .., writeValue_gas ..⟩
  · unfold hostLookup; exact charged_zero_keep _ _ _ _ _ fun _ => ⟨writeValue_ctx .., writeValue_gas ..⟩
  · unfold hostRead; exact charged_zero_keep _ _ _ _ _ fun _ => ⟨writeValue_ctx .., writeValue_gas ..⟩
  · unfold write; zero_tac
  · unfold hostInfo; exact charged_zero_keep _ _ _ _ _ fun _ => ⟨writeValue_ctx .., writeValue_gas ..⟩
  · unfold bless; zero_tac
  · unfold assign; zero_tac
  · unfold designate; zero_tac
  · unfold checkpoint; zero_tac
  · unfold new; zero_tac
  · unfold upgrade; zero_tac
  · unfold transfer; zero_tac
  · unfold eject; zero_tac
  · unfold query; zero_tac
  · unfold solicit; zero_tac
  · unfold forget; zero_tac
  · unfold yield; zero_tac
  · unfold provide; zero_tac
  · unfold supervisor; zero_tac
  · simp [Constants.Cgasunknown]

/-- What a run that changes nothing returns: the starting state $\mathbf{e}'$, the starting modified
    set, no transfers and no provisions. -/
def Idle (st : PartialState) (m : Std.ExtTreeSet Nat) (o : AccOut) : Prop :=
  o.state = st ∧ o.modified = m ∧ o.xfers = [] ∧ o.provisions = ∅

theorem psiARun_zero (params : Params) (entropy : List UInt8) (st : PartialState) (t s : Nat)
    (inputs : List AccumulateInput) (m : Std.ExtTreeSet Nat) :
    Idle st m (psiARun params entropy st t s 0 inputs m) := by
  unfold psiARun
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · rename_i code _
    split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · have hinv := psiM_ctx_gas_inv code 5 (UInt64.ofNat (min 0 (2 ^ 64 - 1)))
        ⟨(Codec.nat t ++ Codec.nat s ++ Codec.nat inputs.length).toArray⟩
        (initImplications st s t entropy m, initImplications st s t entropy m)
        (fun g c => g = 0 ∧ c = (initImplications st s t entropy m, initImplications st s t entropy m))
        (accHostFn { params, slot := t, entropy, inputs, code })
        (fun _ _ _ h hh => ⟨by omega, hh.2⟩)
        (fun h _ g ω μ x hx => by
          simp only [accHostFn]
          have hz := dispatch_zero { params, slot := t, entropy, inputs, code } h ω μ x
          rw [hx.1, hz.1, hz.2]
          exact ⟨rfl, hx.2⟩)
        ⟨rfl, rfl⟩
      generalize psiM code 5 _ _ _ _ = r at hinv ⊢
      obtain ⟨u, o, x, y⟩ := r
      dsimp only at hinv ⊢
      obtain ⟨-, hc⟩ := hinv
      cases hc
      split
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl⟩

theorem insert_get?_self {d : Accounts} {s : Nat} {a : ServiceAccount} (h : d.get? s = some a) :
    d.insert s a = d := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, get?_insert]
  by_cases hk : s = k
  · subst hk; simp only [↓reduceIte]; exact h.symm
  · simp [hk]

/-- **An accumulation with no gas and no inputs changes nothing** (GP v0.8.1 eq. `accinvocation`):
    $\Psi_A(\mathbf{e}, t, s, 0, [])$ returns $\mathbf{e}$, nothing modified, no transfers and no
    provisions. -/
theorem psiA_zero (params : Params) (entropy : List UInt8) (e : PartialState) (t s : Nat) :
    Idle e ∅ (psiA params entropy e t s 0 []) := by
  cases hs : e.accounts.get? s with
  | none => unfold psiA; rw [hs]; exact ⟨rfl, rfl, rfl, rfl⟩
  | some a =>
    unfold psiA
    rw [hs]
    show Idle e ∅ (psiARun params entropy { e with accounts := e.accounts.insert s a } t s 0 [] ∅)
    rw [insert_get?_self hs]
    exact psiARun_zero params entropy e t s [] ∅

end JAM.Security
