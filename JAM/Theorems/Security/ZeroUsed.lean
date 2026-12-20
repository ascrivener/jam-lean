import JAM.Theorems.Security.ZeroGas
import JAM.Theorems.HostGas

/-!
# An accumulation with no inputs that uses no gas changes nothing

Every host call of $\Psi_A$ costs gas (GP v0.8.1 Appendix B.7): one that runs leaves less gas than
it found, and one that finds too little ends the run without changing the context. So a run that
reports no gas used made no host call that changed anything, and $\Psi_A$ with no inputs returns
$\mathbf{e}$ with nothing modified and no transfers. The block's statistics (eq. 12.29) leave out
exactly such services.
-/

namespace JAM.Security

open PVM JAM.AccHost

theorem charged_ctx_of_gas {X : Type} {g gas : Nat} (hg : 0 < g) (ω : Regs) (μ : Memory) (x : X)
    (body : HostOut X → HostOut X) (hb : ∀ o, (body o).gas = o.gas) :
    (charged g gas ω μ x body).gas = gas → (charged g gas ω μ x body).ctx = x := by
  unfold charged
  split
  · exact fun _ => rfl
  · rw [hb]; dsimp only; omega

theorem charged_ctx_keep {X : Type} {g gas : Nat} (ω : Regs) (μ : Memory) (x : X)
    (body : HostOut X → HostOut X) (hb : ∀ o, (body o).ctx = o.ctx) :
    (charged g gas ω μ x body).ctx = x := by
  unfold charged
  split
  · rfl
  · rw [hb]

macro "used_tac" : tactic =>
  `(tactic| (dsimp only
             refine charged_ctx_of_gas ?pos _ _ _ _ ?body
             case body => gas_body
             case pos => simp only [Constants.CgasBconst, Constants.CgasDconst,
               Constants.CgasT, Constants.CgasAriesconst, Constants.CgasWconst, Constants.CgasA,
               Constants.CgasC, Constants.CgasN, Constants.CgasV, Constants.CgasU, Constants.CgasJ,
               Constants.CgasQ, Constants.CgasS, Constants.CgasF, Constants.CgasTaurus]; omega))

/-- A host call of $\Psi_A$ that leaves the gas as it found it leaves the context alone. -/
theorem dispatch_ctx_of_gas (env : AccEnv) (n gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    (dispatch env n gas ω μ c).gas = gas → (dispatch env n gas ω μ c).ctx = c := by
  unfold dispatch
  split
  · unfold hostGas; exact fun _ => charged_ctx_keep _ _ _ _ fun _ => rfl
  · unfold hostGrowHeap; exact fun _ => charged_ctx_keep _ _ _ _ fun _ => rfl
  · unfold hostFetch; exact fun _ => charged_ctx_keep _ _ _ _ fun _ => writeValue_ctx ..
  · unfold hostLookup; exact fun _ => charged_ctx_keep _ _ _ _ fun _ => writeValue_ctx ..
  · unfold hostRead; exact fun _ => charged_ctx_keep _ _ _ _ fun _ => writeValue_ctx ..
  · unfold write; used_tac
  · unfold hostInfo; exact fun _ => charged_ctx_keep _ _ _ _ fun _ => writeValue_ctx ..
  · unfold bless; used_tac
  · unfold assign; used_tac
  · unfold designate; used_tac
  · unfold checkpoint; used_tac
  · unfold new; used_tac
  · unfold upgrade; used_tac
  · unfold transfer; used_tac
  · unfold eject; used_tac
  · unfold query; used_tac
  · unfold solicit; used_tac
  · unfold forget; used_tac
  · unfold yield; used_tac
  · unfold provide; used_tac
  · unfold supervisor; used_tac
  · split <;> exact fun _ => rfl

theorem psiARun_unused (params : Params) (entropy : List UInt8) (st : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (m : Std.ExtTreeSet Nat) :
    (psiARun params entropy st t s g inputs m).gasUsed = 0 →
      Idle st m (psiARun params entropy st t s g inputs m) := by
  unfold psiARun
  dsimp only
  split
  · exact fun _ => ⟨rfl, rfl, rfl, rfl⟩
  · rename_i code _
    split
    · exact fun _ => ⟨rfl, rfl, rfl, rfl⟩
    · have hgas : (UInt64.ofNat (min g (2 ^ 64 - 1))).toNat = min g (2 ^ 64 - 1) := by
        exact UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
      have hinv := psiM_ctx_gas_inv code 5 (UInt64.ofNat (min g (2 ^ 64 - 1)))
        ⟨(Codec.nat t ++ Codec.nat s ++ Codec.nat inputs.length).toArray⟩
        (initImplications st s t entropy m, initImplications st s t entropy m)
        (fun gg c => gg ≤ min g (2 ^ 64 - 1) ∧ (gg = min g (2 ^ 64 - 1) →
          c = (initImplications st s t entropy m, initImplications st s t entropy m)))
        (accHostFn { params, slot := t, entropy, inputs, code })
        (fun _ _ _ h hh => ⟨by omega, fun he => hh.2 (by omega)⟩)
        (fun h _ g' ω μ x hx => by
          simp only [accHostFn]
          generalize hE : ({ params, slot := t, entropy, inputs, code } : AccEnv) = env
          have hle := JAM.AccHost.dispatch_gas env h g'.toNat ω μ x
          have hle' := UInt64.toNat_ofNat_le (n := (dispatch env h g'.toNat ω μ x).gas)
          refine ⟨by omega, fun he => ?_⟩
          have h1 : g'.toNat = min g (2 ^ 64 - 1) := by omega
          rw [dispatch_ctx_of_gas env h g'.toNat ω μ x (by omega)]
          exact hx.2 h1)
        (by rw [hgas]; exact ⟨Nat.le_refl _, fun _ => rfl⟩)
      generalize psiM code 5 _ _ _ _ = r at hinv ⊢
      obtain ⟨u, o, x, y⟩ := r
      rw [hgas] at hinv
      dsimp only at hinv ⊢
      have key : u = 0 → (x, y) = (initImplications st s t entropy m, initImplications st s t entropy m) :=
        fun hu => hinv.2 (by omega)
      split
      · intro hu; cases key hu; exact ⟨rfl, rfl, rfl, rfl⟩
      · intro hu; cases key hu; exact ⟨rfl, rfl, rfl, rfl⟩
      · split
        · intro hu; cases key hu; exact ⟨rfl, rfl, rfl, rfl⟩
        · intro hu; cases key hu; exact ⟨rfl, rfl, rfl, rfl⟩

/-- **An accumulation with no inputs that uses no gas changes nothing** (GP v0.8.1 eq.
    `accinvocation`): if $\Psi_A(\mathbf{e}, t, s, g, [])$ reports no gas used, it returns
    $\mathbf{e}$, nothing modified, no transfers and no provisions. -/
theorem psiA_unused (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (h : (psiA params entropy e t s g []).gasUsed = 0) : Idle e ∅ (psiA params entropy e t s g []) := by
  cases hs : e.accounts.get? s with
  | none => unfold psiA; rw [hs]; exact ⟨rfl, rfl, rfl, rfl⟩
  | some a =>
    unfold psiA at h ⊢
    rw [hs] at h ⊢
    show Idle e ∅ (psiARun params entropy { e with accounts := e.accounts.insert s a } t s g [] ∅)
    change (psiARun params entropy { e with accounts := e.accounts.insert s a } t s g [] ∅).gasUsed = 0 at h
    rw [insert_get?_self hs] at h ⊢
    exact psiARun_unused params entropy e t s g [] ∅ h

end JAM.Security
