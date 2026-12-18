import PVM.Theorems.HostIds

/-!
# Context invariants that depend on the gas left

`PVM.psiM_ctx_inv` carries a property of the host-call context through a run. Some properties
also bound what the run can still do with the gas it has left (each `new` costs $\mathsf{M}_N$, so
the number of accounts a run creates is bounded by its gas). Here the property may depend on the
gas left, provided less gas never breaks it.
-/

namespace JAM.Security

open PVM

variable {X : Type}

theorem psiHFuel_ctx_gas_inv (p : ByteArray) (P : Nat → X → Prop) (f : HostFn X)
    (hmono : ∀ g g' x, g' ≤ g → P g x → P g' x)
    (hf : ∀ h ∈ hostCallIdsOf p, ∀ g ω μ x, P g.toNat x → P (f h g ω μ x).gas.toNat (f h g ω μ x).ctx) :
    ∀ n i gas ch ω μ x r, P gas.toNat x → psiHFuel p f n i gas ch ω μ x = some r →
      P r.gas.toNat r.ctx := by
  intro n
  induction n with
  | zero => intros; simp_all [psiHFuel]
  | succ n ih =>
    intro i gas ch ω μ x r hx hr
    simp only [psiHFuel] at hr
    have hle := psi_gas_le p i gas ch ω μ
    generalize hres : psi p i gas ch ω μ = res at hr hle
    have hx' := hmono _ _ _ hle hx
    cases hst : res.status <;> simp only [hst] at hr
    case host h =>
      have hmem := psi_hostId_mem (hres ▸ hst : (psi p i gas ch ω μ).status = .host h)
      have hy := hf _ hmem res.gas res.regs res.mem x hx'
      generalize f h.toNat res.gas res.regs res.mem x = y at hr hy
      cases hys : y.status <;> simp only [hys] at hr
      case cont => exact ih _ _ _ _ _ _ _ hy hr
      all_goals (cases hr; exact hy)
    all_goals (cases hr; exact hx')

/-- **Gas-dependent context invariants for $\Psi_M$.** If `P g x` survives losing gas and every host
    call the blob names, then the final context satisfies `P` at the gas left,
    $\varrho - u$ with $u$ the gas $\Psi_M$ reports used. -/
theorem psiM_ctx_gas_inv (b : ByteArray) (i : Nat) (gas : UInt64) (a : ByteArray) (x : X)
    (P : Nat → X → Prop) (f : HostFn X) (hmono : ∀ g g' x, g' ≤ g → P g x → P g' x)
    (hf : ∀ h ∈ jamHostCallIdsOf b, ∀ g ω μ x, P g.toNat x →
      P (f h g ω μ x).gas.toNat (f h g ω μ x).ctx) (hx : P gas.toNat x) :
    P (gas.toNat - (psiM b i gas a f x).1) (psiM b i gas a f x).2.2 := by
  unfold psiM
  split
  · exact hmono _ _ _ (Nat.sub_le _ _) hx
  · rename_i p ω μ hY
    obtain ⟨jb, hj, hp⟩ := standardInit_code hY
    have hf' : ∀ h ∈ hostCallIdsOf p, ∀ g ω μ x, P g.toNat x →
        P (f h g ω μ x).gas.toNat (f h g ω μ x).ctx := by
      intro h hh; apply hf; simpa [jamHostCallIdsOf, hj, ← hp] using hh
    have hc : P (psiHStar p i gas false ω μ f x).gas.toNat (psiHStar p i gas false ω μ f x).ctx := by
      unfold psiHStar
      cases hr : psiHFuel p f (runMeasure p i gas false + 1) i gas false ω μ x with
      | none => exact hx
      | some r => exact psiHFuel_ctx_gas_inv p P f hmono hf' _ _ _ _ _ _ _ _ hx hr
    unfold invocationResult psiH
    generalize psiHStar p i gas false ω μ f x = r at hc ⊢
    have key : gas.toNat - (gas.toNat - r.gas.toNat) ≤ r.gas.toNat := by omega
    dsimp only
    split <;> (try split) <;> exact hmono _ _ _ key hc

end JAM.Security
