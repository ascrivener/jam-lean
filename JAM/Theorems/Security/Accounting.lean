import JAM.Theorems.Security.Isolation

/-!
# Accounting (security theorems, tier 1)

Where balance goes in accumulation (GP v0.8.1 §12, Appendix B.7). The funds of an account are its
balance plus its supervisor balance (`ServiceAccount.funds`); `totalBalance` sums them over all
accounts. These hold for every crypto parameter.

* `psiA_conserves`: one accumulation of a service only moves balance: what leaves the accounts is
  carried by the deferred transfers it makes, and what comes in is its incoming transfers. The one
  loss: transfers to a service with no account are dropped.
-/

namespace JAM.Security

open PVM

/-- `psiA_conserves` with room for the gas limit or for the gas used (`RunRoom`). -/
theorem psiA_conserves_room (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput)
    (hroom : RunRoom e.accounts.size g (psiA params entropy e t s g inputs).gasUsed) :
    let o := psiA params entropy e t s g inputs
    totalBalance o.state.accounts + xferSum o.xfers =
      totalBalance e.accounts + (if e.accounts.contains s then inSum inputs else 0) := by
  intro o
  cases hs : e.accounts.get? s with
  | none =>
    have hc : e.accounts.contains s = false := by rw [contains_eq, hs]; rfl
    simp only [o, hc]; unfold psiA; rw [hs]; rfl
  | some a =>
    obtain ⟨a', m, heq, -, -, -, -, hf, -⟩ := psiA_some (params := params) (entropy := entropy)
      (t := t) (g := g) (inputs := inputs) hs
    obtain ⟨x, g', G', L', hx, hst, -, hxf, -⟩ := psiA_runOK hs heq hroom
    rw [heq] at hst hxf
    have h1 := hx.funds
    have h2 := totalBalance_insert e.accounts s a'
    rw [fundsAt_some hs] at h2
    simp only [o, heq, hst, hxf, contains_of_get? hs, ↓reduceIte]
    omega

/-- **Conservation in one accumulation** (GP v0.8.1 eq. `accinvocation`, Appendix B.7: $\Omega_T$,
    $\Omega_N$, $\Omega_J$). In one accumulation of service $s$ ($\Psi_A$) from partial state
    $\mathbf{e}$, the total funds of the accounts afterwards plus the amounts of the deferred
    transfers made equal the total funds before plus the incoming transfers to $s$, which are
    credited to $s$'s account. Balance only moves: transfers carry it out, `new` moves it from the
    creator's account to the new one, `eject` moves the ejected account's funds to the ejector.

    Named loss: if $s$ has no account in $\mathbf{e}$, $\Psi_A$ returns $\mathbf{e}$ and its incoming
    transfers are dropped (the `else 0`).

    Hypothesis: `IdRoom` (excludes GP gap v0.8.1-A77, where `new` would overwrite an account). -/
theorem psiA_conserves (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (hroom : IdRoom e.accounts.size (min g (2 ^ 64 - 1))) :
    let o := psiA params entropy e t s g inputs
    totalBalance o.state.accounts + xferSum o.xfers =
      totalBalance e.accounts + (if e.accounts.contains s then inSum inputs else 0) :=
  psiA_conserves_room params entropy e t s g inputs (.inl hroom)

end JAM.Security
