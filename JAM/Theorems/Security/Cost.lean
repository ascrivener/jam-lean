import JAM.Theorems.Security.Upsilon
import JAM.Theorems.Security.RunInv

/-!
# Bounded block cost: gas (GP v0.8.1 §12, Appendix B)

How much gas a block's accumulation can burn. The only PVM invocation in $\Upsilon$ is $\Psi_A$
(eq. `accinvocation`); $\Psi_I$ and $\Psi_R$ run off-chain, and deferred transfers are accumulate
inputs (no separate on-transfer invocation).
-/

namespace JAM.Security

open PVM

theorem psiM_used_le {X : Type} (b : ByteArray) (i : Nat) (gas : UInt64) (a : ByteArray)
    (f : HostFn X) (x : X) : (psiM b i gas a f x).1 ≤ gas.toNat := by
  unfold psiM
  split
  · exact Nat.zero_le _
  · unfold invocationResult
    dsimp only
    split <;> (try split) <;> exact Nat.sub_le _ _

theorem psiARun_gasUsed_le (params : Params) (entropy : List UInt8) (st : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (m : Std.ExtTreeSet Nat) :
    (psiARun params entropy st t s g inputs m).gasUsed ≤ min g (2 ^ 64 - 1) := by
  unfold psiARun
  dsimp only
  split
  · exact Nat.zero_le _
  · rename_i c _
    split
    · exact Nat.zero_le _
    · have hle := psiM_used_le c 5 (UInt64.ofNat (min g (2 ^ 64 - 1)))
        ⟨(Codec.nat t ++ Codec.nat s ++ Codec.nat inputs.length).toArray⟩
        (accHostFn { params, slot := t, entropy, inputs, code := c })
        (initImplications st s t entropy m, initImplications st s t entropy m)
      have hv : (UInt64.ofNat (min g (2 ^ 64 - 1))).toNat = min g (2 ^ 64 - 1) :=
        UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)
      rw [hv] at hle
      generalize psiM c 5 (UInt64.ofNat (min g (2 ^ 64 - 1)))
        ⟨(Codec.nat t ++ Codec.nat s ++ Codec.nat inputs.length).toArray⟩
        (accHostFn { params, slot := t, entropy, inputs, code := c })
        (initImplications st s t entropy m, initImplications st s t entropy m) = r at hle ⊢
      obtain ⟨u, o, x, y⟩ := r
      dsimp only at hle ⊢
      split <;> (try split) <;> exact hle

/-- **One accumulation uses at most its gas** (GP v0.8.1 eq. `accinvocation`): $\Psi_A$ with gas
    $g$ reports at most $\min(g, 2^{64} - 1)$ used (the PVM's gas counter is $\mathbb{N}_G$). -/
theorem psiA_gasUsed_le (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) :
    (psiA params entropy e t s g inputs).gasUsed ≤ min g (2 ^ 64 - 1) := by
  unfold psiA
  split
  · exact Nat.zero_le _
  · exact psiARun_gasUsed_le ..

/-! ## What a run's transfers cost it -/

/-- The gas a list of deferred transfers cost their senders: $\mathsf{C}_T$ plus the transfer's gas
    limit each (GP v0.8.1 Appendix B, $\Omega_T$: $g = \mathsf{C}_T + t$ with $t = l$ when the
    transfer is made). -/
def xferCost (ts : List DeferredTransfer) : Nat := (ts.map fun x => Constants.CgasT + x.gas).sum

theorem xferCost_append (a b : List DeferredTransfer) : xferCost (a ++ b) = xferCost a + xferCost b := by
  simp [xferCost, List.sum_append]

/-- The run invariant for transfer costs, at `gas` left out of $G$: both dimensions' transfers cost
    at most the gas already spent. -/
def XC (G : Nat) (gas : Nat) (c : AccCtx) : Prop :=
  xferCost c.1.xfers + gas ≤ G ∧ xferCost c.2.xfers + gas ≤ G

theorem XC.mono {G g g' : Nat} {c : AccCtx} (h : XC G g c) (hg : g' ≤ g) : XC G g' c :=
  ⟨by have := h.1; omega, by have := h.2; omega⟩

open JAM.AccHost in
theorem charged_xc {G cost gas : Nat} {ω : Regs} {μ : Memory} {c : AccCtx}
    {body : HostOut AccCtx → HostOut AccCtx} (hc : XC G gas c)
    (hb : cost ≤ gas → XC G (gas - cost) c →
      XC G (body ⟨.cont, gas - cost, ω, μ, c⟩).gas (body ⟨.cont, gas - cost, ω, μ, c⟩).ctx) :
    XC G (charged cost gas ω μ c body).gas (charged cost gas ω μ c body).ctx := by
  unfold charged
  split
  · exact hc.mono (Nat.zero_le _)
  · exact hb (by omega) (hc.mono (Nat.sub_le _ _))

open JAM.AccHost in
theorem transfer_xc (env : AccEnv) (G gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hc : XC G gas c) : XC G (transfer env gas ω μ c).gas (transfer env gas ω μ c).ctx := by
  unfold transfer
  dsimp only
  generalize transferCode c.1 _ _ _ _ _ _ = code
  by_cases ho : reg ω 12 = 0
  · simp only [ho, ↓reduceIte, Option.map_some]
    apply charged_xc hc
    intro hle hc'
    cases code with
    | error e => exact hc'
    | ok d' =>
      dsimp only at hc' ⊢
      simp only [AccHost.r7, updX, XC, List.append_nil] at hc' ⊢
      omega
  · simp only [ho, ↓reduceIte]
    cases hm : readMem μ (reg ω 12) env.params.memoSize with
    | none =>
      simp only [Option.map_none]
      apply charged_xc hc
      intro hle hc'
      exact hc'
    | some memo =>
      simp only [Option.map_some]
      apply charged_xc hc
      intro hle hc'
      cases code with
      | error e => exact hc'
      | ok d' =>
        dsimp only at hle hc' ⊢
        simp only [AccHost.r7, updX, XC, xferCost_append] at hc' ⊢
        simp only [xferCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hc' ⊢
        have h1 := hc.1
        simp only [xferCost] at h1
        omega

theorem charged_keep_xc {G cost gas : Nat} {ω : Regs} {μ : Memory} {c : AccCtx}
    {body : HostOut AccCtx → HostOut AccCtx} (hc : XC G gas c)
    (hb : ∀ out, (body out).ctx = out.ctx ∧ (body out).gas = out.gas) :
    XC G (charged cost gas ω μ c body).gas (charged cost gas ω μ c body).ctx := by
  apply charged_xc hc
  intro _ hc'
  rw [(hb _).1, (hb _).2]; exact hc'

/-- Close `XC … (f … c).gas (f … c).ctx` for a host call whose every branch keeps both
    dimensions' transfers. -/
macro "xc_keep_tac" hc:term : tactic =>
  `(tactic| (
    apply charged_xc $hc
    intro _ hc'
    dsimp only
    (repeat' split) <;> exact hc'))

open JAM.AccHost in
theorem dispatch_xc (env : AccEnv) (G n gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hc : XC G gas c) : XC G (dispatch env n gas ω μ c).gas (dispatch env n gas ω μ c).ctx := by
  unfold dispatch
  split
  · unfold hostGas; xc_keep_tac hc
  · unfold hostGrowHeap; exact charged_keep_xc hc fun _ => ⟨rfl, rfl⟩
  · unfold hostFetch; apply charged_xc hc; intro _ hc'; rw [writeValue_ctx, writeValue_gas]; exact hc'
  · unfold hostLookup; apply charged_xc hc; intro _ hc'; rw [writeValue_ctx, writeValue_gas]; exact hc'
  · unfold hostRead; apply charged_xc hc; intro _ hc'; rw [writeValue_ctx, writeValue_gas]; exact hc'
  · unfold write; xc_keep_tac hc
  · unfold hostInfo; apply charged_xc hc; intro _ hc'; rw [writeValue_ctx, writeValue_gas]; exact hc'
  · unfold bless; xc_keep_tac hc
  · unfold assign; xc_keep_tac hc
  · unfold designate; xc_keep_tac hc
  · unfold checkpoint
    apply charged_xc hc
    intro _ hc'
    exact ⟨hc'.1, hc'.1⟩
  · unfold new; xc_keep_tac hc
  · unfold upgrade; xc_keep_tac hc
  · exact transfer_xc env G gas ω μ c hc
  · unfold eject; xc_keep_tac hc
  · unfold query; xc_keep_tac hc
  · unfold solicit; xc_keep_tac hc
  · unfold forget; xc_keep_tac hc
  · unfold yield; xc_keep_tac hc
  · unfold provide; xc_keep_tac hc
  · unfold supervisor; xc_keep_tac hc
  · split
    · exact hc.mono (Nat.zero_le _)
    · exact hc.mono (Nat.sub_le _ _)

theorem psiARun_xferCost_le (params : Params) (entropy : List UInt8) (st : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (m : Std.ExtTreeSet Nat) :
    xferCost (psiARun params entropy st t s g inputs m).xfers ≤
      (psiARun params entropy st t s g inputs m).gasUsed := by
  unfold psiARun
  dsimp only
  split
  · exact Nat.zero_le _
  · rename_i code _
    split
    · exact Nat.zero_le _
    · have hgas : (UInt64.ofNat (min g (2 ^ 64 - 1))).toNat = min g (2 ^ 64 - 1) :=
        UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)
      have hle := psiM_used_le code 5 (UInt64.ofNat (min g (2 ^ 64 - 1)))
        ⟨(Codec.nat t ++ Codec.nat s ++ Codec.nat inputs.length).toArray⟩
        (accHostFn { params, slot := t, entropy, inputs, code })
        (initImplications st s t entropy m, initImplications st s t entropy m)
      have hinv := psiM_ctx_gas_inv code 5 (UInt64.ofNat (min g (2 ^ 64 - 1)))
        ⟨(Codec.nat t ++ Codec.nat s ++ Codec.nat inputs.length).toArray⟩
        (initImplications st s t entropy m, initImplications st s t entropy m)
        (fun gg c => XC (min g (2 ^ 64 - 1)) gg c)
        (accHostFn { params, slot := t, entropy, inputs, code })
        (fun _ _ _ h hx => hx.mono h)
        (fun h _ g' ω μ x hx => by
          simp only [accHostFn]
          have hle' := UInt64.toNat_ofNat_le
            (n := (AccHost.dispatch { params, slot := t, entropy, inputs, code } h g'.toNat ω μ x).gas)
          exact (dispatch_xc _ _ h g'.toNat ω μ x hx).mono hle')
        (by rw [hgas]; simp [XC, xferCost, initImplications])
      generalize psiM code 5 _ _ _ _ = r at hinv hle ⊢
      obtain ⟨u, o, x, y⟩ := r
      rw [hgas] at hinv hle
      dsimp only at hinv hle ⊢
      simp only [XC] at hinv
      obtain ⟨h1, h2⟩ := hinv
      split
      · dsimp only; omega
      · dsimp only; omega
      · split <;> (dsimp only; omega)

/-- **A run pays for its transfers** (GP v0.8.1 eq. `accinvocation`, $\Omega_T$): the deferred
    transfers $\Psi_A$ returns cost their sender at least $\mathsf{C}_T$ plus their gas limit each,
    out of the gas the run reports used. No hypothesis. -/
theorem psiA_xferCost_le (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) :
    xferCost (psiA params entropy e t s g inputs).xfers ≤ (psiA params entropy e t s g inputs).gasUsed := by
  unfold psiA
  split
  · exact Nat.zero_le _
  · exact psiARun_xferCost_le ..

end JAM.Security
