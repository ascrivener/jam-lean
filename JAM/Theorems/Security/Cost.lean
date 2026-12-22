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

/-! ## A round -/

theorem values_eq_toList_snd (f : Std.ExtTreeMap Nat Nat) : f.values = f.toList.map (·.2) := by
  rcases f with ⟨f⟩
  induction f using Std.ExtDTreeMap.inductionOn with
  | mk m =>
  show m.inner.values = (Std.DTreeMap.Internal.Impl.Const.toList m.inner).map (·.2)
  rw [Std.DTreeMap.Internal.Impl.values_eq_map_snd,
    Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map]
  simp

theorem sum_filter_split_cost {α : Type} (p : α → Bool) (w : α → Nat) (l : List α) :
    ((l.filter p).map w).sum + ((l.filter fun a => !p a).map w).sum = (l.map w).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h] <;> omega

/-- Summing, over distinct keys, the items of a list with each key counts each item at most once. -/
theorem sum_by_key_le {α : Type} (key w : α → Nat) (S : List Nat) (hS : S.Nodup) (l : List α) :
    (S.map fun s => ((l.filter (key · == s)).map w).sum).sum ≤ (l.map w).sum := by
  induction S generalizing l with
  | nil => exact Nat.zero_le _
  | cons x S ih =>
    obtain ⟨hx, hS⟩ := List.nodup_cons.1 hS
    have heq : ∀ s ∈ S, ((l.filter (key · == s)).map w).sum =
        (((l.filter fun a => !(key a == x)).filter (key · == s)).map w).sum := by
      intro s hs
      have hsx : s ≠ x := fun h => hx (h ▸ hs)
      rw [List.filter_filter]
      congr 2
      apply List.filter_congr
      intro a _
      by_cases h : key a = s
      · subst h; simp [hsx]
      · simp [h]
    rw [List.map_cons, List.sum_cons, sum_map_congr heq]
    have := ih hS (l.filter fun a => !(key a == x))
    have := sum_filter_split_cost (key · == x) w l
    omega

theorem flatMap_filter_sum (r : List WorkReport) (s : Nat) :
    (r.flatMap fun w => (w.digests.filter (·.service == s)).map (·.gasLimit)).sum =
      (((r.flatMap (·.digests)).filter (·.service == s)).map (·.gasLimit)).sum := by
  induction r with
  | nil => rfl
  | cons w r ih => simp [List.flatMap_cons, List.filter_append, List.sum_append, ih]

theorem flatMap_sum (r : List WorkReport) :
    (r.flatMap fun w => w.digests.map (·.gasLimit)).sum = ((r.flatMap (·.digests)).map (·.gasLimit)).sum := by
  induction r with
  | nil => rfl
  | cons w r ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem getD_le_filter (f : Std.ExtTreeMap Nat Nat) (s : Nat) :
    f.getD s 0 ≤ ((f.toList.filter (·.1 == s)).map (·.2)).sum := by
  by_cases hs : s ∈ f
  · apply le_sum_of_mem'
    rw [List.mem_map]
    refine ⟨(s, f.getD s 0), ?_, rfl⟩
    rw [List.mem_filter]
    refine ⟨?_, by simp⟩
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
    exact Std.ExtTreeMap.getElem?_eq_some_getD hs
  · rw [Std.ExtTreeMap.getD_eq_fallback hs]; exact Nat.zero_le _

/-- $\Delta_1$'s gas $g$ for $s$ (eq. `accone`), summed over distinct services, is at most the
    round's gas. -/
theorem sum_accOneGas_le (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat)
    (S : List Nat) (hS : S.Nodup) :
    (S.map fun s => f.getD s 0 + ((t.filter (·.dest == s)).map (·.gas)).sum +
      (r.flatMap fun w => (w.digests.filter (·.service == s)).map (·.gasLimit)).sum).sum ≤
      roundGas t r f := by
  unfold roundGas
  rw [sum_map_add', sum_map_add']
  have h1 : (S.map fun s => f.getD s 0).sum ≤ (f.toList.map (·.2)).sum :=
    Nat.le_trans (sum_map_le_sum_map fun s _ => getD_le_filter f s)
      (sum_by_key_le (·.1) (·.2) S hS f.toList)
  have h2 := sum_by_key_le (·.dest) (·.gas) S hS t
  have h3 := sum_by_key_le (·.service) (·.gasLimit) S hS (r.flatMap (·.digests))
  rw [flatMap_sum]
  simp only [flatMap_filter_sum]
  omega

theorem roundAcc_gas (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (s : Nat) :
    (roundAcc params entropy slot e t r f s).gasUsed ≤ f.getD s 0 +
        ((t.filter (·.dest == s)).map (·.gas)).sum +
        (r.flatMap fun w => (w.digests.filter (·.service == s)).map (·.gasLimit)).sum ∧
      xferCost (roundAcc params entropy slot e t r f s).xfers ≤
        (roundAcc params entropy slot e t r f s).gasUsed := by
  have hout : (roundOut params entropy slot e t r f s).gasUsed ≤ f.getD s 0 +
        ((t.filter (·.dest == s)).map (·.gas)).sum +
        (r.flatMap fun w => (w.digests.filter (·.service == s)).map (·.gasLimit)).sum ∧
      xferCost (roundOut params entropy slot e t r f s).xfers ≤
        (roundOut params entropy slot e t r f s).gasUsed := by
    rcases roundOut_cases params entropy slot e t r f s with h | h <;> rw [h]
    · unfold accOne
      exact ⟨Nat.le_trans (psiA_gasUsed_le ..) (Nat.min_le_left _ _), psiA_xferCost_le ..⟩
    · exact ⟨Nat.zero_le _, Nat.le_refl _⟩
  unfold roundAcc discardIfBoth
  split
  · exact ⟨hout.1, Nat.zero_le _⟩
  · exact hout

/-- **A round uses at most its gas, and pays for its transfers** (GP v0.8.1 eq. `accpar`): the gas
    the round's services used is at most the round's gas (the free gas, the transfers' gas and the
    work digests' gas limits), and the transfers the round made cost at most that used gas. -/
theorem accPar_gas {params : Params} {entropy : List UInt8} {slot : Nat} {e : PartialState}
    {t : List DeferredTransfer} {r : List WorkReport} {f : Std.ExtTreeMap Nat Nat}
    {st : PartialState} {t' : List DeferredTransfer} {b : List (Nat × List UInt8)}
    {u : List (Nat × Nat)}
    (h : accPar params entropy slot e t r f = .ok (st, t', b, u)) :
    (u.map (·.2)).sum ≤ roundGas t r f ∧ xferCost t' ≤ (u.map (·.2)).sum := by
  obtain ⟨-, -, -, ht'⟩ := accPar_ok h
  rw [accPar_u h, List.map_map, ht']
  have hS : (roundServices t r f).Nodup := by
    unfold roundServices
    exact (List.mergeSort_perm _ _).nodup_iff.2 (nodup_eraseDups _)
  constructor
  · exact Nat.le_trans (sum_map_le_sum_map fun s _ => (roundAcc_gas params entropy slot e t r f s).1)
      (sum_accOneGas_le t r f _ hS)
  · have : ∀ L : List Nat, xferCost (L.flatMap fun s => (roundAcc params entropy slot e t r f s).xfers) ≤
        (L.map ((·.2) ∘ fun s => (s, (roundAcc params entropy slot e t r f s).gasUsed))).sum := by
      intro L
      induction L with
      | nil => exact Nat.le_refl _
      | cons x L ih =>
        rw [List.flatMap_cons, xferCost_append, List.map_cons, List.sum_cons]
        have := (roundAcc_gas params entropy slot e t r f x).2
        simp only [Function.comp] at ih ⊢
        omega
    exact this _

/-! ## The rounds -/

theorem partitionXfers_wsum (w : DeferredTransfer → Nat) (s : List Nat) (d : Accounts) :
    ∀ (t : List DeferredTransfer) (i : List Nat),
      ((partitionXfers s d t i).1.map w).sum + ((partitionXfers s d t i).2.map w).sum = (t.map w).sum := by
  intro t
  induction t with
  | nil => intro i; rfl
  | cons x ts ih =>
    intro i
    simp only [partitionXfers]
    split
    · rename_i h
      simp only [h, Bool.true_or, ↓reduceIte]
      have := ih i
      simp only [List.map_cons, List.sum_cons] at this ⊢
      omega
    · rename_i h
      simp only [Bool.eq_false_iff.2 h]
      generalize (if (false || !d.contains x.dest) = true then i else x.dest :: i) = i'
      have := ih i'
      simp only [List.map_cons, List.sum_cons] at this ⊢
      omega

theorem getLast_filter_getD (P : Nat → Bool) (l : List Nat) (h0 : P 0 = true) :
    P ((l.filter P).getLast?.getD 0) = true := by
  cases hl : (l.filter P).getLast? with
  | none => exact h0
  | some x =>
    have := List.mem_of_getLast? hl
    exact (List.mem_filter.1 this).2

theorem castsum {α : Type} (w : α → Nat) (l : List α) :
    ((l.map fun x => ((w x : Nat) : Int)).sum) = (((l.map w).sum : Nat) : Int) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; rfl

theorem prefix_cast (l : List WorkReport) :
    (l.flatMap fun w => w.digests.map fun x => (x.gasLimit : Int)).sum =
      (((l.flatMap fun w => w.digests.map (·.gasLimit)).sum : Nat) : Int) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [List.flatMap_cons, List.sum_append, ih, castsum]
    push_cast; rfl

theorem values_empty_sum : (∅ : Std.ExtTreeMap Nat Nat).values.sum = 0 := by
  rw [values_eq_toList_snd, (Std.ExtTreeMap.toList_eq_nil_iff).2 rfl]; rfl

theorem accSeq_gas_aux (params : Params) (entropy : List UInt8) (slot : Nat) :
    ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
      (f : Std.ExtTreeMap Nat Nat) (n : Nat) (e' : PartialState) (b : List (Nat × List UInt8))
      (u : List (Nat × Nat)) (tD : List DeferredTransfer),
      accSeq params entropy slot fuel g t r e f = .ok (n, e', b, u, tD) →
      (((t.map (·.gas)).sum + f.values.sum : Nat) : Int) ≤ g →
      ((u.map (·.2)).sum + (t.map (·.gas)).sum : Int) ≤ g + (tD.map (·.gas)).sum ∧
        xferCost tD ≤ (u.map (·.2)).sum + xferCost t := by
  intro fuel
  induction fuel with
  | zero => intro g t r e f n e' b u tD h; simp [accSeq] at h
  | succ fuel ih =>
    intro g t r e f n e' b u tD h hg
    unfold accSeq at h
    dsimp only at h
    have hi := getLast_filter_getD (fun k => decide
        ((List.flatMap (fun w => List.map (fun x => (x.gasLimit : Int)) w.digests) (List.take k r)).sum +
          ↑((List.map (fun x => x.gas) t).sum + f.values.sum) ≤ g))
      (List.range (r.length + 1)) (by simpa using hg)
    generalize (List.filter (fun k => decide
        ((List.flatMap (fun w => List.map (fun x => (x.gasLimit : Int)) w.digests) (List.take k r)).sum +
          ↑((List.map (fun x => x.gas) t).sum + f.values.sum) ≤ g))
      (List.range (r.length + 1))).getLast?.getD 0 = i at h hi
    simp only [decide_eq_true_eq, prefix_cast] at hi
    have hpg := partitionXfers_wsum (·.gas)
      ((List.take i r).flatMap (fun w => w.digests.map (·.service)) ++ f.keys) e.accounts t []
    have hpc := partitionXfers_wsum (fun x => Constants.CgasT + x.gas)
      ((List.take i r).flatMap (fun w => w.digests.map (·.service)) ++ f.keys) e.accounts t []
    generalize partitionXfers _ e.accounts t [] = p at h hpg hpc
    obtain ⟨tBang, tQ⟩ := p
    dsimp only at h hpg hpc
    split at h
    · cases h
      simp only [List.map_nil, List.sum_nil]
      refine ⟨by push_cast at hg ⊢; omega, Nat.zero_le _⟩
    · obtain ⟨⟨eStar, tStar, bStar, uStar⟩, h1, h⟩ := bind_ok' h
      obtain ⟨⟨j, e2, b', u', tD'⟩, h2, h⟩ := bind_ok' h
      cases h
      dsimp only at h2 ⊢
      obtain ⟨hu, hx⟩ := accPar_gas h1
      unfold roundGas at hu
      rw [← values_eq_toList_snd] at hu
      have hg' : (((List.map (fun x => x.gas) (tQ ++ tStar)).sum +
          (∅ : Std.ExtTreeMap Nat Nat).values.sum : Nat) : Int) ≤
          g + ((tStar.map (·.gas)).sum : Nat) - ((uStar.map (·.2)).sum : Nat) := by
        rw [values_empty_sum, List.map_append, List.sum_append]
        push_cast at hi ⊢
        omega
      obtain ⟨ih1, ih2⟩ := ih _ _ _ _ _ _ _ _ _ _ h2 hg'
      simp only [List.map_append, List.sum_append, xferCost_append] at ih1 ih2 ⊢
      unfold xferCost at ih2 hx ⊢
      push_cast at ih1 hi hg ⊢
      constructor
      · omega
      · omega

/-- **The rounds use at most the budget plus the gas the transfers carried on** (GP v0.8.1 eq.
    `accseq`). If $\Delta_+(g, \mathbf{t}, \mathbf{r}, \mathbf{e}, \mathbf{f})$ succeeds with gas
    use $\mathbf{u}$ and delivered transfers $\mathbf{t}_D$ (the $\mathbf{t}^!$ of every round),
    and the starting transfers and free gas fit in $g$, then
    $\sum \mathbf{u} + \sum_{\mathbf{t}} t_g \le g + \sum_{\mathbf{t}_D} t_g$, and the delivered
    transfers cost their senders at most $\sum \mathbf{u}$ plus the cost of $\mathbf{t}$. -/
theorem accSeq_gas {params : Params} {entropy : List UInt8} {slot fuel : Nat} {g : Int}
    {t : List DeferredTransfer} {r : List WorkReport} {e : PartialState} {f : Std.ExtTreeMap Nat Nat}
    {n : Nat} {e' : PartialState} {b : List (Nat × List UInt8)} {u : List (Nat × Nat)}
    {tD : List DeferredTransfer}
    (h : accSeq params entropy slot fuel g t r e f = .ok (n, e', b, u, tD))
    (hg : (((t.map (·.gas)).sum + f.values.sum : Nat) : Int) ≤ g) :
    ((u.map (·.2)).sum + (t.map (·.gas)).sum : Int) ≤ g + (tD.map (·.gas)).sum ∧
      xferCost tD ≤ (u.map (·.2)).sum + xferCost t :=
  accSeq_gas_aux params entropy slot fuel g t r e f n e' b u tD h hg

/-! ## The block -/

/-- The number of deferred transfers the block's accumulation delivered: the sum of $T$ over
    $\pi'_S$ (GP v0.8.1 eq. 12.29). -/
def accXfers (σ' : State) : Nat := (σ'.serviceStats.keys.map fun s => (accStat σ' s).2.1).sum

theorem accumulate_ok_gas {params : Params} {pre : AccState} {slot : Nat} {reports : List WorkReport}
    {acc : AccResult} (h : accumulate params pre slot reports = .ok acc) :
    ∃ (rStar : List WorkReport) (fuel : Nat) (n : Nat) (e' : PartialState)
      (b : List (Nat × List UInt8)) (u : List (Nat × Nat)) (t : List DeferredTransfer),
      accSeq params pre.entropy slot fuel (accGasBudget params pre.pstate.alwaysAcc : Nat) [] rStar
        pre.pstate pre.pstate.alwaysAcc = .ok (n, e', b, u, t) ∧
      acc.stats = accStats rStar n t u := by
  unfold accumulate at h
  dsimp only at h
  obtain ⟨⟨n, e', b, u, t⟩, hs, h⟩ := bind_ok h
  cases h
  exact ⟨_, _, n, e', b, u, t, hs, rfl⟩

theorem importBlockWith_accSeq_gas {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State}
    {B : Block} {tr : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', tr)) :
    ∃ (entropy : List UInt8) (rStar : List WorkReport) (fuel : Nat) (n : Nat)
      (e' : PartialState) (b : List (Nat × List UInt8)) (u : List (Nat × Nat))
      (t : List DeferredTransfer),
      accSeq params entropy B.header.slot fuel (accGasBudget params σ.alwaysAcc : Nat) [] rStar
        σ.partialState σ.alwaysAcc = .ok (n, e', b, u, t) ∧
      ∀ s, accStat σ' s =
        (((rStar.take n).flatMap fun w => w.digests.filter (·.service == s)).length,
          (t.filter (·.dest == s)).length, ((u.filter (·.1 == s)).map (·.2)).sum) := by
  obtain ⟨pre, avail, acc, inc, xp, hpre, ha, -, hss⟩ := importBlockWith_acc h
  obtain ⟨rStar, fuel, n, e', b, u, t, hs, hst⟩ := accumulate_ok_gas ha
  refine ⟨pre.entropy, rStar, fuel, n, e', b, u, t, ?_, ?_⟩
  · rw [hpre] at hs; exact hs
  · intro s; unfold accStat; rw [hss, serviceStats_acc, hst, accStats_lookup]

theorem mem_keys_of_accumulated {σ' : State} {s : Nat} (hA : Accumulated σ' s) :
    s ∈ σ'.serviceStats.keys := by
  rw [Std.ExtTreeMap.mem_keys]
  unfold Accumulated accStat at hA
  cases hg : σ'.serviceStats.get? s with
  | none => rw [hg] at hA; exact absurd rfl hA
  | some v =>
    rw [Std.ExtTreeMap.get?_eq_getElem?] at hg
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.2 (by rw [hg]; rfl)

theorem accGasUsed_eq {σ' : State} {r : List WorkReport} {n : Nat}
    {t : List DeferredTransfer} {u : List (Nat × Nat)}
    (hst : ∀ s, accStat σ' s =
        (((r.take n).flatMap fun w => w.digests.filter (·.service == s)).length,
          (t.filter (·.dest == s)).length, ((u.filter (·.1 == s)).map (·.2)).sum)) :
    accGasUsed σ' = (u.map (·.2)).sum := by
  unfold accGasUsed
  rw [← sum_filter_keys u σ'.serviceStats.keys Std.ExtTreeMap.nodup_keys]
  · simp only [hst]
  · intro p hp hp2
    exact mem_keys_of_accumulated (accumulated_of_active hst
      (.inr (.inr ⟨p, hp, rfl, Nat.pos_of_ne_zero hp2⟩)))

theorem filter_length_eq (t : List DeferredTransfer) (s : Nat) :
    (t.filter (·.dest == s)).length =
      (((t.map fun x => (x.dest, 1)).filter (·.1 == s)).map (·.2)).sum := by
  induction t with
  | nil => rfl
  | cons x t ih => by_cases h : x.dest = s <;> simp [h, ih] <;> omega

theorem length_eq_map_sum (t : List DeferredTransfer) :
    t.length = ((t.map fun x => (x.dest, 1)).map (·.2)).sum := by
  induction t with
  | nil => rfl
  | cons x t ih => simp only [List.length_cons, List.map_cons, List.sum_cons, ih]; omega

theorem xferCost_eq (ts : List DeferredTransfer) :
    xferCost ts = Constants.CgasT * ts.length + (ts.map (·.gas)).sum := by
  unfold xferCost
  induction ts with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_succ]; omega

theorem accXfers_eq {σ' : State} {r : List WorkReport} {n : Nat}
    {t : List DeferredTransfer} {u : List (Nat × Nat)}
    (hst : ∀ s, accStat σ' s =
        (((r.take n).flatMap fun w => w.digests.filter (·.service == s)).length,
          (t.filter (·.dest == s)).length, ((u.filter (·.1 == s)).map (·.2)).sum)) :
    accXfers σ' = t.length := by
  unfold accXfers
  rw [length_eq_map_sum, ← sum_filter_keys _ σ'.serviceStats.keys Std.ExtTreeMap.nodup_keys]
  · simp only [hst, filter_length_eq]
  · intro p hp _
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact mem_keys_of_accumulated (accumulated_of_active hst (.inr (.inl ⟨x, hx, rfl⟩)))

/-- **Bounded block gas** (GP v0.8.1 §12, eqs. `accseq`, `accpar`, `accone`, `accinvocation`, and
    the budget $g = \max(\mathsf{G}_T, \mathsf{G}_A \cdot \mathsf{C} + \sum \chi_\mathbf{z})$ of
    eq. `finalstateaccumulation`). If $\Upsilon$ accepts block `B` on $\sigma$ (for any crypto),
    there are deferred transfers `ts`, those the block's accumulation delivered (one per unit of
    $T$ in $\pi'_S$), such that the gas the block's accumulation used (the sum of $G$ over
    $\pi'_S$) is at most the budget plus the gas the transfers carried, and the transfers cost their
    senders ($\mathsf{C}_T$ plus their gas each) at most that used gas. No other hypothesis. -/
theorem block_gas {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State} {B : Block}
    {tr : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', tr)) :
    ∃ ts : List DeferredTransfer, accXfers σ' = ts.length ∧
      accGasUsed σ' ≤ accGasBudget params σ.alwaysAcc + (ts.map (·.gas)).sum ∧
      xferCost ts ≤ accGasUsed σ' := by
  obtain ⟨entropy, rStar, fuel, n, e', b, u, t, hs, hst⟩ := importBlockWith_accSeq_gas h
  have hg : ((([] : List DeferredTransfer).map (·.gas)).sum + σ.alwaysAcc.values.sum : Nat) ≤
      accGasBudget params σ.alwaysAcc := by
    unfold accGasBudget; simp only [List.map_nil, List.sum_nil, Nat.zero_add]; omega
  obtain ⟨h1, h2⟩ := accSeq_gas hs (by exact_mod_cast hg)
  refine ⟨t, accXfers_eq hst, ?_, ?_⟩
  · rw [accGasUsed_eq hst]
    simp only [List.map_nil, List.sum_nil] at h1
    omega
  · rw [accGasUsed_eq hst]
    simpa [xferCost] using h2

/-- **The gas a block burns is within the budget**: the used gas less the gas passed on in
    deferred transfers is at most $g$, and each delivered transfer cost at least
    $\mathsf{C}_T$. -/
theorem block_gas_burned {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State} {B : Block}
    {tr : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', tr)) :
    ∃ ts : List DeferredTransfer, accXfers σ' = ts.length ∧
      accGasUsed σ' - (ts.map (·.gas)).sum ≤ accGasBudget params σ.alwaysAcc ∧
      Constants.CgasT * accXfers σ' + (ts.map (·.gas)).sum ≤ accGasUsed σ' := by
  obtain ⟨ts, hx, h1, h2⟩ := block_gas h
  refine ⟨ts, hx, by omega, ?_⟩
  have := xferCost_eq ts
  rw [hx]; omega

end JAM.Security
