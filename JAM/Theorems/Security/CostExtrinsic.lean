import JAM.Theorems.Security.Import
import PVM.Theorems.InitMem

/-!
# Bounded block cost: the extrinsic's sizes (GP v0.8.1 §6.7, §10.2, §11, §12.4)

The lists of an accepted block that $\Upsilon$ processes are bounded by the paper's limits. Each
bound is a check the model makes; the theorems read them off an accepted block, for any crypto.
-/

namespace JAM.Security

/-- A list strictly increasing in `key`, every key below `V`, has at most `V` items. -/
theorem orderedUniq_length_le {α : Type} (key : α → Nat) (V : Nat) :
    ∀ (xs : List α), orderedUniqByNat key xs = true → (∀ a ∈ xs, key a < V) → xs.length ≤ V := by
  have aux : ∀ (rest : List α) (x : α), orderedUniqByNat key (x :: rest) = true →
      (∀ a ∈ x :: rest, key a < V) → (x :: rest).length + key x ≤ V := by
    intro rest
    induction rest with
    | nil => intro x _ hb; have := hb x (.head _); simp; omega
    | cons y rest ih =>
      intro x ho hb
      simp only [orderedUniqByNat, Bool.and_eq_true, decide_eq_true_eq] at ho
      have := ih y ho.2 (fun a ha => hb a (.tail _ ha))
      simp only [List.length_cons] at this ⊢
      omega
  intro xs ho hb
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x rest => have := aux rest x ho hb; omega

theorem disputes_sizes {params : Params} {crypto : Crypto} {i : DisputesInput} {ψ : DisputesState}
    {ρ : AvailAssignments} {x : Disputes} {o : DisputesOutput}
    (h : disputesTransition params crypto i ψ ρ x = .ok o) :
    x.verdicts.length ≤ Constants.Cmaxextrinsicverdicts ∧
      x.culprits.length ≤ Constants.Cmaxextrinsicoffenses ∧
      x.faults.length ≤ Constants.Cmaxextrinsicoffenses := by
  unfold disputesTransition at h
  dsimp only at h
  obtain ⟨h1, h⟩ := ite_ok_neg h (fun _ h => nomatch h)
  obtain ⟨h2, h⟩ := ite_ok_neg h (fun _ h => nomatch h)
  obtain ⟨h3, -⟩ := ite_ok_neg h (fun _ h => nomatch h)
  omega

theorem bind_ok_iff' {ε α β} {x : Except ε α} {f : α → Except ε β} {r : β} :
    (x >>= f) = .ok r ↔ ∃ v, x = .ok v ∧ f v = .ok r := by
  cases x <;> simp [bind, Except.bind]

theorem throw_ok_iff' {ε α} {e : ε} {r : α} : (throw e : Except ε α) = .ok r ↔ False := by
  simp [throw, throwThe, MonadExceptOf.throw]

theorem pure_ok_iff' {ε α} {a r : α} : (pure a : Except ε α) = .ok r ↔ a = r := by
  simp [pure, Except.pure]

theorem ite_eq_iff'' {α} {p : Prop} [Decidable p] {a b r : α} :
    (if p then a else b) = r ↔ (p ∧ a = r) ∨ (¬p ∧ b = r) := by
  by_cases hp : p <;> simp [hp]

theorem safrole_tickets {params : Params} {c : Crypto} {s : SafroleState} {i : SafroleInput} {r}
    (h : safrole params c s i = .ok r) : i.tickets.length ≤ params.maxBlockTickets := by
  obtain ⟨s', o⟩ := r
  unfold safrole at h
  simp only [bind_ok_iff', throw_ok_iff', pure_ok_iff', ite_eq_iff'', false_and, and_false,
    exists_false, false_or] at h
  obtain ⟨-, htk, -⟩ := h
  split at htk <;> omega

theorem checkGuarantee_core {params : Params} {crypto : Crypto} {i : ReportsInput} {g : Guarantee} {ks}
    (h : checkGuarantee params crypto i g = .ok ks) : g.report.core < params.coreCount := by
  unfold checkGuarantee at h
  dsimp only at h
  exact (ite_ok_pos h (fun _ h => nomatch h)).1

theorem checkReportShape_ok {params : Params} {r : WorkReport} {u : Unit}
    (h : checkReportShape params r = .ok u) :
    (1 ≤ r.digests.length ∧ r.digests.length ≤ params.maxPackageItems) ∧
      r.authTrace.size + (r.digests.map (resultSize ·.result)).sum ≤ params.maxReportVarSize := by
  unfold checkReportShape at h
  obtain ⟨h1, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨-, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨h3, -⟩ := ite_ok_pos h (fun _ h => nomatch h)
  exact ⟨h1, h3⟩

/-- What the guarantees transition checked of each guarantee's size. -/
def GuaranteeSized (params : Params) (g : Guarantee) : Prop :=
  g.report.core < params.coreCount ∧
    (2 ≤ g.credential.length ∧ g.credential.length ≤ 3) ∧
    (1 ≤ g.report.digests.length ∧ g.report.digests.length ≤ params.maxPackageItems) ∧
    g.report.authTrace.size + (g.report.digests.map (resultSize ·.result)).sum ≤
      params.maxReportVarSize ∧
    (g.report.digests.map (·.gasLimit)).sum ≤ params.reportAccGas

theorem guarantees_sizes {params : Params} {crypto : Crypto} {i : ReportsInput} {δ : Accounts}
    {ρ : AvailAssignments} {xs : List Guarantee} {o : ReportsOutput}
    (h : guarantees params crypto i δ ρ xs = .ok o) :
    xs.length ≤ params.coreCount ∧ ∀ g ∈ xs, GuaranteeSized params g := by
  have hall : ∀ g ∈ xs, GuaranteeSized params g := by
    unfold guarantees at h
    dsimp only at h
    by_cases hc : orderedUniqByNat (fun x => x.report.core) xs = true
    case neg => rw [ite_eq_right hc] at h; exact nomatch h
    rw [ite_eq_left hc] at h
    obtain ⟨_, h1, -⟩ := bind_ok h
    intro g hg
    have key := forIn_ok_mem (xs := xs) (r := _) ?_ h1 g hg
    · obtain ⟨b, s, hs⟩ := key
      obtain ⟨ks, hk, hs⟩ := bind_ok hs
      obtain ⟨_, hsh, hs⟩ := bind_ok hs
      obtain ⟨-, hs⟩ := ite_ok_pos hs (fun _ h => nomatch h)
      obtain ⟨-, hs⟩ := ite_ok_pos hs (fun _ h => nomatch h)
      obtain ⟨-, hs⟩ := ite_ok_pos hs (fun _ h => nomatch h)
      obtain ⟨_, -, hs⟩ := bind_ok hs
      obtain ⟨hgas, -⟩ := ite_ok_pos hs (fun _ h => nomatch h)
      have hcg := checkGuarantee_ok hk
      exact ⟨checkGuarantee_core hk, ⟨hcg.1, hcg.2.1⟩, (checkReportShape_ok hsh).1,
        (checkReportShape_ok hsh).2, hgas⟩
    · intro x b s hs
      obtain ⟨ks, -, hs⟩ := bind_ok hs
      obtain ⟨_, -, hs⟩ := bind_ok hs
      repeat' (first | (split at hs) | (obtain ⟨_, -, hs⟩ := bind_ok hs))
      all_goals first | exact ⟨_, (Except.ok.inj hs).symm⟩ | cases hs
  refine ⟨?_, hall⟩
  unfold guarantees at h
  dsimp only at h
  by_cases hc : orderedUniqByNat (fun x => x.report.core) xs = true
  case neg => rw [ite_eq_right hc] at h; exact nomatch h
  exact orderedUniq_length_le _ _ xs hc fun g hg => (hall g hg).1

theorem preimages_sizes {prior post : Accounts} {xs : List (Nat × List UInt8)} {slot : Nat}
    {d : Accounts} (h : preimages prior post xs slot = .ok d) :
    xs.length ≤ Constants.Cmaxxtpreimageslen ∧
      (xs.map (·.2.length)).sum ≤ Constants.Cmaxxtpreimagesdatasize := by
  unfold preimages at h
  obtain ⟨h1, h⟩ := ite_ok_neg h (fun _ h => nomatch h)
  obtain ⟨h2, -⟩ := ite_ok_neg h (fun _ h => nomatch h)
  omega

/-- The preimage transition $\Upsilon$ runs on an accepted block accepted its extrinsic. -/
theorem importBlockWith_preimages {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State}
    {B : Block} {tr : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', tr)) :
    ∃ post d, preimages σ.accounts post
      (B.extrinsic.preimages.map fun p => (p.requester, p.blob.toList)) B.header.slot = .ok d := by
  unfold importBlockWith at h
  dsimp only at h
  split at h
  case' h_1 => obtain ⟨_, -, h⟩ := bind_ok h
  all_goals
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨dOut, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨⟨saf', sOut⟩, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨⟨avail, rhoDD⟩, -, h⟩ := bind_ok h
    obtain ⟨gOut, -, h⟩ := bind_ok h
    obtain ⟨acc, -, h⟩ := bind_ok h
    obtain ⟨accounts', hpre, -⟩ := bind_ok h
    exact ⟨_, _, mapError_ok hpre⟩

theorem preimage_data_sum (ps : List Preimage) :
    ((ps.map fun p => (p.requester, p.blob.toList)).map (·.2.length)).sum = (ps.map (·.blob.size)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih, ByteArray.length_toList']

/-- **The extrinsic of an accepted block is bounded** (GP v0.8.1: eqs. `ticketsextrinsic` and
    `enforceticketlimit`, §6.7; eq. `disputesextrinsics`, §10.2; eq. `xtassurances` and the ordering
    by validator index after it, §11.2; eqs. `guaranteesextrinsic` and `guarantorsig` and the gas
    limit of §11.4, with eqs. `workreport` and `limitworkreportsize` of §11.1; eqs. `xtpreimages` and
    `maxxtpreimagesdatasize`, §12.4). If $\Upsilon$ accepts block `B` on $\sigma$, for any crypto:
    at most $\mathsf{K}$ tickets; at most 16 verdicts, 16 culprits and 16 faults; at most $|\kappa|$
    assurances (indices strictly increasing, each an index of $\kappa$); at most $\mathsf{C}$
    guarantees, each with core below $\mathsf{C}$, 2 or 3 credentials, between 1 and $\mathsf{I}$ work
    digests, a variable-size part of at most $\mathsf{W}_R$ octets and digest gas limits summing to at
    most $\mathsf{G}_A$; and at most 256 preimages of at most $2^{25}$ octets in all. -/
theorem extrinsic_bounds {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State} {B : Block}
    {tr : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', tr)) :
    B.extrinsic.tickets.length ≤ params.maxBlockTickets ∧
    B.extrinsic.disputes.verdicts.length ≤ Constants.Cmaxextrinsicverdicts ∧
    B.extrinsic.disputes.culprits.length ≤ Constants.Cmaxextrinsicoffenses ∧
    B.extrinsic.disputes.faults.length ≤ Constants.Cmaxextrinsicoffenses ∧
    B.extrinsic.assurances.length ≤ σ.active.length ∧
    B.extrinsic.guarantees.length ≤ params.coreCount ∧
    (∀ g ∈ B.extrinsic.guarantees, GuaranteeSized params g) ∧
    B.extrinsic.preimages.length ≤ Constants.Cmaxxtpreimageslen ∧
    (B.extrinsic.preimages.map (·.blob.size)).sum ≤ Constants.Cmaxxtpreimagesdatasize := by
  obtain ⟨dOut, hd, saf', sOut, hs, -, -, avail, rhoDD, ha, gOut, hg⟩ := importBlockWith_ok h
  obtain ⟨v1, v2, v3⟩ := disputes_sizes hd
  have ht := safrole_tickets hs
  obtain ⟨ho, hall⟩ := assurances_ok ha
  have hA := orderedUniq_length_le (·.assurer) _ B.extrinsic.assurances ho fun a ha => (hall a ha).1
  simp only [assurancesInputOf, List.length_map] at hA
  obtain ⟨hG, hGs⟩ := guarantees_sizes hg
  obtain ⟨post, d, hp⟩ := importBlockWith_preimages h
  obtain ⟨p1, p2⟩ := preimages_sizes hp
  rw [preimage_data_sum] at p2
  simp only [List.length_map] at p1
  exact ⟨ht, v1, v2, v3, hA, hG, hGs, p1, p2⟩

end JAM.Security
