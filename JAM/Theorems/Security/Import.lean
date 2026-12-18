import JAM.BlockImport

/-!
# What an accepted block's transitions accepted (GP v0.8.1 §4, §5)

Plumbing for the security theorems (`JAM/Theorems/Security/Authorization.lean`): if
$\Upsilon$ (`JAM.importBlockWith`, for any crypto `c`) accepts a block, then each section-level
transition it runs accepted its part of the block, on the inputs $\Upsilon$ gave it
(`importBlockWith_ok`); and each accepting transition checked every item of its extrinsic
(`guarantees_each` with `checkGuarantee_ok`, `assurances_ok`, `disputes_ok` with
`checkVerdict_ok`). The inputs are restated as functions of the prior state and the block
(`disputesInputOf`, `safroleInputOf`, `assurancesInputOf`, `reportsInputOf`), copied from
`importBlockWith`; `importBlockWith_ok` proves they are the ones it uses.
-/

namespace JAM.Security

/-- The disputes transition's input in $\Upsilon$: $\tau$, $(\kappa_v)_e$ and $(\lambda_v)_e$ of the
    prior state. -/
def disputesInputOf (σ : State) : DisputesInput :=
  { slot := σ.tau, activeEd := σ.active.map ValidatorKey.ed,
    previousEd := σ.prev.map ValidatorKey.ed }

/-- Safrole's input in $\Upsilon$: $\mathbf{H}_T$, $\mathcal{Y}(\mathbf{H}_V)$, $\mathbf{E}_T$ and
    $\psi'_O$. -/
def safroleInputOf (c : Crypto) (B : Block) (psi' : DisputesState) : SafroleInput :=
  { slot := B.header.slot, entropy := c.bsOut B.header.vrfSig.toList, tickets := B.extrinsic.tickets,
    offenders := psi'.offenders.toList }

/-- The assurances transition's input in $\Upsilon$: $\mathbf{H}_T$, $\mathbf{H}_P$, the prior
    $(\kappa_v)_e$ and $|\kappa'|$. -/
def assurancesInputOf (σ : State) (B : Block) (saf' : SafroleState) : AssurancesInput :=
  { slot := B.header.slot, parent := B.header.parent, activeEd := σ.active.map ValidatorKey.ed,
    postActiveCount := saf'.active.length }

/-- The guarantees transition's input in $\Upsilon$, from $\psi'$ and the posterior Safrole state
    ($\kappa'$, $\lambda'$, $\eta'$). -/
def reportsInputOf (chain : Chain) (σ : State) (B : Block) (psi' : DisputesState)
    (saf' : SafroleState) : ReportsInput :=
  { slot := B.header.slot, activeEd := saf'.active.map ValidatorKey.ed,
    previousEd := saf'.prev.map ValidatorKey.ed,
    entropy2 := ⟨(saf'.eta.getD 2 []).toArray⟩, entropy3 := ⟨(saf'.eta.getD 3 []).toArray⟩,
    offenders := psi'.offenders, recent := Recent.withParentRoot σ.recent.history B.header.priorStateRoot.toList,
    authPools := σ.authPools,
    known := knownPackages σ.recent.history σ.accumulated (σ.ready.flatten.map (·.1)) σ.avail,
    lookupAnchorKnown := lookupAnchorKnown (chain.ancestors ++ [B.header]) }

theorem bind_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {r : β}
    (h : (m >>= f) = .ok r) : ∃ a, m = .ok a ∧ f a = .ok r := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem mapError_ok {ε ε' α : Type} {g : ε → ε'} {m : Except ε α} {a : α}
    (h : Except.mapError g m = .ok a) : m = .ok a := by
  cases m with
  | error e => cases h
  | ok a' => cases h; rfl

theorem ite_ok {ε : Type} {b : Bool} {e : ε} {a : Unit}
    (h : (if b = true then pure () else throw e : Except ε Unit) = .ok a) : b = true := by
  cases b
  · cases h
  · rfl

/-- An accepted block: disputes, Safrole, the author index and seal, assurances and guarantees
    each accepted, on the inputs $\Upsilon$ gives them. -/
theorem importBlockWith_ok {params : Params} {c : Crypto} {chain : Chain} {σ : State} {B : Block}
    {r : State × ImportTrace} (h : importBlockWith params c chain σ B = .ok r) :
    ∃ dOut, disputesTransition params c (disputesInputOf σ) σ.disputes σ.avail
        B.extrinsic.disputes = .ok dOut ∧
      ∃ saf' sOut, safrole params c σ.safrole (safroleInputOf c B dOut.state) = .ok (saf', sOut) ∧
      B.header.authorIndex < saf'.active.length ∧
      sealValid params c saf'.sealKeys (saf'.eta.getD 3 [])
        (saf'.active.getD B.header.authorIndex ValidatorKey.null).bs B.header = true ∧
      ∃ avail rhoDD, assurances params c (assurancesInputOf σ B saf') dOut.assignments
        B.extrinsic.assurances = .ok (avail, rhoDD) ∧
      ∃ gOut, guarantees params c (reportsInputOf chain σ B dOut.state saf') σ.accounts rhoDD
        B.extrinsic.guarantees = .ok gOut := by
  unfold importBlockWith at h
  dsimp only at h
  split at h
  case' h_1 => obtain ⟨_, -, h⟩ := bind_ok h
  all_goals
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨dOut, hd, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨⟨saf', sOut⟩, hs, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, ha, h⟩ := bind_ok h
    obtain ⟨_, hseal, h⟩ := bind_ok h
    obtain ⟨⟨avail, rhoDD⟩, hav, h⟩ := bind_ok h
    obtain ⟨gOut, hg, h⟩ := bind_ok h
    exact ⟨dOut, mapError_ok hd, saf', sOut, mapError_ok hs, by simpa using ite_ok ha,
      ite_ok hseal, avail, rhoDD, mapError_ok hav, gOut, mapError_ok hg⟩

theorem forIn_ok_mem {ε α β : Type} {xs : List α} {b : β} {f : α → β → Except ε (ForInStep β)}
    {r : β} (hy : ∀ x b s, f x b = .ok s → ∃ b', s = .yield b')
    (h : forIn xs b f = .ok r) : ∀ x ∈ xs, ∃ b s, f x b = .ok s := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨s, hs, h⟩ := bind_ok h
    obtain ⟨b', rfl⟩ := hy _ _ _ hs
    intro y hy'
    rcases List.mem_cons.1 hy' with rfl | hy'
    · exact ⟨b, _, hs⟩
    · exact ih h y hy'

theorem guarantees_each {params : Params} {crypto : Crypto} {i : ReportsInput} {δ : Accounts}
    {ρ : AvailAssignments} {xs : List Guarantee} {o : ReportsOutput}
    (h : guarantees params crypto i δ ρ xs = .ok o) :
    ∀ g ∈ xs, ∃ ks, checkGuarantee params crypto i g = .ok ks := by
  unfold guarantees at h
  dsimp only at h
  by_cases hc : orderedUniqByNat (fun x => x.report.core) xs = true
  case neg => rw [ite_eq_right hc] at h; exact nomatch h
  rw [ite_eq_left hc] at h
  obtain ⟨_, h1, -⟩ := bind_ok h
  intro g hg
  have key := forIn_ok_mem (xs := xs) (r := _) ?_ h1 g hg
  · obtain ⟨b, s, hs⟩ := key
    obtain ⟨ks, hk, -⟩ := bind_ok hs
    exact ⟨ks, hk⟩
  · intro x b s hs
    obtain ⟨ks, -, hs⟩ := bind_ok hs
    obtain ⟨_, -, hs⟩ := bind_ok hs
    repeat' (first | (split at hs) | (obtain ⟨_, -, hs⟩ := bind_ok hs))
    all_goals first | exact ⟨_, (Except.ok.inj hs).symm⟩ | cases hs

theorem mapM_ok_mem {ε α β : Type} {xs : List α} {f : α → Except ε β} {ys : List β}
    (h : xs.mapM f = .ok ys) : ∀ x ∈ xs, ∃ y, f x = .ok y := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨ys', hys, -⟩ := bind_ok h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨y, hy⟩
    · exact ih hys z hz

theorem ite_ok_pos {ε α : Type} {c : Prop} [Decidable c] {t e : Except ε α} {a : α}
    (h : (if c then t else e) = .ok a) (he : ∀ a, e ≠ .ok a) : c ∧ t = .ok a := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; exact absurd h (he a)

theorem ite_ok_neg {ε α : Type} {c : Prop} [Decidable c] {t e : Except ε α} {a : α}
    (h : (if c then t else e) = .ok a) (ht : ∀ a, t ≠ .ok a) : ¬ c ∧ e = .ok a := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact absurd h (ht a)
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

theorem checkGuarantee_ok {params : Params} {crypto : Crypto} {i : ReportsInput} {g : Guarantee} {ks}
    (h : checkGuarantee params crypto i g = .ok ks) :
    2 ≤ g.credential.length ∧ g.credential.length ≤ 3 ∧
    orderedUniqByNat (·.1) g.credential = true ∧
    ∀ vs ∈ g.credential,
      let m := if i.slot / params.rotationPeriod = g.slot / params.rotationPeriod
        then assignments params i else priorAssignments params i
      vs.1 < m.keys.length ∧ m.cores.getD vs.1 0 = g.report.core ∧
      m.keys.getD vs.1 [] ≠ nullEdKey ∧
      crypto.edVerify (m.keys.getD vs.1 []) (Xguarantee ++ hashL g.report.encode) vs.2.toList = true := by
  unfold checkGuarantee at h
  dsimp only at h
  obtain ⟨-, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨hlen, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨hord, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨-, h⟩ := ite_ok_neg h (fun _ h => nomatch h)
  obtain ⟨-, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  refine ⟨hlen.1, hlen.2, hord, fun vs hvs => ?_⟩
  obtain ⟨k, hk⟩ := mapM_ok_mem h vs hvs
  obtain ⟨h1, hk⟩ := ite_ok_pos hk (fun _ h => nomatch h)
  obtain ⟨h2, hk⟩ := ite_ok_pos hk (fun _ h => nomatch h)
  obtain ⟨-, hk⟩ := ite_ok_pos hk (fun _ h => nomatch h)
  obtain ⟨h3, hk⟩ := ite_ok_neg hk (fun _ h => nomatch h)
  obtain ⟨h4, -⟩ := ite_ok_pos hk (fun _ h => nomatch h)
  exact ⟨h1, h2, by simpa using h3, h4⟩

theorem checkAssurance_ok {crypto : Crypto} {i : AssurancesInput} {ρ : AvailAssignments}
    {p : Option Nat} {a : Assurance} {u : Unit} (h : checkAssurance crypto i ρ p a = .ok u) :
    a.assurer < i.activeEd.length ∧ (∀ q, p = some q → q < a.assurer) ∧
    crypto.edVerify (i.activeEd.getD a.assurer []) (assuranceMessage i.parent a.bitfield)
      a.signature.toList = true := by
  unfold checkAssurance at h
  cases p with
  | none =>
    dsimp only at h
    obtain ⟨h1, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
    obtain ⟨h2, -⟩ := ite_ok_pos h (fun _ h => nomatch h)
    refine ⟨h1, ?_, h2⟩
    intro q hq
    cases hq
  | some q =>
    dsimp only at h
    obtain ⟨h1, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
    obtain ⟨h0, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
    obtain ⟨h2, -⟩ := ite_ok_pos h (fun _ h => nomatch h)
    exact ⟨h1, fun _ hq => by cases hq; exact h0, h2⟩

theorem assurances_loop {crypto : Crypto} {i : AssurancesInput} {ρ : AvailAssignments}
    {xs : List Assurance} {p : Option Nat} {r : Option Nat}
    (h : forIn xs p (fun a s => do checkAssurance crypto i ρ s a; pure (ForInStep.yield (some a.assurer)))
      = (Except.ok r : Except AssurancesError _)) :
    orderedUniqByNat (·.assurer) xs = true ∧ (∀ q a, p = some q → xs.head? = some a → q < a.assurer) ∧
    ∀ a ∈ xs, a.assurer < i.activeEd.length ∧
      crypto.edVerify (i.activeEd.getD a.assurer []) (assuranceMessage i.parent a.bitfield)
        a.signature.toList = true := by
  induction xs generalizing p with
  | nil => simp [orderedUniqByNat]
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨s, hs, h⟩ := bind_ok h
    obtain ⟨u, hu, hs⟩ := bind_ok hs
    cases hs
    obtain ⟨ho, hhd, hall⟩ := ih h
    obtain ⟨h1, h0, h2⟩ := checkAssurance_ok hu
    refine ⟨?_, fun q a hq ha => by cases ha; exact h0 q hq, ?_⟩
    · cases xs with
      | nil => rfl
      | cons y ys =>
        simp only [orderedUniqByNat, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hhd x.assurer y rfl rfl, ho⟩
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨h1, h2⟩
      · exact hall a ha

theorem assurances_ok {params : Params} {crypto : Crypto} {i : AssurancesInput}
    {ρ : AvailAssignments} {xs : List Assurance} {o} (h : assurances params crypto i ρ xs = .ok o) :
    orderedUniqByNat (·.assurer) xs = true ∧
    ∀ a ∈ xs, a.assurer < i.activeEd.length ∧
      crypto.edVerify (i.activeEd.getD a.assurer []) (assuranceMessage i.parent a.bitfield)
        a.signature.toList = true := by
  unfold assurances at h
  obtain ⟨_, h, -⟩ := bind_ok h
  obtain ⟨ho, -, hall⟩ := assurances_loop h
  exact ⟨ho, hall⟩

theorem forM_ok_mem {ε α : Type} {xs : List α} {f : α → Except ε Unit} {u : Unit}
    (h : xs.forM f = .ok u) : ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨y, hy, h⟩ := bind_ok (m := f x) h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hy
    · exact ih h z hz

theorem checkVerdict_ok {params : Params} {crypto : Crypto} {i : DisputesInput} {ψ : DisputesState}
    {v : Verdict} {u : Unit} (h : checkVerdict params crypto i ψ v = .ok u) :
    let k := judgeKeys params i v.age
    (v.age = i.slot / params.epochLen ∨ v.age + 1 = i.slot / params.epochLen) ∧
    orderedUniqByNat (·.index) v.votes = true ∧
    v.votes.length = 2 * k.length / 3 + 1 ∧
    (verdictOutcome k.length v.votes).isSome ∧
    ∀ j ∈ v.votes, j.index < k.length ∧
      crypto.edVerify (k.getD j.index []) (Xvalidif j.valid ++ v.target.toList) j.signature.toList = true := by
  unfold checkVerdict at h
  dsimp only at h
  obtain ⟨h1, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨h2, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨h3, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨_, hl, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := ite_ok_neg h (fun _ h => nomatch h)
  obtain ⟨h4, -⟩ := ite_ok_neg h (fun _ h => nomatch h)
  refine ⟨h1, h2, h3, ?_, fun j hj => ?_⟩
  · revert h4; cases verdictOutcome (judgeKeys params i v.age).length v.votes <;> simp
  have key := forIn_ok_mem (r := _) ?_ hl j hj
  · obtain ⟨b, s, hs⟩ := key
    obtain ⟨h5, hs⟩ := ite_ok_pos hs (fun _ h => nomatch h)
    obtain ⟨h6, -⟩ := ite_ok_pos hs (fun _ h => nomatch h)
    exact ⟨h5, h6⟩
  · intro x b s hs
    repeat' (first | (split at hs) | (obtain ⟨_, -, hs⟩ := bind_ok hs))
    all_goals first | exact ⟨_, (Except.ok.inj hs).symm⟩ | cases hs

theorem disputes_ok {params : Params} {crypto : Crypto} {i : DisputesInput} {ψ : DisputesState}
    {ρ : AvailAssignments} {x : Disputes} {o : DisputesOutput}
    (h : disputesTransition params crypto i ψ ρ x = .ok o) :
    (∀ v ∈ x.verdicts, checkVerdict params crypto i ψ v = .ok ()) ∧
    (∀ cu ∈ x.culprits, (offenceKeys i ψ).contains cu.key.toList = true ∧
      crypto.edVerify cu.key.toList (Xguarantee ++ cu.target.toList) cu.signature.toList = true) ∧
    (∀ fl ∈ x.faults, (offenceKeys i ψ).contains fl.key.toList = true ∧
      crypto.edVerify fl.key.toList (Xvalidif fl.valid ++ fl.target.toList) fl.signature.toList = true) := by
  unfold disputesTransition at h
  dsimp only at h
  obtain ⟨-, h⟩ := ite_ok_neg h (fun _ h => nomatch h)
  obtain ⟨-, h⟩ := ite_ok_neg h (fun _ h => nomatch h)
  obtain ⟨-, h⟩ := ite_ok_neg h (fun _ h => nomatch h)
  obtain ⟨-, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨_, hv, h⟩ := bind_ok h
  refine ⟨forM_ok_mem hv, ?_⟩
  split at h
  case' h_2 => exact nomatch h
  obtain ⟨-, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨_, hc, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := ite_ok_pos h (fun _ h => nomatch h)
  obtain ⟨_, hf, h⟩ := bind_ok h
  constructor
  · intro cu hcu
    have key := forIn_ok_mem (r := _) ?_ hc cu hcu
    · obtain ⟨b, s, hs⟩ := key
      obtain ⟨-, hs⟩ := ite_ok_pos hs (fun _ h => nomatch h)
      obtain ⟨h1, hs⟩ := ite_ok_pos hs (fun _ h => nomatch h)
      obtain ⟨h2, -⟩ := ite_ok_pos hs (fun _ h => nomatch h)
      exact ⟨h1, h2⟩
    · intro x b s hs
      repeat' (first | (split at hs) | (obtain ⟨_, -, hs⟩ := bind_ok hs))
      all_goals first | exact ⟨_, (Except.ok.inj hs).symm⟩ | cases hs
  · intro fl hfl
    have key := forIn_ok_mem (r := _) ?_ hf fl hfl
    · obtain ⟨b, s, hs⟩ := key
      obtain ⟨-, hs⟩ := ite_ok_pos hs (fun _ h => nomatch h)
      obtain ⟨h1, hs⟩ := ite_ok_pos hs (fun _ h => nomatch h)
      obtain ⟨h2, -⟩ := ite_ok_pos hs (fun _ h => nomatch h)
      exact ⟨h1, h2⟩
    · intro x b s hs
      repeat' (first | (split at hs) | (obtain ⟨_, -, hs⟩ := bind_ok hs))
      all_goals first | exact ⟨_, (Except.ok.inj hs).symm⟩ | cases hs

end JAM.Security
