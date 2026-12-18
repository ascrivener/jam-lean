import JAM.Theorems.Security.Import

/-!
# Authorization: who signed an accepted block (GP v0.8.1 §6.4, §10, §11.2, §11.4)

Security theorems, tier 1. Each is stated over the parametric core `JAM.importBlockWith params c`,
for **any** crypto `c`, with no hypothesis about `c`: they are deterministic reductions. If a block
is accepted, every signature the paper requires in it verifies under the key the paper designates,
over the message the paper names. For each kind of signature an **extractor** (`guaranteeClaims`,
`assuranceClaims`, `judgmentClaims`, `offenceClaims`, `sealClaims`) computes, from the prior state
and the block alone, the (key, message, signature) triples, and a theorem says each verifies.
So if the holder of that key never signed that message, the triple is a forgery of the scheme.

The hardness assumption enters only when a reader interprets them with `c` the real primitives
(JamCrypto): that a polynomial-time **classical** adversary cannot forge Ed25519 or Bandersnatch VRF
signatures. JAM's curves are not quantum-safe, so nothing here says anything against a quantum
adversary.

* **Guarantees** (§11.4): `guarantees_authorized`, `guaranteeClaims_valid`.
* **Assurances** (§11.2): `assurances_authorized`, `assuranceClaims_valid`.
* **Disputes** (§10): `verdicts_authorized`, `offences_authorized`, `judgmentClaims_valid`,
  `offenceClaims_valid`; with at most a third of the judging set malicious (a hypothesis of this
  one theorem only), `verdict_has_honest_judge`.
* **Seal and entropy source** (§6.4): `seal_authorized`, `sealClaims_valid`.

Not covered: ticket proofs (Ring VRF, anonymous by design, so no per-key claim), and BLS (used only
by the Beefy commitment of §18, outside $\Upsilon$). "Distinct validators" means distinct validator
indices: the paper does not make keys of distinct validators distinct, and nothing here assumes it.
See `docs/security.md`.
-/

namespace JAM.Security

/-! ## Signature claims and extractors -/

/-- An Ed25519 claim: a key, a message and a signature. -/
structure EdClaim where
  key : List UInt8
  msg : List UInt8
  sig : List UInt8

/-- The claim verifies under `c`: $s \in \edsignaturebase_k\langle m \rangle$. -/
def EdClaim.Valid (c : Crypto) (t : EdClaim) : Prop := c.edVerify t.key t.msg t.sig = true

/-- A Bandersnatch VRF claim: key, context, message, signature. -/
structure BsClaim where
  key : List UInt8
  ctx : List UInt8
  msg : List UInt8
  sig : List UInt8

def BsClaim.Valid (c : Crypto) (t : BsClaim) : Prop := c.bsVerify t.key t.ctx t.msg t.sig = true

/-- The disputes output and posterior Safrole state Υ computes on its way to the guarantees, or
    `none` when either transition rejects. -/
def midState (params : Params) (c : Crypto) (σ : State) (B : Block) :
    Option (DisputesOutput × SafroleState) := do
  let dOut ← (disputesTransition params c (disputesInputOf σ) σ.disputes σ.avail
    B.extrinsic.disputes).toOption
  let (saf', _) ← (safrole params c σ.safrole (safroleInputOf c B dOut.state)).toOption
  pure (dOut, saf')

/-- $\mathbf{M}$ or $\mathbf{M}^{\ast}$, whichever guarantee `g` is checked against (GP §11.3–11.4):
    $\mathbf{M}$ when $g_t$ is in $\tau'$'s rotation, $\mathbf{M}^{\ast}$ otherwise. -/
def guarantorAssignment (params : Params) (i : ReportsInput) (g : Guarantee) : Assignments :=
  if i.slot / params.rotationPeriod = g.slot / params.rotationPeriod then assignments params i
  else priorAssignments params i

/-- The unfiltered Ed25519 keys of the validator set that assignment draws from: $\kappa'$, or
    $\lambda'$ for an $\mathbf{M}^{\ast}$ whose rotation is in the previous epoch. -/
def guarantorSet (params : Params) (i : ReportsInput) (g : Guarantee) : List EdKey :=
  if i.slot / params.rotationPeriod = g.slot / params.rotationPeriod then i.activeEd
  else if (i.slot - params.rotationPeriod) / params.epochLen = i.slot / params.epochLen
    then i.activeEd else i.previousEd

/-- The keys of $\mathbf{M}$ / $\mathbf{M}^{\ast}$ are $\Phi$ of `guarantorSet`. -/
theorem guarantorAssignment_keys (params : Params) (i : ReportsInput) (g : Guarantee) :
    (guarantorAssignment params i g).keys = blacklist i.offenders (guarantorSet params i g) := by
  unfold guarantorAssignment guarantorSet
  split
  · rfl
  · rename_i hn
    unfold priorAssignments
    by_cases he : (i.slot - params.rotationPeriod) / params.epochLen = i.slot / params.epochLen
    · simp only [he, ite_true]
    · simp only [he, ite_false]

/-- **Extractor (guarantees).** For each credential $(v, s)$ of each guarantee: the key of validator
    $v$ in the assignment, the message $\mathsf{X}_G \frown \mathcal{H}(r)$ and $s$. -/
def guaranteeClaims (params : Params) (c : Crypto) (chain : Chain) (σ : State) (B : Block) :
    List EdClaim :=
  match midState params c σ B with
  | none => []
  | some (dOut, saf') =>
    let i := reportsInputOf chain σ B dOut.state saf'
    B.extrinsic.guarantees.flatMap fun g =>
      g.credential.map fun (v, s) =>
        { key := (guarantorAssignment params i g).keys.getD v [],
          msg := Xguarantee ++ hashL g.report.encode, sig := s.toList }

/-- **Extractor (assurances).** -/
def assuranceClaims (σ : State) (B : Block) : List EdClaim :=
  B.extrinsic.assurances.map fun a =>
    { key := (σ.active.map ValidatorKey.ed).getD a.assurer [],
      msg := assuranceMessage B.header.parent a.bitfield, sig := a.signature.toList }

/-- **Extractor (judgments).** -/
def judgmentClaims (params : Params) (σ : State) (B : Block) : List EdClaim :=
  B.extrinsic.disputes.verdicts.flatMap fun v =>
    v.votes.map fun j =>
      { key := (judgeKeys params (disputesInputOf σ) v.age).getD j.index [],
        msg := Xvalidif j.valid ++ v.target.toList, sig := j.signature.toList }

/-- **Extractor (culprits and faults).** The key is in the extrinsic itself. -/
def offenceClaims (B : Block) : List EdClaim :=
  B.extrinsic.disputes.culprits.map (fun x =>
    { key := x.key.toList, msg := Xguarantee ++ x.target.toList, sig := x.signature.toList }) ++
  B.extrinsic.disputes.faults.map (fun x =>
    { key := x.key.toList, msg := Xvalidif x.valid ++ x.target.toList, sig := x.signature.toList })

/-- The author's Bandersnatch key $\mathbf{H}_A = (\kappa'_{\mathbf{H}_I})_b$. -/
def authorKey (saf' : SafroleState) (H : Header) : List UInt8 :=
  (saf'.active.getD H.authorIndex ValidatorKey.null).bs

/-- The seal's context: $\mathsf{X}_T \frown \eta'_3 \frown [i_a]$ in ticket mode,
    $\mathsf{X}_F \frown \eta'_3$ in fallback mode (`none` if $\gamma'_S$ has no ticket at the slot). -/
def sealContext (params : Params) (saf' : SafroleState) (H : Header) : Option (List UInt8) :=
  match saf'.sealKeys with
  | .tickets t => (t[H.slot % params.epochLen]?).map fun tk => ticketContext (saf'.eta.getD 3 []) tk.attempt
  | .keys _ => some (Xfallback ++ saf'.eta.getD 3 [])

/-- **Extractor (seal and entropy source).** -/
def sealClaims (params : Params) (c : Crypto) (σ : State) (B : Block) : List BsClaim :=
  match midState params c σ B with
  | none => []
  | some (_, saf') =>
    let H := B.header
    let k := authorKey saf' H
    ((sealContext params saf' H).map fun ctx =>
      [{ key := k, ctx, msg := H.encodeUnsigned, sig := H.sealSig.toList }]).getD [] ++
    [{ key := k, ctx := Xentropy ++ c.bsOut H.sealSig.toList, msg := [], sig := H.vrfSig.toList }]

variable {params : Params} {c : Crypto} {chain : Chain} {σ : State} {B : Block}
  {r : State × ImportTrace}

/-! ## Helpers -/

/-- Ordered and unique by a natural key means pairwise strictly increasing. -/
theorem orderedUniqByNat_pairwise {α : Type} {key : α → Nat} {l : List α}
    (h : orderedUniqByNat key l = true) : l.Pairwise (fun a b => key a < key b) := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => exact List.pairwise_singleton _ _
    | cons y ys =>
      simp only [orderedUniqByNat, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih' := ih h.2
      refine List.Pairwise.cons (fun b hb => ?_) ih'
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h.1
      · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih' hb)

/-- A list without repeats inside `bad` is no longer than `bad`. -/
theorem length_le_of_nodup_subset {l bad : List Nat} (hl : l.Nodup) (hs : ∀ x ∈ l, x ∈ bad) :
    l.length ≤ bad.length := by
  induction l generalizing bad with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    have hx : x ∈ bad := hs x (List.mem_cons_self ..)
    have := ih (bad := bad.erase x) hl.2 fun y hy =>
      (List.mem_erase_of_ne (fun e => hl.1 (by subst e; exact hy))).2 (hs y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hx] at this
    have : 0 < bad.length := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

/-- Pigeonhole: a list with strictly increasing keys, longer than `bad`, has a key outside `bad`. -/
theorem exists_key_not_mem {α : Type} {key : α → Nat} {l : List α} {bad : List Nat}
    (hp : l.Pairwise (fun a b => key a < key b)) (hlen : bad.length < l.length) :
    ∃ a ∈ l, key a ∉ bad := by
  apply Classical.byContradiction
  intro hne
  have hall : ∀ x ∈ l.map key, x ∈ bad := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact Classical.byContradiction fun hn => hne ⟨a, ha, hn⟩
  have hnd : (l.map key).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hp.imp fun h => Nat.ne_of_lt h
  have := length_le_of_nodup_subset hnd hall
  rw [List.length_map] at this
  omega

/-- An entry of $\Phi(\mathbf{k})$ that is not the null key is the validator's own key, and that
    key is not an offender. -/
theorem blacklist_getD {o : OctetSet} {k : List EdKey} {v : Nat}
    (h : (blacklist o k).getD v [] ≠ nullEdKey) (hv : v < (blacklist o k).length) :
    (blacklist o k).getD v [] = k.getD v [] ∧ ¬ o.contains (k.getD v []) = true := by
  simp only [blacklist, List.length_map] at hv h ⊢
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hv,
    Option.map_some, Option.getD_some] at h ⊢
  split at h
  · exact absurd rfl h
  · rename_i hc; simp [hc]

/-- An accepted block has a `midState`: the disputes and Safrole transitions $\Upsilon$ runs. -/
theorem midState_of_import (h : importBlockWith params c chain σ B = .ok r) :
    ∃ dOut saf' sOut, midState params c σ B = some (dOut, saf') ∧
      disputesTransition params c (disputesInputOf σ) σ.disputes σ.avail
        B.extrinsic.disputes = .ok dOut ∧
      safrole params c σ.safrole (safroleInputOf c B dOut.state) = .ok (saf', sOut) := by
  obtain ⟨dOut, hd, saf', sOut, hs, -⟩ := importBlockWith_ok h
  exact ⟨dOut, saf', sOut, by simp [midState, hd, hs, Except.toOption], hd, hs⟩

/-! ## 1. Guarantees (GP §11.4) -/

/-- Every guarantee of an accepted block has 2 or 3 credentials from distinct validators (indices
    strictly increasing), each assigned to the report's core in $\mathbf{M}$ / $\mathbf{M}^{\ast}$,
    whose key is that validator's own Ed25519 key in $\kappa'$ / $\lambda'$, not an offender, and
    under which the signature verifies over $\mathsf{X}_G \frown \mathcal{H}(r)$. -/
theorem guarantees_authorized (h : importBlockWith params c chain σ B = .ok r) :
    ∃ dOut saf', midState params c σ B = some (dOut, saf') ∧
      let i := reportsInputOf chain σ B dOut.state saf'
      ∀ g ∈ B.extrinsic.guarantees,
        2 ≤ g.credential.length ∧ g.credential.length ≤ 3 ∧
        orderedUniqByNat (·.1) g.credential = true ∧
        ∀ vs ∈ g.credential,
          let m := guarantorAssignment params i g
          let k := (guarantorSet params i g).getD vs.1 []
          vs.1 < m.keys.length ∧ m.cores.getD vs.1 0 = g.report.core ∧
          m.keys.getD vs.1 [] = k ∧ ¬ (dOut.state.offenders.contains k) ∧
          c.edVerify k (Xguarantee ++ hashL g.report.encode) vs.2.toList = true := by
  obtain ⟨dOut, hd, saf', sOut, hs, -, -, avail, rhoDD, -, gOut, hg⟩ := importBlockWith_ok h
  refine ⟨dOut, saf', by simp [midState, hd, hs, Except.toOption], ?_⟩
  intro i g hgm
  obtain ⟨ks, hk⟩ := guarantees_each hg g hgm
  obtain ⟨h1, h2, h3, h4⟩ := checkGuarantee_ok hk
  refine ⟨h1, h2, h3, fun vs hvs => ?_⟩
  obtain ⟨a, b, hnull, d⟩ := h4 vs hvs
  have hkeys := guarantorAssignment_keys params i g
  have hb := blacklist_getD (o := i.offenders) (k := guarantorSet params i g) (v := vs.1)
    (by rw [← hkeys]; exact hnull) (by rw [← hkeys]; exact a)
  refine ⟨a, b, by rw [hkeys]; exact hb.1, hb.2, ?_⟩
  have : (guarantorAssignment params i g).keys.getD vs.1 [] = (guarantorSet params i g).getD vs.1 [] := by
    rw [hkeys]; exact hb.1
  rw [← this]; exact d

/-- Reduction form of `guarantees_authorized`: every triple `guaranteeClaims` extracts from the prior
    state and an accepted block verifies under `c.edVerify`. -/
theorem guaranteeClaims_valid (h : importBlockWith params c chain σ B = .ok r) :
    ∀ t ∈ guaranteeClaims params c chain σ B, t.Valid c := by
  obtain ⟨dOut, saf', hmid, hall⟩ := guarantees_authorized h
  intro t ht
  simp only [guaranteeClaims, hmid, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨g, hg, ⟨v, s⟩, hvs, rfl⟩ := ht
  obtain ⟨-, -, -, hc⟩ := hall g hg
  obtain ⟨-, -, hk, -, hv⟩ := hc (v, s) hvs
  show c.edVerify _ _ _ = true
  simp only at hk hv ⊢
  rw [hk]; exact hv

/-! ## 2. Assurances (GP §11.2) -/

/-- Every assurance of an accepted block names a validator of the prior active set $\kappa$, each
    validator at most once (assurer indices strictly increasing), and its signature verifies under
    that validator's Ed25519 key over $\mathsf{X}_A \frown \mathcal{H}(\mathcal{E}(\mathbf{H}_P, a_f))$
    (GP v0.8.1 §11.2.1). -/
theorem assurances_authorized (h : importBlockWith params c chain σ B = .ok r) :
    orderedUniqByNat (·.assurer) B.extrinsic.assurances = true ∧
    ∀ a ∈ B.extrinsic.assurances, a.assurer < σ.active.length ∧
      c.edVerify ((σ.active.map ValidatorKey.ed).getD a.assurer [])
        (assuranceMessage B.header.parent a.bitfield) a.signature.toList = true := by
  obtain ⟨_, -, _, _, -, -, -, avail, rhoDD, ha, -⟩ := importBlockWith_ok h
  obtain ⟨ho, hall⟩ := assurances_ok ha
  refine ⟨ho, fun a hm => ?_⟩
  obtain ⟨h1, h2⟩ := hall a hm
  simp only [assurancesInputOf, List.length_map] at h1 h2
  exact ⟨h1, h2⟩

/-- Reduction form of `assurances_authorized`. -/
theorem assuranceClaims_valid (h : importBlockWith params c chain σ B = .ok r) :
    ∀ t ∈ assuranceClaims σ B, t.Valid c := by
  obtain ⟨-, hall⟩ := assurances_authorized h
  intro t ht
  simp only [assuranceClaims, List.mem_map] at ht
  obtain ⟨a, ha, rfl⟩ := ht
  exact (hall a ha).2

/-! ## 3. Disputes (GP §10) -/

/-- Every verdict $(r, a, \mathbf{j})$ of an accepted block (GP v0.8.1 §10.2): its age is the prior
    epoch or the one before; its judgments come from distinct validators of $\mathbf{k} = K(a)$
    ($\kappa$ for the current epoch, $\lambda$ for the previous), $\lfloor 2/3|\mathbf{k}| \rfloor + 1$ of
    them; its outcome $V(a, \mathbf{j})$ is defined (good, bad or wonky); and each judgment's
    signature verifies under its validator's Ed25519 key over $\mathsf{X}_v \frown r$. -/
theorem verdicts_authorized (h : importBlockWith params c chain σ B = .ok r) :
    ∀ v ∈ B.extrinsic.disputes.verdicts,
      let k := judgeKeys params (disputesInputOf σ) v.age
      (v.age = σ.tau / params.epochLen ∨ v.age + 1 = σ.tau / params.epochLen) ∧
      orderedUniqByNat (·.index) v.votes = true ∧
      v.votes.length = 2 * k.length / 3 + 1 ∧
      (verdictOutcome k.length v.votes).isSome ∧
      ∀ j ∈ v.votes, j.index < k.length ∧
        c.edVerify (k.getD j.index []) (Xvalidif j.valid ++ v.target.toList) j.signature.toList = true :=
  by
  obtain ⟨dOut, hd, -⟩ := importBlockWith_ok h
  obtain ⟨hv, -, -⟩ := disputes_ok hd
  intro v hm
  exact checkVerdict_ok (hv v hm)

/-- Every culprit and fault of an accepted block names a key of $\lambda \cup \kappa$ not already
    in $\psi_O$, and its signature verifies under that key: a culprit's over $\mathsf{X}_G \frown r$
    (a guarantee of the bad report), a fault's over $\mathsf{X}_v \frown r$ (a judgment against the
    verdict) (GP v0.8.1 §10.2, eqs. `culprits`, `faults`). -/
theorem offences_authorized (h : importBlockWith params c chain σ B = .ok r) :
    (∀ x ∈ B.extrinsic.disputes.culprits,
      x.key.toList ∈ offenceKeys (disputesInputOf σ) σ.disputes ∧
      c.edVerify x.key.toList (Xguarantee ++ x.target.toList) x.signature.toList = true) ∧
    (∀ x ∈ B.extrinsic.disputes.faults,
      x.key.toList ∈ offenceKeys (disputesInputOf σ) σ.disputes ∧
      c.edVerify x.key.toList (Xvalidif x.valid ++ x.target.toList) x.signature.toList = true) :=
  by
  obtain ⟨dOut, hd, -⟩ := importBlockWith_ok h
  obtain ⟨-, hc, hf⟩ := disputes_ok hd
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hc x hx
    exact ⟨List.contains_iff_mem.1 h1, h2⟩
  · obtain ⟨h1, h2⟩ := hf x hx
    exact ⟨List.contains_iff_mem.1 h1, h2⟩

/-- Reduction form of `verdicts_authorized`. -/
theorem judgmentClaims_valid (h : importBlockWith params c chain σ B = .ok r) :
    ∀ t ∈ judgmentClaims params σ B, t.Valid c := by
  have hall := verdicts_authorized h
  intro t ht
  simp only [judgmentClaims, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨v, hv, j, hj, rfl⟩ := ht
  obtain ⟨-, -, -, -, hj'⟩ := hall v hv
  exact (hj' j hj).2

/-- Reduction form of `offences_authorized`. -/
theorem offenceClaims_valid (h : importBlockWith params c chain σ B = .ok r) :
    ∀ t ∈ offenceClaims B, t.Valid c := by
  obtain ⟨hc, hf⟩ := offences_authorized h
  intro t ht
  simp only [offenceClaims, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact (hc x hx).2
  · exact (hf x hx).2

/-- **Honest judge (≤ 1/3 malicious).** If at most a third of the judging set's indices are
    malicious (`bad`), a good verdict carries a positive judgment, and a bad verdict a negative
    one, from an index outside `bad`. -/
theorem verdict_has_honest_judge (h : importBlockWith params c chain σ B = .ok r)
    (v : Verdict) (hv : v ∈ B.extrinsic.disputes.verdicts) (bad : List Nat)
    (hbad : 3 * bad.length ≤ (judgeKeys params (disputesInputOf σ) v.age).length) :
    (verdictOutcome (judgeKeys params (disputesInputOf σ) v.age).length v.votes = some .good →
      ∃ j ∈ v.votes, j.valid = true ∧ j.index ∉ bad) ∧
    (verdictOutcome (judgeKeys params (disputesInputOf σ) v.age).length v.votes = some .bad →
      ∃ j ∈ v.votes, j.valid = false ∧ j.index ∉ bad) := by
  obtain ⟨-, hord, hlen, -, -⟩ := verdicts_authorized h v hv
  have hp := orderedUniqByNat_pairwise hord
  generalize (judgeKeys params (disputesInputOf σ) v.age).length = n at hbad hlen ⊢
  refine ⟨fun hg => ?_, fun hb => ?_⟩
  · have ht : (v.votes.filter (·.valid)).length = 2 * n / 3 + 1 := by
      unfold verdictOutcome at hg; dsimp only at hg
      split at hg
      · assumption
      · split at hg
        · cases hg
        · split at hg <;> cases hg
    obtain ⟨j, hj, hjb⟩ := exists_key_not_mem (bad := bad) (hp.filter (fun j => j.valid)) (by omega)
    obtain ⟨hjm, hjv⟩ := List.mem_filter.1 hj
    exact ⟨j, hjm, by simpa using hjv, hjb⟩
  · have ht : (v.votes.filter (·.valid)).length = 0 := by
      unfold verdictOutcome at hb; dsimp only at hb
      split at hb
      · cases hb
      · split at hb
        · assumption
        · split at hb <;> cases hb
    obtain ⟨j, hj, hjb⟩ := exists_key_not_mem (bad := bad) hp (by omega)
    refine ⟨j, hj, ?_, hjb⟩
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at ht
    simpa using ht j hj

/-! ## 4. Seal and entropy source (GP §6.4) -/

/-- The header of an accepted block (GP v0.8.1 §6.4): $\mathbf{H}_I$ indexes $\kappa'$, and with
    $\mathbf{H}_A = (\kappa'_{\mathbf{H}_I})_b$ the seal verifies under $\mathbf{H}_A$ over
    $\mathcal{E}_U(\mathbf{H})$, with context $\mathsf{X}_T \frown \eta'_3 \frown [i_a]$ and VRF output equal
    to the slot's winning ticket in ticket mode, or with context $\mathsf{X}_F \frown \eta'_3$ and
    $\mathbf{H}_A$ equal to the slot's designated key in fallback mode; and the entropy source
    verifies under $\mathbf{H}_A$ with context $\mathsf{X}_E \frown \mathcal{Y}(\mathbf{H}_S)$. In
    ticket mode the paper designates the slot's author only through the ticket (anonymous until
    sealed), so the claim is that $\mathbf{H}_A$'s VRF output equals the ticket. -/
theorem seal_authorized (h : importBlockWith params c chain σ B = .ok r) :
    ∃ dOut saf', midState params c σ B = some (dOut, saf') ∧
      B.header.authorIndex < saf'.active.length ∧
      (match saf'.sealKeys with
       | .tickets t => ∃ tk, t[B.header.slot % params.epochLen]? = some tk ∧
           tk.id.toList = c.bsOut B.header.sealSig.toList ∧
           c.bsVerify (authorKey saf' B.header) (ticketContext (saf'.eta.getD 3 []) tk.attempt)
             B.header.encodeUnsigned B.header.sealSig.toList = true
       | .keys ks => ks.getD (B.header.slot % params.epochLen) [] = authorKey saf' B.header ∧
           c.bsVerify (authorKey saf' B.header) (Xfallback ++ saf'.eta.getD 3 [])
             B.header.encodeUnsigned B.header.sealSig.toList = true) ∧
      c.bsVerify (authorKey saf' B.header) (Xentropy ++ c.bsOut B.header.sealSig.toList) []
        B.header.vrfSig.toList = true := by
  obtain ⟨dOut, hd, saf', sOut, hs, hidx, hseal, -⟩ := importBlockWith_ok h
  refine ⟨dOut, saf', by simp [midState, hd, hs, Except.toOption], hidx, ?_⟩
  unfold sealValid at hseal
  simp only [Bool.and_eq_true] at hseal
  obtain ⟨hs1, hs2⟩ := hseal
  refine ⟨?_, hs2⟩
  revert hs1
  cases saf'.sealKeys with
  | tickets t =>
    simp only
    cases t[B.header.slot % params.epochLen]? with
    | none => simp
    | some tk =>
      simp only [Bool.and_eq_true, beq_iff_eq]
      intro ⟨a, b⟩; exact ⟨tk, rfl, a, b⟩
  | keys ks =>
    simp only [Bool.and_eq_true, beq_iff_eq]
    intro ⟨a, b⟩; exact ⟨a, b⟩

/-- Reduction form of `seal_authorized`: one or two Bandersnatch claims (the seal when $\gamma'_S$
    has an entry at the slot, and the entropy source), all verifying. -/
theorem sealClaims_valid (h : importBlockWith params c chain σ B = .ok r) :
    sealClaims params c σ B ≠ [] ∧ ∀ t ∈ sealClaims params c σ B, t.Valid c := by
  obtain ⟨dOut, saf', hmid, -, hsk, hent⟩ := seal_authorized h
  simp only [sealClaims, hmid]
  refine ⟨by simp, fun t ht => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · unfold sealContext at ht
    revert hsk ht
    cases saf'.sealKeys with
    | tickets tl =>
      simp only
      cases tl[B.header.slot % params.epochLen]? with
      | none => simp
      | some tk =>
        rintro ⟨tk', htk, -, hv⟩ ht
        cases htk
        simp only [Option.map_some, Option.getD_some, List.mem_singleton] at ht
        subst ht; exact hv
    | keys ks =>
      rintro ⟨-, hv⟩ ht
      simp only [Option.map_some, Option.getD_some, List.mem_singleton] at ht
      subst ht; exact hv
  · exact hent

end JAM.Security
