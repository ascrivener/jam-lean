import VCVio.OracleComp.ProbComp
import VCVio.OracleComp.SimSemantics.QueryImpl.Basic
import VCVio.OracleComp.SimSemantics.Append.Core
import VCVio.EvalDist.Defs.Measure.Core
import ToMathlib.MeasureTheory.Measure.Bool
import JAM.Safrole
import JAM.Auditing

/-!
# Safrole ticket anonymity: the games (GP v0.8.1 §6.4–§6.7, Appendix G)

Two games over an abstract Bandersnatch VRF suite (`VrfSuite`):

* `pairAnonExp`, Ring VRF **pair anonymity**: the hypothesis about the primitive (see the
  docstring of `PairAnonAdversary` for how it relates to ePrint 2023/002);
* `ticketAnonExp`, **Safrole ticket anonymity**: who owns a ticket, given the tickets extrinsic,
  seals, entropy signatures and audit signatures ($s_0$, $s_n(w)$, GP §17.3) of the honest
  validators.

`reduction` turns a ticket-anonymity adversary into a pair-anonymity one. The theorems are in
`SafroleProofs.Reduction`; what they cover is in `docs/security.md`, tier 2.
-/

open OracleSpec OracleComp ENNReal

namespace JAM.Safrole.Proofs

/-! ## The primitive: Bandersnatch Thin VRF and Ring VRF over one key pair (GP v0.8.1 App. G) -/

/-- An abstract Bandersnatch VRF suite with one key pair used by both the singly-contextualised
signature $\bssignaturebase{}_k^m\langle c\rangle$ (Thin VRF, 96 octets) and the Ring VRF proof
$\bsringproofbase{}_r^m\langle c\rangle$ (784 octets), as GP v0.8.1 App. G defines them through
the VRF-AD spec (Draft 35, §3 and §5). Only the honest prover's side; verification and output are
the model's `Crypto` (`bsVerify`, `bsOut`, `bsRingVerify`, `bsRingOut`). -/
structure VrfSuite where
  /-- Secret keys. -/
  SK : Type
  /-- Key generation: a secret key and its 32-octet public key $k_b$. -/
  keygen : ProbComp (SK × List UInt8)
  /-- Thin VRF signing: $\bssignaturebase{}_k^{m}\langle c\rangle$ for context `c` and message `m`. -/
  sign : SK → (c m : List UInt8) → ProbComp (List UInt8)
  /-- Ring VRF proving within the ring of public keys `ring` (the prover's key is in it). -/
  ringProve : (ring : List (List UInt8)) → SK → (c m : List UInt8) → ProbComp (List UInt8)

/-- Oracle queries to the `n` honest key holders. -/
inductive VrfQuery (n : ℕ) where
  | ringProve (j : Fin n) (ring : List (List UInt8)) (c m : List UInt8)
  | sign (j : Fin n) (c m : List UInt8)

/-- An oracle answering queries of type `Q` with `answer`, recording each query. -/
def loggedOracle {Q : Type} (answer : Q → ProbComp (List UInt8)) :
    QueryImpl (Q →ₒ List UInt8) (StateT (List Q) ProbComp) := fun q => do
  modify (· ++ [q])
  liftM (answer q)

/-- The honest key holders' answers. -/
def VrfQuery.answer {n : ℕ} (V : VrfSuite) (sks : Fin n → V.SK) : VrfQuery n → ProbComp (List UInt8)
  | .ringProve j ring c m => V.ringProve ring (sks j) c m
  | .sign j c m => V.sign (sks j) c m

/-- Answers uniform-sampling queries unchanged. -/
def unifPass {Q : Type} : QueryImpl unifSpec (StateT (List Q) ProbComp) :=
  fun q => liftM (unifSpec.query q : ProbComp _)

/-- The adversary's oracles: its own coins and the oracles `Q`. -/
abbrev AdvSpec (Q : Type) := unifSpec + (Q →ₒ List UInt8)

/-- Runs an adversary's computation against `answer`, extending the query log `log`. -/
def runAdv {Q : Type} (answer : Q → ProbComp (List UInt8)) {α : Type}
    (oa : OracleComp (AdvSpec Q) α) (log : List Q) : ProbComp (α × List Q) :=
  (simulateQ (unifPass (Q := Q) + loggedOracle answer) oa).run log

/-- Whether a query uses key `j` on input (context) `c`, in either the Thin VRF or the Ring VRF:
both give the same VRF output $\mathcal{Y}$ for the same key and context (Draft 35 §1.6.3), so
either would link the key to the challenge. -/
def VrfQuery.touches {n : ℕ} (j : Fin n) (c : List UInt8) : VrfQuery n → Bool
  | .ringProve j' _ c' _ => j' == j && c' == c
  | .sign j' c' _ => j' == j && c' == c

/-- **Pair anonymity of the Ring VRF** (the hypothesis about the primitive).

**An assumption stronger than the cited paper proves.** GP v0.8.1 App. G cites Burdges et al.,
"Ring Verifiable Random Functions and Zero-Knowledge Continuations", ePrint 2023/002 (version of
19 Oct 2023, read for this). The paper defines security as a UC functionality $\mathcal{F}_{rvrf}$
(§3, pp. 7–11) and anonymity by a single-challenge game, Definition 7 (p. 12): "D sends the query
(challenge, ring, (sk₀, pk₀), (sk₁, pk₁), in, ad). … the challenger samples randomly b ∈ {0,1}
and runs Gen_sign(ring, sk_b, pk_b, ad, in) → σ_b. It gives σ_b as a challenge to D."

* *The pair form is our inference, not the paper's statement.* In $\mathcal{F}_{rvrf}$ each honest
  (in, pkᵢ) gets an independent random anonymous key W and evaluation out (p. 8, "Honest Ring VRF
  Signature and Evaluation"); Lemma 1 (p. 14) proves Definition 7 for its Gen_sign; Theorems 1
  and 4 (pp. 14, 22) show the paper's two constructions realise $\mathcal{F}_{rvrf}$ in the
  random-oracle model under DDH and zero-knowledge, knowledge-sound NIZKs. Swapping the two
  challenge signatures then takes two Definition 7 hybrids: pair advantage ≤ 2·ε_Def7 plus the
  UC distinguishing gap, for the paper's constructions.
* *Not backed by the paper* (`docs/upstream-candidates.md`, v0.8.1-A87 and A88): (i) the Thin VRF
  signing oracle on the same keys: $\mathcal{F}_{rvrf}$ has only ring signatures, and its
  "Anonymity" paragraph (p. 12) covers only the reveal by signing the same input for another ring;
  (ii) the VRF-AD spec Draft 35's deterministic blinding factor
  (§4.1 step 2, App. A.4), where the paper's Gen_sign samples b fresh (Algorithm 1, line 3) and
  Lemma 1 uses the Pedersen commitment's perfect hiding; Draft 35's App. A.4 itself warns that it
  links two proofs with the same key, input/output pairs and additional data (the game below
  forbids that case); (iii) the w3f KZG ring proof that Draft 35 uses (§5), which the paper does
  not show zero-knowledge or knowledge sound. Draft 37 of the spec (2026-11-30, after the GP
  v0.8.1 tag, so not followed here) repeats the linkability warning in its §6 and adds that the
  ring proof needs fresh random zero-knowledge rows; as context only.

The adversary sees the `n` honest public keys and has signing and ring-proving oracles for every
honest key. It names a ring (which may contain keys of its own), a context `c` and message `m`
and two distinct honest keys `i₀ ≠ i₁` in the ring. It receives **both** keys' Ring VRF proofs on
`(c, m)`, ordered by the secret bit (`i_b`'s first), keeps its oracles, and guesses the bit. It
must never use `i₀` or `i₁` on context `c` in an oracle query (the VRF output is a deterministic
function of key and context, so such a query wins trivially); if it does, its output is replaced
by `false`. -/
structure PairAnonAdversary (n : ℕ) where
  St : Type
  choose : List (List UInt8) →
    OracleComp (AdvSpec (VrfQuery n)) (List (List UInt8) × List UInt8 × List UInt8 × Fin n × Fin n × St)
  guess : St → List UInt8 × List UInt8 → OracleComp (AdvSpec (VrfQuery n)) Bool

/-- The pair-anonymity experiment with challenge bit `b`. -/
def pairAnonExp {n : ℕ} (V : VrfSuite) (A : PairAnonAdversary n) (b : Bool) : ProbComp Bool := do
  let keys ← (Vector.ofFn (n := n) id).mapM fun _ => V.keygen
  let sks : Fin n → V.SK := fun j => keys[j].1
  let pks : List (List UInt8) := keys.toList.map (·.2)
  let ((ring, c, m, i₀, i₁, st), log₁) ← runAdv (VrfQuery.answer V sks) (A.choose pks) []
  let (j₀, j₁) := if b then (i₁, i₀) else (i₀, i₁)
  let π₀ ← V.ringProve ring (sks j₀) c m
  let π₁ ← V.ringProve ring (sks j₁) c m
  let (b', log) ← runAdv (VrfQuery.answer V sks) (A.guess st (π₀, π₁)) log₁
  let valid := i₀ != i₁ && ring.contains (pks.getD i₀.val []) && ring.contains (pks.getD i₁.val []) &&
    !log.any (fun q => q.touches i₀ c || q.touches i₁ c)
  return valid && b'

/-- The adversary's distinguishing advantage. -/
noncomputable def pairAnonAdvantage {n : ℕ} (V : VrfSuite) (A : PairAnonAdversary n) : ℝ≥0∞ :=
  𝒟[pairAnonExp V A false].boolDist 𝒟[pairAnonExp V A true]

/-! ## The Safrole game: who owns a ticket? (GP v0.8.1 §6.4–§6.7) -/

/-- What honest validators publish under Safrole, as oracle queries. Entry indices are `Fin 256`:
the context encodes $e$ in one octet, and every $e < n \le 256$ (`safrole_attempt_fits`). -/
inductive SafroleQuery (n : ℕ) where
  /-- A tickets-extrinsic entry (eq. `ticketsextrinsic`): validator `j`'s Ring VRF proof
      $\bsringproofbase{}^{[]}_{\gamma'_Z}\langle \mathsf{X}_T \frown \eta'_2 \mathbin{+\!\!+} e\rangle$. -/
  | ticket (j : Fin n) (ring : List (List UInt8)) (η : List UInt8) (e : Fin 256)
  /-- A ticket-mode seal (eq. `ticketconditiontrue`) over the unsigned header `h`. -/
  | ticketSeal (j : Fin n) (η : List UInt8) (e : Fin 256) (h : List UInt8)
  /-- A fallback seal (eq. `ticketconditionfalse`). -/
  | fallbackSeal (j : Fin n) (η : List UInt8) (h : List UInt8)
  /-- An entropy-source signature (eq. `vrfsigcheck`) on the seal's output `y`. -/
  | entropy (j : Fin n) (y : List UInt8)
  /-- An audit signature (GP §17.3) under the same Bandersnatch key: $s_0$ (eq. `initialaudit`,
      $x = \mathcal{Y}(\mathbf{H}_V)$) or $s_n(w)$ (eq. `latertranches`,
      $x = \mathcal{Y}(\mathbf{H}_V) \frown \mathcal{H}(w) \mathbin{+\!\!+} n$), with context
      $\mathsf{X}_U \frown x$ and empty message. Any `x` is allowed, so the oracle covers every audit
      context (`initialContext_audit`, `laterContext_audit`). -/
  | audit (j : Fin n) (x : List UInt8)

/-- The query as the VRF operation it is, with the model's contexts (`JAM.ticketContext`,
`JAM.Xfallback`, `JAM.Xentropy`, `JAM.Auditing.Xaudit`). -/
def SafroleQuery.toVrf {n : ℕ} : SafroleQuery n → VrfQuery n
  | .ticket j ring η e => .ringProve j ring (ticketContext η e.val) []
  | .ticketSeal j η e h => .sign j (ticketContext η e.val) h
  | .fallbackSeal j η h => .sign j (Xfallback ++ η) h
  | .entropy j y => .sign j (Xentropy ++ y) []
  | .audit j x => .sign j (Auditing.Xaudit ++ x) []

/-- Whether a query is validator `j`'s ticket, or ticket seal, for $(\eta, e)$. -/
def SafroleQuery.touches {n : ℕ} (j : Fin n) (η : List UInt8) (e : Fin 256) : SafroleQuery n → Bool
  | .ticket j' _ η' e' => j' == j && η' == η && e' == e
  | .ticketSeal j' η' e' _ => j' == j && η' == η && e' == e
  | _ => false

/-- **The ticket-anonymity adversary.** It sees the honest validators' Bandersnatch keys and may
ask any honest validator for tickets, seals, entropy signatures and audit signatures ($s_0$,
$s_n(w)$, GP §17.3) on entropy, headers and audit contexts of its choice. It names a ring
$\gamma'_P$ (with keys of its own if it likes), an entropy $\eta'_2$, an entry index $e$ and two
honest validators $i_0 \ne i_1$ in the ring, and receives both
validators' tickets-extrinsic entries for $(\eta'_2, e)$, `i_b`'s first. It must never obtain
`i₀`'s or `i₁`'s ticket or ticket seal for that $(\eta, e)$ through its oracles: the seal is
signed under the author's own key (eq. `ticketconditiontrue`), so the owner of a ticket is public
once it seals its slot. -/
structure TicketAnonAdversary (n : ℕ) where
  St : Type
  choose : List (List UInt8) →
    OracleComp (AdvSpec (SafroleQuery n)) (List (List UInt8) × List UInt8 × Fin 256 × Fin n × Fin n × St)
  guess : St → TicketProof × TicketProof → OracleComp (AdvSpec (SafroleQuery n)) Bool

/-- The honest validators' answers to Safrole queries: the Ring VRF or Thin VRF operation of
`toVrf`. -/
def SafroleQuery.answer {n : ℕ} (V : VrfSuite) (sks : Fin n → V.SK) (q : SafroleQuery n) :
    ProbComp (List UInt8) :=
  q.toVrf.answer V sks

/-- Forwards a Safrole adversary's queries to the VRF oracles, through `toVrf` (the reduction). -/
def toVrfComp {n : ℕ} {α : Type} (oa : OracleComp (AdvSpec (SafroleQuery n)) α) :
    OracleComp (AdvSpec (VrfQuery n)) α :=
  let fwdUnif : QueryImpl unifSpec (OracleComp (AdvSpec (VrfQuery n))) :=
    fun q => liftM ((AdvSpec (VrfQuery n)).query (Sum.inl q))
  let fwdVrf : QueryImpl (SafroleQuery n →ₒ List UInt8) (OracleComp (AdvSpec (VrfQuery n))) :=
    fun q => liftM ((AdvSpec (VrfQuery n)).query (Sum.inr q.toVrf))
  simulateQ (fwdUnif + fwdVrf) oa

/-- The Safrole ticket-anonymity experiment with bit `b`. The log and the forbidden queries are
the Safrole game's own (`SafroleQuery.touches`), not the VRF's. -/
def ticketAnonExp {n : ℕ} (V : VrfSuite) (A : TicketAnonAdversary n) (b : Bool) :
    ProbComp Bool := do
  let keys ← (Vector.ofFn (n := n) id).mapM fun _ => V.keygen
  let sks : Fin n → V.SK := fun j => keys[j].1
  let pks : List (List UInt8) := keys.toList.map (·.2)
  let ((ring, η, e, i₀, i₁, st), log₁) ← runAdv (SafroleQuery.answer V sks) (A.choose pks) []
  let (j₀, j₁) := if b then (i₁, i₀) else (i₀, i₁)
  let π₀ ← V.ringProve ring (sks j₀) (ticketContext η e.val) []
  let π₁ ← V.ringProve ring (sks j₁) (ticketContext η e.val) []
  let t₀ : TicketProof := { attempt := e.val, proof := ⟨π₀.toArray⟩ }
  let t₁ : TicketProof := { attempt := e.val, proof := ⟨π₁.toArray⟩ }
  let (b', log) ← runAdv (SafroleQuery.answer V sks) (A.guess st (t₀, t₁)) log₁
  let valid := i₀ != i₁ && ring.contains (pks.getD i₀.val []) &&
    ring.contains (pks.getD i₁.val []) &&
    !log.any (fun q => q.touches i₀ η e || q.touches i₁ η e)
  return valid && b'

/-- The ticket-anonymity advantage. -/
noncomputable def ticketAnonAdvantage {n : ℕ} (V : VrfSuite) (A : TicketAnonAdversary n) : ℝ≥0∞ :=
  𝒟[ticketAnonExp V A false].boolDist 𝒟[ticketAnonExp V A true]

/-- The reduction: the same adversary, its queries translated to VRF queries
(`SafroleQuery.toVrf`) and its challenge to the context `ticketContext η e`. -/
def reduction {n : ℕ} (A : TicketAnonAdversary n) : PairAnonAdversary n where
  St := A.St × Fin 256
  choose pks := do
    let (ring, η, e, i₀, i₁, st) ← toVrfComp (A.choose pks)
    return (ring, ticketContext η e.val, [], i₀, i₁, (st, e))
  guess := fun (st, e) (π₀, π₁) =>
    toVrfComp (A.guess st ({ attempt := e.val, proof := ⟨π₀.toArray⟩ },
                           { attempt := e.val, proof := ⟨π₁.toArray⟩ }))

end JAM.Safrole.Proofs
