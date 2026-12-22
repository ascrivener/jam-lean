import SafroleProofs.Games
import SafroleProofs.Context

/-!
# Safrole ticket anonymity reduces to Ring VRF pair anonymity

`ticketAnonExp V A b` and `pairAnonExp V (reduction A) b` are the same computation
(`ticketAnonExp_eq`): running the Safrole adversary through the query translation
`SafroleQuery.toVrf` maps its query log (`runAdv_toVrfComp`), and by context separation a
Safrole query touches validator `j`'s ticket at $(\eta, e)$ exactly when its VRF query touches
`j` on `ticketContext η e` (`touches_toVrf`). Hence `ticketAnonymity`.
-/

open OracleSpec OracleComp ENNReal

namespace JAM.Safrole.Proofs
open JAM

/-- Translating a Safrole adversary's queries to VRF queries maps its query log. -/
theorem runAdv_toVrfComp {n : Nat} (V : VrfSuite) (sks : Fin n → V.SK) {α : Type}
    (oa : OracleComp (AdvSpec (SafroleQuery n)) α) (log : List (SafroleQuery n)) :
    runAdv (VrfQuery.answer V sks) (toVrfComp oa) (log.map SafroleQuery.toVrf) =
      (fun p => (p.1, p.2.map SafroleQuery.toVrf)) <$> runAdv (SafroleQuery.answer V sks) oa log := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure a => simp [runAdv, toVrfComp]
  | query_bind t k ih =>
    rcases t with t | q
    · simp only [runAdv, toVrfComp] at ih ⊢
      simp only [simulateQ_bind, QueryImpl.simulateQ_add_query_left, StateT.run_bind, unifPass]
      simp [unifPass, ih]
    · simp only [runAdv, toVrfComp] at ih ⊢
      simp only [simulateQ_bind, QueryImpl.simulateQ_add_query_right, StateT.run_bind, loggedOracle]
      simp [loggedOracle, SafroleQuery.answer]
      simp only [show List.map SafroleQuery.toVrf log ++ [q.toVrf] =
        (log ++ [q]).map SafroleQuery.toVrf by simp, ih]


/-- `ticketContext_eq_iff` for `==`. -/
theorem ticketContext_beq {η η' : List UInt8} {e e' : Fin 256} :
    (ticketContext η' e'.val == ticketContext η e.val) = (η' == η && e' == e) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.and_eq_true]
  exact ticketContext_eq_iff

/-- A Safrole query touches `j`'s ticket at $(\\eta, e)$ iff its VRF query touches `j` on
`ticketContext η e` (by `contextSeparation`). -/
theorem touches_toVrf {n : Nat} (q : SafroleQuery n) (j : Fin n) (η : List UInt8) (e : Fin 256) :
    q.toVrf.touches j (ticketContext η e.val) = q.touches j η e := by
  cases q with
  | ticket j' ring η' e' =>
    simp only [SafroleQuery.toVrf, VrfQuery.touches, SafroleQuery.touches]
    by_cases hj : j' = j
    · simp [hj, ticketContext_beq]
    · have : (j' == j) = false := by simpa using hj
      simp [this]
  | ticketSeal j' η' e' h =>
    simp only [SafroleQuery.toVrf, VrfQuery.touches, SafroleQuery.touches]
    by_cases hj : j' = j
    · simp [hj, ticketContext_beq]
    · have : (j' == j) = false := by simpa using hj
      simp [this]
  | fallbackSeal j' η' h =>
    simp only [SafroleQuery.toVrf, VrfQuery.touches, SafroleQuery.touches]
    simp [Ne.symm (ticketContext_ne_fallback η η' e.val)]
  | entropy j' y =>
    simp only [SafroleQuery.toVrf, VrfQuery.touches, SafroleQuery.touches]
    simp [Ne.symm (ticketContext_ne_entropy η y e.val)]
  | audit j' x =>
    simp only [SafroleQuery.toVrf, VrfQuery.touches, SafroleQuery.touches]
    simp [Ne.symm (ticketContext_ne_audit η x e.val)]

/-- `runAdv` of a computation followed by a pure map. -/
theorem runAdv_bind_pure {Q : Type} (answer : Q → ProbComp (List UInt8)) {α β : Type}
    (oa : OracleComp (AdvSpec Q) α) (f : α → β) (log : List Q) :
    runAdv answer (oa >>= fun x => pure (f x)) log =
      (fun p => (f p.1, p.2)) <$> runAdv answer oa log := by
  simp [runAdv]

/-- `runAdv_toVrfComp` from the empty log. -/
theorem runAdv_toVrfComp_nil {n : Nat} (V : VrfSuite) (sks : Fin n → V.SK) {α : Type}
    (oa : OracleComp (AdvSpec (SafroleQuery n)) α) :
    runAdv (VrfQuery.answer V sks) (toVrfComp oa) [] =
      (fun p => (p.1, p.2.map SafroleQuery.toVrf)) <$> runAdv (SafroleQuery.answer V sks) oa [] :=
  runAdv_toVrfComp V sks oa []

/-- The Safrole experiment is the pair-anonymity experiment of the reduction. -/
theorem ticketAnonExp_eq {n : Nat} (V : VrfSuite) (A : TicketAnonAdversary n) (b : Bool) :
    ticketAnonExp V A b = pairAnonExp V (reduction A) b := by
  unfold ticketAnonExp pairAnonExp reduction
  simp only [runAdv_bind_pure, runAdv_toVrfComp_nil, runAdv_toVrfComp, map_eq_bind_pure_comp,
    bind_assoc, pure_bind, List.any_map, Function.comp_def, touches_toVrf]

/-- The two experiments are the same computation. -/
theorem ticketAnonAdvantage_eq {n : Nat} (V : VrfSuite) (A : TicketAnonAdversary n) :
    ticketAnonAdvantage V A = pairAnonAdvantage V (reduction A) := by
  simp only [ticketAnonAdvantage, pairAnonAdvantage, ticketAnonExp_eq]

/-- **Ticket anonymity reduces to Ring VRF pair anonymity**, tightly: a Safrole adversary's
advantage is at most that of `reduction A` in the primitive's game (in fact equal,
`ticketAnonAdvantage_eq`). -/
theorem ticketAnon_le_pairAnon {n : Nat} (V : VrfSuite) (A : TicketAnonAdversary n) :
    ticketAnonAdvantage V A ≤ pairAnonAdvantage V (reduction A) :=
  (ticketAnonAdvantage_eq V A).le

/-- **Safrole ticket anonymity** (GP v0.8.1 §6.7) under the explicit hypothesis that the Ring
VRF's pair anonymity holds with advantage at most `ε` against the named `reduction A`: an
assumption, not an axiom, and stronger than ePrint 2023/002 proves (`PairAnonAdversary`). Until a
ticket's slot is sealed, nobody can tell which of two honest validators in the ring owns it. -/
theorem ticketAnonymity {n : Nat} (V : VrfSuite) (A : TicketAnonAdversary n) (ε : ℝ≥0∞)
    (hpair : pairAnonAdvantage V (reduction A) ≤ ε) : ticketAnonAdvantage V A ≤ ε :=
  (ticketAnon_le_pairAnon V A).trans hpair

end JAM.Safrole.Proofs
