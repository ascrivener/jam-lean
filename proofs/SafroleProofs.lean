import SafroleProofs.Games
import SafroleProofs.Context
import SafroleProofs.Reduction

/-!
# Safrole ticket anonymity (GP v0.8.1 §6.7, Appendix G; `docs/security.md`, tier 2)

`JAM.Safrole.Proofs.ticketAnonymity`: until its slot is sealed, nobody can tell which of two
honest validators in the ring owns a ticket, under the explicit hypothesis that the Ring VRF has
pair anonymity against the named reduction (`SafroleProofs.Games`, `PairAnonAdversary`, for how
that hypothesis relates to ePrint 2023/002). The reduction is tight (`ticketAnonAdvantage_eq`).
-/
