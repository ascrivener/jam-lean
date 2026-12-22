# Independent review of jam-lean's security claims (tiers 1 and 2)

Reviewed at `main` = `4bbc65e` (2026-12-22) by an independent session that did not write the
proofs or the docs. The review changed nothing; its findings are for a separate fix. The only
file added with this report is the simulation `scripts/audit_escape_sim.py` (issue 1).

## What was done, and what was not

- **Built and checked.** `scripts/fetch-lake.sh --force`, then `proofs/`: `lake build` succeeded
  (18637 jobs). `lake env lean CheckAxioms.lean`: 432 declarations, only propext, Classical.choice,
  Quot.sound. `scripts/CheckAxiomsModel.lean` at the root: 10167 declarations, same three axioms
  (the tier-1 modules are imported by `JAM.lean`, so they are covered). `#print axioms` on
  `audit_escape_tranche0_full`, `audit_escape_adaptive_full`, `ticketAnonymity`,
  `contextSeparation`: the same three. A grep of `proofs/` and `JAM/Theorems/Security/` finds no
  `sorry`, `native_decide`, `bv_decide`, `implemented_by`, `partial def`, `axiom` or `@[csimp]`.
- **Tier 2**: every statement read in full against its docstring, `docs/security.md` and
  `docs/whats-proven.md`; proofs read for the audit theorems. Witness instances compiled in scratch
  Lean (not committed).
- **Tier 1**: every listed theorem's *statement* compared with its row in `security.md`. I did
  **not** re-audit the model definitions the statements rest on (`guarantorSet`, `Supervises`,
  `Accumulated`, `decodeState`, …) or the proofs; the kernel checked those.
- **Numbers** recomputed in Python (scratch, not committed), and the crash attack simulated
  (`scripts/audit_escape_sim.py`).
- **Citations.** GP v0.8.1 `.tex` read directly (auditing, safrole, bandersnatch, judgments,
  definitions). VRF-AD spec Draft 35 at `181aba2` read directly. ELVES (ePrint 2024/961, version
  dated June 14, 2024) and the ring-VRF paper (ePrint 2023/002, October 19, 2023) read from the
  PDFs Adam uploaded (eprint.iacr.org refuses automated fetches). Results in "Citations" at the end.

## Summary

No theorem is false and no hypothesis is contradictory. No statement was found to say something
materially different from its docstring. The issues are in what the docs say *around* the
theorems. Ordered by severity:

| # | Where | Severity | One line |
|---|---|---|---|
| 1 | security.md "close to tight" + A86 + whats-proven | **overstated doc** (the tightness sentence is a wrong claim) | The 9.6·10⁻⁵ simulation matches only an adversary outside the theorem's own budget. Inside it the attack peaks near 1.7·10⁻⁵. A86's "about 1/9000, falls short of ELVES's 1/20001" is a statement about the bound, not about GP. |
| 2 | security.md, Games.lean docstring, A88 | **wrong citation / overstated** | Draft 35 has no "App. B.2" on blinding; it is §4.1 step 2 and App. A.4. A.4 of Draft 35 itself already carries the linkability warning that the docs present as new in Draft 37. |
| 3 | `ticketAnonExp` oracles, A87 | **missing caveat** | The same Bandersnatch key also signs the audit VRFs `s_0`, `s_n(w)` (§17.3, context `X_U`), which validators publish. The Safrole game has no oracle for them. |
| 4 | `audit_escape_adaptive`, `audit_escape_tranche0` | **missing caveat** | The event is "audited in the view at one fixed tranche T". The security event is "audited at some tranche". The proof supports the stronger event; the statement does not give it. |
| 5 | security.md "With β = 0 … without H2" | **overstated doc** | With β = 0, `hV2` at n = 0 is H2. The bound is not "without H2". |
| 6 | H2 / `hV2` described as a pure network assumption | **missing caveat** | They also assume the auditor fetches, reconstructs and evaluates the bundle within one tranche (8 s). |
| 7 | security.md "How to read them", tier 1 | **missing caveat** | "Credits a work report to a guarantor who did not sign it" also needs Blake2b collision resistance: the signature is over `X_G ⌢ H(r)`. |
| 8–16 | various | nit | Listed below. |

## Tier 2: audit soundness

### `no_honest_tranche0_of_audited`: OK
Statement matches. H1–H3 and `hmal` all appear and all are used. Note (nit 8): `hmal`
(`3(V − |H|) ≤ V`) is far stronger than this lemma needs; the proof only uses
`3(V − |H|) ≤ 2V`. Weakening is allowed without asking.

### `missCount_le`, `prob_no_honest_tranche0_le`: OK
The probability space is `Measure.uniformOfFinset` on `Fin V → Fin C → Fin 2³²`, all validators'
draws, as described. `q`, `c`, `w` and `H` are quantified outside the measure, so the report and
the honest set are fixed before the draws, as the docs say. `eps0` is the documented product.

### `audit_escape_tranche0`, `_full`: OK, with caveats 4 and 6
- Quantifier order is as claimed: `view` is a function of the draws, constrained only by H1–H3 for
  every draw. It can be adversarial in every other respect (for example `A_n = ∅` for `n ≥ 1`).
- Not vacuous: the witness view (everything announced, every negative judgment present, no
  positive judgment) satisfies H1–H3 for all draws; compiled in scratch Lean.
- "Bad report" is not a hypothesis. Badness enters only through H2 and H3. The docstring says so.
- Numbers: ε₀(341) = 0.97067449 ≤ 0.9707 ✓. 0.9707⁶⁸² = 1.556·10⁻⁹ < 2⁻²⁹ = 1.863·10⁻⁹ ✓
  ("about 1.5·10⁻⁹": the exact ε₀⁶⁸² is 1.53·10⁻⁹, the proved 0.9707⁶⁸² is 1.56·10⁻⁹). `eps0 2 = 0` ✓.
- GP check: `a_0` is the first ten of `F(q, Y(s_0))`; `U(w)` as in `Audited` with `n ≤ current`
  (reading 1, documented) ✓.

### `chain_subset_ann`, `escape_of_audited`, `sum_F_succ_le`, `sum_F_zero_le`: OK
I re-derived the argument by hand: E[x^|chain₀|] ≤ (ε₀ + (1−ε₀)x)^(|H|−β) per uncrashed validator,
and E[x^|chain_{n+1}| | past] = (1 − p_k(1−x))^|A| ≤ x^k with |A| ≥ |H| − β. It is the proof's
argument and it is right.

### `audit_escape_adaptive`, `_full`: statement OK; issues 1, 4, 5, 6
- **Adversary power is at least what is claimed.** `hpred` lets `crashed n` depend on *all* draws
  before tranche n, including honest validators' unrevealed ones, and not on tranche n's. A
  validator in `ann n` can be in `crashed (n+1)`: crash-right-after-announce is expressible.
  Byzantine validators are unconstrained (they only appear through the view). `crashed 0` is forced
  constant, which is right.
- **Not degenerate.** Hypotheses are jointly satisfiable with any constant crash set of ≤ β
  validators (compiled in scratch Lean, taking x = 1). An adaptive crash set (crash `chain n`
  while budget lasts) also satisfies `hpred`, by `chain_update`.
- GP check: `a_n(w)` is `|κ|/(65536·F) · E₂⁻¹(Y(s_n(w))₀…₊₂) < |A_{n−1}(w) \ J_⊤(w)|`, strict, F = 2;
  `laterSelected` decides exactly that ✓. `pLater(1023, 1) = 129/65536 = ⌈2¹⁷/1023⌉/2¹⁶` ✓.
- Every hypothesis in the statement is listed in security.md (`hmono`, `hbudget`, `hpred`, `hA0`,
  `hAn`, `hV1`–`hV3`, `hmal`, `hx`), and every listed assumption is in the statement.
- Numbers: 0.9707 + 0.0293·0.55 = 197363/200000 ✓; (…)⁶⁸² = **1.172·10⁻⁴** < 2⁻¹³ = 1.2207·10⁻⁴ ✓
  (docs say ≈ 1.16·10⁻⁴, nit 9). (10221/10230)⁶⁸² = 0.5487 ≤ 0.55 ✓. Poisson fixed point
  q = e^(−(4/3)(1−q)) = **0.5456** (docs: 0.5451), bound at q = **1.063·10⁻⁴** (docs: 1.05·10⁻⁴).
  s₀ = 1023·(1−ε₀) = 30.0 ✓. q^(s₀/2) = 1.13·10⁻⁴ ≈ 1/8850 ✓. F = 2/ln(1/q) = 3.30, so
  s₀ ≥ **32.7** for 1/20001 (docs: 3.29 and 32.6; nit 9).

#### Issue 1 (top): "close to tight" and A86 rest on an adversary the theorem excludes
security.md: "The bound is close to tight: a simulation (2·10⁶ runs, not part of the proofs) of the
attack of §6.3.3, which crashes every honest auditor as it announces, escapes in about 9.6·10⁻⁵ of
runs." whats-proven.md repeats "close to tight (upstream observation v0.8.1-A86)", and A86 says "a
simulation of the attack gives ≈ 9.6·10⁻⁵ … GP's tranche 0 gives about 1/9000".

I reproduced 9.6·10⁻⁵ (got 9.7·10⁻⁵: 194 escapes in 2·10⁶ runs), but **only** with 682 validators drawing in
every tranche *and* an unbounded crash budget. That is 341 Byzantine validators plus tens of
crashes: α + β > 341, which `hmal` forbids (and ELVES's α + β ≤ γ forbids too). The bound is the
same accounting: it charges the adversary |H| − β drawing validators from tranche 0 on, as if the
whole crash budget were already spent.

Inside the budget (α = 341 − β Byzantine, β crashes, so 682 + β honest draw at tranche 0), the
same attack gives, in 2·10⁶ runs each:

| β | 5 | 10 | 15 | 20 | 30 | 40 | 60 | 100 | 171 | 341 |
|---|---|---|---|---|---|---|---|---|---|---|
| escapes | 3 | 4 | 15 | 20 | 39 | 27 | 17 | 1 | 0 | 0 |
| rate | 1.5·10⁻⁶ | 2.0·10⁻⁶ | 7.5·10⁻⁶ | 1.0·10⁻⁵ | 1.95·10⁻⁵ | 1.35·10⁻⁵ | 8.5·10⁻⁶ | 5·10⁻⁷ | 0 | 0 |

and around the peak, in 2·10⁷ runs each:

| β | 25 | 30 | 35 | 40 |
|---|---|---|---|---|
| escapes | 272 | 292 | 322 | 305 |
| rate | 1.36·10⁻⁵ | 1.46·10⁻⁵ | 1.61·10⁻⁵ | 1.53·10⁻⁵ |

To reproduce (seeded, Python standard library only; the script's docstring states the attack):

```
python3 -I scripts/audit_escape_sim.py --mode unbudgeted --runs 2000000 --seed 1
python3 -I scripts/audit_escape_sim.py --mode budget --runs 2000000 --seed 1 --beta 5 10 15 20 30 40 60 100 171 341
python3 -I scripts/audit_escape_sim.py --mode budget --runs 20000000 --seed 1 --beta 25 30 35 40
python3 -I scripts/audit_escape_sim.py --mode budget --runs 20000000 --seed 2 --beta 30 36
python3 -I scripts/audit_escape_sim.py --mode budget --runs 20000000 --seed 3 --beta 30 36
```

Seed 1 turned out to be a low draw (about two standard deviations). Seeds 2 and 3 give 339 and 318
escapes at β = 30, and 344 and 337 at β = 36. Pooled: 1.58·10⁻⁵ at β = 30 (949 escapes in 6·10⁷
runs) and 1.70·10⁻⁵ at β = 36 (681 in 4·10⁷). The fix's exact computation of the same process
(`scripts/escape_exact.py`, written independently) gives 1.65·10⁻⁵ and 1.73·10⁻⁵; the two agree
within sampling noise.

The peak is about 1.7·10⁻⁵ (≈ 1/60000) near β = 36, roughly 7× below the
bound. The attack
has no other freedom: every honest announcer must be crashed, or its negative judgment blocks U.
So for the adversary the theorem is about:
- "close to tight" is not supported; the bound is loose by about 7× against this attack;
- A86's "GP's tranche 0 gives about 1/9000 instead of 1/20001" compares *Lemma 3's sufficient
  condition* with GP's parameters. It does not show GP's actual escape probability exceeds
  1/20001; the simulated attack is below it. A86 is headed "quantified observation" and is the
  kind of row that gets sent upstream, so this matters.

ELVES says as much about its own bound. Lemma 3's proof (p. 14) models the honest auditors per
tranche "pessimistically … because the fraction of honest parties remains above (1 − γ) throughout
the attack", and §6.3.3 (p. 13) says "We benefit the adversary by assuming that it wins whenever
the total number of assignments is finite, even if this number is arbitrarily large", while "the
adversary wins only [if] its budget to crash corrupt is not extinguished by the time this chain
reaction stops". So Lemma 3 is a sufficient condition that ignores the budget, and matching it is
not evidence of tightness.

A second point against "falls slightly short": ELVES's own instantiation for ε = 1/20001 at
γ = 1/3 uses s_δ = 2.0794 (§9, Table 1 and p. 20), not 2. Then λ = ln 4, q = 1/2, F = 3.0 and
Lemma 3 needs s₀ ≥ 3·ln 20001 = 29.7, which GP's s₀ ≈ 30.0 meets. The shortfall A86 reports
(32.7 against 30) appears only at s_δ = 2 exactly, and GP's effective rate is 129/65536·1023 =
2.014 per no-show. The margin either way is within these roundings.

Caveats on my side: the simulation is mine, not the repo's (I found no simulation script in the
repo to compare, so the docs' 9.6·10⁻⁵ is matched only by figure); it models tranche 0 as Bernoulli(1 − ε₀) per validator; and a smarter attack than
"crash every announcer" is not excluded by a simulation.

Proposed fix (Adam's call, changes what is claimed): reword security.md, whats-proven.md and A86 to
say the bound matches ELVES Lemma 3's accounting and the simulation of the *unbudgeted* attack, and
add the in-budget figure; in A86 say "Lemma 3's sufficient condition is not met (s₀ ≈ 30 < 32.7)"
instead of "gives about 1/9000". The simulation is committed with this report so the figures are
reproducible. A sharper theorem (crashed validators leave the drawing set only when crashed) is a
new line of work.

#### Issue 4: the event is fixed-tranche
`{ω | Audited V (view ω) T (reportHash w)}` is "the view at tranche T says audited". A validator
votes to finalize the first time U holds, so the event that matters is "∃ t ≤ T, the view at t
says audited at t". The theorem does not state that: `hV1` asks for the announcements of *all*
tranches ≤ T to be in the view, so an earlier view cannot be plugged in, and applying the theorem
per t and summing costs a factor T. The proof supports the stronger event: the chain is absorbing
at ∅, so the per-tranche escape events are nested in the one the proof bounds. Same remark for
`audit_escape_tranche0` (`current` is fixed), where the fix is immediate because the bounding event
does not depend on `current`.
Proposed fix: either a line in "What it does not prove", or a strengthening with
`view : ℕ → Draws → View` and the event `∃ t ≤ T, Audited V (view t ω) t h` (an addition that
weakens nothing).

#### Issue 5: "without H2"
security.md: "With β = 0 the condition on x is vacuous, x = 0 is allowed, and the bound is
ε₀(C)^|H|, the tranche-0 bound, without H2." With β = 0 nobody is crashed, and `hV2` at n = 0 reads
"an honest tranche-0 announcer's negative judgment is in the view once T ≥ 1", which is H2.
Proposed fix: "…the tranche-0 bound, with `hV2` in place of H2 (the same assumption when nobody
crashes)".

#### Issue 6: H2 and `hV2` are more than network assumptions
Both say an honest auditor's negative judgment is in the view by the next tranche. That needs
delivery within Δ **and** that the auditor fetched one third of the chunks, reconstructed the
bundle and re-executed it inside one tranche (8 s; refine is allowed 5 s of gas alone, and
`G_R` is "equivalent to 5 s"). An honest auditor that is merely slow is a no-show that the theorem
treats as impossible unless it is counted against β. security.md classes H2 as "a network
assumption … with Δ below one tranche".
Proposed fix: name the computation and availability part in the H2 and `hV2` bullets.

### A86: see issue 1. The other numbers in the row check out (q ≈ 0.545, "about 20 lineages", s₀ ≈ 30).

## Tier 2: Safrole ticket anonymity

### `ticketAnonymity`, `ticketAnon_le_pairAnon`, `ticketAnonAdvantage_eq`, `ticketAnonExp_eq`: OK
- The statement is exactly what the docs say: a hypothesis about `reduction A` only, and the two
  experiments are *equal* as computations. The docs are candid that the content is the query
  translation plus context separation. `boolDist` is |Pr[exp₀ = true] − Pr[exp₁ = true]|.
- Game vs description: oracles, ring chosen by the adversary, both proofs returned in bit order,
  `valid` computed from the full log at the end, forbidden queries = `i₀`/`i₁`'s ticket or ticket
  seal at the challenge (η, e). All as described. Contexts match GP (`X_T ⌢ η ++ e` with empty
  message for tickets; seal over the unsigned header; `X_F ⌢ η`; `X_E ⌢ y`).
- No trivial win found in `pairAnonExp`: `touches` ignores the ring and the message, so the
  adversary cannot get `i_b` on the challenge context under another ring or another message,
  through either oracle. So the hypothesis is not obviously false for a real scheme.
- The hypothesis cannot be discharged in the repo (the prover is abstract); stated.
- Nit 10: the theorems say nothing about the reduction's cost. `reduction A` makes the same
  queries as `A`, but "tight" is proved for advantage only. One clause in security.md would do.

### `contextSeparation`: OK, nit 11
security.md says the three kinds of context "never coincide". The theorem proves ticket ≠ fallback
and ticket ≠ entropy, and injectivity of the ticket context. Fallback ≠ entropy (`X_F ⌢ η` vs
`X_E ⌢ y`) is true (octet 4) but not in the theorem, and not needed by the reduction. Reword, or
add the conjunct.

### Issue 3: audit signatures are published under the same key
GP §17.3: `s_0 ∈ bssignature_{κ_v,b}⟨X_U ⌢ Y(H_V)⟩` and `s_n(w)` likewise, and "we publish a signed
statement … together with evidence of the VRF signature". So honest validators publish Thin VRF
signatures with context `$jam_audit…` under the Bandersnatch key that makes their tickets.
`SafroleQuery` ("what honest validators publish under Safrole") has ticket, ticketSeal,
fallbackSeal and entropy only, so `ticketAnonExp` gives the adversary less than the real protocol
does. security.md's plain-words reading ("nobody can tell…") and A87 ("Thin VRF signatures (seals,
entropy)") both omit it. It is not listed under "What it does not prove".
The gap is cheap to close: `pairAnonExp`'s `sign` oracle already covers any context, and
`$jam_audit` differs from `$jam_ticket_seal` at the same octet 4.
Proposed fix: add an `audit` constructor to `SafroleQuery` with the two `X_U` contexts and one more
`ticketContext_ne_…` lemma (changes the game, so Adam's call), or list it as not covered; and add
"audit" to A87's list.

### Issue 2: the Draft 35 citation
Read at `davxy/bandersnatch-vrf-spec@181aba2`, `specification.md` ("12 Aug 2026 - Draft 35"):
- Blinding is §4.1 step 2 (`b ← blinding(x, T.fork())`) and **Appendix A.4** "Blinding Factor
  Generation". Appendix B is "Behavior with Zero I/O Pairs" and has no B.2. security.md, the
  `PairAnonAdversary` docstring and A88 all cite "App. B.2". (If they cite the PDF's numbering, say
  so; the markdown at the named commit does not match.)
- A.4 of **Draft 35** already has a "Linkability warning": two Pedersen proofs with the same key,
  I/O pairs and additional data give the same blinded key, and "Applications that require
  unlinkability across repeated proofs on the same inputs should generate b as a fresh uniformly
  random scalar". security.md and A88 present this as something Draft 37 adds "in its new §6",
  "as context only". The warning is in the draft GP cites, which strengthens A88 rather than
  weakening it, but the row as written is inaccurate. I did not read Draft 37.
- §1.6.3 (same output for a key and input across Tiny, Thin and Pedersen VRF) ✓ as cited.
- I could not confirm from GP's bibliography which draft v0.8.1 cites (`refs.bib` not found at the
  path I tried); taken from the repo.
Proposed fix: correct the appendix reference in the three places; reword the Draft 37 sentence.

### A87: OK apart from issue 3. Its quotations of ePrint 2023/002 are verified (below).
### A88: see issue 2. Its quotations of ePrint 2023/002 are verified (below).

## Tier 1 (statements vs `security.md` rows)

All rows match their Lean statements unless noted. "No hypothesis beyond the block being accepted"
is true where claimed.

- **Authorization** (`guarantees_authorized`, `guaranteeClaims_valid`, `assurances_authorized`,
  `assuranceClaims_valid`, `verdicts_authorized`, `offences_authorized`, `judgmentClaims_valid`,
  `offenceClaims_valid`, `verdict_has_honest_judge`, `seal_authorized`, `sealClaims_valid`): OK.
  `verdict_has_honest_judge`'s `bad` is a list of indices (duplicates only strengthen `hbad`); the
  counting is right (2n/3 + 1 > n/3).
  - **Issue 7** (missing caveat). "a polynomial-time classical adversary cannot get a block
    accepted that credits a work report to a guarantor who did not sign it" needs Blake2b
    collision resistance as well as Ed25519 unforgeability: the triple is over `X_G ⌢ H(r)`. The
    sentence before it is exact ("never signed X_G ⌢ H(r)"). Same for judgments (`X_v ⌢ r` with r
    a hash).
- **Isolation and accounting** (`psiA_isolation`, `psiA_modified_sound`, `psiA_privileges`,
  `psiA_conserves`, `accPar_isolation`, `accPar_conserves`, `psiA_zero`, `new_no_overwrite`,
  `block_isolation`, `block_no_mint`, `accSeq_*`): OK. `IdRoom` is taken at `min g (2⁶⁴−1)` in the
  Ψ_A theorems; `hpart`, `BlockRoom`, `hsc` are in the statements as described.
- **State root** (`stateRoot_binding`, `extractState_valid`, `extractRoot_valid`, `root_binding`,
  `serialize_injective`, `serialize_keys`): OK.
  - Nit 12: no theorem or test in the repo exhibits a canonical state, so non-vacuity of
    `State.Canonical` (and `Header.Canonical`, `Extrinsic.Canonical`) rests on the conformance
    traces (decode, then matching roots), which is strong evidence but not a check of
    `decodeState p σ.serialize = .ok σ`. A test asserting it on one trace's state would close this.
    I did not construct one.
- **Bad work** (`newly_judged_cleared`, `judged_permanent`, `culprits_punished`,
  `offender_never_guarantees`, `newly_bad_has_honest_judge`, `bad_has_honest_judge`): OK.
  - Nit 13: the row for `newly_bad_has_honest_judge` in security.md, and the docstrings of
    `HonestlyJudgedBad` and `newly_bad_has_honest_judge`, say the judge signed "X_I ⌢ r". In GP,
    X_I is `$jam_announce` (§17.3). The Lean uses `Xinvalid` (`$jam_invalid`, X_⊥), which is right.
    Symbol error in the prose only.
- **Chain** (`encode_injective`, `header_binding`, `chain_binding`, `chain_binding_length`,
  `extractChain_valid`, `chain_states_binding`, `extrinsic_binding`, `extractExtrinsic_valid`,
  `blocks_binding`, `importBlockWith_header`): OK.
  - Nit 14: `importBlockWith_header`'s parent clause is conditional on a retained header existing
    (`∀ q, chain.ancestors.getLast? = some q → …`). The row says "has H_P the hash of the last
    retained header"; add "when one is retained".
- **Cost** (`psiA_gasUsed_le`, `psiA_xferCost_le`, `accPar_gas`, `accSeq_gas`, `block_gas`,
  `block_gas_burned`, `psi_steps`, `codeSize_le`, `extrinsic_bounds`): OK. Constants recomputed from
  GP v0.8.1: G_A = 47·10⁶, G_T = 16.45·10⁹, G_T − G_A·C = 423·10⁶ ✓, C_T = 575 ✓; the χ_z example
  (g ≈ 32.03·10⁹) ✓.

### A89 and the "Rounds that cost little gas" section: OK, nits 15–16
g/731 = 2.25·10⁷ rounds ✓; G_A/731 = 64.3k ✓; break-even 155 ns ✓.
- Nit 15: 0.7 ms × 2.25·10⁷ rounds is 4.4 h, not "about 3 h" (0.02 ms gives 7.5 min ✓). If the 3 h
  is a measurement at a different round count, say so.
- Nit 16: A89 writes the costs as 𝖬_T and 𝖬_G; GP and security.md call the transfer cost C_T
  (`\CgasT = 575`).
- The per-round timings (0.02–0.7 ms, "five independent implementations") and the Matrix
  acknowledgement are not something I could check.

## Remaining nits

8. `hmal` is stronger than `no_honest_tranche0_of_audited` and `escape_of_audited` need
   (`≤ 2V` suffices there). It is needed for the 682 in the `_full` theorems.
9. Rounding: 1.16·10⁻⁴ → 1.17·10⁻⁴; x* 0.5451 → 0.5456; 1.05·10⁻⁴ → 1.06·10⁻⁴; 3.29 → 3.30;
   32.6 → 32.7. All inequalities still hold.
10. Reduction cost not stated (Safrole).
11. `contextSeparation` wording (above).
17. (withdrawn: `Soundness.lean` cites ELVES §8 and security.md §9 for the non-negligible ε; both
    are right, Corollary 1 is in §8 and the 1/20001 is derived from it in §9.)
18. whats-proven.md says `audit_escape_adaptive` is "against ELVES's adversary" and only later in
    the sentence excludes crashes within a tranche. Say "a restriction of ELVES's adversary" up
    front.

## Citations (checked against the uploaded PDFs)

**ELVES, ePrint 2024/961, June 14, 2024. All quotations and page references in security.md, the
Lean docstrings and A86 are correct.**
- p. 3: "for ε = 2⁻⁶⁰ and 33% of corruptions, the expected committee size is at most 466" ✓.
- §2 (p. 4): "α + β ≤ γ, where γ < 1/3 is a fixed corruption bound" ✓ (strict; a footnote says the
  protocol handles up to 1/3 "with decreased performance", and §9 instantiates γ = 1/3).
- §4 (p. 8): static active corruptions, crash corruptions "fully adaptively", "The adversary does
  not have access to the internal state of crashed parties" ✓.
- §4.1 (p. 8), F_flood property 1: "If any party P that is honest at time τ inputs a message m …
  it gets delivered to all other parties that are honest by time τ + ∆" ✓. So delivery of an
  announcement whose sender crashes right after is as the docs say.
- §6.1 (p. 11): "This can be realized in a standard way assuming a trusted PKI for a verifiable
  random function (VRF) as setup"; "flips a fresh p-biased bit" ✓.
- Π_Appr (p. 12): line 9 "else if all parties in S or (1 − γ)n parties approved the block r", line
  12 "total = total + |S \ V|" ✓; later tranches use p_δ = s_δ/n, independent Bernoulli trials ✓.
- §6.3.3 and Lemma 3 (pp. 13–14): statement, F, "will make the announce and become crash
  corrupted immediately, thus becoming a no-show", E[q^Y] = e^(−τ(1−q)) with τ = (1 − γ)s₀ ✓. The
  paper writes the last step as q^(s₀/s_T) and then q^(s₀/s_δ) (a typo in the paper).
- §8 Corollary 1 (p. 20): "1/ε > n/ν + 1" ✓. §9 (p. 20): n ≤ 1000, ν = 0.05, "1/ε > 1000/0.05 + 1
  = 20001" ✓.
- One thing the docs do not mention: ELVES allots 7∆ per tranche and reconstruction is inside it
  (lines 3–6 of Π_Appr). That is the same bundling as issue 6.

**Ring VRF, ePrint 2023/002, October 19, 2023. All quotations and page references in security.md,
the `PairAnonAdversary` docstring, A87 and A88 are correct.**
- F_rvrf "Honest Ring VRF Signature and Evaluation" (p. 8): samples a random anonymous key W and a
  random evaluation per honest (in, pk) ✓.
- "Anonymity" paragraph (p. 12): the same-input-other-ring leak, "this design choice is
  intentional, as it provides parties with the flexibility to reveal their identity when
  necessary" ✓.
- Definition 7 (p. 12): quoted accurately; single challenge σ_b ✓. Worth knowing: the distinguisher
  *sends* (sk₀, pk₀), (sk₁, pk₁), so it knows both secret keys, and σ excludes the anonymous key W.
- Algorithm 1 line 3: "b ←$ F_p" ✓. Lemma 1 (p. 14): "assuming NIZK is ZK and Pedersen commitment
  is perfectly hiding" ✓.
- Theorem 1 (p. 14) and Theorem 4 (p. 22): random-oracle model, NIZKs zero-knowledge and knowledge
  sound, DDH ✓.
- The paper has no Thin VRF or other signature under the ring key (searched) ✓, as A87 says.
- "Pair form costs two Definition 7 hybrids plus the UC gap" is the repo's own inference and is
  labelled as such; it is plausible and I did not try to prove it.
