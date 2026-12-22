# Consensus safety: scoping report

Status: scoping report for Adam (2026-12-22). No Lean code. Sources read for it: GP **v0.8.1**
(tag `v0.8.1` of gavofyork/graypaper, `VERSION` = 0.8.1), the GRANDPA paper (Stewart and
Kokoris-Kogia, arXiv 2007.01560, which has only **v1**, LaTeX source dated 2020-06-30), and this
repository at `37610a5`. ELVES (ePrint 2024/961) could **not** be re-read for this report: eprint.iacr.org
refused automated fetches (403 / challenge page). What is said about ELVES below comes from
`docs/security.md`, which read it on 2026-12-22.

Equation numbers: GP numbers equations per section (`\numberwithin{equation}{section}`, `preamble.tex`).
The sections are counted from the `\input` order of `graypaper.tex`: §5 header, §6 Safrole, §10 disputes, §17
auditing, §18 Beefy, §19 best chain. Where I could not number an equation confidently I cite the
file and line of the v0.8.1 source. GRANDPA theorem numbers are my count from the LaTeX source
(`\newtheorem{theorem}{Theorem}[section]`, and definitions, lemmas and corollaries share the
counter). Check them against the PDF before citing them anywhere else.

Every statement marked **(inference)** is mine, not the paper's.

---

## 1. What GP v0.8.1 specifies

### 1.1 Block production (Safrole, §6) and the header (§5)

* Safrole's purpose (§6, `safrole.tex`:6–8): "to limit the rate at which new blocks may be authored
  and, ideally, preclude the possibility of “forks”". "Safrole limits the possible author of any block
  within any given six-second timeslot to a single key-holder". On-chain this is the seal check
  (eqs. `ticketconditiontrue` / `ticketconditionfalse`, §6.4), which jam-lean already models and
  proves (`seal_authorized`).
* Timeslot rule (§5, `header.tex`:51): $P(\mathbf{H})_T < \mathbf{H}_T \wedge \mathbf{H}_T \cdot \mathsf{P} \le \mathcal{T}$.
  "Blocks considered invalid by this rule may become valid as $\mathcal{T}$ advances." Time: "We
  presume a pre-existing consensus over time" (§4, `overview.tex`, "Time").
* $\mathbf{T}$ (§6, `safrole.tex`:180): "Sealing using the ticket is of greater security, and we
  utilize this knowledge when determining a candidate block on which to extend the chain".
* Safrole defines **no** safety property of its own. The overview (§4, `overview.tex`:75–83) gives the
  goals: "(1) It be generally unlikely for two heads to form. (2) When two heads do form they be
  quickly resolved into a single head. (3) It be possible to identify a block … we can be extremely
  confident will form part of the blockchain's history in perpetuity … we call it *finalized*". "Safrole
  … delivers point 1, [Grandpa] delivers point 3 and both are important for delivering point 2." No
  theorem or probability is attached to any of the three.

### 1.2 Best chain / fork choice (§19, `best_chain.tex`)

* "Nodes take part in the GRANDPA protocol as defined by [stewart2020grandpa]" (the bib entry is
  arXiv:2007.01560, 2020, no version).
* $\mathbf{B}^\natural$ is "the latest finalized block". $\mathbf{B}^\flat$ is drawn from the acceptable
  blocks: (19.1) $\mathbf{A}(\mathbf{H}^\flat) \ni \mathbf{H}^\natural$; (19.2) $\mathbf{U}^\flat \equiv \top$;
  (19.3) no unfinalized ancestor $\mathbf{H}^A$ shares its timeslot with another $\mathbf{H}^B$
  ("Contains no unfinalized blocks where we see an equivocation (two valid blocks at the same
  timeslot)").
* (19.4) maximise $m = \sum_{\mathbf{H}^A \in \mathbf{A}^\flat} \mathbf{T}^A$: "that which contains the most
  ancestor blocks whose author used a slot-sealer ticket … should be selected as the best head, and
  thus the chain on which the participant should make GRANDPA votes".
* The vote payload: "The specific data to be voted on in GRANDPA shall be the block header of the best
  block, $\mathbf{B}^\flat$ together with its *posterior* state root … votes for the same block hash but
  with different associated posterior state roots are considered votes for different blocks."
* §17.3 (`auditing.tex`:172) adds a rule that §19 does not list: "we pointedly disregard chains which
  include the accumulation of a report which we know at least ⅓ of validators judge as being invalid.
  Any chains including such a block are not eligible for authoring on." §4 (`overview.tex`:85) words
  it differently: "any [extension] which contains a block in which data is reported which *any other*
  block's state has tagged as invalid … We further require that Grandpa not finalize any extension
  which contains such a block."

### 1.3 Finality

GP defines finality only by reference to GRANDPA. It defines **none** of the following (I searched all of
`text/*.tex` for `grandpa`, `finali`, `vote`, `voter` and `fork`):

* the GRANDPA voter set (nothing says it is $\kappa$, or how it changes at an epoch boundary);
* the key a GRANDPA vote is signed with ($\kappa$'s keys have Bandersnatch, Ed25519, BLS and metadata
  parts, `safrole.tex`:106, and none is assigned to GRANDPA);
* rounds, the primary, the timing bound $T$, commit messages, or equivocation reports for GRANDPA;
* the GRANDPA voting rule $A(v, s_v, B)$ for a base block $B$ other than $\mathbf{H}^\natural$ (see 3.2).

What GP does define about finality:

* §17.1 (`auditing.tex`:11): "One prerequisite of a node finalizing a block is for it to view the block
  as audited. Note that while there will be eventual consensus on whether a block is audited, there may
  not be consensus at the time that the block gets finalized. This does not affect the crypto-economic
  guarantees of this system."
* §17.3 (`auditing.tex`:170): "For any block we must judge it to be audited (i.e. $\mathbf{U} = \top$)
  before we vote for the block to be finalized in GRANDPA."
* §18 (Beefy): "For each finalized block … said validator shall make a BLS signature … affirming the
  Keccak hash of the block's most recent Beefy MMR" (eq. 18.1); the signing and aggregation is
  "defined fully by [cryptoeprint:2022/1611]". Beefy is downstream of finality: it adds no safety
  property to it.
* §4 (`overview.tex`:245): the lookup anchor "must be in the finalized chain". On chain, eq. 11.38 asks
  only that it be among the last $\mathsf{L}$ headers: finality is not (and cannot be) checked on chain.
* The intended security assumptions are in a **commented-out** block of §20 (`discussion.tex`:4–6):
  "≥ ⅔ validators honest and live. Short finality stall possible … where reversion possible. Such
  reversion results in major punishment of at least two validators. No reversion possible after
  finality." This is not part of the published text.

### 1.4 How auditing, disputes, judgements and offenders feed in

* **Auditing (§17)** feeds in only off-chain, through $\mathbf{U}$: (19.2) for the best block and the
  §17.3 rule for GRANDPA votes. $U(w)$ (`auditing.tex`:157–162) is per validator view: "$J_\bot(w) =
  \emptyset \wedge \exists n : A_n(w) \subseteq J_\top(w)$" or "$|J_\top(w)| > \frac{2}{3}|\kappa|$";
  $\mathbf{U} \Leftrightarrow \forall w \in \mathbf{R} : U(w)$ (`auditing.tex`:166–168). The security
  analysis is delegated: "theoretically equivalent to that in ELVES … For a full security analysis of the
  mechanism, see this work" (§17, `auditing.tex`:3).
* **Disputes (§10)** feed in on chain: a bad or wonky verdict clears $\rho$ (eq. 10.14), records
  $\psi_B$ / $\psi_W$, and offenders enter $\psi_O$ and are excluded from guaranteeing and from
  Safrole's incoming keys (eqs. 6.16, 11.21–11.22). Off chain: "A judgment against a report implies
  that the chain is already reverted to some point prior to the accumulation of said report"
  (§10, `judgments.tex`:9) and "The specific strategy for chain selection is described fully in
  section 19". §19 itself does not mention verdicts or $\psi$; the link is only the §17.3 disregard
  rule.
* **Offenders** and GRANDPA: GP nulls offenders' keys to $\mathbf{K}_\varnothing$ in the incoming
  validator set at an epoch change ($\Phi$, `safrole.tex`:115–147), but it doesn't say that GRANDPA's
  voter set is $\kappa$, nor how an offender voting within the current epoch is treated (G3).

### 1.5 What GP delegates, and to what

| Topic | Delegated to | What GP adds itself |
|---|---|---|
| Finality protocol, its safety and liveness | GRANDPA, "as defined by" arXiv 2007.01560 (§19) | vote payload = header + posterior state root; "audited before voting" (§17.3); best-chain rule (19.1)–(19.4) |
| Audit soundness (probability a bad report passes) | ELVES, ePrint 2024/961 (§17) | the concrete tranche and no-show rules; $U$, $\mathbf{U}$ |
| Finality proofs for third parties | Beefy, ePrint 2022/1611 (§18) | eq. 18.1 |
| Block production security | none: Safrole is "a simplified variant" of Sassafras (§6); no analysis is cited | the on-chain sealing rules |
| Time | "pre-existing consensus over time" (§4) | the timeslot rule (§5) |

---

## 2. What jam-lean already has

Relevant, all in the model library (core+Std), all off-chain except the tier-1 theorems:

* **Best chain** (`JAM/BestChain.lean`, `JAM/Theorems/BestChain.lean`; `docs/whats-proven.md`
  "Best chain"): (19.1)–(19.4) plus §17.3's disregard rule, over a store of `BlockInfo`, with
  $\mathbf{H}^\natural$, $\mathbf{U}$ and the disregard flags as **inputs**. Proved:
  `mem_bestHeads_iff`, `mem_bestHeads_perm`, `finalized_acceptable`, `bestHeads_ne_nil`,
  `acceptable_head_of_chain`, `metric_child`, `bestHead?_extends_finalized`. Readings v0.8.1-A21
  (head vs chain reading of 19.2), A22 (disregard rule), A23 (equivocation), A24 (tie-break), A25
  (m over 24 h of headers) in `docs/upstream-candidates.md`. "GRANDPA is not modelled"; the vote
  payload is not modelled.
* **Auditing** (`JAM/Auditing.lean`, `JAM/Theorems/Auditing.lean`): tranches, announcements,
  judgments, $U$, $\mathbf{U}$ (`blockAudited`), `disregarded`, `formVerdict`; readings A8
  (unbounded $n$; `audited_of_empty_tranche`: a report nobody was drawn for counts as audited).
* **Tier 1 security** (`docs/security.md`): `seal_authorized` (one sealer per slot, the Safrole
  part of fork prevention), `verdict_has_honest_judge`, `newly_judged_cleared`, `judged_permanent`,
  `culprits_punished`, `offender_never_guarantees`, `bad_has_honest_judge`, and the chain / header /
  state-root binding theorems (`chain_binding`, `chain_states_binding`).
* **Tier 2** (`proofs/AuditProofs/`): `audit_escape_tranche0(_full)`: under H1–H3, idealised VRF, and
  honest supermajority, the probability that **a view** counts a bad report as audited is at most
  $\varepsilon_0(C)^{|H|}$ ($< 2^{-29}$ on the full chain).
* **Beefy** (`JAM/Beefy.lean`): the signed message and its check; reading A72.

Named assumptions already in use that a consensus result would reuse:

* honest supermajority as `3 * bad.length ≤ |k|` (`verdict_has_honest_judge`) and "at most a third
  outside $H$" (tier 2). **Note:** this allows exactly ⅓ bad, while GRANDPA assumes $f < n/3$
  strictly. With $n = 1023$, `bad.length = 341` passes jam-lean's hypothesis and breaks GRANDPA's.
  A consensus theorem needs the strict form;
* classical hardness of Ed25519 / Bandersnatch forgery and Blake2b collision resistance, used as
  reductions (tier 1), never as hypotheses;
* H1–H3 (synchrony and timing of auditors) and the ideal-VRF / random-oracle idealisation (tier 2).

Missing:

* any model of GRANDPA (votes, rounds, $g$, estimates, commits) or of finality as anything but an input;
* any model of the network, or of several nodes and their views;
* any statement linking $\mathbf{H}^\natural$ to anything (it is a free parameter of `bestHeads`);
* the GRANDPA voter set and key: GP doesn't specify them (1.3), so the model can't add them
  without a reading.

---

## 3. Candidate theorems

### 3.0 Is the leading candidate well-posed?

The leading candidate was: *assuming GRANDPA's published safety result, GP's own rules (best chain,
audit condition, disputes/offenders) don't break it; for example, a finalized block is never one whose
audit fails.* As stated it isn't well-posed, for three reasons:

1. **"Don't break it" is vacuous against a black-box hypothesis.** If the hypothesis says "honest
   nodes never finalize conflicting blocks", no extra rule can contradict it. GRANDPA's safety
   (Definition 2.4, "Safety: All honest voters finalise the same block at each block number") is claimed
   "for every block production protocol $P$ and voting rule $A$". The only way GP's rules could break
   it is by making honest voters break GRANDPA's own constraints on votes, and a black-box hypothesis
   doesn't mention those constraints. **(inference)**
2. **GP's rule is not a GRANDPA voting rule.** GRANDPA's voting rule is "a function $A(v,s_v,B)$ that
   … takes a block $B$ and returns a block $B'$ at the head of a chain including $B$" (§2.2), and
   honest voters "prevote for the head of the best chain containing $E_{r-1,v}$" (step 3). GP defines
   the best chain only relative to $\mathbf{H}^\natural$, not to an arbitrary $E_{r-1,v}$ (which can
   be later than the voter's own $\mathbf{H}^\natural$). It can also return nothing: no acceptable block
   exists when the finalized chain holds a disregarded block (reading A22), when $E_{r-1,v}$'s chain has
   an equivocation (19.3), or when it isn't audited (19.2). GRANDPA's precommit rule is fixed
   ("broadcasts a precommit for $g(V_{r,v})$", step 4), while §17.3 forbids voting for an unaudited
   block. So when $g(V_{r,v})$ is unaudited in $v$'s view, GP and GRANDPA disagree on what $v$ must do.
   GP doesn't say which wins. **(inference)**
3. **"Audit fails" isn't a global predicate.** $U$ and $\mathbf{U}$ are per view, and §17.1 says there
   "may not be consensus at the time that the block gets finalized". The three candidate meanings
   differ: (a) some honest view has $\mathbf{U} = \bot$; (b) a newly available report is invalid
   ($e_n(w) = \bot$, eq. 17.16); (c) ≥ ⅓ judge it invalid (the disregard rule). (b) can only be
   bounded probabilistically (ELVES; tier 2). (a) and (c) can hold for a block that is already
   finalized: GP gives no rule for that case, and under reading A22 such a chain has **no acceptable
   block at all** (`finalized_acceptable` needs the finalized block undisregarded).

A corrected, well-posed version splits into the candidates below. Candidate 1 doesn't need GRANDPA's
safety at all.

### Candidate 1 (best value/effort): finality implies an honest audit

**Statement (informal).** Let $B$ have a GRANDPA commit: precommits for blocks $\ge B$, from
distinct voters, enough for GRANDPA's supermajority, each signature verifying. Suppose at most $f$
voters are bad, and honest voters follow the **voting discipline**: they precommit only to blocks
whose unfinalized chain is audited in their own view at that time (§17.3, taken with the chain
reading of (19.2), A21). Then at least $f+1$ honest voters had $\mathbf{U} = \top$ for every
unfinalized block of $\mathrm{chain}(B)$ at their vote. Composed with tier 2
(`audit_escape_tranche0`), the probability that a block finalized this way makes available a bad
report is at most $\varepsilon_0(C)^{|H|}$ per report (union over reports for a block).

* **Assumptions.** Strict honest supermajority ($3f < n$); the voting discipline above, as a
  behavioural hypothesis on honest voters; the voter set equals the validator set whose views tier 2
  speaks about (a reading: GP doesn't say it); tier 2's H1–H3 and idealisation, for the probabilistic
  part. Crypto enters as a reduction (a commit attributing a precommit to an honest voter who didn't
  sign is a forgery), as in tier 1. **No GRANDPA safety, no network model** for the deterministic part.
* **Already named:** honest supermajority (but the non-strict form; see section 2), H1–H3, the
  idealisation, reduction-style crypto, the `AuditReading` choice.
* **Effort (my estimate).** Deterministic part: a commit structure and a counting lemma on distinct
  voters, about 300–600 lines in the model library, a few sessions. The probabilistic composition sits in `proofs/`;
  its size depends on whether tier 2's "a view may depend on the draws" already covers choosing one of
  $f+1$ honest views after the fact. I believe it does, but this needs checking.
* **Ways it could fail or be vacuous.** Under the `head` reading of (19.2) it says nothing about
  unfinalized ancestors, so it needs the `chain` reading. A8's `audited_of_empty_tranche` means
  $\mathbf{U} = \top$ needs no judgment at all, so the deterministic part is weak and the value is in
  the composition with tier 2. The voting discipline is assumed, not derived, and GP gives no
  GRANDPA-compatible procedure that satisfies it (3.0 item 2). The supermajority count depends on
  GRANDPA's threshold, which is ambiguous for JAM's $n$ (section 5, item G1).

### Candidate 2: GP's best chain as a GRANDPA voting rule

**Statement (informal).** Define $A_{\mathrm{GP}}(v, s, E)$ as the best head (19.1)–(19.4) and §17.3
with $E$ in place of $\mathbf{H}^\natural$, and "wait" when there is none. (a) Totality: if $E$ is
known, audited, undisregarded and its chain has no equivocation, then $A_{\mathrm{GP}}$ returns a
head containing $E$. This generalises `bestHeads_ne_nil`. (b) Stability: the conditions under which a later view (more blocks, more
judgments) keeps the earlier head acceptable, or replaces it by a descendant. This matters for
GRANDPA's liveness, not its safety. (c) The exact cases where it waits: A22 (disregarded finalized block), (19.3), unaudited $E$.

* **Assumptions.** None beyond the model's inputs. It is a statement about `JAM/BestChain.lean`
  generalised from $\mathbf{H}^\natural$ to any base block.
* **Already named:** the readings A21–A25.
* **Effort (my estimate).** Small: about 200–500 lines, mostly reusing `JAM/Theorems/BestChain.lean`.
* **Ways it could fail or be vacuous.** On its own it proves nothing about safety. Its value is to
  make precise where GP and GRANDPA disagree (the waits), which then become liveness caveats. The
  generalisation from $\mathbf{H}^\natural$ to $E$ is itself a reading (GP defines only the first), so
  it needs a reading vector under the "every reading gets a vector" rule. No block-import trace can
  show off-chain fork choice, so this would be an inventory entry with a reason, as for the existing
  A21–A25.

### Candidate 3: GRANDPA's safety core, mechanised, and composed with 1 and 2

**Statement (informal).** An abstract GRANDPA: voters, a block tree, prevote and precommit sets per
round, $g$, "possible / impossible supermajority", $E_{r,v}$, "completable", the honest-voter
constraints of steps 1–4, and commits. Prove: (i) GRANDPA's Lemmas 2.5–2.6 (ghost monotonicity,
impossibility); (ii) Corollary 4.3 ($E_{r',v} \ge B$ for finalized $B$) and asynchronous safety: no
two conflicting blocks finalized while at most $f$ voters per vote are Byzantine; (iii) robustness:
the same holds if honest voters may **delay or withhold** votes (which is how the GP discipline of
candidate 1 and the waits of candidate 2 enter). Then a composed result: a GP-honest voter set
(candidates 1 and 2) never finalizes conflicting blocks, and every finalized block passed $f+1$
honest audits.

* **Assumptions.** $f$ Byzantine per vote with $3f < n$; vote unforgeability (reduction); no timing
  for safety (GRANDPA's safety is asynchronous); one agreed voter set per round (GRANDPA §3.1: "all
  participants agree on the voter sets and primary"), which GP doesn't define (G3).
* **Already named:** honest supermajority (strict form needed), crypto reductions.
* **Effort:** see section 4.
* **Ways it could fail or be vacuous.** It fails if the thresholds can't be made to work for JAM's $n$
  (G1). It is vacuous for JAM if the voter-set question (G3) is answered by assumption without a
  matching reading. Liveness is out of scope (as asked).

**Order by value/effort:** 1, then 2 (cheap, and it makes 1's discipline precise), then 3.

---

## 4. GRANDPA: formalize, or take as a named hypothesis?

### 4.1 What exactly GP relies on

GP cites GRANDPA as the protocol "as defined by" the paper (§19), and relies on its **safety** to give
$\mathbf{H}^\natural$ its meaning (§4 point 3, (19.1)). GP uses **a variant**, not the protocol as
published:

* **Votes are (header, posterior state root) pairs**, "votes for different blocks" when the roots
  differ (§19). GRANDPA's votes are "a block hash, together with some metadata" (§2.3), and its
  arguments use the tree order $\ge$ on blocks. The order on pairs isn't defined. **(inference:** the
  natural reading orders pairs by their blocks and treats two roots for one block as an
  equivocation-like split; GP says this "would only happen in the case of a misbehaving node or an
  ambiguity in the present document".)
* **The voting rule** is GP's best chain, which isn't total and isn't defined for a base block other
  than $\mathbf{H}^\natural$ (3.0 item 2).
* **The audit discipline** of §17.3 restricts which votes an honest voter may cast, which GRANDPA's
  fixed precommit rule doesn't allow for (3.0 item 2).
* **The voter count.** GRANDPA's protocol section says "each round has a set of $3f+1$ eligible voters,
  $2f+1$ of which are assumed honest" (§3.1). JAM's $V = 1023$ and the tiny chain's $V = 6$ are not of
  the form $3f+1$ (section 5, G1).

### 4.2 The published safety statement and its assumptions

* Model: partial synchrony (DLS, gossip variant) for liveness. Safety is claimed asynchronous: "The
  first thing we want to show is asynchronous safety, assuming we have at most $f$ Byzantine voters"
  (§4.1).
* Theorem 4.1 (`thm:accountable`): "If the protocol finalises any two blocks $B, B'$ for which valid
  commit messages were sent, but which do not lie on the same chain, then there are at least $f+1$
  Byzantine voters who all voted in a particular vote. Furthermore, there is a synchronous procedure
  to find some such set." Plain safety is its contrapositive under "at most $f$ Byzantine voters".
* The proof rests on Lemma 4.2 (`lem:honest-answer`, "An honest voter can answer the first type of
  query") and Corollary 4.3 (`cor:overestimate-final`: if $B$ was finalised in round $r$ and honest
  $v$ sees $r' \ge r$ completable, then $E_{r',v} \ge B$).
* Assumptions: $f < n/3$ per vote ("for each voting step … at most $f < n/3$ voters are
  Byzantine"); agreed voter sets and primary; unforgeable signed votes (implicit). Validator-set
  changes are not treated.

### 4.3 Gaps visible in the published proof (UNVERIFIED, mine)

* **P1.** Lemma 4.2's key step is hedged in the printed text (`grandpa.tex`:523): "However,
  **possibly** using that round $r-1$ is completable, it was impossible for $C_{r-1,v}$ to have a
  supermajority for any child of $E_{r-1,v}$ on the same chain with $g(V_{v,r})$ …" (index typo
  $V_{v,r}$ for $V_{r-1,v}$). The LaTeX source has the authors' own commented-out markers around it
  (`grandpa.tex`:518–526): "`?????? ... Need $E_{r-1,v} \geq g(V_{r-1,v})$ somehow?? ...`". For
  $n = 3f+1$ the step can be completed (independently checked): when $E < g(V)$, by $E$'s definition
  and monotonicity; when $E = g(V)$, by counting, since $(n+f+1)/2 = 2f+1$ exactly. So it is a hedged
  write-up, not a gap at $n = 3f+1$. Its only real failure is outside that scope: see G1.
* **P2.** The definition of "impossible for any child of $B$" requires votes from "at least $2f+1$
  voters" and checks only children "appearing on the chain of any vote in $S$". That matches the
  supermajority threshold $(n+f+1)/2$ only when $n = 3f+1$. Lemma 4.4's proof says "$(n+f+1)/2 > 2f+1$",
  which is false at $n = 3f+1$ (equality). Harmless there, but a sign the thresholds were checked only
  for that case.
* **P3.** §3.1 says "we also provide a fully asynchronous solution in Appendix~\ref{app:async}"; the
  v1 source has no appendix.
* **P4.** Typo in the definition of $E_{r,v}$: "$C_{r,r}$" for $C_{r,v}$.

### 4.4 How big would a Lean formalization be?

* Scope: the safety core only (Lemmas 2.5–2.6, Lemma 4.2, Corollary 4.3, safety), over an abstract
  block tree and abstract vote sets, with no network semantics (safety is asynchronous), no liveness
  and no accountability procedure. **My estimate: 2,000–5,000 lines of Lean**, several weeks of
  sessions. Most of the difficulty is the "possible / impossible supermajority" combinatorics over
  sets with equivocations. Adding accountability (the challenge procedure of Theorem 4.1) adds
  perhaps half again; liveness under partial synchrony is a much larger and separate project.
* Comparable mechanised work. I found these but didn't verify their sizes, so they are leads, not
  evidence: Velisarios (Coq, PBFT safety; ESOP 2018); an Agda model of HotStuff/LibraBFT safety
  (Carr et al., arXiv 2203.14711); Tendermint fork accountability in Ivy (Galois); Bythos (Coq,
  CCS 2024: Tendermint, Casper and HotStuff main loops); Casper FFG in Isabelle and Coq. I found **no
  completed mechanised proof of GRANDPA**. The Web3 Foundation's RFP "Formal Guarantees for GRANDPA"
  is listed as open and targets TLA+. These suggest that a protocol-level safety proof of a
  vote-counting BFT protocol is a project of thousands of lines, not hundreds; I have no verified
  line counts.
* Placement: the proofs-only package `proofs/` (Mathlib allowed: `Finset` card arithmetic helps), or
  core+Std in the model library if it should be checkable alongside `JAM/BestChain.lean`. It needs no
  part of the state transition.

### 4.5 Recommendation

**Formalise the safety core (candidate 3), scoped as in 4.4, and use a named hypothesis only until it
lands.** Reasons:

1. The paper doesn't claim safety for JAM's $n$: its protocol is for $3f+1$ voters, and 1023 and 6
   are not of that form. The natural generalisation of its proof fails there: Corollary 4.3 is false
   at both counts (G1, independently confirmed). A hypothesis "GRANDPA as published is safe" would
   assume something the cited paper doesn't prove for these parameters.
2. The printed proof hedges a step (P1). It is completable for $n = 3f+1$, but this shows the write-up
   needs a careful pass.
3. The composition GP needs (vote-withholding discipline, the (header, root) payload, a partial
   voting rule) is a variant. A black-box hypothesis can't express "the variant is still safe" in a way
   that isn't vacuous (3.0 item 1).
4. The core is small enough to be bounded work, and the first step is cheap: confirming or refuting
   G1's counterexample on concrete vote sets is a small decidable check.

Meanwhile candidates 1 and 2 need no GRANDPA hypothesis at all and can proceed in parallel. If
Adam prefers the hypothesis route, it should be stated as the **parametric** safety property (for
every honest-voter behaviour satisfying GRANDPA's vote constraints, delays included), with the
voter count and thresholds as explicit parameters, and listed with G1 as an open caveat.

---

## 5. Possible gaps or inconsistencies (nothing reported outward)

An independent check (2026-12-22) confirmed G1 (as a scope gap), G4–G7, P2–P4 and the quotes. It
folded G2 into P1 and G1, corrected G3's offender clause, and reclassified G8 as a caution. Nothing here
is in `docs/upstream-candidates.md`. Adding anything there, or reporting it upstream, is Adam's
decision.

* **G1 (scope gap: GRANDPA's result doesn't cover JAM's validator counts). Counterexample confirmed
  by an independent check.** GRANDPA §3.1 (`grandpa.tex`:369) fixes "a set of $3f+1$ eligible
  voters, $2f+1$ of which are assumed honest", so Lemma 4.2 and Corollary 4.3 are claimed only for
  $n = 3f+1$. A hidden `\com` at `grandpa.tex`:304 acknowledges the issue: "(if $f \neq \lfloor
  (n-1)/3 \rfloor$, then this is a misnomer …)". (i) JAM's $V$ (1023, and 6 on the tiny chain) are
  both $\equiv 0 \pmod 3$, never $3f+1$, so the cited paper doesn't cover them. (ii) Instantiating
  its general definitions at $n \ne 3f+1$ makes Corollary 4.3 false:
  * $n = 6$, $f = 1$: supermajority $(n+f+1)/2 = 4$; "impossible for any child" needs $2f+1 = 3$
    voters. Honest $h_1..h_5$, Byzantine $b$. Round $r$: $h_1, h_2$ prevote and precommit parent
    $P$; $h_3, h_4, h_5$ prevote and precommit child $B > P$; $b$ equivocates, showing $P$ to $h_1$
    and $B$ to $h_3$. $h_1$ sees prevotes $\{h_1{:}P, h_2{:}P, b{:}P, h_3{:}B\}$, so $g(V) = P$, and
    precommits $\{h_1, h_2, b\}$ all for $P$, so $E_{r,h_1} = P$, and round $r$ is completable (3
    voters, no child of $P$ in any vote). $h_3$ sees prevotes and precommits from $h_3, h_4, h_5, b$
    all for $B$ (4), so $B$ is finalised in round $r$. Then $E_{r,h_1} = P \not\ge B$, with one
    Byzantine voter.
  * $n = 1023$, $f = 340$ (supermajority 682, $2f+1 = 681$): $v$ sees 341 honest and 340 Byzantine
    prevotes and precommits for $P$, **and one honest prevote for $B$**. Without that prevote, only
    681 < 682 prevotes are $\ge P$, $g = $ nil, and the round isn't completable. With it, $g(V) = P$
    at 682, $C$ has $681 = 2f+1$ voters, and the round is completable with $E = P$. On the $B$ side,
    342 honest plus 340 equivocators = 682 finalise $B$.
  * $n = 4$ ($= 3f+1$) does not reproduce it, as expected.

  I found no safety violation at $n = 6$ (no conflicting block can reach 4 votes there). So this
  shows that the paper doesn't claim safety for JAM's $n$, and that the natural generalisation of its
  proof fails. It is not a demonstrated break of safety. A possible fix is to state completability with
  the supermajority count instead of $2f+1$ (my guess, unchecked). GP cites the paper without fixing
  $f$ or the thresholds for its $V$.
* **G2 (folded into P1 and G1).** The hedged Lemma 4.2 step is completable for $n = 3f+1$ (P1). Its
  only real failure is G1's.
* **G3 (GP §19, voter set).** GP doesn't define GRANDPA's voter set or its signing key. It doesn't say
  that the voter set is $\kappa$, how it follows the validator set across epochs on a forking chain,
  or how an offender voting within the current epoch is treated. (At an epoch change, GP does null
  offenders' keys to $\mathbf{K}_\varnothing$ in the incoming validator set, through $\Phi$:
  `safrole.tex`:115–147. So if the voter set were $\kappa$, offenders would drop out from the next
  epoch.) GRANDPA assumes "all participants agree on the voter sets" and doesn't treat set changes.
  (Searched: all of `text/*.tex` for `grandpa`, `vote`, `voter`, `finali`; the GRANDPA source.)
* **G4 (GP §17.3 vs GRANDPA step 4).** "We must judge it to be audited … before we vote for the block
  to be finalized" vs GRANDPA's mandatory precommit for $g(V_{r,v})$. GP doesn't say whether an honest
  voter waits, abstains, or precommits an audited ancestor. The last option can break the invariant
  that GRANDPA's safety proof uses (honest votes $\ge E_{r-1,v}$). **(inference)**
* **G5 (GP §19 vs GRANDPA §2.2 and step 3).** The best chain is defined only from
  $\mathbf{H}^\natural$, while GRANDPA needs "the best chain containing $E_{r-1,v}$" and a total
  voting rule. Relates to A21–A23.
* **G6 (GP, finalized bad work).** No rule covers a finalized block that later meets the §17.3
  disregard condition (≥ ⅓ judge a report it accumulates invalid). §10 says a judgment "implies that
  the chain is already reverted to some point prior to the accumulation", which is impossible once
  finalized; the commented §20 says "No reversion possible after finality". Under reading A22,
  nothing is acceptable and the best chain is empty. Extends A22 and A84.
* **G7 (GP §19, vote payload).** The order between (header, state root) vote pairs that GRANDPA's $\ge$
  needs isn't defined (4.1).
* **G8 (a caution for future consensus theorems, not a defect).** jam-lean's honest-supermajority
  hypothesis is non-strict (`3 * bad.length ≤ |k|`), while GRANDPA needs $3f < n$; at $n = 1023$ they
  differ at exactly 341. For the existing disputes theorems the non-strict form is a weaker hypothesis,
  so a stronger theorem. A consensus theorem relying on GRANDPA must use the strict form.

Sources: GP v0.8.1 source (gavofyork/graypaper tag v0.8.1); GRANDPA, arXiv 2007.01560v1 (LaTeX
source); Web3 Foundation RFP "Formal Guarantees for GRANDPA"
(https://grants.web3.foundation/docs/RFPs/formal_guarantees_for_grandpa); Carr et al., arXiv
2203.14711; Bythos (https://ilyasergey.net/assets/pdf/papers/bythos-ccs24.pdf); Galois, "Formally
Verifying the Tendermint Blockchain Protocol"
(https://www.galois.com/articles/formally-verifying-the-tendermint-blockchain-protocol); Velisarios,
ESOP 2018 (https://link.springer.com/10.1007/978-3-319-89884-1_22).
