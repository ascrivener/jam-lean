# What's proven

> **Services theorems are not built against the current model (2026-11-25).** Storage-key stage 2
> (`docs/storage-key-design.md`) changed how the model holds a service account: storage and
> requests now share one dictionary keyed by the hash part of their state key, with a_o and a_i
> carried. The `Services/` theorems below (witness, bootstrap refine T1, accumulate T2, picoalloc
> in the binary) were **last kernel-checked at commit `c22c197`** (#241, CI run 44770759701,
> `attempt-1` green) and do not build against the current model until proof work resumes; they
> will then be restated through the account accessors (`storageGet`, `requestGet`, …). Everything
> about the `PVM` and `JAM` model (its theorems, the axiom check and the vector results) is
> checked on every CI run as before.
>
> **One new assumption of the model:** C has no collision on the state keys that occur
> (merklization.tex:19, "no duplicate state-keys given that there are no duplicate inputs to C";
> licensed by merklization.tex:116). The model is faithful to GP σ given this assumption, which is
> the paper's own (Adam's decision of 2026-11-15). See "Assumptions and limits".

This page is for people evaluating this repository, such as Polkadot Fellowship reviewers,
retro-funding committees and JAM implementers. It says what is proved, about what, under which
assumptions, and how to check it. It describes `main` as of PR #236 (2026-11-18). Work still in
progress, and paused lines, are listed at the end. Every theorem named below exists on `main`, and the trust base
below covers all of them. Where a result is only partial, the text says so.

## Overview

jam-lean is an executable Lean 4 model of the JAM protocol, written from the Gray Paper v0.8.0.
It covers all of Appendix A (the PVM, its host-call machinery and its gas model) and the parts of
Appendix B and the protocol that the PVM needs (codec, hashes, host functions, Ψ_R, Ψ_A, Ψ_I and
the accumulation state transition). The model passes the test vectors, and theorems about it are
checked by Lean's kernel. The model is then used to verify **real compiled service binaries**:

- the witness service, `services/witness/witness-service.jam`;
- Parity's bootstrap service, `services/bootstrap/jam-bootstrap-service.jam`, built unmodified from
  the published crate `jam-bootstrap-service` 0.1.29.

For bootstrap, this includes the heap allocator that the JAM service SDK links into every service
(picoalloc). Its compiled `alloc`, `dealloc` and `realloc` are proved to refine a functional
model, and that model is proved to keep a full heap invariant.

The proofs are about the octets that run on chain, not about source code, a compiler or a
hand-translation. The semantics they use is the Gray Paper's, as modelled here and validated
against the vectors.

## The PVM model

**What is modelled.** The `PVM` library is exactly Gray Paper Appendix A:
- deblob, decoding and instruction semantics;
- memory, Ψ₁ and Ψ (§A.1–A.5);
- Ψ_H, Y and Ψ_M (§A.6–A.8);
- the gas model (§A.9–A.10).

The `JAM` library builds on it with:
- the codec;
- Blake2b-256 and Keccak-256;
- the general, accumulate and refine host functions;
- Ψ_A, Ψ_R and Ψ_I;
- the §12 accumulation state transition.

The model is total, and memory is an extensional finite map. The opcode tables and the gas-cost
table are generated from the paper's LaTeX, and CI checks them for drift
(`scripts/gen_tables.py`, `scripts/check-tables.sh`). See the README's
[Scope](../README.md#scope) and [Layout](../README.md#layout) sections.

**How it is validated** (from the README's [results table](../README.md#results)):

| Check | Result |
| --- | --- |
| PVM `programs/` vectors: status, registers, pc, gas, fault address, host call, memory | **364 / 364** |
| Block costs in `programs/` | **5,123 / 5,123** |
| Block costs in `gas-tests/` (doom, pinky, prime-sieve) | **39,737 / 39,737** |
| Basic blocks (ϖ) against the blocks the vectors list | identical in all 367 programs |
| Codec, work-package family (GP v0.8.0 vectors) | 6 / 6 |
| Blake2b-256; Keccak-256 / SHA3-256 | 13 / 13; 15 / 15 |
| General host functions; refine host functions, Ψ_R and Ψ_I (hand-written, no vectors exist) | 30 / 30; 59 / 59 |
| Accumulation STF (§12), tiny vectors | **61 / 63**; the 2 others are `bless_from_non_manager`, which the vectors' changelog lists as departing from GP 0.8.0 |

The PVM vectors are [koute/jamtestvectors](https://github.com/koute/jamtestvectors), commit
`6bf3768`. The JAM vectors are [davxy/jam-test-vectors](https://github.com/davxy/jam-test-vectors)
v0.8.0.

`Tests/Invocation.lean` adds **kernel-checked examples**: hand-assembled programs run through Y,
Ψ_H and Ψ_M and evaluated by `decide +kernel`, so Lean's kernel itself evaluates the model. They
cover out-of-gas, traps, invalid blobs, unreadable output and Y's memory layout. The vectors at the
pinned commit do not cover these layers.

**Theorems about the model itself** (details in the README's [Theorems](../README.md#theorems)
section):
- `psi_eq` (`PVM/Theorems/Termination.lean`): the executable `psi` satisfies the paper's
  recursive definition of Ψ, and its fuel never runs out.
- `Sim.run_fuel_eq`, `Program.blockCost?_isSome_of_deblob` and `Program.blockCost_eq_of_deblob`
  (`PVM/Theorems/GasFuel.lean`): the gas simulation 𝔛 (§A.9) always finishes within its fuel
  (more fuel never changes the result), and for every block Ψ charges it meets only opcodes in U,
  so ϱ^Δ is the simulated cost and `blockCost`'s default `1` is unreachable. The proof uses
  bounds on the §A.10 cost table that `decide` checks over all 256 octets.
- `Program.step_decode`, `Exec.twoRegImmAlu_eq_none_iff` and `Program.exec_loadIndI`
  (`PVM/Theorems/ExecForms.lean`): Ψ₁'s `trap` default for an undecodable octet and `exec`'s
  `.getD 0` are never used. The paper writes the signed loads two ways, as 𝒳_n in §A.5.6 and as
  𝒵⁻¹_8 ∘ 𝒵_n in §A.5.10, and the two agree.
- `psiHStar_eq` (`PVM/Theorems/Invocation.lean`): `psiHStar` is the paper's Ψ_H* for any handler
  that never adds gas.
- `accHostFn_gasNonIncreasing`, `refineHostFn_gasNonIncreasing` and
  `isAuthHostFn_gasNonIncreasing` (`JAM/Theorems/HostGas.lean`): the protocol's dispatchers never
  add gas.
- `psi_eq_psiFast` (`PVM/Fast/Basic.lean`, registered with `@[csimp]`): the fast interpreter that the
  tests run is equal to the paper-literal `psi`. Every fast compiled form of the model (the rest of
  the Ψ chain, the ALU, the blob parsers and Y, the gas simulation, ℋ, ℋ_K, M and `grow_heap`) is
  likewise proved equal to its spec definition and registered with `@[csimp]`. They live in fast
  modules (`PVM/Fast/`, `JAM/Fast/`); `docs/fast-paths.md` lists every pair with its theorem. The
  kernel and every theorem still see the paper-literal definitions. Since #274, `Program.prepare`
  builds a lazy `info` table and its `costs` table is a `Thunk`: a stale Services proof that unfolds
  `Program.prepare` or `Prepared.cost` directly needs its unfolding adjusted when proof work resumes.
- `psiA_confined` and `psiR_noExports` (`JAM/Theorems/Confinement.lean`): code that never names
  certain host calls cannot touch other accounts or export segments. Since GP v0.8.1 (supervisors,
  #539) `psiA_confined` also assumes `NoSupervisee e.accounts s`: in the initial state no other
  service has s as its effective supervisor (∀ d ≠ s, E(**e**_d, d) ≠ s), because a service may
  change any service it effectively supervises (Adam, 2026-11-25).
- `psi_freeRun`, `psiM_of_freeRunH` and `psiM_of_stepsH` (`PVM/Logic/`): the gas-free reasoning
  layer used below. It is sound against Ψ and Ψ_M.
- `FreeStepsH.keepRO` (`JAM/Theorems/KeepRO.lean`): a gas-free refine run (under
  `refineContractK`, any cap) keeps the access of every page outside the heap's 48 … pb and the value
  of every octet on such a page that is not writable, so read-only data is never touched. From
  `Program.exec_mem` (an instruction changes nothing off its writes), `Program.freeStep_keep` (a
  continuing step writes only writable octets, GP §A.4) and `refineContractK_keep` (`grow_heap` sets
  only heap pages; `fetch` writes only a writable range).
- Safrole (`JAM/Theorems/Safrole.lean`, GP v0.8.1 §6), all for a successful `safrole`:
  `safrole_accumulator_length` (|γ_A'| ≤ 𝖤); `safrole_accumulator_sorted` (if γ_A has unique
  identifiers, γ_A' is strictly sorted by identifier with unique identifiers, so this is
  invariant); `outsideIn_perm` (Z is a permutation, so keeps length); `safrole_sealKeys_length`
  (γ_S' has 𝖤 entries on an epoch change, ticket and fallback cases alike, and keeps 𝖤 within an
  epoch); `safrole_ticketsMark_length` (H_W is Z(γ_A) with 𝖤 tickets); `maxAttempts_spec`
  (n = ⌈2𝖤/|γ_P'|⌉ for non-empty γ_P') and `safrole_tickets_nil_of_pending_nil` (the paper has
  |γ_P'| a multiple of 3 between 6 and 3𝖢, eq. `valcount`; the model's lists carry no length, and an empty γ_P' gives n = 0 and admits no
  tickets); `safrole_shape` and `safrole_wf` (τ' = H_T > τ; η' is four 32-octet hashes and keys
  stay 336 octets if they were). Typed views `ValidatorKey.View` (k_b, k_e, k_l, k_m as fixed-length
  vectors) and `etaView` (η as four `Vector UInt8 32`) with inverse conversions, keeping the public
  `List UInt8` representation.
- Auditing (`JAM/Theorems/Auditing.lean`, GP v0.8.1 §17, off-chain): `shuffle_perm` (ℱ is a
  permutation) and `shuffle_map`; tranche 0 draws at most ten reports (`tranche0_length_le`), each
  core at most once (`tranche0Indexed_nodup_cores`), each from **q** (`tranche0Indexed_mem`); no
  no-shows means no later-tranche selection (`laterSelected_zero`, `laterTranche_eq_nil`), and
  selection is monotone in the no-show count (`laterSelected_mono`); `audited_iff` (the Boolean
  decides U), U monotone in J_⊤ and in the current tranche (`audited_mono_positive`,
  `audited_mono_current`) but revoked by one negative judgment below the supermajority
  (`audited_false_of_negative`); the literal U collapses (`auditedLiteral_degenerate`, upstream
  candidate v0.8.1-A8); U's supermajority is §10's good-verdict count
  (`supermajority_iff_verdictGood`); `formVerdict_sound` (a formed verdict has §10's count, order and
  a defined outcome, each vote backed by an observed judgment) and `formVerdict_good_complete`.
  Scenario tests in `Tests/AuditingTest.lean` (no vectors exist for §17).
- Best chain (`JAM/BestChain.lean`, `JAM/Theorems/BestChain.lean`, GP v0.8.1 §19, off-chain; the
  finalized block, 𝐔 and the §17.3 disregard flags are inputs, GRANDPA is not modelled):
  `mem_bestHeads_iff` (the best heads are exactly the known acceptable blocks, (19.1)–(19.3) plus
  §17.3, maximising m of (19.4)), hence `bestHead?_acceptable`, `bestHead?_extends_finalized` and
  `bestHead?_maximal`; with unique hashes the best heads do not depend on the store's order
  (`mem_bestHeads_perm`, via `lookup_perm`, `ancestry_congr`, `acceptable_perm`, `metric_perm`); the
  finalized block is acceptable when audited and undisputed (`finalized_acceptable`), so a best head
  then exists (`bestHeads_ne_nil`); the chain reading of (19.2) is the stricter
  (`acceptable_head_of_chain`); `metric_child` (m(H) = m(P(H)) + 𝐓(H)). Readings v0.8.1-A21–A25 in
  `docs/upstream-candidates.md`. Scenario tests in `Tests/BestChainTest.lean` (no vectors exist for
  §19).
  **As a GRANDPA voting rule** (reading v0.8.1-A91: GRANDPA's $A(v, s, E)$ from a base block $E$,
  which §19 defines only at $E = \mathbf{H}^\natural$), `votingHeads r bs fin E`: the acceptable blocks
  (relative to $\mathbf{H}^\natural$) whose chain contains $E$, maximising m. Proved, with no
  hypothesis beyond the stated ones: the heads are exactly those (`mem_votingHeads_iff`,
  `votingHead?_contains_base`); at $E = \mathbf{H}^\natural$ it is `bestHeads`
  (`votingHeads_finalized`), and with unique hashes also at any finalized $E$
  (`votingHeads_of_finalized`); **totality**: a head exists when $E$ is known, extends
  $\mathbf{H}^\natural$, is audited (per reading), has no unfinalized ancestor that equivocates and
  no disregarded ancestor (`votingHeads_ne_nil`), or when $E$ is finalized and $\mathbf{H}^\natural$
  is audited and undisregarded (`votingHeads_ne_nil_of_finalized`); **the waits**: it returns
  nothing exactly when no acceptable block has $E$ in its chain (`votingHeads_eq_nil_iff`), e.g. for
  an unknown $E$ (`votingHeads_eq_nil_of_unknown`); for an unfinalized known $E$ with unique hashes, a
  head needs $E$ to extend $\mathbf{H}^\natural$ and its chain to have no unfinalized equivocation and
  no disregarded block (`votingHeads_ne_nil_needs`), and under the `chain` reading a head exists iff
  $E$'s block is acceptable (`votingHeads_chain_ne_nil_iff`). Under the `head` reading the wait is
  not a condition on $E$ alone (an unaudited $E$ with an audited child has a head). Supporting:
  `ancestry_subset`, `ancestry_total`, `ancestry_mem_store`, `acceptable_iff`. Not proved: stability
  as the view grows (adding blocks can add equivocations, (19.3), so acceptability is not monotone).
- Consensus, finality implies an honest audit (`JAM/Consensus/Finality.lean`,
  `JAM/Theorems/Consensus.lean`, GP v0.8.1 §17.3, §19; off-chain; GRANDPA not modelled;
  `docs/security.md`): a commit for $B$ (precommits for blocks $\ge B$ from distinct voters of a voter
  set, at least `threshold`) has at least $f+1$ precommits from distinct honest voters, each cast with
  every unfinalized block of $\mathrm{chain}(B)$ audited in that voter's view (`finality_honest_audit`).
  **Hypotheses**, all explicit: the block order is transitive; at most $f$ voters of the voter set (a
  parameter, not assumed to be $\kappa$) are not honest; $2f+1 \le$ threshold, or in
  `finality_honest_audit_supermajority` $3f \le n$ (covering GRANDPA's strict $3f < n$) with threshold $> (n+f)/2$; and the
  **voting discipline** (`Disciplined`: an honest voter precommits to $t$ only with every unfinalized
  block of $\mathrm{chain}(t)$ audited in its view; §17.3 with the chain reading of (19.2), A21),
  assumed, not derived. Signatures are abstracted (vote attribution as given; forgery is the reduction).
  A voter that precommits only to blocks §19 accepts under the `chain` reading meets the discipline in
  its store's view (`chainAudited_of_acceptable`, `storeLe_trans`). Composed with tier 2 in
  `finality_bad_report_le` (`proofs/AuditProofs/Finality.lean`, below). Not proved: GRANDPA safety. Blocks of $\mathrm{chain}(B)$ that a voter's
  view already counts as finalized are not covered: the view's `finalized` is unconstrained, and
  relating it to earlier commits (an induction over finality) is not proved.
- Security, authorization (`JAM/Theorems/Security/Authorization.lean`, GP v0.8.1 §6.4, §10,
  §11.2, §11.4; `docs/security.md`), for an accepted block under **any** crypto `c` and with no
  crypto hypothesis: every guarantee has 2–3 credentials from distinct validators assigned to its
  core by **M**/**M**\*, not offenders, each signature verifying under the validator's own key
  (`guarantees_authorized`); every assurance is signed by the prior-κ validator at its index, each
  at most once (`assurances_authorized`); every verdict has ⌊2/3|k|⌋+1 judgments from distinct
  validators of κ or λ, each verifying, and a defined outcome (`verdicts_authorized`); culprits and
  faults are signed by non-offender keys of λ ∪ κ (`offences_authorized`); the seal and entropy
  source verify under H_A, which in fallback mode is the slot's key and in ticket mode has the
  ticket as VRF output (`seal_authorized`). Each comes with an extractor from (σ, B) to the signed
  triples and a theorem that each triple verifies (`guaranteeClaims_valid`, `assuranceClaims_valid`,
  `judgmentClaims_valid`, `offenceClaims_valid`, `sealClaims_valid`): a reduction to forgery, read
  against a polynomial-time classical adversary only (JAM's curves are not quantum-safe). With at
  most a third of the judging set malicious (a hypothesis of this theorem only), a good or bad
  verdict carries a judgment of its direction from an honest validator (`verdict_has_honest_judge`).
  Not covered: ticket ring proofs and BLS (Beefy, outside Υ); "distinct" is distinct indices.
- Security, isolation and accounting (`JAM/Theorems/Security/Isolation.lean`, `Accounting.lean`,
  with the run invariant in `RunInv.lean`; GP v0.8.1 eq. B.9 and Appendix B.7; `docs/security.md`),
  for one accumulation $\Psi_A$ of a service $s$, under every crypto parameter. **Named hypothesis
  `IdRoom`** (accounts + gas/𝖬_N + 44 below the public id range): it excludes exactly the paper's
  undefined case v0.8.1-A77 (full id range) and is decidable from the inputs; under it `new` never
  overwrites an account (`new_no_overwrite`). Under IdRoom: an account $s$ is not and does not
  effectively supervise is unchanged, except new accounts $s$ creates at ids that had none
  (`psiA_isolation`); every changed account of $\mathbf{e}$ is in the returned modified set
  (`psiA_modified_sound`); total funds after plus outgoing deferred transfers equal total funds
  before plus incoming transfers, which are lost only when $s$ has no account (`psiA_conserves`).
  With no hypothesis: privileges and authorizer queues change only through the manager or the
  role's holder (`psiA_privileges`).
  For one parallel round $\Delta_*$ (`Round.lean`, `RoundFunds.lean`, GP v0.8.1 eq. `accpar`),
  under IdRoom for the round's gas (`roundGas`): an account changes only if a service of the round
  is it or its effective supervisor, or by preimages provided to its requests, or it is new and
  created by a service of the round (`accPar_isolation`); with the further hypothesis `hpart` (no
  transfer to a service whose effective supervisor also runs, which $\Delta_+$'s partition $T$
  ensures), total funds after plus outgoing transfers equal total funds before plus incoming
  transfers to accounts (`accPar_conserves`). A run with gas 0 and no inputs changes nothing
  (`psiA_zero`).
  For a whole block $\Upsilon$ (`Block.lean` for $\Delta_+$, `Upsilon.lean`; GP v0.8.1 §4, eq.
  `accseq` to 12.29, §12.4), for any crypto parameter. **Named hypothesis `BlockRoom σ σ'`**: IdRoom
  for the prior accounts and the gas the block's accumulation used, the sum of $G$ in the posterior
  statistics $\pi'_S$; decidable from $\sigma$ and $\sigma'$. Under it: an account whose service and
  effective supervisor were not accumulated (zero record in $\pi'_S$) is kept, with at most
  preimages provided, and an id with no account still has none or holds one created in this slot
  by an accumulated service (`block_isolation`, with the further **named hypothesis `hsc`**: the
  account's recorded `supervisorCreated` is not $\mathbf{H}_T$, decidable from $\sigma$ and true in
  every state reached from a genesis with creation slots at most its $\tau$, argued in
  `docs/security.md`, not proved); total funds after are at most total funds before
  (`block_no_mint`; transfers to an account ejected earlier in the block, and transfers pending when
  $\Delta_+$ stops, are lost by the paper's definitions). $\Delta_+$'s partition gives `hpart`
  (`accSeq_hpart`).
- Security, state-root binding (`JAM/Theorems/Security/StateRoot.lean`, `StateRootTrie.lean`; GP
  v0.8.1 Appendix D; `docs/security.md`, "State root"), with no crypto hypothesis. Two different
  states with the same state root yield, by an explicit extractor (`extractState`), a break of
  **H₂₅₅** (Blake2b-256 with its first bit cleared): two different strings with equal H₂₅₅, or a
  string with H₂₅₅ = 0 (`stateRoot_binding`). Not full Blake2b-256: the branch node B(l, r) drops
  the first bit of l, and an empty subtree is 0³², so neither weakening can be avoided for the
  paper's trie. **Named hypothesis `State.Canonical p σ`** for each state: the model's inverse of T
  (`StateDecode.decodeState`) recovers σ from T(σ). It is per state and checkable by running the
  decoder; that reached states are canonical is **not** claimed. Under it, T is injective
  (`serialize_injective`) and every state key is 31 octets (`serialize_keys`). The trie alone binds
  any two dictionaries with 31-octet keys (`root_binding`), and anything extracted is a break
  whatever the inputs (`extractRoot_valid`, `extractState_valid`). What is bound is σ as the model
  holds it: the paper's state keys keep 27 octets of H(**x**), so paper states whose storage or
  request keys agree there (a 216-bit truncated collision, ~2¹⁰⁸ generic work) share a root.
- Security, chain binding (`JAM/Theorems/Security/Chain.lean`, `ChainExtrinsic.lean`; GP v0.8.1 §5, Appendix C;
  `docs/security.md`, "Chain"), with no crypto hypothesis. Two different canonical headers with the
  same hash H(E(H)) yield, by an explicit extractor, a collision of full Blake2b-256
  (`header_binding`); two linked chains of canonical headers (each H_P the previous header's hash)
  with the same head hash yield one unless one chain is a suffix of the other (`chain_binding`,
  `chain_binding_length`), and anything extracted is a collision whatever the headers
  (`extractChain_valid`). Through H_R the head hash binds the state before each block, up to a
  Blake2b-256 collision or a break of H₂₅₅ (`chain_states_binding`). An accepted block satisfies
  the H_R and H_X checks these use, and the H_P check when the chain retains a header
  (`importBlockWith_header`; with none, nothing is said of H_P). Two different canonical
  extrinsics with the same H_X yield a collision (`extrinsic_binding`, `ChainExtrinsic.lean`; at
  one of three levels, since H_X hashes part hashes and holds preimage data and work reports by
  hash), and so do two different same-length block lists with the same head hash
  (`blocks_binding`); named hypothesis `Extrinsic.Canonical p x`, each part decodes back. **Named hypothesis
  `Header.Canonical p h`** for each header: the model's `Header.decode p` recovers it from E(H);
  checkable, and that accepted headers are canonical is **not** claimed. Not bound: the chain's
  length (a suffix has the same head) and the head block's posterior state.
- Security, bounded block cost (`JAM/Theorems/Security/Cost.lean`, `CostSteps.lean`,
  `CostExtrinsic.lean`; GP v0.8.1 §6.7, §10–§12, Appendix A–B; `docs/security.md`, "Cost"), for an
  accepted block under **any** crypto `c` and with no other hypothesis. Each Ψ_A run (the only PVM
  invocation in Υ) uses at most min(g, 2⁶⁴ − 1) of its gas g (`psiA_gasUsed_le`), and the deferred
  transfers it returns cost 𝖢_T + their gas each, out of that (`psiA_xferCost_le`); per round and over
  Δ₊ the gas used is bounded by the round's gas and by g plus the gas of delivered transfers
  (`accPar_gas`, `accSeq_gas`); for the block, the sum of G in π′_S less the gas carried by delivered
  transfers is at most the budget max(𝖦_T, 𝖦_A·𝖢 + Σχ_z) (`block_gas`, `block_gas_burned`). Ψ reaches
  its result within 2(|c| + 1)·(gas consumed) + 2|c| + 2 machine steps (`psi_steps`), with
  |c| ≤ 2²⁵ (`codeSize_le`). Every extrinsic list and each guarantee's sizes are bounded by the
  paper's constants (`extrinsic_bounds`). **Not** proved: a bound on the sum of G itself (gas passed
  in transfers is counted again in every round), a bound of the budget by 𝖦_T (the manager sets
  χ_z), a block-level step bound (argued in prose in `docs/security.md`), or work outside the PVM.
- Security, bad work (`JAM/Theorems/Security/BadWork.lean`, GP v0.8.1 §10–§12; `docs/security.md`),
  for an accepted block or chain under **any** crypto `c` and with no other hypothesis: a report
  newly judged bad or wonky is not among the block's newly available reports, is in ρ′ only if the
  same block guarantees it, and if it was pending in ρ is gone from ρ′ (`newly_judged_cleared`);
  along a chain ψ_G, ψ_B, ψ_W, ψ_O only grow and no verdict is accepted on a judged report
  (`judged_permanent`); every culprit and fault key becomes a new offender, ψ′_O is exactly ψ_O plus
  them, and no one is punished over a wonky verdict (`culprits_punished`); a key in ψ_O guarantees
  in no later block (`offender_never_guarantees`); a report enters ψ_B only through a bad verdict
  with a negative judgment, signed and verifying, from outside any set of at most a third of the
  judges (`newly_bad_has_honest_judge`, `bad_has_honest_judge`). Not proved because the paper does
  not give it: that a report in ψ_B cannot be guaranteed or accumulated later, that a bad verdict
  stops a report waiting in ω, or that a bad verdict has culprits (see `docs/security.md`).

**Provenance.** The model was written from the Gray Paper and the test vectors only. No other PVM
or JAM implementation was consulted.

## Theorems about real binaries

Most theorems below are stated for any blob that passes a given list of **code facts**:
`checkCode p facts = true`, meaning the decoded instruction at each index, block starts and
jump-table entries. For both vendored binaries, the kernel proves this of the actual octets:
- witness: `Services.Witness.CodeCheck.checkCode_ok`;
- bootstrap: `Services.Bootstrap.CodeCheck.checkCode_ok`, in `Services/Bootstrap/CodeOk.lean`.

Each blob is represented to the kernel as one natural number (`PVM.NatBlob`).

### Witness service (`Services/Witness/`)

- **`Rejects.refine_rejects`** (`Services/Witness/Rejects.lean`).
  - *Statement:* take a work item whose code is the vendored witness binary, refined with the
    full-chain parameters and a gas limit of at least `gasBound` (about 4.1 × 10⁷, under 1% of
    the 5 × 10⁹ refine limit). Then for every core index c < 2¹⁶, item index i < 2¹⁶, service
    id < 2³², and payload that is either empty or 1–15 octets whose first octet is at least 12,
    Ψ_R's result is exactly ℰ(`Rejected(BadPayload)`) = [12, 0].
  - *Assumed:* nothing about the code. Its sections, code facts, block costs, layout and heap
    bounds are all checked by the kernel.
  - *Built from:*
    - `PsiREmpty.psiR_rejects_exact`, which says the same for any blob with witness's code facts
      and layout;
    - `PsiREmpty.psiR_rejects` (milestone A′), the "[12, 0] or ∞" form;
    - `PsiR.psiR_badTag` and `PsiREmpty.psiR_empty`;
    - the gas-free runs `BadPayload.run_badTag` and `EmptyPayload.run_empty`.
- **`Confined.accumulate_confined`** and **`Confined.refine_noExports`**
  (`Services/Witness/Confined.lean`).
  - *Statement:* for every state, input and gas, accumulating witness changes nothing outside its
    own account, and its refine exports no segments.
  - *Assumed:* nothing about the code. The kernel scans every opcode position of the binary for
    `ecalli` (`CodeCheck.hostIds_ok`).
- **Function summaries used along the way:**
  - `memcpy_small` (`Memcpy.lean`): the compiler's `memcpy` for fewer than 16 octets;
  - `decodeU32` (`DecodeU32.lean`): the SDK's `u32` decoder, for every n < 2³²;
  - `decodeC` (`DecodeC.lean`): the inlined decode of the core index, for every c < 2¹⁶;
  - `prefix_from_Y` (`Prefix.lean`): the first 702 steps of refine, from Y's starting state.

An independent kernel, nanoda as vendored by
[witness-lean](https://github.com/ascrivener/witness-lean), also accepted all 18,571 nodes of
`psiR_rejects`. See the README's [witness-lean section](../README.md#checking-on-chain-witness-lean).

### Bootstrap service: refine (`Services/Bootstrap/`)

- **Malformed payload: the empty payload panics.** `psiR_empty`
  (`Services/Bootstrap/PsiREmpty.lean`).
  - *Statement:* for every c < 2¹⁶, i < 2¹⁶ and service id < 2³², with an empty payload, Ψ_R's
    result is ☇ (panic) or ∞. The decode of `Instructions` fails and the service's `unwrap`
    traps at pc 6377.
  - *Scope:* the empty payload is the only malformed payload covered so far.
- **Empty instruction list.** `psiR_noinstr` (`Services/Bootstrap/NoInstr.lean`).
  - *Statement:* for every c < 2¹⁶, i < 2¹⁶, service id < 2³² and 32-octet salt, with payload
    ℰ(`Instructions { instructions: [], salt }`) = [0] ⌢ salt, Ψ_R's result is
    ℰ(`BootstrapWorkOutput { instructions: [], work_item_index: i }`) = [0] ⌢ ℰ₂(i), or ∞.
  - *Built from:* `NoInstrArgs`, `NoInstrHead`, `NoInstrTail1`–`8` (one per hex-digit count of
    the service id, which the service logs) and `NoInstrFinish`.
- *Assumed by both:*
  - the looked-up code has the deployed layout and passes `checkCode` for bootstrap's code facts;
  - the heap bounds are `(48, 1044430)`;
  - the full-chain parameters.

  The kernel proves the code facts of the vendored blob (`CodeOk.checkCode_ok`), and since step 10
  (#239) also its layout and heap bounds (`Vendored.layout_ok`, `Vendored.heap_ok`,
  `Vendored.isBootstrap_preimage`). These two theorems are not restated for the deployed blob; T1c
  is (`refine_t1c_deployed`, below). There is no gas bound, so the "or ∞" remains.
- **Pass-through and `Export` payloads (T1c, first milestone).** `refine_milestone`
  (`Services/Bootstrap/Refine/Milestone.lean`).
  - *Statement:* for a work item whose code is bootstrap (`IsBootstrap`), c < 2¹⁶, i < 2¹⁶, service id
    < 2³², and payload y = ℰ(`Instructions { is, salt }`) ⌢ rest with 1 ≤ |is| < 128 well-formed
    instructions, each passed through (fixed-width, `Lookup` only with eager = false) or `ExportSegs`, and
    |y| + 48 ≤ 2²⁴: `Spec.refine` under the GP refine host functions (`RSem.run`) returns some output
    and exports, and Ψ_R's result and exports are those; or ∞ with no exports; or the run reaches a
    failed allocation (`ExhaustsHeap`).
  - *Not yet proved:* that a failed allocation then ends in ☇ with no exports (a named later obligation;
    T1 keeps the full claim).
  - *Assumed:* `VendoredFacts` (the vendored blob's layout, three read-only tables and `Fmt.FmtRO`, the
    read-only slices the Fmt summaries read; all about the constant blob, proved by the kernel in step 10
    of `docs/bootstrap-target.md`: `Vendored.vendoredFacts`, #239) and `FmtHyps` (three log / `Debug` lines: `ArgsLineOk`, `ExportFmtOk`,
    `DebugLineOk`; to be discharged by the fmt summaries).
  - *Not covered:* eager `Lookup`, `Import`, `RandomStorageRefine`, the variable-width instructions,
    n ≥ 128.
  - *Built from:* `Refine/Top.lean` (`refine_core`: the arguments' parse `ArgsAll.refine_args`, then
    `from4680`), `Refine/RunMixed.lean` (the decode, transform loop and output), `Refine/SpecRun.lean`
    (`Spec.refine`'s run on these payloads).
- **T1c: canonical payloads, every instruction but `Import` and `RandomStorageRefine`.** `refine_t1c`
  (`Services/Bootstrap/Refine/T1c.lean`).
  - *Statement:* for a work item whose code is bootstrap with T1c's code tiers (`IsBootstrapC`), c < 2¹⁶,
    i < 2¹⁶, service id < 2³², and payload y = ℰ(`Instructions { is, salt }`) ⌢ rest with 1 ≤ |is|
    instructions well-formed for C = `Consts.ofParams Params.full rk` (any rk), none `Import` or
    `RandomStorageRefine`, and |y| + 48 ≤ 2²⁴ (so |is| < 2²⁴): `Spec.refine C` under the GP refine host
    functions (`RSem.run`) returns some output and exports, and Ψ_R's result and exports are those; or ∞ with
    no exports; or the run reaches a failed allocation (`ExhaustsHeap`). The output passes every instruction
    through, returns `ExportSegs ds` as `Exported |ds|` and an eager `Lookup s h` as `LookedUp (lk s h)`.
  - *Assumed:*
    - `VendoredFactsC`: `VendoredFacts` and the drop table's entry 8 (read-only offset 32), about the constant
      blob; proved by the kernel (`Vendored.vendoredFactsC`, step 10, #239);
    - `IsBootstrapC`: `IsBootstrap` plus `checkCode` for the append-only tiers `CodeT1B` and `CodeT1C`. The
      kernel proves it of the deployed binary (`Vendored.isBootstrapC_preimage`, step 10, #239);
    - `FmtHypsC C`: four log / `Debug` lines (`ArgsLineOk`, `ExportFmtOk`, `LookupFmtOk`, and `DebugLineOk` for
      `SlotT.DRt C`), stated at the host contract's gas cap 2⁶², to be discharged by the fmt summaries. The cap
      is 2⁶² rather than 2²⁷ because the eager `Lookup`'s gas, 1125 + ⌈264 |d| / 1024⌉, must fit under it for
      every preimage d; Ψ_M's lift holds at any cap;
    - `hnoimport`: no `Import` (deferred; Adam);
    - `hrsr`: no `RandomStorageRefine` (decision of 2026-11-13);
    - `hpre`: every preimage the historical lookup at the anchor returns is shorter than 2⁶³ octets.
  - *Not yet proved:* that a failed allocation then ends in ☇ with no exports (the named later obligation).
  - *Not covered (deferred):* `Import`, `RandomStorageRefine`, n = 0 (the separate `psiR_noinstr`), and
    non-canonical payloads (M2).
  - *Built from:* `Refine/TopT.lean` (`refine_coreT`: `ArgsAll.refine_args`, which also carries 𝖢 = 341 and
    𝖰 = 80 at 196616 / 196680 from the parameter chain, then `from4680T`), `Refine/RunT.lean` (`run_t`: the
    decode with per-kind packages `PkgAll`, the loop `LoopT.loop_t` with the invariant `InvT.Inv`, and
    `ExitRunW.exit_runW`), `Refine/SpecRunT.lean` (`Spec.refine`'s run on these payloads).
- **T1c for the deployed binary.** `Vendored.refine_t1c_deployed` (`Services/Bootstrap/Vendored/Deployed.lean`,
  step 10, #239): `refine_t1c` for a work item whose looked-up code is the deployed binary `Blob.preimage`
  (the octets of `services/bootstrap/jam-bootstrap-service.jam`), with `VendoredFactsC` and `IsBootstrapC`
  gone: the kernel proves them (`Vendored/Facts.lean`: `layout_ok`, `heap_ok`, one `decide +kernel` per
  read-only slice, and the existing code-fact checks). *Assumed:* `FmtHypsC`, `hnoimport`, `hrsr`, `hpre`.
- **The `Instructions` decode loop, for lists of `Checkpoint`.** `DecodeLoop.loop` and
  `DecodeLoop.pass` (`Services/Bootstrap/DecodeLoop.lean`).
  - *Statement:* from the loop's state after k of n elements, the loop at pc 680 decodes the
    remaining elements, each one a `Checkpoint` (tag 15). Each 232-octet value goes into its
    buffer slot. The loop then leaves for pc 562 with all n `Checkpoint`s in the buffer, and
    changes only its stack frame, the reader and the buffer.
  - *Assumed:* n < 128, and the buffer is 8-aligned, lies after the payload in the heap and stays
    below 2³¹ (`Ok`). The loop invariant `Inv` fixes the frame's concrete addresses.
  - *Scope:* this is a loop lemma. It is **not yet composed** into a Ψ_R theorem for a payload of
    `Checkpoint`s, and other instruction kinds are not covered.
- **The decode loop, for any instruction.** `Decode.Loop.loop` and `Decode.Elems`
  (`Services/Bootstrap/Decode/Loop.lean`, `Elems.lean`).
  - *Statement:* `ElemOk enc Rep` says that `Instruction::decode`, entered after the first octet of
    the encoding `enc`, reads the rest, returns to the loop and leaves a value satisfying `Rep` (and not
    the error word) in its slot. If every element of a payload `es` has an `ElemOk`, the loop at 680
    decodes them all: it leaves for 562 with value j, satisfying `reps j`, in buffer slot j, and changes
    only the stack, the reader and the buffer. This generalizes `DecodeLoop.loop` from `Checkpoint`s to
    any list. `Elems` gives the `ElemOk` of `Checkpoint`, `Panic` and `Benchmark` (`unit`), and of
    `Zombify`, `Exported`, `Yield`, `Solicit`, `Forget`, `Eject`, `Upgrade`, `Lookup`, `Transfer` and
    `RandomStorageRefine`, each saying the
    slot holds the discriminant and then the encoding's fields at their offsets.
  - *Assumed:* fewer than 128 elements (a one-octet length), each encoding non-empty, the buffer
    8-aligned after the payload and below 2^31 (`Ok`); the stack writable from its bottom
    (4278050816, the blob's 8192-octet stack) to the loop's frame.
  - *Scope:* `ElemOk`s for the remaining variants (Assign and the Vec/Option ones)
    are not stated yet; the loop is not yet composed into a Ψ_R theorem.
- **The decode loops at any frame base.** `Decode.Loop.ElemOkF`, `passF`, `loopF`,
  `Decode.LoopA.ElemOkAF`, `passAF`, `loopAF`, the adapters `Decode.Elems.*F` and
  `Decode.Assign.assign_elemF` (`Services/Bootstrap/Decode/LoopF.lean`, `Loop.lean`, `LoopA.lean`,
  `LoopAPass.lean`, `Elems.lean`, `Assign.lean`).
  - *Statement:* the decode loop's theorems with the decoder's frame at any base F (every stack
    address F + const), the reader at RD, the payload at P0 and the reader's length Lt, under `Lay F RD`
    (F at least 2048 above the stack's bottom and 8-aligned, RD above the loop's frame) and `OkF`
    (the payload in the heap, from 206864). Accumulate runs the same loop 1160 octets lower; refine's
    theorems (`ElemOk`, `pass`, `loop`, `ElemOkA`, `passA`, `loopA`, each adapter) are these at
    F = 4278057632, RD = 4278058648, P0 = 206913, with unchanged statements.
- **Refine's output encoder: the writer, the dispatch and every variant of fixed width.**
  `Encode.Writer.extend_ok`, `Encode.Enc.dispatch`, `EncOk`, and the variants `unit`, `zombify`,
  `exported`, `yield`, `solicit`, `forget`, `eject`, `upgrade`, `lookup`, `transfer`,
  `random_storage_refine` (`Services/Bootstrap/Encode/Writer.lean`, `Dispatch.lean`, `Segs.lean`,
  `Fixed.lean`, `Variants.lean`, `Yield.lean`).
  - *Statement:* `Vec<u8>::extend_from_slice` (58508) without growth appends n octets and stores
    `len + n`. `Instruction::encode_to` (30145) dispatches on the value's discriminant word
    2^63 + t − 1 (1 ≤ t ≤ 24) through its table at 67376 to the variant's arm. `EncOk p P enc Rep` is
    the contract of one element at any frame base F: a value satisfying `Rep`, with room for `enc` in
    the writer (`Lay`), is encoded by appending exactly `enc`. The function changes memory only in
    [F − 136, F), in the octets it appends and in the writer's length, and returns with ω₁, ω₅, ω₆ as
    they were. Each variant's `Rep` is the decode side's (`Decode.Elems`), so a value
    `Instruction::decode` produced from an encoding is encoded back to the same octets.
  - *Assumed:* the 100-octet table at 67376 as read-only data, F above it, and the value, the writer,
    the appended octets and the stack below F apart (`Lay`).
  - *Scope:* the variants with a `Vec` or `Option` field (Assign and the rest) are not done yet.
    The encoder's code facts are in `CodeX` (`fnRangesX`, with `jumpRangesX` for the arms' jump-table
    entries).
- **Refine's output encoder, whole** (`Encode.Prefix.prefix_small`, `Encode.Loop.loop`,
  `Encode.Loop.encode_ok`; `Services/Bootstrap/Encode/Prefix.lean`, `Top.lean`, `Loop.lean`).
  - *Statement:* from 30073, where refine's body enters with a fresh buffer of 232 n + 6 octets, for
    0 < n < 128 instructions at E each encoding to `enc j` by `EncOk`, the encoder writes
    ℰ(n) = [n] (the length prefix, 30977), the n encodings in order (the element loop) and the work
    item's 2-octet `work_item_index`, stores the result `{cap, buf, off + 3}` and returns. Memory changes
    only in the stack around its frame, the result and the buffer.
  - *Assumed:* `LayL`: the frame, the elements, the buffer and the work item apart (the buffer at least
    24 octets from the elements), the output fitting the buffer, and each element's `Rep` at entry.
  - *Scope:* the variants with a `Vec` or `Option` field (Assign and the rest) have no `EncOk` yet, so
    `encode_ok` covers outputs of fixed-width instructions only; n = 0 and the allocation before 30073
    are not done; the pass-through copy in refine's transform loop is next.
- **`Instruction::decode`'s tag dispatch, for every tag.** `Decode.Tag.dispatch`, `reject` and
  `unit_variant` (`Services/Bootstrap/Decode/Tag.lean`).
  - *Statement:* from 20626, where the reader has just read the tag octet into the function's
    frame at A:
    - for each tag t < 25, the 32-bit offset table at 67476 sends the run to t's decoder
      `handler t`, changing nothing but ω₇ and ω₈ (`dispatch`);
    - if the reader failed or t ≥ 25, the function returns the error word 2^64 − 2 in its result
      slot (`reject`);
    - for the variants without fields (`Checkpoint`, `Panic`, `Benchmark`), the function returns
      their discriminant word 2^63 + t − 1 (`unit_variant`).

    In each case the function restores ω₀, ω₅, ω₆ and sp from the frame and returns.
  - *Assumed:* the offset table's 100 octets (read-only data) and the frame's saved words. Unlike
    `DecodeLoop`, the frame address A and the slot O are arbitrary, so the theorems also serve the
    decode of work outputs in accumulate.
  - *Scope:* the decoders of the 22 variants with fields are not covered yet. The code facts now
    cover all of `Instruction::decode`, from two traced payloads that between them hold every
    instruction kind, plus the whole range 20626 … 22145.
- **The compiler's `memset`, zeroing an aligned buffer.** `Memzero.memzero`
  (`Services/Bootstrap/Memzero.lean`).
  - *Statement:* called at 70133 with an 8-aligned D, the octet 0 and n a multiple of 8 and at
    least 16, `memset` zeroes D … D + n, changes no other memory and returns.
  - *Scope:* only that case (the word loop). Other fill octets, unaligned destinations and short or
    ragged lengths take paths not covered yet. `Transfer`'s decoder uses this case for its memo.
- **`Instruction::decode` for variants with fixed-width fields.** `Decode.Fixed.zombify`,
  `exported` and `read_u64` (`Services/Bootstrap/Decode/Fixed.lean`).
  - *Statement:* from 20626 with tag 3 (`Zombify { ejector: u32 }`) or 20 (`Exported { count: u64 }`),
    and the reader holding enough octets, the function returns the variant in its slot O: the
    discriminant word 2^63 + t − 1 at O and the field's octets, copied from the payload, at O + 8.
    The reader is advanced by the field's width. Memory changes only in the stack below the frame,
    the reader and the slot. `read_u64` summarizes the shared `u64` reader at 3791, which every `u64`
    field goes through.
  - *Scope:* the other variants are not covered yet.
- **`Instruction::decode` for variants with a hash field.** `Decode.Hash.yield`
  (`Services/Bootstrap/Decode/Hash.lean`).
  - *Statement:* from 20626 with tag 14 (`Yield { hash }`) and the reader holding at least 32
    octets, the function reads the hash into its frame (`read_big_sp`), copies it to O + 8 and puts
    the discriminant word 2^63 + 13 at O. The reader is advanced by 32. Memory changes only in
    A − 88 … A + 32, the reader and O … O + 40.
  - *Scope:* `CreateService` is not covered yet (`Provide`: see `provide_hash` and `provide_inline_*`).
- **`Instruction::decode` for a hash and a `u64`.** `Decode.HashU64.solicit` and `forget`
  (`Services/Bootstrap/Decode/HashU64.lean`).
  - *Statement:* from 20626 with tag 6 (`Solicit { hash, len }`) and the reader holding at least 40
    octets, the function returns the variant in its slot O: the discriminant word 2^63 + 5 at O, the
    hash at O + 8 and `len`'s 8 octets at O + 40, all copied from the payload. The reader is advanced
    by 40. Memory changes only in the 176 octets below the frame, the reader and O … O + 48.
    `forget` is the same for tag 7 (`Forget { hash, len }`, word 2^63 + 6).
    `U32Hash.eject` (`Services/Bootstrap/Decode/U32Hash.lean`) does the same for tag 4
    (`Eject { target: u32, code_hash }`, word 2^63 + 3): the hash at O + 8 and `target` at O + 40,
    the reader advanced by 36.
    `Upgrade.upgrade` (`Services/Bootstrap/Decode/Upgrade.lean`) does the same for tag 1
    (`Upgrade { code_hash, min_item_gas, min_memo_gas }`, word 2^63): the hash at O + 8 and the two
    `u64`s at O + 40 and O + 48, the reader advanced by 48, through three reads.
    `Lookup.lookup` (`Services/Bootstrap/Decode/Lookup.lean`) does the same for tag 8
    (`Lookup { service: u32, hash, eager: bool }`, word 2^63 + 7): `service` at O + 8, the hash at
    O + 12 and the bool at O + 44, given that the payload's bool octet is 0 or 1; the reader advanced
    by 37.
  - *How:* a helper with its own 88-octet frame reads the hash (`read_big_sp`), moves it, reads the
    `u64` (`read_ok`) and stores the variant (`s1`, `s2`, `s3`).
- **`Instruction::decode` for `RandomStorageRefine`.** `Decode.RandomStorageRefine.random_storage_refine`
  (`Services/Bootstrap/Decode/RandomStorageRefine.lean`).
  - *Statement:* from 20626 with tag 21 (`RandomStorageRefine { seed: u64, n: u8 }`) and the reader
    holding at least 9 octets, the function returns the variant in its slot O: the discriminant word
    2^63 + 20 at O, `seed` at O + 8 and `n` at O + 16, copied from the payload (any octet for `n`). The
    reader is advanced by 9. Memory changes only in A − 144 … A + 24, the reader and O … O + 17.
  - *How:* the decoder's 56-octet frame and a shared helper for a `(u64, u8)` pair (35406, jump-table
    entry 825), which reads both (`read_ok`) and writes `Ok` with them at A (`r1` … `r4`).
- **`Instruction::decode` for `Transfer`.** `Decode.Transfer.transfer`
  (`Services/Bootstrap/Decode/Transfer.lean`).
  - *Statement:* from 20626 with tag 2 (`Transfer { destination: u32, amount: u64, gas_limit: u64,
    memo }`) and the reader holding at least 148 octets, the function returns the variant in its slot
    O: the discriminant word 2^63 + 1 at O, the 128-octet memo at O + 8, `amount` at O + 136,
    `gas_limit` at O + 144 and `destination` at O + 152, all copied from the payload. The reader is
    advanced by 148. Memory changes only in the 264 octets below the frame, the reader and O … O + 156.
  - *Assumed:* A and O 8-aligned; the stack, reader, payload and slot apart.
  - *How:* a 176-octet frame; three `read_ok`s park the integers, `memzero` clears the memo's buffer,
    `read_big_sp` reads the memo into it and `memcpy_big_aligned` copies it to O + 8 (`t1` … `t7`).

- **`Instruction::decode` of `LookedUp { data: Option<Vec<u8>> }`, without allocation.**
  `Decode.LookedUp.looked_up_none` and `looked_up_empty` (`Services/Bootstrap/Decode/LookedUp.lean`).
  - *Statement:* from 20626 with tag 18, if the reader's next octet is 0 (`None`), the function
    returns the discriminant word 2^63 + 17 at O and the niche word 2^64 − 1 at O + 8, and advances
    the reader by 1 (`looked_up_none`). If the next octets are 1 (`Some`) and ℰ(0) (length 0), it
    returns 2^63 + 17 at O and the empty `Vec` `{cap 0, ptr 1, len 0}` at O + 8, and advances the
    reader by 2 (`looked_up_empty`). Memory changes only in the callees' frames below A, the reader
    and O … O + 32.
  - *How:* `Option<Vec<u8>>::decode` (35937) reads the tag (`read_ok`). For `Some`, it decodes the
    length (`decodeU32`) and calls `read_vec` (3473), which for n = 0 neither reads nor allocates
    (`VecU8.vec_u8_empty`).
  - *Also proved, not yet composed:* the steps of `read_vec` for 1 ≤ n ≤ 16384 (one chunk) and of
    `finish_grow`'s path through `alloc` (`VecU8.v1` … `v3`, `g1`, `g2`). `AllocOk.alloc_ok`
    (`Services/Bootstrap/Decode/AllocOk.lean`) is `alloc` (40494) for any successful model `alloc`, growing the heap or not, as one statement.
  - *Scope:* non-empty `Some` payloads are not covered yet. The code facts lack `read_vec`'s and
    `finish_grow`'s realloc paths and the error exits. The allocator's wrapper theorems also don't
    state that page access outside the heap is kept, so the payload's readability after an `alloc`
    can't be shown yet.

- **`Instruction::decode` of the single-`Vec` variants with no elements.**
  `Decode.VecEmpty.vec_empty` (`Services/Bootstrap/Decode/VecEmpty.lean`).
  - *Statement:* from 20626 with tag 5 (`DeleteItems`), 10 (`Export`), 19 (`Imported`) or 9
    (`Import`), and the reader's next octet ℰ(0), the function returns the discriminant word
    (2^63 + 4, 2^63 + 9, 2^63 + 18 or 2^63 + 8) at O and the empty `Vec` `{cap 0, ptr 8, len 0}` at
    O + 8. The reader is advanced by
    1. Nothing is allocated. Memory changes only in A − 176 … A, the reader and O … O + 32.
  - *How:* the four decoders share one shape: a helper frame, `decodeU32` for the length, and the
    element reader at 8 or 3100 (`vec_elems_empty`, `vec_pairs_empty` for n = 0).
  - *Scope:* non-empty vectors allocate, and are not covered yet (see the previous item's scope).

- **`Instruction::decode` of the other `Vec`/`Option` variants, in their cases without allocation.**
  `Decode.Provide.provide_hash`, `Decode.RandomStorage.random_storage_err`, `Decode.Bless.bless_empty`
  and `Decode.Designate.designate_empty` (`Services/Bootstrap/Decode/`).
  - *Statement:* from 20626, each returns the variant in its slot O with the reader advanced past
    its encoding:
    - `Provide { service, preimage: Hash(hash) }` (tag 17): the discriminant word 2^63 + 16 at O,
      the preimage's tag 0 at O + 8, `hash` at O + 9 and `service` at O + 48 (37 octets read);
    - `RandomStorageAccumulate(Err(()))` (tag 22): 2^63 + 21 at O and the niche word 2^64 − 1 at
      O + 8 (1 octet read);
    - `Bless` with no always-accumulate entries (tag 11): 2^63 + 10 at O, the empty `Vec`
      `{cap 0, ptr 8, len 0}` at O + 8 and the four `u32`s at O + 32 … O + 44 (17 octets read);
    - `Designate` with no keys (tag 13): 2^63 + 12 at O and `{cap 0, ptr 1, len 0}` at O + 8 (1 octet
      read). The bound check against 3·𝖢 (𝖢 read from 196616) passes for n = 0 whatever 𝖢 is.

    Memory changes only in the callees' frames below A (and the result slot at A for `Designate`),
    the reader and the slot.
  - *Scope:* `RandomStorageAccumulate(Ok(keys))` and non-empty `Bless` and `Designate` allocate, and
    are not covered yet. `Provide` with `Inline(bytes)`: see the next item.

- **`Instruction::decode` of `Provide { service, preimage: Inline(bytes) }`.**
  `Decode.Provide.provide_inline_small` and `provide_inline_big`
  (`Services/Bootstrap/Decode/ProvideInline.lean`).
  - *Statement:* from 20626 with tag 17, and the reader holding the service (4 octets), the preimage
    tag 1, ℰ(n) and n octets, `Provide`'s helper keeps the tag word 1 and decodes n (`decodeU32`). It
    then reads the bytes with `read_vec` into a `Vec` at H + 80 and moves the `Vec` with unaligned
    stores. `Instruction::decode` returns the discriminant word 2^63 + 16 at O, the tag 1 at O + 8,
    the `Vec` `{cap n, ptr q, len n}` at O + 16 and the service at O + 48, with the n octets at q. The
    reader is advanced by 5 + |ℰ(n)| + n.
    - 1 ≤ n ≤ 16384: q is the model's `alloc` of ⌈n/32⌉ units, and the heap holds the state after it
      (`vec_u8_small`).
    - 16384 < n < 2³⁰ − 64: through `vec_u8_big`, with the same two outcomes. Either the variant is
      returned, q an allocated chunk of ⌈n/32⌉ + 1 units of the state after the `realloc`s, or the
      run stops at a `realloc` the model fails (33055, ω₇ = 0).
  - *How:* `pi_pre` runs from 20626 to `read_vec`'s call and `pi_post` from its return to t. The new
    steps are `q3`, `q4`, `q5` and `p5i`. `q5`'s overlapping stores are checked octet by octet.
  - *Assumed:* as `vec_u8_small` / `vec_u8_big`, with `Instruction::decode`'s frame at A, the helper's
    frame at A − 152, and the reader, the slot and the payload above A.
  - *Setting:* the payload above A is not the decode loop's setting (see `vec_u8_small`). The loop
    uses `provide_inline_heap` (below) for n ≤ 16384.

- **`Vec<u8>`, `LookedUp { Some(bytes) }` and `Provide { Inline(bytes) }` with the payload in the heap
  (1 ≤ n ≤ 16384).** `Decode.VecU8.vec_u8_heap` (`Services/Bootstrap/Decode/VecU8Heap.lean`),
  `Decode.LookedUp.looked_up_heap` (`LookedUpHeap.lean`) and `Decode.Provide.provide_inline_heap`
  (`ProvideInlineHeap.lean`).
  - *Statement:* as `vec_u8_small`, `looked_up_small` and `provide_inline_small`, in the decode loop's
    setting. The payload (the whole encoding) lies inside the data of an allocated chunk, the
    allocator's context is `HeapCtx`, and the run is under `refineContractK cap` (cap ≥ 2²⁷). The
    `alloc` is `HeapCtx.alloc_call`, with two outcomes:
    - the model's `alloc` of ⌈n/32⌉ units gives `(q, s')`: the variant is returned with the `Vec`
      `{cap n, ptr q, len n}` and the n payload octets at q. The context is kept for `s'`, every
      allocated chunk of `s` is kept with its data, the block is a new allocated chunk, and page
      entries outside the heap are kept;
    - the model's `alloc` fails: the run reaches the `alloc` wrapper's return (40611) with null.

    All three also keep memory below 196608 (contents and readability), the globals (`Glob`)
    and the stack's writability.
  - *How:* the payload survives the `alloc` because `alloc` keeps every allocated chunk and writes
    only off their data (`HKeep`, `off_hdr_data`); the reader's writes stay in the new block
    (`data_disj`). `read_low` is the reader for a source below its frames.

- **`LookedUp` and `Provide` as decode-loop elements.** `Decode.LookupProvideElem`
  (`Services/Bootstrap/Decode/LookupProvideElem.lean`), at any frame base F (`Lay F RD`).
  - *Statement:* `looked_up_noneF` ([18, 0]) and `provide_hashF` (17 :: s ++ 0 :: h) are `ElemOkF`s.
    Their slots hold the discriminant, then the `None` niche 2⁶⁴ − 1, or the tag 0, h and s.
    `looked_up_some_elem` (18 :: 1 :: ℰ(n) ++ bytes) and `provide_inline_elem`
    (17 :: s ++ 1 :: ℰ(n) ++ bytes), for 1 ≤ n ≤ 16384, are `ElemOkAF`s: the slot holds the `Vec`
    `{n, q, n}` with `bytes` at q in a fresh chunk, or the `alloc` fails (`Exhausts`).
  - *How:* `looked_up_none`, `provide_hash`, `looked_up_heap` and `provide_inline_heap` at the
    loop's addresses, following `ImportElem`.

- **`Vec<(u32, u64)>` and `Bless` with 1 … 1024 always-accumulate entries, the payload in the heap.**
  `Decode.VecU32U64.vec_u32u64_heap` (`Services/Bootstrap/Decode/VecU32U64.lean`),
  `Decode.Bless.bless_heap` and `Decode.Bless.bless_elem` (`BlessHeap.lean`).
  - *Statement:* the element reader at 2727 reads n entries (a `u32` then a `u64`, 12 octets each) into
    a fresh `Vec` of 16-octet elements: entry j's octets at q + 16j (4) and q + 16j + 8 (8); the 4
    padding octets are left unspecified. `bless_heap` is `Instruction::decode` of `Bless` (tag 11)
    with n ≥ 1, the variant in O as in `bless_empty` but with the `Vec` `{n, q, n}`; `bless_elem` is
    its decode-loop element (`ElemOkAF`, `BlessRep`). As the other heap decoders, the `alloc` may fail.
  - *How:* the code at 2727 is the pair reader at 3100 shifted by −373, except the first field
    (a 4-octet read, `loadIndI32`, `storeIndU32`); `bless_heap` reuses `bless_empty`'s steps.

- **`Vec<[u8; 32]>` and `RandomStorageAccumulate(Ok(v))` with 1 … 512 hashes, the payload in the heap.**
  `Decode.VecHash32.vec_hash32_heap` (`Services/Bootstrap/Decode/VecHash32.lean`),
  `Decode.RandomStorage.random_storage_ok_heap` and `random_storage_ok_elem` (`RandomStorageOk.lean`).
  - *Statement:* the element reader at 907 (called only from `RandomStorageAccumulate`'s `Ok` branch,
    35867) copies the 32n octets into a fresh `Vec` `{n, q, n}`; `random_storage_ok_heap` is
    `Instruction::decode` of tag 22 with the result tag 0, the variant in O (discriminant 2⁶³ + 21, then
    the `Vec`); `random_storage_ok_elem` is its decode-loop element (`ElemOkAF`). The `alloc` may fail.
  - *How:* the code at 907 is the hash reader at 1764 (`VecHash`) shifted (−857 for the element loop,
    −900 for the exit), with its own return addresses.

- **`Designate` with 1 … 48 keys, the payload in the heap.** `Decode.VecKey336.vec_key336_heap`
  (`Services/Bootstrap/Decode/VecKey336.lean`), `Decode.Designate.designate_heap` and `designate_elem`
  (`DesignateHeap.lean`).
  - *Statement:* the key reader at 1300 reads n 336-octet keys into a fresh `Vec` `{n, q, n}`; each key
    is stored in Rust's field order, its payload octets rotated (`keyRot`: the last 128 octets first,
    then the first 208), so the claim is `μ'.readN q (336n) = keysRot n (payload)`. `designate_heap` is
    `Instruction::decode` of tag 13 with n ≤ (3·𝖢) mod 2¹⁶, 𝖢 the 16-bit word at 196616;
    `designate_elem` is its decode-loop element (`ElemOkAF`, 𝖢 from the globals). The `alloc` may fail.
  - *Scope:* n ≤ 48, the reader's first reserve batch; more keys go through `finish_grow`'s regrow.
  - *Binary:* the bound check computes 3·𝖢 in 16 bits (`loadI16`, then zero-extension), so the code
    accepts n ≤ (3·𝖢) mod 2¹⁶ rather than n ≤ 3·𝖢; they agree for 𝖢 < 21846 (the start-up's 𝖢 = 341).
  - *How:* `memcpy_s1` and `memcpy_d1` (`Key336Memcpy.lean`) are two copies `memcpy_big`'s margins
    do not cover, assembled from its sub-lemmas.

- **Tag 24 (`AssignForGasCost`) with 1 … 512 hashes, as a decode-loop element.**
  `Decode.AssignGas.assign_gas_elemF` / `assign_gas_elem` (`Services/Bootstrap/Decode/AssignGas.lean`).
  - *Statement:* the encoding 24 :: c ++ ℰ(n) ++ hs ++ g (c the 2-octet core, hs the 32n octets of the
    hashes, g a 4-octet `u32`) decodes to `AssignGasRep`: the discriminant 2⁶³ + 23, the `Vec` `{n, q, n}`
    with hs at q in a fresh chunk, g at 32 and c at 36; or the `alloc` fails (`Exhausts`).
  - *How:* as `Assign` (tag 12), with the count n decoded from the stream (`decodeU32`) instead of read
    from the globals. Tag 24 is `AssignForGasCost` by elimination; the field shapes agree.

- **Tag 0 (`CreateService`) as a decode-loop element.** `Decode.CreateServiceElem`
  (`Services/Bootstrap/Decode/CreateService*.lean`).
  - *Statement:* the encoding 0 :: h ++ u₁ ++ u₂ ++ u₃ ++ u₄ ++ arr ++ ov ++ u₅ ++ ou (a 32-octet hash,
    four `u64`s, a 128-octet array, an `Option<Vec<u8>>` ov, a `u64`, an `Option<u32>` ou) decodes to
    the slot with the hash at 32, the `u64`s at 64 … 88, the array at 96, u₅ at 224, ou's tag at 24 and
    its value at 28 (for `Some`). The first three words are ov's: `create_service_noneF` (ElemOkF) and
    `create_service_none_elem` for `None` (the niche 2⁶⁴ − 1 at 0), `create_service_empty_elem` for
    `Some([])` (`{0, 1, 0}`), `create_service_some_elem` for `Some(bytes)` with 1 … 16384 octets
    (`{n, q, n}`, bytes in a fresh chunk, or the `alloc` fails).
  - *Binary:* `CreateService` is the enum's dataful variant: it has no discriminant word, its
    `Option<Vec<u8>>` capacity word is the niche the other variants' 2⁶³ + t − 1 live in. For `None`,
    the words at 8 and 16 are stale and the value at 28 is unconstrained; the statements claim neither.
    Tag 0 is `CreateService` by elimination; the field shapes agree.

- **`Import`, `DeleteItems`, `Export` and `Imported` as elements of the decode loop (any frame base).**
  `Decode.ImportElem.import_elem` (`Services/Bootstrap/Decode/ImportElem.lean`) and
  `Decode.VecVecElem.vecvec_elem` (`VecVecElem.lean`).
  - *Statement:* `ElemOkAF` at a frame F with the reader at RD (`Lay F RD`), under
    `refineContractK cap` (cap ≥ 2²⁷):
    - `import_elem`: tag 9 with 1 ≤ n ≤ 1024 items (16n octets). The slot gets `ImportRep`: the
      discriminant word 2^63 + 8 and a fresh `Vec` whose 16n octets are the items;
    - `vecvec_elem`: tags 5, 10, 19 (`DeleteItems`, `Export`, `Imported`) with 1 ≤ n ≤ 682 items of at
      most 16384 octets each. The slot gets `VecVecRep W es`: the discriminant word W and a fresh `Vec`
      of fresh `Vec<u8>`s holding the items.

    Either way an allocation may fail instead (`Exhausts`).
  - *How:* the dispatch, the helper's frame at F − 48 (`VecEmpty.e1`), the length (`decodeU32`), then
    the element reader (`VecPairs.import_heap`'s composition, or `VecVecU8.vec_vec_u8_heap` at 8),
    the copy into the slot (`e3`) and the return (`e4`).
  - *Assumed:* as `vec_pairs_heap` and `vec_vec_u8_heap` (n ≤ 1024, n ≤ 682, items ≤ 16384 octets).

- **The element readers for large sizes, the payload in the heap.** `Decode.VecU8.vec_u8_heap_big`
  (`VecU8HeapBig.lean`, more than 16384 octets), `VecPairs.vec_pairs_heap_big` (3100) and
  `VecU32U64.vec_u32u64_heap_big` (2727), more than 1024 elements, `VecHash.vec_hash_heap_big` (1764)
  and `VecHash32.vec_hash32_heap_big` (907), more than 512, `VecKey336.vec_key336_heap_big` (1300),
  more than 48 keys, and `VecVecU8.vec_vec_u8_heap_big` (8), any element count and item length
  (`Services/Bootstrap/Decode/*Big.lean`).
  - *Statement:* as the small readers, under `HeapCtx` and `refineContractK cap` (cap ≥ 2²⁷), with the
    globals kept; the buffer ends with capacity exactly n, in a fresh chunk of ⌈En/32⌉ + 1 units. Or an
    `alloc` or `realloc` fails (`Exhausts`).
  - *How:* read_vec's chunk loop and each reader's reserve loop grow the buffer by doubling: every later
    batch is min(left, length so far), reserved through `finish_grow`'s realloc branch
    (`ReallocCall.realloc_call`). The payload's chunk and the elements already read are other used
    chunks, which realloc keeps; `realloc_fresh` shows the new buffer is none of them.
  - *Assumed:* the total size stays below about 2³⁰ (realloc's unit bound), and the readers' frames
    fit the larger realloc stack.
- **`realloc_call` keeps the globals and the heap base, and returns the same block or a fresh one.**
  `Decode.ReallocCall.realloc_call` and its host-generic `realloc_callG`, through every lemma of the
  `ReallocKeepAll` chain (each only gains the conclusion).
- **The large cases of every allocating variant.** `Decode.VariantsBig` and `VariantsBig2` (`Import`,
  `DeleteItems`/`Export`/`Imported`, `Bless`, `RandomStorageAccumulate(Ok)`, `Designate`,
  `AssignForGasCost`, and `LookedUp`/`Provide`/`CreateService` with more than 16384 octets) at the
  variant level, and as decode-loop elements in `Decode.ElemsBig` (`*_elem_big`, `ElemOkAF` at any F).
  `Assign`'s count is the global 𝖰 (80 under the full parameters), within its small reader.
- **`RawVec::grow_one` (32785) for refine's output `Vec<Instruction>`.** `Decode.GrowOne.grow_one_first`
  and `grow_one_call` (`GrowOne.lean`).
  - *Statement:* elements of 232 octets at alignment 8. The capacity becomes max(2·cap, 4), the old
    elements move to the new block, every other used chunk is kept with its data, and the context and
    the globals are kept; or the `alloc` / `realloc` fails (`Exhausts`). The first push (cap 0) is
    `grow_one_first`, which also states the model's `alloc` result.
  - *Assumed:* the RawVec lies in the caller's frame (at or above sp), and cap ≤ 2²¹.

- **`Vec<Vec<u8>>` with the payload in the heap (1 ≤ n ≤ 682 elements, each ≤ 16384 octets).**
  `Decode.VecVecU8.vec_vec_u8_heap` (`Services/Bootstrap/Decode/VecVecU8.lean`).
  - *Statement:* the element reader at 8, which reads the items of `DeleteItems`, `Export` and
    `Imported`. It runs in the decode loop's setting: the payload (each element's ℰ(|e|) ++ e, laid
    end to end) lies inside an allocated chunk's data, under `HeapCtx` and `refineContractK cap`
    (cap ≥ 2²⁷). There are two outcomes:
    - the reader returns the `Vec` `{cap n, ptr q, len n}`, with element j at q + 24j as the
      `Vec<u8>` `{|es[j]|, qs j, |es[j]|}` and qs j holding es[j]. The buffer and the elements'
      blocks are fresh allocated chunks (`cs`): the elements read back from any memory that keeps
      their data. The reader is advanced past the payload. The context, every allocated chunk of
      `s` with its data, memory below 196608, the globals and the stack's access are kept;
    - an allocation fails (`Exhausts`): the first `alloc`, or one element's `read_vec`.
  - *How:* `q1` opens the frame and calls `finish_grow`, then `alloc_call` and `q4`. Each pass is
    `pass` = `elem` + `r3`. `elem` covers the length decoder (`decodeU32`) and `read_vec`, which is
    `vec_u8_empty` for an empty element (the dangling pointer 1, no allocation) or `vec_u8_heap`.
    `r3` pushes the element. `loop` is induction on the elements left, collecting the elements'
    chunks. `x1` and `x2` store the `Vec`.
  - *Assumed:* n ≤ 682, so a single `alloc` holds the buffer (the binary reserves min(n, 682)
    elements first); each element at most 16384 octets (`vec_u8_heap`'s range). Larger values go
    through `realloc` and are not proven yet.

- **`Vec<(u64, u64)>` and `Import { items }` with the payload in the heap (1 ≤ n ≤ 1024).**
  `Decode.VecPairs.vec_pairs_heap` and `Decode.VecPairs.import_heap`
  (`Services/Bootstrap/Decode/VecPairs.lean`).
  - *Statement:* the decode loop's setting, as `vec_u8_heap`. The reader at 3100 reads n pairs (16n
    octets) from a payload inside an allocated chunk's data, under `HeapCtx` and `refineContractK cap`
    (cap ≥ 2²⁷). There are two outcomes:
    - the model's `alloc` of ⌈16n/32⌉ units gives `(q, s')`: the `Vec` `{cap n, ptr q, len n}` with
      the 16n payload octets at q, the reader advanced by 16n, the context kept for `s'`, every
      allocated chunk of `s` kept with its data, the block a new allocated chunk, and page entries
      outside the heap kept. `import_heap` returns `Import` from 20626: the discriminant word
      2^63 + 8 and that `Vec` at O, with the reader advanced past ℰ(n) and the items. Both also
      keep memory below 196608 (contents and readability), the globals (`Glob`) and the stack's
      writability, which the decode loop's element contract asks for;
    - the model's `alloc` fails: the run reaches the `alloc` wrapper's return (40611) with null.
  - *How:* `p1` sets up the frame and calls `finish_grow` (`g1e`), then `alloc_call`. `loop` copies
    one pair per pass (`pass`, 260 steps), induction on the count left. `ex1` and `ex2` store the
    `Vec`, and `VecEmpty.e3` / `e4` copy it into the variant.
  - *Assumed:* n ≤ 1024, so a single `alloc` holds the whole `Vec` (the binary caps its first
    allocation at 1024 elements). Larger n needs the `realloc` growth path; that is not proven yet.

- **`realloc` keeps the other allocated chunks' data.** `Decode.ReallocKeepAll.realloc_wrap_cases_keep`
  (`Services/Bootstrap/Decode/ReallocKeepAll.lean`).
  - *Statement:* `realloc_wrap_cases_hdata`, and whenever the model's `realloc` returns a block, every
    octet of the data of an allocated chunk of `s` other than ptr's is as it was (`OthersData`).
  - *How:* `keep_of_hkeep`: a heap frame (`HKeep`) whose headers are those of `s`'s chunks, or lie in a
    free chunk or ptr's own chunk, or past the heap's top, keeps every such octet. Each case of
    `realloc` gives one:
    - same size: `same_refines_low`, only the stack;
    - shrink: `shrink_refines_hdr`;
    - to 0: `free_refines_hdr`;
    - grow in place, with or without `grow_heap`: `grow_refines_hdr` / `grow_heap_refinesK_hdr`, the
      new header in the free next chunk (`grow_hdr`);
    - fallback: `alloc`'s frame, then `memcpy` into the new block (free in `s`), then `free`.

    The wrappers (`realloc_wrap_keep`, `realloc_wrap_keep0`) carry it through the lock and unlock.
  - *Assumed:* as `realloc_wrap_cases_hdata`.

- **One `realloc` call on the allocator's context.** `Decode.ReallocCall.realloc_call`
  (`Services/Bootstrap/Decode/ReallocCall.lean`).
  - *Statement:* from 40701 to 40821, under `refineContractK cap` with cap ≥ 2²⁷, on `HeapCtx`, with
    ω₇ = ptr the data address of an allocated chunk, ω₉ = align (1 … 32) and ω₁₀ = size > 0. Two
    outcomes:
    - the model's `realloc` gives `(r, s', b)`: the wrapper returns r, and `HeapCtx` holds for `s'`.
      The old block's first min(usable, ⌈size/32⌉)·32 octets are at r. Every other allocated chunk
      of `s` is still a chunk of `s'` (`realloc_keeps_used`), with its data (`OthersData`). r's
      chunk is allocated, of exactly ⌈size/32⌉ + 1 units. The stack from sp up, memory below 196608
      (contents and readability) and writability from S0 up are kept, and ω₀, ω₁, ω₅, ω₆ restored;
    - the model's `realloc` fails: the wrapper returns null and `HeapCtx` holds for `s`.
  - *How:* `realloc_wrap_cases_keepK` restates `realloc_wrap_cases_keep` under `refineContractK cap`.
    The fallback's `alloc` may now grow the heap by any amount within the cap (`fallback_tail_heap_keepK`,
    `fallback_refines_heap_keepK`, `realloc_wrap_fallback_keepK`, through `alloc_refines_growK_hdr`).
    Every other step lifts from `refineContract` (`lift`: `FreeStepsH.weaken`, `refineContract_le`).
    With cap ≥ 2²⁷ the growth cost fits, since 4096·pb ≤ S0 < 2³² gives pb < 2²⁰.
  - *Assumed:* the heap base is 8-aligned (`s.base % 8 = 0`), which `HeapCtx` does not record; the
    stack frame below sp (S0 + 320 ≤ sp, 2147483968 ≤ sp, 8-aligned).
    (Pointer for later: `WF` records `s.base % 32 = 0`, so this is likely dischargeable; see
    `Acc/Handlers/ChunkAlign.lean`.)

- **The allocator under any host fit for it, refine's or accumulate's.** `Alloc.HeapHost`,
  `Alloc.refineHeap`, `Acc.accHeapHost` (`Services/Bootstrap/Alloc/HeapContract.lean`,
  `Services/Bootstrap/Acc/HeapHost.lean`).
  - *Statement:* `HeapHost X` is code with a host contract for each cap, satisfying three things:
    - it allows a `grow_heap` call whose cost fits in the cap, with Ω_♊'s outcome;
    - every continuing call it allows keeps the page table outside the heap (48 … pb) and every
      octet that is not writable;
    - a call allowed at `hostCostMax` is allowed at any larger cap.

    Every allocator and heap-context theorem stated under `refineContractK cap env` or
    `refineContract env` also has a form `…G` over any `HeapHost` (in `Alloc/` and
    `Decode/{HeapCtx, HeapWrap, AllocOk, ReallocOk, ReallocKeepAll, ReallocCall}`). Examples are
    `HeapCtx.alloc_callG` and `ReallocCall.realloc_callG`, on the context `HeapCtxC code`. The
    refine theorem keeps its name and statement and is that form on `refineHeap env`
    (`HeapCtx env` is `HeapCtxC env.code`). `accHeapHost env` is the accumulate contract
    `accContractK · env` (Ψ_A's F, GP v0.8.0 eq. `accinvocation`) as such a host:
    - its keep fact covers every gas-independent id (`accContractK_keep`). `fetch`, `lookup`,
      `read` and `info` write octets only through `writeValue`, which checks that they are
      writable;
    - its monotonicity rests on `AccHost.dispatch_noOog_mono` and `accContract_le`.

    So the allocator's results hold for accumulate's runs too.
  - *Assumed:* nothing new. Both hosts are the model's own dispatchers.

- **The decode loop for elements that allocate.** `Decode.LoopA.loopA`, `ElemOkA`,
  `Decode.HeapCtx.alloc_call` (`Services/Bootstrap/Decode/LoopA.lean`, `LoopAPass.lean`, `HeapCtx.lean`,
  `HeapWrap.lean`, `HeapFrame.lean`).
  - *Statement:* `ElemOkA` is `ElemOk` for a decoder that may call picoalloc's `alloc`. It runs under
    `refineContractK cap env`, with the allocator's context `HeapCtx` (picoalloc's state in memory,
    the heap pages and the stack). It either returns to the loop with a new state that keeps every
    allocated chunk and its data, and a value whose property depends only on chunks allocated during
    the element, or reaches a failed allocator call (`Exhausts`: a wrapper returned null and the
    model's call fails, `alloc` at 40611 or `realloc` in `read_vec` at 33055, `AllocFail`). Every `ElemOk` lifts to an `ElemOkA`
    (`ElemOkA.of_elemOk`). `ElemOkA` takes the globals' contents `gl` (196616 … 196792, `Glob`) at its
    start, and keeps them; `loopA` decodes the whole payload through `ElemOkA`s with the same `gl`,
    within the sum of the elements' own step bounds and 1700 an element (`bound`), or reaches a
    failed allocation. The heap context also says the read-only region (below 196608) is not
    writable (`HeapCtx.ro`).
    `alloc_call` is one call of the `alloc` wrapper: the model's block and state, with the context
    kept, the block a fresh allocated chunk and the heap's data and the globals below the allocator
    (196616 … 196792) kept (`HKeepG`), or null when the model fails.
  - *Assumed:* the cap on what one host call may charge is at least 2^27 (so any `grow_heap` fits);
    approved by Adam (2026-11-09).
  - *How:* main's `alloc_wrap_refines`, `alloc_wrap_refines_growK` and `alloc_wrap_refines_failK`,
    with the `HKeepG` frame of `alloc_refines_hdr` carried through the wrapper (`HeapWrap`);
    `HKeepG` is `HKeep` with the globals between the wrapper's lock word (196608) and the allocator
    (`A0` = 196792); the allocator's proofs give it unchanged, and `HKeepG.hkeep` recovers `HKeep`;
    `Rep.congr_data` (writes inside an allocated chunk's data keep `Rep`) and `alloc_keeps_used`.

- **`Instruction::decode` of a `Vec` of hashes, and of `Assign`.** `Decode.VecHash.vec_hash`,
  `Decode.Assign.assign_elem` (`Services/Bootstrap/Decode/VecHash.lean`, `Assign.lean`).
  - *Statement:* `vec_hash`: the hash-`Vec` decoder (1764) with 1 ≤ n ≤ 512 and the payload's n·32
    octets in an allocated chunk either allocates a fresh chunk q (the model's `alloc` of n units),
    copies the n hashes there, returns the `Vec` (n, q, n) and advances the reader, keeping the heap
    context, every allocated chunk and its data, the globals and the read-only data; or an
    allocation fails (`Exhausts`). `assign_elem`: `Assign` (tag 12) is an `ElemOkA`. With the
    globals holding at 196680 a word G whose low 32 bits n are 1 … 512, the encoding
    [12] ++ core (2) ++ n hashes ++ assigner (4) decodes to the slot `AssignRep`: the discriminant
    2^63 + 11, the queue's capacity and length n and pointer q, the assigner and the core, and the
    n hashes at q in the heap; within 1000 + 550·n steps.
  - *Assumed:* the global at 196680 is a parameter G (the start-up code copies it from the protocol
    parameters, presumably 𝖰 = 80 of GP v0.8.0); that start-up sets it is not yet proved (a
    follow-up). Approved by Adam (2026-11-09).
  - *How:* step lemmas `p1`, `g1`, `p5`, the element loop `elems`, and `alloc_call` for 1764; `as1`
    … `as4` for `Assign`'s handler (20971) and helper (24765), with `read_ok` for the core and the
    assigner; the decoder stores the length capped by the global (`min len (G mod 2^32)`), which is n.

- **Runs under the refine contract keep page access outside the heap.** `Alloc.FreeStepsH.pagesOut`
  (`Services/Bootstrap/Alloc/Pages.lean`).
  - *Statement:* any `FreeStepsH` run under `refineContractK cap env`, with `heapBounds env.code =
    (48, pb)`, keeps every page entry outside the pages 48 … pb − 1 (`PagesOut 48 pb`). So readability
    and writability are kept below 196608 and from 4096·pb up (`PagesOut.readable`, `.writable`). This
    is the page frame of the allocator's theorems: after `alloc` or `realloc`, the read-only payload
    is still readable.
  - *How:* every instruction's memory is μ or a `writeN` of μ (`exec_pages`). The contract allows only
    `grow_heap`, which sets pages 48 … t with t ≤ pb; `fetch`, which only writes octets; and unknown ids,
    which change nothing (`refineContractK_pagesOut`).

- **Reading 1 … 16384 octets into a fresh `Vec<u8>`, and `LookedUp { data: Some(bytes) }`.**
  `Decode.VecU8.vec_u8_small` (`Services/Bootstrap/Decode/VecU8Small.lean`) and
  `Decode.LookedUp.looked_up_small` (`Services/Bootstrap/Decode/LookedUpSmall.lean`).
  - *Statement:* `read_vec` (3473) for 1 ≤ n ≤ 16384 octets: when the model's `alloc` (the host's
    `growTo pb`) returns q for ⌈n/32⌉ units, it returns `{cap n, ptr q, len n}` with the n payload
    octets at q. The heap then holds the model's state after the `alloc` (`Rep`, `WF`, `FirstOk`, the
    lock clear), and ⟨q − 32, ⌈n/32⌉ + 1, used⟩ is one of its chunks. The reader is advanced by n. Page
    entries outside the heap are kept, and at sp and above memory changes only in the reader and the
    slot. `looked_up_small` lifts this to `Instruction::decode` of tag 18 with payload 1, ℰ(n), bytes.
  - *Assumed:* a well-formed, initialized heap within 14 pages of its bound (as
    `realloc_wrap_cases`), the stack above the heap's bound and 2³¹, and the reader, the slot and the
    payload at or above the frame. The run is under `refineContract`.
  - *Setting:* the payload at or above the stack frame is **not** the decode loop's setting: there the
    payload is inside an allocated heap chunk. These theorems remain true but do not apply to the
    loop; the loop uses the heap-payload versions below (`vec_u8_heap`, `looked_up_heap`).
  - *Scope:* the failure of `alloc` is not covered, nor is the data of other live heap blocks, which
    `alloc_ok` does not state (both are in `vec_u8_heap`). More than 16384 octets: see `vec_u8_big`
    below.
- *`Vec<u8>` of more than 16384 octets* (`Services/Bootstrap/Decode/VecU8Pass.lean`, `vec_u8_big`;
  steps in `VecU8Loop.lean`): `read_vec` (3473) for 16384 < n < 2³⁰ − 64. The first chunk of 16384
  octets goes into q, the model's `alloc` of 512 units. Then the loop at 3520 (`loop`, by induction
  over the octets left; one pass is `pass_ok`/`pass_fail`) reads chunks of min(left, L) octets,
  L the octets read so far, growing the buffer to exactly L + chunk with `realloc`
  (`realloc_wrap_cases_hdata`). The result is one of two:
  - `read_vec` returns with the `Vec` `{cap n, ptr q', len n}` at O and the n payload octets at q'.
    The heap then holds the model's state after the `realloc`s, q' is an allocated chunk of
    ⌈n/32⌉ + 1 units, and the reader is advanced by n.
  - A `realloc` the model fails (`none`, from the state memory then holds) is reached: the run stops
    at `finish_grow`'s return point from it (33055) with ω₇ = 0. What follows (`handle_alloc_error`)
    is not covered.
  - *Assumed:* as `vec_u8_small`, with the first `alloc` succeeding, the stack frame 96 octets
    lower, the payload disjoint from the reader's slot, and n < 2³⁰ − 64 (the model's `realloc`
    sizes are below 2²⁵ − 1 units).
  - *Steps:* the bound `loopSteps` adds 2000 for each doubling pass.
  - *Setting:* as `vec_u8_small`, the payload is at or above the stack frame, which is not the decode
    loop's setting. A heap-payload version needs `realloc` to keep other chunks' data, which is not
    yet proved.
  - `looked_up_big` (`Services/Bootstrap/Decode/LookedUpBig.lean`) lifts this to `Instruction::decode`
    of tag 18, `LookedUp { data: Some(bytes) }` with |bytes| > 16384, with the same two outcomes.
  - *`realloc` keeps the heap bound* (`Services/Bootstrap/Decode/ReallocOk.lean`,
    `realloc_wrap_cases_hdata`): `realloc_wrap_cases_data`, and for each block the model's `realloc`
    returns, the new state keeps the heap base and its allocated space ends within the heap's pages
    afterwards (`s'.base + 32 · s'.allocated ≤ 4096 · h'`), the bound the next `alloc` or `realloc`
    assumes. Model lemmas: `free`, `shrink` and `free`'s merges keep the allocated space, and
    `realloc_chunk`: the block `realloc` returns (alignment one unit, a nonzero request) is an
    allocated chunk of exactly the request plus one unit. Same assumptions as
    `realloc_wrap_cases_data`.
- **The start-up stores 𝖢 at 196616 and 𝖰 at 196680.** `StartupConsts.startup_consts`
  (`Services/Bootstrap/StartupConsts.lean`), from `BParamsConsts.chain_consts` / `run_consts`
  (`Services/Bootstrap/BParamsConsts.lean`).
  - *Statement:* from Y's state, the first 3429 steps of refine (the prefix and the parameter chain,
    to 4642) leave ℰ₂(𝖢) = [85, 1] at 196616 and ℰ₈(𝖰) = [80, 0, …] at 196680, 𝖢 and 𝖰 as `fetch`
    case 0 reports them (GP v0.8.0 Appendix B, Ω_Y; `coreCount_octets` and `authQueueSize_octets`
    place them at octets 24 … 26 and 82 … 84 of the reply). `startup_decoder_facts` restates this in
    the forms the decoders assume: `rdN μ 196616 2 = 𝖢` and the word G at 196680 with
    1 ≤ G mod 2³² ≤ 512.
  - *Assumed:* as `Prefix.prefix_run`, including `env.fetch.params = Params.full`. So 𝖢 = 341 and
    𝖰 = 80. Other parameter sets are not covered.
  - *Scope:* the facts hold at 4642. That the later code until each decoder keeps these globals is a
    separate matter (`HKeepG` and the decoders' own statements).

### Bootstrap service: accumulate (`Services/Bootstrap/Acc/`)

Pieces of T2 (`docs/bootstrap-target.md`): parts of bootstrap's accumulate code shown to implement
`Spec.accumulate`'s operations in the sense of `Acc.Impl` (`Acc/Impl/Impl.lean`).

- **`on_transfer` implements `Spec.onTransfer`.** `Acc.tr_impl` (`Acc/Transfer/ImplTr.lean`).
  - *Statement:* from the transfer arm at 7159 (an incoming transfer: source ω₁₀ mod 2³², amount
    ω₆, the 128-octet memo at ω₈), the run implements `onTransfer src am memo`: it reads the counter
    under "transfer-count", writes it back incremented (mod 2³²), logs a line, formats the key
    "transfer{n}" and writes the record ℰ₄(src) ⌢ ℰ₈(am) ⌢ memo under it, then reaches the items
    loop's head 6766 (`TrPost`: context `trCtx`, every earlier heap chunk and its data kept, from sp
    up only the octets `TrW` changed, memory below 196608 unchanged, the statics 196616 … 196791
    (`Glob`, where the prologue stored the chain parameters) unchanged). Each `set` that returns FULL
    ends ☇ (`orPanic`, 15361); a failed allocation (3820, 48047, 4002, 15363, 15362, 34178, `get`'s
    47977) is an early ☇ for the reason `heap` (`HeapFailT`).
  - *Assumed:*
    - every value in the service's storage is shorter than 2⁶³ octets (`hfit`; T2's `ValuesFit`);
    - the blob's read-only data: the key "transfer-count" at 65956 and `set`'s error table at
      69056 … 69076 (`accRoBytes`);
    - the prologue's formatter words at sp + 208 / 136 / 200 (2800, 2804, 678);
    - the heap context `HeapCtxC` and the stack bounds of the accumulate frame.
  - *Named hypotheses* (`Acc/Transfer/Hyp.lean`; to be discharged by the executor and log-site work):
    - `KeyFmt`: `format!("transfer{}", n)` at 7792 returns the key's octets, stated as text, in the
      data of a live heap chunk fresh against the allocator's earlier state (strengthened from
      "kc = 0 or a fresh chunk", Adam, 2026-11-15), or exhausts the heap and then ends ☇ (`ExhaustsP`);
    - `Utf8Call`: `core::str::from_utf8` at 7447 on the memo (its frame, all memory below sp − 4096,
      covers the statics);
    - `LogFmt`: the log line's `format!` at 7692, frame-only (formatters 2800 → dec32, 2804 → dec64,
      678 → String Display), or `ExhaustsP`.
    - `KeyFmt` and `LogFmt` also state, in their success case, that the statics 196616 … 196791 are
      unchanged (Adam, 2026-11-16, so that `ParamStatics` reaches row 8). Whoever discharges them
      proves this too; the formatters write only the stack and the heap.

- **`ValuesFit` is kept by every operation.** `Acc.dispatch_keeps`, `Acc.ValuesFit.step`,
  `Acc.ValuesFit.run` (`Acc/ValuesFitStep.lean`).
  - *Statement:* every host call of the model (`AccHost.dispatch`, any id, gas, registers and memory)
    keeps this service's storage values and every service's preimages shorter than 2⁶³ octets (a
    stored value is read from a readable range, below 2³²); so every `ASem.step` keeps `ValuesFit`,
    and so does every run (`ASem.run`). No assumptions.

- **The items loop (R1).** `Acc.items_loop`, `Acc.loop_tr`, `Acc.err_arm`, `Acc.loop_end`
  (`Acc/ItemsLoop/`).
  - *Statement:* from the loop head 6766 with `ItemsInv` for the inputs `ins` (the iterator, slot
    buffer and frame words, `HeapCtxC`, each slot holding its input, `ItemsOwn`, the read-only data,
    the statics, `ValuesFit`), the run implements `Spec.accumulate`'s loop over `ins.map specItem`
    (body `accBody`), then halts with ω₈ = 0. Transfers by `tr_impl`; work errors skip (the trace's
    buffer freed); the loop's end frees the slot buffer and halts.
  - *Premises:* the operand arm `OpArm` (proved by R2, below), `ItemsInv` at the head (to be established
    by the final composition, R16).
  - `ItemsOwn` (premise of `ItemsInv`): each slot's trace / output buffer is the data of its own
    allocated chunk, all distinct and not the slot buffer (decided 2026-11-16, option (C)). It is
    discharged: `inputs_decode` now states `SlotsOwn` (`Acc/Inputs/`), and `itemsOwn_of_slots`
    (`Acc/ItemsLoop/Inv.lean`) gives `ItemsOwn`.
  - *Named hypotheses:* those of `tr_impl`, and `ItemLogFmt` (`Acc/ItemsLoop/Err.lean`): the item's log
    line "Accumulating work item from {}" at 6955 … 7009 (format, `log`, the String's free) is
    frame-only — it keeps the context, ω₁, the allocator's context with every allocated chunk and its
    data, the memory from sp up but sp + 1568 … 1592, and the statics — or exhausts the heap and ends ☇
    (`ExhaustsP`). A log site (standing decision; decision 23's G4).

- **The items loop's operand arm (R2).** `Acc.op_arm`, `Acc.items_loop_full` (`Acc/ItemsLoop/Op.lean`).
  - *Statement:* `op_arm : OpArm …`: for a work-item operand, the run from 6766 (head `opArm_head` →
    7009, `op_dec` → 8013, row 8 `add_recent` → 8416, row 9 `results_init` → 8492, `loop_row11` → 6766)
    implements `accBody` on it and re-establishes `ItemsInv` for the rest. `items_loop_full` is
    `items_loop` with `op_arm` and `err_arm` plugged in: from `ItemsInv` at the head, the run implements
    `forIn (ins.map specItem) () accBody; pure ()` and halts.
  - *Premises:* `ParamStatics μ₀ 𝖢 𝖨`, `RingFits 𝖢 𝖨`, maxRecent = 2·𝖢·𝖨 (see row 8). `ItemsInv` now also
    carries `OpRO` (the read-only words the arm reads) and 2³¹ + 4096 ≤ sp.
  - *Aborts:* `HeapFailT`, the traps 15364 / 34070 / 47977 / 32584 / 36528, and 40611 / 40821 with
    ω₇ = 0: all `AccAbort` (heap exhaustion).
  - *Named hypotheses:* `Utf8Call`, `LogFmt`, `KeyFmt`, `ItemLogFmt` (above); Handlers A's `InstrLogH`,
    `ResultLogH`, `HandlerH`, `PushH`, `ExtendH`, `OkEncH`, `DropInstrsH`; and **`OutDecH`**
    (`Acc/ItemsLoop/OutDec.lean`; Adam's decision 23, Plan B; approved by @parent): the inlined
    `BootstrapWorkOutput::decode` runs from 7050 to 7080, keeping the frame (ω₁, ω₅, ω₆, the allocator's
    chunks and their data, the stack but the reader and the result, the statics, the octets below
    196608). If the spec decode succeeds, the result is the instructions' `Vec` (each slot representing
    its instruction, fresh buffers) and ℰ₂(item) at sp + 1592. If it fails, the result is −1 at
    sp + 1568 (the arm then traps at 15361). Otherwise it exhausts the heap (`ExhaustsP`). To be
    discharged by R3; the decode-error branch is an open obligation stated with it.

- **The accumulate prologue stores 𝖢 and 𝖨.** `Acc.Statics.start_to_6429_statics` and
  `Acc.Statics.chain` (`Acc/Statics.lean`).
  - *Statement:* from Y's state at instruction 5, the run reaches 6429 (the first argument decode) in
    3420 steps with `AccBParams.St177`, and also [196616]₂ = ℰ₂(𝖢) and [196696]₈ = ℰ₈(𝖨), where
    𝖢 = `coreCount` and 𝖨 = `maxPackageItems` of `env.params`. The SDK's `apply()` stores them
    (`store_u16` at 56279 after the check 2 ≤ 𝖢 ≤ 341, `store_u64` at 56205 of a u16 field). They
    are the words Handlers A's row 8 takes as `ParamStatics μ 𝖢 𝖨` (the ring size 2·𝖢·𝖨).
  - *Assumed:* as `Acc.start_to_6429`, including `env.params = Params.full`. So 𝖢 = 341 and 𝖨 = 16.
  - *Scope:* the facts hold at 6429. `on_transfer` keeps 196616 … 196791 (`TrPost`); the rest of
    the way to row 8 (the argument decodes, the inputs decode, the items loop) is still to be shown.
    The binary does not check 𝖨 > 0; 2·𝖢·𝖨 < 2³² follows from 𝖢 ≤ 341 and
    𝖨 < 2¹⁶.

- **T2: bootstrap's accumulate implements `Spec.accumulate` (stated with named hypotheses).**
  `Acc.Final.accumulate_spec` (`Acc/Final/Spec.lean`), from `Acc.Final.acc_impl` (`Acc/Final/Impl.lean`)
  and the lift `psiA_of_impl`.
  - *Statement:* for a service s whose code (in the state with the incoming transfers credited) is
    bootstrap's (`IsBootstrapCode`), timeslot t < 2³², s < 2³², and at most 89 inputs each `InputSized`:
    for some n, Ψ_A's state, transfers, yield and provisions are `ASem.outcome (ASem.run n
    (Spec.accumulate C t) …)` from (x₀, x₀), x₀ = I(**e**′, s); and that spec run finished, or Ψ_M ran
    out of gas, or the binary reached heap exhaustion (`AccAbort`). C is any constants with
    maxRecent = 2·341·16.
  - *Proved along the way:* the start-up to 6501 with the statics and picoalloc's start state
    (`start_ctx`, with `Statics.chainZ`, which also checks the freed header word [206892]₄ = 0); the first
    log line under a context-keeping contract (`acc_log_lineK`, `accKeepK`); `fetchItems` replies ℰ(↕**i**)
    (`ASem.step_fetchItems`); the spec's decode gives `inputs.map specItem` (`decode_items`); no inputs:
    6674 halts (`items_none_halt`); otherwise `ItemsInv` at 6782 (`il_head2`) and `items_loop_full`.
    `ParamStatics` (𝖢 = 341, 𝖨 = 16) and `RingFits` are discharged; the service's own account comes from
    Ψ_A's code lookup.
  - *Named hypotheses* (`Acc/Final/Hyps.lean`):
    - `AccVendoredFacts`: the read-only slices accumulate reads in the vendored blob (templates, `String`
      vtable, "transfer-count", `set`'s error table, key-size words, jump table); a named vendored-blob
      fact under Adam's standing decision (like `VendoredFacts` and `FmtRO`); proved by the kernel
      (`Vendored.accVendoredFacts`, step 10, #239);
    - `IsBootstrapCode` (a premise, accepted as T2's counterpart of `IsBootstrap`): the code is bootstrap's.
      The kernel proves it of the deployed code (`Vendored.isBootstrapCode_deployed`, #239);
    - `AccHyps B C` (for every bootstrap code): `AccLogFail` (the first log line, 6501 … 6630: a failed
      allocation then ends ☇; its success branch is proved), and `items_loop_full`'s `Utf8Call`, `LogFmt`,
      `KeyFmt`, `ItemLogFmt`, `OutDecH`,
      `InstrLogH`, `ResultLogH`, `HandlerH`, `PushH`, `ExtendH`, `OkEncH`, `DropInstrsH`;
    - `InfoFits e s`: s's code hash is shorter than 2⁶⁴ − 73 octets (its `info` record shorter than
      2⁶⁴ − 9, which the SDK's `info` wrapper reads as an error code from on, 49017);
    - `ValuesFit` (decided 2026-11-15);
    - G3 (temporary): at most 89 inputs, each `InputSized`.
  - *Accepted (Adam, 2026-11-17):* `InfoFits` and `AccLogFail` as named hypotheses.
  - *Bounty statement* (`Acc/Final/Bounty.lean`): `AccLogFailGoal`, `AccLogFail` quantified exactly as
    `AccHyps` asks for `logFail`, is the statement of a witness bounty on the JAM Toaster; the kernel proves
    it equivalent to that obligation (`accLogFailGoal_iff`, `AccLogFailGoal.logFail`, `AccLogFailGoal.of_accHyps`).
    Nothing is assumed or proved about the binary there.
  - *Discharged:* `InputsGlob` (the inputs decode 6630 … 6674 keeps the statics 196616 … 196791), accepted
    as a temporary named hypothesis on 2026-11-17, is now a conclusion of `inputs_decode`, threaded
    through `fv_call`, `g_inputs`, `g_call` / `g_call0`, `g_free`, `lp_call` / `lp_items` / `lp_body`,
    `ItemOk` (and `itemOk_tr` / `itemOk_opok` / `itemOk_operr`), `item_op_ok` / `item_op_err`,
    `op_call_ok` / `op_call_err`, `op_mid_ok`, `op_end`, `vv_any`, `vv_call` and `rv_call`
    (`Acc/Inputs/`; allocator steps via `glob_of_hkeepC` / `glob_of_hkeepGD`).
- **T2 for the deployed binary.** `Vendored.accumulate_spec_deployed` (`Services/Bootstrap/Vendored/Deployed.lean`,
  step 10, #239): `accumulate_spec` for a service whose code (after crediting) is `Vendored.deployedCode`, the
  deployed binary's code after its metadata (`split_deployed : splitMetadata Blob.preimage = some
  deployedCode`, by the kernel), with `AccVendoredFacts` and `IsBootstrapCode` gone and no premise in their
  place. *Assumed:* `AccHyps B C`, `ValuesFit`, `InfoFits`, G3.

- **T2's abort reason and length premise (definitions).** `Acc.AccAbort`, `Acc.HeapTrapPc`,
  `Acc.ValuesFit` (`Acc/Abort.lean`).
  - `AccAbort s`: heap exhaustion. Either a failed allocator call (the `alloc` wrapper's return 40611 or
    `realloc`'s 40821 with ω₇ = 0), or one of the blob's 53 allocation-failure traps (`HeapTrapPc`,
    found from the disassembly with `scripts/allocfail/`). Each listed trap is reached only by the
    null test after an allocation (or a growth helper's `Err`, which means a null allocation or an
    overflowing size), or by an allocation-size check failing (a request above 2³⁷ − 32), both heap
    exhaustion under Adam's decision. `format_inner`'s trap 59710 is left out, because a formatter
    returning `Err` also reaches it. `accAbort_of_heapFailT`: `on_transfer`'s abort states are
    `AccAbort` states.
  - `ValuesFit env x`: this service's storage values, every service's preimages and ℰ(↕**i**)
    (`fetch` kind 14) are shorter than 2⁶³ octets (decided 2026-11-15).
  - *To do:* `ValuesFit` is kept by every operation (`ASem.step`).

### picoalloc: the model (`Services/Picoalloc/`)

`Services/Picoalloc/Model.lean` is picoalloc 5.2, the SDK's heap allocator, written as Lean
functions over its state: the allocator's metadata and the chunk headers. Sizes are in 32-octet
units.

`WF` (`Invariant.lean`) is the heap invariant:
- the chunks walked from the base tile the space;
- no two free chunks are adjacent;
- each chunk records its predecessor's size;
- each free chunk is in exactly its bin's doubly linked list;
- the two-level bitmap marks exactly the non-empty bins;
- the allocated space covers every allocated chunk and header.

`FirstOk` (`First.lean`) says the first chunk's `prev` is 0.

| Theorem | File | Statement |
| --- | --- | --- |
| `init_wf`, `alloc_wf_fresh` | `Init.lean` | `init` of a zeroed allocator gives one free chunk spanning the space, and the first `alloc` keeps `WF` |
| `alloc_wf`, `alloc_chunks` | `Alloc.lean` | `alloc` at alignment one unit keeps `WF`. The returned block was free and overlaps no earlier allocation, and every other chunk is unchanged |
| `alloc_wf_align`, `alloc_wf_align_fresh`, `alloc_first_align`, `alloc_ptr_align`, `alloc_align_eq` | `AllocAlign.lean` | `alloc` at **any** power-of-two alignment keeps `WF` and `FirstOk`, and the returned pointer is aligned in the address space |
| `free_ok`, `free_wf` | `Free.lean` | `free` merges the freed chunk with its free neighbours into one free chunk, leaves every other chunk unchanged, and keeps `WF` |
| `realloc_wf` | `Realloc.lean` | `realloc` keeps `WF` on every path: shrink, grow in place, alloc + free, and size 0 (free, return null) |
| `alloc_first`, `free_first`, `realloc_first` | `First.lean` | each operation keeps `FirstOk` |

The model was also checked against the binary by execution. `genwitnesssteps --service bootstrap
allocck` compares the model with every allocator call in traced bootstrap runs. CI requires
"0 mismatches", and the model's history reports `WF` holding before and after each of the 173
traced calls. This is a test, not a proof; the proofs are the refinement theorems below.

### picoalloc: the compiled binary refines the model (`Services/Bootstrap/Alloc/`)

**What a refinement theorem says.** Each theorem below starts from memory that holds a model
state `s` (`Rep μ s`) satisfying `WF s` and `FirstOk s`, with the registers the calling
convention gives. It concludes that there is a gas-free run (`FreeStepsH`) of the binary's code
from the function's entry to its return, within a stated step bound, that ends with:
- memory holding the model's result `s'` (`Rep μ' s'`), with `WF s'` (and `FirstOk s'` where
  stated);
- the model's return value in ω₇;
- the caller's ω₀, ω₁, ω₅ and ω₆ restored;
- the stack from sp up untouched;
- page writability unchanged, or, with heap growth, the new heap pages stated (`HeapPages`).

The wrapper theorems also take the allocator's lock byte at 206848 and release it.

**`alloc`** (wrapper at 40494, `alloc_impl` at 41177):

| Case | Theorems | File |
| --- | --- | --- |
| Success, no heap growth | `alloc_refines`, `alloc_wrap_refines` | `AllocRefines.lean`, `AllocWrap.lean` |
| Success at any power-of-two alignment `2^k` units, no heap growth | `alloc_refines_align`, `alloc_wrap_refines_align`, `alloc_impl_align` | `AllocAlignRefines.lean`, `AllocAlignImpl.lean` |
| Success, the heap grown through `grow_heap` | `alloc_refines_grow`, `alloc_wrap_refines_grow` | `AllocGrowRefines.lean`, `AllocWrapGrow.lean` |
| First use: `initialize`, which grows the heap and sets up one free chunk at 206880 | `alloc_refines_first`, `alloc_wrap_refines_first`, `init_rep`, `first_grows` | `AllocFirst.lean`, `AllocInit.lean` |
| Failure: the binary returns null wherever the model's `alloc` fails, with memory still holding `s` | `alloc_refines_fail`, `alloc_wrap_refines_fail`, `alloc1_none` | `AllocFailRefines.lean`, `AllocFailModel.lean` |

`alloc1_none` shows that the model's `alloc` fails in exactly four ways:
- the request is too large;
- no bin is found;
- the bin's chunk is too small;
- the host refuses to grow the heap.

The binary is proved to return null on each path.

**Alignment.** Successful `alloc` without heap growth is proved at **any** power-of-two
alignment of `2^k` units (`AllocAlign*.lean`):
- The binary rounds the data unit up to a multiple of `2^k` in the address space, as the model's
  `dataOff` does.
- When this leaves a left remainder of `lhs ≠ 0` units, the binary registers it free at the
  chunk C (41736 … 41864), and the allocated chunk at `C + 32·lhs` gets `prev = lhs`.
- Memory ends up holding the model's `allocPostL`.
- The wrapper theorem takes an alignment of `al` octets with `(al + 31) / 32 = 2^k` and `k < 31`.

The other `alloc` theorems (heap growth, first use, failure) are for an alignment of **one
unit**, that is 1 to 32 octets. That covers every Rust allocation aligned to at most 32 octets.

**`dealloc`** (wrapper at 40613, free path at 42327):
- `dealloc_refines` (`Dealloc.lean`) and `free_refines` (`FreeRefines.lean`) state that memory
  ends holding the model's `free s ptr`.
- Every path is covered by `free_prev` and `free_next`, which handle the previous and next
  neighbours each being free or allocated, at the heap's start or end, and either the head of
  its bin or inside its list.
- No alignment restriction applies.

**`realloc`** (wrapper at 40701, `realloc_impl` at 42980):

| Path | Theorems | File |
| --- | --- | --- |
| Same size: address returned, allocator untouched | `same_refines` | `ReallocInplace.lean` |
| Shrink in place | `shrink_refines`, `realloc_inplace_refines` | `ReallocRefines.lean`, `ReallocInplace.lean` |
| Grow in place, no heap growth | `grow_refines`, `realloc_grow_refines` | `ReallocGrowRefines.lean` |
| Grow in place, heap grown | `realloc_impl_grow_heap`, `grow_heap_refines` | `ReallocGrowHeapImpl.lean`, `ReallocGrowHeapRefines.lean` |
| Size 0: free, return null | `realloc_zero_refines` | `ReallocZero.lean` |
| Fallback: alloc a new block, copy, free the old one | `fallback_pre`, `fallback_tail`, `fallback_refines`, `realloc_fallback` | `ReallocFallback*.lean` |
| Through the locked wrapper | `realloc_wrap` (generic), `realloc_wrap_inplace`, `realloc_wrap_grow`, `realloc_wrap_grow_heap`, `realloc_wrap_zero` | `ReallocWrap.lean`, `ReallocGrowHeapRefines.lean` |

When the fallback moves the block, the new block's first `usable`·32 octets equal the old
block's data as it was when `realloc` was called. The theorems are `realloc_wrap_fallback_data`,
and `realloc_wrap_cases_data` for every outcome that returns an address other than the old one
and null. They rest on frames for the allocator: `free_refines_hdr`, `alloc_refines_hdr` and
`alloc_refines_growK_hdr` show that in the heap only the allocator's fields and chunk headers
change (`HKeep`, `Rep.lean`), so other chunks' data is kept. On the paths that keep the address
(same size, shrink, grow in place, grow with the heap grown), the block's first
min(usable, new size)·32 octets are kept (`ReallocKeep.lean`). `realloc_wrap_cases_data` states
both for every outcome: any non-null result r holds those octets of the old block.

Through the wrapper, a null address returns null at once, and so does an alignment or size above
2³⁷ − 32 octets.

Also on `main` for `realloc` (PR #68, `ReallocCases.lean` and `ReallocFallback*.lean`):
- a wrapper-level corollary for the fallback;
- the fallback when its inner `alloc` fails or grows the heap;
- the fallback reached after the host refuses heap growth;
- a fallback copy of 0 units;
- the combined case split `realloc_wrap_cases`.

## Trust base

- **Lean v4.36.0** (`lean-toolchain`). The model and proofs import only Lean core and `Std`.
  The test executables also use `Lean.Data.Json` from the core distribution.
- **Axioms:** every declaration in the `PVM`, `JAM` and `Services` namespaces depends only on
  `propext`, `Classical.choice` and `Quot.sound`. `scripts/CheckAxioms.lean` collects the axioms
  of every such declaration and fails on anything else. That includes `sorryAx`, and the
  `Lean.ofReduceBool` / `Lean.trustCompiler` axioms that `native_decide` and `bv_decide`
  introduce. CI runs this check.
- **No `sorry`, `native_decide`, `bv_decide`, `partial def` or `implemented_by`** anywhere in
  `PVM`, `JAM`, `Services` or `Tests`. CI greps for them.
- To check a single theorem: `#print axioms Services.Witness.Rejects.refine_rejects`, for example.

What you trust beyond the kernel:
- **The model's fidelity to the Gray Paper.** This is the main non-mechanical trust point. It is
  backed by the vector results above, and by generating the tables from the paper's source.
- **The statements.** Read them, especially the hypotheses listed here.
- **For bootstrap's Ψ_R theorems, the compiled layout check** (`bootstrapcheck`), as described
  above.

## Assumptions and limits

- **The crypto of the closed model** (Adam, 2026-11-28). `JAM.importBlock` (`JAM/Model.lean`), the
  closed model and the target of a conformance proof, is the parametric core `JAM.importBlockWith`
  with the crypto fixed to `JAM.crypto srs`: JamCrypto's GP v0.8.1 primitives (Ed25519 under
  ZIP 215, the Thin VRF, the Draft 35 ring root and ring VRF) in the reading of Draft 35's test
  vectors (`JamCrypto.Reading.vectors`, an assumption: where the draft's prose and vectors
  disagree, the vectors are followed). `srs` is the ring VRF's fixed public SRS. Theorems about Υ
  are stated over `importBlockWith` for any crypto, so they hold for the closed model too
  (`JAM.importBlock_eq`, rfl). Only `JAM/Model.lean` imports JamCrypto.

- **No collision in C (the model's account representation).** Since storage-key stage 2 the model
  keys a service's storage entry **k** and request (h, z) by the 27 octets of ℋ(ℰ_4(2³²−1) ⌢ **k**)
  and ℋ(ℰ_4(z) ⌢ h) that their state keys C(s, ·) keep (GP §D.1), and carries a_o and a_i,
  updating them at every mutation by GP eq. `deposits`. This is faithful to σ as long as no two
  distinct keys that occur share a state key, which is the paper's own assumption
  (merklization.tex:19) and which the paper licenses implementations to rely on
  (merklization.tex:116). Blake2b is concrete here, so the assumption cannot be proved; it is not a
  hypothesis of any theorem. A stored request value that does not decode as ⟦ℕ_T⟧_{:3} reads as
  absent (only a state not built by the model can hold one). `docs/storage-key-design.md` has the
  details; the optional bridging theorem (stage 3) would make the correspondence explicit.

- **Writable memory.** The allocator theorems assume only that the heap and the stack are
  writable, never all of memory.
  - `WrAt μ HT S0 S1` (`Writable.lean`) says the heap region 196608 … `HT` and the stack
    `S0` … `S1` are writable, with `s.base + 32·s.allocated ≤ HT`.
  - `HeapPages μ 48 pb h` (`AllocGrow.lean`) is used where the heap grows. It says the writable
    pages in 48 … pb are exactly those below h, which is how `grow_heap` sees them.
- **At most 14 pages per heap growth.** Gas-free host calls are allowed at most `hostCostMax` =
  2000 gas (`JAM/Theorems/RefineContract.lean`). `grow_heap` costs 275 + 121 per page, so a
  growth theorem assumes the new top is at most 14 pages above the old one (the `hcost`
  hypothesis). Larger single growths are covered by the `…K` versions of the growth theorems
  (PR #73: `FreeStepsH.growHeapK`; `ii_callK`; `ag_callK`, `ag_growK`, `ag_grow_failK`;
  `alloc_mid_growK`, `alloc_impl_growK`, `alloc_refines_growK`, `alloc_wrap_refines_growK`;
  `alloc_mid_failK`, `alloc_fail_growK`, `alloc_refines_failK`, `alloc_wrap_refines_failK`;
  `alloc_init_pathK`, `alloc_refines_firstK`, `alloc_wrap_refines_firstK`; `rgh_callK`, `rg_heapK`,
  `realloc_impl_grow_heapK`, `grow_heap_refinesK`, `realloc_wrap_grow_heapK`), under `refineContractK cap` (`JAM/Theorems/RefineContract.lean`): any growth whose cost
  275 + 121·(new pages) fits in `cap`. The `hostCostMax` statements are unchanged.
- **Alignment.** In the binary, `alloc` with heap growth, on first use and on failure is proved
  at alignment one unit (≤ 32 octets). Success without growth is proved at any power-of-two
  alignment. The `realloc`
  fallback also needs a usable size of at least one unit, because a 0-unit copy takes `memcpy`'s
  small path, which is not composed yet.
- **Stack and range preconditions.** Each theorem fixes:
  - a stack pointer range (for example sp ≥ 2147483800 and below 2³²);
  - enough stack below sp (from 40 octets for `dealloc` to 304 for the `realloc` fallback);
  - a heap base of at least 206864, with the heap below 2³¹;
  - `s.allocated < 2³¹`.

  The `realloc` fallback also needs the base and sp 8-aligned. The wrapper theorems bound the
  size and alignment in octets: `size + 31 < 2³⁶`.
- **`alloc_impl`'s request size.** `alloc_refines_fail` assumes `req < 2³¹` units; see
  [Findings](#findings). The public wrapper always passes such a request.
- **Not stated: `realloc` copies the data.** In the fallback the copy runs inside the proof, but no
  theorem states that the new block holds the old block's contents, because the alloc and free
  lemmas do not yet give a frame for other chunks' data. The theorems state only the allocator's
  metadata and headers (`Rep`), the return value and the frame. Likewise, no theorem states that
  data in *other* live allocations is preserved by an allocator call.
- **Gas-free reasoning.** The allocator and decode-loop theorems are about gas-free runs
  (`FreeStepsH`) under a host contract:
  - `refineContract` for paths that call `grow_heap`;
  - any contract for paths that make no host call.

  `psiM_of_freeRunH` turns such a run into a statement about Ψ_M, of the form "this result, or ∞".
  Only witness's `refine_rejects` also carries a gas bound that removes the ∞. The allocator
  theorems say nothing about gas.
- **Storage value lengths (T2, planned `ValuesFit`).** The accumulate wrapper theorems assume storage
  values shorter than 2⁶³ octets (`get_call`'s `hfit`); T2 will carry this as `ValuesFit` (decided
  2026-11-15). The SDK's `get` reads a length of 2⁶⁴ − 1 as NONE and traps on lengths from 2⁶³; see
  [Findings](#findings).
- **Allocation failure ends in ☇ (a blob obligation).** The binary follows a failed allocation with
  `handle_alloc_error`, which traps. Wherever a theorem only reaches the failed allocator call
  (`Fmt.Exhausts`: 40611 / 40821 with ω₇ = 0), this last stretch to the trap is still to be proved;
  T1 needs it for its `ExhaustsHeap` disjunct. For T2, `on_transfer`'s named hypotheses `KeyFmt` and
  `LogFmt` (`Acc/Transfer/Hyp.lean`, on the T2 inputs branch) state their failure case as `ExhaustsP`:
  the failed call is reached *and from there the run ends ☇*, keeping (x, y) (Adam, 2026-11-15).
  Whoever discharges them, and the fmt summaries used under T2, proves that path too.
- **`KeyFmt`'s key buffer (T2, named hypothesis).** `KeyFmt` (`format!("transfer{}", n)`) states, in
  its success case, that the key's len octets lie in the data of a live heap chunk at kp − 32, fresh
  against the allocator's earlier state (Adam, 2026-11-15; it replaced "kc = 0 ∨ the buffer is a fresh
  chunk"). `set` needs the key's octets readable and below the stack; whoever discharges `KeyFmt`
  proves this too.
- **The ring size (T2, `RingFits`; row 8, `add_recent_work_item`).** The binary sizes the ring of recent work items
  as 2·𝖢·𝖨 computed in 32 bits (`Acc/Handlers/RecentSlotWrite.lean`), so row 8 assumes
  `ParamStatics μ C I ∧ RingFits C I`: the protocol parameters' statics hold 𝖢 (the `u16` at 196616) and 𝖨 (the
  `u64` at 196696), and 0 < 2·𝖢·𝖨 < 2³² (decided 2026-11-16). The full parameters give 2·341·16 = 10912.
  - `RingFits` is a named hypothesis on the chain parameters and an assumption of T2. *Obligation (open):* it may
    later be discharged from the fetched parameters (fetch kind 0) instead. The upper bound already follows from
    `apply()`'s checks (2 ≤ 𝖢 ≤ 341, 𝖨 stored as a `u16`, so 2·𝖢·𝖨 < 2³²); only positivity (𝖨 ≥ 1) is not checked
    by the binary and remains a real assumption on the chain parameters.
  - `ParamStatics` is not an assumption of T2. *Obligation (open):* the T2 composition discharges it from the entry
    prologue's `apply()` (the stores at 56205 and 56279) and from the frames of the later steps, which keep
    196616 … 196791.
  - Row 8 is composed: `add_recent` (`Acc/Handlers/RecentAdd.lean`) states that the run from 8013 to 8416
    implements spec `addRecent` in `Impl`'s form. Early ☇ happens only at the allocation-failure traps 34070,
    47977 and 32584 (heap exhaustion). Its hypotheses are `ParamStatics` (an obligation), `RingFits`,
    maxRecent = 2·𝖢·𝖨, the read-only words it reads (key sizes, `set`'s error table) and `ValuesFit` for
    this service's storage at the start (`StoreFit`). `Impl.inv` carries `StoreFit` past the removal and the
    slot write. Its post `AddPost` also records ω₆ kept (added 2026-11-16, parent-approved).
- **`DropInstrsH` and `InstrRep` (T2, named hypothesis; parent's option (A) for row 11's drops).** The drop
  of the instructions' `IntoIter` (33214, per-kind drops through the table at 68312) is assumed frame-only:
  it frees each remaining slot's `foot` and then its buffer, keeps every other allocated chunk with its data
  and the memory from sp up (`Acc/Handlers/InstrRep.lean`). `InstrRep` (`rep`, `foot`, `frame`, `tag`,
  `notNone`) is the parameter shared by the R3/R6 hypotheses and R5. *Obligation:* T1's per-kind `Rep`s
  discharge it, `tag` (the slot's first word decodes to the instruction's index) and `notNone` (that word
  is not 2⁶⁴ − 2) included; the drop's proof discharges `DropInstrsH`. Row 11's `row_eleven_core`
  (15038 → 6766) and `r11_tail` (the results drop `drop_results` and the three deallocs) are proved without
  it. **`row_eleven`** (15028 → 6766, `Acc/Handlers/RowElevenFront.lean`) uses it, with the premises R5 must
  supply: `IterOwn`, `(iterFree ++ tailFree).Nodup`, `ResultsAvoid` and the stack room.
- **R5's named hypotheses (T2, Plan B, approved by the parent 2026-11-16; `Acc/Handlers/InstrLoopHyp.lean`).**
  Each is minimal and frame-only, and keeps sp + 184 … sp + 224:
  - `InstrLogH` (G4): the instruction's Debug log line, `format!` at 8772 (59375 → 8779): a fresh `String`
    { kc, kp, kl } at sp + 1568 with its kl octets at kp readable (option A, approved by the parent
    2026-11-16: `ResultLogH`'s readability premise needs it), the allocator's chunks kept, the globals
    196616 … 196791 kept (added 2026-11-16, parent-approved), or `ExhaustsP`; the text is not stated;
  - `ResultLogH` (G4): the result's log line, `format!` at 14369 (59375 → 14376), the same shape with the
    `String` at sp + 1144;
  - `HandlerH` (R6): one hypothesis over every instruction i: from the dispatch at 8822, the handler
    implements `onInstr C now i` under `accContractS` and ends at 14278 in `HandlerPost` (the result at
    sp + 1000 in fresh chunks or the instruction's own buffers, owning its buffers (`ItemOwn`, the pushed
    item's `itemPtrs` distinct and in `ResC` chunks, a `dataVec`'s inner array in its buffer; approved by the
    parent 2026-11-16), other chunks kept, `LoopKeep` frame words
    kept);
  - `PushH` (R8): `finish_grow` with an old buffer for the results `Vec` (14431 → 14485), keeping the frame
    and the globals 196616 … 196791 (added 2026-11-16, parent-approved), or `ExhaustsP`.
  The loop's straight-line segments (`InstrLoopSeg.lean`, `InstrLoopTail.lean`) are proved without them.
- **R5, the instruction loop (T2, Handlers A; `Acc/Handlers/InstrLoopBody.lean`, `InstrLoopFor.lean`).**
  `il_body` (an instruction other than `Checkpoint`) and `il_body_ck` (`Checkpoint`: the results store
  first, `store_core` returning to 8716) prove that one pass, 8540 (or 8554, where the entry falls
  through) → 8540, implements the spec's loop body (`onInstr C now i`, and for `Checkpoint` first
  `store key (encodeResults rs)`) and re-establishes `LoopAt` for the instructions left and rs ++ [r].
  **`il_loop`** wraps them as `Impl.forIn` over `LoopInv`. Named hypotheses: `InstrLogH`, `ResultLogH`,
  `HandlerH`, `PushH` (above) and `ExtendH`/`OkEncH` (the `Checkpoint` store; since 2026-11-16 they carry
  no length premise: the old `len + n < 2³⁰ − 64` and `WriterPre`'s `2·cap < 2³⁰ − 64` are gone, a
  too-large encoding being heap exhaustion inside their `ExhaustsP` branch, parent-approved). Premises (not new
  assumptions of T2; R2 discharges them):
  - a context invariant `Inv` with `hIst` (every `ASem.step` keeps it) and `hIfit` (it gives `StoreFit`),
    the `StoreStep` premise the parent approved: R2 takes `Inv c := ValuesFit env c.1`, `hIst :=
    ValuesFit.step` and `hIfit := ValuesFit.storage` (T2 inputs, R12);
  - at the entry's memory: the item index at sp + 176, the key-size word, `set`'s error table, the
    read-only data's access and the dispatch table at 65736;
  - the loop's body f through its two equations (`Checkpoint`, other), which R2 proves for the spec's
    `do` block by `rfl`.
  `LoopInv` also carries `OldKeep`: every allocated chunk of the entry outside the instructions' buffers
  stays allocated with its data and is none of the buffers freed later (`StepKeep`, from each body), and
  the globals 196616 … 196791 kept (each body keeps them: `BodyPost`). There is no size premise on the
  results (`hBall` and `LoopHyp.hB` were removed 2026-11-16, parent-approved): the results store's
  `alloc(144n + 4)` is bounded by the results' own heap footprint (`LoopHyp.hrp`).
- **R5 and R7 composed (T2, Handlers A; `Acc/Handlers/InstrLoopEntry.lean`, `InstrLoopRowEleven.lean`).**
  **`loop_row11`**: from row 9's end (8492) with `EntryHyp` (the decoded instructions' `Vec` owned as
  `VecOwn`, its pointer in ω₆; the results `Vec` with len 0 (`hres`) and row 11's `TailHyp`; the instructions' buffers distinct from `tailFree`; the frame constants),
  the run implements the spec's loop followed by `unless is.any isZomb (store key (encodeResults results))`
  and reaches the items loop's head 6766 in `R57Post`: the allocator's context, every allocated chunk of
  the entry outside the instructions' buffers and the frame buffers at sp + 104 / sp + 272 kept with its
  data, the frame words `StableKeep` and the globals 196616 … 196791 kept. Both cases: some instructions (`il_entry`, `il_loop`,
  `loop_exit`) and none (8492 → 15050, the empty `IntoIter`'s drop, `row_eleven_store` from 15060).
  Named hypotheses: those of `il_loop` plus `DropInstrsH`. Premises as `il_loop`'s (`Inv`, the
  read-only facts), now at the entry. Not promised: the registers but ω₁. `EntryHyp.hres` allows the results buffer either empty (cap 0) or `Vec::with_capacity`'s
  allocated chunk (the binary's case for |is| > 0, 7970).
  `LoopHyp.hrp` (the results' addresses in [2¹⁶, 2³¹)) now applies only when there are results: an
  empty `Vec`'s pointer dangles.
- **Refinement of a fragment, not of a whole program.** The allocator theorems are about the
  allocator's entry points called with the stated registers and memory. They are not yet composed
  into a Ψ_R or Ψ_A theorem about a bootstrap run that allocates.

## Findings

Disagreements between the model and the binary, found by the refinement proofs and resolved:

- **picoalloc's alignment rounding (#57).**
  - *Disagreement:* for alignments of 2 units or more, the model rounded the data unit from the
    heap base, while the binary rounds it in the address space. The heap base 206880 is 32 · 6465
    with 6465 odd, so the two differ for every such alignment.
  - *Resolution:* the binary is right, because Rust's allocator contract requires address-space
    alignment. The model was fixed. The existing theorems were all at alignment 1, where the two
    agree.
- **`realloc` to 0 units (#58, resolved in #62).**
  - *Disagreement:* the model returned `none`. The binary calls the free path on the chunk and
    returns null.
  - *Resolution:* the model now does the same, `(0, free s ptr, false)`, and
    `realloc_zero_refines` proves the binary matches.
- **`alloc_impl`'s 32-bit `req + 1` (#66).**
  - *Disagreement:* `alloc_impl` computes the minimum size `req + 1` with 32-bit adds. For
    `req ≥ 2³²` the sum wraps (`req = 2³²` gives 1), and the binary would allocate where the model
    fails.
  - *Why it is unreachable:* the public `alloc` wrapper only passes `req = ⌈size/32⌉ < 2³¹`.
  - *Resolution:* `alloc_refines_fail` assumes `req < 2³¹`.
- **The SDK's `get` and lengths near 2⁶⁴.**
  - *Disagreement:* Ω_R returns a value's length in ω₇, and `get` (47888 …) first compares it with
    the host error codes. A value of 2⁶⁴ − 1 octets reads as NONE, so `get` returns `None` where
    the model returns the value; lengths in [2⁶³, 2⁶⁴ − 1) trap (47901, 47929).
  - *Resolution:* such values cannot exist physically. T2 assumes values shorter than 2⁶³ octets
    (`ValuesFit`, decided 2026-11-15). Below that, `get_call` proves `get` returns the value or
    reaches the allocation-failure trap 47977 (`get_huge` for |w| + 31 ≥ 2³⁶).
- **Noted, not a disagreement (#65).** `realloc` with a null address returns null rather than
  allocating, unlike C's `realloc(NULL, n)`. The model's `realloc` is only defined for allocated
  chunks, so this is behaviour of the wrapper alone.

PRs #58–#67 report no other model/binary disagreements.

Findings about the Gray Paper and the test vectors themselves are triaged in
[`docs/upstream-candidates.md`](upstream-candidates.md#gray-paper-issues), with the full notes in the README's
[Notes on the paper and the vectors](../README.md#notes-on-the-paper-and-the-vectors). Examples
are an inconsistency in 𝔓_S, Ψ_H's gas types, the non-termination of Ψ_H* for handlers that add
gas, and cases the vectors do not cover.

## How to reproduce

```bash
lake build                                  # the model and every theorem (CI builds a few large files first, one at a time)
lake env lean scripts/CheckAxioms.lean      # axiom audit of every PVM / JAM / Services declaration
scripts/fetch-vectors.sh                    # the pinned PVM vectors into vendor/
lake build pvmtest                          # every programs/ vector
lake build gascheck                         # every block cost in programs/ and gas-tests/
lake build Tests.Invocation                 # kernel-checked Ψ_H, Y and Ψ_M examples
lake build witnesscheck bootstrapcheck      # the vendored blobs' code facts and layout, compiled
lake exe genwitnesssteps --service bootstrap allocck 0 | tail -1   # picoalloc model vs traced binary
```

The full CI sequence, including the JAM vector suites and the drift checks for generated files,
is in [`.github/workflows/ci.yml`](../.github/workflows/ci.yml). A full build needs a large
machine: some proof files take several GB of memory to elaborate.

## In progress

Nothing is in flight as of 2026-11-20. Step 10 of [`docs/bootstrap-target.md`](bootstrap-target.md)
(kernel-checking the vendored blob) is done (#239): `VendoredFacts` (with `FmtRO`), `VendoredFactsC`,
`AccVendoredFacts`, `IsBootstrapC` and `IsBootstrapCode` are proved for the deployed binary, and T1c and T2
are restated for it (`refine_t1c_deployed`, `accumulate_spec_deployed`). The memory-level RO hypotheses
below stay with their lines; the blob's side of them is checked (`Vendored/FieldRO.lean`).

### On `main`, not yet folded into the sections above

- **Safrole ticket anonymity (GP v0.8.1 §6.7, Appendix G; security tier 2)** (`proofs/SafroleProofs/`,
  Mathlib and VCVio, namespace `JAM.Safrole.Proofs`; `docs/security.md`, "Tier 2: Safrole ticket
  anonymity"). Axioms propext, Classical.choice and Quot.sound only. `ticketAnonymity`: until its
  slot is sealed, nobody can tell which of two honest validators in the ring owns a ticket, given
  the tickets, seals, entropy signatures and audit signatures ($s_0$, $s_n(w)$, §17.3) of the
  honest validators. Hypothesis, named in the
  docstring: the Ring VRF's **pair anonymity**, with a signing oracle on the same keys, against the
  named reduction; this is stronger than the cited ePrint 2023/002 proves (key reuse, Draft 35's
  deterministic blinding and its KZG ring proof are not covered by the paper). The reduction is
  tight (`ticketAnonAdvantage_eq`).

- **Audit soundness, tranche 0 (GP v0.8.1 §17.3; security tier 2)** (`proofs/AuditProofs/`, Mathlib,
  namespace `JAM.Auditing.Proofs`; `docs/security.md`, "Tier 2"). Axioms propext, Classical.choice
  and Quot.sound only. `audit_escape_tranche0`: a bad report is counted as audited with probability
  at most ε₀(C)^|H|, with ε₀(C) ≈ 1 − 10/C (modulo bias included); `audit_escape_tranche0_full`:
  below 2⁻²⁹ for 1023 validators and 341 cores. Hypotheses, all named in the docstrings: the
  **idealisation** that each validator's shuffle numbers are uniform (ideal VRF, Blake2b as a random
  oracle); an honest supermajority; **synchrony** (H2: honest tranche-0 auditors' negative judgments
  are delivered by tranche 1, which excludes ELVES's adaptive crash corruptions); no honest positive
  judgment on a bad report (H3, via tier 1's Ed25519 reduction). `audit_escape_tranche0_upto` (and
  `_upto_full`): the same bound for "audited at some tranche t ≤ T", with a view per tranche.

- **Finality composed with audit soundness (GP v0.8.1 §17.3, §19; security tiers 1 and 2)**
  (`proofs/AuditProofs/Finality.lean`; `docs/security.md`, "Finality composed with audit
  soundness"). Axioms propext, Classical.choice and Quot.sound only. `finality_bad_report_le`: with
  $K$ (block, bad report) occurrences fixed before the tranche-0 draws (a report made available in
  $n$ blocks takes $n$ entries), the probability that some block $B$ has a commit whose honest
  precommits meet the voting discipline and an ancestor of $B$ that matches one of them (its slot,
  availability set and report) and that no honest voter of the commit counts as finalized is at most
  $K \cdot \varepsilon_0(C)^{|H|}$; `finality_bad_report_le_full`: at most $K \cdot 2^{-29}$ for 1023
  validators and 341 cores. Everything on the finality side (block order, voters, honesty, $B$, the
  commit, the views, which reports each block carries) may depend on the draws. **Hypotheses**, all
  named in the docstring: the idealisation of tier 2 per block (only each block's marginal is used);
  $3(V - |H|) \le V$ among validators; at most $f$ voters not honest with $2f+1 \le$ threshold (a
  separate assumption: voters need not be validators); a transitive block order; H1–H3 (H2 is
  synchrony) for every honest voter's view, at every precommit, of every block matching an entry; the voting discipline is part of the
  event. Not covered: ancestors an honest voter of the commit already counts as finalized, (block, bad
  report) occurrences outside the fixed list (e.g. chosen after seeing some draws), and the later tranches.

- **Audit soundness, later tranches under adaptive crashes (GP v0.8.1 §17.3; security tier 2)**
  (`proofs/AuditProofs/LaterTranches.lean`; `docs/security.md`, "Later tranches under adaptive
  crashes"). Axioms propext, Classical.choice and Quot.sound only. `audit_escape_adaptive`: against
  a restriction of ELVES's adversary (α static corruptions, β adaptive crashes, 3(α + β) ≤ V; an
  honest auditor may be crashed right after it announces, but crash sets are fixed at tranche
  boundaries), a bad report is counted as audited with probability at most
  (ε₀ + (1 − ε₀)x)^(|H| − β), for any x with (1 − p_k(1 − x))^(|H| − β) ≤ x^k for 1 ≤ k ≤ β
  (`hx_of_linear` reduces this to one inequality), covering GP's own rule a_n (eq. `latertranches`,
  𝖥 = 2). `audit_escape_adaptive_full`: below 2⁻¹³ (≈ 1.16·10⁻⁴ with the exact ε₀) for 1023 validators and 341
  cores. Not tight: the best attack known within α + β ≤ 341 escapes with about 1.7·10⁻⁵
  (`scripts/escape_exact.py`; internal note v0.8.1-A86 in `docs/security.md`). Hypotheses, all named in the docstring:
  the **idealisation** (ideal VRF for the tranche-0 shuffle numbers and the later-tranche numbers);
  an honest supermajority with the crash budget; crash sets fixed from the draws before each tranche
  (**crashes within a tranche are not covered**, deferred); **delivery** of honest announcements
  within a tranche even if the sender then crashes (ELVES's 𝓕_flood), honest announcements in the
  view (as H1), and the negative judgments of *uncrashed* honest auditors by the next tranche
  (replaces H2); H3 as before. `audit_escape_adaptive_upto` (and `_upto_full`): the same bound for
  "audited at some tranche t ≤ T", with a view per tranche, each under hV1–hV3 up to its own t
  (`escape_of_audited_le`, `prob_escape_le`).

- **Erasure-code recovery (GP v0.8.1 Appendix H, §H.3 as amended by #580)** (PR #280,
  `proofs/ErasureProofs/`, a separate Lake package that uses Mathlib; jam-lean#272). Against
  `JAM/Erasure.lean` unchanged, with axioms propext, Classical.choice and Quot.sound only:
  - `recover_encode`: for v ≤ 2¹⁵, if `encode v data = some chunks`, then any R(v) distinct
    validator indices below v, in any order, with their chunks, give `recover … = some data`.
    `recover_encode_full` (v = 1023, any 342) and `recover_encode_tiny` (v = 6, any 3);
    `erasure_recovery` and `encode_isSome_iff` (encoding succeeds iff the size is a multiple of
    2·R(v)).
  - MDS: each coded word is the piece's polynomial (degree < d') at g(i)~ (`encode_word`,
    `msgPoly_degree_lt`); the model's `lagrange`/`interpolate` is Mathlib's Lagrange interpolation
    (`interpolate_lagrange`); GF(2¹⁶) = 𝔽₂[x]/(x¹⁶+x⁵+x³+x²+1) is a field (α has order 2¹⁶ − 1),
    and the model's exp/log and Cantor-basis tables agree with it.
  - No hypotheses beyond v ≤ 2¹⁵ (it keeps code indices below 2¹⁶). Details: `proofs/README.md`.

- **Constant-depth Merkle trees and segment justifications** (`JAM/Segments.lean`, GP v0.8.1
  Appendix E and §14): C, ℳ, T, J_x, L_x, 𝒫 and the paged proofs P, executable, with a verifier for
  one segment and for one page (the paper gives no verifier; reading v0.8.1-A13 in
  `docs/upstream-candidates.md`). Proved, with axioms propext, Classical.choice and Quot.sound only
  and no hypotheses beyond the index being in range:
  - `verifySegment_justify`: every segment verifies against ℳ(**v**) with its J_0 justification;
  - `verifyPage_page_justify`: every page L_x(**v**, i) verifies against ℳ(**v**) with J_x(**v**, i);
  - `pagedProofs_verify`, `length_pagedProofs`: P(**s**) has ⌈\|**s**\|/64⌉ segments, each the padded
    encoding of a page and path that verify;
  - `justify_zero_eq_page`: J_0(**v**, n) is J_x(**v**, ⌊n/2^x⌋) followed by the trace within that page.

  Tested in `Tests/SegmentsTest.lean` (hand-computed cases, Blake2b values from an independent
  Python reading, and the statements checked exhaustively on small sizes). No vector carries
  segments with their root.
- **Work-package refinement** (`JAM/Guarantee.lean`, GP v0.8.1 §14.3–§14.4.1, §17.1, §11.4.1):
  p_a, C, X/S_l/J_l from a data source, the bundle B (and its decoder), I with the error order of
  GP #568, Ξ, the sized transpose ᵀ_m of GP #583 and the availability specifier A, the bundle
  checks of §17.1 and `Chain.extend` (the last 𝖫 headers). Readings v0.8.1-A16–A18 in
  `docs/upstream-candidates.md`. Proved, with axioms propext, Classical.choice and Quot.sound only:
  - `length_segmentsClub`: \|**s**♣\| = v; `segmentsClub_nil`: with no exports every item of **s**♣ is 𝟬;
  - `availabilitySpec_segmentRoot`: A's segment root is ℳ(**s**), its count \|**s**\|;
  - `length_exports_itemResult`, `refineItems_exports`, `length_flatMap_exports`: I exports exactly
    w_e segments on every branch, so Ξ exports Σ w_e;
  - `computeReport_noExports`: if Ψ_I gives a trace within 𝖶_R, K(l) is the set of imported
    package hashes and every w_e = 0, Ξ succeeds with A(ℋ(p), B(p, l), [], v);
  - `checkBundle_packageData`: the bundle checks accept the data built from a data source whose
    exported segments are 𝖶_G octets, given K(l) correct;
  - `Chain.extend_spec`: at most 𝖫 headers, a suffix of the old ones plus the new header, nothing
    dropped below 𝖫.

  Tested in `Tests/GuaranteeTest.lean` (hand-built; no vector ties a package to its report).
- **The field formatters of refine's 6159 `Debug` line** (PRs #189, #213, #219, #220, #221;
  `Services/Bootstrap/Fmt/Field*.lean`, `N56*.lean`), frame-only summaries in the style of the Fmt
  ones: `write_char` (59743), `pad_wp` and `pad_z2` (`pad_integral` with `{:02x}`'s options), `u8hex_ok` (60209), `fmt_write_spec` (an
  explicit-options item), `fmt_write_c3` and `fmt_writeW` (nested `core::fmt::write` calls, whose
  arguments lie below the `String`), `slice_hex_ok` (57922) and `n56_hex` (56340's hex path).
  - *Named hypotheses* on the read-only data in memory: `RO70833` (the octets 70833 … 70840, the
    template `{:02x}`) and `RO70824` (the octets 70824, 70827, 70828 and 70832, the template
    `0x{}...`). The kernel checks that the vendored blob holds those octets (`Vendored.ro_70833`,
    `Vendored.ro_70824`); deriving the memory-level hypotheses for a run from Y's start is still open.
- **`core::str::from_utf8` (60681), by the symbolic executor** (PR #194,
  `Services/Bootstrap/SymExec/Utf8Final.lean`). Both statements are proved, with axioms propext,
  Classical.choice and Quot.sound only:
  - `from_utf8_call`: for every input the call returns to the caller with r0, r1, r5 and r6
    restored. Memory changes only in its 32-octet stack frame and the 24-octet result, and the page
    map is kept. The result is either `Ok` (0, p, len), or `Err` (1, v, error_len) with v < len,
    the octet at p + v at least 0x80, and error_len `None` or `Some 1..3`.
  - `from_utf8_ascii`: if every octet is below 0x80, the result is `Ok` with the same pointer and
    length.

  The premises are the calling convention (`Pre`):
  - p < 2^32, len < 2^32, p + len ≤ 2^32, and [p, p + len) is readable;
  - [sp, sp + 32) is writable, with sp + 32 < 2^32;
  - [O, O + 24) is writable, with O + 24 < 2^32, and is disjoint from the frame;
  - the input is disjoint from the frame;
  - [71078, 71334) is readable (it lies inside the vendored blob's read-only data:
    `Vendored.utf8Table_in_ro`).

  There is no hypothesis about the contents of the table.

### Paused (branches kept, each with a handoff)

- **The field formatters** beyond the lemmas above: `Services/Bootstrap/Fmt/FIELDS-HANDOFF.md`
  (`claude/bootstrap-fields-*` branches).
- **Decode / HeapHost:** `claude/decode-heaphost`.
- **Storage keys, stage 3** (the optional bridging theorem, not started), and restating the
  Services proofs after stage 2: `docs/storage-key-design.md`.
- **Build work:** P3 stage 1 (`claude/p3-module-stage1`, after the spike `claude/p3-module-spike`)
  and the post_simp pass (`claude/post-simp-fast`).
- **`alloc` in the binary at alignment above one unit with heap growth, on first use and on
  failure.** The no-growth success path is done (`AllocAlignRefines.lean`, PR #74).

This page should be updated as these land.
