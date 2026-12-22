# Handoff: coordinator state (2026-12-22)

A coordinator (parent) session runs the child sessions, all tagged `jam-lean`. Each line of work keeps
its own handoff README; read it before resuming that line. This file is the coordinator's state: if
the coordinator restarts, start here. Scope since 2026-11-16: decision 19, refined by 20–26 below.
Since 2026-11-20 jam-lean is run by the parent session of the `witness-toaster` project; the old
jam-lean parent session is archived.

## 2026-12-02 to 2026-12-22: security theorems, findings, GP #614 (read first)

- **Focus (Adam, 2026-12-22):** jam-rs-verified is deprioritized; jam-lean is the focus.
- **Security theorems** (`docs/security.md`; the model's theorems under `JAM/Theorems/Security/`,
  over `JAM.importBlockWith params c` for every crypto `c`, three standard axioms only):
  - Tier 1, merged: authorization (#399), isolation and accounting for one Ψ_A (#400) and for a
    parallel round Δ* (#401), state-root binding (#404), bad work (#403), block-level isolation and
    no minting (#405), chain binding (#407), extrinsic and block binding (#408), bounded block cost
    (#410).
  - Tier 2 (probabilistic, in `proofs/AuditProofs/`, Mathlib): audit soundness, tranche 0 (#409),
    and later tranches under adaptive crashes (#411; note v0.8.1-A86, now an internal
    note in `docs/security.md`, withdrawn as an upstream candidate on 2026-12-22). Crashes within a tranche are deferred (Adam, 2026-12-22).
  - Tier 2 done: audit soundness tranche 0 (#409) and later tranches (#411, A86).
  - Safrole ticket anonymity, merged (#413, `4bbc65e`), using VCVio (option A: in `proofs/`).
    Hypothesis (a) is labelled as stronger than what ePrint 2023/002 proves. Findings: upstream
    notes v0.8.1-A87, A88.
- **Findings:** bad-work notes v0.8.1-A83, A84, A85, with block-import sessions (#406).
- **GP issue #614 posted by Adam** (2026-12-22; reposted from his personal account, replacing
  #613, which is closed as moved): "Accumulation: the cost of a round of Δ₊ is not
  covered by the gas it consumes (deferred self-transfers)". Upstream note v0.8.1-A89 and
  `docs/security.md` (Cost). Acknowledged in the Gray Paper Matrix channel on 2026-12-22 by a Parity engineer as a known issue: the transfer gas cost does not currently account for this. A GP collaborator proposed a fix on the issue (charge transfers enough for a possible new round, refund the unneeded part, charge the extra only on the first transfer per Accumulate invocation). The model follows the paper as written. Its readings vector is
  withheld (Adam): it would be a working denial-of-service trace against deployed
  implementations. No generator, trace or measurement scripts for it go in the repository.
- **Paper over conformance tooling** (Adam, 2026-12-11, #396): jam-lean follows the paper where a
  fuzzer or vector differs, and reports upstream. Example: the lookup-anchor ancestry check
  (readings sessions #397; full ancestor headers requested in jam-fuzzing #241, following #221).
- **Fuzz target:** the shrunk `fuzz` spec of jam-fuzzing PR 237 (`1b85472`, #394); the target
  refuses to start in fuzz mode without `JAM_FUZZ_SPEC` (#395).
- **blockviz** (test-only, #390–#393): block import stage by stage as JSON, with host calls, gas
  series and equation inputs; `JAM.accGasBudget`.
- **CI:** the `model` job publishes the lake cache on main again, so `scripts/fetch-lake.sh` works
  (#402).

## 2026-12-01: jam-lean-target merged into jam-lean (read first)

- **Adam's decision (2026-12-01):** jam-lean-target moves into this repository, reversing the
  2026-11-25 decision to keep it separate. Superseded with it: the pin and the pin-bump rule.
- The target is in `target/` (library `JamTarget`, executables `jam-lean-target`, `pvmrun`,
  `refinegen`, `profile`), copied from jam-lean-target `main` at `15f6305`. Module names and APIs
  are unchanged. Its tools run from `target/`. See `docs/fuzz-target.md`; the target's own handoff
  is `target/docs/HANDOFF.md`.
- The `model` CI job builds the target and runs its tests. A CI check forbids `PVM`/`JAM`/`JamCrypto`
  modules from importing it.
- jam-lean's `image.yml` publishes the fuzzer image as `ghcr.io/ascrivener/jam-lean` (Adam's
  rename, 2026-12-01) and, for a transition, under the old name `ghcr.io/ascrivener/jam-lean-target`
  (Adam granted jam-lean write access to that package). `release.yml` has an `image` input that
  publishes `vX` for a tag `gp-vX`.
- The official GP v0.8.1 fuzzer sessions (jam-fuzzing `fuzz-proto/examples/0.8.1`, forks and
  no_forks) replay 102/102 each in the `model` job and in `image.yml`, with `JAM_FUZZ_SPEC=fuzz`.
  Pinned at `1b85472` (jam-fuzzing PR 237, 2026-12-07, which shrank the `fuzz` spec to 17 cores and
  re-recorded the sessions on it; `Params.fuzz` follows it). The earlier pin `15f206d` (tiny chain;
  Adam approved it) stays for the blockviz examples (`target/vendor/jam-fuzzing-15f206d`).
- `JamTarget.Replay` holds `replaySession`/`replayTrace` (and the `…With` forms that take the
  parameters and the starting session), for the vectors work.
- The old repository is to be archived by Adam, with a final README pointing here.

## 2026-11-26/27: review, speedups, new modelling, Mathlib proofs (read first)

- **Ownership:** unchanged (parent session_01FAPLsdKXq86WuSpB5fCYVg). Up to 7 parallel children (decision 5).
- **Docs site (2026-11-27, #290):** https://ascrivener.github.io/jam-lean/ — `/api/` (doc-gen4) and `/book/` (Verso companion, pilot chapters §6 Safrole and Appendix A), built by the separate package `docs/site/` (see its README) and deployed by `docs.yml` on every push to main (~11 min cold).
- **Merged:**
  - Proofs/types: #268 Safrole theorems, #269 Safrole vectors also run with JamCrypto's real ring VRF,
    #270 PVM gas model proved total (fallbacks unreachable), #280 `proofs/` Mathlib package +
    **erasure recovery theorem** (any R(v) of v pieces recover the data; 342/1023 full, 3/6 tiny).
  - Speed (all proved equal, `@[csimp]`; list in `docs/fast-paths.md`): #271 startup fix (15 s → 0.06 s,
    was over jam-fuzzing L0's 15 s timeout), #274/#278/#281 fast Ψ, parse, Y, gas simulation,
    #276 fast Blake2b/Keccak/trie root (plain tiny block 43 → 21 ms in the target), #282 spec/fast
    separation (fast code only in `PVM/Fast/*`, `JAM/Fast/*`; allowlisted spec→Fast imports, CI check).
  - New modelling (additions): #275 auditing §17, #277 segment justifications (App. E, §14), #283 §14
    refinement `JAM/Guarantee.lean` (B, A, p_a, C, I, Ξ, bundle checks, Chain.extend).
  - Fixes: #284 accumulation (transfer CASH on self-transfers; θ' as ordered deduplicated set) + 29 tests.
  - Process/docs: #266 README v0.8.1, #267 release workflow (Actions → Release; tags only with Adam's
    go-ahead), #272 Mathlib rule (proofs-only package), #264/#265/#263 docs.
- **Adam's decisions (2026-11-26/27):** keep jam-lean-target separate + pin-bump rule (superseded
  2026-12-01: merged into `target/`); Mathlib only in
  `proofs/`; no tested-only equalities (crypto speedups must be proved); BLS12-381 group-law
  (Mathlib) optimisations after the rest of the crypto work, Bandersnatch/Edwards deferred; auditing
  U's ∃n read bounded by the current tranche (A8, confirmed); Services proofs stay on hold
  ("nobody's using services yet"); GPU/polymul host calls parked (doc artifact: native polymul, weak
  band after measurement); node: not a goal for jam-lean; candidate later step is Jamzilla embedding
  jam-lean as a checker.
- **Crypto speedups (done, 2026-11-27):** #286 signatures, #287 hash to curve (structural edit of the
  reference `Bandersnatch.elligator2` and `Ring.ell2Map`, Adam-approved) + ring curve on 𝔽_r, #295
  BLS12-381 (𝔽_q on 14 limbs, G1, pairing). All proved equal to the reference, `@[csimp]`
  (`docs/fast-paths.md`, `docs/jamcrypto.md`). Reference → fast: Ed25519 1.82 → 0.60 ms, IETF VRF
  ~13 → 3.7 ms, Thin VRF 12–17 → 3.8 ms, ring proof verify 124 → 46 ms, ring root (1023 keys)
  2.15 → 0.70 s. Key cache skipped (decision: decoding is fast; revisit only if profiling shows it
  matters). Draft #273 (tested-only) is superseded. jam-lean-target cross-check child
  (session_01FAPLsbKw5sJquGusdTTBZ1): target PRs #45 (segments switch) and the §14 switch; pin bumped to
  58d50d9 in target #51.
- **Open:** 0.8.1 fuzzer runs (triage then); upstream issue drafts 1–4 (Adam to post); davxy re ring
  label / push R; Fellowship ref 687 (refund after).
- **Deferred (Adam, 2026-11-27): BLS12-381 group-law (Mathlib) optimisations.** Plan, if ever resumed:
  wNAF G1 scalar multiplication, cyclotomic squaring (and sparse lines) in the pairing, possibly a
  signed-window MSM; expected ring verify 46 → ~30–35 ms, root 0.70 → ~0.55 s. Proofs in
  `proofs/CryptoProofs` (Mathlib): q (and r) prime by Pratt/Lucas certificates (the main risk);
  the reference Jacobian formulas equal Mathlib's Weierstrass group law up to projective
  equivalence; equalities at canonical results (`toAff` / the verifier's Bool), since Jacobian
  coordinates differ; cyclotomic squaring on the cyclotomic subgroup. `@[csimp]` cannot cross the
  Mathlib boundary, so callers (jam-lean-target) would call a new entry point (e.g.
  `Ring.Fast.cryptoW`). Effort ~3–5 sessions; CI +10–25 min in `mathlib-proofs`. **First step if
  resumed: the primality certificate alone, as a feasibility check.**

- **More merged (2026-11-27):** #288 best-chain rule §19 (`JAM/BestChain.lean`), #289/#300 README,
  #291/#294 checked indexing in the spec (no `!` in JAM/ or PVM/ outside Fast/Theorems except two
  proof-internal sites in `PVM/Logic/ChunkBlob.lean`; old = new theorems in `JAM/Theorems/CheckedIndex*`),
  #290/#292/#293/#297/#298 docs site (SubVerso-highlighted source with hovers, inline names link to
  the API, status block, printed equation numbers, roadmap §4–§19 + App. A–H), #296 HANDOFF (crypto),
  #299/#301 docstring math as `$…$` LaTeX (rendered by KaTeX in the book, MathJax in /api/).
  Target pin: jam-lean-target #51 (58d50d9), #52 (0539451).
- **Companion book (2026-11-27, done):** every GP v0.8.1 section has a chapter (§3–§19, App A–H; §15/§16/§18
  are bridge chapters, #326). Written by six writer children, independently reviewed in three rounds
  (all chapters PASS, reviewer sign-off). Model fixes found while writing: #311 (new-service index
  conflict in Δ* makes the block invalid, §12.2) and #316 (eq. 10.2 length bounds); target pins #53/#54/#55.
  Notes added: A26–A33, A35–A36, A40–A47, A50–A54, A60; A34 withdrawn (paper settles v/3 via 𝕍).
  Infrastructure: GP macro table (#319, scripts/gen_macros.py), notation deny-list, citation check, chapter
  map + reminder, book build + link check on PRs (#322/#323), paper references as text from gp-labels.json
  (no links: Adam doesn't want to depend on any external reader; maybe our own reader later), equations
  pulled from the paper's TeX ({gpeq}, #328) with fingerprinted numbers ({eq}) and {transcribed}
  exceptions, long quotes collapsed, "quote, don't just link" rule (#327). Announcement: Adam decides
  when (draft given in chat; don't hold work for it).
- **In flight (docs child session_01FAPLsaPzPTn9T3iJgCH8tS):** #327/#328 merging, then the "Show/Hide all
  Lean" toggle, then dark mode. Reviewer session_01FAPLsZskwqkqNyZCX21Z5J spot-checks #327/#328 after deploy.
  Later/optional: Beefy commitment message (§18) model, theorems for Δ₊/Δ*/fuel bounds, §17↔§10
  judgment/vote lemma, asking Fluffy Labs for permalinks (Adam's call), printable PDF of the companion.
- **Book, later on 2026-11-27/28 (done):** per-equation model map (#333–#338: every displayed equation has
  an "In the model:" line from docs/site/model-map/*.json; CI fails on a missing entry/unknown name/locator;
  book rebuilds on map edits via `bookInputs`); readability for newcomers: "In brief" openings + Key terms on
  every chapter (#339, #340), "JAM in plain English" first chapter + generated glossary (#341,
  docs/site/glossary.json, check-glossary.py); worked examples generated by running the model on passing
  vectors (#342 infra + pilots, #343 App C/D/F/H, #344 §7–§13; 18 examples; Tests/Examples/*, CI drift check
  scripts/check-examples.sh; test parsers moved into Tests/*Harness.lean, counts unchanged); Lean toggle,
  dark mode, equations from the paper's TeX ({gpeq}/{eq}/{transcribed}). All independently reviewed.
  Open/optional: examples for §14/§17/§19/host calls (hand-built inputs only), a "report accumulates" example
  once v0.8.1 vectors exist, Beefy commitment model, accumulation theorems, §17↔§10 lemma.
- **2026-11-28 (done):** directness review of the spec layer against the v0.8.1 TeX (six reviewers), then
  fixes #346–#352: two behaviour fixes (#346 audit tranche n appended as one octet, note A9; #347 Ψ_A gas
  saturates at 2^64 − 1, note A61), disclosures A63/A64/A66 and A60 extended to C(3), rewordings
  (A9/A16/A17/A19/A33/A47/A51/A52, note 29), and refactors toward the paper's form (𝐯, ψ' unions, R/L/D,
  e_n, accOutRoot in §7, β_H^† once, readyOrder well-founded, AccumulationError.fuelExhausted,
  Codec.bool/bits, MMR.encode, one zeroHash, PVM rangeReadable_iff / evalCost lemmas). Not done
  (section 5 of the review, Adam deferred): erasure in Appendix H's shape, State grouped as χ/γ/π,
  memoryException as Status, Trie/MMR recursions. **Contributions opened** (#353: Apache-2.0,
  CONTRIBUTING.md, PR template with a disclosure section). **Closed model** (#354): `JAM.importBlock`
  fixes JamCrypto's v0.8.1 crypto (`JAM/Model.lean`), parametric core `JAM.importBlockWith`;
  jam-lean-target's serve runs the closed model (target #58). **Upstream:** batch 1 drafted, adversarially
  reviewed, on branch `claude/upstream-batch-1` (`docs/upstream-drafts/batch-1/`); Adam filed graypaper
  #599 (gas > ℕ_G, with a follow-up comment) and #600 (export φ₈ = 0); issues 3–5 (missing services,
  RAM < 2^16 incl. a reachable wrap case, combined slips) await filing; once filed, link them from
  upstream-candidates and move note 20 to "Not for upstream". Open ideas Adam has not taken up: a
  "path to binary conformance proofs" write-up; resuming Services proofs (T1/T2); moving the repo to a
  neutral org if the model becomes normative.
- **2026-11-28 evening (Adam's decisions):** (1) **Closed model**: `JAM.importBlock` fixes JamCrypto's v0.8.1 crypto (`JAM/Model.lean`); parametric core `JAM.importBlockWith` (#354). (2) **Beefy fully modelled** (option C): eq. 18.1/18.2 (#356), SHA-256 (#357), G2 (#358), RFC 9380 hash-to-curve (#360), `blsVerify` (#361), BLS in **w3f-bls 0.3.4 conventions** (Adam allowed reading its source for constants and message encoding only; #362, readings A72–A76), wired into `JAM.crypto` (#363). PoP is an assumption (A76). Independent audit: sound; m1–m5 fixed (#363, #364), test gaps m3/m4 in #365. (3) **Lean v4.36.0 stable** (#359; jam-lean-target #60). (4) **Rust line of work**: new repo **ascrivener/jam-rs-verified** (Apache-2.0) proving provable-style Rust components equal to jam-lean via Charon/Aeneas; separate from jamzilla; Spec-layer rule (proofs use jam-lean only via characterisation lemmas); axiom rule (only the three standard axioms in refinement theorems); crypto/hashes as parameters with satisfiability witnesses. Done so far: codec primitives + decoder + work types (with davxy vectors), shuffle F.1/F.3, trie node encodings, PVM operand helpers and decode; independent audit found no false claims and 4 majors (register bridge re-clamp, hash-hypothesis satisfiability, set preconditions undischarged, AxiomCheck coverage), being fixed before new components. Upstream: graypaper #599 and #600 filed by Adam (#599 with follow-up); issues 3–5 drafted on `claude/upstream-batch-1`.
- **Adam's decisions (2026-11-27, later):** defer the BLS12-381 Mathlib phase (above); disclosure option
  (b): the site, docstrings and README link only to the paper-readings sections of
  `docs/upstream-candidates.md` (`#gray-paper-issues`, `#paper-and-vectors`), never the whole file or
  its "Bootstrap service binary" section; the Parity mentions already in `docs/whats-proven.md`
  (Findings) and `docs/bootstrap-target.md` (Quirks) stay as they are ("no"); names in the book link
  to the API; docstring math is `$…$` LaTeX repo-wide (portability: `[\![…]\!]` not `\llbracket`,
  `\ast` not `*`); no Lean renaming to paper symbols.
- **Docstrings:** math as $…$ LaTeX repo-wide (#301/#303/#304), aligned to v0.8.1 letters (#312), personal
  names/dates removed from public docstrings, Constants \ref resolved (#317). One jam-lean-target pin bump when the pass finishes (text-only).
  Superseded crypto branches left on origin (jamcrypto-ring/-h2c/-bls/-fast-field, handoff-bls-deferred):
  delete only with Adam's OK.


## 2026-11-25: GP v0.8.1 (read first)

- **Ownership:** session_01FAPLsdKXq86WuSpB5fCYVg is the single parent for jam-lean, jam-lean-target
  and jam. All its children from 2026-11-25 are archived; nothing is in flight.
- **The model is GP v0.8.1 on `main`** (#261, `58d1b86`). The last v0.8.0 model is tagged `gp-v0.8.0`
  (`5055102`). Plan, hunk coverage, decisions and the checks suspended until v0.8.1 vectors exist:
  `docs/gp-v0.8.1-migration.md`.
- **Moved in from jam-lean-target:** `JamCrypto` (#249; v0.8.1 path reads the VRF spec's prose by
  default, vector reading as a switch, #260) and the state decoder `JAM/StateDecode.lean` (#247).
- **Adam's decisions (2026-11-25):** N(o) post-state = input state (raised as graypaper#592);
  Thin signature O‖R‖s (confirmed by davxy on graypaper#593); `psiA_confined` gains `NoSupervisee`;
  crypto prose default (v0.8.1 path only); proofs CI on demand only; Services proofs not migrated
  (option 2, last kernel-checked `c22c197`); jam-lean-target stays a separate repository, with the
  pin-bump rule in `CLAUDE.md` (superseded 2026-12-01: merged into `target/`).
- **Mathlib proofs (2026-11-26, jam-lean#272):** Mathlib is allowed only in the separate Lake
  package `proofs/` (CI job `mathlib-proofs`, not in the required gate). Erasure-code recovery is
  proved there (PR #280); see `proofs/README.md`.
- **Open:** davxy's answers on the VRF ring label, Z_pad and "push R" (asked privately); v0.8.1
  test vectors and the 0.8.1 fuzzer (restore suspended checks then); graypaper#592; proof work
  (restate Services through the accessors, then a manual proofs run on main).

## Where things stand

**Storage-key stage 2 (2026-11-25, branch `claude/storage-key-stage2`).** The model now holds
storage and requests in one `entries` dictionary keyed by state-key hash, with a_o and a_i carried
(`docs/storage-key-design.md`, Status). Model and tests only (Adam's "option 2"): the `Services/`
proofs no longer build and were last kernel-checked at `c22c197` (#241). `Services` is no longer a
default `lake build` target; the manual proofs run builds `PVM JAM Services` and will fail until
proof work resumes. **First task when proof work resumes:** restate `ASemLemmas.lean` and the
`Acc/` files that read `.storage` through the accessors, then a manual proofs run on main.

Both targets of the narrowed scope (decision 19) are proved and on main, with named hypotheses.

- **T1: `refine_t1c`** (`Services/Bootstrap/Refine/T1c.lean`, #229). For the Bootstrap binary and
  every canonical payload of at least one instruction with no Import (decisions 20, 21) and no
  RandomStorageRefine (`hrsr`), with constants `Consts.ofParams Params.full rk` (decision 25): refine
  ends `ok (out, ex)` matching `Spec.refine`, or out of gas with no exports, or `ExhaustsHeap`.
  Hypotheses: `VendoredFactsC`, `FmtHypsC` (at gas cap 2^62), `IsBootstrapC`, `hnoimport`, `hrsr`,
  `hpre` (preimages < 2^63, decision 16), shape and range premises. For the deployed binary,
  `Vendored.refine_t1c_deployed` (#239) drops `VendoredFactsC` and `IsBootstrapC` (kernel-proved).
- **T2: `accumulate_spec`** (`Services/Bootstrap/Acc/Final/Spec.lean`, #231, #233, #234). For any
  bootstrap code, ≤ 89 inputs each `InputSized`, t, s < 2^32 and constants with
  `maxRecent = 2·341·16`: Ψ_A's (state, transfers, yield, provisions) equals the outcome of
  `Spec.accumulate` run for some n steps, unless the binary runs out of gas or aborts at an
  allocation failure (`AccAbort`: a heap trap pc, or 40611/40821 with ω₇ = 0). Hypotheses:
  - `AccVendoredFacts` (vendored blob) and `IsBootstrapCode` (accepted by the coordinator under the
    standing named-hypothesis decision); both kernel-proved for the deployed binary in step 10 (#239),
    and `Vendored.accumulate_spec_deployed` states T2 for `deployedCode` without them;
  - `AccHyps B C` (option B, decision 23): AccLogFail, Utf8Call, LogFmt, KeyFmt,
    ItemLogFmt, OutDecH, InstrLogH, ResultLogH, HandlerH (Ab = AccAbort), PushH, ExtendH, OkEncH,
    DropInstrsH, over an `InstrRep` bundle;
  - `ValuesFit` (decision 4), `InfoFits` (decision 26), G3 (≤ 89 inputs, `InputSized`).
  Discharged inside: ParamStatics and RingFits (from the prologue), StoreFit, the own account, and
  `InputsGlob` (#236, merged 2026-11-18: inputs_decode keeps the Glob statics).
- **In flight.** No proof work. #223 (CodeF regeneration, with CI diffing every code-fact tier)
  merged 2026-11-17. Small maintenance PRs from the witness-toaster project (CI sync check for the
  symbolic executor's `Prog` modules, these docs) may be open.
- **Step 10: done** (#239, `Services/Bootstrap/Vendored/`). The kernel checks the vendored blob
  (`layout_ok`, `heap_ok`, every read-only slice), proving `VendoredFacts` (with `FmtRO`),
  `VendoredFactsC`, `AccVendoredFacts`, `IsBootstrapC Blob.preimage` and `IsBootstrapCode deployedCode`;
  corollaries `refine_t1c_deployed` and `accumulate_spec_deployed`. The memory-level `RO70824` / `RO70833`
  and the UTF-8 table's readability stay with the field-formatter / from_utf8 lines; the blob's side of
  them is checked (`Vendored/FieldRO.lean`).
- **CI.** One check for branch protection: `proofs` (#232) passes exactly when the merge rule holds.
  Adam has added `proofs` as a required check on main. Main's runs are serialized (#225).
  A proofs build with a warm cache takes about 40 min to 2.5 h. Since 2026-11-25 the proofs run only
  on demand (Actions → CI → Run workflow); pushes and PRs run `model` only.
- **Not started, need Adam:** T1 Import and empty payloads, M2 (the real decoder), discharging the
  named hypotheses (Fmt sites, handlers), P3 stage 1 and post_simp (branches pushed).

## Merge rules

- Each child merges its own PR on green (`model` and `proofs`).
- Code-fact regenerations are sequenced by the coordinator (re-sync rule). New facts go in as tiers.
- Messaging rule (Adam, 2026-11-15): children message the coordinator only when they open or merge a
  PR, are blocked, need a decision, finish, or need a restart. Progress goes in READMEs.

## Children (as of this writing)

No jam-lean proof children are running. The T2 InputsGlob line finished with #236.

Paused lines (remote branches kept; do not delete them):

| Line | Branch(es) | Handoff |
|---|---|---|
| Field formatters | `claude/bootstrap-fields-3-wip`, `-2-alt`, `-2-wc`, `-2-wip`, `-wip` (`-1`, `-2`, `-hex`, `-n56`, `-step8` merged as #189, #213, #220, #219, #221) | `Services/Bootstrap/Fmt/FIELDS-HANDOFF.md` (newer copy on `-3-wip`) |
| Decode / HeapHost | `claude/decode-heaphost` | on the branch |
| Storage keys, stage 3 (optional bridging theorem) | none yet | `docs/storage-key-design.md` |
| P3 `module` conversion | `claude/p3-module-stage1`, `claude/p3-module-spike` | `docs/module-system.md` on stage1; `docs/profiling/proposal.md` |
| post_simp pass | `claude/post-simp-fast` | on the branch |

Open PRs as of 2026-11-20: none besides witness-toaster maintenance PRs. **jam-lean-target** (a
separate project) has its own parent.

## Adam's decisions on 2026-11-15

1. `remove` on a FULL result: the spec panics like the binary (quirk Q18).
2. Executor: extend it with forking and loop induction (done in #194).
3. CI continuation job: yes (#193).
4. ValuesFit is tightened to **< 2^63** octets: a length of 2^64−1 collides with NONE, and lengths
   from 2^63 up trap.
5. Up to **7** parallel sessions.
6. Build cache published as the public `lake-cache` prerelease (#193).
7. CI split (#202) ahead of the profiling work.
8. Lookup-anchor fix (#195) and `$` context-string fix (#196).
9. Storage keys: option (A) in stages (`docs/storage-key-design.md`).
   - Stage 1 is the accessors (#200).
   - Stage 2, the representation switch, comes after T2's wrappers settle.
   - The no-collision assumption is accepted; it is the paper's own. It appears only on the bridging
     theorem and is listed in whats-proven.md.
10. Profiling: P1, P3 and P4 go ahead. P6 (a bigger runner) and P2 (a code-fact re-layout) are
    revisited after #193/#202. P5 module splits are done later by the owning sessions.
11. Perf tasks for the fuzzer, csimp fast paths with no statement changes: #201 and #204.
12. Fmt failure disjunct strengthened: KeyFmt, LogFmt and the executor's fmt summaries say
    "Exhausts, and from there the run ends ☇ keeping (x, y)" (`ExhaustsP` on the T2 inputs branch).
    Proving it from the blob is a recorded obligation.

13. P3 `module` conversion: go ahead with PVM and JAM (staged); Services and the generators later, by
    their owning sessions.
14. KeyFmt strengthened: its success case says the key text lies in a live, freshly allocated chunk's
    data (`∃ ch ∈ chunks s', ch.used ∧ ch.addr + 32 = kp ∧ fresh ∧ ∀ a ∈ [kp, kp+len), InDataA ch a`);
    the `kc = 0` disjunct is dropped. The executor discharges this version.
15. Critical-path build work after the P3 conversion. No bigger CI runner for now (cost estimate in
    `docs/BUILD-INFRA.md`).

## Adam's decisions on 2026-11-16

16. `refine_t1c` assumes every preimage an eager Lookup finds is shorter than 2^63 octets (a named
    hypothesis, like ValuesFit). The binary panics from 2^63 on; noted in upstream-candidates.
17. Row 8's premise is `ParamStatics μ C I ∧ 0 < 2·C·I < 2^32`, a named hypothesis on the chain
    parameters (an assumption of T2 unless discharged from the fetched parameters).
18. The recent-work counter's u32 wrap is a new spec quirk: `fixed 4 (((c + 1) % 2^32) % maxRecent)`.
19. **Narrowed scope.** Finish `refine_t1c` (full M1, with named hypotheses) and a T2 statement with
    named hypotheses. Deferred: discharging the Fmt hypotheses (the field-formatter line wraps up after
    its open PRs), the allocation-failure ☇ table, step 10, M2 (the real decoder), the from_utf8 step
    bound and CodeF callers, and further build work after the CodeF regen, P3 stage 1 and the
    post_simp pass. At most 4 working sessions.

## Adam's decisions on 2026-11-16 (continued) and 2026-11-17

20. `refine_t1c` excludes payloads containing Import, by a named hypothesis (`hnoimport`), like
    `hrsr`.
21. `refine_t1c` requires at least one instruction; empty payloads stay with `refine_milestone`.
22. KeyFmt, Utf8Call and LogFmt also say they keep 196616…196791 (the Glob statics), like decision 14.
23. **T2 option B:** a T2 statement soon, as a skeleton in which the handlers, output decode, results
    encoder and writer are named hypotheses (`AccHyps`).
24. At most **3** parallel working children. Restart at about 400k tokens.
25. `refine_t1c`'s constants are fixed to `Params.full`.
26. T2's three new named hypotheses (2026-11-17), all option A:
    - `InfoFits e s`: s's code hash in e is shorter than 2^64 − 73 octets (the SDK reads an info
      length ≥ 2^64 − 9 as an error code; implied by the paper's 32-octet hash);
    - `AccLogFail`: in the first accumulate log line (6501 → 6630), a failed allocation ends in
      `ExhaustsP`; the success branch is proved;
    - `InputsGlob`: inputs_decode (6630 → 6674) keeps the Glob octets. Temporary: discharged next
      by threading Glob through inputs_decode.

## Decisions the coordinator made since 2026-11-16 (Adam may overturn)

- T2: `AccVendoredFacts` (six RO slices and layoutOk) accepted under the standing named vendored-blob
  decision; `IsBootstrapCode` accepted as `IsBootstrap`'s T2 counterpart.
- T2 plan-B interfaces (`docs/t2-remaining.md`): the InstrRep bundle (with tag, notNone and
  footprint fields), ResultsOwn and DropInstrsH; ExtendH and OkEncH without length preconditions (a
  too-large result is heap exhaustion); hAbX requires ω₇ = 0; ItemsOwn proved via SlotsOwn.
- The `proofs` gate job (#232) as the single check branch protection requires.
- Merge order after the ruleset fix: #227, #225, #219–#222, #226, #228, #194, then #229, #230,
  #231, #233, #234; #223 (CodeF) last, per the re-sync rule.

## Decisions the coordinator made (Adam may overturn)

- from_utf8: an all-inputs, frame-only theorem (c), plus an ASCII-only implication (b), under the
  logging decision. Its premises are calling-convention facts:
  - input readable, with p + len ≤ 2^32;
  - input and result disjoint from the 32-octet frame;
  - result and frame writable;
  - the [71078, +256) table readable;
  - strict address bounds.
  There is no table-contents hypothesis. The full UTF-8 spec is only for a caller that needs non-ASCII
  octets.
- Executor additions approved as additive, with no existing statement changed: `facts`, `validF`,
  `forkCheckW`, and the closed header `asm`.
- Storage keys: the four existing files are restated in stage 2, not now. An undecodable request
  reads as "absent".
- from_utf8 premises also include input length < 2^32 (a premise of a new theorem only).
- The byte-slice Debug site at 55106 gets its own named Fmt log-site hypothesis (standing decision on
  named log-site hypotheses), added only when a caller theorem needs it. "Ok ⇒ well-formed UTF-8"
  (spec (a)) is a recorded obligation, not started.
- Row 8 (Handlers A) takes `ParamStatics μ C I` ([196616]₂ = C, [196696]₈ = I) as a premise; later
  summaries' frames keep 196616…196791. The T2-inputs session proves the prologue's `apply()` stores
  (56205, 56279; needs a CodeA range, sequenced by the coordinator).
- P3 split into two stages, stage 1 after #200/#201/#204 (they force a cold rebuild anyway).
- Impl's none branch keeps only y on ☇ (#215): on panic Ψ_A keeps the checkpoint, so x needn't be
  unchanged. The final T2 statement is unchanged.
- get_call / get_some gain frame conclusions (Glob statics, memory below 196608), additively.
- Weakenings in other areas' files: OkFD drops `es.length < 128` (#214).
- `refine_t1c`: a new theorem in T1's match form; `refine_milestone` unchanged. `VendoredFactsC` =
  VendoredFacts plus the 96-octet 4046 table (step 10). DRm widened and LookupFmtOk, as named Fmt
  hypotheses. The gas cap and the n ≤ 2^21 / capBound bounds stay internal; `ReallocBig` is a new
  file. Code-fact tier T1B (29181–29675), append-only.
- Field formatters: new files only; the RO slices they read are named RO hypotheses on their lemmas
  (FmtRO unchanged).
- Restart threshold about 400k tokens. A session being replaced is interrupted first.
- GenWitnessSteps imports narrowed to 8 JAM modules (output byte-identical), so the CI split can tell
  model-only PRs apart.

## Recorded obligations (not assumptions of the final theorems)

- **T1, allocation failure ends in ☇ with no exports.** Routes:
  - thread `ExhaustsT` through about 40 lemmas;
  - or a whole-program table of allocator return sites.
- **Fmt allocation failure ends in ☇** (`ExhaustsP`, decision 12). It shares the handle_alloc_error
  path with T1's obligation.
- *(Done: **Step 10**, the vendored blob kernel-checked, #239. The memory-level RO and UTF-8
  readability premises stay with their lines.)*
- **T2, the output decode failure contract:** spec decode = none ⇒ the binary reaches 15361 or
  exhausts the heap.
- *(Done: **T2, `InputsGlob`** (decision 26), discharged in #236.)*
- *(Done in `accumulate_spec`: `ParamStatics` and row 8's `0 < 2·C·I < 2^32` are discharged from
  the prologue.)*
- **ReallocBig:** the single value units = 2^25 − 1 (two routes in the Refine README).
- **from_utf8 at 55106:** Ok ⇒ well-formed UTF-8, if that Debug site's hypothesis is to be discharged.
- **Known looseness:** ArgOk/RefOk use a single C for the Ok bound and the Exhausts budget. It can be
  fixed additively (ArgOk2) with exact gas (T1′).
