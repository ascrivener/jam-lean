# GP v0.8.1 vectors: handoff (branch `claude/v081-vectors`, not for merge yet)

Written 2026-11-30, when the session that ran the v0.8.1 vectors was archived. This branch holds the
work for jam-lean's pin of the GP v0.8.1 test vectors. That pin waits until
jam-conformance/jam-test-vectors#117 (draft, "feedback welcome") merges upstream: Adam's rule is
"run now, pin on merge".

## State at af66762 (#117's head on 2026-11-30)

Everything passes on this branch. Codec 15/15 tiny and full. Trie, shuffle and erasure. History,
authorizations, statistics, preimages, disputes 40/42 and assurances 11/11, tiny and full. Reports
60/64. Safrole 25/29 with the oracle and with JamCrypto's ring VRF. Accumulate 72/72 (tiny only).
Traces 1000/1000 blocks with the post-state matching, and every raw state round-tripping. No model
bug was found.

Every failure under main's harnesses came from the harnesses themselves, which were wired for
v0.8.0. The single real discrepancy was the tiny chain's 𝖦_A and 𝖦_I, settled by Adam
(2026-11-30): `Params.tiny` keeps 10,000,000 and 50,000,000, citing #117's CHANGELOG for #587
("the tiny values do not change"). That change is on this branch.

## What this branch changes

* `scripts/fetch-jam-vectors.sh` and `scripts/fetch-trace-vectors.sh` read
  jam-conformance/jam-test-vectors at `REV` (currently af66762, #117's head).
* `JAM/Params.lean`: `Params.tiny` gets `reportAccGas := 10000000` and
  `packageAuthGas := 50000000`, with a docstring. The companion `Primitives` chapter gets two table
  rows and a paragraph (tiny now meets 𝖦_T ≥ 𝖦_A·𝖢).
* Test harnesses, all test-only:
  * `Tests/CodecTest.lean`: the `from080` anchor conversion is dropped, and the chains are
    `Params.tiny` and `Params.full`.
  * `Tests/StfRunner.lean` and `Tests/AccumulateTest.lean`: `Params.tiny` and `Params.full` in
    place of `V080.tiny080` and `V080.full080`.
  * `Tests/AccumulateHarness.lean` reads `supervisor`, `supervisor_creation_slot` and
    `supervisor_balance` from the vectors. The old shim set `supervisor := id`, which made 19
    accumulate vectors fail.
  * `Tests/SafroleTest.lean`: `Ring.crypto … .v081 (dom081 := domainSize V) (rd := .vectors)`.
    The tiny vectors size the ring by V = 6, which is domain 512; #117 `stf/safrole/README.md`
    line 28.
  * `Tests/TraceTest.lean`:
    * steps decode with `TraceState.step` and no `upgradeRaw`;
    * `blockImportSuspended := false`;
    * the oracle's Y is `Bandersnatch.Thin.vrfOutput` (Draft 35), not the v0.8.0 `octetOutput`;
    * the chain is `Params.tiny`.

## Steps once #117 merges

1. Set `REV` in both fetch scripts to #117's merge commit. Re-run every suite and all 8 traces;
   allow about 2.5 minutes for the traces.
2. Remove the stale deviation lists:
   * assurances' two #562 entries (`assurance_with_bad_attestation_parent-1`, tiny and full);
   * accumulate's `bless_from_non_manager-1` and `-2`;
   * TraceTest's GP 0.8.0 `knownDeviations` (fuzzy and fuzzy_light), which no longer trigger.
3. CI (`.github/workflows/ci.yml`):
   * run `acctest` instead of only building it, since the accumulate vectors are v0.8.1 programs;
   * fetch all 8 traces;
   * rename the "v0.8.0" step names.
4. Docs:
   * `docs/gp-v0.8.1-migration.md`: close "Suspended until v0.8.1 vectors";
   * update the CLAUDE.md rule "v0.8.0 vectors until v0.8.1 vectors exist";
   * README result tables;
   * consider whether `Tests/V080.lean` can go.
5. Open the jam-lean PR. Then, the same day, open the jam-lean-target pin bump, since `Params.tiny`
   is in `JAM/`. Then open jam-rs-verified's own `jam-vectors` pin PR, separately.
6. Expect jam-lean-target's `#117` trace replay to reach 1000/1000 once its pin includes
   `Params.tiny`. On 2026-11-30, without it, the result was: fallback, safrole and preimages
   100/100; storage 93; storage_light 96; preimages_light 99; fuzzy 196/200; fuzzy_light 159/200.

## Drafts for Adam (not posted; he decides whether to post)

To davxy, on jam-test-vectors#117:

> 1. **Tiny chainspec gas and size limits.** The CHANGELOG (#587) says "The tiny values do not
>    change", and the tiny vectors behave as if 𝖦_A = 10,000,000 and 𝖦_I = 50,000,000 (e.g.
>    reports `too_high_auth_gas-1` and `too_high_work_report_gas-1`, and accumulate's round split in
>    `service_reads_transfers_before_work_digests-1`). But the README's tiny chainspec doesn't list
>    𝖦_A or 𝖦_I. Could it list them, and 𝖶_A too? v0.8.1 (#557) raised full 𝖶_A to 196,608. Is
>    tiny's 64,000 or 196,608? No vector currently depends on it.
> 2. **Ring size for tiny.** `stf/safrole/README.md` says ring_size = 6 for tiny (a 512-point
>    domain). Could the top-level README's tiny chainspec say this too, since it decides γ_Z?

On jam-fuzzing issue 215:

> 3. **Ring size for the `fuzz` profile.** The issue gives 255 genesis validators (3C) and lets
>    designates resize the set to {6, …, 255}, but doesn't say how the Bandersnatch ring is sized.
>    The v0.8.1 test vectors size it by the chain's validator count (6 for tiny, 1023 for full). We
>    assume `fuzz` uses ring_size = 255, i.e. a 512-point domain, fixed for the run even when the set
>    is resized. Is that right?

## Observation for `docs/upstream-candidates.md` (with the pin PR)

`Params.fuzz` (jam-fuzzing issue 215) does not meet the paper's guidance that 𝖦_T be no smaller than
𝖦_A·𝖢: 47,000,000 · 85 = 3,995,000,000 > 𝖦_T = 875,000,000. This is an observation about the test
profile, not a gap in the paper. The companion's `Primitives` chapter already notes it.

## Related, already merged

* jam-lean #368 (`Params.fuzz`) and #369 (`JAM.cryptoFor srs dom`; `JAM.crypto` = it at 2048).
* jam-lean-target #62: `JAM_FUZZ_SPEC=fuzz`; validators 3𝖢; session crypto
  `cryptoFor srs (domainSize V)`; pin de9fc64. Image published.
