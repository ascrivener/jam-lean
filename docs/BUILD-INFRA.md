# Build infrastructure

A cold `lake build` takes about 4.5–5 h, both in CI and in a fresh cloud session. This note covers how
CI resumes a build that runs out of time, how a session starts from main's latest build, and what is
still open.

## CI: attempts that resume

- `ci.yml` calls the whole job, which lives in `build.yml` (a reusable workflow), up to three times:
  `attempt-1`, then `attempt-2` and `attempt-3`, each only if the attempt before it ran out of time.
- `scripts/ci-bounded.sh` runs each build command (the largest proofs, then `lake build`). Every build
  step must stop by `CI_DEADLINE`, 300 min after the job starts. The job limit is 355 min, which
  leaves time for the checks (about 30 min) or for saving `.lake`.
- If the deadline cuts off a build command, `ci-bounded.sh` sets `CI_TIMED_OUT=true` and exits 0. The
  attempt then:
  - skips the checks;
  - saves `.lake` under `lake-<os>-<hash>-<sha>-<run_id>-<run_attempt>-<attempt>`;
  - ends green with the output `timed_out=true`.
- The next attempt restores the newest cache for the same commit first (prefix `…-<sha>-`), then
  any cache for this toolchain.
- Only `attempt-3` running out of time fails the run. A re-run of the workflow then resumes from the
  saved cache.
- A real failure keeps its exit code and fails the attempt: a proof error, or an OOM kill (exit 137
  before the deadline).
- Runs on `main` are never cancelled, and they run one at a time (`concurrency` in `ci.yml`): each
  starts from the `.lake` the previous one saved. GitHub keeps one pending main run and drops older
  pending ones, so the latest commit is always built, but a commit that lands while another is
  pending may get no run of its own. Main always saves `.lake`. A PR
  saves only when its build did not finish, so that finished PR builds don't evict main's caches
  from the 10 GB repository cache.

## CI: the model job and the proofs

- `ci.yml` runs two lines of jobs:
  - **`model`**, on every run: tables, forbidden constructs, `lake build PVM JAM`, the kernel-checked
    examples, `scripts/CheckAxiomsModel.lean`, and every vector suite (PVM programs, gas, codec,
    trie, shuffle, erasure, the STF suites, the hash vectors, Ψ_R/Ψ_I, witnessrun and the four
    block-import traces), then the conformance-fuzzer target (`target/`, merged from jam-lean-target
    on 2026-12-01): it builds `JamTarget` and its executables and runs the target's checks from
    `target/` (the official GP v0.8.1 fuzzer sessions of jam-fuzzing, crafter replay, block-level,
    extra v0.8.1, PVM and refine vectors; see
    `docs/fuzz-target.md`). It also checks that no `PVM`, `JAM` or `JamCrypto` module imports the
    target. It restores the model's own cache (`lake-model-…`, saved by main without Services), else
    the newest full build. On main, once green, it drops Services from `.lake`, saves the cache and
    publishes `.lake` to `lake-cache` (scope `model`) for cloud sessions.
  - **the proofs** (`attempt-1..3`, `build.yml`): the largest proofs, the full `lake build`,
    `scripts/CheckAxioms.lean`, witnesscheck, bootstrapcheck and the generated-file checks, then the
    cache save and (main) the `lake-cache` publish (scope `full`).
- **`image.yml`** (separate from `ci.yml`) builds the fuzzer image from `target/Dockerfile`, checks it
  the way jam-fuzzing runs Docker targets (including the official GP v0.8.1 fuzzer sessions), and on
  `main` pushes `ghcr.io/ascrivener/jam-lean` and the transitional alias
  `ghcr.io/ascrivener/jam-lean-target` (`latest` and the short SHA, the same build), for pushes that change the model, the target's code, the image or
  its checks. `release.yml` with `image` set also publishes `vX` for a `gp-vX` tag. There is no
  jam-lean-target pin any more, so no pin-bump PRs.
- The proofs run **only on a manual run** (`workflow_dispatch`, decided 2026-11-25): pushes and PRs
  skip them, and `proofs` then passes on `model` alone. A manual run on `main` also saves the cache and
  publishes its full build to `lake-cache`. Every green main run publishes the model's build there
  too (since 2026-12-20; the proofs no longer build against the current model, so manual runs on
  main fail and stopped publishing), so `scripts/fetch-lake.sh` unpacks main's latest green build and
  `lake build` rebuilds the delta since then.
- `scripts/services-affected.py` (not called by CI now; restore it in the `changes` job to gate PRs
  on the proofs again) decides whether a PR can affect Services. A path counts when it is
  under `Services/` or `services/`, is `Services.lean` or build configuration (`lakefile.lean`,
  `lean-toolchain`, `lake-manifest.json`, `.github/`), is a script other than the model-only ones,
  or is a module that a Services module, `Tests.WitnessCheck`, `Tests.BootstrapCheck` or
  `Tests.GenWitnessSteps` imports, directly or transitively. Errors count as affected.
- In the current import graph, Services imports 15 of JAM's modules (Codec, Accumulate, Refine, …)
  and every PVM base module, but not BlockImport, Safrole, Disputes, Crypto or the other STF modules.
  Changes to those, to tests and to docs get a verdict from `model` alone.
- A PR may merge when `model` is green and the attempts are green or skipped. A PR doing proof work
  needs a green manual run on its branch first.

## Cloud sessions: start from main's latest build

Cloud sessions can't reach the Actions cache or artifacts: the proxy refuses `/actions/` API paths,
and artifact downloads need a token. They can reach GitHub release assets of this public repository
without a token. So:

- **`scripts/publish-lake.sh model|full`** has two callers, both on main only and both with
  `permissions: contents: write`:
  - `model`: the `model` job, at the end of every green main run (pushes and manual runs). Its
    `.lake` holds PVM, JAM, JamCrypto, the tests and the fuzzer target, without Services.
  - `full`: the proof attempts (`build.yml`), at the end of a green proofs run (manual runs only):
    the whole build, about 2.8 GB packed.

  It:
  - packs `.lake` as tar + zstd;
  - splits the archive into parts `lake-<sha>-<scope>.tar.zst.NN` under GitHub's 2 GiB asset limit;
  - uploads the parts to the rolling prerelease `lake-cache`;
  - then points `meta.txt` at them. `meta.txt` holds `sha`, `time`, `toolchain`, `scope` and
    `parts`.

  Which build wins: `meta.txt` only moves forward in commit time, since main's runs can overlap, and
  a commit already published is not published again unless a `full` build replaces a `model` one.
  So a model build never replaces a full build of the same or a newer commit; a model build of a
  newer commit does replace an older full one, because most sessions want the current model, and the
  next green manual run on main publishes full again. The release keeps the parts `meta.txt` named
  before, so a download in progress stays consistent, and deletes the rest. At most two builds are
  stored. Release storage is free for a public repository.
- **`scripts/fetch-lake.sh [--force]`** installs the pinned toolchain under `~/.lean` (from the Lean
  GitHub release; no elan needed) and unpacks the published `.lake`. It uses Python's `zstandard`
  if the `zstd` binary is missing. Then `lake build` rebuilds only what differs from that commit.
  - It refuses a build of another toolchain, and says which scope it got. After a `model` build,
    `lake build Services` builds Services cold (hours); a `meta.txt` without `scope` (before
    2026-12-20) is a full build.
  - The session proxy can reset a long download, so each part is downloaded to a file with
    `curl -C -` (resume), checked against the release's asset size, unpacked, then deleted.
  - Measured on a fresh clone at fef9243 (15 Nov 2026): 2 min 17 s for 2.76 GB, including one
    reset; the unpacked `.lake` is 11 GB. `lake build --no-build` then reports all 2670 jobs
    up to date, so the traces carry no runner paths.

## Profiling

From the import graph (1340 modules, 138 MB of source):

- `Services.Bootstrap.Code` is 8.3 MB, and 1008 modules depend on it transitively. Regenerating it
  rebuilds most of the project.
- `CodeA` has 278 transitive dependents, `CodeF` 218, `CodeX` 215 and `Services.Witness.Code` 147.
- The `PVM.*` base modules have about 1300 dependents each, which is expected.

Per-module build times from a full cold build (1305 modules, 18.1 h serial) are on branch
`claude/profiling-data`; the analysis is in `docs/profiling/` (#203).

- The longest import chain takes about 2 h locally (about 78 min on CI) even with unlimited cores.
  A simulation of Lake's scheduling on the import graph gives a cold build of about 125 min on 8
  cores and about 110 min on 16 or more, against about 217 min today (P6).
- Larger GitHub runners need an organization on the Team plan and are billed even for public
  repositories. At mid-November volume they would cost about $3.6k (8-core) to $6.4k (16-core) a
  month. Shortening the chain helps every runner instead.

## Handoff

State on 15 Nov 2026. Everything below is merged; nothing is in flight.

- **CI resumes and publishes** (#193). The first `lake-cache` publish came from main at fef9243.
  A fresh checkout restores it in about 2–3 min and `lake build` then rebuilds nothing.
- **`fetch-lake.sh` resumes downloads** that the session proxy resets (#211). `CLAUDE.md` tells
  sessions to run it first.
- **The CI split** (#202). The first main run after it (dd373c2):
  - `model` passed in 15 min and saved `lake-model-…` (627 MB, without Services);
  - the proofs ran as `attempt-1`, as they always do on main.
- **Fast Ψ_H** (`PVM/FastHost.lean`, now `PVM/Fast/Host.lean`; #201 inside #204). It parses and prepares the blob once per
  Ψ_H instead of at every host call. `@[csimp]` swaps it in for `psiHStar`, `psiH` and `psiM` in
  compiled code. Locally, the storage_light trace went from 300 s to 64 s.
- **Profiling**: the data are on `claude/profiling-data` and the proposal is #203.
- **Open ideas, not started:**
  - shorten the critical chain (split the 10–12 min modules on it, make the Code regeneration fan
    out less);
  - in `model`, use a narrower target than `lake build PVM JAM` if its cache misses become common.
