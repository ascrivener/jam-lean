# blockviz: block import, stage by stage

`blockviz` (`target/BlockViz.lean`) follows one JAM block through jam-lean's Υ, `JAM.importBlockWith`, one stage at a time. It writes JSON for the "One block through the Gray Paper" page. No module under `JAM/`, `PVM/` or `JamCrypto/` imports it.

## Your own block

```sh
lake build blockviz
.lake/build/bin/blockviz TRACE.bin > block.json                   # a trace step
.lake/build/bin/blockviz --session DIR --step N -o block.json     # request N of a fuzzer session
```

The same with the published image, with no Lean toolchain:

```sh
docker run --rm -v "$PWD:/w:ro" ghcr.io/ascrivener/jam-lean blockviz /w/TRACE.bin > block.json
```

Then open the page and use **Open your own block** to load `block.json`. The page reads the file in the browser and uploads nothing.

Inputs:

- **A trace step** `TRACE.bin` = ℰ(pre-state, block, post-state). This is the fuzz-reports trace format, as in `vectors/readings/trace/` and the jam-fuzzing reports. The pre-state's key-values are decoded into σ (`JAM.StateDecode.decodeState`, the inverse of T, GP §D.1), and their root must equal the recorded pre-state root.
  - **Ancestors:** if the file sits in a trace directory, the headers of `genesis.bin` and of the earlier steps there become the chain's ancestors. Υ needs them for the H_P check and for lookup anchors (GP §5, §11.4).
  - **Without ancestors** (`--no-ancestors`, or a file on its own), Υ skips the H_P check, and only the block itself can be a lookup anchor. The output's `ancestors` field gives the count.
- **A fuzzer session** `--session DIR --step N`: a directory of raw fuzz-proto messages (`00000000_fuzzer_peer_info.bin`, …, as in jam-fuzzing `fuzz-proto/examples`).
  - It is replayed through the target's session handler up to request N, which must be an `import_block`.
  - The block is exported against the state the session holds for its parent.
  - The recorded `NNNNNNNN_target_*.bin` response, if present, is what the model's answer is compared with.

Options:

| option | default | meaning |
| --- | --- | --- |
| `-o FILE` | stdout | where to write the JSON |
| `--spec tiny\|fuzz\|full` | `tiny` | the chain parameters (`paramsOf`, `docs/fuzz-target.md`) |
| `--srs FILE` | `$JAM_LEAN_SRS`, else JamCrypto's SRS (`JamCryptoTest/data`, found from the repository root or `target/`) | the ring SRS (the image sets `JAM_LEAN_SRS`); without one, `blockviz` exits 2 and says so |
| `--steps N` | 400 | PVM steps recorded at the start of the trace (the last 40 are always kept) |
| `--no-ancestors` | | ignore `genesis.bin` and earlier steps next to a trace file |

The crypto is the fuzzer target's: `JAM.cryptoFor srs (ringDomainOf p)`, GP v0.8.1's Ed25519, Bandersnatch and ring VRF.

**Does the model agree with your file?** The output's `recorded` field compares Υ's answer with the one the input recorded. That is a session's response, or a trace step's post-state root. In a trace, a post-state root equal to the pre-state root means a rejected block. The field holds:

- `agrees`;
- `recorded`;
- `model`: a state root or an error, each with `kind`.

A disagreement is reported, not treated as a failure. Exit codes:

| exit code | meaning |
| --- | --- |
| 0 | the JSON was written, whether or not the model agrees with the file |
| 1 | an internal check failed (see below) |
| 2 | the input could not be read |

An error matches any recorded error, because the text of an error is not specified.

## The committed examples

```sh
target/scripts/fetch-jam-fuzzing.sh   # the pinned jam-fuzzing sessions (these examples: 15f206d)
.lake/build/bin/blockviz --examples docs/blockviz
```

It takes about 6 seconds. CI's `model` job:

- runs it after the session replay, and checks that the output matches the committed `docs/blockviz/*.json` byte for byte;
- runs the trace-file mode on `vectors/readings/trace/A31/00000001.bin`, where the model must agree;
- runs it again on a copy of that file with one bit of the post-state root flipped, where the model must report the disagreement;
- checks every output's shape with `target/scripts/check-blockviz.py`.

The image workflow runs the same trace through `docker run … blockviz`.

All four examples come from the official GP v0.8.1 fuzzer sessions (jam-conformance/jam-fuzzing `fuzz-proto/examples/0.8.1` at `15f206d`, tiny parameters; the fetch script checks that commit out in `target/vendor/jam-fuzzing-15f206d`, since the sessions at the CI pin `1b85472` were re-recorded on the `fuzz` chain). They are replayed through the target's session handler with the full crypto, and each must agree with the recorded response.

| file | block | what happens |
| --- | --- | --- |
| `ordinary.json` | `no_forks/00000002` (slot 1) | one guarantee; nothing becomes available, nothing accumulates |
| `epoch.json` | `no_forks/00000013` (slot 12) | the first epoch change: H_E is set, η rotates, γ_Z (the ring root) changes, γ_S falls back to keys (the session submits no tickets) |
| `accumulation.json` | `no_forks/00000003` (slot 2) | six assurances make core 1's report available; service 0 accumulates its two digests (gas used 1,098,139) |
| `rejected.json` | `forks/00000002` (slot 1) | rejected at the guarantees stage: `ReportsError.refineLoadTooHigh` (the session records "refine load above the work-package limits") |

The accumulation block is the first block in `no_forks` that makes a report available, so the sessions are enough and no crafted session is needed.

## What each file holds

- `format` (`"jam-lean blockviz 2"`), `id`, `label`, `source` (where the block came from), `params`, `ancestors` (the number of ancestor headers given to Υ).
- `block`: the header fields and the extrinsic's counts.
- `stages`: the stages in the order `importBlockWith`'s body runs them. These are header, time (τ′ and β†_H), disputes, safrole, seal, assurances, guarantees, accumulation, history, preimages, authorizations and statistics. Each stage has:
  - its GP section;
  - a summary of what it computed;
  - `changes`, the state entries (T(σ), GP §D) that differ from the state after the previous stage. Each entry has its label, its key, and its value before and after (hex, cut to 48 octets, with the length).

  The accumulation summary's `serviceStats` holds S(s) = (N(s), X(s), G(s)) of eq. 12.29 as `digests`, `transfers` and `gasUsed`. Some summaries hold the inputs of an equation for the page's "for this block" lines. Assurances give `|κ|` and `assurancesPerCore`, the number of assurances whose bitfield sets each core (eq. 11.16). Accumulation gives `gas`: 𝖦_T, 𝖦_A, 𝖢, Σ χ_Z and g, which is `JAM.accGasBudget`, the function `JAM.accumulate` itself uses for g = max(𝖦_T, 𝖦_A·𝖢 + Σ χ_Z) (GP v0.8.1 §12, "Final State Integration").

  Intermediate values go into the component they become: ρ†, ρ‡ and ρ′ go in C(10), β†_H in C(3) and δ‡ in the service entries. A rejected block's last stage has `status: "rejected"` and the error.
- `preStateRoot`, `postStateRoot`, `stateChanges` (the whole block's diff), `result`, `error`.
- `recorded`: the comparison with the input's recorded answer (above).
- `pvm`, when the block is imported and accumulation runs a service: a step trace of one accumulate invocation, Ψ_A of the first service in Δ+'s first round. In `accumulation.json` that is service 0, with the first 400 steps and the last 40 of the 174,970. Each step has:
  - pc and the instruction (the paper's mnemonic);
  - gas before and after (gas is charged once per basic block, GP v0.8.1 §A.4);
  - the registers it changed, and the whole register file after it;
  - for `ecalli`, the host call's name, gas and register changes.

  It also covers the whole run, not just the excerpt:

  - `hostCalls`: every host call in order. Each has its step number `n`, pc, index and name (GP v0.8.1 Appendix B; an index with no host function is named `unknown (n): ω₇ = WHAT`), gas before and after, and the status the run continues with.
  - `gasChanges`: how many steps changed the gas (174,970 steps and 34,704 changes in `accumulation.json`).
  - `gasSeries`: at most 1,200 `[step, gas]` points, evenly sampled from those changes. It always keeps `[0, gasLimit]` and `[totalSteps, gasLimit − gasUsed]`.

`target/scripts/check-blockviz.py OUT.json` checks a file's shape. For the PVM it also checks that the gas series runs from the limit to the gas left, forward in steps with gas never rising, and that the host calls are in step order within the run.

## Why the numbers can be trusted

`stagedImport` repeats `importBlockWith`'s body, calling the same section functions with the same arguments, so that it can keep the intermediate states. It is not trusted on its own. For every exported block, `blockviz` fails (exit 1) unless the staged result equals `JAM.importBlockWith`'s: the same state root and the same T(σ′), or the same `BlockError`. For the examples it also requires `JAM.importBlockWith`'s answer to equal the response recorded in the session.

The PVM trace comes from `traceRun`, a copy of `PVM.psiHFuel` with `PVM.runFuel` inlined that records each step. It runs on the prepared program (`PVM.Prepared.step`, which equals `PVM.Program.step` by `PVM.Prepared.step_prepare`). The export fails unless the traced run's gas used equals `JAM.accOne`'s, and its gas used and output equal `PVM.psiM`'s, on the same arguments.
