# blockviz: block import, stage by stage

`blockviz` is a test-only executable (`target/BlockViz.lean`). It writes the data for the "One block, proved" page: real JAM blocks followed through jam-lean's Υ, `JAM.importBlockWith`, one stage at a time. No module under `JAM/`, `PVM/` or `JamCrypto/` imports it.

```sh
target/scripts/fetch-jam-fuzzing.sh   # the pinned jam-fuzzing sessions (15f206d)
lake build blockviz
.lake/build/bin/blockviz docs/blockviz
```

It takes about 6 seconds. CI's `model` job runs it after the session replay and checks that the output matches the committed `docs/blockviz/*.json` byte for byte.

## The blocks

All four come from the official GP v0.8.1 fuzzer sessions (jam-conformance/jam-fuzzing `fuzz-proto/examples/0.8.1` at `15f206d`, tiny parameters). They are replayed through the target's session handler with the full crypto.

| file | block | what happens |
| --- | --- | --- |
| `ordinary.json` | `no_forks/00000002` (slot 1) | one guarantee; nothing becomes available, nothing accumulates |
| `epoch.json` | `no_forks/00000013` (slot 12) | the first epoch change: H_E is set, η rotates, γ_Z (the ring root) changes, γ_S falls back to keys (the session submits no tickets) |
| `accumulation.json` | `no_forks/00000003` (slot 2) | six assurances make core 1's report available; service 0 accumulates its two digests (gas used 1,098,139) |
| `rejected.json` | `forks/00000002` (slot 1) | rejected at the guarantees stage: `ReportsError.refineLoadTooHigh` (the session records "refine load above the work-package limits") |

The accumulation block is the first block in `no_forks` that makes a report available, so the sessions are enough and no crafted session is needed.

## What each file holds

- `block`: the header fields and the extrinsic's counts.
- `stages`: the stages in the order `importBlockWith`'s body runs them. These are header, time (τ′ and β†_H), disputes, safrole, seal, assurances, guarantees, accumulation, history, preimages, authorizations and statistics. Each stage has:
  - its GP section;
  - a summary of what it computed;
  - `changes`, the state entries (T(σ), GP §D) that differ from the state after the previous stage. Each entry has its label, its key, and its value before and after (hex, cut to 48 octets, with the length).

  Intermediate values go into the component they become: ρ†, ρ‡ and ρ′ go in C(10), β†_H in C(3) and δ‡ in the service entries. A rejected block's last stage has `status: "rejected"` and the error.
- `preStateRoot`, `postStateRoot`, `stateChanges` (the whole block's diff), `result`, `error`, `recordedResponse`.
- `pvm` (only in `accumulation.json`): a step trace of one accumulate invocation, Ψ_A of the first service in Δ+'s first round (service 0). It holds the first 400 steps and the last 40 of the 174,970. Each step has pc, instruction (the paper's mnemonic), gas before and after (gas is charged once per basic block, GP v0.8.1 §A.4), the registers it changed and, for `ecalli`, the host call's name, gas and register changes.

## Why the numbers can be trusted

`stagedImport` repeats `importBlockWith`'s body, calling the same section functions with the same arguments, so that it can keep the intermediate states. It is not trusted on its own. For every exported block, `exportBlock` fails unless:

1. the staged result equals `JAM.importBlockWith`'s, meaning the same state root and the same T(σ′), or the same `BlockError`;
2. `JAM.importBlockWith`'s answer equals the response recorded in the session: the state root, or an error.

The PVM trace comes from `traceRun`, a copy of `PVM.psiHFuel` with `PVM.runFuel` inlined that records each step. It runs on the prepared program (`PVM.Prepared.step`, which equals `PVM.Program.step` by `PVM.Prepared.step_prepare`). The export fails unless the traced run's gas used equals `JAM.accOne`'s, and its gas used and output equal `PVM.psiM`'s, on the same arguments.
