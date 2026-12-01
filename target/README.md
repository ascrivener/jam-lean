# The conformance-fuzzer target

The jam-lean model as a target of the JAM conformance fuzzer, formerly the separate repository
jam-lean-target (merged into jam-lean on 2026-12-01). See [`docs/fuzz-target.md`](../docs/fuzz-target.md).
The target's tools and scripts run from this directory; build them from the repository root with
`lake build jam-lean-target pvmrun refinegen profile`.
