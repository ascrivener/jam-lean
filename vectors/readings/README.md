# Readings vectors

Test vectors that pin jam-lean's behaviour on exactly the input where two readings of the Gray
Paper v0.8.1 differ: one per upstream candidate, reading or recorded deviation where a vector is
possible. The inventory of every item, vectorisable or not, is
[`docs/vectors/readings-inventory.md`](../../docs/vectors/readings-inventory.md).

* `<format>/<id>.json` is a case in the JSON schema of the matching davxy jam-test-vectors format
  (`stf/<format>`, tiny chain), so an implementation's existing runner can read it. Only the JSON
  is given, not the `.bin` encoding. `pvm/` uses the koute jamtestvectors `pvm/programs` schema
  instead (steps with `assert`s, and `block-gas-costs` at every basic-block start).
* `trace/<id>/` holds fuzz-reports trace steps `NNNNNNNN.bin` = ℰ(pre-state, block, post-state),
  with an optional `genesis.bin`. Without one, no header is retained. They are GP v0.8.1, made by
  the model, and replayed by `lake build readingstrace` (`Tests/TraceTest.lean --readings`).
* A code candidate `C:<file>#<hash>` is filed as `C-<file with / and . as ->-<hash>`, e.g.
  `pvm/C-PVM-Blob-lean-fd03d9.json`. An item with several vectors adds `-1`, `-2`, ….
* `<format>/<id>.md` is its note: the id, the paper reference, the input, jam-lean's output and
  the other reading's output.
* The expected `output` and `post_state` come from running the model, not from hand-writing:
  `scripts/gen-readings-vectors.sh` runs `readingsgen` (`Tests/ReadingsGen.lean`) on each seed in
  `Tests/readings-seeds/<format>/<id>.json` (input and pre-state only; for `pvm`, the program and
  steps with empty `assert`s); `--check` compares.
* The `disputes`, `assurances` and `reports` vectors carry real Ed25519 signatures. Their seeds hold
  the placeholders `"sign"` (sign the message the model checks, under the key it checks it against)
  and `"sign:bad"` (sign it under another key); `readingsgen` signs them with the JIP-5
  development keys of the davxy tiny vectors' validators (`Tests/ReadingsSign.lean`) and checks
  every signature with JamCrypto's GP v0.8.1 Ed25519, so the expected error is the one a real
  verifier gives. Most of them make two conditions fail at once and pin which one is reported:
  `scripts/make_signed_readings_seeds.py` writes these seeds and notes from the davxy vectors, and
  its `--verify` checks that each of the two conditions also fails alone, with its own error.
  (The STF runners still check signatures with their oracle, which rejects every signature
  exactly when the expected error is `bad_signature`.)
* CI runs them with the davxy and koute vectors: `lake build preimagestest`, `lake build historytest`, `lake build disputestest`, `lake build assurancestest`, `lake build reportstest`, `lake build authtest`, `lake build safroletest`,
  `lake build pvmtest`, `lake build gascheck` and `lake build readingstrace`.

These vectors record what jam-lean does. Where the paper is ambiguous, another implementation's
different output is evidence for an upstream report, not necessarily a bug.
