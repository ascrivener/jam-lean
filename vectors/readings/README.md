# Readings vectors

Test vectors that pin jam-lean's behaviour on exactly the input where two readings of the Gray
Paper v0.8.1 differ: one per upstream candidate, reading or recorded deviation where a vector is
possible. The inventory of every item, vectorisable or not, is
[`docs/vectors/readings-inventory.md`](../../docs/vectors/readings-inventory.md).

* `<format>/<id>.json` is a case in the JSON schema of the matching davxy jam-test-vectors format
  (`stf/<format>`, tiny chain), so an implementation's existing runner can read it. Only the JSON
  is given, not the `.bin` encoding. `pvm/` uses the koute jamtestvectors `pvm/programs` schema
  instead (steps with `assert`s, and `block-gas-costs` at every basic-block start).
* `session/<id>/` is a block-import session in the conformance fuzzer's format (jam-fuzzing
  `fuzz-proto/examples`, raw unframed messages): `00000000_fuzzer_peer_info.bin` (PeerInfo
  "jam-lean-craft"), `00000001_fuzzer_initialize.bin` (the genesis header and state), one
  `0000000N_fuzzer_import_block.bin` per block, and the model's answer to each
  (`_target_peer_info`, `_target_state_root`, `_target_error`). `trace/` holds the accepted blocks
  as fuzz-reports trace steps, `messages.txt` lists the answers, and the crafter's own
  `signatures.txt`, `expected_state.bin` and `last_header_hash.txt` come with them. A reading gets
  a session whenever a block can tell the readings apart (CLAUDE.md, "Every reading gets a
  vector"). The blocks are crafted, signed with the JIP-5 dev keys and imported by the fuzzer
  target's crafter (`JamTarget.Craft`, `JamTarget.CraftCli.craftSession`), on a genesis of 6
  dev-key validators (tiny chain) built by `Tests/ReadingsSession.lean`, which also resolves a
  `guarantee` directive into a signed guarantee anchored on the chain crafted so far, and named
  reports (`report`) into guarantees, bad verdicts and culprits. Errors match by kind
  only, since the text of an error is not specified.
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
  steps with empty `assert`s); `--check` compares. Sessions come from
  `readingssession gen` (`Tests/ReadingsSession.lean`) on `Tests/readings-seeds/session/<id>.txt`.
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
  `lake build pvmtest`, `lake build gascheck`, `lake build readingstrace` and `lake build sessiontest`
  (each session replayed through the target's session handler, `Tests/ReadingsSession.lean`).

These vectors record what jam-lean does. Where the paper is ambiguous, another implementation's
different output is evidence for an upstream report, not necessarily a bug.
