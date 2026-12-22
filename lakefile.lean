import Lake
open Lake DSL System

/-! Build configuration for the Lean model of the JAM PVM and Appendix B (Gray Paper v0.8.1).

* `lake build`           builds the model (`PVM`, `JAM`) and its theorems.
* `lake build Services`  builds the results about service binaries (proof work only).
* `lake build pvmtest`   builds and runs the vector runner over `vendor/jamtestvectors/pvm/programs`
  and `vectors/readings/pvm`.
* `lake build gascheck`  builds and runs the block gas checker over `programs/`, `gas-tests/` and
  `vectors/readings/pvm`.
* `lake build Tests.Invocation`  kernel-checks the Ψ_H / Y / Ψ_M examples.
* `lake build Tests.LogicExample`  the worked for-all-inputs proof.
* `lake build JamCrypto`, `cryptotest`, `ringtest`  the crypto in plain Lean and its vectors.
* `lake build jam-lean-target pvmrun refinegen profile`  the conformance-fuzzer target (`target/`,
  `docs/fuzz-target.md`); its tools run from `target/`.

The vectors are fetched at the pinned commit by `scripts/fetch-vectors.sh`. -/

package «jam-lean» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib PVM

/-- Appendix B and the protocol terms it needs, built on `PVM`. -/
@[default_target]
lean_lib JAM

/-- Results about specific services' deployed code, built on `JAM`. Not a default target: since
    storage-key stage 2 these proofs do not build against the current model until proof work
    resumes (`docs/whats-proven.md`); build them with `lake build Services`. -/
lean_lib Services

/-- The crypto parameter of the model in plain Lean (Ed25519, Bandersnatch IETF / Thin / Pedersen
    VRFs, the ring root and ring VRF), moved from jam-lean-target. Of the model's modules only `JAM.Model` imports it (the closed Υ,
    `JAM.importBlock`), so `lake build` builds the parts it uses; see `docs/jamcrypto.md`. -/
lean_lib JamCrypto

/-! The JAM conformance fuzzer's target (fuzzer protocol v1), in `target/`: formerly the separate
    repository jam-lean-target, merged into jam-lean (Adam, 2026-12-01). It uses only `PVM`, `JAM`
    and `JamCrypto`; no model module imports it (checked in CI). See `docs/fuzz-target.md`. -/

/-- The target's session handler, wire codec, block crafter, probes and refine answers. -/
lean_lib JamTarget where
  srcDir := "target"
  globs := #[.submodules `JamTarget]

/-- The fuzzer target: `jam-lean-target serve` (protocol on stdin/stdout), `session DIR`,
    `trace DIR…`, `craft SPEC OUTDIR`, `probe KIND INIT OUTDIR`. -/
lean_exe «jam-lean-target» where
  srcDir := "target"
  root := `Main

/-- The target's PVM differential harness (jam-lean's Ψ on jamtestvectors-format cases):
    `pvmrun check DIR`, `pvmrun run FILE|DIR…`. -/
lean_exe pvmrun where
  srcDir := "target"
  root := `PvmRun

/-- Refine vectors: `refinegen BASE-INITIALIZE.bin OUT` writes fuzzer sessions with `RefineBundle`
    (see `target/vectors/refine`). -/
lean_exe refinegen where
  srcDir := "target"
  root := `RefineGen

/-- Profiling harness (local): `profile [-n REPS] SESSION-DIR…`, `profile --prims`. -/
lean_exe profile where
  srcDir := "target"
  root := `Profile

/-- Block import, stage by stage, as JSON (`docs/blockviz.md`): `blockviz [OPTIONS] TRACE.bin`,
    `blockviz [OPTIONS] --session DIR --step N`, and `blockviz --examples OUTDIR [SESSIONS]` for the
    committed examples (from the repository root, after `target/scripts/fetch-jam-fuzzing.sh`). -/
lean_exe blockviz where
  srcDir := "target"
  root := `BlockViz

/-- JamCrypto's Ed25519 and Bandersnatch VRF vectors: `lake build cryptotest &&
    .lake/build/bin/cryptotest [DIR]`, run from the repository root (default `JamCryptoTest/vectors`). -/
lean_exe cryptotest where
  root := `JamCryptoTest

/-- The differential tests of `JamCrypto.Fast` against the reference implementations, run by
    `cryptotest` and `ringtest`. -/
lean_lib JamCryptoTestLib where
  globs := #[.submodules `JamCryptoTest]

/-- JamCrypto's ring root and ring VRF vectors: `lake build ringtest && .lake/build/bin/ringtest
    [FILE…]`, run from the repository root (default `JamCryptoTest/ring/*.txt`). -/
lean_exe ringtest where
  root := `RingTest

/-- Shared helpers of the test executables. -/
lean_lib Tests where
  globs := #[.one `Tests.Vectors, .one `Tests.Invocation, .one `Tests.LogicExample,
    .one `Tests.Blake2bTest, .one `Tests.HostGeneralTest, .one `Tests.JamJson,
    .one `Tests.KeccakTest, .one `Tests.RefineTest, .one `Tests.BlockJson,
    .one `Tests.StfRunner, .one `Tests.ReportsJson, .one `Tests.TraceState, .one `Tests.Sha512Test,
    .one `Tests.Sha256Test,
    .one `Tests.V080, .one `Tests.V080Output, .one `Tests.AuditingTest, .one `Tests.BeefyTest, .one `Tests.SegmentsTest,
    .one `Tests.GuaranteeTest, .one `Tests.BestChainTest,
    .one `Tests.SafroleHarness, .one `Tests.AccumulateHarness, .one `Tests.PvmHarness,
    .one `Tests.HistoryHarness, .one `Tests.AuthorizationsHarness, .one `Tests.StatisticsHarness,
    .one `Tests.PreimagesHarness, .one `Tests.DisputesHarness, .one `Tests.AssurancesHarness,
    .one `Tests.ReportsHarness, .one `Tests.ReadingsSign,
    .submodules `Tests.Examples]

lean_exe «pvmtest-exe» where
  root := `Tests.PvmTest
  exeName := "pvmtest"

lean_exe «codectest-exe» where
  root := `Tests.CodecTest
  exeName := "codectest"

lean_exe «acctest-exe» where
  root := `Tests.AccumulateTest
  exeName := "acctest"

/-- The companion book's worked examples: runs model functions on chosen vectors and writes
    `docs/site/examples/*.json` (`Tests/Examples.lean`; checked in CI by `scripts/check-examples.sh`). -/
lean_exe «examples-exe» where
  root := `Tests.Examples
  exeName := "examples"

lean_exe «gascheck-exe» where
  root := `Tests.GasCheck
  exeName := "gascheck"

/-- The directory holding the pinned test vectors (`pvm/` of koute/jamtestvectors). -/
def vectorDir (pkg : Package) : FilePath := pkg.dir / "vendor" / "jamtestvectors" / "pvm"

/-- Build and run an executable over the vectors; a non-zero exit fails the build. -/
def runOnVectors (exeName : Lean.Name) (args : Array String) : FetchM (Job Unit) := do
  let some exe ← findLeanExe? exeName | error s!"no executable {exeName}"
  let job ← exe.exe.fetch
  job.mapM fun exeFile => do
    let out ← IO.Process.output { cmd := exeFile.toString, args := args }
    IO.print out.stdout
    IO.eprint out.stderr
    if out.exitCode != 0 then
      error s!"{exeName} failed (exit code {out.exitCode})"

/-- Run every vector in `programs/` (status, registers, pc, gas, page-fault address, memory). -/
target pvmtest pkg : Unit := do
  runOnVectors `«pvmtest-exe» #[(vectorDir pkg / "programs").toString,
    (pkg.dir / "vectors" / "readings" / "pvm").toString]

/-- The Gray Paper v0.8.0 JAM vectors (davxy/jam-test-vectors `v0.8.0`), fetched by
    `scripts/fetch-jam-vectors.sh`. -/
def jamVectorDir (pkg : Package) : FilePath := pkg.dir / "vendor" / "jam-test-vectors"

/-- Encode every codec vector's term from its JSON, decode its `.bin` and encode it again, for the
    tiny and the full chain. -/
target codectest pkg : Unit := do
  runOnVectors `«codectest-exe»
    #[(jamVectorDir pkg / "codec" / "tiny").toString, (jamVectorDir pkg / "codec" / "full").toString]

lean_exe «trietest-exe» where
  root := `Tests.TrieTest
  exeName := "trietest"

/-- M (GP Appendix D) on every case of the trie vectors. -/
target trietest pkg : Unit := do
  runOnVectors `«trietest-exe» #[(jamVectorDir pkg / "trie" / "trie.json").toString]

lean_exe «shuffletest-exe» where
  root := `Tests.ShuffleTest
  exeName := "shuffletest"

/-- ℱ (GP Appendix F) on every case of the shuffle vectors. -/
target shuffletest pkg : Unit := do
  runOnVectors `«shuffletest-exe» #[(jamVectorDir pkg / "shuffle" / "shuffle_tests.json").toString]

lean_exe «erasuretest-exe» where
  root := `Tests.ErasureTest
  exeName := "erasuretest"

/-- ℰ_C and ℛ (GP Appendix H) on every erasure vector, tiny and full. -/
target erasuretest pkg : Unit := do
  runOnVectors `«erasuretest-exe»
    #[(jamVectorDir pkg / "erasure" / "tiny").toString, (jamVectorDir pkg / "erasure" / "full").toString]

/-- Run the accumulation STF on every accumulate vector (tiny). -/
target acctest pkg : Unit := do
  runOnVectors `«acctest-exe» #[(jamVectorDir pkg / "stf" / "accumulate" / "tiny").toString]

/-- Compare the model's ϖ^Δ against every block cost in `programs/` and `gas-tests/`. -/
target gascheck pkg : Unit := do
  runOnVectors `«gascheck-exe»
    #[(vectorDir pkg / "programs").toString, (vectorDir pkg / "gas-tests").toString,
      (pkg.dir / "vectors" / "readings" / "pvm").toString]

lean_exe «witnesscheck-exe» where
  root := `Tests.WitnessCheck
  exeName := "witnesscheck"

/-- Check that the vendored witness blob names only `Services.Witness.ids`. -/
target witnesscheck pkg : Unit := do
  runOnVectors `«witnesscheck-exe» #[(pkg.dir / "services" / "witness" / "witness-service.jam").toString]

lean_exe «witnessrun-exe» where
  root := `Tests.WitnessRun
  exeName := "witnessrun"

/-- Run the real witness binary's refine on malformed payloads (a test, not a proof). -/
target witnessrun pkg : Unit := do
  runOnVectors `«witnessrun-exe» #[(pkg.dir / "services" / "witness" / "witness-service.jam").toString]

lean_exe «bootstrapcheck-exe» where
  root := `Tests.BootstrapCheck
  exeName := "bootstrapcheck"

/-- Check the vendored bootstrap blob against the code facts and layout its proofs assume. -/
target bootstrapcheck pkg : Unit := do
  runOnVectors `«bootstrapcheck-exe» #[(pkg.dir / "services" / "bootstrap" / "jam-bootstrap-service.jam").toString]

/-- Generates the code facts, prefixes, segments and summaries of `Services/Witness` (and, with
    `--service bootstrap` first, of `Services/Bootstrap`): `lake exe genwitnesssteps code <steps>`,
    `run <steps>`, `seg …`, `chain …`, `memcpy`. -/
lean_exe genwitnesssteps where
  root := `Tests.GenWitnessSteps

/-- Development aid: `lake exe pvmtrace <vector.json> [steps]`. -/
lean_exe pvmtrace where
  root := `Tests.Trace

lean_exe «historytest-exe» where
  root := `Tests.HistoryTest
  exeName := "historytest"

/-- Run the recent-history STF (§7) on every history vector (tiny and full). -/
target historytest pkg : Unit := do
  runOnVectors `«historytest-exe» #[(jamVectorDir pkg / "stf" / "history").toString]

lean_exe «authtest-exe» where
  root := `Tests.AuthorizationsTest
  exeName := "authtest"

/-- Run the authorization STF (§8) on every authorizations vector (tiny and full). -/
target authtest pkg : Unit := do
  runOnVectors `«authtest-exe» #[(jamVectorDir pkg / "stf" / "authorizations").toString]

lean_exe «statstest-exe» where
  root := `Tests.StatisticsTest
  exeName := "statstest"

/-- Run the validator-statistics STF (§13) on every statistics vector (tiny and full). -/
target statstest pkg : Unit := do
  runOnVectors `«statstest-exe» #[(jamVectorDir pkg / "stf" / "statistics").toString]

lean_exe «preimagestest-exe» where
  root := `Tests.PreimagesTest
  exeName := "preimagestest"

/-- Run the preimage STF (§12.4) and its service statistics on every preimages vector (tiny and full). -/
target preimagestest pkg : Unit := do
  runOnVectors `«preimagestest-exe» #[(jamVectorDir pkg / "stf" / "preimages").toString]

/-- Prints a readings vector (`vectors/readings/`) with the model's output and post-state, from a
    seed holding its input and pre-state (`Tests/ReadingsGen.lean`, `scripts/gen-readings-vectors.sh`). -/
lean_exe «readingsgen-exe» where
  root := `Tests.ReadingsGen
  exeName := "readingsgen"

/-- Readings block-import sessions (`Tests/ReadingsSession.lean`): `readingssession gen SEED OUTDIR`
    writes one from a description (`scripts/gen-readings-vectors.sh`), `readingssession test [DIR…]`
    replays them through the fuzzer target's session handler. -/
lean_exe «readingssession-exe» where
  root := `Tests.ReadingsSession
  exeName := "readingssession"

/-- Replay every readings session in `vectors/readings/session` through the model. -/
target sessiontest pkg : Unit := do
  runOnVectors `«readingssession-exe» #["test", (pkg.dir / "vectors" / "readings" / "session").toString]

lean_exe «disputestest-exe» where
  root := `Tests.DisputesTest
  exeName := "disputestest"

/-- Run the disputes STF (§10) on every disputes vector (tiny and full). -/
target disputestest pkg : Unit := do
  runOnVectors `«disputestest-exe» #[(jamVectorDir pkg / "stf" / "disputes").toString]

lean_exe «assurancestest-exe» where
  root := `Tests.AssurancesTest
  exeName := "assurancestest"

/-- Run the assurances STF (§11.2) on every assurances vector (tiny and full). -/
target assurancestest pkg : Unit := do
  runOnVectors `«assurancestest-exe» #[(jamVectorDir pkg / "stf" / "assurances").toString]

lean_exe «reportstest-exe» where
  root := `Tests.ReportsTest
  exeName := "reportstest"

/-- Run the guarantees STF (§11.3–§11.5) on every reports vector (tiny and full). -/
target reportstest pkg : Unit := do
  runOnVectors `«reportstest-exe» #[(jamVectorDir pkg / "stf" / "reports").toString]

lean_exe «safroletest-exe» where
  root := `Tests.SafroleTest
  exeName := "safroletest"

/-- Run the Safrole STF (§6) on every safrole vector (tiny and full), with the crypto oracle read
    from the vectors and again with JamCrypto's ring VRF (see `Tests/SafroleTest.lean`). -/
target safroletest pkg : Unit := do
  runOnVectors `«safroletest-exe» #[(jamVectorDir pkg / "stf" / "safrole").toString]

lean_exe «tracetest-exe» where
  root := `Tests.TraceTest
  exeName := "tracetest"

/-- Import every block of each block-import trace fetched by `scripts/fetch-trace-vectors.sh`
    with Υ (`JAM.importBlockWith`), comparing the state after each block (see `Tests/TraceTest.lean`). -/
target tracetest pkg : Unit := do
  runOnVectors `«tracetest-exe» #[(pkg.dir / "vendor" / "jam-traces" / "traces").toString]

/-- Replay every readings trace in `vectors/readings/trace` (GP v0.8.1, made by the model). -/
target readingstrace pkg : Unit := do
  runOnVectors `«tracetest-exe» #["--readings", (pkg.dir / "vectors" / "readings" / "trace").toString]

/-- Development aid: replay a trace and show one step's accumulation (`Tests/TraceDebug.lean`). -/
lean_exe «tracedebug-exe» where
  root := `Tests.TraceDebug
  exeName := "tracedebug"

/-- Development aid: time Ψ_H on a long-running program (`lake exe pvmbench <vector.json> [gas]`;
    `python3 Tests/pvmbench_gen.py N [host]` writes a synthetic loop with N iterations). Not run by CI. -/
lean_exe pvmbench where
  root := `Tests.PvmBench

/-- Throughput of Blake2b-256 and Keccak-256 (4 KB and 144 KB messages). -/
lean_exe hashbench where
  root := `Tests.HashBench

/-- Ping-pong accumulation measurement (`Tests/PingPong.lean`). -/
lean_exe «pingpong-exe» where
  root := `Tests.PingPong
  exeName := "pingpong"
