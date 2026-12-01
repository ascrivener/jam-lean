import Tests.PreimagesHarness

/-! The runner's entry point; the harness (parsers, checks, and the documentation of what is
    compared) is `Tests.PreimagesHarness`. Besides the davxy vectors it runs the readings vectors
    of `vectors/readings/preimages` (tiny chain; see `docs/vectors/readings-inventory.md`). -/

def main (args : List String) : IO UInt32 :=
  JAM.Tests.Stf.runSuite "preimagestest"
    (JAM.Tests.Stf.defaultDirs args "vendor/jam-test-vectors/stf/preimages" ++
      [("readings", JAM.V080.tiny080, System.FilePath.mk "vectors/readings/preimages")]) JAM.Tests.Preimages.check
