import Tests.AssurancesHarness

/-! The runner's entry point; the harness (parsers, checks, and the documentation of what is
    compared) is `Tests.AssurancesHarness`. Besides the davxy vectors it runs the readings vectors
    of `vectors/readings/assurances` (tiny chain; see `docs/vectors/readings-inventory.md`). -/

def main (args : List String) : IO UInt32 :=
  JAM.Tests.Stf.runSuite "assurancestest"
    (JAM.Tests.Stf.defaultDirs args "vendor/jam-test-vectors/stf/assurances" ++
      [("readings", JAM.V080.tiny080, System.FilePath.mk "vectors/readings/assurances")])
    JAM.Tests.Assurances.check
    JAM.Tests.Assurances.knownDeviations
