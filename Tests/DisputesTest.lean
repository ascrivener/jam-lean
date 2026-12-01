import Tests.DisputesHarness

/-! The runner's entry point; the harness (parsers, checks, and the documentation of what is
    compared) is `Tests.DisputesHarness`. Besides the davxy vectors it runs the readings vectors
    of `vectors/readings/disputes` (tiny chain; see `docs/vectors/readings-inventory.md`). -/

def main (args : List String) : IO UInt32 :=
  JAM.Tests.Stf.runSuite "disputestest"
    (JAM.Tests.Stf.defaultDirs args "vendor/jam-test-vectors/stf/disputes" ++
      [("readings", JAM.V080.tiny080, System.FilePath.mk "vectors/readings/disputes")])
    JAM.Tests.Disputes.check
