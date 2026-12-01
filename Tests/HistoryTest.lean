import Tests.HistoryHarness

/-! The runner's entry point; the harness (parsers, checks, and the documentation of what is
    compared) is `Tests.HistoryHarness`. Besides the davxy vectors it runs the readings vectors
    of `vectors/readings/history` (tiny chain; see `docs/vectors/readings-inventory.md`). -/

def main (args : List String) : IO UInt32 :=
  JAM.Tests.Stf.runSuite "historytest"
    (JAM.Tests.Stf.defaultDirs args "vendor/jam-test-vectors/stf/history" ++
      [("readings", JAM.V080.tiny080, System.FilePath.mk "vectors/readings/history")]) JAM.Tests.History.check
