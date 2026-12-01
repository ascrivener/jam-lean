import Tests.ReportsHarness

/-! The runner's entry point; the harness (parsers, checks, and the documentation of what is
    compared) is `Tests.ReportsHarness`. Besides the davxy vectors it runs the readings vectors
    of `vectors/readings/reports` (tiny chain; see `docs/vectors/readings-inventory.md`). -/

def main (args : List String) : IO UInt32 :=
  JAM.Tests.Stf.runSuite "reportstest"
    (JAM.Tests.Stf.defaultDirs args "vendor/jam-test-vectors/stf/reports" ++
      [("readings", JAM.V080.tiny080, System.FilePath.mk "vectors/readings/reports")])
    JAM.Tests.Reports.check
