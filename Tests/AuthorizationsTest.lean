import Tests.AuthorizationsHarness

/-! The runner's entry point; the harness (parsers, checks, and the documentation of what is
    compared) is `Tests.AuthorizationsHarness`. Besides the davxy vectors it runs the readings
    vectors of `vectors/readings/authorizations` (tiny chain; see `docs/vectors/readings-inventory.md`). -/

def main (args : List String) : IO UInt32 :=
  JAM.Tests.Stf.runSuite "authtest"
    (JAM.Tests.Stf.defaultDirs args "vendor/jam-test-vectors/stf/authorizations" ++
      [("readings", JAM.V080.tiny080, System.FilePath.mk "vectors/readings/authorizations")])
    JAM.Tests.Authorizations.check
