import Tests.SafroleHarness

/-! The runner's entry point; the harness (parsers, checks, and the documentation of what is
    compared) is `Tests.SafroleHarness`. The tiny chain also runs the readings vectors of
    `vectors/readings/safrole`, with the tiny vectors' oracle (see `docs/vectors/readings-inventory.md`). -/

open JAM.Tests in
def main (args : List String) : IO UInt32 := do
  let base : System.FilePath := args.headD "vendor/jam-test-vectors/stf/safrole"
  let mut code : UInt32 := 0
  for (label, params) in [("tiny", JAM.V080.tiny080), ("full", JAM.V080.full080)] do
    let dir := base / label
    let mut o : Safrole.Oracle := {}
    for f in ← PVM.Tests.jsonFiles dir do
      match o.add params (← PVM.Tests.readJson f) with
      | .ok o' => o := o'
      | .error e => IO.eprintln s!"oracle {f}: {e}"; return 1
    let dirs := [(label, params, dir)] ++
      (if label == "tiny" then [("readings", params, System.FilePath.mk "vectors/readings/safrole")] else [])
    let r ← Stf.runSuite "safroletest" dirs (Safrole.check o.crypto) Safrole.known
    if r != 0 then code := r
  return code
