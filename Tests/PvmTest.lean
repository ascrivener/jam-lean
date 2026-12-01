import Tests.PvmHarness

/-! The runner's entry point; the harness (parsers, checks, and the documentation of what is
    compared) is `Tests.PvmHarness`. -/

open PVM.Tests in
def main (args : List String) : IO UInt32 := do
  let dirs := if args.isEmpty then ["vendor/jamtestvectors/pvm/programs"] else args
  let mut ok := true
  for dir in dirs do
    let files ← jsonFiles dir
    let mut failed : Array String := #[]
    for f in files do
      let j ← readJson f
      match runVector j with
      | .ok () => pure ()
      | .error e =>
        IO.eprintln s!"FAIL {f.fileName.getD ""}: {e}"
        failed := failed.push (f.fileName.getD "")
    IO.println s!"pvmtest {dir}: {files.size - failed.size} of {files.size} vectors pass"
    if !failed.isEmpty || files.size == 0 then ok := false
  return if ok then 0 else 1
