import Tests.Session
import JAM.Model

/-!
# `sessiontest [DIR …]`: replay the readings sessions (test-only)

Replays every session under each DIR (default `vectors/readings/session`) through the model's Υ
(`JAM.Tests.Session.replay`, at `JAM.cryptoFor srs 512`) and checks that each answer is the one
recorded.
-/

open JAM JAM.Tests.Session

def main (args : List String) : IO UInt32 := do
  let roots := if args.isEmpty then ["vectors/readings/session"] else args
  let srs ← JamCrypto.Ring.Srs.load "JamCryptoTest/data/bls12-381-srs-2-11-uncompressed-zcash.bin"
  let c := JAM.cryptoFor srs (JamCrypto.Ring.domainSize 6)
  let mut total := 0
  let mut failed := 0
  for root in roots do
    let dirs := ((← System.FilePath.readDir root).filter (·.path.toString != "")).toList
    for d in dirs.mergeSort (·.fileName ≤ ·.fileName) do
      if !(← d.path.isDir) then continue
      total := total + 1
      let problems ← replay { params := Params.tiny, crypto := c } d.path
      if problems.isEmpty then IO.println s!"ok   {d.path}"
      else
        failed := failed + 1
        IO.println s!"FAIL {d.path}"
        for p in problems do IO.println s!"     {p}"
  IO.println s!"sessiontest: {total - failed} of {total} sessions pass"
  return if failed == 0 then 0 else 1
