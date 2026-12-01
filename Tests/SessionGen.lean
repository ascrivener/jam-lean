import Tests.Session
import JAM.Model

/-!
# `sessiongen SEED OUTDIR`: a readings session from a description (test-only)

Reads a session description (`Tests/readings-seeds/session/<id>.txt`), builds the genesis state
(`JAM.Tests.Craft.genesis`, then the edits), crafts each block with the dev keys and imports it with
the model's Υ (`importBlockWith` at `JAM.cryptoFor srs 512`, the tiny chain's ring domain), and
writes the session (`JAM.Tests.Session.craftSession`) and `messages.txt`, one line per message with
the model's answer. The expected answers therefore come from the model.

The description, one directive per line, `#` comments (adapted from jam-lean-target's `craft`
format; data inline in hex instead of file paths):

```
service S CODEHASH BALANCE   genesis: a service account
solicit S DATA               genesis: service S solicits the preimage DATA
block                        start a block (on top of the previous accepted one)
slot N                       H_T (default τ + 1)
assure V BITS                an assurance by validator V, BITS one 0/1 per core
preimage S DATA              a preimage for service S
```
-/

open JAM JAM.Tests.Craft JAM.Tests.Session

def unhex (s : String) : Except String (List UInt8) := do
  let s := if s.startsWith "0x" then (s.drop 2).toString else s
  let cs := s.toList
  if cs.length % 2 != 0 then throw s!"odd hex length: {s}"
  let dig (c : Char) : Except String Nat :=
    if c.isDigit then pure (c.toNat - '0'.toNat)
    else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then pure (c.toLower.toNat - 'a'.toNat + 10)
    else throw s!"bad hex digit {c}"
  let rec go : List Char → Except String (List UInt8)
    | a :: b :: rest => do return UInt8.ofNat (16 * (← dig a) + (← dig b)) :: (← go rest)
    | _ => pure []
  go cs

def num (w : String) : Except String Nat :=
  match w.toNat? with | some n => .ok n | none => .error s!"not a number: {w}"

/-- Parse a description into genesis edits and block specs. -/
def parseSpec (text : String) : Except String (List GenesisEdit × List BlockSpec) := do
  let mut edits : List GenesisEdit := []
  let mut specs : List BlockSpec := []
  for raw in text.splitOn "\n" do
    let line := ((raw.splitOn "#").headD "").trimAscii.toString
    if line.isEmpty then continue
    let ws := (line.splitOn " ").filter (· ≠ "")
    let upd (f : BlockSpec → Except String BlockSpec) : Except String (List BlockSpec) := do
      match specs.getLast? with
      | none => throw s!"'{line}' before any 'block'"
      | some b => return specs.dropLast ++ [← f b]
    match ws with
    | ["service", s, h, b] => edits := edits ++ [.service (← num s) (← unhex h) (← num b)]
    | ["solicit", s, d] => edits := edits ++ [.solicit (← num s) (← unhex d)]
    | ["block"] => specs := specs ++ [({} : BlockSpec)]
    | ["slot", n] => let n ← num n; specs ← upd fun b => pure { b with slot := some n }
    | ["assure", v, bits] =>
      let v ← num v
      specs ← upd fun b => pure { b with assurances := b.assurances ++ [(v, bits.toList.map (· == '1'))] }
    | ["preimage", s, d] =>
      let s ← num s; let d ← unhex d
      specs ← upd fun b => pure { b with preimages := b.preimages ++ [(s, d)] }
    | _ => throw s!"cannot parse '{line}'"
  return (edits, specs)

/-- The tiny chain of the readings sessions. -/
def params : Params := Params.tiny

def loadCrypto : IO Crypto := do
  let srs ← JamCrypto.Ring.Srs.load "JamCryptoTest/data/bls12-381-srs-2-11-uncompressed-zcash.bin"
  return JAM.cryptoFor srs (JamCrypto.Ring.domainSize 6)

def main (args : List String) : IO UInt32 := do
  let [seed, out] := args | IO.eprintln "usage: sessiongen SEED OUTDIR"; return 2
  let (edits, specs) ← match parseSpec (← IO.FS.readFile seed) with
    | .ok x => pure x
    | .error e => IO.eprintln s!"{seed}: {e}"; return 1
  let c ← loadCrypto
  let σ0 ← match edits.foldlM GenesisEdit.apply (genesis params c 6) with
    | .ok σ => pure σ
    | .error e => IO.eprintln s!"{seed}: {e}"; return 1
  let lines ← craftSession { params, crypto := c } genesisHeader σ0 specs out
  IO.FS.writeFile (out / "messages.txt") (String.intercalate "\n" lines ++ "\n")
  IO.println s!"wrote {out} ({specs.length} blocks)"
  return 0
