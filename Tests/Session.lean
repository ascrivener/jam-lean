import Tests.Craft
import JAM.StateDecode
import JAM.Guarantee

/-!
# Readings sessions: the conformance fuzzer's session format (test-only)

Ported from jam-lean-target at commit `15f6305`: the message codec subset of `JamTarget/Wire.lean`
(jam-fuzzing `fuzz-proto/fuzz-v1.asn`), the import path of `JamTarget/Session.lean` and the writer
of `JamTarget/CraftCli.lean`. Nothing under `JAM/`, `PVM/` or `JamCrypto/` imports this module.

Every message is ℰ (GP Appendix C) of a choice: one discriminant octet, then the variant.

| tag | message      | direction       |
|-----|--------------|-----------------|
| 0   | PeerInfo     | both            |
| 1   | Initialize   | fuzzer → target |
| 2   | StateRoot    | target → fuzzer |
| 3   | ImportBlock  | fuzzer → target |
| 255 | Error        | target → fuzzer |

A session directory holds the raw, unframed messages of jam-fuzzing `fuzz-proto/examples`:
`00000000_fuzzer_peer_info.bin` and `00000000_target_peer_info.bin`, `00000001_fuzzer_initialize.bin`
and `00000001_target_state_root.bin`, then per block `0000000N_fuzzer_import_block.bin` and the
model's answer `0000000N_target_state_root.bin` or `0000000N_target_error.bin`. `trace/` holds the
same blocks as fuzz-reports trace steps (`trace/genesis.bin` = ℰ(genesis header, state),
`trace/NNNNNNNN.bin` = ℰ(pre-state, block, post-state), each state ℰ(root, ↕[(key, ↕value)])), one per
accepted block. Error texts are the model's `reprStr` of its `BlockError`; a replay compares only
the message kind for errors, since the text of an error is not specified.
-/

namespace JAM.Tests.Session

open JAM JAM.Decoder JAM.Tests.Craft

/-- `Version ::= SEQUENCE { major U8, minor U8, patch U8 }`. -/
structure Version where
  major : Nat
  minor : Nat
  patch : Nat
  deriving Repr, BEq

/-- `PeerInfo`. -/
structure PeerInfo where
  fuzzVersion : Nat
  features : Nat
  jamVersion : Version
  appVersion : Version
  appName : String
  deriving Repr

def featureAncestry : Nat := 1
def featureFork : Nat := 2

abbrev RawState := List (List UInt8 × List UInt8)

/-- The requests a readings session holds. -/
inductive Request where
  | peerInfo (p : PeerInfo)
  | initialize (header : Header) (state : RawState) (ancestry : List (Nat × List UInt8))
  | importBlock (b : Block)

/-- The responses. -/
inductive Response where
  | peerInfo (p : PeerInfo)
  | stateRoot (root : List UInt8)
  | error (msg : String)

def version : Decoder Version := do
  return { major := ← fixed 1, minor := ← fixed 1, patch := ← fixed 1 }

def decPeerInfo : Decoder PeerInfo := do
  let fv ← fixed 1
  let f ← fixed 4
  let jv ← version
  let av ← version
  let name ← var
  return { fuzzVersion := fv, features := f, jamVersion := jv, appVersion := av,
           appName := String.fromUTF8? name |>.getD "" }

def rawState : Decoder RawState :=
  varSeq do return ((← bytes 31).toList, (← var).toList)

/-- Decode one request (without a length prefix). -/
def Request.decode (p : Params) : Decoder Request := do
  match ← fixed 1 with
  | 0 => return .peerInfo (← decPeerInfo)
  | 1 =>
    let h ← Header.decode p
    let s ← rawState
    let a ← varSeq (do return (← fixed 4, (← bytes 32).toList))
    return .initialize h s a
  | 3 => return .importBlock (← Block.decode p)
  | t => fail s!"unexpected request tag {t}"

open Codec in
def Version.encode (v : Version) : List UInt8 := fixed 1 v.major ++ fixed 1 v.minor ++ fixed 1 v.patch

open Codec in
def PeerInfo.encode (p : PeerInfo) : List UInt8 :=
  fixed 1 p.fuzzVersion ++ fixed 4 p.features ++ p.jamVersion.encode ++ p.appVersion.encode ++
    Codec.var p.appName.toUTF8

open Codec in
def encodeRawState (kvs : RawState) : List UInt8 :=
  varSeq (fun (k, v) => k ++ nat v.length ++ v) kvs

open Codec in
def Response.encode : Response → List UInt8
  | .peerInfo p => 0 :: p.encode
  | .stateRoot r => 2 :: r
  | .error m => 255 :: Codec.var m.toUTF8

def Response.kind : Response → String
  | .peerInfo _ => "peer_info"
  | .stateRoot _ => "state_root"
  | .error _ => "error"

open Codec in
def encodeInitialize (h : Header) (kvs : RawState) : List UInt8 :=
  1 :: (h.encode ++ encodeRawState kvs ++ nat 0)

def encodeImport (b : Block) : List UInt8 := 3 :: b.encode

def jamVersion : Version := { major := 0, minor := 8, patch := 1 }

/-- The fuzzer's PeerInfo: fuzz v1, features ancestry and fork, JAM 0.8.1. -/
def fuzzerPeerInfo : PeerInfo :=
  { fuzzVersion := 1, features := featureAncestry ||| featureFork, jamVersion,
    appVersion := { major := 0, minor := 1, patch := 0 }, appName := "jam-lean-readings" }

/-- The model's PeerInfo, with the features both peers support. -/
def ourInfo (features : Nat) : PeerInfo :=
  { fuzzVersion := 1, features, jamVersion, appVersion := { major := 0, minor := 1, patch := 0 },
    appName := "jam-lean" }

/-- A state held: σ after the block with this header, and the retained headers 𝒜 (oldest first,
    ending with this header; GP §11.4.1). -/
structure Entry where
  hash : List UInt8
  header : Header
  state : State
  ancestors : List Header

/-- One session: block import is the model's Υ, `importBlockWith` at the session's crypto. -/
structure Session where
  params : Params
  crypto : Crypto
  features : Nat := 0
  initialized : Bool := false
  entries : List Entry := []

/-- Handle one request; `none` ends the session. -/
def Session.handle (s : Session) (r : Request) : Session × Option Response :=
  match r with
  | .peerInfo p =>
    let f := p.features &&& (featureAncestry ||| featureFork)
    ({ s with features := f }, some (.peerInfo (ourInfo f)))
  | .initialize h raw _ =>
    if s.initialized then (s, none) else
    match JAM.StateDecode.decodeState s.params raw with
    | .error _ => (s, none)
    | .ok σ =>
      let e : Entry := { hash := h.hash, header := h, state := σ, ancestors := [h] }
      ({ s with initialized := true, entries := [e] }, some (.stateRoot σ.root))
  | .importBlock b =>
    let H := b.header
    match s.entries.find? (·.hash == H.parent.toList) with
    | none => (s, some (.error s!"unknown parent {hex H.parent.toList}"))
    | some par =>
      let chain : Chain := { ancestors := par.ancestors }
      match importBlockWith s.params s.crypto chain par.state b with
      | .error err => (s, some (.error (reprStr err)))
      | .ok (σ', _) =>
        let e : Entry := { hash := H.hash, header := H, state := σ',
                           ancestors := (chain.extend s.params H).ancestors }
        ({ s with entries := e :: s.entries }, some (.stateRoot σ'.root))

/-! ## Writing a session -/

def pad8 (n : Nat) : String := let s := toString n; String.ofList (List.replicate (8 - s.length) '0') ++ s

def writeBin (path : System.FilePath) (b : List UInt8) : IO Unit := IO.FS.writeBinFile path ⟨b.toArray⟩

open Codec in
def encodeStateR (σ : State) : List UInt8 := σ.root ++ encodeRawState σ.serializeList

/-- Craft and import the blocks from `σ0` on `genesis`; write the session to `out`. Returns one line
    per message pair for the README. -/
def craftSession (s0 : Session) (genesis : Header) (σ0 : State) (steps : List BlockSpec)
    (out : System.FilePath) : IO (List String) := do
  let p := s0.params
  let keys := devKeys σ0.active.length
  IO.FS.createDirAll out
  let (s, r0) := s0.handle (.peerInfo fuzzerPeerInfo)
  writeBin (out / "00000000_fuzzer_peer_info.bin") (0 :: fuzzerPeerInfo.encode)
  let some r0 := r0 | throw (IO.userError "PeerInfo refused")
  writeBin (out / "00000000_target_peer_info.bin") r0.encode
  let kvs := σ0.serializeList
  writeBin (out / "00000001_fuzzer_initialize.bin") (encodeInitialize genesis kvs)
  let (s1, r1) := s.handle (.initialize genesis kvs [])
  let some r1 := r1 | throw (IO.userError "Initialize refused")
  writeBin (out / "00000001_target_state_root.bin") r1.encode
  let mut lines := [s!"1 initialize: state_root {hex σ0.root}"]
  let mut s := s1
  let mut parent := genesis
  let mut σ := σ0
  let mut n := 2
  IO.FS.createDirAll (out / "trace")
  writeBin (out / "trace" / "genesis.bin") (genesis.encode ++ encodeStateR σ)
  for st in steps do
    let b ← match craftBlock p s.crypto keys parent σ st with
      | .ok b => pure b
      | .error e => throw (IO.userError s!"block {n - 1}: {e}")
    writeBin (out / s!"{pad8 n}_fuzzer_import_block.bin") (encodeImport b)
    let (s', r) := s.handle (.importBlock b)
    let some r := r | throw (IO.userError s!"block {n - 1}: no response")
    writeBin (out / s!"{pad8 n}_target_{r.kind}.bin") r.encode
    match r with
    | .stateRoot root =>
      let σ' := ((s'.entries.find? (·.hash == b.header.hash)).map (·.state)).getD σ
      writeBin (out / "trace" / s!"{pad8 (n - 1)}.bin") (encodeStateR σ ++ b.encode ++ encodeStateR σ')
      lines := lines ++ [s!"{n} import_block (slot {b.header.slot}): state_root {hex root}"]
      s := s'
      parent := b.header
      σ := σ'
    | .error e => lines := lines ++ [s!"{n} import_block (slot {b.header.slot}): error {e}"]
    | .peerInfo _ => pure ()
    n := n + 1
  return lines

/-! ## Replaying a session -/

/-- Replay a session directory: decode each `_fuzzer_` message in order, handle it and compare the
    answer with the recorded `_target_` message: octet for octet for a state root or PeerInfo, the
    kind only for an error. Returns the problems found. -/
def replay (s0 : Session) (dir : System.FilePath) : IO (List String) := do
  let names := ((← dir.readDir).map (·.fileName)).toList.mergeSort (· ≤ ·)
  let reqs := names.filter fun n => (n.splitOn "_fuzzer_").length == 2
  let mut s := s0
  let mut problems := []
  for rq in reqs do
    let num := (rq.splitOn "_").headD ""
    let bytes ← IO.FS.readBinFile (dir / rq)
    let r ← match Decoder.run (Request.decode s.params) bytes with
      | .ok r => pure r
      | .error e => do problems := problems ++ [s!"{rq}: cannot decode: {e}"]; break
    let (s', resp) := s.handle r
    s := s'
    let some resp := resp | problems := problems ++ [s!"{rq}: the model ended the session"]; break
    let ans := names.filter fun n => n.startsWith (num ++ "_target_")
    match ans with
    | [a] =>
      let exp := (← IO.FS.readBinFile (dir / a)).toList
      if a != s!"{num}_target_{resp.kind}.bin" then
        problems := problems ++ [s!"{rq}: the model answers {resp.kind}, recorded {a}"]
      else if resp.kind != "error" && exp != resp.encode then
        problems := problems ++ [s!"{rq}: the model's {resp.kind} differs from {a}"]
    | _ => problems := problems ++ [s!"{rq}: expected exactly one recorded answer, found {ans}"]
  return problems

end JAM.Tests.Session
