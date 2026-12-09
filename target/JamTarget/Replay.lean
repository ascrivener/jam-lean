import JamTarget.Session

/-!
# Replaying recorded sessions and block-import traces

The library side of `jam-lean-target session` and `jam-lean-target trace`, so that other
executables and tests can replay sessions and traces without going through `Main`:
`replaySessionWith` / `replayTraceWith` take the parameters and the starting session, and
`replaySession` / `replayTrace` are the command-line versions (parameters from `JAM_FUZZ_SPEC`, the
full crypto with the SRS of `loadSrs`).
-/

namespace JamTarget

open JAM

/-- The ring SRS shipped with JamCrypto (`JamCryptoTest/data`), relative to `target/`, where the
    target's tools run, and relative to the repository root. The Docker image sets `JAM_LEAN_SRS`. -/
def defaultSrsPaths : List String :=
  ["../JamCryptoTest/data/bls12-381-srs-2-11-uncompressed-zcash.bin",
   "JamCryptoTest/data/bls12-381-srs-2-11-uncompressed-zcash.bin"]

/-- The SRS for the ring root: `JAM_LEAN_SRS`, else the first of `defaultSrsPaths` that exists. -/
def loadSrs : IO JamCrypto.Ring.Srs := do
  let path ← match ← IO.getEnv "JAM_LEAN_SRS" with
    | some p => pure p
    | none => do
      let mut found := defaultSrsPaths.headD ""
      for c in defaultSrsPaths.reverse do
        if ← System.FilePath.pathExists c then found := c
      pure found
  return JamCrypto.Ring.withSelectors (← JamCrypto.Ring.Srs.load path)

/-- A fresh session with the full crypto. -/
def newSession (p : Params) : IO Session := do
  return { params := p, crypto := sessionCrypto (← loadSrs) p }

/-- The message when `JAM_FUZZ` is set without `JAM_FUZZ_SPEC`. -/
def specMissing : String :=
  "JAM_FUZZ is set but JAM_FUZZ_SPEC is not: set JAM_FUZZ_SPEC to tiny, fuzz or full " ++
  "(jam-fuzzing fuzz-proto/README.md, \"Entry Point\": targets must refuse to start without it)"

/-- The parameters of `JAM_FUZZ_SPEC`. In fuzz mode (`JAM_FUZZ` set) the variable is required, as
    the fuzzer protocol's entry point requires (jam-fuzzing `fuzz-proto/README.md`, "Entry Point":
    "When `JAM_FUZZ` is defined, the variables `JAM_FUZZ_SPEC`, `JAM_FUZZ_DATA_PATH` and
    `JAM_FUZZ_SOCK_PATH` MUST all be provided; targets MUST refuse to start if any are missing").
    Outside fuzz mode (the replay and crafting tools) it defaults to `tiny`. -/
def getParams : IO Params := do
  let fuzzMode := (← IO.getEnv "JAM_FUZZ").isSome
  let spec ← match ← IO.getEnv "JAM_FUZZ_SPEC" with
    | some s => pure s
    | none => if fuzzMode then throw (IO.userError specMissing) else pure "tiny"
  match paramsOf spec with
  | some p => return p
  | none => throw (IO.userError s!"JAM_FUZZ_SPEC must be tiny, fuzz or full, not {spec}")

/-- The tag of a response, for comparison with a recorded one. -/
def tagOf (b : List UInt8) : Nat := (b.headD 0).toNat

/-- The outcome of replaying a recorded session: responses as recorded, responses not as recorded,
    and a line for each mismatch. -/
structure SessionReplay where
  ok : Nat
  bad : Nat
  lines : List String
  deriving Inhabited

/-- Replay a recorded session (jam-fuzzing `fuzz-proto/examples`, the minifuzz format:
    `NNNNNNNN_fuzzer_*.bin` requests and `NNNNNNNN_target_*.bin` responses, unframed) through the
    session handler from `s0`, and compare each response as minifuzz does. -/
def replaySessionWith (p : Params) (s0 : Session) (dir : System.FilePath) : IO SessionReplay := do
  let files := ((← dir.readDir).map (·.fileName)).filter (·.endsWith ".bin") |>.qsort (· < ·)
  let reqs := files.filter (fun f => (f.splitOn "_fuzzer_").length == 2)
  let mut s := s0
  let mut ok := 0
  let mut bad := 0
  let mut lines : Array String := #[]
  for f in reqs do
    let idx := (f.splitOn "_").headD ""
    let some exp := files.find? (fun g => g.startsWith (idx ++ "_target_"))
      | lines := lines.push s!"{f}: no recorded response"; bad := bad + 1
    let msg ← IO.FS.readBinFile (dir / f)
    let want := (← IO.FS.readBinFile (dir / exp)).toList
    match Decoder.run (Request.decode p) msg with
    | .error e => lines := lines.push s!"{f}: cannot decode: {e}"; bad := bad + 1; break
    | .ok r =>
      let (s', resp, log) := s.handle r
      s := s'
      let got := (resp.map Response.encode).getD []
      -- As minifuzz: the message kind must match; errors match by kind only; peer info by
      -- protocol version; everything else exactly.
      let same := tagOf got == tagOf want &&
        (tagOf want == 255 || tagOf want == 0 || got == want)
      if same then ok := ok + 1
      else
        bad := bad + 1
        lines := lines.push s!"{f}: expected {exp} ({hex (want.take 33)}), got {hex (got.take 33)}"
        for l in log do lines := lines.push s!"  {l}"
  return { ok, bad, lines := lines.toList }

/-- `jam-lean-target session DIR`: replay DIR with the parameters of `JAM_FUZZ_SPEC` and the full
    crypto (`newSession`), print each mismatch and the count, and say whether every response is as
    recorded. -/
def replaySession (dir : System.FilePath) : IO Bool := do
  let p ← getParams
  let r ← replaySessionWith p (← newSession p) dir
  for l in r.lines do IO.println l
  IO.println s!"{dir}: {r.ok}/{r.ok + r.bad} responses as recorded"
  return r.bad == 0


/-- A raw state with its root: ℰ(root, ↕[(key, ↕value)]). -/
def rawStateR : Decoder (List UInt8 × RawState) := do
  return ((← Decoder.bytes 32).toList, ← rawState)

structure TraceStep where
  pre : List UInt8 × RawState
  block : Block
  post : List UInt8 × RawState

def readStep (p : Params) (path : System.FilePath) : IO TraceStep := do
  let d : Decoder TraceStep := do
    return { pre := ← rawStateR, block := ← Block.decode p, post := ← rawStateR }
  match Decoder.run d (← IO.FS.readBinFile path) with
  | .ok s => return s
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- Replay one block-import trace directory (`genesis.bin` optional, then `NNNNNNNN.bin` =
    ℰ(pre-state, block, post-state)) through the session handler from the fresh session `s00`,
    comparing every post-state root. Without `genesis.bin` it starts from the first step's
    pre-state with no ancestors. Returns (steps, matching, notes). -/
def replayTraceWith (p : Params) (s00 : Session) (dir : System.FilePath) :
    IO (Nat × Nat × List String) := do
  let files := ((← dir.readDir).map (·.fileName)).filter
    (fun f => f.endsWith ".bin" && f != "genesis.bin" && f != "report.bin") |>.qsort (· < ·) |>.toList
  let some first := files.head? | return (0, 0, ["no steps"])
  let st1 ← readStep p (dir / first)
  -- Initialize from genesis.bin when present, else from the first step's pre-state (whose header
  -- the trace does not hold: the entry is keyed by the first block's parent hash).
  let mut s := s00
  let mut notes : List String := []
  let hasGen ← (dir / "genesis.bin").pathExists
  let (initHeader, initKvs) ← if hasGen then do
      let d : Decoder (Header × List UInt8 × RawState) := do
        let h ← Header.decode p; let (r, k) ← rawStateR; return (h, r, k)
      match Decoder.run d (← IO.FS.readBinFile (dir / "genesis.bin")) with
      | .ok (h, _, k) => pure (h, k)
      | .error e => throw (IO.userError s!"{dir}/genesis.bin: {e}")
    else pure (st1.block.header, st1.pre.2)
  let (s1, resp, log) := s.handle (.initialize initHeader initKvs [])
  s := s1
  notes := notes ++ log
  match resp with
  | some (.stateRoot r) =>
    let want := if hasGen then rawStateRoot initKvs else st1.pre.1
    if r != want then notes := notes ++ [s!"Initialize: root {hex r}, expected {hex want}"]
  | _ => return (files.length, 0, notes ++ ["Initialize failed"])
  unless hasGen do
    s := { s with entries := s.entries.map fun e => { e with hash := st1.block.header.parent.toList, ancestors := [] } }
    notes := notes ++ ["no genesis.bin: started from the first step's pre-state; 𝒜 holds no earlier header"]
  let mut good := 0
  for f in files do
    let st ← readStep p (dir / f)
    -- Each step on its own: σ from the step's pre-state, keyed by the block's parent. The session
    -- of the first step keeps 𝒜 from genesis when there is one.
    let held := s.entries.any fun e =>
      e.hash == st.block.header.parent.toList && e.state.root == st.pre.1
    let s0 : Session ← if f == first || held then pure s else do
      let (sx, rx, lx) := s00.handle (.initialize st.block.header st.pre.2 [])
      match rx with
      | some (.stateRoot r) =>
        if r != st.pre.1 then notes := notes ++ [s!"{f}: pre-state not reproduced ({lx.length} notes): {String.intercalate "; " lx}"]
      | _ => notes := notes ++ [s!"{f}: pre-state cannot be decoded: {String.intercalate "; " lx}"]
      pure { sx with entries := sx.entries.map fun e =>
        { e with hash := st.block.header.parent.toList, ancestors := [] } }
    let expectReject := st.pre.1 == st.post.1
    let (s', resp, log) := s0.handle (.importBlock st.block)
    s := s'
    match resp, expectReject with
    | some (.error e), true => good := good + 1; notes := notes ++ [s!"{f}: rejected as the trace: {e}"]
    | some (.stateRoot r), false =>
      if r == st.post.1 then good := good + 1
      else
        notes := notes ++ [s!"{f}: post-state root {hex r}, expected {hex st.post.1}"] ++ log
        match s'.entries.head? with
        | some e =>
          let got := e.state.serializeList
          let exp := st.post.2
          let diff := exp.filterMap (fun (k, v) => match got.lookup k with
              | none => some s!"  missing {hex k}"
              | some v' => if v == v' then none else some s!"  differs {hex k}")
            ++ got.filterMap (fun (k, _) => if (exp.lookup k).isNone then some s!"  extra {hex k}" else none)
          notes := notes ++ diff.take 20
        | none => pure ()
    | some (.stateRoot _), true => notes := notes ++ [s!"{f}: imported a block the trace rejects"] ++ log
    | some (.error e), false => notes := notes ++ [s!"{f}: rejected a block the trace imports: {e}"]
    | _, _ => notes := notes ++ [s!"{f}: no response"] ++ log
  return (files.length, good, notes)

/-- `jam-lean-target trace DIR`: `replayTraceWith` at the parameters of `JAM_FUZZ_SPEC` and the
    full crypto (`newSession`). Returns (steps, matching, notes). -/
def replayTrace (dir : System.FilePath) : IO (Nat × Nat × List String) := do
  let p ← getParams
  replayTraceWith p (← newSession p) dir

end JamTarget
