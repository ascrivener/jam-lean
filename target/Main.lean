import JamTarget.Replay
import JamTarget.Probe

/-!
# `jam-lean-target`

* `jam-lean-target serve` — the fuzzer protocol on stdin/stdout, one session per process. Each
  message is framed by its length as a 32-bit little-endian integer. A Unix-socket listener (e.g.
  `socat UNIX-LISTEN:$JAM_FUZZ_SOCK_PATH,fork EXEC:'jam-lean-target serve'`) gives each fuzzer
  connection a fresh process, which is the protocol's session lifetime. Lean's core and Std have
  no Unix-domain sockets.
* `jam-lean-target session DIR` — replay a recorded session (jam-fuzzing `fuzz-proto/examples`,
  the minifuzz format: `NNNNNNNN_fuzzer_*.bin` requests and `NNNNNNNN_target_*.bin` responses,
  unframed) and compare each response as minifuzz does.
* `jam-lean-target trace DIR …` — import block-import traces (`genesis.bin` optional, then
  `NNNNNNNN.bin` = ℰ(pre-state, block, post-state)) through the same session handler and compare
  every post-state root.
* `jam-lean-target craft SPEC OUTDIR` — craft valid blocks signed with the JIP-5 development keys
  from a text description and write them as a recorded session with the model's answers
  (`JamTarget.CraftCli`).
* `jam-lean-target probe KIND INIT OUTDIR` — the block-level probe KIND (`control`, `f4`, `f4b`, `f6`,
  see `JamTarget.Probe`) on the genesis of the `Initialize` message INIT, written as by `craft`.

`JAM_FUZZ_SPEC` (`tiny`, `fuzz` or `full`) selects the parameters. With `JAM_FUZZ` set (fuzz mode) it
is required and the target refuses to start without it, as the fuzzer protocol requires; otherwise
it defaults to `tiny`.
-/

open JAM JamTarget

def readExact (h : IO.FS.Stream) (n : Nat) : IO (Option ByteArray) := do
  let mut acc := ByteArray.empty
  while acc.size < n do
    let chunk ← h.read (n - acc.size).toUSize
    if chunk.isEmpty then return none
    acc := acc ++ chunk
  return some acc

def le32 (n : Nat) : ByteArray := ⟨(PVM.Num.encodeLE 4 n).toArray⟩

def logErr (lines : List String) : IO Unit := do
  let e ← IO.getStderr
  for l in lines do e.putStrLn s!"[jam-lean] {l}"
  e.flush

def serve : IO UInt32 := do
  let p ← getParams
  let i ← IO.getStdin
  let o ← IO.getStdout
  let mut s ← newSession p
  repeat
    let some len ← readExact i 4 | break
    let n := PVM.Num.decodeLE len.toList
    let some msg ← readExact i n | logErr ["truncated message"]; break
    match Decoder.run (Request.decode p) msg with
    | .error e => logErr [s!"malformed message: {e}"]; break
    | .ok r =>
      let (s', resp, log) := s.handle r
      logErr log
      s := s'
      match resp with
      | none => break
      | some r =>
        let bytes : ByteArray := ⟨r.encode.toArray⟩
        o.write (le32 bytes.size ++ bytes)
        o.flush
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["serve"] | [] => serve
  | "session" :: dirs =>
    let mut allOk := true
    for d in dirs do
      if !(← replaySession d) then allOk := false
    return if allOk then 0 else 1
  | "trace" :: dirs =>
    let mut allOk := true
    for d in dirs do
      let (n, g, notes) ← replayTrace d
      IO.println s!"{d}: {g}/{n} steps as the trace"
      for l in notes do IO.println s!"  {l}"
      if g != n then allOk := false
    return if allOk then 0 else 1
  | ["craft", spec, out] =>
    let p ← getParams
    let (init, specs) ← CraftCli.parseSpec p (← IO.FS.readFile spec)
    let some init := init | IO.eprintln "craft: no 'init'"; return 2
    let (h, kvs) ← CraftCli.readInitialize p init
    let σ ← CraftCli.decodeState p kvs
    let c ← CraftCli.craftSession (← newSession p) h σ specs out
    for (hh, r) in c.steps do
      IO.println s!"block {hex hh}: {match r with | .stateRoot x => s!"root {hex x}" | .error e => s!"ERROR {e}" | _ => "?"}"
    IO.println s!"signatures valid (JamCrypto): {c.sigsOk}"
    return if c.sigsOk && c.steps.all (fun (_, r) => match r with | .stateRoot _ => true | _ => false) then 0 else 1
  | ["probe", kind, init, out] =>
    let p ← getParams
    let (h, kvs) ← CraftCli.readInitialize p init
    let σ ← CraftCli.decodeState p kvs
    let (σ', specs) ← match Probe.build p σ h kind with
      | .ok x => pure x
      | .error e => IO.eprintln e; return 2
    let c ← CraftCli.craftSession (← newSession p) h σ' specs out
    for (hh, r) in c.steps do
      IO.println s!"block {hex hh}: {match r with | .stateRoot x => s!"root {hex x}" | .error e => s!"ERROR {e}" | _ => "?"}"
    IO.println s!"signatures valid (JamCrypto): {c.sigsOk}"
    match c.post.serviceStats.get? Probe.probeService with
    | some st => IO.println s!"π_S[{Probe.probeService}].accumulation (count, transfers, gas) = {st.accumulation}"
    | none => IO.println s!"π_S[{Probe.probeService}]: none"
    IO.println s!"service {Probe.probeService} last accumulation slot: {(c.post.accounts.get? Probe.probeService).map (·.lastAcc)}"
    return 0
  | _ =>
    IO.eprintln "usage: jam-lean-target [serve | session DIR … | trace DIR … | craft SPEC OUTDIR | probe KIND INIT OUTDIR]"
    return 2
