import Tests.PreimagesHarness
import Tests.HistoryHarness
import Tests.SafroleHarness
import Tests.AuthorizationsHarness
import Tests.DisputesHarness
import Tests.PvmHarness
import Tests.ReadingsSign
import JAM.Model

/-!
# Expected outputs for the readings vectors (`lake build readingsgen-exe`)

`readingsgen <format> <seed.json>` reads a seed (a davxy jam-test-vectors STF case with `input`
and `pre_state` only), runs the model's transition on it and prints the whole case, with `output`
and `post_state` as the model computes them, in the davxy JSON schema of that format. The
readings vectors in `vectors/readings/` are made this way (`scripts/gen-readings-vectors.sh`), so
their expected outputs are jam-lean's, not hand-written; the STF runners then check them like
any other vector.

Formats: `preimages` (§12.4, `JAM.preimages`, with π_S' of §13.2), `history` (§7,
`JAM.recentHistory`), `authorizations` (§8, `JAM.authorizations`; φ' = φ), `safrole` (§6,
`JAM.safrole`; its seeds are rejected before any proof is verified, so the crypto parameter accepts
nothing, and the runner checks them with the vectors' oracle and with JamCrypto's ring VRF) and
`disputes` (§10, `JAM.disputesTransition`), `assurances` (§11.2, `JAM.assurances`) and `reports`
(§11.3–§11.5, `JAM.guarantees`), whose seeds may carry signature placeholders that are signed with
the development keys (`Tests.ReadingsSign`) and whose signatures are checked with JamCrypto's GP
v0.8.1 Ed25519 (`JAM.cryptoFor`); their seeds must be rejected, and a seed the model accepts is
refused; for all of these the tiny chain's parameters are used (`JAM.V080.tiny080`); and
`pvm` (Appendix A, `PVM.psi`), whose seed is a koute pvm vector whose `assert` steps may be empty:
the steps run as `PVM.Tests.runVector` runs them, each `assert` is filled from the machine state
after the preceding `run`, and `block-gas-costs` lists ϱ^Δ (GP eq. `gascostforblock`) at every
basic-block start ϖ.
-/

namespace JAM.Tests.ReadingsGen

open Lean (Json)
open PVM.Tests (field natField intField bytesOf die readJson)
open JAM.Tests.Json
open JAM.Tests.Stf (hexS)

def hexJ (b : List UInt8) : Json := Json.str s!"0x{hexS b}"

/-- The post-state accounts in the davxy preimages schema: each pre-state account's preimages,
    and its requests at the pre-state's request keys (the model keys requests by hash, so the keys
    come from the pre-state; the preimages transition adds no request keys). -/
def accountsJson (preJ : Json) (d : Accounts) : Except String Json := do
  let as ← (← arr preJ "accounts").mapM fun e => do
    let s ← natField e "id"
    let a := d.getD s default
    let keys ← (← arr (← field e "data") "preimage_requests").mapM fun r => do
      let k ← field r "key"
      return ((← hexField k "hash").toList, ← natField k "length")
    let blobs := a.preimages.toList.map fun (h, b) => Json.mkObj [("hash", hexJ h), ("blob", hexJ b)]
    let reqs := keys.toList.map fun (h, z) =>
      Json.mkObj [("key", Json.mkObj [("hash", hexJ h), ("length", z)]),
                  ("value", Lean.Json.arr (((a.requestGet h z).getD []).map (fun (t : Nat) => (Lean.toJson t))).toArray)]
    return Json.mkObj [("id", s), ("data", Json.mkObj [("preimage_blobs", Lean.Json.arr blobs.toArray),
                                                        ("preimage_requests", Lean.Json.arr reqs.toArray)])]
  return Lean.Json.arr as

def recordJson (r : ServiceRecord) : Json :=
  Json.mkObj [("provided_count", r.provided.1), ("provided_size", r.provided.2),
              ("refinement_count", r.refinement.1), ("refinement_gas_used", r.refinement.2),
              ("imports", r.imports), ("extrinsic_count", r.xtCount), ("extrinsic_size", r.xtSize),
              ("exports", r.exports), ("accumulate_count", r.accumulation.1),
              ("accumulate_transfer_count", r.accumulation.2.1),
              ("accumulate_gas_used", r.accumulation.2.2)]

def preimagesCase (j : Json) : Except String Json := do
  let pre ← field j "pre_state"
  let i ← field j "input"
  unless (← arr pre "statistics").isEmpty do die "non-empty prior service statistics are not handled"
  let xs := (← (← arr i "preimages").mapM fun p => do
    return (← natField p "requester", (← hexField p "blob").toList)).toList
  let d ← JAM.Tests.Preimages.accounts pre
  let res := preimages d d xs (← natField i "slot")
  let (output, post) ← match res with
    | .ok d' => do
      let stats := (serviceStats [] xs []).toList.map fun (s, r) =>
        Json.mkObj [("id", s), ("record", recordJson r)]
      pure (Json.mkObj [("ok", Json.null)],
            Json.mkObj [("accounts", ← accountsJson pre d'), ("statistics", Lean.Json.arr stats.toArray)])
    | .error e =>
      let name := match e with
        | .notSortedUnique => "preimages_not_sorted_unique"
        | .unneeded => "preimage_unneeded"
        | .tooMany => "too_many_preimages"
        | .tooMuchData => "too_much_preimage_data"
      -- On an error the vectors keep the prior state (the paper makes the block invalid).
      pure (Json.mkObj [("err", Json.str name)], pre)
  return Json.mkObj [("input", i), ("pre_state", pre), ("output", output), ("post_state", post)]

def blockJson (b : RecentBlock) : Json :=
  Json.mkObj [("header_hash", hexJ b.headerHash), ("beefy_root", hexJ b.accRoot),
              ("state_root", hexJ b.stateRoot), ("slot", b.slot),
              ("reported", Lean.Json.arr (b.reported.toList.map fun (h, r) =>
                Json.mkObj [("hash", hexJ h), ("exports_root", hexJ r)]).toArray)]

def historyCase (params : Params) (j : Json) : Except String Json := do
  let preJ ← field j "pre_state"
  let pre ← JAM.Tests.History.recent preJ
  let i ← field j "input"
  let input : HistoryInput :=
    { headerHash := (← hexField i "header_hash").toList, parentStateRoot := (← hexField i "parent_state_root").toList,
      accRoot := (← hexField i "accumulate_root").toList, slot := ← natField i "slot",
      reported := ← JAM.Tests.History.reported (← field i "work_packages") }
  let got := recentHistory params pre input
  let beta := Json.mkObj [("history", Lean.Json.arr (got.history.map blockJson).toArray),
    ("mmr", Json.mkObj [("peaks", Lean.Json.arr (got.belt.map fun p => p.map hexJ |>.getD Json.null).toArray)])]
  return Json.mkObj [("input", i), ("pre_state", preJ), ("output", Json.null),
                     ("post_state", Json.mkObj [("beta", beta)])]

/-- The non-zero octets of `μ`, as runs of consecutive addresses (the koute `memory` list). -/
def memoryJson (μ : PVM.Memory) : Json := Id.run do
  let mut out : Array Json := #[]
  let mut start := 0
  let mut run : Array Nat := #[]
  for (a, v) in μ.bytes.toList do
    if v == 0 then continue
    if !run.isEmpty && a == start + run.size then
      run := run.push v.toNat
    else
      if !run.isEmpty then
        out := out.push (Json.mkObj [("address", start), ("contents", Lean.toJson run)])
      start := a
      run := #[v.toNat]
  if !run.isEmpty then
    out := out.push (Json.mkObj [("address", start), ("contents", Lean.toJson run)])
  return Lean.Json.arr out

/-- An `assert` body for the state after a `run`. -/
def assertJson (s : PVM.Tests.VmState) : Except String Json := do
  let some r := s.last | die "assert before run"
  let extra : List (String × Json) := match r.status with
    | .fault a => [("page-fault-address", a.toNat)]
    | .host h => [("hostcall", h.toNat)]
    | _ => []
  return Json.mkObj ([("status", Json.str (PVM.Tests.statusName r.status)), ("gas", r.gas.toNat),
    ("pc", s.lastExit), ("regs", Lean.toJson (r.regs.toList.map UInt64.toNat))] ++ extra ++
    [("memory", memoryJson r.mem)])

/-- Run a pvm seed's steps as `PVM.Tests.runVector` does, filling each `assert`, and list the
    model's block costs. -/
def pvmCase (j : Json) : Except String Json := do
  let p ← PVM.Tests.programOf j
  let some P := PVM.Blob.parse? p | die "program does not parse"
  let mut s : PVM.Tests.VmState :=
    { pc := ← natField j "initial-pc", gas := UInt64.ofInt (← intField j "initial-gas") }
  let mut steps : Array Json := #[]
  for stepJ in ← (← field j "steps").getArr? do
    let .obj kvs := stepJ | die "bad step"
    let some (kind, body) := kvs.toArray[0]? | die "empty step"
    match kind with
    | "run" =>
      let r := PVM.psi p s.pc s.gas s.charged s.regs s.mem
      let e := PVM.Tests.exitIndex p s.pc s.gas s.charged s.regs s.mem
      let pc := match r.status with
        | .host _ => PVM.blobNext p e
        | _ => e
      s := { s with pc, gas := r.gas, charged := r.charged, regs := r.regs, mem := r.mem,
                    last := some r, lastExit := e }
      steps := steps.push stepJ
    | "assert" => steps := steps.push (Json.mkObj [("assert", ← assertJson s)])
    | "map" =>
      let a ← natField body "address"
      let len ← natField body "length"
      let w ← (← field body "is-writable").getBool?
      if a % PVM.pageSize != 0 || len % PVM.pageSize != 0 then die "unaligned map"
      s := { s with mem := s.mem.setPages (a / PVM.pageSize) (len / PVM.pageSize)
                      (some (if w then .write else .read)) }
      steps := steps.push stepJ
    | "write" =>
      s := { s with mem := s.mem.writeN (← natField body "address") (← bytesOf (← field body "contents")).toList }
      steps := steps.push stepJ
    | "set-reg" =>
      let k ← natField body "reg"
      let v ← natField body "value"
      if h : k < 13 then s := { s with regs := s.regs.set k (UInt64.ofNat v) } else die "bad register"
      steps := steps.push stepJ
    | other => die s!"unknown step {other}"
  let mut costs : Array Json := #[]
  for pc in List.range P.code.size do
    if P.isBlockStart pc then
      let some c := P.blockCost? pc | die s!"block cost at {pc} did not finish"
      costs := costs.push (Json.mkObj [("pc", pc), ("cost", c)])
  return Json.mkObj [("name", ← field j "name"), ("initial-pc", ← field j "initial-pc"),
    ("initial-gas", ← field j "initial-gas"), ("program", ← field j "program"),
    ("steps", Lean.Json.arr steps), ("block-gas-costs", Lean.Json.arr costs)]

/-- A rejecting case's vector: the seed's input and pre-state, the model's error as the output,
    and the pre-state as the post-state. -/
def rejected (j : Json) (err : String) : Except String Json := do
  let pre ← field j "pre_state"
  return Json.mkObj [("input", ← field j "input"), ("pre_state", pre),
    ("output", Json.mkObj [("err", Json.str err)]), ("post_state", pre)]

/-- A rejecting disputes case, its signature placeholders signed (`Tests.ReadingsSign`) and its
    signatures checked with `c`, JamCrypto's GP v0.8.1 Ed25519 (ZIP 215). -/
def disputesCase (params : Params) (c : Crypto) (j0 : Json) : Except String Json := do
  let j ← JAM.Tests.ReadingsSign.fillDisputes params j0
  let pre ← field j "pre_state"
  let x ← JAM.Tests.Json.disputes (← field (← field j "input") "disputes")
  let res := JAM.disputesTransition params c (← JAM.Tests.ReadingsSign.disputesInput pre)
    (← JAM.Tests.Disputes.psi (← field pre "psi")) (← JAM.Tests.Json.rho (← field pre "rho")) x
  match res with
  | .ok _ => die "the model accepts this seed; readings disputes seeds must be rejected"
  | .error e => rejected j (JAM.Tests.Disputes.errName e)

/-- A rejecting assurances case, signed and checked as `disputesCase` is. -/
def assurancesCase (params : Params) (c : Crypto) (j0 : Json) : Except String Json := do
  let j ← JAM.Tests.ReadingsSign.fillAssurances params j0
  let xs ← list (← field j "input") "assurances" (assurance params.coreCount)
  let res := JAM.assurances params c (← JAM.Tests.ReadingsSign.assurancesInput j)
    (← JAM.Tests.Json.rho (← field (← field j "pre_state") "avail_assignments")) xs
  match res with
  | .ok _ => die "the model accepts this seed; readings assurances seeds must be rejected"
  | .error e => rejected j (JAM.Tests.Assurances.errName e)

/-- A rejecting reports (guarantees) case, signed and checked as `disputesCase` is. -/
def reportsCase (params : Params) (c : Crypto) (j0 : Json) : Except String Json := do
  let j ← JAM.Tests.ReadingsSign.fillReports params j0
  let pre ← field j "pre_state"
  let xs ← list (← field j "input") "guarantees" guarantee
  let res := JAM.guarantees params c (← JAM.Tests.ReadingsSign.reportsInput j)
    (← JAM.Tests.Reports.accounts pre) (← JAM.Tests.Json.rho (← field pre "avail_assignments")) xs
  match res with
  | .ok _ => die "the model accepts this seed; readings reports seeds must be rejected"
  | .error e => rejected j (JAM.Tests.Reports.errName e)

def authorizationsCase (params : Params) (j : Json) : Except String Json := do
  let pre ← field j "pre_state"
  let i ← field j "input"
  let used ← (← arr i "auths").mapM fun a => do return (← natField a "core", (← hexField a "auth_hash").toList)
  let got := authorizations params (← JAM.Tests.Authorizations.hashes2 pre "auth_pools")
    (← JAM.Tests.Authorizations.hashes2 pre "auth_queues") (← natField i "slot") used.toList
  let pools := Lean.Json.arr (got.map fun p => Lean.Json.arr (p.map hexJ).toArray).toArray
  return Json.mkObj [("input", i), ("pre_state", pre), ("output", Json.null),
    ("post_state", Json.mkObj [("auth_pools", pools), ("auth_queues", ← field pre "auth_queues")])]

/-- A rejecting safrole case: the output is the model's error, and the post-state is the
    pre-state. -/
def safroleCase (params : Params) (j : Json) : Except String Json := do
  let preJ ← field j "pre_state"
  let crypto : Crypto := (({} : JAM.Tests.Safrole.Oracle)).crypto
  match safrole params crypto (← JAM.Tests.Safrole.state preJ) (← JAM.Tests.Safrole.input j) with
  | .ok _ => die "the model accepts this seed; readings safrole seeds must be rejected"
  | .error e =>
    return Json.mkObj [("input", ← field j "input"), ("pre_state", preJ),
      ("output", Json.mkObj [("err", Json.str (JAM.Tests.Safrole.errName e))]), ("post_state", preJ)]

end JAM.Tests.ReadingsGen

open JAM.Tests.ReadingsGen in
def main (args : List String) : IO UInt32 := do
  let [fmt, seed] := args | IO.eprintln "usage: readingsgen <preimages|history|authorizations|safrole|disputes|assurances|reports|pvm> <seed.json>"; return 2
  let j ← PVM.Tests.readJson seed
  -- GP v0.8.1 crypto (`JAM.cryptoFor`); only its Ed25519 is used here
  let srs ← JamCrypto.Ring.Srs.load "JamCryptoTest/data/bls12-381-srs-2-11-uncompressed-zcash.bin"
  let c := JAM.cryptoFor srs (JamCrypto.Ring.domainSize 6)
  let r := match fmt with
    | "preimages" => preimagesCase j
    | "history" => historyCase JAM.V080.tiny080 j
    | "disputes" => disputesCase JAM.V080.tiny080 c j
    | "assurances" => assurancesCase JAM.V080.tiny080 c j
    | "reports" => reportsCase JAM.V080.tiny080 c j
    | "authorizations" => authorizationsCase JAM.V080.tiny080 j
    | "safrole" => safroleCase JAM.V080.tiny080 j
    | "pvm" => pvmCase j
    | _ => .error s!"unknown format {fmt}"
  match r with
  | .ok out => IO.println out.pretty; return 0
  | .error e => IO.eprintln s!"readingsgen {seed}: {e}"; return 1
