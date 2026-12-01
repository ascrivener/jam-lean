import Tests.PreimagesHarness
import Tests.HistoryHarness

/-!
# Expected outputs for the readings vectors (`lake build readingsgen-exe`)

`readingsgen <format> <seed.json>` reads a seed (a davxy jam-test-vectors STF case with `input`
and `pre_state` only), runs the model's transition on it and prints the whole case, with `output`
and `post_state` as the model computes them, in the davxy JSON schema of that format. The
readings vectors in `vectors/readings/` are made this way (`scripts/gen-readings-vectors.sh`), so
their expected outputs are jam-lean's, not hand-written; the STF runners then check them like
any other vector.

Formats: `preimages` (§12.4, `JAM.preimages`, with π_S' of §13.2) and `history` (§7,
`JAM.recentHistory`). The tiny chain's parameters are used (`JAM.V080.tiny080`).
-/

namespace JAM.Tests.ReadingsGen

open Lean (Json)
open PVM.Tests (field natField die readJson)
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

end JAM.Tests.ReadingsGen

open JAM.Tests.ReadingsGen in
def main (args : List String) : IO UInt32 := do
  let [fmt, seed] := args | IO.eprintln "usage: readingsgen <preimages|history> <seed.json>"; return 2
  let j ← PVM.Tests.readJson seed
  let r := match fmt with
    | "preimages" => preimagesCase j
    | "history" => historyCase JAM.V080.tiny080 j
    | _ => .error s!"unknown format {fmt}"
  match r with
  | .ok out => IO.println out.pretty; return 0
  | .error e => IO.eprintln s!"readingsgen {seed}: {e}"; return 1
