import Tests.DisputesHarness
import Tests.AssurancesHarness
import Tests.ReportsHarness
import JamCrypto.Ed25519Sign
import JamCrypto.DevKeys

/-!
# Signatures for the readings vectors (`readingsgen`)

A readings seed of the disputes, assurances or reports format may hold a placeholder in place of
an Ed25519 signature:

* `"sign"`: the signature, under the key the model checks it against, of the message the model
  checks;
* `"sign:bad"`: a signature of that message under another key, so that the signature check fails.

The `fill…` functions replace each placeholder with a real signature (RFC 8032, deterministic, so
regenerating gives the same octets), made with the secret of a JIP-5 development validator: Ed25519
secret seed $\text{Blake2b-256}(\texttt{"jam}\_\texttt{val}\_\texttt{key}\_\texttt{ed25519"}
\frown \mathcal{E}_4(i)^8)$ (`JamCrypto.DevKeys`). The davxy tiny vectors' validators are such keys.
The messages are the model's own (GP v0.8.1):

* a verdict's judgment: $\mathsf{X}_v \frown r$ under $K(a)[i]_e$ (§10.2, `JAM.checkVerdict`);
* a culprit: $\mathsf{X}_G \frown r$ under its key $f$; a fault: $\mathsf{X}_v \frown r$ under $f$
  (§10.2, `JAM.disputesTransition`);
* an assurance: $\mathsf{X}_A \frown \mathcal{H}(\mathcal{E}(\mathbf{H}_P, a_f))$ under
  $\kappa[a_v]_e$ (eq. `assurancesig`, `JAM.assuranceMessage`);
* a guarantee credential $(v, s)$: $\mathsf{X}_G \frown \mathcal{H}(\mathcal{E}(r))$ under
  $\mathbf{k}_v$ of $\mathbf{M}$ or $\mathbf{M}^{\ast}$ (eq. `guarantorsig`, `JAM.checkGuarantee`),
  taken before $\Phi$ nulls offenders, so that an offender's guarantee is signed by the offender.

A `"sign"` whose key is no development key (a validator index out of range, say) is signed by
development validator 0; the model rejects such a vector before it checks that signature.
-/

namespace JAM.Tests.ReadingsSign

open Lean (Json)
open PVM.Tests (field natField die)
open JAM.Tests.Json
open JAM.Tests.Stf (hexS)

/-- The development validators' Ed25519 secret seeds and public keys, $i < 32$. -/
def devEd : List (List UInt8 × List UInt8) :=
  (List.range 32).map fun i =>
    let seed := JamCrypto.DevKeys.blake256
      ("jam_val_key_ed25519".toUTF8.toList ++ JamCrypto.DevKeys.devSeed i)
    (seed, JamCrypto.Ed25519.publicKey seed)

def isPlaceholder : Json → Bool
  | .str "sign" | .str "sign:bad" => true
  | _ => false

/-- The signature a placeholder stands for, as a JSON hex string; any other value is kept. -/
def resolve (ph : Json) (key msg : List UInt8) : Json :=
  let pick : Option (List UInt8) := match ph with
    | .str "sign" => some ((devEd.find? (·.2 == key)).map (·.1) |>.getD (devEd.headD ([], [])).1)
    | .str "sign:bad" => (devEd.find? (·.2 != key)).map (·.1)
    | _ => none
  match pick with
  | some seed => Json.str s!"0x{hexS (JamCrypto.Ed25519.sign seed msg)}"
  | none => ph

/-- A placeholder's stand-in for parsing: 64 zero octets. -/
def dummySig : Json := Json.str s!"0x{hexS (List.replicate 64 0)}"

def dummy (j : Json) : Json := if isPlaceholder j then dummySig else j

/-- `j` with the array at field `k` mapped by `f` (with each entry's index). -/
def mapArr (j : Json) (k : String) (f : Nat → Json → Except String Json) : Except String Json := do
  let a ← arr j k
  let a' ← (a.toList.zipIdx.mapM fun (v, i) => f i v)
  return j.setObjVal! k (Lean.Json.arr a'.toArray)

/-- Every signature field of a disputes input replaced by `g` (the placeholder test is `g`'s). -/
def mapDisputeSigs (d : Json) (vote : Nat → Nat → Json → Except String Json)
    (cul flt : Nat → Json → Except String Json) : Except String Json := do
  let d ← mapArr d "verdicts" fun vi v => mapArr v "votes" fun ji x => vote vi ji x
  let d ← mapArr d "culprits" cul
  mapArr d "faults" flt

def disputesInput (pre : Json) : Except String DisputesInput := do
  return { slot := ← natField pre "tau", activeEd := ← edKeys pre "kappa",
           previousEd := ← edKeys pre "lambda" }

/-- The seed with every signature placeholder of its disputes extrinsic signed. -/
def fillDisputes (params : Params) (j : Json) : Except String Json := do
  let pre ← field j "pre_state"
  let inp ← field j "input"
  let d ← field inp "disputes"
  let setSig (x : Json) (s : Json) : Json := x.setObjVal! "signature" s
  let dd ← mapDisputeSigs d (fun _ _ x => pure (setSig x (dummy (x.getObjValD "signature"))))
    (fun _ x => pure (setSig x (dummy (x.getObjValD "signature"))))
    (fun _ x => pure (setSig x (dummy (x.getObjValD "signature"))))
  let x ← JAM.Tests.Json.disputes dd
  let i ← disputesInput pre
  let d' ← mapDisputeSigs d
    (fun vi ji v => do
      let some vd := x.verdicts[vi]? | die "verdict"
      let some jd := vd.votes[ji]? | die "vote"
      let key := (judgeKeys params i vd.age).getD jd.index []
      return setSig v (resolve (v.getObjValD "signature") key (Xvalidif jd.valid ++ vd.target.toList)))
    (fun ci c => do
      let some cd := x.culprits[ci]? | die "culprit"
      return setSig c (resolve (c.getObjValD "signature") cd.key.toList (Xguarantee ++ cd.target.toList)))
    (fun fi f => do
      let some fd := x.faults[fi]? | die "fault"
      return setSig f (resolve (f.getObjValD "signature") fd.key.toList
        (Xvalidif fd.valid ++ fd.target.toList)))
  return j.setObjVal! "input" (inp.setObjVal! "disputes" d')

/-- The assurances transition's input, as `Tests.AssurancesHarness` reads it. -/
def assurancesInput (j : Json) : Except String AssurancesInput := do
  let pre ← field j "pre_state"
  let inp ← field j "input"
  return { slot := ← natField inp "slot", parent := ← hexField inp "parent",
           activeEd := ← edKeys pre "curr_validators",
           postActiveCount := (← arr pre "post_validators").size }

/-- The seed with every signature placeholder of its assurances signed. -/
def fillAssurances (params : Params) (j : Json) : Except String Json := do
  let inp ← field j "input"
  let i ← assurancesInput j
  let inp' ← mapArr inp "assurances" fun _ a => do
    let ad ← assurance params.coreCount (a.setObjVal! "signature" (dummy (a.getObjValD "signature")))
    let key := i.activeEd.getD ad.assurer []
    return a.setObjVal! "signature" (resolve (a.getObjValD "signature") key
      (assuranceMessage i.parent ad.bitfield))
  return j.setObjVal! "input" inp'

/-- The guarantees transition's input, as `Tests.ReportsHarness` reads it (the ancestry condition
    on lookup anchors is taken to hold). -/
def reportsInput (j : Json) : Except String ReportsInput := do
  let pre ← field j "pre_state"
  let inp ← field j "input"
  let η ← list pre "entropy" hex
  return { slot := ← natField inp "slot", activeEd := ← edKeys pre "curr_validators",
           previousEd := ← edKeys pre "prev_validators", entropy2 := η.getD 2 .empty,
           entropy3 := η.getD 3 .empty,
           offenders := Std.ExtTreeSet.ofList ((← list pre "offenders" hex).map (·.toList)),
           recent := ← list (← field pre "recent_blocks") "history" JAM.Tests.Reports.recentBlock,
           authPools := ← list pre "auth_pools" fun p => do return (← items p hex).map (·.toList),
           known := Std.ExtTreeSet.ofList ((← list inp "known_packages" hex).map (·.toList)),
           lookupAnchorKnown := fun _ => true }

/-- The seed with every signature placeholder of its guarantees signed. -/
def fillReports (params : Params) (j : Json) : Except String Json := do
  let inp ← field j "input"
  let i ← reportsInput j
  -- the keys before Φ, so that an offender signs its own guarantee
  let i0 := { i with offenders := ∅ }
  let inp' ← mapArr inp "guarantees" fun _ g => do
    let g0 ← mapArr g "signatures" fun _ s => pure (s.setObjVal! "signature" (dummy (s.getObjValD "signature")))
    let gd ← guarantee g0
    let m := if i.slot / params.rotationPeriod = gd.slot / params.rotationPeriod
      then assignments params i0 else priorAssignments params i0
    let h := (Blake2b.hash256 ⟨gd.report.encode.toArray⟩).toList
    mapArr g "signatures" fun _ s => do
      let v ← natField s "validator_index"
      return s.setObjVal! "signature" (resolve (s.getObjValD "signature") (m.keys.getD v []) (Xguarantee ++ h))
  return j.setObjVal! "input" inp'

end JAM.Tests.ReadingsSign
