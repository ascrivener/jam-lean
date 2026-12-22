import JAM.Theorems.Security.Chain

/-!
# Extrinsic and block binding (GP v0.8.1 §5, eqs. 5.4–5.7; Appendix C)

Security theorems, tier 1, continuing `JAM.Theorems.Security.Chain`. The extrinsic hash
$\mathbf{H}_X = \mathcal{H}(\mathcal{E}(\mathcal{H}^\#(\mathbf{a})))$ (GP eq. 5.4, `Extrinsic.hash`)
is a hash of the hashes of five parts $\mathbf{a}$ (eq. 5.5): $\mathcal{E}_T(\mathbf{E}_T)$, the
preimages $\mathbf{p}$ with each data blob replaced by its hash (eq. 5.6), the guarantees
$\mathbf{g}$ with each work report replaced by its hash (eq. 5.7), $\mathcal{E}_A(\mathbf{E}_A)$ and
$\mathcal{E}_D(\mathbf{E}_D)$. Two different canonical extrinsics with the same $\mathbf{H}_X$ yield,
by an explicit extractor, a collision of Blake2b-256 at one of the three levels
(`extrinsic_binding`). With `Chain.chain_binding_length`, the head hash of a chain binds every
block, header and extrinsic (`blocks_binding`).

The extrinsics are **canonical** (`Extrinsic.Canonical`): each part decodes back. Three parts use
the model's decoders; the hashed forms $\mathbf{p}$ and $\mathbf{g}$ of eqs. 5.6–5.7 have none in
the model, so they are read by `preimageDigests` and `guaranteeDigests`, written here from those
equations, and each work report by the model's `WorkReport.decode`.

What the extrinsic binds of a work report or preimage is its encoding or data; what a work report
commits to only by hash (its work package, segments) is outside this result. Not claimed: that the
extrinsics `importBlock` accepts are canonical. See `docs/security.md`, "Chain".
-/

namespace JAM.Security.Chain

open Decoder
open JAM.Security.StateRoot (byteArray_toList length_H)

/-! ## The hashed parts -/

/-- $\mathcal{E}^{-1}$ of $\mathbf{p}$ (GP eq. 5.6): $\updownarrow$ pairs $(\mathcal{E}_4(s),
    \mathcal{H}(\mathbf{p}))$. -/
def preimageDigests : Decoder (List (Nat × List UInt8)) :=
  varSeq do return (← fixed 4, (← bytes hashSize).toList)

/-- $\mathcal{E}^{-1}$ of $\mathbf{g}$ (GP eq. 5.7): $\updownarrow$ triples
    $(\mathcal{H}(\mathbf{r}), \mathcal{E}_4(t), \mathcal{E}_C(a))$, the credential as `Guarantee.decode` reads it. -/
def guaranteeDigests : Decoder (List (List UInt8 × Nat × List (Nat × Blob))) :=
  varSeq do
    return ((← bytes hashSize).toList, ← fixed 4, ← varSeq (do return (← fixed 2, ← bytes edSigSize)))

/-- A preimage as $\mathbf{p}$ holds it: the service and the data's hash. -/
def preimageDigest (q : Preimage) : Nat × List UInt8 := (q.requester, hashL q.blob.toList)

/-- A guarantee as $\mathbf{g}$ holds it: the report's hash, the timeslot and the credential. -/
def guaranteeDigest (g : Guarantee) : List UInt8 × Nat × List (Nat × Blob) :=
  (hashL g.report.encode, g.slot, g.credential)

/-- Runs a decoder on an octet list. -/
abbrev runL {α : Type} (d : Decoder α) (l : List UInt8) : Except String α := Decoder.run d ⟨l.toArray⟩

/-- $\mathbf{E}$ is canonical: each part of $\mathbf{a}$ (GP eq. 5.5) decodes back, and so does each
    guaranteed work report. Checkable by running the decoders. It fails on extrinsics whose items do
    not fit their encodings: entry indices $\ge 2^8$, ring proofs not of 784 octets, signatures not
    of 64, bit fields not of $\mathsf{C}$ bits, service ids $\ge 2^{32}$, timeslots $\ge 2^{32}$,
    validator indices $\ge 2^{16}$, work reports their decoder rejects. -/
def _root_.JAM.Extrinsic.Canonical (p : Params) (x : Extrinsic) : Prop :=
  runL decodeTickets (encodeTickets x.tickets) = .ok x.tickets ∧
  runL preimageDigests x.hashParts[1]! = .ok (x.preimages.map preimageDigest) ∧
  runL guaranteeDigests x.hashParts[2]! = .ok (x.guarantees.map guaranteeDigest) ∧
  runL (decodeAssurances p) (encodeAssurances x.assurances) = .ok x.assurances ∧
  runL Disputes.decode x.disputes.encode = .ok x.disputes ∧
  ∀ g ∈ x.guarantees, runL WorkReport.decode g.report.encode = .ok g.report

/-! ## The extractor -/

/-- The candidate pairs, in order: the two strings $\mathcal{E}(\mathcal{H}^\#(\mathbf{a}))$, the
    five parts, the preimage data and the work-report encodings, position by position. -/
def candidates (x₁ x₂ : Extrinsic) : List Collision :=
  ⟨x₁.hashParts.flatMap hashL, x₂.hashParts.flatMap hashL⟩ ::
    ((x₁.hashParts.zip x₂.hashParts).map fun (a, b) => ⟨a, b⟩) ++
    ((x₁.preimages.zip x₂.preimages).map fun (a, b) => ⟨a.blob.toList, b.blob.toList⟩) ++
    ((x₁.guarantees.zip x₂.guarantees).map fun (a, b) => ⟨a.report.encode, b.report.encode⟩)

/-- Whether a pair is a collision; decidable, so the extractor checks it. -/
def Collision.check (c : Collision) : Bool := c.x != c.y && hashL c.x == hashL c.y

theorem Collision.check_iff {c : Collision} : c.check = true ↔ c.Valid := by
  simp [Collision.check, Collision.Valid]

/-- The extractor on two extrinsics: the first candidate pair that is a collision. -/
def extractExtrinsic (x₁ x₂ : Extrinsic) : Option Collision :=
  (candidates x₁ x₂).find? Collision.check

/-- **Soundness** (no hypothesis): whatever `extractExtrinsic` returns is a collision. -/
theorem extractExtrinsic_valid {x₁ x₂ : Extrinsic} {c : Collision}
    (h : extractExtrinsic x₁ x₂ = some c) : c.Valid :=
  Collision.check_iff.mp (List.find?_some h)

/-! ## Lemmas -/

theorem byteArray_eq_of_toList {a b : ByteArray} (h : a.toList = b.toList) : a = b := by
  rw [byteArray_toList, byteArray_toList] at h
  cases a; cases b
  simp only [ByteArray.mk.injEq]
  exact Array.toList_inj.mp h

theorem length_hashL (m : List UInt8) : (hashL m).length = 32 := length_H m

theorem eq_of_zip : ∀ {α : Type} {l₁ l₂ : List α}, l₁.length = l₂.length →
    (∀ q ∈ l₁.zip l₂, q.1 = q.2) → l₁ = l₂
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, h, _ => by simp at h
  | _, _ :: _, [], h, _ => by simp at h
  | _, a :: t₁, b :: t₂, hl, h => by
    have hab : a = b := h (a, b) (by simp)
    rw [hab]
    exact congrArg (b :: ·) (eq_of_zip (by simpa using hl) (fun q hq => h q (by simp [hq])))

theorem map_eq_zip : ∀ {α β : Type} {f : α → β} {l₁ l₂ : List α}, l₁.map f = l₂.map f →
    ∀ q ∈ l₁.zip l₂, f q.1 = f q.2
  | _, _, _, [], _, _, q, hq => by simp at hq
  | _, _, _, _ :: _, [], _, q, hq => by simp at hq
  | _, _, f, a :: t₁, b :: t₂, h, q, hq => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h.1
    · exact map_eq_zip h.2 q hq

theorem hashParts_length (x : Extrinsic) : x.hashParts.length = 5 := rfl

/-- Equal $\mathcal{H}^\#$ of five parts gives equal hashes part by part. -/
theorem hashes_eq {a b : List (List UInt8)} (ha : a.length = 5) (hb : b.length = 5)
    (h : a.flatMap hashL = b.flatMap hashL) : a.map hashL = b.map hashL := by
  match a, b, ha, hb with
  | [a₀, a₁, a₂, a₃, a₄], [b₀, b₁, b₂, b₃, b₄], _, _ =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    simp only [List.map_cons, List.map_nil]
    obtain ⟨h₀, h⟩ := List.append_inj h (by rw [length_hashL, length_hashL])
    obtain ⟨h₁, h⟩ := List.append_inj h (by rw [length_hashL, length_hashL])
    obtain ⟨h₂, h⟩ := List.append_inj h (by rw [length_hashL, length_hashL])
    obtain ⟨h₃, h₄⟩ := List.append_inj h (by rw [length_hashL, length_hashL])
    rw [h₀, h₁, h₂, h₃, h₄]

theorem decode_det {α : Type} {d : Decoder α} {l : List UInt8} {a b : α}
    (ha : runL d l = .ok a) (hb : runL d l = .ok b) : a = b := by
  rw [ha] at hb; cases hb; rfl

/-! ## Binding -/

/-- **Extrinsic binding** (GP eqs. 5.4–5.7, Appendix C). Two different canonical extrinsics with the
    same hash $\mathbf{H}_X$ yield, by `extractExtrinsic`, a collision of Blake2b-256. -/
theorem extrinsic_binding (p : Params) {x₁ x₂ : Extrinsic} (c₁ : x₁.Canonical p)
    (c₂ : x₂.Canonical p) (hne : x₁ ≠ x₂) (h : x₁.hash = x₂.hash) :
    ∃ c, extractExtrinsic x₁ x₂ = some c ∧ c.Valid := by
  cases hx : extractExtrinsic x₁ x₂ with
  | some c => exact ⟨c, rfl, extractExtrinsic_valid hx⟩
  | none =>
    exfalso
    -- No candidate is a collision: each pair with equal hashes is equal.
    have hnone : ∀ c ∈ candidates x₁ x₂, hashL c.x = hashL c.y → c.x = c.y := by
      intro c hc hh
      have := List.find?_eq_none.mp hx c hc
      exact Classical.byContradiction fun hn => this (Collision.check_iff.mpr ⟨hn, hh⟩)
    have hm : x₁.hashParts.flatMap hashL = x₂.hashParts.flatMap hashL :=
      hnone ⟨x₁.hashParts.flatMap hashL, x₂.hashParts.flatMap hashL⟩
        (List.mem_cons_self ..) (by unfold Extrinsic.hash at h; exact h)
    have hparts : x₁.hashParts = x₂.hashParts := by
      have hmap := hashes_eq (hashParts_length x₁) (hashParts_length x₂) hm
      refine eq_of_zip rfl fun q hq => ?_
      have := map_eq_zip hmap q hq
      exact hnone ⟨q.1, q.2⟩ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem (f := fun (a, b) => (⟨a, b⟩ : Collision)) hq)))) this
    obtain ⟨t₁, p₁, g₁, a₁, d₁, r₁⟩ := c₁
    obtain ⟨t₂, p₂, g₂, a₂, d₂, r₂⟩ := c₂
    have hp0 : encodeTickets x₁.tickets = encodeTickets x₂.tickets := congrArg (·[0]!) hparts
    have hp3 : encodeAssurances x₁.assurances = encodeAssurances x₂.assurances :=
      congrArg (·[3]!) hparts
    have hp4 : x₁.disputes.encode = x₂.disputes.encode := congrArg (·[4]!) hparts
    have ht : x₁.tickets = x₂.tickets := by rw [hp0] at t₁; exact decode_det t₁ t₂
    have ha : x₁.assurances = x₂.assurances := by rw [hp3] at a₁; exact decode_det a₁ a₂
    have hd : x₁.disputes = x₂.disputes := by rw [hp4] at d₁; exact decode_det d₁ d₂
    have hpd : x₁.preimages.map preimageDigest = x₂.preimages.map preimageDigest := by
      rw [hparts] at p₁; exact decode_det p₁ p₂
    have hgd : x₁.guarantees.map guaranteeDigest = x₂.guarantees.map guaranteeDigest := by
      rw [hparts] at g₁; exact decode_det g₁ g₂
    have hpre : x₁.preimages = x₂.preimages := by
      refine eq_of_zip (by simpa using congrArg List.length hpd) fun q hq => ?_
      have hq' := map_eq_zip hpd q hq
      simp only [preimageDigest, Prod.mk.injEq] at hq'
      have hb := hnone ⟨q.1.blob.toList, q.2.blob.toList⟩
        (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem (f := fun (a, b) => (⟨a.blob.toList, b.blob.toList⟩ : Collision)) hq)))) hq'.2
      obtain ⟨⟨r, b⟩, ⟨r', b'⟩⟩ := q
      simp only at hq' hb ⊢
      rw [hq'.1, byteArray_eq_of_toList hb]
    have hgua : x₁.guarantees = x₂.guarantees := by
      refine eq_of_zip (by simpa using congrArg List.length hgd) fun q hq => ?_
      have hq' := map_eq_zip hgd q hq
      simp only [guaranteeDigest, Prod.mk.injEq] at hq'
      have he := hnone ⟨q.1.report.encode, q.2.report.encode⟩
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_map_of_mem (f := fun (a, b) => (⟨a.report.encode, b.report.encode⟩ : Collision)) hq))) hq'.1
      have hr := r₁ q.1 (List.of_mem_zip hq).1
      rw [show q.1.report.encode = q.2.report.encode from he] at hr
      have hr' := decode_det hr (r₂ q.2 (List.of_mem_zip hq).2)
      obtain ⟨⟨r, s, c⟩, ⟨r', s', c'⟩⟩ := q
      simp only at hq' hr' ⊢
      rw [hr', hq'.2.1, hq'.2.2]
    apply hne
    cases x₁; cases x₂
    simp only at ht ha hd hpre hgua
    rw [ht, ha, hd, hpre, hgua]

/-! ## Blocks -/

/-- The extractor on two lists of blocks, oldest first: `extractChain` on their headers, and
    failing that the first collision `extractExtrinsic` returns, position by position. -/
def extractBlocks (Bs₁ Bs₂ : List Block) : Option Collision :=
  (extractChain (Bs₁.map (·.header)) (Bs₂.map (·.header))).or
    ((Bs₁.zip Bs₂).findSome? fun (a, b) => extractExtrinsic a.extrinsic b.extrinsic)

theorem findSome_extrinsic_valid : ∀ {l : List (Block × Block)} {c : Collision},
    l.findSome? (fun (a, b) => extractExtrinsic a.extrinsic b.extrinsic) = some c → c.Valid
  | [], _, h => by simp at h
  | (a, b) :: t, c, h => by
    simp only [List.findSome?_cons] at h
    cases he : extractExtrinsic a.extrinsic b.extrinsic with
    | some c' => rw [he] at h; cases h; exact extractExtrinsic_valid he
    | none => rw [he] at h; exact findSome_extrinsic_valid h

theorem findSome_extrinsic_some (p : Params) : ∀ {Bs₁ Bs₂ : List Block},
    Bs₁.length = Bs₂.length → Bs₁.map (·.header) = Bs₂.map (·.header) →
    (∀ B ∈ Bs₁, B.extrinsic.Canonical p) → (∀ B ∈ Bs₂, B.extrinsic.Canonical p) →
    (∀ B ∈ Bs₁, B.header.extrinsicHash.toList = B.extrinsic.hash) →
    (∀ B ∈ Bs₂, B.header.extrinsicHash.toList = B.extrinsic.hash) → Bs₁ ≠ Bs₂ →
    ∃ c, (Bs₁.zip Bs₂).findSome? (fun (a, b) => extractExtrinsic a.extrinsic b.extrinsic) = some c
  | [], [], _, _, _, _, _, _, hne => absurd rfl hne
  | [], _ :: _, hl, _, _, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _, _, _ => by simp at hl
  | a :: t₁, b :: t₂, hl, hh, c₁, c₂, x₁, x₂, hne => by
    simp only [List.map_cons, List.cons.injEq] at hh
    simp only [List.zip_cons_cons, List.findSome?_cons]
    cases he : extractExtrinsic a.extrinsic b.extrinsic with
    | some c => exact ⟨c, rfl⟩
    | none =>
      simp only
      refine findSome_extrinsic_some p (by simpa using hl) hh.2 (fun B hB => c₁ B (by simp [hB]))
        (fun B hB => c₂ B (by simp [hB])) (fun B hB => x₁ B (by simp [hB]))
        (fun B hB => x₂ B (by simp [hB])) fun ht => ?_
      by_cases hx : a.extrinsic = b.extrinsic
      · apply hne
        cases a; cases b
        simp only at hh hx
        rw [hh.1, hx, ht]
      · have hxh : a.extrinsic.hash = b.extrinsic.hash := by
          rw [← x₁ a (by simp), ← x₂ b (by simp), hh.1]
        obtain ⟨c, hc, _⟩ := extrinsic_binding p (c₁ a (by simp)) (c₂ b (by simp)) hx hxh
        rw [he] at hc; cases hc

/-- **Block binding** (GP §5, eqs. 5.2, 5.4–5.7; Appendix C). Two different lists of blocks of the
    same length, oldest first, whose headers are linked by $\mathbf{H}_P$ and canonical, whose
    extrinsics are canonical and committed to by their headers' $\mathbf{H}_X$, and whose head
    hashes agree, yield by `extractBlocks` a collision of Blake2b-256. Block import checks the
    links and $\mathbf{H}_X$ (`importBlockWith_header`). -/
theorem blocks_binding (p : Params) {Bs₁ Bs₂ : List Block}
    (l₁ : Linked (Bs₁.map (·.header))) (l₂ : Linked (Bs₂.map (·.header)))
    (c₁ : ∀ B ∈ Bs₁, B.header.Canonical p) (c₂ : ∀ B ∈ Bs₂, B.header.Canonical p)
    (e₁ : ∀ B ∈ Bs₁, B.extrinsic.Canonical p) (e₂ : ∀ B ∈ Bs₂, B.extrinsic.Canonical p)
    (x₁ : ∀ B ∈ Bs₁, B.header.extrinsicHash.toList = B.extrinsic.hash)
    (x₂ : ∀ B ∈ Bs₂, B.header.extrinsicHash.toList = B.extrinsic.hash)
    (head : (Bs₁.map (·.header)).getLast?.map Header.hash =
      (Bs₂.map (·.header)).getLast?.map Header.hash)
    (hlen : Bs₁.length = Bs₂.length) (hne : Bs₁ ≠ Bs₂) :
    ∃ c, extractBlocks Bs₁ Bs₂ = some c ∧ c.Valid := by
  unfold extractBlocks
  cases hc : extractChain (Bs₁.map (·.header)) (Bs₂.map (·.header)) with
  | some c => exact ⟨c, rfl, extractChain_valid l₁ l₂ head hc⟩
  | none =>
    simp only [Option.none_or]
    by_cases hh : Bs₁.map (·.header) = Bs₂.map (·.header)
    · obtain ⟨c, hc'⟩ := findSome_extrinsic_some p hlen hh e₁ e₂ x₁ x₂ hne
      exact ⟨c, hc', findSome_extrinsic_valid hc'⟩
    · obtain ⟨c, hc', _⟩ := chain_binding_length p l₁ l₂
        (fun h hm => by
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hm; exact c₁ B hB)
        (fun h hm => by
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hm; exact c₂ B hB)
        head (by simpa using hlen) hh
      rw [hc] at hc'; cases hc'

end JAM.Security.Chain
