import JAM.BestChain

/-!
# Best-chain facts (GP v0.8.1 §19)

Facts about `JAM.BestChain`, stated against its definitions.

* **Best heads** (§19): $h$ is a best head iff it is the hash of a known acceptable block whose $m$ is
  at least that of every acceptable block (`mem_bestHeads_iff`); so a best head is acceptable
  (`bestHead?_acceptable`), extends the finalized block, (19.1) (`bestHead?_extends_finalized`), and
  maximises (19.4) (`bestHead?_maximal`).
* **Order independence**: with unique hashes, reordering the store changes neither $P$ (`lookup_perm`),
  $\mathbf{A}$ (`ancestry_congr`), acceptability (`acceptable_perm`), $m$ (`metric_perm`), nor the set of best
  heads (`mem_bestHeads_perm`).
* **Existence**: the finalized block is acceptable under either audit reading when it is audited
  and none of its ancestors is disregarded (`finalized_acceptable`), and then a best head exists
  (`bestHeads_ne_nil`).
* **Readings**: the `chain` reading of (19.2) is stricter than `head` (`acceptable_head_of_chain`).
* **$m$** (19.4): a child adds its own $\mathbf{T}$ to its parent's $m$ (`metric_child`).
* **The voting rule from a base $E$** (note v0.8.1-A91): its heads (`mem_votingHeads_iff`), equal to the
  best heads at finalized $E$ (`votingHeads_finalized`, `votingHeads_of_finalized`), totality
  (`votingHeads_ne_nil`, `votingHeads_ne_nil_of_finalized`) and the waits (`votingHeads_eq_nil_iff`,
  `votingHeads_eq_nil_of_unknown`, `votingHeads_ne_nil_needs`, `votingHeads_chain_ne_nil_iff`).
-/

namespace JAM.BestChain

variable {H : Type} [DecidableEq H]

/-! ## $\mathbf{A}$ and $P$ -/

theorem ancestry_eq (bs : List (BlockInfo H)) (b : BlockInfo H) :
    ancestry bs b = b :: match lookup bs b.parent with
      | some p => if p.slot < b.slot then ancestry bs p else []
      | none => [] :=
  ancestry.eq_1 bs b

theorem head_mem_ancestry (bs : List (BlockInfo H)) (b : BlockInfo H) : b ∈ ancestry bs b := by
  rw [ancestry_eq]; exact List.mem_cons_self

/-- (19.4) along one parent link: $m(H) = m(P(H)) + \mathbf{T}(H)$. -/
theorem metric_child (bs : List (BlockInfo H)) (b p : BlockInfo H)
    (hp : lookup bs b.parent = some p) (hlt : p.slot < b.slot) :
    metric bs b = metric bs p + (if b.ticketed then 1 else 0) := by
  unfold metric
  rw [ancestry_eq bs b, hp]
  simp only [hlt, ite_true, List.countP_cons]

theorem lookup_some_mem {bs : List (BlockInfo H)} {h : H} {b : BlockInfo H}
    (hl : lookup bs h = some b) : b ∈ bs ∧ b.hash = h := by
  unfold lookup at hl
  exact ⟨List.mem_of_find?_eq_some hl, by simpa using List.find?_some hl⟩

theorem lookup_eq_some_iff {bs : List (BlockInfo H)} (hnd : (bs.map (·.hash)).Nodup) (h : H)
    (b : BlockInfo H) : lookup bs h = some b ↔ b ∈ bs ∧ b.hash = h := by
  refine ⟨lookup_some_mem, ?_⟩
  induction bs with
  | nil => intro ⟨hm, _⟩; cases hm
  | cons x tl ih =>
    intro ⟨hm, hh⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    unfold lookup at ih ⊢
    rw [List.find?_cons]
    by_cases hx : x.hash = h
    · simp only [hx, decide_true]
      rcases List.mem_cons.mp hm with rfl | hm'
      · rfl
      · exact absurd ⟨b, hm', hh.trans hx.symm⟩ hnd.1
    · simp only [hx, decide_false]
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact absurd hh hx
      · exact ih hnd.2 ⟨hm', hh⟩

theorem lookup_perm {bs bs' : List (BlockInfo H)} (hp : bs.Perm bs')
    (hnd : (bs.map (·.hash)).Nodup) (h : H) : lookup bs h = lookup bs' h := by
  have hnd' : (bs'.map (·.hash)).Nodup := (hp.map _).nodup_iff.mp hnd
  apply Option.ext
  intro b
  rw [lookup_eq_some_iff hnd, lookup_eq_some_iff hnd', hp.mem_iff]

/-- $\mathbf{A}$ depends on the store only through $P$. -/
theorem ancestry_congr {bs bs' : List (BlockInfo H)} (hl : ∀ h, lookup bs h = lookup bs' h)
    (b : BlockInfo H) : ancestry bs b = ancestry bs' b := by
  rw [ancestry_eq bs b, ancestry_eq bs' b, hl]
  congr 1
  split
  · rename_i p _
    split
    · rename_i hlt
      exact ancestry_congr hl p
    · rfl
  · rfl
termination_by b.slot

theorem any_perm {α : Type} {l l' : List α} (hp : l.Perm l') (f : α → Bool) :
    l.any f = l'.any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, hp.mem_iff]

theorem metric_perm {bs bs' : List (BlockInfo H)} (hp : bs.Perm bs')
    (hnd : (bs.map (·.hash)).Nodup) (b : BlockInfo H) : metric bs b = metric bs' b := by
  unfold metric; rw [ancestry_congr (lookup_perm hp hnd)]

theorem acceptable_perm {bs bs' : List (BlockInfo H)} (hp : bs.Perm bs')
    (hnd : (bs.map (·.hash)).Nodup) (r : AuditReading) (fin : H) (b : BlockInfo H) :
    acceptable r bs fin b = acceptable r bs' fin b := by
  have hl := lookup_perm hp hnd
  have he : ∀ a, equivocates bs a = equivocates bs' a := fun a => any_perm hp _
  unfold acceptable finalizedAncestors
  simp only [ancestry_congr hl, hl, he]

/-! ## The best heads -/

theorem le_foldl_max (l : List Nat) (a x : Nat) (hx : x ∈ l ∨ x ≤ a) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simpa using hx
  | cons y tl ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases hx with hx | hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr (Nat.le_max_right _ _)
      · exact Or.inl hx
    · exact Or.inr (Nat.le_trans hx (Nat.le_max_left _ _))

theorem foldl_max_cases (l : List Nat) (a : Nat) : l.foldl max a = a ∨ l.foldl max a ∈ l := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons y tl ih =>
    simp only [List.foldl_cons]
    rcases ih (max a y) with h | h
    · rw [h]
      rcases Nat.le_total a y with hay | hay
      · exact Or.inr (by rw [Nat.max_eq_right hay]; exact List.mem_cons_self)
      · exact Or.inl (Nat.max_eq_left hay)
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The best heads (GP §19): exactly the hashes of known acceptable blocks whose $m$ (19.4) is at
    least that of every acceptable block. -/
theorem mem_bestHeads_iff (r : AuditReading) (bs : List (BlockInfo H)) (fin h : H) :
    h ∈ bestHeads r bs fin ↔
      ∃ b ∈ bs, b.hash = h ∧ acceptable r bs fin b = true ∧
        ∀ b' ∈ bs, acceptable r bs fin b' = true → metric bs b' ≤ metric bs b := by
  unfold bestHeads maxMetric
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨b, ⟨⟨hb, hacc⟩, hm⟩, rfl⟩
    refine ⟨b, hb, rfl, hacc, fun b' hb' hacc' => ?_⟩
    rw [hm]
    exact le_foldl_max _ _ _ (Or.inl (List.mem_map.mpr ⟨b', List.mem_filter.mpr ⟨hb', hacc'⟩, rfl⟩))
  · rintro ⟨b, hb, rfl, hacc, hmax⟩
    refine ⟨b, ⟨⟨hb, hacc⟩, ?_⟩, rfl⟩
    apply Nat.le_antisymm
    · exact le_foldl_max _ _ _ (Or.inl (List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, hacc⟩, rfl⟩))
    · rcases foldl_max_cases ((bs.filter (acceptable r bs fin)).map (metric bs)) 0 with h0 | hm
      · rw [h0]; exact Nat.zero_le _
      · obtain ⟨b'', hb'', he⟩ := List.mem_map.mp hm
        obtain ⟨hb''bs, hacc''⟩ := List.mem_filter.mp hb''
        rw [← he]; exact hmax b'' hb''bs hacc''

/-- With unique hashes, the best heads do not depend on the order of the store. -/
theorem mem_bestHeads_perm {bs bs' : List (BlockInfo H)} (hp : bs.Perm bs')
    (hnd : (bs.map (·.hash)).Nodup) (r : AuditReading) (fin h : H) :
    h ∈ bestHeads r bs fin ↔ h ∈ bestHeads r bs' fin := by
  rw [mem_bestHeads_iff, mem_bestHeads_iff]
  simp only [acceptable_perm hp hnd, metric_perm hp hnd, hp.mem_iff]

theorem acceptable_extends_finalized {r : AuditReading} {bs : List (BlockInfo H)} {fin : H}
    {b : BlockInfo H} (h : acceptable r bs fin b = true) :
    fin ∈ (ancestry bs b).map (·.hash) := by
  unfold acceptable at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

theorem acceptable_head_of_chain {bs : List (BlockInfo H)} {fin : H} {b : BlockInfo H}
    (h : acceptable .chain bs fin b = true) : acceptable .head bs fin b = true := by
  unfold acceptable at h ⊢
  simp only [Bool.and_eq_true, Bool.and_true] at h ⊢
  exact ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩

theorem bestHead?_mem {r : AuditReading} {bs : List (BlockInfo H)} {fin h : H}
    (hb : bestHead? r bs fin = some h) : h ∈ bestHeads r bs fin := by
  unfold bestHead? at hb
  exact List.mem_of_head? hb

/-- A best head is the hash of a known acceptable block. -/
theorem bestHead?_acceptable {r : AuditReading} {bs : List (BlockInfo H)} {fin h : H}
    (hb : bestHead? r bs fin = some h) :
    ∃ b ∈ bs, b.hash = h ∧ acceptable r bs fin b = true := by
  obtain ⟨b, hbs, hh, hacc, _⟩ := (mem_bestHeads_iff r bs fin h).mp (bestHead?_mem hb)
  exact ⟨b, hbs, hh, hacc⟩

/-- (19.1) for a best head: the finalized block is among its ancestors. -/
theorem bestHead?_extends_finalized {r : AuditReading} {bs : List (BlockInfo H)} {fin h : H}
    (hb : bestHead? r bs fin = some h) :
    ∃ b ∈ bs, b.hash = h ∧ fin ∈ (ancestry bs b).map (·.hash) := by
  obtain ⟨b, hbs, hh, hacc⟩ := bestHead?_acceptable hb
  exact ⟨b, hbs, hh, acceptable_extends_finalized hacc⟩

/-- (19.4) for a best head: no acceptable block has a larger $m$. -/
theorem bestHead?_maximal {r : AuditReading} {bs : List (BlockInfo H)} {fin h : H}
    (hb : bestHead? r bs fin = some h) :
    ∃ b ∈ bs, b.hash = h ∧
      ∀ b' ∈ bs, acceptable r bs fin b' = true → metric bs b' ≤ metric bs b := by
  obtain ⟨b, hbs, hh, _, hmax⟩ := (mem_bestHeads_iff r bs fin h).mp (bestHead?_mem hb)
  exact ⟨b, hbs, hh, hmax⟩

/-- The finalized block is acceptable under either reading of (19.2) when it is audited and none
    of its ancestors is disregarded: (19.3) is vacuous on finalized ancestors. -/
theorem finalized_acceptable (r : AuditReading) {bs : List (BlockInfo H)} {fin : H}
    {f : BlockInfo H} (hf : lookup bs fin = some f) (hU : f.audited = true)
    (hd : ∀ a ∈ ancestry bs f, a.disregarded = false) : acceptable r bs fin f = true := by
  have hfin : f.hash = fin := (lookup_some_mem hf).2
  have hF : ∀ a ∈ ancestry bs f, a.hash ∈ finalizedAncestors bs fin := by
    intro a ha
    unfold finalizedAncestors
    rw [hf]
    exact List.mem_map_of_mem ha
  unfold acceptable
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  refine ⟨⟨⟨⟨?_, hU⟩, ?_⟩, fun a ha => Or.inl (hF a ha)⟩, hd⟩
  · rw [← hfin]; exact List.mem_map_of_mem (head_mem_ancestry bs f)
  · cases r
    · rfl
    · simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact fun a ha => Or.inl (hF a ha)

/-- A best head exists when the finalized block is known, audited and has no disregarded
    ancestor. -/
theorem bestHeads_ne_nil (r : AuditReading) {bs : List (BlockInfo H)} {fin : H} {f : BlockInfo H}
    (hf : lookup bs fin = some f) (hU : f.audited = true)
    (hd : ∀ a ∈ ancestry bs f, a.disregarded = false) : bestHeads r bs fin ≠ [] := by
  have hacc := finalized_acceptable r hf hU hd
  have hfb : f ∈ bs := (lookup_some_mem hf).1
  intro hnil
  unfold bestHeads maxMetric at hnil
  simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq] at hnil
  -- Some acceptable block attains the maximum, contradicting the empty filter.
  rcases foldl_max_cases ((bs.filter (acceptable r bs fin)).map (metric bs)) 0 with h0 | hm
  · -- The maximum is 0, so f itself (with m(f) ≤ 0) attains it.
    have hle : metric bs f ≤ ((bs.filter (acceptable r bs fin)).map (metric bs)).foldl max 0 :=
      le_foldl_max _ _ _ (Or.inl (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hfb, hacc⟩, rfl⟩))
    rw [h0] at hle
    exact hnil f (List.mem_filter.mpr ⟨hfb, hacc⟩) (by rw [h0]; omega)
  · obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact hnil b hb he

/-! ## The best chain as a GRANDPA voting rule (note v0.8.1-A91)

`votingHeads r bs fin E` generalises `bestHeads` from $\mathbf{H}^\natural$ to a base block $E$, as
GRANDPA's voting rule $A(v, s, E)$ needs. -/

/-- A block's ancestors are in the store when the block is. -/
theorem mem_ancestry_cases {bs : List (BlockInfo H)} {b a : BlockInfo H} (h : a ∈ ancestry bs b) :
    a = b ∨ ∃ p, lookup bs b.parent = some p ∧ p.slot < b.slot ∧ a ∈ ancestry bs p := by
  rw [ancestry_eq] at h
  rcases List.mem_cons.mp h with h | h
  · exact Or.inl h
  · right
    revert h
    split
    · rename_i p hp
      split
      · rename_i hlt
        exact fun h => ⟨p, hp, hlt, h⟩
      · intro h; cases h
    · intro h; cases h

theorem ancestry_mem_store {bs : List (BlockInfo H)} {b a : BlockInfo H} (hb : b ∈ bs)
    (h : a ∈ ancestry bs b) : a ∈ bs := by
  rcases mem_ancestry_cases h with rfl | ⟨p, hp, hlt, ha⟩
  · exact hb
  · exact ancestry_mem_store (lookup_some_mem hp).1 ha
termination_by b.slot

/-- $\mathbf{A}$ is transitive: an ancestor's ancestors are ancestors. -/
theorem ancestry_subset {bs : List (BlockInfo H)} {b a : BlockInfo H} (h : a ∈ ancestry bs b) :
    ∀ x ∈ ancestry bs a, x ∈ ancestry bs b := by
  rcases mem_ancestry_cases h with rfl | ⟨p, hp, hlt, ha⟩
  · exact fun x hx => hx
  · intro x hx
    have hx' := ancestry_subset ha x hx
    rw [ancestry_eq bs b, hp]
    simp only [hlt, ite_true]
    exact List.mem_cons_of_mem _ hx'
termination_by b.slot

/-- $\mathbf{A}(\mathbf{H})$ is a chain: of two of its blocks, one is an ancestor of the other. -/
theorem ancestry_total {bs : List (BlockInfo H)} {b x y : BlockInfo H} (hx : x ∈ ancestry bs b)
    (hy : y ∈ ancestry bs b) : x ∈ ancestry bs y ∨ y ∈ ancestry bs x := by
  rcases mem_ancestry_cases hx with rfl | ⟨p, hp, hlt, hx'⟩
  · exact Or.inr hy
  · rcases mem_ancestry_cases hy with rfl | ⟨p', hp', _, hy'⟩
    · exact Or.inl hx
    · rw [hp] at hp'
      cases hp'
      exact ancestry_total hx' hy'
termination_by b.slot

/-- With unique hashes, the known block with a given hash is the one `lookup` finds. -/
theorem lookup_of_mem {bs : List (BlockInfo H)} (hnd : (bs.map (·.hash)).Nodup) {b : BlockInfo H}
    (hb : b ∈ bs) : lookup bs b.hash = some b :=
  (lookup_eq_some_iff hnd b.hash b).mpr ⟨hb, rfl⟩

/-- Acceptability spelled out: (19.1); (19.2), read per `r`; (19.3) on unfinalized ancestors; and
    §17.3's disregard rule on every ancestor. -/
theorem acceptable_iff (r : AuditReading) (bs : List (BlockInfo H)) (fin : H) (b : BlockInfo H) :
    acceptable r bs fin b = true ↔
      fin ∈ (ancestry bs b).map (·.hash) ∧ b.audited = true ∧
      (r = .chain → ∀ a ∈ ancestry bs b, a.hash ∉ finalizedAncestors bs fin → a.audited = true) ∧
      (∀ a ∈ ancestry bs b, a.hash ∉ finalizedAncestors bs fin → equivocates bs a = false) ∧
      (∀ a ∈ ancestry bs b, a.disregarded = false) := by
  cases r <;>
  simp only [acceptable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_true, reduceCtorEq, false_implies, true_and, true_implies,
    Decidable.or_iff_not_imp_left, and_assoc]

/-- The shape shared by `bestHeads` and `votingHeads`: the blocks passing `p` that maximise $m$. -/
theorem mem_maxHeads_iff (bs : List (BlockInfo H)) (p : BlockInfo H → Bool) (h : H) :
    h ∈ ((bs.filter p).filter fun b => metric bs b = maxMetric bs (bs.filter p)).map (·.hash) ↔
      ∃ b ∈ bs, b.hash = h ∧ p b = true ∧ ∀ b' ∈ bs, p b' = true → metric bs b' ≤ metric bs b := by
  unfold maxMetric
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨b, ⟨⟨hb, hp⟩, hm⟩, rfl⟩
    refine ⟨b, hb, rfl, hp, fun b' hb' hp' => ?_⟩
    rw [hm]
    exact le_foldl_max _ _ _ (Or.inl (List.mem_map.mpr ⟨b', List.mem_filter.mpr ⟨hb', hp'⟩, rfl⟩))
  · rintro ⟨b, hb, rfl, hp, hmax⟩
    refine ⟨b, ⟨⟨hb, hp⟩, ?_⟩, rfl⟩
    apply Nat.le_antisymm
    · exact le_foldl_max _ _ _ (Or.inl (List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, hp⟩, rfl⟩))
    · rcases foldl_max_cases ((bs.filter p).map (metric bs)) 0 with h0 | hm
      · rw [h0]; exact Nat.zero_le _
      · obtain ⟨b'', hb'', he⟩ := List.mem_map.mp hm
        obtain ⟨hb''bs, hp''⟩ := List.mem_filter.mp hb''
        rw [← he]; exact hmax b'' hb''bs hp''

/-- Some block passing `p` attains the maximum, so the maximisers are not empty. -/
theorem maxHeads_ne_nil (bs : List (BlockInfo H)) (p : BlockInfo H → Bool)
    (hex : ∃ b ∈ bs, p b = true) :
    ((bs.filter p).filter fun b => metric bs b = maxMetric bs (bs.filter p)).map (·.hash) ≠ [] := by
  obtain ⟨f, hfb, hpf⟩ := hex
  intro hnil
  unfold maxMetric at hnil
  simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq] at hnil
  rcases foldl_max_cases ((bs.filter p).map (metric bs)) 0 with h0 | hm
  · exact hnil f (List.mem_filter.mpr ⟨hfb, hpf⟩) (by
      have hle : metric bs f ≤ ((bs.filter p).map (metric bs)).foldl max 0 :=
        le_foldl_max _ _ _ (Or.inl (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hfb, hpf⟩, rfl⟩))
      rw [h0] at hle ⊢; omega)
  · obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact hnil b hb he

/-- The voting heads for base $E$ (note v0.8.1-A91): exactly the hashes of known acceptable blocks
    whose chain contains $E$ and whose $m$ (19.4) is at least that of every such block. -/
theorem mem_votingHeads_iff (r : AuditReading) (bs : List (BlockInfo H)) (fin E h : H) :
    h ∈ votingHeads r bs fin E ↔
      ∃ b ∈ bs, b.hash = h ∧ acceptable r bs fin b = true ∧ E ∈ (ancestry bs b).map (·.hash) ∧
        ∀ b' ∈ bs, acceptable r bs fin b' = true → E ∈ (ancestry bs b').map (·.hash) →
          metric bs b' ≤ metric bs b := by
  unfold votingHeads
  rw [mem_maxHeads_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_imp, and_assoc]

/-- At $E = \mathbf{H}^\natural$ the voting rule is the best chain of §19. -/
theorem votingHeads_finalized (r : AuditReading) (bs : List (BlockInfo H)) (fin : H) :
    votingHeads r bs fin fin = bestHeads r bs fin := by
  have hp : (fun b => acceptable r bs fin b && decide (fin ∈ (ancestry bs b).map (·.hash))) =
      acceptable r bs fin := by
    funext b
    cases hb : acceptable r bs fin b
    · rfl
    · simp only [Bool.true_and, decide_eq_true_eq]
      exact acceptable_extends_finalized hb
  unfold votingHeads bestHeads
  simp only [hp]

/-- With unique hashes, the voting rule from any finalized base $E \in \mathbf{A}(\mathbf{H}^\natural)$
    is the best chain of §19: every acceptable block already contains $E$. -/
theorem votingHeads_of_finalized (r : AuditReading) {bs : List (BlockInfo H)}
    (hnd : (bs.map (·.hash)).Nodup) {fin E : H} (hE : E ∈ finalizedAncestors bs fin) :
    votingHeads r bs fin E = bestHeads r bs fin := by
  have hc : ∀ b, acceptable r bs fin b = true → b ∈ bs → E ∈ (ancestry bs b).map (·.hash) := by
    intro b hb hbs
    unfold finalizedAncestors at hE
    split at hE
    · rename_i f hf
      obtain ⟨f', hf'A, hf'h⟩ := List.mem_map.mp (acceptable_extends_finalized hb)
      have hf'bs := ancestry_mem_store hbs hf'A
      have : f' = f := by
        have := lookup_of_mem hnd hf'bs; rw [hf'h, hf] at this; cases this; rfl
      subst this
      obtain ⟨e, heA, rfl⟩ := List.mem_map.mp hE
      exact List.mem_map_of_mem (ancestry_subset hf'A e heA)
    · cases hE
  have hfil : (bs.filter fun b => acceptable r bs fin b && decide (E ∈ (ancestry bs b).map (·.hash)))
      = bs.filter (acceptable r bs fin) := by
    apply List.filter_congr
    intro b hbs
    cases hb : acceptable r bs fin b
    · rfl
    · simp only [Bool.true_and, decide_eq_true_eq]
      exact hc b hb hbs
  unfold votingHeads bestHeads
  simp only [hfil]

/-- When the voting rule waits (note v0.8.1-A91): exactly when no known acceptable block has $E$
    in its chain. -/
theorem votingHeads_eq_nil_iff (r : AuditReading) (bs : List (BlockInfo H)) (fin E : H) :
    votingHeads r bs fin E = [] ↔
      ∀ b ∈ bs, acceptable r bs fin b = true → E ∉ (ancestry bs b).map (·.hash) := by
  constructor
  · intro hnil b hb hacc hE
    exact maxHeads_ne_nil bs _ ⟨b, hb, by simp only [hacc, hE, decide_true, Bool.and_self]⟩ hnil
  · intro hno
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro h hh
    obtain ⟨b, hb, _, hacc, hE, _⟩ := (mem_votingHeads_iff r bs fin E h).mp hh
    exact hno b hb hacc hE

/-- Totality (note v0.8.1-A91; generalises `bestHeads_ne_nil`): the voting rule returns a head when
    $E$ is known, extends $\mathbf{H}^\natural$ (19.1), is audited (19.2, read per `r`), has no
    unfinalized ancestor that equivocates (19.3), and has no disregarded ancestor (§17.3). Each head
    then has $E$ in its chain (`mem_votingHeads_iff`). -/
theorem votingHeads_ne_nil (r : AuditReading) {bs : List (BlockInfo H)} {fin E : H}
    {e : BlockInfo H} (he : lookup bs E = some e) (hfin : fin ∈ (ancestry bs e).map (·.hash))
    (hU : e.audited = true)
    (hUc : r = .chain → ∀ a ∈ ancestry bs e, a.hash ∉ finalizedAncestors bs fin → a.audited = true)
    (heq : ∀ a ∈ ancestry bs e, a.hash ∉ finalizedAncestors bs fin → equivocates bs a = false)
    (hd : ∀ a ∈ ancestry bs e, a.disregarded = false) : votingHeads r bs fin E ≠ [] := by
  have hacc : acceptable r bs fin e = true :=
    (acceptable_iff r bs fin e).mpr ⟨hfin, hU, hUc, heq, hd⟩
  obtain ⟨heb, hh⟩ := lookup_some_mem he
  intro hnil
  exact (votingHeads_eq_nil_iff r bs fin E).mp hnil e heb hacc
    (hh ▸ List.mem_map_of_mem (head_mem_ancestry bs e))

/-- Totality from a finalized base: with unique hashes, when $E \in \mathbf{A}(\mathbf{H}^\natural)$ and the
    finalized block is audited and has no disregarded ancestor, the voting rule returns a head. -/
theorem votingHeads_ne_nil_of_finalized (r : AuditReading) {bs : List (BlockInfo H)}
    (hnd : (bs.map (·.hash)).Nodup) {fin E : H} {f : BlockInfo H} (hE : E ∈ finalizedAncestors bs fin)
    (hf : lookup bs fin = some f) (hU : f.audited = true)
    (hd : ∀ a ∈ ancestry bs f, a.disregarded = false) : votingHeads r bs fin E ≠ [] := by
  rw [votingHeads_of_finalized r hnd hE]
  exact bestHeads_ne_nil r hf hU hd

/-- The voting rule waits when $E$ is not a known block. -/
theorem votingHeads_eq_nil_of_unknown (r : AuditReading) {bs : List (BlockInfo H)} {fin E : H}
    (hE : ∀ b ∈ bs, b.hash ≠ E) : votingHeads r bs fin E = [] := by
  apply (votingHeads_eq_nil_iff r bs fin E).mpr
  intro b hb _ hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  exact hE a (ancestry_mem_store hb ha) rfl

/-- What a head for an unfinalized base $E$ needs of $E$ (note v0.8.1-A91), under either reading
    and with unique hashes: $E$ extends $\mathbf{H}^\natural$ (19.1), no block of its unfinalized
    chain equivocates (19.3), none of its chain is disregarded (§17.3), and under the `chain` reading
    every unfinalized block of its chain, $E$ included, is audited. -/
theorem votingHeads_ne_nil_needs (r : AuditReading) {bs : List (BlockInfo H)}
    (hnd : (bs.map (·.hash)).Nodup) {fin E : H} {e : BlockInfo H} (he : lookup bs E = some e)
    (hunf : E ∉ finalizedAncestors bs fin) (hne : votingHeads r bs fin E ≠ []) :
    fin ∈ (ancestry bs e).map (·.hash) ∧
      (r = .chain → ∀ a ∈ ancestry bs e, a.hash ∉ finalizedAncestors bs fin → a.audited = true) ∧
      (∀ a ∈ ancestry bs e, a.hash ∉ finalizedAncestors bs fin → equivocates bs a = false) ∧
      (∀ a ∈ ancestry bs e, a.disregarded = false) := by
  have hex : ∃ b ∈ bs, acceptable r bs fin b = true ∧ E ∈ (ancestry bs b).map (·.hash) := by
    refine Classical.byContradiction fun hno => hne ((votingHeads_eq_nil_iff r bs fin E).mpr ?_)
    intro b hb hacc hE
    exact hno ⟨b, hb, hacc, hE⟩
  obtain ⟨b, hbs, hacc, hEb⟩ := hex
  obtain ⟨hfinb, _, hUcb, heqb, hdb⟩ := (acceptable_iff r bs fin b).mp hacc
  obtain ⟨e', he'A, he'h⟩ := List.mem_map.mp hEb
  have : e' = e := by
    have := lookup_of_mem hnd (ancestry_mem_store hbs he'A); rw [he'h, he] at this
    cases this; rfl
  subst this
  have hsub := ancestry_subset he'A
  refine ⟨?_, fun hr a ha => hUcb hr a (hsub a ha), fun a ha => heqb a (hsub a ha),
    fun a ha => hdb a (hsub a ha)⟩
  obtain ⟨f', hf'A, hf'h⟩ := List.mem_map.mp hfinb
  rcases ancestry_total he'A hf'A with hef | hfe
  · -- $E$ would be an ancestor of $\mathbf{H}^\natural$, hence finalized.
    exfalso
    apply hunf
    unfold finalizedAncestors
    rw [← hf'h, lookup_of_mem hnd (ancestry_mem_store hbs hf'A), ← he'h]
    exact List.mem_map_of_mem hef
  · rw [← hf'h]; exact List.mem_map_of_mem hfe

/-- The exact wait condition for an unfinalized base under the `chain` reading of (19.2) (note
    v0.8.1-A91), with unique hashes: the voting rule returns a head iff $E$'s block is acceptable,
    i.e. (`acceptable_iff`) iff $E$ extends $\mathbf{H}^\natural$, every unfinalized block of its chain
    is audited and does not equivocate, and none of its chain is disregarded. -/
theorem votingHeads_chain_ne_nil_iff {bs : List (BlockInfo H)} (hnd : (bs.map (·.hash)).Nodup)
    {fin E : H} {e : BlockInfo H} (he : lookup bs E = some e)
    (hunf : E ∉ finalizedAncestors bs fin) :
    votingHeads .chain bs fin E ≠ [] ↔ acceptable .chain bs fin e = true := by
  constructor
  · intro hne
    obtain ⟨hfin, hUc, heq, hd⟩ := votingHeads_ne_nil_needs .chain hnd he hunf hne
    have hh := (lookup_some_mem he).2
    refine (acceptable_iff .chain bs fin e).mpr ⟨hfin, ?_, hUc, heq, hd⟩
    exact hUc rfl e (head_mem_ancestry bs e) (hh ▸ hunf)
  · intro hacc
    obtain ⟨hfin, hU, hUc, heq, hd⟩ := (acceptable_iff .chain bs fin e).mp hacc
    exact votingHeads_ne_nil .chain he hfin hU hUc heq hd

/-- A voting head (note v0.8.1-A91) is acceptable and has the base $E$ in its chain. -/
theorem votingHead?_contains_base {r : AuditReading} {bs : List (BlockInfo H)} {fin E h : H}
    (hb : votingHead? r bs fin E = some h) :
    ∃ b ∈ bs, b.hash = h ∧ acceptable r bs fin b = true ∧ E ∈ (ancestry bs b).map (·.hash) := by
  unfold votingHead? at hb
  obtain ⟨b, hbs, hh, hacc, hE, _⟩ := (mem_votingHeads_iff r bs fin E h).mp (List.mem_of_head? hb)
  exact ⟨b, hbs, hh, hacc, hE⟩

end JAM.BestChain
