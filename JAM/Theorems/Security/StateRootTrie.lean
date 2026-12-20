import JAM.Trie

/-!
# The state trie is binding (GP v0.8.1 Appendix D.2)

Security theorems, tier 1. Two dictionaries with 31-octet keys that differ but have the same Merkle
root $M$ (GP §D.2, `JAM.Trie.root`) yield, by an explicit function (`extractRoot`), a break of
Blake2b-256: a **collision** or a **preimage of zero**, for $\mathcal{H}_{255}$, the hash with its
first bit cleared. Neither weakening can be avoided for the paper's trie:

* **The first bit of a left child is dropped.** $B(l, r) = [0] \frown \text{bits}(l)_{1\dots}
  \frown \text{bits}(r)$ (GP §D.2) keeps only 255 bits of $l$, so two left children whose hashes
  differ only in their first bit give the same branch node.
* **An empty subtree is $\zerohash$** (GP §D.2), not the hash of anything, so a non-empty subtree
  in one trie can face an empty one in the other: then the root says only that a node hashes to
  zero.

So the root binds the dictionary up to a break of $\mathcal{H}_{255}$ (a collision or a preimage
of zero), not of full Blake2b-256. `extractRoot_valid` says anything extracted is such a break (no
hypothesis); `root_binding` says something is extracted when the dictionaries differ.
See `docs/security.md`, "State root".
-/

namespace JAM.Security.StateRoot

open JAM.Trie

/-- $\mathcal{H}$, Blake2b-256 (GP §3.8), on octet lists: `Trie.hashNode`. -/
def H (x : List UInt8) : List UInt8 := (Blake2b.hash256 ⟨x.toArray⟩).toList

/-- A hash with its first bit (the high bit of its first octet, GP `bits`) cleared. -/
def trunc : List UInt8 → List UInt8
  | b :: t => (b &&& 0x7f) :: t
  | [] => []

/-- $\mathcal{H}_{255}$: $\mathcal{H}$ with its first bit cleared, what a branch node keeps of its
    left child. -/
def H255 (x : List UInt8) : List UInt8 := trunc (H x)

/-- A break of $\mathcal{H}_{255}$. -/
inductive Break where
  /-- two octet strings with the same $\mathcal{H}_{255}$ -/
  | collision (x y : List UInt8)
  /-- an octet string whose $\mathcal{H}_{255}$ is zero -/
  | zeroPreimage (x : List UInt8)
  deriving Repr, DecidableEq

/-- What a break must satisfy: distinct strings with equal $\mathcal{H}_{255}$, or
    $\mathcal{H}_{255}(x) = 0^{256}$ (the first bit cleared, so 255 zero bits). -/
def Break.Valid : Break → Prop
  | .collision x y => x ≠ y ∧ H255 x = H255 y
  | .zeroPreimage x => H255 x = zeroHash

/-! ## Node lemmas -/

/-- `ByteArray.toList` lists the underlying array. -/
theorem byteArray_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  suffices h : ∀ i r, ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i by
    simpa [ByteArray.toList] using h 0 []
  intro i r
  induction i, r using ByteArray.toList.loop.induct bs with
  | case1 i r h ih =>
    rw [ByteArray.toList.loop, ite_eq_left h, ih]
    have hi : i < bs.data.toList.length := by rw [Array.length_toList]; exact h
    rw [List.reverse_cons, List.append_assoc, List.drop_eq_getElem_cons hi, List.singleton_append]
    have hb : bs.get! i = bs.data.toList[i] := by
      show bs.data[i]! = bs.data.toList[i]
      simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
    rw [hb]
  | case2 i r h =>
    rw [ByteArray.toList.loop, ite_eq_right h]
    have : bs.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_lt h
    simp [List.drop_eq_nil_of_le this]

theorem length_H (x : List UInt8) : (H x).length = 32 := by
  simp [H, byteArray_toList, Blake2b.hash256, Blake2b.hash]

theorem hashNode_eq_H (x : List UInt8) : hashNode x = H x := rfl

theorem length_merkle (fuel depth : Nat) (d : List (List UInt8 × List UInt8)) :
    (merkle fuel depth d).length = 32 := by
  induction fuel generalizing depth d with
  | zero =>
    match d with
    | [] => simp [merkle, zeroHash]
    | [(k, v)] => simp [merkle, hashNode_eq_H, length_H]
    | _ :: _ :: _ => simp [merkle, zeroHash]
  | succ f _ =>
    match d with
    | [] => simp [merkle, zeroHash]
    | [(k, v)] => simp [merkle, hashNode_eq_H, length_H]
    | _ :: _ :: _ => simp only [merkle]; exact length_H _

theorem branch_eq (l r : List UInt8) : branch l r = trunc l ++ r := by
  cases l <;> rfl

theorem trunc_length (l : List UInt8) : (trunc l).length = l.length := by
  cases l <;> rfl

/-- Equal branch nodes over 32-octet children: the left children agree up to their first bit,
    the right children exactly. -/
theorem branch_inj {l₁ r₁ l₂ r₂ : List UInt8} (hl₁ : l₁.length = 32) (hl₂ : l₂.length = 32)
    (h : branch l₁ r₁ = branch l₂ r₂) : trunc l₁ = trunc l₂ ∧ r₁ = r₂ := by
  rw [branch_eq, branch_eq] at h
  exact List.append_inj h (by simp [trunc_length, hl₁, hl₂])

theorem head_lt_of_and {b : UInt8} : (b &&& 0x7f).toNat < 128 := by
  rw [UInt8.toNat_and]
  have := Nat.and_le_right (n := b.toNat) (m := (0x7f : UInt8).toNat)
  simp at this ⊢; omega

/-- A leaf is not a branch over a 32-octet left child: the first bit of a leaf is 1, of a branch 0. -/
theorem leaf_ne_branch (k v l r : List UInt8) (hl : l.length = 32) : leaf k v ≠ branch l r := by
  match l, hl with
  | b :: t, _ =>
    intro h
    have hb := head_lt_of_and (b := b)
    unfold leaf at h
    simp only [branch] at h
    split at h
    · rename_i hv
      have := congrArg List.head? h
      simp only [List.head?_cons, Option.some.injEq, List.cons_append] at this
      rw [← this] at hb
      simp [UInt8.toNat_ofNat] at hb
      omega
    · have := congrArg List.head? h
      simp only [List.head?_cons, Option.some.injEq, List.cons_append] at this
      rw [← this] at hb
      simp at hb

/-- Equal leaves have equal keys, and values that are equal or collide under $\mathcal{H}$ (both
    regular leaves). -/
theorem toNat_leafHead {n : Nat} (hn : n ≤ 32) : (UInt8.ofNat (0x80 + n)).toNat = 0x80 + n := by
  simp [UInt8.toNat_ofNat]; omega

theorem leaf_inj {k₁ v₁ k₂ v₂ : List UInt8} (h : leaf k₁ v₁ = leaf k₂ v₂) :
    k₁ = k₂ ∧ (v₁ = v₂ ∨ H v₁ = H v₂) := by
  unfold leaf at h
  by_cases h₁ : v₁.length ≤ 32 <;> by_cases h₂ : v₂.length ≤ 32 <;>
    simp only [h₁, h₂, ite_true, ite_false, List.cons_append, List.append_assoc] at h <;>
    have hh := (List.cons.inj h).1 <;> have ht := (List.cons.inj h).2
  · have hlen : v₁.length = v₂.length := by
      have := congrArg UInt8.toNat hh
      rw [toNat_leafHead h₁, toNat_leafHead h₂] at this; omega
    have hk : k₁.length = k₂.length := by
      have := congrArg List.length ht
      simp only [List.length_append, List.length_replicate] at this; omega
    obtain ⟨rfl, hv⟩ := List.append_inj ht hk
    obtain ⟨rfl, _⟩ := List.append_inj hv hlen
    exact ⟨rfl, .inl rfl⟩
  · have := congrArg UInt8.toNat hh
    rw [toNat_leafHead h₁] at this; simp at this; omega
  · have := congrArg UInt8.toNat hh
    rw [toNat_leafHead (by omega : v₂.length ≤ 32)] at this; simp at this; omega
  · have hk : k₁.length = k₂.length := by
      have := congrArg List.length ht
      have h1 := length_H v₁; have h2 := length_H v₂
      simp only [H] at h1 h2
      simp only [List.length_append] at this; omega
    obtain ⟨rfl, hv⟩ := List.append_inj ht hk
    exact ⟨rfl, .inr hv⟩

/-! ## The node above a dictionary, and the extractor -/

/-- The node whose hash `merkle` returns: none for $\zerohash$ (an empty dictionary, or out of
    fuel), else the leaf or branch node. -/
def node? : Nat → Nat → List (List UInt8 × List UInt8) → Option (List UInt8)
  | _, _, [] => none
  | _, _, [(k, v)] => some (leaf k v)
  | 0, _, _ => none
  | fuel + 1, depth, d =>
    some (branch (merkle fuel (depth + 1) (d.filter fun (k, _) => !bit k depth))
      (merkle fuel (depth + 1) (d.filter fun (k, _) => bit k depth)))

theorem merkle_eq (fuel depth : Nat) (d : List (List UInt8 × List UInt8)) :
    merkle fuel depth d = match node? fuel depth d with
      | none => zeroHash
      | some n => H n := by
  match fuel, d with
  | _, [] => simp [merkle, node?]
  | _, [(k, v)] => simp [merkle, node?, hashNode_eq_H]
  | 0, _ :: _ :: _ => simp [merkle, node?]
  | _ + 1, _ :: _ :: _ => simp only [merkle, node?]; rfl

theorem node?_multi (fuel depth : Nat) (d : List (List UInt8 × List UInt8)) (hd : 2 ≤ d.length) :
    node? (fuel + 1) depth d =
      some (branch (merkle fuel (depth + 1) (d.filter fun (k, _) => !bit k depth))
        (merkle fuel (depth + 1) (d.filter fun (k, _) => bit k depth))) := by
  match d, hd with
  | _ :: _ :: _, _ => simp only [node?]

theorem node?_zero_multi (depth : Nat) (d : List (List UInt8 × List UInt8)) (hd : 2 ≤ d.length) :
    node? 0 depth d = none := by
  match d, hd with
  | _ :: _ :: _, _ => simp only [node?]

/-- The extractor: walk two tries in parallel, at depth `depth` with `fuel` levels left, to the
    first pair of nodes (or regular-leaf values) that differ although their hashes agree, or to a
    node facing an empty subtree. -/
def extract : Nat → Nat → List (List UInt8 × List UInt8) → List (List UInt8 × List UInt8) →
    Option Break
  | fuel, depth, d₁, d₂ =>
    match node? fuel depth d₁, node? fuel depth d₂ with
    | none, none => none
    | some n, none => some (.zeroPreimage n)
    | none, some n => some (.zeroPreimage n)
    | some n₁, some n₂ =>
      if n₁ ≠ n₂ then some (.collision n₁ n₂)
      else match d₁, d₂ with
        | [(_, v₁)], [(_, v₂)] => if v₁ ≠ v₂ then some (.collision v₁ v₂) else none
        | _, _ =>
          match fuel with
          | 0 => none
          | f + 1 =>
            match extract f (depth + 1) (d₁.filter fun (k, _) => !bit k depth)
                (d₂.filter fun (k, _) => !bit k depth) with
            | some b => some b
            | none => extract f (depth + 1) (d₁.filter fun (k, _) => bit k depth)
                (d₂.filter fun (k, _) => bit k depth)

/-- The extractor on two state dictionaries: $M$ starts at depth 0 with 248 levels (`Trie.root`). -/
def extractRoot (d₁ d₂ : OctetDict) : Option Break := extract 248 0 d₁.toList d₂.toList

/-! ## Soundness: whatever is extracted is a break -/

theorem trunc_zeroHash : trunc zeroHash = zeroHash := rfl

theorem node?_some_zero {depth : Nat} {d : List (List UInt8 × List UInt8)} {n : List UInt8}
    (h : node? 0 depth d = some n) : ∃ k v, d = [(k, v)] ∧ n = leaf k v := by
  match d, h with
  | [(k, v)], h => simp only [node?, Option.some.injEq] at h; exact ⟨k, v, rfl, h.symm⟩
  | _ :: _ :: _, h => simp [node?] at h

theorem node?_some_succ {f depth : Nat} {d : List (List UInt8 × List UInt8)} {n : List UInt8}
    (h : node? (f + 1) depth d = some n) :
    (∃ k v, d = [(k, v)] ∧ n = leaf k v) ∨
    (2 ≤ d.length ∧ n = branch (merkle f (depth + 1) (d.filter fun (k, _) => !bit k depth))
      (merkle f (depth + 1) (d.filter fun (k, _) => bit k depth))) := by
  match d, h with
  | [(k, v)], h => simp only [node?, Option.some.injEq] at h; exact .inl ⟨k, v, rfl, h.symm⟩
  | _ :: _ :: _, h =>
    simp only [node?, Option.some.injEq] at h; exact .inr ⟨by simp, h.symm⟩

/-- Soundness of `extract`: if the two subtries hash alike up to the first bit, anything extracted
    is a break of $\mathcal{H}_{255}$. -/
theorem extract_valid : ∀ (fuel depth : Nat) (d₁ d₂ : List (List UInt8 × List UInt8)) (b : Break),
    trunc (merkle fuel depth d₁) = trunc (merkle fuel depth d₂) →
    extract fuel depth d₁ d₂ = some b → b.Valid := by
  intro fuel
  induction fuel with
  | zero =>
    intro depth d₁ d₂ b hm he
    rw [merkle_eq, merkle_eq] at hm
    unfold extract at he
    split at he
    · simp at he
    · rename_i n h₁ h₂
      rw [h₁, h₂] at hm
      simp only [Option.some.injEq] at he; subst he
      exact hm
    · rename_i n h₁ h₂
      rw [h₁, h₂] at hm
      simp only [Option.some.injEq] at he; subst he
      exact hm.symm
    · rename_i n₁ n₂ h₁ h₂
      rw [h₁, h₂] at hm
      split at he
      · simp only [Option.some.injEq] at he; subst he; exact ⟨by assumption, hm⟩
      · rename_i hn
        obtain ⟨k₁, v₁, rfl, rfl⟩ := node?_some_zero h₁
        obtain ⟨k₂, v₂, rfl, rfl⟩ := node?_some_zero h₂
        simp only [ne_eq, Decidable.not_not] at hn
        simp only at he
        split at he
        · simp only [Option.some.injEq] at he; subst he
          rename_i hv
          rcases (leaf_inj hn).2 with hv' | hv'
          · exact absurd hv' hv
          · exact ⟨hv, by simp [H255, hv']⟩
        · simp at he
  | succ f ih =>
    intro depth d₁ d₂ b hm he
    rw [merkle_eq, merkle_eq] at hm
    unfold extract at he
    split at he
    · simp at he
    · rename_i n h₁ h₂
      rw [h₁, h₂] at hm
      simp only [Option.some.injEq] at he; subst he
      exact hm
    · rename_i n h₁ h₂
      rw [h₁, h₂] at hm
      simp only [Option.some.injEq] at he; subst he
      exact hm.symm
    · rename_i n₁ n₂ h₁ h₂
      rw [h₁, h₂] at hm
      split at he
      · simp only [Option.some.injEq] at he; subst he; exact ⟨by assumption, hm⟩
      · rename_i hn
        simp only [ne_eq, Decidable.not_not] at hn
        subst hn
        rcases node?_some_succ h₁ with ⟨k₁, v₁, rfl, rfl⟩ | ⟨hd₁, rfl⟩ <;>
          rcases node?_some_succ h₂ with ⟨k₂, v₂, hd₂, hn⟩ | ⟨hd₂, hn⟩
        · subst hd₂
          simp only at he
          split at he
          · simp only [Option.some.injEq] at he; subst he
            rename_i hv
            rcases (leaf_inj hn).2 with hv' | hv'
            · exact absurd hv' hv
            · exact ⟨hv, by simp [H255, hv']⟩
          · simp at he
        · exact absurd hn (leaf_ne_branch _ _ _ _ (length_merkle _ _ _))
        · exact absurd hn.symm (leaf_ne_branch _ _ _ _ (length_merkle _ _ _))
        · obtain ⟨hl, hr⟩ := branch_inj (length_merkle _ _ _) (length_merkle _ _ _) hn
          split at he
          · simp at hd₁
          · simp only at he
            split at he
            · rename_i b' hb'
              simp only [Option.some.injEq] at he; subst he
              exact ih _ _ _ _ hl hb'
            · exact ih _ _ _ _ (congrArg trunc hr) he

/-! ## Completeness: differing dictionaries yield a break -/

/-- Any two entries of a subtrie at depth `depth`, with `fuel` levels left, have keys that differ
    at some bit the remaining levels look at. -/
def Sep (fuel depth : Nat) (d : List (List UInt8 × List UInt8)) : Prop :=
  d.Pairwise fun p q => ∃ i, depth ≤ i ∧ i < depth + fuel ∧ bit p.1 i ≠ bit q.1 i

theorem Sep.filter {f depth : Nat} {d : List (List UInt8 × List UInt8)}
    (P : List UInt8 × List UInt8 → Bool)
    (hP : ∀ p q, P p = true → P q = true → bit p.1 depth = bit q.1 depth)
    (h : Sep (f + 1) depth d) : Sep f (depth + 1) (d.filter P) := by
  unfold Sep at *
  refine List.Pairwise.imp_of_mem ?_ (h.filter P)
  intro a b ha hb ⟨i, h1, h2, h3⟩
  rw [List.mem_filter] at ha hb
  refine ⟨i, ?_, by omega, h3⟩
  rcases Nat.lt_or_ge depth i with hi | hi
  · omega
  · have : i = depth := by omega
    subst this; exact absurd (hP a b ha.2 hb.2) h3

theorem Sep.length_le {depth : Nat} {d : List (List UInt8 × List UInt8)} (h : Sep 0 depth d) :
    d.length ≤ 1 := by
  match d, h with
  | [], _ => simp
  | [_], _ => simp
  | _ :: b :: _, h =>
    obtain ⟨i, h1, h2, _⟩ := List.rel_of_pairwise_cons h (List.mem_cons_self (a := b))
    omega

theorem Sep.left {f depth : Nat} {d : List (List UInt8 × List UInt8)} (h : Sep (f + 1) depth d) :
    Sep f (depth + 1) (d.filter fun (k, _) => !bit k depth) :=
  Sep.filter _ (fun ⟨a, _⟩ ⟨b, _⟩ ha hb => by simp at ha hb; simp [ha, hb]) h

theorem Sep.right {f depth : Nat} {d : List (List UInt8 × List UInt8)} (h : Sep (f + 1) depth d) :
    Sep f (depth + 1) (d.filter fun (k, _) => bit k depth) :=
  Sep.filter _ (fun ⟨a, _⟩ ⟨b, _⟩ ha hb => by simp at ha hb; simp [ha, hb]) h

theorem node?_none {fuel depth : Nat} {d : List (List UInt8 × List UInt8)} (hs : Sep fuel depth d)
    (h : node? fuel depth d = none) : d = [] := by
  match fuel, d, h with
  | _, [], _ => rfl
  | _, [_], h => simp [node?] at h
  | 0, _ :: _ :: _, _ => have := hs.length_le; simp at this
  | _ + 1, _ :: _ :: _, h => simp [node?] at h

/-- Membership differing in a dictionary differs in one of its two halves. -/
theorem diff_split {depth : Nat} {d₁ d₂ : List (List UInt8 × List UInt8)}
    (h : ∃ p, ¬(p ∈ d₁ ↔ p ∈ d₂)) :
    (∃ p, ¬(p ∈ d₁.filter (fun (k, _) => !bit k depth) ↔
      p ∈ d₂.filter (fun (k, _) => !bit k depth))) ∨
    (∃ p, ¬(p ∈ d₁.filter (fun (k, _) => bit k depth) ↔
      p ∈ d₂.filter (fun (k, _) => bit k depth))) := by
  obtain ⟨⟨a, c⟩, hp⟩ := h
  cases hb : bit a depth
  · exact .inl ⟨(a, c), by simpa [List.mem_filter, hb] using hp⟩
  · exact .inr ⟨(a, c), by simpa [List.mem_filter, hb] using hp⟩

/-- Completeness of `extract`: on separated dictionaries that differ but hash alike up to the first
    bit, it extracts something. -/
theorem extract_isSome : ∀ (fuel depth : Nat) (d₁ d₂ : List (List UInt8 × List UInt8)),
    Sep fuel depth d₁ → Sep fuel depth d₂ →
    trunc (merkle fuel depth d₁) = trunc (merkle fuel depth d₂) →
    (∃ p, ¬(p ∈ d₁ ↔ p ∈ d₂)) → (extract fuel depth d₁ d₂).isSome := by
  intro fuel
  induction fuel with
  | zero =>
    intro depth d₁ d₂ hs₁ hs₂ hm hd
    rw [merkle_eq, merkle_eq] at hm
    unfold extract
    split
    · rename_i h₁ h₂
      rw [node?_none hs₁ h₁, node?_none hs₂ h₂] at hd
      simp at hd
    · rfl
    · rfl
    · rename_i n₁ n₂ h₁ h₂
      split
      · rfl
      · rename_i hn
        obtain ⟨k₁, v₁, rfl, rfl⟩ := node?_some_zero h₁
        obtain ⟨k₂, v₂, rfl, rfl⟩ := node?_some_zero h₂
        simp only [ne_eq, Decidable.not_not] at hn
        obtain ⟨rfl, -⟩ := leaf_inj hn
        simp only
        split
        · rfl
        · rename_i hv
          simp only [ne_eq, Decidable.not_not] at hv; subst hv
          simp at hd
  | succ f ih =>
    intro depth d₁ d₂ hs₁ hs₂ hm hd
    rw [merkle_eq, merkle_eq] at hm
    unfold extract
    split
    · rename_i h₁ h₂
      rw [node?_none hs₁ h₁, node?_none hs₂ h₂] at hd
      simp at hd
    · rfl
    · rfl
    · rename_i n₁ n₂ h₁ h₂
      split
      · rfl
      · rename_i hn
        simp only [ne_eq, Decidable.not_not] at hn
        subst hn
        rcases node?_some_succ h₁ with ⟨k₁, v₁, rfl, rfl⟩ | ⟨hd₁, rfl⟩ <;>
          rcases node?_some_succ h₂ with ⟨k₂, v₂, hd₂, hn⟩ | ⟨hd₂, hn⟩
        · subst hd₂
          obtain ⟨rfl, -⟩ := leaf_inj hn
          simp only
          split
          · rfl
          · rename_i hv
            simp only [ne_eq, Decidable.not_not] at hv; subst hv
            simp at hd
        · exact absurd hn (leaf_ne_branch _ _ _ _ (length_merkle _ _ _))
        · exact absurd hn.symm (leaf_ne_branch _ _ _ _ (length_merkle _ _ _))
        · obtain ⟨hl, hr⟩ := branch_inj (length_merkle _ _ _) (length_merkle _ _ _) hn
          split
          · simp at hd₁
          · simp only
            split
            · rfl
            · rename_i hL
              rcases diff_split (depth := depth) hd with hd' | hd'
              · have := ih _ _ _ hs₁.left hs₂.left hl hd'
                rw [hL] at this; simp at this
              · exact ih _ _ _ hs₁.right hs₂.right (congrArg trunc hr) hd'

/-! ## The trie binds its dictionary -/

/-- Two 31-octet keys that agree on all 248 bits are equal. -/
theorem eq_of_bits {k₁ k₂ : List UInt8} (h₁ : k₁.length = 31) (h₂ : k₂.length = 31)
    (h : ∀ i < 248, bit k₁ i = bit k₂ i) : k₁ = k₂ := by
  apply List.ext_getElem (by omega)
  intro j hj₁ hj₂
  have byte : ∀ t < 8, (k₁[j]).toNat.testBit (7 - t) = (k₂[j]).toNat.testBit (7 - t) := by
    intro t ht
    have := h (8 * j + t) (by omega)
    simp only [bit] at this
    rw [show (8 * j + t) / 8 = j by omega, show (8 * j + t) % 8 = t by omega,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁,
      List.getElem?_eq_getElem hj₂] at this
    exact this
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro n
  rcases Nat.lt_or_ge n 8 with hn | hn
  · have := byte (7 - n) (by omega)
    rwa [show 7 - (7 - n) = n by omega] at this
  · have a := UInt8.toNat_lt k₁[j]; have b := UInt8.toNat_lt k₂[j]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by omega) hn)),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by omega) hn))]

theorem sep_toList {d : OctetDict} (hk : ∀ k ∈ d, k.length = 31) : Sep 248 0 d.toList := by
  unfold Sep
  refine List.Pairwise.imp_of_mem ?_ Std.ExtTreeMap.distinct_keys_toList
  intro a b ha hb hab
  have ka := hk a.1 (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp ha]; rfl))
  have kb := hk b.1 (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hb]; rfl))
  refine Classical.byContradiction fun hc => hab ?_
  have : a.1 = b.1 := eq_of_bits ka kb fun i hi =>
    Classical.byContradiction fun hne => hc ⟨i, by omega, by omega, hne⟩
  rw [this]; exact Std.ReflCmp.compare_self

theorem diff_toList {d₁ d₂ : OctetDict} (hne : d₁ ≠ d₂) : ∃ p, ¬(p ∈ d₁.toList ↔ p ∈ d₂.toList) := by
  refine Classical.byContradiction fun hc => hne (Std.ExtTreeMap.ext_getElem? fun k => ?_)
  have hiff : ∀ p, p ∈ d₁.toList ↔ p ∈ d₂.toList := fun p =>
    Classical.byContradiction fun h => hc ⟨p, h⟩
  cases h₁ : d₁[k]? with
  | some v =>
    exact ((Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp
      ((hiff (k, v)).mp (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr h₁)))).symm
  | none =>
    cases h₂ : d₂[k]? with
    | none => rfl
    | some v =>
      have := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp
        ((hiff (k, v)).mpr (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr h₂))
      rw [h₁] at this; cases this

/-- **Soundness** (no hypothesis): from two dictionaries with the same root, whatever `extractRoot`
    returns is a break of $\mathcal{H}_{255}$. -/
theorem extractRoot_valid {d₁ d₂ : OctetDict} {b : Break} (h : Trie.root d₁ = Trie.root d₂)
    (hb : extractRoot d₁ d₂ = some b) : b.Valid :=
  extract_valid 248 0 _ _ b (congrArg trunc h) hb

/-- **The trie is binding** (GP §D.2): two different dictionaries with 31-octet keys and the same
    root $M$ yield, by `extractRoot`, a collision or a preimage of zero for $\mathcal{H}_{255}$. -/
theorem root_binding {d₁ d₂ : OctetDict} (hk₁ : ∀ k ∈ d₁, k.length = 31)
    (hk₂ : ∀ k ∈ d₂, k.length = 31) (hne : d₁ ≠ d₂) (h : Trie.root d₁ = Trie.root d₂) :
    ∃ b, extractRoot d₁ d₂ = some b ∧ b.Valid := by
  have := extract_isSome 248 0 _ _ (sep_toList hk₁) (sep_toList hk₂) (congrArg trunc h)
    (diff_toList hne)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp this
  exact ⟨b, hb, extractRoot_valid h hb⟩

end JAM.Security.StateRoot
