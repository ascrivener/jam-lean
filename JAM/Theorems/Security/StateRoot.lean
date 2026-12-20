import JAM.StateDecode
import JAM.Theorems.Security.StateRootTrie

/-!
# State-root binding (GP v0.8.1 Appendix D)

Security theorems, tier 1. Two different states with the same state root $M_\sigma$ (GP §D.2,
`State.root`) yield, by an explicit function (`extractState`), a break of $\mathcal{H}_{255}$
(Blake2b-256 with its first bit cleared): a collision, or a preimage of zero. Read with the
classical hardness of Blake2b-256 (truncated to 255 bits), a polynomial-time classical adversary
cannot exhibit two different states with the same root.

The states are **canonical** (`State.Canonical`): the model's own inverse of $T$
(`StateDecode.decodeState`, GP §D.1) recovers each from its serialization $T(\sigma)$. That makes
$T$ injective (`serialize_injective`) and every state key 31 octets (`serialize_keys`); the trie
then binds $T(\sigma)$ (`root_binding`, `JAM.Theorems.Security.StateRootTrie`).

Not claimed: that the states the model reaches (genesis, `importBlock`) are canonical. And what
binds is $\sigma$ as the model holds it: the paper's state keys $C(s, \mathbf{x})$ keep only 27
octets of $\mathcal{H}(\mathbf{x})$ (GP §D.1), so two paper states whose storage or request keys
agree in those 27 octets have the same $T(\sigma)$ and the same root. See `docs/security.md`,
"State root".
-/

namespace JAM.Security.StateRoot

open JAM.StateDecode

/-- $\sigma$ is canonical: the model's inverse of $T$ (GP §D.1, `StateDecode.decodeState`) recovers
    it from $T(\sigma)$. Checkable by running the decoder. It fails on states the paper's encodings
    cannot hold: naturals beyond their fixed widths, hashes not of 32 octets, sequences not of the
    lengths `p` fixes, a storage or request key not of 27 octets, a preimage stored under a hash
    other than its own, two of the state's keys coinciding. -/
def _root_.JAM.State.Canonical (p : Params) (σ : State) : Prop :=
  decodeState p σ.serialize.toList = .ok σ

/-- The extractor on two states: `extractRoot` on their serializations $T(\sigma)$. -/
def extractState (σ₁ σ₂ : State) : Option Break := extractRoot σ₁.serialize σ₂.serialize

/-- $T$ (GP §D.1) is injective on canonical states. -/
theorem serialize_injective (p : Params) {σ₁ σ₂ : State} (h₁ : σ₁.Canonical p)
    (h₂ : σ₂.Canonical p) (h : σ₁.serialize = σ₂.serialize) : σ₁ = σ₂ := by
  unfold State.Canonical at h₁ h₂
  rw [h] at h₁
  rw [h₁] at h₂
  cases h₂; rfl

/-- A `forIn` in `Except` whose body only yields fails if its body fails, from every state, on
    some element. -/
theorem forIn_ne_ok {α σ ε : Type} {l : List α} {f : α → σ → Except ε (ForInStep σ)} {x : α}
    (hx : x ∈ l) (hf : ∀ s, ∃ e, f x s = .error e) (hy : ∀ a s s', f a s ≠ .ok (.done s')) :
    ∀ (init : σ) (r : σ), forIn l init f ≠ .ok r := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    intro init r h
    rw [List.forIn_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨e, he⟩ := hf init
      rw [he] at h; cases h
    · cases hfa : f a init with
      | error e => rw [hfa] at h; cases h
      | ok st =>
        rw [hfa] at h
        cases st with
        | done s' => exact hy a init s' hfa
        | yield s' => exact ih hx s' r h

theorem isInfoKey_length {k : List UInt8} (h : isInfoKey k = true) : k.length = 31 := by
  unfold isInfoKey at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

theorem length_keyOfIndex (i : Nat) : (Trie.keyOfIndex i).length = 31 := by
  simp [Trie.keyOfIndex]

/-- The decoder rejects every key that is not 31 octets. -/
theorem decodeState_keys {p : Params} {kvs : List (List UInt8 × List UInt8)} {σ : State}
    (h : decodeState p kvs = .ok σ) : ∀ q ∈ kvs, q.1.length = 31 := by
  intro q hq
  refine Classical.byContradiction fun hl => ?_
  unfold decodeState at h
  simp only [bind, Except.bind] at h
  repeat' (split at h <;> try (simp at h; done))
  rename_i hfor
  refine forIn_ne_ok (x := q) ?_ ?_ ?_ _ _ hfor
  · rw [List.mem_filter]
    refine ⟨hq, ?_⟩
    simp only [List.contains_eq_mem, List.mem_append, List.mem_map, List.mem_filter,
      List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not, not_or,
      not_exists, not_and]
    exact ⟨fun x hx he => hl (he ▸ isInfoKey_length hx.2),
      fun i _ hi => hl (hi ▸ length_keyOfIndex i)⟩
  · intro s
    simp only [show (q.fst.length != 31) = true by simpa using hl, ↓reduceIte]
    exact ⟨_, rfl⟩
  · intro a s s' hf
    split at hf
    · cases hf
    · split at hf
      · split at hf <;> cases hf
      · cases hf

/-- Every key of a canonical state's $T(\sigma)$ is 31 octets (GP §D.1). -/
theorem serialize_keys {p : Params} {σ : State} (h : σ.Canonical p) :
    ∀ k ∈ σ.serialize, k.length = 31 := by
  intro k hk
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp hk)
  exact decodeState_keys h (k, v) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hv)

/-- **Soundness** (no hypothesis): from two states with the same root, whatever `extractState`
    returns is a break of $\mathcal{H}_{255}$. -/
theorem extractState_valid {σ₁ σ₂ : State} {b : Break} (h : σ₁.root = σ₂.root)
    (hb : extractState σ₁ σ₂ = some b) : b.Valid :=
  extractRoot_valid h hb

/-- **State-root binding** (GP §D.1–D.2). Two different canonical states with the same state root
    $M_\sigma$ yield, by `extractState`, a collision or a preimage of zero for $\mathcal{H}_{255}$,
    Blake2b-256 with its first bit cleared. -/
theorem stateRoot_binding (p : Params) {σ₁ σ₂ : State} (h₁ : σ₁.Canonical p)
    (h₂ : σ₂.Canonical p) (hne : σ₁ ≠ σ₂) (h : σ₁.root = σ₂.root) :
    ∃ b, extractState σ₁ σ₂ = some b ∧ b.Valid :=
  root_binding (serialize_keys h₁) (serialize_keys h₂)
    (fun hs => hne (serialize_injective p h₁ h₂ hs)) h

end JAM.Security.StateRoot
