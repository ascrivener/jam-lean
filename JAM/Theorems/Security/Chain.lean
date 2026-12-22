import JAM.Theorems.Security.Import
import JAM.Theorems.Security.StateRoot

/-!
# Chain binding (GP v0.8.1 §5, Appendix C)

Security theorems, tier 1. The header hash $\mathcal{H}(\mathcal{E}(\mathbf{H}))$ (`Header.hash`,
with $\mathcal{H}$ the concrete Blake2b-256, GP §3.8) commits to the header, and through the
parent hash $\mathbf{H}_P$ (GP eq. 5.2) to every earlier header of the chain. Through each header's
prior state root $\mathbf{H}_R$ (GP eq. 5.9) it commits to the state before each block. No crypto
hypothesis: each theorem is a deterministic reduction, an explicit function (an *extractor*) that
returns a collision of Blake2b-256 (`Collision`) or, for states, a break of $\mathcal{H}_{255}$
(`StateRoot.Break`, `JAM.Theorems.Security.StateRootTrie`).

The headers are **canonical** (`Header.Canonical`): the model's decoder `Header.decode` recovers
each from its encoding $\mathcal{E}(\mathbf{H})$ (GP Appendix C). That makes $\mathcal{E}$
injective (`encode_injective`).

Not claimed: that the headers the model accepts are canonical; anything about how long the chain
is (a chain and a suffix of it have the same head, `chain_binding`); the posterior state of the
head block, which only the next block's $\mathbf{H}_R$ commits to. See `docs/security.md`, "Chain".
-/

namespace JAM.Security.Chain

open JAM.Security.StateRoot
open JAM.Security (bind_ok ite_ok)

/-- A collision of Blake2b-256 ($\mathcal{H}$, GP §3.8), the hash `hashL` of the header and
    extrinsic hashes. -/
structure Collision where
  x : List UInt8
  y : List UInt8
  deriving Repr, DecidableEq

/-- What a collision must satisfy: two different octet strings with the same Blake2b-256 hash. -/
def Collision.Valid (c : Collision) : Prop := c.x ≠ c.y ∧ hashL c.x = hashL c.y

/-- $\mathbf{H}$ is canonical: the model's decoder (`Header.decode`, GP Appendix C) recovers it from
    $\mathcal{E}(\mathbf{H})$. Checkable by running the decoder. It fails on headers whose fields
    do not fit their encodings: $\mathbf{H}_T \ge 2^{32}$, $\mathbf{H}_I \ge 2^{16}$, hashes and keys
    not of 32 octets, signatures not of 96, a winning-tickets marker not of $\mathsf{E}$ tickets or
    with an entry index $\ge 2^8$. -/
def _root_.JAM.Header.Canonical (p : Params) (h : Header) : Prop :=
  Decoder.run (Header.decode p) ⟨h.encode.toArray⟩ = .ok h

/-! ## One header -/

/-- $\mathcal{E}(\mathbf{H})$ (GP Appendix C) is injective on canonical headers. -/
theorem encode_injective (p : Params) {h₁ h₂ : Header} (c₁ : h₁.Canonical p)
    (c₂ : h₂.Canonical p) (h : h₁.encode = h₂.encode) : h₁ = h₂ := by
  unfold Header.Canonical at c₁ c₂
  rw [h] at c₁
  rw [c₁] at c₂
  cases c₂; rfl

/-- The extractor on two headers: their encodings. -/
def extractHeader (h₁ h₂ : Header) : Collision := ⟨h₁.encode, h₂.encode⟩

/-- **Header binding** (GP §5, Appendix C). Two different canonical headers with the same hash
    $\mathcal{H}(\mathcal{E}(\mathbf{H}))$ yield, by `extractHeader`, a collision of Blake2b-256. -/
theorem header_binding (p : Params) {h₁ h₂ : Header} (c₁ : h₁.Canonical p) (c₂ : h₂.Canonical p)
    (hne : h₁ ≠ h₂) (h : h₁.hash = h₂.hash) : (extractHeader h₁ h₂).Valid :=
  ⟨fun he => hne (encode_injective p c₁ c₂ he), h⟩

/-! ## Chains -/

/-- A list of headers, newest first, each one's parent hash $\mathbf{H}_P$ the hash of the next
    (GP eq. 5.2). -/
def RevLinked : List Header → Prop
  | a :: b :: t => a.parent.toList = b.hash ∧ RevLinked (b :: t)
  | _ => True

/-- A chain of headers, **oldest first** (as `Chain.ancestors`): each header's parent hash
    $\mathbf{H}_P$ is the hash of the header before it (GP eq. 5.2). The oldest header's
    $\mathbf{H}_P$ is unconstrained. -/
def Linked (hs : List Header) : Prop := RevLinked hs.reverse

/-- The extractor on two chains, newest first: walking back from the heads, the first pair of
    headers with different encodings. It stops (with nothing) where the parent hashes differ,
    which on canonical headers cannot happen without a difference in the encodings first. -/
def extractRev : List Header → List Header → Option Collision
  | a :: t₁, b :: t₂ =>
    if a.encode = b.encode then
      if a.parent.toList = b.parent.toList then extractRev t₁ t₂ else none
    else some ⟨a.encode, b.encode⟩
  | _, _ => none

/-- The extractor on two chains, oldest first: `extractRev` on their reversals. -/
def extractChain (hs₁ hs₂ : List Header) : Option Collision :=
  extractRev hs₁.reverse hs₂.reverse

theorem extractRev_valid : ∀ {r₁ r₂ : List Header} {c : Collision}, RevLinked r₁ → RevLinked r₂ →
    r₁.head?.map Header.hash = r₂.head?.map Header.hash → extractRev r₁ r₂ = some c → c.Valid
  | [], _, _, _, _, _, h => by simp [extractRev] at h
  | _ :: _, [], _, _, _, _, h => by simp [extractRev] at h
  | a :: t₁, b :: t₂, c, l₁, l₂, hh, h => by
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hh
    unfold extractRev at h
    split at h
    · split at h
      · rename_i _ hp
        refine extractRev_valid (r₁ := t₁) (r₂ := t₂) ?_ ?_ ?_ h
        · cases t₁ with
          | nil => trivial
          | cons _ _ => exact l₁.2
        · cases t₂ with
          | nil => trivial
          | cons _ _ => exact l₂.2
        · cases t₁ with
          | nil => simp [extractRev] at h
          | cons a' t₁ =>
            cases t₂ with
            | nil => simp [extractRev] at h
            | cons b' t₂ =>
              simp only [List.head?_cons, Option.map_some, Option.some.injEq]
              rw [← l₁.1, ← l₂.1, hp]
      · cases h
    · rename_i he
      cases h
      exact ⟨he, hh⟩

/-- **Soundness** (no hypothesis): from two linked chains with the same head hash, whatever
    `extractChain` returns is a collision of Blake2b-256. -/
theorem extractChain_valid {hs₁ hs₂ : List Header} {c : Collision} (l₁ : Linked hs₁)
    (l₂ : Linked hs₂) (head : hs₁.getLast?.map Header.hash = hs₂.getLast?.map Header.hash)
    (h : extractChain hs₁ hs₂ = some c) : c.Valid := by
  refine extractRev_valid l₁ l₂ ?_ h
  rw [List.head?_reverse, List.head?_reverse]
  exact head

theorem extractRev_none (p : Params) : ∀ {r₁ r₂ : List Header}, RevLinked r₁ → RevLinked r₂ →
    (∀ h ∈ r₁, h.Canonical p) → (∀ h ∈ r₂, h.Canonical p) → extractRev r₁ r₂ = none →
    r₁ <+: r₂ ∨ r₂ <+: r₁
  | [], _, _, _, _, _, _ => .inl (List.nil_prefix)
  | _ :: _, [], _, _, _, _, _ => .inr (List.nil_prefix)
  | a :: t₁, b :: t₂, l₁, l₂, c₁, c₂, h => by
    unfold extractRev at h
    split at h
    · rename_i he
      have hab := encode_injective p (c₁ a (by simp)) (c₂ b (by simp)) he
      subst hab
      split at h
      · have ih := extractRev_none p (r₁ := t₁) (r₂ := t₂)
          (by cases t₁ with | nil => trivial | cons _ _ => exact l₁.2)
          (by cases t₂ with | nil => trivial | cons _ _ => exact l₂.2)
          (fun h hm => c₁ h (by simp [hm])) (fun h hm => c₂ h (by simp [hm])) h
        rcases ih with ih | ih
        · exact .inl (List.prefix_cons_inj a |>.mpr ih)
        · exact .inr (List.prefix_cons_inj a |>.mpr ih)
      · rename_i hp; exact absurd rfl hp
    · cases h

/-- **Chain binding** (GP §5, eq. 5.2, Appendix C). Two linked chains of canonical headers
    (oldest first) with the same head hash, neither a suffix of the other, yield by `extractChain`
    a collision of Blake2b-256. The suffix case is a genuine escape, not a gap in the proof: a chain
    and any suffix of it are both linked and have the same head. -/
theorem chain_binding (p : Params) {hs₁ hs₂ : List Header} (l₁ : Linked hs₁) (l₂ : Linked hs₂)
    (c₁ : ∀ h ∈ hs₁, h.Canonical p) (c₂ : ∀ h ∈ hs₂, h.Canonical p)
    (head : hs₁.getLast?.map Header.hash = hs₂.getLast?.map Header.hash)
    (hnot : ¬ hs₁ <:+ hs₂ ∧ ¬ hs₂ <:+ hs₁) :
    ∃ c, extractChain hs₁ hs₂ = some c ∧ c.Valid := by
  cases hx : extractChain hs₁ hs₂ with
  | some c => exact ⟨c, rfl, extractChain_valid l₁ l₂ head hx⟩
  | none =>
    exfalso
    rcases extractRev_none p l₁ l₂ (fun h hm => c₁ h (List.mem_reverse.mp hm))
      (fun h hm => c₂ h (List.mem_reverse.mp hm)) hx with h | h
    · exact hnot.1 (List.reverse_prefix.mp h)
    · exact hnot.2 (List.reverse_prefix.mp h)

/-- **Chain binding, equal lengths.** Two different linked chains of canonical headers of the
    same length with the same head hash yield, by `extractChain`, a collision of Blake2b-256. -/
theorem chain_binding_length (p : Params) {hs₁ hs₂ : List Header} (l₁ : Linked hs₁)
    (l₂ : Linked hs₂) (c₁ : ∀ h ∈ hs₁, h.Canonical p) (c₂ : ∀ h ∈ hs₂, h.Canonical p)
    (head : hs₁.getLast?.map Header.hash = hs₂.getLast?.map Header.hash)
    (hlen : hs₁.length = hs₂.length) (hne : hs₁ ≠ hs₂) :
    ∃ c, extractChain hs₁ hs₂ = some c ∧ c.Valid :=
  chain_binding p l₁ l₂ c₁ c₂ head
    ⟨fun h => hne (h.eq_of_length hlen), fun h => hne (h.eq_of_length hlen.symm).symm⟩

/-! ## Prior states -/

/-- The extractor on two lists of states: the first pair, position by position, for which
    `extractState` returns a break. -/
def extractStates (σs₁ σs₂ : List State) : Option Break :=
  (σs₁.zip σs₂).findSome? fun (a, b) => extractState a b

theorem extractStates_valid : ∀ {σs₁ σs₂ : List State} {b : Break},
    σs₁.map State.root = σs₂.map State.root → extractStates σs₁ σs₂ = some b → b.Valid
  | [], _, _, _, h => by simp [extractStates] at h
  | _ :: _, [], _, _, h => by simp [extractStates] at h
  | a :: t₁, a' :: t₂, b, hr, h => by
    simp only [List.map_cons, List.cons.injEq] at hr
    simp only [extractStates, List.zip_cons_cons, List.findSome?_cons] at h
    cases he : extractState a a' with
    | some b' => rw [he] at h; cases h; exact extractState_valid hr.1 he
    | none => rw [he] at h; exact extractStates_valid hr.2 h

theorem extractStates_some (p : Params) : ∀ {σs₁ σs₂ : List State},
    σs₁.length = σs₂.length → σs₁.map State.root = σs₂.map State.root →
    (∀ σ ∈ σs₁, σ.Canonical p) → (∀ σ ∈ σs₂, σ.Canonical p) → σs₁ ≠ σs₂ →
    ∃ b, extractStates σs₁ σs₂ = some b
  | [], [], _, _, _, _, hne => absurd rfl hne
  | [], _ :: _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _ => by simp at hl
  | a :: t₁, a' :: t₂, hl, hr, c₁, c₂, hne => by
    simp only [List.map_cons, List.cons.injEq] at hr
    simp only [extractStates, List.zip_cons_cons, List.findSome?_cons]
    cases he : extractState a a' with
    | some b' => exact ⟨b', rfl⟩
    | none =>
      simp only
      refine extractStates_some p (by simpa using hl) hr.2 (fun σ hm => c₁ σ (by simp [hm]))
        (fun σ hm => c₂ σ (by simp [hm])) ?_
      intro ht
      by_cases ha : a = a'
      · exact hne (by rw [ha, ht])
      · obtain ⟨b, hb, _⟩ := stateRoot_binding p (c₁ a (by simp)) (c₂ a' (by simp)) ha hr.1
        rw [he] at hb; cases hb

/-- **Prior-state binding** (GP §5, eq. 5.9; Appendix D). Two linked chains of canonical headers of
    the same length with the same head hash, and two lists of canonical states whose roots are the
    chains' prior state roots $\mathbf{H}_R$ (the states before each block), are equal, or yield
    a collision of Blake2b-256 (`extractChain`) or a break of $\mathcal{H}_{255}$
    (`extractStates`). -/
theorem chain_states_binding (p : Params) {hs₁ hs₂ : List Header} {σs₁ σs₂ : List State}
    (l₁ : Linked hs₁) (l₂ : Linked hs₂) (c₁ : ∀ h ∈ hs₁, h.Canonical p)
    (c₂ : ∀ h ∈ hs₂, h.Canonical p)
    (head : hs₁.getLast?.map Header.hash = hs₂.getLast?.map Header.hash)
    (hlen : hs₁.length = hs₂.length)
    (r₁ : σs₁.map State.root = hs₁.map (·.priorStateRoot.toList))
    (r₂ : σs₂.map State.root = hs₂.map (·.priorStateRoot.toList))
    (d₁ : ∀ σ ∈ σs₁, σ.Canonical p) (d₂ : ∀ σ ∈ σs₂, σ.Canonical p) (hne : σs₁ ≠ σs₂) :
    (∃ c, extractChain hs₁ hs₂ = some c ∧ c.Valid) ∨
      (∃ b, extractStates σs₁ σs₂ = some b ∧ b.Valid) := by
  by_cases hh : hs₁ = hs₂
  · subst hh
    have hr : σs₁.map State.root = σs₂.map State.root := r₁.trans r₂.symm
    have hl : σs₁.length = σs₂.length := by
      simpa using congrArg List.length hr
    obtain ⟨b, hb⟩ := extractStates_some p hl hr d₁ d₂ hne
    exact .inr ⟨b, hb, extractStates_valid hr hb⟩
  · exact .inl (chain_binding_length p l₁ l₂ c₁ c₂ head hlen hh)

/-! ## What block import checks -/

/-- An accepted block passed the header checks of GP §5 that these theorems take as hypotheses:
    $\mathbf{H}_R$ is the prior state's root (eq. 5.9), $\mathbf{H}_X$ is the extrinsic's hash
    (eqs. 5.4–5.7), and, **if** the chain retains a header, $\mathbf{H}_P$ is the hash of the last
    one (eq. 5.2). With no retained header the first clause is vacuous: nothing is said of
    $\mathbf{H}_P$. -/
theorem importBlockWith_header {params : Params} {c : Crypto} {chain : Chain} {σ : State}
    {B : Block} {r : State × ImportTrace} (h : importBlockWith params c chain σ B = .ok r) :
    (∀ q, chain.ancestors.getLast? = some q → B.header.parent.toList = q.hash) ∧
      B.header.priorStateRoot.toList = σ.root ∧ B.header.extrinsicHash.toList = B.extrinsic.hash := by
  unfold importBlockWith at h
  dsimp only at h
  split at h
  · rename_i q hq
    obtain ⟨_, hp, h⟩ := bind_ok h
    obtain ⟨_, hr, h⟩ := bind_ok h
    obtain ⟨_, hx, -⟩ := bind_ok h
    refine ⟨fun q' hq' => ?_, by simpa using ite_ok hr, by simpa using ite_ok hx⟩
    rw [hq] at hq'; cases hq'
    simpa using ite_ok hp
  · rename_i hq
    obtain ⟨_, hr, h⟩ := bind_ok h
    obtain ⟨_, hx, -⟩ := bind_ok h
    refine ⟨fun q' hq' => ?_, by simpa using ite_ok hr, by simpa using ite_ok hx⟩
    rw [hq] at hq'; cases hq'

end JAM.Security.Chain
