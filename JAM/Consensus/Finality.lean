import JAM.BestChain

/-!
# Finality and the audit discipline (GP v0.8.1 §17.3, §19; GRANDPA)

GP finalizes blocks with GRANDPA (§19: "Nodes take part in the GRANDPA protocol as defined by"
arXiv 2007.01560) and adds one rule on votes (§17.3, `auditing.tex`:170): "For any block we must
judge it to be audited (i.e. $\mathbf{U} = \top$) before we vote for the block to be finalized in
GRANDPA." This module states the least that is needed to ask what a finalized block says about
audits: a commit, the voters' audit views, and the voting discipline. GRANDPA's rounds, prevotes,
estimates and safety are not modelled, and nothing here is part of the state transition.

* **Blocks** are named by their hashes. `le a t` is GRANDPA's block-tree order ($t \ge a$): $a$ is $t$
  or one of its ancestors, so $\{a \mid a \le t\}$ is $\mathrm{chain}(t)$. It is a parameter: the theorems
  ask only that it be transitive. `storeLe` is the order a node's store gives
  (`JAM.BestChain.ancestry`).
* **A precommit** is a voter and the block it precommits to. Signatures are abstracted: `voter` is the
  voter the precommit is attributed to, as given. That an honest voter's precommit is attributed only
  when it signed one is where crypto enters, as a reduction to forgery (as for tier 1 in
  `docs/security.md`); it is not proved here.
* **A commit for $B$** (`IsCommit`): precommits for blocks $\ge B$ from distinct voters of a voter set,
  at least `threshold` of them (GRANDPA: a supermajority of precommits for blocks $\ge B$). The voter set
  is a parameter: GP v0.8.1 does not specify GRANDPA's voter set (searched all of `text/*.tex`, among
  them `best_chain.tex` and `auditing.tex`, for `grandpa`, `vote`, `voter` and `finali`).
* **An audit view** (`AuditView`): what one voter holds at the moment it votes: which blocks are
  finalized in its view ($\mathbf{A}(\mathbf{H}^\natural)$) and its $\mathbf{U}$ per block (§17.3,
  e.g. `JAM.Auditing.blockAudited`).
* **The voting discipline** (`Disciplined`): an honest voter precommits to $t$ only if every unfinalized
  block of $\mathrm{chain}(t)$ is audited in its view at that time. This is §17.3's rule applied to each
  block a precommit counts for (a GRANDPA vote for $t$ counts for every block of $\mathrm{chain}(t)$), and
  agrees with the `chain` reading of (19.2) (note v0.8.1-A21). It is a hypothesis on honest voters, not
  derived. GRANDPA's precommit step asks a voter to precommit to the block its prevotes select, and GP
  v0.8.1 does not say what a voter does when that block is unaudited in its view. A voter that precommits only to heads the §19 rule accepts under the
  `chain` reading meets it in its own store's view (`JAM.Consensus.chainAudited_of_acceptable`).
-/

namespace JAM.Consensus

/-- One voter's audit view at the moment it votes (GP §17.3, §19): `finalized a` when $a$ is in its
    $\mathbf{A}(\mathbf{H}^\natural)$, and `audited a` its $\mathbf{U}$ for $a$. -/
structure AuditView (H : Type) where
  /-- $a \in \mathbf{A}(\mathbf{H}^\natural)$ in this view. -/
  finalized : H → Bool
  /-- $\mathbf{U}$ for $a$ in this view. -/
  audited : H → Bool

/-- Every unfinalized block of $\mathrm{chain}(t) = \{a \mid a \le t\}$ is audited in view `w`. -/
def ChainAudited {H : Type} (le : H → H → Prop) (w : AuditView H) (t : H) : Prop :=
  ∀ a, le a t → w.finalized a = false → w.audited a = true

/-- A GRANDPA precommit, with its attribution as given: the voter it is attributed to and the block
    it is for. Signatures are abstracted (see the module docstring). -/
structure Precommit (V H : Type) where
  /-- The voter the precommit is attributed to. -/
  voter : V
  /-- The block precommitted to. -/
  target : H
  deriving Repr, DecidableEq

/-- A commit for $B$ (GRANDPA): precommits for blocks $\ge B$, from distinct voters of the voter set
    `voters`, at least `threshold` of them. -/
structure IsCommit {V H : Type} (le : H → H → Prop) (voters : List V) (threshold : Nat) (B : H)
    (c : List (Precommit V H)) : Prop where
  /-- Each precommit is for a block $\ge B$. -/
  above : ∀ p ∈ c, le B p.target
  /-- Each voter is in the voter set. -/
  eligible : ∀ p ∈ c, p.voter ∈ voters
  /-- The voters are distinct. -/
  distinct : (c.map (·.voter)).Nodup
  /-- At least `threshold` precommits. -/
  enough : threshold ≤ c.length

/-- The voting discipline of §17.3 with the chain reading of (19.2) (note v0.8.1-A21), for the
    precommits of a commit: each precommit of an honest voter was cast with every unfinalized block
    of its target's chain audited in the voter's view at that time, `viewAt p`. -/
def Disciplined {V H : Type} (le : H → H → Prop) (honest : V → Bool)
    (viewAt : Precommit V H → AuditView H) (c : List (Precommit V H)) : Prop :=
  ∀ p ∈ c, honest p.voter = true → ChainAudited le (viewAt p) p.target

/-! ## The view a node's store gives (`JAM.BestChain`) -/

section Store
variable {H : Type} [DecidableEq H]
open JAM.BestChain

/-- The block-tree order within a store: $a \le t$ when $t$ is known and $a$ is the hash of a block in
    $\mathbf{A}(t)$ (§5, eq. `ancestors`). -/
def storeLe (bs : List (BlockInfo H)) (a t : H) : Prop :=
  ∃ T, lookup bs t = some T ∧ a ∈ (ancestry bs T).map (·.hash)

/-- The audit view of a store with finalized block `fin`: finalized means in
    $\mathbf{A}(\mathbf{H}^\natural)$ (`finalizedAncestors`), and $\mathbf{U}$ is the known block's flag
    (false for an unknown block). -/
def AuditView.ofStore (bs : List (BlockInfo H)) (fin : H) : AuditView H where
  finalized a := decide (a ∈ finalizedAncestors bs fin)
  audited a := (lookup bs a).any (·.audited)

end Store

end JAM.Consensus
