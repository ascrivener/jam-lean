import JAM.Consensus.Finality
import JAM.Theorems.BestChain

/-!
# Finality implies an honest audit (GP v0.8.1 §17.3, §19; deterministic part)

A GRANDPA commit for $B$ carries at
least $f + 1$ precommits from honest voters each of which, at its vote, held every unfinalized block of
$\mathrm{chain}(B)$ audited (`finality_honest_audit`). No GRANDPA safety and no network model are used.

* `finality_honest_audit`: the counting core, under `2 * f + 1 ≤ threshold`.
* `finality_honest_audit_supermajority`: the same with the voter count $n$ explicit, under
  $3f \le n$ (so GRANDPA's strict $3f < n$ in particular) and GRANDPA's supermajority
  $2 \cdot \mathit{threshold} > n + f$.
* `chainAudited_of_acceptable`, `storeLe_trans`: a node that precommits only to blocks §19 accepts
  under the `chain` reading of (19.2) (note v0.8.1-A21) meets the discipline in its own store's view,
  whose block order is transitive.

The probabilistic step (that an honest view with $\mathbf{U} = \top$ is unlikely to have passed a bad
report, `audit_escape_tranche0` in `proofs/AuditProofs/`) is composed with this result in
`finality_bad_report_le` (module `AuditProofs.Finality` in `proofs/AuditProofs/`).
-/

namespace JAM.Consensus

/-! ## Counting -/

section Counting
variable {V H : Type}

/-- Distinct voters of the commit that are not honest are at most the voter set's. -/
theorem bad_in_commit_le {voters : List V} {honest : V → Bool} {c : List (Precommit V H)}
    (helig : ∀ p ∈ c, p.voter ∈ voters) (hdist : (c.map (·.voter)).Nodup) :
    c.countP (fun p => !honest p.voter) ≤ (voters.filter fun v => !honest v).length := by
  have hnd : ((c.filter fun p => !honest p.voter).map (·.voter)).Nodup :=
    (List.Sublist.map _ List.filter_sublist).nodup hdist
  have hsub : (c.filter fun p => !honest p.voter).map (·.voter) ⊆ voters.filter fun v => !honest v := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hpc, hph⟩ := List.mem_filter.mp hp
    exact List.mem_filter.mpr ⟨helig p hpc, hph⟩
  have := hnd.length_le_of_subset hsub
  rw [List.length_map, ← List.countP_eq_length_filter] at this
  exact this

end Counting

/-! ## The theorem -/

/-- **Finality implies an honest audit** (GP v0.8.1 §17.3 with §19; deterministic part of
    its deterministic part). Let `c` be a commit for $B$ (`IsCommit`: precommits for blocks
    $\ge B$ from distinct voters of `voters`, at least `threshold` of them). Then at least $f + 1$ of its
    precommits are from distinct honest voters each of which, at its vote, held every unfinalized block
    of $\mathrm{chain}(B)$ audited ($\mathbf{U} = \top$) in its own view.

    Hypotheses, all explicit:
    * `htrans`: the block order `le` is transitive (true of the store order, `storeLe_trans`);
    * `hbad`: at most $f$ voters of the voter set are not honest (the voter set is a parameter: GP does
      not specify GRANDPA's voter set, so it need not be $\kappa$; `voters` may repeat a voter, which only
      weakens `hbad`);
    * `hth`: $2f + 1 \le \mathit{threshold}$ (implied by $3f \le n$ and GRANDPA's supermajority,
      `finality_honest_audit_supermajority`);
    * `hdis`: the voting discipline of §17.3 with the chain reading of (19.2) (note v0.8.1-A21) holds
      for the commit's honest precommits (`Disciplined`), a behavioural hypothesis, not derived.

    Signatures are abstracted: a precommit's voter is its attribution, taken as given. A precommit
    attributed to an honest voter that did not cast it is a forgery; that reduction is not proved here.
    No GRANDPA safety, round structure or network model is assumed. The result is per view and at the
    time of each vote: views may disagree (§17.1: "there may not be consensus at the time that the block
    gets finalized"), and with A8 (`audited_of_empty_tranche`) $\mathbf{U} = \top$ can hold with no
    judgment at all, so the strength of the result lies in its composition with tier 2.

    Blocks of $\mathrm{chain}(B)$ that a voter's view already counts as finalized are not covered: the
    view's `finalized` is unconstrained, and relating it to earlier commits (an induction over
    finality) is not proved. $\mathrm{chain}(B)$ is $\{a \mid a \le B\}$; `le` need not be reflexive
    (`storeLe` is, for known blocks). -/
theorem finality_honest_audit {V H : Type} {le : H → H → Prop}
    (htrans : ∀ a b t, le a b → le b t → le a t)
    {voters : List V} {honest : V → Bool} {f threshold : Nat}
    (hbad : (voters.filter fun v => !honest v).length ≤ f) (hth : 2 * f + 1 ≤ threshold)
    {B : H} {c : List (Precommit V H)} (hc : IsCommit le voters threshold B c)
    {viewAt : Precommit V H → AuditView H} (hdis : Disciplined le honest viewAt c) :
    ∃ hs : List (Precommit V H), hs.Sublist c ∧ (hs.map (·.voter)).Nodup ∧ f + 1 ≤ hs.length ∧
      ∀ p ∈ hs, honest p.voter = true ∧ ChainAudited le (viewAt p) B := by
  refine ⟨c.filter fun p => honest p.voter, List.filter_sublist,
    (List.Sublist.map _ List.filter_sublist).nodup hc.distinct, ?_, ?_⟩
  · have hsplit := List.length_eq_countP_add_countP (fun p : Precommit V H => honest p.voter) (l := c)
    have hb := bad_in_commit_le (honest := honest) hc.eligible hc.distinct
    have hneg : c.countP (fun p => ¬honest p.voter = true) = c.countP (fun p => !honest p.voter) := by
      apply List.countP_congr; intro p _; simp
    rw [← List.countP_eq_length_filter]
    have := hc.enough
    omega
  · intro p hp
    obtain ⟨hpc, hh⟩ := List.mem_filter.mp hp
    refine ⟨hh, fun a ha hfin => hdis p hpc hh a (htrans a B p.target ha (hc.above p hpc)) hfin⟩

/-- `finality_honest_audit` with the voter count explicit: $n$ = `voters.length`, at most $f$ voters not
    honest, $3f \le n$, which covers GRANDPA's strict $f < n/3$ as a special case (the result does not
    need strictness, since $2 \cdot \mathit{threshold} > n + f \ge 4f$ already gives
    $\mathit{threshold} \ge 2f + 1$), and a threshold above $(n + f)/2$ (GRANDPA's supermajority).
    GRANDPA's published analysis (arXiv 2007.01560 §3.1) fixes $3f + 1$ voters; JAM's $\mathsf{V}$ is not
    of that form, so the threshold is a parameter here: any threshold with $2 \cdot \mathit{threshold} > n + f$ gives it. All
    hypotheses of `finality_honest_audit` other than `hth` are kept. `_hn` records that $n$ is the size of
    the voter set; the proof needs only $3f \le n$ and $n + f < 2 \cdot \mathit{threshold}$. -/
theorem finality_honest_audit_supermajority {V H : Type} {le : H → H → Prop}
    (htrans : ∀ a b t, le a b → le b t → le a t)
    {voters : List V} {honest : V → Bool} {n f threshold : Nat}
    (_hn : voters.length = n) (hf : 3 * f ≤ n) (hthr : n + f < 2 * threshold)
    (hbad : (voters.filter fun v => !honest v).length ≤ f)
    {B : H} {c : List (Precommit V H)} (hc : IsCommit le voters threshold B c)
    {viewAt : Precommit V H → AuditView H} (hdis : Disciplined le honest viewAt c) :
    ∃ hs : List (Precommit V H), hs.Sublist c ∧ (hs.map (·.voter)).Nodup ∧ f + 1 ≤ hs.length ∧
      ∀ p ∈ hs, honest p.voter = true ∧ ChainAudited le (viewAt p) B :=
  finality_honest_audit htrans hbad (by omega) hc hdis

/-! ## The discipline from §19 (`JAM.BestChain`) -/

section Store
variable {H : Type} [DecidableEq H]
open JAM.BestChain

/-- The store's block order is transitive (with unique hashes). -/
theorem storeLe_trans {bs : List (BlockInfo H)} (hnd : (bs.map (·.hash)).Nodup) (a b t : H)
    (hab : storeLe bs a b) (hbt : storeLe bs b t) : storeLe bs a t := by
  obtain ⟨Bk, hB, haB⟩ := hab
  obtain ⟨T, hT, hbT⟩ := hbt
  refine ⟨T, hT, ?_⟩
  obtain ⟨b', hb'A, hb'h⟩ := List.mem_map.mp hbT
  have hb'bs := ancestry_mem_store (lookup_some_mem hT).1 hb'A
  have : b' = Bk := by
    have := lookup_of_mem hnd hb'bs; rw [hb'h, hB] at this; cases this; rfl
  subst this
  obtain ⟨x, hxA, rfl⟩ := List.mem_map.mp haB
  exact List.mem_map_of_mem (ancestry_subset hb'A x hxA)

/-- A block §19 accepts under the `chain` reading of (19.2) (note v0.8.1-A21) has every unfinalized
    block of its chain audited in the store's own view: a node that precommits only to such blocks
    meets the voting discipline (`Disciplined`) with `le = storeLe bs` (unique hashes). -/
theorem chainAudited_of_acceptable {bs : List (BlockInfo H)} (hnd : (bs.map (·.hash)).Nodup)
    {fin t : H} {T : BlockInfo H} (hT : lookup bs t = some T)
    (hacc : acceptable .chain bs fin T = true) :
    ChainAudited (storeLe bs) (AuditView.ofStore bs fin) t := by
  intro a ⟨T', hT', haT⟩ hfin
  rw [hT] at hT'; cases hT'
  obtain ⟨_, _, hUc, _, _⟩ := (acceptable_iff .chain bs fin T).mp hacc
  obtain ⟨x, hxA, rfl⟩ := List.mem_map.mp haT
  have hxF : x.hash ∉ finalizedAncestors bs fin := by
    simpa [AuditView.ofStore] using hfin
  have hx := hUc rfl x hxA hxF
  simp only [AuditView.ofStore, lookup_of_mem hnd (ancestry_mem_store (lookup_some_mem hT).1 hxA),
    Option.any_some, hx]

end Store

/-! ## Non-vacuity

The hypotheses of `finality_honest_audit_supermajority` hold together: four voters ($n = 4$, $f = 1$,
threshold 3), voter 3 dishonest, a chain ordered by `≤`, and a commit for block 2 with one
precommit from voter 3. -/

example : ∃ hs : List (Precommit Nat Nat), hs.Sublist [⟨0, 3⟩, ⟨1, 2⟩, ⟨3, 7⟩] ∧
    (hs.map (·.voter)).Nodup ∧ 2 ≤ hs.length ∧
    ∀ p ∈ hs, (p.voter != 3) = true ∧
      ChainAudited (· ≤ ·) (⟨fun a => decide (a < 1), fun _ => true⟩ : AuditView Nat) 2 :=
  finality_honest_audit_supermajority (le := (· ≤ ·)) (fun _ _ _ => Nat.le_trans)
    (voters := [0, 1, 2, 3]) (honest := (· != 3)) (n := 4) (f := 1) (threshold := 3)
    rfl (by decide) (by decide) (by decide)
    ⟨by decide, by decide, by decide, by decide⟩ (fun _ _ _ _ _ _ => rfl)

end JAM.Consensus
