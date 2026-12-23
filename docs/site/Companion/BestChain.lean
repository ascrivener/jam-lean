import VersoManual
import Companion.Source
import Companion.Paper
import Companion.Docstring
import JAM.BestChain
import JAM.Theorems.BestChain
import JAM.Theorems.Consensus

open Verso.Genre Manual
open Companion
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "§19 Grandpa and the best chain" =>
%%%
tag := "bestchain"
shortTitle := "§19 Best chain"
file := "best-chain"
%%%

*In the paper:* {gpchapter}`sec:bestchain`.

*In brief.* Different nodes can see different forks of the chain for a while, so until the Grandpa
finality protocol settles which blocks are final, each node needs a rule for which block to build on
and vote for. §19 gives that rule. A candidate block must have the latest finalized block among its
ancestors, be audited in the node's own view ({ref "auditing"}[§17]), and have no unfinalized
ancestor at a timeslot for which the node has seen two different valid blocks (an equivocation).
Among those candidates the best is one with the most ancestors sealed with a Safrole ticket rather
than a fallback key ({ref "safrole"}[§6]), so a fork with more ticket-sealed blocks is preferred
even over a longer one with fewer. Like auditing, this is each node's own choice, not part of the
state transition.

Nodes finalize blocks with the Grandpa protocol, and between finalizations each node must decide
which block to build on and vote for: the best block $`\mathbf{B}^\flat`. §19 of GP v0.8.1 gives the rule. A block
is *acceptable* when it extends the latest finalized block $`\mathbf{B}^\natural`, is audited, and has no
unfinalized ancestor at a timeslot where two valid blocks were seen; among the acceptable blocks, the
best is one with the most ticket-sealed ancestors.

The model implements this rule in `JAM/BestChain.lean`. Grandpa itself is not modelled: the latest
finalized block $`\mathbf{B}^\natural` is an input, and it must be in the node's store: a block is acceptable only if
$`\mathbf{B}^\natural` is among its ancestors found in the store, so if $`\mathbf{B}^\natural` is missing, no block is acceptable. Nor is the data voted on in Grandpa (the best block's header with its
posterior state root). Like auditing, this is off-chain logic, not part of the state transition. The
API page is [JAM.BestChain](https://ascrivener.github.io/jam-lean/api/JAM/BestChain.html), and the
theorems are in [JAM.Theorems.BestChain](https://ascrivener.github.io/jam-lean/api/JAM/Theorems/BestChain.html).

# What a node knows about a block
%%%
tag := "bestchain-blocks"
%%%

The rule depends on data that is local to the node: which blocks it has seen, and its own view of
whether each is audited ({ref "auditing"}[§17]). The model makes this data explicit. A node knows a block through a
{api}`JAM.BestChain.BlockInfo`, and a *store*, a list of them, is the set of valid blocks it has seen:

{leanSource JAM.BestChain.BlockInfo}

$`\mathbf{T}` records whether the block was sealed with a ticket: it is 1 when the posterior slot-sealer
sequence $`\gamma'_S` is a sequence of tickets and 0 when it is fallback keys (eqs. {eq}`6.17` and {eq}`6.18`):

{leanSource JAM.BestChain.ticketedOf}

The audited flag is the node's $`\mathbf{U}` (eq. {eq}`17.19`), which {api}`JAM.Auditing.blockAudited` computes, and the
disregarded flag comes from {ref "auditing"}[§17.3]'s rule ({api}`JAM.BestChain.disregardedBlock`, see below).
{api}`JAM.BestChain.BlockInfo.ofHeader` builds a `BlockInfo` from a model header.

{leanSource JAM.BestChain.BlockInfo.ofHeader}

# Ancestors (§5)
%%%
tag := "bestchain-ancestors"
%%%

$`P` maps a header to its parent's header, and the ancestors of $`\mathbf{H}` are $`\mathbf{H}` and, recursively, their
parents:

{gpeq "5.3"}

A valid block's timeslot is strictly greater than its parent's, and not in the future:

{gpeq "5.8"}

In the model, $`P` looks the parent up in the store, and $`\mathbf{A}` follows parent links while the parent is
known and has a smaller timeslot. The result lists $`\mathbf{H}` first, then its ancestors, youngest first. The
timeslot condition is what makes the recursion terminate (the measure is the timeslot):

{leanSource JAM.BestChain.lookup}

{leanSource JAM.BestChain.ancestry}

{leanSource JAM.BestChain.slotTimely}

{api}`JAM.BestChain.slotTimely` states {eq}`5.8`'s rule for the caller. The best-chain functions use only its
first conjunct, $`P(\mathbf{H})_T < \mathbf{H}_T`, and only to stop following parents ({api}`JAM.BestChain.ancestry`). They do not
check the wall-clock bound $`\mathbf{H}_T \cdot \mathsf{P} \le \mathcal{T}`, since the store is taken to hold only valid blocks.

# Acceptable blocks (§19)
%%%
tag := "bestchain-acceptable"
%%%

{gpeq "19.1"}

{gpeq "19.2"}

{gpeq "19.3"}

{eq}`19.1`: the best block has the finalized block as an ancestor. {eq}`19.2`: it is audited. {eq}`19.3`: none
of its unfinalized ancestors shares its timeslot with another block the node has seen (an
equivocation).

{ref "auditing"}[§17.3] adds one more condition, outside §19's formulas: "we pointedly disregard chains which include
the accumulation of a report which we know at least $`\tfrac{1}{3}` of validators judge as being invalid. Any
chains including such a block are not eligible for authoring on." The model adds it to acceptability:

{leanSource JAM.BestChain.disregardedBlock}

{leanSource JAM.BestChain.equivocates}

{leanSource JAM.BestChain.finalizedAncestors}

{leanSource JAM.BestChain.AuditReading}

{leanSource JAM.BestChain.acceptable}

The model offers two readings of {eq}`19.2`, explained under {ref "bestchain-readings"}[Readings chosen].
The `chain` reading is the stricter one:

{leanSource JAM.BestChain.acceptable_head_of_chain}

# The best block (§19)
%%%
tag := "bestchain-best"
%%%

Of the acceptable blocks, the best is the one whose chain has the most ticket-sealed blocks:

{gpeq "19.4"}

{leanSource JAM.BestChain.metric}

{mathdoc JAM.BestChain.metric_child}

The paper does not say what to do when several acceptable blocks have the same $`m`. The model
returns all of them, in store order:

{leanSource JAM.BestChain.maxMetric}

{leanSource JAM.BestChain.bestHeads}

{leanSource JAM.BestChain.bestHead?}

What the model proves. The best heads are exactly the known acceptable blocks with the largest $`m`;
with unique hashes, the set of best heads does not depend on the order of the store (the single head
{api}`JAM.BestChain.bestHead?` picks does); and when the finalized
block is known, audited, and has no disregarded ancestor, a best head exists:

{mathdoc JAM.BestChain.mem_bestHeads_iff}

{mathdoc JAM.BestChain.mem_bestHeads_perm}

{mathdoc JAM.BestChain.finalized_acceptable}

{mathdoc JAM.BestChain.bestHeads_ne_nil}

For the single head {api}`JAM.BestChain.bestHead?` picks, {api}`JAM.BestChain.bestHead?_acceptable`,
{api}`JAM.BestChain.bestHead?_extends_finalized` and {api}`JAM.BestChain.bestHead?_maximal` state that it is
acceptable, satisfies {eq}`19.1`, and maximises $`m`.

# The best chain as a Grandpa voting rule
%%%
tag := "bestchain-voting"
%%%

Grandpa asks each voter for a *voting rule*: a function that takes a base block $`E` and returns the
head of a chain containing it. In each round an honest voter prevotes for "the head of the best chain
containing" its estimate $`E` of the previous round, which can be later than its own finalized block
$`\mathbf{H}^\natural`. §19 defines the best block only from $`\mathbf{H}^\natural`. The model generalises it
(note v0.8.1-A91) and keeps $`\mathbf{H}^\natural` as the boundary of finality: the heads for base $`E`
are the acceptable blocks, exactly as above, whose chain also contains $`E`, and among those the ones
with the largest $`m`. When there is none the voter has nothing to vote for: the rule *waits*.

{leanSource JAM.BestChain.votingHeads}

At $`E = \mathbf{H}^\natural` it is the best chain of §19:

{mathdoc JAM.BestChain.votingHeads_finalized}

The rule returns a head when $`E` is known, extends $`\mathbf{H}^\natural`, is audited (per the reading of
{eq}`19.2`; under `chain`, every unfinalized ancestor of $`E` too), has no unfinalized
ancestor at an equivocated timeslot and no disregarded ancestor; it waits exactly when no acceptable
block has $`E` in its chain:

{mathdoc JAM.BestChain.votingHeads_ne_nil}

{mathdoc JAM.BestChain.votingHeads_eq_nil_iff}

For a base that is not yet finalized, under the `chain` reading of {eq}`19.2`, the wait is a
condition on $`E` alone: a head exists iff $`E`'s own block is acceptable. Under the `head` reading it
is not: an unaudited $`E` whose child is audited still has a head.

{mathdoc JAM.BestChain.votingHeads_chain_ne_nil_iff}

Grandpa's own rule is total, and the paper does not say what a voter does when GP's rule waits.

# Finality and audits
%%%
tag := "bestchain-finality"
%%%

{ref "auditing"}[§17.3] adds a rule to Grandpa's votes: "For any block we must judge it to be audited
(i.e. $`\mathbf{U} = \top`) before we vote for the block to be finalized in Grandpa." The model asks what
a finalized block then says about audits, without modelling Grandpa itself. A *commit* for $`B` is a
set of precommits for blocks at or after $`B`, from distinct voters of a voter set, at least a threshold
of them. The voter set is a parameter: the paper does not say it is the validator set. Signatures are
abstracted: who cast a precommit is taken as given. The *voting discipline* is a hypothesis on honest
voters: an honest voter precommits to a block only when every unfinalized block of its chain is
audited in the voter's own view at that time. That is §17.3's rule applied to every block a precommit
counts for, and it agrees with the `chain` reading of {eq}`19.2` (note v0.8.1-A21).

{mathdoc JAM.Consensus.finality_honest_audit}

{mathdoc JAM.Consensus.finality_honest_audit_supermajority}

A voter that precommits only to blocks this chapter's rule accepts under the `chain` reading meets
the discipline in its own view:

{mathdoc JAM.Consensus.chainAudited_of_acceptable}

On its own this says nothing about whether the block's work is valid: a view can count a report as
audited with no judgment at all ({ref "auditing"}[§17]). The probability that an honest view counts
a bad report as audited is bounded separately (`docs/security.md`, tier 2). The two are composed in
the proofs library (`finality_bad_report_le` in `proofs/AuditProofs/Finality.lean`): for $`K`
(block, bad report) occurrences fixed before the tranche-0 draws (a report made available in several
blocks counts once per block), a valid commit finalizes a block with an unfinalized ancestor
carrying one of them with probability at most $`K \cdot \varepsilon_0(C)^{|H|}`, under tier 2's
idealisation and hypotheses and both honesty assumptions (`docs/security.md`, "Finality composed with
audit soundness"). Ancestors a voter's view already counts as finalized are not covered.

# Readings chosen
%%%
tag := "bestchain-readings"
%%%

Where the paper leaves a point open, the model picks one meaning. The notes cited are in the
model's [notes on the paper](https://github.com/ascrivener/jam-lean/blob/main/docs/upstream-candidates.md#gray-paper-issues).

* *Audited: the head, or the chain (note v0.8.1-A21).* {eq}`19.2` asks only that the best block itself
  be audited, while the list above it says the best block "is considered audited" and {ref "auditing"}[§17.3] asks a
  block to be audited before voting to finalize it. A chain whose head is audited can contain an unaudited
  unfinalized block. The model offers both readings: `AuditReading.head` is the formula, and
  `AuditReading.chain` also asks every unfinalized ancestor to be audited.
* *The disregard rule (note v0.8.1-A22).* {ref "auditing"}[§17.3]'s rule is not among §19's formulas, and {ref "overview"}[§4] words it
  differently. The model adds {ref "auditing"}[§17.3]'s rule to acceptability as a flag per block, checked over all
  ancestors, finalized ones included, so a disregarded finalized block leaves no block acceptable.
* *Equivocations (note v0.8.1-A23).* "Two valid blocks at the same timeslot": only $`\mathbf{H}^A` must be
  unfinalized, and $`\mathbf{H}^B` can be any block seen, on any fork. The model reads {eq}`19.3` literally, with
  $`\mathbf{H}^B` ranging over the whole store.
* *Ties (note v0.8.1-A24).* No tie-break is given among acceptable blocks of equal $`m`, and every
  acceptable block is a candidate, not only the leaves: a child sealed with a fallback key ties with
  its parent. The model returns every maximiser ({api}`JAM.BestChain.bestHeads`); {api}`JAM.BestChain.bestHead?`
  takes the first in store order.
* *How far back $`m` counts (note v0.8.1-A25).* $`m` sums $`\mathbf{T}` over all ancestors back to genesis, while {ref "overview"}[§5]
  lets nodes keep only the headers of the last 24 hours. The model counts the ancestors in the store.
  Every acceptable block extends $`\mathbf{H}^\natural`, so the ancestors from $`\mathbf{H}^\natural` back add the same amount to every
  candidate, as long as the store holds $`\mathbf{H}^\natural`'s ancestors consistently.
* *A base block other than $`\mathbf{H}^\natural` (note v0.8.1-A91).* Grandpa needs the best chain containing
  an arbitrary base block, which §19 does not define. The model keeps $`\mathbf{H}^\natural` as the boundary
  of finality and adds the base as a condition ({ref "bestchain-voting"}[above]). Putting the base in
  place of $`\mathbf{H}^\natural` instead would exempt the base's unfinalized chain from {eq}`19.3` and
  from the `chain` reading of {eq}`19.2`. A third reading takes §19's "the chain on which the
  participant should make Grandpa votes" literally: vote for $`\mathbf{B}^\flat` (computed from
  $`\mathbf{H}^\natural`) if its chain contains the base, and wait otherwise. It waits wherever the best
  block is on another fork than the base, where the model still returns the best heads through the base.
* *Following parents.* The model follows a parent link only when the parent is in the store and
  has a smaller timeslot. A valid block always satisfies the timeslot condition {eq}`5.8`, and it makes
  the recursion well founded.
