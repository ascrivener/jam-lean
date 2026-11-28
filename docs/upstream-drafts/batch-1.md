# Upstream drafts, batch 1 (Gray Paper v0.8.1)

**Superseded by the paste-ready files in `batch-1/` (issue-1.md … issue-5-slips.md), which carry the reviewed text. Issues 1 and 2 were filed as gavofyork/graypaper#599 and #600.** This file is the original working draft, kept for the verification notes and the dropped list.

**Original status: DRAFT.** Adam reviews before anything goes to
gavofyork/graypaper. These drafts stay off `main` until he decides.

Source: `docs/upstream-candidates.md` at `a1b84ad`. Every quote below was checked against the paper's
TeX at tag `v0.8.1` (commit `b7044ad`, fetched with `scripts/fetch-paper.sh`). Equation numbers come
from `docs/site/gp-equations.json` (generated from the same commit). File:line references are into
the graypaper repository at that tag.

## What was checked, and what could not be

- **graypaper `main`** (`ab320d0`, 2026-11-16): its text is identical to v0.8.1. The diff
  `v0.8.1..main` touches only `VERSION` and `context.tex`, so nothing below is fixed on `main`.
- **Open PRs.** All 19 open PRs were fetched (`refs/pull/N/head`) and their diffs against v0.8.1
  searched for every equation below. Overlaps are noted per draft. Two candidates are already
  covered by open PRs and are dropped (see "Dropped").
- **Issues and PRs.** All 131 issues (open and closed) and every PR opened since 2026-09-01 were
  searched by title and body, and keyword searches were run over all PRs. No earlier report of any
  drafted item was found.
- **Not checked:** issue and PR *comments*, and review threads. This session's GitHub access
  reaches graypaper only through search, which returns titles and bodies but not comments. A
  maintainer could have mentioned one of these in a comment somewhere.

## Shortlist

| # | Draft | Candidate notes | Kind |
|---|---|---|---|
| 1 | Accumulation gas can exceed ℕ_G | v0.8.1-A61 | ill-typed |
| 2 | `export` of fewer than 𝖶_G octets (or of 0) gives no valid segment when φ₈ = 0 | v0.8.1-A63 | missing case / ill-typed |
| 3 | Account lookups δ[s] with no existence condition, after #566 | v0.8.1-A53, v0.8.1-A64 | missing case |
| 4 | RAM below 2^16: prose and ε^μ disagree | note 3 | self-contradictory |
| 5 | Combined small slips (5a–5e) | v0.8.1-A35, A60, A20, A26, A66 | ill-typed / slips |

**On combining.** Drafts 1–4 each need a decision from the editors (what the intended behaviour
is), so they are better as separate issues. The items in draft 5 are slips whose fix is evident
from the surrounding text; they would be easier to review as one issue (or one PR) than as five.
5e (A66) is the weakest: it cannot arise from a chain built from genesis, so it could also be left
out.

---

## Draft 1: Accumulation gas can exceed ℕ_G (Ψ_A and Δ₊ receive gas outside their declared type)

**Where (v0.8.1):** §12.2, eq. (12.24) `eq:accone`; eq. (12.18) `eq:accseq`; §12.3, eq. (12.25)
`eq:finalstateaccumulation` and the `\using g` above it; Appendix B.4, eq. (B.9) `eq:accinvocation`.

`text/accumulation.tex:345–352` (Δ₁):

```tex
      \tup{\psX, \mathbf{t}, \mathbf{r}, \mathbf{f}, s} &\mapsto \Psi_A(\psX, \thetime', s, g, \mathbf{i}^T \!\!\concat \mathbf{i}^U)
    ...
      g &= \subifnone{\mathbf{f}\sub{s}, 0}
        + \!\!\!\!\sum_{t \in \mathbf{t}, t_\dx¬dest = s}\!\!\!\!(t_\dx¬gas)
        + \!\!\!\!\!\!\!\!\sum_{r \in \mathbf{r}, d \in r_\wr¬digests, d_\wd¬serviceindex = s}\!\!\!\!\!\!\!\!(d_\wd¬gaslimit) \\
```

`text/pvm_invocations.tex:147–150` (Ψ_A's type):

```tex
  \Psi_A \colon\abracegroup{
    \tuple{
      \partialstate, \timeslot, \serviceid, \gas, \sequence{\operandtuple \cup \defxfer}
    }
```

`text/accumulation.tex:386–389` and `:181` (the outer gas limit, and Δ₊'s type):

```tex
    \using g &= \max\left(
      \Cblockaccgas,
      \Creportaccgas \cdot \Ccorecount + \textstyle \sum_{x \in \values{\alwaysaccers}}(x)
    \right) \\
```
```tex
    &\tuple{\gas, \defxfers, \workreports, \partialstate, \dictionary{\serviceid}{\gas}} \to \tuple{\N, \partialstate, \local¬fnservouts, \local¬fngasused, \defxfers} \\
```

**What's wrong.** ℕ_G = ℕ_{2^64} (`definitions.tex:12`). Each summand above is in ℕ_G, but the sums
are not bounded: the always-accumulate dictionary χ_Z is set by `bless` with any values in ℕ_G
(ℰ₈-decoded, `pvm_invocations.tex:795`), and a
service may also receive digest and transfer gas. So the g that Δ₁ passes to Ψ_A, and the g that
(12.25) passes to Δ₊, can be ≥ 2^64, while both functions declare that argument as ℕ_G (Ψ_A then
passes it on to Ψ_M, also typed ℕ_G). The paper does not say what happens in that case
(rejection, saturation or wrapping).

**Example.** The manager blesses χ_Z = {s ↦ 2^64 − 1}. In the next block, (12.25) gives
g = max(𝖦_T, 𝖦_A·𝖢 + 2^64 − 1) = 𝖦_A·𝖢 + 2^64 − 1 ≥ 2^64. Δ₊'s prefix condition (12.18) then admits
any reports whose digests total at most 𝖦_A·𝖢, so a report with one digest for s with gas limit
1 is accumulated, and Δ₁ computes g = (2^64 − 1) + 1 = 2^64 for s.

**Suggested fix.** One of (the choice is a design decision):
- saturate where the sums enter Ψ_A and Δ₊, e.g. `\Psi_A(\psX, \thetime', s, \min(g, 2^{64}-1), …)`
  and `\min(2^{64}-1, \max(\Cblockaccgas, …))`; or
- bound χ_Z in `bless` (e.g. require ∑_{x ∈ 𝒱(z)} x ≤ 𝖦_T − 𝖦_A·𝖢), which bounds (12.25)'s g; and,
  separately, cap Δ₁'s per-service g; or
- widen the gas argument of Ψ_A, Ψ_M and Δ₊ to ℕ and state how Ψ treats a counter ≥ 2^64.

Related: open PR #570 changes the same sums (to count equal values more than once) but does not
bound them.

Found while building an executable Lean model (jam-lean).

---

## Draft 2: `export` with φ₈ = 0 produces an empty "segment"

**Where (v0.8.1):** Appendix B.5.2 (refine host functions), `export` (Ω_E, index 8);
§14.3, eq. (14.20) `eq:zeropadding`; §14.2, eq. (14.1) `eq:segment`.

`text/pvm_invocations.tex:468–478` (Ω_E):

```tex
    \using p &= \registers_7 \\
    \using z &= \min(\registers_8, \Csegmentsize) \\
    \using \mathbf{x} &= \begin{cases}
      \zeropad{\Csegmentsize}{\mem\subrange{p}{z}} &\when \Nrange{p}{z} \subseteq \readable{\memory}\\
      \error &\otherwise
    \end{cases}\\
    ...
      \tup{\continue, \segoff + \len{\mathbf{e}}, \mathbf{e} \append \mathbf{x}} &\otherwise
```

`text/work_packages_and_reports.tex:331–336` (𝒫):

```tex
  \fnzeropad{n \in \Nclamp{1}{}}\colon\abracegroup{
    \blob &\to \blob[k \cdot n]\\
    \mathbf{x} &\mapsto \mathbf{x} \concat \sq{0, 0, \dots}\interval{((\len{x} + n - 1) \bmod n) + 1}{n}
  }
```

`text/work_packages_and_reports.tex:42`: `\segment \equiv \blob[\Csegmentsize]`, and the refine
context's export sequence is typed **e** ∈ ⟦𝕁⟧ (`pvm_invocations.tex:90`, `:429`).

**What's wrong.** With φ₈ = 0, z = 0 and μ[p..+0] = []. For |x| = 0 the padding term is
[0, 0, …]_{n…n} = [], so 𝒫_{𝖶_G}([]) = [] (𝔹_{k·n} with k = 0). Ω_E then appends [] to **e**,
but [] ∉ 𝕁 = 𝔹_{𝖶_G}, contradicting **e** ∈ ⟦𝕁⟧. For 0 < z ≤ 𝖶_G, 𝒫 gives exactly 𝖶_G octets, so
only z = 0 is affected.

**Example.** A refine program calls `export` with φ₇ = 2^16 (any value; [p..+0] is empty, so the
readability condition holds trivially) and φ₈ = 0. Read literally, the result is
**e**' = **e** ⌢ [[]], an empty export.

**Suggested fix.** Pad to exactly one segment in Ω_E, e.g.
`\mem\subrange{p}{z} \concat \sq{0, 0, \dots}\interval{0}{\Csegmentsize - z}`, instead of
`\zeropad{\Csegmentsize}{\mem\subrange{p}{z}}`. (Changing 𝒫 itself to map [] to n zeros would also
affect its erasure-coding uses, which open PR #590 is reworking for the empty case.)

Found while building an executable Lean model (jam-lean).

---

## Draft 3: δ[s] for a service that may not exist (reports' digests; the authorizer's host service)

**Where (v0.8.1):** §11.4, eqs. (11.32) and (11.45) `eq:reportcodesarecorrect`; §14.3, eq. (14.12);
Appendix B.2, eq. (B.1) `eq:isauthinvocation`; §3.5, eq. (3.7) (dictionary subscript).

`text/reporting_assurance.tex:331` and `:441–443`:

```tex
    \forall \wdX \in \wrX_\wr¬digests: \wdX_\wd¬gaslimit \ge \accounts\subb{\wdX_\wd¬serviceindex}_\sa¬minaccgas
```
```tex
\begin{align}\label{eq:reportcodesarecorrect}
  \forall \wrX \in \incomingreports, \forall \wdX \in \wrX_\wr¬digests : \wdX_\wd¬codehash = \accounts\subb{\wdX_\wd¬serviceindex}_\sa¬codehash
\end{align}
```

`text/work_packages_and_reports.tex:167` and `text/accounts.tex:116`:

```tex
    \wpX_\wp¬authcode &\equiv \histlookup(\accounts\subb{\wpX_\wp¬authcodehost}, (\wpX_\wp¬context)_\wc¬lookupanchortime, \wpX_\wp¬authcodehash)
```
```tex
    &\histlookup\colon \tuple{\serviceaccount, \timeslot, \hash} \to \optional{\blob} \\
```

`text/notation.tex:83–86`:

```tex
  &\forall \mathrm{K}, \mathrm{V}, \mathbf{d} \in \dictionary{\mathrm{K}}{\mathrm{V}}: \mathbf{d}\subb{k} \equiv \begin{cases}
    v & \text{if}\ \exists k : \kv{k}{v} \in \mathbf{d} \\
    \none & \otherwise
  \end{cases}\\
```

**What's wrong.** Since #566 removed the sentence making a subscript an implicit assertion that the
key exists, δ[k] = ∅ for k ∉ 𝒦(δ) (3.7). No condition in §11.4 requires a digest's service d_s to
exist, so (11.32) and (11.45) take fields of ∅ (∅_g, ∅_c), which are undefined. Likewise (14.12)
applies Λ, typed on 𝔸, to δ[p_h], which is ∅ when the host service p_h does not exist; Ψ_I's BAD
case tests only **p**_**u** = ∅.

**Example.** A guarantee for a report with one digest whose service index is not a key of δ: the
paper does not say whether the block is valid. (The test vectors reject it as `bad_service_id`.)
Similarly, a work-package whose p_h names no service: is **p**_**u** = ∅ (so Ψ_I gives BAD), or is the
package undefined?

**Suggested fix.** Add to §11.4, before (11.32):
`\forall \wrX \in \incomingreports, \forall \wdX \in \wrX_\wr¬digests : \wdX_\wd¬serviceindex \in \keys{\accounts}`,
and in (14.12) make the lookup conditional, e.g.
`\wpX_\wp¬authcode \equiv \histlookup(\accounts\subb{\wpX_\wp¬authcodehost}, …)` when
`\wpX_\wp¬authcodehost \in \keys{\accounts}`, and ∅ otherwise.

(Unrelated slip in the quoted (3.7): `\exists k` rebinds the key; it should be `\exists v`. This is
not in our candidate list; it is noted here only because it is in the quote. See "New observation"
below.)

Found while building an executable Lean model (jam-lean).

---

## Draft 4: RAM below 2^16: the prose says always panic, but ε^μ panics only on inaccessible indices

**Where (v0.8.1):** Appendix A.1 (memory access), the paragraph before eq. (A.9) and eq. (A.9).

`text/pvm.tex:170`:

> When an index of \textsc{ram} below $2^{16}$ is required, the machine always panics immediately
> without further changes to its state regardless of the apparent (in)accessibility of the value.

`text/pvm.tex:175–180`:

```tex
    \varepsilon^{\mu} &= \begin{cases}
      \continue &\when \mathbf{x} = \emptyset \\
      \panic &\when \min(\mathbf{x}) \bmod 2^{32} < 2^{16} \\
      \fault \times \Cpvmpagesize\floor{\min(\mathbf{x}) \bmod 2^{32} \div \Cpvmpagesize} &\otherwise
    \end{cases}\\
    \where \mathbf{x} &= \set{\build{x}{x \in \mathbf{r} \wedge x \bmod 2^{32} \not\in \readable\mem\ \vee\ x \in \mathbf{w} \wedge x \bmod 2^{32} \not\in \writable\mem}}
```

**What's wrong.** **x** holds only the *inaccessible* indices. If an index below 2^16 is accessed
and is accessible in μ, it is not in **x**, so the formula gives ▸ (or a fault for another index),
while the prose says the machine panics "regardless of the apparent (in)accessibility". The
formula and the prose disagree whenever μ makes any address below 2^16 accessible.

**Example.** μ with page 0 readable, and `load_u8` from address 0: **x** = ∅, so ε^μ = ▸ per the
formula, ☇ per the prose. (Y never makes these pages accessible, and `pages` rejects p < 16, so
standard invocations do not reach this; but Ψ is defined for any μ ∈ 𝕄.) Context: the rule was added for #446.

**Suggested fix.** Make the formula match the prose, e.g. add a first case
`\panic \when \exists x \in \mathbf{r} \cup \mathbf{w} : x \bmod 2^{32} < 2^{16}`
(and keep the existing cases for the rest); or, if the formula is the intent, reword the prose to
"an inaccessible index below 2^16 causes a panic rather than a fault".

Found while building an executable Lean model (jam-lean).

---

## Draft 5: Small slips (proposed as one issue)

Found while building an executable Lean model (jam-lean). Each item's fix follows from the
surrounding text.

### 5a. Ψ_M's R binds six components, Ψ_H returns seven (v0.8.1-A35)

**Where:** Appendix A.8, eq. (A.38) (Ψ_H) and eq. (A.48) (Ψ_M).

`text/pvm.tex:764` (Ψ_H's codomain) and `:867–872` (R):

```tex
    \tuple{\set{\panic, \oog, \halt} \cup \set{\fault} \times \pvmreg, \pvmreg, \gas, \bool, \regs, \ram, X}\\
```
```tex
      R(\gascounter, \Psi_H(\pvm¬blob, \imath, \gascounter, \registers, \mem, f, \context)) &\when Y(\jam¬blob, \mathbf{a}) = \tup{\pvm¬blob, \registers, \mem}\\
      \multicolumn{2}{l}{
        \quad \where R \colon \tup{\gascounter, \tup{\begin{alignedat}{5}
          &\varepsilon,\, &&\imath',\, &&\gascounter',\\
          &\registers',\, &&\mem',\, &&\context'
```

Ψ_H returns (ε, ı, ϱ, ϱ̃, φ, μ, x) (the gas-charged flag ϱ̃ was added in #508), but R destructures
(ε, ı', ϱ', φ', μ', x'). Read literally, φ' binds the flag (a 𝔹 value), μ' the registers and x'
the RAM. **Fix:** add the flag to R's pattern, e.g. `&\varepsilon,\, &&\imath',\, &&\gascounter',\, &&\gaschargedflag',\\`.

### 5b. Two length prefixes on dictionaries in (C.30) and (D.2) C(3) (v0.8.1-A60)

**Where:** Appendix C, eqs. (C.11) and (C.30); Appendix D, eq. (D.2), row C(3).

`text/serialization.tex:84–86` (C.11), `:244` (C.30) and `text/merklization.tex:26` (D.2):

```tex
  \forall K, V: \encode{d \in \dictionary{K}{V}} \equiv
    \encode{
      \var{\sq{
```
```tex
    \var{\wrX_\wr¬srlookup},
```
```tex
        \tup{\rh¬headerhash, \rh¬accoutlogsuperpeak, \rh¬stateroot, \encode[4]{\rh¬timeslot}, \var{\rh¬reportedpackagehashes}}
```

(C.11) already encodes a dictionary with its length (ℰ(↕[…])). r_l (`reporting_assurance.tex:43`)
and the β_H entries' **p** (`recent_history.tex:13`) are dictionaries ℍ → ℍ, and ↕x ≡ (|x|, x), so
ℰ(↕r_l) = ℰ(|r_l|) ⌢ ℰ(|r_l|) ⌢ …: the length twice. **Example:** r_l = {h ↦ h'} encodes as
[1, 1] ⌢ h ⌢ h' rather than [1] ⌢ h ⌢ h'. For C(3) the test vectors use one prefix: jam-lean's
decoder, reading one prefix, round-trips every raw state (201 of 201) of the four v0.8.0
block-import traces, and every β_H entry (even with an empty **p**) would differ under two prefixes. **Fix:**
drop `\var{…}` around `\wrX_\wr¬srlookup` in (C.30) and around `\rh¬reportedpackagehashes` in
(D.2).

### 5c. `new` with the registrar creating its own id: d' assigns d'[s] twice, and CASH reads it before FULL (v0.8.1-A20)

**Where:** Appendix B.5.3, `new` (Ω_N, index 20).

`text/pvm_invocations.tex:876` and `:900–904`, `:913–916`:

```tex
      \tup{\local¬desiredid, \imX_\im¬nextfreeid} &\when \imX_\im¬id = \mathbf{p}_\pr¬registrar \wedge \local¬desiredid < \Cminpublicindex \\
```
```tex
    \using \mathbf{d}' &= \mathbf{d} \exc \begin{cases}
      \mathbf{d}'\subb{i'} = \mathbf{a} &\text{always} \\
      \mathbf{d}'\subb{s}_\sa¬balance = \mathbf{d}\subb{s}_\sa¬balance - \mathbf{a}_\sa¬minbalance &\when x \in \set{0, 2} \\
```
```tex
      \tup{\continue, \mathtt{CASH}, …} &\otherwhen \mathbf{d}'\subb{s}_\sa¬balance < 0 \lor …
      \tup{\continue, \mathtt{FULL}, …} &\otherwhen \imX_\im¬id = \mathbf{p}_\pr¬registrar \wedge \local¬desiredid < \Cminpublicindex \wedge \local¬desiredid \in \keys{\mathbf{d}} \\
```

**Example:** the registrar (id s < 𝖲) calls `new` with φ₇ = 2^64 − 1 (funding from itself) and
desired id φ₈ = s. Then i' = s, so d' sets d'[s] = **a** and also changes d'[s]'s balance, which
conflict, and the CASH test (checked before FULL) reads d'[s]. The intended answer is presumably
FULL (s ∈ 𝒦(d)), but CASH may fire first depending on which assignment wins. **Fix:** test CASH on
d[s] (e.g. d[s]_b − a_t < 0 …), or move the FULL case above CASH.

### 5d. β_H^† indexes the last entry of a possibly empty β_H (v0.8.1-A26)

**Where:** §7, eq. (7.5).

`text/recent_history.tex:25`:

```tex
  \recenthistorypostparentstaterootupdate \equiv \recenthistory\quad\exc\quad\recenthistorypostparentstaterootupdate\subb{\len{\recenthistory} - 1}_\rh¬stateroot = \H_\¬priorstateroot
```

When β_H = [] (e.g. a genesis state with no recent history; the paper does not fix the genesis
state), β_H[|β_H| − 1] = β_H[−1] does not exist. **Fix:** add "β_H^† ≡ β_H when β_H = []".

### 5e. ⋃ of right-biased dictionary unions over the sequence β_H (v0.8.1-A66; weakest, optional)

**Where:** §11.4, eq. (11.44); §3.5, eq. (3.11).

`text/reporting_assurance.tex:435` and `text/notation.tex:103`:

```tex
  &\forall \wrX \in \incomingreports: \wrX_\wr¬srlookup \subseteq \local¬incomingpackagehashes \cup \bigcup_{b \in \recenthistory} b_\rh¬reportedpackagehashes
```
```tex
  \forall \mathbf{d} \in \mathrm{K}, \mathrm{V}, \tup{\mathbf{d}, \mathbf{e}} \in \dictionary{\mathrm{K}}{\mathrm{V}}^2 : \mathbf{d} \cup \mathbf{e} \equiv (\mathbf{d} \setminus \keys{\mathbf{e}}) \cup \mathbf{e}
```

Dictionary ∪ is right-biased, so ⋃_{b ∈ β_H} depends on the fold order when two entries of β_H
share a package hash, and the paper gives none; a lookup naming the "losing" segment root fails.
This cannot happen on a chain built from genesis, since (11.41) never lets a package already in β_H
be reported again, so it matters only for arbitrary pre-states. **Fix (if wanted):** state the
condition as membership, e.g. `\forall \kv{h}{e} \in \wr¬srlookup : \kv{h}{e} \in \mathbf{p} \vee \exists b \in \recenthistory : \kv{h}{e} \in b_\rh¬reportedpackagehashes`.

---

## Dropped

| Candidate | Why |
|---|---|
| v0.8.1-A19 (`check` tests the base state) | Superseded: open PR #573 (service-ID rework, listed as "Maybe post 0.8.1" in #579) removes `check` and the stride sequence. Also practically unreachable: a collision needs the stride sequence to wrap the ~2^32 id space within one invocation, and the NB after (B.13) already declares a block with a doubly attached id invalid. |
| note 1 (𝔓_S compares register values φ_A = φ_D) | Confirmed at `pvm.tex:1158`, but open PR #555 already changes it to `r_A = r_D` ("fixed one unrelated bug in the gas cost model spec where wrong symbols were used"). #555 is a large rework tagged "Post 0.8.1"; if Adam wants it fixed sooner, a one-line separate PR or a comment on #555 would do. |
| note 20 (`pages` defines no ε') | Settled by the paper: `pvm_invocations.tex:299` makes ε' ≡ ▸ "except as indicated below" for every host function. Suggest moving note 20 to "Not for upstream". |
| note 21 (F(c) uses g bound only in the ∃) | A common idiom, and §11 makes g unique; a matter of style, not an error. |
| zero-padding's `\len{x}` (should be `\len{\mathbf{x}}`) | Noticed while checking A63; already fixed in open PR #590. |
| Everything else in the gaps table | Readings with two reasonable answers, error names/orders the paper never claims to give (vector-only), or already resolved in v0.8.1. Not shortlisted for this batch. |

## New observation (not in `docs/upstream-candidates.md`)

- §3.5, eq. (3.7), `notation.tex:84`: `v & \text{if}\ \exists k : \kv{k}{v} \in \mathbf{d}` binds k
  again, leaving v free; it should read `\exists v`. Not in any open PR. It could be added to
  draft 5 as 5f if Adam agrees; it is not yet in the candidates file.
