TITLE: Accumulation gas can exceed ℕ_G: Ψ_A and Δ₊ receive gas outside their declared type

**Where (v0.8.1):** §12.2, eq. (12.24) `eq:accone` and eq. (12.18) `eq:accseq`; §12.3, eq. (12.25) `eq:finalstateaccumulation` and the `\using g` above it; Appendix B.4, eq. (B.9) `eq:accinvocation`.

`text/accumulation.tex:346–352` (Δ₁):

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

`text/accumulation.tex:386–389` (the outer gas limit) and `:181` (Δ₊'s type):

```tex
    \using g &= \max\left(
      \Cblockaccgas,
      \Creportaccgas \cdot \Ccorecount + \textstyle \sum_{x \in \values{\alwaysaccers}}(x)
    \right) \\
```

```tex
    &\tuple{\gas, \defxfers, \workreports, \partialstate, \dictionary{\serviceid}{\gas}} \to \tuple{\N, \partialstate, \local¬fnservouts, \local¬fngasused, \defxfers} \\
```

**What's wrong.** ℕ_G = ℕ_{2^64} (`definitions.tex:12`). Each summand above is in ℕ_G, but the sums are not bounded. A service can receive digest and transfer gas on top of its χ_Z entry. And `bless` accepts any ℰ₈-decoded values for χ_Z (`pvm_invocations.tex:794–806`). So the g that Δ₁ passes to Ψ_A, and the g that (12.25) passes to Δ₊, can be ≥ 2^64. Both functions declare that argument as ℕ_G, and Ψ_A passes it on to Ψ_M, also typed ℕ_G. The paper does not say what happens in that case: rejection, saturation or wrapping.

The definition of 𝖦_T (`definitions.tex:268`) says it "should be no smaller than $\Creportaccgas\cdot\Ccorecount + \sum_{g \in \values{\alwaysaccers}}(g)$". That "should" constrains the choice of a constant; `bless` does not enforce it, and (12.25)'s max explicitly allows for the case where it is violated.

**Example.** The manager blesses χ_Z = {s ↦ 2^64 − 1}. In the next block, (12.25) gives g = max(𝖦_T, 𝖦_A·𝖢 + 2^64 − 1) = 𝖦_A·𝖢 + 2^64 − 1 ≥ 2^64. So the argument to Δ₊ is already outside ℕ_G, with no reports at all. Now add one report with one digest for s with gas limit g_d, where max(1, δ[s]_g) ≤ g_d ≤ 𝖦_A (11.32 requires d_g ≥ δ[d_s]_g, `reporting_assurance.tex:331`). Δ₊'s prefix condition (12.18) admits it, since 2^64 − 1 + g_d ≤ g. Then Δ₁ computes g = (2^64 − 1) + g_d ≥ 2^64 for s.

**Suggested fix.** The choice is a design decision; one of:

- saturate where the sums enter Ψ_A and Δ₊, e.g. `\Psi_A(\psX, \thetime', s, \min(g, 2^{64}-1), …)` and `\min(2^{64}-1, \max(\Cblockaccgas, …))`;
- enforce the existing guidance on 𝖦_T (`definitions.tex:268`) in `bless`, e.g. reject with HUH when 𝖦_A·𝖢 + ∑_{(s, g) ∈ z} g > 𝖦_T. Then (12.25)'s g is 𝖦_T < 2^64. In the first round of (12.18), Δ₁'s per-service g is then bounded by the admitted prefix total (≤ g), so it is in ℕ_G too; later rounds, whose limit is g*, would need a cap or an argument; or
- widen the gas argument of Ψ_A, Ψ_M and Δ₊ to ℕ, and state how Ψ treats a counter ≥ 2^64.

Related: open PR #570 changes the same sums (so that equal values are counted more than once), but does not bound them.

Found while building an executable Lean model (jam-lean).
