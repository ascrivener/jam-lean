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

**What's wrong.** ℕ_G = ℕ_{2^64} (`definitions.tex:12`). Each summand above is in ℕ_G, but the sums are not bounded. `bless` can set the always-accumulate dictionary χ_Z to any values in ℕ_G (they are ℰ₈-decoded, `pvm_invocations.tex:795`), and a service can also receive digest and transfer gas. So the g that Δ₁ passes to Ψ_A, and the g that (12.25) passes to Δ₊, can be ≥ 2^64, yet both functions declare that argument as ℕ_G (and Ψ_A passes it on to Ψ_M, also typed ℕ_G). The paper does not say what happens in that case: rejection, saturation or wrapping.

**Example.** The manager blesses χ_Z = {s ↦ 2^64 − 1}. In the next block, (12.25) gives g = max(𝖦_T, 𝖦_A·𝖢 + 2^64 − 1) = 𝖦_A·𝖢 + 2^64 − 1 ≥ 2^64. Δ₊'s prefix condition (12.18) then admits any reports whose digests total at most 𝖦_A·𝖢. So a report with one digest for s, gas limit 1, is accumulated, and Δ₁ computes g = (2^64 − 1) + 1 = 2^64 for s.

**Suggested fix.** The choice is a design decision; one of:

- saturate where the sums enter Ψ_A and Δ₊, e.g. `\Psi_A(\psX, \thetime', s, \min(g, 2^{64}-1), …)` and `\min(2^{64}-1, \max(\Cblockaccgas, …))`;
- bound χ_Z in `bless` (e.g. require ∑_{x ∈ 𝒱(z)} x ≤ 𝖦_T − 𝖦_A·𝖢), which bounds (12.25)'s g, and separately cap Δ₁'s per-service g; or
- widen the gas argument of Ψ_A, Ψ_M and Δ₊ to ℕ, and state how Ψ treats a counter ≥ 2^64.

Related: open PR #570 changes the same sums (so that equal values are counted more than once), but does not bound them.

Found while building an executable Lean model (jam-lean).
