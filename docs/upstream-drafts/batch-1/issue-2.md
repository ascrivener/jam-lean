TITLE: export (Ω_E) with φ₈ = 0 appends an empty "segment", contradicting e ∈ ⟦𝕁⟧

**Where (v0.8.1):** Appendix B.5.2 (refine host functions), `export` (Ω_E, index 8); §14.3, eq. (14.20) `eq:zeropadding`; §14.2, eq. (14.1) `eq:segment`.

`text/pvm_invocations.tex:469–478` (Ω_E):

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

`text/work_packages_and_reports.tex:42`: `\segment \equiv \blob[\Csegmentsize]`. The refine context's export sequence is typed **e** ∈ ⟦𝕁⟧ (`pvm_invocations.tex:90`, `:429`).

**What's wrong.** With φ₈ = 0 we get z = 0 and μ[p..+0] = []. For |x| = 0 the padding term is [0, 0, …]_{n…n} = [], so 𝒫_{𝖶_G}([]) = [] (an element of 𝔹_{k·n} with k = 0). Ω_E then appends [] to **e**, but [] ∉ 𝕁 = 𝔹_{𝖶_G}, which contradicts **e** ∈ ⟦𝕁⟧. For 0 < z ≤ 𝖶_G, 𝒫 gives exactly 𝖶_G octets, so only z = 0 is affected.

**Example.** A refine program calls `export` with φ₈ = 0 and any φ₇ (the range [p..+0] is empty, so the readability condition holds trivially). Read literally, the result is **e**' = **e** ⌢ [[]], an empty export.

**Suggested fix.** Pad to exactly one segment in Ω_E: replace `\zeropad{\Csegmentsize}{\mem\subrange{p}{z}}` with `\mem\subrange{p}{z} \concat \sq{0, 0, \dots}\interval{0}{\Csegmentsize - z}`. (Changing 𝒫 itself to map [] to n zeros would also affect its erasure-coding uses; open PR #590 instead disallows erasure-coding empty input.)

See also #583, which covers a different case: a package with no exports at all.

Found while building an executable Lean model (jam-lean).
