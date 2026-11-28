TITLE: PVM RAM below 2^16: the prose says always panic, but ε^μ (A.9) panics only on inaccessible indices

**Where (v0.8.1):** Appendix A.1 (memory access): the paragraph before eq. (A.9), and eq. (A.9).

`text/pvm.tex:170`:

> When an index of \textsc{ram} below $2^{16}$ is required, the machine always panics immediately without further changes to its state regardless of the apparent (in)accessibility of the value.

`text/pvm.tex:175–180`:

```tex
    \varepsilon^{\mu} &= \begin{cases}
      \continue &\when \mathbf{x} = \emptyset \\
      \panic &\when \min(\mathbf{x}) \bmod 2^{32} < 2^{16} \\
      \fault \times \Cpvmpagesize\floor{\min(\mathbf{x}) \bmod 2^{32} \div \Cpvmpagesize} &\otherwise
    \end{cases}\\
    \where \mathbf{x} &= \set{\build{x}{x \in \mathbf{r} \wedge x \bmod 2^{32} \not\in \readable\mem\ \vee\ x \in \mathbf{w} \wedge x \bmod 2^{32} \not\in \writable\mem}}
```

Loads and stores index RAM cyclically: they read `\memr` = μ↺ and write `\memwr` = μ'↺ (`pvm.tex:10–11`), with μ↺[i] ≡ μ[i mod |μ|] (`notation.tex:118`). **x** reduces each index mod 2^32 when testing accessibility, but the panic test reduces only the minimum.

**What's wrong.** The formula and the prose disagree in two cases.

1. **An access that wraps around 2^32 (reachable).** Take `load_ind_u16` with φ_B = 2^32 − 1 and ν_X = 0, so the access is μ↺[2^32 − 1 ..+ 2]. If **r** holds the unreduced indices, as the `mod 2^32` inside **x** suggests, then **r** = {2^32 − 1, 2^32}. Under Y both are inaccessible: the top 𝖹_Z octets and the bottom 𝖹_Z octets are never mapped. So **x** = {2^32 − 1, 2^32} and min(**x**) mod 2^32 = 2^32 − 1 ≥ 2^16, and the formula gives a fault at page address 2^32 − 𝖹_P. But the access requires index 2^32 mod 2^32 = 0, which is below 2^16, so the prose says panic.
2. **Accessible low RAM.** **x** holds only the *inaccessible* indices. An accessed index below 2^16 that is accessible in μ is not in **x**, so the formula gives ▸ (or a fault), while the prose says panic "regardless of the apparent (in)accessibility". For example, with page 0 readable, `load_u8` from address 0 gives **x** = ∅, so ▸ by the formula but ☇ by the prose. Y never maps these pages, and `pages` rejects p < 16, so this case needs a μ from outside the standard invocations; but Ψ is defined for any μ ∈ 𝕄.

**Suggested fix.**

- To follow the prose, add a first case:
  `\panic \when \exists x \in \mathbf{r} \cup \mathbf{w} : x \bmod 2^{32} < 2^{16}`
  and keep the existing cases for the rest. This covers both cases above.
- If the formula is the intent instead, reword the prose to say that "an inaccessible index below 2^16 causes a panic rather than a fault". The formula must then also take the minimum over reduced indices, `\min(\set{x \bmod 2^{32} : x \in \mathbf{x}})`, to give panic in case 1.

For context, the rule was added for #446; a `%TODO: #446` comment still sits at the top of `pvm.tex`.

Found while building an executable Lean model (jam-lean).
