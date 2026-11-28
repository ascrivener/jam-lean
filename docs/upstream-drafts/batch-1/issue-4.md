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

**What's wrong.** **x** holds only the *inaccessible* indices. An accessed index below 2^16 that is accessible in μ is not in **x**, so the formula gives ▸ (or a fault, if another index is inaccessible). The prose, however, says the machine panics "regardless of the apparent (in)accessibility". So the formula and the prose disagree whenever μ makes any address below 2^16 accessible.

**Example.** Let μ have page 0 readable, and execute `load_u8` from address 0. Then **x** = ∅, so ε^μ = ▸ by the formula but ☇ by the prose. Standard invocations do not reach this case (Y never makes these pages accessible, and `pages` rejects p < 16), but Ψ is defined for any μ ∈ 𝕄. For context, the rule was added for #446.

**Suggested fix.** Make the formula match the prose by adding a first case:
`\panic \when \exists x \in \mathbf{r} \cup \mathbf{w} : x \bmod 2^{32} < 2^{16}`
and keeping the existing cases for the rest. Or, if the formula is the intent, reword the prose to say that "an inaccessible index below 2^16 causes a panic rather than a fault".

Found while building an executable Lean model (jam-lean).
