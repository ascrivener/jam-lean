TITLE: δ[s] is used for services that may not exist (report digests; the authorizer's host service)

**Where (v0.8.1):** §11.4, eqs. (11.32) and (11.45) `eq:reportcodesarecorrect`; §14.3, eq. (14.12); Appendix B.2, eq. (B.1) `eq:isauthinvocation`; §3.5, eq. (3.7) (dictionary subscript).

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

**What's wrong.** #566 removed the sentence that made a subscript an implicit assertion that the key exists, so now δ[k] = ∅ for k ∉ 𝒦(δ) (3.7). No condition in §11.4 requires a digest's service d_s to exist, so (11.32) and (11.45) take fields of ∅ (∅_g and ∅_c), which are undefined. Likewise, (14.12) applies Λ, which is typed on 𝔸, to δ[p_h], which is ∅ when the host service p_h does not exist. Ψ_I's BAD case tests only **p**_**u** = ∅.

**Example.** Take a guarantee for a report with one digest whose service index is not a key of δ. The paper does not say whether the block is valid; the test vectors reject it with `bad_service_id`. Similarly, take a work-package whose p_h names no service: is **p**_**u** = ∅ (so that Ψ_I gives BAD), or is the package undefined?

**Suggested fix.** Add a condition to §11.4, before (11.32):
`\forall \wrX \in \incomingreports, \forall \wdX \in \wrX_\wr¬digests : \wdX_\wd¬serviceindex \in \keys{\accounts}`.
In (14.12), make the lookup conditional: **p**_**u** ≡ Λ(δ[p_h], …) when p_h ∈ 𝒦(δ), and ∅ otherwise.

Found while building an executable Lean model (jam-lean).
