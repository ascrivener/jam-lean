TITLE: Small slips in v0.8.1: Ψ_M's R arity, double length prefixes, new's d'[s], β_H^† on empty β_H, dictionary subscript

Five small slips, collected in one issue. In each case the fix follows from the surrounding text.

### 1. Ψ_M's R binds six components, but Ψ_H returns seven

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

Ψ_H returns (ε, ı, ϱ, ϱ̃, φ, μ, x); the gas-charged flag ϱ̃ was added in #508. R, however, destructures (ε, ı', ϱ', φ', μ', x'). Read literally, φ' binds the flag (a 𝔹 value), μ' binds the registers and x' binds the RAM.

**Fix:** add the flag to R's pattern, e.g. `&\varepsilon,\, &&\imath',\, &&\gascounter',\, &&\gaschargedflag',\\`.

### 2. Two length prefixes on dictionaries in (C.30) and in (D.2), row C(3)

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

(C.11) already encodes a dictionary together with its length (ℰ(↕[…])). Both r_l (`reporting_assurance.tex:43`) and the **p** of each β_H entry (`recent_history.tex:13`) are dictionaries ℍ → ℍ. Since ↕x ≡ (|x|, x), ℰ(↕r_l) = ℰ(|r_l|) ⌢ ℰ(|r_l|) ⌢ …, so the length is written twice. For example, r_l = {h ↦ h'} encodes as [1, 1] ⌢ h ⌢ h' rather than [1] ⌢ h ⌢ h'. The block-import traces of the test vectors (v0.8.0) serialize C(3) with a single prefix.

**Fix:** drop `\var{…}` around `\wrX_\wr¬srlookup` in (C.30) and around `\rh¬reportedpackagehashes` in (D.2).

### 3. `new`: when the registrar creates its own id, d' assigns d'[s] twice, and CASH reads it before FULL

**Where:** Appendix B.5.3, `new` (Ω_N, index 20).

`text/pvm_invocations.tex:876`, `:900–903` and `:914–916`:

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

Example: the registrar, whose id s is below 𝖲, calls `new` with φ₇ = 2^64 − 1 (so it funds the new service itself) and desired id φ₈ = s. Then i' = s, so d' sets d'[s] = **a** and also changes d'[s]'s balance; the two assignments conflict. The CASH test, which comes before FULL, reads d'[s]. The intended answer is presumably FULL (s ∈ 𝒦(d)), but CASH may fire first, depending on which assignment wins.

**Fix:** test CASH on d[s] (e.g. d[s]_b − a_t < 0 …), or move the FULL case above CASH.

### 4. β_H^† indexes the last entry of a possibly empty β_H

**Where:** §7, eq. (7.5).

`text/recent_history.tex:25`:

```tex
  \recenthistorypostparentstaterootupdate \equiv \recenthistory\quad\exc\quad\recenthistorypostparentstaterootupdate\subb{\len{\recenthistory} - 1}_\rh¬stateroot = \H_\¬priorstateroot
```

When β_H = [], for example in a genesis state with no recent history (the paper does not fix the genesis state), the entry β_H[|β_H| − 1] = β_H[−1] does not exist.

**Fix:** add "β_H^† ≡ β_H when β_H = []".

### 5. The dictionary subscript's definition quantifies the wrong variable

**Where:** §3.5, eq. (3.7).

`text/notation.tex:83–86`:

```tex
  &\forall \mathrm{K}, \mathrm{V}, \mathbf{d} \in \dictionary{\mathrm{K}}{\mathrm{V}}: \mathbf{d}\subb{k} \equiv \begin{cases}
    v & \text{if}\ \exists k : \kv{k}{v} \in \mathbf{d} \\
    \none & \otherwise
  \end{cases}\\
```

`\exists k` binds the key k a second time and leaves v free. Read literally, the condition says only that **d** is non-empty, and it does not determine v.

**Fix:** `v & \text{if}\ \exists v : \kv{k}{v} \in \mathbf{d}`, or simply `v & \text{if}\ \kv{k}{v} \in \mathbf{d}`.

Found while building an executable Lean model (jam-lean).
