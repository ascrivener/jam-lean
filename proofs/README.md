# Mathlib proofs about the model

A separate Lake package (Adam, 2026-11-26, jam-lean#272): Mathlib (tag `v4.36.0`, matching the
toolchain) is allowed only here. Nothing outside `proofs/` imports these modules, so the model, its
executables and tests never resolve or fetch Mathlib. The package requires the root package by
path (`require «jam-lean» from ".."`) and does not change the model's definitions.

```
cd proofs
lake exe cache get        # Mathlib's prebuilt oleans
lake build                # builds the model modules it needs (in ../.lake) and the proofs
lake env lean CheckAxioms.lean   # only propext, Classical.choice, Quot.sound
```

## `ErasureProofs`: erasure-code recovery (GP v0.8.1 Appendix H)

Against `JAM/Erasure.lean` as it is (namespace `JAM.Erasure.Proofs`):

| Module | Content |
| --- | --- |
| `Field` | GF(2¹⁶) = `AdjoinRoot (X¹⁶ + X⁵ + X³ + X² + 1)` over `ZMod 2`; `φ` maps a 16-bit number to the element with those coordinates in 1, α, …, α¹⁵. α has order 2¹⁶ − 1 (small kernel computations by `decide +kernel`, no `native_decide`), so the ring is a field (`instField`). |
| `Tables` | The model's table loops (`expTable`, `logTable`, `toFieldTable`, `ofFieldTable`) by loop invariants, never evaluated: `GF.add`/`GF.mul`/`GF.inv` are +, ·, ⁻¹ through `φ`; `toField`/`ofField` (Cantor basis) are inverse bijections below 2¹⁶. |
| `Interp` | `interpolate (lagrange src tgt) words` evaluates Mathlib's `Lagrange.interpolate` through the points (x_{src[k]}, words[k]~) at each x_t, for distinct source indices below 2¹⁶ (`interpolate_lagrange`). |
| `Recovery` | Every coded word is an evaluation of the piece's polynomial of degree < d' (`encode_word`, `msgPoly_degree_lt`), so any d' points determine it; the headline results below. |

Headline theorems (`ErasureProofs/Recovery.lean`):

```lean
theorem recover_encode {v : ℕ} (hv : v ≤ 32768) {data : ByteArray} {chunks : List ByteArray}
    (henc : encode v data = some chunks) {J : List ℕ} (hJ : J.Nodup)
    (hlen : J.length = originalShards v) (hJv : ∀ j ∈ J, j < v) :
    recover v (J.map fun j => (chunks[j]!, j)) = some data

theorem erasure_recovery {v : ℕ} (hv : v ≤ 32768) (data : ByteArray)
    (hsize : data.size % (2 * originalShards v) = 0) :
    ∃ chunks, encode v data = some chunks ∧ chunks.length = v ∧
      ∀ J : List ℕ, J.Nodup → J.length = originalShards v → (∀ j ∈ J, j < v) →
        recover v (J.map fun j => (chunks[j]!, j)) = some data

theorem encode_isSome_iff (v : ℕ) (data : ByteArray) :
    (encode v data).isSome ↔ data.size % (2 * originalShards v) = 0

-- the two chains of the vectors: 1023 validators / any 342 chunks, 6 validators / any 3 chunks
theorem recover_encode_full ... (hlen : J.length = 342) (hJv : ∀ j ∈ J, j < 1023) : ...
theorem recover_encode_tiny ... (hlen : J.length = 3) (hJv : ∀ j ∈ J, j < 6) : ...
```

`v ≤ 2¹⁵` keeps every code index (below v + d' − d) under 2¹⁶, so distinct indices are distinct
field points; it covers both chains. The chunks may be given in any order.

## `AuditProofs`: audit soundness (GP v0.8.1 §17.3; security tier 2)

Namespace `JAM.Auditing.Proofs`, against `JAM/Auditing.lean` and `JAM/Shuffle.lean` as they are.
The assumptions and what is not covered are in `docs/security.md`, "Tier 2".

| Module | Content |
| --- | --- |
| `Escape` | `no_honest_tranche0_of_audited`: if a view has $U(w)$ for a bad report, no honest validator selected $w$ in tranche 0 (hypotheses H1–H3, at most a third malicious). |
| `ShuffleMiss` | `missCount_le`: an exact count, in naturals, of the sequences in $[0,M)^n$ for which $\mathcal{F}$ leaves a given element out of its first $k$ items. |
| `Soundness` | `prob_no_honest_tranche0_le`, `audit_escape_tranche0` (under Mathlib's uniform measure `Measure.uniformOfFinset` on all validators' draws; idealised: uniform shuffle numbers), `audit_escape_tranche0_full` (< 2⁻²⁹ for 1023 validators, 341 cores), `audit_escape_tranche0_upto` and `audit_escape_tranche0_upto_full` (the same for "audited at some tranche ≤ T"), `eps0_341_pow_le`, `eps0_two`. |
| `LaterTranches` | Later tranches under ELVES's adaptive crash corruptions: `laterSelected_eq_num`, `chain_subset_ann` and `escape_of_audited` (deterministic), `sum_F_succ_le` and `sum_F_zero_le` (the branching bound), `audit_escape_adaptive`, `pLater_ge`, `hx_of_linear`, `audit_escape_adaptive_full` (< 2⁻¹³ for 1023 validators, 341 cores, α + β ≤ 341); `escape_of_audited_le` and `prob_escape_le`, giving `audit_escape_adaptive_upto` and `audit_escape_adaptive_upto_full` (the same bounds for "audited at some tranche ≤ T"); `hx_full`, `bound_full`. |
| `Finality` | Tier 1 composed with tranche 0 (imports `JAM.Theorems.Consensus`): `finality_bad_report_le` (a valid, disciplined commit finalizes a block with an unfinalized ancestor matching one of $K$ (block, bad report) occurrences fixed before the draws with probability at most $K \cdot \varepsilon_0(C)^{\lvert H\rvert}$; draws per block, `SlotDraws`), `finality_bad_report_le_full` (≤ $K \cdot 2^{-29}$ for 1023 validators, 341 cores), `uniformOfFinset_eval` (uniform marginals), `paperView`, `fallbackView_H123` and an `example` (non-vacuity: all hypotheses hold together). |

## `SafroleProofs`: Safrole ticket anonymity (GP v0.8.1 §6.7, Appendix G; security tier 2)

Namespace `JAM.Safrole.Proofs`, in VCVio's oracle computations, against `JAM/Safrole.lean` as it
is. The hypothesis, how it relates to the cited ring-VRF paper, and what is not covered are in
`docs/security.md`, "Tier 2: Safrole ticket anonymity".

| Module | Content |
| --- | --- |
| `Games` | `VrfSuite` (abstract Thin and Ring VRF provers on one key pair); the Ring VRF pair-anonymity game `pairAnonExp` (the hypothesis) and the Safrole ticket-anonymity game `ticketAnonExp`; `reduction`. |
| `Context` | `contextSeparation`: ticket, fallback-seal, entropy and audit ($\mathsf{X}_U$, GP §17.3) contexts are pairwise distinct; the ticket context determines $(\eta, e)$ for $e < 256$. `initialContext_audit`, `laterContext_audit`: $s_0$'s and $s_n(w)$'s contexts are audit contexts. |
| `Reduction` | `ticketAnonExp_eq` (the Safrole experiment is the reduction's pair-anonymity experiment), `ticketAnonAdvantage_eq`, `ticketAnon_le_pairAnon`, `ticketAnonymity`. |

## Dependencies

Besides the root package (by path), `lakefile.lean` requires:

| Package | Pin | Licence | Brought in by |
| --- | --- | --- | --- |
| Mathlib | tag `v4.36.0` (fc4f59e) | Apache-2.0 | direct (Adam, 2026-11-26) |
| VCVio (Verified-zkEVM/VCV-io) | tag `v4.36.0` (8781bec) | Apache-2.0 | direct (Adam, 2026-12-22) |
| PolyFun (Verified-zkEVM/PolyFun) | 528b3b1 | Apache-2.0 | VCVio |
| QuantumFoundations (lean-crypto-foundations) | 5ecbeec | Apache-2.0 or MIT | VCVio |
| cslib (leanprover/cslib) | tag `v4.36.0` (22b3963) | Apache-2.0 | VCVio |
| batteries, aesop, Qq, plausible, ProofWidgets4, import-graph, LeanSearchClient | as in `lake-manifest.json` | Apache-2.0 | Mathlib |
| Cli (leanprover/lean4-cli) | tag `v4.36.0` | MIT | Mathlib, VCVio |

VCVio pins the same Mathlib commit as this package, and `require VCVio` comes before `require
mathlib` so that the Mathlib pin here is the one Lake keeps. VCVio is not in Mathlib's cache, so
`lake build` compiles the VCVio modules that `SafroleProofs` imports (and their PolyFun and cslib
imports) from source. VCVio's `extern_lib` C backends sit in git submodules that Lake does not
fetch for a dependency; they become empty stubs and only an executable would link them, and this
package has none. Its source contains no `axiom`, `sorry`, `native_decide`, `implemented_by` or
`bv_decide`; its three `partial def`s are in tactic code, not in proofs.
