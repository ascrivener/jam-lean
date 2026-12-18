# Security theorems

Theorems that say what an attacker can and cannot make the model accept. Tier 1 (2026-12-17):
statements about the model alone, with no assumption that cannot be proved today.

## The principle

The only assumption these results may add is one that cannot currently be proved: that the
cryptography cannot be broken by a polynomial-time **classical** adversary. JAM's curves (Ed25519,
Bandersnatch, BLS12-381) are not quantum-safe, so nothing here makes any claim against a quantum
adversary.

Even that assumption is not a hypothesis of any theorem. The theorems are stated over the
parametric core `JAM.importBlockWith params c`, for **every** crypto `c : JAM.Crypto`
(`JAM/Crypto.lean`), and are deterministic **reductions to forgery**: from the prior state and an
accepted block, an explicit function (an *extractor*) computes (key, message, signature) triples,
and the theorem says each one passes `c`'s verifier. Read with `c` the real primitives (JamCrypto,
which `JAM.importBlock` fixes), each triple is either a signature the key's holder made, or a
forgery. The hardness assumption enters only at that step of interpretation.

An honest supermajority (at most a third of a validator set malicious) is a hypothesis only where a
claim needs it, and the theorem says so.

All theorems below are proved with no `sorry` and depend only on `propext`, `Classical.choice` and
`Quot.sound` (`scripts/CheckAxiomsModel.lean`).

## Authorization (`JAM/Theorems/Security/Authorization.lean`)

Who must have signed an accepted block. Every theorem has the hypothesis
`importBlockWith params c chain σ B = .ok r` and nothing else (except `verdict_has_honest_judge`).
The plumbing (`JAM/Theorems/Security/Import.lean`) shows that an accepted block was accepted by
each section-level transition on the inputs $\Upsilon$ gives it, and that each transition checked
every item of its extrinsic.

| Theorem | GP v0.8.1 | What it proves |
|---|---|---|
| `guarantees_authorized` | §11.3–11.4 | Every guarantee has 2 or 3 credentials, from distinct validator indices. Each validator is assigned to the report's core by $\mathbf{M}$ (or $\mathbf{M}^\ast$ when the guarantee's slot is in the previous rotation); its key is that validator's own Ed25519 key in $\kappa'$ (or $\lambda'$ for an $\mathbf{M}^\ast$ in the previous epoch); the key is not an offender in $\psi'_O$; and the signature verifies over $\mathsf{X}_G \frown \mathcal{H}(r)$. |
| `guaranteeClaims_valid` | | Reduction form: every triple of `guaranteeClaims` (one per credential) verifies. |
| `assurances_authorized` | §11.2 | Assurer indices are strictly increasing (each validator assures at most once), each names a validator of the prior $\kappa$, and each signature verifies under its Ed25519 key over $\mathsf{X}_A \frown \mathcal{H}(\mathcal{E}(\mathbf{H}_P, a_f))$. |
| `assuranceClaims_valid` | | Reduction form. |
| `verdicts_authorized` | §10.2 | Every verdict's age is the prior epoch or the one before; its judges are distinct validators of $\mathbf{k}$ ($\kappa$, or $\lambda$ for the previous epoch), $\lfloor \frac{2}{3}|\mathbf{k}| \rfloor + 1$ of them; its outcome is defined (good, bad or wonky); each judgment verifies under its judge's key over $\mathsf{X}_v \frown r$. |
| `offences_authorized` | §10.2 | Every culprit's and fault's key is in $\lambda \cup \kappa$ and not already in $\psi_O$. A culprit's signature verifies over $\mathsf{X}_G \frown r$ (it guaranteed the bad report $r$); a fault's over $\mathsf{X}_v \frown r$ (it judged against the verdict). |
| `judgmentClaims_valid`, `offenceClaims_valid` | | Reduction forms. |
| `verdict_has_honest_judge` | §10.2 | **Hypothesis: at most a third of the judging set is malicious** (`bad : List Nat` of validator indices, `3 * bad.length ≤ \|k\|`). A good verdict has a positive judgment, and a bad verdict a negative one, from a validator outside `bad`. |
| `seal_authorized` | §6.4 | $\mathbf{H}_I$ indexes $\kappa'$. With $\mathbf{H}_A = (\kappa'_{\mathbf{H}_I})_b$: in ticket mode the seal verifies under $\mathbf{H}_A$ with context $\mathsf{X}_T \frown \eta'_3 \frown [i_a]$ over $\mathcal{E}_U(\mathbf{H})$ and its VRF output equals the slot's winning ticket; in fallback mode $\mathbf{H}_A$ is the slot's designated key and the seal verifies with context $\mathsf{X}_F \frown \eta'_3$; and the entropy source verifies under $\mathbf{H}_A$ with context $\mathsf{X}_E \frown \mathcal{Y}(\mathbf{H}_S)$. |
| `sealClaims_valid` | | Reduction form (Bandersnatch): one or two claims, all verifying. |

### How to read them

* **Reduction.** `guaranteeClaims_valid` says: from $\sigma$ and an accepted $B$, `guaranteeClaims`
  computes triples $(k, m, s)$ with $s$ a valid Ed25519 signature on $m$ under $k$. So if an
  accepted block names a guarantor who never signed $\mathsf{X}_G \frown \mathcal{H}(r)$, whoever
  built the block forged Ed25519. Under the classical hardness of Ed25519 forgery, a
  polynomial-time classical adversary cannot get a block accepted that credits a work report to a
  guarantor who did not sign it. The same reading applies to assurances, judgments, culprits,
  faults and (for Bandersnatch) the seal.
* **Honest judges.** `verdict_has_honest_judge` adds the honest-supermajority hypothesis and gives:
  a good verdict means at least one honest validator judged the report valid; a bad verdict means
  at least one honest validator judged it invalid (or, read with the reduction, a forgery).

### What they do not prove

* Nothing against a quantum adversary.
* **Distinct validators means distinct indices.** The paper does not require the keys of distinct
  validators to differ, and these theorems do not assume it: two indices holding the same key
  would count as two credentials.
* **Ticket mode is anonymous.** The paper designates a slot's author in ticket mode only by its
  ticket, so `seal_authorized` says that $\mathbf{H}_A$'s VRF output equals the ticket, not that
  $\mathbf{H}_A$ is a named key.
* **Wonky verdicts** get no honest-judge claim: their $\lfloor \frac{1}{3}|\mathbf{k}| \rfloor$ positive
  judgments can all come from malicious validators.
* **Not covered:** ticket proofs (Ring VRF, anonymous by design, so no per-key claim; their
  soundness is a property of the scheme) and BLS (used only by the Beefy commitment of §18,
  outside $\Upsilon$).
* The theorems are about `importBlockWith`, the model. That the model is faithful to the paper is
  checked by the vectors, not proved.
