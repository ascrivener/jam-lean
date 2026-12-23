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
  built the block forged Ed25519. Under the classical hardness of Ed25519 forgery and the
  collision resistance of Blake2b-256, a polynomial-time classical adversary cannot get a block
  accepted that credits a work report to a guarantor who did not sign it. The collision
  resistance is needed because the signature is over $\mathsf{X}_G \frown \mathcal{H}(r)$, not $r$:
  a guarantor that signed a report $r'$ with $\mathcal{H}(r') = \mathcal{H}(r)$ would also be
  credited with $r$. The same reading applies to assurances, judgments, culprits,
  faults and (for Bandersnatch) the seal.
* **Honest judges.** `verdict_has_honest_judge` adds the honest-supermajority hypothesis and gives:
  a good verdict means at least one honest validator judged the report valid; a bad verdict means
  at least one honest validator judged it invalid (or, read with the reduction, a forgery).

### What they do not prove

* Nothing against a quantum adversary.
* **Distinct validators means distinct indices.** These theorems do not assume that distinct
  indices hold distinct keys: two indices holding the same key would count as two credentials.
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

## Isolation and accounting (`JAM/Theorems/Security/Isolation.lean`, `Accounting.lean`, `Upsilon.lean`)

What one service's accumulation can do to the rest of the state, and where balance goes. These
need no crypto assumption at all: they hold for the accumulation functions alone, so for every
crypto parameter. They cover one accumulation of one service, $\Psi_A$ (GP v0.8.1 eq. B.9,
`accinvocation`, with the host calls of Appendix B.7), and one parallel round $\Delta_*$ (eq.
`accpar`, in `Round.lean` and `RoundFunds.lean`), the sequence of rounds $\Delta_+$ (eq. `accseq`,
`Block.lean`) and a whole block $\Upsilon$ (`Upsilon.lean`).

**The one hypothesis, `IdRoom`.** $|\mathbf{e}_\mathbf{d}| + \lfloor g / \mathsf{M}_N \rfloor + 44 <
2^{32} - 2^8 - \mathsf{S}$: the accounts and the gas leave room in the public id range for every
`new` the run can make. It excludes exactly the case the paper leaves undefined, gap v0.8.1-A77
(`docs/upstream-candidates.md`): with the public id range full, $\text{check}$ does not terminate,
and the model's `new` would overwrite an existing account. It is not an assumption about the
world: it is decidable from the inputs (any gas below about $1.6 \cdot 10^{13}$ satisfies it with a
realistic number of services). Under it, `new_no_overwrite` shows that `new` never writes over an
account.

| Theorem | GP v0.8.1 | What it proves |
|---|---|---|
| `psiA_isolation` | B.9, B.7 | **IdRoom.** In an accumulation of $s$ from $\mathbf{e}$ in slot $t$, an account $k$ that is not $s$ and whose effective supervisor in $\mathbf{e}$ is not $s$ is unchanged (kept, or still absent), except that an id with no account in $\mathbf{e}$ may now hold a new account created by $s$ in slot $t$. |
| `psiA_modified_sound` | B.9 ($x_\mathbf{w}$) | **IdRoom.** Every account of $\mathbf{e}$ the accumulation changed or removed is in the modified set it returns (what $\Delta_*$'s merge relies on). |
| `psiA_privileges` | B.7 ($\Omega_B$, $\Omega_A$, $\Omega_D$) | No hypothesis. The manager and always-accumulate map change only if $s$ is the manager; the delegator, registrar and staging set only if $s$ is the manager or holds the role; core $c$'s assigner and authorizer queue only if $s$ is the manager or $c$'s assigner (roles as in $\mathbf{e}$; the manager appears because it can `bless` itself into a role mid-run). |
| `psiA_conserves` | B.9, B.7 ($\Omega_T$, $\Omega_N$, $\Omega_J$) | **IdRoom.** Total funds (balance plus supervisor balance, over all accounts) afterwards plus the deferred transfers made equal total funds before plus the incoming transfers to $s$. |
| `accPar_isolation` | 12.19 (`accpar`) | **IdRoom** for the round's gas. After a round that succeeds, an account is unchanged, or a service of the round ($\mathbf{s}$) is it or its effective supervisor, or the only change is preimages provided to its requests ($I$, §12.2; `Provided`), or it is new: created in this slot by a service of the round (possibly with preimages provided since). |
| `accPar_conserves` | 12.19 (`accpar`) | **IdRoom** and **`hpart`**. Total funds afterwards plus the round's outgoing deferred transfers equal total funds before plus the incoming transfers addressed to accounts. |
| `psiA_zero` | B.9 | No hypothesis. $\Psi_A$ with gas 0 and no inputs returns $\mathbf{e}$, nothing modified, no transfers (every host call costs gas). This is why the effective supervisors and privileged services $\Delta_*$ runs outside $\mathbf{s}$ change nothing. |
| `new_no_overwrite` | B.7 ($\Omega_N$) | If the next free id is not an account (which the run invariant gives before every host call, under IdRoom), `new` keeps every existing account, changing at most the balance fields of the one paying. |

### How to read them

* **Isolation.** A service cannot touch an account it does not supervise. Transfers to another
  service are deferred: the amount leaves $s$'s funds now and reaches the destination in the
  destination's own accumulation. The only accounts $s$ can change directly are its own and those
  whose effective supervisor it is (eq. `effectivesupervisor`), and the only new ones are those it
  creates.
* **Accounting.** Balance only moves: deferred transfers carry it out of $s$, `new` moves it from
  the paying account to the new one, `eject` moves the ejected account's funds to the ejector,
  and incoming transfers are credited before the code runs.
* **The round.** $\Delta_*$ takes each account from the run of the service itself if it modified
  it, and otherwise from its effective supervisor's run ($M$), and discards a service's run when
  both modified its account ($N$). `accPar_isolation` shows that this merge lets no service of the
  round change an account it neither is nor supervises. `accPar_conserves` shows that the merge
  loses no balance: whichever run $M$ picks for an account, every other run left that account as
  it was (`roundAcc_other`, from `psiA_modified_sound` and the discard rule).
* **`hpart`**: no transfer of the round is addressed to a service whose effective supervisor
  (another service) also runs in it. Without it, a discarded run would drop that service's incoming
  transfers. It is what $\Delta_+$'s partition $T$ (eq. `accseq`) is for; `accSeq_hpart` shows
  the partition gives it, so the block-level theorems do not assume it.
* **IdRoom for a round** is stated for `roundGas`: the free gas $\mathbf{f}$, the transfers' gas
  and the work digests' gas limits, which bounds the gas of every service's $\Delta_1$
  (eq. `accone`).
* **Named loss.** If $s$ has no account when its transfers arrive (for example, it was ejected
  earlier in the block), $\Psi_A$ returns $\mathbf{e}$ (eq. B.9, first case) and the transfers'
  amounts are lost: `psiA_conserves`'s `if e.accounts.contains s then inSum inputs else 0`. This
  is the paper's definition, not a reading.

### The block (`Block.lean`, `Upsilon.lean`)

The round facts chain over $\Delta_+$'s rounds and lift to $\Upsilon$ (`JAM.importBlockWith`, for
any crypto parameter). A service is **accumulated** in the block (`Accumulated σ' s`) if its
accumulation record $(N, T, G)$ in the posterior statistics $\pi'_S$ (eq. 12.29, §13.2) is
nonzero: it had a work digest accumulated, received a deferred transfer, or used gas. These are
exactly the services that act in some round (`BlockActive`).

| Theorem | GP v0.8.1 | What it proves |
|---|---|---|
| `block_isolation` | §4, 12.18–12.29 (`accseq`, `accpar`), §12.4 | **BlockRoom** and **hsc**. If $\Upsilon$ accepts a block and neither service $k$ nor its effective supervisor in $\delta$ was accumulated, $k$'s account is unchanged or is its prior account with at most preimages provided in this slot (`Provided`); if $k$ had no account, it still has none or holds an account created in this slot by an accumulated service. |
| `block_no_mint` | §4, 12.18–12.29, §12.4 | **BlockRoom.** If $\Upsilon$ accepts a block, the total funds (balance plus supervisor balance, over all accounts) afterwards are at most those before. |
| `accSeq_isolation`, `accSeq_no_mint` | 12.18 (`accseq`) | The same for $\Delta_+$ alone, under IdRoom for the gas its rounds used; `accSeq_no_mint` adds the incoming transfers. |
| `accSeq_origin`, `accSeq_size` | 12.18 (`accseq`) | Every account after $\Delta_+$ is one from before, with its creation slot and parent, or new: created in this slot by a service that acts in some round. The accounts grow by at most one per $\mathsf{M}_N$ of gas used. |

**Named hypothesis `BlockRoom σ σ'`.** IdRoom for the prior accounts and the gas the block's
accumulation actually used: the sum of $G$ over $\pi'_S$ (`accGasUsed`), read from the block's own
statistics. It is decidable from the prior and posterior state. Each `new` costs at least
$\mathsf{M}_N$ gas, so the used gas bounds the accounts the block creates; this is what lets one
bound cover all rounds, where the gas offered to each round would not.

**Named hypothesis `hsc`** (`block_isolation` only). $k$'s recorded `supervisorCreated` is not the
block's slot $\mathbf{H}_T$. It is decidable from the prior state. It holds in every state that
$\Upsilon$ reaches from a genesis state whose creation slots are at most its $\tau$ (argued, not
proved): the field is only ever set to the creation slot of an existing account (by `new` and by
the host call that sets a supervisor), which is at most the slot of the block that sets it, and
each block's slot exceeds its parent's. It is needed because an account created in this block
has creation slot $\mathbf{H}_T$: without `hsc`, such an account could take an id whose old
supervisor link would then name it, changing $k$'s effective supervisor mid-block.

**Why no-mint is an inequality.** Funds can be lost by the paper's definitions, never created: a
deferred transfer whose receiver has no account when it is accumulated (ejected earlier in the
block) is lost (eq. B.9, first case), and so are deferred transfers still pending when $\Delta_+$
stops ($n = 0$ in eq. `accseq`). The exact amount lost depends on the rounds' intermediate states,
so the theorem states the bound.

### What they do not prove

* `hsc`'s reachability argument above is not a theorem.
* The theorems are about the model. That the model is faithful to the paper is checked by the
  vectors, not proved.

## State root (`JAM/Theorems/Security/StateRoot.lean`, `StateRootTrie.lean`)

Whether the state root $M_\sigma(\sigma) = M(T(\sigma))$ (GP v0.8.1 Appendix D) commits to the
state. No crypto hypothesis: the theorems are deterministic reductions to breaking Blake2b-256, and
the trie uses the concrete Blake2b-256 (`JAM/Blake2b.lean`), not a parameter.

**The root binds against breaks of $\mathcal{H}_{255}$, not of full Blake2b-256.**
$\mathcal{H}_{255}$ is Blake2b-256 with its first bit cleared. A *break* (`Break.Valid`) is either
a **collision** (two different octet strings with equal $\mathcal{H}_{255}$) or a **preimage of
zero** (a string whose $\mathcal{H}_{255}$ is zero). Generic classical work: about $2^{127.5}$ for
a collision and $2^{255}$ for a preimage of zero.

| Theorem | GP v0.8.1 | What it proves |
|---|---|---|
| `stateRoot_binding` | §D.1–D.2 | Two different canonical states with the same root: `extractState σ₁ σ₂` returns a break. |
| `extractState_valid`, `extractRoot_valid` | §D.2 | Soundness, no hypothesis: whatever the extractor returns, from two states or dictionaries with the same root, is a break. |
| `root_binding` | §D.2 | The trie alone: two different dictionaries whose keys are all 31 octets, with the same root $M$, yield a break by `extractRoot`. |
| `serialize_injective` | §D.1 | $T$ is injective on canonical states. |
| `serialize_keys` | §D.1 | Every key of a canonical state's $T(\sigma)$ is 31 octets (the decoder rejects any other length). |

### Why only $\mathcal{H}_{255}$, and why a preimage of zero

* **The first bit of a left child is dropped.** $B(l, r) = [0] \frown \text{bits}(l)_{1\dots}
  \frown \text{bits}(r)$ (GP §D.2) keeps 255 bits of the left child's hash. Two left children
  whose hashes differ only in their first bit give the same branch node, and so the same root,
  with no collision of full Blake2b-256 anywhere.
* **An empty subtree is $0^{32}$**, not the hash of anything. Example: $d_1 = \{a, b, c\}$ with
  $a$'s first key bit 0 and $b$'s and $c$'s 1, and $d_2 = \{b, c\}$. Their roots are equal
  exactly when $\mathcal{H}_{255}(L(a)) = 0$: the root then gives a preimage of zero, not a
  collision.

The extractor (`extract`) walks the two tries in parallel. It returns the first pair of nodes that
differ although their hashes agree (up to the first bit for a left child), or two different values
of regular leaves under one key with equal hashes, or a node facing an empty subtree.

### The hypothesis: canonical states

`State.Canonical p σ` says that the model's inverse of $T$, `StateDecode.decodeState p` (the one
the conformance target uses), recovers $\sigma$ from $T(\sigma)$. It is one hypothesis per state,
not a relation between the two, and is checked by running the decoder. It is what makes $T$
injective. It fails on states the paper's encodings cannot hold: naturals beyond their fixed widths
(e.g. $\tau \ge 2^{32}$), hashes that are not 32 octets, sequences not of the lengths $\mathsf{C}$,
$\mathsf{E}$, $\mathsf{Q}$ fix, a storage or request key that is not 27 octets, a preimage stored
under a hash other than its own, and two of the state's own keys coinciding (for example two
preimage keys of one service that agree in their 27 octets). It is sufficient, not the weakest
possible condition. The theorems hold for every `p : Params`.

### What they do not prove

* **Reachability is not claimed.** Nothing here proves that genesis or `importBlock` produce
  canonical states.
* **No in-repo witness.** No theorem in the repository exhibits a state satisfying
  `State.Canonical`. The trace runner's round trip (`Tests/TraceTest.lean`, `roundTrip`) decodes
  and re-serializes every trace state and compares key-values and root, which is evidence that
  such states exist, but it checks $T(\text{decode}(T)) = T$, not the proposition itself.
* **The paper's $\sigma$ commits only to 27 octets of each storage key's hash.** The state key
  $C(s, \mathbf{x})$ keeps the first 27 octets of $\mathcal{H}(\mathbf{x})$ (GP §D.1). Two
  paper states whose storage keys $\mathbf{k} \ne \mathbf{k}'$ (or requests) agree there, i.e. a
  216-bit truncated collision of $\mathcal{H}(\mathcal{E}_4(2^{32}-1) \frown \mathbf{k})$ (about
  $2^{108}$ generic work), have the same $T(\sigma)$ and the same root. The model already holds
  storage and requests by those 27 octets (upstream-candidates v0.8.1-A40), so the theorems bind
  $\sigma$ as the model holds it. This is a limit of what the paper's $\sigma$ commits to, not of
  the proof.
* Nothing against a quantum adversary.
* The theorems are about the model's $T$ and $M$. That they are faithful to the paper is checked by
  the vectors (every trace's state root), not proved.

## Bad work (`JAM/Theorems/Security/BadWork.lean`)

What the disputes system (§10) does to a work report once a verdict judges it bad, against
guaranteeing (§11) and accumulation (§12). Every theorem has only the hypothesis that the block
(`importBlockWith params c chain σ B = .ok (σ', t)`) or the chain of blocks
(`importChainWith params c ch σ Bs = .ok (σn, ts)`) is accepted, for any crypto `c`.

| Theorem | GP v0.8.1 | What it proves |
|---|---|---|
| `newly_judged_cleared` | 10.14, 11.40–11.41 | Let $r$ be newly in $\psi'_B$ or $\psi'_W$ (the block has a bad or wonky verdict on it). (a) No report the block makes available ($\mathbf{R}$, `t.available`, which §12 accumulates) has hash $r$. (b) An entry of $\rho'$ with hash $r$ is a guarantee of this same block. (c) A report pending in the prior $\rho$ with hash $r$ is not in $\rho'$: the verdict clears it and the block cannot guarantee it again (its package is in the known set, eqs. 11.40–11.41). |
| `judged_permanent` | 10.10, 10.15–10.18 | Along a chain: $\psi_G$, $\psi_B$, $\psi_W$ and $\psi_O$ only grow, and no block carries a verdict on a report judged at the start. A bad report stays bad and can never be judged good or wonky. |
| `culprits_punished` | 10.6, 10.7, 10.18 | Each culprit names a report in $\psi'_B$ and its key is a new offender (in $\psi'_O$, not in $\psi_O$, a key of $\lambda \cup \kappa$) whose signature verifies over $\mathsf{X}_G \frown r$; the same for faults (over $\mathsf{X}_v \frown r$); $\psi'_O$ is exactly $\psi_O$ plus these keys; and no culprit or fault names a report the block judges wonky. |
| `offender_never_guarantees` | 6.16, 11.21–11.22 | Along a chain: a key in $\psi_O$ at the start is the key of no guarantee credential (`guaranteeClaims`) in any later block. |
| `newly_bad_has_honest_judge` | 10.12 | If $r$ is newly in $\psi'_B$, the block has a verdict on $r$ with outcome bad, and for **every** set `bad` of at most a third of its judging set's indices, a judge outside `bad` signed $\mathsf{X}_\bot \frown r$ (and the signature verifies). The honest-supermajority bound is quantified inside the conclusion, not a hypothesis. |
| `bad_has_honest_judge` | 10.12 | Chain form: if $r \in \psi_B$ at the end and not at the start, some block of the chain newly judged it bad, with the conclusion above. |

### How to read them

* **Cancelling availability.** A verdict that judges $r$ bad or wonky before $r$ becomes available
  cancels it: $r$ leaves $\rho$ in the same block and is not among the reports that block hands
  to accumulation. With the reduction: $r$ was judged bad only if an honest validator signed
  "invalid" for it, or someone forged that signature.
* **Permanent record.** A judged report cannot be judged again, so a bad verdict can never be
  overturned on the same chain, and offenders stay offenders and never guarantee again.

### What they do not prove

GP v0.8.1 does not give the following, so the theorems do not claim it. The first three are
findings in `docs/upstream-candidates.md` (v0.8.1-A83, A84, A85), each with a block-import session
under `vectors/readings/session/`.

* **Resubmission (v0.8.1-A83).** No equation of §11 or §12 reads $\psi_B$ (it appears only in §10 and in the
  state serialization). A report judged bad that is not pending in $\rho$ (for example, one
  guaranteed only on another fork) can be guaranteed by a later block, or the same one, and then
  accumulated. §10's prose says recording bad reports "is important to ensure that said reports
  are not allowed to be resubmitted".
* **The ready queue (v0.8.1-A84).** Eq. 10.14 clears only $\rho$. A report that has become available and waits
  in the ready queue $\omega$ is accumulated despite a bad verdict, in the verdict's block or
  later. §10's prose says a non-positive verdict "has the effect of cancelling its imminent
  accumulation, as can be seen in equation 10.14", which holds only for reports still in $\rho$.
* **Culprits are optional (v0.8.1-A85).** A bad verdict needs no culprits: eq. 10.13 asks a fault for each
  good verdict, and nothing asks a culprit for a bad one. So a bad verdict need not punish anyone.
* **Where offenders are excluded.** $\psi_O$ keys are excluded from new guarantees (Φ in
  eqs. 6.16, 11.21–11.22), from Safrole's incoming keys (Φ, eq. 6.16) and from being reported
  again (**k** in §10.2). They are not excluded from assurances (§11.2) or from judging verdicts
  ($K(a)$ is $\kappa$ or $\lambda$ unfiltered). Only the guarantee exclusion is proved here.
* **Wonky verdicts** only clear $\rho$; they carry no honest-judge claim and punish no one.
* The paper's backstop against accumulated bad work is off-chain: validators disregard any chain
  that accumulates a report at least a third of them judge invalid (§17.3, §19;
  `JAM/BestChain.lean`). No theorem here is about fork choice.

## Chain (`JAM/Theorems/Security/Chain.lean`, `ChainExtrinsic.lean`)

Whether the header hash $\mathcal{H}(\mathcal{E}(\mathbf{H}))$ (GP v0.8.1 §5, Appendix C) commits to
the header and to the chain behind it. No crypto hypothesis: the theorems are deterministic
reductions to finding a **collision of full Blake2b-256** (`Collision.Valid`: two different octet
strings with the same $\mathcal{H}$; about $2^{128}$ generic classical work). The header hash uses
the concrete Blake2b-256 (`hashL`), not a parameter and not $\mathcal{H}_{255}$.

| Theorem | GP v0.8.1 | What it proves |
|---|---|---|
| `encode_injective` | App. C | $\mathcal{E}(\mathbf{H})$ is injective on canonical headers. |
| `header_binding` | §5, App. C | Two different canonical headers with the same hash: `extractHeader` returns a collision (their encodings). |
| `chain_binding` | eq. 5.2 | Two linked chains of canonical headers with the same head hash, neither a suffix of the other: `extractChain` returns a collision. |
| `chain_binding_length` | eq. 5.2 | The same for two different chains of equal length. |
| `extractChain_valid` | eq. 5.2 | Soundness, no hypothesis: whatever `extractChain` returns, from two linked chains with the same head hash, is a collision. |
| `chain_states_binding` | eq. 5.9, App. D | Same-length linked chains with the same head, and canonical states whose roots are the headers' $\mathbf{H}_R$: the states are equal, or `extractChain` returns a Blake2b-256 collision, or `extractStates` a break of $\mathcal{H}_{255}$ (see "State root"). |
| `extrinsic_binding` | eqs. 5.4–5.7 | Two different canonical extrinsics with the same $\mathbf{H}_X$: `extractExtrinsic` returns a collision. |
| `extractExtrinsic_valid` | eqs. 5.4–5.7 | Soundness, no hypothesis: whatever `extractExtrinsic` returns is a collision. |
| `blocks_binding` | §5, eqs. 5.2, 5.4–5.7 | Two different same-length lists of blocks with linked canonical headers, canonical extrinsics committed to by $\mathbf{H}_X$, and the same head hash: `extractBlocks` returns a collision. |
| `importBlockWith_header` | eqs. 5.2, 5.4–5.9 | An accepted block (any crypto `c`) has $\mathbf{H}_R = M_\sigma(\sigma)$ and $\mathbf{H}_X$ the extrinsic's hash, and, **if** the chain retains a header, $\mathbf{H}_P$ the hash of the last one (with no retained header, nothing about $\mathbf{H}_P$ is checked or claimed): the hypotheses above are what block import checks. |

A chain is a list of headers, oldest first (as `Chain.ancestors`), with each header's
$\mathbf{H}_P$ the hash of the one before it (`Linked`). The extractor walks back from the two
heads and returns the first pair of headers whose encodings differ although their hashes agree.

### The hypothesis: canonical headers

`Header.Canonical p h` says that the model's decoder `Header.decode p` recovers $\mathbf{H}$ from
$\mathcal{E}(\mathbf{H})$. It is per header and checkable by running the decoder, the same pattern
as `State.Canonical`. It fails on headers whose fields do not fit their encodings: $\mathbf{H}_T \ge
2^{32}$, $\mathbf{H}_I \ge 2^{16}$, hashes and keys not of 32 octets, signatures not of 96, a
winning-tickets marker not of $\mathsf{E}$ tickets. Under it, $\mathcal{E}$ is injective.

### What is bound and what is not

* **Every header of a same-length chain**, all fields: the seal $\mathbf{H}_S$ and the VRF signature
  $\mathbf{H}_V$ are inside $\mathcal{E}(\mathbf{H})$.
* **The state before each block**, through $\mathbf{H}_R$ and the state-root theorems. Not the
  posterior state of the head block: only the next block's $\mathbf{H}_R$ commits to it.
* **Not the chain's length, or its genesis.** A chain and any suffix of it are both linked and have
  the same head; the oldest header's $\mathbf{H}_P$ commits to a parent only if one is given. So
  `chain_binding` allows the suffix case, and that escape is genuine.
* **Every extrinsic**, through $\mathbf{H}_X$ (eqs. 5.4–5.7). $\mathbf{H}_X$ is a hash of the
  hashes of five parts, two of which hold preimage data and work reports only by their hash, so
  the extractor looks for a collision at three levels: the concatenated part hashes, a part, and a
  preimage's data or a work report's encoding. Preimage data and work reports are bound in full.
  What a work report commits to only by hash (its work package, exported segments) is outside
  this result.
* **`Extrinsic.Canonical p x`** asks each part to decode back: $\mathcal{E}_T$, $\mathcal{E}_A$
  and $\mathcal{E}_D$ with the model's decoders, each work report with `WorkReport.decode`, and the
  hashed parts $\mathbf{p}$ and $\mathbf{g}$ (eqs. 5.6–5.7), which the model never decodes, with
  `preimageDigests` and `guaranteeDigests`, written from those equations. Checkable by running the
  decoders; not claimed for accepted extrinsics.
* Reachability is not claimed: nothing proves that the headers `importBlock` accepts are canonical.
* Nothing against a quantum adversary.

## Cost (`JAM/Theorems/Security/Cost.lean`, `CostSteps.lean`, `CostExtrinsic.lean`)

How much work an accepted block can make the importer do. Lean already proves that block import
terminates; these theorems bound how much it does. They need no crypto assumption and no
hypothesis beyond the block being accepted: they hold for `importBlockWith params c` with every
crypto `c`.

**Which PVM runs are in $\Upsilon$.** Only $\Psi_A$ (eq. `accinvocation`), once per service per
round of $\Delta_+$. $\Psi_I$ and $\Psi_R$ run off-chain: block import only checks the gas a report
claims for them against $\mathsf{G}_I$ and $\mathsf{G}_R$ (`checkReportLoad`). Deferred transfers are
inputs to $\Psi_A$; there is no separate on-transfer invocation in v0.8.1.

**The paper's budget.** $g = \max(\mathsf{G}_T, \mathsf{G}_A \cdot \mathsf{C} + \sum \chi_\mathbf{z})$
(eq. `finalstateaccumulation`, `accGasBudget`). Each round of $\Delta_+$ (eq. `accseq`) takes the
longest prefix of reports whose digests' gas limits, plus the gas of the pending transfers, plus the
free gas $\mathbf{f}$, fit in $g$. The next round gets $g^* = g + \sum_{\mathbf{t}^*} t_g - \sum
\mathbf{u}^*$. The always-accumulate gas $\chi_\mathbf{z}$ is $\mathbf{f}$ in the first round only.
`transfer` ($\Omega_T$) charges its sender $\mathsf{C}_T + l$ ($\mathsf{C}_T = 575$), and $l$
becomes the deferred transfer's gas.

| Theorem | GP v0.8.1 | What it proves |
|---|---|---|
| `psiA_gasUsed_le` | eq. `accinvocation` | One $\Psi_A$ with gas $g$ reports at most $\min(g, 2^{64} - 1)$ used. |
| `psiA_xferCost_le` | eq. `accinvocation`, $\Omega_T$ | The deferred transfers one $\Psi_A$ returns cost its sender $\mathsf{C}_T$ plus their gas each, out of the gas it used (`xferCost`). This includes the exceptional context kept on a panic or out-of-gas. |
| `accPar_gas` | eq. `accpar` | One round: the services' gas used is at most the round's gas (free gas, transfers' gas, digests' gas limits), and the round's new transfers cost at most that. |
| `accSeq_gas` | eq. `accseq` | $\Delta_+$, if the starting transfers and free gas fit in $g$: $\sum \mathbf{u} + \sum_{\mathbf{t}} t_g \le g + \sum_{\mathbf{t}_D} t_g$, where $\mathbf{t}_D$ is the transfers delivered over all rounds, and the delivered transfers cost at most $\sum \mathbf{u}$ plus the cost of $\mathbf{t}$. |
| `block_gas` | §12 | For a whole block: there are transfers `ts`, those the block's accumulation delivered (as many as the sum of $T$ in $\pi'_S$, `accXfers`), such that the gas the block's accumulation used (the sum of $G$ in $\pi'_S$, `accGasUsed`) is at most $g$ plus the gas `ts` carried, and `ts` cost their senders at most `accGasUsed`. |
| `block_gas_burned` | §12 | Corollary: `accGasUsed` minus the gas `ts` carried is at most $g$, and $\mathsf{C}_T \cdot$ `accXfers` plus that carried gas is at most `accGasUsed`. |
| `psi_steps` | §A.1 | $\Psi$ reaches its result within $2(\lvert\mathbf{c}\rvert + 1)(\varrho - \varrho') + 2\lvert\mathbf{c}\rvert + 2$ machine steps (`runFuel`), where $\varrho - \varrho'$ is the gas it consumed and $\lvert\mathbf{c}\rvert$ is the code length (`codeSize`). Each step executes at most one instruction. |
| `codeSize_le` | eq. `deblob` | $\lvert\mathbf{c}\rvert$ is at most the blob's length and at most $2^{25}$. |
| `extrinsic_bounds` | §6.7, §10.2, §11.1–11.4, §12.4 | An accepted block has at most $\mathsf{K}$ tickets; at most 16 verdicts, 16 culprits and 16 faults; at most $\lvert\kappa\rvert$ assurances; and at most $\mathsf{C}$ guarantees. Each guarantee has 2 or 3 credentials, 1 to $\mathsf{I}$ digests, a variable-size part of at most $\mathsf{W}_R$ octets, and digest gas limits summing to at most $\mathsf{G}_A$ (`GuaranteeSized`). There are at most 256 preimages, of at most $2^{25}$ octets in all. |

### How to read them

* **Burned gas is bounded by the budget.** The gas the block's PVM runs consume themselves is
  `accGasUsed` less the gas passed on in delivered transfers, and `block_gas_burned` bounds it by
  $g$. Gas passed on in a transfer is charged to the sender, and the receiver can spend it again in
  a later round. That gas is not burned twice: the sender's charge for $l$ executes nothing.
* **Each transfer costs at least $\mathsf{C}_T$.** So the number of transfers a block delivers is
  at most `accGasUsed` $/ \mathsf{C}_T$.
* **Steps, per run.** A run of $\Psi$ between host calls takes at most
  $2(\lvert\mathbf{c}\rvert + 1)$ steps per unit of gas it consumes, plus $2\lvert\mathbf{c}\rvert + 2$.
  The factor $\lvert\mathbf{c}\rvert$ is there because a basic block costs at least one unit of
  gas but can hold up to $\lvert\mathbf{c}\rvert$ instructions. For a service,
  $\lvert\mathbf{c}\rvert$ is at most $2^{25}$ (`codeSize_le`). `psiARun` runs only code blobs of
  at most $\mathsf{W}_C = 4 \cdot 10^6$ octets.
* **The extrinsic.** Every list $\Upsilon$ walks over in the extrinsic is bounded by a constant of
  the paper, or by $\lvert\kappa\rvert$ for assurances.

### Steps for the whole block: argued, not proved

Adam chose to argue the composition here rather than to instrument the model with a
step-counting copy of $\Delta_+$. The argument:

* $\Psi_A$ runs $\Psi$ in segments separated by host calls (`psiHFuel`). Each segment takes at most
  $2(\lvert\mathbf{c}\rvert + 1)$ steps per unit of gas its instructions consume, plus
  $2\lvert\mathbf{c}\rvert + 2$ (`psi_steps`).
* Every host call charges a positive base cost (Appendix B; the smallest is 48, for `gas`), so a run
  with gas $\varrho$ makes at most $\varrho / 48$ host calls. That every accumulate
  host call charges at least its base cost is read off the code, not proved here.
* So a run's steps are at most about $2(\lvert\mathbf{c}\rvert + 1)$ times its instructions' gas,
  plus $(2\lvert\mathbf{c}\rvert + 2)$ times its host calls plus one.
* Summed over the block, the instructions' gas is at most the burned gas (the charge for a
  transfer's $l$ executes nothing), which `block_gas_burned` bounds by $g$.
* What the argument does not bound is the per-run overhead times the number of runs. The model
  runs $\Delta_1$ in every round for the effective supervisor of every account and for every
  privileged service (`roundNeeded`). Most of these runs have gas 0 and stop at once
  (`psiA_zero`), but each still decodes its service's code blob. So that part grows with
  $\lvert\delta\rvert$ and the number of rounds, not with the gas. This is how the model evaluates
  the paper's definitions, not a cost the paper prescribes.

### What they do not prove

* **The statistics' $G$ is not bounded by the budget.** $G(s)$ in $\pi'_S$ is the gas the service
  was charged (the $\mathbf{u}$ of eq. `accseq`), which includes the $l$ it passed on in
  transfers. Gas passed back and forth is counted again in every round.
  * Example: $\chi_\mathbf{z} = \{A \mapsto 16 \cdot 10^9\}$, so $g \approx 32.03 \cdot 10^9$. $A$
    and $B$ each transfer to the other with $l$ = (gas left) $- 575 - c$, with $c \le 1000$ for
    their own instructions.
  * Round 1: $A$ uses $16 \cdot 10^9$. Round 2: $B$ receives about that much and uses it. Round 3:
    $A$ again. After three rounds $\sum G \approx 48 \cdot 10^9 > g$.
  * Each round lowers $g^*$ by only about 1575, so this continues for about $10^7$ rounds, with
    $\sum G$ of order $10^{17}$.
  * The paper calls $G$ gas used and never bounds its sum by $g$, so this is not a disagreement
    with the paper (no upstream row). What is bounded is the burned gas (`block_gas_burned`).
* **The budget is not bounded by $\mathsf{G}_T$.** $g$ is a maximum that includes
  $\sum \chi_\mathbf{z}$, and the manager sets $\chi_\mathbf{z}$ through `bless` with values up to
  $2^{64} - 1$. The paper's description of $\mathsf{G}_T$ ("the total gas allocated … for all
  Accumulation", 3.5 s on the reference hardware) holds only while
  $\sum \chi_\mathbf{z} \le \mathsf{G}_T - \mathsf{G}_A \cdot \mathsf{C}$ ($423 \cdot 10^6$). Beyond
  that, the manager, a privileged role, can raise a block's gas without bound. The theorems are
  stated against `accGasBudget`, which includes $\chi_\mathbf{z}$.
* **Each run is capped at $2^{64} - 1$ gas** (the model saturates, upstream-candidates
  v0.8.1-A61). The block bound holds regardless.
* **No code-independent constant for steps.** The step bound is linear in $\lvert\mathbf{c}\rvert$.
  A constant independent of the code would need a proof about how the paper's gas cost of a basic
  block grows with its length, and is not attempted.
* **Work outside the PVM** is not measured: host calls copying memory (their linear gas terms
  charge for it), decoding code blobs, Merklization, and the ready queue and state, whose sizes
  are bounded by deposits and history, not by the block.
* The theorems are about the model. That it is faithful to the paper is checked by the vectors,
  not proved.

### Rounds that cost little gas (GP issue #614, upstream note v0.8.1-A89)

The bounds above are in gas. What they leave open is the cost of a round of $\Delta_+$ that
burns little of it. A service can defer-transfer its remaining gas to itself: the transferred gas
is added back into $g^*$ (eq. 12.18), so it accumulates again in the next round. Such a round burns
only $\mathsf{C}_T + 48$ (`transfer` and `gas`) and a few instructions, about 731 gas, while each
round is a fresh $\Psi_A$ invocation (eqs. 12.24, B.9) that is charged no gas to start. So a block
allows about $g / 731$ rounds (about $2 \cdot 10^7$ if reports fill all $\mathsf{C}$ cores), and the
gas budget covers the import time only if a round costs about 150 ns. Measured costs are about
0.02–0.7 ms per round, so such a block takes minutes to a few hours to import. No privilege is needed. The magnitude rests
on an engineering premise: that $\Psi_A$ cannot be made about 1000× cheaper.
This is the "per-run overhead times the number of runs" that the argument above does not bound.

Affected: every implementation of $\Delta_+$ as the paper defines it, this model included. The
model follows the paper as written, with no switch or mode (CLAUDE.md, "the paper over conformance
tooling"); the finding is reported upstream as
[gavofyork/graypaper#614](https://github.com/gavofyork/graypaper/issues/614). Acknowledged in the Gray Paper Matrix channel on 2026-12-22 by a Parity engineer as a known issue: the transfer gas cost does not currently account for this. Found independently and earlier by a Parity-commissioned audit of the Gray Paper, whose findings are not public; acknowledged on the issue (2026-12-22), where it is tracked. Parity reports that transfer and compilation costs are the main known gaps, and the gas model is being reworked. No vector is
published for it (`docs/vectors/readings-inventory.md`, A89).

### Fetches that cost little gas (GP issue #615, upstream note v0.8.1-A90)

A second gap of the same kind is in refine and $\Psi_I$. `fetch` cases 8 and 9 return the
authorizer configuration $\mathbf{p}_f$ and the authorization token $\mathbf{p}_j$ for a flat 84
and 88 gas, with no per-octet rate (Appendix I), while the other variable-length cases charge 96
gas per KiB or more. Eq. 14.6 bounds the two only together with the work items, by
$\mathsf{W}_I = 13{,}791{,}360$ octets; the 64 octets each in eq. 14.8 are an assumption of the
derivation, not a limit. So one call can copy about 13.8 MB for about 200 gas, and $\mathsf{G}_R$
(5 s at 4.7 GHz) allows about $1.2 \cdot 10^8$ such calls: at about 200 gas per call and 0.7–1.2 ms per copy, roughly 23–39 h. In $\Psi_I$, $\mathsf{G}_I$ (50 ms) allows about $1.2 \cdot 10^6$, roughly 14–24 min. The model
follows the paper as written (`CgasY`, `hostFetch`); reported upstream as
[gavofyork/graypaper#615](https://github.com/gavofyork/graypaper/issues/615). No vector
distinguishes a reading (`docs/vectors/readings-inventory.md`, A90).

### Gaps not filed upstream

Two further pricing gaps were considered and not filed:

* **Refine memory.** Nothing bounds the total memory of a refine invocation: `machine` allows 63
  inner machines and `pages` up to $2^{20}$ pages (4 GiB) in each, so the total can reach about
  64× the outer machine's 4 GiB, against the virtual core of §20 ("up to 2GB in RAM"). Not filed:
  the paper already marks paging and memory limits as to do (a comment in the v0.8.1 source,
  `pvm.tex`:1167–1169).
* **`write` values.** $\Omega_W$ charges 216 gas per KiB of value (Appendix I), below the cost of
  hashing the values into the state root with Blake2b: about 15–33× single-threaded, about 1–2×
  $\mathsf{G}_T$ across 16 cores at block scale, and bounded in volume by the deposit. Not filed:
  weak once parallelism is counted, and the open re-pricing PR gavofyork/graypaper#591 raises the
  rate to 865 gas per KiB.

## Consensus: finality implies an honest audit (`JAM/Theorems/Consensus.lean`)

What a GRANDPA commit for a block $B$ says about audits (GP v0.8.1 §17.3: "For any block we must
judge it to be audited … before we vote for the block to be finalized in GRANDPA"; §19). This is the
deterministic part of the question. GRANDPA itself (rounds, prevotes,
estimates, safety) is not modelled, and no network model is used. The definitions are in
`JAM/Consensus/Finality.lean`.

| Theorem | GP v0.8.1 | What it proves |
|---|---|---|
| `finality_honest_audit` | §17.3, §19 | Let `c` be a commit for $B$: precommits for blocks $\ge B$, from distinct voters of the voter set, at least `threshold` of them. Suppose at most $f$ voters are not honest, $2f+1 \le$ `threshold`, the block order is transitive, and honest voters follow the **voting discipline**. Then at least $f+1$ precommits of `c`, from distinct honest voters, were each cast with every unfinalized block of $\mathrm{chain}(B)$ audited ($\mathbf{U} = \top$) in that voter's view at its vote. |
| `finality_honest_audit_supermajority` | §17.3, §19 | The same with $n$ = the voter list's length, under $3f \le n$ (which includes GRANDPA's strict $3f < n$) and a threshold above $(n+f)/2$. |
| `chainAudited_of_acceptable` | §19, (19.2) | A node that precommits only to blocks §19 accepts under the `chain` reading of (19.2) (note v0.8.1-A21) meets the discipline in its own store's view (`storeLe_trans`: that view's block order is transitive). |

### The hypotheses

* **The voting discipline** (`Disciplined`), a behavioural hypothesis on honest voters: an honest
  voter precommits to $t$ only if every unfinalized block of $\mathrm{chain}(t)$ is audited in its view
  at that time. This is §17.3's rule applied to each block the precommit counts for, and it agrees
  with the chain reading of (19.2) (A21). It is assumed, not derived. GRANDPA's step 4 asks a voter to
  precommit $g(V_{r,v})$, and GP v0.8.1 does not say what a voter does when that block is unaudited.
* **At most $f$ voters of the voter set are not honest**, with $2f+1 \le$ `threshold`. The voter set is
  a parameter: GP v0.8.1 does not specify GRANDPA's voter set (searched all of `text/*.tex` for
  `grandpa`, `vote`, `voter` and `finali`). The `supermajority` form asks only $3f \le n$, so it
  covers the strict $3f < n$ that GRANDPA assumes: with a threshold above $(n+f)/2$ strictness is not
  needed. GRANDPA's published
  analysis (arXiv 2007.01560 §3.1) fixes $3f+1$ voters; JAM's $\mathsf{V}$ is not of that form, so the
  threshold is a parameter, and any threshold above $(n+f)/2$ gives the result.
* **Signatures are abstracted.** A precommit's voter is its attribution, taken as given. Crypto enters
  as elsewhere in tier 1, as a reduction: a precommit attributed to an honest voter that did not cast it
  is a forgery. That reduction is not proved here (votes and their signing key are not modelled; GP
  does not name the key).
* **The block order** `le` (GRANDPA's block tree) is a parameter, asked only to be transitive.

### What it does not prove

* **Nothing probabilistic.** $\mathbf{U} = \top$ in a view does not mean the block's reports are valid:
  with A8 (`audited_of_empty_tranche`) it can hold with no judgment at all. The value lies in
  composing with tier 2: that is `finality_bad_report_le` (section "Finality composed with audit
  soundness" below), which bounds by $K\varepsilon_0(C)^{|H|}$ the probability that a valid commit
  finalizes a block with an unfinalized ancestor carrying a bad report, over $K$ (block, bad report)
  occurrences fixed before the draws. The union bound there is over the $K$ occurrences, not over $\mathrm{chain}(B)$, which may be
  chosen after the draws, and it carries both honesty assumptions.
* **Blocks a voter's view already counts as finalized** are not covered: the view's `finalized` is
  unconstrained (a view that counts everything finalized meets the discipline for free), and
  relating it to earlier commits (an induction over finality) is not proved.
* **No safety or liveness of GRANDPA**, and nothing about conflicting finalized blocks.
* **Views disagree.** The result is per view and at the time of each vote. §17.1: "there may not be
  consensus at the time that the block gets finalized". A finalized block that a view later judges
  unaudited or disregarded is outside it (GP v0.8.1 gives no rule for that case).

## Tier 2: audit soundness (`proofs/AuditProofs/`)

Tier 2 (Adam, 2026-12-22) states **probabilistic** claims about the paper's protocols. They live
in the proofs-only Lake package `proofs/` (Mathlib allowed; nothing in the model imports it), in
the library `AuditProofs`, namespace `JAM.Auditing.Proofs`. Axioms: propext, Classical.choice and
Quot.sound only (`proofs/CheckAxioms.lean`).

GP v0.8.1 §17 gives no probability bound itself: it defers to ELVES ("For a full security analysis
of the mechanism, see this work"; Burdges et al., ePrint 2024/961, version of 2024-06-14, read
for this section). The bounds below are for the paper's own mechanism: tranche 0 under synchrony,
and the later tranches under ELVES's adaptive crash corruptions (the last subsection).

| Theorem | GP v0.8.1 | What it proves |
|---|---|---|
| `no_honest_tranche0_of_audited` | §17.3 ($U$) | Deterministic. If a view counts a bad report $w$ as audited, no honest validator selected $w$ in tranche 0, under **H1** (honest tranche-0 auditors are in $A_0(w)$), **H2** (synchrony: from tranche 1 on, their negative judgments are in $J_\bot(w)$), **H3** (no honest validator is in $J_\top(w)$) and at most a third of the validators outside the honest set. |
| `missCount_le` | App. F (eq. `suffle`) | Counting, no probability. Of the $M^n$ sequences $\mathbf{r} \in [0,M)^n$, at most $M^{n-k}\prod_{j<k}(M - \lfloor M/(n-j)\rfloor)$ leave a given element of $\mathbf{s}$ out of the first $k$ items of $\mathcal{F}(\mathbf{s}, \mathbf{r})$. |
| `prob_no_honest_tranche0_le` | §17.3 eq. `initialaudit` | **Idealised.** With each validator's shuffle numbers uniform and independent, every honest validator misses $w$ at its core with probability at most $\varepsilon_0(C)^{\lvert H\rvert}$, where $\varepsilon_0(C) = \prod_{j<\min(10,C)}(1 - \lfloor 2^{32}/(C-j)\rfloor/2^{32})$, about $1 - 10/C$. |
| `audit_escape_tranche0` | §17.3 | **Idealised, H1–H3, honest supermajority.** The probability that a view (which may depend on the draws in any way) counts a bad report as audited is at most $\varepsilon_0(C)^{\lvert H\rvert}$. |
| `audit_escape_tranche0_full` | §17.3 | The full chain (1023 validators, 341 cores, so at least 682 honest): at most $0.9707^{682} < 2^{-29}$, about $1.5 \cdot 10^{-9}$ (`eps0_341_le`). |
| `audit_escape_tranche0_upto`, `audit_escape_tranche0_upto_full` | §17.3 | **Stronger: audited at some tranche up to $T$.** The same bounds for the union over $t \le T$ of "the view of tranche $t$ counts $w$ as audited at $t$", with one view per tranche (each may depend on the draws in any way), each under H1–H3 at its own tranche. No union-bound loss: every such event implies that no honest validator selected $w$ in tranche 0. |
| `eps0_two` | §17.3 | The tiny chain (2 cores): tranche 0 takes every core, so $\varepsilon_0 = 0$. |

### The assumptions, by kind

* **Idealisation (heuristic).** The selection is $\mathcal{F}(\mathbf{q}, \mathcal{Q}_C(\mathcal{Y}(s_0)))_{\ldots+10}$.
  The theorem replaces $\mathcal{Q}_C(\mathcal{Y}(s_0))$ by uniform 32-bit numbers, independent across
  validators and drawn after the adversary fixed the report (`tranche0_eq_seq` shows nothing else
  changes). That holds if the honest validators' VRF outputs are independent and uniform (an *ideal
  VRF*) and Blake2b in $\mathcal{Q}$ is a *random oracle*. It is not a hardness assumption. ELVES
  makes the same idealisation: its committee election is an ideal functionality
  $\mathcal{F}_{\text{ce}}^p$ "realized in a standard way assuming a trusted PKI for a verifiable
  random function (VRF)" (ELVES §6.1, p. 11).
* **Honest supermajority**: at most a third of the validators are outside $H$.
* **Synchrony (H2), a network assumption.** It is neither cryptographic hardness nor honest
  majority (Adam, 2026-12-22: allowed as a named, flagged hypothesis). It corresponds to ELVES's
  diffusion functionality $\mathcal{F}_{\text{flood}}$, which delivers honest parties' messages to
  all honest parties within a known delay $\Delta$ (ELVES §4.1, p. 8), taken with $\Delta$ below one
  tranche (8 s). It is also a **timing assumption on the auditor**: an honest auditor that
  selects $w$ in tranche 0 fetches the report's chunks, reconstructs it, re-executes it and
  delivers its judgment within that one 8 s tranche. A slower auditor breaks H2 just as a crash
  does.
* **Classical hardness of Ed25519 forgery**, for H3 only, through tier 1's reduction: an honest
  validator never signs a positive judgment on a bad report, so one attributed to it is a forgery.

### What it does not prove

* **A weaker adversary than ELVES's.** ELVES allows up to $\alpha$ static active corruptions plus
  $\beta$ fully adaptive *crash* corruptions, $\alpha + \beta \le \gamma < 1/3$ (ELVES §4, §2). In
  its soundness proof an honest auditor "will make the announce and become crash corrupted
  immediately" (§6.3.3, pp. 13–14), and the later tranches defeat that. H2 assumes such crashes
  away: an honest auditor that announces and is then crashed breaks H2. The later tranches against
  ELVES's crash adversary are the next subsection.
* **The bound is not negligible.** $2^{-29}$ for the full chain is the probability for one bad
  report. ELVES too accepts a non-negligible $\varepsilon$ (about 1/20001) against a *rational*
  adversary that is slashed when caught, and sizes committees for $\varepsilon = 2^{-60}$ at 1/3
  corruption with an expected committee of at most 466, using later tranches (ELVES p. 3, Fig. 1; the 1/20001 is derived in §9, p. 20, from Corollary 1 of §8).
* **Selection differs from ELVES.** ELVES elects each validator independently with probability $p$
  (Bernoulli). GP's tranche 0 gives each validator the first 10 cores of a shuffle, so its
  auditors per core are not independent within one validator's draw; the bound here is for GP's
  mechanism.
* **Zero auditors is part of $\varepsilon$, not a separate flaw.** $U(w)$ holds when $A_0(w) = \emptyset$, so a
  report no one selects in tranche 0 is audited at once. ELVES behaves the same way: $\Pi_{\text{Appr}}$
  (p. 12, Main Procedure line 9) outputs 1 when "all parties in $S^i_{r,k}$ or $(1-\gamma)n$ parties
  approved", vacuous for an empty $S^i_{r,k}$, and its Lemma 3 (p. 14) counts that case in
  $\Pr[\text{attack}] \le E[q^Y] = e^{-\tau(1-q)}$ with $Y \sim \text{Pois}(\tau)$. The event bounded
  here is exactly that no honest validator selects the report.
* **Safrole** ticket anonymity is the last section, "Tier 2: Safrole ticket anonymity".

### Later tranches under adaptive crashes (`LaterTranches.lean`)

Adam approved this line of work on 2026-12-22. It drops H2 and lets the adversary crash honest
validators adaptively, as ELVES does, and covers GP's own later-tranche rule (eq.
`latertranches`). A validator audits $w$ in tranche $n \ge 1$ when
$|\kappa| \cdot \mathcal{E}_2^{-1}(\mathcal{Y}(s_n(w))_{0\ldots+2}) < 65536 \cdot \mathsf{F} \cdot m$, with
$m = |A_{n-1}(w) \setminus J_\top(w)|$ the no-shows of the tranche before and $\mathsf{F} = 2$.

ELVES was read for this section in its 2024-06-14 version (ePrint 2024/961, the PDF Adam supplied):
§4 and §4.1 (p. 8), §6.1–§6.3.3 (pp. 11–14, Lemma 3), §9 (p. 20).

| Theorem | GP v0.8.1 | What it proves |
|---|---|---|
| `laterSelected_eq_num` | eq. `latertranches` | `laterSelected` is `laterSelectedNum` at $\mathcal{E}_2^{-1}(\mathcal{Y}(s_n(w))_{0\ldots+2})$, so the idealisation changes only where the number comes from. |
| `chain_subset_ann`, `escape_of_audited` | §17.3 ($U$, $a_n$) | Deterministic. `chain n` is a set of honest validators that certainly announce in tranche $n$, defined from the draws and the crash sets alone. If a view counts a bad report as audited at tranche $T$, then the chain is empty at $T$ and each earlier chain lies in the crash set, so fits in the budget $\beta$. |
| `sum_F_succ_le`, `sum_F_zero_le` | eqs. `initialaudit`, `latertranches` | The branching bound. Given everything before tranche $n + 1$, a chain of $k$ honest announcers ($1 \le k \le \beta$) is followed by an empty tranche with generating function at most $(1 - p_k(1-x))^{\lvert H\rvert - \beta} \le x^k$. Tranche 0 contributes $(\varepsilon_0 + (1-\varepsilon_0)x)^{\lvert H\rvert - \beta}$. |
| `audit_escape_adaptive` | §17.3 | **Idealised, adaptive crashes.** The probability that a view counts a bad report as audited is at most $(\varepsilon_0(C) + (1 - \varepsilon_0(C))\,x)^{\lvert H\rvert - \beta}$, for any $x \in [0,1]$ with $(1 - p_k(1 - x))^{\lvert H\rvert - \beta} \le x^k$ for $1 \le k \le \beta$, where $p_k$ (`pLater`) is the exact probability that one validator is drawn with $k$ no-shows. |
| `pLater_ge`, `hx_of_linear` | eq. `latertranches` | $p_k \ge 2k/\lvert\kappa\rvert$ when $2k \le \lvert\kappa\rvert$ (the quantisation rounds up), so the condition on $x$ follows from $(1 - 2(1-x)/\lvert\kappa\rvert)^{\lvert H\rvert - \beta} \le x$ (Bernoulli's inequality). |
| `audit_escape_adaptive_full` | §17.3 | The full chain (1023 validators, 341 cores, $\alpha + \beta \le 341$), with $x = 11/20$: at most $(0.9707 + 0.0293 \cdot 0.55)^{682} \approx 1.17 \cdot 10^{-4} < 2^{-13}$ ($1.16 \cdot 10^{-4}$ with the exact $\varepsilon_0$). |
| `escape_of_audited_le`, `prob_escape_le`, `audit_escape_adaptive_upto`, `audit_escape_adaptive_upto_full` | §17.3 | **Stronger: audited at some tranche up to $T$.** The same bounds for the union over $t \le T$ of "the view of tranche $t$ counts $w$ as audited at $t$", with one view per tranche, each under `hV1`–`hV3` up to its own $t$. No union-bound loss: audited at any $t \le T$ implies the same chain escape at $T$ (`escape_of_audited_le`: the chain is empty from $t$ on), and `prob_escape_le` bounds that event. |

With $\beta = 0$ the condition on $x$ is vacuous, $x = 0$ is allowed, and the bound is
$\varepsilon_0(C)^{\lvert H\rvert}$, the tranche-0 bound. This does not drop H2: with no crashes,
`hV2` at $n = 0$ (every honest tranche-0 auditor's negative judgment is in $J_\bot(w)$ from
tranche 1 on) is H2.

#### The assumptions, by kind

* **Idealisation (heuristic).** As for tranche 0, and also for the later draws: the numbers
  $\mathcal{E}_2^{-1}(\mathcal{Y}(s_n(w))_{0\ldots+2})$ are uniform on $[0, 65536)$ and independent
  across validators and tranches and of the tranche-0 draws, all drawn after the report is fixed.
  This holds for an ideal VRF. ELVES's committee election $\mathcal{F}_{\text{ce}}^p$ likewise "flips a
  fresh $p$-biased bit" for each party and tranche (§6.1, p. 11).
* **Honest supermajority.** $H$ is the validators not statically corrupted, $\alpha = V - \lvert H\rvert$;
  at most $\beta$ of $H$ are crashed, and $3(\alpha + \beta) \le V$ (`hmal`): ELVES's
  $\alpha + \beta \le \gamma$, with $\gamma = 1/3$ allowed.
* **The crash adversary.** `crashed n` (the honest validators crashed before they would announce in
  tranche $n$) only grows (`hmono`), has at most $\beta$ members (`hbudget`) and may depend on every
  draw before tranche $n$ (`hpred`): all tranche-0 draws, and the later draws of earlier tranches,
  which is more than announcements reveal. So the adversary may crash an auditor right after it
  announces, the attack of ELVES §6.3.3. It never sees an honest validator's draw before that
  validator announces: ELVES §4 (p. 8), "The adversary does not have access to the internal state of
  crashed parties". The views and the announcer sets may depend on all draws, future ones included.
* **Network and timing (replaces H1 and H2).**
  * `hA0`/`hAn` (protocol and delivery). A non-crashed honest validator announces in tranche 0 if
    its shuffle selects $w$, and in tranche $n \ge 1$ if its number selects it with as many no-shows
    as there were honest announcers of tranche $n - 1$. This follows from three things: it follows
    eq. `latertranches` (with or without the prose escalation on negative judgments, which only adds
    audits); every honest announcement reaches it within one tranche, even when the sender crashes
    right after; and no honest validator is in its $J_\top(w)$. Delivery despite a later crash is
    ELVES's $\mathcal{F}_{\text{flood}}$, property 1 (§4.1): a message input by a party honest at time
    $\tau$ reaches every party honest by $\tau + \Delta$.
  * `hV1` (as H1): honest announcements of every tranche up to the current one are in the view's
    $A_n(w)$.
  * `hV2` (replaces H2): an honest auditor *not crashed* by the next tranche has its negative
    judgment in $J_\bot(w)$ from that tranche on. Crashed auditors are exempt, and each costs the
    adversary one unit of $\beta$. Like H2, this assumes that the auditor fetches, reconstructs
    and re-executes the report, and its judgment is delivered, within one 8 s tranche.
* **Classical hardness of Ed25519 forgery** (`hV3`, as H3).

#### The bound against ELVES Lemma 3

ELVES Lemma 3 (pp. 13–14) states that the soundness failure probability is at most $\varepsilon$ if
$(1-\gamma)s_\delta > 1$ and $s_0 \ge F \ln(1/\varepsilon)$, with
$F = s_\delta / \ln\!\big({-(1-\gamma)s_\delta} / W_0[-(1-\gamma)s_\delta e^{-(1-\gamma)s_\delta}]\big)$.
Its proof bounds the attack by $E[q^Y] = e^{-\tau(1-q)} = q^{s_0/s_\delta}$, where $q = e^{-\lambda(1-q)}$,
$\lambda = (1-\gamma)s_\delta$, and the tranche sizes are modelled as Poisson. `audit_escape_adaptive`
is the exact, finite counterpart for GP's rule, without the Poisson approximation: $x$ plays the
role of $q$.

How GP's mechanism differs from ELVES's (ELVES §6.2, $\Pi_{\text{Appr}}$, p. 12):

* Tranche 0: ELVES elects each validator with probability $s_0/n$; GP gives each validator the first
  10 cores of a shuffle (already noted above).
* Later tranches: in ELVES each no-show activates a whole new tranche, with an independent
  Bernoulli($s_\delta/n$) election per validator per tranche (line 12, "total = total +
  $\lvert S \setminus V\rvert$"). GP draws once per tranche with probability
  $\lceil 2^{17} m / \lvert\kappa\rvert\rceil / 2^{16}$ for $m$ no-shows, capped at 1. That is at least
  $2m/\lvert\kappa\rvert$ (`pLater_ge`), so $s_\delta = \mathsf{F} = 2$ per no-show, at least as
  aggressive.
* Approval: ELVES outputs 1 when all of $S^i_{r,k}$ or $(1-\gamma)n$ parties approved (line 9); GP's
  $U$ has the same two clauses.

**The numbers.** For the full chain, $\lambda = (2/3) \cdot 2 = 4/3$ and the fixed point
$x^* \approx 0.5456$ gives about $1.06 \cdot 10^{-4}$. The theorem's $x = 11/20$ gives
$(0.9707 + 0.0293 \cdot 0.55)^{682} \approx 1.17 \cdot 10^{-4}$ ($1.16 \cdot 10^{-4}$ with the exact
$\varepsilon_0(341) \approx 0.97067$). GP's expected tranche-0 committee is
$s_0 \approx 1023 \cdot (1 - \varepsilon_0) \approx 30$, and Lemma 3 with $s_\delta = 2$,
$\gamma = 1/3$ gives $q^{s_0/s_\delta} \approx 1.1 \cdot 10^{-4}$, the same.

**The bound is not tight.** The attack of ELVES §6.3.3 within the theorem's budget
($\alpha + \beta \le 341$, `hmal`) crashes every honest auditor as it announces until the budget
runs out; once an honest announcer is left uncrashed, its negative judgment arrives (`hV2`) and the
attack fails. Each crash spends a unit that could have been a static corruption, so more crashes
leave more honest validators drawing. Its escape probability, computed exactly over
$\alpha + \beta = 341$ by `scripts/escape_exact.py` (not part of the proofs; a Monte Carlo run of
3·10⁷ trials, `--mc 30000000`, gives $1.70 \cdot 10^{-5} \pm 0.08 \cdot 10^{-5}$ at $\beta = 36$), peaks at about $1.7 \cdot 10^{-5}$ near $\beta = 36$ (between
$1.65 \cdot 10^{-5}$ and $1.73 \cdot 10^{-5}$ for $30 \le \beta \le 40$), and falls for fewer static
corruptions. The security-claims review (`docs/audits/2026-12-22-security-claims-review.md`,
`scripts/audit_escape_sim.py`) found the same independently. The bound is about 7 times higher. It is
close to the escape probability of the same attack with 682 validators drawing in every tranche
and no limit on crashes ($9.5 \cdot 10^{-5}$ exactly), and does not use that the budget ends long
chains and that every crash is a static corruption forgone. An earlier figure here,
$9.6 \cdot 10^{-5}$ from a simulation of that variant, was presented as the attack within the
budget; `hmal` forbids it. No better attack within the model is known, but the model does not prove
this one optimal.

ELVES's own choice for a rational adversary is $\varepsilon = 1/20001 \approx 5.0 \cdot 10^{-5}$ (§9,
p. 20: collateral $\nu = 0.05$ and $n \le 1000$ through Corollary 1 of §8). Lemma 3 at $\gamma = 1/3$
guarantees it when $s_0 \ge F \ln 20001$, and $F$ depends on $s_\delta$:

* ELVES's own instantiation for this $\varepsilon$ takes $s_\delta = 2.0794$ (§9, Table 1, checked
  against the PDF by the security-claims review). Then $\lambda = \ln 4$, $q = 1/2$, $F = 3.0$, and
  Lemma 3 needs $s_0 \ge 29.7$. GP's $s_0 = 1023 \cdot (1 - \varepsilon_0) \approx 30.0$ meets it.
* GP's own rate is lower: $p_1 = 129/65536$, so $s_\delta = 1023 \cdot 129/65536 \approx 2.014$. There
  Lemma 3 needs $s_0 \ge 32.1$ (and $32.7$ at $s_\delta = 2$, $F \approx 3.30$), which GP's 30 does not
  meet.

So Lemma 3 is a sufficient condition that GP meets at ELVES's instantiation but not at its own
rate, and neither Lemma 3 nor `audit_escape_adaptive_full` ($1.16 \cdot 10^{-4}$) shows that GP
reaches $1/20001$. Neither is evidence of tightness: Lemma 3's proof ignores the crash budget (it
keeps the honest fraction above $1 - \gamma$, and §6.3.3 lets the adversary win whenever the total
number of assignments is finite). GP is not shown to fall short: the attack above stays at about
$1.7 \cdot 10^{-5}$, below $1/20001$. Whether $10^{-5}$ to $10^{-4}$ per bad report is acceptable
depends on the slashing economics, which GP does not state. The figures are printed by
`python3 -I scripts/escape_exact.py`.

This is note v0.8.1-A86: an internal note, not an upstream finding (Adam, 2026-12-22, who withdrew
it from `docs/upstream-candidates.md`; the number is kept there so others need not renumber).

#### What it does not prove

* **Crashes within a tranche** (deferred, Adam, 2026-12-22). `hpred` fixes the tranche-$n$ crash
  set at the tranche boundary. ELVES's adversary may also crash a validator inside tranche $n$
  after seeing *other* validators' tranche-$n$ announcements. A martingale argument suggests the
  same bound holds: each announcement is a fresh Bernoulli trial, and the budget keeps at least
  $\lvert H\rvert - \beta$ validators drawing. It is not formalised; formalising it means modelling
  the order within a tranche.
* **Message omission.** An announcement already sent is assumed delivered, even if the sender
  crashes (`hA0`, `hAn`, `hV1`). An adversary that suppresses it, or delivers it to some validators
  only, is not covered.
* **Adaptive Byzantine corruption.** Only crashes are adaptive; $\alpha$ is static, as in ELVES.
* **The current tranche's announcements.** As with H1, `hV1` assumes them in the view; a view taken
  before they arrive sees $A_n(w) = \emptyset$ (reading 1 of `JAM/Auditing.lean`).
* **The bound is not negligible**, and is per bad report: no union bound over reports or blocks.
* **Safrole**: the section after next. The next composes tranche 0 with finality.

## Finality composed with audit soundness (`proofs/AuditProofs/Finality.lean`)

Adam approved this composition (tier 1's `finality_honest_audit` with tier 2's tranche-0 bound).
It follows the direct route: for the honest voter of the commit that tier 1 provides,
`no_honest_tranche0_of_audited` turns "the ancestor is audited in its view" into "no honest
validator selected the report in tranche 0", and `prob_no_honest_tranche0_le` bounds that event.
No view needs to be chosen as a function of the draws, so no fallback view is needed in the proof;
`fallbackView` only shows that H1–H3 can hold.

| Theorem | GP v0.8.1 | What it proves |
|---|---|---|
| `finality_bad_report_le` | §17.3, §19 | **Idealised; H1–H3 for every honest voter's view; both honesty assumptions.** The adversary fixes, before the tranche-0 draws, $K$ entries, each one block's availability of a bad report (entry $k$: report $w_k$ at a core of the availability set $\mathbf{q}_k$ of the block in slot $\sigma(k)$). The probability that some block $B$ has a commit whose honest precommits meet the voting discipline, with an ancestor $a \le B$ that matches an entry $k$ (slot $\sigma(k)$, availability set $\mathbf{q}_k$, carries $w_k$) and that no honest voter of the commit counts as finalized at its vote, is at most $K \cdot \varepsilon_0(C)^{\lvert H\rvert}$. |
| `finality_bad_report_le_full` | §17.3, §19 | The full chain (1023 validators, 341 cores, at most 341 outside $H$): at most $K \cdot 2^{-29}$. |
| `fallbackView_H123` | §17.3 | Non-vacuity: H1–H3 hold for every draw in the view whose $A_0(w_k)$ and $J_\bot(w_k)$ are the honest tranche-0 selectors of $w_k$ and whose $J_\top$ is empty. |
| `uniformOfFinset_eval` | — | The uniform distribution on a product has uniform marginals (each slot's draws are uniform). |

**Fixed before the draws:** $V$, $C$, the honest validators $H$, and the $K$ entries: each is one
block's availability of a bad report, with its core, the block's availability set and its slot.
These are all the (block, bad report) occurrences the adversary makes available. **$K$ counts
availability occurrences, not distinct reports:** a report made available in $n$ blocks (forks,
equivocations) takes $n$ entries, each judged against its own block's draws.
**May depend on the draws, in any way:** the block order, the voter set and which voters are honest,
$f$ and the threshold, $B$, the commit and the ancestor, each voter's view at its vote (finalized
blocks, the report-level view $A_n$, $J_\top$, $J_\bot$ of each block, and its tranche), which reports
each block makes available, and each block's slot and availability set (`slotOf`, `availOf`). A
voter's $\mathbf{U}$ for a block is GP's (§17.3, `blockAudited`): every report the block makes
available is audited in that voter's view of that block (`paperView`). The report-level view is
per block because announcements and judgments are made in a block's context.

### The hypotheses

* **The idealisation** of tier 2, per block: each slot's tranche-0 shuffle numbers are uniform for
  each validator (ideal VRF, Blake2b as a random oracle). Only each slot's marginal is used, so slots
  need not be independent; reports in the same block share its draws.
* **Two honesty assumptions, both stated.** Among the validators, $3(\mathsf{V} - \lvert H\rvert) \le
  \mathsf{V}$ (tier 2, `hmal`). Among the voters, at most $f$ are not honest, with $2f+1 \le$
  threshold (tier 1, `hbad`, `hth`). The voter set is not assumed to be the validator set: H1–H3 are
  about the validators' messages in a view, whoever holds it.
* **H1–H3 for the view of every honest voter at every precommit**, for every block matching one of
  the $K$ entries (in that block's view, against that block's draws)
  (H2 is the synchrony assumption of tier 2, which excludes ELVES's adaptive crashes; H3 rests on
  tier 1's Ed25519 reduction). They are stated for every precommit whose voter is honest, because
  the commit is chosen after the draws.
* **The block order is transitive** (tier 1, `htrans`).
* **The voting discipline is part of the event**, not a hypothesis: the bound covers commits whose
  honest precommits meet it.
* **Signatures are abstracted**, as in tier 1.

### What it does not prove

* **Blocks already counted finalized are not covered.** The event asks that no honest voter of the
  commit count the ancestor as finalized in its view; a view's `finalized` is unconstrained, and
  relating it to earlier commits (an induction over finality) is not proved.
* **(Block, bad report) occurrences outside the fixed list** are not covered, in particular reports
  the adversary chooses after seeing some draws (e.g. a later block's reports chosen after an
  earlier block's announcements). The union bound is over the $K$ fixed occurrences, not over $\mathrm{chain}(B)$:
  $\mathrm{chain}(B)$ may be chosen after the draws, and a union over it would be a union over a
  random set.
* **Only tranche 0 under synchrony.** The later tranches against adaptive crashes
  (`audit_escape_adaptive`) are not composed here.
* **No GRANDPA safety**, and nothing about conflicting finalized blocks.

## Tier 2: Safrole ticket anonymity (`proofs/SafroleProofs/`)

GP v0.8.1 §6 claims that "the identity of the key-holder of any future timeslot will have a very
high degree of anonymity" (`safrole.tex` l. 8), each ticket being "an anonymous claim to a
timeslot" (l. 12). The library `SafroleProofs` (namespace `JAM.Safrole.Proofs`, statements
approved by Adam on 2026-12-22) states this as a game, in VCVio's oracle computations, and reduces
it to a property of the Ring VRF. Axioms: propext, Classical.choice and Quot.sound only
(`proofs/CheckAxioms.lean`).

| Theorem | GP v0.8.1 | What it proves |
|---|---|---|
| `ticketAnonymity` | §6.7, App. G | Under the hypothesis that the Ring VRF has pair anonymity at most ε against the named `reduction A`, a ticket-anonymity adversary `A` wins with advantage at most ε. |
| `ticketAnonAdvantage_eq`, `ticketAnon_le_pairAnon` | §6.7 | The reduction is tight: the Safrole experiment *is* the pair-anonymity experiment of `reduction A` (`ticketAnonExp_eq`). Its cost: `reduction A` makes exactly one VRF oracle query for each of `A`'s Safrole queries (translated by `SafroleQuery.toVrf`) and the same coin queries, and adds only that translation and the wrapping of the two challenge proofs to `A`'s running time. |
| `contextSeparation` | §6.4, §6.7, §17.3 | The contexts of tickets and ticket seals ($\mathsf{X}_T \frown \eta \mathbin{+\!\!+} e$), fallback seals ($\mathsf{X}_F \frown \eta$), entropy signatures ($\mathsf{X}_E \frown y$) and audit signatures ($\mathsf{X}_U \frown x$) are pairwise distinct, and the ticket context determines $(\eta, e)$ for $e < 256$ (every real $e$ is, `safrole_attempt_fits`). `initialContext_audit` and `laterContext_audit` show that the contexts of $s_0$ and $s_n(w)$ are audit contexts. |

**The game** (`ticketAnonExp`). The adversary sees the honest validators' Bandersnatch keys and may
ask any of them for tickets-extrinsic entries (eq. `ticketsextrinsic`), ticket seals (eq.
`ticketconditiontrue`), fallback seals (eq. `ticketconditionfalse`), entropy signatures (eq.
`vrfsigcheck`) and audit signatures (§17.3: $s_0$, eq. `initialaudit`, and $s_n(w)$, eq.
`latertranches`, made under the same Bandersnatch key on contexts $\mathsf{X}_U \frown x$) on
entropy, entry indices, headers and audit contexts of its choice. It picks the ring $\gamma'_P$
(which may hold keys of its own), the entropy, an entry index $e$ and two honest validators
$i_0 \ne i_1$ in the ring, receives **both** validators' `TicketProof`s for $(\eta, e)$ in an order
set by a secret bit, and guesses the bit. It may not obtain $i_0$'s or $i_1$'s ticket or ticket
seal for that $(\eta, e)$: the seal is signed under the author's own key on the same context, so a
ticket's owner is public once it seals its slot, by design. In plain words: until its slot is
sealed, nobody can tell which of two honest validators in the ring owns a ticket.

### The assumption: Ring VRF pair anonymity, stronger than the cited paper proves

`pairAnonExp` is the primitive's game: the same, with Ring VRF proofs on any context, and a
signing oracle for the same keys. It is an **explicit hypothesis about the named reduction**, not
an axiom and not a statement over all adversaries. The prover side of the VRF is abstract
(`VrfSuite`); JamCrypto implements only verification.

It is **stronger than what the paper GP v0.8.1 App. G cites proves**: Burdges et al., "Ring
Verifiable Random Functions and Zero-Knowledge Continuations", ePrint 2023/002 (version of 19 Oct
2023; §§1–6 read for this, the appendices not).

* *What the paper proves.* Security is a UC functionality $\mathcal{F}_{rvrf}$ (§3, pp. 7–11).
  Anonymity is reduced to a single-challenge game, Definition 7 (p. 12): "D sends the query
  (challenge, ring, (sk₀, pk₀), (sk₁, pk₁), in, ad). … the challenger samples randomly b ∈ {0,1}
  and runs Gen_sign(ring, sk_b, pk_b, ad, in) → σ_b. It gives σ_b as a challenge to D." Lemma 1
  (p. 14) proves it for the paper's Gen_sign, and Theorems 1 and 4 (pp. 14, 22) show its two
  constructions realise $\mathcal{F}_{rvrf}$ in the random-oracle model, assuming DDH and
  zero-knowledge, knowledge-sound NIZKs.
* *The pair form is our inference.* In $\mathcal{F}_{rvrf}$ every honest (in, pkᵢ) gets an
  independent random anonymous key and evaluation (p. 8). Swapping the two challenge signatures
  then takes two Definition 7 hybrids, so pair advantage ≤ 2·ε_Def7 plus the UC distinguishing
  gap, for the paper's constructions. The paper does not state this.
* *Not backed by the paper* (upstream candidates v0.8.1-A87, v0.8.1-A88, both observations about the
  cited security argument, not bugs):
  - **Key reuse.** The same key makes Thin VRF signatures (seals, entropy, and the audit
    signatures $s_0$ and $s_n(w)$ of §17.3) and Ring VRF tickets.
    $\mathcal{F}_{rvrf}$ has only ring signatures; its "Anonymity" paragraph (p. 12) covers only
    the reveal by signing the same input for another ring ("this design choice is intentional").
    The hypothesis includes the signing oracle, which also answers the audit signatures: their
    contexts $\mathsf{X}_U \frown x$ first differ from the ticket context at octet 4
    (`contextSeparation`), so they are never the challenge's context.
  - **Deterministic blinding.** The VRF-AD spec Draft 35, which GP cites, derives the Pedersen
    blinding factor from the secret key and transcript (§4.1, step 2, and App. A.4); the paper's
    Gen_sign samples it fresh (Algorithm 1, line 3) and Lemma 1 uses the commitment's perfect
    hiding. Draft 35's App. A.4 itself carries a "Linkability warning": two proofs with the same
    key, input/output pairs and additional data have the same blinded key $\bar{Y}$, so an
    observer can link them. The game excludes that case (the adversary may not use $i_0$ or $i_1$
    on the challenge context).
  - **The ring proof.** Draft 35 uses the w3f KZG ring proof (§5; [VG24]), not the paper's NIZK
    or SpecialG; the paper does not show it zero-knowledge or knowledge sound.
* *Context.* Draft 37 of the spec (2026-11-30, after the GP v0.8.1 tag, so not followed) adds a
  §6 "Security Considerations": ring anonymity needs fresh random zero-knowledge rows (new), and
  it repeats the linkability of deterministic blinding that Draft 35's App. A.4 already states.
  Neither changes the model, which has no prover.

### What it does not prove

* **The owner once it seals.** The seal and $\mathbf{H}_A$ identify the author (eq.
  `ticketconditiontrue`); the game forbids that query. By design.
* **Fallback mode.** $F$ (eq. `fallbackkeysequence`) assigns public keys to slots: no anonymity, by
  design.
* **Network and timing side channels**, such as who first gossips or submits a ticket. GP v0.8.1
  specifies no ticket distribution (its `text/*.tex` at the v0.8.1 tag, searched for "anonym",
  "pseudonym" and "proxy": only `safrole.tex` ll. 8, 12, 14, the anonymity claims, and
  `notation.tex` ll. 167, 169, the Ring VRF's definition; none says how tickets travel). Implementation side channels likewise.
* **Adaptive corruption** of $i_0$ or $i_1$, and **more than one challenge pair** (a hybrid would
  give k·ε for k pairs). The statement is pairwise: it says nothing about the anonymity set
  shrinking as owners are revealed by sealing.
* **The primitive's security itself**, from DDH, the ring proof's zero-knowledge and a random-oracle
  hash to curve: the hypothesis above.
* **Completeness**: that honest tickets pass `bsRingVerify`.
