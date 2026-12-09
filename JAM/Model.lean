import JAM.BlockImport
import JamCrypto.Crypto
import JamCrypto.Ring

/-!
# The closed model: Υ with JamCrypto's GP v0.8.1 crypto fixed

`JAM.importBlockWith params c` (`JAM/BlockImport.lean`) is Υ (GP §4–§5) for any crypto `c`, the
parametric core that proofs are stated over. This module fixes `c`: `JAM.crypto srs` is the full
plain-Lean crypto of GP v0.8.1 (`JamCrypto`), and `JAM.importBlock srs` is Υ with it fixed: the
closed model, the function a conformance proof targets.

This is the only model module that imports `JamCrypto` (Adam, 2026-11-28); the paper-shaped
modules never do (see [`docs/jamcrypto.md`](https://github.com/ascrivener/jam-lean/blob/main/docs/jamcrypto.md)).

The spec readings `JAM.crypto` fixes:

* **GP version:** v0.8.1, the only version JamCrypto implements (its v0.8.0 path was removed on
  2026-12-01).
* **Ed25519** (GP §3.8.2): ZIP 215 rules (`JamCrypto.Ed25519.zip215`: any encoding of a curve
  point, $S < L$, the cofactored equation; a project decision).
* **Bandersnatch VRF signatures** $\bssignaturebase$ and their output $\mathcal{Y}$ (GP v0.8.1
  Appendix G): the Thin VRF of the VRF spec's Draft 35 (`JamCrypto.Bandersnatch.Thin`, GP #550).
* **Ring root** $\mathcal{O}$, **Ring VRF** $\bsringproofbase$ and its output $\mathcal{Y}$ (GP
  v0.8.1 Appendix G): Draft 35, over a ring domain `dom`: `cryptoFor srs dom` takes it as a
  parameter, and `crypto srs` fixes it at 2048 (`JamCrypto.Ring.domain081`), the full chain's. The
  paper does not fix the ring size: Appendix G (`bandersnatch.tex`, lines 13–20) defines
  $\mathcal{O}(\mathbf{k}) = \text{commit}(\mathbf{k})$ and defers commit and the ring proof to the VRF
  spec. The v0.8.1 test vectors size the ring by the chain's $V$: ring size 6 for tiny (domain 512)
  and 1023 for full (domain 2048) (jam-conformance/jam-test-vectors#117, `stf/safrole/README.md`,
  line 28); `JamCrypto.Ring.domainSize V` gives the domain. See `docs/jamcrypto.md`, "Ring domain".
* **BLS signatures** $\blssignature{k}{m}$ (GP v0.8.1 §3.8.2), read only by the Beefy commitment of
  §18 (`JAM.beefyCommitmentValid`), never by a transition: ePrint 2022/1611's double public key
  and pairing verification, in the conventions of w3f-bls 0.3.4 (`JamCrypto.Bls.verify`; readings
  v0.8.1-A73 to A76 of `docs/upstream-candidates.md`, among them that a key's proof of possession
  is assumed).
* **Reading of Draft 35:** `JamCrypto.Reading.vectors`, the reading its own test vectors check,
  where the draft's prose and vectors disagree ($Z_{\text{pad}}$ and the ring transcript label; see
  `JamCrypto.Reading` and `docs/jamcrypto.md`). This is an assumption: the published vectors and
  the fuzzer's blocks follow it. It is not JamCrypto's default reading (`Reading.prose`, which no
  published vector follows).

Every field of `crypto srs` is computed by JamCrypto: `JamCrypto.withSignatures` (v0.8.1) sets
`edVerify`, `bsVerify`, `bsOut` and `blsVerify`, and `JamCrypto.Ring.crypto` (v0.8.1) sets `bsRingRoot`,
`bsRingVerify` and `bsRingOut`. The base record `cryptoBase` only fills the structure; none of its
fields survives (`crypto_eq_compose` shows the result does not depend on the base).
-/

namespace JAM

/-- A placeholder `Crypto` to build `crypto` on: rejects every signature. Every field is
    overridden in `crypto`. -/
def cryptoBase : Crypto := { edVerify := fun _ _ _ => false }

/-- `crypto srs` with the ring domain `dom` in place of 2048: the same GP v0.8.1 primitives and
    Draft 35 reading, for a chain whose ring is sized differently. The paper does not fix the ring
    size (Appendix G defers commit to the VRF spec); the v0.8.1 test vectors size it by the chain's
    $V$ (jam-conformance/jam-test-vectors#117, `stf/safrole/README.md`, line 28: ring size 6 for tiny,
    1023 for full), so a tiny-chain run takes `dom = JamCrypto.Ring.domainSize 6 = 512` and the full
    chain `JamCrypto.Ring.domainSize 1023 = 2048`, which is `crypto srs` (`crypto_eq_cryptoFor`). -/
def cryptoFor (srs : JamCrypto.Ring.Srs) (dom : Nat) : Crypto :=
  JamCrypto.withSignatures
    (JamCrypto.Ring.crypto srs 0 cryptoBase (dom081 := dom) (rd := .vectors))
    JamCrypto.Ed25519.zip215 (rd := .vectors)

/-- The cryptographic primitives of GP v0.8.1, all in plain Lean (`JamCrypto`): Ed25519 under
    ZIP 215, the Bandersnatch Thin VRF, and the Draft 35 ring root and Ring VRF (GP #550, Appendix
    G), in the reading of Draft 35's test vectors (`JamCrypto.Reading.vectors`), and BLS
    verification for the Beefy commitment (§3.8.2, §18; `JamCrypto.Bls.verify`). See the module note
    for the readings fixed.

    `srs` is the KZG structured reference string of the Bandersnatch ring VRF: the fixed public
    SRS from the Zcash BLS12-381 powers-of-τ ceremony, published with the VRF specification
    (`assets/srs/zcash-srs-2-11-uncompressed.bin` of davxy/bandersnatch-vrf-spec) and checked in,
    byte-identical, as `JamCryptoTest/data/bls12-381-srs-2-11-uncompressed-zcash.bin` (sha256 in
    `JamCryptoTest/data/README.md` and `docs/jamcrypto.md`; load it with
    `JamCrypto.Ring.Srs.load`; `JamCrypto.Ring.withSelectors` only adds a cache). It is public
    data, not a choice: a conformance statement fixes it to that SRS. -/
def crypto (srs : JamCrypto.Ring.Srs) : Crypto :=
  cryptoFor srs JamCrypto.Ring.domain081

/-- `crypto srs` is `cryptoFor srs` at the domain 2048 (`JamCrypto.Ring.domain081`). -/
theorem crypto_eq_cryptoFor (srs : JamCrypto.Ring.Srs) :
    crypto srs = cryptoFor srs JamCrypto.Ring.domain081 := rfl

/-- `cryptoFor srs dom` is the composition `withSignatures (Ring.crypto srs V c)` on the v0.8.1 path
    with the `vectors` reading and the ring domain `dom`, for any validator count `V` and any base
    `c`: the v0.8.1 ring root reads only `dom`, and every field of `c` is overridden. -/
theorem cryptoFor_eq_compose (srs : JamCrypto.Ring.Srs) (dom validators : Nat) (c : Crypto) :
    JamCrypto.withSignatures
      (JamCrypto.Ring.crypto srs validators c (dom081 := dom) (rd := .vectors))
      JamCrypto.Ed25519.zip215 (rd := .vectors) = cryptoFor srs dom := rfl

/-- `crypto srs` is the composition `withSignatures (Ring.crypto srs V c)` on the v0.8.1 path with
    the `vectors` reading, for any validator count `V` and any base `c`: the v0.8.1 ring domain
    does not depend on `V`, and every field of `c` is overridden. -/
theorem crypto_eq_compose (srs : JamCrypto.Ring.Srs) (validators : Nat) (c : Crypto) :
    JamCrypto.withSignatures
      (JamCrypto.Ring.crypto srs validators c (rd := .vectors))
      JamCrypto.Ed25519.zip215 (rd := .vectors) = crypto srs := rfl

/-- The ring VRF's domain for a chain with the parameters `p`: `JamCrypto.Ring.domainSize V`, the
    ring sized by the chain's genesis validator count $\mathsf{V} = 3\mathsf{C}$. The crypto of a run
    of that chain is `cryptoFor srs (ringDomainOf p)`.

    This is a reading (v0.8.1-A5 of `docs/upstream-candidates.md`): the paper does not fix the ring
    size. GP v0.8.1 Appendix G (`bandersnatch.tex`, lines 13–20) defines
    $\mathcal{O}(\mathbf{k}) = \text{commit}(\mathbf{k})$ and the Ring VRF by reference to the VRF
    spec (`hosseini2024bandersnatch`, Draft 35) and ePrint 2023/002, and neither the appendix nor
    §6 (where $\gamma_Z$ is set) names a ring size or domain; Draft 35 §5 fixes the domain at 2048.
    The v0.8.1 test vectors size the ring by $\mathsf{V}$ (jam-conformance/jam-test-vectors#117,
    `stf/safrole/README.md`, line 28: ring size 6 for tiny, 1023 for full), which this follows; for
    the fuzz chain (51 validators, jam-fuzzing PR 237, `1b85472`) the same rule is our reading. Values: 512
    for `Params.tiny` and `Params.fuzz`, 2048 (`JamCrypto.Ring.domain081`) for `Params.full`, where
    the crypto is `crypto srs` (`cryptoFor_full`). -/
def ringDomainOf (p : Params) : Nat := JamCrypto.Ring.domainSize (3 * p.coreCount)

/-- The tiny chain's ring domain: 512 (ring size 6). -/
theorem ringDomainOf_tiny : ringDomainOf Params.tiny = 512 := by decide +kernel

/-- The fuzz chain's ring domain: 512 (ring size 51). -/
theorem ringDomainOf_fuzz : ringDomainOf Params.fuzz = 512 := by decide +kernel

/-- The full chain's ring domain: 2048 (ring size 1023), `JamCrypto.Ring.domain081`. -/
theorem ringDomainOf_full : ringDomainOf Params.full = JamCrypto.Ring.domain081 := by
  decide +kernel

/-- On the full chain, the crypto at the chain's ring domain is `crypto srs`. -/
theorem cryptoFor_full (srs : JamCrypto.Ring.Srs) :
    cryptoFor srs (ringDomainOf Params.full) = crypto srs := by
  rw [ringDomainOf_full, crypto_eq_cryptoFor]

/-- The Ed25519 verifier of `cryptoFor srs dom` does not depend on the ring domain: it is
    `crypto srs`'s. -/
theorem cryptoFor_edVerify (srs : JamCrypto.Ring.Srs) (dom : Nat) :
    (cryptoFor srs dom).edVerify = (crypto srs).edVerify := by
  rw [crypto_eq_cryptoFor]; simp only [cryptoFor, JamCrypto.withSignatures]

/-- **$\Upsilon(\sigma, B)$, the closed model** (GP eq. `transitionfunctioncomposition`):
    `importBlockWith` with the crypto fixed to `crypto srs` (GP v0.8.1: Ed25519 under ZIP 215,
    Thin VRF, Draft 35 ring root and Ring VRF, `Reading.vectors`). This is the function a
    conformance proof targets; proofs about Υ are stated over the parametric `importBlockWith`.

    The remaining arguments are data. A conformance statement must fix:
    * `srs`: the ring VRF's public SRS (see `crypto`);
    * `params`: the protocol constants of the chain (`Params.full` for GP v0.8.1's full chain;
      `Params.tiny` for the vectors' tiny chain);
    * `chain`: the retained ancestor headers $\mathbf{A}$ (GP eq. 5.3), ending with the parent's
      header;
    * `σ` and `B`: the prior state and the block. -/
def importBlock (srs : JamCrypto.Ring.Srs) (params : Params) (chain : Chain) (σ : State)
    (B : Block) : Except BlockError (State × ImportTrace) :=
  importBlockWith params (crypto srs) chain σ B

/-- The closed model is the parametric core at `crypto srs`. -/
theorem importBlock_eq (srs : JamCrypto.Ring.Srs) (params : Params) (chain : Chain) (σ : State)
    (B : Block) : importBlock srs params chain σ B = importBlockWith params (crypto srs) chain σ B :=
  rfl

end JAM
