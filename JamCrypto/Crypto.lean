import JamCrypto.Ed25519
import JamCrypto.Bandersnatch
import JamCrypto.ThinVrf
import JamCrypto.Bls
import JAM.Crypto

/-!
# The `JAM.Crypto` fields this library implements

`withSignatures base` is `base` with Ed25519 verification (ZIP 215 rules, see `Ed25519.Rules`), the
Bandersnatch VRF signature verification and its output $\mathcal{Y}$; the ring fields (`bsRingRoot`,
`bsRingVerify`, `bsRingOut`) stay those of `base`.

The Bandersnatch signatures are GP v0.8.1's: the Thin VRF of the VRF spec's Draft 35
(`Bandersnatch.Thin.verify`, GP #550), in the `Reading` `rd` of Draft 35 (default `.prose`;
`.vectors` is what the published vectors check, see `JamCrypto.Reading`). The ring VRF and ring
root are set by `Ring.crypto`. (The GP v0.8.0 path, the IETF VRF, was removed on 2026-12-01.)
-/

namespace JamCrypto

/-- `base` with `edVerify`, `bsVerify` and `bsOut` implemented for GP v0.8.1 in the reading `rd`
    of Draft 35, and `blsVerify` set to `Bls.verify` (ePrint 2022/1611 in w3f-bls 0.3.4's
    conventions, readings v0.8.1-A73 to A76). -/
def withSignatures (base : JAM.Crypto) (rules : Ed25519.Rules := Ed25519.zip215)
    (rd : Reading := .prose) : JAM.Crypto :=
  { base with
    edVerify := Ed25519.verifyWith rules
    bsVerify := fun key ctx msg sig => Bandersnatch.Thin.verify key ctx msg sig rd
    bsOut := Bandersnatch.Thin.vrfOutput
    blsVerify := Bls.verify }

end JamCrypto
