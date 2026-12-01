import JAM.Crypto
import JamCrypto.RingRoot
import JamCrypto.RingVerify
import JamCrypto.RingVerify081
import JamCrypto.Crypto

/-!
# Bandersnatch ring VRF primitives for `JAM.Crypto`

`JamCrypto.Ring.crypto srs V c` is `c` with the ring root $\mathcal{O}$, ring VRF verification and
output $\mathcal{Y}$ (GP v0.8.1 Appendix G, the VRF spec's Draft 35, see `RingVerify081`) computed in Lean. (The GP
v0.8.0 path, whose ring domain was sized by $V$, was removed on 2026-12-01.)
Load the SRS once at startup:

```
let srs := JamCrypto.Ring.withSelectors (← JamCrypto.Ring.Srs.load "JamCryptoTest/data/bls12-381-srs-2-11-uncompressed-zcash.bin")
```
-/

namespace JamCrypto.Ring

/-- The ring domain of GP v0.8.1: fixed at 2048 by the VRF spec's Draft 35 §5, which GP v0.8.1
    cites (our reading of the cited spec, to be confirmed by 0.8.1 vectors or fuzzer blocks). -/
def domain081 : Nat := 2048

/-- `c` with the ring VRF primitives of GP v0.8.1: `bsRingRoot` := $\mathcal{O}$ (`Ring.root`),
    `bsRingVerify` := $\bsringproofbase$ (`Ring.verify081`), `bsRingOut` := $\mathcal{Y}$
    (`Ring.output081`), over the ring domain `dom081` (default `domain081` = 2048; the ring then
    holds up to $N - 257$ keys) in the reading `rd` of the VRF spec's Draft 35 (default `.prose`;
    `.vectors` is what the published vectors check, see `JamCrypto.Reading`). The validator count
    `validators` = $V$ is not read: the v0.8.1 domain does not depend on it (it sized the domain on
    the removed v0.8.0 path; the argument is kept so that callers are unchanged). -/
def crypto (srs : Srs) (_validators : Nat) (c : JAM.Crypto)
    (dom081 : Nat := domain081) (rd : Reading := .prose) : JAM.Crypto :=
  { c with
    bsRingRoot := fun keys => root srs (keysetSize dom081) keys (Consts.v081 rd)
    bsRingVerify := fun root ctx msg proof => verify081 srs (keysetSize dom081) root ctx msg proof rd
    bsRingOut := output081 }

end JamCrypto.Ring
