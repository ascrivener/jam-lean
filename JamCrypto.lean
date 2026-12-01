import JamCrypto.Modular
import JamCrypto.Edwards
import JamCrypto.Ed25519
import JamCrypto.Bandersnatch
import JamCrypto.Reading
import JamCrypto.Crypto
import JamCrypto.Ring
import JamCrypto.Bls12381G2
import JamCrypto.HashToCurve
import JamCrypto.Bls
import JamCrypto.Ed25519Sign
import JamCrypto.BandersnatchSign
import JamCrypto.ThinVrf
import JamCrypto.PedersenVrf
import JamCrypto.DevKeys
import JamCrypto.Fast

/-!
# JamCrypto: the model's cryptography, in plain Lean

The JAM model's parametric core (`JAM.importBlockWith`) takes its cryptography as a parameter,
`JAM.Crypto`; this library implements it with core and Std only. Of the model's modules only
`JAM.Model` imports it, to fix the crypto of the closed Υ (in `JAM/Model.lean`)
([`docs/jamcrypto.md`](https://github.com/ascrivener/jam-lean/blob/main/docs/jamcrypto.md)):

* Ed25519 signatures (`JamCrypto.Ed25519`, `JamCrypto.Ed25519Sign`);
* the Bandersnatch Thin and Pedersen VRFs of GP v0.8.1 (`JamCrypto.Bandersnatch`, `JamCrypto.ThinVrf`,
  `JamCrypto.PedersenVrf`) and the ring root and ring VRF (`JamCrypto.Ring`), the latter over
  BLS12-381;
* the BLS12-381 group G2 (`JamCrypto.G2`): group law, scalar multiplication, subgroup check and
  compressed encoding, for the BLS signatures of the Beefy commitment (GP v0.8.1 §18);
* RFC 9380 hash-to-curve for BLS12-381 G1 and G2 (`JamCrypto.H2C`);
* BLS signatures of ePrint 2022/1611 in w3f-bls 0.3.4's conventions (`JamCrypto.Bls`);
* the `JAM.Crypto` instance built from them (`JamCrypto.Crypto`), and development keys
  (`JamCrypto.DevKeys`);
* faster implementations proved equal to the reference ones (`JamCrypto.Fast`).
-/
