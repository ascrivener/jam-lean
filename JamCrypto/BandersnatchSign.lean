import JamCrypto.Bandersnatch

/-!
# Bandersnatch secret keys of ark-vrf 0.1.0

* a secret from a seed: $x = \text{SHA-512}(\text{seed})$ read little-endian $\bmod r$, with 0
  replaced by 1 (ark-vrf 0.1.0 `Secret::from_seed`), which the development keys
  (`JamCrypto.DevKeys`) use;
* the public key $[x]G$.

The Thin VRF's own key derivation (Draft 35, App. A.3) is `Bandersnatch.Thin.secretOfSeed`. (The
IETF VRF prover of GP v0.8.0 that lived here was removed on 2026-12-01.)
-/

namespace JamCrypto.Bandersnatch

open JamCrypto.Modular

/-- The secret scalar of a seed (ark-vrf 0.1.0 `Secret::from_seed`). -/
def secretOfSeed (seed : List UInt8) : Nat :=
  let x := leToNat (JAM.Sha512.hash seed) % r
  if x == 0 then 1 else x

/-- The public key $[x]G$. -/
def publicKey (x : Nat) : List UInt8 := encode (curve.smul x G)

end JamCrypto.Bandersnatch
