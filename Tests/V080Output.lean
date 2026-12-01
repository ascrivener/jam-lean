import JAM.Sha512

/-!
# The VRF output $\mathcal{Y}$ of GP v0.8.0, for the v0.8.0 test vectors

The davxy v0.8.0 block-import traces (and one of their blocks in `Tests/Sha512Test.lean`) derive
their entropy with the v0.8.0 $\mathcal{Y}$: the first 32 octets of
$\text{SHA-512}(\mathtt{Bandersnatch\_SHA\text{-}512\_ELL2} \frown [3] \frown \text{point} \frown [0])$
(the IETF VRF of ark-vrf 0.1.0, RFC 9381 §5.2) on the signature's first 32 octets as given. The
trace runners' crypto oracle uses it as $\mathcal{Y}$.

This is a test oracle, not part of the model: JamCrypto's v0.8.0 path (the IETF VRF and the v0.8.0
ring VRF) was removed on 2026-12-01, and the model's $\mathcal{Y}$ is the Thin VRF's
(`JamCrypto.Bandersnatch.Thin.vrfOutput`). Moved here from `JamCrypto.Bandersnatch.octetOutput`.
-/

namespace JAM.V080

/-- The v0.8.0 suite string. -/
def suiteString : List UInt8 := "Bandersnatch_SHA-512_ELL2".toUTF8.toList

/-- $\mathcal{Y}$ of GP v0.8.0 on the 32 octets of the output point as given, without decoding
    them. -/
def octetOutput (sig : List UInt8) : List UInt8 :=
  (JAM.Sha512.hash (suiteString ++ [3] ++ sig.take 32 ++ [0])).take 32

end JAM.V080
