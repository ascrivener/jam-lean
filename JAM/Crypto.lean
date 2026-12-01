/-!
# Cryptographic primitives as parameters (GP v0.8.1 §3.8)

The model does not implement signature schemes. The state-transition functions that check
signatures take a `Crypto` whose fields stand for the paper's primitives; a caller supplies them (a
real implementation, or, in the vector tests, an oracle read from each vector's expected outcome).

Ed25519 verification is used by disputes, assurances and guarantees (§10–§11). Safrole (§6) uses
the Bandersnatch primitives of Appendix G (`sec:bandersnatch`): the singly-contextualized VRF
signatures $\bssignaturebase{}_k^{m}\langle c \rangle$ (under the Thin VRF template
since v0.8.1, GP #550; the IETF VRF in v0.8.0) (header seal and entropy source) and the Ring VRF
proofs $\bsringproofbase{}_r^{m}\langle c \rangle$ (tickets), their output
$\mathcal{Y}$, and the ring root $\mathcal{O}$.

The Bandersnatch fields default to rejecting every signature and proof and to empty outputs, so a
caller that needs only Ed25519 can write `{ edVerify := … }`. BLS verification (`blsVerify`, GP
§3.8.2) is used by no transition: only the Beefy commitment of §18 (`JAM.beefyCommitmentValid`)
reads it, and it too defaults to rejecting. The defaults are placeholders, not
the primitives: a transition that uses a field must be given it.
-/

namespace JAM

/-- The cryptographic primitives the transitions use. -/
structure Crypto where
  /-- $s \in \edsignaturebase_k\langle m \rangle$ (GP §3.8.2): $s$ is a valid Ed25519 signature on the
      message $m$ under the public key $k$. -/
  edVerify : (key : List UInt8) → (msg : List UInt8) → (sig : List UInt8) → Bool
  /-- $x \in \bssignaturebase{}_k^{m}\langle c \rangle$ (GP Appendix G): $x$ is a valid
      singly-contextualized Bandersnatch VRF signature (Thin VRF, GP v0.8.1 Appendix G) under the
      key $k$ with context $c$ and message $m$. -/
  bsVerify : (key : List UInt8) → (ctx : List UInt8) → (msg : List UInt8) → (sig : List UInt8) → Bool :=
    fun _ _ _ _ => false
  /-- $\mathcal{Y}(s)$ (GP Appendix G): the 32-octet VRF output of a singly-contextualized
      Bandersnatch VRF signature. -/
  bsOut : (sig : List UInt8) → List UInt8 := fun _ => []
  /-- $\mathcal{O}(\mathbf{k})$ (GP Appendix G): the ring root (commitment) of a sequence of
      Bandersnatch keys. A key with no corresponding curve point stands for the padding point; that
      is $\mathcal{O}$'s concern. -/
  bsRingRoot : (keys : List (List UInt8)) → List UInt8 := fun _ => []
  /-- $x \in \bsringproofbase{}_r^{m}\langle c \rangle$ (GP Appendix G): $x$ is a
      valid Bandersnatch Ring VRF proof for the ring root $r$ with context $c$ and message $m$. -/
  bsRingVerify : (root : List UInt8) → (ctx : List UInt8) → (msg : List UInt8) → (proof : List UInt8) → Bool :=
    fun _ _ _ _ => false
  /-- $\mathcal{Y}(p)$ (GP Appendix G): the 32-octet VRF output of a Ring VRF proof. -/
  bsRingOut : (proof : List UInt8) → List UInt8 := fun _ => []
  /-- $s \in \blssignature{k}{m}$ (GP v0.8.1 §3.8.2): $s$ is a valid BLS signature on the message
      $m$ under the public key $k \in \blskey$, the 144-octet BLS component of a validator key
      (GP eq. 6.12). Used only by the Beefy commitment of §18 (eq. 18.1), which is outside the state
      transition. -/
  blsVerify : (key : List UInt8) → (msg : List UInt8) → (sig : List UInt8) → Bool :=
    fun _ _ _ => false

/-- The octets of a context string such as `$jam_valid` (GP §3.8.2, Appendix I.4.5). The leading
    `$` is the GP's notation for a member of the set of ASCII strings (GP §3, `notation.tex`), not
    an octet of the string: `$jam_valid` is the 9 octets of "jam_valid". The paper's wording leaves
    this open (note v0.8.1-A7); the official GP 0.8.1 fuzzer sessions settle it: their seals and
    entropy sources verify only without the `$` (`JamCryptoTest/vectors/context-strings.txt`). -/
def contextString (s : String) : List UInt8 := (s.dropPrefix? "$" |>.map (·.toString) |>.getD s).toUTF8.toList

#guard contextString "$jam_valid" = "jam_valid".toUTF8.toList
#guard contextString "jam_valid" = "jam_valid".toUTF8.toList

end JAM
