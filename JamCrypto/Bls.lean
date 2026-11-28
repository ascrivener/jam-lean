import JamCrypto.HashToCurve

/-!
# BLS signatures of GP v0.8.1 §3.8.2 (ePrint 2022/1611)

GP v0.8.1 §3.8.2 takes BLS signatures on BLS12-381 "in the aggregatable form given by" ePrint
2022/1611 (Burdges, Ciobotaru, Lavasani, Stewart), and uses them only for the Beefy commitment of
§18. In that scheme (its Instantiation 1) a secret key $sk$ has the double public key
$(pk_1, pk_2) = (sk \cdot g_1, sk \cdot g_2) \in G_1 \times G_2$, and a signature on $m$ is
$\sigma = sk \cdot H(m) \in G_1$ for a hash $H$ onto $G_1$.

`verifyWith` decides membership in $\blssignature{k}{m}$ for one signer by the pairing equation
of the scheme's aggregate verification with $n = 1$ (its condition (100), with the random $t$ split
into the two equations it batches):

* the key is 144 octets, $pk_1$ (48, compressed $G_1$) then $pk_2$ (96, compressed $G_2$), both
  decoded with subgroup checks and neither the identity;
* the two halves belong together: $e(g_1, pk_2) = e(pk_1, g_2)$;
* the signature is $\sigma$ alone (48 octets, compressed $G_1$, in $G_1$, not the identity), and
  $e(\sigma, g_2) = e(H(m), pk_2)$.

The hash onto $G_1$ is a parameter here: which RFC 9380 domain separation tag and message encoding
it uses is a reading still to be fixed (see `docs/upstream-candidates.md`). The proof of possession
of the scheme is not checked: it is not part of a validator key (GP eq. 6.12), so a key's possession
is a named assumption of whoever registers it.
-/

namespace JamCrypto.Bls

open JamCrypto JamCrypto.Pairing

/-- The standard generator of $G_1$ (the BLS12-381 definition). -/
def g1 : G1.Aff :=
  { x := 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
    y := 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1 }

/-- $-P$ in $G_1$. -/
def negG1 (p : G1.Aff) : G1.Aff := if p.inf then p else { p with y := Fq.neg p.y }

/-- A double public key $(pk_1, pk_2)$ from its 144 octets: $pk_1$ (compressed $G_1$, 48 octets)
    then $pk_2$ (compressed $G_2$, 96 octets), each decoded with its subgroup check, neither the
    identity, and $e(g_1, pk_2) = e(pk_1, g_2)$, i.e. $\prod e = 1$ for
    $(g_1, pk_2), (-pk_1, g_2)$. `none` otherwise. -/
def decodeKey (key : List UInt8) : Option (G1.Aff × G2) := do
  if key.length != 144 then none
  let pk1 ← G1.decompress (key.take 48)
  let pk2 ← G2.decompress (key.drop 48)
  if pk1.inf || pk2.inf then none
  if !pairingCheck [(g1, pk2), (negG1 pk1, G2.gen)] then none
  return (pk1, pk2)

/-- $s \in \blssignature{k}{m}$ for the hash `hashToG1` onto $G_1$: the key decodes (`decodeKey`),
    $s$ is a compressed $G_1$ point $\sigma$ in $G_1$ other than the identity, and
    $e(\sigma, g_2) = e(H(m), pk_2)$, i.e. $\prod e = 1$ for $(\sigma, g_2), (-H(m), pk_2)$. -/
def verifyWith (hashToG1 : List UInt8 → Option G1.Aff) (key msg sig : List UInt8) : Bool :=
  match decodeKey key, G1.decompress sig, hashToG1 msg with
  | some (_, pk2), some σ, some h =>
    !σ.inf && !h.inf && pairingCheck [(σ, G2.gen), (negG1 h, pk2)]
  | _, _, _ => false

/-! ## Keys and signing (for tests and development keys) -/

/-- The 144-octet double public key of the secret scalar $sk$: $sk \cdot g_1$ then $sk \cdot g_2$,
    compressed. -/
def publicKey (sk : Nat) : List UInt8 :=
  G1.compress (G1.smul g1.toJac sk).toAff ++ G2.compress (G2.smul (G2.Aff.toJac G2.gen) sk).toAff

/-- $\sigma = sk \cdot H(m)$, compressed (48 octets); `none` when the hash fails. -/
def signWith (hashToG1 : List UInt8 → Option G1.Aff) (sk : Nat) (msg : List UInt8) :
    Option (List UInt8) :=
  (hashToG1 msg).map fun h => G1.compress (G1.smul h.toJac sk).toAff

end JamCrypto.Bls
