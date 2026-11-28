import JamCrypto
import JAM.Beefy
import JamCryptoTest.Fast

/-!
# `lake exe cryptotest [DIR]`: the JamCrypto test vectors

Runs every vector of `DIR/ed25519.txt`, `DIR/bandersnatch_ietf.txt`, `DIR/bandersnatch_thin.txt`,
`DIR/bandersnatch_pedersen.txt`, `DIR/expand_message_xmd_sha512.txt`, `DIR/signing.txt`,
`DIR/expand_message_xmd_sha256.txt`, `DIR/h2c_bls12381g1.txt`, `DIR/h2c_bls12381g2.txt` and
`DIR/bls_w3f.txt` (default
`JamCryptoTest/vectors`, see its README) and exits non-zero on a mismatch. Prints the time per
verification. First it runs self-checks of the BLS12-381 group G2 (`g2Checks`), which read the
ring VRF's SRS (`JamCryptoTest/data`).

The GP v0.8.1 vectors (Draft 35) are checked under `Reading.vectors`. `Reading.prose`, the default
of the v0.8.1 path, has no published vectors: only its expand_message_xmd is checked against an
external oracle (RFC 9380 App. K.3); the rest gets self-consistency checks only (derived fixed
points, sign/verify and prove/verify round trips, the switch itself).
-/

open JamCrypto JamCrypto.Modular

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

def unhex (s : String) : List UInt8 :=
  if s == "-" then [] else
  let cs := s.toList
  (List.range (cs.length / 2)).map fun i =>
    UInt8.ofNat (16 * hexDigit cs[2 * i]! + hexDigit cs[2 * i + 1]!)

def toHex (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let h := Nat.toDigits 16 b.toNat
    String.ofList (if h.length == 1 then '0' :: h else h))

def check (name : String) (ok : Bool) (failures : IO.Ref Nat) : IO Unit := do
  unless ok do
    IO.eprintln s!"MISMATCH {name}"
    failures.modify (· + 1)

def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  return (a, t1 - t0)

/-- BLS12-381 G2 (`JamCrypto.G2`) self-checks, against the zcash SRS's G2 points and the pairing:
    the generator's encodings, the group law (identities among multiples, [r]G = O), compressed
    round trips, rejection of malformed and off-subgroup encodings, and bilinearity
    e([a]P, Q) = e(P, [a]Q). -/
def g2Checks (failures : IO.Ref Nat) : IO Unit := do
  let srs ← Ring.Srs.parse (← IO.FS.readBinFile "JamCryptoTest/data/bls12-381-srs-2-11-uncompressed-zcash.bin") 1
    |> IO.ofExcept
  let g := G2.gen
  let gj := G2.Aff.toJac g
  let some srsG := srs.g2Raw[0]? | check "g2: SRS has a G2 point" false failures
  let some srsTau := srs.g2Raw[1]? | check "g2: SRS has [τ]G2" false failures
  check "g2 generator on the twist and in G2" (G2.onCurve g && G2.inSubgroup g) failures
  check "g2 generator = the SRS's [1]G2" (Pairing.G2.decode srsG == some g) failures
  check "g2 generator uncompressed encoding = the SRS's" (G2.encodeUncompressed g == srsG.toList) failures
  check "g2 generator compressed (zcash encoding)"
    (toHex (G2.compress g) == "93e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8") failures
  match Pairing.G2.decode srsTau with
  | some t => check "g2: the SRS's [τ]G2 is in G2" (G2.inSubgroup t) failures
  | none => check "g2: the SRS's [τ]G2 decodes" false failures
  -- the group law
  let m (k : Nat) := G2.smul gj k
  check "g2 [2]G = G + G" ((m 2).eq (G2.add gj gj)) failures
  check "g2 [r]G = O" (m Fr.R).isZero failures
  check "g2 [r - 1]G = -G" ((m (Fr.R - 1)).eq gj.neg) failures
  check "g2 [a]G + [b]G = [a + b]G"
    ((G2.add (m 123456789) (m 987654321)).eq (m (123456789 + 987654321))) failures
  check "g2 [a]([b]G) = [ab]G" ((G2.smul (m 1234) 5678).eq (m (1234 * 5678))) failures
  check "g2 G + (-G) = O" (G2.add gj gj.neg).isZero failures
  check "g2 O + G = G" ((G2.add G2.Jac.zero gj).eq gj) failures
  -- compressed round trips (both signs of y occur among these)
  for k in [1, 2, 3, 7, 12345, 2 ^ 200 + 17, Fr.R - 1] do
    let p := (m k).toAff
    check s!"g2 [{k}]G compressed round trip" (G2.decompress (G2.compress p) == some p) failures
    check s!"g2 -[{k}]G compressed round trip"
      (G2.decompress (G2.compress (G2.Aff.neg p)) == some (G2.Aff.neg p)) failures
  check "g2 identity compressed round trip"
    (G2.decompress (G2.compress G2.Aff.zero) == some G2.Aff.zero) failures
  -- rejections
  let c := G2.compress g
  check "g2 rejects a short encoding" (G2.decompress (c.take 95)).isNone failures
  check "g2 rejects the compression flag clear" (G2.decompress ((c.headD 0 &&& 0x7f) :: c.tail)).isNone failures
  check "g2 rejects an identity with x set" (G2.decompress (0xc0 :: (c.tail.set 94 1))).isNone failures
  check "g2 rejects an identity with the sign flag" (G2.decompress (0xe0 :: List.replicate 95 0)).isNone failures
  -- an x on the twist whose point is not in G2: the first x = (k, 0) with a square x³ + b'
  let off := (List.range 50).filterMap fun k =>
    let x : Pairing.Fq2 := ⟨k, 0⟩
    (G2.sqrt ((x.sq.mul x).add G2.b')).map fun y => (⟨x, y, false⟩ : Pairing.G2)
  match off.head? with
  | some p =>
    check "g2 off-subgroup point is on the twist but not in G2" (G2.onCurve p && !G2.inSubgroup p) failures
    check "g2 rejects an off-subgroup encoding" (G2.decompress (G2.compress p)).isNone failures
  | none => check "g2 found an x on the twist" false failures
  -- bilinearity with G1 (the SRS's [1]G1)
  let some p := srs.g1[0]? | check "g2: SRS has a G1 point" false failures
  let a := 0x1234567890abcdef
  check "g2 bilinearity e([a]P, Q) = e(P, [a]Q)"
    (Pairing.pairing (G1.smul p.toJac a).toAff g == Pairing.pairing p (m a).toAff) failures
  IO.println "g2: group law, encodings, subgroup check and bilinearity checked"

/-- RFC 9380 checks of `JamCrypto.H2C`: expand_message_xmd(SHA-256) (Appendix K.1) and the two
    BLS12-381 hash-to-curve suites (J.9.1, J.10.1), comparing u[0], u[1], Q0, Q1 and P. -/
def h2cChecks (dir : String) (failures : IO.Ref Nat) : IO Unit := do
  let fp (h : String) : Nat := Field.ofBE (unhex h)
  let mut n := 0
  for line in (← IO.FS.lines s!"{dir}/expand_message_xmd_sha256.txt") do
    match line.splitOn " " with
    | [msg, len, out] =>
      n := n + 1
      check s!"rfc9380 K.1 expand_message_xmd(SHA-256) {msg.take 16} {len}"
        (H2C.xmdSha256 "QUUX-V01-CS02-with-expander-SHA256-128".toUTF8.toList (unhex msg) len.toNat!
          == some (unhex out)) failures
    | _ => if line != "" then check s!"xmd sha256 malformed line: {line}" false failures
  check "rfc9380 K.1: 10 vectors" (n == 10) failures
  check "rfc9380 xmd aborts on len > 255 * 32" (H2C.xmdSha256 [] [] (255 * 32 + 1)).isNone failures
  check "rfc9380 xmd aborts on a 256-octet DST" (H2C.xmdSha256 (List.replicate 256 0x41) [] 32).isNone failures
  let dst1 := "QUUX-V01-CS02-with-BLS12381G1_XMD:SHA-256_SSWU_RO_".toUTF8.toList
  n := 0
  for line in (← IO.FS.lines s!"{dir}/h2c_bls12381g1.txt") do
    match line.splitOn " " with
    | [msg, u0, u1, q0x, q0y, q1x, q1y, px, py] =>
      n := n + 1
      let m := unhex msg
      let tag := msg.take 16
      check s!"rfc9380 J.9.1 {tag} u" (H2C.hashToFp dst1 m 2 == some [fp u0, fp u1]) failures
      check s!"rfc9380 J.9.1 {tag} Q0" (H2C.mapToG1 (fp u0) == some ⟨fp q0x, fp q0y, false⟩) failures
      check s!"rfc9380 J.9.1 {tag} Q1" (H2C.mapToG1 (fp u1) == some ⟨fp q1x, fp q1y, false⟩) failures
      check s!"rfc9380 J.9.1 {tag} P" (H2C.hashToG1 dst1 m == some ⟨fp px, fp py, false⟩) failures
      check s!"rfc9380 J.9.1 {tag} P in G1"
        ((H2C.hashToG1 dst1 m).map G1.inSubgroup == some true) failures
    | _ => if line != "" then check s!"h2c g1 malformed line: {line}" false failures
  check "rfc9380 J.9.1: 5 vectors" (n == 5) failures
  let dst2 := "QUUX-V01-CS02-with-BLS12381G2_XMD:SHA-256_SSWU_RO_".toUTF8.toList
  n := 0
  for line in (← IO.FS.lines s!"{dir}/h2c_bls12381g2.txt") do
    match line.splitOn " " with
    | [msg, u0a, u0b, u1a, u1b, q0xa, q0xb, q0ya, q0yb, q1xa, q1xb, q1ya, q1yb, pxa, pxb, pya, pyb] =>
      n := n + 1
      let m := unhex msg
      let tag := msg.take 16
      let f2 (a b : String) : Pairing.Fq2 := ⟨fp a, fp b⟩
      let pt (xa xb ya yb : String) : Pairing.G2 := ⟨f2 xa xb, f2 ya yb, false⟩
      check s!"rfc9380 J.10.1 {tag} u" (H2C.hashToFp2 dst2 m 2 == some [f2 u0a u0b, f2 u1a u1b]) failures
      check s!"rfc9380 J.10.1 {tag} Q0" (H2C.mapToG2 (f2 u0a u0b) == some (pt q0xa q0xb q0ya q0yb)) failures
      check s!"rfc9380 J.10.1 {tag} Q1" (H2C.mapToG2 (f2 u1a u1b) == some (pt q1xa q1xb q1ya q1yb)) failures
      check s!"rfc9380 J.10.1 {tag} P" (H2C.hashToG2 dst2 m == some (pt pxa pxb pya pyb)) failures
      check s!"rfc9380 J.10.1 {tag} P in G2"
        ((H2C.hashToG2 dst2 m).map G2.inSubgroup == some true) failures
    | _ => if line != "" then check s!"h2c g2 malformed line: {line}" false failures
  check "rfc9380 J.10.1: 5 vectors" (n == 5) failures
  IO.println "h2c: RFC 9380 K.1, J.9.1 and J.10.1 checked"

/-- Self-checks of `JamCrypto.Bls` (signature in G1, double public key, pairing verification),
    with the RFC 9380 G1 suite under a test DST: sign/verify round trips and rejections of a wrong
    message, a wrong key, a mismatched pk1/pk2 pair, identity points and malformed lengths. -/
def blsChecks (failures : IO.Ref Nat) : IO Unit := do
  let srs ← Ring.Srs.parse (← IO.FS.readBinFile "JamCryptoTest/data/bls12-381-srs-2-11-uncompressed-zcash.bin") 1
    |> IO.ofExcept
  check "bls g1 generator = the SRS's [1]G1" (srs.g1[0]? == some Bls.g1) failures
  let h := H2C.hashToG1 "JAMLEAN-TEST-BLS-DST".toUTF8.toList
  let sk1 := 0x2b1a8c0ffee5eed
  let sk2 := 0x5eed2b1a8c0ffee
  let k1 := Bls.publicKey sk1
  let k2 := Bls.publicKey sk2
  let m := "jam_beefy example".toUTF8.toList
  let some s1 := Bls.signWith h sk1 m | check "bls sign" false failures
  check "bls key is 144 octets, signature 48" (k1.length == 144 && s1.length == 48) failures
  check "bls key decodes" (Bls.decodeKey k1).isSome failures
  check "bls sign/verify round trip" (Bls.verifyWith h k1 m s1) failures
  check "bls rejects another message" (!Bls.verifyWith h k1 (m ++ [0]) s1) failures
  check "bls rejects another key" (!Bls.verifyWith h k2 m s1) failures
  let mixed := k1.take 48 ++ k2.drop 48
  check "bls rejects a mismatched pk1/pk2 pair" (Bls.decodeKey mixed).isNone failures
  check "bls rejects it even when sigma matches pk2"
    (!Bls.verifyWith h mixed m ((Bls.signWith h sk2 m).getD [])) failures
  let idG1 := G1.compress ⟨0, 0, true⟩
  let idG2 := G2.compress G2.Aff.zero
  check "bls rejects an identity pk1" (Bls.decodeKey (idG1 ++ k1.drop 48)).isNone failures
  check "bls rejects an identity pk2" (Bls.decodeKey (k1.take 48 ++ idG2)).isNone failures
  check "bls rejects the all-identity key (sk = 0)" (Bls.decodeKey (Bls.publicKey 0)).isNone failures
  check "bls rejects the null key (zeros)" (Bls.decodeKey (List.replicate 144 0)).isNone failures
  check "bls rejects an identity signature" (!Bls.verifyWith h k1 m idG1) failures
  check "bls rejects a 47-octet signature" (!Bls.verifyWith h k1 m (s1.take 47)) failures
  check "bls rejects a 143-octet key" (!Bls.verifyWith h (k1.take 143) m s1) failures
  check "bls H(m) of the empty message = w3f-bls 0.3.4's (new_assuming_pop)"
    ((Bls.hashMessage []).map G1.compress == some (unhex "94398cdc6bf25e5d60e894cc73d71b89bd9f3fd7d49da481a2641b8181a9bd2b3fa97daa415e1183d42fe9aaaed582bc")) failures
  check "bls H_PoP of the empty message = w3f-bls 0.3.4's (new_pop_message)"
    ((Bls.hashPoP []).map G1.compress == some (unhex "b9a41ddf8a78c6ed8af5a6f939105d0ac86818b5eba5012642cb98918bec3a0147eb31b800a209ceb11ee5c5b973ea38")) failures
  let some s2 := Bls.sign sk1 m | check "bls sign (w3f hash)" false failures
  check "bls sign/verify round trip (w3f hash)" (Bls.verify k1 m s2) failures
  -- Audit m3: a G1 point on the curve but outside the subgroup, and non-canonical x = q.
  let offG1 := (List.range 50).filterMap fun x =>
    let y2 := Fq.add (Fq.mul (Fq.sq x) x) 4
    (G2.sqrtFq y2).map fun y => (⟨x, y, false⟩ : G1.Aff)
  match offG1.find? (fun p => G1.onCurve p && !G1.inSubgroup p) with
  | some p =>
    check "bls g1 rejects an on-curve point outside the subgroup" (G1.decompress (G1.compress p)).isNone failures
    check "bls rejects a key whose pk1 is outside the subgroup" (Bls.decodeKey (G1.compress p ++ k1.drop 48)).isNone failures
  | none => check "bls found an off-subgroup G1 point" false failures
  let qBE := Field.toBE 48 Fq.P
  let flag (bs : List UInt8) : List UInt8 := match bs with | b :: t => (b ||| 0x80) :: t | [] => []
  check "bls g1 rejects x = q (non-canonical)" (G1.decompress (flag qBE)).isNone failures
  check "bls g2 rejects x.c1 = q (non-canonical)" (G2.decompress (flag qBE ++ Field.toBE 48 1)).isNone failures
  check "bls g2 rejects x.c0 = q (non-canonical)" (G2.decompress (flag (Field.toBE 48 0) ++ qBE)).isNone failures
  -- Audit m4: lexLargest's c1 = 0 branch compares c0.
  check "g2 lexLargest with c1 = 0 compares c0"
    (G2.lexLargest ⟨Fq.P - 1, 0⟩ && !G2.lexLargest ⟨1, 0⟩ && !G2.lexLargest ⟨0, 0⟩) failures
  check "g2 lexLargest with c1 ≠ 0 ignores c0"
    (G2.lexLargest ⟨1, Fq.P - 1⟩ && !G2.lexLargest ⟨Fq.P - 1, 1⟩) failures
  IO.println "bls: sign/verify and rejections checked"

/-- `bls_w3f.txt`: `tag valid key msg sig` from w3f-bls 0.3.4 (see the vectors README). -/
def blsVectors (dir : String) (failures : IO.Ref Nat) : IO Unit := do
  let mut n := 0
  for line in (← IO.FS.lines s!"{dir}/bls_w3f.txt") do
    match line.splitOn " " with
    | [tag, v, key, msg, sig] =>
      n := n + 1
      check s!"bls w3f {tag}" (Bls.verify (unhex key) (unhex msg) (unhex sig) == (v == "1")) failures
    | _ => if line != "" then check s!"bls w3f malformed line: {line}" false failures
  check "bls w3f: 28 vectors" (n == 28) failures
  -- End to end: eq. 18.1 under the v0.8.1 crypto (`withSignatures`, as in `JAM.crypto`), on
  -- w3f-k0-m2, whose message is `jam_beefy` ⌢ a 32-octet root.
  for line in (← IO.FS.lines s!"{dir}/bls_w3f.txt") do
    match line.splitOn " " with
    | ["w3f-k0-m2", _, key, msg, sig] =>
      let c := withSignatures { edVerify := fun _ _ _ => false } (gp := .v081) (rd := .vectors)
      let root := (unhex msg).drop 9
      let vk : JAM.ValidatorKey := List.replicate 64 0 ++ unhex key ++ List.replicate 128 0
      let entry : JAM.RecentBlock :=
        { headerHash := [], stateRoot := [], accRoot := root, slot := 0, reported := {} }
      check "beefy: the message is X_B ⌢ root" (JAM.beefyMessage [entry] == some (unhex msg)) failures
      check "beefy: eq. 18.1 holds for w3f-bls's signature under the v0.8.1 crypto"
        (JAM.beefyCommitmentValid c [vk] 0 [entry] (unhex sig)) failures
      check "beefy: and fails for another validator index"
        (!JAM.beefyCommitmentValid c [List.replicate 336 0, vk] 0 [entry] (unhex sig)) failures
    | _ => pure ()
  IO.println s!"bls: {n} w3f-bls 0.3.4 vectors checked"

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "JamCryptoTest/vectors"
  let failures ← IO.mkRef 0
  g2Checks failures
  h2cChecks dir failures
  blsChecks failures
  blsVectors dir failures
  -- fixed points of the suites
  check "bandersnatch generator encoding"
    (toHex (Bandersnatch.encode Bandersnatch.G)
      == "664197ccb667315e6064e4ee81ad8c3586d5dcba508b7d150f3e12da9e666c2a") failures
  check "bandersnatch hash-to-curve of the empty input (ark-vrf vector 1, h)"
    ((Bandersnatch.hashToCurve []).map Bandersnatch.encode
      == some (unhex "c5eaf38334836d4b10e05d2c1021959a917e08eaf4eb46a8c4c8d1bec04e2c00")) failures
  check "bandersnatch hash-to-curve of 0a (ark-vrf vector 2, h)"
    ((Bandersnatch.hashToCurve [0x0a]).map Bandersnatch.encode
      == some (unhex "8c1d1425374f01d86b23bfeab770c60b58d2eeb9afc5900c8b8a918d09a6086b")) failures
  -- Ed25519: tag zip215 rfc8032Strict rfc8032Cofactorless key msg sig
  let mut edN := 0
  let mut edT := 0
  let mut edTF := 0
  for line in (← IO.FS.lines s!"{dir}/ed25519.txt") do
    match line.splitOn " " with
    | [tag, z, s, c, key, msg, sig] =>
      let (key, msg, sig) := (unhex key, unhex msg, unhex sig)
      let (rz, t) ← timed fun _ => Ed25519.verify key msg sig
      if z == "1" then
        edN := edN + 1
        edT := edT + t
      check s!"ed25519 {tag} zip215" (rz == (z == "1")) failures
      let (rzF, tF) ← timed fun _ => Fast.Ed25519.verify key msg sig
      if z == "1" then edTF := edTF + tF
      check s!"ed25519 {tag} zip215 fast" (rzF == (z == "1")) failures
      check s!"ed25519 {tag} rfc8032Strict fast"
        (Fast.Ed25519.verifyWith Ed25519.rfc8032Strict key msg sig == (s == "1")) failures
      check s!"ed25519 {tag} rfc8032Cofactorless fast"
        (Fast.Ed25519.verifyWith Ed25519.rfc8032Cofactorless key msg sig == (c == "1")) failures
      check s!"ed25519 {tag} rfc8032Strict"
        (Ed25519.verifyWith Ed25519.rfc8032Strict key msg sig == (s == "1")) failures
      check s!"ed25519 {tag} rfc8032Cofactorless"
        (Ed25519.verifyWith Ed25519.rfc8032Cofactorless key msg sig == (c == "1")) failures
    | _ => if line != "" then check s!"ed25519 malformed line: {line}" false failures
  -- Bandersnatch IETF VRF: tag valid key ctx msg sig Y
  let mut bsN := 0
  let mut bsT := 0
  let mut bsTF := 0
  for line in (← IO.FS.lines s!"{dir}/bandersnatch_ietf.txt") do
    match line.splitOn " " with
    | [tag, v, key, ctx, msg, sig, y] =>
      let (key, ctx, msg, sig) := (unhex key, unhex ctx, unhex msg, unhex sig)
      let (ok, t) ← timed fun _ => Bandersnatch.ietfVerify key ctx msg sig
      if v == "1" then
        bsN := bsN + 1
        bsT := bsT + t
      check s!"bandersnatch {tag} verify" (ok == (v == "1")) failures
      let (okF, tF) ← timed fun _ => Fast.Bandersnatch.ietfVerify key ctx msg sig
      if v == "1" then bsTF := bsTF + tF
      check s!"bandersnatch {tag} fast verify" (okF == (v == "1")) failures
      check s!"bandersnatch {tag} fast Y" (Fast.Bandersnatch.vrfOutput sig == Bandersnatch.vrfOutput sig) failures
      if ok then
        check s!"bandersnatch {tag} Y" (Bandersnatch.vrfOutput sig == unhex y) failures
        check s!"bandersnatch {tag} Y = octetOutput"
          (Bandersnatch.vrfOutput sig == Bandersnatch.octetOutput sig) failures
    | _ => if line != "" then check s!"bandersnatch malformed line: {line}" false failures
  -- Signing (signing.txt): our signature must equal ed25519-dalek's / ark-vrf's byte for byte, and
  -- verify with our verifiers.
  let mut sgN := 0
  let mut sgT := 0
  for line in (← IO.FS.lines s!"{dir}/signing.txt") do
    match line.splitOn " " with
    | ["ed", tag, seed, msg, sig, key] =>
      let (seed, msg, sig, key) := (unhex seed, unhex msg, unhex sig, unhex key)
      let (mine, t) ← timed fun _ => Ed25519.sign seed msg
      sgN := sgN + 1; sgT := sgT + t
      check s!"ed25519 sign {tag} key" (Ed25519.publicKey seed == key) failures
      check s!"ed25519 sign {tag} = dalek" (mine == sig) failures
      check s!"ed25519 sign {tag} verifies (all rules)"
        (Ed25519.verify key msg mine && Ed25519.verifyWith Ed25519.rfc8032Cofactorless key msg mine) failures
    | [kind, tag, secret, ctx, msg, sig, key] =>
      if kind != "bssk" && kind != "bsseed" then check s!"signing malformed line: {line}" false failures
      let x := if kind == "bssk" then leToNat (unhex secret) else Bandersnatch.secretOfSeed (unhex secret)
      let (ctx, msg, sig, key) := (unhex ctx, unhex msg, unhex sig, unhex key)
      let (mine, t) ← timed fun _ => Bandersnatch.ietfSign x ctx msg
      sgN := sgN + 1; sgT := sgT + t
      check s!"bandersnatch sign {tag} key" (Bandersnatch.publicKey x == key) failures
      check s!"bandersnatch sign {tag} = ark-vrf" (mine == some sig) failures
      check s!"bandersnatch sign {tag} verifies" (Bandersnatch.ietfVerify key ctx msg sig) failures
      check s!"bandersnatch sign {tag} output" (Bandersnatch.ietfOutput x ctx == some (Bandersnatch.vrfOutput sig)) failures
    | _ => if line != "" then check s!"signing malformed line: {line}" false failures
  -- Bandersnatch Thin VRF (GP v0.8.1): the spec's Draft 35 vectors,
  -- tag sk pk alpha ad h gamma beta proof_r proof_s; sig = gamma ⌢ proof_r ⌢ proof_s.
  let mut thN := 0
  let mut thT := 0
  let mut thTF := 0
  for line in (← IO.FS.lines s!"{dir}/bandersnatch_thin.txt") do
    match line.splitOn " " with
    | [tag, sk, pk, alpha, ad, h, gamma, beta, pr, ps] =>
      let x := leToNat (unhex sk)
      let (pk, alpha, ad, beta) := (unhex pk, unhex alpha, unhex ad, unhex beta)
      let sig := unhex gamma ++ unhex pr ++ unhex ps
      let T := fun key ctx msg sig => Bandersnatch.Thin.verify key ctx msg sig .vectors
      check s!"thin {tag} pk" (Bandersnatch.Thin.publicKey x == pk) failures
      check s!"thin {tag} h" ((Bandersnatch.Thin.hashToCurve alpha .vectors).map Bandersnatch.encode == some (unhex h)) failures
      check s!"thin {tag} gamma" ((Bandersnatch.Thin.hashToCurve alpha .vectors).map
        (fun I => Bandersnatch.encode (Bandersnatch.curve.smul x I)) == some (unhex gamma)) failures
      check s!"thin {tag} beta" (Bandersnatch.Thin.vrfOutput sig == beta) failures
      check s!"thin {tag} signOutput" (Bandersnatch.Thin.signOutput x alpha .vectors == some beta) failures
      check s!"thin {tag} prove" (Bandersnatch.Thin.sign x alpha ad .vectors == some sig) failures
      let (ok, t) ← timed fun _ => T pk alpha ad sig
      thN := thN + 1; thT := thT + t
      check s!"thin {tag} verify" ok failures
      let (okF, tF) ← timed fun _ => Fast.Bandersnatch.Thin.verify pk alpha ad sig .vectors
      thTF := thTF + tF
      check s!"thin {tag} fast verify" okF failures
      check s!"thin {tag} fast beta" (Fast.Bandersnatch.Thin.vrfOutput sig == beta) failures
      let c081 := withSignatures { edVerify := fun _ _ _ => false } (gp := .v081) (rd := .vectors)
      let c080 := withSignatures { edVerify := fun _ _ _ => false }
      check s!"thin {tag} selected by GpVersion.v081 and Reading.vectors"
        (c081.bsVerify pk alpha ad sig && c081.bsOut sig == beta && !c080.bsVerify pk alpha ad sig) failures
      let c081f := Fast.withSignatures { edVerify := fun _ _ _ => false } (gp := .v081) (rd := .vectors)
      let c080f := Fast.withSignatures { edVerify := fun _ _ _ => false }
      check s!"thin {tag} selected by GpVersion.v081 and Reading.vectors (fast implementations)"
        (c081f.bsVerify pk alpha ad sig && c081f.bsOut sig == beta && !c080f.bsVerify pk alpha ad sig) failures
      -- the prose reading (the default) hashes the input differently, so the vector's signature
      -- does not verify under it, and its own signature does
      let cProse := withSignatures { edVerify := fun _ _ _ => false } (gp := .v081)
      check s!"thin {tag} rejected under Reading.prose (default)" (!cProse.bsVerify pk alpha ad sig) failures
      match Bandersnatch.Thin.sign x alpha ad with
      | some sigP =>
        check s!"thin {tag} prose sign/verify round trip"
          (cProse.bsVerify pk alpha ad sigP && Bandersnatch.Thin.signOutput x alpha == some (cProse.bsOut sigP)
            && !T pk alpha ad sigP && !Bandersnatch.Thin.verify pk alpha (ad ++ [0]) sigP
            && !Bandersnatch.Thin.verify (Bandersnatch.Thin.publicKey (x + 1)) alpha ad sigP) failures
      | none => check s!"thin {tag} prose sign" false failures
      -- mutations, all rejected
      let flip (i : Nat) := sig.set i (sig[i]! ^^^ 1)
      check s!"thin {tag} flipped O rejected" (!T pk alpha ad (flip 0)) failures
      check s!"thin {tag} flipped R rejected" (!T pk alpha ad (flip 32)) failures
      check s!"thin {tag} flipped s rejected" (!T pk alpha ad (flip 64)) failures
      check s!"thin {tag} s + r rejected" (!T pk alpha ad
        (sig.take 64 ++ natToLE 32 (leToNat (sig.drop 64) + Bandersnatch.r))) failures
      check s!"thin {tag} other ad rejected" (!T pk alpha (ad ++ [0]) sig) failures
      check s!"thin {tag} other input rejected" (!T pk (alpha ++ [0]) ad sig) failures
      check s!"thin {tag} other key rejected" (!T (Bandersnatch.Thin.publicKey (x + 1)) alpha ad sig) failures
      check s!"thin {tag} 95 octets rejected" (!T pk alpha ad (sig.take 95)) failures
      check s!"thin {tag} IETF verifier rejects it" (!Bandersnatch.ietfVerify pk alpha ad sig) failures
    | _ => if line != "" then check s!"thin malformed line: {line}" false failures
  -- Bandersnatch Pedersen VRF (GP v0.8.1 ring VRF component): the spec's Draft 35 vectors,
  -- tag sk pk alpha ad h gamma beta blinding pk_com r ok s sb.
  for line in (← IO.FS.lines s!"{dir}/bandersnatch_pedersen.txt") do
    match line.splitOn " " with
    | [tag, sk, _pk, alpha, ad, h, gamma, beta, bl, com, pr, pok, ps, psb] =>
      let x := leToNat (unhex sk)
      let (alpha, ad) := (unhex alpha, unhex ad)
      let proof := unhex com ++ unhex pr ++ unhex pok ++ unhex ps ++ unhex psb
      match Bandersnatch.Thin.hashToCurve alpha .vectors, Bandersnatch.decode (unhex gamma),
          Bandersnatch.Pedersen.Proof.decode proof with
      | some I, some O, some p =>
        let V := fun I O ad p => Bandersnatch.Pedersen.verify I O ad p .vectors
        check s!"pedersen {tag} h" (Bandersnatch.encode I == unhex h) failures
        let (mine, b) := Bandersnatch.Pedersen.prove x I ad .vectors
        check s!"pedersen {tag} blinding" (natToLE 32 b == unhex bl) failures
        check s!"pedersen {tag} prove" (mine.encode == proof) failures
        check s!"pedersen {tag} verify" (V I O ad p) failures
        check s!"pedersen {tag} beta" (Bandersnatch.Thin.output O == unhex beta) failures
        check s!"pedersen {tag} other ad rejected" (!V I O (ad ++ [0]) p) failures
        check s!"pedersen {tag} other s rejected"
          (!V I O ad { p with s := (p.s + 1) % Bandersnatch.r }) failures
        -- prose reading (the default): other blinding base, so the vector proof fails; its own
        -- proof round-trips
        check s!"pedersen {tag} rejected under Reading.prose" (!Bandersnatch.Pedersen.verify I O ad p) failures
        match Bandersnatch.Thin.hashToCurve alpha with
        | some IP =>
          let OP := Bandersnatch.curve.smul x IP
          let (pp, _) := Bandersnatch.Pedersen.prove x IP ad
          check s!"pedersen {tag} prose prove/verify round trip"
            (Bandersnatch.Pedersen.verify IP OP ad pp && !V IP OP ad pp
              && !Bandersnatch.Pedersen.verify IP OP (ad ++ [0]) pp) failures
        | none => check s!"pedersen {tag} prose input" false failures
      | _, _, _ => check s!"pedersen {tag} decodes" false failures
    | _ => if line != "" then check s!"pedersen malformed line: {line}" false failures
  -- Draft 35's fixed points are hash_to_curve of their names: the printed coordinates (the
  -- vectors' reading) with the 48-octet Z_pad
  let h2c (s : String) := (Bandersnatch.Thin.hashToCurve s.toUTF8.toList .vectors).map Bandersnatch.curve.toAffine
  check "d35 blinding base = h2c(pedersen-blinding)"
    (h2c "pedersen-blinding" == some (Bandersnatch.curve.toAffine (Bandersnatch.Pedersen.blindingBase .vectors))) failures
  check "d35 accumulator = h2c(ring-accumulator)"
    (h2c "ring-accumulator" == some (Ring.Curve.accumulatorBase081.x, Ring.Curve.accumulatorBase081.y)) failures
  check "d35 padding = h2c(ring-padding)"
    (h2c "ring-padding" == some (Ring.Curve.padding081.x, Ring.Curve.padding081.y)) failures
  check "d35 blinding base (ring copy)"
    (h2c "pedersen-blinding" == some (Ring.Curve.blindingBase081.x, Ring.Curve.blindingBase081.y)) failures
  check "d35 Consts.v081 .vectors"
    (let k := Ring.Consts.v081 .vectors
     h2c "pedersen-blinding" == some (k.blinding.x, k.blinding.y) && h2c "ring-padding" == some (k.padding.x, k.padding.y)
       && h2c "ring-accumulator" == some (k.seed.x, k.seed.y)
       && k.label == "Bandersnatch-SHA512-ELL2-v1".toUTF8.toList) failures
  -- The prose reading (no external oracle; self-consistency only). Its expand_message_xmd is
  -- RFC 9380's, checked against RFC 9380 App. K.3: tag-free lines `msg len uniform_bytes`.
  let xmdDst := "QUUX-V01-CS02-with-expander-SHA512-256".toUTF8.toList
  let mut xmdN := 0
  for line in (← IO.FS.lines s!"{dir}/expand_message_xmd_sha512.txt") do
    match line.splitOn " " with
    | [msg, len, out] =>
      xmdN := xmdN + 1
      check s!"rfc9380 K.3 expand_message_xmd(SHA-512) {msg.take 16} {len}"
        (Bandersnatch.Thin.expandMessageXmd (Bandersnatch.Thin.zPadLen .prose) xmdDst (unhex msg) len.toNat!
          == unhex out) failures
    | _ => if line != "" then check s!"xmd malformed line: {line}" false failures
  check "rfc9380 K.3: 10 vectors" (xmdN == 10) failures
  check "prose expandMessage = RFC 9380 xmd, 96 octets, Z_pad 128"
    (Bandersnatch.Thin.expandMessage [0x0a] == Bandersnatch.Thin.expandMessageXmd 128 Bandersnatch.Thin.dst [0x0a] 96
      && Bandersnatch.Thin.expandMessage [0x0a] .vectors != Bandersnatch.Thin.expandMessage [0x0a]) failures
  -- prose fixed points: hash_to_curve of their names under the prose h2c, on the curve, in the
  -- prime subgroup, not the identity, distinct from each other and from the printed points
  let h2cP (s : String) := Bandersnatch.Thin.hashToCurve s.toUTF8.toList
  let names := ["pedersen-blinding", "ring-accumulator", "ring-padding"]
  let pts := names.filterMap h2cP
  check "prose fixed points hash to the curve" (pts.length == 3) failures
  for (n, P) in names.zip pts do
    let (x, y) := Bandersnatch.curve.toAffine P
    check s!"prose {n}: valid, in the subgroup, not the identity, encodes and decodes"
      (Bandersnatch.curve.valid P && Bandersnatch.inSubgroup P && !Bandersnatch.curve.isZero P
        && (Bandersnatch.decode (Bandersnatch.encode P)).map Bandersnatch.curve.toAffine == some (x, y)
        && Ring.Curve.onCurve ⟨x, y⟩ && Ring.Curve.inSubgroup ⟨x, y⟩) failures
    check s!"prose {n} differs from the printed point" (some (x, y) != h2c n) failures
  check "prose blinding base (Pedersen) = h2c(pedersen-blinding)"
    ((h2cP "pedersen-blinding").map Bandersnatch.curve.toAffine
      == some (Bandersnatch.curve.toAffine Bandersnatch.Pedersen.blindingBase)) failures
  let kP := Ring.Consts.v081
  check "prose Consts.v081 (default) = derived points and the \"ring-proof\" label"
    ((h2cP "pedersen-blinding").map Bandersnatch.curve.toAffine == some (kP.blinding.x, kP.blinding.y)
      && (h2cP "ring-accumulator").map Bandersnatch.curve.toAffine == some (kP.seed.x, kP.seed.y)
      && (h2cP "ring-padding").map Bandersnatch.curve.toAffine == some (kP.padding.x, kP.padding.y)
      && kP.label == "ring-proof".toUTF8.toList) failures
  check "prose fixed points pairwise distinct" ((pts.map Bandersnatch.curve.toAffine).eraseDups.length == 3) failures
  -- JIP-5 development keys = the genesis validators of the fuzzer's 0.8.0 sessions
  -- (jam-fuzzing fuzz-proto/examples/0.8.0/no_forks, Initialize, epoch mark).
  let genesis := [
    ("ff71c6c03ff88adb5ed52c9681de1629a54e702fc14729f6b50d2f0a76f185b3", "4418fb8c85bb3985394a8c2756d3643457ce614546202a2f50b093d762499ace"),
    ("dee6d555b82024f1ccf8a1e37e60fa60fd40b1958c4bb3006af78647950e1b91", "ad93247bd01307550ec7acd757ce6fb805fcf73db364063265b30a949e90d933"),
    ("9326edb21e5541717fde24ec085000b28709847b8aab1ac51f84e94b37ca1b66", "cab2b9ff25c2410fbe9b8a717abb298c716a03983c98ceb4def2087500b8e341"),
    ("0746846d17469fb2f95ef365efcab9f4e22fa1feb53111c995376be8019981cc", "f30aa5444688b3cab47697b37d5cac5707bb3289e986b19b17db437206931a8d"),
    ("151e5c8fe2b9d8a606966a79edd2f9e5db47e83947ce368ccba53bf6ba20a40b", "8b8c5d436f92ecf605421e873a99ec528761eb52a88a2f9a057b3b3003e6f32a"),
    ("2105650944fcd101621fd5bb3124c9fd191d114b7ad936c1d79d734f9f21392e", "ab0084d01534b31c1dd87c81645fd762482a90027754041ca1b56133d0466c06")]
  for (i, (bs, ed)) in (List.range 6).zip genesis do
    let k := DevKeys.dev i
    check s!"JIP-5 dev key {i}" (toHex k.bs == bs && toHex k.ed == ed) failures
  IO.println s!"signing: {sgT / 1000 / max sgN 1} µs per signature"
  IO.println s!"ed25519: {edT / 1000 / max edN 1} µs per valid signature (ZIP 215)"
  IO.println s!"bandersnatch ietf: {bsT / 1000 / max bsN 1} µs per valid signature"
  IO.println s!"bandersnatch thin: {thT / 1000 / max thN 1} µs per valid signature"
  IO.println s!"ed25519 (fast): {edTF / 1000 / max edN 1} µs per valid signature (ZIP 215)"
  IO.println s!"bandersnatch ietf (fast): {bsTF / 1000 / max bsN 1} µs per valid signature"
  IO.println s!"bandersnatch thin (fast): {thTF / 1000 / max thN 1} µs per valid signature"
  -- differential tests of the fast implementations against the reference ones
  let log := fun (msg : String) => do
    IO.eprintln s!"MISMATCH {msg}"
    failures.modify (· + 1)
  let fb ← JamCryptoTest.Fast.fieldTests 3000 log
  let db ← JamCryptoTest.Fast.bsDecodeTests 400 log
  let vb ← JamCryptoTest.Fast.bsVerifyTests 16 log
  let eb ← JamCryptoTest.Fast.edTests 40 log
  IO.println s!"fast vs reference: field {fb}, bandersnatch decode/output {db}, bandersnatch verify {vb}, ed25519 {eb} mismatches"
  let f ← failures.get
  if f == 0 then
    IO.println "all vectors pass"
    return 0
  else
    IO.eprintln s!"{f} mismatches"
    return 1
