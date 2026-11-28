import JAM.Sha256
import JamCrypto.Bls12381G2

/-!
# Hashing to BLS12-381 (RFC 9380)

GP v0.8.1 §3.8.2 cites BLS signatures on BLS12-381 for the Beefy commitment (§18). A BLS signature
hashes its message to a curve point. This module implements RFC 9380 for the two BLS12-381 suites
it defines (§8.8):

* `BLS12381G1_XMD:SHA-256_SSWU_RO_` (`hashToG1`), onto G1;
* `BLS12381G2_XMD:SHA-256_SSWU_RO_` (`hashToG2`), onto G2;

each the composition of RFC 9380 §3 (`hash_to_curve`): `expand_message_xmd` with SHA-256 (§5.3.1,
`JAM.Sha256.hash`), `hash_to_field` (§5.2) with $L = 64$ and two field elements, the simplified SWU
map to an isogenous curve $E'$ (§6.6.2) followed by the isogeny to $E$ (§6.6.3, Appendices E.2 and
E.3), point addition, and cofactor clearing by $h_{\mathit{eff}}$ (§7). Which suite and which
domain separation tag the Beefy signature uses is fixed by the scheme the paper cites (ePrint
2022/1611), not here.

The isogeny constants are those of RFC 9380 Appendices E.2 and E.3, extracted from the RFC's text
by `JamCryptoTest/generator/rfc9380`. Tested in `cryptotest` against RFC 9380 Appendices K.1, J.9.1
and J.10.1, intermediate values included.
-/

namespace JamCrypto.H2C

open JamCrypto JamCrypto.Pairing

/-! ## `expand_message_xmd` (RFC 9380 §5.3.1) -/

/-- $\mathrm{strxor}$: octet-wise exclusive or of two strings of equal length. -/
def strxor (a b : List UInt8) : List UInt8 := List.zipWith (· ^^^ ·) a b

/-- `expand_message_xmd(msg, DST, len_in_bytes)` (RFC 9380 §5.3.1) for a hash `H` with
    `bIn`-octet output and `sIn`-octet input blocks. `none` where the RFC aborts:
    $\ell = \lceil \mathit{len} / b \rceil > 255$, $\mathit{len} > 65535$, or a DST longer than 255
    octets (§5.3.3 leaves shortening a long DST to the caller). -/
def expandMessageXmd (H : List UInt8 → List UInt8) (bIn sIn : Nat) (dst msg : List UInt8)
    (len : Nat) : Option (List UInt8) :=
  let ell := (len + bIn - 1) / bIn
  if ell > 255 || len > 65535 || dst.length > 255 then none else
  let dstPrime := dst ++ [UInt8.ofNat dst.length]
  let zPad := List.replicate sIn 0
  let libStr := [UInt8.ofNat (len / 256), UInt8.ofNat (len % 256)]
  let b0 := H (zPad ++ msg ++ libStr ++ [0] ++ dstPrime)
  let b1 := H (b0 ++ [1] ++ dstPrime)
  -- b_i = H(strxor(b_0, b_(i-1)) || I2OSP(i, 1) || DST_prime), i = 2..ell
  let (_, bs) := (List.range (ell - 1)).foldl
    (fun (prev, acc) j =>
      let bi := H (strxor b0 prev ++ [UInt8.ofNat (j + 2)] ++ dstPrime)
      (bi, acc ++ bi))
    (b1, b1)
  some (bs.take len)

/-- `expand_message_xmd` with SHA-256 ($b = 32$, $s = 64$ octets), the expansion of both suites. -/
def xmdSha256 (dst msg : List UInt8) (len : Nat) : Option (List UInt8) :=
  expandMessageXmd JAM.Sha256.hash 32 64 dst msg len

/-! ## `hash_to_field` (RFC 9380 §5.2), $L = 64$ -/

/-- $L = \lceil (\lceil \log_2 p \rceil + k) / 8 \rceil = \lceil (381 + 128) / 8 \rceil = 64$. -/
def L : Nat := 64

/-- `hash_to_field(msg, count)` over $\mathbb{F}_p$ ($m = 1$): `count` elements
    $\mathrm{OS2IP}(\mathit{tv}) \bmod p$ of the expanded octets, $L$ octets each. -/
def hashToFp (dst msg : List UInt8) (count : Nat) : Option (List Nat) := do
  let u ← xmdSha256 dst msg (count * L)
  return (List.range count).map fun i => Field.ofBE ((u.drop (L * i)).take L) % Fq.P

/-- `hash_to_field(msg, count)` over $\mathbb{F}_{p^2}$ ($m = 2$): element $i$ is
    $(e_0, e_1)$ from the octets at offsets $L \cdot 2i$ and $L \cdot (2i + 1)$. -/
def hashToFp2 (dst msg : List UInt8) (count : Nat) : Option (List Fq2) := do
  let u ← xmdSha256 dst msg (count * 2 * L)
  let e (j : Nat) : Nat := Field.ofBE ((u.drop (L * j)).take L) % Fq.P
  return (List.range count).map fun i => ⟨e (2 * i), e (2 * i + 1)⟩

/-! ## The field operations the maps use -/

/-- The operations of a field $F$ that the simplified SWU map and the isogeny use. -/
structure Ops (F : Type) where
  zero : F
  one : F
  add : F → F → F
  sub : F → F → F
  mul : F → F → F
  neg : F → F
  /-- $\mathrm{inv0}$: the inverse, with $\mathrm{inv0}(0) = 0$ (RFC 9380 §4). -/
  inv0 : F → F
  /-- A square root, when one exists. -/
  sqrt : F → Option F
  /-- $\mathrm{sgn0}$ (RFC 9380 §4.1). -/
  sgn0 : F → Bool
  eq : F → F → Bool

/-- $\mathbb{F}_p$: `sgn0(x) = x mod 2` (§4.1, $m = 1$). -/
def opsFp : Ops Nat where
  zero := 0
  one := 1
  add := Fq.add
  sub := Fq.sub
  mul := Fq.mul
  neg := Fq.neg
  inv0 := Fq.inv
  sqrt := G2.sqrtFq
  sgn0 x := x % 2 == 1
  eq := (· == ·)

/-- $\mathbb{F}_{p^2}$ with basis $(1, I)$: `sgn0` as `sgn0_m_eq_2` (§4.1). -/
def opsFp2 : Ops Fq2 where
  zero := Fq2.zero
  one := Fq2.one
  add := Fq2.add
  sub := Fq2.sub
  mul := Fq2.mul
  neg := Fq2.neg
  inv0 := Fq2.inv
  sqrt := G2.sqrt
  sgn0 x := x.a % 2 == 1 || (x.a == 0 && x.b % 2 == 1)
  eq := (· == ·)

/-! ## Simplified SWU (RFC 9380 §6.6.2) and the isogeny (§6.6.3) -/

/-- `map_to_curve_simple_swu(u)` (RFC 9380 §6.6.2) onto $y^2 = x^3 + A x + B$ with the constant
    $Z$, following the RFC's operations 1–10:
    $\mathit{tv}_1 = \mathrm{inv0}(Z^2 u^4 + Z u^2)$; $x_1 = (-B/A)(1 + \mathit{tv}_1)$, or $B / (Z A)$ when
    $\mathit{tv}_1 = 0$; $x_2 = Z u^2 x_1$; $x = x_1$ when $g(x_1)$ is square and $x_2$ otherwise,
    $y = \sqrt{g(x)}$; then $y$ is negated unless $\mathrm{sgn0}(u) = \mathrm{sgn0}(y)$. `none` only if no
    square root is found, which the RFC's conditions on $Z$ rule out. -/
def sswu {F : Type} (o : Ops F) (A B Z u : F) : Option (F × F) := do
  let g (x : F) : F := o.add (o.mul (o.mul x x) x) (o.add (o.mul A x) B)
  let u2 := o.mul u u
  let zu2 := o.mul Z u2
  let tv1 := o.inv0 (o.add (o.mul zu2 zu2) zu2)
  let x1 :=
    if o.eq tv1 o.zero then o.mul B (o.inv0 (o.mul Z A))
    else o.mul (o.neg (o.mul B (o.inv0 A))) (o.add o.one tv1)
  let gx1 := g x1
  let x2 := o.mul zu2 x1
  let (x, y) ← match o.sqrt gx1 with
    | some y => some (x1, y)
    | none => (o.sqrt (g x2)).map fun y => (x2, y)
  let y := if o.sgn0 u != o.sgn0 y then o.neg y else y
  return (x, y)

/-- $c_0 + c_1 t + \dots + c_n t^n$ by Horner's rule (coefficients lowest degree first). -/
def horner {F : Type} (o : Ops F) (cs : Array F) (t : F) : F :=
  cs.foldr (fun c acc => o.add (o.mul acc t) c) o.zero

/-- `iso_map` (RFC 9380 §6.6.3): $x = x_{num}(x') / x_{den}(x')$, $y = y' \cdot y_{num}(x') / y_{den}(x')$,
    with monic denominators whose leading 1 is implicit in the coefficient arrays. `none` (the
    identity, as the RFC requires) when a denominator vanishes. -/
def isoMap {F : Type} (o : Ops F) (xNum xDen yNum yDen : Array F) (p : F × F) : Option (F × F) :=
  let (x', y') := p
  let xd := horner o (xDen.push o.one) x'
  let yd := horner o (yDen.push o.one) x'
  if o.eq xd o.zero || o.eq yd o.zero then none else
  some (o.mul (horner o xNum x') (o.inv0 xd), o.mul y' (o.mul (horner o yNum x') (o.inv0 yd)))

/-! ## `BLS12381G1_XMD:SHA-256_SSWU_RO_` (RFC 9380 §8.8.1) -/

namespace G1Suite

/-- $A'$ of $E' : y'^2 = x'^3 + A' x' + B'$ (§8.8.1). -/
def A' : Nat := 0x144698a3b8e9433d693a02c96d4982b0ea985383ee66a8d8e8981aefd881ac98936f8da0e0f97f5cf428082d584c1d
/-- $B'$ (§8.8.1). -/
def B' : Nat := 0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070a0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0
/-- $Z = 11$ (§8.8.1). -/
def Z : Nat := 11
/-- $h_{\mathit{eff}}$ (§8.8.1). -/
def hEff : Nat := 0xd201000000010001

/-- $k_{(1,0)}, \ldots, k_{(1,11)}$, the coefficients of $x_{num}$, lowest degree first (RFC 9380 Appendix E.2). -/
def xNum : Array Nat := #[
  0x11a05f2b1e833340b809101dd99815856b303e88a2d7005ff2627b56cdb4e2c85610c2d5f2e62d6eaeac1662734649b7,
  0x17294ed3e943ab2f0588bab22147a81c7c17e75b2f6a8417f565e33c70d1e86b4838f2a6f318c356e834eef1b3cb83bb,
  0xd54005db97678ec1d1048c5d10a9a1bce032473295983e56878e501ec68e25c958c3e3d2a09729fe0179f9dac9edcb0,
  0x1778e7166fcc6db74e0609d307e55412d7f5e4656a8dbf25f1b33289f1b330835336e25ce3107193c5b388641d9b6861,
  0xe99726a3199f4436642b4b3e4118e5499db995a1257fb3f086eeb65982fac18985a286f301e77c451154ce9ac8895d9,
  0x1630c3250d7313ff01d1201bf7a74ab5db3cb17dd952799b9ed3ab9097e68f90a0870d2dcae73d19cd13c1c66f652983,
  0xd6ed6553fe44d296a3726c38ae652bfb11586264f0f8ce19008e218f9c86b2a8da25128c1052ecaddd7f225a139ed84,
  0x17b81e7701abdbe2e8743884d1117e53356de5ab275b4db1a682c62ef0f2753339b7c8f8c8f475af9ccb5618e3f0c88e,
  0x80d3cf1f9a78fc47b90b33563be990dc43b756ce79f5574a2c596c928c5d1de4fa295f296b74e956d71986a8497e317,
  0x169b1f8e1bcfa7c42e0c37515d138f22dd2ecb803a0c5c99676314baf4bb1b7fa3190b2edc0327797f241067be390c9e,
  0x10321da079ce07e272d8ec09d2565b0dfa7dccdde6787f96d50af36003b14866f69b771f8c285decca67df3f1605fb7b,
  0x6e08c248e260e70bd1e962381edee3d31d79d7e22c837bc23c0bf1bc24c6b68c24b1b80b64d391fa9c8ba2e8ba2d229]

/-- $k_{(2,0)}, \ldots, k_{(2,9)}$ of $x_{den}$ (monic of degree 10; the leading 1 is implicit). -/
def xDen : Array Nat := #[
  0x8ca8d548cff19ae18b2e62f4bd3fa6f01d5ef4ba35b48ba9c9588617fc8ac62b558d681be343df8993cf9fa40d21b1c,
  0x12561a5deb559c4348b4711298e536367041e8ca0cf0800c0126c2588c48bf5713daa8846cb026e9e5c8276ec82b3bff,
  0xb2962fe57a3225e8137e629bff2991f6f89416f5a718cd1fca64e00b11aceacd6a3d0967c94fedcfcc239ba5cb83e19,
  0x3425581a58ae2fec83aafef7c40eb545b08243f16b1655154cca8abc28d6fd04976d5243eecf5c4130de8938dc62cd8,
  0x13a8e162022914a80a6f1d5f43e7a07dffdfc759a12062bb8d6b44e833b306da9bd29ba81f35781d539d395b3532a21e,
  0xe7355f8e4e667b955390f7f0506c6e9395735e9ce9cad4d0a43bcef24b8982f7400d24bc4228f11c02df9a29f6304a5,
  0x772caacf16936190f3e0c63e0596721570f5799af53a1894e2e073062aede9cea73b3538f0de06cec2574496ee84a3a,
  0x14a7ac2a9d64a8b230b3f5b074cf01996e7f63c21bca68a81996e1cdf9822c580fa5b9489d11e2d311f7d99bbdcc5a5e,
  0xa10ecf6ada54f825e920b3dafc7a3cce07f8d1d7161366b74100da67f39883503826692abba43704776ec3a79a1d641,
  0x95fc13ab9e92ad4476d6e3eb3a56680f682b4ee96f7d03776df533978f31c1593174e4b4b7865002d6384d168ecdd0a]

/-- $k_{(3,0)}, \ldots, k_{(3,15)}$ of $y_{num}$. -/
def yNum : Array Nat := #[
  0x90d97c81ba24ee0259d1f094980dcfa11ad138e48a869522b52af6c956543d3cd0c7aee9b3ba3c2be9845719707bb33,
  0x134996a104ee5811d51036d776fb46831223e96c254f383d0f906343eb67ad34d6c56711962fa8bfe097e75a2e41c696,
  0xcc786baa966e66f4a384c86a3b49942552e2d658a31ce2c344be4b91400da7d26d521628b00523b8dfe240c72de1f6,
  0x1f86376e8981c217898751ad8746757d42aa7b90eeb791c09e4a3ec03251cf9de405aba9ec61deca6355c77b0e5f4cb,
  0x8cc03fdefe0ff135caf4fe2a21529c4195536fbe3ce50b879833fd221351adc2ee7f8dc099040a841b6daecf2e8fedb,
  0x16603fca40634b6a2211e11db8f0a6a074a7d0d4afadb7bd76505c3d3ad5544e203f6326c95a807299b23ab13633a5f0,
  0x4ab0b9bcfac1bbcb2c977d027796b3ce75bb8ca2be184cb5231413c4d634f3747a87ac2460f415ec961f8855fe9d6f2,
  0x987c8d5333ab86fde9926bd2ca6c674170a05bfe3bdd81ffd038da6c26c842642f64550fedfe935a15e4ca31870fb29,
  0x9fc4018bd96684be88c9e221e4da1bb8f3abd16679dc26c1e8b6e6a1f20cabe69d65201c78607a360370e577bdba587,
  0xe1bba7a1186bdb5223abde7ada14a23c42a0ca7915af6fe06985e7ed1e4d43b9b3f7055dd4eba6f2bafaaebca731c30,
  0x19713e47937cd1be0dfd0b8f1d43fb93cd2fcbcb6caf493fd1183e416389e61031bf3a5cce3fbafce813711ad011c132,
  0x18b46a908f36f6deb918c143fed2edcc523559b8aaf0c2462e6bfe7f911f643249d9cdf41b44d606ce07c8a4d0074d8e,
  0xb182cac101b9399d155096004f53f447aa7b12a3426b08ec02710e807b4633f06c851c1919211f20d4c04f00b971ef8,
  0x245a394ad1eca9b72fc00ae7be315dc757b3b080d4c158013e6632d3c40659cc6cf90ad1c232a6442d9d3f5db980133,
  0x5c129645e44cf1102a159f748c4a3fc5e673d81d7e86568d9ab0f5d396a7ce46ba1049b6579afb7866b1e715475224b,
  0x15e6be4e990f03ce4ea50b3b42df2eb5cb181d8f84965a3957add4fa95af01b2b665027efec01c7704b456be69c8b604]

/-- $k_{(4,0)}, \ldots, k_{(4,14)}$ of $y_{den}$ (monic of degree 15; the leading 1 is implicit). -/
def yDen : Array Nat := #[
  0x16112c4c3a9c98b252181140fad0eae9601a6de578980be6eec3232b5be72e7a07f3688ef60c206d01479253b03663c1,
  0x1962d75c2381201e1a0cbd6c43c348b885c84ff731c4d59ca4a10356f453e01f78a4260763529e3532f6102c2e49a03d,
  0x58df3306640da276faaae7d6e8eb15778c4855551ae7f310c35a5dd279cd2eca6757cd636f96f891e2538b53dbf67f2,
  0x16b7d288798e5395f20d23bf89edb4d1d115c5dbddbcd30e123da489e726af41727364f2c28297ada8d26d98445f5416,
  0xbe0e079545f43e4b00cc912f8228ddcc6d19c9f0f69bbb0542eda0fc9dec916a20b15dc0fd2ededda39142311a5001d,
  0x8d9e5297186db2d9fb266eaac783182b70152c65550d881c5ecd87b6f0f5a6449f38db9dfa9cce202c6477faaf9b7ac,
  0x166007c08a99db2fc3ba8734ace9824b5eecfdfa8d0cf8ef5dd365bc400a0051d5fa9c01a58b1fb93d1a1399126a775c,
  0x16a3ef08be3ea7ea03bcddfabba6ff6ee5a4375efa1f4fd7feb34fd206357132b920f5b00801dee460ee415a15812ed9,
  0x1866c8ed336c61231a1be54fd1d74cc4f9fb0ce4c6af5920abc5750c4bf39b4852cfe2f7bb9248836b233d9d55535d4a,
  0x167a55cda70a6e1cea820597d94a84903216f763e13d87bb5308592e7ea7d4fbc7385ea3d529b35e346ef48bb8913f55,
  0x4d2f259eea405bd48f010a01ad2911d9c6dd039bb61a6290e591b36e636a5c871a5c29f4f83060400f8b49cba8f6aa8,
  0xaccbb67481d033ff5852c1e48c50c477f94ff8aefce42d28c0f9a88cea7913516f968986f7ebbea9684b529e2561092,
  0xad6b9514c767fe3c3613144b45f1496543346d98adf02267d5ceef9a00d9b8693000763e3b90ac11e99b138573345cc,
  0x2660400eb2e4f3b628bdd0d53cd76f2bf565b94e72927c1cb748df27942480e420517bd8714cc80d1fadc1326ed06f7,
  0xe0fa1d816ddc03e6b24255e0d7819c171c40f65e273b853324efcd6356caa205ca2f570f13497804415473a1d634b8f]

end G1Suite

/-- `map_to_curve` of the G1 suite: simplified SWU onto $E'$, then the 11-isogeny to $E$ (the
    identity when the isogeny's denominator vanishes). -/
def mapToG1 (u : Nat) : Option G1.Aff := do
  let p ← sswu opsFp G1Suite.A' G1Suite.B' G1Suite.Z u
  return match isoMap opsFp G1Suite.xNum G1Suite.xDen G1Suite.yNum G1Suite.yDen p with
    | some (x, y) => ⟨x, y, false⟩
    | none => ⟨0, 0, true⟩

/-- `hash_to_curve(msg)` for `BLS12381G1_XMD:SHA-256_SSWU_RO_` with domain separation tag `dst`
    (RFC 9380 §3): $u = \mathrm{hash\_to\_field}(\mathit{msg}, 2)$, $Q_i = \mathrm{map\_to\_curve}(u_i)$,
    $P = h_{\mathit{eff}} \cdot (Q_0 + Q_1)$. -/
def hashToG1 (dst msg : List UInt8) : Option G1.Aff := do
  let us ← hashToFp dst msg 2
  let q0 ← mapToG1 (us.getD 0 0)
  let q1 ← mapToG1 (us.getD 1 0)
  return (G1.smul (G1.addJ q0.toJac q1.toJac) G1Suite.hEff).toAff

/-! ## `BLS12381G2_XMD:SHA-256_SSWU_RO_` (RFC 9380 §8.8.2) -/

namespace G2Suite

/-- $A' = 240 I$ (§8.8.2). -/
def A' : Fq2 := ⟨0, 240⟩
/-- $B' = 1012 (1 + I)$ (§8.8.2). -/
def B' : Fq2 := ⟨1012, 1012⟩
/-- $Z = -(2 + I)$ (§8.8.2). -/
def Z : Fq2 := ⟨Fq.neg 2, Fq.neg 1⟩
/-- $h_{\mathit{eff}}$ (§8.8.2). -/
def hEff : Nat := 0xbc69f08f2ee75b3584c6a0ea91b352888e2a8e9145ad7689986ff031508ffe1329c2f178731db956d82bf015d1212b02ec0ec69d7477c1ae954cbc06689f6a359894c0adebbf6b4e8020005aaa95551

/-- $k_{(1,0)}, \ldots, k_{(1,3)}$, the coefficients of $x_{num}$, lowest degree first (RFC 9380 Appendix E.3); each is $c_0 + c_1 I$. -/
def xNum : Array Fq2 := #[
  ⟨0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6,
   0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6⟩,
  ⟨0x0,
   0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71a⟩,
  ⟨0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71e,
   0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063fcd104635a790520c0a395554e5c6aaaa9354ffffffffe38d⟩,
  ⟨0x171d6541fa38ccfaed6dea691f5fb614cb14b4e7f4e810aa22d6108f142b85757098e38d0f671c7188e2aaaaaaaa5ed1,
   0x0⟩]

/-- $k_{(2,0)}, k_{(2,1)}$ of $x_{den}$ (monic of degree 2; the leading 1 is implicit). -/
def xDen : Array Fq2 := #[
  ⟨0x0,
   0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa63⟩,
  ⟨0xc,
   0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa9f⟩]

/-- $k_{(3,0)}, \ldots, k_{(3,3)}$ of $y_{num}$. -/
def yNum : Array Fq2 := #[
  ⟨0x1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649bf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706,
   0x1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649bf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706⟩,
  ⟨0x0,
   0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97be⟩,
  ⟨0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71c,
   0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063fcd104635a790520c0a395554e5c6aaaa9354ffffffffe38f⟩,
  ⟨0x124c9ad43b6cf79bfbf7043de3811ad0761b0f37a1e26286b0e977c69aa274524e79097a56dc4bd9e1b371c71c718b10,
   0x0⟩]

/-- $k_{(4,0)}, \ldots, k_{(4,2)}$ of $y_{den}$ (monic of degree 3; the leading 1 is implicit). -/
def yDen : Array Fq2 := #[
  ⟨0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb,
   0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb⟩,
  ⟨0x0,
   0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa9d3⟩,
  ⟨0x12,
   0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa99⟩]

end G2Suite

/-- `map_to_curve` of the G2 suite: simplified SWU onto $E'$, then the 3-isogeny to $E$ (the
    identity when the isogeny's denominator vanishes). -/
def mapToG2 (u : Fq2) : Option G2 := do
  let p ← sswu opsFp2 G2Suite.A' G2Suite.B' G2Suite.Z u
  return match isoMap opsFp2 G2Suite.xNum G2Suite.xDen G2Suite.yNum G2Suite.yDen p with
    | some (x, y) => ⟨x, y, false⟩
    | none => G2.Aff.zero

/-- `hash_to_curve(msg)` for `BLS12381G2_XMD:SHA-256_SSWU_RO_` with domain separation tag `dst`
    (RFC 9380 §3): $u = \mathrm{hash\_to\_field}(\mathit{msg}, 2)$, $Q_i = \mathrm{map\_to\_curve}(u_i)$,
    $P = h_{\mathit{eff}} \cdot (Q_0 + Q_1)$. -/
def hashToG2 (dst msg : List UInt8) : Option G2 := do
  let us ← hashToFp2 dst msg 2
  let q0 ← mapToG2 (us.getD 0 Fq2.zero)
  let q1 ← mapToG2 (us.getD 1 Fq2.zero)
  return (G2.smul (G2.add (G2.Aff.toJac q0) (G2.Aff.toJac q1)) G2Suite.hEff).toAff

end JamCrypto.H2C
