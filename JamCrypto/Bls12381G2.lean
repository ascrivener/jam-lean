import JamCrypto.Bls12381Pairing

/-!
# The group G2 of BLS12-381

G2 is the prime-order subgroup of the twist $E' : y^2 = x^3 + 4\xi$ over
$\mathbb{F}_{q^2} = \mathbb{F}_q[u]/(u^2 + 1)$, $\xi = 1 + u$ (the BLS12-381 definition, cited by GP
v0.8.1 §3.8.2; the tower is that of `JamCrypto.Pairing`). Points are affine (`JamCrypto.Pairing.G2`)
or Jacobian (`Jac`, $(X : Y : Z)$ standing for $(X/Z^2, Y/Z^3)$, $Z = 0$ the identity).

The pairing module only decodes fixed points; this module adds the group law, scalar
multiplication, the subgroup check and the compressed encoding, which BLS signatures need.

Octet encodings are the zcash BLS12-381 ones: an $\mathbb{F}_{q^2}$ element $c_0 + c_1 u$ is its two
48-octet big-endian coordinates, $c_1$ first; the three high bits of the first octet are the flags
*compressed*, *infinity* and *y is the lexicographically largest of $\pm y$* (compressed form
only). $\mathbb{F}_{q^2}$ elements are ordered lexicographically by $(c_1, c_0)$.
-/

namespace JamCrypto.G2

open JamCrypto JamCrypto.Pairing

/-- $b' = 4\xi = 4 + 4u$, the twist's constant. -/
def b' : Fq2 := Fq2.mulXi ⟨4, 0⟩

/-- The identity. -/
def Aff.zero : G2 := ⟨Fq2.zero, Fq2.zero, true⟩

/-- On the twist $E'$ (the identity counts). -/
def onCurve (p : G2) : Bool := p.inf || p.y.sq == (p.x.sq.mul p.x).add b'

/-- $-P$. -/
def Aff.neg (p : G2) : G2 := if p.inf then p else { p with y := p.y.neg }

/-- A Jacobian point over $\mathbb{F}_{q^2}$; $Z = 0$ is the identity. -/
structure Jac where
  x : Fq2
  y : Fq2
  z : Fq2
  deriving Inhabited, BEq, Repr

def Jac.zero : Jac := ⟨Fq2.one, Fq2.one, Fq2.zero⟩

def Jac.isZero (p : Jac) : Bool := p.z.isZero

def Aff.toJac (p : G2) : Jac := if p.inf then Jac.zero else ⟨p.x, p.y, Fq2.one⟩

/-- $(X/Z^2, Y/Z^3)$. -/
def Jac.toAff (p : Jac) : G2 :=
  if p.z.isZero then Aff.zero else
  let zi := p.z.inv
  let zi2 := zi.sq
  ⟨p.x.mul zi2, p.y.mul (zi2.mul zi), false⟩

/-- Doubling on $y^2 = x^3 + b$ ($a = 0$), in Jacobian coordinates:
    $A = X^2$, $B = Y^2$, $C = B^2$, $D = 2((X + B)^2 - A - C)$, $E = 3A$,
    $X' = E^2 - 2D$, $Y' = E(D - X') - 8C$, $Z' = 2YZ$. -/
def dbl (p : Jac) : Jac :=
  if p.isZero || p.y.isZero then Jac.zero else
  let a := p.x.sq
  let b := p.y.sq
  let c := b.sq
  let t := ((p.x.add b).sq.sub a).sub c
  let d := t.add t
  let e := (a.add a).add a
  let x3 := e.sq.sub (d.add d)
  let c8 := let c2 := c.add c; let c4 := c2.add c2; c4.add c4
  let y3 := (e.mul (d.sub x3)).sub c8
  let z3 := let yz := p.y.mul p.z; yz.add yz
  ⟨x3, y3, z3⟩

/-- Addition in Jacobian coordinates: $U_1 = X_1 Z_2^2$, $U_2 = X_2 Z_1^2$, $S_1 = Y_1 Z_2^3$,
    $S_2 = Y_2 Z_1^3$; equal $U$ means doubling ($S_1 = S_2$) or the identity; otherwise with
    $H = U_2 - U_1$, $R = S_2 - S_1$: $X_3 = R^2 - H^3 - 2 U_1 H^2$,
    $Y_3 = R(U_1 H^2 - X_3) - S_1 H^3$, $Z_3 = H Z_1 Z_2$. -/
def add (p q : Jac) : Jac :=
  if p.isZero then q else if q.isZero then p else
  let z1z1 := p.z.sq
  let z2z2 := q.z.sq
  let u1 := p.x.mul z2z2
  let u2 := q.x.mul z1z1
  let s1 := p.y.mul (q.z.mul z2z2)
  let s2 := q.y.mul (p.z.mul z1z1)
  if u1 == u2 then
    if s1 == s2 then dbl p else Jac.zero
  else
  let h := u2.sub u1
  let r := s2.sub s1
  let hh := h.sq
  let hhh := h.mul hh
  let v := u1.mul hh
  let x3 := (r.sq.sub hhh).sub (v.add v)
  let y3 := (r.mul (v.sub x3)).sub (s1.mul hhh)
  let z3 := h.mul (p.z.mul q.z)
  ⟨x3, y3, z3⟩

def Jac.neg (p : Jac) : Jac := { p with y := p.y.neg }

/-- $[k]P$, by double-and-add over the bits of $k$, most significant first. -/
def smul (p : Jac) (k : Nat) : Jac := Id.run do
  let mut acc := Jac.zero
  let n := k.log2 + 1
  for i in [0:n] do
    acc := dbl acc
    if (k >>> (n - 1 - i)) % 2 == 1 then acc := add acc p
  return acc

/-- Equality of points, whatever their Jacobian representatives. -/
def Jac.eq (p q : Jac) : Bool :=
  if p.isZero || q.isZero then p.isZero && q.isZero else
  let z1z1 := p.z.sq
  let z2z2 := q.z.sq
  p.x.mul z2z2 == q.x.mul z1z1 && p.y.mul (q.z.mul z2z2) == q.y.mul (p.z.mul z1z1)

/-- The standard generator of G2 (the BLS12-381 definition). -/
def gen : G2 :=
  { x := ⟨0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8,
          0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e⟩,
    y := ⟨0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801,
          0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be⟩ }

/-- In the prime-order subgroup: $[r]P$ is the identity (and $P$ is on the twist). -/
def inSubgroup (p : G2) : Bool := onCurve p && (p.inf || (smul (Aff.toJac p) Fr.R).isZero)

/-! ## Square roots in $\mathbb{F}_{q^2}$ -/

/-- $x^{(q+1)/4}$ in $\mathbb{F}_q$, a square root of $x$ when one exists ($q \equiv 3 \pmod 4$). -/
def sqrtFq (x : Nat) : Option Nat :=
  let y := Field.powMod x ((Fq.P + 1) / 4) Fq.P
  if Fq.sq y == x % Fq.P then some y else none

/-- A square root in $\mathbb{F}_{q^2}$, when one exists. With $a = a_0 + a_1 u$ and norm
    $n = a_0^2 + a_1^2 = \alpha^2$ ($\alpha \in \mathbb{F}_q$, which exists whenever $a$ is a square): a root is
    $x_0 + x_1 u$ with $x_0^2 = (a_0 + \alpha)/2$ (or $(a_0 - \alpha)/2$ when that is not a square) and
    $x_1 = a_1 / (2 x_0)$; for $x_0 = 0$, $x = \sqrt{-a_0}\,u$. The result is checked by squaring, so
    `some x` always has $x^2 = a$. -/
def sqrt (a : Fq2) : Option Fq2 := do
  let alpha ← sqrtFq (Fq.add (Fq.sq a.a) (Fq.sq a.b))
  let half := Fq.inv 2
  let cand (s : Nat) : Option Fq2 := do
    let x0 ← sqrtFq (Fq.mul (Fq.add a.a s) half)
    let x : Fq2 :=
      if x0 == 0 then ⟨0, (sqrtFq (Fq.neg a.a)).getD 0⟩
      else ⟨x0, Fq.mul a.b (Fq.inv (Fq.add x0 x0))⟩
    if x.sq == a then some x else none
  match cand alpha with
  | some x => some x
  | none => cand (Fq.neg alpha)

/-! ## Encodings -/

/-- $y$ is the lexicographically largest of $\pm y$: compare $c_1$, then $c_0$, with their
    negations (`largest` of the zcash encoding). -/
def lexLargest (y : Fq2) : Bool :=
  if y.b != 0 then y.b > (Fq.P - 1) / 2 else y.a > (Fq.P - 1) / 2

/-- The compressed 96-octet zcash encoding: $x = c_0 + c_1 u$ as $c_1 \| c_0$ with the flags. -/
def compress (p : G2) : List UInt8 :=
  if p.inf then 0xc0 :: List.replicate 95 0 else
  let bs := Field.toBE 48 p.x.b ++ Field.toBE 48 p.x.a
  let flags : UInt8 := 0x80 ||| (if lexLargest p.y then 0x20 else 0)
  match bs with
  | b :: rest => (b ||| flags) :: rest
  | [] => []

/-- The uncompressed 192-octet zcash encoding ($x_1, x_0, y_1, y_0$). -/
def encodeUncompressed (p : G2) : List UInt8 :=
  if p.inf then 0x40 :: List.replicate 191 0 else
  Field.toBE 48 p.x.b ++ Field.toBE 48 p.x.a ++ Field.toBE 48 p.y.b ++ Field.toBE 48 p.y.a

/-- The compressed 96-octet zcash encoding, decoded and checked to be in G2. Rejected: a wrong
    length, the compression flag clear, an identity with other bits set, a coordinate not below
    $q$, an $x$ with no point on the twist, and a point outside the prime-order subgroup. -/
def decompress (bs : List UInt8) : Option G2 := do
  match bs with
  | [] => none
  | b0 :: tl =>
    if bs.length != 96 then none
    if b0 &&& 0x80 == 0 then none
    let inf := b0 &&& 0x40 != 0
    let big := b0 &&& 0x20 != 0
    let x1 := Field.ofBE ((b0 &&& 0x1f) :: tl.take 47)
    let x0 := Field.ofBE (tl.drop 47)
    if inf then
      if big || x0 != 0 || x1 != 0 then none else some Aff.zero
    else
    if x0 ≥ Fq.P || x1 ≥ Fq.P then none
    let x : Fq2 := ⟨x0, x1⟩
    let y ← sqrt ((x.sq.mul x).add b')
    let y := if lexLargest y == big then y else y.neg
    let p : G2 := ⟨x, y, false⟩
    if inSubgroup p then some p else none

end JamCrypto.G2
