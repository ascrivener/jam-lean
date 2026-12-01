import JamCrypto.Edwards
import JAM.Sha512

/-!
# Bandersnatch: the curve, point encoding and the Elligator 2 map

The Bandersnatch curve (eprint 2021/1152) over the BLS12-381 scalar field $\mathbb{F}_q$, as the
VRF spec's Draft 35 (cited by GP v0.8.1) and arkworks use it, and what the Thin and Pedersen VRFs
(`ThinVrf`, `PedersenVrf`) build on:

* points: $y$ little-endian (must be $< q$), the top bit of the last octet set iff $x > (q - 1)/2$
  (the top bit is ignored when $x = 0$); decoded points must lie in the prime-order subgroup;
* the arkworks Elligator 2 map $\mathbb{F}_q \to$ curve, whose sign choice is "y odd for the first
  candidate", which the Draft 35 hash to curve (`Thin.hashToCurve`) uses.

(The IETF VRF of GP v0.8.0, which also lived here, was removed on 2026-12-01.)
-/

namespace JamCrypto.Bandersnatch

open JamCrypto.Modular

/-- The base field order $q$ (the BLS12-381 scalar field). -/
def q : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- The prime subgroup order $r$. -/
def r : Nat := 0x1cfb69d4ca675f520cce760202687600ff8f87007419047174fd06b52876e7e1

/-- Bandersnatch in twisted Edwards form: $a = -5$. -/
def curve : Curve :=
  { p := q, a := q - 5,
    d := 45022363124591815672509500913686876175488063829319466900776701791074614335719 }

/-- The prime subgroup generator. -/
def G : Point :=
  curve.ofAffine 18886178867200960497001835917649091219057080094937609519140440539760939937304
    19188667384257783945677642223292697773471335439753913231509108946878080696678

/-- $\sqrt{n}$ in $\mathbb{F}_q$: $q - 1 = 2^{32} \cdot t$, and 7 is a non-residue. -/
def sqrt (n : Nat) : Option Nat :=
  sqrtTS q 32 12208678567578594777604504606729831043093128246378069236549469339647 7 n

/-- The 32-octet encoding of a valid point. -/
def encode (P : Point) : List UInt8 :=
  let (x, y) := curve.toAffine P
  natToLE 32 (y + (if x > (q - 1) / 2 then 2 ^ 255 else 0))

/-- The point a 32-octet encoding stands for, on the curve but not necessarily in the subgroup. -/
def decodeOnCurve (bs : List UInt8) : Option Point := do
  guard (bs.length == 32)
  let n := leToNat bs
  let negative := n / 2 ^ 255 == 1
  let y := n % 2 ^ 255
  guard (y < q)
  let y2 := y * y % q
  let den := subMod curve.a (curve.d * y2 % q) q
  guard (den != 0)
  let x ← sqrt (subMod 1 y2 q * invMod den q % q)
  let small := min x (subMod 0 x q)
  let large := max x (subMod 0 x q)
  return curve.ofAffine (if negative then large else small) y

/-- A point of the prime-order subgroup: $[r]P = 0$, checked as $[r - 1]P = -P$ so that no step of the
    multiplication is exceptional. -/
def inSubgroup (P : Point) : Bool := curve.eq (curve.smul (r - 1) P) (curve.neg P)

/-- string_to_point: the subgroup point a 32-octet encoding stands for. -/
def decode (bs : List UInt8) : Option Point := do
  let P ← decodeOnCurve bs
  guard (inSubgroup P)
  return P

/-- Montgomery-form constants of arkworks' Bandersnatch `Elligator2Config`. -/
def montB : Nat := 25465760566081946422412445027709227188579564747101592991722834452325077642517
def montAoverB : Nat := 22511181562295907836254750456843438087744031914659733450388350895537307167857
def oneOverB2 : Nat := 35484827650731063748396669747216844996598387089274032563585525486049249153249

/-- The arkworks 0.5 Elligator 2 map $\mathbb{F}_q \to \text{curve}$ ($Z = 5$). -/
def elligator2 (u : Nat) : Option Point := do
  let k := montB
  let j := montAoverB
  let den1 := (1 + 5 * (u * u % q)) % q
  let x1 := subMod 0 (j * invMod (if den1 == 0 then 1 else den1) q % q) q
  let g := fun (x : Nat) => (x * x % q * x + j * (x * x % q) + x * oneOverB2) % q
  let gx1 := g x1
  let x2 := subMod (subMod 0 x1 q) j q
  let odd := isSquare gx1 q
  let x := if odd then x1 else x2
  let y0 ← sqrt (g x)
  let y := if (y0 % 2 == 1) != odd then subMod 0 y0 q else y0
  let s := x * k % q
  let t := y * k % q
  let tv1 := (s + 1) % q
  let tv2 := tv1 * t % q
  if tv2 == 0 then return curve.ofAffine 0 1
  let inv := invMod tv2 q
  return curve.ofAffine (inv * tv1 % q * s % q) (inv * t % q * subMod s 1 q % q)

end JamCrypto.Bandersnatch
