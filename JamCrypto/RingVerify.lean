import JAM.Sha512
import JamCrypto.RingRoot
import JamCrypto.RingTranscript
import JamCrypto.Bls12381Pairing

/-!
# The ring proof verifier (GP v0.8.1 Appendix G)

The ring proof of a ring VRF signature (eprint 2023/002 as implemented by w3f ring-proof, 592
octets): its decoding (`decodeRingProof`) and `ringProofOk`, which checks that a key commitment is
the blinded key of a member of the ring with root $(cx, cy, csel)$. The verifier replays the
Fiat–Shamir transcript (`Transcript`, starting with the label of `Consts`), evaluates the seven
PIOP constraints at the challenge point $\zeta$, and checks the two KZG openings (at $\zeta$ and
$\zeta\omega$) with one pairing product. `RingVerify081` builds the ring VRF verifier of GP
v0.8.1 on it. (The GP v0.8.0 verifier that also lived here, with its own hash to curve and
Pedersen VRF, was removed on 2026-12-01.)
-/

namespace JamCrypto.Ring

open JamCrypto.Fr

/-- An element of $\mathbb{F}_r$ (BLS12-381 scalar): 32 octets little endian, below $r$. -/
def decodeFr (bs : List UInt8) : Option Nat :=
  let v := Field.ofLE bs
  if bs.length == 32 && v < R then some v else none

/-! ## Ring proof -/

/-- The ring proof (w3f ring-proof `RingProof`, in serialization order). -/
structure RingProof where
  /-- Commitments to the bits, inner-product accumulator, and accumulator $x$, $y$ columns. -/
  cBits : G1.Aff
  cIpa : G1.Aff
  cAx : G1.Aff
  cAy : G1.Aff
  /-- Evaluations at $\zeta$: points $x$, $y$, selector, bits, inner-product accumulator,
      accumulator $x$, $y$. -/
  evals : Array Nat
  cQuot : G1.Aff
  linAtZetaOmega : Nat
  proofZeta : G1.Aff
  proofZetaOmega : G1.Aff

def decodeRingProof (bs : List UInt8) : Option RingProof := do
  if bs.length != 592 then none
  let g (i : Nat) := G1.decompress ((bs.drop i).take 48)
  let f (i : Nat) := decodeFr ((bs.drop i).take 32)
  let cBits ← g 0
  let cIpa ← g 48
  let cAx ← g 96
  let cAy ← g 144
  let evals ← (List.range 7).mapM fun k => f (192 + 32 * k)
  let cQuot ← g 416
  let lin ← f 464
  let p1 ← g 496
  let p2 ← g 544
  some ⟨cBits, cIpa, cAx, cAy, evals.toArray, cQuot, lin, p1, p2⟩

/-- $\sum_i k_i \cdot P_i$ for a few points. -/
def combine (pts : List G1.Aff) (ks : List Nat) : G1.Jac :=
  (pts.zip ks).foldl (fun acc (p, k) => G1.addJ acc (G1.smul p.toJac k)) G1.Jac.zero

/-- 32 little-endian octets of an $\mathbb{F}_r$ element. -/
def frLE (x : Nat) : List UInt8 := Field.toLE 32 x

/-- A challenge in $\mathbb{F}_r$: 48 XOF octets as a big-endian number, reduced. -/
def frChallenge (t : Transcript) (l : String) : Nat × Transcript :=
  let (bs, t) := t.challenge l.toUTF8.toList 48
  (Field.ofBE bs % R, t)

def frChallenges (t : Transcript) (l : String) (n : Nat) : List Nat × Transcript := Id.run do
  let mut t := t
  let mut out : Array Nat := #[]
  for _ in [0:n] do
    let (c, t') := frChallenge t l
    out := out.push c
    t := t'
  return (out.toList, t)

/-- The ring proof verifier: the ring with commitment $(cx, cy, csel)$ over domain size $N$ holds
    a key $k$ with $k + b \cdot H$ = `result` for some $b$. -/
def ringProofOk (srs : Srs) (dom : Nat) (cx cy csel : G1.Aff) (result : Curve.Aff)
    (p : RingProof) (k : Consts) : Bool := Id.run do
  let some g2 := srs.g2Raw[0]? |>.bind Pairing.G2.decode | return false
  let some tg2 := srs.g2Raw[1]? |>.bind Pairing.G2.decode | return false
  let some g1 := srs.g1[0]? | return false
  let unc := G1.encodeUncompressed
  let lbl (s : String) := s.toUTF8.toList
  -- transcript
  let vk := unc g1 ++ (srs.g2Raw[0]!).toList ++ (srs.g2Raw[1]!).toList ++ unc cx ++ unc cy ++ unc csel
  let t := (Transcript.new k.label).label (lbl "vk") |>.append vk
  let t := t.label (lbl "instance") |>.append (frLE result.x ++ frLE result.y)
  let t := t.label (lbl "committed_cols") |>.append (unc p.cBits ++ unc p.cIpa ++ unc p.cAx ++ unc p.cAy)
  let (alphas, t) := frChallenges t "constraints_aggregation" 7
  let t := t.label (lbl "quotient") |>.append (unc p.cQuot)
  let (zeta, t) := frChallenge t "evaluation_point"
  let t := t.label (lbl "register_evaluations") |>.append (p.evals.toList.map frLE).flatten
  let t := t.label (lbl "shifted_linearization_evaluation") |>.append (frLE p.linAtZetaOmega)
  let (nus, t) := frChallenges t "kzg_aggregation" 8
  let t := t.label (lbl "kzg_proof_zeta") |>.append (unc p.proofZeta)
  let t := t.label (lbl "kzg_proof_zeta_omega") |>.append (unc p.proofZetaOmega)
  let (rbs, _) := t.challenge (lbl "transcript_rng") 16
  let rnd := Field.ofLE rbs
  -- the domain evaluated at ζ (3 zero-knowledge rows)
  let om := omega dom
  let omInv := inv om
  let zn1 := sub (pow zeta dom) 1
  let prod := mul (mul (sub zeta omInv) (sub zeta (pow omInv 2))) (sub zeta (pow omInv 3))
  let notLast := sub zeta (pow omInv 4)
  let vanInv := mul prod (inv zn1)
  let znN := mul zn1 (inv dom)
  let lFirst := mul znN (inv (sub zeta 1))
  let lLast := mul znN (inv (sub (mul (pow om 4) zeta) 1))
  -- constraints
  let e := p.evals
  let (px, py, sel, b, ipa, ax, ay) := (e[0]!, e[1]!, e[2]!, e[3]!, e[4]!, e[5]!, e[6]!)
  let seed := k.seed
  let sr := (Curve.addE seed.toExt result.toExt).toAff
  let nb := sub 1 b
  let c0 := mul (sub (Fr.neg ipa) (mul sel b)) notLast
  let c1 := mul (sub (Fr.neg (mul b (add (mul ax ay) (mul px py)))) (mul nb ax)) notLast
  let c2 := mul (sub (Fr.neg (mul b (sub (mul ax ay) (mul px py)))) (mul nb ay)) notLast
  let c3 := mul b nb
  let c4 := add (mul (sub ax seed.x) lFirst) (mul (sub ax sr.x) lLast)
  let c5 := add (mul (sub ay seed.y) lFirst) (mul (sub ay sr.y) lLast)
  let c6 := add (mul ipa lFirst) (mul (sub ipa 1) lLast)
  let cs := [c0, c1, c2, c3, c4, c5, c6]
  let ev := (alphas.zip cs).foldl (fun acc (a, c) => add acc (mul a c)) 0
  let qZeta := mul (add ev p.linAtZetaOmega) vanInv
  -- aggregated opening at ζ
  let cols := [cx, cy, csel, p.cBits, p.cIpa, p.cAx, p.cAy, p.cQuot]
  let ys := e.toList ++ [qZeta]
  let cl := combine cols nus
  let aggY := (nus.zip ys).foldl (fun acc (n, y) => add acc (mul n y)) 0
  -- linearization commitment, opened at ζω
  let cAccX1 := mul (add (mul b (add (mul ay py) (mul Curve.A (mul ax px)))) nb) notLast
  let cAccY2 := mul (add (mul b (sub (mul ax py) (mul px ay))) nb) notLast
  let a := alphas.toArray
  let lin := combine [p.cIpa, p.cAx, p.cAy]
    [mul a[0]! notLast, mul a[1]! cAccX1, mul a[2]! cAccY2]
  let zetaOmega := mul zeta om
  -- KZG: e(Σ rᵢ(yᵢ·G − xᵢ·πᵢ − Cᵢ), G2) · e(Σ rᵢ·πᵢ, τG2) = 1, r = (1, rnd)
  let accA := G1.addJ (G1.smul g1.toJac (add aggY (mul rnd p.linAtZetaOmega)))
    (G1.negJ (G1.addJ (G1.addJ (G1.smul p.proofZeta.toJac zeta) cl)
      (G1.smul (G1.addJ (G1.smul p.proofZetaOmega.toJac zetaOmega) lin) rnd)))
  let accP := G1.addJ p.proofZeta.toJac (G1.smul p.proofZetaOmega.toJac rnd)
  return Pairing.pairingCheck [(accA.toAff, g2), (accP.toAff, tg2)]

end JamCrypto.Ring
