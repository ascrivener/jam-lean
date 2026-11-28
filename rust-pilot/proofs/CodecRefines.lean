/-! SKETCH, NOT TYPE-CHECKED: Aeneas/Charon could not be run in the scoping session.
The `def`s below are hand-written in the shape Aeneas emits (`-loops-to-rec`), modelled on
`tests/lean/Hashmap/Funs.lean` of AeneasVerif/aeneas@b434e6e. The theorems are the pilot's targets. -/
import Aeneas
import JAM.Codec
open Aeneas Aeneas.Std Result

namespace jam_codec

-- ── what Aeneas should emit for `encode_fixed` ───────────────────────────────
@[rust_loop]
def encode_fixed_loop (l : Usize) (out : alloc.vec.Vec U8) (v : U64) (i : Usize) :
    Result (alloc.vec.Vec U8) := do
  if i < l then
    let i1 ← (↑(v &&& 255#u64) : Result U64)
    let b ← (↑(UScalar.cast .U8 i1) : Result U8)
    let out1 ← alloc.vec.Vec.push out b
    let v1 ← v >>> 8#i32
    let i2 ← i + 1#usize
    encode_fixed_loop l out1 v1 i2
  else ok out
partial_fixpoint

def encode_fixed (l : Usize) (x : U64) (out : alloc.vec.Vec U8) : Result (alloc.vec.Vec U8) :=
  encode_fixed_loop l out x 0#usize

-- ── bridge between Aeneas scalars and jam-lean's `UInt8` ─────────────────────
def toBytes (v : alloc.vec.Vec U8) : List UInt8 := v.val.map (fun b => UInt8.ofNat b.val)

-- ── pilot theorems ───────────────────────────────────────────────────────────
/-- Loop invariant: after `i` iterations `v = x / 256^i`. -/
theorem encode_fixed_loop_spec (l : Usize) (out : alloc.vec.Vec U8) (x : U64) (i : Usize)
    (hi : i.val ≤ l.val) (hlen : out.length + (l.val - i.val) ≤ Usize.max)
    (v : U64) (hv : v.val = x.val / 256 ^ i.val) :
    encode_fixed_loop l out v i ⦃ out' =>
      toBytes out' = toBytes out ++ JAM.Codec.fixed (l.val - i.val) v.val ⦄ := by
  sorry -- unfold; split; step*; PVM.Num.encodeLE equations

/-- ℰ_l: the Rust `encode_fixed` appends exactly `JAM.Codec.fixed l x`. -/
theorem encode_fixed_spec (l : Usize) (x : U64) (out : alloc.vec.Vec U8)
    (hlen : out.length + l.val ≤ Usize.max) :
    encode_fixed l x out ⦃ out' => toBytes out' = toBytes out ++ JAM.Codec.fixed l.val x.val ⦄ := by
  sorry

/-- ℰ: the Rust `encode_nat` appends exactly `JAM.Codec.nat x` (x < 2^64 by its type). -/
theorem encode_nat_spec (x : U64) (out : alloc.vec.Vec U8) (hlen : out.length + 9 ≤ Usize.max) :
    encode_nat x out ⦃ out' => toBytes out' = toBytes out ++ JAM.Codec.nat x.val ⦄ := by
  sorry

/-- Sequences, parametric in the element encoder: if the `Encode` instance refines `e`,
    `encode_var_seq` refines `JAM.Codec.varSeq e`. -/
theorem encode_var_seq_spec {T : Type} (inst : Encode T) (e : T → List UInt8)
    (he : ∀ (t : T) out, out.length + (e t).length ≤ Usize.max →
      inst.encode t out ⦃ out' => toBytes out' = toBytes out ++ e t ⦄)
    (xs : Slice T) (out : alloc.vec.Vec U8)
    (hlen : out.length + (JAM.Codec.varSeq e xs.val).length ≤ Usize.max) :
    encode_var_seq inst xs out ⦃ out' => toBytes out' = toBytes out ++ JAM.Codec.varSeq e xs.val ⦄ := by
  sorry

end jam_codec
