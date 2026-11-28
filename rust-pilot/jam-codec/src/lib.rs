//! GP v0.8.1 Appendix C serialization, written in the subset Aeneas translates.
//! Style rules: no unsafe, no iterator chains in proved code, explicit `while` loops,
//! checked arithmetic only where it can't overflow (proved), output via `&mut Vec<u8>`.

/// $\mathcal{E}_l$ (GP (C), fixed-length integer encoding): the `l` low octets of `x`,
/// little-endian. For `l > 8` the extra octets are 0, as $x < 2^{64}$.
/// Refines `JAM.Codec.fixed l x` (= `PVM.Num.encodeLE l x`).
pub fn encode_fixed(l: usize, x: u64, out: &mut Vec<u8>) {
    let mut v = x;
    let mut i = 0;
    while i < l {
        out.push((v & 0xff) as u8);
        v >>= 8;
        i += 1;
    }
}

/// $\mathcal{E}$ (GP (C), general natural-number serialization) on $\mathbb{N}_{2^{64}}$.
/// Refines `JAM.Codec.nat x` (= `PVM.Blob.encodeNat x`).
pub fn encode_nat(x: u64, out: &mut Vec<u8>) {
    // l = the unique l < 8 with 2^{7l} <= x < 2^{7(l+1)}, or 8 if x >= 2^56.
    let mut l: usize = 0;
    while l < 8 && x >= (1u64 << (7 * (l + 1))) {
        l += 1;
    }
    if l == 8 {
        out.push(0xff);
        encode_fixed(8, x, out);
    } else {
        let prefix = (256u64 - (256u64 >> l)) + (x >> (8 * l));
        out.push(prefix as u8);
        encode_fixed(l, x & ((1u64 << (8 * l)) - 1), out);
    }
}

/// $\mathcal{E}(\updownarrow b)$ for an octet string (GP (C), length-prefixed blob).
/// Refines `JAM.Codec.var b`.
pub fn encode_var(b: &[u8], out: &mut Vec<u8>) {
    encode_nat(b.len() as u64, out);
    out.extend_from_slice(b);
}

/// A type with a serialization, the `T` of $\mathcal{E}(\mathbf{x})$ for sequences.
pub trait Encode {
    fn encode(&self, out: &mut Vec<u8>);
}

/// Sequence concatenation (GP (C)): refines `JAM.Codec.seq e xs` given `Encode` refines `e`.
pub fn encode_seq<T: Encode>(xs: &[T], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < xs.len() {
        xs[i].encode(out);
        i += 1;
    }
}

/// Length-prefixed sequence: refines `JAM.Codec.varSeq e xs`.
pub fn encode_var_seq<T: Encode>(xs: &[T], out: &mut Vec<u8>) {
    encode_nat(xs.len() as u64, out);
    encode_seq(xs, out);
}

impl Encode for u32 {
    fn encode(&self, out: &mut Vec<u8>) {
        encode_fixed(4, *self as u64, out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn nat(x: u64) -> Vec<u8> { let mut v = Vec::new(); encode_nat(x, &mut v); v }
    /// Independent reference straight from the paper's definition, using u128 to avoid overflow.
    fn nat_ref(x: u64) -> Vec<u8> {
        let x = x as u128;
        if x == 0 { return vec![0]; }
        for l in 0..8u32 {
            if (1u128 << (7 * l)) <= x && x < (1u128 << (7 * (l + 1))) {
                let mut v = vec![(256 - (1u128 << (8 - l)) + (x >> (8 * l))) as u8];
                for k in 0..l { v.push(((x >> (8 * k)) & 0xff) as u8); }
                return v;
            }
        }
        let mut v = vec![255];
        for k in 0..8 { v.push(((x >> (8 * k)) & 0xff) as u8); }
        v
    }
    #[test]
    fn nat_examples() {
        assert_eq!(nat(0), vec![0]);
        assert_eq!(nat(127), vec![127]);
        assert_eq!(nat(128), vec![0x80, 0x80]);
        assert_eq!(nat(0x3fff), vec![0xbf, 0xff]);
        assert_eq!(nat(0x4000), vec![0xc0, 0x00, 0x40]);
        assert_eq!(nat(u64::MAX), vec![0xff; 9]);
    }
    #[test]
    fn nat_matches_reference() {
        let mut x: u64 = 0;
        for l in 0..64 { for d in [0u64, 1, 2] {
            let a = (1u64 << l).wrapping_sub(d); let b = (1u64 << l).wrapping_add(d);
            assert_eq!(nat(a), nat_ref(a)); assert_eq!(nat(b), nat_ref(b)); } }
        for _ in 0..100000 { x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let y = x >> (x % 64); assert_eq!(nat(y), nat_ref(y)); }
    }
    #[test]
    fn fixed_and_seq() {
        let mut v = Vec::new(); encode_fixed(10, 0x0102, &mut v);
        assert_eq!(v, vec![2, 1, 0, 0, 0, 0, 0, 0, 0, 0]);
        let mut v = Vec::new(); encode_var_seq(&[1u32, 0x01020304], &mut v);
        assert_eq!(v, vec![2, 1, 0, 0, 0, 4, 3, 2, 1]);
        let mut v = Vec::new(); encode_var(&[9; 200], &mut v);
        assert_eq!(&v[..2], &[0x80, 200]); assert_eq!(v.len(), 202);
    }
}
