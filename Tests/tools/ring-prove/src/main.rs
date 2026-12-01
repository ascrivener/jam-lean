//! ring-prove: a Bandersnatch ring VRF signature (GP v0.8.1 Appendix G, VRF spec Draft 35 §5)
//! made with ark-vrf 0.5.0, for the readings vectors. See README.md.
//!
//! Usage:
//!   ring-prove SRS RING_SIZE SECRET INDEX CTX AD KEY...
//!
//! * SRS: the uncompressed KZG SRS file
//!   (JamCryptoTest/data/bls12-381-srs-2-11-uncompressed-zcash.bin).
//! * RING_SIZE: ark-vrf's ring size; the ring domain is the least power of two
//!   >= RING_SIZE + 257 (6 gives 512, tiny; 1023 gives 2048, full).
//! * SECRET: the prover's Bandersnatch secret scalar, 32 octets little-endian, hex.
//! * INDEX: the prover's position in the ring.
//! * CTX, AD: the VRF input context and the additional data, hex ("-" for empty).
//! * KEY...: the ring's 32-octet Bandersnatch keys, hex. A key that does not decode to a
//!   curve point is replaced by the padding point, as in GP's ring root O(k).
//!
//! Prints `root <144-octet ring root>` and `sig <784-octet signature>`: the output point,
//! the Pedersen proof and the ring proof.
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_vrf::reexports::ark_ff::PrimeField;
use ark_vrf::ring::Prover;
use ark_vrf::suites::bandersnatch::*;

fn enc<T: CanonicalSerialize>(x: &T) -> Vec<u8> {
    let mut v = vec![];
    x.serialize_compressed(&mut v).unwrap();
    v
}

fn unh(s: &str) -> Vec<u8> {
    if s == "-" { vec![] } else { hex::decode(s).expect("bad hex") }
}

fn die(msg: &str) -> ! {
    eprintln!("ring-prove: {msg}");
    std::process::exit(1)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 8 {
        die("usage: ring-prove SRS RING_SIZE SECRET INDEX CTX AD KEY...");
    }
    let srs = std::fs::read(&a[1]).unwrap_or_else(|e| die(&format!("{}: {e}", a[1])));
    let ring_size: usize = a[2].parse().unwrap_or_else(|_| die("bad RING_SIZE"));
    let secret_bytes = unh(&a[3]);
    if secret_bytes.len() != 32 {
        die("SECRET must be 32 octets");
    }
    let index: usize = a[4].parse().unwrap_or_else(|_| die("bad INDEX"));
    let ctx = unh(&a[5]);
    let ad = unh(&a[6]);
    let pks: Vec<AffinePoint> = a[7..]
        .iter()
        .map(|k| {
            AffinePoint::deserialize_compressed(&unh(k)[..])
                .unwrap_or(RingSetup::padding_point())
        })
        .collect();
    if pks.len() > ring_size {
        die("more keys than RING_SIZE");
    }
    if index >= pks.len() {
        die("INDEX out of range");
    }

    let pcs = PcsParams::deserialize_uncompressed_unchecked(&srs[..])
        .unwrap_or_else(|_| die("bad SRS"));
    let setup = RingSetup::from_pcs_params(ring_size, pcs)
        .unwrap_or_else(|_| die("SRS too small for RING_SIZE"));

    let secret = Secret::from_scalar(ScalarField::from_le_bytes_mod_order(&secret_bytes));
    if secret.public().0 != pks[index] {
        die("SECRET's public key is not the key at INDEX");
    }
    let input = Input::new(&ctx).unwrap_or_else(|| die("CTX does not hash to a curve point"));
    let output = secret.output(input);

    let vk = setup.verifier_key(&pks).unwrap_or_else(|_| die("cannot build the verifier key"));
    let pk = setup.prover_key(&pks).unwrap_or_else(|_| die("cannot build the prover key"));
    let prover = setup.ring_context().ring_prover(pk, index);
    let proof = secret.prove([ark_vrf::VrfIo { input, output }], &ad, &prover);

    let mut sig = enc(&output);
    sig.extend(enc(&proof));
    assert_eq!(sig.len(), 784);
    println!("root {}", hex::encode(enc(&vk.commitment())));
    println!("sig {}", hex::encode(&sig));
}
