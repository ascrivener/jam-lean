//! Generates `JamCryptoTest/vectors/bls_w3f.txt` with w3f-bls 0.3.4 through its public API.
//!
//! Each line: `tag valid key msg sig`, octets in hex (`-` for empty). `key` is the 144-octet double
//! public key (`DoubleNuggetPublicKey::to_bytes`: pk1 in G1, then pk2 in G2), `sig` the 48-octet
//! TinyBLS381 signature (`Signature::to_bytes`), `msg` the message signed with
//! `Message::new_assuming_pop(&[], msg)`. Positive cases are checked with w3f-bls's own
//! `Signature::verify`. Negative cases are mutations; their verdicts are the readings of
//! `docs/upstream-candidates.md` (v0.8.1-A73..A76), and those that w3f-bls can express are
//! cross-checked with its `verify` where noted.
use rand_chacha::ChaCha20Rng;
use rand_core::SeedableRng;
use w3f_bls::{DoubleNuggetBLS, Keypair, Message, SerializableToBytes, TinyBLS381};

fn h(b: &[u8]) -> String {
    if b.is_empty() { "-".into() } else { hex::encode(b) }
}

fn main() {
    let mut keys: Vec<Keypair<TinyBLS381>> = (0u8..4)
        .map(|i| Keypair::<TinyBLS381>::generate(ChaCha20Rng::from_seed([i + 1; 32])))
        .collect();
    let dpks: Vec<Vec<u8>> = keys.iter().map(|k| k.to_double_nugget_public_key().to_bytes()).collect();
    let mut beefy = b"jam_beefy".to_vec();
    beefy.extend((0u8..32).map(|i| i.wrapping_mul(37).wrapping_add(11)));
    let msgs: Vec<Vec<u8>> = vec![vec![], b"abc".to_vec(), beefy.clone(), vec![0x5a; 200]];
    let mut out = Vec::new();
    for (ki, kp) in keys.iter_mut().enumerate() {
        for (mi, msg) in msgs.iter().enumerate() {
            let m = Message::new_assuming_pop(&[], msg);
            let sig = kp.sign(&m);
            assert!(sig.verify(&m, &kp.public));
            out.push(format!("w3f-k{ki}-m{mi} 1 {} {} {}", h(&dpks[ki]), h(msg), h(&sig.to_bytes())));
        }
    }
    // Negative cases on key 0, message 2 (the Beefy-shaped message).
    let m = Message::new_assuming_pop(&[], &beefy);
    let sig = keys[0].sign(&m).to_bytes();
    let k0 = &dpks[0];
    let mut other = beefy.clone();
    other[40] ^= 1;
    assert!(!keys[0].sign(&m).verify(&Message::new_assuming_pop(&[], &other), &keys[0].public));
    out.push(format!("neg-wrong-message 0 {} {} {}", h(k0), h(&other), h(&sig)));
    out.push(format!("neg-wrong-key 0 {} {} {}", h(&dpks[1]), h(&beefy), h(&sig)));
    // pk1 of key 0 with pk2 of key 1, and a signature by key 1 (valid for pk2 alone).
    let mixed = [&k0[..48], &dpks[1][48..]].concat();
    let sig1 = keys[1].sign(&m);
    assert!(sig1.verify(&m, &keys[1].public));
    out.push(format!("neg-mismatched-pk1-pk2 0 {} {} {}", h(&mixed), h(&beefy), h(&sig1.to_bytes())));
    // The basic (NUL_) suite instead of the PoP one.
    let nul = keys[0].sign(&Message::new(&[], &beefy)).to_bytes();
    out.push(format!("neg-nul-suite 0 {} {} {}", h(k0), h(&beefy), h(&nul)));
    // Identity points (zcash compressed identity: 0xc0 then zeros).
    let id1 = [vec![0xc0], vec![0; 47]].concat();
    let id2 = [vec![0xc0], vec![0; 95]].concat();
    out.push(format!("neg-identity-pk1 0 {} {} {}", h(&[&id1[..], &k0[48..]].concat()), h(&beefy), h(&sig)));
    out.push(format!("neg-identity-pk2 0 {} {} {}", h(&[&k0[..48], &id2[..]].concat()), h(&beefy), h(&sig)));
    out.push(format!("neg-identity-sig 0 {} {} {}", h(k0), h(&beefy), h(&id1)));
    out.push(format!("neg-null-key 0 {} {} {}", h(&[0u8; 144]), h(&beefy), h(&sig)));
    // Identity key halves and identity signature together: e(O, g2) = e(H(m), O) holds trivially,
    // so only the identity checks reject it.
    out.push(format!("neg-identity-key-and-sig 0 {} {} {}", h(&[&id1[..], &id2[..]].concat()), h(&beefy), h(&id1)));
    // Malformed lengths and a flipped signature bit.
    out.push(format!("neg-short-sig 0 {} {} {}", h(k0), h(&beefy), h(&sig[..47])));
    out.push(format!("neg-short-key 0 {} {} {}", h(&k0[..143]), h(&beefy), h(&sig)));
    let mut flipped = sig.clone();
    flipped[47] ^= 1;
    out.push(format!("neg-flipped-sig 0 {} {} {}", h(k0), h(&beefy), h(&flipped)));
    for l in out {
        println!("{l}");
    }
}
