//! Generates the JamCrypto Ed25519 test vectors (see JamCryptoTest/vectors/README.md).
//! Usage: gen RFC8032_VECTORS JAM_ED25519_JSON OUT_DIR
//!        gen signing RFC8032_VECTORS RFC8032_SECRETS OUT_DIR
//!        gen verify < LINES
//! (The Bandersnatch IETF VRF vectors of GP v0.8.0, made with ark-vrf 0.1.0, were removed on
//! 2026-12-01 with JamCrypto's v0.8.0 path.)
use curve25519_dalek::{edwards::CompressedEdwardsY, scalar::Scalar, EdwardsPoint, traits::IsIdentity};
use rand_chacha::ChaCha20Rng;
use rand_core::{RngCore, SeedableRng};
use sha2::{Digest, Sha512};
use std::fmt::Write as _;

fn h(b: &[u8]) -> String { if b.is_empty() { "-".into() } else { hex::encode(b) } }
fn unh(s: &str) -> Vec<u8> { if s == "-" { vec![] } else { hex::decode(s).unwrap() } }

/// Reference Ed25519 verification under (canonical points?, cofactored?), built on curve25519-dalek.
fn ed_ref(canonical: bool, cofactored: bool, key: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    if key.len() != 32 || sig.len() != 64 { return false; }
    let dec = |b: &[u8]| -> Option<EdwardsPoint> {
        let c = CompressedEdwardsY(b.try_into().unwrap());
        let p = c.decompress()?;
        if canonical && p.compress().0 != c.0 { return None; }
        Some(p)
    };
    let (Some(a), Some(r)) = (dec(key), dec(&sig[..32])) else { return false };
    let s: Option<Scalar> = Scalar::from_canonical_bytes(sig[32..].try_into().unwrap()).into();
    let Some(s) = s else { return false };
    let mut hs = Sha512::new(); hs.update(&sig[..32]); hs.update(key); hs.update(msg);
    let k = Scalar::from_bytes_mod_order_wide(&hs.finalize().into());
    let lhs = EdwardsPoint::mul_base(&s);
    if cofactored { (lhs - r - k * a).mul_by_cofactor().is_identity() } else { lhs == r + k * a }
}

fn ed_line(out: &mut String, tag: &str, key: &[u8], msg: &[u8], sig: &[u8]) {
    let zip = ed_ref(false, true, key, msg, sig);
    if key.len() == 32 && sig.len() == 64 {
        let vk = ed25519_zebra::VerificationKeyBytes::from(<[u8; 32]>::try_from(key).unwrap());
        let z = ed25519_zebra::VerificationKey::try_from(vk)
            .map(|vk| vk.verify(&ed25519_zebra::Signature::from(<[u8; 64]>::try_from(sig).unwrap()), msg).is_ok())
            .unwrap_or(false);
        assert_eq!(z, zip, "zebra disagrees with the reference: {tag}");
    }
    let b = |x: bool| if x { "1" } else { "0" };
    writeln!(out, "{} {} {} {} {} {} {}", tag, b(zip), b(ed_ref(true, true, key, msg, sig)),
        b(ed_ref(true, false, key, msg, sig)), h(key), h(msg), h(sig)).unwrap();
}

/// `gen signing RFC8032_VECTORS RFC8032_SECRETS OUT_DIR`: signing vectors
/// (JamCryptoTest/vectors/signing.txt), signatures by ed25519-dalek.
fn signing(a: &[String]) {
    let mut out = String::new();
    let rfc: Vec<Vec<String>> = std::fs::read_to_string(&a[2]).unwrap().lines()
        .map(|l| l.split(' ').map(String::from).collect()).collect();
    for l in std::fs::read_to_string(&a[3]).unwrap().lines() {
        let f: Vec<&str> = l.split(' ').collect();
        let v = rfc.iter().find(|v| v[0] == f[0]).unwrap();
        let seed: [u8; 32] = unh(f[1]).try_into().unwrap();
        let sk = ed25519_dalek::SigningKey::from_bytes(&seed);
        use ed25519_dalek::Signer;
        let msg = unh(&v[2]);
        let sig = sk.sign(&msg).to_bytes().to_vec();
        assert_eq!(sk.verifying_key().to_bytes().to_vec(), unh(&v[1]));
        assert_eq!(sig, unh(&v[3]));
        writeln!(out, "ed rfc8032-{} {} {} {} {}", f[0], f[1], h(&msg), h(&sig), v[1]).unwrap();
    }
    let mut rng = ChaCha20Rng::from_seed([9; 32]);
    for i in 0..10 {
        let mut seed = [0u8; 32]; rng.fill_bytes(&mut seed);
        let sk = ed25519_dalek::SigningKey::from_bytes(&seed);
        let mut msg = vec![0u8; (i * 41) % 300]; rng.fill_bytes(&mut msg);
        use ed25519_dalek::Signer;
        let sig = sk.sign(&msg).to_bytes().to_vec();
        writeln!(out, "ed gen-{i} {} {} {} {}", h(&seed), h(&msg), h(&sig), h(&sk.verifying_key().to_bytes())).unwrap();
    }
    std::fs::write(std::path::Path::new(&a[4]).join("signing.txt"), out).unwrap();
}

/// `gen verify < LINES`: checks signatures with ed25519-dalek (strict RFC 8032, `verify_strict`).
/// Lines: `ed KEY MSG SIG`; prints `ok`/`BAD` per line.
fn verify() {
    use std::io::BufRead;
    let mut bad = 0;
    for l in std::io::stdin().lock().lines() {
        let l = l.unwrap();
        let f: Vec<&str> = l.split(' ').collect();
        let ok = match f[0] {
            "ed" => {
                let key: [u8; 32] = unh(f[1]).try_into().unwrap();
                let sig: [u8; 64] = unh(f[3]).try_into().unwrap();
                ed25519_dalek::VerifyingKey::from_bytes(&key).map(|k|
                    k.verify_strict(&unh(f[2]), &ed25519_dalek::Signature::from_bytes(&sig)).is_ok()).unwrap_or(false)
            }
            _ => continue,
        };
        if !ok { bad += 1; }
        println!("{} {}", if ok { "ok" } else { "BAD" }, l.chars().take(80).collect::<String>());
    }
    eprintln!("{bad} bad");
    std::process::exit(if bad == 0 { 0 } else { 1 });
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a[1] == "signing" { return signing(&a); }
    if a[1] == "verify" { return verify(); }
    let outdir = std::path::Path::new(&a[3]);
    let mut rng = ChaCha20Rng::from_seed([7; 32]);

    // ---------------- Ed25519 ----------------
    let mut ed = String::new();
    for l in std::fs::read_to_string(&a[1]).unwrap().lines() {
        let f: Vec<&str> = l.split(' ').collect();
        let (key, msg, sig) = (unh(f[1]), unh(f[2]), unh(f[3]));
        assert!(ed_ref(true, false, &key, &msg, &sig));
        ed_line(&mut ed, &format!("rfc8032-{}", f[0]), &key, &msg, &sig);
    }
    let jam: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(&a[2]).unwrap()).unwrap();
    for v in jam.as_array().unwrap() {
        let sig = [unh(v["r"].as_str().unwrap()), unh(v["s"].as_str().unwrap())].concat();
        ed_line(&mut ed, &format!("jam-zip215-{}", v["number"]), &unh(v["pk"].as_str().unwrap()),
            &unh(v["msg"].as_str().unwrap()), &sig);
    }
    let l_bytes = { let mut b = [0u8; 32]; b.copy_from_slice(&hex::decode("edd3f55c1a631258d69cf7a2def9de1400000000000000000000000000000010").unwrap()); b };
    for i in 0..12 {
        let mut seed = [0u8; 32]; rng.fill_bytes(&mut seed);
        let sk = ed25519_dalek::SigningKey::from_bytes(&seed);
        let mut msg = vec![0u8; (i * 37) % 300]; rng.fill_bytes(&mut msg);
        let key = sk.verifying_key().to_bytes().to_vec();
        use ed25519_dalek::Signer;
        let sig = sk.sign(&msg).to_bytes().to_vec();
        ed_line(&mut ed, &format!("gen-{i}-valid"), &key, &msg, &sig);
        let flip = |v: &Vec<u8>, bit: usize| { let mut w = v.clone(); w[bit / 8] ^= 1 << (bit % 8); w };
        ed_line(&mut ed, &format!("gen-{i}-flip-r"), &key, &msg, &flip(&sig, (i * 13) % 256));
        ed_line(&mut ed, &format!("gen-{i}-flip-s"), &key, &msg, &flip(&sig, 256 + (i * 17) % 250));
        ed_line(&mut ed, &format!("gen-{i}-flip-key"), &flip(&key, (i * 29) % 255), &msg, &sig);
        if !msg.is_empty() { ed_line(&mut ed, &format!("gen-{i}-flip-msg"), &key, &flip(&msg, 0), &sig); }
        // S + L: the same point equation, a non-canonical scalar
        let mut s = [0u8; 32]; s.copy_from_slice(&sig[32..]);
        let mut carry = 0u16; let mut s2 = [0u8; 32];
        for j in 0..32 { let t = s[j] as u16 + l_bytes[j] as u16 + carry; s2[j] = t as u8; carry = t >> 8; }
        if carry == 0 { ed_line(&mut ed, &format!("gen-{i}-s-plus-l"), &key, &msg, &[&sig[..32], &s2[..]].concat()); }
        // torsion added to R: valid only under the cofactored equation
        let t = curve25519_dalek::constants::EIGHT_TORSION[(i % 7) + 1];
        let r = CompressedEdwardsY(sig[..32].try_into().unwrap()).decompress().unwrap();
        ed_line(&mut ed, &format!("gen-{i}-r-torsion"), &key, &msg, &[&(r + t).compress().0[..], &sig[32..]].concat());
        ed_line(&mut ed, &format!("gen-{i}-short-sig"), &key, &msg, &sig[..63]);
        // signatures made with a torsion component in R, or in A, then signed consistently:
        // valid under the cofactored equation only (for a torsion point of order > 1)
        let mut hsk = Sha512::new(); hsk.update(seed);
        let hd = hsk.finalize();
        let mut ab = [0u8; 32]; ab.copy_from_slice(&hd[..32]);
        ab[0] &= 248; ab[31] &= 127; ab[31] |= 64;
        let a_s = Scalar::from_bytes_mod_order(ab);
        let mut wide = [0u8; 64]; rng.fill_bytes(&mut wide);
        let rn = Scalar::from_bytes_mod_order_wide(&wide);
        for (what, rt, at) in [("tors-r", t, EdwardsPoint::default()), ("tors-a", EdwardsPoint::default(), t), ("tors-ra", t, t)] {
            let rr = (EdwardsPoint::mul_base(&rn) + rt).compress().0;
            let aa = (EdwardsPoint::mul_base(&a_s) + at).compress().0;
            let mut hk = Sha512::new(); hk.update(rr); hk.update(aa); hk.update(&msg);
            let k = Scalar::from_bytes_mod_order_wide(&hk.finalize().into());
            let s = rn + k * a_s;
            ed_line(&mut ed, &format!("gen-{i}-{what}"), &aa, &msg, &[&rr[..], &s.to_bytes()[..]].concat());
        }
    }
    std::fs::write(outdir.join("ed25519.txt"), ed).unwrap();
}
