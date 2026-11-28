# BLS vectors from w3f-bls 0.3.4 (`JamCryptoTest/vectors/bls_w3f.txt`)

Not built by Lake. Regenerate with:

```
cd JamCryptoTest/generator/bls && cargo run --release > ../../vectors/bls_w3f.txt
```

`src/main.rs` uses w3f-bls 0.3.4 (crates.io, `Cargo.lock` pins it) through its public API only:
`Keypair::<TinyBLS381>::generate` from fixed ChaCha20 seeds, `Message::new_assuming_pop(&[], msg)`,
`Keypair::sign`, `Signature::to_bytes`, `DoubleNuggetBLS::to_double_nugget_public_key` and
`SerializableToBytes::to_bytes`, and checks every positive case with w3f-bls's own
`Signature::verify`. The negative cases are mutations (see the vectors README); their verdicts are
our readings (v0.8.1-A75, A76), not w3f-bls's.

## Conventions taken from w3f-bls (Adam allowed this source read on 2026-11-28)

Read from the source of w3f-bls 0.3.4 only for these constants and the message encoding. No
crypto logic was read or copied: hashing to the curve, the pairing, signing and verification are
JamCrypto's own, from RFC 9380, ePrint 2022/1611 and GP v0.8.1.

| Convention | Value | Where in w3f-bls 0.3.4 |
|---|---|---|
| RFC 9380 hasher and its DST | `BLS12381G1_XMD:SHA-256_SSWU_RO_` (expand_message_xmd, SHA-256, k = 128) with DST the single octet `0x01` | `src/engine.rs`, `impl EngineBLS for TinyBLS`: `HashToSignatureField = DefaultFieldHasher<Sha256, 128>`, `hash_to_curve_map` = `MapToCurveBasedHasher::new(&[1])` |
| Message hashed to G1 | cipher-suite string ⌢ context ⌢ message | `src/lib.rs`, `Message::hash_to_signature_curve` (hashes `cipher_suite ⌢ self.1`); `Message::new*` set `self.1 = context ⌢ message` |
| Cipher-suite string | id ⌢ `BLS12381` ⌢ `G1` ⌢ `_XMD:SHA-256_SSWU_RO_` ⌢ tag; id `BLS_SIG_` (signatures) or `BLS_POP_` (proofs of possession); tag `POP_` (`new_assuming_pop`, `new_pop_message`) or `NUL_` (`new`) | `src/lib.rs`, `Message::cipher_suite` and the constants `NORMAL_MESSAGE_SIGNATURE_ID`, `PROOF_OF_POSSESSION_ID`, `NORMAL_MESSAGE_SIGNATURE_ASSUMING_POP`, `POP_MESSAGE`, `NORMAL_MESSAGE_SIGNATURE_BASIC`; `src/engine.rs`, `CURVE_NAME`, `SIG_GROUP_NAME`, `CIPHER_SUIT_DOMAIN_SEPARATION` |
| The SHAKE128 pre-hash of `Message::new*` (`self.0`) | not part of the hash to the curve | `src/lib.rs`, `Message::compute_internal_hash` |
| Double public key | 144 octets: pk1 (G1, 48, zcash compressed) then pk2 (G2, 96, zcash compressed) | docs.rs: `DoubleNuggetPublicKey<E>(E::SignatureGroup, E::PublicKeyGroup)`; checked on serialized outputs |
| Signature | 48 octets, zcash compressed G1 | `Signature::to_bytes` outputs |

## Empirical check

Before any source was read, a probe printed w3f-bls's `hash_to_signature_curve::<TinyBLS381>()` for
`new`, `new_assuming_pop` and `new_pop_message` on a few (context, message) pairs. JamCrypto's
RFC 9380 `hashToG1` with DST `0x01` on the prefixed message reproduces all of them; `cryptotest`
keeps two of them as fixed checks.
