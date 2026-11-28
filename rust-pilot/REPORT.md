# Scoping: provably-correct Rust JAM components via Charon + Aeneas

Scoping only: no PRs, no commits. Files are in the scratchpad (`pilot/`).

## 1. Tooling today (checked 2026-11-28)
- **Aeneas**: no numbered releases. It publishes daily `nightly-YYYY.MM.DD-<sha>` tags. The latest is
  `nightly-2026.11.28-b434e6e`, with a prebuilt `aeneas-linux-x86_64.tar.gz` (160 MB: the binary plus a
  prebuilt Lean library). From source it needs OCaml 5 with opam, or nix (nix is present here). Its file
  `charon-pin` pins Charon `d8d7ce8`.
- **Charon**: version 0.1.331 (Rust, built with cargo). It needs the pinned rustc `nightly-2026-11-25` with `rustc-dev`.
  I installed that toolchain here.
- **Aeneas Lean library** (`backends/lean`): **Lean v4.36.0** (stable) and **Mathlib v4.36.0**. Mathlib is a hard
  dependency. Aeneas has moved with each Lean release (v4.35.0-rc4 → v4.35.0 → v4.36.0-rc2 → v4.36.0)
  and **never pinned v4.36.0-rc1**.
- **Installation here was blocked.** The session's auto-mode permission classifier refused (a) running the
  downloaded Aeneas binary and (b) `cargo build` of Charon from source. So nothing was extracted end to end.
  To unblock, Adam would allow it: either a permission rule for those Bash commands, or a session in which
  running third-party build tools is allowed.
- **Compatibility test (done):** jam-lean's model (`lake build PVM JAM`, 255 jobs) **builds cleanly under
  Lean v4.36.0**: exit 0, 78 s cold, on a scratch copy with only `lean-toolchain` changed. So jam-lean's
  core+Std model can be imported from a project on Aeneas's toolchain today.
- **Options for the toolchain mismatch:**
  1. *(recommended)* A separate Lean proofs project on Aeneas's toolchain (v4.36.0) that `require`s jam-lean at a
     pinned commit and Aeneas. Lake builds jam-lean's sources with the root toolchain, which the test above shows
     works. jam-lean's `proofs/` package is the precedent. No change to jam-lean is needed. Risk: a future jam-lean commit
     that uses an rc1-only feature (unlikely).
  2. Re-pin jam-lean to v4.36.0 stable, which is cheap given the test. This changes a CLAUDE.md rule, so it is Adam's
     decision. It also moves `proofs/` from Mathlib v4.36.0-rc1 to v4.36.0. It makes the next bumps lockstep.
  3. Bridging library: not needed, since option 1 already works.
- **Rule interactions Adam must decide:**
  - The Aeneas Lean library contains **7 `axiom`s**: models of std such as `Slice.get_unchecked` specs, and
    `AtomicBool`, `Pin`, `PanicInfo` as axiomatised types. It also has `native_decide` in examples and in one tactic
    (`StepArraySpec`), and `implemented_by`/`partial def` in meta code. Generated code uses
    **`partial_fixpoint`** for loops and recursion. That is a different construct from `partial def` and is sound, but it gives
    partial correctness unless a spec proves `ok`.
  - Proposed rule for the new repo: run `#print axioms` on every refinement theorem, and allow only
    propext/Classical.choice/Quot.sound. Ban the axiomatised std items (such as `get_unchecked`) in the Rust. Allow
    `partial_fixpoint` in generated code only.
  - The generated Lean imports Aeneas, and so Mathlib. That fits the spirit of "Mathlib only in proofs-only libraries"
    if the whole Lean side of the new repo is proofs-only and nothing in jam-lean imports it.

## 2. Supported Rust subset (from Aeneas tests and std models, 326 modelled std functions)
- **Good:** structs, enums, `match`; `Option`/`Result` (and map/map_err/expect); `while`/`loop`/`for` over ranges
  (use `-loops-to-rec`); recursion; traits, which become type classes (generic fns, default methods, blanket impls);
  closures; `&mut`, which is translated away via backward functions; `Vec` (new/push/extend_from_slice/insert/resize/index/
  len/clone); slices (get/len/split_at/copy_from_slice/chunks_exact/iter); arrays `[T;N]`. u8..u128 arithmetic
  is checked: overflow means `fail`, so you prove absence of overflow. `wrapping_*`, `checked_*`, `overflowing_*`, shifts,
  `leading_zeros` and from/into casts are modelled. Iterator adapters: enumerate/rev/step_by/take/take_while/zip/collect.
- **Missing or weak:** `HashMap`/`BTreeMap`/`BTreeSet` (no std model; write your own in-crate map, such as an AVL or sorted
  Vec, as Aeneas's own tests do); `sort`/`binary_search`/`dedup`/`retain` (not modelled); `dyn` (limited);
  nested borrows inside data structures and some loop/borrow shapes (a frequent source of issues); `unsafe`;
  strings (thin). Long iterator chains translate, but the proofs get harder. Plain `while` loops prove best.
- **JAM fit:**
  - *Natural:* the codec (Appendix C), encode and decode; the Merkle trie and binary Merkle (Appendices D and E), with
    the hash as a parameter; shuffle (Appendix F) on u32; Safrole, disputes, statistics and authorization logic (state
    transitions over structs and sequences, once we have our own map and sort); the PVM decoder and per-instruction
    semantics (u64 wrapping arithmetic matches the paper's mod 2^64 well).
  - *Hard:* the PVM as a whole (memory map, performance versus provability); erasure coding (GF(2^16)
    tables are easy to write, but the refinement needs field facts, which can reuse `proofs/ErasureProofs`); crypto
    (Ed25519, Bandersnatch, ring VRF, Blake2b, Keccak: big-integer and curve arithmetic). Aeneas has a curve25519 test
    and is used for ML-KEM (`documentation/crypto-verification.md`), but this is months of work per primitive.
  - *Recommendation for crypto:* keep it out of the proved core. Write the Rust over a crypto trait, and state theorems
    against `JAM.importBlockWith c`, parametric in the crypto, which is exactly why that core exists.

## 3. Proposed repo layout (new repo, e.g. `jam-rs-verified`; creating it is Adam's call)
```
Cargo.toml                 workspace
crates/jam-codec/          mirrors JAM/Codec.lean
crates/jam-trie/           mirrors the JAM Merklization module(s)
crates/jam-shuffle/
crates/jam-pvm/            mirrors PVM/*
crates/jam-vectors/        cargo test harness over davxy/jam-test-vectors (pinned like jam-lean)
lean/
  lean-toolchain           = Aeneas's (v4.36.0)
  lakefile.lean            require jam-lean @ <commit>; require aeneas @ <nightly sha>
  Generated/<Crate>/       Aeneas output: Types.lean, Funs.lean (never hand-edited)
  Generated/<Crate>/FunsExternal.lean   hand-written models of anything opaque (the crypto trait)
  Bridge/                  U8 ↔ UInt8, Vec U8 ↔ List UInt8, U64.val ↔ Nat lemmas
  Refines/<Crate>.lean     theorems: Rust fn ⦃ r => r ≈ jam-lean def ⦄
tools/aeneas-pin           Aeneas nightly sha + Charon sha + rustc nightly, all in one file
scripts/extract.sh         charon cargo --preset=aeneas && aeneas -backend lean -loops-to-rec -split-files
```
**CI:** (1) `cargo test` on stable plus the vector suites; (2) an extract job with the pinned nightly that runs Charon and
Aeneas and fails if `git diff lean/Generated` is non-empty (generated Lean is committed, so the sync is
checked); (3) `lake build` of `lean/` with the Mathlib cache plus a `#print axioms` check on every
`Refines.*` theorem. Bump Aeneas, Charon and the Lean toolchain together in one PR, and move jam-lean's pin in its
own PR.

## 4. Codec pilot
- **Targets:** `JAM.Codec.fixed l x` (= `PVM.Num.encodeLE`, `PVM/Basic.lean:53`), `JAM.Codec.nat x`
  (= `PVM.Blob.encodeNat`, `PVM/Blob.lean:118`), `JAM.Codec.var`, `JAM.Codec.seq`, `JAM.Codec.varSeq`
  (`JAM/Codec.lean:42-68`). Decoders next: `PVM.Blob.decodeNat?`.
- **Done here:** `pilot/jam-codec`, idiomatic-but-provable Rust for ℰ_l, ℰ, var, seq and varSeq (an `Encode` trait,
  output through `&mut Vec<u8>`, plain `while` loops). `cargo test` passes, including 100k randomised plus boundary checks
  of `encode_nat` against an independent u128 reference written from the paper.
- **Not done (blocked):** running Charon/Aeneas. `pilot/proofs/CodecRefines.lean` is an **unchecked sketch**: the expected
  generated shape of `encode_fixed`, modelled on Aeneas's own generated tests, and the pilot theorem statements
  (`encode_fixed_spec`, `encode_nat_spec`, `encode_var_seq_spec`, parametric in the element encoder).
- **Design notes:** the Rust takes `u64`, and ℰ's domain is ℕ_{2^64}, so this matches. jam-lean's ℰ_l takes any `Nat`, and the
  Rust refines it on x < 2^64. The specs carry `out.length + k ≤ Usize.max` so `push` cannot overflow.

## 5. Effort (agent-session time, assuming tooling unblocked) and risks
- **Setup** (toolchains, repo, CI, bridge lemmas): 3–5 days.
- **Pilot** (ℰ_l, ℰ, var/seq, plus the ℰ decoder): 1–2 weeks. Most of it is learning `step`/`scalar_tac` and the bridge lemmas.
- **Codec complete** (every GP type and its decoder, against vectors): 4–8 weeks. **Plus trie/Merkle** (hash
  parametric, own map type): another 3–6 weeks. So codec+trie is about 2–3.5 months.
- **PVM interpreter** (decode, ~140 instructions, paged memory, gas, host-call boundary, equal to `PVM` model):
  3–6 months for a straightforward interpreter. A fast one (a recompiler, or optimised memory) is much more.
- **Full `JAM.importBlock`:** a year or more. Crypto stays parametric unless that is separately funded.
- **Risks:**
  - (a) Tool churn: Aeneas is nightly-only and follows Lean monthly, and generated code changes break proofs.
    Mitigate by pinning and bumping deliberately.
  - (b) Coverage gaps: no std maps or sort, and borrow shapes Aeneas rejects. Mitigate by writing in-crate structures
    and keeping a style guide.
  - (c) Axioms and `partial_fixpoint` in Aeneas's library, which need a rule decision.
  - (d) Proof brittleness of arithmetic-heavy code.
  - (e) Performance: provable style (checked arithmetic, `Vec` copies, owned values) may be slow. Mitigate by proving a
    fast version equal to a simple one later.
  - (f) jam-lean model churn: new GP versions or refactors move the targets. Pin jam-lean.
  - (g) Trusted base: rustc/LLVM (out of scope), Charon's MIR reading, Aeneas's translation, and the Aeneas std models.
  - (h) This session could not run the tools at all, which needs permission.

## Recommendation
Go ahead with option 1 (a separate repo with a Lean project on Aeneas's toolchain that requires jam-lean at a pinned commit;
no jam-lean change needed). Start with a short spike session that has permission to run Charon/Aeneas, and take ℰ_l end to
end first (1–2 days), then the full codec pilot. Decisions for Adam: create the repo; the axiom and
`partial_fixpoint` rule for it; crypto parametric (recommended); and optionally re-pin jam-lean to v4.36.0.
