import Lake
open Lake DSL

/-! Proofs about the jam-lean model that use Mathlib (Adam, 2026-11-26, jam-lean#272).

A separate Lake package so that the model, its executables and tests never resolve or fetch
Mathlib: nothing outside `proofs/` imports anything here. `lake build` from this directory builds
the model modules it needs in the root package and then these proofs. -/

package «jam-proofs» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require «jam-lean» from ".."

/-- VCVio (Verified-zkEVM/VCV-io, Apache-2.0): oracle computations and cryptographic games
(Adam, 2026-12-22). Listed before Mathlib: Lake resolves requirements in reverse order, so the
Mathlib pin below stays authoritative (VCVio v4.36.0 pins the same commit). -/
require VCVio from git "https://github.com/Verified-zkEVM/VCV-io" @ "v4.36.0"

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

/-- Erasure coding (GP v0.8.1 Appendix H): recovery inverts encoding. -/
@[default_target]
lean_lib ErasureProofs

/-- Audit soundness: tranche 0, and the later tranches under adaptive crashes (GP v0.8.1 §17.3;
    `docs/security.md`, tier 2). -/
@[default_target]
lean_lib AuditProofs

/-- Safrole ticket anonymity (GP v0.8.1 §6.7, Appendix G; `docs/security.md`, tier 2). Empty
until the statements are settled; for now it only builds the VCVio modules they will use. -/
@[default_target]
lean_lib SafroleProofs
