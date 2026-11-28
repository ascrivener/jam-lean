Two additions to the report above:

1. **Precondition in the example.** (11.32) requires d_g ≥ δ[d_s]_g (`reporting_assurance.tex:331`). So the digest for s should have a gas limit g_d with max(1, δ[s]_g) ≤ g_d ≤ 𝖦_A; Δ₁ then computes g = (2^64 − 1) + g_d ≥ 2^64. Note also that (12.25)'s g = 𝖦_A·𝖢 + 2^64 − 1 is already ≥ 2^64 with no reports at all, so Δ₊'s argument leaves ℕ_G regardless.

2. **The guidance on 𝖦_T.** `definitions.tex:268` says 𝖦_T "should be no smaller than 𝖦_A·𝖢 + ∑_{g ∈ 𝒱(χ_Z)} g". That constrains the choice of a constant, not `bless`, which accepts any ℰ₈-decoded values for χ_Z (`pvm_invocations.tex:794–806`). Enforcing it in `bless` (e.g. HUH when 𝖦_A·𝖢 + ∑ z > 𝖦_T) would keep (12.25)'s g below 2^64. That supports the "bound χ_Z" fix; later rounds of (12.18), whose limit is g*, would still need a cap or an argument.
