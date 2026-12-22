import PVM.Theorems.Termination
import PVM.Theorems.InitMem

/-!
# Bounded block cost: PVM steps (GP v0.8.1 §A.1)

How many machine steps $\Psi$ takes. `PVM.runFuel p n` runs at most `n` steps of $\Psi_1$ (each
executes at most one instruction, or charges a basic block, GP v0.8.1 §A.9), so
`runFuel p n … = some r` says $\Psi$ reached its result within `n` steps. A basic block costs at
least one unit of gas, but it may hold up to $|\mathbf{c}|$ instructions, so the bound is linear in
the gas consumed times the code size.
-/

namespace JAM.Security

open PVM

/-- $|\mathbf{c}|$, the length of the code of the program blob `p` (0 if it does not parse). -/
def codeSize (p : ByteArray) : Nat :=
  match Blob.parse? p with
  | none => 0
  | some P => P.code.size

theorem runMeasure_ge (p : ByteArray) (i : Nat) (gas : UInt64) (ch : Bool) :
    2 * (codeSize p + 1) * gas.toNat ≤ runMeasure p i gas ch ∨ runMeasure p i gas ch = 0 := by
  unfold runMeasure codeSize
  cases Blob.parse? p with
  | none => exact .inr rfl
  | some P => left; dsimp only; omega

theorem runMeasure_le (p : ByteArray) (i : Nat) (gas : UInt64) (ch : Bool) :
    runMeasure p i gas ch ≤ 2 * (codeSize p + 1) * gas.toNat + 2 * codeSize p + 1 := by
  unfold runMeasure codeSize
  cases Blob.parse? p with
  | none => exact Nat.zero_le _
  | some P => dsimp only; split <;> omega

theorem runMeasure_ge_of_deblob {p : ByteArray} {i : Nat} {P : Program} (hP : deblob p i = some P)
    (i' : Nat) (gas : UInt64) (ch : Bool) :
    2 * (codeSize p + 1) * gas.toNat ≤ runMeasure p i' gas ch := by
  have hparse := (deblob_some hP).1
  unfold runMeasure codeSize
  rw [hparse]; dsimp only; omega

/-- The steps claim, by induction on the fuel: the result `R` is reached with any fuel from
    $M - 2(|\mathbf{c}|+1)\varrho_R + 1$ on, where $M$ is `runMeasure` at the start. -/
theorem runFuel_steps (p : ByteArray) :
    ∀ (n i : Nat) (gas : UInt64) (ch : Bool) (ω : Regs) (μ : Memory),
      runMeasure p i gas ch < n →
      ∃ R, runFuel p n i gas ch ω μ = some R ∧ R.gas.toNat ≤ gas.toNat ∧
        ∀ m, runMeasure p i gas ch - 2 * (codeSize p + 1) * R.gas.toNat + 1 ≤ m →
          runFuel p m i gas ch ω μ = some R := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro i gas ch ω μ hm
    cases hP : deblob p i with
    | none =>
      refine ⟨{ status := .panic, pc := 0, gas, charged := false, regs := ω, mem := μ },
        by simp [runFuel, hP], Nat.le_refl _, fun m hm' => ?_⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp [runFuel, hP]
    | some P =>
      by_cases hs : (P.step i gas ch ω μ).status = .cont
      · have hlt := step_measure_lt hP hs
        obtain ⟨R, hR, hRg, hRm⟩ := ih (P.step i gas ch ω μ).pc (P.step i gas ch ω μ).gas
          (P.step i gas ch ω μ).charged (P.step i gas ch ω μ).regs (P.step i gas ch ω μ).mem (by omega)
        have hsg := Program.step_gas_le P i gas ch ω μ
        have hge := runMeasure_ge_of_deblob hP (P.step i gas ch ω μ).pc (P.step i gas ch ω μ).gas
          (P.step i gas ch ω μ).charged
        have hmul : 2 * (codeSize p + 1) * R.gas.toNat ≤ 2 * (codeSize p + 1) * (P.step i gas ch ω μ).gas.toNat :=
          Nat.mul_le_mul_left _ hRg
        refine ⟨R, ?_, Nat.le_trans hRg hsg, fun m hm' => ?_⟩
        · simp only [runFuel, hP, hs]; exact hR
        · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          simp only [runFuel, hP, hs]
          exact hRm m' (by omega)
      · have hsg := Program.step_gas_le P i gas ch ω μ
        have hindep : ∀ k, runFuel p (k + 1) i gas ch ω μ = runFuel p (n + 1) i gas ch ω μ := by
          intro k
          simp only [runFuel, hP]
          split
          · contradiction
          all_goals rfl
        cases hr : runFuel p (n + 1) i gas ch ω μ with
        | none =>
          exfalso
          simp only [runFuel, hP] at hr
          split at hr <;> simp_all
        | some R =>
          refine ⟨R, rfl, ?_, fun m hm' => ?_⟩
          · simp only [runFuel, hP] at hr
            split at hr
            · contradiction
            all_goals (cases hr; exact hsg)
          · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            rw [hindep m', hr]

/-- **$\Psi$ runs in steps linear in the gas it consumes** (GP v0.8.1 §A.1): $\Psi$ reaches its
    result within $2(|\mathbf{c}| + 1)(\varrho - \varrho') + 2|\mathbf{c}| + 2$ machine steps, where
    $\varrho - \varrho'$ is the gas it consumed and $|\mathbf{c}|$ the length of the program's code.
    Each step executes at most one instruction. -/
theorem psi_steps (p : ByteArray) (i : Nat) (gas : UInt64) (ch : Bool) (ω : Regs) (μ : Memory) :
    runFuel p (2 * (codeSize p + 1) * (gas.toNat - (psi p i gas ch ω μ).gas.toNat) +
        2 * codeSize p + 2) i gas ch ω μ = some (psi p i gas ch ω μ) := by
  obtain ⟨R, hR, hRg, hRm⟩ := runFuel_steps p (runMeasure p i gas ch + 1) i gas ch ω μ (by omega)
  have hpsi : psi p i gas ch ω μ = R := by
    have := psi_eq_runFuel p (runMeasure p i gas ch + 1) i gas ch ω μ (by omega)
    rw [hR] at this; exact (Option.some.inj this).symm
  rw [hpsi]
  apply hRm
  have hle := runMeasure_le p i gas ch
  rw [Nat.mul_sub]
  have : 2 * (codeSize p + 1) * R.gas.toNat ≤ 2 * (codeSize p + 1) * gas.toNat :=
    Nat.mul_le_mul_left _ hRg
  omega

/-- The code of a program blob is no longer than the blob, and at most $2^{25}$ octets
    (eq. `deblob`'s limit, `PVM.Blob.maxCodeSize`). -/
theorem codeSize_le (p : ByteArray) : codeSize p ≤ p.size ∧ codeSize p ≤ Blob.maxCodeSize := by
  unfold codeSize
  cases h : Blob.parse? p with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | some P =>
    dsimp only
    simp only [Blob.parse?, Blob.slice?, Option.bind_eq_bind] at h
    obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · simp at h
    obtain ⟨z, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · simp at h
    obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · simp at h
    rename_i hmax
    split at h
    · simp at h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨k, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    split at hc
    · cases hc
      have hl := ByteArray.length_toList' (p.extract (x.snd + a.fst * z) (x.snd + a.fst * z + x.fst))
      rw [ByteArray.size_extract] at hl
      simp only [ByteArray.size, List.size_toArray, hl]
      constructor <;> omega
    · cases hc

end JAM.Security
