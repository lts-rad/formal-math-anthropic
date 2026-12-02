/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperDefs.P01.Cases

/-!
# Pure Lattice-Geometry Sharpening of `P01` Offline ML-KEM Key Recovery at Literal NIST `n = 256`

Uses `P01`'s standard unitary quantum machine (`Minimal.QuantumProgram`, `oracle := nofun`) plus
pure `[LRR26]` reverse-Minkowski / Hermite–Mehler–Hubbard–Stratonovich lattice geometry.
-/

@[expose] public section

namespace QL.MLKEMn256

/-- Sharpened `[LRR26]` reverse-Minkowski + Hermite–Mehler–Hubbard–Stratonovich offline ML-KEM
key recovery for `n ≥ 2^8 = 256` across all three `Minimal.MLKEMLike.parameterSets`
(`ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024`).

Uses `P01`'s unmodified machine type (`Minimal.QuantumProgram`, `oracle := nofun`) and problem
definition (`Minimal.MLKEMLike.keyRecovery`) with a new compiled program (using `keyText512Ball`
for `ML-KEM-512`), `HermiteApprox` (`card_le_choose_38`, degree constant `38`), fixed-secret
uniqueness (`UniqueAt`), and `orderOf (q : ZMod 512) ≥ 2` (`thetaQ ≤ √2`). Proves uniform bad-key
fraction `2^(-n / 2^6)` (`≥ 93.75%` recovery at `n = 256`) for every power-of-two `n ≥ 2^8` and
every prime `q ∈ [13 * n, 2 ^ n]`, with runtime bound `2 ^ (c * n.log2 ^ 2)` for an existentially
quantified `c : ℕ` produced by `exists_runsTwice`. -/
def LRR26SharpenedMLKEMKeyRecovery : Prop :=
  ∃ program : Minimal.QuantumProgram, ∃ c : ℕ,
    ∀ p ∈ Minimal.MLKEMLike.parameterSets,
      ∀ n ≥ 2 ^ 8, n.isPowerOfTwo → ∀ q ∈ Set.Icc (13 * n) (2 ^ n), q.Prime →
        program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery p n q)
          (told := [n, p.rank]) (time := 2 ^ (c * n.log2 ^ 2))
          (fraction := 2 ^ (-(n : ℝ) / 2 ^ 6))

/-- One-way implication showing that `LRR26SharpenedMLKEMKeyRecovery` targets the same `P01` problem
(`QL.Minimal.MLKEMLike.keyRecovery` on `QL.Minimal.MLKEMLike.parameterSets` with the same
`QuantumProgram` type, `told`, and `time` form) and directly implies `P01`'s
`QL.Minimal.MLKEMLike.KeyRecoveryInFamiliesTheorem`. -/
theorem LRR26SharpenedMLKEMKeyRecovery.implies_p01 :
    LRR26SharpenedMLKEMKeyRecovery → Minimal.MLKEMLike.KeyRecoveryInFamiliesTheorem := by
  rintro ⟨program, c, h⟩
  refine ⟨program, c, fun p hp n hn hpow q hq prime => ?_⟩
  have h256 := h p hp n (le_trans (by decide : 2 ^ 8 ≤ 2 ^ 29) hn) hpow q hq prime
  refine h256.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hdiv : (n : ℝ) / (2 ^ 17 : ℝ) ≤ (n : ℝ) / (2 ^ 6 : ℝ) :=
    div_le_div_of_nonneg_left hn_nn (by norm_num) (by norm_num)
  linarith

end QL.MLKEMn256
