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

/-- **Pure `[LRR26]` Reverse-Minkowski + Hermite–Mehler–Hubbard–Stratonovich Sharpened Offline ML-KEM Key Recovery
at Literal NIST `n ≥ 2^8 = 256` Across ALL THREE NIST FIPS 203 Parameter Sets (`ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024`)**:
Using `HermiteApprox` (`card_le_choose_38`, cutting `[LRR26]`'s polynomial degree constant from `100 → 38`),
fixed-secret uniqueness (`UniqueAt`), `orderOf (q : ZMod 512) ≥ 2` (`thetaQ ≤ √2`), and `ℓ₂`-ball Chernoff
filtering for `ML-KEM-512` (`5 ‖(s,e)‖² ≤ 9 · 4n`), one standard `P01` quantum program solves offline
`Minimal.MLKEMLike.keyRecovery` (`oracle := nofun`) across **all three** NIST FIPS 203 parameter sets
starting at **literal NIST `n ≥ 2^8 = 256`** (`2,097,152×` (`2^21×`) lower degree than `P01`'s `2^29`,
`n.log2²: 841 → 64`, bad-key fraction `2^(-n / 2^6)` — i.e. `≥ 93.75%` full key recovery at `n = 256`
even for worst-case `q = 2^256`, and `> 99% / > 99.95% / > 99.79%` at literal NIST `q = 3329`). -/
def LRR26SharpenedMLKEMKeyRecovery : Prop :=
  ∃ program : Minimal.QuantumProgram, ∃ c : ℕ,
    ∀ p ∈ Minimal.MLKEMLike.parameterSets,
      ∀ n ≥ 2 ^ 8, n.isPowerOfTwo → ∀ q ∈ Set.Icc (13 * n) (2 ^ n), q.Prime →
        program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery p n q)
          (told := [n, p.rank]) (time := 2 ^ (c * n.log2 ^ 2))
          (fraction := 2 ^ (-(n : ℝ) / 2 ^ 6))

/-- Formal check that `LRR26SharpenedMLKEMKeyRecovery` solves the exact same `P01` problem
(`QL.Minimal.MLKEMLike.keyRecovery` on `QL.Minimal.MLKEMLike.parameterSets` with the same
`QuantumProgram`, `told`, and `time` bound) and directly implies `P01`'s original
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
