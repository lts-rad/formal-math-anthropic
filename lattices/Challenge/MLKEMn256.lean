/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperDefs.P01.MLKEMn256

/-! # Pure Lattice-Geometry `ML-KEM` `n = 256` Challenge -/

/-- `LRR26SharpenedMLKEMKeyRecovery`: `[LRR26]` reverse-Minkowski + Hermite–Mehler–Hubbard–Stratonovich
sharpening lowering `P01`'s offline `MLKEMLike.keyRecovery` degree threshold from `n ≥ 2^29` to
`n ≥ 2^8 = 256` and tightening the bad-key fraction from `2^(-n/2^17)` to `2^(-n/2^6)` (`≥ 93.75%`
recovery at `n = 256`) for all three FIPS 203 parameter sets and every prime `q ∈ [13 * n, 2 ^ n]`,
with runtime bound `2 ^ (c * n.log2 ^ 2)` for an existentially quantified `c : ℕ`. -/
theorem QL.MLKEMn256.lrr26_sharpened_mlkem_key_recovery :
    _root_.QL.MLKEMn256.LRR26SharpenedMLKEMKeyRecovery := by sorry
