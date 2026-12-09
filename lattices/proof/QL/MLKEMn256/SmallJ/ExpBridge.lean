/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.MLKEMSmallJBound
import QL.MLKEMn256.SmallJ.LogTight

/-!
# Bignum-Free Exponential Bridge for `smallJKeyFinderExponent`

Combines `smallJKeyFinderExponent_le_of_bounds` (which is linear in `A₁`, `A₂`, and `D`, plus
logarithmic `.size` terms) with logarithmic bounds `treeDepth ≤ D`, `a.1 ≤ 2 ^ E₁`, and
`a.2 ≤ 2 ^ E₂` to yield

```lean
smallJKeyFinderExponent ≤ 2 ^ (expBoundLog D E₁ E₂)
```

without ever materializing `2 ^ E₁`, `2 ^ E₂`, or `2 ^ (expBoundLog D E₁ E₂)`.
-/

namespace QL.MLKEMn256

open QL QL.Machine

/-- Explicit closed-form binary-exponent upper bound on `smallJKeyFinderExponent` from
`treeDepth (QL.Machine.hosted smallJKeyFinderData.1.code) ≤ D`,
`smallJKeyFinderData.1.a.1 ≤ 2 ^ E₁`, and `smallJKeyFinderData.1.a.2 ≤ 2 ^ E₂`.

Uses only small `Nat` arithmetic (`+`, `*`, `Max.max`, `Nat.size`) and no `2 ^ _`, so
`expBoundLog D E₁ E₂` evaluates in microseconds without bignum materialization. -/
@[reducible] def expBoundLog (D E₁ E₂ : ℕ) : ℕ :=
  let L := 25 * (D + (2 * D + 8).size + 2) +
           (E₁ + E₂ + D + (2 * D + 8).size + 115).size + 679487
  Max.max L.size (Max.max (E₁ + 7) (E₂ + 20)) + 2

/-- Bignum-free bridge from `(D, E₁, E₂)` structural/log-scale bounds to an explicit
`2 ^ (expBoundLog D E₁ E₂)` bound on `smallJKeyFinderExponent`. -/
theorem smallJKeyFinderExponent_le_two_pow_of_log_bounds
    {D E₁ E₂ : ℕ}
    (hD : treeDepth (QL.Machine.hosted smallJKeyFinderData.1.code) ≤ D)
    (hA1 : smallJKeyFinderData.1.a.1 ≤ 2 ^ E₁)
    (hA2 : smallJKeyFinderData.1.a.2 ≤ 2 ^ E₂) :
    smallJKeyFinderExponent ≤ 2 ^ (expBoundLog D E₁ E₂) := by
  have hbase := smallJKeyFinderExponent_le_of_bounds hD hA1 hA2
  have hsz1 : (2 ^ E₁).size ≤ E₁ + 1 := size_two_pow_le E₁
  have hsz2 : (2 ^ E₂ + 1).size ≤ E₂ + 2 := by
    refine Nat.size_le.mpr ?_
    have h1 : 1 ≤ 2 ^ E₂ := Nat.one_le_two_pow
    have h4 : 2 ^ (E₂ + 2) = 4 * 2 ^ E₂ := by rw [pow_succ, pow_succ]; ring
    omega
  have hlog :
      ((2 ^ E₁).size + (2 ^ E₂ + 1).size + (D + (2 * D + 8).size + 2) + 110).size ≤
      (E₁ + E₂ + D + (2 * D + 8).size + 115).size :=
    Nat.size_le_size (by omega)
  set L := 25 * (D + (2 * D + 8).size + 2) +
           (E₁ + E₂ + D + (2 * D + 8).size + 115).size + 679487
  set M := Max.max L.size (Max.max (E₁ + 7) (E₂ + 20))
  have hlin : smallJKeyFinderExponent ≤ L + 96 * 2 ^ E₁ + 679152 * 2 ^ E₂ := by
    dsimp only [L]
    omega
  have hL : L ≤ 2 ^ M :=
    le_trans (nat_le_two_pow_size L) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have h1 : 96 * 2 ^ E₁ ≤ 2 ^ M := by
    calc 96 * 2 ^ E₁ ≤ 2 ^ 7 * 2 ^ E₁ := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (7 + E₁) := (pow_add 2 7 E₁).symm
      _ = 2 ^ (E₁ + 7) := by rw [Nat.add_comm]
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h2 : 679152 * 2 ^ E₂ ≤ 2 ^ M := by
    calc 679152 * 2 ^ E₂ ≤ 2 ^ 20 * 2 ^ E₂ := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (20 + E₂) := (pow_add 2 20 E₂).symm
      _ = 2 ^ (E₂ + 20) := by rw [Nat.add_comm]
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hsum : L + 96 * 2 ^ E₁ + 679152 * 2 ^ E₂ ≤ 2 ^ (M + 2) := by
    have h4 : 2 ^ (M + 2) = 4 * 2 ^ M := by rw [pow_succ, pow_succ]; ring
    omega
  exact le_trans hlin hsum

/-- Monotone corollary allowing a concrete small-`Nat` certificate `expBoundLog D E₁ E₂ ≤ C`
(discharged via `by decide` or `by omega`) without expanding `2 ^ C`. -/
theorem smallJKeyFinderExponent_le_two_pow_of_log_bounds_le
    {D E₁ E₂ C : ℕ}
    (hD : treeDepth (QL.Machine.hosted smallJKeyFinderData.1.code) ≤ D)
    (hA1 : smallJKeyFinderData.1.a.1 ≤ 2 ^ E₁)
    (hA2 : smallJKeyFinderData.1.a.2 ≤ 2 ^ E₂)
    (hC : expBoundLog D E₁ E₂ ≤ C) :
    smallJKeyFinderExponent ≤ 2 ^ C :=
  le_trans (smallJKeyFinderExponent_le_two_pow_of_log_bounds hD hA1 hA2)
    (Nat.pow_le_pow_right (by omega) hC)

/-- Sharper `E₁ + 7` bridge when the `96 * 2 ^ E₁` term dominates (`L.size ≤ E₁ + 4` and
`E₂ + 20 ≤ E₁ + 4`), avoiding the `+ 2` sum-of-three-terms slack (`16 + 96 + 16 = 128 = 2 ^ 7`). -/
theorem smallJKeyFinderExponent_le_two_pow_tight
    {D E₁ E₂ C : ℕ}
    (hD : treeDepth (QL.Machine.hosted smallJKeyFinderData.1.code) ≤ D)
    (hA1 : smallJKeyFinderData.1.a.1 ≤ 2 ^ E₁)
    (hA2 : smallJKeyFinderData.1.a.2 ≤ 2 ^ E₂)
    (hLsz : (25 * (D + (2 * D + 8).size + 2) +
             (E₁ + E₂ + D + (2 * D + 8).size + 115).size + 679487).size ≤ E₁ + 4)
    (hE2 : E₂ + 20 ≤ E₁ + 4)
    (hC : E₁ + 7 ≤ C) :
    smallJKeyFinderExponent ≤ 2 ^ C := by
  have hbase := smallJKeyFinderExponent_le_of_bounds hD hA1 hA2
  have hsz1 : (2 ^ E₁).size ≤ E₁ + 1 := size_two_pow_le E₁
  have hsz2 : (2 ^ E₂ + 1).size ≤ E₂ + 2 := by
    refine Nat.size_le.mpr ?_
    have h1 : 1 ≤ 2 ^ E₂ := Nat.one_le_two_pow
    have h4 : 2 ^ (E₂ + 2) = 4 * 2 ^ E₂ := by rw [pow_succ, pow_succ]; ring
    omega
  have hlog :
      ((2 ^ E₁).size + (2 ^ E₂ + 1).size + (D + (2 * D + 8).size + 2) + 110).size ≤
      (E₁ + E₂ + D + (2 * D + 8).size + 115).size :=
    Nat.size_le_size (by omega)
  set L := 25 * (D + (2 * D + 8).size + 2) +
           (E₁ + E₂ + D + (2 * D + 8).size + 115).size + 679487
  have hlin : smallJKeyFinderExponent ≤ L + 96 * 2 ^ E₁ + 679152 * 2 ^ E₂ := by
    dsimp only [L]; omega
  have h16 : 2 ^ (E₁ + 4) = 16 * 2 ^ E₁ := by rw [pow_add]; ring
  have h128 : 2 ^ (E₁ + 7) = 128 * 2 ^ E₁ := by rw [pow_add]; ring
  have hL : L ≤ 16 * 2 ^ E₁ := by
    rw [← h16]
    exact le_trans (nat_le_two_pow_size L) (Nat.pow_le_pow_right (by omega) hLsz)
  have h2 : 679152 * 2 ^ E₂ ≤ 16 * 2 ^ E₁ := by
    rw [← h16]
    calc 679152 * 2 ^ E₂ ≤ 2 ^ 20 * 2 ^ E₂ := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (E₂ + 20) := by rw [← pow_add, Nat.add_comm]
      _ ≤ 2 ^ (E₁ + 4) := Nat.pow_le_pow_right (by omega) hE2
  have hsum : smallJKeyFinderExponent ≤ 2 ^ (E₁ + 7) := by omega
  exact le_trans hsum (Nat.pow_le_pow_right (by omega) hC)

end QL.MLKEMn256
