/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.MLKEMTextSizeBound
import QL.Named.MLKEMSmallJ
import Mathlib.Data.Nat.Size

/-!
# Reduction of `smallJKeyFinderExponent ≤ C` to Three Concrete Structural Bounds `(D, A₁, A₂)`

Proves an explicit, `2^D`-free linear upper bound on `QL.MLKEMn256.smallJKeyFinderExponent`
from just three structural bounds on `smallJKeyFinderData.1`:
1. `treeDepth (QL.Machine.hosted smallJKeyFinderData.1.code) ≤ D`
2. `smallJKeyFinderData.1.a.1 ≤ A₁`
3. `smallJKeyFinderData.1.a.2 ≤ A₂`

Because `textSize_le_of_depth_le` eliminates `ShareCommon` and `Std.HashMap` and the bound on
`(timeCoef ... + 1).size` uses only `Nat.size` (`log₂`), no large powers of `2` are ever
materialized in Lean's kernel.
-/

namespace QL.MLKEMn256

open QL QL.Machine

/-! ## 1. `2^D`-Free Logarithmic Upper Bound on `(timeCoef k a 250 1 + 1).size` -/

private theorem size_mul_le (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  refine Nat.size_le.mpr ?_
  have hx : x < 2 ^ x.size := Nat.lt_size_self x
  have hy : y < 2 ^ y.size := Nat.lt_size_self y
  calc x * y < 2 ^ x.size * 2 ^ y.size := by
        by_cases hx0 : x = 0
        · subst hx0; simp
        · exact Nat.mul_lt_mul_of_lt_of_lt hx hy
    _ = 2 ^ (x.size + y.size) := (pow_add 2 x.size y.size).symm

private theorem size_add_le (x y : ℕ) : (x + y).size ≤ max x.size y.size + 1 := by
  refine Nat.size_le.mpr ?_
  have hx : x < 2 ^ max x.size y.size :=
    lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hy : y < 2 ^ max x.size y.size :=
    lt_of_lt_of_le (Nat.lt_size_self y) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  rw [pow_succ]; omega

private theorem size_pow_le (x n : ℕ) : (x ^ n).size ≤ n * x.size + 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have hmul := size_mul_le (x ^ m) x
    by_cases hm : m = 0
    · subst hm; simp
    · have hx : x < 2 ^ x.size := Nat.lt_size_self x
      have hpow : x ^ (m + 1) < (2 ^ x.size) ^ (m + 1) :=
        Nat.pow_lt_pow_left hx (Nat.succ_ne_zero m)
      rw [← pow_mul, Nat.mul_comm] at hpow
      have hsz : (x ^ (m + 1)).size ≤ (m + 1) * x.size := Nat.size_le.mpr hpow
      rw [pow_succ] at hsz
      omega

/-- Bit-length of `textSize c` bounded purely linearly in `D` whenever `treeDepth c ≤ D`. -/
theorem textSize_size_le_of_depth {c : BinaryTree} {D : ℕ} (hD : treeDepth c ≤ D) :
    (textSize c).size ≤ D + (2 * D + 8).size + 2 := by
  have h1 := textSize_le_of_depth_le hD
  have h2 : (textSize c).size ≤ ((2 ^ D + 1) * (2 * (D + 2) + 4)).size := Nat.size_le_size h1
  have h3 := size_mul_le (2 ^ D + 1) (2 * (D + 2) + 4)
  have h4 : (2 ^ D + 1).size ≤ D + 2 := by
    refine Nat.size_le.mpr ?_
    have hpow : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    have h4x : 2 ^ (D + 2) = 4 * 2 ^ D := by rw [pow_succ, pow_succ]; ring
    omega
  have h5 : 2 * (D + 2) + 4 = 2 * D + 8 := by omega
  rw [h5] at h2 h3
  omega

/-- Concrete linear upper bound on `(timeCoef k a 250 1 + 1).size` in terms of `k.size, a.1.size, a.2.size`. -/
theorem timeCoef_250_1_size_le (k : ℕ) (a : ℕ × ℕ) :
    (timeCoef k a 250 1 + 1).size ≤
      25 * k.size + (a.1.size + (a.2 + 1).size + k.size + 110).size + 335 := by
  unfold timeCoef
  generalize hT1_def : 2 ^ 204 * k = T1
  generalize hT2_def : (3 * 250 + 8 * (a.1.size + (a.2 + 1).size + (3 * k + 5).size) + 47) *
    (140 * (1 + 11) ^ 3) = T2
  generalize hP_def : (6 * k + 12) ^ 24 = P
  have hT1 : T1.size ≤ 205 + k.size := by
    rw [← hT1_def]
    have h := size_mul_le (2 ^ 204) k
    have h204 : (2 ^ 204).size ≤ 205 :=
      Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by decide))
    omega
  have h3k5 : (3 * k + 5).size ≤ k.size + 4 := by
    refine Nat.size_le.mpr ?_
    have hk : k < 2 ^ k.size := Nat.lt_size_self k
    have h1 : 1 ≤ 2 ^ k.size := Nat.one_le_two_pow
    have h16 : 2 ^ (k.size + 4) = 16 * 2 ^ k.size := by
      rw [pow_succ, pow_succ, pow_succ, pow_succ]; ring
    omega
  have hT2 : T2.size ≤ (a.1.size + (a.2 + 1).size + k.size + 110).size + 22 := by
    rw [← hT2_def]
    have h := size_mul_le (3 * 250 + 8 * (a.1.size + (a.2 + 1).size + (3 * k + 5).size) + 47)
      (140 * (1 + 11) ^ 3)
    have hc : (140 * (1 + 11) ^ 3).size ≤ 18 := Nat.size_le.mpr (by decide)
    have hlin : 3 * 250 + 8 * (a.1.size + (a.2 + 1).size + (3 * k + 5).size) + 47 ≤
        8 * (a.1.size + (a.2 + 1).size + k.size + 110) := by omega
    have hlin_sz : (8 * (a.1.size + (a.2 + 1).size + k.size + 110)).size ≤
        (a.1.size + (a.2 + 1).size + k.size + 110).size + 4 := by
      have hm := size_mul_le 8 (a.1.size + (a.2 + 1).size + k.size + 110)
      have h8 : (8 : ℕ).size ≤ 4 := Nat.size_le.mpr (by decide)
      omega
    have hle := Nat.size_le_size hlin
    omega
  have h6k12 : (6 * k + 12).size ≤ k.size + 5 := by
    refine Nat.size_le.mpr ?_
    have hk : k < 2 ^ k.size := Nat.lt_size_self k
    have h1 : 1 ≤ 2 ^ k.size := Nat.one_le_two_pow
    have h32 : 2 ^ (k.size + 5) = 32 * 2 ^ k.size := by
      rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ]; ring
    omega
  have hP : P.size ≤ 24 * k.size + 121 := by
    rw [← hP_def]
    have hp := size_pow_le (6 * k + 12) 24
    omega
  have hsum : (T1 + T2).size ≤ max T1.size T2.size + 1 := size_add_le T1 T2
  have hmul : ((T1 + T2) * P).size ≤ (T1 + T2).size + P.size := size_mul_le (T1 + T2) P
  have hadd1 : ((T1 + T2) * P + 1).size ≤ max ((T1 + T2) * P).size (1 : ℕ).size + 1 :=
    size_add_le ((T1 + T2) * P) 1
  have h1sz : (1 : ℕ).size ≤ 1 := Nat.size_le.mpr (by decide)
  clear hT1_def hT2_def hP_def
  omega

/-! ## 2. Exact Formula Relating `smallJKeyFinderExponent` to `(code, a)` -/

/-- Generic 0ms identity for `exists_conducts_two.xdata` (never unfolds the payload `P`). -/
private theorem exists_conducts_two_exponent_eq (K d c : ℕ)
    (P : (((BinaryTree × (Pol × Pol × Pol)) × Pol) × (Pol × Pol × Pol)) × (Pol × Pol × Pol)) :
    let q := @QL.Named.End.QL.Machine.exists_conducts_two.xdata K d c P
    q.K.size + 4 * q.d + q.c =
      (timeCoef (textSize (QL.Machine.hosted (QuasiProg.source q).code)) (QuasiProg.source q).a
        (8 * (K.size + d.size + c.size) + 90) c + 1).size +
      4 * (24 * (QuasiProg.source q).a.1 + ((K + 2).size + (d + 2)) * (2 * (24 * (QuasiProg.source q).a.2 + 24))) +
      c * (2 * (24 * (QuasiProg.source q).a.2 + 24)) := rfl

/-- Exact exponent formula for a `(Source × ℕ)` pair produced by `exists_runsTwice.xdata`. -/
private def expFormula (K d : ℕ) (res : Machine.Source × ℕ) : Prop :=
  res.2 =
    (timeCoef (textSize (QL.Machine.hosted res.1.code)) res.1.a
      (8 * (K.size + d.size + (1 : ℕ).size) + 90) 1 + 1).size +
    4 * (24 * res.1.a.1 + ((K + 2).size + (d + 2)) * (2 * (24 * res.1.a.2 + 24))) +
    1 * (2 * (24 * res.1.a.2 + 24))

/-- Generic 0ms identity for `exists_runsTwice.xdata` (never unfolds the payloads). -/
private theorem exists_runsTwice_exponent_eq
    (d₀ : (((BinaryTree × Pol) × Pol) → Pol → Pol) ×
      (((BinaryTree × Pol) × Pol) → (Pol × Pol) →
        (((BinaryTree × (Pol × Pol × Pol)) × Pol) × (Pol × Pol × Pol)) × (Pol × Pol × Pol)))
    {Q k₁ k₂ k₃ r₁ r₂ : ℕ}
    (d₁ d₂ d₃ : ((((BinaryTree × (Pol × Pol × Pol)) × Pol) × (Pol × Pol × Pol)) ×
      ((BinaryTree × Pol) × Pol))) :
    expFormula (4 * Q) (8 * max (max k₁ (max k₂ k₃)) 2 ^ 2)
      (@QL.Named.MinimalKEM.QL.Minimal.exists_runsTwice.xdata d₀ Q k₁ k₂ k₃ r₁ r₂ d₁ d₂ d₃) := by
  unfold expFormula
  dsimp only [QL.Named.MinimalKEM.QL.Minimal.exists_runsTwice.xdata, QL.Named.keep]
  exact exists_conducts_two_exponent_eq _ _ _ _

/-- 0ms kernel-safe eliminator for `smallJKeyFinderData` (never unfolds the inner `.xdata` payloads). -/
private theorem elim_smallJKeyFinderData
    (P : Machine.Source × ℕ → Prop)
    (h : ∀ (d₀ : _) (d₁ d₂ d₃ : _),
      P (@QL.Named.MinimalKEM.QL.Minimal.exists_runsTwice.xdata d₀ 25
        (max (2 + 2 + 1) (2 * 5 - 1)) (max (3 + 3 + 1) (2 * 5 - 1)) (max (4 + 4 + 1) (2 * 11 - 1))
        2 3 d₁ d₂ d₃)) :
    P smallJKeyFinderData := by
  unfold smallJKeyFinderData QL.Named.MLKEMSmallJ.QL.MLKEMn256.mlkem3329_smallJ_exists_data.xdata
  exact h _ _ _ _

private theorem expFormula_le_of_bounds {res : Machine.Source × ℕ} {D A₁ A₂ : ℕ}
    (hexp : expFormula 100 3528 res)
    (hD : treeDepth (QL.Machine.hosted res.1.code) ≤ D)
    (hA1 : res.1.a.1 ≤ A₁)
    (hA2 : res.1.a.2 ≤ A₂) :
    res.2 ≤
      25 * (D + (2 * D + 8).size + 2) +
        (A₁.size + (A₂ + 1).size + (D + (2 * D + 8).size + 2) + 110).size + 335 +
      4 * (24 * A₁ + 3537 * (48 * A₂ + 48)) +
      (48 * A₂ + 48) := by
  unfold expFormula at hexp
  have hs250 : 8 * ((100 : ℕ).size + (3528 : ℕ).size + (1 : ℕ).size) + 90 = 250 := by decide
  have hd3537 : (100 + 2 : ℕ).size + (3528 + 2) = 3537 := by decide
  rw [hs250, hd3537] at hexp
  rw [hexp]
  have htc := timeCoef_250_1_size_le (textSize (QL.Machine.hosted res.1.code)) res.1.a
  have hts := textSize_size_le_of_depth hD
  have ha1_sz : res.1.a.1.size ≤ A₁.size := Nat.size_le_size hA1
  have ha2_sz : (res.1.a.2 + 1).size ≤ (A₂ + 1).size := Nat.size_le_size (by omega)
  have hlog : (res.1.a.1.size + (res.1.a.2 + 1).size +
      (textSize (QL.Machine.hosted res.1.code)).size + 110).size ≤
      (A₁.size + (A₂ + 1).size + (D + (2 * D + 8).size + 2) + 110).size :=
    Nat.size_le_size (by omega)
  omega

private theorem expFormula_smallJ : expFormula 100 3528 smallJKeyFinderData := by
  refine elim_smallJKeyFinderData (expFormula 100 3528) fun d₀ d₁ d₂ d₃ => ?_
  have h := @exists_runsTwice_exponent_eq d₀ 25
    (max (2 + 2 + 1) (2 * 5 - 1)) (max (3 + 3 + 1) (2 * 5 - 1)) (max (4 + 4 + 1) (2 * 11 - 1))
    2 3 d₁ d₂ d₃
  have hKd : ((4 * 25 : ℕ), 8 * max (max (max (2 + 2 + 1) (2 * 5 - 1))
      (max (max (3 + 3 + 1) (2 * 5 - 1)) (max (4 + 4 + 1) (2 * 11 - 1)))) 2 ^ 2) = (100, 3528) := by
    decide
  exact (congrArg (fun p : ℕ × ℕ => expFormula p.1 p.2 _) hKd).mp h

private theorem after_eq_snd {α β : Type} (x : α × β) : QL.Named.after x = x.2 := rfl

/-- Exact structural upper bound on `smallJKeyFinderExponent` from `(D, A₁, A₂)`! -/
theorem smallJKeyFinderExponent_le_of_bounds
    {D A₁ A₂ : ℕ}
    (hD : treeDepth (QL.Machine.hosted smallJKeyFinderData.1.code) ≤ D)
    (hA1 : smallJKeyFinderData.1.a.1 ≤ A₁)
    (hA2 : smallJKeyFinderData.1.a.2 ≤ A₂) :
    smallJKeyFinderExponent ≤
      25 * (D + (2 * D + 8).size + 2) +
        (A₁.size + (A₂ + 1).size + (D + (2 * D + 8).size + 2) + 110).size + 335 +
      4 * (24 * A₁ + 3537 * (48 * A₂ + 48)) +
      (48 * A₂ + 48) := by
  change QL.Named.after smallJKeyFinderData ≤ _
  rw [after_eq_snd]
  exact @expFormula_le_of_bounds smallJKeyFinderData D A₁ A₂ expFormula_smallJ hD hA1 hA2

end QL.MLKEMn256
