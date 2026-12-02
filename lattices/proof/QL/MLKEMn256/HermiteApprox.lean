/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Fourier.Exp
public import QL.Gauss.Subgauss.Basic
public import QL.Lattice.Euclid.Basic
import QL.Lattice.ReverseMinkowski.Count
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! # Hermite–Mehler–Hubbard–Stratonovich Sharpening of `[LRR26]`

Replaces the naive Taylor polynomial in `[LRR26, Lemma 4.3]` (`Approximation.lean`, constant `4 e² π ≈ 92.85`,
implemented as `100`) with a **Hermite polynomial expansion** bounded via:
1. **Gaussian integral representation** `He_k(y) = (√(2π))⁻¹ ∫ (y + i g)^k e^{-g²/2} dg`,
2. **Mehler's formula** `∑' k, (u^k / k!) He_k(y)² = (1 - u²)^(-1/2) exp(u/(1+u) y²)` (`0 ≤ u < 1`),
3. **Hubbard–Stratonovich** under any `Subgauss μ id √e` measure:
   `∫ exp(λ y²) dμ ≤ (1 - 2λ)^(-1/2)` for `0 ≤ λ < 1/2`,
4. **Universal sub-Gaussian Hermite `L²` bound**: `∫ ‖He_k(y)‖² dμ ≤ e (k + 1) k!`,
5. **Minkowski `L²` truncation bound**: degree `d = ⌊38 r²⌋₊` achieves `L²` squared error `≤ 1/2`
   (cutting `[LRR26]`'s `100` down to `38`, asymptotically `2 π e ≈ 17.08`).
-/

public section

namespace QL.MLKEMn256

open Real MeasureTheory
open scoped InnerProductSpace Nat ENNReal

/-! ## Step 1: Standard Gaussian Integral Identities -/

private theorem integrable_std_gaussian : Integrable (fun g : ℝ => Real.exp (-g ^ 2 / 2)) volume := by
  have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, neg_mul] using h

private theorem integral_std_gaussian : ∫ g : ℝ, Real.exp (-g ^ 2 / 2) = √(2 * π) := by
  have h := integral_gaussian (1 / 2 : ℝ)
  have heq : (fun g : ℝ => Real.exp (-g ^ 2 / 2)) = fun g : ℝ => Real.exp (-(1 / 2 : ℝ) * g ^ 2) := by
    ext g; congr 1; ring
  rw [heq, h]
  congr 1
  ring

private theorem integrable_real_gaussian_linear (a : ℝ) :
    Integrable (fun g : ℝ => Real.exp (a * g - g ^ 2 / 2)) volume := by
  have h : (fun g : ℝ => Real.exp (a * g - g ^ 2 / 2)) =
      fun g : ℝ => Real.exp (a ^ 2 / 2) * Real.exp (-(g - a) ^ 2 / 2) := by
    ext g; rw [← Real.exp_add]; congr 1; ring
  rw [h]
  exact (integrable_std_gaussian.comp_sub_right a).const_mul _

private theorem integral_real_gaussian_linear (a : ℝ) :
    ∫ g : ℝ, Real.exp (a * g - g ^ 2 / 2) = √(2 * π) * Real.exp (a ^ 2 / 2) := by
  have h : (fun g : ℝ => Real.exp (a * g - g ^ 2 / 2)) =
      fun g : ℝ => Real.exp (a ^ 2 / 2) * Real.exp (-(g - a) ^ 2 / 2) := by
    ext g; rw [← Real.exp_add]; congr 1; ring
  rw [h, integral_const_mul, integral_sub_right_eq_self (fun g => Real.exp (-g ^ 2 / 2)) a,
    integral_std_gaussian, mul_comm]

private theorem integrable_cexp_gaussian_quad {b : ℂ} (hb : 0 < b.re) (c : ℂ) :
    Integrable (fun g : ℝ => Complex.exp (-b * (g : ℂ) ^ 2 + c * (g : ℂ))) volume := by
  have hnorm : ∀ g : ℝ, ‖Complex.exp (-b * (g : ℂ) ^ 2 + c * (g : ℂ))‖ =
      Real.exp (-b.re * g ^ 2 + c.re * g) := by
    intro g
    rw [Complex.norm_exp]
    congr 1
    simp [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hbound : Integrable (fun g : ℝ => Real.exp (-b.re * g ^ 2 + c.re * g)) volume := by
    have hsq : (fun g : ℝ => Real.exp (-b.re * g ^ 2 + c.re * g)) =
        fun g : ℝ => Real.exp (c.re ^ 2 / (4 * b.re)) * Real.exp (-b.re * (g - c.re / (2 * b.re)) ^ 2) := by
      ext g; rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [hsq]
    exact ((integrable_exp_neg_mul_sq hb).comp_sub_right _).const_mul _
  exact hbound.mono (by fun_prop) (Filter.Eventually.of_forall fun g => by rw [hnorm g, Real.norm_of_nonneg (Real.exp_pos _).le])

private theorem integral_std_gaussian_cexp (c : ℂ) :
    ∫ g : ℝ, Complex.exp (c * (g : ℂ) - (g : ℂ) ^ 2 / 2) =
      (√(2 * π) : ℂ) * Complex.exp (c ^ 2 / 2) := by
  set a : ℝ := c.re
  set b : ℝ := c.im
  have hc : c = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im c).symm
  have hshift : (fun g : ℝ => Complex.exp (c * (g : ℂ) - (g : ℂ) ^ 2 / 2)) =
      fun g : ℝ => Complex.exp (c ^ 2 / 2) *
        Complex.exp (-(1 / 2 : ℂ) * (((g - a : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * Complex.I) ^ 2) := by
    ext g
    rw [← Complex.exp_add, hc]
    congr 1
    push_cast
    ring
  rw [hshift, integral_const_mul,
    integral_sub_right_eq_self (fun g : ℝ => Complex.exp (-(1 / 2 : ℂ) * ((g : ℂ) + ((-b : ℝ) : ℂ) * Complex.I) ^ 2)) a]
  have h12 : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  rw [GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I h12 (-b)]
  have hsqrt : ((π : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = (√(2 * π) : ℂ) := by
    have h2pi : (π : ℂ) / (1 / 2 : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h2pi, hhalf, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  rw [hsqrt, mul_comm]

private theorem integral_scaled_gaussian_cexp {α : ℝ} (hα : 0 < α) (c : ℂ) :
    ∫ g : ℝ, Complex.exp (-(α : ℂ) / 2 * (g : ℂ) ^ 2 + c * (g : ℂ)) =
      (√(2 * π / α) : ℂ) * Complex.exp (c ^ 2 / (2 * (α : ℂ))) := by
  have hsqrt_pos : 0 < √α := Real.sqrt_pos.2 hα
  have hsub := Measure.integral_comp_mul_left (g := fun u : ℝ =>
    Complex.exp (-(u : ℂ) ^ 2 / 2 + (c / (√α : ℂ)) * (u : ℂ))) (a := √α)
  have hfun : (fun g : ℝ => Complex.exp (-(α : ℂ) / 2 * (g : ℂ) ^ 2 + c * (g : ℂ))) =
      fun g : ℝ => Complex.exp (-((√α * g : ℝ) : ℂ) ^ 2 / 2 + (c / (√α : ℂ)) * ((√α * g : ℝ) : ℂ)) := by
    ext g
    have hsq : ((√α : ℝ) : ℂ) ^ 2 = (α : ℂ) := by exact_mod_cast Real.sq_sqrt hα.le
    have hne : ((√α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqrt_pos.ne'
    congr 1
    push_cast
    field_simp [hne]
    rw [hsq]
    ring
  rw [hfun, hsub, abs_of_pos (inv_pos.2 hsqrt_pos)]
  have hcomm : (fun u : ℝ => Complex.exp (-(u : ℂ) ^ 2 / 2 + (c / (√α : ℂ)) * (u : ℂ))) =
      fun u : ℝ => Complex.exp ((c / (√α : ℂ)) * (u : ℂ) - (u : ℂ) ^ 2 / 2) := by
    ext u; congr 1; ring
  rw [hcomm, integral_std_gaussian_cexp (c / (√α : ℂ))]
  have hsq : ((√α : ℝ) : ℂ) ^ 2 = (α : ℂ) := by exact_mod_cast Real.sq_sqrt hα.le
  have hne : ((√α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqrt_pos.ne'
  rw [Complex.real_smul, ← mul_assoc]
  congr 1
  · rw [Real.sqrt_div (by positivity), Complex.ofReal_div, Complex.ofReal_inv, div_eq_inv_mul, mul_comm]
  · congr 1
    rw [div_pow, hsq]
    field_simp [hne]

/-! ## Step 2: Hermite Polynomials via Gaussian Integral Representation -/

/-- Probabilists' Hermite polynomial `He_k(y)` defined directly via its Gaussian integral representation
`He_k(y) = (√(2π))⁻¹ ∫ (y + i g)^k e^{-g²/2} dg`. -/
private noncomputable def heC (k : ℕ) (y : ℝ) : ℂ :=
  (√(2 * π) : ℂ)⁻¹ * ∫ g : ℝ, ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2)

private theorem integrable_pow_mul_std_gaussian (k : ℕ) :
    Integrable (fun g : ℝ => |g| ^ k * Real.exp (-g ^ 2 / 2)) volume := by
  have hint : Integrable (fun g : ℝ => ((4 : ℝ) ^ k * (k ! : ℝ) * Real.exp (1 / 16)) * Real.exp (-g ^ 2 / 4)) volume := by
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
    have heq : (fun g : ℝ => Real.exp (-g ^ 2 / 4)) = fun g : ℝ => Real.exp (-(1 / 4 : ℝ) * g ^ 2) := by
      ext g; congr 1; ring
    exact (heq ▸ h).const_mul _
  refine hint.mono (by fun_prop) (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hpow : (|g| / 4) ^ k / (k ! : ℝ) ≤ Real.exp (|g| / 4) :=
    Real.pow_div_factorial_le_exp (|g| / 4) (by positivity) k
  have h1 : |g| ^ k ≤ (4 : ℝ) ^ k * (k ! : ℝ) * Real.exp (|g| / 4) := by
    rw [div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)] at hpow
    linarith
  have h2 : |g| / 4 - g ^ 2 / 2 ≤ 1 / 16 - g ^ 2 / 4 := by
    have : 0 ≤ (|g| / 2 - 1 / 4) ^ 2 := sq_nonneg _
    have hsq : |g| ^ 2 = g ^ 2 := sq_abs g
    nlinarith
  calc |g| ^ k * Real.exp (-g ^ 2 / 2)
      ≤ ((4 : ℝ) ^ k * (k ! : ℝ) * Real.exp (|g| / 4)) * Real.exp (-g ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (4 : ℝ) ^ k * (k ! : ℝ) * Real.exp (|g| / 4 + (-g ^ 2 / 2)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ (4 : ℝ) ^ k * (k ! : ℝ) * Real.exp (1 / 16 + (-g ^ 2 / 4)) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    _ = ((4 : ℝ) ^ k * (k ! : ℝ) * Real.exp (1 / 16)) * Real.exp (-g ^ 2 / 4) := by rw [Real.exp_add]; ring

private theorem norm_integral_le_toReal_lintegral {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {f : E → ℂ} (hf : ∫⁻ x, ‖f x‖ₑ ∂ν ≠ ⊤) :
    ‖∫ x, f x ∂ν‖ ≤ (∫⁻ x, ‖f x‖ₑ ∂ν).toReal := by
  have h1 : ‖∫ x, f x ∂ν‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∂ν := enorm_integral_le_lintegral_enorm f
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal hf).1 h1

private theorem integrable_he_integrand (k : ℕ) (y : ℝ) :
    Integrable (fun g : ℝ => ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2)) volume := by
  have hdom : Integrable (fun g : ℝ => (2 : ℝ) ^ k * (|y| ^ k * Real.exp (-g ^ 2 / 2) + |g| ^ k * Real.exp (-g ^ 2 / 2))) volume :=
    ((integrable_std_gaussian.const_mul (|y| ^ k)).add (integrable_pow_mul_std_gaussian k)).const_mul _
  refine hdom.mono (by fun_prop) (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_pow]
  have hexp : ‖Complex.exp (-(g : ℂ) ^ 2 / 2)‖ = Real.exp (-g ^ 2 / 2) := by
    rw [Complex.norm_exp]; congr 1; simp [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hexp]
  have hsum : ‖(y : ℂ) + Complex.I * (g : ℂ)‖ ≤ |y| + |g| := by
    calc ‖(y : ℂ) + Complex.I * (g : ℂ)‖
        ≤ ‖(y : ℂ)‖ + ‖Complex.I * (g : ℂ)‖ := norm_add_le _ _
      _ = |y| + |g| := by simp
  have hpow : (|y| + |g|) ^ k ≤ (2 : ℝ) ^ k * (|y| ^ k + |g| ^ k) := by
    have hmax : |y| + |g| ≤ 2 * max |y| |g| := by linarith [le_max_left |y| |g|, le_max_right |y| |g|]
    calc (|y| + |g|) ^ k ≤ (2 * max |y| |g|) ^ k := pow_le_pow_left₀ (by positivity) hmax k
      _ = (2 : ℝ) ^ k * (max |y| |g|) ^ k := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ k * (|y| ^ k + |g| ^ k) := by
            gcongr
            rcases max_choice |y| |g| with h | h <;> rw [h]
            · exact le_add_of_nonneg_right (by positivity)
            · exact le_add_of_nonneg_left (by positivity)
  have hle : ‖(y : ℂ) + Complex.I * (g : ℂ)‖ ^ k ≤ (2 : ℝ) ^ k * (|y| ^ k + |g| ^ k) :=
    (pow_le_pow_left₀ (norm_nonneg _) hsum k).trans hpow
  calc ‖(y : ℂ) + Complex.I * (g : ℂ)‖ ^ k * Real.exp (-g ^ 2 / 2)
      ≤ ((2 : ℝ) ^ k * (|y| ^ k + |g| ^ k)) * Real.exp (-g ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = (2 : ℝ) ^ k * (|y| ^ k * Real.exp (-g ^ 2 / 2) + |g| ^ k * Real.exp (-g ^ 2 / 2)) := by ring

/-- `heC k y` is a real-valued function (its complex conjugate equals itself). -/
private theorem conj_heC (k : ℕ) (y : ℝ) : starRingEnd ℂ (heC k y) = heC k y := by
  unfold heC
  rw [map_mul, map_inv₀, Complex.conj_ofReal]
  congr 1
  rw [← integral_conj]
  have hneg := MeasureTheory.integral_neg_eq_self (fun g : ℝ =>
    ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2)) volume
  rw [← hneg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [map_mul, map_pow, map_add, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  have h1 : (y : ℂ) + -Complex.I * (g : ℂ) = (y : ℂ) + Complex.I * -(g : ℂ) := by ring
  have h2 : -((g : ℂ) ^ 2) / 2 = -((-(g : ℂ)) ^ 2) / 2 := by ring
  rw [h1, h2]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

private theorem heC_sq_eq_norm_sq (k : ℕ) (y : ℝ) :
    heC k y ^ 2 = ((‖heC k y‖ ^ 2 : ℝ) : ℂ) := by
  have h : heC k y * starRingEnd ℂ (heC k y) = ((‖heC k y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [conj_heC] at h
  rwa [sq]

/-- `heC k` is a degree-`≤ k` polynomial in `y`. -/
private theorem heC_eq_poly (k : ℕ) :
    ∃ c : Fin (k + 1) → ℂ, ∀ y : ℝ, heC k y = ∑ j : Fin (k + 1), c j * (y : ℂ) ^ (j : ℕ) := by
  refine ⟨fun j => (√(2 * π) : ℂ)⁻¹ * ((k.choose j : ℂ) *
    ∫ g : ℝ, (Complex.I * (g : ℂ)) ^ (k - (j : ℕ)) * Complex.exp (-(g : ℂ) ^ 2 / 2)), fun y => ?_⟩
  unfold heC
  have hexp : (fun g : ℝ => ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2)) =
      fun g : ℝ => ∑ j : Fin (k + 1), ((k.choose j : ℂ) * (y : ℂ) ^ (j : ℕ)) *
        ((Complex.I * (g : ℂ)) ^ (k - (j : ℕ)) * Complex.exp (-(g : ℂ) ^ 2 / 2)) := by
    ext g
    rw [add_pow, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hexp, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    ring
  · intro j _
    have hi : Integrable (fun g : ℝ => (Complex.I * (g : ℂ)) ^ (k - (j : ℕ)) * Complex.exp (-(g : ℂ) ^ 2 / 2)) volume := by
      simpa using integrable_he_integrand (k - (j : ℕ)) 0
    exact hi.const_mul _

/-! ## Step 3: Hermite Generating Function for `ee z` -/

private theorem hasSum_cexp (z : ℂ) : HasSum (fun k : ℕ => z ^ k / (k ! : ℂ)) (Complex.exp z) := by
  have h := NormedSpace.expSeries_div_hasSum_exp z
  rwa [Complex.exp_eq_exp_ℂ]

private theorem hasSum_rexp (x : ℝ) : HasSum (fun k : ℕ => x ^ k / (k ! : ℝ)) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rwa [Real.exp_eq_exp_ℝ]

private theorem heC_generating (t : ℂ) (y : ℝ) :
    HasSum (fun k : ℕ => t ^ k / (k ! : ℂ) * heC k y) (Complex.exp (t * (y : ℂ) - t ^ 2 / 2)) := by
  -- Use `integral_tsum` on `f k g = t^k / k! * (y + I * g)^k * exp(-g^2 / 2)`
  have hsum_g : ∀ g : ℝ,
      HasSum (fun k : ℕ => t ^ k / (k ! : ℂ) * ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2))
        (Complex.exp (t * ((y : ℂ) + Complex.I * (g : ℂ))) * Complex.exp (-(g : ℂ) ^ 2 / 2)) := by
    intro g
    have h1 := (hasSum_cexp (t * ((y : ℂ) + Complex.I * (g : ℂ)))).mul_right (Complex.exp (-(g : ℂ) ^ 2 / 2))
    refine h1.congr_fun fun k => ?_
    rw [mul_pow, div_mul_eq_mul_div]
  -- Total `lintegral` sum is finite: dominated by `∫ exp(‖t‖*(|y| + |g|) - g^2/2) < ∞`
  have htsum_ne_top : (∑' k : ℕ, ∫⁻ g : ℝ,
      ‖t ^ k / (k ! : ℂ) * ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2)‖ₑ) ≠ ⊤ := by
    have hle : (∑' k : ℕ, ∫⁻ g : ℝ,
        ‖t ^ k / (k ! : ℂ) * ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2)‖ₑ) ≤
        ∫⁻ g : ℝ, ENNReal.ofReal (Real.exp (‖t‖ * (|y| + |g|) - g ^ 2 / 2)) := by
      rw [← lintegral_tsum (fun k => by fun_prop)]
      refine lintegral_mono fun g => ?_
      have hterm : ∀ k : ℕ,
          ‖t ^ k / (k ! : ℂ) * ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2)‖ₑ ≤
          ENNReal.ofReal ((‖t‖ * (|y| + |g|)) ^ k / (k ! : ℝ) * Real.exp (-g ^ 2 / 2)) := by
        intro k
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
        have hexp : ‖Complex.exp (-(g : ℂ) ^ 2 / 2)‖ = Real.exp (-g ^ 2 / 2) := by
          rw [Complex.norm_exp]; congr 1; simp [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        rw [hexp, mul_pow, div_mul_eq_mul_div]
        gcongr
        calc ‖(y : ℂ) + Complex.I * (g : ℂ)‖ ≤ ‖(y : ℂ)‖ + ‖Complex.I * (g : ℂ)‖ := norm_add_le _ _
          _ = |y| + |g| := by simp
      refine (ENNReal.tsum_le_tsum hterm).trans ?_
      have hs := (hasSum_rexp (‖t‖ * (|y| + |g|))).mul_right (Real.exp (-g ^ 2 / 2))
      rw [← Real.exp_add] at hs
      have hsub : ‖t‖ * (|y| + |g|) + -g ^ 2 / 2 = ‖t‖ * (|y| + |g|) - g ^ 2 / 2 := by ring
      rw [hsub] at hs
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable, hs.tsum_eq]
    refine ne_top_of_le_ne_top ?_ hle
    have hint_dom : Integrable (fun g : ℝ => Real.exp (‖t‖ * (|y| + |g|) - g ^ 2 / 2)) volume := by
      have h1 : Integrable (fun g : ℝ => Real.exp (‖t‖ * |y|) *
          (Real.exp (‖t‖ * g - g ^ 2 / 2) + Real.exp ((-‖t‖) * g - g ^ 2 / 2))) volume :=
        ((integrable_real_gaussian_linear ‖t‖).add (integrable_real_gaussian_linear (-‖t‖))).const_mul _
      refine h1.mono (by fun_prop) (Filter.Eventually.of_forall fun g => ?_)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      rcases le_or_gt 0 g with hg | hg
      · rw [abs_of_nonneg hg, mul_add, add_sub_assoc, Real.exp_add]
        gcongr; linarith [Real.exp_pos ((-‖t‖) * g - g ^ 2 / 2)]
      · rw [abs_of_neg hg, mul_add, add_sub_assoc, Real.exp_add]
        have : ‖t‖ * -g - g ^ 2 / 2 = (-‖t‖) * g - g ^ 2 / 2 := by ring
        rw [this]
        gcongr; linarith [Real.exp_pos (‖t‖ * g - g ^ 2 / 2)]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_dom (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  have heq_tsum : ∫ g : ℝ, ∑' k : ℕ,
      (t ^ k / (k ! : ℂ) * ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2)) =
      ∑' k : ℕ, ∫ g : ℝ,
        (t ^ k / (k ! : ℂ) * ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2)) :=
    MeasureTheory.integral_tsum (fun k => (by fun_prop)) htsum_ne_top
  have hs_int : Summable (fun k : ℕ => ∫ g : ℝ,
      (t ^ k / (k ! : ℂ) * ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2))) := by
    refine Summable.of_norm ?_
    have h1 : ∀ k, ‖∫ g : ℝ, (t ^ k / (k ! : ℂ) * ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2))‖ ≤
        (∫⁻ g : ℝ, ‖t ^ k / (k ! : ℂ) * ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2)‖ₑ).toReal := by
      intro k
      exact norm_integral_le_toReal_lintegral (ne_top_of_le_ne_top htsum_ne_top
        (ENNReal.le_tsum (f := fun k => ∫⁻ g : ℝ,
          ‖t ^ k / (k ! : ℂ) * ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2)‖ₑ) k))
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h1 ?_
    exact ENNReal.summable_toReal htsum_ne_top
  have hval : ∫ g : ℝ, ∑' k : ℕ,
      (t ^ k / (k ! : ℂ) * ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2)) =
      (√(2 * π) : ℂ) * Complex.exp (t * (y : ℂ) - t ^ 2 / 2) := by
    have hcongr : (fun g : ℝ => ∑' k : ℕ,
        (t ^ k / (k ! : ℂ) * ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2))) =
        fun g : ℝ => Complex.exp (t * (y : ℂ)) * Complex.exp ((t * Complex.I) * (g : ℂ) - (g : ℂ) ^ 2 / 2) := by
      ext g
      rw [(hsum_g g).tsum_eq, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    rw [hcongr, integral_const_mul, integral_std_gaussian_cexp (t * Complex.I)]
    rw [← mul_assoc, mul_comm (Complex.exp _) (√(2 * π) : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2
    rw [mul_pow, Complex.I_sq]
    ring
  have hhas : HasSum (fun k : ℕ => ∫ g : ℝ,
      (t ^ k / (k ! : ℂ) * ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2)))
      ((√(2 * π) : ℂ) * Complex.exp (t * (y : ℂ) - t ^ 2 / 2)) := by
    rw [← hval, heq_tsum]
    exact hs_int.hasSum
  have hsqrt_ne : (√(2 * π) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0 < 2 * π)).ne'
  have hmul := hhas.mul_left (√(2 * π) : ℂ)⁻¹
  rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul] at hmul
  refine hmul.congr_fun fun k => ?_
  unfold heC
  rw [show (fun g : ℝ => t ^ k / (k ! : ℂ) * ((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2)) =
      fun g : ℝ => (t ^ k / (k ! : ℂ)) * (((y : ℂ) + Complex.I * (g : ℂ)) ^ k * Complex.exp (-(g : ℂ) ^ 2 / 2)) by
        ext g; ring]
  rw [integral_const_mul]
  ring

/-! ## Step 4: Mehler's Formula Upper Bound -/

/-- Mehler's formula: for `0 ≤ u < 1` and `y : ℝ`,
`(u^k / k!) * ‖heC k y‖^2 ≤ (√(1 - u^2))⁻¹ * Real.exp (u / (1 + u) * y^2)`. -/
private theorem mehler_term_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (y : ℝ) (k : ℕ) :
    u ^ k / (k ! : ℝ) * ‖heC k y‖ ^ 2 ≤ (√(1 - u ^ 2))⁻¹ * Real.exp (u / (1 + u) * y ^ 2) := by
  -- Evaluate `∑' j, (u^j / j!) * (heC j y)^2` via 2D Gaussian integral on `ℝ × ℝ`
  set f : ℕ → ℝ × ℝ → ℂ := fun j p =>
    ((u : ℂ) ^ j / (j ! : ℂ)) *
      ((((y : ℂ) + Complex.I * (p.1 : ℂ)) * ((y : ℂ) + Complex.I * (p.2 : ℂ))) ^ j *
        Complex.exp (-(p.1 : ℂ) ^ 2 / 2 - (p.2 : ℂ) ^ 2 / 2))
  have h1mu : 0 < 1 - u := by linarith
  have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
  -- Dominated convergence bound on `ℝ × ℝ`:
  -- `∑' j, ‖f j (g1, g2)‖ ≤ exp(u * (|y| + |g1|) * (|y| + |g2|) - g1^2/2 - g2^2/2)`
  -- Since `2 * |g1| * |g2| ≤ g1^2 + g2^2`, `u * |g1| * |g2| - (g1^2 + g2^2)/2 ≤ -(1-u)/2 * (g1^2 + g2^2)`!
  have hdom_int : Integrable (fun p : ℝ × ℝ =>
      Real.exp (u * (|y| + |p.1|) * (|y| + |p.2|) - p.1 ^ 2 / 2 - p.2 ^ 2 / 2)) (volume.prod volume) := by
    have h1d : Integrable (fun g : ℝ =>
        Real.exp (u * |y| * |g| - (1 - u) / 2 * g ^ 2)) volume := by
      have hpos : (0 : ℝ) < (1 - u) / 2 := by linarith
      have ha : Integrable (fun g : ℝ => Real.exp (u * |y| * g - (1 - u) / 2 * g ^ 2)) volume := by
        have hsq : (fun g : ℝ => Real.exp (u * |y| * g - (1 - u) / 2 * g ^ 2)) =
            fun g : ℝ => Real.exp ((u * |y|) ^ 2 / (2 * (1 - u))) *
              Real.exp (-((1 - u) / 2) * (g - u * |y| / (1 - u)) ^ 2) := by
          ext g; rw [← Real.exp_add]; congr 1; field_simp; ring
        rw [hsq]
        exact ((integrable_exp_neg_mul_sq hpos).comp_sub_right _).const_mul _
      have hb : Integrable (fun g : ℝ => Real.exp (-(u * |y|) * g - (1 - u) / 2 * g ^ 2)) volume := by
        have hsq : (fun g : ℝ => Real.exp (-(u * |y|) * g - (1 - u) / 2 * g ^ 2)) =
            fun g : ℝ => Real.exp ((u * |y|) ^ 2 / (2 * (1 - u))) *
              Real.exp (-((1 - u) / 2) * (g + u * |y| / (1 - u)) ^ 2) := by
          ext g; rw [← Real.exp_add]; congr 1; field_simp; ring
        rw [hsq]
        exact ((integrable_exp_neg_mul_sq hpos).comp_add_right _).const_mul _
      refine (ha.add hb).mono (by fun_prop) (Filter.Eventually.of_forall fun g => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply,
        Real.norm_of_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      rcases le_or_gt 0 g with hg | hg
      · rw [abs_of_nonneg hg]; linarith [Real.exp_pos (-(u * |y|) * g - (1 - u) / 2 * g ^ 2)]
      · rw [abs_of_neg hg]
        have : u * |y| * -g - (1 - u) / 2 * g ^ 2 = -(u * |y|) * g - (1 - u) / 2 * g ^ 2 := by ring
        rw [this]; linarith [Real.exp_pos (u * |y| * g - (1 - u) / 2 * g ^ 2)]
    have hprod := (h1d.mul_prod h1d).const_mul (Real.exp (u * y ^ 2))
    refine hprod.mono (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hamgm : 2 * (|p.1| * |p.2|) ≤ p.1 ^ 2 + p.2 ^ 2 := by
      have : 0 ≤ (|p.1| - |p.2|) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs, sq_abs] at this
      linarith
    have hy2 : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
    nlinarith
  have htsum_ne_top : (∑' j : ℕ, ∫⁻ p : ℝ × ℝ, ‖f j p‖ₑ ∂(volume.prod volume)) ≠ ⊤ := by
    have hle : (∑' j : ℕ, ∫⁻ p : ℝ × ℝ, ‖f j p‖ₑ ∂(volume.prod volume)) ≤
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (u * (|y| + |p.1|) * (|y| + |p.2|) - p.1 ^ 2 / 2 - p.2 ^ 2 / 2))
          ∂(volume.prod volume) := by
      rw [← lintegral_tsum (fun j => by fun_prop)]
      refine lintegral_mono fun p => ?_
      have hterm : ∀ j : ℕ, ‖f j p‖ₑ ≤
          ENNReal.ofReal ((u * (|y| + |p.1|) * (|y| + |p.2|)) ^ j / (j ! : ℝ) *
            Real.exp (-p.1 ^ 2 / 2 - p.2 ^ 2 / 2)) := by
        intro j
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [f]
        rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast,
          Complex.norm_real, Real.norm_of_nonneg hu0]
        have hexp : ‖Complex.exp (-(p.1 : ℂ) ^ 2 / 2 - (p.2 : ℂ) ^ 2 / 2)‖ =
            Real.exp (-p.1 ^ 2 / 2 - p.2 ^ 2 / 2) := by
          rw [Complex.norm_exp]; congr 1
          simp [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        rw [hexp, mul_pow, mul_pow]
        have hlhs : u ^ j / (j ! : ℝ) *
            (‖((y : ℂ) + Complex.I * (p.1 : ℂ)) * ((y : ℂ) + Complex.I * (p.2 : ℂ))‖ ^ j *
              Real.exp (-p.1 ^ 2 / 2 - p.2 ^ 2 / 2)) =
            (u ^ j * ‖((y : ℂ) + Complex.I * (p.1 : ℂ)) * ((y : ℂ) + Complex.I * (p.2 : ℂ))‖ ^ j) /
              (j ! : ℝ) * Real.exp (-p.1 ^ 2 / 2 - p.2 ^ 2 / 2) := by ring
        rw [hlhs]
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (j !))) (Real.exp_pos _).le
        rw [norm_mul, mul_pow]
        have h1 : ‖(y : ℂ) + Complex.I * (p.1 : ℂ)‖ ≤ |y| + |p.1| := by
          calc ‖(y : ℂ) + Complex.I * (p.1 : ℂ)‖ ≤ ‖(y : ℂ)‖ + ‖Complex.I * (p.1 : ℂ)‖ := norm_add_le _ _
            _ = |y| + |p.1| := by simp
        have h2 : ‖(y : ℂ) + Complex.I * (p.2 : ℂ)‖ ≤ |y| + |p.2| := by
          calc ‖(y : ℂ) + Complex.I * (p.2 : ℂ)‖ ≤ ‖(y : ℂ)‖ + ‖Complex.I * (p.2 : ℂ)‖ := norm_add_le _ _
            _ = |y| + |p.2| := by simp
        have h1p := pow_le_pow_left₀ (norm_nonneg _) h1 j
        have h2p := pow_le_pow_left₀ (norm_nonneg _) h2 j
        rw [mul_assoc (u ^ j)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul h1p h2p (pow_nonneg (norm_nonneg _) j) (pow_nonneg (by positivity) j))
          (pow_nonneg hu0 j)
      refine (ENNReal.tsum_le_tsum hterm).trans ?_
      have hs := (hasSum_rexp (u * (|y| + |p.1|) * (|y| + |p.2|))).mul_right
        (Real.exp (-p.1 ^ 2 / 2 - p.2 ^ 2 / 2))
      rw [← Real.exp_add] at hs
      have hsub : u * (|y| + |p.1|) * (|y| + |p.2|) + (-p.1 ^ 2 / 2 - p.2 ^ 2 / 2) =
          u * (|y| + |p.1|) * (|y| + |p.2|) - p.1 ^ 2 / 2 - p.2 ^ 2 / 2 := by ring
      rw [hsub] at hs
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs.summable, hs.tsum_eq]
    refine ne_top_of_le_ne_top ?_ hle
    rw [← ofReal_integral_eq_lintegral_ofReal hdom_int (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  -- Swap `tsum` and 2D integral
  have hswap := MeasureTheory.integral_tsum (fun j => by fun_prop) htsum_ne_top
  -- Compute each term `∫ f j = (2π) * (u^j / j!) * (heC j y)^2`
  have hterm_eq : ∀ j : ℕ, ∫ p : ℝ × ℝ, f j p ∂(volume.prod volume) =
      ((2 * π : ℝ) : ℂ) * ((u : ℂ) ^ j / (j ! : ℂ) * heC j y ^ 2) := by
    intro j
    have hf_prod : f j = fun p : ℝ × ℝ =>
        ((u : ℂ) ^ j / (j ! : ℂ)) *
          ((((y : ℂ) + Complex.I * (p.1 : ℂ)) ^ j * Complex.exp (-(p.1 : ℂ) ^ 2 / 2)) *
           (((y : ℂ) + Complex.I * (p.2 : ℂ)) ^ j * Complex.exp (-(p.2 : ℂ) ^ 2 / 2))) := by
      ext p; dsimp only [f]
      rw [mul_pow]
      have hexp2 : Complex.exp (-(p.1 : ℂ) ^ 2 / 2 - (p.2 : ℂ) ^ 2 / 2) =
          Complex.exp (-(p.1 : ℂ) ^ 2 / 2) * Complex.exp (-(p.2 : ℂ) ^ 2 / 2) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp2]
      ring
    rw [hf_prod, integral_const_mul,
      integral_prod_mul (f := fun x : ℝ => ((y : ℂ) + Complex.I * (x : ℂ)) ^ j * Complex.exp (-(x : ℂ) ^ 2 / 2))
        (g := fun x : ℝ => ((y : ℂ) + Complex.I * (x : ℂ)) ^ j * Complex.exp (-(x : ℂ) ^ 2 / 2))]
    have h2pi : ((2 * π : ℝ) : ℂ) = (√(2 * π) : ℂ) * (√(2 * π) : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt (by positivity : 0 ≤ 2 * π)).symm
    have hne : (√(2 * π) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0 < 2 * π)).ne'
    unfold heC
    rw [h2pi, sq]
    field_simp [hne]
  -- Compute the summed 2D integral `∫ ∑' j, f j = (2π) / √(1 - u²) * exp(u/(1+u) * y²)`
  have hsum_eq : ∀ p : ℝ × ℝ, (∑' j : ℕ, f j p) =
      Complex.exp ((u : ℂ) * ((y : ℂ) + Complex.I * (p.1 : ℂ)) * ((y : ℂ) + Complex.I * (p.2 : ℂ)) -
        (p.1 : ℂ) ^ 2 / 2 - (p.2 : ℂ) ^ 2 / 2) := by
    intro p
    have h1 := (hasSum_cexp ((u : ℂ) * ((y : ℂ) + Complex.I * (p.1 : ℂ)) * ((y : ℂ) + Complex.I * (p.2 : ℂ)))).mul_right
      (Complex.exp (-(p.1 : ℂ) ^ 2 / 2 - (p.2 : ℂ) ^ 2 / 2))
    rw [← Complex.exp_add] at h1
    have hsub : (u : ℂ) * ((y : ℂ) + Complex.I * (p.1 : ℂ)) * ((y : ℂ) + Complex.I * (p.2 : ℂ)) +
        (-(p.1 : ℂ) ^ 2 / 2 - (p.2 : ℂ) ^ 2 / 2) =
        (u : ℂ) * ((y : ℂ) + Complex.I * (p.1 : ℂ)) * ((y : ℂ) + Complex.I * (p.2 : ℂ)) -
        (p.1 : ℂ) ^ 2 / 2 - (p.2 : ℂ) ^ 2 / 2 := by ring
    rw [hsub] at h1
    rw [← h1.tsum_eq]
    congr 1; ext j; dsimp only [f]
    rw [mul_assoc (u : ℂ), mul_pow]
    ring
  have hint_sum : Integrable (fun p : ℝ × ℝ =>
      Complex.exp ((u : ℂ) * ((y : ℂ) + Complex.I * (p.1 : ℂ)) * ((y : ℂ) + Complex.I * (p.2 : ℂ)) -
        (p.1 : ℂ) ^ 2 / 2 - (p.2 : ℂ) ^ 2 / 2)) (volume.prod volume) := by
    refine hdom_int.mono (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (by positivity), Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have hre : ((u : ℂ) * ((y : ℂ) + Complex.I * (p.1 : ℂ)) * ((y : ℂ) + Complex.I * (p.2 : ℂ)) -
        (p.1 : ℂ) ^ 2 / 2 - (p.2 : ℂ) ^ 2 / 2).re =
        u * (y ^ 2 - p.1 * p.2) - p.1 ^ 2 / 2 - p.2 ^ 2 / 2 := by
      simp [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hre]
    have h1 : y ^ 2 = |y| * |y| := by rw [← sq, sq_abs]
    have h2 : -(p.1 * p.2) ≤ |p.1| * |p.2| := by
      rw [← abs_mul]; exact neg_le_abs _
    have h3 : u * (|y| + |p.1|) * (|y| + |p.2|) =
        u * (|y| * |y| + |y| * |p.1| + |y| * |p.2| + |p.1| * |p.2|) := by ring
    rw [h3]
    nlinarith [abs_nonneg y, abs_nonneg p.1, abs_nonneg p.2,
      mul_nonneg (abs_nonneg y) (abs_nonneg p.1), mul_nonneg (abs_nonneg y) (abs_nonneg p.2)]
  have heval_2d : ∫ p : ℝ × ℝ, (∑' j : ℕ, f j p) ∂(volume.prod volume) =
      ((2 * π : ℝ) : ℂ) * ((√(1 - u ^ 2) : ℂ)⁻¹ * Complex.exp (((u / (1 + u) * y ^ 2 : ℝ) : ℂ))) := by
    simp_rw [hsum_eq]
    rw [MeasureTheory.integral_prod _ hint_sum]
    -- Inner integral over `g2` (for fixed `g1`):
    have hinner : ∀ g1 : ℝ,
        (∫ g2 : ℝ, Complex.exp ((u : ℂ) * ((y : ℂ) + Complex.I * (g1 : ℂ)) * ((y : ℂ) + Complex.I * (g2 : ℂ)) -
          (g1 : ℂ) ^ 2 / 2 - (g2 : ℂ) ^ 2 / 2)) =
        (√(2 * π) : ℂ) * Complex.exp ((u : ℂ) * (1 - (u : ℂ) / 2) * (y : ℂ) ^ 2) *
          Complex.exp (-((1 - u ^ 2 : ℝ) : ℂ) / 2 * (g1 : ℂ) ^ 2 +
            ((u : ℂ) * (1 - (u : ℂ)) * (y : ℂ) * Complex.I) * (g1 : ℂ)) := by
      intro g1
      have hfact : (fun g2 : ℝ => Complex.exp ((u : ℂ) * ((y : ℂ) + Complex.I * (g1 : ℂ)) * ((y : ℂ) + Complex.I * (g2 : ℂ)) -
          (g1 : ℂ) ^ 2 / 2 - (g2 : ℂ) ^ 2 / 2)) =
          fun g2 : ℝ => Complex.exp ((u : ℂ) * ((y : ℂ) + Complex.I * (g1 : ℂ)) * (y : ℂ) - (g1 : ℂ) ^ 2 / 2) *
            Complex.exp (((u : ℂ) * ((y : ℂ) + Complex.I * (g1 : ℂ)) * Complex.I) * (g2 : ℂ) - (g2 : ℂ) ^ 2 / 2) := by
        ext g2; rw [← Complex.exp_add]; congr 1; ring
      rw [hfact, integral_const_mul, integral_std_gaussian_cexp]
      have hrearr : Complex.exp ((u : ℂ) * ((y : ℂ) + Complex.I * (g1 : ℂ)) * (y : ℂ) - (g1 : ℂ) ^ 2 / 2) *
          ((√(2 * π) : ℂ) * Complex.exp (((u : ℂ) * ((y : ℂ) + Complex.I * (g1 : ℂ)) * Complex.I) ^ 2 / 2)) =
          (√(2 * π) : ℂ) * (Complex.exp ((u : ℂ) * ((y : ℂ) + Complex.I * (g1 : ℂ)) * (y : ℂ) - (g1 : ℂ) ^ 2 / 2) *
            Complex.exp (((u : ℂ) * ((y : ℂ) + Complex.I * (g1 : ℂ)) * Complex.I) ^ 2 / 2)) := by ring
      rw [hrearr, ← Complex.exp_add]
      rw [mul_assoc (√(2 * π) : ℂ), ← Complex.exp_add]
      congr 2
      push_cast
      ring_nf
      simp [Complex.I_sq]
      ring
    simp_rw [hinner]
    rw [integral_const_mul, integral_scaled_gaussian_cexp h1mu2]
    have hsqrt_prod : (√(2 * π) : ℂ) * (√(2 * π / (1 - u ^ 2)) : ℂ) =
        ((2 * π : ℝ) : ℂ) * (√(1 - u ^ 2) : ℂ)⁻¹ := by
      rw [Real.sqrt_div (by positivity), Complex.ofReal_div, div_eq_mul_inv, ← mul_assoc]
      congr 1
      exact_mod_cast Real.mul_self_sqrt (by positivity : 0 ≤ 2 * π)
    have hne1 : (1 + (u : ℂ)) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < 1 + u by linarith).ne'
    have hne2 : (1 - (u : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1mu2.ne'
    calc (√(2 * π) : ℂ) * Complex.exp ((u : ℂ) * (1 - (u : ℂ) / 2) * (y : ℂ) ^ 2) *
          ((√(2 * π / (1 - u ^ 2)) : ℂ) *
            Complex.exp (((u : ℂ) * (1 - (u : ℂ)) * (y : ℂ) * Complex.I) ^ 2 / (2 * ((1 - u ^ 2 : ℝ) : ℂ))))
        = ((√(2 * π) : ℂ) * (√(2 * π / (1 - u ^ 2)) : ℂ)) *
          (Complex.exp ((u : ℂ) * (1 - (u : ℂ) / 2) * (y : ℂ) ^ 2) *
            Complex.exp (((u : ℂ) * (1 - (u : ℂ)) * (y : ℂ) * Complex.I) ^ 2 / (2 * ((1 - u ^ 2 : ℝ) : ℂ)))) := by ring
      _ = ((2 * π : ℝ) : ℂ) * ((√(1 - u ^ 2) : ℂ)⁻¹ * Complex.exp (((u / (1 + u) * y ^ 2 : ℝ) : ℂ))) := by
          rw [hsqrt_prod, mul_assoc, ← Complex.exp_add]
          congr 2
          congr 1
          push_cast
          field_simp [hne1, hne2]
          ring_nf
          simp [Complex.I_sq]
          ring
  -- Extract the `k`-th nonnegative real term from the complex `tsum` equality!
  have hs_real : Summable (fun j : ℕ => u ^ j / (j ! : ℝ) * ‖heC j y‖ ^ 2) := by
    have hs_int : Summable (fun j : ℕ => ∫ p : ℝ × ℝ, f j p ∂(volume.prod volume)) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun j => norm_integral_le_toReal_lintegral (ne_top_of_le_ne_top htsum_ne_top
          (ENNReal.le_tsum (f := fun j => ∫⁻ p : ℝ × ℝ, ‖f j p‖ₑ ∂(volume.prod volume)) j)))
        (ENNReal.summable_toReal htsum_ne_top)
    simp_rw [hterm_eq, heC_sq_eq_norm_sq] at hs_int
    have hre := Complex.reCLM.summable hs_int
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    have hsimp : (fun j : ℕ => Complex.reCLM (((2 * π : ℝ) : ℂ) * ((u : ℂ) ^ j / (j ! : ℂ) * ((‖heC j y‖ ^ 2 : ℝ) : ℂ)))) =
        fun j : ℕ => (2 * π) * (u ^ j / (j ! : ℝ) * ‖heC j y‖ ^ 2) := by
      ext j
      have : ((2 * π : ℝ) : ℂ) * ((u : ℂ) ^ j / (j ! : ℂ) * ((‖heC j y‖ ^ 2 : ℝ) : ℂ)) =
          (((2 * π) * (u ^ j / (j ! : ℝ) * ‖heC j y‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact Complex.ofReal_re _
    change Summable (fun j => Complex.reCLM _) at hre
    rw [hsimp] at hre
    exact (summable_mul_left_iff h2pi_pos.ne').1 hre
  have htsum_real : ∑' j : ℕ, (u ^ j / (j ! : ℝ) * ‖heC j y‖ ^ 2) =
      (√(1 - u ^ 2))⁻¹ * Real.exp (u / (1 + u) * y ^ 2) := by
    have h := hswap.symm.trans heval_2d
    simp_rw [hterm_eq, heC_sq_eq_norm_sq] at h
    have h2pi_ne : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < 2 * π by positivity).ne'
    rw [tsum_mul_left] at h
    have hcancel := mul_left_cancel₀ h2pi_ne h
    have hre := congrArg Complex.re hcancel
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum (by
      have : (fun j : ℕ => (u : ℂ) ^ j / (j ! : ℂ) * ((‖heC j y‖ ^ 2 : ℝ) : ℂ)) =
          fun j : ℕ => ((u ^ j / (j ! : ℝ) * ‖heC j y‖ ^ 2 : ℝ) : ℂ) := by ext j; push_cast; ring
      rw [this]; exact Complex.ofRealCLM.summable hs_real)] at hre
    have hlhs : (fun j : ℕ => Complex.reCLM ((u : ℂ) ^ j / (j ! : ℂ) * ((‖heC j y‖ ^ 2 : ℝ) : ℂ))) =
        fun j : ℕ => u ^ j / (j ! : ℝ) * ‖heC j y‖ ^ 2 := by
      ext j
      have : (u : ℂ) ^ j / (j ! : ℂ) * ((‖heC j y‖ ^ 2 : ℝ) : ℂ) =
          ((u ^ j / (j ! : ℝ) * ‖heC j y‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact Complex.ofReal_re _
    have hrhs : ((√(1 - u ^ 2) : ℂ)⁻¹ * Complex.exp (((u / (1 + u) * y ^ 2 : ℝ) : ℂ))).re =
        (√(1 - u ^ 2))⁻¹ * Real.exp (u / (1 + u) * y ^ 2) := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hlhs, hrhs] at hre
    exact hre
  rw [← htsum_real]
  exact hs_real.le_tsum k (fun j _ => by positivity)

/-! ## Step 5: Hubbard–Stratonovich under `Subgauss μ id √e` -/

private theorem subgauss_exp_sq_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsProbabilityMeasure μ]
    (h : Subgauss μ id √(Real.exp 1)) {r : ℝ} (hr : 0 < r) {w : V} (hw : ‖w‖ ≤ r)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / 2) :
    let σ : ℝ := √(Real.exp 1 / (2 * π)) * r
    ∫⁻ x, ENNReal.ofReal (Real.exp (lam * (⟪w, x⟫_ℝ / σ) ^ 2)) ∂μ ≤
      ENNReal.ofReal ((√(1 - 2 * lam))⁻¹) := by
  intro σ
  have hσ_pos : 0 < σ := by positivity
  -- Hubbard-Stratonovich pointwise identity:
  -- `exp(lam * y^2) = (√(2π))⁻¹ * ∫ g, exp(√(2*lam) * g * y - g^2 / 2)`
  have hhs : ∀ x : V, ENNReal.ofReal (Real.exp (lam * (⟪w, x⟫_ℝ / σ) ^ 2)) =
      ENNReal.ofReal ((√(2 * π))⁻¹) *
        ∫⁻ g : ℝ, ENNReal.ofReal (Real.exp (√(2 * lam) * g * (⟪w, x⟫_ℝ / σ) - g ^ 2 / 2)) := by
    intro x
    set y : ℝ := ⟪w, x⟫_ℝ / σ
    have h1 := integral_real_gaussian_linear (√(2 * lam) * y)
    have hsq : (√(2 * lam) * y) ^ 2 / 2 = lam * y ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    rw [hsq] at h1
    have hcomm : (fun g : ℝ => Real.exp (√(2 * lam) * y * g - g ^ 2 / 2)) =
        fun g : ℝ => Real.exp (√(2 * lam) * g * y - g ^ 2 / 2) := by ext g; congr 1; ring
    rw [hcomm] at h1
    have h2 : Real.exp (lam * y ^ 2) = (√(2 * π))⁻¹ * ∫ g : ℝ, Real.exp (√(2 * lam) * g * y - g ^ 2 / 2) := by
      rw [h1, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne', one_mul]
    rw [h2, ENNReal.ofReal_mul (by positivity)]
    congr 1
    exact (ofReal_integral_eq_lintegral_ofReal (hcomm ▸ integrable_real_gaussian_linear (√(2 * lam) * y))
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le))
  simp_rw [hhs]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_lintegral_swap (by fun_prop)]
  -- For each fixed `g : ℝ`, apply `h : Subgauss μ id √e`!
  have hinner : ∀ g : ℝ,
      ∫⁻ x, ENNReal.ofReal (Real.exp (√(2 * lam) * g * (⟪w, x⟫_ℝ / σ) - g ^ 2 / 2)) ∂μ ≤
      ENNReal.ofReal (Real.exp (-(1 - 2 * lam) / 2 * g ^ 2)) := by
    intro g
    set t : ℝ := √(2 * lam) * g / (2 * π * σ)
    have hsplit : ∀ x : V, ENNReal.ofReal (Real.exp (√(2 * lam) * g * (⟪w, x⟫_ℝ / σ) - g ^ 2 / 2)) =
        ENNReal.ofReal (Real.exp (-g ^ 2 / 2)) * ENNReal.ofReal (Real.exp (2 * π * ⟪t • w, x⟫_ℝ)) := by
      intro x
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      rw [real_inner_smul_left]
      dsimp only [t]
      have h2pi_ne : (2 * π : ℝ) ≠ 0 := by positivity
      field_simp [h2pi_ne, hσ_pos.ne']
      ring
    simp_rw [hsplit]
    rw [lintegral_const_mul _ (by fun_prop)]
    have hsub := h (t • w)
    have hle : ∫⁻ x, ENNReal.ofReal (Real.exp (2 * π * ⟪t • w, x⟫_ℝ)) ∂μ ≤
        ENNReal.ofReal (Real.exp (lam * g ^ 2)) := by
      refine hsub.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      rw [Real.sq_sqrt (Real.exp_pos 1).le, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hσ2 : σ ^ 2 = Real.exp 1 / (2 * π) * r ^ 2 := by
        dsimp only [σ]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      have htw : π * Real.exp 1 * (t ^ 2 * ‖w‖ ^ 2) ≤ lam * g ^ 2 := by
        have hw2 : ‖w‖ ^ 2 ≤ r ^ 2 := by gcongr
        calc π * Real.exp 1 * (t ^ 2 * ‖w‖ ^ 2)
            ≤ π * Real.exp 1 * (t ^ 2 * r ^ 2) := by gcongr
          _ = lam * g ^ 2 := by
              dsimp only [t]
              rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), mul_pow, hσ2]
              have hpi_ne : π ≠ 0 := Real.pi_ne_zero
              have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
              field_simp [hpi_ne, he_ne, hr.ne']
      exact htw
    refine (mul_le_mul_right hle _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by ring_nf; linarith))
  refine (mul_le_mul_right (lintegral_mono hinner) _).trans ?_
  have h1m2l : 0 < 1 - 2 * lam := by linarith
  have hint_g : Integrable (fun g : ℝ => Real.exp (-(1 - 2 * lam) / 2 * g ^ 2)) volume := by
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < (1 - 2 * lam) / 2 by linarith)
    have heq : (fun g : ℝ => Real.exp (-(1 - 2 * lam) / 2 * g ^ 2)) =
        fun g : ℝ => Real.exp (-((1 - 2 * lam) / 2) * g ^ 2) := by ext g; congr 1; ring
    exact heq ▸ h
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have hval : ∫ g : ℝ, Real.exp (-(1 - 2 * lam) / 2 * g ^ 2) = √(2 * π / (1 - 2 * lam)) := by
    have h := integral_gaussian ((1 - 2 * lam) / 2)
    have heq : (fun g : ℝ => Real.exp (-(1 - 2 * lam) / 2 * g ^ 2)) =
        fun g : ℝ => Real.exp (-((1 - 2 * lam) / 2) * g ^ 2) := by ext g; congr 1; ring
    rw [heq, h]
    congr 1; field_simp
  rw [hval, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.sqrt_div (by positivity), ← mul_div_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne', one_div]

/-! ## Step 6: Universal Sub-Gaussian Hermite `L²` Bound -/

/-- For EVERY `Subgauss μ id √e` probability measure `μ`, `‖w‖ ≤ r`, `σ = √(e / (2π)) * r`, and `k ≥ 1`:
`∫⁻ x, ‖heC k (⟪w, x⟫ / σ)‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (exp 1 * (k + 1) * k!)`. -/
private theorem subgauss_heC_sq_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsProbabilityMeasure μ]
    (h : Subgauss μ id √(Real.exp 1)) {r : ℝ} (hr : 0 < r) {w : V} (hw : ‖w‖ ≤ r)
    {k : ℕ} (hk : 1 ≤ k) :
    let σ : ℝ := √(Real.exp 1 / (2 * π)) * r
    ∫⁻ x, ENNReal.ofReal (‖heC k (⟪w, x⟫_ℝ / σ)‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (Real.exp 1 * ((k : ℝ) + 1) * (k ! : ℝ)) := by
  intro σ
  set u : ℝ := (k : ℝ) / ((k : ℝ) + 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by dsimp only [u]; rw [div_lt_one (by linarith)]; linarith
  have hu_pos : 0 < u := by positivity
  have h1mu : 0 < 1 - u := by linarith
  have hlam0 : 0 ≤ u / (1 + u) := by positivity
  have hlam1 : u / (1 + u) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hpw : ∀ x : V, ENNReal.ofReal (‖heC k (⟪w, x⟫_ℝ / σ)‖ ^ 2) ≤
      ENNReal.ofReal ((k ! : ℝ) / u ^ k * (√(1 - u ^ 2))⁻¹) *
        ENNReal.ofReal (Real.exp (u / (1 + u) * (⟪w, x⟫_ℝ / σ) ^ 2)) := by
    intro x
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm := mehler_term_le hu0 hu1 (⟪w, x⟫_ℝ / σ) k
    have hpos : 0 < u ^ k / (k ! : ℝ) := by positivity
    rw [mul_assoc]
    have h1 := (le_div_iff₀' hpos).2 hm
    have h2 : (√(1 - u ^ 2))⁻¹ * Real.exp (u / (1 + u) * (⟪w, x⟫_ℝ / σ) ^ 2) / (u ^ k / (k ! : ℝ)) =
        (k ! : ℝ) / u ^ k * ((√(1 - u ^ 2))⁻¹ * Real.exp (u / (1 + u) * (⟪w, x⟫_ℝ / σ) ^ 2)) := by
      field_simp
    linarith
  refine (lintegral_mono hpw).trans ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  refine (mul_le_mul_right (subgauss_exp_sq_le h hr hw hlam0 hlam1) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Simplify `(√(1 - u^2))⁻¹ * (√(1 - 2*(u/(1+u))))⁻¹ = (1 - u)⁻¹`!
  have hsimp : (√(1 - u ^ 2))⁻¹ * (√(1 - 2 * (u / (1 + u))))⁻¹ = (1 - u)⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul (by nlinarith)]
    congr 1
    have hprod : (1 - u ^ 2) * (1 - 2 * (u / (1 + u))) = (1 - u) ^ 2 := by
      have hne : (1 + u) ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [hprod, Real.sqrt_sq h1mu.le]
  rw [mul_assoc, hsimp]
  -- Bound `(1 / u)^k * (1 / (1 - u)) = (1 + 1/k)^k * (k + 1) ≤ exp 1 * (k + 1)`
  have h1u : (1 - u)⁻¹ = (k : ℝ) + 1 := by
    dsimp only [u]; field_simp; ring
  have huk : (u ^ k)⁻¹ ≤ Real.exp 1 := by
    have hinv : u⁻¹ = 1 + 1 / (k : ℝ) := by dsimp only [u]; field_simp
    rw [← inv_pow, hinv]
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) k
      _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp 1 := by congr 1; field_simp
  rw [div_eq_mul_inv, h1u]
  calc (k ! : ℝ) * (u ^ k)⁻¹ * ((k : ℝ) + 1)
      ≤ (k ! : ℝ) * Real.exp 1 * ((k : ℝ) + 1) := by gcongr
    _ = Real.exp 1 * ((k : ℝ) + 1) * (k ! : ℝ) := by ring

/-! ## Step 7: Main `C = 38` Hermite Polynomial Approximation Theorem -/

/-- Elementary numeric bound: for `A = 2 π e r²`, `r ≥ 1`, and `p ≥ 38 r²`,
`exp(-A/2) * ∑' k, √(e * (p + k + 1) * A^(p + k) / (p + k)!) ≤ 1 / √2`. -/
private theorem hermite_tail_sum_le {r : ℝ} (hr : 1 ≤ r) {p : ℕ} (hp : 38 * r ^ 2 ≤ (p : ℝ)) :
    let A : ℝ := 2 * π * Real.exp 1 * r ^ 2
    Real.exp (-A / 2) * ∑' k : ℕ, √(Real.exp 1 * ((p + k : ℕ) + 1) * A ^ (p + k) / ((p + k)! : ℝ)) ≤
      (√2)⁻¹ := by
  intro A
  have hp38 : (38 : ℝ) ≤ (p : ℝ) := by nlinarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hA_pos : 0 < A := by positivity
  have h2pie : 2 * π * Real.exp 1 ≤ 171 / 10 := by
    have hpi : π ≤ 3142 / 1000 := by linarith [Real.pi_lt_d4]
    have he : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hAp : A / (p : ℝ) ≤ 45 / 100 := by
    rw [div_le_iff₀ hp_pos]
    dsimp only [A]
    have h1 := mul_le_mul_of_nonneg_right h2pie (sq_nonneg r)
    linarith
  -- Ratio between consecutive terms `k+1` and `k` is at most `7 / 10`
  set term : ℕ → ℝ := fun k => √(Real.exp 1 * ((p + k : ℕ) + 1) * A ^ (p + k) / ((p + k)! : ℝ))
  have hratio : ∀ k : ℕ, term (k + 1) ≤ (7 / 10 : ℝ) * term k := by
    intro k
    dsimp only [term]
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 7 / 10 by norm_num), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hfac : ((p + (k + 1))! : ℝ) = ((p + k : ℕ) + 1 : ℝ) * ((p + k)! : ℝ) := by
      rw [show p + (k + 1) = (p + k) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hpow : A ^ (p + (k + 1)) = A * A ^ (p + k) := by
      rw [show p + (k + 1) = (p + k) + 1 by omega, pow_succ']
    have hpos1 : (0 : ℝ) < ((p + k : ℕ) + 1 : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((p + k)! : ℝ) := by positivity
    rw [hfac, hpow]
    have hstep : (((p + (k + 1) : ℕ) : ℝ) + 1) * A / ((p + k : ℕ) + 1 : ℝ) ^ 2 ≤ 49 / 100 := by
      have hpk : (p : ℝ) ≤ ((p + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right p k
      have h1 : (((p + (k + 1) : ℕ) : ℝ) + 1) / ((p + k : ℕ) + 1 : ℝ) ≤ 39 / 38 := by
        rw [div_le_iff₀ hpos1]
        have : (((p + (k + 1) : ℕ) : ℝ) + 1) = ((p + k : ℕ) : ℝ) + 2 := by push_cast; ring
        linarith
      have h2 : A / ((p + k : ℕ) + 1 : ℝ) ≤ 45 / 100 := by
        calc A / ((p + k : ℕ) + 1 : ℝ) ≤ A / (p : ℝ) :=
              div_le_div_of_nonneg_left hA_pos.le hp_pos (by linarith)
          _ ≤ 45 / 100 := hAp
      have hmul : ((((p + (k + 1) : ℕ) : ℝ) + 1) / ((p + k : ℕ) + 1 : ℝ)) * (A / ((p + k : ℕ) + 1 : ℝ)) ≤
          (39 / 38 : ℝ) * (45 / 100) := mul_le_mul h1 h2 (by positivity) (by norm_num)
      have heq : ((((p + (k + 1) : ℕ) : ℝ) + 1) / ((p + k : ℕ) + 1 : ℝ)) * (A / ((p + k : ℕ) + 1 : ℝ)) =
          (((p + (k + 1) : ℕ) : ℝ) + 1) * A / ((p + k : ℕ) + 1 : ℝ) ^ 2 := by ring
      linarith
    have hcomb : Real.exp 1 * (((p + (k + 1) : ℕ) : ℝ) + 1) * (A * A ^ (p + k)) /
        (((p + k : ℕ) + 1 : ℝ) * ((p + k)! : ℝ)) =
        ((((p + (k + 1) : ℕ) : ℝ) + 1) * A / ((p + k : ℕ) + 1 : ℝ) ^ 2) *
          (Real.exp 1 * ((p + k : ℕ) + 1) * A ^ (p + k) / ((p + k)! : ℝ)) := by
      field_simp [hpos1.ne', hpos2.ne']
    rw [hcomb]
    have h49 : (7 / 10 : ℝ) ^ 2 = 49 / 100 := by norm_num
    rw [h49]
    exact mul_le_mul_of_nonneg_right hstep (by positivity)
  have hgeom : ∀ k : ℕ, term k ≤ (7 / 10 : ℝ) ^ k * term 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc term (k + 1) ≤ (7 / 10 : ℝ) * term k := hratio k
        _ ≤ (7 / 10 : ℝ) * ((7 / 10 : ℝ) ^ k * term 0) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (7 / 10 : ℝ) ^ (k + 1) * term 0 := by rw [pow_succ']; ring
  have hs_geom : Summable (fun k : ℕ => (7 / 10 : ℝ) ^ k * term 0) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hsum_le : ∑' k : ℕ, term k ≤ (10 / 3 : ℝ) * term 0 := by
    calc ∑' k : ℕ, term k
        ≤ ∑' k : ℕ, ((7 / 10 : ℝ) ^ k * term 0) :=
          Summable.tsum_le_tsum hgeom (Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) hgeom hs_geom) hs_geom
      _ = (∑' k : ℕ, (7 / 10 : ℝ) ^ k) * term 0 := tsum_mul_right
      _ = (1 - 7 / 10 : ℝ)⁻¹ * term 0 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = (10 / 3 : ℝ) * term 0 := by norm_num
  -- Now bound `exp(-A/2) * (10/3) * term 0 ≤ 1 / √2` by squaring both sides!
  suffices hsq : (Real.exp (-A / 2) * ((10 / 3 : ℝ) * term 0)) ^ 2 ≤ 1 / 2 by
    have h1 : Real.exp (-A / 2) * ∑' k : ℕ, term k ≤ Real.exp (-A / 2) * ((10 / 3 : ℝ) * term 0) :=
      mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
    refine h1.trans ?_
    have hnn : 0 ≤ Real.exp (-A / 2) * ((10 / 3 : ℝ) * term 0) := by positivity
    calc Real.exp (-A / 2) * ((10 / 3 : ℝ) * term 0)
        = √((Real.exp (-A / 2) * ((10 / 3 : ℝ) * term 0)) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ √(1 / 2) := Real.sqrt_le_sqrt hsq
      _ = (√2)⁻¹ := by rw [one_div, Real.sqrt_inv]
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
  have h2A : (2 : ℕ) * (-A / 2) = -A := by push_cast; ring
  rw [h2A]
  have ht0 : term 0 ^ 2 = Real.exp 1 * ((p : ℝ) + 1) * A ^ p / (p ! : ℝ) := by
    dsimp only [term]; simp only [add_zero]; exact Real.sq_sqrt (by positivity)
  rw [ht0]
  -- Bound `A^p / p! ≤ (e * A / p)^p`, so `exp(-A) * A^p / p! ≤ (u * e^(1 - u))^p` where `u = A / p ≤ 0.45`!
  set u : ℝ := A / (p : ℝ)
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 45 / 100 := hAp
  have hfac_p : (p : ℝ) ^ p / (p ! : ℝ) ≤ Real.exp (p : ℝ) :=
    Real.pow_div_factorial_le_exp (p : ℝ) hp_pos.le p
  have hAp_fac : Real.exp (-A) * (A ^ p / (p ! : ℝ)) ≤ (u * Real.exp (1 - u)) ^ p := by
    have hA_eq : A = (p : ℝ) * u := by dsimp only [u]; field_simp
    have h1 : A ^ p / (p ! : ℝ) ≤ (u * Real.exp 1) ^ p := by
      calc A ^ p / (p ! : ℝ) = u ^ p * ((p : ℝ) ^ p / (p ! : ℝ)) := by
            rw [hA_eq, mul_pow]; ring
        _ ≤ u ^ p * Real.exp (p : ℝ) := mul_le_mul_of_nonneg_left hfac_p (by positivity)
        _ = u ^ p * (Real.exp 1) ^ p := by rw [← Real.exp_nat_mul, mul_one]
        _ = (u * Real.exp 1) ^ p := (mul_pow _ _ _).symm
    calc Real.exp (-A) * (A ^ p / (p ! : ℝ))
        ≤ Real.exp (-A) * (u * Real.exp 1) ^ p := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (Real.exp (-u)) ^ p * (u * Real.exp 1) ^ p := by
            rw [← Real.exp_nat_mul, hA_eq]; congr 2; ring
      _ = (Real.exp (-u) * (u * Real.exp 1)) ^ p := (mul_pow _ _ _).symm
      _ = (u * Real.exp (1 - u)) ^ p := by
            congr 1; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  -- `u * exp(1 - u) ≤ 0.45 * exp(0.55) ≤ 0.45 * 1.734 = 0.7803 < 4/5`!
  have hue_le : u * Real.exp (1 - u) ≤ 4 / 5 := by
    -- `f(u) = u * exp(1 - u)` is increasing on `[0, 1]`, or directly: `log(u) + (1 - u) ≤ log(0.45) + 0.55`
    -- Since `log(u / 0.45) ≤ u / 0.45 - 1`, we have `u * exp(1 - u) ≤ 0.45 * exp(0.55)`!
    have hlog : Real.log (u / (45 / 100)) ≤ u / (45 / 100) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hle1 : u * Real.exp (1 - u) ≤ (45 / 100 : ℝ) * Real.exp (55 / 100) := by
      have h1 : u / (45 / 100) * Real.exp (1 - u) ≤ Real.exp (u / (45 / 100) - 1) * Real.exp (1 - u) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc u / (45 / 100) = Real.exp (Real.log (u / (45 / 100))) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (u / (45 / 100) - 1) := Real.exp_le_exp.2 hlog
      have h2 : Real.exp (u / (45 / 100) - 1) * Real.exp (1 - u) ≤ Real.exp (55 / 100) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have h3 := h1.trans h2
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)] at h3
      linarith
    -- `exp(0.55) ≤ 1 + 0.55 + 0.55^2/2 + 0.55^3/6 + 0.55^4/24 + 0.55^5/100 ≤ 1.74`, `0.45 * 1.74 = 0.783 < 4/5`!
    have hexp55 : Real.exp (55 / 100) ≤ 175 / 100 := by
      -- `exp(0.55) = exp(11/20) ≤ (1 + 11/200)^10`? Wait: `exp(x) ≤ (1 - x)^(-1)` is too loose;
      -- use `Real.exp_bound` or `exp(0.55)^20 = exp(11) ≤ (2.72)^11 < (1.75)^20`!
      have h20 : Real.exp (55 / 100) ^ 20 ≤ (175 / 100 : ℝ) ^ 20 := by
        rw [← Real.exp_nat_mul]
        have h11 : (20 : ℕ) * (55 / 100 : ℝ) = (11 : ℕ) * (1 : ℝ) := by norm_num
        rw [h11, Real.exp_nat_mul]
        have he : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
        calc Real.exp 1 ^ 11 ≤ (272 / 100 : ℝ) ^ 11 := pow_le_pow_left₀ (Real.exp_pos 1).le he 11
          _ ≤ (175 / 100 : ℝ) ^ 20 := by norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 20 ≠ 0) (by norm_num) h20
    nlinarith
  -- Finally, `(10/3)^2 * exp 1 * (p + 1) * (4/5)^p ≤ 1/2` for all `p ≥ 38`!
  have hfinal : (10 / 3 : ℝ) ^ 2 * Real.exp 1 * ((p : ℝ) + 1) * (4 / 5 : ℝ) ^ p ≤ 1 / 2 := by
    have he : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have hnat : 38 ≤ p := by exact_mod_cast hp38
    have hpow_ind : ∀ q : ℕ, 38 ≤ q → ((q : ℝ) + 1) * (4 / 5 : ℝ) ^ q ≤ 39 * (4 / 5 : ℝ) ^ 38 := by
      intro q hq
      induction q, hq using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hm38 : (38 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hstep : (((m + 1 : ℕ) : ℝ) + 1) * (4 / 5 : ℝ) ^ (m + 1) ≤ ((m : ℝ) + 1) * (4 / 5 : ℝ) ^ m := by
          rw [pow_succ']
          have : (((m + 1 : ℕ) : ℝ) + 1) * (4 / 5 : ℝ) ≤ (m : ℝ) + 1 := by push_cast; linarith
          nlinarith [pow_pos (show (0 : ℝ) < 4 / 5 by norm_num) m]
        exact hstep.trans ih
    calc (10 / 3 : ℝ) ^ 2 * Real.exp 1 * ((p : ℝ) + 1) * (4 / 5 : ℝ) ^ p
        = ((10 / 3 : ℝ) ^ 2 * Real.exp 1) * (((p : ℝ) + 1) * (4 / 5 : ℝ) ^ p) := by ring
      _ ≤ ((10 / 3 : ℝ) ^ 2 * (272 / 100)) * (39 * (4 / 5 : ℝ) ^ 38) :=
          mul_le_mul (by linarith) (hpow_ind p hnat) (by positivity) (by positivity)
      _ ≤ 1 / 2 := by norm_num
  have hrearr : Real.exp (-A) * ((10 / 3 : ℝ) ^ 2 * (Real.exp 1 * ((p : ℝ) + 1) * A ^ p / (p ! : ℝ))) =
      ((10 / 3 : ℝ) ^ 2 * Real.exp 1 * ((p : ℝ) + 1)) * (Real.exp (-A) * (A ^ p / (p ! : ℝ))) := by ring
  rw [hrearr]
  calc ((10 / 3 : ℝ) ^ 2 * Real.exp 1 * ((p : ℝ) + 1)) * (Real.exp (-A) * (A ^ p / (p ! : ℝ)))
      ≤ ((10 / 3 : ℝ) ^ 2 * Real.exp 1 * ((p : ℝ) + 1)) * (u * Real.exp (1 - u)) ^ p := by gcongr
    _ ≤ ((10 / 3 : ℝ) ^ 2 * Real.exp 1 * ((p : ℝ) + 1)) * (4 / 5 : ℝ) ^ p := by
        gcongr
    _ ≤ 1 / 2 := hfinal

/-- Main Hermite approximation theorem: under ANY `Subgauss μ id √e` probability measure `μ`, every character
`ee ⟪w, x⟫` (`‖w‖ ≤ r`, `1 ≤ r`) is within `L²(μ)` squared distance `1/2` of a degree-`≤ d` polynomial in `⟪w, x⟫`
whenever `38 * r ^ 2 ≤ d + 1`. -/
public theorem hermite_poly_approx {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsProbabilityMeasure μ]
    (h : Subgauss μ id √(Real.exp 1)) {r : ℝ} (hr : 1 ≤ r) {d : ℕ} (hd : 38 * r ^ 2 ≤ (d + 1 : ℕ))
    (w : V) (hw : ‖w‖ ≤ r) :
    ∃ coeff : Fin (d + 1) → ℂ,
      ∫ x, ‖ee ⟪w, x⟫_ℝ - ∑ k : Fin (d + 1), coeff k * (⟪w, x⟫_ℝ : ℂ) ^ (k : ℕ)‖ ^ 2 ∂μ ≤ 1 / 2 := by
  set p : ℕ := d + 1
  have hr_pos : 0 < r := by linarith
  set σ : ℝ := √(Real.exp 1 / (2 * π)) * r
  have hσ_pos : 0 < σ := by positivity
  set A : ℝ := 2 * π * Real.exp 1 * r ^ 2
  have hA_eq : (2 * π * σ) ^ 2 = A := by
    dsimp only [σ, A]
    have : (2 * π * (√(Real.exp 1 / (2 * π)) * r)) ^ 2 =
        (2 * π) ^ 2 * (√(Real.exp 1 / (2 * π))) ^ 2 * r ^ 2 := by ring
    rw [this, Real.sq_sqrt (by positivity)]
    field_simp
  -- Define the degree-`< p` Hermite approximation `H_p(z) = exp(-A/2) * ∑_{k < p} (2π σ I)^k / k! * heC k (z / σ)`
  set H : ℝ → ℂ := fun z =>
    Complex.exp (-(A : ℂ) / 2) * ∑ k ∈ Finset.range p, (2 * π * (σ : ℂ) * Complex.I) ^ k / (k ! : ℂ) * heC k (z / σ)
  -- First, express `H(z)` as a degree-`≤ d` polynomial in `z`!
  have hpoly : ∃ coeff : Fin (d + 1) → ℂ, ∀ z : ℝ,
      H z = ∑ j : Fin (d + 1), coeff j * (z : ℂ) ^ (j : ℕ) := by
    choose c hc using heC_eq_poly
    refine ⟨fun j => Complex.exp (-(A : ℂ) / 2) *
      ∑ k ∈ Finset.range p, if hjk : (j : ℕ) ≤ k then
        (2 * π * (σ : ℂ) * Complex.I) ^ k / (k ! : ℂ) * c k ⟨j, by omega⟩ * ((σ : ℂ)⁻¹) ^ (j : ℕ)
      else 0, fun z => ?_⟩
    dsimp only [H]
    calc Complex.exp (-(A : ℂ) / 2) * ∑ k ∈ Finset.range p, (2 * π * (σ : ℂ) * Complex.I) ^ k / (k ! : ℂ) * heC k (z / σ)
        = Complex.exp (-(A : ℂ) / 2) * ∑ k ∈ Finset.range p,
            ∑ j : Fin (d + 1), (if hjk : (j : ℕ) ≤ k then
              (2 * π * (σ : ℂ) * Complex.I) ^ k / (k ! : ℂ) * c k ⟨j, by omega⟩ * ((σ : ℂ)⁻¹) ^ (j : ℕ)
            else 0) * (z : ℂ) ^ (j : ℕ) := by
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hc k (z / σ), Finset.mul_sum]
          have hkp : k < p := Finset.mem_range.1 hk
          have hsplit : ∑ j : Fin (k + 1), (2 * π * (σ : ℂ) * Complex.I) ^ k / (k ! : ℂ) *
              (c k j * ((z / σ : ℝ) : ℂ) ^ (j : ℕ)) =
              ∑ j : Fin (d + 1), (if hjk : (j : ℕ) ≤ k then
                (2 * π * (σ : ℂ) * Complex.I) ^ k / (k ! : ℂ) * c k ⟨j, by omega⟩ * ((σ : ℂ)⁻¹) ^ (j : ℕ)
              else 0) * (z : ℂ) ^ (j : ℕ) := by
            symm
            have hite : ∀ j : Fin (d + 1),
                (if hjk : (j : ℕ) ≤ k then
                  (2 * π * (σ : ℂ) * Complex.I) ^ k / (k ! : ℂ) * c k ⟨j, by omega⟩ * ((σ : ℂ)⁻¹) ^ (j : ℕ)
                else 0) * (z : ℂ) ^ (j : ℕ) =
                if hjk : (j : ℕ) ≤ k then
                  (2 * π * (σ : ℂ) * Complex.I) ^ k / (k ! : ℂ) * c k ⟨j, by omega⟩ * ((σ : ℂ)⁻¹) ^ (j : ℕ) * (z : ℂ) ^ (j : ℕ)
                else 0 := by
              intro j; split_ifs <;> ring
            simp_rw [hite]
            rw [← Finset.sum_filter_of_ne (p := fun j : Fin (d + 1) => (j : ℕ) ≤ k) (by
              intro j _ hj; by_contra hle; exact hj (by simp [hle]))]
            refine Finset.sum_bij (fun j hj => (⟨j.1, Nat.lt_succ_of_le (Finset.mem_filter.1 hj).2⟩ : Fin (k + 1)))
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
              (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_iff.1 b.2⟩, by ext; rfl⟩)
              (fun a ha => ?_)
            have hle : (a : ℕ) ≤ k := (Finset.mem_filter.1 ha).2
            simp only [hle, ↓reduceDIte, div_eq_mul_inv, mul_pow]
            push_cast
            ring
          exact hsplit
      _ = ∑ j : Fin (d + 1), (Complex.exp (-(A : ℂ) / 2) *
            ∑ k ∈ Finset.range p, if hjk : (j : ℕ) ≤ k then
              (2 * π * (σ : ℂ) * Complex.I) ^ k / (k ! : ℂ) * c k ⟨j, by omega⟩ * ((σ : ℂ)⁻¹) ^ (j : ℕ)
            else 0) * (z : ℂ) ^ (j : ℕ) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul]
          ring
  obtain ⟨coeff, hcoeff⟩ := hpoly
  refine ⟨coeff, ?_⟩
  have hcongr_H : (fun x : V => ‖ee ⟪w, x⟫_ℝ - ∑ k : Fin (d + 1), coeff k * (⟪w, x⟫_ℝ : ℂ) ^ (k : ℕ)‖ ^ 2) =
      fun x : V => ‖ee ⟪w, x⟫_ℝ - H ⟪w, x⟫_ℝ‖ ^ 2 := by
    ext x; rw [hcoeff]
  rw [hcongr_H]
  -- Pointwise remainder identity from `heC_generating` with `t = 2 * π * σ * I`:
  have hrem : ∀ z : ℝ, ee z - H z =
      Complex.exp (-(A : ℂ) / 2) *
        ∑' k : ℕ, (2 * π * (σ : ℂ) * Complex.I) ^ (p + k) / ((p + k)! : ℂ) * heC (p + k) (z / σ) := by
    intro z
    have hgen := heC_generating (2 * π * (σ : ℂ) * Complex.I) (z / σ)
    have hee_eq : ee z = Complex.exp (-(A : ℂ) / 2) *
        Complex.exp ((2 * π * (σ : ℂ) * Complex.I) * ((z / σ : ℝ) : ℂ) - (2 * π * (σ : ℂ) * Complex.I) ^ 2 / 2) := by
      rw [ee_eq_exp, ← Complex.exp_add]
      congr 1
      have hsq : (2 * π * (σ : ℂ) * Complex.I) ^ 2 = -(A : ℂ) := by
        rw [mul_pow, Complex.I_sq, ← hA_eq]; push_cast; ring
      rw [hsq]
      have hσ_ne : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ_pos.ne'
      push_cast
      field_simp [hσ_ne]
      ring
    rw [hee_eq, ← hgen.tsum_eq]
    dsimp only [H]
    rw [← mul_sub, ← hgen.summable.sum_add_tsum_nat_add p, add_sub_cancel_left]
    congr 1; refine tsum_congr fun k => ?_; rw [add_comm k p]
  -- Bound `‖ee ⟪w, x⟫ - H ⟪w, x⟫‖` in `L²(μ)` via `eLpNorm` triangle inequality!
  have hlp_le : eLpNorm (fun x => ee ⟪w, x⟫_ℝ - H ⟪w, x⟫_ℝ) 2 μ ≤ ENNReal.ofReal ((√2)⁻¹) := by
    set g : ℕ → V → ℂ := fun k x =>
      Complex.exp (-(A : ℂ) / 2) *
        ((2 * π * (σ : ℂ) * Complex.I) ^ (p + k) / ((p + k)! : ℂ) * heC (p + k) (⟪w, x⟫_ℝ / σ))
    have hsum_eq : ∀ x : V, ee ⟪w, x⟫_ℝ - H ⟪w, x⟫_ℝ = ∑' k : ℕ, g k x := by
      intro x; rw [hrem, tsum_mul_left]
    have hnorm_sum : ∀ x : V, ‖ee ⟪w, x⟫_ℝ - H ⟪w, x⟫_ℝ‖ₑ ≤ ∑' k : ℕ, ‖g k x‖ₑ := by
      intro x
      rw [hsum_eq x]
      exact enorm_tsum_le_tsum_enorm
    have heLp_le : eLpNorm (fun x => ee ⟪w, x⟫_ℝ - H ⟪w, x⟫_ℝ) 2 μ ≤ ∑' k : ℕ, eLpNorm (g k) 2 μ := by
      have hmeas_g : ∀ k, Measurable (g k) := by
        intro k
        obtain ⟨ck, hck⟩ := heC_eq_poly (p + k)
        have hmeas_he : Measurable (fun x : V => heC (p + k) (⟪w, x⟫_ℝ / σ)) := by
          simp_rw [hck]; fun_prop
        dsimp only [g]; fun_prop
      have hmeas_diff' : AEStronglyMeasurable (fun x : V => ee ⟪w, x⟫_ℝ - H ⟪w, x⟫_ℝ) μ := by
        simp_rw [hcoeff, ee_eq_exp]; fun_prop
      -- Use monotone convergence on partial sums `S N x = ∑ k ∈ Finset.range N, ‖g k x‖ₑ`
      have hsup : ∀ x : V, (∑' k : ℕ, ‖g k x‖ₑ) ^ (2 : ℝ) = ⨆ N : ℕ, (∑ k ∈ Finset.range N, ‖g k x‖ₑ) ^ (2 : ℝ) := by
        intro x
        rw [ENNReal.tsum_eq_iSup_nat]
        exact (ENNReal.continuous_rpow_const (y := 2)).continuousAt.tendsto.comp
          (tendsto_atTop_iSup (fun m n hmn => Finset.sum_le_sum_of_subset (Finset.range_mono hmn)))
          |> fun ht => tendsto_nhds_unique ht (tendsto_atTop_iSup fun m n hmn =>
            ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) (by norm_num))
      have hmono : Monotone fun N : ℕ => fun x : V => (∑ k ∈ Finset.range N, ‖g k x‖ₑ) ^ (2 : ℝ) :=
        fun m n hmn x => ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) (by norm_num)
      have hint_sup : ∫⁻ x : V, ‖ee ⟪w, x⟫_ℝ - H ⟪w, x⟫_ℝ‖ₑ ^ (2 : ℝ) ∂μ ≤
          ⨆ N : ℕ, ∫⁻ x : V, (∑ k ∈ Finset.range N, ‖g k x‖ₑ) ^ (2 : ℝ) ∂μ := by
        calc ∫⁻ x : V, ‖ee ⟪w, x⟫_ℝ - H ⟪w, x⟫_ℝ‖ₑ ^ (2 : ℝ) ∂μ
            ≤ ∫⁻ x : V, (∑' k : ℕ, ‖g k x‖ₑ) ^ (2 : ℝ) ∂μ :=
              lintegral_mono fun x => ENNReal.rpow_le_rpow (hnorm_sum x) (by norm_num)
          _ = ∫⁻ x : V, ⨆ N : ℕ, (∑ k ∈ Finset.range N, ‖g k x‖ₑ) ^ (2 : ℝ) ∂μ := by
              congr 1; ext x; exact hsup x
          _ = ⨆ N : ℕ, ∫⁻ x : V, (∑ k ∈ Finset.range N, ‖g k x‖ₑ) ^ (2 : ℝ) ∂μ :=
              lintegral_iSup (fun N => (Finset.measurable_sum _ fun k _ => (hmeas_g k).enorm).pow_const _) hmono
      have hfin_le : ∀ N : ℕ,
          (∫⁻ x : V, (∑ k ∈ Finset.range N, ‖g k x‖ₑ) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
          ∑' k : ℕ, eLpNorm (g k) 2 μ := by
        intro N
        have htri := eLpNorm'_sum_le (μ := μ) (s := Finset.range N) (f := fun k x => ‖g k x‖)
          (fun k _ => (hmeas_g k).norm.aestronglyMeasurable) (by norm_num : (1 : ℝ) ≤ 2)
        have hlhs : (∫⁻ x : V, (∑ k ∈ Finset.range N, ‖g k x‖ₑ) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
            eLpNorm' (∑ k ∈ Finset.range N, fun x => ‖g k x‖) 2 μ := by
          simp only [eLpNorm', Finset.sum_apply]
          congr 1; refine lintegral_congr fun x => ?_
          congr 1
          rw [← ofReal_norm, Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _),
            ENNReal.ofReal_sum_of_nonneg (fun k _ => norm_nonneg _)]
          simp only [ofReal_norm]
        rw [hlhs]
        refine htri.trans ?_
        have hsum_eq' : ∑ k ∈ Finset.range N, eLpNorm' (fun x => ‖g k x‖) 2 μ =
            ∑ k ∈ Finset.range N, eLpNorm (g k) 2 μ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [eLpNorm, show (2 : ℝ≥0∞) ≠ 0 by norm_num, show (2 : ℝ≥0∞) ≠ ⊤ by norm_num,
            ↓reduceIte, eLpNorm', ENNReal.toReal_ofNat, (hmeas_g k).aestronglyMeasurable]
          congr 1; refine lintegral_congr fun x => ?_
          simp only [← ofReal_norm, norm_norm]
        rw [hsum_eq']
        exact ENNReal.sum_le_tsum (Finset.range N)
      have hlhs_eq : eLpNorm (fun x => ee ⟪w, x⟫_ℝ - H ⟪w, x⟫_ℝ) 2 μ =
          (∫⁻ x : V, ‖ee ⟪w, x⟫_ℝ - H ⟪w, x⟫_ℝ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
        simp only [eLpNorm, show (2 : ℝ≥0∞) ≠ 0 by norm_num, show (2 : ℝ≥0∞) ≠ ⊤ by norm_num, ↓reduceIte,
          eLpNorm', ENNReal.toReal_ofNat, hmeas_diff']
      rw [hlhs_eq]
      refine (ENNReal.rpow_le_rpow hint_sup (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
      have hrpow_sup : (⨆ N : ℕ, ∫⁻ x : V, (∑ k ∈ Finset.range N, ‖g k x‖ₑ) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
          ⨆ N : ℕ, (∫⁻ x : V, (∑ k ∈ Finset.range N, ‖g k x‖ₑ) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
        exact (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp
          (tendsto_atTop_iSup fun m n hmn => lintegral_mono (hmono hmn))
          |> fun ht => tendsto_nhds_unique ht (tendsto_atTop_iSup fun m n hmn =>
            ENNReal.rpow_le_rpow (lintegral_mono (hmono hmn)) (by norm_num))
      rw [hrpow_sup]
      exact iSup_le hfin_le
    -- Bound each `eLpNorm (g k) 2 μ` using `subgauss_heC_sq_le`!
    have hgk_le : ∀ k : ℕ, eLpNorm (g k) 2 μ ≤
        ENNReal.ofReal (Real.exp (-A / 2) *
          √(Real.exp 1 * ((p + k : ℕ) + 1) * A ^ (p + k) / ((p + k)! : ℝ))) := by
      intro k
      have hpk1 : 1 ≤ p + k := by omega
      have hhe := subgauss_heC_sq_le h hr_pos hw hpk1
      set Ck : ℝ := Real.exp (-A / 2) * ((2 * π * σ) ^ (p + k) / ((p + k)! : ℝ))
      have hCk_nn : 0 ≤ Ck := by positivity
      have hnorm_gk : ∀ x : V, ‖g k x‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (Ck ^ 2) * ENNReal.ofReal (‖heC (p + k) (⟪w, x⟫_ℝ / σ)‖ ^ 2) := by
        intro x
        rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2,
          ← ENNReal.ofReal_mul (sq_nonneg Ck)]
        congr 1
        dsimp only [g, Ck]
        rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
        have hexp : ‖Complex.exp (-(A : ℂ) / 2)‖ = Real.exp (-A / 2) := by
          rw [Complex.norm_exp]; congr 1; simp
        have hI : ‖(2 * π * (σ : ℂ) * Complex.I)‖ = 2 * π * σ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
            Real.norm_of_nonneg hσ_pos.le]
        rw [hexp, hI]
        ring
      have hmeas_gk : Measurable (g k) := by
        obtain ⟨ck, hck⟩ := heC_eq_poly (p + k)
        have hmeas_he : Measurable (fun x : V => heC (p + k) (⟪w, x⟫_ℝ / σ)) := by simp_rw [hck]; fun_prop
        dsimp only [g]; fun_prop
      simp only [eLpNorm, show (2 : ℝ≥0∞) ≠ 0 by norm_num, show (2 : ℝ≥0∞) ≠ ⊤ by norm_num, ↓reduceIte,
        eLpNorm', ENNReal.toReal_ofNat, hmeas_gk.aestronglyMeasurable]
      simp_rw [hnorm_gk]
      rw [lintegral_const_mul _ (by
        obtain ⟨ck, hck⟩ := heC_eq_poly (p + k)
        have hmeas : Measurable (fun x : V => heC (p + k) (⟪w, x⟫_ℝ / σ)) := by simp_rw [hck]; fun_prop
        fun_prop)]
      have hmul_le := mul_le_mul_right hhe (ENNReal.ofReal (Ck ^ 2))
      refine (ENNReal.rpow_le_rpow hmul_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg Ck),
        ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ Ck ^ 2 * (Real.exp 1 * (((p + k : ℕ) : ℝ) + 1) * ((p + k)! : ℝ)) by positivity) (by norm_num),
        ← Real.sqrt_eq_rpow]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.sqrt_mul (sq_nonneg Ck), Real.sqrt_sq hCk_nn]
      dsimp only [Ck]
      rw [mul_assoc]
      gcongr
      rw [← Real.sqrt_sq (show 0 ≤ (2 * π * σ) ^ (p + k) / ((p + k)! : ℝ) by positivity),
        ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hA_pow : ((2 * π * σ) ^ (p + k)) ^ 2 = A ^ (p + k) := by
        rw [← pow_mul, mul_comm (p + k) 2, pow_mul, hA_eq]
      rw [div_pow, hA_pow]
      have hfac_ne : ((p + k)! : ℝ) ≠ 0 := by positivity
      field_simp [hfac_ne]
      exact le_rfl
    refine heLp_le.trans ?_
    refine (ENNReal.tsum_le_tsum hgk_le).trans ?_
    have htail := hermite_tail_sum_le hr (by exact_mod_cast hd)
    have hsumm : Summable (fun k : ℕ => Real.exp (-A / 2) *
        √(Real.exp 1 * ((p + k : ℕ) + 1) * A ^ (p + k) / ((p + k)! : ℝ))) := by
      -- Already bounded by geometric series in `hermite_tail_sum_le`; reprove summability cleanly via ratio test
      have hp38 : (38 : ℝ) ≤ (p : ℝ) := by
        have h1 : (38 : ℝ) * r ^ 2 ≤ (p : ℝ) := by exact_mod_cast hd
        nlinarith [sq_nonneg r]
      have h2pie : 2 * π * Real.exp 1 ≤ 171 / 10 := by
        have hpi : π ≤ 3142 / 1000 := by linarith [Real.pi_lt_d4]
        have he : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.pi_pos, Real.exp_pos 1]
      have hAp : A / (p : ℝ) ≤ 45 / 100 := by
        rw [div_le_iff₀ (by linarith)]; dsimp only [A]; nlinarith
      refine Summable.mul_left _ (Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (7 / 10 : ℝ) < 1)).mul_right
          (√(Real.exp 1 * ((p : ℝ) + 1) * A ^ p / (p ! : ℝ)))))
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : √(Real.exp 1 * ((p + (k + 1) : ℕ) + 1) * A ^ (p + (k + 1)) / ((p + (k + 1))! : ℝ)) ≤
            (7 / 10 : ℝ) * √(Real.exp 1 * ((p + k : ℕ) + 1) * A ^ (p + k) / ((p + k)! : ℝ)) := by
          rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 7 / 10 by norm_num), ← Real.sqrt_mul (by positivity)]
          refine Real.sqrt_le_sqrt ?_
          have hfac : ((p + (k + 1))! : ℝ) = ((p + k : ℕ) + 1 : ℝ) * ((p + k)! : ℝ) := by
            rw [show p + (k + 1) = (p + k) + 1 by omega, Nat.factorial_succ]; push_cast; ring
          have hpow : A ^ (p + (k + 1)) = A * A ^ (p + k) := by
            rw [show p + (k + 1) = (p + k) + 1 by omega, pow_succ']
          have hpos1 : (0 : ℝ) < ((p + k : ℕ) + 1 : ℝ) := by positivity
          have hpos2 : (0 : ℝ) < ((p + k)! : ℝ) := by positivity
          rw [hfac, hpow]
          have hcomb : Real.exp 1 * (((p + (k + 1) : ℕ) : ℝ) + 1) * (A * A ^ (p + k)) /
              (((p + k : ℕ) + 1 : ℝ) * ((p + k)! : ℝ)) =
              ((((p + (k + 1) : ℕ) : ℝ) + 1) * A / ((p + k : ℕ) + 1 : ℝ) ^ 2) *
                (Real.exp 1 * ((p + k : ℕ) + 1) * A ^ (p + k) / ((p + k)! : ℝ)) := by
            field_simp [hpos1.ne', hpos2.ne']
          rw [hcomb]
          have hratio_le : (((p + (k + 1) : ℕ) : ℝ) + 1) * A / ((p + k : ℕ) + 1 : ℝ) ^ 2 ≤ (7 / 10 : ℝ) ^ 2 := by
            have hpk : (p : ℝ) ≤ ((p + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right p k
            have h1 : (((p + (k + 1) : ℕ) : ℝ) + 1) / ((p + k : ℕ) + 1 : ℝ) ≤ 39 / 38 := by
              rw [div_le_iff₀ hpos1]
              have : (((p + (k + 1) : ℕ) : ℝ) + 1) = ((p + k : ℕ) : ℝ) + 2 := by push_cast; ring
              linarith
            have h2 : A / ((p + k : ℕ) + 1 : ℝ) ≤ 45 / 100 :=
              (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)).trans hAp
            have hmul := mul_le_mul h1 h2 (by positivity) (by norm_num)
            have heq : ((((p + (k + 1) : ℕ) : ℝ) + 1) / ((p + k : ℕ) + 1 : ℝ)) * (A / ((p + k : ℕ) + 1 : ℝ)) =
                (((p + (k + 1) : ℕ) : ℝ) + 1) * A / ((p + k : ℕ) + 1 : ℝ) ^ 2 := by ring
            linarith
          exact mul_le_mul_of_nonneg_right hratio_le (by positivity)
        calc _ ≤ (7 / 10 : ℝ) * ((7 / 10 : ℝ) ^ k * √(Real.exp 1 * ((p : ℝ) + 1) * A ^ p / (p ! : ℝ))) :=
              hstep.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
          _ = (7 / 10 : ℝ) ^ (k + 1) * √(Real.exp 1 * ((p : ℝ) + 1) * A ^ p / (p ! : ℝ)) := by
              rw [pow_succ']; ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm, tsum_mul_left]
    exact ENNReal.ofReal_le_ofReal htail
  -- Convert `eLpNorm f 2 μ ≤ ofReal (1 / √2)` to `∫ ‖f x‖^2 ∂μ ≤ 1 / 2`!
  have hmeas_diff : AEStronglyMeasurable (fun x : V => ee ⟪w, x⟫_ℝ - H ⟪w, x⟫_ℝ) μ := by
    simp_rw [hcoeff, ee_eq_exp]
    fun_prop
  have hsq : ∫⁻ x, ‖ee ⟪w, x⟫_ℝ - H ⟪w, x⟫_ℝ‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (1 / 2) := by
    simp only [eLpNorm, show (2 : ℝ≥0∞) ≠ 0 by norm_num, show (2 : ℝ≥0∞) ≠ ⊤ by norm_num, ↓reduceIte,
      eLpNorm', ENNReal.toReal_ofNat, hmeas_diff] at hlp_le
    have h2 := ENNReal.rpow_le_rpow hlp_le (show (0 : ℝ) ≤ 2 by norm_num)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h2
    refine h2.trans ?_
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), inv_pow,
      Real.sq_sqrt (by norm_num), one_div]
  have hint_sq : Integrable (fun x => ‖ee ⟪w, x⟫_ℝ - H ⟪w, x⟫_ℝ‖ ^ 2) μ := by
    have hmeas : AEStronglyMeasurable (fun x => ‖ee ⟪w, x⟫_ℝ - H ⟪w, x⟫_ℝ‖ ^ 2) μ := by
      simp_rw [hcoeff, ee_eq_exp]
      fun_prop
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun x => ‖‖ee ⟪w, x⟫_ℝ - H ⟪w, x⟫_ℝ‖ ^ 2‖ₑ) = fun x => ‖ee ⟪w, x⟫_ℝ - H ⟪w, x⟫_ℝ‖ₑ ^ (2 : ℝ) := by
      ext x
      rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), ← ofReal_norm,
        ENNReal.ofReal_pow (norm_nonneg _) 2, ENNReal.rpow_two]
    rw [heq]
    exact lt_of_le_of_lt hsq ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ofReal_integral_eq_lintegral_ofReal hint_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  refine (le_of_eq ?_).trans hsq
  congr 1; ext x
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _) 2, ENNReal.rpow_two]

/-- Direct `C = 38` symmetric-monomial short-vector bound for any weakly stable lattice `L`:
`S.card ≤ 2 * Nat.choose (latticeRank L + ⌊38 * r ^ 2⌋₊) ⌊38 * r ^ 2⌋₊`. -/
public theorem card_le_choose_38 {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} (h : Euclid.IsDiscreteLattice L) (stable : ∀ W ≤ L, 1 ≤ Euclid.covolume W)
    {r : ℝ} (hr : 1 ≤ r) (S : Finset L) (short : ∀ w ∈ S, ‖(w : V)‖ ≤ r) :
    S.card ≤ 2 * Nat.choose (latticeRank L + ⌊38 * r ^ 2⌋₊) ⌊38 * r ^ 2⌋₊ := by
  have hd_pos : 0 < ⌊38 * r ^ 2⌋₊ := Nat.floor_pos.2 (by nlinarith)
  have hd_ge : 38 * r ^ 2 ≤ (⌊38 * r ^ 2⌋₊ + 1 : ℕ) := by exact_mod_cast (Nat.lt_floor_add_one _).le
  exact ReverseMinkowski.card_le_choose_of_poly h stable hd_pos
    (fun μ _ hsub w hw => hermite_poly_approx μ hsub hr hd_ge w hw) S short

end QL.MLKEMn256
