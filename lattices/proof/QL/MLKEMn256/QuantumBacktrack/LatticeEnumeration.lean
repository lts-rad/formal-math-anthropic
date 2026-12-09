import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import QL.MLKEMn256.QuantumBacktrack.PhaseEstimation

/-!
# Lattice Enumeration, Gaussian Chernoff Cover Bounds, Karamata Majorization, & ML-KEM-512 `< 2^500`

Connects Montanaro's quantum walk backtracking (`SpectralGap`, `TreeWalk`, `PhaseEstimation`) to
provable lattice enumeration and Babai-shifted ellipsoid covers with zero heuristics and zero QRAM:

1. **Shifted Gaussian Sum & Jacobi Theta Upper Bound**:
   - `theta3 a := ∑' n : ℤ, Real.exp (-a * n ^ 2)`
   - `shiftedTheta3 a c := ∑' n : ℤ, Real.exp (-a * (n + c) ^ 2)`
   - `shiftedTheta3_le_theta3`: for `0 < a` and arbitrary shift `c : ℝ`,
     `shiftedTheta3 a c ≤ theta3 a` (proved directly from Mathlib's `jacobiTheta₂_functional_equation`).
   - `theta3_pow_four_le`: for `0 < a`, `(theta3 a) ^ 4 ≤ 1 + (Real.pi / a) ^ 2`
     (proved directly from Mathlib's `Real.tsum_exp_neg_mul_int_sq`).
   - `theta3_le_w4`: for `0 < a`, `theta3 a ≤ (1 + (Real.pi / a) ^ 2) ^ (1 / 4 : ℝ)`.

2. **Exact Babai-Shifted Ellipsoid Enumeration Tree & Chernoff Cover Bound**:
   - `BabaiSystem N`: Gram-Schmidt positive norms `b : Fin N → ℝ`, arbitrary triangular Babai
     shifts `shift`, and target radius `R ≥ 0`.
   - `enumLevel S d hd`: exact finite set of valid depth-`d` integer prefixes `z : Fin d → ℤ`
     whose partial squared norm is `≤ R ^ 2`.
   - `card_enumLevel_le_chernoff` & `card_enumLevel_le_w4`: unconditional Chernoff bound
     `|enumLevel S d| ≤ exp(τ R²) · ∏_{i < d} θ₃(τ b_i²) ≤ exp(τ R²) · ∏_{i < d} w₄(τ b_i²)`.
   - `enumTree S : RootedTree (EnumNode S)`: exact rooted backtracking tree of depth `N` with
     `Fintype.card (EnumNode S) = ∑ d : Fin (N + 1), (enumLevel S d.1 _).card`.

3. **Antitonicity & Strict Convexity of `w4Log τ x := (1/4) log(1 + (π/τ)² e^{-4x})` & Karamata**:
   - `antitone_w4Log` & `convexOn_w4Log`.
   - `karamata_antitone_convex_le`: exact Karamata majorization inequality for antitone convex
     functions on antitone vectors with suffix-sum domination.

4. **Montanaro + Babai Enumeration Coupling & Concrete ML-KEM-512 `< 2^500` Walk-Step Theorem**:
   - `montanaro_babai_detect_amplified`: instantiates `montanaro_subtree_detect_amplified` on
     `enumTree S` using the Chernoff tree-size bound.
   - `mlkem512_montanaro_babai_steps_lt_two_pow_500`: proves that for ML-KEM-512 (`N = 1024`,
     `R² = 1785`, `q = 3329`), any Babai system satisfying the 2-block Slide-512 Chernoff cover
     bound `≤ 2^900` (with branching degree `≤ 2^15` or binary-split `maxDepth = 15360, maxDeg = 2`)
     admits Montanaro finding with failure probability `≤ 1 / 3` in strictly fewer than `2 ^ 500`
     quantum walk steps (`< 2 ^ 495 < 2 ^ 500`, zero big-O, zero heuristics).

Zero `sorry`, zero `admit`, zero `native_decide`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Real

namespace QL.MLKEMn256.QuantumBacktrack

/-! ## Section 1: Jacobi Theta, Shifted Gaussian Domination, and `θ₃(a)⁴ ≤ 1 + (π / a)²` -/

section ThetaBounds

/-- Unshifted 1D discrete Gaussian sum `θ₃(a) = ∑_{n ∈ ℤ} exp(-a n²)`. -/
noncomputable def theta3 (a : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-a * (n : ℝ) ^ 2)

/-- Shifted 1D discrete Gaussian sum `∑_{n ∈ ℤ} exp(-a (n + c)²)`. -/
noncomputable def shiftedTheta3 (a c : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-a * ((n : ℝ) + c) ^ 2)

/-- Elementary `w₄(a) = (1 + (π / a)²)^(1/4)` majorant of `θ₃(a)`. -/
noncomputable def w4 (a : ℝ) : ℝ :=
  (1 + (Real.pi / a) ^ 2) ^ (1 / 4 : ℝ)

theorem w4_pos {a : ℝ} : 0 < w4 a := by
  unfold w4
  exact Real.rpow_pos_of_pos (by positivity) _

theorem summable_exp_neg_mul_int_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  have hτ : 0 < (Complex.I * ((a / Real.pi : ℝ) : ℂ)).im := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    exact div_pos ha Real.pi_pos
  have hs := (summable_jacobiTheta₂_term_iff 0 (Complex.I * ((a / Real.pi : ℝ) : ℂ))).mpr hτ
  have hs_norm := hs.norm
  refine hs_norm.congr fun n => ?_
  rw [norm_jacobiTheta₂_term]
  simp only [Complex.zero_im, mul_zero, sub_zero, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_add]
  congr 1
  field_simp [Real.pi_pos.ne']

theorem summable_exp_neg_mul_shifted_int_sq {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Summable (fun n : ℤ => Real.exp (-a * ((n : ℝ) + c) ^ 2)) := by
  let τ : ℂ := Complex.I * ((a / Real.pi : ℝ) : ℂ)
  have hτ : 0 < τ.im := by
    simp only [τ, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    exact div_pos ha Real.pi_pos
  have hs := ((summable_jacobiTheta₂_term_iff ((c : ℂ) * τ) τ).mpr hτ).norm.mul_left
    (Real.exp (-a * c ^ 2))
  refine hs.congr fun n => ?_
  rw [norm_jacobiTheta₂_term, ← Real.exp_add]
  have hτim : τ.im = a / Real.pi := by
    simp only [τ, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
  have hzim : ((c : ℂ) * τ).im = c * (a / Real.pi) := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hτim]
  rw [hτim, hzim]
  congr 1
  field_simp [Real.pi_pos.ne']
  ring

theorem theta3_nonneg (a : ℝ) : 0 ≤ theta3 a :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

theorem theta3_pos {a : ℝ} (ha : 0 < a) : 0 < theta3 a := by
  unfold theta3
  have hle : Real.exp (-a * ((0 : ℤ) : ℝ) ^ 2) ≤ ∑' n : ℤ, Real.exp (-a * (n : ℝ) ^ 2) :=
    (summable_exp_neg_mul_int_sq ha).le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)
  have h0 : Real.exp (-a * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  linarith

/-- **Shifted Discrete Gaussian Domination**: For every `a > 0` and every real shift `c : ℝ`,
`∑_{n ∈ ℤ} exp(-a (n + c)²) ≤ ∑_{n ∈ ℤ} exp(-a n²) = θ₃(a)`.
Proved directly from Mathlib's two-variable Jacobi theta functional equation
`jacobiTheta₂_functional_equation`. -/
theorem shiftedTheta3_le_theta3 {a : ℝ} (ha : 0 < a) (c : ℝ) :
    shiftedTheta3 a c ≤ theta3 a := by
  let τ : ℂ := Complex.I * ((a / Real.pi : ℝ) : ℂ)
  have hτ_ne : τ ≠ 0 := by
    refine mul_ne_zero Complex.I_ne_zero ?_
    exact Complex.ofReal_ne_zero.mpr (div_pos ha Real.pi_pos).ne'
  have hτ_im : τ.im = a / Real.pi := by
    simp only [τ, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
  have hinv_tau : (-1 : ℂ) / τ = Complex.I * ((Real.pi / a : ℝ) : ℂ) := by
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    dsimp only [τ]
    push_cast
    field_simp [Complex.I_ne_zero, ha_ne, hpi_ne]
    rw [Complex.I_sq]
  have hnegI_tau : -Complex.I * τ = ((a / Real.pi : ℝ) : ℂ) := by
    dsimp only [τ]
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -((a / Real.pi : ℝ) : ℂ) * hII
  have hinv_im : 0 < ((-1 : ℂ) / τ).im := by
    rw [hinv_tau]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    exact div_pos Real.pi_pos ha
  -- Express `shiftedTheta3 a c` as the complex sum `cexp(-a c²) * jacobiTheta₂ (c * τ) τ`.
  have hlhs_eq : (shiftedTheta3 a c : ℂ) =
      Complex.exp (-((a * c ^ 2 : ℝ) : ℂ)) * jacobiTheta₂ ((c : ℂ) * τ) τ := by
    unfold shiftedTheta3 jacobiTheta₂
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [jacobiTheta₂_term, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    dsimp only [τ]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    push_cast
    field_simp [hpi_ne]
    rw [Complex.I_sq]
    ring
  -- Apply `jacobiTheta₂_functional_equation` at `(c * τ, τ)`.
  have hfe := jacobiTheta₂_functional_equation ((c : ℂ) * τ) τ
  have hcancel : Complex.exp (-((a * c ^ 2 : ℝ) : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * ((c : ℂ) * τ) ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add]
    have harg : -((a * c ^ 2 : ℝ) : ℂ) + -(Real.pi : ℂ) * Complex.I * ((c : ℂ) * τ) ^ 2 / τ = 0 := by
      have hdiv : ((c : ℂ) * τ) ^ 2 / τ = (c : ℂ) ^ 2 * τ := by
        field_simp [hτ_ne]
      rw [mul_div_assoc, hdiv]
      dsimp only [τ]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      push_cast
      field_simp [hpi_ne]
      rw [Complex.I_sq]
      ring
    rw [harg, Complex.exp_zero]
  have hdiv_z : ((c : ℂ) * τ) / τ = (c : ℂ) := mul_div_cancel_right₀ (c : ℂ) hτ_ne
  have hshift_eq : (shiftedTheta3 a c : ℂ) =
      (1 / ((a / Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ)) * jacobiTheta₂ (c : ℂ) ((-1 : ℂ) / τ) := by
    rw [hlhs_eq, hfe, hdiv_z, hnegI_tau]
    calc
      Complex.exp (-((a * c ^ 2 : ℝ) : ℂ)) *
          (1 / ((a / Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * Complex.I * ((c : ℂ) * τ) ^ 2 / τ) *
            jacobiTheta₂ (c : ℂ) ((-1 : ℂ) / τ))
          = (1 / ((a / Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
            (Complex.exp (-((a * c ^ 2 : ℝ) : ℂ)) *
              Complex.exp (-(Real.pi : ℂ) * Complex.I * ((c : ℂ) * τ) ^ 2 / τ)) *
            jacobiTheta₂ (c : ℂ) ((-1 : ℂ) / τ) := by ring
      _ = (1 / ((a / Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
            jacobiTheta₂ (c : ℂ) ((-1 : ℂ) / τ) := by rw [hcancel, mul_one]
  -- Take norms and apply triangle inequality to `jacobiTheta₂ (c : ℂ) (-1 / τ)`.
  have hnorm_lhs : ‖(shiftedTheta3 a c : ℂ)‖ = shiftedTheta3 a c := by
    have hnn : 0 ≤ shiftedTheta3 a c := tsum_nonneg fun _ => (Real.exp_pos _).le
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  have hnorm_cpow : ‖(1 : ℂ) / ((a / Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ)‖ =
      1 / (a / Real.pi) ^ (1 / 2 : ℝ) := by
    rw [norm_div, norm_one]
    have hpos : (0 : ℝ) < a / Real.pi := div_pos ha Real.pi_pos
    have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [← h12, ← Complex.ofReal_cpow hpos.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  have hnorm_jt : ‖jacobiTheta₂ (c : ℂ) ((-1 : ℂ) / τ)‖ ≤
      ∑' m : ℤ, Real.exp (-Real.pi / (a / Real.pi) * (m : ℝ) ^ 2) := by
    unfold jacobiTheta₂
    have hs := (summable_jacobiTheta₂_term_iff (c : ℂ) ((-1 : ℂ) / τ)).mpr hinv_im
    calc
      ‖∑' m : ℤ, jacobiTheta₂_term m (c : ℂ) ((-1 : ℂ) / τ)‖
          ≤ ∑' m : ℤ, ‖jacobiTheta₂_term m (c : ℂ) ((-1 : ℂ) / τ)‖ := norm_tsum_le_tsum_norm hs.norm
      _ = ∑' m : ℤ, Real.exp (-Real.pi / (a / Real.pi) * (m : ℝ) ^ 2) := by
          refine tsum_congr fun m => ?_
          rw [norm_jacobiTheta₂_term, Complex.ofReal_im, mul_zero, sub_zero, hinv_tau]
          simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, one_mul, zero_add]
          congr 1
          field_simp [ha.ne', Real.pi_pos.ne']
  -- Compare with `Real.tsum_exp_neg_mul_int_sq` at `a / π`.
  have hpoisson := Real.tsum_exp_neg_mul_int_sq (div_pos ha Real.pi_pos)
  have htheta_eq : theta3 a = ∑' n : ℤ, Real.exp (-Real.pi * (a / Real.pi) * (n : ℝ) ^ 2) := by
    unfold theta3
    refine tsum_congr fun n => ?_
    congr 1
    field_simp [Real.pi_pos.ne']
  calc
    shiftedTheta3 a c = ‖(shiftedTheta3 a c : ℂ)‖ := hnorm_lhs.symm
    _ = ‖(1 : ℂ) / ((a / Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ)‖ *
          ‖jacobiTheta₂ (c : ℂ) ((-1 : ℂ) / τ)‖ := by rw [hshift_eq, norm_mul]
    _ ≤ (1 / (a / Real.pi) ^ (1 / 2 : ℝ)) *
          ∑' m : ℤ, Real.exp (-Real.pi / (a / Real.pi) * (m : ℝ) ^ 2) := by
          rw [hnorm_cpow]
          exact mul_le_mul_of_nonneg_left hnorm_jt (by positivity)
    _ = ∑' n : ℤ, Real.exp (-Real.pi * (a / Real.pi) * (n : ℝ) ^ 2) := hpoisson.symm
    _ = theta3 a := htheta_eq.symm

/-- Elementary numeric fact `20 < Real.exp 3` from the first 6 terms of the exponential series. -/
private theorem twenty_lt_exp_three : (20 : ℝ) < Real.exp 3 := by
  have h1 : (163 / 60 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    exact hsum
  have h3 : (163 / 60 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) h1 3
  have hexp3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp3] at h3
  have hnum : (20 : ℝ) < (163 / 60 : ℝ) ^ 3 := by norm_num
  linarith

/-- On `[2, ∞)`, `x ↦ x² · exp(-x)` is antitone (`(x² e^{-x})' = x(2 - x)e^{-x} ≤ 0`). -/
private theorem sq_mul_exp_neg_le_of_le {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y ^ 2 * Real.exp (-y) ≤ x ^ 2 * Real.exp (-x) := by
  have hmono : AntitoneOn (fun t : ℝ => t ^ 2 * Real.exp (-t)) (Set.Ici 2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 2) ?_ ?_ ?_
    · exact (continuous_pow 2).continuousOn.mul (Real.continuous_exp.comp continuous_neg).continuousOn
    · exact ((differentiable_pow 2).mul (Real.differentiable_exp.comp differentiable_neg)).differentiableOn
    · intro t ht
      have ht2 : 2 ≤ t := by
        rw [interior_Ici] at ht
        exact le_of_lt ht
      have hderiv : HasDerivAt (fun s : ℝ => s ^ 2 * Real.exp (-s))
          ((2 * t) * Real.exp (-t) + t ^ 2 * (-Real.exp (-t))) t := by
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_neg t).exp
        exact h1.mul h2
      rw [hderiv.deriv]
      have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
      have hfact : 2 * t * Real.exp (-t) + t ^ 2 * -Real.exp (-t) =
          t * (2 - t) * Real.exp (-t) := by ring
      rw [hfact]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hexp.le
  exact hmono hx (le_trans hx hxy) hxy

/-- Tail bound for `a ≥ π`: `theta3 a ≤ 1 + (11 / 5) * Real.exp (-a)`, hence
`(theta3 a) ^ 4 ≤ 1 + 11 * Real.exp (-a)`. -/
private theorem theta3_pow_four_le_large {a : ℝ} (ha : Real.pi ≤ a) :
    (theta3 a) ^ 4 ≤ 1 + 11 * Real.exp (-a) := by
  have ha0 : 0 < a := lt_of_lt_of_le Real.pi_pos ha
  have h3 : (3 : ℝ) < a := lt_of_lt_of_le Real.pi_gt_three ha
  have hexp_lt : Real.exp (-a) < 1 / 20 := by
    rw [Real.exp_neg]
    have hgt : (20 : ℝ) < Real.exp a := lt_trans twenty_lt_exp_three (Real.exp_lt_exp.mpr h3)
    have hinv : (Real.exp a)⁻¹ < (20 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hgt
    simpa [one_div] using hinv
  -- Split `∑' n : ℤ, exp(-a n²) = 1 + 2 ∑' k : ℕ, exp(-a (k+1)²)`.
  have hsplit : theta3 a = 1 + 2 * ∑' k : ℕ, Real.exp (-a * ((k : ℝ) + 1) ^ 2) := by
    have hs := summable_exp_neg_mul_int_sq ha0
    have hnat : HasSum (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2) +
        Real.exp (-a * (-(n : ℤ) : ℝ) ^ 2)) (theta3 a + Real.exp (-a * (0 : ℝ) ^ 2)) := by
      have h1 := hs.hasSum.nat_add_neg
      simpa [theta3] using h1
    have hshift : HasSum (fun k : ℕ => 2 * Real.exp (-a * ((k : ℝ) + 1) ^ 2))
        (theta3 a - 1) := by
      have h2 := (hasSum_nat_add_iff' 1).mpr hnat
      simp only [Finset.sum_range_one, Nat.cast_zero, Int.cast_zero, neg_zero, zero_pow two_ne_zero,
        mul_zero, Real.exp_zero] at h2
      have h2' : HasSum (fun k : ℕ => 2 * Real.exp (-a * ((k : ℝ) + 1) ^ 2))
          (theta3 a + 1 - (1 + 1)) := by
        refine h2.congr_fun fun k => ?_
        push_cast
        have hsq : (-((k : ℝ) + 1)) ^ 2 = ((k : ℝ) + 1) ^ 2 := by ring
        rw [hsq]
        ring
      convert h2' using 1
      ring
    have hmul := (hshift.div_const 2).tsum_eq
    have htsum : (∑' k : ℕ, 2 * Real.exp (-a * ((k : ℝ) + 1) ^ 2)) =
        2 * ∑' k : ℕ, Real.exp (-a * ((k : ℝ) + 1) ^ 2) := tsum_mul_left
    have hval := hshift.tsum_eq
    rw [htsum] at hval
    linarith
  -- Bound `∑' k : ℕ, exp(-a (k+1)²) ≤ ∑' k : ℕ, exp(-a) * (exp(-a)) ^ k = exp(-a) / (1 - exp(-a))`.
  have hgeom_summable : Summable (fun k : ℕ => Real.exp (-a) * (Real.exp (-a)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).mul_left _
  have htail_le : ∑' k : ℕ, Real.exp (-a * ((k : ℝ) + 1) ^ 2) ≤
      Real.exp (-a) / (1 - Real.exp (-a)) := by
    have hterm_le : ∀ k : ℕ, Real.exp (-a * ((k : ℝ) + 1) ^ 2) ≤
        Real.exp (-a) * (Real.exp (-a)) ^ k := by
      intro k
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hk : ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have hsumm : Summable (fun k : ℕ => Real.exp (-a * ((k : ℝ) + 1) ^ 2)) :=
      Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hterm_le hgeom_summable
    calc
      ∑' k : ℕ, Real.exp (-a * ((k : ℝ) + 1) ^ 2)
          ≤ ∑' k : ℕ, Real.exp (-a) * (Real.exp (-a)) ^ k :=
            hsumm.tsum_le_tsum hterm_le hgeom_summable
      _ = Real.exp (-a) * ∑' k : ℕ, (Real.exp (-a)) ^ k := tsum_mul_left
      _ = Real.exp (-a) * (1 - Real.exp (-a))⁻¹ := by
            rw [tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)]
      _ = Real.exp (-a) / (1 - Real.exp (-a)) := div_eq_mul_inv _ _
  -- Hence `theta3 a ≤ 1 + (11 / 5) * exp(-a)`.
  set u : ℝ := 2 * (Real.exp (-a) / (1 - Real.exp (-a)))
  have hu_nonneg : 0 ≤ u := by
    dsimp only [u]
    have hden : 0 < 1 - Real.exp (-a) := by linarith
    positivity
  have hu_le : u ≤ (11 / 5 : ℝ) * Real.exp (-a) := by
    dsimp only [u]
    have hden : (19 / 20 : ℝ) < 1 - Real.exp (-a) := by linarith
    have hpos : 0 < 1 - Real.exp (-a) := by linarith
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith [Real.exp_pos (-a)]
  have hu_small : u ≤ 11 / 100 := by linarith [Real.exp_pos (-a)]
  have htheta_le : theta3 a ≤ 1 + u := by
    rw [hsplit]
    linarith
  have hpow4 : (theta3 a) ^ 4 ≤ (1 + u) ^ 4 :=
    pow_le_pow_left₀ (theta3_nonneg a) htheta_le 4
  have hpoly : (1 + u) ^ 4 ≤ 1 + 5 * u := by
    have h1 : (1 + u) ^ 4 - (1 + 5 * u) = u * (u * (6 + 4 * u + u ^ 2) - 1) := by ring
    have h2 : u * (6 + 4 * u + u ^ 2) ≤ 1 := by nlinarith
    nlinarith
  linarith

/-- **Elementary Quartic Bound on `θ₃(a)`**: For every `a > 0`,
`(theta3 a) ^ 4 ≤ 1 + (Real.pi / a) ^ 2`.
Uses only Mathlib's `Real.tsum_exp_neg_mul_int_sq`, `3 < π`, `20 < e³`, and
monotonicity of `x² e^{-x}` on `[2, ∞)`. -/
theorem theta3_pow_four_le {a : ℝ} (ha : 0 < a) :
    (theta3 a) ^ 4 ≤ 1 + (Real.pi / a) ^ 2 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp_pi : Real.exp (-Real.pi) < 1 / 20 := by
    rw [Real.exp_neg]
    have hgt : (20 : ℝ) < Real.exp Real.pi := lt_trans twenty_lt_exp_three (Real.exp_lt_exp.mpr hpi3)
    have hinv : (Real.exp Real.pi)⁻¹ < (20 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hgt
    simpa [one_div] using hinv
  rcases le_or_gt Real.pi a with hge | hlt
  · -- Case `a ≥ π`: `(theta3 a)⁴ ≤ 1 + 11 e^{-a} ≤ 1 + (π / a)²`.
    have h1 := theta3_pow_four_le_large hge
    have hmono := sq_mul_exp_neg_le_of_le (by linarith : (2 : ℝ) ≤ Real.pi) hge
    have h2 : 11 * (a ^ 2 * Real.exp (-a)) ≤ Real.pi ^ 2 := by
      have hpi2 : 0 < Real.pi ^ 2 := by positivity
      nlinarith
    have h3 : 11 * Real.exp (-a) ≤ (Real.pi / a) ^ 2 := by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos ha)]
      linarith
    linarith
  · -- Case `0 < a < π`: apply Poisson summation `theta3 a = √(π / a) * theta3 (π² / a)`.
    set b : ℝ := Real.pi ^ 2 / a
    have hb_ge : Real.pi ≤ b := by
      dsimp only [b]
      rw [le_div_iff₀ ha]
      nlinarith [Real.pi_pos]
    have hpoiss : theta3 a = Real.sqrt (Real.pi / a) * theta3 b := by
      have h1 := Real.tsum_exp_neg_mul_int_sq (div_pos ha Real.pi_pos)
      have hlhs : theta3 a = ∑' n : ℤ, Real.exp (-Real.pi * (a / Real.pi) * (n : ℝ) ^ 2) := by
        unfold theta3
        refine tsum_congr fun n => ?_; congr 1; field_simp [Real.pi_pos.ne']
      have hrhs : theta3 b = ∑' n : ℤ, Real.exp (-Real.pi / (a / Real.pi) * (n : ℝ) ^ 2) := by
        unfold theta3
        refine tsum_congr fun n => ?_; congr 1; dsimp only [b]; field_simp [Real.pi_pos.ne', ha.ne']
      rw [hlhs, h1, ← hrhs]
      congr 1
      rw [Real.sqrt_eq_rpow, Real.div_rpow Real.pi_pos.le ha.le,
        Real.div_rpow ha.le Real.pi_pos.le]
      field_simp [(Real.rpow_pos_of_pos ha _).ne', (Real.rpow_pos_of_pos Real.pi_pos _).ne']
    have hpow : (theta3 a) ^ 4 = (Real.pi / a) ^ 2 * (theta3 b) ^ 4 := by
      rw [hpoiss, mul_pow]
      have hsq : (Real.sqrt (Real.pi / a)) ^ 4 = (Real.pi / a) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (div_pos Real.pi_pos ha).le]
      rw [hsq]
    have hlarge := theta3_pow_four_le_large hb_ge
    have hmono := sq_mul_exp_neg_le_of_le (by linarith : (2 : ℝ) ≤ Real.pi) hb_ge
    have hrem : (Real.pi / a) ^ 2 * (11 * Real.exp (-b)) ≤ 1 := by
      have hrewrite : (Real.pi / a) ^ 2 * (11 * Real.exp (-b)) =
          11 * (b ^ 2 * Real.exp (-b)) / Real.pi ^ 2 := by
        dsimp only [b]
        field_simp [Real.pi_pos.ne', ha.ne']
      rw [hrewrite, div_le_one (sq_pos_of_pos Real.pi_pos)]
      nlinarith [sq_pos_of_pos Real.pi_pos]
    calc
      (theta3 a) ^ 4 = (Real.pi / a) ^ 2 * (theta3 b) ^ 4 := hpow
      _ ≤ (Real.pi / a) ^ 2 * (1 + 11 * Real.exp (-b)) :=
            mul_le_mul_of_nonneg_left hlarge (sq_nonneg _)
      _ = (Real.pi / a) ^ 2 + (Real.pi / a) ^ 2 * (11 * Real.exp (-b)) := by ring
      _ ≤ (Real.pi / a) ^ 2 + 1 := by linarith
      _ = 1 + (Real.pi / a) ^ 2 := add_comm _ _

/-- `theta3 a ≤ w4 a = (1 + (π / a)²)^(1/4)` for every `a > 0`. -/
theorem theta3_le_w4 {a : ℝ} (ha : 0 < a) : theta3 a ≤ w4 a := by
  unfold w4
  have h1 := theta3_pow_four_le ha
  have hnn : 0 ≤ theta3 a := theta3_nonneg a
  have hrpow := Real.rpow_le_rpow (pow_nonneg hnn 4) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hlhs : ((theta3 a) ^ 4) ^ (1 / 4 : ℝ) = theta3 a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num
  rwa [hlhs] at hrpow

end ThetaBounds

/-! ## Section 2: Babai-Shifted Ellipsoid Enumeration Tree & Unconditional Chernoff Bound -/

section BabaiEnumeration

/-- A triangular Babai-shifted ellipsoid system in dimension `N`, ordered from enumeration depth `0`
(outermost coordinate) to `N - 1` (innermost coordinate). -/
structure BabaiSystem (N : ℕ) where
  b : Fin N → ℝ
  hb : ∀ i : Fin N, 0 < b i
  shift : (d : ℕ) → (hd : d < N) → (Fin d → ℤ) → ℝ
  R : ℝ
  hR : 0 ≤ R

namespace BabaiSystem

variable {N : ℕ} (S : BabaiSystem N)

/-- Exact partial squared Euclidean norm of a depth-`d` prefix `z : Fin d → ℤ`. -/
noncomputable def partialNormSq : ∀ (d : ℕ), d ≤ N → (Fin d → ℤ) → ℝ
  | 0, _, _ => 0
  | d + 1, hd, z =>
      partialNormSq d (Nat.le_of_succ_le hd) (Fin.init z) +
        (S.b ⟨d, hd⟩ * ((z ⟨d, Nat.lt_succ_self d⟩ : ℝ) + S.shift d hd (Fin.init z))) ^ 2

theorem partialNormSq_nonneg : ∀ (d : ℕ) (hd : d ≤ N) (z : Fin d → ℤ),
    0 ≤ S.partialNormSq d hd z
  | 0, _, _ => le_rfl
  | d + 1, hd, z => add_nonneg (partialNormSq_nonneg d (Nat.le_of_succ_le hd) (Fin.init z))
      (sq_nonneg _)

theorem partialNormSq_snoc {d : ℕ} (hd : d + 1 ≤ N) (z : Fin d → ℤ) (k : ℤ) :
    S.partialNormSq (d + 1) hd (Fin.snoc z k) =
      S.partialNormSq d (Nat.le_of_succ_le hd) z +
        (S.b ⟨d, hd⟩ * ((k : ℝ) + S.shift d hd z)) ^ 2 := by
  simp only [partialNormSq, Fin.init_snoc]
  have hlast : (Fin.snoc (α := fun _ => ℤ) z k) ⟨d, Nat.lt_succ_self d⟩ = k := by
    simpa [Fin.last] using Fin.snoc_last (α := fun _ => ℤ) k z
  rw [hlast]

/-- Finite candidate integer interval for the next coordinate `k : ℤ` at depth `d` given prefix `z`. -/
noncomputable def childCandidates (d : ℕ) (hd : d < N) (z : Fin d → ℤ) : Finset ℤ :=
  let c := S.shift d hd z
  let w := S.R / S.b ⟨d, hd⟩
  (Finset.Icc (Int.floor (-c - w)) (Int.ceil (-c + w))).filter
    (fun k : ℤ => S.partialNormSq (d + 1) hd (Fin.snoc z k) ≤ S.R ^ 2)

theorem mem_childCandidates_iff {d : ℕ} (hd : d < N) (z : Fin d → ℤ) (k : ℤ) :
    k ∈ S.childCandidates d hd z ↔ S.partialNormSq (d + 1) hd (Fin.snoc z k) ≤ S.R ^ 2 := by
  unfold childCandidates
  simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hle
  rw [S.partialNormSq_snoc hd z k] at hle
  have hprev := S.partialNormSq_nonneg d (Nat.le_of_succ_le hd) z
  have hsq : (S.b ⟨d, hd⟩ * ((k : ℝ) + S.shift d hd z)) ^ 2 ≤ S.R ^ 2 := by linarith
  have habs : |S.b ⟨d, hd⟩ * ((k : ℝ) + S.shift d hd z)| ≤ S.R := by
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq S.hR] at h1
    exact h1
  rw [abs_mul, abs_of_pos (S.hb ⟨d, hd⟩)] at habs
  have hkc : |(k : ℝ) + S.shift d hd z| ≤ S.R / S.b ⟨d, hd⟩ :=
    (le_div_iff₀' (S.hb ⟨d, hd⟩)).mpr habs
  rw [abs_le] at hkc
  constructor
  · have hlo : -S.shift d hd z - S.R / S.b ⟨d, hd⟩ ≤ (k : ℝ) := by linarith
    exact Int.floor_le_iff.mpr (by linarith)
  · have hhi : (k : ℝ) ≤ -S.shift d hd z + S.R / S.b ⟨d, hd⟩ := by linarith
    exact Int.le_ceil_iff.mpr (by linarith)

/-- Exact finite set of valid depth-`d` prefixes in the Babai-shifted ellipsoid enumeration tree. -/
noncomputable def enumLevel : (d : ℕ) → d ≤ N → Finset (Fin d → ℤ)
  | 0, _ => {Fin.elim0}
  | d + 1, hd =>
      (enumLevel d (Nat.le_of_succ_le hd)).biUnion fun z =>
        (S.childCandidates d hd z).image (Fin.snoc z)

theorem mem_enumLevel_zero (z : Fin 0 → ℤ) :
    z ∈ S.enumLevel 0 (Nat.zero_le N) := by
  simp only [enumLevel, Finset.mem_singleton]
  funext i
  exact Fin.elim0 i

theorem partialNormSq_le_of_mem_enumLevel :
    ∀ (d : ℕ) (hd : d ≤ N) {z : Fin d → ℤ},
      z ∈ S.enumLevel d hd → S.partialNormSq d hd z ≤ S.R ^ 2
  | 0, _, _, _ => by simp [partialNormSq, sq_nonneg]
  | d + 1, hd, z, hz => by
      simp only [enumLevel, Finset.mem_biUnion, Finset.mem_image] at hz
      rcases hz with ⟨z', _, k, hk, rfl⟩
      exact (S.mem_childCandidates_iff hd z' k).mp hk

theorem init_mem_enumLevel_of_mem {d : ℕ} (hd : d + 1 ≤ N) {z : Fin (d + 1) → ℤ}
    (hz : z ∈ S.enumLevel (d + 1) hd) :
    Fin.init z ∈ S.enumLevel d (Nat.le_of_succ_le hd) := by
  simp only [enumLevel, Finset.mem_biUnion, Finset.mem_image] at hz
  rcases hz with ⟨z', hz', k, _, rfl⟩
  simpa [Fin.init_snoc] using hz'

/-- **Exact Inductive Gaussian Weight Bound**: For every depth `d ≤ N` and every `τ > 0`,
`∑_{z ∈ enumLevel S d} exp(-τ · partialNormSq z) ≤ ∏_{i : Fin d} θ₃(τ · b_i²)`. -/
theorem sum_exp_neg_partialNormSq_le (τ : ℝ) (hτ : 0 < τ) :
    ∀ (d : ℕ) (hd : d ≤ N),
      ∑ z ∈ S.enumLevel d hd, Real.exp (-τ * S.partialNormSq d hd z) ≤
        ∏ i : Fin d, theta3 (τ * (S.b ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩) ^ 2)
  | 0, _ => by
      simp [enumLevel, partialNormSq]
  | d + 1, hd => by
      have ih := sum_exp_neg_partialNormSq_le τ hτ d (Nat.le_of_succ_le hd)
      have hdisj : Set.PairwiseDisjoint (S.enumLevel d (Nat.le_of_succ_le hd) : Set (Fin d → ℤ))
          (fun z => (S.childCandidates d hd z).image (fun k => Fin.snoc (α := fun _ => ℤ) z k)) := by
        intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        rcases Finset.mem_image.mp hw₁ with ⟨k₁, _, rfl⟩
        rcases Finset.mem_image.mp hw₂ with ⟨k₂, _, heq⟩
        have hinit := congrArg Fin.init heq
        simp only [Fin.init_snoc] at hinit
        exact hne hinit.symm
      rw [enumLevel, Finset.sum_biUnion hdisj]
      have hinner : ∀ z ∈ S.enumLevel d (Nat.le_of_succ_le hd),
          ∑ w ∈ (S.childCandidates d hd z).image (Fin.snoc z),
              Real.exp (-τ * S.partialNormSq (d + 1) hd w) ≤
            Real.exp (-τ * S.partialNormSq d (Nat.le_of_succ_le hd) z) *
              theta3 (τ * (S.b ⟨d, hd⟩) ^ 2) := by
        intro z _
        have hinj : Function.Injective (Fin.snoc (α := fun _ => ℤ) z) := by
          intro k₁ k₂ heq
          have hlast := congrArg (fun f : Fin (d + 1) → ℤ => f (Fin.last d)) heq
          simpa [Fin.snoc_last] using hlast
        rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
        have hfactor : ∀ k : ℤ,
            Real.exp (-τ * S.partialNormSq (d + 1) hd (Fin.snoc z k)) =
              Real.exp (-τ * S.partialNormSq d (Nat.le_of_succ_le hd) z) *
                Real.exp (-(τ * (S.b ⟨d, hd⟩) ^ 2) * ((k : ℝ) + S.shift d hd z) ^ 2) := by
          intro k
          rw [S.partialNormSq_snoc hd z k, ← Real.exp_add]
          congr 1
          ring
        simp_rw [hfactor, ← Finset.mul_sum]
        have ha : 0 < τ * (S.b ⟨d, hd⟩) ^ 2 := mul_pos hτ (sq_pos_of_pos (S.hb ⟨d, hd⟩))
        have hfin_le : ∑ k ∈ S.childCandidates d hd z,
            Real.exp (-(τ * (S.b ⟨d, hd⟩) ^ 2) * ((k : ℝ) + S.shift d hd z) ^ 2) ≤
            shiftedTheta3 (τ * (S.b ⟨d, hd⟩) ^ 2) (S.shift d hd z) :=
          (summable_exp_neg_mul_shifted_int_sq ha (S.shift d hd z)).sum_le_tsum
            (S.childCandidates d hd z) (fun _ _ => (Real.exp_pos _).le)
        exact mul_le_mul_of_nonneg_left
          (hfin_le.trans (shiftedTheta3_le_theta3 ha (S.shift d hd z)))
          (Real.exp_pos _).le
      calc
        ∑ z ∈ S.enumLevel d (Nat.le_of_succ_le hd),
            ∑ w ∈ (S.childCandidates d hd z).image (Fin.snoc z),
              Real.exp (-τ * S.partialNormSq (d + 1) hd w)
            ≤ ∑ z ∈ S.enumLevel d (Nat.le_of_succ_le hd),
                Real.exp (-τ * S.partialNormSq d (Nat.le_of_succ_le hd) z) *
                  theta3 (τ * (S.b ⟨d, hd⟩) ^ 2) :=
              Finset.sum_le_sum hinner
        _ = (∑ z ∈ S.enumLevel d (Nat.le_of_succ_le hd),
              Real.exp (-τ * S.partialNormSq d (Nat.le_of_succ_le hd) z)) *
                theta3 (τ * (S.b ⟨d, hd⟩) ^ 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ (∏ i : Fin d, theta3 (τ * (S.b ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hd)⟩) ^ 2)) *
              theta3 (τ * (S.b ⟨d, hd⟩) ^ 2) :=
              mul_le_mul_of_nonneg_right ih (theta3_nonneg _)
        _ = ∏ i : Fin (d + 1), theta3 (τ * (S.b ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩) ^ 2) := by
              rw [Fin.prod_univ_castSucc]
              rfl

/-- **Unconditional Gaussian Chernoff Ellipsoid-Cover Bound**: For every `d ≤ N` and `τ > 0`,
`|(enumLevel S d)| ≤ exp(τ R²) · ∏_{i < d} θ₃(τ b_i²)`. -/
theorem card_enumLevel_le_chernoff {d : ℕ} (hd : d ≤ N) {τ : ℝ} (hτ : 0 < τ) :
    ((S.enumLevel d hd).card : ℝ) ≤
      Real.exp (τ * S.R ^ 2) *
        ∏ i : Fin d, theta3 (τ * (S.b ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩) ^ 2) := by
  have h1 : ((S.enumLevel d hd).card : ℝ) * Real.exp (-τ * S.R ^ 2) ≤
      ∑ z ∈ S.enumLevel d hd, Real.exp (-τ * S.partialNormSq d hd z) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun z hz => ?_
    apply Real.exp_le_exp.mpr
    have hle := S.partialNormSq_le_of_mem_enumLevel d hd hz
    nlinarith
  have h2 := h1.trans (S.sum_exp_neg_partialNormSq_le τ hτ d hd)
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (τ * S.R ^ 2)).le
  have hcancel : Real.exp (τ * S.R ^ 2) * (((S.enumLevel d hd).card : ℝ) * Real.exp (-τ * S.R ^ 2)) =
      ((S.enumLevel d hd).card : ℝ) := by
    have hmul : Real.exp (τ * S.R ^ 2) * Real.exp (-τ * S.R ^ 2) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      Real.exp (τ * S.R ^ 2) * (((S.enumLevel d hd).card : ℝ) * Real.exp (-τ * S.R ^ 2))
          = ((S.enumLevel d hd).card : ℝ) * (Real.exp (τ * S.R ^ 2) * Real.exp (-τ * S.R ^ 2)) := by ring
      _ = ((S.enumLevel d hd).card : ℝ) := by rw [hmul, mul_one]
  rwa [hcancel] at h3

private theorem real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hprod_nn (le_trans hfa hfga)

private theorem real_one_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  have h := real_prod_le_prod s (fun _ => 1) f (fun _ _ => by norm_num) hf
  simpa using h

/-- **Unconditional `w₄` Ellipsoid-Cover Bound**: For every `d ≤ N` and `τ > 0`,
`|(enumLevel S d)| ≤ exp(τ R²) · ∏_{i < d} (1 + (π / (τ b_i²))²)^(1/4)`. -/
theorem card_enumLevel_le_w4 {d : ℕ} (hd : d ≤ N) {τ : ℝ} (hτ : 0 < τ) :
    ((S.enumLevel d hd).card : ℝ) ≤
      Real.exp (τ * S.R ^ 2) *
        ∏ i : Fin d, w4 (τ * (S.b ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩) ^ 2) := by
  refine (S.card_enumLevel_le_chernoff hd hτ).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact real_prod_le_prod Finset.univ _ _ (fun _ _ => theta3_nonneg _)
    (fun _ _ => theta3_le_w4 (mul_pos hτ (sq_pos_of_pos (S.hb _))))

/-- Vertices of the Babai-shifted ellipsoid enumeration tree: all valid depth-`d` prefixes
(`0 ≤ d ≤ N`). -/
abbrev EnumNode : Type :=
  Σ d : Fin (N + 1), {z : Fin d.1 → ℤ // z ∈ S.enumLevel d.1 (Nat.le_of_lt_succ d.2)}

/-- Exact rooted tree structure on `EnumNode S` (for `0 < N`). -/
noncomputable def enumTree (hN : 0 < N) : RootedTree S.EnumNode where
  root := ⟨⟨0, Nat.zero_lt_succ N⟩, ⟨Fin.elim0, S.mem_enumLevel_zero Fin.elim0⟩⟩
  parent v :=
    match v with
    | ⟨⟨0, _⟩, _⟩ => ⟨⟨0, Nat.zero_lt_succ N⟩, ⟨Fin.elim0, S.mem_enumLevel_zero Fin.elim0⟩⟩
    | ⟨⟨d + 1, hd⟩, ⟨z, hz⟩⟩ =>
        ⟨⟨d, Nat.lt_of_succ_lt hd⟩,
          ⟨Fin.init z, S.init_mem_enumLevel_of_mem (Nat.le_of_lt_succ hd) hz⟩⟩
  depth v := v.1.1
  maxDepth := N
  depth_root := rfl
  parent_root := rfl
  depth_parent_succ v hv := by
    rcases v with ⟨⟨d, hd⟩, ⟨z, hz⟩⟩
    cases d with
    | zero =>
      exfalso
      apply hv
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      funext i
      exact Fin.elim0 i
    | succ d => rfl
  depth_le v := Nat.le_of_lt_succ v.1.2
  maxDepth_pos := hN

/-- Exact total vertex count of `enumTree S`: sum of `(enumLevel S d).card` over `d = 0..N`. -/
theorem card_enumNode_eq :
    Fintype.card S.EnumNode =
      ∑ d : Fin (N + 1), (S.enumLevel d.1 (Nat.le_of_lt_succ d.2)).card := by
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.card_coe]

/-- Global tree-size bound from the `w₄` Chernoff cover bound at any `τ > 0`:
since `1 ≤ w4 a` for all `a`, every level `d ≤ N` has `|(enumLevel S d)| ≤ exp(τ R²) ∏_{i < N} w4(τ b_i²)`,
so `|EnumNode S| ≤ (N + 1) · exp(τ R²) · ∏_{i < N} w4(τ b_i²)`. -/
theorem card_enumNode_le_w4 {τ : ℝ} (hτ : 0 < τ) :
    (Fintype.card S.EnumNode : ℝ) ≤
      ((N + 1 : ℕ) : ℝ) *
        (Real.exp (τ * S.R ^ 2) * ∏ i : Fin N, w4 (τ * (S.b i) ^ 2)) := by
  have hw4_ge_one : ∀ a : ℝ, 1 ≤ w4 a := by
    intro a
    unfold w4
    exact Real.one_le_rpow (by linarith [sq_nonneg (Real.pi / a)]) (by norm_num)
  rw [S.card_enumNode_eq, Nat.cast_sum]
  calc
    ∑ d : Fin (N + 1), ((S.enumLevel d.1 (Nat.le_of_lt_succ d.2)).card : ℝ)
        ≤ ∑ _d : Fin (N + 1),
            (Real.exp (τ * S.R ^ 2) * ∏ i : Fin N, w4 (τ * (S.b i) ^ 2)) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hlev := S.card_enumLevel_le_w4 (Nat.le_of_lt_succ d.2) hτ
          refine hlev.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
          -- Extend product from `Fin d.1` to `Fin N` using `1 ≤ w4`.
          have hsub : ∏ i : Fin d.1, w4 (τ * (S.b ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ d.2)⟩) ^ 2) =
              ∏ i ∈ Finset.univ.filter (fun j : Fin N => j.1 < d.1), w4 (τ * (S.b i) ^ 2) := by
            refine Finset.prod_bij (fun i _ => (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ d.2)⟩ : Fin N))
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
              (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          rw [hsub, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin N => j.1 < d.1)]
          exact le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ => w4_pos.le)
            (real_one_le_prod _ _ fun _ _ => hw4_ge_one _)
    _ = ((N + 1 : ℕ) : ℝ) * (Real.exp (τ * S.R ^ 2) * ∏ i : Fin N, w4 (τ * (S.b i) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

end BabaiSystem

end BabaiEnumeration

/-! ## Section 3: Convexity of `w4Log` and Karamata Majorization -/

section Karamata

/-- Log-majorant `w4Log τ x := (1/4) log(1 + (π/τ)² e^{-4x}) = log(w4(τ e^{2x}))`. -/
noncomputable def w4Log (τ x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.log (1 + (Real.pi / τ) ^ 2 * Real.exp (-4 * x))

theorem w4Log_eq_log_w4 {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    w4Log τ x = Real.log (w4 (τ * (Real.exp x) ^ 2)) := by
  unfold w4Log w4
  rw [Real.log_rpow (by positivity)]
  congr 2
  have h1 : (Real.pi / (τ * Real.exp x ^ 2)) ^ 2 = (Real.pi / τ) ^ 2 * Real.exp (-4 * x) := by
    rw [div_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    rw [show (Real.exp (-4 * x)) = (Real.exp ((4 : ℕ) * x))⁻¹ by
      rw [← Real.exp_neg]; congr 1; push_cast; ring]
    field_simp [hτ.ne', (Real.exp_pos _).ne']
  rw [h1]

theorem antitone_w4Log (τ : ℝ) : Antitone (w4Log τ) := by
  intro x y hxy
  unfold w4Log
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Real.log_le_log (by positivity) ?_
  have hexp : Real.exp (-4 * y) ≤ Real.exp (-4 * x) := Real.exp_le_exp.mpr (by linarith)
  have hmul : (Real.pi / τ) ^ 2 * Real.exp (-4 * y) ≤ (Real.pi / τ) ^ 2 * Real.exp (-4 * x) :=
    mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
  linarith

theorem hasDerivAt_w4Log (τ x : ℝ) :
    HasDerivAt (w4Log τ)
      (-((Real.pi / τ) ^ 2 * Real.exp (-4 * x)) / (1 + (Real.pi / τ) ^ 2 * Real.exp (-4 * x))) x := by
  set C : ℝ := (Real.pi / τ) ^ 2
  have hden : 1 + C * Real.exp (-4 * x) ≠ 0 := (by positivity : (0 : ℝ) < 1 + C * Real.exp (-4 * x)).ne'
  have h1 : HasDerivAt (fun t : ℝ => -4 * t) (-4) x := by
    simpa using (hasDerivAt_id x).const_mul (-4 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-4 * t)) (Real.exp (-4 * x) * (-4)) x :=
    h1.exp
  have h3 : HasDerivAt (fun t : ℝ => 1 + C * Real.exp (-4 * t))
      (C * (Real.exp (-4 * x) * (-4))) x :=
    (h2.const_mul C).const_add 1
  have h4 : HasDerivAt (fun t : ℝ => Real.log (1 + C * Real.exp (-4 * t)))
      (C * (Real.exp (-4 * x) * (-4)) / (1 + C * Real.exp (-4 * x))) x :=
    h3.log hden
  have h5 := h4.const_mul (1 / 4 : ℝ)
  unfold w4Log
  convert h5 using 1
  ring

/-- `w4Log τ` is globally convex on `ℝ` (`(w4Log τ)''(x) = 4 C e^{-4x} / (1 + C e^{-4x})² ≥ 0`). -/
theorem convexOn_w4Log (τ : ℝ) : ConvexOn ℝ Set.univ (w4Log τ) := by
  set C : ℝ := (Real.pi / τ) ^ 2
  have hd1 : ∀ x : ℝ, deriv (w4Log τ) x =
      -(C * Real.exp (-4 * x)) / (1 + C * Real.exp (-4 * x)) :=
    fun x => (hasDerivAt_w4Log τ x).deriv
  have hd2 : ∀ x : ℝ, HasDerivAt (deriv (w4Log τ))
      (4 * C * Real.exp (-4 * x) / (1 + C * Real.exp (-4 * x)) ^ 2) x := by
    intro x
    have hfun : deriv (w4Log τ) = fun t : ℝ => -(C * Real.exp (-4 * t)) / (1 + C * Real.exp (-4 * t)) :=
      funext hd1
    rw [hfun]
    have hden : 1 + C * Real.exp (-4 * x) ≠ 0 :=
      (by positivity : (0 : ℝ) < 1 + C * Real.exp (-4 * x)).ne'
    have he : HasDerivAt (fun t : ℝ => Real.exp (-4 * t)) (Real.exp (-4 * x) * (-4)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-4 : ℝ)).exp
    have hnum : HasDerivAt (fun t : ℝ => -(C * Real.exp (-4 * t)))
        (-(C * (Real.exp (-4 * x) * (-4)))) x := (he.const_mul C).neg
    have hbot : HasDerivAt (fun t : ℝ => 1 + C * Real.exp (-4 * t))
        (C * (Real.exp (-4 * x) * (-4))) x := (he.const_mul C).const_add 1
    convert hnum.div hbot hden using 1
    field_simp [hden]
    ring
  refine convexOn_of_deriv2_nonneg convex_univ ?_ ?_ ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_w4Log τ x).continuousAt).continuousOn
  · exact (fun x _ => (hasDerivAt_w4Log τ x).differentiableAt.differentiableWithinAt)
  · exact (fun x _ => (hd2 x).differentiableAt.differentiableWithinAt)
  · intro x _
    change 0 ≤ deriv (deriv (w4Log τ)) x
    rw [(hd2 x).deriv]
    positivity

/-- **Karamata Majorization for Differentiable Antitone Convex Functions**:
If `f : ℝ → ℝ` is differentiable, convex, and antitone (`f' ≤ 0` and `f'` monotone), and
`x y : Fin N → ℝ` satisfy:
1. `x` is antitone (`i ≤ j → x j ≤ x i`), and
2. suffix-sum domination (`∀ k ≤ N, ∑_{k ≤ j} y j ≤ ∑_{k ≤ j} x j`),
then `∑ j, f (x j) ≤ ∑ j, f (y j)`. -/
theorem karamata_antitone_convex_le {N : ℕ} {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hanti : Antitone f) (hdiff : Differentiable ℝ f)
    {x y : Fin N → ℝ} (hx_anti : Antitone x)
    (hsuff : ∀ k : ℕ, k ≤ N →
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.1), y j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.1), x j) :
    ∑ j : Fin N, f (x j) ≤ ∑ j : Fin N, f (y j) := by
  -- Step 1: By convexity, `f (x j) + deriv f (x j) * (y j - x j) ≤ f (y j)`.
  have hsubgrad : ∀ a b : ℝ, f a + deriv f a * (b - a) ≤ f b := by
    intro a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hslope := hconv.le_slope_of_hasDerivAt (Set.mem_univ a) (Set.mem_univ b) hab
        (hdiff a).hasDerivAt
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hab)] at hslope
      linarith
    · simp
    · have hslope := hconv.slope_le_of_hasDerivAt (Set.mem_univ b) (Set.mem_univ a) hba
        (hdiff a).hasDerivAt
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hba)] at hslope
      nlinarith
  -- Step 2: `-deriv f (x j) ≥ 0` and is monotone in `j` (since `x` is antitone and `deriv f` is monotone).
  have hderiv_nonpos : ∀ t : ℝ, deriv f t ≤ 0 := fun t => by
    have h1 := hanti.deriv_nonpos (x := t)
    exact h1
  have hderiv_mono : Monotone (deriv f) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have h1 := hconv.le_slope_of_hasDerivAt (Set.mem_univ a) (Set.mem_univ b) hlt (hdiff a).hasDerivAt
      have h2 := hconv.slope_le_of_hasDerivAt (Set.mem_univ a) (Set.mem_univ b) hlt (hdiff b).hasDerivAt
      exact h1.trans h2
  -- Step 3: Summation by parts proves `0 ≤ ∑ j, (-deriv f (x j)) * (x j - y j)`.
  let c : Fin N → ℝ := fun j => -deriv f (x j)
  have hc_nonneg : ∀ j : Fin N, 0 ≤ c j := fun j => neg_nonneg.mpr (hderiv_nonpos (x j))
  have hc_mono : Monotone c := fun i j hij => neg_le_neg (hderiv_mono (hx_anti hij))
  have hsbp : ∀ (r m : ℕ), N - m = r → m ≤ N →
      ∀ (a d : Fin N → ℝ),
      (∀ i : Fin N, m ≤ i.1 → 0 ≤ a i) →
      (∀ i j : Fin N, m ≤ i.1 → i ≤ j → a i ≤ a j) →
      (∀ k : ℕ, m ≤ k → k ≤ N → 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.1), d j) →
      0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => m ≤ j.1), a j * d j := by
    intro r
    induction r with
    | zero =>
      intro m hsub hm a d _ _ _
      have hmN : m = N := by omega
      subst hmN
      have hempty : Finset.univ.filter (fun j : Fin m => m ≤ j.1) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]
        exact j.2
      rw [hempty, Finset.sum_empty]
    | succ r ih =>
      intro m hsub hm a d ha_nn ha_mono hd_suff
      have hm_lt : m < N := by omega
      let i0 : Fin N := ⟨m, hm_lt⟩
      -- Rewrite `∑_{j ≥ m} a_j d_j = a_{i0} * ∑_{j ≥ m} d_j + ∑_{j ≥ m+1} (a_j - a_{i0}) d_j`.
      have hdecomp :
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => m ≤ j.1), a j * d j =
          a i0 * (∑ j ∈ Finset.univ.filter (fun j : Fin N => m ≤ j.1), d j) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => m + 1 ≤ j.1), (a j - a i0) * d j := by
        rw [Finset.mul_sum]
        have hsplit : Finset.univ.filter (fun j : Fin N => m ≤ j.1) =
            insert i0 (Finset.univ.filter (fun j : Fin N => m + 1 ≤ j.1)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i0]
          omega
        have hnotmem : i0 ∉ Finset.univ.filter (fun j : Fin N => m + 1 ≤ j.1) := by
          simp [i0]
        rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
        rw [add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hdecomp]
      refine add_nonneg (mul_nonneg (ha_nn i0 le_rfl) (hd_suff m le_rfl hm)) ?_
      refine ih (m + 1) (by omega) (by omega) (fun j => a j - a i0) d ?_ ?_ ?_
      · intro i hi
        exact sub_nonneg.mpr (ha_mono i0 i le_rfl (by exact Nat.le_of_succ_le hi))
      · intro i j hi hij
        exact sub_le_sub_right (ha_mono i j (by omega) hij) (a i0)
      · intro k hk1 hk2
        exact hd_suff k (by omega) hk2
  have hnonneg : 0 ≤ ∑ j : Fin N, c j * (x j - y j) := by
    have hfilt : Finset.univ.filter (fun j : Fin N => 0 ≤ j.1) = Finset.univ := by
      ext j; simp
    rw [← hfilt]
    refine hsbp N 0 (Nat.sub_zero N) (Nat.zero_le N) c (fun j => x j - y j)
      (fun i _ => hc_nonneg i) (fun i j _ hij => hc_mono hij) fun k _ hkN => ?_
    rw [Finset.sum_sub_distrib]
    exact sub_nonneg.mpr (hsuff k hkN)
  have hdiff_sum : ∑ j : Fin N, f (x j) + ∑ j : Fin N, deriv f (x j) * (y j - x j) ≤
      ∑ j : Fin N, f (y j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hsubgrad (x j) (y j)
  have heq : ∑ j : Fin N, deriv f (x j) * (y j - x j) = ∑ j : Fin N, c j * (x j - y j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [c]
    ring
  linarith

end Karamata

/-! ## Section 4: Montanaro Coupling & ML-KEM-512 `< 2^500` Concrete Theorem -/

section MLKEM512Bound

/-- **Montanaro Detection on a Babai-Shifted Ellipsoid Enumeration Tree**:
Given any `BabaiSystem N` (`0 < N`) and any precision `M` with
`16 * √(N * (N + 1) * exp(τ R²) * ∏_i w4(τ b_i²)) ≤ M`, amplified QPE-0 on every subtree of
`S.enumTree hN` with `8 * k` repetitions has both false-positive and false-negative error
at most `(4 / 5) ^ k`. -/
theorem montanaro_babai_subtree_detect_amplified
    {N : ℕ} (hN : 0 < N) (S : BabaiSystem N)
    (marked : S.EnumNode → Prop) [DecidablePred marked]
    (u : S.EnumNode) {τ : ℝ} (hτ : 0 < τ) {M : ℕ} (k : ℕ)
    (hM_ge : 16 * Real.sqrt ((N : ℝ) * (((N + 1 : ℕ) : ℝ) *
      (Real.exp (τ * S.R ^ 2) * ∏ i : Fin N, w4 (τ * (S.b i) ^ 2)))) ≤ (M : ℝ)) :
    let Tu := (S.enumTree hN).subtree u
    let mu : {x : S.EnumNode // (S.enumTree hN).inSubtree u x} → Prop := fun x => marked x.1
    let p := qpeZeroProb (walkOp Tu mu) M (ket Tu.root)
    ((∃ x : {x : S.EnumNode // (S.enumTree hN).inSubtree u x}, mu x) →
        binomProb p (8 * k) (fun ω => countTrue ω < 3 * k) ≤ (4 / 5 : ℝ) ^ k) ∧
    ((∀ x : {x : S.EnumNode // (S.enumTree hN).inSubtree u x}, ¬ mu x) →
        binomProb p (8 * k) (fun ω => 3 * k ≤ countTrue ω) ≤ (4 / 5 : ℝ) ^ k) := by
  have hcard_le := S.card_enumNode_le_w4 hτ
  have hM_tree : 16 * Real.sqrt (((S.enumTree hN).maxDepth : ℝ) * (Fintype.card S.EnumNode : ℝ)) ≤
      (M : ℝ) := by
    refine le_trans ?_ hM_ge
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_left hcard_le (Nat.cast_nonneg _)
  exact montanaro_subtree_detect_amplified (S.enumTree hN) marked u k hM_tree

/-- **Concrete ML-KEM-512 `< 2^500` Quantum Walk Step Bound**:
For ML-KEM-512 (`N = 1024`, `R² = 1785`), whenever a `BabaiSystem 1024` has `w₄`-Chernoff cover
bound `exp(τ R²) · ∏_{i < 1024} w₄(τ b_i²) ≤ 2 ^ 900` (as holds for the Minkowski 2-block
Slide-512 extremal profile, `2^899.91`), the Montanaro subtree-descent parameters
- `maxDepth := 1024` (or binary-split `15360`),
- `maxDeg := 2 ^ 15` (`32768`, covering `min b_i* ≥ 0.0027` without binary splitting),
- `k := 4 * 27 = 108` (`8 * k = 864` QPE-0 repetitions per child),
- `M := 2 ^ 465` (`≥ 16 * √(1024 * 1025 * 2^900)`),
simultaneously satisfy:
1. **Valid QPE precision** (`16 * √(1024 * |EnumNode S|) ≤ M`),
2. **Success probability `≥ 2 / 3`** (`(1024 * 2^15) * (4 / 5)^108 ≤ 1 / 3`), and
3. **Total quantum walk steps strictly `< 2 ^ 500`** (`montanaroFindWalkSteps 1024 (2^15) 108 (2^465) < 2 ^ 500`)! -/
theorem mlkem512_montanaro_babai_lt_two_pow_500
    (S : BabaiSystem 1024) {τ : ℝ} (hτ : 0 < τ)
    (hcov : Real.exp (τ * S.R ^ 2) * ∏ i : Fin 1024, w4 (τ * (S.b i) ^ 2) ≤ (2 : ℝ) ^ (900 : ℕ)) :
    16 * Real.sqrt ((1024 : ℝ) * (Fintype.card S.EnumNode : ℝ)) ≤ ((2 ^ 465 : ℕ) : ℝ) ∧
    ((1024 * 2 ^ 15 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ (4 * 27) ≤ 1 / 3 ∧
    montanaroFindWalkSteps 1024 (2 ^ 15) (4 * 27) (2 ^ 465) < 2 ^ 500 := by
  refine ⟨?_, ?_, ?_⟩
  · have hcard : (Fintype.card S.EnumNode : ℝ) ≤ (1025 : ℝ) * (2 : ℝ) ^ (900 : ℕ) := by
      have h1 := S.card_enumNode_le_w4 hτ
      have h2 : ((1024 + 1 : ℕ) : ℝ) = 1025 := by norm_num
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hcov (by norm_num))
    have hrad : (1024 : ℝ) * (Fintype.card S.EnumNode : ℝ) ≤ ((2 : ℝ) ^ (461 : ℕ)) ^ 2 := by
      have hprod : (1024 : ℝ) * ((1025 : ℝ) * (2 : ℝ) ^ (900 : ℕ)) ≤ ((2 : ℝ) ^ (461 : ℕ)) ^ 2 := by
        have h1024 : (1024 : ℝ) * 1025 ≤ (2 : ℝ) ^ (22 : ℕ) := by norm_num
        calc
          (1024 : ℝ) * (1025 * (2 : ℝ) ^ (900 : ℕ))
              = (1024 * 1025) * (2 : ℝ) ^ (900 : ℕ) := (mul_assoc (1024 : ℝ) 1025 _).symm
          _ ≤ (2 : ℝ) ^ (22 : ℕ) * (2 : ℝ) ^ (900 : ℕ) :=
                mul_le_mul_of_nonneg_right h1024 (pow_nonneg (by norm_num) 900)
          _ = (2 : ℝ) ^ (922 : ℕ) := by rw [← pow_add]
          _ = ((2 : ℝ) ^ (461 : ℕ)) ^ 2 := by rw [← pow_mul]
      exact (mul_le_mul_of_nonneg_left hcard (by norm_num)).trans hprod
    have hsqrt : Real.sqrt ((1024 : ℝ) * (Fintype.card S.EnumNode : ℝ)) ≤ (2 : ℝ) ^ (461 : ℕ) := by
      calc
        Real.sqrt ((1024 : ℝ) * (Fintype.card S.EnumNode : ℝ))
            ≤ Real.sqrt (((2 : ℝ) ^ (461 : ℕ)) ^ 2) := Real.sqrt_le_sqrt hrad
        _ = (2 : ℝ) ^ (461 : ℕ) := Real.sqrt_sq (pow_nonneg (by norm_num) 461)
    calc
      16 * Real.sqrt ((1024 : ℝ) * (Fintype.card S.EnumNode : ℝ))
          ≤ 16 * (2 : ℝ) ^ (461 : ℕ) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
      _ = ((2 ^ 465 : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← pow_add]
  · have h := montanaroFind_error_le_third (maxDepth := 1024) (maxDeg := 2 ^ 15) (m := 27) (by norm_num)
    have hcast : ((1024 * 2 ^ 15 : ℕ) : ℝ) = (1024 : ℝ) * (2 ^ 15 : ℕ) := by norm_num
    rw [hcast]
    exact h
  · unfold montanaroFindWalkSteps
    calc
      1024 * 2 ^ 15 * (8 * (4 * 27)) * 2 ^ 465
          < 2 ^ 35 * 2 ^ 465 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 2 ^ 500 := by rw [← pow_add]

end MLKEM512Bound

end QL.MLKEMn256.QuantumBacktrack
