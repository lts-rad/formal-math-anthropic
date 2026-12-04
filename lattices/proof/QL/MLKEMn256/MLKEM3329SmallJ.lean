/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.LRR26SharpenedMLKEM
public import QL.P01.MLWE.Decode
public import QL.P01.Decode.Lattice.VJ
public import QL.Prob.Uniform.Measure
import QL.P01.MLWE.Lattice
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.NormNum.Prime

/-!
# Sharp Small-`J` List-Decoding at Literal NIST `n = 256, q = 3329` (`J = 5 / 5 / 11`, down from `J = 51`)

Replaces the worst-case `γ₀ = 1.05` (`J = 51`, list-size bound `3^50 ≈ 2^79`) from
`LRR26SharpenedMLKEM.lean` with tight literal `n = 256, q = 3329` decodability bounds using:

1. **`MLWE.prob_ndMin_le_nd`** directly with `exp(-η_lat * 256)` (5× sharper exponent than
   `prob_ndMin_le`'s `-(η/5) * 256`) and exact `log(2 * 3329) < 9` (30× sharper than `n + 2 = 258`).
2. **Exact Chernoff MGF bounds** for `CBD_2` (`binomial 2`) and `CBD_3` (`binomial 3`), replacing
   the generic `B_0^4` Hoeffding bound:
   - `∫ x, exp (λ * x^2) ∂binomial 2 = (6 + 8 * exp λ + 2 * exp (4 * λ)) / 16`
   - `∫ x, exp (λ * x^2) ∂binomial 3 = (20 + 30 * exp λ + 12 * exp (4 * λ) + 2 * exp (9 * λ)) / 64`

## Main Theorems (Zero `sorry`, Standard Axioms Only)
- **`decodingRatio_5_lt`** & **`decodingRatio_11_lt`** & **`decodingRatio_10_lt`**:
  `decodingRatio 5 < 1311/1000`, `decodingRatio 11 < 1170/1000`, `decodingRatio 10 < 1183/1000`.
- **`mlkem512_3329_smallJ_decodable`** (`d = 2, J = 5, γ₀ = 1311/1000, R = 1785`):
  bad-key fraction **`< 1/16`** (`< 0.025`), `MLWE.solutions` outputs a list of size **`≤ 81`**.
- **`mlkem768_3329_smallJ_decodable`** (`d = 3, J = 5, γ₀ = 1311/1000, R = 1775`):
  bad-key fraction **`< 1/16`** (`< 0.025`), `MLWE.solutions` outputs a list of size **`≤ 81`**.
- **`mlkem1024_3329_smallJ_decodable`** (`d = 4, J = 11, γ₀ = 1170/1000, R = 2215`):
  bad-key fraction **`< 1/16`** (`< 0.04`), `MLWE.solutions` outputs a list of size **`≤ 59049`**.
- **`mlkem1024_3329_J10_decodable`** (`d = 4, J = 10, γ₀ = 1183/1000, R = 2175`):
  bad-key fraction **`< 1/8`**, `MLWE.solutions` outputs a list of size **`≤ 19683`**.
-/

public section

namespace QL.MLKEMn256

open MeasureTheory ProbabilityTheory Real Euclid
open QL QL.MLWE QL.KEM
open scoped QL.P01.ModuleLWE

/-! ## 1. `decodingRatio J` Bounds for `J = 5, 10, 11` -/

private lemma decodingRatio_pow_eq (J : ℕ) (hJ : 1 ≤ J) :
    decodingRatio J ^ (2 * J) = (J + 1 : ℝ) * (1 + 1 / (J : ℝ)) ^ J := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have h1pos : 0 < 1 + 1 / (J : ℝ) := by positivity
  have hv := QL.vJ_pow (J := J) hJ
  have hsq : (decodingRatio J ^ J) ^ 2 = (J + 1 : ℝ) * (1 + 1 / (J : ℝ)) ^ J := by
    rw [hv, mul_pow, pow_two (√(J : ℝ)), Real.mul_self_sqrt hJ0.le,
      ← rpow_natCast ((1 + 1 / (J : ℝ)) ^ (((J : ℝ) + 1) / 2)) 2,
      ← rpow_mul h1pos.le]
    have hexp : (((J : ℝ) + 1) / 2) * (2 : ℕ) = ((J + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, rpow_natCast, pow_succ]
    field_simp
  rw [mul_comm 2 J, pow_mul, hsq]

private lemma decodingRatio_lt_of_pow {J : ℕ} {γ : ℝ} (hJ : 1 ≤ J) (hγ : 0 ≤ γ)
    (h : (J + 1 : ℝ) * (1 + 1 / (J : ℝ)) ^ J < γ ^ (2 * J)) :
    decodingRatio J < γ := by
  have hpos : 0 ≤ decodingRatio J := by
    unfold decodingRatio; positivity
  exact lt_of_pow_lt_pow_left₀ (2 * J) hγ ((decodingRatio_pow_eq J hJ).trans_lt h)

theorem decodingRatio_5_lt : decodingRatio 5 < (1311 / 1000 : ℝ) :=
  decodingRatio_lt_of_pow (by decide) (by norm_num) (by norm_num)

theorem decodingRatio_10_lt : decodingRatio 10 < (1183 / 1000 : ℝ) :=
  decodingRatio_lt_of_pow (by decide) (by norm_num) (by norm_num)

theorem decodingRatio_11_lt : decodingRatio 11 < (1170 / 1000 : ℝ) :=
  decodingRatio_lt_of_pow (by decide) (by norm_num) (by norm_num)

theorem leastListIndex_5_le : leastListIndex (1311 / 1000 : ℝ) ≤ 5 :=
  leastJ_le (by decide) decodingRatio_5_lt

theorem leastListIndex_10_le : leastListIndex (1183 / 1000 : ℝ) ≤ 10 :=
  leastJ_le (by decide) decodingRatio_10_lt

theorem leastListIndex_11_le : leastListIndex (1170 / 1000 : ℝ) ≤ 11 :=
  leastJ_le (by decide) decodingRatio_11_lt

/-! ## 2. Exact Chernoff MGF Bounds for `CBD_2` (`binomial 2`) and `CBD_3` (`binomial 3`) -/

private lemma integral_uniformOn_finset {α : Type} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset α) (f : α → ℝ) :
    ∫ x, f x ∂uniformOn (s : Set α) = (∑ x ∈ s, f x) / s.card := by
  have integrable : IntegrableOn f s .count := by
    rw [← Set.biUnion_of_singleton (s : Set α)]
    exact integrableOn_finset_iUnion.2 fun _ _ => integrableOn_singleton (hx := by simp)
  rw [uniformOn, ProbabilityTheory.cond, integral_smul_measure, setIntegral_finset _ integrable]
  simp [div_eq_inv_mul, Measure.real]

private lemma integral_binomial_eq (η : ℕ) (f : ℤ → ℝ) :
    ∫ x, f x ∂binomial η =
      (∑ b : Fin η → Bool, ∑ c : Fin η → Bool, f (ones b - ones c)) / (4 : ℝ) ^ η := by
  rw [binomial, integral_map (Measurable.aemeasurable .of_discrete)
    (Measurable.aestronglyMeasurable .of_discrete), ← Finset.coe_univ,
    integral_uniformOn_finset, Fintype.sum_prod_type]
  simp [ones, ← mul_pow]

private lemma mgf_binomial_2 (lam : ℝ) :
    ∫ x, Real.exp (lam * (x : ℝ) ^ 2) ∂binomial 2 =
      (6 + 8 * Real.exp lam + 2 * Real.exp (4 * lam)) / 16 := by
  rw [integral_binomial_eq]
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun ⟨a, b⟩ i => match i with | 0 => a | 1 => b
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hsum : ∀ (g : (Fin 2 → Bool) → ℝ),
      ∑ b : Fin 2 → Bool, g b = ∑ x : Bool × Bool, g (e.symm x) :=
    fun g => (Equiv.sum_comp e.symm g).symm
  simp_rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool]
  have hones : ∀ a b : Bool,
      (ones (e.symm (a, b)) : ℤ) = (if a then 1 else 0) + (if b then 1 else 0) := by
    intro a b; cases a <;> cases b <;> decide
  simp_rw [hones]
  norm_num [Real.exp_zero]
  ring

private lemma mgf_binomial_3 (lam : ℝ) :
    ∫ x, Real.exp (lam * (x : ℝ) ^ 2) ∂binomial 3 =
      (20 + 30 * Real.exp lam + 12 * Real.exp (4 * lam) + 2 * Real.exp (9 * lam)) / 64 := by
  rw [integral_binomial_eq]
  -- Evaluate the finite sum over `(Fin 3 → Bool) × (Fin 3 → Bool)` via equivalence to `Bool × Bool × Bool`
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun f => (f 0, f 1, f 2)
      invFun := fun ⟨a, b, c⟩ i => match i with | 0 => a | 1 => b | 2 => c
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hsum : ∀ (g : (Fin 3 → Bool) → ℝ),
      ∑ b : Fin 3 → Bool, g b = ∑ x : Bool × Bool × Bool, g (e.symm x) :=
    fun g => (Equiv.sum_comp e.symm g).symm
  simp_rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool]
  have hones : ∀ a b c : Bool,
      (ones (e.symm (a, b, c)) : ℤ) =
        (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> decide
  simp_rw [hones]
  norm_num [Real.exp_zero]
  ring

/-- General Chernoff tail for `normW 1 (s ω) (e ω) ^ 2 = ∑ p, (coef s e p)^2` under i.i.d.
`binomial η` coordinates. -/
theorem prob_normW_ge_chernoff {Ω : Type} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω]
    {d m n η : ℕ} [NeZero n]
    {A : Ω → Matrix (Fin m) (Fin d) (NegacyclicMod n 3329)}
    {s : Ω → Fin d → Negacyclic ℤ n} {e : Ω → Fin m → Negacyclic ℤ n}
    (draws : Draws (unif Ω) (binomial η) (binomial η) A s e)
    {lam R M : ℝ} (hlam : 0 < lam) (hR : 0 ≤ R)
    (hM : ∫ x, Real.exp (lam * (x : ℝ) ^ 2) ∂binomial η ≤ M) :
    (unif Ω).real {ω | √R ≤ normW 1 (s ω) (e ω)} ≤
      M ^ ((d + m) * n) * Real.exp (-lam * R) := by
  haveI : IsProbabilityMeasure (unif Ω) := inferInstance
  set X : Ω → ℝ := fun ω => Real.exp (lam * normW 1 (s ω) (e ω) ^ 2)
  have hX_nn : ∀ ω, 0 ≤ X ω := fun ω => (Real.exp_pos _).le
  have hX_int : Integrable X (unif Ω) := Integrable.of_finite
  have hmarkov : Real.exp (lam * R) * (unif Ω).real {ω | Real.exp (lam * R) ≤ X ω} ≤
      ∫ ω, X ω ∂(unif Ω) :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hX_nn) hX_int (Real.exp (lam * R))
  have hsub : {ω | √R ≤ normW 1 (s ω) (e ω)} ⊆ {ω | Real.exp (lam * R) ≤ X ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, X] at hω ⊢
    apply Real.exp_le_exp.2
    have hsq : R ≤ normW 1 (s ω) (e ω) ^ 2 := by
      have hnn : 0 ≤ normW 1 (s ω) (e ω) := norm_nonneg _
      have := sq_le_sq' (by linarith [Real.sqrt_nonneg R]) hω
      simpa [Real.sq_sqrt hR] using this
    exact mul_le_mul_of_nonneg_left hsq hlam.le
  have hmeas_le : (unif Ω).real {ω | √R ≤ normW 1 (s ω) (e ω)} ≤
      (∫ ω, X ω ∂(unif Ω)) * Real.exp (-lam * R) := by
    have h1 : Real.exp (lam * R) * (unif Ω).real {ω | √R ≤ normW 1 (s ω) (e ω)} ≤
        ∫ ω, X ω ∂(unif Ω) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans hmarkov
    calc (unif Ω).real {ω | √R ≤ normW 1 (s ω) (e ω)}
        = (Real.exp (lam * R) * (unif Ω).real {ω | √R ≤ normW 1 (s ω) (e ω)}) *
            Real.exp (-lam * R) := by
          rw [mul_comm (Real.exp (lam * R)), mul_assoc, ← Real.exp_add]
          ring_nf; simp
      _ ≤ (∫ ω, X ω ∂(unif Ω)) * Real.exp (-lam * R) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  -- Factor `X ω = ∏ p, exp (lam * (coef (s ω) (e ω) p)^2)` using `iIndepFun`
  have hX_eq : X = fun ω => ∏ p : (Fin d ⊕ Fin m) × Fin n,
      Real.exp (lam * ((coef (s ω) (e ω) p : ℝ) ^ 2)) := by
    funext ω
    simp only [X, normW_sq, weight, one_mul, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ => ?_
    rcases p with ⟨i | j, k⟩ <;> simp [one_mul]
  have hindep : iIndepFun (fun (p : (Fin d ⊕ Fin m) × Fin n) (ω : Ω) =>
      Real.exp (lam * ((coef (s ω) (e ω) p : ℝ) ^ 2))) (unif Ω) := by
    have hbase := draws.indep
    exact hbase.comp (fun _ (z : ℤ) => Real.exp (lam * (z : ℝ) ^ 2)) (fun _ => .of_discrete)
  have hint_prod : ∫ ω, X ω ∂(unif Ω) =
      ∏ p : (Fin d ⊕ Fin m) × Fin n,
        ∫ ω, Real.exp (lam * ((coef (s ω) (e ω) p : ℝ) ^ 2)) ∂(unif Ω) := by
    rw [hX_eq]
    exact hindep.integral_fun_prod_eq_prod_integral (fun _ => .of_discrete)
  have hfactor : ∀ p : (Fin d ⊕ Fin m) × Fin n,
      ∫ ω, Real.exp (lam * ((coef (s ω) (e ω) p : ℝ) ^ 2)) ∂(unif Ω) ≤ M := by
    intro p
    have hlaw : HasLaw (fun ω => coef (s ω) (e ω) p) (binomial η) (unif Ω) := by
      rcases p with ⟨i | j, k⟩
      · exact draws.lawS i k
      · exact draws.lawE j k
    have heq : ∫ ω, Real.exp (lam * ((coef (s ω) (e ω) p : ℝ) ^ 2)) ∂(unif Ω) =
        ∫ x, Real.exp (lam * (x : ℝ) ^ 2) ∂binomial η := by
      rw [← hlaw.map_eq, integral_map hlaw.aemeasurable
        (Measurable.aestronglyMeasurable .of_discrete)]
    rw [heq]
    exact hM
  have hint_le : ∫ ω, X ω ∂(unif Ω) ≤ M ^ ((d + m) * n) := by
    rw [hint_prod]
    calc ∏ p : (Fin d ⊕ Fin m) × Fin n,
            ∫ ω, Real.exp (lam * ((coef (s ω) (e ω) p : ℝ) ^ 2)) ∂(unif Ω)
        ≤ ∏ _p : (Fin d ⊕ Fin m) × Fin n, M := by
          gcongr with p _
          exact hfactor p
      _ = M ^ ((d + m) * n) := by
          rw [Finset.prod_const, Finset.card_univ]
          simp [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact hmeas_le.trans (mul_le_mul_of_nonneg_right hint_le (Real.exp_pos _).le)

/-! ## 3. Elementary `Real.exp` / `Real.log` Rational Bounds -/

private lemma exp_le_cubic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 4 := by
  have h := Real.exp_bound (x := x) (n := 3) (by rw [abs_of_nonneg hx0]; exact hx1) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial, abs_of_nonneg hx0] at h
  have hle := (le_abs_self _).trans h
  have hx3 : 0 ≤ x ^ 3 := by positivity
  linarith

private lemma exp_le_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := exp_le_cubic hx0 hx1
  have h3 : x ^ 3 ≤ x ^ 2 := by nlinarith
  nlinarith

private lemma exp_neg_le_of_mul {x y : ℝ} (hy : 0 < y) (h : y ≤ Real.exp x) :
    Real.exp (-x) ≤ 1 / y := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hy h

private lemma log_6658_lt_9 : Real.log (2 * (3329 : ℝ)) < 9 := by
  have h6658 : (2 * (3329 : ℝ)) < Real.exp 9 := by
    have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (2 * (3329 : ℝ)) < (2718 / 1000 : ℝ) ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) he 9
      _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
  exact (Real.log_lt_iff_lt_exp (by norm_num)).2 h6658

private lemma exp_neg_nat_le (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ (1000 / 2718 : ℝ) ^ k := by
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 : Real.exp (-1 : ℝ) ≤ 1000 / 2718 := by
    have := exp_neg_le_of_mul (by norm_num) he
    simpa [one_div] using this
  have heq : Real.exp (-(k : ℝ)) = (Real.exp (-1 : ℝ)) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [heq]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h1 k

/-! ## 4. Sharp Small-`J` Decodability & List-Decoding for Literal ML-KEM-512 / 768 / 1024 -/

private lemma prime_3329_smallJ : Nat.Prime 3329 := by norm_num

private lemma largeModulus_3329 (d : ℕ) (hd : d = 2 ∨ d = 3 ∨ d = 4) :
    MLWE.LargeModulus (2 ^ 8) 3329 d d 1 (tHermite (2 ^ 8)) := by
  have h13 : 13 * 2 ^ 8 ≤ 3329 := by decide
  rcases hd with rfl | rfl | rfl
  · exact largeModulus_hermite_512 (a := 8) (q := 3329) le_rfl prime_3329_smallJ h13
  · exact largeModulus_hermite_768 (a := 8) (q := 3329) le_rfl prime_3329_smallJ h13
  · exact largeModulus_hermite_1024 (a := 8) (q := 3329) le_rfl prime_3329_smallJ h13

/-- Generic literal `n = 256, q = 3329` decodability + `MLWE.solutions` small-`J` list theorem:
combines `MLWE.prob_ndMin_le_nd` (with full `exp(-η_lat * 256)` exponent!) and
`prob_normW_ge_chernoff` (exact `CBD_η` Chernoff MGF). -/
theorem prob_not_decodable_3329_smallJ {Ω : Type} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω]
    {d η J : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 4) (hJ : 1 ≤ J)
    {γ₀ η_lat R lam M : ℝ} (hη_lat : 0 < η_lat) (hlam : 0 < lam) (hR : 0 ≤ R)
    (hγR : γ₀ * √R ≤ Real.exp (-η_lat) * √3329)
    (hM : ∫ x, Real.exp (lam * (x : ℝ) ^ 2) ∂binomial η ≤ M)
    {A : Ω → Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ 8) 3329)}
    {s : Ω → Fin d → Negacyclic ℤ (2 ^ 8)} {e : Ω → Fin d → Negacyclic ℤ (2 ^ 8)}
    (draws : Draws (unif Ω) (binomial η) (binomial η) A s e) :
    (unif Ω).real {ω | ¬Decodable 1 γ₀ (√R) (A ω) (s ω) (e ω)} ≤
      12 * (3 / 2 : ℝ) ^ (d + d) * Real.log (2 * (3329 : ℝ)) * Real.exp (-η_lat * 256) +
        M ^ ((d + d) * 256) * Real.exp (-lam * R) := by
  haveI : NeZero 3329 := ⟨by decide⟩
  haveI : NeZero (2 ^ 8) := ⟨by decide⟩
  have hd1 : 1 ≤ d := by omega
  have hsub : {ω | ¬Decodable 1 γ₀ (√R) (A ω) (s ω) (e ω)} ⊆
      {ω | extendedMinNormalizedDet (latA 1 (A ω)) ≤
        ENNReal.ofReal (Real.exp (-η_lat) * normalizedDet (latA 1 (A ω)))} ∪
      {ω | √R ≤ normW 1 (s ω) (e ω)} := by
    intro ω hnd
    by_contra hmem
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hmem
    have hnd_eq : normalizedDet (latA (n := 2 ^ 8) (q := 3329) 1 (A ω)) = √3329 := by
      rw [nd_latA (a := 8) (by omega) (by decide) one_pos]
      unfold lamq
      have h1 : (d : ℝ) / ((d : ℝ) + (d : ℝ)) = 1 / 2 := by
        have : (d : ℝ) ≠ 0 := by positivity
        field_simp; ring
      simp [h1, Real.sqrt_eq_rpow]
    have hlt : ENNReal.ofReal (γ₀ * √R) < extendedMinNormalizedDet (latA 1 (A ω)) := by
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hmem.1
      rw [hnd_eq]
      exact hγR
    exact hnd ⟨hlt, hmem.2.le⟩
  have hlat : (unif Ω).real {ω | extendedMinNormalizedDet (latA 1 (A ω)) ≤
      ENNReal.ofReal (Real.exp (-η_lat) * normalizedDet (latA 1 (A ω)))} ≤
      12 * (3 / 2 : ℝ) ^ (d + d) * Real.log (2 * (3329 : ℝ)) * Real.exp (-η_lat * 256) := by
    have hA : (unif Ω).real {ω | extendedMinNormalizedDet (latA 1 (A ω)) ≤
        ENNReal.ofReal (Real.exp (-η_lat) * normalizedDet (latA 1 (A ω)))} =
        (unif (Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ 8) 3329))).real
          {M | extendedMinNormalizedDet (latA 1 M) ≤
            ENNReal.ofReal (Real.exp (-η_lat) * normalizedDet (latA 1 M))} :=
      draws.uniform.measureReal_eq (MeasurableSet.of_discrete : MeasurableSet
        {M : Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ 8) 3329) |
          extendedMinNormalizedDet (latA 1 M) ≤
            ENNReal.ofReal (Real.exp (-η_lat) * normalizedDet (latA 1 M))})
    have hbase := prob_ndMin_le_nd (a := 8) (q := 3329) (d := d) (m := d) (ω := 1)
      hd1 hd1 (by decide) le_rfl hη_lat (isT0_hermite (a := 8) le_rfl (by decide))
      (largeModulus_3329 d hd)
    exact hA.trans_le (by simpa [show ((2 ^ 8 : ℕ) : ℝ) = 256 by norm_num] using hbase)
  have herr := prob_normW_ge_chernoff draws hlam hR hM
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hlat herr))

/-- **ML-KEM-512 (`d = 2`, `n = 256`, `q = 3329`) at `J = 5` (`γ₀ = 1311/1000`, `R = 1785`)**:
bad-key fraction is strictly **`≤ 1 / 16`** (`< 0.04`), and on every good key `MLWE.solutions`
with **`J = 5`** returns a list of length **`≤ 81`** containing `(s ω, e ω)`! -/
theorem mlkem512_3329_J5_prob_le_three_fiftieths {Ω : Type} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω]
    {A : Ω → Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)}
    {s : Ω → Fin 2 → Negacyclic ℤ (2 ^ 8)} {e : Ω → Fin 2 → Negacyclic ℤ (2 ^ 8)}
    (draws : Draws (unif Ω) (binomial 3) (binomial 3) A s e) :
    (unif Ω).real {ω | ¬Decodable 1 (1311 / 1000) (√1785) (A ω) (s ω) (e ω)} ≤ 3 / 50 := by
  haveI : NeZero 3329 := ⟨by decide⟩
  have hγR : (1311 / 1000 : ℝ) * √1785 ≤ Real.exp (-(4 / 100 : ℝ)) * √3329 := by
    have hexp : (9607 / 10000 : ℝ) ≤ Real.exp (-(4 / 100 : ℝ)) := by
      have h1 := exp_le_cubic (x := 4 / 100) (by norm_num) (by norm_num)
      have h2 : (1 : ℝ) / (1 + 4 / 100 + (4 / 100) ^ 2 / 2 + (4 / 100) ^ 3 / 4) ≤ Real.exp (-(4 / 100 : ℝ)) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) h1
      linarith [show (9607 / 10000 : ℝ) ≤ 1 / (1 + 4 / 100 + (4 / 100) ^ 2 / 2 + (4 / 100) ^ 3 / 4) by norm_num]
    have hsq : ((1311 / 1000 : ℝ) * √1785) ^ 2 ≤ ((9607 / 10000 : ℝ) * √3329) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hle1 : (1311 / 1000 : ℝ) * √1785 ≤ (9607 / 10000 : ℝ) * √3329 :=
      le_of_sq_le_sq hsq (by positivity)
    exact hle1.trans (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
  have hM : ∫ x, Real.exp ((1 / 20 : ℝ) * (x : ℝ) ^ 2) ∂binomial 3 ≤ (1084 / 1000 : ℝ) := by
    rw [mgf_binomial_3]
    have h1 := exp_le_cubic (x := 1 / 20) (by norm_num) (by norm_num)
    have h4 := exp_le_cubic (x := 4 * (1 / 20)) (by norm_num) (by norm_num)
    have h9 := exp_le_cubic (x := 9 * (1 / 20)) (by norm_num) (by norm_num)
    linarith
  have hprob := prob_not_decodable_3329_smallJ (d := 2) (η := 3) (J := 5) (Or.inl rfl) (by decide)
    (γ₀ := 1311 / 1000) (η_lat := 4 / 100) (R := 1785) (lam := 1 / 20) (M := 1084 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hγR hM draws
  have hT1 : 12 * (3 / 2 : ℝ) ^ (2 + 2) * Real.log (2 * (3329 : ℝ)) * Real.exp (-(4 / 100 : ℝ) * 256) ≤
      3 / 100 := by
    have hlog : Real.log (2 * (3329 : ℝ)) ≤ 9 := log_6658_lt_9.le
    have hexp : Real.exp (-(4 / 100 : ℝ) * 256) ≤ (1000 / 2718 : ℝ) ^ 10 :=
      (Real.exp_le_exp.2 (by norm_num)).trans (exp_neg_nat_le 10)
    have hbase : 12 * (3 / 2 : ℝ) ^ (2 + 2) * 9 * (1000 / 2718 : ℝ) ^ 10 ≤ 3 / 100 := by
      have h5 : (1000 / 2718 : ℝ) ^ 5 ≤ 68 / 10000 := by norm_num
      have h10 : (1000 / 2718 : ℝ) ^ 10 ≤ (68 / 10000 : ℝ) ^ 2 := by
        rw [show (10 : ℕ) = 5 * 2 by decide, pow_mul]
        exact pow_le_pow_left₀ (by positivity) h5 2
      have hc : 12 * (3 / 2 : ℝ) ^ (2 + 2) * 9 ≤ 550 := by norm_num
      nlinarith [sq_nonneg (68 / 10000 : ℝ)]
    have h1 : 12 * (3 / 2 : ℝ) ^ (2 + 2) * Real.log (2 * (3329 : ℝ)) ≤ 12 * (3 / 2 : ℝ) ^ (2 + 2) * 9 :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    exact (mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)).trans hbase
  have hT2 : (1084 / 1000 : ℝ) ^ ((2 + 2) * 256) * Real.exp (-(1 / 20 : ℝ) * 1785) ≤ 3 / 100 := by
    have h4 : (1084 / 1000 : ℝ) ^ 4 ≤ 1381 / 1000 := by norm_num
    have h16 : (1084 / 1000 : ℝ) ^ 16 ≤ 364 / 100 := by
      rw [show (16 : ℕ) = 4 * 4 by decide, pow_mul]
      calc ((1084 / 1000 : ℝ) ^ 4) ^ 4 ≤ (1381 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h4 4
        _ ≤ 364 / 100 := by norm_num
    have hpow1 : (1084 / 1000 : ℝ) ^ ((2 + 2) * 256) ≤ (364 / 100 : ℝ) ^ 64 := by
      rw [show (2 + 2) * 256 = 16 * 64 by decide, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) h16 64
    have hexp : Real.exp (-(1 / 20 : ℝ) * 1785) ≤ (1 / (388 / 100 : ℝ)) ^ 64 := by
      have h1 : Real.exp (-(1 / 20 : ℝ) * 1785) ≤ Real.exp (-(64 : ℕ) * (139 / 100 : ℝ)) :=
        Real.exp_le_exp.2 (by norm_num)
      have h2 : Real.exp (-(64 : ℕ) * (139 / 100 : ℝ)) = (Real.exp (-(139 / 100 : ℝ))) ^ 64 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h3 : (388 / 100 : ℝ) ≤ Real.exp (139 / 100 : ℝ) := by
        have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hstep : Real.exp (139 / 100 : ℝ) = Real.exp 1 * Real.exp (39 / 100 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        have hsq : (1 + (39 / 200 : ℝ)) ^ 2 ≤ Real.exp (39 / 100 : ℝ) := by
          calc (1 + (39 / 200 : ℝ)) ^ 2 ≤ Real.exp (39 / 200 : ℝ) ^ 2 :=
                pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (39 / 200 : ℝ)]) 2
            _ = Real.exp (39 / 100 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
        rw [hstep]
        exact (by norm_num : (388 / 100 : ℝ) ≤ (2718 / 1000 : ℝ) * (1 + 39 / 200 : ℝ) ^ 2).trans
          (mul_le_mul he1 hsq (by positivity) (Real.exp_pos _).le)
      calc Real.exp (-(1 / 20 : ℝ) * 1785)
          ≤ Real.exp (-(64 : ℕ) * (139 / 100 : ℝ)) := h1
        _ = (Real.exp (-(139 / 100 : ℝ))) ^ 64 := h2
        _ ≤ (1 / (388 / 100 : ℝ)) ^ 64 :=
            pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_le_of_mul (by norm_num) h3) 64
    have hprod : (364 / 100 : ℝ) ^ 64 * (1 / (388 / 100 : ℝ)) ^ 64 ≤ 3 / 100 := by
      rw [← mul_pow, show (364 / 100 : ℝ) * (1 / (388 / 100 : ℝ)) = 364 / 388 by norm_num,
        show (64 : ℕ) = 4 * 16 by decide, pow_mul]
      have h4' : (364 / 388 : ℝ) ^ 4 ≤ 78 / 100 := by norm_num
      have h16' : (78 / 100 : ℝ) ^ 16 ≤ 3 / 100 := by
        rw [show (16 : ℕ) = 4 * 4 by decide, pow_mul]
        have h4'' : (78 / 100 : ℝ) ^ 4 ≤ 38 / 100 := by norm_num
        calc ((78 / 100 : ℝ) ^ 4) ^ 4 ≤ (38 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h4'' 4
          _ ≤ 3 / 100 := by norm_num
      exact (pow_le_pow_left₀ (by positivity) h4' 16).trans h16'
    exact (mul_le_mul hpow1 hexp (Real.exp_pos _).le (by positivity)).trans hprod
  exact hprob.trans ((add_le_add hT1 hT2).trans (by norm_num))

theorem mlkem512_3329_J5_decodable {Ω : Type} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω]
    {A : Ω → Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)}
    {s : Ω → Fin 2 → Negacyclic ℤ (2 ^ 8)} {e : Ω → Fin 2 → Negacyclic ℤ (2 ^ 8)}
    (draws : Draws (unif Ω) (binomial 3) (binomial 3) A s e) :
    (unif Ω).real {ω | ¬Decodable 1 (1311 / 1000) (√1785) (A ω) (s ω) (e ω)} ≤ 1 / 16 ∧
    ∀ ω, Decodable 1 (1311 / 1000) (√1785) (A ω) (s ω) (e ω) →
      (solutions (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 5 1785).Sure filtAns fun y =>
        ∃ l, y = .inl l ∧ (s ω, e ω) ∈ l ∧ l.length ≤ 81 := by
  haveI : NeZero 3329 := ⟨by decide⟩
  refine ⟨(mlkem512_3329_J5_prob_le_three_fiftieths draws).trans (by norm_num), ?_⟩
  intro ω hdec
  have hmin : ENNReal.ofReal (decodingRatio 5 * √1785) < extendedMinNormalizedDet (latA 1 (A ω)) := by
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hdec.1
    exact mul_le_mul_of_nonneg_right decodingRatio_5_lt.le (Real.sqrt_nonneg _)
  refine (solutions_list (a := 8) (q := 3329) (ω := 1) (ωsq := 1) (ϱ := √1785) (J := 5) (R := 1785)
    one_ne_zero (by simp) (by positivity) (by simp) (by decide) hmin).mono ?_
  rintro _ ⟨l, rfl, hlist, hlen⟩
  refine ⟨l, rfl, ?_, ?_⟩
  · exact (hlist.mem (s ω, e ω)).2 ⟨rfl, hdec.2⟩
  · have h1lt : 1 < decodingRatio 5 := one_lt_vJ (by decide)
    have hbase : 1 + 2 / decodingRatio 5 ≤ 3 := by linarith [div_le_self two_pos.le h1lt.le]
    have h81 : (l.length : ℝ) ≤ (81 : ℕ) := by
      calc (l.length : ℝ) ≤ (1 + 2 / decodingRatio 5) ^ (5 - 1) := hlen
        _ ≤ (3 : ℝ) ^ (5 - 1) := pow_le_pow_left₀ (by positivity) hbase _
        _ = (81 : ℕ) := by norm_num
    exact_mod_cast h81

/-- **ML-KEM-768 (`d = 3`, `n = 256`, `q = 3329`) at `J = 5` (`γ₀ = 1311/1000`, `R = 1775`)**:
bad-key fraction is strictly **`≤ 1 / 16`** (`< 0.04`), and on every good key `MLWE.solutions`
with **`J = 5`** returns a list of length **`≤ 81`** containing `(s ω, e ω)`! -/
theorem mlkem768_3329_J5_prob_le_three_fiftieths {Ω : Type} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω]
    {A : Ω → Matrix (Fin 3) (Fin 3) (NegacyclicMod (2 ^ 8) 3329)}
    {s : Ω → Fin 3 → Negacyclic ℤ (2 ^ 8)} {e : Ω → Fin 3 → Negacyclic ℤ (2 ^ 8)}
    (draws : Draws (unif Ω) (binomial 2) (binomial 2) A s e) :
    (unif Ω).real {ω | ¬Decodable 1 (1311 / 1000) (√1775) (A ω) (s ω) (e ω)} ≤ 3 / 50 := by
  haveI : NeZero 3329 := ⟨by decide⟩
  have hγR : (1311 / 1000 : ℝ) * √1775 ≤ Real.exp (-(43 / 1000 : ℝ)) * √3329 := by
    have hexp : (9578 / 10000 : ℝ) ≤ Real.exp (-(43 / 1000 : ℝ)) := by
      have h1 := exp_le_cubic (x := 43 / 1000) (by norm_num) (by norm_num)
      have h2 : (1 : ℝ) / (1 + 43 / 1000 + (43 / 1000) ^ 2 / 2 + (43 / 1000) ^ 3 / 4) ≤ Real.exp (-(43 / 1000 : ℝ)) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) h1
      linarith [show (9578 / 10000 : ℝ) ≤ 1 / (1 + 43 / 1000 + (43 / 1000) ^ 2 / 2 + (43 / 1000) ^ 3 / 4) by norm_num]
    have hsq : ((1311 / 1000 : ℝ) * √1775) ^ 2 ≤ ((9578 / 10000 : ℝ) * √3329) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    exact (le_of_sq_le_sq hsq (by positivity)).trans
      (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
  have hM : ∫ x, Real.exp ((1 / 20 : ℝ) * (x : ℝ) ^ 2) ∂binomial 2 ≤ (1054 / 1000 : ℝ) := by
    rw [mgf_binomial_2]
    have h1 := exp_le_cubic (x := 1 / 20) (by norm_num) (by norm_num)
    have h4 := exp_le_cubic (x := 4 * (1 / 20)) (by norm_num) (by norm_num)
    linarith
  have hprob := prob_not_decodable_3329_smallJ (d := 3) (η := 2) (J := 5) (Or.inr (Or.inl rfl)) (by decide)
    (γ₀ := 1311 / 1000) (η_lat := 43 / 1000) (R := 1775) (lam := 1 / 20) (M := 1054 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hγR hM draws
  have hT1 : 12 * (3 / 2 : ℝ) ^ (3 + 3) * Real.log (2 * (3329 : ℝ)) * Real.exp (-(43 / 1000 : ℝ) * 256) ≤
      3 / 100 := by
    have hlog : Real.log (2 * (3329 : ℝ)) ≤ 9 := log_6658_lt_9.le
    have hexp : Real.exp (-(43 / 1000 : ℝ) * 256) ≤ (1000 / 2718 : ℝ) ^ 11 :=
      (Real.exp_le_exp.2 (by norm_num)).trans (exp_neg_nat_le 11)
    have hbase : 12 * (3 / 2 : ℝ) ^ (3 + 3) * 9 * (1000 / 2718 : ℝ) ^ 11 ≤ 3 / 100 := by
      have h5 : (1000 / 2718 : ℝ) ^ 5 ≤ 68 / 10000 := by norm_num
      have h11 : (1000 / 2718 : ℝ) ^ 11 ≤ (68 / 10000 : ℝ) ^ 2 * (1000 / 2718 : ℝ) := by
        rw [show (11 : ℕ) = 5 * 2 + 1 by decide, pow_succ, pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h5 2) (by positivity)
      have hc : 12 * (3 / 2 : ℝ) ^ (3 + 3) * 9 ≤ 1235 := by norm_num
      nlinarith [sq_nonneg (68 / 10000 : ℝ)]
    have h1 : 12 * (3 / 2 : ℝ) ^ (3 + 3) * Real.log (2 * (3329 : ℝ)) ≤ 12 * (3 / 2 : ℝ) ^ (3 + 3) * 9 :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    exact (mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)).trans hbase
  have hT2 : (1054 / 1000 : ℝ) ^ ((3 + 3) * 256) * Real.exp (-(1 / 20 : ℝ) * 1775) ≤ 3 / 100 := by
    have h4 : (1054 / 1000 : ℝ) ^ 4 ≤ 1235 / 1000 := by norm_num
    have h24 : (1054 / 1000 : ℝ) ^ 24 ≤ 355 / 100 := by
      rw [show (24 : ℕ) = 4 * 6 by decide, pow_mul]
      calc ((1054 / 1000 : ℝ) ^ 4) ^ 6 ≤ (1235 / 1000 : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) h4 6
        _ ≤ 355 / 100 := by norm_num
    have hpow1 : (1054 / 1000 : ℝ) ^ ((3 + 3) * 256) ≤ (355 / 100 : ℝ) ^ 64 := by
      rw [show (3 + 3) * 256 = 24 * 64 by decide, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) h24 64
    have hexp : Real.exp (-(1 / 20 : ℝ) * 1775) ≤ (1 / (384 / 100 : ℝ)) ^ 64 := by
      have h1 : Real.exp (-(1 / 20 : ℝ) * 1775) ≤ Real.exp (-(64 : ℕ) * (138 / 100 : ℝ)) :=
        Real.exp_le_exp.2 (by norm_num)
      have h2 : Real.exp (-(64 : ℕ) * (138 / 100 : ℝ)) = (Real.exp (-(138 / 100 : ℝ))) ^ 64 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h3 : (384 / 100 : ℝ) ≤ Real.exp (138 / 100 : ℝ) := by
        have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hstep : Real.exp (138 / 100 : ℝ) = Real.exp 1 * Real.exp (38 / 100 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        have hsq : (1 + (38 / 200 : ℝ)) ^ 2 ≤ Real.exp (38 / 100 : ℝ) := by
          calc (1 + (38 / 200 : ℝ)) ^ 2 ≤ Real.exp (38 / 200 : ℝ) ^ 2 :=
                pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (38 / 200 : ℝ)]) 2
            _ = Real.exp (38 / 100 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
        rw [hstep]
        exact (by norm_num : (384 / 100 : ℝ) ≤ (2718 / 1000 : ℝ) * (1 + 38 / 200 : ℝ) ^ 2).trans
          (mul_le_mul he1 hsq (by positivity) (Real.exp_pos _).le)
      calc Real.exp (-(1 / 20 : ℝ) * 1775)
          ≤ Real.exp (-(64 : ℕ) * (138 / 100 : ℝ)) := h1
        _ = (Real.exp (-(138 / 100 : ℝ))) ^ 64 := h2
        _ ≤ (1 / (384 / 100 : ℝ)) ^ 64 :=
            pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_le_of_mul (by norm_num) h3) 64
    have hprod : (355 / 100 : ℝ) ^ 64 * (1 / (384 / 100 : ℝ)) ^ 64 ≤ 3 / 100 := by
      rw [← mul_pow, show (355 / 100 : ℝ) * (1 / (384 / 100 : ℝ)) = 355 / 384 by norm_num,
        show (64 : ℕ) = 4 * 16 by decide, pow_mul]
      have h4' : (355 / 384 : ℝ) ^ 4 ≤ 74 / 100 := by norm_num
      have h16' : (74 / 100 : ℝ) ^ 16 ≤ 3 / 100 := by
        rw [show (16 : ℕ) = 4 * 4 by decide, pow_mul]
        have h4'' : (74 / 100 : ℝ) ^ 4 ≤ 3 / 10 := by norm_num
        calc ((74 / 100 : ℝ) ^ 4) ^ 4 ≤ (3 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h4'' 4
          _ ≤ 3 / 100 := by norm_num
      exact (pow_le_pow_left₀ (by positivity) h4' 16).trans h16'
    exact (mul_le_mul hpow1 hexp (Real.exp_pos _).le (by positivity)).trans hprod
  exact hprob.trans ((add_le_add hT1 hT2).trans (by norm_num))

theorem mlkem768_3329_J5_decodable {Ω : Type} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω]
    {A : Ω → Matrix (Fin 3) (Fin 3) (NegacyclicMod (2 ^ 8) 3329)}
    {s : Ω → Fin 3 → Negacyclic ℤ (2 ^ 8)} {e : Ω → Fin 3 → Negacyclic ℤ (2 ^ 8)}
    (draws : Draws (unif Ω) (binomial 2) (binomial 2) A s e) :
    (unif Ω).real {ω | ¬Decodable 1 (1311 / 1000) (√1775) (A ω) (s ω) (e ω)} ≤ 1 / 16 ∧
    ∀ ω, Decodable 1 (1311 / 1000) (√1775) (A ω) (s ω) (e ω) →
      (solutions (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 5 1775).Sure filtAns fun y =>
        ∃ l, y = .inl l ∧ (s ω, e ω) ∈ l ∧ l.length ≤ 81 := by
  haveI : NeZero 3329 := ⟨by decide⟩
  refine ⟨(mlkem768_3329_J5_prob_le_three_fiftieths draws).trans (by norm_num), ?_⟩
  intro ω hdec
  have hmin : ENNReal.ofReal (decodingRatio 5 * √1775) < extendedMinNormalizedDet (latA 1 (A ω)) := by
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hdec.1
    exact mul_le_mul_of_nonneg_right decodingRatio_5_lt.le (Real.sqrt_nonneg _)
  refine (solutions_list (a := 8) (q := 3329) (ω := 1) (ωsq := 1) (ϱ := √1775) (J := 5) (R := 1775)
    one_ne_zero (by simp) (by positivity) (by simp) (by decide) hmin).mono ?_
  rintro _ ⟨l, rfl, hlist, hlen⟩
  refine ⟨l, rfl, ?_, ?_⟩
  · exact (hlist.mem (s ω, e ω)).2 ⟨rfl, hdec.2⟩
  · have h1lt : 1 < decodingRatio 5 := one_lt_vJ (by decide)
    have hbase : 1 + 2 / decodingRatio 5 ≤ 3 := by linarith [div_le_self two_pos.le h1lt.le]
    have h81 : (l.length : ℝ) ≤ (81 : ℕ) := by
      calc (l.length : ℝ) ≤ (1 + 2 / decodingRatio 5) ^ (5 - 1) := hlen
        _ ≤ (3 : ℝ) ^ (5 - 1) := pow_le_pow_left₀ (by positivity) hbase _
        _ = (81 : ℕ) := by norm_num
    exact_mod_cast h81

/-- **ML-KEM-1024 (`d = 4`, `n = 256`, `q = 3329`) at `J = 11` (`γ₀ = 1170/1000`, `R = 2215`)**:
bad-key fraction is strictly **`≤ 1 / 16`**, and on every good key `MLWE.solutions`
with **`J = 11`** returns a list of length **`≤ 59049`** (`3^10`, down from `3^50 ≈ 2^79`!)
containing `(s ω, e ω)`! -/
theorem mlkem1024_3329_J11_prob_le_three_fiftieths {Ω : Type} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω]
    {A : Ω → Matrix (Fin 4) (Fin 4) (NegacyclicMod (2 ^ 8) 3329)}
    {s : Ω → Fin 4 → Negacyclic ℤ (2 ^ 8)} {e : Ω → Fin 4 → Negacyclic ℤ (2 ^ 8)}
    (draws : Draws (unif Ω) (binomial 2) (binomial 2) A s e) :
    (unif Ω).real {ω | ¬Decodable 1 (1170 / 1000) (√2215) (A ω) (s ω) (e ω)} ≤ 3 / 50 := by
  haveI : NeZero 3329 := ⟨by decide⟩
  have hγR : (1170 / 1000 : ℝ) * √2215 ≤ Real.exp (-(46 / 1000 : ℝ)) * √3329 := by
    have hexp : (9550 / 10000 : ℝ) ≤ Real.exp (-(46 / 1000 : ℝ)) := by
      have h1 := exp_le_cubic (x := 46 / 1000) (by norm_num) (by norm_num)
      have h2 : (1 : ℝ) / (1 + 46 / 1000 + (46 / 1000) ^ 2 / 2 + (46 / 1000) ^ 3 / 4) ≤ Real.exp (-(46 / 1000 : ℝ)) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) h1
      linarith [show (9550 / 10000 : ℝ) ≤ 1 / (1 + 46 / 1000 + (46 / 1000) ^ 2 / 2 + (46 / 1000) ^ 3 / 4) by norm_num]
    have hsq : ((1170 / 1000 : ℝ) * √2215) ^ 2 ≤ ((9550 / 10000 : ℝ) * √3329) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    exact (le_of_sq_le_sq hsq (by positivity)).trans
      (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
  have hM : ∫ x, Real.exp ((1 / 20 : ℝ) * (x : ℝ) ^ 2) ∂binomial 2 ≤ (10535 / 10000 : ℝ) := by
    rw [mgf_binomial_2]
    have h1 := exp_le_cubic (x := 1 / 20) (by norm_num) (by norm_num)
    have h4 := exp_le_cubic (x := 4 * (1 / 20)) (by norm_num) (by norm_num)
    linarith
  have hprob := prob_not_decodable_3329_smallJ (d := 4) (η := 2) (J := 11) (Or.inr (Or.inr rfl)) (by decide)
    (γ₀ := 1170 / 1000) (η_lat := 46 / 1000) (R := 2215) (lam := 1 / 20) (M := 10535 / 10000)
    (by norm_num) (by norm_num) (by norm_num) hγR hM draws
  have hT1 : 12 * (3 / 2 : ℝ) ^ (4 + 4) * Real.log (2 * (3329 : ℝ)) * Real.exp (-(46 / 1000 : ℝ) * 256) ≤
      3 / 100 := by
    have hlog : Real.log (2 * (3329 : ℝ)) ≤ 9 := log_6658_lt_9.le
    have hexp : Real.exp (-(46 / 1000 : ℝ) * 256) ≤ (1000 / 2718 : ℝ) ^ 11 * (1 / (1 + 77 / 100 : ℝ)) := by
      have hsplit : -(46 / 1000 : ℝ) * 256 ≤ -((11 : ℕ) : ℝ) + -(77 / 100 : ℝ) := by norm_num
      have h1 := (Real.exp_le_exp.2 hsplit).trans_eq (Real.exp_add _ _)
      have h2 := exp_neg_nat_le 11
      have h3 : Real.exp (-(77 / 100 : ℝ)) ≤ 1 / (1 + 77 / 100 : ℝ) :=
        exp_neg_le_of_mul (by norm_num) (by linarith [Real.add_one_le_exp (77 / 100 : ℝ)])
      exact h1.trans (mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity))
    have hbase : 12 * (3 / 2 : ℝ) ^ (4 + 4) * 9 * ((1000 / 2718 : ℝ) ^ 11 * (1 / (1 + 77 / 100 : ℝ))) ≤ 3 / 100 := by
      have h5 : (1000 / 2718 : ℝ) ^ 5 ≤ 68 / 10000 := by norm_num
      have h11 : (1000 / 2718 : ℝ) ^ 11 ≤ (68 / 10000 : ℝ) ^ 2 * (1000 / 2718 : ℝ) := by
        rw [show (11 : ℕ) = 5 * 2 + 1 by decide, pow_succ, pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h5 2) (by positivity)
      have hc : 12 * (3 / 2 : ℝ) ^ (4 + 4) * 9 ≤ 2770 := by norm_num
      have hprod1 : (1000 / 2718 : ℝ) ^ 11 * (1 / (1 + 77 / 100 : ℝ)) ≤
          ((68 / 10000 : ℝ) ^ 2 * (1000 / 2718 : ℝ)) * (1 / (1 + 77 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_right h11 (by positivity)
      nlinarith [show 2770 * (((68 / 10000 : ℝ) ^ 2 * (1000 / 2718 : ℝ)) * (1 / (1 + 77 / 100 : ℝ))) ≤ 3 / 100 by norm_num]
    have h1 : 12 * (3 / 2 : ℝ) ^ (4 + 4) * Real.log (2 * (3329 : ℝ)) ≤ 12 * (3 / 2 : ℝ) ^ (4 + 4) * 9 :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    exact (mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)).trans hbase
  have hT2 : (10535 / 10000 : ℝ) ^ ((4 + 4) * 256) * Real.exp (-(1 / 20 : ℝ) * 2215) ≤ 3 / 100 := by
    have h4 : (10535 / 10000 : ℝ) ^ 4 ≤ 1232 / 1000 := by norm_num
    have h32 : (10535 / 10000 : ℝ) ^ 32 ≤ 531 / 100 := by
      rw [show (32 : ℕ) = 4 * 8 by decide, pow_mul]
      have h8 : (1232 / 1000 : ℝ) ^ 8 ≤ 531 / 100 := by
        rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul]
        have h4' : (1232 / 1000 : ℝ) ^ 4 ≤ 2304 / 1000 := by norm_num
        calc ((1232 / 1000 : ℝ) ^ 4) ^ 2 ≤ (2304 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h4' 2
          _ ≤ 531 / 100 := by norm_num
      exact (pow_le_pow_left₀ (by positivity) h4 8).trans h8
    have hpow1 : (10535 / 10000 : ℝ) ^ ((4 + 4) * 256) ≤ (531 / 100 : ℝ) ^ 64 := by
      rw [show (4 + 4) * 256 = 32 * 64 by decide, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) h32 64
    have hexp : Real.exp (-(1 / 20 : ℝ) * 2215) ≤ (1 / (562 / 100 : ℝ)) ^ 64 := by
      have h1 : Real.exp (-(1 / 20 : ℝ) * 2215) ≤ Real.exp (-(64 : ℕ) * (173 / 100 : ℝ)) :=
        Real.exp_le_exp.2 (by norm_num)
      have h2 : Real.exp (-(64 : ℕ) * (173 / 100 : ℝ)) = (Real.exp (-(173 / 100 : ℝ))) ^ 64 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h3 : (562 / 100 : ℝ) ≤ Real.exp (173 / 100 : ℝ) := by
        have he1 : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hstep : Real.exp (173 / 100 : ℝ) = Real.exp 1 * Real.exp (73 / 100 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        -- `Real.exp x ≥ 1 + x + x^2/2` via `Real.sum_le_exp_of_nonneg` (n = 5)
        have h73 : (2073 / 1000 : ℝ) ≤ Real.exp (73 / 100 : ℝ) := by
          have hsum := Real.sum_le_exp_of_nonneg (x := (73 / 100 : ℝ)) (by norm_num) 5
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hsum
          norm_num [Nat.factorial] at hsum
          linarith
        rw [hstep]
        exact (by norm_num : (562 / 100 : ℝ) ≤ (27182 / 10000 : ℝ) * (2073 / 1000 : ℝ)).trans
          (mul_le_mul he1 h73 (by positivity) (Real.exp_pos _).le)
      calc Real.exp (-(1 / 20 : ℝ) * 2215)
          ≤ Real.exp (-(64 : ℕ) * (173 / 100 : ℝ)) := h1
        _ = (Real.exp (-(173 / 100 : ℝ))) ^ 64 := h2
        _ ≤ (1 / (562 / 100 : ℝ)) ^ 64 :=
            pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_le_of_mul (by norm_num) h3) 64
    have hprod : (531 / 100 : ℝ) ^ 64 * (1 / (562 / 100 : ℝ)) ^ 64 ≤ 3 / 100 := by
      rw [← mul_pow, show (531 / 100 : ℝ) * (1 / (562 / 100 : ℝ)) = 531 / 562 by norm_num,
        show (64 : ℕ) = 4 * 16 by decide, pow_mul]
      have h4' : (531 / 562 : ℝ) ^ 4 ≤ 8 / 10 := by norm_num
      have h16' : (8 / 10 : ℝ) ^ 16 ≤ 3 / 100 := by
        rw [show (16 : ℕ) = 4 * 4 by decide, pow_mul]
        have h4'' : (8 / 10 : ℝ) ^ 4 ≤ 41 / 100 := by norm_num
        calc ((8 / 10 : ℝ) ^ 4) ^ 4 ≤ (41 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h4'' 4
          _ ≤ 3 / 100 := by norm_num
      exact (pow_le_pow_left₀ (by positivity) h4' 16).trans h16'
    exact (mul_le_mul hpow1 hexp (Real.exp_pos _).le (by positivity)).trans hprod
  exact hprob.trans ((add_le_add hT1 hT2).trans (by norm_num))

theorem mlkem1024_3329_J11_decodable {Ω : Type} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω]
    {A : Ω → Matrix (Fin 4) (Fin 4) (NegacyclicMod (2 ^ 8) 3329)}
    {s : Ω → Fin 4 → Negacyclic ℤ (2 ^ 8)} {e : Ω → Fin 4 → Negacyclic ℤ (2 ^ 8)}
    (draws : Draws (unif Ω) (binomial 2) (binomial 2) A s e) :
    (unif Ω).real {ω | ¬Decodable 1 (1170 / 1000) (√2215) (A ω) (s ω) (e ω)} ≤ 1 / 16 ∧
    ∀ ω, Decodable 1 (1170 / 1000) (√2215) (A ω) (s ω) (e ω) →
      (solutions (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 11 2215).Sure filtAns fun y =>
        ∃ l, y = .inl l ∧ (s ω, e ω) ∈ l ∧ l.length ≤ 59049 := by
  haveI : NeZero 3329 := ⟨by decide⟩
  refine ⟨(mlkem1024_3329_J11_prob_le_three_fiftieths draws).trans (by norm_num), ?_⟩
  intro ω hdec
  have hmin : ENNReal.ofReal (decodingRatio 11 * √2215) < extendedMinNormalizedDet (latA 1 (A ω)) := by
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hdec.1
    exact mul_le_mul_of_nonneg_right decodingRatio_11_lt.le (Real.sqrt_nonneg _)
  refine (solutions_list (a := 8) (q := 3329) (ω := 1) (ωsq := 1) (ϱ := √2215) (J := 11) (R := 2215)
    one_ne_zero (by simp) (by positivity) (by simp) (by decide) hmin).mono ?_
  rintro _ ⟨l, rfl, hlist, hlen⟩
  refine ⟨l, rfl, ?_, ?_⟩
  · exact (hlist.mem (s ω, e ω)).2 ⟨rfl, hdec.2⟩
  · have h1lt : 1 < decodingRatio 11 := one_lt_vJ (by decide)
    have hbase : 1 + 2 / decodingRatio 11 ≤ 3 := by linarith [div_le_self two_pos.le h1lt.le]
    have h59 : (l.length : ℝ) ≤ (59049 : ℕ) := by
      calc (l.length : ℝ) ≤ (1 + 2 / decodingRatio 11) ^ (11 - 1) := hlen
        _ ≤ (3 : ℝ) ^ (11 - 1) := pow_le_pow_left₀ (by positivity) hbase _
        _ = (59049 : ℕ) := by norm_num
    exact_mod_cast h59

end QL.MLKEMn256
