/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.QuantumBacktrack.NegacyclicRank
public import QL.MLKEMn256.LRR26SharpenedMLKEM
public import QL.MLKEMn256.MLKEMDecodableFraction
import Mathlib.Probability.Independence.Integration

/-!
# `CBD_3` Rational Chernoff Typicality & 3-Level Representation Bounds for ML-KEM-512

Provides all purely combinatorial and `CBD_3` probabilistic ingredients needed for the
unconditional `< 2^500` 3-level Representation-MitM key-recovery theorem on ML-KEM-512:

1. **Rational-Base `CBD_3` Chernoff Bounds** (ZERO `Real.exp`, pure `norm_num`!):
   For any `KEM.Draws (unif Ω) (KEM.binomial 3) (KEM.binomial 3) A s e`, proves
   `prob_not_typicalKeySE_le`: outside probability `≤ 1 / 64`, the secret `(s, e)` satisfies
   `TypicalKeySE s e`:
   - Both disjoint 274-coordinate core halves `H_0 = (s_0, e_0|_{[0..17]})` and
     `H_1 = (s_1, e_1|_{[0..17]})` satisfy `TypicalHalf274`:
     `c0 ≥ 59`, `c1 ≥ 100`, `c2 ≤ 76`, `c3 ≤ 22`, `L1 ≤ 305`.
   - The 32-coordinate mid-error block `E_mid = (e_0|_{[18..33]}, e_1|_{[18..33]})` satisfies
     `TypicalEMid32`: `L1 ≤ 46`, `c3 ≤ 6`, `c1 ≥ 6`.
   - The 148-coordinate root-error block `E_root = (e_0|_{[34..107]}, e_1|_{[34..107]})` has
     `L1 ≤ 186`.
   - The full 1024-coordinate secret has squared Euclidean norm `ballSq512 (s, e) ≤ 1785`.

2. **Exact Leaf Sets & Cardinality Bounds**:
   - `leaf274 = {u ∈ {-1, 0, 1}^{274} : wt(u) ≤ 123}` satisfies `leaf274.card ≤ 2 ^ 392`.
   - `eLeaf32 = {u ∈ {-1, 0, 1}^{32} : wt(u) ≤ 12}` satisfies `eLeaf32.card = 1272699698817`.

3. **Explicit 3-Level Representation Sets & Pure-Integer Lower Bounds**:
   - `rootReps274 x`: splits a 274-coord vector `x` as `wL + wR` in `[-2, 2]^{274}` with
     balanced counts.
   - `midReps274 w`: splits `w` as `u1 + u2` with `u1, u2 ∈ leaf274`, and proves
     `(midReps274 w).card ≥ 3329 ^ 18` for every `w` arising from `rootReps274 x` of a
     `TypicalHalf274 x` (hence product across `H_0, H_1` is `≥ 3329 ^ 36`).
   - `rootRepsEMid32 e`: splits `e : Fin 32 → ℤ` as `eL + eR` in `[-2, 2]^{32}` with
     `l1Norm eL, l1Norm eR ≤ 24` (each deterministically split as `e1 + e2` with `e1, e2 ∈ eLeaf32`
     by `exists_eLeaf32_split`).
   - **`card_combined_rootReps_ge`**: for every `TypicalKeySE s e`,
     `64 * ((rootReps274 (vecHalf0 s e)).card * (rootReps274 (vecHalf1 s e)).card *
       (rootRepsEMid32 (vecEMid e)).card) ≥ 3329 ^ 68`.
-/

public section

namespace QL.MLKEMn256.QuantumBacktrack

open scoped BigOperators
open MeasureTheory ProbabilityTheory QL.Minimal QL.P01 QL.MLWE QL.KEM

/-! ### Part 1: Generic Rational-Base `CBD_3` Chernoff Bounds -/

/-- Closed-form MGF of any even function `g (z.natAbs)` under `KEM.binomial 3`. -/
lemma integral_binomial3_natAbs (g : ℕ → ℝ) :
    ∫ z : ℤ, g z.natAbs ∂(KEM.binomial 3) =
      (20 * g 0 + 30 * g 1 + 12 * g 2 + 2 * g 3) / 64 := by
  rw [KEM.binomial, integral_map .of_discrete .of_discrete]
  have hunif_int : ∀ h : (Fin 3 → Bool) × (Fin 3 → Bool) → ℝ,
      ∫ x, h x ∂(ProbabilityTheory.uniformOn Set.univ) = (∑ x, h x) / 64 := by
    intro h
    rw [MeasureTheory.integral_fintype (Integrable.of_finite)]
    have hpmf : ∀ x : (Fin 3 → Bool) × (Fin 3 → Bool),
        (ProbabilityTheory.uniformOn (Set.univ : Set ((Fin 3 → Bool) × (Fin 3 → Bool)))).real {x} =
          (1 / 64 : ℝ) := by
      intro x
      simp [ProbabilityTheory.uniformOn, Measure.real, ProbabilityTheory.cond_apply,
        Measure.count_apply_finite, Set.finite_univ]
    simp_rw [hpmf, smul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hunif_int]
  congr 1
  let onesSub (x : (Fin 3 → Bool) × (Fin 3 → Bool)) : ℤ :=
    ∑ j : Fin 3, (x.1 j).toInt - ∑ j : Fin 3, (x.2 j).toInt
  let f (x : (Fin 3 → Bool) × (Fin 3 → Bool)) : ℕ := (onesSub x).natAbs
  have hf_le : ∀ x : (Fin 3 → Bool) × (Fin 3 → Bool), f x ≤ 3 := by decide
  have hc0 : (Finset.univ.filter (fun x : (Fin 3 → Bool) × (Fin 3 → Bool) => f x = 0)).card = 20 := by decide
  have hc1 : (Finset.univ.filter (fun x : (Fin 3 → Bool) × (Fin 3 → Bool) => f x = 1)).card = 30 := by decide
  have hc2 : (Finset.univ.filter (fun x : (Fin 3 → Bool) × (Fin 3 → Bool) => f x = 2)).card = 12 := by decide
  have hc3 : (Finset.univ.filter (fun x : (Fin 3 → Bool) × (Fin 3 → Bool) => f x = 3)).card = 2 := by decide
  have h1 : ∀ x : (Fin 3 → Bool) × (Fin 3 → Bool),
      g (f x) = (if f x = 0 then g 0 else 0) + (if f x = 1 then g 1 else 0) +
        (if f x = 2 then g 2 else 0) + (if f x = 3 then g 3 else 0) := by
    intro x
    have hle := hf_le x
    interval_cases h : f x <;> simp
  change ∑ x : (Fin 3 → Bool) × (Fin 3 → Bool), g (f x) = _
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, hc0, hc1, hc2, hc3]
  norm_num

/-- Product expectation of i.i.d. `CBD_3` nonnegative functions over any coordinate subset `S`. -/
lemma integral_prod_cbd3_subset {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω]
    {A : Ω → Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)}
    {s e : Ω → Fin 2 → Negacyclic ℤ (2 ^ 8)}
    (draws : KEM.Draws (unif Ω) (KEM.binomial 3) (KEM.binomial 3) A s e)
    (S : Finset ((Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)))
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∫ ω, ∏ p ∈ S, g (MLWE.coef (s ω) (e ω) p).natAbs ∂(unif Ω) =
      ((20 * g 0 + 30 * g 1 + 12 * g 2 + 2 * g 3) / 64) ^ S.card := by
  let X (p : (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)) (ω : Ω) : ℝ := g (MLWE.coef (s ω) (e ω) p).natAbs
  have hX_nn : ∀ p ω, 0 ≤ X p ω := fun p ω => hg _
  have hindX : ProbabilityTheory.iIndepFun (fun p ω => ENNReal.ofReal (X p ω)) (unif Ω) :=
    draws.indep.comp (fun _ z => ENNReal.ofReal (g z.natAbs)) (fun _ => .of_discrete)
  have hfac : ∫ ω, ∏ p ∈ S, X p ω ∂(unif Ω) = ∏ p ∈ S, ∫ ω, X p ω ∂(unif Ω) := by
    have h1 := ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun
      S (fun p ω => ENNReal.ofReal (X p ω)) hindX (fun _ => .of_discrete)
    have hprod_ofReal : ∀ ω, ENNReal.ofReal (∏ p ∈ S, X p ω) = ∏ p ∈ S, ENNReal.ofReal (X p ω) :=
      fun ω => ENNReal.ofReal_prod_of_nonneg (fun p _ => hX_nn p ω)
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun p _ => hX_nn p ω) .of_discrete]
    simp_rw [hprod_ofReal, h1, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => hX_nn p ω) .of_discrete]
  rw [show (∫ ω, ∏ p ∈ S, g (MLWE.coef (s ω) (e ω) p).natAbs ∂(unif Ω)) =
      ∫ ω, ∏ p ∈ S, X p ω ∂(unif Ω) from rfl, hfac]
  have hsingle : ∀ p ∈ S, ∫ ω, X p ω ∂(unif Ω) =
      (20 * g 0 + 30 * g 1 + 12 * g 2 + 2 * g 3) / 64 := by
    intro p _
    have hlaw : ProbabilityTheory.HasLaw (fun ω => MLWE.coef (s ω) (e ω) p) (KEM.binomial 3) (unif Ω) := by
      rcases p with ⟨i | i, j⟩
      · simpa [MLWE.coef] using draws.lawS i j
      · simpa [MLWE.coef] using draws.lawE i j
    rw [show (∫ ω, X p ω ∂(unif Ω)) = ∫ z : ℤ, g z.natAbs ∂(KEM.binomial 3) from
      hlaw.integral_comp (f := fun z : ℤ => g z.natAbs) .of_discrete]
    exact integral_binomial3_natAbs g
  rw [Finset.prod_congr rfl hsingle, Finset.prod_const]

/-- Upper-tail rational Chernoff bound on `∑ p ∈ S, f (coef p ω).natAbs ≥ T` (with `r ≥ 1`). -/
lemma prob_cbd3_sum_ge_le {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω]
    {A : Ω → Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)}
    {s e : Ω → Fin 2 → Negacyclic ℤ (2 ^ 8)}
    (draws : KEM.Draws (unif Ω) (KEM.binomial 3) (KEM.binomial 3) A s e)
    (S : Finset ((Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)))
    (f : ℕ → ℕ) (T : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    (unif Ω).real {ω | T ≤ ∑ p ∈ S, f (MLWE.coef (s ω) (e ω) p).natAbs} ≤
      ((20 * r ^ f 0 + 30 * r ^ f 1 + 12 * r ^ f 2 + 2 * r ^ f 3) / 64) ^ S.card / r ^ T := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hrT : 0 < r ^ T := pow_pos hr0 T
  let Y (ω : Ω) : ℝ := (∏ p ∈ S, r ^ f (MLWE.coef (s ω) (e ω) p).natAbs) / r ^ T
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω => div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) hrT.le
  have hge1 : ∀ ω ∈ {ω | T ≤ ∑ p ∈ S, f (MLWE.coef (s ω) (e ω) p).natAbs}, (1 : ℝ) ≤ Y ω := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    dsimp [Y]
    rw [Finset.prod_pow_eq_pow_sum, one_le_div hrT]
    exact pow_le_pow_right₀ hr hω
  have hint : Integrable Y (unif Ω) := .of_finite
  calc (unif Ω).real {ω | T ≤ ∑ p ∈ S, f (MLWE.coef (s ω) (e ω) p).natAbs}
      = ∫ _ in {ω | T ≤ ∑ p ∈ S, f (MLWE.coef (s ω) (e ω) p).natAbs}, (1 : ℝ) ∂(unif Ω) := by
          simp [Measure.real]
    _ ≤ ∫ ω in {ω | T ≤ ∑ p ∈ S, f (MLWE.coef (s ω) (e ω) p).natAbs}, Y ω ∂(unif Ω) :=
          setIntegral_mono_on integrableOn_const hint.integrableOn .of_discrete hge1
    _ ≤ ∫ ω, Y ω ∂(unif Ω) :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall hY_nn)
    _ = (∫ ω, ∏ p ∈ S, r ^ f (MLWE.coef (s ω) (e ω) p).natAbs ∂(unif Ω)) / r ^ T :=
          integral_div _ _
    _ = ((20 * r ^ f 0 + 30 * r ^ f 1 + 12 * r ^ f 2 + 2 * r ^ f 3) / 64) ^ S.card / r ^ T := by
          rw [integral_prod_cbd3_subset draws S (fun k => r ^ f k) (fun _ => by positivity)]

/-- Lower-tail rational Chernoff bound on `∑ p ∈ S, f (coef p ω).natAbs ≤ T` (with `r ≥ 1`). -/
lemma prob_cbd3_sum_le_le {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω]
    {A : Ω → Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)}
    {s e : Ω → Fin 2 → Negacyclic ℤ (2 ^ 8)}
    (draws : KEM.Draws (unif Ω) (KEM.binomial 3) (KEM.binomial 3) A s e)
    (S : Finset ((Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)))
    (f : ℕ → ℕ) (T : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    (unif Ω).real {ω | ∑ p ∈ S, f (MLWE.coef (s ω) (e ω) p).natAbs ≤ T} ≤
      ((20 * (r⁻¹) ^ f 0 + 30 * (r⁻¹) ^ f 1 + 12 * (r⁻¹) ^ f 2 + 2 * (r⁻¹) ^ f 3) / 64) ^ S.card *
        r ^ T := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let Y (ω : Ω) : ℝ := (∏ p ∈ S, (r⁻¹) ^ f (MLWE.coef (s ω) (e ω) p).natAbs) * r ^ T
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  have hge1 : ∀ ω ∈ {ω | ∑ p ∈ S, f (MLWE.coef (s ω) (e ω) p).natAbs ≤ T}, (1 : ℝ) ≤ Y ω := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    dsimp [Y]
    rw [Finset.prod_pow_eq_pow_sum, inv_pow, inv_mul_eq_div, one_le_div (pow_pos hr0 _)]
    exact pow_le_pow_right₀ hr hω
  have hint : Integrable Y (unif Ω) := .of_finite
  calc (unif Ω).real {ω | ∑ p ∈ S, f (MLWE.coef (s ω) (e ω) p).natAbs ≤ T}
      = ∫ _ in {ω | ∑ p ∈ S, f (MLWE.coef (s ω) (e ω) p).natAbs ≤ T}, (1 : ℝ) ∂(unif Ω) := by
          simp [Measure.real]
    _ ≤ ∫ ω in {ω | ∑ p ∈ S, f (MLWE.coef (s ω) (e ω) p).natAbs ≤ T}, Y ω ∂(unif Ω) :=
          setIntegral_mono_on integrableOn_const hint.integrableOn .of_discrete hge1
    _ ≤ ∫ ω, Y ω ∂(unif Ω) :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall hY_nn)
    _ = (∫ ω, ∏ p ∈ S, (r⁻¹) ^ f (MLWE.coef (s ω) (e ω) p).natAbs ∂(unif Ω)) * r ^ T :=
          integral_mul_const _ _
    _ = ((20 * (r⁻¹) ^ f 0 + 30 * (r⁻¹) ^ f 1 + 12 * (r⁻¹) ^ f 2 + 2 * (r⁻¹) ^ f 3) / 64) ^ S.card *
          r ^ T := by
          rw [integral_prod_cbd3_subset draws S (fun k => (r⁻¹) ^ f k) (fun _ => by positivity)]

/-! ### Part 2: Coordinate Decomposition & `TypicalKeySE` -/

/-- Embedding of the 274 core coordinates of half `h ∈ Fin 2`: `s_h` (`256`) + `e_h|_{[0..17]}` (`18`). -/
@[expose] def halfIdx (h : Fin 2) : Fin 274 ↪ (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8) where
  toFun i :=
    if hi : i.val < 256 then (.inl h, ⟨i.val, hi⟩)
    else (.inr h, ⟨i.val - 256, by omega⟩)
  inj' := by
    intro a b hab
    by_cases ha : a.val < 256 <;> by_cases hb : b.val < 256
    · simp only [ha, hb, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq, true_and] at hab
      exact Fin.ext hab
    · simp [ha, hb] at hab
    · simp [ha, hb] at hab
    · simp only [ha, hb, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq, true_and] at hab
      exact Fin.ext (by omega)

/-- Embedding of the 32 mid-error coordinates: `e_0|_{[18..33]}` (`16`) + `e_1|_{[18..33]}` (`16`). -/
@[expose] def eMidIdx : Fin 32 ↪ (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8) where
  toFun i :=
    if hi : i.val < 16 then (.inr 0, ⟨18 + i.val, by omega⟩)
    else (.inr 1, ⟨18 + (i.val - 16), by omega⟩)
  inj' := by
    intro a b hab
    by_cases ha : a.val < 16 <;> by_cases hb : b.val < 16
    · simp only [ha, hb, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq, true_and] at hab
      exact Fin.ext (by omega)
    · simp [ha, hb] at hab
    · simp [ha, hb] at hab
    · simp only [ha, hb, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq, true_and] at hab
      exact Fin.ext (by omega)

/-- Embedding of the 148 root-error coordinates: `e_0|_{[34..107]}` (`74`) + `e_1|_{[34..107]}` (`74`). -/
@[expose] def eRootIdx : Fin 148 ↪ (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8) where
  toFun i :=
    if hi : i.val < 74 then (.inr 0, ⟨34 + i.val, by omega⟩)
    else (.inr 1, ⟨34 + (i.val - 74), by omega⟩)
  inj' := by
    intro a b hab
    by_cases ha : a.val < 74 <;> by_cases hb : b.val < 74
    · simp only [ha, hb, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq, true_and] at hab
      exact Fin.ext (by omega)
    · simp [ha, hb] at hab
    · simp [ha, hb] at hab
    · simp only [ha, hb, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq, true_and] at hab
      exact Fin.ext (by omega)

/-- Extract half `h ∈ Fin 2` (`274` coordinates) from `(s, e)`. -/
@[expose] noncomputable def vecHalf (h : Fin 2) (s e : Fin 2 → Negacyclic ℤ (2 ^ 8)) : Fin 274 → ℤ :=
  fun i => MLWE.coef s e (halfIdx h i)

/-- Extract the 32 mid-error coordinates from `(s, e)`. -/
@[expose] noncomputable def vecEMid (s e : Fin 2 → Negacyclic ℤ (2 ^ 8)) : Fin 32 → ℤ :=
  fun i => MLWE.coef s e (eMidIdx i)

/-- Extract the 148 root-error coordinates from `(s, e)`. -/
@[expose] noncomputable def vecERoot (s e : Fin 2 → Negacyclic ℤ (2 ^ 8)) : Fin 148 → ℤ :=
  fun i => MLWE.coef s e (eRootIdx i)

/-- `Finset.filter` partitioning `Fin m` by `(x i).natAbs = k`. -/
@[expose] def fiberAbs {m : ℕ} (x : Fin m → ℤ) (k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => (x i).natAbs = k

/-- Count of coordinates `i` with `|x i| = k`. -/
@[expose] def countAbs {m : ℕ} (x : Fin m → ℤ) (k : ℕ) : ℕ :=
  (fiberAbs x k).card

lemma card_fiberAbs {m : ℕ} (x : Fin m → ℤ) (k : ℕ) : (fiberAbs x k).card = countAbs x k := by
  rw [countAbs]

/-- `ℓ₁` norm of an integer vector. -/
@[expose] def l1Norm {m : ℕ} (x : Fin m → ℤ) : ℕ :=
  ∑ i : Fin m, (x i).natAbs

/-- Hamming weight (number of nonzero entries) of an integer vector. -/
@[expose] def hammingWt {m : ℕ} (x : Fin m → ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin m => x i ≠ 0).card

/-- Typicality predicate on a 274-coordinate `CBD_3` half (`H_0` or `H_1`). -/
@[expose] def TypicalHalf274 (x : Fin 274 → ℤ) : Prop :=
  (∀ i, (x i).natAbs ≤ 3) ∧
  59 ≤ countAbs x 0 ∧
  100 ≤ countAbs x 1 ∧
  countAbs x 2 ≤ 76 ∧
  countAbs x 3 ≤ 22 ∧
  l1Norm x ≤ 305

/-- Typicality predicate on the 32-coordinate mid-error block `E_mid`. -/
@[expose] def TypicalEMid32 (x : Fin 32 → ℤ) : Prop :=
  (∀ i, (x i).natAbs ≤ 3) ∧
  l1Norm x ≤ 46 ∧
  countAbs x 3 ≤ 6 ∧
  6 ≤ countAbs x 1

/-- Combined typicality + norm predicate on ML-KEM-512 secret `(s, e)`. -/
@[expose] def TypicalKeySE (s e : Fin 2 → Negacyclic ℤ (2 ^ 8)) : Prop :=
  TypicalHalf274 (vecHalf 0 s e) ∧
  TypicalHalf274 (vecHalf 1 s e) ∧
  TypicalEMid32 (vecEMid s e) ∧
  l1Norm (vecERoot s e) ≤ 186 ∧
  ballSq512 (s, e) ≤ 1785

private lemma countAbs_eq_sum_ite {m : ℕ} (x : Fin m → ℤ) (k : ℕ) :
    countAbs x k = ∑ i : Fin m, if (x i).natAbs = k then 1 else 0 := by
  simp [countAbs, fiberAbs]

private lemma sum_embed_eq {m : ℕ} (e : Fin m ↪ (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8))
    (g : (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8) → ℕ) :
    ∑ i : Fin m, g (e i) = ∑ p ∈ Finset.univ.map e, g p := by
  rw [Finset.sum_map]

private lemma card_map_embed {m : ℕ} (e : Fin m ↪ (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)) :
    (Finset.univ.map e).card = m := by
  simp

private lemma measureReal_union3_le {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {A B C : Set α} :
    μ.real (A ∪ B ∪ C) ≤ μ.real A + μ.real B + μ.real C := by
  have h1 := MeasureTheory.measureReal_union_le (μ := μ) (A ∪ B) C
  have h2 := MeasureTheory.measureReal_union_le (μ := μ) A B
  linarith

private lemma measureReal_union5_le {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {A B C D E : Set α} :
    μ.real (A ∪ B ∪ C ∪ D ∪ E) ≤ μ.real A + μ.real B + μ.real C + μ.real D + μ.real E := by
  have h1 := MeasureTheory.measureReal_union_le (μ := μ) (A ∪ B ∪ C ∪ D) E
  have h2 := MeasureTheory.measureReal_union_le (μ := μ) (A ∪ B ∪ C) D
  have h3 := measureReal_union3_le (μ := μ) (A := A) (B := B) (C := C)
  linarith

/-- Chunked rational power helper for `N = 16 * 17 + 2 = 274` (lower tail: `b^274 * r^T`). -/
private lemma chunk_le_274 {b r u target : ℝ} (q rem : ℕ) (hb : 0 ≤ b) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (heff : b ^ 16 * r ^ q ≤ u)
    (hfin : u ^ 17 * (b ^ 2 * r ^ rem) ≤ target) :
    b ^ 274 * r ^ (17 * q + rem) ≤ target := by
  have _ := hb; have _ := hu
  have h1 : (b ^ 16 * r ^ q) ^ 17 ≤ u ^ 17 := pow_le_pow_left₀ (by positivity) heff 17
  calc b ^ 274 * r ^ (17 * q + rem)
      = (b ^ 16 * r ^ q) ^ 17 * (b ^ 2 * r ^ rem) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, show 16 * 17 = 272 by rfl, pow_add r (17 * q),
          mul_comm q 17]; ring
    _ ≤ u ^ 17 * (b ^ 2 * r ^ rem) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ target := hfin

/-- Chunked rational power helper for `N = 16 * 17 + 2 = 274` (upper tail: `b^274 / r^T`). -/
private lemma chunk_ge_274 {b r u target : ℝ} (q rem : ℕ) (hb : 0 ≤ b) (hr : 0 < r) (hu : 0 ≤ u)
    (heff : b ^ 16 / r ^ q ≤ u)
    (hfin : u ^ 17 * (b ^ 2 / r ^ rem) ≤ target) :
    b ^ 274 / r ^ (17 * q + rem) ≤ target := by
  have _ := hb; have _ := hu
  have h1 : (b ^ 16 / r ^ q) ^ 17 ≤ u ^ 17 := pow_le_pow_left₀ (by positivity) heff 17
  calc b ^ 274 / r ^ (17 * q + rem)
      = (b ^ 16 / r ^ q) ^ 17 * (b ^ 2 / r ^ rem) := by
        rw [div_pow, ← pow_mul, ← pow_mul, show 16 * 17 = 272 by rfl, pow_add r (17 * q),
          mul_comm q 17]
        have h274 : b ^ 274 = b ^ 272 * b ^ 2 := by rw [← pow_add]
        rw [h274]; ring
    _ ≤ u ^ 17 * (b ^ 2 / r ^ rem) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ target := hfin

private lemma prob_not_typicalHalf274_le {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω]
    {A : Ω → Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)}
    {s e : Ω → Fin 2 → Negacyclic ℤ (2 ^ 8)}
    (draws : KEM.Draws (unif Ω) (KEM.binomial 3) (KEM.binomial 3) A s e)
    (hs_le : ∀ ω, KEM.CoefLe 3 (KEM.rows (s ω)))
    (he_le : ∀ ω, KEM.CoefLe 3 (KEM.rows (e ω)))
    (h : Fin 2) :
    (unif Ω).real {ω | ¬TypicalHalf274 (vecHalf h (s ω) (e ω))} ≤ 48 / 10000 := by
  let S := Finset.univ.map (halfIdx h)
  have hScard : S.card = 274 := card_map_embed (halfIdx h)
  have hbd : ∀ ω i, (vecHalf h (s ω) (e ω) i).natAbs ≤ 3 := by
    intro ω i
    change (MLWE.coef (s ω) (e ω) (if hi : i.val < 256 then (.inl h, ⟨i.val, hi⟩)
      else (.inr h, ⟨i.val - 256, by omega⟩))).natAbs ≤ 3
    split_ifs with hi
    · have := hs_le ω h ⟨i.val, hi⟩
      simp only [KEM.rows, MLWE.coef, Sum.elim_inl, abs_le] at this ⊢; omega
    · have := he_le ω h ⟨i.val - 256, by omega⟩
      simp only [KEM.rows, MLWE.coef, Sum.elim_inr, abs_le] at this ⊢; omega
  have hsub : {ω | ¬TypicalHalf274 (vecHalf h (s ω) (e ω))} ⊆
      {ω | ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 0 then 1 else 0) ≤ 58} ∪
      {ω | ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 1 then 1 else 0) ≤ 99} ∪
      {ω | 77 ≤ ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 2 then 1 else 0)} ∪
      {ω | 23 ≤ ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 3 then 1 else 0)} ∪
      {ω | 306 ≤ ∑ p ∈ S, (MLWE.coef (s ω) (e ω) p).natAbs} := by
    intro ω hω
    have h0 : countAbs (vecHalf h (s ω) (e ω)) 0 =
        ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 0 then 1 else 0) :=
      (countAbs_eq_sum_ite _ 0).trans (Finset.sum_map Finset.univ (halfIdx h)
        (fun p => if (MLWE.coef (s ω) (e ω) p).natAbs = 0 then 1 else 0)).symm
    have h1 : countAbs (vecHalf h (s ω) (e ω)) 1 =
        ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 1 then 1 else 0) :=
      (countAbs_eq_sum_ite _ 1).trans (Finset.sum_map Finset.univ (halfIdx h)
        (fun p => if (MLWE.coef (s ω) (e ω) p).natAbs = 1 then 1 else 0)).symm
    have h2 : countAbs (vecHalf h (s ω) (e ω)) 2 =
        ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 2 then 1 else 0) :=
      (countAbs_eq_sum_ite _ 2).trans (Finset.sum_map Finset.univ (halfIdx h)
        (fun p => if (MLWE.coef (s ω) (e ω) p).natAbs = 2 then 1 else 0)).symm
    have h3 : countAbs (vecHalf h (s ω) (e ω)) 3 =
        ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 3 then 1 else 0) :=
      (countAbs_eq_sum_ite _ 3).trans (Finset.sum_map Finset.univ (halfIdx h)
        (fun p => if (MLWE.coef (s ω) (e ω) p).natAbs = 3 then 1 else 0)).symm
    have hL : l1Norm (vecHalf h (s ω) (e ω)) = ∑ p ∈ S, (MLWE.coef (s ω) (e ω) p).natAbs :=
      (Finset.sum_map Finset.univ (halfIdx h) (fun p => (MLWE.coef (s ω) (e ω) p).natAbs)).symm
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hcL⟩ := hnot
    exact hω ⟨hbd ω, by omega, by omega, by omega, by omega, by omega⟩
  have h_c0 : (unif Ω).real {ω | ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 0 then 1 else 0) ≤ 58} ≤
      10 / 10000 := by
    have h1 := prob_cbd3_sum_le_le draws S (fun k => if k = 0 then 1 else 0) 58 (5 / 3) (by norm_num)
    rw [hScard] at h1
    refine h1.trans ?_
    have hb : (20 * ((5 / 3 : ℝ)⁻¹) ^ (if (0 : ℕ) = 0 then 1 else 0) +
        30 * ((5 / 3 : ℝ)⁻¹) ^ (if (1 : ℕ) = 0 then 1 else 0) +
        12 * ((5 / 3 : ℝ)⁻¹) ^ (if (2 : ℕ) = 0 then 1 else 0) +
        2 * ((5 / 3 : ℝ)⁻¹) ^ (if (3 : ℕ) = 0 then 1 else 0)) / 64 = 7 / 8 := by norm_num
    rw [hb]
    exact chunk_le_274 (q := 3) (rem := 7) (u := 5467 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h_c1 : (unif Ω).real {ω | ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 1 then 1 else 0) ≤ 99} ≤
      16 / 10000 := by
    have h1 := prob_cbd3_sum_le_le draws S (fun k => if k = 1 then 1 else 0) 99 (11 / 7) (by norm_num)
    rw [hScard] at h1
    refine h1.trans ?_
    have hb : (20 * ((11 / 7 : ℝ)⁻¹) ^ (if (0 : ℕ) = 1 then 1 else 0) +
        30 * ((11 / 7 : ℝ)⁻¹) ^ (if (1 : ℕ) = 1 then 1 else 0) +
        12 * ((11 / 7 : ℝ)⁻¹) ^ (if (2 : ℕ) = 1 then 1 else 0) +
        2 * ((11 / 7 : ℝ)⁻¹) ^ (if (3 : ℕ) = 1 then 1 else 0)) / 64 = 292 / 352 := by norm_num
    rw [hb]
    exact chunk_le_274 (q := 5) (rem := 14) (u := 4819 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h_c2 : (unif Ω).real {ω | 77 ≤ ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 2 then 1 else 0)} ≤
      9 / 10000 := by
    have h1 := prob_cbd3_sum_ge_le draws S (fun k => if k = 2 then 1 else 0) 77 (5 / 3) (by norm_num)
    rw [hScard] at h1
    refine h1.trans ?_
    have hb : (20 * (5 / 3 : ℝ) ^ (if (0 : ℕ) = 2 then 1 else 0) +
        30 * (5 / 3 : ℝ) ^ (if (1 : ℕ) = 2 then 1 else 0) +
        12 * (5 / 3 : ℝ) ^ (if (2 : ℕ) = 2 then 1 else 0) +
        2 * (5 / 3 : ℝ) ^ (if (3 : ℕ) = 2 then 1 else 0)) / 64 = 9 / 8 := by norm_num
    rw [hb]
    exact chunk_ge_274 (q := 4) (rem := 9) (u := 8532 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h_c3 : (unif Ω).real {ω | 23 ≤ ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 3 then 1 else 0)} ≤
      2 / 10000 := by
    have h1 := prob_cbd3_sum_ge_le draws S (fun k => if k = 3 then 1 else 0) 23 (14 / 5) (by norm_num)
    rw [hScard] at h1
    refine h1.trans ?_
    have hb : (20 * (14 / 5 : ℝ) ^ (if (0 : ℕ) = 3 then 1 else 0) +
        30 * (14 / 5 : ℝ) ^ (if (1 : ℕ) = 3 then 1 else 0) +
        12 * (14 / 5 : ℝ) ^ (if (2 : ℕ) = 3 then 1 else 0) +
        2 * (14 / 5 : ℝ) ^ (if (3 : ℕ) = 3 then 1 else 0)) / 64 = 169 / 160 := by norm_num
    rw [hb]
    exact chunk_ge_274 (q := 1) (rem := 6) (u := 8573 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h_L1 : (unif Ω).real {ω | 306 ≤ ∑ p ∈ S, (MLWE.coef (s ω) (e ω) p).natAbs} ≤ 11 / 10000 := by
    have h1 := prob_cbd3_sum_ge_le draws S id 306 (4 / 3) (by norm_num)
    rw [hScard] at h1
    refine h1.trans ?_
    have hb : (20 * (4 / 3 : ℝ) ^ (id 0) + 30 * (4 / 3 : ℝ) ^ (id 1) +
        12 * (4 / 3 : ℝ) ^ (id 2) + 2 * (4 / 3 : ℝ) ^ (id 3)) / 64 = 2324 / 1728 := by norm_num
    rw [hb]
    exact chunk_ge_274 (q := 18) (rem := 0) (u := 6460 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  calc (unif Ω).real {ω | ¬TypicalHalf274 (vecHalf h (s ω) (e ω))}
      ≤ (unif Ω).real _ := MeasureTheory.measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_union5_le
    _ ≤ 10 / 10000 + 16 / 10000 + 9 / 10000 + 2 / 10000 + 11 / 10000 := by linarith
    _ = 48 / 10000 := by norm_num

private lemma prob_not_typicalEMid32_le {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω]
    {A : Ω → Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)}
    {s e : Ω → Fin 2 → Negacyclic ℤ (2 ^ 8)}
    (draws : KEM.Draws (unif Ω) (KEM.binomial 3) (KEM.binomial 3) A s e)
    (he_le : ∀ ω, KEM.CoefLe 3 (KEM.rows (e ω))) :
    (unif Ω).real {ω | ¬TypicalEMid32 (vecEMid (s ω) (e ω))} ≤ 30 / 10000 := by
  let S := Finset.univ.map eMidIdx
  have hScard : S.card = 32 := card_map_embed eMidIdx
  have hbd : ∀ ω i, (vecEMid (s ω) (e ω) i).natAbs ≤ 3 := by
    intro ω i
    change (MLWE.coef (s ω) (e ω) (if hi : i.val < 16 then (.inr 0, ⟨18 + i.val, by omega⟩)
      else (.inr 1, ⟨18 + (i.val - 16), by omega⟩))).natAbs ≤ 3
    split_ifs with hi
    · have := he_le ω 0 ⟨18 + i.val, by omega⟩
      simp only [KEM.rows, MLWE.coef, Sum.elim_inr, abs_le] at this ⊢; omega
    · have := he_le ω 1 ⟨18 + (i.val - 16), by omega⟩
      simp only [KEM.rows, MLWE.coef, Sum.elim_inr, abs_le] at this ⊢; omega
  have hsub : {ω | ¬TypicalEMid32 (vecEMid (s ω) (e ω))} ⊆
      {ω | 47 ≤ ∑ p ∈ S, (MLWE.coef (s ω) (e ω) p).natAbs} ∪
      {ω | 7 ≤ ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 3 then 1 else 0)} ∪
      {ω | ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 1 then 1 else 0) ≤ 5} := by
    intro ω hω
    have hL : l1Norm (vecEMid (s ω) (e ω)) = ∑ p ∈ S, (MLWE.coef (s ω) (e ω) p).natAbs :=
      (Finset.sum_map Finset.univ eMidIdx (fun p => (MLWE.coef (s ω) (e ω) p).natAbs)).symm
    have h3 : countAbs (vecEMid (s ω) (e ω)) 3 =
        ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 3 then 1 else 0) :=
      (countAbs_eq_sum_ite _ 3).trans (Finset.sum_map Finset.univ eMidIdx
        (fun p => if (MLWE.coef (s ω) (e ω) p).natAbs = 3 then 1 else 0)).symm
    have h1 : countAbs (vecEMid (s ω) (e ω)) 1 =
        ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 1 then 1 else 0) :=
      (countAbs_eq_sum_ite _ 1).trans (Finset.sum_map Finset.univ eMidIdx
        (fun p => if (MLWE.coef (s ω) (e ω) p).natAbs = 1 then 1 else 0)).symm
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨⟨hcL, hc3⟩, hc1⟩ := hnot
    exact hω ⟨hbd ω, by omega, by omega, by omega⟩
  have h_L1 : (unif Ω).real {ω | 47 ≤ ∑ p ∈ S, (MLWE.coef (s ω) (e ω) p).natAbs} ≤ 14 / 10000 := by
    have h1 := prob_cbd3_sum_ge_le draws S id 47 2 (by norm_num)
    rw [hScard] at h1
    refine h1.trans ?_
    have hb : (20 * (2 : ℝ) ^ (id 0) + 30 * (2 : ℝ) ^ (id 1) +
        12 * (2 : ℝ) ^ (id 2) + 2 * (2 : ℝ) ^ (id 3)) / 64 = 9 / 4 := by norm_num
    rw [hb]; norm_num
  have h_c3 : (unif Ω).real {ω | 7 ≤ ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 3 then 1 else 0)} ≤
      6 / 10000 := by
    have h1 := prob_cbd3_sum_ge_le draws S (fun k => if k = 3 then 1 else 0) 7 5 (by norm_num)
    rw [hScard] at h1
    refine h1.trans ?_
    have hb : (20 * (5 : ℝ) ^ (if (0 : ℕ) = 3 then 1 else 0) +
        30 * (5 : ℝ) ^ (if (1 : ℕ) = 3 then 1 else 0) +
        12 * (5 : ℝ) ^ (if (2 : ℕ) = 3 then 1 else 0) +
        2 * (5 : ℝ) ^ (if (3 : ℕ) = 3 then 1 else 0)) / 64 = 9 / 8 := by norm_num
    rw [hb]; norm_num
  have h_c1 : (unif Ω).real {ω | ∑ p ∈ S, (if (MLWE.coef (s ω) (e ω) p).natAbs = 1 then 1 else 0) ≤ 5} ≤
      10 / 10000 := by
    have h1 := prob_cbd3_sum_le_le draws S (fun k => if k = 1 then 1 else 0) 5 5 (by norm_num)
    rw [hScard] at h1
    refine h1.trans ?_
    have hb : (20 * ((5 : ℝ)⁻¹) ^ (if (0 : ℕ) = 1 then 1 else 0) +
        30 * ((5 : ℝ)⁻¹) ^ (if (1 : ℕ) = 1 then 1 else 0) +
        12 * ((5 : ℝ)⁻¹) ^ (if (2 : ℕ) = 1 then 1 else 0) +
        2 * ((5 : ℝ)⁻¹) ^ (if (3 : ℕ) = 1 then 1 else 0)) / 64 = 5 / 8 := by norm_num
    rw [hb]; norm_num
  calc (unif Ω).real {ω | ¬TypicalEMid32 (vecEMid (s ω) (e ω))}
      ≤ (unif Ω).real _ := MeasureTheory.measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_union3_le
    _ ≤ 14 / 10000 + 6 / 10000 + 10 / 10000 := by linarith
    _ = 30 / 10000 := by norm_num

/-- **Unconditional Typicality + Norm Bound on ML-KEM-512**:
Outside probability `≤ 1 / 64`, every ML-KEM-512 secret `(s, e)` satisfies `TypicalKeySE s e`. -/
theorem prob_not_typicalKeySE_le {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω]
    {A : Ω → Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)}
    {s e : Ω → Fin 2 → Negacyclic ℤ (2 ^ 8)}
    (draws : KEM.Draws (unif Ω) (KEM.binomial 3) (KEM.binomial 3) A s e)
    (hs_le : ∀ ω, KEM.CoefLe 3 (KEM.rows (s ω)))
    (he_le : ∀ ω, KEM.CoefLe 3 (KEM.rows (e ω))) :
    (unif Ω).real {ω | ¬TypicalKeySE (s ω) (e ω)} ≤ 1 / 64 := by
  let Sroot := Finset.univ.map eRootIdx
  let Sall : Finset ((Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)) := Finset.univ
  have hSroot : Sroot.card = 148 := card_map_embed eRootIdx
  have hSall : Sall.card = 1024 := by
    simp [Sall]
  have hball_eq : ∀ ω, ballSq512 (s ω, e ω) =
      ((∑ p ∈ Sall, (MLWE.coef (s ω) (e ω) p).natAbs ^ 2 : ℕ) : ℤ) := by
    intro ω
    simp only [ballSq512, KEM.rows, MLWE.coef, Sall]
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_pow, Int.natAbs_sq]
    rfl
  have hsub : {ω | ¬TypicalKeySE (s ω) (e ω)} ⊆
      {ω | ¬TypicalHalf274 (vecHalf 0 (s ω) (e ω))} ∪
      {ω | ¬TypicalHalf274 (vecHalf 1 (s ω) (e ω))} ∪
      {ω | ¬TypicalEMid32 (vecEMid (s ω) (e ω))} ∪
      {ω | 187 ≤ ∑ p ∈ Sroot, (MLWE.coef (s ω) (e ω) p).natAbs} ∪
      {ω | 1786 ≤ ∑ p ∈ Sall, (MLWE.coef (s ω) (e ω) p).natAbs ^ 2} := by
    intro ω hω
    have hR : l1Norm (vecERoot (s ω) (e ω)) = ∑ p ∈ Sroot, (MLWE.coef (s ω) (e ω) p).natAbs :=
      (Finset.sum_map Finset.univ eRootIdx (fun p => (MLWE.coef (s ω) (e ω) p).natAbs)).symm
    have hB := hball_eq ω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le] at hnot
    obtain ⟨⟨⟨⟨hh0, hh1⟩, hmid⟩, hrt⟩, hsq⟩ := hnot
    refine hω ⟨hh0, hh1, hmid, by omega, ?_⟩
    rw [hB]; exact_mod_cast (show ∑ p ∈ Sall, (MLWE.coef (s ω) (e ω) p).natAbs ^ 2 ≤ 1785 by omega)
  have hH0 := prob_not_typicalHalf274_le draws hs_le he_le 0
  have hH1 := prob_not_typicalHalf274_le draws hs_le he_le 1
  have hMid := prob_not_typicalEMid32_le draws he_le
  have hRoot : (unif Ω).real {ω | 187 ≤ ∑ p ∈ Sroot, (MLWE.coef (s ω) (e ω) p).natAbs} ≤ 1 / 10000 := by
    have h1 := prob_cbd3_sum_ge_le draws Sroot id 187 (13 / 8) (by norm_num)
    rw [hSroot] at h1
    refine h1.trans ?_
    have hb : (20 * (13 / 8 : ℝ) ^ (id 0) + 30 * (13 / 8 : ℝ) ^ (id 1) +
        12 * (13 / 8 : ℝ) ^ (id 2) + 2 * (13 / 8 : ℝ) ^ (id 3)) / 64 = 27909 / 16384 := by norm_num
    rw [hb]
    have hsplit : ∀ (a r : ℝ), r ≠ 0 → a ^ 148 / r ^ 187 = (a ^ 8 / r ^ 10) ^ 18 * (a ^ 4 / r ^ 7) := by
      intro a r hr
      rw [div_pow, ← pow_mul, ← pow_mul, show (148 : ℕ) = 8 * 18 + 4 by rfl, pow_add a,
        show (187 : ℕ) = 10 * 18 + 7 by rfl, pow_add r]; ring
    have heff : (27909 / 16384 : ℝ) ^ 8 / (13 / 8 : ℝ) ^ 10 ≤ 5522 / 10000 := by norm_num
    have hpow : ((27909 / 16384 : ℝ) ^ 8 / (13 / 8 : ℝ) ^ 10) ^ 18 ≤ (5522 / 10000 : ℝ) ^ 18 :=
      pow_le_pow_left₀ (by positivity) heff 18
    rw [hsplit (27909 / 16384 : ℝ) (13 / 8 : ℝ) (by norm_num)]
    calc ((27909 / 16384 : ℝ) ^ 8 / (13 / 8 : ℝ) ^ 10) ^ 18 * ((27909 / 16384 : ℝ) ^ 4 / (13 / 8 : ℝ) ^ 7)
        ≤ (5522 / 10000 : ℝ) ^ 18 * ((27909 / 16384 : ℝ) ^ 4 / (13 / 8 : ℝ) ^ 7) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ 1 / 10000 := by norm_num
  have hSq : (unif Ω).real {ω | 1786 ≤ ∑ p ∈ Sall, (MLWE.coef (s ω) (e ω) p).natAbs ^ 2} ≤ 7 / 10000 := by
    have h1 := prob_cbd3_sum_ge_le draws Sall (fun k => k ^ 2) 1786 (21 / 20) (by norm_num)
    rw [hSall] at h1
    refine h1.trans ?_
    have hsplit : ∀ (b r : ℝ), r ≠ 0 → b ^ 1024 / r ^ 1786 = (b ^ 16 / r ^ 28) ^ 64 * r ^ 6 := by
      intro b r hr
      rw [div_pow, ← pow_mul, ← pow_mul, show 16 * 64 = 1024 by rfl,
        show 28 * 64 = 1786 + 6 by rfl, pow_add r 1786]
      field_simp
    let b : ℝ := (20 * (21 / 20 : ℝ) ^ (0 ^ 2) + 30 * (21 / 20 : ℝ) ^ (1 ^ 2) +
        12 * (21 / 20 : ℝ) ^ (2 ^ 2) + 2 * (21 / 20 : ℝ) ^ (3 ^ 2)) / 64
    have h16 : b ^ 16 / (21 / 20 : ℝ) ^ 28 ≤ 88795 / 100000 := by dsimp [b]; norm_num
    have h8 : (88795 / 100000 : ℝ) ^ 8 ≤ 38647 / 100000 := by norm_num
    have h64 : (b ^ 16 / (21 / 20 : ℝ) ^ 28) ^ 64 ≤ (38647 / 100000 : ℝ) ^ 8 := by
      calc (b ^ 16 / (21 / 20 : ℝ) ^ 28) ^ 64
          ≤ (88795 / 100000 : ℝ) ^ 64 := pow_le_pow_left₀ (by dsimp [b]; positivity) h16 64
        _ = ((88795 / 100000 : ℝ) ^ 8) ^ 8 := by rw [← pow_mul]
        _ ≤ (38647 / 100000 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) h8 8
    change b ^ 1024 / (21 / 20 : ℝ) ^ 1786 ≤ 7 / 10000
    rw [hsplit b (21 / 20 : ℝ) (by norm_num)]
    calc (b ^ 16 / (21 / 20 : ℝ) ^ 28) ^ 64 * (21 / 20 : ℝ) ^ 6
        ≤ (38647 / 100000 : ℝ) ^ 8 * (21 / 20 : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_right h64 (by positivity)
      _ ≤ 7 / 10000 := by norm_num
  calc (unif Ω).real {ω | ¬TypicalKeySE (s ω) (e ω)}
      ≤ (unif Ω).real _ := MeasureTheory.measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_union5_le
    _ ≤ 48 / 10000 + 48 / 10000 + 30 / 10000 + 1 / 10000 + 7 / 10000 := by linarith
    _ ≤ 1 / 64 := by norm_num

/-! ### Part 3: Leaf Sets `leaf274` and `eLeaf32` and Cardinality Bounds -/

/-- Set of ternary vectors `u ∈ {-1, 0, 1}^m` with Hamming weight `≤ W`. -/
noncomputable def leafSet (m W : ℕ) : Finset (Fin m → ℤ) :=
  (Fintype.piFinset fun _ : Fin m => ({-1, 0, 1} : Finset ℤ)).filter fun u => hammingWt u ≤ W

/-- Core leaf set: 274 ternary coordinates of Hamming weight `≤ 123`. -/
noncomputable abbrev leaf274 : Finset (Fin 274 → ℤ) := leafSet 274 123

/-- Mid-error leaf set: 32 ternary coordinates of Hamming weight `≤ 12`. -/
noncomputable abbrev eLeaf32 : Finset (Fin 32 → ℤ) := leafSet 32 12

lemma mem_leafSet {m W : ℕ} {u : Fin m → ℤ} :
    u ∈ leafSet m W ↔ (∀ i, u i ∈ ({-1, 0, 1} : Finset ℤ)) ∧ hammingWt u ≤ W := by
  simp [leafSet, Fintype.mem_piFinset]

lemma mem_leafSet_abs {m W : ℕ} {u : Fin m → ℤ} :
    u ∈ leafSet m W ↔ (∀ i, (u i).natAbs ≤ 1) ∧ hammingWt u ≤ W := by
  rw [mem_leafSet]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun i => ?_, h2⟩
  · have := h1 i; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h <;> simp [h]
  · have := h1 i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- Set of `{0, ±1}`-valued functions supported on `I` with exactly `k` nonzeros (pure non-dependent
`Finset.biUnion` over `I.powersetCard k`). -/
noncomputable def zeroSplitSet {m : ℕ} (I : Finset (Fin m)) (k : ℕ) : Finset (Fin m → ℤ) :=
  (I.powersetCard k).biUnion fun S =>
    Fintype.piFinset fun i : Fin m => if i ∈ S then ({-1, 1} : Finset ℤ) else ({0} : Finset ℤ)

lemma mem_zeroSplitSet {m : ℕ} {I : Finset (Fin m)} {k : ℕ} {f : Fin m → ℤ}
    (hf : f ∈ zeroSplitSet I k) :
    (∀ i ∉ I, f i = 0) ∧
    (∀ i, (f i).natAbs ≤ 1) ∧
    (I.filter fun i => f i ≠ 0).card = k := by
  obtain ⟨S, hS, hfS⟩ := Finset.mem_biUnion.1 hf
  obtain ⟨hSI, hScard⟩ := Finset.mem_powersetCard.1 hS
  have hval : ∀ i, f i ∈ (if i ∈ S then ({-1, 1} : Finset ℤ) else ({0} : Finset ℤ)) :=
    Fintype.mem_piFinset.1 hfS
  refine ⟨fun i hi => ?_, fun i => ?_, ?_⟩
  · have hni : i ∉ S := fun hs => hi (hSI hs)
    have hv := hval i; simp [hni] at hv; exact hv
  · have hv := hval i
    split_ifs at hv
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h <;> simp [h]
    · simp only [Finset.mem_singleton] at hv; simp [hv]
  · have hfilt : (I.filter fun i => f i ≠ 0) = S := by
      ext i
      simp only [Finset.mem_filter]
      have hv := hval i
      constructor
      · rintro ⟨_, hne⟩
        by_contra hni; simp only [hni, ↓reduceIte, Finset.mem_singleton] at hv; exact hne hv
      · intro hi
        refine ⟨hSI hi, ?_⟩
        simp only [hi, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with h | h <;> simp [h]
    rw [hfilt, hScard]

lemma card_zeroSplitSet {m : ℕ} (I : Finset (Fin m)) (k : ℕ) :
    (zeroSplitSet I k).card = I.card.choose k * 2 ^ k := by
  unfold zeroSplitSet
  rw [Finset.card_biUnion]
  · have hfib : ∀ S ∈ I.powersetCard k,
        (Fintype.piFinset fun i : Fin m => if i ∈ S then ({-1, 1} : Finset ℤ) else ({0} : Finset ℤ)).card =
          2 ^ k := by
      intro S hS
      rw [Fintype.card_piFinset]
      have hSc : S.card = k := (Finset.mem_powersetCard.1 hS).2
      have hprod : (∏ i : Fin m, (if i ∈ S then ({-1, 1} : Finset ℤ) else ({0} : Finset ℤ)).card) =
          ∏ i : Fin m, if i ∈ S then 2 else 1 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs <;> decide
      rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        Finset.filter_mem_eq_inter, Finset.univ_inter, hSc]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  · intro S₁ _ S₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro f h1 h2
    apply hne
    ext i
    have hv1 := Fintype.mem_piFinset.1 h1 i
    have hv2 := Fintype.mem_piFinset.1 h2 i
    by_cases h1i : i ∈ S₁ <;> by_cases h2i : i ∈ S₂
    · simp [h1i, h2i]
    · simp only [h1i, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv1
      simp only [h2i, ↓reduceIte, Finset.mem_singleton] at hv2
      omega
    · simp only [h1i, ↓reduceIte, Finset.mem_singleton] at hv1
      simp only [h2i, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv2
      omega
    · simp [h1i, h2i]

/-- Number of ternary vectors in `{-1, 0, 1}^m` of exact Hamming weight `w` equals `C(m, w) * 2^w`. -/
lemma card_ternary_exactWt (m w : ℕ) :
    ((Fintype.piFinset fun _ : Fin m => ({-1, 0, 1} : Finset ℤ)).filter
      fun u => hammingWt u = w).card = m.choose w * 2 ^ w := by
  have heq : (Fintype.piFinset fun _ : Fin m => ({-1, 0, 1} : Finset ℤ)).filter
      (fun u => hammingWt u = w) = zeroSplitSet (Finset.univ : Finset (Fin m)) w := by
    ext u
    simp only [Finset.mem_filter, Fintype.mem_piFinset, zeroSplitSet, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨ht, hwt⟩
      refine ⟨Finset.univ.filter (fun i => u i ≠ 0), hwt, fun i => ?_⟩
      by_cases h0 : u i = 0
      · simp [h0]
      · have hm := ht i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ite_eq_left h0]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h | h | h
        · exact Or.inl h
        · exact absurd h h0
        · exact Or.inr h
    · rintro ⟨S, hSc, huS⟩
      refine ⟨fun i => ?_, ?_⟩
      · have hv := huS i
        split_ifs at hv
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · simp only [Finset.mem_singleton] at hv; simp [hv]
      · have hfilt : Finset.univ.filter (fun i => u i ≠ 0) = S := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hv := huS i
          constructor
          · intro hne; by_contra hni; simp only [hni, ↓reduceIte, Finset.mem_singleton] at hv; exact hne hv
          · intro hi; simp only [hi, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv; omega
        unfold hammingWt; rw [hfilt, hSc]
  rw [heq, card_zeroSplitSet, Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality of `leafSet m W`. -/
theorem card_leafSet (m W : ℕ) :
    (leafSet m W).card = ∑ w ∈ Finset.range (W + 1), m.choose w * 2 ^ w := by
  have hpart : leafSet m W = (Finset.range (W + 1)).biUnion fun w =>
      (Fintype.piFinset fun _ : Fin m => ({-1, 0, 1} : Finset ℤ)).filter fun u => hammingWt u = w := by
    ext u
    simp only [leafSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨ht, hwt⟩; exact ⟨hammingWt u, hwt, ht, rfl⟩
    · rintro ⟨w, hw, ht, heq⟩; exact ⟨ht, heq ▸ hw⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun w _ => card_ternary_exactWt m w
  · intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)

/-- Exact cardinality of `eLeaf32`. -/
theorem card_eLeaf32_eq : eLeaf32.card = 1272699698817 := by
  rw [card_leafSet]
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- Upper bound `leaf274.card ≤ 2 ^ 392` proved in pure `ℕ` arithmetic via geometric dominance
and 8-block `descFactorial` evaluation. -/
theorem card_leaf274_le : leaf274.card ≤ 2 ^ 392 := by
  rw [card_leafSet]
  have hgeom : ∀ k ≤ 123, ∑ w ∈ Finset.range (k + 1), (274).choose w * 2 ^ w ≤
      2 * ((274).choose k * 2 ^ k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hprev := ih (by omega)
      -- Ratio: 2 * C(274, k) * 2^k ≤ C(274, k+1) * 2^(k+1) since (k+1) ≤ 274 - k
      have hsucc : (k + 1) * (274).choose (k + 1) = (274).choose k * (274 - k) := by
        have h := Nat.choose_succ_right_eq 274 k
        linarith
      have hstep : 2 * ((274).choose k * 2 ^ k) ≤ (274).choose (k + 1) * 2 ^ (k + 1) := by
        have hle_choose : (274).choose k ≤ (274).choose (k + 1) := by
          have hle : (k + 1) ≤ 274 - k := by omega
          have h1 : (k + 1) * (274).choose k ≤ (274 - k) * (274).choose k := Nat.mul_le_mul_right _ hle
          rw [mul_comm (274 - k)] at h1
          rw [← hsucc] at h1
          exact Nat.le_of_mul_le_mul_left h1 (by omega)
        calc 2 * ((274).choose k * 2 ^ k) = (274).choose k * (2 ^ k * 2) := by ring
          _ ≤ (274).choose (k + 1) * (2 ^ k * 2) := Nat.mul_le_mul_right _ hle_choose
          _ = (274).choose (k + 1) * 2 ^ (k + 1) := by rw [pow_succ]
      omega
  have htop := hgeom 123 le_rfl
  -- Show 2 * C(274, 123) * 2^123 ≤ 2^392, i.e. C(274, 123) ≤ 2^268
  have hchoose : (274).choose 123 ≤ 2 ^ 268 := by
    have hdesc : (274).choose 123 * Nat.factorial 123 = (274).descFactorial 123 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have hprod : (274).descFactorial 123 = ∏ i ∈ Finset.range 123, (274 - i) :=
      Nat.descFactorial_eq_prod_range 274 123
    have hfac : Nat.factorial 123 = ∏ i ∈ Finset.range 123, (i + 1) := by
      rw [← Nat.one_ascFactorial, Nat.ascFactorial_eq_prod_range]
      exact Finset.prod_congr rfl fun _ _ => Nat.add_comm _ _
    have hsplit : ∀ f : ℕ → ℕ,
        ∏ i ∈ Finset.range 123, f i =
          (∏ i ∈ Finset.range 16, f i) *
          (∏ i ∈ Finset.range 16, f (16 + i)) *
          (∏ i ∈ Finset.range 16, f (32 + i)) *
          (∏ i ∈ Finset.range 16, f (48 + i)) *
          (∏ i ∈ Finset.range 16, f (64 + i)) *
          (∏ i ∈ Finset.range 16, f (80 + i)) *
          (∏ i ∈ Finset.range 16, f (96 + i)) *
          (∏ i ∈ Finset.range 11, f (112 + i)) := by
      intro f
      have step : ∀ a b, ∏ i ∈ Finset.range (a + b), f i =
          (∏ i ∈ Finset.range a, f i) * (∏ i ∈ Finset.range b, f (a + i)) :=
        fun a b => Finset.prod_range_add f a b
      rw [show (123 : ℕ) = 112 + 11 by rfl, step 112 11,
        show (112 : ℕ) = 96 + 16 by rfl, step 96 16,
        show (96 : ℕ) = 80 + 16 by rfl, step 80 16,
        show (80 : ℕ) = 64 + 16 by rfl, step 64 16,
        show (64 : ℕ) = 48 + 16 by rfl, step 48 16,
        show (48 : ℕ) = 32 + 16 by rfl, step 32 16,
        show (32 : ℕ) = 16 + 16 by rfl, step 16 16]
    have hnum_le : (274).descFactorial 123 ≤ 2 ^ 268 * Nat.factorial 123 := by
      rw [hprod, hfac, hsplit (fun i => 274 - i), hsplit (fun i => i + 1),
        show (2 : ℕ) ^ 268 = (2 ^ 134) ^ 2 by rw [← pow_mul]]
      norm_num [Finset.prod_range_succ, Finset.prod_range_zero]
    rw [← hdesc] at hnum_le
    exact Nat.le_of_mul_le_mul_right hnum_le (Nat.factorial_pos 123)
  have h1 : 2 * ((274).choose 123 * 2 ^ 123) ≤ 2 * (2 ^ 268 * 2 ^ 123) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hchoose)
  have h2 : 2 * (2 ^ 268 * 2 ^ 123) = 2 ^ 392 := by
    rw [← mul_assoc, show (2 : ℕ) * 2 ^ 268 = 2 ^ 1 * 2 ^ 268 by simp, ← pow_add, ← pow_add,
      show 1 + 268 + 123 = 392 by decide]
  exact htop.trans (h1.trans_eq h2)

/-! ### Part 4: Elementary Binomial & Wallis Inequalities (Pure `ℕ`) -/

/-- Central binomial monotonicity: `C(n, n/2) ≤ C(n+1, (n+1)/2)`. -/
lemma choose_half_mono {a b : ℕ} (h : a ≤ b) : a.choose (a / 2) ≤ b.choose (b / 2) := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ?_
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (m + m) / 2 = m := by omega
      have h2 : (m + m + 1) / 2 = m := by omega
      rw [h1, h2]
      exact Nat.choose_le_choose m (Nat.le_succ _)
    · have h1 : (2 * m + 1) / 2 = m := by omega
      have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ]
      have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
        congr 1; omega
      omega

/-- Classic integer Wallis inequality: `C(n, n/2)^2 * (2*n + 2) ≥ 4^n` for ALL `n : ℕ`. -/
lemma choose_half_sq_mul_ge (n : ℕ) : 4 ^ n ≤ (n.choose (n / 2)) ^ 2 * (2 * n + 2) := by
  have heven : ∀ m : ℕ, 1 ≤ m → 4 ^ (2 * m) ≤ ((2 * m).choose m) ^ 2 * (4 * m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num [Nat.choose]
    | succ m hm ih =>
      have hstep : (m + 1) * (2 * (m + 1)).choose (m + 1) = (2 * (2 * m + 1)) * (2 * m).choose m := by
        have h2 := Nat.choose_succ_succ (2 * m + 1) m
        have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
          rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]; congr 1; omega
        have h2' : (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1).choose m := by
          rw [h2, hsym]; ring
        have h4 : (m + 1) * (2 * m + 1).choose m = (2 * m + 1) * (2 * m).choose m := by
          have h7 := Nat.add_one_mul_choose_eq (2 * m) m
          rw [hsym] at h7
          linarith
        have h8 : 2 * (m + 1) = 2 * m + 2 := by ring
        rw [h8, h2']
        linarith
      have hpoly : 16 * (m + 1) ^ 2 * (4 * m) ≤ (4 * (m + 1)) * (2 * (2 * m + 1)) ^ 2 := by
        zify
        have hdiff : (4 * ((m : ℤ) + 1)) * (2 * (2 * m + 1)) ^ 2 - 16 * (m + 1) ^ 2 * (4 * m) =
            16 * (m + 1) := by ring
        have hnn : (0 : ℤ) ≤ 16 * ((m : ℤ) + 1) := by positivity
        linarith
      have hmul : (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) ≤
          (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (4 * (m + 1))) := by
        calc (m + 1) ^ 2 * 4 ^ (2 * (m + 1))
            = 16 * (m + 1) ^ 2 * 4 ^ (2 * m) := by
              rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]; ring
          _ ≤ 16 * (m + 1) ^ 2 * (((2 * m).choose m) ^ 2 * (4 * m)) := Nat.mul_le_mul_left _ ih
          _ = (16 * (m + 1) ^ 2 * (4 * m)) * ((2 * m).choose m) ^ 2 := by ring
          _ ≤ ((4 * (m + 1)) * (2 * (2 * m + 1)) ^ 2) * ((2 * m).choose m) ^ 2 :=
              Nat.mul_le_mul_right _ hpoly
          _ = (4 * (m + 1)) * ((2 * (2 * m + 1)) * (2 * m).choose m) ^ 2 := by ring
          _ = (4 * (m + 1)) * ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 := by rw [← hstep]
          _ = (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (4 * (m + 1))) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases m with _ | m
    · norm_num
    · have h1 : (m + 1 + (m + 1)) / 2 = m + 1 := by omega
      rw [h1, show m + 1 + (m + 1) = 2 * (m + 1) by ring]
      exact (heven (m + 1) (by omega)).trans (Nat.mul_le_mul_left _ (by omega))
  · have h1 : (2 * m + 1) / 2 = m := by omega
    rw [h1]
    have h2' : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
      have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]; congr 1; omega
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.choose_succ_succ, hsym]; ring
    have hev := heven (m + 1) (by omega)
    rw [h2'] at hev
    have h4 : 4 * 4 ^ (2 * m + 1) ≤ 4 * (((2 * m + 1).choose m) ^ 2 * (2 * (2 * m + 1) + 2)) := by
      calc 4 * 4 ^ (2 * m + 1) = 4 ^ (2 * (m + 1)) := by
            rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ]; ring
        _ ≤ (2 * (2 * m + 1).choose m) ^ 2 * (4 * (m + 1)) := hev
        _ = 4 * (((2 * m + 1).choose m) ^ 2 * (2 * (2 * m + 1) + 2)) := by ring
    exact Nat.le_of_mul_le_mul_left h4 (by decide)

private lemma wallis12_hp1 (m : ℕ) :
    (6 * (10 * (m + 1) + 1)) * (6 * (10 * (m + 1) + 10)) * (60 * (m + 1) + 42) ^ 2 ≤
    (5 * (12 * (m + 1) + 1)) * (5 * (12 * (m + 1) + 11)) * (60 * (m + 1) + 45) ^ 2 := by
  have h : (6 * (10 * (m + 1) + 1)) * (6 * (10 * (m + 1) + 10)) * (60 * (m + 1) + 42) ^ 2 +
      (115200 * m ^ 2 + 205560 * m + 12195) =
      (5 * (12 * (m + 1) + 1)) * (5 * (12 * (m + 1) + 11)) * (60 * (m + 1) + 45) ^ 2 := by ring
  omega

private lemma wallis12_hp2 (m : ℕ) :
    (6 * (10 * (m + 1) + 2)) * (6 * (10 * (m + 1) + 9)) * (60 * (m + 1) + 32) ^ 2 ≤
    (5 * (12 * (m + 1) + 2)) * (5 * (12 * (m + 1) + 10)) * (60 * (m + 1) + 35) ^ 2 := by
  have h : (6 * (10 * (m + 1) + 2)) * (6 * (10 * (m + 1) + 9)) * (60 * (m + 1) + 32) ^ 2 +
      (104400 * m ^ 2 + 175440 * m + 19988) =
      (5 * (12 * (m + 1) + 2)) * (5 * (12 * (m + 1) + 10)) * (60 * (m + 1) + 35) ^ 2 := by ring
  omega

private lemma wallis12_hp3 (m : ℕ) :
    (6 * (10 * (m + 1) + 3)) * (6 * (10 * (m + 1) + 8)) * (60 * (m + 1) + 27) ^ 2 ≤
    (5 * (12 * (m + 1) + 3)) * (5 * (12 * (m + 1) + 9)) * (60 * (m + 1) + 30) ^ 2 := by
  have h : (6 * (10 * (m + 1) + 3)) * (6 * (10 * (m + 1) + 8)) * (60 * (m + 1) + 27) ^ 2 +
      (64800 * m ^ 2 + 113400 * m + 26244) =
      (5 * (12 * (m + 1) + 3)) * (5 * (12 * (m + 1) + 9)) * (60 * (m + 1) + 30) ^ 2 := by ring
  omega

private lemma wallis12_hp4 (m : ℕ) :
    (6 * (10 * (m + 1) + 4)) * (6 * (10 * (m + 1) + 7)) * (60 * (m + 1) + 24) ^ 2 ≤
    (5 * (12 * (m + 1) + 4)) * (5 * (12 * (m + 1) + 8)) * (60 * (m + 1) + 27) ^ 2 := by
  have h : (6 * (10 * (m + 1) + 4)) * (6 * (10 * (m + 1) + 7)) * (60 * (m + 1) + 24) ^ 2 +
      (61200 * m ^ 2 + 154800 * m + 96192) =
      (5 * (12 * (m + 1) + 4)) * (5 * (12 * (m + 1) + 8)) * (60 * (m + 1) + 27) ^ 2 := by ring
  omega

private lemma wallis12_hp5 (m : ℕ) :
    (6 * (10 * (m + 1) + 5)) * (6 * (10 * (m + 1) + 6)) * (60 * (m + 1) + 27) ^ 2 ≤
    (5 * (12 * (m + 1) + 5)) * (5 * (12 * (m + 1) + 7)) * (60 * (m + 1) + 30) ^ 2 := by
  have h : (6 * (10 * (m + 1) + 5)) * (6 * (10 * (m + 1) + 6)) * (60 * (m + 1) + 27) ^ 2 +
      (7200 * m ^ 2 + 18360 * m + 11340) =
      (5 * (12 * (m + 1) + 5)) * (5 * (12 * (m + 1) + 7)) * (60 * (m + 1) + 30) ^ 2 := by ring
  omega

private lemma wallis12_htele (m : ℕ) :
    (60 * (m + 1) + 30) * (60 * (m + 1) + 35) * (60 * (m + 1) + 45) * (60 * (m + 1) + 30) ≤
    (60 * (m + 1) + 27) * (60 * (m + 1) + 32) * (60 * (m + 1) + 42) * (60 * (m + 1) + 39) := by
  have h : (60 * (m + 1) + 30) * (60 * (m + 1) + 35) * (60 * (m + 1) + 45) * (60 * (m + 1) + 30) +
      (21600 * m ^ 2 + 50760 * m + 26892) =
      (60 * (m + 1) + 27) * (60 * (m + 1) + 32) * (60 * (m + 1) + 42) * (60 * (m + 1) + 39) := by ring
  omega

private lemma wallis12_h4th (m : ℕ) :
    (60 * (m + 1) + 39) ^ 4 * (m + 1) ≤ (60 * (m + 1) + 24) ^ 4 * (m + 1 + 1) := by
  have h : (60 * (m + 1) + 39) ^ 4 * (m + 1) +
      (324000 * m ^ 3 + 2494800 * m ^ 2 + 5353695 * m + 3514671) =
      (60 * (m + 1) + 24) ^ 4 * (m + 1 + 1) := by ring
  omega

/-- Wallis-style inequality for `C(12*m, 2*m) * 5^(10*m)` for all `m ≥ 1`:
`6^(24*m) ≤ (C(12*m, 2*m) * 5^(10*m))^2 * (12 * m)`. -/
lemma choose_12m_2m_wallis (m : ℕ) (hm : 1 ≤ m) :
    6 ^ (24 * m) ≤ ((12 * m).choose (2 * m) * 5 ^ (10 * m)) ^ 2 * (12 * m) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.choose]
  | succ k hk ih =>
    -- Exact ratio identity:
    -- C(12k+12, 2k+2) * (2k+2)*(2k+1)*(10k+10)*...*(10k+1) = C(12k, 2k) * (12k+12)*...*(12k+1)
    have hrel : (12 * (k + 1)).choose (2 * (k + 1)) *
        ((2 * k + 2) * (2 * k + 1) * ∏ j ∈ Finset.range 10, (10 * k + j + 1)) =
        (12 * k).choose (2 * k) * ∏ j ∈ Finset.range 12, (12 * k + j + 1) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * (k + 1) ≤ 12 * (k + 1) by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 12 * k by omega)
      have h12 : (12 * (k + 1)).factorial =
          (12 * k).factorial * ∏ j ∈ Finset.range 12, (12 * k + j + 1) := by
        rw [show 12 * (k + 1) = 12 * k + 12 by omega]
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.factorial_succ]
        ring
      have h2f : (2 * (k + 1)).factorial = (2 * k).factorial * ((2 * k + 2) * (2 * k + 1)) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega]
        simp only [Nat.factorial_succ]; ring
      have h10f : (12 * (k + 1) - 2 * (k + 1)).factorial =
          (12 * k - 2 * k).factorial * ∏ j ∈ Finset.range 10, (10 * k + j + 1) := by
        rw [show 12 * (k + 1) - 2 * (k + 1) = 10 * k + 10 by omega,
          show 12 * k - 2 * k = 10 * k by omega]
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.factorial_succ]
        ring
      have hprod : (12 * (k + 1)).choose (2 * (k + 1)) *
          ((2 * k + 2) * (2 * k + 1) * ∏ j ∈ Finset.range 10, (10 * k + j + 1)) *
          ((2 * k).factorial * (12 * k - 2 * k).factorial) =
          (12 * k).choose (2 * k) * (∏ j ∈ Finset.range 12, (12 * k + j + 1)) *
          ((2 * k).factorial * (12 * k - 2 * k).factorial) := by
        calc _ = (12 * (k + 1)).choose (2 * (k + 1)) *
              ((2 * k).factorial * ((2 * k + 2) * (2 * k + 1))) *
              ((12 * k - 2 * k).factorial * ∏ j ∈ Finset.range 10, (10 * k + j + 1)) := by ring
          _ = (12 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).factorial *
              (12 * (k + 1) - 2 * (k + 1)).factorial := by rw [← h2f, ← h10f]
          _ = (12 * (k + 1)).factorial := h1
          _ = (12 * k).factorial * ∏ j ∈ Finset.range 12, (12 * k + j + 1) := h12
          _ = ((12 * k).choose (2 * k) * (2 * k).factorial * (12 * k - 2 * k).factorial) *
              ∏ j ∈ Finset.range 12, (12 * k + j + 1) := by rw [← h2]
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_right (by positivity) hprod
    -- Prove polynomial step:
    -- 6^24 * k * ((2k+2)*(2k+1)*∏_{j<10}(10k+j+1))^2 ≤ (k+1) * (5^10 * ∏_{j<12}(12k+j+1))^2
    -- Factor out (2k+2)*(2k+1) and pair each term cleanly!
    have hstep_poly :
        6 ^ 24 * k * ((2 * k + 2) * (2 * k + 1) * ∏ j ∈ Finset.range 10, (10 * k + j + 1)) ^ 2 ≤
        (k + 1) * (5 ^ 10 * ∏ j ∈ Finset.range 12, (12 * k + j + 1)) ^ 2 := by
      have hcancel_rhs : ∏ j ∈ Finset.range 12, (12 * k + j + 1) =
          (6 * (2 * k + 2)) * (6 * (2 * k + 1)) *
          ((12 * k + 1) * (12 * k + 2) * (12 * k + 3) * (12 * k + 4) * (12 * k + 5) *
           (12 * k + 7) * (12 * k + 8) * (12 * k + 9) * (12 * k + 10) * (12 * k + 11)) := by
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; ring
      have hprod10_expand : ∏ j ∈ Finset.range 10, (10 * k + j + 1) =
          (10 * k + 1) * (10 * k + 2) * (10 * k + 3) * (10 * k + 4) * (10 * k + 5) *
          (10 * k + 6) * (10 * k + 7) * (10 * k + 8) * (10 * k + 9) * (10 * k + 10) := by
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hp1 := wallis12_hp1 m
      have hp2 := wallis12_hp2 m
      have hp3 := wallis12_hp3 m
      have hp4 := wallis12_hp4 m
      have hp5 := wallis12_hp5 m
      have htele := wallis12_htele m
      have h4th := wallis12_h4th m
      -- Combine the 5 pairs into P_L * D ≤ P_R * N, telescope N / D ≤ (60k+39)/(60k+24), square, and apply h4th
      set PL := (6 * (10 * (m + 1) + 1)) * (6 * (10 * (m + 1) + 10)) *
        ((6 * (10 * (m + 1) + 2)) * (6 * (10 * (m + 1) + 9))) *
        ((6 * (10 * (m + 1) + 3)) * (6 * (10 * (m + 1) + 8))) *
        ((6 * (10 * (m + 1) + 4)) * (6 * (10 * (m + 1) + 7))) *
        ((6 * (10 * (m + 1) + 5)) * (6 * (10 * (m + 1) + 6))) with hPL_def
      set PR := (5 * (12 * (m + 1) + 1)) * (5 * (12 * (m + 1) + 11)) *
        ((5 * (12 * (m + 1) + 2)) * (5 * (12 * (m + 1) + 10))) *
        ((5 * (12 * (m + 1) + 3)) * (5 * (12 * (m + 1) + 9))) *
        ((5 * (12 * (m + 1) + 4)) * (5 * (12 * (m + 1) + 8))) *
        ((5 * (12 * (m + 1) + 5)) * (5 * (12 * (m + 1) + 7))) with hPR_def
      have h5prod : PL * ((60 * (m + 1) + 42) * (60 * (m + 1) + 32) * (60 * (m + 1) + 27) *
          (60 * (m + 1) + 24) * (60 * (m + 1) + 27)) ^ 2 ≤
          PR * ((60 * (m + 1) + 45) * (60 * (m + 1) + 35) * (60 * (m + 1) + 30) *
          (60 * (m + 1) + 27) * (60 * (m + 1) + 30)) ^ 2 := by
        have h5 : ∀ a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 c1 d1 c2 d2 c3 d3 c4 d4 c5 d5 : ℕ,
            a1 * b1 ^ 2 ≤ c1 * d1 ^ 2 → a2 * b2 ^ 2 ≤ c2 * d2 ^ 2 → a3 * b3 ^ 2 ≤ c3 * d3 ^ 2 →
            a4 * b4 ^ 2 ≤ c4 * d4 ^ 2 → a5 * b5 ^ 2 ≤ c5 * d5 ^ 2 →
            (a1 * a2 * a3 * a4 * a5) * (b1 * b2 * b3 * b4 * b5) ^ 2 ≤
            (c1 * c2 * c3 * c4 * c5) * (d1 * d2 * d3 * d4 * d5) ^ 2 := by
          intro a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 c1 d1 c2 d2 c3 d3 c4 d4 c5 d5 h1 h2 h3 h4 h5
          have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
          calc (a1 * a2 * a3 * a4 * a5) * (b1 * b2 * b3 * b4 * b5) ^ 2
              = a1 * b1 ^ 2 * (a2 * b2 ^ 2) * (a3 * b3 ^ 2) * (a4 * b4 ^ 2) * (a5 * b5 ^ 2) := by ring
            _ ≤ c1 * d1 ^ 2 * (c2 * d2 ^ 2) * (c3 * d3 ^ 2) * (c4 * d4 ^ 2) * (c5 * d5 ^ 2) := hm
            _ = (c1 * c2 * c3 * c4 * c5) * (d1 * d2 * d3 * d4 * d5) ^ 2 := by ring
        rw [hPL_def, hPR_def]
        exact h5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp2 hp3 hp4 hp5
      have hratio : PL * (60 * (m + 1) + 24) ^ 2 ≤ PR * (60 * (m + 1) + 39) ^ 2 := by
        have habstr : ∀ (A B a24 a27 a30 a32 a35 a39 a42 a45 : ℕ),
            0 < a27 → 0 < a32 → 0 < a42 →
            A * (a42 * a32 * a27 * a24 * a27) ^ 2 ≤ B * (a45 * a35 * a30 * a27 * a30) ^ 2 →
            a30 * a35 * a45 * a30 ≤ a27 * a32 * a42 * a39 →
            A * a24 ^ 2 ≤ B * a39 ^ 2 := by
          intro A B a24 a27 a30 a32 a35 a39 a42 a45 h27 h32 h42 h5 ht
          have hmul : A * a24 ^ 2 * (a27 * a32 * a42 * a27) ^ 2 ≤
              B * a39 ^ 2 * (a27 * a32 * a42 * a27) ^ 2 := by
            calc A * a24 ^ 2 * (a27 * a32 * a42 * a27) ^ 2
                = A * (a42 * a32 * a27 * a24 * a27) ^ 2 := by ring
              _ ≤ B * (a45 * a35 * a30 * a27 * a30) ^ 2 := h5
              _ = B * (a30 * a35 * a45 * a30) ^ 2 * a27 ^ 2 := by ring
              _ ≤ B * (a27 * a32 * a42 * a39) ^ 2 * a27 ^ 2 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))
              _ = B * a39 ^ 2 * (a27 * a32 * a42 * a27) ^ 2 := by ring
          exact Nat.le_of_mul_le_mul_right hmul
            (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h27 h32) h42) h27))
        exact habstr PL PR (60 * (m + 1) + 24) (60 * (m + 1) + 27) (60 * (m + 1) + 30)
          (60 * (m + 1) + 32) (60 * (m + 1) + 35) (60 * (m + 1) + 39) (60 * (m + 1) + 42)
          (60 * (m + 1) + 45) (by omega) (by omega) (by omega) h5prod htele
      have hsq : PL ^ 2 * (m + 1) ≤ PR ^ 2 * (m + 1 + 1) := by
        have habstr : ∀ (A B c24 c39 n : ℕ), 0 < c24 →
            A * c24 ^ 2 ≤ B * c39 ^ 2 → c39 ^ 4 * n ≤ c24 ^ 4 * (n + 1) →
            A ^ 2 * n ≤ B ^ 2 * (n + 1) := by
          intro A B c24 c39 n h24 hr h4
          have hmul : A ^ 2 * n * c24 ^ 4 ≤ B ^ 2 * (n + 1) * c24 ^ 4 := by
            calc A ^ 2 * n * c24 ^ 4 = (A * c24 ^ 2) ^ 2 * n := by ring
              _ ≤ (B * c39 ^ 2) ^ 2 * n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr 2)
              _ = B ^ 2 * (c39 ^ 4 * n) := by ring
              _ ≤ B ^ 2 * (c24 ^ 4 * (n + 1)) := Nat.mul_le_mul_left _ h4
              _ = B ^ 2 * (n + 1) * c24 ^ 4 := by ring
          exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos h24)
        exact habstr PL PR (60 * (m + 1) + 24) (60 * (m + 1) + 39) (m + 1) (by omega) hratio h4th
      rw [hcancel_rhs, hprod10_expand]
      have hPL_lin : 6 ^ 10 * ((10 * (m + 1) + 1) * (10 * (m + 1) + 2) * (10 * (m + 1) + 3) *
          (10 * (m + 1) + 4) * (10 * (m + 1) + 5) * (10 * (m + 1) + 6) * (10 * (m + 1) + 7) *
          (10 * (m + 1) + 8) * (10 * (m + 1) + 9) * (10 * (m + 1) + 10)) = PL := by
        rw [hPL_def]; ring
      have hPR_lin : 5 ^ 10 * ((12 * (m + 1) + 1) * (12 * (m + 1) + 2) * (12 * (m + 1) + 3) *
          (12 * (m + 1) + 4) * (12 * (m + 1) + 5) * (12 * (m + 1) + 7) * (12 * (m + 1) + 8) *
          (12 * (m + 1) + 9) * (12 * (m + 1) + 10) * (12 * (m + 1) + 11)) = PR := by
        rw [hPR_def]; ring
      have hL_fac : 6 ^ 24 * (m + 1) *
            ((2 * (m + 1) + 2) * (2 * (m + 1) + 1) *
              ((10 * (m + 1) + 1) * (10 * (m + 1) + 2) * (10 * (m + 1) + 3) * (10 * (m + 1) + 4) *
               (10 * (m + 1) + 5) * (10 * (m + 1) + 6) * (10 * (m + 1) + 7) * (10 * (m + 1) + 8) *
               (10 * (m + 1) + 9) * (10 * (m + 1) + 10))) ^ 2 =
            ((6 * (2 * (m + 1) + 2)) * (6 * (2 * (m + 1) + 1))) ^ 2 * (PL ^ 2 * (m + 1)) := by
        rw [← hPL_lin]
        set X := (10 * (m + 1) + 1) * (10 * (m + 1) + 2) * (10 * (m + 1) + 3) *
          (10 * (m + 1) + 4) * (10 * (m + 1) + 5) * (10 * (m + 1) + 6) * (10 * (m + 1) + 7) *
          (10 * (m + 1) + 8) * (10 * (m + 1) + 9) * (10 * (m + 1) + 10)
        ring
      have hR_fac : ((6 * (2 * (m + 1) + 2)) * (6 * (2 * (m + 1) + 1))) ^ 2 * (PR ^ 2 * (m + 1 + 1)) =
            (m + 1 + 1) * (5 ^ 10 * ((6 * (2 * (m + 1) + 2)) * (6 * (2 * (m + 1) + 1)) *
              ((12 * (m + 1) + 1) * (12 * (m + 1) + 2) * (12 * (m + 1) + 3) * (12 * (m + 1) + 4) *
               (12 * (m + 1) + 5) * (12 * (m + 1) + 7) * (12 * (m + 1) + 8) * (12 * (m + 1) + 9) *
               (12 * (m + 1) + 10) * (12 * (m + 1) + 11)))) ^ 2 := by
        rw [← hPR_lin]
        set Y := (12 * (m + 1) + 1) * (12 * (m + 1) + 2) * (12 * (m + 1) + 3) *
          (12 * (m + 1) + 4) * (12 * (m + 1) + 5) * (12 * (m + 1) + 7) * (12 * (m + 1) + 8) *
          (12 * (m + 1) + 9) * (12 * (m + 1) + 10) * (12 * (m + 1) + 11)
        ring
      rw [hL_fac, ← hR_fac]
      exact Nat.mul_le_mul_left _ hsq
    have hstep :
        6 ^ (24 * (k + 1)) * ((2 * k + 2) * (2 * k + 1) * ∏ j ∈ Finset.range 10, (10 * k + j + 1)) ^ 2 ≤
        (((12 * (k + 1)).choose (2 * (k + 1)) * 5 ^ (10 * (k + 1))) ^ 2 * (12 * (k + 1))) *
          ((2 * k + 2) * (2 * k + 1) * ∏ j ∈ Finset.range 10, (10 * k + j + 1)) ^ 2 := by
      calc 6 ^ (24 * (k + 1)) * ((2 * k + 2) * (2 * k + 1) * ∏ j ∈ Finset.range 10, (10 * k + j + 1)) ^ 2
          = 6 ^ 24 * 6 ^ (24 * k) * ((2 * k + 2) * (2 * k + 1) * ∏ j ∈ Finset.range 10, (10 * k + j + 1)) ^ 2 := by
            rw [show 24 * (k + 1) = 24 * k + 24 by ring, pow_add]; ring
        _ ≤ 6 ^ 24 * (((12 * k).choose (2 * k) * 5 ^ (10 * k)) ^ 2 * (12 * k)) *
              ((2 * k + 2) * (2 * k + 1) * ∏ j ∈ Finset.range 10, (10 * k + j + 1)) ^ 2 := by gcongr
        _ = 12 * ((12 * k).choose (2 * k) * 5 ^ (10 * k)) ^ 2 *
              (6 ^ 24 * k * ((2 * k + 2) * (2 * k + 1) * ∏ j ∈ Finset.range 10, (10 * k + j + 1)) ^ 2) := by ring
        _ ≤ 12 * ((12 * k).choose (2 * k) * 5 ^ (10 * k)) ^ 2 *
              ((k + 1) * (5 ^ 10 * ∏ j ∈ Finset.range 12, (12 * k + j + 1)) ^ 2) := by gcongr
        _ = (((12 * k).choose (2 * k) * ∏ j ∈ Finset.range 12, (12 * k + j + 1)) * 5 ^ (10 * (k + 1))) ^ 2 *
              (12 * (k + 1)) := by
            rw [show 10 * (k + 1) = 10 * k + 10 by ring, pow_add]; ring
        _ = (((12 * (k + 1)).choose (2 * (k + 1)) *
              ((2 * k + 2) * (2 * k + 1) * ∏ j ∈ Finset.range 10, (10 * k + j + 1))) *
              5 ^ (10 * (k + 1))) ^ 2 * (12 * (k + 1)) := by rw [← hrel]
        _ = (((12 * (k + 1)).choose (2 * (k + 1)) * 5 ^ (10 * (k + 1))) ^ 2 * (12 * (k + 1))) *
              ((2 * k + 2) * (2 * k + 1) * ∏ j ∈ Finset.range 10, (10 * k + j + 1)) ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right hstep
      (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
        (Finset.prod_pos fun _ _ => by omega)))

/-- For all `n ≥ 96`, letting `m = n / 12` (`m ≥ 8`), `kc1 = 2 * m`, `r1 = n - kc1`:
`9 * 6^(2*n) ≤ (C(n, kc1) * 5^r1)^2 * 16 * (12 * m)`. -/
lemma choose_c1_kc1_wallis (n : ℕ) (hn : 96 ≤ n) :
    9 * 6 ^ (2 * n) ≤ (n.choose (2 * (n / 12)) * 5 ^ (n - 2 * (n / 12))) ^ 2 * 16 * (12 * (n / 12)) := by
  set m := n / 12
  set d := n % 12
  have hm8 : 8 ≤ m := by omega
  have hd11 : d ≤ 11 := by omega
  have hnd : n = 12 * m + d := by omega
  have hsub : n - 2 * m = 10 * m + d := by omega
  -- Step 1: 4 * C(12*m + d, 2*m) * 5^d ≥ 3 * C(12*m, 2*m) * 6^d (induction on d ≤ 11 with m ≥ 8)
  -- Actually by single-step bound: C(12*m + j + 1, 2*m) * (10*m + j + 1) = C(12*m + j, 2*m) * (12*m + j + 1),
  -- and 5 * (12*m + j + 1) * 41 ≥ 6 * (10*m + j + 1) * 40? Check: (60m+5j+5)*41 vs (60m+6j+6)*40:
  -- 60m + 205j + 205 - 240j - 240 = 60m - 35j - 35 ≥ 480 - 385 = 95 ≥ 0 for j ≤ 10, m ≥ 8!!
  -- And (40/41)^11 = 0.762 > 3/4 = 0.75!!
  have hstep_d : ∀ t ≤ 11,
      40 ^ t * ((12 * m).choose (2 * m) * 6 ^ t) ≤
      41 ^ t * ((12 * m + t).choose (2 * m) * 5 ^ t) := by
    intro t ht
    induction t with
    | zero => simp
    | succ j ih =>
      have hj10 : j ≤ 10 := by omega
      have hrec : (12 * m + j + 1).choose (2 * m) * (10 * m + j + 1) =
          (12 * m + j).choose (2 * m) * (12 * m + j + 1) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 12 * m + j + 1 by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 12 * m + j by omega)
        have hsub1 : 12 * m + j + 1 - 2 * m = 10 * m + j + 1 := by omega
        have hsub2 : 12 * m + j - 2 * m = 10 * m + j := by omega
        rw [hsub1, Nat.factorial_succ (10 * m + j), Nat.factorial_succ (12 * m + j)] at h1
        rw [hsub2] at h2
        have hprod : (12 * m + j + 1).choose (2 * m) * (10 * m + j + 1) *
            ((2 * m).factorial * (10 * m + j).factorial) =
            (12 * m + j).choose (2 * m) * (12 * m + j + 1) *
            ((2 * m).factorial * (10 * m + j).factorial) := by
          calc _ = (12 * m + j + 1).choose (2 * m) * (2 * m).factorial *
                ((10 * m + j + 1) * (10 * m + j).factorial) := by ring
            _ = (12 * m + j + 1) * (12 * m + j).factorial := h1
            _ = (12 * m + j + 1) * ((12 * m + j).choose (2 * m) * (2 * m).factorial *
                (10 * m + j).factorial) := by rw [← h2]
            _ = _ := by ring
        exact Nat.eq_of_mul_eq_mul_right (by positivity) hprod
      have hlin : 40 * (6 * (10 * m + j + 1)) ≤ 41 * (5 * (12 * m + j + 1)) := by omega
      have hmul : 40 ^ (j + 1) * ((12 * m).choose (2 * m) * 6 ^ (j + 1)) * (10 * m + j + 1) ≤
          41 ^ (j + 1) * ((12 * m + (j + 1)).choose (2 * m) * 5 ^ (j + 1)) * (10 * m + j + 1) := by
        calc 40 ^ (j + 1) * ((12 * m).choose (2 * m) * 6 ^ (j + 1)) * (10 * m + j + 1)
            = (40 ^ j * ((12 * m).choose (2 * m) * 6 ^ j)) * (40 * (6 * (10 * m + j + 1))) := by
              rw [pow_succ, pow_succ]; ring
          _ ≤ (41 ^ j * ((12 * m + j).choose (2 * m) * 5 ^ j)) * (41 * (5 * (12 * m + j + 1))) :=
              Nat.mul_le_mul (ih (by omega)) hlin
          _ = 41 ^ (j + 1) * ((12 * m + j).choose (2 * m) * (12 * m + j + 1)) * 5 ^ (j + 1) := by
              rw [pow_succ, pow_succ]; ring
          _ = 41 ^ (j + 1) * ((12 * m + j + 1).choose (2 * m) * (10 * m + j + 1)) * 5 ^ (j + 1) := by
              rw [← hrec]
          _ = _ := by rw [add_assoc (12 * m) j 1]; ring
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have h43 : 3 * 41 ^ d ≤ 4 * 40 ^ d := by
    have hpow : 3 * 41 ^ 11 ≤ 4 * 40 ^ 11 := by norm_num
    have hmul : 3 * 41 ^ d * 41 ^ (11 - d) ≤ 4 * 40 ^ d * 41 ^ (11 - d) := by
      calc 3 * 41 ^ d * 41 ^ (11 - d) = 3 * 41 ^ 11 := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hd11]
        _ ≤ 4 * 40 ^ 11 := hpow
        _ = 4 * 40 ^ d * 40 ^ (11 - d) := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hd11]
        _ ≤ 4 * 40 ^ d * 41 ^ (11 - d) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hshift : 3 * ((12 * m).choose (2 * m) * 6 ^ d) ≤ 4 * ((12 * m + d).choose (2 * m) * 5 ^ d) := by
    have hmul : 3 * ((12 * m).choose (2 * m) * 6 ^ d) * 41 ^ d ≤
        4 * ((12 * m + d).choose (2 * m) * 5 ^ d) * 41 ^ d := by
      calc 3 * ((12 * m).choose (2 * m) * 6 ^ d) * 41 ^ d
          = (3 * 41 ^ d) * ((12 * m).choose (2 * m) * 6 ^ d) := by ring
        _ ≤ (4 * 40 ^ d) * ((12 * m).choose (2 * m) * 6 ^ d) := Nat.mul_le_mul_right _ h43
        _ = 4 * (40 ^ d * ((12 * m).choose (2 * m) * 6 ^ d)) := by ring
        _ ≤ 4 * (41 ^ d * ((12 * m + d).choose (2 * m) * 5 ^ d)) := Nat.mul_le_mul_left 4 (hstep_d d hd11)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hwall := choose_12m_2m_wallis m (by omega)
  rw [hsub, hnd]
  calc 9 * 6 ^ (2 * (12 * m + d))
      = 9 * 6 ^ (24 * m) * (6 ^ d) ^ 2 := by
        rw [show 2 * (12 * m + d) = 24 * m + 2 * d by ring, pow_add, pow_mul]; ring
    _ ≤ 9 * (((12 * m).choose (2 * m) * 5 ^ (10 * m)) ^ 2 * (12 * m)) * (6 ^ d) ^ 2 := by gcongr
    _ = (3 * ((12 * m).choose (2 * m) * 6 ^ d)) ^ 2 * (5 ^ (10 * m)) ^ 2 * (12 * m) := by ring
    _ ≤ (4 * ((12 * m + d).choose (2 * m) * 5 ^ d)) ^ 2 * (5 ^ (10 * m)) ^ 2 * (12 * m) := by gcongr
    _ = ((12 * m + d).choose (2 * m) * 5 ^ (10 * m + d)) ^ 2 * 16 * (12 * m) := by
        rw [pow_add]; ring

/-- For all `0 ≤ k ≤ n/2`, `2^k ≤ C(n, k)`. -/
lemma two_pow_le_choose_of_two_mul_le {n k : ℕ} (hk : 2 * k ≤ n) : 2 ^ k ≤ n.choose k := by
  have hdesc : 2 ^ k * k.factorial ≤ n.descFactorial k := by
    have hprod1 : 2 ^ k * k.factorial = ∏ i ∈ Finset.range k, (2 * (i + 1)) := by
      have hfac : k.factorial = ∏ i ∈ Finset.range k, (i + 1) := by
        rw [← Nat.one_ascFactorial, Nat.ascFactorial_eq_prod_range]
        exact Finset.prod_congr rfl fun _ _ => Nat.add_comm _ _
      rw [hfac, show (2 : ℕ) ^ k = ∏ _i ∈ Finset.range k, 2 by simp, ← Finset.prod_mul_distrib]
    rw [hprod1, Nat.descFactorial_eq_prod_range]
    have hrev : ∏ i ∈ Finset.range k, (n - i) = ∏ i ∈ Finset.range k, (n - (k - 1 - i)) := by
      refine Finset.prod_bij (fun i _ => k - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro b hb; rw [Finset.mem_range] at hb
        exact ⟨k - 1 - b, Finset.mem_range.2 (by omega), by omega⟩
      · intro i hi; rw [Finset.mem_range] at hi; congr 1; omega
    rw [hrev]
    refine Finset.prod_le_prod fun i hi => ?_
    have hi' : i < k := Finset.mem_range.1 hi
    omega
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial] at hdesc
  exact Nat.le_of_mul_le_mul_right hdesc (Nat.factorial_pos k)

/-- Universal lower bound on `C(n, k) * 2^k` for ALL `k ≤ n`:
- if `2 * k ≤ n`, `4 ^ k ≤ C(n, k) * 2 ^ k`;
- if `n < 2 * k`, `2 ^ n ≤ C(n, k) * 2 ^ k`. -/
lemma choose_mul_two_pow_lower {n k : ℕ} (hk : k ≤ n) :
    (2 * k ≤ n → 4 ^ k ≤ n.choose k * 2 ^ k) ∧
    (n < 2 * k → 2 ^ n ≤ n.choose k * 2 ^ k) := by
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · calc 4 ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; rfl
      _ ≤ n.choose k * 2 ^ k := Nat.mul_le_mul_right _ (two_pow_le_choose_of_two_mul_le h1)
  · rw [← Nat.choose_symm hk]
    calc 2 ^ n = 2 ^ (n - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
      _ ≤ n.choose (n - k) * 2 ^ k :=
        Nat.mul_le_mul_right _ (two_pow_le_choose_of_two_mul_le (by omega))

/-- For all `c2 ≤ 23`, `3 ^ c2 ≤ 34 * (C(c2, 2*(c2/3)) * C(2*(c2/3), c2/3))`. -/
lemma three_pow_le_trinom_34 (c2 : ℕ) (hc2 : c2 ≤ 23) :
    3 ^ c2 ≤ 34 * (c2.choose (2 * (c2 / 3)) * (2 * (c2 / 3)).choose (c2 / 3)) := by
  interval_cases c2 <;> norm_num [Nat.choose]

/-! ### Part 5: Explicit 3-Level Representation Sets (`rootReps274`, `midReps274`, `rootRepsEMid32`) -/

/-- Sign of an integer: `1` if `z > 0`, `-1` if `z < 0`, `0` if `z = 0`. -/
def intSgn (z : ℤ) : ℤ :=
  if 0 < z then 1 else if z < 0 then -1 else 0

lemma intSgn_mul_natAbs (z : ℤ) : intSgn z * (z.natAbs : ℤ) = z := by
  unfold intSgn
  split_ifs with h1 h2
  · rw [one_mul]; omega
  · rw [neg_one_mul]; omega
  · omega

lemma intSgn_natAbs {z : ℤ} (hz : z ≠ 0) : (intSgn z).natAbs = 1 := by
  unfold intSgn
  split_ifs with h1 h2 <;> simp_all
  omega

lemma intSgn_ne_zero {z : ℤ} (hz : z ≠ 0) : intSgn z ≠ 0 := by
  have := intSgn_natAbs hz; omega

lemma sum_countAbs_le3 {m : ℕ} (x : Fin m → ℤ) (hx : ∀ i, (x i).natAbs ≤ 3) :
    countAbs x 0 + countAbs x 1 + countAbs x 2 + countAbs x 3 = m := by
  have hpart : (Finset.univ : Finset (Fin m)) =
      fiberAbs x 0 ∪ fiberAbs x 1 ∪ fiberAbs x 2 ∪ fiberAbs x 3 := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, fiberAbs, Finset.mem_filter, true_and, true_iff]
    have := hx i; omega
  have hd : ∀ a b, a ≠ b → Disjoint (fiberAbs x a) (fiberAbs x b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro i ha hb
    exact hab ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨hd 0 3 (by decide), hd 1 3 (by decide)⟩, hd 2 3 (by decide)⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.2
      ⟨hd 0 2 (by decide), hd 1 2 (by decide)⟩),
    Finset.card_union_of_disjoint (hd 0 1 (by decide))] at hcard
  simpa [card_fiberAbs] using hcard.symm

lemma l1Norm_eq_counts_le3 {m : ℕ} (x : Fin m → ℤ) (hx : ∀ i, (x i).natAbs ≤ 3) :
    l1Norm x = countAbs x 1 + 2 * countAbs x 2 + 3 * countAbs x 3 := by
  have h1 : ∀ i : Fin m, (x i).natAbs =
      (if (x i).natAbs = 1 then 1 else 0) +
      (if (x i).natAbs = 2 then 2 else 0) +
      (if (x i).natAbs = 3 then 3 else 0) := by
    intro i; have := hx i; interval_cases (x i).natAbs <;> simp
  calc l1Norm x = ∑ i : Fin m, ((if (x i).natAbs = 1 then 1 else 0) +
          (if (x i).natAbs = 2 then 2 else 0) + (if (x i).natAbs = 3 then 3 else 0)) :=
        Finset.sum_congr rfl fun i _ => h1 i
    _ = countAbs x 1 * 1 + countAbs x 2 * 2 + countAbs x 3 * 3 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, smul_eq_mul]; rfl
    _ = countAbs x 1 + 2 * countAbs x 2 + 3 * countAbs x 3 := by ring

lemma sum_countAbs_le2 {m : ℕ} (w : Fin m → ℤ) (hw : ∀ i, (w i).natAbs ≤ 2) :
    countAbs w 0 + countAbs w 1 + countAbs w 2 = m := by
  have h3 : countAbs w 3 = 0 := by
    rw [countAbs, fiberAbs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; have := hw i; omega
  have := sum_countAbs_le3 w (fun i => le_trans (hw i) (by decide))
  omega

/-! #### 5A: Level-1 `midReps274` (`w = u1 + u2`, `u1, u2 ∈ leaf274`) -/

/-- Level-1 representation set `midReps274 w`: splits a `[-2, 2]^{274}` vector `w` as `u1 + u2`
with `u1, u2 ∈ leaf274`, splitting all `±2` into `(±1, ±1)`, half of `±1` to each side, and
exactly `17` zeros into `(+1, -1)` or `(-1, +1)`. -/
noncomputable def midReps274 (w : Fin 274 → ℤ) : Finset ((Fin 274 → ℤ) × (Fin 274 → ℤ)) :=
  let J1 := fiberAbs w 1
  let J0 := fiberAbs w 0
  ((J1.powersetCard (J1.card / 2)) ×ˢ zeroSplitSet J0 17).image fun ⟨S1, f0⟩ =>
    let u1 : Fin 274 → ℤ := fun i =>
      if (w i).natAbs = 2 then intSgn (w i)
      else if (w i).natAbs = 1 then (if i ∈ S1 then 0 else w i)
      else f0 i
    let u2 : Fin 274 → ℤ := fun i =>
      if (w i).natAbs = 2 then intSgn (w i)
      else if (w i).natAbs = 1 then (if i ∈ S1 then w i else 0)
      else -f0 i
    (u1, u2)

/-- Every `(u1, u2) ∈ midReps274 w` sums to `w` and lies in `leaf274 × leaf274`
whenever `w` has `|w i| ≤ 2` and `w2 + (w1 + 1)/2 + 17 ≤ 123`. -/
lemma mem_midReps274_spec {w : Fin 274 → ℤ}
    (hw2 : ∀ i, (w i).natAbs ≤ 2)
    (hwt : countAbs w 2 + (countAbs w 1 + 1) / 2 + 17 ≤ 123)
    {u1 u2 : Fin 274 → ℤ} (hmem : (u1, u2) ∈ midReps274 w) :
    u1 + u2 = w ∧ u1 ∈ leaf274 ∧ u2 ∈ leaf274 := by
  obtain ⟨⟨S1, f0⟩, hp, hpair⟩ := Finset.mem_image.1 hmem
  obtain ⟨hS1, hf0⟩ := Finset.mem_product.1 hp
  obtain ⟨hS1sub, hS1card⟩ := Finset.mem_powersetCard.1 hS1
  obtain ⟨hf0_out, hf0_abs, hf0_card⟩ := mem_zeroSplitSet hf0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  have hsum : (fun i =>
      (if (w i).natAbs = 2 then intSgn (w i)
       else if (w i).natAbs = 1 then (if i ∈ S1 then 0 else w i) else f0 i) +
      (if (w i).natAbs = 2 then intSgn (w i)
       else if (w i).natAbs = 1 then (if i ∈ S1 then w i else 0) else -f0 i)) = w := by
    funext i
    have hwi := hw2 i
    interval_cases h : (w i).natAbs
    · simp only [show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, add_neg_cancel]
      exact (Int.natAbs_eq_zero.1 h).symm
    · simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
      split_ifs <;> ring
    · simp only [↓reduceIte]
      have hs := intSgn_mul_natAbs (w i)
      rw [h] at hs
      norm_num at hs
      linarith
  have h_abs1 : ∀ i, (if (w i).natAbs = 2 then intSgn (w i)
      else if (w i).natAbs = 1 then (if i ∈ S1 then 0 else w i) else f0 i).natAbs ≤ 1 := by
    intro i
    split_ifs with h2 h1
    · rw [intSgn_natAbs (by omega)]
    · simp
    · omega
    · exact hf0_abs i
  have h_abs2 : ∀ i, (if (w i).natAbs = 2 then intSgn (w i)
      else if (w i).natAbs = 1 then (if i ∈ S1 then w i else 0) else -f0 i).natAbs ≤ 1 := by
    intro i
    split_ifs with h2 h1
    · rw [intSgn_natAbs (by omega)]
    · omega
    · simp
    · rw [Int.natAbs_neg]; exact hf0_abs i
  have hwt1 : hammingWt (fun i =>
      if (w i).natAbs = 2 then intSgn (w i)
      else if (w i).natAbs = 1 then (if i ∈ S1 then 0 else w i) else f0 i) ≤ 123 := by
    have hsub : (Finset.univ.filter fun i : Fin 274 =>
        (if (w i).natAbs = 2 then intSgn (w i)
         else if (w i).natAbs = 1 then (if i ∈ S1 then 0 else w i) else f0 i) ≠ 0) ⊆
        fiberAbs w 2 ∪ (fiberAbs w 1 \ S1) ∪ (fiberAbs w 0).filter (fun i => f0 i ≠ 0) := by
      intro i hi
      have hne := (Finset.mem_filter.1 hi).2
      have hwi := hw2 i
      interval_cases h : (w i).natAbs
      · simp only [show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hne
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, hne⟩)
      · simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hne
        have hni : i ∉ S1 := by intro hS; simp [hS] at hne
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, hni⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (fiberAbs w 2 ∪ (fiberAbs w 1 \ S1))
      ((fiberAbs w 0).filter fun i => f0 i ≠ 0)
    have hc3 := Finset.card_union_le (fiberAbs w 2) (fiberAbs w 1 \ S1)
    have hsdiff : (fiberAbs w 1 \ S1).card = countAbs w 1 - countAbs w 1 / 2 := by
      rw [Finset.card_sdiff_of_subset hS1sub, hS1card, card_fiberAbs]
    rw [hf0_card] at hc2
    rw [card_fiberAbs, hsdiff] at hc3
    have htot : (Finset.univ.filter fun i : Fin 274 =>
        (if (w i).natAbs = 2 then intSgn (w i)
         else if (w i).natAbs = 1 then (if i ∈ S1 then 0 else w i) else f0 i) ≠ 0).card ≤
        countAbs w 2 + (countAbs w 1 - countAbs w 1 / 2) + 17 := by
      exact hc1.trans (hc2.trans (Nat.add_le_add_right hc3 17))
    exact htot.trans (by omega)
  have hwt2 : hammingWt (fun i =>
      if (w i).natAbs = 2 then intSgn (w i)
      else if (w i).natAbs = 1 then (if i ∈ S1 then w i else 0) else -f0 i) ≤ 123 := by
    have hsub : (Finset.univ.filter fun i : Fin 274 =>
        (if (w i).natAbs = 2 then intSgn (w i)
         else if (w i).natAbs = 1 then (if i ∈ S1 then w i else 0) else -f0 i) ≠ 0) ⊆
        fiberAbs w 2 ∪ S1 ∪ (fiberAbs w 0).filter (fun i => f0 i ≠ 0) := by
      intro i hi
      have hne := (Finset.mem_filter.1 hi).2
      have hwi := hw2 i
      interval_cases h : (w i).natAbs
      · simp only [show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
          neg_ne_zero] at hne
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, hne⟩)
      · simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hne
        have hiS : i ∈ S1 := by by_contra hni; simp [hni] at hne
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hiS)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (fiberAbs w 2 ∪ S1) ((fiberAbs w 0).filter fun i => f0 i ≠ 0)
    have hc3 := Finset.card_union_le (fiberAbs w 2) S1
    rw [hf0_card] at hc2
    rw [card_fiberAbs, hS1card, card_fiberAbs] at hc3
    have htot : (Finset.univ.filter fun i : Fin 274 =>
        (if (w i).natAbs = 2 then intSgn (w i)
         else if (w i).natAbs = 1 then (if i ∈ S1 then w i else 0) else -f0 i) ≠ 0).card ≤
        countAbs w 2 + countAbs w 1 / 2 + 17 :=
      hc1.trans (hc2.trans (Nat.add_le_add_right hc3 17))
    exact htot.trans (by omega)
  refine ⟨hsum, ?_, ?_⟩
  · rw [mem_leafSet_abs]; exact ⟨h_abs1, hwt1⟩
  · rw [mem_leafSet_abs]; exact ⟨h_abs2, hwt2⟩

/-- Exact cardinality of `midReps274 w` whenever `∀ i, |w i| ≤ 2`. -/
lemma card_midReps274 {w : Fin 274 → ℤ} (_hw2 : ∀ i, (w i).natAbs ≤ 2) :
    (midReps274 w).card = (countAbs w 1).choose (countAbs w 1 / 2) * (countAbs w 0).choose 17 * 2 ^ 17 := by
  unfold midReps274
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_powersetCard, card_zeroSplitSet, card_fiberAbs, card_fiberAbs]
    ring
  · intro ⟨S₁, f₁⟩ h1 ⟨S₂, f₂⟩ h2 heq
    have hS1sub := (Finset.mem_powersetCard.1 (Finset.mem_product.1 h1).1).1
    have hS2sub := (Finset.mem_powersetCard.1 (Finset.mem_product.1 h2).1).1
    have hf1_out := (mem_zeroSplitSet (Finset.mem_product.1 h1).2).1
    have hf2_out := (mem_zeroSplitSet (Finset.mem_product.1 h2).2).1
    dsimp only at hf1_out hf2_out
    have hfst := congrArg Prod.fst heq
    have hS_eq : S₁ = S₂ := by
      ext i
      constructor <;> intro hi
      · have hw1 : (w i).natAbs = 1 := (Finset.mem_filter.1 (hS1sub hi)).2
        have hfi := congrFun hfst i
        simp only [hw1, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, hi] at hfi
        by_contra hni
        simp only [hni, ↓reduceIte] at hfi
        omega
      · have hw1 : (w i).natAbs = 1 := (Finset.mem_filter.1 (hS2sub hi)).2
        have hfi := congrFun hfst i
        simp only [hw1, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, hi] at hfi
        by_contra hni
        simp only [hni, ↓reduceIte] at hfi
        omega
    have hf_eq : f₁ = f₂ := by
      funext i
      by_cases h0 : (w i).natAbs = 0
      · have hfi := congrFun hfst i
        simpa only [h0, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] using hfi
      · have hni : i ∉ fiberAbs w 0 := by
          simp only [fiberAbs, Finset.mem_filter, Finset.mem_univ, true_and]; exact h0
        rw [hf1_out i hni, hf2_out i hni]
    exact Prod.ext hS_eq hf_eq

/-- Numerical lower bound: for any `w` with `|w i| ≤ 2`, `136 ≤ countAbs w 1`, `100 ≤ countAbs w 0`,
`(midReps274 w).card ≥ 3329 ^ 18`. -/
theorem card_midReps274_ge {w : Fin 274 → ℤ}
    (hw2 : ∀ i, (w i).natAbs ≤ 2)
    (hw1 : 136 ≤ countAbs w 1)
    (hw0 : 100 ≤ countAbs w 0) :
    3329 ^ 18 ≤ (midReps274 w).card := by
  rw [card_midReps274 hw2]
  set C136 := (136).choose 68 with hC136_def
  have h1 : C136 ≤ (countAbs w 1).choose (countAbs w 1 / 2) :=
    choose_half_mono hw1
  have h0 : (100).choose 17 ≤ (countAbs w 0).choose 17 :=
    Nat.choose_le_choose 17 hw0
  have hc100 : (100).choose 17 = 6650134872937201800 := by
    have hdesc : (100).choose 17 * Nat.factorial 17 = (100).descFactorial 17 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have hnum : (100).descFactorial 17 = 6650134872937201800 * Nat.factorial 17 := by
      rw [Nat.descFactorial_eq_prod_range]
      norm_num [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos 17) (hdesc.trans hnum)
  have hwall : 4 ^ 136 ≤ C136 ^ 2 * 274 := by
    simpa [hC136_def] using choose_half_sq_mul_ge 136
  have hnum : (3329 ^ 18) ^ 2 * 274 ≤ 4 ^ 136 * (6650134872937201800 * 2 ^ 17) ^ 2 := by norm_num
  have hsq : (3329 ^ 18) ^ 2 * 274 ≤ (C136 * (100).choose 17 * 2 ^ 17) ^ 2 * 274 := by
    rw [hc100]
    calc (3329 ^ 18) ^ 2 * 274
        ≤ 4 ^ 136 * (6650134872937201800 * 2 ^ 17) ^ 2 := hnum
      _ ≤ (C136 ^ 2 * 274) * (6650134872937201800 * 2 ^ 17) ^ 2 :=
          Nat.mul_le_mul_right _ hwall
      _ = (C136 * 6650134872937201800 * 2 ^ 17) ^ 2 * 274 := by ring
  have hbase : 3329 ^ 18 ≤ C136 * (100).choose 17 * 2 ^ 17 := by
    have h2 : (3329 ^ 18) ^ 2 ≤ (C136 * (100).choose 17 * 2 ^ 17) ^ 2 :=
      Nat.le_of_mul_le_mul_right hsq (by decide)
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).1 h2
  exact hbase.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h0))

/-! #### 5B: Level-2 `rootReps274` (`x = wL + wR`, both feeding `midReps274`) -/

/-- Level-2 representation set `rootReps274 x` on a 274-coordinate half `x`.
Splits every coordinate of `x` across disjoint fibers `I3, I2, I1, I0`:
- `I3`: `c3 / 2` to `(2*sgn, sgn)`, rest to `(sgn, 2*sgn)`.
- `I2`: `c2 / 2` to `(sgn, sgn)`; of remaining `k20`, `k20 / 2` to `(2*sgn, 0)`, rest to `(0, 2*sgn)`.
- `I1`: `kc1 = 2*(c1/12)` split half `(2*sgn, -sgn)` half `(-sgn, 2*sgn)`;
  remaining `r1` split `r1 / 2` to `(sgn, 0)`, rest to `(0, sgn)`.
- `I0`: `c0 / 2` to `(±1, ∓1)`, rest `(0, 0)`. -/
noncomputable def rootReps274 (x : Fin 274 → ℤ) : Finset ((Fin 274 → ℤ) × (Fin 274 → ℤ)) :=
  let I3 := fiberAbs x 3
  let I2 := fiberAbs x 2
  let I1 := fiberAbs x 1
  let I0 := fiberAbs x 0
  let D3 := I3.powersetCard (I3.card / 2)
  let D2 := (I2.powersetCard (I2.card / 2)).sigma fun S2_11 =>
    (I2 \ S2_11).powersetCard ((I2.card - I2.card / 2) / 2)
  let D1 := (I1.powersetCard (2 * (I1.card / 12))).sigma fun S1_c =>
    (S1_c.powersetCard (I1.card / 12)) ×ˢ
    ((I1 \ S1_c).powersetCard ((I1.card - 2 * (I1.card / 12)) / 2))
  let D0 := zeroSplitSet I0 (I0.card / 2)
  (D3 ×ˢ D2 ×ˢ D1 ×ˢ D0).image fun ⟨S3, ⟨S2_11, S2_20⟩, ⟨S1_c, ⟨S1_cL, S1_rL⟩⟩, f0⟩ =>
    let wL : Fin 274 → ℤ := fun i =>
      if (x i).natAbs = 3 then (if i ∈ S3 then 2 * intSgn (x i) else intSgn (x i))
      else if (x i).natAbs = 2 then
        (if i ∈ S2_11 then intSgn (x i) else if i ∈ S2_20 then 2 * intSgn (x i) else 0)
      else if (x i).natAbs = 1 then
        (if i ∈ S1_c then (if i ∈ S1_cL then 2 * x i else -x i)
         else (if i ∈ S1_rL then x i else 0))
      else f0 i
    let wR : Fin 274 → ℤ := fun i =>
      if (x i).natAbs = 3 then (if i ∈ S3 then intSgn (x i) else 2 * intSgn (x i))
      else if (x i).natAbs = 2 then
        (if i ∈ S2_11 then intSgn (x i) else if i ∈ S2_20 then 0 else 2 * intSgn (x i))
      else if (x i).natAbs = 1 then
        (if i ∈ S1_c then (if i ∈ S1_cL then -x i else 2 * x i)
         else (if i ∈ S1_rL then 0 else x i))
      else -f0 i
    (wL, wR)

private lemma rr_q3_1 (n : ℕ) : 2 * (n - n / 2) ≥ n := by omega
private lemma rr_q3_2 (n : ℕ) : 2 * (n / 2) + 1 ≥ n := by omega
private lemma rr_q3_3 (n : ℕ) : 2 * (n / 2) ≤ n := by omega
private lemma rr_q3_4 (n : ℕ) : n - n / 2 + n / 2 = n := by omega
private lemma rr_q2_L12 (n : ℕ) : 12 * (n / 2 + (n - n / 2) / 2) ≤ 9 * n := by omega
private lemma rr_q1_L12 (n : ℕ) : 12 * (2 * (n / 12) - n / 12 + (n - 2 * (n / 12)) / 2 + n / 12) ≤ 7 * n := by omega
private lemma rr_q2_R12 (n : ℕ) : 12 * (n / 2 + (n - n / 2 - (n - n / 2) / 2)) ≤ 9 * n + 6 := by omega
private lemma rr_q1_R12 (n : ℕ) : 12 * (n / 12 + (n - 2 * (n / 12) - (n - 2 * (n / 12)) / 2) + (2 * (n / 12) - n / 12)) ≤ 7 * n + 5 := by omega
private lemma rr_q3_L21 (n : ℕ) : 6 * (2 * (n / 2) + (n - n / 2)) ≤ 9 * n := by omega
private lemma rr_q2_L21 (n : ℕ) : 6 * (2 * ((n - n / 2) / 2) + n / 2) ≤ 6 * n := by omega
private lemma rr_q1_L21 (n : ℕ) : 6 * (2 * (n / 12) + (2 * (n / 12) - n / 12) + (n - 2 * (n / 12)) / 2) ≤ 4 * n := by omega
private lemma rr_q3_R21 (n : ℕ) : 6 * (2 * (n - n / 2) + n / 2) ≤ 9 * n + 3 := by omega
private lemma rr_q2_R21 (n : ℕ) : 6 * (2 * (n - n / 2 - (n - n / 2) / 2) + n / 2) ≤ 6 * n + 6 := by omega
private lemma rr_q1_R21 (n : ℕ) : 6 * (2 * (2 * (n / 12) - n / 12) + n / 12 + (n - 2 * (n / 12) - (n - 2 * (n / 12)) / 2)) ≤ 4 * n + 2 := by omega
private lemma rr_q1_L1 (n : ℕ) : 2 * ((2 * (n / 12) - n / 12) + (n - 2 * (n / 12)) / 2) + 1 ≥ n := by omega
private lemma rr_q1_R1 (n : ℕ) : 2 * (n / 12 + (n - 2 * (n / 12) - (n - 2 * (n / 12)) / 2)) ≥ n := by omega
private lemma rr_half_le (a b : ℕ) (h : 2 * a + b ≤ 212) : a + (b + 1) / 2 + 17 ≤ 123 := by omega

private lemma rootReps274_arith (c0 c1 c2 c3 L0 L1 L2 R0 R1 R2 : ℕ)
    (_hc0 : 59 ≤ c0) (hc1 : 100 ≤ c1) (_hc2 : c2 ≤ 76) (hc3 : c3 ≤ 22)
    (hsum_c : c0 + c1 + c2 + c3 = 274) (hL1_c : c1 + 2 * c2 + 3 * c3 ≤ 305)
    (hL2_card : L2 = c3 / 2 + (c2 - c2 / 2) / 2 + c1 / 12)
    (hL1_card : L1 = (c3 - c3 / 2) + c2 / 2 + (2 * (c1 / 12) - c1 / 12) + (c1 - 2 * (c1 / 12)) / 2 + c0 / 2)
    (hL0 : L0 + L1 + L2 = 274)
    (hR2_card : R2 = (c3 - c3 / 2) + ((c2 - c2 / 2) - (c2 - c2 / 2) / 2) + (2 * (c1 / 12) - c1 / 12))
    (hR1_card : R1 = c3 / 2 + c2 / 2 + c1 / 12 + ((c1 - 2 * (c1 / 12)) - (c1 - 2 * (c1 / 12)) / 2) + c0 / 2)
    (hR0 : R0 + R1 + R2 = 274) :
    (136 ≤ L1 ∧ 100 ≤ L0 ∧ L2 + (L1 + 1) / 2 + 17 ≤ 123) ∧
    (136 ≤ R1 ∧ 100 ≤ R0 ∧ R2 + (R1 + 1) / 2 + 17 ≤ 123) := by
  have hL1_ge : 136 ≤ L1 := by
    have h1 := rr_q3_1 c3; have h2 := rr_q3_2 c2; have h3 := rr_q1_L1 c1; have h4 := rr_q3_2 c0
    linarith
  have hR1_ge : 136 ≤ R1 := by
    have h1 := rr_q3_2 c3; have h2 := rr_q3_2 c2; have h3 := rr_q1_R1 c1; have h4 := rr_q3_2 c0
    linarith
  have hL12 : L1 + L2 ≤ 174 := by
    have h3 := rr_q3_4 c3; have h2 := rr_q2_L12 c2; have h1 := rr_q1_L12 c1; have h0 := rr_q3_3 c0
    have hmul : 12 * (L1 + L2) ≤ 2091 := by linarith
    linarith
  have hR12 : R1 + R2 ≤ 174 := by
    have h3 := rr_q3_4 c3; have h2 := rr_q2_R12 c2; have h1 := rr_q1_R12 c1; have h0 := rr_q3_3 c0
    have hmul : 12 * (R1 + R2) ≤ 2095 := by linarith
    linarith
  have hL21 : 2 * L2 + L1 ≤ 212 := by
    have h3 := rr_q3_L21 c3; have h2 := rr_q2_L21 c2; have h1 := rr_q1_L21 c1; have h0 := rr_q3_3 c0
    have hmul : 6 * (2 * L2 + L1) ≤ 1262 := by linarith
    linarith
  have hR21 : 2 * R2 + R1 ≤ 212 := by
    have h3 := rr_q3_R21 c3; have h2 := rr_q2_R21 c2; have h1 := rr_q1_R21 c1; have h0 := rr_q3_3 c0
    have hmul : 6 * (2 * R2 + R1) ≤ 1273 := by linarith
    linarith
  exact ⟨⟨hL1_ge, by linarith, rr_half_le L2 L1 hL21⟩, ⟨hR1_ge, by linarith, rr_half_le R2 R1 hR21⟩⟩

/-- Structural specification of every `(wL, wR) ∈ rootReps274 x` when `TypicalHalf274 x`:
`wL + wR = x`, and BOTH `wL` and `wR` satisfy the exact preconditions of `mem_midReps274_spec`
and `card_midReps274_ge`! -/
lemma mem_rootReps274_spec {x : Fin 274 → ℤ} (hx : TypicalHalf274 x)
    {wL wR : Fin 274 → ℤ} (hmem : (wL, wR) ∈ rootReps274 x) :
    wL + wR = x ∧
    ((∀ i, (wL i).natAbs ≤ 2) ∧ 136 ≤ countAbs wL 1 ∧ 100 ≤ countAbs wL 0 ∧
      countAbs wL 2 + (countAbs wL 1 + 1) / 2 + 17 ≤ 123) ∧
    ((∀ i, (wR i).natAbs ≤ 2) ∧ 136 ≤ countAbs wR 1 ∧ 100 ≤ countAbs wR 0 ∧
      countAbs wR 2 + (countAbs wR 1 + 1) / 2 + 17 ≤ 123) := by
  obtain ⟨hx3, hc0, hc1, hc2, hc3, hL1⟩ := hx
  obtain ⟨⟨S3, ⟨S2_11, S2_20⟩, ⟨S1_c, ⟨S1_cL, S1_rL⟩⟩, f0⟩, hp, hpair⟩ := Finset.mem_image.1 hmem
  have h1 := Finset.mem_product.1 hp
  have h2 := Finset.mem_product.1 h1.2
  have h3 := Finset.mem_product.1 h2.2
  have hS3 := h1.1
  have hD2 := h2.1
  have hD1 := h3.1
  have hf0 := h3.2
  obtain ⟨hS3sub, hS3c⟩ := Finset.mem_powersetCard.1 hS3
  obtain ⟨hS2_11, hS2_20⟩ := Finset.mem_sigma.1 hD2
  obtain ⟨hS2_11sub, hS2_11c⟩ := Finset.mem_powersetCard.1 hS2_11
  obtain ⟨hS2_20sub, hS2_20c⟩ := Finset.mem_powersetCard.1 hS2_20
  obtain ⟨hS1_c, hS1_p⟩ := Finset.mem_sigma.1 hD1
  obtain ⟨hS1_csub, hS1_cc⟩ := Finset.mem_powersetCard.1 hS1_c
  obtain ⟨hS1_cL, hS1_rL⟩ := Finset.mem_product.1 hS1_p
  obtain ⟨hS1_cLsub, hS1_cLc⟩ := Finset.mem_powersetCard.1 hS1_cL
  obtain ⟨hS1_rLsub, hS1_rLc⟩ := Finset.mem_powersetCard.1 hS1_rL
  obtain ⟨hf0_out, hf0_abs, hf0_card⟩ := mem_zeroSplitSet hf0
  dsimp only at hS3sub hS3c hS2_11sub hS2_11c hS2_20sub hS2_20c hS1_csub hS1_cc hS1_cLsub hS1_cLc hS1_rLsub hS1_rLc hf0_out hf0_abs hf0_card
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  let vL : Fin 274 → ℤ := fun i =>
    if (x i).natAbs = 3 then (if i ∈ S3 then 2 * intSgn (x i) else intSgn (x i))
    else if (x i).natAbs = 2 then
      (if i ∈ S2_11 then intSgn (x i) else if i ∈ S2_20 then 2 * intSgn (x i) else 0)
    else if (x i).natAbs = 1 then
      (if i ∈ S1_c then (if i ∈ S1_cL then 2 * x i else -x i)
       else (if i ∈ S1_rL then x i else 0))
    else f0 i
  let vR : Fin 274 → ℤ := fun i =>
    if (x i).natAbs = 3 then (if i ∈ S3 then intSgn (x i) else 2 * intSgn (x i))
    else if (x i).natAbs = 2 then
      (if i ∈ S2_11 then intSgn (x i) else if i ∈ S2_20 then 0 else 2 * intSgn (x i))
    else if (x i).natAbs = 1 then
      (if i ∈ S1_c then (if i ∈ S1_cL then -x i else 2 * x i)
       else (if i ∈ S1_rL then 0 else x i))
    else -f0 i
  set c0 := countAbs x 0
  set c1 := countAbs x 1
  set c2 := countAbs x 2
  set c3 := countAbs x 3
  have hsum_c : c0 + c1 + c2 + c3 = 274 := sum_countAbs_le3 x hx3
  have hL1_c : c1 + 2 * c2 + 3 * c3 ≤ 305 := by rw [← l1Norm_eq_counts_le3 x hx3]; exact hL1
  -- 1. wL + wR = x
  have hsum : (fun i =>
      (if (x i).natAbs = 3 then (if i ∈ S3 then 2 * intSgn (x i) else intSgn (x i))
       else if (x i).natAbs = 2 then
         (if i ∈ S2_11 then intSgn (x i) else if i ∈ S2_20 then 2 * intSgn (x i) else 0)
       else if (x i).natAbs = 1 then
         (if i ∈ S1_c then (if i ∈ S1_cL then 2 * x i else -x i)
          else (if i ∈ S1_rL then x i else 0))
       else f0 i) +
      (if (x i).natAbs = 3 then (if i ∈ S3 then intSgn (x i) else 2 * intSgn (x i))
       else if (x i).natAbs = 2 then
         (if i ∈ S2_11 then intSgn (x i) else if i ∈ S2_20 then 0 else 2 * intSgn (x i))
       else if (x i).natAbs = 1 then
         (if i ∈ S1_c then (if i ∈ S1_cL then -x i else 2 * x i)
          else (if i ∈ S1_rL then 0 else x i))
       else -f0 i)) = x := by
    funext i
    have hxi := hx3 i
    interval_cases h : (x i).natAbs
    · simp only [show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide,
        show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, add_neg_cancel]
      exact (Int.natAbs_eq_zero.1 h).symm
    · simp only [show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
      split_ifs <;> ring
    · simp only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]
      have hs := intSgn_mul_natAbs (x i); rw [h] at hs; norm_num at hs
      split_ifs <;> linarith
    · simp only [↓reduceIte]
      have hs := intSgn_mul_natAbs (x i); rw [h] at hs; norm_num at hs
      split_ifs <;> linarith
  -- 2. |wL i| ≤ 2 and |wR i| ≤ 2
  have habsL : ∀ i, (if (x i).natAbs = 3 then (if i ∈ S3 then 2 * intSgn (x i) else intSgn (x i))
      else if (x i).natAbs = 2 then
        (if i ∈ S2_11 then intSgn (x i) else if i ∈ S2_20 then 2 * intSgn (x i) else 0)
      else if (x i).natAbs = 1 then
        (if i ∈ S1_c then (if i ∈ S1_cL then 2 * x i else -x i)
         else (if i ∈ S1_rL then x i else 0))
      else f0 i).natAbs ≤ 2 := by
    intro i
    split_ifs with h3 hS3i h2 h21 h22 h1 h1c h1cl h1rl
    · rw [Int.natAbs_mul, intSgn_natAbs (by omega)]; decide
    · rw [intSgn_natAbs (by omega)]; decide
    · rw [intSgn_natAbs (by omega)]; decide
    · rw [Int.natAbs_mul, intSgn_natAbs (by omega)]; decide
    · decide
    · rw [Int.natAbs_mul, h1]; decide
    · rw [Int.natAbs_neg, h1]; decide
    · omega
    · decide
    · exact le_trans (hf0_abs i) (by decide)
  have habsR : ∀ i, (if (x i).natAbs = 3 then (if i ∈ S3 then intSgn (x i) else 2 * intSgn (x i))
      else if (x i).natAbs = 2 then
        (if i ∈ S2_11 then intSgn (x i) else if i ∈ S2_20 then 0 else 2 * intSgn (x i))
      else if (x i).natAbs = 1 then
        (if i ∈ S1_c then (if i ∈ S1_cL then -x i else 2 * x i)
         else (if i ∈ S1_rL then 0 else x i))
      else -f0 i).natAbs ≤ 2 := by
    intro i
    split_ifs with h3 hS3i h2 h21 h22 h1 h1c h1cl h1rl
    · rw [intSgn_natAbs (by omega)]; decide
    · rw [Int.natAbs_mul, intSgn_natAbs (by omega)]; decide
    · rw [intSgn_natAbs (by omega)]; decide
    · decide
    · rw [Int.natAbs_mul, intSgn_natAbs (by omega)]; decide
    · rw [Int.natAbs_neg, h1]; decide
    · rw [Int.natAbs_mul, h1]; decide
    · decide
    · omega
    · rw [Int.natAbs_neg]; exact le_trans (hf0_abs i) (by decide)
  -- Helper for disjoint cardinalities of wL / wR fibers
  have hdisj_fib : ∀ a b, a ≠ b → Disjoint (fiberAbs x a) (fiberAbs x b) := by
    intro a b hab; rw [Finset.disjoint_left]; intro i ha hb
    exact hab ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  have hS2_20_in2 : S2_20 ⊆ fiberAbs x 2 := hS2_20sub.trans Finset.sdiff_subset
  have hS1_cL_in1 : S1_cL ⊆ fiberAbs x 1 := hS1_cLsub.trans hS1_csub
  have hS1_rL_in1 : S1_rL ⊆ fiberAbs x 1 := hS1_rLsub.trans Finset.sdiff_subset
  have hF0_in0 : (fiberAbs x 0).filter (fun i => f0 i ≠ 0) ⊆ fiberAbs x 0 := Finset.filter_subset _ _
  -- Exact wL counts:
  -- fiberAbs wL 2 = S3 ∪ S2_20 ∪ S1_cL
  have hL2_eq : fiberAbs (fun i =>
      if (x i).natAbs = 3 then (if i ∈ S3 then 2 * intSgn (x i) else intSgn (x i))
      else if (x i).natAbs = 2 then
        (if i ∈ S2_11 then intSgn (x i) else if i ∈ S2_20 then 2 * intSgn (x i) else 0)
      else if (x i).natAbs = 1 then
        (if i ∈ S1_c then (if i ∈ S1_cL then 2 * x i else -x i)
         else (if i ∈ S1_rL then x i else 0))
      else f0 i) 2 = S3 ∪ S2_20 ∪ S1_cL := by
    ext i
    simp only [fiberAbs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have hxi := hx3 i
    interval_cases h : (x i).natAbs
    · have hn3 : i ∉ S3 := fun hs => by have := (Finset.mem_filter.1 (hS3sub hs)).2; omega
      have hn2 : i ∉ S2_20 := fun hs => by have := (Finset.mem_filter.1 (hS2_20_in2 hs)).2; omega
      have hn1 : i ∉ S1_cL := fun hs => by have := (Finset.mem_filter.1 (hS1_cL_in1 hs)).2; omega
      have hfa := hf0_abs i
      simp only [show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide,
        show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, hn3, hn2, hn1, or_self, iff_false]
      omega
    · have hn3 : i ∉ S3 := fun hs => by have := (Finset.mem_filter.1 (hS3sub hs)).2; omega
      have hn2 : i ∉ S2_20 := fun hs => by have := (Finset.mem_filter.1 (hS2_20_in2 hs)).2; omega
      simp only [show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, hn3, hn2,
        false_or]
      by_cases h1c : i ∈ S1_c
      · by_cases h1cl : i ∈ S1_cL
        · simp [h1c, h1cl, Int.natAbs_mul, h]
        · simp [h1c, h1cl, h]
      · have hn1cl : i ∉ S1_cL := fun hs => h1c (hS1_cLsub hs)
        simp only [h1c, ↓reduceIte, hn1cl, iff_false]
        split_ifs <;> omega
    · have hn3 : i ∉ S3 := fun hs => by have := (Finset.mem_filter.1 (hS3sub hs)).2; omega
      have hn1 : i ∉ S1_cL := fun hs => by have := (Finset.mem_filter.1 (hS1_cL_in1 hs)).2; omega
      simp only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, hn3, hn1, false_or, or_false]
      by_cases h21 : i ∈ S2_11
      · have hn20 : i ∉ S2_20 := fun hs => (Finset.mem_sdiff.1 (hS2_20sub hs)).2 h21
        simp [h21, hn20, intSgn_natAbs (by omega : x i ≠ 0)]
      · by_cases h20 : i ∈ S2_20
        · simp [h21, h20, Int.natAbs_mul, intSgn_natAbs (by omega : x i ≠ 0)]
        · simp [h21, h20]
    · have hn2 : i ∉ S2_20 := fun hs => by have := (Finset.mem_filter.1 (hS2_20_in2 hs)).2; omega
      have hn1 : i ∉ S1_cL := fun hs => by have := (Finset.mem_filter.1 (hS1_cL_in1 hs)).2; omega
      simp only [↓reduceIte, hn2, hn1, or_false]
      by_cases h3i : i ∈ S3
      · simp [h3i, Int.natAbs_mul, intSgn_natAbs (by omega : x i ≠ 0)]
      · simp [h3i, intSgn_natAbs (by omega : x i ≠ 0)]
  have hL2_card : countAbs vL 2 = c3 / 2 + (c2 - c2 / 2) / 2 + c1 / 12 := by
    rw [← card_fiberAbs, show fiberAbs vL 2 = S3 ∪ S2_20 ∪ S1_cL from hL2_eq,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.2
        ⟨(hdisj_fib 3 1 (by decide)).mono hS3sub hS1_cL_in1,
         (hdisj_fib 2 1 (by decide)).mono hS2_20_in2 hS1_cL_in1⟩),
      Finset.card_union_of_disjoint ((hdisj_fib 3 2 (by decide)).mono hS3sub hS2_20_in2),
      hS3c, hS2_20c, hS1_cLc]
    rfl
  -- fiberAbs wL 1 = (I3 \ S3) ∪ S2_11 ∪ (S1_c \ S1_cL) ∪ S1_rL ∪ (I0.filter (f0 ≠ 0))
  have hL1_eq : fiberAbs (fun i =>
      if (x i).natAbs = 3 then (if i ∈ S3 then 2 * intSgn (x i) else intSgn (x i))
      else if (x i).natAbs = 2 then
        (if i ∈ S2_11 then intSgn (x i) else if i ∈ S2_20 then 2 * intSgn (x i) else 0)
      else if (x i).natAbs = 1 then
        (if i ∈ S1_c then (if i ∈ S1_cL then 2 * x i else -x i)
         else (if i ∈ S1_rL then x i else 0))
      else f0 i) 1 =
      (fiberAbs x 3 \ S3) ∪ S2_11 ∪ (S1_c \ S1_cL) ∪ S1_rL ∪ ((fiberAbs x 0).filter fun i => f0 i ≠ 0) := by
    ext i
    simp only [fiberAbs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
    have hxi := hx3 i
    interval_cases h : (x i).natAbs
    · have hn3 : i ∉ fiberAbs x 3 := by simp [fiberAbs, h]
      have hn2 : i ∉ S2_11 := fun hs => by have := (Finset.mem_filter.1 (hS2_11sub hs)).2; omega
      have hn1c : i ∉ S1_c := fun hs => by have := (Finset.mem_filter.1 (hS1_csub hs)).2; omega
      have hn1r : i ∉ S1_rL := fun hs => by have := (Finset.mem_filter.1 (hS1_rL_in1 hs)).2; omega
      have hfa := hf0_abs i
      simp only [show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide,
        show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, h, true_and, hn2, hn1c, hn1r, false_and, or_false,
        false_or]
      constructor <;> intro hh <;> omega
    · have hn3 : i ∉ fiberAbs x 3 := by simp [fiberAbs, h]
      have hn2 : i ∉ S2_11 := fun hs => by have := (Finset.mem_filter.1 (hS2_11sub hs)).2; omega
      simp only [show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, h,
        show (1 : ℕ) ≠ 0 by decide, false_and, or_false, false_or, hn2]
      by_cases h1c : i ∈ S1_c
      · have hn1r : i ∉ S1_rL := fun hs => (Finset.mem_sdiff.1 (hS1_rLsub hs)).2 h1c
        by_cases h1cl : i ∈ S1_cL
        · simp [h1c, h1cl, hn1r, Int.natAbs_mul, h]
        · simp [h1c, h1cl, hn1r, h]
      · by_cases h1r : i ∈ S1_rL
        · simp [h1c, h1r, h]
        · simp [h1c, h1r]
    · have hn1c : i ∉ S1_c := fun hs => by have := (Finset.mem_filter.1 (hS1_csub hs)).2; omega
      have hn1r : i ∉ S1_rL := fun hs => by have := (Finset.mem_filter.1 (hS1_rL_in1 hs)).2; omega
      simp only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, h, show (2 : ℕ) ≠ 0 by decide,
        false_and, or_false, false_or, hn1c, hn1r]
      by_cases h21 : i ∈ S2_11
      · simp [h21, intSgn_natAbs (by omega : x i ≠ 0)]
      · by_cases h20 : i ∈ S2_20
        · simp [h21, h20, Int.natAbs_mul, intSgn_natAbs (by omega : x i ≠ 0)]
        · simp [h21, h20]
    · have hn2 : i ∉ S2_11 := fun hs => by have := (Finset.mem_filter.1 (hS2_11sub hs)).2; omega
      have hn1c : i ∉ S1_c := fun hs => by have := (Finset.mem_filter.1 (hS1_csub hs)).2; omega
      have hn1r : i ∉ S1_rL := fun hs => by have := (Finset.mem_filter.1 (hS1_rL_in1 hs)).2; omega
      simp only [↓reduceIte, h, show (3 : ℕ) ≠ 0 by decide, false_and, or_false, true_and,
        hn2, hn1c, hn1r]
      by_cases h3i : i ∈ S3
      · simp [h3i, Int.natAbs_mul, intSgn_natAbs (by omega : x i ≠ 0)]
      · simp [h3i, intSgn_natAbs (by omega : x i ≠ 0)]
  have hL1_card : countAbs vL 1 =
      (c3 - c3 / 2) + c2 / 2 + (2 * (c1 / 12) - c1 / 12) + (c1 - 2 * (c1 / 12)) / 2 + c0 / 2 := by
    rw [← card_fiberAbs, show fiberAbs vL 1 = _ from hL1_eq]
    have hd1 : Disjoint (fiberAbs x 3 \ S3) S2_11 :=
      (hdisj_fib 3 2 (by decide)).mono Finset.sdiff_subset hS2_11sub
    have hd2 : Disjoint ((fiberAbs x 3 \ S3) ∪ S2_11) (S1_c \ S1_cL) :=
      Finset.disjoint_union_left.2
        ⟨(hdisj_fib 3 1 (by decide)).mono Finset.sdiff_subset (Finset.sdiff_subset.trans hS1_csub),
         (hdisj_fib 2 1 (by decide)).mono hS2_11sub (Finset.sdiff_subset.trans hS1_csub)⟩
    have hd3 : Disjoint ((fiberAbs x 3 \ S3) ∪ S2_11 ∪ (S1_c \ S1_cL)) S1_rL :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨(hdisj_fib 3 1 (by decide)).mono Finset.sdiff_subset hS1_rL_in1,
         (hdisj_fib 2 1 (by decide)).mono hS2_11sub hS1_rL_in1⟩,
        Finset.disjoint_left.2 fun i hi1 hi2 => (Finset.mem_sdiff.1 (hS1_rLsub hi2)).2 (Finset.mem_sdiff.1 hi1).1⟩
    have hd4 : Disjoint ((fiberAbs x 3 \ S3) ∪ S2_11 ∪ (S1_c \ S1_cL) ∪ S1_rL)
        ((fiberAbs x 0).filter fun i => f0 i ≠ 0) :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨(hdisj_fib 3 0 (by decide)).mono Finset.sdiff_subset hF0_in0,
         (hdisj_fib 2 0 (by decide)).mono hS2_11sub hF0_in0⟩,
        (hdisj_fib 1 0 (by decide)).mono (Finset.sdiff_subset.trans hS1_csub) hF0_in0⟩,
        (hdisj_fib 1 0 (by decide)).mono hS1_rL_in1 hF0_in0⟩
    rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_sdiff_of_subset hS3sub, Finset.card_sdiff_of_subset hS1_cLsub,
      hS3c, hS2_11c, hS1_cc, hS1_cLc, hS1_rLc, hf0_card]
    rfl
  -- Exact wR counts:
  -- fiberAbs wR 2 = (I3 \ S3) ∪ ((I2 \ S2_11) \ S2_20) ∪ (S1_c \ S1_cL)
  have hR2_eq : fiberAbs (fun i =>
      if (x i).natAbs = 3 then (if i ∈ S3 then intSgn (x i) else 2 * intSgn (x i))
      else if (x i).natAbs = 2 then
        (if i ∈ S2_11 then intSgn (x i) else if i ∈ S2_20 then 0 else 2 * intSgn (x i))
      else if (x i).natAbs = 1 then
        (if i ∈ S1_c then (if i ∈ S1_cL then -x i else 2 * x i)
         else (if i ∈ S1_rL then 0 else x i))
      else -f0 i) 2 = (fiberAbs x 3 \ S3) ∪ ((fiberAbs x 2 \ S2_11) \ S2_20) ∪ (S1_c \ S1_cL) := by
    ext i
    simp only [fiberAbs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
    have hxi := hx3 i
    interval_cases h : (x i).natAbs
    · have hn1c : i ∉ S1_c := fun hs => by have := (Finset.mem_filter.1 (hS1_csub hs)).2; omega
      have hfa := hf0_abs i
      simp [h, hn1c]; omega
    · have hn1 : (1 : ℕ) ≠ 3 := by decide
      simp only [hn1, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, h, false_and, false_or]
      by_cases h1c : i ∈ S1_c
      · by_cases h1cl : i ∈ S1_cL
        · simp [h1c, h1cl, h]
        · simp [h1c, h1cl, Int.natAbs_mul, h]
      · simp only [h1c, ↓reduceIte, false_and, iff_false]; split_ifs <;> omega
    · have hn1c : i ∉ S1_c := fun hs => by have := (Finset.mem_filter.1 (hS1_csub hs)).2; omega
      simp only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, h, true_and, false_and, false_or, or_false, hn1c]
      by_cases h21 : i ∈ S2_11
      · simp [h21, intSgn_natAbs (by omega : x i ≠ 0)]
      · by_cases h20 : i ∈ S2_20
        · simp [h21, h20]
        · simp [h21, h20, Int.natAbs_mul, intSgn_natAbs (by omega : x i ≠ 0)]
    · have hn1c : i ∉ S1_c := fun hs => by have := (Finset.mem_filter.1 (hS1_csub hs)).2; omega
      simp only [↓reduceIte, h, show (3 : ℕ) ≠ 2 by decide, true_and, false_and, or_false, hn1c]
      by_cases h3i : i ∈ S3
      · simp [h3i, intSgn_natAbs (by omega : x i ≠ 0)]
      · simp [h3i, Int.natAbs_mul, intSgn_natAbs (by omega : x i ≠ 0)]
  have hR2_card : countAbs vR 2 =
      (c3 - c3 / 2) + ((c2 - c2 / 2) - (c2 - c2 / 2) / 2) + (2 * (c1 / 12) - c1 / 12) := by
    rw [← card_fiberAbs, show fiberAbs vR 2 = _ from hR2_eq]
    have hd1 : Disjoint (fiberAbs x 3 \ S3) ((fiberAbs x 2 \ S2_11) \ S2_20) :=
      (hdisj_fib 3 2 (by decide)).mono Finset.sdiff_subset (Finset.sdiff_subset.trans Finset.sdiff_subset)
    have hd2 : Disjoint ((fiberAbs x 3 \ S3) ∪ ((fiberAbs x 2 \ S2_11) \ S2_20)) (S1_c \ S1_cL) :=
      Finset.disjoint_union_left.2
        ⟨(hdisj_fib 3 1 (by decide)).mono Finset.sdiff_subset (Finset.sdiff_subset.trans hS1_csub),
         (hdisj_fib 2 1 (by decide)).mono (Finset.sdiff_subset.trans Finset.sdiff_subset)
           (Finset.sdiff_subset.trans hS1_csub)⟩
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_sdiff_of_subset hS3sub, Finset.card_sdiff_of_subset hS2_20sub,
      Finset.card_sdiff_of_subset hS2_11sub,
      Finset.card_sdiff_of_subset hS1_cLsub, hS3c, hS2_11c, hS2_20c, hS1_cc, hS1_cLc]
    rfl
  -- fiberAbs wR 1 = S3 ∪ S2_11 ∪ S1_cL ∪ ((I1 \ S1_c) \ S1_rL) ∪ (I0.filter (f0 ≠ 0))
  have hR1_eq : fiberAbs (fun i =>
      if (x i).natAbs = 3 then (if i ∈ S3 then intSgn (x i) else 2 * intSgn (x i))
      else if (x i).natAbs = 2 then
        (if i ∈ S2_11 then intSgn (x i) else if i ∈ S2_20 then 0 else 2 * intSgn (x i))
      else if (x i).natAbs = 1 then
        (if i ∈ S1_c then (if i ∈ S1_cL then -x i else 2 * x i)
         else (if i ∈ S1_rL then 0 else x i))
      else -f0 i) 1 =
      S3 ∪ S2_11 ∪ S1_cL ∪ ((fiberAbs x 1 \ S1_c) \ S1_rL) ∪ ((fiberAbs x 0).filter fun i => f0 i ≠ 0) := by
    ext i
    simp only [fiberAbs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
    have hxi := hx3 i
    interval_cases h : (x i).natAbs
    · have hn3 : i ∉ S3 := fun hs => by have := (Finset.mem_filter.1 (hS3sub hs)).2; omega
      have hn2 : i ∉ S2_11 := fun hs => by have := (Finset.mem_filter.1 (hS2_11sub hs)).2; omega
      have hn1c : i ∉ S1_cL := fun hs => by have := (Finset.mem_filter.1 (hS1_cL_in1 hs)).2; omega
      have hfa := hf0_abs i
      simp only [show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide,
        show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, h, true_and, hn3, hn2, hn1c, false_and, or_false,
        false_or, Int.natAbs_neg]
      constructor <;> intro hh <;> omega
    · have hn3 : i ∉ S3 := fun hs => by have := (Finset.mem_filter.1 (hS3sub hs)).2; omega
      have hn2 : i ∉ S2_11 := fun hs => by have := (Finset.mem_filter.1 (hS2_11sub hs)).2; omega
      simp only [show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, h,
        show (1 : ℕ) ≠ 0 by decide, true_and, false_and, or_false, false_or, hn3, hn2]
      by_cases h1c : i ∈ S1_c
      · by_cases h1cl : i ∈ S1_cL
        · simp [h1c, h1cl, h]
        · simp [h1c, h1cl, Int.natAbs_mul, h]
      · have hn1cl : i ∉ S1_cL := fun hs => h1c (hS1_cLsub hs)
        by_cases h1r : i ∈ S1_rL
        · simp [h1c, hn1cl, h1r]
        · simp [h1c, hn1cl, h1r, h]
    · have hn3 : i ∉ S3 := fun hs => by have := (Finset.mem_filter.1 (hS3sub hs)).2; omega
      have hn1c : i ∉ S1_cL := fun hs => by have := (Finset.mem_filter.1 (hS1_cL_in1 hs)).2; omega
      simp only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, h, show (2 : ℕ) ≠ 1 by decide,
        show (2 : ℕ) ≠ 0 by decide, false_and, or_false, false_or, hn3, hn1c]
      by_cases h21 : i ∈ S2_11
      · simp [h21, intSgn_natAbs (by omega : x i ≠ 0)]
      · by_cases h20 : i ∈ S2_20
        · simp [h21, h20]
        · simp [h21, h20, Int.natAbs_mul, intSgn_natAbs (by omega : x i ≠ 0)]
    · have hn2 : i ∉ S2_11 := fun hs => by have := (Finset.mem_filter.1 (hS2_11sub hs)).2; omega
      have hn1c : i ∉ S1_cL := fun hs => by have := (Finset.mem_filter.1 (hS1_cL_in1 hs)).2; omega
      simp only [↓reduceIte, h, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide,
        false_and, or_false, hn2, hn1c]
      by_cases h3i : i ∈ S3
      · simp [h3i, intSgn_natAbs (by omega : x i ≠ 0)]
      · simp [h3i, Int.natAbs_mul, intSgn_natAbs (by omega : x i ≠ 0)]
  have hR1_card : countAbs vR 1 =
      c3 / 2 + c2 / 2 + c1 / 12 + ((c1 - 2 * (c1 / 12)) - (c1 - 2 * (c1 / 12)) / 2) + c0 / 2 := by
    rw [← card_fiberAbs, show fiberAbs vR 1 = _ from hR1_eq]
    have hd1 : Disjoint S3 S2_11 := (hdisj_fib 3 2 (by decide)).mono hS3sub hS2_11sub
    have hd2 : Disjoint (S3 ∪ S2_11) S1_cL :=
      Finset.disjoint_union_left.2
        ⟨(hdisj_fib 3 1 (by decide)).mono hS3sub hS1_cL_in1,
         (hdisj_fib 2 1 (by decide)).mono hS2_11sub hS1_cL_in1⟩
    have hd3 : Disjoint (S3 ∪ S2_11 ∪ S1_cL) ((fiberAbs x 1 \ S1_c) \ S1_rL) :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨(hdisj_fib 3 1 (by decide)).mono hS3sub (Finset.sdiff_subset.trans Finset.sdiff_subset),
         (hdisj_fib 2 1 (by decide)).mono hS2_11sub (Finset.sdiff_subset.trans Finset.sdiff_subset)⟩,
        Finset.disjoint_left.2 fun i hi1 hi2 =>
          (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hi2).1).2 (hS1_cLsub hi1)⟩
    have hd4 : Disjoint (S3 ∪ S2_11 ∪ S1_cL ∪ ((fiberAbs x 1 \ S1_c) \ S1_rL))
        ((fiberAbs x 0).filter fun i => f0 i ≠ 0) :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨(hdisj_fib 3 0 (by decide)).mono hS3sub hF0_in0,
         (hdisj_fib 2 0 (by decide)).mono hS2_11sub hF0_in0⟩,
        (hdisj_fib 1 0 (by decide)).mono hS1_cL_in1 hF0_in0⟩,
        (hdisj_fib 1 0 (by decide)).mono (Finset.sdiff_subset.trans Finset.sdiff_subset) hF0_in0⟩
    rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_sdiff_of_subset hS1_rLsub, Finset.card_sdiff_of_subset hS1_csub,
      hS3c, hS2_11c, hS1_cc, hS1_cLc, hS1_rLc, hf0_card]
    rfl
  have hL0 := sum_countAbs_le2 vL habsL
  have hR0 := sum_countAbs_le2 vR habsR
  have hbounds := rootReps274_arith c0 c1 c2 c3
    (countAbs vL 0) (countAbs vL 1) (countAbs vL 2)
    (countAbs vR 0) (countAbs vR 1) (countAbs vR 2)
    hc0 hc1 hc2 hc3 hsum_c hL1_c
    hL2_card hL1_card hL0 hR2_card hR1_card hR0
  exact ⟨hsum, ⟨habsL, hbounds.1⟩, ⟨habsR, hbounds.2⟩⟩

/-- Exact cardinality of `rootReps274 x` when `∀ i, |x i| ≤ 3`. -/
lemma card_rootReps274 {x : Fin 274 → ℤ} (_hx3 : ∀ i, (x i).natAbs ≤ 3) :
    let c0 := countAbs x 0
    let c1 := countAbs x 1
    let c2 := countAbs x 2
    let c3 := countAbs x 3
    let kc1 := 2 * (c1 / 12)
    (rootReps274 x).card =
      c3.choose (c3 / 2) *
      (c2.choose (c2 / 2) * (c2 - c2 / 2).choose ((c2 - c2 / 2) / 2)) *
      (c1.choose kc1 * kc1.choose (c1 / 12) * (c1 - kc1).choose ((c1 - kc1) / 2)) *
      (c0.choose (c0 / 2) * 2 ^ (c0 / 2)) := by
  unfold rootReps274
  rw [Finset.card_image_of_injOn]
  · simp only [Finset.card_product, Finset.card_sigma, Finset.card_powersetCard, card_zeroSplitSet]
    have hD2 : (∑ S ∈ (fiberAbs x 2).powersetCard ((fiberAbs x 2).card / 2),
        ((fiberAbs x 2 \ S).card).choose (((fiberAbs x 2).card - (fiberAbs x 2).card / 2) / 2)) =
        (countAbs x 2).choose (countAbs x 2 / 2) *
          (countAbs x 2 - countAbs x 2 / 2).choose ((countAbs x 2 - countAbs x 2 / 2) / 2) := by
      have hfib : ∀ S ∈ (fiberAbs x 2).powersetCard ((fiberAbs x 2).card / 2),
          ((fiberAbs x 2 \ S).card).choose (((fiberAbs x 2).card - (fiberAbs x 2).card / 2) / 2) =
          (countAbs x 2 - countAbs x 2 / 2).choose ((countAbs x 2 - countAbs x 2 / 2) / 2) := by
        intro S hS
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hS
        rw [Finset.card_sdiff_of_subset hsub, hcard, card_fiberAbs]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
        card_fiberAbs]
    have hD1 : (∑ S ∈ (fiberAbs x 1).powersetCard (2 * ((fiberAbs x 1).card / 12)),
        S.card.choose ((fiberAbs x 1).card / 12) *
          ((fiberAbs x 1 \ S).card).choose (((fiberAbs x 1).card - 2 * ((fiberAbs x 1).card / 12)) / 2)) =
        (countAbs x 1).choose (2 * (countAbs x 1 / 12)) *
          ((2 * (countAbs x 1 / 12)).choose (countAbs x 1 / 12) *
           (countAbs x 1 - 2 * (countAbs x 1 / 12)).choose ((countAbs x 1 - 2 * (countAbs x 1 / 12)) / 2)) := by
      have hfib : ∀ S ∈ (fiberAbs x 1).powersetCard (2 * ((fiberAbs x 1).card / 12)),
          S.card.choose ((fiberAbs x 1).card / 12) *
            ((fiberAbs x 1 \ S).card).choose (((fiberAbs x 1).card - 2 * ((fiberAbs x 1).card / 12)) / 2) =
          (2 * (countAbs x 1 / 12)).choose (countAbs x 1 / 12) *
            (countAbs x 1 - 2 * (countAbs x 1 / 12)).choose ((countAbs x 1 - 2 * (countAbs x 1 / 12)) / 2) := by
        intro S hS
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hS
        rw [Finset.card_sdiff_of_subset hsub, hcard, card_fiberAbs]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
        card_fiberAbs]
    rw [hD2, hD1, card_fiberAbs, card_fiberAbs]
    ring
  · intro ⟨S3a, ⟨S2_11a, S2_20a⟩, ⟨S1_ca, ⟨S1_cLa, S1_rLa⟩⟩, f0a⟩ ha
          ⟨S3b, ⟨S2_11b, S2_20b⟩, ⟨S1_cb, ⟨S1_cLb, S1_rLb⟩⟩, f0b⟩ hb heq
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    have ha1 := Finset.mem_product.1 ha
    have ha2 := Finset.mem_product.1 ha1.2
    have ha3 := Finset.mem_product.1 ha2.2
    have hS3a := ha1.1; have hD2a := ha2.1; have hD1a := ha3.1; have hf0a := ha3.2
    have hb1 := Finset.mem_product.1 hb
    have hb2 := Finset.mem_product.1 hb1.2
    have hb3 := Finset.mem_product.1 hb2.2
    have hS3b := hb1.1; have hD2b := hb2.1; have hD1b := hb3.1; have hf0b := hb3.2
    have hS3asub := (Finset.mem_powersetCard.1 hS3a).1
    have hS3bsub := (Finset.mem_powersetCard.1 hS3b).1
    have hS2_11asub := (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hD2a).1).1
    have hS2_11bsub := (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hD2b).1).1
    have hS2_20asub := (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hD2a).2).1
    have hS2_20bsub := (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hD2b).2).1
    have hS1_casub := (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hD1a).1).1
    have hS1_cbsub := (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hD1b).1).1
    have hS1_cLasub := (Finset.mem_powersetCard.1 (Finset.mem_product.1 (Finset.mem_sigma.1 hD1a).2).1).1
    have hS1_cLbsub := (Finset.mem_powersetCard.1 (Finset.mem_product.1 (Finset.mem_sigma.1 hD1b).2).1).1
    have hS1_rLasub := (Finset.mem_powersetCard.1 (Finset.mem_product.1 (Finset.mem_sigma.1 hD1a).2).2).1
    have hS1_rLbsub := (Finset.mem_powersetCard.1 (Finset.mem_product.1 (Finset.mem_sigma.1 hD1b).2).2).1
    have hf0a_out := (mem_zeroSplitSet hf0a).1
    have hf0b_out := (mem_zeroSplitSet hf0b).1
    dsimp only at hf0a_out hf0b_out
    -- Recover S3
    have hS3_eq : S3a = S3b := by
      ext i
      constructor <;> intro hi
      · have h3 : (x i).natAbs = 3 := (Finset.mem_filter.1 (hS3asub hi)).2
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h3, ↓reduceIte, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte] at hfi
        rw [Int.natAbs_mul, intSgn_natAbs (by omega)] at hfi; omega
      · have h3 : (x i).natAbs = 3 := (Finset.mem_filter.1 (hS3bsub hi)).2
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h3, ↓reduceIte, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte] at hfi
        rw [Int.natAbs_mul, intSgn_natAbs (by omega)] at hfi; omega
    -- Recover S2_11 and S2_20
    have hS2_11_eq : S2_11a = S2_11b := by
      ext i
      constructor <;> intro hi
      · have h2 : (x i).natAbs = 2 := (Finset.mem_filter.1 (hS2_11asub hi)).2
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte] at hfi
        split_ifs at hfi
        · rw [Int.natAbs_mul, intSgn_natAbs (by omega)] at hfi; omega
        · rw [intSgn_natAbs (by omega)] at hfi; simp at hfi
      · have h2 : (x i).natAbs = 2 := (Finset.mem_filter.1 (hS2_11bsub hi)).2
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte] at hfi
        split_ifs at hfi
        · rw [Int.natAbs_mul, intSgn_natAbs (by omega)] at hfi; omega
        · rw [intSgn_natAbs (by omega)] at hfi; simp at hfi
    have hS2_20_eq : S2_20a = S2_20b := by
      ext i
      constructor <;> intro hi
      · have h2 : (x i).natAbs = 2 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (hS2_20asub hi)).1).2
        have hni11a : i ∉ S2_11a := (Finset.mem_sdiff.1 (hS2_20asub hi)).2
        have hni11b : i ∉ S2_11b := hS2_11_eq ▸ hni11a
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, hni11a, hni11b, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte] at hfi
        rw [Int.natAbs_mul, intSgn_natAbs (by omega)] at hfi; omega
      · have h2 : (x i).natAbs = 2 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (hS2_20bsub hi)).1).2
        have hni11b : i ∉ S2_11b := (Finset.mem_sdiff.1 (hS2_20bsub hi)).2
        have hni11a : i ∉ S2_11a := hS2_11_eq.symm ▸ hni11b
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, hni11a, hni11b, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte] at hfi
        rw [Int.natAbs_mul, intSgn_natAbs (by omega)] at hfi; omega
    -- Recover S1_c (i ∈ S1_c iff |wL i| = 2 ∨ |wR i| = 2 on I1!)
    have hS1_c_eq : S1_ca = S1_cb := by
      ext i
      constructor <;> intro hi
      · have h1 : (x i).natAbs = 1 := (Finset.mem_filter.1 (hS1_casub hi)).2
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        have hsi := congrArg Int.natAbs (congrFun hsnd i)
        simp only [h1, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, hi] at hfi hsi
        by_contra hni; simp only [hni, ↓reduceIte] at hfi hsi
        by_cases hcl : i ∈ S1_cLa
        · simp only [hcl, ↓reduceIte, Int.natAbs_mul, h1] at hfi
          split_ifs at hfi <;> omega
        · simp only [hcl, ↓reduceIte, Int.natAbs_mul, h1] at hsi
          split_ifs at hsi <;> omega
      · have h1 : (x i).natAbs = 1 := (Finset.mem_filter.1 (hS1_cbsub hi)).2
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        have hsi := congrArg Int.natAbs (congrFun hsnd i)
        simp only [h1, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, hi] at hfi hsi
        by_contra hni; simp only [hni, ↓reduceIte] at hfi hsi
        by_cases hcl : i ∈ S1_cLb
        · simp only [hcl, ↓reduceIte, Int.natAbs_mul, h1] at hfi
          split_ifs at hfi <;> omega
        · simp only [hcl, ↓reduceIte, Int.natAbs_mul, h1] at hsi
          split_ifs at hsi <;> omega
    -- Recover S1_cL
    have hS1_cL_eq : S1_cLa = S1_cLb := by
      ext i
      constructor <;> intro hi
      · have hic_a : i ∈ S1_ca := hS1_cLasub hi
        have hic_b : i ∈ S1_cb := hS1_c_eq ▸ hic_a
        have h1 : (x i).natAbs = 1 := (Finset.mem_filter.1 (hS1_casub hic_a)).2
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h1, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
          hic_a, hic_b, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte, Int.natAbs_mul, Int.natAbs_neg, h1] at hfi; omega
      · have hic_b : i ∈ S1_cb := hS1_cLbsub hi
        have hic_a : i ∈ S1_ca := hS1_c_eq.symm ▸ hic_b
        have h1 : (x i).natAbs = 1 := (Finset.mem_filter.1 (hS1_cbsub hic_b)).2
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h1, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
          hic_a, hic_b, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte, Int.natAbs_mul, Int.natAbs_neg, h1] at hfi; omega
    -- Recover S1_rL
    have hS1_rL_eq : S1_rLa = S1_rLb := by
      ext i
      constructor <;> intro hi
      · have h1 : (x i).natAbs = 1 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (hS1_rLasub hi)).1).2
        have hnic_a : i ∉ S1_ca := (Finset.mem_sdiff.1 (hS1_rLasub hi)).2
        have hnic_b : i ∉ S1_cb := hS1_c_eq ▸ hnic_a
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h1, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
          hnic_a, hnic_b, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte] at hfi; omega
      · have h1 : (x i).natAbs = 1 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (hS1_rLbsub hi)).1).2
        have hnic_b : i ∉ S1_cb := (Finset.mem_sdiff.1 (hS1_rLbsub hi)).2
        have hnic_a : i ∉ S1_ca := hS1_c_eq.symm ▸ hnic_b
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h1, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
          hnic_a, hnic_b, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte] at hfi; omega
    -- Recover f0
    have hf0_eq : f0a = f0b := by
      funext i
      by_cases h0 : (x i).natAbs = 0
      · have hfi := congrFun hfst i
        simpa only [h0, show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide,
          show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] using hfi
      · have hni : i ∉ fiberAbs x 0 := by
          simp only [fiberAbs, Finset.mem_filter, Finset.mem_univ, true_and]; exact h0
        rw [hf0a_out i hni, hf0b_out i hni]
    subst hS3_eq hS2_11_eq hS2_20_eq hS1_c_eq hS1_cL_eq hS1_rL_eq hf0_eq
    rfl

/-- Uniform 6th-power lower bound on `(rootReps274 x).card` for EVERY `TypicalHalf274 x`:
`(rootReps274 x).card ^ 6 * (5^11 * 25000^100 * den12^3) ≥ 2^1641 * 8^252 * 46656^100 * 9^3`. -/
lemma card_rootReps274_pow6_ge {x : Fin 274 → ℤ} (hx : TypicalHalf274 x) :
    let den12 : ℕ := 46 * 156 * 80 * 74 * 364 * 350 * 16 * (12 * 22)
    2 ^ 1641 * 8 ^ 252 * 46656 ^ 100 * 9 ^ 3 ≤
      (rootReps274 x).card ^ 6 * (5 ^ 11 * 25000 ^ 100 * den12 ^ 3) := by
  obtain ⟨hx3, hc0, hc1, hc2, hc3, _⟩ := hx
  set c0 := countAbs x 0
  set c1 := countAbs x 1
  set c2 := countAbs x 2
  set c3 := countAbs x 3
  set k20 := c2 - c2 / 2
  set kc1 := 2 * (c1 / 12)
  set r1 := c1 - kc1
  set kc0 := c0 / 2
  have hsum : c0 + c1 + c2 + c3 = 274 := sum_countAbs_le3 x hx3
  have hcard := card_rootReps274 hx3
  dsimp only at hcard
  -- 6 Wallis bounds + C(c1, kc1) Wallis bound
  have hw_c3 := choose_half_sq_mul_ge c3
  have hw_c2 := choose_half_sq_mul_ge c2
  have hw_k20 := choose_half_sq_mul_ge k20
  have hw_kc1 : 4 ^ kc1 ≤ (kc1.choose (c1 / 12)) ^ 2 * (2 * kc1 + 2) := by
    have h := choose_half_sq_mul_ge kc1
    simpa [kc1, show 2 * (c1 / 12) / 2 = c1 / 12 by omega] using h
  have hw_r1 := choose_half_sq_mul_ge r1
  have hw_c0 := choose_half_sq_mul_ge c0
  have hw_c1 := choose_c1_kc1_wallis c1 (by omega)
  -- Bound each denominator factor uniformly
  have hd_c3 : 2 * c3 + 2 ≤ 46 := by omega
  have hd_c2 : 2 * c2 + 2 ≤ 156 := by omega
  have hd_k20 : 2 * k20 + 2 ≤ 80 := by omega
  have hd_kc1 : 2 * kc1 + 2 ≤ 74 := by omega
  have hd_r1 : 2 * r1 + 2 ≤ 364 := by omega
  have hd_c0 : 2 * c0 + 2 ≤ 350 := by omega
  have hd_m : 12 * (c1 / 12) ≤ 12 * 22 := by omega
  let den12 : ℕ := 46 * 156 * 80 * 74 * 364 * 350 * 16 * (12 * 22)
  -- Combine all 7 squared bounds:
  -- 9 * 4^(c3 + c2 + k20 + kc1 + r1 + c0 + kc0) * 6^(2*c1) ≤ (rootReps274 x).card^2 * 25^r1 * den12
  have hsq : 9 * 4 ^ (274 + k20 + kc0) * 36 ^ c1 ≤ (rootReps274 x).card ^ 2 * 25 ^ r1 * den12 := by
    have h7 : (4 ^ c3 * 4 ^ c2 * 4 ^ k20 * 4 ^ kc1 * 4 ^ r1 * 4 ^ c0) * (9 * 6 ^ (2 * c1)) * 4 ^ kc0 ≤
        (((c3.choose (c3 / 2)) ^ 2 * (2 * c3 + 2)) *
         ((c2.choose (c2 / 2)) ^ 2 * (2 * c2 + 2)) *
         ((k20.choose (k20 / 2)) ^ 2 * (2 * k20 + 2)) *
         ((kc1.choose (c1 / 12)) ^ 2 * (2 * kc1 + 2)) *
         ((r1.choose (r1 / 2)) ^ 2 * (2 * r1 + 2)) *
         ((c0.choose (c0 / 2)) ^ 2 * (2 * c0 + 2))) *
        ((c1.choose kc1 * 5 ^ r1) ^ 2 * 16 * (12 * (c1 / 12))) * (2 ^ kc0) ^ 2 := by
      have h12 := Nat.mul_le_mul hw_c3 hw_c2
      have h123 := Nat.mul_le_mul h12 hw_k20
      have h1234 := Nat.mul_le_mul h123 hw_kc1
      have h12345 := Nat.mul_le_mul h1234 hw_r1
      have h123456 := Nat.mul_le_mul h12345 hw_c0
      have h1234567 := Nat.mul_le_mul h123456 hw_c1
      have h4_eq : (4 : ℕ) ^ kc0 = (2 ^ kc0) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; rfl
      rw [← h4_eq]
      exact Nat.mul_le_mul_right (4 ^ kc0) h1234567
    have hden_le : (2 * c3 + 2) * (2 * c2 + 2) * (2 * k20 + 2) * (2 * kc1 + 2) *
        (2 * r1 + 2) * (2 * c0 + 2) * 16 * (12 * (c1 / 12)) ≤ den12 := by
      dsimp only [den12]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul_right 16
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul hd_c3 hd_c2) hd_k20) hd_kc1) hd_r1) hd_c0))
        hd_m
    have hlhs : 9 * 4 ^ (274 + k20 + kc0) * 36 ^ c1 =
        (4 ^ c3 * 4 ^ c2 * 4 ^ k20 * 4 ^ kc1 * 4 ^ r1 * 4 ^ c0) * (9 * 6 ^ (2 * c1)) * 4 ^ kc0 := by
      have hexp : c3 + c2 + k20 + kc1 + r1 + c0 + kc0 = 274 + k20 + kc0 := by omega
      have h36 : (36 : ℕ) ^ c1 = 6 ^ (2 * c1) := by rw [pow_mul]; rfl
      rw [h36, ← hexp, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
      ring
    have hrhs_eq :
        (((c3.choose (c3 / 2)) ^ 2 * (2 * c3 + 2)) *
         ((c2.choose (c2 / 2)) ^ 2 * (2 * c2 + 2)) *
         ((k20.choose (k20 / 2)) ^ 2 * (2 * k20 + 2)) *
         ((kc1.choose (c1 / 12)) ^ 2 * (2 * kc1 + 2)) *
         ((r1.choose (r1 / 2)) ^ 2 * (2 * r1 + 2)) *
         ((c0.choose (c0 / 2)) ^ 2 * (2 * c0 + 2))) *
        ((c1.choose kc1 * 5 ^ r1) ^ 2 * 16 * (12 * (c1 / 12))) * (2 ^ kc0) ^ 2 =
        ((rootReps274 x).card ^ 2 * 25 ^ r1) *
        ((2 * c3 + 2) * (2 * c2 + 2) * (2 * k20 + 2) * (2 * kc1 + 2) *
         (2 * r1 + 2) * (2 * c0 + 2) * 16 * (12 * (c1 / 12))) := by
      have h25 : (25 : ℕ) ^ r1 = (5 ^ r1) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; rfl
      rw [hcard, h25]; ring
    rw [hlhs]
    exact h7.trans (hrhs_eq.le.trans (Nat.mul_le_mul_left _ hden_le))
  -- Cube hsq and apply 6*(274 + k20 + kc0) ≥ 1641 + 3*(c0 + c2) and 6*r1 ≤ 5*c1 + 11:
  have hcube := Nat.pow_le_pow_left hsq 3
  have hexp_ge : 1641 + 3 * (c0 + c2) ≤ 6 * (274 + k20 + kc0) := by omega
  have hr1_le : 6 * r1 ≤ 5 * c1 + 11 := by omega
  have hstep1 : 9 ^ 3 * (2 ^ 1641 * 8 ^ (c0 + c2)) * 46656 ^ c1 ≤
      (rootReps274 x).card ^ 6 * (5 ^ 11 * 3125 ^ c1) * den12 ^ 3 := by
    have hL : 9 ^ 3 * (2 ^ 1641 * 8 ^ (c0 + c2)) * 46656 ^ c1 ≤
        (9 * 4 ^ (274 + k20 + kc0) * 36 ^ c1) ^ 3 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have h4_eq : (4 : ℕ) ^ ((274 + k20 + kc0) * 3) = 2 ^ (6 * (274 + k20 + kc0)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]; congr 1; ring
      have h8_eq : (2 : ℕ) ^ 1641 * 8 ^ (c0 + c2) = 2 ^ (1641 + 3 * (c0 + c2)) := by
        rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_mul, ← pow_add]
      have h36_eq : (36 : ℕ) ^ (c1 * 3) = 46656 ^ c1 := by
        rw [mul_comm, pow_mul]; rfl
      rw [h4_eq, h8_eq, h36_eq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp_ge))
    have hR : ((rootReps274 x).card ^ 2 * 25 ^ r1 * den12) ^ 3 ≤
        (rootReps274 x).card ^ 6 * (5 ^ 11 * 3125 ^ c1) * den12 ^ 3 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have h25_eq : (25 : ℕ) ^ (r1 * 3) = 5 ^ (6 * r1) := by
        rw [show (25 : ℕ) = 5 ^ 2 by rfl, ← pow_mul]; congr 1; ring
      have h3125_eq : (5 : ℕ) ^ 11 * 3125 ^ c1 = 5 ^ (5 * c1 + 11) := by
        rw [show (3125 : ℕ) = 5 ^ 5 by rfl, ← pow_mul, ← pow_add, add_comm]
      rw [h25_eq, h3125_eq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr1_le))
    exact hL.trans (hcube.trans hR)
  -- Multiply both sides by 8^c1, use c0 + c2 + c1 ≥ 252, and cancel 25000^(c1 - 100) ≤ 46656^(c1 - 100)!
  have h8sum : 252 ≤ c0 + c2 + c1 := by omega
  have hc1_split : c1 = 100 + (c1 - 100) := by omega
  set P1641 : ℕ := 2 ^ 1641
  set P46 : ℕ := 46656 ^ 100
  set P25 : ℕ := 25000 ^ 100
  set P5 : ℕ := 5 ^ 11
  set P9 : ℕ := 9 ^ 3
  have h46_split : (46656 : ℕ) ^ c1 = P46 * 46656 ^ (c1 - 100) := by
    conv_lhs => rw [hc1_split, pow_add]
  have h25_split : (25000 : ℕ) ^ c1 = P25 * 25000 ^ (c1 - 100) := by
    conv_lhs => rw [hc1_split, pow_add]
  have hmul : (P1641 * 8 ^ 252 * P46 * P9) * 25000 ^ (c1 - 100) ≤
      ((rootReps274 x).card ^ 6 * (P5 * P25 * den12 ^ 3)) * 25000 ^ (c1 - 100) := by
    calc (P1641 * 8 ^ 252 * P46 * P9) * 25000 ^ (c1 - 100)
        ≤ (P1641 * 8 ^ (c0 + c2 + c1) * P46 * P9) * 46656 ^ (c1 - 100) :=
          Nat.mul_le_mul
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h8sum))))
            (Nat.pow_le_pow_left (by decide) _)
      _ = 8 ^ c1 * (P9 * (P1641 * 8 ^ (c0 + c2)) * 46656 ^ c1) := by
          rw [pow_add 8 (c0 + c2) c1, h46_split]; ring
      _ ≤ 8 ^ c1 * ((rootReps274 x).card ^ 6 * (P5 * 3125 ^ c1) * den12 ^ 3) :=
          Nat.mul_le_mul_left _ hstep1
      _ = (rootReps274 x).card ^ 6 * (P5 * (8 * 3125) ^ c1 * den12 ^ 3) := by
          rw [mul_pow]; ring
      _ = ((rootReps274 x).card ^ 6 * (P5 * P25 * den12 ^ 3)) * 25000 ^ (c1 - 100) := by
          rw [show (8 : ℕ) * 3125 = 25000 by rfl, h25_split]; ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-! #### 5C: Level-2 `rootRepsEMid32` & Deterministic `eLeaf32` Split -/

/-- Level-2 representation set `rootRepsEMid32 e` on the 32 mid-error coordinates `e`.
Splits `e = eL + eR` in `[-2, 2]^{32}` with `l1Norm eL ≤ 24` and `l1Norm eR ≤ 24`:
- `I3`: `c3 / 2` to `(2*sgn, sgn)`, rest to `(sgn, 2*sgn)`.
- `I2`: `k20 = 2 * (c2 / 3)` chosen, half (`c2 / 3`) to `(2*sgn, 0)`, half to `(0, 2*sgn)`,
  rest to `(sgn, sgn)` (ZERO L1 imbalance!).
- `I1`: `(c1 + 1) / 2` to `(sgn, 0)`, rest to `(0, sgn)`.
- `I0`: `k0 = min c0 (24 - max lL lR)` to `(±1, ∓1)`, rest `(0, 0)`. -/
noncomputable def rootRepsEMid32 (e : Fin 32 → ℤ) : Finset ((Fin 32 → ℤ) × (Fin 32 → ℤ)) :=
  let I3 := fiberAbs e 3
  let I2 := fiberAbs e 2
  let I1 := fiberAbs e 1
  let I0 := fiberAbs e 0
  let c3 := I3.card
  let c2 := I2.card
  let c1 := I1.card
  let c0 := I0.card
  let a3 := c3 / 2
  let k20 := 2 * (c2 / 3)
  let a2 := c2 / 3
  let a1 := (c1 + 1) / 2
  let lL := c3 + a3 + c2 + a1
  let lR := 2 * c3 - a3 + c2 + (c1 - a1)
  let k0 := min c0 (24 - max lL lR)
  let D3 := I3.powersetCard a3
  let D2 := (I2.powersetCard k20).sigma fun S2_20 => S2_20.powersetCard a2
  let D1 := I1.powersetCard a1
  let D0 := zeroSplitSet I0 k0
  (D3 ×ˢ D2 ×ˢ D1 ×ˢ D0).image fun ⟨S3, ⟨S2_20, S2_L⟩, S1, f0⟩ =>
    let eL : Fin 32 → ℤ := fun i =>
      if (e i).natAbs = 3 then (if i ∈ S3 then 2 * intSgn (e i) else intSgn (e i))
      else if (e i).natAbs = 2 then
        (if i ∈ S2_20 then (if i ∈ S2_L then 2 * intSgn (e i) else 0) else intSgn (e i))
      else if (e i).natAbs = 1 then (if i ∈ S1 then e i else 0)
      else f0 i
    let eR : Fin 32 → ℤ := fun i =>
      if (e i).natAbs = 3 then (if i ∈ S3 then intSgn (e i) else 2 * intSgn (e i))
      else if (e i).natAbs = 2 then
        (if i ∈ S2_20 then (if i ∈ S2_L then 0 else 2 * intSgn (e i)) else intSgn (e i))
      else if (e i).natAbs = 1 then (if i ∈ S1 then 0 else e i)
      else -f0 i
    (eL, eR)

/-- Every `(eL, eR) ∈ rootRepsEMid32 e` sums to `e`, lies in `[-2, 2]^{32}`, and has
`l1Norm eL ≤ 24` and `l1Norm eR ≤ 24` whenever `TypicalEMid32 e`. -/
lemma mem_rootRepsEMid32_spec {e : Fin 32 → ℤ} (he : TypicalEMid32 e)
    {eL eR : Fin 32 → ℤ} (hmem : (eL, eR) ∈ rootRepsEMid32 e) :
    eL + eR = e ∧
    (∀ i, (eL i).natAbs ≤ 2) ∧ l1Norm eL ≤ 24 ∧
    (∀ i, (eR i).natAbs ≤ 2) ∧ l1Norm eR ≤ 24 := by
  obtain ⟨he3, hL1, hc3, hc1⟩ := he
  obtain ⟨⟨S3, ⟨S2_20, S2_L⟩, S1, f0⟩, hp, hpair⟩ := Finset.mem_image.1 hmem
  have h1 := Finset.mem_product.1 hp
  have h2 := Finset.mem_product.1 h1.2
  have h3 := Finset.mem_product.1 h2.2
  have hS3 := h1.1; have hD2 := h2.1; have hS1 := h3.1; have hf0 := h3.2
  obtain ⟨hS3sub, hS3c⟩ := Finset.mem_powersetCard.1 hS3
  obtain ⟨hS2_20, hS2_L⟩ := Finset.mem_sigma.1 hD2
  obtain ⟨hS2_20sub, hS2_20c⟩ := Finset.mem_powersetCard.1 hS2_20
  obtain ⟨hS2_Lsub, hS2_Lc⟩ := Finset.mem_powersetCard.1 hS2_L
  obtain ⟨hS1sub, hS1c⟩ := Finset.mem_powersetCard.1 hS1
  obtain ⟨hf0_out, hf0_abs, hf0_card⟩ := mem_zeroSplitSet hf0
  dsimp only at hf0_out hf0_abs hf0_card
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  set c0 := countAbs e 0
  set c1 := countAbs e 1
  set c2 := countAbs e 2
  set c3 := countAbs e 3
  have hsum_c : c0 + c1 + c2 + c3 = 32 := sum_countAbs_le3 e he3
  have hL1_c : c1 + 2 * c2 + 3 * c3 ≤ 46 := by rw [← l1Norm_eq_counts_le3 e he3]; exact hL1
  have hsum : (fun i =>
      (if (e i).natAbs = 3 then (if i ∈ S3 then 2 * intSgn (e i) else intSgn (e i))
       else if (e i).natAbs = 2 then
         (if i ∈ S2_20 then (if i ∈ S2_L then 2 * intSgn (e i) else 0) else intSgn (e i))
       else if (e i).natAbs = 1 then (if i ∈ S1 then e i else 0)
       else f0 i) +
      (if (e i).natAbs = 3 then (if i ∈ S3 then intSgn (e i) else 2 * intSgn (e i))
       else if (e i).natAbs = 2 then
         (if i ∈ S2_20 then (if i ∈ S2_L then 0 else 2 * intSgn (e i)) else intSgn (e i))
       else if (e i).natAbs = 1 then (if i ∈ S1 then 0 else e i)
       else -f0 i)) = e := by
    funext i
    have hei := he3 i
    interval_cases h : (e i).natAbs
    · simp only [show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide,
        show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, add_neg_cancel]
      exact (Int.natAbs_eq_zero.1 h).symm
    · simp only [show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
      split_ifs <;> ring
    · simp only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]
      have hs := intSgn_mul_natAbs (e i); rw [h] at hs; norm_num at hs
      split_ifs <;> linarith
    · simp only [↓reduceIte]
      have hs := intSgn_mul_natAbs (e i); rw [h] at hs; norm_num at hs
      split_ifs <;> linarith
  have habsL : ∀ i, (if (e i).natAbs = 3 then (if i ∈ S3 then 2 * intSgn (e i) else intSgn (e i))
      else if (e i).natAbs = 2 then
        (if i ∈ S2_20 then (if i ∈ S2_L then 2 * intSgn (e i) else 0) else intSgn (e i))
      else if (e i).natAbs = 1 then (if i ∈ S1 then e i else 0)
      else f0 i).natAbs ≤ 2 := by
    intro i
    split_ifs with h3 hS3i h2 h20 h2l h1 h1s
    · rw [Int.natAbs_mul, intSgn_natAbs (by omega)]; decide
    · rw [intSgn_natAbs (by omega)]; decide
    · rw [Int.natAbs_mul, intSgn_natAbs (by omega)]; decide
    · decide
    · rw [intSgn_natAbs (by omega)]; decide
    · omega
    · decide
    · exact le_trans (hf0_abs i) (by decide)
  have habsR : ∀ i, (if (e i).natAbs = 3 then (if i ∈ S3 then intSgn (e i) else 2 * intSgn (e i))
      else if (e i).natAbs = 2 then
        (if i ∈ S2_20 then (if i ∈ S2_L then 0 else 2 * intSgn (e i)) else intSgn (e i))
      else if (e i).natAbs = 1 then (if i ∈ S1 then 0 else e i)
      else -f0 i).natAbs ≤ 2 := by
    intro i
    split_ifs with h3 hS3i h2 h20 h2l h1 h1s
    · rw [intSgn_natAbs (by omega)]; decide
    · rw [Int.natAbs_mul, intSgn_natAbs (by omega)]; decide
    · decide
    · rw [Int.natAbs_mul, intSgn_natAbs (by omega)]; decide
    · rw [intSgn_natAbs (by omega)]; decide
    · decide
    · omega
    · rw [Int.natAbs_neg]; exact le_trans (hf0_abs i) (by decide)
  -- Bound l1Norm eL and l1Norm eR by summing over the 4 disjoint fibers
  have hpart : ∀ g : Fin 32 → ℕ,
      ∑ i : Fin 32, g i =
        (∑ i ∈ fiberAbs e 3, g i) + (∑ i ∈ fiberAbs e 2, g i) +
        (∑ i ∈ fiberAbs e 1, g i) + (∑ i ∈ fiberAbs e 0, g i) := by
    intro g
    have hd : ∀ a b, a ≠ b → Disjoint (fiberAbs e a) (fiberAbs e b) := by
      intro a b hab; rw [Finset.disjoint_left]; intro i ha hb
      exact hab ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
    have huniv : (Finset.univ : Finset (Fin 32)) =
        fiberAbs e 3 ∪ fiberAbs e 2 ∪ fiberAbs e 1 ∪ fiberAbs e 0 := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, fiberAbs, Finset.mem_filter,
        true_and, true_iff]; have := he3 i; omega
    conv_lhs => rw [huniv]
    rw [Finset.sum_union (Finset.disjoint_union_left.2
          ⟨Finset.disjoint_union_left.2 ⟨hd 3 0 (by decide), hd 2 0 (by decide)⟩, hd 1 0 (by decide)⟩),
        Finset.sum_union (Finset.disjoint_union_left.2 ⟨hd 3 1 (by decide), hd 2 1 (by decide)⟩),
        Finset.sum_union (hd 3 2 (by decide))]
  have hL_norm : l1Norm (fun i : Fin 32 =>
      if (e i).natAbs = 3 then (if i ∈ S3 then 2 * intSgn (e i) else intSgn (e i))
      else if (e i).natAbs = 2 then
        (if i ∈ S2_20 then (if i ∈ S2_L then 2 * intSgn (e i) else 0) else intSgn (e i))
      else if (e i).natAbs = 1 then (if i ∈ S1 then e i else 0) else f0 i) ≤ 24 := by
    let vL : Fin 32 → ℤ := fun i =>
      if (e i).natAbs = 3 then (if i ∈ S3 then 2 * intSgn (e i) else intSgn (e i))
      else if (e i).natAbs = 2 then
        (if i ∈ S2_20 then (if i ∈ S2_L then 2 * intSgn (e i) else 0) else intSgn (e i))
      else if (e i).natAbs = 1 then (if i ∈ S1 then e i else 0) else f0 i
    change l1Norm vL ≤ 24
    unfold l1Norm
    rw [hpart]
    have h3s : ∑ i ∈ fiberAbs e 3, (vL i).natAbs = c3 + c3 / 2 := by
      have hcongr : ∀ i ∈ fiberAbs e 3, (vL i).natAbs = (if i ∈ S3 then 2 else 1) := by
        intro i hi
        have h3 : (e i).natAbs = 3 := (Finset.mem_filter.1 hi).2
        simp only [vL, h3, ↓reduceIte]
        split_ifs
        · rw [Int.natAbs_mul, intSgn_natAbs (by omega)]; rfl
        · rw [intSgn_natAbs (by omega)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, mul_one,
        show (fiberAbs e 3).filter (fun i => i ∈ S3) = S3 from Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.2 hS3sub),
        show (fiberAbs e 3).filter (fun i => i ∉ S3) = fiberAbs e 3 \ S3 by ext i; simp [Finset.mem_sdiff],
        Finset.card_sdiff_of_subset hS3sub, hS3c, card_fiberAbs]
      omega
    have h2s : ∑ i ∈ fiberAbs e 2, (vL i).natAbs = c2 := by
      have hcongr : ∀ i ∈ fiberAbs e 2, (vL i).natAbs =
          (if i ∈ S2_L then 2 else 0) + (if i ∈ fiberAbs e 2 \ S2_20 then 1 else 0) := by
        intro i hi
        have h2 : (e i).natAbs = 2 := (Finset.mem_filter.1 hi).2
        simp only [vL, h2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, Finset.mem_sdiff, hi, true_and]
        by_cases h20 : i ∈ S2_20
        · by_cases h2l : i ∈ S2_L
          · simp [h20, h2l, Int.natAbs_mul, intSgn_natAbs (by omega : e i ≠ 0)]
          · simp [h20, h2l]
        · have hn2l : i ∉ S2_L := fun hl => h20 (hS2_Lsub hl)
          simp [h20, hn2l, intSgn_natAbs (by omega : e i ≠ 0)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
        show (fiberAbs e 2).filter (fun i => i ∈ S2_L) = S2_L from
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.2 (hS2_Lsub.trans hS2_20sub)),
        show (fiberAbs e 2).filter (fun i => i ∈ fiberAbs e 2 \ S2_20) = fiberAbs e 2 \ S2_20 from
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.2 Finset.sdiff_subset),
        Finset.card_sdiff_of_subset hS2_20sub, hS2_20c, hS2_Lc, card_fiberAbs]
      omega
    have h1s : ∑ i ∈ fiberAbs e 1, (vL i).natAbs = (c1 + 1) / 2 := by
      have hcongr : ∀ i ∈ fiberAbs e 1, (vL i).natAbs = (if i ∈ S1 then 1 else 0) := by
        intro i hi
        have h1 : (e i).natAbs = 1 := (Finset.mem_filter.1 hi).2
        simp only [vL, h1, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
        split_ifs <;> simp [h1]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, mul_one,
        show (fiberAbs e 1).filter (fun i => i ∈ S1) = S1 from
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.2 hS1sub), hS1c, card_fiberAbs]
    have h0s : ∑ i ∈ fiberAbs e 0, (vL i).natAbs =
        min c0 (24 - max (c3 + c3 / 2 + c2 + (c1 + 1) / 2) (2 * c3 - c3 / 2 + c2 + (c1 - (c1 + 1) / 2))) := by
      have hcongr : ∀ i ∈ fiberAbs e 0, (vL i).natAbs = (if f0 i ≠ 0 then 1 else 0) := by
        intro i hi
        have h0 : (e i).natAbs = 0 := (Finset.mem_filter.1 hi).2
        have hfa := hf0_abs i
        simp only [vL, h0, show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide,
          show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
        split_ifs with hne <;> omega
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, mul_one, hf0_card]
      rfl
    rw [h3s, h2s, h1s, h0s]
    omega
  have hR_norm : l1Norm (fun i : Fin 32 =>
      if (e i).natAbs = 3 then (if i ∈ S3 then intSgn (e i) else 2 * intSgn (e i))
      else if (e i).natAbs = 2 then
        (if i ∈ S2_20 then (if i ∈ S2_L then 0 else 2 * intSgn (e i)) else intSgn (e i))
      else if (e i).natAbs = 1 then (if i ∈ S1 then 0 else e i) else -f0 i) ≤ 24 := by
    let vR : Fin 32 → ℤ := fun i =>
      if (e i).natAbs = 3 then (if i ∈ S3 then intSgn (e i) else 2 * intSgn (e i))
      else if (e i).natAbs = 2 then
        (if i ∈ S2_20 then (if i ∈ S2_L then 0 else 2 * intSgn (e i)) else intSgn (e i))
      else if (e i).natAbs = 1 then (if i ∈ S1 then 0 else e i) else -f0 i
    change l1Norm vR ≤ 24
    unfold l1Norm
    rw [hpart]
    have h3s : ∑ i ∈ fiberAbs e 3, (vR i).natAbs = 2 * c3 - c3 / 2 := by
      have hcongr : ∀ i ∈ fiberAbs e 3, (vR i).natAbs = (if i ∈ S3 then 1 else 2) := by
        intro i hi
        have h3 : (e i).natAbs = 3 := (Finset.mem_filter.1 hi).2
        simp only [vR, h3, ↓reduceIte]
        split_ifs
        · rw [intSgn_natAbs (by omega)]
        · rw [Int.natAbs_mul, intSgn_natAbs (by omega)]; rfl
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, mul_one,
        show (fiberAbs e 3).filter (fun i => i ∈ S3) = S3 from Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.2 hS3sub),
        show (fiberAbs e 3).filter (fun i => i ∉ S3) = fiberAbs e 3 \ S3 by ext i; simp [Finset.mem_sdiff],
        Finset.card_sdiff_of_subset hS3sub, hS3c, card_fiberAbs]
      omega
    have h2s : ∑ i ∈ fiberAbs e 2, (vR i).natAbs = c2 := by
      have hcongr : ∀ i ∈ fiberAbs e 2, (vR i).natAbs =
          (if i ∈ S2_20 \ S2_L then 2 else 0) + (if i ∈ fiberAbs e 2 \ S2_20 then 1 else 0) := by
        intro i hi
        have h2 : (e i).natAbs = 2 := (Finset.mem_filter.1 hi).2
        simp only [vR, h2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, Finset.mem_sdiff, hi, true_and]
        by_cases h20 : i ∈ S2_20
        · by_cases h2l : i ∈ S2_L
          · simp [h20, h2l]
          · simp [h20, h2l, Int.natAbs_mul, intSgn_natAbs (by omega : e i ≠ 0)]
        · simp [h20, intSgn_natAbs (by omega : e i ≠ 0)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
        show (fiberAbs e 2).filter (fun i => i ∈ S2_20 \ S2_L) = S2_20 \ S2_L from
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.2 (Finset.sdiff_subset.trans hS2_20sub)),
        show (fiberAbs e 2).filter (fun i => i ∈ fiberAbs e 2 \ S2_20) = fiberAbs e 2 \ S2_20 from
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.2 Finset.sdiff_subset),
        Finset.card_sdiff_of_subset hS2_Lsub, Finset.card_sdiff_of_subset hS2_20sub, hS2_20c, hS2_Lc, card_fiberAbs]
      omega
    have h1s : ∑ i ∈ fiberAbs e 1, (vR i).natAbs = c1 - (c1 + 1) / 2 := by
      have hcongr : ∀ i ∈ fiberAbs e 1, (vR i).natAbs = (if i ∈ fiberAbs e 1 \ S1 then 1 else 0) := by
        intro i hi
        have h1 : (e i).natAbs = 1 := (Finset.mem_filter.1 hi).2
        simp only [vR, h1, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
          Finset.mem_sdiff, hi, true_and]
        split_ifs <;> simp [h1]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, mul_one,
        show (fiberAbs e 1).filter (fun i => i ∈ fiberAbs e 1 \ S1) = fiberAbs e 1 \ S1 from
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.2 Finset.sdiff_subset),
        Finset.card_sdiff_of_subset hS1sub, hS1c, card_fiberAbs]
    have h0s : ∑ i ∈ fiberAbs e 0, (vR i).natAbs =
        min c0 (24 - max (c3 + c3 / 2 + c2 + (c1 + 1) / 2) (2 * c3 - c3 / 2 + c2 + (c1 - (c1 + 1) / 2))) := by
      have hcongr : ∀ i ∈ fiberAbs e 0, (vR i).natAbs = (if f0 i ≠ 0 then 1 else 0) := by
        intro i hi
        have h0 : (e i).natAbs = 0 := (Finset.mem_filter.1 hi).2
        have hfa := hf0_abs i
        simp only [vR, h0, show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide,
          show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, Int.natAbs_neg]
        split_ifs with hne <;> omega
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, mul_one, hf0_card]
      rfl
    rw [h3s, h2s, h1s, h0s]
    omega
  exact ⟨hsum, habsL, hL_norm, habsR, hR_norm⟩

/-- Deterministic Level-1 split of ANY `v ∈ [-2, 2]^{32}` with `l1Norm v ≤ 24` into
`v = e1 + e2` with `e1, e2 ∈ eLeaf32` (`wt ≤ 12`). -/
theorem exists_eLeaf32_split {v : Fin 32 → ℤ} (hv2 : ∀ i, (v i).natAbs ≤ 2) (hL1 : l1Norm v ≤ 24) :
    ∃ e1 ∈ eLeaf32, ∃ e2 ∈ eLeaf32, e1 + e2 = v := by
  have h1_count : 2 * countAbs v 2 + countAbs v 1 = l1Norm v := by
    have h := l1Norm_eq_counts_le3 v (fun i => le_trans (hv2 i) (by decide))
    have h3 : countAbs v 3 = 0 := by
      rw [countAbs, fiberAbs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; have := hv2 i; omega
    omega
  -- Pick S1 ⊆ fiberAbs v 1 of size (countAbs v 1) / 2
  obtain ⟨S1, hS1sub, hS1c⟩ := Finset.exists_subset_card_eq
    (show (fiberAbs v 1).card / 2 ≤ (fiberAbs v 1).card from Nat.div_le_self _ 2)
  let e1 : Fin 32 → ℤ := fun i =>
    if (v i).natAbs = 2 then intSgn (v i)
    else if (v i).natAbs = 1 then (if i ∈ S1 then 0 else v i)
    else 0
  let e2 : Fin 32 → ℤ := fun i =>
    if (v i).natAbs = 2 then intSgn (v i)
    else if (v i).natAbs = 1 then (if i ∈ S1 then v i else 0)
    else 0
  have hsum : e1 + e2 = v := by
    funext i
    dsimp [e1, e2]
    have hvi := hv2 i
    interval_cases h : (v i).natAbs
    · simp only [show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero]
      exact (Int.natAbs_eq_zero.1 h).symm
    · simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]; split_ifs <;> ring
    · simp only [↓reduceIte]
      have hs := intSgn_mul_natAbs (v i); rw [h] at hs; norm_num at hs; linarith
  have he1_abs : ∀ i, (e1 i).natAbs ≤ 1 := by
    intro i; dsimp [e1]
    split_ifs with h2 h1
    · rw [intSgn_natAbs (by omega)]
    · simp
    · omega
    · simp
  have he2_abs : ∀ i, (e2 i).natAbs ≤ 1 := by
    intro i; dsimp [e2]
    split_ifs with h2 h1
    · rw [intSgn_natAbs (by omega)]
    · omega
    · simp
    · simp
  have hwt1 : hammingWt e1 ≤ 12 := by
    have hsub : (Finset.univ.filter fun i : Fin 32 => e1 i ≠ 0) ⊆ fiberAbs v 2 ∪ (fiberAbs v 1 \ S1) := by
      intro i hi
      have hne := (Finset.mem_filter.1 hi).2
      have hvi := hv2 i
      dsimp [e1] at hne
      interval_cases h : (v i).natAbs
      · simp at hne
      · simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hne
        have hni : i ∉ S1 := by intro hS; simp [hS] at hne
        exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, hni⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_sdiff_of_subset hS1sub, hS1c, card_fiberAbs, card_fiberAbs] at hc
    unfold hammingWt; omega
  have hwt2 : hammingWt e2 ≤ 12 := by
    have hsub : (Finset.univ.filter fun i : Fin 32 => e2 i ≠ 0) ⊆ fiberAbs v 2 ∪ S1 := by
      intro i hi
      have hne := (Finset.mem_filter.1 hi).2
      have hvi := hv2 i
      dsimp [e2] at hne
      interval_cases h : (v i).natAbs
      · simp at hne
      · simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hne
        have hiS : i ∈ S1 := by by_contra hni; simp [hni] at hne
        exact Finset.mem_union_right _ hiS
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hS1c, card_fiberAbs, card_fiberAbs] at hc
    unfold hammingWt; omega
  refine ⟨e1, ?_, e2, ?_, hsum⟩
  · rw [mem_leafSet_abs]; exact ⟨he1_abs, hwt1⟩
  · rw [mem_leafSet_abs]; exact ⟨he2_abs, hwt2⟩

/-- Exact cardinality of `rootRepsEMid32 e`. -/
lemma card_rootRepsEMid32 {e : Fin 32 → ℤ} (_he3 : ∀ i, (e i).natAbs ≤ 3) :
    let c0 := countAbs e 0
    let c1 := countAbs e 1
    let c2 := countAbs e 2
    let c3 := countAbs e 3
    let lL := c3 + c3 / 2 + c2 + (c1 + 1) / 2
    let lR := 2 * c3 - c3 / 2 + c2 + (c1 - (c1 + 1) / 2)
    let k0 := min c0 (24 - max lL lR)
    (rootRepsEMid32 e).card =
      c3.choose (c3 / 2) *
      (c2.choose (2 * (c2 / 3)) * (2 * (c2 / 3)).choose (c2 / 3)) *
      c1.choose ((c1 + 1) / 2) *
      (c0.choose k0 * 2 ^ k0) := by
  unfold rootRepsEMid32
  rw [Finset.card_image_of_injOn]
  · simp only [Finset.card_product, Finset.card_sigma, Finset.card_powersetCard, card_zeroSplitSet]
    have hD2 : (∑ S ∈ (fiberAbs e 2).powersetCard (2 * ((fiberAbs e 2).card / 3)),
        S.card.choose ((fiberAbs e 2).card / 3)) =
        (countAbs e 2).choose (2 * (countAbs e 2 / 3)) *
          (2 * (countAbs e 2 / 3)).choose (countAbs e 2 / 3) := by
      have hfib : ∀ S ∈ (fiberAbs e 2).powersetCard (2 * ((fiberAbs e 2).card / 3)),
          S.card.choose ((fiberAbs e 2).card / 3) =
          (2 * (countAbs e 2 / 3)).choose (countAbs e 2 / 3) := by
        intro S hS; rw [(Finset.mem_powersetCard.1 hS).2, card_fiberAbs]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
        card_fiberAbs]
    rw [hD2]
    simp only [card_fiberAbs]
    ring
  · intro ⟨S3a, ⟨S2_20a, S2_La⟩, S1a, f0a⟩ ha ⟨S3b, ⟨S2_20b, S2_Lb⟩, S1b, f0b⟩ hb heq
    have hfst := congrArg Prod.fst heq
    have ha1 := Finset.mem_product.1 ha; have ha2 := Finset.mem_product.1 ha1.2
    have ha3 := Finset.mem_product.1 ha2.2
    have hS3a := ha1.1; have hD2a := ha2.1; have hS1a := ha3.1; have hf0a := ha3.2
    have hb1 := Finset.mem_product.1 hb; have hb2 := Finset.mem_product.1 hb1.2
    have hb3 := Finset.mem_product.1 hb2.2
    have hS3b := hb1.1; have hD2b := hb2.1; have hS1b := hb3.1; have hf0b := hb3.2
    have hS3asub := (Finset.mem_powersetCard.1 hS3a).1
    have hS3bsub := (Finset.mem_powersetCard.1 hS3b).1
    have hS2_20asub := (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hD2a).1).1
    have hS2_20bsub := (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hD2b).1).1
    have hS2_Lasub := (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hD2a).2).1
    have hS2_Lbsub := (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hD2b).2).1
    have hS1asub := (Finset.mem_powersetCard.1 hS1a).1
    have hS1bsub := (Finset.mem_powersetCard.1 hS1b).1
    have hf0a_out := (mem_zeroSplitSet hf0a).1
    have hf0b_out := (mem_zeroSplitSet hf0b).1
    dsimp only at hf0a_out hf0b_out
    have hS3_eq : S3a = S3b := by
      ext i; constructor <;> intro hi
      · have h3 : (e i).natAbs = 3 := (Finset.mem_filter.1 (hS3asub hi)).2
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h3, ↓reduceIte, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte] at hfi
        rw [Int.natAbs_mul, intSgn_natAbs (by omega)] at hfi; omega
      · have h3 : (e i).natAbs = 3 := (Finset.mem_filter.1 (hS3bsub hi)).2
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h3, ↓reduceIte, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte] at hfi
        rw [Int.natAbs_mul, intSgn_natAbs (by omega)] at hfi; omega
    have hS2_20_eq : S2_20a = S2_20b := by
      ext i; constructor <;> intro hi
      · have h2 : (e i).natAbs = 2 := (Finset.mem_filter.1 (hS2_20asub hi)).2
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte, intSgn_natAbs (by omega : e i ≠ 0)] at hfi
        split_ifs at hfi
        · rw [Int.natAbs_mul, intSgn_natAbs (by omega)] at hfi; omega
        · simp at hfi
      · have h2 : (e i).natAbs = 2 := (Finset.mem_filter.1 (hS2_20bsub hi)).2
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte, intSgn_natAbs (by omega : e i ≠ 0)] at hfi
        split_ifs at hfi
        · rw [Int.natAbs_mul, intSgn_natAbs (by omega)] at hfi; omega
        · simp at hfi
    have hS2_L_eq : S2_La = S2_Lb := by
      ext i; constructor <;> intro hi
      · have h20a : i ∈ S2_20a := hS2_Lasub hi
        have h20b : i ∈ S2_20b := hS2_20_eq ▸ h20a
        have h2 : (e i).natAbs = 2 := (Finset.mem_filter.1 (hS2_20asub h20a)).2
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, h20a, h20b, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte, Int.natAbs_mul, intSgn_natAbs (by omega : e i ≠ 0)] at hfi
        omega
      · have h20b : i ∈ S2_20b := hS2_Lbsub hi
        have h20a : i ∈ S2_20a := hS2_20_eq.symm ▸ h20b
        have h2 : (e i).natAbs = 2 := (Finset.mem_filter.1 (hS2_20bsub h20b)).2
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, h20a, h20b, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte, Int.natAbs_mul, intSgn_natAbs (by omega : e i ≠ 0)] at hfi
        omega
    have hS1_eq : S1a = S1b := by
      ext i; constructor <;> intro hi
      · have h1 : (e i).natAbs = 1 := (Finset.mem_filter.1 (hS1asub hi)).2
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h1, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte] at hfi; omega
      · have h1 : (e i).natAbs = 1 := (Finset.mem_filter.1 (hS1bsub hi)).2
        have hfi := congrArg Int.natAbs (congrFun hfst i)
        simp only [h1, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, hi] at hfi
        by_contra hni; simp only [hni, ↓reduceIte] at hfi; omega
    have hf0_eq : f0a = f0b := by
      funext i
      by_cases h0 : (e i).natAbs = 0
      · have hfi := congrFun hfst i
        simpa only [h0, show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide,
          show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] using hfi
      · have hni : i ∉ fiberAbs e 0 := by
          simp only [fiberAbs, Finset.mem_filter, Finset.mem_univ, true_and]; exact h0
        rw [hf0a_out i hni, hf0b_out i hni]
    subst hS3_eq hS2_20_eq hS2_L_eq hS1_eq hf0_eq
    rfl

/-- Uniform squared lower bound on `(rootRepsEMid32 e).card` for EVERY `TypicalEMid32 e`:
`4 ^ 47 * 9 ^ 11 ≤ (rootRepsEMid32 e).card ^ 2 * (66 * 14 * 34 ^ 2) * (16 ^ 11 * 16 ^ 6)`. -/
lemma card_rootRepsEMid32_sq_ge {e : Fin 32 → ℤ} (he : TypicalEMid32 e) :
    4 ^ 47 * 9 ^ 11 ≤ (rootRepsEMid32 e).card ^ 2 * (66 * 14 * 34 ^ 2) * (16 ^ 11 * 16 ^ 6) := by
  obtain ⟨he3, hL1, hc3, hc1⟩ := he
  set c0 := countAbs e 0
  set c1 := countAbs e 1
  set c2 := countAbs e 2
  set c3 := countAbs e 3
  set lL := c3 + c3 / 2 + c2 + (c1 + 1) / 2
  set lR := 2 * c3 - c3 / 2 + c2 + (c1 - (c1 + 1) / 2)
  set k0 := min c0 (24 - max lL lR)
  have hsum : c0 + c1 + c2 + c3 = 32 := sum_countAbs_le3 e he3
  have hL1_c : c1 + 2 * c2 + 3 * c3 ≤ 46 := by rw [← l1Norm_eq_counts_le3 e he3]; exact hL1
  have hc2_le : c2 ≤ 20 := by omega
  have hcard := card_rootRepsEMid32 he3
  dsimp only at hcard
  have hc1_symm : c1.choose ((c1 + 1) / 2) = c1.choose (c1 / 2) := by
    rw [← Nat.choose_symm (by omega : c1 / 2 ≤ c1)]
    congr 1; omega
  have hw_c3 := choose_half_sq_mul_ge c3
  have hw_c1 := choose_half_sq_mul_ge c1
  have ht_c2 := three_pow_le_trinom_34 c2 (by omega)
  have hd_c3 : 2 * c3 + 2 ≤ 14 := by omega
  have hd_c1 : 2 * c1 + 2 ≤ 66 := by omega
  have hcomb : 4 ^ c3 * 9 ^ c2 * 4 ^ c1 * (c0.choose k0 * 2 ^ k0) ^ 2 ≤
      (rootRepsEMid32 e).card ^ 2 * (66 * 14 * 34 ^ 2) := by
    have ht_sq : 9 ^ c2 ≤ 34 ^ 2 * (c2.choose (2 * (c2 / 3)) * (2 * (c2 / 3)).choose (c2 / 3)) ^ 2 := by
      have h := Nat.pow_le_pow_left ht_c2 2
      rw [mul_pow, ← pow_mul, mul_comm c2 2, pow_mul] at h
      exact h
    have h3 : 4 ^ c3 * 9 ^ c2 * 4 ^ c1 ≤
        ((c3.choose (c3 / 2)) ^ 2 * (2 * c3 + 2)) *
        (34 ^ 2 * (c2.choose (2 * (c2 / 3)) * (2 * (c2 / 3)).choose (c2 / 3)) ^ 2) *
        ((c1.choose (c1 / 2)) ^ 2 * (2 * c1 + 2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul hw_c3 ht_sq) hw_c1
    calc 4 ^ c3 * 9 ^ c2 * 4 ^ c1 * (c0.choose k0 * 2 ^ k0) ^ 2
        ≤ (((c3.choose (c3 / 2)) ^ 2 * (2 * c3 + 2)) *
           (34 ^ 2 * (c2.choose (2 * (c2 / 3)) * (2 * (c2 / 3)).choose (c2 / 3)) ^ 2) *
           ((c1.choose (c1 / 2)) ^ 2 * (2 * c1 + 2))) * (c0.choose k0 * 2 ^ k0) ^ 2 :=
          Nat.mul_le_mul_right _ h3
      _ = (c3.choose (c3 / 2) *
            (c2.choose (2 * (c2 / 3)) * (2 * (c2 / 3)).choose (c2 / 3)) *
            c1.choose ((c1 + 1) / 2) *
            (c0.choose k0 * 2 ^ k0)) ^ 2 * ((2 * c1 + 2) * (2 * c3 + 2) * 34 ^ 2) := by
          rw [hc1_symm]; ring
      _ ≤ (rootRepsEMid32 e).card ^ 2 * (66 * 14 * 34 ^ 2) := by
          rw [← hcard]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd_c1 hd_c3))
  have hk0_le : k0 ≤ c0 := Nat.min_le_left _ _
  have hchoose_lb := choose_mul_two_pow_lower hk0_le
  by_cases hcase : c0 < 2 * k0
  · have h0 := Nat.pow_le_pow_left (hchoose_lb.2 hcase) 2
    rw [← pow_mul, mul_comm c0 2, pow_mul] at h0
    have h4_32 : 4 ^ 32 ≤ 4 ^ c3 * 9 ^ c2 * 4 ^ c1 * 4 ^ c0 := by
      have h4_le_9 : 4 ^ c2 ≤ 9 ^ c2 := Nat.pow_le_pow_left (by decide) c2
      calc 4 ^ 32 = 4 ^ (c3 + c2 + c1 + c0) := by congr 1; omega
        _ = 4 ^ c3 * 4 ^ c2 * 4 ^ c1 * 4 ^ c0 := by rw [pow_add, pow_add, pow_add]
        _ ≤ 4 ^ c3 * 9 ^ c2 * 4 ^ c1 * 4 ^ c0 := by gcongr
    have hnum : 4 ^ 47 * 9 ^ 11 ≤ 4 ^ 32 * (16 ^ 11 * 16 ^ 6) := by
      have h15 : (4 : ℕ) ^ 15 * 9 ^ 11 ≤ 16 ^ 11 * 16 ^ 6 := by norm_num
      calc 4 ^ 47 * 9 ^ 11 = 4 ^ 32 * (4 ^ 15 * 9 ^ 11) := by rw [← mul_assoc, ← pow_add]
        _ ≤ 4 ^ 32 * (16 ^ 11 * 16 ^ 6) := Nat.mul_le_mul_left _ h15
    calc 4 ^ 47 * 9 ^ 11 ≤ 4 ^ 32 * (16 ^ 11 * 16 ^ 6) := hnum
      _ ≤ (4 ^ c3 * 9 ^ c2 * 4 ^ c1 * 4 ^ c0) * (16 ^ 11 * 16 ^ 6) := Nat.mul_le_mul_right _ h4_32
      _ ≤ (4 ^ c3 * 9 ^ c2 * 4 ^ c1 * (c0.choose k0 * 2 ^ k0) ^ 2) * (16 ^ 11 * 16 ^ 6) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h0)
      _ ≤ ((rootRepsEMid32 e).card ^ 2 * (66 * 14 * 34 ^ 2)) * (16 ^ 11 * 16 ^ 6) :=
          Nat.mul_le_mul_right _ hcomb
  · have h2k0 : 2 * k0 ≤ c0 := by omega
    have h0 := Nat.pow_le_pow_left (hchoose_lb.1 h2k0) 2
    rw [← pow_mul] at h0
    by_cases hk0_eq : k0 = c0
    · have h4_32 : 4 ^ 32 ≤ 4 ^ c3 * 9 ^ c2 * 4 ^ c1 * 4 ^ (k0 * 2) := by
        have hc0z : c0 = 0 := by omega
        have h4_le_9 : 4 ^ c2 ≤ 9 ^ c2 := Nat.pow_le_pow_left (by decide) c2
        calc 4 ^ 32 = 4 ^ (c3 + c2 + c1) := by congr 1; omega
          _ = 4 ^ c3 * 4 ^ c2 * 4 ^ c1 := by rw [pow_add, pow_add]
          _ ≤ 4 ^ c3 * 9 ^ c2 * 4 ^ c1 * 4 ^ (k0 * 2) := by
              rw [show k0 * 2 = 0 by omega, pow_zero, mul_one]; gcongr
      have hnum : 4 ^ 47 * 9 ^ 11 ≤ 4 ^ 32 * (16 ^ 11 * 16 ^ 6) := by
        have h15 : (4 : ℕ) ^ 15 * 9 ^ 11 ≤ 16 ^ 11 * 16 ^ 6 := by norm_num
        calc 4 ^ 47 * 9 ^ 11 = 4 ^ 32 * (4 ^ 15 * 9 ^ 11) := by rw [← mul_assoc, ← pow_add]
          _ ≤ 4 ^ 32 * (16 ^ 11 * 16 ^ 6) := Nat.mul_le_mul_left _ h15
      calc 4 ^ 47 * 9 ^ 11 ≤ 4 ^ 32 * (16 ^ 11 * 16 ^ 6) := hnum
        _ ≤ (4 ^ c3 * 9 ^ c2 * 4 ^ c1 * 4 ^ (k0 * 2)) * (16 ^ 11 * 16 ^ 6) := Nat.mul_le_mul_right _ h4_32
        _ ≤ (4 ^ c3 * 9 ^ c2 * 4 ^ c1 * (c0.choose k0 * 2 ^ k0) ^ 2) * (16 ^ 11 * 16 ^ 6) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h0)
        _ ≤ ((rootRepsEMid32 e).card ^ 2 * (66 * 14 * 34 ^ 2)) * (16 ^ 11 * 16 ^ 6) :=
            Nat.mul_le_mul_right _ hcomb
    · have hk0_val : k0 = 24 - max lL lR := by omega
      have hmax_le : 2 * max lL lR ≤ c1 + 2 * c2 + 3 * c3 + 1 := by omega
      have hexp_ge : 47 ≤ c3 + c1 + 2 * k0 + 2 * c2 + 2 * c3 := by omega
      have h2c2_3c3 : 2 * c2 + 3 * c3 ≤ 40 := by omega
      have htrade_sq : (9 ^ 11 * (16 ^ c2 * 16 ^ c3)) ^ 2 ≤ (9 ^ c2 * (16 ^ 11 * 16 ^ 6)) ^ 2 := by
        set s := 40 - 2 * c2 - 3 * c3
        set t := 6 - c3
        have hc2_eq : 2 * c2 + s = 22 + 3 * t := by omega
        have hc3_eq : 12 = 2 * c3 + 2 * t := by omega
        have h9_le_16 : 9 ^ s ≤ 16 ^ s := Nat.pow_le_pow_left (by decide) s
        have h16_le_big : (16 ^ 3) ^ t ≤ (9 ^ 3 * 16 ^ 2) ^ t := Nat.pow_le_pow_left (by decide) t
        have hmul : (9 ^ 11 * (16 ^ c2 * 16 ^ c3)) ^ 2 * (9 ^ s * 16 ^ s) ≤
            (9 ^ c2 * (16 ^ 11 * 16 ^ 6)) ^ 2 * (9 ^ s * 16 ^ s) := by
          calc (9 ^ 11 * (16 ^ c2 * 16 ^ c3)) ^ 2 * (9 ^ s * 16 ^ s)
              = 9 ^ 22 * 16 ^ (2 * c2 + s) * 16 ^ (2 * c3) * 9 ^ s := by
                rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add 16 (2 * c2)]; ring
            _ = 9 ^ 22 * 16 ^ (22 + 3 * t) * 16 ^ (2 * c3) * 9 ^ s := by rw [hc2_eq]
            _ = 9 ^ 22 * 16 ^ 22 * 16 ^ (2 * c3) * ((16 ^ 3) ^ t * 9 ^ s) := by
                rw [pow_add 16 22, pow_mul]; ring
            _ ≤ 9 ^ 22 * 16 ^ 22 * 16 ^ (2 * c3) * ((9 ^ 3 * 16 ^ 2) ^ t * 16 ^ s) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul h16_le_big h9_le_16)
            _ = 9 ^ (22 + 3 * t) * 16 ^ 22 * 16 ^ (2 * c3 + 2 * t) * 16 ^ s := by
                rw [mul_pow, ← pow_mul, ← pow_mul, pow_add 9 22, pow_add 16 (2 * c3)]; ring
            _ = 9 ^ (2 * c2 + s) * 16 ^ 22 * 16 ^ 12 * 16 ^ s := by rw [← hc2_eq, ← hc3_eq]
            _ = (9 ^ c2 * (16 ^ 11 * 16 ^ 6)) ^ 2 * (9 ^ s * 16 ^ s) := by
                rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add 9 (2 * c2)]; ring
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      have htrade : 9 ^ 11 * (16 ^ c2 * 16 ^ c3) ≤ 9 ^ c2 * (16 ^ 11 * 16 ^ 6) :=
        (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).1 htrade_sq
      have hmain : 4 ^ 47 * 9 ^ 11 ≤ (4 ^ c3 * 9 ^ c2 * 4 ^ c1 * 4 ^ (k0 * 2)) * (16 ^ 11 * 16 ^ 6) := by
        have hmul : 4 ^ 47 * 9 ^ 11 * (16 ^ c2 * 16 ^ c3) ≤
            ((4 ^ c3 * 9 ^ c2 * 4 ^ c1 * 4 ^ (k0 * 2)) * (16 ^ 11 * 16 ^ 6)) * (16 ^ c2 * 16 ^ c3) := by
          calc 4 ^ 47 * 9 ^ 11 * (16 ^ c2 * 16 ^ c3)
              = 4 ^ 47 * (9 ^ 11 * (16 ^ c2 * 16 ^ c3)) := by ring
            _ ≤ 4 ^ (c3 + c1 + 2 * k0 + 2 * c2 + 2 * c3) * (9 ^ c2 * (16 ^ 11 * 16 ^ 6)) :=
                Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hexp_ge) htrade
            _ = ((4 ^ c3 * 9 ^ c2 * 4 ^ c1 * 4 ^ (k0 * 2)) * (16 ^ 11 * 16 ^ 6)) * (16 ^ c2 * 16 ^ c3) := by
                have h16a : (4 : ℕ) ^ (2 * c2) = 16 ^ c2 := by rw [pow_mul]; rfl
                have h16b : (4 : ℕ) ^ (2 * c3) = 16 ^ c3 := by rw [pow_mul]; rfl
                rw [pow_add, pow_add, pow_add, pow_add, h16a, h16b, mul_comm k0 2]
                ring
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      calc 4 ^ 47 * 9 ^ 11
          ≤ (4 ^ c3 * 9 ^ c2 * 4 ^ c1 * 4 ^ (k0 * 2)) * (16 ^ 11 * 16 ^ 6) := hmain
        _ ≤ (4 ^ c3 * 9 ^ c2 * 4 ^ c1 * (c0.choose k0 * 2 ^ k0) ^ 2) * (16 ^ 11 * 16 ^ 6) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h0)
        _ ≤ ((rootRepsEMid32 e).card ^ 2 * (66 * 14 * 34 ^ 2)) * (16 ^ 11 * 16 ^ 6) :=
            Nat.mul_le_mul_right _ hcomb

/-! #### 5D: Combined Root Representation Lower Bound (`128 * R_total ≥ 3329 ^ 68`) -/

/-- **Combined Root Representation Lower Bound for ML-KEM-512**:
For EVERY `TypicalKeySE s e`, the total number of Level-2 representations across
`H_0`, `H_1`, and `E_mid` satisfies:
`3329 ^ 68 ≤ 128 * ((rootReps274 (vecHalf 0 s e)).card * (rootReps274 (vecHalf 1 s e)).card * (rootRepsEMid32 (vecEMid s e)).card)`. -/
theorem card_combined_rootReps_ge {s e : Fin 2 → Negacyclic ℤ (2 ^ 8)} (h : TypicalKeySE s e) :
    3329 ^ 68 ≤
      128 * ((rootReps274 (vecHalf 0 s e)).card *
             (rootReps274 (vecHalf 1 s e)).card *
             (rootRepsEMid32 (vecEMid s e)).card) := by
  obtain ⟨hH0, hH1, hMid, _, _⟩ := h
  have h0 := card_rootReps274_pow6_ge hH0
  have h1 := card_rootReps274_pow6_ge hH1
  have hm := card_rootRepsEMid32_sq_ge hMid
  rw [mul_assoc] at hm
  dsimp only at h0 h1
  let D0 := 5 ^ 11 * 25000 ^ 100 * (46 * 156 * 80 * 74 * 364 * 350 * 16 * (12 * 22)) ^ 3
  let Dm := (66 * 14 * 34 ^ 2) * (16 ^ 11 * 16 ^ 6)
  let D := D0 ^ 2 * Dm ^ 3
  have hprod : (2 ^ 1641 * 8 ^ 252 * 46656 ^ 100 * 9 ^ 3) ^ 2 * (4 ^ 47 * 9 ^ 11) ^ 3 ≤
      ((rootReps274 (vecHalf 0 s e)).card * (rootReps274 (vecHalf 1 s e)).card *
        (rootRepsEMid32 (vecEMid s e)).card) ^ 6 * D := by
    have habstr : ∀ (A B R0 R1 Rm d0 dm : ℕ),
        A ≤ R0 ^ 6 * d0 → A ≤ R1 ^ 6 * d0 → B ≤ Rm ^ 2 * dm →
        A ^ 2 * B ^ 3 ≤ (R0 * R1 * Rm) ^ 6 * (d0 ^ 2 * dm ^ 3) := by
      intro A B R0 R1 Rm d0 dm h0' h1' hm'
      have h01' := Nat.mul_le_mul h0' h1'
      have h01m' := Nat.mul_le_mul h01' (Nat.pow_le_pow_left hm' 3)
      calc A ^ 2 * B ^ 3 = (A * A) * B ^ 3 := by ring
        _ ≤ (R0 ^ 6 * d0 * (R1 ^ 6 * d0)) * (Rm ^ 2 * dm) ^ 3 := h01m'
        _ = (R0 * R1 * Rm) ^ 6 * (d0 ^ 2 * dm ^ 3) := by ring
    exact habstr (2 ^ 1641 * 8 ^ 252 * 46656 ^ 100 * 9 ^ 3) (4 ^ 47 * 9 ^ 11)
      (rootReps274 (vecHalf 0 s e)).card (rootReps274 (vecHalf 1 s e)).card
      (rootRepsEMid32 (vecEMid s e)).card D0 Dm h0 h1 hm
  -- Pure numerical check: (3329^68)^6 * D ≤ 128^6 * LHS (ALL exponents < 256, ZERO big evals!)
  have hnum : (3329 ^ 68) ^ 6 * D ≤
      128 ^ 6 * ((2 ^ 1641 * 8 ^ 252 * 46656 ^ 100 * 9 ^ 3) ^ 2 * (4 ^ 47 * 9 ^ 11) ^ 3) := by
    dsimp only [D, D0, Dm]
    have h25000 : (25000 : ℕ) = 2 ^ 3 * 5 ^ 5 := by norm_num
    have h46656 : (46656 : ℕ) = 2 ^ 6 * 3 ^ 6 := by norm_num
    have hden_val : (46 * 156 * 80 * 74 * 364 * 350 * 16 * (12 * 22) : ℕ) = 2 ^ 18 * 87208246125 := by
      norm_num
    rw [h25000, h46656, hden_val]
    have hmul_pow_nat : ∀ a b n : ℕ, (a * b) ^ n = a ^ n * b ^ n := mul_pow
    have hpow_mul_nat : ∀ a m n : ℕ, (a ^ m) ^ n = a ^ (m * n) := fun a m n => (pow_mul a m n).symm
    have hlhs_eq : (3329 ^ 68) ^ 6 *
        ((5 ^ 11 * (2 ^ 3 * 5 ^ 5) ^ 100 * (2 ^ 18 * 87208246125) ^ 3) ^ 2 *
         (66 * 14 * 34 ^ 2 * (16 ^ 11 * 16 ^ 6)) ^ 3) =
        2 ^ 912 * (3329 ^ 408 * 5 ^ 1022 * (87208246125 ^ 6 * (66 * 14 * 34 ^ 2) ^ 3)) := by
      have h16 : (16 : ℕ) ^ 11 * 16 ^ 6 = 2 ^ 68 := by
        rw [← pow_add, show (16 : ℕ) = 2 ^ 4 by rfl, ← pow_mul]
      rw [h16]
      simp only [hmul_pow_nat, hpow_mul_nat]
      have h2s : 2 ^ (3 * 100 * 2) * 2 ^ (18 * 3 * 2) * 2 ^ (68 * 3) = 2 ^ 912 := by
        rw [← pow_add, ← pow_add, show 3 * 100 * 2 + 18 * 3 * 2 + 68 * 3 = 912 by decide]
      have h5s : 5 ^ (11 * 2) * 5 ^ (5 * 100 * 2) = 5 ^ 1022 := by
        rw [← pow_add, show 11 * 2 + 5 * 100 * 2 = 1022 by decide]
      have hrearr : ∀ q1 f1 t1 f2 t2 q2 q3 t3 : ℕ,
          q1 * ((f1 * (t1 * f2) * (t2 * q2)) * (q3 * t3)) =
          (t1 * t2 * t3) * (q1 * (f1 * f2) * (q2 * q3)) := fun _ _ _ _ _ _ _ _ => by ring
      rw [hrearr, h2s, h5s, show 68 * 6 = 408 by decide, show 3 * 2 = 6 by decide]
    have hrhs_eq : 128 ^ 6 * ((2 ^ 1641 * 8 ^ 252 * (2 ^ 6 * 3 ^ 6) ^ 100 * 9 ^ 3) ^ 2 *
        (4 ^ 47 * 9 ^ 11) ^ 3) =
        2 ^ 912 * (2 ^ 5406 * 3 ^ 1278) := by
      rw [show (128 : ℕ) = 2 ^ 7 by rfl, show (8 : ℕ) = 2 ^ 3 by rfl,
        show (4 : ℕ) = 2 ^ 2 by rfl, show (9 : ℕ) = 3 ^ 2 by rfl]
      simp only [hmul_pow_nat, hpow_mul_nat]
      have h2tot : 2 ^ (7 * 6) * 2 ^ (1641 * 2) * 2 ^ (3 * 252 * 2) * 2 ^ (6 * 100 * 2) * 2 ^ (2 * 47 * 3) =
          2 ^ 912 * 2 ^ 5406 := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
          show 7 * 6 + 1641 * 2 + 3 * 252 * 2 + 6 * 100 * 2 + 2 * 47 * 3 = 912 + 5406 by decide]
      have h3tot : 3 ^ (6 * 100 * 2) * 3 ^ (2 * 3 * 2) * 3 ^ (2 * 11 * 3) = 3 ^ 1278 := by
        rw [← pow_add, ← pow_add, show 6 * 100 * 2 + 2 * 3 * 2 + 2 * 11 * 3 = 1278 by decide]
      have hrearr : ∀ t1 t2 t3 t4 r1 r2 t5 r3 : ℕ,
          t1 * ((t2 * t3 * (t4 * r1) * r2) * (t5 * r3)) =
          (t1 * t2 * t3 * t4 * t5) * (r1 * r2 * r3) := fun _ _ _ _ _ _ _ _ => by ring
      rw [hrearr, h2tot, h3tot, mul_assoc]
    rw [hlhs_eq, hrhs_eq]
    refine Nat.mul_le_mul_left _ ?_
    have hc1 : (3329 : ℕ) ^ 24 ≤ 2 ^ 216 * 3 ^ 41 := by norm_num
    have hc2 : (5 : ℕ) ^ 14 ≤ 2 ^ 23 * 3 ^ 6 := by norm_num
    have hc3 : (87208246125 : ℕ) ^ 6 * (66 * 14 * 34 ^ 2) ^ 3 ≤ 2 ^ 55 * 3 ^ 143 := by norm_num
    have h1p := Nat.pow_le_pow_left hc1 17
    have h2p := Nat.pow_le_pow_left hc2 73
    have hprod_le := Nat.mul_le_mul (Nat.mul_le_mul h1p h2p) hc3
    have hl_eq : 3329 ^ 408 * 5 ^ 1022 * (87208246125 ^ 6 * (66 * 14 * 34 ^ 2) ^ 3) =
        (3329 ^ 24) ^ 17 * (5 ^ 14) ^ 73 * (87208246125 ^ 6 * (66 * 14 * 34 ^ 2) ^ 3) := by
      rw [← pow_mul, ← pow_mul, show 24 * 17 = 408 by decide, show 14 * 73 = 1022 by decide]
    have hr_eq : (2 ^ 216 * 3 ^ 41) ^ 17 * (2 ^ 23 * 3 ^ 6) ^ 73 * (2 ^ 55 * 3 ^ 143) =
        2 ^ 5406 * 3 ^ 1278 := by
      simp only [hmul_pow_nat, hpow_mul_nat]
      have h2e : 2 ^ (216 * 17) * 2 ^ (23 * 73) * 2 ^ 55 = 2 ^ 5406 := by
        rw [← pow_add, ← pow_add, show 216 * 17 + 23 * 73 + 55 = 5406 by decide]
      have h3e : 3 ^ (41 * 17) * 3 ^ (6 * 73) * 3 ^ 143 = 3 ^ 1278 := by
        rw [← pow_add, ← pow_add, show 41 * 17 + 6 * 73 + 143 = 1278 by decide]
      have hrearr : ∀ t1 r1 t2 r2 t3 r3 : ℕ,
          (t1 * r1) * (t2 * r2) * (t3 * r3) = (t1 * t2 * t3) * (r1 * r2 * r3) :=
        fun _ _ _ _ _ _ => by ring
      rw [hrearr, h2e, h3e]
    rw [hl_eq, ← hr_eq]
    exact hprod_le
  have hpow6 : (3329 ^ 68) ^ 6 * D ≤
      (128 * ((rootReps274 (vecHalf 0 s e)).card * (rootReps274 (vecHalf 1 s e)).card *
        (rootRepsEMid32 (vecEMid s e)).card)) ^ 6 * D := by
    calc (3329 ^ 68) ^ 6 * D
        ≤ 128 ^ 6 * ((2 ^ 1641 * 8 ^ 252 * 46656 ^ 100 * 9 ^ 3) ^ 2 * (4 ^ 47 * 9 ^ 11) ^ 3) := hnum
      _ ≤ 128 ^ 6 * (((rootReps274 (vecHalf 0 s e)).card * (rootReps274 (vecHalf 1 s e)).card *
            (rootRepsEMid32 (vecEMid s e)).card) ^ 6 * D) := Nat.mul_le_mul_left _ hprod
      _ = _ := by rw [← mul_assoc, ← mul_pow]
  have hD_pos : 0 < D := by
    have hD0 : 0 < D0 := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide))
    have hDm : 0 < Dm := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    exact Nat.mul_pos (Nat.pow_pos hD0) (Nat.pow_pos hDm)
  have h6 : (3329 ^ 68) ^ 6 ≤
      (128 * ((rootReps274 (vecHalf 0 s e)).card * (rootReps274 (vecHalf 1 s e)).card *
        (rootRepsEMid32 (vecEMid s e)).card)) ^ 6 :=
    Nat.le_of_mul_le_mul_right hpow6 hD_pos
  exact (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).1 h6

end QL.MLKEMn256.QuantumBacktrack


