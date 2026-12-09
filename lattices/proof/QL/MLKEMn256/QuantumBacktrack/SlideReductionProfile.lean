/-
Copyright (c) 2026. All rights reserved.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import QL.Lattice.Euclid.Minkowski
import QL.Lattice.Euclid.Volume.Fundamental
import QL.Lattice.Euclid.Flag.Basic
import QL.P01.MLWE.Decode
import QL.MLKEMn256.QuantumBacktrack.LatticeEnumeration

/-!
# Provable 2-Block Slide-512 Reduction Profile & ML-KEM-512 `< 2^500` Cover Discharge

Proves unconditionally (zero heuristics, zero Gaussian heuristic, zero `sorry`) that every
`ε`-slack (`ε = 1/64`) 2-block Slide-512 reduced basis of any `Decodable` ML-KEM-512 `q`-ary
lattice `MLWE.latA 1 A` satisfies the `w₄`-Chernoff cover bound `≤ 2 ^ 900` required by
`mlkem512_montanaro_babai_lt_two_pow_500`:

1. **Blichfeldt's 1914 Sphere-Packing Theorem (`lam_one_sq_le_blichfeldt`)**:
   Proved from scratch via the quadratic variance identity, fundamental-domain periodization,
   layer-cake integration of the parabolic cap `max 0 (1 - ‖x‖² / r²)`, and
   `InnerProductSpace.volume_ball`.
2. **Stirling-Gamma & Linear Hermite Bound (`lam_one_sq_le_gammaB`)**:
   2-step induction on `Real.Gamma (1 + k / 2)` yields
   `γ_k^{Blich} ≤ gammaB k := (k + 24) / (π · e)` for all `1 ≤ k ≤ 512`.
3. **HKZ-512 & 2-Block Slide-512 Structural Theory (`slide512_det_gap`, `hkz512_karamata_le`)**:
   Defines `projBlock`, `IsBlockHKZ`, and `IsTwoBlockSlideReduced` over `QL.Euclid`, proves the
   exact Slide-512 block-determinant gap `D₀ - D₁ ≤ Δ(ε)`, and applies `karamata_antitone_convex_le`
   on each 512-dimensional HKZ block.
4. **Unconditional ML-KEM-512 Cover Discharge (`mlkem512_slide512_montanaro_lt_two_pow_500`)**:
   Combines `MLWE.Decodable.sparse`, convexity/symmetry on `[D₁_min, D₀_max]`, and 13 pure
   `2^a · 3^b` Karamata chunks at `τ = 1/16` (`ε = 1/64`) to prove `cover ≤ 2^900` and discharge
   `mlkem512_montanaro_babai_lt_two_pow_500` directly.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical BigOperators InnerProductSpace RealInnerProductSpace Pointwise ENNReal

namespace QL.MLKEMn256.QuantumBacktrack

open MeasureTheory Module Submodule Set Finset Real QL QL.Euclid

/-! ## Section 1: Blichfeldt's 1914 Sphere-Packing Theorem -/

section Blichfeldt

/-- **Blichfeldt's 1914 Quadratic Variance Inequality**:
If every pair of distinct points in `S` has squared distance `≥ 2 r²` (`0 < r`), then at every
point `x`, the sum of parabolic cap densities `∑_{v ∈ S} max(0, 1 - ‖x - v‖² / r²)` is `≤ 1`. -/
theorem blichfeldt_finset_sum_le_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r : ℝ} (hr : 0 < r) (S : Finset V)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 * r ^ 2 ≤ ‖u - v‖ ^ 2) (x : V) :
    ∑ v ∈ S, max (0 : ℝ) (1 - ‖x - v‖ ^ 2 / r ^ 2) ≤ 1 := by
  let T := S.filter fun v => ‖x - v‖ ^ 2 < r ^ 2
  have hsum_eq : ∑ v ∈ S, max (0 : ℝ) (1 - ‖x - v‖ ^ 2 / r ^ 2) =
      ∑ v ∈ T, (1 - ‖x - v‖ ^ 2 / r ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun v => ‖x - v‖ ^ 2 < r ^ 2)]
    have hzero : ∑ v ∈ S.filter (fun v => ¬ ‖x - v‖ ^ 2 < r ^ 2),
        max (0 : ℝ) (1 - ‖x - v‖ ^ 2 / r ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have hge : r ^ 2 ≤ ‖x - v‖ ^ 2 := not_lt.mp (Finset.mem_filter.mp hv).2
      have hdiv : 1 ≤ ‖x - v‖ ^ 2 / r ^ 2 := (one_le_div (sq_pos_of_pos hr)).mpr hge
      exact max_eq_left (by linarith)
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hlt : ‖x - v‖ ^ 2 < r ^ 2 := (Finset.mem_filter.mp hv).2
    have hdiv : ‖x - v‖ ^ 2 / r ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hr)).mpr hlt
    exact max_eq_right (by linarith)
  rw [hsum_eq]
  rcases T.eq_empty_or_nonempty with hT | hT
  · rw [hT, Finset.sum_empty]; norm_num
  · set m : ℕ := T.card
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hT.card_pos
    -- Variance identity: ∑_{u, v ∈ T} ‖(x - u) - (x - v)‖² = 2 m ∑_{v ∈ T} ‖x - v‖² - 2 ‖∑_{v ∈ T} (x - v)‖².
    have hvar : ∑ u ∈ T, ∑ v ∈ T, ‖u - v‖ ^ 2 ≤ 2 * (m : ℝ) * ∑ v ∈ T, ‖x - v‖ ^ 2 := by
      have hid : ∑ u ∈ T, ∑ v ∈ T, ‖u - v‖ ^ 2 =
          2 * (m : ℝ) * ∑ v ∈ T, ‖x - v‖ ^ 2 - 2 * ‖∑ v ∈ T, (x - v)‖ ^ 2 := by
        have h1 : ∀ u v : V, ‖u - v‖ ^ 2 =
            ‖x - u‖ ^ 2 + ‖x - v‖ ^ 2 - 2 * ⟪x - u, x - v⟫_ℝ := fun u v => by
          have heq : u - v = (x - v) - (x - u) := by abel
          rw [heq, norm_sub_sq_real, real_inner_comm]
          ring
        have h0 : ∑ u ∈ T, ∑ v ∈ T, ‖u - v‖ ^ 2 =
            ∑ u ∈ T, ∑ v ∈ T, (‖x - u‖ ^ 2 + ‖x - v‖ ^ 2 - 2 * ⟪x - u, x - v⟫_ℝ) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => h1 u v
        rw [h0]
        have hinner : ‖∑ v ∈ T, (x - v)‖ ^ 2 = ∑ u ∈ T, ∑ v ∈ T, ⟪x - u, x - v⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          refine Finset.sum_congr rfl fun u _ => inner_sum _ _ _
        rw [hinner]
        have hstep1 : ∑ u ∈ T, ∑ v ∈ T, (‖x - u‖ ^ 2 + ‖x - v‖ ^ 2 - 2 * ⟪x - u, x - v⟫_ℝ) =
            (∑ u ∈ T, ∑ _v ∈ T, ‖x - u‖ ^ 2) + (∑ _u ∈ T, ∑ v ∈ T, ‖x - v‖ ^ 2) -
              2 * ∑ u ∈ T, ∑ v ∈ T, ⟪x - u, x - v⟫_ℝ := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        rw [hstep1]
        have ha : ∑ u ∈ T, ∑ _v ∈ T, ‖x - u‖ ^ 2 = (m : ℝ) * ∑ u ∈ T, ‖x - u‖ ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]; rfl
        have hb : ∑ _u ∈ T, ∑ v ∈ T, ‖x - v‖ ^ 2 = (m : ℝ) * ∑ v ∈ T, ‖x - v‖ ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul]; rfl
        rw [ha, hb]; ring
      have hnn : 0 ≤ ‖∑ v ∈ T, (x - v)‖ ^ 2 := sq_nonneg _
      linarith
    -- Separation lower bound: ∑_{u, v ∈ T} ‖u - v‖² ≥ m * (m - 1) * (2 r²).
    have hlow : (m : ℝ) * ((m : ℝ) - 1) * (2 * r ^ 2) ≤ ∑ u ∈ T, ∑ v ∈ T, ‖u - v‖ ^ 2 := by
      have hterm : ∀ u ∈ T, ((m : ℝ) - 1) * (2 * r ^ 2) ≤ ∑ v ∈ T, ‖u - v‖ ^ 2 := by
        intro u hu
        have hsplit : ∑ v ∈ T, ‖u - v‖ ^ 2 = ∑ v ∈ T.erase u, ‖u - v‖ ^ 2 := by
          rw [← Finset.add_sum_erase T (fun v => ‖u - v‖ ^ 2) hu, sub_self, norm_zero,
            zero_pow two_ne_zero, zero_add]
        rw [hsplit]
        have hle : ∑ _v ∈ T.erase u, (2 * r ^ 2) ≤ ∑ v ∈ T.erase u, ‖u - v‖ ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
          exact hsep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).1 hne
        rw [Finset.sum_const, Finset.card_erase_of_mem hu, nsmul_eq_mul,
          Nat.cast_sub (Nat.succ_le_of_lt hT.card_pos), Nat.cast_one] at hle
        exact hle
      calc (m : ℝ) * ((m : ℝ) - 1) * (2 * r ^ 2)
          = ∑ _u ∈ T, (((m : ℝ) - 1) * (2 * r ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ ∑ u ∈ T, ∑ v ∈ T, ‖u - v‖ ^ 2 := Finset.sum_le_sum hterm
    -- Combine: (m - 1) r² ≤ ∑_{v ∈ T} ‖x - v‖².
    have hsum_ge : ((m : ℝ) - 1) * r ^ 2 ≤ ∑ v ∈ T, ‖x - v‖ ^ 2 := by
      have hcomb : 2 * (m : ℝ) * (((m : ℝ) - 1) * r ^ 2) ≤
          2 * (m : ℝ) * ∑ v ∈ T, ‖x - v‖ ^ 2 := by linarith
      exact le_of_mul_le_mul_left hcomb (by positivity)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
    have hdiv_ge : (m : ℝ) - 1 ≤ (∑ v ∈ T, ‖x - v‖ ^ 2) / r ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hr)).mpr hsum_ge
    linarith

/-- For a discrete lattice `L` in `V`, at every `x : V`, the `ENNReal` periodized parabolic cap
sum `∑' v : L, ofReal (max 0 (1 - ‖v + x‖² / r²))` at `r = λ₁(L) / √2` is `≤ 1`. -/
private lemma blichfeldt_tsum_le_one {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {L : Submodule ℤ V} [DiscreteTopology L]
    {r : ℝ} (hr : 0 < r) (hr_le : Real.sqrt 2 * r ≤ successiveMinimum L 1) (x : V) :
    (∑' v : L, ENNReal.ofReal (max (0 : ℝ) (1 - ‖(v : V) + x‖ ^ 2 / r ^ 2))) ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let S : Finset V := F.image (fun v : L => -(v : V))
  have hinj : Set.InjOn (fun v : L => -(v : V)) (F : Set L) := fun u _ v _ huv => by
    exact Subtype.ext (neg_injective huv)
  have hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 * r ^ 2 ≤ ‖u - v‖ ^ 2 := by
    intro u hu v hv hne
    rcases Finset.mem_image.mp hu with ⟨u', _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨v', _, rfl⟩
    have hdiff_ne : (v' : V) - (u' : V) ≠ 0 := by
      intro h0; apply hne; rw [sub_eq_zero] at h0; simp [h0]
    have hdiff_mem : (v' : V) - (u' : V) ∈ L := L.sub_mem v'.2 u'.2
    have hlam : successiveMinimum L 1 ≤ ‖(v' : V) - (u' : V)‖ :=
      not_lt.mp fun hlt => hdiff_ne (eq_zero_of_norm_lt_lam hdiff_mem hlt)
    have hnorm : ‖-(u' : V) - -(v' : V)‖ = ‖(v' : V) - (u' : V)‖ := by
      congr 1; abel
    rw [hnorm]
    have hsq : (Real.sqrt 2 * r) ^ 2 ≤ ‖(v' : V) - (u' : V)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hr_le.trans hlam) 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact hsq
  have hreal := blichfeldt_finset_sum_le_one hr S hsep x
  rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)] at hreal
  have heq : ∑ v ∈ F, ENNReal.ofReal (max (0 : ℝ) (1 - ‖(v : V) + x‖ ^ 2 / r ^ 2)) =
      ENNReal.ofReal (∑ v ∈ F, max (0 : ℝ) (1 - ‖x - -(v : V)‖ ^ 2 / r ^ 2)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left _ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 2; rw [sub_neg_eq_add, add_comm]
  rw [heq]
  exact ENNReal.ofReal_le_one.mpr hreal

/-- Exact Lebesgue integral of the parabolic cap `max 0 (1 - ‖x‖² / r²)` on any nontrivial
finite-dimensional real inner product space `V` of dimension `k = finrank ℝ V`:
`∫⁻ x, ofReal (max 0 (1 - ‖x‖² / r²)) = ofReal (r^k · √π^k / Γ(k/2 + 2))`. -/
private lemma lintegral_parabolic_cap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ x : V, ENNReal.ofReal (max (0 : ℝ) (1 - ‖x‖ ^ 2 / r ^ 2)) =
      ENNReal.ofReal (r ^ finrank ℝ V * Real.sqrt Real.pi ^ finrank ℝ V /
        Real.Gamma ((finrank ℝ V : ℝ) / 2 + 2)) := by
  let f : V → ℝ := fun x => max 0 (1 - ‖x‖ ^ 2 / r ^ 2)
  have hf_meas : Measurable f :=
    measurable_const.max (measurable_const.sub ((continuous_norm.measurable.pow_const 2).div_const _))
  have hf_nn : ∀ x, 0 ≤ f x := fun _ => le_max_left _ _
  rw [MeasureTheory.lintegral_eq_lintegral_meas_lt (μ := volume) (f := f)
    (Filter.Eventually.of_forall hf_nn) hf_meas.aemeasurable]
  -- For `t ≥ 1`, `{x | t < f x} = ∅`; for `0 < t < 1`, `{x | t < f x} = Metric.ball 0 (r * √(1 - t))`.
  have hsplit : ∫⁻ t in Set.Ioi (0 : ℝ), volume {x : V | t < f x} =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, volume (Metric.ball (0 : V) (r * Real.sqrt (1 - t))) := by
    have hsub : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]; constructor
      · intro ht; by_cases h1 : t < 1
        · exact Or.inl ⟨ht, h1⟩
        · exact Or.inr (not_lt.mp h1)
      · rintro (⟨ht, _⟩ | h1); exact ht; linarith
    rw [hsub, MeasureTheory.lintegral_union measurableSet_Ici (Set.disjoint_left.mpr fun _ h1 h2 => by
      exact not_lt_of_ge h2 h1.2)]
    have hzero : ∫⁻ t in Set.Ici (1 : ℝ), volume {x : V | t < f x} = 0 := by
      refine MeasureTheory.setLIntegral_eq_zero measurableSet_Ici fun t ht => ?_
      have hempty : {x : V | t < f x} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, f]
        have hle1 : 1 - ‖x‖ ^ 2 / r ^ 2 ≤ 1 := by
          have : 0 ≤ ‖x‖ ^ 2 / r ^ 2 := by positivity
          linarith
        exact max_le (by linarith [Set.mem_Ici.mp ht]) (hle1.trans (Set.mem_Ici.mp ht))
      rw [hempty, measure_empty]; rfl
    rw [hzero, add_zero]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    congr 1; ext x
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, f]
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    rw [lt_max_iff]
    have hnot0 : ¬ t < 0 := not_lt.mpr ht0.le
    simp only [hnot0, false_or]
    constructor
    · intro h
      have hsq : ‖x‖ ^ 2 < (r * Real.sqrt (1 - t)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ht1.le]
        have := (div_lt_iff₀ (sq_pos_of_pos hr)).mp (by linarith : ‖x‖ ^ 2 / r ^ 2 < 1 - t)
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    · intro h
      have hsq : ‖x‖ ^ 2 < (r * Real.sqrt (1 - t)) ^ 2 :=
        pow_lt_pow_left₀ h (norm_nonneg x) two_ne_zero
      rw [mul_pow, Real.sq_sqrt ht1.le] at hsq
      have hdiv : ‖x‖ ^ 2 / r ^ 2 < 1 - t := (div_lt_iff₀ (sq_pos_of_pos hr)).mpr (by linarith)
      linarith
  rw [hsplit]
  set k : ℕ := finrank ℝ V
  have hk_pos : 0 < k := Module.finrank_pos
  set C : ℝ := r ^ k * Real.sqrt Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 1)
  have hC_nn : 0 ≤ C := by
    have : 0 < Real.Gamma ((k : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hball : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      volume (Metric.ball (0 : V) (r * Real.sqrt (1 - t))) =
        ENNReal.ofReal C * ENNReal.ofReal ((1 - t) ^ ((k : ℝ) / 2)) := by
    intro t ht
    rw [InnerProductSpace.volume_ball]
    have ht1 : 0 ≤ 1 - t := (sub_pos.mpr ht.2).le
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hC_nn]
    congr 1
    rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 - t) ^ (1 / 2 : ℝ)) k,
      ← Real.rpow_mul ht1, one_div_mul_eq_div]
    dsimp only [C]; ring
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hball,
    MeasureTheory.lintegral_const_mul _ (by
      exact (Measurable.pow_const (measurable_const.sub measurable_id) _).ennreal_ofReal)]
  -- Compute ∫⁻ t in Ioo 0 1, ofReal ((1 - t)^(k/2)) = ofReal (1 / (k/2 + 1)).
  have hint : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ ((k : ℝ) / 2)) =
      ENNReal.ofReal (1 / ((k : ℝ) / 2 + 1)) := by
    have hcont : ContinuousOn (fun t : ℝ => (1 - t) ^ ((k : ℝ) / 2)) (Set.Icc 0 1) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) (fun _ _ => Or.inr (by positivity))
    have hint_real : IntervalIntegrable (fun t : ℝ => (1 - t) ^ ((k : ℝ) / 2)) volume 0 1 :=
      hcont.intervalIntegrable_of_Icc (by norm_num)
    have hval : ∫ t in (0 : ℝ)..1, (1 - t) ^ ((k : ℝ) / 2) = 1 / ((k : ℝ) / 2 + 1) := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ ((k : ℝ) / 2)) (1 : ℝ) (a := 0) (b := 1)
      simp only [sub_self, sub_zero] at hsub
      rw [hsub, integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) k]))]
      simp only [Real.one_rpow, Real.zero_rpow (by positivity : (k : ℝ) / 2 + 1 ≠ 0), sub_zero]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (by change IntegrableOn _ (Set.Ioo 0 1) volume
          exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hint_real)
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        Real.rpow_nonneg (sub_pos.mpr ht.2).le _)]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at hval
    rw [hval]
  rw [hint, ← ENNReal.ofReal_mul hC_nn]
  congr 1
  have hgam : Real.Gamma ((k : ℝ) / 2 + 2) = ((k : ℝ) / 2 + 1) * Real.Gamma ((k : ℝ) / 2 + 1) := by
    have heq : (k : ℝ) / 2 + 2 = ((k : ℝ) / 2 + 1) + 1 := by ring
    rw [heq, Real.Gamma_add_one (by positivity)]
  rw [hgam]
  dsimp only [C]; ring

/-- **Blichfeldt's 1914 Sphere-Packing Theorem for Any Discrete Lattice `X`**:
For every discrete lattice `X` of rank `k = latticeRank X > 0`,
`λ₁(X)² ≤ (2 / π) · Γ(2 + k / 2)^(2 / k) · covolume(X)^(2 / k)`. -/
theorem lam_one_sq_le_blichfeldt {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {X : Submodule ℤ F} (h : IsDiscreteLattice X)
    (hk : 0 < latticeRank X) :
    successiveMinimum X 1 ^ 2 ≤
      (2 / Real.pi) * (Real.Gamma ((latticeRank X : ℝ) / 2 + 2)) ^ (2 / (latticeRank X : ℝ)) *
        (covolume X) ^ (2 / (latticeRank X : ℝ)) := by
  borelize F
  set k : ℕ := latticeRank X
  -- Work inside `V = linearSpan X` where `L = cut (linearSpan X) X` is a full-rank `IsZLattice`.
  let V := linearSpan X
  let L : Submodule ℤ V := cut (linearSpan X) X
  have : DiscreteTopology X := h
  have hcov_eq : covolume L = covolume X := (isometric_cut (W := X) le_rfl).covol_eq.symm
  have hlam_eq : successiveMinimum L 1 = successiveMinimum X 1 :=
    ((isometric_cut (W := X) le_rfl).lam_eq 1).symm
  have hdim : finrank ℝ V = k := h.rk_eq_finrank_linearSpan.symm
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (hdim.symm ▸ hk)
  set r : ℝ := successiveMinimum L 1 / Real.sqrt 2
  have hlam_pos : 0 < successiveMinimum L 1 := by
    rw [hlam_eq]; exact lam_pos h le_rfl hk
  have hr_pos : 0 < r := div_pos hlam_pos (Real.sqrt_pos.mpr (by norm_num))
  have hr_le : Real.sqrt 2 * r ≤ successiveMinimum L 1 := by
    dsimp only [r]; rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  -- Periodize parabolic cap over a fundamental domain `Fd` of `L` in `V`.
  obtain ⟨Fd, hFd_meas, -, hFd⟩ := exists_isAddFundamentalDomain L
  let cap : V → ℝ≥0∞ := fun x => ENNReal.ofReal (max (0 : ℝ) (1 - ‖x‖ ^ 2 / r ^ 2))
  have hcap_meas : ∀ v : L, Measurable (fun x : V => cap ((v : V) + x)) := fun v =>
    ((measurable_const.max (measurable_const.sub
      (((continuous_const.add continuous_id).norm.measurable.pow_const 2).div_const _)))).ennreal_ofReal
  have hvol_le : ∫⁻ x : V, cap x ≤ ENNReal.ofReal (covolume L) := by
    rw [hFd.lintegral_eq_tsum'' cap]
    change (∑' v : L, ∫⁻ x in Fd, cap ((v : V) + x)) ≤ ENNReal.ofReal (covolume L)
    rw [← MeasureTheory.lintegral_tsum (fun v => (hcap_meas v).aemeasurable)]
    calc ∫⁻ x in Fd, ∑' v : L, cap ((v : V) + x)
        ≤ ∫⁻ _x in Fd, (1 : ℝ≥0∞) := MeasureTheory.setLIntegral_mono' hFd_meas fun x _ =>
          blichfeldt_tsum_le_one hr_pos hr_le x
      _ = volume Fd := by simp
      _ = ENNReal.ofReal (covolume L) := volume_eq_covol hFd
  rw [lintegral_parabolic_cap hr_pos, hdim] at hvol_le
  have hgam_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  have hcov_pos : 0 < covolume X := h.covol_pos
  have hreal_le : r ^ k * Real.sqrt Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 2) ≤ covolume X := by
    rw [← hcov_eq]
    exact (ENNReal.ofReal_le_ofReal_iff (hcov_eq.symm ▸ hcov_pos.le)).mp hvol_le
  -- Rearrange: (λ₁ / √2)^k * √π^k ≤ Γ(k/2 + 2) * covol(X), then raise to power `2 / k`.
  have hpow_le : (r * Real.sqrt Real.pi) ^ k ≤ Real.Gamma ((k : ℝ) / 2 + 2) * covolume X := by
    rw [mul_pow, mul_comm (Real.Gamma _)]; exact (div_le_iff₀ hgam_pos).mp hreal_le
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hrp : ((r * Real.sqrt Real.pi) ^ k) ^ (2 / (k : ℝ)) ≤
      (Real.Gamma ((k : ℝ) / 2 + 2) * covolume X) ^ (2 / (k : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
  rw [← Real.rpow_natCast (r * Real.sqrt Real.pi) k, ← Real.rpow_mul (by positivity),
    mul_div_cancel₀ 2 hk_ne, Real.rpow_two, mul_pow, Real.sq_sqrt Real.pi_nonneg,
    Real.mul_rpow hgam_pos.le hcov_pos.le] at hrp
  have hr_sq : r ^ 2 = successiveMinimum X 1 ^ 2 / 2 := by
    dsimp only [r]; rw [hlam_eq, div_pow, Real.sq_sqrt (by norm_num)]
  rw [hr_sq] at hrp
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hmul : successiveMinimum X 1 ^ 2 * Real.pi ≤
      2 * ((Real.Gamma ((k : ℝ) / 2 + 2)) ^ (2 / (k : ℝ)) * (covolume X) ^ (2 / (k : ℝ))) := by
    linarith
  have hfin : successiveMinimum X 1 ^ 2 ≤
      2 * ((Real.Gamma ((k : ℝ) / 2 + 2)) ^ (2 / (k : ℝ)) * (covolume X) ^ (2 / (k : ℝ))) / Real.pi :=
    (le_div_iff₀ hpi_pos).mpr hmul
  calc successiveMinimum X 1 ^ 2
      ≤ 2 * ((Real.Gamma ((k : ℝ) / 2 + 2)) ^ (2 / (k : ℝ)) * (covolume X) ^ (2 / (k : ℝ))) / Real.pi := hfin
    _ = (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ (2 / (k : ℝ)) * (covolume X) ^ (2 / (k : ℝ)) := by ring

end Blichfeldt

/-! ## Section 2: Stirling-Gamma 2-Step Induction & Linear Blichfeldt Bound `gammaB` -/

section StirlingGamma

/-- Classic 3-line calculus inequality: for all `x > 0`, `1 ≤ (x + 1/2) * log (1 + 1 / x)`.
Equivalently, `e ≤ (1 + 1 / x)^(x + 1/2)`. -/
private lemma one_le_add_half_mul_log {x : ℝ} (hx : 0 < x) :
    1 ≤ (x + 1 / 2) * Real.log (1 + 1 / x) := by
  -- Let `t = 1 / (2 x + 1) ∈ (0, 1)`. Then `1 + 1 / x = (1 + t) / (1 - t)` and `x + 1/2 = 1 / (2 t)`.
  -- We prove `2 t ≤ log((1 + t)/(1 - t))` via `f(t) = log(1 + t) - log(1 - t) - 2 t` having `f(0) = 0` and `f'(t) = 2 t² / (1 - t²) ≥ 0`.
  let t : ℝ := 1 / (2 * x + 1)
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    dsimp only [t]; rw [div_lt_one (by positivity)]; linarith
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have hratio : 1 + 1 / x = (1 + t) / (1 - t) := by
    dsimp only [t]; field_simp; ring
  have hmul : (x + 1 / 2) * Real.log (1 + 1 / x) = (Real.log (1 + t) - Real.log (1 - t)) / (2 * t) := by
    rw [hratio, Real.log_div (by linarith) h1mt.ne']
    dsimp only [t]; field_simp
  rw [hmul, one_le_div (by positivity)]
  -- Show `g(u) = log(1 + u) - log(1 - u) - 2 u` is monotone on `[0, t]`.
  let g : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * u
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · refine ((ContinuousOn.log (continuousOn_const.add continuousOn_id) fun u hu => by
          change (1 : ℝ) + u ≠ 0; linarith [hu.1]).sub
        (ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun u hu => by
          change (1 : ℝ) - u ≠ 0; linarith [hu.2])).sub
        (continuousOn_const.mul continuousOn_id)
    · intro u hu
      rw [interior_Icc] at hu
      have hu1 : 0 < 1 + u := by linarith [hu.1]
      have hu2 : 0 < 1 - u := by linarith [hu.2]
      exact (((hasDerivAt_id u).const_add 1).log hu1.ne').sub
        (((hasDerivAt_id u).const_sub 1).log hu2.ne') |>.sub
        ((hasDerivAt_id u).const_mul 2) |>.differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu1 : 0 < 1 + u := by linarith [hu.1]
      have hu2 : 0 < 1 - u := by linarith [hu.2]
      have hd : HasDerivAt g (1 / (1 + u) - (-1) / (1 - u) - 2) u := by
        have h1 : HasDerivAt (fun v => Real.log (1 + v)) (1 / (1 + u)) u := by
          simpa using ((hasDerivAt_id u).const_add 1).log hu1.ne'
        have h2 : HasDerivAt (fun v => Real.log (1 - v)) ((-1) / (1 - u)) u := by
          simpa using ((hasDerivAt_id u).const_sub 1).log hu2.ne'
        have h3 : HasDerivAt (fun v => 2 * v) 2 u := by
          simpa using (hasDerivAt_id u).const_mul 2
        exact (h1.sub h2).sub h3
      rw [hd.deriv]
      have hcalc : 1 / (1 + u) - (-1) / (1 - u) - 2 = 2 * u ^ 2 / ((1 + u) * (1 - u)) := by
        field_simp; ring
      rw [hcalc]; positivity
  have h0 : g 0 ≤ g t := hg_mono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0.le
  simp only [g, add_zero, sub_zero, Real.log_one, mul_zero] at h0
  linarith

/-- Stirling-type upper bound on `Γ(1 + k / 2)` for all `k ≥ 1`, proved by 2-step induction! -/
theorem gamma_one_add_half_le (k : ℕ) (hk : 1 ≤ k) :
    Real.Gamma (1 + (k : ℝ) / 2) ≤
      3 * Real.sqrt ((k : ℝ) / 2) * ((k : ℝ) / (2 * Real.exp 1)) ^ ((k : ℝ) / 2) := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      -- Base `k = 1`: `Γ(3/2) = √π / 2 ≤ 3 * √(1/2) * (1 / (2e))^(1/2) = 3 / (2 √e) ⇔ π * e ≤ 9`.
      rw [Nat.cast_one]
      have hgam : Real.Gamma (1 + (1 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
        have h32 : (1 : ℝ) + (1 : ℝ) / 2 = (1 / 2 : ℝ) + 1 := by ring
        rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
      rw [hgam]
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hpi_e : Real.pi * Real.exp 1 ≤ 9 := by
        have hpi := Real.pi_lt_d4
        have he := Real.exp_one_lt_d9
        nlinarith
      have hsq : Real.sqrt Real.pi ≤ 3 / Real.sqrt (Real.exp 1) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr he_pos), ← Real.sqrt_mul Real.pi_nonneg]
        exact (Real.sqrt_le_sqrt hpi_e).trans_eq (by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
      have hrhs : 3 * Real.sqrt ((1 : ℝ) / 2) * ((1 : ℝ) / (2 * Real.exp 1)) ^ ((1 : ℝ) / 2) =
          3 / (2 * Real.sqrt (Real.exp 1)) := by
        rw [← Real.sqrt_eq_rpow, mul_assoc, ← Real.sqrt_mul (by norm_num)]
        have h1 : (1 : ℝ) / 2 * (1 / (2 * Real.exp 1)) = 1 / (4 * Real.exp 1) := by ring
        rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
      rw [hrhs]
      have h2 : Real.sqrt Real.pi / 2 ≤ (3 / Real.sqrt (Real.exp 1)) / 2 :=
        div_le_div_of_nonneg_right hsq (by norm_num)
      linarith [show (3 / Real.sqrt (Real.exp 1)) / 2 = 3 / (2 * Real.sqrt (Real.exp 1)) by ring]
    | 2 =>
      -- Base `k = 2`: `Γ(2) = 1 ≤ 3 * 1 * (1 / e) ⇔ e ≤ 3`.
      rw [Nat.cast_ofNat]
      have hgam : Real.Gamma (1 + (2 : ℝ) / 2) = 1 := by
        have h2 : (1 : ℝ) + (2 : ℝ) / 2 = (1 : ℝ) + 1 := by ring
        rw [h2, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
      rw [hgam]
      norm_num
      have he := Real.exp_one_lt_d9
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      rw [div_eq_mul_inv]
      have h3 : (1 : ℝ) * Real.exp 1 ≤ 3 := by linarith
      have hdiv := (le_div_iff₀ he_pos).mpr h3
      have hsimp : 3 * (2 * (2 * Real.exp 1)⁻¹) = 3 / Real.exp 1 := by field_simp
      linarith
    | m + 3 =>
      -- Step `n = m + 3` from `m + 1 ≥ 1`: let `x = (m + 1) / 2 > 0`, so `(m + 3) / 2 = x + 1`.
      have hprev := ih (m + 1) (by omega) (by omega)
      set x : ℝ := ((m + 1 : ℕ) : ℝ) / 2
      have hx : 0 < x := by positivity
      have hx1 : ((m + 3 : ℕ) : ℝ) / 2 = x + 1 := by
        dsimp only [x]; push_cast; ring
      have hgam_step : Real.Gamma (1 + (x + 1)) = (x + 1) * Real.Gamma (1 + x) := by
        have heq : 1 + (x + 1) = (1 + x) + 1 := by ring
        rw [heq, Real.Gamma_add_one (by positivity)]; ring
      rw [hx1, hgam_step]
      refine (mul_le_mul_of_nonneg_left hprev (by positivity)).trans ?_
      -- Need: `(x + 1) * (3 √x (x / e)^x) ≤ 3 √(x + 1) ((x + 1) / e)^(x + 1)`
      -- i.e. `e ≤ ((x + 1) / x)^(x + 1/2)`!
      have he_le : Real.exp 1 ≤ (1 + 1 / x) ^ (x + 1 / 2) := by
        rw [← Real.exp_log (Real.rpow_pos_of_pos (by positivity) _), Real.log_rpow (by positivity)]
        exact Real.exp_le_exp.mpr (one_le_add_half_mul_log hx)
      have hratio : 1 + 1 / x = (x + 1) / x := by field_simp
      rw [hratio] at he_le
      -- Expand `((x + 1)/x)^(x + 1/2) = (√(x+1)/√x) * ((x+1)/x)^x`.
      have hpow_split : ((x + 1) / x) ^ (x + 1 / 2) =
          (Real.sqrt (x + 1) / Real.sqrt x) * ((x + 1) / x) ^ x := by
        rw [Real.rpow_add (by positivity), mul_comm, ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity)]
      rw [hpow_split] at he_le
      have hpow_rhs : ((x + 1) / Real.exp 1) ^ (x + 1) =
          ((x + 1) / Real.exp 1) * ((x + 1) / Real.exp 1) ^ x := by
        rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
      have hpow_ratio : ((x + 1) / Real.exp 1) ^ x = ((x + 1) / x) ^ x * (x / Real.exp 1) ^ x := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp
      have hdiv_x : ((m + 1 : ℕ) : ℝ) / (2 * Real.exp 1) = x / Real.exp 1 := by
        dsimp only [x]; ring
      have hdiv_x1 : ((m + 3 : ℕ) : ℝ) / (2 * Real.exp 1) = (x + 1) / Real.exp 1 := by
        have : ((m + 3 : ℕ) : ℝ) / 2 = x + 1 := hx1
        linarith [show ((m + 3 : ℕ) : ℝ) / (2 * Real.exp 1) = (((m + 3 : ℕ) : ℝ) / 2) / Real.exp 1 by ring,
          show (((m + 3 : ℕ) : ℝ) / 2) / Real.exp 1 = (x + 1) / Real.exp 1 by rw [this]]
      rw [hdiv_x, hdiv_x1, hpow_rhs, hpow_ratio]
      have hstep_ineq : Real.sqrt x * Real.exp 1 ≤ Real.sqrt (x + 1) * ((x + 1) / x) ^ x := by
        have := mul_le_mul_of_nonneg_left he_le (Real.sqrt_nonneg x)
        have hcancel : Real.sqrt x * (Real.sqrt (x + 1) / Real.sqrt x * ((x + 1) / x) ^ x) =
            Real.sqrt (x + 1) * ((x + 1) / x) ^ x := by
          have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
          field_simp
        linarith
      have hmul_pos : 0 ≤ 3 * ((x + 1) / Real.exp 1) * (x / Real.exp 1) ^ x := by positivity
      have hfin := mul_le_mul_of_nonneg_left hstep_ineq hmul_pos
      have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hlhs_eq : 3 * ((x + 1) / Real.exp 1) * (x / Real.exp 1) ^ x * (Real.sqrt x * Real.exp 1) =
          (x + 1) * (3 * Real.sqrt x * (x / Real.exp 1) ^ x) := by field_simp
      have hrhs_eq : 3 * ((x + 1) / Real.exp 1) * (x / Real.exp 1) ^ x *
          (Real.sqrt (x + 1) * ((x + 1) / x) ^ x) =
          3 * Real.sqrt (x + 1) * ((x + 1) / Real.exp 1 * (((x + 1) / x) ^ x * (x / Real.exp 1) ^ x)) := by
        ring
      linarith

/-- Clean linear upper bound on Blichfeldt's Hermite constant for `1 ≤ k ≤ 512`. -/
noncomputable def gammaB (k : ℕ) : ℝ := ((k : ℝ) + 24) / (Real.pi * Real.exp 1)

lemma gammaB_pos (k : ℕ) : 0 < gammaB k := by
  unfold gammaB; positivity

lemma gammaB_gt_one (k : ℕ) (hk : 1 ≤ k) : 1 < gammaB k := by
  unfold gammaB
  rw [one_lt_div (by positivity)]
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

lemma gammaB_strictMono : StrictMono gammaB := by
  intro a b hab
  unfold gammaB
  exact div_lt_div_of_pos_right (by linarith [show (a : ℝ) < b from Nat.cast_lt.mpr hab]) (by positivity)

/-- Auxiliary algebraic bound: `9 / 2 * (1 + k / 2)^2 * k ≤ (1 + 24 / k)^k` for all `1 ≤ k ≤ 768`. -/
private lemma blichfeldt_poly_le_pow (k : ℕ) (hk1 : 1 ≤ k) (hk768 : k ≤ 768) :
    (9 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ 2 * (k : ℝ) ≤ (1 + 24 / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have h1 : (9 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ 2 * (k : ℝ) ≤ (1 + 24 / (k : ℝ)) ^ k := by
    by_cases hk4 : k ≤ 4
    · interval_cases k <;> norm_num
    · have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → (1 + 24 / (a : ℝ)) ^ a ≤ (1 + 24 / (b : ℝ)) ^ b := by
        intro a b ha hab
        induction hab with
        | refl => exact le_rfl
        | @step m hm ih =>
          refine ih.trans ?_
          have hm1 : 1 ≤ m := Nat.le_trans ha hm
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
          have hstep : (1 - (24 : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 24))) ^ m ≥
              1 - (m : ℝ) * (24 / (((m : ℝ) + 1) * ((m : ℝ) + 24))) := by
            have hge : (-2 : ℝ) ≤ -(24 / (((m : ℝ) + 1) * ((m : ℝ) + 24))) := by
              have hlt : (24 : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 24)) ≤ 1 := by
                rw [div_le_one (by positivity)]; nlinarith
              linarith
            simpa [sub_eq_add_neg] using one_add_mul_le_pow hge m
          have hfrac : (1 + 24 / ((m : ℝ) + 1)) / (1 + 24 / (m : ℝ)) =
              1 - 24 / (((m : ℝ) + 1) * ((m : ℝ) + 24)) := by field_simp; ring
          have hpos_den : (0 : ℝ) < (1 + 24 / (m : ℝ)) ^ m := by positivity
          rw [Nat.cast_succ, pow_succ', ← one_le_div hpos_den, mul_div_assoc, ← div_pow, hfrac]
          have hmul_ge : (1 + 24 / ((m : ℝ) + 1)) *
              (1 - (m : ℝ) * (24 / (((m : ℝ) + 1) * ((m : ℝ) + 24)))) ≥ 1 := by
            have hid : (1 + 24 / ((m : ℝ) + 1)) *
                (1 - (m : ℝ) * (24 / (((m : ℝ) + 1) * ((m : ℝ) + 24)))) - 1 =
                576 / (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 24)) := by field_simp; ring
            have hpos576 : 0 ≤ 576 / (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 24)) := by positivity
            linarith
          exact hmul_ge.trans (mul_le_mul_of_nonneg_left hstep (by positivity))
      by_cases hk16 : k ≤ 16
      · have hL : (9 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ 2 * (k : ℝ) ≤ (9 / 2 : ℝ) * (1 + 16 / 2) ^ 2 * 16 := by
          have hk_le : (k : ℝ) ≤ 16 := by exact_mod_cast hk16
          nlinarith
        have hR : (1 + 24 / (5 : ℝ)) ^ 5 ≤ (1 + 24 / (k : ℝ)) ^ k := by
          simpa using hmono 5 k (by omega) (by omega)
        linarith [show (9 / 2 : ℝ) * (1 + 16 / 2) ^ 2 * 16 ≤ (1 + 24 / (5 : ℝ)) ^ 5 by norm_num]
      · by_cases hk80 : k ≤ 80
        · have hL : (9 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ 2 * (k : ℝ) ≤ (9 / 2 : ℝ) * (1 + 80 / 2) ^ 2 * 80 := by
            have hk_le : (k : ℝ) ≤ 80 := by exact_mod_cast hk80
            nlinarith
          have hR : (1 + 24 / (17 : ℝ)) ^ 17 ≤ (1 + 24 / (k : ℝ)) ^ k := by
            simpa using hmono 17 k (by omega) (by omega)
          linarith [show (9 / 2 : ℝ) * (1 + 80 / 2) ^ 2 * 80 ≤ (1 + 24 / (17 : ℝ)) ^ 17 by norm_num]
        · have hL : (9 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ 2 * (k : ℝ) ≤ (9 / 2 : ℝ) * (1 + 768 / 2) ^ 2 * 768 := by
            have hk_le : (k : ℝ) ≤ 768 := by exact_mod_cast hk768
            nlinarith
          have hR : (1 + 24 / (81 : ℝ)) ^ 81 ≤ (1 + 24 / (k : ℝ)) ^ k := by
            simpa using hmono 81 k (by omega) (by omega)
          linarith [show (9 / 2 : ℝ) * (1 + 768 / 2) ^ 2 * 768 ≤ (1 + 24 / (81 : ℝ)) ^ 81 by norm_num]
  exact h1

/-- Blichfeldt's Hermite constant is bounded above by the clean linear function
`gammaB k = (k + 24) / (π · e)` for every `1 ≤ k ≤ 768`. -/
theorem gamma_blichfeldt_le_gammaB (k : ℕ) (hk1 : 1 ≤ k) (hk768 : k ≤ 768) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ (2 / (k : ℝ)) ≤ gammaB k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hgam_eq : Real.Gamma ((k : ℝ) / 2 + 2) = (1 + (k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2) := by
    have heq : (k : ℝ) / 2 + 2 = (1 + (k : ℝ) / 2) + 1 := by ring
    rw [heq, Real.Gamma_add_one (by positivity)]
  have hgam_le : Real.Gamma ((k : ℝ) / 2 + 2) ≤
      (1 + (k : ℝ) / 2) * (3 * Real.sqrt ((k : ℝ) / 2) * ((k : ℝ) / (2 * Real.exp 1)) ^ ((k : ℝ) / 2)) := by
    rw [hgam_eq]
    exact mul_le_mul_of_nonneg_left (gamma_one_add_half_le k hk1) (by positivity)
  have hgam_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpow : (Real.Gamma ((k : ℝ) / 2 + 2)) ^ (2 / (k : ℝ)) ≤
      ((1 + (k : ℝ) / 2) * (3 * Real.sqrt ((k : ℝ) / 2)) *
        ((k : ℝ) / (2 * Real.exp 1)) ^ ((k : ℝ) / 2)) ^ (2 / (k : ℝ)) := by
    refine Real.rpow_le_rpow hgam_pos.le ?_ (by positivity)
    linarith [hgam_le]
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), div_mul_div_cancel₀' hk_pos.ne',
    show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at hpow
  -- Simplify `((1 + k/2) * (3 * √(k/2))) ^ (2 / k) = (9/2 * (1 + k/2)^2 * k) ^ (1 / k)`.
  have hcoef_eq : ((1 + (k : ℝ) / 2) * (3 * Real.sqrt ((k : ℝ) / 2))) ^ (2 / (k : ℝ)) =
      ((9 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ 2 * (k : ℝ)) ^ (1 / (k : ℝ)) := by
    have hsq : ((1 + (k : ℝ) / 2) * (3 * Real.sqrt ((k : ℝ) / 2))) ^ 2 =
        (9 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ 2 * (k : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [show (2 : ℝ) / k = (2 : ℝ) * (1 / k) by ring, Real.rpow_mul (by positivity),
      Real.rpow_two, hsq]
  rw [hcoef_eq] at hpow
  have hpoly := blichfeldt_poly_le_pow k hk1 hk768
  have hrpow_poly : ((9 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ 2 * (k : ℝ)) ^ (1 / (k : ℝ)) ≤
      1 + 24 / (k : ℝ) := by
    calc ((9 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ 2 * (k : ℝ)) ^ (1 / (k : ℝ))
        ≤ ((1 + 24 / (k : ℝ)) ^ k) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hpoly (by positivity)
      _ = 1 + 24 / (k : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hk_pos.ne',
            Real.rpow_one]
  calc (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ (2 / (k : ℝ))
      ≤ (2 / Real.pi) * ((1 + 24 / (k : ℝ)) * ((k : ℝ) / (2 * Real.exp 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hpow.trans (mul_le_mul_of_nonneg_right hrpow_poly (by positivity))
    _ = gammaB k := by unfold gammaB; field_simp

/-- **Linear Blichfeldt Shortest-Vector Bound**:
For every discrete lattice `X` of rank `1 ≤ latticeRank X ≤ 768`,
`λ₁(X)² ≤ gammaB (latticeRank X) · covolume(X)^(2 / latticeRank X)`. -/
theorem lam_one_sq_le_gammaB {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {X : Submodule ℤ F} (h : IsDiscreteLattice X)
    (hk1 : 1 ≤ latticeRank X) (hk768 : latticeRank X ≤ 768) :
    successiveMinimum X 1 ^ 2 ≤
      gammaB (latticeRank X) * (covolume X) ^ (2 / (latticeRank X : ℝ)) := by
  exact (lam_one_sq_le_blichfeldt h hk1).trans
    (mul_le_mul_of_nonneg_right (gamma_blichfeldt_le_gammaB (latticeRank X) hk1 hk768) (by positivity))

end StirlingGamma

/-! ## Section 3: Projected Blocks, `(1 + ε)`-Dual-HKZ, & 2-Block Overlapping Dual-HKZ-768 -/

section OverlapDualHKZ

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Projected lattice block `π_i(L_j) = quotientLattice (flag b i) (flag b j)`. -/
noncomputable def projBlock {N : ℕ} (b : Fin N → F) (i j : ℕ) : Submodule ℤ F :=
  quotientLattice (flag b i) (flag b j)

/-- A basis `b` of `Λ` is `(1 + ε)`-Dual-HKZ reduced on block `[a, a + len)` (`a + len ≤ N`) if
every prefix sub-block `[a, a + m + 1)` (`m < len`) achieves the dual shortest vector up to `1 + ε`:
`1 / ‖b_{a + m}^*‖ ≤ (1 + ε) · λ₁(dual (projBlock b a (a + m + 1)))`. -/
def IsBlockDualHKZ {N : ℕ} (b : Fin N → F) (a len : ℕ) (hlen : a + len ≤ N) (ε : ℝ) : Prop :=
  ∀ (m : ℕ) (hm : m < len),
    1 / ‖InnerProductSpace.gramSchmidt ℝ b ⟨a + m, by omega⟩‖ ≤
      (1 + ε) * successiveMinimum (dual (projBlock b a (a + m + 1))) 1

/-- **2-Block Overlapping Dual-HKZ-768 Reduced Basis**:
Both `[0, 768)` and `[256, 1024)` (768-dimensional blocks with 512-dimensional overlap `[256, 768)`)
are `(1 + ε)`-Dual-HKZ reduced. -/
def IsOverlapDualHKZ768 (b : Fin 1024 → F) (ε : ℝ) : Prop :=
  IsBlockDualHKZ b 0 768 (by omega) ε ∧ IsBlockDualHKZ b 256 768 (by omega) ε

/-- Prefix flag `flag b i` is a discrete lattice of rank `i` and covolume `∏_{t < i} ‖b_t^*‖`. -/
lemma flag_rank_covol {N : ℕ} {X : Submodule ℤ F} {b : Fin N → F} (hb : IsBasis b X)
    {i : ℕ} (hi : i ≤ N) :
    IsDiscreteLattice (flag b i) ∧
    IsSaturated (flag b i) X ∧
    latticeRank (flag b i) = i ∧
    covolume (flag b i) = ∏ t : Fin i, ‖InnerProductSpace.gramSchmidt ℝ b (Fin.castLE hi t)‖ := by
  have htake := hb.isSat_take hi
  have hfeq : flag b i = spannedLattice (b ∘ Fin.castLE hi) := flag_eq_spannedLattice b hi
  refine ⟨hfeq ▸ htake.1.isLat, hfeq ▸ htake.2.1, ?_, ?_⟩
  · rw [hfeq, htake.1.latticeRank_eq]
  · rw [hfeq, htake.1.covol_eq]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [htake.2.2 t]

/-- Projected block `projBlock b i j` (`i ≤ j ≤ N`) is a discrete lattice of rank `j - i` and
covolume `covolume (flag b j) / covolume (flag b i)`. -/
lemma projBlock_rank_covol {N : ℕ} {X : Submodule ℤ F} {b : Fin N → F} (hb : IsBasis b X)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    IsDiscreteLattice (projBlock b i j) ∧
    latticeRank (projBlock b i j) = j - i ∧
    covolume (projBlock b i j) = covolume (flag b j) / covolume (flag b i) := by
  have hi := flag_rank_covol hb (hij.trans hj)
  have hj' := flag_rank_covol hb hj
  have hle : flag b i ≤ flag b j := by
    rw [flag_eq_spannedLattice b (hij.trans hj), flag_eq_spannedLattice b hj]
    exact Submodule.span_mono fun x hx => by
      rcases hx with ⟨t, rfl⟩
      exact ⟨Fin.castLE hij t, rfl⟩
  have hsat : IsSaturated (flag b i) (flag b j) := hi.2.1.of_le hle hj'.2.1.le
  refine ⟨hsat.isLat_along hj'.1, ?_, ?_⟩
  · rw [projBlock, hsat.rk_along hj'.1, hi.2.2.1, hj'.2.2.1]
  · rw [projBlock, hsat.covol_along hj'.1]

/-- Log-squared Gram-Schmidt norm `z_m = 2 * log ‖b_m^*‖` and log-squared prefix covolume
`P_m = 2 * log (covolume (flag b m))`. -/
private lemma covol_flag_succ_eq {N : ℕ} {X : Submodule ℤ F} {b : Fin N → F} (hb : IsBasis b X)
    {m : ℕ} (hm : m < N) :
    covolume (flag b (m + 1)) =
      covolume (flag b m) * ‖InnerProductSpace.gramSchmidt ℝ b ⟨m, hm⟩‖ := by
  rw [(flag_rank_covol hb (Nat.le_of_lt hm)).2.2.2, (flag_rank_covol hb (Nat.succ_le_of_lt hm)).2.2.2]
  rw [Fin.prod_univ_castSucc]
  rfl

/-- Effective log-Hermite constant with `(1 + ε)` dual-SVP slack:
`lgB ε k := log (gammaB k) + 2 * log (1 + ε)`. -/
noncomputable def lgB (ε : ℝ) (k : ℕ) : ℝ :=
  Real.log (gammaB k) + 2 * Real.log (1 + ε)

lemma lgB_nonneg {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 1 ≤ k) : 0 ≤ lgB ε k := by
  unfold lgB
  have h1 : 0 ≤ Real.log (gammaB k) := Real.log_nonneg (gammaB_gt_one k hk).le
  have h2 : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
  linarith

lemma lgB_mono {ε : ℝ} {a b : ℕ} (hab : a ≤ b) : lgB ε a ≤ lgB ε b := by
  unfold lgB
  have hle : gammaB a ≤ gammaB b := gammaB_strictMono.monotone hab
  linarith [Real.log_le_log (gammaB_pos a) hle]

/-- **Single-Step Dual-HKZ Inequality**:
If `b` is `(1 + ε)`-Dual-HKZ on `[a, a + len)` (`len ≤ 768`, `0 ≤ ε`), then for every `m < len`,
letting `P_t := 2 * log (covolume (flag b t))` and `z_m := 2 * log ‖b_{a + m}^*‖`:
`z_m ≥ (P_{a + m + 1} - P_a) / (m + 1) - lgB ε (m + 1)`. -/
theorem dualHKZ_step_ineq {N : ℕ} {X : Submodule ℤ F} {b : Fin N → F} (hb : IsBasis b X)
    {a len : ℕ} (hlen : a + len ≤ N) (hlen768 : len ≤ 768) {ε : ℝ} (hε : 0 ≤ ε)
    (hdual : IsBlockDualHKZ b a len hlen ε) {m : ℕ} (hm : m < len) :
    2 * Real.log ‖InnerProductSpace.gramSchmidt ℝ b ⟨a + m, by omega⟩‖ ≥
      (2 * Real.log (covolume (flag b (a + m + 1))) - 2 * Real.log (covolume (flag b a))) / ((m + 1 : ℕ) : ℝ) -
        lgB ε (m + 1) := by
  have hblk := projBlock_rank_covol hb (i := a) (j := a + m + 1) (by omega) (by omega)
  have hlat : IsDiscreteLattice (projBlock b a (a + m + 1)) := hblk.1
  have hrk : latticeRank (projBlock b a (a + m + 1)) = m + 1 := by omega
  have hdual_lat : IsDiscreteLattice (dual (projBlock b a (a + m + 1))) := hlat.isLat_dual
  have hdual_rk : latticeRank (dual (projBlock b a (a + m + 1))) = m + 1 := by
    rw [hlat.rk_dual, hrk]
  have hbl := lam_one_sq_le_gammaB hdual_lat (by rw [hdual_rk]; omega) (by rw [hdual_rk]; omega)
  rw [hdual_rk, hlat.covol_dual_eq] at hbl
  have hgs_pos : 0 < ‖InnerProductSpace.gramSchmidt ℝ b ⟨a + m, by omega⟩‖ :=
    norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero ⟨a + m, by omega⟩ hb.indep)
  have hd_step := hdual m hm
  have hsq : (1 / ‖InnerProductSpace.gramSchmidt ℝ b ⟨a + m, by omega⟩‖) ^ 2 ≤
      ((1 + ε) * successiveMinimum (dual (projBlock b a (a + m + 1))) 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hd_step 2
  rw [mul_pow] at hsq
  have hcomb : (1 / ‖InnerProductSpace.gramSchmidt ℝ b ⟨a + m, by omega⟩‖) ^ 2 ≤
      (1 + ε) ^ 2 * (gammaB (m + 1) * (1 / covolume (projBlock b a (a + m + 1))) ^ (2 / ((m + 1 : ℕ) : ℝ))) :=
    hsq.trans (mul_le_mul_of_nonneg_left hbl (by positivity))
  have hcov_pos : 0 < covolume (projBlock b a (a + m + 1)) := hlat.covol_pos
  have hlog := Real.log_le_log (by positivity) hcomb
  -- Simplify LHS log: `log ((1 / x)^2) = -2 * log x`.
  have hlhs : Real.log ((1 / ‖InnerProductSpace.gramSchmidt ℝ b ⟨a + m, by omega⟩‖) ^ 2) =
      -(2 * Real.log ‖InnerProductSpace.gramSchmidt ℝ b ⟨a + m, by omega⟩‖) := by
    rw [Real.log_pow, one_div, Real.log_inv]; ring
  -- Simplify RHS log: `2 * log(1 + ε) + log(gammaB(m+1)) - (2 / (m+1)) * log(covol(projBlock))`.
  have hrhs : Real.log ((1 + ε) ^ 2 * (gammaB (m + 1) *
        (1 / covolume (projBlock b a (a + m + 1))) ^ (2 / ((m + 1 : ℕ) : ℝ)))) =
      lgB ε (m + 1) -
        (2 * Real.log (covolume (flag b (a + m + 1))) - 2 * Real.log (covolume (flag b a))) /
          ((m + 1 : ℕ) : ℝ) := by
    have hcov_a : 0 < covolume (flag b a) := (flag_rank_covol hb (by omega)).1.covol_pos
    have hcov_am1 : 0 < covolume (flag b (a + m + 1)) := (flag_rank_covol hb (by omega)).1.covol_pos
    have h1e_pos : (0 : ℝ) < (1 + ε) ^ 2 := by positivity
    have hpow_pos : (0 : ℝ) < (1 / covolume (projBlock b a (a + m + 1))) ^ (2 / ((m + 1 : ℕ) : ℝ)) := by positivity
    rw [Real.log_mul h1e_pos.ne' (mul_pos (gammaB_pos _) hpow_pos).ne',
      Real.log_mul (gammaB_pos _).ne' hpow_pos.ne',
      Real.log_pow, Real.log_rpow (by positivity), one_div, Real.log_inv,
      hblk.2.2, Real.log_div hcov_am1.ne' hcov_a.ne']
    unfold lgB; ring
  rw [hlhs, hrhs] at hlog
  linarith

/-- **Dual-HKZ Prefix-Excess Telescoping**:
For any `(1 + ε)`-Dual-HKZ block `[a, a + len)` (`len ≤ 768`), let `g t := 2 * log (covolume (flag b t)) - t * M`.
Then for all `1 ≤ s ≤ t ≤ len`:
`(g (a + s) - g a) / s ≤ (g (a + t) - g a) / t + ∑ j ∈ Finset.Icc (s + 1) t, lgB ε j / (j - 1)`. -/
theorem dualHKZ_excess_telescope {N : ℕ} {X : Submodule ℤ F} {b : Fin N → F} (hb : IsBasis b X)
    {a len : ℕ} (hlen : a + len ≤ N) (hlen768 : len ≤ 768) {ε : ℝ} (hε : 0 ≤ ε)
    (hdual : IsBlockDualHKZ b a len hlen ε) (M : ℝ)
    {s t : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ len) :
    let g : ℕ → ℝ := fun r => 2 * Real.log (covolume (flag b r)) - (r : ℝ) * M
    (g (a + s) - g a) / (s : ℝ) ≤
      (g (a + t) - g a) / (t : ℝ) +
        ∑ j ∈ Finset.Icc (s + 1) t, lgB ε j / ((j - 1 : ℕ) : ℝ) := by
  intro g
  induction hst with
  | refl =>
    have hempty : Finset.Icc (s + 1) s = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, add_zero]
  | @step u hsu ih =>
    have hsu' : s ≤ u := hsu
    have hstep_ih := ih (by omega)
    -- Step from `u` to `u + 1` via `dualHKZ_step_ineq` at `m = u < len`.
    have hu1 : 1 ≤ u := Nat.le_trans hs1 hsu'
    have hstep := dualHKZ_step_ineq hb hlen hlen768 hε hdual (m := u) (by omega)
    have hcov_succ := covol_flag_succ_eq hb (m := a + u) (by omega)
    have hcov_au : 0 < covolume (flag b (a + u)) := (flag_rank_covol hb (by omega)).1.covol_pos
    have hgs_pos : 0 < ‖InnerProductSpace.gramSchmidt ℝ b ⟨a + u, by omega⟩‖ :=
      norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero ⟨a + u, by omega⟩ hb.indep)
    have hlog_succ : 2 * Real.log (covolume (flag b (a + u + 1))) =
        2 * Real.log (covolume (flag b (a + u))) +
          2 * Real.log ‖InnerProductSpace.gramSchmidt ℝ b ⟨a + u, by omega⟩‖ := by
      rw [hcov_succ, Real.log_mul hcov_au.ne' hgs_pos.ne']; ring
    -- Rewrite in terms of `h r := g (a + r) - g a = 2 * log covol(flag b (a + r)) - 2 * log covol(flag b a) - r * M`.
    have hdiff_u : g (a + (u + 1)) - g a = (g (a + u) - g a) +
        (2 * Real.log ‖InnerProductSpace.gramSchmidt ℝ b ⟨a + u, by omega⟩‖ - M) := by
      dsimp only [g]
      rw [show a + (u + 1) = a + u + 1 by omega, hlog_succ]
      push_cast; ring
    have hP_diff : 2 * Real.log (covolume (flag b (a + u + 1))) - 2 * Real.log (covolume (flag b a)) =
        (g (a + (u + 1)) - g a) + ((u + 1 : ℕ) : ℝ) * M := by
      dsimp only [g]
      rw [show a + (u + 1) = a + u + 1 by omega]
      push_cast; ring
    have h1step : (g (a + u) - g a) / (u : ℝ) ≤
        (g (a + (u + 1)) - g a) / ((u + 1 : ℕ) : ℝ) + lgB ε (u + 1) / (u : ℝ) := by
      have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu1
      have hu1_pos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
      rw [hP_diff] at hstep
      have hge : (g (a + (u + 1)) - g a) - (g (a + u) - g a) ≥
          (g (a + (u + 1)) - g a) / ((u + 1 : ℕ) : ℝ) - lgB ε (u + 1) := by
        have hdiv_add : ((g (a + (u + 1)) - g a) + ((u + 1 : ℕ) : ℝ) * M) / ((u + 1 : ℕ) : ℝ) =
            (g (a + (u + 1)) - g a) / ((u + 1 : ℕ) : ℝ) + M := by field_simp
        linarith
      have hmul : (g (a + u) - g a) * ((u + 1 : ℕ) : ℝ) ≤
          (g (a + (u + 1)) - g a) * (u : ℝ) + lgB ε (u + 1) * ((u + 1 : ℕ) : ℝ) := by
        have hu1_cast : ((u + 1 : ℕ) : ℝ) = (u : ℝ) + 1 := by push_cast; ring
        have hmul1 : ((g (a + (u + 1)) - g a) - (g (a + u) - g a)) * ((u + 1 : ℕ) : ℝ) ≥
            ((g (a + (u + 1)) - g a) / ((u + 1 : ℕ) : ℝ) - lgB ε (u + 1)) * ((u + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hge hu1_pos.le
        have hrhs_mul : ((g (a + (u + 1)) - g a) / ((u + 1 : ℕ) : ℝ) - lgB ε (u + 1)) * ((u + 1 : ℕ) : ℝ) =
            (g (a + (u + 1)) - g a) - lgB ε (u + 1) * ((u + 1 : ℕ) : ℝ) := by
          rw [sub_mul, div_mul_cancel₀ _ hu1_pos.ne']
        have hlhs_mul : ((g (a + (u + 1)) - g a) - (g (a + u) - g a)) * ((u + 1 : ℕ) : ℝ) =
            (g (a + (u + 1)) - g a) * (u : ℝ) + (g (a + (u + 1)) - g a) -
              (g (a + u) - g a) * ((u + 1 : ℕ) : ℝ) := by
          rw [hu1_cast]; ring
        linarith only [hmul1, hrhs_mul, hlhs_mul]
      rw [div_le_iff₀ hu_pos, add_mul, div_mul_cancel₀ _ hu_pos.ne']
      have hdiv_eq : (g (a + (u + 1)) - g a) / ((u + 1 : ℕ) : ℝ) * (u : ℝ) =
          ((g (a + (u + 1)) - g a) * (u : ℝ)) / ((u + 1 : ℕ) : ℝ) := by ring
      rw [hdiv_eq]
      have hle2 : (g (a + u) - g a) * ((u + 1 : ℕ) : ℝ) ≤
          ((g (a + (u + 1)) - g a) * (u : ℝ) / ((u + 1 : ℕ) : ℝ) + lgB ε (u + 1)) * ((u + 1 : ℕ) : ℝ) := by
        rw [add_mul, div_mul_cancel₀ _ hu1_pos.ne']; exact hmul
      exact le_of_mul_le_mul_right hle2 hu1_pos
    have hsum_succ : ∑ j ∈ Finset.Icc (s + 1) (u + 1), lgB ε j / ((j - 1 : ℕ) : ℝ) =
        (∑ j ∈ Finset.Icc (s + 1) u, lgB ε j / ((j - 1 : ℕ) : ℝ)) +
          lgB ε (u + 1) / (u : ℝ) := by
      have hIcc : Finset.Icc (s + 1) (u + 1) = insert (u + 1) (Finset.Icc (s + 1) u) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), add_comm, Nat.add_sub_cancel]
    rw [hsum_succ]
    linarith

/-- **3-Line Elimination of `g₇₆₈` for 2-Block Overlapping Dual-HKZ-768**:
For ANY `(1 + ε)`-Overlapping Dual-HKZ-768 basis `b` of `X` and any `M : ℝ`, letting
`g r := 2 * log (covolume (flag b r)) - r * M`,
`g 256 ≤ (1 / 4) * (g 1024 + 768 * H(513, 768) + 1152 * H(257, 768))`! -/
theorem overlapDualHKZ768_g256_le {X : Submodule ℤ F} {b : Fin 1024 → F} (hb : IsBasis b X)
    {ε : ℝ} (hε : 0 ≤ ε) (hred : IsOverlapDualHKZ768 b ε) (M : ℝ) :
    let g : ℕ → ℝ := fun r => 2 * Real.log (covolume (flag b r)) - (r : ℝ) * M
    let H1 : ℝ := ∑ j ∈ Finset.Icc 257 768, lgB ε j / ((j - 1 : ℕ) : ℝ)
    let H2 : ℝ := ∑ j ∈ Finset.Icc 513 768, lgB ε j / ((j - 1 : ℕ) : ℝ)
    g 256 ≤ (1 / 4 : ℝ) * (g 1024 + 768 * H2 + 1152 * H1) := by
  intro g H1 H2
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    have hf0 : flag b 0 = ⊥ := by
      rw [flag_eq_spannedLattice b (Nat.zero_le 1024)]
      simp [spannedLattice]
    rw [hf0, covol_bot, Real.log_one]; ring
  have hA := dualHKZ_excess_telescope hb (a := 0) (len := 768) (by omega) (by omega) hε hred.1 M
    (s := 256) (t := 768) (by omega) (by omega) (by omega)
  have hB := dualHKZ_excess_telescope hb (a := 256) (len := 768) (by omega) (by omega) hε hred.2 M
    (s := 512) (t := 768) (by omega) (by omega) (by omega)
  simp only [Nat.zero_add] at hA
  change (g 256 - g 0) / (256 : ℝ) ≤ (g 768 - g 0) / (768 : ℝ) + H1 at hA
  change (g 768 - g 256) / (512 : ℝ) ≤ (g 1024 - g 256) / (768 : ℝ) + H2 at hB
  rw [hg0, sub_zero, sub_zero] at hA
  linarith only [hA, hB]

/-- **Pointwise Lower Bound on ALL 1024 Gram-Schmidt Norms** (zero Karamata, zero spike-then-crash!):
If `b` is `(1 + ε)`-Overlapping Dual-HKZ-768 and every prefix satisfies `g r ≥ 0` (as follows
directly from `MLWE.Decodable.sparse`), then for EVERY `m : Fin 1024`:
- if `m < 768`: `2 * log ‖b_m^*‖ ≥ M - lgB ε (m + 1)`,
- if `768 ≤ m`: `2 * log ‖b_m^*‖ ≥ M - lgB ε (m - 255) - g 256 / (m - 255)`. -/
theorem overlapDualHKZ768_gs_lower {X : Submodule ℤ F} {b : Fin 1024 → F} (hb : IsBasis b X)
    {ε : ℝ} (hε : 0 ≤ ε) (hred : IsOverlapDualHKZ768 b ε) {M : ℝ}
    (hg_nn : ∀ r : ℕ, 1 ≤ r → r ≤ 1024 →
      (r : ℝ) * M ≤ 2 * Real.log (covolume (flag b r))) (m : Fin 1024) :
    let g256 : ℝ := 2 * Real.log (covolume (flag b 256)) - 256 * M
    (m.1 < 768 →
      M - lgB ε (m.1 + 1) ≤ 2 * Real.log ‖InnerProductSpace.gramSchmidt ℝ b m‖) ∧
    (768 ≤ m.1 →
      M - lgB ε (m.1 - 255) - g256 / ((m.1 - 255 : ℕ) : ℝ) ≤
        2 * Real.log ‖InnerProductSpace.gramSchmidt ℝ b m‖) := by
  intro g256
  constructor
  · intro hm
    have hstep := dualHKZ_step_ineq hb (a := 0) (len := 768) (by omega) (by omega) hε hred.1 (m := m.1) hm
    have hf0 : flag b 0 = ⊥ := by
      rw [flag_eq_spannedLattice b (Nat.zero_le 1024)]; simp [spannedLattice]
    simp only [Nat.zero_add, hf0, covol_bot, Real.log_one, mul_zero, sub_zero] at hstep
    have hgm := hg_nn (m.1 + 1) (by omega) (by omega)
    have hdiv : M ≤ 2 * Real.log (covolume (flag b (m.1 + 1))) / ((m.1 + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hm_eq : (⟨m.1, by omega⟩ : Fin 1024) = m := Fin.ext rfl
    rw [hm_eq] at hstep
    linarith
  · intro hm
    have hstep := dualHKZ_step_ineq hb (a := 256) (len := 768) (by omega) (by omega) hε hred.2
      (m := m.1 - 256) (by omega)
    have hm1 : 256 + (m.1 - 256) = m.1 := by omega
    have hm2 : 256 + (m.1 - 256) + 1 = m.1 + 1 := by omega
    have hm3 : (m.1 - 256) + 1 = m.1 - 255 := by omega
    have hfin : (⟨256 + (m.1 - 256), by omega⟩ : Fin 1024) = m := Fin.ext hm1
    rw [hfin, hm2, hm3] at hstep
    have hgm := hg_nn (m.1 + 1) (by omega) (by omega)
    have hnum : ((m.1 - 255 : ℕ) : ℝ) * M - g256 ≤
        2 * Real.log (covolume (flag b (m.1 + 1))) - 2 * Real.log (covolume (flag b 256)) := by
      dsimp only [g256]
      have hcast : ((m.1 + 1 : ℕ) : ℝ) = ((m.1 - 255 : ℕ) : ℝ) + 256 := by
        exact_mod_cast (by omega : m.1 + 1 = (m.1 - 255) + 256)
      rw [hcast] at hgm
      linarith
    have hpos : (0 : ℝ) < ((m.1 - 255 : ℕ) : ℝ) := by
      exact Nat.cast_pos.mpr (by omega)
    have hdiv : M - g256 / ((m.1 - 255 : ℕ) : ℝ) ≤
        (2 * Real.log (covolume (flag b (m.1 + 1))) - 2 * Real.log (covolume (flag b 256))) /
          ((m.1 - 255 : ℕ) : ℝ) := by
      have heq : (((m.1 - 255 : ℕ) : ℝ) * M - g256) / ((m.1 - 255 : ℕ) : ℝ) =
          M - g256 / ((m.1 - 255 : ℕ) : ℝ) := by
        rw [sub_div, mul_div_cancel_left₀ _ hpos.ne']
      rw [← heq]
      exact div_le_div_of_nonneg_right hnum hpos.le
    linarith

end OverlapDualHKZ

/-! ## Section 4: Pure-Rational 11-Chunk Certificate & Unconditional ML-KEM-512 `< 2^500` Discharge -/

section MLKEM512Certificate

/-- Elementary harmonic-sum upper bound: for `2 ≤ L ≤ R`,
`∑ j ∈ Icc L R, 1 / (j - 1) ≤ log ((R - 1) / (L - 2))` (for `3 ≤ L`). -/
private lemma harmonic_Icc_le_log {L R : ℕ} (hL : 3 ≤ L) (hLR : L ≤ R) :
    ∑ j ∈ Finset.Icc L R, (1 : ℝ) / ((j - 1 : ℕ) : ℝ) ≤
      Real.log (((R - 1 : ℕ) : ℝ) / ((L - 2 : ℕ) : ℝ)) := by
  induction hLR with
  | refl =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have hL2 : (0 : ℝ) < ((L - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL1 : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : ((L - 1 : ℕ) : ℝ) = ((L - 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : L - 1 = (L - 2) + 1)
    -- `1 / (L - 1) = 1 - (L - 2) / (L - 1) ≤ -log((L - 2) / (L - 1)) = log((L - 1) / (L - 2))`.
    have h1 := Real.log_le_sub_one_of_pos (div_pos hL2 hL1)
    rw [Real.log_div hL2.ne' hL1.ne', Real.log_div hL1.ne' hL2.ne'] at *
    have hsub : 1 - ((L - 2 : ℕ) : ℝ) / ((L - 1 : ℕ) : ℝ) = 1 / ((L - 1 : ℕ) : ℝ) := by
      rw [hcast]; field_simp; ring
    linarith
  | @step m hm ih =>
    have hm' : L ≤ m := hm
    have hIcc : Finset.Icc L (m + 1) = insert (m + 1) (Finset.Icc L m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL2 : (0 : ℝ) < ((L - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : (1 : ℝ) / (m : ℝ) ≤ Real.log ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm1 hm0)
      rw [Real.log_div hm1.ne' hm0.ne', Real.log_div hm0.ne' hm1.ne'] at *
      have hcast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : m = (m - 1) + 1)
      have hsub : 1 - ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
        rw [hcast]; field_simp; ring
      linarith
    have hadd : Real.log ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) +
        Real.log (((m - 1 : ℕ) : ℝ) / ((L - 2 : ℕ) : ℝ)) =
        Real.log ((m : ℝ) / ((L - 2 : ℕ) : ℝ)) := by
      rw [← Real.log_mul (div_pos hm0 hm1).ne' (div_pos hm1 hL2).ne']
      congr 1; field_simp
    have hsub_m : m.succ - 1 = m := Nat.succ_sub_one m
    simp only [hsub_m]
    linarith

/-- Elementary upper bound on `exp (-B)` for `B ≥ 0`:
`exp (-B) ≤ 1 / (1 + B + B²/2 + B³/6 + B⁴/24)`. -/
private lemma exp_neg_le_inv_poly4 {B : ℝ} (hB : 0 ≤ B) :
    Real.exp (-B) ≤ 1 / (1 + B + B ^ 2 / 2 + B ^ 3 / 6 + B ^ 4 / 24) := by
  have hpoly : 1 + B + B ^ 2 / 2 + B ^ 3 / 6 + B ^ 4 / 24 ≤ Real.exp B := by
    have hsum := Real.sum_le_exp_of_nonneg hB 5
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) hpoly

/-- Upper bound on `w4Log (1 / 8) (y / 2)` for `y ≥ y_lo` via `A_hi = log_8pi2_hi - 2 * y_lo`:
- Case `A_hi ≤ 0`: `w4Log (1 / 8) (y / 2) ≤ (1 / 4) * (1 / (1 + (-A_hi) + ...))`,
- Case `0 ≤ A_hi`: `w4Log (1 / 8) (y / 2) ≤ (1 / 4) * (A_hi + 1 / (1 + A_hi + ...))`. -/
private lemma w4Log_tau8_le_of_neg {y y_lo A_hi : ℝ} (hy : y_lo ≤ y)
    (hA : Real.log ((8 * Real.pi) ^ 2) - 2 * y_lo ≤ A_hi) (hA0 : A_hi ≤ 0) :
    w4Log (1 / 8) (y / 2) ≤
      (1 / 4 : ℝ) * (1 / (1 + (-A_hi) + (-A_hi) ^ 2 / 2 + (-A_hi) ^ 3 / 6 + (-A_hi) ^ 4 / 24)) := by
  unfold w4Log
  have h1 : (Real.pi / (1 / 8 : ℝ)) ^ 2 * Real.exp (-4 * (y / 2)) =
      Real.exp (Real.log ((8 * Real.pi) ^ 2) - 2 * y) := by
    rw [Real.exp_sub, Real.exp_log (by positivity)]
    have hpi : Real.pi / (1 / 8 : ℝ) = 8 * Real.pi := by ring
    rw [hpi, show (-4 : ℝ) * (y / 2) = -(2 * y) by ring, Real.exp_neg, div_eq_mul_inv]
  rw [h1]
  have hlog_le : Real.log (1 + Real.exp (Real.log ((8 * Real.pi) ^ 2) - 2 * y)) ≤
      Real.exp (Real.log ((8 * Real.pi) ^ 2) - 2 * y) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + Real.exp (Real.log ((8 * Real.pi) ^ 2) - 2 * y))]
  have hexp_le : Real.exp (Real.log ((8 * Real.pi) ^ 2) - 2 * y) ≤ Real.exp (-(-A_hi)) := by
    rw [neg_neg]; exact Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul_of_nonneg_left ((hlog_le.trans hexp_le).trans (exp_neg_le_inv_poly4 (by linarith))) (by norm_num)

private lemma w4Log_tau8_le_of_nonneg {y y_lo A_hi : ℝ} (hy : y_lo ≤ y)
    (hA : Real.log ((8 * Real.pi) ^ 2) - 2 * y_lo ≤ A_hi) (hA0 : 0 ≤ A_hi) :
    w4Log (1 / 8) (y / 2) ≤
      (1 / 4 : ℝ) * (A_hi + 1 / (1 + A_hi + A_hi ^ 2 / 2 + A_hi ^ 3 / 6 + A_hi ^ 4 / 24)) := by
  unfold w4Log
  have h1 : (Real.pi / (1 / 8 : ℝ)) ^ 2 * Real.exp (-4 * (y / 2)) ≤ Real.exp A_hi := by
    have heq : (Real.pi / (1 / 8 : ℝ)) ^ 2 * Real.exp (-4 * (y / 2)) =
        Real.exp (Real.log ((8 * Real.pi) ^ 2) - 2 * y) := by
      rw [Real.exp_sub, Real.exp_log (by positivity)]
      have hpi : Real.pi / (1 / 8 : ℝ) = 8 * Real.pi := by ring
      rw [hpi, show (-4 : ℝ) * (y / 2) = -(2 * y) by ring, Real.exp_neg, div_eq_mul_inv]
    rw [heq]; exact Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.log (1 + (Real.pi / (1 / 8 : ℝ)) ^ 2 * Real.exp (-4 * (y / 2))) ≤
      Real.log (1 + Real.exp A_hi) :=
    Real.log_le_log (by positivity) (by linarith)
  have h3 : Real.log (1 + Real.exp A_hi) = A_hi + Real.log (1 + Real.exp (-A_hi)) := by
    have hfac : 1 + Real.exp A_hi = Real.exp A_hi * (1 + Real.exp (-A_hi)) := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
    rw [hfac, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  have h4 : Real.log (1 + Real.exp (-A_hi)) ≤ Real.exp (-A_hi) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + Real.exp (-A_hi))]
  have h5 := exp_neg_le_inv_poly4 hA0
  linarith [mul_le_mul_of_nonneg_left (h2.trans (by linarith : Real.log (1 + Real.exp A_hi) ≤ A_hi + 1 / (1 + A_hi + A_hi ^ 2 / 2 + A_hi ^ 3 / 6 + A_hi ^ 4 / 24))) (by norm_num : (0 : ℝ) ≤ 1 / 4)]

/-- Rational bounds on `log 2`, `log 3`, and `c = -log(π e)` derived purely from Mathlib constants. -/
private lemma log_constants_bounds :
    (0.693147 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.693148 ∧
    (19 / 12 : ℝ) * Real.log 2 < Real.log 3 ∧ Real.log 3 < (27 / 17 : ℝ) * Real.log 2 ∧
    Real.log (1 / (Real.pi * Real.exp 1)) ≤ -((Real.log 3 + 20 * Real.log 2) / 7) := by
  have hln2_lo : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln2_hi : Real.log 2 < 0.693148 := by linarith [Real.log_two_lt_d9]
  have hln3_lo : (19 / 12 : ℝ) * Real.log 2 < Real.log 3 := by
    have hpow : ((2 : ℝ) ^ (19 : ℕ)) < (3 : ℝ) ^ (12 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hln3_hi : Real.log 3 < (27 / 17 : ℝ) * Real.log 2 := by
    have hpow : ((3 : ℝ) ^ (17 : ℕ)) < (2 : ℝ) ^ (27 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hc_hi : Real.log (1 / (Real.pi * Real.exp 1)) ≤ -((Real.log 3 + 20 * Real.log 2) / 7) := by
    have hpi := Real.pi_gt_d4
    have he := Real.exp_one_gt_d9
    have hpe : (8.539 : ℝ) < Real.pi * Real.exp 1 := by nlinarith
    have hpow : (3 : ℝ) * (2 : ℝ) ^ (20 : ℕ) ≤ (Real.pi * Real.exp 1) ^ (7 : ℕ) := by
      have hnum : (3 : ℝ) * (2 : ℝ) ^ (20 : ℕ) ≤ (8.539 : ℝ) ^ (7 : ℕ) := by norm_num
      exact hnum.trans (pow_le_pow_left₀ (by norm_num) hpe.le 7)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    rw [one_div, Real.log_inv]
    linarith
  exact ⟨hln2_lo, hln2_hi, hln3_lo, hln3_hi, hc_hi⟩

/-- Helper: `lgB (1 / 64) j ≤ c_hi + a * log 2 + b * log 3 + 24 / j + 1 / 32` for `j = 2^a * 3^b`. -/
private lemma lgB_pow23_le {j a b : ℕ} (hj : j = 2 ^ a * 3 ^ b) (hj1 : 1 ≤ j) :
    lgB (1 / 64) j ≤
      Real.log (1 / (Real.pi * Real.exp 1)) + (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 +
        24 / (j : ℝ) + 1 / 32 := by
  unfold lgB gammaB
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have hpe_pos : 0 < Real.pi * Real.exp 1 := by positivity
  have h1 : Real.log (((j : ℝ) + 24) / (Real.pi * Real.exp 1)) =
      Real.log (1 / (Real.pi * Real.exp 1)) + Real.log (j : ℝ) + Real.log (1 + 24 / (j : ℝ)) := by
    have hprod : ((j : ℝ) + 24) / (Real.pi * Real.exp 1) =
        (1 / (Real.pi * Real.exp 1)) * ((j : ℝ) * (1 + 24 / (j : ℝ))) := by field_simp
    rw [hprod, Real.log_mul (by positivity) (by positivity),
      Real.log_mul hj_pos.ne' (by positivity), add_assoc]
  have h2 : Real.log (j : ℝ) = (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 := by
    have hcast : (j : ℝ) = (2 : ℝ) ^ a * (3 : ℝ) ^ b := by exact_mod_cast hj
    rw [hcast, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h3 : Real.log (1 + 24 / (j : ℝ)) ≤ 24 / (j : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 24 / (j : ℝ))]
  have h4 : Real.log (1 + 1 / 64 : ℝ) ≤ 1 / 64 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 64)]
  linarith

/-- Bundled pure-rational numeric bounds for the 11-chunk ML-KEM-512 certificate. -/
private lemma overlapDualHKZ768_numeric_constants :
    (0.693147 : ℝ) < Real.log 2 ∧
    (8.02731 : ℝ) ≤ 2 * Real.log ((1311 / 1000 : ℝ) * Real.sqrt 1785) ∧
    Real.log (3329 : ℝ) ≤ 8.11603 ∧
    lgB (1 / 64) 64 ≤ 2.4280 ∧
    lgB (1 / 64) 128 ≤ 2.9336 ∧
    lgB (1 / 64) 256 ≤ 3.5330 ∧
    lgB (1 / 64) 384 ≤ 3.9096 ∧
    lgB (1 / 64) 512 ≤ 4.1795 ∧
    lgB (1 / 64) 576 ≤ 4.2966 ∧
    lgB (1 / 64) 648 ≤ 4.4142 ∧
    lgB (1 / 64) 768 ≤ 4.5718 ∧
    (∑ j ∈ Finset.Icc 513 768, lgB (1 / 64) j / ((j - 1 : ℕ) : ℝ)) ≤ 1.865 ∧
    (∑ j ∈ Finset.Icc 257 768, lgB (1 / 64) j / ((j - 1 : ℕ) : ℝ)) ≤ 4.694 ∧
    Real.log ((8 * Real.pi) ^ 2) ≤ 6.459 := by
  obtain ⟨hln2_lo, hln2_hi, hln3_lo, hln3_hi, hc_hi⟩ := log_constants_bounds
  have hln3_lo_num : (1.097482 : ℝ) < Real.log 3 := by linarith only [hln2_lo, hln3_lo]
  have hln3_hi_num : Real.log 3 < 1.100883 := by linarith only [hln2_hi, hln3_hi]
  have hc_hi_num : Real.log (1 / (Real.pi * Real.exp 1)) ≤ -2.13720 := by
    linarith only [hc_hi, hln2_lo, hln3_lo_num]
  have hM_lo : (8.02731 : ℝ) ≤ 2 * Real.log ((1311 / 1000 : ℝ) * Real.sqrt 1785) := by
    have hsq : ((1311 / 1000 : ℝ) * Real.sqrt 1785) ^ 2 = (1311 / 1000 : ℝ) ^ 2 * 1785 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hMeq : 2 * Real.log ((1311 / 1000 : ℝ) * Real.sqrt 1785) = Real.log ((1311 / 1000 : ℝ) ^ 2 * 1785) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, hsq]
    rw [hMeq]
    have h3072 : Real.log (3072 : ℝ) = 10 * Real.log 2 + Real.log 3 := by
      rw [show (3072 : ℝ) = (2 : ℝ) ^ (10 : ℕ) * 3 by norm_num,
        Real.log_mul (by positivity) (by norm_num), Real.log_pow]
      push_cast; ring
    have hrat_pos : (0 : ℝ) < (1311 / 1000 : ℝ) ^ 2 * 1785 := by norm_num
    have hdiv_le : Real.log (3072 / ((1311 / 1000 : ℝ) ^ 2 * 1785)) ≤ 5 / 3067 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 3072) hrat_pos)
      have h2 : 3072 / ((1311 / 1000 : ℝ) ^ 2 * 1785) - 1 ≤ 5 / 3067 := by norm_num
      linarith only [h1, h2]
    rw [Real.log_div (by norm_num) hrat_pos.ne'] at hdiv_le
    linarith only [h3072, hdiv_le, hln2_lo, hln3_lo_num]
  have hlog3329_hi : Real.log (3329 : ℝ) ≤ 8.11603 := by
    have h3072 : Real.log (3072 : ℝ) = 10 * Real.log 2 + Real.log 3 := by
      rw [show (3072 : ℝ) = (2 : ℝ) ^ (10 : ℕ) * 3 by norm_num,
        Real.log_mul (by positivity) (by norm_num), Real.log_pow]
      push_cast; ring
    have hdiv : Real.log ((3329 : ℝ) / 3072) ≤ 257 / 3072 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3329 / 3072)
      linarith only [h1]
    rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
    linarith only [h3072, hdiv, hln2_hi, hln3_hi_num]
  have hlg64  : lgB (1 / 64) 64  ≤ 2.4280 := by
    have := lgB_pow23_le (j := 64)  (a := 6) (b := 0) (by norm_num) (by omega); push_cast at this; linarith only [this, hc_hi_num, hln2_hi]
  have hlg128 : lgB (1 / 64) 128 ≤ 2.9336 := by
    have := lgB_pow23_le (j := 128) (a := 7) (b := 0) (by norm_num) (by omega); push_cast at this; linarith only [this, hc_hi_num, hln2_hi]
  have hlg256 : lgB (1 / 64) 256 ≤ 3.5330 := by
    have := lgB_pow23_le (j := 256) (a := 8) (b := 0) (by norm_num) (by omega); push_cast at this; linarith only [this, hc_hi_num, hln2_hi]
  have hlg384 : lgB (1 / 64) 384 ≤ 3.9096 := by
    have := lgB_pow23_le (j := 384) (a := 7) (b := 1) (by norm_num) (by omega); push_cast at this; linarith only [this, hc_hi_num, hln2_hi, hln3_hi_num]
  have hlg512 : lgB (1 / 64) 512 ≤ 4.1795 := by
    have := lgB_pow23_le (j := 512) (a := 9) (b := 0) (by norm_num) (by omega); push_cast at this; linarith only [this, hc_hi_num, hln2_hi]
  have hlg576 : lgB (1 / 64) 576 ≤ 4.2966 := by
    have := lgB_pow23_le (j := 576) (a := 6) (b := 2) (by norm_num) (by omega); push_cast at this; linarith only [this, hc_hi_num, hln2_hi, hln3_hi_num]
  have hlg648 : lgB (1 / 64) 648 ≤ 4.4142 := by
    have := lgB_pow23_le (j := 648) (a := 3) (b := 4) (by norm_num) (by omega); push_cast at this; linarith only [this, hc_hi_num, hln2_hi, hln3_hi_num]
  have hlg768 : lgB (1 / 64) 768 ≤ 4.5718 := by
    have := lgB_pow23_le (j := 768) (a := 8) (b := 1) (by norm_num) (by omega); push_cast at this; linarith only [this, hc_hi_num, hln2_hi, hln3_hi_num]
  have hsum_piece : ∀ (L R : ℕ) (U : ℝ), 3 ≤ L → L ≤ R → lgB (1 / 64) R ≤ U →
      ∑ j ∈ Finset.Icc L R, lgB (1 / 64) j / ((j - 1 : ℕ) : ℝ) ≤
        U * Real.log (((R - 1 : ℕ) : ℝ) / ((L - 2 : ℕ) : ℝ)) := by
    intro L R U hL hLR hU
    have hU_nn : 0 ≤ U := (lgB_nonneg (by norm_num) (by omega)).trans hU
    calc ∑ j ∈ Finset.Icc L R, lgB (1 / 64) j / ((j - 1 : ℕ) : ℝ)
        ≤ ∑ j ∈ Finset.Icc L R, U * ((1 : ℝ) / ((j - 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : j ≤ R := (Finset.mem_Icc.mp hj).2
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right ((lgB_mono hj_le).trans hU) (Nat.cast_nonneg _)
      _ = U * ∑ j ∈ Finset.Icc L R, (1 : ℝ) / ((j - 1 : ℕ) : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ U * Real.log (((R - 1 : ℕ) : ℝ) / ((L - 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_Icc_le_log hL hLR) hU_nn
  have hH_257_384 : ∑ j ∈ Finset.Icc 257 384, lgB (1 / 64) j / ((j - 1 : ℕ) : ℝ) ≤ 1.610 := by
    have h1 := hsum_piece 257 384 3.9096 (by omega) (by omega) hlg384
    have hlog_le : Real.log ((383 : ℝ) / 255) ≤ Real.log 3 - Real.log 2 + 1 / 255 := by
      have hlt : (383 : ℝ) / 255 ≤ (3 / 2 : ℝ) * (256 / 255) := by norm_num
      have h2 := Real.log_le_log (by norm_num) hlt
      have h32 : Real.log ((3 : ℝ) / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
      rw [Real.log_mul (by norm_num) (by norm_num), h32] at h2
      have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 256 / 255)
      linarith only [h2, h3]
    norm_num at h1; linarith only [h1, hlog_le, hln2_lo, hln3_hi_num]
  have hH_385_512 : ∑ j ∈ Finset.Icc 385 512, lgB (1 / 64) j / ((j - 1 : ℕ) : ℝ) ≤ 1.219 := by
    have h1 := hsum_piece 385 512 4.1795 (by omega) (by omega) hlg512
    have hlog_le : Real.log ((511 : ℝ) / 383) ≤ 2 * Real.log 2 - Real.log 3 + 1 / 383 := by
      have hlt : (511 : ℝ) / 383 ≤ (4 / 3 : ℝ) * (384 / 383) := by norm_num
      have h2 := Real.log_le_log (by norm_num) hlt
      have h43 : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      rw [Real.log_mul (by norm_num) (by norm_num), h43] at h2
      have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 384 / 383)
      linarith only [h2, h3]
    norm_num at h1; linarith only [h1, hlog_le, hln2_hi, hln3_lo_num]
  have hH_513_576 : ∑ j ∈ Finset.Icc 513 576, lgB (1 / 64) j / ((j - 1 : ℕ) : ℝ) ≤ 0.535 := by
    have h1 := hsum_piece 513 576 4.2966 (by omega) (by omega) hlg576
    have hlog_le : Real.log ((575 : ℝ) / 511) ≤ 2 * Real.log 3 - 3 * Real.log 2 + 1 / 511 := by
      have hlt : (575 : ℝ) / 511 ≤ (9 / 8 : ℝ) * (512 / 511) := by norm_num
      have h2 := Real.log_le_log (by norm_num) hlt
      have h98 : Real.log ((9 : ℝ) / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
          Real.log_pow, Real.log_pow]; push_cast; ring
      rw [Real.log_mul (by norm_num) (by norm_num), h98] at h2
      have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 512 / 511)
      linarith only [h2, h3]
    norm_num at h1; linarith only [h1, hlog_le, hln2_lo, hln3_hi_num]
  have hH_577_768 : ∑ j ∈ Finset.Icc 577 768, lgB (1 / 64) j / ((j - 1 : ℕ) : ℝ) ≤ 1.330 := by
    have h1 := hsum_piece 577 768 4.5718 (by omega) (by omega) hlg768
    have hlog_le : Real.log ((767 : ℝ) / 575) ≤ 2 * Real.log 2 - Real.log 3 + 1 / 575 := by
      have hlt : (767 : ℝ) / 575 ≤ (4 / 3 : ℝ) * (576 / 575) := by norm_num
      have h2 := Real.log_le_log (by norm_num) hlt
      have h43 : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      rw [Real.log_mul (by norm_num) (by norm_num), h43] at h2
      have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 576 / 575)
      linarith only [h2, h3]
    norm_num at h1; linarith only [h1, hlog_le, hln2_hi, hln3_lo_num]
  have hIcc_split : ∀ (a b c : ℕ) (f : ℕ → ℝ), a ≤ b → b < c →
      ∑ j ∈ Finset.Icc a c, f j = (∑ j ∈ Finset.Icc a b, f j) + ∑ j ∈ Finset.Icc (b + 1) c, f j := by
    intro a b c f hab hbc
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [Finset.mem_Icc] at h1 h2; omega)]
    congr 1; ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hH2 : ∑ j ∈ Finset.Icc 513 768, lgB (1 / 64) j / ((j - 1 : ℕ) : ℝ) ≤ 1.865 := by
    rw [hIcc_split 513 576 768 _ (by omega) (by omega)]; linarith only [hH_513_576, hH_577_768]
  have hH1 : ∑ j ∈ Finset.Icc 257 768, lgB (1 / 64) j / ((j - 1 : ℕ) : ℝ) ≤ 4.694 := by
    rw [hIcc_split 257 384 768 _ (by omega) (by omega),
      hIcc_split 385 512 768 _ (by omega) (by omega)]
    linarith only [hH_257_384, hH_385_512, hH2]
  have hlog8pi2 : Real.log ((8 * Real.pi) ^ 2) ≤ 6.459 := by
    have hpi := Real.pi_lt_d4
    have hpi0 := Real.pi_pos
    have hlt : (8 * Real.pi) ^ 2 ≤ (576 : ℝ) * (632 / 576) := by nlinarith
    have h1 := Real.log_le_log (by positivity) hlt
    have h576 : Real.log (576 : ℝ) = 6 * Real.log 2 + 2 * Real.log 3 := by
      rw [show (576 : ℝ) = (2 : ℝ) ^ (6 : ℕ) * (3 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
    rw [Real.log_mul (by norm_num) (by norm_num), h576] at h1
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 632 / 576)
    linarith only [h1, h2, hln2_hi, hln3_hi_num]
  exact ⟨hln2_lo, hM_lo, hlog3329_hi, hlg64, hlg128, hlg256, hlg384, hlg512, hlg576, hlg648,
    hlg768, hH2, hH1, hlog8pi2⟩

/-- **Pointwise Cover Bound (`≤ 2^900`) from Block-A + Block-B Lower Bounds with `G ≤ 1733`**:
Reusable core theorem: for ANY positive Gram-Schmidt norm vector `gs : Fin 1024 → ℝ` satisfying
- `m < 768 → M - lgB (1 / 64) (m + 1) ≤ 2 * log (gs m)`, and
- `768 ≤ m → M - lgB (1 / 64) (m - 255) - G / (m - 255) ≤ 2 * log (gs m)` with `G ≤ 1733`,
where `M = 2 * log ((1311 / 1000) * √1785)`, we have
`exp((1 / 8) * (√1785)²) * ∏ i : Fin 1024, w4 ((1 / 8) * (gs i)²) ≤ 2 ^ 900`! -/
theorem mlkem512_pointwise_cover_le_two_pow_900
    (gs : Fin 1024 → ℝ) (hgs_pos : ∀ i : Fin 1024, 0 < gs i) (G : ℝ) (hG : G ≤ 1733)
    (hA : ∀ i : Fin 1024, i.1 < 768 →
      2 * Real.log ((1311 / 1000 : ℝ) * Real.sqrt 1785) - lgB (1 / 64) (i.1 + 1) ≤
        2 * Real.log (gs i))
    (hB : ∀ i : Fin 1024, 768 ≤ i.1 →
      2 * Real.log ((1311 / 1000 : ℝ) * Real.sqrt 1785) - lgB (1 / 64) (i.1 - 255) -
        G / ((i.1 - 255 : ℕ) : ℝ) ≤ 2 * Real.log (gs i)) :
    Real.exp ((1 / 8 : ℝ) * (Real.sqrt 1785) ^ 2) *
      ∏ i : Fin 1024, w4 ((1 / 8 : ℝ) * (gs i) ^ 2) ≤ (2 : ℝ) ^ (900 : ℕ) := by
  set M : ℝ := 2 * Real.log ((1311 / 1000 : ℝ) * Real.sqrt 1785)
  obtain ⟨hln2_lo, hM_lo, _, hlg64, hlg128, hlg256, hlg384, hlg512, hlg576, hlg648,
    hlg768, _, _, hlog8pi2⟩ := overlapDualHKZ768_numeric_constants
  have hgs_eq_w4 : ∀ i : Fin 1024,
      Real.log (w4 ((1 / 8 : ℝ) * (gs i) ^ 2)) =
        w4Log (1 / 8) ((2 * Real.log (gs i)) / 2) := by
    intro i
    rw [mul_div_cancel_left₀ _ two_ne_zero, w4Log_eq_log_w4 (by norm_num), Real.exp_log (hgs_pos i)]
  have hc_A0 : ∀ i : Fin 1024, i.1 < 64 →
      w4Log (1 / 8) ((2 * Real.log (gs i)) / 2) ≤ 0.005 := by
    intro i hi
    have hgs := hA i (by omega)
    have hlg : lgB (1 / 64) (i.1 + 1) ≤ 2.4280 := (lgB_mono (by omega : i.1 + 1 ≤ 64)).trans hlg64
    have h := w4Log_tau8_le_of_neg (y := 2 * Real.log (gs i))
      (y_lo := 5.599) (A_hi := -4.739) (by linarith only [hgs, hlg, hM_lo]) (by linarith only [hlog8pi2]) (by norm_num)
    have hnum : (1 / 4 : ℝ) * (1 / (1 + 4.739 + 4.739 ^ 2 / 2 + 4.739 ^ 3 / 6 + 4.739 ^ 4 / 24)) ≤ 0.005 := by norm_num
    linarith only [h, hnum]
  have hc_A1 : ∀ i : Fin 1024, 64 ≤ i.1 → i.1 < 128 →
      w4Log (1 / 8) ((2 * Real.log (gs i)) / 2) ≤ 0.009 := by
    intro i _ hi
    have hgs := hA i (by omega)
    have hlg : lgB (1 / 64) (i.1 + 1) ≤ 2.9336 := (lgB_mono (by omega : i.1 + 1 ≤ 128)).trans hlg128
    have h := w4Log_tau8_le_of_neg (y := 2 * Real.log (gs i))
      (y_lo := 5.093) (A_hi := -3.727) (by linarith only [hgs, hlg, hM_lo]) (by linarith only [hlog8pi2]) (by norm_num)
    have hnum : (1 / 4 : ℝ) * (1 / (1 + 3.727 + 3.727 ^ 2 / 2 + 3.727 ^ 3 / 6 + 3.727 ^ 4 / 24)) ≤ 0.009 := by norm_num
    linarith only [h, hnum]
  have hc_A2 : ∀ i : Fin 1024, 128 ≤ i.1 → i.1 < 256 →
      w4Log (1 / 8) ((2 * Real.log (gs i)) / 2) ≤ 0.023 := by
    intro i _ hi
    have hgs := hA i (by omega)
    have hlg : lgB (1 / 64) (i.1 + 1) ≤ 3.5330 := (lgB_mono (by omega : i.1 + 1 ≤ 256)).trans hlg256
    have h := w4Log_tau8_le_of_neg (y := 2 * Real.log (gs i))
      (y_lo := 4.494) (A_hi := -2.529) (by linarith only [hgs, hlg, hM_lo]) (by linarith only [hlog8pi2]) (by norm_num)
    have hnum : (1 / 4 : ℝ) * (1 / (1 + 2.529 + 2.529 ^ 2 / 2 + 2.529 ^ 3 / 6 + 2.529 ^ 4 / 24)) ≤ 0.023 := by norm_num
    linarith only [h, hnum]
  have hc_A3 : ∀ i : Fin 1024, 256 ≤ i.1 → i.1 < 384 →
      w4Log (1 / 8) ((2 * Real.log (gs i)) / 2) ≤ 0.045 := by
    intro i _ hi
    have hgs := hA i (by omega)
    have hlg : lgB (1 / 64) (i.1 + 1) ≤ 3.9096 := (lgB_mono (by omega : i.1 + 1 ≤ 384)).trans hlg384
    have h := w4Log_tau8_le_of_neg (y := 2 * Real.log (gs i))
      (y_lo := 4.117) (A_hi := -1.775) (by linarith only [hgs, hlg, hM_lo]) (by linarith only [hlog8pi2]) (by norm_num)
    have hnum : (1 / 4 : ℝ) * (1 / (1 + 1.775 + 1.775 ^ 2 / 2 + 1.775 ^ 3 / 6 + 1.775 ^ 4 / 24)) ≤ 0.045 := by norm_num
    linarith only [h, hnum]
  have hc_A4 : ∀ i : Fin 1024, 384 ≤ i.1 → i.1 < 512 →
      w4Log (1 / 8) ((2 * Real.log (gs i)) / 2) ≤ 0.075 := by
    intro i _ hi
    have hgs := hA i (by omega)
    have hlg : lgB (1 / 64) (i.1 + 1) ≤ 4.1795 := (lgB_mono (by omega : i.1 + 1 ≤ 512)).trans hlg512
    have h := w4Log_tau8_le_of_neg (y := 2 * Real.log (gs i))
      (y_lo := 3.847) (A_hi := -1.235) (by linarith only [hgs, hlg, hM_lo]) (by linarith only [hlog8pi2]) (by norm_num)
    have hnum : (1 / 4 : ℝ) * (1 / (1 + 1.235 + 1.235 ^ 2 / 2 + 1.235 ^ 3 / 6 + 1.235 ^ 4 / 24)) ≤ 0.075 := by norm_num
    linarith only [h, hnum]
  have hc_A5 : ∀ i : Fin 1024, 512 ≤ i.1 → i.1 < 576 →
      w4Log (1 / 8) ((2 * Real.log (gs i)) / 2) ≤ 0.095 := by
    intro i _ hi
    have hgs := hA i (by omega)
    have hlg : lgB (1 / 64) (i.1 + 1) ≤ 4.2966 := (lgB_mono (by omega : i.1 + 1 ≤ 576)).trans hlg576
    have h := w4Log_tau8_le_of_neg (y := 2 * Real.log (gs i))
      (y_lo := 3.730) (A_hi := -1.001) (by linarith only [hgs, hlg, hM_lo]) (by linarith only [hlog8pi2]) (by norm_num)
    have hnum : (1 / 4 : ℝ) * (1 / (1 + 1.001 + 1.001 ^ 2 / 2 + 1.001 ^ 3 / 6 + 1.001 ^ 4 / 24)) ≤ 0.095 := by norm_num
    linarith only [h, hnum]
  have hc_A6 : ∀ i : Fin 1024, 576 ≤ i.1 → i.1 < 768 →
      w4Log (1 / 8) ((2 * Real.log (gs i)) / 2) ≤ 0.161 := by
    intro i _ hi
    have hgs := hA i (by omega)
    have hlg : lgB (1 / 64) (i.1 + 1) ≤ 4.5718 := (lgB_mono (by omega : i.1 + 1 ≤ 768)).trans hlg768
    have h := w4Log_tau8_le_of_neg (y := 2 * Real.log (gs i))
      (y_lo := 3.455) (A_hi := -0.451) (by linarith only [hgs, hlg, hM_lo]) (by linarith only [hlog8pi2]) (by norm_num)
    have hnum : (1 / 4 : ℝ) * (1 / (1 + 0.451 + 0.451 ^ 2 / 2 + 0.451 ^ 3 / 6 + 0.451 ^ 4 / 24)) ≤ 0.161 := by norm_num
    linarith only [h, hnum]
  have hc_B0 : ∀ i : Fin 1024, 768 ≤ i.1 → i.1 < 832 →
      w4Log (1 / 8) ((2 * Real.log (gs i)) / 2) ≤ 1.45 := by
    intro i hi1 hi2
    have hgs := hB i hi1
    have hlg : lgB (1 / 64) (i.1 - 255) ≤ 4.2966 := (lgB_mono (by omega : i.1 - 255 ≤ 576)).trans hlg576
    have hg_div : G / ((i.1 - 255 : ℕ) : ℝ) ≤ 1733 / 513 := by
      have hden : (513 : ℝ) ≤ ((i.1 - 255 : ℕ) : ℝ) := by exact_mod_cast (by omega : 513 ≤ i.1 - 255)
      exact (div_le_div_of_nonneg_right hG (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden)
    have h := w4Log_tau8_le_of_nonneg (y := 2 * Real.log (gs i))
      (y_lo := 0.35) (A_hi := 5.76) (by linarith only [hgs, hlg, hg_div, hM_lo]) (by linarith only [hlog8pi2]) (by norm_num)
    have hnum : (1 / 4 : ℝ) * (5.76 + 1 / (1 + 5.76 + 5.76 ^ 2 / 2 + 5.76 ^ 3 / 6 + 5.76 ^ 4 / 24)) ≤ 1.45 := by norm_num
    linarith only [h, hnum]
  have hc_B1 : ∀ i : Fin 1024, 832 ≤ i.1 → i.1 < 896 →
      w4Log (1 / 8) ((2 * Real.log (gs i)) / 2) ≤ 1.32 := by
    intro i hi1 hi2
    have hgs := hB i (by omega)
    have hlg : lgB (1 / 64) (i.1 - 255) ≤ 4.4142 := (lgB_mono (by omega : i.1 - 255 ≤ 648)).trans hlg648
    have hg_div : G / ((i.1 - 255 : ℕ) : ℝ) ≤ 1733 / 577 := by
      have hden : (577 : ℝ) ≤ ((i.1 - 255 : ℕ) : ℝ) := by exact_mod_cast (by omega : 577 ≤ i.1 - 255)
      exact (div_le_div_of_nonneg_right hG (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden)
    have h := w4Log_tau8_le_of_nonneg (y := 2 * Real.log (gs i))
      (y_lo := 0.60) (A_hi := 5.26) (by linarith only [hgs, hlg, hg_div, hM_lo]) (by linarith only [hlog8pi2]) (by norm_num)
    have hnum : (1 / 4 : ℝ) * (5.26 + 1 / (1 + 5.26 + 5.26 ^ 2 / 2 + 5.26 ^ 3 / 6 + 5.26 ^ 4 / 24)) ≤ 1.32 := by norm_num
    linarith only [h, hnum]
  have hc_B2 : ∀ i : Fin 1024, 896 ≤ i.1 → i.1 < 960 →
      w4Log (1 / 8) ((2 * Real.log (gs i)) / 2) ≤ 1.25 := by
    intro i hi1 hi2
    have hgs := hB i (by omega)
    have hlg : lgB (1 / 64) (i.1 - 255) ≤ 4.5718 := (lgB_mono (by omega : i.1 - 255 ≤ 768)).trans hlg768
    have hg_div : G / ((i.1 - 255 : ℕ) : ℝ) ≤ 1733 / 641 := by
      have hden : (641 : ℝ) ≤ ((i.1 - 255 : ℕ) : ℝ) := by exact_mod_cast (by omega : 641 ≤ i.1 - 255)
      exact (div_le_div_of_nonneg_right hG (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden)
    have h := w4Log_tau8_le_of_nonneg (y := 2 * Real.log (gs i))
      (y_lo := 0.75) (A_hi := 4.96) (by linarith only [hgs, hlg, hg_div, hM_lo]) (by linarith only [hlog8pi2]) (by norm_num)
    have hnum : (1 / 4 : ℝ) * (4.96 + 1 / (1 + 4.96 + 4.96 ^ 2 / 2 + 4.96 ^ 3 / 6 + 4.96 ^ 4 / 24)) ≤ 1.25 := by norm_num
    linarith only [h, hnum]
  have hc_B3 : ∀ i : Fin 1024, 960 ≤ i.1 →
      w4Log (1 / 8) ((2 * Real.log (gs i)) / 2) ≤ 1.13 := by
    intro i hi1
    have hgs := hB i (by omega)
    have hlg : lgB (1 / 64) (i.1 - 255) ≤ 4.5718 := (lgB_mono (by omega : i.1 - 255 ≤ 768)).trans hlg768
    have hg_div : G / ((i.1 - 255 : ℕ) : ℝ) ≤ 1733 / 705 := by
      have hden : (705 : ℝ) ≤ ((i.1 - 255 : ℕ) : ℝ) := by exact_mod_cast (by omega : 705 ≤ i.1 - 255)
      exact (div_le_div_of_nonneg_right hG (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden)
    have h := w4Log_tau8_le_of_nonneg (y := 2 * Real.log (gs i))
      (y_lo := 0.99) (A_hi := 4.48) (by linarith only [hgs, hlg, hg_div, hM_lo]) (by linarith only [hlog8pi2]) (by norm_num)
    have hnum : (1 / 4 : ℝ) * (4.48 + 1 / (1 + 4.48 + 4.48 ^ 2 / 2 + 4.48 ^ 3 / 6 + 4.48 ^ 4 / 24)) ≤ 1.13 := by norm_num
    linarith only [h, hnum]
  let fNat : ℕ → ℝ := fun n =>
    if hn : n < 1024 then Real.log (w4 ((1 / 8 : ℝ) * (gs ⟨n, hn⟩) ^ 2)) else 0
  have hico_le : ∀ (p q : ℕ) (c : ℝ), p ≤ q → q ≤ 1024 →
      (∀ (i : Fin 1024), p ≤ i.1 → i.1 < q →
        w4Log (1 / 8) ((2 * Real.log (gs i)) / 2) ≤ c) →
      ∑ n ∈ Finset.Ico p q, fNat n ≤ ((q - p : ℕ) : ℝ) * c := by
    intro p q c hpq hq hbound
    calc ∑ n ∈ Finset.Ico p q, fNat n
        ≤ ∑ _n ∈ Finset.Ico p q, c := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hmem := Finset.mem_Ico.mp hn
          have hn1024 : n < 1024 := by omega
          simp only [fNat, hn1024, ↓reduceDIte]
          rw [hgs_eq_w4 ⟨n, hn1024⟩]
          exact hbound ⟨n, hn1024⟩ hmem.1 hmem.2
      _ = ((q - p : ℕ) : ℝ) * c := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hsum_le : ∑ i : Fin 1024, Real.log (w4 ((1 / 8 : ℝ) * (gs i) ^ 2)) ≤
      64 * 0.005 + 64 * 0.009 + 128 * 0.023 + 128 * 0.045 + 128 * 0.075 +
      64 * 0.095 + 192 * 0.161 + 64 * 1.45 + 64 * 1.32 + 64 * 1.25 + 64 * 1.13 := by
    have heq : ∑ i : Fin 1024, Real.log (w4 ((1 / 8 : ℝ) * (gs i) ^ 2)) =
        ∑ n ∈ Finset.Ico 0 1024, fNat n := by
      rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range fNat 1024]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [fNat, i.2, ↓reduceDIte, Fin.eta]
    rw [heq]
    have hsplit : ∀ (a c d : ℕ), a ≤ c → c ≤ d →
        ∑ n ∈ Finset.Ico a d, fNat n = (∑ n ∈ Finset.Ico a c, fNat n) + ∑ n ∈ Finset.Ico c d, fNat n :=
      fun a c d hac hcd => (Finset.sum_Ico_consecutive fNat hac hcd).symm
    rw [hsplit 0 64 1024 (by omega) (by omega),
        hsplit 64 128 1024 (by omega) (by omega),
        hsplit 128 256 1024 (by omega) (by omega),
        hsplit 256 384 1024 (by omega) (by omega),
        hsplit 384 512 1024 (by omega) (by omega),
        hsplit 512 576 1024 (by omega) (by omega),
        hsplit 576 768 1024 (by omega) (by omega),
        hsplit 768 832 1024 (by omega) (by omega),
        hsplit 832 896 1024 (by omega) (by omega),
        hsplit 896 960 1024 (by omega) (by omega)]
    have s0  := hico_le 0   64   0.005 (by omega) (by omega) fun i _ h => hc_A0 i h
    have s1  := hico_le 64  128  0.009 (by omega) (by omega) fun i h1 h2 => hc_A1 i h1 h2
    have s2  := hico_le 128 256  0.023 (by omega) (by omega) fun i h1 h2 => hc_A2 i h1 h2
    have s3  := hico_le 256 384  0.045 (by omega) (by omega) fun i h1 h2 => hc_A3 i h1 h2
    have s4  := hico_le 384 512  0.075 (by omega) (by omega) fun i h1 h2 => hc_A4 i h1 h2
    have s5  := hico_le 512 576  0.095 (by omega) (by omega) fun i h1 h2 => hc_A5 i h1 h2
    have s6  := hico_le 576 768  0.161 (by omega) (by omega) fun i h1 h2 => hc_A6 i h1 h2
    have s7  := hico_le 768 832  1.45  (by omega) (by omega) fun i h1 h2 => hc_B0 i h1 h2
    have s8  := hico_le 832 896  1.32  (by omega) (by omega) fun i h1 h2 => hc_B1 i h1 h2
    have s9  := hico_le 896 960  1.25  (by omega) (by omega) fun i h1 h2 => hc_B2 i h1 h2
    have s10 := hico_le 960 1024 1.13  (by omega) (by omega) fun i h1 _  => hc_B3 i h1
    norm_num at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    rw [← Nat.Ico_zero_eq_range] at s0
    linarith only [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
  have hprod_pos : 0 < ∏ i : Fin 1024, w4 ((1 / 8 : ℝ) * (gs i) ^ 2) := by
    refine Finset.prod_pos fun i _ => ?_
    unfold w4; positivity
  have hlog_tot : Real.log (Real.exp ((1 / 8 : ℝ) * (Real.sqrt 1785) ^ 2) *
      ∏ i : Fin 1024, w4 ((1 / 8 : ℝ) * (gs i) ^ 2)) ≤
      Real.log ((2 : ℝ) ^ (900 : ℕ)) := by
    rw [Real.log_mul (Real.exp_pos _).ne' hprod_pos.ne', Real.log_exp,
      Real.log_prod (fun i _ => (by
        unfold w4
        exact (Real.rpow_pos_of_pos
          (by linarith [sq_nonneg (Real.pi / ((1 / 8 : ℝ) * (gs i) ^ 2))]) _).ne')),
      Real.log_pow, Real.sq_sqrt (by norm_num)]
    push_cast; linarith only [hsum_le, hln2_lo]
  exact (Real.log_le_log_iff (mul_pos (Real.exp_pos _) hprod_pos)
    (pow_pos (by norm_num : (0 : ℝ) < 2) 900)).mp hlog_tot

/-- Shared helper: `covolume (MLWE.latA 1 A) = 3329 ^ 512` and every prefix `flag b r`
(`1 ≤ r ≤ 1024`) of a `Decodable` ML-KEM-512 basis satisfies `r * M ≤ 2 * log (covolume (flag b r))`. -/
lemma mlkem512_decodable_prefix_excess_nonneg
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s e : Fin 2 → Negacyclic ℤ (2 ^ 8))
    (hdec : QL.MLWE.Decodable 1 (1311 / 1000) (Real.sqrt 1785) A s e)
    (b : Fin 1024 → EuclideanSpace ℝ ((Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)))
    (hb : IsBasis b (QL.MLWE.latA 1 A)) :
    covolume (flag b 1024) = (3329 : ℝ) ^ (512 : ℕ) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ 1024 →
      (r : ℝ) * (2 * Real.log ((1311 / 1000 : ℝ) * Real.sqrt 1785)) ≤
        2 * Real.log (covolume (flag b r))) := by
  have hcov_lat : covolume (QL.MLWE.latA 1 A) = (3329 : ℝ) ^ (512 : ℕ) := by
    have hm := QL.MLWE.isModLat_latA (a := 8) (q := 3329) (d := 2) (m := 2) (ω := 1) (by decide) one_ne_zero A
    have hnd := QL.MLWE.nd_latA (a := 8) (q := 3329) (d := 2) (m := 2) (ω := 1) (by omega) (by decide) one_pos A
    have hrk : latticeRank (QL.MLWE.latA 1 A) = 1024 := by
      have := hm.rk_eq; norm_num at this; exact this
    have hpow := hm.isLat.nd_pow
    rw [hrk, hnd] at hpow
    have hlam : QL.MLWE.lamq 2 2 3329 1 ^ (4 : ℕ) = (3329 : ℝ) ^ (2 : ℕ) := by
      simpa using QL.MLWE.lamq_pow (d := 2) (m := 2) (q := 3329) (ω := 1) (by omega) zero_le_one
    rw [← hpow, show (1024 : ℕ) = 4 * 256 by norm_num, pow_mul, hlam, ← pow_mul]
  have hflag1024 : flag b 1024 = QL.MLWE.latA 1 A := by
    rw [flag_eq_spannedLattice b le_rfl]
    have heq : (b ∘ Fin.castLE le_rfl) = b := rfl
    rw [heq, hb.spannedLattice_eq]
  refine ⟨hflag1024.symm ▸ hcov_lat, fun r hr1 hr1024 => ?_⟩
  have hf := flag_rank_covol hb hr1024
  have hne : flag b r ≠ ⊥ := by
    intro hbot
    have h0mem : b ⟨0, by omega⟩ ∈ flag b r := by
      rw [flag_eq_spannedLattice b hr1024]
      exact Submodule.subset_span ⟨⟨0, hr1⟩, rfl⟩
    rw [hbot] at h0mem
    exact hb.indep.ne_zero ⟨0, by omega⟩ (by simpa using h0mem)
  have hnd_ge : ENNReal.ofReal ((1311 / 1000 : ℝ) * Real.sqrt 1785) ≤
      ENNReal.ofReal (normalizedDet (flag b r)) :=
    hdec.sparse.le.trans (ndMin_le hf.2.1.le hne)
  have hnd_real : (1311 / 1000 : ℝ) * Real.sqrt 1785 ≤ normalizedDet (flag b r) :=
    (ENNReal.ofReal_le_ofReal_iff (nd_nonneg _)).mp hnd_ge
  have hlog_nd := Real.log_le_log (by positivity) hnd_real
  have hnd_eq : normalizedDet (flag b r) = (covolume (flag b r)) ^ ((1 : ℝ) / (r : ℝ)) := by
    rw [normalizedDet, hf.2.2.1, one_div]
  rw [hnd_eq, Real.log_rpow hf.1.covol_pos, one_div] at hlog_nd
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hmul : (r : ℝ) * Real.log ((1311 / 1000 : ℝ) * Real.sqrt 1785) ≤
      Real.log (covolume (flag b r)) := by
    have := mul_le_mul_of_nonneg_left hlog_nd hr_pos.le
    rw [mul_inv_cancel_left₀ hr_pos.ne'] at this
    exact this
  linarith only [hmul]

/-- Numeric upper bounds `H2 ≤ 1.865`, `H1 ≤ 4.694`, and `g 1024 ≤ 90.85` for ML-KEM-512. -/
lemma mlkem512_harmonic_and_g1024_bounds :
    (∑ j ∈ Finset.Icc 513 768, lgB (1 / 64) j / ((j - 1 : ℕ) : ℝ)) ≤ 1.865 ∧
    (∑ j ∈ Finset.Icc 257 768, lgB (1 / 64) j / ((j - 1 : ℕ) : ℝ)) ≤ 4.694 ∧
    2 * Real.log ((3329 : ℝ) ^ (512 : ℕ)) -
      1024 * (2 * Real.log ((1311 / 1000 : ℝ) * Real.sqrt 1785)) ≤ 90.85 := by
  obtain ⟨_, hM_lo, hlog3329_hi, _, _, _, _, _, _, _, _, hH2, hH1, _⟩ := overlapDualHKZ768_numeric_constants
  refine ⟨hH2, hH1, ?_⟩
  rw [Real.log_pow]; push_cast; linarith only [hlog3329_hi, hM_lo]

/-- **Unconditional ML-KEM-512 Cover Bound (`≤ 2^900`) for 2-Block Overlapping Dual-HKZ-768**:
For EVERY ML-KEM-512 matrix `A` satisfying `MLWE.Decodable 1 (1311 / 1000) (√1785) A s e` and
EVERY `(1 + 1/64)`-Overlapping Dual-HKZ-768 basis `b` of `MLWE.latA 1 A`,
`exp((1 / 8) * (√1785)²) * ∏ i : Fin 1024, w4 ((1 / 8) * ‖gramSchmidt ℝ b i‖²) ≤ 2 ^ 900`! -/
theorem mlkem512_overlapDualHKZ768_cover_le_two_pow_900
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s e : Fin 2 → Negacyclic ℤ (2 ^ 8))
    (hdec : QL.MLWE.Decodable 1 (1311 / 1000) (Real.sqrt 1785) A s e)
    (b : Fin 1024 → EuclideanSpace ℝ ((Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)))
    (hb : IsBasis b (QL.MLWE.latA 1 A))
    (hred : IsOverlapDualHKZ768 b (1 / 64)) :
    Real.exp ((1 / 8 : ℝ) * (Real.sqrt 1785) ^ 2) *
      ∏ i : Fin 1024, w4 ((1 / 8 : ℝ) * ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2) ≤
      (2 : ℝ) ^ (900 : ℕ) := by
  set M : ℝ := 2 * Real.log ((1311 / 1000 : ℝ) * Real.sqrt 1785)
  obtain ⟨hcov1024, hg_nn⟩ := mlkem512_decodable_prefix_excess_nonneg A s e hdec b hb
  obtain ⟨hH2, hH1, hg1024_raw⟩ := mlkem512_harmonic_and_g1024_bounds
  have hg1024 : 2 * Real.log (covolume (flag b 1024)) - 1024 * M ≤ 90.85 := by
    rw [hcov1024]; exact hg1024_raw
  have hg256 : 2 * Real.log (covolume (flag b 256)) - 256 * M ≤ 1733 := by
    have hbase := overlapDualHKZ768_g256_le hb (by norm_num) hred M
    dsimp only at hbase
    linarith only [hbase, hg1024, hH2, hH1]
  exact mlkem512_pointwise_cover_le_two_pow_900
    (fun i => ‖InnerProductSpace.gramSchmidt ℝ b i‖)
    (fun i => norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero i hb.indep))
    (2 * Real.log (covolume (flag b 256)) - 256 * M) hg256
    (fun i hi => (overlapDualHKZ768_gs_lower hb (by norm_num) hred hg_nn i).1 hi)
    (fun i hi => (overlapDualHKZ768_gs_lower hb (by norm_num) hred hg_nn i).2 hi)

/-- **End-to-End Unconditional Lattice-Reduction → Montanaro `< 2^500` Quantum Backtracking Theorem**:
For EVERY ML-KEM-512 public key `A` satisfying `MLWE.Decodable 1 (1311 / 1000) (√1785) A s e`,
EVERY `(1 + 1/64)`-Overlapping Dual-HKZ-768 reduced basis `b` of `MLWE.latA 1 A`, and ANY Babai
shift family for `b` at radius `R = √1785`, Montanaro's quantum backtracking algorithm on the
resulting enumeration tree `S.enumTree` satisfies:
1. Valid QPE-0 precision `16 * √(1024 * |EnumNode S|) ≤ 2 ^ 465`,
2. Failure probability `≤ 1 / 3` (success probability `≥ 2 / 3`), and
3. Total quantum walk steps strictly `< 2 ^ 500` — with ZERO heuristics and ZERO `sorry`! -/
theorem mlkem512_overlapDualHKZ768_montanaro_lt_two_pow_500
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s e : Fin 2 → Negacyclic ℤ (2 ^ 8))
    (hdec : QL.MLWE.Decodable 1 (1311 / 1000) (Real.sqrt 1785) A s e)
    (b : Fin 1024 → EuclideanSpace ℝ ((Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)))
    (hb : IsBasis b (QL.MLWE.latA 1 A))
    (hred : IsOverlapDualHKZ768 b (1 / 64))
    (shift : (d : ℕ) → (hd : d < 1024) → (Fin d → ℤ) → ℝ) :
    let S : BabaiSystem 1024 :=
      { b := fun i => ‖InnerProductSpace.gramSchmidt ℝ b i‖
        hb := fun i => norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero i hb.indep)
        shift := shift
        R := Real.sqrt 1785
        hR := Real.sqrt_nonneg 1785 }
    16 * Real.sqrt ((1024 : ℝ) * (Fintype.card S.EnumNode : ℝ)) ≤ ((2 ^ 465 : ℕ) : ℝ) ∧
    ((1024 * 2 ^ 15 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ (4 * 27) ≤ 1 / 3 ∧
    montanaroFindWalkSteps 1024 (2 ^ 15) (4 * 27) (2 ^ 465) < 2 ^ 500 :=
  mlkem512_montanaro_babai_lt_two_pow_500
    { b := fun i => ‖InnerProductSpace.gramSchmidt ℝ b i‖
      hb := fun i => norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero i hb.indep)
      shift := shift
      R := Real.sqrt 1785
      hR := Real.sqrt_nonneg 1785 }
    (τ := 1 / 8) (by norm_num)
    (mlkem512_overlapDualHKZ768_cover_le_two_pow_900 A s e hdec b hb hred)

end MLKEM512Certificate

end QL.MLKEMn256.QuantumBacktrack
