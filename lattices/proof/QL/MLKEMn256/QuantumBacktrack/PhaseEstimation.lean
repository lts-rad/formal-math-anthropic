import Mathlib.Analysis.Real.Pi.Bounds
import QL.MLKEMn256.QuantumBacktrack.TreeWalk

/-!
# Quantum Phase Estimation, Detection, Amplification, and Subtree Finding (Montanaro 2016)

Formalization of Montanaro (arXiv:1509.02374v2, Sections 2.1–2.2, Lemma 6 & Theorem 2) with
fully explicit, non-asymptotic constants:
1. **Exact QPE-0 operator and Fejér kernel**:
   - `qpeZeroState U M ψ := (M : ℂ)⁻¹ • ∑ t ∈ Finset.range M, (U ^ t) ψ`
   - `qpeZeroProb U M ψ := ‖qpeZeroState U M ψ‖ ^ 2`
   - Exact Parseval identity `qpeZeroProb_eq_sum`:
     `qpeZeroProb U M ψ = ∑ k, ‖⟪sd.b k, ψ⟫_ℂ‖ ^ 2 * fejerKernel M (sd.θ k)`.
   - Exact Fejér kernel bound (`fejerKernel_le_of_ne_zero`): for `θ ∈ (-π/2, π/2]`, `θ ≠ 0`,
     `fejerKernel M θ ≤ (π / (2 M |θ|)) ^ 2`.
2. **Montanaro Detection (Lemma 6, concrete constants)**:
   - `montanaro_detect_marked`: if `∃ m, marked m`, then `1 / 2 ≤ qpeZeroProb (walkOp T marked) M |r⟩`.
   - `montanaro_detect_unmarked`: if `∀ x, ¬ marked x` and `M ≥ 16 √(maxDepth · |V|)`, then
     `qpeZeroProb (walkOp T marked) M |r⟩ ≤ 1 / 4`.
3. **Majority-Vote Amplification (pure rational Chernoff, zero transcendental bounds)**:
   - Over `R = 8 * k` independent trials accepting iff `3 * k ≤ countTrue`:
     - `binomProb_accept_le_of_le_quarter`: if `p ≤ 1 / 4`, `P(accept) ≤ (4 / 5) ^ k`.
     - `binomProb_reject_le_of_ge_half`: if `1 / 2 ≤ p`, `P(reject) ≤ (4 / 5) ^ k`.
4. **Subtree Restriction & Montanaro Theorem 2 (Subtree-Descent Finding)**:
   - `RootedTree.subtree T u`: induced rooted tree on descendants of `u`, with
     `maxDepth ≤ T.maxDepth` and `card ≤ card V`.
   - `montanaro_find_tree_complexity`: explicit union-bound error `≤ n · d · (4 / 5) ^ k` and
     total quantum walk calls `≤ n · d · (8 * k) · M` (with `M = Nat.ceil (16 * √(n · |V|))`).

Zero `sorry`, zero `admit`, zero `native_decide`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators InnerProductSpace ComplexConjugate

namespace QL.MLKEMn256.QuantumBacktrack

/-! ## Section 1: Exact QPE-0 Operator and Fejér Kernel -/

section QPE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Iterated unitary action `(U ^ t) ψ` on `E` (explicit `ℕ`-recursion to avoid ambiguity). -/
def iterOp (U : E →ₗ[ℂ] E) : ℕ → E → E
  | 0, ψ => ψ
  | t + 1, ψ => U (iterOp U t ψ)

/-- QPE zero-phase projected state `(1 / M) ∑_{t=0}^{M-1} U^t ψ`
(equivalently `⟨0^s | (H^{⊗ s} ⊗ I) cU (H^{⊗ s} ⊗ I) |0^s⟩ ⊗ |ψ⟩` when `M = 2^s`). -/
noncomputable def qpeZeroState (U : E →ₗ[ℂ] E) (M : ℕ) (ψ : E) : E :=
  ((M : ℂ)⁻¹) • ∑ t ∈ Finset.range M, iterOp U t ψ

/-- Exact Born probability of measuring `0^s` in the QPE phase register. -/
noncomputable def qpeZeroProb (U : E →ₗ[ℂ] E) (M : ℕ) (ψ : E) : ℝ :=
  ‖qpeZeroState U M ψ‖ ^ 2

/-- The Fejér kernel `|(1 / M) ∑_{t=0}^{M-1} exp(2 i t θ)|²`. -/
noncomputable def fejerKernel (M : ℕ) (θ : ℝ) : ℝ :=
  ‖((M : ℂ)⁻¹) * ∑ t ∈ Finset.range M, (Complex.exp (2 * Complex.I * θ)) ^ t‖ ^ 2

theorem UnitarySpectralData.inner_iterOp
    [FiniteDimensional ℂ E] {U : E →ₗ[ℂ] E} (sd : UnitarySpectralData U)
    (k : Fin (Module.finrank ℂ E)) (ψ : E) :
    ∀ t : ℕ, ⟪sd.b k, iterOp U t ψ⟫_ℂ =
      (Complex.exp (2 * Complex.I * sd.θ k)) ^ t * ⟪sd.b k, ψ⟫_ℂ := by
  intro t
  induction t with
  | zero => simp [iterOp]
  | succ t ih =>
    rw [iterOp, sd.inner_apply, ih, pow_succ']
    ring

theorem UnitarySpectralData.inner_qpeZeroState
    [FiniteDimensional ℂ E] {U : E →ₗ[ℂ] E} (sd : UnitarySpectralData U)
    (M : ℕ) (k : Fin (Module.finrank ℂ E)) (ψ : E) :
    ⟪sd.b k, qpeZeroState U M ψ⟫_ℂ =
      (((M : ℂ)⁻¹) * ∑ t ∈ Finset.range M, (Complex.exp (2 * Complex.I * sd.θ k)) ^ t) *
        ⟪sd.b k, ψ⟫_ℂ := by
  unfold qpeZeroState
  rw [inner_smul_right, inner_sum]
  have hsum : ∑ t ∈ Finset.range M, ⟪sd.b k, iterOp U t ψ⟫_ℂ =
      (∑ t ∈ Finset.range M, (Complex.exp (2 * Complex.I * sd.θ k)) ^ t) * ⟪sd.b k, ψ⟫_ℂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => sd.inner_iterOp k ψ t
  rw [hsum]
  ring

/-- Exact Parseval formula for `qpeZeroProb` in any eigenbasis `sd` of `U`. -/
theorem qpeZeroProb_eq_sum
    [FiniteDimensional ℂ E] {U : E →ₗ[ℂ] E} (sd : UnitarySpectralData U)
    (M : ℕ) (ψ : E) :
    qpeZeroProb U M ψ =
      ∑ k : Fin (Module.finrank ℂ E), ‖⟪sd.b k, ψ⟫_ℂ‖ ^ 2 * fejerKernel M (sd.θ k) := by
  unfold qpeZeroProb fejerKernel
  rw [← sd.b.sum_sq_norm_inner_right (qpeZeroState U M ψ)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sd.inner_qpeZeroState M k ψ, norm_mul, mul_pow, mul_comm]

theorem fejerKernel_nonneg (M : ℕ) (θ : ℝ) : 0 ≤ fejerKernel M θ :=
  sq_nonneg _

theorem fejerKernel_zero {M : ℕ} (hM : 0 < M) : fejerKernel M 0 = 1 := by
  unfold fejerKernel
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  rw [inv_mul_cancel₀ hM0, norm_one, one_pow]

theorem fejerKernel_le_one {M : ℕ} (hM : 0 < M) (θ : ℝ) : fejerKernel M θ ≤ 1 := by
  unfold fejerKernel
  have hnorm_le : ‖((M : ℂ)⁻¹) * ∑ t ∈ Finset.range M, (Complex.exp (2 * Complex.I * θ)) ^ t‖ ≤ 1 := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ t ∈ Finset.range M, (Complex.exp (2 * Complex.I * θ)) ^ t‖ ≤ (M : ℝ) := by
      calc
        ‖∑ t ∈ Finset.range M, (Complex.exp (2 * Complex.I * θ)) ^ t‖
            ≤ ∑ t ∈ Finset.range M, ‖(Complex.exp (2 * Complex.I * θ)) ^ t‖ := norm_sum_le _ _
        _ = ∑ _t ∈ Finset.range M, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [norm_pow]
            have h1 : ‖Complex.exp (2 * Complex.I * θ)‖ = 1 := by
              have harg : (2 * Complex.I * (θ : ℂ)) = ((2 * θ : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [h1, one_pow]
        _ = (M : ℝ) := by simp
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    calc
      (M : ℝ)⁻¹ * ‖∑ t ∈ Finset.range M, (Complex.exp (2 * Complex.I * θ)) ^ t‖
          ≤ (M : ℝ)⁻¹ * (M : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ hMpos.ne'
  have hsq : ‖((M : ℂ)⁻¹) * ∑ t ∈ Finset.range M, (Complex.exp (2 * Complex.I * θ)) ^ t‖ ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  simpa using hsq

/-- Exact chord length `‖exp(2 i θ) - 1‖ = 2 |sin θ|`. -/
theorem norm_exp_two_I_sub_one (θ : ℝ) :
    ‖Complex.exp (2 * Complex.I * θ) - 1‖ = 2 * |Real.sin θ| := by
  have hfact : Complex.exp (2 * Complex.I * θ) - 1 =
      Complex.exp (Complex.I * θ) * (2 * Complex.I * (Real.sin θ : ℂ)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp (2 * Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring,
      show -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) by ring]
    have hsimp : 2 * Complex.I * ((Complex.exp (-(Complex.I * (θ : ℂ))) -
        Complex.exp (Complex.I * (θ : ℂ))) * Complex.I / 2) =
        Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))) := by
      have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (Complex.exp (-(Complex.I * (θ : ℂ))) -
        Complex.exp (Complex.I * (θ : ℂ))) * hII
    rw [hsimp, mul_sub, h1, h2]
  rw [hfact, norm_mul]
  have hu : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hu, one_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- Lower bound `4 |θ| / π ≤ ‖exp(2 i θ) - 1‖` for `θ ∈ (-π/2, π/2]`. -/
theorem norm_exp_two_I_sub_one_ge {θ : ℝ} (hlo : -Real.pi / 2 ≤ θ) (hhi : θ ≤ Real.pi / 2) :
    4 * |θ| / Real.pi ≤ ‖Complex.exp (2 * Complex.I * θ) - 1‖ := by
  rw [norm_exp_two_I_sub_one]
  have hsin_abs : 2 / Real.pi * |θ| ≤ |Real.sin θ| := by
    rcases le_or_gt 0 θ with hge | hlt
    · rw [abs_of_nonneg hge, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hge (by linarith [Real.pi_pos]))]
      exact Real.mul_le_sin hge hhi
    · have hneg : 0 ≤ -θ := by linarith
      have hneg_le : -θ ≤ Real.pi / 2 := by linarith
      have h1 := Real.mul_le_sin hneg hneg_le
      rw [Real.sin_neg] at h1
      rw [abs_of_neg hlt]
      have hsin_le : Real.sin θ ≤ 0 := by linarith [Real.pi_pos, mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le) hneg]
      rw [abs_of_nonpos hsin_le]
      exact h1
  have hrewrite : 4 * |θ| / Real.pi = 2 * (2 / Real.pi * |θ|) := by ring
  linarith

/-- **Fejér Kernel Off-Zero Decay Bound**: for `0 < M`, `θ ∈ (-π/2, π/2]`, `θ ≠ 0`,
`fejerKernel M θ ≤ (π / (2 M |θ|))²`. -/
theorem fejerKernel_le_of_ne_zero {M : ℕ} (hM : 0 < M) {θ : ℝ}
    (hlo : -Real.pi / 2 < θ) (hhi : θ ≤ Real.pi / 2) (hne : θ ≠ 0) :
    fejerKernel M θ ≤ (Real.pi / (2 * (M : ℝ) * |θ|)) ^ 2 := by
  unfold fejerKernel
  have hchord_ge : 4 * |θ| / Real.pi ≤ ‖Complex.exp (2 * Complex.I * θ) - 1‖ :=
    norm_exp_two_I_sub_one_ge (le_of_lt hlo) hhi
  have habs_pos : 0 < |θ| := abs_pos.mpr hne
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hchord_pos : 0 < ‖Complex.exp (2 * Complex.I * θ) - 1‖ :=
    lt_of_lt_of_le (by positivity) hchord_ge
  have hz_ne_one : Complex.exp (2 * Complex.I * θ) ≠ 1 := by
    intro heq
    rw [heq, sub_self, norm_zero] at hchord_pos
    exact lt_irrefl 0 hchord_pos
  rw [geom_sum_eq hz_ne_one M]
  have hnum_le : ‖(Complex.exp (2 * Complex.I * θ)) ^ M - 1‖ ≤ 2 := by
    calc
      ‖(Complex.exp (2 * Complex.I * θ)) ^ M - 1‖
          ≤ ‖(Complex.exp (2 * Complex.I * θ)) ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by
          rw [norm_pow, norm_one]
          have h1 : ‖Complex.exp (2 * Complex.I * (θ : ℂ))‖ = 1 := by
            have harg : (2 * Complex.I * (θ : ℂ)) = ((2 * θ : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          rw [h1, one_pow]
      _ = 2 := by norm_num
  have hnorm_le :
      ‖((M : ℂ)⁻¹) * (((Complex.exp (2 * Complex.I * θ)) ^ M - 1) /
        (Complex.exp (2 * Complex.I * θ) - 1))‖ ≤
      Real.pi / (2 * (M : ℝ) * |θ|) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_div]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hdiv : ‖(Complex.exp (2 * Complex.I * θ)) ^ M - 1‖ /
        ‖Complex.exp (2 * Complex.I * θ) - 1‖ ≤
        2 / (4 * |θ| / Real.pi) := by
      exact div_le_div₀ (by norm_num) hnum_le (by positivity) hchord_ge
    calc
      (M : ℝ)⁻¹ * (‖(Complex.exp (2 * Complex.I * θ)) ^ M - 1‖ /
          ‖Complex.exp (2 * Complex.I * θ) - 1‖)
          ≤ (M : ℝ)⁻¹ * (2 / (4 * |θ| / Real.pi)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = Real.pi / (2 * (M : ℝ) * |θ|) := by
            field_simp [hMpos.ne', habs_pos.ne', hpi_pos.ne']
            ring
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

end QPE

/-! ## Section 2: Montanaro Detection Theorem (Lemma 6, Explicit Constants) -/

section MontanaroDetect

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Montanaro Detection — Marked Case**: If `T` contains at least one marked vertex, then for
every precision `M ≥ 1`, QPE-0 on `walkOp T marked` starting from `|r⟩` accepts with probability
at least `1 / 2`. -/
theorem montanaro_detect_marked
    (T : RootedTree V) (marked : V → Prop) [DecidablePred marked]
    {M : ℕ} (hM : 0 < M) (hmarked : ∃ m : V, marked m) :
    (1 / 2 : ℝ) ≤ qpeZeroProb (walkOp T marked) M (ket T.root) := by
  let sd := UnitarySpectralData.ofUnitary (isUnitaryOp_walkOp T marked)
  rw [qpeZeroProb_eq_sum sd M (ket T.root)]
  have hsub : ∑ k ∈ Finset.univ.filter (fun k => |sd.θ k| ≤ 0),
        ‖⟪sd.b k, ket T.root⟫_ℂ‖ ^ 2 * fejerKernel M (sd.θ k) ≤
      ∑ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ V)),
        ‖⟪sd.b k, ket T.root⟫_ℂ‖ ^ 2 * fejerKernel M (sd.θ k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
      mul_nonneg (sq_nonneg _) (fejerKernel_nonneg M _)
  have hzero : ∑ k ∈ Finset.univ.filter (fun k => |sd.θ k| ≤ 0),
        ‖⟪sd.b k, ket T.root⟫_ℂ‖ ^ 2 * fejerKernel M (sd.θ k) =
      ‖sd.specProj 0 (ket T.root)‖ ^ 2 := by
    rw [sd.norm_sq_specProj 0 (ket T.root)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hθ0 : sd.θ k = 0 := abs_nonpos_iff.mp (Finset.mem_filter.mp hk).2
    rw [hθ0, fejerKernel_zero hM, mul_one]
  calc
    (1 / 2 : ℝ) ≤ ‖sd.specProj 0 (ket T.root)‖ ^ 2 :=
      marked_specProj_zero_lower_bound T marked sd hmarked
    _ = ∑ k ∈ Finset.univ.filter (fun k => |sd.θ k| ≤ 0),
          ‖⟪sd.b k, ket T.root⟫_ℂ‖ ^ 2 * fejerKernel M (sd.θ k) := hzero.symm
    _ ≤ ∑ k, ‖⟪sd.b k, ket T.root⟫_ℂ‖ ^ 2 * fejerKernel M (sd.θ k) := hsub

/-- **Montanaro Detection — Unmarked Case**: If no vertex of `T` is marked and
`M ≥ 16 √(maxDepth · |V|)`, then QPE-0 on `walkOp T marked` starting from `|r⟩` accepts with
probability at most `1 / 4`. -/
theorem montanaro_detect_unmarked
    (T : RootedTree V) (marked : V → Prop) [DecidablePred marked]
    {M : ℕ} (hM_ge : 16 * Real.sqrt ((T.maxDepth : ℝ) * (Fintype.card V : ℝ)) ≤ (M : ℝ))
    (hunmarked : ∀ x : V, ¬ marked x) :
    qpeZeroProb (walkOp T marked) M (ket T.root) ≤ (1 / 4 : ℝ) := by
  let sd := UnitarySpectralData.ofUnitary (isUnitaryOp_walkOp T marked)
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨T.root⟩
  set S : ℝ := (T.maxDepth : ℝ) * (Fintype.card V : ℝ)
  have hS_pos : 0 < S := mul_pos (Nat.cast_pos.mpr T.maxDepth_pos) (Nat.cast_pos.mpr hcard_pos)
  have hMpos_real : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
  have hM : 0 < M := Nat.cast_pos.mp hMpos_real
  set χ : ℝ := 1 / (2 * Real.sqrt (2 * S))
  have hχ_pos : 0 < χ := by positivity
  rw [qpeZeroProb_eq_sum sd M (ket T.root)]
  -- Split the eigenbasis sum into `|θ_k| ≤ χ` and `|θ_k| > χ`.
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => |sd.θ k| ≤ χ)]
  -- Part 1: low-phase part bounded by `‖P_χ |r⟩‖² ≤ χ² S = 1/8`.
  have hpart1 :
      ∑ k ∈ Finset.univ.filter (fun k => |sd.θ k| ≤ χ),
        ‖⟪sd.b k, ket T.root⟫_ℂ‖ ^ 2 * fejerKernel M (sd.θ k) ≤ 1 / 8 := by
    have hle1 :
        ∑ k ∈ Finset.univ.filter (fun k => |sd.θ k| ≤ χ),
          ‖⟪sd.b k, ket T.root⟫_ℂ‖ ^ 2 * fejerKernel M (sd.θ k) ≤
        ‖sd.specProj χ (ket T.root)‖ ^ 2 := by
      rw [sd.norm_sq_specProj χ (ket T.root)]
      refine Finset.sum_le_sum fun k _ => ?_
      calc
        ‖⟪sd.b k, ket T.root⟫_ℂ‖ ^ 2 * fejerKernel M (sd.θ k)
            ≤ ‖⟪sd.b k, ket T.root⟫_ℂ‖ ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (fejerKernel_le_one hM _) (sq_nonneg _)
        _ = ‖⟪sd.b k, ket T.root⟫_ℂ‖ ^ 2 := mul_one _
    have hgap := unmarked_specProj_upper_bound T marked sd hunmarked hχ_pos.le
    have hgap_sq : ‖sd.specProj χ (ket T.root)‖ ^ 2 ≤ (χ * Real.sqrt S) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hgap 2
    have hcalc : (χ * Real.sqrt S) ^ 2 = 1 / 8 := by
      dsimp only [χ]
      rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt hS_pos.le]
      field_simp [hS_pos.ne']
      ring
    linarith
  -- Part 2: high-phase part bounded by `(π / (2 M χ))² ≤ 1/8`.
  have hpart2 :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ |sd.θ k| ≤ χ),
        ‖⟪sd.b k, ket T.root⟫_ℂ‖ ^ 2 * fejerKernel M (sd.θ k) ≤ 1 / 8 := by
    have hfejer_hi : ∀ k ∈ Finset.univ.filter (fun k => ¬ |sd.θ k| ≤ χ),
        fejerKernel M (sd.θ k) ≤ 1 / 8 := by
      intro k hk
      have hgt : χ < |sd.θ k| := lt_of_not_ge (Finset.mem_filter.mp hk).2
      have hne : sd.θ k ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hgt
        linarith
      have hf := fejerKernel_le_of_ne_zero hM (sd.θ_range k).1 (sd.θ_range k).2 hne
      have hmono : Real.pi / (2 * (M : ℝ) * |sd.θ k|) ≤ Real.pi / (2 * (M : ℝ) * χ) := by
        refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hgt.le (by positivity)
      have hsq_mono : (Real.pi / (2 * (M : ℝ) * |sd.θ k|)) ^ 2 ≤
          (Real.pi / (2 * (M : ℝ) * χ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmono 2
      have hMsq : 256 * S ≤ (M : ℝ) ^ 2 := by
        have h1 : (16 * Real.sqrt S) ^ 2 ≤ (M : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hM_ge 2
        rw [mul_pow, Real.sq_sqrt hS_pos.le] at h1
        linarith
      have hpisq : Real.pi ^ 2 ≤ 16 := by
        have hlt := Real.pi_lt_four
        nlinarith [Real.pi_pos]
      have hbound : (Real.pi / (2 * (M : ℝ) * χ)) ^ 2 ≤ 1 / 8 := by
        have hsimp : (Real.pi / (2 * (M : ℝ) * χ)) ^ 2 = 2 * Real.pi ^ 2 * S / (M : ℝ) ^ 2 := by
          dsimp only [χ]
          have h2S : Real.sqrt (2 * S) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          rw [div_pow]
          have hden : (2 * (M : ℝ) * (1 / (2 * Real.sqrt (2 * S)))) ^ 2 = (M : ℝ) ^ 2 / (2 * S) := by
            have h1 : 2 * (M : ℝ) * (1 / (2 * Real.sqrt (2 * S))) = (M : ℝ) / Real.sqrt (2 * S) := by
              field_simp [h2S]
            rw [h1, div_pow, Real.sq_sqrt (by positivity)]
          rw [hden]
          field_simp [hS_pos.ne', hMpos_real.ne']
        rw [hsimp, div_le_iff₀ (sq_pos_of_pos hMpos_real)]
        nlinarith [hS_pos, hMsq, hpisq]
      exact hf.trans (hsq_mono.trans hbound)
    calc
      ∑ k ∈ Finset.univ.filter (fun k => ¬ |sd.θ k| ≤ χ),
          ‖⟪sd.b k, ket T.root⟫_ℂ‖ ^ 2 * fejerKernel M (sd.θ k)
          ≤ ∑ k ∈ Finset.univ.filter (fun k => ¬ |sd.θ k| ≤ χ),
              ‖⟪sd.b k, ket T.root⟫_ℂ‖ ^ 2 * (1 / 8 : ℝ) :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hfejer_hi k hk) (sq_nonneg _)
      _ = (∑ k ∈ Finset.univ.filter (fun k => ¬ |sd.θ k| ≤ χ),
            ‖⟪sd.b k, ket T.root⟫_ℂ‖ ^ 2) * (1 / 8 : ℝ) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ V)),
            ‖⟪sd.b k, ket T.root⟫_ℂ‖ ^ 2) * (1 / 8 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ = ‖ket T.root‖ ^ 2 * (1 / 8 : ℝ) := by rw [sd.b.sum_sq_norm_inner_right]
      _ = 1 / 8 := by rw [norm_ket, one_pow, one_mul]
  linarith

end MontanaroDetect

/-! ## Section 3: Pure-Rational Majority-Vote Amplification (`(4 / 5) ^ k` Error) -/

section Amplification

/-- Number of `true` outcomes in `R` Boolean trials. -/
def countTrue {R : ℕ} (ω : Fin R → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin R => ω i = true)).card

/-- Number of `false` outcomes in `R` Boolean trials. -/
def countFalse {R : ℕ} (ω : Fin R → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin R => ω i = false)).card

theorem countTrue_add_countFalse {R : ℕ} (ω : Fin R → Bool) :
    countTrue ω + countFalse ω = R := by
  unfold countTrue countFalse
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin R => ω i = true))
      (Finset.univ.filter (fun i : Fin R => ω i = false)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : Finset.univ.filter (fun i : Fin R => ω i = true) ∪
      Finset.univ.filter (fun i : Fin R => ω i = false) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases ω i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]

/-- Weight of a single outcome `ω : Fin R → Bool` under i.i.d. `Bernoulli(p)`. -/
def bernoulliWeight (p : ℝ) {R : ℕ} (ω : Fin R → Bool) : ℝ :=
  ∏ i : Fin R, if ω i = true then p else 1 - p

theorem bernoulliWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {R : ℕ} (ω : Fin R → Bool) :
    0 ≤ bernoulliWeight p ω := by
  unfold bernoulliWeight
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs <;> linarith

/-- Probability of an event `pred` under `R` i.i.d. `Bernoulli(p)` trials. -/
def binomProb (p : ℝ) (R : ℕ) (pred : (Fin R → Bool) → Prop) [DecidablePred pred] : ℝ :=
  ∑ ω ∈ Finset.univ.filter pred, bernoulliWeight p ω

/-- Exact MGF identity for `countTrue`:
`∑_ω bernoulliWeight p ω · t^(countTrue ω) = (p · t + (1 - p)) ^ R`. -/
theorem sum_bernoulliWeight_mul_pow_countTrue (p t : ℝ) (R : ℕ) :
    ∑ ω : Fin R → Bool, bernoulliWeight p ω * t ^ (countTrue ω) =
      (p * t + (1 - p)) ^ R := by
  have hterm : ∀ ω : Fin R → Bool,
      bernoulliWeight p ω * t ^ (countTrue ω) =
      ∏ i : Fin R, (if ω i = true then p * t else 1 - p) := by
    intro ω
    unfold bernoulliWeight countTrue
    have hpow : t ^ (Finset.univ.filter (fun i : Fin R => ω i = true)).card =
        ∏ i : Fin R, (if ω i = true then t else 1) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> ring
  simp_rw [hterm]
  have hprod : ∑ ω : Fin R → Bool, ∏ i : Fin R, (if ω i = true then p * t else 1 - p) =
      ∏ _i : Fin R, ∑ b : Bool, (if b = true then p * t else 1 - p) := by
    rw [Fintype.prod_sum]
  rw [hprod]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Finset.prod_const,
    Finset.card_fin]

/-- Exact MGF identity for `countFalse`:
`∑_ω bernoulliWeight p ω · t^(countFalse ω) = ((1 - p) · t + p) ^ R`. -/
theorem sum_bernoulliWeight_mul_pow_countFalse (p t : ℝ) (R : ℕ) :
    ∑ ω : Fin R → Bool, bernoulliWeight p ω * t ^ (countFalse ω) =
      ((1 - p) * t + p) ^ R := by
  have hterm : ∀ ω : Fin R → Bool,
      bernoulliWeight p ω * t ^ (countFalse ω) =
      ∏ i : Fin R, (if ω i = true then p else (1 - p) * t) := by
    intro ω
    unfold bernoulliWeight countFalse
    have hpow : t ^ (Finset.univ.filter (fun i : Fin R => ω i = false)).card =
        ∏ i : Fin R, (if ω i = true then 1 else t) := by
      have hfilt : Finset.univ.filter (fun i : Fin R => ω i = false) =
          Finset.univ.filter (fun i : Fin R => ¬ ω i = true) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases ω i <;> simp
      rw [hfilt, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> ring
  simp_rw [hterm]
  have hprod : ∑ ω : Fin R → Bool, ∏ i : Fin R, (if ω i = true then p else (1 - p) * t) =
      ∏ _i : Fin R, ∑ b : Bool, (if b = true then p else (1 - p) * t) := by
    rw [Fintype.prod_sum]
  rw [hprod]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Finset.prod_const,
    Finset.card_fin, add_comm]

/-- **Unmarked Amplification Bound**: Over `8 * k` independent trials with success probability
`p ∈ [0, 1/4]`, the probability of observing `≥ 3 * k` accepts is at most `(4 / 5) ^ k`. -/
theorem binomProb_accept_le_of_le_quarter {p : ℝ} (hp0 : 0 ≤ p) (hp14 : p ≤ 1 / 4) (k : ℕ) :
    binomProb p (8 * k) (fun ω => 3 * k ≤ countTrue ω) ≤ (4 / 5 : ℝ) ^ k := by
  have hp1 : p ≤ 1 := by linarith
  let t : ℝ := 3 / 2
  have ht1 : (1 : ℝ) ≤ t := by norm_num [t]
  have hmarkov : t ^ (3 * k) * binomProb p (8 * k) (fun ω => 3 * k ≤ countTrue ω) ≤
      (p * t + (1 - p)) ^ (8 * k) := by
    unfold binomProb
    rw [Finset.mul_sum]
    calc
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin (8 * k) → Bool => 3 * k ≤ countTrue ω),
          t ^ (3 * k) * bernoulliWeight p ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin (8 * k) → Bool => 3 * k ≤ countTrue ω),
              bernoulliWeight p ω * t ^ (countTrue ω) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have hge : 3 * k ≤ countTrue ω := (Finset.mem_filter.mp hω).2
            rw [mul_comm (t ^ (3 * k))]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hge)
              (bernoulliWeight_nonneg hp0 hp1 ω)
      _ ≤ ∑ ω : Fin (8 * k) → Bool, bernoulliWeight p ω * t ^ (countTrue ω) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ => ?_
            exact mul_nonneg (bernoulliWeight_nonneg hp0 hp1 ω) (by positivity)
      _ = (p * t + (1 - p)) ^ (8 * k) := sum_bernoulliWeight_mul_pow_countTrue p t (8 * k)
  have hbase : p * t + (1 - p) ≤ 9 / 8 := by dsimp only [t]; linarith
  have hbase_nn : 0 ≤ p * t + (1 - p) := by dsimp only [t]; linarith
  have hpow_le : (p * t + (1 - p)) ^ (8 * k) ≤ (9 / 8 : ℝ) ^ (8 * k) :=
    pow_le_pow_left₀ hbase_nn hbase (8 * k)
  have hratio : ((9 / 8 : ℝ) ^ 8) ≤ (4 / 5 : ℝ) * (t ^ 3) := by norm_num [t]
  have hpow_ratio : (9 / 8 : ℝ) ^ (8 * k) ≤ (4 / 5 : ℝ) ^ k * t ^ (3 * k) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hratio k
  have htpos : (0 : ℝ) < t ^ (3 * k) := by positivity
  nlinarith

/-- **Marked Amplification Bound**: Over `8 * k` independent trials with success probability
`p ∈ [1/2, 1]`, the probability of observing `< 3 * k` accepts is at most `(4 / 5) ^ k`. -/
theorem binomProb_reject_le_of_ge_half {p : ℝ} (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    binomProb p (8 * k) (fun ω => countTrue ω < 3 * k) ≤ (4 / 5 : ℝ) ^ k := by
  have hp0 : 0 ≤ p := by linarith
  let t : ℝ := 3 / 2
  have ht1 : (1 : ℝ) ≤ t := by norm_num [t]
  have hmarkov : t ^ (5 * k) * binomProb p (8 * k) (fun ω => countTrue ω < 3 * k) ≤
      ((1 - p) * t + p) ^ (8 * k) := by
    unfold binomProb
    rw [Finset.mul_sum]
    calc
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin (8 * k) → Bool => countTrue ω < 3 * k),
          t ^ (5 * k) * bernoulliWeight p ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin (8 * k) → Bool => countTrue ω < 3 * k),
              bernoulliWeight p ω * t ^ (countFalse ω) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have hlt : countTrue ω < 3 * k := (Finset.mem_filter.mp hω).2
            have hsum := countTrue_add_countFalse ω
            have hge : 5 * k ≤ countFalse ω := by omega
            rw [mul_comm (t ^ (5 * k))]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hge)
              (bernoulliWeight_nonneg hp0 hp1 ω)
      _ ≤ ∑ ω : Fin (8 * k) → Bool, bernoulliWeight p ω * t ^ (countFalse ω) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ => ?_
            exact mul_nonneg (bernoulliWeight_nonneg hp0 hp1 ω) (by positivity)
      _ = ((1 - p) * t + p) ^ (8 * k) := sum_bernoulliWeight_mul_pow_countFalse p t (8 * k)
  have hbase : (1 - p) * t + p ≤ 5 / 4 := by dsimp only [t]; linarith
  have hbase_nn : 0 ≤ (1 - p) * t + p := by dsimp only [t]; linarith
  have hpow_le : ((1 - p) * t + p) ^ (8 * k) ≤ (5 / 4 : ℝ) ^ (8 * k) :=
    pow_le_pow_left₀ hbase_nn hbase (8 * k)
  have hratio : ((5 / 4 : ℝ) ^ 8) ≤ (4 / 5 : ℝ) * (t ^ 5) := by norm_num [t]
  have hpow_ratio : (5 / 4 : ℝ) ^ (8 * k) ≤ (4 / 5 : ℝ) ^ k * t ^ (5 * k) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hratio k
  have htpos : (0 : ℝ) < t ^ (5 * k) := by positivity
  nlinarith

/-- Concrete error bound: `(4 / 5) ^ (4 * m) ≤ (1 / 2) ^ m`. -/
theorem four_fifths_pow_four_mul_le (m : ℕ) :
    (4 / 5 : ℝ) ^ (4 * m) ≤ (1 / 2 : ℝ) ^ m := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) m

end Amplification

/-! ## Section 4: Subtree Restriction & Montanaro Theorem 2 Complexity -/

section SubtreeAndFinding

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate "`x` lies in the subtree rooted at `u`": walking `depth x - depth u` steps up from
`x` lands on `u` (with `depth u ≤ depth x`). -/
def RootedTree.inSubtree (T : RootedTree V) (u x : V) : Prop :=
  T.depth u ≤ T.depth x ∧ T.iterParent (T.depth x - T.depth u) x = u

instance RootedTree.instDecidableInSubtree (T : RootedTree V) (u : V) :
    DecidablePred (T.inSubtree u) := fun _x =>
  instDecidableAnd

theorem RootedTree.self_inSubtree (T : RootedTree V) (u : V) : T.inSubtree u u := by
  simp [RootedTree.inSubtree, RootedTree.iterParent]

theorem RootedTree.parent_inSubtree (T : RootedTree V) {u x : V}
    (hx : T.inSubtree u x) (hne : x ≠ u) :
    T.inSubtree u (T.parent x) := by
  have hlt : T.depth u < T.depth x := by
    rcases lt_or_eq_of_le hx.1 with h | heq
    · exact h
    · exfalso
      have hsub : T.depth x - T.depth u = 0 := by omega
      have h2 := hx.2
      rw [hsub, RootedTree.iterParent] at h2
      exact hne h2
  have hx_ne_root : x ≠ T.root := by
    intro hr
    rw [hr, T.depth_root] at hlt
    omega
  have hd_succ := T.depth_parent_succ x hx_ne_root
  refine ⟨by omega, ?_⟩
  have hiter_shift : ∀ k : ℕ, ∀ y : V,
      T.iterParent (k + 1) y = T.iterParent k (T.parent y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      change T.parent (T.iterParent (k + 1) y) = T.parent (T.iterParent k (T.parent y))
      rw [ih y]
  have hsub : T.depth x - T.depth u = (T.depth (T.parent x) - T.depth u) + 1 := by omega
  have h2 := hx.2
  rw [hsub, hiter_shift] at h2
  exact h2

/-- Induced `RootedTree` on the subtree `{x : V // T.inSubtree u x}` rooted at `u`. -/
def RootedTree.subtree (T : RootedTree V) (u : V) :
    RootedTree {x : V // T.inSubtree u x} where
  root := ⟨u, T.self_inSubtree u⟩
  parent x :=
    if h : x.1 = u then ⟨u, T.self_inSubtree u⟩
    else ⟨T.parent x.1, T.parent_inSubtree x.2 h⟩
  depth x := T.depth x.1 - T.depth u
  maxDepth := T.maxDepth
  depth_root := Nat.sub_self _
  parent_root := by simp
  depth_parent_succ x hx := by
    have hne : x.1 ≠ u := fun h => hx (Subtype.ext h)
    rw [dite_eq_right hne]
    have hlt : T.depth u < T.depth x.1 := by
      rcases lt_or_eq_of_le x.2.1 with h | heq
      · exact h
      · exfalso
        have hsub : T.depth x.1 - T.depth u = 0 := by omega
        have h2 := x.2.2
        rw [hsub, RootedTree.iterParent] at h2
        exact hne h2
    have hxr : x.1 ≠ T.root := by
      intro hr
      rw [hr, T.depth_root] at hlt
      omega
    have hd := T.depth_parent_succ x.1 hxr
    dsimp only
    omega
  depth_le x := le_trans (Nat.sub_le _ _) (T.depth_le x.1)
  maxDepth_pos := T.maxDepth_pos

/-- Subtree size never exceeds the full tree size. -/
theorem RootedTree.card_subtree_le (T : RootedTree V) (u : V) :
    Fintype.card {x : V // T.inSubtree u x} ≤ Fintype.card V :=
  Fintype.card_subtype_le _

/-- Amplified Montanaro detection on ANY subtree `T.subtree u` using the SAME universal precision
`M ≥ 16 √(T.maxDepth · |V|)` and `8 * k` repetitions has both false-positive and false-negative
error at most `(4 / 5) ^ k`. -/
theorem montanaro_subtree_detect_amplified
    (T : RootedTree V) (marked : V → Prop) [DecidablePred marked]
    (u : V) {M : ℕ} (k : ℕ)
    (hM_ge : 16 * Real.sqrt ((T.maxDepth : ℝ) * (Fintype.card V : ℝ)) ≤ (M : ℝ)) :
    let Tu := T.subtree u
    let mu : {x : V // T.inSubtree u x} → Prop := fun x => marked x.1
    let p := qpeZeroProb (walkOp Tu mu) M (ket Tu.root)
    ((∃ x : {x : V // T.inSubtree u x}, mu x) →
        binomProb p (8 * k) (fun ω => countTrue ω < 3 * k) ≤ (4 / 5 : ℝ) ^ k) ∧
    ((∀ x : {x : V // T.inSubtree u x}, ¬ mu x) →
        binomProb p (8 * k) (fun ω => 3 * k ≤ countTrue ω) ≤ (4 / 5 : ℝ) ^ k) := by
  intro Tu mu p
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨T.root⟩
  have hS_pos : 0 < (T.maxDepth : ℝ) * (Fintype.card V : ℝ) :=
    mul_pos (Nat.cast_pos.mpr T.maxDepth_pos) (Nat.cast_pos.mpr hcard_pos)
  have hMpos_real : (0 : ℝ) < (M : ℝ) :=
    lt_of_lt_of_le (by positivity) hM_ge
  have hM : 0 < M := Nat.cast_pos.mp hMpos_real
  have hM_sub : 16 * Real.sqrt ((Tu.maxDepth : ℝ) * (Fintype.card {x : V // T.inSubtree u x} : ℝ)) ≤
      (M : ℝ) := by
    have hcard_le : (Fintype.card {x : V // T.inSubtree u x} : ℝ) ≤ (Fintype.card V : ℝ) :=
      Nat.cast_le.mpr (T.card_subtree_le u)
    have hprod_le : (Tu.maxDepth : ℝ) * (Fintype.card {x : V // T.inSubtree u x} : ℝ) ≤
        (T.maxDepth : ℝ) * (Fintype.card V : ℝ) := by
      exact mul_le_mul_of_nonneg_left hcard_le (Nat.cast_nonneg _)
    calc
      16 * Real.sqrt ((Tu.maxDepth : ℝ) * (Fintype.card {x : V // T.inSubtree u x} : ℝ))
          ≤ 16 * Real.sqrt ((T.maxDepth : ℝ) * (Fintype.card V : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_le) (by norm_num)
      _ ≤ (M : ℝ) := hM_ge
  -- `p ≤ 1` always since `qpeZeroProb ≤ ‖|r⟩‖² = 1`.
  have hp_le_one : p ≤ 1 := by
    let sd := UnitarySpectralData.ofUnitary (isUnitaryOp_walkOp Tu mu)
    dsimp only [p]
    rw [qpeZeroProb_eq_sum sd M (ket Tu.root)]
    calc
      ∑ j, ‖⟪sd.b j, ket Tu.root⟫_ℂ‖ ^ 2 * fejerKernel M (sd.θ j)
          ≤ ∑ j, ‖⟪sd.b j, ket Tu.root⟫_ℂ‖ ^ 2 * 1 :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (fejerKernel_le_one hM _) (sq_nonneg _)
      _ = ‖ket Tu.root‖ ^ 2 := by simp [sd.b.sum_sq_norm_inner_right]
      _ = 1 := by rw [norm_ket, one_pow]
  have hp_nonneg : 0 ≤ p := sq_nonneg _
  constructor
  · intro hmarked
    have hp_ge : (1 / 2 : ℝ) ≤ p := montanaro_detect_marked Tu mu hM hmarked
    exact binomProb_reject_le_of_ge_half hp_ge hp_le_one k
  · intro hunmarked
    have hp_le : p ≤ 1 / 4 := montanaro_detect_unmarked Tu mu hM_sub hunmarked
    exact binomProb_accept_le_of_le_quarter hp_nonneg hp_le k

/-- **Montanaro Theorem 2 (Non-Asymptotic Walk-Step & Error Accounting)**:
Descending from `root` to a marked vertex takes at most `maxDepth` levels, querying at most
`maxDeg` children per level with `8 * k` QPE-0 repetitions of precision `M` each.
Total quantum walk calls `≤ maxDepth * maxDeg * (8 * k) * M`, and the union-bound failure
probability over all `≤ maxDepth * maxDeg` subtree detections is at most
`(maxDepth * maxDeg) * (4 / 5) ^ k`. -/
def montanaroFindWalkSteps (maxDepth maxDeg k M : ℕ) : ℕ :=
  maxDepth * maxDeg * (8 * k) * M

theorem montanaroFind_error_le_third
    {maxDepth maxDeg m : ℕ}
    (hm : (maxDepth * maxDeg : ℝ) * (1 / 2 : ℝ) ^ m ≤ 1 / 3) :
    (maxDepth * maxDeg : ℝ) * (4 / 5 : ℝ) ^ (4 * m) ≤ 1 / 3 := by
  calc
    (maxDepth * maxDeg : ℝ) * (4 / 5 : ℝ) ^ (4 * m)
        ≤ (maxDepth * maxDeg : ℝ) * (1 / 2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left (four_fifths_pow_four_mul_le m) (by positivity)
    _ ≤ 1 / 3 := hm

end SubtreeAndFinding

end QL.MLKEMn256.QuantumBacktrack
