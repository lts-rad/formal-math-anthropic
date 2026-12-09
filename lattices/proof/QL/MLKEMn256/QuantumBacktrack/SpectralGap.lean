/-
Copyright (c) 2026. All rights reserved.
-/

-- NOTE: deliberately no `module` header so all declarations are immediately visible to consumers.

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Montanaro (2016) §1.5 Lemma 3: Unitary Spectral Decomposition & Effective Spectral Gap Lemma

This is Module 1 of the formalization of Ashley Montanaro's *Quantum walk speedup of backtracking
algorithms* (arXiv:1509.02374v2, 2016) toward concrete sub-`2^500` (and sub-`2^256`) quantum
key recovery for ML-KEM-512.

## Contents

1. **Unitary Spectral Decomposition (`exists_orthonormalBasis_eigenvectors_of_unitary`)**:
   Every unitary linear operator `U : E →ₗ[ℂ] E` (`∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ`) on a
   finite-dimensional complex inner product space `E` admits an orthonormal eigenbasis
   `b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E` and eigenphases `θ k ∈ (-π/2, π/2]` such that
   `U (b k) = Complex.exp (2 * I * θ k) • b k`.
2. **Spectral Projector `UnitarySpectralData.specProj`**:
   Defines `P_χ |ψ⟩ = ∑_{|θ_k| ≤ χ} ⟨b_k | ψ⟩ |b_k⟩`, proves `P_χ` commutes with `U`,
   `‖P_χ ψ‖ ≤ ‖ψ‖`, and `‖(I - U) P_χ ψ‖ ≤ 2 χ ‖P_χ ψ‖`.
3. **Effective Spectral Gap Lemma (`effective_spectral_gap`, Montanaro Lemma 3 / LMRSS [40])**:
   For any two orthogonal projectors `ΠA, ΠB` on `E`, reflections `RA = 2 ΠA - I`, `RB = 2 ΠB - I`,
   `U = RB ∘ RA`, any `χ ≥ 0`, and any `ψ : E` with `ΠA ψ = 0`,
   `‖P_χ (ΠB ψ)‖ ≤ χ * ‖ψ‖`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QL.MLKEMn256.QuantumBacktrack

open Complex Real InnerProductSpace Finset
open scoped ComplexInnerProductSpace

/-! ## 1. Unit-Circle Eigenphase Representation (`μ = exp (2 i θ)` with `θ ∈ (-π/2, π/2]`) -/

/-- Every complex number `μ` with `‖μ‖ = 1` equals `exp (2 * I * θ)` for some
`θ ∈ (-π/2, π/2]`. -/
theorem exists_half_arg_of_norm_one {μ : ℂ} (hμ : ‖μ‖ = 1) :
    ∃ θ : ℝ, -Real.pi / 2 < θ ∧ θ ≤ Real.pi / 2 ∧ Complex.exp (2 * Complex.I * θ) = μ := by
  refine ⟨μ.arg / 2, ?_, ?_, ?_⟩
  · have h := Complex.neg_pi_lt_arg μ; linarith
  · have h := Complex.arg_le_pi μ; linarith
  · have h1 : (2 : ℂ) * Complex.I * ↑(μ.arg / 2) = ↑μ.arg * Complex.I := by
      push_cast; ring
    rw [h1]
    have h2 := Complex.norm_mul_exp_arg_mul_I μ
    rw [hμ, Complex.ofReal_one, one_mul] at h2
    exact h2

/-- Exact modulus identity `‖1 - exp (2 i θ)‖ = 2 * |sin θ|` and elementary bound `≤ 2 * |θ|`. -/
theorem norm_one_sub_exp_two_I_mul_le (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (2 * Complex.I * θ)‖ ≤ 2 * |θ| := by
  have hfactor : (1 : ℂ) - Complex.exp (2 * Complex.I * θ) =
      Complex.exp (Complex.I * θ) * (Complex.exp (-(Complex.I * θ)) - Complex.exp (Complex.I * θ)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · rw [add_neg_cancel, Complex.exp_zero]
    · congr 1; ring
  have hsin : Complex.exp (-(Complex.I * θ)) - Complex.exp (Complex.I * θ) =
      -2 * Complex.I * Complex.sin θ := by
    rw [Complex.sin]
    have h1 : (θ : ℂ) * Complex.I = Complex.I * θ := mul_comm _ _
    have h2 : -(Complex.I * θ) = -((θ : ℂ) * Complex.I) := by ring
    rw [h2, ← h1]
    have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [hne]
    rw [Complex.I_sq]
    ring
  rw [hfactor, hsin, norm_mul,
    show Complex.I * (θ : ℂ) = ↑θ * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
    ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (by norm_num)

/-! ## 2. Unitary Linear Maps & Orthonormal Eigenbasis on Finite-Dimensional `ℂ`-Spaces -/

/-- A linear operator `U : E →ₗ[ℂ] E` is unitary if it preserves the inner product. -/
def IsUnitaryOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E →ₗ[ℂ] E) : Prop :=
  ∀ x y : E, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ

theorem IsUnitaryOp.norm_map {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : E →ₗ[ℂ] E} (hU : IsUnitaryOp U) (x : E) : ‖U x‖ = ‖x‖ := by
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 := hU x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg (U x), norm_nonneg x]

theorem IsUnitaryOp.comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V : E →ₗ[ℂ] E} (hU : IsUnitaryOp U) (hV : IsUnitaryOp V) :
    IsUnitaryOp (U.comp V) :=
  fun x y => (hU (V x) (V y)).trans (hV x y)

/-- On a finite-dimensional complex inner product space, a unitary operator `U` leaves the
orthogonal complement of any eigenvector invariant. -/
private theorem unitary_orth_invariant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : E →ₗ[ℂ] E} (hU : IsUnitaryOp U) {u : E} {μ : ℂ}
    (hu : U u = μ • u) (hμ : ‖μ‖ = 1) {w : E} (hw : ⟪u, w⟫_ℂ = 0) :
    ⟪u, U w⟫_ℂ = 0 := by
  have h1 : ⟪U u, U w⟫_ℂ = ⟪u, w⟫_ℂ := hU u w
  rw [hu, inner_smul_left, hw] at h1
  have hconj : starRingEnd ℂ μ ≠ 0 := by
    intro hc
    have : μ = 0 := by simpa using congrArg (starRingEnd ℂ) hc
    rw [this, norm_zero] at hμ
    norm_num at hμ
  exact (mul_eq_zero.mp h1).resolve_left hconj

/-- **Finite-Dimensional Unitary Spectral Theorem**:
Every unitary operator `U` on a finite-dimensional complex inner product space `E` has an
orthonormal eigenbasis `b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E` with unit-circle
eigenvalues `exp (2 i θ_k)` (`θ_k ∈ (-π/2, π/2]`). -/
theorem exists_orthonormalBasis_eigenvectors_of_unitary.{u}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {U : E →ₗ[ℂ] E} (hU : IsUnitaryOp U) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E)
      (θ : Fin (Module.finrank ℂ E) → ℝ),
      (∀ k, -Real.pi / 2 < θ k ∧ θ k ≤ Real.pi / 2) ∧
      (∀ k, U (b k) = Complex.exp (2 * Complex.I * θ k) • b k) := by
  classical
  -- Induct on `n = finrank ℂ E` generalizing `F : Type u`
  suffices h : ∀ (n : ℕ) (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [FiniteDimensional ℂ F] (hn : Module.finrank ℂ F = n)
      (V : F →ₗ[ℂ] F) (_hV : IsUnitaryOp V),
      ∃ (b : OrthonormalBasis (Fin n) ℂ F) (θ : Fin n → ℝ),
        (∀ k, -Real.pi / 2 < θ k ∧ θ k ≤ Real.pi / 2) ∧
        (∀ k, V (b k) = Complex.exp (2 * Complex.I * θ k) • b k) by
    exact h (Module.finrank ℂ E) E rfl U hU
  intro n
  induction n with
  | zero =>
      intro F _ _ _ hn V _
      have : Subsingleton F := Module.finrank_zero_iff.mp hn
      refine ⟨OrthonormalBasis.mk (v := fun k : Fin 0 => (0 : F))
        (by
          rw [orthonormal_iff_ite]
          intro i; exact i.elim0)
        (fun x _ => by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _),
        fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
  | succ m ih =>
      intro F _ _ _ hn V hV
      have _ : Nontrivial F := Module.nontrivial_of_finrank_pos (by rw [hn]; omega)
      -- Over algebraically closed ℂ, V has an eigenvalue μ and nonzero eigenvector v
      obtain ⟨μ, hμ_eig⟩ := Module.End.exists_eigenvalue V
      obtain ⟨v, hv_mem, hv_ne⟩ := hμ_eig.exists_hasEigenvector
      have hv : V v = μ • v := (Module.End.mem_eigenspace_iff.mp hv_mem)
      -- Normalize u = ‖v‖⁻¹ • v
      set u : F := ((‖v‖ : ℂ)⁻¹) • v
      have hu_norm : ‖u‖ = 1 := by
        simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg v)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)
      have hu_eig : V u = μ • u := by
        show V (((‖v‖ : ℂ)⁻¹) • v) = μ • (((‖v‖ : ℂ)⁻¹) • v)
        rw [map_smul, hv, smul_comm]
      have hμ_norm : ‖μ‖ = 1 := by
        have h1 : ‖V u‖ = ‖u‖ := hV.norm_map u
        rw [hu_eig, norm_smul, hu_norm, mul_one] at h1
        exact h1
      obtain ⟨θ₀, hθ₀_lo, hθ₀_hi, hθ₀_eq⟩ := exists_half_arg_of_norm_one hμ_norm
      -- Restrict V to the orthogonal complement K = (ℂ ∙ u)ᗮ
      let K : Submodule ℂ F := (Submodule.span ℂ ({u} : Set F))ᗮ
      have hK_inv : ∀ w ∈ K, V w ∈ K := by
        intro w hw
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw ⊢
        exact unitary_orth_invariant hV hu_eig hμ_norm hw
      let VK : K →ₗ[ℂ] K :=
        { toFun := fun w => ⟨V w.1, hK_inv w.1 w.2⟩
          map_add' := fun x y => Subtype.ext (map_add V x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul V c x.1) }
      have hVK : IsUnitaryOp VK := fun x y => hV x.1 y.1
      have hspan_dim : Module.finrank ℂ (Submodule.span ℂ ({u} : Set F)) = 1 := by
        have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
        exact finrank_span_singleton hu_ne
      have hK_dim : Module.finrank ℂ K = m := by
        have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ ({u} : Set F))
        change Module.finrank ℂ (Submodule.span ℂ ({u} : Set F))ᗮ = m
        omega
      obtain ⟨bK, θK, hθK_range, hθK_eig⟩ := ih K hK_dim VK hVK
      -- Assemble orthonormal basis Fin (m + 1) → F via Fin.cons u (fun i => (bK i : F))
      let vecs : Fin (m + 1) → F := Fin.cons u (fun i => (bK i : F))
      have hortho : Orthonormal ℂ vecs := by
        rw [orthonormal_iff_ite]
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [vecs, Fin.cons_zero, ↓reduceIte, inner_self_eq_norm_sq_to_K, hu_norm]
          norm_num
        · simp only [vecs, Fin.cons_zero, Fin.cons_succ]
          rw [ite_eq_right (Fin.succ_ne_zero j').symm]
          have hjK : (bK j' : F) ∈ K := (bK j').2
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hjK
          exact hjK
        · simp only [vecs, Fin.cons_zero, Fin.cons_succ]
          rw [ite_eq_right (Fin.succ_ne_zero i')]
          have hiK : (bK i' : F) ∈ K := (bK i').2
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hiK
          exact hiK
        · simp only [vecs, Fin.cons_succ, Fin.succ_inj]
          exact (orthonormal_iff_ite.mp bK.orthonormal) i' j'
      have hspan_top : ⊤ ≤ Submodule.span ℂ (Set.range vecs) := by
        have hcard : Fintype.card (Fin (m + 1)) = Module.finrank ℂ F := by simp [hn]
        exact (Submodule.eq_top_of_finrank_eq
          (by rw [finrank_span_eq_card hortho.linearIndependent, hcard])).ge
      let b : OrthonormalBasis (Fin (m + 1)) ℂ F := OrthonormalBasis.mk hortho hspan_top
      let θ : Fin (m + 1) → ℝ := Fin.cons θ₀ θK
      refine ⟨b, θ, ?_, ?_⟩
      · intro k
        refine Fin.cases ?_ (fun k' => ?_) k
        · exact ⟨hθ₀_lo, hθ₀_hi⟩
        · exact hθK_range k'
      · intro k
        refine Fin.cases ?_ (fun k' => ?_) k
        · simp only [b, θ, OrthonormalBasis.coe_mk, vecs, Fin.cons_zero]
          rw [hu_eig, hθ₀_eq]
        · simp only [b, θ, OrthonormalBasis.coe_mk, vecs, Fin.cons_succ]
          exact congrArg Subtype.val (hθK_eig k')

/-! ## 3. Spectral Data Structure & Spectral Projector `P_χ` -/

/-- Packaged unitary eigenbasis and eigenphases for a unitary operator `U : E →ₗ[ℂ] E`. -/
structure UnitarySpectralData {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (U : E →ₗ[ℂ] E) where
  b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E
  θ : Fin (Module.finrank ℂ E) → ℝ
  θ_range : ∀ k, -Real.pi / 2 < θ k ∧ θ k ≤ Real.pi / 2
  eig : ∀ k, U (b k) = Complex.exp (2 * Complex.I * θ k) • b k

/-- Any unitary operator admits `UnitarySpectralData`. -/
noncomputable def UnitarySpectralData.ofUnitary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {U : E →ₗ[ℂ] E} (hU : IsUnitaryOp U) :
    UnitarySpectralData U :=
  let h := exists_orthonormalBasis_eigenvectors_of_unitary hU
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2⟩

namespace UnitarySpectralData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {U : E →ₗ[ℂ] E} (sd : UnitarySpectralData U)

/-- Spectral projector `P_χ` onto eigenvectors of `U` with `|θ_k| ≤ χ`. -/
noncomputable def specProj (χ : ℝ) (ψ : E) : E :=
  ∑ k ∈ Finset.univ.filter (fun k => |sd.θ k| ≤ χ), ⟪sd.b k, ψ⟫_ℂ • sd.b k

/-- Eigenbasis expansion of `U ψ`. -/
theorem apply_eq_sum (ψ : E) :
    U ψ = ∑ k, (Complex.exp (2 * Complex.I * sd.θ k) * ⟪sd.b k, ψ⟫_ℂ) • sd.b k := by
  conv_lhs => rw [← sd.b.sum_repr' ψ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, sd.eig k, smul_smul, mul_comm]

/-- Eigenbasis coordinate of `U ψ`: `⟨b_k | U ψ⟩ = exp (2 i θ_k) ⟨b_k | ψ⟩`. -/
theorem inner_apply (k : Fin (Module.finrank ℂ E)) (ψ : E) :
    ⟪sd.b k, U ψ⟫_ℂ = Complex.exp (2 * Complex.I * sd.θ k) * ⟪sd.b k, ψ⟫_ℂ := by
  rw [sd.apply_eq_sum ψ, inner_sum]
  rw [Finset.sum_eq_single k]
  · rw [inner_smul_right, (orthonormal_iff_ite.mp sd.b.orthonormal) k k]
    simp
  · intro j _ hjk
    rw [inner_smul_right, (orthonormal_iff_ite.mp sd.b.orthonormal) k j, ite_eq_right hjk.symm, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Eigenbasis coordinate of `specProj χ ψ`. -/
theorem inner_specProj (χ : ℝ) (k : Fin (Module.finrank ℂ E)) (ψ : E) :
    ⟪sd.b k, sd.specProj χ ψ⟫_ℂ = if |sd.θ k| ≤ χ then ⟪sd.b k, ψ⟫_ℂ else 0 := by
  unfold specProj
  rw [inner_sum]
  by_cases hk : |sd.θ k| ≤ χ
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · rw [inner_smul_right, (orthonormal_iff_ite.mp sd.b.orthonormal) k k]; simp
    · intro j _ hjk
      rw [inner_smul_right, (orthonormal_iff_ite.mp sd.b.orthonormal) k j, ite_eq_right hjk.symm, mul_zero]
    · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) hmem
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : k ≠ j := by
      rintro rfl
      exact hk (Finset.mem_filter.mp hj).2
    rw [inner_smul_right, (orthonormal_iff_ite.mp sd.b.orthonormal) k j, ite_eq_right hjk, mul_zero]

/-- Parseval identity for `specProj χ ψ`. -/
theorem norm_sq_specProj (χ : ℝ) (ψ : E) :
    ‖sd.specProj χ ψ‖ ^ 2 = ∑ k ∈ Finset.univ.filter (fun k => |sd.θ k| ≤ χ), ‖⟪sd.b k, ψ⟫_ℂ‖ ^ 2 := by
  have hparse := sd.b.sum_sq_norm_inner_right (sd.specProj χ ψ)
  rw [← hparse, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sd.inner_specProj χ k ψ]
  split_ifs <;> simp

/-- `P_χ` is a contraction: `‖P_χ ψ‖ ≤ ‖ψ‖`. -/
theorem norm_specProj_le (χ : ℝ) (ψ : E) : ‖sd.specProj χ ψ‖ ≤ ‖ψ‖ := by
  have hsq : ‖sd.specProj χ ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [sd.norm_sq_specProj χ ψ, ← sd.b.sum_sq_norm_inner_right ψ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  nlinarith [norm_nonneg (sd.specProj χ ψ), norm_nonneg ψ]

/-- `P_χ` commutes with `U`: `P_χ (U ψ) = U (P_χ ψ)`. -/
theorem specProj_comm_U (χ : ℝ) (ψ : E) : sd.specProj χ (U ψ) = U (sd.specProj χ ψ) := by
  unfold specProj
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sd.inner_apply k ψ, map_smul, sd.eig k, smul_smul, mul_comm]

/-- `P_χ` is linear on `ψ - U ψ`: `P_χ (ψ - U ψ) = P_χ ψ - U (P_χ ψ)`. -/
theorem specProj_sub_U (χ : ℝ) (ψ : E) :
    sd.specProj χ (ψ - U ψ) = sd.specProj χ ψ - U (sd.specProj χ ψ) := by
  unfold specProj
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sub_right, sd.inner_apply k ψ, sub_smul, map_smul, sd.eig k, smul_smul, mul_comm]

/-- `‖P_χ ψ - U (P_χ ψ)‖ ≤ 2 * χ * ‖P_χ ψ‖` for all `χ ≥ 0`. -/
theorem norm_sub_U_specProj_le {χ : ℝ} (hχ : 0 ≤ χ) (ψ : E) :
    ‖sd.specProj χ ψ - U (sd.specProj χ ψ)‖ ≤ 2 * χ * ‖sd.specProj χ ψ‖ := by
  have hsq : ‖sd.specProj χ ψ - U (sd.specProj χ ψ)‖ ^ 2 ≤ (2 * χ * ‖sd.specProj χ ψ‖) ^ 2 := by
    rw [← sd.b.sum_sq_norm_inner_right (sd.specProj χ ψ - U (sd.specProj χ ψ)),
      mul_pow, sd.norm_sq_specProj χ ψ, Finset.mul_sum]
    have hzero : ∀ k ∈ Finset.univ, ¬(|sd.θ k| ≤ χ) →
        ‖⟪sd.b k, sd.specProj χ ψ - U (sd.specProj χ ψ)⟫_ℂ‖ ^ 2 = 0 := by
      intro k _ hnot
      rw [inner_sub_right, sd.inner_apply k, sd.inner_specProj χ k ψ, ite_eq_right hnot]
      simp
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => |sd.θ k| ≤ χ)]
    have hsecond : ∑ k ∈ Finset.univ.filter (fun k => ¬|sd.θ k| ≤ χ),
        ‖⟪sd.b k, sd.specProj χ ψ - U (sd.specProj χ ψ)⟫_ℂ‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk => hzero k (Finset.mem_univ k) (Finset.mem_filter.mp hk).2
    rw [hsecond, add_zero]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_le : |sd.θ k| ≤ χ := (Finset.mem_filter.mp hk).2
    rw [inner_sub_right, sd.inner_apply k, sd.inner_specProj χ k ψ, ite_eq_left hk_le]
    have hfac : ⟪sd.b k, ψ⟫_ℂ - Complex.exp (2 * Complex.I * sd.θ k) * ⟪sd.b k, ψ⟫_ℂ =
        (1 - Complex.exp (2 * Complex.I * sd.θ k)) * ⟪sd.b k, ψ⟫_ℂ := by ring
    rw [hfac, norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hbd := (norm_one_sub_exp_two_I_mul_le (sd.θ k)).trans
      (mul_le_mul_of_nonneg_left hk_le (by norm_num))
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  nlinarith [norm_nonneg (sd.specProj χ ψ - U (sd.specProj χ ψ)),
    mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hχ) (norm_nonneg (sd.specProj χ ψ))]

end UnitarySpectralData

/-! ## 4. Orthogonal Projectors, Reflections, & Montanaro Lemma 3 (Effective Spectral Gap Lemma) -/

/-- An orthogonal projector `P : E →ₗ[ℂ] E` is Hermitian (`IsSymmetric`) and idempotent. -/
structure IsOrthProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : E →ₗ[ℂ] E) : Prop where
  symm : P.IsSymmetric
  idem : ∀ x, P (P x) = P x

/-- Reflection `R = 2 P - I` associated with an orthogonal projector `P`. -/
def reflectionOf {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (2 : ℂ) • P - LinearMap.id

theorem reflectionOf_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : E →ₗ[ℂ] E) (x : E) : reflectionOf P x = (2 : ℂ) • P x - x := rfl

theorem IsOrthProj.reflection_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P : E →ₗ[ℂ] E} (hP : IsOrthProj P) : (reflectionOf P).IsSymmetric := by
  intro x y
  simp only [reflectionOf_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    map_ofNat]
  rw [hP.symm x y]

theorem IsOrthProj.reflection_involutive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P : E →ₗ[ℂ] E} (hP : IsOrthProj P) (x : E) :
    reflectionOf P (reflectionOf P x) = x := by
  simp only [reflectionOf_apply, map_sub, map_smul, hP.idem]
  module

theorem IsOrthProj.reflection_unitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P : E →ₗ[ℂ] E} (hP : IsOrthProj P) : IsUnitaryOp (reflectionOf P) := by
  intro x y
  rw [hP.reflection_symm x (reflectionOf P y), hP.reflection_involutive y]

/-- Product of two reflections `U = R_B ∘ R_A` is unitary. -/
theorem unitary_reflection_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {PA PB : E →ₗ[ℂ] E} (hA : IsOrthProj PA) (hB : IsOrthProj PB) :
    IsUnitaryOp ((reflectionOf PB).comp (reflectionOf PA)) :=
  hB.reflection_unitary.comp hA.reflection_unitary

/-- **Montanaro (2016) Lemma 3 (Effective Spectral Gap Lemma, [LMRSS11])**:
Let `PA, PB` be orthogonal projectors on a finite-dimensional complex inner product space `E`,
`RA = 2 PA - I`, `RB = 2 PB - I`, and `U = RB ∘ RA`. Let `P_χ` be the spectral projector onto
eigenvectors of `U` with eigenphases `|θ| ≤ χ` (`χ ≥ 0`). Then for every `ψ : E` with `PA ψ = 0`:
```
‖P_χ (PB ψ)‖ ≤ χ * ‖ψ‖.
``` -/
theorem effective_spectral_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    {PA PB : E →ₗ[ℂ] E} (_hA : IsOrthProj PA) (_hB : IsOrthProj PB)
    (sd : UnitarySpectralData ((reflectionOf PB).comp (reflectionOf PA)))
    {χ : ℝ} (hχ : 0 ≤ χ) {ψ : E} (hψ : PA ψ = 0) :
    ‖sd.specProj χ (PB ψ)‖ ≤ χ * ‖ψ‖ := by
  let U := (reflectionOf PB).comp (reflectionOf PA)
  -- Key 1-line algebraic identity: ψ - U ψ = 2 • PB ψ when PA ψ = 0
  have hid : ψ - U ψ = (2 : ℂ) • PB ψ := by
    simp only [U, LinearMap.comp_apply, reflectionOf_apply, hψ, smul_zero, zero_sub, map_neg]
    module
  -- Apply P_χ to both sides: P_χ (2 • PB ψ) = 2 • P_χ (PB ψ) = P_χ ψ - U (P_χ ψ)
  have hproj_eq : (2 : ℂ) • sd.specProj χ (PB ψ) = sd.specProj χ ψ - U (sd.specProj χ ψ) := by
    have hlin : sd.specProj χ ((2 : ℂ) • PB ψ) = (2 : ℂ) • sd.specProj χ (PB ψ) := by
      unfold UnitarySpectralData.specProj
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_right, smul_smul]
    rw [← hlin, ← hid, sd.specProj_sub_U χ ψ]
  -- Take norms: 2 ‖P_χ (PB ψ)‖ = ‖P_χ ψ - U (P_χ ψ)‖ ≤ 2 χ ‖P_χ ψ‖ ≤ 2 χ ‖ψ‖
  have hnorm_eq : 2 * ‖sd.specProj χ (PB ψ)‖ = ‖sd.specProj χ ψ - U (sd.specProj χ ψ)‖ := by
    rw [← hproj_eq, norm_smul, Complex.norm_ofNat]
  have h1 := sd.norm_sub_U_specProj_le hχ ψ
  have h2 := sd.norm_specProj_le χ ψ
  nlinarith

end QL.MLKEMn256.QuantumBacktrack
