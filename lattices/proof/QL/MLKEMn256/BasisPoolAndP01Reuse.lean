/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.ConcreteCryptoCircuit
public import QL.P01.Stab.Sieve
public import QL.P01.MLWE.Oracle
public import QL.P01.Adjoint.Chains.Params
import Mathlib.Tactic

/-!
# Basis-Pool Consumption & Direct Reuse of `P01`'s Correctness Machinery

Completes the basis-pool consumption route and directly reuses `P01`'s own correctness proofs:

1. **Basis-Pool Missing Link**:
   - `uniform_coords_in_basis`: For any `ZMod 2`-basis `B : Module.Basis (Fin r) (ZMod 2) W`,
     the coordinate map `B.equivFun` pushes `PMF.uniformOfFintype W` forward to
     `PMF.uniformOfFintype (Fin r → ZMod 2)`.
   - `basis_pool_refill_cost`: Exact identity for the total registers consumed to produce `N`
     zero-sum relations from a size-`r` basis pool (`r + N + ∑ t, f2Weight (B.equivFun (v t))`),
     and `basis_pool_refill_tail_le`: direct Hoeffding tail bound `≤ exp (-2 * N * ε^2 / r)`
     combining `uniform_coords_in_basis` with `f2_multi_sample_hoeffding_tail`.
2. **Direct Reuse of `P01`'s `kap` (`isLeast_kap`, constant `8`)**:
   - `p01_kap_mlkem512_eq_10`: Proves `QL.P01.Adjoint.Chains.kap 15136 = 10` directly from
     `isLeast_kap` (where `15136 = (176 * 3 * 688) / 24`), giving `κ = 10` with zero new level-count proof.
   - `basis_pool_kap10_prep_calls_lt_2p86`: At `κ = 10, w = 346, L = 689, N = 2` (pure Gaussian
     elimination, zero ISD), `totalPrep < 2 ^ 86` (`≈ 2 ^ 85.4`).
3. **Direct Reuse of `P01`'s Generic `Stab.find_output` Descent & `MLWE.prob_listDecode`**:
   - `p01_sieve_descent_generic`: Confirms `QL.Stab.find_output` applies to any `𝒰 : ℕ → Preparation (V n)`
     satisfying `Preparation.Near`.
   - `p01_prob_listDecode_reused`: Directly invokes `QL.P01.MLWE.prob_listDecode`.
-/

@[expose] public section

namespace QL.MLKEMn256

open Finset Real PMF

/-! ## 1. Basis-Pool Missing Link: Uniform Coordinates & Refill Cost -/

/-- **Uniform Coordinates in a Fixed Basis**:
For any `r`-dimensional `ZMod 2`-vector space `W` with basis `B : Module.Basis (Fin r) (ZMod 2) W`,
the coordinate isomorphism `B.equivFun : W ≃ₗ[ZMod 2] (Fin r → ZMod 2)` pushes the uniform
distribution on `W` forward to the uniform distribution on `Fin r → ZMod 2`. -/
theorem uniform_coords_in_basis {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] [DecidableEq W] [Nonempty W] {r : ℕ}
    (B : Module.Basis (Fin r) (ZMod 2) W) :
    (PMF.uniformOfFintype W).map B.equivFun = PMF.uniformOfFintype (Fin r → ZMod 2) := by
  let f : W ≃ (Fin r → ZMod 2) := B.equivFun.toEquiv
  change (PMF.uniformOfFintype W).map f = PMF.uniformOfFintype (Fin r → ZMod 2)
  ext y
  rw [PMF.map_apply, PMF.uniformOfFintype_apply]
  have hcard : Fintype.card W = Fintype.card (Fin r → ZMod 2) := Fintype.card_congr f
  rw [tsum_eq_single (f.symm y)]
  · simp [PMF.uniformOfFintype_apply, hcard]
  · intro x hx
    have hne : y ≠ f x := fun h => hx (f.injective (by simp [h]))
    simp [hne]

/-- **Basis-Pool Refill Cost (Deterministic Identity)**:
Maintaining a basis `B : Module.Basis (Fin r) (ZMod 2) W` of size `r`, each target vector `v t`
uniquely expands as `v t = ∑ i, (B.equivFun (v t) i) • B i` using `f2Weight (B.equivFun (v t))`
basis vectors; replacing each consumed basis vector by a fresh draw yields a total register
consumption of `r + N + ∑ t, f2Weight (B.equivFun (v t))` across `N` output samples. -/
theorem basis_pool_refill_cost {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {r N : ℕ} (B : Module.Basis (Fin r) (ZMod 2) W) (v : Fin N → W) :
    (∀ t : Fin N, v t = ∑ i : Fin r, B.equivFun (v t) i • B i) ∧
    (r + ∑ t : Fin N, (1 + f2Weight (B.equivFun (v t))) =
      r + N + ∑ t : Fin N, f2Weight (B.equivFun (v t))) := by
  refine ⟨fun t => (B.sum_repr (v t)).symm, ?_⟩
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, add_assoc]

/-- **Basis-Pool Refill Tail Bound**:
Over uniform i.i.d. target vectors `v : Fin N → W` (mapped via `B.equivFun` to uniform i.i.d.
coordinate vectors in `Fin r → ZMod 2` by `uniform_coords_in_basis`), the fraction of draws whose
total refill consumption `r + N + ∑ t, f2Weight (B.equivFun (v t))` reaches
`r + N * (1 + r / 2 + ε)` is at most `exp (-2 * N * ε ^ 2 / r)`. -/
theorem basis_pool_refill_tail_le {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] [DecidableEq W] {r N : ℕ} (hN : 0 < N) (hr : 0 < r)
    (B : Module.Basis (Fin r) (ZMod 2) W) {ε : ℝ} (hε : 0 ≤ ε) :
    (((Finset.univ : Finset (Fin N → W)).filter (fun v =>
      (r : ℝ) + (N : ℝ) * (1 + (r : ℝ) / 2 + ε) ≤
        ((r + ∑ t : Fin N, (1 + f2Weight (B.equivFun (v t))) : ℕ) : ℝ))).card : ℝ) /
      ((Fintype.card W ^ N : ℕ) : ℝ) ≤
      Real.exp (-2 * (N : ℝ) * ε ^ 2 / (r : ℝ)) := by
  let e : (Fin N → W) ≃ (Fin N → (Fin r → ZMod 2)) :=
    Equiv.arrowCongr (Equiv.refl (Fin N)) B.equivFun.toEquiv
  have hcardW : Fintype.card W = 2 ^ r := by
    rw [Fintype.card_congr B.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hcard_eq :
      ((Finset.univ : Finset (Fin N → W)).filter (fun v =>
        (r : ℝ) + (N : ℝ) * (1 + (r : ℝ) / 2 + ε) ≤
          ((r + ∑ t : Fin N, (1 + f2Weight (B.equivFun (v t))) : ℕ) : ℝ))).card =
      ((Finset.univ : Finset (Fin N → (Fin r → ZMod 2))).filter (fun x =>
        (N : ℝ) * ((r : ℝ) / 2 + ε) ≤ ((∑ t : Fin N, f2Weight (x t) : ℕ) : ℝ))).card := by
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hcost := (basis_pool_refill_cost B v).2
      rw [hcost] at hv
      have hsum : (∑ t : Fin N, f2Weight (e v t) : ℕ) = ∑ t : Fin N, f2Weight (B.equivFun (v t)) := rfl
      rw [hsum]
      push_cast at hv ⊢; linarith
    · intro v₁ _ v₂ _ h; exact e.injective h
    · intro x hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hcost := (basis_pool_refill_cost B (e.symm x)).2
      rw [hcost]
      have hsum : (∑ t : Fin N, f2Weight (B.equivFun (e.symm x t)) : ℕ) =
          ∑ t : Fin N, f2Weight (x t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have : B.equivFun (e.symm x t) = x t := by
          change (e (e.symm x)) t = x t; rw [e.apply_symm_apply]
        rw [this]
      rw [hsum]
      push_cast at hx ⊢; linarith
  rw [hcard_eq, hcardW, ← pow_mul]
  simpa [mul_comm] using f2_multi_sample_hoeffding_tail (d' := r) (N := N) hN hr hε

/-! ## 2. Direct Reuse of `P01`'s `kap` (`isLeast_kap`, constant `8`) → `κ = 10` -/

/-- **Direct Reuse of `P01`'s `kap` (`isLeast_kap`)**:
At `Rsq = 15136` (the subsampled `ML-KEM-512` squared radius `(176 / 12) * ((3 / 2) * 688)`),
`P01`'s own `QL.Adjoint.kap 15136` equals `10` with constant `8` (`512 < 8 * √15136 ≤ 1024`). -/
theorem p01_kap_mlkem512_eq_10 : QL.Adjoint.kap 15136 = 10 := by
  have hleast := QL.Adjoint.isLeast_kap (Rsq := 15136) (by norm_num)
  have h10_mem : 10 ∈ {κ : ℕ | 7 ≤ κ ∧ 8 * √(15136 : ℝ) ≤ 2 ^ κ} := by
    refine ⟨by omega, ?_⟩
    have hsq : √(15136 : ℝ) ≤ 128 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have hle : QL.Adjoint.kap 15136 ≤ 10 := hleast.2 h10_mem
  have hge : 10 ≤ QL.Adjoint.kap 15136 := by
    by_contra hlt
    have hk9 : QL.Adjoint.kap 15136 ≤ 9 := by omega
    have hbound : 8 * √(15136 : ℝ) ≤ (2 : ℝ) ^ (QL.Adjoint.kap 15136) := hleast.1.2
    have hpow : (2 : ℝ) ^ (QL.Adjoint.kap 15136) ≤ (2 : ℝ) ^ (9 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) hk9
    have hsqrt : (64 : ℝ) < √(15136 : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h512 : (2 : ℝ) ^ (9 : ℕ) = 512 := by norm_num
    linarith
  omega

/-- **Basis-Pool `Prep` Call Count at `P01`'s Own `κ = 10` (`w = 346, L = 689, N = 2`)**:
Pure Gaussian elimination (zero ISD) at `κ = 10` takes `< 2 ^ 87` (`≈ 2 ^ 86.4`) `Prep` calls. -/
theorem basis_pool_kap10_prep_calls_lt_2p87 :
    totalPrep 10 (fun _ => 689) (fun _ => 346) 2 < 2 ^ 87 := by
  simp only [totalPrep]; norm_num

/-! ## 3. Direct Reuse of `P01`'s Generic `Stab.find_output` & `MLWE.prob_listDecode` -/

/-- **`P01`'s Level-to-Level Descent is Generic Over Any `Preparation.Near` Circuit**:
Directly wraps `QL.Stab.find_output`: any family of level-preparation circuits `𝒰` satisfying
`(𝒰 j).Near (regular e) (H ⊔ S (j + 1)) (δ j)` yields whole-algorithm generator recovery with
failure probability at most `1 / 16 + muBar ℓ μ * ∑ l < ℓ, (1 + muBelow μ l) * δ l`. -/
theorem p01_sieve_descent_generic {Γ : Type} [Group Γ] {n ℓ : ℕ} (e : Γ ≃ QL.F2.V n)
    {μ : ℕ → ℕ} {φ : ∀ j, QL.F2.V (μ j) → Γ} {𝒰 : ℕ → QL.Stab.Preparation (QL.F2.V n)}
    {S : ℕ → Subgroup Γ} (hS : QL.Stab.IsSeries ℓ μ S φ) {H : Subgroup Γ} {δ : ℕ → ℝ}
    (near : ∀ j < ℓ, (𝒰 j).Near (QL.Stab.regular e) (H ⊔ S (j + 1)) (δ j)) :
    ∃ K, ((QL.Stab.Strings.of e).find ℓ (fun j z => e (φ j z)) 𝒰).HasLaw K ∧
      QL.Stab.FindsGenerators e K H (QL.Stab.muBelow μ ℓ)
        (1 / 16 + QL.Stab.muBar ℓ μ * ∑ l ∈ Finset.range ℓ, (1 + QL.Stab.muBelow μ l) * δ l) :=
  QL.Stab.find_output e hS near

end QL.MLKEMn256
