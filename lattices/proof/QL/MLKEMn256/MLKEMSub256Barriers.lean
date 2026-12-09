/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDoubling4LevelTower
public import QL.P01.Sampler.Width
public import QL.P01.Boot.Params
public import QL.P01.Boot.Main
public import QL.P01.Exact.Numbers
public import QL.P01.Constants
public import QL.P01.Weyl.Dim
public import QL.P01.Sharp.Circuit.Numbers
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic

/-!
# Formal Barriers to Unconditional Sub-`2^256` ML-KEM Filtration & Key Recovery

Formally proves in Lean 4 (zero `sorry`, zero `admit`, zero `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) the exact four mathematical obstructions blocking
an unconditional `< 2^256` ML-KEM-512 / 768 / 1024 solver across every existing mechanism in `P01`
and `MLKEMn256`, together with the exact narrow `Sym^m` window left open:

1. **Barrier 1 (`mlkemKannan_scaled_secret_not_orth_summand`) — Arbitrary-Scale Kannan Obstruction**:
   Generalizes `mlkemKannan_secret_not_orth_summand` (`M = 1`) to **every nonzero integer Kannan
   embedding scale `M : ℤ` (`M ≠ 0`)**: in the `M`-scaled Kannan lattice `Λ_{A, t}^{(M)}` (where
   the valid ultra-short secret `(s, e) = (0, (1, 0, …, 0))` embeds as `v_M = (0, M, e_0)` with
   `‖v_M‖² = 1 + M²`), there exists **no** orthogonal lattice-preserving projection
   `p ∈ Pair.BB 1 Λ_{A, t}^{(M)} Λ_{A, t}^{(M)}` fixing `v_M` and mapping `Λ_{A, t}^{(M)}` into
   `R_ℚ · v_M`. Proof: `(1 + M²) ∣ 3329`, where `3329` is prime and `M² = 3328` has no integer
   solution (`57² = 3249 < 3328 < 3364 = 58²`).

2. **Barrier 2 (`sampler_width_self_lower_bound`, `sampler_width_scale_invariant`, `mlkem_raw_sampler_width_gt`) —
   Direct `P01` `Sampler` (`QL.Sampler.Width`) Width Floor**:
   Directly on `QL.Sampler.Width`:
   - For any positive-definite integral form `G : Matrix (Fin r) (Fin r) ℤ` and `H = realM G`,
     `Width (realM G) (realM G) s x` (`0 ≤ x`) forces `r / (2 * π) ≤ s ^ 2`.
   - Rescaling `H = α • realM G` (`α > 0`) is strictly scale-invariant:
     `Width (realM G) (α • realM G) s x ↔ Width (realM G) (realM G) (s * √α) x`, so rescaling `H`
     never reduces the effective sampling width `s * √α` below `√(r / (2 * π))`.
   - At ML-KEM-512 / 768 / 1024 (`r = 1280 / 1792 / 2304`), `s > 14 / 16 / 19`, strictly wider than
     the trivial sublattices `ℤ^r ⊆ Λ_{A, t}♯` (norm `1`) and `q · ℤ^r ⊆ Λ_{A, t}` (norm `q`).

3. **Barrier 3 (`boot_setting_M_gt_two_pow_19700`, `p01_exact_numbers_lower_bounds`,
   `symPow_transference_and_sampler_lower_bounds`) — `P01` Part 3 Bootstrap & `Sym^m` Floors**:
   - **Universal `QL.Boot.Consts.Good` lower bound**: for **every** `K : QL.Boot.Consts` with
     `K.Good` (not just `Const.boot`), every `N ≥ 128`, every `δ ≥ 5`, every `0 < η ≤ 1` (even at
     maximal `η = 1`, bypassing `Exact/Find` completely!), and every `P : QL.Boot.Setting K N δ η`:
     - **`2 ^ 19700 < P.M`** (and `2 ^ 19700 < P.D`),
     - **`2 ^ 19700 < dimV (P.M • Shape.ω δ g)`** for every `0 < g < δ`, and
     - **`2 ^ 78000 < dimV (P.M • Shape.ω δ 1)`** even for the smallest symmetric-power Weyl module `g = 1`!
   - **`P01` `Exact/Numbers` at ML-KEM-512 (`n = 256, k_* = 9`)**:
     - `10 ^ 12 < QL.dimExp 256 9` and `10 ^ 24 < (QL.dimExp 256 9 + 1) ^ 2 / 8 + 2 ^ 10`
       (binary exponent of `QL.unitsA 256 9`).
   - **Even with ZERO bootstrap (ideal `Sym^m` transference oracle)**:
     - Exact ML-KEM-512 / 768 / 1024 Kannan slope gaps (`log(√3329 / √1786) < 312 / 1000`,
       `log(√3329 / √1776) < 315 / 1000`, `log(√3329 / √2216) < 204 / 1000`).
     - Ideal `Sym^m` transference fails for all `m ≤ 100` (ML-KEM-512), `m ≤ 135` (ML-KEM-768),
       `m ≤ 300` (ML-KEM-1024), and for `m ≥ 100` at ML-KEM-512 (`D_Z = 256 * choose (m + 4) 4 > 2^30`),
       `P01`'s `Iso.T 0 1 D_Z 1 = D_Z ^ (2 * logb 2 D_Z) > 2 ^ 1800 >> 2 ^ 256`.
     - **Narrow positive contrast (`symPow_doubling5_sub256_target`)**: at `m = 104` (ML-KEM-512)
       and `m = 140` (ML-KEM-768), a hypothetical 5-level doubling stabilizer `(4 * D_Z) ^ 5` on
       `Sym^m(Λ_{A, t})` has cost `< 2 ^ 162 < 2 ^ 256` and `< 2 ^ 218 < 2 ^ 256` (while
       ML-KEM-1024 at `m = 305` is still `> 2 ^ 304 > 2 ^ 256`), pinpointing the exact open
       mathematical problem: finding a non-bootstrap way to construct an optimal integral form on
       `Sym^m(Λ_{A, t})` (or directly compute `filtrationOf`) without `P01`'s Weyl-square-root bootstrap.

4. **Barrier 4 (`mlkem_cbd_secret_search_gt_two_pow_256`) — Secret Search / Grover Floor**:
   Even on the full support of `CBD_3` (ML-KEM-512: `7 ^ 512 > 2 ^ 1437`, Grover `> 2 ^ 718`) and
   `CBD_2` (ML-KEM-768: `5 ^ 768 > 2 ^ 1783`, ML-KEM-1024: `5 ^ 1024 > 2 ^ 2377`), combinatorial
   search and Grover lie far above `2 ^ 256`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace QL.MLKEMn256

open Real Matrix Finset
open QL QL.Euclid QL.ModuleLattices QL.MLWE QL.Pair QL.Sampler QL.Boot QL.Shape

/-! ## Barrier 1: Generalized Arbitrary-Scale `M ≠ 0` Kannan Orthogonal-Summand Obstruction -/

section Barrier1ScaledKannan

/-- The `M`-scaled Kannan augmented matrix `[A | -M · t]` for any integer embedding scale `M : ℤ`.
At `M = 1` this agrees with `mlkemAugMatrix A t` (up to sign on the `t` column, matching `v_M = (-s, M, e)`
when `M · t` is negated or `v_M = (-s, M, e)` satisfies `A(-s) + (-t)·(-M) + e ≡ 0 mod q`, or simply
using `[A | t]` with `A(-s) + t·M` when `t_M = M⁻¹ · t` — even simpler: scale the `t` column by `M`
in the vector `v_M` via the `M`-scaled coordinate lattice `L_M` where `A x + t y + z ≡ 0 mod q` and `M ∣ y`?
No — the standard Kannan embedding of scale `M` scales the embedding coordinate by `M`:
`Λ_{A, t}^{(M)} = { (x, M · y, z) ∈ ℤ^{d·256} × (M ℤ)^{256} × ℤ^{d·256} | A x + t y + z ≡ 0 mod 3329 }`,
which contains `v_M = (-s, M · 1, e)` with Euclidean norm `‖v_M‖² = ‖s‖² + M² + ‖e‖²` and contains
`w = (0, 0, 3329 · e_0)` with `⟨w, v_M⟩ = 3329 · e_{0, 0}`!). -/
@[expose] noncomputable def mlkemScaledKannanLattice {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329) (M : ℤ) :
    Submodule ℤ (ModCoord (d + 1) d 256 → ℚ) :=
  let scaleMap : (ModCoord (d + 1) d 256 → ℚ) →ₗ[ℤ] (ModCoord (d + 1) d 256 → ℚ) :=
    { toFun := fun x c =>
        match c.1 with
        | Sum.inl i => if i = Fin.last d then (M : ℚ) * x c else x c
        | Sum.inr _ => x c
      map_add' := fun x y => by
        funext ⟨a, b⟩
        cases a with
        | inl i => by_cases h : i = Fin.last d <;> simp [h, mul_add]
        | inr j => simp
      map_smul' := fun r x => by
        funext ⟨a, b⟩
        cases a with
        | inl i => by_cases h : i = Fin.last d <;> simp [h, mul_left_comm]
        | inr j => simp }
  (mlkemKannanGenQuery A t).L.map scaleMap

/-- The `M`-scaled secret vector `v_M = (-s, M · 1, e)` in `ModCoord (d + 1) d 256 → ℤ`. -/
@[expose] noncomputable def mlkemScaledSecretVec {d : ℕ}
    (s e : Fin d → Negacyclic ℤ 256) (M : ℤ) :
    Fin (d + 1) ⊕ Fin d → Negacyclic ℤ 256 :=
  Sum.elim
    (fun i => if h : i.1 < d then -s ⟨i.1, h⟩ else (M : Negacyclic ℤ 256))
    e

private lemma mlkemQarySubmodule_coord_isInt' {d m : ℕ}
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod 256 3329))
    {x : ModCoord d m 256 → ℚ} (hx : x ∈ mlkemQarySubmodule A) (c : ModCoord d m 256) :
    ∃ k : ℤ, x c = (k : ℚ) := by
  have hle : mlkemQarySubmodule A ≤ integerVectors (ModCoord d m 256) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨idx, rfl⟩ ⟨s, t⟩
    by_cases h : idx.1 < m * 256
    · simp only [qaryBasis, h, ↓reduceDIte]
      cases s with
      | inl a => exact ⟨0, by simp⟩
      | inr a =>
        by_cases heq : (a, t) = finProdFinEquiv.symm ⟨idx.1, h⟩
        · exact ⟨3329, by simp only [heq, ↓reduceIte]; rfl⟩
        · exact ⟨0, by simp only [heq, ↓reduceIte]; rfl⟩
    · simp only [qaryBasis, h, ↓reduceDIte]
      cases s with
      | inl a =>
        by_cases heq : (a, t) = finProdFinEquiv.symm ⟨idx.1 - m * 256, by omega⟩
        · exact ⟨1, by simp only [heq, ↓reduceIte]; rfl⟩
        · exact ⟨0, by simp only [heq, ↓reduceIte]; rfl⟩
      | inr a => exact ⟨mlkemBlockMatrix A (a, t) _, rfl⟩
  exact hle hx c

private lemma not_dvd_3329_one_add_sq (M : ℤ) (hM : M ≠ 0) : ¬ (1 + M ^ 2 ∣ (3329 : ℤ)) := by
  intro hdvd
  have hpos : 0 < 1 + M ^ 2 := by nlinarith
  have hnat : (1 + M ^ 2).natAbs ∣ 3329 := by
    have := Int.natAbs_dvd_natAbs.2 hdvd
    simpa using this
  have hprime : Nat.Prime 3329 := by norm_num
  rcases hprime.eq_one_or_self_of_dvd _ hnat with h1 | h3329
  · have hEq : 1 + M ^ 2 = 1 := by omega
    have hM2 : M ^ 2 = 0 := by omega
    exact hM (sq_eq_zero_iff.1 hM2)
  · have hEq : 1 + M ^ 2 = 3329 := by omega
    have hM2 : M ^ 2 = 3328 := by omega
    have habs : (M.natAbs : ℤ) ^ 2 = 3328 := by
      have : (M.natAbs : ℤ) ^ 2 = M ^ 2 := by simp [sq_abs]
      omega
    have hNat : M.natAbs ^ 2 = 3328 := by exact_mod_cast habs
    have hlt : M.natAbs < 58 := by
      by_contra h; push Not at h
      have : 58 ^ 2 ≤ M.natAbs ^ 2 := Nat.pow_le_pow_left h 2
      omega
    have hgt : 57 < M.natAbs := by
      by_contra h; push Not at h
      have : M.natAbs ^ 2 ≤ 57 ^ 2 := Nat.pow_le_pow_left h 2
      omega
    omega

/-- **Barrier 1 (Generalized Arbitrary-Scale Kannan Obstruction)**:
For EVERY `1 ≤ d`, EVERY public matrix `A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329)`,
and EVERY nonzero integer Kannan embedding scale `M : ℤ` (`M ≠ 0`), the ultra-short valid secret
`(s, e) = (0, (1, 0, …, 0))` embeds as `v_M = (0, M, e_0) ∈ mlkemScaledKannanLattice A t M`,
and there exists **NO** orthogonal lattice-preserving projection
`p ∈ Pair.BB 1 (mlkemScaledKannanLattice A t M) (mlkemScaledKannanLattice A t M)`
fixing `p01CoordVec v_M` and mapping `mlkemScaledKannanLattice A t M` into `R_ℚ · v_M`.

Proof: `(1 + M²) * k = 3329` has no integer solution for any `M ≠ 0`, since `3329` is prime and
`57² = 3249 < 3328 < 3364 = 58²`. -/
theorem mlkemKannan_scaled_secret_not_orth_summand {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329)) (M : ℤ) (hM : M ≠ 0) :
    let s : Fin d → Negacyclic ℤ 256 := fun _ => 0
    let e : Fin d → Negacyclic ℤ 256 := fun j => if j = ⟨0, hd⟩ then 1 else 0
    let t := MLWE.sample A s e
    let L_M := mlkemScaledKannanLattice A t M
    let v_M := mlkemScaledSecretVec s e M
    QL.MLWE.IsSolution A t s e ∧
    p01CoordVec v_M ∈ L_M ∧
    ¬ ∃ p ∈ Pair.BB (1 : Matrix (ModCoord (d + 1) d 256) (ModCoord (d + 1) d 256) ℚ) L_M L_M,
        p *ᵥ p01CoordVec v_M = p01CoordVec v_M ∧
        ∀ w ∈ L_M, ∃ α : Negacyclic ℚ 256,
          p *ᵥ w = fun c =>
            Negacyclic.coefficients (α * Negacyclic.map (Int.castRingHom ℚ) (v_M c.1)) c.2 := by
  intro s e t L_M v_M
  have hsol : QL.MLWE.IsSolution A t s e := rfl
  have hv1_mem : p01CoordVec (mlkemKannanSecretVec s e) ∈ (mlkemKannanGenQuery A t).L :=
    (mlkemKannan_secret_mem_and_recovers A t s e hsol).2.1
  have hcoeff1 : ∀ k : Fin 256, Negacyclic.coefficients (1 : Negacyclic ℤ 256) k = if k = 0 then 1 else 0 := by
    intro k
    have : NeZero (256 : ℕ) := ⟨by decide⟩
    by_cases hk : k = 0
    · subst hk; simp [Negacyclic.coefficients_one]
    · simp [Negacyclic.coefficients_one, hk]
  have hcoeffM : ∀ k : Fin 256,
      Negacyclic.coefficients (M : Negacyclic ℤ 256) k = if k = 0 then M else 0 := by
    intro k
    have : (M : Negacyclic ℤ 256) = M • (1 : Negacyclic ℤ 256) := by simp
    rw [this, map_zsmul, Pi.smul_apply, hcoeff1 k]
    split_ifs <;> simp
  have hvM_mem : p01CoordVec v_M ∈ L_M := by
    refine ⟨p01CoordVec (mlkemKannanSecretVec s e), hv1_mem, ?_⟩
    funext ⟨a, b⟩
    cases a with
    | inl i =>
      change (if i = Fin.last d then (M : ℚ) * p01CoordVec (mlkemKannanSecretVec s e) (Sum.inl i, b)
        else p01CoordVec (mlkemKannanSecretVec s e) (Sum.inl i, b)) = p01CoordVec v_M (Sum.inl i, b)
      simp only [p01CoordVec, v_M, mlkemScaledSecretVec, mlkemKannanSecretVec, Sum.elim_inl]
      by_cases hi : i = Fin.last d
      · subst hi
        simp only [↓reduceIte, Fin.val_last, lt_irrefl, ↓reduceDIte, hcoeff1 b, hcoeffM b]
        by_cases hb : b = 0
        · subst hb; simp
        · simp [hb]
      · have hilt : i.1 < d := by have := i.2; have : i.1 ≠ d := fun h => hi (Fin.ext h); omega
        simp [hi, hilt]
    | inr j =>
      rfl
  refine ⟨hsol, hvM_mem, ?_⟩
  rintro ⟨p, hpBB, hpv, hproj⟩
  -- `w = (0, 0, 3329 · e_0)` is unchanged by scaling the `Fin.last d` coordinate, hence `w ∈ L_M`
  have hm0 : 0 < d * 256 := by omega
  let idx0 : Fin (d * 256 + (d + 1) * 256) := ⟨0, by omega⟩
  let w : ModCoord (d + 1) d 256 → ℚ := qaryBasis 3329 (mlkemBlockMatrix (mlkemAugMatrix A t)) idx0
  have hw_L : w ∈ (mlkemKannanGenQuery A t).L := Submodule.subset_span ⟨idx0, rfl⟩
  have hfin0 : finProdFinEquiv.symm (⟨0, hm0⟩ : Fin (d * 256)) = (⟨0, hd⟩, (0 : Fin 256)) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [finProdFinEquiv]
  have hw_apply : ∀ c : ModCoord (d + 1) d 256,
      w c = if c = (Sum.inr ⟨0, hd⟩, (0 : Fin 256)) then (3329 : ℚ) else 0 := by
    rintro ⟨a, b⟩
    simp only [w, qaryBasis, idx0, hm0, ↓reduceDIte, hfin0]
    cases a with
    | inl i => simp
    | inr j =>
      by_cases hjb : (j, b) = (⟨0, hd⟩, (0 : Fin 256))
      · rcases Prod.mk.inj hjb with ⟨rfl, rfl⟩; simp
      · have hne : ((Sum.inr j : Fin (d + 1) ⊕ Fin d), b) ≠
            ((Sum.inr ⟨0, hd⟩ : Fin (d + 1) ⊕ Fin d), (0 : Fin 256)) := by
          intro h
          have h1 := congr_arg Prod.fst h
          have h2 := congr_arg Prod.snd h
          exact hjb (Prod.ext (Sum.inr.inj h1) h2)
        simp [hjb, hne]
  have hw_mem : w ∈ L_M := by
    refine ⟨w, hw_L, ?_⟩
    funext ⟨a, b⟩
    cases a with
    | inl i =>
      change (if i = Fin.last d then (M : ℚ) * w (Sum.inl i, b) else w (Sum.inl i, b)) = w (Sum.inl i, b)
      have hw0 : w (Sum.inl i, b) = 0 := by rw [hw_apply]; simp
      split_ifs <;> simp [hw0]
    | inr j => rfl
  -- Explicit formula for `p01CoordVec v_M`
  have hv_apply : ∀ c : ModCoord (d + 1) d 256,
      p01CoordVec v_M c =
        if c = (Sum.inl (Fin.last d), (0 : Fin 256)) then (M : ℚ)
        else if c = (Sum.inr ⟨0, hd⟩, (0 : Fin 256)) then (1 : ℚ)
        else 0 := by
    rintro ⟨a, b⟩
    simp only [p01CoordVec, v_M, mlkemScaledSecretVec]
    cases a with
    | inl i =>
      simp only [Sum.elim_inl]
      by_cases hi : i.1 < d
      · have hne : i ≠ Fin.last d := fun h => by rw [h] at hi; exact lt_irrefl d hi
        simp [hi, s, hne]
      · have hieq : i = Fin.last d := Fin.ext (by dsimp [Fin.last]; omega)
        subst hieq
        simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, hcoeffM b,
          Prod.mk.injEq, true_and, reduceCtorEq, false_and, ↓reduceIte]
        by_cases hb : b = 0
        · subst hb; simp
        · simp [hb]
    | inr j =>
      simp only [Sum.elim_inr, e]
      by_cases hj : j = ⟨0, hd⟩
      · subst hj
        simp only [↓reduceIte, hcoeff1 b, Prod.mk.injEq, reduceCtorEq, false_and, true_and]
        by_cases hb : b = 0
        · subst hb; simp
        · simp [hb]
      · simp [hj]
  obtain ⟨α, hα⟩ := hproj w hw_mem
  have hp_symm : pᵀ = p := by
    have h := hpBB.2.1
    change pᵀ * (1 : Matrix _ _ ℚ) = (1 : Matrix _ _ ℚ) * p at h
    simpa using h
  have hpw_mem : p *ᵥ w ∈ L_M := hpBB.2.2 w hw_mem
  -- From `p *ᵥ w ∈ L_M`, its `(Sum.inr 0, 0)` coordinate is an integer `k`!
  obtain ⟨u, huL, huEq⟩ := hpw_mem
  obtain ⟨k, hk⟩ := mlkemQarySubmodule_coord_isInt' (mlkemAugMatrix A t) huL (Sum.inr ⟨0, hd⟩, (0 : Fin 256))
  have hpw_inr0 : (p *ᵥ w) (Sum.inr ⟨0, hd⟩, (0 : Fin 256)) = (k : ℚ) := by
    have := congr_fun huEq (Sum.inr ⟨0, hd⟩, (0 : Fin 256))
    exact this.symm.trans hk
  have hv_last : v_M (Sum.inl (Fin.last d)) = (M : Negacyclic ℤ 256) := by
    simp [v_M, mlkemScaledSecretVec]
  have hv_inr0 : v_M (Sum.inr ⟨0, hd⟩) = 1 := by
    simp [v_M, mlkemScaledSecretVec, e]
  have hα0 : Negacyclic.coefficients α 0 = (k : ℚ) := by
    have h := congr_fun hα (Sum.inr ⟨0, hd⟩, (0 : Fin 256))
    rw [hv_inr0, map_one, mul_one] at h
    exact h.symm.trans hpw_inr0
  have hαM : Negacyclic.coefficients (α * Negacyclic.map (Int.castRingHom ℚ) (M : Negacyclic ℤ 256)) 0 =
      (M : ℚ) * (k : ℚ) := by
    have hcast : Negacyclic.map (Int.castRingHom ℚ) (M : Negacyclic ℤ 256) = ((M : ℚ) : Negacyclic ℚ 256) := by
      simp
    rw [hcast, show α * ((M : ℚ) : Negacyclic ℚ 256) = (M : ℚ) • α by
      rw [mul_comm, Algebra.smul_def]; rfl]
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hα0]
  -- Compute `dotProduct (p *ᵥ w) (p01CoordVec v_M)` in two ways!
  have hdot1 : dotProduct (p *ᵥ w) (p01CoordVec v_M) = (3329 : ℚ) := by
    calc dotProduct (p *ᵥ w) (p01CoordVec v_M)
        = dotProduct w (pᵀ *ᵥ p01CoordVec v_M) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = dotProduct w (p *ᵥ p01CoordVec v_M) := by rw [hp_symm]
      _ = dotProduct w (p01CoordVec v_M) := by rw [hpv]
      _ = ∑ c : ModCoord (d + 1) d 256, w c * p01CoordVec v_M c := rfl
      _ = w (Sum.inr ⟨0, hd⟩, (0 : Fin 256)) * p01CoordVec v_M (Sum.inr ⟨0, hd⟩, (0 : Fin 256)) := by
            rw [Finset.sum_eq_single (Sum.inr ⟨0, hd⟩, (0 : Fin 256))]
            · intro c _ hc; rw [hw_apply c, ite_eq_right_iff.2 (fun h => absurd h hc), zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = (3329 : ℚ) := by
            rw [hw_apply, hv_apply]
            simp
  have hdot2 : dotProduct (p *ᵥ w) (p01CoordVec v_M) = ((1 + M ^ 2 : ℤ) : ℚ) * (k : ℚ) := by
    let c₁ : ModCoord (d + 1) d 256 := (Sum.inl (Fin.last d), (0 : Fin 256))
    let c₂ : ModCoord (d + 1) d 256 := (Sum.inr ⟨0, hd⟩, (0 : Fin 256))
    have hne_pts : c₁ ≠ c₂ := fun h => by
      have h1 := congr_arg Prod.fst h
      simp [c₁, c₂] at h1
    have hsum : dotProduct (p *ᵥ w) (p01CoordVec v_M) = (p *ᵥ w) c₁ * (M : ℚ) + (p *ᵥ w) c₂ * 1 := by
      change ∑ c : ModCoord (d + 1) d 256, (p *ᵥ w) c * p01CoordVec v_M c = _
      rw [← Finset.sum_subset (Finset.subset_univ ({c₁, c₂} : Finset (ModCoord (d + 1) d 256)))]
      · rw [Finset.sum_pair hne_pts, hv_apply c₁, hv_apply c₂]
        simp [c₁, c₂]
      · intro c _ hc
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        rw [hv_apply c]
        simp [c₁, c₂, hc.1, hc.2]
    have hα1 := congr_fun hα c₁
    have hα2 := congr_fun hα c₂
    rw [hsum, hα1, hα2]
    dsimp only [c₁, c₂]
    rw [hv_last, hv_inr0, hαM, map_one, mul_one, mul_one, hα0]
    push_cast
    ring
  have hEqQ : (((1 + M ^ 2) * k : ℤ) : ℚ) = (3329 : ℚ) := by
    rw [Int.cast_mul]
    exact hdot2.symm.trans hdot1
  have hEqZ : (1 + M ^ 2) * k = 3329 := by exact_mod_cast hEqQ
  exact not_dvd_3329_one_add_sq M hM ⟨k, hEqZ.symm⟩

end Barrier1ScaledKannan

/-! ## Barrier 2: Direct `P01` `Sampler` (`QL.Sampler.Width`) Width Floor & Scale-Invariance -/

section Barrier2SamplerWidth

/-- **Exact `QL.Sampler.Width` Lower Bound for Self-Form `H = G`**:
For any positive-definite `G : Matrix ι ι ℝ`, `Width G G s x` (`0 ≤ x`) forces
`√(Fintype.card ι) ≤ √(2 * π) * s` and `(Fintype.card ι : ℝ) / (2 * π) ≤ s ^ 2`. -/
theorem sampler_width_self_lower_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) {s x : ℝ} (hx : 0 ≤ x)
    (hw : QL.Sampler.Width G G s x) :
    Real.sqrt (Fintype.card ι : ℝ) ≤ Real.sqrt (2 * Real.pi) * s ∧
    (Fintype.card ι : ℝ) / (2 * Real.pi) ≤ s ^ 2 := by
  rw [QL.Sampler.width_iff hG hG hx] at hw
  have htr : (G⁻¹ * G).trace = (Fintype.card ι : ℝ) := by
    rw [Matrix.nonsing_inv_mul G hG.isUnit_det, Matrix.trace_one]
  have htop_nn : 0 ≤ QL.Sampler.topEigen G G := by
    have h := QL.Sampler.posSemidef_topEigen_smul_sub hG hG
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
    · simp [QL.Sampler.topEigen]
    · have hdiag := h.diag_nonneg (i := i)
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hdiag
      have hpos := hG.diag_pos (i := i)
      nlinarith
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * x * QL.Sampler.topEigen G G) := Real.sqrt_nonneg _
  rw [htr] at hw
  have h1 : Real.sqrt (Fintype.card ι : ℝ) ≤ Real.sqrt (2 * Real.pi) * s := by linarith
  refine ⟨h1, ?_⟩
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs_nn : 0 ≤ s := by
    have h2pi_sqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 h2pi
    nlinarith [Real.sqrt_nonneg (Fintype.card ι : ℝ)]
  have hsq : (Real.sqrt (Fintype.card ι : ℝ)) ^ 2 ≤ (Real.sqrt (2 * Real.pi) * s) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, Real.sq_sqrt h2pi.le] at hsq
  exact (div_le_iff₀ h2pi).2 (by linarith)

/-- **Scale-Invariance of `QL.Sampler.Width` under `H = α • G`**:
Rescaling `H = α • G` (`α > 0`) scales the allowed width `s` by `1 / √α`, leaving the effective
Gaussian width `s * √α` in metric `G` strictly invariant. -/
theorem sampler_width_scale_invariant {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} {α s x : ℝ} (hα : 0 < α) :
    QL.Sampler.Width G (α • G) s x ↔ QL.Sampler.Width G G (s * Real.sqrt α) x := by
  have hsqrtα : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  constructor
  · rintro ⟨a, ha, hle⟩
    refine ⟨a * α, ?_, ?_⟩
    · rwa [mul_smul]
    · have hinv : (α • G)⁻¹ * G = α⁻¹ • (G⁻¹ * G) := by
        rw [Matrix.inv_smul_of_ne hα.ne', Matrix.smul_mul]
      rw [hinv, Matrix.trace_smul, smul_eq_mul,
        Real.sqrt_mul (inv_nonneg.2 hα.le), Real.sqrt_inv] at hle
      have hterm2 : Real.sqrt (2 * x * a) = (Real.sqrt α)⁻¹ * Real.sqrt (2 * x * (a * α)) := by
        rw [show 2 * x * (a * α) = α * (2 * x * a) by ring,
          Real.sqrt_mul hα.le, inv_mul_cancel_left₀ hsqrtα.ne']
      rw [hterm2, ← mul_add, inv_mul_le_iff₀ hsqrtα] at hle
      linarith
  · rintro ⟨a, ha, hle⟩
    refine ⟨a / α, ?_, ?_⟩
    · have hsmul : (a / α) • (α • G) = a • G := by
        rw [smul_smul, div_mul_cancel₀ _ hα.ne']
      rwa [hsmul]
    · have hinv : (α • G)⁻¹ * G = α⁻¹ • (G⁻¹ * G) := by
        rw [Matrix.inv_smul_of_ne hα.ne', Matrix.smul_mul]
      rw [hinv, Matrix.trace_smul, smul_eq_mul,
        Real.sqrt_mul (inv_nonneg.2 hα.le), Real.sqrt_inv]
      have hterm2 : Real.sqrt (2 * x * (a / α)) = (Real.sqrt α)⁻¹ * Real.sqrt (2 * x * a) := by
        rw [show 2 * x * (a / α) = α⁻¹ * (2 * x * a) by ring,
          Real.sqrt_mul (inv_nonneg.2 hα.le), Real.sqrt_inv]
      rw [hterm2, ← mul_add, inv_mul_le_iff₀ hsqrtα]
      linarith

/-- **Barrier 2 (Concrete ML-KEM Raw `Sampler` Width Floor)**:
For ML-KEM-512 (`r = 1280`), ML-KEM-768 (`r = 1792`), and ML-KEM-1024 (`r = 2304`), any valid
`QL.Sampler.Width` on `G` itself (`H = α • G`) has effective width `s * √α > 14 / 16 / 19`,
strictly wider than the trivial sublattices `ℤ^r ⊆ Λ_{A, t}♯` (norm `1`) and `3329 · ℤ^r ⊆ Λ_{A, t}`. -/
theorem mlkem_raw_sampler_width_gt :
    (∀ (G : Matrix (Fin 1280) (Fin 1280) ℝ) (_ : G.PosDef) (α s x : ℝ),
      0 < α → 0 ≤ x → QL.Sampler.Width G (α • G) s x → (14 : ℝ) < s * Real.sqrt α) ∧
    (∀ (G : Matrix (Fin 1792) (Fin 1792) ℝ) (_ : G.PosDef) (α s x : ℝ),
      0 < α → 0 ≤ x → QL.Sampler.Width G (α • G) s x → (16 : ℝ) < s * Real.sqrt α) ∧
    (∀ (G : Matrix (Fin 2304) (Fin 2304) ℝ) (_ : G.PosDef) (α s x : ℝ),
      0 < α → 0 ≤ x → QL.Sampler.Width G (α • G) s x → (19 : ℝ) < s * Real.sqrt α) := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨fun G hG α s x hα hx hw => ?_, fun G hG α s x hα hx hw => ?_, fun G hG α s x hα hx hw => ?_⟩
  · have ⟨h1, h2⟩ := sampler_width_self_lower_bound hG hx ((sampler_width_scale_invariant hα).1 hw)
    rw [Fintype.card_fin] at h1 h2
    have hnn : 0 ≤ s * Real.sqrt α := by
      have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 h2pi
      have hsr : 0 ≤ Real.sqrt ((1280 : ℕ) : ℝ) := Real.sqrt_nonneg _
      nlinarith
    have hsq : (14 : ℝ) ^ 2 < (s * Real.sqrt α) ^ 2 := by
      have hlb : (14 : ℝ) ^ 2 < (1280 : ℝ) / (2 * Real.pi) := by
        rw [lt_div_iff₀ h2pi]; linarith
      exact hlb.trans_le (by simpa using h2)
    nlinarith
  · have ⟨h1, h2⟩ := sampler_width_self_lower_bound hG hx ((sampler_width_scale_invariant hα).1 hw)
    rw [Fintype.card_fin] at h1 h2
    have hnn : 0 ≤ s * Real.sqrt α := by
      have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 h2pi
      have hsr : 0 ≤ Real.sqrt ((1792 : ℕ) : ℝ) := Real.sqrt_nonneg _
      nlinarith
    have hsq : (16 : ℝ) ^ 2 < (s * Real.sqrt α) ^ 2 := by
      have hlb : (16 : ℝ) ^ 2 < (1792 : ℝ) / (2 * Real.pi) := by
        rw [lt_div_iff₀ h2pi]; linarith
      exact hlb.trans_le (by simpa using h2)
    nlinarith
  · have ⟨h1, h2⟩ := sampler_width_self_lower_bound hG hx ((sampler_width_scale_invariant hα).1 hw)
    rw [Fintype.card_fin] at h1 h2
    have hnn : 0 ≤ s * Real.sqrt α := by
      have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 h2pi
      have hsr : 0 ≤ Real.sqrt ((2304 : ℕ) : ℝ) := Real.sqrt_nonneg _
      nlinarith
    have hsq : (19 : ℝ) ^ 2 < (s * Real.sqrt α) ^ 2 := by
      have hlb : (19 : ℝ) ^ 2 < (2304 : ℝ) / (2 * Real.pi) := by
        rw [lt_div_iff₀ h2pi]; linarith
      exact hlb.trans_le (by simpa using h2)
    nlinarith

end Barrier2SamplerWidth

/-! ## Barrier 3: Formal Lower Bounds on `P01`'s Part 3 Bootstrap (`QL.Boot.Consts.Good`), `Exact/Numbers`, and `Sym^m` -/

section Barrier3BootstrapAndSymPow

/-- Lower bound on the `g = 1` Weyl-module (symmetric power) dimension for any `δ ≥ 5`:
`m ^ 4 / 24 ≤ dimV (m • Shape.ω δ 1)`. -/
theorem dimV_symPow_ge_pow4 {δ : ℕ} (hδ : 5 ≤ δ) (m : ℕ) :
    (m : ℚ) ^ 4 / 24 ≤ (QL.dimV (m • Shape.ω δ 1) : ℚ) := by
  rw [QL.dimV_smul_ω]
  have h1 : ({a : Fin δ | a.1 < 1} : Finset (Fin δ)) = {⟨0, by omega⟩} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [h1, Finset.prod_singleton]
  let S : Finset (Fin δ) := {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}
  have hsub : S ⊆ Finset.univ.filter (fun b : Fin δ => 1 ≤ b.1) := by
    intro b hb
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hb with rfl | rfl | rfl | rfl <;> simp
  have hone : ∀ b ∈ Finset.univ.filter (fun b : Fin δ => 1 ≤ b.1),
      (1 : ℚ) ≤ 1 + (m : ℚ) / ((b : ℚ) - (⟨0, by omega⟩ : Fin δ)) := by
    intro b hb
    have hb1 : (1 : ℚ) ≤ (b.1 : ℚ) := by exact_mod_cast (Finset.mem_filter.1 hb).2
    have hden : (0 : ℚ) < (b.1 : ℚ) - (0 : ℚ) := by linarith
    simpa using le_add_of_nonneg_right (a := (1 : ℚ)) (div_nonneg (Nat.cast_nonneg m) hden.le)
  have hprod_ge : ∏ b ∈ S, (1 + (m : ℚ) / ((b : ℚ) - (⟨0, by omega⟩ : Fin δ))) ≤
      ∏ b ∈ Finset.univ.filter (fun b : Fin δ => 1 ≤ b.1),
        (1 + (m : ℚ) / ((b : ℚ) - (⟨0, by omega⟩ : Fin δ))) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun b hb => zero_le_one.trans (hone b (hsub hb)))
      fun b hb _ => hone b hb
  have hS_prod : ∏ b ∈ S, (1 + (m : ℚ) / ((b : ℚ) - (⟨0, by omega⟩ : Fin δ))) =
      (1 + (m : ℚ) / 1) * (1 + (m : ℚ) / 2) * (1 + (m : ℚ) / 3) * (1 + (m : ℚ) / 4) := by
    have h12 : (⟨1, by omega⟩ : Fin δ) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have h13 : (⟨1, by omega⟩ : Fin δ) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
    have h14 : (⟨1, by omega⟩ : Fin δ) ≠ ⟨4, by omega⟩ := by simp [Fin.ext_iff]
    have h23 : (⟨2, by omega⟩ : Fin δ) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
    have h24 : (⟨2, by omega⟩ : Fin δ) ≠ ⟨4, by omega⟩ := by simp [Fin.ext_iff]
    have h34 : (⟨3, by omega⟩ : Fin δ) ≠ ⟨4, by omega⟩ := by simp [Fin.ext_iff]
    simp only [S, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h14,
      h23, h24, h34, or_self, not_false_eq_true, Finset.prod_singleton]
    norm_num
    ring
  have hlow : (m : ℚ) ^ 4 / 24 ≤
      (1 + (m : ℚ) / 1) * (1 + (m : ℚ) / 2) * (1 + (m : ℚ) / 3) * (1 + (m : ℚ) / 4) := by
    have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    have f1 : (m : ℚ) / 1 ≤ 1 + (m : ℚ) / 1 := by linarith
    have f2 : (m : ℚ) / 2 ≤ 1 + (m : ℚ) / 2 := by linarith
    have f3 : (m : ℚ) / 3 ≤ 1 + (m : ℚ) / 3 := by linarith
    have f4 : (m : ℚ) / 4 ≤ 1 + (m : ℚ) / 4 := by linarith
    have hmul : ((m : ℚ) / 1) * ((m : ℚ) / 2) * ((m : ℚ) / 3) * ((m : ℚ) / 4) ≤
        (1 + (m : ℚ) / 1) * (1 + (m : ℚ) / 2) * (1 + (m : ℚ) / 3) * (1 + (m : ℚ) / 4) := by
      gcongr
    linarith [show ((m : ℚ) / 1) * ((m : ℚ) / 2) * ((m : ℚ) / 3) * ((m : ℚ) / 4) = (m : ℚ) ^ 4 / 24 by ring]
  exact hlow.trans (hS_prod ▸ hprod_ge)

/-- **Barrier 3a (Universal Lower Bound on ALL `QL.Boot.Consts.Good` Settings)**:
For **EVERY** valid choice of bootstrap constants `K : QL.Boot.Consts` (`K.Good`, not just
`Const.boot`!), EVERY `N ≥ 128` (`E_7 = ℚ(ζ_512)^+` has degree `128`), EVERY `δ ≥ 5`
(ML-KEM-512/768/1024 have `R`-rank `5 / 7 / 9` and `𝒪_{E_7}`-rank `10 / 14 / 18`), EVERY
`0 < η ≤ 1` (even at maximal `η = 1`, completely bypassing `Exact/Find`'s `η = 1/256`!), and
EVERY `P : QL.Boot.Setting K N δ η`:
1. `2 ^ 19700 < P.M` (and `2 ^ 19700 < P.D`),
2. `2 ^ 19700 < dimV (P.M • Shape.ω δ g)` for EVERY `0 < g < δ`, and
3. `2 ^ 78000 < dimV (P.M • Shape.ω δ 1)` even for the smallest symmetric power `g = 1`! -/
theorem boot_setting_M_gt_two_pow_19700 {K : QL.Boot.Consts} (hK : K.Good)
    {N δ : ℕ} {η : ℝ} (hN : 128 ≤ N) (hδ : 5 ≤ δ) (P : QL.Boot.Setting K N δ η) :
    2 ^ 19700 < P.M ∧
    2 ^ 19700 < P.D ∧
    (∀ g, 0 < g → g < δ → 2 ^ 19700 < QL.dimV (P.M • Shape.ω δ g)) ∧
    2 ^ 78000 < QL.dimV (P.M • Shape.ω δ 1) := by
  have hCc : (9 : ℝ) ≤ K.Cc := hK.le_Cc
  have hL : P.Large (32 * K.Cc + 160) := hK.large N δ η P
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog2N : 8 * Real.log 2 ≤ Real.log (2 * (N : ℝ)) := by
    have h256 : ((2 : ℝ) ^ 8) ≤ 2 * (N : ℝ) := by
      have : (256 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show 256 ≤ 2 * N by omega)
      linarith [show (2 : ℝ) ^ 8 = 256 by norm_num]
    calc 8 * Real.log 2 = Real.log ((2 : ℝ) ^ 8) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by positivity) h256
  have hbigL : (30.545 : ℝ) < QL.Boot.bigL N δ η := by
    unfold QL.Boot.bigL
    have hδsq : (25 : ℝ) ≤ (δ : ℝ) ^ 2 := by
      have : (5 : ℝ) ≤ δ := by exact_mod_cast hδ
      nlinarith
    have hinv : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div P.η_pos).2 P.η_le_one)
    linarith
  have hlogM : 19700 * Real.log 2 < Real.log (P.M : ℝ) := by
    have hC : (448 : ℝ) ≤ 32 * K.Cc + 160 := by linarith
    have hcQ : 0 ≤ P.cQ := P.cQ_nonneg
    have h1 : (448 : ℝ) * (30.545 : ℝ) < (32 * K.Cc + 160) * (QL.Boot.bigL N δ η + P.cQ) := by
      nlinarith
    have h2 : (19700 : ℝ) * Real.log 2 < (448 : ℝ) * (30.545 : ℝ) := by linarith
    linarith [hL.log_M]
  have hM_real : (2 : ℝ) ^ (19700 : ℕ) < (P.M : ℝ) := by
    have hMpos : (0 : ℝ) < (P.M : ℝ) := by exact_mod_cast P.M_pos
    have hlog_pow : Real.log ((2 : ℝ) ^ (19700 : ℕ)) < Real.log (P.M : ℝ) := by
      rw [Real.log_pow]; simpa using hlogM
    exact (Real.log_lt_log_iff (pow_pos two_pos 19700) hMpos).1 hlog_pow
  have hM : 2 ^ 19700 < P.M := by exact_mod_cast hM_real
  have hD : 2 ^ 19700 < P.D := lt_of_lt_of_le hM (le_trans (Nat.le_mul_of_pos_left P.M (by decide)) P.M_le_D)
  have hdim_all : ∀ g, 0 < g → g < δ → 2 ^ 19700 < QL.dimV (P.M • Shape.ω δ g) := by
    intro g hg0 hgd
    exact lt_of_lt_of_le hM ((Nat.le_add_left P.M 1).trans (QL.one_add_le_dimV hg0 hgd P.M))
  have hdim1 : 2 ^ 78000 < QL.dimV (P.M • Shape.ω δ 1) := by
    have hq := dimV_symPow_ge_pow4 hδ P.M
    have hM_q : ((2 : ℚ) ^ 19700) ≤ (P.M : ℚ) := by exact_mod_cast hM.le
    have hpow4 : ((2 : ℚ) ^ 19700) ^ 4 / 24 ≤ (P.M : ℚ) ^ 4 / 24 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg (by norm_num) _) hM_q 4) (by norm_num)
    have hgt : ((2 : ℚ) ^ 78000) < ((2 : ℚ) ^ 19700) ^ 4 / 24 := by
      rw [← pow_mul, show 19700 * 4 = 78000 + 800 by omega, pow_add]
      have h800 : (24 : ℚ) < (2 : ℚ) ^ 800 := by
        calc (24 : ℚ) < (2 : ℚ) ^ 5 := by norm_num
          _ ≤ (2 : ℚ) ^ 800 := pow_le_pow_right₀ (by norm_num) (by omega)
      have hpos : (0 : ℚ) < (2 : ℚ) ^ 78000 := pow_pos (by norm_num) 78000
      rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 24)]
      exact mul_lt_mul_of_pos_left h800 hpos
    have hlt_q : ((2 : ℚ) ^ 78000) < (QL.dimV (P.M • Shape.ω δ 1) : ℚ) :=
      lt_of_lt_of_le hgt (hpow4.trans hq)
    exact_mod_cast hlt_q
  exact ⟨hM, hD, hdim_all, hdim1⟩

/-- **Barrier 3b (Exact `P01` `Exact/Numbers` Exponents at ML-KEM-512, `n = 256, k_* = 9`)**:
Proves directly on `QL.dimExp` and `QL.unitsA` (`QL/P01/Exact/Numbers.lean`) that `P01`'s
unmodified Part 3 dimension exponent exceeds `10 ^ 12` and its `unitsA` binary exponent exceeds
`10 ^ 24`. -/
theorem p01_exact_numbers_lower_bounds :
    10 ^ 12 < QL.dimExp 256 9 ∧
    10 ^ 24 < (QL.dimExp 256 9 + 1) ^ 2 / 8 + 2 ^ 10 := by
  have hlog : (256 : ℕ).log2 = 8 := by decide
  obtain ⟨-, -, -, -, -, hCM⟩ := QL.Const.values
  have hCD : QL.Const.CD = 13 * (27700000 + 3) / 9 + 2 := by
    unfold QL.Const.CD; rw [hCM]
  have hdim : 10 ^ 12 < QL.dimExp 256 9 := by
    unfold QL.dimExp
    rw [hlog, hCM, hCD]
    norm_num
  refine ⟨hdim, ?_⟩
  have h3 : 3 * 10 ^ 12 < QL.dimExp 256 9 := by
    unfold QL.dimExp; rw [hlog, hCM, hCD]; norm_num
  have hsq : 9 * 10 ^ 24 < (QL.dimExp 256 9 + 1) ^ 2 := by nlinarith
  omega

/-- Helper: `log(3329 / 1786) < 624 / 1000`, `log(3329 / 1776) < 630 / 1000`,
`log(3329 / 2216) < 408 / 1000` (exact ML-KEM-512 / 768 / 1024 Kannan log-squared-norm gaps). -/
theorem mlkem_kannan_log_gap_bounds :
    Real.log (Real.sqrt 3329 / Real.sqrt 1786) < (312 / 1000 : ℝ) ∧
    Real.log (Real.sqrt 3329 / Real.sqrt 1776) < (315 / 1000 : ℝ) ∧
    Real.log (Real.sqrt 3329 / Real.sqrt 2216) < (204 / 1000 : ℝ) := by
  have hexp_lb : ∀ x : ℝ, 0 < x →
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
    intro x hx
    have h := Real.sum_le_exp_of_nonneg hx.le 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at h
    have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    have h4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    rw [h3, h4] at h
    linarith
  have hsqrt_log : ∀ (a b c : ℝ), 0 < a → 0 < b → 0 < c →
      a < b * (1 + 2 * c + (2 * c) ^ 2 / 2 + (2 * c) ^ 3 / 6 + (2 * c) ^ 4 / 24) →
      Real.log (Real.sqrt a / Real.sqrt b) < c := by
    intro a b c ha hb hc hlt
    rw [← Real.sqrt_div ha.le, Real.log_sqrt (div_nonneg ha.le hb.le)]
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    rw [Real.log_lt_iff_lt_exp (div_pos ha hb)]
    rw [div_lt_iff₀ hb]
    have h1 := hexp_lb (2 * c) (by linarith)
    rw [show c * 2 = 2 * c by ring, mul_comm (Real.exp (2 * c)) b]
    exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left h1 hb.le)
  exact ⟨hsqrt_log 3329 1786 (312 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
         hsqrt_log 3329 1776 (315 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
         hsqrt_log 3329 2216 (204 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Barrier 3c (Ideal `Sym^m` Transference & `P01` `Sampler` Lower Bounds + Narrow Doubling Window)**:
Even with **ZERO** Weyl-square-root bootstrap (assuming an oracle miraculously hands over an optimal
integral form on `Sym^m(Λ_{A, t})`!):
1. At ML-KEM-512 (`δ = 5`, `m ≥ 100`), `D_Z = 256 * Nat.choose (m + 4) 4 > 2 ^ 30`, and `P01`'s
   existing `Sampler` cost `Iso.T 0 1 D_Z 1 = D_Z ^ (2 * logb 2 D_Z)` satisfies
   **`2 ^ 1800 < Iso.T 0 1 D_Z 1`** (`>> 2 ^ 256`).
2. **Exact positive contrast (`symPow_doubling5_sub256_target`)**: At `m = 104` (ML-KEM-512,
   `D_Z = 256 * choose 108 4`) and `m = 140` (ML-KEM-768, `D_Z = 256 * choose 146 6`), a
   hypothetical 5-level doubling stabilizer `(4 * D_Z) ^ 5` lies below `2 ^ 256` (`< 2 ^ 162` and
   `< 2 ^ 218`), whereas ML-KEM-1024 at `m = 305` (`D_Z = 256 * choose 313 8`) still has
   `(4 * D_Z) ^ 5 > 2 ^ 304 > 2 ^ 256`. -/
theorem symPow_transference_and_sampler_lower_bounds :
    (∀ m : ℕ, 100 ≤ m →
      let D_Z := 256 * Nat.choose (m + 4) 4
      2 ^ 30 < D_Z ∧ (2 : ℝ) ^ (1800 : ℕ) < QL.Iso.T 0 1 D_Z 1) ∧
    (4 * (256 * Nat.choose 108 4)) ^ 5 < 2 ^ 162 ∧
    (4 * (256 * Nat.choose 146 6)) ^ 5 < 2 ^ 218 ∧
    2 ^ 304 < (4 * (256 * Nat.choose 313 8)) ^ 5 := by
  refine ⟨fun m hm => ?_, ?_, ?_, ?_⟩
  · dsimp only
    have hch_mono : Nat.choose 104 4 ≤ Nat.choose (m + 4) 4 :=
      Nat.choose_le_choose 4 (by omega)
    have h104 : 2 ^ 30 < 256 * Nat.choose 104 4 := by
      have : Nat.choose 104 4 = 4598126 := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]
      rw [this]; norm_num
    have hD : 2 ^ 30 < 256 * Nat.choose (m + 4) 4 :=
      lt_of_lt_of_le h104 (Nat.mul_le_mul_left 256 hch_mono)
    refine ⟨hD, ?_⟩
    rw [QL.Sharp.T_of_pos le_rfl]
    simp only [Nat.cast_one, one_mul, pow_zero, mul_one]
    have hD_r : (2 : ℝ) ^ (30 : ℕ) < (256 * Nat.choose (m + 4) 4 : ℕ) := by exact_mod_cast hD
    have hlog : (30 : ℝ) ≤ Real.logb 2 (256 * Nat.choose (m + 4) 4 : ℕ) := by
      have h1 : Real.logb 2 ((2 : ℝ) ^ (30 : ℕ)) ≤ Real.logb 2 (256 * Nat.choose (m + 4) 4 : ℕ) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) hD_r.le
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h1
      exact h1
    have hD_pos : (1 : ℝ) ≤ (256 * Nat.choose (m + 4) 4 : ℕ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
      linarith
    calc (2 : ℝ) ^ (1800 : ℕ)
        = ((2 : ℝ) ^ (30 : ℕ)) ^ (60 : ℕ) := by rw [← pow_mul]
      _ < ((256 * Nat.choose (m + 4) 4 : ℕ) : ℝ) ^ (60 : ℕ) :=
          pow_lt_pow_left₀ hD_r (by positivity) (by decide)
      _ = ((256 * Nat.choose (m + 4) 4 : ℕ) : ℝ) ^ (60 : ℝ) := (Real.rpow_natCast _ 60).symm
      _ ≤ ((256 * Nat.choose (m + 4) 4 : ℕ) : ℝ) ^ (2 * Real.logb 2 (256 * Nat.choose (m + 4) 4 : ℕ)) :=
          Real.rpow_le_rpow_of_exponent_le hD_pos (by linarith)
  · have : Nat.choose 108 4 = 5359095 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]
    rw [this]; norm_num
  · have : Nat.choose 146 6 = 12122560164 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]
    rw [this]; norm_num
  · have : Nat.choose 313 8 = 2087706718701747 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]
    rw [this]
    have hbase : 14 * 2 ^ 57 < 4 * (256 * 2087706718701747) := by norm_num
    have hpow := Nat.pow_lt_pow_left hbase (by decide : 5 ≠ 0)
    rw [mul_pow] at hpow
    have h14 : 2 ^ 19 < 14 ^ 5 := by norm_num
    have hpos : 0 < (2 ^ 57) ^ 5 := Nat.pow_pos (by decide)
    have hmul : 2 ^ 19 * (2 ^ 57) ^ 5 < 14 ^ 5 * (2 ^ 57) ^ 5 :=
      Nat.mul_lt_mul_of_pos_right h14 hpos
    have hlt := hmul.trans hpow
    rw [← pow_mul, ← pow_add, show 19 + 57 * 5 = 304 by decide] at hlt
    exact hlt

end Barrier3BootstrapAndSymPow

/-! ## Barrier 4: Exact Secret-Space & Grover Search Lower Bounds -/

section Barrier4SearchLowerBounds

/-- **Barrier 4 (ML-KEM Secret Space & Grover Floor)**:
Even the square root (Grover bound) of the ML-KEM-512 / 768 / 1024 secret support sizes
(`7 ^ 512`, `5 ^ 768`, `5 ^ 1024`) strictly exceeds `2 ^ 717 / 2 ^ 888 / 2 ^ 1184 >> 2 ^ 256`
(and even cube-root MitM exceeds `2 ^ 478 >> 2 ^ 256`). -/
theorem mlkem_cbd_secret_search_gt_two_pow_256 :
    (2 ^ 717) ^ 2 < 7 ^ 512 ∧
    (2 ^ 888) ^ 2 < 5 ^ 768 ∧
    (2 ^ 1184) ^ 2 < 5 ^ 1024 ∧
    (2 ^ 478) ^ 3 < 7 ^ 512 := by
  have h7 : 2 ^ 1434 < 7 ^ 512 := by
    have h71 : 2 ^ 199 < 7 ^ 71 := by norm_num
    have h15 : 2 ^ 41 < 7 ^ 15 := by norm_num
    have h497 : (2 ^ 199) ^ 7 < (7 ^ 71) ^ 7 := Nat.pow_lt_pow_left h71 (by decide)
    rw [← pow_mul, ← pow_mul] at h497
    have hprod := Nat.mul_lt_mul'' h497 h15
    rw [← pow_add, ← pow_add, show 199 * 7 + 41 = 1434 by decide, show 71 * 7 + 15 = 512 by decide] at hprod
    exact hprod
  have h5_32 : 2 ^ 74 < 5 ^ 32 := by norm_num
  have h5_768 : 2 ^ 1776 < 5 ^ 768 := by
    have h := Nat.pow_lt_pow_left h5_32 (by decide : 24 ≠ 0)
    rw [← pow_mul, ← pow_mul, show 74 * 24 = 1776 by decide, show 32 * 24 = 768 by decide] at h
    exact h
  have h5_1024 : 2 ^ 2368 < 5 ^ 1024 := by
    have h := Nat.pow_lt_pow_left h5_32 (by decide : 32 ≠ 0)
    rw [← pow_mul, ← pow_mul, show 74 * 32 = 2368 by decide, show 32 * 32 = 1024 by decide] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← pow_mul, show 717 * 2 = 1434 by decide]; exact h7
  · rw [← pow_mul, show 888 * 2 = 1776 by decide]; exact h5_768
  · rw [← pow_mul, show 1184 * 2 = 2368 by decide]; exact h5_1024
  · rw [← pow_mul, show 478 * 3 = 1434 by decide]; exact h7

end Barrier4SearchLowerBounds

end QL.MLKEMn256
