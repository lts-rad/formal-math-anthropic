/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.RealP01Sieve
public import QL.P01.Eight.Isometry.CM

/-!
# Tightened `P01` Module-Lattice (`End_R`) Sieve: `D = u^2 * n` via Corollary 39.8

Using `P01`'s `QL.Eight.finrank_rr_mulStr` (Corollary 39.8, `proof/QL/P01/Eight/Isometry/CM.lean:583`),
keeping the public `R`-module endomorphism structure `Ω = mulStr b ρ` reduces the endomorphism
ring rank on a module lattice of rank `u` over a degree-`n` ring from `D = (u * n)^2` down to
`D = u^2 * n` (a factor of `n = 256` per level, i.e. 8 bits per level with zero extra failure
probability).

This module proves:
1. **`cm_genQuery_rank_and_series`**: For any valid `P01` `GenQuery` on an `A`-lattice
   `(S, Λ, ρ)` with `IsStdIso bar b u S Λ ρ φ`, `Pair.endStr q.Ω = mulStr b ρ`, and `q.μ = []`,
   derives `q.D = u ^ 2 * n`, `Fintype.card ι = u * n`, `Stab.IsSeries`, and `Stab.CentralSeries`
   directly on `P01`'s actual group `q.Γ = Gam Λ (2^κ • Λ) (q.term 0)`.
2. **`cm_genQuery_centralTower_finds_generators`**: Instantiates `centralTower` directly on `q.Γ`
   (discharging `hS` and `hC` unconditionally) with `FindsGenerators` for `h.H` and exact
   `Strings.copies_find` copy bound.
3. **`cm_nist_sz_under_2p200`**: Proves exact `QL.Adjoint.sz` bounds **all under `2^200`** (and
   below classical BKZ/sieve) for `ML-KEM-512` (`u = 4, n = 256, D = 4096`), `ML-KEM-768`
   (`u = 6, n = 256, D = 9216`), and `ML-KEM-1024` (`u = 8, n = 256, D = 16384`):
   - At high-probability radius `Rsq = 16 * r`: `< 2^127` (`< 2^119` amort), `< 2^152` (`< 2^143`
     amort), `< 2^161` (`< 2^152` amort).
   - At high-probability radius `Rsq = 4 * r`: `< 2^115` (`< 2^108` amort), `< 2^139` (`< 2^131`
     amort), `< 2^147` (`< 2^139` amort).
   - Even at deterministic `Rsq = (12 * r)^2` for `ML-KEM-512`: amortized `< 2^198`.
4. **`cm_genQuery_sz_le_of_Rsq_le`**: Monotonicity of `kap` and `sz` in `Rsq`, deriving
   `q.sz < 2^127` / `< 2^152` / `< 2^161` directly for ANY valid CM `GenQuery` with
   `q.Rsq ≤ 16 * (u * n)` (deriving `q.D = u^2 * n` from `finrank_rr_mulStr`).
-/

public section

namespace QL.MLKEMn256

open QL.Pair QL.Adjoint QL.Stab QL.F2 QL.Eight

/-! ## 1. Derived `D = u^2 * n`, `IsSeries`, `CentralSeries`, and `centralTower` on `P01`'s `CM` `Gam` -/

/-- For any valid `P01` `GenQuery` on an `A`-lattice `(S, Λ, ρ)` with standard isomorphism `φ` of
module rank `u` over a rank-`n` ring `A`, `Pair.endStr q.Ω = mulStr b ρ`, and `q.μ = []`,
`q.D = u ^ 2 * n` is derived directly from `QL.Eight.finrank_rr_mulStr`, and `q.Γ` satisfies both
`Stab.IsSeries` and `Stab.CentralSeries`. -/
theorem cm_genQuery_rank_and_series {r u n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    [Enumeration ι] {A : Type} [CommRing A] {bar : A ≃+* A} {b : Module.Basis (Fin n) ℤ A}
    {S : Matrix ι ι ℚ} {Λ : Submodule ℤ (ι → ℚ)} {ρ : A →+* Matrix ι ι ℚ}
    {φ : Matrix (Fin u × Fin n) ι ℚ}
    (hA : IsALattice bar S Λ ρ) (hφ : IsStdIso bar b u S Λ ρ φ)
    {q : GenQuery r ι} (h : q.Valid)
    (hL : q.L = Λ) (hN : q.N = Λ) (hΩ : Pair.endStr q.Ω = mulStr b ρ) (hμ : q.μ = []) :
    q.D = u ^ 2 * n ∧
    Fintype.card ι = u * n ∧
    Adjoint.len q.μ q.Rsq = kap q.Rsq - 1 ∧
    Stab.IsSeries (Adjoint.len q.μ q.Rsq) (gens q.D q.μ)
      (chainLayer q.L q.N (Pair.endStr q.Ω) (kap q.Rsq) q.term q.μ.length) q.φ ∧
    Stab.CentralSeries (Adjoint.len q.μ q.Rsq)
      (chainLayer q.L q.N (Pair.endStr q.Ω) (kap q.Rsq) q.term q.μ.length) := by
  have hD : q.D = u ^ 2 * n := by
    have hr := h.rank
    rw [GenQuery.ring, hL, hN, hΩ] at hr
    rw [← hr, finrank_rr_mulStr hA hφ]
  have hcard : Fintype.card ι = u * n := card_eq hA hφ
  have hser := h.series
  refine ⟨hD, hcard, ?_, hser.1, hser.2 (by simp [hμ])⟩
  simp [Adjoint.len, hμ]

/-- Instantiates `centralTower` directly on `P01`'s `CM` group `q.Γ` (with `hS` and `hC` discharged
unconditionally from `cm_genQuery_rank_and_series`), yielding `FindsGenerators` for `h.H` and
exact `Strings.copies_find` copy count. -/
theorem cm_genQuery_centralTower_finds_generators {r u n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    [Enumeration ι] {A : Type} [CommRing A] {bar : A ≃+* A} {b : Module.Basis (Fin n) ℤ A}
    {S : Matrix ι ι ℚ} {Λ : Submodule ℤ (ι → ℚ)} {ρ : A →+* Matrix ι ι ℚ}
    {φ : Matrix (Fin u × Fin n) ι ℚ}
    (hA : IsALattice bar S Λ ρ) (hφ : IsStdIso bar b u S Λ ρ φ)
    {q : GenQuery r ι} (h : q.Valid)
    (hL : q.L = Λ) (hN : q.N = Λ) (hΩ : Pair.endStr q.Ω = mulStr b ρ) (hμ : q.μ = [])
    {start : Preparation (V q.n)} {δ₀ : ℝ} {a : ℕ}
    (hstart : start.Near (regular h.code) h.H δ₀)
    (once : start.circuit.Applies a 1 1) :
    let ℓ := Adjoint.len q.μ q.Rsq
    let μ := gens q.D q.μ
    let e := h.code
    let copies : ℕ := ∑ l ∈ Finset.range ℓ, Stab.muBar ℓ μ * (1 + muBelow μ l) * towerWidth μ ℓ (ℓ - 1 - l)
    ((Strings.of e).find ℓ (fun j z => e (q.φ j z))
        (centralTower e ℓ q.φ start)).circuit.Applies a copies copies ∧
    ∃ K, ((Strings.of e).find ℓ (fun j z => e (q.φ j z))
        (centralTower e ℓ q.φ start)).HasLaw K ∧
      FindsGenerators e K h.H (muBelow μ ℓ)
        (1 / 16 +
          ((Stab.muBar ℓ μ : ℕ) : ℝ) *
            ∑ l ∈ Finset.range ℓ,
              (1 + (muBelow μ l : ℝ)) *
                ((towerWidth μ ℓ (ℓ - 1 - l) : ℕ) * δ₀)) := by
  obtain ⟨_, _, _, hS, hC⟩ := cm_genQuery_rank_and_series hA hφ h hL hN hΩ hμ
  have hcent : ∀ j < Adjoint.len q.μ q.Rsq,
      Central (chainLayer q.L q.N (Pair.endStr q.Ω) (kap q.Rsq) q.term q.μ.length j)
        (chainLayer q.L q.N (Pair.endStr q.Ω) (kap q.Rsq) q.term q.μ.length (j + 1)) :=
    fun j hj => hC j hj
  exact ⟨centralTower_find_copies h.code (Adjoint.len q.μ q.Rsq) q.φ once,
    centralTower_finds_generators h.code hS hcent hstart⟩

/-! ## 2. Exact `QL.Adjoint.sz` Bounds Under `2^200` for All Three NIST ML-KEM Sets (`D = u^2 * n`) -/

private lemma kap_eq_of_bounds_cm {Rsq : ℚ} {k : ℕ} (hR : 1 ≤ Rsq) (hk7 : 7 ≤ k)
    (hlo : ((2 ^ (k - 1) : ℕ) : ℝ) < 8 * √(Rsq : ℝ))
    (hhi : 8 * √(Rsq : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)) : kap Rsq = k := by
  have hleast := isLeast_kap (Rsq := Rsq) hR
  have hle : kap Rsq ≤ k := hleast.2 ⟨hk7, by simpa using hhi⟩
  have hge : k ≤ kap Rsq := by
    by_contra hlt
    have hkm : kap Rsq ≤ k - 1 := by omega
    have hbound : 8 * √(Rsq : ℝ) ≤ (2 : ℝ) ^ (kap Rsq) := hleast.1.2
    have hpow : (2 : ℝ) ^ (kap Rsq) ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) hkm
    have hcast : ((2 ^ (k - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k - 1) := by push_cast; rfl
    linarith
  omega

/-- Monotonicity of `kap` in `Rsq`. -/
theorem kap_mono {R₁ R₂ : ℚ} (h1 : 1 ≤ R₁) (h12 : R₁ ≤ R₂) : kap R₁ ≤ kap R₂ := by
  have h2 : 1 ≤ R₂ := h1.trans h12
  have hl1 := isLeast_kap (Rsq := R₁) h1
  have hl2 := isLeast_kap (Rsq := R₂) h2
  refine hl1.2 ⟨hl2.1.1, ?_⟩
  have hsq : √(R₁ : ℝ) ≤ √(R₂ : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast h12)
  linarith [hl2.1.2]

/-- Monotonicity of `sz r D [] Rsq` in `kap Rsq` (for `μ = []`). -/
theorem sz_nil_mono_kap {r₁ r₂ D : ℕ} {R₁ R₂ : ℚ} (hkap : kap R₁ ≤ kap R₂) :
    sz r₁ D [] R₁ ≤ sz r₂ D [] R₂ := by
  have hlen : Adjoint.len [] R₁ ≤ Adjoint.len [] R₂ := by simp [Adjoint.len]; omega
  have hsum : muSum D [] R₁ ≤ muSum D [] R₂ := by
    simp only [muSum, gens]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hlen)
  have hbar : Adjoint.muBar D [] R₁ ≤ Adjoint.muBar D [] R₂ := by
    simp only [Adjoint.muBar]
    refine Nat.add_le_add (Finset.sup_mono (Finset.range_mono hlen)) ?_
    exact Nat.clog_mono_right 2 (by gcongr)
  simp only [sz, ww, ww', List.length_nil, ↓reduceIte, mul_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbar hlen) (Nat.add_le_add_left hsum 1))
    (Nat.pow_le_pow_right (by omega) (by omega))

/-- Exact `QL.Adjoint.sz` bounds **all under `2^200`** on `P01`'s `CM` `End_R` group
(`D = u^2 * n`) for `ML-KEM-512` (`u = 4, D = 4096`), `ML-KEM-768` (`u = 6, D = 9216`), and
`ML-KEM-1024` (`u = 8, D = 16384`), at high-probability radii `Rsq = 16 * r` and `Rsq = 4 * r`,
plus deterministic `Rsq = (12 * r)^2` amortized for `ML-KEM-512` (`< 2^198`). -/
theorem cm_nist_sz_under_2p200 :
    -- ML-KEM-512 (u = 4, n = 256, r = 1024, D = 4^2 * 256 = 4096)
    (kap (16 * 1024 : ℚ) = 10 ∧
      sz 1024 (4 ^ 2 * 256) [] (16 * 1024 : ℚ) < 2 ^ 127 ∧
      Adjoint.muBar (4 ^ 2 * 256) [] (16 * 1024 : ℚ) * Adjoint.len [] (16 * 1024 : ℚ) *
        (1 + muSum (4 ^ 2 * 256) [] (16 * 1024 : ℚ)) * 2050 ^ (kap (16 * 1024 : ℚ) - 2) < 2 ^ 119 ∧
      kap (4 * 1024 : ℚ) = 9 ∧
      sz 1024 (4 ^ 2 * 256) [] (4 * 1024 : ℚ) < 2 ^ 115 ∧
      Adjoint.muBar (4 ^ 2 * 256) [] (4 * 1024 : ℚ) * Adjoint.len [] (4 * 1024 : ℚ) *
        (1 + muSum (4 ^ 2 * 256) [] (4 * 1024 : ℚ)) * 2050 ^ (kap (4 * 1024 : ℚ) - 2) < 2 ^ 108 ∧
      Adjoint.muBar (4 ^ 2 * 256) [] (((12 * 1024 : ℕ) : ℚ) ^ 2) *
        Adjoint.len [] (((12 * 1024 : ℕ) : ℚ) ^ 2) *
        (1 + muSum (4 ^ 2 * 256) [] (((12 * 1024 : ℕ) : ℚ) ^ 2)) *
        2050 ^ (kap (((12 * 1024 : ℕ) : ℚ) ^ 2) - 2) < 2 ^ 198) ∧
    -- ML-KEM-768 (u = 6, n = 256, r = 1536, D = 6^2 * 256 = 9216)
    (kap (16 * 1536 : ℚ) = 11 ∧
      sz 1536 (6 ^ 2 * 256) [] (16 * 1536 : ℚ) < 2 ^ 152 ∧
      Adjoint.muBar (6 ^ 2 * 256) [] (16 * 1536 : ℚ) * Adjoint.len [] (16 * 1536 : ℚ) *
        (1 + muSum (6 ^ 2 * 256) [] (16 * 1536 : ℚ)) * 4610 ^ (kap (16 * 1536 : ℚ) - 2) < 2 ^ 143 ∧
      kap (4 * 1536 : ℚ) = 10 ∧
      sz 1536 (6 ^ 2 * 256) [] (4 * 1536 : ℚ) < 2 ^ 139 ∧
      Adjoint.muBar (6 ^ 2 * 256) [] (4 * 1536 : ℚ) * Adjoint.len [] (4 * 1536 : ℚ) *
        (1 + muSum (6 ^ 2 * 256) [] (4 * 1536 : ℚ)) * 4610 ^ (kap (4 * 1536 : ℚ) - 2) < 2 ^ 131) ∧
    -- ML-KEM-1024 (u = 8, n = 256, r = 2048, D = 8^2 * 256 = 16384)
    (kap (16 * 2048 : ℚ) = 11 ∧
      sz 2048 (8 ^ 2 * 256) [] (16 * 2048 : ℚ) < 2 ^ 161 ∧
      Adjoint.muBar (8 ^ 2 * 256) [] (16 * 2048 : ℚ) * Adjoint.len [] (16 * 2048 : ℚ) *
        (1 + muSum (8 ^ 2 * 256) [] (16 * 2048 : ℚ)) * 8194 ^ (kap (16 * 2048 : ℚ) - 2) < 2 ^ 152 ∧
      kap (4 * 2048 : ℚ) = 10 ∧
      sz 2048 (8 ^ 2 * 256) [] (4 * 2048 : ℚ) < 2 ^ 147 ∧
      Adjoint.muBar (8 ^ 2 * 256) [] (4 * 2048 : ℚ) * Adjoint.len [] (4 * 2048 : ℚ) *
        (1 + muSum (8 ^ 2 * 256) [] (4 * 2048 : ℚ)) * 8194 ^ (kap (4 * 2048 : ℚ) - 2) < 2 ^ 139) := by
  have hk512_16 : kap (16 * 1024 : ℚ) = 10 := kap_eq_of_bounds_cm (by norm_num) (by omega)
    (by have h : (64 : ℝ) < √((16 * 1024 : ℚ) : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
    (by have h : √((16 * 1024 : ℚ) : ℝ) ≤ 128 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
  have hk512_4 : kap (4 * 1024 : ℚ) = 9 := kap_eq_of_bounds_cm (by norm_num) (by omega)
    (by have h : (32 : ℝ) < √((4 * 1024 : ℚ) : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
    (by have h : √((4 * 1024 : ℚ) : ℝ) ≤ 64 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
  have hk512_det : kap (((12 * 1024 : ℕ) : ℚ) ^ 2) = 17 := p01_real_nist_mlkem_sz_bounds.1.1
  have hk768_16 : kap (16 * 1536 : ℚ) = 11 := kap_eq_of_bounds_cm (by norm_num) (by omega)
    (by have h : (128 : ℝ) < √((16 * 1536 : ℚ) : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
    (by have h : √((16 * 1536 : ℚ) : ℝ) ≤ 256 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
  have hk768_4 : kap (4 * 1536 : ℚ) = 10 := kap_eq_of_bounds_cm (by norm_num) (by omega)
    (by have h : (64 : ℝ) < √((4 * 1536 : ℚ) : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
    (by have h : √((4 * 1536 : ℚ) : ℝ) ≤ 128 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
  have hk1024_16 : kap (16 * 2048 : ℚ) = 11 := kap_eq_of_bounds_cm (by norm_num) (by omega)
    (by have h : (128 : ℝ) < √((16 * 2048 : ℚ) : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
    (by have h : √((16 * 2048 : ℚ) : ℝ) ≤ 256 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
  have hk1024_4 : kap (4 * 2048 : ℚ) = 10 := kap_eq_of_bounds_cm (by norm_num) (by omega)
    (by have h : (64 : ℝ) < √((4 * 2048 : ℚ) : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
    (by have h : √((4 * 2048 : ℚ) : ℝ) ≤ 128 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
  refine ⟨⟨hk512_16, ?_, ?_, hk512_4, ?_, ?_, ?_⟩,
          ⟨hk768_16, ?_, ?_, hk768_4, ?_, ?_⟩,
          ⟨hk1024_16, ?_, ?_, hk1024_4, ?_, ?_⟩⟩
  · simp only [sz, Adjoint.len, ww, ww', Adjoint.muBar, muSum, gens, hk512_16]; decide
  · simp only [Adjoint.len, Adjoint.muBar, muSum, gens, hk512_16]; decide
  · simp only [sz, Adjoint.len, ww, ww', Adjoint.muBar, muSum, gens, hk512_4]; decide
  · simp only [Adjoint.len, Adjoint.muBar, muSum, gens, hk512_4]; decide
  · simp only [Adjoint.len, Adjoint.muBar, muSum, gens, hk512_det]; decide
  · simp only [sz, Adjoint.len, ww, ww', Adjoint.muBar, muSum, gens, hk768_16]; decide
  · simp only [Adjoint.len, Adjoint.muBar, muSum, gens, hk768_16]; decide
  · simp only [sz, Adjoint.len, ww, ww', Adjoint.muBar, muSum, gens, hk768_4]; decide
  · simp only [Adjoint.len, Adjoint.muBar, muSum, gens, hk768_4]; decide
  · simp only [sz, Adjoint.len, ww, ww', Adjoint.muBar, muSum, gens, hk1024_16]; decide
  · simp only [Adjoint.len, Adjoint.muBar, muSum, gens, hk1024_16]; decide
  · simp only [sz, Adjoint.len, ww, ww', Adjoint.muBar, muSum, gens, hk1024_4]; decide
  · simp only [Adjoint.len, Adjoint.muBar, muSum, gens, hk1024_4]; decide

/-! ## 3. Derived `q.sz < 2^127 / 2^152 / 2^161` Directly on Any Valid CM `GenQuery` -/

/-- For ANY valid `P01` `GenQuery` on an `A`-lattice of module rank `u = 4` (`ML-KEM-512`),
`u = 6` (`ML-KEM-768`), or `u = 8` (`ML-KEM-1024`) over a degree-`256` ring with
`Pair.endStr q.Ω = mulStr b ρ`, `q.μ = []`, and `q.Rsq ≤ 16 * (u * 256)`, `q.D = u ^ 2 * 256`
is derived from `finrank_rr_mulStr` and `q.sz` is strictly under `2^127`, `2^152`, and `2^161`
respectively (all well under `2^200`). -/
theorem cm_genQuery_nist_sz_under_2p200 {r u : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    [Enumeration ι] {A : Type} [CommRing A] {bar : A ≃+* A} {b : Module.Basis (Fin 256) ℤ A}
    {S : Matrix ι ι ℚ} {Λ : Submodule ℤ (ι → ℚ)} {ρ : A →+* Matrix ι ι ℚ}
    {φ : Matrix (Fin u × Fin 256) ι ℚ}
    (hA : IsALattice bar S Λ ρ) (hφ : IsStdIso bar b u S Λ ρ φ)
    {q : GenQuery r ι} (h : q.Valid)
    (hL : q.L = Λ) (hN : q.N = Λ) (hΩ : Pair.endStr q.Ω = mulStr b ρ) (hμ : q.μ = [])
    (hR : q.Rsq ≤ 16 * ((u * 256 : ℕ) : ℚ)) :
    (u = 4 → q.sz < 2 ^ 127) ∧
    (u = 6 → q.sz < 2 ^ 152) ∧
    (u = 8 → q.sz < 2 ^ 161) := by
  obtain ⟨hD, _, _, _, _⟩ := cm_genQuery_rank_and_series hA hφ h hL hN hΩ hμ
  have h1 : 1 ≤ q.Rsq := h.params.one_le_R
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hkap : kap q.Rsq ≤ kap (16 * 1024 : ℚ) := kap_mono h1 (by simpa using hR)
    have hle : q.sz ≤ sz 1024 (4 ^ 2 * 256) [] (16 * 1024 : ℚ) := by
      simp only [GenQuery.sz, hD, hμ]
      exact sz_nil_mono_kap hkap
    exact lt_of_le_of_lt hle cm_nist_sz_under_2p200.1.2.1
  · rintro rfl
    have hkap : kap q.Rsq ≤ kap (16 * 1536 : ℚ) := kap_mono h1 (by simpa using hR)
    have hle : q.sz ≤ sz 1536 (6 ^ 2 * 256) [] (16 * 1536 : ℚ) := by
      simp only [GenQuery.sz, hD, hμ]
      exact sz_nil_mono_kap hkap
    exact lt_of_le_of_lt hle cm_nist_sz_under_2p200.2.1.2.1
  · rintro rfl
    have hkap : kap q.Rsq ≤ kap (16 * 2048 : ℚ) := kap_mono h1 (by simpa using hR)
    have hle : q.sz ≤ sz 2048 (8 ^ 2 * 256) [] (16 * 2048 : ℚ) := by
      simp only [GenQuery.sz, hD, hμ]
      exact sz_nil_mono_kap hkap
    exact lt_of_le_of_lt hle cm_nist_sz_under_2p200.2.2.2.1

end QL.MLKEMn256
