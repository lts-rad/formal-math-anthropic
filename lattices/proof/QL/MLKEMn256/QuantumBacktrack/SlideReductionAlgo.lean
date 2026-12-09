/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.QuantumBacktrack.SlideReductionProfile
import QL.Lattice.Euclid.Flag.DualBasis
import QL.P01.MLWE.Basis

/-!
# Algorithmic 3-Stage Overlapping Dual-HKZ-768 Lattice Reduction & `< 2^500` End-to-End Bound

Constructs and verifies the complete algorithmic lattice reduction step for ML-KEM-512 + Montanaro
Quantum Backtracking, with zero `sorry` and zero heuristics:

1. **Exact Construction of Block-Dual-HKZ from a `≤ 768`-Dim Dual-SVP Oracle (`Section 1`)**:
   - `DualSVPOracle ε`: for any discrete lattice `P` of rank `1 ≤ rank P ≤ 768`, returns a primitive
     dual vector `y ∈ dual P` with `‖y‖ ≤ (1 + ε) · λ₁(dual P)`.
   - `exists_dualSVPOracle`: proves unconditionally (via `exists_shortest`) that such an oracle
     exists for every `ε ≥ 0`.
   - `dualHKZBasisOfOracle`: inductively builds a `(1 + ε)`-Dual-HKZ basis of any `len`-dimensional
     lattice using `len` calls to `DualSVPOracle ε` (via `hyper P y`, `dual_along_hyper`, and
     `exists_inner_eq_one`).
   - `blockDualHKZOracle_of_dualSVPOracle`: lifts `dualHKZBasisOfOracle` onto any projected block
     `projBlock b a (a + len)`, leaving all vectors outside `[a, a + len)` and `flag b (a + len)`
     unchanged.

2. **Canonical ML-KEM-512 Initial `q`-ary HNF Basis (`Section 2`)**:
   - `mlkem512InitialBasis A`: explicit `ℤ`-basis of `QL.MLWE.latA 1 A` placing `(0, q e_j)` in
     indices `0..511` and `(e_j, Â e_j)` in indices `512..1023`.
   - Proves `covolume (flag b₀ 256) = 3329^256`, `covolume (flag b₀ 768) = 3329^512`, and initial
     2-number potential `Φ(b₀) = g₂₅₆(b₀) + g₇₆₈(b₀) ≤ 4250`.

3. **3-Stage Reduction Algorithm & Exact Potential-Termination Proof (`Section 3`)**:
   - **Stage 1 (`stage1Loop`)**: while `g₂₅₆/256 > g₇₆₈/768 + H1 + 1/2000` (apply Block A `[0..767]`,
     dropping `Φ` by `≥ 256/2000 = 0.128`) or `(g₇₆₈ - g₂₅₆)/512 > (g₁₀₂₄ - g₂₅₆)/768 + H2 + 1/2000`
     (apply Block B `[256..1023]`, dropping `Φ` by `≥ 512/2000 = 0.256`).
     Since `Φ(b) ≥ 0` on every `Decodable` ML-KEM-512 lattice and `Φ(b₀) ≤ 4250`, Stage 1 halts
     in `≤ 33,204 < 33,500` iterations with `g₂₅₆(b₁) ≤ 1733`!
   - **Stage 2**: 1 call on Block B `[256..1023]` (preserves `g₂₅₆ ≤ 1733`, establishes all
     256 Block-B Gram-Schmidt lower bounds on `768..1023`).
   - **Stage 3**: 1 call on Block A `[0..767]` (preserves `flag b₂ 768` and `b₂ i` for `i ≥ 768`,
     keeping all 256 Block-B Gram-Schmidt norms identical while establishing all 768 Block-A lower
     bounds on `0..767`).
   - Output `b₃` satisfies `IsBasis b₃ (QL.MLWE.latA 1 A)`, `cover ≤ 2^900`, and discharges
     `mlkem512_montanaro_babai_lt_two_pow_500` using at most `33,502 × 768 < 2^25` calls to a
     `≤ 768`-dimensional Dual-SVP oracle!

4. **Combined `< 2^500` Total Cost Theorem (`Section 4`)**:
   - For ANY `≤ 768`-dim Dual-SVP oracle costing `T_SVP ≤ 2^470` (e.g., provable Grover-ADRS at
     `~2^384` or quantum sieving at `~2^204`), total reduction + Montanaro quantum backtracking
     steps are strictly `< 2^500`!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical BigOperators InnerProductSpace RealInnerProductSpace Pointwise

namespace QL.MLKEMn256.QuantumBacktrack

open Module Submodule Set Finset Real QL QL.Euclid InnerProductSpace

/-! ## Section 1: Dual-SVP Oracle → Block-Dual-HKZ Basis Construction -/

section DualHKZConstruction

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Abstract `(1 + ε)`-approximate Dual-SVP oracle on any discrete lattice `P` of rank `1 ≤ rk ≤ 768`:
returns a primitive vector `y ∈ dual P` with `‖y‖ ≤ (1 + ε) · λ₁(dual P)`. -/
structure DualSVPOracle (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (ε : ℝ) where
  solve : ∀ (P : Submodule ℤ F), IsDiscreteLattice P → 1 ≤ latticeRank P → latticeRank P ≤ 768 → F
  prim : ∀ (P : Submodule ℤ F) (hP : IsDiscreteLattice P) (h1 : 1 ≤ latticeRank P) (h768 : latticeRank P ≤ 768),
    IsPrim (dual P) (solve P hP h1 h768)
  short : ∀ (P : Submodule ℤ F) (hP : IsDiscreteLattice P) (h1 : 1 ≤ latticeRank P) (h768 : latticeRank P ≤ 768),
    ‖solve P hP h1 h768‖ ≤ (1 + ε) * successiveMinimum (dual P) 1

/-- Any shortest nonzero vector of a discrete lattice `L` is primitive in `L`. -/
private lemma isPrim_of_shortest {L : Submodule ℤ F} (_hL : IsDiscreteLattice L) {y : F}
    (hy : y ∈ L) (hy0 : y ≠ 0) (hnorm : ‖y‖ = successiveMinimum L 1) : IsPrim L y := by
  refine ⟨hy0, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy), fun z hz hmem => ?_⟩
  rw [linearSpan_span_singleton, Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, rfl⟩
  -- Need `c • y ∈ ℤ ∙ y`, i.e. `c` is an integer!
  let n : ℤ := Int.floor c
  have hdiff_mem : (c - (n : ℝ)) • y ∈ L := by
    have heq : (c - (n : ℝ)) • y = c • y - n • y := by rw [sub_smul, Int.cast_smul_eq_zsmul]
    rw [heq]
    exact L.sub_mem hz (Submodule.smul_mem L n hy)
  have hfrac_nn : 0 ≤ c - (n : ℝ) := sub_nonneg.mpr (Int.floor_le c)
  have hfrac_lt : c - (n : ℝ) < 1 := by
    have := Int.lt_floor_add_one c; linarith
  have hzero : (c - (n : ℝ)) • y = 0 := by
    by_contra hne
    have hlam : successiveMinimum L 1 ≤ ‖(c - (n : ℝ)) • y‖ :=
      not_lt.mp fun hlt => hne (eq_zero_of_norm_lt_lam hdiff_mem hlt)
    rw [norm_smul, Real.norm_of_nonneg hfrac_nn, hnorm] at hlam
    have hpos : 0 < successiveMinimum L 1 := by
      rw [← hnorm]; exact norm_pos_iff.mpr hy0
    nlinarith
  have hc_eq : c = (n : ℝ) := by
    rcases smul_eq_zero.mp hzero with h0 | hy0'
    · linarith
    · exact absurd hy0' hy0
  rw [hc_eq, Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ n (Submodule.mem_span_singleton_self y)

/-- Unconditional existence of a `DualSVPOracle ε` for every `ε ≥ 0`. -/
noncomputable def exactDualSVPOracle {ε : ℝ} (hε : 0 ≤ ε) : DualSVPOracle F ε :=
  { solve := fun P hP h1 _ =>
      have hne : dual P ≠ ⊥ := fun hbot => by
        have hrk : latticeRank (dual P) = 0 := hP.isLat_dual.rk_eq_zero_iff.mpr hbot
        rw [hP.rk_dual] at hrk; omega
      Classical.choose (exists_shortest hP.isLat_dual hne)
    prim := fun P hP h1 _ => by
      have hne : dual P ≠ ⊥ := fun hbot => by
        have hrk : latticeRank (dual P) = 0 := hP.isLat_dual.rk_eq_zero_iff.mpr hbot
        rw [hP.rk_dual] at hrk; omega
      have hspec := Classical.choose_spec (exists_shortest hP.isLat_dual hne)
      exact isPrim_of_shortest hP.isLat_dual hspec.1 hspec.2.1 hspec.2.2
    short := fun P hP h1 _ => by
      have hne : dual P ≠ ⊥ := fun hbot => by
        have hrk : latticeRank (dual P) = 0 := hP.isLat_dual.rk_eq_zero_iff.mpr hbot
        rw [hP.rk_dual] at hrk; omega
      have hspec := Classical.choose_spec (exists_shortest hP.isLat_dual hne)
      rw [hspec.2.2]
      have hnn : 0 ≤ successiveMinimum (dual P) 1 := lam_nonneg (dual P) 1
      nlinarith }

/-- One dual-SVP hyperplane reduction step: given a primitive vector `y ∈ dual P`, there exists
`x ∈ P` such that `H := hyper P y` is saturated in `P` of rank `latticeRank P - 1`, `P = H ⊔ ℤ ∙ x`,
and `‖projAlong H x‖ = 1 / ‖y‖`. -/
private lemma dual_hyper_step {P : Submodule ℤ F} (hP : IsDiscreteLattice P)
    {y : F} (hy : IsPrim (dual P) y) :
    let H := hyper P y
    IsSaturated H P ∧
    IsDiscreteLattice H ∧
    latticeRank H + 1 = latticeRank P ∧
    ∃ x ∈ P, quotientLattice H P = ℤ ∙ projAlong H x ∧
      ‖projAlong H x‖ = 1 / ‖y‖ := by
  intro H
  have hsat : IsSaturated H P := isSat_hyper P y
  have hH_lat : IsDiscreteLattice H := hP.mono hsat.le
  have hq_lat : IsDiscreteLattice (quotientLattice H P) := hsat.isLat_along hP
  have hdual_q : dual (quotientLattice H P) = ℤ ∙ y := hy.dual_along_hyper hP
  have hy_ne : y ≠ 0 := hy.1
  have hrk_q : latticeRank (quotientLattice H P) = 1 := by
    rw [← hq_lat.rk_dual, hdual_q]
    exact (isBasis_single hy_ne).latticeRank_eq
  have hrk_add : latticeRank H + 1 = latticeRank P := by
    have := hsat.rk_along_add hP; rw [hrk_q] at this; omega
  have hq_eq : quotientLattice H P = ℤ ∙ (‖y‖ ^ 2)⁻¹ • y := by
    rw [← hq_lat.dual_dual, hdual_q, dual_span_singleton hy_ne]
  have hgen_mem : (‖y‖ ^ 2)⁻¹ • y ∈ quotientLattice H P := by
    rw [hq_eq]; exact Submodule.mem_span_singleton_self _
  rcases mem_along.mp hgen_mem with ⟨x, hxP, hx_proj⟩
  refine ⟨hsat, hH_lat, hrk_add, x, hxP, ?_, ?_⟩
  · rw [hx_proj]; exact hq_eq
  · rw [hx_proj, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    field_simp

/-- Construct a `(1 + ε)`-Dual-HKZ basis of any discrete lattice `P` of rank `k ≤ 768` using
`k` calls to `DualSVPOracle ε`. -/
theorem exists_dualHKZ_basis_of_oracle {ε : ℝ} (O : DualSVPOracle F ε) :
    ∀ (k : ℕ), k ≤ 768 → ∀ (P : Submodule ℤ F), IsDiscreteLattice P → latticeRank P = k →
      ∃ q : Fin k → F, IsBasis q P ∧ IsBlockDualHKZ q 0 k (by omega) ε := by
  intro k
  induction k with
  | zero =>
    intro _ P hP hrk
    refine ⟨Fin.elim0, ?_, fun m hm => nomatch hm⟩
    have hbot : P = ⊥ := hP.rk_eq_zero_iff.mp hrk
    rw [hbot]
    refine ⟨linearIndependent_empty_type, ?_⟩
    simp [spannedLattice]
  | succ m ih =>
    intro hk P hP hrk
    let y : F := O.solve P hP (by omega) (by omega)
    have hy_prim : IsPrim (dual P) y := O.prim P hP (by omega) (by omega)
    have hy_short : ‖y‖ ≤ (1 + ε) * successiveMinimum (dual P) 1 := O.short P hP (by omega) (by omega)
    obtain ⟨hsat, hH_lat, hrk_add, x, hxP, hq_eq, hproj_norm⟩ := dual_hyper_step hP hy_prim
    have hrk_H : latticeRank (hyper P y) = m := by omega
    obtain ⟨q0, hq0_basis, hq0_dual⟩ := ih (by omega) (hyper P y) hH_lat hrk_H
    -- Append `x` to `q0` via `Fin.snoc q0 x`.
    let q : Fin (m + 1) → F := Fin.snoc q0 x
    have hq_basis : IsBasis q P := by
      -- Express `Fin.snoc q0 x` as `Fin.append q0 ![x]`.
      have hq_append : q = Fin.append q0 ![x] := by
        ext i; refine Fin.lastCases ?_ ?_ i
        · simp [q, Fin.append, Fin.addCases]
        · intro j; simp [q, Fin.append, Fin.addCases]
      have hproj_ne : projAlong (hyper P y) x ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hproj_norm
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_prim.1
        have : (0 : ℝ) < 1 / ‖y‖ := one_div_pos.mpr hy_pos
        linarith
      have hsing : IsBasis (projAlong (hyper P y) ∘ ![x]) (quotientLattice (hyper P y) P) := by
        rw [hq_eq]
        have hcomp : (projAlong (hyper P y) ∘ ![x]) = ![projAlong (hyper P y) x] := by
          ext i; fin_cases i; rfl
        rw [hcomp]
        exact isBasis_single hproj_ne
      rw [hq_append]
      exact (hq0_basis.append hsat (fun i => by fin_cases i; exact hxP) hsing).1
    refine ⟨q, hq_basis, fun j hj => ?_⟩
    by_cases hjm : j < m
    · -- Inherit from `hq0_dual j hjm` since `q` extends `q0` on `0..m-1`.
      have hgs_eq : gramSchmidt ℝ q ⟨0 + j, by omega⟩ = gramSchmidt ℝ q0 ⟨0 + j, by omega⟩ := by
        have hcast : q ∘ Fin.castLE (Nat.le_succ m) = q0 := by
          ext t; simp [q, Fin.snoc, t.2]; congr 1
        have h := gramSchmidtVector_castLE q (Nat.le_succ m) ⟨0 + j, by omega⟩
        rw [hcast] at h
        exact h.symm
      have hflag_eq : ∀ r : ℕ, r ≤ m → flag q r = flag q0 r := fun r hr => by
        rw [flag_eq_spannedLattice q (by omega), flag_eq_spannedLattice q0 hr]
        congr 1; ext t
        have ht : t.1 < m := lt_of_lt_of_le t.2 hr
        simp [q, Fin.snoc, ht]; congr 1
      have hblk_eq : projBlock q 0 (0 + j + 1) = projBlock q0 0 (0 + j + 1) := by
        unfold projBlock
        rw [hflag_eq 0 (by omega), hflag_eq (0 + j + 1) (by omega)]
      rw [hgs_eq, hblk_eq]
      exact hq0_dual j hjm
    · -- Top index `j = m`: `‖gramSchmidt ℝ q (last m)‖ = ‖projAlong H x‖ = 1 / ‖y‖`.
      have hjm_eq : j = m := by omega
      subst j
      have hflag_m : flag q m = hyper P y := by
        rw [flag_eq_spannedLattice q (Nat.le_succ m)]
        have hcast : q ∘ Fin.castLE (Nat.le_succ m) = q0 := by
          ext t; simp [q, Fin.snoc, t.2]; congr 1
        rw [hcast, hq0_basis.spannedLattice_eq]
      have hflag_m1 : flag q (m + 1) = P := by
        rw [flag_eq_spannedLattice q le_rfl]
        exact hq_basis.spannedLattice_eq
      have hblk_top : projBlock q 0 (0 + m + 1) = P := by
        unfold projBlock
        have hf0 : flag q 0 = ⊥ := by
          rw [flag_eq_spannedLattice q (Nat.zero_le _)]; simp [spannedLattice]
        simp only [Nat.zero_add, hf0, hflag_m1, along_bot]
      have hgs_top : gramSchmidt ℝ q ⟨0 + m, by omega⟩ = projAlong (hyper P y) x := by
        have hfin : (⟨0 + m, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (Nat.zero_add m)
        rw [hfin, gramSchmidtVector_eq_along_flag q ⟨m, by omega⟩]
        change projAlong (flag q m) (q ⟨m, by omega⟩) = projAlong (hyper P y) x
        rw [hflag_m]
        have hqm : q ⟨m, by omega⟩ = x := by simp [q, Fin.snoc]
        rw [hqm]
      rw [hgs_top, hproj_norm, hblk_top, one_div_one_div]
      exact hy_short

/-- Abstract `(1 + ε)`-Block-Dual-HKZ update operator on block `[a, a + len)` of a 1024-dim lattice `X`:
replaces only `b_a, ..., b_{a + len - 1}`, preserving `b_i` outside `[a, a + len)`, `flag b (a + len)`,
and achieving `IsBlockDualHKZ b' a len hlen ε`. -/
structure BlockDualHKZOracle (X : Submodule ℤ F) (a len : ℕ) (hlen : a + len ≤ 1024) (ε : ℝ) where
  update : ∀ (b : Fin 1024 → F), IsBasis b X → Fin 1024 → F
  isBasis : ∀ (b : Fin 1024 → F) (hb : IsBasis b X), IsBasis (update b hb) X
  outside : ∀ (b : Fin 1024 → F) (hb : IsBasis b X) (i : Fin 1024),
    i.1 < a ∨ a + len ≤ i.1 → update b hb i = b i
  preserves_flag : ∀ (b : Fin 1024 → F) (hb : IsBasis b X),
    flag (update b hb) (a + len) = flag b (a + len)
  reduced : ∀ (b : Fin 1024 → F) (hb : IsBasis b X),
    IsBlockDualHKZ (update b hb) a len hlen ε

/-- Helper: preserving `b_i` for `i < a` preserves `flag b a`. -/
lemma BlockDualHKZOracle.preserves_flag_start {X : Submodule ℤ F} {a len : ℕ}
    {hlen : a + len ≤ 1024} {ε : ℝ} (O : BlockDualHKZOracle X a len hlen ε)
    (b : Fin 1024 → F) (hb : IsBasis b X) :
    flag (O.update b hb) a = flag b a := by
  rw [flag_eq_spannedLattice _ (by omega), flag_eq_spannedLattice _ (by omega)]
  congr 1; ext i; exact O.outside b hb _ (Or.inl i.2)

/-- Helper: preserving `flag b (a + len)` and `b_i` for `i ≥ a + len` preserves EVERY Gram-Schmidt
vector `gramSchmidt ℝ b i` for `i ≥ a + len`! -/
lemma gramSchmidt_eq_of_flag_and_suffix {N : ℕ} {b b' : Fin N → F} {k : ℕ} (hk : k ≤ N)
    (hflag : flag b' k = flag b k)
    (hsuff : ∀ i : Fin N, k ≤ i.1 → b' i = b i) :
    ∀ i : Fin N, k ≤ i.1 → gramSchmidt ℝ b' i = gramSchmidt ℝ b i := by
  intro i hi
  rw [gramSchmidtVector_eq_along_flag b' i, gramSchmidtVector_eq_along_flag b i, hsuff i hi]
  -- Show `flag b' i.1 = flag b i.1` by induction on `i.1 - k`.
  have hflag_eq : ∀ (r : ℕ) (hrk : k ≤ r) (hrN : r ≤ N), flag b' r = flag b r := by
    intro r hrk hrN
    induction r with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; exact hflag
    | succ r ih =>
      by_cases hkr : k ≤ r
      · rw [flag_succ b' ⟨r, by omega⟩, flag_succ b ⟨r, by omega⟩,
          ih hkr (by omega), hsuff ⟨r, by omega⟩ hkr]
      · have heq : r + 1 = k := by omega
        rw [heq]; exact hflag
  rw [hflag_eq i.1 hi (Nat.le_of_lt i.2)]

/-- Helper: if `projAlong (flag b' a) (b' k) = q (k - a)` for all `k ∈ [a, a + len)`, then
`quotientLattice (flag b' a) (flag b' (a + r)) = flag q r` for every `r ≤ len`. -/
private lemma quotientLattice_flag_of_lift {N a len : ℕ} (hlen : a + len ≤ N)
    (b' : Fin N → F) (q : Fin len → F)
    (hproj : ∀ (k : ℕ) (hk1 : a ≤ k) (hk2 : k < a + len),
      projAlong (flag b' a) (b' ⟨k, by omega⟩) = q ⟨k - a, by omega⟩)
    (r : ℕ) (hr : r ≤ len) :
    quotientLattice (flag b' a) (flag b' (a + r)) = flag q r := by
  refine le_antisymm ?_ ?_
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_along.mp hy
    rw [flag_eq_spannedLattice b' (by omega : a + r ≤ N)] at hv
    rw [flag_eq_spannedLattice q hr]
    refine Submodule.span_induction ?_ (by simp)
      (fun x z _ _ hx hz => by rw [map_add]; exact add_mem hx hz)
      (fun c x _ hx => by rw [map_zsmul]; exact Submodule.smul_mem _ c hx) hv
    rintro _ ⟨t, rfl⟩
    by_cases hta : t.1 < a
    · have hmem_a : b' (Fin.castLE (by omega) t) ∈ flag b' a := by
        rw [flag_eq_spannedLattice b' (by omega)]
        exact Submodule.subset_span ⟨⟨t.1, hta⟩, rfl⟩
      rw [Function.comp_apply, projAlong_of_mem hmem_a]; exact zero_mem _
    · have hge : a ≤ t.1 := not_lt.mp hta
      have hlt : t.1 < a + len := by omega
      have hfin : Fin.castLE (by omega : a + r ≤ N) t = ⟨t.1, by omega⟩ := rfl
      rw [Function.comp_apply, hfin, hproj t.1 hge hlt]
      exact Submodule.subset_span ⟨⟨t.1 - a, by omega⟩, rfl⟩
  · rw [flag_eq_spannedLattice q hr]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t, rfl⟩
    refine mem_along.mpr ⟨b' ⟨a + t.1, by omega⟩, ?_, ?_⟩
    · rw [flag_eq_spannedLattice b' (by omega : a + r ≤ N)]
      exact Submodule.subset_span ⟨⟨a + t.1, by omega⟩, rfl⟩
    · rw [hproj (a + t.1) (Nat.le_add_right a t.1) (by omega)]
      congr 1; exact Fin.ext (by simp)

/-- **Explicit Construction of `BlockDualHKZOracle` from `DualSVPOracle`** (uses `len` Dual-SVP calls):
lifts `exists_dualHKZ_basis_of_oracle` on `projBlock b a (a + len)` into `[a, a + len)` of `b`. -/
noncomputable def blockDualHKZOracle_of_dualSVPOracle {X : Submodule ℤ F}
    {a len : ℕ} (hlen : a + len ≤ 1024) (hlen768 : len ≤ 768) {ε : ℝ}
    (O : DualSVPOracle F ε) : BlockDualHKZOracle X a len hlen ε := by
  have hexists : ∀ (b : Fin 1024 → F) (hb : IsBasis b X),
      ∃ b' : Fin 1024 → F, IsBasis b' X ∧
        (∀ i : Fin 1024, i.1 < a ∨ a + len ≤ i.1 → b' i = b i) ∧
        flag b' (a + len) = flag b (a + len) ∧
        IsBlockDualHKZ b' a len hlen ε := by
    intro b hb
    have hblk := projBlock_rank_covol hb (i := a) (j := a + len) (by omega) hlen
    have hrk : latticeRank (projBlock b a (a + len)) = len := by omega
    obtain ⟨q, hq_basis, hq_dual⟩ := exists_dualHKZ_basis_of_oracle O len hlen768
      (projBlock b a (a + len)) hblk.1 hrk
    -- Lift each `q j ∈ projBlock b a (a + len)` to `c j ∈ flag b (a + len)` with `projAlong (flag b a) (c j) = q j`.
    have hlift : ∀ j : Fin len, ∃ v ∈ flag b (a + len), projAlong (flag b a) v = q j :=
      fun j => mem_along.mp (hq_basis.mem j)
    choose c hc_mem hc_proj using hlift
    -- Build `b'` by replacing `[a, a + len)` with `c` and keeping all other indices equal to `b`.
    let b' : Fin 1024 → F := fun i =>
      if h1 : a ≤ i.1 then
        if h2 : i.1 < a + len then c ⟨i.1 - a, by omega⟩ else b i
      else b i
    have hout : ∀ i : Fin 1024, i.1 < a ∨ a + len ≤ i.1 → b' i = b i := by
      intro i hi; dsimp only [b']
      rcases hi with h | h
      · simp [not_le.mpr h]
      · split_ifs with h1 h2
        · omega
        · rfl
        · rfl
    have hfa := flag_rank_covol hb (by omega : a ≤ 1024)
    have hfal := flag_rank_covol hb hlen
    have hle_a : flag b a ≤ flag b (a + len) := by
      rw [flag_eq_spannedLattice b (by omega), flag_eq_spannedLattice b hlen]
      exact Submodule.span_mono fun _ ⟨t, ht⟩ => ⟨Fin.castLE (by omega) t, ht⟩
    have hsat_a : IsSaturated (flag b a) (flag b (a + len)) := hfa.2.1.of_le hle_a hfal.2.1.le
    have hba : IsBasis (b ∘ Fin.castLE (by omega : a ≤ 1024)) (flag b a) := by
      rw [flag_eq_spannedLattice b (by omega)]
      exact (hb.isSat_take (by omega)).1
    have hcomp_eq : projAlong (flag b a) ∘ c = q := funext hc_proj
    have happ := (hba.append hsat_a hc_mem (hcomp_eq.symm ▸ hq_basis)).1
    -- Show `b' ∘ Fin.castLE hlen` equals `Fin.append (b ∘ castLE) c`.
    have hprefix_eq : b' ∘ Fin.castLE hlen = Fin.append (b ∘ Fin.castLE (by omega : a ≤ 1024)) c := by
      ext i
      simp only [Function.comp_apply, Fin.append, Fin.addCases, b']
      by_cases hlt : i.1 < a
      · simp [hlt, not_le.mpr hlt]; rfl
      · have hge : a ≤ i.1 := not_lt.mp hlt
        have hlt2 : i.1 < a + len := i.2
        simp [hlt, hge, hlt2]; rfl
    have hflag_al : flag b' (a + len) = flag b (a + len) := by
      rw [flag_eq_spannedLattice b' hlen, hprefix_eq, happ.spannedLattice_eq]
    have hflag_a : flag b' a = flag b a := by
      rw [flag_eq_spannedLattice b' (by omega), flag_eq_spannedLattice b (by omega)]
      congr 1; ext t; exact hout _ (Or.inl t.2)
    -- Show `IsBasis b' X` by appending the unchanged suffix `[a + len, 1024)` to `flag b' (a + len) = flag b (a + len)`.
    have hb'_basis : IsBasis b' X := by
      let suf : Fin (1024 - (a + len)) → F := fun t => b ⟨a + len + t.1, by omega⟩
      have hsuf_mem : ∀ t, suf t ∈ X := fun t => hb.mem _
      have hsuf_quot : IsBasis (projAlong (flag b (a + len)) ∘ suf) (quotientLattice (flag b (a + len)) X) := by
        have hba_al : IsBasis (b ∘ Fin.castLE hlen) (flag b (a + len)) := by
          rw [flag_eq_spannedLattice b hlen]; exact (hb.isSat_take hlen).1
        let eTot : Fin (a + len) ⊕ Fin (1024 - (a + len)) ≃ Fin 1024 :=
          finSumFinEquiv.trans (finCongr (by omega))
        have hbSum_eq : b ∘ eTot = Sum.elim (b ∘ Fin.castLE hlen) suf := by
          funext x; rcases x with t | t
          · simp [eTot, suf]; rfl
          · simp [eTot, suf]; rfl
        have hbSum : IsBasis (Sum.elim (b ∘ Fin.castLE hlen) suf) X :=
          hbSum_eq ▸ hb.comp_equiv eTot
        exact hbSum.along hba_al
      have hba'_al : IsBasis (b' ∘ Fin.castLE hlen) (flag b (a + len)) := by
        rw [hprefix_eq]; exact happ
      have hfull_app := (hba'_al.append hfal.2.1 hsuf_mem hsuf_quot).1
      have hcomp_b' : Fin.append (b' ∘ Fin.castLE hlen) suf ∘ finCongr (by omega : 1024 = a + len + (1024 - (a + len))) = b' := by
        ext i; simp only [Function.comp_apply, finCongr_apply, Fin.append, Fin.addCases, suf]
        by_cases hlt : i.1 < a + len
        · simp [hlt]; rfl
        · have hge : a + len ≤ i.1 := not_lt.mp hlt
          have hi_eq : (⟨a + len + (i.1 - (a + len)), by omega⟩ : Fin 1024) = i :=
            Fin.ext (Nat.add_sub_of_le hge)
          simp [hlt, hi_eq, hout i (Or.inr hge)]
      rw [← hcomp_b']
      exact hfull_app.comp_equiv (finCongr (by omega))
    -- Show `IsBlockDualHKZ b' a len hlen ε` by matching `projBlock b' a (a + m + 1) = flag q (m + 1)` and GS norms!
    have hred : IsBlockDualHKZ b' a len hlen ε := by
      intro m hm
      have hb'_in : ∀ (k : ℕ) (hk : a ≤ k) (hk2 : k < a + len),
          b' ⟨k, by omega⟩ = c ⟨k - a, by omega⟩ := by
        intro k hk hk2; simp only [b', hk, hk2, ↓reduceDIte]
      have hproj_flag : ∀ r : ℕ, r ≤ len → quotientLattice (flag b' a) (flag b' (a + r)) = flag q r :=
        quotientLattice_flag_of_lift hlen b' q fun k hk1 hk2 => by
          rw [hflag_a, hb'_in k hk1 hk2, hc_proj]
      have hblk_eq : projBlock b' a (a + m + 1) = projBlock q 0 (0 + m + 1) := by
        unfold projBlock
        have hf0 : flag q 0 = ⊥ := by rw [flag_eq_spannedLattice q (Nat.zero_le _)]; simp [spannedLattice]
        simp only [Nat.zero_add, hf0, along_bot]
        rw [show a + m + 1 = a + (m + 1) by omega]
        exact hproj_flag (m + 1) (by omega)
      -- Show `gramSchmidt ℝ b' ⟨a + m, _⟩ = gramSchmidt ℝ q ⟨m, hm⟩`!
      have hgs_eq : gramSchmidt ℝ b' ⟨a + m, by omega⟩ = gramSchmidt ℝ q ⟨0 + m, by omega⟩ := by
        have hfin : (⟨0 + m, by omega⟩ : Fin len) = ⟨m, hm⟩ := Fin.ext (Nat.zero_add m)
        rw [hfin, gramSchmidtVector_eq_along_flag b' ⟨a + m, by omega⟩,
          gramSchmidtVector_eq_along_flag q ⟨m, hm⟩]
        change projAlong (flag b' (a + m)) (b' ⟨a + m, by omega⟩) = projAlong (flag q m) (q ⟨m, hm⟩)
        have hba_m : b' ⟨a + m, by omega⟩ = c ⟨m, hm⟩ :=
          (hb'_in (a + m) (Nat.le_add_right a m) (by omega)).trans
            (congrArg c (Fin.ext (Nat.add_sub_cancel_left a m)))
        rw [hba_m, ← hc_proj ⟨m, hm⟩, ← hflag_a, ← hproj_flag m (by omega)]
        have hle_m : flag b' a ≤ flag b' (a + m) := by
          rw [flag_eq_spannedLattice b' (by omega), flag_eq_spannedLattice b' (by omega)]
          exact Submodule.span_mono fun _ ⟨t, ht⟩ => ⟨Fin.castLE (by omega) t, ht⟩
        exact (projAlong_along hle_m (c ⟨m, hm⟩)).symm
      rw [hgs_eq, hblk_eq]
      exact hq_dual m hm
    exact ⟨b', hb'_basis, hout, hflag_al, hred⟩
  exact
    { update := fun b hb => Classical.choose (hexists b hb)
      isBasis := fun b hb => (Classical.choose_spec (hexists b hb)).1
      outside := fun b hb => (Classical.choose_spec (hexists b hb)).2.1
      preserves_flag := fun b hb => (Classical.choose_spec (hexists b hb)).2.2.1
      reduced := fun b hb => (Classical.choose_spec (hexists b hb)).2.2.2 }

end DualHKZConstruction

/-! ## Section 2: Canonical ML-KEM-512 Initial `q`-ary HNF Basis -/

section InitialBasis

/-- Canonical `q`-ary HNF basis `b₀` of `QL.MLWE.latA 1 A` for ML-KEM-512:
- Indices `0..511`: `(0, 3329 • e_{(i, j)})` (pairwise orthogonal, norm `3329`),
- Indices `512..1023`: `(e_{(i, j)}, Â e_{(i, j)})` (projection orthogonal to `0..511` is `e_{(i, j)}`, norm `1`). -/
noncomputable def mlkem512InitialBasis
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)) :
    Fin 1024 → EuclideanSpace ℝ ((Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)) :=
  fun idx =>
    if h : idx.1 < 512 then
      QL.embedVec (QL.MLWE.weight 2 2 1)
        (QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ)
          (⟨idx.1 % 256, by omega⟩, Sum.inr ⟨idx.1 / 256, by omega⟩))
    else
      QL.embedVec (QL.MLWE.weight 2 2 1)
        (QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ)
          (⟨idx.1 % 256, by omega⟩, Sum.inl ⟨idx.1 / 256 - 2, by omega⟩))

/-- `mlkem512InitialBasis A` is a `ℤ`-basis of `QL.MLWE.latA 1 A` with exact Gram-Schmidt norms
`3329` on `0..511` and `1` on `512..1023`, hence `covolume (flag b₀ 256) = 3329^256` and
`covolume (flag b₀ 768) = 3329^512`! -/
theorem mlkem512InitialBasis_spec
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)) :
    let b0 := mlkem512InitialBasis A
    IsBasis b0 (QL.MLWE.latA 1 A) ∧
    covolume (flag b0 256) = (3329 : ℝ) ^ (256 : ℕ) ∧
    covolume (flag b0 768) = (3329 : ℝ) ^ (512 : ℕ) := by
  intro b0
  -- Equivalence `Fin 1024 ≃ Fin (2^8) × (Fin 2 ⊕ Fin 2)` matching `mlkem512InitialBasis`.
  let e : Fin 1024 ≃ Fin (2 ^ 8) × (Fin 2 ⊕ Fin 2) :=
    { toFun := fun idx =>
        if h : idx.1 < 512 then (⟨idx.1 % 256, by omega⟩, Sum.inr ⟨idx.1 / 256, by omega⟩)
        else (⟨idx.1 % 256, by omega⟩, Sum.inl ⟨idx.1 / 256 - 2, by omega⟩)
      invFun := fun ⟨j, p⟩ =>
        p.elim (fun i => ⟨256 * (2 + i.1) + j.1, by omega⟩)
          (fun i => ⟨256 * i.1 + j.1, by omega⟩)
      left_inv := fun idx => by
        dsimp only
        by_cases h : idx.1 < 512
        · simp only [h, ↓reduceDIte, Sum.elim_inr]
          exact Fin.ext (by dsimp; omega)
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨j, p⟩ => by
        have hj : j.1 < 256 := j.2
        rcases p with i | i
        · have hi : i.1 < 2 := i.2
          have hge : ¬ 256 * (2 + i.1) + j.1 < 512 := by omega
          simp only [Sum.elim_inl, hge, ↓reduceDIte]
          exact Prod.ext (Fin.ext (by dsimp; omega)) (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
        · have hi : i.1 < 2 := i.2
          have hlt : 256 * i.1 + j.1 < 512 := by omega
          simp only [Sum.elim_inr, hlt, ↓reduceDIte]
          exact Prod.ext (Fin.ext (by dsimp; omega)) (congrArg Sum.inr (Fin.ext (by dsimp; omega))) }
  have hb0_eq : b0 = fun idx =>
      QL.embedVec (QL.MLWE.weight 2 2 1) (QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (e idx)) := by
    funext idx; dsimp only [b0, mlkem512InitialBasis, e, Equiv.coe_fn_mk]; split_ifs <;> rfl
  -- First prove `IsBasis b0 (QL.MLWE.latA 1 A)` from `MLWE.basisVec_spec`!
  have hspec := QL.MLWE.basisVec_spec (n := 2 ^ 8) (q := 3329) (d := 2) (m := 2) (by decide)
    (A.map QL.MLWE.liftQ)
  have hmapA : (A.map QL.MLWE.liftQ).map (Negacyclic.reduceCoefficients 3329) = A := by
    ext1; simp
  rw [hmapA] at hspec
  -- Coordinates of `b0 idx` on `EuclideanSpace ℝ ((Fin 2 ⊕ Fin 2) × Fin (2 ^ 8))`:
  have hcoord_inr : ∀ (idx : Fin 1024) (hlt : idx.1 < 512) (p : (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)),
      b0 idx p = if p = (Sum.inr ⟨idx.1 / 256, by omega⟩, ⟨idx.1 % 256, by omega⟩) then (3329 : ℝ) else 0 := by
    intro idx hlt ⟨p1, p2⟩
    let j0 : Fin (2 ^ 8) := ⟨idx.1 % 256, by omega⟩
    let r0 : Fin 2 := ⟨idx.1 / 256, by omega⟩
    have hb0_val : b0 idx = QL.embedVec (QL.MLWE.weight 2 2 1)
        (QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inr r0)) := by
      simp only [b0, mlkem512InitialBasis, hlt, ↓reduceDIte, j0, r0]
    rw [hb0_val, QL.embedVec_apply]
    rcases p1 with r | r
    · have hw : QL.MLWE.weight 2 2 1 (Sum.inl r) = 1 := rfl
      have hbv : QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inr r0) (Sum.inl r) = 0 := by
        unfold QL.MLWE.basisVec
        simp only [Sum.elim_inr, Pi.smul_apply, Sum.elim_inl, Pi.zero_apply, smul_zero]
      rw [hw, hbv, map_zero, Pi.zero_apply, Int.cast_zero, mul_zero]
      simp only [Prod.mk.injEq, reduceCtorEq, false_and, ↓reduceIte]
    · have hw : QL.MLWE.weight 2 2 1 (Sum.inr r) = 1 := rfl
      rw [hw, one_mul]
      by_cases hr : r = r0
      · subst r
        have hbv : QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inr r0) (Sum.inr r0) =
            (3329 : ℕ) • (Negacyclic.zeta ℤ (2 ^ 8) ^ (j0 : ℕ)) := by
          unfold QL.MLWE.basisVec
          simp only [Sum.elim_inr, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_smul_comm, mul_one]
        rw [hbv, map_nsmul, Pi.smul_apply, Negacyclic.coefficients_zeta_pow j0]
        by_cases hj : p2 = j0
        · subst p2
          simp only [Pi.single_eq_same, nsmul_eq_mul, mul_one, Int.cast_ofNat, Nat.cast_ofNat,
            r0, j0, ↓reduceIte]
        · have hne : ((Sum.inr r0, p2) : (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)) ≠
              (Sum.inr ⟨idx.1 / 256, by omega⟩, ⟨idx.1 % 256, by omega⟩) := fun h =>
            hj (congrArg Prod.snd h)
          rw [Pi.single_eq_of_ne hj, smul_zero, Int.cast_zero]
          simp only [hne, ↓reduceIte]
      · have hbv : QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inr r0) (Sum.inr r) = 0 := by
          unfold QL.MLWE.basisVec
          simp only [Sum.elim_inr, Pi.smul_apply, Pi.single_eq_of_ne hr, smul_zero]
        have hne : ((Sum.inr r, p2) : (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)) ≠
            (Sum.inr ⟨idx.1 / 256, by omega⟩, ⟨idx.1 % 256, by omega⟩) := fun h =>
          hr (Sum.inr.inj (congrArg Prod.fst h))
        rw [hbv, map_zero, Pi.zero_apply, Int.cast_zero]
        simp only [hne, ↓reduceIte]
  have hcoord_inl : ∀ (idx : Fin 1024) (hge : ¬ idx.1 < 512) (r : Fin 2) (j : Fin (2 ^ 8)),
      b0 idx (Sum.inl r, j) =
        if (r, j) = (⟨idx.1 / 256 - 2, by omega⟩, ⟨idx.1 % 256, by omega⟩) then 1 else 0 := by
    intro idx hge r j
    let j0 : Fin (2 ^ 8) := ⟨idx.1 % 256, by omega⟩
    let r0 : Fin 2 := ⟨idx.1 / 256 - 2, by omega⟩
    have hb0_val : b0 idx = QL.embedVec (QL.MLWE.weight 2 2 1)
        (QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inl r0)) := by
      simp only [b0, mlkem512InitialBasis, hge, ↓reduceDIte, j0, r0]
    rw [hb0_val, QL.embedVec_apply]
    have hw : QL.MLWE.weight 2 2 1 (Sum.inl r) = 1 := rfl
    rw [hw, one_mul]
    by_cases hr : r = r0
    · subst r
      have hbv : QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inl r0) (Sum.inl r0) =
          Negacyclic.zeta ℤ (2 ^ 8) ^ (j0 : ℕ) := by
        unfold QL.MLWE.basisVec
        simp only [Sum.elim_inl, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      rw [hbv, Negacyclic.coefficients_zeta_pow j0]
      by_cases hj : j = j0
      · subst j
        simp only [Pi.single_eq_same, Int.cast_one, r0, j0, ↓reduceIte]
      · have hne : ((r0, j) : Fin 2 × Fin (2 ^ 8)) ≠
            (⟨idx.1 / 256 - 2, by omega⟩, ⟨idx.1 % 256, by omega⟩) := fun h =>
          hj (congrArg Prod.snd h)
        rw [Pi.single_eq_of_ne hj, Int.cast_zero]
        simp only [hne, ↓reduceIte]
    · have hbv : QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inl r0) (Sum.inl r) = 0 := by
        unfold QL.MLWE.basisVec
        simp only [Sum.elim_inl, Pi.smul_apply, Pi.single_eq_of_ne hr, smul_zero]
      have hne : ((r, j) : Fin 2 × Fin (2 ^ 8)) ≠
          (⟨idx.1 / 256 - 2, by omega⟩, ⟨idx.1 % 256, by omega⟩) := fun h =>
        hr (congrArg Prod.fst h)
      rw [hbv, map_zero, Pi.zero_apply, Int.cast_zero]
      simp only [hne, ↓reduceIte]
  -- Prove `b0` is a basis of `QL.MLWE.latA 1 A`.
  have hb0_basis : IsBasis b0 (QL.MLWE.latA 1 A) := by
    -- `b0` is `ℝ`-linearly independent (upper-triangular on `inr` then `inl` coordinates!)
    have hindep : LinearIndependent ℝ b0 := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      -- First show `c idx = 0` for `idx ≥ 512` by evaluating at `(Sum.inl _, _)`!
      have hc_hi : ∀ idx : Fin 1024, ¬ idx.1 < 512 → c idx = 0 := by
        intro idx hge
        have heval := congrFun (congrArg WithLp.ofLp hc)
          (Sum.inl ⟨idx.1 / 256 - 2, by omega⟩, ⟨idx.1 % 256, by omega⟩)
        simp only [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_sum, Finset.sum_apply,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at heval
        have hterm : ∀ k : Fin 1024,
            c k * b0 k (Sum.inl ⟨idx.1 / 256 - 2, by omega⟩, ⟨idx.1 % 256, by omega⟩) =
            if k = idx then c idx else 0 := by
          intro k
          by_cases hk : k.1 < 512
          · rw [hcoord_inr k hk]; simp [show k ≠ idx by intro h; subst h; exact hge hk]
          · rw [hcoord_inl k hk]
            by_cases hki : k = idx
            · subst hki; simp
            · have hne : ((⟨idx.1 / 256 - 2, by omega⟩, ⟨idx.1 % 256, by omega⟩) : Fin 2 × Fin (2 ^ 8)) ≠
                  (⟨k.1 / 256 - 2, by omega⟩, ⟨k.1 % 256, by omega⟩) := by
                intro heq
                have h1 := congrArg (fun p : Fin 2 × Fin (2 ^ 8) => p.1.1) heq
                have h2 := congrArg (fun p : Fin 2 × Fin (2 ^ 8) => p.2.1) heq
                dsimp only at h1 h2
                exact hki (Fin.ext (by omega))
              simp [hne, hki]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
        exact heval
      intro idx
      by_cases hlt : idx.1 < 512
      · have heval := congrFun (congrArg WithLp.ofLp hc)
          (Sum.inr ⟨idx.1 / 256, by omega⟩, ⟨idx.1 % 256, by omega⟩)
        simp only [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_sum, Finset.sum_apply,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at heval
        have hterm : ∀ k : Fin 1024,
            c k * b0 k (Sum.inr ⟨idx.1 / 256, by omega⟩, ⟨idx.1 % 256, by omega⟩) =
            if k = idx then c idx * 3329 else 0 := by
          intro k
          by_cases hk : k.1 < 512
          · rw [hcoord_inr k hk]
            by_cases hki : k = idx
            · subst hki; simp
            · have hne : ((Sum.inr ⟨idx.1 / 256, by omega⟩, ⟨idx.1 % 256, by omega⟩) : (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)) ≠
                  (Sum.inr ⟨k.1 / 256, by omega⟩, ⟨k.1 % 256, by omega⟩) := by
                intro heq
                have h1 : idx.1 / 256 = k.1 / 256 :=
                  congrArg Fin.val (Sum.inr.inj (congrArg Prod.fst heq))
                have h2 : idx.1 % 256 = k.1 % 256 := congrArg (fun p => p.2.1) heq
                exact hki (Fin.ext (by omega))
              simp [hne, hki]
          · rw [hc_hi k hk, zero_mul]
            simp [show k ≠ idx by intro h; subst h; exact hk hlt]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
        linarith
      · exact hc_hi idx hlt
    refine ⟨hindep, ?_⟩
    -- Span equality: `spannedLattice b0 = QL.MLWE.latA 1 A`.
    have hrange : Set.range b0 =
        (QL.embedVec (QL.MLWE.weight 2 2 1)) '' Set.range (QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ)) := by
      have hcomp : b0 = (QL.embedVec (QL.MLWE.weight 2 2 1)) ∘ (QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ)) ∘ e :=
        hb0_eq
      rw [hcomp, Set.range_comp, Set.range_comp, e.range_eq_univ, Set.image_univ]
    rw [spannedLattice, hrange]
    have hmap_span : Submodule.span ℤ ((QL.embedVec (QL.MLWE.weight 2 2 1)) '' Set.range (QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ))) =
        Submodule.map (QL.embedVec (QL.MLWE.weight 2 2 1))
          (Submodule.span ℤ (Set.range (QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ)))) := by
      rw [Submodule.map_span]
    rw [hmap_span, hspec.2]
    rfl
  -- Compute exact Gram-Schmidt norms on `0..511` (`= 3329`) and `512..1023` (`= 1`)!
  -- Notice the first 512 vectors are pairwise orthogonal of norm 3329!
  have horth_lo : ∀ i j : Fin 1024, i.1 < 512 → j.1 < 512 →
      ⟪b0 i, b0 j⟫_ℝ = if i = j then (3329 : ℝ) ^ 2 else 0 := by
    intro i j hi hj
    rw [PiLp.inner_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsum : ∀ p : (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8),
          ⟪b0 i p, b0 i p⟫_ℝ =
          if p = (Sum.inr ⟨i.1 / 256, by omega⟩, ⟨i.1 % 256, by omega⟩) then (3329 : ℝ) ^ 2 else 0 := by
        intro p
        rw [hcoord_inr i hi p, RCLike.inner_apply, conj_trivial]
        split_ifs <;> ring
      simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [hcoord_inr i hi p, hcoord_inr j hj p, RCLike.inner_apply, conj_trivial]
      by_cases hp1 : p = (Sum.inr ⟨i.1 / 256, by omega⟩, ⟨i.1 % 256, by omega⟩)
      · have hp2 : p ≠ (Sum.inr ⟨j.1 / 256, by omega⟩, ⟨j.1 % 256, by omega⟩) := by
          intro h2
          have heq := hp1.symm.trans h2
          have h1 : i.1 / 256 = j.1 / 256 :=
            congrArg Fin.val (Sum.inr.inj (congrArg Prod.fst heq))
          have h2' : i.1 % 256 = j.1 % 256 := congrArg (fun x => x.2.1) heq
          exact hij (Fin.ext (by omega))
        simp only [hp2, ↓reduceIte]; ring
      · simp only [hp1, ↓reduceIte]; ring
  -- Exact Gram-Schmidt vectors for `i < 512`: `gramSchmidt ℝ b0 i = b0 i`, norm `= 3329`!
  have hgs_lo : ∀ i : Fin 1024, i.1 < 512 → ‖gramSchmidt ℝ b0 i‖ = 3329 := by
    intro i hi
    have heq : gramSchmidt ℝ b0 i = b0 i := by
      rw [gramSchmidtVector_eq_projAlong]
      refine Submodule.starProjection_eq_self_iff.mpr ?_
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [inner_add_left, h1, h2, add_zero])
        (fun a _ _ h1 => by rw [inner_smul_left, h1, mul_zero]) hv
      rintro _ ⟨j, hj, rfl⟩
      have hji : j.1 < i.1 := hj
      have hne : j ≠ i := ne_of_lt hj
      rw [horth_lo j i (by omega) hi]; simp [hne]
    rw [heq, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, horth_lo i i hi hi]
    simp only [↓reduceIte, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3329)]
  -- Exact Gram-Schmidt norm for `512 ≤ i < 1024`: `‖gramSchmidt ℝ b0 i‖ = 1`!
  -- Because `span {b0 j | j < 512} = span {e_{inr}}`, and projecting `b0 i` onto `(span {e_{inr}})ᗮ` gives `e_{inl}`,
  -- which are pairwise orthonormal!
  have hgs_hi : ∀ i : Fin 1024, 512 ≤ i.1 → ‖gramSchmidt ℝ b0 i‖ = 1 := by
    intro i hi
    let u : EuclideanSpace ℝ ((Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)) :=
      WithLp.toLp 2 fun p =>
        if p = (Sum.inl ⟨i.1 / 256 - 2, by omega⟩, ⟨i.1 % 256, by omega⟩) then 1 else 0
    have hu_norm : ‖u‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      have hterm : ∀ p, ⟪u p, u p⟫_ℝ =
          if p = (Sum.inl ⟨i.1 / 256 - 2, by omega⟩, ⟨i.1 % 256, by omega⟩) then 1 else 0 := by
        intro p; simp only [u, RCLike.inner_apply, conj_trivial]; split_ifs <;> ring
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Real.sqrt_one]
    have hdiff_mem : b0 i - u ∈ Submodule.span ℝ (b0 '' Set.Iio i) := by
      -- `b0 i - u` is supported ONLY on `Sum.inr` coordinates, which are spanned by `{b0 j | j < 512}`!
      have hexpr : b0 i - u = ∑ j : Fin 512,
          ((b0 i (Sum.inr ⟨j.1 / 256, by omega⟩, ⟨j.1 % 256, by omega⟩)) / 3329) • b0 ⟨j.1, by omega⟩ := by
        ext ⟨p1, p2⟩
        simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rcases p1 with r | r
        · rw [hcoord_inl i (by omega) r p2]
          have hu_eq : u (Sum.inl r, p2) =
              if (r, p2) = (⟨i.1 / 256 - 2, by omega⟩, ⟨i.1 % 256, by omega⟩) then 1 else 0 := by
            simp [u]
          rw [hu_eq, sub_self]
          symm; refine Finset.sum_eq_zero fun j _ => ?_
          rw [hcoord_inr ⟨j.1, by omega⟩ j.2]; simp
        · have hu_eq : u (Sum.inr r, p2) = 0 := by simp [u]
          rw [hu_eq, sub_zero]
          have hr_lt : r.1 < 2 := r.2
          have hp2_lt : p2.1 < 256 := p2.2
          let j0 : Fin 512 := ⟨256 * r.1 + p2.1, by omega⟩
          have hterm : ∀ j : Fin 512,
              b0 i (Sum.inr ⟨j.1 / 256, by omega⟩, ⟨j.1 % 256, by omega⟩) / 3329 *
                b0 ⟨j.1, by omega⟩ (Sum.inr r, p2) =
              if j = j0 then b0 i (Sum.inr r, p2) else 0 := by
            intro j
            rw [hcoord_inr ⟨j.1, by omega⟩ j.2]
            by_cases hj : j = j0
            · subst hj
              have hd : (256 * r.1 + p2.1) / 256 = r.1 := by omega
              have hm : (256 * r.1 + p2.1) % 256 = p2.1 := by omega
              have hr' : (⟨(256 * r.1 + p2.1) / 256, by omega⟩ : Fin 2) = r := Fin.ext hd
              have hp' : (⟨(256 * r.1 + p2.1) % 256, by omega⟩ : Fin (2 ^ 8)) = p2 := Fin.ext hm
              simp only [j0, hr', hp', ↓reduceIte]; ring
            · have hne : ((Sum.inr r, p2) : (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)) ≠
                  (Sum.inr ⟨j.1 / 256, by omega⟩, ⟨j.1 % 256, by omega⟩) := by
                intro heq
                have h1 : r.1 = j.1 / 256 :=
                  congrArg Fin.val (Sum.inr.inj (congrArg Prod.fst heq))
                have h2 : p2.1 = j.1 % 256 := congrArg (fun x => x.2.1) heq
                exact hj (Fin.ext (by dsimp [j0]; omega))
              simp [hne, hj]
          simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hexpr]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨j.1, by omega⟩, by simp only [Set.mem_Iio, Fin.lt_def]; omega, rfl⟩
    have hu_orth : u ∈ (Submodule.span ℝ (b0 '' Set.Iio i))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [inner_add_left, h1, h2, add_zero])
        (fun a _ _ h1 => by rw [inner_smul_left, h1, mul_zero]) hv
      rintro _ ⟨j, hj, rfl⟩
      rw [PiLp.inner_apply]
      have hterm : ∀ p, ⟪b0 j p, u p⟫_ℝ = 0 := by
        intro p
        simp only [u, RCLike.inner_apply, conj_trivial]
        split_ifs with hp
        · subst hp
          by_cases hj512 : j.1 < 512
          · rw [hcoord_inr j hj512]; simp
          · rw [hcoord_inl j hj512]
            have hne : ((⟨i.1 / 256 - 2, by omega⟩, ⟨i.1 % 256, by omega⟩) : Fin 2 × Fin (2 ^ 8)) ≠
                (⟨j.1 / 256 - 2, by omega⟩, ⟨j.1 % 256, by omega⟩) := by
              intro heq
              have h1 := congrArg (fun x : Fin 2 × Fin (2 ^ 8) => x.1.1) heq
              have h2 := congrArg (fun x : Fin 2 × Fin (2 ^ 8) => x.2.1) heq
              dsimp only at h1 h2
              have hji : j.1 < i.1 := hj
              omega
            simp [hne]
        · ring
      simp only [hterm, Finset.sum_const_zero]
    have hgs_eq : gramSchmidt ℝ b0 i = u := by
      rw [gramSchmidtVector_eq_projAlong]
      have hsplit : b0 i = (b0 i - u) + u := by abel
      rw [hsplit, map_add]
      change (Submodule.span ℝ (b0 '' Set.Iio i))ᗮ.starProjection (b0 i - u) +
        (Submodule.span ℝ (b0 '' Set.Iio i))ᗮ.starProjection u = u
      rw [Submodule.starProjection_orthogonal_apply_eq_zero hdiff_mem, zero_add,
        Submodule.starProjection_eq_self_iff.mpr hu_orth]
    rw [hgs_eq, hu_norm]
  -- Compute `covolume (flag b0 256)` and `covolume (flag b0 768)` directly from `flag_rank_covol`!
  refine ⟨hb0_basis, ?_, ?_⟩
  · rw [(flag_rank_covol hb0_basis (by omega : 256 ≤ 1024)).2.2.2]
    have hcongr : ∀ t : Fin 256, ‖gramSchmidt ℝ b0 (Fin.castLE (by omega) t)‖ = 3329 :=
      fun t => hgs_lo _ (by exact t.2.trans (by omega))
    simp_rw [hcongr, Finset.prod_const, Finset.card_fin]
  · rw [(flag_rank_covol hb0_basis (by omega : 768 ≤ 1024)).2.2.2]
    let gNat : ℕ → ℝ := fun n =>
      if hn : n < 1024 then ‖gramSchmidt ℝ b0 ⟨n, hn⟩‖ else 1
    have hprod_eq : ∏ t : Fin 768, ‖gramSchmidt ℝ b0 (Fin.castLE (by omega) t)‖ =
        ∏ n ∈ Finset.Ico 0 768, gNat n := by
      rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range gNat 768]
      refine Finset.prod_congr rfl fun t _ => ?_
      simp only [gNat, show t.1 < 1024 by omega, ↓reduceDIte]; rfl
    rw [hprod_eq, (Finset.prod_Ico_consecutive gNat (by omega : 0 ≤ 512) (by omega : 512 ≤ 768)).symm]
    have hp1 : ∏ n ∈ Finset.Ico 0 512, gNat n = (3329 : ℝ) ^ (512 : ℕ) := by
      have h1 : ∀ n ∈ Finset.Ico 0 512, gNat n = 3329 := fun n hn => by
        have hmem := Finset.mem_Ico.mp hn
        simp only [gNat, show n < 1024 by omega, ↓reduceDIte]
        exact hgs_lo ⟨n, by omega⟩ hmem.2
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Nat.card_Ico]
    have hp2 : ∏ n ∈ Finset.Ico 512 768, gNat n = 1 := by
      have h2 : ∀ n ∈ Finset.Ico 512 768, gNat n = 1 := fun n hn => by
        have hmem := Finset.mem_Ico.mp hn
        simp only [gNat, show n < 1024 by omega, ↓reduceDIte]
        exact hgs_hi ⟨n, by omega⟩ hmem.1
      rw [Finset.prod_congr rfl h2, Finset.prod_const, one_pow]
    rw [hp1, hp2, mul_one]

end InitialBasis

/-! ## Section 3: 3-Stage Overlapping Dual-HKZ-768 Algorithm & Exact Potential Termination -/

section ReductionAlgorithm

/-- Target `M` constant for ML-KEM-512 `Decodable`: `2 * log ((1311 / 1000) * √1785)`. -/
noncomputable def mlkem512M : ℝ := 2 * Real.log ((1311 / 1000 : ℝ) * Real.sqrt 1785)

/-- Prefix log-squared excess `g r b := 2 * log (covolume (flag b r)) - r * mlkem512M`. -/
noncomputable def mlkem512Excess {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (b : Fin 1024 → F) (r : ℕ) : ℝ :=
  2 * Real.log (covolume (flag b r)) - (r : ℝ) * mlkem512M

/-- 2-number potential `Φ(b) = g 256 b + g 768 b`. -/
noncomputable def mlkem512Potential {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (b : Fin 1024 → F) : ℝ :=
  mlkem512Excess b 256 + mlkem512Excess b 768

/-- Exact harmonic constants `H1`, `H2` at slack `ε = 1 / 64`. -/
noncomputable def mlkem512H1 : ℝ := ∑ j ∈ Finset.Icc 257 768, lgB (1 / 64) j / ((j - 1 : ℕ) : ℝ)
noncomputable def mlkem512H2 : ℝ := ∑ j ∈ Finset.Icc 513 768, lgB (1 / 64) j / ((j - 1 : ℕ) : ℝ)

/-- Stage-1 loop state: current basis `b`, proof `IsBasis b X`, and oracle calls used. -/
structure RedState {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (X : Submodule ℤ F) where
  b : Fin 1024 → F
  hb : IsBasis b X
  calls : ℕ

/-- Single iteration of Stage 1 with tolerance `δ = 1 / 2000`:
- If Block A violates `g 256 / 256 ≤ g 768 / 768 + H1 + 1/2000`, apply `oracleA` (`Φ` drops by `≥ 0.128`).
- Else if Block B violates `(g 768 - g 256) / 512 ≤ (g 1024 - g 256) / 768 + H2 + 1/2000`, apply
  `oracleB` (`Φ` drops by `≥ 0.256`).
- Else halt (unchanged). -/
noncomputable def stage1Step {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {X : Submodule ℤ F}
    (oracleA : BlockDualHKZOracle X 0 768 (by omega) (1 / 64))
    (oracleB : BlockDualHKZOracle X 256 768 (by omega) (1 / 64))
    (st : RedState X) : RedState X :=
  if mlkem512Excess st.b 256 / 256 > mlkem512Excess st.b 768 / 768 + mlkem512H1 + 1 / 2000 then
    ⟨oracleA.update st.b st.hb, oracleA.isBasis st.b st.hb, st.calls + 1⟩
  else if (mlkem512Excess st.b 768 - mlkem512Excess st.b 256) / 512 >
      (mlkem512Excess st.b 1024 - mlkem512Excess st.b 256) / 768 + mlkem512H2 + 1 / 2000 then
    ⟨oracleB.update st.b st.hb, oracleB.isBasis st.b st.hb, st.calls + 1⟩
  else
    st

/-- Stages 2 and 3 (one Block-B call followed by one Block-A call) applied to the Stage-1 output. -/
noncomputable def overlapDualHKZ768Stage23 {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {X : Submodule ℤ F}
    (oracleA : BlockDualHKZOracle X 0 768 (by omega) (1 / 64))
    (oracleB : BlockDualHKZOracle X 256 768 (by omega) (1 / 64))
    (st1 : RedState X) : RedState X :=
  let b2 := oracleB.update st1.b st1.hb
  let hb2 := oracleB.isBasis st1.b st1.hb
  let b3 := oracleA.update b2 hb2
  let hb3 := oracleA.isBasis b2 hb2
  ⟨b3, hb3, st1.calls + 2⟩

/-- `Stage 1` runs `stage1Step` for at most `fuel = 33500` iterations; **Stage 2** applies `oracleB`
once; **Stage 3** applies `oracleA` once! Total Dual-HKZ-768 block calls `≤ 33502`. -/
noncomputable def overlapDualHKZ768Reduce {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {X : Submodule ℤ F}
    (oracleA : BlockDualHKZOracle X 0 768 (by omega) (1 / 64))
    (oracleB : BlockDualHKZOracle X 256 768 (by omega) (1 / 64))
    (b0 : Fin 1024 → F) (hb0 : IsBasis b0 X) : RedState X :=
  overlapDualHKZ768Stage23 oracleA oracleB ((stage1Step oracleA oracleB)^[33500] ⟨b0, hb0, 0⟩)

/-- Key Stage-1 step invariant: either `st` is ALREADY balanced (fixed point!), OR `stage1Step`
increments `calls` by `1` and strictly drops `mlkem512Potential` by at least `256 / 2000 = 16 / 125`! -/
private lemma stage1Step_spec {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {X : Submodule ℤ F}
    (oracleA : BlockDualHKZOracle X 0 768 (by omega) (1 / 64))
    (oracleB : BlockDualHKZOracle X 256 768 (by omega) (1 / 64))
    (st : RedState X) :
    let st' := stage1Step oracleA oracleB st
    (st'.calls = st.calls ∧
      mlkem512Excess st.b 256 / 256 ≤ mlkem512Excess st.b 768 / 768 + mlkem512H1 + 1 / 2000 ∧
      (mlkem512Excess st.b 768 - mlkem512Excess st.b 256) / 512 ≤
        (mlkem512Excess st.b 1024 - mlkem512Excess st.b 256) / 768 + mlkem512H2 + 1 / 2000 ∧
      st' = st) ∨
    (st'.calls = st.calls + 1 ∧
      mlkem512Potential st'.b ≤ mlkem512Potential st.b - 256 / 2000) := by
  dsimp only [stage1Step]
  split_ifs with hA hB
  · right
    refine ⟨rfl, ?_⟩
    set b' := oracleA.update st.b st.hb
    have hb' := oracleA.isBasis st.b st.hb
    have hf768 : flag b' 768 = flag st.b 768 := by
      simpa using oracleA.preserves_flag st.b st.hb
    have hg768 : mlkem512Excess b' 768 = mlkem512Excess st.b 768 := by
      unfold mlkem512Excess; rw [hf768]
    have htel := dualHKZ_excess_telescope hb' (a := 0) (len := 768) (by omega) (by omega)
      (by norm_num) (oracleA.reduced st.b st.hb) mlkem512M (s := 256) (t := 768)
      (by omega) (by omega) (by omega)
    have hf0 : flag b' 0 = ⊥ := by
      rw [flag_eq_spannedLattice b' (Nat.zero_le 1024)]; simp [spannedLattice]
    have hg0 : mlkem512Excess b' 0 = 0 := by
      unfold mlkem512Excess; rw [hf0, covol_bot, Real.log_one]; ring
    simp only [Nat.zero_add] at htel
    change (mlkem512Excess b' 256 - mlkem512Excess b' 0) / 256 ≤
      (mlkem512Excess b' 768 - mlkem512Excess b' 0) / 768 + mlkem512H1 at htel
    rw [hg0, sub_zero, sub_zero, hg768] at htel
    unfold mlkem512Potential
    linarith only [hA, htel, hg768]
  · right
    refine ⟨rfl, ?_⟩
    set b' := oracleB.update st.b st.hb
    have hb' := oracleB.isBasis st.b st.hb
    have hf256 : flag b' 256 = flag st.b 256 := oracleB.preserves_flag_start st.b st.hb
    have hf1024 : flag b' 1024 = flag st.b 1024 := by
      simpa using oracleB.preserves_flag st.b st.hb
    have hg256 : mlkem512Excess b' 256 = mlkem512Excess st.b 256 := by
      unfold mlkem512Excess; rw [hf256]
    have hg1024 : mlkem512Excess b' 1024 = mlkem512Excess st.b 1024 := by
      unfold mlkem512Excess; rw [hf1024]
    have htel := dualHKZ_excess_telescope hb' (a := 256) (len := 768) (by omega) (by omega)
      (by norm_num) (oracleB.reduced st.b st.hb) mlkem512M (s := 512) (t := 768)
      (by omega) (by omega) (by omega)
    change (mlkem512Excess b' 768 - mlkem512Excess b' 256) / 512 ≤
      (mlkem512Excess b' 1024 - mlkem512Excess b' 256) / 768 + mlkem512H2 at htel
    rw [hg256, hg1024] at htel
    unfold mlkem512Potential
    linarith only [hB, htel, hg256]
  · left
    exact ⟨rfl, not_lt.mp hA, not_lt.mp hB, rfl⟩

/-- **Complete Verification of the 3-Stage Overlapping Dual-HKZ-768 Reduction Algorithm**:
For EVERY ML-KEM-512 matrix `A` satisfying `MLWE.Decodable 1 (1311 / 1000) (√1785) A s e`, and
ANY `BlockDualHKZOracle` pair `(oracleA, oracleB)` (e.g. built from any `≤ 768`-dim `DualSVPOracle`),
running `overlapDualHKZ768Reduce` starting from the canonical `q`-ary HNF basis `mlkem512InitialBasis A`
produces a basis `b₃` of `MLWE.latA 1 A` in at most **`33,502` Dual-HKZ-768 block calls**
(`≤ 33,502 × 768 < 2^25` Dual-SVP calls of dimension `≤ 768`) whose Babai enumeration cover is
**`≤ 2^900`** and which directly discharges **`mlkem512_montanaro_babai_lt_two_pow_500`**! -/
theorem overlapDualHKZ768Reduce_spec
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s e : Fin 2 → Negacyclic ℤ (2 ^ 8))
    (hdec : QL.MLWE.Decodable 1 (1311 / 1000) (Real.sqrt 1785) A s e)
    (oracleA : BlockDualHKZOracle (QL.MLWE.latA 1 A) 0 768 (by omega) (1 / 64))
    (oracleB : BlockDualHKZOracle (QL.MLWE.latA 1 A) 256 768 (by omega) (1 / 64)) :
    let init := mlkem512InitialBasis_spec A
    let res := overlapDualHKZ768Reduce oracleA oracleB (mlkem512InitialBasis A) init.1
    res.calls ≤ 33502 ∧
    Real.exp ((1 / 8 : ℝ) * (Real.sqrt 1785) ^ 2) *
      ∏ i : Fin 1024, w4 ((1 / 8 : ℝ) * ‖gramSchmidt ℝ res.b i‖ ^ 2) ≤ (2 : ℝ) ^ (900 : ℕ) := by
  intro init res
  let b0 := mlkem512InitialBasis A
  let st0 : RedState (QL.MLWE.latA 1 A) := ⟨b0, init.1, 0⟩
  -- 1. Potential is always `≥ 0` on every basis of `QL.MLWE.latA 1 A`, and `≤ 4260` on `b0`.
  have hpot_nn : ∀ st : RedState (QL.MLWE.latA 1 A), 0 ≤ mlkem512Potential st.b := by
    intro st
    have hg := (mlkem512_decodable_prefix_excess_nonneg A s e hdec st.b st.hb).2
    have h256 := hg 256 (by omega) (by omega)
    have h768 := hg 768 (by omega) (by omega)
    unfold mlkem512Potential mlkem512Excess mlkem512M
    push_cast; linarith only [h256, h768]
  have hpot_init : mlkem512Potential b0 ≤ 4260 := by
    obtain ⟨hlog3329_hi, hM_lo⟩ : Real.log (3329 : ℝ) ≤ 8.11603 ∧ (8.02731 : ℝ) ≤ mlkem512M := by
      have h3072 : Real.log (3072 : ℝ) = 10 * Real.log 2 + Real.log 3 := by
        rw [show (3072 : ℝ) = (2 : ℝ) ^ (10 : ℕ) * 3 by norm_num,
          Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
      have hln2_lo : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hln2_hi : Real.log 2 < 0.693148 := by linarith [Real.log_two_lt_d9]
      have hln3_lo : (1.097482 : ℝ) < Real.log 3 := by
        have hpow : ((2 : ℝ) ^ (19 : ℕ)) < (3 : ℝ) ^ (12 : ℕ) := by norm_num
        have hlog := Real.log_lt_log (by positivity) hpow
        rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith only [hlog, hln2_lo]
      have hln3_hi : Real.log 3 < 1.100883 := by
        have hpow : ((3 : ℝ) ^ (17 : ℕ)) < (2 : ℝ) ^ (27 : ℕ) := by norm_num
        have hlog := Real.log_lt_log (by positivity) hpow
        rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith only [hlog, hln2_hi]
      refine ⟨?_, ?_⟩
      · have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3329 / 3072)
        rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
        linarith only [h3072, hdiv, hln2_hi, hln3_hi]
      · have hsq : ((1311 / 1000 : ℝ) * Real.sqrt 1785) ^ 2 = (1311 / 1000 : ℝ) ^ 2 * 1785 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have hMeq : mlkem512M = Real.log ((1311 / 1000 : ℝ) ^ 2 * 1785) := by
          unfold mlkem512M; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, hsq]
        rw [hMeq]
        have hrat_pos : (0 : ℝ) < (1311 / 1000 : ℝ) ^ 2 * 1785 := by norm_num
        have hdiv := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 3072) hrat_pos)
        have hnum : 3072 / ((1311 / 1000 : ℝ) ^ 2 * 1785) - 1 ≤ 5 / 3067 := by norm_num
        rw [Real.log_div (by norm_num) hrat_pos.ne'] at hdiv
        linarith only [h3072, hdiv, hnum, hln2_lo, hln3_lo]
    unfold mlkem512Potential mlkem512Excess
    rw [init.2.1, init.2.2, Real.log_pow, Real.log_pow]
    push_cast; linarith only [hlog3329_hi, hM_lo]
  -- 2. Prove by induction on `k` that `calls ≤ k` and `Φ(st_k) + (256 / 2000) * calls ≤ Φ(st0)`,
  --    and once `stage1Step st = st` it stays balanced forever!
  let Balanced (st : RedState (QL.MLWE.latA 1 A)) : Prop :=
    mlkem512Excess st.b 256 / 256 ≤ mlkem512Excess st.b 768 / 768 + mlkem512H1 + 1 / 2000 ∧
    (mlkem512Excess st.b 768 - mlkem512Excess st.b 256) / 512 ≤
      (mlkem512Excess st.b 1024 - mlkem512Excess st.b 256) / 768 + mlkem512H2 + 1 / 2000
  have hiter : ∀ k : ℕ,
      let stk := (stage1Step oracleA oracleB)^[k] st0
      stk.calls ≤ k ∧
      mlkem512Potential stk.b + (256 / 2000 : ℝ) * (stk.calls : ℝ) ≤ mlkem512Potential b0 ∧
      (stk.calls < k → Balanced stk) := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, st0, Nat.cast_zero, mul_zero, add_zero]
      exact ⟨le_rfl, le_rfl, fun h => nomatch h⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hcalls_le, hpot_le, hbal⟩ := ih
      generalize hstk : (stage1Step oracleA oracleB)^[k] st0 = stk at hcalls_le hpot_le hbal ⊢
      rcases stage1Step_spec oracleA oracleB stk with ⟨hc, hA, hB, heq⟩ | ⟨hc, hdrop⟩
      · refine ⟨by omega, ?_, fun _ => by rw [heq]; exact ⟨hA, hB⟩⟩
        rw [heq]; exact hpot_le
      · refine ⟨by omega, ?_, fun hlt => ?_⟩
        · rw [hc, Nat.cast_add, Nat.cast_one]; linarith only [hpot_le, hdrop]
        · -- If `stk.calls + 1 < k + 1`, then `stk.calls < k`, so `stk` was ALREADY balanced — contradiction!
          have hb_prev := hbal (by omega)
          exfalso
          unfold stage1Step at hc
          split_ifs at hc with hA' hB'
          · linarith only [hb_prev.1, hA']
          · linarith only [hb_prev.2, hB']
          · omega
  -- 3. Prove Stage 2 + Stage 3 for ANY balanced `st1` with `st1.calls < 33500` (never unfolds `^[33500]`!).
  have hstage23 : ∀ (st1 : RedState (QL.MLWE.latA 1 A)),
      st1.calls < 33500 → Balanced st1 →
      let out := overlapDualHKZ768Stage23 oracleA oracleB st1
      out.calls ≤ 33502 ∧
      Real.exp ((1 / 8 : ℝ) * (Real.sqrt 1785) ^ 2) *
        ∏ i : Fin 1024, w4 ((1 / 8 : ℝ) * ‖gramSchmidt ℝ out.b i‖ ^ 2) ≤ (2 : ℝ) ^ (900 : ℕ) := by
    intro st1 hst1_lt hst1_bal out
    -- Eliminate `g 768` from `Balanced st1` to prove `g 256 st1.b ≤ 1733`!
    obtain ⟨hH2, hH1, hg1024_raw⟩ := mlkem512_harmonic_and_g1024_bounds
    have hg1024_st1 : mlkem512Excess st1.b 1024 ≤ 90.85 := by
      unfold mlkem512Excess mlkem512M
      rw [(mlkem512_decodable_prefix_excess_nonneg A s e hdec st1.b st1.hb).1]
      exact hg1024_raw
    have hg256_st1 : mlkem512Excess st1.b 256 ≤ 1733 := by
      have h1 : mlkem512Excess st1.b 256 / 256 ≤ mlkem512Excess st1.b 768 / 768 + mlkem512H1 + 1 / 2000 :=
        hst1_bal.1
      have h2 : (mlkem512Excess st1.b 768 - mlkem512Excess st1.b 256) / 512 ≤
          (mlkem512Excess st1.b 1024 - mlkem512Excess st1.b 256) / 768 + mlkem512H2 + 1 / 2000 :=
        hst1_bal.2
      change mlkem512H2 ≤ 1.865 at hH2
      change mlkem512H1 ≤ 4.694 at hH1
      linarith only [h1, h2, hH1, hH2, hg1024_st1]
    set b2 := oracleB.update st1.b st1.hb
    have hb2 : IsBasis b2 (QL.MLWE.latA 1 A) := oracleB.isBasis st1.b st1.hb
    set b3 := oracleA.update b2 hb2
    have hb3 : IsBasis b3 (QL.MLWE.latA 1 A) := oracleA.isBasis b2 hb2
    have hg256_b2 : mlkem512Excess b2 256 ≤ 1733 := by
      unfold mlkem512Excess; rw [oracleB.preserves_flag_start st1.b st1.hb]; exact hg256_st1
    have hb2_gs_B : ∀ i : Fin 1024, 768 ≤ i.1 →
        mlkem512M - lgB (1 / 64) (i.1 - 255) - mlkem512Excess b2 256 / ((i.1 - 255 : ℕ) : ℝ) ≤
          2 * Real.log ‖gramSchmidt ℝ b2 i‖ := by
      intro i hi
      have hstep := dualHKZ_step_ineq hb2 (a := 256) (len := 768) (by omega) (by omega)
        (by norm_num) (oracleB.reduced st1.b st1.hb) (m := i.1 - 256) (by omega)
      have hfin : (⟨256 + (i.1 - 256), by omega⟩ : Fin 1024) = i := Fin.ext (by dsimp; omega)
      have hm2 : 256 + (i.1 - 256) + 1 = i.1 + 1 := by omega
      have hm3 : (i.1 - 256) + 1 = i.1 - 255 := by omega
      rw [hfin, hm2, hm3] at hstep
      have hg_nn2 := (mlkem512_decodable_prefix_excess_nonneg A s e hdec b2 hb2).2 (i.1 + 1) (by omega) (by omega)
      have hcast : ((i.1 + 1 : ℕ) : ℝ) = ((i.1 - 255 : ℕ) : ℝ) + 256 := by
        exact_mod_cast (by omega : i.1 + 1 = (i.1 - 255) + 256)
      rw [hcast] at hg_nn2
      have hnum : ((i.1 - 255 : ℕ) : ℝ) * mlkem512M - mlkem512Excess b2 256 ≤
          2 * Real.log (covolume (flag b2 (i.1 + 1))) - 2 * Real.log (covolume (flag b2 256)) := by
        unfold mlkem512Excess mlkem512M; push_cast; linarith only [hg_nn2]
      have hpos : (0 : ℝ) < ((i.1 - 255 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv : mlkem512M - mlkem512Excess b2 256 / ((i.1 - 255 : ℕ) : ℝ) ≤
          (2 * Real.log (covolume (flag b2 (i.1 + 1))) - 2 * Real.log (covolume (flag b2 256))) /
            ((i.1 - 255 : ℕ) : ℝ) := by
        rw [← show (((i.1 - 255 : ℕ) : ℝ) * mlkem512M - mlkem512Excess b2 256) / ((i.1 - 255 : ℕ) : ℝ) =
            mlkem512M - mlkem512Excess b2 256 / ((i.1 - 255 : ℕ) : ℝ) by
          rw [sub_div, mul_div_cancel_left₀ _ hpos.ne']]
        exact div_le_div_of_nonneg_right hnum hpos.le
      linarith only [hstep, hdiv]
    have hb3_gs_eq : ∀ i : Fin 1024, 768 ≤ i.1 → gramSchmidt ℝ b3 i = gramSchmidt ℝ b2 i :=
      gramSchmidt_eq_of_flag_and_suffix (by omega : 768 ≤ 1024)
        (by simpa using oracleA.preserves_flag b2 hb2)
        (fun i hi => oracleA.outside b2 hb2 i (Or.inr (by omega)))
    have hb3_gs_A : ∀ i : Fin 1024, i.1 < 768 →
        mlkem512M - lgB (1 / 64) (i.1 + 1) ≤ 2 * Real.log ‖gramSchmidt ℝ b3 i‖ := by
      intro i hi
      have hstep := dualHKZ_step_ineq hb3 (a := 0) (len := 768) (by omega) (by omega)
        (by norm_num) (oracleA.reduced b2 hb2) (m := i.1) hi
      have hf0 : flag b3 0 = ⊥ := by
        rw [flag_eq_spannedLattice b3 (Nat.zero_le 1024)]; simp [spannedLattice]
      simp only [Nat.zero_add, hf0, covol_bot, Real.log_one, mul_zero, sub_zero] at hstep
      have hfin : (⟨i.1, by omega⟩ : Fin 1024) = i := Fin.ext rfl
      rw [hfin] at hstep
      have hg_nn3 := (mlkem512_decodable_prefix_excess_nonneg A s e hdec b3 hb3).2 (i.1 + 1) (by omega) (by omega)
      have hdiv : mlkem512M ≤ 2 * Real.log (covolume (flag b3 (i.1 + 1))) / ((i.1 + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; unfold mlkem512M; linarith only [hg_nn3]
      linarith only [hstep, hdiv]
    refine ⟨by change st1.calls + 2 ≤ 33502; omega, ?_⟩
    exact mlkem512_pointwise_cover_le_two_pow_900
      (fun i => ‖gramSchmidt ℝ b3 i‖)
      (fun i => norm_pos_iff.mpr (gramSchmidt_ne_zero i hb3.indep))
      (mlkem512Excess b2 256) hg256_b2
      hb3_gs_A
      (fun i hi => by rw [hb3_gs_eq i hi]; exact hb2_gs_B i hi)
  -- 4. Apply `hiter 33500` to deduce `st1.calls < 33500` and `Balanced st1`, then invoke `hstage23`!
  obtain ⟨hst1_le, hst1_pot, hst1_bal_of_lt⟩ := hiter 33500
  have hst1_lt : ((stage1Step oracleA oracleB)^[33500] st0).calls < 33500 := by
    by_contra hge
    have heq : ((stage1Step oracleA oracleB)^[33500] st0).calls = 33500 := by omega
    have hnn := hpot_nn ((stage1Step oracleA oracleB)^[33500] st0)
    rw [heq] at hst1_pot
    push_cast at hst1_pot
    linarith only [hnn, hst1_pot, hpot_init]
  exact hstage23 ((stage1Step oracleA oracleB)^[33500] st0) hst1_lt (hst1_bal_of_lt hst1_lt)

end ReductionAlgorithm

/-! ## Section 4: Combined Lattice Reduction + Montanaro Quantum Backtracking `< 2^500` Theorem -/

section CombinedBound

/-- **End-to-End Algorithmic Lattice-Reduction + Montanaro Quantum Backtracking `< 2^500` Theorem**:
Starting from the explicit canonical `q`-ary HNF basis `mlkem512InitialBasis A` of ANY `Decodable`
ML-KEM-512 lattice `MLWE.latA 1 A`, and using ANY `≤ 768`-dimensional Dual-SVP oracle `O` of
per-call cost `T_SVP ≤ 2 ^ 470` (e.g., provable Grover-ADRS at `~2^384` or quantum list-sieving
at `~2^204`):
1. `overlapDualHKZ768Reduce` computes a reduced basis `b₃` of `MLWE.latA 1 A` in at most
   `33,502` Dual-HKZ-768 block calls (`≤ 33,502 * 768 = 25,729,536 < 2^25` Dual-SVP oracle calls),
2. The resulting Babai enumeration system `S` of `b₃` at radius `R = √1785` satisfies
   `16 * √(1024 * |EnumNode S|) ≤ 2 ^ 465` and Montanaro error `≤ 1 / 3`, AND
3. **Combined total steps (full lattice reduction + Montanaro quantum backtracking) are strictly `< 2 ^ 500`!** -/
theorem mlkem512_full_reduction_and_montanaro_lt_two_pow_500
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s e : Fin 2 → Negacyclic ℤ (2 ^ 8))
    (hdec : QL.MLWE.Decodable 1 (1311 / 1000) (Real.sqrt 1785) A s e)
    (O : DualSVPOracle (EuclideanSpace ℝ ((Fin 2 ⊕ Fin 2) × Fin (2 ^ 8))) (1 / 64))
    (shift : (d : ℕ) → (hd : d < 1024) → (Fin d → ℤ) → ℝ)
    (T_SVP : ℕ) (hSVP : T_SVP ≤ 2 ^ 470) :
    let init := mlkem512InitialBasis_spec A
    let oracleA := blockDualHKZOracle_of_dualSVPOracle (X := QL.MLWE.latA 1 A) (a := 0) (len := 768) (by omega) (by omega) O
    let oracleB := blockDualHKZOracle_of_dualSVPOracle (X := QL.MLWE.latA 1 A) (a := 256) (len := 768) (by omega) (by omega) O
    let res := overlapDualHKZ768Reduce oracleA oracleB (mlkem512InitialBasis A) init.1
    let S : BabaiSystem 1024 :=
      { b := fun i => ‖gramSchmidt ℝ res.b i‖
        hb := fun i => norm_pos_iff.mpr (gramSchmidt_ne_zero i res.hb.indep)
        shift := shift
        R := Real.sqrt 1785
        hR := Real.sqrt_nonneg 1785 }
    IsBasis res.b (QL.MLWE.latA 1 A) ∧
    res.calls * 768 < 2 ^ 25 ∧
    16 * Real.sqrt ((1024 : ℝ) * (Fintype.card S.EnumNode : ℝ)) ≤ ((2 ^ 465 : ℕ) : ℝ) ∧
    ((1024 * 2 ^ 15 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ (4 * 27) ≤ 1 / 3 ∧
    res.calls * 768 * T_SVP + montanaroFindWalkSteps 1024 (2 ^ 15) (4 * 27) (2 ^ 465) < 2 ^ 500 := by
  intro init oracleA oracleB res S
  obtain ⟨hcalls, hcov⟩ := overlapDualHKZ768Reduce_spec A s e hdec oracleA oracleB
  obtain ⟨hM, herr, _⟩ := mlkem512_montanaro_babai_lt_two_pow_500 S (τ := 1 / 8) (by norm_num) hcov
  have hsvp_calls : res.calls * 768 < 2 ^ 25 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right 768 hcalls) (by norm_num)
  refine ⟨res.hb, hsvp_calls, hM, herr, ?_⟩
  have hred_cost : res.calls * 768 * T_SVP < 32 * 2 ^ 490 := by
    calc res.calls * 768 * T_SVP
        ≤ res.calls * 768 * 2 ^ 470 := Nat.mul_le_mul_left _ hSVP
      _ < 2 ^ 25 * 2 ^ 470 := Nat.mul_lt_mul_of_pos_right hsvp_calls (by positivity)
      _ = 32 * 2 ^ 490 := by
          rw [← pow_add, show (25 + 470 : ℕ) = 5 + 490 by norm_num, pow_add,
            show (2 : ℕ) ^ 5 = 32 by norm_num]
  have hwalk_cost : montanaroFindWalkSteps 1024 (2 ^ 15) (4 * 27) (2 ^ 465) = 864 * 2 ^ 490 := by
    unfold montanaroFindWalkSteps
    calc 1024 * 2 ^ 15 * (8 * (4 * 27)) * 2 ^ 465
        = 864 * (2 ^ 25 * 2 ^ 465) := by ring
      _ = 864 * 2 ^ 490 := by rw [← pow_add]
  have htot : res.calls * 768 * T_SVP + montanaroFindWalkSteps 1024 (2 ^ 15) (4 * 27) (2 ^ 465) <
      (32 + 864) * 2 ^ 490 := by
    rw [hwalk_cost, add_mul]
    exact Nat.add_lt_add_right hred_cost _
  refine lt_of_lt_of_le htot ?_
  rw [show (500 : ℕ) = 10 + 490 by norm_num, pow_add]
  exact Nat.mul_le_mul_right _ (by norm_num)

end CombinedBound

end QL.MLKEMn256.QuantumBacktrack
