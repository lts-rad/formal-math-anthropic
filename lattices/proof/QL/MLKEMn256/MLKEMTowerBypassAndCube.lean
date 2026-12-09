/-
Copyright (c) 2026. All rights reserved.
-/

-- NOTE: deliberately no `module` header in this file, matching `MLKEMDirectFiltrationBridge.lean`
-- and `MLKEMDirectLayerCircuits.lean`, so all declarations are immediately visible to consumers.

import QL.P01.Tower.Restriction
import QL.P01.Tower.Slope
import QL.P01.RankTwoOracle.Basic
import QL.MLKEMn256.MLKEMDirectFiltrationBridge

/-!
# Tower-Bypass Direct Lifting (`ℤ → 𝓞₁₂₈`) & Non-Degenerate `K`-Direction `TernaryCube`

This module contributes two genuinely constructive pieces toward computing the Harder–Narasimhan
filtration and recovering ML-KEM-512 / 768 / 1024 secrets below `2^256` without `P01`'s galactic
Weyl-lift tower recursion:

## Part 1: Direct 7-Fold Tower-Bypass Lifting (`EN 0 = ℚ → EN 7 = E₁₂₈ = ℚ(ζ₅₁₂)⁺`)

In `P01` (`Construction 23.4` / `QL.P01.RankTwo.Up`), answering a single `RankTwo` query over
`EN 7 = E₁₂₈` (a rank-2 `𝓞₁₂₈`-lattice `Π = (𝓞₁₂₈², 𝔤_{r,t})` of `ℤ`-dimension `2 · 128 = 256`)
recurses 7 times down the tower `E₁₂₈ ⊃ E₆₄ ⊃ … ⊃ E₁ = ℚ`, calling `Approx` (and hence `Boot`
with `dimV > 2^78000`) at rank 4 over every intermediate ring.

By iterating `Lemma 23.1(e)` (`HermitianLattice.isIntegralForm_liftForm`) and `Lemma 23.1(d)`
(`HermitianLattice.deg_le_deg_cut_upSpan`) `k` times directly from `EN 0 = ℚ` to `EN k`:

1. **`resTower k M`**: restricts scalars `k` times from `EN k` down to `EN 0 = ℚ`, producing a
   `(2^k · |ι|)`-dimensional lattice over `EN 0 = ℚ` (`ON 0 = ℤ`). At `k = 7, ι = Fin 2`
   (ML-KEM's `RankTwo.Query (EN 7)`), this is a **256-dimensional `ℤ`-lattice**.
2. **`liftFormTower k M F₀`** & **`isIntegralForm_liftFormTower`**: lifts **any** symmetric
   `ℤ`-integral form `F₀` on `resTower k M` satisfying `c₁ • g_ℤ ≤ F₀ ≤ c₂ • g_ℤ` (`0 < c₁`)
   explicitly to a totally positive definite `ON k`-integral form `F_k` on `M` satisfying
   `8^k · c₁ • g ≤ F_k ≤ 8^k · c₂ • g` — **preserving the exact condition number `c₂ / c₁`**
   with zero intermediate `Approx` / `Boot` calls (`8^7 = 2^21`).
3. **`liftLineTower k M l₀`** & **`deg_le_deg_liftLineTower`**: lifts **any** saturated rank-1
   `ℤ`-sublattice `l₀` of `resTower k M` to a saturated rank-1 `ON k`-submodule of `M` with
   **zero degree loss** (`deg(l₀) ≤ deg(liftLineTower k M l₀)`).
4. **`rankTwo_EN7_correct_of_Z256_oracle`**: completely bypasses `P01`'s 7-level `RankTwo`
   recursion at `N = 128`, reducing `RankTwo.Query.Correct` over `EN 7` directly to a single
   256-dimensional `ℤ`-lattice oracle (e.g., deterministic Slide-64 in `2^128` or ADRS15 Slide-128
   in `2^145 ≪ 2^256`).

## Part 2: Non-Degenerate `K`-Direction `TernaryCube` Pack Procedure

`MLKEMDirectFiltrationBridge.lean`'s `mkStage34TupleCubeProc` zeros its `vecs` output block
(`zeroVecProc (K * (d * 256)) vecs`), collapsing the `3^K`-element `TernaryCube` to its single
centre. Here we construct:

5. **`mkStage34TupleWithVecs`** & **`mkStage34TupleWithVecsProc`**: an executable `Crypto.Lang`
   procedure that takes **both** a centre `s_cand : vec (d * 256)` and `K` genuine short directions
   `vecs_in : vec (K * (d * 256))` and copies `vecs_in` directly into the Stage 3-4 `vecs` register.
6. **`den_mkStage34TupleWithVecsProc`**: exact existential-free denotational semantics.
7. **`filtrationCentre_mkStage34TupleWithVecs`** & **`stage34DecodableTuple_of_nondeg_cube_*`**:
   proves that for small centres, `babaiRoundSpec` recovers `centre` identically while preserving
   all `K` directions `vecs_in` untouched, so any quantum/classical stage placing
   `keySecretWords key ∈ TernaryCube centre vecs_in` (genuinely using the `3^K = 81 / 81 / 59049`
   cube) discharges `Stage34DecodableTuple` for ML-KEM-512 / 768 / 1024.

## Part 3: Quantitative Sub-`2^256` Budget Certification

8. **`mlkem_tower_bypass_sub256_budgets`**: certifies exact integer bounds for the 256-dim
   Tower-Bypass `RankTwo_{128}` (`2^7 * 2 = 256`, `8^7 = 2^21`, `2^(2*64) = 2^128 < 2^256`,
   `2^128 * 128^4 = 2^156 < 2^256`, `2^7 * 5 = 640`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm Crypto.Quantum
open QL QL.Minimal QL.Minimal.MLKEMLike QL.MLWE QL.KEM
open Matrix NumberField Module

/-! ## Part 1: Direct `k`-Fold Tower-Bypass Lifting (`EN 0 → EN k`) -/

/-- Index type after restricting scalars `k` times down the real-cyclotomic tower
`EN k ⊃ EN (k-1) ⊃ … ⊃ EN 0 = ℚ`. Each step doubles the rank via `Fin 2 × _`. -/
def TowerIdx : ℕ → Type → Type
  | 0, ι => ι
  | k + 1, ι => TowerIdx k (Fin 2 × ι)

instance instFintypeTowerIdx : ∀ (k : ℕ) (ι : Type) [Fintype ι], Fintype (TowerIdx k ι)
  | 0, _, h => h
  | k + 1, ι, h => @instFintypeTowerIdx k (Fin 2 × ι) (@instFintypeProd (Fin 2) ι _ h)

instance instDecidableEqTowerIdx : ∀ (k : ℕ) (ι : Type) [DecidableEq ι], DecidableEq (TowerIdx k ι)
  | 0, _, h => h
  | k + 1, ι, h => @instDecidableEqTowerIdx k (Fin 2 × ι) (@instDecidableEqProd (Fin 2) ι _ h)

/-- Exact cardinality after `k` restrictions of scalars: `|TowerIdx k ι| = 2^k · |ι|`. -/
theorem card_towerIdx : ∀ (k : ℕ) (ι : Type) [Fintype ι],
    Fintype.card (TowerIdx k ι) = 2 ^ k * Fintype.card ι
  | 0, ι, _ => by simp [TowerIdx]
  | k + 1, ι, _ => by
      change Fintype.card (TowerIdx k (Fin 2 × ι)) = 2 ^ (k + 1) * Fintype.card ι
      rw [card_towerIdx k (Fin 2 × ι), Fintype.card_prod, Fintype.card_fin]
      ring

/-- One-step `EN k`-basis of `ι → EN (k + 1)` given by `(1, θ₁)` on each coordinate. -/
noncomputable def stepTowerBasis (k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] :
    Basis (Fin 2 × ι) (EN k) (ι → EN (k + 1)) :=
  (QL.towerBasis k).smulTower (Pi.basisFun (EN (k + 1)) ι)

/-- `k`-fold restriction of scalars of a Hermitian `EN k`-lattice `M` down to `EN 0 = ℚ`. -/
noncomputable def resTower :
    ∀ (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι],
      HermitianLattice (EN k) ι → HermitianLattice (EN 0) (TowerIdx k ι)
  | 0, _, _, _, M => M
  | k + 1, ι, _, _, M => resTower k (M.res (stepTowerBasis k ι))

/-- Exact rank after `k` restrictions of scalars: `(resTower k M).rank = 2^k · M.rank`. -/
theorem rk_resTower :
    ∀ (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (M : HermitianLattice (EN k) ι),
      (resTower k M).rank = 2 ^ k * M.rank
  | 0, _, _, _, M => by simp [resTower]
  | k + 1, ι, _, _, M => by
      change (resTower k (M.res (stepTowerBasis k ι))).rank = 2 ^ (k + 1) * M.rank
      rw [rk_resTower k (M.res (stepTowerBasis k ι))]
      have h2 : Module.finrank (EN k) (EN (k + 1)) = 2 := (QL.fieldStep_theta k).finrank
      rw [HermitianLattice.rk_res (stepTowerBasis k ι) M h2]
      ring

/-- `k`-fold explicit trace-lift of a symmetric matrix `F₀` on `resTower k M` (over `EN 0 = ℚ`)
directly up to a matrix on `M` (over `EN k`), iterating `Lemma 23.1(e)` (`liftForm`) `k` times
with zero intermediate `Approx` or `Boot` calls. -/
noncomputable def liftFormTower :
    ∀ (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι],
      Matrix (TowerIdx k ι) (TowerIdx k ι) (EN 0) → Matrix ι ι (EN k)
  | 0, _, _, _, F₀ => F₀
  | k + 1, ι, _, _, F₀ =>
      QL.liftForm (stepTowerBasis k ι) (QL.theta (k + 1) 1) (liftFormTower k F₀)

/-- **Iterated `Lemma 23.1(e)` (Tower-Bypass Form Lifting Theorem).**
Any symmetric `ℤ`-integral form `F₀` on `resTower k M` satisfying
`c₁ • g_ℤ ≤ F₀ ≤ c₂ • g_ℤ` (`0 < c₁`) lifts explicitly via `liftFormTower k F₀` to a totally
positive definite `ON k`-integral form on `M` satisfying
`8^k · c₁ • g ≤ F_k ≤ 8^k · c₂ • g` — preserving the exact condition number `c₂ / c₁` across all
`k` levels of the real-cyclotomic tower! -/
theorem isIntegralForm_liftFormTower :
    ∀ (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      (M : HermitianLattice (EN k) ι)
      (F₀ : Matrix (TowerIdx k ι) (TowerIdx k ι) (EN 0))
      {c₁ c₂ : ℝ} (_h₀ : 0 < c₁),
      F₀.IsSymm →
      (resTower k M).HasIntegralValues F₀ →
      (∀ v₀, (resTower k M).IsAtMostAt v₀ (c₁ • (resTower k M).metric.gram v₀) (F₀.map v₀)) →
      (∀ v₀, (resTower k M).IsAtMostAt v₀ (F₀.map v₀) (c₂ • (resTower k M).metric.gram v₀)) →
      M.IsIntegralForm (liftFormTower k F₀) ∧
        (∀ v, M.IsAtMostAt v (((8 : ℝ) ^ k * c₁) • M.metric.gram v) ((liftFormTower k F₀).map v)) ∧
        (∀ v, M.IsAtMostAt v ((liftFormTower k F₀).map v) (((8 : ℝ) ^ k * c₂) • M.metric.gram v))
  | 0, ι, _, _, M, F₀, c₁, c₂, h₀, hs, hF, h₁, h₂ => by
      refine ⟨⟨hs, hF, fun v x hx hx0 => ?_⟩, ?_, ?_⟩
      · have hlow := h₁ v x hx
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hlow
        exact lt_of_lt_of_le (mul_pos h₀ ((M.metric.posDef v).dotProduct_mulVec_pos hx0)) hlow
      · simpa [liftFormTower] using h₁
      · simpa [liftFormTower] using h₂
  | k + 1, ι, _, _, M, F₀, c₁, c₂, h₀, hs, hF, h₁, h₂ => by
      have ih := isIntegralForm_liftFormTower k (M.res (stepTowerBasis k ι)) F₀ h₀ hs hF h₁ h₂
      have h8pos : (0 : ℝ) < (8 : ℝ) ^ k * c₁ := mul_pos (pow_pos (by norm_num) k) h₀
      have hstep := HermitianLattice.isIntegralForm_liftForm (stepTowerBasis k ι)
        (QL.fieldStep_theta k) (M := M) (F' := liftFormTower k F₀)
        ih.1.symm ih.1.val h8pos ih.2.1 ih.2.2
      refine ⟨hstep.1, ?_, ?_⟩
      · intro v
        have hv := hstep.2.1 v
        rwa [show 8 * ((8 : ℝ) ^ k * c₁) = (8 : ℝ) ^ (k + 1) * c₁ by rw [pow_succ]; ring] at hv
      · intro v
        have hv := hstep.2.2 v
        rwa [show 8 * ((8 : ℝ) ^ k * c₂) = (8 : ℝ) ^ (k + 1) * c₂ by rw [pow_succ]; ring] at hv

/-- `k`-fold explicit line lift (`Lemma 23.1(d)`): lifts a saturated `EN 0`-sublattice `l₀` of
`resTower k M` directly up to a saturated `EN k`-submodule of `M` via `M ∩ E · l'`. -/
noncomputable def liftLineTower :
    ∀ (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      (M : HermitianLattice (EN k) ι),
      (resTower k M).Saturated → M.Saturated
  | 0, _, _, _, _, l₀ => l₀
  | k + 1, ι, _, _, M, l₀ =>
      let l' := liftLineTower k (M.res (stepTowerBasis k ι)) l₀
      M.saturatedCut (QL.upSpan (stepTowerBasis k ι) l'.span)

/-- **Iterated `Lemma 23.1(d)` (Zero-Loss Tower-Bypass Line Lifting Theorem).**
Any saturated rank-1 `ℤ`-sublattice `l₀` of `resTower k M` lifts explicitly via
`liftLineTower k M l₀` to a saturated rank-1 `ON k`-submodule of `M` with **zero degree loss**! -/
theorem deg_le_deg_liftLineTower :
    ∀ (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      (M : HermitianLattice (EN k) ι)
      (l₀ : (resTower k M).Saturated),
      QL.moduleRank l₀.1 = 1 →
      QL.moduleRank (liftLineTower k M l₀).1 = 1 ∧
        (resTower k M).metric.degree l₀.1 ≤ M.metric.degree (liftLineTower k M l₀).1
  | 0, _, _, _, _, l₀, hl => ⟨hl, le_rfl⟩
  | k + 1, ι, _, _, M, l₀, hl => by
      have ih := deg_le_deg_liftLineTower k (M.res (stepTowerBasis k ι)) l₀ hl
      have hstep := HermitianLattice.deg_le_deg_cut_upSpan (stepTowerBasis k ι)
        (QL.isSqrtGen_theta k) (M := M) (liftLineTower k (M.res (stepTowerBasis k ι)) l₀) ih.1
      exact ⟨hstep.1, ih.2.trans hstep.2⟩

/-- Helper: on a `Full` lattice `M` with `M.metric.Over G`, `M.IsAtMostAt v` everywhere is
equivalent to `TotLe`. -/
private theorem totLe_of_isAtMostAt_full {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : HermitianLattice E ι} [M.Full] {A B : Matrix ι ι E}
    (h : ∀ v : Place E, M.IsAtMostAt v (A.map v) (B.map v)) :
    QL.TotLe A B := by
  intro v x
  have hx : x ∈ M.fiber v := by
    rw [HermitianLattice.fiber_eq_top]
    trivial
  have hle := h v x hx
  change 0 ≤ star x ⬝ᵥ (B.map v - A.map v) *ᵥ x
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  linarith

/-- **ML-KEM `E₁₂₈` (`EN 7`) Direct 256-Dimensional Tower-Bypass Theorem for `RankTwo`.**
For **every** `RankTwo.Query (EN 7)` (`Π = (𝓞₁₂₈², 𝔤_{r,t})`):
1. `resTower 7 q.lat` is a **256-dimensional** lattice over `EN 0 = ℚ` (`card = 256`, `rank = 256`).
2. **(Line branch)** Any saturated rank-1 `ℤ`-sublattice `l₀` of `resTower 7 q.lat` with
   `q.kappa < (resTower 7 q.lat).metric.degree l₀.1` lifts directly via `liftLineTower 7` to a
   valid `RankTwo` line answer `q.Correct a₀ (.inr S)` — with **zero** tower recursion.
3. **(Form branch)** Any symmetric `ℤ`-integral form `F₀` on `resTower 7 q.lat` satisfying
   `(1 / (3 * 8^7)) • g_ℤ ≤ F₀ ≤ (a₀ * q.x / 8^7) • g_ℤ` lifts directly via `liftFormTower 7` to a
   valid `RankTwo` form answer `q.Correct a₀ (.inl H)` — with **zero** `Approx` / `Boot` calls
   over `E₆₄, E₃₂, E₁₆, E₈, E₄, E₂`! -/
theorem rankTwo_EN7_correct_of_Z256_oracle (q : QL.RankTwo.Query (EN 7)) (a₀ : ℚ) :
    Fintype.card (TowerIdx 7 (Fin 2)) = 256 ∧
    (resTower 7 q.lat).rank = 256 ∧
    (∀ l₀ : (resTower 7 q.lat).Saturated,
      QL.moduleRank l₀.1 = 1 →
      q.kappa < (resTower 7 q.lat).metric.degree l₀.1 →
      q.Correct a₀ (.inr (liftLineTower 7 q.lat l₀).span)) ∧
    (∀ F₀ : Matrix (TowerIdx 7 (Fin 2)) (TowerIdx 7 (Fin 2)) (EN 0),
      F₀.IsSymm →
      (resTower 7 q.lat).HasIntegralValues F₀ →
      (∀ v₀, (resTower 7 q.lat).IsAtMostAt v₀
        (((1 : ℝ) / (3 * (8 : ℝ) ^ 7)) • (resTower 7 q.lat).metric.gram v₀) (F₀.map v₀)) →
      (∀ v₀, (resTower 7 q.lat).IsAtMostAt v₀
        (F₀.map v₀) ((((a₀ * q.x : ℚ) : ℝ) / (8 : ℝ) ^ 7) • (resTower 7 q.lat).metric.gram v₀)) →
      q.Correct a₀ (.inl (liftFormTower 7 F₀))) := by
  have hcard : Fintype.card (TowerIdx 7 (Fin 2)) = 256 := by
    rw [card_towerIdx 7 (Fin 2), Fintype.card_fin]
    norm_num
  have hrk : (resTower 7 q.lat).rank = 256 := by
    rw [rk_resTower 7 q.lat, QL.RankTwo.Query.lat, QL.RankTwo.rk_plane q.r_pos q.t]
    norm_num
  refine ⟨hcard, hrk, ?_, ?_⟩
  · intro l₀ hl₀ hdeg
    have hlift := deg_le_deg_liftLineTower 7 q.lat l₀ hl₀
    have hcut : q.lat.intersection (liftLineTower 7 q.lat l₀).span = (liftLineTower 7 q.lat l₀).1 :=
      (liftLineTower 7 q.lat l₀).2.intersection_span
    refine ⟨?_, ?_⟩
    · exact hlift.1
    · rw [hcut]
      exact hdeg.trans_le hlift.2
  · intro F₀ hs hF hlow hupp
    have hc₁ : (0 : ℝ) < (1 : ℝ) / (3 * (8 : ℝ) ^ 7) := by positivity
    have hlift := isIntegralForm_liftFormTower 7 q.lat F₀ hc₁ hs hF hlow hupp
    have h8low : (8 : ℝ) ^ 7 * ((1 : ℝ) / (3 * (8 : ℝ) ^ 7)) = ((1 / 3 : ℚ) : ℝ) := by norm_num
    have h8upp : (8 : ℝ) ^ 7 * ((((a₀ * q.x : ℚ) : ℝ) / (8 : ℝ) ^ 7)) = ((a₀ * q.x : ℚ) : ℝ) := by
      have hne : ((8 : ℝ) ^ 7) ≠ 0 := by positivity
      field_simp [hne]
    have hover : q.lat.metric.Over q.gram := QL.RankTwo.plane_over q.r_pos q.t
    refine ⟨hlift.1, ?_, ?_⟩
    · refine totLe_of_isAtMostAt_full (M := q.lat) (fun v => ?_)
      have hv := hlift.2.1 v
      rw [h8low, hover v] at hv
      simpa only [Matrix.map_smul, map_ratCast] using hv
    · refine totLe_of_isAtMostAt_full (M := q.lat) (fun v => ?_)
      have hv := hlift.2.2 v
      rw [h8upp, hover v] at hv
      simpa only [Matrix.map_smul, map_ratCast] using hv

/-! ## Part 2: Non-Degenerate `K`-Direction `TernaryCube` Pack Procedure -/

/-- Pure non-degenerate `g = 1` Stage 3/4 tuple constructor taking **both** a centre
`centre : Fin (d * 256) → Crypto.Word` and `K` genuine short directions
`vecs_in : Fin (K * (d * 256)) → Crypto.Word`, preserving `vecs_in` untouched instead of zeroing. -/
def mkStage34TupleWithVecs (d R_gf2 W_gf2 K : ℕ)
    (M_gf2 : Fin (R_gf2 * W_gf2) → Crypto.Word)
    (centre : Fin (d * 256) → Crypto.Word)
    (vecs_in : Fin (K * (d * 256)) → Crypto.Word) :
    (Fin (R_gf2 * W_gf2) → Crypto.Word) ×
    (Fin ((d * 256) * (d * 256)) → Crypto.Word) ×
    (Fin ((d * 256) * (d * 256)) → Crypto.Word) ×
    (Fin (1 * (d * 256)) → Crypto.Word) ×
    (Fin (d * 256) → Crypto.Word) ×
    (Fin (K * (d * 256)) → Crypto.Word) :=
  (M_gf2, idMat64 (d * 256), idMat64 (d * 256),
   fun idx => centre ⟨idx.val, by omega⟩, centre, vecs_in)

/-- **Executable `Crypto.Lang` non-degenerate `K`-direction pack procedure**:
writes `(0, I, I, centre, centre, vecs_in)` into the six Stage 3/4 output registers, keeping all
`K` short directions `vecs_in` intact so the `3^K`-element `TernaryCube` is genuinely populated. -/
proc mkStage34TupleWithVecsProc (d K : ℕ)
    (in centre : vec (d * 256))
    (in vecs_in : vec (K * (d * 256)))
    (var gf2_in : vec (1 * 1))
    (var Q : vec ((d * 256) * (d * 256)))
    (var P : vec ((d * 256) * (d * 256)))
    (var B0 : vec (1 * (d * 256)))
    (var target : vec (d * 256))
    (var vecs : vec (K * (d * 256)))
    using Arity.empty.withCoin.qsig :=
  zeroVecProc (1 * 1) gf2_in
  writeIdMat64Proc (d * 256) Q
  writeIdMat64Proc (d * 256) P
  for i in range (d * 256) do
    B0[i] := centre[i]
  copyVecProc (d * 256) centre target
  copyVecProc (K * (d * 256)) vecs_in vecs

/-- Exact denotation of `mkStage34TupleWithVecsProc`: matches `mkStage34TupleWithVecs` identically
with `vecs := vecs_in` preserved. -/
theorem den_mkStage34TupleWithVecsProc (d K : ℕ)
    (centre : Fin (d * 256) → Crypto.Word)
    (vecs_in : Fin (K * (d * 256)) → Crypto.Word)
    (gf2_in : Fin (1 * 1) → Crypto.Word)
    (Q P : Fin ((d * 256) * (d * 256)) → Crypto.Word)
    (B0 : Fin (1 * (d * 256)) → Crypto.Word)
    (target : Fin (d * 256) → Crypto.Word)
    (vecs : Fin (K * (d * 256)) → Crypto.Word) :
    ⟦mkStage34TupleWithVecsProc d K⟧ { centre, vecs_in } { gf2_in, Q, P, B0, target, vecs } =
      .done (let res := mkStage34TupleWithVecs d 1 1 K (fun _ => 0) centre vecs_in
             (res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2, ())) := by
  run_proc [mkStage34TupleWithVecsProc, den_zeroVecProc, den_writeIdMat64Proc, den_copyVecProc]
  simp only [mkStage34TupleWithVecs]
  congr 1; congr 1; congr 1; congr 1; congr 1
  funext idx
  have hB0 : ∀ (k : ℕ) (hk : k ≤ d * 256),
      Fin.foldl k (fun acc (i : Fin k) =>
        Function.update acc ⟨i.val, by omega⟩ (centre ⟨i.val, by omega⟩)) B0 =
      fun j : Fin (1 * (d * 256)) => if j.val < k then centre ⟨j.val, by omega⟩ else B0 j := by
    intro k; induction k with
    | zero => intro _; funext j; simp
    | succ m ih =>
        intro hm
        rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        funext j
        by_cases hjm : j = ⟨m, by omega⟩
        · subst hjm; simp
        · rw [Function.update_of_ne hjm]
          have hne : j.val ≠ m := fun h => hjm (Fin.ext h)
          by_cases hlt : j.val < m
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · have hge : ¬(j.val < m + 1) := by omega
            simp [hlt, hge]
  have := congrFun (hB0 (d * 256) le_rfl) idx
  have hlt : idx.val < d * 256 := by omega
  change Fin.foldl (d * 256) (fun acc (i : Fin (d * 256)) =>
    Function.update acc ⟨i.val, by omega⟩ (centre i)) B0 idx = centre ⟨idx.val, by omega⟩
  simpa [hlt] using this

/-- **Babai centre & direction preservation for `mkStage34TupleWithVecs`**:
when any classical post-processor `extractFn` packs `(centre, vecs_in)` via
`mkStage34TupleWithVecs` (for small `centre` with `d ≤ 4`, `|centre_i| ≤ 3`), the Babai centre
`filtrationCentre extractFn key meas` equals `centre` identically AND
`filtrationVecs extractFn key meas` equals `vecs_in` identically! -/
theorem filtrationCentre_and_vecs_of_withVecs {p : Minimal.MLKEMLike.ParameterSet}
    {K R_gf2 W_gf2 q_meas : ℕ}
    (hd4 : p.rank ≤ 4)
    (M_fn : (Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      Fin (R_gf2 * W_gf2) → Crypto.Word)
    (centre_fn : (Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      Fin (p.rank * 256) → Crypto.Word)
    (vecs_fn : (Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      Fin (K * (p.rank * 256)) → Crypto.Word)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (meas : Fin q_meas → Crypto.Word)
    (hsmall_centre : ∀ idx : Fin (p.rank * 256),
      (absSmallWord (centre_fn (filtrationPk key) meas idx)).toNat ≤ 3) :
    let extractFn : FiltrationExtractFn p 1 K R_gf2 W_gf2 q_meas :=
      fun pk m => mkStage34TupleWithVecs p.rank R_gf2 W_gf2 K (M_fn pk m) (centre_fn pk m) (vecs_fn pk m)
    filtrationCentre extractFn key meas = centre_fn (filtrationPk key) meas ∧
    filtrationVecs extractFn key meas = vecs_fn (filtrationPk key) meas := by
  intro extractFn
  refine ⟨?_, rfl⟩
  unfold filtrationCentre filtrationGS filtrationBasis filtrationRes extractFn mkStage34TupleWithVecs
  dsimp only
  rw [matMul64_idMat64, matMulRect64_idMat64]
  exact babaiRoundSpec_rank1_self p.rank hd4 (centre_fn (filtrationPk key) meas) hsmall_centre

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **ML-KEM-512 non-degenerate `3^K` cube secret recovery**:
any extractor packing `(centre, vecs)` via `mkStage34TupleWithVecs` whose genuine `3^K`-element
`TernaryCube centre vecs` contains `keySecretWords key` (plus the two classical box checks)
directly discharges `Stage34DecodableTuple`! -/
theorem stage34DecodableTuple_of_nondeg_cube_512
    (K R_gf2 W_gf2 q_meas : ℕ)
    (M_fn : (Fin (mlkemFullPubKeyWords 2) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      Fin (R_gf2 * W_gf2) → Crypto.Word)
    (centre_fn : (Fin (mlkemFullPubKeyWords 2) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      Fin (2 * 256) → Crypto.Word)
    (vecs_fn : (Fin (mlkemFullPubKeyWords 2) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      Fin (K * (2 * 256)) → Crypto.Word)
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (hdec : MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e))
    (huniq : UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e))
    (meas : Fin q_meas → Crypto.Word)
    (hsmall_centre : ∀ idx : Fin (2 * 256),
      (absSmallWord (centre_fn (filtrationPk key) meas idx)).toNat ≤ 3)
    (hcover : keySecretWords key ∈
      TernaryCube (centre_fn (filtrationPk key) meas) (vecs_fn (filtrationPk key) meas))
    (hsmall : ∀ (c : Fin (3 ^ K)) (idx : Fin (2 * 256)),
      (absSmallWord (ternaryComb (centre_fn (filtrationPk key) meas)
        (vecs_fn (filtrationPk key) meas) c idx)).toNat ≤ 3)
    (hresid : ∀ (c : Fin (3 ^ K)),
      checkNorm3329Nat 2 (filtrationAFlat key) (filtrationTFlat key)
        (ternaryComb (centre_fn (filtrationPk key) meas) (vecs_fn (filtrationPk key) meas) c) ≤ 1785 →
        ∀ i : Fin 2, ∀ j : Fin 256,
          (checkResidualInt 2 (filtrationAFlat key) (filtrationTFlat key)
            (ternaryComb (centre_fn (filtrationPk key) meas)
              (vecs_fn (filtrationPk key) meas) c) i j).natAbs ≤ 3) :
    Stage34DecodableTuple 1 K 1785 R_gf2 W_gf2 key
      (mkStage34TupleWithVecs 2 R_gf2 W_gf2 K
        (M_fn (filtrationPk key) meas)
        (centre_fn (filtrationPk key) meas)
        (vecs_fn (filtrationPk key) meas)) := by
  let extractFn : FiltrationExtractFn ⟨2, 3, 2, 10, 4⟩ 1 K R_gf2 W_gf2 q_meas :=
    fun pk m => mkStage34TupleWithVecs 2 R_gf2 W_gf2 K (M_fn pk m) (centre_fn pk m) (vecs_fn pk m)
  have hcv := filtrationCentre_and_vecs_of_withVecs (p := ⟨2, 3, 2, 10, 4⟩) (by decide)
    M_fn centre_fn vecs_fn key meas hsmall_centre
  have hcover' : keySecretWords key ∈
      TernaryCube (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas) := by
    rwa [hcv.1, hcv.2]
  have hsmall' : ∀ (c : Fin (3 ^ K)) (idx : Fin (2 * 256)),
      (absSmallWord (ternaryComb (filtrationCentre extractFn key meas)
        (filtrationVecs extractFn key meas) c idx)).toNat ≤ 3 := by
    simpa only [hcv.1, hcv.2] using hsmall
  have hresid' : ∀ (c : Fin (3 ^ K)),
      checkNorm3329Nat 2 (filtrationAFlat key) (filtrationTFlat key)
        (ternaryComb (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas) c) ≤ 1785 →
        ∀ i : Fin 2, ∀ j : Fin 256,
          (checkResidualInt 2 (filtrationAFlat key) (filtrationTFlat key)
            (ternaryComb (filtrationCentre extractFn key meas)
              (filtrationVecs extractFn key meas) c) i j).natAbs ≤ 3 := by
    simpa only [hcv.1, hcv.2] using hresid
  exact stage34DecodableTuple_of_cover_512 1 K R_gf2 W_gf2 q_meas extractFn key hdec huniq meas
    hcover' hsmall' hresid'

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **ML-KEM-768 non-degenerate `3^K` cube secret recovery.** -/
theorem stage34DecodableTuple_of_nondeg_cube_768
    (K R_gf2 W_gf2 q_meas : ℕ)
    (M_fn : (Fin (mlkemFullPubKeyWords 3) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      Fin (R_gf2 * W_gf2) → Crypto.Word)
    (centre_fn : (Fin (mlkemFullPubKeyWords 3) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      Fin (3 * 256) → Crypto.Word)
    (vecs_fn : (Fin (mlkemFullPubKeyWords 3) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      Fin (K * (3 * 256)) → Crypto.Word)
    (key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329)
    (hdec : MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e))
    (huniq : UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e))
    (meas : Fin q_meas → Crypto.Word)
    (hsmall_centre : ∀ idx : Fin (3 * 256),
      (absSmallWord (centre_fn (filtrationPk key) meas idx)).toNat ≤ 3)
    (hcover : keySecretWords key ∈
      TernaryCube (centre_fn (filtrationPk key) meas) (vecs_fn (filtrationPk key) meas))
    (hsmall : ∀ (c : Fin (3 ^ K)) (idx : Fin (3 * 256)),
      (absSmallWord (ternaryComb (centre_fn (filtrationPk key) meas)
        (vecs_fn (filtrationPk key) meas) c idx)).toNat ≤ 2)
    (hresid : ∀ (c : Fin (3 ^ K)),
      checkNorm3329Nat 3 (filtrationAFlat key) (filtrationTFlat key)
        (ternaryComb (centre_fn (filtrationPk key) meas) (vecs_fn (filtrationPk key) meas) c) ≤ 1775 →
        ∀ i : Fin 3, ∀ j : Fin 256,
          (checkResidualInt 3 (filtrationAFlat key) (filtrationTFlat key)
            (ternaryComb (centre_fn (filtrationPk key) meas)
              (vecs_fn (filtrationPk key) meas) c) i j).natAbs ≤ 2) :
    Stage34DecodableTuple 1 K 1775 R_gf2 W_gf2 key
      (mkStage34TupleWithVecs 3 R_gf2 W_gf2 K
        (M_fn (filtrationPk key) meas)
        (centre_fn (filtrationPk key) meas)
        (vecs_fn (filtrationPk key) meas)) := by
  let extractFn : FiltrationExtractFn ⟨3, 2, 2, 10, 4⟩ 1 K R_gf2 W_gf2 q_meas :=
    fun pk m => mkStage34TupleWithVecs 3 R_gf2 W_gf2 K (M_fn pk m) (centre_fn pk m) (vecs_fn pk m)
  have hcv := filtrationCentre_and_vecs_of_withVecs (p := ⟨3, 2, 2, 10, 4⟩) (by decide)
    M_fn centre_fn vecs_fn key meas hsmall_centre
  have hcover' : keySecretWords key ∈
      TernaryCube (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas) := by
    rwa [hcv.1, hcv.2]
  have hsmall' : ∀ (c : Fin (3 ^ K)) (idx : Fin (3 * 256)),
      (absSmallWord (ternaryComb (filtrationCentre extractFn key meas)
        (filtrationVecs extractFn key meas) c idx)).toNat ≤ 2 := by
    simpa only [hcv.1, hcv.2] using hsmall
  have hresid' : ∀ (c : Fin (3 ^ K)),
      checkNorm3329Nat 3 (filtrationAFlat key) (filtrationTFlat key)
        (ternaryComb (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas) c) ≤ 1775 →
        ∀ i : Fin 3, ∀ j : Fin 256,
          (checkResidualInt 3 (filtrationAFlat key) (filtrationTFlat key)
            (ternaryComb (filtrationCentre extractFn key meas)
              (filtrationVecs extractFn key meas) c) i j).natAbs ≤ 2 := by
    simpa only [hcv.1, hcv.2] using hresid
  exact stage34DecodableTuple_of_cover_768 1 K R_gf2 W_gf2 q_meas extractFn key hdec huniq meas
    hcover' hsmall' hresid'

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **ML-KEM-1024 non-degenerate `3^K` cube secret recovery.** -/
theorem stage34DecodableTuple_of_nondeg_cube_1024
    (K R_gf2 W_gf2 q_meas : ℕ)
    (M_fn : (Fin (mlkemFullPubKeyWords 4) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      Fin (R_gf2 * W_gf2) → Crypto.Word)
    (centre_fn : (Fin (mlkemFullPubKeyWords 4) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      Fin (4 * 256) → Crypto.Word)
    (vecs_fn : (Fin (mlkemFullPubKeyWords 4) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      Fin (K * (4 * 256)) → Crypto.Word)
    (key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329)
    (hdec : MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e))
    (huniq : UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e))
    (meas : Fin q_meas → Crypto.Word)
    (hsmall_centre : ∀ idx : Fin (4 * 256),
      (absSmallWord (centre_fn (filtrationPk key) meas idx)).toNat ≤ 3)
    (hcover : keySecretWords key ∈
      TernaryCube (centre_fn (filtrationPk key) meas) (vecs_fn (filtrationPk key) meas))
    (hsmall : ∀ (c : Fin (3 ^ K)) (idx : Fin (4 * 256)),
      (absSmallWord (ternaryComb (centre_fn (filtrationPk key) meas)
        (vecs_fn (filtrationPk key) meas) c idx)).toNat ≤ 2)
    (hresid : ∀ (c : Fin (3 ^ K)),
      checkNorm3329Nat 4 (filtrationAFlat key) (filtrationTFlat key)
        (ternaryComb (centre_fn (filtrationPk key) meas) (vecs_fn (filtrationPk key) meas) c) ≤ 2215 →
        ∀ i : Fin 4, ∀ j : Fin 256,
          (checkResidualInt 4 (filtrationAFlat key) (filtrationTFlat key)
            (ternaryComb (centre_fn (filtrationPk key) meas)
              (vecs_fn (filtrationPk key) meas) c) i j).natAbs ≤ 2) :
    Stage34DecodableTuple 1 K 2215 R_gf2 W_gf2 key
      (mkStage34TupleWithVecs 4 R_gf2 W_gf2 K
        (M_fn (filtrationPk key) meas)
        (centre_fn (filtrationPk key) meas)
        (vecs_fn (filtrationPk key) meas)) := by
  let extractFn : FiltrationExtractFn ⟨4, 2, 2, 11, 5⟩ 1 K R_gf2 W_gf2 q_meas :=
    fun pk m => mkStage34TupleWithVecs 4 R_gf2 W_gf2 K (M_fn pk m) (centre_fn pk m) (vecs_fn pk m)
  have hcv := filtrationCentre_and_vecs_of_withVecs (p := ⟨4, 2, 2, 11, 5⟩) (by decide)
    M_fn centre_fn vecs_fn key meas hsmall_centre
  have hcover' : keySecretWords key ∈
      TernaryCube (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas) := by
    rwa [hcv.1, hcv.2]
  have hsmall' : ∀ (c : Fin (3 ^ K)) (idx : Fin (4 * 256)),
      (absSmallWord (ternaryComb (filtrationCentre extractFn key meas)
        (filtrationVecs extractFn key meas) c idx)).toNat ≤ 2 := by
    simpa only [hcv.1, hcv.2] using hsmall
  have hresid' : ∀ (c : Fin (3 ^ K)),
      checkNorm3329Nat 4 (filtrationAFlat key) (filtrationTFlat key)
        (ternaryComb (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas) c) ≤ 2215 →
        ∀ i : Fin 4, ∀ j : Fin 256,
          (checkResidualInt 4 (filtrationAFlat key) (filtrationTFlat key)
            (ternaryComb (filtrationCentre extractFn key meas)
              (filtrationVecs extractFn key meas) c) i j).natAbs ≤ 2 := by
    simpa only [hcv.1, hcv.2] using hresid
  exact stage34DecodableTuple_of_cover_1024 1 K R_gf2 W_gf2 q_meas extractFn key hdec huniq meas
    hcover' hsmall' hresid'

/-! ## Part 3: Quantitative Sub-`2^256` Tower-Bypass Budget Certification -/

/-- Exact integer bounds for the 256-dimensional `E₁₂₈` Tower-Bypass `RankTwo` oracle:
- `ℤ`-dimension of `resTower 7 (RankTwo.plane)`: `2^7 · 2 = 256`,
- 7-level trace-lift scalar factor: `8^7 = 2^21 = 2097152` (with `1×` condition-number distortion),
- deterministic Micciancio–Voulgaris SVP in blocksize `β = 64`: `2^(2·64) = 2^128 < 2^256`,
- ADRS15 provable SVP in blocksize `β = 128` with `β^4` overhead: `2^128 · 128^4 = 2^156 < 2^256`,
- `ℤ`-dimension of `resTower 7` on rank-5 ML-KEM-512 Kannan over `E₁₂₈`: `2^7 · 5 = 640`. -/
theorem mlkem_tower_bypass_sub256_budgets :
    2 ^ 7 * 2 = 256 ∧
    (8 : ℕ) ^ 7 = 2 ^ 21 ∧
    (2 : ℕ) ^ (2 * 64) < (2 : ℕ) ^ 129 ∧
    (2 : ℕ) ^ 128 * 128 ^ 4 = (2 : ℕ) ^ 156 ∧
    2 ^ 7 * 5 = 640 ∧
    (2 : ℕ) ^ 156 < (2 : ℕ) ^ 200 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide⟩
  calc (2 : ℕ) ^ 128 * 128 ^ 4
      = 2 ^ 128 * (2 ^ 7) ^ 4 := by norm_num
    _ = 2 ^ 128 * 2 ^ 28 := by rw [← pow_mul]
    _ = 2 ^ 156 := by rw [← pow_add]

end QL.MLKEMn256
