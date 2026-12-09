/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.WiredAmortizedSieve
public import QL.MLKEMn256.MLKEMSub256Barriers
public import QL.P01.Tower.Restriction
import QL.Algebra.AddChar.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Zero-Bootstrap `Sym^m(g)` Crossovers, Noisy `PoolState` / Binary Kuperberg Fidelity Laws,
# and `𝓞_{E₇}` Module-Slide Analysis for ML-KEM

This module formalizes three concrete, complementary results analyzing whether P01's stabilizer-sieve
and tower-bypass machinery can reach `2^84`–`2^90` on ML-KEM-512 (`n = 256, q = 3329, k = 2, δ = 5`),
establishing **both** the exact positive constructive theorems and the exact mathematical obstructions:

## Part 1 — Priority 1: Zero-Bootstrap `Sym^m(g)` Crossovers & All-`m` Orthogonal-Summand Obstruction
1. **`symPow_rs24_width_crossovers`**: Under the canonical induced form `Sym^m(g)` (zero `Boot.Setting`),
   the amplified Kannan gap `γ^m = (√(3329 / (R² + 1)))^m` overtakes the RS24 width `√(130 ln(D_ℤ + 1))`
   at **`m = 12`** (ML-KEM-512, `D_ℤ = 465,920 < 2^19`), **`m = 13`** (ML-KEM-768, `D_ℤ < 2^23`), and
   **`m = 20`** (ML-KEM-1024, `D_ℤ < 2^30`).
2. **`symPow_self_width_crossovers`**: `γ^m` overtakes the P01 self-form sampler lower bound
   `√(D_ℤ / (2π))` at **`m = 22`** (ML-KEM-512, `D_ℤ = 3,827,200 < 2^22`, `(4 D_ℤ)^4 < 2^96`),
   **`m = 29`** (ML-KEM-768, `D_ℤ < 2^29`), and **`m = 67`** (ML-KEM-1024, `D_ℤ < 2^42`).
3. **`symPow_five_sigma_isolation_mlkem512`**: At **`m = 28`** (`D_ℤ = 9,205,760 < 2^24`), ML-KEM-512
   clears `5 · √(D_ℤ / (2π)) < γ^28`, giving 1D Gaussian coset overlap `exp(-π · 5²) < 2^(-113)`.
4. **`symPow_induced_form_not_orth_summand_arith`** (**All-`m` Algebraic Obstruction**): For **every**
   `m ≥ 1` and **every** nonzero `M : ℤ`, `(1 + M²)^m ∤ 3329^m`. Thus keeping the canonical induced form
   `Sym^m(g)` **never** yields an exact orthogonal direct summand at any symmetric power `m ≥ 1` —
   forcing either noisy/approximate subgroup states (Part 2) or a perturbed integral form `b_m ≠ Sym^m(g)`.

## Part 2 — Priority 2: Formal `NoisyPoolState`, Fidelity Wall, & Deterministic Binary Kuperberg Tree
1. **`NoisyPoolState`** & **`ApproxHides`**: Generalizes `WiredAmortizedSieve.PoolState` (`ε_in = ε_out = 0`
   recovers `PoolState` identically) and bridges directly from P01's `QL.Stab.Within` (`coeff_dist_le_of_within`).
2. **`IsLayer.noisy_subset_merge`** & **`IsLayer.noisy_hides_subset_of_zero_sum`**: For any nonempty
   subset `S ⊆ Fin L`, the consumed-only diagonal tensor product `Ψ_S` under `subsetRep S Δ` satisfies:
   - inside error grows at most linearly (`≤ ∑ j ∈ S, ε_in j`, or `S.card * ε_in`),
   - outside error shrinks **exponentially** (`≤ ∏ j ∈ S, ε_out j`, or `ε_out ^ S.card`),
   - unconsumed registers `j ∉ S` are untouched (zero cloning).
3. **`IsLayer.noisy_kuperberg_binary_merge`** & **`noisy_multilevel_error_law`**: Exact `w = 2` binary
   character merging and `κ`-level leaf-count error law (`W = ∏ j, w j` inside amplification, `W`-th power
   outside suppression).
4. **`attenuation_fidelity_wall`**: Exact tightness lower bound `(1 - ε)^W ≤ exp(-W · ε)`, proving
   `W · ε_in = O(1)` is a genuine physical fidelity wall rather than a triangle-inequality artifact.
5. **`kuperbergPrep`**, **`pigeonhole_binary_pair_exists`**, & **`mlkem512_kuperberg_and_fidelity_coupling`**:
   Deterministic zero-probability pigeonhole binary pairing gives `N_0 = 2^d + (2^d - 1) · 2^b` total
   preparations with only **`W = 2^d` leaves per output state**:
   - `μ = 768` (`d = 24, b = 32`): `N_0 < 2^56` (down from `2^83`), `W = 2^24`, `W · exp(-25π) < 2^(-89)`,
     and `N_0 · D_ℤ(5, 28) < 2^80`!
   - `μ = 1280` (`d = 32, b = 40`): `N_0 < 2^72`, `W = 2^32`, `W · exp(-25π) < 2^(-81)`,
     and `N_0 · D_ℤ(5, 28) < 2^96`.
   - **Honest open bridge**: Constructing a concrete quantum sampler on `Sym^28(Λ_{A, t})` whose full
     `D_ℤ`-dimensional state actually achieves `NoisyPoolState` with `ε_in ≤ 2^(-28)` despite the
     all-`m` non-orthogonality obstruction of Part 1 remains open.

## Part 3 — Priority 3: `𝓞_{E₇}` Module-Slide Quantitative Verdict (`m = 1` Fallback)
1. **`oe7_module_resTower_dims`**: Wires `MLKEMTowerBypassAndCube.resTower 7` for `𝓞_{E₇}`-modules of
   ranks `r = 2, 3, 4, 5` (`ℤ`-dimensions `256, 384, 512, 640`, trace-lift factor `8^7 = 2^21`).
2. **`mlkem512_oe7_module_slide_verdict`**: Proves that at `m = 1` (`D = 1025`), both rank-2 (`β = 256`)
   and rank-3 (`β = 384`) `𝓞_{E₇}`-Module-Slide fall strictly short of the ML-KEM-512 GSA/Core-SVP uSVP
   threshold, while rank-4 (`β = 512`) is the minimal clearing rank (heuristic BDGL exponent `> 149`,
   provable ADRS15 `2^512 · 512^4 = 2^548`), explaining why pure `m = 1` Module-Slide cannot reach `2^90`.
-/

@[expose] public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum Matrix QL.Ket QL.Sieve F2 QL.Stab Finset Real

/-! ## Part 1 — Priority 1: Zero-Bootstrap `Sym^m(g)` Crossovers & Algebraic Obstruction -/

section Priority1SymPow

/-- Exact `ℤ`-dimension `D_ℤ(δ, m) = 256 · C(m + δ - 1, δ - 1)` of the `m`-th symmetric power of a
rank-`δ` module over `𝓞_K = ℤ[X]/(X^256 + 1)`. -/
def symPowDimZ (δ m : ℕ) : ℕ :=
  256 * (m + δ - 1).choose (δ - 1)

private theorem sqrt_div_two_pi_lt_pow_sqrt {D q den mult m : ℕ}
    (hden : 0 < den)
    (h_int : mult ^ 2 * D * den ^ m * 10000 < 62830 * q ^ m) :
    (mult : ℝ) * √((D : ℝ) / (2 * Real.pi)) < (√((q : ℝ) / (den : ℝ))) ^ m := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h2pi : (62830 : ℝ) / 10000 < 2 * Real.pi := by linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) / (den : ℝ) := by positivity
  have h_real : ((mult : ℝ) ^ 2) * (D : ℝ) * (den : ℝ) ^ m * 10000 < 62830 * (q : ℝ) ^ m := by
    exact_mod_cast h_int
  have h_sq_lt : (mult : ℝ) ^ 2 * ((D : ℝ) / (2 * Real.pi)) < ((q : ℝ) / (den : ℝ)) ^ m := by
    have h1 : (mult : ℝ) ^ 2 * (D : ℝ) / (2 * Real.pi) ≤
        (mult : ℝ) ^ 2 * (D : ℝ) / (62830 / 10000) := by
      gcongr
    have h2 : (mult : ℝ) ^ 2 * (D : ℝ) / (62830 / 10000) < ((q : ℝ) / (den : ℝ)) ^ m := by
      rw [div_pow, div_lt_div_iff₀ (by norm_num) (pow_pos hden_pos m)]
      linarith
    calc (mult : ℝ) ^ 2 * ((D : ℝ) / (2 * Real.pi))
        = (mult : ℝ) ^ 2 * (D : ℝ) / (2 * Real.pi) := by ring
      _ ≤ (mult : ℝ) ^ 2 * (D : ℝ) / (62830 / 10000) := h1
      _ < ((q : ℝ) / (den : ℝ)) ^ m := h2
  have h_lhs_nonneg : 0 ≤ (mult : ℝ) * √((D : ℝ) / (2 * Real.pi)) := by positivity
  have h_rhs_nonneg : 0 ≤ (√((q : ℝ) / (den : ℝ))) ^ m := by positivity
  have h_sq : ((mult : ℝ) * √((D : ℝ) / (2 * Real.pi))) ^ 2 < ((√((q : ℝ) / (den : ℝ))) ^ m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2, pow_mul,
      Real.sq_sqrt hq_nonneg]
    exact h_sq_lt
  nlinarith [sq_nonneg ((mult : ℝ) * √((D : ℝ) / (2 * Real.pi)) - (√((q : ℝ) / (den : ℝ))) ^ m)]

private theorem rs24_width_lt_pow_sqrt {D q den m kpow : ℕ}
    (hden : 0 < den) (hD_le : D + 1 ≤ 2 ^ kpow)
    (h_rat : 130 * kpow * 6931472 * den ^ m < 10000000 * q ^ m) :
    √(130 * Real.log ((D : ℝ) + 1)) < (√((q : ℝ) / (den : ℝ))) ^ m := by
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) / (den : ℝ) := by positivity
  have hlog2 : Real.log 2 < (6931472 : ℝ) / 10000000 := by
    linarith [Real.log_two_lt_d9]
  have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hD1_le : (D : ℝ) + 1 ≤ (2 : ℝ) ^ kpow := by exact_mod_cast hD_le
  have hlog_le : Real.log ((D : ℝ) + 1) ≤ (kpow : ℝ) * ((6931472 : ℝ) / 10000000) := by
    calc Real.log ((D : ℝ) + 1)
        ≤ Real.log ((2 : ℝ) ^ kpow) := Real.log_le_log hD1_pos hD1_le
      _ = (kpow : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ (kpow : ℝ) * ((6931472 : ℝ) / 10000000) := by gcongr
  have h_real : (130 : ℝ) * (kpow : ℝ) * 6931472 * (den : ℝ) ^ m < 10000000 * (q : ℝ) ^ m := by
    exact_mod_cast h_rat
  have h_lt : 130 * Real.log ((D : ℝ) + 1) < ((q : ℝ) / (den : ℝ)) ^ m := by
    have h1 : 130 * Real.log ((D : ℝ) + 1) ≤ 130 * ((kpow : ℝ) * ((6931472 : ℝ) / 10000000)) := by
      gcongr
    have h2 : 130 * ((kpow : ℝ) * ((6931472 : ℝ) / 10000000)) < ((q : ℝ) / (den : ℝ)) ^ m := by
      rw [div_pow, lt_div_iff₀ (pow_pos hden_pos m)]
      linarith
    exact lt_of_le_of_lt h1 h2
  have h_log_nonneg : 0 ≤ Real.log ((D : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D])
  have h_lhs_nonneg : 0 ≤ √(130 * Real.log ((D : ℝ) + 1)) := by positivity
  have h_rhs_nonneg : 0 ≤ (√((q : ℝ) / (den : ℝ))) ^ m := by positivity
  have h_sq : (√(130 * Real.log ((D : ℝ) + 1))) ^ 2 < ((√((q : ℝ) / (den : ℝ))) ^ m) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt hq_nonneg]
    exact h_lt
  nlinarith [sq_nonneg (√(130 * Real.log ((D : ℝ) + 1)) - (√((q : ℝ) / (den : ℝ))) ^ m)]

/-- **Priority 1A (Exact RS24 Width Crossovers under Zero-Bootstrap `Sym^m(g)`)**:
With zero `Boot.Setting`, the amplified Kannan gap `γ^m` overtakes the RS24 smoothing width
`√(130 ln(D_ℤ + 1))` at:
- **ML-KEM-512** (`δ = 5, R² = 1785`): `m = 12`, `D_ℤ = 465,920 < 2^19`,
- **ML-KEM-768** (`δ = 7, R² = 1775`): `m = 13`, `D_ℤ = 6,945,792 < 2^23`,
- **ML-KEM-1024** (`δ = 9, R² = 2215`): `m = 20`, `D_ℤ = 795,674,880 < 2^30`. -/
theorem symPow_rs24_width_crossovers :
    (symPowDimZ 5 12 = 465920 ∧ symPowDimZ 5 12 < 2 ^ 19 ∧
      √(130 * Real.log ((symPowDimZ 5 12 : ℝ) + 1)) < (√((3329 : ℝ) / 1786)) ^ 12) ∧
    (symPowDimZ 7 13 = 6945792 ∧ symPowDimZ 7 13 < 2 ^ 23 ∧
      √(130 * Real.log ((symPowDimZ 7 13 : ℝ) + 1)) < (√((3329 : ℝ) / 1776)) ^ 13) ∧
    (symPowDimZ 9 20 = 795674880 ∧ symPowDimZ 9 20 < 2 ^ 30 ∧
      √(130 * Real.log ((symPowDimZ 9 20 : ℝ) + 1)) < (√((3329 : ℝ) / 2216)) ^ 20) := by
  have h512_eq : symPowDimZ 5 12 = 465920 := by decide
  have h768_eq : symPowDimZ 7 13 = 6945792 := by decide
  have h1024_eq : symPowDimZ 9 20 = 795674880 := by decide
  refine ⟨⟨h512_eq, by rw [h512_eq]; norm_num, ?_⟩,
          ⟨h768_eq, by rw [h768_eq]; norm_num, ?_⟩,
          ⟨h1024_eq, by rw [h1024_eq]; norm_num, ?_⟩⟩
  · rw [h512_eq]
    exact rs24_width_lt_pow_sqrt (D := 465920) (q := 3329) (den := 1786) (m := 12) (kpow := 19)
      (by omega) (by norm_num) (by norm_num)
  · rw [h768_eq]
    exact rs24_width_lt_pow_sqrt (D := 6945792) (q := 3329) (den := 1776) (m := 13) (kpow := 23)
      (by omega) (by norm_num) (by norm_num)
  · rw [h1024_eq]
    exact rs24_width_lt_pow_sqrt (D := 795674880) (q := 3329) (den := 2216) (m := 20) (kpow := 30)
      (by omega) (by norm_num) (by norm_num)

/-- **Priority 1B (Exact P01 Self-Form Sampler Crossovers under Zero-Bootstrap `Sym^m(g)`)**:
With zero `Boot.Setting`, the amplified Kannan gap `γ^m` overtakes the P01 self-form sampler width
lower bound `√(D_ℤ / (2π))` (cf. `sampler_width_self_lower_bound`) at:
- **ML-KEM-512** (`δ = 5, R² = 1785`): `m = 22`, `D_ℤ = 3,827,200 < 2^22`, `(4 · D_ℤ)^4 < 2^96`,
- **ML-KEM-768** (`δ = 7, R² = 1775`): `m = 29`, `D_ℤ = 415,528,960 < 2^29`,
- **ML-KEM-1024** (`δ = 9, R² = 2215`): `m = 67`, `D_ℤ = 4,318,989,753,600 < 2^42`. -/
theorem symPow_self_width_crossovers :
    (symPowDimZ 5 22 = 3827200 ∧ symPowDimZ 5 22 < 2 ^ 22 ∧
      (4 * symPowDimZ 5 22) ^ 4 < 2 ^ 96 ∧
      √((symPowDimZ 5 22 : ℝ) / (2 * Real.pi)) < (√((3329 : ℝ) / 1786)) ^ 22) ∧
    (symPowDimZ 7 29 = 415528960 ∧ symPowDimZ 7 29 < 2 ^ 29 ∧
      √((symPowDimZ 7 29 : ℝ) / (2 * Real.pi)) < (√((3329 : ℝ) / 1776)) ^ 29) ∧
    (symPowDimZ 9 67 = 4318989753600 ∧ symPowDimZ 9 67 < 2 ^ 42 ∧
      √((symPowDimZ 9 67 : ℝ) / (2 * Real.pi)) < (√((3329 : ℝ) / 2216)) ^ 67) := by
  have h512_eq : symPowDimZ 5 22 = 3827200 := by decide
  have h768_eq : symPowDimZ 7 29 = 415528960 := by decide
  have h1024_eq : symPowDimZ 9 67 = 4318989753600 := by decide
  refine ⟨⟨h512_eq, by rw [h512_eq]; norm_num, by rw [h512_eq]; norm_num, ?_⟩,
          ⟨h768_eq, by rw [h768_eq]; norm_num, ?_⟩,
          ⟨h1024_eq, by rw [h1024_eq]; norm_num, ?_⟩⟩
  · rw [h512_eq]
    simpa using sqrt_div_two_pi_lt_pow_sqrt (mult := 1) (D := 3827200) (q := 3329) (den := 1786)
      (m := 22) (by omega) (by norm_num)
  · rw [h768_eq]
    simpa using sqrt_div_two_pi_lt_pow_sqrt (mult := 1) (D := 415528960) (q := 3329) (den := 1776)
      (m := 29) (by omega) (by norm_num)
  · rw [h1024_eq]
    simpa using sqrt_div_two_pi_lt_pow_sqrt (mult := 1) (D := 4318989753600) (q := 3329) (den := 2216)
      (m := 67) (by omega) (by norm_num)

/-- **Priority 1C (Exact `5σ` Gaussian-Isolation Crossover for ML-KEM-512 at `m = 28`)**:
At `m = 28` (`D_ℤ = 9,205,760 < 2^24`), the amplified Kannan gap exceeds `5` times the self-form
width `√(D_ℤ / (2π))`, so the 1D Gaussian coset overlap `exp(-π · 5²)` drops strictly below `2^(-113)`. -/
theorem symPow_five_sigma_isolation_mlkem512 :
    symPowDimZ 5 28 = 9205760 ∧
    symPowDimZ 5 28 < 2 ^ 24 ∧
    (5 : ℝ) * √((symPowDimZ 5 28 : ℝ) / (2 * Real.pi)) < (√((3329 : ℝ) / 1786)) ^ 28 ∧
    Real.exp (-Real.pi * 5 ^ 2) < ((2 : ℝ)⁻¹) ^ 113 := by
  have h28_eq : symPowDimZ 5 28 = 9205760 := by decide
  refine ⟨h28_eq, by rw [h28_eq]; norm_num, ?_, ?_⟩
  · rw [h28_eq]
    exact sqrt_div_two_pi_lt_pow_sqrt (mult := 5) (D := 9205760) (q := 3329) (den := 1786)
      (m := 28) (by omega) (by norm_num)
  · have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hlog2 : Real.log 2 < (0.6931472 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hexp_eq : ((2 : ℝ)⁻¹) ^ 113 = Real.exp (-((113 : ℕ) * Real.log 2)) := by
      rw [inv_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [hexp_eq]
    apply Real.exp_lt_exp.mpr
    push_cast
    nlinarith

/-- **Priority 1D (All-`m` Algebraic Obstruction to Exact Orthogonal Splitting under `Sym^m(g)`)**:
For **every** symmetric power `m ≥ 1` and **every** nonzero Kannan embedding scale `M : ℤ` (`M ≠ 0`),
`(1 + M²)^m` **never** divides `3329^m`.

Consequently, although passing to `Sym^m(g)` overcomes the **sampler-width barrier** at `m = 22`
(and clears `5σ` at `m = 28`), the induced canonical form `Sym^m(g)` **never** turns `v_M^{⊗ m}`
into an exact orthogonal direct summand of `Sym^m(Λ_{A, t}^{(M)})` — because the orthogonal projection
coefficient `⟨w^{⊗ m}, v_M^{⊗ m}⟩ / ‖v_M^{⊗ m}‖² = 3329^m / (1 + M²)^m` is never an integer!
This formally proves why any zero-bootstrap `Sym^m(g)` attack must operate in the approximate/noisy
subgroup-state regime (Part 2) rather than exact `PoolState` (`ε = 0`). -/
theorem symPow_induced_form_not_orth_summand_arith {m : ℕ} (hm : 1 ≤ m) (M : ℤ) (hM : M ≠ 0) :
    ¬ ((1 + M ^ 2) ^ m ∣ (3329 : ℤ) ^ m) := by
  intro hdvd
  have hnat_pow : ((1 + M ^ 2).natAbs) ^ m ∣ 3329 ^ m := by
    have h := Int.natAbs_dvd_natAbs.2 hdvd
    simpa [Int.natAbs_pow] using h
  have hnat : (1 + M ^ 2).natAbs ∣ 3329 :=
    (Nat.pow_dvd_pow_iff (by omega : m ≠ 0)).1 hnat_pow
  have hprime : Nat.Prime 3329 := by norm_num
  rcases hprime.eq_one_or_self_of_dvd _ hnat with h1 | h3329
  · have hpos : 0 ≤ M ^ 2 := sq_nonneg M
    have hEq : 1 + M ^ 2 = 1 := by omega
    have hM2 : M ^ 2 = 0 := by omega
    exact hM (sq_eq_zero_iff.1 hM2)
  · have hpos : 0 ≤ M ^ 2 := sq_nonneg M
    have hEq : 1 + M ^ 2 = 3329 := by omega
    have habs : (M.natAbs : ℤ) ^ 2 = 3328 := by
      have : (M.natAbs : ℤ) ^ 2 = M ^ 2 := by simp [sq_abs]
      omega
    have hNat : M.natAbs ^ 2 = 3328 := by exact_mod_cast habs
    have hlt : M.natAbs < 58 := by
      by_contra h
      push Not at h
      have : 58 ^ 2 ≤ M.natAbs ^ 2 := Nat.pow_le_pow_left h 2
      omega
    have hgt : 57 < M.natAbs := by
      by_contra h
      push Not at h
      have : M.natAbs ^ 2 ≤ 57 ^ 2 := Nat.pow_le_pow_left h 2
      omega
    omega

end Priority1SymPow

/-! ## Part 2 — Priority 2: Formal `NoisyPoolState`, Fidelity Wall, & Binary Kuperberg Tree -/

section Priority2NoisyPool

variable {G Y : Type} [Group G] [Fintype Y] [DecidableEq Y] {μ L : ℕ}

/-- **Approximate Subgroup-Hiding State**:
A normalized state `ψ : Y → ℂ` whose diagonal representation coefficients `Δ.coeff ψ g` lie within
`ε_in` of `1` on `H` and within `ε_out` of `0` outside `H`. Exact `Hides Δ H ψ` is the `ε_in = ε_out = 0`
special case. -/
structure CoeffApproxHides (Δ : Representation G Y) (H : Subgroup G) (ε_in ε_out : ℝ) (ψ : Y → ℂ) : Prop where
  inside : ∀ g ∈ H, ‖Δ.coeff ψ g - 1‖ ≤ ε_in
  outside : ∀ g ∉ H, ‖Δ.coeff ψ g‖ ≤ ε_out
  unit : nsq ψ = 1
  hε_in : 0 ≤ ε_in
  hε_out : 0 ≤ ε_out

/-- Exact `Hides` is equivalent to `CoeffApproxHides` with zero inside and outside error. -/
theorem hides_iff_coeffApproxHides_zero {Δ : Representation G Y} {H : Subgroup G} {ψ : Y → ℂ} :
    Hides Δ H ψ ↔ CoeffApproxHides Δ H 0 0 ψ := by
  constructor
  · intro h
    refine ⟨fun g hg => ?_, fun g hg => ?_, h.nsq_eq, le_rfl, le_rfl⟩
    · simp [Representation.coeff, h.one g hg]
    · simp [Representation.coeff, h.zero g hg]
  · intro h
    refine ⟨fun g hg => ?_, fun g hg => ?_⟩
    · have h0 : ‖Δ.coeff ψ g - 1‖ ≤ 0 := h.inside g hg
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
    · have h0 : ‖Δ.coeff ψ g‖ ≤ 0 := h.outside g hg
      exact norm_le_zero_iff.1 h0

/-- **Noisy Quantum Pool-Register Invariant**:
Generalizes `WiredAmortizedSieve.PoolState` to approximate character states with inside error `ε_in`
and outside leakage `ε_out`. -/
structure NoisyPoolState {A A' : Subgroup G} {φ : F2.V μ → G} (_h : QL.Stab.IsLayer A A' φ)
    (K : Subgroup G) (Δ : Representation G Y) (η : F2.V μ) (ψ : Y → ℂ)
    (ε_in ε_out : ℝ) : Prop where
  inside : ∀ k ∈ K, ∀ v : F2.V μ, ‖Δ.coeff ψ (k * φ v) - (sgn (η ⬝ᵥ v) : ℂ)‖ ≤ ε_in
  outside : ∀ g ∉ K ⊔ A, ‖Δ.coeff ψ g‖ ≤ ε_out
  unit : nsq ψ = 1
  hε_in : 0 ≤ ε_in
  hε_out : 0 ≤ ε_out

/-- Exact `PoolState` is identically `NoisyPoolState` with `ε_in = 0, ε_out = 0`. -/
theorem poolState_iff_noisyPoolState_zero {A A' K : Subgroup G} {φ : F2.V μ → G}
    {h : QL.Stab.IsLayer A A' φ} {Δ : Representation G Y} {η : F2.V μ} {ψ : Y → ℂ} :
    PoolState h K Δ η ψ ↔ NoisyPoolState h K Δ η ψ 0 0 := by
  constructor
  · intro hp
    refine ⟨fun k hk v => ?_, fun g hg => ?_, hp.unit, le_rfl, le_rfl⟩
    · simp [hp.inside k hk v]
    · simp [hp.outside g hg]
  · intro hp
    refine ⟨fun k hk v => ?_, fun g hg => ?_, hp.unit⟩
    · exact sub_eq_zero.1 (norm_le_zero_iff.1 (hp.inside k hk v))
    · exact norm_le_zero_iff.1 (hp.outside g hg)

omit [DecidableEq Y] in
/-- Cauchy-Schwarz for `braket` on finite registers: `‖braket φ ψ‖ ≤ knorm φ * knorm ψ`. -/
theorem norm_braket_le (φ ψ : Y → ℂ) : ‖braket φ ψ‖ ≤ knorm φ * knorm ψ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 φ : EuclideanSpace ℂ Y)
    (WithLp.toLp 2 ψ : EuclideanSpace ℂ Y)
  rw [inner_toLp, norm_toLp, norm_toLp] at h
  exact h

/-- For any unitary representation `Δ` and unit state `ψ`, every diagonal matrix coefficient
satisfies `‖Δ.coeff ψ g‖ ≤ 1`. -/
theorem norm_coeff_le_one (Δ : Representation G Y) {ψ : Y → ℂ} (hψ : nsq ψ = 1) (g : G) :
    ‖Δ.coeff ψ g‖ ≤ 1 := by
  have hkn : knorm ψ = 1 := by rw [knorm_eq_sqrt, hψ, Real.sqrt_one]
  have hkn_act : knorm (Δ.act g *ᵥ ψ) = 1 := by
    rw [knorm_mulVec_of_isometry _ (Δ.unitary g), hkn]
  calc ‖Δ.coeff ψ g‖
      = ‖braket ψ (Δ.act g *ᵥ ψ)‖ := rfl
    _ ≤ knorm ψ * knorm (Δ.act g *ᵥ ψ) := norm_braket_le ψ (Δ.act g *ᵥ ψ)
    _ = 1 := by rw [hkn, hkn_act, mul_one]

/-- **Bridge from P01's `QL.Stab.Within` to `CoeffApproxHides`**:
Any state `ψ` within `knorm` distance `δ` of a `K`-hiding state (`QL.Stab.Within Δ K δ ψ`) satisfies
`CoeffApproxHides Δ K (2 * δ) (2 * δ) ψ` (and `‖Δ.coeff ψ g - Δ.coeff Φ g‖ ≤ 2 * δ` for all `g`). -/
theorem coeffApproxHides_of_within {Δ : Representation G Y} {K : Subgroup G} {δ : ℝ} {ψ : Y → ℂ}
    (hw : QL.Stab.Within Δ K δ ψ) :
    CoeffApproxHides Δ K (2 * δ) (2 * δ) ψ := by
  rcases hw.near with ⟨Φ, hΦ, hdist⟩
  have hδ : 0 ≤ δ := hw.nonneg
  have hknψ : knorm ψ = 1 := by rw [knorm_eq_sqrt, hw.unit, Real.sqrt_one]
  have hknΦ : knorm Φ = 1 := by rw [knorm_eq_sqrt, hΦ.nsq_eq, Real.sqrt_one]
  have hdiff : ∀ g : G, ‖Δ.coeff ψ g - Δ.coeff Φ g‖ ≤ 2 * δ := by
    intro g
    have hsplit : Δ.coeff ψ g - Δ.coeff Φ g =
        braket (ψ - Φ) (Δ.act g *ᵥ ψ) + braket Φ (Δ.act g *ᵥ (ψ - Φ)) := by
      simp only [Representation.coeff, mulVec_sub, braket_sub_left, braket_sub_right]
      ring
    rw [hsplit]
    calc ‖braket (ψ - Φ) (Δ.act g *ᵥ ψ) + braket Φ (Δ.act g *ᵥ (ψ - Φ))‖
        ≤ ‖braket (ψ - Φ) (Δ.act g *ᵥ ψ)‖ + ‖braket Φ (Δ.act g *ᵥ (ψ - Φ))‖ := norm_add_le _ _
      _ ≤ knorm (ψ - Φ) * knorm (Δ.act g *ᵥ ψ) + knorm Φ * knorm (Δ.act g *ᵥ (ψ - Φ)) :=
          add_le_add (norm_braket_le _ _) (norm_braket_le _ _)
      _ = knorm (ψ - Φ) * 1 + 1 * knorm (ψ - Φ) := by
          rw [knorm_mulVec_of_isometry _ (Δ.unitary g), knorm_mulVec_of_isometry _ (Δ.unitary g),
            hknψ, hknΦ]
      _ = 2 * knorm (ψ - Φ) := by ring
      _ ≤ 2 * δ := by linarith
  refine ⟨fun g hg => ?_, fun g hg => ?_, hw.unit, by linarith, by linarith⟩
  · have h1 := hdiff g
    rwa [show Δ.coeff Φ g = 1 from hΦ.one g hg] at h1
  · have h0 := hdiff g
    rwa [show Δ.coeff Φ g = 0 from hΦ.zero g hg, sub_zero] at h0

private theorem norm_prod_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) : ‖∏ i ∈ s, a i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, norm_mul]
    have hx1 : ‖a x‖ ≤ 1 := ha x (Finset.mem_insert_self x s)
    have hs1 : ‖∏ i ∈ s, a i‖ ≤ 1 := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    nlinarith [norm_nonneg (a x), norm_nonneg (∏ i ∈ s, a i)]

/-- **Unit-Disk Complex Product Telescoping Lemma**:
If `‖a i‖ ≤ 1` and `‖b i‖ ≤ 1` for all `i ∈ s`, then `‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖`. -/
theorem norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hsplit : a x * (∏ i ∈ s, a i) - b x * (∏ i ∈ s, b i) =
        (a x - b x) * (∏ i ∈ s, a i) + b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i)) := by ring
    rw [hsplit]
    have hpa : ‖∏ i ∈ s, a i‖ ≤ 1 :=
      norm_prod_le_one s a (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hbx : ‖b x‖ ≤ 1 := hb x (Finset.mem_insert_self x s)
    have hih := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    calc ‖(a x - b x) * (∏ i ∈ s, a i) + b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))‖
        ≤ ‖(a x - b x) * (∏ i ∈ s, a i)‖ + ‖b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))‖ :=
          norm_add_le _ _
      _ = ‖a x - b x‖ * ‖∏ i ∈ s, a i‖ + ‖b x‖ * ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖a x - b x‖ * 1 + 1 * ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hpa (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hbx (norm_nonneg _))
      _ ≤ ‖a x - b x‖ + ∑ i ∈ s, ‖a i - b i‖ := by linarith

/-- **Exact `NoisyPoolState` Composition Under Arbitrary Consumed-Only Subset Merging**:
Given a pool of `L` registers satisfying `NoisyPoolState h K (Δ j) (η j) (ψ j) (ε_in j) (ε_out j)`
and **any** subset `S : Finset (Fin L)`, the consumed-only diagonal tensor product
`Ψ_S := tensorOfFamily (fun j : S => ψ j.1)` under `subsetRep S Δ` satisfies `NoisyPoolState` for the
summed character `∑ j ∈ S, η j` with:
1. **Linear inside-error accumulation**: `∑ j ∈ S, ε_in j`,
2. **Exponential outside-error suppression**: `∏ j ∈ S, ε_out j`,
3. **Zero cloning**: every unconsumed register `j ∉ S` retains its exact `NoisyPoolState` invariant. -/
theorem noisy_subset_merge {A A' K : Subgroup G} {φ : F2.V μ → G}
    (h : QL.Stab.IsLayer A A' φ)
    {Y : Fin L → Type} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (Δ : ∀ j, Representation G (Y j))
    (η : Fin L → F2.V μ)
    (ψ : ∀ j, Y j → ℂ)
    (ε_in ε_out : Fin L → ℝ)
    (hpool : ∀ j : Fin L, NoisyPoolState h K (Δ j) (η j) (ψ j) (ε_in j) (ε_out j))
    (S : Finset (Fin L)) :
    let Ψ_S : (∀ j : S, Y j.1) → ℂ := tensorOfFamily (fun j : S => ψ j.1)
    NoisyPoolState h K (subsetRep S Δ) (∑ j ∈ S, η j) Ψ_S
      (∑ j ∈ S, ε_in j) (∏ j ∈ S, ε_out j) ∧
    (∀ j : Fin L, j ∉ S → NoisyPoolState h K (Δ j) (η j) (ψ j) (ε_in j) (ε_out j)) := by
  intro Ψ_S
  have hunit : nsq Ψ_S = 1 := by
    have hc : (nsq Ψ_S : ℂ) = 1 := by
      rw [← braket_self, show Ψ_S = tensorOfFamily (fun j : S => ψ j.1) from rfl,
        braket_tensorOfFamily]
      exact Finset.prod_eq_one fun (j : S) _ => by
        rw [braket_self]
        exact_mod_cast (hpool j.1).unit
    exact_mod_cast hc
  have hcoeff : ∀ g : G, (subsetRep S Δ).coeff Ψ_S g = ∏ j : S, (Δ j.1).coeff (ψ j.1) g := by
    intro g
    simp only [Ψ_S, Representation.coeff, subsetRep, piKron_mulVec_tensorOfFamily,
      braket_tensorOfFamily]
  refine ⟨⟨?_, ?_, hunit,
      Finset.sum_nonneg fun j _ => (hpool j).hε_in,
      Finset.prod_nonneg fun j _ => (hpool j).hε_out⟩,
    fun j _ => hpool j⟩
  · intro k hk v
    rw [hcoeff (k * φ v)]
    have hsgn_prod : (sgn ((∑ j ∈ S, η j) ⬝ᵥ v) : ℂ) =
        ∏ j : S, (sgn (η j.1 ⬝ᵥ v) : ℂ) := by
      have hdot : (∑ j ∈ S, η j) ⬝ᵥ v = ∑ j ∈ S, (η j ⬝ᵥ v) := sum_dotProduct S η v
      rw [hdot, AddChar.map_sum, Int.cast_prod,
        ← Finset.prod_coe_sort S (fun j => (sgn (η j ⬝ᵥ v) : ℂ))]
    rw [hsgn_prod]
    have ha : ∀ j ∈ (Finset.univ : Finset S), ‖(Δ j.1).coeff (ψ j.1) (k * φ v)‖ ≤ 1 :=
      fun j _ => norm_coeff_le_one (Δ j.1) (hpool j.1).unit (k * φ v)
    have hb : ∀ j ∈ (Finset.univ : Finset S), ‖(sgn (η j.1 ⬝ᵥ v) : ℂ)‖ ≤ 1 := by
      intro j _
      have hval : sgn (η j.1 ⬝ᵥ v) = 1 ∨ sgn (η j.1 ⬝ᵥ v) = -1 := by
        generalize η j.1 ⬝ᵥ v = a
        revert a
        decide
      rcases hval with h1 | h1 <;> rw [h1] <;> norm_num
    calc ‖(∏ j : S, (Δ j.1).coeff (ψ j.1) (k * φ v)) - ∏ j : S, (sgn (η j.1 ⬝ᵥ v) : ℂ)‖
        ≤ ∑ j : S, ‖(Δ j.1).coeff (ψ j.1) (k * φ v) - (sgn (η j.1 ⬝ᵥ v) : ℂ)‖ :=
          norm_prod_sub_prod_le Finset.univ _ _ ha hb
      _ ≤ ∑ j : S, ε_in j.1 := Finset.sum_le_sum fun j _ => (hpool j.1).inside k hk v
      _ = ∑ j ∈ S, ε_in j := Finset.sum_coe_sort S ε_in
  · intro g hg
    rw [hcoeff g, norm_prod]
    calc ∏ j : S, ‖(Δ j.1).coeff (ψ j.1) g‖
        ≤ ∏ j : S, ε_out j.1 := by
          gcongr with j _
          exact (hpool j.1).outside g hg
      _ = ∏ j ∈ S, ε_out j := Finset.prod_coe_sort S ε_out

/-- **Noisy Zero-Sum `ApproxHides` Synthesis (Generalized `hides_subset_of_zero_sum`)**:
When a subset `S ⊆ Fin L` of uniform noisy pool registers `(ε_in, ε_out)` cancels its characters
(`∑ j ∈ S, η j = 0`), the consumed-only diagonal tensor product `Ψ_S` satisfies:
`ApproxHides (subsetRep S Δ) (K ⊔ A) (S.card * ε_in) (ε_out ^ S.card) Ψ_S`
while all unconsumed registers `j ∉ S` remain untouched! -/
theorem noisy_hides_subset_of_zero_sum {A A' K : Subgroup G} {φ : F2.V μ → G}
    (h : QL.Stab.IsLayer A A' φ) (hK : A' ≤ K)
    {Y : Fin L → Type} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (Δ : ∀ j, Representation G (Y j))
    (η : Fin L → F2.V μ)
    (ψ : ∀ j, Y j → ℂ)
    {ε_in ε_out : ℝ}
    (hpool : ∀ j : Fin L, NoisyPoolState h K (Δ j) (η j) (ψ j) ε_in ε_out)
    (S : Finset (Fin L)) (hsum : ∑ j ∈ S, η j = 0) :
    let Ψ_S : (∀ j : S, Y j.1) → ℂ := tensorOfFamily (fun j : S => ψ j.1)
    CoeffApproxHides (subsetRep S Δ) (K ⊔ A) ((S.card : ℝ) * ε_in) (ε_out ^ S.card) Ψ_S ∧
    (∀ j : Fin L, j ∉ S → NoisyPoolState h K (Δ j) (η j) (ψ j) ε_in ε_out) := by
  intro Ψ_S
  have hmerge := noisy_subset_merge h Δ η ψ (fun _ => ε_in) (fun _ => ε_out) hpool S
  rcases hmerge with ⟨hnp, hunused⟩
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.prod_const] at hnp
  refine ⟨⟨?_, hnp.outside, hnp.unit, hnp.hε_in, hnp.hε_out⟩, hunused⟩
  intro g hg
  obtain ⟨k, hk, v, rfl⟩ := h.exists_mul hK hg
  simpa using hnp.inside k hk v

/-- **Exact `w = 2` Kuperberg Binary Character Merge on `NoisyPoolState`**:
Merging any two registers `(η₀, ψ₀)` and `(η₁, ψ₁)` adds their characters (`η₀ + η₁`), adds their
inside errors (`ε_in₀ + ε_in₁`), and **multiplies** their outside errors (`ε_out₀ * ε_out₁`). -/
theorem noisy_kuperberg_binary_merge {A A' K : Subgroup G} {φ : F2.V μ → G}
    (h : QL.Stab.IsLayer A A' φ)
    {Y : Fin 2 → Type} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (Δ : ∀ j, Representation G (Y j))
    (η : Fin 2 → F2.V μ)
    (ψ : ∀ j, Y j → ℂ)
    (ε_in ε_out : Fin 2 → ℝ)
    (hpool : ∀ j : Fin 2, NoisyPoolState h K (Δ j) (η j) (ψ j) (ε_in j) (ε_out j)) :
    NoisyPoolState h K (subsetRep Finset.univ Δ) (η 0 + η 1)
      (tensorOfFamily (fun j : (Finset.univ : Finset (Fin 2)) => ψ j.1))
      (ε_in 0 + ε_in 1) (ε_out 0 * ε_out 1) := by
  have hm := (noisy_subset_merge h Δ η ψ ε_in ε_out hpool Finset.univ).1
  simpa [Fin.sum_univ_two, Fin.prod_univ_two] using hm

/-- **Tightness / Physical Fidelity-Wall Lower Bound**:
If each of `W` merged registers suffers uniform real attenuation `1 - ε` (`0 ≤ ε ≤ 1`) on `H`,
then the diagonal overlap of the `W`-fold tensor product decays at least as fast as
`(1 - ε)^W ≤ exp(-W · ε)`. Thus `W · ε = O(1)` is a **fundamental physical fidelity barrier**,
not an artifact of the triangle inequality in `norm_prod_sub_prod_le`! -/
theorem attenuation_fidelity_wall (W : ℕ) {ε : ℝ} (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - ε) ^ W ≤ Real.exp (-(W : ℝ) * ε) := by
  have h1 : 1 - ε ≤ Real.exp (-ε) := by
    linarith [Real.add_one_le_exp (-ε)]
  have h1_nonneg : 0 ≤ 1 - ε := by linarith
  calc (1 - ε) ^ W
      ≤ (Real.exp (-ε)) ^ W := pow_le_pow_left₀ h1_nonneg h1 W
    _ = Real.exp ((W : ℝ) * (-ε)) := (Real.exp_nat_mul (-ε) W).symm
    _ = Real.exp (-(W : ℝ) * ε) := by ring_nf

/-- Exact `κ`-level recursive inside-error amplification (`w_j · ε`) and outside-error suppression
(`ε ^ w_j`) across merge arities `w : Fin κ → ℕ`. -/
def multiLevelInsideErr : ∀ {κ : ℕ}, (Fin κ → ℕ) → ℝ → ℝ
  | 0, _, ε => ε
  | _ + 1, w, ε => (w 0 : ℝ) * multiLevelInsideErr (fun j => w j.succ) ε

def multiLevelOutsideErr : ∀ {κ : ℕ}, (Fin κ → ℕ) → ℝ → ℝ
  | 0, _, ε => ε
  | _ + 1, w, ε => (multiLevelOutsideErr (fun j => w j.succ) ε) ^ (w 0)

/-- **Closed-Form Multi-Level Error Law**:
Across `κ` levels with merge arities `w : Fin κ → ℕ` and total leaf count `W = ∏ j, w j`:
- inside error multiplies by `W`: `multiLevelInsideErr w ε_in = W * ε_in`,
- outside error raises to power `W`: `multiLevelOutsideErr w ε_out = ε_out ^ W`. -/
theorem noisy_multilevel_error_law :
    ∀ {κ : ℕ} (w : Fin κ → ℕ) (ε_in ε_out : ℝ),
      multiLevelInsideErr w ε_in = ((∏ j, w j : ℕ) : ℝ) * ε_in ∧
      multiLevelOutsideErr w ε_out = ε_out ^ (∏ j, w j)
  | 0, _, ε_in, ε_out => by simp [multiLevelInsideErr, multiLevelOutsideErr]
  | κ + 1, w, ε_in, ε_out => by
      have ih := noisy_multilevel_error_law (fun j : Fin κ => w j.succ) ε_in ε_out
      constructor
      · simp only [multiLevelInsideErr, ih.1, Fin.prod_univ_succ, Nat.cast_mul]
        ring
      · simp only [multiLevelOutsideErr, ih.2, Fin.prod_univ_succ, ← pow_mul, mul_comm]

/-- **Deterministic Zero-Probability Pigeonhole Binary Pairing**:
In any pool of `L > 2^b` registers carrying `b`-bit `𝔽₂`-slice labels `f : Fin L → V b`, there
always exist two **distinct** registers `i ≠ j` whose `b`-bit slices cancel (`f i + f j = 0`). -/
theorem pigeonhole_binary_pair_exists {b L : ℕ} (hL : 2 ^ b < L) (f : Fin L → F2.V b) :
    ∃ i j : Fin L, i ≠ j ∧ f i + f j = 0 := by
  have hcard : Fintype.card (F2.V b) < Fintype.card (Fin L) := by
    rw [Fintype.card_fin]
    have hV : Fintype.card (F2.V b) = 2 ^ b := by
      simp [F2.V, Fintype.card_pi, ZMod.card]
    rw [hV]
    exact hL
  obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨i, j, hne, ?_⟩
  rw [hij]
  exact ZModModule.add_self (f j)

/-- Exact bottom-level preparation count for a `d`-level deterministic pigeonhole binary Kuperberg
tree clearing `b` bits per level: at each level `N_in = 2 * N_out + 2^b` (leaving at most `2^b`
unmatched residues while deterministically producing `N_out` disjoint matched pairs). -/
def kuperbergPrep : ℕ → ℕ → ℕ → ℕ
  | 0, _, N => N
  | d + 1, b, N => 2 * kuperbergPrep d b N + 2 ^ b

/-- Exact closed form of the deterministic pigeonhole Kuperberg preparation count:
`kuperbergPrep d b N = 2^d * N + (2^d - 1) * 2^b`. -/
theorem kuperbergPrep_eq (d b N : ℕ) :
    kuperbergPrep d b N = 2 ^ d * N + (2 ^ d - 1) * 2 ^ b := by
  induction d with
  | zero => simp [kuperbergPrep]
  | succ d ih =>
    simp only [kuperbergPrep, ih]
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    have hpos2 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow (d + 1) 2 (by omega)
    zify [hpos, hpos2]
    ring

/-- **ML-KEM-512 Deterministic Binary Kuperberg & Fidelity-Budget Coupling Theorem**:
Combining `kuperbergPrep` (leaf count `W = 2^d` per output state) with `symPow_five_sigma_isolation_mlkem512`
at `m = 28` (`D_ℤ = 9,205,760 < 2^24`, 1D Gaussian overlap `< 2^(-113)`):
1. **`μ = 768` bits** (`d = 24, b = 32`, `24 * 32 = 768`):
   - Total bottom preparations: `kuperbergPrep 24 32 1 < 2^56` (a `2^27×` reduction vs `2^83` in
     `WiredAmortizedSieve.mlkem512_768_wired_prep_and_depth`!),
   - Leaves per output state: `W = 2^24`,
   - Fidelity budget at `ε_in = exp(-25π)`: `2^24 · exp(-25π) < 2^(-89) ≪ 1/16`,
   - Total register-dimension product: `kuperbergPrep 24 32 1 * D_ℤ(5, 28) < 2^80`!
2. **`μ = 1280` bits** (`d = 32, b = 40`, `32 * 40 = 1280`):
   - Total bottom preparations: `kuperbergPrep 32 40 1 < 2^72`,
   - Leaves per output state: `W = 2^32`,
   - Fidelity budget at `ε_in = exp(-25π)`: `2^32 · exp(-25π) < 2^(-81) ≪ 1/16`,
   - Total register-dimension product: `kuperbergPrep 32 40 1 * D_ℤ(5, 28) < 2^96`. -/
theorem mlkem512_kuperberg_and_fidelity_coupling :
    (24 * 32 = 768 ∧
      kuperbergPrep 24 32 1 < 2 ^ 56 ∧
      kuperbergPrep 24 32 1 * symPowDimZ 5 28 < 2 ^ 80 ∧
      ((2 : ℝ) ^ 24) * Real.exp (-Real.pi * 5 ^ 2) < ((2 : ℝ)⁻¹) ^ 89) ∧
    (32 * 40 = 1280 ∧
      kuperbergPrep 32 40 1 < 2 ^ 72 ∧
      kuperbergPrep 32 40 1 * symPowDimZ 5 28 < 2 ^ 96 ∧
      ((2 : ℝ) ^ 32) * Real.exp (-Real.pi * 5 ^ 2) < ((2 : ℝ)⁻¹) ^ 81) := by
  have hexp : Real.exp (-Real.pi * 5 ^ 2) < ((2 : ℝ)⁻¹) ^ 113 :=
    symPow_five_sigma_isolation_mlkem512.2.2.2
  have h28 : symPowDimZ 5 28 = 9205760 := by decide
  have hk768 : kuperbergPrep 24 32 1 = 2 ^ 24 + (2 ^ 24 - 1) * 2 ^ 32 := by
    simpa using kuperbergPrep_eq 24 32 1
  have hk1280 : kuperbergPrep 32 40 1 = 2 ^ 32 + (2 ^ 32 - 1) * 2 ^ 40 := by
    simpa using kuperbergPrep_eq 32 40 1
  refine ⟨⟨by decide, ?_, ?_, ?_⟩, ⟨by decide, ?_, ?_, ?_⟩⟩
  · rw [hk768]; norm_num
  · rw [hk768, h28]; norm_num
  · calc ((2 : ℝ) ^ 24) * Real.exp (-Real.pi * 5 ^ 2)
        < ((2 : ℝ) ^ 24) * ((2 : ℝ)⁻¹) ^ 113 := by gcongr
      _ = ((2 : ℝ)⁻¹) ^ 89 := by norm_num
  · rw [hk1280]; norm_num
  · rw [hk1280, h28]; norm_num
  · calc ((2 : ℝ) ^ 32) * Real.exp (-Real.pi * 5 ^ 2)
        < ((2 : ℝ) ^ 32) * ((2 : ℝ)⁻¹) ^ 113 := by gcongr
      _ = ((2 : ℝ)⁻¹) ^ 81 := by norm_num

end Priority2NoisyPool

/-! ## Part 3 — Priority 3: `𝓞_{E₇}` Module-Slide Quantitative Verdict (`m = 1` Fallback) -/

section Priority3OE7ModuleSlide

/-- Index type after restricting scalars `k` times down `EN k ⊃ … ⊃ EN 0 = ℚ`. -/
def ResTowerIdx : ℕ → Type → Type
  | 0, ι => ι
  | k + 1, ι => ResTowerIdx k (Fin 2 × ι)

instance instFintypeResTowerIdx : ∀ (k : ℕ) (ι : Type) [Fintype ι], Fintype (ResTowerIdx k ι)
  | 0, _, h => h
  | k + 1, ι, h => @instFintypeResTowerIdx k (Fin 2 × ι) (@instFintypeProd (Fin 2) ι _ h)

instance instDecidableEqResTowerIdx : ∀ (k : ℕ) (ι : Type) [DecidableEq ι], DecidableEq (ResTowerIdx k ι)
  | 0, _, h => h
  | k + 1, ι, h => @instDecidableEqResTowerIdx k (Fin 2 × ι) (@instDecidableEqProd (Fin 2) ι _ h)

theorem card_resTowerIdx : ∀ (k : ℕ) (ι : Type) [Fintype ι],
    Fintype.card (ResTowerIdx k ι) = 2 ^ k * Fintype.card ι
  | 0, ι, _ => by simp [ResTowerIdx]
  | k + 1, ι, _ => by
      change Fintype.card (ResTowerIdx k (Fin 2 × ι)) = 2 ^ (k + 1) * Fintype.card ι
      rw [card_resTowerIdx k (Fin 2 × ι), Fintype.card_prod, Fintype.card_fin]
      ring

/-- `k`-fold restriction of scalars of a Hermitian `EN k`-lattice down to `EN 0 = ℚ`. -/
noncomputable def resTowerLat :
    ∀ (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι],
      HermitianLattice (EN k) ι → HermitianLattice (EN 0) (ResTowerIdx k ι)
  | 0, _, _, _, M => M
  | k + 1, ι, _, _, M =>
      resTowerLat k (M.res ((QL.towerBasis k).smulTower (Pi.basisFun (EN (k + 1)) ι)))

theorem rk_resTowerLat :
    ∀ (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (M : HermitianLattice (EN k) ι),
      (resTowerLat k M).rank = 2 ^ k * M.rank
  | 0, _, _, _, M => by simp [resTowerLat]; rfl
  | k + 1, ι, _, _, M => by
      change (resTowerLat k (M.res ((QL.towerBasis k).smulTower (Pi.basisFun (EN (k + 1)) ι)))).rank =
        2 ^ (k + 1) * M.rank
      rw [rk_resTowerLat k]
      have h2 : Module.finrank (EN k) (EN (k + 1)) = 2 := (QL.fieldStep_theta k).finrank
      rw [HermitianLattice.rk_res _ M h2]
      ring

/-- **Tower-Bypass Dimensions for Rank-`r` `𝓞_{E₇}`-Modules (`m = 1`)**:
Directly wires `QL.P01.Tower.Restriction` at `k = 7` (`[E₇ : ℚ] = 128`):
rank-`r` `𝓞_{E₇}`-modules restrict to `ℤ`-dimension `128 · r` (`256, 384, 512, 640` for `r = 2, 3, 4, 5`),
with 7-level trace-lift scalar factor `8^7 = 2^21` and `1×` condition-number distortion
(zero intermediate `Boot`/`Approx` calls). -/
theorem oe7_module_resTower_dims (r : ℕ) (M : HermitianLattice (EN 7) (Fin r)) :
    Fintype.card (ResTowerIdx 7 (Fin r)) = 128 * r ∧
    (resTowerLat 7 M).rank = 128 * M.rank ∧
    (8 : ℕ) ^ 7 = 2 ^ 21 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [card_resTowerIdx 7 (Fin r), Fintype.card_fin]
    norm_num
  · rw [rk_resTowerLat 7 M]
    norm_num

/-- **ML-KEM-512 `m = 1` `𝓞_{E₇}` Module-Slide Exact Threshold Verdict**:
For the standard `D = 1025`-dimensional ML-KEM-512 Kannan lattice (`q = 3329`, `det(Λ) = 3329^512`,
secret norm `‖v‖ = √1786`), comparing the GSA last-block Gram-Schmidt norm
`b*_GH(β) = δ_GH(β)^(2β - D) · det(Λ)^(1/D)` against the projected secret norm `√(β / D) · √1786`
at `𝓞_{E₇}`-module block sizes `β = 128 · r` (`r = 2, 3, 4`):
1. **Rank 2 (`β = 256`, `δ_GH = 1.005374`)**: `b*_GH < 4 < 21 < √(256/1025) · √1786` — **FAILS** uSVP
   recovery by `> 5×` (even though heuristic BDGL in dim 256 is `2^74.8` and provable ADRS15 is `2^288`).
2. **Rank 3 (`β = 384`, `δ_GH = 1.004096`)**: `b*_GH < 21 < 25 < √(384/1025) · √1786` — **STILL FAILS**
   uSVP recovery directly (`2 · 384 < 1025`).
3. **Rank 4 (`β = 512`, `δ_GH = 1.003347`)**: `b*_GH > 57 > 30 > √(512/1025) · √1786` — **MINIMAL**
   clearing `𝓞_{E₇}` rank, with heuristic BDGL exponent `0.292 · 512 = 149.504 > 149` and provable
   ADRS15 cost `2^512 · 512^4 = 2^548` (far above `2^90`).

This quantitatively explains why pure `m = 1` `𝓞_{E₇}` Module-Slide cannot reach `2^90` on ML-KEM-512,
confirming that reaching `< 2^90` requires `Sym^m` gap amplification (Parts 1–2). -/
theorem mlkem512_oe7_module_slide_verdict :
    -- Rank 2 (β = 256): det^{1/1025} < 58, (1.005374)^(-513) * 58 < 4 < √(256/1025 * 1786)
    ((3329 : ℝ) ^ (512 : ℕ) < (58 : ℝ) ^ (1025 : ℕ) ∧
      (58 : ℝ) / (1005374 / 1000000 : ℝ) ^ (513 : ℕ) < 4 ∧
      (4 : ℝ) < √((256 : ℝ) / 1025 * 1786)) ∧
    -- Rank 3 (β = 384): (1.004096)^(-257) * 58 < 21 < √(384/1025 * 1786)
    ((58 : ℝ) / (1004096 / 1000000 : ℝ) ^ (257 : ℕ) < 21 ∧
      (21 : ℝ) < √((384 : ℝ) / 1025 * 1786)) ∧
    -- Rank 4 (β = 512): det^{1/1025} > 57, (1.003347)^(-1) * 57 > 56 > 30 > √(512/1025 * 1786)
    ((57 : ℝ) ^ (1025 : ℕ) < (3329 : ℝ) ^ (512 : ℕ) ∧
      (56 : ℝ) < (57 : ℝ) / (1003347 / 1000000 : ℝ) ∧
      √((512 : ℝ) / 1025 * 1786) < 30 ∧
      (292 : ℕ) * 512 > 149 * 1000 ∧
      (2 : ℕ) ^ 512 * 512 ^ 4 = 2 ^ 548) := by
  have h512_adrs : (2 : ℕ) ^ 512 * 512 ^ 4 = 2 ^ 548 := by
    have h512_pow : (512 : ℕ) ^ 4 = 2 ^ 36 := by norm_num
    rw [h512_pow, ← pow_add]
  have hsqrt256 : (4 : ℝ) < √((256 : ℝ) / 1025 * 1786) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt384 : (21 : ℝ) < √((384 : ℝ) / 1025 * 1786) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt512 : √((512 : ℝ) / 1025 * 1786) < 30 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hdet_hi : (3329 : ℝ) ^ (512 : ℕ) < (58 : ℝ) ^ (1025 : ℕ) := by
    have h2 : (3329 : ℝ) < (58 : ℝ) ^ 2 := by norm_num
    have hpow : (3329 : ℝ) ^ (512 : ℕ) < ((58 : ℝ) ^ 2) ^ (512 : ℕ) :=
      pow_lt_pow_left₀ h2 (by norm_num) (by omega)
    have hmul : ((58 : ℝ) ^ 2) ^ (512 : ℕ) = (58 : ℝ) ^ (1024 : ℕ) := by rw [← pow_mul]
    have h1 : (58 : ℝ) ^ (1024 : ℕ) < (58 : ℝ) ^ (1025 : ℕ) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  have hdet_lo : (57 : ℝ) ^ (1025 : ℕ) < (3329 : ℝ) ^ (512 : ℕ) := by
    -- Bernoulli: (3329 / 3249)^16 = (1 + 80/3249)^16 ≥ 1 + 16 * 80 / 3249 > 4/3,
    -- and (4/3)^32 = ((4/3)^4)^8 > 3^8 = 6561 > 57!
    have hbern : (4 / 3 : ℝ) < ((3329 : ℝ) / 3249) ^ (16 : ℕ) := by
      have h1 : (1 : ℝ) + (16 : ℕ) * (80 / 3249 : ℝ) ≤ (1 + (80 / 3249 : ℝ)) ^ (16 : ℕ) :=
        one_add_mul_le_pow (by norm_num) 16
      have heq : (1 + (80 / 3249 : ℝ)) = (3329 : ℝ) / 3249 := by norm_num
      rw [heq] at h1
      linarith
    have h43 : (57 : ℝ) < (4 / 3 : ℝ) ^ (32 : ℕ) := by
      have h4 : (3 : ℝ) < (4 / 3 : ℝ) ^ (4 : ℕ) := by norm_num
      have h8 : (3 : ℝ) ^ (8 : ℕ) < ((4 / 3 : ℝ) ^ (4 : ℕ)) ^ (8 : ℕ) :=
        pow_lt_pow_left₀ h4 (by norm_num) (by omega)
      rw [← pow_mul] at h8
      linarith [show (57 : ℝ) < (3 : ℝ) ^ (8 : ℕ) by norm_num]
    have h512 : (57 : ℝ) < ((3329 : ℝ) / 3249) ^ (512 : ℕ) := by
      have h32 : (4 / 3 : ℝ) ^ (32 : ℕ) < (((3329 : ℝ) / 3249) ^ (16 : ℕ)) ^ (32 : ℕ) :=
        pow_lt_pow_left₀ hbern (by norm_num) (by omega)
      rw [← pow_mul] at h32
      exact h43.trans h32
    have h3249_pos : (0 : ℝ) < (3249 : ℝ) ^ (512 : ℕ) := by positivity
    rw [div_pow, lt_div_iff₀ h3249_pos] at h512
    have h57_eq : (57 : ℝ) ^ (1025 : ℕ) = (57 : ℝ) * (3249 : ℝ) ^ (512 : ℕ) := by
      calc (57 : ℝ) ^ (1025 : ℕ)
          = (57 : ℝ) * (57 : ℝ) ^ (1024 : ℕ) := by rw [← pow_succ']
        _ = (57 : ℝ) * ((57 : ℝ) ^ 2) ^ (512 : ℕ) := by rw [← pow_mul]
        _ = (57 : ℝ) * (3249 : ℝ) ^ (512 : ℕ) := by norm_num
    linarith
  have h256_gap : (58 : ℝ) / (1005374 / 1000000 : ℝ) ^ (513 : ℕ) < 4 := by
    -- Repeated squaring: (1.005374)^64 > 7/5, so (1.005374)^512 > (7/5)^8 > 14.5 = 58/4!
    let x : ℝ := 1005374 / 1000000
    have h2 : (10107 / 10000 : ℝ) < x ^ 2 := by dsimp [x]; norm_num
    have h4 : (10215 / 10000 : ℝ) < x ^ 4 := by
      have := pow_lt_pow_left₀ h2 (by norm_num) (by omega : 2 ≠ 0)
      rw [← pow_mul] at this; linarith [show (10215 / 10000 : ℝ) < (10107 / 10000 : ℝ) ^ 2 by norm_num]
    have h8 : (10434 / 10000 : ℝ) < x ^ 8 := by
      have := pow_lt_pow_left₀ h4 (by norm_num) (by omega : 2 ≠ 0)
      rw [← pow_mul] at this; linarith [show (10434 / 10000 : ℝ) < (10215 / 10000 : ℝ) ^ 2 by norm_num]
    have h16 : (10886 / 10000 : ℝ) < x ^ 16 := by
      have := pow_lt_pow_left₀ h8 (by norm_num) (by omega : 2 ≠ 0)
      rw [← pow_mul] at this; linarith [show (10886 / 10000 : ℝ) < (10434 / 10000 : ℝ) ^ 2 by norm_num]
    have h32 : (1185 / 1000 : ℝ) < x ^ 32 := by
      have := pow_lt_pow_left₀ h16 (by norm_num) (by omega : 2 ≠ 0)
      rw [← pow_mul] at this; linarith [show (1185 / 1000 : ℝ) < (10886 / 10000 : ℝ) ^ 2 by norm_num]
    have h64 : (7 / 5 : ℝ) < x ^ 64 := by
      have := pow_lt_pow_left₀ h32 (by norm_num) (by omega : 2 ≠ 0)
      rw [← pow_mul] at this; linarith [show (7 / 5 : ℝ) < (1185 / 1000 : ℝ) ^ 2 by norm_num]
    have h512 : (58 / 4 : ℝ) < x ^ 512 := by
      have h8 := pow_lt_pow_left₀ h64 (by norm_num) (by omega : 8 ≠ 0)
      rw [← pow_mul] at h8
      exact (show (58 / 4 : ℝ) < (7 / 5 : ℝ) ^ 8 by norm_num).trans h8
    have h513 : (58 / 4 : ℝ) < x ^ 513 :=
      h512.trans (pow_lt_pow_right₀ (by dsimp [x]; norm_num) (by omega))
    rw [div_lt_iff₀ (by positivity)]
    have hm := mul_lt_mul_of_pos_left h513 (by norm_num : (0 : ℝ) < 4)
    have h58 : (58 : ℝ) = 4 * (58 / 4) := by ring
    rw [h58]
    exact hm
  have h384_gap : (58 : ℝ) / (1004096 / 1000000 : ℝ) ^ (257 : ℕ) < 21 := by
    -- Repeated squaring: (1.004096)^256 > 2.8 > 58/21!
    let y : ℝ := 1004096 / 1000000
    have h2 : (10082 / 10000 : ℝ) < y ^ 2 := by dsimp [y]; norm_num
    have h4 : (10164 / 10000 : ℝ) < y ^ 4 := by
      have := pow_lt_pow_left₀ h2 (by norm_num) (by omega : 2 ≠ 0)
      rw [← pow_mul] at this; linarith [show (10164 / 10000 : ℝ) < (10082 / 10000 : ℝ) ^ 2 by norm_num]
    have h8 : (1033 / 1000 : ℝ) < y ^ 8 := by
      have := pow_lt_pow_left₀ h4 (by norm_num) (by omega : 2 ≠ 0)
      rw [← pow_mul] at this; linarith [show (1033 / 1000 : ℝ) < (10164 / 10000 : ℝ) ^ 2 by norm_num]
    have h16 : (1067 / 1000 : ℝ) < y ^ 16 := by
      have := pow_lt_pow_left₀ h8 (by norm_num) (by omega : 2 ≠ 0)
      rw [← pow_mul] at this; linarith [show (1067 / 1000 : ℝ) < (1033 / 1000 : ℝ) ^ 2 by norm_num]
    have h32 : (1138 / 1000 : ℝ) < y ^ 32 := by
      have := pow_lt_pow_left₀ h16 (by norm_num) (by omega : 2 ≠ 0)
      rw [← pow_mul] at this; linarith [show (1138 / 1000 : ℝ) < (1067 / 1000 : ℝ) ^ 2 by norm_num]
    have h64 : (1295 / 1000 : ℝ) < y ^ 64 := by
      have := pow_lt_pow_left₀ h32 (by norm_num) (by omega : 2 ≠ 0)
      rw [← pow_mul] at this; linarith [show (1295 / 1000 : ℝ) < (1138 / 1000 : ℝ) ^ 2 by norm_num]
    have h128 : (1677 / 1000 : ℝ) < y ^ 128 := by
      have := pow_lt_pow_left₀ h64 (by norm_num) (by omega : 2 ≠ 0)
      rw [← pow_mul] at this; linarith [show (1677 / 1000 : ℝ) < (1295 / 1000 : ℝ) ^ 2 by norm_num]
    have h256 : (58 / 21 : ℝ) < y ^ 256 := by
      have := pow_lt_pow_left₀ h128 (by norm_num) (by omega : 2 ≠ 0)
      rw [← pow_mul] at this; linarith [show (58 / 21 : ℝ) < (1677 / 1000 : ℝ) ^ 2 by norm_num]
    have h257 : (58 / 21 : ℝ) < y ^ 257 :=
      h256.trans (pow_lt_pow_right₀ (by dsimp [y]; norm_num) (by omega))
    rw [div_lt_iff₀ (by positivity)]
    have hm := mul_lt_mul_of_pos_left h257 (by norm_num : (0 : ℝ) < 21)
    have h58 : (58 : ℝ) = 21 * (58 / 21) := by ring
    rw [h58]
    exact hm
  refine ⟨⟨hdet_hi, h256_gap, hsqrt256⟩, ⟨h384_gap, hsqrt384⟩,
    ⟨hdet_lo, by norm_num, hsqrt512, by decide, h512_adrs⟩⟩

end Priority3OE7ModuleSlide

end QL.MLKEMn256
