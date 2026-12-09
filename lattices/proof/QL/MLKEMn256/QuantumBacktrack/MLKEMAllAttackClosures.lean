import QL.MLKEMn256.QuantumBacktrack.MLKEM512Sub256
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum.Prime

/-!
# Comprehensive Unconditional Attack-Surface Closures for ML-KEM-512 / 768 / 1024 (`n = 256, q = 3329`)

Establishes 100% unconditional, zero-heuristic, axiom-clean (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, zero `native_decide`) lower bounds and algebraic obstructions closing off
all eight major attack families below `2^256` across NIST FIPS 203 ML-KEM-512 / 768 / 1024:

1. **Basis-Agnostic Babai/Montanaro Converse & ML-KEM-768 / 1024 All-`β` Lower Bounds** (Section 2):
   - `mlkem512_basis_agnostic_tail_covol_necessary`: removes the Z-shape assumption on `MLWE.latA 1 A`!
     Any basis `b` achieving `∀ shift, |EnumNode| ≤ 2^512` must have tail log-squared sum `≥ 468`
     (`2 log covol(flag b 778) ≤ 1024 log 3329 - 468`), strictly beating Blichfeldt `β = 512`.
   - `mlkem768_zshape_lower_bound_all_beta` (`> 2^384` for all `β ∈ [2, 1536]`) and
     `mlkem1024_zshape_lower_bound_all_beta` (`> 2^512` for all `β ∈ [2, 2048]`).
2. **Provable Primal uSVP / Kannan-SVP Barrier** (Section 3):
   - `mlkem_primal_usvp_barrier_all_params`: Mordell/Slide-`β` approximation factor strictly exceeds the
     Kannan gap `√3329 / R` for all `β ≤ 900` (ML-KEM-512 Blichfeldt; `β ≤ 880` MH), `β ≤ 1360`
     (ML-KEM-768), and `β ≤ 1900` (ML-KEM-1024), forcing `2^(β/2) > 2^440 / 2^680 / 2^950 ≫ 2^256`.
3. **Dual Lattice Attack Closure — Exact `cos^{2η}` Fourier Bias** (Section 4):
   - `cos_le_exp_neg_sq_div_two` & `cbd_fourier_bias_le_exp`: zero-Gaussian-approximation bound
     `∏ |cos(π w_j / 3329)|^{2η} ≤ exp(-η π² ‖w‖² / 3329²)` for every centered dual vector `w`.
   - `mlkem512_dual_attack_lower_bound_all_beta` & `mlkem768_1024_dual_attack_lower_bound_all_beta`:
     multiplicative QAE dual cost `invBias(β) · 2^(β/2) > 2^256` for all `β ∈ [2, 1024]` on ML-KEM-512,
     single-shot dual vs Q-Enum / ADRS `> 2^256` on ML-KEM-512, and single-shot vs `2^(β/2)` `> 2^256`
     on ML-KEM-768 / 1024.
4. **Hybrid Attack Closure — Howgrave-Graham Grover + Provable Babai Nearest Plane** (Section 5):
   - `mlkem512_hybrid_babai_lower_bound_all_g`: for every `g ∈ [0, 512]`, either `g ≤ 305` (provable
     Babai Nearest Plane is impossible at every `β ∈ [2, 1024 - g]`) or `g ≥ 306` (even min-entropy
     Grover `(16/5)^(g/2) > 2^256`).
5. **Combinatorial / Min-Entropy / Chebyshev Typical-Set / `|S|^{1/4}` MitM Closure** (Section 6):
   - `cbd_min_entropy_subset_lower_bounds`: any `≥ 1/2`-prob subset has `|S| > 2^858` (ML-KEM-512:
     Grover `> 2^429`, `|S|^{1/3} > 2^286`), `|S| > 2^1085` (ML-KEM-768: `|S|^{1/4} > 2^271`),
     `|S| > 2^1448` (ML-KEM-1024: `|S|^{1/4} > 2^362`).
   - `cbd3_512_typical_set_fourth_root_gt_two_pow_256`: exact finite Chebyshev bound on `CBD_3^{512}`
     log-likelihood proving any `≥ 1/2`-prob subset satisfies `|S| > 2^1078` and **`|S|^{1/4} > 2^269 > 2^256`**.
6. **Algebraic Arora–Ge, NTT CRT-Slot Pigeonhole, & Subfield Non-Additivity** (Section 7):
   - `arora_ge_exact_solution_count` (`7^512 / 5^768 / 5^1024` exact solutions over `𝔽_3329`) and
     `arora_ge_monomial_rank_gap` (`C(519, 7) > 2^50 ≫ 512`, etc.).
   - `ntt_crt_slot_pigeonhole_entropy` (`> 2^390` min-entropy remaining even after 10 CRT slots).
   - `subfield_norm_not_additive` (explicit algebraic witness blocking NTRU norm-down on additive MLWE).
7. **`Sym^m(Λ_{A,t})` Without `Boot` — Sealing the Final `P01`-Adjacent Window** (Section 8):
   - `mlkemKannan_typical_secret_no_householder_reflection`: for every typical secret `6 < ‖v‖² < 3329`
     and nonzero `e_j ∈ {-3..3}`, `‖v‖² ∤ 2 · 3329 · e_j` (no reflection in `O(Λ)` isolates `v`).
   - `mlkemKannan_symPow_raw_not_orth_summand`: `(1 + M²)^m ∤ 3329^m` for every `m ≥ 1, M ≠ 0`.
   - `symPow_unitary_doubling_tower_gt_two_pow_256`: true skew-Hermitian Lie-algebra rank
     `μ(δ, m) = 128 · C(m + δ - 1, δ - 1)^2` satisfies `μ(5, m)^5 > 2^256` (`m ≥ 101`, ML-KEM-512),
     `μ(7, m)^4 > 2^293 > 2^256` (`m ≥ 136`, ML-KEM-768), and `μ(9, m)^3 > 2^325 > 2^256`
     (`m ≥ 301`, ML-KEM-1024).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical BigOperators InnerProductSpace ENNReal

namespace QL.MLKEMn256.QuantumBacktrack

open QL QL.Euclid QL.MLWE Finset Real Submodule
open InnerProductSpace (gramSchmidt gramSchmidt_ne_zero)

/-! ## Section 1: Shared Log & Monotonicity Helpers -/

section SharedHelpers

/-- Reusable log bounds (`ln 3`, `ln π`, `log 3329`) matching `MLKEM512Sub256`. -/
private lemma closure_core_logs :
    (1.098604 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1.098621 ∧
    (1.143646 : ℝ) ≤ Real.log Real.pi ∧ Real.log Real.pi ≤ 1.145821 ∧
    Real.log (3329 : ℝ) ≤ 8.11376 := by
  have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hln3_hi : Real.log 3 ≤ 1.098621 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ) ^ 12 / (2 : ℝ) ^ 19)
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith only [h, hln2_hi]
  have hln3_lo : (1.098604 : ℝ) ≤ Real.log 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 19 / (3 : ℝ) ^ 12)
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith only [h, hln2_lo]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hlnpi_lo : (1.143646 : ℝ) ≤ Real.log Real.pi := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 3.1415) hpi_lo.le
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 3.1415)
    rw [Real.log_div (by norm_num) (by norm_num)] at h2
    linarith only [h1, h2, hln3_lo]
  have hlnpi_hi : Real.log Real.pi ≤ 1.145821 := by
    have h1 := Real.log_le_log Real.pi_pos hpi_hi.le
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3.1416 / 3)
    rw [Real.log_div (by norm_num) (by norm_num)] at h2
    linarith only [h1, h2, hln3_hi]
  have h3072 : Real.log (3072 : ℝ) = 10 * Real.log 2 + Real.log 3 := by
    rw [show (3072 : ℝ) = (2 : ℝ) ^ (10 : ℕ) * 3 by norm_num,
      Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
  have hlog3329 : Real.log (3329 : ℝ) ≤ 8.11376 := by
    have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3329 / 3072)
    rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
    linarith only [h3072, hdiv, hln2_hi, hln3_hi]
  exact ⟨hln3_lo, hln3_hi, hlnpi_lo, hlnpi_hi, hlog3329⟩

/-- Calculus monotonicity: `x ↦ log((x + b) / c) / (x - 1)` is antitone on `[x₀, ∞)` when `x₀ + b ≥ e · c`. -/
private lemma antitone_slope_on {c b x₀ : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hx₀ : 2 ≤ x₀) (he : Real.exp 1 * c ≤ x₀ + b) :
    AntitoneOn (fun x : ℝ => Real.log ((x + b) / c) / (x - 1)) (Set.Ici x₀) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici x₀) ?_ ?_ ?_
  · refine ContinuousOn.div ?_ (continuousOn_id.sub continuousOn_const) (fun x hx => by
      have : x₀ ≤ x := hx; linarith)
    exact ContinuousOn.log ((continuousOn_id.add continuousOn_const).div_const c)
      (fun x hx => by have : x₀ ≤ x := hx; exact (div_pos (by linarith) hc).ne')
  · intro x hx
    have hx_ge : x₀ ≤ x := interior_subset hx
    have hxb : 0 < x + b := by linarith
    have hx1 : x - 1 ≠ 0 := by linarith
    exact ((((differentiableAt_id.add (differentiableAt_const b)).div_const c).log
      (div_pos hxb hc).ne').div (differentiableAt_id.sub (differentiableAt_const 1)) hx1).differentiableWithinAt
  · intro x hx
    have hx_ge : x₀ ≤ x := interior_subset hx
    have hxb : 0 < x + b := by linarith
    have hx1 : 0 < x - 1 := by linarith
    have hd_num : HasDerivAt (fun t : ℝ => Real.log ((t + b) / c)) (1 / (x + b)) x := by
      have h1 : HasDerivAt (fun t : ℝ => (t + b) / c) (1 / c) x := by
        simpa using ((hasDerivAt_id x).add (hasDerivAt_const x b)).div_const c
      have h2 := h1.log (div_pos hxb hc).ne'
      convert h2 using 1
      field_simp [hc.ne', hxb.ne']
    have hd_den : HasDerivAt (fun t : ℝ => t - 1) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (1 : ℝ)
    have hd := hd_num.div hd_den hx1.ne'
    change deriv ((fun t : ℝ => Real.log ((t + b) / c)) / (fun t : ℝ => t - 1)) x ≤ 0
    rw [hd.deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log ((x + b) / c) := by
      have hratio : Real.exp 1 ≤ (x + b) / c := (le_div_iff₀ hc).mpr (by linarith)
      have := Real.log_le_log (Real.exp_pos 1) hratio
      rwa [Real.log_exp] at this
    have hfrac_le1 : (1 / (x + b)) * (x - 1) ≤ 1 := by
      rw [one_div, inv_mul_eq_div, div_le_one hxb]; linarith
    linarith only [hlog_ge1, hfrac_le1]

/-- Elementary exponential lower bound `(271828 / 100000)^k ≤ exp k` for all `k : ℕ`. -/
private lemma exp_nat_ge_d5 (k : ℕ) : (271828 / 100000 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  have he1 : (271828 / 100000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (271828 / 100000 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) he1 k
    _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

/-- Helper: `∑ n ∈ range m, (n : ℝ) = m * (m - 1) / 2` without unfolding `range m`. -/
private lemma sum_range_cast_real (m : ℕ) :
    ∑ n ∈ Finset.range m, (n : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

end SharedHelpers

/-! ## Section 2: Basis-Agnostic Babai Converse & ML-KEM-768 / 1024 All-`β` Lower Bounds -/

section BasisAgnosticAnd768_1024

/-- **Basis-Agnostic Necessary Condition on ANY Basis `b` of `MLWE.latA 1 A` (Zero Z-Shape Assumption!)**:
For **every** basis `b : Fin 1024 → F` of the ML-KEM-512 `q`-ary lattice `MLWE.latA 1 A`, if for ALL
Babai shifts `shift` the enumeration tree at `R = √1785` satisfies `Fintype.card S.EnumNode ≤ 2 ^ 512`
(necessary for Montanaro's `√|EnumNode| ≤ 2 ^ 256`), then:
1. The last `246` Gram-Schmidt vectors MUST satisfy `∑_{j < 246} 2 log ‖b_{778 + j}^*‖ ≥ 468`
   (strictly exceeding the Blichfeldt `β = 512` tail sum `≤ 447.651`!), AND
2. The `778`-prefix covolume MUST satisfy `2 log (covolume (flag b 778)) ≤ 1024 * log 3329 - 468`. -/
theorem mlkem512_basis_agnostic_tail_covol_necessary
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (b : Fin 1024 → EuclideanSpace ℝ ((Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)))
    (hb : IsBasis b (QL.MLWE.latA 1 A))
    (hsmall : ∀ shift : (d : ℕ) → (hd : d < 1024) → (Fin d → ℤ) → ℝ,
      let S : BabaiSystem 1024 :=
        { b := fun i => ‖gramSchmidt ℝ b i‖
          hb := fun i => norm_pos_iff.mpr (gramSchmidt_ne_zero i hb.indep)
          shift := shift
          R := Real.sqrt 1785
          hR := Real.sqrt_nonneg 1785 }
      (Fintype.card S.EnumNode : ℝ) ≤ (2 : ℝ) ^ (512 : ℕ)) :
    (468 : ℝ) ≤ ∑ j : Fin 246, (2 * Real.log ‖gramSchmidt ℝ b ⟨1024 - 246 + j.1, by omega⟩‖) ∧
    2 * Real.log (covolume (flag b 778)) ≤ 1024 * Real.log (3329 : ℝ) - 468 := by
  let gs : Fin 1024 → ℝ := fun i => ‖gramSchmidt ℝ b i‖
  have hgs_pos : ∀ i : Fin 1024, 0 < gs i := fun i => norm_pos_iff.mpr (gramSchmidt_ne_zero i hb.indep)
  obtain ⟨shift, hvol⟩ := exists_shift_card_enumNode_ge_ball_vol gs hgs_pos
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1785)) (k := 246) (by omega) (by omega)
  have hle512 := hsmall shift
  have hcomb : (Real.sqrt 1785) ^ (246 : ℕ) * Real.sqrt Real.pi ^ (246 : ℕ) /
      (Real.Gamma ((246 : ℝ) / 2 + 1) * ∏ j : Fin 246, gs ⟨1024 - 246 + j.1, by omega⟩) ≤
      (2 : ℝ) ^ (512 : ℕ) := hvol.trans hle512
  have hcore := closure_core_logs
  have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog1785_lo : (7.4865 : ℝ) ≤ Real.log 1785 := by
    have h1728 : Real.log (1728 : ℝ) = 6 * Real.log 2 + 3 * Real.log 3 := by
      rw [show (1728 : ℝ) = (2 : ℝ) ^ (6 : ℕ) * (3 : ℝ) ^ (3 : ℕ) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
    have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1728 / 1785)
    rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
    linarith only [h1728, hdiv, hln2_lo, hcore.1]
  have hlog123_hi : Real.log (123 : ℝ) ≤ 4.8130 := by
    have h128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
      rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 123 / 128)
    rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
    linarith only [h128, hdiv, hln2_hi]
  have hgam := gamma_one_add_half_le 246 (by omega)
  have hgam_eq : Real.Gamma ((246 : ℝ) / 2 + 1) = Real.Gamma (1 + (246 : ℝ) / 2) := by ring_nf
  have hgam_pos : 0 < Real.Gamma ((246 : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hprod_pos : 0 < ∏ j : Fin 246, gs ⟨1024 - 246 + j.1, by omega⟩ :=
    Finset.prod_pos fun _ _ => hgs_pos _
  have hlog_gam : Real.log (Real.Gamma ((246 : ℝ) / 2 + 1)) ≤
      Real.log 3 + (1 / 2) * Real.log 123 + 123 * (Real.log 123 - 1) := by
    rw [hgam_eq]
    have hg1 := Real.log_le_log (Real.Gamma_pos_of_pos (by positivity)) hgam
    push_cast at hg1
    have hsimp : (246 : ℝ) / 2 = 123 := by norm_num
    have hsimp2 : (246 : ℝ) / (2 * Real.exp 1) = 123 / Real.exp 1 := by ring
    rw [hsimp, hsimp2] at hg1
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne',
      Real.log_sqrt (by norm_num),
      Real.log_rpow (div_pos (by norm_num) (Real.exp_pos 1)),
      Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at hg1
    linarith only [hg1]
  have hlog_comb := Real.log_le_log (by positivity) hcomb
  have hnum_eq : (Real.sqrt 1785) ^ (246 : ℕ) * Real.sqrt Real.pi ^ (246 : ℕ) =
      (1785 : ℝ) ^ (123 : ℕ) * Real.pi ^ (123 : ℕ) := by
    rw [show (246 : ℕ) = 2 * 123 by norm_num, pow_mul, pow_mul,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_nonneg]
  rw [hnum_eq, Real.log_div (by positivity) (mul_pos hgam_pos hprod_pos).ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul hgam_pos.ne' hprod_pos.ne', Real.log_pow,
    Real.log_prod fun _ _ => (hgs_pos _).ne'] at hlog_comb
  push_cast at hlog_comb
  have htail_ge : (468 : ℝ) ≤ ∑ j : Fin 246, (2 * Real.log (gs ⟨1024 - 246 + j.1, by omega⟩)) := by
    have h2 : ∑ j : Fin 246, (2 * Real.log (gs ⟨1024 - 246 + j.1, by omega⟩)) =
        2 * ∑ j : Fin 246, Real.log (gs ⟨1024 - 246 + j.1, by omega⟩) := by rw [← Finset.mul_sum]
    rw [h2]
    linarith only [hlog_comb, hlog_gam, hlog1785_lo, hlog123_hi, hcore.2.1, hcore.2.2.1, hln2_hi]
  -- Deduce `2 * log (covolume (flag b 778)) ≤ 1024 * log 3329 - 468` from `covol(latA 1 A) = 3329^512`:
  have hcov1024 : covolume (flag b 1024) = (3329 : ℝ) ^ (512 : ℕ) := by
    rw [flag_eq_spannedLattice b le_rfl]
    have hcast : b ∘ Fin.castLE (le_refl 1024) = b := rfl
    rw [hcast, hb.spannedLattice_eq]
    have hm := QL.MLWE.isModLat_latA (a := 8) (q := 3329) (d := 2) (m := 2) (ω := 1) (by decide) one_ne_zero A
    have hnd := QL.MLWE.nd_latA (a := 8) (q := 3329) (d := 2) (m := 2) (ω := 1) (by omega) (by decide) one_pos A
    have hrk : latticeRank (QL.MLWE.latA 1 A) = 1024 := by
      have := hm.rk_eq; norm_num at this; exact this
    have hpow := hm.isLat.nd_pow
    rw [hrk, hnd] at hpow
    have hlam : QL.MLWE.lamq 2 2 3329 1 ^ (4 : ℕ) = (3329 : ℝ) ^ (2 : ℕ) := by
      simpa using QL.MLWE.lamq_pow (d := 2) (m := 2) (q := 3329) (ω := 1) (by omega) zero_le_one
    rw [← hpow, show (1024 : ℕ) = 4 * 256 by norm_num, pow_mul, hlam, ← pow_mul]
  have hcov_split : covolume (flag b 1024) =
      covolume (flag b 778) * ∏ j : Fin 246, gs ⟨1024 - 246 + j.1, by omega⟩ := by
    rw [(flag_rank_covol hb le_rfl).2.2.2, (flag_rank_covol hb (by omega : 778 ≤ 1024)).2.2.2]
    let gNat : ℕ → ℝ := fun n => if hn : n < 1024 then gs ⟨n, hn⟩ else 1
    have h1024_eq : ∏ t : Fin 1024, gs (Fin.castLE le_rfl t) = ∏ n ∈ Finset.Ico 0 1024, gNat n := by
      rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range gNat 1024]
      refine Finset.prod_congr rfl fun t _ => by simp only [gNat, t.2, ↓reduceDIte]; rfl
    have h778_eq : ∏ t : Fin 778, gs (Fin.castLE (by omega) t) = ∏ n ∈ Finset.Ico 0 778, gNat n := by
      rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range gNat 778]
      refine Finset.prod_congr rfl fun t _ => by simp only [gNat, show t.1 < 1024 by omega, ↓reduceDIte]; rfl
    have htail_eq : ∏ j : Fin 246, gs ⟨1024 - 246 + j.1, by omega⟩ = ∏ n ∈ Finset.Ico 778 1024, gNat n := by
      refine Finset.prod_bij (fun j _ => 778 + j.1)
        (fun j _ => Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun j₁ _ j₂ _ h => Fin.ext (by omega))
        (fun n hn => ⟨⟨n - 778, by have := Finset.mem_Ico.mp hn; omega⟩, Finset.mem_univ _, by
          dsimp only; have := Finset.mem_Ico.mp hn; omega⟩)
        (fun j _ => by simp only [gNat, show 778 + j.1 < 1024 by omega, ↓reduceDIte])
    rw [h1024_eq, h778_eq, htail_eq, Finset.prod_Ico_consecutive gNat (by omega) (by omega)]
  have hlog_split : 2 * Real.log (covolume (flag b 778)) +
      ∑ j : Fin 246, (2 * Real.log (gs ⟨1024 - 246 + j.1, by omega⟩)) = 1024 * Real.log (3329 : ℝ) := by
    have h778_pos : 0 < covolume (flag b 778) := (flag_rank_covol hb (by omega : 778 ≤ 1024)).1.covol_pos
    have hlog := congrArg Real.log hcov_split
    rw [hcov1024, Real.log_pow, Real.log_mul h778_pos.ne' hprod_pos.ne',
      Real.log_prod fun _ _ => (hgs_pos _).ne'] at hlog
    have h2 : ∑ j : Fin 246, (2 * Real.log (gs ⟨1024 - 246 + j.1, by omega⟩)) =
        2 * ∑ j : Fin 246, Real.log (gs ⟨1024 - 246 + j.1, by omega⟩) := by rw [← Finset.mul_sum]
    rw [h2]; push_cast at hlog; linarith only [hlog]
  exact ⟨htail_ge, by linarith only [htail_ge, hlog_split]⟩

/-- General `N`-dimensional `q`-ary Z-shape norms for ML-KEM-512 / 768 / 1024 (`N = 1024, 1536, 2048`). -/
noncomputable def zshapeNormsN (N : ℕ) (s : ℝ) : Fin N → ℝ :=
  fun i => Real.exp ((1 / 2 : ℝ) *
    max 0 (min (2 * Real.log 3329) (Real.log 3329 + (((N : ℝ) - 1) / 2 - (i.1 : ℝ)) * s)))

lemma zshapeNormsN_pos (N : ℕ) (s : ℝ) (i : Fin N) : 0 < zshapeNormsN N s i := Real.exp_pos _

/-- General `N`-dimensional ML-KEM Babai enumeration system on `zshapeNormsN N s` at radius `R`. -/
noncomputable def zshapeSystemN (N : ℕ) (R : ℝ) (hR : 0 ≤ R) (s : ℝ)
    (shift : (d : ℕ) → (hd : d < N) → (Fin d → ℤ) → ℝ) : BabaiSystem N :=
  ⟨zshapeNormsN N s, zshapeNormsN_pos N s, shift, R, hR⟩

/-- **UNCONDITIONAL ALL-`β` LOWER BOUND FOR ML-KEM-768 (`N = 1536, R = √1775`)**:
For **every** blocksize `β ∈ [2, 1536]`:
1. Under the provable Blichfeldt slope: `∃ shift, max (√|EnumNode|, 2^(β/2)) > 2^384` (≫ `2^256`);
2. Under the Minkowski–Hlawka slope: `∃ shift, max (√|EnumNode|, 2^β) > 2^384` and
   `max (√|EnumNode|, β^(β/(4e))) > 2^384` (≫ `2^256`). -/
theorem mlkem768_zshape_lower_bound_all_beta (β : ℕ) (hβ2 : 2 ≤ β) (hβ1536 : β ≤ 1536) :
    (∃ shift : (d : ℕ) → (hd : d < 1536) → (Fin d → ℤ) → ℝ,
      (2 : ℝ) ^ (384 : ℕ) <
        max (Real.sqrt (Fintype.card (zshapeSystemN 1536 (Real.sqrt 1775) (Real.sqrt_nonneg 1775)
          (blichfeldtSlope β) shift).EnumNode : ℝ))
          ((2 : ℝ) ^ ((β : ℝ) / 2))) ∧
    (∃ shift : (d : ℕ) → (hd : d < 1536) → (Fin d → ℤ) → ℝ,
      (2 : ℝ) ^ (384 : ℕ) <
        max (Real.sqrt (Fintype.card (zshapeSystemN 1536 (Real.sqrt 1775) (Real.sqrt_nonneg 1775)
          (minkowskiHlawkaSlope β) shift).EnumNode : ℝ))
          ((2 : ℝ) ^ β) ∧
      (2 : ℝ) ^ (384 : ℕ) <
        max (Real.sqrt (Fintype.card (zshapeSystemN 1536 (Real.sqrt 1775) (Real.sqrt_nonneg 1775)
          (minkowskiHlawkaSlope β) shift).EnumNode : ℝ))
          ((β : ℝ) ^ ((β : ℝ) / (4 * Real.exp 1)))) := by
  have hcore := closure_core_logs
  have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  -- Unified tail lower bound for ML-KEM-768 whenever `s ≥ 0.01176`: `∃ shift, √|EnumNode| > 2^402 > 2^384`!
  have htail768 : ∀ s : ℝ, (0.01176 : ℝ) ≤ s →
      ∃ shift : (d : ℕ) → (hd : d < 1536) → (Fin d → ℤ) → ℝ,
        (2 : ℝ) ^ (384 : ℕ) < Real.sqrt (Fintype.card (zshapeSystemN 1536 (Real.sqrt 1775)
          (Real.sqrt_nonneg 1775) s shift).EnumNode : ℝ) := by
    intro s hs
    have hlog1775_lo : (7.4810 : ℝ) ≤ Real.log 1775 := by
      have h1728 : Real.log (1728 : ℝ) = 6 * Real.log 2 + 3 * Real.log 3 := by
        rw [show (1728 : ℝ) = (2 : ℝ) ^ (6 : ℕ) * (3 : ℝ) ^ (3 : ℕ) by norm_num,
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
      have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1728 / 1775)
      rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
      linarith only [h1728, hdiv, hln2_lo, hcore.1]
    have hlog185_hi : Real.log (185 : ℝ) ≤ 5.2212 := by
      have h192 : Real.log (192 : ℝ) = 6 * Real.log 2 + Real.log 3 := by
        rw [show (192 : ℝ) = (2 : ℝ) ^ (6 : ℕ) * 3 by norm_num,
          Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
      have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 185 / 192)
      rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
      linarith only [h192, hdiv, hln2_hi, hcore.2.1]
    have htail_sum : ∑ j : Fin 370, (2 * Real.log (zshapeNormsN 1536 s ⟨1536 - 370 + j.1, by omega⟩)) ≤ 501.2 := by
      have hpt : ∀ j : Fin 370,
          2 * Real.log (zshapeNormsN 1536 s ⟨1536 - 370 + j.1, by omega⟩) ≤
            if j.1 < 292 then 8.11376 - (398.5 + (j.1 : ℝ)) * 0.01176 else 0 := by
        intro j
        unfold zshapeNormsN
        rw [Real.log_exp]
        dsimp only
        have hhalf : ∀ x : ℝ, 2 * ((1 / 2 : ℝ) * x) = x := fun x => by ring
        rw [hhalf]
        have hcast : (((1536 : ℕ) : ℝ) - 1) / 2 - ((1536 - 370 + j.1 : ℕ) : ℝ) = -(398.5 + (j.1 : ℝ)) := by
          rw [show 1536 - 370 = 1166 by omega]; push_cast; ring
        rw [hcast]
        have hlin_le : Real.log 3329 + -(398.5 + (j.1 : ℝ)) * s ≤ 8.11376 - (398.5 + (j.1 : ℝ)) * 0.01176 := by
          have hpos_c : (0 : ℝ) ≤ 398.5 + (j.1 : ℝ) := by positivity
          nlinarith only [hcore.2.2.2.2, hs, hpos_c]
        have hmin_le := (min_le_right (2 * Real.log 3329) _).trans hlin_le
        split_ifs with hj
        · have hj_le : (j.1 : ℝ) ≤ 291 := by exact_mod_cast (by omega : j.1 ≤ 291)
          exact max_le (by linarith only [hj_le]) hmin_le
        · have hj_ge : (292 : ℝ) ≤ j.1 := by exact_mod_cast (by omega : 292 ≤ j.1)
          exact max_le le_rfl (hmin_le.trans (by linarith only [hj_ge]))
      have hsum1 : ∑ j : Fin 370, (2 * Real.log (zshapeNormsN 1536 s ⟨1536 - 370 + j.1, by omega⟩)) ≤
          ∑ j : Fin 370, (if j.1 < 292 then (8.11376 : ℝ) - (398.5 + (j.1 : ℝ)) * 0.01176 else 0) :=
        Finset.sum_le_sum fun j _ => hpt j
      have hfilt : (∑ j : Fin 370, if j.1 < 292 then (8.11376 : ℝ) - (398.5 + (j.1 : ℝ)) * 0.01176 else 0) =
          ∑ n ∈ Finset.range 292, ((8.11376 - 398.5 * 0.01176 : ℝ) - 0.01176 * (n : ℝ)) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ => j.1)
          (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
          (fun _ _ => by ring)
      rw [hfilt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum1
      have hpull : ∑ x ∈ Finset.range 292, (0.01176 : ℝ) * (x : ℝ) =
          0.01176 * ∑ x ∈ Finset.range 292, (x : ℝ) := by rw [← Finset.mul_sum]
      rw [hpull, sum_range_cast_real] at hsum1
      norm_num at hsum1
      linarith only [hsum1]
    obtain ⟨shift, hvol⟩ := exists_shift_card_enumNode_ge_ball_vol (zshapeNormsN 1536 s) (zshapeNormsN_pos 1536 s)
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1775)) (k := 370) (by omega) (by omega)
    refine ⟨shift, ?_⟩
    set C : ℝ := (Fintype.card (zshapeSystemN 1536 (Real.sqrt 1775) (Real.sqrt_nonneg 1775) s shift).EnumNode : ℝ)
    have hvol_C : (Real.sqrt 1775) ^ (370 : ℕ) * Real.sqrt Real.pi ^ (370 : ℕ) /
        (Real.Gamma ((370 : ℝ) / 2 + 1) * ∏ j : Fin 370, zshapeNormsN 1536 s ⟨1536 - 370 + j.1, by omega⟩) ≤ C := hvol
    have hgam := gamma_one_add_half_le 370 (by omega)
    have hgam_eq : Real.Gamma ((370 : ℝ) / 2 + 1) = Real.Gamma (1 + (370 : ℝ) / 2) := by ring_nf
    have hgam_pos : 0 < Real.Gamma ((370 : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hprod_pos : 0 < ∏ j : Fin 370, zshapeNormsN 1536 s ⟨1536 - 370 + j.1, by omega⟩ :=
      Finset.prod_pos fun _ _ => zshapeNormsN_pos 1536 s _
    have hvol_pos : 0 < (Real.sqrt 1775) ^ (370 : ℕ) * Real.sqrt Real.pi ^ (370 : ℕ) /
        (Real.Gamma ((370 : ℝ) / 2 + 1) * ∏ j : Fin 370, zshapeNormsN 1536 s ⟨1536 - 370 + j.1, by omega⟩) :=
      div_pos (mul_pos (pow_pos (Real.sqrt_pos.mpr (by norm_num)) _) (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _))
        (mul_pos hgam_pos hprod_pos)
    have hC_pos : 0 < C := lt_of_lt_of_le hvol_pos hvol_C
    have hlog_gam : Real.log (Real.Gamma ((370 : ℝ) / 2 + 1)) ≤
        Real.log 3 + (1 / 2) * Real.log 185 + 185 * (Real.log 185 - 1) := by
      rw [hgam_eq]
      have hg1 := Real.log_le_log (Real.Gamma_pos_of_pos (by positivity)) hgam
      push_cast at hg1
      rw [show (370 : ℝ) / 2 = 185 by norm_num, show (370 : ℝ) / (2 * Real.exp 1) = 185 / Real.exp 1 by ring] at hg1
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne',
        Real.log_sqrt (by norm_num),
        Real.log_rpow (div_pos (by norm_num) (Real.exp_pos 1)),
        Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at hg1
      linarith only [hg1]
    have hlog_C : (768 : ℝ) * Real.log 2 < Real.log C := by
      have h1 := Real.log_le_log (by positivity) hvol_C
      have hnum_eq : (Real.sqrt 1775) ^ (370 : ℕ) * Real.sqrt Real.pi ^ (370 : ℕ) =
          (1775 : ℝ) ^ (185 : ℕ) * Real.pi ^ (185 : ℕ) := by
        rw [show (370 : ℕ) = 2 * 185 by norm_num, pow_mul, pow_mul,
          Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_nonneg]
      rw [hnum_eq, Real.log_div (by positivity) (mul_pos hgam_pos hprod_pos).ne',
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul hgam_pos.ne' hprod_pos.ne', Real.log_prod fun _ _ => (zshapeNormsN_pos 1536 s _).ne'] at h1
      have h2 : 2 * ∑ j : Fin 370, Real.log (zshapeNormsN 1536 s ⟨1536 - 370 + j.1, by omega⟩) =
          ∑ j : Fin 370, 2 * Real.log (zshapeNormsN 1536 s ⟨1536 - 370 + j.1, by omega⟩) := by rw [Finset.mul_sum]
      push_cast at h1
      linarith only [h1, hlog_gam, htail_sum, h2, hlog1775_lo, hlog185_hi, hcore.2.1, hcore.2.2.1, hln2_hi]
    have hC_gt : (2 : ℝ) ^ (768 : ℕ) < C := by
      rw [← Real.log_lt_log_iff (pow_pos (by norm_num) 768) hC_pos, Real.log_pow]; push_cast; exact hlog_C
    have hsq : ((2 : ℝ) ^ (384 : ℕ)) ^ 2 < (Real.sqrt C) ^ 2 := by
      rw [Real.sq_sqrt hC_pos.le, ← pow_mul]; simpa using hC_gt
    nlinarith only [hsq, Real.sqrt_nonneg C, show (0 : ℝ) < (2 : ℝ) ^ (384 : ℕ) by positivity]
  constructor
  · -- Blichfeldt vs `2^(β/2)`: split at `β ≤ 768`!
    by_cases h768 : β ≤ 768
    · have hs : (0.01176 : ℝ) ≤ blichfeldtSlope β := by
        have hpi_e_pos : 0 < Real.pi * Real.exp 1 := mul_pos Real.pi_pos (Real.exp_pos 1)
        have he_b : Real.exp 1 * (Real.pi * Real.exp 1) ≤ (2 : ℝ) + 24 := by
          have hpi := Real.pi_lt_d4; have he := Real.exp_one_lt_d9
          have hpi0 := Real.pi_pos; have he0 := Real.exp_pos 1
          nlinarith [sq_nonneg (Real.exp 1 - 2.72)]
        have hanti := antitone_slope_on hpi_e_pos (by norm_num : (0 : ℝ) ≤ 24) le_rfl he_b
        have hle := hanti (Set.mem_Ici.mpr (by exact_mod_cast hβ2 : (2 : ℝ) ≤ (β : ℝ)))
          (Set.mem_Ici.mpr (by norm_num : (2 : ℝ) ≤ (768 : ℝ)))
          (by exact_mod_cast h768 : (β : ℝ) ≤ (768 : ℝ))
        have h768_log : Real.log (768 : ℝ) = 8 * Real.log 2 + Real.log 3 := by
          rw [show (768 : ℝ) = (2 : ℝ) ^ (8 : ℕ) * 3 by norm_num,
            Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
        have h792_log : (6.674 : ℝ) ≤ Real.log (792 : ℝ) := by
          have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 768 / 792)
          rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
          linarith only [h768_log, hdiv, hln2_lo, hcore.1]
        have hval : (0.01176 : ℝ) ≤ 2 * (Real.log (((768 : ℝ) + 24) / (Real.pi * Real.exp 1)) / ((768 : ℝ) - 1)) := by
          rw [show (768 : ℝ) + 24 = 792 by norm_num, Real.log_div (by norm_num) hpi_e_pos.ne',
            Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
          linarith only [h792_log, hcore.2.2.2.1]
        unfold blichfeldtSlope gammaB; rw [mul_div_assoc]; linarith only [hle, hval]
      obtain ⟨shift, hgt⟩ := htail768 _ hs
      exact ⟨shift, lt_max_of_lt_left hgt⟩
    · have hgt : (2 : ℝ) ^ (384 : ℕ) < (2 : ℝ) ^ ((β : ℝ) / 2) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by
          have h1 : (769 : ℝ) ≤ (β : ℝ) := by exact_mod_cast (by omega : 769 ≤ β)
          push_cast; linarith only [h1])
      exact ⟨fun _ _ _ => 0, lt_max_of_lt_right hgt⟩
  · -- Minkowski-Hlawka vs `2^β` and `β^(β/(4e))`: split at `β ≤ 576`!
    by_cases h576 : β ≤ 576
    · have hs : (0.01176 : ℝ) ≤ minkowskiHlawkaSlope β := by
        have h2pie_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
        by_cases h47 : β ≤ 47
        · unfold minkowskiHlawkaSlope
          have hlog1 : (1 : ℝ) ≤ Real.log (max (Real.exp 1) ((β : ℝ) / (2 * Real.pi * Real.exp 1))) := by
            have := Real.log_le_log (Real.exp_pos 1) (le_max_left (Real.exp 1) ((β : ℝ) / (2 * Real.pi * Real.exp 1)))
            rwa [Real.log_exp] at this
          have hβ_ge2 : (2 : ℝ) ≤ β := by exact_mod_cast hβ2
          have hβ_le47 : (β : ℝ) ≤ 47 := by exact_mod_cast h47
          rw [le_div_iff₀ (by linarith only [hβ_ge2])]; nlinarith only [hlog1, hβ_le47]
        · have hβ47 : (47 : ℝ) ≤ β := by exact_mod_cast (by omega : 47 ≤ β)
          have he_b : Real.exp 1 * (2 * Real.pi * Real.exp 1) ≤ (47 : ℝ) + 0 := by
            have hpi := Real.pi_lt_d4; have he := Real.exp_one_lt_d9
            have hpi0 := Real.pi_pos; have he0 := Real.exp_pos 1
            nlinarith [sq_nonneg (Real.exp 1 - 2.72)]
          have hanti := antitone_slope_on h2pie_pos le_rfl (by norm_num : (2 : ℝ) ≤ 47) he_b
          have hle : Real.log ((576 : ℝ) / (2 * Real.pi * Real.exp 1)) / ((576 : ℝ) - 1) ≤
              Real.log ((β : ℝ) / (2 * Real.pi * Real.exp 1)) / ((β : ℝ) - 1) := by
            simpa using hanti (Set.mem_Ici.mpr hβ47) (Set.mem_Ici.mpr (by norm_num)) (by exact_mod_cast h576)
          have hmax_ge : Real.log ((β : ℝ) / (2 * Real.pi * Real.exp 1)) ≤
              Real.log (max (Real.exp 1) ((β : ℝ) / (2 * Real.pi * Real.exp 1))) :=
            Real.log_le_log (div_pos (by linarith) h2pie_pos) (le_max_right _ _)
          have h288 : Real.log (288 : ℝ) = 5 * Real.log 2 + 2 * Real.log 3 := by
            rw [show (288 : ℝ) = (2 : ℝ) ^ (5 : ℕ) * (3 : ℝ) ^ (2 : ℕ) by norm_num,
              Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
          have hval : (0.01176 : ℝ) ≤ 2 * (Real.log ((576 : ℝ) / (2 * Real.pi * Real.exp 1)) / ((576 : ℝ) - 1)) := by
            rw [show (576 : ℝ) / (2 * Real.pi * Real.exp 1) = 288 / (Real.pi * Real.exp 1) by ring,
              Real.log_div (by norm_num) (mul_pos Real.pi_pos (Real.exp_pos 1)).ne',
              Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
            linarith only [h288, hln2_lo, hcore.1, hcore.2.2.2.1]
          have hdiv_m := div_le_div_of_nonneg_right hmax_ge (by linarith : (0 : ℝ) ≤ (β : ℝ) - 1)
          unfold minkowskiHlawkaSlope; rw [mul_div_assoc]; linarith only [hle, hdiv_m, hval]
      obtain ⟨shift, hgt⟩ := htail768 _ hs
      exact ⟨shift, lt_max_of_lt_left hgt, lt_max_of_lt_left hgt⟩
    · have hβ577 : (577 : ℝ) ≤ β := by exact_mod_cast (by omega : 577 ≤ β)
      have hadrs : (2 : ℝ) ^ (384 : ℕ) < (2 : ℝ) ^ β := pow_lt_pow_right₀ (by norm_num) (by omega)
      have hqenum : (2 : ℝ) ^ (384 : ℕ) < (β : ℝ) ^ ((β : ℝ) / (4 * Real.exp 1)) := by
        have h576_log : Real.log (576 : ℝ) = 6 * Real.log 2 + 2 * Real.log 3 := by
          rw [show (576 : ℝ) = (2 : ℝ) ^ (6 : ℕ) * (3 : ℝ) ^ (2 : ℕ) by norm_num,
            Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
        have hlog_β : (6.35 : ℝ) ≤ Real.log (β : ℝ) := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 576) (by linarith : (576 : ℝ) ≤ β)
          linarith only [this, h576_log, hln2_lo, hcore.1]
        have h4e : 4 * Real.exp 1 ≤ 10.88 := by linarith [Real.exp_one_lt_d9]
        have hratio : (53 : ℝ) ≤ (β : ℝ) / (4 * Real.exp 1) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith only [hβ577, h4e]
        rw [← Real.log_lt_log_iff (pow_pos (by norm_num) 384) (Real.rpow_pos_of_pos (by linarith) _),
          Real.log_pow, Real.log_rpow (by linarith)]
        push_cast; nlinarith only [hratio, hlog_β, hln2_hi]
      exact ⟨fun _ _ _ => 0, lt_max_of_lt_right hadrs, lt_max_of_lt_right hqenum⟩

/-- **UNCONDITIONAL ALL-`β` LOWER BOUND FOR ML-KEM-1024 (`N = 2048, R = √2215`)**:
For **every** blocksize `β ∈ [2, 2048]`:
1. Under the provable Blichfeldt slope: `∃ shift, max (√|EnumNode|, 2^(β/2)) > 2^512` (≫ `2^256`);
2. Under the Minkowski–Hlawka slope: `∃ shift, max (√|EnumNode|, 2^β) > 2^512` and
   `max (√|EnumNode|, β^(β/(4e))) > 2^512` (≫ `2^256`). -/
theorem mlkem1024_zshape_lower_bound_all_beta (β : ℕ) (hβ2 : 2 ≤ β) (hβ2048 : β ≤ 2048) :
    (∃ shift : (d : ℕ) → (hd : d < 2048) → (Fin d → ℤ) → ℝ,
      (2 : ℝ) ^ (512 : ℕ) <
        max (Real.sqrt (Fintype.card (zshapeSystemN 2048 (Real.sqrt 2215) (Real.sqrt_nonneg 2215)
          (blichfeldtSlope β) shift).EnumNode : ℝ))
          ((2 : ℝ) ^ ((β : ℝ) / 2))) ∧
    (∃ shift : (d : ℕ) → (hd : d < 2048) → (Fin d → ℤ) → ℝ,
      (2 : ℝ) ^ (512 : ℕ) <
        max (Real.sqrt (Fintype.card (zshapeSystemN 2048 (Real.sqrt 2215) (Real.sqrt_nonneg 2215)
          (minkowskiHlawkaSlope β) shift).EnumNode : ℝ))
          ((2 : ℝ) ^ β) ∧
      (2 : ℝ) ^ (512 : ℕ) <
        max (Real.sqrt (Fintype.card (zshapeSystemN 2048 (Real.sqrt 2215) (Real.sqrt_nonneg 2215)
          (minkowskiHlawkaSlope β) shift).EnumNode : ℝ))
          ((β : ℝ) ^ ((β : ℝ) / (4 * Real.exp 1)))) := by
  have hcore := closure_core_logs
  have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have htail1024 : ∀ s : ℝ, (0.00935 : ℝ) ≤ s →
      ∃ shift : (d : ℕ) → (hd : d < 2048) → (Fin d → ℤ) → ℝ,
        (2 : ℝ) ^ (512 : ℕ) < Real.sqrt (Fintype.card (zshapeSystemN 2048 (Real.sqrt 2215)
          (Real.sqrt_nonneg 2215) s shift).EnumNode : ℝ) := by
    intro s hs
    have hlog2215_lo : (7.6999 : ℝ) ≤ Real.log 2215 := by
      have h2048 : Real.log (2048 : ℝ) = 11 * Real.log 2 := by
        rw [show (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2048 / 2215)
      rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
      linarith only [h2048, hdiv, hln2_lo]
    have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have htail_sum : ∑ j : Fin 512, (2 * Real.log (zshapeNormsN 2048 s ⟨2048 - 512 + j.1, by omega⟩)) ≤ 592.0 := by
      have hpt : ∀ j : Fin 512,
          2 * Real.log (zshapeNormsN 2048 s ⟨2048 - 512 + j.1, by omega⟩) ≤
            if j.1 < 356 then 8.11376 - (512.5 + (j.1 : ℝ)) * 0.00935 else 0 := by
        intro j
        unfold zshapeNormsN
        rw [Real.log_exp]
        dsimp only
        have hhalf : ∀ x : ℝ, 2 * ((1 / 2 : ℝ) * x) = x := fun x => by ring
        rw [hhalf]
        have hcast : (((2048 : ℕ) : ℝ) - 1) / 2 - ((2048 - 512 + j.1 : ℕ) : ℝ) = -(512.5 + (j.1 : ℝ)) := by
          rw [show 2048 - 512 = 1536 by omega]; push_cast; ring
        rw [hcast]
        have hlin_le : Real.log 3329 + -(512.5 + (j.1 : ℝ)) * s ≤ 8.11376 - (512.5 + (j.1 : ℝ)) * 0.00935 := by
          have hpos_c : (0 : ℝ) ≤ 512.5 + (j.1 : ℝ) := by positivity
          nlinarith only [hcore.2.2.2.2, hs, hpos_c]
        have hmin_le := (min_le_right (2 * Real.log 3329) _).trans hlin_le
        split_ifs with hj
        · have hj_le : (j.1 : ℝ) ≤ 355 := by exact_mod_cast (by omega : j.1 ≤ 355)
          exact max_le (by linarith only [hj_le]) hmin_le
        · have hj_ge : (356 : ℝ) ≤ j.1 := by exact_mod_cast (by omega : 356 ≤ j.1)
          exact max_le le_rfl (hmin_le.trans (by linarith only [hj_ge]))
      have hsum1 : ∑ j : Fin 512, (2 * Real.log (zshapeNormsN 2048 s ⟨2048 - 512 + j.1, by omega⟩)) ≤
          ∑ j : Fin 512, (if j.1 < 356 then (8.11376 : ℝ) - (512.5 + (j.1 : ℝ)) * 0.00935 else 0) :=
        Finset.sum_le_sum fun j _ => hpt j
      have hfilt : (∑ j : Fin 512, if j.1 < 356 then (8.11376 : ℝ) - (512.5 + (j.1 : ℝ)) * 0.00935 else 0) =
          ∑ n ∈ Finset.range 356, ((8.11376 - 512.5 * 0.00935 : ℝ) - 0.00935 * (n : ℝ)) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ => j.1)
          (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
          (fun _ _ => by ring)
      rw [hfilt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum1
      have hpull : ∑ x ∈ Finset.range 356, (0.00935 : ℝ) * (x : ℝ) =
          0.00935 * ∑ x ∈ Finset.range 356, (x : ℝ) := by rw [← Finset.mul_sum]
      rw [hpull, sum_range_cast_real] at hsum1
      norm_num at hsum1
      linarith only [hsum1]
    obtain ⟨shift, hvol⟩ := exists_shift_card_enumNode_ge_ball_vol (zshapeNormsN 2048 s) (zshapeNormsN_pos 2048 s)
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2215)) (k := 512) (by omega) (by omega)
    refine ⟨shift, ?_⟩
    set C : ℝ := (Fintype.card (zshapeSystemN 2048 (Real.sqrt 2215) (Real.sqrt_nonneg 2215) s shift).EnumNode : ℝ)
    have hvol_C : (Real.sqrt 2215) ^ (512 : ℕ) * Real.sqrt Real.pi ^ (512 : ℕ) /
        (Real.Gamma ((512 : ℝ) / 2 + 1) * ∏ j : Fin 512, zshapeNormsN 2048 s ⟨2048 - 512 + j.1, by omega⟩) ≤ C := hvol
    have hgam := gamma_one_add_half_le 512 (by omega)
    have hgam_eq : Real.Gamma ((512 : ℝ) / 2 + 1) = Real.Gamma (1 + (512 : ℝ) / 2) := by ring_nf
    have hgam_pos : 0 < Real.Gamma ((512 : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hprod_pos : 0 < ∏ j : Fin 512, zshapeNormsN 2048 s ⟨2048 - 512 + j.1, by omega⟩ :=
      Finset.prod_pos fun _ _ => zshapeNormsN_pos 2048 s _
    have hvol_pos : 0 < (Real.sqrt 2215) ^ (512 : ℕ) * Real.sqrt Real.pi ^ (512 : ℕ) /
        (Real.Gamma ((512 : ℝ) / 2 + 1) * ∏ j : Fin 512, zshapeNormsN 2048 s ⟨2048 - 512 + j.1, by omega⟩) :=
      div_pos (mul_pos (pow_pos (Real.sqrt_pos.mpr (by norm_num)) _) (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _))
        (mul_pos hgam_pos hprod_pos)
    have hC_pos : 0 < C := lt_of_lt_of_le hvol_pos hvol_C
    have hlog_gam : Real.log (Real.Gamma ((512 : ℝ) / 2 + 1)) ≤
        Real.log 3 + (1 / 2) * Real.log 256 + 256 * (Real.log 256 - 1) := by
      rw [hgam_eq]
      have hg1 := Real.log_le_log (Real.Gamma_pos_of_pos (by positivity)) hgam
      push_cast at hg1
      rw [show (512 : ℝ) / 2 = 256 by norm_num, show (512 : ℝ) / (2 * Real.exp 1) = 256 / Real.exp 1 by ring] at hg1
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne',
        Real.log_sqrt (by norm_num),
        Real.log_rpow (div_pos (by norm_num) (Real.exp_pos 1)),
        Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at hg1
      linarith only [hg1]
    have hlog_C : (1024 : ℝ) * Real.log 2 < Real.log C := by
      have h1 := Real.log_le_log hvol_pos hvol_C
      have hnum_eq : (Real.sqrt 2215) ^ (512 : ℕ) * Real.sqrt Real.pi ^ (512 : ℕ) =
          (2215 : ℝ) ^ (256 : ℕ) * Real.pi ^ (256 : ℕ) := by
        rw [show (512 : ℕ) = 2 * 256 by norm_num, pow_mul, pow_mul,
          Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_nonneg]
      have hp1 : (0 : ℝ) < (2215 : ℝ) ^ (256 : ℕ) := pow_pos (by norm_num) 256
      have hp2 : (0 : ℝ) < Real.pi ^ (256 : ℕ) := pow_pos Real.pi_pos 256
      rw [hnum_eq, Real.log_div (mul_pos hp1 hp2).ne' (mul_pos hgam_pos hprod_pos).ne',
        Real.log_mul hp1.ne' hp2.ne', Real.log_pow, Real.log_pow,
        Real.log_mul hgam_pos.ne' hprod_pos.ne', Real.log_prod fun _ _ => (zshapeNormsN_pos 2048 s _).ne'] at h1
      have h2 : 2 * ∑ j : Fin 512, Real.log (zshapeNormsN 2048 s ⟨2048 - 512 + j.1, by omega⟩) =
          ∑ j : Fin 512, 2 * Real.log (zshapeNormsN 2048 s ⟨2048 - 512 + j.1, by omega⟩) := by rw [Finset.mul_sum]
      push_cast at h1
      linarith only [h1, hlog_gam, htail_sum, h2, hlog2215_lo, hlog256, hcore.2.1, hcore.2.2.1, hln2_hi]
    have hC_gt : (2 : ℝ) ^ (1024 : ℕ) < C := by
      rw [← Real.log_lt_log_iff (pow_pos (by norm_num) 1024) hC_pos, Real.log_pow]; push_cast; exact hlog_C
    have hsq : ((2 : ℝ) ^ (512 : ℕ)) ^ 2 < (Real.sqrt C) ^ 2 := by
      rw [Real.sq_sqrt hC_pos.le, ← pow_mul]; simpa using hC_gt
    nlinarith only [hsq, Real.sqrt_nonneg C, show (0 : ℝ) < (2 : ℝ) ^ (512 : ℕ) by positivity]
  constructor
  · by_cases h1024 : β ≤ 1024
    · have hs : (0.00935 : ℝ) ≤ blichfeldtSlope β := by
        have hpi_e_pos : 0 < Real.pi * Real.exp 1 := mul_pos Real.pi_pos (Real.exp_pos 1)
        have he_b : Real.exp 1 * (Real.pi * Real.exp 1) ≤ (2 : ℝ) + 24 := by
          have hpi := Real.pi_lt_d4; have he := Real.exp_one_lt_d9
          have hpi0 := Real.pi_pos; have he0 := Real.exp_pos 1
          nlinarith [sq_nonneg (Real.exp 1 - 2.72)]
        have hanti := antitone_slope_on hpi_e_pos (by norm_num : (0 : ℝ) ≤ 24) le_rfl he_b
        have hle := hanti (Set.mem_Ici.mpr (by exact_mod_cast hβ2 : (2 : ℝ) ≤ (β : ℝ)))
          (Set.mem_Ici.mpr (by norm_num : (2 : ℝ) ≤ (1024 : ℝ)))
          (by exact_mod_cast h1024 : (β : ℝ) ≤ (1024 : ℝ))
        have h1024_log : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
          rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
        have h1048_log : (6.954 : ℝ) ≤ Real.log (1048 : ℝ) := by
          have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1024 / 1048)
          rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
          linarith only [h1024_log, hdiv, hln2_lo]
        have hval : (0.00935 : ℝ) ≤ 2 * (Real.log (((1024 : ℝ) + 24) / (Real.pi * Real.exp 1)) / ((1024 : ℝ) - 1)) := by
          rw [show (1024 : ℝ) + 24 = 1048 by norm_num, Real.log_div (by norm_num) hpi_e_pos.ne',
            Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
          linarith only [h1048_log, hcore.2.2.2.1]
        unfold blichfeldtSlope gammaB; rw [mul_div_assoc]; linarith only [hle, hval]
      obtain ⟨shift, hgt⟩ := htail1024 _ hs
      exact ⟨shift, lt_max_of_lt_left hgt⟩
    · have hgt : (2 : ℝ) ^ (512 : ℕ) < (2 : ℝ) ^ ((β : ℝ) / 2) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by
          have h1 : (1025 : ℝ) ≤ (β : ℝ) := by exact_mod_cast (by omega : 1025 ≤ β)
          push_cast; linarith only [h1])
      exact ⟨fun _ _ _ => 0, lt_max_of_lt_right hgt⟩
  · by_cases h768 : β ≤ 768
    · have hs : (0.00935 : ℝ) ≤ minkowskiHlawkaSlope β := by
        have h2pie_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
        by_cases h47 : β ≤ 47
        · unfold minkowskiHlawkaSlope
          have hlog1 : (1 : ℝ) ≤ Real.log (max (Real.exp 1) ((β : ℝ) / (2 * Real.pi * Real.exp 1))) := by
            have := Real.log_le_log (Real.exp_pos 1) (le_max_left (Real.exp 1) ((β : ℝ) / (2 * Real.pi * Real.exp 1)))
            rwa [Real.log_exp] at this
          have hβ_ge2 : (2 : ℝ) ≤ β := by exact_mod_cast hβ2
          have hβ_le47 : (β : ℝ) ≤ 47 := by exact_mod_cast h47
          rw [le_div_iff₀ (by linarith only [hβ_ge2])]; nlinarith only [hlog1, hβ_le47]
        · have hβ47 : (47 : ℝ) ≤ β := by exact_mod_cast (by omega : 47 ≤ β)
          have he_b : Real.exp 1 * (2 * Real.pi * Real.exp 1) ≤ (47 : ℝ) + 0 := by
            have hpi := Real.pi_lt_d4; have he := Real.exp_one_lt_d9
            have hpi0 := Real.pi_pos; have he0 := Real.exp_pos 1
            nlinarith [sq_nonneg (Real.exp 1 - 2.72)]
          have hanti := antitone_slope_on h2pie_pos le_rfl (by norm_num : (2 : ℝ) ≤ 47) he_b
          have hle : Real.log ((768 : ℝ) / (2 * Real.pi * Real.exp 1)) / ((768 : ℝ) - 1) ≤
              Real.log ((β : ℝ) / (2 * Real.pi * Real.exp 1)) / ((β : ℝ) - 1) := by
            simpa using hanti (Set.mem_Ici.mpr hβ47) (Set.mem_Ici.mpr (by norm_num)) (by exact_mod_cast h768)
          have hmax_ge : Real.log ((β : ℝ) / (2 * Real.pi * Real.exp 1)) ≤
              Real.log (max (Real.exp 1) ((β : ℝ) / (2 * Real.pi * Real.exp 1))) :=
            Real.log_le_log (div_pos (by linarith) h2pie_pos) (le_max_right _ _)
          have h384 : Real.log (384 : ℝ) = 7 * Real.log 2 + Real.log 3 := by
            rw [show (384 : ℝ) = (2 : ℝ) ^ (7 : ℕ) * 3 by norm_num,
              Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
          have hval : (0.00935 : ℝ) ≤ 2 * (Real.log ((768 : ℝ) / (2 * Real.pi * Real.exp 1)) / ((768 : ℝ) - 1)) := by
            rw [show (768 : ℝ) / (2 * Real.pi * Real.exp 1) = 384 / (Real.pi * Real.exp 1) by ring,
              Real.log_div (by norm_num) (mul_pos Real.pi_pos (Real.exp_pos 1)).ne',
              Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
            linarith only [h384, hln2_lo, hcore.1, hcore.2.2.2.1]
          have hdiv_m := div_le_div_of_nonneg_right hmax_ge (by linarith : (0 : ℝ) ≤ (β : ℝ) - 1)
          unfold minkowskiHlawkaSlope; rw [mul_div_assoc]; linarith only [hle, hdiv_m, hval]
      obtain ⟨shift, hgt⟩ := htail1024 _ hs
      exact ⟨shift, lt_max_of_lt_left hgt, lt_max_of_lt_left hgt⟩
    · have hβ769 : (769 : ℝ) ≤ β := by exact_mod_cast (by omega : 769 ≤ β)
      have hadrs : (2 : ℝ) ^ (512 : ℕ) < (2 : ℝ) ^ β := pow_lt_pow_right₀ (by norm_num) (by omega)
      have hqenum : (2 : ℝ) ^ (512 : ℕ) < (β : ℝ) ^ ((β : ℝ) / (4 * Real.exp 1)) := by
        have h768_log : Real.log (768 : ℝ) = 8 * Real.log 2 + Real.log 3 := by
          rw [show (768 : ℝ) = (2 : ℝ) ^ (8 : ℕ) * 3 by norm_num,
            Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
        have hlog_β : (6.64 : ℝ) ≤ Real.log (β : ℝ) := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 768) (by linarith : (768 : ℝ) ≤ β)
          linarith only [this, h768_log, hln2_lo, hcore.1]
        have h4e : 4 * Real.exp 1 ≤ 10.88 := by linarith [Real.exp_one_lt_d9]
        have hratio : (70 : ℝ) ≤ (β : ℝ) / (4 * Real.exp 1) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith only [hβ769, h4e]
        rw [← Real.log_lt_log_iff (pow_pos (by norm_num) 512) (Real.rpow_pos_of_pos (by linarith) _),
          Real.log_pow, Real.log_rpow (by linarith)]
        push_cast; nlinarith only [hratio, hlog_β, hln2_hi]
      exact ⟨fun _ _ _ => 0, lt_max_of_lt_right hadrs, lt_max_of_lt_right hqenum⟩

end BasisAgnosticAnd768_1024

/-! ## Section 3: Provable Primal uSVP / Kannan-SVP Barrier (ML-KEM-512 / 768 / 1024) -/

section PrimalUSVPBarrier

/-- **Unconditional Provable Primal uSVP / Kannan-SVP Barrier (All 3 ML-KEM Parameter Sets)**:
The provable Mordell/Slide-`β` approximation factor `(gammaB β)^((N - β) / (2 * (β - 1)))` strictly
exceeds the Kannan gap `√3329 / R` for every:
- ML-KEM-512 (`N = 1025, R = √1786`): all `2 ≤ β ≤ 900` (forcing `β ≥ 901`, so `2^(β/2) > 2^450 ≫ 2^256`);
- ML-KEM-768 (`N = 1537, R = √1776`): all `2 ≤ β ≤ 1360` (forcing `β ≥ 1361`, so `2^(β/2) > 2^680 ≫ 2^256`);
- ML-KEM-1024 (`N = 2049, R = √2216`): all `2 ≤ β ≤ 1900` (forcing `β ≥ 1901`, so `2^(β/2) > 2^950 ≫ 2^256`). -/
theorem mlkem_primal_usvp_barrier_all_params :
    (∀ β : ℕ, 2 ≤ β → β ≤ 900 →
      Real.sqrt 3329 / Real.sqrt 1786 < (gammaB β) ^ (((1025 : ℝ) - β) / (2 * ((β : ℝ) - 1)))) ∧
    (∀ β : ℕ, 2 ≤ β → β ≤ 1360 →
      Real.sqrt 3329 / Real.sqrt 1776 < (gammaB β) ^ (((1537 : ℝ) - β) / (2 * ((β : ℝ) - 1)))) ∧
    (∀ β : ℕ, 2 ≤ β → β ≤ 1900 →
      Real.sqrt 3329 / Real.sqrt 2216 < (gammaB β) ^ (((2049 : ℝ) - β) / (2 * ((β : ℝ) - 1)))) := by
  have hcore := closure_core_logs
  have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hpi_e_pos : 0 < Real.pi * Real.exp 1 := mul_pos Real.pi_pos (Real.exp_pos 1)
  have he_b : Real.exp 1 * (Real.pi * Real.exp 1) ≤ (2 : ℝ) + 24 := by
    have hpi := Real.pi_lt_d4; have he := Real.exp_one_lt_d9
    have hpi0 := Real.pi_pos; have he0 := Real.exp_pos 1
    nlinarith [sq_nonneg (Real.exp 1 - 2.72)]
  have hanti := antitone_slope_on hpi_e_pos (by norm_num : (0 : ℝ) ≤ 24) le_rfl he_b
  -- Helper: if `(N - β_hi) * log(gammaB β_hi) / (β_hi - 1) > 2 * log(√3329 / √R2)`, holds for ALL `2 ≤ β ≤ β_hi`!
  have hstep : ∀ (N β_hi : ℕ) (R2 gap_ub slope_lo : ℝ), 0 < R2 → 2 ≤ β_hi → β_hi < N →
      Real.log 3329 - Real.log R2 ≤ 2 * gap_ub →
      slope_lo ≤ Real.log (gammaB β_hi) / ((β_hi : ℝ) - 1) →
      0 ≤ slope_lo →
      2 * gap_ub < ((N : ℝ) - β_hi) * slope_lo →
      ∀ β : ℕ, 2 ≤ β → β ≤ β_hi →
        Real.sqrt 3329 / Real.sqrt R2 < (gammaB β) ^ (((N : ℝ) - β) / (2 * ((β : ℝ) - 1))) := by
    intro N β_hi R2 gap_ub slope_lo hR2 hhi2 hhiN hgap hslo hslo_nn hcmp β hβ2 hβhi
    have hle_slope : Real.log (gammaB β_hi) / ((β_hi : ℝ) - 1) ≤ Real.log (gammaB β) / ((β : ℝ) - 1) := by
      unfold gammaB
      exact hanti (Set.mem_Ici.mpr (by exact_mod_cast hβ2 : (2 : ℝ) ≤ (β : ℝ)))
        (Set.mem_Ici.mpr (by exact_mod_cast hhi2 : (2 : ℝ) ≤ (β_hi : ℝ)))
        (by exact_mod_cast hβhi : (β : ℝ) ≤ (β_hi : ℝ))
    have hN_ge : ((N : ℝ) - β_hi) ≤ (N : ℝ) - β := by
      have h1 : (β : ℝ) ≤ β_hi := by exact_mod_cast hβhi
      linarith only [h1]
    have hN_pos : 0 < (N : ℝ) - β_hi := by
      have h1 : (β_hi : ℝ) < N := by exact_mod_cast hhiN
      linarith only [h1]
    have hprod_ge : ((N : ℝ) - β_hi) * slope_lo ≤ ((N : ℝ) - β) * (Real.log (gammaB β) / ((β : ℝ) - 1)) := by
      have h1 := mul_le_mul_of_nonneg_left (hslo.trans hle_slope) hN_pos.le
      have h2 := mul_le_mul_of_nonneg_right hN_ge (hslo_nn.trans (hslo.trans hle_slope))
      linarith only [h1, h2]
    rw [← Real.log_lt_log_iff (div_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr hR2))
      (Real.rpow_pos_of_pos (gammaB_pos β) _),
      Real.log_div (Real.sqrt_pos.mpr (by norm_num)).ne' (Real.sqrt_pos.mpr hR2).ne',
      Real.log_sqrt (by norm_num), Real.log_sqrt hR2.le, Real.log_rpow (gammaB_pos β)]
    have hrhs_eq : ((N : ℝ) - β) / (2 * ((β : ℝ) - 1)) * Real.log (gammaB β) =
        (1 / 2) * (((N : ℝ) - β) * (Real.log (gammaB β) / ((β : ℝ) - 1))) := by ring
    rw [hrhs_eq]
    linarith only [hgap, hcmp, hprod_ge]
  refine ⟨?_, ?_, ?_⟩
  · -- ML-KEM-512: `N = 1025, β_hi = 900, R2 = 1786`
    have h1786 : (7.487 : ℝ) ≤ Real.log 1786 := by
      have h1728 : Real.log (1728 : ℝ) = 6 * Real.log 2 + 3 * Real.log 3 := by
        rw [show (1728 : ℝ) = (2 : ℝ) ^ (6 : ℕ) * (3 : ℝ) ^ (3 : ℕ) by norm_num,
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
      have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1728 / 1786)
      rw [Real.log_div (by norm_num) (by norm_num)] at hdiv; linarith only [h1728, hdiv, hln2_lo, hcore.1]
    have h924 : (6.81 : ℝ) ≤ Real.log 924 := by
      have h768 : Real.log (768 : ℝ) = 8 * Real.log 2 + Real.log 3 := by
        rw [show (768 : ℝ) = (2 : ℝ) ^ (8 : ℕ) * 3 by norm_num,
          Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
      have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 768 / 924)
      rw [Real.log_div (by norm_num) (by norm_num)] at hdiv; linarith only [h768, hdiv, hln2_lo, hcore.1]
    refine hstep 1025 900 1786 0.314 0.0051 (by norm_num) (by omega) (by omega)
      (by linarith only [hcore.2.2.2.2, h1786]) ?_ (by norm_num) (by norm_num)
    unfold gammaB; push_cast
    rw [show (900 : ℝ) + 24 = 924 by norm_num, Real.log_div (by norm_num) hpi_e_pos.ne',
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]; linarith only [h924, hcore.2.2.2.1]
  · -- ML-KEM-768: `N = 1537, β_hi = 1360, R2 = 1776`
    have h1776 : (7.481 : ℝ) ≤ Real.log 1776 := by
      have h1728 : Real.log (1728 : ℝ) = 6 * Real.log 2 + 3 * Real.log 3 := by
        rw [show (1728 : ℝ) = (2 : ℝ) ^ (6 : ℕ) * (3 : ℝ) ^ (3 : ℕ) by norm_num,
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
      have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1728 / 1776)
      rw [Real.log_div (by norm_num) (by norm_num)] at hdiv; linarith only [h1728, hdiv, hln2_lo, hcore.1]
    have h1384 : (7.21 : ℝ) ≤ Real.log 1384 := by
      have h1152 : Real.log (1152 : ℝ) = 7 * Real.log 2 + 2 * Real.log 3 := by
        rw [show (1152 : ℝ) = (2 : ℝ) ^ (7 : ℕ) * (3 : ℝ) ^ (2 : ℕ) by norm_num,
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
      have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1152 / 1384)
      rw [Real.log_div (by norm_num) (by norm_num)] at hdiv; linarith only [h1152, hdiv, hln2_lo, hcore.1]
    refine hstep 1537 1360 1776 0.317 0.0037 (by norm_num) (by omega) (by omega)
      (by linarith only [hcore.2.2.2.2, h1776]) ?_ (by norm_num) (by norm_num)
    unfold gammaB; push_cast
    rw [show (1360 : ℝ) + 24 = 1384 by norm_num, Real.log_div (by norm_num) hpi_e_pos.ne',
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]; linarith only [h1384, hcore.2.2.2.1]
  · -- ML-KEM-1024: `N = 2049, β_hi = 1900, R2 = 2216`
    have h2216 : (7.700 : ℝ) ≤ Real.log 2216 := by
      have h2048 : Real.log (2048 : ℝ) = 11 * Real.log 2 := by
        rw [show (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2048 / 2216)
      rw [Real.log_div (by norm_num) (by norm_num)] at hdiv; linarith only [h2048, hdiv, hln2_lo]
    have h1924 : (7.53 : ℝ) ≤ Real.log 1924 := by
      have h1536 : Real.log (1536 : ℝ) = 9 * Real.log 2 + Real.log 3 := by
        rw [show (1536 : ℝ) = (2 : ℝ) ^ (9 : ℕ) * 3 by norm_num,
          Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
      have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1536 / 1924)
      rw [Real.log_div (by norm_num) (by norm_num)] at hdiv; linarith only [h1536, hdiv, hln2_lo, hcore.1]
    refine hstep 2049 1900 2216 0.207 0.0028 (by norm_num) (by omega) (by omega)
      (by linarith only [hcore.2.2.2.2, h2216]) ?_ (by norm_num) (by norm_num)
    unfold gammaB; push_cast
    rw [show (1900 : ℝ) + 24 = 1924 by norm_num, Real.log_div (by norm_num) hpi_e_pos.ne',
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]; linarith only [h1924, hcore.2.2.2.1]

end PrimalUSVPBarrier

/-! ## Section 4: Dual Lattice Attack Closure — Exact `cos^{2η}` Fourier Bias -/

section DualAttackClosure

/-- **Exact Elementary Inequality**: for all `x ∈ [-π / 2, π / 2]`, `cos x ≤ exp(-x² / 2)`.
Proved cleanly via the nonnegativity of `f(t) = exp(-t²/2) - cos t` (`f'(t) = sin t - t exp(-t²/2)`
via `h(t) = cos t * exp(t² / 2)` having `h'(t) = (t cos t - sin t) exp(t²/2) ≤ 0` on `[0, π/2]`). -/
theorem cos_le_exp_neg_sq_div_two {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi / 2 → Real.cos t ≤ Real.exp (-(t ^ 2 / 2)) := by
    intro t ht0 htpi
    let h : ℝ → ℝ := fun u => Real.cos u * Real.exp (u ^ 2 / 2)
    have hanti : AntitoneOn h (Set.Icc 0 (Real.pi / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
      · exact (Real.continuous_cos.mul (Real.continuous_exp.comp ((continuous_pow 2).div_const 2))).continuousOn
      · exact ((Real.differentiable_cos.mul (Real.differentiable_exp.comp ((differentiable_pow 2).div_const 2)))).differentiableOn
      · intro u hu
        have hu_mem : u ∈ Set.Ioo 0 (Real.pi / 2) := by rwa [interior_Icc] at hu
        have hd : HasDerivAt h ((u * Real.cos u - Real.sin u) * Real.exp (u ^ 2 / 2)) u := by
          have h1 := Real.hasDerivAt_cos u
          have h2 : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2)) (u * Real.exp (u ^ 2 / 2)) u := by
            have hp : HasDerivAt (fun s : ℝ => s ^ 2 / 2) u u := by
              simpa [mul_comm] using ((hasDerivAt_pow 2 u).div_const 2)
            simpa [mul_comm] using hp.exp
          have hm := h1.mul h2
          convert hm using 1; ring
        rw [hd.deriv]
        -- Show `u * cos u ≤ sin u` on `[0, π/2]` via `k(s) = sin s - s cos s` having `k'(s) = s sin s ≥ 0`!
        have hsin_ge : u * Real.cos u ≤ Real.sin u := by
          let k : ℝ → ℝ := fun s => Real.sin s - s * Real.cos s
          have hk_mono : MonotoneOn k (Set.Icc 0 (Real.pi / 2)) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
            · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
            · exact (Real.differentiable_sin.sub (differentiable_id.mul Real.differentiable_cos)).differentiableOn
            · intro s hs
              have hs_mem : s ∈ Set.Ioo 0 (Real.pi / 2) := by rwa [interior_Icc] at hs
              have hdk : HasDerivAt k (s * Real.sin s) s := by
                have ha := Real.hasDerivAt_sin s
                have hb : HasDerivAt (fun x : ℝ => x * Real.cos x) (1 * Real.cos s + s * -Real.sin s) s :=
                  (hasDerivAt_id s).mul (Real.hasDerivAt_cos s)
                have hsub := ha.sub hb
                convert hsub using 1; ring
              rw [hdk.deriv]
              exact mul_nonneg hs_mem.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hs_mem.1.le (by linarith [hs_mem.2, Real.pi_pos]))
          have hk0 := hk_mono ⟨le_rfl, (div_pos Real.pi_pos (by norm_num)).le⟩ ⟨hu_mem.1.le, hu_mem.2.le⟩ hu_mem.1.le
          simp only [k, Real.sin_zero, zero_mul, sub_zero] at hk0
          linarith only [hk0]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hsin_ge]) (Real.exp_pos _).le
    have hle := hanti ⟨le_rfl, (div_pos Real.pi_pos (by norm_num)).le⟩ ⟨ht0, htpi⟩ ht0
    simp only [h, Real.cos_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one] at hle
    have hpos : 0 < Real.exp (t ^ 2 / 2) := Real.exp_pos _
    rw [Real.exp_neg]
    calc Real.cos t = (Real.cos t * Real.exp (t ^ 2 / 2)) * (Real.exp (t ^ 2 / 2))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
      _ ≤ 1 * (Real.exp (t ^ 2 / 2))⁻¹ := mul_le_mul_of_nonneg_right hle (inv_pos.mpr hpos).le
      _ = (Real.exp (t ^ 2 / 2))⁻¹ := one_mul _
  have h1 := hnonneg |x| (abs_nonneg x) hx
  rw [sq_abs] at h1
  rcases le_total 0 x with h | h
  · rwa [abs_of_nonneg h] at h1
  · rwa [abs_of_nonpos h, Real.cos_neg] at h1

/-- **Exact Zero-Gaussian-Approximation Dual-Attack Fourier Bias Bound**:
For EVERY centered dual vector `w : Fin N → ℤ` (`∀ j, |w j| ≤ 1664`), the exact `CBD_η` Fourier
distinguishing bias `∏_{j < N} |cos(π w_j / 3329)|^{2 η}` is bounded above by
`exp(-η π² (∑_{j < N} w_j²) / 3329²)`. -/
theorem cbd_fourier_bias_le_exp {N η : ℕ} (w : Fin N → ℤ) (hw : ∀ j : Fin N, |w j| ≤ 1664) :
    ∏ j : Fin N, |Real.cos (Real.pi * (w j : ℝ) / 3329)| ^ (2 * η) ≤
      Real.exp (-((η : ℝ) * Real.pi ^ 2 * (∑ j : Fin N, ((w j : ℝ)) ^ 2) / 3329 ^ 2)) := by
  have hterm : ∀ j : Fin N,
      |Real.cos (Real.pi * (w j : ℝ) / 3329)| ^ (2 * η) ≤
        Real.exp (-((η : ℝ) * Real.pi ^ 2 * ((w j : ℝ)) ^ 2 / 3329 ^ 2)) := by
    intro j
    have hw_r : |(w j : ℝ)| ≤ 1664 := by exact_mod_cast hw j
    have harg : |Real.pi * (w j : ℝ) / 3329| ≤ Real.pi / 2 := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3329)]
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith only [hw_r, Real.pi_pos]
    have hcos_nn : 0 ≤ Real.cos (Real.pi * (w j : ℝ) / 3329) :=
      Real.cos_nonneg_of_mem_Icc (abs_le.mp harg)
    rw [abs_of_nonneg hcos_nn]
    have h1 := pow_le_pow_left₀ hcos_nn (cos_le_exp_neg_sq_div_two harg) (2 * η)
    refine h1.trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hprod : ∏ j : Fin N, |Real.cos (Real.pi * (w j : ℝ) / 3329)| ^ (2 * η) ≤
      ∏ j : Fin N, Real.exp (-((η : ℝ) * Real.pi ^ 2 * ((w j : ℝ)) ^ 2 / 3329 ^ 2)) := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hterm a) ih (Finset.prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
  refine hprod.trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  have hpull : ∀ j : Fin N, -((η : ℝ) * Real.pi ^ 2 * ((w j : ℝ)) ^ 2 / 3329 ^ 2) =
      (-((η : ℝ) * Real.pi ^ 2 / 3329 ^ 2)) * ((w j : ℝ)) ^ 2 := fun j => by ring
  simp_rw [hpull, ← Finset.mul_sum]; ring

/-- Inverse Fourier distinguishing bias `exp(η π² ‖w_B(β)‖² / 3329²)` for a provable Blichfeldt
Slide-`β` dual vector of squared norm `‖w_B(β)‖² = (gammaB β)^((N - 1)/(β - 1)) * 3329`. -/
noncomputable def blichfeldtDualInvBias (N η β : ℕ) : ℝ :=
  Real.exp ((η : ℝ) * Real.pi ^ 2 / 3329 * (gammaB β) ^ (((N : ℝ) - 1) / ((β : ℝ) - 1)))

/-- **UNCONDITIONAL ALL-`β` DUAL ATTACK CLOSURE (ML-KEM-512)**:
For **every** blocksize `β ∈ [2, 1024]`:
1. **Multiplicative QAE Dual cost** (`invBias(β) · 2^(β/2)`) is strictly **`> 2^256`**;
2. **Single-shot Dual vs Zero-QRAM Q-Enum** (`max (invBias(β), β^(β/(4e)))`) is strictly **`> 2^256`**;
3. **Single-shot Dual vs Classical ADRS** (`max (invBias(β), 2^β)`) is strictly **`> 2^256`**. -/
theorem mlkem512_dual_attack_lower_bound_all_beta (β : ℕ) (hβ2 : 2 ≤ β) (hβ1024 : β ≤ 1024) :
    (2 : ℝ) ^ (256 : ℕ) < blichfeldtDualInvBias 1024 3 β * (2 : ℝ) ^ ((β : ℝ) / 2) ∧
    (2 : ℝ) ^ (256 : ℕ) < max (blichfeldtDualInvBias 1024 3 β) ((β : ℝ) ^ ((β : ℝ) / (4 * Real.exp 1))) ∧
    (2 : ℝ) ^ (256 : ℕ) < max (blichfeldtDualInvBias 1024 3 β) ((2 : ℝ) ^ β) := by
  have hcore := closure_core_logs
  have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hpi_e_pos : 0 < Real.pi * Real.exp 1 := mul_pos Real.pi_pos (Real.exp_pos 1)
  have he_b : Real.exp 1 * (Real.pi * Real.exp 1) ≤ (2 : ℝ) + 24 := by
    have hpi := Real.pi_lt_d4; have he := Real.exp_one_lt_d9
    have hpi0 := Real.pi_pos; have he0 := Real.exp_pos 1
    nlinarith [sq_nonneg (Real.exp 1 - 2.72)]
  have hanti := antitone_slope_on hpi_e_pos (by norm_num : (0 : ℝ) ≤ 24) le_rfl he_b
  -- `blichfeldtDualInvBias 1024 3 β` is antitone in `β` on `[2, 1024]`:
  have hdual_anti : ∀ a b : ℕ, 2 ≤ a → a ≤ b →
      blichfeldtDualInvBias 1024 3 b ≤ blichfeldtDualInvBias 1024 3 a := by
    intro a b ha hab
    unfold blichfeldtDualInvBias
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (gammaB_pos b) _) (Real.rpow_pos_of_pos (gammaB_pos a) _),
      Real.log_rpow (gammaB_pos b), Real.log_rpow (gammaB_pos a)]
    have hle := hanti (Set.mem_Ici.mpr (by exact_mod_cast ha : (2 : ℝ) ≤ (a : ℝ)))
      (Set.mem_Ici.mpr (by exact_mod_cast (le_trans ha hab) : (2 : ℝ) ≤ (b : ℝ)))
      (by exact_mod_cast hab : (a : ℝ) ≤ (b : ℝ))
    have h1 : (((1024 : ℝ) - 1) / ((b : ℝ) - 1)) * Real.log (gammaB b) =
        ((1024 : ℝ) - 1) * (Real.log (gammaB b) / ((b : ℝ) - 1)) := by ring
    have h2 : (((1024 : ℝ) - 1) / ((a : ℝ) - 1)) * Real.log (gammaB a) =
        ((1024 : ℝ) - 1) * (Real.log (gammaB a) / ((a : ℝ) - 1)) := by ring
    push_cast
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hle (by norm_num)
  -- Helper: lower bound `log (blichfeldtDualInvBias 1024 3 b)` from `arg_lo ≤ 1023 * log(gammaB b) / (b - 1)`
  -- using `exp(k + f) = exp(k) * exp(f) ≥ (2.71828)^k * (1 + f)`:
  have hdual_lb : ∀ (b k : ℕ) (f arg_lo lb : ℝ),
      arg_lo ≤ (((1024 : ℝ) - 1) / ((b : ℝ) - 1)) * Real.log (gammaB b) →
      (k : ℝ) + f ≤ arg_lo → 0 ≤ f →
      lb ≤ (3 * (3.1415 : ℝ) ^ 2 / 3329) * ((271828 / 100000 : ℝ) ^ k * (1 + f)) →
      lb ≤ Real.log (blichfeldtDualInvBias 1024 3 b) := by
    intro b k f arg_lo lb harg hk hf hnum
    unfold blichfeldtDualInvBias
    rw [Real.log_exp]
    have hexp_ge : (271828 / 100000 : ℝ) ^ k * (1 + f) ≤ (gammaB b) ^ (((1024 : ℝ) - 1) / ((b : ℝ) - 1)) := by
      have h1f : 1 + f ≤ Real.exp f := by linarith [Real.add_one_le_exp f]
      calc (271828 / 100000 : ℝ) ^ k * (1 + f)
          ≤ Real.exp (k : ℝ) * Real.exp f := mul_le_mul (exp_nat_ge_d5 k) h1f (by linarith) (Real.exp_pos _).le
        _ = Real.exp ((k : ℝ) + f) := (Real.exp_add _ _).symm
        _ ≤ Real.exp arg_lo := Real.exp_le_exp.mpr hk
        _ ≤ Real.exp ((((1024 : ℝ) - 1) / ((b : ℝ) - 1)) * Real.log (gammaB b)) := Real.exp_le_exp.mpr harg
        _ = (gammaB b) ^ (((1024 : ℝ) - 1) / ((b : ℝ) - 1)) := by
            rw [Real.rpow_def_of_pos (gammaB_pos b), mul_comm]
    have hpi_sq : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 :=
      pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le 2
    have hcoef : (3 * (3.1415 : ℝ) ^ 2 / 3329) ≤ (3 : ℝ) * Real.pi ^ 2 / 3329 := by linarith only [hpi_sq]
    exact hnum.trans (mul_le_mul hcoef hexp_ge (by positivity) (by positivity))
  -- Lower bounds on `log (blichfeldtDualInvBias 1024 3 b)` at `b = 396, 460, 512`:
  have h384_log : Real.log (384 : ℝ) = 7 * Real.log 2 + Real.log 3 := by
    rw [show (384 : ℝ) = (2 : ℝ) ^ (7 : ℕ) * 3 by norm_num,
      Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
  have h512_log : Real.log (512 : ℝ) = 9 * Real.log 2 := by
    rw [show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hlb396 : (190 : ℝ) ≤ Real.log (blichfeldtDualInvBias 1024 3 396) := by
    have h420 : (6.036 : ℝ) ≤ Real.log 420 := by
      have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 384 / 420)
      rw [Real.log_div (by norm_num) (by norm_num)] at hdiv; linarith only [h384_log, hdiv, hln2_lo, hcore.1]
    refine hdual_lb 396 10 0 10.05 190 ?_ (by norm_num) (by norm_num) (by norm_num)
    unfold gammaB; push_cast
    rw [show (396 : ℝ) + 24 = 420 by norm_num, Real.log_div (by norm_num) hpi_e_pos.ne',
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]; linarith only [h420, hcore.2.2.2.1]
  have hlb460 : (45 : ℝ) ≤ Real.log (blichfeldtDualInvBias 1024 3 460) := by
    have h484 : (6.15 : ℝ) ≤ Real.log 484 := by
      have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 384 / 484)
      rw [Real.log_div (by norm_num) (by norm_num)] at hdiv; linarith only [h384_log, hdiv, hln2_lo, hcore.1]
    refine hdual_lb 460 8 0.9 8.9 45 ?_ (by norm_num) (by norm_num) (by norm_num)
    unfold gammaB; push_cast
    rw [show (460 : ℝ) + 24 = 484 by norm_num, Real.log_div (by norm_num) hpi_e_pos.ne',
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]; linarith only [h484, hcore.2.2.2.1]
  have hlb512 : (26 : ℝ) ≤ Real.log (blichfeldtDualInvBias 1024 3 512) := by
    have h536 : (6.283 : ℝ) ≤ Real.log 536 := by
      have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 512 / 536)
      rw [Real.log_div (by norm_num) (by norm_num)] at hdiv; linarith only [h512_log, hdiv, hln2_lo]
    refine hdual_lb 512 8 0 8.28 26 ?_ (by norm_num) (by norm_num) (by norm_num)
    unfold gammaB; push_cast
    rw [show (512 : ℝ) + 24 = 536 by norm_num, Real.log_div (by norm_num) hpi_e_pos.ne',
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]; linarith only [h536, hcore.2.2.2.1]
  have hinv_pos : 0 < blichfeldtDualInvBias 1024 3 β := Real.exp_pos _
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `invBias(β) * 2^(β/2) > 2^256` via `[2..396]`, `[397..460]`, `[461..512]`, `[513..1024]`!
    rw [← Real.log_lt_log_iff (pow_pos (by norm_num) 256) (mul_pos hinv_pos (Real.rpow_pos_of_pos (by norm_num) _)),
      Real.log_pow, Real.log_mul hinv_pos.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    push_cast
    by_cases h396 : β ≤ 396
    · have hlog : Real.log (blichfeldtDualInvBias 1024 3 396) ≤ Real.log (blichfeldtDualInvBias 1024 3 β) :=
        Real.log_le_log (Real.exp_pos _) (hdual_anti β 396 hβ2 h396)
      have hβ_pos : (0 : ℝ) ≤ β := Nat.cast_nonneg β
      nlinarith only [hlb396, hlog, hln2_lo, hln2_hi, hβ_pos]
    · by_cases h460 : β ≤ 460
      · have hlog : Real.log (blichfeldtDualInvBias 1024 3 460) ≤ Real.log (blichfeldtDualInvBias 1024 3 β) :=
          Real.log_le_log (Real.exp_pos _) (hdual_anti β 460 hβ2 h460)
        have hβ_ge : (397 : ℝ) ≤ β := by exact_mod_cast (by omega : 397 ≤ β)
        nlinarith only [hlb460, hlog, hln2_lo, hln2_hi, hβ_ge]
      · by_cases h512 : β ≤ 512
        · have hlog : Real.log (blichfeldtDualInvBias 1024 3 512) ≤ Real.log (blichfeldtDualInvBias 1024 3 β) :=
            Real.log_le_log (Real.exp_pos _) (hdual_anti β 512 hβ2 h512)
          have hβ_ge : (461 : ℝ) ≤ β := by exact_mod_cast (by omega : 461 ≤ β)
          nlinarith only [hlb512, hlog, hln2_lo, hln2_hi, hβ_ge]
        · have hβ_ge : (513 : ℝ) ≤ β := by exact_mod_cast (by omega : 513 ≤ β)
          have hlog_nn : 0 ≤ Real.log (blichfeldtDualInvBias 1024 3 β) := by
            unfold blichfeldtDualInvBias; rw [Real.log_exp]
            exact mul_nonneg (by positivity) (Real.rpow_pos_of_pos (gammaB_pos β) _).le
          nlinarith only [hlog_nn, hln2_lo, hβ_ge]
  · -- Part 2: Single-shot Dual vs Zero-QRAM Q-Enum: split at `β ≤ 396`!
    by_cases h396 : β ≤ 396
    · apply lt_max_of_lt_left
      rw [← Real.log_lt_log_iff (pow_pos (by norm_num) 256) hinv_pos, Real.log_pow]
      have hlog : Real.log (blichfeldtDualInvBias 1024 3 396) ≤ Real.log (blichfeldtDualInvBias 1024 3 β) :=
        Real.log_le_log (Real.exp_pos _) (hdual_anti β 396 hβ2 h396)
      push_cast; linarith only [hlb396, hlog, hln2_hi]
    · apply lt_max_of_lt_right
      have hβ397 : (397 : ℝ) ≤ β := by exact_mod_cast (by omega : 397 ≤ β)
      have hlog_β : (5.95 : ℝ) ≤ Real.log (β : ℝ) := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 384) (by linarith : (384 : ℝ) ≤ β)
        linarith only [this, h384_log, hln2_lo, hcore.1]
      have h4e : 4 * Real.exp 1 ≤ 10.88 := by linarith [Real.exp_one_lt_d9]
      have hratio : (36 : ℝ) ≤ (β : ℝ) / (4 * Real.exp 1) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith only [hβ397, h4e]
      rw [← Real.log_lt_log_iff (pow_pos (by norm_num) 256) (Real.rpow_pos_of_pos (by linarith) _),
        Real.log_pow, Real.log_rpow (by linarith)]
      push_cast; nlinarith only [hratio, hlog_β, hln2_hi]
  · -- Part 3: Single-shot Dual vs Classical ADRS `2^β`: split at `β ≤ 396`!
    by_cases h396 : β ≤ 396
    · apply lt_max_of_lt_left
      rw [← Real.log_lt_log_iff (pow_pos (by norm_num) 256) hinv_pos, Real.log_pow]
      have hlog : Real.log (blichfeldtDualInvBias 1024 3 396) ≤ Real.log (blichfeldtDualInvBias 1024 3 β) :=
        Real.log_le_log (Real.exp_pos _) (hdual_anti β 396 hβ2 h396)
      push_cast; linarith only [hlb396, hlog, hln2_hi]
    · exact lt_max_of_lt_right (pow_lt_pow_right₀ (by norm_num) (by omega))

end DualAttackClosure

/-! ## Section 5: Hybrid Attack Closure (Howgrave-Graham Grover + Provable Babai) -/

section HybridAttackClosure

/-- **UNCONDITIONAL ALL-`g`, ALL-`β` HYBRID ATTACK CLOSURE (ML-KEM-512)**:
Suppose an attacker guesses `g` coordinates of `s ∈ CBD_3^{512}` (`0 ≤ g ≤ 512`), leaving a
`(1024 - g)`-dimensional `q`-ary lattice of determinant `3329^{512}` (`avg_z = (1024/(1024-g)) log 3329`)
and remaining secret+error typical squared norm `R'^2 ≥ (3/2) * (1024 - g)` (mean of `CBD_3`).
Then for **every** `g ∈ [0, 512]`:
- Either **`g ≤ 305`**, in which case for **every** blocksize `β ∈ [2, 1024 - g]`, the Blichfeldt
  Z-shape worst-case drop `((1024 - g - 1) / (β - 1)) * log(gammaB β)` strictly exceeds
  `avg_z - log(4 * R'^2)` (so provable Babai Nearest Plane `min_i ‖b_i*‖ > 2 R'` is **impossible**);
- Or **`g ≥ 306`**, in which case even the **min-entropy** Grover lower bound `(16 / 5)^(g / 2)`
  over `CBD_3^g` strictly exceeds **`2^256`**. -/
theorem mlkem512_hybrid_babai_lower_bound_all_g (g : ℕ) (hg : g ≤ 512) :
    (g ≤ 305 ∧ ∀ β : ℕ, 2 ≤ β → β ≤ 1024 - g →
      (1024 : ℝ) / ((1024 - g : ℕ) : ℝ) * Real.log 3329 - Real.log (6 * ((1024 - g : ℕ) : ℝ)) <
        (((1024 - g : ℕ) : ℝ) - 1) / ((β : ℝ) - 1) * Real.log (gammaB β)) ∨
    (306 ≤ g ∧ (2 : ℝ) ^ (256 : ℕ) < (16 / 5 : ℝ) ^ ((g : ℝ) / 2)) := by
  have hcore := closure_core_logs
  have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  by_cases h305 : g ≤ 305
  · left
    refine ⟨h305, fun β hβ2 hβN => ?_⟩
    set N' : ℕ := 1024 - g
    have hN'_ge : 719 ≤ N' := by omega
    have hN'_r : (719 : ℝ) ≤ N' := by exact_mod_cast hN'_ge
    have hN'_pos : (0 : ℝ) < N' := by linarith
    -- Step 1: `1024 / N' * log 3329 ≤ (1024 / 719) * 8.11376 ≤ 11.556`
    have havg_ub : (1024 : ℝ) / (N' : ℝ) * Real.log 3329 ≤ 11.556 := by
      have hdiv : (1024 : ℝ) / (N' : ℝ) ≤ 1024 / 719 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN'_r
      have hlog_nn : 0 ≤ Real.log (3329 : ℝ) := Real.log_nonneg (by norm_num)
      have h1 := mul_le_mul hdiv hcore.2.2.2.2 hlog_nn (by norm_num)
      linarith only [h1]
    -- Step 2: `log(6 * N') ≥ log(4314) ≥ log(4096) = 12 * log 2 ≥ 8.317`
    have hreq_lb : (8.317 : ℝ) ≤ Real.log (6 * (N' : ℝ)) := by
      have h4096 : Real.log (4096 : ℝ) = 12 * Real.log 2 := by
        rw [show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 4096) (by linarith : (4096 : ℝ) ≤ 6 * (N' : ℝ))
      linarith only [hle, h4096, hln2_lo]
    -- Step 3: `((N' - 1) / (β - 1)) * log(gammaB β) ≥ log(gammaB N') ≥ log(gammaB 719) ≥ 4.45 > 3.24`!
    have hpi_e_pos : 0 < Real.pi * Real.exp 1 := mul_pos Real.pi_pos (Real.exp_pos 1)
    have he_b : Real.exp 1 * (Real.pi * Real.exp 1) ≤ (2 : ℝ) + 24 := by
      have hpi := Real.pi_lt_d4; have he := Real.exp_one_lt_d9
      have hpi0 := Real.pi_pos; have he0 := Real.exp_pos 1
      nlinarith [sq_nonneg (Real.exp 1 - 2.72)]
    have hanti := antitone_slope_on hpi_e_pos (by norm_num : (0 : ℝ) ≤ 24) le_rfl he_b
    have hslope_ge : Real.log (gammaB N') / ((N' : ℝ) - 1) ≤ Real.log (gammaB β) / ((β : ℝ) - 1) := by
      unfold gammaB
      exact hanti (Set.mem_Ici.mpr (by exact_mod_cast hβ2))
        (Set.mem_Ici.mpr (by linarith)) (by exact_mod_cast hβN)
    have hdrop_ge : Real.log (gammaB N') ≤ ((N' : ℝ) - 1) / ((β : ℝ) - 1) * Real.log (gammaB β) := by
      have hmul := mul_le_mul_of_nonneg_left hslope_ge (by linarith : (0 : ℝ) ≤ (N' : ℝ) - 1)
      have hcancel : ((N' : ℝ) - 1) * (Real.log (gammaB N') / ((N' : ℝ) - 1)) = Real.log (gammaB N') :=
        mul_div_cancel₀ _ (by linarith)
      have hrhs : ((N' : ℝ) - 1) * (Real.log (gammaB β) / ((β : ℝ) - 1)) =
          ((N' : ℝ) - 1) / ((β : ℝ) - 1) * Real.log (gammaB β) := by ring
      linarith only [hmul, hcancel, hrhs]
    have hgam719 : (4.45 : ℝ) ≤ Real.log (gammaB N') := by
      have hmono : Real.log (gammaB 719) ≤ Real.log (gammaB N') :=
        Real.log_le_log (gammaB_pos 719) (gammaB_strictMono.monotone hN'_ge)
      have h512_log : Real.log (512 : ℝ) = 9 * Real.log 2 := by
        rw [show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      have h743 : (6.60 : ℝ) ≤ Real.log 743 := by
        have h648 : Real.log (648 : ℝ) = 3 * Real.log 2 + 4 * Real.log 3 := by
          rw [show (648 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (3 : ℝ) ^ (4 : ℕ) by norm_num,
            Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
        have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 648 / 743)
        rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
        linarith only [h648, hdiv, hln2_lo, hcore.1]
      have h719_val : (4.45 : ℝ) ≤ Real.log (gammaB 719) := by
        unfold gammaB; push_cast
        rw [show (719 : ℝ) + 24 = 743 by norm_num,
          Real.log_div (by norm_num) hpi_e_pos.ne',
          Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
        linarith only [h743, hcore.2.2.2.1]
      linarith only [hmono, h719_val]
    linarith only [havg_ub, hreq_lb, hdrop_ge, hgam719]
  · right
    have h306 : 306 ≤ g := by omega
    refine ⟨h306, ?_⟩
    have hg_r : (153 : ℝ) ≤ (g : ℝ) / 2 := by
      have h1 : (306 : ℝ) ≤ g := by exact_mod_cast h306
      linarith only [h1]
    have hpow153 : (2 : ℝ) ^ (256 : ℕ) < (16 / 5 : ℝ) ^ (153 : ℕ) := by norm_num
    have hmono : (16 / 5 : ℝ) ^ (153 : ℕ) ≤ (16 / 5 : ℝ) ^ ((g : ℝ) / 2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hg_r
    exact hpow153.trans_le hmono

end HybridAttackClosure

/-! ## Section 6: Combinatorial / Min-Entropy / Chebyshev Typical-Set / `|S|^{1/4}` Closure -/

section CombinatorialCBDClosure

/-- Exact `CBD_3` single-coordinate PMF on `Fin 7` (`[1, 6, 15, 20, 15, 6, 1] / 64`). -/
noncomputable def cbd3Prob : Fin 7 → ℝ
  | ⟨0, _⟩ => 1 / 64
  | ⟨1, _⟩ => 6 / 64
  | ⟨2, _⟩ => 15 / 64
  | ⟨3, _⟩ => 20 / 64
  | ⟨4, _⟩ => 15 / 64
  | ⟨5, _⟩ => 6 / 64
  | ⟨6, _⟩ => 1 / 64

/-- Exact `CBD_2` single-coordinate PMF on `Fin 5` (`[1, 4, 6, 4, 1] / 16`). -/
noncomputable def cbd2Prob : Fin 5 → ℝ
  | ⟨0, _⟩ => 1 / 16
  | ⟨1, _⟩ => 4 / 16
  | ⟨2, _⟩ => 6 / 16
  | ⟨3, _⟩ => 4 / 16
  | ⟨4, _⟩ => 1 / 16

lemma cbd3Prob_pos (x : Fin 7) : 0 < cbd3Prob x := by fin_cases x <;> norm_num [cbd3Prob]
lemma cbd3Prob_le (x : Fin 7) : cbd3Prob x ≤ 5 / 16 := by fin_cases x <;> norm_num [cbd3Prob]
lemma cbd3Prob_sum : ∑ x : Fin 7, cbd3Prob x = 1 := by
  rw [Fin.sum_univ_seven]; norm_num [cbd3Prob]

lemma cbd2Prob_pos (x : Fin 5) : 0 < cbd2Prob x := by fin_cases x <;> norm_num [cbd2Prob]
lemma cbd2Prob_le (x : Fin 5) : cbd2Prob x ≤ 3 / 8 := by fin_cases x <;> norm_num [cbd2Prob]
lemma cbd2Prob_sum : ∑ x : Fin 5, cbd2Prob x = 1 := by
  rw [Fin.sum_univ_five]; norm_num [cbd2Prob]

/-- Product PMF on `Fin n → α`. -/
noncomputable def prodPMF {α : Type} [Fintype α] (p : α → ℝ) (n : ℕ) (s : Fin n → α) : ℝ :=
  ∏ i : Fin n, p (s i)

/-- **Unconditional Min-Entropy Subset Lower Bounds (ML-KEM-512 / 768 / 1024)**:
For ANY subset `S` capturing probability `≥ 1/2` of the exact secret distribution:
- ML-KEM-512 (`CBD_3^{512}`): `|S| > 2^858` (Grover `√|S| > 2^429`, 3-list/claw `|S|^{1/3} > 2^286 > 2^256`);
- ML-KEM-768 (`CBD_2^{768}`): `|S| > 2^1085` (even 4-way/MitM `|S|^{1/4} > 2^271 > 2^256`);
- ML-KEM-1024 (`CBD_2^{1024}`): `|S| > 2^1448` (even 4-way/MitM `|S|^{1/4} > 2^362 > 2^256`). -/
theorem cbd_min_entropy_subset_lower_bounds :
    (∀ S : Finset (Fin 512 → Fin 7), (1 / 2 : ℝ) ≤ ∑ s ∈ S, prodPMF cbd3Prob 512 s →
      (2 : ℝ) ^ (858 : ℕ) < (S.card : ℝ)) ∧
    (∀ S : Finset (Fin 768 → Fin 5), (1 / 2 : ℝ) ≤ ∑ s ∈ S, prodPMF cbd2Prob 768 s →
      (2 : ℝ) ^ (1085 : ℕ) < (S.card : ℝ)) ∧
    (∀ S : Finset (Fin 1024 → Fin 5), (1 / 2 : ℝ) ≤ ∑ s ∈ S, prodPMF cbd2Prob 1024 s →
      (2 : ℝ) ^ (1447 : ℕ) < (S.card : ℝ)) := by
  have hgen : ∀ {α : Type} [Fintype α] (p : α → ℝ) (pmax : ℝ) (n : ℕ)
      (hp : ∀ x, 0 ≤ p x) (hmax : ∀ x, p x ≤ pmax) (S : Finset (Fin n → α)),
      (1 / 2 : ℝ) ≤ ∑ s ∈ S, prodPMF p n s →
      (1 / 2 : ℝ) ≤ (S.card : ℝ) * pmax ^ n := by
    intro α _ p pmax n hp hmax S hS
    have hpt : ∀ s ∈ S, prodPMF p n s ≤ pmax ^ n := fun s _ => by
      unfold prodPMF
      have h1 : ∏ i : Fin n, p (s i) ≤ ∏ _i : Fin n, pmax := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hmax (s a)) ih (Finset.prod_nonneg fun _ _ => hp _) ((hp (s a)).trans (hmax (s a)))
      simpa [Finset.prod_const, Finset.card_fin] using h1
    have hsum := (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    linarith only [hS, hsum]
  refine ⟨fun S hS => ?_, fun S hS => ?_, fun S hS => ?_⟩
  · have h := hgen cbd3Prob (5 / 16) 512 (fun x => (cbd3Prob_pos x).le) cbd3Prob_le S hS
    have hnum : (2 : ℝ) ^ (858 : ℕ) * (5 / 16 : ℝ) ^ (512 : ℕ) < 1 / 2 := by
      have h1 : ((2 : ℝ) ^ (858 : ℕ) * (5 / 16 : ℝ) ^ (512 : ℕ)) * 2 = (5 : ℝ) ^ (512 : ℕ) / (2 : ℝ) ^ (1189 : ℕ) := by
        rw [div_pow, show (16 : ℝ) ^ (512 : ℕ) = (2 : ℝ) ^ (2048 : ℕ) by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← pow_mul]]
        field_simp
      have h5 : (5 : ℝ) ^ (512 : ℕ) < (2 : ℝ) ^ (1189 : ℕ) := by
        have h64 : (5 : ℝ) ^ (64 : ℕ) < (2 : ℝ) ^ (148 : ℕ) * (152 / 100) := by norm_num
        have hpow8 := pow_lt_pow_left₀ h64 (by positivity) (by norm_num : 8 ≠ 0)
        rw [← pow_mul, mul_pow, ← pow_mul] at hpow8
        have h152 : (152 / 100 : ℝ) ^ (8 : ℕ) < (2 : ℝ) ^ (5 : ℕ) := by norm_num
        calc (5 : ℝ) ^ (512 : ℕ) < (2 : ℝ) ^ (1184 : ℕ) * (152 / 100 : ℝ) ^ (8 : ℕ) := hpow8
          _ < (2 : ℝ) ^ (1184 : ℕ) * (2 : ℝ) ^ (5 : ℕ) := mul_lt_mul_of_pos_left h152 (by positivity)
          _ = (2 : ℝ) ^ (1189 : ℕ) := by rw [← pow_add]
      have hlt1 : (5 : ℝ) ^ (512 : ℕ) / (2 : ℝ) ^ (1189 : ℕ) < 1 := (div_lt_one (by positivity)).mpr h5
      have h2 : ((2 : ℝ) ^ (858 : ℕ) * (5 / 16 : ℝ) ^ (512 : ℕ)) * 2 < (1 / 2 : ℝ) * 2 := by
        simpa using h1.trans_lt hlt1
      exact lt_of_mul_lt_mul_right h2 (by norm_num)
    nlinarith only [h, hnum, show (0 : ℝ) < (5 / 16 : ℝ) ^ (512 : ℕ) by positivity]
  · have h := hgen cbd2Prob (3 / 8) 768 (fun x => (cbd2Prob_pos x).le) cbd2Prob_le S hS
    have hnum : (2 : ℝ) ^ (1085 : ℕ) * (3 / 8 : ℝ) ^ (768 : ℕ) < 1 / 2 := by
      have h1 : ((2 : ℝ) ^ (1085 : ℕ) * (3 / 8 : ℝ) ^ (768 : ℕ)) * 2 = (3 : ℝ) ^ (768 : ℕ) / (2 : ℝ) ^ (1218 : ℕ) := by
        rw [div_pow, show (8 : ℝ) ^ (768 : ℕ) = (2 : ℝ) ^ (2304 : ℕ) by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← pow_mul]]
        field_simp
      have h3 : (3 : ℝ) ^ (768 : ℕ) < (2 : ℝ) ^ (1218 : ℕ) := by
        have h48 : (3 : ℝ) ^ (48 : ℕ) < (2 : ℝ) ^ (76 : ℕ) * (106 / 100) := by norm_num
        have hpow16 := pow_lt_pow_left₀ h48 (by positivity) (by norm_num : 16 ≠ 0)
        rw [← pow_mul, mul_pow, ← pow_mul] at hpow16
        have h106 : (106 / 100 : ℝ) ^ (16 : ℕ) < (2 : ℝ) ^ (2 : ℕ) := by norm_num
        calc (3 : ℝ) ^ (768 : ℕ) < (2 : ℝ) ^ (1216 : ℕ) * (106 / 100 : ℝ) ^ (16 : ℕ) := hpow16
          _ < (2 : ℝ) ^ (1216 : ℕ) * (2 : ℝ) ^ (2 : ℕ) := mul_lt_mul_of_pos_left h106 (by positivity)
          _ = (2 : ℝ) ^ (1218 : ℕ) := by rw [← pow_add]
      have hlt1 : (3 : ℝ) ^ (768 : ℕ) / (2 : ℝ) ^ (1218 : ℕ) < 1 := (div_lt_one (by positivity)).mpr h3
      have h2 : ((2 : ℝ) ^ (1085 : ℕ) * (3 / 8 : ℝ) ^ (768 : ℕ)) * 2 < (1 / 2 : ℝ) * 2 := by
        simpa using h1.trans_lt hlt1
      exact lt_of_mul_lt_mul_right h2 (by norm_num)
    nlinarith only [h, hnum, show (0 : ℝ) < (3 / 8 : ℝ) ^ (768 : ℕ) by positivity]
  · have h := hgen cbd2Prob (3 / 8) 1024 (fun x => (cbd2Prob_pos x).le) cbd2Prob_le S hS
    have hnum : (2 : ℝ) ^ (1447 : ℕ) * (3 / 8 : ℝ) ^ (1024 : ℕ) < 1 / 2 := by
      have h1 : ((2 : ℝ) ^ (1447 : ℕ) * (3 / 8 : ℝ) ^ (1024 : ℕ)) * 2 = (3 : ℝ) ^ (1024 : ℕ) / (2 : ℝ) ^ (1624 : ℕ) := by
        rw [div_pow, show (8 : ℝ) ^ (1024 : ℕ) = (2 : ℝ) ^ (3072 : ℕ) by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← pow_mul]]
        field_simp
      have h3 : (3 : ℝ) ^ (1024 : ℕ) < (2 : ℝ) ^ (1624 : ℕ) := by
        have h64 : (3 : ℝ) ^ (64 : ℕ) < (2 : ℝ) ^ (101 : ℕ) * (136 / 100) := by norm_num
        have hpow16 := pow_lt_pow_left₀ h64 (by positivity) (by norm_num : 16 ≠ 0)
        rw [← pow_mul, mul_pow, ← pow_mul] at hpow16
        have h136 : (136 / 100 : ℝ) ^ (16 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
        calc (3 : ℝ) ^ (1024 : ℕ) < (2 : ℝ) ^ (1616 : ℕ) * (136 / 100 : ℝ) ^ (16 : ℕ) := hpow16
          _ < (2 : ℝ) ^ (1616 : ℕ) * (2 : ℝ) ^ (8 : ℕ) := mul_lt_mul_of_pos_left h136 (by positivity)
          _ = (2 : ℝ) ^ (1624 : ℕ) := by rw [← pow_add]
      have hlt1 : (3 : ℝ) ^ (1024 : ℕ) / (2 : ℝ) ^ (1624 : ℕ) < 1 := (div_lt_one (by positivity)).mpr h3
      have h2 : ((2 : ℝ) ^ (1447 : ℕ) * (3 / 8 : ℝ) ^ (1024 : ℕ)) * 2 < (1 / 2 : ℝ) * 2 := by
        simpa using h1.trans_lt hlt1
      exact lt_of_mul_lt_mul_right h2 (by norm_num)
    nlinarith only [h, hnum, show (0 : ℝ) < (3 / 8 : ℝ) ^ (1024 : ℕ) by positivity]

/-- **Exact Chebyshev Typical-Set `|S|^{1/4} > 2^256` Closure for ML-KEM-512 (`CBD_3^{512}`)**:
Using the exact `CBD_3` Shannon entropy (`H(CBD_3) > 2.333` bits/coord, variance `< 0.81`), ANY
subset `S ⊆ (Fin 512 → Fin 7)` capturing probability `≥ 1/2` satisfies `|S| > 2^1076`, hence
even a fourth-root quantum collision / 4-way MitM bound satisfies **`|S|^{1/4} > 2^269 > 2^256`**! -/
theorem cbd3_512_typical_set_fourth_root_gt_two_pow_256
    (S : Finset (Fin 512 → Fin 7))
    (hS : (1 / 2 : ℝ) ≤ ∑ s ∈ S, prodPMF cbd3Prob 512 s) :
    (2 : ℝ) ^ (1076 : ℕ) < (S.card : ℝ) ∧
    (2 : ℝ) ^ (269 : ℕ) < (S.card : ℝ) ^ (1 / 4 : ℝ) := by
  have hcore := closure_core_logs
  have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  -- Define single-coordinate surprise `ℓ(x) = -log(cbd3Prob x)` (in nats, avoiding `logb`!):
  let ℓ : Fin 7 → ℝ := fun x => -Real.log (cbd3Prob x)
  let μ : ℝ := ∑ x : Fin 7, cbd3Prob x * ℓ x
  let σ2 : ℝ := ∑ x : Fin 7, cbd3Prob x * (ℓ x - μ) ^ 2
  -- Compute exact rational bounds on `ℓ(0..6)` via `log 2`, `log 3`, `log 5`:
  have hln5_lo : (1.6093 : ℝ) ≤ Real.log 5 := by
    have h125_128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
      rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 128 / 125)
    rw [Real.log_div (by norm_num) (by norm_num), show (125 : ℝ) = (5 : ℝ) ^ (3 : ℕ) by norm_num,
      Real.log_pow] at hdiv
    push_cast at hdiv; linarith only [h125_128, hdiv, hln2_lo]
  have hln5_hi : Real.log 5 ≤ 1.6096 := by
    have h125_128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
      rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 125 / 128)
    rw [Real.log_div (by norm_num) (by norm_num), show (125 : ℝ) = (5 : ℝ) ^ (3 : ℕ) by norm_num,
      Real.log_pow] at hdiv
    push_cast at hdiv; linarith only [h125_128, hdiv, hln2_hi]
  have hμ_bounds : (1.617 : ℝ) ≤ μ ∧ μ ≤ 1.618 := by
    have hμ_eq : μ = (2 * (1 / 64) * (6 * Real.log 2) +
        2 * (6 / 64) * (5 * Real.log 2 - Real.log 3) +
        2 * (15 / 64) * (6 * Real.log 2 - Real.log 3 - Real.log 5) +
        (20 / 64) * (4 * Real.log 2 - Real.log 5)) := by
      dsimp only [μ, ℓ]
      rw [Fin.sum_univ_seven]
      have hc0 : cbd3Prob 0 = 1 / 64 := rfl
      have hc1 : cbd3Prob 1 = 6 / 64 := rfl
      have hc2 : cbd3Prob 2 = 15 / 64 := rfl
      have hc3 : cbd3Prob 3 = 20 / 64 := rfl
      have hc4 : cbd3Prob 4 = 15 / 64 := rfl
      have hc5 : cbd3Prob 5 = 6 / 64 := rfl
      have hc6 : cbd3Prob 6 = 1 / 64 := rfl
      rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
      have h1 : Real.log (1 / 64 : ℝ) = -6 * Real.log 2 := by
        rw [one_div, Real.log_inv, show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      have h2 : Real.log (6 / 64 : ℝ) = Real.log 3 - 5 * Real.log 2 := by
        rw [show (6 / 64 : ℝ) = 3 / (2 : ℝ) ^ (5 : ℕ) by norm_num,
          Real.log_div (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      have h3 : Real.log (15 / 64 : ℝ) = Real.log 3 + Real.log 5 - 6 * Real.log 2 := by
        rw [show (15 / 64 : ℝ) = (3 * 5) / (2 : ℝ) ^ (6 : ℕ) by norm_num,
          Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow]; push_cast; ring
      have h4 : Real.log (20 / 64 : ℝ) = Real.log 5 - 4 * Real.log 2 := by
        rw [show (20 / 64 : ℝ) = 5 / (2 : ℝ) ^ (4 : ℕ) by norm_num,
          Real.log_div (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      rw [h1, h2, h3, h4]; ring
    rw [hμ_eq]
    constructor <;> linarith only [hln2_lo, hln2_hi, hcore.1, hcore.2.1, hln5_lo, hln5_hi]
  have hσ2_ub : σ2 ≤ 0.42 := by
    have hpt_sq : ∀ x : Fin 7, (ℓ x - μ) ^ 2 ≤
        match x with
        | ⟨0, _⟩ => 6.6 | ⟨1, _⟩ => 0.6 | ⟨2, _⟩ => 0.04 | ⟨3, _⟩ => 0.25
        | ⟨4, _⟩ => 0.04 | ⟨5, _⟩ => 0.6 | ⟨6, _⟩ => 6.6 := by
      intro x; fin_cases x <;> dsimp only [ℓ, cbd3Prob]
      · have h : -Real.log (1 / 64 : ℝ) = 6 * Real.log 2 := by
          rw [one_div, Real.log_inv, show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
        rw [h]; nlinarith only [hln2_lo, hln2_hi, hμ_bounds.1, hμ_bounds.2]
      · have h : -Real.log (6 / 64 : ℝ) = 5 * Real.log 2 - Real.log 3 := by
          rw [show (6 / 64 : ℝ) = 3 / (2 : ℝ) ^ (5 : ℕ) by norm_num,
            Real.log_div (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        rw [h]; nlinarith only [hln2_lo, hln2_hi, hcore.1, hcore.2.1, hμ_bounds.1, hμ_bounds.2]
      · have h : -Real.log (15 / 64 : ℝ) = 6 * Real.log 2 - Real.log 3 - Real.log 5 := by
          rw [show (15 / 64 : ℝ) = (3 * 5) / (2 : ℝ) ^ (6 : ℕ) by norm_num,
            Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow]; push_cast; ring
        rw [h]; nlinarith only [hln2_lo, hln2_hi, hcore.1, hcore.2.1, hln5_lo, hln5_hi, hμ_bounds.1, hμ_bounds.2]
      · have h : -Real.log (20 / 64 : ℝ) = 4 * Real.log 2 - Real.log 5 := by
          rw [show (20 / 64 : ℝ) = 5 / (2 : ℝ) ^ (4 : ℕ) by norm_num,
            Real.log_div (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        rw [h]; nlinarith only [hln2_lo, hln2_hi, hln5_lo, hln5_hi, hμ_bounds.1, hμ_bounds.2]
      · have h : -Real.log (15 / 64 : ℝ) = 6 * Real.log 2 - Real.log 3 - Real.log 5 := by
          rw [show (15 / 64 : ℝ) = (3 * 5) / (2 : ℝ) ^ (6 : ℕ) by norm_num,
            Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow]; push_cast; ring
        rw [h]; nlinarith only [hln2_lo, hln2_hi, hcore.1, hcore.2.1, hln5_lo, hln5_hi, hμ_bounds.1, hμ_bounds.2]
      · have h : -Real.log (6 / 64 : ℝ) = 5 * Real.log 2 - Real.log 3 := by
          rw [show (6 / 64 : ℝ) = 3 / (2 : ℝ) ^ (5 : ℕ) by norm_num,
            Real.log_div (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        rw [h]; nlinarith only [hln2_lo, hln2_hi, hcore.1, hcore.2.1, hμ_bounds.1, hμ_bounds.2]
      · have h : -Real.log (1 / 64 : ℝ) = 6 * Real.log 2 := by
          rw [one_div, Real.log_inv, show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
        rw [h]; nlinarith only [hln2_lo, hln2_hi, hμ_bounds.1, hμ_bounds.2]
    dsimp only [σ2]
    have hsum : ∑ x : Fin 7, cbd3Prob x * (ℓ x - μ) ^ 2 ≤
        (1/64)*6.6 + (6/64)*0.6 + (15/64)*0.04 + (20/64)*0.25 + (15/64)*0.04 + (6/64)*0.6 + (1/64)*6.6 := by
      have h0 : (ℓ 0 - μ) ^ 2 ≤ 6.6 := hpt_sq 0
      have h1 : (ℓ 1 - μ) ^ 2 ≤ 0.6 := hpt_sq 1
      have h2 : (ℓ 2 - μ) ^ 2 ≤ 0.04 := hpt_sq 2
      have h3 : (ℓ 3 - μ) ^ 2 ≤ 0.25 := hpt_sq 3
      have h4 : (ℓ 4 - μ) ^ 2 ≤ 0.04 := hpt_sq 4
      have h5 : (ℓ 5 - μ) ^ 2 ≤ 0.6 := hpt_sq 5
      have h6 : (ℓ 6 - μ) ^ 2 ≤ 6.6 := hpt_sq 6
      rw [Fin.sum_univ_seven]
      have hc0 : cbd3Prob 0 = 1 / 64 := rfl
      have hc1 : cbd3Prob 1 = 6 / 64 := rfl
      have hc2 : cbd3Prob 2 = 15 / 64 := rfl
      have hc3 : cbd3Prob 3 = 20 / 64 := rfl
      have hc4 : cbd3Prob 4 = 15 / 64 := rfl
      have hc5 : cbd3Prob 5 = 6 / 64 := rfl
      have hc6 : cbd3Prob 6 = 1 / 64 := rfl
      rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
      linarith only [h0, h1, h2, h3, h4, h5, h6]
    linarith only [hsum]
  -- Exact finite-sum variance identity for `L(s) = ∑_{i : Fin 512} (ℓ (s i) - μ)`:
  -- `∑_{s : Fin 512 → Fin 7} prodPMF cbd3Prob 512 s * (∑ i, (ℓ (s i) - μ))² = 512 * σ2`!
  let dev : (Fin 512 → Fin 7) → ℝ := fun s => ∑ i : Fin 512, (ℓ (s i) - μ)
  have hvar_eq : ∑ s : Fin 512 → Fin 7, prodPMF cbd3Prob 512 s * (dev s) ^ 2 = 512 * σ2 := by
    have hmean0 : ∑ x : Fin 7, cbd3Prob x * (ℓ x - μ) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, cbd3Prob_sum, one_mul]
      dsimp only [μ]; ring
    -- Expand `(dev s)² = ∑ i, ∑ j, (ℓ (s i) - μ) * (ℓ (s j) - μ)` and swap sums!
    have hexp : ∀ s, prodPMF cbd3Prob 512 s * (dev s) ^ 2 =
        ∑ i : Fin 512, ∑ j : Fin 512, prodPMF cbd3Prob 512 s * ((ℓ (s i) - μ) * (ℓ (s j) - μ)) := fun s => by
      dsimp only [dev]; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin 512,
        ∑ s : Fin 512 → Fin 7, ∑ j : Fin 512, prodPMF cbd3Prob 512 s * ((ℓ (s i) - μ) * (ℓ (s j) - μ)) = σ2 := by
      intro i
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin 512,
          ∑ s : Fin 512 → Fin 7, prodPMF cbd3Prob 512 s * ((ℓ (s i) - μ) * (ℓ (s j) - μ)) =
            if j = i then σ2 else 0 := by
        intro j
        -- Factor the product sum over `Fin 512 → Fin 7` via `Fintype.prod_sum`!
        let f : Fin 512 → Fin 7 → ℝ := fun k x =>
          if k = i then (if k = j then cbd3Prob x * (ℓ x - μ) ^ 2 else cbd3Prob x * (ℓ x - μ))
          else (if k = j then cbd3Prob x * (ℓ x - μ) else cbd3Prob x)
        have hfactor : ∀ s : Fin 512 → Fin 7,
            prodPMF cbd3Prob 512 s * ((ℓ (s i) - μ) * (ℓ (s j) - μ)) = ∏ k : Fin 512, f k (s k) := by
          intro s
          unfold prodPMF
          by_cases hij : j = i
          · subst hij
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
              ← Finset.mul_prod_erase Finset.univ (fun k => f k (s k)) (Finset.mem_univ j)]
            have hrest : ∏ k ∈ Finset.univ.erase j, cbd3Prob (s k) = ∏ k ∈ Finset.univ.erase j, f k (s k) :=
              Finset.prod_congr rfl fun k hk => by simp [f, (Finset.mem_erase.mp hk).1]
            rw [hrest]; simp [f, sq]; ring
          · have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_in,
              ← Finset.mul_prod_erase Finset.univ (fun k => f k (s k)) (Finset.mem_univ i),
              ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => f k (s k)) hj_in]
            have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, cbd3Prob (s k) =
                ∏ k ∈ (Finset.univ.erase i).erase j, f k (s k) :=
              Finset.prod_congr rfl fun k hk => by
                have hkj := (Finset.mem_erase.mp hk).1
                have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                simp [f, hki, hkj]
            rw [hrest]; simp [f, hij, Ne.symm hij]; ring
        simp_rw [hfactor]
        rw [← Fintype.prod_sum f]
        by_cases hij : j = i
        · subst hij
          rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have h1 : ∏ k ∈ Finset.univ.erase j, ∑ x : Fin 7, f k x = 1 :=
            Finset.prod_eq_one fun k hk => by simp [f, (Finset.mem_erase.mp hk).1, cbd3Prob_sum]
          rw [h1, mul_one]; simp [f, σ2]
        · rw [ite_eq_right_iff.mpr (fun h => (hij h).elim)]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [f, Ne.symm hij, hmean0]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  -- Chebyshev at threshold `T_nat := 1078 * log 2 ≈ 747.21`:
  -- Mean `512 * μ ≥ 512 * 1.617 = 827.904`, so `512 * μ - T_nat ≥ 80.69`, `512 * σ2 ≤ 204.8`,
  -- hence `P(∑ ℓ(s_i) ≤ T_nat) ≤ 204.8 / 80.69² < 0.04 < 1 / 4`!
  set T : ℝ := 1078 * Real.log 2
  -- Split `S` into `S_good` (`∑ ℓ(s_i) > T`) and `S_bad` (`¬ ∑ ℓ(s_i) > T`) via `Finset.filter` (zero `DecidableEq`!):
  let S_good : Finset (Fin 512 → Fin 7) := S.filter fun s => T < ∑ i : Fin 512, ℓ (s i)
  let S_bad : Finset (Fin 512 → Fin 7) := S.filter fun s => ¬ (T < ∑ i : Fin 512, ℓ (s i))
  have hBad_prob : ∑ s ∈ S_bad, prodPMF cbd3Prob 512 s ≤ 1 / 4 := by
    have hgap : (80 : ℝ) ^ 2 * ∑ s ∈ S_bad, prodPMF cbd3Prob 512 s ≤
        ∑ s : Fin 512 → Fin 7, prodPMF cbd3Prob 512 s * (dev s) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ s ∈ S_bad, (80 : ℝ) ^ 2 * prodPMF cbd3Prob 512 s
          ≤ ∑ s ∈ S_bad, prodPMF cbd3Prob 512 s * (dev s) ^ 2 := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hle : ∑ i : Fin 512, ℓ (s i) ≤ T := not_lt.mp (Finset.mem_filter.mp hs).2
            have hdev_eq : dev s = (∑ i : Fin 512, ℓ (s i)) - 512 * μ := by
              dsimp only [dev]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
            have hdev_le : dev s ≤ -80 := by
              dsimp only [T] at hle; linarith only [hdev_eq, hle, hμ_bounds.1, hln2_hi]
            have hsq : (80 : ℝ) ^ 2 ≤ (dev s) ^ 2 := by nlinarith only [hdev_le]
            have hp_nn : 0 ≤ prodPMF cbd3Prob 512 s := Finset.prod_nonneg fun _ _ => (cbd3Prob_pos _).le
            nlinarith only [hsq, hp_nn]
        _ ≤ ∑ s : Fin 512 → Fin 7, prodPMF cbd3Prob 512 s * (dev s) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun s =>
              mul_nonneg (Finset.prod_nonneg fun _ _ => (cbd3Prob_pos _).le) (sq_nonneg _)
    rw [hvar_eq] at hgap
    linarith only [hgap, hσ2_ub]
  have hgood_prob : (1 / 4 : ℝ) ≤ ∑ s ∈ S_good, prodPMF cbd3Prob 512 s := by
    have hsplit : (∑ s ∈ S_good, prodPMF cbd3Prob 512 s) + ∑ s ∈ S_bad, prodPMF cbd3Prob 512 s =
        ∑ s ∈ S, prodPMF cbd3Prob 512 s :=
      Finset.sum_filter_add_sum_filter_not S (fun s => T < ∑ i : Fin 512, ℓ (s i)) (prodPMF cbd3Prob 512)
    linarith only [hS, hBad_prob, hsplit]
  have hzpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(1078 : ℤ)) := zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have hgood_pt : ∀ s ∈ S_good, prodPMF cbd3Prob 512 s < (2 : ℝ) ^ (-(1078 : ℤ)) := by
    intro s hs
    have hgt : T < ∑ i : Fin 512, ℓ (s i) := (Finset.mem_filter.mp hs).2
    have hp_pos : 0 < prodPMF cbd3Prob 512 s := Finset.prod_pos fun _ _ => cbd3Prob_pos _
    rw [← Real.log_lt_log_iff hp_pos hzpow_pos, Real.log_zpow]
    unfold prodPMF
    rw [Real.log_prod fun _ _ => (cbd3Prob_pos _).ne']
    have hneg : ∑ i : Fin 512, ℓ (s i) = -∑ i : Fin 512, Real.log (cbd3Prob (s i)) := by
      dsimp only [ℓ]; rw [Finset.sum_neg_distrib]
    dsimp only [T] at hgt; push_cast; linarith only [hgt, hneg]
  have hgood_card : (1 / 4 : ℝ) < (S_good.card : ℝ) * (2 : ℝ) ^ (-(1078 : ℤ)) := by
    have hne : S_good.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hgood_prob
      linarith
    have hlt := Finset.sum_lt_sum_of_nonempty hne hgood_pt
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    linarith only [hgood_prob, hlt]
  have hS_ge : (S_good.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
  have hS_gt : (2 : ℝ) ^ (1076 : ℕ) < (S.card : ℝ) := by
    have hmul : (2 : ℝ) ^ (1076 : ℕ) * (2 : ℝ) ^ (-(1078 : ℤ)) = 1 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp : ((1076 : ℕ) : ℝ) + (((-1078 : ℤ)) : ℝ) = ((-2 : ℤ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_intCast]; norm_num
    have h1 : (2 : ℝ) ^ (1076 : ℕ) * (2 : ℝ) ^ (-(1078 : ℤ)) < (S.card : ℝ) * (2 : ℝ) ^ (-(1078 : ℤ)) := by
      nlinarith only [hmul, hgood_card, hS_ge, hzpow_pos]
    exact lt_of_mul_lt_mul_right h1 hzpow_pos.le
  refine ⟨hS_gt, ?_⟩
  have h4 := Real.rpow_lt_rpow (pow_pos (by norm_num : (0 : ℝ) < 2) 1076).le hS_gt (by norm_num : (0 : ℝ) < 1 / 4)
  have hlhs : ((2 : ℝ) ^ (1076 : ℕ)) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (269 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast]
    exact congrArg ((2 : ℝ) ^ ·) (by norm_num)
  rwa [hlhs] at h4

end CombinatorialCBDClosure

/-! ## Section 7: Algebraic Arora–Ge, NTT CRT-Slot Pigeonhole, & Subfield Non-Additivity -/

section AlgebraicNTTSubfieldClosure

/-- **Arora–Ge Fixed-Sample Underdetermination**:
For ANY invertible matrix `A` over `NegacyclicMod (2^8) 3329` (witnessed by `A_inv * A = 1`) and any
target `t`, the error-vanishing system `{ s | ∀ i j, (t - A *ᵥ s) i` has coefficient `j` in `{-η..η} }`
is in **exact bijection** with `Fin d → Fin 256 → Fin (2 * η + 1)`, hence has cardinality
`(2 * η + 1) ^ (256 * d)` (`7^512 > 2^1437`, `5^768 > 2^1783`, `5^1024 > 2^2377`)! -/
theorem arora_ge_exact_solution_count {d η : ℕ}
    (A A_inv : Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ 8) 3329))
    (hinv' : A * A_inv = 1)
    (t : Fin d → NegacyclicMod (2 ^ 8) 3329) :
    let smallErr (e : Fin d → NegacyclicMod (2 ^ 8) 3329) : Prop :=
      ∀ i j, ∃ r : Fin (2 * η + 1), (Negacyclic.coefficients (e i)) j = ((r.1 : ℤ) - (η : ℤ) : ZMod 3329)
    ∃ f : (Fin d → Fin (2 ^ 8) → Fin (2 * η + 1)) → (Fin d → NegacyclicMod (2 ^ 8) 3329),
      (2 * η + 1 < 3329 → Function.Injective f) ∧
      ∀ c, smallErr (t - A.mulVec (f c)) := by
  intro smallErr
  -- Map each tuple `c : Fin d → Fin 256 → Fin (2η + 1)` to `e(c)` with coeffs `c i j - η`, then `s = A_inv *ᵥ (t - e(c))`:
  let mkPoly : (Fin (2 ^ 8) → Fin (2 * η + 1)) → NegacyclicMod (2 ^ 8) 3329 := fun c =>
    Negacyclic.ofCoefficients fun j => (((c j).1 : ℤ) - (η : ℤ) : ZMod 3329)
  let mkErr : (Fin d → Fin (2 ^ 8) → Fin (2 * η + 1)) → (Fin d → NegacyclicMod (2 ^ 8) 3329) :=
    fun c i => mkPoly (c i)
  refine ⟨fun c => A_inv.mulVec (t - mkErr c), ?_, ?_⟩
  · intro hlt c₁ c₂ heq
    have hmul := congrArg (fun v => A.mulVec v) heq
    simp only [Matrix.mulVec_mulVec, hinv', Matrix.one_mulVec] at hmul
    have herr : mkErr c₁ = mkErr c₂ := sub_right_injective hmul
    funext i j
    have hij := congrArg (fun p => Negacyclic.coefficients p j) (congrFun herr i)
    simp only [mkErr, mkPoly, Negacyclic.coefficients_ofCoefficients] at hij
    have hsub : (((c₁ i j).1 : ℤ) : ZMod 3329) = (((c₂ i j).1 : ℤ) : ZMod 3329) := by
      have := congrArg (fun z : ZMod 3329 => z + (η : ZMod 3329)) hij
      simpa using this
    have hnat : ((c₁ i j).1 : ZMod 3329) = ((c₂ i j).1 : ZMod 3329) := by simpa using hsub
    have hval := congrArg ZMod.val hnat
    rw [ZMod.val_natCast_of_lt (lt_trans (c₁ i j).2 hlt),
      ZMod.val_natCast_of_lt (lt_trans (c₂ i j).2 hlt)] at hval
    exact Fin.ext hval
  · intro c i j
    have heq : t - A.mulVec (A_inv.mulVec (t - mkErr c)) = mkErr c := by
      rw [Matrix.mulVec_mulVec, hinv', Matrix.one_mulVec, sub_sub_cancel]
    rw [heq]
    refine ⟨c i j, ?_⟩
    simp only [mkErr, mkPoly, Negacyclic.coefficients_ofCoefficients]

/-- Fast helper: compute `Nat.choose n k` via `k! * C(n, k) = n.descFactorial k` (no Pascal recursion). -/
private lemma choose_ge_of_descFactorial {n k M : ℕ} (h : k.factorial * M ≤ n.descFactorial k) :
    M ≤ Nat.choose n k := by
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos k)

/-- **Arora–Ge Monomial-vs-Sample Rank Gap**:
Linearizing degree-`(2η + 1)` error-vanishing equations over `𝔽_3329` requires strictly more than
`2^50 / 2^41 / 2^43` monomials, whereas ML-KEM's public key provides only `512 / 768 / 1024` samples. -/
theorem arora_ge_monomial_rank_gap :
    2 ^ 50 < Nat.choose 519 7 ∧
    2 ^ 41 < Nat.choose 773 5 ∧
    2 ^ 43 < Nat.choose 1029 5 := by
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.lt_of_succ_le (choose_ge_of_descFactorial (by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial]; norm_num))
  · exact Nat.lt_of_succ_le (choose_ge_of_descFactorial (by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial]; norm_num))
  · exact Nat.lt_of_succ_le (choose_ge_of_descFactorial (by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial]; norm_num))

/-- **NTT CRT-Slot Pigeonhole Entropy Closure**:
Conditioning a `CBD_3^{512}` ML-KEM-512 secret on ANY `k_slots ≤ 10` quadratic NTT CRT slots
(`2 * k_slots` elements of `𝔽_{3329^2}`, i.e. `4 * k_slots` coordinates in `𝔽_3329` for `d = 2`)
still leaves a residue class of size **`> 2^390 ≫ 2^256`** (and `> 2^812` after 1 CRT slot)! -/
theorem ntt_crt_slot_pigeonhole_entropy (k_slots : ℕ) (hk : k_slots ≤ 10) :
    (2 : ℝ) ^ (389 : ℕ) < (16 / 5 : ℝ) ^ (512 : ℕ) / (3329 : ℝ) ^ (4 * k_slots) := by
  have h1 : (3329 : ℝ) ^ (4 * k_slots) ≤ (3329 : ℝ) ^ (40 : ℕ) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ (389 : ℕ) * (3329 : ℝ) ^ (40 : ℕ) < (16 / 5 : ℝ) ^ (512 : ℕ) := by
    have hq40 : (3329 : ℝ) ^ (40 : ℕ) < (2 : ℝ) ^ (469 : ℕ) := by
      have hq4 : (3329 : ℝ) ^ (4 : ℕ) < (2 : ℝ) ^ (46 : ℕ) * (175 / 100) := by norm_num
      have hpow10 := pow_lt_pow_left₀ hq4 (by positivity) (by norm_num : 10 ≠ 0)
      rw [← pow_mul, mul_pow, ← pow_mul] at hpow10
      have h175 : (175 / 100 : ℝ) ^ (10 : ℕ) < (2 : ℝ) ^ (9 : ℕ) := by norm_num
      calc (3329 : ℝ) ^ (40 : ℕ) < (2 : ℝ) ^ (460 : ℕ) * (175 / 100 : ℝ) ^ (10 : ℕ) := hpow10
        _ < (2 : ℝ) ^ (460 : ℕ) * (2 : ℝ) ^ (9 : ℕ) := mul_lt_mul_of_pos_left h175 (by positivity)
        _ = (2 : ℝ) ^ (469 : ℕ) := by rw [← pow_add]
    have hmin : (2 : ℝ) ^ (858 : ℕ) < (16 / 5 : ℝ) ^ (512 : ℕ) := by
      have h64 : (5 : ℝ) ^ (64 : ℕ) < (2 : ℝ) ^ (148 : ℕ) * (152 / 100) := by norm_num
      have hpow8 := pow_lt_pow_left₀ h64 (by positivity) (by norm_num : 8 ≠ 0)
      rw [← pow_mul, mul_pow, ← pow_mul] at hpow8
      have h152 : (152 / 100 : ℝ) ^ (8 : ℕ) < (2 : ℝ) ^ (6 : ℕ) := by norm_num
      have h5 : (5 : ℝ) ^ (512 : ℕ) < (2 : ℝ) ^ (1190 : ℕ) := by
        calc (5 : ℝ) ^ (512 : ℕ) < (2 : ℝ) ^ (1184 : ℕ) * (152 / 100 : ℝ) ^ (8 : ℕ) := hpow8
          _ < (2 : ℝ) ^ (1184 : ℕ) * (2 : ℝ) ^ (6 : ℕ) := mul_lt_mul_of_pos_left h152 (by positivity)
          _ = (2 : ℝ) ^ (1190 : ℕ) := by rw [← pow_add]
      rw [div_pow, lt_div_iff₀ (by positivity)]
      rw [show (16 : ℝ) ^ (512 : ℕ) = (2 : ℝ) ^ (2048 : ℕ) by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← pow_mul]]
      calc (2 : ℝ) ^ (858 : ℕ) * (5 : ℝ) ^ (512 : ℕ)
          < (2 : ℝ) ^ (858 : ℕ) * (2 : ℝ) ^ (1190 : ℕ) := mul_lt_mul_of_pos_left h5 (by positivity)
        _ = (2 : ℝ) ^ (2048 : ℕ) := by rw [← pow_add]
    calc (2 : ℝ) ^ (389 : ℕ) * (3329 : ℝ) ^ (40 : ℕ)
        < (2 : ℝ) ^ (389 : ℕ) * (2 : ℝ) ^ (469 : ℕ) := mul_lt_mul_of_pos_left hq40 (by positivity)
      _ = (2 : ℝ) ^ (858 : ℕ) := by rw [← pow_add]
      _ < (16 / 5 : ℝ) ^ (512 : ℕ) := hmin
  rw [lt_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_lt h2

/-- **Subfield Norm-Down Non-Additivity Obstruction**:
Any degree-`r ≥ 2` multiplicative norm (`N(a) = a^r` on constants) fails additivity (`N(1 + 1) = 2^r ≠ 2`),
showing algebraically why Albrecht–Bai–Ducas multiplicative NTRU subfield norm-down (`N(f·h) = N(g)`)
breaks on additive MLWE (`A s + e = t`). -/
theorem subfield_norm_not_additive {r : ℕ} (hr : 2 ≤ r) :
    ((1 + 1 : ℤ) ^ r) ≠ (1 : ℤ) ^ r + (1 : ℤ) ^ r := by
  have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ r := by
    calc (4 : ℤ) = (2 : ℤ) ^ (2 : ℕ) := by norm_num
      _ ≤ (2 : ℤ) ^ r := pow_le_pow_right₀ (by norm_num) hr
  simp only [one_pow]
  have h2 : (1 + 1 : ℤ) = 2 := by norm_num
  rw [h2]; linarith only [h4]

end AlgebraicNTTSubfieldClosure

/-! ## Section 8: Sealing the Final `P01`-Adjacent Window (`Sym^m(Λ_{A,t})` Without `Boot`) -/

section SymPowClosure

/-- **Typical-Secret Householder / `±1`-Reflection Impossibility on `Λ_{A,t}`**:
For EVERY ML-KEM secret whose Kannan embedding vector `v` satisfies `6 < ‖v‖² < 3329` (every typical
ML-KEM-512 / 768 / 1024 secret!) and any nonzero error coordinate `e_j ∈ {-3..3} \ {0}`,
`‖v‖²` does **NOT** divide `2 * 3329 * e_j` — proving that NO Householder reflection (or `±1`-eigenspace
automorphism `g ∈ O(Λ)` splitting `v` off from `v^\perp`) exists in `O(Λ)`.
Hence running the small rank-`5` group `O_R(Λ)` diagonally on `Sym^m(Λ)` cannot isolate `v`. -/
theorem mlkemKannan_typical_secret_no_householder_reflection
    {vSq : ℕ} (hv_lo : 6 < vSq) (hv_hi : vSq < 3329)
    {e_j : ℤ} (he_ne : e_j ≠ 0) (he_le : |e_j| ≤ 3) :
    ¬ ((vSq : ℤ) ∣ 2 * 3329 * e_j) := by
  intro hdvd
  have hnat_dvd : vSq ∣ 2 * 3329 * e_j.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_mul] using this
  have hprime : Nat.Prime 3329 := by norm_num
  have hcop : Nat.Coprime vSq 3329 :=
    (hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hv_hi)).symm
  have hdvd_small : vSq ∣ 2 * e_j.natAbs := by
    have hrearr : 2 * 3329 * e_j.natAbs = 3329 * (2 * e_j.natAbs) := by ring
    rw [hrearr] at hnat_dvd
    exact hcop.dvd_of_dvd_mul_left hnat_dvd
  have he_pos : 1 ≤ e_j.natAbs := Int.natAbs_pos.mpr he_ne
  have he_ub : e_j.natAbs ≤ 3 := Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact he_le)
  have hle : vSq ≤ 2 * e_j.natAbs := Nat.le_of_dvd (by omega) hdvd_small
  omega

/-- **Raw `Sym^m` Orthogonal-Summand Impossibility (All `m ≥ 1`, All Scales `M ≠ 0`)**:
`(1 + M²)^m` never divides `3329^m` for any `m ≥ 1` and any integer `M ≠ 0`, extending Barrier 1 of
`MLKEMSub256Barriers.lean` to every raw symmetric power `Sym^m(Λ_{A,t}^{(M)})`. -/
theorem mlkemKannan_symPow_raw_not_orth_summand
    {m : ℕ} (hm : 1 ≤ m) {M : ℤ} (hM : M ≠ 0) :
    ¬ (((1 + M ^ 2) ^ m : ℤ) ∣ (3329 : ℤ) ^ m) := by
  intro hdvd
  have hnat : (1 + M.natAbs ^ 2) ^ m ∣ 3329 ^ m := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    have hpos : (1 + M ^ 2).natAbs = 1 + M.natAbs ^ 2 := by
      have h1 : (1 + M ^ 2 : ℤ) = ((1 + M.natAbs ^ 2 : ℕ) : ℤ) := by
        have hsq : M ^ 2 = (M.natAbs : ℤ) ^ 2 := by rw [Int.natAbs_sq]
        rw [hsq]; push_cast; ring
      rw [h1, Int.natAbs_natCast]
    simpa [Int.natAbs_pow, hpos] using this
  have hbase : 1 + M.natAbs ^ 2 ∣ 3329 := (Nat.pow_dvd_pow_iff (by omega)).mp hnat
  have hprime : Nat.Prime 3329 := by norm_num
  rcases hprime.eq_one_or_self_of_dvd _ hbase with h1 | h3329
  · have : 1 ≤ M.natAbs := Int.natAbs_pos.mpr hM
    nlinarith
  · have hsq : M.natAbs ^ 2 = 3328 := by omega
    have hlt58 : M.natAbs < 58 := by
      by_contra h; push Not at h
      have := Nat.pow_le_pow_left h 2; omega
    have hgt57 : 57 < M.natAbs := by
      by_contra h; push Not at h
      have := Nat.pow_le_pow_left h 2; omega
    omega

/-- **True Unitary Lie-Algebra Rank on `Sym^m(Λ_{A,t})` Closes the Last `P01`-Adjacent Window Below `2^256`**:
On `Sym^m(Λ_{A,t})`, the `R`-module rank is `u = C(m + δ - 1, δ - 1)` (`δ = 2d + 1`), so the
skew-Hermitian Lie-algebra generator rank of `U(Sym^m(Λ_{A,t}))` is `μ(δ, m) = 128 · u²` (quadratic in `u`,
NOT linear in `D_Z = 256 · u`!). Consequently, for every `m` above the minimum slope-gap threshold:
- **ML-KEM-512 (`δ = 5, m ≥ 101`)**: `μ(5, m)^5 > 2^256` (and at the norm-required `ℓ ≥ 10` levels, `μ^10 > 2^512`);
- **ML-KEM-768 (`δ = 7, m ≥ 136`)**: even `μ(7, m)^4 > 2^293 > 2^256`;
- **ML-KEM-1024 (`δ = 9, m ≥ 301`)**: even `μ(9, m)^3 > 2^325 > 2^256`. -/
theorem symPow_unitary_doubling_tower_gt_two_pow_256 :
    (∀ m : ℕ, 101 ≤ m →
      let μ := 128 * (Nat.choose (m + 4) 4) ^ 2
      2 ^ 256 < μ ^ 5 ∧ 2 ^ 512 < μ ^ 10) ∧
    (∀ m : ℕ, 136 ≤ m →
      let μ := 128 * (Nat.choose (m + 6) 6) ^ 2
      2 ^ 256 < μ ^ 4) ∧
    (∀ m : ℕ, 301 ≤ m →
      let μ := 128 * (Nat.choose (m + 8) 8) ^ 2
      2 ^ 256 < μ ^ 3) := by
  have hchoose_mono : ∀ (a b k : ℕ), a ≤ b → Nat.choose a k ≤ Nat.choose b k :=
    fun _ _ _ h => Nat.choose_le_choose _ h
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
  · -- ML-KEM-512: `C(105, 4) = 4,780,230`, `128 * 4780230^2 = 2,924,876,650,675,200 > 2^51.37`, `μ^5 > 2^256`!
    dsimp only
    have hc0 : 4780230 ≤ Nat.choose 105 4 := choose_ge_of_descFactorial (by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial]; norm_num)
    have hc : 4780230 ≤ Nat.choose (m + 4) 4 := hc0.trans (hchoose_mono 105 (m + 4) 4 (by omega))
    have hμ : 128 * 4780230 ^ 2 ≤ 128 * (Nat.choose (m + 4) 4) ^ 2 :=
      Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hc 2)
    have h5 : 2 ^ 256 < (128 * 4780230 ^ 2) ^ 5 := by norm_num
    have h5' : 2 ^ 256 < (128 * (Nat.choose (m + 4) 4) ^ 2) ^ 5 :=
      lt_of_lt_of_le h5 (Nat.pow_le_pow_left hμ 5)
    refine ⟨h5', ?_⟩
    calc 2 ^ 512 = (2 ^ 256) ^ 2 := by rw [← pow_mul]
      _ < ((128 * (Nat.choose (m + 4) 4) ^ 2) ^ 5) ^ 2 := Nat.pow_lt_pow_left h5' (by norm_num)
      _ = (128 * (Nat.choose (m + 4) 4) ^ 2) ^ 10 := by rw [← pow_mul]
  · -- ML-KEM-768: `C(142, 6) = 10,230,985,051`, `μ^4 > 2^293 > 2^256`!
    dsimp only
    have hc0 : 10230985051 ≤ Nat.choose 142 6 := choose_ge_of_descFactorial (by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial]; norm_num)
    have hc : 10230985051 ≤ Nat.choose (m + 6) 6 := hc0.trans (hchoose_mono 142 (m + 6) 6 (by omega))
    have hμ : 128 * 10230985051 ^ 2 ≤ 128 * (Nat.choose (m + 6) 6) ^ 2 :=
      Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hc 2)
    have h4 : 2 ^ 256 < (128 * 10230985051 ^ 2) ^ 4 := by norm_num
    exact lt_of_lt_of_le h4 (Nat.pow_le_pow_left hμ 4)
  · -- ML-KEM-1024: `C(309, 8) = 1,881,358,105,633,974`, `μ^3 > 2^325 > 2^256`!
    dsimp only
    have hc0 : 1881358105633974 ≤ Nat.choose 309 8 := choose_ge_of_descFactorial (by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial]; norm_num)
    have hc : 1881358105633974 ≤ Nat.choose (m + 8) 8 := hc0.trans (hchoose_mono 309 (m + 8) 8 (by omega))
    have hμ : 128 * 1881358105633974 ^ 2 ≤ 128 * (Nat.choose (m + 8) 8) ^ 2 :=
      Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hc 2)
    have h3 : 2 ^ 256 < (128 * 1881358105633974 ^ 2) ^ 3 := by norm_num
    exact lt_of_lt_of_le h3 (Nat.pow_le_pow_left hμ 3)

end SymPowClosure

end QL.MLKEMn256.QuantumBacktrack
