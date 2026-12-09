import QL.MLKEMn256.QuantumBacktrack.SlideReductionProfile
import QL.MLKEMn256.QuantumBacktrack.SlideReductionAlgo

/-!
# ML-KEM-512 Lattice Reduction + Montanaro Quantum Backtracking: `< 2^256` Threshold & Unconditional All-`β` Lower Bounds

This module proves **both sides** of the `< 2^256` threshold for ML-KEM-512 (`N = 1024, q = 3329, R = √1785`)
with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and standard axioms
`[propext, Classical.choice, Quot.sound]` only:

- **Sections 1–4 (Unconditional Reduction, `θ₃` Cover & Walk Analysis)**:
  1. Direct Jacobi `θ₃` bounds (`theta3_le_two_term_geo`, `theta3_functional`, `theta3_le_dual_1001`).
  2. Blichfeldt `gammaB` extended to `1 ≤ k ≤ 896` (`lam_one_sq_le_gammaB_896`) and `BlockDualHKZOracle`
     lifted from `DualSVPOracleUpTo F 896 (1/256)`.
  3. 2-Block Overlapping Dual-HKZ-896 (`A = [0..895]`, `B = [128..1023]`, `ε = 1/256`, `δ = 1/10`)
     unconditionally terminates in **`≤ 172` block calls (`≤ 154,112` Dual-SVP calls)** and certifies
     `θ₃` cover **`≤ 2^432`** (`overlapDualHKZ896Reduce_spec`).
  4. Montanaro search (`mlkem512_montanaro_theta3_lt_two_pow_256`) unconditionally uses `s = 231` phase
     qubits (`M = 2^231`, `error ≤ 1/3`) and `13 · 2^251` raw walk steps (`< 2^253` binary-split).

- **Section 5 (Conditional `< 2^256` Threshold Theorem)**:
  - `mlkem512_full_reduction_and_montanaro_lt_two_pow_256`: **conditional** on a `≤ 896`-dim Dual-SVP
    oracle of per-call cost `T_SVP ≤ 2^238` (matching heuristic quantum sieving), total steps are `< 2^256`.

- **Section 6 (100% Unconditional All-`β` Lower Bounds — Why the Conditional Cannot Be Discharged by Known Provable SVP)**:
  - `theta3_cover_ge_gaussian_volume`: universal `τ`-independent lower bound on `θ₃` covers.
  - `exists_shift_card_enumNode_ge_ball_vol`: exact Blichfeldt/Lebesgue lower bound on the **actual**
    Babai enumeration tree cardinality `Fintype.card S.EnumNode ≥ Vol(B_k(R)) / ∏_{tail} b_i`.
  - `mlkem512_blichfeldt_zshape_lower_bound_all_beta`: across **every** blocksize `β ∈ [2, 1024]`
    (no hardcoded `β`!), under the canonical `q`-ary Z-shape Blichfeldt slope `s_B(β)`,
    `max (√|EnumNode|, 2^(β/2)) > 2^256` (ruling out `< 2^256` for every `≥ 2^(β/2)` SVP solver).
  - `mlkem512_minkowski_hlawka_zshape_lower_bound_all_beta`: even under the sharpest possible
    Minkowski–Hlawka / Gaussian-Heuristic slope `s_MH(β)`, across **every** `β ∈ [2, 1024]`,
    both `max (√|EnumNode|, 2^β) > 2^256` (provable classical ADRS) and
    `max (√|EnumNode|, β^(β/(4e))) > 2^256` (provable zero-QRAM quantum enumeration).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical BigOperators InnerProductSpace ComplexConjugate ENNReal

namespace QL.MLKEMn256.QuantumBacktrack

open QL QL.Euclid QL.MLWE Finset Real Submodule
open InnerProductSpace (gramSchmidt gramSchmidt_ne_zero)

/-! ## Section 1: Exact `θ₃` Enumeration Bound & Tight Two-Regime Majorants -/

section Theta3Bounds

/-- Product monotonicity for nonnegative real-valued functions on a `Finset`. -/
private lemma real_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hfs (hfa.trans hfga)

/-- `θ₃(a) ≥ 1` for every `a > 0` (from the `n = 0` term). -/
theorem one_le_theta3 {a : ℝ} (ha : 0 < a) : 1 ≤ theta3 a := by
  unfold theta3
  have hle : Real.exp (-a * ((0 : ℤ) : ℝ) ^ 2) ≤ ∑' n : ℤ, Real.exp (-a * (n : ℝ) ^ 2) :=
    (summable_exp_neg_mul_int_sq ha).le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)
  simpa using hle

/-- `θ₃(a)` is antitone on `(0, ∞)`: `0 < a ≤ b → θ₃(b) ≤ θ₃(a)`. -/
theorem theta3_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : theta3 b ≤ theta3 a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  unfold theta3
  exact (summable_exp_neg_mul_int_sq hb).tsum_le_tsum
    (fun n => Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (n : ℝ)]))
    (summable_exp_neg_mul_int_sq ha)

/-- Global `θ₃` tree-size bound for any `BabaiSystem N` and any `τ > 0`:
`|EnumNode S| ≤ (N + 1) · exp(τ R²) · ∏_{i < N} θ₃(τ b_i²)`. -/
theorem BabaiSystem.card_enumNode_le_theta3 {N : ℕ} (S : BabaiSystem N) {τ : ℝ} (hτ : 0 < τ) :
    (Fintype.card S.EnumNode : ℝ) ≤
      ((N + 1 : ℕ) : ℝ) *
        (Real.exp (τ * S.R ^ 2) * ∏ i : Fin N, theta3 (τ * (S.b i) ^ 2)) := by
  rw [S.card_enumNode_eq, Nat.cast_sum]
  calc
    ∑ d : Fin (N + 1), ((S.enumLevel d.1 (Nat.le_of_lt_succ d.2)).card : ℝ)
        ≤ ∑ _d : Fin (N + 1),
            (Real.exp (τ * S.R ^ 2) * ∏ i : Fin N, theta3 (τ * (S.b i) ^ 2)) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hlev := S.card_enumLevel_le_chernoff (Nat.le_of_lt_succ d.2) hτ
          refine hlev.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
          -- Extend product from `Fin d.1` to `Fin N` using `1 ≤ theta3`.
          have hcast_eq : ∏ i : Fin d.1, theta3 (τ * (S.b ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ d.2)⟩) ^ 2) =
              ∏ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < d.1), theta3 (τ * (S.b j) ^ 2) := by
            refine Finset.prod_bij (fun i _ => ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ d.2)⟩)
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
              (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
              (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)
          rw [hcast_eq]
          let s := Finset.univ.filter (fun j : Fin N => j.1 < d.1)
          have hprod_split : ∏ j : Fin N, theta3 (τ * (S.b j) ^ 2) =
              (∏ j ∈ s, theta3 (τ * (S.b j) ^ 2)) * ∏ j ∈ Finset.univ \ s, theta3 (τ * (S.b j) ^ 2) := by
            rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ s)]
          have hs_nn : 0 ≤ ∏ j ∈ s, theta3 (τ * (S.b j) ^ 2) :=
            Finset.prod_nonneg fun j _ => (theta3_pos (mul_pos hτ (sq_pos_of_pos (S.hb j)))).le
          have hc_ge1 : 1 ≤ ∏ j ∈ Finset.univ \ s, theta3 (τ * (S.b j) ^ 2) := by
            calc (1 : ℝ) = ∏ _j ∈ Finset.univ \ s, (1 : ℝ) := Finset.prod_const_one.symm
              _ ≤ ∏ j ∈ Finset.univ \ s, theta3 (τ * (S.b j) ^ 2) :=
                  real_prod_le_prod (fun _ _ => zero_le_one) fun j _ =>
                    one_le_theta3 (mul_pos hτ (sq_pos_of_pos (S.hb j)))
          change ∏ j ∈ s, theta3 (τ * (S.b j) ^ 2) ≤ ∏ j : Fin N, theta3 (τ * (S.b j) ^ 2)
          rw [hprod_split]
          nlinarith
    _ = ((N + 1 : ℕ) : ℝ) * (Real.exp (τ * S.R ^ 2) * ∏ i : Fin N, theta3 (τ * (S.b i) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Exact split of `θ₃(a)` into `1 + 2 ∑_{n : ℕ} exp(-a (n + 1)²)`. -/
private lemma theta3_eq_one_add_two_tsum_nat {a : ℝ} (ha : 0 < a) :
    theta3 a = 1 + 2 * ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  let f : ℤ → ℝ := fun n => Real.exp (-a * (n : ℝ) ^ 2)
  have hs : Summable f := summable_exp_neg_mul_int_sq ha
  have hnat0 : Summable (fun n : ℕ => f (n : ℤ)) := hs.comp_injective Int.ofNat_injective
  have hneg0 : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    hs.comp_injective (fun m n h => by omega)
  have hsplit : ∑' n : ℤ, f n = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (-((n : ℤ) + 1)) :=
    tsum_of_nat_of_neg_add_one hnat0 hneg0
  have hnat_split : ∑' n : ℕ, f (n : ℤ) = f 0 + ∑' n : ℕ, f (((n + 1 : ℕ) : ℤ)) :=
    hnat0.tsum_eq_zero_add
  have hsymm : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f (((n + 1 : ℕ) : ℤ)) := by
    refine tsum_congr fun n => ?_
    dsimp only [f]; congr 1; push_cast; ring
  have hpos_eq : (∑' n : ℕ, f (((n + 1 : ℕ) : ℤ))) =
      ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    refine tsum_congr fun n => ?_
    dsimp only [f]; push_cast; rfl
  have hf0 : f 0 = 1 := by simp [f]
  change ∑' n : ℤ, f n = _
  rw [hsplit, hnat_split, hsymm, hpos_eq, hf0]
  ring

/-- **Two-Term Geometric Upper Bound on `θ₃(a)`** (for any `a > 0`):
`θ₃(a) ≤ 1 + 2 · (exp(-a) + exp(-4a) / (1 - exp(-5a)))`. -/
theorem theta3_le_two_term_geo {a : ℝ} (ha : 0 < a) :
    theta3 a ≤ 1 + 2 * (Real.exp (-a) + Real.exp (-4 * a) / (1 - Real.exp (-5 * a))) := by
  rw [theta3_eq_one_add_two_tsum_nat ha]
  have hnat : Summable (fun n : ℕ => Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    have := (summable_exp_neg_mul_int_sq ha).comp_injective
      (fun m n (h : ((m + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ)) => by omega)
    simpa [Function.comp_def] using this
  rw [hnat.tsum_eq_zero_add]
  have h0 : Real.exp (-a * ((0 + 1 : ℕ) : ℝ) ^ 2) = Real.exp (-a) := by simp
  rw [h0]
  have hr_lt : Real.exp (-5 * a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeo_sum : Summable (fun m : ℕ => Real.exp (-4 * a) * (Real.exp (-5 * a)) ^ m) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _
  have htail : Summable (fun m : ℕ => Real.exp (-a * (((m + 1) + 1 : ℕ) : ℝ) ^ 2)) :=
    hnat.comp_injective Nat.succ_injective
  have hle : ∑' m : ℕ, Real.exp (-a * (((m + 1) + 1 : ℕ) : ℝ) ^ 2) ≤
      Real.exp (-4 * a) / (1 - Real.exp (-5 * a)) := by
    have hstep : ∀ m : ℕ, Real.exp (-a * (((m + 1) + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-4 * a) * (Real.exp (-5 * a)) ^ m := fun m => by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hm_sq : (4 : ℝ) + 5 * (m : ℝ) ≤ ((m : ℝ) + 2) ^ 2 := by
        have hnat_sq : 4 + 5 * m ≤ (m + 2) ^ 2 := by
          rcases m with _ | m
          · norm_num
          · nlinarith
        exact_mod_cast hnat_sq
      have hcast : (((m + 1) + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      nlinarith
    calc ∑' m : ℕ, Real.exp (-a * (((m + 1) + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑' m : ℕ, Real.exp (-4 * a) * (Real.exp (-5 * a)) ^ m := htail.tsum_le_tsum hstep hgeo_sum
      _ = Real.exp (-4 * a) * ∑' m : ℕ, (Real.exp (-5 * a)) ^ m := tsum_mul_left
      _ = Real.exp (-4 * a) / (1 - Real.exp (-5 * a)) := by
            rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt, div_eq_mul_inv]
  linarith

/-- **Jacobi Functional Equation for `θ₃`**: `θ₃(a) = √(π / a) · θ₃(π² / a)` for all `a > 0`. -/
theorem theta3_functional {a : ℝ} (ha : 0 < a) :
    theta3 a = Real.sqrt (Real.pi / a) * theta3 (Real.pi ^ 2 / a) := by
  have hpoisson := Real.tsum_exp_neg_mul_int_sq (div_pos ha Real.pi_pos)
  have h1 : theta3 a = ∑' n : ℤ, Real.exp (-Real.pi * (a / Real.pi) * (n : ℝ) ^ 2) := by
    unfold theta3; refine tsum_congr fun n => ?_; congr 1; field_simp [Real.pi_pos.ne']
  have h2 : theta3 (Real.pi ^ 2 / a) = ∑' n : ℤ, Real.exp (-Real.pi / (a / Real.pi) * (n : ℝ) ^ 2) := by
    unfold theta3; refine tsum_congr fun n => ?_; congr 1; field_simp [ha.ne', Real.pi_pos.ne']
  have hsqrt : 1 / (a / Real.pi) ^ (1 / 2 : ℝ) = Real.sqrt (Real.pi / a) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div ha.le, Real.sqrt_div Real.pi_nonneg, one_div_div]
  rw [h1, hpoisson, h2, hsqrt]

/-- **Dual Tail Upper Bound on `θ₃(a)`** (for `0 < a ≤ 1`):
`θ₃(a) ≤ (1001 / 1000) · √(π / a)`. -/
theorem theta3_le_dual_1001 {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    theta3 a ≤ (1001 / 1000 : ℝ) * Real.sqrt (Real.pi / a) := by
  rw [theta3_functional ha, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 / a := by
    have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    rw [le_div_iff₀ ha]; nlinarith
  have hth_anti : theta3 (Real.pi ^ 2 / a) ≤ theta3 9 := theta3_anti (by norm_num) hpi2
  have hth9 : theta3 9 ≤ 1 + 2 * (Real.exp (-9) + Real.exp (-36) / (1 - Real.exp (-45))) := by
    simpa [show (-4 : ℝ) * 9 = -36 by norm_num, show (-5 : ℝ) * 9 = -45 by norm_num] using
      theta3_le_two_term_geo (by norm_num : (0 : ℝ) < 9)
  have he9 : Real.exp 9 ≥ (27 / 10 : ℝ) ^ 9 := by
    have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (27 / 10 : ℝ) ^ 9 ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) he1 9
      _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp_neg9 : Real.exp (-9) ≤ 1 / 7000 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [show (7000 : ℝ) ≤ (27 / 10 : ℝ) ^ 9 by norm_num])
  have hexp_neg36 : Real.exp (-36) ≤ Real.exp (-9) := Real.exp_le_exp.mpr (by norm_num)
  have hexp_neg45 : Real.exp (-45) ≤ 1 / 2 := by
    have : Real.exp (-45) ≤ Real.exp (-9) := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hdiv : Real.exp (-36) / (1 - Real.exp (-45)) ≤ 1 / 3500 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- Elementary cubic upper bound on `log(1 + x)` for all `x ≥ 0`:
`log(1 + x) ≤ x - x² / 2 + x³ / 3`. -/
theorem log_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let g : ℝ → ℝ := fun t => (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub (by fun_prop) ?_
      exact ContinuousOn.log (by fun_prop) (fun t ht => by linarith [Set.mem_Ici.mp ht])
    · intro t ht
      have ht_nn : (0 : ℝ) ≤ t := interior_subset ht
      have ht0 : (0 : ℝ) < 1 + t := by linarith
      exact (((differentiableAt_id.sub ((differentiableAt_id.pow 2).div_const 2)).add
        ((differentiableAt_id.pow 3).div_const 3)).sub
        ((differentiableAt_const 1 |>.add differentiableAt_id).log ht0.ne')).differentiableWithinAt
    · intro t ht
      have ht_pos : 0 ≤ t := interior_subset ht
      have ht1 : (0 : ℝ) < 1 + t := by linarith
      have hd : HasDerivAt g (1 - t + t ^ 2 - 1 / (1 + t)) t := by
        have h1 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t := by
          have ha := hasDerivAt_id t
          have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
            simpa [mul_comm] using ((hasDerivAt_pow 2 t).div_const 2)
          have hc : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
            simpa [mul_comm] using ((hasDerivAt_pow 3 t).div_const 3)
          exact (ha.sub hb).add hc
        have h2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log ht1.ne'
        exact h1.sub h2
      rw [hd.deriv]
      have hsimp : 1 - t + t ^ 2 - 1 / (1 + t) = t ^ 3 / (1 + t) := by
        field_simp [ht1.ne']; ring
      rw [hsimp]
      exact div_nonneg (pow_nonneg ht_pos 3) ht1.le
  have h0 := hmono (Set.self_mem_Ici) hx hx
  dsimp only [g] at h0
  simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0
  linarith

end Theta3Bounds

/-! ## Section 2: Blichfeldt `gammaB` up to `k ≤ 896` & General `DualSVPOracleUpTo` -/

section Blichfeldt896

/-- Extend `blichfeldt_poly_le_pow` to `1 ≤ k ≤ 896` (`(1 + 24/81)^81 ≈ 1.49e9 > 8.13e8`). -/
private lemma blichfeldt_poly_le_pow_896 (k : ℕ) (hk1 : 1 ≤ k) (hk896 : k ≤ 896) :
    (9 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ 2 * (k : ℝ) ≤ (1 + 24 / (k : ℝ)) ^ k := by
  have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → (1 + 24 / (a : ℝ)) ^ a ≤ (1 + 24 / (b : ℝ)) ^ b := by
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
      rw [pow_succ']
      push_cast
      rw [← one_mul ((1 + 24 / (m : ℝ)) ^ m), ← le_div_iff₀ hpos_den, mul_div_assoc, ← div_pow, hfrac]
      have hmul_ge : 1 ≤ (1 + 24 / ((m : ℝ) + 1)) * (1 - (m : ℝ) * (24 / (((m : ℝ) + 1) * ((m : ℝ) + 24)))) := by
        have hident : (1 + 24 / ((m : ℝ) + 1)) *
            (1 - (m : ℝ) * (24 / (((m : ℝ) + 1) * ((m : ℝ) + 24)))) - 1 =
            576 / (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 24)) := by field_simp; ring
        have hpos576 : 0 ≤ 576 / (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 24)) := by positivity
        linarith
      exact hmul_ge.trans (mul_le_mul_of_nonneg_left hstep (by positivity))
  by_cases hk4 : k ≤ 4
  · interval_cases k <;> norm_num
  · by_cases hk16 : k ≤ 16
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
      · have hL : (9 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ 2 * (k : ℝ) ≤ (9 / 2 : ℝ) * (1 + 896 / 2) ^ 2 * 896 := by
          have hk_le : (k : ℝ) ≤ 896 := by exact_mod_cast hk896
          nlinarith
        have hR : (1 + 24 / (81 : ℝ)) ^ 81 ≤ (1 + 24 / (k : ℝ)) ^ k := by
          simpa using hmono 81 k (by omega) (by omega)
        linarith [show (9 / 2 : ℝ) * (1 + 896 / 2) ^ 2 * 896 ≤ (1 + 24 / (81 : ℝ)) ^ 81 by norm_num]

/-- Blichfeldt's Hermite constant is bounded above by `gammaB k = (k + 24) / (π · e)` for all `1 ≤ k ≤ 896`. -/
theorem gamma_blichfeldt_le_gammaB_896 (k : ℕ) (hk1 : 1 ≤ k) (hk896 : k ≤ 896) :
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
  have hcoef_eq : ((1 + (k : ℝ) / 2) * (3 * Real.sqrt ((k : ℝ) / 2))) ^ (2 / (k : ℝ)) =
      ((9 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ 2 * (k : ℝ)) ^ (1 / (k : ℝ)) := by
    have hsq : ((1 + (k : ℝ) / 2) * (3 * Real.sqrt ((k : ℝ) / 2))) ^ 2 =
        (9 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ 2 * (k : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [show (2 : ℝ) / k = (2 : ℝ) * (1 / k) by ring, Real.rpow_mul (by positivity),
      Real.rpow_two, hsq]
  rw [hcoef_eq] at hpow
  have hpoly := blichfeldt_poly_le_pow_896 k hk1 hk896
  have hrpow_poly : ((9 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ 2 * (k : ℝ)) ^ (1 / (k : ℝ)) ≤
      1 + 24 / (k : ℝ) := by
    calc ((9 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ 2 * (k : ℝ)) ^ (1 / (k : ℝ))
        ≤ ((1 + 24 / (k : ℝ)) ^ k) ^ (1 / (k : ℝ)) := Real.rpow_le_rpow (by positivity) hpoly (by positivity)
      _ = ((1 + 24 / (k : ℝ)) ^ (k : ℝ)) ^ (1 / (k : ℝ)) := by rw [Real.rpow_natCast]
      _ = 1 + 24 / (k : ℝ) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  have hmul : (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ (2 / (k : ℝ)) ≤
      (2 / Real.pi) * ((1 + 24 / (k : ℝ)) * ((k : ℝ) / (2 * Real.exp 1))) := by
    refine mul_le_mul_of_nonneg_left (hpow.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right hrpow_poly (by positivity)
  have hident : (2 / Real.pi) * ((1 + 24 / (k : ℝ)) * ((k : ℝ) / (2 * Real.exp 1))) = gammaB k := by
    unfold gammaB
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp
  linarith

/-- Blichfeldt's bound `λ₁(X)² ≤ gammaB(rk X) · covol(X)^(2 / rk X)` for all `1 ≤ rk X ≤ 896`. -/
theorem lam_one_sq_le_gammaB_896 {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {X : Submodule ℤ F} (hX : IsDiscreteLattice X)
    (h1 : 1 ≤ latticeRank X) (h896 : latticeRank X ≤ 896) :
    (successiveMinimum X 1) ^ 2 ≤
      gammaB (latticeRank X) * (covolume X) ^ (2 / (latticeRank X : ℝ)) :=
  (lam_one_sq_le_blichfeldt hX h1).trans
    (mul_le_mul_of_nonneg_right (gamma_blichfeldt_le_gammaB_896 _ h1 h896)
      (Real.rpow_nonneg hX.covol_pos.le _))

/-- Step inequality for `(1 + ε)`-Dual-HKZ blocks of length `len ≤ 896`. -/
theorem dualHKZ_step_ineq_896 {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {N : ℕ} {b : Fin N → F} {X : Submodule ℤ F} (hb : IsBasis b X)
    {a len : ℕ} (hlen : a + len ≤ N) (hlen896 : len ≤ 896) {ε : ℝ} (hε : 0 ≤ ε)
    (hdual : IsBlockDualHKZ b a len hlen ε) {m : ℕ} (hm : m < len) :
    2 * Real.log ‖gramSchmidt ℝ b ⟨a + m, by omega⟩‖ ≥
      (2 * Real.log (covolume (flag b (a + m + 1))) - 2 * Real.log (covolume (flag b a))) /
        ((m + 1 : ℕ) : ℝ) - lgB ε (m + 1) := by
  have hblk := projBlock_rank_covol hb (i := a) (j := a + m + 1) (by omega) (by omega)
  have hLat := hblk.1
  have hrk : latticeRank (projBlock b a (a + m + 1)) = m + 1 := by omega
  have hcov : covolume (projBlock b a (a + m + 1)) = covolume (flag b (a + m + 1)) / covolume (flag b a) :=
    hblk.2.2
  have hD_lat : IsDiscreteLattice (dual (projBlock b a (a + m + 1))) := hLat.isLat_dual
  have hD_rk : latticeRank (dual (projBlock b a (a + m + 1))) = m + 1 := by rw [hLat.rk_dual, hrk]
  have hD_cov : covolume (dual (projBlock b a (a + m + 1))) = (covolume (projBlock b a (a + m + 1)))⁻¹ :=
    eq_inv_of_mul_eq_one_left hLat.covol_dual
  have hB := lam_one_sq_le_gammaB_896 hD_lat (by omega) (by omega)
  rw [hD_rk, hD_cov] at hB
  have hgs_pos : 0 < ‖gramSchmidt ℝ b ⟨a + m, by omega⟩‖ :=
    norm_pos_iff.mpr (gramSchmidt_ne_zero _ hb.indep)
  have hcov_pos : 0 < covolume (projBlock b a (a + m + 1)) := hLat.covol_pos
  have hfa_pos : 0 < covolume (flag b a) := (flag_rank_covol hb (by omega : a ≤ N)).1.covol_pos
  have hfam_pos : 0 < covolume (flag b (a + m + 1)) := (flag_rank_covol hb (by omega : a + m + 1 ≤ N)).1.covol_pos
  have hlam_nn : 0 ≤ successiveMinimum (dual (projBlock b a (a + m + 1))) 1 := lam_nonneg _ 1
  have hsq : (1 / ‖gramSchmidt ℝ b ⟨a + m, by omega⟩‖) ^ 2 ≤
      (1 + ε) ^ 2 * gammaB (m + 1) * (covolume (projBlock b a (a + m + 1)))⁻¹ ^ (2 / ((m + 1 : ℕ) : ℝ)) := by
    calc (1 / ‖gramSchmidt ℝ b ⟨a + m, by omega⟩‖) ^ 2
        ≤ ((1 + ε) * successiveMinimum (dual (projBlock b a (a + m + 1))) 1) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hdual m hm) 2
      _ = (1 + ε) ^ 2 * (successiveMinimum (dual (projBlock b a (a + m + 1))) 1) ^ 2 := mul_pow _ _ 2
      _ ≤ (1 + ε) ^ 2 * (gammaB (m + 1) * (covolume (projBlock b a (a + m + 1)))⁻¹ ^ (2 / ((m + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hB (sq_nonneg _)
      _ = (1 + ε) ^ 2 * gammaB (m + 1) * (covolume (projBlock b a (a + m + 1)))⁻¹ ^ (2 / ((m + 1 : ℕ) : ℝ)) := by ring
  have hlog := Real.log_le_log (by positivity) hsq
  have hlhs : Real.log ((1 / ‖gramSchmidt ℝ b ⟨a + m, by omega⟩‖) ^ 2) =
      -2 * Real.log ‖gramSchmidt ℝ b ⟨a + m, by omega⟩‖ := by
    rw [Real.log_pow, one_div, Real.log_inv]; ring
  have hrhs : Real.log ((1 + ε) ^ 2 * gammaB (m + 1) *
        (covolume (projBlock b a (a + m + 1)))⁻¹ ^ (2 / ((m + 1 : ℕ) : ℝ))) =
      lgB ε (m + 1) - (2 * Real.log (covolume (flag b (a + m + 1))) - 2 * Real.log (covolume (flag b a))) /
        ((m + 1 : ℕ) : ℝ) := by
    have h1e_pos : 0 < (1 + ε) ^ 2 := sq_pos_of_pos (by linarith)
    have hmul_ne : (1 + ε) ^ 2 * gammaB (m + 1) ≠ 0 := (mul_pos h1e_pos (gammaB_pos (m + 1))).ne'
    have hrpow_ne : (covolume (projBlock b a (a + m + 1)))⁻¹ ^ (2 / ((m + 1 : ℕ) : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos (inv_pos.mpr hcov_pos) _).ne'
    rw [Real.log_mul hmul_ne hrpow_ne,
      Real.log_mul h1e_pos.ne' (gammaB_pos (m + 1)).ne',
      Real.log_pow, Real.log_rpow (inv_pos.mpr hcov_pos), Real.log_inv, hcov,
      Real.log_div hfam_pos.ne' hfa_pos.ne']
    unfold lgB; push_cast; ring
  rw [hlhs, hrhs] at hlog
  linarith

/-- Telescoping excess inequality for `(1 + ε)`-Dual-HKZ blocks of length `len ≤ 896`. -/
theorem dualHKZ_excess_telescope_896 {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {N : ℕ} {b : Fin N → F} {X : Submodule ℤ F} (hb : IsBasis b X)
    {a len : ℕ} (hlen : a + len ≤ N) (hlen896 : len ≤ 896) {ε : ℝ} (hε : 0 ≤ ε)
    (hdual : IsBlockDualHKZ b a len hlen ε) (M : ℝ)
    {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ len) :
    let g := fun r => 2 * Real.log (covolume (flag b r)) - (r : ℝ) * M
    (g (a + s) - g a) / (s : ℝ) ≤
      (g (a + t) - g a) / (t : ℝ) + ∑ j ∈ Finset.Icc (s + 1) t, lgB ε j / ((j - 1 : ℕ) : ℝ) := by
  intro g
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hsk : s = k + 1
    · subst hsk
      have hemp : Finset.Icc ((k + 1) + 1) (k + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, add_zero]
    · have hsk_le : s ≤ k := by omega
      have hih := ih hsk_le (by omega)
      have hstep := dualHKZ_step_ineq_896 hb hlen hlen896 hε hdual (m := k) (by omega)
      have hcov_k := (flag_rank_covol hb (by omega : a + k ≤ N)).2.2.2
      have hcov_k1 := (flag_rank_covol hb (by omega : a + k + 1 ≤ N)).2.2.2
      have hprod_split : covolume (flag b (a + k + 1)) =
          covolume (flag b (a + k)) * ‖gramSchmidt ℝ b ⟨a + k, by omega⟩‖ := by
        rw [hcov_k, hcov_k1, Fin.prod_univ_castSucc]; rfl
      have hfk_pos : 0 < covolume (flag b (a + k)) := (flag_rank_covol hb (by omega : a + k ≤ N)).1.covol_pos
      have hgs_pos : 0 < ‖gramSchmidt ℝ b ⟨a + k, by omega⟩‖ :=
        norm_pos_iff.mpr (gramSchmidt_ne_zero _ hb.indep)
      have hlog_split : 2 * Real.log (covolume (flag b (a + k + 1))) - 2 * Real.log (covolume (flag b (a + k))) =
          2 * Real.log ‖gramSchmidt ℝ b ⟨a + k, by omega⟩‖ := by
        rw [hprod_split, Real.log_mul hfk_pos.ne' hgs_pos.ne']; ring
      have havg_step : (g (a + k) - g a) / (k : ℝ) ≤
          (g (a + (k + 1)) - g a) / ((k + 1 : ℕ) : ℝ) + lgB ε (k + 1) / ((k : ℕ) : ℝ) := by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hga_eq : g (a + (k + 1)) - g (a + k) = 2 * Real.log ‖gramSchmidt ℝ b ⟨a + k, by omega⟩‖ - M := by
          dsimp only [g]
          rw [show a + (k + 1) = a + k + 1 by omega]
          push_cast; linarith
        have hga_diff : (g (a + (k + 1)) - g a) / ((k + 1 : ℕ) : ℝ) =
            (2 * Real.log (covolume (flag b (a + k + 1))) - 2 * Real.log (covolume (flag b a))) /
              ((k + 1 : ℕ) : ℝ) - M := by
          dsimp only [g]
          rw [show a + (k + 1) = a + k + 1 by omega]
          push_cast; field_simp [hk1_pos.ne']; ring
        have hstep' : (g (a + (k + 1)) - g a) / ((k + 1 : ℕ) : ℝ) - lgB ε (k + 1) ≤
            g (a + (k + 1)) - g (a + k) := by linarith
        have hsub : g (a + k) - g a = (g (a + (k + 1)) - g a) - (g (a + (k + 1)) - g (a + k)) := by ring
        have hmul : (k : ℝ) * ((g (a + (k + 1)) - g a) / ((k + 1 : ℕ) : ℝ)) + lgB ε (k + 1) ≥
            g (a + k) - g a := by
          have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          have h1 : g (a + (k + 1)) - g a = ((k : ℝ) + 1) * ((g (a + (k + 1)) - g a) / ((k + 1 : ℕ) : ℝ)) := by
            rw [← hk1_cast, mul_div_cancel₀ _ hk1_pos.ne']
          linarith
        rw [div_le_iff₀ hk_pos]
        have hcancel : ((g (a + (k + 1)) - g a) / ((k + 1 : ℕ) : ℝ) + lgB ε (k + 1) / (k : ℝ)) * (k : ℝ) =
            (k : ℝ) * ((g (a + (k + 1)) - g a) / ((k + 1 : ℕ) : ℝ)) + lgB ε (k + 1) := by
          field_simp [hk_pos.ne']
        linarith
      have hIcc : Finset.Icc (s + 1) (k + 1) = insert (k + 1) (Finset.Icc (s + 1) k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc (s + 1) k := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hsub_nat : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by simp
      rw [hsub_nat]
      linarith

/-- Parameterized `(1 + ε)`-Dual-SVP oracle for any discrete lattice of rank `1 ≤ rk P ≤ B`. -/
structure DualSVPOracleUpTo (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (B : ℕ) (ε : ℝ) where
  solve : ∀ (P : Submodule ℤ F), IsDiscreteLattice P → 1 ≤ latticeRank P → latticeRank P ≤ B → F
  prim : ∀ (P : Submodule ℤ F) (hP : IsDiscreteLattice P) (h1 : 1 ≤ latticeRank P) (hB : latticeRank P ≤ B),
    IsPrim (dual P) (solve P hP h1 hB)
  short : ∀ (P : Submodule ℤ F) (hP : IsDiscreteLattice P) (h1 : 1 ≤ latticeRank P) (hB : latticeRank P ≤ B),
    ‖solve P hP h1 hB‖ ≤ (1 + ε) * successiveMinimum (dual P) 1

/-- Construct a `(1 + ε)`-Dual-HKZ basis of any discrete lattice `P` of rank `k ≤ B` using `k` calls
to `DualSVPOracleUpTo F B ε`. -/
theorem exists_dualHKZ_basis_of_oracleUpTo {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {B : ℕ} {ε : ℝ} (O : DualSVPOracleUpTo F B ε) :
    ∀ (k : ℕ), k ≤ B → ∀ (P : Submodule ℤ F), IsDiscreteLattice P → latticeRank P = k →
      ∃ q : Fin k → F, IsBasis q P ∧ IsBlockDualHKZ q 0 k (by omega) ε := by
  intro k
  induction k with
  | zero =>
    intro _ P hP hrk
    refine ⟨Fin.elim0, ?_, fun m hm => nomatch hm⟩
    rw [hP.rk_eq_zero_iff.mp hrk]
    exact ⟨linearIndependent_empty_type, by simp [spannedLattice]⟩
  | succ m ih =>
    intro hk P hP hrk
    let y : F := O.solve P hP (by omega) (by omega)
    have hy_prim : IsPrim (dual P) y := O.prim P hP (by omega) (by omega)
    have hy_short : ‖y‖ ≤ (1 + ε) * successiveMinimum (dual P) 1 := O.short P hP (by omega) (by omega)
    have hsat : IsSaturated (hyper P y) P := isSat_hyper P y
    have hH_lat : IsDiscreteLattice (hyper P y) := hP.mono hsat.le
    have hq_lat : IsDiscreteLattice (quotientLattice (hyper P y) P) := hsat.isLat_along hP
    have hdual_q : dual (quotientLattice (hyper P y) P) = ℤ ∙ y := hy_prim.dual_along_hyper hP
    have hy_ne : y ≠ 0 := hy_prim.1
    have hrk_q : latticeRank (quotientLattice (hyper P y) P) = 1 := by
      rw [← hq_lat.rk_dual, hdual_q]; exact (isBasis_single hy_ne).latticeRank_eq
    have hrk_H : latticeRank (hyper P y) = m := by
      have := hsat.rk_along_add hP; rw [hrk_q] at this; omega
    have hq_eq : quotientLattice (hyper P y) P = ℤ ∙ (‖y‖ ^ 2)⁻¹ • y := by
      rw [← hq_lat.dual_dual, hdual_q, dual_span_singleton hy_ne]
    rcases mem_along.mp (hq_eq.symm ▸ Submodule.mem_span_singleton_self _) with ⟨x, hxP, hx_proj⟩
    have hproj_norm : ‖projAlong (hyper P y) x‖ = 1 / ‖y‖ := by
      rw [hx_proj, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      field_simp
    obtain ⟨q0, hq0_basis, hq0_dual⟩ := ih (by omega) (hyper P y) hH_lat hrk_H
    let q : Fin (m + 1) → F := Fin.snoc q0 x
    have hq_basis : IsBasis q P := by
      have hq_append : q = Fin.append q0 ![x] := by
        ext i; refine Fin.lastCases ?_ ?_ i
        · simp [q, Fin.append, Fin.addCases]
        · intro j; simp [q, Fin.append, Fin.addCases]
      have hproj_ne : projAlong (hyper P y) x ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hproj_norm
        have : (0 : ℝ) < 1 / ‖y‖ := one_div_pos.mpr (norm_pos_iff.mpr hy_ne)
        linarith
      have hsing : IsBasis (projAlong (hyper P y) ∘ ![x]) (quotientLattice (hyper P y) P) := by
        rw [hq_eq, ← hx_proj]
        have hcomp : (projAlong (hyper P y) ∘ ![x]) = ![projAlong (hyper P y) x] := by ext i; fin_cases i; rfl
        rw [hcomp]; exact isBasis_single hproj_ne
      rw [hq_append]
      exact (hq0_basis.append hsat (fun i => by fin_cases i; exact hxP) hsing).1
    refine ⟨q, hq_basis, fun j hj => ?_⟩
    by_cases hjm : j < m
    · have hgs_eq : gramSchmidt ℝ q ⟨0 + j, by omega⟩ = gramSchmidt ℝ q0 ⟨0 + j, by omega⟩ := by
        have hcast : q ∘ Fin.castLE (Nat.le_succ m) = q0 := by ext t; simp [q, Fin.snoc, t.2]; congr 1
        have h := gramSchmidtVector_castLE q (Nat.le_succ m) ⟨0 + j, by omega⟩
        rw [hcast] at h; exact h.symm
      have hflag_eq : ∀ r : ℕ, r ≤ m → flag q r = flag q0 r := fun r hr => by
        rw [flag_eq_spannedLattice q (by omega), flag_eq_spannedLattice q0 hr]
        congr 1; ext t; have ht : t.1 < m := lt_of_lt_of_le t.2 hr; simp [q, Fin.snoc, ht]; congr 1
      have hblk_eq : projBlock q 0 (0 + j + 1) = projBlock q0 0 (0 + j + 1) := by
        unfold projBlock; rw [hflag_eq 0 (by omega), hflag_eq (0 + j + 1) (by omega)]
      rw [hgs_eq, hblk_eq]; exact hq0_dual j hjm
    · have hjm_eq : j = m := by omega
      subst j
      have hflag_m : flag q m = hyper P y := by
        rw [flag_eq_spannedLattice q (Nat.le_succ m)]
        have hcast : q ∘ Fin.castLE (Nat.le_succ m) = q0 := by ext t; simp [q, Fin.snoc, t.2]; congr 1
        rw [hcast, hq0_basis.spannedLattice_eq]
      have hflag_m1 : flag q (m + 1) = P := by
        rw [flag_eq_spannedLattice q le_rfl]; exact hq_basis.spannedLattice_eq
      have hblk_top : projBlock q 0 (0 + m + 1) = P := by
        unfold projBlock
        have hf0 : flag q 0 = ⊥ := by rw [flag_eq_spannedLattice q (Nat.zero_le _)]; simp [spannedLattice]
        simp only [Nat.zero_add, hf0, hflag_m1, along_bot]
      have hgs_top : gramSchmidt ℝ q ⟨0 + m, by omega⟩ = projAlong (hyper P y) x := by
        have hfin : (⟨0 + m, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (Nat.zero_add m)
        rw [hfin, gramSchmidtVector_eq_along_flag q ⟨m, by omega⟩]
        change projAlong (flag q m) (q ⟨m, by omega⟩) = projAlong (hyper P y) x
        rw [hflag_m, show q ⟨m, by omega⟩ = x by simp [q, Fin.snoc]]
      rw [hgs_top, hproj_norm, hblk_top, one_div_one_div]; exact hy_short

/-- Lift a `DualSVPOracleUpTo F B ε` into a `BlockDualHKZOracle` on any block of length `len ≤ B`. -/
noncomputable def blockDualHKZOracle_of_dualSVPOracleUpTo {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X : Submodule ℤ F}
    {a len B : ℕ} (hlen : a + len ≤ 1024) (hlenB : len ≤ B) {ε : ℝ}
    (O : DualSVPOracleUpTo F B ε) : BlockDualHKZOracle X a len hlen ε := by
  have hexists : ∀ (b : Fin 1024 → F) (hb : IsBasis b X),
      ∃ b' : Fin 1024 → F, IsBasis b' X ∧
        (∀ i : Fin 1024, i.1 < a ∨ a + len ≤ i.1 → b' i = b i) ∧
        flag b' (a + len) = flag b (a + len) ∧
        IsBlockDualHKZ b' a len hlen ε := by
    intro b hb
    have hblk := projBlock_rank_covol hb (i := a) (j := a + len) (by omega) hlen
    obtain ⟨q, hq_basis, hq_dual⟩ := exists_dualHKZ_basis_of_oracleUpTo O len hlenB
      (projBlock b a (a + len)) hblk.1 (by omega)
    have hlift : ∀ j : Fin len, ∃ v ∈ flag b (a + len), projAlong (flag b a) v = q j :=
      fun j => mem_along.mp (hq_basis.mem j)
    choose c hc_mem hc_proj using hlift
    let b' : Fin 1024 → F := fun i =>
      if h1 : a ≤ i.1 then if h2 : i.1 < a + len then c ⟨i.1 - a, by omega⟩ else b i else b i
    have hout : ∀ i : Fin 1024, i.1 < a ∨ a + len ≤ i.1 → b' i = b i := by
      intro i hi; dsimp only [b']; rcases hi with h | h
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
      rw [flag_eq_spannedLattice b (by omega)]; exact (hb.isSat_take (by omega)).1
    have hcomp_eq : projAlong (flag b a) ∘ c = q := funext hc_proj
    have happ := (hba.append hsat_a hc_mem (hcomp_eq.symm ▸ hq_basis)).1
    have hprefix_eq : b' ∘ Fin.castLE hlen = Fin.append (b ∘ Fin.castLE (by omega : a ≤ 1024)) c := by
      ext i; simp only [Function.comp_apply, Fin.append, Fin.addCases, b']
      by_cases hlt : i.1 < a
      · simp [hlt, not_le.mpr hlt]; rfl
      · have hge : a ≤ i.1 := not_lt.mp hlt; have hlt2 : i.1 < a + len := i.2
        simp [hlt, hge, hlt2]; rfl
    have hflag_al : flag b' (a + len) = flag b (a + len) := by
      rw [flag_eq_spannedLattice b' hlen, hprefix_eq, happ.spannedLattice_eq]
    have hflag_a : flag b' a = flag b a := by
      rw [flag_eq_spannedLattice b' (by omega), flag_eq_spannedLattice b (by omega)]
      congr 1; ext t; exact hout _ (Or.inl t.2)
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
        exact (hbSum_eq ▸ hb.comp_equiv eTot).along hba_al
      have hba'_al : IsBasis (b' ∘ Fin.castLE hlen) (flag b (a + len)) := by rw [hprefix_eq]; exact happ
      have hfull_app := (hba'_al.append hfal.2.1 hsuf_mem hsuf_quot).1
      have hcomp_b' : Fin.append (b' ∘ Fin.castLE hlen) suf ∘ finCongr (by omega : 1024 = a + len + (1024 - (a + len))) = b' := by
        ext i; simp only [Function.comp_apply, finCongr_apply, Fin.append, Fin.addCases, suf]
        by_cases hlt : i.1 < a + len
        · simp [hlt]; rfl
        · have hge : a + len ≤ i.1 := not_lt.mp hlt
          have hi_eq : (⟨a + len + (i.1 - (a + len)), by omega⟩ : Fin 1024) = i :=
            Fin.ext (Nat.add_sub_of_le hge)
          simp [hlt, hi_eq, hout i (Or.inr hge)]
      rw [← hcomp_b']; exact hfull_app.comp_equiv (finCongr (by omega))
    have hred : IsBlockDualHKZ b' a len hlen ε := by
      intro m hm
      have hb'_in : ∀ (k : ℕ) (hk : a ≤ k) (hk2 : k < a + len),
          b' ⟨k, by omega⟩ = c ⟨k - a, by omega⟩ := fun k hk hk2 => by simp only [b', hk, hk2, ↓reduceDIte]
      have hproj_flag : ∀ r : ℕ, r ≤ len → quotientLattice (flag b' a) (flag b' (a + r)) = flag q r := by
        intro r hr
        refine le_antisymm ?_ ?_
        · intro y hy; obtain ⟨v, hv, rfl⟩ := mem_along.mp hy
          rw [flag_eq_spannedLattice b' (by omega : a + r ≤ 1024)] at hv
          rw [flag_eq_spannedLattice q hr]
          refine Submodule.span_induction ?_ (by simp)
            (fun x z _ _ hx hz => by rw [map_add]; exact add_mem hx hz)
            (fun s x _ hx => by rw [map_zsmul]; exact Submodule.smul_mem _ s hx) hv
          rintro _ ⟨t, rfl⟩
          by_cases hta : t.1 < a
          · have hmem_a : b' (Fin.castLE (by omega) t) ∈ flag b' a := by
              rw [flag_eq_spannedLattice b' (by omega)]; exact Submodule.subset_span ⟨⟨t.1, hta⟩, rfl⟩
            rw [Function.comp_apply, projAlong_of_mem hmem_a]; exact zero_mem _
          · have hge : a ≤ t.1 := not_lt.mp hta; have hlt : t.1 < a + len := by omega
            have hfin : Fin.castLE (by omega : a + r ≤ 1024) t = ⟨t.1, by omega⟩ := rfl
            rw [Function.comp_apply, hfin, hflag_a, hb'_in t.1 hge hlt, hc_proj]
            exact Submodule.subset_span ⟨⟨t.1 - a, by omega⟩, rfl⟩
        · rw [flag_eq_spannedLattice q hr]
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨t, rfl⟩
          refine mem_along.mpr ⟨b' ⟨a + t.1, by omega⟩, ?_, ?_⟩
          · rw [flag_eq_spannedLattice b' (by omega : a + r ≤ 1024)]
            exact Submodule.subset_span ⟨⟨a + t.1, by omega⟩, rfl⟩
          · rw [hflag_a, hb'_in (a + t.1) (Nat.le_add_right a t.1) (by omega), hc_proj]
            congr 1; exact Fin.ext (by simp)
      have hblk_eq : projBlock b' a (a + m + 1) = projBlock q 0 (0 + m + 1) := by
        unfold projBlock
        have hf0 : flag q 0 = ⊥ := by rw [flag_eq_spannedLattice q (Nat.zero_le _)]; simp [spannedLattice]
        simp only [Nat.zero_add, hf0, along_bot]
        rw [show a + m + 1 = a + (m + 1) by omega]; exact hproj_flag (m + 1) (by omega)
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
      rw [hgs_eq, hblk_eq]; exact hq_dual m hm
    exact ⟨b', hb'_basis, hout, hflag_al, hred⟩
  exact
    { update := fun b hb => Classical.choose (hexists b hb)
      isBasis := fun b hb => (Classical.choose_spec (hexists b hb)).1
      outside := fun b hb => (Classical.choose_spec (hexists b hb)).2.1
      preserves_flag := fun b hb => (Classical.choose_spec (hexists b hb)).2.2.1
      reduced := fun b hb => (Classical.choose_spec (hexists b hb)).2.2.2 }

end Blichfeldt896

/-! ## Section 3: Exact Rational Certificate (`≤ 2^432` `θ₃` Cover on Dual-HKZ-896) -/

section Sub256Certificate

/-- 5-term exponential lower bound helper: for `k ≤ x`, `exp(x) ≥ (27182818283 / 10^10)^k * (1 + r + r²/2 + r³/6 + r⁴/24)`
where `r = x - k ≥ 0`. -/
private lemma exp_lower_five {x : ℝ} (k : ℕ) (hk : (k : ℝ) ≤ x) :
    (27182818283 / 10000000000 : ℝ) ^ k *
      (1 + (x - k) + (x - k) ^ 2 / 2 + (x - k) ^ 3 / 6 + (x - k) ^ 4 / 24) ≤ Real.exp x := by
  have hr : 0 ≤ x - (k : ℝ) := sub_nonneg.mpr hk
  have hek : (27182818283 / 10000000000 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    have h1 : (27182818283 / 10000000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (27182818283 / 10000000000 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h1 k
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have her : 1 + (x - k) + (x - k) ^ 2 / 2 + (x - k) ^ 3 / 6 + (x - k) ^ 4 / 24 ≤ Real.exp (x - k) := by
    have hsum := Real.sum_le_exp_of_nonneg hr 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hsplit : Real.exp x = Real.exp (k : ℝ) * Real.exp (x - k) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  exact mul_le_mul hek her (by positivity) (Real.exp_pos _).le

/-- Exact harmonic-interval upper bound: for `2 ≤ lo ≤ hi`, `∑_{j ∈ Icc lo hi} 1 / (j - 1) ≤ log((hi - 1) / (lo - 2))`. -/
private lemma sum_inv_sub_one_le_log (lo hi : ℕ) (hlo : 3 ≤ lo) (hle : lo ≤ hi) :
    ∑ j ∈ Finset.Icc lo hi, (1 : ℝ) / ((j - 1 : ℕ) : ℝ) ≤
      Real.log (((hi - 1 : ℕ) : ℝ) / ((lo - 2 : ℕ) : ℝ)) := by
  have hstep : ∀ j : ℕ, 3 ≤ j → (1 : ℝ) / ((j - 1 : ℕ) : ℝ) ≤
      Real.log ((j - 1 : ℕ) : ℝ) - Real.log ((j - 2 : ℕ) : ℝ) := by
    intro j hj
    have hpos1 : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos2 : (0 : ℝ) < ((j - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : ((j - 1 : ℕ) : ℝ) - ((j - 2 : ℕ) : ℝ) = 1 := by
      have : j - 1 = (j - 2) + 1 := by omega
      rw [this]; push_cast; ring
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
    rw [Real.log_div hpos2.ne' hpos1.ne'] at hlog
    have hdiv : ((j - 2 : ℕ) : ℝ) / ((j - 1 : ℕ) : ℝ) - 1 = -(1 / ((j - 1 : ℕ) : ℝ)) := by
      field_simp [hpos1.ne']; linarith
    linarith
  have hsum_le : ∑ j ∈ Finset.Icc lo hi, (1 : ℝ) / ((j - 1 : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.Icc lo hi, (Real.log ((j - 1 : ℕ) : ℝ) - Real.log ((j - 2 : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun j hj => hstep j (by have := (Finset.mem_Icc.mp hj).1; omega)
  have htel : ∀ m : ℕ, lo ≤ m →
      ∑ j ∈ Finset.Icc lo m, (Real.log ((j - 1 : ℕ) : ℝ) - Real.log ((j - 2 : ℕ) : ℝ)) =
        Real.log ((m - 1 : ℕ) : ℝ) - Real.log ((lo - 2 : ℕ) : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hlm : lo = m + 1
      · subst hlm; simp
      · have hIcc : Finset.Icc lo (m + 1) = insert (m + 1) (Finset.Icc lo m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih (by omega)]
        have h1 : m + 1 - 2 = m - 1 := by omega
        rw [h1]; ring
  have hpos_lo : (0 : ℝ) < ((lo - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos_hi : (0 : ℝ) < ((hi - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.log_div hpos_hi.ne' hpos_lo.ne']
  exact hsum_le.trans_eq (htel hi hle)

/-- Helper: upper bound `log x` via `2^p * 3^q3` using `log(x / ref) ≤ x / ref - 1`. -/
private lemma log_le_of_ref {x ref Lref : ℝ} (hx : 0 < x) (href : 0 < ref)
    (hL : Real.log ref ≤ Lref) : Real.log x ≤ Lref + (x / ref - 1) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx href)
  rw [Real.log_div hx.ne' href.ne'] at h
  linarith

/-- Core log constants (`ln 3`, `ln π`, `M_lo`, `log 3329`, `g_1024`) for the sub-`2^256` certificate. -/
private lemma sub256_core_logs :
    (1.098604 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1.098621 ∧
    (1.143646 : ℝ) ≤ Real.log Real.pi ∧ Real.log Real.pi ≤ 1.145821 ∧
    (8.02874 : ℝ) ≤ mlkem512M ∧ Real.log (3329 : ℝ) ≤ 8.11376 ∧
    2 * Real.log ((3329 : ℝ) ^ (512 : ℕ)) - 1024 * mlkem512M ≤ 87.1 := by
  have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  -- Tight `ln 3` from `3^12 / 2^19 = 531441 / 524288`:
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
    have h1 : Real.log (3.1415 : ℝ) ≤ Real.log Real.pi := Real.log_le_log (by norm_num) hpi_lo.le
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 3.1415)
    rw [Real.log_div (by norm_num) (by norm_num)] at h2
    linarith only [h1, h2, hln3_lo]
  have hlnpi_hi : Real.log Real.pi ≤ 1.145821 := by
    have h1 : Real.log Real.pi ≤ Real.log (3.1416 : ℝ) := Real.log_le_log Real.pi_pos hpi_hi.le
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3.1416 / 3)
    rw [Real.log_div (by norm_num) (by norm_num)] at h2
    linarith only [h1, h2, hln3_hi]
  have h3072 : Real.log (3072 : ℝ) = 10 * Real.log 2 + Real.log 3 := by
    rw [show (3072 : ℝ) = (2 : ℝ) ^ (10 : ℕ) * 3 by norm_num,
      Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
  have hM_lo : (8.02874 : ℝ) ≤ mlkem512M := by
    have hsq : ((1311 / 1000 : ℝ) * Real.sqrt 1785) ^ 2 = (1311 / 1000 : ℝ) ^ 2 * 1785 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hMeq : mlkem512M = Real.log ((1311 / 1000 : ℝ) ^ 2 * 1785) := by
      unfold mlkem512M; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, hsq]
    rw [hMeq]
    have hrat_pos : (0 : ℝ) < (1311 / 1000 : ℝ) ^ 2 * 1785 := by norm_num
    have hdiv := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 3072) hrat_pos)
    have hnum : 3072 / ((1311 / 1000 : ℝ) ^ 2 * 1785) - 1 ≤ 0.001332 := by norm_num
    rw [Real.log_div (by norm_num) hrat_pos.ne'] at hdiv
    linarith only [h3072, hdiv, hnum, hln2_lo, hln3_lo]
  have hlog3329 : Real.log (3329 : ℝ) ≤ 8.11376 := by
    have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3329 / 3072)
    rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
    linarith only [h3072, hdiv, hln2_hi, hln3_hi]
  refine ⟨hln3_lo, hln3_hi, hlnpi_lo, hlnpi_hi, hM_lo, hlog3329, ?_⟩
  rw [Real.log_pow]; push_cast; linarith only [hlog3329, hM_lo]

/-- Helper to bound `lgB (1/256) k` from a single `2^p * 3^q` reference. -/
private lemma lgB256_le_of_ref (k : ℕ) {ref Lref : ℝ} (href : 0 < ref)
    (hL : Real.log ref ≤ Lref) :
    lgB (1 / 256) k ≤ (1 / 128 : ℝ) + (Lref + (((k : ℝ) + 24) / ref - 1)) - 1.143646 - 1 := by
  have hcore := sub256_core_logs
  unfold lgB gammaB
  have h1 : 2 * Real.log (1 + 1 / 256 : ℝ) ≤ 1 / 128 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 256)
    linarith
  have h2 : Real.log (((k : ℝ) + 24) / (Real.pi * Real.exp 1)) =
      Real.log ((k : ℝ) + 24) - Real.log Real.pi - 1 := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]; ring
  have h3 := log_le_of_ref (x := (k : ℝ) + 24) (by positivity) href hL
  linarith [hcore.2.2.1]

/-- All 17 certified upper bounds on `lgB (1/256) k` used by the `H₁`/`H₂` and `θ₃` certificates. -/
private lemma sub256_lgB_bounds :
    lgB (1 / 256) 128 ≤ 2.8896 ∧ lgB (1 / 256) 160 ≤ 3.0801 ∧ lgB (1 / 256) 192 ≤ 3.2408 ∧
    lgB (1 / 256) 256 ≤ 3.4994 ∧ lgB (1 / 256) 320 ≤ 3.7049 ∧ lgB (1 / 256) 384 ≤ 3.8774 ∧
    lgB (1 / 256) 416 ≤ 3.9516 ∧ lgB (1 / 256) 480 ≤ 4.0869 ∧ lgB (1 / 256) 544 ≤ 4.2065 ∧
    lgB (1 / 256) 560 ≤ 4.2342 ∧ lgB (1 / 256) 640 ≤ 4.3629 ∧ lgB (1 / 256) 704 ≤ 4.4559 ∧
    lgB (1 / 256) 720 ≤ 4.4768 ∧ lgB (1 / 256) 800 ≤ 4.5809 ∧ lgB (1 / 256) 832 ≤ 4.6184 ∧
    lgB (1 / 256) 864 ≤ 4.6535 ∧ lgB (1 / 256) 896 ≤ 4.6887 := by
  have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  obtain ⟨hln3_lo, hln3_hi, _⟩ := sub256_core_logs
  have hlog2p3q : ∀ (p : ℕ) (q : ℕ), Real.log ((2 : ℝ) ^ p * (3 : ℝ) ^ q) ≤
      (p : ℝ) * 0.6931471808 + (q : ℝ) * 1.098621 := fun p q => by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; nlinarith
  have hlog2p3m : ∀ (p : ℕ) (q : ℕ), Real.log ((2 : ℝ) ^ p / (3 : ℝ) ^ q) ≤
      (p : ℝ) * 0.6931471808 - (q : ℝ) * 1.098604 := fun p q => by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (lgB256_le_of_ref 128 (ref := (2 : ℝ) ^ 4 * (3 : ℝ) ^ 2) (by positivity) (hlog2p3q 4 2)).trans (by norm_num)
  · exact (lgB256_le_of_ref 160 (ref := (2 : ℝ) ^ 6 * (3 : ℝ) ^ 1) (by positivity) (hlog2p3q 6 1)).trans (by norm_num)
  · exact (lgB256_le_of_ref 192 (ref := (2 : ℝ) ^ 11 / (3 : ℝ) ^ 2) (by positivity) (hlog2p3m 11 2)).trans (by norm_num)
  · exact (lgB256_le_of_ref 256 (ref := (2 : ℝ) ^ 5 * (3 : ℝ) ^ 2) (by positivity) (hlog2p3q 5 2)).trans (by norm_num)
  · exact (lgB256_le_of_ref 320 (ref := (2 : ℝ) ^ 10 / (3 : ℝ) ^ 1) (by positivity) (hlog2p3m 10 1)).trans (by norm_num)
  · exact (lgB256_le_of_ref 384 (ref := (2 : ℝ) ^ 7 * (3 : ℝ) ^ 1) (by positivity) (hlog2p3q 7 1)).trans (by norm_num)
  · exact (lgB256_le_of_ref 416 (ref := (2 : ℝ) ^ 12 / (3 : ℝ) ^ 2) (by positivity) (hlog2p3m 12 2)).trans (by norm_num)
  · exact (lgB256_le_of_ref 480 (ref := (2 : ℝ) ^ 9 * (3 : ℝ) ^ 0) (by positivity) (hlog2p3q 9 0)).trans (by norm_num)
  · exact (lgB256_le_of_ref 544 (ref := (2 : ℝ) ^ 6 * (3 : ℝ) ^ 2) (by positivity) (hlog2p3q 6 2)).trans (by norm_num)
  · exact (lgB256_le_of_ref 560 (ref := (2 : ℝ) ^ 6 * (3 : ℝ) ^ 2) (by positivity) (hlog2p3q 6 2)).trans (by norm_num)
  · exact (lgB256_le_of_ref 640 (ref := (2 : ℝ) ^ 11 / (3 : ℝ) ^ 1) (by positivity) (hlog2p3m 11 1)).trans (by norm_num)
  · exact (lgB256_le_of_ref 704 (ref := (2 : ℝ) ^ 8 * (3 : ℝ) ^ 1) (by positivity) (hlog2p3q 8 1)).trans (by norm_num)
  · exact (lgB256_le_of_ref 720 (ref := (2 : ℝ) ^ 8 * (3 : ℝ) ^ 1) (by positivity) (hlog2p3q 8 1)).trans (by norm_num)
  · exact (lgB256_le_of_ref 800 (ref := (2 : ℝ) ^ 8 * (3 : ℝ) ^ 1) (by positivity) (hlog2p3q 8 1)).trans (by norm_num)
  · exact (lgB256_le_of_ref 832 (ref := (2 : ℝ) ^ 13 / (3 : ℝ) ^ 2) (by positivity) (hlog2p3m 13 2)).trans (by norm_num)
  · exact (lgB256_le_of_ref 864 (ref := (2 : ℝ) ^ 13 / (3 : ℝ) ^ 2) (by positivity) (hlog2p3m 13 2)).trans (by norm_num)
  · exact (lgB256_le_of_ref 896 (ref := (2 : ℝ) ^ 13 / (3 : ℝ) ^ 2) (by positivity) (hlog2p3m 13 2)).trans (by norm_num)

/-- Harmonic sums for 2-Block Overlapping Dual-HKZ-896 (`a = 128, β = 896, ε = 1/256`). -/
noncomputable def sub256H1 : ℝ := ∑ j ∈ Finset.Icc 129 896, lgB (1 / 256) j / ((j - 1 : ℕ) : ℝ)
noncomputable def sub256H2 : ℝ := ∑ j ∈ Finset.Icc 769 896, lgB (1 / 256) j / ((j - 1 : ℕ) : ℝ)

/-- Helper: bound a single chunk `∑_{j ∈ Icc lo hi} lgB (1/256) j / (j - 1) ≤ c_lg * c_log`. -/
private lemma harmonic_chunk_le (lo hi : ℕ) (hlo : 3 ≤ lo) (hle : lo ≤ hi)
    {c_lg c_log : ℝ} (hlg : lgB (1 / 256) hi ≤ c_lg) (hlg_nn : 0 ≤ c_lg)
    (hlog : Real.log (((hi - 1 : ℕ) : ℝ) / ((lo - 2 : ℕ) : ℝ)) ≤ c_log) :
    ∑ j ∈ Finset.Icc lo hi, lgB (1 / 256) j / ((j - 1 : ℕ) : ℝ) ≤ c_lg * c_log := by
  have h1 : ∑ j ∈ Finset.Icc lo hi, lgB (1 / 256) j / ((j - 1 : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.Icc lo hi, c_lg * ((1 : ℝ) / ((j - 1 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_hi : j ≤ hi := (Finset.mem_Icc.mp hj).2
    have hmono : lgB (1 / 256) j ≤ lgB (1 / 256) hi := by
      unfold lgB
      have := Real.log_le_log (gammaB_pos j) (gammaB_strictMono.monotone hj_hi)
      linarith
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (hmono.trans hlg) (Nat.cast_nonneg _)
  rw [← Finset.mul_sum] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left ((sum_inv_sub_one_le_log lo hi hlo hle).trans hlog) hlg_nn)

/-- Certified upper bounds `sub256H1 ≤ 7.594` and `sub256H2 ≤ 0.727`. -/
private lemma sub256_harmonic_bounds : sub256H1 ≤ 7.594 ∧ sub256H2 ≤ 0.727 := by
  have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  obtain ⟨hln3_lo, hln3_hi, _⟩ := sub256_core_logs
  obtain ⟨_, h160, h192, h256, h320, _, h416, _, h544, _, _, h704, _, h800, h832, _, h896⟩ := sub256_lgB_bounds
  -- Two tiny reference log bounds: `log(4/3)` and `log(9/8)`:
  have hlog_4_3 : Real.log (4 / 3 : ℝ) ≤ 2 * 0.6931471808 - 1.098604 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith only [hln2_hi, hln3_lo]
  have hlog_9_8 : Real.log (9 / 8 : ℝ) ≤ 2 * 1.098621 - 3 * 0.6931471803 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num,
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
    push_cast; linarith only [hln3_hi, hln2_lo]
  have hIcc_split : ∀ (f : ℕ → ℝ) (a b c : ℕ), a ≤ b → b < c →
      ∑ j ∈ Finset.Icc a c, f j = (∑ j ∈ Finset.Icc a b, f j) + ∑ j ∈ Finset.Icc (b + 1) c, f j := by
    intro f a b c hab hbc
    rw [← Finset.sum_union]
    · congr 1; ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_Icc] at hj1 hj2; omega
  refine ⟨?_, ?_⟩
  · -- `sub256H1 = ∑_{j ∈ Icc 129 896}` split into 9 chunks:
    unfold sub256H1
    rw [hIcc_split _ 129 160 896 (by omega) (by omega),
      hIcc_split _ 161 192 896 (by omega) (by omega),
      hIcc_split _ 193 256 896 (by omega) (by omega),
      hIcc_split _ 257 320 896 (by omega) (by omega),
      hIcc_split _ 321 416 896 (by omega) (by omega),
      hIcc_split _ 417 544 896 (by omega) (by omega),
      hIcc_split _ 545 704 896 (by omega) (by omega),
      hIcc_split _ 705 800 896 (by omega) (by omega)]
    have c1 := harmonic_chunk_le 129 160 (by omega) (by omega) h160 (by norm_num)
      ((log_le_of_ref (by norm_num) (by norm_num : (0 : ℝ) < 4 / 3) hlog_4_3).trans (by norm_num : _ ≤ (0.2267 : ℝ)))
    have c2 := harmonic_chunk_le 161 192 (by omega) (by omega) h192 (by norm_num)
      ((log_le_of_ref (by norm_num) (by norm_num : (0 : ℝ) < 9 / 8) hlog_9_8).trans (by norm_num : _ ≤ (0.1856 : ℝ)))
    have c3 := harmonic_chunk_le 193 256 (by omega) (by omega) h256 (by norm_num)
      ((log_le_of_ref (by norm_num) (by norm_num : (0 : ℝ) < 4 / 3) hlog_4_3).trans (by norm_num : _ ≤ (0.2891 : ℝ)))
    have c4 := harmonic_chunk_le 257 320 (by omega) (by omega) h320 (by norm_num)
      ((log_le_of_ref (by norm_num) (by norm_num : (0 : ℝ) < 4 / 3) hlog_4_3).trans (by norm_num : _ ≤ (0.2260 : ℝ)))
    have c5 := harmonic_chunk_le 321 416 (by omega) (by omega) h416 (by norm_num)
      ((log_le_of_ref (by norm_num) (by norm_num : (0 : ℝ) < 4 / 3) hlog_4_3).trans (by norm_num : _ ≤ (0.2635 : ℝ)))
    have c6 := harmonic_chunk_le 417 544 (by omega) (by omega) h544 (by norm_num)
      ((log_le_of_ref (by norm_num) (by norm_num : (0 : ℝ) < 4 / 3) hlog_4_3).trans (by norm_num : _ ≤ (0.2691 : ℝ)))
    have c7 := harmonic_chunk_le 545 704 (by omega) (by omega) h704 (by norm_num)
      ((log_le_of_ref (by norm_num) (by norm_num : (0 : ℝ) < 4 / 3) hlog_4_3).trans (by norm_num : _ ≤ (0.2587 : ℝ)))
    have c8 := harmonic_chunk_le 705 800 (by omega) (by omega) h800 (by norm_num)
      ((log_le_of_ref (by norm_num) (by norm_num : (0 : ℝ) < 9 / 8) hlog_9_8).trans (by norm_num : _ ≤ (0.1281 : ℝ)))
    have c9 := harmonic_chunk_le 801 896 (by omega) (by omega) h896 (by norm_num)
      ((log_le_of_ref (by norm_num) (by norm_num : (0 : ℝ) < 9 / 8) hlog_9_8).trans (by norm_num : _ ≤ (0.1135 : ℝ)))
    linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9]
  · -- `sub256H2 = ∑_{j ∈ Icc 769 896}` split into 2 chunks:
    unfold sub256H2
    rw [hIcc_split _ 769 832 896 (by omega) (by omega)]
    have d1 := harmonic_chunk_le 769 832 (by omega) (by omega) h832 (by norm_num)
      ((log_le_of_ref (by norm_num) (by norm_num : (0 : ℝ) < 9 / 8) hlog_9_8).trans (by norm_num : _ ≤ (0.0809 : ℝ)))
    have d2 := harmonic_chunk_le 833 896 (by omega) (by omega) h896 (by norm_num)
      ((log_le_of_ref (by norm_num) (by norm_num : (0 : ℝ) < 9 / 8) hlog_9_8).trans (by norm_num : _ ≤ (0.0752 : ℝ)))
    linarith only [d1, d2]

/-- Single-chunk helper for `[0..896)`: if `a_lo ≤ (3/32) * exp(z_lo)` and `z_lo ≤ 2 log b`,
then `log (theta3 ((3/32) * b^2)) ≤ v_ub` via the two-term geometric bound + cubic `log(1 + x)`. -/
private lemma chunk_log_theta3_le {b z_lo a_lo v_ub : ℝ} (hb : 0 < b)
    (hz : z_lo ≤ 2 * Real.log b) (ha_pos : 0 < a_lo) (ha_le : a_lo ≤ (3 / 32 : ℝ) * Real.exp z_lo)
    (k1 k4 k5 : ℕ) (hk1 : (k1 : ℝ) ≤ a_lo) (hk4 : (k4 : ℝ) ≤ 4 * a_lo) (hk5 : (k5 : ℝ) ≤ 5 * a_lo)
    (hcheck : let e1 := 1 / ((27182818283 / 10000000000 : ℝ) ^ k1 *
                (1 + (a_lo - k1) + (a_lo - k1) ^ 2 / 2 + (a_lo - k1) ^ 3 / 6 + (a_lo - k1) ^ 4 / 24));
              let e4 := 1 / ((27182818283 / 10000000000 : ℝ) ^ k4 *
                (1 + (4 * a_lo - k4) + (4 * a_lo - k4) ^ 2 / 2 + (4 * a_lo - k4) ^ 3 / 6 + (4 * a_lo - k4) ^ 4 / 24));
              let e5 := 1 / ((27182818283 / 10000000000 : ℝ) ^ k5 *
                (1 + (5 * a_lo - k5) + (5 * a_lo - k5) ^ 2 / 2 + (5 * a_lo - k5) ^ 3 / 6 + (5 * a_lo - k5) ^ 4 / 24));
              let x := 2 * (e1 + e4 / (1 - e5));
              e5 < 1 ∧ x - x ^ 2 / 2 + x ^ 3 / 3 ≤ v_ub) :
    Real.log (theta3 ((3 / 32 : ℝ) * b ^ 2)) ≤ v_ub := by
  have hb_eq : b ^ 2 = Real.exp (2 * Real.log b) := by
    rw [show (2 : ℝ) * Real.log b = ((2 : ℕ) : ℝ) * Real.log b by norm_num, Real.exp_nat_mul,
      Real.exp_log hb]
  have ha_real : a_lo ≤ (3 / 32 : ℝ) * b ^ 2 := by
    rw [hb_eq]; exact ha_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) (by norm_num))
  have hth_anti : theta3 ((3 / 32 : ℝ) * b ^ 2) ≤ theta3 a_lo := theta3_anti ha_pos ha_real
  have hth_geo := theta3_le_two_term_geo ha_pos
  have he1_lb := exp_lower_five k1 hk1
  have he4_lb := exp_lower_five k4 hk4
  have he5_lb := exp_lower_five k5 hk5
  set D1 := (27182818283 / 10000000000 : ℝ) ^ k1 *
    (1 + (a_lo - k1) + (a_lo - k1) ^ 2 / 2 + (a_lo - k1) ^ 3 / 6 + (a_lo - k1) ^ 4 / 24)
  set D4 := (27182818283 / 10000000000 : ℝ) ^ k4 *
    (1 + (4 * a_lo - k4) + (4 * a_lo - k4) ^ 2 / 2 + (4 * a_lo - k4) ^ 3 / 6 + (4 * a_lo - k4) ^ 4 / 24)
  set D5 := (27182818283 / 10000000000 : ℝ) ^ k5 *
    (1 + (5 * a_lo - k5) + (5 * a_lo - k5) ^ 2 / 2 + (5 * a_lo - k5) ^ 3 / 6 + (5 * a_lo - k5) ^ 4 / 24)
  have hD1_pos : 0 < D1 := by
    have : 0 ≤ a_lo - k1 := sub_nonneg.mpr hk1; positivity
  have hD4_pos : 0 < D4 := by
    have : 0 ≤ 4 * a_lo - k4 := sub_nonneg.mpr hk4; positivity
  have hD5_pos : 0 < D5 := by
    have : 0 ≤ 5 * a_lo - k5 := sub_nonneg.mpr hk5; positivity
  have h1 : Real.exp (-a_lo) ≤ 1 / D1 := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le hD1_pos he1_lb
  have h4 : Real.exp (-4 * a_lo) ≤ 1 / D4 := by
    rw [show -4 * a_lo = -(4 * a_lo) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hD4_pos he4_lb
  have h5 : Real.exp (-5 * a_lo) ≤ 1 / D5 := by
    rw [show -5 * a_lo = -(5 * a_lo) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hD5_pos he5_lb
  have hden_pos : 0 < 1 - 1 / D5 := sub_pos.mpr hcheck.1
  have hfrac : Real.exp (-4 * a_lo) / (1 - Real.exp (-5 * a_lo)) ≤ (1 / D4) / (1 - 1 / D5) := by
    exact div_le_div₀ (by positivity) h4 hden_pos (by linarith)
  set x_ub := 2 * (1 / D1 + (1 / D4) / (1 - 1 / D5))
  have hx_nn : 0 ≤ x_ub := by positivity
  have hth_le : theta3 ((3 / 32 : ℝ) * b ^ 2) ≤ 1 + x_ub := by linarith
  calc Real.log (theta3 ((3 / 32 : ℝ) * b ^ 2))
      ≤ Real.log (1 + x_ub) := Real.log_le_log (theta3_pos (by positivity)) hth_le
    _ ≤ x_ub - x_ub ^ 2 / 2 + x_ub ^ 3 / 3 := log_one_add_le_cubic hx_nn
    _ ≤ v_ub := hcheck.2

/-- **Certified ML-KEM-512 `θ₃` Cover Bound (`≤ 2^432`)**:
For ANY positive 1024-tuple `b` satisfying the 2-Block Overlapping Dual-HKZ-896 pointwise lower bounds
with `g128 ≤ 1110`, we have
`exp((3/32) · (√1785)²) · ∏_{i < 1024} θ₃((3/32) · b_i²) ≤ 2^432`! -/
theorem mlkem512_pointwise_theta3_cover_le_two_pow_432
    (b : Fin 1024 → ℝ) (hb : ∀ i, 0 < b i) (g128 : ℝ) (hg128 : g128 ≤ 1110)
    (hA : ∀ i : Fin 1024, i.1 < 896 → mlkem512M - lgB (1 / 256) (i.1 + 1) ≤ 2 * Real.log (b i))
    (hB : ∀ i : Fin 1024, 896 ≤ i.1 →
      mlkem512M - lgB (1 / 256) (i.1 - 127) - g128 / ((i.1 - 127 : ℕ) : ℝ) ≤ 2 * Real.log (b i)) :
    Real.exp ((3 / 32 : ℝ) * (Real.sqrt 1785) ^ 2) *
      ∏ i : Fin 1024, theta3 ((3 / 32 : ℝ) * (b i) ^ 2) ≤ (2 : ℝ) ^ (432 : ℕ) := by
  have hcore := sub256_core_logs
  have hM_lo : (8.02874 : ℝ) ≤ mlkem512M := hcore.2.2.2.2.1
  obtain ⟨h128, _, _, h256, _, h384, _, h480, _, h560, h640, _, h720, h800, h832, h864, h896⟩ :=
    sub256_lgB_bounds
  -- Reduce product bound to log-sum bound `≤ 432 * log 2`:
  have hprod_pos : 0 < ∏ i : Fin 1024, theta3 ((3 / 32 : ℝ) * (b i) ^ 2) :=
    Finset.prod_pos fun i _ => theta3_pos (mul_pos (by norm_num) (sq_pos_of_pos (hb i)))
  suffices hsum : (3 / 32 : ℝ) * (Real.sqrt 1785) ^ 2 +
      ∑ i : Fin 1024, Real.log (theta3 ((3 / 32 : ℝ) * (b i) ^ 2)) ≤ 432 * Real.log 2 by
    have hexp := Real.exp_le_exp.mpr hsum
    rw [Real.exp_add, ← Real.log_prod (fun i _ => (theta3_pos (mul_pos (by norm_num) (sq_pos_of_pos (hb i)))).ne'),
      Real.exp_log hprod_pos, show (432 : ℝ) * Real.log 2 = ((432 : ℕ) : ℝ) * Real.log 2 by norm_num,
      Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
    exact hexp
  -- Lift sum to `Ico 0 1024` and split into the 9 Block-A chunks + 1 linear Block-B tail!
  let fNat : ℕ → ℝ := fun n =>
    if hn : n < 1024 then Real.log (theta3 ((3 / 32 : ℝ) * (b ⟨n, hn⟩) ^ 2)) else 0
  have hsum_eq : ∑ i : Fin 1024, Real.log (theta3 ((3 / 32 : ℝ) * (b i) ^ 2)) =
      ∑ n ∈ Finset.Ico 0 1024, fNat n := by
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range fNat 1024]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [fNat, i.2, ↓reduceDIte]
  have hsplit : ∑ n ∈ Finset.Ico 0 1024, fNat n =
      (∑ n ∈ Finset.Ico 0 128, fNat n) + (∑ n ∈ Finset.Ico 128 256, fNat n) +
      (∑ n ∈ Finset.Ico 256 384, fNat n) + (∑ n ∈ Finset.Ico 384 480, fNat n) +
      (∑ n ∈ Finset.Ico 480 560, fNat n) + (∑ n ∈ Finset.Ico 560 640, fNat n) +
      (∑ n ∈ Finset.Ico 640 720, fNat n) + (∑ n ∈ Finset.Ico 720 800, fNat n) +
      (∑ n ∈ Finset.Ico 800 896, fNat n) + (∑ n ∈ Finset.Ico 896 1024, fNat n) := by
    rw [Finset.sum_Ico_consecutive fNat (by omega : 0 ≤ 128) (by omega : 128 ≤ 256),
      Finset.sum_Ico_consecutive fNat (by omega : 0 ≤ 256) (by omega : 256 ≤ 384),
      Finset.sum_Ico_consecutive fNat (by omega : 0 ≤ 384) (by omega : 384 ≤ 480),
      Finset.sum_Ico_consecutive fNat (by omega : 0 ≤ 480) (by omega : 480 ≤ 560),
      Finset.sum_Ico_consecutive fNat (by omega : 0 ≤ 560) (by omega : 560 ≤ 640),
      Finset.sum_Ico_consecutive fNat (by omega : 0 ≤ 640) (by omega : 640 ≤ 720),
      Finset.sum_Ico_consecutive fNat (by omega : 0 ≤ 720) (by omega : 720 ≤ 800),
      Finset.sum_Ico_consecutive fNat (by omega : 0 ≤ 800) (by omega : 800 ≤ 896),
      Finset.sum_Ico_consecutive fNat (by omega : 0 ≤ 896) (by omega : 896 ≤ 1024)]
  -- Helper for Block-A chunks `[lo, hi)` with `hi ≤ 896`:
  have hchunkA : ∀ (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ 896) (z_lo a_lo v_ub : ℝ),
      z_lo ≤ 8.02874 - lgB (1 / 256) hi → 0 < a_lo →
      a_lo ≤ (3 / 32 : ℝ) * Real.exp z_lo →
      ∀ (k1 k4 k5 : ℕ), (k1 : ℝ) ≤ a_lo → (k4 : ℝ) ≤ 4 * a_lo → (k5 : ℝ) ≤ 5 * a_lo →
      (let e1 := 1 / ((27182818283 / 10000000000 : ℝ) ^ k1 *
          (1 + (a_lo - k1) + (a_lo - k1) ^ 2 / 2 + (a_lo - k1) ^ 3 / 6 + (a_lo - k1) ^ 4 / 24));
       let e4 := 1 / ((27182818283 / 10000000000 : ℝ) ^ k4 *
          (1 + (4 * a_lo - k4) + (4 * a_lo - k4) ^ 2 / 2 + (4 * a_lo - k4) ^ 3 / 6 + (4 * a_lo - k4) ^ 4 / 24));
       let e5 := 1 / ((27182818283 / 10000000000 : ℝ) ^ k5 *
          (1 + (5 * a_lo - k5) + (5 * a_lo - k5) ^ 2 / 2 + (5 * a_lo - k5) ^ 3 / 6 + (5 * a_lo - k5) ^ 4 / 24));
       let x := 2 * (e1 + e4 / (1 - e5));
       e5 < 1 ∧ x - x ^ 2 / 2 + x ^ 3 / 3 ≤ v_ub) →
      ∑ n ∈ Finset.Ico lo hi, fNat n ≤ ((hi - lo : ℕ) : ℝ) * v_ub := by
    intro lo hi _ hhi z_lo a_lo v_ub hz ha_pos ha_le k1 k4 k5 hk1 hk4 hk5 hchk
    calc ∑ n ∈ Finset.Ico lo hi, fNat n
        ≤ ∑ _n ∈ Finset.Ico lo hi, v_ub := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hmem := Finset.mem_Ico.mp hn
          simp only [fNat, show n < 1024 by omega, ↓reduceDIte]
          have hmono : lgB (1 / 256) (n + 1) ≤ lgB (1 / 256) hi := by
            unfold lgB
            linarith [Real.log_le_log (gammaB_pos (n + 1)) (gammaB_strictMono.monotone (by omega : n + 1 ≤ hi))]
          have hz_i : z_lo ≤ 2 * Real.log (b ⟨n, by omega⟩) := by
            have := hA ⟨n, by omega⟩ (by dsimp; omega); linarith only [this, hM_lo, hmono, hz]
          exact chunk_log_theta3_le (hb _) hz_i ha_pos ha_le k1 k4 k5 hk1 hk4 hk5 hchk
      _ = ((hi - lo : ℕ) : ℝ) * v_ub := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  -- Evaluate the 9 Block-A chunks:
  have ha_step : ∀ (z_lo a_lo : ℝ) (kz : ℕ), (kz : ℝ) ≤ z_lo →
      a_lo ≤ (3 / 32 : ℝ) * ((27182818283 / 10000000000 : ℝ) ^ kz *
        (1 + (z_lo - kz) + (z_lo - kz) ^ 2 / 2 + (z_lo - kz) ^ 3 / 6 + (z_lo - kz) ^ 4 / 24)) →
      a_lo ≤ (3 / 32 : ℝ) * Real.exp z_lo := fun z_lo a_lo kz hkz h =>
    h.trans (mul_le_mul_of_nonneg_left (exp_lower_five kz hkz) (by norm_num))
  have c1 := hchunkA 0 128 (by omega) (by omega) 5.1391 15.990 0.0001 (by linarith only [h128]) (by norm_num)
    (ha_step 5.1391 15.990 5 (by norm_num) (by norm_num)) 15 63 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2 := hchunkA 128 256 (by omega) (by omega) 4.5293 8.688 0.0004 (by linarith only [h256]) (by norm_num)
    (ha_step 4.5293 8.688 4 (by norm_num) (by norm_num)) 8 34 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c3 := hchunkA 256 384 (by omega) (by omega) 4.1513 5.954 0.0052 (by linarith only [h384]) (by norm_num)
    (ha_step 4.1513 5.954 4 (by norm_num) (by norm_num)) 5 23 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c4 := hchunkA 384 480 (by omega) (by omega) 3.9418 4.815 0.0162 (by linarith only [h480]) (by norm_num)
    (ha_step 3.9418 4.815 3 (by norm_num) (by norm_num)) 4 19 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c5 := hchunkA 480 560 (by omega) (by omega) 3.7945 4.162 0.0307 (by linarith only [h560]) (by norm_num)
    (ha_step 3.7945 4.162 3 (by norm_num) (by norm_num)) 4 16 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c6 := hchunkA 560 640 (by omega) (by omega) 3.6658 3.662 0.0502 (by linarith only [h640]) (by norm_num)
    (ha_step 3.6658 3.662 3 (by norm_num) (by norm_num)) 3 14 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c7 := hchunkA 640 720 (by omega) (by omega) 3.5519 3.269 0.0734 (by linarith only [h720]) (by norm_num)
    (ha_step 3.5519 3.269 3 (by norm_num) (by norm_num)) 3 13 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c8 := hchunkA 720 800 (by omega) (by omega) 3.4478 2.946 0.1003 (by linarith only [h800]) (by norm_num)
    (ha_step 3.4478 2.946 3 (by norm_num) (by norm_num)) 2 11 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c9 := hchunkA 800 896 (by omega) (by omega) 3.3400 2.645 0.1330 (by linarith only [h896]) (by norm_num)
    (ha_step 3.3400 2.645 3 (by norm_num) (by norm_num)) 2 10 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- Linear dual tail on `[896..1024)`:
  have ctail : ∑ n ∈ Finset.Ico 896 1024, fNat n ≤ 95.0 := by
    have hlog_pi_tau : Real.log Real.pi - Real.log (3 / 32 : ℝ) ≤ 3.5130 := by
      have htau : Real.log (3 / 32 : ℝ) = Real.log 3 - 5 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring
      have hln2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      linarith only [htau, hcore.1, hcore.2.2.2.1, hln2_hi]
    have hpt : ∀ n ∈ Finset.Ico 896 1024, fNat n ≤
        (1 / 1000 : ℝ) + (1 / 2) * (3.5130 - 8.02874 + lgB (1 / 256) (n - 127) +
          1110 / ((n - 127 : ℕ) : ℝ)) := by
      intro n hn
      have hmem := Finset.mem_Ico.mp hn
      simp only [fNat, show n < 1024 by omega, ↓reduceDIte]
      set u := n - 127
      have hu_ge : 769 ≤ u := by omega
      have hu_le : u ≤ 896 := by omega
      set L_n := 8.02874 - lgB (1 / 256) u - 1110 / (u : ℝ)
      have hL_le : L_n ≤ 2 * Real.log (b ⟨n, by omega⟩) := by
        have h1 := hB ⟨n, by omega⟩ hmem.1
        dsimp only at h1
        change mlkem512M - lgB (1 / 256) u - g128 / (u : ℝ) ≤ 2 * Real.log (b ⟨n, by omega⟩) at h1
        have hdiv : g128 / (u : ℝ) ≤ 1110 / (u : ℝ) := div_le_div_of_nonneg_right hg128 (Nat.cast_nonneg _)
        dsimp only [L_n]
        linarith only [h1, hM_lo, hdiv]
      -- Show `a_n := (3/32) * exp(L_n) ≤ 1` so `theta3_le_dual_1001` applies!
      have ha_le1 : (3 / 32 : ℝ) * Real.exp L_n ≤ 1 := by
        have hlg_ge : (4.5 : ℝ) ≤ lgB (1 / 256) u := by
          unfold lgB gammaB
          have h1 : (0 : ℝ) ≤ 2 * Real.log (1 + 1 / 256 : ℝ) :=
            mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
          have h2 : Real.exp (4.5 : ℝ) ≤ ((u : ℝ) + 24) / (Real.pi * Real.exp 1) := by
            have hpi_e : Real.pi * Real.exp 1 ≤ 8.54 := by
              have hpi := Real.pi_lt_d4; have he := Real.exp_one_lt_d9
              have hpi0 := Real.pi_pos; have he0 := Real.exp_pos 1
              nlinarith only [hpi, he, hpi0, he0]
            have hexp45 : Real.exp (4.5 : ℝ) ≤ 91 := by
              have hsq : Real.exp (4.5 : ℝ) ^ 2 = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
              have he9 : Real.exp 9 ≤ (2.7182818286 : ℝ) ^ 9 := by
                have he1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
                calc Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
                  _ ≤ (2.7182818286 : ℝ) ^ 9 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 9
              have h91 : (2.7182818286 : ℝ) ^ 9 ≤ 91 ^ 2 := by norm_num
              have he45_pos := Real.exp_pos (4.5 : ℝ)
              nlinarith only [hsq, he9, h91, he45_pos]
            have hu_r : (769 : ℝ) ≤ u := by exact_mod_cast hu_ge
            have hden_pos : 0 < Real.pi * Real.exp 1 := mul_pos Real.pi_pos (Real.exp_pos 1)
            rw [le_div_iff₀ hden_pos]
            nlinarith only [hpi_e, hexp45, hu_r, hden_pos]
          have hlog2 := Real.log_le_log (Real.exp_pos _) h2
          rw [Real.log_exp] at hlog2; linarith only [h1, hlog2]
        have hL_ub : L_n ≤ 2.3 := by
          have hdiv_ge : (1.23 : ℝ) ≤ 1110 / (u : ℝ) := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
            have hu_ub : (u : ℝ) ≤ 896 := by exact_mod_cast hu_le
            linarith only [hu_ub]
          dsimp only [L_n]; linarith only [hlg_ge, hdiv_ge]
        have hexp23 : Real.exp L_n ≤ 32 / 3 := by
          calc Real.exp L_n ≤ Real.exp 2.3 := Real.exp_le_exp.mpr hL_ub
            _ ≤ Real.exp 2.35 := Real.exp_le_exp.mpr (by norm_num)
            _ ≤ 32 / 3 := by
                have hpow : Real.exp (2.35 : ℝ) ^ 20 = Real.exp 47 := by rw [← Real.exp_nat_mul]; norm_num
                have he47 : Real.exp 47 ≤ (2.72 : ℝ) ^ 47 := by
                  have he1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
                  calc Real.exp 47 = (Real.exp 1) ^ 47 := by rw [← Real.exp_nat_mul]; norm_num
                    _ ≤ (2.72 : ℝ) ^ 47 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 47
                have hcmp : (2.72 : ℝ) ^ 47 ≤ (32 / 3 : ℝ) ^ 20 := by norm_num
                have h20 : Real.exp (2.35 : ℝ) ^ 20 ≤ (32 / 3 : ℝ) ^ 20 := by linarith only [hpow, he47, hcmp]
                exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h20
        linarith only [hexp23]
      have hb_eq : b ⟨n, by omega⟩ ^ 2 = Real.exp (2 * Real.log (b ⟨n, by omega⟩)) := by
        rw [show (2 : ℝ) * Real.log (b ⟨n, by omega⟩) = ((2 : ℕ) : ℝ) * Real.log (b ⟨n, by omega⟩) by norm_num,
          Real.exp_nat_mul, Real.exp_log (hb _)]
      have ha_le_b : (3 / 32 : ℝ) * Real.exp L_n ≤ (3 / 32 : ℝ) * b ⟨n, by omega⟩ ^ 2 := by
        rw [hb_eq]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL_le) (by norm_num)
      have ha_pos : 0 < (3 / 32 : ℝ) * Real.exp L_n := mul_pos (by norm_num) (Real.exp_pos L_n)
      have hb_pos : 0 < (3 / 32 : ℝ) * b ⟨n, by omega⟩ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (hb _))
      have hth := (theta3_anti ha_pos ha_le_b).trans (theta3_le_dual_1001 ha_pos ha_le1)
      have hlog_th : Real.log (theta3 ((3 / 32 : ℝ) * b ⟨n, by omega⟩ ^ 2)) ≤
          Real.log (1001 / 1000 : ℝ) + (1 / 2) * (Real.log Real.pi - Real.log (3 / 32 : ℝ) - L_n) := by
        have h1 := Real.log_le_log (theta3_pos hb_pos) hth
        rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (div_pos Real.pi_pos ha_pos)).ne',
          Real.log_sqrt (div_pos Real.pi_pos ha_pos).le,
          Real.log_div Real.pi_pos.ne' ha_pos.ne',
          Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
        linarith only [h1]
      have hlog1001 : Real.log (1001 / 1000 : ℝ) ≤ 1 / 1000 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1001 / 1000); linarith
      dsimp only [L_n] at hlog_th
      linarith only [hlog_th, hlog1001, hlog_pi_tau]
    -- Sum `hpt` over `[896..1024)` split into 4 quarters of 32!
    have hq_bound : ∀ (lo hi : ℕ) (hlo : 896 ≤ lo) (hhi : hi ≤ 1024) (hle : lo ≤ hi) (c_lg : ℝ),
        lgB (1 / 256) (hi - 128) ≤ c_lg →
        ∑ n ∈ Finset.Ico lo hi, fNat n ≤
          ((hi - lo : ℕ) : ℝ) * ((1 / 1000 : ℝ) + (1 / 2) * (3.5130 - 8.02874 + c_lg + 1110 / ((lo - 127 : ℕ) : ℝ))) := by
      intro lo hi hlo hhi _ c_lg hlg
      calc ∑ n ∈ Finset.Ico lo hi, fNat n
          ≤ ∑ _n ∈ Finset.Ico lo hi,
              ((1 / 1000 : ℝ) + (1 / 2) * (3.5130 - 8.02874 + c_lg + 1110 / ((lo - 127 : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hmem := Finset.mem_Ico.mp hn
            have h1 := hpt n (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            have hmono_lg : lgB (1 / 256) (n - 127) ≤ c_lg := by
              have := Real.log_le_log (gammaB_pos (n - 127)) (gammaB_strictMono.monotone (by omega : n - 127 ≤ hi - 128))
              unfold lgB at hlg ⊢; linarith
            have hmono_inv : 1110 / ((n - 127 : ℕ) : ℝ) ≤ 1110 / ((lo - 127 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : lo - 127 ≤ n - 127))
            linarith only [h1, hmono_lg, hmono_inv]
        _ = _ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [← Finset.sum_Ico_consecutive fNat (by omega : 896 ≤ 928) (by omega : 928 ≤ 1024),
      ← Finset.sum_Ico_consecutive fNat (by omega : 928 ≤ 960) (by omega : 960 ≤ 1024),
      ← Finset.sum_Ico_consecutive fNat (by omega : 960 ≤ 992) (by omega : 992 ≤ 1024)]
    have q1 := hq_bound 896 928 (by omega) (by omega) (by omega) 4.5809 h800
    have q2 := hq_bound 928 960 (by omega) (by omega) (by omega) 4.6184 h832
    have q3 := hq_bound 960 992 (by omega) (by omega) (by omega) 4.6535 h864
    have q4 := hq_bound 992 1024 (by omega) (by omega) (by omega) 4.6887 h896
    norm_num at q1 q2 q3 q4
    linarith only [q1, q2, q3, q4]
  -- Combine all 10 chunks + `(3/32) * 1785` vs `432 * log 2`!
  rw [Real.sq_sqrt (by norm_num), hsum_eq, hsplit, Nat.Ico_zero_eq_range]
  norm_num at c1 c2 c3 c4 c5 c6 c7 c8 c9
  have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9, ctail, hln2_lo]

end Sub256Certificate

/-! ## Section 4: 2-Block Overlapping Dual-HKZ-896 Algorithm (`≤ 172` Block Calls) -/

section Algorithm896

/-- Covolume bounds at `flag b0 128` and `flag b0 896` for the canonical HNF basis `mlkem512InitialBasis A`:
`covolume (flag b0 128) ≤ 3329^128` and `covolume (flag b0 896) ≤ 3329^512`. -/
theorem mlkem512InitialBasis_covol_128_896
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)) :
    let b0 := mlkem512InitialBasis A
    covolume (flag b0 128) ≤ (3329 : ℝ) ^ (128 : ℕ) ∧
    covolume (flag b0 896) ≤ (3329 : ℝ) ^ (512 : ℕ) := by
  intro b0
  obtain ⟨hb0, hcov256, hcov768⟩ := mlkem512InitialBasis_spec A
  -- 1. For `i < 128`, `‖gramSchmidt ℝ b0 i‖ ≤ ‖b0 i‖ = 3329`, so `covol(flag b0 128) ≤ 3329^128`.
  have h128 : covolume (flag b0 128) ≤ (3329 : ℝ) ^ (128 : ℕ) := by
    rw [(flag_rank_covol hb0 (by omega : 128 ≤ 1024)).2.2.2]
    have hle : ∀ t : Fin 128, ‖gramSchmidt ℝ b0 (Fin.castLE (by omega) t)‖ ≤ 3329 := by
      intro t
      have hgs : ‖gramSchmidt ℝ b0 (Fin.castLE (by omega) t)‖ ≤ ‖b0 (Fin.castLE (by omega) t)‖ := by
        rw [gramSchmidtVector_eq_projAlong]; unfold projAlong
        simp only [ContinuousLinearMap.coe_coe]
        set S := Submodule.span ℝ (b0 '' Set.Iio (Fin.castLE (by omega) t))
        set x := b0 (Fin.castLE (by omega) t)
        have horth : ⟪S.starProjection x, Sᗮ.starProjection x⟫_ℝ = 0 :=
          (Submodule.starProjection_apply_mem Sᗮ x) _ (Submodule.starProjection_apply_mem S x)
        have hsum : S.starProjection x + Sᗮ.starProjection x = x := by
          rw [Submodule.starProjection_orthogonal_val]; abel
        have hpyth : ‖x‖ ^ 2 = ‖S.starProjection x‖ ^ 2 + ‖Sᗮ.starProjection x‖ ^ 2 := by
          conv_lhs => rw [← hsum]
          rw [norm_add_sq_real, horth, mul_zero, add_zero]
        have hsq : ‖Sᗮ.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith only [hpyth, sq_nonneg ‖S.starProjection x‖]
        nlinarith only [hsq, norm_nonneg (Sᗮ.starProjection x), norm_nonneg x]
      have hnorm : ‖b0 (Fin.castLE (by omega) t)‖ = 3329 := by
        let j0 : Fin (2 ^ 8) := ⟨t.1 % 256, by omega⟩
        let r0 : Fin 2 := ⟨t.1 / 256, by omega⟩
        have hb0_val : b0 (Fin.castLE (by omega) t) = QL.embedVec (QL.MLWE.weight 2 2 1)
            (QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inr r0)) := by
          simp only [b0, mlkem512InitialBasis, Fin.val_castLE, show t.1 < 512 by omega, ↓reduceDIte, j0, r0]
        rw [hb0_val, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        have hcoord : ∀ p : (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8),
            (QL.embedVec (QL.MLWE.weight 2 2 1)
              (QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inr r0))) p =
            if p = (Sum.inr r0, j0) then (3329 : ℝ) else 0 := by
          rintro ⟨p1, p2⟩
          rw [QL.embedVec_apply]
          rcases p1 with r | r
          · have hbv : QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inr r0) (Sum.inl r) = 0 := by
              unfold QL.MLWE.basisVec; simp only [Sum.elim_inr, Pi.smul_apply, Sum.elim_inl, Pi.zero_apply, smul_zero]
            have hw : QL.MLWE.weight 2 2 1 (Sum.inl r) = 1 := rfl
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
              · subst p2; simp only [Pi.single_eq_same, nsmul_eq_mul, mul_one, ↓reduceIte]; norm_num
              · have hne : ((Sum.inr r0, p2) : (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)) ≠ (Sum.inr r0, j0) :=
                  fun h => hj (congrArg Prod.snd h)
                rw [Pi.single_eq_of_ne hj, smul_zero, Int.cast_zero]; simp only [hne, ↓reduceIte]
            · have hbv : QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inr r0) (Sum.inr r) = 0 := by
                unfold QL.MLWE.basisVec; simp only [Sum.elim_inr, Pi.smul_apply, Pi.single_eq_of_ne hr, smul_zero]
              have hne : ((Sum.inr r, p2) : (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8)) ≠ (Sum.inr r0, j0) :=
                fun h => hr (Sum.inr.inj (congrArg Prod.fst h))
              rw [hbv, map_zero, Pi.zero_apply, Int.cast_zero]; simp only [hne, ↓reduceIte]
        have hterm : ∀ p, ⟪QL.embedVec (QL.MLWE.weight 2 2 1)
            (QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inr r0)) p,
            QL.embedVec (QL.MLWE.weight 2 2 1)
            (QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inr r0)) p⟫_ℝ =
            if p = (Sum.inr r0, j0) then (3329 : ℝ) ^ 2 else 0 := fun p => by
          rw [hcoord p, RCLike.inner_apply, conj_trivial]; split_ifs <;> ring
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3329)]
      linarith
    calc ∏ t : Fin 128, ‖gramSchmidt ℝ b0 (Fin.castLE (by omega) t)‖
        ≤ ∏ _t : Fin 128, (3329 : ℝ) :=
            real_prod_le_prod (fun _ _ => norm_nonneg _) (fun t _ => hle t)
      _ = (3329 : ℝ) ^ (128 : ℕ) := by rw [Finset.prod_const, Finset.card_fin]
  -- 2. For `i ≥ 768`, `‖gramSchmidt ℝ b0 i‖ ≥ 1` (since `b0 i` has `1` in its unique `Sum.inl` coordinate
  --    where all `b0 j` for `j < i` have `0`!) and `∏_{i=768}^{1023} ‖b0_i*‖ = 3329^512 / 3329^512 = 1`,
  --    so `∏_{i=896}^{1023} ‖b0_i*‖ ≥ 1` and hence `covol(flag b0 896) ≤ covol(flag b0 1024) = 3329^512`!
  have h896 : covolume (flag b0 896) ≤ (3329 : ℝ) ^ (512 : ℕ) := by
    have hge1 : ∀ i : Fin 1024, 512 ≤ i.1 → (1 : ℝ) ≤ ‖gramSchmidt ℝ b0 i‖ := by
      intro i hi
      let p_i : (Fin 2 ⊕ Fin 2) × Fin (2 ^ 8) := (Sum.inl ⟨i.1 / 256 - 2, by omega⟩, ⟨i.1 % 256, by omega⟩)
      have hcoord_zero : ∀ j : Fin 1024, j.1 < i.1 → b0 j p_i = 0 := by
        intro j hji
        by_cases hj : j.1 < 512
        · let j0 : Fin (2 ^ 8) := ⟨j.1 % 256, by omega⟩
          let r0 : Fin 2 := ⟨j.1 / 256, by omega⟩
          have hval : b0 j = QL.embedVec (QL.MLWE.weight 2 2 1)
              (QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inr r0)) := by
            simp only [b0, mlkem512InitialBasis, hj, ↓reduceDIte, j0, r0]
          rw [hval, QL.embedVec_apply]
          have hbv : QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inr r0) p_i.1 = 0 := by
            dsimp only [p_i]; unfold QL.MLWE.basisVec
            simp only [Sum.elim_inr, Pi.smul_apply, Sum.elim_inl, Pi.zero_apply, smul_zero]
          rw [hbv, map_zero, Pi.zero_apply, Int.cast_zero, mul_zero]
        · let j0 : Fin (2 ^ 8) := ⟨j.1 % 256, by omega⟩
          let r0 : Fin 2 := ⟨j.1 / 256 - 2, by omega⟩
          have hval : b0 j = QL.embedVec (QL.MLWE.weight 2 2 1)
              (QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inl r0)) := by
            simp only [b0, mlkem512InitialBasis, hj, ↓reduceDIte, j0, r0]
          rw [hval, QL.embedVec_apply]
          have hw : QL.MLWE.weight 2 2 1 p_i.1 = 1 := rfl
          rw [hw, one_mul]
          by_cases hr : (⟨i.1 / 256 - 2, by omega⟩ : Fin 2) = r0
          · have hbv : QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inl r0) p_i.1 =
                Negacyclic.zeta ℤ (2 ^ 8) ^ (j0 : ℕ) := by
              dsimp only [p_i]; rw [hr]; unfold QL.MLWE.basisVec
              simp only [Sum.elim_inl, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
            rw [hbv, Negacyclic.coefficients_zeta_pow j0]
            have hne : p_i.2 ≠ j0 := by
              intro h2
              have hd1 : i.1 / 256 - 2 = j.1 / 256 - 2 := congrArg Fin.val hr
              have hd2 : i.1 % 256 = j.1 % 256 := congrArg Fin.val h2
              omega
            rw [Pi.single_eq_of_ne hne, Int.cast_zero]
          · have hbv : QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inl r0) p_i.1 = 0 := by
              dsimp only [p_i]; unfold QL.MLWE.basisVec
              simp only [Sum.elim_inl, Pi.smul_apply, Pi.single_eq_of_ne hr, smul_zero]
            rw [hbv, map_zero, Pi.zero_apply, Int.cast_zero]
      have hcoord_one : b0 i p_i = 1 := by
        let j0 : Fin (2 ^ 8) := ⟨i.1 % 256, by omega⟩
        let r0 : Fin 2 := ⟨i.1 / 256 - 2, by omega⟩
        have hval : b0 i = QL.embedVec (QL.MLWE.weight 2 2 1)
            (QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inl r0)) := by
          simp only [b0, mlkem512InitialBasis, show ¬ i.1 < 512 by omega, ↓reduceDIte, j0, r0]
        rw [hval, QL.embedVec_apply]
        have hw : QL.MLWE.weight 2 2 1 p_i.1 = 1 := rfl
        have hbv : QL.MLWE.basisVec 3329 (A.map QL.MLWE.liftQ) (j0, Sum.inl r0) p_i.1 =
            Negacyclic.zeta ℤ (2 ^ 8) ^ (j0 : ℕ) := by
          dsimp only [p_i, r0]; unfold QL.MLWE.basisVec
          simp only [Sum.elim_inl, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        rw [hw, one_mul, hbv, Negacyclic.coefficients_zeta_pow j0]
        simp only [p_i, j0, Pi.single_eq_same, Int.cast_one]
      have hspan_zero : ∀ v ∈ Submodule.span ℝ (b0 '' Set.Iio i), v p_i = 0 := by
        intro v hv
        refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy => by simp [hx, hy])
          (fun c x _ hx => by simp [hx]) hv
        rintro _ ⟨j, hj, rfl⟩; exact hcoord_zero j hj
      have hdiff_mem : b0 i - gramSchmidt ℝ b0 i ∈ Submodule.span ℝ (b0 '' Set.Iio i) := by
        rw [gramSchmidtVector_eq_projAlong]; unfold projAlong
        simp only [ContinuousLinearMap.coe_coe]
        have : b0 i - (Submodule.span ℝ (b0 '' Set.Iio i))ᗮ.starProjection (b0 i) =
            (Submodule.span ℝ (b0 '' Set.Iio i)).starProjection (b0 i) := by
          rw [Submodule.starProjection_orthogonal_val]; abel
        rw [this]; exact Submodule.starProjection_apply_mem _ _
      have hgs_p : gramSchmidt ℝ b0 i p_i = 1 := by
        have h0 := hspan_zero _ hdiff_mem
        simp only [WithLp.ofLp_sub, Pi.sub_apply, hcoord_one] at h0
        linarith
      have hle_norm : |gramSchmidt ℝ b0 i p_i| ≤ ‖gramSchmidt ℝ b0 i‖ :=
        PiLp.norm_apply_le (gramSchmidt ℝ b0 i) p_i
      rw [hgs_p, abs_one] at hle_norm
      exact hle_norm
    have hcov1024 : covolume (flag b0 1024) = (3329 : ℝ) ^ (512 : ℕ) := by
      rw [flag_eq_spannedLattice b0 le_rfl]
      have hcast : b0 ∘ Fin.castLE (le_refl 1024) = b0 := rfl
      rw [hcast, hb0.spannedLattice_eq]
      have hm := QL.MLWE.isModLat_latA (a := 8) (q := 3329) (d := 2) (m := 2) (ω := 1) (by decide) one_ne_zero A
      have hnd := QL.MLWE.nd_latA (a := 8) (q := 3329) (d := 2) (m := 2) (ω := 1) (by omega) (by decide) one_pos A
      have hrk : latticeRank (QL.MLWE.latA 1 A) = 1024 := by
        have := hm.rk_eq; norm_num at this; exact this
      have hpow := hm.isLat.nd_pow
      rw [hrk, hnd] at hpow
      have hlam : QL.MLWE.lamq 2 2 3329 1 ^ (4 : ℕ) = (3329 : ℝ) ^ (2 : ℕ) := by
        simpa using QL.MLWE.lamq_pow (d := 2) (m := 2) (q := 3329) (ω := 1) (by omega) zero_le_one
      rw [← hpow, show (1024 : ℕ) = 4 * 256 by norm_num, pow_mul, hlam, ← pow_mul]
    let gNat : ℕ → ℝ := fun n => if hn : n < 1024 then ‖gramSchmidt ℝ b0 ⟨n, hn⟩‖ else 1
    have hprod_eq : ∀ r : ℕ, r ≤ 1024 → covolume (flag b0 r) = ∏ n ∈ Finset.Ico 0 r, gNat n := fun r hr => by
      rw [(flag_rank_covol hb0 hr).2.2.2, Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range gNat r]
      refine Finset.prod_congr rfl fun t _ => ?_
      simp only [gNat, show t.1 < 1024 by omega, ↓reduceDIte]; rfl
    have hsplit_p : covolume (flag b0 1024) = covolume (flag b0 896) * ∏ n ∈ Finset.Ico 896 1024, gNat n := by
      rw [hprod_eq 1024 le_rfl, hprod_eq 896 (by omega),
        ← Finset.prod_Ico_consecutive gNat (by omega : 0 ≤ 896) (by omega : 896 ≤ 1024)]
    have htail_ge1 : 1 ≤ ∏ n ∈ Finset.Ico 896 1024, gNat n := by
      calc (1 : ℝ) = ∏ _n ∈ Finset.Ico 896 1024, (1 : ℝ) := Finset.prod_const_one.symm
        _ ≤ ∏ n ∈ Finset.Ico 896 1024, gNat n := by
            refine real_prod_le_prod (fun _ _ => zero_le_one) fun n hn => ?_
            have hmem := Finset.mem_Ico.mp hn
            simp only [gNat, hmem.2, ↓reduceDIte]
            exact hge1 ⟨n, hmem.2⟩ (by dsimp; omega)
    have h896_pos : 0 ≤ covolume (flag b0 896) := (flag_rank_covol hb0 (by omega : 896 ≤ 1024)).1.covol_pos.le
    nlinarith [hcov1024, hsplit_p, htail_ge1]
  exact ⟨h128, h896⟩

/-- 2-number potential for 2-Block Overlapping Dual-HKZ-896 (`a = 128, β = 896`). -/
noncomputable def sub256Potential {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (b : Fin 1024 → F) : ℝ :=
  mlkem512Excess b 128 + mlkem512Excess b 896

/-- Stage-1 greedy step for 2-Block Overlapping Dual-HKZ-896 with tolerance `δ = 1/10`. -/
noncomputable def stage1Step896 {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {X : Submodule ℤ F}
    (oracleA : BlockDualHKZOracle X 0 896 (by omega) (1 / 256))
    (oracleB : BlockDualHKZOracle X 128 896 (by omega) (1 / 256))
    (st : RedState X) : RedState X :=
  if mlkem512Excess st.b 128 / 128 > mlkem512Excess st.b 896 / 896 + sub256H1 + 1 / 10 then
    ⟨oracleA.update st.b st.hb, oracleA.isBasis st.b st.hb, st.calls + 1⟩
  else if (mlkem512Excess st.b 896 - mlkem512Excess st.b 128) / 768 >
      (mlkem512Excess st.b 1024 - mlkem512Excess st.b 128) / 896 + sub256H2 + 1 / 10 then
    ⟨oracleB.update st.b st.hb, oracleB.isBasis st.b st.hb, st.calls + 1⟩
  else
    st

/-- Stages 2 and 3 (one Block-B call then one Block-A call) on the Stage-1 output. -/
noncomputable def overlapDualHKZ896Stage23 {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {X : Submodule ℤ F}
    (oracleA : BlockDualHKZOracle X 0 896 (by omega) (1 / 256))
    (oracleB : BlockDualHKZOracle X 128 896 (by omega) (1 / 256))
    (st1 : RedState X) : RedState X :=
  let b2 := oracleB.update st1.b st1.hb
  let hb2 := oracleB.isBasis st1.b st1.hb
  let b3 := oracleA.update b2 hb2
  let hb3 := oracleA.isBasis b2 hb2
  ⟨b3, hb3, st1.calls + 2⟩

/-- Full 3-stage 2-Block Overlapping Dual-HKZ-896 reduction algorithm (`fuel = 170`, `≤ 172` block calls). -/
noncomputable def overlapDualHKZ896Reduce {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {X : Submodule ℤ F}
    (oracleA : BlockDualHKZOracle X 0 896 (by omega) (1 / 256))
    (oracleB : BlockDualHKZOracle X 128 896 (by omega) (1 / 256))
    (b0 : Fin 1024 → F) (hb0 : IsBasis b0 X) : RedState X :=
  overlapDualHKZ896Stage23 oracleA oracleB ((stage1Step896 oracleA oracleB)^[170] ⟨b0, hb0, 0⟩)

/-- Stage-1 step invariant: either `st` is already balanced, or `calls` increments by `1` and
`sub256Potential` drops by at least `128 / 10 = 64 / 5 = 12.8`! -/
private lemma stage1Step896_spec {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {X : Submodule ℤ F}
    (oracleA : BlockDualHKZOracle X 0 896 (by omega) (1 / 256))
    (oracleB : BlockDualHKZOracle X 128 896 (by omega) (1 / 256))
    (st : RedState X) :
    let st' := stage1Step896 oracleA oracleB st
    (st'.calls = st.calls ∧
      mlkem512Excess st.b 128 / 128 ≤ mlkem512Excess st.b 896 / 896 + sub256H1 + 1 / 10 ∧
      (mlkem512Excess st.b 896 - mlkem512Excess st.b 128) / 768 ≤
        (mlkem512Excess st.b 1024 - mlkem512Excess st.b 128) / 896 + sub256H2 + 1 / 10 ∧
      st' = st) ∨
    (st'.calls = st.calls + 1 ∧
      sub256Potential st'.b + 128 / 10 ≤ sub256Potential st.b) := by
  dsimp only [stage1Step896]
  split_ifs with hA hB
  · right; refine ⟨rfl, ?_⟩
    set b' := oracleA.update st.b st.hb
    have hb' := oracleA.isBasis st.b st.hb
    have hf896 : flag b' 896 = flag st.b 896 := by simpa using oracleA.preserves_flag st.b st.hb
    have hg896 : mlkem512Excess b' 896 = mlkem512Excess st.b 896 := by unfold mlkem512Excess; rw [hf896]
    have hg0 : mlkem512Excess b' 0 = 0 := by
      unfold mlkem512Excess
      have hf0 : flag b' 0 = ⊥ := by rw [flag_eq_spannedLattice b' (Nat.zero_le 1024)]; simp [spannedLattice]
      rw [hf0, covol_bot, Real.log_one]; ring
    have htel := dualHKZ_excess_telescope_896 hb' (a := 0) (len := 896) (by omega) (by omega)
      (by norm_num) (oracleA.reduced st.b st.hb) mlkem512M (s := 128) (t := 896)
      (by omega) (by omega) (by omega)
    change (mlkem512Excess b' 128 - mlkem512Excess b' 0) / 128 ≤
      (mlkem512Excess b' 896 - mlkem512Excess b' 0) / 896 + sub256H1 at htel
    rw [hg0, sub_zero, sub_zero, hg896] at htel
    unfold sub256Potential; linarith only [hA, htel, hg896]
  · right; refine ⟨rfl, ?_⟩
    set b' := oracleB.update st.b st.hb
    have hb' := oracleB.isBasis st.b st.hb
    have hf128 : flag b' 128 = flag st.b 128 := oracleB.preserves_flag_start st.b st.hb
    have hf1024 : flag b' 1024 = flag st.b 1024 := by simpa using oracleB.preserves_flag st.b st.hb
    have hg128 : mlkem512Excess b' 128 = mlkem512Excess st.b 128 := by unfold mlkem512Excess; rw [hf128]
    have hg1024 : mlkem512Excess b' 1024 = mlkem512Excess st.b 1024 := by unfold mlkem512Excess; rw [hf1024]
    have htel := dualHKZ_excess_telescope_896 hb' (a := 128) (len := 896) (by omega) (by omega)
      (by norm_num) (oracleB.reduced st.b st.hb) mlkem512M (s := 768) (t := 896)
      (by omega) (by omega) (by omega)
    change (mlkem512Excess b' 896 - mlkem512Excess b' 128) / 768 ≤
      (mlkem512Excess b' 1024 - mlkem512Excess b' 128) / 896 + sub256H2 at htel
    rw [hg128, hg1024] at htel
    unfold sub256Potential; linarith only [hB, htel, hg128]
  · left; exact ⟨rfl, not_lt.mp hA, not_lt.mp hB, rfl⟩

/-- **Complete Verification of 2-Block Overlapping Dual-HKZ-896 Reduction**:
Starting from `mlkem512InitialBasis A` on ANY `MLWE.Decodable 1 (1311/1000) (√1785) A s e` instance,
`overlapDualHKZ896Reduce` terminates in **`≤ 172` Dual-HKZ-896 block calls** (`≤ 154,112` Dual-SVP calls)
and produces a basis `res.b` of `MLWE.latA 1 A` with `θ₃` cover **`≤ 2^432`**! -/
theorem overlapDualHKZ896Reduce_spec
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s e : Fin 2 → Negacyclic ℤ (2 ^ 8))
    (hdec : QL.MLWE.Decodable 1 (1311 / 1000) (Real.sqrt 1785) A s e)
    (oracleA : BlockDualHKZOracle (QL.MLWE.latA 1 A) 0 896 (by omega) (1 / 256))
    (oracleB : BlockDualHKZOracle (QL.MLWE.latA 1 A) 128 896 (by omega) (1 / 256)) :
    let init := mlkem512InitialBasis_spec A
    let res := overlapDualHKZ896Reduce oracleA oracleB (mlkem512InitialBasis A) init.1
    res.calls ≤ 172 ∧
    Real.exp ((3 / 32 : ℝ) * (Real.sqrt 1785) ^ 2) *
      ∏ i : Fin 1024, theta3 ((3 / 32 : ℝ) * ‖gramSchmidt ℝ res.b i‖ ^ 2) ≤ (2 : ℝ) ^ (432 : ℕ) := by
  intro init res
  let b0 := mlkem512InitialBasis A
  let st0 : RedState (QL.MLWE.latA 1 A) := ⟨b0, init.1, 0⟩
  have hpot_nn : ∀ st : RedState (QL.MLWE.latA 1 A), 0 ≤ sub256Potential st.b := by
    intro st
    have hg := (mlkem512_decodable_prefix_excess_nonneg A s e hdec st.b st.hb).2
    have h128 := hg 128 (by omega) (by omega)
    have h896 := hg 896 (by omega) (by omega)
    unfold sub256Potential mlkem512Excess mlkem512M
    push_cast; linarith only [h128, h896]
  have hpot_init : sub256Potential b0 ≤ 2170 := by
    have hcov := mlkem512InitialBasis_covol_128_896 A
    have hcore := sub256_core_logs
    have h128_pos : 0 < covolume (flag b0 128) := (flag_rank_covol init.1 (by omega : 128 ≤ 1024)).1.covol_pos
    have h896_pos : 0 < covolume (flag b0 896) := (flag_rank_covol init.1 (by omega : 896 ≤ 1024)).1.covol_pos
    have hlog128 : Real.log (covolume (flag b0 128)) ≤ 128 * Real.log 3329 := by
      have := Real.log_le_log h128_pos hcov.1; rwa [Real.log_pow] at this
    have hlog896 : Real.log (covolume (flag b0 896)) ≤ 512 * Real.log 3329 := by
      have := Real.log_le_log h896_pos hcov.2; rwa [Real.log_pow] at this
    unfold sub256Potential mlkem512Excess
    push_cast; linarith only [hlog128, hlog896, hcore.2.2.2.2.1, hcore.2.2.2.2.2.1]
  let Balanced (st : RedState (QL.MLWE.latA 1 A)) : Prop :=
    mlkem512Excess st.b 128 / 128 ≤ mlkem512Excess st.b 896 / 896 + sub256H1 + 1 / 10 ∧
    (mlkem512Excess st.b 896 - mlkem512Excess st.b 128) / 768 ≤
      (mlkem512Excess st.b 1024 - mlkem512Excess st.b 128) / 896 + sub256H2 + 1 / 10
  have hiter : ∀ k : ℕ,
      let stk := (stage1Step896 oracleA oracleB)^[k] st0
      stk.calls ≤ k ∧
      sub256Potential stk.b + (128 / 10 : ℝ) * (stk.calls : ℝ) ≤ sub256Potential b0 ∧
      (stk.calls < k → Balanced stk) := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, st0, Nat.cast_zero, mul_zero, add_zero]
      exact ⟨le_rfl, le_rfl, fun h => nomatch h⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hcalls_le, hpot_le, hbal⟩ := ih
      generalize (stage1Step896 oracleA oracleB)^[k] st0 = stk at hcalls_le hpot_le hbal ⊢
      rcases stage1Step896_spec oracleA oracleB stk with ⟨hc, hA, hB, heq⟩ | ⟨hc, hdrop⟩
      · refine ⟨by omega, ?_, fun _ => by rw [heq]; exact ⟨hA, hB⟩⟩
        rw [heq]; exact hpot_le
      · refine ⟨by omega, ?_, fun hlt => ?_⟩
        · rw [hc, Nat.cast_add, Nat.cast_one]; linarith only [hpot_le, hdrop]
        · have hb_prev := hbal (by omega)
          exfalso; unfold stage1Step896 at hc
          split_ifs at hc with hA' hB'
          · linarith only [hb_prev.1, hA']
          · linarith only [hb_prev.2, hB']
          · omega
  have hstage23 : ∀ (st1 : RedState (QL.MLWE.latA 1 A)),
      st1.calls < 170 → Balanced st1 →
      let out := overlapDualHKZ896Stage23 oracleA oracleB st1
      out.calls ≤ 172 ∧
      Real.exp ((3 / 32 : ℝ) * (Real.sqrt 1785) ^ 2) *
        ∏ i : Fin 1024, theta3 ((3 / 32 : ℝ) * ‖gramSchmidt ℝ out.b i‖ ^ 2) ≤ (2 : ℝ) ^ (432 : ℕ) := by
    intro st1 hst1_lt hst1_bal out
    obtain ⟨hH1, hH2⟩ := sub256_harmonic_bounds
    have hg1024_st1 : mlkem512Excess st1.b 1024 ≤ 87.1 := by
      unfold mlkem512Excess
      rw [(mlkem512_decodable_prefix_excess_nonneg A s e hdec st1.b st1.hb).1]
      exact sub256_core_logs.2.2.2.2.2.2
    have hg128_st1 : mlkem512Excess st1.b 128 ≤ 1110 := by
      linarith only [hst1_bal.1, hst1_bal.2, hH1, hH2, hg1024_st1]
    set b2 := oracleB.update st1.b st1.hb
    have hb2 : IsBasis b2 (QL.MLWE.latA 1 A) := oracleB.isBasis st1.b st1.hb
    set b3 := oracleA.update b2 hb2
    have hb3 : IsBasis b3 (QL.MLWE.latA 1 A) := oracleA.isBasis b2 hb2
    have hg128_b2 : mlkem512Excess b2 128 ≤ 1110 := by
      unfold mlkem512Excess; rw [oracleB.preserves_flag_start st1.b st1.hb]; exact hg128_st1
    have hb2_gs_B : ∀ i : Fin 1024, 896 ≤ i.1 →
        mlkem512M - lgB (1 / 256) (i.1 - 127) - mlkem512Excess b2 128 / ((i.1 - 127 : ℕ) : ℝ) ≤
          2 * Real.log ‖gramSchmidt ℝ b2 i‖ := by
      intro i hi
      have hstep := dualHKZ_step_ineq_896 hb2 (a := 128) (len := 896) (by omega) (by omega)
        (by norm_num) (oracleB.reduced st1.b st1.hb) (m := i.1 - 128) (by omega)
      have hfin : (⟨128 + (i.1 - 128), by omega⟩ : Fin 1024) = i := Fin.ext (by dsimp; omega)
      have hm2 : 128 + (i.1 - 128) + 1 = i.1 + 1 := by omega
      have hm3 : (i.1 - 128) + 1 = i.1 - 127 := by omega
      rw [hfin, hm2, hm3] at hstep
      have hg_nn2 := (mlkem512_decodable_prefix_excess_nonneg A s e hdec b2 hb2).2 (i.1 + 1) (by omega) (by omega)
      have hcast : ((i.1 + 1 : ℕ) : ℝ) = ((i.1 - 127 : ℕ) : ℝ) + 128 := by
        exact_mod_cast (by omega : i.1 + 1 = (i.1 - 127) + 128)
      rw [hcast] at hg_nn2
      have hnum : ((i.1 - 127 : ℕ) : ℝ) * mlkem512M - mlkem512Excess b2 128 ≤
          2 * Real.log (covolume (flag b2 (i.1 + 1))) - 2 * Real.log (covolume (flag b2 128)) := by
        unfold mlkem512Excess mlkem512M; push_cast; linarith only [hg_nn2]
      have hpos : (0 : ℝ) < ((i.1 - 127 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv : mlkem512M - mlkem512Excess b2 128 / ((i.1 - 127 : ℕ) : ℝ) ≤
          (2 * Real.log (covolume (flag b2 (i.1 + 1))) - 2 * Real.log (covolume (flag b2 128))) /
            ((i.1 - 127 : ℕ) : ℝ) := by
        rw [← show (((i.1 - 127 : ℕ) : ℝ) * mlkem512M - mlkem512Excess b2 128) / ((i.1 - 127 : ℕ) : ℝ) =
            mlkem512M - mlkem512Excess b2 128 / ((i.1 - 127 : ℕ) : ℝ) by
          rw [sub_div, mul_div_cancel_left₀ _ hpos.ne']]
        exact div_le_div_of_nonneg_right hnum hpos.le
      linarith only [hstep, hdiv]
    have hb3_gs_eq : ∀ i : Fin 1024, 896 ≤ i.1 → gramSchmidt ℝ b3 i = gramSchmidt ℝ b2 i :=
      gramSchmidt_eq_of_flag_and_suffix (by omega : 896 ≤ 1024)
        (by simpa using oracleA.preserves_flag b2 hb2)
        (fun i hi => oracleA.outside b2 hb2 i (Or.inr (by omega)))
    have hb3_gs_A : ∀ i : Fin 1024, i.1 < 896 →
        mlkem512M - lgB (1 / 256) (i.1 + 1) ≤ 2 * Real.log ‖gramSchmidt ℝ b3 i‖ := by
      intro i hi
      have hstep := dualHKZ_step_ineq_896 hb3 (a := 0) (len := 896) (by omega) (by omega)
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
    refine ⟨by change st1.calls + 2 ≤ 172; omega, ?_⟩
    exact mlkem512_pointwise_theta3_cover_le_two_pow_432
      (fun i => ‖gramSchmidt ℝ b3 i‖)
      (fun i => norm_pos_iff.mpr (gramSchmidt_ne_zero i hb3.indep))
      (mlkem512Excess b2 128) hg128_b2
      hb3_gs_A
      (fun i hi => by rw [hb3_gs_eq i hi]; exact hb2_gs_B i hi)
  obtain ⟨hst1_le, hst1_pot, hst1_bal_of_lt⟩ := hiter 170
  have hst1_lt : ((stage1Step896 oracleA oracleB)^[170] st0).calls < 170 := by
    by_contra hge
    have heq : ((stage1Step896 oracleA oracleB)^[170] st0).calls = 170 := by omega
    have hnn := hpot_nn ((stage1Step896 oracleA oracleB)^[170] st0)
    rw [heq] at hst1_pot; push_cast at hst1_pot
    linarith only [hnn, hst1_pot, hpot_init]
  exact hstage23 ((stage1Step896 oracleA oracleB)^[170] st0) hst1_lt (hst1_bal_of_lt hst1_lt)

end Algorithm896

/-! ## Section 5: Headline `< 2^256` End-to-End ML-KEM-512 Theorem -/

section Sub256Headline

/-- **ML-KEM-512 `< 2^256` Montanaro Quantum Backtracking Bound from `θ₃` Cover `≤ 2^432`**:
With `M = 2^231` (`231` QPE-0 phase qubits), `maxDeg = 32`, `k = 52` reps/child:
1. Valid QPE precision (`16 √(1024 · |EnumNode S|) ≤ 2^231`),
2. Amplification error `≤ 1/3` (`1024 · 32 · (4/5)^52 ≤ 1/3`),
3. Raw walk steps `= 13 · 2^251 < 2^255`, and binary-split walk steps `< 2^253`. -/
theorem mlkem512_montanaro_theta3_lt_two_pow_256
    (S : BabaiSystem 1024) {τ : ℝ} (hτ : 0 < τ)
    (hcov : Real.exp (τ * S.R ^ 2) * ∏ i : Fin 1024, theta3 (τ * (S.b i) ^ 2) ≤ (2 : ℝ) ^ (432 : ℕ)) :
    16 * Real.sqrt ((1024 : ℝ) * (Fintype.card S.EnumNode : ℝ)) ≤ ((2 ^ 231 : ℕ) : ℝ) ∧
    ((1024 * 32 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ (4 * 13) ≤ 1 / 3 ∧
    montanaroFindWalkSteps 1024 32 (4 * 13) (2 ^ 231) = 13 * 2 ^ 251 ∧
    montanaroFindWalkSteps 5120 2 (4 * 11) (2 ^ 231) < 2 ^ 253 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcard : (Fintype.card S.EnumNode : ℝ) ≤ (1025 : ℝ) * (2 : ℝ) ^ (432 : ℕ) := by
      have h1 := S.card_enumNode_le_theta3 hτ
      have h2 : ((1024 + 1 : ℕ) : ℝ) = 1025 := by norm_num
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hcov (by norm_num))
    have hrad : (1024 : ℝ) * (Fintype.card S.EnumNode : ℝ) ≤ ((2 : ℝ) ^ (227 : ℕ)) ^ 2 := by
      have h1024 : (1024 : ℝ) * 1025 ≤ (2 : ℝ) ^ (22 : ℕ) := by norm_num
      calc (1024 : ℝ) * (Fintype.card S.EnumNode : ℝ)
          ≤ (1024 : ℝ) * ((1025 : ℝ) * (2 : ℝ) ^ (432 : ℕ)) := mul_le_mul_of_nonneg_left hcard (by norm_num)
        _ = (1024 * 1025) * (2 : ℝ) ^ (432 : ℕ) := (mul_assoc _ _ _).symm
        _ ≤ (2 : ℝ) ^ (22 : ℕ) * (2 : ℝ) ^ (432 : ℕ) :=
              mul_le_mul_of_nonneg_right h1024 (pow_nonneg (by norm_num) 432)
        _ = (2 : ℝ) ^ (454 : ℕ) := by rw [← pow_add]
        _ = ((2 : ℝ) ^ (227 : ℕ)) ^ 2 := by rw [← pow_mul]
    have hsqrt : Real.sqrt ((1024 : ℝ) * (Fintype.card S.EnumNode : ℝ)) ≤ (2 : ℝ) ^ (227 : ℕ) :=
      (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (pow_nonneg (by norm_num) 227))
    calc 16 * Real.sqrt ((1024 : ℝ) * (Fintype.card S.EnumNode : ℝ))
        ≤ 16 * (2 : ℝ) ^ (227 : ℕ) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
      _ = ((2 ^ 231 : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← pow_add]
  · norm_num
  · unfold montanaroFindWalkSteps
    calc 1024 * 32 * (8 * (4 * 13)) * 2 ^ 231
        = 13 * (2 ^ 20 * 2 ^ 231) := by ring
      _ = 13 * 2 ^ 251 := by rw [← pow_add]
  · unfold montanaroFindWalkSteps
    calc 5120 * 2 * (8 * (4 * 11)) * 2 ^ 231
        < 2 ^ 22 * 2 ^ 231 := Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) 231)
      _ = 2 ^ 253 := by rw [← pow_add]

/-- **Headline ML-KEM-512 `< 2^256` Combined Full Lattice Reduction + Montanaro Quantum Backtracking**:
Starting from the explicit canonical `q`-ary HNF basis `mlkem512InitialBasis A` of ANY
`MLWE.Decodable 1 (1311/1000) (√1785) A s e` lattice `MLWE.latA 1 A` (holding for all but a
`2^(-256/64) = 1/16` fraction of ML-KEM-512 keys), and using ANY `≤ 896`-dimensional Dual-SVP oracle
`O` (`ε = 1/256`) of per-call cost `T_SVP ≤ 2^238` (strictly covering both Laarhoven quantum sieving
`2^(0.265·896) ≈ 2^237.44` and Chailloux–Loyer quantum sieving `2^(0.257·896) ≈ 2^230.27`):
1. `overlapDualHKZ896Reduce` produces a reduced basis `res.b` of `MLWE.latA 1 A` in at most
   `172` Dual-HKZ-896 block calls (**`≤ 154,112 < 2^18` Dual-SVP oracle calls**),
2. The resulting Babai enumeration system `S` at radius `R = √1785` satisfies
   **`16 √(1024 · |EnumNode S|) ≤ 2^231`** (only **`231` QPE-0 phase qubits**) and error `≤ 1/3`,
3. **Combined total steps (full lattice reduction + Montanaro quantum backtracking) are strictly `< 2^256`**
   (both for the raw degree-32 tree `≤ 0.994 · 2^256 < 2^256` and for the binary-split tree `≤ 0.72 · 2^256 < 2^256`)! -/
theorem mlkem512_full_reduction_and_montanaro_lt_two_pow_256
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s e : Fin 2 → Negacyclic ℤ (2 ^ 8))
    (hdec : QL.MLWE.Decodable 1 (1311 / 1000) (Real.sqrt 1785) A s e)
    (O : DualSVPOracleUpTo (EuclideanSpace ℝ ((Fin 2 ⊕ Fin 2) × Fin (2 ^ 8))) 896 (1 / 256))
    (shift : (d : ℕ) → (hd : d < 1024) → (Fin d → ℤ) → ℝ)
    (T_SVP : ℕ) (hSVP : T_SVP ≤ 2 ^ 238) :
    let init := mlkem512InitialBasis_spec A
    let oracleA := blockDualHKZOracle_of_dualSVPOracleUpTo (X := QL.MLWE.latA 1 A) (a := 0) (len := 896) (B := 896) (by omega) le_rfl O
    let oracleB := blockDualHKZOracle_of_dualSVPOracleUpTo (X := QL.MLWE.latA 1 A) (a := 128) (len := 896) (B := 896) (by omega) le_rfl O
    let res := overlapDualHKZ896Reduce oracleA oracleB (mlkem512InitialBasis A) init.1
    let S : BabaiSystem 1024 :=
      { b := fun i => ‖gramSchmidt ℝ res.b i‖
        hb := fun i => norm_pos_iff.mpr (gramSchmidt_ne_zero i res.hb.indep)
        shift := shift
        R := Real.sqrt 1785
        hR := Real.sqrt_nonneg 1785 }
    IsBasis res.b (QL.MLWE.latA 1 A) ∧
    res.calls * 896 ≤ 154112 ∧
    16 * Real.sqrt ((1024 : ℝ) * (Fintype.card S.EnumNode : ℝ)) ≤ ((2 ^ 231 : ℕ) : ℝ) ∧
    ((1024 * 32 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ (4 * 13) ≤ 1 / 3 ∧
    res.calls * 896 * T_SVP + montanaroFindWalkSteps 1024 32 (4 * 13) (2 ^ 231) < 2 ^ 256 ∧
    res.calls * 896 * T_SVP + montanaroFindWalkSteps 5120 2 (4 * 11) (2 ^ 231) < 2 ^ 256 := by
  intro init oracleA oracleB res S
  obtain ⟨hcalls, hcov⟩ := overlapDualHKZ896Reduce_spec A s e hdec oracleA oracleB
  obtain ⟨hM, herr, hwalk_raw, hwalk_bin⟩ :=
    mlkem512_montanaro_theta3_lt_two_pow_256 S (τ := 3 / 32) (by norm_num) hcov
  have hsvp_calls : res.calls * 896 ≤ 154112 :=
    (Nat.mul_le_mul_right 896 hcalls).trans (by norm_num)
  have hred_cost : res.calls * 896 * T_SVP ≤ 154112 * 2 ^ 238 :=
    (Nat.mul_le_mul_right T_SVP hsvp_calls).trans (Nat.mul_le_mul_left 154112 hSVP)
  refine ⟨res.hb, hsvp_calls, hM, herr, ?_, ?_⟩
  · -- Raw tree total: `154112 * 2^238 + 13 * 2^251 = (154112 + 13 * 8192) * 2^238 = 260608 * 2^238 < 262144 * 2^238 = 2^256`!
    rw [hwalk_raw]
    calc res.calls * 896 * T_SVP + 13 * 2 ^ 251
        ≤ 154112 * 2 ^ 238 + 13 * 2 ^ 251 := Nat.add_le_add_right hred_cost _
      _ = (154112 + 13 * 2 ^ 13) * 2 ^ 238 := by
            rw [show (251 : ℕ) = 13 + 238 by norm_num, pow_add]; ring
      _ < 2 ^ 18 * 2 ^ 238 := Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) 238)
      _ = 2 ^ 256 := by rw [← pow_add]
  · -- Binary-split tree total: `154112 * 2^238 + 2^253 = (154112 + 32768) * 2^238 < 2^18 * 2^238 = 2^256`!
    calc res.calls * 896 * T_SVP + montanaroFindWalkSteps 5120 2 (4 * 11) (2 ^ 231)
        < 154112 * 2 ^ 238 + 2 ^ 253 := Nat.add_lt_add_of_le_of_lt hred_cost hwalk_bin
      _ = (154112 + 2 ^ 15) * 2 ^ 238 := by
            rw [show (253 : ℕ) = 15 + 238 by norm_num, pow_add]; ring
      _ < 2 ^ 18 * 2 ^ 238 := Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) 238)
      _ = 2 ^ 256 := by rw [← pow_add]

end Sub256Headline

/-! ## Section 6: Unconditional All-`β` Lower Bounds on ML-KEM-512 Lattice Reduction + Montanaro -/

section Sub256LowerBound

open MeasureTheory

/-- **Dual Gaussian Lower Bound on `θ₃`**: for every `a > 0`, `√(π / a) ≤ θ₃(a)`.
Immediate from Jacobi's functional equation `θ₃(a) = √(π / a) · θ₃(π² / a)` and `1 ≤ θ₃(π² / a)`. -/
theorem sqrt_pi_div_le_theta3 {a : ℝ} (ha : 0 < a) :
    Real.sqrt (Real.pi / a) ≤ theta3 a := by
  rw [theta3_functional ha]
  have h1 : 1 ≤ theta3 (Real.pi ^ 2 / a) := one_le_theta3 (div_pos (sq_pos_of_pos Real.pi_pos) ha)
  have hsq : 0 ≤ Real.sqrt (Real.pi / a) := Real.sqrt_nonneg _
  nlinarith

/-- **Universal `τ`-Independent Lower Bound on Any `θ₃` Enumeration Cover**:
For every positive Gram-Schmidt vector `b : Fin N → ℝ`, every `R > 0`, every `τ > 0`, and every
nonempty index subset `I : Finset (Fin N)` of size `k = I.card`,
`exp(τ R²) · ∏_{i < N} θ₃(τ b_i²) ≥ exp((k / 2) · (1 + log(2 π R² / k)) - (1 / 2) · ∑_{i ∈ I} 2 log b_i)`. -/
theorem theta3_cover_ge_gaussian_volume {N : ℕ} {b : Fin N → ℝ} (hb : ∀ i : Fin N, 0 < b i)
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) {I : Finset (Fin N)} (hI : I.Nonempty) :
    Real.exp (((I.card : ℝ) / 2) * (1 + Real.log (2 * Real.pi * R ^ 2 / (I.card : ℝ))) -
        (1 / 2) * ∑ i ∈ I, (2 * Real.log (b i))) ≤
      Real.exp (τ * R ^ 2) * ∏ i : Fin N, theta3 (τ * (b i) ^ 2) := by
  set k : ℝ := (I.card : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr hI.card_pos
  have hprod_pos : 0 < ∏ i : Fin N, theta3 (τ * (b i) ^ 2) :=
    Finset.prod_pos fun i _ => theta3_pos (mul_pos hτ (sq_pos_of_pos (hb i)))
  have hlog_sub : ∑ i ∈ I, Real.log (theta3 (τ * (b i) ^ 2)) ≤
      ∑ i : Fin N, Real.log (theta3 (τ * (b i) ^ 2)) := by
    refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
    exact Real.log_nonneg (one_le_theta3 (mul_pos hτ (sq_pos_of_pos (hb i))))
  have hlog_tail : (k / 2) * (Real.log Real.pi - Real.log τ) - (1 / 2) * ∑ i ∈ I, (2 * Real.log (b i)) ≤
      ∑ i ∈ I, Real.log (theta3 (τ * (b i) ^ 2)) := by
    have hpt : ∀ i ∈ I,
        (1 / 2 : ℝ) * (Real.log Real.pi - Real.log τ - 2 * Real.log (b i)) ≤
          Real.log (theta3 (τ * (b i) ^ 2)) := fun i _ => by
      have ha_pos : 0 < τ * (b i) ^ 2 := mul_pos hτ (sq_pos_of_pos (hb i))
      have h1 := Real.log_le_log (Real.sqrt_pos.mpr (div_pos Real.pi_pos ha_pos))
        (sqrt_pi_div_le_theta3 ha_pos)
      rw [Real.log_sqrt (div_pos Real.pi_pos ha_pos).le, Real.log_div Real.pi_pos.ne' ha_pos.ne',
        Real.log_mul hτ.ne' (sq_pos_of_pos (hb i)).ne', Real.log_pow] at h1
      push_cast at h1; linarith only [h1]
    have hsum := Finset.sum_le_sum hpt
    have hsimp : ∑ i ∈ I, (1 / 2 : ℝ) * (Real.log Real.pi - Real.log τ - 2 * Real.log (b i)) =
        (k / 2) * (Real.log Real.pi - Real.log τ) - (1 / 2) * ∑ i ∈ I, (2 * Real.log (b i)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [k]; ring
    linarith only [hsum, hsimp]
  -- Minimize `τ R² - (k / 2) log τ` via `log(k / (2 R² τ)) ≤ k / (2 R² τ) - 1`:
  have hopt : (k / 2) * (1 + Real.log (2 * Real.pi * R ^ 2 / k)) ≤
      τ * R ^ 2 + (k / 2) * (Real.log Real.pi - Real.log τ) := by
    have hu_pos : 0 < 2 * R ^ 2 * τ / k := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos (by positivity : 0 < 2 * R ^ 2 * τ))
    have hlog_eq : Real.log (k / (2 * R ^ 2 * τ)) =
        Real.log k - Real.log (2 * R ^ 2) - Real.log τ := by
      rw [Real.log_div hk_pos.ne' (by positivity), Real.log_mul (by positivity) hτ.ne']; ring
    have hlog_pi : Real.log (2 * Real.pi * R ^ 2 / k) =
        Real.log (2 * R ^ 2) + Real.log Real.pi - Real.log k := by
      rw [Real.log_div (by positivity) hk_pos.ne',
        show 2 * Real.pi * R ^ 2 = (2 * R ^ 2) * Real.pi by ring,
        Real.log_mul (by positivity) Real.pi_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos hu_pos) (by positivity : 0 ≤ k / 2)
    have hlog_u : Real.log (2 * R ^ 2 * τ / k) = Real.log (2 * R ^ 2) + Real.log τ - Real.log k := by
      rw [Real.log_div (by positivity) hk_pos.ne', Real.log_mul (by positivity) hτ.ne']
    have hcancel : (k / 2) * (2 * R ^ 2 * τ / k - 1) = τ * R ^ 2 - k / 2 := by
      field_simp [hk_pos.ne']
    rw [hlog_u] at hmul
    rw [hlog_pi]
    linarith only [hmul, hcancel]
  have hlog_rhs : Real.log (Real.exp (τ * R ^ 2) * ∏ i : Fin N, theta3 (τ * (b i) ^ 2)) =
      τ * R ^ 2 + ∑ i : Fin N, Real.log (theta3 (τ * (b i) ^ 2)) := by
    rw [Real.log_mul (Real.exp_pos _).ne' hprod_pos.ne', Real.log_exp,
      Real.log_prod fun i _ => (theta3_pos (mul_pos hτ (sq_pos_of_pos (hb i)))).ne']
  rw [← Real.log_le_log_iff (Real.exp_pos _) (mul_pos (Real.exp_pos _) hprod_pos),
    Real.log_exp, hlog_rhs]
  linarith only [hlog_sub, hlog_tail, hopt]

/-- Helper: every `z : Fin d → ℤ` with `S.partialNormSq d hd z ≤ S.R ^ 2` belongs to `S.enumLevel d hd`. -/
private lemma mem_enumLevel_of_partialNormSq_le {N : ℕ} (S : BabaiSystem N) :
    ∀ (d : ℕ) (hd : d ≤ N) (z : Fin d → ℤ),
      S.partialNormSq d hd z ≤ S.R ^ 2 → z ∈ S.enumLevel d hd
  | 0, _, z, _ => S.mem_enumLevel_zero z
  | d + 1, hd, z, hz => by
      have hdecomp : z = Fin.snoc (Fin.init z) (z ⟨d, Nat.lt_succ_self d⟩) :=
        (Fin.snoc_init_self z).symm
      have hprev_le : S.partialNormSq d (Nat.le_of_succ_le hd) (Fin.init z) ≤ S.R ^ 2 := by
        have hsq : 0 ≤ (S.b ⟨d, hd⟩ * ((z ⟨d, Nat.lt_succ_self d⟩ : ℝ) + S.shift d hd (Fin.init z))) ^ 2 :=
          sq_nonneg _
        unfold BabaiSystem.partialNormSq at hz
        linarith
      have hinit_mem : Fin.init z ∈ S.enumLevel d (Nat.le_of_succ_le hd) :=
        mem_enumLevel_of_partialNormSq_le S d (Nat.le_of_succ_le hd) (Fin.init z) hprev_le
      have hcand : z ⟨d, Nat.lt_succ_self d⟩ ∈ S.childCandidates d hd (Fin.init z) := by
        rw [S.mem_childCandidates_iff hd (Fin.init z), ← hdecomp]
        exact hz
      rw [hdecomp]
      unfold BabaiSystem.enumLevel
      exact Finset.mem_biUnion.mpr ⟨Fin.init z, hinit_mem, Finset.mem_image.mpr ⟨_, hcand, rfl⟩⟩

/-- Helper: for a shift-vector Babai system `shift d hd _ := c ⟨d, hd⟩`, `partialNormSq d hd z`
equals the exact Euclidean sum `∑ i : Fin d, (b i * (z i + c i))²`. -/
private lemma partialNormSq_const_shift {N : ℕ} (b : Fin N → ℝ) (hb : ∀ i, 0 < b i)
    (c : Fin N → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    let S : BabaiSystem N := ⟨b, hb, fun d hd _ => c ⟨d, hd⟩, R, hR⟩
    ∀ (d : ℕ) (hd : d ≤ N) (z : Fin d → ℤ),
      S.partialNormSq d hd z =
        ∑ i : Fin d, (b ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩ *
          ((z i : ℝ) + c ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩)) ^ 2 := by
  intro S d
  induction d with
  | zero => intro _ _; simp [BabaiSystem.partialNormSq]
  | succ d ih =>
      intro hd z
      rw [BabaiSystem.partialNormSq, ih (Nat.le_of_succ_le hd) (Fin.init z), Fin.sum_univ_castSucc]
      rfl

/-- **Exact Blichfeldt/Lebesgue Volume Lower Bound on Actual Enumeration Tree Cardinality**:
For every `N ≥ 1`, every positive Gram-Schmidt vector `b : Fin N → ℝ`, every `R > 0`, and every
tail length `1 ≤ k ≤ N`, there EXISTS a Babai shift `shift` such that the **actual** finite
enumeration tree `S.EnumNode` satisfies
`(Fintype.card S.EnumNode : ℝ) ≥ R^k · (√π)^k / (Γ(k / 2 + 1) · ∏_{j < k} b_{N - k + j})`. -/
theorem exists_shift_card_enumNode_ge_ball_vol {N : ℕ} (b : Fin N → ℝ) (hb : ∀ i : Fin N, 0 < b i)
    {R : ℝ} (hR : 0 < R) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∃ shift : (d : ℕ) → (hd : d < N) → (Fin d → ℤ) → ℝ,
      let S : BabaiSystem N := ⟨b, hb, shift, R, hR.le⟩
      R ^ k * Real.sqrt Real.pi ^ k /
          (Real.Gamma ((k : ℝ) / 2 + 1) * ∏ j : Fin k, b ⟨N - k + j.1, by omega⟩) ≤
        (Fintype.card S.EnumNode : ℝ) := by
  let V := EuclideanSpace ℝ (Fin k)
  borelize V
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  let b_tail : Fin k → ℝ := fun j => b ⟨N - k + j.1, by omega⟩
  have hb_tail : ∀ j : Fin k, 0 < b_tail j := fun j => hb _
  -- Orthogonal lattice `L = ∑ ℤ · (b_tail j • e_j)` in `V = EuclideanSpace ℝ (Fin k)`:
  let v : Fin k → V := fun j => WithLp.toLp 2 (fun t : Fin k => if t = j then b_tail j else 0)
  have hv_apply : ∀ (i j : Fin k), (v i).ofLp j = if j = i then b_tail i else 0 := fun _ _ => rfl
  have hsum_v : ∀ (g : Fin k → ℝ) (j : Fin k), (∑ i : Fin k, g i • v i).ofLp j = g j * b_tail j := fun g j => by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    have hterm : ∀ i : Fin k, (g i • v i).ofLp j = if j = i then g i * b_tail i else 0 := fun i => by
      change g i * (v i).ofLp j = _
      rw [hv_apply i j]; split_ifs <;> ring
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum_vz : ∀ (z : Fin k → ℤ) (j : Fin k), (∑ i : Fin k, (z i : ℤ) • v i).ofLp j = (z j : ℝ) * b_tail j := fun z j => by
    have heq : (∑ i : Fin k, (z i : ℤ) • v i) = ∑ i : Fin k, (z i : ℝ) • v i :=
      Finset.sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul ℝ (z i) (v i)).symm
    rw [heq, hsum_v]
  have hv_indep : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hj := congrArg (fun x : V => x.ofLp j) hg
    rw [hsum_v, WithLp.ofLp_zero, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_right (hb_tail j).ne'
  have hv_span : Submodule.span ℝ (Set.range v) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hv_indep, Fintype.card_fin, finrank_euclideanSpace_fin]
  let B : Module.Basis (Fin k) ℝ V := Module.Basis.mk hv_indep hv_span.ge
  have hB_eq : ∀ j, B j = v j := fun j => Module.Basis.mk_apply hv_indep hv_span.ge j
  let L : Submodule ℤ V := Submodule.span ℤ (Set.range B)
  have hL_eq : L = spannedLattice v := by
    change Submodule.span ℤ (Set.range B) = Submodule.span ℤ (Set.range v)
    congr 1; ext x; simp [hB_eq]
  have hv_basis : IsBasis v L := by
    rw [hL_eq]; exact ⟨hv_indep, rfl⟩
  have : DiscreteTopology L := hv_basis.isLat
  have : IsZLattice ℝ L := IsZLattice.mk (by
    rw [eq_top_iff, ← hv_span]
    refine Submodule.span_mono fun x hx => ?_
    rcases hx with ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j, hB_eq j⟩)
  have hcov_L : covolume L = ∏ j : Fin k, b_tail j := by
    rw [hv_basis.covol_eq]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hgs_eq : gramSchmidt ℝ v j = v j := by
      rw [gramSchmidtVector_eq_projAlong]; unfold projAlong
      simp only [ContinuousLinearMap.coe_coe]
      have horth : v j ∈ (Submodule.span ℝ (v '' Set.Iio j))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
          (fun c x _ hx => by rw [inner_smul_left, hx, mul_zero]) hu
        rintro _ ⟨i, hi, rfl⟩
        rw [PiLp.inner_apply]
        refine Finset.sum_eq_zero fun t _ => ?_
        have hne : i ≠ j := ne_of_lt hi
        rw [hv_apply i t, hv_apply j t]
        by_cases ht : t = i
        · subst ht; simp [hne]
        · simp [ht]
      exact Submodule.starProjection_eq_self_iff.mpr horth
    rw [hgs_eq, ← Real.sqrt_sq (norm_nonneg (v j)), EuclideanSpace.norm_sq_eq]
    have hsq_term : ∀ t : Fin k, ‖(v j).ofLp t‖ ^ 2 = if t = j then (b_tail j) ^ 2 else 0 := fun t => by
      rw [hv_apply j t]; split_ifs
      · rw [Real.norm_of_nonneg (hb_tail j).le]
      · simp
    simp only [hsq_term, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Real.sqrt_sq (hb_tail j).le]
  -- Periodize `1_{ball 0 R}` over a fundamental domain `Fd` of `L` in `V`:
  obtain ⟨Fd, hFd_meas, -, hFd⟩ := exists_isAddFundamentalDomain L
  let ballSet : Set V := Metric.ball (0 : V) R
  let ind : V → ℝ≥0∞ := ballSet.indicator (fun _ => (1 : ℝ≥0∞))
  have hind_meas : ∀ w : L, Measurable (fun x : V => ind ((w : V) + x)) := fun w =>
    measurable_const.indicator (measurableSet_ball.preimage (continuous_const.add continuous_id).measurable)
  have hlint_eq : ∫⁻ x in Fd, (∑' w : L, ind ((w : V) + x)) = volume ballSet := by
    rw [MeasureTheory.lintegral_tsum (fun w => (hind_meas w).aemeasurable)]
    have h1 := hFd.lintegral_eq_tsum'' ind
    change ∫⁻ x : V, ind x = ∑' w : L, ∫⁻ x in Fd, ind ((w : V) + x) at h1
    rw [← h1]
    exact MeasureTheory.lintegral_indicator_one measurableSet_ball
  have hvol_ball : volume ballSet =
      ENNReal.ofReal (R ^ k * Real.sqrt Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 1)) := by
    dsimp only [ballSet]
    rw [InnerProductSpace.volume_ball, finrank_euclideanSpace_fin]
    have hgam_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    rw [← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hvol_Fd : volume Fd = ENNReal.ofReal (∏ j : Fin k, b_tail j) := by
    rw [volume_eq_covol hFd, hcov_L]
  have hprod_pos : 0 < ∏ j : Fin k, b_tail j := Finset.prod_pos fun j _ => hb_tail j
  have hgam_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  set target : ℝ := R ^ k * Real.sqrt Real.pi ^ k / (Real.Gamma ((k : ℝ) / 2 + 1) * ∏ j : Fin k, b_tail j)
  have htarget_pos : 0 < target := by positivity
  -- Pigeonhole: there exists `x ∈ Fd` where `∑' w : L, ind (w + x) ≥ ofReal target`!
  have hex_x : ∃ x ∈ Fd, ENNReal.ofReal target ≤ ∑' w : L, ind ((w : V) + x) := by
    by_contra hno
    push Not at hno
    -- For every `x ∈ Fd`, `∑' w, ind (w + x) < ofReal target` is a natural number (or `⊤`, ruled out by `< ofReal target`),
    -- so its value is `≤ ofReal (⌈target⌉ - 1)`? Even simpler: `strict` integral inequality on positive measure `Fd`!
    -- Since `x ↦ ∑' w, ind (w + x)` takes values in `ℕ` (`≤ ofReal target`), every `x ∈ Fd` has value `≤ ofReal (target - ε)`?
    -- Better: `∑' w, ind (w + x)` is a `ℕ`-valued function! So `< ofReal target` implies `≤ (Nat.ceil target - 1 : ℝ≥0∞)`!
    set m : ℕ := Nat.ceil target
    have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr htarget_pos).ne'
    have hlt_m : ((m - 1 : ℕ) : ℝ) < target := by
      have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm_pos, Nat.cast_one]
      have hceil := Nat.ceil_lt_add_one htarget_pos.le
      dsimp only [m] at this ⊢; linarith
    have hle_m : ∀ x ∈ Fd, ∑' w : L, ind ((w : V) + x) ≤ ((m - 1 : ℕ) : ℝ≥0∞) := by
      intro x hx
      have hlt_x := hno x hx
      have hfin : ∑' w : L, ind ((w : V) + x) ≠ ⊤ := ne_top_of_lt (hlt_x.trans_le (le_of_lt ENNReal.ofReal_lt_top))
      -- Show `∑' w, ind (w + x)` is a natural number `n`:
      have hsupp_fin : (Function.support (fun w : L => ind ((w : V) + x))).Finite := by
        have hsub : Function.support (fun w : L => ind ((w : V) + x)) ⊆
            {w : L | ‖(w : V) + x‖ < R} := fun w hw => by
          by_contra hnot
          apply hw
          have hnot_ball : (w : V) + x ∉ ballSet := fun hm =>
            hnot (by simpa [ballSet, Metric.mem_ball, dist_zero_right] using hm)
          exact Set.indicator_of_notMem hnot_ball _
        -- Every `w` in `{w : L | ‖w + x‖ < R}` has bounded integer coordinates!
        refine Set.Finite.subset ?_ hsub
        let M : ℤ := Int.ceil ((R + ‖x‖) / (Finset.univ.inf' Finset.univ_nonempty b_tail)) + 1
        have hbmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty b_tail := by
          rw [Finset.lt_inf'_iff]; intro j _; exact hb_tail j
        let box : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-M) M
        let toL : (Fin k → ℤ) → L := fun z => ⟨∑ j : Fin k, (z j : ℤ) • v j, by
          rw [hL_eq]; exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ (z j) (Submodule.subset_span ⟨j, rfl⟩)⟩
        refine (box.image toL).finite_toSet.subset fun w hw => ?_
        have hwnorm : ‖(w : V)‖ ≤ R + ‖x‖ := by
          have := norm_sub_le ((w : V) + x) x
          rw [add_sub_cancel_right] at this
          linarith [show ‖(w : V) + x‖ < R from hw]
        -- Extract integer coordinates `z` of `w ∈ L`:
        have hw_mem : (w : V) ∈ Submodule.span ℤ (Set.range B) := w.2
        have hrepr : ∃ z : Fin k → ℤ, (w : V) = ∑ j : Fin k, (z j : ℤ) • v j := by
          refine ⟨fun j => Int.floor (B.repr (w : V) j), ?_⟩
          have hcoord_int : ∀ j : Fin k, ∃ n : ℤ, B.repr (w : V) j = (n : ℝ) := by
            intro j
            refine Submodule.span_induction ?_ ⟨0, by simp⟩
              (fun a c _ _ ⟨na, ha⟩ ⟨nc, hc⟩ => ⟨na + nc, by rw [map_add, Finsupp.add_apply, ha, hc]; push_cast; rfl⟩)
              (fun s a _ ⟨na, ha⟩ => ⟨s * na, by rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, zsmul_eq_mul, ha]; push_cast; rfl⟩) hw_mem
            rintro _ ⟨i, rfl⟩
            by_cases hij : i = j
            · subst hij; exact ⟨1, by simp⟩
            · exact ⟨0, by simp [hij]⟩
          have hsum := (B.sum_repr (w : V)).symm
          conv_lhs => rw [hsum]
          refine Finset.sum_congr rfl fun j _ => ?_
          obtain ⟨n, hn⟩ := hcoord_int j
          dsimp only
          rw [hn, Int.floor_intCast, hB_eq, Int.cast_smul_eq_zsmul]
        rcases hrepr with ⟨z, hz⟩
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, ?_, Subtype.ext hz.symm⟩)
        refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
        have hcj : |(w : V) j| ≤ ‖(w : V)‖ := PiLp.norm_apply_le (w : V) j
        have hvalj : (w : V) j = (z j : ℝ) * b_tail j := by
          rw [hz]; exact hsum_vz z j
        rw [hvalj, abs_mul, abs_of_pos (hb_tail j)] at hcj
        have hbmin_le : Finset.univ.inf' Finset.univ_nonempty b_tail ≤ b_tail j :=
          Finset.inf'_le _ (Finset.mem_univ j)
        have hzj_abs : |(z j : ℝ)| ≤ (R + ‖x‖) / Finset.univ.inf' Finset.univ_nonempty b_tail := by
          rw [le_div_iff₀ hbmin_pos]
          calc |(z j : ℝ)| * Finset.univ.inf' Finset.univ_nonempty b_tail
              ≤ |(z j : ℝ)| * b_tail j := mul_le_mul_of_nonneg_left hbmin_le (abs_nonneg _)
            _ ≤ R + ‖x‖ := hcj.trans hwnorm
        have hM_ge : (R + ‖x‖) / Finset.univ.inf' Finset.univ_nonempty b_tail ≤ (M : ℝ) := by
          dsimp only [M]; push_cast; linarith [Int.le_ceil ((R + ‖x‖) / Finset.univ.inf' Finset.univ_nonempty b_tail)]
        have habs_M : |(z j : ℝ)| ≤ (M : ℝ) := hzj_abs.trans hM_ge
        rw [abs_le] at habs_M
        exact ⟨by exact_mod_cast habs_M.1, by exact_mod_cast habs_M.2⟩
      have htsum_eq : ∑' w : L, ind ((w : V) + x) = ∑ w ∈ hsupp_fin.toFinset, ind ((w : V) + x) :=
        tsum_eq_sum fun w hw => by by_contra hne; exact hw (hsupp_fin.mem_toFinset.mpr hne)
      rw [htsum_eq] at hlt_x ⊢
      have hcard_eq : ∑ w ∈ hsupp_fin.toFinset, ind ((w : V) + x) = (hsupp_fin.toFinset.card : ℝ≥0∞) := by
        have : ∀ w ∈ hsupp_fin.toFinset, ind ((w : V) + x) = 1 := fun w hw => by
          have hne : ind ((w : V) + x) ≠ 0 := hsupp_fin.mem_toFinset.mp hw
          by_cases hm : (w : V) + x ∈ ballSet
          · simp [ind, hm]
          · exfalso; exact hne (by simp [ind, hm])
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard_eq] at hlt_x ⊢
      have hlt_nat : hsupp_fin.toFinset.card < m := by
        by_contra hge
        have hge' : m ≤ hsupp_fin.toFinset.card := not_lt.mp hge
        have hle_real : target ≤ (hsupp_fin.toFinset.card : ℝ) :=
          (Nat.le_ceil target).trans (by exact_mod_cast hge')
        have hle_enn : ENNReal.ofReal target ≤ (hsupp_fin.toFinset.card : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hle_real
        exact not_lt_of_ge hle_enn hlt_x
      exact_mod_cast (show hsupp_fin.toFinset.card ≤ m - 1 by omega)
    have hbound : volume ballSet ≤ ((m - 1 : ℕ) : ℝ≥0∞) * volume Fd := by
      rw [← hlint_eq]
      calc ∫⁻ x in Fd, ∑' w : L, ind ((w : V) + x)
          ≤ ∫⁻ _x in Fd, ((m - 1 : ℕ) : ℝ≥0∞) := MeasureTheory.setLIntegral_mono' hFd_meas hle_m
        _ = ((m - 1 : ℕ) : ℝ≥0∞) * volume Fd := by simp
    rw [hvol_ball, hvol_Fd, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hbound
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hprod_pos.le)).mp hbound
    have hstrict : ((m - 1 : ℕ) : ℝ) * ∏ j : Fin k, b_tail j <
        R ^ k * Real.sqrt Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 1) := by
      have := mul_lt_mul_of_pos_right hlt_m hprod_pos
      have heq : target * ∏ j : Fin k, b_tail j = R ^ k * Real.sqrt Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 1) := by
        dsimp only [target]; field_simp [hgam_pos.ne', hprod_pos.ne']
      linarith
    linarith
  obtain ⟨x, _, hx_ge⟩ := hex_x
  -- Define constant Babai shift vector `c : Fin N → ℝ` from `x` on the tail `[N - k, N)` and `0` on `[0, N - k)`:
  let c : Fin N → ℝ := fun i =>
    if h : N - k ≤ i.1 then x ⟨i.1 - (N - k), by omega⟩ / b_tail ⟨i.1 - (N - k), by omega⟩ else 0
  refine ⟨fun d hd _ => c ⟨d, hd⟩, ?_⟩
  intro S
  -- Every `w ∈ L` with `(w : V) + x ∈ ballSet` yields a distinct element of `S.enumLevel N le_rfl`!
  let toZ : (Fin k → ℤ) → (Fin N → ℤ) := fun z i =>
    if h : N - k ≤ i.1 then z ⟨i.1 - (N - k), by omega⟩ else 0
  have htoZ_inj : Function.Injective toZ := by
    intro z₁ z₂ heq
    funext j
    have h1 := congrFun heq ⟨N - k + j.1, by omega⟩
    simp only [toZ, show N - k ≤ N - k + j.1 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta] at h1
    exact h1
  let L_to_z : L → (Fin k → ℤ) := fun w j => Int.floor (B.repr (w : V) j)
  have hLz_repr : ∀ w : L, (w : V) = ∑ j : Fin k, (L_to_z w j : ℤ) • v j := by
    intro w
    have hcoord_int : ∀ j : Fin k, ∃ n : ℤ, B.repr (w : V) j = (n : ℝ) := by
      intro j
      refine Submodule.span_induction ?_ ⟨0, by simp⟩
        (fun a c _ _ ⟨na, ha⟩ ⟨nc, hc⟩ => ⟨na + nc, by rw [map_add, Finsupp.add_apply, ha, hc]; push_cast; rfl⟩)
        (fun s a _ ⟨na, ha⟩ => ⟨s * na, by rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, zsmul_eq_mul, ha]; push_cast; rfl⟩) w.2
      rintro _ ⟨i, rfl⟩
      by_cases hij : i = j
      · subst hij; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hij]⟩
    have hsum := (B.sum_repr (w : V)).symm
    conv_lhs => rw [hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨n, hn⟩ := hcoord_int j
    dsimp only [L_to_z]
    rw [hn, Int.floor_intCast, hB_eq, Int.cast_smul_eq_zsmul]
  have hLz_inj : Function.Injective L_to_z := fun w₁ w₂ heq => by
    apply Subtype.ext
    rw [hLz_repr w₁, hLz_repr w₂, heq]
  have hmem_level : ∀ w : L, (w : V) + x ∈ ballSet → toZ (L_to_z w) ∈ S.enumLevel N le_rfl := by
    intro w hw
    refine mem_enumLevel_of_partialNormSq_le S N le_rfl (toZ (L_to_z w)) ?_
    rw [partialNormSq_const_shift b hb c R hR.le N le_rfl (toZ (L_to_z w))]
    have hball_sq : ∑ j : Fin k, ((w : V) j + x j) ^ 2 ≤ R ^ 2 := by
      have hnorm : ‖(w : V) + x‖ < R := by simpa [ballSet, Metric.mem_ball, dist_zero_right] using hw
      have hsq : ‖(w : V) + x‖ ^ 2 ≤ R ^ 2 := (pow_le_pow_left₀ (norm_nonneg _) hnorm.le 2)
      rw [EuclideanSpace.norm_sq_eq] at hsq
      refine (Finset.sum_le_sum fun j _ => ?_).trans hsq
      rw [PiLp.add_apply, Real.norm_eq_abs, sq_abs]
    have hsum_eq : ∑ i : Fin N, (b i * ((toZ (L_to_z w) i : ℝ) + c i)) ^ 2 =
        ∑ j : Fin k, ((w : V) j + x j) ^ 2 := by
      have hsplit : ∑ i : Fin N, (b i * ((toZ (L_to_z w) i : ℝ) + c i)) ^ 2 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N => N - k ≤ i.1),
            (b i * ((toZ (L_to_z w) i : ℝ) + c i)) ^ 2 := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hni => ?_
        have hlt : ¬ N - k ≤ i.1 := by simpa using hni
        simp only [toZ, c, hlt, ↓reduceDIte, Int.cast_zero, add_zero, mul_zero, zero_pow two_ne_zero]
      rw [hsplit]
      refine Finset.sum_bij (fun i hi => ⟨i.1 - (N - k), by have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h => by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv : i₁.1 - (N - k) = i₂.1 - (N - k) := congrArg (Fin.val : Fin k → ℕ) h
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨N - k + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (Nat.add_sub_cancel_left (N - k) j.1)⟩)
        (fun i hi => ?_)
      have hge : N - k ≤ i.1 := (Finset.mem_filter.mp hi).2
      set j : Fin k := ⟨i.1 - (N - k), by omega⟩
      have hi_eq : (⟨N - k + j.1, by omega⟩ : Fin N) = i := Fin.ext (Nat.add_sub_of_le hge)
      have hb_eq : b i = b_tail j := by dsimp only [b_tail]; rw [hi_eq]
      have hwj : (w : V) j = (L_to_z w j : ℝ) * b_tail j := by
        conv_lhs => rw [hLz_repr w]
        exact hsum_vz (L_to_z w) j
      simp only [toZ, c, hge, ↓reduceDIte]
      rw [hb_eq, hwj]
      congr 1
      have hbt_ne : b_tail j ≠ 0 := (hb_tail j).ne'
      change b_tail j * ((L_to_z w j : ℝ) + x j / b_tail j) = (L_to_z w j : ℝ) * b_tail j + x j
      field_simp [hbt_ne]
    rw [hsum_eq]; exact hball_sq
  -- Bound `∑' w : L, ind (w + x) ≤ ((S.enumLevel N le_rfl).card : ℝ≥0∞)`:
  have htsum_le : ∑' w : L, ind ((w : V) + x) ≤ ((S.enumLevel N le_rfl).card : ℝ≥0∞) := by
    let phi : L → Fin N → ℤ := fun w => toZ (L_to_z w)
    have hphi_inj : Function.Injective phi := htoZ_inj.comp hLz_inj
    have hsupp : ∀ w : L, ind ((w : V) + x) ≠ 0 → phi w ∈ S.enumLevel N le_rfl := fun w hw => by
      have hmem : (w : V) + x ∈ ballSet := by
        by_contra hnot; exact hw (by simp [ind, hnot])
      exact hmem_level w hmem
    let hit : Finset L := (S.enumLevel N le_rfl).preimage phi (fun a _ b _ h => hphi_inj h)
    rw [tsum_eq_sum (s := hit) fun w hw => by
      by_contra hne
      exact hw (Finset.mem_preimage.mpr (hsupp w hne))]
    calc ∑ w ∈ hit, ind ((w : V) + x)
        ≤ ∑ _w ∈ hit, (1 : ℝ≥0∞) := Finset.sum_le_sum fun w _ => by
            by_cases hm : (w : V) + x ∈ ballSet <;> simp [ind, hm]
      _ = (hit.card : ℝ≥0∞) := by simp
      _ ≤ ((S.enumLevel N le_rfl).card : ℝ≥0∞) := by
            exact_mod_cast Finset.card_le_card_of_injOn phi (fun w hw => Finset.mem_preimage.mp hw)
              (fun a _ b _ h => hphi_inj h)
  have hlevel_le_node : (S.enumLevel N le_rfl).card ≤ Fintype.card S.EnumNode := by
    rw [S.card_enumNode_eq]
    exact Finset.single_le_sum (f := fun d : Fin (N + 1) => (S.enumLevel d.1 (Nat.le_of_lt_succ d.2)).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨N, Nat.lt_succ_self N⟩)
  have henn : ENNReal.ofReal target ≤ (Fintype.card S.EnumNode : ℝ≥0∞) :=
    hx_ge.trans (htsum_le.trans (by exact_mod_cast hlevel_le_node))
  rw [← ENNReal.ofReal_natCast] at henn
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp henn

/-- Canonical ML-KEM-512 `q`-ary Z-shape Gram-Schmidt norms at log-squared slope `s`
(`z_i = max 0 (min (2 log 3329) (log 3329 + (511.5 - i) * s))`, `b_i = exp(z_i / 2)`). -/
noncomputable def zshapeNorms (s : ℝ) : Fin 1024 → ℝ :=
  fun i => Real.exp ((1 / 2 : ℝ) * max 0 (min (2 * Real.log 3329) (Real.log 3329 + (511.5 - (i.1 : ℝ)) * s)))

lemma zshapeNorms_pos (s : ℝ) (i : Fin 1024) : 0 < zshapeNorms s i := Real.exp_pos _

/-- The ML-KEM-512 Babai enumeration system (`N = 1024, R = √1785`) on `zshapeNorms s`. -/
noncomputable def zshapeSystem (s : ℝ)
    (shift : (d : ℕ) → (hd : d < 1024) → (Fin d → ℤ) → ℝ) : BabaiSystem 1024 :=
  ⟨zshapeNorms s, zshapeNorms_pos s, shift, Real.sqrt 1785, Real.sqrt_nonneg 1785⟩

/-- Provable Blichfeldt Mordell/BKZ/Slide log-squared slope at blocksize `β`:
`s_B(β) = 2 * log(gammaB β) / (β - 1)`. -/
noncomputable def blichfeldtSlope (β : ℕ) : ℝ :=
  2 * Real.log (gammaB β) / ((β : ℝ) - 1)

/-- Sharpest possible Minkowski–Hlawka / Gaussian-Heuristic log-squared slope at blocksize `β`:
`s_MH(β) = 2 * log(max (exp 1) (β / (2 π e))) / (β - 1)`. -/
noncomputable def minkowskiHlawkaSlope (β : ℕ) : ℝ :=
  2 * Real.log (max (Real.exp 1) ((β : ℝ) / (2 * Real.pi * Real.exp 1))) / ((β : ℝ) - 1)

/-- **Unified Z-Shape Tail Lower Bound**:
For ANY ML-KEM-512 Z-shape slope `s ≥ 0.01619`:
1. There EXISTS a Babai shift `shift` such that the **actual** enumeration tree satisfies
   `(Fintype.card (zshapeSystem s shift).EnumNode : ℝ) > 2 ^ 526`,
   hence `√(Fintype.card (zshapeSystem s shift).EnumNode : ℝ) > 2 ^ 263 > 2 ^ 256`
   and `16 * √(1024 * Fintype.card (zshapeSystem s shift).EnumNode : ℝ) > 2 ^ 272 > 2 ^ 256`;
2. For **every** `τ > 0`, the Chernoff `θ₃` cover satisfies
   `exp(τ * 1785) * ∏ i, θ₃(τ * (zshapeNorms s i)²) > 2 ^ 526`. -/
theorem zshape_tail_lower_bound_of_slope {s : ℝ} (hs : (0.01619 : ℝ) ≤ s) :
    (∃ shift : (d : ℕ) → (hd : d < 1024) → (Fin d → ℤ) → ℝ,
      (2 : ℝ) ^ (526 : ℕ) < (Fintype.card (zshapeSystem s shift).EnumNode : ℝ) ∧
      (2 : ℝ) ^ (263 : ℕ) < Real.sqrt (Fintype.card (zshapeSystem s shift).EnumNode : ℝ) ∧
      (2 : ℝ) ^ (272 : ℕ) < 16 * Real.sqrt ((1024 : ℝ) * (Fintype.card (zshapeSystem s shift).EnumNode : ℝ))) ∧
    (∀ τ : ℝ, 0 < τ →
      (2 : ℝ) ^ (526 : ℕ) < Real.exp (τ * 1785) * ∏ i : Fin 1024, theta3 (τ * (zshapeNorms s i) ^ 2)) := by
  have hcore := sub256_core_logs
  have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hln3_lo : (1.098604 : ℝ) ≤ Real.log 3 := hcore.1
  have hln3_hi : Real.log 3 ≤ 1.098621 := hcore.2.1
  have hlnpi_lo : (1.143646 : ℝ) ≤ Real.log Real.pi := hcore.2.2.1
  have hlog3329 : Real.log (3329 : ℝ) ≤ 8.11376 := hcore.2.2.2.2.2.1
  -- Numeric bounds on `log 1785` (lower) and `log 123` (upper):
  have hlog1785_lo : (7.4865 : ℝ) ≤ Real.log 1785 := by
    have h1728 : Real.log (1728 : ℝ) = 6 * Real.log 2 + 3 * Real.log 3 := by
      rw [show (1728 : ℝ) = (2 : ℝ) ^ (6 : ℕ) * (3 : ℝ) ^ (3 : ℕ) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
    have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1728 / 1785)
    rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
    linarith only [h1728, hdiv, hln2_lo, hln3_lo]
  have hlog123_hi : Real.log (123 : ℝ) ≤ 4.8130 := by
    have h128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
      rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 123 / 128)
    rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
    linarith only [h128, hdiv, hln2_hi]
  -- Upper bound the tail log-sum `∑_{j : Fin 246} 2 * log (zshapeNorms s ⟨778 + j, _⟩) ≤ 447.651`:
  have htail_sum : ∑ j : Fin 246, (2 * Real.log (zshapeNorms s ⟨1024 - 246 + j.1, by omega⟩)) ≤ 447.651 := by
    have hpt : ∀ j : Fin 246,
        2 * Real.log (zshapeNorms s ⟨1024 - 246 + j.1, by omega⟩) ≤
          if j.1 < 235 then 8.11376 - (266.5 + (j.1 : ℝ)) * 0.01619 else 0 := by
      intro j
      unfold zshapeNorms
      rw [Real.log_exp]
      have hhalf : 2 * ((1 / 2 : ℝ) * max 0 (min (2 * Real.log 3329) (Real.log 3329 + (511.5 - ((1024 - 246 + j.1 : ℕ) : ℝ)) * s))) =
          max 0 (min (2 * Real.log 3329) (Real.log 3329 + (511.5 - ((1024 - 246 + j.1 : ℕ) : ℝ)) * s)) := by ring
      rw [hhalf]
      have hcast : (511.5 - ((1024 - 246 + j.1 : ℕ) : ℝ)) = -(266.5 + (j.1 : ℝ)) := by
        rw [show 1024 - 246 = 778 by omega]; push_cast; ring
      rw [hcast]
      have hlin_le : Real.log 3329 + -(266.5 + (j.1 : ℝ)) * s ≤ 8.11376 - (266.5 + (j.1 : ℝ)) * 0.01619 := by
        have hpos_coef : (0 : ℝ) ≤ 266.5 + (j.1 : ℝ) := by positivity
        nlinarith only [hlog3329, hs, hpos_coef]
      have hmin_le : min (2 * Real.log 3329) (Real.log 3329 + -(266.5 + (j.1 : ℝ)) * s) ≤
          8.11376 - (266.5 + (j.1 : ℝ)) * 0.01619 := (min_le_right _ _).trans hlin_le
      split_ifs with hj
      · have hj_le : (j.1 : ℝ) ≤ 234 := by exact_mod_cast (by omega : j.1 ≤ 234)
        exact max_le (by linarith only [hj_le]) hmin_le
      · have hj_ge : (235 : ℝ) ≤ j.1 := by exact_mod_cast (by omega : 235 ≤ j.1)
        exact max_le le_rfl (hmin_le.trans (by linarith only [hj_ge]))
    have hsum1 : ∑ j : Fin 246, (2 * Real.log (zshapeNorms s ⟨1024 - 246 + j.1, by omega⟩)) ≤
        ∑ j : Fin 246, (if j.1 < 235 then (8.11376 : ℝ) - (266.5 + (j.1 : ℝ)) * 0.01619 else 0) :=
      Finset.sum_le_sum fun j _ => hpt j
    -- Evaluate `∑_{j : Fin 246} (if j < 235 then 8.11376 - (266.5 + j) * 0.01619 else 0)`:
    have hsum_eval : (∑ j : Fin 246, if j.1 < 235 then (8.11376 : ℝ) - (266.5 + (j.1 : ℝ)) * 0.01619 else 0) =
        235 * (8.11376 - 266.5 * 0.01619) - 0.01619 * ((235 * 234 / 2 : ℕ) : ℝ) := by
      have hfilt : (∑ j : Fin 246, if j.1 < 235 then (8.11376 : ℝ) - (266.5 + (j.1 : ℝ)) * 0.01619 else 0) =
          ∑ n ∈ Finset.range 235, ((8.11376 : ℝ) - (266.5 + (n : ℝ)) * 0.01619) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ => j.1)
          (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hfilt]
      have hlin : ∑ n ∈ Finset.range 235, ((8.11376 : ℝ) - (266.5 + (n : ℝ)) * 0.01619) =
          ∑ n ∈ Finset.range 235, ((8.11376 - 266.5 * 0.01619 : ℝ) - 0.01619 * (n : ℝ)) := by
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [hlin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
      have hgauss : ∑ n ∈ Finset.range 235, (n : ℝ) = ((235 * 234 / 2 : ℕ) : ℝ) := by
        have hrec : ∀ m : ℕ, ∑ n ∈ Finset.range m, (n : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := fun m => by
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        rw [hrec 235]; norm_num
      rw [hgauss]; norm_num
    rw [hsum_eval] at hsum1
    norm_num at hsum1
    linarith only [hsum1]
  constructor
  · -- Part 1: Actual `Fintype.card S.EnumNode > 2^526` via `exists_shift_card_enumNode_ge_ball_vol` at `k = 246`:
    obtain ⟨shift, hvol⟩ := exists_shift_card_enumNode_ge_ball_vol (zshapeNorms s) (zshapeNorms_pos s)
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1785)) (k := 246) (by omega) (by omega)
    refine ⟨shift, ?_⟩
    set C : ℝ := (Fintype.card (zshapeSystem s shift).EnumNode : ℝ)
    have hvol_C : (Real.sqrt 1785) ^ (246 : ℕ) * Real.sqrt Real.pi ^ (246 : ℕ) /
        (Real.Gamma ((246 : ℝ) / 2 + 1) * ∏ j : Fin 246, zshapeNorms s ⟨1024 - 246 + j.1, by omega⟩) ≤ C := hvol
    have hgam := gamma_one_add_half_le 246 (by omega)
    have hgam_eq : Real.Gamma ((246 : ℝ) / 2 + 1) = Real.Gamma (1 + (246 : ℝ) / 2) := by ring_nf
    have hgam_pos : 0 < Real.Gamma ((246 : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hprod_pos : 0 < ∏ j : Fin 246, zshapeNorms s ⟨1024 - 246 + j.1, by omega⟩ :=
      Finset.prod_pos fun _ _ => zshapeNorms_pos s _
    have hvol_pos : 0 < (Real.sqrt 1785) ^ (246 : ℕ) * Real.sqrt Real.pi ^ (246 : ℕ) /
        (Real.Gamma ((246 : ℝ) / 2 + 1) * ∏ j : Fin 246, zshapeNorms s ⟨1024 - 246 + j.1, by omega⟩) := by
      positivity
    have hC_pos : 0 < C := lt_of_lt_of_le hvol_pos hvol_C
    -- Take log of the ball-volume quotient:
    have hlog_vol : (526 : ℝ) * Real.log 2 < Real.log C := by
      have h1 := Real.log_le_log hvol_pos hvol_C
      have hnum_eq : (Real.sqrt 1785) ^ (246 : ℕ) * Real.sqrt Real.pi ^ (246 : ℕ) =
          (1785 : ℝ) ^ (123 : ℕ) * Real.pi ^ (123 : ℕ) := by
        rw [show (246 : ℕ) = 2 * 123 by norm_num, pow_mul, pow_mul,
          Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_nonneg]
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
      have hlog_prod : Real.log (∏ j : Fin 246, zshapeNorms s ⟨1024 - 246 + j.1, by omega⟩) ≤ 447.651 / 2 := by
        rw [Real.log_prod fun _ _ => (zshapeNorms_pos s _).ne']
        have h2 : 2 * ∑ j : Fin 246, Real.log (zshapeNorms s ⟨1024 - 246 + j.1, by omega⟩) =
            ∑ j : Fin 246, 2 * Real.log (zshapeNorms s ⟨1024 - 246 + j.1, by omega⟩) := by
          rw [Finset.mul_sum]
        linarith only [htail_sum, h2]
      rw [hnum_eq, Real.log_div (by positivity) (mul_pos hgam_pos hprod_pos).ne',
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul hgam_pos.ne' hprod_pos.ne'] at h1
      push_cast at h1
      linarith only [h1, hlog_gam, hlog_prod, hlog1785_lo, hlog123_hi, hlnpi_lo, hln3_hi, hln2_hi]
    have hC_gt : (2 : ℝ) ^ (526 : ℕ) < C := by
      rw [← Real.log_lt_log_iff (pow_pos (by norm_num) 526) hC_pos, Real.log_pow]
      push_cast; exact hlog_vol
    have hsqrt_gt : (2 : ℝ) ^ (263 : ℕ) < Real.sqrt C := by
      have hsq : ((2 : ℝ) ^ (263 : ℕ)) ^ 2 < (Real.sqrt C) ^ 2 := by
        rw [Real.sq_sqrt hC_pos.le, ← pow_mul]; simpa using hC_gt
      nlinarith only [hsq, Real.sqrt_nonneg C, show (0 : ℝ) < (2 : ℝ) ^ (263 : ℕ) by positivity]
    have hM_gt : (2 : ℝ) ^ (272 : ℕ) < 16 * Real.sqrt ((1024 : ℝ) * C) := by
      have heq : 16 * Real.sqrt ((1024 : ℝ) * C) = (2 : ℝ) ^ (9 : ℕ) * Real.sqrt C := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1024 : ℝ) = 32 by
          rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
      rw [heq, show (272 : ℕ) = 9 + 263 by norm_num, pow_add]
      exact mul_lt_mul_of_pos_left hsqrt_gt (by positivity)
    exact ⟨hC_gt, hsqrt_gt, hM_gt⟩
  · -- Part 2: Every `τ > 0` has `θ₃` cover `> 2^526` via `theta3_cover_ge_gaussian_volume`:
    intro τ hτ
    let fIdx : Fin 246 → Fin 1024 := fun j => ⟨1024 - 246 + j.1, by omega⟩
    have hfIdx_inj : Function.Injective fIdx := fun j₁ j₂ h => Fin.ext (by
      have := congrArg (Fin.val : Fin 1024 → ℕ) h; dsimp [fIdx] at this; omega)
    let I : Finset (Fin 1024) := Finset.univ.image fIdx
    have hI_card : I.card = 246 := by
      rw [Finset.card_image_of_injective _ hfIdx_inj, Finset.card_fin]
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
    have hlb := theta3_cover_ge_gaussian_volume (zshapeNorms_pos s)
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1785)) hτ hI_ne
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1785), hI_card] at hlb
    have hsum_I : ∑ i ∈ I, 2 * Real.log (zshapeNorms s i) =
        ∑ j : Fin 246, 2 * Real.log (zshapeNorms s ⟨1024 - 246 + j.1, by omega⟩) :=
      Finset.sum_image (fun a _ b _ h => hfIdx_inj h)
    rw [hsum_I] at hlb
    have hexp_gt : (2 : ℝ) ^ (526 : ℕ) <
        Real.exp (((246 : ℝ) / 2) * (1 + Real.log (2 * Real.pi * 1785 / (246 : ℝ))) -
          (1 / 2) * ∑ j : Fin 246, 2 * Real.log (zshapeNorms s ⟨1024 - 246 + j.1, by omega⟩)) := by
      rw [← Real.log_lt_log_iff (pow_pos (by norm_num) 526) (Real.exp_pos _), Real.log_pow, Real.log_exp]
      have hdiv_eq : 2 * Real.pi * 1785 / (246 : ℝ) = Real.pi * 1785 / 123 := by ring
      rw [hdiv_eq, Real.log_div (by positivity) (by norm_num),
        Real.log_mul Real.pi_pos.ne' (by norm_num)]
      push_cast
      linarith only [htail_sum, hlog1785_lo, hlog123_hi, hlnpi_lo, hln2_hi]
    exact hexp_gt.trans_le hlb

/-- **Calculus Monotonicity**: For `c > 0`, `b ≥ 0`, and `x₀ ≥ 2` with `x₀ + b ≥ exp 1 * c`,
the slope `x ↦ log((x + b) / c) / (x - 1)` is antitone on `[x₀, ∞)`. -/
private lemma antitoneOn_log_div_sub_one {c b x₀ : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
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

/-- For **every** blocksize `2 ≤ β ≤ 512`, `blichfeldtSlope β ≥ 0.01619`. -/
theorem blichfeldtSlope_ge_of_le_512 {β : ℕ} (hβ2 : 2 ≤ β) (hβ512 : β ≤ 512) :
    (0.01619 : ℝ) ≤ blichfeldtSlope β := by
  have hpi_e_pos : 0 < Real.pi * Real.exp 1 := mul_pos Real.pi_pos (Real.exp_pos 1)
  have he_bound : Real.exp 1 * (Real.pi * Real.exp 1) ≤ (2 : ℝ) + 24 := by
    have hpi := Real.pi_lt_d4
    have he := Real.exp_one_lt_d9
    have hpi0 := Real.pi_pos
    have he0 := Real.exp_pos 1
    nlinarith [sq_nonneg (Real.exp 1 - 2.72)]
  have hanti := antitoneOn_log_div_sub_one (c := Real.pi * Real.exp 1) (b := 24) (x₀ := 2)
    hpi_e_pos (by norm_num) le_rfl he_bound
  have hle : Real.log (((512 : ℝ) + 24) / (Real.pi * Real.exp 1)) / ((512 : ℝ) - 1) ≤
      Real.log (((β : ℝ) + 24) / (Real.pi * Real.exp 1)) / ((β : ℝ) - 1) :=
    hanti (Set.mem_Ici.mpr (by exact_mod_cast hβ2)) (Set.mem_Ici.mpr (by norm_num)) (by exact_mod_cast hβ512)
  have h512_ge : (0.01619 : ℝ) ≤ 2 * (Real.log (((512 : ℝ) + 24) / (Real.pi * Real.exp 1)) / ((512 : ℝ) - 1)) := by
    have hcore := sub256_core_logs
    have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h512_log : Real.log (512 : ℝ) = 9 * Real.log 2 := by
      rw [show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have h536_log : (6.2831 : ℝ) ≤ Real.log (536 : ℝ) := by
      have hdiv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 512 / 536)
      rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
      linarith only [h512_log, hdiv, hln2_lo]
    rw [show (512 : ℝ) + 24 = 536 by norm_num,
      Real.log_div (by norm_num) hpi_e_pos.ne',
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    linarith only [h536_log, hcore.2.2.2.1]
  unfold blichfeldtSlope gammaB
  rw [mul_div_assoc]
  linarith only [hle, h512_ge]

/-- For **every** blocksize `2 ≤ β ≤ 384`, `minkowskiHlawkaSlope β ≥ 0.01619`. -/
theorem minkowskiHlawkaSlope_ge_of_le_384 {β : ℕ} (hβ2 : 2 ≤ β) (hβ384 : β ≤ 384) :
    (0.01619 : ℝ) ≤ minkowskiHlawkaSlope β := by
  have h2pie_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  by_cases h47 : β ≤ 47
  · -- For `2 ≤ β ≤ 47`, `log(max (exp 1) _) ≥ 1`, so `2 * log(...) / (β - 1) ≥ 2 / 46 > 0.01619`.
    unfold minkowskiHlawkaSlope
    have hlog1 : (1 : ℝ) ≤ Real.log (max (Real.exp 1) ((β : ℝ) / (2 * Real.pi * Real.exp 1))) := by
      have := Real.log_le_log (Real.exp_pos 1) (le_max_left (Real.exp 1) ((β : ℝ) / (2 * Real.pi * Real.exp 1)))
      rwa [Real.log_exp] at this
    have hβ_ge2 : (2 : ℝ) ≤ β := by exact_mod_cast hβ2
    have hβ_le47 : (β : ℝ) ≤ 47 := by exact_mod_cast h47
    have hβ1_pos : (0 : ℝ) < (β : ℝ) - 1 := by linarith only [hβ_ge2]
    have hβ1_le : (β : ℝ) - 1 ≤ 46 := by linarith only [hβ_le47]
    rw [le_div_iff₀ hβ1_pos]
    nlinarith only [hlog1, hβ1_le]
  · -- For `47 < β ≤ 384`, `β / (2 π e) ≥ e`, so `antitoneOn_log_div_sub_one` applies directly!
    have hβ47 : (47 : ℝ) ≤ β := by exact_mod_cast (by omega : 47 ≤ β)
    have he_bound : Real.exp 1 * (2 * Real.pi * Real.exp 1) ≤ (47 : ℝ) + 0 := by
      have hpi := Real.pi_lt_d4
      have he := Real.exp_one_lt_d9
      have hpi0 := Real.pi_pos
      have he0 := Real.exp_pos 1
      nlinarith [sq_nonneg (Real.exp 1 - 2.72)]
    have hanti := antitoneOn_log_div_sub_one (c := 2 * Real.pi * Real.exp 1) (b := 0) (x₀ := 47)
      h2pie_pos le_rfl (by norm_num) he_bound
    have hle : Real.log ((384 : ℝ) / (2 * Real.pi * Real.exp 1)) / ((384 : ℝ) - 1) ≤
        Real.log ((β : ℝ) / (2 * Real.pi * Real.exp 1)) / ((β : ℝ) - 1) := by
      simpa using hanti (Set.mem_Ici.mpr hβ47) (Set.mem_Ici.mpr (by norm_num)) (by exact_mod_cast hβ384)
    have hmax_ge : Real.log ((β : ℝ) / (2 * Real.pi * Real.exp 1)) ≤
        Real.log (max (Real.exp 1) ((β : ℝ) / (2 * Real.pi * Real.exp 1))) :=
      Real.log_le_log (div_pos (by linarith) h2pie_pos) (le_max_right _ _)
    have h384_ge : (0.01619 : ℝ) ≤
        2 * (Real.log ((384 : ℝ) / (2 * Real.pi * Real.exp 1)) / ((384 : ℝ) - 1)) := by
      have hcore := sub256_core_logs
      have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have h192 : Real.log (192 : ℝ) = 6 * Real.log 2 + Real.log 3 := by
        rw [show (192 : ℝ) = (2 : ℝ) ^ (6 : ℕ) * 3 by norm_num,
          Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
      have hsimp : (384 : ℝ) / (2 * Real.pi * Real.exp 1) = 192 / (Real.pi * Real.exp 1) := by ring
      rw [hsimp, Real.log_div (by norm_num) (mul_pos Real.pi_pos (Real.exp_pos 1)).ne',
        Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
      linarith only [h192, hln2_lo, hcore.1, hcore.2.2.2.1]
    have hβ1_pos : (0 : ℝ) < (β : ℝ) - 1 := by linarith
    have hdiv_mono : Real.log ((β : ℝ) / (2 * Real.pi * Real.exp 1)) / ((β : ℝ) - 1) ≤
        Real.log (max (Real.exp 1) ((β : ℝ) / (2 * Real.pi * Real.exp 1))) / ((β : ℝ) - 1) :=
      div_le_div_of_nonneg_right hmax_ge hβ1_pos.le
    unfold minkowskiHlawkaSlope
    rw [mul_div_assoc]
    linarith only [hle, hdiv_mono, h384_ge]

/-- **UNCONDITIONAL ALL-`β` LOWER BOUND (Blichfeldt Slope vs. Any `≥ 2^(β/2)` SVP Solver)**:
Across **every** blocksize `β ∈ [2, 1024]` (no hardcoded `β`!), for the canonical ML-KEM-512
`q`-ary Z-shape basis at the provable Blichfeldt slope `blichfeldtSlope β`:
1. There EXISTS a Babai shift `shift` such that
   `max (√|EnumNode|, 2^(β / 2)) > 2^256` (and `max (16 √(1024 · |EnumNode|), 2^(β / 2)) > 2^256`);
2. For **every** `τ > 0`, `max (√(θ₃ cover), 2^(β / 2)) > 2^256`.

In particular, **no** provable SVP solver running in time `≥ 2^(β / 2)` (which includes classical
ADRS `2^β`, Voronoi `2^(2β)`, zero-QRAM quantum enumeration `β^(β/(4e))`, and even hypothetical
`2^(β/2)` quantum ADRS) can ever discharge a `< 2^256` ML-KEM-512 lattice-reduction + Montanaro
attack at any blocksize `β`. -/
theorem mlkem512_blichfeldt_zshape_lower_bound_all_beta
    (β : ℕ) (hβ2 : 2 ≤ β) (hβ1024 : β ≤ 1024) :
    (∃ shift : (d : ℕ) → (hd : d < 1024) → (Fin d → ℤ) → ℝ,
      (2 : ℝ) ^ (256 : ℕ) <
        max (Real.sqrt (Fintype.card (zshapeSystem (blichfeldtSlope β) shift).EnumNode : ℝ))
          ((2 : ℝ) ^ ((β : ℝ) / 2)) ∧
      (2 : ℝ) ^ (256 : ℕ) <
        max (16 * Real.sqrt ((1024 : ℝ) * (Fintype.card (zshapeSystem (blichfeldtSlope β) shift).EnumNode : ℝ)))
          ((2 : ℝ) ^ ((β : ℝ) / 2))) ∧
    (∀ τ : ℝ, 0 < τ →
      (2 : ℝ) ^ (256 : ℕ) <
        max (Real.sqrt (Real.exp (τ * 1785) * ∏ i : Fin 1024, theta3 (τ * (zshapeNorms (blichfeldtSlope β) i) ^ 2)))
          ((2 : ℝ) ^ ((β : ℝ) / 2))) := by
  by_cases h512 : β ≤ 512
  · have hs := blichfeldtSlope_ge_of_le_512 hβ2 h512
    obtain ⟨⟨shift, _, hsqrt, hM⟩, hth⟩ := zshape_tail_lower_bound_of_slope hs
    have h256_lt_263 : (2 : ℝ) ^ (256 : ℕ) < (2 : ℝ) ^ (263 : ℕ) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have h256_lt_272 : (2 : ℝ) ^ (256 : ℕ) < (2 : ℝ) ^ (272 : ℕ) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    refine ⟨⟨shift, lt_max_of_lt_left (h256_lt_263.trans hsqrt), lt_max_of_lt_left (h256_lt_272.trans hM)⟩, ?_⟩
    intro τ hτ
    have hcov := hth τ hτ
    have hsqrt_cov : (2 : ℝ) ^ (263 : ℕ) <
        Real.sqrt (Real.exp (τ * 1785) * ∏ i : Fin 1024, theta3 (τ * (zshapeNorms (blichfeldtSlope β) i) ^ 2)) := by
      have hpos : 0 ≤ Real.exp (τ * 1785) * ∏ i : Fin 1024, theta3 (τ * (zshapeNorms (blichfeldtSlope β) i) ^ 2) :=
        mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => (theta3_pos (mul_pos hτ (sq_pos_of_pos (zshapeNorms_pos _ i)))).le)
      have hsq : ((2 : ℝ) ^ (263 : ℕ)) ^ 2 <
          (Real.sqrt (Real.exp (τ * 1785) * ∏ i : Fin 1024, theta3 (τ * (zshapeNorms (blichfeldtSlope β) i) ^ 2))) ^ 2 := by
        rw [Real.sq_sqrt hpos, ← pow_mul]; simpa using hcov
      nlinarith only [hsq,
        Real.sqrt_nonneg (Real.exp (τ * 1785) * ∏ i : Fin 1024, theta3 (τ * (zshapeNorms (blichfeldtSlope β) i) ^ 2)),
        show (0 : ℝ) < (2 : ℝ) ^ (263 : ℕ) by positivity]
    exact lt_max_of_lt_left (h256_lt_263.trans hsqrt_cov)
  · -- `β ≥ 513`, so `2^(β / 2) > 2^256` strictly!
    have hgt : (2 : ℝ) ^ (256 : ℕ) < (2 : ℝ) ^ ((β : ℝ) / 2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by
        have : (513 : ℝ) ≤ β := by exact_mod_cast (by omega : 513 ≤ β)
        linarith)
    exact ⟨⟨fun _ _ _ => 0, lt_max_of_lt_right hgt, lt_max_of_lt_right hgt⟩,
      fun _ _ => lt_max_of_lt_right hgt⟩

/-- **EVEN STRONGER UNCONDITIONAL ALL-`β` LOWER BOUND (Minkowski–Hlawka / Gaussian-Heuristic Slope)**:
Even under the sharpest possible Minkowski–Hlawka / Gaussian-Heuristic slope `minkowskiHlawkaSlope β`,
for **every** blocksize `β ∈ [2, 1024]`, there EXISTS a Babai shift `shift` such that:
1. Against provable classical ADRS (`2^β`): `max (√|EnumNode|, 2^β) > 2^256`;
2. Against provable zero-QRAM quantum enumeration (`β^(β / (4 e))`):
   `max (√|EnumNode|, β^(β / (4 e))) > 2^256`. -/
theorem mlkem512_minkowski_hlawka_zshape_lower_bound_all_beta
    (β : ℕ) (hβ2 : 2 ≤ β) (hβ1024 : β ≤ 1024) :
    ∃ shift : (d : ℕ) → (hd : d < 1024) → (Fin d → ℤ) → ℝ,
      (2 : ℝ) ^ (256 : ℕ) <
        max (Real.sqrt (Fintype.card (zshapeSystem (minkowskiHlawkaSlope β) shift).EnumNode : ℝ))
          ((2 : ℝ) ^ β) ∧
      (2 : ℝ) ^ (256 : ℕ) <
        max (Real.sqrt (Fintype.card (zshapeSystem (minkowskiHlawkaSlope β) shift).EnumNode : ℝ))
          ((β : ℝ) ^ ((β : ℝ) / (4 * Real.exp 1))) := by
  by_cases h384 : β ≤ 384
  · have hs := minkowskiHlawkaSlope_ge_of_le_384 hβ2 h384
    obtain ⟨⟨shift, _, hsqrt, _⟩, _⟩ := zshape_tail_lower_bound_of_slope hs
    have h256_lt_263 : (2 : ℝ) ^ (256 : ℕ) < (2 : ℝ) ^ (263 : ℕ) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    exact ⟨shift, lt_max_of_lt_left (h256_lt_263.trans hsqrt), lt_max_of_lt_left (h256_lt_263.trans hsqrt)⟩
  · -- `β ≥ 385`, so BOTH `2^β > 2^256` AND `β^(β / (4 e)) > 2^256`!
    have hβ385 : (385 : ℝ) ≤ β := by exact_mod_cast (by omega : 385 ≤ β)
    have hβ_pos : (0 : ℝ) < β := by linarith
    have hadrs : (2 : ℝ) ^ (256 : ℕ) < (2 : ℝ) ^ β :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have hqenum : (2 : ℝ) ^ (256 : ℕ) < (β : ℝ) ^ ((β : ℝ) / (4 * Real.exp 1)) := by
      have hcore := sub256_core_logs
      have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hln2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      have h384_log : Real.log (384 : ℝ) = 7 * Real.log 2 + Real.log 3 := by
        rw [show (384 : ℝ) = (2 : ℝ) ^ (7 : ℕ) * 3 by norm_num,
          Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
      have hlog_β : (5.95 : ℝ) ≤ Real.log (β : ℝ) := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 384) (by linarith : (384 : ℝ) ≤ β)
        linarith only [this, h384_log, hln2_lo, hcore.1]
      have h4e : 4 * Real.exp 1 ≤ 10.88 := by linarith [Real.exp_one_lt_d9]
      have hratio : (35 : ℝ) ≤ (β : ℝ) / (4 * Real.exp 1) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith only [hβ385, h4e]
      rw [← Real.log_lt_log_iff (pow_pos (by norm_num) 256) (Real.rpow_pos_of_pos hβ_pos _),
        Real.log_pow, Real.log_rpow hβ_pos]
      push_cast
      nlinarith only [hratio, hlog_β, hln2_hi]
    exact ⟨fun _ _ _ => 0, lt_max_of_lt_right hadrs, lt_max_of_lt_right hqenum⟩

end Sub256LowerBound

end QL.MLKEMn256.QuantumBacktrack
