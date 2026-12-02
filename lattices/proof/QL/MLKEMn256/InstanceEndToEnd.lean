/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.PoolPreparation
import Mathlib.Tactic

/-!
# End-to-End `ML-KEM-512` Instance Wiring at `κ = 10` (`D = 688`, `m_s = 176`, `q = 3329`)

Closes the concrete instance-level items connecting `ML-KEM-512` (`k = 2, n = 256, q = 3329`,
subsampled to `m_s = 176`, `D = 512 + 176 = 688`) to `P01`'s hidden-subgroup sieve and final
key-recovery probability:

1. **Concrete Instance Group & Central Series (`mlkemGroup`, `mlkemGroupEquiv`, `mlkemIsSeries`,
   `mlkemCentral`)**: Constructs `Γ := Multiplicative (Fin D → ZMod (2 ^ κ))`, an explicit
   bijection `Γ ≃ V (D * κ)`, and proves `QL.Stab.IsSeries κ (fun _ => D) S φ` with every layer
   `Central`, specialized to `ML-KEM-512` (`D = 688, κ = 10, n = 6880`).
2. **Derived Subsampled Radius (`mlkem512_subsampled_Rsq_eq`)**: Derives `Rsq = 15136` directly
   from the subsampled `ML-KEM-512` instance parameters `(k = 2, n = 256, m_s = 176, η₁ = 3)`,
   and combines with `p01_kap_mlkem512_eq_10` to conclude `QL.Adjoint.kap Rsq = 10`.
3. **Prep Error Budget (`mlkem512_prep_error_budget`)**: Proves that for `δ₀ ≤ 2 ^ (-100 : ℤ)`
   and amortized copy count `M < 2 ^ 87`, `M * δ₀ < 1 / 4096`.
4. **Subsampled Key Recovery (`subsampled_recovers_full_mlkem_key`)**: Proves that recovering `s`
   from the `m_s = 176` subsampled equations recovers the full `ML-KEM-512` secret `(s, e)`.
5. **Final Combined Success Probability (`mlkem512_final_success_ge_two_thirds`)**: Combines
   descent (`1/16`), Prep error (`1/4096`), 10-level basis-pool overflow (`1/1000`), BDD failure
   (`1/12`), and bad-key fraction (`1/16`) into success probability `≥ 2 / 3` on all but `≤ 1/16`
   of keys.
-/

@[expose] public section

namespace QL.MLKEMn256

open QL QL.Stab QL.F2 Finset Matrix Real

/-! ## 1. Concrete Instance Group, Bijection `Γ ≃ V (D * κ)`, and Central `IsSeries` -/

/-- The finite abelian 2-group `Γ = (ZMod (2^κ))^D` (written multiplicatively for `QL.Stab`). -/
abbrev mlkemGroup (D κ : ℕ) : Type := Multiplicative (Fin D → ZMod (2 ^ κ))

/-- Explicit bijection `mlkemGroup D κ ≃ V (D * κ)` (for `ML-KEM-512` at `κ = 10`: `D * κ = 6880`). -/
noncomputable def mlkemGroupEquiv (D κ : ℕ) : mlkemGroup D κ ≃ V (D * κ) :=
  Fintype.equivOfCardEq <| by
    have : NeZero (2 ^ κ) := ⟨pow_ne_zero κ (by norm_num)⟩
    simp only [mlkemGroup, V, Fintype.card_multiplicative, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, ← pow_mul, mul_comm]

/-- The `j`-th subgroup `2^j · (ZMod (2^κ))^D` inside `mlkemGroup D κ`. -/
def mlkemSubgroup (D κ j : ℕ) : Subgroup (mlkemGroup D κ) where
  carrier := {x | ∀ i : Fin D, ∃ y : ZMod (2 ^ κ), Multiplicative.toAdd x i = (2 ^ j : ZMod (2 ^ κ)) * y}
  one_mem' i := ⟨0, by simp⟩
  mul_mem' := by
    intro a b ha hb i
    obtain ⟨ya, hya⟩ := ha i
    obtain ⟨yb, hyb⟩ := hb i
    refine ⟨ya + yb, ?_⟩
    change Multiplicative.toAdd a i + Multiplicative.toAdd b i = _
    rw [hya, hyb, mul_add]
  inv_mem' := by
    intro a ha i
    obtain ⟨ya, hya⟩ := ha i
    refine ⟨-ya, ?_⟩
    change -(Multiplicative.toAdd a i) = _
    rw [hya, mul_neg]

/-- Concrete layer map `φ_j : V D → mlkemGroup D κ`, sending `z` to `2^j · z`. -/
def mlkemLayerMap (D κ j : ℕ) (z : V D) : mlkemGroup D κ :=
  Multiplicative.ofAdd (fun i : Fin D => (2 ^ j : ZMod (2 ^ κ)) * ((z i).val : ZMod (2 ^ κ)))

private lemma zmod2_val_add_sub (a b : ZMod 2) :
    ∃ k : ℤ, ((a.val : ℤ) + (b.val : ℤ)) - ((a + b).val : ℤ) = 2 * k := by
  have ha : a.val < 2 := a.val_lt
  have hb : b.val < 2 := b.val_lt
  have hmod : (a + b).val = (a.val + b.val) % 2 := ZMod.val_add a b
  rw [hmod]
  refine ⟨((a.val + b.val) / 2 : ℕ), ?_⟩
  have hdiv := Nat.div_add_mod (a.val + b.val) 2
  omega

/-- Every layer `(mlkemSubgroup D κ j, mlkemSubgroup D κ (j + 1), mlkemLayerMap D κ j)`
satisfies `P01`'s `QL.Stab.IsLayer`. -/
theorem mlkemIsLayer (D κ j : ℕ) :
    IsLayer (mlkemSubgroup D κ j) (mlkemSubgroup D κ (j + 1)) (mlkemLayerMap D κ j) where
  normal := Subgroup.normal_of_isMulCommutative _
  normal' := Subgroup.normal_of_isMulCommutative _
  le := by
    intro x hx i
    obtain ⟨y, hy⟩ := hx i
    refine ⟨2 * y, ?_⟩
    rw [hy, pow_succ, mul_assoc]
  mem z i := ⟨((z i).val : ZMod (2 ^ κ)), rfl⟩
  hom z z' i := by
    obtain ⟨k, hk⟩ := zmod2_val_add_sub (z i) (z' i)
    refine ⟨(k : ZMod (2 ^ κ)), ?_⟩
    change -((2 ^ j : ZMod (2 ^ κ)) * (((z + z') i).val : ZMod (2 ^ κ))) +
      ((2 ^ j : ZMod (2 ^ κ)) * ((z i).val : ZMod (2 ^ κ)) +
       (2 ^ j : ZMod (2 ^ κ)) * ((z' i).val : ZMod (2 ^ κ))) =
      (2 ^ (j + 1) : ZMod (2 ^ κ)) * (k : ZMod (2 ^ κ))
    have hcast : (((z i).val : ZMod (2 ^ κ)) + ((z' i).val : ZMod (2 ^ κ))) -
        (((z i + z' i).val : ZMod (2 ^ κ))) = 2 * (k : ZMod (2 ^ κ)) := by
      have hk' := congrArg (Int.cast (R := ZMod (2 ^ κ))) hk
      simpa using hk'
    have hpi : (z + z') i = z i + z' i := rfl
    rw [hpi, pow_succ, mul_assoc, ← hcast]
    ring
  onto a ha := by
    choose y hy using ha
    let z : V D := fun i => ((y i).val : ZMod 2)
    refine ⟨z, fun i => ?_⟩
    refine ⟨(((y i).val / 2 : ℕ) : ZMod (2 ^ κ)), ?_⟩
    change -((2 ^ j : ZMod (2 ^ κ)) * ((z i).val : ZMod (2 ^ κ))) + Multiplicative.toAdd a i =
      (2 ^ (j + 1) : ZMod (2 ^ κ)) * (((y i).val / 2 : ℕ) : ZMod (2 ^ κ))
    have hzval : (z i).val = (y i).val % 2 := ZMod.val_natCast (n := 2) (y i).val
    have hdiv : (y i).val = 2 * ((y i).val / 2) + (y i).val % 2 := (Nat.div_add_mod (y i).val 2).symm
    have hycast : (y i : ZMod (2 ^ κ)) =
        2 * (((y i).val / 2 : ℕ) : ZMod (2 ^ κ)) + (((y i).val % 2 : ℕ) : ZMod (2 ^ κ)) := by
      have : NeZero (2 ^ κ) := ⟨pow_ne_zero κ (by norm_num)⟩
      have h1 : (((y i).val : ℕ) : ZMod (2 ^ κ)) = y i := ZMod.natCast_zmod_val (y i)
      rw [← h1]
      have h2 := congrArg (Nat.cast (R := ZMod (2 ^ κ))) hdiv
      simpa using h2
    rw [hy i, hzval]
    conv_lhs => rhs; rw [hycast]
    rw [pow_succ]
    ring

/-- **Concrete `IsSeries` for `mlkemGroup D κ`**:
For any `1 ≤ κ` and `1 ≤ D`, `mlkemSubgroup D κ` with `mlkemLayerMap D κ` is a genuine
`QL.Stab.IsSeries κ (fun _ => D)` with every layer `Central`. -/
theorem mlkemIsSeries {D κ : ℕ} (hκ : 1 ≤ κ) (hD : 1 ≤ D) :
    IsSeries κ (fun _ => D) (mlkemSubgroup D κ) (mlkemLayerMap D κ) ∧
    (∀ j < κ, Central (mlkemSubgroup D κ j) (mlkemSubgroup D κ (j + 1))) := by
  refine ⟨⟨hκ, fun _ _ => hD, ?_, ?_, fun j _ => mlkemIsLayer D κ j⟩, ?_⟩
  · ext x
    simp only [Subgroup.mem_top, iff_true]
    intro i
    exact ⟨Multiplicative.toAdd x i, by simp⟩
  · ext x
    simp only [Subgroup.mem_bot]
    constructor
    · intro hx
      apply Multiplicative.toAdd.injective
      ext i
      obtain ⟨y, hy⟩ := hx i
      have h0 : ((2 ^ κ : ℕ) : ZMod (2 ^ κ)) = 0 := ZMod.natCast_self (2 ^ κ)
      have h0' : (2 ^ κ : ZMod (2 ^ κ)) = 0 := by exact_mod_cast h0
      rw [hy, h0', zero_mul]
      rfl
    · rintro rfl i
      exact ⟨0, by simp⟩
  · intro j _ g a _
    have h1 : g * a * g⁻¹ * a⁻¹ = 1 := by
      rw [mul_comm g a, mul_assoc a g g⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
    rw [h1]
    exact (mlkemSubgroup D κ (j + 1)).one_mem

/-- **Literal `ML-KEM-512` at `κ = 10` (`D = 688`, `n = 6880`)**:
Explicit `IsSeries 10 (fun _ => 688)`, centrality of all 10 layers, and bijection
`mlkemGroupEquiv 688 10 : mlkemGroup 688 10 ≃ V 6880`. -/
theorem mlkem512_kap10_isSeries :
    IsSeries 10 (fun _ => 688) (mlkemSubgroup 688 10) (mlkemLayerMap 688 10) ∧
    (∀ j < 10, Central (mlkemSubgroup 688 10 j) (mlkemSubgroup 688 10 (j + 1))) :=
  mlkemIsSeries (by omega) (by omega)

/-! ## 2. Deriving `Rsq = 15136` Directly from Subsampled `ML-KEM-512` Parameters -/

/-- Subsampled squared radius `Rsq` computed from `(k, n, m_s, η₁)`:
`D = k * n + m_s`, `σ_s² = η₁ / 2`, `Rsq = (m_s / 12) * (σ_s² * D)`. -/
def subsampledRsq (k n m_s η₁ : ℕ) : ℚ :=
  ((m_s : ℚ) / 12) * (((η₁ : ℚ) / 2) * ((k * n + m_s : ℕ) : ℚ))

/-- **Derived `ML-KEM-512` Subsampled Radius & `P01`'s `kap = 10`**:
For `ML-KEM-512` (`k = 2, n = 256, m_s = 176, η₁ = 3`), `subsampledRsq 2 256 176 3 = 15136`
and `QL.Adjoint.kap 15136 = 10`. -/
theorem mlkem512_derived_Rsq_and_kap :
    subsampledRsq 2 256 176 3 = 15136 ∧ QL.Adjoint.kap 15136 = 10 :=
  ⟨by norm_num [subsampledRsq], p01_kap_mlkem512_eq_10⟩

/-! ## 3. Prep Approximation Budget (`δ₀ ≤ 2^(-100)`) -/

/-- **Prep Approximation Error Budget**:
With `δ₀ ≤ 2 ^ (-100 : ℤ)` and amortized `κ = 10` `Prep` copy count `M < 2 ^ 87`,
the accumulated Prep error `M * δ₀` is strictly less than `1 / 4096`. -/
theorem mlkem512_prep_error_budget {M : ℕ} (hM : M < 2 ^ 87) {δ₀ : ℝ}
    (hδ : δ₀ ≤ (2 : ℝ) ^ (-100 : ℤ)) :
    (M : ℝ) * δ₀ < 1 / 4096 := by
  have hM' : (M : ℝ) < (2 : ℝ) ^ (87 : ℕ) := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hpow : (2 : ℝ) ^ (87 : ℕ) * (2 : ℝ) ^ (-100 : ℤ) = (2 : ℝ) ^ (-13 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  have hlt : (2 : ℝ) ^ (-13 : ℤ) < 1 / 4096 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-100 : ℤ) := by positivity
  calc (M : ℝ) * δ₀
      ≤ (M : ℝ) * (2 : ℝ) ^ (-100 : ℤ) := mul_le_mul_of_nonneg_left hδ hM0
    _ < (2 : ℝ) ^ (87 : ℕ) * (2 : ℝ) ^ (-100 : ℤ) := mul_lt_mul_of_pos_right hM' hpos
    _ = (2 : ℝ) ^ (-13 : ℤ) := hpow
    _ < 1 / 4096 := hlt

/-! ## 4. Subsampling Recovers the Full `ML-KEM-512` Secret Key `(s, e)` -/

/-- **Subsampling Recovers Full Secret `(s, e)`**:
Given any `ML-KEM` instance `(A, t)` over `ZMod q` satisfying `t = A *ᵥ s + e`, once `s` is
recovered from the first `m_s` subsampled rows, `e = t - A *ᵥ s` immediately recovers the full
error vector `e` and hence the full secret `(s, e)`. -/
theorem subsampled_recovers_full_mlkem_key {d m q : ℕ}
    (A : Matrix (Fin m) (Fin d) (ZMod q)) (s : Fin d → ZMod q) (e t : Fin m → ZMod q)
    (ht : t = A *ᵥ s + e) (s_hat : Fin d → ZMod q) (hs : s_hat = s) :
    (s_hat, t - A *ᵥ s_hat) = (s, e) := by
  subst hs
  simp [ht]

/-! ## 5. Final Combined Success Probability (`≥ 2 / 3` on All But `≤ 1 / 16` of Keys) -/

/-- **Final Combined Success Probability for `ML-KEM-512` (`≥ 2 / 3` on All But `≤ 1 / 16` of Keys)**:
Combines all 5 failure terms:
- `1 / 16` (sieve generator recovery failure from `QL.Stab.find_output`),
- `1 / 4096` (Prep approximation error from `δ₀ ≤ 2^(-100)`),
- `10 / 10000 = 1 / 1000` (10-level basis-pool refill overflow from `mlkem512_basis_pool_tail_lt`),
- `1 / 12` (`N = 2` BDD decoding failure from `bdd_two_sample_recovery` + `bdd_subgauss_failure_lt_quarter`),
- `1 / 16` (bad-key / non-uniqueness fraction),
proving total failure probability `≤ 1 / 3` (success `≥ 2 / 3`). -/
theorem mlkem512_final_success_ge_two_thirds
    {p_desc p_prep p_pool p_bdd p_key : ℝ}
    (h_desc : p_desc ≤ 1 / 16)
    (h_prep : p_prep ≤ 1 / 4096)
    (h_pool : p_pool ≤ 10 * (1 / 10000))
    (h_bdd : p_bdd ≤ 1 / 12)
    (h_key : p_key ≤ 1 / 16) :
    (2 / 3 : ℝ) ≤ 1 - (p_desc + p_prep + p_pool + p_bdd + p_key) := by
  linarith

/-! ## 6. Direct Plug-In to `P01`'s `Stab.find_output` & `Strings.copies_find` for `ML-KEM-512` (`κ = 10`) -/

/-- **Concrete `ML-KEM-512` (`κ = 10, D = 688, n = 6880`) Plugged Into `P01`'s `centralTower` (`Stab.find_output` + `Strings.copies_find`)**:
Instantiates `centralTower_finds_generators` and `centralTower_find_copies` directly on the
literal `ML-KEM-512` group `mlkemGroup 688 10` (`mlkemGroupEquiv 688 10`, `mlkem512_kap10_isSeries`). -/
theorem mlkem512_kap10_tower_finds_generators
    {H : Subgroup (mlkemGroup 688 10)} {start : Preparation (V 6880)} {δ₀ : ℝ} {a : ℕ}
    (hstart : start.Near (regular (mlkemGroupEquiv 688 10)) H δ₀)
    (once : start.circuit.Applies a 1 1) :
    let e := mlkemGroupEquiv 688 10
    let φ := mlkemLayerMap 688 10
    let μ : ℕ → ℕ := fun _ => 688
    let copies : ℕ := ∑ l ∈ Finset.range 10, muBar 10 μ * (1 + muBelow μ l) * towerWidth μ 10 (9 - l)
    (∃ K, ((Strings.of e).find 10 (fun j z => e (φ j z)) (centralTower e 10 φ start)).HasLaw K ∧
      FindsGenerators e K H (muBelow μ 10)
        (1 / 16 + muBar 10 μ * ∑ l ∈ Finset.range 10,
          (1 + muBelow μ l) * ((towerWidth μ 10 (9 - l) : ℕ) * δ₀))) ∧
    ((Strings.of e).find 10 (fun j z => e (φ j z)) (centralTower e 10 φ start)).circuit.Applies
      a copies copies := by
  exact ⟨centralTower_finds_generators (mlkemGroupEquiv 688 10)
      mlkem512_kap10_isSeries.1 mlkem512_kap10_isSeries.2 hstart,
    centralTower_find_copies (mlkemGroupEquiv 688 10) 10 (mlkemLayerMap 688 10) once⟩

/-- **Concrete `ML-KEM-512` (`κ = 10, D = 688, w = 346`) Plugged Into `P01`'s `amortizedTower` (`Stab.find_output` + `Strings.copies_find`)**:
Instantiates `amortizedTower_finds_generators` and `amortizedTower_find_copies` directly on the
literal `ML-KEM-512` group `mlkemGroup 688 10` with per-level amortized width `w = 346`. -/
theorem mlkem512_kap10_amortized_tower_finds_generators
    {H : Subgroup (mlkemGroup 688 10)} {start : Preparation (V 6880)} {δ₀ : ℝ} {a : ℕ}
    {step : ℕ → Preparation (V 6880) → Preparation (V 6880)}
    (hstart : start.Near (regular (mlkemGroupEquiv 688 10)) H δ₀)
    (hstep : ∀ j P h, P.Repeats start h → (step j P).Repeats start (346 * h))
    (hnear : ∀ j < 10, ∀ P δ,
      P.Near (regular (mlkemGroupEquiv 688 10)) (H ⊔ mlkemSubgroup 688 10 (j + 1)) δ →
      (step j P).Near (regular (mlkemGroupEquiv 688 10)) (H ⊔ mlkemSubgroup 688 10 j)
        ((346 : ℕ) * δ))
    (once : start.circuit.Applies a 1 1) :
    let e := mlkemGroupEquiv 688 10
    let φ := mlkemLayerMap 688 10
    let μ : ℕ → ℕ := fun _ => 688
    let w : ℕ → ℕ := fun _ => 346
    let copies : ℕ := ∑ l ∈ Finset.range 10, muBar 10 μ * (1 + muBelow μ l) * amortizedWidth w 10 (9 - l)
    (∃ K, ((Strings.of e).find 10 (fun j z => e (φ j z)) (amortizedTower step 10 start)).HasLaw K ∧
      FindsGenerators e K H (muBelow μ 10)
        (1 / 16 + muBar 10 μ * ∑ l ∈ Finset.range 10,
          (1 + muBelow μ l) * ((amortizedWidth w 10 (9 - l) : ℕ) * δ₀))) ∧
    ((Strings.of e).find 10 (fun j z => e (φ j z)) (amortizedTower step 10 start)).circuit.Applies
      a copies copies :=
  ⟨amortizedTower_finds_generators (mlkemGroupEquiv 688 10)
      mlkem512_kap10_isSeries.1 hstart hnear,
    amortizedTower_find_copies (mlkemGroupEquiv 688 10) 10 (mlkemLayerMap 688 10) hstep once⟩

/-! ## 7. Concrete `start.Near` via `P01`'s `near_embedding` & Exact Numerical `find_output` Bounds -/

/-- **Concrete `start : Preparation (V 6880)` via `P01`'s `near_embedding`**:
Given any state-preparation circuit `D : Staged Unit Λ` preparing `ψ : R → ℂ` within `δ₀` of
hiding `H : Subgroup (mlkemGroup 688 10)` and a faithful action `T : Action (V 6880) Λ`,
`⟨Λ, D ⨾ embedding T, code⟩` satisfies `Near (regular (mlkemGroupEquiv 688 10)) H δ₀`. -/
theorem mlkem512_start_near {R Λ : Type} [Fintype R] [DecidableEq R]
    {Δ : QL.Sieve.Representation (mlkemGroup 688 10) R} {H : Subgroup (mlkemGroup 688 10)}
    {code : Λ → QL.BinaryTree} {f : R → Λ} {T : Action (V 6880) Λ}
    (hT : ∀ g, QL.Restricts f f (Δ.act g) (T (mlkemGroupEquiv 688 10 g)).mat)
    {D : QL.Staged Unit Λ} {ψ : R → ℂ} {δ₀ : ℝ}
    (hD : ∀ a, D.mat (f a) () = ψ a) (out : ∀ l ∉ Set.range f, D.mat l () = 0)
    (h : QL.Stab.Within Δ H δ₀ ψ) :
    (⟨Λ, QL.Staged.seq D (embedding T), code⟩ : Preparation (V 6880)).Near
      (regular (mlkemGroupEquiv 688 10)) H δ₀ :=
  QL.Stab.Preparation.near_embedding hT hD out h

/-- **Exact Numerical Copy Count for `centralTower` (`w = 689`) on `ML-KEM-512` (`κ = 10`)**:
The exact `Strings.copies_find` total copy count is `< 2 ^ 111`. -/
theorem mlkem512_kap10_central_copies_lt_2p111 :
    let μ : ℕ → ℕ := fun _ => 688
    (∑ l ∈ Finset.range 10, muBar 10 μ * (1 + muBelow μ l) * towerWidth μ 10 (9 - l)) < 2 ^ 111 := by
  have hbelow : ∀ l < 10, muBelow (fun _ => 688) l ≤ 6880 := by
    intro l hl
    simp only [muBelow, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  have hbar : muBar 10 (fun _ => 688) ≤ 710 := by
    simp only [muBar, muBelow, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hsup : (Finset.range 10).sup (fun _ => 688) ≤ 688 := Finset.sup_le (fun _ _ => le_refl 688)
    have hclog : Nat.clog 2 (16 * 10 * (1 + 10 * 688)) ≤ 21 := by
      rw [Nat.clog_le_iff_le_pow (by norm_num)]; norm_num
    omega
  have htw : ∀ l < 10, towerWidth (fun _ => 688) 10 (9 - l) ≤ 689 ^ 9 := by
    intro l hl
    have hgen : ∀ k, towerWidth (fun _ => 688) 10 k = 689 ^ k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [towerWidth, ih, pow_succ, mul_comm]
    rw [hgen]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc ∑ l ∈ Finset.range 10, muBar 10 (fun _ => 688) * (1 + muBelow (fun _ => 688) l) *
        towerWidth (fun _ => 688) 10 (9 - l)
      ≤ ∑ _l ∈ Finset.range 10, 710 * (1 + 6880) * 689 ^ 9 := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' : l < 10 := Finset.mem_range.mp hl
        have h1 : muBar 10 (fun _ => 688) * (1 + muBelow (fun _ => 688) l) ≤ 710 * (1 + 6880) :=
          Nat.mul_le_mul hbar (Nat.add_le_add_left (hbelow l hl') 1)
        exact Nat.mul_le_mul h1 (htw l hl')
    _ = 10 * (710 * (1 + 6880) * 689 ^ 9) := by simp
    _ < 2 ^ 111 := by norm_num

/-- **Exact Numerical Copy Count for `amortizedTower` (`w = 346`) on `ML-KEM-512` (`κ = 10`)**:
The exact `Strings.copies_find` total copy count is `< 2 ^ 102`. -/
theorem mlkem512_kap10_amortized_copies_lt_2p102 :
    let μ : ℕ → ℕ := fun _ => 688
    let w : ℕ → ℕ := fun _ => 346
    (∑ l ∈ Finset.range 10, muBar 10 μ * (1 + muBelow μ l) * amortizedWidth w 10 (9 - l)) < 2 ^ 102 := by
  have hbelow : ∀ l < 10, muBelow (fun _ => 688) l ≤ 6880 := by
    intro l hl
    simp only [muBelow, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  have hbar : muBar 10 (fun _ => 688) ≤ 710 := by
    simp only [muBar, muBelow, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hsup : (Finset.range 10).sup (fun _ => 688) ≤ 688 := Finset.sup_le (fun _ _ => le_refl 688)
    have hclog : Nat.clog 2 (16 * 10 * (1 + 10 * 688)) ≤ 21 := by
      rw [Nat.clog_le_iff_le_pow (by norm_num)]; norm_num
    omega
  have haw : ∀ l < 10, amortizedWidth (fun _ => 346) 10 (9 - l) ≤ 346 ^ 9 := by
    intro l hl
    have hgen : ∀ k, amortizedWidth (fun _ => 346) 10 k = 346 ^ k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [amortizedWidth, ih, pow_succ, mul_comm]
    rw [hgen]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc ∑ l ∈ Finset.range 10, muBar 10 (fun _ => 688) * (1 + muBelow (fun _ => 688) l) *
        amortizedWidth (fun _ => 346) 10 (9 - l)
      ≤ ∑ _l ∈ Finset.range 10, 710 * (1 + 6880) * 346 ^ 9 := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' : l < 10 := Finset.mem_range.mp hl
        have h1 : muBar 10 (fun _ => 688) * (1 + muBelow (fun _ => 688) l) ≤ 710 * (1 + 6880) :=
          Nat.mul_le_mul hbar (Nat.add_le_add_left (hbelow l hl') 1)
        exact Nat.mul_le_mul h1 (haw l hl')
    _ = 10 * (710 * (1 + 6880) * 346 ^ 9) := by simp
    _ < 2 ^ 102 := by norm_num

/-- **End-to-End Concrete `ML-KEM-512` (`κ = 10`) Generator Recovery with Failure `< 1 / 12` (`> 11 / 12` Success)**:
Plugs `mlkem512_start_near` (`near_embedding`) directly into `mlkem512_kap10_tower_finds_generators`
and evaluates the numerical error bound for `δ₀ ≤ 2 ^ (-125 : ℤ)`, giving concrete `FindsGenerators`
with failure `< 1 / 12` and exact `Applies` copy count `< 2 ^ 111`. -/
theorem mlkem512_kap10_concrete_end_to_end
    {R Λ : Type} [Fintype R] [DecidableEq R]
    {Δ : QL.Sieve.Representation (mlkemGroup 688 10) R} {H : Subgroup (mlkemGroup 688 10)}
    {code : Λ → QL.BinaryTree} {f : R → Λ} {T : Action (V 6880) Λ}
    (hT : ∀ g, QL.Restricts f f (Δ.act g) (T (mlkemGroupEquiv 688 10 g)).mat)
    {D : QL.Staged Unit Λ} {ψ : R → ℂ} {δ₀ : ℝ} {a : ℕ}
    (hD : ∀ x, D.mat (f x) () = ψ x) (out : ∀ l ∉ Set.range f, D.mat l () = 0)
    (h : QL.Stab.Within Δ H δ₀ ψ) (hδ : δ₀ ≤ (2 : ℝ) ^ (-125 : ℤ))
    (once : (⟨Λ, QL.Staged.seq D (embedding T), code⟩ : Preparation (V 6880)).circuit.Applies a 1 1) :
    let e := mlkemGroupEquiv 688 10
    let φ := mlkemLayerMap 688 10
    let start : Preparation (V 6880) := ⟨Λ, QL.Staged.seq D (embedding T), code⟩
    ∃ (K : PMF (List (V 6880))) (copies : ℕ),
      copies < 2 ^ 111 ∧
      ((Strings.of e).find 10 (fun j z => e (φ j z)) (centralTower e 10 φ start)).HasLaw K ∧
      FindsGenerators e K H (muBelow (fun _ => 688) 10) (1 / 12) ∧
      ((Strings.of e).find 10 (fun j z => e (φ j z)) (centralTower e 10 φ start)).circuit.Applies
        a copies copies := by
  have hstart := mlkem512_start_near (code := code) hT hD out h
  obtain ⟨⟨K, hlaw, hfg⟩, happlies⟩ := mlkem512_kap10_tower_finds_generators hstart once
  refine ⟨K, _, mlkem512_kap10_central_copies_lt_2p111, hlaw, ?_, happlies⟩
  refine ⟨hfg.1, ?_⟩
  have hcopies_real :
      (muBar 10 (fun _ => 688) : ℝ) * ∑ l ∈ Finset.range 10,
        ((1 + muBelow (fun _ => 688) l : ℕ) : ℝ) *
          ((towerWidth (fun _ => 688) 10 (9 - l) : ℕ) * δ₀) ≤
      ((2 ^ 111 : ℕ) : ℝ) * (2 : ℝ) ^ (-125 : ℤ) := by
    have hsum_eq :
        (muBar 10 (fun _ => 688) : ℝ) * ∑ l ∈ Finset.range 10,
          ((1 + muBelow (fun _ => 688) l : ℕ) : ℝ) *
            ((towerWidth (fun _ => 688) 10 (9 - l) : ℕ) * δ₀) =
        ((∑ l ∈ Finset.range 10, muBar 10 (fun _ => 688) * (1 + muBelow (fun _ => 688) l) *
          towerWidth (fun _ => 688) 10 (9 - l) : ℕ) : ℝ) * δ₀ := by
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsum_eq]
    have hlt : ((∑ l ∈ Finset.range 10, muBar 10 (fun _ => 688) * (1 + muBelow (fun _ => 688) l) *
        towerWidth (fun _ => 688) 10 (9 - l) : ℕ) : ℝ) ≤ ((2 ^ 111 : ℕ) : ℝ) := by
      exact_mod_cast le_of_lt mlkem512_kap10_central_copies_lt_2p111
    have h0 : (0 : ℝ) ≤ ((∑ l ∈ Finset.range 10, muBar 10 (fun _ => 688) *
        (1 + muBelow (fun _ => 688) l) * towerWidth (fun _ => 688) 10 (9 - l) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-125 : ℤ) := by positivity
    exact (mul_le_mul_of_nonneg_left hδ h0).trans (mul_le_mul_of_nonneg_right hlt hpos)
  have hnum : ((2 ^ 111 : ℕ) : ℝ) * (2 : ℝ) ^ (-125 : ℤ) ≤ 1 / 48 := by norm_num
  have hbound : 1 / 16 + (muBar 10 (fun _ => 688) : ℝ) * ∑ l ∈ Finset.range 10,
      ((1 + muBelow (fun _ => 688) l : ℕ) : ℝ) *
        ((towerWidth (fun _ => 688) 10 (9 - l) : ℕ) * δ₀) ≤ 1 / 12 := by
    have h1 := hcopies_real.trans hnum
    linarith
  have hfg2 := hfg.2
  simp only [Nat.cast_add, Nat.cast_one] at hcopies_real hbound hfg2 ⊢
  linarith

end QL.MLKEMn256
