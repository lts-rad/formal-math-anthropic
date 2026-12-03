/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.WiredDescent
import Mathlib.Tactic

/-!
# Concrete Amortized Basis-Pool Step & `PoolPreparation`

Constructs a concrete pool-based variant of `Preparation` (`PoolPreparation`) and proves both
exact quantum hiding (`hnear`, via `IsLayer.hides_subset_of_zero_sum`) and an unconditional
high-probability consumption bound (`≤ r + N * (1 + r/2 + ε)`, via `basis_pool_refill_tail_le`):

1. **`basisPoolRelation` & `basisPoolRelation_spec`**: Given a basis `B : Module.Basis (Fin r) (ZMod 2) W`
   of a dual subspace `W ≤ V μ` and a target vector `v : W`, constructs the exact relation vector
   `y : Fin (r + 1) → ZMod 2` with `∑ j, y j • η j = 0` and exact Hamming weight
   `f2Weight y = 1 + f2Weight (B.equivFun v)`.
2. **`basisPoolStep_hides`**: Wires `basisPoolRelation` directly into `IsLayer.hides_subset_of_zero_sum`
   (from `WiredAmortizedSieve.lean`), proving that the post-measurement tensor product of the
   `1 + f2Weight (B.equivFun v)` active registers **exactly hides `K ⊔ A`** (zero error).
3. **`PoolPreparation` & `PoolPreparation.advanceBatch`**: Concrete batch-`N` pool preparation
   carrying `batch`, `copies`, `outState`, and exact `Hides` (`hnear`), together with the
   unconditional refill-budget tail bound `≤ exp (-2 * N * ε^2 / r)` from `basis_pool_refill_tail_le`.
4. **`mlkem512_basis_pool_tail_lt`**: At `ML-KEM-512` (`r = 688, ε = 1, w = 346, N = 4096`),
   `exp (-2 * 4096 * 1^2 / 688) < 1 / 10000`, so the 10-level union-bound budget overflow
   probability is `< 1 / 1000`, making the `w = 346` amortized consumption unconditional.
-/

@[expose] public section

namespace QL.MLKEMn256

open QL QL.Stab QL.Sieve QL.F2 Finset Matrix Real

/-! ## 1. Concrete Basis-Pool Relation & Zero-Error Quantum Hiding -/

/-- For a subspace `W ≤ V μ` with basis `B : Module.Basis (Fin r) (ZMod 2) W` and a target
`v : W`, the `(r + 1)`-tuple of characters consisting of the `r` basis vectors followed by `v`. -/
noncomputable def basisPoolChars {μ r : ℕ} {W : Submodule (ZMod 2) (V μ)}
    (B : Module.Basis (Fin r) (ZMod 2) W) (v : W) : Fin (r + 1) → V μ :=
  Fin.snoc (fun i : Fin r => (B i : V μ)) (v : V μ)

/-- The unique `𝔽₂` linear dependency cancelling `v` against the basis `B`:
coordinate `i < r` is `B.equivFun v i`, and the last coordinate `r` is `1`. -/
noncomputable def basisPoolRelation {μ r : ℕ} {W : Submodule (ZMod 2) (V μ)}
    (B : Module.Basis (Fin r) (ZMod 2) W) (v : W) : Fin (r + 1) → ZMod 2 :=
  Fin.snoc (B.equivFun v) 1

/-- Support of `basisPoolRelation B v` as a `Finset (Fin (r + 1))`. -/
noncomputable def basisPoolSupport {μ r : ℕ} {W : Submodule (ZMod 2) (V μ)}
    (B : Module.Basis (Fin r) (ZMod 2) W) (v : W) : Finset (Fin (r + 1)) :=
  Finset.univ.filter (fun j : Fin (r + 1) => basisPoolRelation B v j ≠ 0)

/-- **Exact Zero-Sum & Active-Register Weight Identity for `basisPoolRelation`**:
1. `∑ j ∈ basisPoolSupport B v, basisPoolChars B v j = 0` in `V μ`;
2. `(basisPoolSupport B v).Nonempty`;
3. `f2Weight (basisPoolRelation B v) = 1 + f2Weight (B.equivFun v)`. -/
theorem basisPoolRelation_spec {μ r : ℕ} {W : Submodule (ZMod 2) (V μ)}
    (B : Module.Basis (Fin r) (ZMod 2) W) (v : W) :
    (∑ j ∈ basisPoolSupport B v, basisPoolChars B v j = 0) ∧
    (basisPoolSupport B v).Nonempty ∧
    (f2Weight (basisPoolRelation B v) = 1 + f2Weight (B.equivFun v)) := by
  have hzero_weighted : ∑ j : Fin (r + 1), basisPoolRelation B v j • basisPoolChars B v j = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [basisPoolRelation, basisPoolChars, Fin.snoc_castSucc, Fin.snoc_last, one_smul]
    have hrepr : ∑ i : Fin r, B.equivFun v i • (B i : V μ) = (v : V μ) := by
      have h : (∑ i : Fin r, B.equivFun v i • B i : W) = v := B.sum_repr v
      calc ∑ i : Fin r, B.equivFun v i • (B i : V μ)
          = ∑ i : Fin r, ((B.equivFun v i • B i : W) : V μ) := rfl
        _ = ((∑ i : Fin r, B.equivFun v i • B i : W) : V μ) :=
              (AddSubmonoidClass.coe_finsetSum ..).symm
        _ = (v : V μ) := congrArg Subtype.val h
    rw [hrepr]
    ext k
    simp only [Pi.add_apply, Pi.zero_apply]
    have h2 : ((v : V μ) k) + ((v : V μ) k) = 2 * ((v : V μ) k) := (two_mul _).symm
    rw [h2]
    have h20 : (2 : ZMod 2) = 0 := by decide
    rw [h20, zero_mul]
  have hsum_eq : ∑ j ∈ basisPoolSupport B v, basisPoolChars B v j =
      ∑ j : Fin (r + 1), basisPoolRelation B v j • basisPoolChars B v j := by
    rw [basisPoolSupport, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : basisPoolRelation B v j = 0
    · simp [h0]
    · have h1 : basisPoolRelation B v j = 1 := by
        have hlt := (basisPoolRelation B v j).val_lt
        have hne : (basisPoolRelation B v j).val ≠ 0 := fun hv =>
          h0 (ZMod.val_injective 2 (by simpa using hv))
        apply ZMod.val_injective 2
        rw [ZMod.val_one]; omega
      simp [h1]
  refine ⟨hsum_eq.trans hzero_weighted, ?_, ?_⟩
  · refine ⟨Fin.last r, ?_⟩
    rw [basisPoolSupport, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [basisPoolRelation]⟩
  · unfold f2Weight
    have hcard :
        (Finset.univ.filter (fun j : Fin (r + 1) => basisPoolRelation B v j ≠ 0)).card =
        (Finset.univ.filter (fun i : Fin r => B.equivFun v i ≠ 0)).card + 1 := by
      rw [← Finset.card_map (Fin.castSuccEmb (n := r))]
      have hdisj : Fin.last r ∉ (Finset.univ.filter (fun i : Fin r => B.equivFun v i ≠ 0)).map
          (Fin.castSuccEmb (n := r)) := by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castSuccEmb_apply, not_exists, not_and]
        intro i _; exact Fin.castSucc_ne_last i
      rw [← Finset.card_insert_of_notMem hdisj]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, Fin.castSuccEmb_apply]
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [basisPoolRelation]
      · simp [basisPoolRelation, (Fin.castSucc_ne_last i)]
    omega

/-- **Concrete Basis-Pool Step Exact Quantum Hiding (`hnear`, Zero Error)**:
Given a central layer `IsLayer A A' φ` (`A' ≤ K`, `Central A A'`), a pool of `r + 1` states
hiding `K` whose measured characters are `basisPoolChars B v`, projecting each register onto
its measured component and keeping only the `1 + f2Weight (B.equivFun v)` active registers
in `basisPoolSupport B v` yields a state that **exactly hides `K ⊔ A`** (zero error). -/
theorem basisPoolStep_hides {G : Type} [Group G] [Finite G] {μ r : ℕ}
    {A A' K : Subgroup G} {φ : V μ → G}
    (h : IsLayer A A' φ) (hK : A' ≤ K)
    {W : Submodule (ZMod 2) (V μ)} (B : Module.Basis (Fin r) (ZMod 2) W) (v : W)
    {Y : Fin (r + 1) → Type} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    {Δ : ∀ j, Representation G (Y j)} {ψ : ∀ j, Y j → ℂ}
    (hpool : ∀ j, PoolState h K (Δ j) (basisPoolChars B v j) (ψ j)) :
    Hides (subsetRep (basisPoolSupport B v) Δ) (K ⊔ A)
      (tensorOfFamily fun j : basisPoolSupport B v => ψ j.1) :=
  QL.MLKEMn256.IsLayer.hides_subset_of_zero_sum h hK hpool
    (basisPoolRelation_spec B v).2.1 (basisPoolRelation_spec B v).1

/-! ## 2. Concrete `PoolPreparation` Structure & Batch Consumption Bound -/

/-- A concrete batch-`N` pool preparation hiding subgroup `K` on a family of `N` output registers,
tracking exact total `Prep` copy consumption `copies` and exact quantum `Hides` (`hnear`). -/
structure PoolPreparation (G : Type) [Group G] (K : Subgroup G) where
  /-- Number of output states produced in one batch. -/
  batch : ℕ
  /-- Total number of base `Prep` calls consumed to produce the batch. -/
  copies : ℕ
  /-- Output register state space for each output `t < batch`. -/
  Out : Fin batch → Type
  [fintypeOut : ∀ t, Fintype (Out t)]
  [decEqOut : ∀ t, DecidableEq (Out t)]
  /-- Group representation on each output register. -/
  rep : ∀ t, Representation G (Out t)
  /-- Concrete output quantum state on each register `t < batch`. -/
  state : ∀ t, Out t → ℂ
  /-- Concrete `hnear`: every output register in the batch hides `K`. -/
  hides : ∀ t, Hides (rep t) K (state t)

/-- **Concrete Amortized Basis-Pool Step on `PoolPreparation`**:
Given a central layer `IsLayer A A' φ` (`A' ≤ K`), a basis `B` of `W ≤ V μ` of
size `r`, `N` target draws `v : Fin N → W`, and a level-`j+1` pool of post-measurement states
`PoolState` hiding `K` (each costing `prevCopies` base `Prep` calls), constructs a concrete
`PoolPreparation G (K ⊔ A)` producing `N` output states hiding `K ⊔ A` with total base-`Prep`
consumption `(r + N + ∑ t, f2Weight (B.equivFun (v t))) * prevCopies`. -/
noncomputable def PoolPreparation.basisPoolAdvance {G : Type} [Group G] [Finite G] {μ r N : ℕ}
    {A A' K : Subgroup G} {φ : V μ → G}
    (h : IsLayer A A' φ) (hK : A' ≤ K)
    {W : Submodule (ZMod 2) (V μ)} (B : Module.Basis (Fin r) (ZMod 2) W) (v : Fin N → W)
    (prevCopies : ℕ)
    {Y : Fin N → Fin (r + 1) → Type} [∀ t j, Fintype (Y t j)] [∀ t j, DecidableEq (Y t j)]
    {Δ : ∀ t j, Representation G (Y t j)} {ψ : ∀ t j, Y t j → ℂ}
    (hpool : ∀ t j, PoolState h K (Δ t j) (basisPoolChars B (v t) j) (ψ t j)) :
    PoolPreparation G (K ⊔ A) where
  batch := N
  copies := (r + N + ∑ t : Fin N, f2Weight (B.equivFun (v t))) * prevCopies
  Out t := ∀ j : basisPoolSupport B (v t), Y t j.1
  fintypeOut _ := inferInstance
  decEqOut _ := inferInstance
  rep t := subsetRep (basisPoolSupport B (v t)) (Δ t)
  state t := tensorOfFamily fun j : basisPoolSupport B (v t) => ψ t j.1
  hides t := basisPoolStep_hides h hK B (v t) (hpool t)

/-- **Unconditional Consumption Bound for `PoolPreparation.basisPoolAdvance`**:
Over uniform i.i.d. target vectors `v : Fin N → W`, the fraction of draws whose concrete
`basisPoolAdvance` copy count exceeds `(r + N * (1 + r / 2 + ε)) * prevCopies` is at most
`exp (-2 * N * ε ^ 2 / r)`. -/
theorem basisPoolAdvance_copies_tail_le {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] [DecidableEq W] {r N : ℕ} (hN : 0 < N) (hr : 0 < r)
    (B : Module.Basis (Fin r) (ZMod 2) W) {ε : ℝ} (hε : 0 ≤ ε) :
    (((Finset.univ : Finset (Fin N → W)).filter (fun v =>
      (r : ℝ) + (N : ℝ) * (1 + (r : ℝ) / 2 + ε) ≤
        ((r + N + ∑ t : Fin N, f2Weight (B.equivFun (v t)) : ℕ) : ℝ))).card : ℝ) /
      ((Fintype.card W ^ N : ℕ) : ℝ) ≤
      Real.exp (-2 * (N : ℝ) * ε ^ 2 / (r : ℝ)) := by
  have htail := basis_pool_refill_tail_le hN hr B hε
  have hcongr :
      (Finset.univ.filter (fun v : Fin N → W =>
        (r : ℝ) + (N : ℝ) * (1 + (r : ℝ) / 2 + ε) ≤
          ((r + N + ∑ t : Fin N, f2Weight (B.equivFun (v t)) : ℕ) : ℝ))) =
      (Finset.univ.filter (fun v : Fin N → W =>
        (r : ℝ) + (N : ℝ) * (1 + (r : ℝ) / 2 + ε) ≤
          ((r + ∑ t : Fin N, (1 + f2Weight (B.equivFun (v t))) : ℕ) : ℝ))) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(basis_pool_refill_cost B v).2]
  rwa [hcongr]

/-! ## 3. Concrete `ML-KEM-512` Unconditional Tail Check (`r = 688, ε = 1, w = 346, N = 4096`) -/

/-- **Unconditional `ML-KEM-512` Basis-Pool Tail (`r = 688, ε = 1, w = 346, N = 4096`)**:
`exp (-2 * 4096 * 1^2 / 688) < 1 / 10000`, so across all `κ = 10` levels the union-bound
probability of exceeding amortized per-output consumption `w = 346` is `< 1 / 1000`. -/
theorem mlkem512_basis_pool_tail_lt :
    Real.exp (-2 * (4096 : ℝ) * (1 : ℝ) ^ 2 / (688 : ℝ)) < 1 / 10000 := by
  have harg : (-2 * (4096 : ℝ) * (1 : ℝ) ^ 2 / (688 : ℝ)) ≤ -10 := by norm_num
  have hexp : Real.exp (-2 * (4096 : ℝ) * (1 : ℝ) ^ 2 / (688 : ℝ)) ≤ Real.exp (-10) :=
    Real.exp_le_exp.mpr harg
  have h10 : Real.exp (-10 : ℝ) < 1 / 10000 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 10) (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := by
      have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h4
      linarith
    have hpow : (1 / 10000 : ℝ)⁻¹ < (2.7 : ℝ) ^ 10 := by norm_num
    have hexp10 : (Real.exp 1) ^ 10 = Real.exp 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [← hexp10]
    exact lt_trans hpow (pow_lt_pow_left₀ he (by norm_num) (by norm_num))
  linarith

/-! ## 4. Multi-Level Batch `PoolPreparation` Copy Bound & Real CM `D = 4096` Basis-Pool Tail -/

/-- Whenever a batch draw `v : Fin N → W` stays within the amortized budget
`r + N + ∑ t, f2Weight (B.equivFun (v t)) ≤ w * N`, the concrete `basisPoolAdvance` copy count is
at most `w * N * prevCopies`. -/
theorem basisPoolAdvance_copies_le {G : Type} [Group G] [Finite G] {μ r N prevCopies w : ℕ}
    {A A' K : Subgroup G} {φ : V μ → G}
    (h : IsLayer A A' φ) (hK : A' ≤ K)
    {W : Submodule (ZMod 2) (V μ)} (B : Module.Basis (Fin r) (ZMod 2) W) (v : Fin N → W)
    {Y : Fin N → Fin (r + 1) → Type} [∀ t j, Fintype (Y t j)] [∀ t j, DecidableEq (Y t j)]
    {Δ : ∀ t j, Representation G (Y t j)} {ψ : ∀ t j, Y t j → ℂ}
    (hpool : ∀ t j, PoolState h K (Δ t j) (basisPoolChars B (v t) j) (ψ t j))
    (hgood : r + N + ∑ t : Fin N, f2Weight (B.equivFun (v t)) ≤ w * N) :
    (PoolPreparation.basisPoolAdvance h hK B v prevCopies hpool).copies ≤ w * N * prevCopies := by
  simp only [PoolPreparation.basisPoolAdvance]
  exact Nat.mul_le_mul_right prevCopies hgood

/-- **Multi-Level Inductive Copy Bound for Batch-`N` Basis-Pool Towers**:
If each of `ℓ` levels advances a batch of `N` hiding states with per-output amortized width `w`
(i.e. `copies (k + 1) ≤ w * copies k` per output), then after `ℓ` levels the total starting copies
per batch is at most `w ^ ℓ * baseCopies`. -/
theorem pool_tower_copies_le {ℓ w baseCopies : ℕ} (c : ℕ → ℕ)
    (h0 : c 0 ≤ baseCopies) (hstep : ∀ k < ℓ, c (k + 1) ≤ w * c k) :
    c ℓ ≤ w ^ ℓ * baseCopies := by
  induction ℓ with
  | zero => simpa using h0
  | succ k ih =>
    have hk : c k ≤ w ^ k * baseCopies := ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)
    calc c (k + 1) ≤ w * c k := hstep k (Nat.lt_succ_self k)
      _ ≤ w * (w ^ k * baseCopies) := Nat.mul_le_mul_left w hk
      _ = w ^ (k + 1) * baseCopies := by ring

/-- **Real CM `End_R` (`D = 4096`) Basis-Pool Tail for `ML-KEM-512`**:
At `r = 4096`, `ε = 1`, `N = 24576`, `w = 2050`, the single-level overflow probability is
`exp (-2 * 24576 * 1^2 / 4096) = exp (-12) < 1 / 100000`, so across all `ℓ = 14` levels
(`Rsq = 3329^2, kap = 15`), the union-bound overflow probability is `< 14 / 100000 < 1 / 5000`. -/
theorem cm_mlkem512_basis_pool_tail_lt :
    Real.exp (-2 * (24576 : ℝ) * (1 : ℝ) ^ 2 / (4096 : ℝ)) < 1 / 100000 ∧
    14 * Real.exp (-2 * (24576 : ℝ) * (1 : ℝ) ^ 2 / (4096 : ℝ)) < 1 / 5000 := by
  have harg : (-2 * (24576 : ℝ) * (1 : ℝ) ^ 2 / (4096 : ℝ)) = -12 := by norm_num
  have h12 : Real.exp (-12 : ℝ) < 1 / 100000 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 12) (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := by
      have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h4
      linarith
    have hpow : (1 / 100000 : ℝ)⁻¹ < (2.7 : ℝ) ^ 12 := by norm_num
    have hexp12 : (Real.exp 1) ^ 12 = Real.exp 12 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [← hexp12]
    exact lt_trans hpow (pow_lt_pow_left₀ he (by norm_num) (by norm_num))
  rw [harg]
  exact ⟨h12, by linarith⟩

end QL.MLKEMn256
