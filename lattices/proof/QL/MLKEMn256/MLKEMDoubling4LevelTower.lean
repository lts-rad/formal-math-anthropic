/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.MLKEMDirectClassHides
public import QL.MLKEMn256.DoublingNormalConversion
public import QL.MLKEMn256.UnitaryDoublingFullRank
public import QL.MLKEMn256.PoolPreparation
public import QL.MLKEMn256.RealP01Sieve
import Mathlib.Tactic.NormNum.Prime

/-!
# 4-Level Doubling Tower on `MLKEMUnitaryGroup`, Exact `IsSeries 4` Obstruction, Unconditional `ε₁ = 0` Class-State Hiding, and E1 Algebraic Obstruction

Executes and formally verifies the 5-part analysis for the 4-level doubling-exponent congruence
tower on `MLKEMUnitaryGroup u 256 15` (`u = 2 * d + 1 ∈ {5, 7, 9}` for NIST FIPS 203
ML-KEM-512 / 768 / 1024 at `n = 256, q = 3329`), establishing BOTH every theorem that holds
unconditionally AND formal Lean impossibility / counterexample proofs for the exact mathematical
obstructions encountered:

1. **Part 1 — Exact Tower Identification, 4-Level `AbelianLayer` Tower, and Formal `IsSeries 4` / Centrality Obstructions**:
   - `unitaryDoublingSub15 u k`: the 4-level doubling tower `Γ^U(2^(min (2^k) 15))` inside
     `MLKEMUnitaryGroup u 256 15` (`⊤ = D₀ ≥ D₁ ≥ D₂ ≥ D₃ ≥ D₄ = ⊥`), with normality,
     abelian quotients (`[D_k, D_k] ≤ D_{k+1}`), and exponent bound (`g^(2^(2^k)) ∈ D_{k+1}`).
   - `doublingSub_comap_mlkemUnitaryToGam`: exact subgroup pullback identity
     `(doublingSub (mlkemPublicGenQuery A) k).comap (mlkemUnitaryToGam hd hm A) = unitaryDoublingSub15 (d + m) k`
     for all `k : ℕ` (and `doublingSub_comap_mlkemKannan` for `mlkemKannanGenQuery A t`).
   - `mlkemUnitary_doubling4_abelianLayers`: unconditional 4-level `AbelianLayer` tower on
     `MLKEMUnitaryGroup u 256 15` with moduli `N_k = 2^(2^k) ∈ {2, 4, 16, 256}` and generator
     ranks `≤ u^2 * 128 + u` (`3205 / 6279 / 10377` — strictly below `doublingLevelWidth q.D k`).
   - `not_exists_isSeries_le12_mlkemUnitary` & `not_exists_isLayer_unitaryDoubling1`: **formal
     impossibility proof** that NO `μ, S, φ` can satisfy `QL.Stab.IsSeries ℓ μ S φ` for any
     `ℓ ≤ 12` (in particular **`ℓ = 4`**) on `MLKEMUnitaryGroup u 256 15`, because `IsSeries ℓ`
     forces `∀ g, g^(2^ℓ) = 1` whereas `MLKEMUnitaryGroup u 256 15` contains an element `g ∈ D₁`
     with `g^2 ∉ D₂` and `g^(2^12) ≠ 1`.
   - `not_central_unitaryDoubling1`: **formal non-centrality proof** that for `u ≥ 2`,
     `¬ QL.Stab.Central (unitaryDoublingSub15 u 1) (unitaryDoublingSub15 u 2)` (hence
     `Case true 1 4` fails on the 4-level doubling tower; it is normal abelian, not central).

2. **Part 2 — `Stab.prepCount 4 μ d < 2^100` Bounds & 4-Level Doubling Recovery on `MLKEMUnitaryGroup`**:
   - `mlkem_doubling4_prepCount_lt_2p100`: proves `Stab.prepCount 4 μ 1 < 2^50 / 2^54 / 2^57`
     (and with normal-conversion padding `d = 129`, `Stab.prepCount 4 μ 129 < 2^51 / 2^55 / 2^58`
     with `prepCount 4 μ 129 * stepError false 129 < 1/64`, as well as
     `Stab.prepCount 4 (doublingLevelWidth q.D) 1 < 2^62 / 2^66 / 2^69`) — all `< 2^100` across
     ML-KEM-512 / 768 / 1024.
   - `mlkemKannan_unitary_4level_doubling_to_splitAll`: composes the 4-level `AbelianLayer`
     tower on `MLKEMUnitaryGroup (2*d+1) 256 15` with `doublingTower_4level_nondegenerate_recovery`
     and `mlkemKannan_unitary_generators_to_splitAll` to obtain `Pair.AllIn`, `Pair.Generates`,
     and `Pair.SplitAll`.

3. **Part 3 — Unconditional `hstores` Discharge & `Stab.Within` / `Near` at `ε₁ = 0` (`ν = r ≤ 2304`)**:
   - `mlkemKannan_classStore_stores`: discharges `Pair.Stores (.id _) (occurring ...) enc`
     **unconditionally** on the concrete finite type `Option ↥(occurring ...)` at `ν = r ≤ 2304`.
   - `mlkemKannan_unitary_within_zero`: unconditional `Stab.Within Δ_U (H.comap ι) 0 ψ_class`
     (exact `ε₁ = 0`, zero `hstores` hypothesis, zero `hbhat` hypothesis!).
   - `mlkemKannan_unitary_near_zero_stabilizer`: pulls back via `near_embedded_restrict_hom` to
     `Near (regular e) (H.comap ι) 0` and plugs into `mlkemUnitary_stabilizer_sharp` (`ℓ = 14`)
     with exact error `1 / 16 + prepCount 14 μ 1 * 0 = 1 / 16`.
   - Concrete plain `Staged Unit Λ` circuit `prep`: already discharged unconditionally at
     `ε₁ = eps₁ r q.Rsq` (`prepCount * ε₁ ≤ 1/16`) via `P01`'s `CopyInput` (`q.toInput.prep`) in
     `mlkemKannan_unitary_concrete_recovery`.

4. **Part 4 — E1 Composition & Formal Algebraic Obstruction on `L_K = Λ_{A, t}`**:
   - `mlkemKannan_secret_not_orth_summand`: **formal counterexample / obstruction theorem** proving
     that for EVERY `1 ≤ d` and EVERY public matrix `A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329)`,
     the valid ultra-short ML-KEM secret `(s, e) = (0, (1, 0, …, 0))` (`‖(s, e)‖² = 1`, `‖v‖² = 2`)
     has **NO** orthogonal projection `p ∈ Pair.BB 1 q.L q.L` (hence NO `p ∈ Pair.BBE 1 q.L q.L (endStr q.Ω)`)
     fixing `v = mlkemKannanSecretVec s e` and mapping `q.L` into `R_ℚ · v` (because `2 ∤ 3329`!).
   - `mlkem3329_e1_unitary_and_decoding_summary`: packages both unconditional halves —
     (i) `MLKEMUnitaryGroup` → `FindsGenerators` → `Pair.Splits` (`≥ 7/8`) on `mlkemKannanGenQuery A t`,
     and (ii) `MLWE.listDecode` (`Sure filtAns`, `IsDecodingQuery 256 (2*d) J`) + `1/16` bad-key
     fraction + `UnitsData.spec` (`UnitsAll`, `≥ 3/4`) + `P01`'s closed `Minimal.QuantumProgram`
     solving `Minimal.MLKEMLike.keyRecovery p 256 3329` on `≥ 15/16` of keys.
-/

@[expose] public section

namespace QL.MLKEMn256

open QL QL.Pair QL.Adjoint QL.Stab QL.Sieve QL.Eight QL.MLWE QL.Four QL.Sharp QL.Minimal QL.Minimal.MLKEMLike QL.KEM Matrix
open scoped Pointwise BigOperators

/-! ### Generic Noncommutative Ring Identities (Fast Elaboration Helpers) -/

private lemma ring_sq_one_add {R : Type*} [Ring R] (a : R) :
    (1 + a) * (1 + a) - 1 = (a + a) + a * a := by noncomm_ring

private lemma ring_sq_three {R : Type*} [Ring R] (a b : R) :
    (1 + a + b) * (1 + a + b) =
      1 + (a + a) + (((b + b) + a * a + a * b + b * a + b * b)) := by noncomm_ring

private lemma ring_sq_three_alt {R : Type*} [Ring R] (a b : R) :
    (1 + a + b) * (1 + a + b) =
      1 + (a + a) + a * a + (b + b) + (a * b + b * a) + b * b := by noncomm_ring

private lemma ring_comm_one_add {R : Type*} [Ring R] (a b : R) :
    (1 + a) * (1 + b) - (1 + b) * (1 + a) = a * b - b * a := by noncomm_ring

private lemma ring_two_pow_add_self {R : Type*} [Ring R] (r : ℕ) (X : R) :
    (2 : R) ^ r * X + (2 : R) ^ r * X = (2 : R) ^ (r + 1) * X := by
  rw [pow_succ', mul_assoc, two_mul]

private lemma group_pow_two_pow_succ {G : Type*} [Group G] (x : G) (t : ℕ) :
    (x ^ (2 ^ t)) ^ 2 = x ^ (2 ^ (t + 1)) := by
  rw [← pow_mul, pow_succ]

private lemma cayleyRaw_expand {R : Type} [Ring R] (κ k : ℕ) (hk : 1 ≤ k)
    (h2z : (2 : R) ^ κ = 0) (X : R) :
    ∃ Q : R, cayleyRaw κ k X = 1 + (2 : R) ^ (k + 1) * X + (2 : R) ^ (2 * k + 1) * Q := by
  have h2comm : ∀ Z : R, Commute (2 : R) Z := fun Z => Commute.ofNat_left 2 Z
  have hinv_uc : (1 - (2 : R) ^ k * X) * geomInv κ ((2 : R) ^ k * X) = 1 := by
    unfold geomInv
    rw [Finset.mul_sum]
    have hs : ∀ i ∈ Finset.range κ, (1 - (2 : R) ^ k * X) * ((2 : R) ^ k * X) ^ i =
        ((2 : R) ^ k * X) ^ i - ((2 : R) ^ k * X) ^ (i + 1) := fun i _ => by rw [sub_mul, one_mul, pow_succ']
    rw [Finset.sum_congr rfl hs, Finset.sum_range_sub']
    have hzero : ((2 : R) ^ k * X) ^ κ = 0 := by
      rw [((h2comm X).pow_left k).mul_pow, ← pow_mul,
        show k * κ = κ + (k * κ - κ) by have := Nat.le_mul_of_pos_left κ hk; omega,
        pow_add, h2z, zero_mul, zero_mul]
    simp [hzero]
  have hsub : cayleyRaw κ k X - 1 = (2 : R) ^ (k + 1) * (X * geomInv κ ((2 : R) ^ k * X)) := by
    unfold cayleyRaw
    have hadd : (1 + (2 : R) ^ k * X) = (1 - (2 : R) ^ k * X) + (2 : R) ^ (k + 1) * X := by
      rw [pow_succ', mul_assoc, two_mul]; abel
    rw [hadd, add_mul, hinv_uc, add_sub_cancel_left, mul_assoc]
  have hgi : geomInv κ ((2 : R) ^ k * X) = 1 + (2 : R) ^ k * (X * geomInv κ ((2 : R) ^ k * X)) := by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add] at hinv_uc
    rw [← mul_assoc]; exact hinv_uc
  refine ⟨X * (X * geomInv κ ((2 : R) ^ k * X)), ?_⟩
  have hc := eq_add_of_sub_eq' hsub
  conv_lhs => rw [hc, hgi]
  rw [mul_add, mul_one, mul_add, ← add_assoc]
  congr 1
  rw [← mul_assoc X, ← ((h2comm X).pow_left k).eq, ← mul_assoc ((2 : R) ^ (k + 1)),
    ← mul_assoc ((2 : R) ^ (k + 1)), ← pow_add, show k + 1 + k = 2 * k + 1 by omega]
  simp only [mul_assoc]

private lemma cayleyRaw_sq_sub {R : Type} [Ring R] (κ j : ℕ) (hj : 1 ≤ j)
    (h2z : (2 : R) ^ κ = 0) (X : R) :
    ∃ W : R, cayleyRaw κ j X * cayleyRaw κ j X - cayleyRaw κ (j + 1) X = (2 : R) ^ (j + 3) * W := by
  have h2comm : ∀ Z : R, Commute (2 : R) Z := fun Z => Commute.ofNat_left 2 Z
  obtain ⟨R₁, hR₁⟩ := cayleyRaw_expand κ j hj h2z X
  obtain ⟨R₂, hR₂⟩ := cayleyRaw_expand κ (j + 1) (by omega) h2z X
  have h1 : cayleyRaw κ j X * cayleyRaw κ j X =
      1 + (2 : R) ^ (j + 2) * X + (2 : R) ^ (2 * j + 2) * (X * X) +
      (2 : R) ^ (2 * j + 2) * R₁ + (2 : R) ^ (3 * j + 2) * (X * R₁ + R₁ * X) +
      (2 : R) ^ (4 * j + 2) * (R₁ * R₁) := by
    rw [hR₁]
    have ha := ring_two_pow_add_self (j + 1) X
    have hb := ring_two_pow_add_self (2 * j + 1) R₁
    have hc : (2 : R) ^ (j + 1) * X * ((2 : R) ^ (j + 1) * X) = (2 : R) ^ (2 * j + 2) * (X * X) := by
      rw [mul_assoc, ← mul_assoc X, ← ((h2comm X).pow_left (j + 1)).eq, ← mul_assoc ((2 : R) ^ (j + 1)),
        ← mul_assoc ((2 : R) ^ (j + 1)), ← pow_add, show j + 1 + (j + 1) = 2 * j + 2 by omega]
      simp only [mul_assoc]
    have hd : (2 : R) ^ (j + 1) * X * ((2 : R) ^ (2 * j + 1) * R₁) = (2 : R) ^ (3 * j + 2) * (X * R₁) := by
      rw [mul_assoc, ← mul_assoc X, ← ((h2comm X).pow_left (2 * j + 1)).eq, ← mul_assoc ((2 : R) ^ (j + 1)),
        ← mul_assoc ((2 : R) ^ (j + 1)), ← pow_add, show j + 1 + (2 * j + 1) = 3 * j + 2 by omega]
      simp only [mul_assoc]
    have he' : (2 : R) ^ (2 * j + 1) * R₁ * ((2 : R) ^ (j + 1) * X) = (2 : R) ^ (3 * j + 2) * (R₁ * X) := by
      rw [mul_assoc, ← mul_assoc R₁, ← ((h2comm R₁).pow_left (j + 1)).eq, ← mul_assoc ((2 : R) ^ (2 * j + 1)),
        ← mul_assoc ((2 : R) ^ (2 * j + 1)), ← pow_add, show 2 * j + 1 + (j + 1) = 3 * j + 2 by omega]
      simp only [mul_assoc]
    have hf : (2 : R) ^ (2 * j + 1) * R₁ * ((2 : R) ^ (2 * j + 1) * R₁) = (2 : R) ^ (4 * j + 2) * (R₁ * R₁) := by
      rw [mul_assoc, ← mul_assoc R₁, ← ((h2comm R₁).pow_left (2 * j + 1)).eq, ← mul_assoc ((2 : R) ^ (2 * j + 1)),
        ← mul_assoc ((2 : R) ^ (2 * j + 1)), ← pow_add, show 2 * j + 1 + (2 * j + 1) = 4 * j + 2 by omega]
      simp only [mul_assoc]
    calc (1 + (2 : R) ^ (j + 1) * X + (2 : R) ^ (2 * j + 1) * R₁) *
          (1 + (2 : R) ^ (j + 1) * X + (2 : R) ^ (2 * j + 1) * R₁)
        = 1 + ((2 : R) ^ (j + 1) * X + (2 : R) ^ (j + 1) * X) +
            (2 : R) ^ (j + 1) * X * ((2 : R) ^ (j + 1) * X) +
            ((2 : R) ^ (2 * j + 1) * R₁ + (2 : R) ^ (2 * j + 1) * R₁) +
            ((2 : R) ^ (j + 1) * X * ((2 : R) ^ (2 * j + 1) * R₁) +
             (2 : R) ^ (2 * j + 1) * R₁ * ((2 : R) ^ (j + 1) * X)) +
            (2 : R) ^ (2 * j + 1) * R₁ * ((2 : R) ^ (2 * j + 1) * R₁) :=
            ring_sq_three_alt _ _
      _ = 1 + (2 : R) ^ (j + 2) * X + (2 : R) ^ (2 * j + 2) * (X * X) +
            (2 : R) ^ (2 * j + 2) * R₁ + (2 : R) ^ (3 * j + 2) * (X * R₁ + R₁ * X) +
            (2 : R) ^ (4 * j + 2) * (R₁ * R₁) := by
          rw [ha, hb, hc, hd, he', hf, mul_add]
  have hp1 : (2 : R) ^ (2 * j + 2) = (2 : R) ^ (j + 3) * (2 : R) ^ (j - 1) := by
    rw [← pow_add]; congr 1; omega
  have hp2 : (2 : R) ^ (3 * j + 2) = (2 : R) ^ (j + 3) * (2 : R) ^ (2 * j - 1) := by
    rw [← pow_add]; congr 1; omega
  have hp3 : (2 : R) ^ (4 * j + 2) = (2 : R) ^ (j + 3) * (2 : R) ^ (3 * j - 1) := by
    rw [← pow_add]; congr 1; omega
  have hp4 : (2 : R) ^ (2 * (j + 1) + 1) = (2 : R) ^ (j + 3) * (2 : R) ^ j := by
    rw [← pow_add]; congr 1; omega
  refine ⟨(2 : R) ^ (j - 1) * (X * X) + (2 : R) ^ (j - 1) * R₁ +
    (2 : R) ^ (2 * j - 1) * (X * R₁ + R₁ * X) + (2 : R) ^ (3 * j - 1) * (R₁ * R₁) -
    (2 : R) ^ j * R₂, ?_⟩
  rw [h1, hR₂, hp1, hp2, hp3, hp4]
  simp only [mul_sub, mul_add, mul_assoc]
  abel

private lemma ring_pow_two_pow_expand {R : Type*} [Ring R] (X R₀ : R) (k : ℕ) :
    ∃ Rk : R, (1 + (2 : R) ^ 2 * X + (2 : R) ^ 3 * R₀) ^ (2 ^ k) =
      1 + (2 : R) ^ (k + 2) * X + (2 : R) ^ (k + 3) * Rk := by
  have h2comm : ∀ Z : R, Commute (2 : R) Z := fun Z => Commute.ofNat_left 2 Z
  induction k with
  | zero => exact ⟨R₀, by simp⟩
  | succ k ih =>
    obtain ⟨Rk, hRk⟩ := ih
    rw [pow_succ 2 k, pow_mul, sq, hRk]
    have h1 := ring_two_pow_add_self (k + 2) X
    have h2 := ring_two_pow_add_self (k + 3) Rk
    have h3 : (2 : R) ^ (k + 2) * X * ((2 : R) ^ (k + 2) * X) =
        (2 : R) ^ (k + 4) * ((2 : R) ^ k * (X * X)) := by
      rw [mul_assoc, ← mul_assoc X, ← ((h2comm X).pow_left (k + 2)).eq, ← mul_assoc ((2 : R) ^ (k + 2)),
        ← mul_assoc ((2 : R) ^ (k + 2)), ← pow_add, show k + 2 + (k + 2) = (k + 4) + k by omega, pow_add]
      simp only [mul_assoc]
    have h4 : (2 : R) ^ (k + 2) * X * ((2 : R) ^ (k + 3) * Rk) =
        (2 : R) ^ (k + 4) * ((2 : R) ^ (k + 1) * (X * Rk)) := by
      rw [mul_assoc, ← mul_assoc X, ← ((h2comm X).pow_left (k + 3)).eq, ← mul_assoc ((2 : R) ^ (k + 2)),
        ← mul_assoc ((2 : R) ^ (k + 2)), ← pow_add, show k + 2 + (k + 3) = (k + 4) + (k + 1) by omega, pow_add]
      simp only [mul_assoc]
    have h5 : (2 : R) ^ (k + 3) * Rk * ((2 : R) ^ (k + 2) * X) =
        (2 : R) ^ (k + 4) * ((2 : R) ^ (k + 1) * (Rk * X)) := by
      rw [mul_assoc, ← mul_assoc Rk, ← ((h2comm Rk).pow_left (k + 2)).eq, ← mul_assoc ((2 : R) ^ (k + 3)),
        ← mul_assoc ((2 : R) ^ (k + 3)), ← pow_add, show k + 3 + (k + 2) = (k + 4) + (k + 1) by omega, pow_add]
      simp only [mul_assoc]
    have h6 : (2 : R) ^ (k + 3) * Rk * ((2 : R) ^ (k + 3) * Rk) =
        (2 : R) ^ (k + 4) * ((2 : R) ^ (k + 2) * (Rk * Rk)) := by
      rw [mul_assoc, ← mul_assoc Rk, ← ((h2comm Rk).pow_left (k + 3)).eq, ← mul_assoc ((2 : R) ^ (k + 3)),
        ← mul_assoc ((2 : R) ^ (k + 3)), ← pow_add, show k + 3 + (k + 3) = (k + 4) + (k + 2) by omega, pow_add]
      simp only [mul_assoc]
    refine ⟨Rk + (2 : R) ^ k * (X * X) + (2 : R) ^ (k + 1) * (X * Rk) +
      (2 : R) ^ (k + 1) * (Rk * X) + (2 : R) ^ (k + 2) * (Rk * Rk), ?_⟩
    calc (1 + (2 : R) ^ (k + 2) * X + (2 : R) ^ (k + 3) * Rk) *
          (1 + (2 : R) ^ (k + 2) * X + (2 : R) ^ (k + 3) * Rk)
        = 1 + ((2 : R) ^ (k + 2) * X + (2 : R) ^ (k + 2) * X) +
            (((2 : R) ^ (k + 3) * Rk + (2 : R) ^ (k + 3) * Rk) +
             (2 : R) ^ (k + 2) * X * ((2 : R) ^ (k + 2) * X) +
             (2 : R) ^ (k + 2) * X * ((2 : R) ^ (k + 3) * Rk) +
             (2 : R) ^ (k + 3) * Rk * ((2 : R) ^ (k + 2) * X) +
             (2 : R) ^ (k + 3) * Rk * ((2 : R) ^ (k + 3) * Rk)) := ring_sq_three _ _
      _ = 1 + (2 : R) ^ (k + 3) * X + (2 : R) ^ (k + 4) *
            (Rk + (2 : R) ^ k * (X * X) + (2 : R) ^ (k + 1) * (X * Rk) +
             (2 : R) ^ (k + 1) * (Rk * X) + (2 : R) ^ (k + 2) * (Rk * Rk)) := by
          rw [h1, h2, h3, h4, h5, h6]; simp only [mul_add]

private lemma unitaryCongrSub_comm_general {A : Type} [Ring A] [StarRing A] {i j : ℕ}
    {g a : unitary A} (hg : g ∈ unitaryCongrSub A i) (ha : a ∈ unitaryCongrSub A j) :
    g * a * g⁻¹ * a⁻¹ ∈ unitaryCongrSub A (i + j) := by
  rcases hg with ⟨X, hX⟩
  rcases ha with ⟨Y, hY⟩
  have hg_eq : (g : A) = 1 + (2 : A) ^ i * X := eq_add_of_sub_eq' hX
  have ha_eq : (a : A) = 1 + (2 : A) ^ j * Y := eq_add_of_sub_eq' hY
  have h2comm : ∀ (r : ℕ) (Z : A), Z * (2 : A) ^ r = (2 : A) ^ r * Z := fun r Z =>
    ((Commute.ofNat_left 2 Z).pow_left r).symm.eq
  have hcomm : (g : A) * (a : A) - (a : A) * (g : A) = (2 : A) ^ (i + j) * (X * Y - Y * X) := by
    rw [hg_eq, ha_eq]
    calc (1 + (2 : A) ^ i * X) * (1 + (2 : A) ^ j * Y) -
          (1 + (2 : A) ^ j * Y) * (1 + (2 : A) ^ i * X)
        = ((2 : A) ^ i * X) * ((2 : A) ^ j * Y) - ((2 : A) ^ j * Y) * ((2 : A) ^ i * X) :=
            ring_comm_one_add _ _
      _ = (2 : A) ^ i * (X * (2 : A) ^ j) * Y - (2 : A) ^ j * (Y * (2 : A) ^ i) * X := by
            simp only [mul_assoc]
      _ = (2 : A) ^ i * ((2 : A) ^ j * X) * Y - (2 : A) ^ j * ((2 : A) ^ i * Y) * X := by
            rw [h2comm j X, h2comm i Y]
      _ = ((2 : A) ^ i * (2 : A) ^ j) * (X * Y) - ((2 : A) ^ j * (2 : A) ^ i) * (Y * X) := by
            simp only [mul_assoc]
      _ = (2 : A) ^ (i + j) * (X * Y - Y * X) := by
            rw [← pow_add, ← pow_add, Nat.add_comm j i, mul_sub]
  have hinv_val : ((a : A) * (g : A)) * ((g⁻¹ : unitary A) * (a⁻¹ : unitary A) : A) = 1 :=
    congrArg (fun x : unitary A => (x : A)) (by group : (a * g) * (g⁻¹ * a⁻¹) = 1)
  refine ⟨(X * Y - Y * X) * ((g⁻¹ : unitary A) * (a⁻¹ : unitary A) : A), ?_⟩
  change ((g : A) * (a : A) * (g⁻¹ : unitary A) * (a⁻¹ : unitary A)) - 1 = _
  calc (g : A) * (a : A) * (g⁻¹ : unitary A) * (a⁻¹ : unitary A) - 1
      = ((g : A) * (a : A)) * ((g⁻¹ : unitary A) * (a⁻¹ : unitary A) : A) -
          ((a : A) * (g : A)) * ((g⁻¹ : unitary A) * (a⁻¹ : unitary A) : A) := by
          rw [hinv_val, mul_assoc]
    _ = ((g : A) * (a : A) - (a : A) * (g : A)) * ((g⁻¹ : unitary A) * (a⁻¹ : unitary A) : A) :=
          (sub_mul _ _ _).symm
    _ = (2 : A) ^ (i + j) * ((X * Y - Y * X) * ((g⁻¹ : unitary A) * (a⁻¹ : unitary A) : A)) := by
          rw [hcomm, mul_assoc]

private lemma liftScaled2p15_coeff {u n : ℕ} [NeZero n] (M : MLKEMUnitaryRing u n 15)
    (i j : Fin u) (r : Fin n) :
    Negacyclic.coefficients (liftScaled2p15 M i j) r =
      ((Negacyclic.coefficients (inv3329Mod2p15 • M i j) r).val : ℤ) := by
  change Negacyclic.coefficients (Negacyclic.ofCoefficients (fun s =>
    ((Negacyclic.coefficients (inv3329Mod2p15 • M i j) s).val : ℤ))) r = _
  exact congr_fun (Negacyclic.coefficients_ofCoefficients _) r

private lemma negacyclic_regular_col0 {n : ℕ} [NeZero n] (a : Negacyclic ℤ n) (r : Fin n) :
    Eight.regular (Negacyclic.basis ℤ n) a r 0 = ((Negacyclic.coefficients a r : ℤ) : ℚ) := by
  change ((Algebra.leftMulMatrix (Negacyclic.basis ℤ n) a r 0 : ℤ) : ℚ) = _
  congr 1
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  have hb0 : Negacyclic.basis ℤ n 0 = 1 := by
    apply Negacyclic.ext; intro t
    unfold Negacyclic.basis
    simp only [Module.Basis.coe_ofEquivFun]
    change Negacyclic.coefficients (Negacyclic.ofCoefficients (Pi.single (0 : Fin n) (1 : ℤ))) t = _
    rw [congr_fun (Negacyclic.coefficients_ofCoefficients _) t]
    by_cases ht : t = 0
    · subst ht; simp [Negacyclic.coefficients_one]
    · simp [ht, Negacyclic.coefficients_one]
  rw [hb0]
  change (Negacyclic.basis ℤ n).repr (a * 1) r = _
  rw [mul_one]; rfl

private lemma two_pow_eq_smul_one {u N : ℕ} [NeZero N] (e : ℕ) :
    (2 : MLKEMUnitaryRing u N 15) ^ e =
      ((2 : ZMod (2 ^ 15)) ^ e) • (1 : MLKEMUnitaryRing u N 15) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h1 : (2 : MLKEMUnitaryRing u N 15) ^ (e + 1) = (2 : MLKEMUnitaryRing u N 15) ^ e * 2 :=
      pow_succ _ e
    have h2 : (2 : ZMod (2 ^ 15)) ^ (e + 1) = (2 : ZMod (2 ^ 15)) ^ e * 2 := pow_succ _ e
    have htwo : (2 : MLKEMUnitaryRing u N 15) =
        (2 : ZMod (2 ^ 15)) • (1 : MLKEMUnitaryRing u N 15) := by
      rw [two_smul, one_add_one_eq_two]
    rw [h1, h2, ih, htwo, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_comm]

/-! ## Part 1: 4-Level Doubling Tower on `MLKEMUnitaryGroup u 256 15`, Pullback Identification,
`AbelianLayer` Construction, and Exact `IsSeries 4` / Centrality Obstructions -/

section Part1DoublingTower

/-- The `k`-th subgroup of the 4-level doubling tower on `MLKEMUnitaryGroup u 256 15`:
`D_k = Γ^U(2 ^ min (2 ^ k) 15)` for `k = 0, 1, 2, 3, 4` (`2^1, 2^2, 2^4, 2^8, 2^15`). -/
noncomputable def unitaryDoublingSub15 (u k : ℕ) : Subgroup (MLKEMUnitaryGroup u 256 15) :=
  unitarySeries (MLKEMUnitaryRing u 256 15) (min (2 ^ k) 15 - 1)

theorem unitaryDoublingSub15_zero (u : ℕ) : unitaryDoublingSub15 u 0 = ⊤ := by
  simpa [unitaryDoublingSub15] using unitarySeries_zero (A := MLKEMUnitaryRing u 256 15)

theorem unitaryDoublingSub15_four (u : ℕ) : unitaryDoublingSub15 u 4 = ⊥ := by
  simpa [unitaryDoublingSub15] using
    unitarySeries_bot (A := MLKEMUnitaryRing u 256 15) (κ := 15) (by omega)
      (two_pow_mlkemUnitaryRing_eq_zero u 256 15)

theorem unitaryDoublingSub15_anti (u k : ℕ) :
    unitaryDoublingSub15 u (k + 1) ≤ unitaryDoublingSub15 u k := by
  intro g hg
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
  exact unitaryCongrSub_antitone (A := MLKEMUnitaryRing u 256 15) (by omega) hg

theorem unitaryDoublingSub15_normal (u k : ℕ) :
    (unitaryDoublingSub15 u k).Normal :=
  ⟨fun x hx g => (unitaryCongrSub_normal (A := MLKEMUnitaryRing u 256 15)
    (min (2 ^ k) 15 - 1 + 1)).conj_mem x.1 hx g.1⟩

/-- Every quotient `D_k / D_{k+1}` of `unitaryDoublingSub15 u` is abelian:
`[D_k, D_k] ≤ D_{k+1}`. -/
theorem unitaryDoublingSub15_comm_mem (u k : ℕ) {g h : MLKEMUnitaryGroup u 256 15}
    (hg : g ∈ unitaryDoublingSub15 u k) (hh : h ∈ unitaryDoublingSub15 u k) :
    g * h * g⁻¹ * h⁻¹ ∈ unitaryDoublingSub15 u (k + 1) := by
  let A := MLKEMUnitaryRing u 256 15
  set e := min (2 ^ k) 15
  set e' := min (2 ^ (k + 1)) 15
  have he1 : 1 ≤ e := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  have he'1 : 1 ≤ e' := by have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; omega
  have hle : e' ≤ e + e := by
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega
  change IsCongrOne (e - 1 + 1) g.1.1 at hg
  change IsCongrOne (e - 1 + 1) h.1.1 at hh
  change IsCongrOne (e' - 1 + 1) (g * h * g⁻¹ * h⁻¹).1.1
  rw [Nat.sub_add_cancel he1] at hg hh
  rw [Nat.sub_add_cancel he'1]
  rcases hg with ⟨X, hX⟩
  rcases hh with ⟨Y, hY⟩
  have hg_eq : g.1.1 = 1 + (2 : A) ^ e * X := eq_add_of_sub_eq' hX
  have hh_eq : h.1.1 = 1 + (2 : A) ^ e * Y := eq_add_of_sub_eq' hY
  have h2comm : ∀ Z : A, Z * (2 : A) ^ e = (2 : A) ^ e * Z := fun Z =>
    ((Commute.ofNat_left 2 Z).pow_left e).symm.eq
  have hcomm : g.1.1 * h.1.1 - h.1.1 * g.1.1 = (2 : A) ^ (e + e) * (X * Y - Y * X) := by
    rw [hg_eq, hh_eq]
    calc (1 + (2 : A) ^ e * X) * (1 + (2 : A) ^ e * Y) -
          (1 + (2 : A) ^ e * Y) * (1 + (2 : A) ^ e * X)
        = ((2 : A) ^ e * X) * ((2 : A) ^ e * Y) - ((2 : A) ^ e * Y) * ((2 : A) ^ e * X) :=
            ring_comm_one_add _ _
      _ = (2 : A) ^ e * (X * (2 : A) ^ e) * Y - (2 : A) ^ e * (Y * (2 : A) ^ e) * X := by
            simp only [mul_assoc]
      _ = (2 : A) ^ e * ((2 : A) ^ e * X) * Y - (2 : A) ^ e * ((2 : A) ^ e * Y) * X := by
            rw [h2comm X, h2comm Y]
      _ = ((2 : A) ^ e * (2 : A) ^ e) * (X * Y - Y * X) := by
            rw [mul_sub]; simp only [mul_assoc]
      _ = (2 : A) ^ (e + e) * (X * Y - Y * X) := by rw [← pow_add]
  have hinv_val : (h.1.1 * g.1.1) * (g⁻¹.1.1 * h⁻¹.1.1) = 1 :=
    congrArg (fun x : MLKEMUnitaryGroup u 256 15 => x.1.1) (by group : (h * g) * (g⁻¹ * h⁻¹) = 1)
  have hpow : (2 : A) ^ (e + e) = (2 : A) ^ e' * (2 : A) ^ (e + e - e') := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  refine ⟨(2 : A) ^ (e + e - e') * ((X * Y - Y * X) * (g⁻¹.1.1 * h⁻¹.1.1)), ?_⟩
  change (g.1.1 * h.1.1 * g⁻¹.1.1 * h⁻¹.1.1) - 1 = _
  calc g.1.1 * h.1.1 * g⁻¹.1.1 * h⁻¹.1.1 - 1
      = (g.1.1 * h.1.1) * (g⁻¹.1.1 * h⁻¹.1.1) - (h.1.1 * g.1.1) * (g⁻¹.1.1 * h⁻¹.1.1) := by
          rw [hinv_val, mul_assoc]
    _ = (g.1.1 * h.1.1 - h.1.1 * g.1.1) * (g⁻¹.1.1 * h⁻¹.1.1) := (sub_mul _ _ _).symm
    _ = (2 : A) ^ (e + e) * ((X * Y - Y * X) * (g⁻¹.1.1 * h⁻¹.1.1)) := by
          rw [hcomm, mul_assoc]
    _ = (2 : A) ^ e' * ((2 : A) ^ (e + e - e') * ((X * Y - Y * X) * (g⁻¹.1.1 * h⁻¹.1.1))) := by
          rw [hpow, mul_assoc]

/-- Every quotient `D_k / D_{k+1}` of `unitaryDoublingSub15 u` has exponent dividing `2 ^ (2 ^ k)`:
for every `g ∈ D_k`, `g ^ (2 ^ (2 ^ k)) ∈ D_{k+1}`. -/
theorem unitaryDoublingSub15_pow_mem (u k : ℕ) {g : MLKEMUnitaryGroup u 256 15}
    (hg : g ∈ unitaryDoublingSub15 u k) :
    g ^ (2 ^ (2 ^ k)) ∈ unitaryDoublingSub15 u (k + 1) := by
  let A := MLKEMUnitaryRing u 256 15
  have hsq_step : ∀ (r : ℕ) (x : MLKEMUnitaryGroup u 256 15),
      1 ≤ r → IsCongrOne r x.1.1 → IsCongrOne (r + 1) (x ^ 2).1.1 := by
    intro r x hr ⟨X, hX⟩
    have hx : x.1.1 = 1 + (2 : A) ^ r * X := eq_add_of_sub_eq' hX
    have h2comm : Commute ((2 : A) ^ r) X := (Commute.ofNat_left 2 X).pow_left r
    have hpow : (2 : A) ^ r * (2 : A) ^ r = (2 : A) ^ (r + 1) * (2 : A) ^ (r - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    refine ⟨X + (2 : A) ^ (r - 1) * (X * X), ?_⟩
    rw [sq]
    change x.1.1 * x.1.1 - 1 = _
    rw [hx]
    have hquad : (2 : A) ^ r * X * ((2 : A) ^ r * X) = (2 : A) ^ (r + 1) * ((2 : A) ^ (r - 1) * (X * X)) := by
      rw [mul_assoc, ← mul_assoc X, ← h2comm.eq, ← mul_assoc ((2 : A) ^ r), ← mul_assoc ((2 : A) ^ r),
        hpow]; simp only [mul_assoc]
    have hlin : (2 : A) ^ r * X + (2 : A) ^ r * X = (2 : A) ^ (r + 1) * X :=
      ring_two_pow_add_self r X
    calc (1 + (2 : A) ^ r * X) * (1 + (2 : A) ^ r * X) - 1
        = ((2 : A) ^ r * X + (2 : A) ^ r * X) + (2 : A) ^ r * X * ((2 : A) ^ r * X) :=
            ring_sq_one_add _
      _ = (2 : A) ^ (r + 1) * X + (2 : A) ^ (r + 1) * ((2 : A) ^ (r - 1) * (X * X)) := by
          rw [hlin, hquad]
      _ = (2 : A) ^ (r + 1) * (X + (2 : A) ^ (r - 1) * (X * X)) := (mul_add _ _ _).symm
  have hpow_step : ∀ (t r : ℕ) (x : MLKEMUnitaryGroup u 256 15),
      1 ≤ r → IsCongrOne r x.1.1 → IsCongrOne (r + t) (x ^ (2 ^ t)).1.1 := by
    intro t
    induction t with
    | zero => intro r x _ hx; simpa using hx
    | succ t ih =>
      intro r x hr hx
      have h1 := ih r x hr hx
      have h2 := hsq_step (r + t) (x ^ (2 ^ t)) (by omega) h1
      have hexp : (x ^ (2 ^ t)) ^ 2 = x ^ (2 ^ (t + 1)) := group_pow_two_pow_succ x t
      rw [hexp, add_assoc] at h2
      exact h2
  set e := min (2 ^ k) 15
  set e' := min (2 ^ (k + 1)) 15
  have he1 : 1 ≤ e := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  have he'1 : 1 ≤ e' := by have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; omega
  have hge : e' ≤ e + 2 ^ k := by
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega
  change IsCongrOne (e - 1 + 1) g.1.1 at hg
  rw [Nat.sub_add_cancel he1] at hg
  have hres := hpow_step (2 ^ k) e g he1 hg
  change IsCongrOne (e' - 1 + 1) (g ^ (2 ^ (2 ^ k))).1.1
  rw [Nat.sub_add_cancel he'1]
  exact unitaryCongrSub_antitone (A := A) hge hres

/-! ### Exact Pullback Correspondence: `(doublingSub q k).comap ι = unitaryDoublingSub15 u k` -/

private lemma zmod_val_dvd_of_two_pow_mul {e : ℕ} (he : e ≤ 15) (x : ZMod (2 ^ 15)) :
    2 ^ e ∣ ((2 : ZMod (2 ^ 15)) ^ e * x).val := by
  have hdvd : 2 ^ e ∣ 2 ^ 15 := Nat.pow_dvd_pow 2 he
  have hcast : (2 : ZMod (2 ^ 15)) ^ e * x = (((2 ^ e * x.val : ℕ) : ZMod (2 ^ 15))) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast]
  exact (Nat.dvd_mod_iff hdvd).2 (dvd_mul_right _ _)

private lemma liftScaled2p15_pow_dvd {u N e : ℕ} [NeZero N] (he : e ≤ 15)
    {M Y : MLKEMUnitaryRing u N 15} (hsub : M = (2 : MLKEMUnitaryRing u N 15) ^ e * Y) :
    ∃ H : Matrix (Fin u) (Fin u) (Negacyclic ℤ N), liftScaled2p15 M = ((2 : ℤ) ^ e) • H := by
  have hent : ∀ i j, ∃ h : Negacyclic ℤ N, liftScaled2p15 M i j = ((2 : ℤ) ^ e) • h := by
    intro i j
    have hcoef : ∀ r : Fin N,
        ∃ z : ℤ, ((Negacyclic.coefficients (inv3329Mod2p15 • M i j) r).val : ℤ) = (2 : ℤ) ^ e * z := by
      intro r
      have h2mul : Negacyclic.coefficients (inv3329Mod2p15 • M i j) r =
          (2 : ZMod (2 ^ 15)) ^ e * (inv3329Mod2p15 * Negacyclic.coefficients (Y i j) r) := by
        rw [hsub]
        have h2Y : ((2 : MLKEMUnitaryRing u N 15) ^ e * Y) i j =
            ((2 : ZMod (2 ^ 15)) ^ e) • Y i j := by
          rw [two_pow_eq_smul_one e, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply]
        rw [h2Y, map_smul, Pi.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring
      rw [h2mul]
      obtain ⟨t, ht⟩ := zmod_val_dvd_of_two_pow_mul he (inv3329Mod2p15 * Negacyclic.coefficients (Y i j) r)
      exact ⟨(t : ℤ), by exact_mod_cast ht⟩
    choose z hz using hcoef
    refine ⟨Negacyclic.ofCoefficients z, ?_⟩
    apply Negacyclic.ext
    intro r
    have hL : Negacyclic.coefficients (liftScaled2p15 M i j) r =
        ((Negacyclic.coefficients (inv3329Mod2p15 • M i j) r).val : ℤ) := by
      change Negacyclic.coefficients (liftNegacyclic2p15 (inv3329Mod2p15 • M i j)) r = _
      exact congr_fun (Negacyclic.coefficients_ofCoefficients _) r
    have hR : Negacyclic.coefficients (((2 : ℤ) ^ e) • Negacyclic.ofCoefficients z) r =
        (2 : ℤ) ^ e * z r := by
      rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul,
        congr_fun (Negacyclic.coefficients_ofCoefficients z) r]
      push_cast; rfl
    rw [hL, hR, hz r]
  choose H hH using hent
  exact ⟨Matrix.of H, Matrix.ext fun i j => hH i j⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- **Exact Subgroup Pullback Correspondence**:
Pulling back the 4-level ambient congruence tower `doublingSub (mlkemPublicGenQuery A) k` along
the injective embedding `ι := mlkemUnitaryToGam hd hm A : MLKEMUnitaryGroup (d + m) 256 15 →* q.Γ`
equals `unitaryDoublingSub15 (d + m) k` identically for EVERY `k : ℕ`! -/
theorem doublingSub_comap_mlkemUnitaryToGam {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod 256 3329)) (k : ℕ) :
    (doublingSub (mlkemPublicGenQuery A) k).comap (mlkemUnitaryToGam hd hm A) =
      unitaryDoublingSub15 (d + m) k := by
  let q := mlkemPublicGenQuery A
  have hv := mlkemPublicGenQuery_validSplit hd hm A
  have hsetup := hv.toValid.setup
  have hk15 : kap q.Rsq = 15 := mlkemQary_deterministic_sz_bounds.1
  set e := min (2 ^ k) 15
  have he1 : 1 ≤ e := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  have he15 : e ≤ 15 := Nat.min_le_right _ _
  have hid_eq : doublingIdeal q k = ((2 : ℤ) ^ e) • q.ring := by
    simp [doublingIdeal, hk15, e]
  have hzsmul : ∀ {a b : ℕ}, a ≤ b → ((2 : ℤ) ^ b) • q.ring ≤ ((2 : ℤ) ^ a) • q.ring := by
    intro a b hab y hy
    rcases hy with ⟨x, hx, rfl⟩
    refine ⟨((2 : ℤ) ^ (b - a)) • x, q.ring.smul_mem _ hx, ?_⟩
    change ((2 : ℤ) ^ a) • (((2 : ℤ) ^ (b - a)) • x) = ((2 : ℤ) ^ b) • x
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hab]
  have hisIdeal : Adjoint.IsIdeal (q.term 0) (doublingIdeal q k) := by
    have hterm : q.term 0 = (2 : ℤ) • q.ring := by
      have h0 := hv.chain.last; rw [hv.zero] at h0; exact h0
    have hmul : q.ring * q.ring ≤ q.ring := Pair.rr_mul_rr hv.pair.le
    rw [hid_eq, hterm]
    refine ⟨by simpa [pow_one] using hzsmul he1, sup_le ?_ ?_⟩
    · rw [Submodule.mul_le]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h1 : ((2 : ℤ) • x) * (((2 : ℤ) ^ e) • y) = ((2 : ℤ) ^ (1 + e)) • (x * y) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_add, pow_one]
      change ((2 : ℤ) • x) * (((2 : ℤ) ^ e) • y) ∈ _
      rw [h1]
      exact hzsmul (by omega) (Submodule.smul_mem_pointwise_smul _ _ q.ring (hmul (Submodule.mul_mem_mul hx hy)))
    · rw [Submodule.mul_le]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h1 : (((2 : ℤ) ^ e) • x) * ((2 : ℤ) • y) = ((2 : ℤ) ^ (e + 1)) • (x * y) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_add, pow_one]
      change (((2 : ℤ) ^ e) • x) * ((2 : ℤ) • y) ∈ _
      rw [h1]
      exact hzsmul (by omega) (Submodule.smul_mem_pointwise_smul _ _ q.ring (hmul (Submodule.mul_mem_mul hx hy)))
  ext U
  simp only [Subgroup.mem_comap]
  constructor
  · intro hU
    set X := (3329 : ℤ) • negacyclicBlockMatrixHom d m (liftScaled2p15 (U.1.1 - 1))
    have hX0 : X ∈ q.term 0 := unitary_lift_mem_term0 hd hm A U
    have h0 : Gam.of q.L q.M (q.term 0) 0 = 1 := by
      apply Subtype.ext; apply Units.ext
      rw [hsetup.val_of (zero_mem _), induce_zero, add_zero]; rfl
    have hmem : (Gam.of q.L q.M (q.term 0) 0)⁻¹ * Gam.of q.L q.M (q.term 0) X ∈ doublingSub q k := by
      rw [h0, inv_one, one_mul]; exact hU
    rw [doublingSub, hsetup.inv_of_mul_of_mem_sub hisIdeal (zero_mem _) hX0, sub_zero,
      hid_eq, hk15] at hmem
    have hsup : ((2 : ℤ) ^ e) • q.ring ⊔ ((2 : ℤ) ^ 15) • q.ring = ((2 : ℤ) ^ e) • q.ring :=
      sup_eq_left.2 (hzsmul he15)
    rw [hsup] at hmem
    obtain ⟨Z, hZ, hZX⟩ := hmem
    change ((2 : ℤ) ^ e) • Z = X at hZX
    have hent_dvd : ∀ (i j : Fin (d + m)) (r : Fin 256),
        ((2 ^ e : ℕ) : ℤ) ∣ Negacyclic.coefficients (liftScaled2p15 (U.1.1 - 1) i j) r := by
      intro i j r
      have hstd := smul_3329_mlkemQary_rr_le_std A hZ
      obtain ⟨hnn, -⟩ := (Eight.mem_rr_mulStr).1 hstd
      let ev := mlkemCoordEquiv d m
      have hec : Pi.single (ev.symm (j, 0)) (1 : ℚ) ∈ integerVectors (ModCoord d m 256) := by
        intro c
        by_cases hcj : c = ev.symm (j, 0)
        · subst hcj; exact ⟨1, by simp⟩
        · exact ⟨0, by simp [hcj]⟩
      obtain ⟨z, hz⟩ := hnn (Pi.single (ev.symm (j, 0)) 1) hec (ev.symm (i, r))
      have hmv : (((3329 : ℤ) • Z) *ᵥ Pi.single (ev.symm (j, 0)) (1 : ℚ)) (ev.symm (i, r)) =
          ((3329 : ℤ) • Z) (ev.symm (i, r)) (ev.symm (j, 0)) := by
        rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
      rw [hmv] at hz
      have h1 : ((3329 : ℤ) • X) (ev.symm (i, r)) (ev.symm (j, 0)) = ((2 : ℤ) ^ e : ℚ) * (z : ℚ) := by
        rw [← hZX, smul_comm, Matrix.smul_apply, zsmul_eq_mul, hz]
        push_cast; rfl
      have h2 : ((3329 : ℤ) • X) (ev.symm (i, r)) (ev.symm (j, 0)) =
          (((3329 : ℤ) * (3329 : ℤ) *
            Negacyclic.coefficients (liftScaled2p15 (U.1.1 - 1) i j) r : ℤ) : ℚ) := by
        have hX_app : ((3329 : ℤ) • X) (ev.symm (i, r)) (ev.symm (j, 0)) =
            (3329 : ℚ) * ((3329 : ℚ) *
              negacyclicBlockMatrixHom d m (liftScaled2p15 (U.1.1 - 1))
                (ev.symm (i, r)) (ev.symm (j, 0))) := by
          dsimp only [X]
          rw [Matrix.smul_apply, Matrix.smul_apply, zsmul_eq_mul, zsmul_eq_mul]
          norm_cast
        have hblk : negacyclicBlockMatrixHom d m (liftScaled2p15 (U.1.1 - 1))
            (ev.symm (i, r)) (ev.symm (j, 0)) =
            Eight.regular (Negacyclic.basis ℤ 256) (liftScaled2p15 (U.1.1 - 1) i j) r 0 := by
          change negacyclicProdMatrixHom (d + m) (liftScaled2p15 (U.1.1 - 1))
            (ev (ev.symm (i, r))) (ev (ev.symm (j, 0))) = _
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
        have hcol0 : Eight.regular (Negacyclic.basis ℤ 256) (liftScaled2p15 (U.1.1 - 1) i j) r 0 =
            ((Negacyclic.coefficients (liftScaled2p15 (U.1.1 - 1) i j) r : ℤ) : ℚ) :=
          negacyclic_regular_col0 (liftScaled2p15 (U.1.1 - 1) i j) r
        rw [hX_app, hblk, hcol0]; push_cast; ring
      have hint : (3329 : ℤ) * (3329 : ℤ) *
          Negacyclic.coefficients (liftScaled2p15 (U.1.1 - 1) i j) r = ((2 ^ e : ℕ) : ℤ) * z := by
        have hq' : (((3329 : ℤ) * (3329 : ℤ) *
            Negacyclic.coefficients (liftScaled2p15 (U.1.1 - 1) i j) r : ℤ) : ℚ) =
            ((((2 ^ e : ℕ) : ℤ) * z : ℤ) : ℚ) := by
          rw [← h2, h1]; push_cast; rfl
        exact_mod_cast hq'
      have hcop1 : IsCoprime ((2 ^ e : ℕ) : ℤ) (3329 : ℤ) := by
        have hcop15 : IsCoprime ((2 ^ 15 : ℕ) : ℤ) (3329 : ℤ) := ⟨-2991, 29441, by norm_num⟩
        exact hcop15.of_isCoprime_of_dvd_left (by exact_mod_cast Nat.pow_dvd_pow 2 he15)
      have hcop : IsCoprime ((2 ^ e : ℕ) : ℤ) ((3329 : ℤ) * (3329 : ℤ)) := hcop1.mul_right hcop1
      exact hcop.dvd_of_dvd_mul_left ⟨z, hint⟩
    have hcoeff_div : ∀ (i j : Fin (d + m)) (r : Fin 256),
        ∃ c : ZMod (2 ^ 15), Negacyclic.coefficients ((U.1.1 - 1) i j) r = (2 : ZMod (2 ^ 15)) ^ e * c := by
      intro i j r
      obtain ⟨t, ht⟩ := hent_dvd i j r
      refine ⟨(3329 : ZMod (2 ^ 15)) * (t : ZMod (2 ^ 15)), ?_⟩
      have hval : Negacyclic.coefficients (liftScaled2p15 (U.1.1 - 1) i j) r =
          ((Negacyclic.coefficients (inv3329Mod2p15 • (U.1.1 - 1) i j) r).val : ℤ) :=
        liftScaled2p15_coeff (U.1.1 - 1) i j r
      have hcast := congr_arg (Int.cast (R := ZMod (2 ^ 15))) (hval.symm.trans ht)
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, map_smul, Pi.smul_apply, smul_eq_mul,
        Int.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
      have h3329 : (3329 : ZMod (2 ^ 15)) * inv3329Mod2p15 = 1 := by
        unfold inv3329Mod2p15; decide
      calc Negacyclic.coefficients ((U.1.1 - 1) i j) r
          = ((3329 : ZMod (2 ^ 15)) * inv3329Mod2p15) * Negacyclic.coefficients ((U.1.1 - 1) i j) r := by
              rw [h3329, one_mul]
        _ = (3329 : ZMod (2 ^ 15)) * (inv3329Mod2p15 * Negacyclic.coefficients ((U.1.1 - 1) i j) r) := by
              ring
        _ = (3329 : ZMod (2 ^ 15)) * ((2 : ZMod (2 ^ 15)) ^ e * (t : ZMod (2 ^ 15))) := by
              rw [hcast]; push_cast; rfl
        _ = (2 : ZMod (2 ^ 15)) ^ e * ((3329 : ZMod (2 ^ 15)) * (t : ZMod (2 ^ 15))) := by ring
    choose C hC using hcoeff_div
    let Y : MLKEMUnitaryRing (d + m) 256 15 := Matrix.of fun i j => Negacyclic.ofCoefficients (C i j)
    change IsCongrOne (e - 1 + 1) U.1.1
    rw [Nat.sub_add_cancel he1]
    refine ⟨Y, ?_⟩
    rw [two_pow_eq_smul_one e, Matrix.smul_mul, Matrix.one_mul]
    refine Matrix.ext fun i j => Negacyclic.ext fun r => ?_
    rw [hC i j r, Matrix.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    simp [Y]
  · intro hU
    change IsCongrOne (e - 1 + 1) U.1.1 at hU
    rw [Nat.sub_add_cancel he1] at hU
    obtain ⟨Y, hY⟩ := hU
    obtain ⟨H, hH⟩ := liftScaled2p15_pow_dvd he15 hY
    refine (hsetup.mem_sub hisIdeal).2 ?_
    refine ⟨(3329 : ℤ) • negacyclicBlockMatrixHom d m (liftScaled2p15 (U.1.1 - 1)), ?_, rfl⟩
    rw [hid_eq, hH, map_zsmul, smul_comm]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (smul_3329_negacyclicBlockMatrixHom_mem_ring A H)

/-- Specialization of `doublingSub_comap_mlkemUnitaryToGam` to the Kannan public-key query
`mlkemKannanGenQuery A t`. -/
theorem doublingSub_comap_mlkemKannan {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329) (k : ℕ) :
    (doublingSub (mlkemKannanGenQuery A t) k).comap
        (mlkemUnitaryToGam (by omega) hd (mlkemAugMatrix A t)) =
      unitaryDoublingSub15 (d + 1 + d) k :=
  doublingSub_comap_mlkemUnitaryToGam (by omega) hd (mlkemAugMatrix A t) k

/-! ### Formal Impossibility of `QL.Stab.IsSeries ℓ` (`ℓ ≤ 12`, including `ℓ = 4`) and Non-Centrality -/

/-- Every `QL.Stab.IsLayer A A' φ` has quotient of exponent dividing `2`: `∀ a ∈ A, a^2 ∈ A'`. -/
theorem isLayer_sq_mem {G : Type} [Group G] {μ : ℕ} {A A' : Subgroup G} {φ : F2.V μ → G}
    (hl : Stab.IsLayer A A' φ) {a : G} (ha : a ∈ A) : a ^ 2 ∈ A' := by
  obtain ⟨z, hz⟩ := hl.onto a ha
  have h0 : φ 0 ∈ A' := by
    have := hl.hom 0 0
    rw [add_zero] at this
    simpa [mul_assoc] using this
  have hzz : z + z = 0 := by
    ext i; change z i + z i = 0; generalize z i = b; fin_cases b <;> decide
  have hφsq : φ z * φ z ∈ A' := by
    have h1 := hl.hom z z
    rw [hzz] at h1
    have h2 := A'.mul_mem h0 h1
    simpa [mul_assoc] using h2
  -- Write `a = φ z * r` with `r = (φ z)⁻¹ * a ∈ A'`.
  let r := (φ z)⁻¹ * a
  have hr : r ∈ A' := hz
  have ha_eq : a = φ z * r := by simp [r]
  have hconj : φ z * r * (φ z)⁻¹ ∈ A' := hl.normal'.conj_mem r hr (φ z)
  have hprod : (φ z * φ z) * ((φ z)⁻¹ * r * φ z * r) = a ^ 2 := by
    rw [sq, ha_eq]; group
  have hconj2 : (φ z)⁻¹ * r * φ z ∈ A' := by
    simpa [inv_inv] using hl.normal'.conj_mem r hr (φ z)⁻¹
  rw [← hprod]
  exact A'.mul_mem hφsq (A'.mul_mem hconj2 hr)

/-- Every group `Γ` admitting a `QL.Stab.IsSeries ℓ μ S φ` satisfies `∀ g : Γ, g ^ (2 ^ ℓ) = 1`. -/
theorem isSeries_pow_two_pow_eq_one {Γ : Type} [Group Γ] {ℓ : ℕ} {μ : ℕ → ℕ}
    {S : ℕ → Subgroup Γ} {φ : ∀ j, F2.V (μ j) → Γ} (hS : Stab.IsSeries ℓ μ S φ) (g : Γ) :
    g ^ (2 ^ ℓ) = 1 := by
  have hmem : ∀ k ≤ ℓ, g ^ (2 ^ k) ∈ S k := by
    intro k
    induction k with
    | zero => intro _; rw [pow_zero, pow_one, hS.top]; trivial
    | succ k ih =>
      intro hk
      have hprev : g ^ (2 ^ k) ∈ S k := ih (by omega)
      have hsq := isLayer_sq_mem (hS.layer k (by omega)) hprev
      rwa [← pow_mul, ← pow_succ] at hsq
  have hbot : g ^ (2 ^ ℓ) ∈ S ℓ := hmem ℓ le_rfl
  rwa [hS.bot, Subgroup.mem_bot] at hbot

private lemma mlkemUnitary_exists_high_order_aux (u m : ℕ) [NeZero (2 * m)] (hu : 1 ≤ u) (hm : 1 ≤ m) :
    ∃ g ∈ unitarySeries (MLKEMUnitaryRing u (2 * m) 15) 1,
      g ^ 2 ∉ unitarySeries (MLKEMUnitaryRing u (2 * m) 15) 3 ∧
      ∀ ℓ ≤ 12, g ^ (2 ^ ℓ) ≠ 1 := by
  let A := MLKEMUnitaryRing u (2 * m) 15
  have h2z := two_pow_mlkemUnitaryRing_eq_zero u (2 * m) 15
  let c : SkewCoords u m :=
    (fun _ _ => 0, fun i r => if i.1 = 0 ∧ r.1 = 0 then 1 else 0)
  let X : A := skewHermMatrix (κ := 15) c
  let g : MLKEMUnitaryGroup u (2 * m) 15 := mlkemCayleyLayerMap u m 15 1 (by omega) c
  have hg_mem : g ∈ unitarySeries A 1 := mlkemCayleyLayerMap_mem u m 15 1 (by omega) c
  have hg_exp : ∃ R₀ : A, g.1.1 = 1 + (2 : A) ^ 2 * X + (2 : A) ^ 3 * R₀ :=
    cayleyRaw_expand 15 1 (by omega) h2z X
  have hpow_exp : ∀ k : ℕ, ∃ R : A, (g ^ (2 ^ k)).1.1 = 1 + (2 : A) ^ (k + 2) * X + (2 : A) ^ (k + 3) * R := by
    intro k
    obtain ⟨R₀, hR₀⟩ := hg_exp
    have hpow_val : (g ^ (2 ^ k)).1.1 = g.1.1 ^ (2 ^ k) := by
      change ((g ^ (2 ^ k) : MLKEMUnitaryGroup u (2 * m) 15).1 : A) = _
      simp
    rw [hpow_val, hR₀]
    exact ring_pow_two_pow_expand X R₀ k
  have hX001 : Negacyclic.coefficients (X ⟨0, hu⟩ ⟨0, hu⟩) ⟨1, by omega⟩ = (1 : ZMod (2 ^ 15)) := by
    simp only [X, skewHermMatrix, skewDiagPoly, c, liftBit, Matrix.of_apply, lt_irrefl, ↓reduceDIte,
      Negacyclic.coefficients_ofCoefficients, show (1 : ℕ) ≠ 0 by decide, show 1 ≤ m from hm,
      Nat.sub_self, and_self, ↓reduceIte]
    decide
  have hcoeff_pow : ∀ (r : ℕ) (M : A) (p q : Fin u) (t : Fin (2 * m)),
      Negacyclic.coefficients (((2 : A) ^ r * M) p q) t =
        (2 : ZMod (2 ^ 15)) ^ r * Negacyclic.coefficients (M p q) t := by
    intro r M p q t
    rw [two_pow_eq_smul_one r, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
      map_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨g, hg_mem, ?_, ?_⟩
  · intro hmem2
    obtain ⟨Y, hY⟩ := hmem2
    obtain ⟨R₁, hR₁⟩ := hpow_exp 1
    rw [pow_one] at hR₁
    change (g ^ 2).1.1 - 1 = (2 : A) ^ 4 * Y at hY
    have hdiff : (2 : A) ^ 3 * X = (2 : A) ^ 4 * (Y - R₁) := by
      have h1 : (g ^ 2).1.1 - 1 = (2 : A) ^ 3 * X + (2 : A) ^ 4 * R₁ := by
        rw [hR₁]; abel
      rw [h1] at hY
      rw [mul_sub]; exact eq_sub_of_add_eq hY
    have hcoef := congr_arg (fun M => Negacyclic.coefficients (M ⟨0, hu⟩ ⟨0, hu⟩) ⟨1, by omega⟩) hdiff
    rw [hcoeff_pow, hcoeff_pow, hX001, mul_one] at hcoef
    have h0 : (2 : ZMod (2 ^ 15)) ^ 3 * (1 - 2 * Negacyclic.coefficients ((Y - R₁) ⟨0, hu⟩ ⟨0, hu⟩) ⟨1, by omega⟩) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, hcoef, sub_self]
    have hev := zmod_two_pow_mul_eq_zero_even (by decide : 3 < 15) h0
    have hodd : ¬ (2 ∣ (1 - 2 * Negacyclic.coefficients ((Y - R₁) ⟨0, hu⟩ ⟨0, hu⟩) ⟨1, by omega⟩).val) := by
      intro hd
      obtain ⟨w, hw⟩ := exists_two_mul_of_dvd_val hd
      have hmod := congr_arg (modTwoHom (by decide : 1 ≤ 15)) hw
      simp only [map_sub, map_one, map_mul, map_ofNat] at hmod
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul, sub_zero, zero_mul] at hmod
      exact (by decide : (1 : ZMod 2) ≠ 0) hmod
    exact hodd hev
  · intro ℓ hℓ h1
    obtain ⟨R, hR⟩ := hpow_exp ℓ
    have hval1 : (g ^ (2 ^ ℓ)).1.1 = 1 := congr_arg (fun x : MLKEMUnitaryGroup u (2 * m) 15 => x.1.1) h1
    rw [hval1] at hR
    have h0 : (2 : A) ^ (ℓ + 2) * (X + 2 * R) = 0 := by
      rw [mul_add, ← mul_assoc, ← pow_succ]
      have := congr_arg (fun z => z - 1) hR.symm
      simpa [add_assoc] using this
    have hcoef := congr_arg (fun M => Negacyclic.coefficients (M ⟨0, hu⟩ ⟨0, hu⟩) ⟨1, by omega⟩) h0
    rw [hcoeff_pow, Matrix.zero_apply, map_zero, Pi.zero_apply] at hcoef
    have hev := zmod_two_pow_mul_eq_zero_even (by omega : ℓ + 2 < 15) hcoef
    obtain ⟨w, hw⟩ := exists_two_mul_of_dvd_val hev
    have hmod := congr_arg (modTwoHom (by decide : 1 ≤ 15)) hw
    rw [Matrix.add_apply, map_add, Pi.add_apply, hX001, map_add, map_one, map_mul, map_ofNat] at hmod
    have h2R : Negacyclic.coefficients ((2 * R) ⟨0, hu⟩ ⟨0, hu⟩) ⟨1, by omega⟩ =
        2 * Negacyclic.coefficients (R ⟨0, hu⟩ ⟨0, hu⟩) ⟨1, by omega⟩ := by
      have := hcoeff_pow 1 R ⟨0, hu⟩ ⟨0, hu⟩ ⟨1, by omega⟩
      simpa using this
    rw [h2R, map_mul, map_ofNat] at hmod
    have h20 : (2 : ZMod 2) = 0 := by decide
    rw [h20, zero_mul, add_zero, zero_mul] at hmod
    exact (by decide : (1 : ZMod 2) ≠ 0) hmod

/-- Explicit high-order witness in `unitaryDoublingSub15 u 1 = Γ^U(4)`:
for every `u ≥ 1`, there exists `g ∈ unitaryDoublingSub15 u 1` such that:
1. `g ^ 2 ∉ unitaryDoublingSub15 u 2` (so `D_1 / D_2` has exponent `4 > 2`), and
2. `g ^ (2 ^ ℓ) ≠ 1` for every `ℓ ≤ 12` (in particular `g ^ 16 ≠ 1`, order `≥ 2^13`)! -/
theorem mlkemUnitary_exists_high_order (u : ℕ) (hu : 1 ≤ u) :
    ∃ g ∈ unitaryDoublingSub15 u 1,
      g ^ 2 ∉ unitaryDoublingSub15 u 2 ∧
      ∀ ℓ ≤ 12, g ^ (2 ^ ℓ) ≠ 1 := by
  have : NeZero (2 * 128) := ⟨by norm_num⟩
  exact mlkemUnitary_exists_high_order_aux u 128 hu (by omega)

/-- **Formal Impossibility of `QL.Stab.IsSeries ℓ` for `ℓ ≤ 12` (in particular `ℓ = 4`) on
`MLKEMUnitaryGroup u 256 15`**:
No choice of `(μ, S, φ)` can satisfy `QL.Stab.IsSeries 4 μ S φ` on `MLKEMUnitaryGroup u 256 15`,
because `QL.Stab.IsSeries ℓ` requires elementary 2-abelian quotients (`F2.V (μ j)`), forcing
exponent `≤ 2^ℓ`, whereas `MLKEMUnitaryGroup u 256 15` has exponent `≥ 2^13`. -/
theorem not_exists_isSeries_le12_mlkemUnitary (u ℓ : ℕ) (hu : 1 ≤ u) (hℓ : ℓ ≤ 12) :
    ¬ ∃ (μ : ℕ → ℕ) (S : ℕ → Subgroup (MLKEMUnitaryGroup u 256 15))
        (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup u 256 15),
        Stab.IsSeries ℓ μ S φ := by
  rintro ⟨μ, S, φ, hS⟩
  obtain ⟨g, -, -, hpow⟩ := mlkemUnitary_exists_high_order u hu
  exact hpow ℓ hℓ (isSeries_pow_two_pow_eq_one hS g)

/-- In particular, level `1` of the 4-level doubling tower (`D₁ / D₂ = Γ^U(4) / Γ^U(16)`) does NOT
admit ANY `QL.Stab.IsLayer` over `F2.V μ`. -/
theorem not_exists_isLayer_unitaryDoubling1 (u : ℕ) (hu : 1 ≤ u) :
    ¬ ∃ (μ : ℕ) (φ : F2.V μ → MLKEMUnitaryGroup u 256 15),
        Stab.IsLayer (unitaryDoublingSub15 u 1) (unitaryDoublingSub15 u 2) φ := by
  rintro ⟨μ, φ, hl⟩
  obtain ⟨g, hg, hsq, -⟩ := mlkemUnitary_exists_high_order u hu
  exact hsq (isLayer_sq_mem hl hg)

private lemma not_central_unitaryDoubling1_aux (u m : ℕ) [NeZero (2 * m)] (hu : 2 ≤ u) :
    ¬ Stab.Central (unitarySeries (MLKEMUnitaryRing u (2 * m) 15) 1)
        (unitarySeries (MLKEMUnitaryRing u (2 * m) 15) 3) := by
  intro hcent
  let A := MLKEMUnitaryRing u (2 * m) 15
  have h2z := two_pow_mlkemUnitaryRing_eq_zero u (2 * m) 15
  let gMat : A := Matrix.diagonal fun i : Fin u => if i.1 = 1 then (-1 : Negacyclic (ZMod (2 ^ 15)) (2 * m)) else 1
  have hg_star : star gMat = gMat := by
    refine Matrix.ext fun i j => ?_
    change Negacyclic.conjugate (gMat j i) = gMat i j
    by_cases hij : i = j
    · subst hij
      simp only [gMat, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · simp only [gMat, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij), map_zero]
  have hg_sq : gMat * gMat = 1 := by
    refine Matrix.ext fun i j => ?_
    change (Matrix.diagonal (fun i : Fin u => if i.1 = 1 then (-1 : Negacyclic (ZMod (2 ^ 15)) (2 * m)) else 1) *
      Matrix.diagonal (fun i : Fin u => if i.1 = 1 then (-1 : Negacyclic (ZMod (2 ^ 15)) (2 * m)) else 1)) i j =
      (1 : Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2 ^ 15)) (2 * m))) i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      split_ifs <;> simp
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hg_unit : gMat ∈ unitary A := ⟨by rw [hg_star, hg_sq], by rw [hg_star, hg_sq]⟩
  have hg_congr : (⟨gMat, hg_unit⟩ : unitary A) ∈ unitaryCongrSub A 1 := by
    let D : A := Matrix.diagonal fun i : Fin u => if i.1 = 1 then (-1 : Negacyclic (ZMod (2 ^ 15)) (2 * m)) else 0
    refine ⟨D, ?_⟩
    change gMat - 1 = (2 : A) ^ 1 * D
    have h2D : (2 : A) ^ 1 * D = D + D := by rw [pow_one, two_mul]
    rw [h2D]
    refine Matrix.ext fun i j => ?_
    change (Matrix.diagonal (fun i : Fin u => if i.1 = 1 then (-1 : Negacyclic (ZMod (2 ^ 15)) (2 * m)) else 1) -
      (1 : Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2 ^ 15)) (2 * m)))) i j =
      (Matrix.diagonal (fun i : Fin u => if i.1 = 1 then (-1 : Negacyclic (ZMod (2 ^ 15)) (2 * m)) else 0) +
       Matrix.diagonal (fun i : Fin u => if i.1 = 1 then (-1 : Negacyclic (ZMod (2 ^ 15)) (2 * m)) else 0)) i j
    rw [Matrix.sub_apply, Matrix.add_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
      split_ifs <;> abel
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
      simp
  let g : MLKEMUnitaryGroup u (2 * m) 15 := ⟨⟨gMat, hg_unit⟩, hg_congr⟩
  let p01 : UpperPair u := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  let c : SkewCoords u m :=
    (fun p k => if p = p01 ∧ k = 0 then 1 else 0, fun _ _ => 0)
  let X : A := skewHermMatrix (κ := 15) c
  let a : MLKEMUnitaryGroup u (2 * m) 15 := mlkemCayleyLayerMap u m 15 1 (by omega) c
  have ha_mem : a ∈ unitarySeries A 1 := mlkemCayleyLayerMap_mem u m 15 1 (by omega) c
  have hcomm_mem : g * a * g⁻¹ * a⁻¹ ∈ unitarySeries A 3 := hcent g a ha_mem
  have ha_exp : ∃ R : A, a.1.1 = 1 + (2 : A) ^ 2 * X + (2 : A) ^ 3 * R :=
    cayleyRaw_expand 15 1 (by omega) h2z X
  obtain ⟨R, hR⟩ := ha_exp
  obtain ⟨Y, hY⟩ := hcomm_mem
  change (g * a * g⁻¹ * a⁻¹).1.1 - 1 = (2 : A) ^ 4 * Y at hY
  have hgag : gMat * a.1.1 - a.1.1 * gMat = (2 : A) ^ 4 * (Y * (a.1.1 * gMat)) := by
    have h1 : (g * a * g⁻¹ * a⁻¹).1.1 * (a.1.1 * gMat) = gMat * a.1.1 := by
      have hinv := congr_arg (fun x : MLKEMUnitaryGroup u (2 * m) 15 => x.1.1)
        (by group : (g * a * g⁻¹ * a⁻¹) * (a * g) = g * a)
      exact hinv
    have h2 := congr_arg (fun M => M * (a.1.1 * gMat)) hY
    rw [sub_mul, one_mul, h1, mul_assoc] at h2
    exact h2
  have hcoeff_pow : ∀ (r : ℕ) (M : A) (p q : Fin u) (t : Fin (2 * m)),
      Negacyclic.coefficients (((2 : A) ^ r * M) p q) t =
        (2 : ZMod (2 ^ 15)) ^ r * Negacyclic.coefficients (M p q) t := by
    intro r M p q t
    rw [two_pow_eq_smul_one r, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
      map_smul, Pi.smul_apply, smul_eq_mul]
  have h01 : (gMat * a.1.1 - a.1.1 * gMat) ⟨0, by omega⟩ ⟨1, by omega⟩ =
      2 * a.1.1 ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, one_mul, mul_neg, mul_one, sub_neg_eq_add, two_mul]
  have hX01 : Negacyclic.coefficients (X ⟨0, by omega⟩ ⟨1, by omega⟩) 0 = (1 : ZMod (2 ^ 15)) := by
    have hlt : (⟨0, by omega⟩ : Fin u) < ⟨1, by omega⟩ := by simp
    simp only [X, skewHermMatrix, Matrix.of_apply, hlt, ↓reduceDIte,
      Negacyclic.coefficients_ofCoefficients, c, p01, and_self, ↓reduceIte, liftBit]
    decide
  have hne01 : (⟨0, by omega⟩ : Fin u) ≠ ⟨1, by omega⟩ := fun h => by
    have := congr_arg Fin.val h; dsimp at this; omega
  have hcoef := congr_arg (fun M => Negacyclic.coefficients (M ⟨0, by omega⟩ ⟨1, by omega⟩) 0) hgag
  rw [h01] at hcoef
  conv_lhs at hcoef => rw [hR]
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.one_apply_ne hne01,
    zero_add, mul_add, map_add, Pi.add_apply] at hcoef
  have h2m : ∀ z : Negacyclic (ZMod (2 ^ 15)) (2 * m),
      Negacyclic.coefficients (2 * z) 0 = 2 * Negacyclic.coefficients z 0 := fun z => by
    rw [two_mul z, map_add, Pi.add_apply]
    exact (two_mul (Negacyclic.coefficients z 0)).symm
  rw [h2m, h2m, hcoeff_pow, hcoeff_pow, hcoeff_pow, hX01, mul_one] at hcoef
  have h0 : (2 : ZMod (2 ^ 15)) ^ 3 *
      (1 + 2 * (Negacyclic.coefficients (R ⟨0, by omega⟩ ⟨1, by omega⟩) 0 -
        Negacyclic.coefficients ((Y * (a.1.1 * gMat)) ⟨0, by omega⟩ ⟨1, by omega⟩) 0)) = 0 := by
    linear_combination hcoef
  have hev := zmod_two_pow_mul_eq_zero_even (by decide : 3 < 15) h0
  obtain ⟨w, hw⟩ := exists_two_mul_of_dvd_val hev
  have hmod := congr_arg (modTwoHom (by decide : 1 ≤ 15)) hw
  simp only [map_add, map_one, map_mul, map_ofNat] at hmod
  have h20 : (2 : ZMod 2) = 0 := by decide
  rw [h20, zero_mul, add_zero, zero_mul] at hmod
  exact (by decide : (1 : ZMod 2) ≠ 0) hmod

/-- **Formal Non-Centrality of the 4-Level Doubling Tower**:
For every `u ≥ 2`, `D₁ / D₂ = Γ^U(4) / Γ^U(16)` is NOT central in `MLKEMUnitaryGroup u 256 15`:
conjugating a `(0, 1)`-supported `a ∈ Γ^U(4)` by `g = diag(1, -1, 1, …, 1) ∈ Γ^U(2)` yields
`g * a * g⁻¹ * a⁻¹ ∉ Γ^U(16)`. Hence `QL.Stab.Case true 1 4` fails on the 4-level tower! -/
theorem not_central_unitaryDoubling1 (u : ℕ) (hu : 2 ≤ u) :
    ¬ Stab.Central (unitaryDoublingSub15 u 1) (unitaryDoublingSub15 u 2) := by
  have : NeZero (2 * 128) := ⟨by norm_num⟩
  exact not_central_unitaryDoubling1_aux u 128 hu

/-! ### Unconditional 4-Level `AbelianLayer` Tower on `MLKEMUnitaryGroup u 256 15` -/

/-- Generic construction of `AbelianLayer A A' N D φ` from a `D`-element generating family
`gens : Fin D → A` of an abelian subquotient `A / A'` of exponent dividing `N`. -/
theorem abelianLayer_of_abelian_gens {G : Type*} [Group G] {A A' : Subgroup G}
    [hNA : A.Normal] [hNA' : A'.Normal] (hle : A' ≤ A)
    (hcomm : ∀ g ∈ A, ∀ h ∈ A, g * h * g⁻¹ * h⁻¹ ∈ A')
    {N D : ℕ} [NeZero N] (hexp : ∀ g ∈ A, g ^ N ∈ A')
    (gens : Fin D → G) (hgens_mem : ∀ i, gens i ∈ A)
    (hgens_gen : ∀ a ∈ A, ∃ z : Fin D → ZMod N,
      a * ((List.ofFn fun i => gens i ^ (z i).val).prod)⁻¹ ∈ A') :
    AbelianLayer A A' N D (fun z => (List.ofFn fun i => gens i ^ (z i).val).prod) := by
  let φ : (Fin D → ZMod N) → G := fun z => (List.ofFn fun i => gens i ^ (z i).val).prod
  have hmem : ∀ z, φ z ∈ A := fun z => by
    refine Subgroup.list_prod_mem A fun x hx => ?_
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    exact A.pow_mem (hgens_mem i) _
  have : (A'.subgroupOf A).Normal := ⟨fun x hx g => hNA'.conj_mem x.1 hx g.1⟩
  let qmk : A →* A ⧸ (A'.subgroupOf A) := QuotientGroup.mk' (A'.subgroupOf A)
  have hqcomm : ∀ x y : A, qmk x * qmk y = qmk y * qmk x := by
    intro x y
    rw [← map_mul, ← map_mul, eq_comm, ← mul_inv_eq_one, ← map_inv, ← map_mul]
    change QuotientGroup.mk (y * x * (x * y)⁻¹) = (1 : A ⧸ A'.subgroupOf A)
    rw [QuotientGroup.eq_one_iff]
    have heq : (y * x * (x * y)⁻¹).1 = y.1 * x.1 * y.1⁻¹ * x.1⁻¹ := by
      simp [_root_.mul_inv_rev, mul_assoc]
    change (y * x * (x * y)⁻¹).1 ∈ A'
    rw [heq]
    exact hcomm y.1 y.2 x.1 x.2
  have hqpow : ∀ x : A, qmk x ^ N = 1 := by
    intro x
    rw [← map_pow]
    change QuotientGroup.mk (x ^ N) = (1 : A ⧸ A'.subgroupOf A)
    rw [QuotientGroup.eq_one_iff]
    exact hexp x.1 x.2
  have hqprod : ∀ z : Fin D → ZMod N,
      qmk ⟨φ z, hmem z⟩ = (List.ofFn fun i => qmk ⟨gens i, hgens_mem i⟩ ^ (z i).val).prod := by
    intro z
    have hsub : (⟨φ z, hmem z⟩ : A) = (List.ofFn fun i => (⟨gens i, hgens_mem i⟩ : A) ^ (z i).val).prod := by
      apply Subtype.ext
      change (List.ofFn fun i => gens i ^ (z i).val).prod =
        ((List.ofFn fun i => (⟨gens i, hgens_mem i⟩ : A) ^ (z i).val).prod : G)
      rw [Submonoid.coe_list_prod, List.map_ofFn]; rfl
    rw [hsub, map_list_prod, List.map_ofFn]
    simp only [Function.comp_def, map_pow]
  have hlist_mul : ∀ (k : ℕ) (f₁ f₂ : Fin k → A ⧸ A'.subgroupOf A),
      (∀ i j, f₁ i * f₂ j = f₂ j * f₁ i) →
      (List.ofFn fun i => f₁ i * f₂ i).prod = (List.ofFn f₁).prod * (List.ofFn f₂).prod := by
    intro k
    induction k with
    | zero => intro _ _ _; simp
    | succ k ih =>
      intro f₁ f₂ hc
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
        List.prod_cons, ih (fun i => f₁ i.succ) (fun i => f₂ i.succ) (fun i j => hc i.succ j.succ)]
      have hcomm_l : f₂ 0 * (List.ofFn fun i => f₁ i.succ).prod =
          (List.ofFn fun i => f₁ i.succ).prod * f₂ 0 := by
        have hcomm_list : ∀ (xs : List (A ⧸ A'.subgroupOf A)),
            (∀ x ∈ xs, f₂ 0 * x = x * f₂ 0) → f₂ 0 * xs.prod = xs.prod * f₂ 0 := by
          intro xs
          induction xs with
          | nil => intro _; simp
          | cons x xs ihx =>
            intro hxs
            rw [List.prod_cons, ← mul_assoc, hxs x List.mem_cons_self, mul_assoc,
              ihx (fun y hy => hxs y (List.mem_cons_of_mem _ hy)), ← mul_assoc]
        refine hcomm_list _ fun x hx => ?_
        rw [List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩; exact (hc j.succ 0).symm
      calc f₁ 0 * f₂ 0 * ((List.ofFn fun i => f₁ i.succ).prod * (List.ofFn fun i => f₂ i.succ).prod)
          = f₁ 0 * (f₂ 0 * (List.ofFn fun i => f₁ i.succ).prod) * (List.ofFn fun i => f₂ i.succ).prod := by
              simp only [mul_assoc]
        _ = f₁ 0 * ((List.ofFn fun i => f₁ i.succ).prod * f₂ 0) * (List.ofFn fun i => f₂ i.succ).prod := by
              rw [hcomm_l]
        _ = (f₁ 0 * (List.ofFn fun i => f₁ i.succ).prod) * (f₂ 0 * (List.ofFn fun i => f₂ i.succ).prod) := by
              simp only [mul_assoc]
  refine ⟨hNA, hNA', hle, hmem, ?_, hgens_gen⟩
  intro z z'
  have h1 : qmk (⟨φ (z + z'), hmem (z + z')⟩⁻¹ * (⟨φ z, hmem z⟩ * ⟨φ z', hmem z'⟩)) = 1 := by
    rw [map_mul, map_inv, map_mul, hqprod, hqprod, hqprod]
    have hpow_add : ∀ i : Fin D,
        qmk ⟨gens i, hgens_mem i⟩ ^ ((z i + z' i).val) =
        qmk ⟨gens i, hgens_mem i⟩ ^ (z i).val * qmk ⟨gens i, hgens_mem i⟩ ^ (z' i).val := by
      intro i
      rw [← pow_add, ZMod.val_add]
      have hdiv := Nat.mod_add_div ((z i).val + (z' i).val) N
      conv_rhs => rw [← hdiv, pow_add, pow_mul, hqpow, one_pow, mul_one]
    have hfn : (List.ofFn fun i => qmk ⟨gens i, hgens_mem i⟩ ^ ((z + z') i).val).prod =
        (List.ofFn fun i => qmk ⟨gens i, hgens_mem i⟩ ^ (z i).val).prod *
        (List.ofFn fun i => qmk ⟨gens i, hgens_mem i⟩ ^ (z' i).val).prod := by
      have hcongr : (fun i => qmk ⟨gens i, hgens_mem i⟩ ^ ((z + z') i).val) =
          (fun i => qmk ⟨gens i, hgens_mem i⟩ ^ (z i).val * qmk ⟨gens i, hgens_mem i⟩ ^ (z' i).val) :=
        funext fun i => hpow_add i
      rw [hcongr]
      refine hlist_mul D _ _ fun i j => ?_
      rw [← map_pow, ← map_pow, hqcomm]
    rw [hfn, inv_mul_cancel]
  change (⟨φ (z + z'), hmem (z + z')⟩⁻¹ * (⟨φ z, hmem z⟩ * ⟨φ z', hmem z'⟩) : A) ∈ A'.subgroupOf A
  exact (QuotientGroup.eq_one_iff _).1 h1

/-- Squaring maps `mlkemCayleyLayerMap u m κ j` to `mlkemCayleyLayerMap u m κ (j + 1)`
modulo `unitarySeries (j + 2)` for every middle layer `1 ≤ j` with `j + 3 < κ`. -/
private lemma mlkemCayleyLayerMap_sq_mod (u m κ j : ℕ) [NeZero (2 * m)] (hj : 1 ≤ j)
    (c : SkewCoords u m) :
    (mlkemCayleyLayerMap u m κ (j + 1) (by omega) c)⁻¹ *
      (mlkemCayleyLayerMap u m κ j hj c) ^ 2 ∈
      unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (j + 2) := by
  let A := MLKEMUnitaryRing u (2 * m) κ
  have h2z := two_pow_mlkemUnitaryRing_eq_zero u (2 * m) κ
  have h2comm : ∀ Z : A, Commute (2 : A) Z := fun Z => Commute.ofNat_left 2 Z
  let X : A := skewHermMatrix (κ := κ) c
  obtain ⟨W, hW⟩ := cayleyRaw_sq_sub κ j hj h2z X
  let u2 := mlkemCayleyLayerMap u m κ (j + 1) (by omega) c
  have hinv_l : u2⁻¹.1.1 * u2.1.1 = 1 :=
    congr_arg (fun x : MLKEMUnitaryGroup u (2 * m) κ => x.1.1) (inv_mul_cancel u2)
  refine ⟨u2⁻¹.1.1 * W, ?_⟩
  rw [sq]
  change u2⁻¹.1.1 * (cayleyRaw κ j X * cayleyRaw κ j X) - 1 = (2 : A) ^ (j + 2 + 1) * (u2⁻¹.1.1 * W)
  rw [← hinv_l, ← mul_sub]
  change u2⁻¹.1.1 * (cayleyRaw κ j X * cayleyRaw κ j X - cayleyRaw κ (j + 1) X) = _
  rw [hW, ← mul_assoc, ← ((h2comm u2⁻¹.1.1).pow_left (j + 3)).eq, mul_assoc]

/-- Squaring preserves congruence one level deeper: if `x⁻¹ * y ∈ unitarySeries (k + 1)` and
`x ∈ unitarySeries 0`, then `(x ^ 2)⁻¹ * (y ^ 2) ∈ unitarySeries (k + 2)`. -/
private lemma unitarySeries_sq_congr {u m κ k : ℕ} [NeZero (2 * m)]
    {x y : MLKEMUnitaryGroup u (2 * m) κ}
    (hxy : x⁻¹ * y ∈ unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (k + 1)) :
    (x ^ 2)⁻¹ * (y ^ 2) ∈ unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (k + 2) := by
  let A := MLKEMUnitaryRing u (2 * m) κ
  let r := x⁻¹ * y
  have hcomm : x⁻¹ * r * x * r⁻¹ ∈ unitarySeries A (k + 2) := by
    have hxy' : r.1 ∈ unitaryCongrSub A (k + 2) := hxy
    have h := unitaryCongrSub_comm x⁻¹.2 hxy'
    change (x⁻¹ * r * x * r⁻¹).1 ∈ unitaryCongrSub A (k + 2 + 1)
    simpa only [r, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using h
  have hr2 : r ^ 2 ∈ unitarySeries A (k + 2) := by
    obtain ⟨R, hR⟩ := hxy
    have hr_eq : r.1.1 = 1 + (2 : A) ^ (k + 2) * R := eq_add_of_sub_eq' hR
    have h2comm : Commute ((2 : A) ^ (k + 2)) R := (Commute.ofNat_left 2 R).pow_left (k + 2)
    have hpow : (2 : A) ^ (k + 2) * (2 : A) ^ (k + 2) = (2 : A) ^ (k + 3) * (2 : A) ^ (k + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    refine ⟨R + (2 : A) ^ (k + 1) * (R * R), ?_⟩
    rw [sq]
    change r.1.1 * r.1.1 - 1 = (2 : A) ^ (k + 2 + 1) * _
    rw [hr_eq]
    have hlin : (2 : A) ^ (k + 2) * R + (2 : A) ^ (k + 2) * R = (2 : A) ^ (k + 3) * R :=
      ring_two_pow_add_self (k + 2) R
    have hq : (2 : A) ^ (k + 2) * R * ((2 : A) ^ (k + 2) * R) =
        (2 : A) ^ (k + 3) * ((2 : A) ^ (k + 1) * (R * R)) := by
      rw [mul_assoc, ← mul_assoc R, ← h2comm.eq, ← mul_assoc ((2 : A) ^ (k + 2)),
        ← mul_assoc ((2 : A) ^ (k + 2)), hpow]; simp only [mul_assoc]
    calc (1 + (2 : A) ^ (k + 2) * R) * (1 + (2 : A) ^ (k + 2) * R) - 1
        = ((2 : A) ^ (k + 2) * R + (2 : A) ^ (k + 2) * R) +
            (2 : A) ^ (k + 2) * R * ((2 : A) ^ (k + 2) * R) := ring_sq_one_add _
      _ = (2 : A) ^ (k + 3) * (R + (2 : A) ^ (k + 1) * (R * R)) := by rw [hlin, hq, mul_add]
  have heq : (x ^ 2)⁻¹ * (y ^ 2) = (x⁻¹ * r * x * r⁻¹) * r ^ 2 := by
    simp only [r, sq, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
  rw [heq]
  exact (unitarySeries A (k + 2)).mul_mem hcomm hr2

/-- Iterated squaring maps `mlkemCayleyLayerMap u m κ a` to `mlkemCayleyLayerMap u m κ (a + t)`
modulo `unitarySeries (a + t + 1)` whenever `1 ≤ a`. -/
private lemma mlkemCayleyLayerMap_pow_two_pow_mod (u m κ a t : ℕ) [NeZero (2 * m)] (ha : 1 ≤ a)
    (c : SkewCoords u m) :
    (mlkemCayleyLayerMap u m κ (a + t) (by omega) c)⁻¹ *
      (mlkemCayleyLayerMap u m κ a ha c) ^ (2 ^ t) ∈
      unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (a + t + 1) := by
  induction t with
  | zero =>
    simp only [Nat.add_zero, pow_zero, pow_one, inv_mul_cancel]
    exact (unitarySeries _ _).one_mem
  | succ t ih =>
    have hsq1 : ((mlkemCayleyLayerMap u m κ (a + t) (by omega) c) ^ 2)⁻¹ *
        ((mlkemCayleyLayerMap u m κ a ha c) ^ (2 ^ t)) ^ 2 ∈
        unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (a + t + 2) :=
      unitarySeries_sq_congr ih
    have hsq2 : (mlkemCayleyLayerMap u m κ (a + t + 1) (by omega) c)⁻¹ *
        (mlkemCayleyLayerMap u m κ (a + t) (by omega) c) ^ 2 ∈
        unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (a + t + 2) :=
      mlkemCayleyLayerMap_sq_mod u m κ (a + t) (by omega) c
    have hmul := (unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (a + t + 2)).mul_mem hsq2 hsq1
    have hpow : ((mlkemCayleyLayerMap u m κ a ha c) ^ (2 ^ t)) ^ 2 =
        (mlkemCayleyLayerMap u m κ a ha c) ^ (2 ^ (t + 1)) :=
      group_pow_two_pow_succ _ t
    rw [hpow] at hmul
    have hcancel :
        ((mlkemCayleyLayerMap u m κ (a + t + 1) (by omega) c)⁻¹ *
          (mlkemCayleyLayerMap u m κ (a + t) (by omega) c) ^ 2) *
        (((mlkemCayleyLayerMap u m κ (a + t) (by omega) c) ^ 2)⁻¹ *
          (mlkemCayleyLayerMap u m κ a ha c) ^ (2 ^ (t + 1))) =
        (mlkemCayleyLayerMap u m κ (a + t + 1) (by omega) c)⁻¹ *
          (mlkemCayleyLayerMap u m κ a ha c) ^ (2 ^ (t + 1)) := by group
    rw [hcancel] at hmul
    simpa only [Nat.add_assoc] using hmul

/-- Any `Stab.IsLayer A A' φ` over `F2.V D` expands `φ b` modulo `A'` as the product of single-bit
generators `φ (Pi.single i 1) ^ (b i).val`. -/
private lemma isLayer_expand_single {G : Type} [Group G] {A A' : Subgroup G} {D : ℕ}
    {φ : F2.V D → G} (hl : Stab.IsLayer A A' φ) (b : F2.V D) :
    (φ b)⁻¹ * (List.ofFn fun i : Fin D => φ (Pi.single i 1) ^ (b i).val).prod ∈ A' := by
  have : (A'.subgroupOf A).Normal := ⟨fun x hx g => hl.normal'.conj_mem x.1 hx g.1⟩
  let qmk : A →* A ⧸ (A'.subgroupOf A) := QuotientGroup.mk' (A'.subgroupOf A)
  have hqadd : ∀ x y : F2.V D,
      qmk ⟨φ (x + y), hl.mem _⟩ = qmk ⟨φ x, hl.mem _⟩ * qmk ⟨φ y, hl.mem _⟩ := by
    intro x y
    rw [← map_mul, ← inv_mul_eq_one, ← map_inv, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).2 (hl.hom x y)
  have hq0 : qmk ⟨φ 0, hl.mem 0⟩ = 1 := by
    have h := hqadd 0 0
    rw [add_zero] at h
    have h2 : qmk ⟨φ 0, hl.mem 0⟩ * qmk ⟨φ 0, hl.mem 0⟩ = qmk ⟨φ 0, hl.mem 0⟩ * 1 := by
      simpa [mul_one] using h.symm
    exact mul_left_cancel h2
  have hqbit : ∀ (i : Fin D) (bit : ZMod 2),
      qmk ⟨φ (Pi.single i bit), hl.mem _⟩ = qmk ⟨φ (Pi.single i 1), hl.mem _⟩ ^ bit.val := by
    intro i bit
    have hcases : bit = 0 ∨ bit = 1 := by
      fin_cases bit
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with rfl | rfl
    · simp only [Pi.single_zero, ZMod.val_zero, pow_zero, hq0]
    · simp only [ZMod.val_one, pow_one]
  -- Prove by induction on `k ≤ D` that prefix sum equals prefix product in the quotient
  have hprefix : ∀ (k : ℕ) (hk : k ≤ D),
      qmk ⟨φ (fun j : Fin D => if j.1 < k then b j else 0), hl.mem _⟩ =
      (List.ofFn fun i : Fin k => qmk ⟨φ (Pi.single ⟨i.1, by omega⟩ 1), hl.mem _⟩ ^ (b ⟨i.1, by omega⟩).val).prod := by
    intro k
    induction k with
    | zero =>
      intro _
      have hfn : (fun j : Fin D => if j.1 < 0 then b j else 0) = 0 := funext fun j => by simp
      simp only [hfn, List.ofFn_zero, List.prod_nil]
      exact hq0
    | succ k ih =>
      intro hk
      rw [List.ofFn_succ', List.prod_concat]
      have hsplit : (fun j : Fin D => if j.1 < k + 1 then b j else 0) =
          (fun j : Fin D => if j.1 < k then b j else 0) + Pi.single ⟨k, by omega⟩ (b ⟨k, by omega⟩) := by
        funext j
        simp only [Pi.add_apply]
        by_cases hlt : j.1 < k
        · have hne : j ≠ ⟨k, by omega⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
          simp [hlt, show j.1 < k + 1 by omega, Pi.single_eq_of_ne hne]
        · by_cases heq : j.1 = k
          · have hjeq : j = ⟨k, by omega⟩ := Fin.ext heq
            rw [hjeq]
            simp
          · have hne : j ≠ ⟨k, by omega⟩ := fun h => heq (congr_arg Fin.val h)
            simp [hlt, show ¬(j.1 < k + 1) by omega, Pi.single_eq_of_ne hne]
      rw [hsplit, hqadd, ih (by omega), hqbit ⟨k, by omega⟩ (b ⟨k, by omega⟩)]
      rfl
  have hfull := hprefix D le_rfl
  have hfun_eq : (fun j : Fin D => if j.1 < D then b j else 0) = b :=
    funext fun j => by simp [j.2]
  rw [hfun_eq] at hfull
  have hprod_mem : (List.ofFn fun i : Fin D => φ (Pi.single i 1) ^ (b i).val).prod ∈ A := by
    refine Subgroup.list_prod_mem A fun x hx => ?_
    rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
    exact A.pow_mem (hl.mem _) _
  have hqprod : qmk ⟨(List.ofFn fun i : Fin D => φ (Pi.single i 1) ^ (b i).val).prod, hprod_mem⟩ =
      (List.ofFn fun i : Fin D => qmk ⟨φ (Pi.single i 1), hl.mem _⟩ ^ (b i).val).prod := by
    have hsub : (⟨(List.ofFn fun i : Fin D => φ (Pi.single i 1) ^ (b i).val).prod, hprod_mem⟩ : A) =
        (List.ofFn fun i : Fin D => (⟨φ (Pi.single i 1), hl.mem _⟩ : A) ^ (b i).val).prod := by
      apply Subtype.ext
      change (List.ofFn fun i : Fin D => φ (Pi.single i 1) ^ (b i).val).prod =
        ((List.ofFn fun i : Fin D => (⟨φ (Pi.single i 1), hl.mem _⟩ : A) ^ (b i).val).prod : G)
      rw [Submonoid.coe_list_prod, List.map_ofFn]; rfl
    rw [hsub, map_list_prod, List.map_ofFn]
    simp only [Function.comp_def, map_pow]
  have h1 : qmk (⟨φ b, hl.mem b⟩⁻¹ * ⟨(List.ofFn fun i : Fin D => φ (Pi.single i 1) ^ (b i).val).prod, hprod_mem⟩) = 1 := by
    rw [map_mul, map_inv, hfull, hqprod, inv_mul_cancel]
  change (⟨φ b, hl.mem b⟩⁻¹ * ⟨(List.ofFn fun i : Fin D => φ (Pi.single i 1) ^ (b i).val).prod, hprod_mem⟩ : A) ∈ A'.subgroupOf A
  exact (QuotientGroup.eq_one_iff _).1 h1

/-- Abstract group-theoretic peeling step over any abelian subquotient `Sa / Sb`:
combines an existing product `∏ gens i ^ (n i)` with a next-level expansion `∏ mid i ^ (b i)`
where `mid i ≡ gens i ^ (2^t) (mod Sb)`. -/
private lemma group_peel_step {G : Type} [Group G] {Sa Sb : Subgroup G} [hNb : Sb.Normal]
    (hcomm : ∀ x ∈ Sa, ∀ y ∈ Sa, x * y * x⁻¹ * y⁻¹ ∈ Sb)
    {D : ℕ} {gens : Fin D → G} (hgens : ∀ i, gens i ∈ Sa)
    {mid : Fin D → G} (hmid : ∀ i, mid i ∈ Sa)
    {t : ℕ} (hpow : ∀ i, (mid i)⁻¹ * gens i ^ (2 ^ t) ∈ Sb)
    {g : G} (hg : g ∈ Sa) {n : Fin D → ℕ}
    {m_b : G} (hmb_mem : m_b ∈ Sa)
    (hb_rem : m_b⁻¹ * (g * ((List.ofFn fun i => gens i ^ n i).prod)⁻¹) ∈ Sb)
    {b : Fin D → ℕ}
    (hb_exp : m_b⁻¹ * (List.ofFn fun i => mid i ^ b i).prod ∈ Sb) :
    g * ((List.ofFn fun i => gens i ^ (n i + 2 ^ t * b i)).prod)⁻¹ ∈ Sb := by
  have : (Sb.subgroupOf Sa).Normal := ⟨fun x hx y => hNb.conj_mem x.1 hx y.1⟩
  let qmk : Sa →* Sa ⧸ (Sb.subgroupOf Sa) := QuotientGroup.mk' (Sb.subgroupOf Sa)
  have hqcomm : ∀ x y : Sa, qmk x * qmk y = qmk y * qmk x := by
    intro x y
    rw [← map_mul, ← map_mul, eq_comm, ← mul_inv_eq_one, ← map_inv, ← map_mul]
    change QuotientGroup.mk (y * x * (x * y)⁻¹) = (1 : Sa ⧸ Sb.subgroupOf Sa)
    rw [QuotientGroup.eq_one_iff]
    have heq : (y * x * (x * y)⁻¹).1 = y.1 * x.1 * y.1⁻¹ * x.1⁻¹ := by
      simp [_root_.mul_inv_rev, mul_assoc]
    change (y * x * (x * y)⁻¹).1 ∈ Sb
    rw [heq]
    exact hcomm y.1 y.2 x.1 x.2
  have hlist_mul : ∀ (k : ℕ) (f₁ f₂ : Fin k → Sa ⧸ Sb.subgroupOf Sa),
      (∀ i j, f₁ i * f₂ j = f₂ j * f₁ i) →
      (List.ofFn fun i => f₁ i * f₂ i).prod = (List.ofFn f₁).prod * (List.ofFn f₂).prod := by
    intro k
    induction k with
    | zero => intro _ _ _; simp
    | succ k ihk =>
      intro f₁ f₂ hc
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
        List.prod_cons, ihk (fun i => f₁ i.succ) (fun i => f₂ i.succ) (fun i j => hc i.succ j.succ)]
      have hcomm_l : f₂ 0 * (List.ofFn fun i => f₁ i.succ).prod =
          (List.ofFn fun i => f₁ i.succ).prod * f₂ 0 := by
        have hcomm_list : ∀ (xs : List (Sa ⧸ Sb.subgroupOf Sa)),
            (∀ x ∈ xs, f₂ 0 * x = x * f₂ 0) → f₂ 0 * xs.prod = xs.prod * f₂ 0 := by
          intro xs
          induction xs with
          | nil => intro _; simp
          | cons x xs ihx =>
            intro hxs
            rw [List.prod_cons, ← mul_assoc, hxs x List.mem_cons_self, mul_assoc,
              ihx (fun y hy => hxs y (List.mem_cons_of_mem _ hy)), ← mul_assoc]
        refine hcomm_list _ fun x hx => ?_
        rw [List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩; exact (hc j.succ 0).symm
      calc f₁ 0 * f₂ 0 * ((List.ofFn fun i => f₁ i.succ).prod * (List.ofFn fun i => f₂ i.succ).prod)
          = f₁ 0 * (f₂ 0 * (List.ofFn fun i => f₁ i.succ).prod) * (List.ofFn fun i => f₂ i.succ).prod := by
              simp only [mul_assoc]
        _ = f₁ 0 * ((List.ofFn fun i => f₁ i.succ).prod * f₂ 0) * (List.ofFn fun i => f₂ i.succ).prod := by
              rw [hcomm_l]
        _ = (f₁ 0 * (List.ofFn fun i => f₁ i.succ).prod) * (f₂ 0 * (List.ofFn fun i => f₂ i.succ).prod) := by
              simp only [mul_assoc]
  have hqprod : ∀ (f : Fin D → ℕ)
      {hP : (List.ofFn fun i => gens i ^ f i).prod ∈ Sa},
      qmk ⟨(List.ofFn fun i => gens i ^ f i).prod, hP⟩ =
        (List.ofFn fun i => qmk ⟨gens i, hgens i⟩ ^ f i).prod := by
    intro f hP
    have hsub : (⟨(List.ofFn fun i => gens i ^ f i).prod, hP⟩ : Sa) =
        (List.ofFn fun i => (⟨gens i, hgens i⟩ : Sa) ^ f i).prod := by
      apply Subtype.ext
      symm
      change Sa.subtype (List.ofFn fun i => (⟨gens i, hgens i⟩ : Sa) ^ f i).prod = _
      rw [map_list_prod, List.map_ofFn]
      simp only [Function.comp_def, map_pow]; rfl
    rw [hsub, map_list_prod, List.map_ofFn]
    simp only [Function.comp_def, map_pow]
  have hpow_q : ∀ i : Fin D, qmk ⟨mid i, hmid i⟩ = qmk ⟨gens i, hgens i⟩ ^ (2 ^ t) := by
    intro i
    rw [← map_pow, ← inv_mul_eq_one, ← map_inv, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).2 (hpow i)
  have hP1_mem : (List.ofFn fun i => gens i ^ n i).prod ∈ Sa :=
    Subgroup.list_prod_mem Sa fun x hx => by
      rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact Sa.pow_mem (hgens i) _
  have hP2_mem : (List.ofFn fun i => gens i ^ (2 ^ t * b i)).prod ∈ Sa :=
    Subgroup.list_prod_mem Sa fun x hx => by
      rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact Sa.pow_mem (hgens i) _
  have hP'_mem : (List.ofFn fun i => gens i ^ (n i + 2 ^ t * b i)).prod ∈ Sa :=
    Subgroup.list_prod_mem Sa fun x hx => by
      rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact Sa.pow_mem (hgens i) _
  have hPb_mem : (List.ofFn fun i => mid i ^ b i).prod ∈ Sa :=
    Subgroup.list_prod_mem Sa fun x hx => by
      rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact Sa.pow_mem (hmid i) _
  have hrem_mem : g * (List.ofFn fun i => gens i ^ n i).prod⁻¹ ∈ Sa :=
    Sa.mul_mem hg (Sa.inv_mem hP1_mem)
  have hq_rem : qmk ⟨g * (List.ofFn fun i => gens i ^ n i).prod⁻¹, hrem_mem⟩ =
      qmk ⟨g, hg⟩ * (qmk ⟨_, hP1_mem⟩)⁻¹ := by
    rw [← map_inv, ← map_mul]; rfl
  have hq_rem_eq : qmk ⟨g * (List.ofFn fun i => gens i ^ n i).prod⁻¹, hrem_mem⟩ =
      qmk ⟨m_b, hmb_mem⟩ := by
    rw [eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).2 hb_rem
  have hq_b_eq : qmk ⟨m_b, hmb_mem⟩ = qmk ⟨_, hPb_mem⟩ := by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).2 hb_exp
  have hq_Pb_eq : qmk ⟨_, hPb_mem⟩ = qmk ⟨_, hP2_mem⟩ := by
    have hsub : (⟨_, hPb_mem⟩ : Sa) = (List.ofFn fun i => (⟨mid i, hmid i⟩ : Sa) ^ b i).prod := by
      apply Subtype.ext
      symm
      change Sa.subtype (List.ofFn fun i => (⟨mid i, hmid i⟩ : Sa) ^ b i).prod = _
      rw [map_list_prod, List.map_ofFn]
      simp only [Function.comp_def, map_pow]; rfl
    rw [hsub, map_list_prod, List.map_ofFn, hqprod]
    apply congr_arg List.prod; apply congr_arg List.ofFn; funext i
    simp only [Function.comp_def, map_pow, hpow_q i, ← pow_mul]
  have hq_P' : qmk ⟨_, hP'_mem⟩ = qmk ⟨_, hP1_mem⟩ * qmk ⟨_, hP2_mem⟩ := by
    rw [hqprod (fun i => n i + 2 ^ t * b i), hqprod n, hqprod (fun i => 2 ^ t * b i)]
    have hfn : (fun i => qmk ⟨gens i, hgens i⟩ ^ (n i + 2 ^ t * b i)) =
        (fun i => qmk ⟨gens i, hgens i⟩ ^ n i * qmk ⟨gens i, hgens i⟩ ^ (2 ^ t * b i)) :=
      funext fun i => pow_add _ (n i) (2 ^ t * b i)
    rw [hfn]
    refine hlist_mul _ _ _ fun i j => ?_
    rw [← map_pow, ← map_pow, hqcomm]
  have hfinal : qmk (⟨g, hg⟩ * ⟨_, hP'_mem⟩⁻¹) = 1 := by
    rw [map_mul, map_inv, hq_P', _root_.mul_inv_rev, ← hq_Pb_eq, ← hq_b_eq, ← hq_rem_eq, hq_rem]
    have hc : qmk ⟨_, hP1_mem⟩ * (qmk ⟨g, hg⟩ * (qmk ⟨_, hP1_mem⟩)⁻¹) = qmk ⟨g, hg⟩ := by
      rw [← mul_assoc, hqcomm ⟨_, hP1_mem⟩ ⟨g, hg⟩, mul_assoc, mul_inv_cancel, mul_one]
    calc qmk ⟨g, hg⟩ * ((qmk ⟨g, hg⟩ * (qmk ⟨_, hP1_mem⟩)⁻¹)⁻¹ * (qmk ⟨_, hP1_mem⟩)⁻¹)
        = qmk ⟨g, hg⟩ * (qmk ⟨_, hP1_mem⟩ * (qmk ⟨g, hg⟩ * (qmk ⟨_, hP1_mem⟩)⁻¹))⁻¹ := by
            rw [_root_.mul_inv_rev (qmk ⟨_, hP1_mem⟩)]
      _ = qmk ⟨g, hg⟩ * (qmk ⟨g, hg⟩)⁻¹ := by rw [hc]
      _ = 1 := mul_inv_cancel _
  change (⟨g, hg⟩ * ⟨_, hP'_mem⟩⁻¹ : Sa) ∈ Sb.subgroupOf Sa
  exact (QuotientGroup.eq_one_iff _).1 hfinal

/-- Multi-level peeling in the middle Cayley layers of `MLKEMUnitaryGroup u (2 * m) κ`:
for `1 ≤ a`, `a + t + 2 ≤ κ`, and `t ≤ a + 1`, every `g ∈ unitarySeries a` is congruent modulo
`unitarySeries (a + t)` to a product `∏ i, (midLayerMap a (Pi.single i 1)) ^ (n i)` with
`∀ i, n i < 2 ^ t`. -/
private lemma unitarySeries_mid_peel (u m κ a t : ℕ) [NeZero (2 * m)]
    (ha : 1 ≤ a) (hat : a + t + 2 ≤ κ) (hta : t ≤ a + 1) :
    ∀ g ∈ unitarySeries (MLKEMUnitaryRing u (2 * m) κ) a,
      ∃ n : Fin (u * u * m) → ℕ, (∀ i, n i < 2 ^ t) ∧
        g * ((List.ofFn fun i : Fin (u * u * m) =>
          mlkemUnitaryMidLayerMap u m κ a ha (Pi.single i 1) ^ n i).prod)⁻¹ ∈
          unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (a + t) := by
  let A := MLKEMUnitaryRing u (2 * m) κ
  let gens : Fin (u * u * m) → MLKEMUnitaryGroup u (2 * m) κ :=
    fun i => mlkemUnitaryMidLayerMap u m κ a ha (Pi.single i 1)
  have hgens_mem : ∀ i, gens i ∈ unitarySeries A a :=
    fun i => mlkemCayleyLayerMap_mem u m κ a ha _
  induction t with
  | zero =>
    intro g hg
    refine ⟨fun _ => 0, fun _ => by simp, ?_⟩
    have hprod1 : (List.ofFn fun i : Fin (u * u * m) => gens i ^ 0).prod = 1 := by simp
    simpa [gens, hprod1] using hg
  | succ t ih =>
    intro g hg
    obtain ⟨n, hn_lt, hg_rem⟩ := ih (by omega) (by omega) g hg
    have hl := mlkemUnitaryMidLayer_isLayer u m κ (a + t) (by omega) (by omega)
    obtain ⟨b, hb⟩ := hl.onto (g * ((List.ofFn fun i => gens i ^ n i).prod)⁻¹) hg_rem
    have hbit_exp := isLayer_expand_single hl b
    have : (unitarySeries A (a + t + 1)).Normal :=
      ⟨fun x hx y => (unitaryCongrSub_normal (A := A) (a + t + 2)).conj_mem x.1 hx y.1⟩
    refine ⟨fun i => n i + 2 ^ t * (b i).val, fun i => ?_, ?_⟩
    · dsimp only
      have hbi : (b i).val < 2 := ZMod.val_lt (b i)
      have hni := hn_lt i
      have hmul : 2 ^ t * (b i).val ≤ 2 ^ t := by
        rcases (show (b i).val = 0 ∨ (b i).val = 1 by omega) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [pow_succ]; omega
    · exact group_peel_step
        (Sa := unitarySeries A a) (Sb := unitarySeries A (a + t + 1))
        (fun x hx y hy => unitaryCongrSub_antitone (by omega : a + t + 1 + 1 ≤ (a + 1) + (a + 1))
          (unitaryCongrSub_comm_general hx hy))
        hgens_mem
        (fun i => unitaryCongrSub_antitone (by omega) (hl.mem (Pi.single i 1)))
        (fun i => mlkemCayleyLayerMap_pow_two_pow_mod u m κ a t ha (skewCoordsLinearEquiv u m (Pi.single i 1)))
        hg (unitaryCongrSub_antitone (by omega) (hl.mem b)) hb hbit_exp

/-- Padding an `AbelianLayer A A' N D₁ φ` to any larger uniform width `D₂ ≥ D₁`. -/
theorem AbelianLayer.pad {G : Type*} [Group G] {A A' : Subgroup G} {N D₁ D₂ : ℕ}
    {φ : (Fin D₁ → ZMod N) → G} (h : AbelianLayer A A' N D₁ φ) (hle : D₁ ≤ D₂) :
    AbelianLayer A A' N D₂ (fun z => φ (fun i => z ⟨i.1, by omega⟩)) where
  normal := h.normal
  normal' := h.normal'
  le := h.le
  mem z := h.mem _
  hom z z' := h.hom _ _
  onto a ha := by
    obtain ⟨z, hz⟩ := h.onto a ha
    refine ⟨fun i => if hi : i.1 < D₁ then z ⟨i.1, hi⟩ else 0, ?_⟩
    have hfun : (fun i : Fin D₁ => if hi : i.1 < D₁ then z ⟨i.1, hi⟩ else 0) = z :=
      funext fun i => by simp [i.2]
    simpa only [hfun] using hz

private lemma unitarySeries_pow_two_pow_mem {A : Type} [Ring A] [StarRing A] (k t : ℕ)
    {g : UnitaryCongrGroup A} (hg : g ∈ unitarySeries A k) :
    g ^ (2 ^ t) ∈ unitarySeries A (k + t) := by
  have hsq_step : ∀ (r : ℕ) (x : UnitaryCongrGroup A),
      1 ≤ r → IsCongrOne r x.1.1 → IsCongrOne (r + 1) (x ^ 2).1.1 := by
    intro r x hr ⟨X, hX⟩
    have hx : x.1.1 = 1 + (2 : A) ^ r * X := eq_add_of_sub_eq' hX
    have h2comm : Commute ((2 : A) ^ r) X := (Commute.ofNat_left 2 X).pow_left r
    have hpow : (2 : A) ^ r * (2 : A) ^ r = (2 : A) ^ (r + 1) * (2 : A) ^ (r - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    refine ⟨X + (2 : A) ^ (r - 1) * (X * X), ?_⟩
    rw [sq]
    change x.1.1 * x.1.1 - 1 = _
    rw [hx]
    have hquad : (2 : A) ^ r * X * ((2 : A) ^ r * X) = (2 : A) ^ (r + 1) * ((2 : A) ^ (r - 1) * (X * X)) := by
      rw [mul_assoc, ← mul_assoc X, ← h2comm.eq, ← mul_assoc ((2 : A) ^ r), ← mul_assoc ((2 : A) ^ r),
        hpow]; simp only [mul_assoc]
    have hlin := ring_two_pow_add_self r X
    calc (1 + (2 : A) ^ r * X) * (1 + (2 : A) ^ r * X) - 1
        = ((2 : A) ^ r * X + (2 : A) ^ r * X) + (2 : A) ^ r * X * ((2 : A) ^ r * X) :=
            ring_sq_one_add _
      _ = (2 : A) ^ (r + 1) * X + (2 : A) ^ (r + 1) * ((2 : A) ^ (r - 1) * (X * X)) := by
          rw [hlin, hquad]
      _ = (2 : A) ^ (r + 1) * (X + (2 : A) ^ (r - 1) * (X * X)) := (mul_add _ _ _).symm
  induction t with
  | zero => simpa using hg
  | succ t ih =>
    have hih : IsCongrOne (k + t + 1) (g ^ (2 ^ t)).1.1 := ih
    have h2 := hsq_step (k + t + 1) (g ^ (2 ^ t)) (by omega) hih
    rw [group_pow_two_pow_succ g t] at h2
    have heq : k + t + 1 + 1 = k + (t + 1) + 1 := by omega
    change IsCongrOne (k + (t + 1) + 1) (g ^ 2 ^ (t + 1)).1.1
    rwa [← heq]

private lemma group_mul_comm_of_comm_eq_one {G : Type*} [Group G] {a b : G}
    (h : a * b * a⁻¹ * b⁻¹ = 1) : a * b = b * a := by
  calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = 1 * (b * a) := by rw [h]
    _ = b * a := one_mul _

set_option maxHeartbeats 800000 in
private lemma mlkemUnitary_doubling4_abelianLayers_aux (u m : ℕ) [NeZero (2 * m)]
    (hu : 1 ≤ u) (hm : 1 ≤ m) :
    let A := MLKEMUnitaryRing u (2 * m) 15
    let D_U := u * u * m + (u * u * m + u)
    ∃ (φ₀ : (Fin D_U → ZMod 2) → MLKEMUnitaryGroup u (2 * m) 15)
      (φ₁ : (Fin D_U → ZMod 4) → MLKEMUnitaryGroup u (2 * m) 15)
      (φ₂ : (Fin D_U → ZMod 16) → MLKEMUnitaryGroup u (2 * m) 15)
      (φ₃ : (Fin D_U → ZMod 256) → MLKEMUnitaryGroup u (2 * m) 15),
      AbelianLayer (unitarySeries A 0) (unitarySeries A 1) 2 D_U φ₀ ∧
      AbelianLayer (unitarySeries A 1) (unitarySeries A 3) 4 D_U φ₁ ∧
      AbelianLayer (unitarySeries A 3) (unitarySeries A 7) 16 D_U φ₂ ∧
      AbelianLayer (unitarySeries A 7) (unitarySeries A 14) 256 D_U φ₃ := by
  intro A D_U
  have hnorm : ∀ k, (unitarySeries A k).Normal := fun k =>
    ⟨fun x hx g => (unitaryCongrSub_normal (A := A) (k + 1)).conj_mem x.1 hx g.1⟩
  have : (unitarySeries A 0).Normal := hnorm 0
  have : (unitarySeries A 1).Normal := hnorm 1
  have : (unitarySeries A 3).Normal := hnorm 3
  have : (unitarySeries A 7).Normal := hnorm 7
  have : (unitarySeries A 14).Normal := hnorm 14
  -- Level 0: `S 0 / S 1`, `N₀ = 2`
  obtain ⟨μ₀, ψ₀, _, hμ₀_le, htop⟩ := mlkemUnitaryTopLayer_exists u m 15 hu hm (by omega)
  have hL0_raw : AbelianLayer (unitarySeries A 0) (unitarySeries A 1) 2 μ₀ ψ₀ :=
    ⟨htop.normal, htop.normal', htop.le, htop.mem, htop.hom, fun a ha => by
      obtain ⟨z, hz⟩ := htop.onto a ha
      refine ⟨z, ?_⟩
      have hconj := htop.normal'.conj_mem _ hz (ψ₀ z)
      have heq : ψ₀ z * ((ψ₀ z)⁻¹ * a) * (ψ₀ z)⁻¹ = a * (ψ₀ z)⁻¹ := by group
      rw [heq] at hconj
      exact hconj⟩
  have hL0 := hL0_raw.pad (D₂ := D_U) (by omega)
  -- Level 1: `S 1 / S 3`, `N₁ = 4`
  let gens1 : Fin (u * u * m) → MLKEMUnitaryGroup u (2 * m) 15 :=
    fun i => mlkemUnitaryMidLayerMap u m 15 1 (by omega) (Pi.single i 1)
  have hL1_raw := abelianLayer_of_abelian_gens
      (A := unitarySeries A 1) (A' := unitarySeries A 3) (N := 4)
      (fun _ hx => unitaryCongrSub_antitone (by omega) hx)
      (fun g hg h hh => unitaryCongrSub_antitone (by omega : 4 ≤ 2 + 2) (unitaryCongrSub_comm_general hg hh))
      (fun g hg => by
        have h := unitarySeries_pow_two_pow_mem 1 2 hg
        simpa using h)
      gens1
      (fun i => (mlkemUnitaryMidLayer_isLayer u m 15 1 (by omega) (by omega)).mem _)
      (fun a ha => by
        obtain ⟨n, hn, hrem⟩ := unitarySeries_mid_peel u m 15 1 2 (by omega) (by omega) (by omega) a ha
        refine ⟨fun i => (n i : ZMod 4), ?_⟩
        have hval : ∀ i, ((n i : ZMod 4)).val = n i := fun i => ZMod.val_natCast_of_lt (hn i)
        simpa only [hval] using hrem)
  have hL1 := hL1_raw.pad (D₂ := D_U) (by omega)
  -- Level 2: `S 3 / S 7`, `N₂ = 16`
  let gens2 : Fin (u * u * m) → MLKEMUnitaryGroup u (2 * m) 15 :=
    fun i => mlkemUnitaryMidLayerMap u m 15 3 (by omega) (Pi.single i 1)
  have hL2_raw := abelianLayer_of_abelian_gens
      (A := unitarySeries A 3) (A' := unitarySeries A 7) (N := 16)
      (fun _ hx => unitaryCongrSub_antitone (by omega) hx)
      (fun g hg h hh => unitaryCongrSub_antitone (by omega : 8 ≤ 4 + 4) (unitaryCongrSub_comm_general hg hh))
      (fun g hg => by
        have h := unitarySeries_pow_two_pow_mem 3 4 hg
        simpa using h)
      gens2
      (fun i => (mlkemUnitaryMidLayer_isLayer u m 15 3 (by omega) (by omega)).mem _)
      (fun a ha => by
        obtain ⟨n, hn, hrem⟩ := unitarySeries_mid_peel u m 15 3 4 (by omega) (by omega) (by omega) a ha
        refine ⟨fun i => (n i : ZMod 16), ?_⟩
        have hval : ∀ i, ((n i : ZMod 16)).val = n i := fun i => ZMod.val_natCast_of_lt (hn i)
        simpa only [hval] using hrem)
  have hL2 := hL2_raw.pad (D₂ := D_U) (by omega)
  -- Level 3: `S 7 / S 14`, `N₃ = 256`, `D_U = u^2 * m + (u^2 * m + u)`
  let D1 := u * u * m
  let D2 := u * u * m + u
  let gens3 : Fin D_U → MLKEMUnitaryGroup u (2 * m) 15 := fun i =>
    if hi : i.1 < D1 then
      mlkemUnitaryMidLayerMap u m 15 7 (by omega) (Pi.single ⟨i.1, hi⟩ 1)
    else
      mlkemUnitaryBottomLayerMap u m 15 hm (by omega) (Pi.single ⟨i.1 - D1, by omega⟩ 1)
  have hL3_gen : ∀ a ∈ unitarySeries A 7,
      ∃ z : Fin D_U → ZMod 256,
        a * ((List.ofFn fun i => gens3 i ^ (z i).val).prod)⁻¹ ∈ unitarySeries A 14 := by
    intro a ha
    obtain ⟨n₁, hn₁, hrem₁⟩ := unitarySeries_mid_peel u m 15 7 6 (by omega) (by omega) (by omega) a ha
    let P₁ := (List.ofFn fun i : Fin D1 =>
      mlkemUnitaryMidLayerMap u m 15 7 (by omega) (Pi.single i 1) ^ n₁ i).prod
    have hbotL := mlkemUnitaryBottomLayer_isLayer u m 15 hm (by omega)
    obtain ⟨b, hb⟩ := hbotL.onto (a * P₁⁻¹) hrem₁
    have hbot_exp := isLayer_expand_single hbotL b
    let P₂ := (List.ofFn fun j : Fin D2 =>
      mlkemUnitaryBottomLayerMap u m 15 hm (by omega) (Pi.single j 1) ^ (b j).val).prod
    let z : Fin D_U → ZMod 256 := fun i =>
      if hi : i.1 < D1 then (n₁ ⟨i.1, hi⟩ : ZMod 256)
      else ((b ⟨i.1 - D1, by omega⟩).val : ZMod 256)
    refine ⟨z, ?_⟩
    have hprod_split : (List.ofFn fun i : Fin D_U => gens3 i ^ (z i).val).prod = P₁ * P₂ := by
      have hofFn_add : ∀ (f : Fin (D1 + D2) → MLKEMUnitaryGroup u (2 * m) 15),
          (List.ofFn f).prod =
          (List.ofFn fun i : Fin D1 => f ⟨i.1, by omega⟩).prod *
          (List.ofFn fun j : Fin D2 => f ⟨D1 + j.1, by omega⟩).prod := by
        intro f
        rw [← List.prod_append]
        congr 1
        refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
        simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
        split_ifs with hlt
        · rfl
        · congr 1; apply Fin.ext; dsimp; omega
      rw [hofFn_add]
      congr 1
      · apply congr_arg List.prod; apply congr_arg List.ofFn; funext i
        have hn256 : n₁ i < 256 := lt_trans (hn₁ i) (by decide)
        have hi : (⟨i.1, i.2⟩ : Fin D1) = i := Fin.eta i i.2
        simp only [gens3, z, i.2, ↓reduceDIte, hi, ZMod.val_natCast_of_lt hn256]
      · apply congr_arg List.prod; apply congr_arg List.ofFn; funext j
        have hnlt : ¬(D1 + j.1 < D1) := by omega
        have hb256 : (b j).val < 256 := lt_trans (ZMod.val_lt (b j)) (by decide)
        have hfin : (⟨D1 + j.1 - D1, by omega⟩ : Fin D2) = j := Fin.ext (by dsimp; omega)
        simp only [gens3, z, hnlt, ↓reduceDIte, hfin, ZMod.val_natCast_of_lt hb256]
    rw [hprod_split]
    have hS14 : unitarySeries A 14 = ⊥ :=
      unitarySeries_bot (A := A) (κ := 15) (by omega) (two_pow_mlkemUnitaryRing_eq_zero u (2 * m) 15)
    rw [hS14] at hb hbot_exp
    rw [Subgroup.mem_bot, inv_mul_eq_one] at hb hbot_exp
    have ha_eq : a = P₂ * P₁ := by
      have h1 : a * P₁⁻¹ = P₂ := hb.symm.trans hbot_exp
      calc a = (a * P₁⁻¹) * P₁ := (inv_mul_cancel_right a P₁).symm
        _ = P₂ * P₁ := by rw [h1]
    have hP1_mem : P₁ ∈ unitarySeries A 7 :=
      Subgroup.list_prod_mem _ fun x hx => by
        rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
        exact (unitarySeries A 7).pow_mem
          ((mlkemUnitaryMidLayer_isLayer u m 15 7 (by omega) (by omega)).mem _) _
    have hP2_mem : P₂ ∈ unitarySeries A 13 :=
      Subgroup.list_prod_mem _ fun x hx => by
        rw [List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩
        exact (unitarySeries A 13).pow_mem (hbotL.mem _) _
    have hcomm : P₂ * P₁ * P₂⁻¹ * P₁⁻¹ ∈ unitarySeries A 14 :=
      unitaryCongrSub_antitone (by omega : 15 ≤ 14 + 8) (unitaryCongrSub_comm_general hP2_mem hP1_mem)
    rw [hS14, Subgroup.mem_bot] at hcomm
    have hP_comm : P₂ * P₁ = P₁ * P₂ := group_mul_comm_of_comm_eq_one hcomm
    rw [ha_eq, hP_comm, mul_inv_cancel]
    exact (unitarySeries A 14).one_mem
  have hL3 := abelianLayer_of_abelian_gens
      (A := unitarySeries A 7) (A' := unitarySeries A 14) (N := 256)
      (fun _ hx => unitaryCongrSub_antitone (by omega) hx)
      (fun g hg h hh => unitaryCongrSub_antitone (by omega : 15 ≤ 8 + 8) (unitaryCongrSub_comm_general hg hh))
      (fun g hg => by
        have h := unitarySeries_pow_two_pow_mem 7 8 hg
        exact unitaryCongrSub_antitone (by omega : 15 ≤ 7 + 8 + 1) h)
      gens3
      (fun i => by
        dsimp only [gens3]
        split_ifs with hi
        · exact (mlkemUnitaryMidLayer_isLayer u m 15 7 (by omega) (by omega)).mem _
        · exact unitaryCongrSub_antitone (by omega)
            ((mlkemUnitaryBottomLayer_isLayer u m 15 hm (by omega)).mem _))
      hL3_gen
  exact ⟨_, _, _, _, hL0, hL1, hL2, hL3⟩

/-- **Unconditional 4-Level `AbelianLayer` Doubling Tower on `MLKEMUnitaryGroup u 256 15`**:
Although `QL.Stab.IsSeries 4` and `Case true 1 4` are formally impossible on
`MLKEMUnitaryGroup u 256 15`, the 4-level doubling tower `unitaryDoublingSub15 u 0..4`
(`⊤ = D₀ ≥ D₁ ≥ D₂ ≥ D₃ ≥ D₄ = ⊥`, exact pullback of `doublingSub`) unconditionally forms a
4-level `AbelianLayer` tower with moduli `N_k = 2^(2^k) ∈ {2, 4, 16, 256}` and uniform width
`D_U = 2 * u^2 * 128 + u` (`6405 / 12551 / 20745` for `u = 5 / 7 / 9`, strictly smaller than
`doublingLevelWidth q.D 3 = 51202 / 100354 / 165890`), with individual layer ranks:
- `k = 0`: `N₀ = 2`,   `μ₀ ≤ u^2 * 128 + u` (central, via `mlkemUnitaryTopLayer_exists`),
- `k = 1`: `N₁ = 4`,   `μ₁ = u^2 * 128` (normal abelian, via Cayley peeling `S 1 → S 3`),
- `k = 2`: `N₂ = 16`,  `μ₂ = u^2 * 128` (normal abelian, via Cayley peeling `S 3 → S 7`),
- `k = 3`: `N₃ = 256`, `μ₃ = 2 * u^2 * 128 + u` (normal abelian, via Cayley `S 7 → S 13` + bottom layer `S 13 → ⊥`). -/
theorem mlkemUnitary_doubling4_abelianLayers (u : ℕ) (hu : 1 ≤ u) :
    let D_U := u * u * 128 + (u * u * 128 + u)
    ∃ (φ₀ : (Fin D_U → ZMod 2) → MLKEMUnitaryGroup u 256 15)
      (φ₁ : (Fin D_U → ZMod 4) → MLKEMUnitaryGroup u 256 15)
      (φ₂ : (Fin D_U → ZMod 16) → MLKEMUnitaryGroup u 256 15)
      (φ₃ : (Fin D_U → ZMod 256) → MLKEMUnitaryGroup u 256 15),
      AbelianLayer (unitaryDoublingSub15 u 0) (unitaryDoublingSub15 u 1) 2 D_U φ₀ ∧
      AbelianLayer (unitaryDoublingSub15 u 1) (unitaryDoublingSub15 u 2) 4 D_U φ₁ ∧
      AbelianLayer (unitaryDoublingSub15 u 2) (unitaryDoublingSub15 u 3) 16 D_U φ₂ ∧
      AbelianLayer (unitaryDoublingSub15 u 3) (unitaryDoublingSub15 u 4) 256 D_U φ₃ := by
  have : NeZero (2 * 128) := ⟨by norm_num⟩
  exact mlkemUnitary_doubling4_abelianLayers_aux u 128 hu (by omega)

end Part1DoublingTower

/-! ## Part 2: `Stab.prepCount 4 μ d < 2^100` & 4-Level Doubling Recovery on `MLKEMUnitaryGroup` -/

section Part2PrepCountAndRecovery

/-- General upper bound on `Stab.prepCount 4 μ d` when `∀ j < 4, μ j ≤ B`. -/
theorem stab_prepCount_4_le {μ : ℕ → ℕ} {d B : ℕ} (hB : ∀ j < 4, μ j ≤ B) :
    Stab.prepCount 4 μ d ≤
      (B + Nat.clog 2 (16 * 4 * (1 + 4 * B))) *
        ((B + d) ^ 3 + (1 + B) * (B + d) ^ 2 + (1 + 2 * B) * (B + d) + (1 + 3 * B)) := by
  have hsup : (Finset.range 4).sup μ ≤ B := Finset.sup_le fun j hj => hB j (Finset.mem_range.1 hj)
  have hbelow : ∀ l ≤ 4, Stab.muBelow μ l ≤ l * B := by
    intro l hl
    unfold Stab.muBelow
    calc ∑ j ∈ Finset.range l, μ j ≤ ∑ _j ∈ Finset.range l, B :=
          Finset.sum_le_sum fun j hj => hB j (lt_of_lt_of_le (Finset.mem_range.1 hj) hl)
      _ = l * B := by simp
  have hmubar : Stab.muBar 4 μ ≤ B + Nat.clog 2 (16 * 4 * (1 + 4 * B)) := by
    unfold Stab.muBar
    exact Nat.add_le_add hsup
      (Nat.clog_mono_right 2 (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hbelow 4 le_rfl) 1)))
  have hw1 : Stab.widths 4 μ d 1 ≤ (B + d) ^ 3 := by
    unfold Stab.widths
    have h1 : Finset.Ico 1 4 = {1, 2, 3} := by decide
    rw [h1]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_singleton]
    have hm1 := Nat.add_le_add_right (hB 1 (by decide)) d
    have hm2 := Nat.add_le_add_right (hB 2 (by decide)) d
    have hm3 := Nat.add_le_add_right (hB 3 (by decide)) d
    calc (μ 1 + d) * ((μ 2 + d) * (μ 3 + d))
        ≤ (B + d) * ((B + d) * (B + d)) := Nat.mul_le_mul hm1 (Nat.mul_le_mul hm2 hm3)
      _ = (B + d) ^ 3 := by ring
  have hw2 : Stab.widths 4 μ d 2 ≤ (B + d) ^ 2 := by
    unfold Stab.widths
    have h2 : Finset.Ico 2 4 = {2, 3} := by decide
    rw [h2]
    simp only [Finset.prod_insert, Finset.mem_singleton, Nat.reduceEqDiff, not_false_eq_true,
      Finset.prod_singleton]
    have hm2 := Nat.add_le_add_right (hB 2 (by decide)) d
    have hm3 := Nat.add_le_add_right (hB 3 (by decide)) d
    calc (μ 2 + d) * (μ 3 + d) ≤ (B + d) * (B + d) := Nat.mul_le_mul hm2 hm3
      _ = (B + d) ^ 2 := by ring
  have hw3 : Stab.widths 4 μ d 3 ≤ B + d := by
    unfold Stab.widths
    have h3 : Finset.Ico 3 4 = {3} := by decide
    rw [h3, Finset.prod_singleton]
    exact Nat.add_le_add_right (hB 3 (by decide)) d
  have hw4 : Stab.widths 4 μ d 4 = 1 := by
    unfold Stab.widths; simp
  have hsum : ∑ l ∈ Finset.range 4, (1 + Stab.muBelow μ l) * Stab.towerCount 4 μ d (4 - 1 - l) ≤
      (B + d) ^ 3 + (1 + B) * (B + d) ^ 2 + (1 + 2 * B) * (B + d) + (1 + 3 * B) := by
    have hr : Finset.range 4 = {0, 1, 2, 3} := by decide
    rw [hr]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    have ht0 : Stab.towerCount 4 μ d 3 = Stab.widths 4 μ d 1 := by
      simpa using Stab.towerCount_eq (ℓ := 4) (μ := μ) (d := d) (h := 3) (by decide)
    have ht1 : Stab.towerCount 4 μ d 2 = Stab.widths 4 μ d 2 := by
      simpa using Stab.towerCount_eq (ℓ := 4) (μ := μ) (d := d) (h := 2) (by decide)
    have ht2 : Stab.towerCount 4 μ d 1 = Stab.widths 4 μ d 3 := by
      simpa using Stab.towerCount_eq (ℓ := 4) (μ := μ) (d := d) (h := 1) (by decide)
    have ht3 : Stab.towerCount 4 μ d 0 = Stab.widths 4 μ d 4 := by
      simpa using Stab.towerCount_eq (ℓ := 4) (μ := μ) (d := d) (h := 0) (by decide)
    rw [show 4 - 1 - 0 = 3 by rfl, show 4 - 1 - 1 = 2 by rfl,
      show 4 - 1 - 2 = 1 by rfl, show 4 - 1 - 3 = 0 by rfl,
      ht0, ht1, ht2, ht3, hw4]
    have hb0 : Stab.muBelow μ 0 = 0 := by simp [Stab.muBelow]
    have hb1 : Stab.muBelow μ 1 ≤ B := by simpa using hbelow 1 (by decide)
    have hb2 : Stab.muBelow μ 2 ≤ 2 * B := hbelow 2 (by decide)
    have hb3 : Stab.muBelow μ 3 ≤ 3 * B := hbelow 3 (by decide)
    rw [hb0, add_zero, one_mul, mul_one]
    have t1 : (1 + Stab.muBelow μ 1) * Stab.widths 4 μ d 2 ≤ (1 + B) * (B + d) ^ 2 :=
      Nat.mul_le_mul (Nat.add_le_add_left hb1 1) hw2
    have t2 : (1 + Stab.muBelow μ 2) * Stab.widths 4 μ d 3 ≤ (1 + 2 * B) * (B + d) :=
      Nat.mul_le_mul (Nat.add_le_add_left hb2 1) hw3
    have t3 : 1 + Stab.muBelow μ 3 ≤ 1 + 3 * B := Nat.add_le_add_left hb3 1
    omega
  unfold Stab.prepCount
  have hfactor : ∑ j ∈ Finset.range 4, Stab.muBar 4 μ * (1 + Stab.muBelow μ j) * Stab.towerCount 4 μ d (4 - 1 - j) =
      Stab.muBar 4 μ * ∑ j ∈ Finset.range 4, (1 + Stab.muBelow μ j) * Stab.towerCount 4 μ d (4 - 1 - j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [hfactor]
  exact Nat.mul_le_mul hmubar hsum

/-- **`Stab.prepCount 4 μ d < 2^100` Across All Three NIST ML-KEM Parameter Sets**:
Proves sharp `Stab.prepCount 4 μ d` bounds strictly below `2^100` across ML-KEM-512 / 768 / 1024
for:
1. Unitary layer ranks `μ j ≤ u^2 * 128 + u` (`3205 / 6279 / 10377`) at `d = 1`:
   `< 2^50 / 2^54 / 2^57` (all `< 2^100`);
2. Unitary layer ranks with normal-conversion padding `d = 131` (`stepError false 131 = 2^(-65)`):
   `< 2^51 / 2^55 / 2^58` (all `< 2^100`) AND `prepCount 4 μ 131 * stepError false 131 < 1 / 64`;
3. Full Kannan-ambient `doublingLevelWidth q.D` (`q.D = 6400 / 12544 / 20736`) at `d = 1`:
   `< 2^66 / 2^70 / 2^73` (all `< 2^100`).

(Note: By `not_exists_isSeries_le12_mlkemUnitary`, `stabilizer_finds_generators_prepCount` itself
cannot be instantiated at `ℓ = 4` on `MLKEMUnitaryGroup u 256 15` because `IsSeries 4` requires
exponent `≤ 2^4 = 16`, whereas `MLKEMUnitaryGroup u 256 15` has exponent `≥ 2^13`; the actual
4-level recovery uses `AbelianLayer` + `doublingTower_4level_nondegenerate_recovery`, proved below.) -/
theorem mlkem_doubling4_prepCount_lt_2p100 :
    (∀ μ : ℕ → ℕ, (∀ j < 4, μ j ≤ 5 * 5 * 128 + 5) →
      Stab.prepCount 4 μ 1 < 2 ^ 50 ∧ Stab.prepCount 4 μ 1 < 2 ^ 100 ∧
      Stab.prepCount 4 μ 131 < 2 ^ 51 ∧
      (Stab.prepCount 4 μ 131 : ℝ) * Stab.stepError false 131 < 1 / 64) ∧
    (∀ μ : ℕ → ℕ, (∀ j < 4, μ j ≤ 7 * 7 * 128 + 7) →
      Stab.prepCount 4 μ 1 < 2 ^ 54 ∧ Stab.prepCount 4 μ 1 < 2 ^ 100 ∧
      Stab.prepCount 4 μ 131 < 2 ^ 55 ∧
      (Stab.prepCount 4 μ 131 : ℝ) * Stab.stepError false 131 < 1 / 64) ∧
    (∀ μ : ℕ → ℕ, (∀ j < 4, μ j ≤ 9 * 9 * 128 + 9) →
      Stab.prepCount 4 μ 1 < 2 ^ 57 ∧ Stab.prepCount 4 μ 1 < 2 ^ 100 ∧
      Stab.prepCount 4 μ 131 < 2 ^ 58 ∧
      (Stab.prepCount 4 μ 131 : ℝ) * Stab.stepError false 131 < 1 / 64) ∧
    (Stab.prepCount 4 (doublingLevelWidth 6400) 1 < 2 ^ 66 ∧
     Stab.prepCount 4 (doublingLevelWidth 12544) 1 < 2 ^ 70 ∧
     Stab.prepCount 4 (doublingLevelWidth 20736) 1 < 2 ^ 73 ∧
     Stab.prepCount 4 (doublingLevelWidth 20736) 1 < 2 ^ 100) := by
  have hstep : Stab.stepError false 131 = (1 / 2 : ℝ) ^ 65 := by
    unfold Stab.stepError; norm_num
  refine ⟨fun μ hμ => ?_, fun μ hμ => ?_, fun μ hμ => ?_, ?_, ?_, ?_, ?_⟩
  · have hclog : Nat.clog 2 (16 * 4 * (1 + 4 * (5 * 5 * 128 + 5))) ≤ 20 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
    have h1 : Stab.prepCount 4 μ 1 < 2 ^ 50 := by
      have h := stab_prepCount_4_le (d := 1) hμ
      calc Stab.prepCount 4 μ 1
          ≤ (5 * 5 * 128 + 5 + 20) * ((5 * 5 * 128 + 5 + 1) ^ 3 +
              (1 + (5 * 5 * 128 + 5)) * (5 * 5 * 128 + 5 + 1) ^ 2 +
              (1 + 2 * (5 * 5 * 128 + 5)) * (5 * 5 * 128 + 5 + 1) +
              (1 + 3 * (5 * 5 * 128 + 5))) :=
            h.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hclog _))
        _ < 2 ^ 50 := by norm_num
    have h131 : Stab.prepCount 4 μ 131 < 2 ^ 51 := by
      have h := stab_prepCount_4_le (d := 131) hμ
      calc Stab.prepCount 4 μ 131
          ≤ (5 * 5 * 128 + 5 + 20) * ((5 * 5 * 128 + 5 + 131) ^ 3 +
              (1 + (5 * 5 * 128 + 5)) * (5 * 5 * 128 + 5 + 131) ^ 2 +
              (1 + 2 * (5 * 5 * 128 + 5)) * (5 * 5 * 128 + 5 + 131) +
              (1 + 3 * (5 * 5 * 128 + 5))) :=
            h.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hclog _))
        _ < 2 ^ 51 := by norm_num
    refine ⟨h1, lt_trans h1 (by norm_num), h131, ?_⟩
    rw [hstep]
    have h131r : (Stab.prepCount 4 μ 131 : ℝ) < (2 : ℝ) ^ 51 := by exact_mod_cast h131
    have hmul : (2 : ℝ) ^ 51 * (1 / 2 : ℝ) ^ 65 < 1 / 64 := by norm_num
    nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ 65 by positivity]
  · have hclog : Nat.clog 2 (16 * 4 * (1 + 4 * (7 * 7 * 128 + 7))) ≤ 21 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
    have h1 : Stab.prepCount 4 μ 1 < 2 ^ 54 := by
      have h := stab_prepCount_4_le (d := 1) hμ
      calc Stab.prepCount 4 μ 1
          ≤ (7 * 7 * 128 + 7 + 21) * ((7 * 7 * 128 + 7 + 1) ^ 3 +
              (1 + (7 * 7 * 128 + 7)) * (7 * 7 * 128 + 7 + 1) ^ 2 +
              (1 + 2 * (7 * 7 * 128 + 7)) * (7 * 7 * 128 + 7 + 1) +
              (1 + 3 * (7 * 7 * 128 + 7))) :=
            h.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hclog _))
        _ < 2 ^ 54 := by norm_num
    have h131 : Stab.prepCount 4 μ 131 < 2 ^ 55 := by
      have h := stab_prepCount_4_le (d := 131) hμ
      calc Stab.prepCount 4 μ 131
          ≤ (7 * 7 * 128 + 7 + 21) * ((7 * 7 * 128 + 7 + 131) ^ 3 +
              (1 + (7 * 7 * 128 + 7)) * (7 * 7 * 128 + 7 + 131) ^ 2 +
              (1 + 2 * (7 * 7 * 128 + 7)) * (7 * 7 * 128 + 7 + 131) +
              (1 + 3 * (7 * 7 * 128 + 7))) :=
            h.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hclog _))
        _ < 2 ^ 55 := by norm_num
    refine ⟨h1, lt_trans h1 (by norm_num), h131, ?_⟩
    rw [hstep]
    have h131r : (Stab.prepCount 4 μ 131 : ℝ) < (2 : ℝ) ^ 55 := by exact_mod_cast h131
    have hmul : (2 : ℝ) ^ 55 * (1 / 2 : ℝ) ^ 65 < 1 / 64 := by norm_num
    nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ 65 by positivity]
  · have hclog : Nat.clog 2 (16 * 4 * (1 + 4 * (9 * 9 * 128 + 9))) ≤ 22 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
    have h1 : Stab.prepCount 4 μ 1 < 2 ^ 57 := by
      have h := stab_prepCount_4_le (d := 1) hμ
      calc Stab.prepCount 4 μ 1
          ≤ (9 * 9 * 128 + 9 + 22) * ((9 * 9 * 128 + 9 + 1) ^ 3 +
              (1 + (9 * 9 * 128 + 9)) * (9 * 9 * 128 + 9 + 1) ^ 2 +
              (1 + 2 * (9 * 9 * 128 + 9)) * (9 * 9 * 128 + 9 + 1) +
              (1 + 3 * (9 * 9 * 128 + 9))) :=
            h.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hclog _))
        _ < 2 ^ 57 := by norm_num
    have h131 : Stab.prepCount 4 μ 131 < 2 ^ 58 := by
      have h := stab_prepCount_4_le (d := 131) hμ
      calc Stab.prepCount 4 μ 131
          ≤ (9 * 9 * 128 + 9 + 22) * ((9 * 9 * 128 + 9 + 131) ^ 3 +
              (1 + (9 * 9 * 128 + 9)) * (9 * 9 * 128 + 9 + 131) ^ 2 +
              (1 + 2 * (9 * 9 * 128 + 9)) * (9 * 9 * 128 + 9 + 131) +
              (1 + 3 * (9 * 9 * 128 + 9))) :=
            h.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hclog _))
        _ < 2 ^ 58 := by norm_num
    refine ⟨h1, lt_trans h1 (by norm_num), h131, ?_⟩
    rw [hstep]
    have h131r : (Stab.prepCount 4 μ 131 : ℝ) < (2 : ℝ) ^ 58 := by exact_mod_cast h131
    have hmul : (2 : ℝ) ^ 58 * (1 / 2 : ℝ) ^ 65 < 1 / 64 := by norm_num
    nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ 65 by positivity]
  · have hμ : ∀ j < 4, doublingLevelWidth 6400 j ≤ 51202 := fun j hj => by
      interval_cases j <;> simp [doublingLevelWidth]
    have hclog : Nat.clog 2 (16 * 4 * (1 + 4 * 51202)) ≤ 24 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
    calc Stab.prepCount 4 (doublingLevelWidth 6400) 1
        ≤ (51202 + 24) * ((51202 + 1) ^ 3 + (1 + 51202) * (51202 + 1) ^ 2 +
            (1 + 2 * 51202) * (51202 + 1) + (1 + 3 * 51202)) :=
          (stab_prepCount_4_le hμ).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hclog _))
      _ < 2 ^ 66 := by norm_num
  · have hμ : ∀ j < 4, doublingLevelWidth 12544 j ≤ 100354 := fun j hj => by
      interval_cases j <;> simp [doublingLevelWidth]
    have hclog : Nat.clog 2 (16 * 4 * (1 + 4 * 100354)) ≤ 25 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
    calc Stab.prepCount 4 (doublingLevelWidth 12544) 1
        ≤ (100354 + 25) * ((100354 + 1) ^ 3 + (1 + 100354) * (100354 + 1) ^ 2 +
            (1 + 2 * 100354) * (100354 + 1) + (1 + 3 * 100354)) :=
          (stab_prepCount_4_le hμ).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hclog _))
      _ < 2 ^ 70 := by norm_num
  · have hμ : ∀ j < 4, doublingLevelWidth 20736 j ≤ 165890 := fun j hj => by
      interval_cases j <;> simp [doublingLevelWidth]
    have hclog : Nat.clog 2 (16 * 4 * (1 + 4 * 165890)) ≤ 26 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
    calc Stab.prepCount 4 (doublingLevelWidth 20736) 1
        ≤ (165890 + 26) * ((165890 + 1) ^ 3 + (1 + 165890) * (165890 + 1) ^ 2 +
            (1 + 2 * 165890) * (165890 + 1) + (1 + 3 * 165890)) :=
          (stab_prepCount_4_le hμ).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hclog _))
      _ < 2 ^ 73 := by norm_num
  · have hμ : ∀ j < 4, doublingLevelWidth 20736 j ≤ 165890 := fun j hj => by
      interval_cases j <;> simp [doublingLevelWidth]
    have hclog : Nat.clog 2 (16 * 4 * (1 + 4 * 165890)) ≤ 26 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
    calc Stab.prepCount 4 (doublingLevelWidth 20736) 1
        ≤ (165890 + 26) * ((165890 + 1) ^ 3 + (1 + 165890) * (165890 + 1) ^ 2 +
            (1 + 2 * 165890) * (165890 + 1) + (1 + 3 * 165890)) :=
          (stab_prepCount_4_le hμ).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hclog _))
      _ < 2 ^ 100 := by norm_num

set_option maxHeartbeats 800000 in
/-- **4-Level Doubling-Tower Generator Recovery → `Pair.SplitAll` on `MLKEMUnitaryGroup`**:
Composes our unconditional 4-level `AbelianLayer` tower (`mlkemUnitary_doubling4_abelianLayers`),
non-degenerate 4-level generator lifting (`doublingTower_4level_nondegenerate_recovery`), and
unitary-to-`SplitAll` readout (`mlkemKannan_unitary_generators_to_splitAll`) on
`q := mlkemKannanGenQuery A t`: any 4-level list of sifted lifts `L₃, L₂, L₁, L₀` in
`H.comap ι` covering the 4 doubling quotients generates the entire hidden subgroup `H.comap ι`
and deterministically yields `Pair.AllIn`, `Pair.Generates`, and `Pair.SplitAll` on `q`. -/
theorem mlkemKannan_unitary_4level_doubling_to_splitAll
    {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329) :
    let q := mlkemKannanGenQuery A t
    let u := d + 1 + d
    let D_U := u * u * 128 + (u * u * 128 + u)
    let hvSplit : q.ValidSplit := mlkemPublicGenQuery_validSplit (by omega) hd (mlkemAugMatrix A t)
    let hv : q.Valid := hvSplit.toValid
    let ι : MLKEMUnitaryGroup u 256 15 →* q.Γ :=
      mlkemUnitaryToGam (by omega) hd (mlkemAugMatrix A t)
    let H_U : Subgroup (MLKEMUnitaryGroup u 256 15) := hv.setup.barHom.range.comap ι
    ∃ (φ₀ : (Fin D_U → ZMod 2) → MLKEMUnitaryGroup u 256 15)
      (φ₁ : (Fin D_U → ZMod 4) → MLKEMUnitaryGroup u 256 15)
      (φ₂ : (Fin D_U → ZMod 16) → MLKEMUnitaryGroup u 256 15)
      (φ₃ : (Fin D_U → ZMod 256) → MLKEMUnitaryGroup u 256 15)
      (h₀ : AbelianLayer (unitaryDoublingSub15 u 0) (unitaryDoublingSub15 u 1) 2 D_U φ₀)
      (h₁ : AbelianLayer (unitaryDoublingSub15 u 1) (unitaryDoublingSub15 u 2) 4 D_U φ₁)
      (h₂ : AbelianLayer (unitaryDoublingSub15 u 2) (unitaryDoublingSub15 u 3) 16 D_U φ₂)
      (h₃ : AbelianLayer (unitaryDoublingSub15 u 3) (unitaryDoublingSub15 u 4) 256 D_U φ₃),
      ∀ (L₃ L₂ L₁ L₀ : List (MLKEMUnitaryGroup u 256 15)),
        ({g | g ∈ L₃} : Set _) ⊆ (H_U ⊓ unitaryDoublingSub15 u 3 : Set _) →
        ({g | g ∈ L₂} : Set _) ⊆ (H_U ⊓ unitaryDoublingSub15 u 2 : Set _) →
        ({g | g ∈ L₁} : Set _) ⊆ (H_U ⊓ unitaryDoublingSub15 u 1 : Set _) →
        ({g | g ∈ L₀} : Set _) ⊆ (H_U ⊓ unitaryDoublingSub15 u 0 : Set _) →
        (∀ z ∈ h₃.preimage (le_sup_right : unitaryDoublingSub15 u 4 ≤ H_U ⊔ unitaryDoublingSub15 u 4),
          ∃ g ∈ Subgroup.closure ((∅ : Set _) ∪ {g | g ∈ L₃}), g * (φ₃ z)⁻¹ ∈ unitaryDoublingSub15 u 4) →
        (∀ z ∈ h₂.preimage (le_sup_right : unitaryDoublingSub15 u 3 ≤ H_U ⊔ unitaryDoublingSub15 u 3),
          ∃ g ∈ Subgroup.closure ({g | g ∈ L₃} ∪ {g | g ∈ L₂}), g * (φ₂ z)⁻¹ ∈ unitaryDoublingSub15 u 3) →
        (∀ z ∈ h₁.preimage (le_sup_right : unitaryDoublingSub15 u 2 ≤ H_U ⊔ unitaryDoublingSub15 u 2),
          ∃ g ∈ Subgroup.closure (({g | g ∈ L₃} ∪ {g | g ∈ L₂}) ∪ {g | g ∈ L₁}),
            g * (φ₁ z)⁻¹ ∈ unitaryDoublingSub15 u 2) →
        (∀ z ∈ h₀.preimage (le_sup_right : unitaryDoublingSub15 u 1 ≤ H_U ⊔ unitaryDoublingSub15 u 1),
          ∃ g ∈ Subgroup.closure ((({g | g ∈ L₃} ∪ {g | g ∈ L₂}) ∪ {g | g ∈ L₁}) ∪ {g | g ∈ L₀}),
            g * (φ₀ z)⁻¹ ∈ unitaryDoublingSub15 u 1) →
        let L := L₃ ++ L₂ ++ L₁ ++ L₀
        let U_list := q.partTwo (L.map (unitaryLiftMatrix d))
        Subgroup.closure {g | g ∈ L} = H_U ∧
        Pair.AllIn U_list (Pair.OrthQ q.S q.L (Pair.endStr q.Ω) (q.term 0)) ∧
        Pair.Generates U_list (Pair.OrthQ q.S q.L (Pair.endStr q.Ω) (q.term 0)) ∧
        Pair.SplitAll q.S q.L q.N (Pair.endStr q.Ω) (Pair.splitOut q.L U_list) := by
  intro q u D_U hvSplit hv ι H_U
  obtain ⟨φ₀, φ₁, φ₂, φ₃, h₀, h₁, h₂, h₃⟩ := mlkemUnitary_doubling4_abelianLayers u (by omega)
  refine ⟨φ₀, φ₁, φ₂, φ₃, h₀, h₁, h₂, h₃, ?_⟩
  intro L₃ L₂ L₁ L₀ hS₃ hS₂ hS₁ hS₀ hc₃ hc₂ hc₁ hc₀
  have hrec := doublingTower_4level_nondegenerate_recovery
    h₀ h₁ h₂ h₃ (unitaryDoublingSub15_four u) hS₃ hS₂ hS₁ hS₀ hc₃ hc₂ hc₁ hc₀
  rw [unitaryDoublingSub15_zero u, inf_top_eq] at hrec
  have hset : {g | g ∈ L₃ ++ L₂ ++ L₁ ++ L₀} =
      ((({g | g ∈ L₃} ∪ {g | g ∈ L₂}) ∪ {g | g ∈ L₁}) ∪ {g | g ∈ L₀}) := by
    ext g
    simp only [Set.mem_ofPred_eq, List.mem_append, Set.mem_union]
  have hgen : Subgroup.closure {g | g ∈ L₃ ++ L₂ ++ L₁ ++ L₀} = H_U := by
    rw [hset]; exact hrec
  have ⟨_, hsplit⟩ := mlkemKannan_unitary_generators_to_splitAll hd A t
  have hres := hsplit (L₃ ++ L₂ ++ L₁ ++ L₀) hgen
  exact ⟨hgen, hres.1, hres.2.1, hres.2.2⟩

end Part2PrepCountAndRecovery

/-! ## Part 3: Unconditional `hstores` Discharge, `Stab.Within` / `Near` at `ε₁ = 0` (`ν = r ≤ 2304`), and Plain `prep` Circuit -/

section Part3WithinNearZeroAndStores

/-- **Unconditional `Pair.Stores` Discharge for `mlkemKannanGenQuery A t` at `ν = r ≤ 2304`**:
Discharges the `hstores` register-storage obligation of `mlkemKannan_unitary_classState_hides`
completely unconditionally using `Pair.exists_stores`, `Pair.finite_occurring`, and
`Pair.smul_mem_occurring` on the concrete finite type `Option ↥(occurring ...)`. -/
theorem mlkemKannan_classStore_stores {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329) :
    let q := mlkemKannanGenQuery A t
    let r := d * 256 + (d + 1) * 256
    let sStar := Pair.radius r (Adjoint.dd r q.Rsq) (Adjoint.aSq r q.Rsq * q.R₁sq)
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ)
      (_ : MulAction (Pair.Cls q.L q.M ≃ₗ[ℤ] Pair.Cls q.L q.M) Λ)
      (enc : Pair.Label (Pair.Cls q.L q.M) r r → Λ),
      Pair.Stores (.id _) (Pair.occurring (Pair.Cls q.L q.M) q.L q.S (Pair.endStr q.Ω) sStar r r) enc := by
  intro q r sStar
  have hv : q.Valid := (mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A t)).toValid
  have : q.L.IsLattice ℚ := hv.pair.latL
  have : Finite (Pair.Cls q.L q.M) := hv.setup.isLevel.1.finite
  have hfin : (Pair.occurring (Pair.Cls q.L q.M) q.L q.S (Pair.endStr q.Ω) sStar r r).Finite :=
    Pair.finite_occurring hv.pair.posDef
  exact Pair.exists_stores hfin (fun γ l hl => (Pair.smul_mem_occurring (γ := γ)).2 hl)

/-- **Unconditional Exact `Stab.Within` at `ε₁ = 0` (`ν = r ≤ 2304`, Zero `hstores`, Zero `hbhat`)**:
For EVERY ML-KEM-512 / 768 / 1024 public key `(A, t)`, constructs a concrete finite storage type
`Λ`, `MulAction`, and encoding `enc` such that the `ν = r ≤ 2304` ideal class state `ψ_class`
satisfies:
1. Exact `Sieve.Hides Δ_U (H.comap ι) ψ_class` on `MLKEMUnitaryGroup (d + 1 + d) 256 15`
   (pulled back via `Hides.compHom`), AND
2. Exact **`Stab.Within Δ_U (H.comap ι) 0 ψ_class`** (literal **`ε₁ = 0`**!). -/
theorem mlkemKannan_unitary_within_zero {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329) :
    let q := mlkemKannanGenQuery A t
    let r := d * 256 + (d + 1) * 256
    let hv : q.Valid := (mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A t)).toValid
    let ι : MLKEMUnitaryGroup (d + 1 + d) 256 15 →* q.Γ :=
      mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix A t)
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ)
      (_ : MulAction (Pair.Cls q.L q.M ≃ₗ[ℤ] Pair.Cls q.L q.M) Λ)
      (enc : Pair.Label (Pair.Cls q.L q.M) r r → Λ),
      let Δ_G : Sieve.Representation q.Γ Λ :=
        (Sieve.permRep (Pair.Cls q.L q.M ≃ₗ[ℤ] Pair.Cls q.L q.M) Λ).comp
          (Pair.Gam.toAut q.L q.M (q.term 0))
      let ψ := Pair.classState q.S (Pair.endStr q.Ω)
        √(Adjoint.aSq r q.Rsq * q.R₁sq : ℚ)
        (Pair.radius r (Adjoint.dd r q.Rsq) (Adjoint.aSq r q.Rsq * q.R₁sq))
        (Pair.quot q.L q.M) enc
      Sieve.Hides Δ_G hv.setup.barHom.range ψ ∧
      Sieve.Hides (Representation.compHom Δ_G ι) (hv.setup.barHom.range.comap ι) ψ ∧
      Stab.Within (Representation.compHom Δ_G ι) (hv.setup.barHom.range.comap ι) 0 ψ := by
  intro q r hv ι
  obtain ⟨Λ, hFin, hDec, hAct, enc, hstores⟩ := mlkemKannan_classStore_stores hd2 hd4 A t
  refine ⟨Λ, hFin, hDec, hAct, enc, ?_⟩
  obtain ⟨-, -, hclass⟩ := hv.setup.embedding
  have hcd := mlkemKannan_classData_nu_eq_r hd2 hd4 A t
  have hhides_G := hclass hcd hstores
  have hhides_U := Hides.compHom hhides_G ι
  exact ⟨hhides_G, hhides_U, hhides_U.within⟩

/-- **Exact `ε₁ = 0` `Near` Pullback & Stabilizer Recovery (`1/16` Failure Probability)**:
Combines `mlkemKannan_unitary_within_zero`, `near_embedded_restrict_hom`, and
`mlkemUnitary_stabilizer_sharp` (`ℓ = 14`): for any plain ambient realization `(U_G, prep)` of
the exact `ε₁ = 0` ideal class state `(Δ_G, ψ_class)`, restricting along `ι := mlkemUnitaryToGam`
gives exact `Near (regular e) (H.comap ι) 0` and recovers generators of `H.comap ι` with failure
probability literally `1 / 16` (`1 / 16 + prepCount * 0 = 1 / 16`)!

Note on plain `Staged Unit Λ` circuit `prep`:
- Exact `ε₁ = 0` `classState` has irrational Gaussian amplitudes `∝ exp(-π‖v‖²/s²)`, so a finite
  elementary-gate `Staged Unit Λ` circuit approximates it to precision `ε₁ = eps₁ r q.Rsq > 0`
  (already unconditionally constructed via `P01`'s `CopyInput` in `mlkemKannan_unitary_concrete_recovery`,
  with `prepCount 14 μ 1 * eps₁ ≤ 1 / 16` and total failure probability `≤ 1 / 8`).
- `PoolPreparation` / `WiredAmortizedSieve` performs layer-to-layer `PoolState` conversion between
  levels `j + 1 → j`, not base Gaussian state preparation from `|0⟩`. -/
theorem mlkemKannan_unitary_near_zero_stabilizer {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329) :
    let q := mlkemKannanGenQuery A t
    let r := d * 256 + (d + 1) * 256
    let hv : q.Valid := (mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A t)).toValid
    let ι : MLKEMUnitaryGroup (d + 1 + d) 256 15 →* q.Γ :=
      mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix A t)
    ∃ (Λ₀ : Type) (_ : Fintype Λ₀) (_ : DecidableEq Λ₀)
      (_ : MulAction (Pair.Cls q.L q.M ≃ₗ[ℤ] Pair.Cls q.L q.M) Λ₀)
      (enc : Pair.Label (Pair.Cls q.L q.M) r r → Λ₀)
      (n_U : ℕ) (e : MLKEMUnitaryGroup (d + 1 + d) 256 15 ≃ F2.V n_U)
      (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup (d + 1 + d) 256 15),
      let Δ_G : Sieve.Representation q.Γ Λ₀ :=
        (Sieve.permRep (Pair.Cls q.L q.M ≃ₗ[ℤ] Pair.Cls q.L q.M) Λ₀).comp
          (Pair.Gam.toAut q.L q.M (q.term 0))
      let ψ := Pair.classState q.S (Pair.endStr q.Ω)
        √(Adjoint.aSq r q.Rsq * q.R₁sq : ℚ)
        (Pair.radius r (Adjoint.dd r q.Rsq) (Adjoint.aSq r q.Rsq * q.R₁sq))
        (Pair.quot q.L q.M) enc
      Stab.Within (Representation.compHom Δ_G ι) (hv.setup.barHom.range.comap ι) 0 ψ ∧
      ∀ {n_G : ℕ} (e_G : q.Γ ≃ F2.V n_G)
        {Λ : Type} [Enc Λ] {f : Λ₀ → Λ}
        (U_G : Action (F2.V n_G) Λ) (prep : Staged Unit Λ),
        prep.count Stab.prepName = 0 →
        (∀ g, (U_G g).count Stab.prepName = 0) →
        (∀ g, Restricts f f (Δ_G.act g) (U_G (e_G g)).mat) →
        (∀ a, prep.mat (f a) () = ψ a) →
        (∀ l ∉ Set.range f, prep.mat l () = 0) →
        let U_K : Action (F2.V n_U) Λ := fun v => U_G (e_G (ι (e.symm v)))
        (Stab.embedded U_K prep).Near (Stab.regular e) (hv.setup.barHom.range.comap ι) 0 ∧
        ((Stab.Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).circuit.Applies
          Stab.prepName (Stab.prepCount 14 μ 1) (Stab.prepCount 14 μ 1) ∧
        ∃ K, ((Stab.Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).HasLaw K ∧
          Stab.FindsGenerators e K (hv.setup.barHom.range.comap ι) (Stab.muBelow μ 14) (1 / 16 : ℝ) := by
  intro q r hv ι
  obtain ⟨Λ₀, hFin, hDec, hAct, enc, hhides_G, -, hwithin_U⟩ :=
    mlkemKannan_unitary_within_zero hd2 hd4 A t
  obtain ⟨n_U, e, μ, φ, -, -, hstab⟩ := mlkemUnitary_stabilizer_sharp (d + 1 + d) (by omega)
  refine ⟨Λ₀, hFin, hDec, hAct, enc, n_U, e, μ, φ, hwithin_U, ?_⟩
  intro n_G e_G Λ _ f U_G prep hplain_p hplain_U hact hstate hout
  have hnear0 : (Stab.embedded (fun v => U_G (e_G (ι (e.symm v)))) prep).Near
      (Stab.regular e) (hv.setup.barHom.range.comap ι) 0 :=
    near_embedded_restrict_hom e_G e ι hact hstate hout hhides_G.within
  obtain ⟨happ, K, hlaw, hfind⟩ :=
    hstab (hv.setup.barHom.range.comap ι) (fun v => U_G (e_G (ι (e.symm v)))) prep 0
      hplain_p (fun _ => hplain_U _) hnear0
  refine ⟨hnear0, happ, K, hlaw, ?_⟩
  simpa only [mul_zero, add_zero] using hfind

end Part3WithinNearZeroAndStores

/-! ## Part 4: Formal Algebraic Obstruction on `L_K = Λ_{A, t}` & Complete Unconditional E1 Summary -/

section Part4E1ObstructionAndSummary

/-- Helper: every vector in `mlkemQarySubmodule A` has integer coordinates. -/
private lemma mlkemQarySubmodule_coord_isInt {d m : ℕ}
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

/-- **Critical Mathematical Honesty Theorem (Formal Lean Counterexample to Direct E1 Extraction on `Λ_{A, t}`)**:
For EVERY `1 ≤ d` (including all three NIST ML-KEM ranks `d ∈ {2, 3, 4}`) and EVERY public matrix
`A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329)`:
let `s = 0`, `e = (1, 0, …, 0)` (an ultra-short valid ML-KEM secret with `‖(s, e)‖² = 1`),
`t = MLWE.sample A s e`, `q = mlkemKannanGenQuery A t`, and `v = mlkemKannanSecretVec s e`
(`p01CoordVec v ∈ q.L`, `‖v‖² = 2`).
Then there exists **NO** orthogonal lattice-preserving projection `p ∈ Pair.BB q.S q.L q.L`
(and hence NO `p ∈ Pair.BBE q.S q.L q.L (Pair.endStr q.Ω)`) that fixes `p01CoordVec v` and maps
`q.L` into the `R_ℚ`-span (or `ℚ`-span) of `v`!

**Proof idea**: The vector `w = 3329 · e_{(Sum.inr 0, 0)} = qaryBasis 3329 (mlkemBlockMatrix _) 0`
belongs to `q.L`, satisfies `⟨w, v⟩ = 3329`, and if `p *ᵥ w = α • v` (`α : Negacyclic ℚ 256`)
then `p *ᵥ w ∈ q.L ⊆ ℤ^r` forces `α₀ = k ∈ ℤ`, giving the parity contradiction
`3329 = ⟨w, v⟩ = ⟨w, pᵀ *ᵥ v⟩ = ⟨p *ᵥ w, v⟩ = ⟨α • v, v⟩ = 2 * k` (`2 ∤ 3329`).

**Consequence for E1**:
`R · v` is NOT an orthogonal summand of `Λ_{A, t}`. Therefore, running `MLKEMUnitaryGroup`
stabilizer recovery on `mlkemKannanGenQuery A t` — which outputs `Pair.SplitAll 1 Λ_{A, t} Λ_{A, t} Ω`
(atoms of `BBE 1 Λ_{A, t} Λ_{A, t} Ω`) — **cannot** directly yield a rank-1 secret projector or
recover `(s, e)` from `Λ_{A, t}` alone. To answer `MLWE.listDecode`'s `filtAns` queries
(`IsDecodingQuery 256 (2 * d) J`), `P01` instead runs `Sharp/Circuit/Decoder.lean` (`unitsQuery R J_j χ_j`,
with `Ω = []`, `S = ratM J_j ≠ 1`, `L = dualLat J_j ≠ N`) across `Exact/Find.lean`'s mod-`𝔭`
modifications `U_S` of the Hermitian lattice `U`. -/
theorem mlkemKannan_secret_not_orth_summand {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329)) :
    let s : Fin d → Negacyclic ℤ 256 := fun _ => 0
    let e : Fin d → Negacyclic ℤ 256 := fun j => if j = ⟨0, hd⟩ then 1 else 0
    let t := MLWE.sample A s e
    let q := mlkemKannanGenQuery A t
    let v := mlkemKannanSecretVec s e
    QL.MLWE.IsSolution A t s e ∧
    p01CoordVec v ∈ q.L ∧
    ¬ ∃ p ∈ Pair.BB q.S q.L q.L,
        p *ᵥ p01CoordVec v = p01CoordVec v ∧
        ∀ w ∈ q.L, ∃ α : Negacyclic ℚ 256,
          p *ᵥ w = fun c =>
            Negacyclic.coefficients (α * Negacyclic.map (Int.castRingHom ℚ) (v c.1)) c.2 := by
  intro s e t q v
  have hsol : QL.MLWE.IsSolution A t s e := rfl
  have hv_mem : p01CoordVec v ∈ q.L := (mlkemKannan_secret_mem_and_recovers A t s e hsol).2.1
  refine ⟨hsol, hv_mem, ?_⟩
  rintro ⟨p, hpBB, hpv, hproj⟩
  -- Construct `w = qaryBasis 3329 (mlkemBlockMatrix (mlkemAugMatrix A t)) ⟨0, _⟩ ∈ q.L`
  have hm0 : 0 < d * 256 := by omega
  let idx0 : Fin (d * 256 + (d + 1) * 256) := ⟨0, by omega⟩
  let w : ModCoord (d + 1) d 256 → ℚ := qaryBasis 3329 (mlkemBlockMatrix (mlkemAugMatrix A t)) idx0
  have hw_mem : w ∈ q.L := Submodule.subset_span ⟨idx0, rfl⟩
  -- `finProdFinEquiv.symm ⟨0, hm0⟩ = (⟨0, hd⟩, 0)`
  have hfin0 : finProdFinEquiv.symm (⟨0, hm0⟩ : Fin (d * 256)) = (⟨0, hd⟩, (0 : Fin 256)) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [finProdFinEquiv]
  -- Explicit formula for `w`
  have hw_apply : ∀ c : ModCoord (d + 1) d 256,
      w c = if c = (Sum.inr ⟨0, hd⟩, (0 : Fin 256)) then (3329 : ℚ) else 0 := by
    rintro ⟨a, b⟩
    simp only [w, qaryBasis, idx0, hm0, ↓reduceDIte, hfin0]
    cases a with
    | inl i => simp
    | inr j =>
      by_cases hjb : (j, b) = (⟨0, hd⟩, (0 : Fin 256))
      · rcases Prod.mk.inj hjb with ⟨rfl, rfl⟩
        simp
      · have hne : ((Sum.inr j : Fin (d + 1) ⊕ Fin d), b) ≠ ((Sum.inr ⟨0, hd⟩ : Fin (d + 1) ⊕ Fin d), (0 : Fin 256)) := by
          intro h
          have h1 := congr_arg Prod.fst h
          have h2 := congr_arg Prod.snd h
          exact hjb (Prod.ext (Sum.inr.inj h1) h2)
        simp [hjb, hne]
  -- Explicit formula for `p01CoordVec v`
  have hv_apply : ∀ c : ModCoord (d + 1) d 256,
      p01CoordVec v c =
        if c = (Sum.inl (Fin.last d), (0 : Fin 256)) ∨ c = (Sum.inr ⟨0, hd⟩, (0 : Fin 256))
        then (1 : ℚ) else 0 := by
    have hcoeff1 : ∀ k : Fin 256, Negacyclic.coefficients (1 : Negacyclic ℤ 256) k = if k = 0 then 1 else 0 := by
      intro k
      have : NeZero (256 : ℕ) := ⟨by decide⟩
      by_cases hk : k = 0
      · subst hk; simp [Negacyclic.coefficients_one]
      · simp [Negacyclic.coefficients_one, hk]
    rintro ⟨a, b⟩
    simp only [p01CoordVec, v, mlkemKannanSecretVec]
    cases a with
    | inl i =>
      simp only [Sum.elim_inl]
      by_cases hi : i.1 < d
      · have hne : i ≠ Fin.last d := fun h => by rw [h] at hi; exact lt_irrefl d hi
        simp [hi, s, hne]
      · have hieq : i = Fin.last d := Fin.ext (by dsimp [Fin.last]; omega)
        subst hieq
        simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, hcoeff1 b,
          Prod.mk.injEq, true_and, reduceCtorEq, false_and, or_false]
        split_ifs <;> simp
    | inr j =>
      simp only [Sum.elim_inr, e]
      by_cases hj : j = ⟨0, hd⟩
      · subst hj
        simp only [↓reduceIte, hcoeff1 b, Prod.mk.injEq, reduceCtorEq, false_and,
          true_and, false_or]
        split_ifs <;> simp
      · simp [hj]
  -- Apply `hproj` to `w ∈ q.L`
  obtain ⟨α, hα⟩ := hproj w hw_mem
  -- Extract `pᵀ = p` and `p *ᵥ w ∈ q.L` from `hpBB : p ∈ Pair.BB q.S q.L q.L`
  have hp_symm : pᵀ = p := by
    have h := hpBB.2.1
    change pᵀ * (1 : Matrix _ _ ℚ) = (1 : Matrix _ _ ℚ) * p at h
    simpa using h
  have hpw_mem : p *ᵥ w ∈ q.L := hpBB.2.2 w hw_mem
  -- From `(p *ᵥ w) (Sum.inl (Fin.last d), 0) ∈ ℤ`, deduce `α.coefficients 0 = (k : ℚ)`
  obtain ⟨k, hk⟩ := mlkemQarySubmodule_coord_isInt (mlkemAugMatrix A t) hpw_mem
    (Sum.inl (Fin.last d), (0 : Fin 256))
  have hv_last : v (Sum.inl (Fin.last d)) = 1 := by
    simp [v, mlkemKannanSecretVec]
  have hv_inr0 : v (Sum.inr ⟨0, hd⟩) = 1 := by
    simp [v, mlkemKannanSecretVec, e]
  have hα0 : Negacyclic.coefficients α 0 = (k : ℚ) := by
    have h := congr_fun hα (Sum.inl (Fin.last d), (0 : Fin 256))
    rw [hv_last, map_one, mul_one] at h
    exact h.symm.trans hk
  -- Compute `dotProduct (p *ᵥ w) (p01CoordVec v)` in two ways!
  have hdot1 : dotProduct (p *ᵥ w) (p01CoordVec v) = (3329 : ℚ) := by
    calc dotProduct (p *ᵥ w) (p01CoordVec v)
        = dotProduct w (pᵀ *ᵥ p01CoordVec v) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = dotProduct w (p *ᵥ p01CoordVec v) := by rw [hp_symm]
      _ = dotProduct w (p01CoordVec v) := by rw [hpv]
      _ = ∑ c : ModCoord (d + 1) d 256, w c * p01CoordVec v c := rfl
      _ = w (Sum.inr ⟨0, hd⟩, (0 : Fin 256)) * p01CoordVec v (Sum.inr ⟨0, hd⟩, (0 : Fin 256)) := by
            rw [Finset.sum_eq_single (Sum.inr ⟨0, hd⟩, (0 : Fin 256))]
            · intro c _ hc; rw [hw_apply c, ite_eq_right_iff.2 (fun h => absurd h hc), zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = (3329 : ℚ) := by
            rw [hw_apply, hv_apply]
            simp
  have hdot2 : dotProduct (p *ᵥ w) (p01CoordVec v) = 2 * (k : ℚ) := by
    let c₁ : ModCoord (d + 1) d 256 := (Sum.inl (Fin.last d), (0 : Fin 256))
    let c₂ : ModCoord (d + 1) d 256 := (Sum.inr ⟨0, hd⟩, (0 : Fin 256))
    have hne_pts : c₁ ≠ c₂ := fun h => by
      have h1 := congr_arg Prod.fst h
      simp [c₁, c₂] at h1
    have hsum : dotProduct (p *ᵥ w) (p01CoordVec v) = (p *ᵥ w) c₁ * 1 + (p *ᵥ w) c₂ * 1 := by
      change ∑ c : ModCoord (d + 1) d 256, (p *ᵥ w) c * p01CoordVec v c = _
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
    simp only [hv_last, hv_inr0, map_one, mul_one, hα0]
    ring
  have hEqQ : (2 * k : ℚ) = (3329 : ℚ) := by
    have := hdot2.symm.trans hdot1
    exact_mod_cast this
  have hEqZ : 2 * k = 3329 := by exact_mod_cast hEqQ
  omega

set_option maxHeartbeats 800000 in
/-- **Complete Unconditional E1 Summary Across Unitary Recovery & `P01` Decoding Architecture**:
Packages every component of the E1 pipeline that holds unconditionally in Lean 4:
1. **Unitary `Splits` on `mlkemKannanGenQuery A t`**: concrete Theorem 32.16 unitary stabilizer
   circuit achieving `Pair.SplitAll` with probability `≥ 7/8` (`prepCount < 2^166 / 2^180 / 2^190`,
   via `mlkemKannan_unitary_concrete_splits`).
2. **Decoding-query `UnitsData.spec` → `UnitsAll`**: any decoding query with `UnitsData` yields
   `UnitsAll` with probability `≥ 3/4` (`mlkem3329_unitsData_splits_recovers_summands`).
3. **Decoding `Sure filtAns` → `(s, e)` with `≤ 1/16` bad keys** across all three NIST FIPS 203
   ML-KEM parameter sets (`mlkem3329_all_params_bad_key_fraction_le_one_sixteenth`).
4. **Closed `Minimal.QuantumProgram` (`queries = 0`)** solving `Minimal.MLKEMLike.keyRecovery p 256 3329`
   on all but at most `1/16 ≤ 1/8` of keys for all three NIST ML-KEM parameter sets
   (`lrr26_sharpened_mlkem_key_recovery_with_uses`). -/
theorem mlkem3329_e1_unitary_and_decoding_summary [Extra.Had] :
    (∀ (d : ℕ) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
      (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
      (t : Fin d → NegacyclicMod 256 3329),
      let q := mlkemKannanGenQuery A t
      ∃ (n_U : ℕ) (e : MLKEMUnitaryGroup (d + 1 + d) 256 15 ≃ F2.V n_U)
        (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup (d + 1 + d) 256 15)
        (Λ : Type) (_ : Enc Λ) (U_K : Action (F2.V n_U) Λ) (prep : Staged Unit Λ),
        Stab.prepCount 14 μ 1 < (if d = 2 then 2 ^ 166 else if d = 3 then 2 ^ 180 else 2 ^ 190) ∧
        ∃ K, ((Stab.Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).HasLaw K ∧
          let K_split := K.map fun L =>
            Pair.splitOut q.L (q.partTwo (L.map (fun b => unitaryLiftMatrix d (e.symm b))))
          (7 / 8 : ℝ) ≤ K_split.prob {S | Pair.SplitAll q.S q.L q.N (Pair.endStr q.Ω) S} ∧
          Pair.Splits q.S q.L q.N (Pair.endStr q.Ω) K_split) ∧
    (haveI : NeZero 3329 := ⟨by decide⟩
     (ForAllButFraction (1 / 16 : ℝ) fun key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329 =>
       (MLWE.listDecode (matrixOf key.A) (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e))
         1 (105 / 100) (12 / 25)).Sure filtAns (MLWE.Contains (105 / 100 : ℚ) (polys key.s, polys key.e))) ∧
     (ForAllButFraction (1 / 16 : ℝ) fun key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329 =>
       (MLWE.listDecode (matrixOf key.A) (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e))
         1 (105 / 100) (3 / 10)).Sure filtAns (MLWE.Contains (105 / 100 : ℚ) (polys key.s, polys key.e))) ∧
     (ForAllButFraction (1 / 16 : ℝ) fun key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329 =>
       (MLWE.listDecode (matrixOf key.A) (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e))
         1 (105 / 100) (11 / 40)).Sure filtAns (MLWE.Contains (105 / 100 : ℚ) (polys key.s, polys key.e)))) ∧
    (∃ (program : Minimal.QuantumProgram) (c : ℕ),
      ∀ p ∈ Minimal.MLKEMLike.parameterSets,
        program.Uses (Minimal.MLKEMLike.keyRecovery p 256 3329).ar.withCoin [256, p.rank]
          { time := 2 ^ (c * (256 : ℕ).log2 ^ 2), qubits := 2 ^ (c * (256 : ℕ).log2 ^ 2),
            space := 2 ^ (c * (256 : ℕ).log2 ^ 2), queries := 0 } Option.isSome ∧
        program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery p 256 3329)
          (told := [256, p.rank]) (time := 2 ^ (c * (256 : ℕ).log2 ^ 2))
          (fraction := (1 / 16 : ℝ))) := by
  refine ⟨fun d hd2 hd4 A t => ?_, mlkem3329_all_params_bad_key_fraction_le_one_sixteenth, ?_⟩
  · obtain ⟨n_U, e, μ, φ, Λ, hEnc, U_K, prep, hbound, -, K, hlaw, h78, hsp⟩ :=
      mlkemKannan_unitary_concrete_splits hd2 hd4 A t
    exact ⟨n_U, e, μ, φ, Λ, hEnc, U_K, prep, hbound, K, hlaw, h78, hsp⟩
  · obtain ⟨prog, c, hprog⟩ := lrr26_sharpened_mlkem_key_recovery_with_uses
    refine ⟨prog, c, fun p hp => ?_⟩
    have hprime : Nat.Prime 3329 := by norm_num
    have hq_mem : 3329 ∈ Set.Icc (13 * 256) (2 ^ 256) := by
      refine ⟨by norm_num, ?_⟩
      calc (3329 : ℕ) ≤ 2 ^ 12 := by norm_num
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right two_pos (by norm_num)
    have hpow2 : (256 : ℕ).isPowerOfTwo := by decide
    have h := hprog p hp 256 (by norm_num) hpow2 3329 hq_mem hprime
    have hfrac : (2 : ℝ) ^ (-((256 : ℕ) : ℝ) / 2 ^ 6) = (1 / 16 : ℝ) := by norm_num
    rw [hfrac] at h
    exact h

end Part4E1ObstructionAndSummary

end QL.MLKEMn256
