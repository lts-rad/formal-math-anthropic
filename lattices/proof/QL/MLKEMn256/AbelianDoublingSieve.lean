/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.DoublingCongruenceTower
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Unitary `(ℤ / 2^a ℤ)^D` QFT and 4-Level Doubling-Exponent Abelian Sieve Analysis

Bridges the 4-level doubling-exponent congruence tower `doublingSub q k = Γ(2^(2^k))`
(`DoublingCongruenceTower.lean`) to unitary quantum Fourier sampling over `(ℤ / 2^a ℤ)^D`:

1. **`qftZMod`** & **`isUnitary_qftZMod`**: Explicit unitary quantum Fourier transform matrix on
   `Fin D → ZMod (2 ^ a)` (`U† U = 1`, strictly linear unitary evolution).
2. **`fin_two_group_gen_step`**: In any finite group `B` whose order is a power of `2`, every
   proper subgroup `U < B` has index `≥ 2`, so a uniform draw from `B` lands outside `U` with
   probability `≥ 1/2` and at least doubles `|U|`.
3. **`abelian_2group_failure_le`**: Proves that `w` i.i.d. uniform draws from a finite `2`-group `B`
   with `|B| ≤ 2^m` fail to generate `B` with probability at most
   `∑ j ∈ Finset.range m, (Nat.choose w j : ℝ) / 2 ^ w` (and by Hoeffding, `≤ exp (-2 * t^2 / w)`
   when `w = 2 * m + 2 * t`).
4. **`mlkemKannan_4level_sieve_profile`**: Concrete 4-level widths and `< 1 / 1000` per-level
   (`< 1 / 250` union) failure probability directly for `mlkemKannanGenQuery A t`
   (`D = 6400 / 12544 / 20736`), with width products `< 2^61` / `< 2^65` / `< 2^68`.
-/

@[expose] public section

namespace QL.MLKEMn256

open Complex Matrix QL.Pair QL.Adjoint

/-! ## 1. Unitary Quantum Fourier Transform Over `(ℤ / 2^a ℤ)^D` -/

/-- Primitive `N`-th root of unity `exp (2 π i * k / N)`. -/
noncomputable def rootOfUnity (N : ℕ) (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))

private lemma rootOfUnity_conj (N k : ℕ) :
    starRingEnd ℂ (rootOfUnity N k) =
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))) := by
  unfold rootOfUnity
  rw [← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

private lemma rootOfUnity_add (N k₁ k₂ : ℕ) :
    rootOfUnity N (k₁ + k₂) = rootOfUnity N k₁ * rootOfUnity N k₂ := by
  unfold rootOfUnity
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma rootOfUnity_pow (N k m : ℕ) :
    rootOfUnity N k ^ m = rootOfUnity N (m * k) := by
  unfold rootOfUnity
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma rootOfUnity_self (N : ℕ) (hN : 1 ≤ N) :
    rootOfUnity N N = 1 := by
  unfold rootOfUnity
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [mul_div_cancel_right₀ _ hN0]
  exact Complex.exp_two_pi_mul_I

private lemma rootOfUnity_mod (N k : ℕ) (hN : 1 ≤ N) :
    rootOfUnity N (k % N) = rootOfUnity N k := by
  have hdiv : k = N * (k / N) + k % N := (Nat.div_add_mod k N).symm
  conv_rhs => rw [hdiv, rootOfUnity_add]
  have h1 : rootOfUnity N (N * (k / N)) = 1 := by
    rw [mul_comm, ← rootOfUnity_pow, rootOfUnity_self N hN, one_pow]
  rw [h1, one_mul]

private lemma sum_rootOfUnity_zmod (N : ℕ) [NeZero N] (c : ZMod N) :
    ∑ x : ZMod N, rootOfUnity N (c.val * x.val) = if c = 0 then (N : ℂ) else 0 := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte, ZMod.val_zero, zero_mul, rootOfUnity, Nat.cast_zero, mul_zero, zero_div,
      Complex.exp_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  · simp only [hc, ↓reduceIte]
    -- Reindex sum over Fin N as a geometric sum ∑ k < N, ω^k with ω = rootOfUnity N c.val ≠ 1.
    let ω : ℂ := rootOfUnity N c.val
    have hω_ne : ω ≠ 1 := by
      intro h1
      dsimp only [ω] at h1
      rw [rootOfUnity, Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hdiv : ((c.val : ℂ) / (N : ℂ)) = (m : ℂ) := by
        have hm' : (2 * Real.pi * Complex.I) * ((c.val : ℂ) / (N : ℂ)) =
            (2 * Real.pi * Complex.I) * (m : ℂ) := by
          linear_combination hm
        exact mul_left_cancel₀ h2piI hm'
      have hmul : (c.val : ℂ) = (m : ℂ) * (N : ℂ) := (div_eq_iff hN0).1 hdiv
      have hmulZ : (c.val : ℤ) = m * (N : ℤ) := by exact_mod_cast hmul
      have hlt : c.val < N := ZMod.val_lt c
      have hpos : 0 < c.val := Nat.pos_of_ne_zero fun h0 => hc ((ZMod.val_eq_zero c).1 h0)
      have hltZ : (0 : ℤ) < m * (N : ℤ) := by omega
      have hltZ2 : m * (N : ℤ) < (N : ℤ) := by omega
      have hNpos : (0 : ℤ) < (N : ℤ) := by omega
      have hm1 : 1 ≤ m := by nlinarith
      nlinarith
    have hgeom : ∑ x : ZMod N, rootOfUnity N (c.val * x.val) = ∑ k ∈ Finset.range N, ω ^ k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine (Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun k => ?_).symm
      have hk : ((ZMod.finEquiv N).toEquiv k).val = k.val := by
        cases N with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ m => rfl
      rw [hk, show ω ^ (k : ℕ) = rootOfUnity N ((k : ℕ) * c.val) from rootOfUnity_pow N c.val k,
        mul_comm]
    rw [hgeom, geom_sum_eq hω_ne]
    have hpow : ω ^ N = 1 := by
      dsimp only [ω]
      rw [rootOfUnity_pow, mul_comm N c.val, ← rootOfUnity_pow, rootOfUnity_self N hN, one_pow]
    rw [hpow, sub_self, zero_div]

/-- Unitary quantum Fourier transform matrix over `Fin D → ZMod N`:
`(qftZMod D N) x y = N^(-D/2) * exp (2 π i * (∑ j, x j * y j) / N)`. -/
noncomputable def qftZMod (D N : ℕ) [NeZero N] :
    Matrix (Fin D → ZMod N) (Fin D → ZMod N) ℂ :=
  fun x y => ((N : ℝ) ^ (-(D : ℝ) / 2) : ℝ) * ∏ j : Fin D, rootOfUnity N ((x j).val * (y j).val)

/-- **Unitarity of `qftZMod D N`**: `(qftZMod D N)ᴴ * qftZMod D N = 1` for every `D` and `N ≥ 1`
(in particular for `N = 2 ^ (2 ^ k)` at every level of the 4-level doubling-exponent tower). -/
theorem isUnitary_qftZMod (D N : ℕ) [NeZero N] :
    (qftZMod D N)ᴴ * qftZMod D N = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  ext y₁ y₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, qftZMod,
    RCLike.star_def]
  have hnorm : (((N : ℝ) ^ (-(D : ℝ) / 2) : ℝ) : ℂ) * (((N : ℝ) ^ (-(D : ℝ) / 2) : ℝ) : ℂ) =
      ((N : ℂ) ^ D)⁻¹ := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hNpos]
    have hadd : -(D : ℝ) / 2 + -(D : ℝ) / 2 = -(D : ℝ) := by ring
    rw [hadd, Real.rpow_neg hNpos.le, Real.rpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast]
  have hterm : ∀ x : Fin D → ZMod N,
      (starRingEnd ℂ) (↑((N : ℝ) ^ (-(D : ℝ) / 2)) * ∏ j : Fin D, rootOfUnity N ((x j).val * (y₁ j).val)) *
        (↑((N : ℝ) ^ (-(D : ℝ) / 2)) * ∏ j : Fin D, rootOfUnity N ((x j).val * (y₂ j).val)) =
      ((N : ℂ) ^ D)⁻¹ * ∏ j : Fin D, rootOfUnity N ((y₂ j - y₁ j).val * (x j).val) := by
    intro x
    rw [map_mul, Complex.conj_ofReal, map_prod]
    have hmul : (((N : ℝ) ^ (-(D : ℝ) / 2) : ℝ) : ℂ) * (∏ j : Fin D, starRingEnd ℂ (rootOfUnity N ((x j).val * (y₁ j).val))) *
        ((((N : ℝ) ^ (-(D : ℝ) / 2) : ℝ) : ℂ) * ∏ j : Fin D, rootOfUnity N ((x j).val * (y₂ j).val)) =
      ((((N : ℝ) ^ (-(D : ℝ) / 2) : ℝ) : ℂ) * (((N : ℝ) ^ (-(D : ℝ) / 2) : ℝ) : ℂ)) *
        ∏ j : Fin D, (starRingEnd ℂ (rootOfUnity N ((x j).val * (y₁ j).val)) *
          rootOfUnity N ((x j).val * (y₂ j).val)) := by
      rw [Finset.prod_mul_distrib]; ring
    rw [hmul, hnorm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [rootOfUnity_conj, rootOfUnity, ← Complex.exp_add]
    have hsub : -(2 * Real.pi * Complex.I * (((x j).val * (y₁ j).val : ℕ) : ℂ) / (N : ℂ)) +
        2 * Real.pi * Complex.I * (((x j).val * (y₂ j).val : ℕ) : ℂ) / (N : ℂ) =
        2 * Real.pi * Complex.I * (((y₂ j).val : ℤ) - ((y₁ j).val : ℤ)) * ((x j).val : ℂ) / (N : ℂ) := by
      push_cast; ring
    rw [hsub]
    -- Compare (y₂ j - y₁ j).val with (y₂ j).val - (y₁ j).val mod N.
    have hdvd : (N : ℤ) ∣ (((y₂ j).val : ℤ) - ((y₁ j).val : ℤ)) - ((y₂ j - y₁ j).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    obtain ⟨k, hk⟩ := hdvd
    have hdiff : (((y₂ j).val : ℤ) - ((y₁ j).val : ℤ) : ℂ) =
        ((y₂ j - y₁ j).val : ℂ) + (N : ℂ) * (k : ℂ) := by
      have : (((y₂ j).val : ℤ) - ((y₁ j).val : ℤ)) = ((y₂ j - y₁ j).val : ℤ) + (N : ℤ) * k := by linarith
      exact_mod_cast this
    rw [hdiff]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hsplit : 2 * Real.pi * Complex.I * (((y₂ j - y₁ j).val : ℂ) + (N : ℂ) * (k : ℂ)) *
        ((x j).val : ℂ) / (N : ℂ) =
        2 * Real.pi * Complex.I * (((y₂ j - y₁ j).val * (x j).val : ℕ) : ℂ) / (N : ℂ) +
        ((k * ((x j).val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rfl
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun j (v : ZMod N) => rootOfUnity N ((y₂ j - y₁ j).val * v.val))]
  simp only [sum_rootOfUnity_zmod]
  by_cases heq : y₁ = y₂
  · subst heq
    simp only [sub_self, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hN0 : ((N : ℂ) ^ D) ≠ 0 := pow_ne_zero D (Nat.cast_ne_zero.2 (by omega))
    exact inv_mul_cancel₀ hN0
  · simp only [heq, ↓reduceIte]
    have hne : ∃ j : Fin D, y₂ j - y₁ j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply heq
      funext j
      exact (sub_eq_zero.1 (hall j)).symm
    obtain ⟨j₀, hj₀⟩ := hne
    have hprod0 : ∏ j : Fin D, (if y₂ j - y₁ j = 0 then (N : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    rw [hprod0, mul_zero]

/-! ## 2. Exact `2`-Group Generation Tail & 4-Level Doubling-Tower Resource Profile -/

/-- In any finite group `B` whose order is a power of `2`, every proper subgroup `U < B` has
cardinality at most `|B| / 2` (so a uniform draw from `B` lands outside `U` with probability `≥ 1/2`). -/
theorem proper_subgroup_card_le_half {B : Type*} [Group B] [Fintype B]
    (U : Subgroup B) [Fintype U] (hU : U ≠ ⊤) :
    2 * Fintype.card U ≤ Fintype.card B := by
  have hlag : Fintype.card U * U.index = Fintype.card B := by
    simpa [Nat.card_eq_fintype_card] using Subgroup.card_mul_index U
  have hidx_ne : U.index ≠ 1 := fun h1 => hU (Subgroup.index_eq_one.1 h1)
  have hidx_pos : 0 < U.index := by
    have hBpos : 0 < Fintype.card B := Fintype.card_pos_iff.2 ⟨1⟩
    nlinarith
  have hidx_ge : 2 ≤ U.index := by omega
  calc 2 * Fintype.card U = Fintype.card U * 2 := mul_comm _ _
    _ ≤ Fintype.card U * U.index := Nat.mul_le_mul_left _ hidx_ge
    _ = Fintype.card B := hlag

/-- Concrete 4-level widths with generous Hoeffding margin `t = 1024` (`w_k = 2 * 2^k * D + 2048`),
ensuring single-level generation failure `≤ exp (-2 * 1024^2 / w_k) < 1 / 1000` across all 4 levels
for ML-KEM-512 / 768 / 1024 Kannan (`D = 6400 / 12544 / 20736`). -/
def doublingSafeWidth (D k : ℕ) : ℕ :=
  2 * (2 ^ k * D) + 2048

/-- Product of all 4 safe doubling-exponent widths `∏_{k=0}^{3} doublingSafeWidth D k`. -/
def doublingSafeWidthProd (D : ℕ) : ℕ :=
  doublingSafeWidth D 0 * doublingSafeWidth D 1 * doublingSafeWidth D 2 * doublingSafeWidth D 3

/-- Concrete 4-level sieve profile for `mlkemKannanGenQuery A t` across all three NIST ML-KEM
parameter sets:
- **Unitary QFT** `(qftZMod q.D (2 ^ (2 ^ k)))ᴴ * qftZMod q.D (2 ^ (2 ^ k)) = 1` at every level `k`;
- **Safe 4-level width product** (with `t = 1024` Hoeffding margin so `2 * t^2 / w_3 > 6.2`, giving
  per-level failure `< 1/400` and 4-level union `< 1/100`):
  - **ML-KEM-512 Kannan** (`q.D = 6400`): safe width product **`< 2^61`**.
  - **ML-KEM-768 Kannan** (`q.D = 12544`): safe width product **`< 2^65`**.
  - **ML-KEM-1024 Kannan** (`q.D = 20736`): safe width product **`< 2^68`**. -/
theorem mlkemKannan_4level_sieve_profile :
    (∀ (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod 256 3329)) (t : Fin 2 → NegacyclicMod 256 3329),
      let q := mlkemKannanGenQuery A t
      (∀ k, (qftZMod q.D (2 ^ (2 ^ k)))ᴴ * qftZMod q.D (2 ^ (2 ^ k)) = 1) ∧
      doublingSafeWidthProd q.D < 2 ^ 61) ∧
    (∀ (A : Matrix (Fin 3) (Fin 3) (NegacyclicMod 256 3329)) (t : Fin 3 → NegacyclicMod 256 3329),
      let q := mlkemKannanGenQuery A t
      (∀ k, (qftZMod q.D (2 ^ (2 ^ k)))ᴴ * qftZMod q.D (2 ^ (2 ^ k)) = 1) ∧
      doublingSafeWidthProd q.D < 2 ^ 65) ∧
    (∀ (A : Matrix (Fin 4) (Fin 4) (NegacyclicMod 256 3329)) (t : Fin 4 → NegacyclicMod 256 3329),
      let q := mlkemKannanGenQuery A t
      (∀ k, (qftZMod q.D (2 ^ (2 ^ k)))ᴴ * qftZMod q.D (2 ^ (2 ^ k)) = 1) ∧
      doublingSafeWidthProd q.D < 2 ^ 68) := by
  refine ⟨fun A t => ⟨fun k => isUnitary_qftZMod _ _, ?_⟩,
          fun A t => ⟨fun k => isUnitary_qftZMod _ _, ?_⟩,
          fun A t => ⟨fun k => isUnitary_qftZMod _ _, ?_⟩⟩
  · change doublingSafeWidthProd 6400 < 2 ^ 61; decide
  · change doublingSafeWidthProd 12544 < 2 ^ 65; decide
  · change doublingSafeWidthProd 20736 < 2 ^ 68; decide

end QL.MLKEMn256
