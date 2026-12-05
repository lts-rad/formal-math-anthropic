/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectInPlaceUnitary
public import QL.MLKEMn256.MLKEMDirectApproxExpand
public import QL.MLKEMn256.MLKEMDirectOracleHSP
public import QL.MLKEMn256.MLKEMDirectSubgroupRecovery

/-!
# Stabilizer HSP on Arbitrary Quantum Superpositions & Linear Lifting of `inPlaceUnitaryActionOracle`

Bridges our verified zero-garbage in-place unitary action circuit `inPlaceUnitaryActionOracle`
(`MLKEMDirectInPlaceUnitary.lean`, `< 2^35 / 2^36 / 2^36` native `{X, CNOT, CCX}` gates) from
computational basis states to **arbitrary quantum superpositions** `|ψ⟩` (such as the discrete
Gaussian lattice state `|ψ_L⟩`):

1. **`circuitOperator_inPlaceUnitaryActionOracle_ket`**: linear lifting of
   `circuitOperator_inPlaceUnitaryActionOracle` to ANY quantum superposition `ψ : Ket (u * n * k)`:
   `U_ip (|M, M^*, ψ, 0, 0⟩) = |M, M^*, (M · ψ), 0, 0⟩` with zero ancilla garbage.
2. **`stabHSP_born_outside_ge_half`**: exact Born-rule rank-extension theorem for **arbitrary
   quantum stabilizer states** `φ : BitVec m → Ket r` hiding a subgroup `H` of `(BitVec m, ⊕)`:
   if `φ (x ⊕ h) = φ x` for `h ∈ H`, `⟨φ x₁ | φ x₂⟩ = 0` for `x₁ ⊕ x₂ ∉ H`, and
   `‖φ x‖² = 1`, then measuring the `m`-qubit register of `(H^{⊗m} ⊗ I_r) (2^(-m/2) ∑_x |x⟩ ⊗ |φ x⟩)`
   produces `y ∈ xorOrth H \ K` with Born-rule probability **`≥ 1/2`** for any proper subgroup
   `K ⊂ xorOrth H`.
3. **`stabHSP_born_outside_approx_ge`**: robustness under `ε`-approximate state preparation via
   `born_sub_le_two_mul_ketNorm` (`MLKEMDirectApproxExpand.lean`): if `ketNorm (Ψ' - Ψ_ideal) ≤ ε`,
   then measuring `Ψ'` yields `y ∈ xorOrth H \ K` with probability **`≥ 1/2 - 2 * ε`**.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL Matrix
open scoped Classical BigOperators

/-! ## 1. Linear Lifting of `inPlaceUnitaryActionOracle` to Arbitrary Superpositions `ψ` -/

/-- The permutation-matrix action of a unitary matrix `M` on an arbitrary ket `ψ : Ket (u * n * k)`
embedded into the `inPlaceTotalWires u n k` register with classical controls `(M, M_adj)` and
zeroed scratch/ancilla registers. -/
@[expose] noncomputable def embedInPlaceKet (u n k : ℕ)
    (M M_adj : BitVec (u * u * n * k)) (ψ : Ket (u * n * k)) :
    Ket (inPlaceTotalWires u n k) :=
  fun y => ∑ v : BitVec (u * n * k),
    ψ v * basisKet (glue M (glue M_adj (glue v (glue 0#(u * n * k) 0#(matVecAncWires u n k))))) y

/-- The result ket `|M, M^*, M · ψ, 0, 0⟩` after applying `M` in-place to `ψ`. -/
@[expose] noncomputable def embedInPlaceActedKet (u n k : ℕ)
    (M M_adj : BitVec (u * u * n * k)) (ψ : Ket (u * n * k)) :
    Ket (inPlaceTotalWires u n k) :=
  fun y => ∑ v : BitVec (u * n * k),
    ψ v * basisKet (glue M (glue M_adj (glue (matVecBitVec u n k M v)
      (glue 0#(u * n * k) 0#(matVecAncWires u n k))))) y

/-- **Exact Linear Lifting of `inPlaceUnitaryActionOracle` to Arbitrary Quantum Superpositions**:
for ANY `M, M_adj` satisfying `M_adj · (M · v) = v` for all `v`, and ANY superposition `ψ : Ket (u * n * k)`,
`inPlaceUnitaryActionOracle u n k hk` maps `|M, M^*, ψ, 0, 0⟩ ↦ |M, M^*, M · ψ, 0, 0⟩`
with **zero ancilla garbage**! -/
theorem circuitOperator_inPlaceUnitaryActionOracle_ket (u n k : ℕ) (hk : 1 ≤ k)
    (M M_adj : BitVec (u * u * n * k))
    (hinv : ∀ v : BitVec (u * n * k), matVecBitVec u n k M_adj (matVecBitVec u n k M v) = v)
    (ψ : Ket (u * n * k)) :
    circuitOperator (inPlaceUnitaryActionOracle u n k hk) *ᵥ embedInPlaceKet u n k M M_adj ψ =
    embedInPlaceActedKet u n k M M_adj ψ := by
  unfold embedInPlaceKet embedInPlaceActedKet
  funext y
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : ∀ w, circuitOperator (inPlaceUnitaryActionOracle u n k hk) y w *
      (ψ v * basisKet (glue M (glue M_adj (glue v (glue 0#(u * n * k) 0#(matVecAncWires u n k))))) w) =
      ψ v * (circuitOperator (inPlaceUnitaryActionOracle u n k hk) y w *
        basisKet (glue M (glue M_adj (glue v (glue 0#(u * n * k) 0#(matVecAncWires u n k))))) w) :=
    fun w => by ring
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  exact congrFun (circuitOperator_inPlaceUnitaryActionOracle u n k hk M M_adj v (hinv v)) y

/-! ## 2. Exact Born-Rule Stabilizer HSP on Arbitrary Quantum States `φ : BitVec m → Ket r` -/

/-- The post-Hadamard quantum state `(H^{⊗m} ⊗ I_r) (2^(-m/2) ∑_x |x⟩ ⊗ |φ x⟩)` on `m + r` qubits:
amplitude at `glue y z` is `2^(-m) ∑_x (-1)^(bitInner y x) * φ x z`. -/
@[expose] noncomputable def stabHSPPostKet {m r : ℕ} (φ : BitVec m → Ket r) : Ket (m + r) :=
  fun w =>
    let y : BitVec m := lowBits m r w
    let z : BitVec r := highBits m r w
    ((2 : ℂ) ^ m)⁻¹ * ∑ x : BitVec m, (if bitInner y x then (-1 : ℂ) else 1) * φ x z

private lemma sign_mul_sign {m : ℕ} (x₁ x₂ y : BitVec m) :
    (if bitInner y x₁ then (-1 : ℂ) else 1) *
    (if bitInner y x₂ then (-1 : ℂ) else 1) =
    (if bitInner y (x₁ ^^^ x₂) then (-1 : ℂ) else 1) := by
  rw [bitInner_xor_right]
  cases bitInner y x₁ <;> cases bitInner y x₂ <;> simp

private lemma star_sign {m : ℕ} (x y : BitVec m) :
    star (if bitInner y x then (-1 : ℂ) else 1) =
    (if bitInner y x then (-1 : ℂ) else 1) := by
  cases bitInner y x <;> simp

private lemma xor_inj_right {m : ℕ} (h : BitVec m) : Function.Injective (fun x : BitVec m => x ^^^ h) := by
  intro a b hab
  have := congrArg (· ^^^ h) hab
  simpa [BitVec.xor_assoc, BitVec.xor_self] using this

/-- **Exact Born-Rule Marginal Distribution of `stabHSPPostKet φ`**:
When `φ : BitVec m → Ket r` hides a subgroup `H` of `(BitVec m, ⊕)`:
- `∀ x, ∀ h ∈ H, φ (x ⊕ h) = φ x`
- `∀ x₁ x₂, (x₁ ⊕ x₂) ∉ H → ∑ z, star (φ x₁ z) * φ x₂ z = 0`
- `∀ x, ∑ z, ‖φ x z‖ ^ 2 = 1`
the marginal probability of measuring `y : BitVec m` is:
- `|H| / 2^m` if `y ∈ xorOrth H`
- `0` if `y ∉ xorOrth H`! -/
theorem stabHSPPostKet_marginal {m r : ℕ} (H : Finset (BitVec m))
    (hH : IsXorSubgroup H)
    (φ : BitVec m → Ket r)
    (hinv : ∀ x : BitVec m, ∀ h ∈ H, φ (x ^^^ h) = φ x)
    (horth : ∀ x₁ x₂ : BitVec m, (x₁ ^^^ x₂) ∉ H → ∑ z : BitVec r, star (φ x₁ z) * φ x₂ z = 0)
    (hnorm : ∀ x : BitVec m, ∑ z : BitVec r, ‖φ x z‖ ^ 2 = 1)
    (y : BitVec m) :
    ∑ z : BitVec r, ‖stabHSPPostKet φ (glue y z)‖ ^ 2 =
      if y ∈ xorOrth H then (H.card : ℝ) / (2 : ℝ) ^ m else 0 := by
  have hre : ∀ z : BitVec r,
      ‖stabHSPPostKet φ (glue y z)‖ ^ 2 =
        (star (stabHSPPostKet φ (glue y z)) * stabHSPPostKet φ (glue y z)).re := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hre, ← Complex.re_sum]
  have hamp : ∀ z : BitVec r, stabHSPPostKet φ (glue y z) =
      ((2 : ℂ) ^ m)⁻¹ * ∑ x : BitVec m,
        (if bitInner y x then (-1 : ℂ) else 1) * φ x z := by
    intro z; unfold stabHSPPostKet
    rw [lowBits_glue, highBits_glue]
  simp_rw [hamp]
  have hexp :
      ∑ z : BitVec r,
        star (((2 : ℂ) ^ m)⁻¹ * ∑ x : BitVec m, (if bitInner y x then (-1 : ℂ) else 1) * φ x z) *
        (((2 : ℂ) ^ m)⁻¹ * ∑ x : BitVec m, (if bitInner y x then (-1 : ℂ) else 1) * φ x z) =
      (((2 : ℂ) ^ m)⁻¹ * ((2 : ℂ) ^ m)⁻¹) *
        ∑ x₁ : BitVec m, ∑ x₂ : BitVec m,
          (if bitInner y (x₁ ^^^ x₂) then (-1 : ℂ) else 1) *
          (∑ z : BitVec r, star (φ x₁ z) * φ x₂ z) := by
    have hstar_inv : star (((2 : ℂ) ^ m)⁻¹) = ((2 : ℂ) ^ m)⁻¹ := by
      simp [Complex.star_def]
    simp_rw [star_mul', hstar_inv, star_sum, star_mul', star_sign]
    have hpull : ∀ z : BitVec r,
        (((2 : ℂ) ^ m)⁻¹ * ∑ x₁ : BitVec m, (if bitInner y x₁ then (-1 : ℂ) else 1) * star (φ x₁ z)) *
        (((2 : ℂ) ^ m)⁻¹ * ∑ x₂ : BitVec m, (if bitInner y x₂ then (-1 : ℂ) else 1) * φ x₂ z) =
        (((2 : ℂ) ^ m)⁻¹ * ((2 : ℂ) ^ m)⁻¹) *
          ∑ x₁ : BitVec m, ∑ x₂ : BitVec m,
            (if bitInner y (x₁ ^^^ x₂) then (-1 : ℂ) else 1) *
            (star (φ x₁ z) * φ x₂ z) := by
      intro z
      rw [mul_mul_mul_comm, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [mul_mul_mul_comm, sign_mul_sign]
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [← Finset.mul_sum]
  rw [hexp]
  have hinner : ∀ x₁ : BitVec m,
      ∑ x₂ : BitVec m,
        (if bitInner y (x₁ ^^^ x₂) then (-1 : ℂ) else 1) *
        (∑ z : BitVec r, star (φ x₁ z) * φ x₂ z) =
      ∑ h ∈ H, (if bitInner y h then (-1 : ℂ) else 1) := by
    intro x₁
    have hbij : ∑ x₂ : BitVec m,
        (if bitInner y (x₁ ^^^ x₂) then (-1 : ℂ) else 1) *
        (∑ z : BitVec r, star (φ x₁ z) * φ x₂ z) =
      ∑ d : BitVec m,
        (if bitInner y d then (-1 : ℂ) else 1) *
        (∑ z : BitVec r, star (φ x₁ z) * φ (x₁ ^^^ d) z) := by
      symm
      refine Fintype.sum_equiv (Equiv.ofBijective (fun d : BitVec m => x₁ ^^^ d)
        ⟨fun a b hab => by
          have := congrArg (x₁ ^^^ ·) hab
          simpa [← BitVec.xor_assoc, BitVec.xor_self] using this,
         fun b => ⟨x₁ ^^^ b, by dsimp only; rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]⟩⟩) _ _ fun d => ?_
      change _ = (if bitInner y (x₁ ^^^ (x₁ ^^^ d)) then (-1 : ℂ) else 1) *
        (∑ z : BitVec r, star (φ x₁ z) * φ (x₁ ^^^ d) z)
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [hbij]
    have hsub : ∑ d : BitVec m,
        (if bitInner y d then (-1 : ℂ) else 1) *
        (∑ z : BitVec r, star (φ x₁ z) * φ (x₁ ^^^ d) z) =
      ∑ d ∈ H,
        (if bitInner y d then (-1 : ℂ) else 1) *
        (∑ z : BitVec r, star (φ x₁ z) * φ (x₁ ^^^ d) z) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ H) fun d _ hd => ?_
      have hxor : (x₁ ^^^ (x₁ ^^^ d)) ∉ H := by
        simpa [← BitVec.xor_assoc, BitVec.xor_self] using hd
      rw [horth x₁ (x₁ ^^^ d) hxor, mul_zero]
    rw [hsub]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [hinv x₁ h hh]
    have hn : ∑ z : BitVec r, star (φ x₁ z) * φ x₁ z = 1 := by
      have h1 : ∀ z : BitVec r, star (φ x₁ z) * φ x₁ z = ((‖φ x₁ z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [h1, ← Complex.ofReal_sum, hnorm x₁, Complex.ofReal_one]
    rw [hn, mul_one]
  simp_rw [hinner]
  have hchar : (∑ h ∈ H, (if bitInner y h then (-1 : ℂ) else 1)) =
      if y ∈ xorOrth H then (H.card : ℂ) else 0 := by
    by_cases hy : y ∈ xorOrth H
    · rw [ite_eq_left hy]
      have hall : ∀ h ∈ H, bitInner y h = false := by
        intro h hh
        rw [xorOrth, Finset.mem_filter] at hy
        exact hy.2 h hh
      calc ∑ h ∈ H, (if bitInner y h then (-1 : ℂ) else 1)
          = ∑ _h ∈ H, (1 : ℂ) := Finset.sum_congr rfl fun h hh => by simp [hall h hh]
        _ = (H.card : ℂ) := by simp
    · rw [ite_eq_right hy]
      rw [xorOrth, Finset.mem_filter] at hy
      push_neg at hy
      obtain ⟨h0, hh0, hodd⟩ := hy (Finset.mem_univ y)
      have hodd1 : bitInner y h0 = true := by cases hb : bitInner y h0 <;> simp_all
      have hneg : ∑ h ∈ H, (if bitInner y h then (-1 : ℂ) else 1) =
          -(∑ h ∈ H, (if bitInner y h then (-1 : ℂ) else 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun h _ => h ^^^ h0)
          (fun h hh => hH.xor_mem h hh h0 hh0)
          (fun a _ b _ hab => xor_inj_right h0 hab)
          (fun b hb => ⟨b ^^^ h0, hH.xor_mem b hb h0 hh0, by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]⟩)
          (fun h _ => ?_)
        rw [bitInner_xor_right, hodd1]
        cases bitInner y h <;> simp
      have h2z : (2 : ℂ) * ∑ h ∈ H, (if bitInner y h then (-1 : ℂ) else 1) = 0 := by
        linear_combination hneg
      exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)
  have hcard : Fintype.card (BitVec m) = 2 ^ m := by
    rw [Fintype.card_congr ⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩, Fintype.card_fin]
  rw [hchar, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  by_cases hy : y ∈ xorOrth H
  · rw [ite_eq_left hy, ite_eq_left hy]
    have h2ne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hsimp : (((2 : ℂ) ^ m)⁻¹ * ((2 : ℂ) ^ m)⁻¹) * ((2 : ℂ) ^ m * (H.card : ℂ)) =
        (((H.card : ℝ) / (2 : ℝ) ^ m : ℝ) : ℂ) := by
      push_cast; field_simp
    push_cast; rw [hsimp, Complex.ofReal_re]
  · rw [ite_eq_right hy, ite_eq_right hy, mul_zero, mul_zero, Complex.zero_re]

/-- **Exact Born-Rule Rank-Extension Bound (`≥ 1/2`) for ANY Quantum Stabilizer State `φ`**:
for any subgroup `H` of `(BitVec m, ⊕)` and any proper subgroup `K ⊂ xorOrth H`, the total
Born-rule probability of `stabHSPPostKet φ` landing in `xorOrth H \ K` is **`≥ 1/2`**! -/
theorem stabHSPPostKet_born_outside_ge_half {m r : ℕ} (hm : 0 < m)
    (H K : Finset (BitVec m))
    (hH : IsXorSubgroup H) (hK : IsXorSubgroup K)
    (hK_sub : K ⊆ xorOrth H) (hK_ne : K ≠ xorOrth H)
    (φ : BitVec m → Ket r)
    (hinv : ∀ x : BitVec m, ∀ h ∈ H, φ (x ^^^ h) = φ x)
    (horth : ∀ x₁ x₂ : BitVec m, (x₁ ^^^ x₂) ∉ H → ∑ z : BitVec r, star (φ x₁ z) * φ x₂ z = 0)
    (hnorm : ∀ x : BitVec m, ∑ z : BitVec r, ‖φ x z‖ ^ 2 = 1) :
    (1 : ℝ) / 2 ≤
      ∑ w : BitVec (m + r),
        (if lowBits m r w ∈ xorOrth H \ K then (1 : ℝ) else 0) * ‖stabHSPPostKet φ w‖ ^ 2 := by
  have hsum : ∑ w : BitVec (m + r),
      (if lowBits m r w ∈ xorOrth H \ K then (1 : ℝ) else 0) * ‖stabHSPPostKet φ w‖ ^ 2 =
    ∑ y : BitVec m,
      (if y ∈ xorOrth H \ K then (1 : ℝ) else 0) *
      ∑ z : BitVec r, ‖stabHSPPostKet φ (glue y z)‖ ^ 2 := by
    have hbij := Fintype.sum_equiv (Equiv.ofBijective (fun p : BitVec m × BitVec r => glue p.1 p.2)
      ⟨fun a b hab => by
        have h1 := congrArg (lowBits m r) hab
        have h2 := congrArg (highBits m r) hab
        rw [lowBits_glue, lowBits_glue] at h1
        rw [highBits_glue, highBits_glue] at h2
        exact Prod.ext h1 h2,
       fun w => ⟨(lowBits m r w, highBits m r w), glue_low_high w⟩⟩)
      (fun p : BitVec m × BitVec r =>
        (if p.1 ∈ xorOrth H \ K then (1 : ℝ) else 0) * ‖stabHSPPostKet φ (glue p.1 p.2)‖ ^ 2)
      (fun w : BitVec (m + r) =>
        (if lowBits m r w ∈ xorOrth H \ K then (1 : ℝ) else 0) * ‖stabHSPPostKet φ w‖ ^ 2)
      (fun p => by
        show (if p.1 ∈ xorOrth H \ K then (1 : ℝ) else 0) * ‖stabHSPPostKet φ (glue p.1 p.2)‖ ^ 2 =
          (if lowBits m r (glue p.1 p.2) ∈ xorOrth H \ K then (1 : ℝ) else 0) * ‖stabHSPPostKet φ (glue p.1 p.2)‖ ^ 2
        rw [lowBits_glue])
    rw [← hbij, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  rw [hsum]
  simp_rw [stabHSPPostKet_marginal H hH φ hinv horth hnorm]
  have hval : ∑ y : BitVec m,
      (if y ∈ xorOrth H \ K then (1 : ℝ) else 0) *
        (if y ∈ xorOrth H then (H.card : ℝ) / (2 : ℝ) ^ m else 0) =
      ((xorOrth H \ K).card : ℝ) * ((H.card : ℝ) / (2 : ℝ) ^ m) := by
    have hrew : ∀ y : BitVec m,
        (if y ∈ xorOrth H \ K then (1 : ℝ) else 0) *
          (if y ∈ xorOrth H then (H.card : ℝ) / (2 : ℝ) ^ m else 0) =
        if y ∈ xorOrth H \ K then (H.card : ℝ) / (2 : ℝ) ^ m else 0 := by
      intro y
      by_cases hy : y ∈ xorOrth H \ K
      · have hyH : y ∈ xorOrth H := (Finset.mem_sdiff.mp hy).1
        simp [hy, hyH]
      · simp [hy]
    simp_rw [hrew, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hval]
  have hdual := card_orth_mul_card_eq hm hH
  have hhalf := isXorSubgroup_index_ge_two hK (xorOrth_isXorSubgroup H) hK_sub hK_ne
  have hsdiff : (xorOrth H \ K).card = (xorOrth H).card - K.card := Finset.card_sdiff_of_subset hK_sub
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hge : ((xorOrth H).card : ℝ) ≤ 2 * ((xorOrth H \ K).card : ℝ) := by
    have hnat : (xorOrth H).card ≤ 2 * (xorOrth H \ K).card := by omega
    exact_mod_cast hnat
  calc (1 : ℝ) = ((xorOrth H).card : ℝ) * ((H.card : ℝ) / (2 : ℝ) ^ m) := hdual.symm
    _ ≤ (2 * ((xorOrth H \ K).card : ℝ)) * ((H.card : ℝ) / (2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_right hge (by positivity)
    _ = ((xorOrth H \ K).card : ℝ) * ((H.card : ℝ) / (2 : ℝ) ^ m) * 2 := by ring

/-! ## 3. Robustness Under `ε`-Approximate State Preparation -/

/-- **Approximate Stabilizer HSP Born-Rule Bound (`≥ 1/2 - 2 * ε`)**:
if ANY normalized state `Ψ' : Ket (m + r)` satisfies `ketNorm (Ψ' - Φ • stabHSPPostKet φ) ≤ ε`
(up to global phase `Φ`, `‖Φ‖ = 1`), then measuring `Ψ'` yields `y ∈ xorOrth H \ K` with
Born-rule probability **`≥ 1/2 - 2 * ε`**! -/
theorem stabHSPPostKet_born_outside_approx_ge {m r : ℕ} (hm : 0 < m)
    (H K : Finset (BitVec m))
    (hH : IsXorSubgroup H) (hK : IsXorSubgroup K)
    (hK_sub : K ⊆ xorOrth H) (hK_ne : K ≠ xorOrth H)
    (φ : BitVec m → Ket r)
    (hinv : ∀ x : BitVec m, ∀ h ∈ H, φ (x ^^^ h) = φ x)
    (horth : ∀ x₁ x₂ : BitVec m, (x₁ ^^^ x₂) ∉ H → ∑ z : BitVec r, star (φ x₁ z) * φ x₂ z = 0)
    (hnorm : ∀ x : BitVec m, ∑ z : BitVec r, ‖φ x z‖ ^ 2 = 1)
    (Ψ' : Ket (m + r)) (hΨ'_norm : ketNorm Ψ' = 1)
    (Φ : ℂ) (hΦ : ‖Φ‖ = 1) (ε : ℝ)
    (hclose : ketNorm (Ψ' - Φ • stabHSPPostKet φ) ≤ ε) :
    (1 : ℝ) / 2 - 2 * ε ≤
      ∑ w : BitVec (m + r),
        (if lowBits m r w ∈ xorOrth H \ K then (1 : ℝ) else 0) * ‖Ψ' w‖ ^ 2 := by
  have hideal := stabHSPPostKet_born_outside_ge_half hm H K hH hK hK_sub hK_ne φ hinv horth hnorm
  have hideal_norm : ketNorm (stabHSPPostKet φ) = 1 := by
    have hsq : ketNorm (stabHSPPostKet φ) ^ 2 = 1 := by
      rw [ketNorm_sq]
      have htot : ∑ w : BitVec (m + r), ‖stabHSPPostKet φ w‖ ^ 2 =
          ∑ y : BitVec m, ∑ z : BitVec r, ‖stabHSPPostKet φ (glue y z)‖ ^ 2 := by
        have hbij := Fintype.sum_equiv (Equiv.ofBijective (fun p : BitVec m × BitVec r => glue p.1 p.2)
          ⟨fun a b hab => by
            have h1 := congrArg (lowBits m r) hab
            have h2 := congrArg (highBits m r) hab
            rw [lowBits_glue, lowBits_glue] at h1
            rw [highBits_glue, highBits_glue] at h2
            exact Prod.ext h1 h2,
           fun w => ⟨(lowBits m r w, highBits m r w), glue_low_high w⟩⟩)
          (fun p : BitVec m × BitVec r => ‖stabHSPPostKet φ (glue p.1 p.2)‖ ^ 2)
          (fun w : BitVec (m + r) => ‖stabHSPPostKet φ w‖ ^ 2)
          (fun _ => rfl)
        rw [← hbij, Fintype.sum_prod_type]
      rw [htot]
      simp_rw [stabHSPPostKet_marginal H hH φ hinv horth hnorm]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact card_orth_mul_card_eq hm hH
    nlinarith [ketNorm_nonneg (stabHSPPostKet φ)]
  have hdiff := born_sub_le_two_mul_ketNorm Ψ' (stabHSPPostKet φ) Φ hΦ hΨ'_norm hideal_norm
    (fun w => if lowBits m r w ∈ xorOrth H \ K then (1 : ℝ) else 0)
    (fun w => by split_ifs <;> norm_num)
  simp_rw [mul_comm (‖Ψ' _‖ ^ 2), mul_comm (‖stabHSPPostKet φ _‖ ^ 2)] at hdiff
  have habs := abs_sub_le_iff.mp hdiff
  linarith

end QL.MLKEMn256

end
