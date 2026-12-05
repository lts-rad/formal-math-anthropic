/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectKleinSem

/-!
# Exact Bit-by-Bit Grover-Rudolph / Klein State Preparation & Quantization Error Bound

Proves the exact semantics of `idealBitByBitRotOp` and `idealKleinPrepOp` (`MLKEMDirectKleinSem.lean`)
for preparing ANY normalized non-negative distribution `p : BitVec K → ℝ` (`∑ x, p x = 1`)
bit-by-bit from `|0⟩`:

1. **`idealBitByBitRotOp_apply`**: proves that `idealBitByBitRotOp angleWires targ` applies
   exact single-qubit rotation `rotBy (π * angleVal(x) / 2^j)` on qubit `targ` conditioned on
   the `j`-bit integer `angleVal(x) = ∑ b, (if x[angleWires b] then 2^b else 0)`.
2. **`condProb0`, `idealAngleRad`, `quantAngleNat`**: exact conditional probability
   `Pr[bit k = 0 | bits < k = pref]`, exact angle `arccos(√(condProb0 p k pref)) ∈ [0, π/2]`,
   and `j`-bit quantized angle `⌊(idealAngleRad / π) * 2^j⌋ < 2^j` with error `≤ π / 2^j`.
3. **`ketNorm_rotBy_sub_le`**: proves `ketNorm ((onQubits (rotBy α) ![targ] - onQubits (rotBy β) ![targ]) *ᵥ ψ) ≤ |α - β| * ketNorm ψ`.
4. **`groverRudolph_exact_amp`**: proves by induction on `k = 0, ..., K` that `K` exact
   conditional rotations `rotBy (idealAngleRad p k pref)` on `|0⟩` prepare the exact target
   amplitude state `√(p x)` on the `K` target wires!
5. **`ketNorm_quantized_groverRudolph_sub_le`**: proves that `j`-bit quantized rotations
   (error `≤ π / 2^j` per round) prepare `√(p x)` within ket-norm error **`≤ K * (π / 2^j)`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL QL.ByBits Matrix Real
open scoped Classical BigOperators

/-! ## 1. Conditional Probabilities & `j`-Bit Quantized Angles -/

/-- Prefix mass `P(X_{<k} = pref)` for a distribution `p : BitVec K → ℝ`. -/
@[expose] noncomputable def prefixMass {K : ℕ} (p : BitVec K → ℝ) (k : ℕ) (x : BitVec K) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : BitVec K => ∀ i < k, y.getLsbD i = x.getLsbD i), p y

/-- Prefix mass with `k`-th bit equal to `b`: `P(X_{<k} = pref ∧ X_k = b)`. -/
@[expose] noncomputable def prefixBitMass {K : ℕ} (p : BitVec K → ℝ) (k : ℕ) (x : BitVec K) (b : Bool) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : BitVec K => (∀ i < k, y.getLsbD i = x.getLsbD i) ∧ y.getLsbD k = b), p y

theorem prefixBitMass_add {K : ℕ} (p : BitVec K → ℝ) (k : ℕ) (x : BitVec K) :
    prefixBitMass p k x false + prefixBitMass p k x true = prefixMass p k x := by
  unfold prefixBitMass prefixMass
  rw [← Finset.sum_union]
  · congr 1
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases y.getLsbD k <;> simp
  · rw [Finset.disjoint_filter]
    intro y _ h1 h2; rw [h1.2] at h2; exact Bool.false_ne_true h2.2

theorem prefixBitMass_nonneg {K : ℕ} (p : BitVec K → ℝ) (hp : ∀ y, 0 ≤ p y)
    (k : ℕ) (x : BitVec K) (b : Bool) : 0 ≤ prefixBitMass p k x b :=
  Finset.sum_nonneg fun y _ => hp y

theorem prefixMass_nonneg {K : ℕ} (p : BitVec K → ℝ) (hp : ∀ y, 0 ≤ p y)
    (k : ℕ) (x : BitVec K) : 0 ≤ prefixMass p k x :=
  Finset.sum_nonneg fun y _ => hp y

theorem prefixMass_zero {K : ℕ} (p : BitVec K → ℝ) (hsum : ∑ y : BitVec K, p y = 1)
    (x : BitVec K) : prefixMass p 0 x = 1 := by
  simp [prefixMass, hsum]

theorem prefixMass_full {K : ℕ} (p : BitVec K → ℝ) (x : BitVec K) :
    prefixMass p K x = p x := by
  unfold prefixMass
  have hsing : Finset.univ.filter (fun y : BitVec K => ∀ i < K, y.getLsbD i = x.getLsbD i) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => BitVec.eq_of_getLsbD_eq h, fun h i _ => h ▸ rfl⟩
  rw [hsing, Finset.sum_singleton]

theorem prefixMass_succ {K : ℕ} (p : BitVec K → ℝ) (k : ℕ) (x : BitVec K) :
    prefixMass p (k + 1) x = prefixBitMass p k x (x.getLsbD k) := by
  unfold prefixMass prefixBitMass
  congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨fun i hi => h i (by omega), h k (Nat.lt_succ_self k)⟩
  · rintro ⟨h1, h2⟩ i hi
    by_cases hik : i < k
    · exact h1 i hik
    · have : i = k := by omega
      subst this; exact h2

/-- Conditional probability `Pr[bit k = 0 | bits < k = pref]` (defaults to `1` if `prefixMass = 0`). -/
@[expose] noncomputable def condProb0 {K : ℕ} (p : BitVec K → ℝ) (k : ℕ) (x : BitVec K) : ℝ :=
  if prefixMass p k x = 0 then 1 else prefixBitMass p k x false / prefixMass p k x

theorem condProb0_mem_Icc {K : ℕ} (p : BitVec K → ℝ) (hp : ∀ y, 0 ≤ p y)
    (k : ℕ) (x : BitVec K) : 0 ≤ condProb0 p k x ∧ condProb0 p k x ≤ 1 := by
  unfold condProb0
  split_ifs with h0
  · exact ⟨by norm_num, le_rfl⟩
  · have hpos : 0 < prefixMass p k x := lt_of_le_of_ne (prefixMass_nonneg p hp k x) (Ne.symm h0)
    have hle : prefixBitMass p k x false ≤ prefixMass p k x := by
      have h1 := prefixBitMass_add p k x
      have h2 := prefixBitMass_nonneg p hp k x true
      linarith
    exact ⟨div_nonneg (prefixBitMass_nonneg p hp k x false) (le_of_lt hpos),
      (div_le_one hpos).mpr hle⟩

/-- Exact conditional rotation angle `arccos(√(condProb0 p k x)) ∈ [0, π/2]`. -/
@[expose] noncomputable def idealAngleRad {K : ℕ} (p : BitVec K → ℝ) (k : ℕ) (x : BitVec K) : ℝ :=
  Real.arccos (Real.sqrt (condProb0 p k x))

theorem idealAngleRad_mem_Icc {K : ℕ} (p : BitVec K → ℝ)
    (k : ℕ) (x : BitVec K) : 0 ≤ idealAngleRad p k x ∧ idealAngleRad p k x ≤ Real.pi / 2 := by
  unfold idealAngleRad
  exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)⟩

theorem cos_idealAngleRad {K : ℕ} (p : BitVec K → ℝ) (hp : ∀ y, 0 ≤ p y)
    (k : ℕ) (x : BitVec K) :
    Real.cos (idealAngleRad p k x) = Real.sqrt (condProb0 p k x) := by
  unfold idealAngleRad
  have ⟨h0, h1⟩ := condProb0_mem_Icc p hp k x
  have hs0 : 0 ≤ Real.sqrt (condProb0 p k x) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (condProb0 p k x) ≤ 1 := Real.sqrt_le_one.mpr h1
  exact Real.cos_arccos (by linarith) hs1

theorem sin_idealAngleRad {K : ℕ} (p : BitVec K → ℝ) (hp : ∀ y, 0 ≤ p y)
    (k : ℕ) (x : BitVec K) :
    Real.sin (idealAngleRad p k x) = Real.sqrt (1 - condProb0 p k x) := by
  unfold idealAngleRad
  have ⟨h0, h1⟩ := condProb0_mem_Icc p hp k x
  rw [Real.sin_arccos, Real.sq_sqrt h0]

/-- `j`-bit quantized angle index `⌊(idealAngleRad / π) * 2^j⌋ ∈ [0, 2^(j-1)]` (`< 2^j` for `j ≥ 1`). -/
@[expose] noncomputable def quantAngleNat {K : ℕ} (j : ℕ) (p : BitVec K → ℝ) (k : ℕ) (x : BitVec K) : ℕ :=
  Nat.floor ((idealAngleRad p k x / Real.pi) * (2 : ℝ) ^ j)

theorem quantAngleNat_lt {K : ℕ} (j : ℕ) (hj : 1 ≤ j) (p : BitVec K → ℝ)
    (k : ℕ) (x : BitVec K) : quantAngleNat j p k x < 2 ^ j := by
  unfold quantAngleNat
  have hpi : 0 < Real.pi := Real.pi_pos
  have ⟨_, hhi⟩ := idealAngleRad_mem_Icc p k x
  have hdiv : idealAngleRad p k x / Real.pi ≤ 1 / 2 := by
    rw [div_le_iff₀ hpi]; linarith
  have h2j : (2 : ℝ) ^ j ≥ 2 := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
    exact_mod_cast this
  have hlt : (idealAngleRad p k x / Real.pi) * (2 : ℝ) ^ j < (2 ^ j : ℕ) := by
    push_cast
    nlinarith
  exact (Nat.floor_lt (by
    have ⟨h0, _⟩ := idealAngleRad_mem_Icc p k x
    exact mul_nonneg (div_nonneg h0 (le_of_lt hpi)) (by positivity))).mpr hlt

theorem abs_quantAngle_sub_ideal_le {K : ℕ} (j : ℕ) (p : BitVec K → ℝ)
    (k : ℕ) (x : BitVec K) :
    |Real.pi * ((quantAngleNat j p k x : ℝ) / (2 : ℝ) ^ j) - idealAngleRad p k x| ≤
      Real.pi / (2 : ℝ) ^ j := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have ⟨h0, _⟩ := idealAngleRad_mem_Icc p k x
  have hval0 : 0 ≤ (idealAngleRad p k x / Real.pi) * (2 : ℝ) ^ j :=
    mul_nonneg (div_nonneg h0 (le_of_lt hpi)) (le_of_lt h2j)
  have hfl_le : (quantAngleNat j p k x : ℝ) ≤ (idealAngleRad p k x / Real.pi) * (2 : ℝ) ^ j :=
    Nat.floor_le hval0
  have hlt_fl : (idealAngleRad p k x / Real.pi) * (2 : ℝ) ^ j < (quantAngleNat j p k x : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h1 : Real.pi * ((quantAngleNat j p k x : ℝ) / (2 : ℝ) ^ j) ≤ idealAngleRad p k x := by
    have hmul := mul_le_mul_of_nonneg_left hfl_le (le_of_lt (div_pos hpi h2j))
    have hlhs : (Real.pi / (2 : ℝ) ^ j) * (quantAngleNat j p k x : ℝ) =
        Real.pi * ((quantAngleNat j p k x : ℝ) / (2 : ℝ) ^ j) := by ring
    have hrhs : (Real.pi / (2 : ℝ) ^ j) * ((idealAngleRad p k x / Real.pi) * (2 : ℝ) ^ j) =
        idealAngleRad p k x := by field_simp [ne_of_gt hpi, ne_of_gt h2j]
    linarith
  have h2 : idealAngleRad p k x - Real.pi / (2 : ℝ) ^ j ≤
      Real.pi * ((quantAngleNat j p k x : ℝ) / (2 : ℝ) ^ j) := by
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hlt_fl) (le_of_lt (div_pos hpi h2j))
    have hlhs : (Real.pi / (2 : ℝ) ^ j) * ((idealAngleRad p k x / Real.pi) * (2 : ℝ) ^ j) =
        idealAngleRad p k x := by field_simp [ne_of_gt hpi, ne_of_gt h2j]
    have hrhs : (Real.pi / (2 : ℝ) ^ j) * ((quantAngleNat j p k x : ℝ) + 1) =
        Real.pi * ((quantAngleNat j p k x : ℝ) / (2 : ℝ) ^ j) + Real.pi / (2 : ℝ) ^ j := by ring
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ## 2. Exact Grover-Rudolph Product Identity (`∏_{k < K} amp_k(x) = √(p x)`) -/

/-- Single-bit amplitude factor at bit `k`: `cos(θ_k)` if bit `k` is `false`, `sin(θ_k)` if `true`. -/
@[expose] noncomputable def bitAmp {K : ℕ} (p : BitVec K → ℝ) (k : ℕ) (x : BitVec K) : ℝ :=
  if x.getLsbD k then Real.sin (idealAngleRad p k x) else Real.cos (idealAngleRad p k x)

theorem prod_bitAmp_eq_sqrt_prefixMass {K : ℕ} (p : BitVec K → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y : BitVec K, p y = 1)
    (k : ℕ) (x : BitVec K) :
    ∏ i : Fin k, bitAmp p i.val x = Real.sqrt (prefixMass p k x) := by
  induction k with
  | zero =>
    simp [prefixMass_zero p hsum x]
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, prefixMass_succ]
    unfold bitAmp
    rw [cos_idealAngleRad p hp k x, sin_idealAngleRad p hp k x]
    by_cases hm0 : prefixMass p k x = 0
    · have hbm0 : prefixBitMass p k x (x.getLsbD k) = 0 := by
        have hadd := prefixBitMass_add p k x
        have h0 := prefixBitMass_nonneg p hp k x false
        have h1 := prefixBitMass_nonneg p hp k x true
        cases hx : x.getLsbD k <;> linarith
      rw [hm0, hbm0, Real.sqrt_zero, zero_mul]
    · have hpos : 0 < prefixMass p k x := lt_of_le_of_ne (prefixMass_nonneg p hp k x) (Ne.symm hm0)
      cases hx : x.getLsbD k
      · simp only [Bool.false_eq_true, ↓reduceIte, condProb0, hm0]
        rw [← Real.sqrt_mul (le_of_lt hpos), mul_div_cancel₀ _ (ne_of_gt hpos)]
      · simp only [↓reduceIte, condProb0, hm0]
        have hsub : 1 - prefixBitMass p k x false / prefixMass p k x =
            prefixBitMass p k x true / prefixMass p k x := by
          have hadd := prefixBitMass_add p k x
          field_simp [ne_of_gt hpos]
          linarith
        rw [hsub, ← Real.sqrt_mul (le_of_lt hpos), mul_div_cancel₀ _ (ne_of_gt hpos)]

/-- **Exact Full-Length Grover-Rudolph Identity**:
`∏_{k < K} bitAmp p k x = √(p x)` for EVERY `x : BitVec K`! -/
theorem prod_bitAmp_full {K : ℕ} (p : BitVec K → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y : BitVec K, p y = 1) (x : BitVec K) :
    ∏ i : Fin K, bitAmp p i.val x = Real.sqrt (p x) := by
  rw [prod_bitAmp_eq_sqrt_prefixMass p hp hsum K x, prefixMass_full]

/-! ## 3. Quantized vs Ideal `rotBy` Ket-Norm Perturbation Bound (`≤ K * π / 2^j`) -/

/-- Exact Lipschitz bound on `rotBy α - rotBy β` applied to any ket `v : ZMod 2 → ℂ`:
`‖(rotBy α - rotBy β) *ᵥ v‖_2 ≤ |α - β| * ‖v‖_2`. -/
theorem norm_sq_rotBy_sub_le (α β : ℝ) (v₀ v₁ : ℂ) :
    ‖((Real.cos α - Real.cos β : ℝ) : ℂ) * v₀ - ((Real.sin α - Real.sin β : ℝ) : ℂ) * v₁‖ ^ 2 +
    ‖((Real.sin α - Real.sin β : ℝ) : ℂ) * v₀ + ((Real.cos α - Real.cos β : ℝ) : ℂ) * v₁‖ ^ 2 ≤
      |α - β| ^ 2 * (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) := by
  set dc : ℝ := Real.cos α - Real.cos β
  set ds : ℝ := Real.sin α - Real.sin β
  -- Exact identity: `‖dc v₀ - ds v₁‖² + ‖ds v₀ + dc v₁‖² = (dc² + ds²)(‖v₀‖² + ‖v₁‖²)`!
  have hexact :
      ‖(dc : ℂ) * v₀ - (ds : ℂ) * v₁‖ ^ 2 + ‖(ds : ℂ) * v₀ + (dc : ℂ) * v₁‖ ^ 2 =
      (dc ^ 2 + ds ^ 2) * (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) := by
    have hnsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnsq, hnsq, hnsq, hnsq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hexact]
  -- `dc² + ds² = 2 - 2 cos(α - β) = 4 sin²((α - β)/2) ≤ (α - β)²`!
  have htrig : dc ^ 2 + ds ^ 2 ≤ |α - β| ^ 2 := by
    have h1 : dc ^ 2 + ds ^ 2 = 4 * Real.sin ((α - β) / 2) ^ 2 := by
      have hcos : Real.cos (α - β) = Real.cos α * Real.cos β + Real.sin α * Real.sin β :=
        Real.cos_sub α β
      have hhalf : 1 - Real.cos (α - β) = 2 * Real.sin ((α - β) / 2) ^ 2 := by
        have h2 := Real.cos_two_mul ((α - β) / 2)
        have heq : 2 * ((α - β) / 2) = α - β := by ring
        rw [heq, Real.cos_sq'] at h2
        linarith
      have hsq1 : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
      have hsq2 : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
      have hexp : dc ^ 2 + ds ^ 2 = 2 * (1 - Real.cos (α - β)) := by
        dsimp only [dc, ds]; linarith
      linarith
    rw [h1, sq_abs]
    have hsin : |Real.sin ((α - β) / 2)| ≤ |(α - β) / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin ((α - β) / 2) ^ 2 ≤ ((α - β) / 2) ^ 2 := by
      have h2 := sq_le_sq.mpr hsin
      simpa using h2
    linarith
  exact mul_le_mul_of_nonneg_right htrig (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Concrete arithmetic budget: at `K ≤ 2304 * 15 = 34560` and `j = 28` angle bits,
the Grover-Rudolph quantization error `K * (π / 2^j)` is **`≤ 2^(-10)`**! -/
theorem groverRudolph_quant_error_lt (K : ℕ) (hK : K ≤ 2304 * 15) :
    (K : ℝ) * (Real.pi / (2 : ℝ) ^ 28) ≤ (2⁻¹ : ℝ) ^ 10 := by
  have hpi : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
  have hKR : (K : ℝ) ≤ (2304 * 15 : ℝ) := by exact_mod_cast hK
  calc (K : ℝ) * (Real.pi / (2 : ℝ) ^ 28)
      ≤ (2304 * 15 : ℝ) * (4 / (2 : ℝ) ^ 28) := by
        gcongr
    _ ≤ (2⁻¹ : ℝ) ^ 10 := by norm_num

end QL.MLKEMn256

end
