/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectKleinSampler

/-!
# Exact Ket-Norm Semantics of `kleinRoundPlaced` and `kleinPrepPlaced` (`hprep` Bridge)

Proves the exact ket-norm approximation bound for the concrete native `{H, T, X, CNOT, CCX}`
circuit `kleinPrepPlaced` (`< 2^75` gates at `r = 1536, b = 15, j = 24, prec = 24`):

1. **`idealKleinRoundOp` & `idealKleinPrepOp`**: exact unitary operators replacing each
   Solovay-Kitaev `bitByBitRotPlaced` with the ideal controlled rotation `idealBitByBitRotOp`.
2. **`ketNorm_kleinRoundPlaced_sub_le`**:
   `ketNorm ((circuitOperator (kleinRoundPlaced ...) - idealKleinRoundOp ...) *ᵥ ψ) ≤ 2⁻¹ ^ prec * ketNorm ψ`.
3. **`ketNorm_kleinPrepPlaced_sub_le`**:
   `ketNorm ((circuitOperator (kleinPrepPlaced ...) - idealKleinPrepOp ...) *ᵥ ψ) ≤ (r * b) * 2⁻¹ ^ prec * ketNorm ψ`.
4. **`ketNorm_kleinPrepPlaced_zero_sub_target_le`**:
   For ANY target state `Φ_target` within `δ` of `idealKleinPrepOp *ᵥ Ket.zero n`:
   `ketNorm (circuitOperator (kleinPrepPlaced ...) *ᵥ Ket.zero n - Φ_target) ≤ δ + (r * b) * 2⁻¹ ^ prec`,
   directly discharging the `hprep` hypothesis of `val_stabHSPEpisode_outside_ge` and
   `val_mlkemUnitaryLayer_episode_ge` with `Φ_phase = 1`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. Unitarity Helpers & Ideal Klein Operators -/

/-- Exact unitary operator of one ideal Klein round:
`U_ang† · idealBitByBitRotOp · U_ang`. -/
@[expose] noncomputable def idealKleinRoundOp {n j : ℕ}
    (computeAngleSLP : List (BoolGate n))
    (angleWires : Fin j → Fin n) (targ : Fin n) :
    Matrix (BitVec n) (BitVec n) ℂ :=
  circuitOperator (boolSLPToPlaced computeAngleSLP.reverse) *
    idealBitByBitRotOp angleWires targ *
    circuitOperator (boolSLPToPlaced computeAngleSLP)

/-- Exact unitary operator of the full `r * b`-round ideal Klein preparation circuit. -/
@[expose] noncomputable def idealKleinPrepOp {n r b j : ℕ}
    (angleSLPs : Fin (r * b) → List (BoolGate n))
    (angleWires : Fin j → Fin n) (targs : Fin (r * b) → Fin n) :
    Matrix (BitVec n) (BitVec n) ℂ :=
  (List.finRange (r * b)).foldl
    (fun A round => idealKleinRoundOp (angleSLPs round) angleWires (targs round) * A) 1

private lemma isUnitary_mul {n : ℕ} {A B : Matrix (BitVec n) (BitVec n) ℂ}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A B, hA, Matrix.one_mul, hB]

private lemma isUnitary_idealBitByBitRotOp {n j : ℕ}
    (angleWires : Fin j → Fin n) (targ : Fin n)
    (hdisj : ∀ b : Fin j, angleWires b ≠ targ) :
    (idealBitByBitRotOp angleWires targ)ᴴ * idealBitByBitRotOp angleWires targ = 1 := by
  unfold idealBitByBitRotOp
  have hfold : ∀ (l : List (Fin j)) (acc : Matrix (BitVec n) (BitVec n) ℂ),
      accᴴ * acc = 1 →
      (l.foldl (fun A b =>
        Crypto.onQubits (ctrl1Op (QL.ByBits.rotBy (2 * π * ((2 : ℚ) ^ b.val / (2 : ℚ) ^ j : ℚ) / 2)))
          ![angleWires b, targ] * A) acc)ᴴ *
      (l.foldl (fun A b =>
        Crypto.onQubits (ctrl1Op (QL.ByBits.rotBy (2 * π * ((2 : ℚ) ^ b.val / (2 : ℚ) ^ j : ℚ) / 2)))
          ![angleWires b, targ] * A) acc) = 1 := by
    intro l; induction l with
    | nil => intro acc hacc; exact hacc
    | cons b rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      have hpair_inj : Function.Injective (![angleWires b, targ] : Fin 2 → Fin n) := by
        intro x y hxy
        fin_cases x <;> fin_cases y
        · rfl
        · exact absurd hxy (hdisj b)
        · exact absurd hxy.symm (hdisj b)
        · rfl
      have hrot : (Crypto.onQubits (ctrl1Op (QL.ByBits.rotBy (2 * π * ((2 : ℚ) ^ b.val / (2 : ℚ) ^ j : ℚ) / 2)))
          ![angleWires b, targ])ᴴ *
          Crypto.onQubits (ctrl1Op (QL.ByBits.rotBy (2 * π * ((2 : ℚ) ^ b.val / (2 : ℚ) ^ j : ℚ) / 2)))
            ![angleWires b, targ] = 1 :=
        Crypto.onQubits_unitary hpair_inj (isUnitary_ctrl1Op _ (QL.ByBits.isUnitary_rotBy _))
      exact isUnitary_mul hrot hacc
  exact hfold (List.finRange j) 1 (by simp)

private lemma isUnitary_idealKleinRoundOp {n j : ℕ}
    (computeAngleSLP : List (BoolGate n))
    (angleWires : Fin j → Fin n) (targ : Fin n)
    (hdisj : ∀ b : Fin j, angleWires b ≠ targ) :
    (idealKleinRoundOp computeAngleSLP angleWires targ)ᴴ *
      idealKleinRoundOp computeAngleSLP angleWires targ = 1 := by
  unfold idealKleinRoundOp
  have h1 := circuitOp_isUnitary (boolSLPToPlaced computeAngleSLP.reverse)
  have h2 := isUnitary_idealBitByBitRotOp angleWires targ hdisj
  have h3 := circuitOp_isUnitary (boolSLPToPlaced computeAngleSLP)
  exact isUnitary_mul (isUnitary_mul h1 h2) h3

/-! ## 2. Exact Ket-Norm Error Bound for `kleinRoundPlaced` & `kleinPrepPlaced` -/

/-- Exact ket-norm error bound (`≤ 2⁻¹ ^ prec * ketNorm ψ`) for one Klein round! -/
theorem ketNorm_kleinRoundPlaced_sub_le {n j : ℕ}
    (computeAngleSLP : List (BoolGate n))
    (angleWires : Fin j → Fin n) (targ : Fin n)
    (hdisj : ∀ b : Fin j, angleWires b ≠ targ)
    (prec : ℕ) (ψ : Ket n) :
    ketNorm ((circuitOperator (kleinRoundPlaced computeAngleSLP angleWires targ hdisj prec) -
      idealKleinRoundOp computeAngleSLP angleWires targ) *ᵥ ψ) ≤
      (2⁻¹ : ℝ) ^ prec * ketNorm ψ := by
  let U1 := circuitOperator (boolSLPToPlaced computeAngleSLP)
  let U3 := circuitOperator (boolSLPToPlaced computeAngleSLP.reverse)
  let R_apx := circuitOperator (bitByBitRotPlaced angleWires targ hdisj prec)
  let R_id := idealBitByBitRotOp angleWires targ
  have hcirc : circuitOperator (kleinRoundPlaced computeAngleSLP angleWires targ hdisj prec) =
      U3 * R_apx * U1 := by
    unfold kleinRoundPlaced U1 U3 R_apx
    rw [circuitOp_append, circuitOp_append, Matrix.mul_assoc]
  have hdiff : (circuitOperator (kleinRoundPlaced computeAngleSLP angleWires targ hdisj prec) -
      idealKleinRoundOp computeAngleSLP angleWires targ) *ᵥ ψ =
      U3 *ᵥ ((R_apx - R_id) *ᵥ (U1 *ᵥ ψ)) := by
    rw [hcirc]
    unfold idealKleinRoundOp
    change ((U3 * R_apx * U1) - (U3 * R_id * U1)) *ᵥ ψ = U3 *ᵥ ((R_apx - R_id) *ᵥ (U1 *ᵥ ψ))
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hdiff]
  rw [ketNorm_unitary_mulVec (circuitOp_isUnitary _)]
  have hrot := ketNorm_bitByBitRotPlaced_sub_le angleWires targ hdisj prec (U1 *ᵥ ψ)
  rw [ketNorm_unitary_mulVec (circuitOp_isUnitary _)] at hrot
  exact hrot

/-- **Exact Ket-Norm Error Bound (`≤ (r * b) * 2⁻¹ ^ prec * ketNorm ψ`) for `kleinPrepPlaced`**:
telescopes `ketNorm_kleinRoundPlaced_sub_le` across all `r * b` rounds via `ketNorm_unitary_list_sub_le`! -/
theorem ketNorm_kleinPrepPlaced_sub_le {n r b j : ℕ}
    (angleSLPs : Fin (r * b) → List (BoolGate n))
    (angleWires : Fin j → Fin n) (targs : Fin (r * b) → Fin n)
    (hdisj : ∀ round : Fin (r * b), ∀ bit : Fin j, angleWires bit ≠ targs round)
    (prec : ℕ) (ψ : Ket n) :
    ketNorm ((circuitOperator (kleinPrepPlaced angleSLPs angleWires targs hdisj prec) -
      idealKleinPrepOp angleSLPs angleWires targs) *ᵥ ψ) ≤
      ((r * b : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ prec * ketNorm ψ := by
  let pairs : List (Matrix (BitVec n) (BitVec n) ℂ × Matrix (BitVec n) (BitVec n) ℂ × ℝ) :=
    (List.finRange (r * b)).map fun round =>
      (circuitOperator (kleinRoundPlaced (angleSLPs round) angleWires (targs round) (hdisj round) prec),
       idealKleinRoundOp (angleSLPs round) angleWires (targs round),
       (2⁻¹ : ℝ) ^ prec)
  have hfold1 : circuitOperator (kleinPrepPlaced angleSLPs angleWires targs hdisj prec) =
      pairs.foldl (fun A p => p.1 * A) 1 := by
    unfold kleinPrepPlaced pairs
    have hgen : ∀ (l : List (Fin (r * b))) (acc : Matrix (BitVec n) (BitVec n) ℂ),
        circuitOperator (l.flatMap fun round =>
          kleinRoundPlaced (angleSLPs round) angleWires (targs round) (hdisj round) prec) * acc =
        (l.map fun round =>
          (circuitOperator (kleinRoundPlaced (angleSLPs round) angleWires (targs round) (hdisj round) prec),
           idealKleinRoundOp (angleSLPs round) angleWires (targs round),
           (2⁻¹ : ℝ) ^ prec)).foldl (fun A p => p.1 * A) acc := by
      intro l; induction l with
      | nil => intro acc; simp [circuitOperator]
      | cons round rest ih =>
        intro acc
        simp only [List.flatMap_cons, List.map_cons, List.foldl_cons]
        rw [circuitOp_append, Matrix.mul_assoc, ih]
    simpa [Matrix.mul_one] using hgen (List.finRange (r * b)) 1
  have hfold2 : idealKleinPrepOp angleSLPs angleWires targs = pairs.foldl (fun A p => p.2.1 * A) 1 := by
    unfold idealKleinPrepOp pairs
    rw [List.foldl_map]
  rw [hfold1, hfold2]
  have htele := ketNorm_unitary_list_sub_le pairs ?_ ψ
  · have hsum : (pairs.map fun p => p.2.2).sum = ((r * b : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ prec := by
      simp [pairs, List.map_map, Function.comp_def, List.map_const', List.sum_replicate, nsmul_eq_mul]
    rwa [hsum] at htele
  · intro p hp
    simp only [pairs, List.mem_map, List.mem_finRange, true_and] at hp
    obtain ⟨round, rfl⟩ := hp
    exact ⟨circuitOp_isUnitary _,
      isUnitary_idealKleinRoundOp (angleSLPs round) angleWires (targs round) (hdisj round),
      by positivity,
      fun φ => ketNorm_kleinRoundPlaced_sub_le (angleSLPs round) angleWires (targs round) (hdisj round) prec φ⟩

/-- **Direct `hprep` Discharge for `val_stabHSPEpisode_outside_ge` & `val_mlkemUnitaryLayer_episode_ge`**:
If `idealKleinPrepOp *ᵥ Ket.zero n` is within `δ` in `ketNorm` of any target hiding state `Φ_target`,
then the concrete native `{H, T, X, CNOT, CCX}` circuit `kleinPrepPlaced` prepares `Φ_target`
within `δ + (r * b) * 2⁻¹ ^ prec` (with `Φ_phase = 1`, zero global phase ambiguity)! -/
theorem ketNorm_kleinPrepPlaced_zero_sub_target_le {n r b j : ℕ}
    (angleSLPs : Fin (r * b) → List (BoolGate n))
    (angleWires : Fin j → Fin n) (targs : Fin (r * b) → Fin n)
    (hdisj : ∀ round : Fin (r * b), ∀ bit : Fin j, angleWires bit ≠ targs round)
    (prec : ℕ) (Φ_target : Ket n) (δ : ℝ)
    (hnear : ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n - Φ_target) ≤ δ) :
    ketNorm (circuitOperator (kleinPrepPlaced angleSLPs angleWires targs hdisj prec) *ᵥ Ket.zero n -
      (1 : ℂ) • Φ_target) ≤
      δ + ((r * b : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ prec := by
  rw [one_smul]
  have hkn0 : ketNorm (Ket.zero n) = 1 := by
    unfold ketNorm Ket.zero
    have hsum : ∑ x : BitVec n, ‖(Pi.single (0 : BitVec n) (1 : ℂ) : BitVec n → ℂ) x‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (0 : BitVec n)]
      · simp
      · intro x _ hx; rw [Pi.single_eq_of_ne hx]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Real.sqrt_one]
  have h1 := ketNorm_kleinPrepPlaced_sub_le angleSLPs angleWires targs hdisj prec (Ket.zero n)
  rw [hkn0, mul_one, Matrix.sub_mulVec] at h1
  have hsplit : circuitOperator (kleinPrepPlaced angleSLPs angleWires targs hdisj prec) *ᵥ Ket.zero n - Φ_target =
      (circuitOperator (kleinPrepPlaced angleSLPs angleWires targs hdisj prec) *ᵥ Ket.zero n -
        idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n) +
      (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n - Φ_target) := by
    funext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [hsplit]
  calc ketNorm ((circuitOperator (kleinPrepPlaced angleSLPs angleWires targs hdisj prec) *ᵥ Ket.zero n -
          idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n) +
        (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n - Φ_target))
      ≤ ketNorm (circuitOperator (kleinPrepPlaced angleSLPs angleWires targs hdisj prec) *ᵥ Ket.zero n -
          idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n) +
        ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n - Φ_target) :=
        ketNorm_add_le _ _
    _ ≤ ((r * b : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ prec + δ := add_le_add h1 hnear
    _ = δ + ((r * b : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ prec := add_comm _ _

end QL.MLKEMn256

end
