/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectGroverRudolphOp

/-!
# End-to-End Grover-Rudolph / Klein State-Preparation Theorem (`hnear ≤ K * π / 2^j ≤ 2^(-10)`)

Closes the exact state-preparation error bound for `idealKleinPrepOp` (`MLKEMDirectKleinSem.lean`):

1. **`readTargs targs w`**: extracts the `K`-bit vector of bits at `targs : Fin K → Fin n`.
2. **`exactGROp` & `exactGROp_zero_eq`**: proves by induction on `k = 0, ..., K` that applying `k`
   exact `ctrlRotSingleOp (targs i) (idealAngleRad p i)` steps to `Ket.zero n` prepares
   `√(prefixMass p k (readTargs targs w))` on `{w | all non-prefix wires are 0}` (`0` elsewhere),
   and at `k = K` prepares the exact target state `√(p (readTargs targs w))`!
3. **`idealKleinRoundOp_mulVec_eq`**: proves that whenever `computeAngleSLP` XORs `f w` into
   zeroed `angleWires` while preserving all other wires (and `f` is independent of `targ` and
   `angleWires`), `idealKleinRoundOp computeAngleSLP angleWires targ *ᵥ ψ` equals
   `ctrlRotSingleOp targ (fun w => π * (f w / 2^j)) *ᵥ ψ` on every `ψ` supported on zero `angleWires`.
4. **`ketNorm_idealKleinPrepOp_sub_target_le`**: proves by telescoping induction that
   `ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n - targetKet targs p) ≤ K * (π / 2^j)`
   — discharging **`hnear ≤ 2^(-10)`** at `K ≤ 2304 * 15`, `j = 28`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL QL.ByBits Matrix Real
open scoped Classical BigOperators

/-! ## 1. Reading Target Wires & Exact `k`-Step Grover-Rudolph Unitary -/

/-- Extract the `K`-bit word from wire positions `targs : Fin K → Fin n` of `w : BitVec n`. -/
@[expose] def readTargs {n K : ℕ} (targs : Fin K → Fin n) (w : BitVec n) : BitVec K :=
  BitVec.ofFnLE fun i : Fin K => w.getLsbD (targs i).val

theorem getLsbD_readTargs {n K : ℕ} (targs : Fin K → Fin n) (w : BitVec n) (k : ℕ) (hk : k < K) :
    (readTargs targs w).getLsbD k = w.getLsbD (targs ⟨k, hk⟩).val := by
  have h1 := Crypto.getLsbD_toBV (fun i : Fin K => w.getLsbD (targs i).val) k
  have h2 : (readTargs targs w).getLsbD k =
      (Crypto.toBV (fun i : Fin K => w.getLsbD (targs i).val)).getLsbD k := rfl
  rw [h2, h1, dite_eq_left hk]

theorem prefixMass_congr_lt {K : ℕ} (p : BitVec K → ℝ) (k : ℕ) (x₁ x₂ : BitVec K)
    (h : ∀ i < k, x₁.getLsbD i = x₂.getLsbD i) :
    prefixMass p k x₁ = prefixMass p k x₂ := by
  unfold prefixMass
  congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hy i hi => (hy i hi).trans (h i hi), fun hy i hi => (hy i hi).trans (h i hi).symm⟩

theorem prefixBitMass_congr_lt {K : ℕ} (p : BitVec K → ℝ) (k : ℕ) (x₁ x₂ : BitVec K) (b : Bool)
    (h : ∀ i < k, x₁.getLsbD i = x₂.getLsbD i) :
    prefixBitMass p k x₁ b = prefixBitMass p k x₂ b := by
  unfold prefixBitMass
  congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hy, hb⟩ => ⟨fun i hi => (hy i hi).trans (h i hi), hb⟩,
         fun ⟨hy, hb⟩ => ⟨fun i hi => (hy i hi).trans (h i hi).symm, hb⟩⟩

theorem idealAngleRad_congr_lt {K : ℕ} (p : BitVec K → ℝ) (k : ℕ) (x₁ x₂ : BitVec K)
    (h : ∀ i < k, x₁.getLsbD i = x₂.getLsbD i) :
    idealAngleRad p k x₁ = idealAngleRad p k x₂ := by
  unfold idealAngleRad condProb0
  rw [prefixMass_congr_lt p k x₁ x₂ h, prefixBitMass_congr_lt p k x₁ x₂ false h]

theorem idealAngleRad_flipBit {n K : ℕ} (targs : Fin K → Fin n) (hinj : Function.Injective targs)
    (p : BitVec K → ℝ) (k : Fin K) (w : BitVec n) :
    idealAngleRad p k.val (readTargs targs (flipBit w (targs k))) =
      idealAngleRad p k.val (readTargs targs w) := by
  apply idealAngleRad_congr_lt
  intro i hi
  have hik : i < K := lt_trans hi k.isLt
  rw [getLsbD_readTargs targs _ i hik, getLsbD_readTargs targs _ i hik]
  have hne : (targs ⟨i, hik⟩).val ≠ (targs k).val := fun h => by
    have heq := hinj (Fin.ext h)
    have : i = k.val := congrArg Fin.val heq
    omega
  rw [getLsbD_flipBit w (targs k) (targs ⟨i, hik⟩).val (targs ⟨i, hik⟩).isLt, ite_eq_right hne]

/-- Target embedded ket on `n` qubits: `√(p (readTargs targs w))` if all wires outside
`Set.range targs` are `0`, and `0` otherwise. -/
@[expose] noncomputable def groverTargetKet {n K : ℕ} (targs : Fin K → Fin n)
    (p : BitVec K → ℝ) : Ket n :=
  fun w =>
    if ∀ q : Fin n, (∀ i : Fin K, targs i ≠ q) → w.getLsbD q.val = false then
      (Real.sqrt (p (readTargs targs w)) : ℂ)
    else 0

/-- Exact `k`-step Grover-Rudolph unitary operator (`k ≤ K`). -/
@[expose] noncomputable def exactGROp {n K : ℕ} (targs : Fin K → Fin n) (p : BitVec K → ℝ) :
    ∀ k : ℕ, k ≤ K → Matrix (BitVec n) (BitVec n) ℂ
  | 0, _ => 1
  | k + 1, hk =>
      ctrlRotSingleOp (targs ⟨k, hk⟩) (fun w => idealAngleRad p k (readTargs targs w)) *
        exactGROp targs p k (Nat.le_of_succ_le hk)

theorem exactGROp_isUnitary {n K : ℕ} (targs : Fin K → Fin n) (hinj : Function.Injective targs)
    (p : BitVec K → ℝ) (k : ℕ) (hk : k ≤ K) :
    (exactGROp targs p k hk)ᴴ * exactGROp targs p k hk = 1 := by
  induction k with
  | zero => simp [exactGROp]
  | succ k ih =>
    unfold exactGROp
    have hstep := ctrlRotSingleOp_isUnitary (targs ⟨k, hk⟩)
      (fun w => idealAngleRad p k (readTargs targs w))
      (fun w => idealAngleRad_flipBit targs hinj p ⟨k, hk⟩ w)
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (exactGROp _ _ k _),
      hstep, Matrix.one_mul]
    exact ih (Nat.le_of_succ_le hk)

/-- **Exact `k`-Step Grover-Rudolph State Theorem**:
`(exactGROp targs p k hk *ᵥ Ket.zero n) w` equals `√(prefixMass p k (readTargs targs w))`
when all wires outside `{targs 0, ..., targs (k-1)}` are `0`, and `0` otherwise! -/
theorem exactGROp_zero_eq {n K : ℕ} (targs : Fin K → Fin n) (hinj : Function.Injective targs)
    (p : BitVec K → ℝ) (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y : BitVec K, p y = 1)
    (k : ℕ) (hk : k ≤ K) (w : BitVec n) :
    (exactGROp targs p k hk *ᵥ Ket.zero n) w =
      if ∀ q : Fin n, (∀ i : Fin k, targs ⟨i.val, by omega⟩ ≠ q) → w.getLsbD q.val = false then
        (Real.sqrt (prefixMass p k (readTargs targs w)) : ℂ)
      else 0 := by
  induction k generalizing w with
  | zero =>
    simp only [exactGROp, Matrix.one_mulVec]
    by_cases hw0 : w = 0#n
    · subst hw0
      have hall : ∀ q : Fin n, (∀ i : Fin 0, targs ⟨i.val, by omega⟩ ≠ q) → (0#n).getLsbD q.val = false :=
        fun _ _ => BitVec.getLsbD_zero
      rw [ite_eq_left hall, prefixMass_zero p hsum, Real.sqrt_one, Complex.ofReal_one]
      simp [Ket.zero]
    · have hnot : ¬(∀ q : Fin n, (∀ i : Fin 0, targs ⟨i.val, by omega⟩ ≠ q) → w.getLsbD q.val = false) := by
        intro hall
        apply hw0
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        rw [BitVec.getLsbD_zero]
        exact hall ⟨j, hj⟩ (fun i => Fin.elim0 i)
      rw [ite_eq_right hnot]
      simp [Ket.zero, hw0]
  | succ k ih =>
    unfold exactGROp
    rw [← Matrix.mulVec_mulVec,
      ctrlRotSingleOp_mulVec (targs ⟨k, hk⟩) (fun u => idealAngleRad p k (readTargs targs u))
        (fun u => idealAngleRad_flipBit targs hinj p ⟨k, hk⟩ u)]
    let P_succ : BitVec n → Prop := fun u =>
      ∀ q : Fin n, (∀ i : Fin (k + 1), targs ⟨i.val, by omega⟩ ≠ q) → u.getLsbD q.val = false
    let P_prev : BitVec n → Prop := fun u =>
      ∀ q : Fin n, (∀ i : Fin k, targs ⟨i.val, by omega⟩ ≠ q) → u.getLsbD q.val = false
    have hP_prev_iff : ∀ u : BitVec n, P_prev u ↔ P_succ u ∧ u.getLsbD (targs ⟨k, hk⟩).val = false := by
      intro u
      constructor
      · intro h
        refine ⟨fun q hq => h q (fun i => hq ⟨i.val, by omega⟩), h (targs ⟨k, hk⟩) (fun i heq => ?_)⟩
        have := congrArg Fin.val (hinj heq)
        dsimp at this; omega
      · rintro ⟨hs, hk0⟩ q hq
        by_cases hqk : q = targs ⟨k, hk⟩
        · subst hqk; exact hk0
        · apply hs q; intro i
          by_cases hik : i.val < k
          · exact hq ⟨i.val, hik⟩
          · have : i.val = k := by omega
            have hfin : (⟨i.val, by omega⟩ : Fin K) = ⟨k, hk⟩ := Fin.ext this
            rw [hfin]; exact Ne.symm hqk
    have hP_succ_flip : P_succ (flipBit w (targs ⟨k, hk⟩)) ↔ P_succ w := by
      constructor <;> intro h q hq
      · have hne : q.val ≠ (targs ⟨k, hk⟩).val := fun heq =>
          hq ⟨k, Nat.lt_succ_self k⟩ (Fin.ext heq.symm)
        have h1 := h q hq
        rwa [getLsbD_flipBit w (targs ⟨k, hk⟩) q.val q.isLt, ite_eq_right hne] at h1
      · have hne : q.val ≠ (targs ⟨k, hk⟩).val := fun heq =>
          hq ⟨k, Nat.lt_succ_self k⟩ (Fin.ext heq.symm)
        rw [getLsbD_flipBit w (targs ⟨k, hk⟩) q.val q.isLt, ite_eq_right hne]
        exact h q hq
    rw [ih (Nat.le_of_succ_le hk) w, ih (Nat.le_of_succ_le hk) (flipBit w (targs ⟨k, hk⟩))]
    change (if w.getLsbD (targs ⟨k, hk⟩).val = true then
        (Real.sin (idealAngleRad p k (readTargs targs w)) : ℂ) *
          (if P_prev (flipBit w (targs ⟨k, hk⟩)) then
            (Real.sqrt (prefixMass p k (readTargs targs (flipBit w (targs ⟨k, hk⟩)))) : ℂ) else 0) +
        (Real.cos (idealAngleRad p k (readTargs targs w)) : ℂ) *
          (if P_prev w then (Real.sqrt (prefixMass p k (readTargs targs w)) : ℂ) else 0)
      else
        (Real.cos (idealAngleRad p k (readTargs targs w)) : ℂ) *
          (if P_prev w then (Real.sqrt (prefixMass p k (readTargs targs w)) : ℂ) else 0) -
        (Real.sin (idealAngleRad p k (readTargs targs w)) : ℂ) *
          (if P_prev (flipBit w (targs ⟨k, hk⟩)) then
            (Real.sqrt (prefixMass p k (readTargs targs (flipBit w (targs ⟨k, hk⟩)))) : ℂ) else 0)) =
      if P_succ w then (Real.sqrt (prefixMass p (k + 1) (readTargs targs w)) : ℂ) else 0
    have hpm_flip : prefixMass p k (readTargs targs (flipBit w (targs ⟨k, hk⟩))) =
        prefixMass p k (readTargs targs w) := by
      apply prefixMass_congr_lt; intro i hi
      have hik : i < K := by omega
      rw [getLsbD_readTargs targs _ i hik, getLsbD_readTargs targs _ i hik]
      have hne : (targs ⟨i, hik⟩).val ≠ (targs ⟨k, hk⟩).val := fun h => by
        have := congrArg Fin.val (hinj (Fin.ext h)); dsimp at this; omega
      rw [getLsbD_flipBit w (targs ⟨k, hk⟩) (targs ⟨i, hik⟩).val (targs ⟨i, hik⟩).isLt, ite_eq_right hne]
    rw [hpm_flip]
    by_cases hPs : P_succ w
    · rw [ite_eq_left hPs]
      have hPsf : P_succ (flipBit w (targs ⟨k, hk⟩)) := hP_succ_flip.mpr hPs
      have hbit_rt : (readTargs targs w).getLsbD k = w.getLsbD (targs ⟨k, hk⟩).val :=
        getLsbD_readTargs targs w k hk
      cases hwk : w.getLsbD (targs ⟨k, hk⟩).val
      · have hPw : P_prev w := (hP_prev_iff w).mpr ⟨hPs, hwk⟩
        have hPwf : ¬P_prev (flipBit w (targs ⟨k, hk⟩)) := fun h => by
          have h0 := ((hP_prev_iff _).mp h).2
          rw [getLsbD_flipBit w (targs ⟨k, hk⟩) (targs ⟨k, hk⟩).val (targs ⟨k, hk⟩).isLt,
            ite_eq_left rfl, hwk] at h0
          simp at h0
        simp only [Bool.false_eq_true, ↓reduceIte, hPw, hPwf, mul_zero, sub_zero]
        rw [cos_idealAngleRad p hp k, ← Complex.ofReal_mul, prefixMass_succ, hbit_rt, hwk]
        congr 1
        by_cases hm0 : prefixMass p k (readTargs targs w) = 0
        · have hbm0 : prefixBitMass p k (readTargs targs w) false = 0 := by
            have hadd := prefixBitMass_add p k (readTargs targs w)
            have h0 := prefixBitMass_nonneg p hp k (readTargs targs w) false
            have h1 := prefixBitMass_nonneg p hp k (readTargs targs w) true
            linarith
          rw [hm0, hbm0, Real.sqrt_zero, mul_zero]
        · have hpos : 0 < prefixMass p k (readTargs targs w) :=
            lt_of_le_of_ne (prefixMass_nonneg p hp k _) (Ne.symm hm0)
          simp only [condProb0, hm0, ↓reduceIte]
          rw [← Real.sqrt_mul (div_nonneg (prefixBitMass_nonneg p hp k _ false) (le_of_lt hpos)),
            div_mul_cancel₀ _ (ne_of_gt hpos)]
      · have hPw : ¬P_prev w := fun h => by
          have h0 := ((hP_prev_iff w).mp h).2; rw [hwk] at h0; simp at h0
        have hPwf : P_prev (flipBit w (targs ⟨k, hk⟩)) := (hP_prev_iff _).mpr ⟨hPsf, by
          rw [getLsbD_flipBit w (targs ⟨k, hk⟩) (targs ⟨k, hk⟩).val (targs ⟨k, hk⟩).isLt,
            ite_eq_left rfl, hwk]; rfl⟩
        simp only [↓reduceIte, hPw, hPwf, mul_zero, add_zero]
        rw [sin_idealAngleRad p hp k, ← Complex.ofReal_mul, prefixMass_succ, hbit_rt, hwk]
        congr 1
        by_cases hm0 : prefixMass p k (readTargs targs w) = 0
        · have hbm0 : prefixBitMass p k (readTargs targs w) true = 0 := by
            have hadd := prefixBitMass_add p k (readTargs targs w)
            have h0 := prefixBitMass_nonneg p hp k (readTargs targs w) false
            have h1 := prefixBitMass_nonneg p hp k (readTargs targs w) true
            linarith
          rw [hm0, hbm0, Real.sqrt_zero, mul_zero]
        · have hpos : 0 < prefixMass p k (readTargs targs w) :=
            lt_of_le_of_ne (prefixMass_nonneg p hp k _) (Ne.symm hm0)
          simp only [condProb0, hm0, ↓reduceIte]
          have hsub : 1 - prefixBitMass p k (readTargs targs w) false / prefixMass p k (readTargs targs w) =
              prefixBitMass p k (readTargs targs w) true / prefixMass p k (readTargs targs w) := by
            have hadd := prefixBitMass_add p k (readTargs targs w)
            field_simp [ne_of_gt hpos]; linarith
          rw [hsub, ← Real.sqrt_mul (div_nonneg (prefixBitMass_nonneg p hp k _ true) (le_of_lt hpos)),
            div_mul_cancel₀ _ (ne_of_gt hpos)]
    · have hPsf : ¬P_succ (flipBit w (targs ⟨k, hk⟩)) := fun h => hPs (hP_succ_flip.mp h)
      have hPw : ¬P_prev w := fun h => hPs ((hP_prev_iff w).mp h).1
      have hPwf : ¬P_prev (flipBit w (targs ⟨k, hk⟩)) := fun h => hPsf ((hP_prev_iff _).mp h).1
      simp [hPs, hPw, hPwf]

/-- At `k = K`, `exactGROp targs p K le_rfl *ᵥ Ket.zero n = groverTargetKet targs p` **EXACTLY**! -/
theorem exactGROp_full_zero_eq {n K : ℕ} (targs : Fin K → Fin n) (hinj : Function.Injective targs)
    (p : BitVec K → ℝ) (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y : BitVec K, p y = 1) :
    exactGROp targs p K le_rfl *ᵥ Ket.zero n = groverTargetKet targs p := by
  funext w
  rw [exactGROp_zero_eq targs hinj p hp hsum K le_rfl w, prefixMass_full]
  rfl

/-! ## 2. Exact Action of `idealKleinRoundOp` & Quantized `idealKleinPrepOp` (`hnear ≤ K * π / 2^j`) -/

/-- Predicate that a `BoolSLP` `slp` reversibly computes `f w : ℕ` into zeroed `angleWires`
(leaving all other wires unchanged, and with `f` independent of `targ` and `angleWires`). -/
structure AngleSLPSpec {n j : ℕ} (slp : List (BoolGate n))
    (angleWires : Fin j → Fin n) (targ : Fin n) (f : BitVec n → ℕ) : Prop where
  other_unchanged : ∀ (w : BitVec n) (q : Fin n), (∀ b : Fin j, angleWires b ≠ q) →
    (evalBoolSLP slp w).getLsbD q.val = w.getLsbD q.val
  angle_written : ∀ w : BitVec n, (∀ b : Fin j, w.getLsbD (angleWires b).val = false) →
    angleRegVal angleWires (evalBoolSLP slp w) = f w
  f_indep_targ : ∀ w : BitVec n, f (flipBit w targ) = f w
  comm_flipBit : ∀ w : BitVec n, evalBoolSLP slp (flipBit w targ) = flipBit (evalBoolSLP slp w) targ

private lemma boolSLP_mulVec_apply {n : ℕ} (prog : List (BoolGate n)) (ψ : Ket n) (y : BitVec n) :
    (circuitOperator (boolSLPToPlaced prog) *ᵥ ψ) y = ψ (evalBoolSLP prog.reverse y) := by
  have hbasis : ∀ x : BitVec n,
      (circuitOperator (boolSLPToPlaced prog) *ᵥ basisKet x) y =
      if y = evalBoolSLP prog x then (1 : ℂ) else 0 := fun x => by
    rw [circuitOperator_boolSLPToPlaced_mulVec_basisKet prog x]
    simp [basisKet, Pi.single_apply]
  have hcol : ∀ x : BitVec n, circuitOperator (boolSLPToPlaced prog) y x =
      if y = evalBoolSLP prog x then (1 : ℂ) else 0 := fun x => by
    have h1 := hbasis x
    simpa [basisKet, Matrix.mulVec_single] using h1
  simp only [Matrix.mulVec, dotProduct, hcol]
  rw [Finset.sum_eq_single (evalBoolSLP prog.reverse y)]
  · have hrev : evalBoolSLP prog (evalBoolSLP prog.reverse y) = y := by
      have h := evalBoolSLP_reverse_self prog.reverse y
      simpa [List.reverse_reverse] using h
    rw [hrev, ite_eq_left rfl, one_mul]
  · intro x _ hx
    have hne : y ≠ evalBoolSLP prog x := fun heq => by
      apply hx
      rw [heq, evalBoolSLP_reverse_self prog x]
    rw [ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem idealKleinRoundOp_mulVec_of_spec {n j : ℕ}
    (slp : List (BoolGate n)) (angleWires : Fin j → Fin n) (targ : Fin n)
    (hdisj : ∀ b : Fin j, angleWires b ≠ targ)
    (f : BitVec n → ℕ) (hspec : AngleSLPSpec slp angleWires targ f)
    (ψ : Ket n) (hψ0 : ∀ w : BitVec n, (∃ b : Fin j, w.getLsbD (angleWires b).val = true) → ψ w = 0) :
    idealKleinRoundOp slp angleWires targ *ᵥ ψ =
      ctrlRotSingleOp targ (fun w => Real.pi * ((f w : ℝ) / (2 : ℝ) ^ j)) *ᵥ ψ := by
  have hind : ∀ w, Real.pi * ((f (flipBit w targ) : ℝ) / (2 : ℝ) ^ j) =
      Real.pi * ((f w : ℝ) / (2 : ℝ) ^ j) := fun w => by rw [hspec.f_indep_targ w]
  unfold idealKleinRoundOp
  rw [idealBitByBitRotOp_eq_ctrlRotSingleOp angleWires targ hdisj]
  funext y
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    boolSLP_mulVec_apply slp.reverse, List.reverse_reverse,
    ctrlRotSingleOp_mulVec targ _ (fun w => by
      rw [angleRegVal_flipBit angleWires targ hdisj w]),
    boolSLP_mulVec_apply slp, boolSLP_mulVec_apply slp,
    evalBoolSLP_reverse_self slp,
    ctrlRotSingleOp_mulVec targ _ hind]
  have hbit_y : (evalBoolSLP slp y).getLsbD targ.val = y.getLsbD targ.val :=
    hspec.other_unchanged y targ hdisj
  have hrev_flip : evalBoolSLP slp.reverse (flipBit (evalBoolSLP slp y) targ) = flipBit y targ := by
    rw [← hspec.comm_flipBit y, evalBoolSLP_reverse_self slp]
  rw [hbit_y, hrev_flip]
  by_cases hang0 : ∀ b : Fin j, y.getLsbD (angleWires b).val = false
  · rw [hspec.angle_written y hang0]
  · push Not at hang0
    obtain ⟨b0, hb0⟩ := hang0
    have hb0t : y.getLsbD (angleWires b0).val = true := Bool.eq_true_of_not_eq_false hb0
    have hψy : ψ y = 0 := hψ0 y ⟨b0, hb0t⟩
    have hψfy : ψ (flipBit y targ) = 0 := hψ0 (flipBit y targ) ⟨b0, by
      have hne : (angleWires b0).val ≠ targ.val := fun h => hdisj b0 (Fin.ext h)
      rw [getLsbD_flipBit y targ (angleWires b0).val (angleWires b0).isLt, ite_eq_right hne, hb0t]⟩
    rw [hψy, hψfy]
    cases y.getLsbD targ.val <;> simp

/-- **End-to-End `hnear` Theorem for `idealKleinPrepOp`**:
If `angleSLPs k` satisfies `AngleSLPSpec (angleSLPs k) angleWires (targs k) (quantAngleNat j p k)`
for every round `k : Fin (r * b)` (with `angleWires` disjoint from all `targs`), then:
```lean
ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n - groverTargetKet targs p)
  ≤ (r * b) * (Real.pi / 2 ^ j)
```
At `r * b ≤ 2304 * 15` and `j = 28`, this directly discharges **`hnear ≤ 2^(-10)`**! -/
theorem ketNorm_idealKleinPrepOp_sub_target_le {n r b j : ℕ}
    (angleSLPs : Fin (r * b) → List (BoolGate n))
    (angleWires : Fin j → Fin n) (targs : Fin (r * b) → Fin n)
    (hinj : Function.Injective targs)
    (hdisj : ∀ round : Fin (r * b), ∀ bit : Fin j, angleWires bit ≠ targs round)
    (p : BitVec (r * b) → ℝ) (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y : BitVec (r * b), p y = 1)
    (hspec : ∀ round : Fin (r * b),
      AngleSLPSpec (angleSLPs round) angleWires (targs round)
        (fun w => quantAngleNat j p round.val (readTargs targs w))) :
    ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n -
        groverTargetKet targs p) ≤
      ((r * b : ℕ) : ℝ) * (Real.pi / (2 : ℝ) ^ j) := by
  -- Prove by induction on `k ≤ r * b` that the `k`-round prefix of `idealKleinPrepOp` on `Ket.zero n`
  -- is within `k * (π / 2^j)` of `exactGROp targs p k hk *ᵥ Ket.zero n` AND supported on zero `angleWires`!
  have hprefix : ∀ (k : ℕ) (hk : k ≤ r * b),
      let U_k : Matrix (BitVec n) (BitVec n) ℂ :=
        ((List.finRange (r * b)).take k).foldl
          (fun A round => idealKleinRoundOp (angleSLPs round) angleWires (targs round) * A) 1
      (∀ w : BitVec n, (∃ bit : Fin j, w.getLsbD (angleWires bit).val = true) → (U_k *ᵥ Ket.zero n) w = 0) ∧
      ketNorm (U_k *ᵥ Ket.zero n - exactGROp targs p k hk *ᵥ Ket.zero n) ≤
        (k : ℝ) * (Real.pi / (2 : ℝ) ^ j) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [List.take_zero, List.foldl_nil, exactGROp, Matrix.one_mulVec, sub_self,
        Nat.cast_zero, zero_mul]
      refine ⟨fun w ⟨bit, hbit⟩ => ?_, by simp [ketNorm]⟩
      have hne0 : w ≠ 0#n := fun h => by subst h; simp at hbit
      simp [Ket.zero, hne0]
    | succ k ih =>
      intro hk
      obtain ⟨hsupp_prev, herr_prev⟩ := ih (Nat.le_of_succ_le hk)
      let U_prev : Matrix (BitVec n) (BitVec n) ℂ :=
        ((List.finRange (r * b)).take k).foldl
          (fun A round => idealKleinRoundOp (angleSLPs round) angleWires (targs round) * A) 1
      have htake : (List.finRange (r * b)).take (k + 1) =
          (List.finRange (r * b)).take k ++ [⟨k, hk⟩] := by
        have hlen : k < (List.finRange (r * b)).length := by
          rw [List.length_finRange]; exact Nat.lt_of_succ_le hk
        rw [List.take_succ_eq_append_getElem hlen]
        simp
      have hU_eq : ((List.finRange (r * b)).take (k + 1)).foldl
            (fun A round => idealKleinRoundOp (angleSLPs round) angleWires (targs round) * A) 1 =
          idealKleinRoundOp (angleSLPs ⟨k, hk⟩) angleWires (targs ⟨k, hk⟩) * U_prev := by
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [hU_eq, ← Matrix.mulVec_mulVec]
      rw [idealKleinRoundOp_mulVec_of_spec (angleSLPs ⟨k, hk⟩) angleWires (targs ⟨k, hk⟩)
        (hdisj ⟨k, hk⟩) _ (hspec ⟨k, hk⟩) (U_prev *ᵥ Ket.zero n) hsupp_prev]
      let α_q : BitVec n → ℝ := fun w =>
        Real.pi * ((quantAngleNat j p k (readTargs targs w) : ℝ) / (2 : ℝ) ^ j)
      let α_ex : BitVec n → ℝ := fun w => idealAngleRad p k (readTargs targs w)
      have hα_q_ind : ∀ w, α_q (flipBit w (targs ⟨k, hk⟩)) = α_q w := fun w => by
        dsimp only [α_q]; rw [(hspec ⟨k, hk⟩).f_indep_targ w]
      have hα_ex_ind : ∀ w, α_ex (flipBit w (targs ⟨k, hk⟩)) = α_ex w := fun w =>
        idealAngleRad_flipBit targs hinj p ⟨k, hk⟩ w
      constructor
      · intro w ⟨bit, hbit⟩
        rw [ctrlRotSingleOp_mulVec (targs ⟨k, hk⟩) α_q hα_q_ind]
        have hne : (angleWires bit).val ≠ (targs ⟨k, hk⟩).val := fun h => hdisj ⟨k, hk⟩ bit (Fin.ext h)
        have h0a := hsupp_prev w ⟨bit, hbit⟩
        have h0b := hsupp_prev (flipBit w (targs ⟨k, hk⟩)) ⟨bit, by
          rw [getLsbD_flipBit w (targs ⟨k, hk⟩) (angleWires bit).val (angleWires bit).isLt,
            ite_eq_right hne, hbit]⟩
        rw [h0a, h0b]; cases w.getLsbD (targs ⟨k, hk⟩).val <;> simp
      · unfold exactGROp
        rw [← Matrix.mulVec_mulVec]
        let ψ_prev := U_prev *ᵥ Ket.zero n
        let φ_prev := exactGROp targs p k (Nat.le_of_succ_le hk) *ᵥ Ket.zero n
        have htri : ketNorm (ctrlRotSingleOp (targs ⟨k, hk⟩) α_q *ᵥ ψ_prev -
            ctrlRotSingleOp (targs ⟨k, hk⟩) α_ex *ᵥ φ_prev) ≤
          ketNorm (ctrlRotSingleOp (targs ⟨k, hk⟩) α_q *ᵥ (ψ_prev - φ_prev)) +
          ketNorm ((ctrlRotSingleOp (targs ⟨k, hk⟩) α_q - ctrlRotSingleOp (targs ⟨k, hk⟩) α_ex) *ᵥ φ_prev) := by
          have heq : ctrlRotSingleOp (targs ⟨k, hk⟩) α_q *ᵥ ψ_prev -
              ctrlRotSingleOp (targs ⟨k, hk⟩) α_ex *ᵥ φ_prev =
            ctrlRotSingleOp (targs ⟨k, hk⟩) α_q *ᵥ (ψ_prev - φ_prev) +
            (ctrlRotSingleOp (targs ⟨k, hk⟩) α_q - ctrlRotSingleOp (targs ⟨k, hk⟩) α_ex) *ᵥ φ_prev := by
            rw [Matrix.mulVec_sub, Matrix.sub_mulVec]; abel
          rw [heq]; exact ketNorm_add_le _ _
        have hterm1 : ketNorm (ctrlRotSingleOp (targs ⟨k, hk⟩) α_q *ᵥ (ψ_prev - φ_prev)) =
            ketNorm (ψ_prev - φ_prev) :=
          ketNorm_unitary_mulVec (ctrlRotSingleOp_isUnitary (targs ⟨k, hk⟩) α_q hα_q_ind) _
        have hφ_norm : ketNorm φ_prev = 1 := by
          dsimp only [φ_prev]
          rw [ketNorm_unitary_mulVec (exactGROp_isUnitary targs hinj p k (Nat.le_of_succ_le hk)),
            ketNorm_zero_ket]
        have hterm2 : ketNorm ((ctrlRotSingleOp (targs ⟨k, hk⟩) α_q -
            ctrlRotSingleOp (targs ⟨k, hk⟩) α_ex) *ᵥ φ_prev) ≤ Real.pi / (2 : ℝ) ^ j := by
          have hlip := ketNorm_ctrlRotSingleOp_sub_le (targs ⟨k, hk⟩) α_q α_ex hα_q_ind hα_ex_ind
            (Real.pi / (2 : ℝ) ^ j) (div_nonneg (le_of_lt Real.pi_pos) (by positivity))
            (fun w => abs_quantAngle_sub_ideal_le j p k (readTargs targs w)) φ_prev
          rwa [hφ_norm, mul_one] at hlip
        have hcast : ((k + 1 : ℕ) : ℝ) * (Real.pi / (2 : ℝ) ^ j) =
            (k : ℝ) * (Real.pi / (2 : ℝ) ^ j) + Real.pi / (2 : ℝ) ^ j := by
          push_cast; ring
        linarith
  have hfull := (hprefix (r * b) le_rfl).2
  have htake_all : (List.finRange (r * b)).take (r * b) = List.finRange (r * b) := by
    rw [List.take_of_length_le]; simp
  rw [htake_all, exactGROp_full_zero_eq targs hinj p hp hsum] at hfull
  exact hfull

end QL.MLKEMn256

end
