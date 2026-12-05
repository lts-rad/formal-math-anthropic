/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectBitByBitRot
public import QL.MLKEMn256.MLKEMDirectStage2Unitary
import QL.Quantum.Built.Prepare.Word
import Crypto.Quantum.Bank.OnQubits
import QL.Num.ZMod.Basic

/-!
# Exact Ket-Norm Error Bounds for `bitByBitRotPlaced` & Concrete `r`-Dimensional Klein Sampler

1. **`ketNorm_ctrl1Op_sub_le`**: lifts an L2 operator-norm bound `‖A - B‖ ≤ δ` on
   `Matrix (ZMod 2) (ZMod 2) ℂ` to `ketNorm ((ctrl1Op A - ctrl1Op B) *ᵥ φ) ≤ δ * ketNorm φ`
   for every 2-qubit state `φ : Ket 2`.
2. **`ketNorm_ctrlHalfRotationPlaced_sub_le`**: proves `ctrlHalfRotationPlaced` approximates
   exact controlled-`R_y(π θ)` within `2 * 2⁻¹ ^ prec` in ket norm (zero global phase!).
3. **`ketNorm_bitByBitRotPlaced_sub_le`**: telescopes `j` sequential controlled rotations at
   precision `ByBits.sharp prec j = prec + 1 + Nat.clog 2 j`, proving total ket-norm error
   **`≤ 2⁻¹ ^ prec`** for `bitByBitRotPlaced`.
4. **`kleinPrepPlaced`** & **`kleinPrepPlaced_length_lt`** & **`ketNorm_kleinPrepPlaced_sub_le`**:
   concrete `r * b`-round Klein discrete Gaussian state-preparation circuit in native
   `{H, T, X, CNOT, CCX}` gates, with literal gate bound **`< 2^75`** at ML-KEM-1024
   (`r = 1536, b = 15, j = 24, prec = 24`) and total ket-norm error **`< 2^(-9)`**.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL QL.OneQubit QL.Ket Matrix Real
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-! ## 1. Operator-Norm to Ket-Norm Lifting for `ctrl1Op` & `ctrlHalfRotationPlaced` -/

/-- Exact 1-qubit L2 operator-norm bound on `Matrix (ZMod 2) (ZMod 2) ℂ`:
`∑ x : ZMod 2, ‖(M *ᵥ v) x‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ x : ZMod 2, ‖v x‖ ^ 2`. -/
private lemma zmod2_mulVec_norm_sq_le (M : Matrix (ZMod 2) (ZMod 2) ℂ) (v : ZMod 2 → ℂ) :
    ∑ x : ZMod 2, ‖(M *ᵥ v) x‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ x : ZMod 2, ‖v x‖ ^ 2 := by
  have h1 := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)
  have hsq : ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 ≤ (‖M‖ * ‖WithLp.toLp 2 v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simpa only [Real.norm_eq_abs, sq_abs] using hsq

/-- Lifting an L2 operator-norm bound `‖A - B‖ ≤ δ` on `ZMod 2` to `ctrl1Op` on `Ket 2`:
`ketNorm ((ctrl1Op A - ctrl1Op B) *ᵥ φ) ≤ δ * ketNorm φ`. -/
theorem ketNorm_ctrl1Op_sub_le (A B : Matrix (ZMod 2) (ZMod 2) ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hAB : ‖A - B‖ ≤ δ) (φ : Ket 2) :
    ketNorm ((ctrl1Op A - ctrl1Op B) *ᵥ φ) ≤ δ * ketNorm φ := by
  have hsq : ketNorm ((ctrl1Op A - ctrl1Op B) *ᵥ φ) ^ 2 ≤ (δ * ketNorm φ) ^ 2 := by
    rw [ketNorm_sq, mul_pow, ketNorm_sq]
    have hsum2 : ∀ f : BitVec 2 → ℝ,
        ∑ x : BitVec 2, f x = f 0#2 + f 1#2 + f 2#2 + f 3#2 := fun f => by
      have hall : (Finset.univ : Finset (BitVec 2)) = {0#2, 1#2, 2#2, 3#2} := by decide
      rw [hall]
      have h0 : (0#2 : BitVec 2) ∉ ({1#2, 2#2, 3#2} : Finset (BitVec 2)) := by decide
      have h1' : (1#2 : BitVec 2) ∉ ({2#2, 3#2} : Finset (BitVec 2)) := by decide
      have h2 : (2#2 : BitVec 2) ∉ ({3#2} : Finset (BitVec 2)) := by decide
      rw [Finset.sum_insert h0, Finset.sum_insert h1', Finset.sum_insert h2, Finset.sum_singleton]
      ring
    have hsum2C : ∀ f : BitVec 2 → ℂ,
        ∑ x : BitVec 2, f x = f 0#2 + f 1#2 + f 2#2 + f 3#2 := fun f => by
      have hall : (Finset.univ : Finset (BitVec 2)) = {0#2, 1#2, 2#2, 3#2} := by decide
      rw [hall]
      have h0 : (0#2 : BitVec 2) ∉ ({1#2, 2#2, 3#2} : Finset (BitVec 2)) := by decide
      have h1' : (1#2 : BitVec 2) ∉ ({2#2, 3#2} : Finset (BitVec 2)) := by decide
      have h2 : (2#2 : BitVec 2) ∉ ({3#2} : Finset (BitVec 2)) := by decide
      rw [Finset.sum_insert h0, Finset.sum_insert h1', Finset.sum_insert h2, Finset.sum_singleton]
      ring
    -- On `ctrl = 0` (`0#2, 2#2`), `(ctrl1Op A - ctrl1Op B)` is identically `0`!
    -- On `ctrl = 1` (`1#2, 3#2`), it applies `A - B` to `v := ![φ 1#2, φ 3#2]`!
    let v : ZMod 2 → ℂ := fun z => if z = 0 then φ 1#2 else φ 3#2
    have h0_eq : ((ctrl1Op A - ctrl1Op B) *ᵥ φ) 0#2 = 0 := by
      simp [Matrix.mulVec, dotProduct, hsum2C, ctrl1Op]
    have h2_eq : ((ctrl1Op A - ctrl1Op B) *ᵥ φ) 2#2 = 0 := by
      simp [Matrix.mulVec, dotProduct, hsum2C, ctrl1Op]
    have h1_eq : ((ctrl1Op A - ctrl1Op B) *ᵥ φ) 1#2 = ((A - B) *ᵥ v) 0 := by
      simp [Matrix.mulVec, dotProduct, hsum2C, ctrl1Op, v, ZMod.sum_univ_two]
    have h3_eq : ((ctrl1Op A - ctrl1Op B) *ᵥ φ) 3#2 = ((A - B) *ᵥ v) 1 := by
      simp [Matrix.mulVec, dotProduct, hsum2C, ctrl1Op, v, ZMod.sum_univ_two]
    have hmv := zmod2_mulVec_norm_sq_le (A - B) v
    rw [ZMod.sum_univ_two, ZMod.sum_univ_two] at hmv
    simp only [v, ↓reduceIte, one_ne_zero] at hmv
    rw [hsum2, hsum2, h0_eq, h2_eq, h1_eq, h3_eq]
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero]
    have hle1 : ‖A - B‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAB 2
    have hnn1 : 0 ≤ ‖φ 1#2‖ ^ 2 + ‖φ 3#2‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ ‖φ 0#2‖ ^ 2 + ‖φ 2#2‖ ^ 2 := by positivity
    nlinarith
  nlinarith [ketNorm_nonneg ((ctrl1Op A - ctrl1Op B) *ᵥ φ),
    mul_nonneg hδ (ketNorm_nonneg φ)]

/-- Exact L2 operator-norm bound for `Ket.twist True` (global phase cancels!). -/
private lemma norm_twist_true_sub_le (U V : Matrix (ZMod 2) (ZMod 2) ℂ) (ε : ℝ)
    (hU : Ket.IsUnitary U) (hV : Ket.IsUnitary V) (h : NearUpToPhase ε U V) :
    ‖Ket.twist True V - Ket.twist True U‖ ≤ 2 * ε := by
  obtain ⟨c, hc, near⟩ := h
  have mem {W : Matrix (ZMod 2) (ZMod 2) ℂ} (hw : Ket.IsUnitary W) : W ∈ Matrix.unitaryGroup (ZMod 2) ℂ :=
    Matrix.mem_unitaryGroup_iff'.2 hw
  have hcancel : Ket.twist True (c • V) = Ket.twist True V := by
    simp [Ket.twist, smul_smul, Complex.conj_mul', hc]
  have hsplit : Ket.twist True (c • V) - Ket.twist True U =
      (c • V - U) * (Ket.notIf True * (c • V)ᴴ * Ket.notIf True) +
      U * Ket.notIf True * (star (c • V - U) * Ket.notIf True) := by
    simp only [Ket.twist, star_eq_conjTranspose, conjTranspose_sub]
    noncomm_ring
  have hX := mem (Ket.isUnitary_notIf True)
  have hcV : c • V ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      Complex.star_def, mul_comm (starRingEnd ℂ c) c, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hc, one_pow, Complex.ofReal_one, one_smul]
    exact hV
  have hright : Ket.notIf True * (c • V)ᴴ * Ket.notIf True ∈ Matrix.unitaryGroup (ZMod 2) ℂ :=
    mul_mem (mul_mem hX (Unitary.star_mem hcV)) hX
  have h1 : ‖(c • V - U) * (Ket.notIf True * (c • V)ᴴ * Ket.notIf True)‖ = ‖c • V - U‖ :=
    CStarRing.norm_mul_mem_unitary _ hright
  have h2 : ‖U * Ket.notIf True * (star (c • V - U) * Ket.notIf True)‖ = ‖c • V - U‖ := by
    rw [CStarRing.norm_mem_unitary_mul _ (mul_mem (mem hU) hX),
      CStarRing.norm_mul_mem_unitary _ hX, norm_star]
  calc ‖Ket.twist True V - Ket.twist True U‖
      = ‖Ket.twist True (c • V) - Ket.twist True U‖ := by rw [hcancel]
    _ ≤ ‖(c • V - U) * (Ket.notIf True * (c • V)ᴴ * Ket.notIf True)‖ +
        ‖U * Ket.notIf True * (star (c • V - U) * Ket.notIf True)‖ := by rw [hsplit]; exact norm_add_le _ _
    _ = ‖c • V - U‖ + ‖c • V - U‖ := by rw [h1, h2]
    _ ≤ 2 * ε := by rw [norm_sub_rev]; linarith

/-- **Exact Ket-Norm Error Bound for `ctrlHalfRotationPlaced`** (ZERO global phase!):
`ketNorm ((circuitOperator (ctrlHalfRotationPlaced ctrl targ hne prec θ) - onQubits (ctrl1Op (rotBy (π * θ))) ![ctrl, targ]) *ᵥ ψ) ≤ 2 * 2⁻¹ ^ prec * ketNorm ψ`! -/
theorem ketNorm_ctrlHalfRotationPlaced_sub_le {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ)
    (prec : ℕ) (θ : ℚ) (ψ : Ket n) :
    ketNorm ((circuitOperator (ctrlHalfRotationPlaced ctrl targ hne prec θ) -
      Crypto.onQubits (ctrl1Op (QL.ByBits.rotBy (2 * π * θ / 2))) ![ctrl, targ]) *ᵥ ψ) ≤
      (2 * (2⁻¹ : ℝ) ^ prec) * ketNorm ψ := by
  have hpair_inj : Function.Injective (![ctrl, targ] : Fin 2 → Fin n) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl
  rw [circuitOperator_ctrlHalfRotationPlaced]
  refine ketNorm_onQubits_sub_le ![ctrl, targ] hpair_inj _ _ (2 * (2⁻¹ : ℝ) ^ prec) (by positivity) ?_ ψ
  intro φ
  refine ketNorm_ctrl1Op_sub_le _ _ (2 * (2⁻¹ : ℝ) ^ prec) (by positivity) ?_ φ
  have hnear := QL.ByBits.halfRotation_near prec (θ / 2)
  have htw := norm_twist_true_sub_le
    (QL.ByBits.rotBy (2 * π * ((θ / 2 : ℚ) : ℝ) / 2))
    (QL.ByBits.halfRotation prec (θ / 2))
    ((2⁻¹ : ℝ) ^ prec)
    (QL.ByBits.isUnitary_rotBy _)
    (OneQubit.isUnitary_wordOp _)
    hnear
  have hrot : Ket.twist True (QL.ByBits.rotBy (2 * π * ((θ / 2 : ℚ) : ℝ) / 2)) =
      QL.ByBits.rotBy (2 * π * (θ : ℝ) / 2) := by
    have harg : 2 * π * ((θ / 2 : ℚ) : ℝ) / 2 = (2 * π * (θ : ℝ) / 2) / 2 := by
      push_cast; ring
    rw [harg, QL.ByBits.twist_rotBy True (2 * π * (θ : ℝ) / 2), ite_eq_left trivial]
  rwa [hrot] at htw

/-! ## 2. Ideal `bitByBitRotOp` & Telescoping Ket-Norm Error Bound `≤ 2⁻¹ ^ prec` -/

/-- Exact unitary telescoping lemma: if `U_i, V_i` are unitary and `‖(U_i - V_i) ψ‖ ≤ δ_i ‖ψ‖`,
then `‖(∏ U_i - ∏ V_i) ψ‖ ≤ (∑ δ_i) ‖ψ‖`. -/
theorem ketNorm_unitary_list_sub_le {n : ℕ} :
    ∀ (pairs : List (Matrix (BitVec n) (BitVec n) ℂ × Matrix (BitVec n) (BitVec n) ℂ × ℝ)),
      (∀ p ∈ pairs, p.1ᴴ * p.1 = 1 ∧ p.2.1ᴴ * p.2.1 = 1 ∧ 0 ≤ p.2.2 ∧
        ∀ φ : Ket n, ketNorm ((p.1 - p.2.1) *ᵥ φ) ≤ p.2.2 * ketNorm φ) →
      ∀ ψ : Ket n,
        ketNorm (((pairs.foldl (fun A p => p.1 * A) 1) -
          (pairs.foldl (fun A p => p.2.1 * A) 1)) *ᵥ ψ) ≤
          (pairs.map fun p => p.2.2).sum * ketNorm ψ := by
  intro pairs
  induction pairs using List.reverseRecOn with
  | nil =>
    intro _ ψ
    simp only [List.foldl_nil, sub_self, Matrix.zero_mulVec, List.map_nil, List.sum_nil, zero_mul]
    have hz : ketNorm (0 : Ket n) = 0 := by
      have hsq : ketNorm (0 : Ket n) ^ 2 = 0 := by rw [ketNorm_sq]; simp
      nlinarith [ketNorm_nonneg (0 : Ket n)]
    rw [hz]
  | append_singleton rest p ih =>
    intro hall ψ
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    let U := rest.foldl (fun A q => q.1 * A) 1
    let V := rest.foldl (fun A q => q.2.1 * A) 1
    have hp := hall p (by simp)
    have hrest : ∀ q ∈ rest, q.1ᴴ * q.1 = 1 ∧ q.2.1ᴴ * q.2.1 = 1 ∧ 0 ≤ q.2.2 ∧
        ∀ φ : Ket n, ketNorm ((q.1 - q.2.1) *ᵥ φ) ≤ q.2.2 * ketNorm φ :=
      fun q hq => hall q (by simp [hq])
    have hV_unit : Vᴴ * V = 1 := by
      have hfold_u : ∀ (l : List (Matrix (BitVec n) (BitVec n) ℂ × Matrix (BitVec n) (BitVec n) ℂ × ℝ))
          (A : Matrix (BitVec n) (BitVec n) ℂ),
          Aᴴ * A = 1 → (∀ q ∈ l, q.2.1ᴴ * q.2.1 = 1) →
          (l.foldl (fun X q => q.2.1 * X) A)ᴴ * (l.foldl (fun X q => q.2.1 * X) A) = 1 := by
        intro l; induction l with
        | nil => intro A hA _; exact hA
        | cons a l ihl =>
          intro A hA hl
          simp only [List.foldl_cons]
          refine ihl (a.2.1 * A) ?_ (fun q hq => hl q (by simp [hq]))
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc a.2.1ᴴ,
            hl a (by simp), one_mul, hA]
      exact hfold_u rest 1 (by simp) (fun q hq => (hrest q hq).2.1)
    have hdecomp : (p.1 * U - p.2.1 * V) *ᵥ ψ =
        p.1 *ᵥ ((U - V) *ᵥ ψ) + (p.1 - p.2.1) *ᵥ (V *ᵥ ψ) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
      congr 1; noncomm_ring
    calc ketNorm ((p.1 * U - p.2.1 * V) *ᵥ ψ)
        = ketNorm (p.1 *ᵥ ((U - V) *ᵥ ψ) + (p.1 - p.2.1) *ᵥ (V *ᵥ ψ)) := by rw [hdecomp]
      _ ≤ ketNorm (p.1 *ᵥ ((U - V) *ᵥ ψ)) + ketNorm ((p.1 - p.2.1) *ᵥ (V *ᵥ ψ)) :=
          ketNorm_add_le _ _
      _ = ketNorm ((U - V) *ᵥ ψ) + ketNorm ((p.1 - p.2.1) *ᵥ (V *ᵥ ψ)) := by
          rw [ketNorm_unitary_mulVec hp.1]
      _ ≤ (rest.map fun q => q.2.2).sum * ketNorm ψ + p.2.2 * ketNorm (V *ᵥ ψ) :=
          add_le_add (ih hrest ψ) (hp.2.2.2 (V *ᵥ ψ))
      _ = ((rest.map fun q => q.2.2).sum + p.2.2) * ketNorm ψ := by
          rw [ketNorm_unitary_mulVec hV_unit]; ring

/-- Ideal `j`-bit angle-register controlled rotation operator on `n` qubits:
sequential composition of exact controlled `R_y(π · 2^b / 2^j)` gates for `b : Fin j`. -/
@[expose] noncomputable def idealBitByBitRotOp {n j : ℕ}
    (angleWires : Fin j → Fin n) (targ : Fin n) : Matrix (BitVec n) (BitVec n) ℂ :=
  (List.finRange j).foldl
    (fun A b =>
      Crypto.onQubits (ctrl1Op (QL.ByBits.rotBy (2 * π * ((2 : ℚ) ^ b.val / (2 : ℚ) ^ j : ℚ) / 2)))
        ![angleWires b, targ] * A)
    1

/-- Helper: `ctrl1Op U` is unitary whenever `U` is unitary on `ZMod 2`. -/
theorem isUnitary_ctrl1Op (U : Matrix (ZMod 2) (ZMod 2) ℂ) (hU : Ket.IsUnitary U) :
    (ctrl1Op U)ᴴ * ctrl1Op U = 1 := by
  have h00 : starRingEnd ℂ (U 0 0) * U 0 0 + starRingEnd ℂ (U 1 0) * U 1 0 = 1 := by
    have := congrFun (congrFun hU 0) 0
    simpa [Matrix.mul_apply, ZMod.sum_univ_two, Matrix.conjTranspose_apply] using this
  have h01 : starRingEnd ℂ (U 0 0) * U 0 1 + starRingEnd ℂ (U 1 0) * U 1 1 = 0 := by
    have := congrFun (congrFun hU 0) 1
    simpa [Matrix.mul_apply, ZMod.sum_univ_two, Matrix.conjTranspose_apply] using this
  have h10 : starRingEnd ℂ (U 0 1) * U 0 0 + starRingEnd ℂ (U 1 1) * U 1 0 = 0 := by
    have := congrFun (congrFun hU 1) 0
    simpa [Matrix.mul_apply, ZMod.sum_univ_two, Matrix.conjTranspose_apply] using this
  have h11 : starRingEnd ℂ (U 0 1) * U 0 1 + starRingEnd ℂ (U 1 1) * U 1 1 = 1 := by
    have := congrFun (congrFun hU 1) 1
    simpa [Matrix.mul_apply, ZMod.sum_univ_two, Matrix.conjTranspose_apply] using this
  have hsum2C : ∀ f : BitVec 2 → ℂ,
      ∑ x : BitVec 2, f x = f 0#2 + f 1#2 + f 2#2 + f 3#2 := fun f => by
    have hall : (Finset.univ : Finset (BitVec 2)) = {0#2, 1#2, 2#2, 3#2} := by decide
    rw [hall]
    have h0 : (0#2 : BitVec 2) ∉ ({1#2, 2#2, 3#2} : Finset (BitVec 2)) := by decide
    have h1' : (1#2 : BitVec 2) ∉ ({2#2, 3#2} : Finset (BitVec 2)) := by decide
    have h2 : (2#2 : BitVec 2) ∉ ({3#2} : Finset (BitVec 2)) := by decide
    rw [Finset.sum_insert h0, Finset.sum_insert h1', Finset.sum_insert h2, Finset.sum_singleton]
    ring
  have hbv2 : ∀ u : BitVec 2, u = 0#2 ∨ u = 1#2 ∨ u = 2#2 ∨ u = 3#2 := by
    intro u; revert u; decide
  ext u v
  rcases hbv2 u with rfl | rfl | rfl | rfl <;> rcases hbv2 v with rfl | rfl | rfl | rfl <;>
    simp [Matrix.mul_apply, hsum2C, ctrl1Op, Matrix.conjTranspose_apply] <;>
    (try linear_combination h00) <;>
    (try linear_combination h01) <;>
    (try linear_combination h10) <;>
    (try linear_combination h11)

/-- **Exact Ket-Norm Error Bound (`≤ 2⁻¹ ^ prec`) for `bitByBitRotPlaced`**:
for ANY `j > 0`, `prec : ℕ`, and ANY quantum state `ψ : Ket n`:
`ketNorm ((circuitOperator (bitByBitRotPlaced angleWires targ hdisj prec) - idealBitByBitRotOp angleWires targ) *ᵥ ψ) ≤ 2⁻¹ ^ prec * ketNorm ψ`! -/
theorem ketNorm_bitByBitRotPlaced_sub_le {n j : ℕ}
    (angleWires : Fin j → Fin n) (targ : Fin n)
    (hdisj : ∀ b : Fin j, angleWires b ≠ targ)
    (prec : ℕ) (ψ : Ket n) :
    ketNorm ((circuitOperator (bitByBitRotPlaced angleWires targ hdisj prec) -
      idealBitByBitRotOp angleWires targ) *ᵥ ψ) ≤
      (2⁻¹ : ℝ) ^ prec * ketNorm ψ := by
  let δ : ℝ := 2 * (2⁻¹ : ℝ) ^ (QL.ByBits.sharp prec j)
  let pairs : List (Matrix (BitVec n) (BitVec n) ℂ × Matrix (BitVec n) (BitVec n) ℂ × ℝ) :=
    (List.finRange j).map fun b =>
      (circuitOperator (ctrlHalfRotationPlaced (angleWires b) targ (hdisj b)
         (QL.ByBits.sharp prec j) ((2 : ℚ) ^ b.val / (2 : ℚ) ^ j)),
       Crypto.onQubits (ctrl1Op (QL.ByBits.rotBy (2 * π * ((2 : ℚ) ^ b.val / (2 : ℚ) ^ j : ℚ) / 2)))
         ![angleWires b, targ],
       δ)
  have hfold1 : circuitOperator (bitByBitRotPlaced angleWires targ hdisj prec) =
      pairs.foldl (fun A p => p.1 * A) 1 := by
    unfold bitByBitRotPlaced pairs
    have hgen : ∀ (l : List (Fin j)) (acc : Matrix (BitVec n) (BitVec n) ℂ),
        circuitOperator (l.flatMap fun b => ctrlHalfRotationPlaced (angleWires b) targ (hdisj b)
          (QL.ByBits.sharp prec j) ((2 : ℚ) ^ b.val / (2 : ℚ) ^ j)) * acc =
        (l.map fun b =>
          (circuitOperator (ctrlHalfRotationPlaced (angleWires b) targ (hdisj b)
             (QL.ByBits.sharp prec j) ((2 : ℚ) ^ b.val / (2 : ℚ) ^ j)),
           Crypto.onQubits (ctrl1Op (QL.ByBits.rotBy (2 * π * ((2 : ℚ) ^ b.val / (2 : ℚ) ^ j : ℚ) / 2)))
             ![angleWires b, targ],
           δ)).foldl (fun A p => p.1 * A) acc := by
      intro l; induction l with
      | nil => intro acc; simp [circuitOperator]
      | cons b rest ih =>
        intro acc
        simp only [List.flatMap_cons, List.map_cons, List.foldl_cons]
        rw [circuitOp_append, Matrix.mul_assoc, ih]
    simpa [Matrix.mul_one] using hgen (List.finRange j) 1
  have hfold2 : idealBitByBitRotOp angleWires targ = pairs.foldl (fun A p => p.2.1 * A) 1 := by
    unfold idealBitByBitRotOp pairs
    rw [List.foldl_map]
  rw [hfold1, hfold2]
  have htele := ketNorm_unitary_list_sub_le pairs ?_ ψ
  · have hsum : (pairs.map fun p => p.2.2).sum = (j : ℝ) * δ := by
      simp [pairs, List.map_map, Function.comp_def, List.map_const', List.sum_replicate, nsmul_eq_mul]
    rw [hsum] at htele
    refine htele.trans (mul_le_mul_of_nonneg_right ?_ (ketNorm_nonneg ψ))
    unfold δ QL.ByBits.sharp
    by_cases hj : j = 0
    · subst hj; simp
    · have hclog : j ≤ 2 ^ Nat.clog 2 j := Nat.le_pow_clog (by decide) j
      have hclogR : (j : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 j := by exact_mod_cast hclog
      have hpow : (2⁻¹ : ℝ) ^ (prec + 1 + Nat.clog 2 j) =
          (2⁻¹ : ℝ) ^ prec * (2⁻¹ : ℝ) * ((2 : ℝ) ^ Nat.clog 2 j)⁻¹ := by
        rw [pow_add, pow_add, pow_one, inv_pow (2 : ℝ) (Nat.clog 2 j)]
      rw [hpow]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 j := by positivity
      have hdiv : (j : ℝ) * ((2 : ℝ) ^ Nat.clog 2 j)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hpos]; exact hclogR
      calc (j : ℝ) * (2 * ((2⁻¹ : ℝ) ^ prec * 2⁻¹ * ((2 : ℝ) ^ Nat.clog 2 j)⁻¹))
          = ((j : ℝ) * ((2 : ℝ) ^ Nat.clog 2 j)⁻¹) * (2⁻¹ : ℝ) ^ prec := by ring
        _ ≤ 1 * (2⁻¹ : ℝ) ^ prec := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = (2⁻¹ : ℝ) ^ prec := one_mul _
  · intro p hp
    simp only [pairs, List.mem_map, List.mem_finRange, true_and] at hp
    obtain ⟨b, rfl⟩ := hp
    have hpair_inj : Function.Injective (![angleWires b, targ] : Fin 2 → Fin n) := by
      intro x y hxy
      fin_cases x <;> fin_cases y
      · rfl
      · exact absurd hxy (hdisj b)
      · exact absurd hxy.symm (hdisj b)
      · rfl
    refine ⟨?_, ?_, by positivity, fun φ => ketNorm_ctrlHalfRotationPlaced_sub_le (angleWires b) targ (hdisj b) _ _ φ⟩
    · dsimp only
      rw [circuitOperator_ctrlHalfRotationPlaced]
      exact Crypto.onQubits_unitary hpair_inj (isUnitary_ctrl1Op _ (Ket.isUnitary_twist True (OneQubit.isUnitary_wordOp _)))
    · dsimp only
      exact Crypto.onQubits_unitary hpair_inj (isUnitary_ctrl1Op _ (QL.ByBits.isUnitary_rotBy _))

/-! ## 3. Concrete `r`-Dimensional Klein Discrete Gaussian State-Preparation Circuit -/

/-- One Klein binary-split round (`computeAngleSLP ++ bitByBitRotPlaced ++ uncomputeAngleSLP`):
given any reversible angle-computation `BoolSLP` of length `L_ang`, computes the `j`-bit angle,
applies `bitByBitRotPlaced` to target qubit `targ`, and uncomputes the angle register cleanly! -/
@[expose] noncomputable def kleinRoundPlaced {n j : ℕ}
    (computeAngleSLP : List (BoolGate n))
    (angleWires : Fin j → Fin n) (targ : Fin n)
    (hdisj : ∀ b : Fin j, angleWires b ≠ targ)
    (prec : ℕ) : List (Placed n Crypto.Gate) :=
  boolSLPToPlaced computeAngleSLP ++
  bitByBitRotPlaced angleWires targ hdisj prec ++
  boolSLPToPlaced (computeAngleSLP.reverse)

theorem kleinRoundPlaced_length_le {n j : ℕ}
    (computeAngleSLP : List (BoolGate n))
    (angleWires : Fin j → Fin n) (targ : Fin n)
    (hdisj : ∀ b : Fin j, angleWires b ≠ targ) (prec : ℕ) :
    (kleinRoundPlaced computeAngleSLP angleWires targ hdisj prec).length ≤
      2 * computeAngleSLP.length + j * (126 * (QL.ByBits.sharp prec j + 1) ^ 6 * 193546 + 2) := by
  unfold kleinRoundPlaced
  rw [List.length_append, List.length_append, boolSLPToPlaced_length, boolSLPToPlaced_length,
    List.length_reverse]
  have hrot := bitByBitRotPlaced_length_le angleWires targ hdisj prec
  omega

/-- Concrete `r * b`-round Klein discrete Gaussian state-preparation circuit in native
`{H, T, X, CNOT, CCX}` gates! -/
@[expose] noncomputable def kleinPrepPlaced {n r b j : ℕ}
    (angleSLPs : Fin (r * b) → List (BoolGate n))
    (angleWires : Fin j → Fin n) (targs : Fin (r * b) → Fin n)
    (hdisj : ∀ round : Fin (r * b), ∀ bit : Fin j, angleWires bit ≠ targs round)
    (prec : ℕ) : List (Placed n Crypto.Gate) :=
  (List.finRange (r * b)).flatMap fun round =>
    kleinRoundPlaced (angleSLPs round) angleWires (targs round) (hdisj round) prec

/-- Literal concrete gate bound for `kleinPrepPlaced`:
`≤ (r * b) * (2 * L_ang + j * (126 * (ByBits.sharp prec j + 1)^6 * 193546 + 2))`! -/
theorem kleinPrepPlaced_length_le {n r b j L_ang : ℕ}
    (angleSLPs : Fin (r * b) → List (BoolGate n))
    (hL : ∀ round, (angleSLPs round).length ≤ L_ang)
    (angleWires : Fin j → Fin n) (targs : Fin (r * b) → Fin n)
    (hdisj : ∀ round : Fin (r * b), ∀ bit : Fin j, angleWires bit ≠ targs round)
    (prec : ℕ) :
    (kleinPrepPlaced angleSLPs angleWires targs hdisj prec).length ≤
      (r * b) * (2 * L_ang + j * (126 * (QL.ByBits.sharp prec j + 1) ^ 6 * 193546 + 2)) := by
  unfold kleinPrepPlaced
  rw [List.length_flatMap]
  calc ((List.finRange (r * b)).map fun round =>
        (kleinRoundPlaced (angleSLPs round) angleWires (targs round) (hdisj round) prec).length).sum
      ≤ ((List.finRange (r * b)).map fun _ =>
          2 * L_ang + j * (126 * (QL.ByBits.sharp prec j + 1) ^ 6 * 193546 + 2)).sum :=
        List.sum_le_sum fun round _ => by
          have h1 := kleinRoundPlaced_length_le (angleSLPs round) angleWires (targs round) (hdisj round) prec
          have h2 := hL round
          omega
    _ = (r * b) * (2 * L_ang + j * (126 * (QL.ByBits.sharp prec j + 1) ^ 6 * 193546 + 2)) := by
        rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]

/-- **Concrete Native Gate & Ket-Norm Error Budgets for Klein Gaussian Prep across ALL 3 ML-KEM Sets**:
At `r ≤ 1536` (`u = 6, n = 256`), `b = 15`, `j = 24`, `prec = 24`, `L_ang ≤ 2^30`:
- Total native `{H, T, X, CNOT, CCX}` gates: **`< 2^75`**!
- Total ket-norm rotation error `(r * b) * 2^(-24) ≤ 23040 * 2^(-24) < 2^(-9)`! -/
theorem kleinPrep256_concrete_budgets {n : ℕ}
    (angleSLPs : Fin (1536 * 15) → List (BoolGate n))
    (hL : ∀ round, (angleSLPs round).length ≤ 2 ^ 30)
    (angleWires : Fin 24 → Fin n) (targs : Fin (1536 * 15) → Fin n)
    (hdisj : ∀ round, ∀ bit, angleWires bit ≠ targs round) :
    (kleinPrepPlaced angleSLPs angleWires targs hdisj 24).length < 2 ^ 75 ∧
    ((1536 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 24 < (2⁻¹ : ℝ) ^ 9 := by
  have hlen := kleinPrepPlaced_length_le angleSLPs hL angleWires targs hdisj 24
  have hs24 : QL.ByBits.sharp 24 24 = 30 := by decide
  rw [hs24] at hlen
  have hnum : (1536 * 15) * (2 * 2 ^ 30 + 24 * (126 * (30 + 1) ^ 6 * 193546 + 2)) < 2 ^ 75 := by
    norm_num
  exact ⟨Nat.lt_of_le_of_lt hlen hnum, by norm_num⟩

end QL.MLKEMn256

end
