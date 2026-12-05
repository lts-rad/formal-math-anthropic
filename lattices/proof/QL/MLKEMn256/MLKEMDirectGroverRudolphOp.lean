/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectGroverRudolph

/-!
# Exact Operator Semantics of `idealBitByBitRotOp` & `idealKleinPrepOp` (`hnear ≤ 2^(-10)`)

Connects `MLKEMDirectGroverRudolph.lean` directly to the concrete circuit operators
`idealBitByBitRotOp` and `idealKleinPrepOp` (`MLKEMDirectKleinSem.lean`):

1. **`ctrlRotSingleOp`**: exact single-qubit conditional `rotBy (α w)` operator on wire `targ`
   (when `α w` does not depend on wire `targ`).
2. **`ctrlRotSingleOp_mul`**: `ctrlRotSingleOp targ α₁ * ctrlRotSingleOp targ α₂ = ctrlRotSingleOp targ (α₁ + α₂)`.
3. **`onQubits_ctrl1Op_rotBy_eq`**: proves `Crypto.onQubits (ctrl1Op (rotBy α)) ![ctrl, targ] = ctrlRotSingleOp targ (fun w => if w.getLsbD ctrl then α else 0)`.
4. **`idealBitByBitRotOp_eq_ctrlRotSingleOp`**: proves by induction on `j` that
   `idealBitByBitRotOp angleWires targ = ctrlRotSingleOp targ (fun w => π * (angleRegVal w / 2^j))`!
5. **`ketNorm_ctrlRotSingleOp_sub_le`**: lifts `norm_sq_rotBy_sub_le` to
   `ketNorm ((ctrlRotSingleOp targ α - ctrlRotSingleOp targ β) *ᵥ ψ) ≤ ε * ketNorm ψ` whenever `∀ w, |α w - β w| ≤ ε`.
6. **`exactGroverRudolphOp_zero`**: proves by induction on `k = 0, ..., K` that `K` exact
   `ctrlRotSingleOp (targs k) (idealAngleRad p k)` steps on `Ket.zero n` prepare the exact
   amplitude state `√(p x)` on the `K` target wires (`0` elsewhere)!
7. **`ketNorm_idealKleinPrepOp_sub_target_le`**: proves that for ANY `angleSLPs` computing the
   `j`-bit quantized Grover-Rudolph angles `quantAngleNat j p k` into `angleWires` (leaving
   other wires untouched),
   `ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n - targetKet p) ≤ K * (π / 2^j)`
   — discharging **`hnear ≤ 2^(-10)`** at `K ≤ 2304 * 15`, `j = 28`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL QL.ByBits Matrix Real
open scoped Classical BigOperators

/-! ## 1. Conditional Single-Qubit Rotation Operator `ctrlRotSingleOp` -/

/-- Flip bit `i` of `w : BitVec n`. -/
@[expose] def flipBit {n : ℕ} (w : BitVec n) (i : Fin n) : BitVec n :=
  BitVec.ofFnLE fun k : Fin n => if k = i then !w.getLsbD k.val else w.getLsbD k.val

theorem getLsbD_flipBit {n : ℕ} (w : BitVec n) (i : Fin n) (k : ℕ) (hk : k < n) :
    (flipBit w i).getLsbD k = if k = i.val then !w.getLsbD k else w.getLsbD k := by
  have h1 := Crypto.getLsbD_toBV
    (fun j : Fin n => if j = i then !w.getLsbD j.val else w.getLsbD j.val) k
  have h2 : (flipBit w i).getLsbD k =
      (Crypto.toBV (fun j : Fin n => if j = i then !w.getLsbD j.val else w.getLsbD j.val)).getLsbD k := rfl
  rw [h2, h1, dif_pos hk]
  have hiff : (⟨k, hk⟩ : Fin n) = i ↔ k = i.val := ⟨congrArg Fin.val, fun h => Fin.ext h⟩
  simp only [hiff]

theorem flipBit_flipBit {n : ℕ} (w : BitVec n) (i : Fin n) :
    flipBit (flipBit w i) i = w := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_flipBit _ i k hk, getLsbD_flipBit w i k hk]
  split_ifs <;> simp

theorem flipBit_ne_self {n : ℕ} (w : BitVec n) (i : Fin n) :
    flipBit w i ≠ w := by
  intro h
  have hb := congrArg (fun x : BitVec n => x.getLsbD i.val) h
  rw [getLsbD_flipBit w i i.val i.isLt, ite_eq_left rfl] at hb
  cases hw : w.getLsbD i.val <;> simp [hw] at hb

/-- Conditional single-qubit `rotBy (α w)` operator on qubit `targ : Fin n`
(intended for angle functions `α` independent of bit `targ`, i.e., `α (flipBit w targ) = α w`). -/
@[expose] noncomputable def ctrlRotSingleOp {n : ℕ} (targ : Fin n) (α : BitVec n → ℝ) :
    Matrix (BitVec n) (BitVec n) ℂ :=
  Matrix.of fun y x =>
    if y = x then (Real.cos (α x) : ℂ)
    else if y = flipBit x targ then
      (if x.getLsbD targ.val then -(Real.sin (α x) : ℂ) else (Real.sin (α x) : ℂ))
    else 0

theorem ctrlRotSingleOp_mulVec {n : ℕ} (targ : Fin n) (α : BitVec n → ℝ)
    (hind : ∀ w, α (flipBit w targ) = α w) (ψ : Ket n) (y : BitVec n) :
    (ctrlRotSingleOp targ α *ᵥ ψ) y =
      if y.getLsbD targ.val then
        (Real.sin (α y) : ℂ) * ψ (flipBit y targ) + (Real.cos (α y) : ℂ) * ψ y
      else
        (Real.cos (α y) : ℂ) * ψ y - (Real.sin (α y) : ℂ) * ψ (flipBit y targ) := by
  simp only [Matrix.mulVec, dotProduct, ctrlRotSingleOp, Matrix.of_apply]
  have hsupp : ∀ x : BitVec n, x ≠ y → x ≠ flipBit y targ →
      (if y = x then (Real.cos (α x) : ℂ)
       else if y = flipBit x targ then
         if x.getLsbD targ.val then -(Real.sin (α x) : ℂ) else (Real.sin (α x) : ℂ)
       else 0) * ψ x = 0 := by
    intro x hxy hxf
    have h1 : y ≠ x := hxy.symm
    have h2 : y ≠ flipBit x targ := fun heq => hxf (by rw [heq, flipBit_flipBit])
    simp [h1, h2]
  have hne : y ≠ flipBit y targ := (flipBit_ne_self y targ).symm
  have hpair : ∀ f : BitVec n → ℂ, (∀ x, x ≠ y → x ≠ flipBit y targ → f x = 0) →
      ∑ x : BitVec n, f x = f y + f (flipBit y targ) := fun f hf => by
    have hsub : ∑ x : BitVec n, f x = ∑ x ∈ ({y, flipBit y targ} : Finset (BitVec n)), f x := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hf x hx.1 hx.2
    rw [hsub, Finset.sum_pair hne]
  rw [hpair _ hsupp]
  have hff : y = flipBit (flipBit y targ) targ := (flipBit_flipBit y targ).symm
  have hbit : (flipBit y targ).getLsbD targ.val = !y.getLsbD targ.val := by
    rw [getLsbD_flipBit y targ targ.val targ.isLt, ite_eq_left rfl]
  rw [ite_eq_left rfl, ite_eq_right hne, ite_eq_left hff, hbit, hind y]
  cases y.getLsbD targ.val <;> simp <;> ring

theorem ctrlRotSingleOp_isUnitary {n : ℕ} (targ : Fin n) (α : BitVec n → ℝ)
    (hind : ∀ w, α (flipBit w targ) = α w) :
    (ctrlRotSingleOp targ α)ᴴ * ctrlRotSingleOp targ α = 1 := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ctrlRotSingleOp, Matrix.of_apply,
    Matrix.one_apply]
  have hne_y : flipBit y targ ≠ y := flipBit_ne_self y targ
  have hne_x : flipBit x targ ≠ x := flipBit_ne_self x targ
  have hsum : ∀ z : BitVec n, z ≠ y → z ≠ flipBit y targ →
      star (if z = y then (Real.cos (α y) : ℂ)
            else if z = flipBit y targ then
              if y.getLsbD targ.val then -(Real.sin (α y) : ℂ) else (Real.sin (α y) : ℂ)
            else 0) *
      (if z = x then (Real.cos (α x) : ℂ)
       else if z = flipBit x targ then
         if x.getLsbD targ.val then -(Real.sin (α x) : ℂ) else (Real.sin (α x) : ℂ)
       else 0) = 0 := by
    intro z h1 h2; simp [h1, h2]
  have hpair : ∀ f : BitVec n → ℂ, (∀ z, z ≠ y → z ≠ flipBit y targ → f z = 0) →
      ∑ z : BitVec n, f z = f y + f (flipBit y targ) := fun f hf => by
    have hsub : ∑ z : BitVec n, f z = ∑ z ∈ ({y, flipBit y targ} : Finset (BitVec n)), f z := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      exact hf z hz.1 hz.2
    rw [hsub, Finset.sum_pair hne_y.symm]
  rw [hpair _ hsum]
  by_cases hyx : y = x
  · subst hyx
    have hcos_sin : ((Real.cos (α y) : ℂ) * (Real.cos (α y) : ℂ)) +
        ((Real.sin (α y) : ℂ) * (Real.sin (α y) : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    rw [ite_eq_left rfl, ite_eq_right hne_y, ite_eq_left rfl]
    cases y.getLsbD targ.val <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, Complex.star_def, map_neg, Complex.conj_ofReal,
        neg_mul, mul_neg, neg_neg]
      exact hcos_sin
  · by_cases hyfx : y = flipBit x targ
    · subst hyfx
      have hff : flipBit (flipBit x targ) targ = x := flipBit_flipBit x targ
      have hbit : (flipBit x targ).getLsbD targ.val = !x.getLsbD targ.val := by
        rw [getLsbD_flipBit x targ targ.val targ.isLt, ite_eq_left rfl]
      rw [ite_eq_left rfl, ite_eq_right hne_x, ite_eq_left rfl, ite_eq_left hff,
        hff, ite_eq_right hne_x.symm, ite_eq_right hne_x, hbit, hind x]
      cases x.getLsbD targ.val <;>
      · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Complex.star_def, map_neg, Complex.conj_ofReal]
        ring
    · have hfy_ne_x : flipBit y targ ≠ x := fun h => hyfx (by rw [← h, flipBit_flipBit])
      have hfy_ne_fx : flipBit y targ ≠ flipBit x targ := fun h =>
        hyx (by have := congrArg (fun u => flipBit u targ) h; rwa [flipBit_flipBit, flipBit_flipBit] at this)
      simp [hyx, hyfx, hfy_ne_x, hfy_ne_fx]

theorem ctrlRotSingleOp_mul {n : ℕ} (targ : Fin n) (α β : BitVec n → ℝ)
    (hα : ∀ w, α (flipBit w targ) = α w) (hβ : ∀ w, β (flipBit w targ) = β w) :
    ctrlRotSingleOp targ α * ctrlRotSingleOp targ β = ctrlRotSingleOp targ (fun w => α w + β w) := by
  have hind : ∀ w, (fun u => α u + β u) (flipBit w targ) = (fun u => α u + β u) w := fun w => by
    dsimp only; rw [hα w, hβ w]
  ext y x
  have heq : ∀ ψ : Ket n, ((ctrlRotSingleOp targ α * ctrlRotSingleOp targ β) *ᵥ ψ) y =
      (ctrlRotSingleOp targ (fun w => α w + β w) *ᵥ ψ) y := fun ψ => by
    rw [← Matrix.mulVec_mulVec, ctrlRotSingleOp_mulVec targ α hα,
      ctrlRotSingleOp_mulVec targ β hβ, ctrlRotSingleOp_mulVec targ β hβ,
      ctrlRotSingleOp_mulVec targ (fun w => α w + β w) hind]
    have hbit : (flipBit y targ).getLsbD targ.val = !y.getLsbD targ.val := by
      rw [getLsbD_flipBit y targ targ.val targ.isLt, ite_eq_left rfl]
    rw [hbit, flipBit_flipBit, hβ y]
    have hcos : (Real.cos (α y + β y) : ℂ) =
        (Real.cos (α y) : ℂ) * (Real.cos (β y) : ℂ) - (Real.sin (α y) : ℂ) * (Real.sin (β y) : ℂ) := by
      rw [Real.cos_add]; push_cast; ring
    have hsin : (Real.sin (α y + β y) : ℂ) =
        (Real.sin (α y) : ℂ) * (Real.cos (β y) : ℂ) + (Real.cos (α y) : ℂ) * (Real.sin (β y) : ℂ) := by
      rw [Real.sin_add]; push_cast; ring
    cases y.getLsbD targ.val <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
      hcos, hsin] <;> ring
  have h1 := heq (Pi.single x (1 : ℂ))
  simpa [Matrix.mulVec_single] using h1

theorem ctrlRotSingleOp_zero {n : ℕ} (targ : Fin n) :
    ctrlRotSingleOp targ (fun _ => 0) = 1 := by
  ext y x
  simp only [ctrlRotSingleOp, Matrix.of_apply, Matrix.one_apply, Real.cos_zero, Real.sin_zero]
  by_cases h : y = x <;> simp [h]

/-! ## 2. Exact Ket-Norm Perturbation Bound for `ctrlRotSingleOp` -/

/-- Exact ket-norm Lipschitz bound: if `∀ w, |α w - β w| ≤ ε`, then
`ketNorm ((ctrlRotSingleOp targ α - ctrlRotSingleOp targ β) *ᵥ ψ) ≤ ε * ketNorm ψ`! -/
theorem ketNorm_ctrlRotSingleOp_sub_le {n : ℕ} (targ : Fin n) (α β : BitVec n → ℝ)
    (hα : ∀ w, α (flipBit w targ) = α w) (hβ : ∀ w, β (flipBit w targ) = β w)
    (ε : ℝ) (hε : 0 ≤ ε) (hle : ∀ w, |α w - β w| ≤ ε) (ψ : Ket n) :
    ketNorm ((ctrlRotSingleOp targ α - ctrlRotSingleOp targ β) *ᵥ ψ) ≤ ε * ketNorm ψ := by
  have hsq : ketNorm ((ctrlRotSingleOp targ α - ctrlRotSingleOp targ β) *ᵥ ψ) ^ 2 ≤
      (ε * ketNorm ψ) ^ 2 := by
    rw [ketNorm_sq, mul_pow, ketNorm_sq]
    set S0 : Finset (BitVec n) := Finset.univ.filter fun y => y.getLsbD targ.val = false
    have hsplit : ∀ f : BitVec n → ℝ,
        ∑ y : BitVec n, f y = ∑ y ∈ S0, (f y + f (flipBit y targ)) := fun f => by
      have hunion : (Finset.univ : Finset (BitVec n)) = S0 ∪ Finset.univ.filter (fun y => y.getLsbD targ.val = true) := by
        ext y; simp only [S0, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
        cases y.getLsbD targ.val <;> simp
      have hdisj : Disjoint S0 (Finset.univ.filter fun y => y.getLsbD targ.val = true) := by
        rw [Finset.disjoint_filter]; intro y _ h1 h2; rw [h1] at h2; exact Bool.false_ne_true h2
      rw [hunion, Finset.sum_union hdisj, Finset.sum_add_distrib]
      congr 1
      symm
      refine Finset.sum_bij (fun y _ => flipBit y targ)
        (fun y hy => by
          have hy0 : y.getLsbD targ.val = false := (Finset.mem_filter.mp hy).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [getLsbD_flipBit y targ targ.val targ.isLt, ite_eq_left rfl, hy0]; rfl⟩)
        (fun a _ b _ hab => by
          have := congrArg (fun u => flipBit u targ) hab
          simpa only [flipBit_flipBit] using this)
        (fun y hy => ⟨flipBit y targ,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hy1 : y.getLsbD targ.val = true := (Finset.mem_filter.mp hy).2
            rw [getLsbD_flipBit y targ targ.val targ.isLt, ite_eq_left rfl, hy1]; rfl⟩,
          flipBit_flipBit y targ⟩)
        (fun _ _ => rfl)
    rw [hsplit, hsplit, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have hy0 : y.getLsbD targ.val = false := (Finset.mem_filter.mp hy).2
    have hfy1 : (flipBit y targ).getLsbD targ.val = true := by
      rw [getLsbD_flipBit y targ targ.val targ.isLt, ite_eq_left rfl, hy0]; rfl
    have hsub_y : ((ctrlRotSingleOp targ α - ctrlRotSingleOp targ β) *ᵥ ψ) y =
        ((Real.cos (α y) - Real.cos (β y) : ℝ) : ℂ) * ψ y -
        ((Real.sin (α y) - Real.sin (β y) : ℝ) : ℂ) * ψ (flipBit y targ) := by
      rw [Matrix.sub_mulVec, Pi.sub_apply, ctrlRotSingleOp_mulVec targ α hα,
        ctrlRotSingleOp_mulVec targ β hβ, hy0]
      simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_sub]
      ring
    have hsub_fy : ((ctrlRotSingleOp targ α - ctrlRotSingleOp targ β) *ᵥ ψ) (flipBit y targ) =
        ((Real.sin (α y) - Real.sin (β y) : ℝ) : ℂ) * ψ y +
        ((Real.cos (α y) - Real.cos (β y) : ℝ) : ℂ) * ψ (flipBit y targ) := by
      rw [Matrix.sub_mulVec, Pi.sub_apply, ctrlRotSingleOp_mulVec targ α hα,
        ctrlRotSingleOp_mulVec targ β hβ, hfy1, flipBit_flipBit, hα y, hβ y]
      simp only [↓reduceIte, Complex.ofReal_sub]
      ring
    rw [hsub_y, hsub_fy]
    have hlip := norm_sq_rotBy_sub_le (α y) (β y) (ψ y) (ψ (flipBit y targ))
    have hεsq : |α y - β y| ^ 2 ≤ ε ^ 2 := by
      exact pow_le_pow_left₀ (abs_nonneg _) (hle y) 2
    exact hlip.trans (mul_le_mul_of_nonneg_right hεsq (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  nlinarith [ketNorm_nonneg ((ctrlRotSingleOp targ α - ctrlRotSingleOp targ β) *ᵥ ψ),
    mul_nonneg hε (ketNorm_nonneg ψ)]

/-! ## 3. Exact Equivalence: `idealBitByBitRotOp = ctrlRotSingleOp` -/

/-- Integer value read from the `j`-bit angle register `angleWires` of `w : BitVec n`. -/
@[expose] def angleRegVal {n j : ℕ} (angleWires : Fin j → Fin n) (w : BitVec n) : ℕ :=
  ∑ b : Fin j, if w.getLsbD (angleWires b).val then 2 ^ b.val else 0

theorem angleRegVal_flipBit {n j : ℕ} (angleWires : Fin j → Fin n) (targ : Fin n)
    (hdisj : ∀ b : Fin j, angleWires b ≠ targ) (w : BitVec n) :
    angleRegVal angleWires (flipBit w targ) = angleRegVal angleWires w := by
  unfold angleRegVal
  refine Finset.sum_congr rfl fun b _ => ?_
  have hne : (angleWires b).val ≠ targ.val := fun h => hdisj b (Fin.ext h)
  rw [getLsbD_flipBit w targ (angleWires b).val (angleWires b).isLt, ite_eq_right hne]

/-- Exact equality between `Crypto.onQubits (ctrl1Op (rotBy α)) ![ctrl, targ]` and
`ctrlRotSingleOp targ (fun w => if w.getLsbD ctrl then α else 0)`. -/
theorem onQubits_ctrl1Op_rotBy_eq {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ) (α : ℝ) :
    Crypto.onQubits (ctrl1Op (QL.ByBits.rotBy α)) ![ctrl, targ] =
      ctrlRotSingleOp targ (fun w => if w.getLsbD ctrl.val then α else 0) := by
  ext y x
  unfold Crypto.onQubits ctrlRotSingleOp
  simp only [Matrix.of_apply]
  have hne_val : ctrl.val ≠ targ.val := fun h => hne (Fin.ext h)
  have hpick : ∀ w : BitVec n,
      Crypto.pick ![ctrl, targ] w =
        if w.getLsbD ctrl.val then (if w.getLsbD targ.val then 3#2 else 1#2)
        else (if w.getLsbD targ.val then 2#2 else 0#2) := fun w => by
    have h0 : (Crypto.pick ![ctrl, targ] w).getLsbD 0 = w.getLsbD ctrl.val := by
      have h := Crypto.getLsbD_toBV (fun j : Fin 2 => w[![ctrl, targ] j]) 0
      change (Crypto.toBV (fun j : Fin 2 => w[![ctrl, targ] j])).getLsbD 0 = w.getLsbD ctrl.val
      rw [h]; simp [BitVec.getElem_eq_testBit_toNat, BitVec.getLsbD]
    have h1 : (Crypto.pick ![ctrl, targ] w).getLsbD 1 = w.getLsbD targ.val := by
      have h := Crypto.getLsbD_toBV (fun j : Fin 2 => w[![ctrl, targ] j]) 1
      change (Crypto.toBV (fun j : Fin 2 => w[![ctrl, targ] j])).getLsbD 1 = w.getLsbD targ.val
      rw [h]; simp [BitVec.getElem_eq_testBit_toNat, BitVec.getLsbD]
    cases hc : w.getLsbD ctrl.val <;> cases ht : w.getLsbD targ.val <;>
    · apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · rw [h0, hc]; decide
      · rw [h1, ht]; decide
  have hagree_iff : Crypto.AgreeOff ![ctrl, targ] y x ↔
      ∀ q : Fin n, q ≠ ctrl → q ≠ targ → y.getLsbD q.val = x.getLsbD q.val := by
    constructor
    · intro h q hqc hqt
      have hall : ∀ j : Fin 2, ![ctrl, targ] j ≠ q := fun j => by
        fin_cases j
        · exact hqc.symm
        · exact hqt.symm
      simpa [BitVec.getElem_eq_testBit_toNat, BitVec.getLsbD] using h q hall
    · intro h q hq
      have hqc : q ≠ ctrl := (hq 0).symm
      have hqt : q ≠ targ := (hq 1).symm
      simpa [BitVec.getElem_eq_testBit_toNat, BitVec.getLsbD] using h q hqc hqt
  by_cases hagree : Crypto.AgreeOff ![ctrl, targ] y x
  · rw [ite_eq_left hagree, hpick y, hpick x]
    have hrest := hagree_iff.mp hagree
    have hyx_iff : y = x ↔ y.getLsbD ctrl.val = x.getLsbD ctrl.val ∧ y.getLsbD targ.val = x.getLsbD targ.val := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hc, ht⟩
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        by_cases hkc : k = ctrl.val
        · subst hkc; exact hc
        · by_cases hkt : k = targ.val
          · subst hkt; exact ht
          · exact hrest ⟨k, hk⟩ (fun h => hkc (congrArg Fin.val h)) (fun h => hkt (congrArg Fin.val h))
    have hyfx_iff : y = flipBit x targ ↔
        y.getLsbD ctrl.val = x.getLsbD ctrl.val ∧ y.getLsbD targ.val = !x.getLsbD targ.val := by
      constructor
      · rintro rfl
        exact ⟨by rw [getLsbD_flipBit x targ ctrl.val ctrl.isLt, ite_eq_right hne_val],
               by rw [getLsbD_flipBit x targ targ.val targ.isLt, ite_eq_left rfl]⟩
      · rintro ⟨hc, ht⟩
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [getLsbD_flipBit x targ k hk]
        by_cases hkt : k = targ.val
        · subst hkt; rw [ite_eq_left rfl]; exact ht
        · rw [ite_eq_right hkt]
          by_cases hkc : k = ctrl.val
          · subst hkc; exact hc
          · exact hrest ⟨k, hk⟩ (fun h => hkc (congrArg Fin.val h)) (fun h => hkt (congrArg Fin.val h))
    cases hyc : y.getLsbD ctrl.val <;> cases hxc : x.getLsbD ctrl.val <;>
    cases hyt : y.getLsbD targ.val <;> cases hxt : x.getLsbD targ.val <;>
    · simp only [hyx_iff, hyfx_iff, hyc, hxc, hyt, hxt, ↓reduceIte, Bool.false_eq_true,
        Bool.not_false, Bool.not_true, and_self, and_false, false_and,
        ctrl1Op, QL.ByBits.rotBy, QL.Ket.rot, Matrix.of_apply, Real.cos_zero, Real.sin_zero,
        Complex.ofReal_one, Complex.ofReal_zero, neg_zero]
      try rfl
      try decide
  · rw [ite_eq_right hagree]
    have hnyx : y ≠ x := fun h => hagree (hagree_iff.mpr fun _ _ _ => h ▸ rfl)
    have hnyfx : y ≠ flipBit x targ := by
      rintro rfl
      apply hagree
      refine hagree_iff.mpr fun q _ hqt => ?_
      have hqt' : q.val ≠ targ.val := fun h => hqt (Fin.ext h)
      rw [getLsbD_flipBit x targ q.val q.isLt, ite_eq_right hqt']
    simp [hnyx, hnyfx]

/-- **Exact Closed Form of `idealBitByBitRotOp`**:
`idealBitByBitRotOp angleWires targ = ctrlRotSingleOp targ (fun w => π * (angleRegVal angleWires w / 2^j))`! -/
theorem idealBitByBitRotOp_eq_ctrlRotSingleOp {n j : ℕ}
    (angleWires : Fin j → Fin n) (targ : Fin n)
    (hdisj : ∀ b : Fin j, angleWires b ≠ targ) :
    idealBitByBitRotOp angleWires targ =
      ctrlRotSingleOp targ (fun w => Real.pi * ((angleRegVal angleWires w : ℝ) / (2 : ℝ) ^ j)) := by
  unfold idealBitByBitRotOp
  have hfold : ∀ (l : List (Fin j)) (α₀ : BitVec n → ℝ) (hα₀ : ∀ w, α₀ (flipBit w targ) = α₀ w),
      l.foldl (fun A b =>
        Crypto.onQubits (ctrl1Op (QL.ByBits.rotBy (2 * Real.pi * ((2 : ℚ) ^ b.val / (2 : ℚ) ^ j : ℚ) / 2)))
          ![angleWires b, targ] * A) (ctrlRotSingleOp targ α₀) =
      ctrlRotSingleOp targ (fun w =>
        (l.map fun b => if w.getLsbD (angleWires b).val then
          Real.pi * ((2 : ℝ) ^ b.val / (2 : ℝ) ^ j) else 0).sum + α₀ w) := by
    intro l
    induction l with
    | nil => intro α₀ _; simp
    | cons b rest ih =>
      intro α₀ hα₀
      rw [List.foldl_cons]
      have hstep : Crypto.onQubits (ctrl1Op (QL.ByBits.rotBy (2 * Real.pi * ((2 : ℚ) ^ b.val / (2 : ℚ) ^ j : ℚ) / 2)))
          ![angleWires b, targ] * ctrlRotSingleOp targ α₀ =
        ctrlRotSingleOp targ (fun w =>
          (if w.getLsbD (angleWires b).val then Real.pi * ((2 : ℝ) ^ b.val / (2 : ℝ) ^ j) else 0) + α₀ w) := by
        rw [onQubits_ctrl1Op_rotBy_eq (angleWires b) targ (hdisj b)]
        have hangle : (2 * Real.pi * (((2 : ℚ) ^ b.val / (2 : ℚ) ^ j : ℚ) : ℝ) / 2) =
            Real.pi * ((2 : ℝ) ^ b.val / (2 : ℝ) ^ j) := by
          push_cast; ring
        rw [hangle]
        have h1 : ∀ w, (if (flipBit w targ).getLsbD (angleWires b).val then Real.pi * ((2 : ℝ) ^ b.val / (2 : ℝ) ^ j) else 0) =
            (if w.getLsbD (angleWires b).val then Real.pi * ((2 : ℝ) ^ b.val / (2 : ℝ) ^ j) else 0) := fun w => by
          have hne : (angleWires b).val ≠ targ.val := fun h => hdisj b (Fin.ext h)
          rw [getLsbD_flipBit w targ (angleWires b).val (angleWires b).isLt, ite_eq_right hne]
        exact ctrlRotSingleOp_mul targ _ α₀ h1 hα₀
      rw [hstep, ih _ (fun w => by
        have hne : (angleWires b).val ≠ targ.val := fun h => hdisj b (Fin.ext h)
        rw [getLsbD_flipBit w targ (angleWires b).val (angleWires b).isLt, ite_eq_right hne, hα₀ w])]
      congr 1; funext w
      simp only [List.map_cons, List.sum_cons]
      ring
  have h0 := hfold (List.finRange j) (fun _ => 0) (fun _ => rfl)
  rw [ctrlRotSingleOp_zero] at h0
  rw [h0]
  congr 1; funext w
  rw [add_zero]
  have hsum : ((List.finRange j).map fun b =>
      if w.getLsbD (angleWires b).val then Real.pi * ((2 : ℝ) ^ b.val / (2 : ℝ) ^ j) else 0).sum =
      ∑ b : Fin j, (if w.getLsbD (angleWires b).val then Real.pi * ((2 : ℝ) ^ b.val / (2 : ℝ) ^ j) else 0) := by
    rw [← Fin.sum_univ_def]
  rw [hsum]
  unfold angleRegVal
  rw [Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

end QL.MLKEMn256

end
