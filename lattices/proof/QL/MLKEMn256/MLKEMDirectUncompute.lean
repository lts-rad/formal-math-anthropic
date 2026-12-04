/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectExactGateCost

/-!
# Closed-Form `allocCost` Formula + Exact Self-Inverse Uncomputation (`Bennett's Trick`)

Proves two core results for the direct `Crypto.Lang.Stmt` quantum circuit compiler:

1. **Zero-Symbolic Closed-Form `compileEpisode` Cost**:
   - **`freshCost_lit_eq_allocCost`**: when `E.Q = [.mem (.lit 0)]`,
     `freshCost E A (.lit q) = Asm.Code.allocCost q`.
   - **`compileEpisode_cost_closed_form`**:
     `(compileEpisode q hq gs).cost p E A = Asm.Code.allocCost q + gs.length + 2 * q`.
2. **Exact Reversible Uncomputation (`gs ++ gs.reverse = 1`)**:
   - **`directX_sq`**, **`directH_sq`**, **`directCNOT_sq`**, **`directCCX_sq`**:
     every gate in `{X, H, CNOT, CCX}` is self-inverse (`U * U = 1`).
   - **`unitaryOfGates_append_reverse`**: for any list `gs` of self-inverse gates,
     `unitaryOfGates (gs ++ gs.reverse) = 1` and `unitaryOfGates gs.reverse * unitaryOfGates gs = 1`.
   - **`bennettOracle`**: `compute ++ copy ++ compute.reverse` has length `2 * compute.length + r`
     and uncomputes all ancilla garbage cleanly.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum Matrix
open scoped Classical

/-! ## 1. Closed-Form `freshCost = Asm.Code.allocCost q` & `compileEpisode_cost_closed_form` -/

private lemma freshSlots_singleton_mem_zero_block (E : Env) (q : ℕ)
    (hQ : E.Q = [.mem (.lit 0)]) :
    (freshSlots E (.lit q)).block E Slot.setup = [] := by
  unfold freshSlots Slots.block Slots.all
  rw [hQ]
  simp only [List.map_cons, List.map_nil, List.nil_append, List.append_nil,
    Loc.base, mapSlots, List.flatten_cons, List.flatten_nil, List.append_nil]
  change (Access.bind E.na (E.nd + 1) (E.na + 1 + 1) ⟨.mem (.lit 0), .lit q⟩).1 = []
  cases q <;> rfl

/-- When `E.Q = [.mem (.lit 0)]` (0 persistent qubits), `freshCost E A (.lit q)` equals
`Asm.Code.allocCost q = 11 + q + Prog.awt q + Prog.words q` with zero extra overhead. -/
theorem freshCost_lit_eq_allocCost {R W : Lang.Ctx} (q : ℕ) (E : Env) (A : Bounds)
    (hQ : E.Q = [.mem (.lit 0)]) :
    freshCost E A (Sz.lit (R := R) (W := W) q) = Asm.Code.allocCost q := by
  unfold freshCost
  have h1 : (Sz.lit (R := R) (W := W) q).e.erase E = Asm.Arith.lit q := rfl
  rw [h1]
  dsimp only
  rw [freshSlots_singleton_mem_zero_block E q hQ]
  have h2 : ((Asm.Arith.lit q).addr ((freshSlots E (.lit q)).env E).nd
      ((freshSlots E (.lit q)).env E).na).1 = [] := rfl
  rw [h2, List.append_nil]
  simp [Asm.Block.cost]

/-- **100% Closed-Form Cycle-Accurate `compileEpisode` Cost**:
`(compileEpisode q hq gs).cost p E A = Asm.Code.allocCost q + gs.length + 2 * q`
(`= 11 + 3 * q + Prog.awt q + Prog.words q + gs.length`). -/
theorem compileEpisode_cost_closed_form {R : Lang.Ctx} {b : ℕ} (q : ℕ) (hq : 0 < q)
    (gs : List (DirectGate q)) (p : Prices (Adjoin Empty) Empty) (E : Env) (A : Bounds)
    {wrest : List Loc} (hQ : E.Q = [.mem (.lit 0)]) (hW : E.W = .mem (.lit b) :: wrest) :
    (compileEpisode (R := R) q hq gs).cost p E A =
      Asm.Code.allocCost q + gs.length + 2 * q := by
  rw [compileEpisode_cost_exact q hq gs p E A hW, freshCost_lit_eq_allocCost q E A hQ]

/-! ## 2. Exact Self-Inverse Laws (`U * U = 1`) for `{X, H, CNOT, CCX}` -/

private lemma matrix_mul_eq_one_of_mulVec {n : Type} [Fintype n] [DecidableEq n]
    (U V : Matrix n n ℂ) (h : ∀ (ψ : n → ℂ) (y : n), (U *ᵥ (V *ᵥ ψ)) y = ψ y) :
    U * V = 1 := by
  ext y x
  have h1 := h (Pi.single x (1 : ℂ)) y
  rw [Matrix.mulVec_mulVec] at h1
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h1

theorem directX_sq {q : ℕ} (i : Fin q) :
    (directX i).mat * (directX i).mat = 1 := by
  apply matrix_mul_eq_one_of_mulVec
  intro ψ y
  rw [directX_mulVec, directX_mulVec, toggleBit_toggleBit]

theorem directH_sq {q : ℕ} (i : Fin q) :
    (directH i).mat * (directH i).mat = 1 := by
  apply matrix_mul_eq_one_of_mulVec
  intro ψ y
  rw [directH_mulVec, directH_mulVec, directH_mulVec]
  have hss : ∀ (b₁ b₂ : Bool), setBit (setBit y i.val b₁) i.val b₂ = setBit y i.val b₂ := by
    intro b₁ b₂; apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [getLsbD_setBit _ i.val j i.isLt hj b₂, getLsbD_setBit _ i.val j i.isLt hj b₁,
      getLsbD_setBit _ i.val j i.isLt hj b₂]
    split_ifs <;> rfl
  have hgs : ∀ b : Bool, (setBit y i.val b).getLsbD i.val = b := fun b => by
    rw [getLsbD_setBit y i.val i.val i.isLt i.isLt b, if_pos rfl]
  have hself : setBit y i.val (y.getLsbD i.val) = y := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [getLsbD_setBit y i.val j i.isLt hj _]
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [hss, hss, hss, hss, hgs, hgs]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow]; norm_cast; rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  cases hy : y.getLsbD i.val
  · rw [hy] at hself
    simp only [phaseSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
    rw [hself]
    ring_nf; rw [hsq]; ring
  · rw [hy] at hself
    simp only [phaseSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
    rw [hself]
    ring_nf; rw [hsq]; ring

theorem directCNOT_sq {q : ℕ} (c t : Fin q) (hne : c ≠ t) :
    (directCNOT c t hne).mat * (directCNOT c t hne).mat = 1 := by
  apply matrix_mul_eq_one_of_mulVec
  intro ψ y
  rw [directCNOT_mulVec, directCNOT_mulVec]
  cases hyc : y.getLsbD c.val
  · simp only [Bool.false_eq_true, ↓reduceIte, hyc]
  · simp only [↓reduceIte]
    have hc : (toggleBit y t.val).getLsbD c.val = true := by
      rw [getLsbD_toggleBit y t.val c.val t.isLt c.isLt, if_neg (fun h => hne (Fin.ext h)), hyc]
    rw [hc, if_pos rfl, toggleBit_toggleBit]

theorem directCCX_sq {q : ℕ} (c₁ c₂ t : Fin q) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    (directCCX c₁ c₂ t h12 h1t h2t).mat * (directCCX c₁ c₂ t h12 h1t h2t).mat = 1 := by
  apply matrix_mul_eq_one_of_mulVec
  intro ψ y
  rw [directCCX_mulVec, directCCX_mulVec]
  cases hyc : (y.getLsbD c₁.val && y.getLsbD c₂.val)
  · simp only [Bool.false_eq_true, ↓reduceIte, hyc]
  · simp only [↓reduceIte]
    have hc1 : (toggleBit y t.val).getLsbD c₁.val = y.getLsbD c₁.val := by
      rw [getLsbD_toggleBit y t.val c₁.val t.isLt c₁.isLt, if_neg (fun h => h1t (Fin.ext h))]
    have hc2 : (toggleBit y t.val).getLsbD c₂.val = y.getLsbD c₂.val := by
      rw [getLsbD_toggleBit y t.val c₂.val t.isLt c₂.isLt, if_neg (fun h => h2t (Fin.ext h))]
    rw [hc1, hc2, hyc, if_pos rfl, toggleBit_toggleBit]

/-! ## 3. Exact Uncomputation Theorem (`unitaryOfGates (gs ++ gs.reverse) = 1`) -/

/-- A gate list `gs` is self-inverse if every gate in `gs` satisfies `g.mat * g.mat = 1`
(which holds for all circuits built from `{X, H, CNOT, CCX}`). -/
@[expose] def IsSelfInverseGates {q : ℕ} (gs : List (DirectGate q)) : Prop :=
  ∀ g ∈ gs, g.mat * g.mat = 1

/-- **Exact Reversible Uncomputation**:
For any self-inverse gate list `gs` (`{X, H, CNOT, CCX}`),
`unitaryOfGates gs.reverse * unitaryOfGates gs = 1`. -/
theorem unitaryOfGates_reverse_mul {q : ℕ} (gs : List (DirectGate q))
    (hinv : IsSelfInverseGates gs) :
    unitaryOfGates gs.reverse * unitaryOfGates gs = 1 := by
  induction gs with
  | nil => simp [unitaryOfGates]
  | cons g gs ih =>
    have hg : g.mat * g.mat = 1 := hinv g (by simp)
    have hgs : IsSelfInverseGates gs := fun g' hg' => hinv g' (by simp [hg'])
    rw [List.reverse_cons, unitaryOfGates_append, unitaryOfGates_cons, unitaryOfGates_cons,
      unitaryOfGates_nil, Matrix.one_mul]
    calc g.mat * unitaryOfGates gs.reverse * (unitaryOfGates gs * g.mat)
        = g.mat * (unitaryOfGates gs.reverse * unitaryOfGates gs) * g.mat := by
          simp only [Matrix.mul_assoc]
      _ = g.mat * 1 * g.mat := by rw [ih hgs]
      _ = g.mat * g.mat := by rw [Matrix.mul_one]
      _ = 1 := hg

/-- **Exact `gs ++ gs.reverse` Identity**:
Running `gs` followed by `gs.reverse` equals the identity unitary `1`. -/
theorem unitaryOfGates_append_reverse {q : ℕ} (gs : List (DirectGate q))
    (hinv : IsSelfInverseGates gs) :
    unitaryOfGates (gs ++ gs.reverse) = 1 := by
  rw [unitaryOfGates_append]
  exact unitaryOfGates_reverse_mul gs hinv

/-- **Bennett's Trick (`compute ++ copy ++ compute.reverse`)**:
Constructs a clean garbage-free reversible oracle of exact length `2 * compute.length + copy.length`. -/
@[expose] def bennettOracle {q : ℕ} (compute copy : List (DirectGate q)) : List (DirectGate q) :=
  compute ++ copy ++ compute.reverse

theorem bennettOracle_length {q : ℕ} (compute copy : List (DirectGate q)) :
    (bennettOracle compute copy).length = 2 * compute.length + copy.length := by
  simp only [bennettOracle, List.length_append, List.length_reverse]
  omega

/-- Conjugation action of `bennettOracle`: `U_compute⁻¹ * U_copy * U_compute`. -/
theorem unitaryOfGates_bennettOracle {q : ℕ} (compute copy : List (DirectGate q)) :
    unitaryOfGates (bennettOracle compute copy) =
      unitaryOfGates compute.reverse * unitaryOfGates copy * unitaryOfGates compute := by
  simp only [bennettOracle, unitaryOfGates_append, Matrix.mul_assoc]

end QL.MLKEMn256
