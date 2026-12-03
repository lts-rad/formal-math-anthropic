/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMStage3Verify
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Algebraic Verification of `gf2RowReduceProc` (`𝔽₂` Stabilizer Post-Processing)

Proves the exact `ZMod 2` linear-algebraic invariants of `gf2RowReduceProc`
(`MLKEMEpisodicMain.lean`), the classical post-processing used at each of the `14` layers of
`MLKEMUnitarySeries` (`w_j = μ_j + 1` rows > `μ_j` columns):
1. `xor_and_one_zmod2`: 64-bit XOR on low bits implements exact `ZMod 2` addition.
2. `gf2RowOp_preserves_TM`: elementary row-XOR (`row ≠ piv`) preserves `T * M₀ = M` over `ZMod 2`
   and preserves `Matrix.det T = 1` (hence every row of `T` is non-zero).
3. `gf2_zero_row_gives_nonzero_kernel`: any zero row `i` of `M` yields a non-zero kernel vector
   `T i ∈ ker(M₀ᵀ)` over `ZMod 2`.
4. `gf2_exists_nonzero_kernel_of_lt`: whenever `n < m` (in particular `m = μ_j + 1, n = μ_j`),
   every `m × n` matrix `M₀` over `ZMod 2` has a non-zero left-kernel vector `v ᵥ* M₀ = 0`.
-/

public section

namespace QL.MLKEMn256

open Crypto Matrix

/-- Bitwise XOR on the low bit of 64-bit words computes exact addition in `ZMod 2`. -/
theorem xor_and_one_zmod2 (a b : Crypto.Word) :
    (((a ^^^ b) &&& 1#64).toNat : ZMod 2) =
      ((a &&& 1#64).toNat : ZMod 2) + ((b &&& 1#64).toNat : ZMod 2) := by
  have hbit : ∀ x : Crypto.Word, ((x &&& 1#64).toNat : ZMod 2) = if x.getLsbD 0 then 1 else 0 := by
    intro x
    have h1 : (1#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 1 - 1) := by decide
    have hmod : (x &&& 1#64).toNat = x.toNat % 2 := by
      rw [h1, BitVec.toNat_and, show (BitVec.ofNat 64 (2 ^ 1 - 1)).toNat = 2 ^ 1 - 1 from by decide,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [hmod, BitVec.getLsbD_eq_getElem (by decide : 0 < 64), BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> simp [h]
  rw [hbit (a ^^^ b), hbit a, hbit b, BitVec.getLsbD_xor]
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> decide

/-- Elementary `𝔽₂` row-XOR operation: adds row `piv` into row `row` (when `row ≠ piv`). -/
def gf2RowAdd {m n : ℕ} (row piv : Fin m) (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Matrix (Fin m) (Fin n) (ZMod 2) :=
  fun i j => if i = row then M i j + M piv j else M i j

/-- `gf2RowAdd row piv` is left-multiplication by the transvection matrix `E = 1 + E_{row, piv}`. -/
theorem gf2RowAdd_eq_transvection {m n : ℕ} (row piv : Fin m) (_hne : row ≠ piv)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    gf2RowAdd row piv M = Matrix.transvection row piv (1 : ZMod 2) * M := by
  ext i j
  dsimp only [gf2RowAdd]
  by_cases hi : i = row
  · subst hi
    rw [ite_eq_left rfl, Matrix.transvection_mul_apply_same, one_mul]
  · rw [ite_eq_right hi, Matrix.transvection_mul_apply_of_ne (i := row) (j := piv) (a := i) (b := j) hi]

/-- **Invariant of `gf2RowReduceProc`**:
Applying an elementary row-XOR (`row ≠ piv`) to both `T` and `M` preserves both `T * M₀ = M`
and `Matrix.det T = 1` over `ZMod 2`. -/
theorem gf2RowOp_preserves_TM {m n : ℕ} (row piv : Fin m) (hne : row ≠ piv)
    (M₀ M : Matrix (Fin m) (Fin n) (ZMod 2)) (T : Matrix (Fin m) (Fin m) (ZMod 2))
    (hTM : T * M₀ = M) (hdet : T.det = 1) :
    gf2RowAdd row piv T * M₀ = gf2RowAdd row piv M ∧
    (gf2RowAdd row piv T).det = 1 := by
  rw [gf2RowAdd_eq_transvection row piv hne T, gf2RowAdd_eq_transvection row piv hne M]
  refine ⟨by rw [Matrix.mul_assoc, hTM], ?_⟩
  rw [Matrix.det_mul, Matrix.det_transvection_of_ne row piv hne, hdet, one_mul]

/-- **Kernel Extraction Theorem**:
If `T * M₀ = M` and `T.det = 1` over `ZMod 2`, and row `i` of `M` is identically zero,
then `v = T i` is a **non-zero** vector in `Fin m → ZMod 2` satisfying `v ᵥ* M₀ = 0`. -/
theorem gf2_zero_row_gives_nonzero_kernel {m n : ℕ}
    (M₀ M : Matrix (Fin m) (Fin n) (ZMod 2)) (T : Matrix (Fin m) (Fin m) (ZMod 2))
    (hTM : T * M₀ = M) (hdet : T.det = 1) (i : Fin m) (hzero : ∀ j : Fin n, M i j = 0) :
    T i ≠ 0 ∧ Matrix.vecMul (T i) M₀ = 0 := by
  refine ⟨?_, ?_⟩
  · intro hTi
    have h0 : T.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i (fun j => congrFun hTi j)
    rw [hdet] at h0
    exact one_ne_zero h0
  · ext j
    have hij := congrFun (congrFun hTM i) j
    rw [hzero j] at hij
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using hij

/-- **Existence of Non-Zero Kernel Vector for `m > n` (Davenport / 1-Bit Stabilizer Bound)**:
Whenever `n < m` (in particular `m = μ_j + 1`, `n = μ_j` at each of the `14` layers of
`MLKEMUnitarySeries`), every `m × n` matrix `M₀` over `ZMod 2` admits a non-zero left-kernel
vector `v : Fin m → ZMod 2` with `v ᵥ* M₀ = 0`. -/
theorem gf2_exists_nonzero_kernel_of_lt {m n : ℕ} (hnm : n < m)
    (M₀ : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ v : Fin m → ZMod 2, v ≠ 0 ∧ Matrix.vecMul v M₀ = 0 := by
  let f : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) := Matrix.vecMulLinear M₀
  have hfin : Module.finrank (ZMod 2) (Fin n → ZMod 2) < Module.finrank (ZMod 2) (Fin m → ZMod 2) := by
    simp [hnm]
  have hnotinj : ¬ Function.Injective f := fun hinj => by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨v, hfv, hvne⟩ := hnotinj
  exact ⟨v, hvne, hfv⟩

end QL.MLKEMn256
