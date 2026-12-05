/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectMatMul2p15Proc
public import QL.MLKEMn256.MLKEMDirectMatEncodeBridge

/-!
# Algebraic Soundness of `matMul2p15Proc` in `Matrix (Fin u) (Fin u) (Negacyclic (ZMod 32768) 256)`

Proves that the executable `Crypto.Lang` procedures `negacyclicAdd2p15Proc`,
`negacyclicMul2p15Proc`, and `matMul2p15Proc` (`MLKEMDirectLiftProc.lean`,
`MLKEMDirectMatMul2p15Proc.lean`) compute exact ring addition, ring multiplication, and
matrix multiplication in `Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2^15)) 256)` (the
ambient ring of `MLKEMUnitaryGroup u 256 15`):

1. **`wordPolyToNeg2p15`** & **`wordMatToNeg2p15`**: decode packed `Crypto.Word` vectors
   into `Negacyclic (ZMod (2^15)) 256` and `Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2^15)) 256)`.
2. **`wordPolyToNeg2p15_add`**: exact homomorphism for `negacyclicAdd2p15Spec`.
3. **`wordPolyToNeg2p15_mul`**: exact homomorphism for `negacyclicMul2p15Spec`.
4. **`wordMatToNeg2p15_mul`**: exact matrix-product homomorphism for `matMul2p15Spec`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang QL Matrix
open scoped Classical BigOperators

/-! ## 1. Decoding Packed `Crypto.Word` Polynomials & Matrices into `Negacyclic (ZMod (2^15)) 256` -/

/-- Decode a 256-word vector into `Negacyclic (ZMod (2 ^ 15)) 256` (taking each word `mod 2^15`). -/
@[expose] noncomputable def wordPolyToNeg2p15 (a : Fin 256 → Crypto.Word) :
    Negacyclic (ZMod (2 ^ 15)) 256 :=
  Negacyclic.ofCoefficients fun k => ((a k).toNat : ZMod (2 ^ 15))

/-- Decode a packed `u * u * 256`-word vector into a `u × u` matrix over `Negacyclic (ZMod (2 ^ 15)) 256`. -/
@[expose] noncomputable def wordMatToNeg2p15 {u : ℕ} (M : Fin (u * u * 256) → Crypto.Word) :
    Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2 ^ 15)) 256) :=
  Matrix.of fun r c => wordPolyToNeg2p15 (getPolyBlock2p15 M r c)

private lemma toNat_and_32767_w (x : Crypto.Word) :
    (x &&& (32767 : Crypto.Word)).toNat = x.toNat % 2 ^ 15 := by
  rw [BitVec.toNat_and]
  have h32 : (32767 : Crypto.Word).toNat = 2 ^ 15 - 1 := by decide
  rw [h32, Nat.and_two_pow_sub_one_eq_mod]

private lemma zmod_cast_and_32767 (x : Crypto.Word) :
    (((x &&& (32767 : Crypto.Word)).toNat : ℕ) : ZMod (2 ^ 15)) = (x.toNat : ZMod (2 ^ 15)) := by
  rw [toNat_and_32767_w, ZMod.natCast_mod]

private lemma zmod_cast_add_word (x y : Crypto.Word) :
    (((x + y).toNat : ℕ) : ZMod (2 ^ 15)) = (x.toNat : ZMod (2 ^ 15)) + (y.toNat : ZMod (2 ^ 15)) := by
  rw [BitVec.toNat_add]
  have hdvd : (2 ^ 15 : ℕ) ∣ 2 ^ wordBits := by
    have : wordBits = 64 := rfl
    rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_modEq (x.toNat + y.toNat) (2 ^ wordBits) |>.of_dvd hdvd

private lemma zmod_cast_mul_word (x y : Crypto.Word) :
    (((x * y).toNat : ℕ) : ZMod (2 ^ 15)) = (x.toNat : ZMod (2 ^ 15)) * (y.toNat : ZMod (2 ^ 15)) := by
  rw [BitVec.toNat_mul]
  have hdvd : (2 ^ 15 : ℕ) ∣ 2 ^ wordBits := by
    have : wordBits = 64 := rfl
    rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_modEq (x.toNat * y.toNat) (2 ^ wordBits) |>.of_dvd hdvd

private lemma zmod_cast_sub_word (x y : Crypto.Word) :
    (((x - y).toNat : ℕ) : ZMod (2 ^ 15)) = (x.toNat : ZMod (2 ^ 15)) - (y.toNat : ZMod (2 ^ 15)) := by
  have hadd : (x - y) + y = x := BitVec.sub_add_cancel x y
  have h1 := zmod_cast_add_word (x - y) y
  rw [hadd] at h1
  linear_combination -h1

/-! ## 2. Exact Ring & Matrix Homomorphism Theorems -/

theorem wordPolyToNeg2p15_add (a b : Fin 256 → Crypto.Word) :
    wordPolyToNeg2p15 (negacyclicAdd2p15Spec a b) =
      wordPolyToNeg2p15 a + wordPolyToNeg2p15 b := by
  apply Negacyclic.coefficients_injective
  funext k
  simp only [wordPolyToNeg2p15, negacyclicAdd2p15Spec, Negacyclic.coefficients_ofCoefficients,
    map_add, Pi.add_apply]
  rw [zmod_cast_and_32767, zmod_cast_add_word]

theorem wordPolyToNeg2p15_mul (a b : Fin 256 → Crypto.Word) :
    wordPolyToNeg2p15 (negacyclicMul2p15Spec a b) =
      wordPolyToNeg2p15 a * wordPolyToNeg2p15 b := by
  apply Negacyclic.coefficients_injective
  funext k
  simp only [wordPolyToNeg2p15, Negacyclic.coefficients_ofCoefficients]
  have hstep : ∀ (m : ℕ) (hm : m ≤ 256),
      (((Fin.foldl m (fun acc (i : Fin m) =>
          negacyclicMul2p15Step a b k ⟨i.val, by omega⟩ acc) (0 : Crypto.Word)).toNat : ℕ) : ZMod (2 ^ 15)) =
      ∑ i : Fin m,
        let i' : Fin 256 := ⟨i.val, by omega⟩
        if i' ≤ k then
          ((a i').toNat : ZMod (2 ^ 15)) * ((b (k - i')).toNat : ZMod (2 ^ 15))
        else
          -((a i').toNat : ZMod (2 ^ 15)) * ((b (k - i')).toNat : ZMod (2 ^ 15)) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      set prev := Fin.foldl t (fun acc (i : Fin t) =>
        negacyclicMul2p15Step a b k ⟨i.val, by omega⟩ acc) (0 : Crypto.Word)
      have hih := ih (by omega)
      change (((negacyclicMul2p15Step a b k ⟨t, by omega⟩ prev).toNat : ℕ) : ZMod (2 ^ 15)) = _
      unfold negacyclicMul2p15Step
      dsimp only
      by_cases hle : t ≤ k.val
      · have hfin_le : (⟨t, by omega⟩ : Fin 256) ≤ k := hle
        rw [ite_eq_left hle, ite_eq_left hfin_le, zmod_cast_and_32767, zmod_cast_add_word,
          zmod_cast_and_32767, zmod_cast_mul_word, hih]
        congr 1; congr 1
        have hsub : k - (⟨t, by omega⟩ : Fin 256) = ⟨(k.val + 256 - t) % 256, Nat.mod_lt _ (by decide)⟩ := by
          apply Fin.ext
          rw [Fin.sub_val_of_le hfin_le]
          dsimp only; omega
        rw [hsub]
      · have hfin_nle : ¬((⟨t, by omega⟩ : Fin 256) ≤ k) := hle
        rw [ite_eq_right hle, ite_eq_right hfin_nle, zmod_cast_and_32767, zmod_cast_sub_word,
          zmod_cast_add_word, zmod_cast_and_32767, zmod_cast_mul_word, hih]
        have h32768 : (((32768 : Crypto.Word).toNat : ℕ) : ZMod (2 ^ 15)) = 0 := by
          have : (32768 : Crypto.Word).toNat = 2 ^ 15 := by decide
          rw [this, ZMod.natCast_self]
        rw [h32768, add_zero]
        have hsub : k - (⟨t, by omega⟩ : Fin 256) = ⟨(k.val + 256 - t) % 256, Nat.mod_lt _ (by decide)⟩ := by
          apply Fin.ext
          rw [Fin.coe_sub_iff_lt.mpr (not_le.mp hfin_nle)]
          dsimp only; omega
        rw [hsub]; ring
  have hfull := hstep 256 le_rfl
  simp only [Fin.eta] at hfull
  change (((Fin.foldl 256 (fun acc i => negacyclicMul2p15Step a b k i acc) 0).toNat : ℕ) : ZMod (2 ^ 15)) = _
  rw [hfull, Negacyclic.coefficients_mul]
  simp only [Negacyclic.coefficients_ofCoefficients, neg_mul]

theorem wordMatToNeg2p15_mul (u : ℕ) (A B : Fin (u * u * 256) → Crypto.Word) :
    wordMatToNeg2p15 (matMul2p15Spec u A B) =
      wordMatToNeg2p15 A * wordMatToNeg2p15 B := by
  apply Matrix.ext; intro r c
  simp only [wordMatToNeg2p15, Matrix.of_apply, Matrix.mul_apply]
  have hblk : getPolyBlock2p15 (matMul2p15Spec u A B) r c = matMul2p15Block A B r c := by
    funext k
    unfold getPolyBlock2p15 matMul2p15Spec
    dsimp only
    have hdiv : ((r.val * u + c.val) * 256 + k.val) / 256 = r.val * u + c.val := by
      rw [mul_comm _ 256, Nat.mul_add_div (by decide), Nat.div_eq_of_lt k.isLt, Nat.add_zero]
    have hmod : ((r.val * u + c.val) * 256 + k.val) % 256 = k.val := by
      rw [mul_comm _ 256, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    have hsymm : finProdFinEquiv.symm ⟨((r.val * u + c.val) * 256 + k.val) / 256, by
        have : r.val * u + c.val < u * u := by nlinarith [r.isLt, c.isLt]
        omega⟩ = (r, c) := by
      apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]
      apply Fin.ext; dsimp [finProdFinEquiv]; rw [hdiv]; ring
    rw [hsymm]
    congr 1; apply Fin.ext; exact hmod
  rw [hblk]
  unfold matMul2p15Block
  have hsum : ∀ (m : ℕ) (hm : m ≤ u),
      wordPolyToNeg2p15 (Fin.foldl m (fun acc (t : Fin m) =>
        negacyclicAdd2p15Spec acc
          (negacyclicMul2p15Spec (getPolyBlock2p15 A r ⟨t.val, by omega⟩)
                                 (getPolyBlock2p15 B ⟨t.val, by omega⟩ c)))
        (fun _ => (0 : Crypto.Word))) =
      ∑ t : Fin m,
        wordPolyToNeg2p15 (getPolyBlock2p15 A r ⟨t.val, by omega⟩) *
        wordPolyToNeg2p15 (getPolyBlock2p15 B ⟨t.val, by omega⟩ c) := by
    intro m; induction m with
    | zero =>
      intro _; simp only [Fin.foldl_zero, Finset.univ_eq_empty, Finset.sum_empty]
      apply Negacyclic.coefficients_injective; funext k
      simp [wordPolyToNeg2p15, Negacyclic.coefficients_ofCoefficients]
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [wordPolyToNeg2p15_add, wordPolyToNeg2p15_mul, ih (by omega)]
  have hfull := hsum u le_rfl
  simpa only [Fin.eta] using hfull

end QL.MLKEMn256

end
