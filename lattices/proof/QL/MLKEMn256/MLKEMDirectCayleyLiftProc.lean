/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectMatMul2p15Alg

/-!
# Executable `u × u` Cayley Layer Lift `I + 2^j * X (mod 2^15)` & Algebraic Soundness

Implements the executable `Crypto.Lang` procedure `cayleyMatLift2p15Proc` lifting a
packed `u * u * 256`-word matrix `X` at doubling layer `j` (`j < 64`) to `I + 2^j * X mod 2^15`
in `< 2^15` cycles (branch-free: `u^2 * 256` shifts + `u` diagonal `+1` updates):

1. **`cayleyMatLift2p15Spec`** & **`cayleyMatLift2p15Proc`**: pure spec and executable proc.
2. **`den_cayleyMatLift2p15Proc`**: exact denotational proof matching `cayleyMatLift2p15Spec`.
3. **`wordMatToNeg2p15_cayleyMatLift`**: proves exact algebraic identity
   `wordMatToNeg2p15 (cayleyMatLift2p15Spec u j X) = 1 + ((2 ^ j : ℕ) : Negacyclic (ZMod (2^15)) 256) • wordMatToNeg2p15 X`
   in `Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2^15)) 256)`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm QL Matrix
open scoped Classical

/-! ## 1. Pure Specification & Executable Procedure -/

/-- Pure specification of `I + 2^j * X (mod 2^15)` in packed `u * u * 256` layout. -/
@[expose] def cayleyMatLift2p15Spec (u j : ℕ) (X : Fin (u * u * 256) → Crypto.Word) :
    Fin (u * u * 256) → Crypto.Word :=
  fun idx =>
    let base := (X idx <<< j) &&& (32767 : Crypto.Word)
    have hblk : idx.val / 256 < u * u := by omega
    let rc := finProdFinEquiv.symm ⟨idx.val / 256, hblk⟩
    if rc.1 = rc.2 ∧ idx.val % 256 = 0 then (base + (1 : Crypto.Word)) &&& (32767 : Crypto.Word)
    else base

/-- Branch-free executable `Crypto.Lang` procedure computing `I + 2^j * X (mod 2^15)`. -/
@[expose] proc cayleyMatLift2p15Proc (u j : ℕ) (hj : j < 64)
    (in X : vec (u * u * 256))
    (var out : vec (u * u * 256))
    using Arity.empty.withCoin.qsig :=
  for idx in range (u * u * 256) do
    out[idx] := (X[idx] <<< j) &&& 32767
  for r in range u do
    out[(r * u + r) * 256] := (out[(r * u + r) * 256] + 1) &&& 32767

/-! ## 2. Exact Denotational Proof -/

theorem den_cayleyMatLift2p15Proc (u j : ℕ) (hj : j < 64)
    (X out : Fin (u * u * 256) → Crypto.Word) :
    ⟦cayleyMatLift2p15Proc u j hj⟧ { X } { out } =
      .done { out := cayleyMatLift2p15Spec u j X } := by
  run_proc [cayleyMatLift2p15Proc]
  set baseFn : Fin (u * u * 256) → Crypto.Word := fun idx => (X idx <<< j) &&& 32767#wordBits
  have hdiag : ∀ (m : ℕ) (hm : m ≤ u),
      Fin.foldl m (fun (x : Fin (u * u * 256) → Crypto.Word) (r : Fin m) =>
        let pos : Fin (u * u * 256) := ⟨(r.val * u + r.val) * 256, by
          have : r.val * u + r.val < u * u := by nlinarith [r.isLt]
          omega⟩
        Function.update x pos ((x pos + 1#wordBits) &&& 32767#wordBits)) baseFn =
      fun idx : Fin (u * u * 256) =>
        have hblk : idx.val / 256 < u * u := by omega
        let rc := finProdFinEquiv.symm ⟨idx.val / 256, hblk⟩
        if rc.1 = rc.2 ∧ rc.1.val < m ∧ idx.val % 256 = 0 then
          (baseFn idx + 1#wordBits) &&& 32767#wordBits
        else baseFn idx := by
    intro m; induction m with
    | zero => intro _; funext idx; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hpos_lt : (s * u + s) * 256 < u * u * 256 := by
        have : s * u + s < u * u := by nlinarith
        omega
      let pos : Fin (u * u * 256) := ⟨(s * u + s) * 256, hpos_lt⟩
      have hpos_div : pos.val / 256 = s * u + s := by
        dsimp [pos]; exact Nat.mul_div_cancel _ (by decide)
      have hpos_mod : pos.val % 256 = 0 := by
        dsimp [pos]; exact Nat.mul_mod_left _ 256
      have hpos_symm : finProdFinEquiv.symm ⟨pos.val / 256, by have := pos.isLt; omega⟩ = (⟨s, hs⟩, ⟨s, hs⟩) := by
        apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]
        apply Fin.ext; dsimp [finProdFinEquiv]; rw [hpos_div]; ring
      have hpos_old : (fun idx : Fin (u * u * 256) =>
          let rc := (finProdFinEquiv (m := u) (n := u)).symm ⟨idx.val / 256, by have := idx.isLt; omega⟩
          if rc.1 = rc.2 ∧ rc.1.val < s ∧ idx.val % 256 = 0 then
            (baseFn idx + 1#wordBits) &&& 32767#wordBits
          else baseFn idx) pos = baseFn pos := by
        dsimp only; rw [hpos_symm]; simp
      funext idx
      by_cases hEq : idx = pos
      · subst hEq
        rw [Function.update_self, hpos_old, hpos_symm, hpos_mod]
        simp
      · rw [Function.update_of_ne hEq]
        set rc := (finProdFinEquiv (m := u) (n := u)).symm ⟨idx.val / 256, by have := idx.isLt; omega⟩
        have hne_s : ¬(rc.1 = rc.2 ∧ rc.1.val = s ∧ idx.val % 256 = 0) := by
          rintro ⟨h12, h1s, hmod⟩
          apply hEq
          have hrc_eq : rc = (⟨s, hs⟩, ⟨s, hs⟩) := by
            ext
            · exact h1s
            · rw [← h12]; exact h1s
          have hdiv_eq : idx.val / 256 = s * u + s := by
            have hfin := congrArg (fun p => (finProdFinEquiv p).val) hrc_eq
            have happ : (finProdFinEquiv rc).val = idx.val / 256 := by
              dsimp [rc]; rw [Equiv.apply_symm_apply]
            rw [happ] at hfin
            dsimp [finProdFinEquiv] at hfin; nlinarith
          apply Fin.ext; dsimp [pos]
          have := Nat.div_add_mod idx.val 256
          rw [hdiv_eq, hmod] at this; omega
        by_cases hc : rc.1 = rc.2 ∧ rc.1.val < s ∧ idx.val % 256 = 0
        · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, Nat.lt_succ_of_lt hc.2.1, hc.2.2⟩]
        · have hc' : ¬(rc.1 = rc.2 ∧ rc.1.val < s + 1 ∧ idx.val % 256 = 0) := by
            rintro ⟨h1, h2, h3⟩; apply hc; refine ⟨h1, ?_, h3⟩
            by_cases h1s : rc.1.val = s
            · exact absurd ⟨h1, h1s, h3⟩ hne_s
            · omega
          rw [ite_eq_right hc, ite_eq_right hc']
  have hfull : Fin.foldl u (fun (x : Fin (u * u * 256) → Crypto.Word) (r : Fin u) =>
      let pos : Fin (u * u * 256) := ⟨(r.val * u + r.val) * 256, by
        have : r.val * u + r.val < u * u := by nlinarith [r.isLt]
        omega⟩
      Function.update x pos ((x pos + 1#wordBits) &&& 32767#wordBits)) baseFn =
      cayleyMatLift2p15Spec u j X := by
    funext idx
    have h1 := congrFun (hdiag u le_rfl) idx
    have hlt : idx.val / 256 / u < u := Nat.div_lt_of_lt_mul (by have := idx.isLt; omega)
    simpa [cayleyMatLift2p15Spec, baseFn, hlt] using h1
  refine congrArg (fun f => ITree.done (f, ())) ?_
  exact hfull

/-! ## 3. Exact Algebraic Soundness: `wordMatToNeg2p15 (I + 2^j * X)` -/

private lemma zmod_cast_shiftLeft_word (x : Crypto.Word) (j : ℕ) :
    ((((x <<< j) &&& (32767 : Crypto.Word)).toNat : ℕ) : ZMod (2 ^ 15)) =
      ((2 ^ j : ℕ) : ZMod (2 ^ 15)) * (x.toNat : ZMod (2 ^ 15)) := by
  have h32 : (32767 : Crypto.Word).toNat = 2 ^ 15 - 1 := by decide
  rw [BitVec.toNat_and, h32, Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod,
    BitVec.toNat_shiftLeft]
  have hdvd : (2 ^ 15 : ℕ) ∣ 2 ^ wordBits := by
    have : wordBits = 64 := rfl
    rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  have hshift : x.toNat <<< j = 2 ^ j * x.toNat := by
    rw [Nat.shiftLeft_eq, mul_comm]
  rw [hshift]
  exact Nat.mod_modEq (2 ^ j * x.toNat) (2 ^ wordBits) |>.of_dvd hdvd

private lemma zmod_cast_add1_32767 (x : Crypto.Word) :
    ((((x + (1 : Crypto.Word)) &&& (32767 : Crypto.Word)).toNat : ℕ) : ZMod (2 ^ 15)) =
      (x.toNat : ZMod (2 ^ 15)) + 1 := by
  have h32 : (32767 : Crypto.Word).toNat = 2 ^ 15 - 1 := by decide
  rw [BitVec.toNat_and, h32, Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, BitVec.toNat_add]
  have h1 : (1 : Crypto.Word).toNat = 1 := by decide
  rw [h1]
  have hdvd : (2 ^ 15 : ℕ) ∣ 2 ^ wordBits := by
    have : wordBits = 64 := rfl
    rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
  have hmod := Nat.mod_modEq (x.toNat + 1) (2 ^ wordBits) |>.of_dvd hdvd
  rw [← ZMod.natCast_eq_natCast_iff] at hmod
  simpa using hmod

/-- **Exact Algebraic Soundness of `cayleyMatLift2p15Proc`**:
`wordMatToNeg2p15 (cayleyMatLift2p15Spec u j X) = 1 + (2^j) • wordMatToNeg2p15 X`
in `Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2^15)) 256)`! -/
theorem wordMatToNeg2p15_cayleyMatLift (u j : ℕ) (X : Fin (u * u * 256) → Crypto.Word) :
    wordMatToNeg2p15 (cayleyMatLift2p15Spec u j X) =
      (1 : Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2 ^ 15)) 256)) +
      ((2 ^ j : ℕ) : ZMod (2 ^ 15)) • wordMatToNeg2p15 X := by
  apply Matrix.ext; intro r c
  apply Negacyclic.coefficients_injective
  funext k
  simp only [wordMatToNeg2p15, wordPolyToNeg2p15, getPolyBlock2p15, cayleyMatLift2p15Spec,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
    Negacyclic.coefficients_ofCoefficients, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdiv : ((r.val * u + c.val) * 256 + k.val) / 256 = r.val * u + c.val := by
    rw [mul_comm _ 256, Nat.mul_add_div (by decide), Nat.div_eq_of_lt k.isLt, Nat.add_zero]
  have hmod : ((r.val * u + c.val) * 256 + k.val) % 256 = k.val := by
    rw [mul_comm _ 256, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  have hsymm : finProdFinEquiv.symm ⟨((r.val * u + c.val) * 256 + k.val) / 256, by
      have : r.val * u + c.val < u * u := by nlinarith [r.isLt, c.isLt]
      omega⟩ = (r, c) := by
    apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]
    apply Fin.ext; dsimp [finProdFinEquiv]; rw [hdiv]; ring
  rw [hsymm, hmod]
  by_cases hrc : r = c
  · subst hrc
    by_cases hk0 : k.val = 0
    · have hk_eq : k = 0 := Fin.ext hk0
      subst hk_eq
      simp only [↓reduceIte, true_and]
      rw [ite_eq_left hk0, zmod_cast_add1_32767, zmod_cast_shiftLeft_word]
      have hone : Negacyclic.coefficients (1 : Negacyclic (ZMod (2 ^ 15)) 256) 0 = 1 := by
        simp [Negacyclic.coefficients_one]
      rw [hone]; ring
    · have hk_ne : k ≠ 0 := fun h => hk0 (congrArg Fin.val h)
      simp only [hk0, and_false, ↓reduceIte, zmod_cast_shiftLeft_word]
      have hone : Negacyclic.coefficients (1 : Negacyclic (ZMod (2 ^ 15)) 256) k = 0 := by
        simp [Negacyclic.coefficients_one, hk_ne]
      rw [hone, zero_add]
  · simp only [hrc, false_and, ↓reduceIte, zmod_cast_shiftLeft_word, map_zero, Pi.zero_apply, zero_add]

end QL.MLKEMn256

end
