/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectCayleyLiftProc
public import QL.MLKEMn256.MLKEMUnitaryLayers

/-!
# Executable `skewCoordsToMat2p15Proc` & Algebraic Equivalence with `skewHermMatrix`

Implements the executable `Crypto.Lang` procedure `skewCoordsToMat2p15Proc` unpacking
GF(2) skew-coordinates `(upper, diag)` into a packed `u * u * 256`-word skew-Hermitian
matrix over `(ℤ / 2^15 ℤ)[X] / (X^256 + 1)`, and proves:

1. **`skewCoordsToMat2p15Spec`** & **`skewCoordsToMat2p15Proc`**: pure spec and
   executable `Crypto.Lang` procedure (`< 2^16` cycles for `u ≤ 6`).
2. **`den_skewCoordsToMat2p15Proc`**: exact denotational proof matching `skewCoordsToMat2p15Spec`.
3. **`wordMatToNeg2p15_skewCoordsToMat`**: proves **exact equality**
   `wordMatToNeg2p15 (skewCoordsToMat2p15Spec u upper diag) = skewHermMatrix (κ := 15) (wordsToSkewCoords u upper diag)`
   in `MLKEMUnitaryRing u 256 15`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm QL Matrix
open scoped Classical

/-! ## 1. Pure Specifications & `SkewCoords` Bridge -/

/-- Interpret packed `Crypto.Word` bit arrays `(upper, diag)` as `SkewCoords u 128`. -/
@[expose] def wordsToSkewCoords (u : ℕ)
    (upper : Fin (u * u * 256) → Crypto.Word)
    (diag : Fin (u * 128) → Crypto.Word) : SkewCoords u 128 :=
  (fun p k =>
    have hlt : (p.1.1.val * u + p.1.2.val) * 256 + k.val < u * u * 256 := by
      have : p.1.1.val * u + p.1.2.val < u * u := by nlinarith [p.1.1.isLt, p.1.2.isLt]
      omega
    if (upper ⟨(p.1.1.val * u + p.1.2.val) * 256 + k.val, hlt⟩ &&& (1 : Crypto.Word)) = 0 then 0 else 1,
   fun i r =>
    have hlt : i.val * 128 + r.val < u * 128 := by nlinarith [i.isLt, r.isLt]
    if (diag ⟨i.val * 128 + r.val, hlt⟩ &&& (1 : Crypto.Word)) = 0 then 0 else 1)

/-- Pure specification of the unpacked skew-Hermitian matrix in packed `u * u * 256` layout. -/
@[expose] def skewCoordsToMat2p15Spec (u : ℕ)
    (upper : Fin (u * u * 256) → Crypto.Word)
    (diag : Fin (u * 128) → Crypto.Word) : Fin (u * u * 256) → Crypto.Word :=
  fun idx =>
    have hblk : idx.val / 256 < u * u := by omega
    let rc := (finProdFinEquiv (m := u) (n := u)).symm ⟨idx.val / 256, hblk⟩
    let k := idx.val % 256
    have hk : k < 256 := Nat.mod_lt _ (by decide)
    if rc.1.val < rc.2.val then
      upper idx &&& (1 : Crypto.Word)
    else if rc.2.val < rc.1.val then
      let b0 := upper ⟨(rc.2.val * u + rc.1.val) * 256 + (if k = 0 then 0 else 256 - k), by
        have h1 : rc.2.val * u + rc.1.val < u * u := by nlinarith [rc.1.isLt, rc.2.isLt]
        split_ifs <;> omega⟩ &&& (1 : Crypto.Word)
      if k = 0 then ((32768 : Crypto.Word) - b0) &&& (32767 : Crypto.Word) else b0
    else
      if hk0 : k = 0 then (0 : Crypto.Word)
      else if hk128 : k ≤ 128 then
        diag ⟨rc.1.val * 128 + (k - 1), by have := rc.1.isLt; omega⟩ &&& (1 : Crypto.Word)
      else
        diag ⟨rc.1.val * 128 + (255 - k), by have := rc.1.isLt; omega⟩ &&& (1 : Crypto.Word)

/-! ## 2. Exact Algebraic Equivalence with `skewHermMatrix` -/

private lemma bit_to_zmod2p15 (w : Crypto.Word) :
    (((w &&& (1 : Crypto.Word)).toNat : ℕ) : ZMod (2 ^ 15)) =
      liftBit 15 (if (w &&& (1 : Crypto.Word)) = 0 then (0 : ZMod 2) else 1) := by
  have h1 : (1 : Crypto.Word).toNat = 2 ^ 1 - 1 := by decide
  have hlt : (w &&& (1 : Crypto.Word)).toNat < 2 := by
    rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  by_cases hz : (w &&& (1 : Crypto.Word)) = 0
  · rw [hz, ite_eq_left rfl]; rfl
  · have hne : (w &&& (1 : Crypto.Word)).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h))
    have heq1 : (w &&& (1 : Crypto.Word)).toNat = 1 := by omega
    rw [ite_eq_right hz, heq1]; rfl

private lemma neg_bit_to_zmod2p15 (w : Crypto.Word) :
    (((((32768 : Crypto.Word) - (w &&& (1 : Crypto.Word))) &&& (32767 : Crypto.Word)).toNat : ℕ) : ZMod (2 ^ 15)) =
      -liftBit 15 (if (w &&& (1 : Crypto.Word)) = 0 then (0 : ZMod 2) else 1) := by
  have h1 : (1 : Crypto.Word).toNat = 2 ^ 1 - 1 := by decide
  have hlt : (w &&& (1 : Crypto.Word)).toNat < 2 := by
    rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  by_cases hz : (w &&& (1 : Crypto.Word)) = 0
  · rw [hz, ite_eq_left rfl]
    have hval : (((32768 : Crypto.Word) - 0) &&& (32767 : Crypto.Word)).toNat = 0 := by decide
    simp [hval, liftBit]
  · have hne : (w &&& (1 : Crypto.Word)).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h))
    have heq1 : (w &&& (1 : Crypto.Word)) = 1 := BitVec.eq_of_toNat_eq (by
      have : (1 : Crypto.Word).toNat = 1 := by decide
      omega)
    rw [heq1, ite_eq_right (by decide)]
    have hval : (((32768 : Crypto.Word) - 1) &&& (32767 : Crypto.Word)).toNat = 32767 := by decide
    rw [hval]
    have hneg : ((32767 : ℕ) : ZMod (2 ^ 15)) = -1 := by decide
    rw [hneg]; rfl

/-- **Exact Algebraic Equivalence**: `wordMatToNeg2p15 (skewCoordsToMat2p15Spec u upper diag)`
equals `skewHermMatrix (κ := 15) (wordsToSkewCoords u upper diag)` **IDENTICALLY** in
`MLKEMUnitaryRing u 256 15`! -/
theorem wordMatToNeg2p15_skewCoordsToMat (u : ℕ)
    (upper : Fin (u * u * 256) → Crypto.Word)
    (diag : Fin (u * 128) → Crypto.Word) :
    wordMatToNeg2p15 (skewCoordsToMat2p15Spec u upper diag) =
      skewHermMatrix (κ := 15) (wordsToSkewCoords u upper diag) := by
  apply Matrix.ext; intro r c
  apply Negacyclic.coefficients_injective
  funext k
  simp only [wordMatToNeg2p15, wordPolyToNeg2p15, getPolyBlock2p15, skewCoordsToMat2p15Spec,
    skewHermMatrix, Matrix.of_apply, Negacyclic.coefficients_ofCoefficients]
  have hdiv : ((r.val * u + c.val) * 256 + k.val) / 256 = r.val * u + c.val := by
    rw [mul_comm _ 256, Nat.mul_add_div (by decide), Nat.div_eq_of_lt k.isLt, Nat.add_zero]
  have hmod : ((r.val * u + c.val) * 256 + k.val) % 256 = k.val := by
    rw [mul_comm _ 256, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  have hsymm : (finProdFinEquiv (m := u) (n := u)).symm ⟨((r.val * u + c.val) * 256 + k.val) / 256, by
      have : r.val * u + c.val < u * u := by nlinarith [r.isLt, c.isLt]
      omega⟩ = (r, c) := by
    apply (finProdFinEquiv (m := u) (n := u)).injective; rw [Equiv.apply_symm_apply]
    apply Fin.ext; dsimp [finProdFinEquiv]; rw [hdiv]; ring
  simp only [hsymm, hmod]
  by_cases hlt : r < c
  · have hlt_v : r.val < c.val := hlt
    simp only [hlt, hlt_v, ↓reduceDIte, ↓reduceIte, Negacyclic.coefficients_ofCoefficients, wordsToSkewCoords]
    exact bit_to_zmod2p15 _
  · have hlt_v : ¬(r.val < c.val) := hlt
    by_cases hgt : c < r
    · have hgt_v : c.val < r.val := hgt
      simp only [hlt, hlt_v, hgt, hgt_v, ↓reduceDIte, ↓reduceIte, map_neg, Pi.neg_apply]
      rw [show star (Negacyclic.ofCoefficients fun k_1 =>
            liftBit 15 ((wordsToSkewCoords u upper diag).1 ⟨(c, r), hgt⟩ k_1)) =
          Negacyclic.conjugate (Negacyclic.ofCoefficients fun k_1 =>
            liftBit 15 ((wordsToSkewCoords u upper diag).1 ⟨(c, r), hgt⟩ k_1)) from rfl,
        Negacyclic.coefficients_conjugate]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Fin.val_zero, ↓reduceIte, Negacyclic.coefficients_ofCoefficients, wordsToSkewCoords]
        exact neg_bit_to_zmod2p15 _
      · have hk0_v : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        have hneg_val : ((-k : Fin 256) : ℕ) = 256 - k.val := by
          have := Fin.val_neg' k
          rw [Nat.mod_eq_of_lt (by omega)] at this
          exact this
        simp only [hk0, hk0_v, ↓reduceIte, neg_neg, Negacyclic.coefficients_ofCoefficients, wordsToSkewCoords,
          hneg_val]
        exact bit_to_zmod2p15 _
    · have hgt_v : ¬(c.val < r.val) := hgt
      have hrc : r = c := le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
      subst hrc
      simp only [hlt, hlt_v, hgt, hgt_v, ↓reduceDIte, ↓reduceIte, skewDiagPoly,
        Negacyclic.coefficients_ofCoefficients, wordsToSkewCoords]
      by_cases hk0 : k.val = 0
      · simp [hk0]
      · by_cases hk128 : k.val ≤ 128
        · simp only [hk0, hk128, ↓reduceIte, ↓reduceDIte]
          exact bit_to_zmod2p15 _
        · simp only [hk0, hk128, ↓reduceDIte]
          have hidx : 2 * 128 - k.val - 1 = 255 - k.val := by omega
          simp only [hidx]
          exact bit_to_zmod2p15 _

/-! ## 3. Single-Pass Executable `Crypto.Lang` Procedure & Exact Denotation -/

private lemma word_lt_via_div {a b N : ℕ} (ha : a < N) (hb : b < N) (hN : 0 < N)
    (hN2 : 2 * N < 2 ^ wordBits) :
    (((BitVec.ofNat wordBits a + BitVec.ofNat wordBits N - BitVec.ofNat wordBits b) /
      BitVec.ofNat wordBits N : Crypto.Word) = 0) ↔ a < b := by
  have hsub : (BitVec.ofNat wordBits a + BitVec.ofNat wordBits N - BitVec.ofNat wordBits b).toNat =
      a + N - b := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have ha' : a % 2 ^ wordBits = a := Nat.mod_eq_of_lt (by omega)
    have hb' : b % 2 ^ wordBits = b := Nat.mod_eq_of_lt (by omega)
    have hN' : N % 2 ^ wordBits = N := Nat.mod_eq_of_lt (by omega)
    have haN' : (a + N) % 2 ^ wordBits = a + N := Nat.mod_eq_of_lt (by omega)
    rw [ha', hb', hN', haN']
    have h1 : (2 ^ wordBits - b + (a + N)) % 2 ^ wordBits = a + N - b := by
      have h2 : 2 ^ wordBits - b + (a + N) = 2 ^ wordBits + (a + N - b) := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact h1
  have hdiv : ((BitVec.ofNat wordBits a + BitVec.ofNat wordBits N - BitVec.ofNat wordBits b) /
      BitVec.ofNat wordBits N).toNat = (a + N - b) / N := by
    rw [BitVec.toNat_udiv, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro h0
    have hq0 : (a + N - b) / N = 0 := by
      have := congrArg BitVec.toNat h0
      rw [hdiv] at this
      simpa using this
    by_contra hge
    have h1 : 1 ≤ (a + N - b) / N := (Nat.le_div_iff_mul_le hN).mpr (by omega)
    omega
  · intro hlt
    apply BitVec.eq_of_toNat_eq
    rw [hdiv, Nat.div_eq_of_lt (by omega)]
    rfl

/-- Single-pass executable `Crypto.Lang` procedure unpacking `(upper, diag)` directly into
`skewCoordsToMat2p15Spec u upper diag` (visiting each `(r, c, k)` cell exactly once). -/
@[expose] proc skewCoordsToMat2p15Proc (u : ℕ) (_hu : 0 < u)
    (in upper : vec (u * u * 256))
    (in diag : vec (u * 128))
    (var out : vec (u * u * 256))
    using Arity.empty.withCoin.qsig :=
  for r in range u do
    for c in range u do
      -- `k = 0`
      if ((r + u - c) / u : Crypto.Word) = 0 then
        out[(r * u + c) * 256] := upper[(r * u + c) * 256] &&& 1
      else
        if ((c + u - r) / u : Crypto.Word) = 0 then
          out[(r * u + c) * 256] := (32768 - (upper[(c * u + r) * 256] &&& 1)) &&& 32767
        else
          out[(r * u + c) * 256] := 0
      -- `k = 1 .. 128` (`k = m + 1`)
      for m in range 128 do
        if ((r + u - c) / u : Crypto.Word) = 0 then
          out[(r * u + c) * 256 + (m + 1)] := upper[(r * u + c) * 256 + (m + 1)] &&& 1
        else
          if ((c + u - r) / u : Crypto.Word) = 0 then
            out[(r * u + c) * 256 + (m + 1)] := upper[(c * u + r) * 256 + (255 - m)] &&& 1
          else
            out[(r * u + c) * 256 + (m + 1)] := diag[r * 128 + m] &&& 1
      -- `k = 129 .. 255` (`k = m + 129`)
      for m in range 127 do
        if ((r + u - c) / u : Crypto.Word) = 0 then
          out[(r * u + c) * 256 + (m + 129)] := upper[(r * u + c) * 256 + (m + 129)] &&& 1
        else
          if ((c + u - r) / u : Crypto.Word) = 0 then
            out[(r * u + c) * 256 + (m + 129)] := upper[(c * u + r) * 256 + (127 - m)] &&& 1
          else
            out[(r * u + c) * 256 + (m + 129)] := diag[r * 128 + (126 - m)] &&& 1

private lemma skewCell0_eq {u : ℕ} (hu : 0 < u) (hu64 : 2 * u < 2 ^ wordBits)
    (upper : Fin (u * u * 256) → Crypto.Word) (diag : Fin (u * 128) → Crypto.Word) (r c : Fin u) :
    (if ((BitVec.ofNat wordBits r.val + (u : Crypto.Word) - BitVec.ofNat wordBits c.val) /
          (u : Crypto.Word) : Crypto.Word) = 0 then
        upper ⟨(r.val * u + c.val) * 256, by nlinarith [r.isLt, c.isLt]⟩ &&& 1
      else if ((BitVec.ofNat wordBits c.val + (u : Crypto.Word) - BitVec.ofNat wordBits r.val) /
          (u : Crypto.Word) : Crypto.Word) = 0 then
        (32768 - (upper ⟨(c.val * u + r.val) * 256, by nlinarith [r.isLt, c.isLt]⟩ &&& 1)) &&& 32767
      else (0 : Crypto.Word)) =
    skewCoordsToMat2p15Spec u upper diag ⟨(r.val * u + c.val) * 256, by nlinarith [r.isLt, c.isLt]⟩ := by
  unfold skewCoordsToMat2p15Spec
  have hdiv : ((r.val * u + c.val) * 256) / 256 = r.val * u + c.val := Nat.mul_div_cancel _ (by decide)
  have hmod : ((r.val * u + c.val) * 256) % 256 = 0 := Nat.mul_mod_left _ _
  have hsymm : (finProdFinEquiv (m := u) (n := u)).symm ⟨((r.val * u + c.val) * 256) / 256, by
      rw [hdiv]; nlinarith [r.isLt, c.isLt]⟩ = (r, c) := by
    apply (finProdFinEquiv (m := u) (n := u)).injective; rw [Equiv.apply_symm_apply]
    apply Fin.ext; dsimp [finProdFinEquiv]; rw [hdiv]; ring
  simp only [hsymm, hmod]
  have hrc := word_lt_via_div r.isLt c.isLt hu hu64
  have hcr := word_lt_via_div c.isLt r.isLt hu hu64
  have huw : (u : Crypto.Word) = BitVec.ofNat wordBits u := rfl
  simp only [huw]
  by_cases h1 : r.val < c.val
  · simp [hrc.mpr h1, h1]
  · have h1' : ¬(((BitVec.ofNat wordBits r.val + BitVec.ofNat wordBits u - BitVec.ofNat wordBits c.val) /
        BitVec.ofNat wordBits u : Crypto.Word) = 0) := fun h => h1 (hrc.mp h)
    by_cases h2 : c.val < r.val
    · simp only [h1, h1', hcr.mpr h2, h2, ↓reduceIte, Nat.add_zero]
    · have h2' : ¬(((BitVec.ofNat wordBits c.val + BitVec.ofNat wordBits u - BitVec.ofNat wordBits r.val) /
          BitVec.ofNat wordBits u : Crypto.Word) = 0) := fun h => h2 (hcr.mp h)
      simp only [h1, h1', h2, h2', ↓reduceIte, ↓reduceDIte]

private lemma skewCell1_eq {u : ℕ} (hu : 0 < u) (hu64 : 2 * u < 2 ^ wordBits)
    (upper : Fin (u * u * 256) → Crypto.Word) (diag : Fin (u * 128) → Crypto.Word)
    (r c : Fin u) (m : Fin 128) :
    (if ((BitVec.ofNat wordBits r.val + (u : Crypto.Word) - BitVec.ofNat wordBits c.val) /
          (u : Crypto.Word) : Crypto.Word) = 0 then
        upper ⟨(r.val * u + c.val) * 256 + (m.val + 1), by nlinarith [r.isLt, c.isLt, m.isLt]⟩ &&& 1
      else if ((BitVec.ofNat wordBits c.val + (u : Crypto.Word) - BitVec.ofNat wordBits r.val) /
          (u : Crypto.Word) : Crypto.Word) = 0 then
        upper ⟨(c.val * u + r.val) * 256 + (255 - m.val), by
          have hm : 255 - m.val < 256 := Nat.lt_of_le_of_lt (Nat.sub_le 255 m.val) (by decide)
          nlinarith [r.isLt, c.isLt]⟩ &&& 1
      else diag ⟨r.val * 128 + m.val, by nlinarith [r.isLt, m.isLt]⟩ &&& 1) =
    skewCoordsToMat2p15Spec u upper diag
      ⟨(r.val * u + c.val) * 256 + (m.val + 1), by nlinarith [r.isLt, c.isLt, m.isLt]⟩ := by
  unfold skewCoordsToMat2p15Spec
  have hk : m.val + 1 < 256 := by omega
  have hdiv : ((r.val * u + c.val) * 256 + (m.val + 1)) / 256 = r.val * u + c.val := by
    rw [mul_comm _ 256, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hk, Nat.add_zero]
  have hmod : ((r.val * u + c.val) * 256 + (m.val + 1)) % 256 = m.val + 1 := by
    rw [mul_comm _ 256, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  have hsymm : (finProdFinEquiv (m := u) (n := u)).symm ⟨((r.val * u + c.val) * 256 + (m.val + 1)) / 256, by
      rw [hdiv]; nlinarith [r.isLt, c.isLt]⟩ = (r, c) := by
    apply (finProdFinEquiv (m := u) (n := u)).injective; rw [Equiv.apply_symm_apply]
    apply Fin.ext; dsimp [finProdFinEquiv]; rw [hdiv]; ring
  simp only [hsymm, hmod]
  have hrc := word_lt_via_div r.isLt c.isLt hu hu64
  have hcr := word_lt_via_div c.isLt r.isLt hu hu64
  have huw : (u : Crypto.Word) = BitVec.ofNat wordBits u := rfl
  simp only [huw]
  by_cases h1 : r.val < c.val
  · simp [hrc.mpr h1, h1]
  · have h1' : ¬(((BitVec.ofNat wordBits r.val + BitVec.ofNat wordBits u - BitVec.ofNat wordBits c.val) /
        BitVec.ofNat wordBits u : Crypto.Word) = 0) := fun h => h1 (hrc.mp h)
    by_cases h2 : c.val < r.val
    · have hne0 : m.val + 1 ≠ 0 := by omega
      simp only [h1, h1', hcr.mpr h2, h2, hne0, ↓reduceIte]
      have heq : (c.val * u + r.val) * 256 + (255 - m.val) = (c.val * u + r.val) * 256 + (256 - (m.val + 1)) := by omega
      simp only [heq]
    · have h2' : ¬(((BitVec.ofNat wordBits c.val + BitVec.ofNat wordBits u - BitVec.ofNat wordBits r.val) /
          BitVec.ofNat wordBits u : Crypto.Word) = 0) := fun h => h2 (hcr.mp h)
      have hne0 : m.val + 1 ≠ 0 := by omega
      have hle : m.val + 1 ≤ 128 := by omega
      simp only [h1, h1', h2, h2', hne0, hle, ↓reduceIte, ↓reduceDIte]
      have heq : r.val * 128 + m.val = r.val * 128 + (m.val + 1 - 1) := by omega
      simp only [heq]

private lemma skewCell2_eq {u : ℕ} (hu : 0 < u) (hu64 : 2 * u < 2 ^ wordBits)
    (upper : Fin (u * u * 256) → Crypto.Word) (diag : Fin (u * 128) → Crypto.Word)
    (r c : Fin u) (m : Fin 127) :
    (if ((BitVec.ofNat wordBits r.val + (u : Crypto.Word) - BitVec.ofNat wordBits c.val) /
          (u : Crypto.Word) : Crypto.Word) = 0 then
        upper ⟨(r.val * u + c.val) * 256 + (m.val + 129), by nlinarith [r.isLt, c.isLt, m.isLt]⟩ &&& 1
      else if ((BitVec.ofNat wordBits c.val + (u : Crypto.Word) - BitVec.ofNat wordBits r.val) /
          (u : Crypto.Word) : Crypto.Word) = 0 then
        upper ⟨(c.val * u + r.val) * 256 + (127 - m.val), by
          have hm : 127 - m.val < 256 := Nat.lt_of_le_of_lt (Nat.sub_le 127 m.val) (by decide)
          nlinarith [r.isLt, c.isLt]⟩ &&& 1
      else diag ⟨r.val * 128 + (126 - m.val), by
          have hm : 126 - m.val < 128 := Nat.lt_of_le_of_lt (Nat.sub_le 126 m.val) (by decide)
          nlinarith [r.isLt]⟩ &&& 1) =
    skewCoordsToMat2p15Spec u upper diag
      ⟨(r.val * u + c.val) * 256 + (m.val + 129), by nlinarith [r.isLt, c.isLt, m.isLt]⟩ := by
  unfold skewCoordsToMat2p15Spec
  have hk : m.val + 129 < 256 := by omega
  have hdiv : ((r.val * u + c.val) * 256 + (m.val + 129)) / 256 = r.val * u + c.val := by
    rw [mul_comm _ 256, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hk, Nat.add_zero]
  have hmod : ((r.val * u + c.val) * 256 + (m.val + 129)) % 256 = m.val + 129 := by
    rw [mul_comm _ 256, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  have hsymm : (finProdFinEquiv (m := u) (n := u)).symm ⟨((r.val * u + c.val) * 256 + (m.val + 129)) / 256, by
      rw [hdiv]; nlinarith [r.isLt, c.isLt]⟩ = (r, c) := by
    apply (finProdFinEquiv (m := u) (n := u)).injective; rw [Equiv.apply_symm_apply]
    apply Fin.ext; dsimp [finProdFinEquiv]; rw [hdiv]; ring
  simp only [hsymm, hmod]
  have hrc := word_lt_via_div r.isLt c.isLt hu hu64
  have hcr := word_lt_via_div c.isLt r.isLt hu hu64
  have huw : (u : Crypto.Word) = BitVec.ofNat wordBits u := rfl
  simp only [huw]
  by_cases h1 : r.val < c.val
  · simp [hrc.mpr h1, h1]
  · have h1' : ¬(((BitVec.ofNat wordBits r.val + BitVec.ofNat wordBits u - BitVec.ofNat wordBits c.val) /
        BitVec.ofNat wordBits u : Crypto.Word) = 0) := fun h => h1 (hrc.mp h)
    by_cases h2 : c.val < r.val
    · have hne0 : m.val + 129 ≠ 0 := by omega
      simp only [h1, h1', hcr.mpr h2, h2, hne0, ↓reduceIte]
      have heq : (c.val * u + r.val) * 256 + (127 - m.val) = (c.val * u + r.val) * 256 + (256 - (m.val + 129)) := by omega
      simp only [heq]
    · have h2' : ¬(((BitVec.ofNat wordBits c.val + BitVec.ofNat wordBits u - BitVec.ofNat wordBits r.val) /
          BitVec.ofNat wordBits u : Crypto.Word) = 0) := fun h => h2 (hcr.mp h)
      have hne0 : m.val + 129 ≠ 0 := by omega
      have hnle : ¬m.val + 129 ≤ 128 := by omega
      simp only [h1, h1', h2, h2', hne0, hnle, ↓reduceIte, ↓reduceDIte]
      have heq : r.val * 128 + (126 - m.val) = r.val * 128 + (255 - (m.val + 129)) := by omega
      simp only [heq]

private lemma ite_update_fin_pull {N : ℕ} (p q : Prop) [Decidable p] [Decidable q] {β : Type}
    (f : Fin N → β) (k : ℕ) (h₁ h₂ h₃ : k < N) (v₁ v₂ v₃ : β) :
    (if p then Function.update f ⟨k, h₁⟩ v₁
     else if q then Function.update f ⟨k, h₂⟩ v₂
     else Function.update f ⟨k, h₃⟩ v₃) =
    Function.update f ⟨k, h₁⟩ (if p then v₁ else if q then v₂ else v₃) := by
  split_ifs <;> rfl

private lemma foldl_update_range {N : ℕ} (target : Fin N → Crypto.Word)
    (base len : ℕ) (hlen : base + len ≤ N)
    (g : Fin len → Crypto.Word)
    (hg : ∀ i : Fin len, g i = target ⟨base + i.val, by omega⟩)
    (x : Fin N → Crypto.Word) :
    Fin.foldl len (fun a (i : Fin len) => Function.update a ⟨base + i.val, by omega⟩ (g i)) x =
    fun idx => if base ≤ idx.val ∧ idx.val < base + len then target idx else x idx := by
  have hgen : ∀ (n : ℕ) (hn : n ≤ len),
      Fin.foldl n (fun a (i : Fin n) => Function.update a ⟨base + i.val, by omega⟩ (g ⟨i.val, by omega⟩)) x =
      fun idx => if base ≤ idx.val ∧ idx.val < base + n then target idx else x idx := by
    intro n; induction n with
    | zero => intro _; funext idx; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega), hg ⟨s, hs⟩]
      funext idx
      by_cases heq : idx = ⟨base + s, by omega⟩
      · subst heq; rw [Function.update_self, ite_eq_left (by simp only [Fin.val_mk]; omega)]
      · rw [Function.update_of_ne heq]
        have hne : idx.val ≠ base + s := fun h => heq (Fin.ext h)
        by_cases hlt : base ≤ idx.val ∧ idx.val < base + s
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  simpa only [Fin.eta] using hgen len le_rfl

/-- Exact denotational semantics of `skewCoordsToMat2p15Proc`: computes `skewCoordsToMat2p15Spec`! -/
theorem den_skewCoordsToMat2p15Proc (u : ℕ) (hu : 0 < u) (hu64 : 2 * u < 2 ^ wordBits)
    (upper : Fin (u * u * 256) → Crypto.Word)
    (diag : Fin (u * 128) → Crypto.Word)
    (out : Fin (u * u * 256) → Crypto.Word) :
    ⟦skewCoordsToMat2p15Proc u hu⟧ { upper, diag } { out } =
      .done { out := skewCoordsToMat2p15Spec u upper diag } := by
  run_proc [skewCoordsToMat2p15Proc]
  refine congrArg (fun f => ITree.done (f, ())) ?_
  change Fin.foldl u (fun (a : Fin (u * u * 256) → Crypto.Word) (r : Fin u) =>
    Fin.foldl u (fun (x : Fin (u * u * 256) → Crypto.Word) (c : Fin u) =>
      Fin.foldl 127 (fun (a' : Fin (u * u * 256) → Crypto.Word) (m : Fin 127) =>
        (if ((BitVec.ofNat wordBits r.val + (u : Crypto.Word) - BitVec.ofNat wordBits c.val) /
              (u : Crypto.Word) : Crypto.Word) = 0 then
          (Function.update a' ⟨(r.val * u + c.val) * 256 + (m.val + 129), by nlinarith [r.isLt, c.isLt, m.isLt]⟩
            (upper ⟨(r.val * u + c.val) * 256 + (m.val + 129), by nlinarith [r.isLt, c.isLt, m.isLt]⟩ &&& 1), ())
        else if ((BitVec.ofNat wordBits c.val + (u : Crypto.Word) - BitVec.ofNat wordBits r.val) /
              (u : Crypto.Word) : Crypto.Word) = 0 then
          (Function.update a' ⟨(r.val * u + c.val) * 256 + (m.val + 129), by nlinarith [r.isLt, c.isLt, m.isLt]⟩
            (upper ⟨(c.val * u + r.val) * 256 + (127 - m.val), by
              have hm : 127 - m.val < 256 := Nat.lt_of_le_of_lt (Nat.sub_le 127 m.val) (by decide)
              nlinarith [r.isLt, c.isLt]⟩ &&& 1), ())
        else
          (Function.update a' ⟨(r.val * u + c.val) * 256 + (m.val + 129), by nlinarith [r.isLt, c.isLt, m.isLt]⟩
            (diag ⟨r.val * 128 + (126 - m.val), by
              have hm : 126 - m.val < 128 := Nat.lt_of_le_of_lt (Nat.sub_le 126 m.val) (by decide)
              nlinarith [r.isLt]⟩ &&& 1), ())).1)
      (Fin.foldl 128 (fun (a' : Fin (u * u * 256) → Crypto.Word) (m : Fin 128) =>
        (if ((BitVec.ofNat wordBits r.val + (u : Crypto.Word) - BitVec.ofNat wordBits c.val) /
              (u : Crypto.Word) : Crypto.Word) = 0 then
          (Function.update a' ⟨(r.val * u + c.val) * 256 + (m.val + 1), by nlinarith [r.isLt, c.isLt, m.isLt]⟩
            (upper ⟨(r.val * u + c.val) * 256 + (m.val + 1), by nlinarith [r.isLt, c.isLt, m.isLt]⟩ &&& 1), ())
        else if ((BitVec.ofNat wordBits c.val + (u : Crypto.Word) - BitVec.ofNat wordBits r.val) /
              (u : Crypto.Word) : Crypto.Word) = 0 then
          (Function.update a' ⟨(r.val * u + c.val) * 256 + (m.val + 1), by nlinarith [r.isLt, c.isLt, m.isLt]⟩
            (upper ⟨(c.val * u + r.val) * 256 + (255 - m.val), by
              have hm : 255 - m.val < 256 := Nat.lt_of_le_of_lt (Nat.sub_le 255 m.val) (by decide)
              nlinarith [r.isLt, c.isLt]⟩ &&& 1), ())
        else
          (Function.update a' ⟨(r.val * u + c.val) * 256 + (m.val + 1), by nlinarith [r.isLt, c.isLt, m.isLt]⟩
            (diag ⟨r.val * 128 + m.val, by nlinarith [r.isLt, m.isLt]⟩ &&& 1), ())).1)
      (if ((BitVec.ofNat wordBits r.val + (u : Crypto.Word) - BitVec.ofNat wordBits c.val) /
            (u : Crypto.Word) : Crypto.Word) = 0 then
        (Function.update x ⟨(r.val * u + c.val) * 256, by nlinarith [r.isLt, c.isLt]⟩
          (upper ⟨(r.val * u + c.val) * 256, by nlinarith [r.isLt, c.isLt]⟩ &&& 1), ())
      else if ((BitVec.ofNat wordBits c.val + (u : Crypto.Word) - BitVec.ofNat wordBits r.val) /
            (u : Crypto.Word) : Crypto.Word) = 0 then
        (Function.update x ⟨(r.val * u + c.val) * 256, by nlinarith [r.isLt, c.isLt]⟩
          ((32768 - (upper ⟨(c.val * u + r.val) * 256, by nlinarith [r.isLt, c.isLt]⟩ &&& 1)) &&& 32767), ())
      else
        (Function.update x ⟨(r.val * u + c.val) * 256, by nlinarith [r.isLt, c.isLt]⟩ 0, ())).1)) a) out =
    skewCoordsToMat2p15Spec u upper diag
  simp only [apply_ite Prod.fst, ite_update_fin_pull]
  have hrc_step : ∀ (r c : Fin u) (x : Fin (u * u * 256) → Crypto.Word),
      Fin.foldl 127 (fun a (m : Fin 127) =>
        Function.update a ⟨(r.val * u + c.val) * 256 + (m.val + 129), by nlinarith [r.isLt, c.isLt, m.isLt]⟩
          (if ((BitVec.ofNat wordBits r.val + (u : Crypto.Word) - BitVec.ofNat wordBits c.val) /
                (u : Crypto.Word) : Crypto.Word) = 0 then
              upper ⟨(r.val * u + c.val) * 256 + (m.val + 129), by nlinarith [r.isLt, c.isLt, m.isLt]⟩ &&& 1
            else if ((BitVec.ofNat wordBits c.val + (u : Crypto.Word) - BitVec.ofNat wordBits r.val) /
                (u : Crypto.Word) : Crypto.Word) = 0 then
              upper ⟨(c.val * u + r.val) * 256 + (127 - m.val), by
                have hm : 127 - m.val < 256 := Nat.lt_of_le_of_lt (Nat.sub_le 127 m.val) (by decide)
                nlinarith [r.isLt, c.isLt]⟩ &&& 1
            else diag ⟨r.val * 128 + (126 - m.val), by
                have hm : 126 - m.val < 128 := Nat.lt_of_le_of_lt (Nat.sub_le 126 m.val) (by decide)
                nlinarith [r.isLt]⟩ &&& 1))
      (Fin.foldl 128 (fun a (m : Fin 128) =>
        Function.update a ⟨(r.val * u + c.val) * 256 + (m.val + 1), by nlinarith [r.isLt, c.isLt, m.isLt]⟩
          (if ((BitVec.ofNat wordBits r.val + (u : Crypto.Word) - BitVec.ofNat wordBits c.val) /
                (u : Crypto.Word) : Crypto.Word) = 0 then
              upper ⟨(r.val * u + c.val) * 256 + (m.val + 1), by nlinarith [r.isLt, c.isLt, m.isLt]⟩ &&& 1
            else if ((BitVec.ofNat wordBits c.val + (u : Crypto.Word) - BitVec.ofNat wordBits r.val) /
                (u : Crypto.Word) : Crypto.Word) = 0 then
              upper ⟨(c.val * u + r.val) * 256 + (255 - m.val), by
                have hm : 255 - m.val < 256 := Nat.lt_of_le_of_lt (Nat.sub_le 255 m.val) (by decide)
                nlinarith [r.isLt, c.isLt]⟩ &&& 1
            else diag ⟨r.val * 128 + m.val, by nlinarith [r.isLt, m.isLt]⟩ &&& 1))
      (Function.update x ⟨(r.val * u + c.val) * 256, by nlinarith [r.isLt, c.isLt]⟩
        (if ((BitVec.ofNat wordBits r.val + (u : Crypto.Word) - BitVec.ofNat wordBits c.val) /
              (u : Crypto.Word) : Crypto.Word) = 0 then
            upper ⟨(r.val * u + c.val) * 256, by nlinarith [r.isLt, c.isLt]⟩ &&& 1
          else if ((BitVec.ofNat wordBits c.val + (u : Crypto.Word) - BitVec.ofNat wordBits r.val) /
              (u : Crypto.Word) : Crypto.Word) = 0 then
            (32768 - (upper ⟨(c.val * u + r.val) * 256, by nlinarith [r.isLt, c.isLt]⟩ &&& 1)) &&& 32767
          else 0))) =
      fun idx =>
        if (r.val * u + c.val) * 256 ≤ idx.val ∧ idx.val < (r.val * u + c.val) * 256 + 256 then
          skewCoordsToMat2p15Spec u upper diag idx
        else x idx := by
    intro r c x
    simp only [skewCell0_eq hu hu64 upper diag r c, skewCell1_eq hu hu64 upper diag r c,
      skewCell2_eq hu hu64 upper diag r c]
    have h1 := foldl_update_range (skewCoordsToMat2p15Spec u upper diag)
      ((r.val * u + c.val) * 256 + 1) 128 (by nlinarith [r.isLt, c.isLt])
      (fun m => skewCoordsToMat2p15Spec u upper diag ⟨(r.val * u + c.val) * 256 + 1 + m.val, by nlinarith [r.isLt, c.isLt, m.isLt]⟩)
      (fun _ => rfl)
    have h2 := foldl_update_range (skewCoordsToMat2p15Spec u upper diag)
      ((r.val * u + c.val) * 256 + 129) 127 (by nlinarith [r.isLt, c.isLt])
      (fun m => skewCoordsToMat2p15Spec u upper diag ⟨(r.val * u + c.val) * 256 + 129 + m.val, by nlinarith [r.isLt, c.isLt, m.isLt]⟩)
      (fun _ => rfl)
    have hrw1 : ∀ a,
        Fin.foldl 128 (fun a' (m : Fin 128) =>
          Function.update a' ⟨(r.val * u + c.val) * 256 + (m.val + 1), by nlinarith [r.isLt, c.isLt, m.isLt]⟩
            (skewCoordsToMat2p15Spec u upper diag ⟨(r.val * u + c.val) * 256 + (m.val + 1), by nlinarith [r.isLt, c.isLt, m.isLt]⟩)) a =
        fun idx => if (r.val * u + c.val) * 256 + 1 ≤ idx.val ∧ idx.val < (r.val * u + c.val) * 256 + 1 + 128 then
          skewCoordsToMat2p15Spec u upper diag idx else a idx := fun a => by
      have hf : (fun (a' : Fin (u * u * 256) → Crypto.Word) (m : Fin 128) =>
          Function.update a' ⟨(r.val * u + c.val) * 256 + (m.val + 1), by nlinarith [r.isLt, c.isLt, m.isLt]⟩
            (skewCoordsToMat2p15Spec u upper diag ⟨(r.val * u + c.val) * 256 + (m.val + 1), by nlinarith [r.isLt, c.isLt, m.isLt]⟩)) =
          (fun (a' : Fin (u * u * 256) → Crypto.Word) (m : Fin 128) =>
            Function.update a' ⟨(r.val * u + c.val) * 256 + 1 + m.val, by nlinarith [r.isLt, c.isLt, m.isLt]⟩
              (skewCoordsToMat2p15Spec u upper diag ⟨(r.val * u + c.val) * 256 + 1 + m.val, by nlinarith [r.isLt, c.isLt, m.isLt]⟩)) := by
        funext a' m
        have heq : (r.val * u + c.val) * 256 + (m.val + 1) = (r.val * u + c.val) * 256 + 1 + m.val := by omega
        simp only [heq]
      rw [hf]; exact h1 a
    have hrw2 : ∀ a,
        Fin.foldl 127 (fun a' (m : Fin 127) =>
          Function.update a' ⟨(r.val * u + c.val) * 256 + (m.val + 129), by nlinarith [r.isLt, c.isLt, m.isLt]⟩
            (skewCoordsToMat2p15Spec u upper diag ⟨(r.val * u + c.val) * 256 + (m.val + 129), by nlinarith [r.isLt, c.isLt, m.isLt]⟩)) a =
        fun idx => if (r.val * u + c.val) * 256 + 129 ≤ idx.val ∧ idx.val < (r.val * u + c.val) * 256 + 129 + 127 then
          skewCoordsToMat2p15Spec u upper diag idx else a idx := fun a => by
      have hf : (fun (a' : Fin (u * u * 256) → Crypto.Word) (m : Fin 127) =>
          Function.update a' ⟨(r.val * u + c.val) * 256 + (m.val + 129), by nlinarith [r.isLt, c.isLt, m.isLt]⟩
            (skewCoordsToMat2p15Spec u upper diag ⟨(r.val * u + c.val) * 256 + (m.val + 129), by nlinarith [r.isLt, c.isLt, m.isLt]⟩)) =
          (fun (a' : Fin (u * u * 256) → Crypto.Word) (m : Fin 127) =>
            Function.update a' ⟨(r.val * u + c.val) * 256 + 129 + m.val, by nlinarith [r.isLt, c.isLt, m.isLt]⟩
              (skewCoordsToMat2p15Spec u upper diag ⟨(r.val * u + c.val) * 256 + 129 + m.val, by nlinarith [r.isLt, c.isLt, m.isLt]⟩)) := by
        funext a' m
        have heq : (r.val * u + c.val) * 256 + (m.val + 129) = (r.val * u + c.val) * 256 + 129 + m.val := by omega
        simp only [heq]
      rw [hf]; exact h2 a
    rw [hrw2, hrw1]
    funext idx
    by_cases hb2 : (r.val * u + c.val) * 256 + 129 ≤ idx.val ∧ idx.val < (r.val * u + c.val) * 256 + 129 + 127
    · rw [ite_eq_left hb2, ite_eq_left (by omega)]
    · rw [ite_eq_right hb2]
      dsimp only
      by_cases hb1 : (r.val * u + c.val) * 256 + 1 ≤ idx.val ∧ idx.val < (r.val * u + c.val) * 256 + 1 + 128
      · rw [ite_eq_left hb1, ite_eq_left (by omega)]
      · rw [ite_eq_right hb1]
        by_cases hb0 : idx = ⟨(r.val * u + c.val) * 256, by nlinarith [r.isLt, c.isLt]⟩
        · subst hb0; rw [Function.update_self, ite_eq_left (by simp only [Fin.val_mk]; omega)]
        · rw [Function.update_of_ne hb0]
          have hne : idx.val ≠ (r.val * u + c.val) * 256 := fun h => hb0 (Fin.ext h)
          rw [ite_eq_right (by omega)]
  have hmid : ∀ (r : Fin u) (x : Fin (u * u * 256) → Crypto.Word) (n : ℕ) (hn : n ≤ u),
      Fin.foldl n (fun a (c : Fin n) =>
        fun idx =>
          if (r.val * u + c.val) * 256 ≤ idx.val ∧ idx.val < (r.val * u + c.val) * 256 + 256 then
            skewCoordsToMat2p15Spec u upper diag idx
          else a idx) x =
      fun idx =>
        if r.val * u * 256 ≤ idx.val ∧ idx.val < (r.val * u + n) * 256 then
          skewCoordsToMat2p15Spec u upper diag idx
        else x idx := by
    intro r x n; induction n with
    | zero => intro _; funext idx; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      funext idx
      have hring : (r.val * u + s) * 256 + 256 = (r.val * u + (s + 1)) * 256 := by ring
      by_cases h1 : (r.val * u + s) * 256 ≤ idx.val ∧ idx.val < (r.val * u + s) * 256 + 256
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1]
        dsimp only
        by_cases h2 : r.val * u * 256 ≤ idx.val ∧ idx.val < (r.val * u + s) * 256
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
  have houter : ∀ (n : ℕ) (hn : n ≤ u),
      Fin.foldl n (fun a (r : Fin n) =>
        fun idx =>
          if r.val * u * 256 ≤ idx.val ∧ idx.val < (r.val * u + u) * 256 then
            skewCoordsToMat2p15Spec u upper diag idx
          else a idx) out =
      fun idx => if idx.val < n * u * 256 then skewCoordsToMat2p15Spec u upper diag idx else out idx := by
    intro n; induction n with
    | zero => intro _; funext idx; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      funext idx
      have hring : (s * u + u) * 256 = (s + 1) * u * 256 := by ring
      by_cases h1 : s * u * 256 ≤ idx.val ∧ idx.val < (s * u + u) * 256
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1]
        dsimp only
        by_cases h2 : idx.val < s * u * 256
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
  simp only [hrc_step, hmid _ _ u le_rfl]
  funext idx
  have hfull := congrFun (houter u le_rfl) idx
  rw [ite_eq_left idx.isLt] at hfull
  exact hfull

end QL.MLKEMn256

end
