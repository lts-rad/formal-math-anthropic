/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectProdLayerHSP
public import QL.Algebra.Negacyclic.Product

/-!
# Algebraic Encoding Bridge: `MLKEMUnitaryRing u n k` ↔ `matVecBitVec u n k`

Connects the ring-theoretic matrix-vector product `M *ᵥ v` in
`MLKEMUnitaryRing u n k = Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2^k)) n)`
directly to the bit-packed reversible oracle semantics `matVecBitVec u n k`:

1. **`encodePoly` / `decodePoly`**: bijection `Negacyclic (ZMod (2^k)) n ≃ BitVec (n * k)`
   satisfying `encodePoly_add` (`polyAddBitVec`) and `encodePoly_mul` (`negacyclicPolyMulBitVec`).
2. **`encodeMat` / `encodeVec` / `decodeVec`**: bijection on vectors `(Fin u → Negacyclic (ZMod (2^k)) n) ≃ BitVec (u * n * k)`.
3. **`matVecBitVec_encodeMat`**: `matVecBitVec u n k (encodeMat M) (encodeVec v) = encodeVec (M *ᵥ v)`.
4. **`matVecBitVec_encodeMat_one`**: `matVecBitVec u n k (encodeMat 1) v = v` (discharges `hI`).
5. **`matVecBitVec_encodeMat_unitary_inv_l` & `_inv_r`**: for ANY `g : MLKEMUnitaryGroup u n k`,
   `matVecBitVec (encodeMat (star g.1.1)) (matVecBitVec (encodeMat g.1.1) v) = v` and vice versa
   (discharges `hinv_l` & `hinv_r` for EVERY layer generator `mlkemCayleyLayerMap`!).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL Matrix
open scoped Classical BigOperators

/-! ## 1. Polynomial Encoding `Negacyclic (ZMod (2^k)) n ≃ BitVec (n * k)` -/

private lemma getLsbD_ofFnLE_e {N : ℕ} (f : Fin N → Bool) (j : ℕ) :
    (BitVec.ofFnLE f).getLsbD j = if h : j < N then f ⟨j, h⟩ else false :=
  Crypto.getLsbD_toBV f j

/-- Pack a negacyclic polynomial `a : Negacyclic (ZMod (2^k)) n` into `BitVec (n * k)`
(coefficient `i` in bits `[i*k .. (i+1)*k)`). -/
@[expose] noncomputable def encodePoly (n k : ℕ) [NeZero n] (a : Negacyclic (ZMod (2 ^ k)) n) :
    BitVec (n * k) :=
  BitVec.ofFnLE fun idx : Fin (n * k) =>
    if _hk : 0 < k then
      let r : Fin n := ⟨idx.val / k, Nat.div_lt_of_lt_mul (mul_comm n k ▸ idx.isLt)⟩
      (BitVec.ofNat k (Negacyclic.coefficients a r).val).getLsbD (idx.val % k)
    else false

/-- Unpack `bv : BitVec (n * k)` into `Negacyclic (ZMod (2^k)) n`. -/
@[expose] noncomputable def decodePoly (n k : ℕ) [NeZero n] (bv : BitVec (n * k)) :
    Negacyclic (ZMod (2 ^ k)) n :=
  Negacyclic.ofCoefficients fun r => ((coeffSlice n k r bv).toNat : ZMod (2 ^ k))

theorem coeffSlice_encodePoly (n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (a : Negacyclic (ZMod (2 ^ k)) n) (r : Fin n) :
    coeffSlice n k r (encodePoly n k a) = BitVec.ofNat k (Negacyclic.coefficients a r).val := by
  have hk0 : 0 < k := by omega
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  unfold coeffSlice encodePoly
  rw [getLsbD_ofFnLE_e, dite_eq_left hj]
  have hlt : r.val * k + j < n * k := by
    have hr := r.isLt
    calc r.val * k + j < r.val * k + k := Nat.add_lt_add_left hj _
      _ = (r.val + 1) * k := by ring
      _ ≤ n * k := Nat.mul_le_mul_right k hr
  rw [getLsbD_ofFnLE_e, dite_eq_left hlt]
  simp only [hk0, ↓reduceDIte]
  have hdiv : (r.val * k + j) / k = r.val := by
    rw [mul_comm r.val k, Nat.mul_add_div hk0, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (r.val * k + j) % k = j := by
    rw [mul_comm r.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hfin : (⟨(r.val * k + j) / k, Nat.div_lt_of_lt_mul (mul_comm n k ▸ hlt)⟩ : Fin n) = r :=
    Fin.ext hdiv
  rw [hfin, hmod]

theorem decodePoly_encodePoly (n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (a : Negacyclic (ZMod (2 ^ k)) n) :
    decodePoly n k (encodePoly n k a) = a := by
  unfold decodePoly
  apply Negacyclic.coefficients_injective
  rw [Negacyclic.coefficients_ofCoefficients]
  funext r
  rw [coeffSlice_encodePoly n k hk a r, BitVec.toNat_ofNat]
  haveI : NeZero (2 ^ k) := ⟨by positivity⟩
  have hlt : (Negacyclic.coefficients a r).val < 2 ^ k := ZMod.val_lt _
  rw [Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]

theorem encodePoly_decodePoly (n k : ℕ) [NeZero n] (hk : 1 ≤ k) (bv : BitVec (n * k)) :
    encodePoly n k (decodePoly n k bv) = bv := by
  have hk0 : 0 < k := by omega
  haveI : NeZero (2 ^ k) := ⟨by positivity⟩
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  unfold encodePoly decodePoly
  rw [getLsbD_ofFnLE_e, dite_eq_left hp]
  simp only [hk0, ↓reduceDIte, Negacyclic.coefficients_ofCoefficients]
  let r : Fin n := ⟨p / k, Nat.div_lt_of_lt_mul (mul_comm n k ▸ hp)⟩
  have hlt : (coeffSlice n k r bv).toNat < 2 ^ k := BitVec.isLt _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold coeffSlice
  rw [getLsbD_ofFnLE_e, dite_eq_left (Nat.mod_lt p hk0)]
  congr 1
  have hdivmod := Nat.div_add_mod p k
  dsimp only [r]
  linarith

theorem encodePoly_add (n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (a b : Negacyclic (ZMod (2 ^ k)) n) :
    polyAddBitVec n k (encodePoly n k a) (encodePoly n k b) = encodePoly n k (a + b) := by
  have hk0 : 0 < k := by omega
  haveI : NeZero (2 ^ k) := ⟨by positivity⟩
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  conv_lhs => unfold polyAddBitVec
  conv_rhs => unfold encodePoly
  rw [getLsbD_ofFnLE_e, dite_eq_left hp, getLsbD_ofFnLE_e, dite_eq_left hp]
  simp only [hk0, ↓reduceDIte]
  let r : Fin n := ⟨p / k, Nat.div_lt_of_lt_mul (mul_comm n k ▸ hp)⟩
  change (coeffSlice n k r (encodePoly n k a) + coeffSlice n k r (encodePoly n k b)).getLsbD (p % k) =
    (BitVec.ofNat k (Negacyclic.coefficients (a + b) r).val).getLsbD (p % k)
  rw [coeffSlice_encodePoly n k hk a r, coeffSlice_encodePoly n k hk b r]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [map_add, Pi.add_apply, ZMod.val_add]
  have ha : (Negacyclic.coefficients a r).val < 2 ^ k := ZMod.val_lt _
  have hb : (Negacyclic.coefficients b r).val < 2 ^ k := ZMod.val_lt _
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]

private lemma readReg_eq_toNat_coeffSlice (n k : ℕ) (a b : BitVec (n * k)) (r : Fin n) :
    let v0 : BitVec (negCoeffNumWires n k) :=
      BitVec.ofFnLE fun w =>
        if w.val < n * k then a.getLsbD w.val
        else if w.val < 2 * n * k then b.getLsbD (w.val - n * k)
        else false
    readReg (negCoeffWireA n k r) v0 = (coeffSlice n k r a).toNat ∧
    readReg (negCoeffWireB n k r) v0 = (coeffSlice n k r b).toNat := by
  intro v0
  have hsum_toNat : ∀ (m : ℕ) (x : BitVec m),
      (∑ j : Fin m, if x.getLsbD j.val then 2 ^ j.val else 0) = x.toNat := by
    intro m x; induction m with
    | zero => simp [BitVec.toNat_zero_length]
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h1 : (∑ j : Fin m, if x.getLsbD j.val then 2 ^ j.val else 0) = (x.setWidth m).toNat := by
        rw [← ih (x.setWidth m)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [BitVec.getLsbD_setWidth, j.isLt]
      have hmod : (x.setWidth m).toNat = x.toNat % 2 ^ m := BitVec.toNat_setWidth _ _
      rw [h1, hmod]
      have hbit : x.getLsbD m = decide (x.toNat / 2 ^ m % 2 = 1) := by
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hlt : x.toNat < 2 ^ (m + 1) := x.isLt
      have hdiv_lt : x.toNat / 2 ^ m < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ, mul_comm] using hlt
      have hdm := Nat.div_add_mod x.toNat (2 ^ m)
      by_cases h0 : x.toNat / 2 ^ m = 0
      · have hmsb : x.getLsbD m = false := by rw [hbit, h0]; decide
        simp only [hmsb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [h0, mul_zero, zero_add] at hdm; exact hdm
      · have h1' : x.toNat / 2 ^ m = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hdiv_lt) (Nat.pos_of_ne_zero h0)
        have hmsb : x.getLsbD m = true := by rw [hbit, h1']; decide
        simp only [hmsb, ↓reduceIte]
        rw [h1', mul_one, add_comm] at hdm; exact hdm
  constructor
  · unfold readReg
    have hcongr : (∑ j : Fin k, if v0.getLsbD (negCoeffWireA n k r j).val then 2 ^ j.val else 0) =
        ∑ j : Fin k, if (coeffSlice n k r a).getLsbD j.val then 2 ^ j.val else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt : (negCoeffWireA n k r j).val < n * k := by
        unfold negCoeffWireA; dsimp only
        have hr := r.isLt; have hj := j.isLt
        calc r.val * k + j.val < r.val * k + k := Nat.add_lt_add_left hj _
          _ = (r.val + 1) * k := by ring
          _ ≤ n * k := Nat.mul_le_mul_right k hr
      have hb : v0.getLsbD (negCoeffWireA n k r j).val = a.getLsbD (r.val * k + j.val) := by
        unfold v0; rw [getLsbD_ofFnLE_e, dite_eq_left (negCoeffWireA n k r j).isLt]
        simp only [hlt, ↓reduceIte]; rfl
      have hc : (coeffSlice n k r a).getLsbD j.val = a.getLsbD (r.val * k + j.val) := by
        unfold coeffSlice; rw [getLsbD_ofFnLE_e, dite_eq_left j.isLt]
      rw [hb, hc]
    rw [hcongr, hsum_toNat]
  · unfold readReg
    have hcongr : (∑ j : Fin k, if v0.getLsbD (negCoeffWireB n k r j).val then 2 ^ j.val else 0) =
        ∑ j : Fin k, if (coeffSlice n k r b).getLsbD j.val then 2 ^ j.val else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hge : n * k ≤ (negCoeffWireB n k r j).val := by unfold negCoeffWireB; dsimp only; omega
      have hlt : (negCoeffWireB n k r j).val < 2 * n * k := by
        unfold negCoeffWireB; dsimp only
        have hr := r.isLt; have hj := j.isLt
        have h1 : r.val * k + j.val < n * k := by
          calc r.val * k + j.val < r.val * k + k := Nat.add_lt_add_left hj _
            _ = (r.val + 1) * k := by ring
            _ ≤ n * k := Nat.mul_le_mul_right k hr
        have h2 : 2 * n * k = n * k + n * k := by ring
        omega
      have hb : v0.getLsbD (negCoeffWireB n k r j).val = b.getLsbD (r.val * k + j.val) := by
        unfold v0; rw [getLsbD_ofFnLE_e, dite_eq_left (negCoeffWireB n k r j).isLt]
        have hn : ¬(negCoeffWireB n k r j).val < n * k := by omega
        simp only [hn, hlt, ↓reduceIte]
        congr 1; unfold negCoeffWireB; dsimp only; omega
      have hc : (coeffSlice n k r b).getLsbD j.val = b.getLsbD (r.val * k + j.val) := by
        unfold coeffSlice; rw [getLsbD_ofFnLE_e, dite_eq_left j.isLt]
      rw [hb, hc]
    rw [hcongr, hsum_toNat]

theorem encodePoly_mul (n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (a b : Negacyclic (ZMod (2 ^ k)) n) :
    negacyclicPolyMulBitVec n k (encodePoly n k a) (encodePoly n k b) = encodePoly n k (a * b) := by
  have hk0 : 0 < k := by omega
  haveI : NeZero (2 ^ k) := ⟨by positivity⟩
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  conv_lhs => unfold negacyclicPolyMulBitVec
  conv_rhs => unfold encodePoly
  rw [getLsbD_ofFnLE_e, dite_eq_left hp, getLsbD_ofFnLE_e, dite_eq_left hp]
  simp only [hk0, ↓reduceDIte]
  let r : Fin n := ⟨p / k, Nat.div_lt_of_lt_mul (mul_comm n k ▸ hp)⟩
  change (negacyclicCoeffBitVec n k r (encodePoly n k a) (encodePoly n k b)).getLsbD (p % k) =
    (BitVec.ofNat k (Negacyclic.coefficients (a * b) r).val).getLsbD (p % k)
  congr 1
  unfold negacyclicCoeffBitVec
  let v0 : BitVec (negCoeffNumWires n k) :=
    BitVec.ofFnLE fun w =>
      if w.val < n * k then (encodePoly n k a).getLsbD w.val
      else if w.val < 2 * n * k then (encodePoly n k b).getLsbD (w.val - n * k)
      else false
  have hread := fun i : Fin n => readReg_eq_toNat_coeffSlice n k (encodePoly n k a) (encodePoly n k b) i
  have ha_read : (fun i : Fin n => readReg (negCoeffWireA n k i) v0) =
      fun i => (Negacyclic.coefficients a i).val := by
    funext i
    rw [(hread i).1, coeffSlice_encodePoly n k hk a i, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hb_read : (fun i : Fin n => readReg (negCoeffWireB n k i) v0) =
      fun i => (Negacyclic.coefficients b i).val := by
    funext i
    rw [(hread i).2, coeffSlice_encodePoly n k hk b i, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ZMod.val_lt _)]
  change BitVec.ofNat k (negacyclicPrefixSum n k (fun i => readReg (negCoeffWireA n k i) v0)
      (fun j => readReg (negCoeffWireB n k j) v0) r n le_rfl) = _
  rw [ha_read, hb_read]
  have hsum_cast : ∀ (t : ℕ) (ht : t ≤ n),
      ((negacyclicPrefixSum n k (fun i => (Negacyclic.coefficients a i).val)
        (fun j => (Negacyclic.coefficients b j).val) r t ht : ℕ) : ZMod (2 ^ k)) =
      ∑ i : Fin t,
        let i' : Fin n := ⟨i.val, by omega⟩
        if i' ≤ r then Negacyclic.coefficients a i' * Negacyclic.coefficients b (r - i')
        else -Negacyclic.coefficients a i' * Negacyclic.coefficients b (r - i') := by
    intro t; induction t with
    | zero => intro _; simp [negacyclicPrefixSum]
    | succ t ih =>
      intro ht
      rw [negacyclicPrefixSum, Fin.sum_univ_castSucc, ZMod.natCast_mod, Nat.cast_add, ih (by omega)]
      congr 1
      unfold negacyclicTermMod
      dsimp only [Fin.val_last]
      by_cases hle : t ≤ r.val
      · have hfin_le : (⟨t, by omega⟩ : Fin n) ≤ r := hle
        rw [dite_eq_left hle, ite_eq_left hfin_le, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        congr 1; exact congrArg (Negacyclic.coefficients b) (Fin.ext (by rw [Fin.sub_val_of_le hfin_le]))
      · have hfin_nle : ¬((⟨t, by omega⟩ : Fin n) ≤ r) := hle
        rw [dite_eq_right hle, ite_eq_right hfin_nle, Nat.cast_mul, ZMod.natCast_mod,
          Nat.cast_sub (le_of_lt (ZMod.val_lt _)), ZMod.natCast_self, zero_sub,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        congr 1; exact congrArg (Negacyclic.coefficients b) (Fin.ext (by
          rw [Fin.coe_sub_iff_lt.mpr (not_le.mp hfin_nle)]
          dsimp only; omega))
  have hfull := hsum_cast n le_rfl
  simp only [Fin.eta] at hfull
  have hcm : (∑ x : Fin n,
      if x ≤ r then Negacyclic.coefficients a x * Negacyclic.coefficients b (r - x)
      else -Negacyclic.coefficients a x * Negacyclic.coefficients b (r - x)) =
      Negacyclic.coefficients (a * b) r := by
    rw [Negacyclic.coefficients_mul a b r]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [hcm] at hfull
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hval := congrArg ZMod.val hfull
  rw [ZMod.val_natCast] at hval
  exact hval

/-! ## 2. Matrix & Vector Encoding `MLKEMUnitaryRing u n k` ↔ `matVecBitVec u n k` -/

/-- Pack `M : MLKEMUnitaryRing u n k` into `BitVec (u * u * n * k)`. -/
@[expose] noncomputable def encodeMat (u n k : ℕ) [NeZero n] (M : MLKEMUnitaryRing u n k) :
    BitVec (u * u * n * k) :=
  BitVec.ofFnLE fun idx : Fin (u * u * n * k) =>
    if _h : 0 < n * k then
      let flat := idx.val / (n * k)
      have hflat : flat < u * u := Nat.div_lt_of_lt_mul (by
        have hmul : u * u * n * k = (n * k) * (u * u) := by ring
        rw [← hmul]; exact idx.isLt)
      have hu : 0 < u := by
        by_contra h0; push_neg at h0; have hu0 : u = 0 := by omega
        subst hu0; simp at hflat
      let i : Fin u := ⟨flat / u, Nat.div_lt_of_lt_mul hflat⟩
      let j : Fin u := ⟨flat % u, Nat.mod_lt flat hu⟩
      (encodePoly n k (M i j)).getLsbD (idx.val % (n * k))
    else false

/-- Pack `v : Fin u → Negacyclic (ZMod (2^k)) n` into `BitVec (u * n * k)`. -/
@[expose] noncomputable def encodeVec (u n k : ℕ) [NeZero n]
    (v : Fin u → Negacyclic (ZMod (2 ^ k)) n) : BitVec (u * n * k) :=
  BitVec.ofFnLE fun idx : Fin (u * n * k) =>
    if _h : 0 < n * k then
      let i : Fin u := ⟨idx.val / (n * k), Nat.div_lt_of_lt_mul (by
        have hmul : u * n * k = (n * k) * u := by ring
        rw [← hmul]; exact idx.isLt)⟩
      (encodePoly n k (v i)).getLsbD (idx.val % (n * k))
    else false

/-- Unpack `bv : BitVec (u * n * k)` into `Fin u → Negacyclic (ZMod (2^k)) n`. -/
@[expose] noncomputable def decodeVec (u n k : ℕ) [NeZero n] (bv : BitVec (u * n * k)) :
    Fin u → Negacyclic (ZMod (2 ^ k)) n :=
  fun i => decodePoly n k (vecSlice u n k i bv)

theorem matSlice_encodeMat (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (M : MLKEMUnitaryRing u n k) (i j : Fin u) :
    matSlice u n k i j (encodeMat u n k M) = encodePoly n k (M i j) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnk : 0 < n * k := Nat.mul_pos hn0 (by omega)
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  unfold matSlice matVecMBase encodeMat
  rw [getLsbD_ofFnLE_e, dite_eq_left hp]
  have hlt : (i.val * u + j.val) * (n * k) + p < u * u * n * k := by
    have hi := i.isLt; have hj := j.isLt
    have h1 : i.val * u + j.val + 1 ≤ u * u := by nlinarith
    calc (i.val * u + j.val) * (n * k) + p < (i.val * u + j.val) * (n * k) + n * k := Nat.add_lt_add_left hp _
      _ = (i.val * u + j.val + 1) * (n * k) := by ring
      _ ≤ (u * u) * (n * k) := Nat.mul_le_mul_right _ h1
      _ = u * u * n * k := by ring
  rw [getLsbD_ofFnLE_e, dite_eq_left hlt]
  simp only [hnk, ↓reduceDIte]
  have hdiv : ((i.val * u + j.val) * (n * k) + p) / (n * k) = i.val * u + j.val := by
    rw [mul_comm (i.val * u + j.val) (n * k), Nat.mul_add_div hnk, Nat.div_eq_of_lt hp, Nat.add_zero]
  have hmod : ((i.val * u + j.val) * (n * k) + p) % (n * k) = p := by
    rw [mul_comm (i.val * u + j.val) (n * k), Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i)
  have hi' : (i.val * u + j.val) / u = i.val := by
    rw [mul_comm i.val u, Nat.mul_add_div hu, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hj' : (i.val * u + j.val) % u = j.val := by
    rw [mul_comm i.val u, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [hdiv, hi', hj', hmod]

theorem vecSlice_encodeVec (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (v : Fin u → Negacyclic (ZMod (2 ^ k)) n) (i : Fin u) :
    vecSlice u n k i (encodeVec u n k v) = encodePoly n k (v i) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnk : 0 < n * k := Nat.mul_pos hn0 (by omega)
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  unfold vecSlice encodeVec
  rw [getLsbD_ofFnLE_e, dite_eq_left hp]
  have hlt : i.val * (n * k) + p < u * n * k := by
    have hi := i.isLt
    calc i.val * (n * k) + p < i.val * (n * k) + n * k := Nat.add_lt_add_left hp _
      _ = (i.val + 1) * (n * k) := by ring
      _ ≤ u * (n * k) := Nat.mul_le_mul_right _ hi
      _ = u * n * k := by ring
  rw [getLsbD_ofFnLE_e, dite_eq_left hlt]
  simp only [hnk, ↓reduceDIte]
  have hdiv : (i.val * (n * k) + p) / (n * k) = i.val := by
    rw [mul_comm i.val (n * k), Nat.mul_add_div hnk, Nat.div_eq_of_lt hp, Nat.add_zero]
  have hmod : (i.val * (n * k) + p) % (n * k) = p := by
    rw [mul_comm i.val (n * k), Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  simp only [hdiv, hmod]

theorem encodeVec_decodeVec (u n k : ℕ) [NeZero n] (hk : 1 ≤ k) (bv : BitVec (u * n * k)) :
    encodeVec u n k (decodeVec u n k bv) = bv := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnk : 0 < n * k := Nat.mul_pos hn0 (by omega)
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  unfold encodeVec decodeVec
  rw [getLsbD_ofFnLE_e, dite_eq_left hp]
  simp only [hnk, ↓reduceDIte]
  rw [encodePoly_decodePoly n k hk]
  unfold vecSlice
  rw [getLsbD_ofFnLE_e, dite_eq_left (Nat.mod_lt p hnk)]
  congr 1
  have hdm := Nat.div_add_mod p (n * k)
  linarith

/-- **Exact Algebraic Homomorphism of `matVecBitVec`**:
`matVecBitVec u n k (encodeMat M) (encodeVec v) = encodeVec (M *ᵥ v)`! -/
theorem matVecBitVec_encodeMat (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (M : MLKEMUnitaryRing u n k) (v : Fin u → Negacyclic (ZMod (2 ^ k)) n) :
    matVecBitVec u n k (encodeMat u n k M) (encodeVec u n k v) = encodeVec u n k (M *ᵥ v) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnk : 0 < n * k := Nat.mul_pos hn0 (by omega)
  have hrow : ∀ (i : Fin u) (t : ℕ) (ht : t ≤ u),
      matVecRowPrefixBitVec u n k (encodeMat u n k M) (encodeVec u n k v) i t ht =
        encodePoly n k (∑ j : Fin t, M i ⟨j.val, by omega⟩ * v ⟨j.val, by omega⟩) := by
    intro i t; induction t with
    | zero =>
      intro _
      simp only [matVecRowPrefixBitVec, Finset.univ_eq_empty, Finset.sum_empty]
      apply BitVec.eq_of_getLsbD_eq; intro p hp
      unfold encodePoly; rw [getLsbD_ofFnLE_e, dite_eq_left hp]
      have hk0 : 0 < k := by omega
      simp [hk0, BitVec.getLsbD_zero]
    | succ t ih =>
      intro ht
      rw [matVecRowPrefixBitVec, ih (by omega),
        matSlice_encodeMat u n k hk M i ⟨t, ht⟩,
        vecSlice_encodeVec u n k hk v ⟨t, ht⟩,
        encodePoly_mul n k hk, encodePoly_add n k hk, Fin.sum_univ_castSucc]
      rfl
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  conv_lhs => unfold matVecBitVec
  conv_rhs => unfold encodeVec
  rw [getLsbD_ofFnLE_e, dite_eq_left hp, getLsbD_ofFnLE_e, dite_eq_left hp]
  simp only [hnk, ↓reduceDIte]
  let i : Fin u := ⟨p / (n * k), Nat.div_lt_of_lt_mul (by
    have hmul : u * n * k = (n * k) * u := by ring
    rw [← hmul]; exact hp)⟩
  rw [hrow i u le_rfl]
  rfl

/-- **Discharges `hI` in `val_mlkemProdLayerEpisode_ge`**:
`matVecBitVec u n k (encodeMat 1) v = v` for ALL `v : BitVec (u * n * k)`! -/
theorem matVecBitVec_encodeMat_one (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (v : BitVec (u * n * k)) :
    matVecBitVec u n k (encodeMat u n k 1) v = v := by
  have hv := encodeVec_decodeVec u n k hk v
  conv_lhs => rw [← hv]
  rw [matVecBitVec_encodeMat u n k hk 1 (decodeVec u n k v), Matrix.one_mulVec, hv]

/-- **Discharges `hinv_l` in `val_mlkemProdLayerEpisode_ge`**:
for EVERY `g : MLKEMUnitaryGroup u n k`, `g^* · (g · v) = v` in `matVecBitVec`! -/
theorem matVecBitVec_encodeMat_unitary_inv_l (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (g : MLKEMUnitaryGroup u n k) (v : BitVec (u * n * k)) :
    matVecBitVec u n k (encodeMat u n k (star g.1.1))
      (matVecBitVec u n k (encodeMat u n k g.1.1) v) = v := by
  have hv := encodeVec_decodeVec u n k hk v
  conv_lhs => rw [← hv]
  rw [matVecBitVec_encodeMat u n k hk g.1.1 (decodeVec u n k v),
    matVecBitVec_encodeMat u n k hk (star g.1.1),
    Matrix.mulVec_mulVec]
  have hunit : star g.1.1 * g.1.1 = 1 := g.1.2.1
  rw [hunit, Matrix.one_mulVec, hv]

/-- **Discharges `hinv_r` in `val_mlkemProdLayerEpisode_ge`**:
for EVERY `g : MLKEMUnitaryGroup u n k`, `g · (g^* · v) = v` in `matVecBitVec`! -/
theorem matVecBitVec_encodeMat_unitary_inv_r (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (g : MLKEMUnitaryGroup u n k) (v : BitVec (u * n * k)) :
    matVecBitVec u n k (encodeMat u n k g.1.1)
      (matVecBitVec u n k (encodeMat u n k (star g.1.1)) v) = v := by
  have hv := encodeVec_decodeVec u n k hk v
  conv_lhs => rw [← hv]
  rw [matVecBitVec_encodeMat u n k hk (star g.1.1) (decodeVec u n k v),
    matVecBitVec_encodeMat u n k hk g.1.1,
    Matrix.mulVec_mulVec]
  have hunit : g.1.1 * star g.1.1 = 1 := g.1.2.2
  rw [hunit, Matrix.one_mulVec, hv]

end QL.MLKEMn256

end
