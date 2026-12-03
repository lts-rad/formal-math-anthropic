/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.MLKEMUnitaryLayers
public import QL.P01.Stab.Conversion.Normal
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Complete `QL.Stab.IsLayer` (with Surjectivity `onto`) and `QL.Stab.normalOp` on `MLKEMUnitaryGroup`

Completes the full `QL.Stab.IsLayer` proof (all 6 fields: `normal`, `normal'`, `le`, `mem`,
`hom`, and **`onto`**) on the concrete ML-KEM unitary congruence group
`MLKEMUnitaryGroup u (2 * m) κ` (`M_u(Negacyclic (ZMod (2^κ)) (2*m))`), and directly invokes
`P01`'s `QL.Stab.within_normalOp` conversion theorem on every middle layer `1 ≤ j ≤ κ - 3`
with `μ = u^2 * m` (`3200 / 6272 / 10368` at `n = 256`) and `d = 1` (`w = μ + 1`):

1. **`zmod_two_pow_mul_eq_zero_even`**: If `e < κ` and `(2 : ZMod (2^κ)) ^ e * x = 0`, then
   `2 ∣ x.val`.
2. **`mlkemCayleyLayerMap_onto`**: Proves surjectivity of `mlkemCayleyLayerMap u m κ j hj`
   onto `unitarySeries j / unitarySeries (j + 1)` for every `1 ≤ j` with `j + 2 < κ`.
3. **`mlkemUnitaryMidLayer_isLayer`**: Assembles the complete `QL.Stab.IsLayer` on
   `F2.V (u * u * m)` (exact dimension `3200 / 6272 / 10368` for `ML-KEM-512 / 768 / 1024`).
4. **`mlkemUnitaryMidLayer_normalOp_converts`**: Directly applies `QL.Stab.IsLayer.within_normalOp`
   to `mlkemUnitaryMidLayer_isLayer`, certifying that `P01`'s exact unitary conversion circuit
   `QL.Stab.normalOp` converts `w = u^2 * m + 1` copies hiding `K` into a state hiding
   `K ⊔ unitarySeries j`.
-/

@[expose] public section

namespace QL.MLKEMn256

open Matrix QL.Stab QL.Sieve QL.Ket

/-! ## 1. Parity Extraction Lemma in `ZMod (2 ^ κ)` -/

/-- If `e < κ` and `(2 : ZMod (2 ^ κ)) ^ e * x = 0`, then `x.val` is even (`2 ∣ x.val`). -/
theorem zmod_two_pow_mul_eq_zero_even {κ e : ℕ} (he : e < κ) {x : ZMod (2 ^ κ)}
    (hx : (2 : ZMod (2 ^ κ)) ^ e * x = 0) : 2 ∣ x.val := by
  have hdvd : (2 ^ κ : ℕ) ∣ 2 ^ e * x.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    exact hx
  have hsplit : 2 ^ κ = 2 ^ e * 2 ^ (κ - e) := by
    rw [← pow_add, Nat.add_sub_cancel' he.le]
  have hdvd2 : 2 ^ e * 2 ^ (κ - e) ∣ 2 ^ e * x.val := hsplit ▸ hdvd
  have hpos : 0 < 2 ^ e := Nat.pos_of_ne_zero (by positivity)
  have hdvd' : 2 ^ (κ - e) ∣ x.val := (Nat.mul_dvd_mul_iff_left hpos).1 hdvd2
  exact dvd_trans (dvd_pow_self 2 (by omega)) hdvd'

/-- Projection `ZMod (2 ^ κ) →+* ZMod 2` for `1 ≤ κ`. -/
def modTwoHom {κ : ℕ} (hκ : 1 ≤ κ) : ZMod (2 ^ κ) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)

/-- `x - liftBit κ (modTwoHom hκ x)` is always divisible by `2` in `ZMod (2 ^ κ)`. -/
theorem exists_two_mul_sub_liftBit {κ : ℕ} (hκ : 1 ≤ κ) (x : ZMod (2 ^ κ)) :
    ∃ q : ZMod (2 ^ κ), x - liftBit κ (modTwoHom hκ x) = 2 * q := by
  have hval : (modTwoHom hκ x).val = x.val % 2 := by
    change (ZMod.cast x : ZMod 2).val = x.val % 2
    rw [ZMod.cast_eq_val, ZMod.val_natCast]
  refine ⟨((x.val / 2 : ℕ) : ZMod (2 ^ κ)), ?_⟩
  have hdiv : (x.val : ZMod (2 ^ κ)) =
      2 * ((x.val / 2 : ℕ) : ZMod (2 ^ κ)) + ((x.val % 2 : ℕ) : ZMod (2 ^ κ)) := by
    rw [← Nat.cast_ofNat (R := ZMod (2 ^ κ)), ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  unfold liftBit
  rw [hval]
  conv_lhs => arg 1; rw [← ZMod.natCast_zmod_val x, hdiv]
  ring

/-- If `2 ∣ x.val` in `ZMod (2 ^ κ)`, then `x` is divisible by `2` in `ZMod (2 ^ κ)`. -/
theorem exists_two_mul_of_dvd_val {κ : ℕ} {x : ZMod (2 ^ κ)} (h : 2 ∣ x.val) :
    ∃ q : ZMod (2 ^ κ), x = 2 * q := by
  obtain ⟨k, hk⟩ := h
  refine ⟨(k : ZMod (2 ^ κ)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul, Nat.cast_ofNat]

/-! ## 2. Surjectivity (`onto`) of `mlkemCayleyLayerMap` for `1 ≤ j` with `j + 2 < κ` -/

/-- **Surjectivity of the Cayley Layer Map**:
For `1 ≤ j` and `j + 2 < κ`, every `a ∈ unitarySeries j` agrees modulo `unitarySeries (j + 1)`
with `mlkemCayleyLayerMap u m κ j hj c` for an explicit `c : SkewCoords u m`. -/
theorem mlkemCayleyLayerMap_onto (u m κ j : ℕ) [NeZero (2 * m)] (hj : 1 ≤ j) (hjk : j + 2 < κ)
    (a : MLKEMUnitaryGroup u (2 * m) κ)
    (ha : a ∈ unitarySeries (MLKEMUnitaryRing u (2 * m) κ) j) :
    ∃ c : SkewCoords u m,
      (mlkemCayleyLayerMap u m κ j hj c)⁻¹ * a ∈
        unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (j + 1) := by
  have hκ1 : 1 ≤ κ := by omega
  have h2z := two_pow_mlkemUnitaryRing_eq_zero u (2 * m) κ
  have h2comm : ∀ Z : MLKEMUnitaryRing u (2 * m) κ,
      Commute (2 : MLKEMUnitaryRing u (2 * m) κ) Z :=
    fun Z => Commute.ofNat_left 2 Z
  -- Unpack `a = 1 + 2^(j + 1) * Y`
  obtain ⟨Y, hY⟩ := ha
  have ha_eq : (a.1 : MLKEMUnitaryRing u (2 * m) κ) =
      1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1) * Y :=
    eq_add_of_sub_eq' hY
  -- From `a^* * a = 1`, derive `2^(j + 1) * (star Y + Y) + 2^(2 * (j + 1)) * (star Y * Y) = 0`
  have hunit : star (a.1 : MLKEMUnitaryRing u (2 * m) κ) * (a.1 : MLKEMUnitaryRing u (2 * m) κ) = 1 :=
    a.1.2.1
  have hstar2 : ∀ r : ℕ, star ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ r) =
      (2 : MLKEMUnitaryRing u (2 * m) κ) ^ r := fun r => by
    rw [star_pow, show (2 : MLKEMUnitaryRing u (2 * m) κ) = 1 + 1 by norm_num, star_add, star_one]
  have hlin : (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1) * (star Y + Y) +
      (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (2 * (j + 1)) * (star Y * Y) = 0 := by
    have h1 := hunit
    rw [ha_eq, star_add, star_one, star_mul, hstar2] at h1
    have hcomm_sY : star Y * (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1) =
        (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1) * star Y :=
      ((h2comm (star Y)).pow_left (j + 1)).symm
    rw [hcomm_sY] at h1
    have hquad : (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1) * star Y *
        ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1) * Y) =
        (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (2 * (j + 1)) * (star Y * Y) := by
      rw [mul_assoc, ← mul_assoc (star Y), ← ((h2comm (star Y)).pow_left (j + 1)).eq,
        ← mul_assoc ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1)),
        ← mul_assoc ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1)), ← pow_add,
        show j + 1 + (j + 1) = 2 * (j + 1) by omega]
      simp only [mul_assoc]
    simp only [add_mul, mul_add, one_mul, mul_one, hquad] at h1
    have hsub := congr_arg (fun z => z - 1) h1
    simp only [sub_self] at hsub
    rw [mul_add]
    rw [← hsub]; abel
  -- Helper: multiplying by `2^r` in `MLKEMUnitaryRing` multiplies each scalar coefficient by `2^r`
  have hcoeff_pow : ∀ (r : ℕ) (M : MLKEMUnitaryRing u (2 * m) κ) (p q : Fin u) (k : Fin (2 * m)),
      Negacyclic.coefficients (((2 : MLKEMUnitaryRing u (2 * m) κ) ^ r * M) p q) k =
        (2 : ZMod (2 ^ κ)) ^ r * Negacyclic.coefficients (M p q) k := by
    intro r M p q k
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_assoc, two_mul ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ r * M),
        Matrix.add_apply, map_add, Pi.add_apply, ih, pow_succ', mul_assoc]
      exact (two_mul ((2 : ZMod (2 ^ κ)) ^ r * Negacyclic.coefficients (M p q) k)).symm
  -- Extract parity: `(star Y + Y)_{pq, k}` is even for all `p, q, k`
  have hsym_even : ∀ (p q : Fin u) (k : Fin (2 * m)),
      2 ∣ (Negacyclic.coefficients ((star Y + Y) p q) k).val := by
    intro p q k
    have h0 := congr_arg (fun M => Negacyclic.coefficients (M p q) k) hlin
    simp only [Matrix.add_apply, Matrix.zero_apply, map_add, map_zero, Pi.add_apply, Pi.zero_apply,
      hcoeff_pow] at h0
    have h2split : (2 : ZMod (2 ^ κ)) ^ (2 * (j + 1)) =
        (2 : ZMod (2 ^ κ)) ^ (j + 1) * ((2 : ZMod (2 ^ κ)) ^ (j + 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [h2split, mul_assoc, ← mul_add] at h0
    have heven := zmod_two_pow_mul_eq_zero_even (by omega : j + 1 < κ) h0
    have h2nd : 2 ∣ ((2 : ZMod (2 ^ κ)) ^ (j + 1) * Negacyclic.coefficients ((star Y * Y) p q) k).val := by
      rw [show (2 : ZMod (2 ^ κ)) ^ (j + 1) = 2 * (2 : ZMod (2 ^ κ)) ^ j by rw [pow_succ'],
        mul_assoc]
      have hmul2 : ∀ z : ZMod (2 ^ κ), 2 ∣ (2 * z).val := fun z => by
        rw [← ZMod.natCast_zmod_val z, ← Nat.cast_ofNat (R := ZMod (2 ^ κ)), ← Nat.cast_mul,
          ZMod.val_natCast]
        exact (Nat.dvd_mod_iff (dvd_pow_self 2 (by omega : κ ≠ 0))).2 (dvd_mul_right 2 z.val)
      exact hmul2 _
    -- From `2 ∣ (a + b).val` and `2 ∣ b.val`, deduce `2 ∣ a.val`
    have hmod_add : (Negacyclic.coefficients (star Y p q) k + Negacyclic.coefficients (Y p q) k +
        (2 : ZMod (2 ^ κ)) ^ (j + 1) * Negacyclic.coefficients ((star Y * Y) p q) k).val % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.1 heven
    rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega : κ ≠ 0))] at hmod_add
    have hb0 : ((2 : ZMod (2 ^ κ)) ^ (j + 1) * Negacyclic.coefficients ((star Y * Y) p q) k).val % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.1 h2nd
    rw [Matrix.add_apply, map_add, Pi.add_apply]
    exact Nat.dvd_iff_mod_eq_zero.2 (by omega)
  -- Extract diagonal constant-term parity: `(Y p p)_0` is even for all `p`
  have hdiag0_even : ∀ p : Fin u, 2 ∣ (Negacyclic.coefficients (Y p p) 0).val := by
    intro p
    have h0 := congr_arg (fun M => Negacyclic.coefficients (M p p) 0) hlin
    simp only [Matrix.add_apply, Matrix.zero_apply, map_add, map_zero, Pi.add_apply, Pi.zero_apply,
      hcoeff_pow] at h0
    have hsy0 : Negacyclic.coefficients (star Y p p) 0 + Negacyclic.coefficients (Y p p) 0 =
        2 * Negacyclic.coefficients (Y p p) 0 := by
      change Negacyclic.coefficients (Negacyclic.conjugate (Y p p)) 0 +
        Negacyclic.coefficients (Y p p) 0 = _
      rw [Negacyclic.coefficients_conjugate]; simp [two_mul]
    rw [hsy0, ← mul_assoc, ← pow_succ] at h0
    have h2split : (2 : ZMod (2 ^ κ)) ^ (2 * (j + 1)) =
        (2 : ZMod (2 ^ κ)) ^ (j + 2) * (2 : ZMod (2 ^ κ)) ^ j := by
      rw [← pow_add]; congr 1; omega
    rw [h2split, mul_assoc, ← mul_add] at h0
    have heven := zmod_two_pow_mul_eq_zero_even hjk h0
    have h2nd : 2 ∣ ((2 : ZMod (2 ^ κ)) ^ j * Negacyclic.coefficients ((star Y * Y) p p) 0).val := by
      rw [show (2 : ZMod (2 ^ κ)) ^ j = 2 * (2 : ZMod (2 ^ κ)) ^ (j - 1) by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ'], mul_assoc]
      have hmul2 : ∀ z : ZMod (2 ^ κ), 2 ∣ (2 * z).val := fun z => by
        rw [← ZMod.natCast_zmod_val z, ← Nat.cast_ofNat (R := ZMod (2 ^ κ)), ← Nat.cast_mul,
          ZMod.val_natCast]
        exact (Nat.dvd_mod_iff (dvd_pow_self 2 (by omega : κ ≠ 0))).2 (dvd_mul_right 2 z.val)
      exact hmul2 _
    have hmod_add : (Negacyclic.coefficients (Y p p) 0 +
        (2 : ZMod (2 ^ κ)) ^ j * Negacyclic.coefficients ((star Y * Y) p p) 0).val % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.1 heven
    rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega : κ ≠ 0))] at hmod_add
    have hb0 : ((2 : ZMod (2 ^ κ)) ^ j * Negacyclic.coefficients ((star Y * Y) p p) 0).val % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.1 h2nd
    exact Nat.dvd_iff_mod_eq_zero.2 (by omega)
  -- Construct `c : SkewCoords u m` directly from `Y mod 2`
  let c : SkewCoords u m :=
    (fun p k => modTwoHom hκ1 (Negacyclic.coefficients (Y p.1.1 p.1.2) k),
     fun i r => modTwoHom hκ1 (Negacyclic.coefficients (Y i i) ⟨r.1 + 1, by omega⟩))
  refine ⟨c, ?_⟩
  -- Show `Y - skewHermMatrix c = 2 * W`
  have hY_sub : ∃ W : MLKEMUnitaryRing u (2 * m) κ,
      Y - skewHermMatrix (κ := κ) c = 2 * W := by
    have hcoeff_div : ∀ p q k, ∃ r : ZMod (2 ^ κ),
        Negacyclic.coefficients ((Y - skewHermMatrix (κ := κ) c) p q) k = 2 * r := by
      intro p q k
      rw [Matrix.sub_apply, map_sub, Pi.sub_apply]
      simp only [skewHermMatrix, of_apply]
      by_cases hlt : p < q
      · simp only [hlt, ↓reduceDIte, Negacyclic.coefficients_ofCoefficients]
        exact exists_two_mul_sub_liftBit hκ1 (Negacyclic.coefficients (Y p q) k)
      · by_cases hgt : q < p
        · simp only [hlt, ↓reduceDIte, hgt, map_neg, Pi.neg_apply]
          -- `(star Y + Y)_{pq, k} = 2 * s` and `star(lift) - star Y = 2 * t`
          obtain ⟨s, hs⟩ := exists_two_mul_of_dvd_val (hsym_even p q k)
          rw [Matrix.add_apply, map_add, Pi.add_apply] at hs
          change ∃ r, Negacyclic.coefficients (Y p q) k -
            -(Negacyclic.coefficients (Negacyclic.conjugate _) k) = 2 * r
          change Negacyclic.coefficients (Negacyclic.conjugate (Y q p)) k +
            Negacyclic.coefficients (Y p q) k = 2 * s at hs
          rw [Negacyclic.coefficients_conjugate] at hs ⊢
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte, Negacyclic.coefficients_ofCoefficients] at hs ⊢
            obtain ⟨t, ht⟩ := exists_two_mul_sub_liftBit hκ1 (Negacyclic.coefficients (Y q p) 0)
            exact ⟨s - t, by linear_combination hs - ht⟩
          · simp only [hk0, ↓reduceIte, Negacyclic.coefficients_ofCoefficients] at hs ⊢
            obtain ⟨t, ht⟩ := exists_two_mul_sub_liftBit hκ1 (Negacyclic.coefficients (Y q p) (-k))
            exact ⟨s + t, by linear_combination hs + ht⟩
        · have hpq : p = q := le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
          subst hpq
          simp only [lt_irrefl, ↓reduceDIte, skewDiagPoly, Negacyclic.coefficients_ofCoefficients]
          by_cases hk0 : k.1 = 0
          · have hk_eq : k = 0 := Fin.ext hk0
            subst hk_eq
            simp only [hk0, ↓reduceDIte, sub_zero]
            exact exists_two_mul_of_dvd_val (hdiag0_even p)
          · by_cases hle : k.1 ≤ m
            · simp only [hk0, ↓reduceDIte, hle]
              have hfin : (⟨k.1 - 1 + 1, by omega⟩ : Fin (2 * m)) = k := Fin.ext (by dsimp; omega)
              change ∃ r, Negacyclic.coefficients (Y p p) k -
                liftBit κ (modTwoHom hκ1 (Negacyclic.coefficients (Y p p) ⟨k.1 - 1 + 1, _⟩)) = 2 * r
              rw [hfin]
              exact exists_two_mul_sub_liftBit hκ1 (Negacyclic.coefficients (Y p p) k)
            · simp only [hk0, ↓reduceDIte, hle]
              obtain ⟨s, hs⟩ := exists_two_mul_of_dvd_val (hsym_even p p k)
              rw [Matrix.add_apply, map_add, Pi.add_apply] at hs
              change Negacyclic.coefficients (Negacyclic.conjugate (Y p p)) k +
                Negacyclic.coefficients (Y p p) k = 2 * s at hs
              have hkne : k ≠ 0 := fun h => hk0 (congr_arg Fin.val h)
              rw [Negacyclic.coefficients_conjugate, ite_eq_right hkne] at hs
              have hneg_fin : (-k : Fin (2 * m)) = ⟨2 * m - k.1 - 1 + 1, by omega⟩ := by
                apply Fin.ext
                have := Fin.val_neg' k
                rw [Nat.mod_eq_of_lt (by omega)] at this
                dsimp; omega
              change ∃ r, Negacyclic.coefficients (Y p p) k -
                liftBit κ (modTwoHom hκ1 (Negacyclic.coefficients (Y p p) ⟨2 * m - k.1 - 1 + 1, _⟩)) = 2 * r
              rw [← hneg_fin]
              obtain ⟨t, ht⟩ := exists_two_mul_sub_liftBit hκ1 (Negacyclic.coefficients (Y p p) (-k))
              exact ⟨s + t, by linear_combination hs + ht⟩
    choose Q hQ using hcoeff_div
    let Wmat : MLKEMUnitaryRing u (2 * m) κ := Matrix.of fun p q => Negacyclic.ofCoefficients (Q p q)
    refine ⟨Wmat, ?_⟩
    ext p q k
    rw [hQ p q k, two_mul (Q p q k), two_mul Wmat, Matrix.add_apply, map_add, Pi.add_apply]
    simp [Wmat]
  obtain ⟨W, hW⟩ := hY_sub
  -- Now compare `mlkemCayleyLayerMap c = 1 + 2^(j+1) * skewHermMatrix c + 2^(j+2) * R` with `a = 1 + 2^(j+1) * Y`
  let uc := cayleyUnitary h2z hj (skewHermMatrix_skew (κ := κ) c)
  have hinv_uc : (1 - (2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * skewHermMatrix (κ := κ) c) *
      geomInv κ ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * skewHermMatrix (κ := κ) c) = 1 := by
    unfold geomInv
    rw [Finset.mul_sum]
    have hs : ∀ i ∈ Finset.range κ,
        (1 - (2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * skewHermMatrix (κ := κ) c) *
          ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * skewHermMatrix (κ := κ) c) ^ i =
        ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * skewHermMatrix (κ := κ) c) ^ i -
          ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * skewHermMatrix (κ := κ) c) ^ (i + 1) := by
      intro i _; rw [sub_mul, one_mul, pow_succ']
    rw [Finset.sum_congr rfl hs, Finset.sum_range_sub']
    have hzero : ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * skewHermMatrix (κ := κ) c) ^ κ = 0 := by
      have hc := (h2comm (skewHermMatrix (κ := κ) c)).pow_left j
      rw [hc.mul_pow, ← pow_mul, show j * κ = κ + (j * κ - κ) by
        have := Nat.le_mul_of_pos_left κ hj; omega, pow_add, h2z, zero_mul, zero_mul]
    simp [hzero]
  have huc_exp : ∃ R : MLKEMUnitaryRing u (2 * m) κ,
      (uc : MLKEMUnitaryRing u (2 * m) κ) =
        1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1) * skewHermMatrix (κ := κ) c +
          (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 2) * R := by
    have hsub : cayleyRaw κ j (skewHermMatrix (κ := κ) c) - 1 =
        (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1) *
          (skewHermMatrix (κ := κ) c * geomInv κ ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * skewHermMatrix (κ := κ) c)) := by
      unfold cayleyRaw
      have hadd : (1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * skewHermMatrix (κ := κ) c) =
          (1 - (2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * skewHermMatrix (κ := κ) c) +
            (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1) * skewHermMatrix (κ := κ) c := by
        rw [pow_succ', mul_assoc, two_mul ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * skewHermMatrix (κ := κ) c)]; abel
      rw [hadd, add_mul, hinv_uc, add_sub_cancel_left, mul_assoc]
    have hgi : geomInv κ ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * skewHermMatrix (κ := κ) c) =
        1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ j *
          (skewHermMatrix (κ := κ) c * geomInv κ ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * skewHermMatrix (κ := κ) c)) := by
      rw [sub_mul, one_mul, sub_eq_iff_eq_add] at hinv_uc
      rw [← mul_assoc]; exact hinv_uc
    refine ⟨(2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j - 1) *
      (skewHermMatrix (κ := κ) c * (skewHermMatrix (κ := κ) c *
        geomInv κ ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * skewHermMatrix (κ := κ) c))), ?_⟩
    have hc := eq_add_of_sub_eq' hsub
    change cayleyRaw κ j (skewHermMatrix (κ := κ) c) = _
    conv_lhs => rw [hc, hgi]
    rw [mul_add, mul_one, mul_add, ← add_assoc]
    congr 1
    have h2c := (h2comm (skewHermMatrix (κ := κ) c)).pow_left j
    have h2p : (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1) * (2 : MLKEMUnitaryRing u (2 * m) κ) ^ j =
        (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 2) * (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [← mul_assoc (skewHermMatrix (κ := κ) c), ← h2c,
      ← mul_assoc ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1)),
      ← mul_assoc ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1)), h2p]
    simp only [mul_assoc]
  obtain ⟨R, hR⟩ := huc_exp
  have hdiff : (a.1 : MLKEMUnitaryRing u (2 * m) κ) - (uc : MLKEMUnitaryRing u (2 * m) κ) =
      (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 2) * (W - R) := by
    have hY_eq : Y = skewHermMatrix (κ := κ) c + 2 * W := eq_add_of_sub_eq' hW
    rw [ha_eq, hR, hY_eq, mul_add ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1))
      (skewHermMatrix (κ := κ) c) (2 * W), ← mul_assoc _ 2 W, ← pow_succ, mul_sub]
    abel
  refine ⟨((uc⁻¹ : unitary _) : MLKEMUnitaryRing u (2 * m) κ) * (W - R), ?_⟩
  have hinv_l : ((uc⁻¹ : unitary _) : MLKEMUnitaryRing u (2 * m) κ) * (uc : MLKEMUnitaryRing u (2 * m) κ) = 1 :=
    congr_arg Subtype.val (inv_mul_cancel uc)
  change ((uc⁻¹ : unitary _) : MLKEMUnitaryRing u (2 * m) κ) * (a.1 : MLKEMUnitaryRing u (2 * m) κ) - 1 = _
  rw [← hinv_l, ← mul_sub, hdiff]
  have h2c := (h2comm ((uc⁻¹ : unitary _) : MLKEMUnitaryRing u (2 * m) κ)).pow_left (j + 2)
  rw [← mul_assoc, ← h2c, mul_assoc]

/-! ## 3. Complete `QL.Stab.IsLayer` and Direct `QL.Stab.within_normalOp` Invocation -/

/-- `𝔽₂`-linear equivalence `F2.V (u * u * m) ≃ₗ[ZMod 2] SkewCoords u m` (noncomputable, via
`finrank_skewCoords`). -/
noncomputable def skewCoordsLinearEquiv (u m : ℕ) :
    F2.V (u * u * m) ≃ₗ[ZMod 2] SkewCoords u m :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_skewCoords, Module.finrank_pi_fintype]
    simp [Module.finrank_self])

/-- The `F2.V (u * u * m)`-indexed Cayley layer generator map on `MLKEMUnitaryGroup u (2 * m) κ`. -/
noncomputable def mlkemUnitaryMidLayerMap (u m κ j : ℕ) [NeZero (2 * m)] (hj : 1 ≤ j) :
    F2.V (u * u * m) → MLKEMUnitaryGroup u (2 * m) κ :=
  fun z => mlkemCayleyLayerMap u m κ j hj (skewCoordsLinearEquiv u m z)

/-- **Complete `QL.Stab.IsLayer` on `MLKEMUnitaryGroup u (2 * m) κ`** (all 6 fields: `normal`,
`normal'`, `le`, `mem`, `hom`, **`onto`**) for every middle layer `1 ≤ j` with `j + 2 < κ`,
at exact dimension `μ = u^2 * m` (`3200 / 6272 / 10368` for `ML-KEM-512 / 768 / 1024`). -/
theorem mlkemUnitaryMidLayer_isLayer (u m κ j : ℕ) [NeZero (2 * m)]
    (hj : 1 ≤ j) (hjk : j + 2 < κ) :
    Stab.IsLayer
      (unitarySeries (MLKEMUnitaryRing u (2 * m) κ) j)
      (unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (j + 1))
      (mlkemUnitaryMidLayerMap u m κ j hj) where
  normal := ⟨fun x hx g => (unitaryCongrSub_normal (A := MLKEMUnitaryRing u (2 * m) κ) (j + 1)).conj_mem x.1 hx g.1⟩
  normal' := ⟨fun x hx g => (unitaryCongrSub_normal (A := MLKEMUnitaryRing u (2 * m) κ) (j + 2)).conj_mem x.1 hx g.1⟩
  le _ hu := unitaryCongrSub_antitone (by omega) hu
  mem z := mlkemCayleyLayerMap_mem u m κ j hj _
  hom z₁ z₂ := by
    simp only [mlkemUnitaryMidLayerMap, map_add]
    exact mlkemCayleyLayerMap_hom u m κ j hj _ _
  onto a ha := by
    obtain ⟨c, hc⟩ := mlkemCayleyLayerMap_onto u m κ j hj hjk a ha
    refine ⟨(skewCoordsLinearEquiv u m).symm c, ?_⟩
    simpa [mlkemUnitaryMidLayerMap] using hc

/-- **Direct Invocation of `P01`'s `QL.Stab.IsLayer.within_normalOp` on `MLKEMUnitaryGroup`**:
For any middle layer `1 ≤ j` with `j + 2 < κ`, any hidden subgroup
`K ≥ unitarySeries (j + 1)`, and any `w = u^2 * m + d` (`d ≥ 1`, in particular `d = 1` giving
`w = 3201 / 6273 / 10369` copies!), `P01`'s exact unitary conversion operator `QL.Stab.normalOp`
converts the tensor product of `w` states hiding `K` into a state hiding `K ⊔ unitarySeries j`
within error `2 ^ ((1 - d : ℝ) / 2)`. -/
theorem mlkemUnitaryMidLayer_within_normalOp (u m κ j d : ℕ) [NeZero (2 * m)]
    (hj : 1 ≤ j) (hjk : j + 2 < κ) (hd : 1 ≤ d)
    [Finite (MLKEMUnitaryGroup u (2 * m) κ)]
    {K : Subgroup (MLKEMUnitaryGroup u (2 * m) κ)}
    (hK : unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (j + 1) ≤ K)
    {Y : Fin (u * u * m + d) → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {Δ : ∀ i, Representation (MLKEMUnitaryGroup u (2 * m) κ) (Y i)}
    {Φ : ∀ i, Y i → ℂ} (hΦ : ∀ i, Hides (Δ i) K (Φ i)) :
    Stab.Within (nodeRep (u * u * m) Δ)
      (K ⊔ unitarySeries (MLKEMUnitaryRing u (2 * m) κ) j)
      (2 ^ ((1 - d : ℝ) / 2))
      (normalOp (mlkemUnitaryMidLayerMap u m κ j hj) Δ *ᵥ
        Crypto.funMatrix (freshAll (u * u * m)) *ᵥ tensorOfFamily Φ) :=
  Stab.IsLayer.within_normalOp (mlkemUnitaryMidLayer_isLayer u m κ j hj hjk) hK hd hΦ

end QL.MLKEMn256
