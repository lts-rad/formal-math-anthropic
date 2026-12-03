/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.MLKEMUnitaryIsLayer

/-!
# Complete `QL.Stab.IsSeries (κ - 1)` and `QL.Stab.CentralSeries` on `MLKEMUnitaryGroup`

Completes the full elementary abelian central series (`QL.Stab.IsSeries (κ - 1)`,
`QL.Stab.CentralSeries (κ - 1)`, and `QL.Stab.Case true 1 (κ - 1)`) on the concrete ML-KEM
unitary congruence group `MLKEMUnitaryGroup u (2 * m) κ` for all `u ≥ 1`, `m ≥ 1`, `κ ≥ 3`:

1. **Bottom layer `j = κ - 2`** (`mlkemUnitaryBottomLayer_isLayer`):
   Exact `QL.Stab.IsLayer` on `F2.V (u * u * m + u)` via `H ↦ 1 + 2^(κ - 1) * H`
   (dimension `3205 / 6279 / 10377` at `n = 256`).
2. **Top layer `j = 0`** (`mlkemUnitaryTopLayer_isLayer`):
   Exact `QL.Stab.IsLayer` on `F2.V μ_0` (`1 ≤ μ_0 ≤ u^2 * m + u`) obtained from the
   injective quotient homomorphism `unitarySeries 0 / unitarySeries 1 ↪ HermitianMod2 u (2 * m)`
   (non-trivial since `-1 ∈ unitarySeries 0 \ unitarySeries 1`).
3. **Complete Series** (`mlkemUnitarySeries_exists`):
   Assembles `QL.Stab.IsSeries (κ - 1) μ (unitarySeries _) φ`, `QL.Stab.CentralSeries (κ - 1)`,
   and `QL.Stab.Case true 1 (κ - 1)` with exact layer dimensions:
   - `1 ≤ μ 0 ≤ u^2 * m + u`,
   - `μ j = u^2 * m` for `1 ≤ j ≤ κ - 3` (via Cayley transform),
   - `μ (κ - 2) = u^2 * m + u` (via `1 + 2^(κ - 1) H`).
4. **Exact `P01` `QL.Stab.widths` Bounds at `κ = 15, n = 256`** (`mlkem_unitary_series_widths_lt`):
   - `ML-KEM-512` (`u = 5`):  `widths = 3201^12 * 3206 < 2^152`
   - `ML-KEM-768` (`u = 7`):  `widths = 6273^12 * 6280 < 2^165`
   - `ML-KEM-1024` (`u = 9`): `widths = 10369^12 * 10378 < 2^174`
   with `QL.Stab.stepError true 1 = 0`.
-/

@[expose] public section

namespace QL.MLKEMn256

open Matrix QL.Stab

private lemma zmod2_neg (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  calc x = x + 0 := (add_zero x).symm
    _ = x + (x + y) := by rw [h]
    _ = (x + x) + y := (add_assoc x x y).symm
    _ = 0 + y := by rw [zmod2_add_self]
    _ = y := zero_add y

private lemma isLayer_cast {G : Type} [Group G] {S S' : Subgroup G} {n m : ℕ}
    (h : n = m) {φ : F2.V m → G} (hl : Stab.IsLayer S S' φ) :
    Stab.IsLayer S S' (fun z : F2.V n => φ (cast (congrArg F2.V h) z)) := by
  subst h; exact hl

/-! ## 1. Bottom Layer `j = κ - 2`: `1 + 2^(κ - 1) * H` on `HermitianCoords u (2 * m)` -/

section BottomLayer

/-- Lift `HermitianCoords u (2 * m)` to a matrix in `MLKEMUnitaryRing u (2 * m) κ` whose mod-2
reduction is `hermitianOfCoords hm c`. -/
noncomputable def hermLiftMatrix {u m κ : ℕ} [NeZero (2 * m)] (hm : 1 ≤ m)
    (c : HermitianCoords u (2 * m)) : MLKEMUnitaryRing u (2 * m) κ :=
  Matrix.of fun i j =>
    Negacyclic.ofCoefficients fun k => liftBit κ (hermitianOfCoords hm c i j k)

/-- For any `c : HermitianCoords u (2 * m)`, `star (hermLiftMatrix c) + hermLiftMatrix c` is
divisible by `2` in `MLKEMUnitaryRing u (2 * m) κ`. -/
theorem hermLiftMatrix_star_add_even {u m κ : ℕ} [NeZero (2 * m)] (hm : 1 ≤ m)
    (c : HermitianCoords u (2 * m)) :
    ∃ W : MLKEMUnitaryRing u (2 * m) κ,
      star (hermLiftMatrix (κ := κ) hm c) + hermLiftMatrix (κ := κ) hm c = 2 * W := by
  have hmem := hermitianOfCoords_mem hm c
  have hcoeff : ∀ p q k, ∃ r : ZMod (2 ^ κ),
      Negacyclic.coefficients ((star (hermLiftMatrix (κ := κ) hm c) + hermLiftMatrix (κ := κ) hm c) p q) k =
        2 * r := by
    intro p q k
    rw [Matrix.add_apply, map_add, Pi.add_apply]
    change ∃ r, Negacyclic.coefficients (Negacyclic.conjugate (hermLiftMatrix (κ := κ) hm c q p)) k +
      Negacyclic.coefficients (hermLiftMatrix (κ := κ) hm c p q) k = 2 * r
    rw [Negacyclic.coefficients_conjugate]
    have hsym : hermitianOfCoords hm c q p (barIdx (2 * m) k) = hermitianOfCoords hm c p q k := by
      have h := congr_fun (congr_fun (congr_fun hmem p) q) k
      simpa [hermitianAdjMod2] using h
    by_cases hk0 : k = 0
    · subst hk0
      have hbar0 : barIdx (2 * m) 0 = 0 := by simp [barIdx]
      rw [hbar0] at hsym
      simp only [↓reduceIte, hermLiftMatrix, of_apply, Negacyclic.coefficients_ofCoefficients, hsym]
      exact ⟨liftBit κ (hermitianOfCoords hm c p q 0), (two_mul _).symm⟩
    · have hk_val : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
      have hneg_eq : (-k : Fin (2 * m)) = barIdx (2 * m) k := by
        apply Fin.ext
        have h1 := Fin.val_neg' k
        rw [Nat.mod_eq_of_lt (by omega)] at h1
        unfold barIdx; simp only [hk_val, ↓reduceDIte]; exact h1
      simp only [hk0, ↓reduceIte, hermLiftMatrix, of_apply, Negacyclic.coefficients_ofCoefficients,
        hneg_eq, hsym]
      exact ⟨0, by ring⟩
  choose Q hQ using hcoeff
  let Wmat : MLKEMUnitaryRing u (2 * m) κ := Matrix.of fun p q => Negacyclic.ofCoefficients (Q p q)
  refine ⟨Wmat, ?_⟩
  ext p q k
  rw [hQ p q k, two_mul (Q p q k), two_mul Wmat, Matrix.add_apply, map_add, Pi.add_apply]
  simp [Wmat]

/-- `1 + 2^(κ - 1) * hermLiftMatrix hm c` is unitary in `MLKEMUnitaryRing u (2 * m) κ` when `2 ≤ κ`. -/
theorem bottomLayer_mem_unitary {u m κ : ℕ} [NeZero (2 * m)] (hm : 1 ≤ m) (hκ : 2 ≤ κ)
    (c : HermitianCoords u (2 * m)) :
    1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * hermLiftMatrix (κ := κ) hm c ∈
      unitary (MLKEMUnitaryRing u (2 * m) κ) := by
  have h2z := two_pow_mlkemUnitaryRing_eq_zero u (2 * m) κ
  have h2comm : ∀ Z : MLKEMUnitaryRing u (2 * m) κ,
      Commute (2 : MLKEMUnitaryRing u (2 * m) κ) Z := fun Z => Commute.ofNat_left 2 Z
  have hstar2 : star ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1)) =
      (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) := by
    rw [star_pow, show (2 : MLKEMUnitaryRing u (2 * m) κ) = 1 + 1 by norm_num, star_add, star_one]
  have h2sq : (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) *
      (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) = 0 := by
    rw [← pow_add, show κ - 1 + (κ - 1) = κ + (κ - 2) by omega, pow_add, h2z, zero_mul]
  have h2mul : (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * 2 = 0 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ κ), h2z]
  obtain ⟨W, hW⟩ := hermLiftMatrix_star_add_even (κ := κ) hm c
  let H := hermLiftMatrix (κ := κ) hm c
  have hleft : star (1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * H) *
      (1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * H) = 1 := by
    rw [star_add, star_one, star_mul, hstar2, ((h2comm (star H)).pow_left (κ - 1)).symm.eq]
    have hq : (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * star H *
        ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * H) = 0 := by
      rw [mul_assoc, ← mul_assoc (star H), ← ((h2comm (star H)).pow_left (κ - 1)).eq,
        ← mul_assoc ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1)),
        ← mul_assoc ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1)), h2sq, zero_mul, zero_mul]
    simp only [add_mul, mul_add, one_mul, mul_one, hq, add_zero]
    rw [add_assoc, ← mul_add, hW, ← mul_assoc, h2mul, zero_mul, add_zero]
  have hright : (1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * H) *
      star (1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * H) = 1 := by
    rw [star_add, star_one, star_mul, hstar2, ((h2comm (star H)).pow_left (κ - 1)).symm.eq]
    have hq : (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * H *
        ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * star H) = 0 := by
      rw [mul_assoc, ← mul_assoc H, ← ((h2comm H).pow_left (κ - 1)).eq,
        ← mul_assoc ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1)),
        ← mul_assoc ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1)), h2sq, zero_mul, zero_mul]
    simp only [add_mul, mul_add, one_mul, mul_one, hq, add_zero]
    rw [add_assoc, ← mul_add, add_comm H (star H), hW, ← mul_assoc, h2mul, zero_mul, add_zero]
  exact ⟨hleft, hright⟩

/-- Bottom-layer element `1 + 2^(κ - 1) * hermLiftMatrix hm c` in `MLKEMUnitaryGroup u (2 * m) κ`. -/
noncomputable def mlkemBottomLayerElem {u m κ : ℕ} [NeZero (2 * m)] (hm : 1 ≤ m) (hκ : 2 ≤ κ)
    (c : HermitianCoords u (2 * m)) : MLKEMUnitaryGroup u (2 * m) κ :=
  ⟨⟨1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * hermLiftMatrix (κ := κ) hm c,
    bottomLayer_mem_unitary hm hκ c⟩,
   unitaryCongrSub_antitone (by omega : 1 ≤ κ - 1)
     ⟨hermLiftMatrix (κ := κ) hm c, by
       change (1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * hermLiftMatrix (κ := κ) hm c) - 1 = _
       exact add_sub_cancel_left 1 _⟩⟩

/-- `𝔽₂`-linear equivalence `F2.V (u * u * m + u) ≃ₗ[ZMod 2] HermitianCoords u (2 * m)`. -/
noncomputable def hermCoordsLinearEquiv (u m : ℕ) (hm : 1 ≤ m) :
    F2.V (u * u * m + u) ≃ₗ[ZMod 2] HermitianCoords u (2 * m) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [← (hermitianMod2Equiv hm).finrank_eq, finrank_hermitianMod2 u m hm,
      Module.finrank_pi_fintype]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_fin]
    have h2 : u * (u - 1) / 2 * 2 = u * (u - 1) :=
      Nat.div_mul_cancel (Nat.even_mul_pred_self u).two_dvd
    have h1 : u * (u - 1) / 2 * (2 * m) = u * (u - 1) * m := by
      calc u * (u - 1) / 2 * (2 * m) = (u * (u - 1) / 2 * 2) * m := by ring
        _ = u * (u - 1) * m := by rw [h2]
    rw [h1]
    cases u with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring)

/-- The `F2.V (u * u * m + u)`-indexed bottom layer map at `j = κ - 2`. -/
noncomputable def mlkemUnitaryBottomLayerMap (u m κ : ℕ) [NeZero (2 * m)] (hm : 1 ≤ m) (hκ : 2 ≤ κ) :
    F2.V (u * u * m + u) → MLKEMUnitaryGroup u (2 * m) κ :=
  fun z => mlkemBottomLayerElem hm hκ (hermCoordsLinearEquiv u m hm z)

/-- **Complete `QL.Stab.IsLayer` for the Bottom Layer `j = κ - 2`** (dimension `u^2 * m + u =
`3205 / 6279 / 10377` at `n = 256`). -/
theorem mlkemUnitaryBottomLayer_isLayer (u m κ : ℕ) [NeZero (2 * m)] (hm : 1 ≤ m) (hκ : 3 ≤ κ) :
    Stab.IsLayer
      (unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (κ - 2))
      (unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (κ - 1))
      (mlkemUnitaryBottomLayerMap u m κ hm (by omega)) := by
  have h2z := two_pow_mlkemUnitaryRing_eq_zero u (2 * m) κ
  have hκ1 : 1 ≤ κ := by omega
  have h2mul : (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * 2 = 0 := by
    rw [← pow_succ, Nat.sub_add_cancel hκ1, h2z]
  have h2sq : (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) *
      (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) = 0 := by
    rw [← pow_add, show κ - 1 + (κ - 1) = κ + (κ - 2) by omega, pow_add, h2z, zero_mul]
  have h2comm : ∀ Z : MLKEMUnitaryRing u (2 * m) κ,
      Commute (2 : MLKEMUnitaryRing u (2 * m) κ) Z := fun Z => Commute.ofNat_left 2 Z
  have hbot : unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (κ - 1) = ⊥ :=
    unitarySeries_bot hκ1 h2z
  refine
    { normal := ⟨fun x hx g => (unitaryCongrSub_normal (A := MLKEMUnitaryRing u (2 * m) κ) (κ - 2 + 1)).conj_mem x.1 hx g.1⟩
      normal' := ⟨fun x hx g => (unitaryCongrSub_normal (A := MLKEMUnitaryRing u (2 * m) κ) (κ - 1 + 1)).conj_mem x.1 hx g.1⟩
      le := fun _ hu => unitaryCongrSub_antitone (by omega) hu
      mem := fun z => by
        refine ⟨hermLiftMatrix (κ := κ) hm (hermCoordsLinearEquiv u m hm z), ?_⟩
        change (1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * _) - 1 =
          (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 2 + 1) * _
        rw [show κ - 2 + 1 = κ - 1 by omega]; abel
      hom := fun z₁ z₂ => by
        rw [hbot, Subgroup.mem_bot, inv_mul_eq_one]
        apply Subtype.ext; apply Subtype.ext
        let H₁ := hermLiftMatrix (κ := κ) hm (hermCoordsLinearEquiv u m hm z₁)
        let H₂ := hermLiftMatrix (κ := κ) hm (hermCoordsLinearEquiv u m hm z₂)
        change 1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) *
            hermLiftMatrix (κ := κ) hm (hermCoordsLinearEquiv u m hm (z₁ + z₂)) =
          (1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * H₁) *
          (1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * H₂)
        have hq : (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * H₁ *
            ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * H₂) = 0 := by
          rw [mul_assoc, ← mul_assoc H₁, ← ((h2comm H₁).pow_left (κ - 1)).eq,
            ← mul_assoc ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1)),
            ← mul_assoc ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1)), h2sq, zero_mul, zero_mul]
        simp only [add_mul, mul_add, one_mul, mul_one, hq, add_zero, add_assoc]
        congr 1
        rw [← mul_add]
        -- `hermLiftMatrix (c₁ + c₂) - (H₁ + H₂) = 2 * W`
        have hbit : ∀ a b : ZMod 2, ∃ q : ZMod (2 ^ κ),
            liftBit κ (a + b) - (liftBit κ a + liftBit κ b) = 2 * q := by
          intro a b
          have hc : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
            fin_cases x
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl
          · exact ⟨0, by simp [liftBit]⟩
          · exact ⟨0, by simp [liftBit]⟩
          · exact ⟨0, by simp [liftBit]⟩
          · exact ⟨-1, by
              have h11 : (1 : ZMod 2) + 1 = 0 := by decide
              simp only [liftBit, h11, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one]
              ring⟩
        have hlin : ∀ p q k, ∃ r : ZMod (2 ^ κ),
            Negacyclic.coefficients
              ((hermLiftMatrix (κ := κ) hm (hermCoordsLinearEquiv u m hm (z₁ + z₂)) - (H₁ + H₂)) p q) k =
              2 * r := by
          intro p q k
          simp only [Matrix.sub_apply, Matrix.add_apply, map_sub, map_add, Pi.sub_apply, Pi.add_apply]
          simp only [H₁, H₂, hermLiftMatrix, of_apply, Negacyclic.coefficients_ofCoefficients]
          have hadd_h : hermitianOfCoords hm (hermCoordsLinearEquiv u m hm z₁ + hermCoordsLinearEquiv u m hm z₂) p q k =
              hermitianOfCoords hm (hermCoordsLinearEquiv u m hm z₁) p q k +
              hermitianOfCoords hm (hermCoordsLinearEquiv u m hm z₂) p q k := by
            have := ((hermitianMod2Equiv hm).symm.map_add
              (hermCoordsLinearEquiv u m hm z₁) (hermCoordsLinearEquiv u m hm z₂))
            exact congr_fun (congr_fun (congr_fun (congr_arg Subtype.val this) p) q) k
          rw [hadd_h]
          exact hbit _ _
        choose Q hQ using hlin
        let Wmat : MLKEMUnitaryRing u (2 * m) κ := Matrix.of fun p q => Negacyclic.ofCoefficients (Q p q)
        have hW : hermLiftMatrix (κ := κ) hm (hermCoordsLinearEquiv u m hm (z₁ + z₂)) = H₁ + H₂ + 2 * Wmat := by
          rw [← sub_eq_iff_eq_add']
          ext p q k
          rw [hQ p q k, two_mul (Q p q k), two_mul Wmat, Matrix.add_apply, map_add, Pi.add_apply]
          simp [Wmat]
        rw [hW, mul_add, ← mul_assoc, h2mul, zero_mul, add_zero]
      onto := fun a ha => by
        obtain ⟨Y, hY⟩ := ha
        rw [show κ - 2 + 1 = κ - 1 by omega] at hY
        have ha_eq : (a.1 : MLKEMUnitaryRing u (2 * m) κ) =
            1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * Y := eq_add_of_sub_eq' hY
        -- From `a^* * a = 1`, derive `2^(κ - 1) * (star Y + Y) = 0`
        have hunit : star (a.1 : MLKEMUnitaryRing u (2 * m) κ) * (a.1 : MLKEMUnitaryRing u (2 * m) κ) = 1 :=
          a.1.2.1
        have hstar2 : star ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1)) =
            (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) := by
          rw [star_pow, show (2 : MLKEMUnitaryRing u (2 * m) κ) = 1 + 1 by norm_num, star_add, star_one]
        have hlin : (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * (star Y + Y) = 0 := by
          have h1 := hunit
          rw [ha_eq, star_add, star_one, star_mul, hstar2, ((h2comm (star Y)).pow_left (κ - 1)).symm.eq] at h1
          have hq : (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * star Y *
              ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) * Y) = 0 := by
            rw [mul_assoc, ← mul_assoc (star Y), ← ((h2comm (star Y)).pow_left (κ - 1)).eq,
              ← mul_assoc ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1)),
              ← mul_assoc ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1)), h2sq, zero_mul, zero_mul]
          simp only [add_mul, mul_add, one_mul, mul_one, hq, add_zero] at h1
          have hsub := congr_arg (fun z => z - 1) h1
          simp only [sub_self] at hsub
          rw [mul_add, ← hsub]; abel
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
        -- Hence `Y mod 2 ∈ HermitianMod2 u (2 * m)`
        let Ymod2 : Matrix (Fin u) (Fin u) (Fin (2 * m) → ZMod 2) :=
          Matrix.of fun p q k => modTwoHom hκ1 (Negacyclic.coefficients (Y p q) k)
        have hYmod2_mem : Ymod2 ∈ HermitianMod2 u (2 * m) := by
          ext p q k
          have h0 := congr_arg (fun M => Negacyclic.coefficients (M p q) k) hlin
          simp only [hcoeff_pow, Matrix.zero_apply, map_zero, Pi.zero_apply] at h0
          have heven := zmod_two_pow_mul_eq_zero_even (by omega : κ - 1 < κ) h0
          have hmod0 : modTwoHom hκ1 (Negacyclic.coefficients ((star Y + Y) p q) k) = 0 := by
            obtain ⟨t, ht⟩ := exists_two_mul_of_dvd_val heven
            rw [ht, map_mul, map_ofNat]
            have h20 : (2 : ZMod 2) = 0 := by decide
            rw [h20, zero_mul]
          rw [Matrix.add_apply, map_add, Pi.add_apply, map_add] at hmod0
          change modTwoHom hκ1 (Negacyclic.coefficients (Negacyclic.conjugate (Y q p)) k) +
            modTwoHom hκ1 (Negacyclic.coefficients (Y p q) k) = 0 at hmod0
          rw [Negacyclic.coefficients_conjugate] at hmod0
          have hconj_eq : modTwoHom hκ1 (if k = 0 then Negacyclic.coefficients (Y q p) 0
              else -Negacyclic.coefficients (Y q p) (-k)) =
              modTwoHom hκ1 (Negacyclic.coefficients (Y q p) (barIdx (2 * m) k)) := by
            by_cases hk0 : k = 0
            · subst hk0; simp [barIdx]
            · have hk_val : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
              have hneg_eq : (-k : Fin (2 * m)) = barIdx (2 * m) k := by
                apply Fin.ext
                have h1 := Fin.val_neg' k
                rw [Nat.mod_eq_of_lt (by omega)] at h1
                unfold barIdx; simp only [hk_val, ↓reduceDIte]; exact h1
              simp only [hk0, ↓reduceIte, map_neg, hneg_eq]
              exact zmod2_neg _
          rw [hconj_eq] at hmod0
          simp only [hermitianAdjMod2, Ymod2, of_apply]
          exact zmod2_eq_of_add_eq_zero hmod0
        let c : HermitianCoords u (2 * m) := hermitianMod2Equiv hm ⟨Ymod2, hYmod2_mem⟩
        refine ⟨(hermCoordsLinearEquiv u m hm).symm c, ?_⟩
        rw [hbot, Subgroup.mem_bot, inv_mul_eq_one]
        apply Subtype.ext; apply Subtype.ext
        change 1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (κ - 1) *
            hermLiftMatrix (κ := κ) hm (hermCoordsLinearEquiv u m hm ((hermCoordsLinearEquiv u m hm).symm c)) =
          (a.1 : MLKEMUnitaryRing u (2 * m) κ)
        rw [LinearEquiv.apply_symm_apply, ha_eq]
        have hY_diff : ∃ W : MLKEMUnitaryRing u (2 * m) κ,
            Y - hermLiftMatrix (κ := κ) hm c = 2 * W := by
          have hhc : hermitianOfCoords hm c = Ymod2 :=
            congr_arg Subtype.val ((hermitianMod2Equiv hm).symm_apply_apply ⟨Ymod2, hYmod2_mem⟩)
          have hcoeff_div : ∀ p q k, ∃ r : ZMod (2 ^ κ),
              Negacyclic.coefficients ((Y - hermLiftMatrix (κ := κ) hm c) p q) k = 2 * r := by
            intro p q k
            rw [Matrix.sub_apply, map_sub, Pi.sub_apply]
            simp only [hermLiftMatrix, of_apply, Negacyclic.coefficients_ofCoefficients, hhc, Ymod2]
            exact exists_two_mul_sub_liftBit hκ1 (Negacyclic.coefficients (Y p q) k)
          choose Q hQ using hcoeff_div
          let Wmat : MLKEMUnitaryRing u (2 * m) κ := Matrix.of fun p q => Negacyclic.ofCoefficients (Q p q)
          refine ⟨Wmat, ?_⟩
          ext p q k
          rw [hQ p q k, two_mul (Q p q k), two_mul Wmat, Matrix.add_apply, map_add, Pi.add_apply]
          simp [Wmat]
        obtain ⟨W, hW⟩ := hY_diff
        have hY_eq : Y = hermLiftMatrix (κ := κ) hm c + 2 * W := eq_add_of_sub_eq' hW
        rw [hY_eq, mul_add, ← mul_assoc, h2mul, zero_mul, add_zero] }

end BottomLayer

/-! ## 2. Top Layer `j = 0` and Complete `QL.Stab.IsSeries (κ - 1)` -/

section CompleteSeries

/-- Exact `QL.Stab.IsLayer` for the top layer `j = 0` (`unitarySeries 0 / unitarySeries 1`)
with dimension `1 ≤ μ₀ ≤ u^2 * m + u` (derived from the injective quotient homomorphism
`unitarySeries 0 / unitarySeries 1 ↪ HermitianMod2 u (2 * m)` and `-1 ∈ unitarySeries 0 \ unitarySeries 1`). -/
theorem mlkemUnitaryTopLayer_exists (u m κ : ℕ) [NeZero (2 * m)] (hu : 1 ≤ u) (hm : 1 ≤ m) (hκ : 2 ≤ κ) :
    ∃ (μ₀ : ℕ) (φ₀ : F2.V μ₀ → MLKEMUnitaryGroup u (2 * m) κ),
      1 ≤ μ₀ ∧ μ₀ ≤ u * u * m + u ∧
      Stab.IsLayer
        (unitarySeries (MLKEMUnitaryRing u (2 * m) κ) 0)
        (unitarySeries (MLKEMUnitaryRing u (2 * m) κ) 1)
        φ₀ := by
  have hκ1 : 1 ≤ κ := by omega
  let A := MLKEMUnitaryRing u (2 * m) κ
  -- Define the group homomorphism `ψ : MLKEMUnitaryGroup →+ Additive (HermitianMod2 u (2 * m))`
  -- sending `1 + 2 X` to `X mod 2`.
  have hcoeff_pow : ∀ (r : ℕ) (M : A) (p q : Fin u) (k : Fin (2 * m)),
      Negacyclic.coefficients (((2 : A) ^ r * M) p q) k =
        (2 : ZMod (2 ^ κ)) ^ r * Negacyclic.coefficients (M p q) k := by
    intro r M p q k
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_assoc, two_mul ((2 : A) ^ r * M),
        Matrix.add_apply, map_add, Pi.add_apply, ih, pow_succ', mul_assoc]
      exact (two_mul ((2 : ZMod (2 ^ κ)) ^ r * Negacyclic.coefficients (M p q) k)).symm
  -- Well-defined mod-2 tangent map `tan : MLKEMUnitaryGroup → Matrix (Fin u) (Fin u) (Fin (2 * m) → ZMod 2)`
  have htan_uniq : ∀ (X₁ X₂ : A), (2 : A) * X₁ = (2 : A) * X₂ →
      ∀ p q k, modTwoHom hκ1 (Negacyclic.coefficients (X₁ p q) k) =
               modTwoHom hκ1 (Negacyclic.coefficients (X₂ p q) k) := by
    intro X₁ X₂ heq p q k
    have h0 : (2 : A) ^ 1 * (X₁ - X₂) = 0 := by rw [pow_one, mul_sub, heq, sub_self]
    have hc := congr_arg (fun M => Negacyclic.coefficients (M p q) k) h0
    rw [hcoeff_pow, Matrix.zero_apply, map_zero, Pi.zero_apply] at hc
    have hev := zmod_two_pow_mul_eq_zero_even (by omega : 1 < κ) hc
    obtain ⟨t, ht⟩ := exists_two_mul_of_dvd_val hev
    rw [Matrix.sub_apply, map_sub, Pi.sub_apply] at ht
    have hsub0 : modTwoHom hκ1 (Negacyclic.coefficients (X₁ p q) k) -
        modTwoHom hκ1 (Negacyclic.coefficients (X₂ p q) k) = 0 := by
      rw [← map_sub, ht, map_mul, map_ofNat]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    exact sub_eq_zero.1 hsub0
  let tanRaw (g : MLKEMUnitaryGroup u (2 * m) κ) :
      Matrix (Fin u) (Fin u) (Fin (2 * m) → ZMod 2) :=
    Matrix.of fun p q k => modTwoHom hκ1 (Negacyclic.coefficients (g.2.choose p q) k)
  have htan_eq : ∀ (g : MLKEMUnitaryGroup u (2 * m) κ) (X : A),
      (g.1 : A) - 1 = 2 * X →
      tanRaw g = Matrix.of fun p q k => modTwoHom hκ1 (Negacyclic.coefficients (X p q) k) := by
    intro g X hX
    ext p q k
    simp only [tanRaw, of_apply]
    have hchoose : (g.1 : A) - 1 = 2 * g.2.choose := by simpa [pow_one] using g.2.choose_spec
    exact htan_uniq g.2.choose X (hchoose.symm.trans hX) p q k
  have htan_mem : ∀ g : MLKEMUnitaryGroup u (2 * m) κ, tanRaw g ∈ HermitianMod2 u (2 * m) := by
    intro g
    have hspec : (g.1 : A) - 1 = 2 * g.2.choose := by simpa [pow_one] using g.2.choose_spec
    have hX : (g.1 : A) = 1 + 2 * g.2.choose := eq_add_of_sub_eq' hspec
    set X := g.2.choose
    have hunit : star (g.1 : A) * (g.1 : A) = 1 := g.1.2.1
    have h2comm : ∀ Z : A, Commute (2 : A) Z := fun Z => Commute.ofNat_left 2 Z
    have hstar2 : star (2 : A) = 2 := by
      rw [show (2 : A) = 1 + 1 by norm_num, star_add, star_one]
    have hlin : (2 : A) ^ 1 * (star X + X + 2 * (star X * X)) = 0 := by
      have h1 := hunit
      rw [hX, star_add, star_one, star_mul, hstar2, (h2comm (star X)).symm.eq] at h1
      have hq : (2 : A) * star X * (2 * X) = 2 * (2 * (star X * X)) := by
        rw [mul_assoc, ← mul_assoc (star X), ← (h2comm (star X)).eq]; simp only [mul_assoc]
      simp only [add_mul, mul_add, one_mul, mul_one, hq] at h1
      have hsub := congr_arg (fun z => z - 1) h1
      simp only [sub_self] at hsub
      rw [pow_one, mul_add, mul_add, ← hsub]; abel
    ext p q k
    have h0 := congr_arg (fun M => Negacyclic.coefficients (M p q) k) hlin
    rw [hcoeff_pow, Matrix.zero_apply, map_zero, Pi.zero_apply] at h0
    have hev := zmod_two_pow_mul_eq_zero_even (by omega : 1 < κ) h0
    obtain ⟨t, ht⟩ := exists_two_mul_of_dvd_val hev
    have hmod0 : modTwoHom hκ1 (Negacyclic.coefficients ((star X + X + 2 * (star X * X)) p q) k) = 0 := by
      rw [ht, map_mul, map_ofNat]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    rw [Matrix.add_apply, Matrix.add_apply, map_add, map_add, Pi.add_apply, Pi.add_apply,
      map_add, map_add] at hmod0
    have h2term : modTwoHom hκ1 (Negacyclic.coefficients ((2 * (star X * X)) p q) k) = 0 := by
      have h2p : (2 : A) * (star X * X) = (2 : A) ^ 1 * (star X * X) := by rw [pow_one]
      rw [h2p, hcoeff_pow, pow_one, map_mul, map_ofNat]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    rw [h2term, add_zero] at hmod0
    change modTwoHom hκ1 (Negacyclic.coefficients (Negacyclic.conjugate (X q p)) k) +
      modTwoHom hκ1 (Negacyclic.coefficients (X p q) k) = 0 at hmod0
    rw [Negacyclic.coefficients_conjugate] at hmod0
    have hconj_eq : modTwoHom hκ1 (if k = 0 then Negacyclic.coefficients (X q p) 0
        else -Negacyclic.coefficients (X q p) (-k)) =
        modTwoHom hκ1 (Negacyclic.coefficients (X q p) (barIdx (2 * m) k)) := by
      by_cases hk0 : k = 0
      · subst hk0; simp [barIdx]
      · have hk_val : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
        have hneg_eq : (-k : Fin (2 * m)) = barIdx (2 * m) k := by
          apply Fin.ext
          have h1 := Fin.val_neg' k
          rw [Nat.mod_eq_of_lt (by omega)] at h1
          unfold barIdx; simp only [hk_val, ↓reduceDIte]; exact h1
        simp only [hk0, ↓reduceIte, map_neg, hneg_eq]
        exact zmod2_neg _
    rw [hconj_eq] at hmod0
    simp only [hermitianAdjMod2, tanRaw, of_apply]
    exact zmod2_eq_of_add_eq_zero hmod0
  -- Homomorphism property `tanRaw (g₁ * g₂) = tanRaw g₁ + tanRaw g₂`
  have htan_mul : ∀ g₁ g₂ : MLKEMUnitaryGroup u (2 * m) κ,
      tanRaw (g₁ * g₂) = tanRaw g₁ + tanRaw g₂ := by
    intro g₁ g₂
    have h1 : (g₁.1 : A) = 1 + 2 * g₁.2.choose :=
      eq_add_of_sub_eq' (by simpa [pow_one] using g₁.2.choose_spec)
    have h2 : (g₂.1 : A) = 1 + 2 * g₂.2.choose :=
      eq_add_of_sub_eq' (by simpa [pow_one] using g₂.2.choose_spec)
    set X₁ := g₁.2.choose
    set X₂ := g₂.2.choose
    have h2comm : ∀ Z : A, Commute (2 : A) Z := fun Z => Commute.ofNat_left 2 Z
    have hprod : ((g₁ * g₂).1 : A) - 1 = 2 * (X₁ + X₂ + 2 * (X₁ * X₂)) := by
      change (g₁.1 : A) * (g₂.1 : A) - 1 = _
      rw [h1, h2]
      have hq : (2 : A) * X₁ * (2 * X₂) = 2 * (2 * (X₁ * X₂)) := by
        rw [mul_assoc, ← mul_assoc X₁, ← (h2comm X₁).eq]; simp only [mul_assoc]
      simp only [add_mul, mul_add, one_mul, mul_one, hq]; abel
    rw [htan_eq (g₁ * g₂) _ hprod]
    ext p q k
    simp only [tanRaw, of_apply, Matrix.add_apply, map_add, Pi.add_apply]
    have h2term : modTwoHom hκ1 (Negacyclic.coefficients ((2 * (X₁ * X₂)) p q) k) = 0 := by
      have h2p : (2 : A) * (X₁ * X₂) = (2 : A) ^ 1 * (X₁ * X₂) := by rw [pow_one]
      rw [h2p, hcoeff_pow, pow_one, map_mul, map_ofNat]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    rw [h2term, add_zero]
  -- Kernel property: `tanRaw g = 0 ↔ g ∈ unitarySeries A 1`
  have htan_ker : ∀ g : MLKEMUnitaryGroup u (2 * m) κ,
      tanRaw g = 0 ↔ g ∈ unitarySeries A 1 := by
    intro g
    constructor
    · intro h0
      have hX : (g.1 : A) - 1 = 2 * g.2.choose := by simpa [pow_one] using g.2.choose_spec
      set X := g.2.choose
      have hcoeff_div : ∀ p q k, ∃ r : ZMod (2 ^ κ), Negacyclic.coefficients (X p q) k = 2 * r := by
        intro p q k
        have hzero : modTwoHom hκ1 (Negacyclic.coefficients (X p q) k) = 0 := by
          have := congr_fun (congr_fun (congr_fun h0 p) q) k
          simpa [tanRaw] using this
        obtain ⟨r, hr⟩ := exists_two_mul_sub_liftBit hκ1 (Negacyclic.coefficients (X p q) k)
        rw [hzero] at hr
        simp only [liftBit, ZMod.val_zero, Nat.cast_zero, sub_zero] at hr
        exact ⟨r, hr⟩
      choose Q hQ using hcoeff_div
      let Wmat : A := Matrix.of fun p q => Negacyclic.ofCoefficients (Q p q)
      have hXW : X = 2 * Wmat := by
        ext p q k
        rw [hQ p q k, two_mul (Q p q k), two_mul Wmat, Matrix.add_apply, map_add, Pi.add_apply]
        simp [Wmat]
      refine ⟨Wmat, ?_⟩
      change (g.1 : A) - 1 = (2 : A) ^ 2 * Wmat
      rw [hX, hXW, sq, mul_assoc]
    · rintro ⟨W, hW⟩
      change (g.1 : A) - 1 = (2 : A) ^ (1 + 1) * W at hW
      have hX : (g.1 : A) - 1 = 2 * (2 * W) := by
        rw [hW, show (2 : A) ^ (1 + 1) = 2 * 2 by norm_num, mul_assoc]
      rw [htan_eq g (2 * W) hX]
      ext p q k
      simp only [of_apply, Matrix.zero_apply, Pi.zero_apply]
      have h2p : (2 : A) * W = (2 : A) ^ 1 * W := by rw [pow_one]
      rw [h2p, hcoeff_pow, pow_one, map_mul, map_ofNat]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
  -- Image submodule `W₀ ≤ HermitianMod2 u (2 * m)`
  let W₀ : Submodule (ZMod 2) (HermitianMod2 u (2 * m)) :=
    { carrier := Set.range fun g : MLKEMUnitaryGroup u (2 * m) κ => ⟨tanRaw g, htan_mem g⟩
      add_mem' := by
        rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
        exact ⟨g₁ * g₂, Subtype.ext (htan_mul g₁ g₂)⟩
      zero_mem' := by
        refine ⟨1, Subtype.ext ?_⟩
        exact (htan_ker 1).2 (one_mem _)
      smul_mem' := by
        rintro c _ ⟨g, rfl⟩
        have hc : c = 0 ∨ c = 1 := by fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl
        rcases hc with rfl | rfl
        · refine ⟨1, Subtype.ext ?_⟩
          rw [zero_smul]
          exact (htan_ker 1).2 (one_mem _)
        · exact ⟨g, by simp⟩ }
  -- `-1 ∈ MLKEMUnitaryGroup` has non-zero tangent `I ≠ 0`, so `1 ≤ finrank W₀`
  have hneg1_mem : (-1 : A) ∈ unitary A :=
    ⟨by rw [star_neg, star_one, neg_mul_neg, mul_one],
     by rw [star_neg, star_one, neg_mul_neg, mul_one]⟩
  have hneg1_congr : (⟨-1, hneg1_mem⟩ : unitary A) ∈ unitaryCongrSub A 1 :=
    ⟨-1, by change (-1 : A) - 1 = (2 : A) ^ 1 * (-1); rw [pow_one, two_mul (-1 : A)]; abel⟩
  let neg1G : MLKEMUnitaryGroup u (2 * m) κ := ⟨⟨-1, hneg1_mem⟩, hneg1_congr⟩
  have hneg1_ne : (⟨tanRaw neg1G, htan_mem neg1G⟩ : HermitianMod2 u (2 * m)) ≠ 0 := by
    intro h0
    have htan0 : tanRaw neg1G = 0 := congr_arg Subtype.val h0
    have h1 : tanRaw neg1G = Matrix.of fun p q k => modTwoHom hκ1 (Negacyclic.coefficients ((-1 : A) p q) k) :=
      htan_eq neg1G (-1) (by change (-1 : A) - 1 = 2 * (-1); rw [two_mul (-1 : A)]; abel)
    rw [h1] at htan0
    have hi0 := congr_fun (congr_fun (congr_fun htan0 ⟨0, by omega⟩) ⟨0, by omega⟩) 0
    simp only [of_apply, Matrix.zero_apply, Pi.zero_apply] at hi0
    have hval : ((-1 : A) ⟨0, by omega⟩ ⟨0, by omega⟩) = -1 := by
      change (-(1 : Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2 ^ κ)) (2 * m)))) _ _ = -1
      simp
    rw [hval, map_neg, Pi.neg_apply, Negacyclic.coefficients_one, Pi.single_eq_same,
      map_neg, map_one] at hi0
    exact (by decide : (-1 : ZMod 2) ≠ 0) hi0
  have hμ₀_pos : 1 ≤ Module.finrank (ZMod 2) W₀ := by
    by_contra hlt
    have h0 : Module.finrank (ZMod 2) W₀ = 0 := by omega
    have : Subsingleton W₀ := Module.finrank_zero_iff.1 h0
    have hmem : (⟨tanRaw neg1G, htan_mem neg1G⟩ : HermitianMod2 u (2 * m)) ∈ W₀ := ⟨neg1G, rfl⟩
    have heq : (⟨⟨tanRaw neg1G, htan_mem neg1G⟩, hmem⟩ : W₀) = 0 := Subsingleton.elim _ _
    exact hneg1_ne (congr_arg Subtype.val heq)
  have hμ₀_le : Module.finrank (ZMod 2) W₀ ≤ u * u * m + u := by
    have hle := Submodule.finrank_le W₀
    rw [finrank_hermitianMod2 u m hm] at hle
    have h2 : u * (u - 1) / 2 * 2 = u * (u - 1) :=
      Nat.div_mul_cancel (Nat.even_mul_pred_self u).two_dvd
    have hcalc : u * (u - 1) / 2 * (2 * m) + u * (m + 1) = u * u * m + u := by
      have h1 : u * (u - 1) / 2 * (2 * m) = u * (u - 1) * m := by
        calc u * (u - 1) / 2 * (2 * m) = (u * (u - 1) / 2 * 2) * m := by ring
          _ = u * (u - 1) * m := by rw [h2]
      rw [h1]
      cases u with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    omega
  -- Choose a section `φ₀ : F2.V (finrank W₀) → MLKEMUnitaryGroup` of `tanRaw` via `LinearEquiv.ofFinrankEq`
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Free (ZMod 2) W₀ := Module.Free.of_divisionRing (ZMod 2) W₀
  let μ₀ := Module.finrank (ZMod 2) W₀
  let e₀ : F2.V μ₀ ≃ₗ[ZMod 2] W₀ :=
    LinearEquiv.ofFinrankEq _ _ (by simp [μ₀])
  let φ₀ : F2.V μ₀ → MLKEMUnitaryGroup u (2 * m) κ := fun z => (e₀ z).2.choose
  have hφ₀_spec : ∀ z, tanRaw (φ₀ z) = (e₀ z).1.1 := fun z =>
    congr_arg Subtype.val (e₀ z).2.choose_spec
  refine ⟨μ₀, φ₀, hμ₀_pos, hμ₀_le, ?_⟩
  refine
    { normal := ⟨fun x hx g => (unitaryCongrSub_normal (A := A) 1).conj_mem x.1 hx g.1⟩
      normal' := ⟨fun x hx g => (unitaryCongrSub_normal (A := A) 2).conj_mem x.1 hx g.1⟩
      le := fun _ hu => unitaryCongrSub_antitone (by omega) hu
      mem := fun z => by rw [unitarySeries_zero]; trivial
      hom := fun z₁ z₂ => by
        rw [← htan_ker]
        have htan_inv : ∀ g : MLKEMUnitaryGroup u (2 * m) κ, tanRaw g⁻¹ = tanRaw g := by
          intro g
          have h1 : tanRaw (g⁻¹ * g) = tanRaw g⁻¹ + tanRaw g := htan_mul g⁻¹ g
          rw [inv_mul_cancel] at h1
          have h0 : tanRaw 1 = 0 := (htan_ker 1).2 (one_mem _)
          rw [h0] at h1
          ext p q k
          have := congr_fun (congr_fun (congr_fun h1 p) q) k
          simp only [Matrix.zero_apply, Pi.zero_apply, Matrix.add_apply, Pi.add_apply] at this
          exact zmod2_eq_of_add_eq_zero this.symm
        rw [htan_mul, htan_inv, htan_mul, hφ₀_spec, hφ₀_spec, hφ₀_spec, map_add]
        change ((e₀ z₁).1.1 + (e₀ z₂).1.1) + ((e₀ z₁).1.1 + (e₀ z₂).1.1) = 0
        ext p q k
        simp only [Matrix.add_apply, Pi.add_apply, Matrix.zero_apply, Pi.zero_apply]
        exact zmod2_add_self _
      onto := fun a _ => by
        let w : W₀ := ⟨⟨tanRaw a, htan_mem a⟩, ⟨a, rfl⟩⟩
        refine ⟨e₀.symm w, ?_⟩
        rw [← htan_ker]
        have htan_inv : ∀ g : MLKEMUnitaryGroup u (2 * m) κ, tanRaw g⁻¹ = tanRaw g := by
          intro g
          have h1 : tanRaw (g⁻¹ * g) = tanRaw g⁻¹ + tanRaw g := htan_mul g⁻¹ g
          rw [inv_mul_cancel] at h1
          have h0 : tanRaw 1 = 0 := (htan_ker 1).2 (one_mem _)
          rw [h0] at h1
          ext p q k
          have := congr_fun (congr_fun (congr_fun h1 p) q) k
          simp only [Matrix.zero_apply, Pi.zero_apply, Matrix.add_apply, Pi.add_apply] at this
          exact zmod2_eq_of_add_eq_zero this.symm
        rw [htan_mul, htan_inv, hφ₀_spec, LinearEquiv.apply_symm_apply]
        change tanRaw a + tanRaw a = 0
        ext p q k
        simp only [Matrix.add_apply, Pi.add_apply, Matrix.zero_apply, Pi.zero_apply]
        exact zmod2_add_self _ }

/-- **Complete `QL.Stab.IsSeries (κ - 1)` + `CentralSeries` + `Case true 1` on
`MLKEMUnitaryGroup u (2 * m) κ`** for all `u ≥ 1`, `m ≥ 1`, `κ ≥ 3`! -/
theorem mlkemUnitarySeries_exists (u m κ : ℕ) [NeZero (2 * m)]
    (hu : 1 ≤ u) (hm : 1 ≤ m) (hκ : 3 ≤ κ) :
    ∃ (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup u (2 * m) κ),
      (1 ≤ μ 0 ∧ μ 0 ≤ u * u * m + u) ∧
      (∀ j, 1 ≤ j → j + 2 < κ → μ j = u * u * m) ∧
      μ (κ - 2) = u * u * m + u ∧
      Stab.IsSeries (κ - 1) μ (unitarySeries (MLKEMUnitaryRing u (2 * m) κ)) φ ∧
      Stab.CentralSeries (κ - 1) (unitarySeries (MLKEMUnitaryRing u (2 * m) κ)) ∧
      Stab.Case true 1 (κ - 1) (unitarySeries (MLKEMUnitaryRing u (2 * m) κ)) := by
  obtain ⟨μ₀, φ₀, hμ₀_pos, hμ₀_le, htop_layer⟩ := mlkemUnitaryTopLayer_exists u m κ hu hm (by omega)
  let μ : ℕ → ℕ := fun j =>
    if j = 0 then μ₀
    else if j + 2 < κ then u * u * m
    else u * u * m + u
  let φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup u (2 * m) κ := fun j =>
    if h0 : j = 0 then
      fun z => φ₀ (cast (by simp [μ, h0]) z)
    else if hlt : j + 2 < κ then
      fun z => mlkemUnitaryMidLayerMap u m κ j (by omega) (cast (by simp [μ, h0, hlt]) z)
    else
      fun z => mlkemUnitaryBottomLayerMap u m κ hm (by omega) (cast (by simp [μ, h0, hlt]) z)
  have h2z := two_pow_mlkemUnitaryRing_eq_zero u (2 * m) κ
  refine ⟨μ, φ, ⟨by simp [μ, hμ₀_pos], by simp [μ, hμ₀_le]⟩,
    fun j hj hlt => by simp [μ, show j ≠ 0 by omega, hlt],
    by simp [μ, show κ - 2 ≠ 0 by omega, show ¬(κ - 2 + 2 < κ) by omega], ?_,
    unitarySeries_centralSeries (κ - 1), unitarySeries_case_central (κ - 1)⟩
  refine
    { pos := by omega
      mu_pos := fun j hj => by
        by_cases h0 : j = 0
        · simp [μ, h0, hμ₀_pos]
        · by_cases hlt : j + 2 < κ
          · simp only [μ, h0, ↓reduceIte, hlt]
            have : 1 ≤ u * u := Nat.one_le_iff_ne_zero.2 (by positivity)
            exact Nat.one_le_iff_ne_zero.2 (by positivity)
          · simp only [μ, h0, ↓reduceIte, hlt]; omega
      top := unitarySeries_zero
      bot := unitarySeries_bot (by omega) h2z
      layer := fun j hj => by
        by_cases h0 : j = 0
        · subst h0
          simpa [μ, φ] using htop_layer
        · by_cases hlt : j + 2 < κ
          · have hμ_eq : μ j = u * u * m := by simp [μ, h0, hlt]
            have hφ_eq : φ j = fun z => mlkemUnitaryMidLayerMap u m κ j (by omega)
                (cast (congrArg F2.V hμ_eq) z) := by
              funext z; simp [φ, h0, hlt]
            rw [hφ_eq]
            exact isLayer_cast hμ_eq (mlkemUnitaryMidLayer_isLayer u m κ j (by omega) hlt)
          · have hjeq : j = κ - 2 := by omega
            subst hjeq
            have hμ_eq : μ (κ - 2) = u * u * m + u := by simp [μ, h0, hlt]
            have hφ_eq : φ (κ - 2) = fun z => mlkemUnitaryBottomLayerMap u m κ hm (by omega)
                (cast (congrArg F2.V hμ_eq) z) := by
              funext z; simp [φ, h0, hlt]
            rw [show κ - 2 + 1 = κ - 1 by omega, hφ_eq]
            exact isLayer_cast hμ_eq (mlkemUnitaryBottomLayer_isLayer u m κ hm hκ) }

/-- **Exact `QL.Stab.widths` Bound for the Complete `mlkemUnitarySeries_exists` at `κ = 15, n = 256`**:
For `u ∈ {5, 7, 9}` (`ML-KEM-512 / 768 / 1024`), `MLKEMUnitaryGroup u 256 15` admits a complete
`QL.Stab.IsSeries 14 μ S φ` + `CentralSeries 14 S` + `Case true 1 14 S` (`stepError true 1 = 0`)
with exact `QL.Stab.widths 14 μ 1 1` strictly below `2^152 / 2^165 / 2^174`! -/
theorem mlkem_complete_unitary_series_bounds (u : ℕ) (hu : 1 ≤ u) :
    ∃ (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup u 256 15),
      Stab.IsSeries 14 μ (unitarySeries (MLKEMUnitaryRing u 256 15)) φ ∧
      Stab.CentralSeries 14 (unitarySeries (MLKEMUnitaryRing u 256 15)) ∧
      Stab.Case true 1 14 (unitarySeries (MLKEMUnitaryRing u 256 15)) ∧
      Stab.widths 14 μ 1 1 = (u * u * 128 + 1) ^ 12 * (u * u * 128 + u + 1) := by
  have : NeZero (2 * 128) := ⟨by norm_num⟩
  obtain ⟨μ, φ, -, hmid, hbot, hser, hcent, hcase⟩ :=
    mlkemUnitarySeries_exists u 128 15 hu (by omega) (by omega)
  refine ⟨μ, φ, hser, hcent, hcase, ?_⟩
  rw [Stab.widths, show (14 : ℕ) = 13 + 1 by rfl, Finset.prod_Ico_succ_top (by omega)]
  have hcongr : ∀ j ∈ Finset.Ico 1 13, μ j + 1 = u * u * 128 + 1 := by
    intro j hj
    have h1 := (Finset.mem_Ico.1 hj).1
    have h2 := (Finset.mem_Ico.1 hj).2
    rw [hmid j h1 (by omega)]
  rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Nat.card_Ico, hbot]

/-- Concrete `< 2^152 / 2^165 / 2^174` numerical widths for all three NIST FIPS 203 ML-KEM sets. -/
theorem mlkem_complete_unitary_series_concrete :
    (5 * 5 * 128 + 1) ^ 12 * (5 * 5 * 128 + 5 + 1) < 2 ^ 152 ∧
    (7 * 7 * 128 + 1) ^ 12 * (7 * 7 * 128 + 7 + 1) < 2 ^ 165 ∧
    (9 * 9 * 128 + 1) ^ 12 * (9 * 9 * 128 + 9 + 1) < 2 ^ 174 := by
  norm_num

end CompleteSeries

end QL.MLKEMn256
