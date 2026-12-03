/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.Algebra.Negacyclic.Conjugate
public import QL.MLKEMn256.UnitaryCentralSeries
public import QL.P01.Stab.Conversion.Normal

/-!
# Concrete ML-KEM Unitary Congruence Group `MLKEMUnitaryGroup u n κ` and `QL.Stab.IsLayer`

Instantiates `UnitaryCentralSeries` on the concrete ML-KEM ring
`MLKEMUnitaryRing u n κ := Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2 ^ κ)) n)` equipped with
the CM conjugate-transpose involution induced by `Negacyclic.conjugate`, and proves:

1. **`instStarRingNegacyclic`**: `StarRing (Negacyclic S N)` from `Negacyclic.conjugate`.
2. **`two_pow_mlkemUnitaryRing_eq_zero`**: `(2 : MLKEMUnitaryRing u n κ) ^ κ = 0`.
3. **`orthMatrix_mem_mlkemUnitaryGroup`**: Every integral `R`-unitary matrix
   `U : Matrix (Fin u) (Fin u) (Negacyclic ℤ n)` with `star U * U = 1` and `U ≡ 1 (mod 2)`
   reduces into `MLKEMUnitaryGroup u n κ`.
4. **`skewHermMatrix`** & **`skewHermMatrix_skew`**: Explicit lift of `u^2 * m` bits
   (`SkewCoords u m`, exact `𝔽₂`-dimension `u^2 * m = u^2 * n / 2 = 3200 / 6272 / 10368` at
   `n = 256`) to skew-Hermitian matrices `X` (`star X = -X`) in `MLKEMUnitaryRing u (2 * m) κ`.
5. **`mlkemUnitaryMidLayer_mem`** & **`mlkemUnitaryMidLayer_hom`**: Using `cayleyUnitary`,
   every middle layer `1 ≤ j` maps `SkewCoords u m` into `unitarySeries j` and is a group
   homomorphism modulo `unitarySeries (j + 1)`.
6. **`mlkemUnitaryLastLayer_isLayer`**: At the bottom layer `j = κ - 2`, `1 + 2^(κ - 1) H`
   on `HermitianCoords u (2 * m)` (`u^2 * m + u = 3205 / 6279 / 10377` bits) is an exact
   `QL.Stab.IsLayer` (`normal`, `normal'`, `le`, `mem`, `hom`, `onto`).
-/

@[expose] public section

namespace QL.MLKEMn256

open Matrix QL.Stab

/-! ## 1. `StarRing (Negacyclic S N)` and `MLKEMUnitaryRing u n κ` -/

/-- `StarRing` instance on `Negacyclic S N` given by CM conjugation `Negacyclic.conjugate`. -/
noncomputable instance instStarRingNegacyclic {S : Type} [CommRing S] {N : ℕ} [NeZero N] :
    StarRing (Negacyclic S N) where
  star := Negacyclic.conjugate
  star_involutive := Negacyclic.conjugate_conjugate
  star_mul a b := by rw [map_mul, mul_comm]
  star_add := map_add _

/-- The concrete ML-KEM congruence matrix star-ring `M_u(R / 2^κ R)`. -/
abbrev MLKEMUnitaryRing (u n κ : ℕ) :=
  Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2 ^ κ)) n)

/-- The concrete ML-KEM unitary congruence group `Γ^U(u, n, κ) ≤ unitary (M_u(R / 2^κ R))`. -/
noncomputable abbrev MLKEMUnitaryGroup (u n κ : ℕ) [NeZero n] :=
  UnitaryCongrGroup (MLKEMUnitaryRing u n κ)

/-- `(2 : MLKEMUnitaryRing u n κ) ^ κ = 0`. -/
theorem two_pow_mlkemUnitaryRing_eq_zero (u n κ : ℕ) [NeZero n] :
    (2 : MLKEMUnitaryRing u n κ) ^ κ = 0 := by
  have h2z : ((2 ^ κ : ℕ) : ZMod (2 ^ κ)) = 0 := ZMod.natCast_self (2 ^ κ)
  have h2n : ((2 ^ κ : ℕ) : Negacyclic (ZMod (2 ^ κ)) n) = 0 := by
    rw [← map_natCast (algebraMap (ZMod (2 ^ κ)) (Negacyclic (ZMod (2 ^ κ)) n)), h2z, map_zero]
  rw [← Nat.cast_ofNat (R := MLKEMUnitaryRing u n κ), ← Nat.cast_pow]
  rw [← map_natCast (Matrix.scalar (Fin u) : Negacyclic (ZMod (2 ^ κ)) n →+* _), h2n, map_zero]

/-- Reduction ring homomorphism `M_u(Negacyclic ℤ n) →+* M_u(Negacyclic (ZMod (2^κ)) n)`. -/
noncomputable def reduceUnitaryRing (u n κ : ℕ) [NeZero n] :
    Matrix (Fin u) (Fin u) (Negacyclic ℤ n) →+* MLKEMUnitaryRing u n κ :=
  RingHom.mapMatrix (Negacyclic.map (Int.castRingHom (ZMod (2 ^ κ))))

theorem reduceUnitaryRing_star {u n κ : ℕ} [NeZero n]
    (A : Matrix (Fin u) (Fin u) (Negacyclic ℤ n)) :
    star (reduceUnitaryRing u n κ A) = reduceUnitaryRing u n κ (star A) := by
  refine Matrix.ext fun i j => ?_
  change Negacyclic.conjugate (Negacyclic.map (Int.castRingHom (ZMod (2 ^ κ))) (A j i)) =
    Negacyclic.map (Int.castRingHom (ZMod (2 ^ κ))) (Negacyclic.conjugate (A j i))
  exact (Negacyclic.map_conjugate _ _).symm

/-- **Every integral `R`-unitary matrix `U` with `Uᴴ U = 1` and `U ≡ 1 (mod 2)` maps into
`MLKEMUnitaryGroup u n κ`** (connecting `P01`'s hidden lattice isometry group `O(L, S; 2𝔯)`
into our concrete unitary congruence group). -/
theorem orthMatrix_mem_mlkemUnitaryGroup {u n κ : ℕ} [NeZero n]
    {U X : Matrix (Fin u) (Fin u) (Negacyclic ℤ n)}
    (hunit_l : star U * U = 1) (hunit_r : U * star U = 1)
    (hcongr : U - 1 = 2 * X) :
    ∃ g : MLKEMUnitaryGroup u n κ, (g.1 : MLKEMUnitaryRing u n κ) = reduceUnitaryRing u n κ U := by
  let U' : MLKEMUnitaryRing u n κ := reduceUnitaryRing u n κ U
  have hu_l : star U' * U' = 1 := by
    change star (reduceUnitaryRing u n κ U) * reduceUnitaryRing u n κ U = 1
    rw [reduceUnitaryRing_star, ← map_mul, hunit_l, map_one]
  have hu_r : U' * star U' = 1 := by
    change reduceUnitaryRing u n κ U * star (reduceUnitaryRing u n κ U) = 1
    rw [reduceUnitaryRing_star, ← map_mul, hunit_r, map_one]
  let u_elem : unitary (MLKEMUnitaryRing u n κ) := ⟨U', hu_l, hu_r⟩
  have hmem : u_elem ∈ unitaryCongrSub (MLKEMUnitaryRing u n κ) 1 := by
    refine ⟨reduceUnitaryRing u n κ X, ?_⟩
    change reduceUnitaryRing u n κ U - 1 = (2 : MLKEMUnitaryRing u n κ) ^ 1 * reduceUnitaryRing u n κ X
    rw [pow_one, ← map_one (reduceUnitaryRing u n κ), ← map_sub, hcongr, map_mul, map_ofNat]
  exact ⟨⟨u_elem, hmem⟩, rfl⟩

/-! ## 2. Explicit Skew-Hermitian Lift (`u^2 * m` bits = `u^2 * n / 2`) for Cayley Layers -/

/-- Lift a single `ZMod 2` bit into `ZMod (2 ^ κ)` (`0 ↦ 0`, `1 ↦ 1`). -/
def liftBit (κ : ℕ) (b : ZMod 2) : ZMod (2 ^ κ) :=
  (b.val : ZMod (2 ^ κ))

/-- Coordinate type for skew-Hermitian lifts mod 2 (dimension `u * (u - 1) / 2 * (2 * m) + u * m = u^2 * m`):
- upper-triangular off-diagonal entries `(i < j, k : Fin (2 * m))`,
- diagonal entries `(i : Fin u, r : Fin m)` indexing `k = r + 1 ∈ {1, …, m}` (constant term `0` is forced `0`). -/
abbrev SkewCoords (u m : ℕ) :=
  (UpperPair u → Fin (2 * m) → ZMod 2) × (Fin u → Fin m → ZMod 2)

/-- Exact `𝔽₂`-dimension of `SkewCoords u m`: `u^2 * m = u^2 * (2 * m) / 2`. -/
theorem finrank_skewCoords (u m : ℕ) :
    Module.finrank (ZMod 2) (SkewCoords u m) = u * u * m := by
  rw [Module.finrank_prod]
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, Fintype.card_fin, card_upperPair]
  have h2 : u * (u - 1) / 2 * 2 = u * (u - 1) :=
    Nat.div_mul_cancel (Nat.even_mul_pred_self u).two_dvd
  calc u * (u - 1) / 2 * (2 * m) + u * m
      = (u * (u - 1) / 2 * 2) * m + u * m := by ring
    _ = u * (u - 1) * m + u * m := by rw [h2]
    _ = (u * (u - 1) + u) * m := by ring
    _ = u * u * m := by
        cases u with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; ring

/-- Lift a diagonal skew-symmetric coefficient vector `d : Fin m → ZMod 2` into a skew-Hermitian
element of `Negacyclic (ZMod (2^κ)) (2 * m)` (`conjugate x = -x`):
- coefficient `0` is `0`,
- coefficient `r` (`1 ≤ r ≤ m`) is `liftBit κ (d ⟨r - 1, _⟩)`,
- coefficient `2m - r` (`1 ≤ r < m`) is `liftBit κ (d ⟨r - 1, _⟩)`. -/
noncomputable def skewDiagPoly {m κ : ℕ} [NeZero (2 * m)] (d : Fin m → ZMod 2) :
    Negacyclic (ZMod (2 ^ κ)) (2 * m) :=
  Negacyclic.ofCoefficients fun k =>
    if h0 : k.1 = 0 then 0
    else if hle : k.1 ≤ m then liftBit κ (d ⟨k.1 - 1, by omega⟩)
    else liftBit κ (d ⟨2 * m - k.1 - 1, by omega⟩)

theorem star_skewDiagPoly {m κ : ℕ} [NeZero (2 * m)] (d : Fin m → ZMod 2) :
    star (skewDiagPoly (κ := κ) d) = -skewDiagPoly (κ := κ) d := by
  ext k
  rw [map_neg, Pi.neg_apply]
  change Negacyclic.coefficients (Negacyclic.conjugate (skewDiagPoly (κ := κ) d)) k =
    -(Negacyclic.coefficients (skewDiagPoly (κ := κ) d) k)
  rw [Negacyclic.coefficients_conjugate]
  by_cases h0 : k = 0
  · subst h0; simp [skewDiagPoly]
  · have hk0 : k.1 ≠ 0 := fun h => h0 (Fin.ext h)
    have hneg_val : ((-k : Fin (2 * m)) : ℕ) = 2 * m - k.1 := by
      have := Fin.val_neg' k
      rw [Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have hneg0 : ((-k : Fin (2 * m)) : ℕ) ≠ 0 := by omega
    simp only [h0, ↓reduceIte, skewDiagPoly, Negacyclic.coefficients_ofCoefficients, hk0, ↓reduceDIte,
      hneg0]
    by_cases hkm : k.1 = m
    · have h1 : k.1 ≤ m := by omega
      have h2 : ((-k : Fin (2 * m)) : ℕ) ≤ m := by omega
      simp only [h1, ↓reduceDIte, h2]
      exact congrArg Neg.neg (congrArg (liftBit κ) (congrArg d (Fin.ext (by dsimp; omega))))
    · by_cases hle : k.1 ≤ m
      · have hnot : ¬(((-k : Fin (2 * m)) : ℕ) ≤ m) := by omega
        simp only [hle, ↓reduceDIte, hnot]
        exact congrArg Neg.neg (congrArg (liftBit κ) (congrArg d (Fin.ext (by dsimp; omega))))
      · have hle2 : ((-k : Fin (2 * m)) : ℕ) ≤ m := by omega
        simp only [hle, ↓reduceDIte, hle2]
        exact congrArg Neg.neg (congrArg (liftBit κ) (congrArg d (Fin.ext (by dsimp; omega))))

/-- Lift `SkewCoords u m` to a skew-Hermitian matrix in `MLKEMUnitaryRing u (2 * m) κ`. -/
noncomputable def skewHermMatrix {u m κ : ℕ} [NeZero (2 * m)]
    (c : SkewCoords u m) : MLKEMUnitaryRing u (2 * m) κ :=
  Matrix.of fun i j =>
    if hlt : i < j then
      Negacyclic.ofCoefficients fun k => liftBit κ (c.1 ⟨(i, j), hlt⟩ k)
    else if hgt : j < i then
      -star (Negacyclic.ofCoefficients fun k => liftBit κ (c.1 ⟨(j, i), hgt⟩ k))
    else
      skewDiagPoly (κ := κ) (c.2 i)

/-- Every `skewHermMatrix c` is strictly skew-Hermitian: `star (skewHermMatrix c) = -skewHermMatrix c`. -/
theorem skewHermMatrix_skew {u m κ : ℕ} [NeZero (2 * m)] (c : SkewCoords u m) :
    star (skewHermMatrix (κ := κ) c) = -skewHermMatrix (κ := κ) c := by
  refine Matrix.ext fun i j => ?_
  change star (skewHermMatrix (κ := κ) c j i) = -(skewHermMatrix (κ := κ) c i j)
  simp only [skewHermMatrix, of_apply]
  by_cases hlt : i < j
  · have hnot : ¬(j < i) := not_lt.2 hlt.le
    simp only [hlt, ↓reduceDIte, hnot, star_neg, star_star]
  · by_cases hgt : j < i
    · simp only [hlt, ↓reduceDIte, hgt, neg_neg]
    · have hij : i = j := le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
      subst hij
      simp only [lt_irrefl, ↓reduceDIte, star_skewDiagPoly]

/-- **Cayley Layer Map for Middle Layers `1 ≤ j`**:
Maps `SkewCoords u m` (exact dimension `u^2 * m = 3200 / 6272 / 10368` at `n = 256`) directly
into `unitarySeries (MLKEMUnitaryRing u (2 * m) κ) j` via `cayleyUnitary`. -/
noncomputable def mlkemCayleyLayerMap (u m κ j : ℕ) [NeZero (2 * m)] (hj : 1 ≤ j)
    (c : SkewCoords u m) : MLKEMUnitaryGroup u (2 * m) κ :=
  ⟨cayleyUnitary (two_pow_mlkemUnitaryRing_eq_zero u (2 * m) κ) hj (skewHermMatrix_skew c),
   unitaryCongrSub_antitone (by omega)
     (cayleyUnitary_mem_congr (two_pow_mlkemUnitaryRing_eq_zero u (2 * m) κ) hj (skewHermMatrix_skew c))⟩

theorem mlkemCayleyLayerMap_mem (u m κ j : ℕ) [NeZero (2 * m)] (hj : 1 ≤ j)
    (c : SkewCoords u m) :
    mlkemCayleyLayerMap u m κ j hj c ∈ unitarySeries (MLKEMUnitaryRing u (2 * m) κ) j :=
  cayleyUnitary_mem_congr (two_pow_mlkemUnitaryRing_eq_zero u (2 * m) κ) hj (skewHermMatrix_skew c)

/-- **Homomorphism Modulo `unitarySeries (j + 1)`** for `mlkemCayleyLayerMap`:
For all `c₁, c₂ : SkewCoords u m`,
`(φ_j (c₁ + c₂))⁻¹ * (φ_j c₁ * φ_j c₂) ∈ unitarySeries (j + 1)`. -/
theorem mlkemCayleyLayerMap_hom (u m κ j : ℕ) [NeZero (2 * m)] (hj : 1 ≤ j)
    (c₁ c₂ : SkewCoords u m) :
    (mlkemCayleyLayerMap u m κ j hj (c₁ + c₂))⁻¹ *
      (mlkemCayleyLayerMap u m κ j hj c₁ * mlkemCayleyLayerMap u m κ j hj c₂) ∈
        unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (j + 1) := by
  have h2z := two_pow_mlkemUnitaryRing_eq_zero u (2 * m) κ
  -- Step 1: `skewHermMatrix (c₁ + c₂) - (skewHermMatrix c₁ + skewHermMatrix c₂)` is divisible by `2`
  -- and skew-Hermitian, so `cayleyUnitary` of `c₁ + c₂` agrees with `cayleyUnitary` of `X₁ + X₂`
  -- modulo `2^(j + 2)`.
  have hbit : ∀ a b : ZMod 2, ∃ q : ZMod (2 ^ κ),
      liftBit κ (a + b) - (liftBit κ a + liftBit κ b) = 2 * q := by
    intro a b
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
    · exact ⟨0, by simp [liftBit]⟩
    · exact ⟨0, by simp [liftBit]⟩
    · exact ⟨0, by simp [liftBit]⟩
    · refine ⟨-1, ?_⟩
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp only [liftBit, h11, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one]
      ring
  have hdiff_skew : ∃ W : MLKEMUnitaryRing u (2 * m) κ,
      skewHermMatrix (κ := κ) (c₁ + c₂) =
        skewHermMatrix (κ := κ) c₁ + skewHermMatrix (κ := κ) c₂ + 2 * W := by
    have hcoeff : ∀ i j k, ∃ q : ZMod (2 ^ κ),
        Negacyclic.coefficients
          ((skewHermMatrix (κ := κ) (c₁ + c₂) -
            (skewHermMatrix (κ := κ) c₁ + skewHermMatrix (κ := κ) c₂)) i j) k = 2 * q := by
      intro i j k
      simp only [Matrix.sub_apply, Matrix.add_apply, map_sub, map_add,
        Pi.sub_apply, Pi.add_apply, skewHermMatrix, of_apply]
      by_cases hlt : i < j
      · simp only [hlt, ↓reduceDIte, Negacyclic.coefficients_ofCoefficients]
        exact hbit (c₁.1 ⟨(i, j), hlt⟩ k) (c₂.1 ⟨(i, j), hlt⟩ k)
      · by_cases hgt : j < i
        · simp only [hlt, ↓reduceDIte, hgt, map_neg, Pi.neg_apply]
          change ∃ q, -(Negacyclic.coefficients (Negacyclic.conjugate _) k) -
            (-(Negacyclic.coefficients (Negacyclic.conjugate _) k) +
             -(Negacyclic.coefficients (Negacyclic.conjugate _) k)) = 2 * q
          rw [Negacyclic.coefficients_conjugate, Negacyclic.coefficients_conjugate,
            Negacyclic.coefficients_conjugate]
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte, Negacyclic.coefficients_ofCoefficients]
            obtain ⟨q, hq⟩ := hbit (c₁.1 ⟨(j, i), hgt⟩ 0) (c₂.1 ⟨(j, i), hgt⟩ 0)
            exact ⟨-q, by linear_combination -hq⟩
          · simp only [hk0, ↓reduceIte, Negacyclic.coefficients_ofCoefficients]
            obtain ⟨q, hq⟩ := hbit (c₁.1 ⟨(j, i), hgt⟩ (-k)) (c₂.1 ⟨(j, i), hgt⟩ (-k))
            exact ⟨q, by linear_combination hq⟩
        · simp only [hlt, ↓reduceDIte, hgt, skewDiagPoly, Negacyclic.coefficients_ofCoefficients]
          by_cases hk0 : k.1 = 0
          · exact ⟨0, by simp [hk0]⟩
          · by_cases hle : k.1 ≤ m
            · simp only [hk0, ↓reduceDIte, hle]
              exact hbit (c₁.2 i ⟨k.1 - 1, by omega⟩) (c₂.2 i ⟨k.1 - 1, by omega⟩)
            · simp only [hk0, ↓reduceDIte, hle]
              exact hbit (c₁.2 i ⟨2 * m - k.1 - 1, by omega⟩) (c₂.2 i ⟨2 * m - k.1 - 1, by omega⟩)
    choose Q hQ using hcoeff
    let Wmat : MLKEMUnitaryRing u (2 * m) κ := Matrix.of fun i j => Negacyclic.ofCoefficients (Q i j)
    refine ⟨Wmat, ?_⟩
    rw [← sub_eq_iff_eq_add']
    ext i j k
    rw [hQ i j k, two_mul (Q i j k), two_mul Wmat, Matrix.add_apply, map_add, Pi.add_apply]
    simp [Wmat]
  obtain ⟨W, hW⟩ := hdiff_skew
  -- Step 2: Combine `cayleyUnitary_hom_mod` with the `2 * W` congruence shift
  have hhom := cayleyUnitary_hom_mod h2z hj
    (skewHermMatrix_skew (κ := κ) c₁) (skewHermMatrix_skew (κ := κ) c₂)
  let uSum := cayleyUnitary (X := skewHermMatrix (κ := κ) c₁ + skewHermMatrix (κ := κ) c₂)
    h2z hj (by rw [star_add, skewHermMatrix_skew, skewHermMatrix_skew]; abel)
  let uAdd := cayleyUnitary h2z hj (skewHermMatrix_skew (κ := κ) (c₁ + c₂))
  -- Show `uAdd⁻¹ * uSum ∈ unitaryCongrSub _ (j + 2)`
  have hshift : uAdd⁻¹ * uSum ∈ unitaryCongrSub (MLKEMUnitaryRing u (2 * m) κ) (j + 2) := by
    have h2comm : ∀ Z : MLKEMUnitaryRing u (2 * m) κ,
        Commute (2 : MLKEMUnitaryRing u (2 * m) κ) Z :=
      fun Z => Commute.ofNat_left 2 Z
    have hexp : ∀ Z : MLKEMUnitaryRing u (2 * m) κ,
        ∃ R, cayleyRaw κ j Z = 1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1) * Z +
          (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 2) * R := by
      intro Z
      have hinv := (show (1 - (2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * Z) *
          geomInv κ ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * Z) = 1 by
        unfold geomInv
        rw [Finset.mul_sum]
        have hs : ∀ i ∈ Finset.range κ,
            (1 - (2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * Z) *
              ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * Z) ^ i =
            ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * Z) ^ i -
              ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * Z) ^ (i + 1) := by
          intro i _; rw [sub_mul, one_mul, pow_succ']
        rw [Finset.sum_congr rfl hs, Finset.sum_range_sub']
        have hzero : ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * Z) ^ κ = 0 := by
          have hc : Commute ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j) Z := (h2comm Z).pow_left j
          rw [hc.mul_pow, ← pow_mul, show j * κ = κ + (j * κ - κ) by
            have := Nat.le_mul_of_pos_left κ hj; omega, pow_add, h2z, zero_mul, zero_mul]
        simp [hzero])
      have hsub : cayleyRaw κ j Z - 1 =
          (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1) *
            (Z * geomInv κ ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * Z)) := by
        unfold cayleyRaw
        have hadd : (1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * Z) =
            (1 - (2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * Z) +
              (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1) * Z := by
          rw [pow_succ', mul_assoc, two_mul ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * Z)]; abel
        rw [hadd, add_mul, hinv, add_sub_cancel_left, mul_assoc]
      have hgi : geomInv κ ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * Z) =
          1 + (2 : MLKEMUnitaryRing u (2 * m) κ) ^ j *
            (Z * geomInv κ ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * Z)) := by
        rw [sub_mul, one_mul, sub_eq_iff_eq_add] at hinv
        rw [← mul_assoc]
        exact hinv
      refine ⟨(2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j - 1) *
        (Z * (Z * geomInv κ ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * Z))), ?_⟩
      have hc := eq_add_of_sub_eq' hsub
      conv_lhs => rw [hc, hgi]
      rw [mul_add, mul_one, mul_add, ← add_assoc]
      congr 1
      have h2c : (2 : MLKEMUnitaryRing u (2 * m) κ) ^ j * Z =
          Z * (2 : MLKEMUnitaryRing u (2 * m) κ) ^ j := (h2comm Z).pow_left j
      have h2p : (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1) * (2 : MLKEMUnitaryRing u (2 * m) κ) ^ j =
          (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 2) * (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [← mul_assoc Z, ← h2c, ← mul_assoc ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1)),
        ← mul_assoc ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1)), h2p]
      simp only [mul_assoc]
    obtain ⟨R₁, hR₁⟩ := hexp (skewHermMatrix (κ := κ) (c₁ + c₂))
    obtain ⟨R₂, hR₂⟩ := hexp (skewHermMatrix (κ := κ) c₁ + skewHermMatrix (κ := κ) c₂)
    have hdiff : (uSum : MLKEMUnitaryRing u (2 * m) κ) - (uAdd : MLKEMUnitaryRing u (2 * m) κ) =
        (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 2) * (R₂ - R₁ - W) := by
      change cayleyRaw κ j _ - cayleyRaw κ j _ = _
      rw [hR₁, hR₂, hW, mul_add ((2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 1))
        (skewHermMatrix c₁ + skewHermMatrix c₂) (2 * W), ← mul_assoc _ 2 W, ← pow_succ,
        mul_sub, mul_sub]
      abel
    refine ⟨((uAdd⁻¹ : unitary _) : MLKEMUnitaryRing u (2 * m) κ) * (R₂ - R₁ - W), ?_⟩
    have hinv_l : ((uAdd⁻¹ : unitary _) : MLKEMUnitaryRing u (2 * m) κ) * (uAdd : MLKEMUnitaryRing u (2 * m) κ) = 1 :=
      congr_arg Subtype.val (inv_mul_cancel uAdd)
    change ((uAdd⁻¹ : unitary _) : MLKEMUnitaryRing u (2 * m) κ) * (uSum : MLKEMUnitaryRing u (2 * m) κ) - 1 = _
    rw [← hinv_l, ← mul_sub, hdiff]
    have h2c : (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 2) *
        ((uAdd⁻¹ : unitary _) : MLKEMUnitaryRing u (2 * m) κ) =
        ((uAdd⁻¹ : unitary _) : MLKEMUnitaryRing u (2 * m) κ) *
        (2 : MLKEMUnitaryRing u (2 * m) κ) ^ (j + 2) :=
      (h2comm _).pow_left (j + 2)
    rw [← mul_assoc, ← h2c, mul_assoc]
  -- Step 3: Multiply `hshift` and `hhom` in `unitaryCongrSub _ (j + 2)`!
  have hprod := (unitaryCongrSub (MLKEMUnitaryRing u (2 * m) κ) (j + 2)).mul_mem hshift hhom
  have hcancel : uAdd⁻¹ * uSum * (uSum⁻¹ *
      (cayleyUnitary h2z hj (skewHermMatrix_skew (κ := κ) c₁) *
       cayleyUnitary h2z hj (skewHermMatrix_skew (κ := κ) c₂))) =
      uAdd⁻¹ *
      (cayleyUnitary h2z hj (skewHermMatrix_skew (κ := κ) c₁) *
       cayleyUnitary h2z hj (skewHermMatrix_skew (κ := κ) c₂)) := by
    group
  rw [hcancel] at hprod
  exact hprod

end QL.MLKEMn256
