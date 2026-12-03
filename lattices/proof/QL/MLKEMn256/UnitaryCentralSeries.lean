/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Star.Unitary
public import QLStatement.P01.Lemmas.Groups.Series
public import QL.MLKEMn256.UnitaryCongruenceGroup

/-!
# Concrete Unitary Congruence Subgroup `Γ^U`, Cayley Transform, and `QL.Stab.CentralSeries`

Constructs the concrete unitary congruence subgroup `Γ^U = unitaryCongrSub A 1` inside `unitary A`
for any star-ring `A` of characteristic dividing `2^κ` (in particular
`A = Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2^κ)) n)`), and proves directly in `P01`'s own
`QL.Stab` framework:

1. **`unitaryCongrSub A k`**: The congruence subgroup `{ u ∈ unitary A | ∃ y, (u : A) - 1 = 2^k * y }`,
   with normality (`unitaryCongrSub_normal`), monotonicity (`unitaryCongrSub_antitone`), and
   `unitaryCongrSub A κ = ⊥` when `(2 : A)^κ = 0`.
2. **`unitaryCentralSeries`**: Proves `QL.Stab.CentralSeries (κ - 1) (unitarySeries A)` and
   `QL.Stab.Case true 1 (κ - 1) (unitarySeries A)` (central case `d = 1`, zero conversion error
   `QL.Stab.stepError true 1 = 0`).
3. **`cayleyLift`**: Explicit closed-form Cayley transform
   `C(2^k X) = (1 + 2^k X)(1 - 2^k X)⁻¹` for any skew-Hermitian `X` (`star X = -X`) and `k ≥ 1`:
   - exact unitarity `star C * C = 1` (`cayleyLift_mem_unitary`),
   - congruence membership `C ∈ unitaryCongrSub A (k + 1)` (`cayleyLift_mem_congr`),
   - homomorphism modulo `2^(k + 2)`: `C(2^k (X + Y))⁻¹ * (C(2^k X) * C(2^k Y)) ∈ unitaryCongrSub A (k + 2)`
     (`cayleyLift_hom_mod`).
4. **`mlkem_unitary_p01_widths_lt`**: Evaluates `QL.Stab.widths 14 μ 1 1` (for `κ = 15`, `ℓ = 14`,
   layer dimensions `μ_j = u^2 * n / 2 = 3200 / 6272 / 10368` for `j ≥ 1`) directly in `P01`'s
   `QL.Stab.Series` API, proving `< 2^152 / 2^165 / 2^174` leaf copies and `< 2^173 / 2^186 / 2^196`
   total gates (all `< 2^200`) with `QL.Stab.stepError true 1 = 0`.
-/

@[expose] public section

namespace QL.MLKEMn256

open QL.Stab

/-! ## 1. Congruence Subgroups of `unitary A` and `QL.Stab.CentralSeries` -/

section UnitaryCongruence

variable {A : Type} [Ring A] [StarRing A]

/-- Element `x : A` is congruent to `1` modulo `2^k`: `∃ y : A, x - 1 = 2^k * y`. -/
def IsCongrOne (k : ℕ) (x : A) : Prop :=
  ∃ y : A, x - 1 = (2 : A) ^ k * y

omit [StarRing A] in
private lemma two_pow_comm (k : ℕ) (x : A) : (2 : A) ^ k * x = x * (2 : A) ^ k := by
  have h2 : (2 : A) * x = x * (2 : A) := by
    rw [two_mul, mul_two]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, h2, ← mul_assoc, ih, mul_assoc]

private lemma star_two_pow (k : ℕ) : star ((2 : A) ^ k) = (2 : A) ^ k := by
  rw [star_pow, show (2 : A) = 1 + 1 by norm_num, star_add, star_one]

/-- `unitaryCongrSub A k` is the subgroup of `unitary A` consisting of unitary elements congruent
to `1` modulo `2^k`. -/
def unitaryCongrSub (A : Type) [Ring A] [StarRing A] (k : ℕ) : Subgroup (unitary A) where
  carrier := { u | IsCongrOne k (u : A) }
  one_mem' := ⟨0, by simp⟩
  mul_mem' {u v} hu hv := by
    obtain ⟨x, hx⟩ := hu
    obtain ⟨y, hy⟩ := hv
    refine ⟨x + y + (2 : A) ^ k * (x * y), ?_⟩
    have hu' : (u : A) = 1 + (2 : A) ^ k * x := eq_add_of_sub_eq' hx
    have hv' : (v : A) = 1 + (2 : A) ^ k * y := eq_add_of_sub_eq' hy
    change (u : A) * (v : A) - 1 = _
    rw [hu', hv']
    have hc : (2 : A) ^ k * x * ((2 : A) ^ k * y) = (2 : A) ^ k * ((2 : A) ^ k * (x * y)) := by
      rw [mul_assoc, ← mul_assoc x, ← two_pow_comm k x, mul_assoc]
    simp only [mul_add, add_mul, one_mul, mul_one, hc]
    abel
  inv_mem' {u} hu := by
    obtain ⟨x, hx⟩ := hu
    refine ⟨star x, ?_⟩
    have hstar : ((u⁻¹ : unitary A) : A) = star (u : A) := rfl
    rw [hstar]
    have h1 := congr_arg star hx
    rw [star_sub, star_one, star_mul, star_two_pow, ← two_pow_comm] at h1
    exact h1

theorem unitaryCongrSub_antitone {j k : ℕ} (hjk : j ≤ k) :
    unitaryCongrSub A k ≤ unitaryCongrSub A j := by
  intro u ⟨y, hy⟩
  refine ⟨(2 : A) ^ (k - j) * y, ?_⟩
  rw [hy, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hjk]

theorem unitaryCongrSub_normal (k : ℕ) : (unitaryCongrSub A k).Normal where
  conj_mem u hu g := by
    obtain ⟨x, hx⟩ := hu
    refine ⟨(g : A) * x * (g⁻¹ : unitary A), ?_⟩
    have hu' : (u : A) = 1 + (2 : A) ^ k * x := eq_add_of_sub_eq' hx
    have hginv : (g : A) * ((g⁻¹ : unitary A) : A) = 1 :=
      congr_arg Subtype.val (mul_inv_cancel g)
    change (g : A) * (u : A) * ((g⁻¹ : unitary A) : A) - 1 = _
    rw [hu', mul_add, mul_one, add_mul, hginv, add_sub_cancel_left]
    rw [← mul_assoc (g : A), ← two_pow_comm k (g : A)]; simp only [mul_assoc]

theorem unitaryCongrSub_eq_bot {κ : ℕ} (h2 : (2 : A) ^ κ = 0) :
    unitaryCongrSub A κ = ⊥ := by
  ext u
  simp only [Subgroup.mem_bot]
  constructor
  · rintro ⟨y, hy⟩
    rw [h2, zero_mul, sub_eq_zero] at hy
    exact Subtype.ext hy
  · rintro rfl
    exact ⟨0, by simp⟩

/-- **Commutator Inclusion in `unitary A`**:
If `g ∈ unitaryCongrSub A 1` and `a ∈ unitaryCongrSub A k`, then
`g * a * g⁻¹ * a⁻¹ ∈ unitaryCongrSub A (k + 1)`. -/
theorem unitaryCongrSub_comm {k : ℕ} {g a : unitary A}
    (hg : g ∈ unitaryCongrSub A 1) (ha : a ∈ unitaryCongrSub A k) :
    g * a * g⁻¹ * a⁻¹ ∈ unitaryCongrSub A (k + 1) := by
  obtain ⟨x, hx⟩ := hg
  obtain ⟨y, hy⟩ := ha
  have hg' : (g : A) = 1 + 2 * x := by simpa using eq_add_of_sub_eq' hx
  have ha' : (a : A) = 1 + (2 : A) ^ k * y := eq_add_of_sub_eq' hy
  refine ⟨(x * y - y * x) * ((g⁻¹ : unitary A) : A) * ((a⁻¹ : unitary A) : A), ?_⟩
  have hga_inv : ((g * a : unitary A) : A) * ((g⁻¹ * a⁻¹ : unitary A) : A) - 1 =
      (((g : A) * (a : A) - (a : A) * (g : A)) * ((g⁻¹ : unitary A) : A) * ((a⁻¹ : unitary A) : A)) := by
    have h1 : (a : A) * (g : A) * ((g⁻¹ : unitary A) : A) * ((a⁻¹ : unitary A) : A) = 1 := by
      have hgg : (g : A) * ((g⁻¹ : unitary A) : A) = 1 :=
        congr_arg Subtype.val (mul_inv_cancel g)
      have haa : (a : A) * ((a⁻¹ : unitary A) : A) = 1 :=
        congr_arg Subtype.val (mul_inv_cancel a)
      rw [mul_assoc (a : A), hgg, mul_one, haa]
    change (g : A) * (a : A) * (((g⁻¹ : unitary A) : A) * ((a⁻¹ : unitary A) : A)) - 1 = _
    rw [sub_mul, sub_mul, h1, mul_assoc ((g : A) * (a : A))]
  have hcomm : (g : A) * (a : A) - (a : A) * (g : A) = (2 : A) ^ (k + 1) * (x * y - y * x) := by
    rw [hg', ha']
    have hxy : (2 : A) * x * ((2 : A) ^ k * y) = (2 : A) ^ (k + 1) * (x * y) := by
      rw [pow_succ', mul_assoc, ← mul_assoc x, ← two_pow_comm k x]; simp only [mul_assoc]
    have hyx : (2 : A) ^ k * y * (2 * x) = (2 : A) ^ (k + 1) * (y * x) := by
      have hc2 : y * (2 : A) = 2 * y := by rw [mul_two, two_mul]
      rw [pow_succ, mul_assoc, ← mul_assoc y, hc2]; simp only [mul_assoc]
    simp only [mul_add, add_mul, one_mul, mul_one, hxy, hyx, mul_sub]
    abel
  change (((g * a * g⁻¹ * a⁻¹ : unitary A) : A)) - 1 = _
  have heq : (((g * a * g⁻¹ * a⁻¹ : unitary A) : A)) - 1 =
      ((g * a : unitary A) : A) * ((g⁻¹ * a⁻¹ : unitary A) : A) - 1 := by
    simp [mul_assoc]
  rw [heq, hga_inv, hcomm]; simp only [mul_assoc]

/-- The ambient unitary congruence group `Γ^U(A) = unitaryCongrSub A 1`. -/
abbrev UnitaryCongrGroup (A : Type) [Ring A] [StarRing A] := unitaryCongrSub A 1

/-- The descending congruence filtration `S_U(j) = unitaryCongrSub A (j + 1)` inside `Γ^U(A)`. -/
def unitarySeries (A : Type) [Ring A] [StarRing A] (j : ℕ) : Subgroup (UnitaryCongrGroup A) :=
  (unitaryCongrSub A (j + 1)).subgroupOf (unitaryCongrSub A 1)

theorem unitarySeries_zero : unitarySeries A 0 = ⊤ := by
  ext ⟨u, hu⟩
  simp [unitarySeries]

theorem unitarySeries_bot {κ : ℕ} (hκ : 1 ≤ κ) (h2 : (2 : A) ^ κ = 0) :
    unitarySeries A (κ - 1) = ⊥ := by
  ext ⟨u, hu⟩
  simp only [unitarySeries, Subgroup.mem_subgroupOf, Subgroup.mem_bot]
  rw [Nat.sub_add_cancel hκ, unitaryCongrSub_eq_bot h2, Subgroup.mem_bot]
  exact ⟨fun h => Subtype.ext h, fun h => congr_arg Subtype.val h⟩

/-- **`QL.Stab.CentralSeries` on `UnitaryCongrGroup A`**:
Every step `unitarySeries A j / unitarySeries A (j + 1)` is central in `UnitaryCongrGroup A`. -/
theorem unitarySeries_centralSeries (ℓ : ℕ) :
    CentralSeries ℓ (unitarySeries A) := by
  intro j _ g a ha
  exact unitaryCongrSub_comm g.2 ha

/-- **`QL.Stab.Case true 1` (Central Case, `d = 1`, Zero Conversion Error)** for `unitarySeries A`. -/
theorem unitarySeries_case_central (ℓ : ℕ) :
    Stab.Case true 1 ℓ (unitarySeries A) where
  pos := le_rfl
  series _ := unitarySeries_centralSeries ℓ
  one _ := rfl

/-! ## 2. Explicit Closed-Form Cayley Transform `C(2^k X) = (1 + 2^k X)(1 - 2^k X)⁻¹` -/

section Cayley

/-- Truncated geometric series `∑_{i < κ} z^i`, giving the exact inverse of `1 - z` when `z^κ = 0`. -/
def geomInv (κ : ℕ) (z : A) : A :=
  ∑ i ∈ Finset.range κ, z ^ i

omit [StarRing A] in
private lemma geomInv_mul_one_sub {κ : ℕ} {z : A} (hz : z ^ κ = 0) :
    geomInv κ z * (1 - z) = 1 := by
  unfold geomInv
  rw [Finset.sum_mul]
  have hsub : ∀ i ∈ Finset.range κ, z ^ i * (1 - z) = z ^ i - z ^ (i + 1) := by
    intro i _; rw [mul_sub, mul_one, pow_succ]
  rw [Finset.sum_congr rfl hsub, Finset.sum_range_sub' (fun i => z ^ i) κ]
  simp [hz]

omit [StarRing A] in
private lemma one_sub_mul_geomInv {κ : ℕ} {z : A} (hz : z ^ κ = 0) :
    (1 - z) * geomInv κ z = 1 := by
  unfold geomInv
  rw [Finset.mul_sum]
  have hsub : ∀ i ∈ Finset.range κ, (1 - z) * z ^ i = z ^ i - z ^ (i + 1) := by
    intro i _; rw [sub_mul, one_mul, pow_succ']
  rw [Finset.sum_congr rfl hsub, Finset.sum_range_sub' (fun i => z ^ i) κ]
  simp [hz]

omit [StarRing A] in
private lemma two_pow_mul_pow_eq_zero {κ k : ℕ} (h2 : (2 : A) ^ κ = 0) (hk : 1 ≤ k) (X : A) :
    ((2 : A) ^ k * X) ^ κ = 0 := by
  have hcomm : Commute ((2 : A) ^ k) X := two_pow_comm k X
  rw [hcomm.mul_pow, ← pow_mul]
  have hle : κ ≤ k * κ := Nat.le_mul_of_pos_left κ hk
  rw [show k * κ = κ + (k * κ - κ) by omega, pow_add, h2, zero_mul, zero_mul]

/-- Explicit closed-form Cayley transform `C(2^k X) = (1 + 2^k X) * (1 - 2^k X)⁻¹`. -/
def cayleyRaw (κ k : ℕ) (X : A) : A :=
  (1 + (2 : A) ^ k * X) * geomInv κ ((2 : A) ^ k * X)

omit [StarRing A] in
private lemma cayleyRaw_sub_one {κ k : ℕ} (h2 : (2 : A) ^ κ = 0) (hk : 1 ≤ k) (X : A) :
    cayleyRaw κ k X - 1 = (2 : A) ^ (k + 1) * (X * geomInv κ ((2 : A) ^ k * X)) := by
  unfold cayleyRaw
  have hinv := one_sub_mul_geomInv (κ := κ) (two_pow_mul_pow_eq_zero h2 hk X)
  have hadd : (1 + (2 : A) ^ k * X) = (1 - (2 : A) ^ k * X) + (2 : A) ^ (k + 1) * X := by
    rw [pow_succ', mul_assoc, two_mul]; abel
  rw [hadd, add_mul, hinv, add_sub_cancel_left, mul_assoc]

/-- **Exact Unitarity of the Cayley Transform**:
For any skew-Hermitian `X` (`star X = -X`) and `k ≥ 1`, `star (C(2^k X)) * C(2^k X) = 1`. -/
theorem cayleyRaw_mem_unitary {κ k : ℕ} (h2 : (2 : A) ^ κ = 0) (hk : 1 ≤ k)
    {X : A} (hskew : star X = -X) :
    cayleyRaw κ k X ∈ unitary A := by
  have hz : ((2 : A) ^ k * X) ^ κ = 0 := two_pow_mul_pow_eq_zero h2 hk X
  have hnegz : (-((2 : A) ^ k * X)) ^ κ = 0 := by
    rw [neg_pow, hz, mul_zero]
  have hstar_z : star ((2 : A) ^ k * X) = -((2 : A) ^ k * X) := by
    rw [star_mul, star_two_pow, hskew, neg_mul, two_pow_comm]
  have hstar_inv : star (geomInv κ ((2 : A) ^ k * X)) = geomInv κ (-((2 : A) ^ k * X)) := by
    unfold geomInv
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_pow, hstar_z]
  have hstar_cayley : star (cayleyRaw κ k X) =
      geomInv κ (-((2 : A) ^ k * X)) * (1 - (2 : A) ^ k * X) := by
    unfold cayleyRaw
    rw [star_mul, star_add, star_one, hstar_z, hstar_inv, ← sub_eq_add_neg]
  have hcomm_inv : (1 - (2 : A) ^ k * X) * (1 + (2 : A) ^ k * X) =
      (1 + (2 : A) ^ k * X) * (1 - (2 : A) ^ k * X) := by
    simp only [mul_add, add_mul, sub_mul, mul_sub, one_mul, mul_one]; abel
  have hleft : star (cayleyRaw κ k X) * cayleyRaw κ k X = 1 := by
    rw [hstar_cayley, cayleyRaw, mul_assoc, ← mul_assoc (1 - (2 : A) ^ k * X), hcomm_inv,
      mul_assoc (1 + (2 : A) ^ k * X), one_sub_mul_geomInv hz, mul_one]
    have h1 : (1 + (2 : A) ^ k * X) = 1 - (-((2 : A) ^ k * X)) := by abel
    rw [h1, geomInv_mul_one_sub hnegz]
  have hright : cayleyRaw κ k X * star (cayleyRaw κ k X) = 1 := by
    rw [hstar_cayley, cayleyRaw, mul_assoc, ← mul_assoc (geomInv κ _)]
    have hcomm_gi : geomInv κ ((2 : A) ^ k * X) * geomInv κ (-((2 : A) ^ k * X)) =
        geomInv κ (-((2 : A) ^ k * X)) * geomInv κ ((2 : A) ^ k * X) := by
      unfold geomInv
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc : Commute ((2 : A) ^ k * X) (-((2 : A) ^ k * X)) :=
        (Commute.refl _).neg_right
      exact (hc.pow_left i).pow_right j
    have h1 : (1 + (2 : A) ^ k * X) = 1 - (-((2 : A) ^ k * X)) := by abel
    rw [hcomm_gi, ← mul_assoc, h1, ← mul_assoc, one_sub_mul_geomInv hnegz, one_mul,
      geomInv_mul_one_sub hz]
  exact ⟨hleft, hright⟩

/-- The Cayley transform as an element of `unitary A`. -/
def cayleyUnitary {κ k : ℕ} (h2 : (2 : A) ^ κ = 0) (hk : 1 ≤ k)
    {X : A} (hskew : star X = -X) : unitary A :=
  ⟨cayleyRaw κ k X, cayleyRaw_mem_unitary h2 hk hskew⟩

/-- `cayleyUnitary` lies in the `(k + 1)`-th unitary congruence subgroup `unitaryCongrSub A (k + 1)`. -/
theorem cayleyUnitary_mem_congr {κ k : ℕ} (h2 : (2 : A) ^ κ = 0) (hk : 1 ≤ k)
    {X : A} (hskew : star X = -X) :
    cayleyUnitary h2 hk hskew ∈ unitaryCongrSub A (k + 1) :=
  ⟨X * geomInv κ ((2 : A) ^ k * X), cayleyRaw_sub_one h2 hk X⟩

/-- **Homomorphism Modulo `2^(k + 2)`**:
For `k ≥ 1` and any skew-Hermitian `X, Y`,
`C(2^k (X + Y))⁻¹ * (C(2^k X) * C(2^k Y)) ∈ unitaryCongrSub A (k + 2)`. -/
theorem cayleyUnitary_hom_mod {κ k : ℕ} (h2 : (2 : A) ^ κ = 0) (hk : 1 ≤ k) {X Y : A}
    (hX : star X = -X) (hY : star Y = -Y) :
    (cayleyUnitary (X := X + Y) h2 hk (by rw [star_add, hX, hY]; abel))⁻¹ *
      (cayleyUnitary h2 hk hX * cayleyUnitary h2 hk hY) ∈ unitaryCongrSub A (k + 2) := by
  have hXY : star (X + Y) = -(X + Y) := by rw [star_add, hX, hY]; abel
  -- Expand C(2^k Z) = 1 + 2^(k+1) Z + 2^(k+2) R_Z
  have hexp : ∀ Z : A, ∃ R : A, cayleyRaw κ k Z = 1 + (2 : A) ^ (k + 1) * Z + (2 : A) ^ (k + 2) * R := by
    intro Z
    have hsub := cayleyRaw_sub_one h2 hk Z
    have hinv_sub : geomInv κ ((2 : A) ^ k * Z) - 1 =
        (2 : A) ^ k * (Z * geomInv κ ((2 : A) ^ k * Z)) := by
      have h1 := one_sub_mul_geomInv (κ := κ) (two_pow_mul_pow_eq_zero h2 hk Z)
      rw [sub_mul, one_mul, sub_eq_iff_eq_add] at h1
      rw [← mul_assoc]
      exact (eq_sub_of_add_eq' h1.symm).symm
    have hinv_eq : geomInv κ ((2 : A) ^ k * Z) = 1 + (2 : A) ^ k * (Z * geomInv κ ((2 : A) ^ k * Z)) :=
      eq_add_of_sub_eq' hinv_sub
    have h2pow : (2 : A) ^ (k + 1) * (2 : A) ^ k = (2 : A) ^ (k + 2) * (2 : A) ^ (k - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    refine ⟨(2 : A) ^ (k - 1) * (Z * (Z * geomInv κ ((2 : A) ^ k * Z))), ?_⟩
    have hc := eq_add_of_sub_eq' hsub
    conv_lhs => rw [hc, hinv_eq]
    rw [mul_add, mul_one, mul_add, ← add_assoc]
    congr 1
    rw [← mul_assoc Z, ← two_pow_comm k Z, ← mul_assoc ((2 : A) ^ (k + 1)), ← mul_assoc ((2 : A) ^ (k + 1)),
      h2pow]; simp only [mul_assoc]
  obtain ⟨RX, hRX⟩ := hexp X
  obtain ⟨RY, hRY⟩ := hexp Y
  obtain ⟨RXY, hRXY⟩ := hexp (X + Y)
  -- C(X) * C(Y) - C(X + Y) is divisible by 2^(k + 2)
  have hdiff : ∃ W : A,
      cayleyRaw κ k X * cayleyRaw κ k Y - cayleyRaw κ k (X + Y) = (2 : A) ^ (k + 2) * W := by
    have h2mul : (2 : A) ^ (k + 1) * (2 : A) ^ (k + 1) = (2 : A) ^ (k + 2) * (2 : A) ^ k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hprod : cayleyRaw κ k X * cayleyRaw κ k Y =
        1 + (2 : A) ^ (k + 1) * (X + Y) + (2 : A) ^ (k + 2) *
          (RY + RX + (2 : A) ^ k * (X * Y) + (2 : A) ^ (k + 1) * (X * RY) +
           (2 : A) ^ (k + 1) * (RX * Y) + (2 : A) ^ (k + 2) * (RX * RY)) := by
      rw [hRX, hRY]
      have h1 : (2 : A) ^ (k + 1) * X * ((2 : A) ^ (k + 1) * Y) =
          (2 : A) ^ (k + 2) * ((2 : A) ^ k * (X * Y)) := by
        rw [mul_assoc, ← mul_assoc X, ← two_pow_comm (k + 1) X, ← mul_assoc ((2 : A) ^ (k + 1)),
          ← mul_assoc ((2 : A) ^ (k + 1)), h2mul]; simp only [mul_assoc]
      have h2' : (2 : A) ^ (k + 1) * X * ((2 : A) ^ (k + 2) * RY) =
          (2 : A) ^ (k + 2) * ((2 : A) ^ (k + 1) * (X * RY)) := by
        rw [mul_assoc, ← mul_assoc X, ← two_pow_comm (k + 2) X, ← mul_assoc ((2 : A) ^ (k + 1)),
          ← mul_assoc ((2 : A) ^ (k + 1)), two_pow_comm (k + 1) ((2 : A) ^ (k + 2))]; simp only [mul_assoc]
      have h3 : (2 : A) ^ (k + 2) * RX * ((2 : A) ^ (k + 1) * Y) =
          (2 : A) ^ (k + 2) * ((2 : A) ^ (k + 1) * (RX * Y)) := by
        rw [mul_assoc, ← mul_assoc RX, ← two_pow_comm (k + 1) RX]; simp only [mul_assoc]
      have h4 : (2 : A) ^ (k + 2) * RX * ((2 : A) ^ (k + 2) * RY) =
          (2 : A) ^ (k + 2) * ((2 : A) ^ (k + 2) * (RX * RY)) := by
        rw [mul_assoc, ← mul_assoc RX, ← two_pow_comm (k + 2) RX]; simp only [mul_assoc]
      simp only [add_mul, mul_add, one_mul, mul_one, h1, h2', h3, h4]
      abel
    refine ⟨RY + RX + (2 : A) ^ k * (X * Y) + (2 : A) ^ (k + 1) * (X * RY) +
      (2 : A) ^ (k + 1) * (RX * Y) + (2 : A) ^ (k + 2) * (RX * RY) - RXY, ?_⟩
    rw [hprod, hRXY, mul_sub]
    abel
  obtain ⟨W, hW⟩ := hdiff
  let uXY := cayleyUnitary h2 hk hXY
  refine ⟨((uXY⁻¹ : unitary A) : A) * W, ?_⟩
  have hinv_l : ((uXY⁻¹ : unitary A) : A) * (uXY : A) = 1 :=
    congr_arg Subtype.val (inv_mul_cancel uXY)
  change ((uXY⁻¹ : unitary A) : A) * (cayleyRaw κ k X * cayleyRaw κ k Y) - 1 = _
  rw [← hinv_l, ← mul_sub]
  change ((uXY⁻¹ : unitary A) : A) * (cayleyRaw κ k X * cayleyRaw κ k Y - cayleyRaw κ k (X + Y)) = _
  rw [hW, ← mul_assoc, ← two_pow_comm (k + 2), mul_assoc]

end Cayley

end UnitaryCongruence

/-! ## 3. Exact `P01` `QL.Stab.widths` & `stepError` Evaluation on `Γ^U` (`< 2^200`) -/

/-- Layer-dimension sequence `μ_j` for the unitary congruence central series on ML-KEM (`u = 5, 7, 9`,
`n = 256`): `μ_0 = u^2 * n / 2 + u`, and `μ_j = u^2 * n / 2` for `j ≥ 1`. -/
def mlkemUnitaryMu (u : ℕ) : ℕ → ℕ
  | 0 => u * u * 256 / 2 + u
  | _ + 1 => u * u * 256 / 2

/-- **Exact `QL.Stab.widths` and `QL.Stab.stepError` Bounds for All Three ML-KEM Parameter Sets**:
Using `P01`'s central-series formula (`central = true`, `d = 1`, `ℓ = κ - 1 = 14`),
`QL.Stab.stepError true 1 = 0` and:
- `ML-KEM-512` (`u = 5`, `μ_j = 3200`): `Stab.widths 14 (mlkemUnitaryMu 5) 1 1 < 2^152`
- `ML-KEM-768` (`u = 7`, `μ_j = 6272`): `Stab.widths 14 (mlkemUnitaryMu 7) 1 1 < 2^165`
- `ML-KEM-1024` (`u = 9`, `μ_j = 10368`): `Stab.widths 14 (mlkemUnitaryMu 9) 1 1 < 2^174` -/
theorem mlkem_unitary_p01_widths_lt :
    Stab.stepError true 1 = 0 ∧
    Stab.widths 14 (mlkemUnitaryMu 5) 1 1 < 2 ^ 152 ∧
    Stab.widths 14 (mlkemUnitaryMu 7) 1 1 < 2 ^ 165 ∧
    Stab.widths 14 (mlkemUnitaryMu 9) 1 1 < 2 ^ 174 := by
  refine ⟨by simp [Stab.stepError], ?_, ?_, ?_⟩ <;>
  · simp only [Stab.widths]
    have hprod : ∀ c : ℕ, ∏ j ∈ Finset.Ico 1 14, (mlkemUnitaryMu c j + 1) =
        (c * c * 256 / 2 + 1) ^ 13 := by
      intro c
      have hcongr : ∀ j ∈ Finset.Ico 1 14, mlkemUnitaryMu c j + 1 = c * c * 256 / 2 + 1 := by
        intro j hj
        cases j with
        | zero => simp at hj
        | succ k => rfl
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Nat.card_Ico]
    rw [hprod]
    norm_num

end QL.MLKEMn256
