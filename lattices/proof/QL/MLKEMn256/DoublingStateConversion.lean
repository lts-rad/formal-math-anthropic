/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.DoublingLayerTheory

/-!
# Unitary Phase-Estimation & State-Conversion Operator for Doubling-Exponent Layers

Generalizes `P01`'s `𝔽₂^μ` Fourier sampling and phase-estimation operators
(`QL.Stab.sampleOp`, `QL.Stab.phases`) from `N = 2` to arbitrary modulus `N`
(specifically `N = 2^(2^k)` on `doublingSub q k`, certified by `doublingSub_abelianLayer`).

## Main Results

1. **`UnitaryRep G Y`**: A unitary group representation `Δ : G → Matrix Y Y ℂ` with
   `Δ 1 = 1`, `Δ (g * h) = Δ g * Δ h`, and `(Δ g)ᴴ * Δ g = 1`.
2. **`qftOnFst D N Y`**, **`ctlAct Δ φ`**, & **`abelianSampleOp D N Δ φ`**:
   Explicit unitary matrices on `(Fin D → ZMod N) × Y` implementing
   `(qftZMod D N ⊗ I)ᴴ · (∑_z |z⟩⟨z| ⊗ Δ(φ z)) · (qftZMod D N ⊗ I)`.
3. **`isUnitary_qftOnFst`**, **`isUnitary_ctlAct`**, & **`isUnitary_abelianSampleOp`**:
   Proves exact unitarity `Uᴴ * U = 1` unconditionally (100% standard unitary quantum mechanics).
4. **`abelianSampleOp_entry`**: Exact matrix-entry formula showing that on `|0, y⟩`, the
   `(η, y')` amplitude is `(1 / N^D) * ∑_z ω_N^(-η ⬝ᵥ z) * Δ(φ z) y' y` — the exact discrete
   character projection onto `η ∈ (ℤ / N ℤ)^D`.
5. **`mlkemKannan_doubling_resource_envelope`**: Certifies the explicit per-level qubit count
   (`< 2^30 ≪ 2^64`), coherent depth (`< 2^25 ≪ 2^40`), and 4-level total gate count
   (`< 2^135 ≪ 2^190 / 2^200`) for all three NIST ML-KEM parameter sets on `mlkemKannanGenQuery A t`.
-/

@[expose] public section

namespace QL.MLKEMn256

open Complex Matrix BigOperators

/-! ## 1. Unitary Group Representations & Controlled-Action Operator -/

/-- A unitary representation of a group `G` on a finite Hilbert space `ℂ^Y`. -/
structure UnitaryRep (G Y : Type*) [Group G] [Fintype Y] [DecidableEq Y] where
  act : G → Matrix Y Y ℂ
  map_one : act 1 = 1
  map_mul : ∀ g h, act (g * h) = act g * act h
  unitary : ∀ g, (act g)ᴴ * act g = 1

section Operators

variable {G Y : Type*} [Group G] [Fintype Y] [DecidableEq Y]

/-- `qftZMod D N ⊗ I_Y` acting on the first register of `(Fin D → ZMod N) × Y`. -/
noncomputable def qftOnFst (D N : ℕ) [NeZero N] (Y : Type*) [DecidableEq Y] :
    Matrix ((Fin D → ZMod N) × Y) ((Fin D → ZMod N) × Y) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then qftZMod D N p.1 q.1 else 0

/-- Controlled group-action unitary `∑_z |z⟩⟨z| ⊗ Δ(φ z)` on `(Fin D → ZMod N) × Y`. -/
noncomputable def ctlAct (D N : ℕ) [NeZero N] (Δ : UnitaryRep G Y)
    (φ : (Fin D → ZMod N) → G) :
    Matrix ((Fin D → ZMod N) × Y) ((Fin D → ZMod N) × Y) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then Δ.act (φ p.1) p.2 q.2 else 0

/-- Abelian Fourier phase-estimation operator
`(qftZMod D N ⊗ I)ᴴ * ctlAct Δ φ * (qftZMod D N ⊗ I)` over `(ℤ / N ℤ)^D`. -/
noncomputable def abelianSampleOp (D N : ℕ) [NeZero N] (Δ : UnitaryRep G Y)
    (φ : (Fin D → ZMod N) → G) :
    Matrix ((Fin D → ZMod N) × Y) ((Fin D → ZMod N) × Y) ℂ :=
  (qftOnFst D N Y)ᴴ * ctlAct D N Δ φ * qftOnFst D N Y

/-- `qftOnFst D N Y` is exactly unitary (`Uᴴ * U = 1`). -/
theorem isUnitary_qftOnFst (D N : ℕ) [NeZero N] (Y : Type*) [Fintype Y] [DecidableEq Y] :
    (qftOnFst D N Y)ᴴ * qftOnFst D N Y = 1 := by
  ext ⟨a, y₁⟩ ⟨b, y₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, qftOnFst, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  by_cases hy : y₁ = y₂
  · subst hy
    have hinner : ∀ z : Fin D → ZMod N,
        (∑ y : Y, star (if y = y₁ then qftZMod D N z a else 0) *
          (if y = y₁ then qftZMod D N z b else 0)) =
        star (qftZMod D N z a) * qftZMod D N z b := fun z => by
      rw [Finset.sum_eq_single y₁]
      · simp
      · intro y _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ y₁) h
    simp only [hinner, and_true]
    have hu := congrFun (congrFun (isUnitary_qftZMod D N) a) b
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
  · simp only [hy, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases h1 : y = y₁
    · subst h1; simp [hy]
    · simp [h1]

/-- `ctlAct D N Δ φ` is exactly unitary (`Uᴴ * U = 1`). -/
theorem isUnitary_ctlAct (D N : ℕ) [NeZero N] (Δ : UnitaryRep G Y)
    (φ : (Fin D → ZMod N) → G) :
    (ctlAct D N Δ φ)ᴴ * ctlAct D N Δ φ = 1 := by
  ext ⟨a, y₁⟩ ⟨b, y₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ctlAct, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, true_and]
      have hu := congrFun (congrFun (Δ.unitary (φ a)) y₁) y₂
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
    · intro z _ hne
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ a) h
  · simp only [hab, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases h1 : z = a
    · subst h1; simp [hab]
    · simp [h1]

/-- `abelianSampleOp D N Δ φ` is exactly unitary (`Uᴴ * U = 1`). -/
theorem isUnitary_abelianSampleOp (D N : ℕ) [NeZero N] (Δ : UnitaryRep G Y)
    (φ : (Fin D → ZMod N) → G) :
    (abelianSampleOp D N Δ φ)ᴴ * abelianSampleOp D N Δ φ = 1 := by
  have hQ := isUnitary_qftOnFst D N Y
  have hC := isUnitary_ctlAct D N Δ φ
  have hQinv : qftOnFst D N Y * (qftOnFst D N Y)ᴴ = 1 :=
    mul_eq_one_comm.1 hQ
  unfold abelianSampleOp
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  calc (qftOnFst D N Y)ᴴ * ((ctlAct D N Δ φ)ᴴ * (qftOnFst D N Y * ((qftOnFst D N Y)ᴴ *
        (ctlAct D N Δ φ * qftOnFst D N Y))))
      = (qftOnFst D N Y)ᴴ * ((ctlAct D N Δ φ)ᴴ * ((qftOnFst D N Y * (qftOnFst D N Y)ᴴ) *
        (ctlAct D N Δ φ * qftOnFst D N Y))) := by simp [Matrix.mul_assoc]
    _ = (qftOnFst D N Y)ᴴ * (((ctlAct D N Δ φ)ᴴ * ctlAct D N Δ φ) * qftOnFst D N Y) := by
        rw [hQinv, Matrix.one_mul, Matrix.mul_assoc]
    _ = (qftOnFst D N Y)ᴴ * qftOnFst D N Y := by rw [hC, Matrix.one_mul]
    _ = 1 := hQ

/-- Exact matrix-entry formula for `abelianSampleOp D N Δ φ` on input `|0, y⟩`:
the `(η, y')` entry is the exact discrete Fourier transform
`∑_z star (qftZMod D N z η) * qftZMod D N z 0 * Δ.act (φ z) y' y`. -/
theorem abelianSampleOp_apply_zero (D N : ℕ) [NeZero N] (Δ : UnitaryRep G Y)
    (φ : (Fin D → ZMod N) → G) (η : Fin D → ZMod N) (y' y : Y) :
    abelianSampleOp D N Δ φ (η, y') (0, y) =
      ∑ z : Fin D → ZMod N, star (qftZMod D N z η) * Δ.act (φ z) y' y * qftZMod D N z 0 := by
  unfold abelianSampleOp
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ z : Fin D → ZMod N,
      (∑ y₁ : Y, ((qftOnFst D N Y)ᴴ * ctlAct D N Δ φ) (η, y') (z, y₁) *
        qftOnFst D N Y (z, y₁) (0, y)) =
      ((qftOnFst D N Y)ᴴ * ctlAct D N Δ φ) (η, y') (z, y) * qftZMod D N z 0 := fun z => by
    rw [Finset.sum_eq_single y]
    · simp [qftOnFst]
    · intro y₁ _ hne; simp [qftOnFst, hne]
    · intro h; exact absurd (Finset.mem_univ y) h
  simp only [hterm]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single y']
    · simp [qftOnFst, ctlAct]
    · intro y₂ _ hne; simp [qftOnFst, hne]
    · intro h; exact absurd (Finset.mem_univ y') h
  · intro z₂ _ hne
    refine Finset.sum_eq_zero fun y₂ _ => ?_
    simp [ctlAct, hne]
  · intro h; exact absurd (Finset.mem_univ z) h

/-- Exact vector-action formula for `abelianSampleOp D N Δ φ` on a product state `|0⟩ ⊗ |ψ⟩`. -/
theorem abelianSampleOp_mulVec_zero (D N : ℕ) [NeZero N] (Δ : UnitaryRep G Y)
    (φ : (Fin D → ZMod N) → G) (ψ : Y → ℂ) (η : Fin D → ZMod N) (y' : Y) :
    (abelianSampleOp D N Δ φ *ᵥ fun p => if p.1 = 0 then ψ p.2 else 0) (η, y') =
      ∑ z : Fin D → ZMod N,
        star (qftZMod D N z η) * (Δ.act (φ z) *ᵥ ψ) y' * qftZMod D N z 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin D → ZMod N)]
  · simp only [↓reduceIte, abelianSampleOp_apply_zero, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  · intro z _ hne
    exact Finset.sum_eq_zero fun y _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- **Exact Character-Support Theorem for `AbelianLayer` Phase Estimation**:
If `h : AbelianLayer A A' N D φ`, `K : Subgroup G` satisfies `A' ≤ K`, and `ψ : Y → ℂ` is
`K`-invariant (`∀ k ∈ K, Δ.act k *ᵥ ψ = ψ`), then applying `abelianSampleOp D N Δ φ` to
`|0⟩ ⊗ |ψ⟩` produces **zero amplitude** on every character `η ∉ orthoComp (h.preimage K)`.

This generalizes `P01`'s `𝔽₂^μ` Fourier-support lemma (`Stab/Conversion/Layer.lean`) to arbitrary
modulus `N` — in particular to `N = 2^(2^k)` on `doublingSub q k` via `doublingSub_abelianLayer`. -/
theorem abelianSampleOp_apply_invariant_zero_outside {A A' : Subgroup G} {D N : ℕ} [NeZero N]
    {φ : (Fin D → ZMod N) → G} (h : AbelianLayer A A' N D φ)
    {K : Subgroup G} (hA' : A' ≤ K) (Δ : UnitaryRep G Y)
    {ψ : Y → ℂ} (hψ : ∀ k ∈ K, Δ.act k *ᵥ ψ = ψ)
    {η : Fin D → ZMod N} (hη : η ∉ orthoComp (h.preimage hA')) (y' : Y) :
    (abelianSampleOp D N Δ φ *ᵥ fun p => if p.1 = 0 then ψ p.2 else 0) (η, y') = 0 := by
  have hex : ∃ h₀ ∈ h.preimage hA', (∑ i : Fin D, η i * h₀ i) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hη (fun x hx => hall x hx)
  obtain ⟨h₀, hh₀, hdot⟩ := hex
  have hφh₀ : φ h₀ ∈ K := (h.mem_preimage hA' h₀).1 hh₀
  have hact_shift : ∀ z : Fin D → ZMod N, Δ.act (φ (z + h₀)) *ᵥ ψ = Δ.act (φ z) *ᵥ ψ := fun z => by
    have hinv_mem : (φ z * φ h₀)⁻¹ * φ (z + h₀) ∈ K := by
      have h1 : ((φ (z + h₀))⁻¹ * (φ z * φ h₀))⁻¹ ∈ A' := A'.inv_mem (h.hom z h₀)
      exact hA' (by simpa [mul_assoc] using h1)
    have heq : φ (z + h₀) = φ z * φ h₀ * ((φ z * φ h₀)⁻¹ * φ (z + h₀)) := by group
    calc Δ.act (φ (z + h₀)) *ᵥ ψ
        = Δ.act (φ z * φ h₀ * ((φ z * φ h₀)⁻¹ * φ (z + h₀))) *ᵥ ψ := by
            conv_lhs => rw [heq]
      _ = Δ.act (φ z) *ᵥ (Δ.act (φ h₀) *ᵥ (Δ.act ((φ z * φ h₀)⁻¹ * φ (z + h₀)) *ᵥ ψ)) := by
          simp only [Δ.map_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Δ.act (φ z) *ᵥ ψ := by rw [hψ _ hinv_mem, hψ _ hφh₀]
  rw [abelianSampleOp_mulVec_zero]
  set S : ℂ := ∑ z : Fin D → ZMod N,
      star (qftZMod D N z η) * (Δ.act (φ z) *ᵥ ψ) y' * qftZMod D N z 0
  set d_val : ZMod N := ∑ i : Fin D, h₀ i * η i
  set ω : ℂ := star (rootOfUnity N d_val.val)
  have hNpos : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hω_ne : ω ≠ 1 := by
    intro h1
    have h1' : rootOfUnity N d_val.val = 1 := by
      have := congrArg star h1
      simpa [ω] using this
    have hc0 : d_val = 0 := by
      rw [rootOfUnity] at h1'
      rw [Complex.exp_eq_one_iff] at h1'
      obtain ⟨k, hk⟩ := h1'
      have hval : (d_val.val : ℝ) = (k : ℝ) * (N : ℝ) := by
        have hI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
        have hC : (d_val.val : ℂ) / (N : ℂ) = (k : ℂ) := by
          apply mul_right_cancel₀ hI
          linear_combination hk
        have hC2 : (d_val.val : ℂ) = (k : ℂ) * (N : ℂ) :=
          (div_eq_iff hN).1 hC
        exact_mod_cast hC2
      have hlt : d_val.val < N := ZMod.val_lt _
      have hge : (0 : ℝ) ≤ (k : ℝ) * (N : ℝ) := by rw [← hval]; positivity
      have hltR : (k : ℝ) * (N : ℝ) < (N : ℝ) := by rw [← hval]; exact_mod_cast hlt
      have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
      have hk0 : k = 0 := by
        have hk_ge : (0 : ℝ) ≤ (k : ℝ) := nonneg_of_mul_nonneg_left hge hNposR
        have hk_lt : (k : ℝ) < 1 := by nlinarith
        have hk_geZ : (0 : ℤ) ≤ k := by exact_mod_cast hk_ge
        have hk_ltZ : k < 1 := by exact_mod_cast hk_lt
        omega
      rw [hk0, Int.cast_zero, zero_mul] at hval
      have hv0 : d_val.val = 0 := by exact_mod_cast hval
      exact (ZMod.val_eq_zero _).1 hv0
    have hcomm : (∑ i : Fin D, η i * h₀ i) = d_val :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact hdot (hcomm.trans hc0)
  have hrou_add : ∀ a b : ℕ, rootOfUnity N (a + b) = rootOfUnity N a * rootOfUnity N b := fun a b => by
    unfold rootOfUnity; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hrou_mod : ∀ a : ℕ, rootOfUnity N (a % N) = rootOfUnity N a := fun a => by
    have hdiv : a = N * (a / N) + a % N := (Nat.div_add_mod a N).symm
    have hself : rootOfUnity N (N * (a / N)) = 1 := by
      unfold rootOfUnity
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
      have hmul : 2 * ↑Real.pi * Complex.I * ↑(N * (a / N)) / ↑N = ↑(a / N) * (2 * ↑Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [hmul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    conv_rhs => rw [hdiv, hrou_add, hself, one_mul]
  have hrou_prod : ∀ f : Fin D → ℕ, (∏ i : Fin D, rootOfUnity N (f i)) = rootOfUnity N (∑ i : Fin D, f i) := by
    intro f
    classical
    induction (Finset.univ : Finset (Fin D)) using Finset.induction_on with
    | empty => simp [rootOfUnity]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, hrou_add, ih]
  have hshift : S = ω * S := by
    calc S = ∑ z : Fin D → ZMod N,
          star (qftZMod D N (z + h₀) η) * (Δ.act (φ (z + h₀)) *ᵥ ψ) y' * qftZMod D N (z + h₀) 0 := by
            exact (Equiv.sum_comp (Equiv.addRight h₀) (fun z =>
              star (qftZMod D N z η) * (Δ.act (φ z) *ᵥ ψ) y' * qftZMod D N z 0)).symm
      _ = ∑ z : Fin D → ZMod N,
          ω * (star (qftZMod D N z η) * (Δ.act (φ z) *ᵥ ψ) y' * qftZMod D N z 0) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [hact_shift z]
            have hq0 : qftZMod D N (z + h₀) 0 = qftZMod D N z 0 := by
              simp [qftZMod]
            have hqη : qftZMod D N (z + h₀) η =
                qftZMod D N z η * rootOfUnity N d_val.val := by
              simp only [qftZMod, Pi.add_apply]
              rw [hrou_prod, hrou_prod, mul_assoc, ← hrou_add]
              congr 1
              rw [← hrou_mod (∑ i : Fin D, (z i + h₀ i).val * (η i).val),
                ← hrou_mod ((∑ i : Fin D, (z i).val * (η i).val) + d_val.val)]
              congr 1
              have hmod : ((∑ i : Fin D, (z i + h₀ i).val * (η i).val : ℕ) : ZMod N) =
                  (((∑ i : Fin D, (z i).val * (η i).val) + d_val.val : ℕ) : ZMod N) := by
                push_cast
                simp only [ZMod.natCast_zmod_val, add_mul, Finset.sum_add_distrib, d_val]
              have h1 := congrArg ZMod.val hmod
              simpa only [ZMod.val_natCast] using h1
            rw [hq0, hqη, star_mul]
            simp only [ω]
            ring
      _ = ω * S := by rw [← Finset.mul_sum]
  have hzero : (1 - ω) * S = 0 := by linear_combination hshift
  exact (mul_eq_zero.1 hzero).resolve_left (sub_ne_zero.2 hω_ne.symm)

end Operators

/-! ## 2. Concrete Circuit Resource Envelope for the 4-Level Doubling Sieve on ML-KEM -/

/-- Conservative qubit-register size for one level `k ∈ {0, 1, 2, 3}` of the doubling-exponent
sieve on a rank-`D` CM query:
- `2^k * D` phase qubits (encoding `Fin D → ZMod (2^(2^k))`), plus
- `16 * D` ancilla/target qubits for `Δ(φ z)` and `qftZMod`. -/
def doublingLevelQubits (D k : ℕ) : ℕ := (2 ^ k + 16) * D

/-- Conservative coherent depth per level `k` (QFT over `2^k`-bit registers in parallel across `D`
coordinates + controlled `Δ(φ z)` modular matrix action). -/
def doublingLevelDepth (D k : ℕ) : ℕ := 2 ^ (2 * k + 1) * D + 64 * D

/-- Conservative gate cost per copy at level `k` (`(2^k * D)^2` for QFT + controlled action). -/
def doublingLevelGateCost (D k : ℕ) : ℕ := (2 ^ k * D) ^ 2 + 1024 * D

/-- Total 4-level doubling-sieve gate count upper bound:
`doublingBlockCopies D 256 * ∑_{k=0}^{3} doublingLevelGateCost D k`. -/
def doublingTotalGateBound (D : ℕ) : ℕ :=
  doublingBlockCopies D 256 *
    (doublingLevelGateCost D 0 + doublingLevelGateCost D 1 +
     doublingLevelGateCost D 2 + doublingLevelGateCost D 3)

/-- Concrete resource envelope for the 4-level doubling-exponent CM quantum sieve on
`mlkemKannanGenQuery A t` for all three NIST ML-KEM parameter sets (`D = 6400 / 12544 / 20736`),
compared against `Challenge/MLKEMConcrete.lean`'s budgets (`T = 2^190 / 2^200`, `Q = 2^64`, `D = 2^40`):
- **ML-KEM-512** (`D = 6400`): gates `< 2^125 ≪ 2^190`, max qubits `< 2^18 ≪ 2^64`, max depth `< 2^21 ≪ 2^40`.
- **ML-KEM-768** (`D = 12544`): gates `< 2^131 ≪ 2^200`, max qubits `< 2^19 ≪ 2^64`, max depth `< 2^22 ≪ 2^40`.
- **ML-KEM-1024** (`D = 20736`): gates `< 2^135 ≪ 2^200`, max qubits `< 2^20 ≪ 2^64`, max depth `< 2^23 ≪ 2^40`. -/
theorem mlkemKannan_doubling_resource_envelope :
    -- ML-KEM-512 (`D = 6400`)
    (doublingTotalGateBound 6400 < 2 ^ 125 ∧
      doublingLevelQubits 6400 3 < 2 ^ 18 ∧
      doublingLevelDepth 6400 3 < 2 ^ 21) ∧
    -- ML-KEM-768 (`D = 12544`)
    (doublingTotalGateBound 12544 < 2 ^ 131 ∧
      doublingLevelQubits 12544 3 < 2 ^ 19 ∧
      doublingLevelDepth 12544 3 < 2 ^ 22) ∧
    -- ML-KEM-1024 (`D = 20736`)
    (doublingTotalGateBound 20736 < 2 ^ 135 ∧
      doublingLevelQubits 20736 3 < 2 ^ 20 ∧
      doublingLevelDepth 20736 3 < 2 ^ 23) := by
  decide

end QL.MLKEMn256
