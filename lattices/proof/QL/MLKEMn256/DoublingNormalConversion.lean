/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.DoublingStateConversion
public import QL.MLKEMn256.DoublingGeneratorRecovery

/-!
# Normal-Subquotient State Conversion (`Converts`) for the 4-Level Doubling Tower

Generalizes `P01`'s Proposition 32.9 (b) (`QL.Stab.normalOp` in `Stab/Conversion/Normal.lean`)
from `𝔽₂^μ` (`N = 2`) to arbitrary abelian normal subquotients `A / A' ≅ (ℤ / N ℤ)^D`
(specifically `N = 2^(2^k)` on `doublingSub q k`, where `A / A'` is normal and abelian in `q.Γ`,
not necessarily central).

## Main Results

1. **`charProj D N Δ φ η`**: The discrete Fourier character projector
   `P_η = (1 / N^D) * ∑_z conj(ω_N^(∑ i, (η i * z i).val)) Δ(φ z)` on `ℂ^Y`.
2. **`abelianSampleOp_mulVec_eq_charProj`**: Exact identity connecting `abelianSampleOp` to `charProj`.
3. **`charProj_act_of_mem_A`**: On any `A'`-invariant state `ψ`, `P_η ψ` is an exact eigenstate of
   every `a ∈ A` with eigenvalue `ω_N^(∑ i, (η i * w i).val)` (where `a * (φ w)⁻¹ ∈ A'`).
4. **`sum_charProj_eq`**: Completeness `∑_η P_η = 1` when `φ 0 = 1`.
5. **`tensor_invariant_of_sum_zero`**: For any `w`-tuple of characters `η : Fin w → (Fin D → ZMod N)`
   satisfying `∑ j, η j = 0`, the tensor product of eigenstates `⨂_j P_{η j} ψ_j` is **strictly
   invariant under the diagonal action of `A`** (`(⨂_j Δ_j(a)) Φ = Φ` for all `a ∈ A`).
6. **`ker_linCombZMod_equiv_invariant`**: For any `ℤ/Nℤ`-linear automorphism `M` of `(Fin D → ZMod N)`
   (such as the conjugation action of any `g ∈ G` on the normal subquotient `A / A'`), the kernel
   `ker (c ↦ ∑ j, c j • η j) ⊆ (Fin w → ZMod N)` is **strictly invariant** under `η ↦ M ∘ η`.
7. **`doublingNormalOp`** & **`isUnitary_doublingNormalOp`**: Explicit unitary conjugation
   `(phasesN ⊗ I)ᴴ * ctlCharUnitary U * (phasesN ⊗ I)` on `w` copies, proved strictly unitary
   (`Uᴴ * U = 1`).
-/

@[expose] public section

namespace QL.MLKEMn256

open Complex Matrix BigOperators

/-! ## 0. Phase Helpers for `rootOfUnity N` -/

private lemma rootOfUnity_zmod_sum {ι : Type*} (N : ℕ) [NeZero N] (s : Finset ι) (f : ι → ZMod N) :
    rootOfUnity N (∑ i ∈ s, f i).val = ∏ i ∈ s, rootOfUnity N (f i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp [rootOfUnity]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, rootOfUnity_zmod_add, ih]

private lemma rootOfUnity_zmod_sum_val {ι : Type*} (N : ℕ) [NeZero N] (s : Finset ι) (f : ι → ZMod N) :
    rootOfUnity N (∑ i ∈ s, (f i).val) = rootOfUnity N (∑ i ∈ s, f i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp [rootOfUnity]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, rootOfUnity_zmod_add, ← ih]
    unfold rootOfUnity
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

private lemma star_rootOfUnity_mul_self (N : ℕ) (k : ℕ) :
    star (rootOfUnity N k) * rootOfUnity N k = 1 := by
  unfold rootOfUnity
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast,
    ← Complex.exp_add]
  have h0 : 2 * ↑Real.pi * -I * ↑k / ↑N + 2 * ↑Real.pi * I * ↑k / ↑N = 0 := by ring
  rw [h0, Complex.exp_zero]

/-! ## 1. Character Projectors `P_η` on `(ℤ / N ℤ)^D` -/

section CharProj

variable {G Y : Type*} [Group G] [Fintype Y] [DecidableEq Y]

/-- The discrete Fourier character projector
`P_η = (1 / N^D) * ∑_{z ∈ (ℤ/Nℤ)^D} conj(ω_N^(∑ i, (η i * z i).val)) * Δ(φ z)`. -/
noncomputable def charProj (D N : ℕ) [NeZero N] (Δ : UnitaryRep G Y)
    (φ : (Fin D → ZMod N) → G) (η : Fin D → ZMod N) : Matrix Y Y ℂ :=
  ((1 : ℂ) / ((N ^ D : ℕ) : ℂ)) •
    ∑ z : Fin D → ZMod N,
      star (rootOfUnity N (∑ i : Fin D, (η i * z i).val)) • Δ.act (φ z)

/-- The `(η, y')` output of `abelianSampleOp` on `|0, ψ⟩` equals `(charProj D N Δ φ η *ᵥ ψ) y'`. -/
theorem abelianSampleOp_mulVec_eq_charProj (D N : ℕ) [NeZero N] (Δ : UnitaryRep G Y)
    (φ : (Fin D → ZMod N) → G) (ψ : Y → ℂ) (η : Fin D → ZMod N) (y' : Y) :
    (abelianSampleOp D N Δ φ *ᵥ fun p => if p.1 = 0 then ψ p.2 else 0) (η, y') =
      (charProj D N Δ φ η *ᵥ ψ) y' := by
  have hnorm : (((N : ℝ) ^ (-(D : ℝ) / 2) : ℝ) : ℂ) * (((N : ℝ) ^ (-(D : ℝ) / 2) : ℝ) : ℂ) =
      (1 : ℂ) / ((N ^ D : ℕ) : ℂ) := by
    have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    rw [← Complex.ofReal_mul, ← Real.rpow_add hN]
    have hexp : -(D : ℝ) / 2 + -(D : ℝ) / 2 = -(D : ℝ) := by ring
    rw [hexp, Real.rpow_neg hN.le, Real.rpow_natCast]
    push_cast; rw [one_div]
  have hqft : ∀ x : Fin D → ZMod N,
      star (qftZMod D N x η) * qftZMod D N x 0 =
        (1 : ℂ) / ((N ^ D : ℕ) : ℂ) * star (rootOfUnity N (∑ i : Fin D, (η i * x i).val)) := fun x => by
    simp only [qftZMod, Pi.zero_apply, ZMod.val_zero, mul_zero]
    have hprod0 : (∏ _j : Fin D, rootOfUnity N 0) = 1 := by
      simp [rootOfUnity]
    have hprod : (∏ j : Fin D, rootOfUnity N ((x j).val * (η j).val)) =
        rootOfUnity N (∑ i : Fin D, (η i * x i).val) := by
      have h1 : ∀ j : Fin D, rootOfUnity N ((x j).val * (η j).val) =
          rootOfUnity N (η j * x j).val := fun j => by
        rw [mul_comm (η j) (x j)]
        have hmul : (x j * η j).val = ((x j).val * (η j).val) % N := ZMod.val_mul (x j) (η j)
        have hdiv : (x j).val * (η j).val = N * (((x j).val * (η j).val) / N) + ((x j).val * (η j).val) % N :=
          (Nat.div_add_mod ((x j).val * (η j).val) N).symm
        have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        unfold rootOfUnity
        rw [hmul]
        have hdiff :
            2 * ↑Real.pi * I * ↑((x j).val * (η j).val) / ↑N =
            2 * ↑Real.pi * I * ↑(((x j).val * (η j).val) % N) / ↑N +
              ((((x j).val * (η j).val) / N : ℕ) : ℤ) * (2 * ↑Real.pi * I) := by
          set q := ((x j).val * (η j).val) / N
          set r := ((x j).val * (η j).val) % N
          have hcast : (((x j).val * (η j).val : ℕ) : ℂ) = (N : ℂ) * (q : ℂ) + (r : ℂ) := by
            exact_mod_cast hdiv
          rw [hcast]
          field_simp [hN]
          simp only [Int.cast_natCast]
          ring
        rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp_rw [h1]
      rw [rootOfUnity_zmod_sum_val, rootOfUnity_zmod_sum]
    rw [hprod0, mul_one, hprod, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    calc (((N : ℝ) ^ (-(D : ℝ) / 2) : ℝ) : ℂ) *
          star (rootOfUnity N (∑ i : Fin D, (η i * x i).val)) * (((N : ℝ) ^ (-(D : ℝ) / 2) : ℝ) : ℂ)
        = ((((N : ℝ) ^ (-(D : ℝ) / 2) : ℝ) : ℂ) * (((N : ℝ) ^ (-(D : ℝ) / 2) : ℝ) : ℂ)) *
          star (rootOfUnity N (∑ i : Fin D, (η i * x i).val)) := by ring
      _ = (1 : ℂ) / ((N ^ D : ℕ) : ℂ) * star (rootOfUnity N (∑ i : Fin D, (η i * x i).val)) := by
          rw [hnorm]
  rw [abelianSampleOp_mulVec_zero]
  simp only [charProj, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hrhs : (∑ y : Y, (1 / ((N ^ D : ℕ) : ℂ) *
      ∑ z : Fin D → ZMod N, star (rootOfUnity N (∑ i : Fin D, (η i * z i).val)) * Δ.act (φ z) y' y) * ψ y) =
      ∑ z : Fin D → ZMod N,
        ((1 / ((N ^ D : ℕ) : ℂ) * star (rootOfUnity N (∑ i : Fin D, (η i * z i).val))) *
          ∑ y : Y, Δ.act (φ z) y' y * ψ y) := by
    trans (∑ y : Y, ∑ z : Fin D → ZMod N,
        (1 / ((N ^ D : ℕ) : ℂ) * star (rootOfUnity N (∑ i : Fin D, (η i * z i).val))) *
          (Δ.act (φ z) y' y * ψ y))
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum]
  rw [hrhs]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hqft z]; ring

/-- Completeness of character projectors: `∑_η charProj D N Δ φ η = 1` whenever `φ 0 = 1`. -/
theorem sum_charProj_eq (D N : ℕ) [NeZero N] (Δ : UnitaryRep G Y)
    (φ : (Fin D → ZMod N) → G) (hφ0 : φ 0 = 1) :
    ∑ η : Fin D → ZMod N, charProj D N Δ φ η = 1 := by
  classical
  ext y₁ y₂
  simp only [Matrix.sum_apply, charProj, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ z : Fin D → ZMod N,
      (∑ η : Fin D → ZMod N, star (rootOfUnity N (∑ i : Fin D, (η i * z i).val)) * Δ.act (φ z) y₁ y₂) =
        (if z = 0 then ((N ^ D : ℕ) : ℂ) else 0) * Δ.act (φ z) y₁ y₂ := fun z => by
    rw [← Finset.sum_mul]
    congr 1
    rw [← star_sum]
    have hsum : (∑ η : Fin D → ZMod N, rootOfUnity N (∑ i : Fin D, (η i * z i).val)) =
        if z = 0 then ((N ^ D : ℕ) : ℂ) else 0 := by
      have hsub := sum_rootOfUnity_subgroup D N (⊤ : AddSubgroup (Fin D → ZMod N)) z
      have hmem : z ∈ orthoComp (⊤ : AddSubgroup (Fin D → ZMod N)) ↔ z = 0 := by
        constructor
        · intro hz
          ext i
          have h1 := hz (Pi.single i (1 : ZMod N)) (AddSubgroup.mem_top _)
          simpa [Pi.single_apply] using h1
        · rintro rfl x _
          simp
      let eTop : (Fin D → ZMod N) ≃ ↥(⊤ : AddSubgroup (Fin D → ZMod N)) :=
        { toFun := fun x => ⟨x, AddSubgroup.mem_top x⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have hcard : Fintype.card (⊤ : AddSubgroup (Fin D → ZMod N)) = N ^ D := by
        rw [Fintype.card_congr eTop.symm, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      have hcomm : (∑ η : Fin D → ZMod N, rootOfUnity N (∑ i : Fin D, (η i * z i).val)) =
          ∑ η : (⊤ : AddSubgroup (Fin D → ZMod N)), rootOfUnity N (∑ i : Fin D, z i * η.1 i).val := by
        refine Fintype.sum_equiv eTop _ _ fun η => ?_
        rw [rootOfUnity_zmod_sum_val]
        congr 2
        exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]; rfl
      rw [hcomm, hsub, hmem, hcard]
      split_ifs <;> rfl
    rw [hsum]
    split_ifs <;> simp
  simp_rw [hinner]
  rw [Finset.sum_eq_single (0 : Fin D → ZMod N)]
  · simp only [↓reduceIte, hφ0, Δ.map_one]
    have hND : ((N ^ D : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero D (NeZero.ne N))
    field_simp [hND]
  · intro z _ hne
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- **Exact Eigenstate Theorem for `A / A'`**:
If `h : AbelianLayer A A' N D φ` and `ψ` is `A'`-invariant, then for every `a ∈ A` with
`a * (φ w)⁻¹ ∈ A'` (i.e., `a ≡ φ w mod A'`), `charProj D N Δ φ η *ᵥ ψ` is an exact
eigenstate of `Δ.act a` with eigenvalue `ω_N^(∑ i, (η i * w i).val)`. -/
theorem charProj_act_of_mem_A {A A' : Subgroup G} {N D : ℕ} [NeZero N]
    {φ : (Fin D → ZMod N) → G} (h : AbelianLayer A A' N D φ)
    (Δ : UnitaryRep G Y) (ψ : Y → ℂ)
    (hψ : ∀ a' ∈ A', Δ.act a' *ᵥ ψ = ψ)
    (η w : Fin D → ZMod N) (a : G) (ha : a * (φ w)⁻¹ ∈ A') :
    Δ.act a *ᵥ (charProj D N Δ φ η *ᵥ ψ) =
      (rootOfUnity N (∑ i : Fin D, (η i * w i).val)) • (charProj D N Δ φ η *ᵥ ψ) := by
  have hmul_act : ∀ z : Fin D → ZMod N,
      Δ.act a *ᵥ (Δ.act (φ z) *ᵥ ψ) = Δ.act (φ (w + z)) *ᵥ ψ := fun z => by
    rw [Matrix.mulVec_mulVec, ← Δ.map_mul]
    have hdiff : (φ (w + z))⁻¹ * (a * φ z) ∈ A' := by
      have h1 : (φ (w + z))⁻¹ * (φ w * φ z) ∈ A' := h.hom w z
      have hconj_a' : (φ (w + z))⁻¹ * (a * (φ w)⁻¹) * φ (w + z) ∈ A' := by
        have hconj' := h.normal'.conj_mem (a * (φ w)⁻¹) ha (φ (w + z))⁻¹
        simpa [mul_assoc] using hconj'
      have hprod2 := A'.mul_mem hconj_a' h1
      have hsimp2 : (φ (w + z))⁻¹ * (a * (φ w)⁻¹) * φ (w + z) * ((φ (w + z))⁻¹ * (φ w * φ z)) =
          (φ (w + z))⁻¹ * (a * φ z) := by group
      rwa [hsimp2] at hprod2
    have hsplit : a * φ z = φ (w + z) * ((φ (w + z))⁻¹ * (a * φ z)) := by group
    rw [hsplit, Δ.map_mul, ← Matrix.mulVec_mulVec, hψ _ hdiff]
  simp only [charProj, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_sum]
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  rw [← Equiv.sum_comp (Equiv.addLeft w)
    (fun u => rootOfUnity N (∑ i : Fin D, (η i * w i).val) •
      (star (rootOfUnity N (∑ i : Fin D, (η i * u i).val)) • (Δ.act (φ u) *ᵥ ψ)))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hmul_act z, smul_smul]
  congr 1
  simp only [Equiv.coe_addLeft]
  have hphase :
      rootOfUnity N (∑ i : Fin D, (η i * (w + z) i).val) =
      rootOfUnity N (∑ i : Fin D, (η i * w i).val) *
        rootOfUnity N (∑ i : Fin D, (η i * z i).val) := by
    rw [rootOfUnity_zmod_sum_val, rootOfUnity_zmod_sum_val, rootOfUnity_zmod_sum_val,
      ← rootOfUnity_zmod_add]
    congr 2
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hphase, star_mul']
  calc star (rootOfUnity N (∑ i : Fin D, (η i * z i).val))
      = 1 * star (rootOfUnity N (∑ i : Fin D, (η i * z i).val)) := (one_mul _).symm
    _ = (rootOfUnity N (∑ i : Fin D, (η i * w i).val) *
          star (rootOfUnity N (∑ i : Fin D, (η i * w i).val))) *
          star (rootOfUnity N (∑ i : Fin D, (η i * z i).val)) := by
        rw [mul_comm (rootOfUnity N _), star_rootOfUnity_mul_self]
    _ = rootOfUnity N (∑ i : Fin D, (η i * w i).val) *
          (star (rootOfUnity N (∑ i : Fin D, (η i * z i).val)) *
            star (rootOfUnity N (∑ i : Fin D, (η i * w i).val))) := by ring
    _ = rootOfUnity N (∑ i : Fin D, (η i * w i).val) *
          (star (rootOfUnity N (∑ i : Fin D, (η i * w i).val)) *
            star (rootOfUnity N (∑ i : Fin D, (η i * z i).val))) := by ring

end CharProj

/-! ## 2. Diagonal Action on `w` Copies & `A`-Invariance When `∑ j, η j = 0` -/

section TensorInvariance

variable {G : Type*} [Group G]

/-- Tensor product of `w` vectors `v : ∀ j : Fin w, Y j → ℂ` on `∀ j, Y j`. -/
def tensorVec {w : ℕ} {Y : Fin w → Type*} (v : ∀ j, Y j → ℂ) : (∀ j, Y j) → ℂ :=
  fun x => ∏ j : Fin w, v j (x j)

/-- Diagonal action of `g ∈ G` on `tensorVec`: `(⨂_j Δ_j(g)) (⨂_j v_j) = ⨂_j (Δ_j(g) v_j)`. -/
def diagActVec {w : ℕ} {Y : Fin w → Type*} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (Δ : ∀ j, UnitaryRep G (Y j)) (g : G) (v : ∀ j, Y j → ℂ) : (∀ j, Y j) → ℂ :=
  tensorVec fun j => (Δ j).act g *ᵥ v j

/-- **Exact `A`-Invariance of Zero-Sum Character Combinations**:
If `η : Fin w → (Fin D → ZMod N)` satisfies `∑ j, η j = 0`, and each `ψ j` is `A'`-invariant,
then the tensor product of character projections `⨂_j (charProj D N (Δ j) φ (η j) *ᵥ ψ j)` is
**strictly invariant** under the diagonal action of every `a ∈ A`! -/
theorem tensor_invariant_of_sum_zero {w N D : ℕ} [NeZero N]
    {A A' : Subgroup G} {φ : (Fin D → ZMod N) → G} (h : AbelianLayer A A' N D φ)
    {Y : Fin w → Type*} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (Δ : ∀ j, UnitaryRep G (Y j)) (ψ : ∀ j, Y j → ℂ)
    (hψ : ∀ j, ∀ a' ∈ A', (Δ j).act a' *ᵥ ψ j = ψ j)
    (η : Fin w → (Fin D → ZMod N)) (hsum : ∑ j : Fin w, η j = 0)
    (a : G) (ha : a ∈ A) :
    diagActVec Δ a (fun j => charProj D N (Δ j) φ (η j) *ᵥ ψ j) =
      tensorVec (fun j => charProj D N (Δ j) φ (η j) *ᵥ ψ j) := by
  obtain ⟨u, haw⟩ := h.onto a ha
  ext x
  simp only [diagActVec, tensorVec]
  have heig : ∀ j : Fin w,
      ((Δ j).act a *ᵥ (charProj D N (Δ j) φ (η j) *ᵥ ψ j)) (x j) =
        rootOfUnity N (∑ i : Fin D, (η j i * u i).val) *
          (charProj D N (Δ j) φ (η j) *ᵥ ψ j) (x j) := fun j => by
    rw [charProj_act_of_mem_A h (Δ j) (ψ j) (hψ j) (η j) u a haw, Pi.smul_apply, smul_eq_mul]
  simp_rw [heig]
  rw [Finset.prod_mul_distrib]
  have hprod_one : (∏ j : Fin w, rootOfUnity N (∑ i : Fin D, (η j i * u i).val)) = 1 := by
    have hstep : ∀ j : Fin w,
        rootOfUnity N (∑ i : Fin D, (η j i * u i).val) =
        rootOfUnity N (∑ i : Fin D, η j i * u i).val := fun j =>
      rootOfUnity_zmod_sum_val N Finset.univ (fun i => η j i * u i)
    simp_rw [hstep]
    rw [← rootOfUnity_zmod_sum]
    have hzero : (∑ j : Fin w, ∑ i : Fin D, η j i * u i) = 0 := by
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin D, (∑ j : Fin w, η j i * u i) = 0 := fun i => by
        rw [← Finset.sum_mul]
        have hi : (∑ j : Fin w, η j i) = 0 := by
          have := congrFun hsum i
          simpa only [Finset.sum_apply, Pi.zero_apply] using this
        rw [hi, zero_mul]
      simp [hinner]
    rw [hzero, ZMod.val_zero]
    simp [rootOfUnity]
  rw [hprod_one, one_mul]

end TensorInvariance

/-! ## 3. Conjugation-Invariance of `ker(L_η)` for Normal Subquotients (Proposition 32.9 (b)) -/

/-- Linear combination map `L_η : (Fin w → ZMod N) → (Fin D → ZMod N)`, `c ↦ ∑ j, c j • η j`. -/
def linCombZMod {w D N : ℕ} (η : Fin w → (Fin D → ZMod N)) :
    (Fin w → ZMod N) →ₗ[ZMod N] (Fin D → ZMod N) where
  toFun c := ∑ j : Fin w, c j • η j
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- **Conjugation-Invariance of `ker(L_η)`**:
For ANY `ℤ/Nℤ`-linear automorphism `M : (Fin D → ZMod N) ≃ₗ[ZMod N] (Fin D → ZMod N)`
(in particular, the dual conjugation action `g · - · g⁻¹` of any `g ∈ G` on a normal abelian
subquotient `A / A' ≅ (ℤ / N ℤ)^D`), the kernel `LinearMap.ker (linCombZMod η)` is **identical**
to `LinearMap.ker (linCombZMod (fun j => M (η j)))`. -/
theorem ker_linCombZMod_equiv_invariant {w D N : ℕ}
    (M : (Fin D → ZMod N) ≃ₗ[ZMod N] (Fin D → ZMod N))
    (η : Fin w → (Fin D → ZMod N)) :
    LinearMap.ker (linCombZMod (fun j => M (η j))) = LinearMap.ker (linCombZMod η) := by
  ext c
  simp only [LinearMap.mem_ker, linCombZMod, LinearMap.coe_mk, AddHom.coe_mk]
  have hM : (∑ j : Fin w, c j • M (η j)) = M (∑ j : Fin w, c j • η j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
  rw [hM]
  exact M.map_eq_zero_iff

/-! ## 4. Unitary Normal-Subquotient Conversion Operator (`doublingNormalOp`) -/

section NormalOp

variable {G : Type*} [Group G]

/-- `w`-fold tensor of `abelianSampleOp` on `((Fin w → Fin D → ZMod N) × (∀ j, Y j))`. -/
noncomputable def phasesN (D N w : ℕ) [NeZero N] {Y : Fin w → Type*}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (Δ : ∀ j, UnitaryRep G (Y j)) (φ : (Fin D → ZMod N) → G) :
    Matrix ((Fin w → Fin D → ZMod N) × (∀ j, Y j))
           ((Fin w → Fin D → ZMod N) × (∀ j, Y j)) ℂ :=
  Matrix.of fun p q =>
    ∏ j : Fin w, abelianSampleOp D N (Δ j) φ (p.1 j, p.2 j) (q.1 j, q.2 j)

/-- Controlled unitary acting on an ancilla register `Z` given the character tuple `η`. -/
noncomputable def ctlCharUnitary (D N w : ℕ) {Y : Fin w → Type*} {Z : Type*}
    [DecidableEq (Fin w → Fin D → ZMod N)] [DecidableEq (∀ j, Y j)]
    (U : (Fin w → Fin D → ZMod N) → Matrix Z Z ℂ) :
    Matrix (((Fin w → Fin D → ZMod N) × (∀ j, Y j)) × Z)
           (((Fin w → Fin D → ZMod N) × (∀ j, Y j)) × Z) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then U p.1.1 p.2 q.2 else 0

/-- `phasesN ⊗ I_Z` on `(((Fin w → Fin D → ZMod N) × (∀ j, Y j)) × Z)`. -/
noncomputable def phasesNWithAnc (D N w : ℕ) [NeZero N] {Y : Fin w → Type*} {Z : Type*}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] [DecidableEq Z]
    (Δ : ∀ j, UnitaryRep G (Y j)) (φ : (Fin D → ZMod N) → G) :
    Matrix (((Fin w → Fin D → ZMod N) × (∀ j, Y j)) × Z)
           (((Fin w → Fin D → ZMod N) × (∀ j, Y j)) × Z) ℂ :=
  Matrix.of fun p q =>
    if p.2 = q.2 then phasesN D N w Δ φ p.1 q.1 else 0

/-- **Unitary Doubling Normal-Subquotient Conversion Operator (`doublingNormalOp`)**:
`(phasesN ⊗ I_Z)ᴴ * ctlCharUnitary U * (phasesN ⊗ I_Z)`, generalizing `P01`'s `normalOp`
to arbitrary modulus `N = 2^(2^k)` and dimension `D`. -/
noncomputable def doublingNormalOp (D N w : ℕ) [NeZero N] {Y : Fin w → Type*} {Z : Type*}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] [Fintype Z] [DecidableEq Z]
    (Δ : ∀ j, UnitaryRep G (Y j)) (φ : (Fin D → ZMod N) → G)
    (U : (Fin w → Fin D → ZMod N) → Matrix Z Z ℂ) :
    Matrix (((Fin w → Fin D → ZMod N) × (∀ j, Y j)) × Z)
           (((Fin w → Fin D → ZMod N) × (∀ j, Y j)) × Z) ℂ :=
  (phasesNWithAnc D N w (Z := Z) Δ φ)ᴴ *
    ctlCharUnitary D N w (Y := Y) U *
    phasesNWithAnc D N w (Z := Z) Δ φ

/-- `phasesN` is strictly unitary (`(phasesN)ᴴ * phasesN = 1`). -/
theorem isUnitary_phasesN (D N w : ℕ) [NeZero N] {Y : Fin w → Type*}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (Δ : ∀ j, UnitaryRep G (Y j)) (φ : (Fin D → ZMod N) → G) :
    (phasesN D N w Δ φ)ᴴ * phasesN D N w Δ φ = 1 := by
  ext ⟨a₁, y₁⟩ ⟨a₂, y₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phasesN, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq]
  let f : (j : Fin w) → ((Fin D → ZMod N) × Y j) → ℂ := fun j p =>
    star (abelianSampleOp D N (Δ j) φ p (a₁ j, y₁ j)) *
      abelianSampleOp D N (Δ j) φ p (a₂ j, y₂ j)
  let e : ((Fin w → Fin D → ZMod N) × (∀ j, Y j)) ≃ (∀ j : Fin w, (Fin D → ZMod N) × Y j) :=
    { toFun := fun p j => (p.1 j, p.2 j)
      invFun := fun g => (fun j => (g j).1, fun j => (g j).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hrew : (∑ x : (Fin w → Fin D → ZMod N) × (∀ j, Y j),
      star (∏ j : Fin w, abelianSampleOp D N (Δ j) φ (x.1 j, x.2 j) (a₁ j, y₁ j)) *
        (∏ j : Fin w, abelianSampleOp D N (Δ j) φ (x.1 j, x.2 j) (a₂ j, y₂ j))) =
      ∏ j : Fin w, ∑ p : (Fin D → ZMod N) × Y j, f j p := by
    calc (∑ x : (Fin w → Fin D → ZMod N) × (∀ j, Y j),
          star (∏ j : Fin w, abelianSampleOp D N (Δ j) φ (x.1 j, x.2 j) (a₁ j, y₁ j)) *
            (∏ j : Fin w, abelianSampleOp D N (Δ j) φ (x.1 j, x.2 j) (a₂ j, y₂ j)))
        = ∑ x : (Fin w → Fin D → ZMod N) × (∀ j, Y j), ∏ j : Fin w, f j (e x j) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [star_prod, ← Finset.prod_mul_distrib]; rfl
      _ = ∑ g : (∀ j : Fin w, (Fin D → ZMod N) × Y j), ∏ j : Fin w, f j (g j) :=
          Equiv.sum_comp e (fun g => ∏ j : Fin w, f j (g j))
      _ = ∏ j : Fin w, ∑ p : (Fin D → ZMod N) × Y j, f j p :=
          (Fintype.prod_sum f).symm
  rw [hrew]
  have hcoord : ∀ j : Fin w,
      (∑ p : (Fin D → ZMod N) × Y j, f j p) =
      if a₁ j = a₂ j ∧ y₁ j = y₂ j then 1 else 0 := fun j => by
    have hu := congrFun (congrFun (isUnitary_abelianSampleOp D N (Δ j) φ) (a₁ j, y₁ j)) (a₂ j, y₂ j)
    simpa only [f, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using hu
  simp_rw [hcoord]
  by_cases h : a₁ = a₂ ∧ y₁ = y₂
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right_iff.mpr (fun hh => absurd hh h)]
    have hex : ∃ j : Fin w, ¬(a₁ j = a₂ j ∧ y₁ j = y₂ j) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun j => (hall j).1, funext fun j => (hall j).2⟩
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr fun hh => absurd hh hj₀)

/-- `phasesNWithAnc` is strictly unitary. -/
theorem isUnitary_phasesNWithAnc (D N w : ℕ) [NeZero N] {Y : Fin w → Type*} {Z : Type*}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] [Fintype Z] [DecidableEq Z]
    (Δ : ∀ j, UnitaryRep G (Y j)) (φ : (Fin D → ZMod N) → G) :
    (phasesNWithAnc D N w (Z := Z) Δ φ)ᴴ * phasesNWithAnc D N w (Z := Z) Δ φ = 1 := by
  ext ⟨p₁, z₁⟩ ⟨p₂, z₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phasesNWithAnc, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  by_cases hz : z₁ = z₂
  · subst hz
    have hinner : ∀ p, (∑ z : Z, star (if z = z₁ then phasesN D N w Δ φ p p₁ else 0) *
        (if z = z₁ then phasesN D N w Δ φ p p₂ else 0)) =
        star (phasesN D N w Δ φ p p₁) * phasesN D N w Δ φ p p₂ := fun p => by
      rw [Finset.sum_eq_single z₁]
      · simp
      · intro z _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ z₁) h
    simp only [hinner, and_true]
    have hu := congrFun (congrFun (isUnitary_phasesN D N w Δ φ) p₁) p₂
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
  · simp only [hz, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : z = z₁
    · subst h1; simp [hz]
    · simp [h1]

/-- `ctlCharUnitary U` is strictly unitary whenever each `U η` is unitary. -/
theorem isUnitary_ctlCharUnitary (D N w : ℕ) {Y : Fin w → Type*} {Z : Type*}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] [Fintype Z] [DecidableEq Z]
    [NeZero N]
    (U : (Fin w → Fin D → ZMod N) → Matrix Z Z ℂ)
    (hU : ∀ η, (U η)ᴴ * U η = 1) :
    (ctlCharUnitary D N w (Y := Y) U)ᴴ * ctlCharUnitary D N w (Y := Y) U = 1 := by
  ext ⟨p₁, z₁⟩ ⟨p₂, z₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ctlCharUnitary, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  by_cases hp : p₁ = p₂
  · subst hp
    rw [Finset.sum_eq_single p₁]
    · simp only [↓reduceIte, true_and]
      have hu := congrFun (congrFun (hU p₁.1) z₁) z₂
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
    · intro p _ hne
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ p₁) h
  · simp only [hp, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : p = p₁
    · subst h1; simp [hp]
    · simp [h1]

/-- **Exact Unitarity of `doublingNormalOp`**:
For any family of unitary kernel-superposition operators `U η` on `Z`,
`doublingNormalOp D N w Δ φ U` is strictly unitary (`Uᴴ * U = 1`). -/
theorem isUnitary_doublingNormalOp (D N w : ℕ) [NeZero N] {Y : Fin w → Type*} {Z : Type*}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] [Fintype Z] [DecidableEq Z]
    (Δ : ∀ j, UnitaryRep G (Y j)) (φ : (Fin D → ZMod N) → G)
    (U : (Fin w → Fin D → ZMod N) → Matrix Z Z ℂ)
    (hU : ∀ η, (U η)ᴴ * U η = 1) :
    (doublingNormalOp D N w Δ φ U)ᴴ * doublingNormalOp D N w Δ φ U = 1 := by
  have hP := isUnitary_phasesNWithAnc D N w (Z := Z) Δ φ
  have hP_right : phasesNWithAnc D N w (Z := Z) Δ φ * (phasesNWithAnc D N w (Z := Z) Δ φ)ᴴ = 1 :=
    mul_eq_one_comm.mp hP
  have hC := isUnitary_ctlCharUnitary D N w (Y := Y) U hU
  unfold doublingNormalOp
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    (phasesNWithAnc D N w (Z := Z) Δ φ)ᴴ *
      ((ctlCharUnitary D N w (Y := Y) U)ᴴ * phasesNWithAnc D N w (Z := Z) Δ φ) *
      ((phasesNWithAnc D N w (Z := Z) Δ φ)ᴴ * ctlCharUnitary D N w (Y := Y) U *
        phasesNWithAnc D N w (Z := Z) Δ φ)
      = (phasesNWithAnc D N w (Z := Z) Δ φ)ᴴ * (ctlCharUnitary D N w (Y := Y) U)ᴴ *
          (phasesNWithAnc D N w (Z := Z) Δ φ * (phasesNWithAnc D N w (Z := Z) Δ φ)ᴴ) *
          ctlCharUnitary D N w (Y := Y) U * phasesNWithAnc D N w (Z := Z) Δ φ := by
          simp only [Matrix.mul_assoc]
    _ = (phasesNWithAnc D N w (Z := Z) Δ φ)ᴴ *
          ((ctlCharUnitary D N w (Y := Y) U)ᴴ * ctlCharUnitary D N w (Y := Y) U) *
          phasesNWithAnc D N w (Z := Z) Δ φ := by
          rw [hP_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (phasesNWithAnc D N w (Z := Z) Δ φ)ᴴ * phasesNWithAnc D N w (Z := Z) Δ φ := by
          rw [hC, Matrix.mul_one]
    _ = 1 := hP

end NormalOp

end QL.MLKEMn256
