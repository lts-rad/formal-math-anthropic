/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectStabEpisode
public import QL.MLKEMn256.MLKEMDirectHidesBridge

/-!
# Approximate Hiding (`ApproxHides`) & Exponential `ν`-Copy Overlap Suppression

Eliminates the exact orthogonality requirement (`⟨ψ, g • ψ⟩ = 0` for all `g ∉ H`, which
forces `ν ≈ 2^46` copies in `P01`'s `CopyInput`) by proving that the single-layer abelian
stabilizer HSP episode `stabHSPEpisodePlaced` requires ONLY a pairwise overlap bound
`‖⟨ψ, g • ψ⟩‖ ≤ ε_orth` (with **zero `|G|` union bound**!):

1. **`ApproxHides ρ H ε ψ`**: `∑ z, ‖ψ z‖ ^ 2 = 1`, `∀ h ∈ H, ρ.act h ψ = ψ`, and
   `∀ g ∉ H, ‖∑ z, star (ψ z) * ρ.act g ψ z‖ ≤ ε`.
2. **`tensorRep` & `approxHides_pow`**: `ν` independent copies of an `ApproxHides ρ H c ψ`
   state satisfy `ApproxHides (tensorRep ρ ν) H (c ^ ν) (tensorState ψ ν)`.
   In particular, for `c ≤ 1/2`, just **`ν = 7` copies** achieves `ε_orth ≤ 1/128 < 1/100`!
3. **`stabHSPPostKet_prob_outside_approx_ge`**: proves
   ```lean
   1 / 2 - ε_orth ≤ ∑ y ∈ xorOrth H \ K, ∑ z, ‖stabHSPPostKet φ (glue y z)‖ ^ 2
   ```
   using ONLY `hinv`, `hnorm`, and `horth_approx : (x₁ ^^^ x₂) ∉ H → ‖⟨φ x₁, φ x₂⟩‖ ≤ ε_orth`.
4. **`val_stabHSPEpisode_outside_approx_ge`**: lifts directly into `Crypto.Lang` Born-rule
   success probability **`≥ 1/2 - ε_orth - 2 * ε`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. `ApproxHides` & Exponential `ν`-Copy Tensor Suppression -/

/-- A unit state `ψ : X → ℂ` approximately hides a subgroup `H ≤ G` under representation `ρ`
with pairwise off-subgroup overlap `≤ ε` if it is `H`-invariant and `‖⟨ψ, ρ.act g ψ⟩‖ ≤ ε`
for every `g ∉ H`. -/
structure ApproxHides {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (ρ : Sieve.Representation G X) (H : Subgroup G) (ε : ℝ) (ψ : X → ℂ) : Prop where
  norm_eq : ∑ z : X, ‖ψ z‖ ^ 2 = 1
  inv : ∀ h ∈ H, ρ.act h *ᵥ ψ = ψ
  overlap : ∀ g : G, g ∉ H → ‖∑ z : X, star (ψ z) * (ρ.act g *ᵥ ψ) z‖ ≤ ε

/-- Product state `ψ^{⊗ν} : (Fin ν → X) → ℂ`. -/
@[expose] noncomputable def tensorState {X : Type} (ψ : X → ℂ) (ν : ℕ) : (Fin ν → X) → ℂ :=
  fun zs => ∏ i : Fin ν, ψ (zs i)

/-- `ν`-copy diagonal tensor permutation representation `ρ^{⊗ν}` on `Fin ν → X`. -/
@[expose] noncomputable def tensorRep {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (ρ : Sieve.Representation G X) (ν : ℕ) : Sieve.Representation G (Fin ν → X) where
  act g := Matrix.of fun xs ys => ∏ i : Fin ν, ρ.act g (xs i) (ys i)
  act_one := by
    ext xs ys
    simp only [Matrix.of_apply, ρ.act_one, Matrix.one_apply]
    by_cases h : xs = ys
    · subst h; simp
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ : ∃ i, xs i ≠ ys i := by
        by_contra hall; push_neg at hall; exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  act_mul g₁ g₂ := by
    ext xs zs
    simp only [Matrix.of_apply, Matrix.mul_apply, ρ.act_mul]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun ys _ => Finset.prod_mul_distrib
  unitary g := by
    ext xs zs
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have hstar : ∀ ys : Fin ν → X,
        (star (∏ i : Fin ν, ρ.act g (ys i) (xs i))) * (∏ i : Fin ν, ρ.act g (ys i) (zs i)) =
        ∏ i : Fin ν, star (ρ.act g (ys i) (xs i)) * ρ.act g (ys i) (zs i) := fun ys => by
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hstar]
    rw [← Fintype.prod_sum (fun i y => star (ρ.act g y (xs i)) * ρ.act g y (zs i))]
    have hu : (ρ.act g)ᴴ * ρ.act g = 1 := ρ.unitary g
    by_cases h : xs = zs
    · subst h
      rw [ite_eq_left rfl]
      refine Finset.prod_eq_one fun i _ => ?_
      have h1 := congrFun (congrFun hu (xs i)) (xs i)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ : ∃ i, xs i ≠ zs i := by
        by_contra hall; push_neg at hall; exact h (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have h1 := congrFun (congrFun hu (xs i)) (zs i)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hi] using h1

private lemma tensorRep_mulVec {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (ρ : Sieve.Representation G X) (ν : ℕ) (g : G) (ψ : X → ℂ) :
    (tensorRep ρ ν).act g *ᵥ tensorState ψ ν = tensorState (ρ.act g *ᵥ ψ) ν := by
  funext xs
  simp only [tensorRep, tensorState, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hmul : ∀ ys : Fin ν → X,
      (∏ i : Fin ν, ρ.act g (xs i) (ys i)) * (∏ i : Fin ν, ψ (ys i)) =
      ∏ i : Fin ν, ρ.act g (xs i) (ys i) * ψ (ys i) := fun ys =>
    (Finset.prod_mul_distrib).symm
  simp_rw [hmul]
  exact (Fintype.prod_sum fun i y => ρ.act g (xs i) y * ψ y).symm

/-- **Exponential `ν`-Copy Overlap Suppression**:
`ν` independent copies of an `ApproxHides ρ H c ψ` state satisfy
`ApproxHides (tensorRep ρ ν) H (c ^ ν) (tensorState ψ ν)`! -/
theorem approxHides_pow {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (ρ : Sieve.Representation G X) (H : Subgroup G) (c : ℝ) (ψ : X → ℂ)
    (h : ApproxHides ρ H c ψ) (ν : ℕ) :
    ApproxHides (tensorRep ρ ν) H (c ^ ν) (tensorState ψ ν) where
  norm_eq := by
    have hterm : ∀ zs : Fin ν → X, ‖tensorState ψ ν zs‖ ^ 2 = ∏ i : Fin ν, ‖ψ (zs i)‖ ^ 2 := by
      intro zs
      simp only [tensorState, norm_prod, Finset.prod_pow]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin ν) z => ‖ψ z‖ ^ 2)]
    simp [h.norm_eq]
  inv := fun g hg => by
    rw [tensorRep_mulVec, h.inv g hg]
  overlap := fun g hg => by
    rw [tensorRep_mulVec]
    have hterm : ∀ zs : Fin ν → X,
        star (tensorState ψ ν zs) * tensorState (ρ.act g *ᵥ ψ) ν zs =
        ∏ i : Fin ν, star (ψ (zs i)) * (ρ.act g *ᵥ ψ) (zs i) := fun zs => by
      simp only [tensorState, star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    have hprod_eq : (∑ zs : Fin ν → X, ∏ i : Fin ν, star (ψ (zs i)) * (ρ.act g *ᵥ ψ) (zs i)) =
        ∏ _i : Fin ν, ∑ z : X, star (ψ z) * (ρ.act g *ᵥ ψ) z :=
      (Fintype.prod_sum (fun (_ : Fin ν) z => star (ψ z) * (ρ.act g *ᵥ ψ) z)).symm
    rw [hprod_eq, norm_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.overlap g hg) ν

/-! ## 2. Approximate-Overlap Layer HSP Probability Bound (`≥ 1/2 - ε_orth`) -/

private lemma bitInner_zero_r {m : ℕ} (x : BitVec m) : bitInner x 0#m = false := by
  have hgen : ∀ t, bitInnerBelow x 0#m t = false := by
    intro t; induction t with
    | zero => rfl
    | succ t iht => simp [bitInnerBelow, iht]
  exact hgen m

private lemma card_bv (m : ℕ) : Fintype.card (BitVec m) = 2 ^ m := by
  rw [Fintype.card_congr ⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩,
    Fintype.card_fin]

private lemma char_sum_xorSubgroup {m : ℕ} (S : Finset (BitVec m)) (hS : IsXorSubgroup S)
    (d : BitVec m) :
    (∑ y ∈ S, if bitInner y d then (-1 : ℂ) else 1) =
      if d ∈ xorOrth S then (S.card : ℂ) else 0 := by
  by_cases hd : d ∈ xorOrth S
  · rw [ite_eq_left hd]
    have hall : ∀ y ∈ S, bitInner y d = false := fun y hy => by
      have := (Finset.mem_filter.mp hd).2 y hy
      rwa [bitInner_comm] at this
    calc (∑ y ∈ S, if bitInner y d then (-1 : ℂ) else 1)
        = ∑ _y ∈ S, (1 : ℂ) := Finset.sum_congr rfl fun y hy => by rw [hall y hy]; rfl
      _ = (S.card : ℂ) := by simp
  · rw [ite_eq_right hd]
    have hex : ∃ y₀ ∈ S, bitInner y₀ d = true := by
      by_contra hall
      push_neg at hall
      apply hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ d, fun y hy => by
        rw [bitInner_comm]
        exact Bool.eq_false_iff.mpr (hall y hy)⟩
    obtain ⟨y₀, hy₀, hbit⟩ := hex
    have hinv_xor : ∀ a : BitVec m, a ^^^ y₀ ^^^ y₀ = a := fun a => by
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    have hshift : (∑ y ∈ S, if bitInner y d then (-1 : ℂ) else 1) =
        -(∑ y ∈ S, if bitInner y d then (-1 : ℂ) else 1) := by
      calc (∑ y ∈ S, if bitInner y d then (-1 : ℂ) else 1)
          = ∑ y ∈ S, if bitInner (y ^^^ y₀) d then (-1 : ℂ) else 1 := by
            symm
            refine Finset.sum_bij (fun y _ => y ^^^ y₀)
              (fun y hy => hS.2 y hy y₀ hy₀)
              (fun a _ b _ hab => by
                have h1 := congrArg (· ^^^ y₀) hab
                simpa only [hinv_xor] using h1)
              (fun y hy => ⟨y ^^^ y₀, hS.2 y hy y₀ hy₀, hinv_xor y⟩)
              (fun _ _ => rfl)
        _ = ∑ y ∈ S, -(if bitInner y d then (-1 : ℂ) else 1) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [bitInner_comm (y ^^^ y₀) d, bitInner_xor_right, bitInner_comm d y,
              bitInner_comm d y₀, hbit]
            cases bitInner y d <;> simp
        _ = -(∑ y ∈ S, if bitInner y d then (-1 : ℂ) else 1) := by rw [Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * (∑ y ∈ S, if bitInner y d then (-1 : ℂ) else 1) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma stabHSPPostKet_norm_sq_eq {m r : ℕ} (φ : BitVec m → Ket r) (y : BitVec m) :
    ((∑ z : BitVec r, ‖stabHSPPostKet φ (glue y z)‖ ^ 2 : ℝ) : ℂ) =
      (((2 : ℂ) ^ m)⁻¹ ^ 2) *
        ∑ x₁ : BitVec m, ∑ x₂ : BitVec m,
          (if bitInner y (x₁ ^^^ x₂) then (-1 : ℂ) else 1) *
          (∑ z : BitVec r, star (φ x₁ z) * φ x₂ z) := by
  have hterm : ∀ z : BitVec r,
      ((‖stabHSPPostKet φ (glue y z)‖ ^ 2 : ℝ) : ℂ) =
      star (stabHSPPostKet φ (glue y z)) * stabHSPPostKet φ (glue y z) := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_sum]
  simp_rw [hterm, stabHSPPostKet, lowBits_glue, highBits_glue]
  have hstar_sign : ∀ x : BitVec m,
      star (if bitInner y x then (-1 : ℂ) else 1) = if bitInner y x then (-1 : ℂ) else 1 := fun x => by
    cases bitInner y x <;> simp
  have hstar_inv : star (((2 : ℂ) ^ m)⁻¹) = ((2 : ℂ) ^ m)⁻¹ := by simp
  have hsign_mul : ∀ x₁ x₂ : BitVec m,
      (if bitInner y x₁ then (-1 : ℂ) else 1) * (if bitInner y x₂ then (-1 : ℂ) else 1) =
      if bitInner y (x₁ ^^^ x₂) then (-1 : ℂ) else 1 := fun x₁ x₂ => by
    rw [bitInner_xor_right]
    cases bitInner y x₁ <;> cases bitInner y x₂ <;> simp
  have hpull : ∀ z : BitVec r,
      star (((2 : ℂ) ^ m)⁻¹ * ∑ x : BitVec m, (if bitInner y x then (-1 : ℂ) else 1) * φ x z) *
      (((2 : ℂ) ^ m)⁻¹ * ∑ x : BitVec m, (if bitInner y x then (-1 : ℂ) else 1) * φ x z) =
      (((2 : ℂ) ^ m)⁻¹ ^ 2) *
        ∑ x₁ : BitVec m, ∑ x₂ : BitVec m,
          (if bitInner y (x₁ ^^^ x₂) then (-1 : ℂ) else 1) *
          (star (φ x₁ z) * φ x₂ z) := fun z => by
    rw [star_mul, hstar_inv, star_sum]
    simp_rw [star_mul, hstar_sign]
    calc (∑ x : BitVec m, star (φ x z) * (if bitInner y x then (-1 : ℂ) else 1)) * ((2 : ℂ) ^ m)⁻¹ *
          (((2 : ℂ) ^ m)⁻¹ * ∑ x : BitVec m, (if bitInner y x then (-1 : ℂ) else 1) * φ x z)
        = (((2 : ℂ) ^ m)⁻¹ ^ 2) *
          ((∑ x : BitVec m, star (φ x z) * (if bitInner y x then (-1 : ℂ) else 1)) *
           (∑ x : BitVec m, (if bitInner y x then (-1 : ℂ) else 1) * φ x z)) := by ring
      _ = (((2 : ℂ) ^ m)⁻¹ ^ 2) *
          ∑ x₁ : BitVec m, ∑ x₂ : BitVec m,
            (if bitInner y (x₁ ^^^ x₂) then (-1 : ℂ) else 1) *
            (star (φ x₁ z) * φ x₂ z) := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          calc star (φ x₁ z) * (if bitInner y x₁ then (-1 : ℂ) else 1) *
                ((if bitInner y x₂ then (-1 : ℂ) else 1) * φ x₂ z)
              = ((if bitInner y x₁ then (-1 : ℂ) else 1) * (if bitInner y x₂ then (-1 : ℂ) else 1)) *
                (star (φ x₁ z) * φ x₂ z) := by ring
            _ = (if bitInner y (x₁ ^^^ x₂) then (-1 : ℂ) else 1) * (star (φ x₁ z) * φ x₂ z) := by
                rw [hsign_mul]
  simp_rw [hpull, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [← Finset.mul_sum]

/-- **Total Parseval Norm = 1** for `stabHSPPostKet φ` (needs ONLY `hnorm`, zero `horth`!). -/
theorem stabHSPPostKet_sum_univ {m r : ℕ} (φ : BitVec m → Ket r)
    (hnorm : ∀ x : BitVec m, ∑ z : BitVec r, ‖φ x z‖ ^ 2 = 1) :
    ∑ y : BitVec m, ∑ z : BitVec r, ‖stabHSPPostKet φ (glue y z)‖ ^ 2 = 1 := by
  have hC : ((∑ y : BitVec m, ∑ z : BitVec r, ‖stabHSPPostKet φ (glue y z)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]
    simp_rw [stabHSPPostKet_norm_sq_eq φ]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ x₁ : BitVec m,
        ∑ y : BitVec m, ∑ x₂ : BitVec m,
          (if bitInner y (x₁ ^^^ x₂) then (-1 : ℂ) else 1) *
          (∑ z : BitVec r, star (φ x₁ z) * φ x₂ z) = (2 : ℂ) ^ m := by
      intro x₁
      rw [Finset.sum_comm]
      have hterm : ∀ x₂ : BitVec m,
          (∑ y : BitVec m, (if bitInner y (x₁ ^^^ x₂) then (-1 : ℂ) else 1) *
            (∑ z : BitVec r, star (φ x₁ z) * φ x₂ z)) =
          if x₁ = x₂ then (2 : ℂ) ^ m else 0 := by
        intro x₂
        rw [← Finset.sum_mul]
        have huniv : IsXorSubgroup (Finset.univ : Finset (BitVec m)) :=
          ⟨Finset.mem_univ _, fun _ _ _ _ => Finset.mem_univ _⟩
        rw [char_sum_xorSubgroup Finset.univ huniv (x₁ ^^^ x₂)]
        by_cases h12 : x₁ = x₂
        · subst h12
          rw [BitVec.xor_self, ite_eq_left (by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y _ => ?_⟩
            rw [bitInner_comm]; exact bitInner_zero_r y)]
          have hcard : ((Finset.univ : Finset (BitVec m)).card : ℂ) = (2 : ℂ) ^ m := by
            simp [card_bv]
          have hn : ∑ z : BitVec r, star (φ x₁ z) * φ x₁ z = 1 := by
            have h1 : ∀ z : BitVec r, star (φ x₁ z) * φ x₁ z = ((‖φ x₁ z‖ ^ 2 : ℝ) : ℂ) := fun z => by
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            simp_rw [h1, ← Complex.ofReal_sum, hnorm x₁, Complex.ofReal_one]
          rw [hcard, hn, mul_one, ite_eq_left rfl]
        · have hne0 : x₁ ^^^ x₂ ≠ 0#m := fun h => h12 (BitVec.xor_eq_zero_iff.mp h)
          have hnot : (x₁ ^^^ x₂) ∉ xorOrth (Finset.univ : Finset (BitVec m)) := by
            intro hmem
            have hall := (Finset.mem_filter.mp hmem).2
            apply hne0
            apply BitVec.eq_of_getLsbD_eq; intro j hj
            rw [BitVec.getLsbD_zero]
            let ej : BitVec m := BitVec.ofFnLE fun i : Fin m => decide (i.val = j)
            have hbasis : bitInner (x₁ ^^^ x₂) ej = false := hall ej (Finset.mem_univ _)
            have hbi : bitInner (x₁ ^^^ x₂) ej = (x₁ ^^^ x₂).getLsbD j := by
              have hgen : ∀ t ≤ m, bitInnerBelow (x₁ ^^^ x₂) ej t =
                  if j < t then (x₁ ^^^ x₂).getLsbD j else false := by
                intro t; induction t with
                | zero => intro _; simp [bitInnerBelow]
                | succ t iht =>
                  intro ht
                  rw [bitInnerBelow, iht (by omega)]
                  have hejt : ej.getLsbD t = decide (t = j) := by
                    have hlt : t < m := by omega
                    have h1 := Crypto.getLsbD_toBV (fun i : Fin m => decide (i.val = j)) t
                    have h2 : ej.getLsbD t = (Crypto.toBV (fun i : Fin m => decide (i.val = j))).getLsbD t := rfl
                    rw [h2, h1]
                    simp [hlt]
                  rw [hejt]
                  by_cases hlt : j < t
                  · have hne : t ≠ j := by omega
                    have hlt' : j < t + 1 := by omega
                    simp [hlt, hne, hlt']
                  · by_cases heq : t = j
                    · subst heq
                      have hlt' : t < t + 1 := Nat.lt_succ_self t
                      have hlt_false : ¬(t < t) := Nat.lt_irrefl t
                      simp [hlt_false, hlt']
                    · have hnlt' : ¬(j < t + 1) := by omega
                      have hne : t ≠ j := heq
                      simp [hlt, hne, hnlt']
              unfold bitInner; simpa [hj] using hgen m le_rfl
            rwa [hbi] at hbasis
          rw [ite_eq_right hnot, zero_mul, ite_eq_right h12]
      simp_rw [hterm]
      simp
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, card_bv, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    have h2 : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [h2]
  exact_mod_cast hC

/-- **Zero Support Outside `xorOrth H`** (needs ONLY `hinv`, ZERO `horth`!). -/
theorem stabHSPPostKet_zero_outside_xorOrth {m r : ℕ} (H : Finset (BitVec m))
    (φ : BitVec m → Ket r)
    (hinv : ∀ x : BitVec m, ∀ h ∈ H, φ (x ^^^ h) = φ x)
    (y : BitVec m) (hy : y ∉ xorOrth H) (z : BitVec r) :
    stabHSPPostKet φ (glue y z) = 0 := by
  have hex : ∃ h₀ ∈ H, bitInner y h₀ = true := by
    by_contra hall; push_neg at hall
    apply hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun h hh => Bool.eq_false_iff.mpr (hall h hh)⟩
  obtain ⟨h₀, hh₀, hbit⟩ := hex
  unfold stabHSPPostKet
  rw [lowBits_glue, highBits_glue]
  have hinv_xor : ∀ a : BitVec m, a ^^^ h₀ ^^^ h₀ = a := fun a => by
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have hsum_neg : (∑ x : BitVec m, (if bitInner y x then (-1 : ℂ) else 1) * φ x z) =
      -(∑ x : BitVec m, (if bitInner y x then (-1 : ℂ) else 1) * φ x z) := by
    calc (∑ x : BitVec m, (if bitInner y x then (-1 : ℂ) else 1) * φ x z)
        = ∑ x : BitVec m, (if bitInner y (x ^^^ h₀) then (-1 : ℂ) else 1) * φ (x ^^^ h₀) z := by
          symm
          refine Fintype.sum_equiv (Equiv.ofBijective (fun x : BitVec m => x ^^^ h₀)
            ⟨fun a b hab => by
              have h1 := congrArg (· ^^^ h₀) hab
              simpa only [hinv_xor] using h1,
             fun b => ⟨b ^^^ h₀, hinv_xor b⟩⟩) _ _ (fun x => by
            show (if bitInner y (x ^^^ h₀) then (-1 : ℂ) else 1) * φ (x ^^^ h₀) z =
              (if bitInner y (x ^^^ h₀) then (-1 : ℂ) else 1) * φ (x ^^^ h₀) z
            rfl)
      _ = ∑ x : BitVec m, -((if bitInner y x then (-1 : ℂ) else 1) * φ x z) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hinv x h₀ hh₀, bitInner_xor_right, hbit]
          cases bitInner y x <;> simp
      _ = -(∑ x : BitVec m, (if bitInner y x then (-1 : ℂ) else 1) * φ x z) := by rw [Finset.sum_neg_distrib]
  have h0 : (∑ x : BitVec m, (if bitInner y x then (-1 : ℂ) else 1) * φ x z) = 0 := by
    have h2 : (2 : ℂ) * (∑ x : BitVec m, (if bitInner y x then (-1 : ℂ) else 1) * φ x z) = 0 := by
      linear_combination hsum_neg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  dsimp only
  rw [h0, mul_zero]

/-- **Core Approximate-Overlap Layer HSP Probability Theorem (`≥ 1/2 - ε_orth`)**:
For ANY XOR subgroups `H, K` with `K ⊆ xorOrth H`, `K ≠ xorOrth H`, and ANY `φ : BitVec m → Ket r`
satisfying `hinv`, `hnorm`, and `horth_approx` (`(x₁ ^^^ x₂) ∉ H → ‖⟨φ x₁, φ x₂⟩‖ ≤ ε_orth`),
the probability of measuring `y ∈ xorOrth H \ K` is **`≥ 1/2 - ε_orth`** (with ZERO `|G|` factor!). -/
theorem stabHSPPostKet_prob_outside_approx_ge {m r : ℕ} (hm : 0 < m)
    (H K : Finset (BitVec m))
    (hH : IsXorSubgroup H) (hK : IsXorSubgroup K)
    (hK_sub : K ⊆ xorOrth H) (hK_ne : K ≠ xorOrth H)
    (φ : BitVec m → Ket r) (ε_orth : ℝ) (hε0 : 0 ≤ ε_orth)
    (hinv : ∀ x : BitVec m, ∀ h ∈ H, φ (x ^^^ h) = φ x)
    (hnorm : ∀ x : BitVec m, ∑ z : BitVec r, ‖φ x z‖ ^ 2 = 1)
    (horth_approx : ∀ x₁ x₂ : BitVec m, (x₁ ^^^ x₂) ∉ H →
      ‖∑ z : BitVec r, star (φ x₁ z) * φ x₂ z‖ ≤ ε_orth) :
    (1 : ℝ) / 2 - ε_orth ≤
      ∑ y ∈ xorOrth H \ K, ∑ z : BitVec r, ‖stabHSPPostKet φ (glue y z)‖ ^ 2 := by
  have hsum_orth : ∑ y ∈ xorOrth H, ∑ z : BitVec r, ‖stabHSPPostKet φ (glue y z)‖ ^ 2 = 1 := by
    rw [← stabHSPPostKet_sum_univ φ hnorm]
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [stabHSPPostKet_zero_outside_xorOrth H φ hinv y hy z, norm_zero, zero_pow (by decide)]
  have hsplit : (∑ y ∈ xorOrth H \ K, ∑ z : BitVec r, ‖stabHSPPostKet φ (glue y z)‖ ^ 2) +
      (∑ y ∈ K, ∑ z : BitVec r, ‖stabHSPPostKet φ (glue y z)‖ ^ 2) = 1 := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hK_sub, hsum_orth]
  have hK_le : ∑ y ∈ K, ∑ z : BitVec r, ‖stabHSPPostKet φ (glue y z)‖ ^ 2 ≤ (1 : ℝ) / 2 + ε_orth := by
    have hK_C : ((∑ y ∈ K, ∑ z : BitVec r, ‖stabHSPPostKet φ (glue y z)‖ ^ 2 : ℝ) : ℂ) =
        (((2 : ℂ) ^ m)⁻¹ ^ 2) * (K.card : ℂ) *
          ∑ x₁ : BitVec m, ∑ d ∈ xorOrth K, ∑ z : BitVec r, star (φ x₁ z) * φ (x₁ ^^^ d) z := by
      rw [Complex.ofReal_sum]
      simp_rw [stabHSPPostKet_norm_sq_eq φ]
      rw [← Finset.mul_sum, mul_assoc]
      congr 1
      rw [Finset.sum_comm]
      have hinner : ∀ x₁ : BitVec m,
          ∑ y ∈ K, ∑ x₂ : BitVec m,
            (if bitInner y (x₁ ^^^ x₂) then (-1 : ℂ) else 1) *
            (∑ z : BitVec r, star (φ x₁ z) * φ x₂ z) =
          (K.card : ℂ) * ∑ d ∈ xorOrth K, ∑ z : BitVec r, star (φ x₁ z) * φ (x₁ ^^^ d) z := by
        intro x₁
        rw [Finset.sum_comm]
        have hbij : ∑ x₂ : BitVec m, ∑ y ∈ K,
            (if bitInner y (x₁ ^^^ x₂) then (-1 : ℂ) else 1) *
            (∑ z : BitVec r, star (φ x₁ z) * φ x₂ z) =
          ∑ d : BitVec m, ∑ y ∈ K,
            (if bitInner y d then (-1 : ℂ) else 1) *
            (∑ z : BitVec r, star (φ x₁ z) * φ (x₁ ^^^ d) z) := by
          symm
          refine Fintype.sum_equiv (Equiv.ofBijective (fun d : BitVec m => x₁ ^^^ d)
            ⟨fun a b hab => by
              have := congrArg (x₁ ^^^ ·) hab
              simpa [← BitVec.xor_assoc, BitVec.xor_self] using this,
             fun b => ⟨x₁ ^^^ b, by simp [← BitVec.xor_assoc, BitVec.xor_self]⟩⟩) _ _ fun d => ?_
          refine Finset.sum_congr rfl fun y _ => ?_
          change _ = (if bitInner y (x₁ ^^^ (x₁ ^^^ d)) then (-1 : ℂ) else 1) *
            (∑ z : BitVec r, star (φ x₁ z) * φ (x₁ ^^^ d) z)
          rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        rw [hbij]
        have hchar_d : ∀ d : BitVec m,
            (∑ y ∈ K, (if bitInner y d then (-1 : ℂ) else 1) *
              (∑ z : BitVec r, star (φ x₁ z) * φ (x₁ ^^^ d) z)) =
            if d ∈ xorOrth K then
              (K.card : ℂ) * (∑ z : BitVec r, star (φ x₁ z) * φ (x₁ ^^^ d) z)
            else 0 := fun d => by
          rw [← Finset.sum_mul, char_sum_xorSubgroup K hK d]
          split_ifs <;> simp
        simp_rw [hchar_d, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
      simp_rw [hinner, ← Finset.mul_sum]
    have hnonneg : 0 ≤ ∑ y ∈ K, ∑ z : BitVec r, ‖stabHSPPostKet φ (glue y z)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm_eq : ∑ y ∈ K, ∑ z : BitVec r, ‖stabHSPPostKet φ (glue y z)‖ ^ 2 =
        ‖((∑ y ∈ K, ∑ z : BitVec r, ‖stabHSPPostKet φ (glue y z)‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
    rw [hnorm_eq, hK_C, norm_mul, norm_mul, norm_pow, norm_inv, norm_pow]
    simp only [Complex.norm_natCast, Complex.norm_ofNat]
    have hsum_bound :
        ‖∑ x₁ : BitVec m, ∑ d ∈ xorOrth K, ∑ z : BitVec r, star (φ x₁ z) * φ (x₁ ^^^ d) z‖ ≤
        (2 : ℝ) ^ m * ((H.card : ℝ) + ((xorOrth K).card : ℝ) * ε_orth) := by
      calc ‖∑ x₁ : BitVec m, ∑ d ∈ xorOrth K, ∑ z : BitVec r, star (φ x₁ z) * φ (x₁ ^^^ d) z‖
          ≤ ∑ x₁ : BitVec m, ‖∑ d ∈ xorOrth K, ∑ z : BitVec r, star (φ x₁ z) * φ (x₁ ^^^ d) z‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _x₁ : BitVec m, ((H.card : ℝ) + ((xorOrth K).card : ℝ) * ε_orth) := by
            refine Finset.sum_le_sum fun x₁ _ => ?_
            calc ‖∑ d ∈ xorOrth K, ∑ z : BitVec r, star (φ x₁ z) * φ (x₁ ^^^ d) z‖
                ≤ ∑ d ∈ xorOrth K, ‖∑ z : BitVec r, star (φ x₁ z) * φ (x₁ ^^^ d) z‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ d ∈ xorOrth K, (if d ∈ H then (1 : ℝ) else ε_orth) := by
                  refine Finset.sum_le_sum fun d _ => ?_
                  by_cases hd : d ∈ H
                  · rw [ite_eq_left hd, hinv x₁ d hd]
                    have hn : ∑ z : BitVec r, star (φ x₁ z) * φ x₁ z = 1 := by
                      have h1 : ∀ z : BitVec r, star (φ x₁ z) * φ x₁ z = ((‖φ x₁ z‖ ^ 2 : ℝ) : ℂ) := fun z => by
                        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                      simp_rw [h1, ← Complex.ofReal_sum, hnorm x₁, Complex.ofReal_one]
                    rw [hn, norm_one]
                  · rw [ite_eq_right hd]
                    have hxor : (x₁ ^^^ (x₁ ^^^ d)) ∉ H := by
                      simpa [← BitVec.xor_assoc, BitVec.xor_self] using hd
                    exact horth_approx x₁ (x₁ ^^^ d) hxor
              _ ≤ (H.card : ℝ) + ((xorOrth K).card : ℝ) * ε_orth := by
                  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
                    mul_one]
                  have h1 : (Finset.filter (· ∈ H) (xorOrth K)).card ≤ H.card :=
                    Finset.card_le_card fun d hd => (Finset.mem_filter.mp hd).2
                  have h2 : (Finset.filter (· ∉ H) (xorOrth K)).card ≤ (xorOrth K).card :=
                    Finset.card_le_card (Finset.filter_subset _ _)
                  have h1R : ((Finset.filter (· ∈ H) (xorOrth K)).card : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast h1
                  have h2R : ((Finset.filter (· ∉ H) (xorOrth K)).card : ℝ) ≤ ((xorOrth K).card : ℝ) := by exact_mod_cast h2
                  nlinarith
        _ = (2 : ℝ) ^ m * ((H.card : ℝ) + ((xorOrth K).card : ℝ) * ε_orth) := by
            rw [Finset.sum_const, Finset.card_univ, card_bv, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hcard_H := card_orth_mul_card_eq hm hH
    have hcard_K := card_orth_mul_card_eq hm hK
    have hK_half : 2 * K.card ≤ (xorOrth H).card :=
      isXorSubgroup_index_ge_two hK (xorOrth_isXorSubgroup H) hK_sub hK_ne
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
    have h2ne : (2 : ℝ) ^ m ≠ 0 := ne_of_gt h2m_pos
    have hKH_le : ((K.card : ℝ) * (H.card : ℝ)) / (2 : ℝ) ^ m ≤ 1 / 2 := by
      have hK_halfR : (2 : ℝ) * (K.card : ℝ) ≤ ((xorOrth H).card : ℝ) := by exact_mod_cast hK_half
      have hH0 : (0 : ℝ) ≤ (H.card : ℝ) / (2 : ℝ) ^ m := div_nonneg (Nat.cast_nonneg _) (le_of_lt h2m_pos)
      have hmul : (2 : ℝ) * (K.card : ℝ) * ((H.card : ℝ) / (2 : ℝ) ^ m) ≤
          ((xorOrth H).card : ℝ) * ((H.card : ℝ) / (2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_right hK_halfR hH0
      rw [hcard_H] at hmul
      linarith [show (2 : ℝ) * ((K.card : ℝ) * (H.card : ℝ) / (2 : ℝ) ^ m) =
        (2 : ℝ) * (K.card : ℝ) * ((H.card : ℝ) / (2 : ℝ) ^ m) by ring]
    have hKK_eq : ((K.card : ℝ) * ((xorOrth K).card : ℝ)) / (2 : ℝ) ^ m = 1 := by
      have h1 : ((K.card : ℝ) * ((xorOrth K).card : ℝ)) / (2 : ℝ) ^ m =
          ((xorOrth K).card : ℝ) * ((K.card : ℝ) / (2 : ℝ) ^ m) := by ring
      rw [h1, hcard_K]
    have hfac_nonneg : 0 ≤ ((2 : ℝ) ^ m)⁻¹ ^ 2 * (K.card : ℝ) :=
      mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have hpow_alg : ((2 : ℝ) ^ m)⁻¹ ^ 2 * (K.card : ℝ) *
        ((2 : ℝ) ^ m * ((H.card : ℝ) + ((xorOrth K).card : ℝ) * ε_orth)) =
        ((K.card : ℝ) * (H.card : ℝ)) / (2 : ℝ) ^ m +
        (((K.card : ℝ) * ((xorOrth K).card : ℝ)) / (2 : ℝ) ^ m) * ε_orth := by
      have hinv : ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ m = 1 := inv_mul_cancel₀ h2ne
      calc ((2 : ℝ) ^ m)⁻¹ ^ 2 * (K.card : ℝ) *
            ((2 : ℝ) ^ m * ((H.card : ℝ) + ((xorOrth K).card : ℝ) * ε_orth))
          = ((2 : ℝ) ^ m)⁻¹ * (((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ m) *
            ((K.card : ℝ) * (H.card : ℝ) + (K.card : ℝ) * ((xorOrth K).card : ℝ) * ε_orth) := by ring
        _ = ((2 : ℝ) ^ m)⁻¹ * 1 *
            ((K.card : ℝ) * (H.card : ℝ) + (K.card : ℝ) * ((xorOrth K).card : ℝ) * ε_orth) := by rw [hinv]
        _ = ((K.card : ℝ) * (H.card : ℝ)) / (2 : ℝ) ^ m +
            (((K.card : ℝ) * ((xorOrth K).card : ℝ)) / (2 : ℝ) ^ m) * ε_orth := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    calc ((2 : ℝ) ^ m)⁻¹ ^ 2 * (K.card : ℝ) *
          ‖∑ x₁ : BitVec m, ∑ d ∈ xorOrth K, ∑ z : BitVec r, star (φ x₁ z) * φ (x₁ ^^^ d) z‖
        ≤ ((2 : ℝ) ^ m)⁻¹ ^ 2 * (K.card : ℝ) *
          ((2 : ℝ) ^ m * ((H.card : ℝ) + ((xorOrth K).card : ℝ) * ε_orth)) :=
            mul_le_mul_of_nonneg_left hsum_bound hfac_nonneg
      _ = ((K.card : ℝ) * (H.card : ℝ)) / (2 : ℝ) ^ m +
          (((K.card : ℝ) * ((xorOrth K).card : ℝ)) / (2 : ℝ) ^ m) * ε_orth := hpow_alg
      _ ≤ 1 / 2 + 1 * ε_orth := by rw [hKK_eq]; linarith
      _ = 1 / 2 + ε_orth := by ring
  linarith

/-! ## 3. End-to-End `Crypto.Lang` Born-Rule Theorem for `ApproxHides` -/

/-- **End-to-End `Crypto.Lang` Stabilizer HSP Theorem Under Approximate Hiding (`≥ 1/2 - ε_orth - 2 * ε`)**:
Identical to `val_stabHSPEpisode_outside_ge`, replacing exact orthogonality (`horth`) with
the pairwise overlap bound `horth_approx : (x₁ ^^^ x₂) ∉ H → ‖⟨φ x₁, φ x₂⟩‖ ≤ ε_orth`! -/
theorem val_stabHSPEpisode_outside_approx_ge {R : Lang.Ctx} (m r : ℕ) (hm : 0 < m)
    (H K : Finset (BitVec m))
    (hH : IsXorSubgroup H) (hK : IsXorSubgroup K)
    (hK_sub : K ⊆ xorOrth H) (hK_ne : K ≠ xorOrth H)
    (prepCircuit actionCircuit : List (Placed (m + r) Crypto.Gate))
    (ψ_ideal : Ket r) (φ : BitVec m → Ket r)
    (ε_orth : ℝ) (hε_orth : 0 ≤ ε_orth)
    (hinv : ∀ x : BitVec m, ∀ h ∈ H, φ (x ^^^ h) = φ x)
    (hnorm : ∀ x : BitVec m, ∑ z : BitVec r, ‖φ x z‖ ^ 2 = 1)
    (horth_approx : ∀ x₁ x₂ : BitVec m, (x₁ ^^^ x₂) ∉ H →
      ‖∑ z : BitVec r, star (φ x₁ z) * φ x₂ z‖ ≤ ε_orth)
    (Φ : ℂ) (hΦ : ‖Φ‖ = 1) (ε : ℝ)
    (hprep : ketNorm (circuitOperator prepCircuit *ᵥ Ket.zero (m + r) -
        Φ • (fun w => if lowBits m r w = 0#m then ψ_ideal (highBits m r w) else 0)) ≤ ε)
    (hact : circuitOperator actionCircuit *ᵥ
        (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * ψ_ideal (highBits m r w)) =
        (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * φ (lowBits m r w) (highBits m r w)))
    (rc : R.Val) (w0 : Fin (m + r) → Crypto.Word) :
    (1 : ℝ) / 2 - ε_orth - 2 * ε ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) (m + r) (by omega)
          (stabHSPEpisodePlaced m r prepCircuit actionCircuit)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec m := BitVec.ofFnLE fun i : Fin m =>
            decide (res.1.1 ⟨i.val, by omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth H \ K then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  let U_ep := circuitOperator (stabHSPEpisodePlaced m r prepCircuit actionCircuit)
  let Ψ' : Ket (m + r) := U_ep *ᵥ Ket.zero (m + r)
  let U_tail := circuitOperator (hadamardLowPlaced m r ++ actionCircuit ++ hadamardLowPlaced m r)
  have htail_ideal : U_tail *ᵥ (fun w => if lowBits m r w = 0#m then ψ_ideal (highBits m r w) else 0) =
      stabHSPPostKet φ := by
    unfold U_tail
    rw [circuitOp_append, circuitOp_append, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hH1 : circuitOperator (hadamardLowPlaced m r) *ᵥ
        (fun w => if lowBits m r w = 0#m then ψ_ideal (highBits m r w) else 0) =
        (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * ψ_ideal (highBits m r w)) := by
      funext w
      rw [hadamardLowPlaced_mulVec]
      congr 1
      have hsum : ∑ x : BitVec m, (if bitInner (lowBits m r w) x then (-1 : ℂ) else 1) *
          (if lowBits m r (glue x (highBits m r w)) = 0#m then ψ_ideal (highBits m r (glue x (highBits m r w))) else 0) =
          (if bitInner (lowBits m r w) 0#m then (-1 : ℂ) else 1) * ψ_ideal (highBits m r w) := by
        rw [Finset.sum_eq_single (0#m : BitVec m)]
        · rw [lowBits_glue, highBits_glue, ite_eq_left rfl]
        · intro x _ hx; rw [lowBits_glue, ite_eq_right hx, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, bitInner_zero_r]; simp
    rw [hH1, hact]
    funext w
    rw [hadamardLowPlaced_mulVec]
    simp_rw [lowBits_glue, highBits_glue]
    have hpull : ∑ x : BitVec m, (if bitInner (lowBits m r w) x then (-1 : ℂ) else 1) *
        ((((Real.sqrt 2 : ℂ) ^ m)⁻¹) * φ x (highBits m r w)) =
        (((Real.sqrt 2 : ℂ) ^ m)⁻¹) *
        ∑ x : BitVec m, (if bitInner (lowBits m r w) x then (-1 : ℂ) else 1) * φ x (highBits m r w) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hpull, ← mul_assoc]
    have hsq : (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * (((Real.sqrt 2 : ℂ) ^ m)⁻¹) = ((2 : ℂ) ^ m)⁻¹ := by
      rw [← mul_inv, ← mul_pow]
      have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = (2 : ℂ) := by
        norm_cast; exact Real.mul_self_sqrt (by norm_num)
      rw [h2]
    rw [hsq]; rfl
  have hdist : ketNorm (Ψ' - Φ • stabHSPPostKet φ) ≤ ε := by
    have hΨ'_eq : Ψ' = U_tail *ᵥ (circuitOperator prepCircuit *ᵥ Ket.zero (m + r)) := by
      unfold Ψ' U_ep U_tail stabHSPEpisodePlaced
      simp only [List.append_assoc, circuitOp_append, Matrix.mulVec_mulVec]
    have hsub : Ψ' - Φ • stabHSPPostKet φ =
        U_tail *ᵥ (circuitOperator prepCircuit *ᵥ Ket.zero (m + r) -
          Φ • (fun w => if lowBits m r w = 0#m then ψ_ideal (highBits m r w) else 0)) := by
      rw [hΨ'_eq, ← htail_ideal, Matrix.mulVec_sub, Matrix.mulVec_smul]
    rw [hsub, ketNorm_unitary_mulVec (circuitOperator_isUnitary _)]
    exact hprep
  have hΨ'_norm : ketNorm Ψ' = 1 := by
    unfold Ψ'
    rw [ketNorm_unitary_mulVec (circuitOperator_isUnitary _), ketNorm_zero_ket]
  have hval := val_compilePlacedEpisode (R := R) (m + r) (by omega)
    (stabHSPEpisodePlaced m r prepCircuit actionCircuit) rc w0
    (fun res =>
      let y : BitVec m := BitVec.ofFnLE fun i : Fin m =>
        decide (res ⟨i.val, by omega⟩ = (1 : Crypto.Word))
      if y ∈ xorOrth H \ K then (1 : ℝ) else 0)
  have hsum_eq : ∑ w : BitVec (m + r),
      ‖Ψ' w‖ ^ 2 *
      (let y : BitVec m := BitVec.ofFnLE fun i : Fin m =>
        decide ((fun j : Fin (m + r) => bitW (w.getLsbD j.val)) ⟨i.val, by omega⟩ = (1 : Crypto.Word))
       if y ∈ xorOrth H \ K then (1 : ℝ) else 0) =
      ∑ w : BitVec (m + r), (if lowBits m r w ∈ xorOrth H \ K then (1 : ℝ) else 0) * ‖Ψ' w‖ ^ 2 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_comm]
    have hy : (BitVec.ofFnLE fun i : Fin m =>
        decide ((fun j : Fin (m + r) => bitW (w.getLsbD j.val)) ⟨i.val, by omega⟩ = (1 : Crypto.Word))) =
        lowBits m r w := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [getLsbD_lowBits _ _ hj]
      have h10 : (1 : Crypto.Word) ≠ (0 : Crypto.Word) := by decide
      have hget : (BitVec.ofFnLE fun i : Fin m =>
          decide (bitW (w.getLsbD i.val) = (1 : Crypto.Word))).getLsbD j =
          decide (bitW (w.getLsbD j) = (1 : Crypto.Word)) := by
        have h1 := Crypto.getLsbD_toBV
          (fun i : Fin m => decide (bitW (w.getLsbD i.val) = (1 : Crypto.Word))) j
        have h2 : (BitVec.ofFnLE fun i : Fin m =>
            decide (bitW (w.getLsbD i.val) = (1 : Crypto.Word))).getLsbD j =
            (Crypto.toBV (fun i : Fin m => decide (bitW (w.getLsbD i.val) = (1 : Crypto.Word)))).getLsbD j := rfl
        rw [h2, h1]
        simp [hj]
      rw [hget]
      cases w.getLsbD j <;> simp [bitW]
    simp only [hy]
  have hval' : Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) (m + r) (by omega)
          (stabHSPEpisodePlaced m r prepCircuit actionCircuit)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec m := BitVec.ofFnLE fun i : Fin m =>
            decide (res.1.1 ⟨i.val, by omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth H \ K then (1 : ℝ) else 0)
        (Ket.zero 0) =
      ∑ w : BitVec (m + r), (if lowBits m r w ∈ xorOrth H \ K then (1 : ℝ) else 0) * ‖Ψ' w‖ ^ 2 :=
    hval.trans hsum_eq
  rw [hval']
  let hglueEquiv : BitVec m × BitVec r ≃ BitVec (m + r) :=
    Equiv.ofBijective (fun p => glue p.1 p.2)
      ⟨fun a b hab => by
        have h1 := congrArg (lowBits m r) hab; rw [lowBits_glue, lowBits_glue] at h1
        have h2 := congrArg (highBits m r) hab; rw [highBits_glue, highBits_glue] at h2
        exact Prod.ext h1 h2,
       fun w => ⟨(lowBits m r w, highBits m r w), glue_low_high w⟩⟩
  have hideal_norm : ketNorm (stabHSPPostKet φ) = 1 := by
    have hsq : ketNorm (stabHSPPostKet φ) ^ 2 = 1 := by
      rw [ketNorm_sq]
      rw [← Fintype.sum_equiv hglueEquiv (fun p => ‖stabHSPPostKet φ (glue p.1 p.2)‖ ^ 2)
        (fun w => ‖stabHSPPostKet φ w‖ ^ 2) (fun _ => rfl), Fintype.sum_prod_type]
      exact stabHSPPostKet_sum_univ φ hnorm
    nlinarith [ketNorm_nonneg (stabHSPPostKet φ)]
  have hideal_prob :
      (1 : ℝ) / 2 - ε_orth ≤
        ∑ w : BitVec (m + r), (if lowBits m r w ∈ xorOrth H \ K then (1 : ℝ) else 0) *
          ‖stabHSPPostKet φ w‖ ^ 2 := by
    rw [← Fintype.sum_equiv hglueEquiv
      (fun p => (if lowBits m r (glue p.1 p.2) ∈ xorOrth H \ K then (1 : ℝ) else 0) * ‖stabHSPPostKet φ (glue p.1 p.2)‖ ^ 2)
      (fun w => (if lowBits m r w ∈ xorOrth H \ K then (1 : ℝ) else 0) * ‖stabHSPPostKet φ w‖ ^ 2)
      (fun _ => rfl), Fintype.sum_prod_type]
    have hrew : ∀ y : BitVec m,
        (∑ z : BitVec r, (if lowBits m r (glue y z) ∈ xorOrth H \ K then (1 : ℝ) else 0) * ‖stabHSPPostKet φ (glue y z)‖ ^ 2) =
        if y ∈ xorOrth H \ K then ∑ z : BitVec r, ‖stabHSPPostKet φ (glue y z)‖ ^ 2 else 0 := fun y => by
      simp only [lowBits_glue]
      split_ifs <;> simp
    simp_rw [hrew, Finset.sum_ite_mem, Finset.univ_inter]
    exact stabHSPPostKet_prob_outside_approx_ge hm H K hH hK hK_sub hK_ne φ ε_orth hε_orth
      hinv hnorm horth_approx
  have hdiff := born_sub_le_two_mul_ketNorm Ψ' (stabHSPPostKet φ) Φ hΦ hΨ'_norm hideal_norm
    (fun w => if lowBits m r w ∈ xorOrth H \ K then (1 : ℝ) else 0)
    (fun w => by split_ifs <;> norm_num)
  simp_rw [mul_comm (‖Ψ' _‖ ^ 2), mul_comm (‖stabHSPPostKet φ _‖ ^ 2)] at hdiff
  have habs := abs_sub_le_iff.mp hdiff
  linarith

end QL.MLKEMn256

end
