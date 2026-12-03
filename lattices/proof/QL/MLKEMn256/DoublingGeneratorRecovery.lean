/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.DoublingStateConversion

/-!
# Exact Pontryagin Duality & Bottom-Up Generator Recovery for the Doubling-Exponent Tower

Proves the algebraic & group-theoretic generator-recovery engine for the 4-level doubling-exponent
congruence tower (`doublingSub q 0 ≥ doublingSub q 1 ≥ doublingSub q 2 ≥ doublingSub q 3 ≥ doublingSub q 4`):

1. **`card_mul_card_orthoComp`**: For every subgroup `H : AddSubgroup (Fin D → ZMod N)`,
   `Fintype.card H * Fintype.card (orthoComp H) = N ^ D`.
2. **`orthoComp_orthoComp`**: Exact Pontryagin double-duality `orthoComp (orthoComp H) = H`.
   Hence recovering a generating set of `orthoComp (h.preimage hA')` from `abelianSampleOp`
   uniquely determines `h.preimage hA'`.
3. **`abelianLayer_lift_generators`**: Lifting a generating set of `h.preimage hA'` through `φ`
   together with generators of `K ⊓ A'` generates `K ⊓ A`.
4. **`doublingTower_generators_recover`**: Iterating `abelianLayer_lift_generators` across levels
   `k = 3, 2, 1, 0` recovers a generating set of `K ⊓ doublingSub q 0` from the 4 abelian levels
   and `K ⊓ doublingSub q 4`.
-/

@[expose] public section

namespace QL.MLKEMn256

open Complex Matrix BigOperators

/-! ## 1. Exact Pontryagin Duality on `(ℤ / N ℤ)^D` -/

section Pontryagin

variable {D N : ℕ} [NeZero N]

private lemma sum_rootOfUnity_all_chars (x : Fin D → ZMod N) :
    ∑ η : Fin D → ZMod N, rootOfUnity N (∑ i : Fin D, (η i).val * (x i).val) =
      if x = 0 then ((N ^ D : ℕ) : ℂ) else 0 := by
  have hrou_add : ∀ a b : ℕ, rootOfUnity N (a + b) = rootOfUnity N a * rootOfUnity N b := fun a b => by
    unfold rootOfUnity; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hrou_prod : ∀ f : Fin D → ℕ,
      rootOfUnity N (∑ i : Fin D, f i) = ∏ i : Fin D, rootOfUnity N (f i) := fun f => by
    classical
    induction (Finset.univ : Finset (Fin D)) using Finset.induction_on with
    | empty => simp [rootOfUnity]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hrou_add, ih]
  have hfactor :
      (∑ η : Fin D → ZMod N, rootOfUnity N (∑ i : Fin D, (η i).val * (x i).val)) =
      ∏ i : Fin D, ∑ a : ZMod N, rootOfUnity N (a.val * (x i).val) := by
    simp_rw [hrou_prod]
    exact (Fintype.prod_sum (fun i (a : ZMod N) => rootOfUnity N (a.val * (x i).val))).symm
  rw [hfactor]
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte, Pi.zero_apply, ZMod.val_zero, mul_zero, rootOfUnity, Nat.cast_zero,
      mul_zero, zero_div, Complex.exp_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, Finset.prod_const, Fintype.card_fin, Nat.cast_pow]
  · simp only [hx, ↓reduceIte]
    have hex : ∃ i : Fin D, x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    -- Show `∑ a : ZMod N, rootOfUnity N (a.val * (x i₀).val) = 0`.
    set S : ℂ := ∑ a : ZMod N, rootOfUnity N (a.val * (x i₀).val)
    set ω : ℂ := rootOfUnity N (x i₀).val
    have hω_ne : ω ≠ 1 := by
      intro h1
      have h1' : rootOfUnity N (x i₀).val = 1 := h1
      rw [rootOfUnity, Complex.exp_eq_one_iff] at h1'
      obtain ⟨k, hk⟩ := h1'
      have hI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
      have hC : ((x i₀).val : ℂ) / (N : ℂ) = (k : ℂ) := by
        apply mul_right_cancel₀ hI; linear_combination hk
      have hval : ((x i₀).val : ℝ) = (k : ℝ) * (N : ℝ) := by
        exact_mod_cast (div_eq_iff hN).1 hC
      have hlt : (x i₀).val < N := ZMod.val_lt _
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
      have hk0 : k = 0 := by
        have hge : (0 : ℝ) ≤ (k : ℝ) * (N : ℝ) := by rw [← hval]; positivity
        have hltR : (k : ℝ) * (N : ℝ) < (N : ℝ) := by rw [← hval]; exact_mod_cast hlt
        have hk_ge : (0 : ℤ) ≤ k := by exact_mod_cast nonneg_of_mul_nonneg_left hge hNpos
        have hk_lt : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith)
        omega
      rw [hk0, Int.cast_zero, zero_mul] at hval
      exact hi₀ ((ZMod.val_eq_zero _).1 (by exact_mod_cast hval))
    have hrou_mod : ∀ a : ℕ, rootOfUnity N (a % N) = rootOfUnity N a := fun a => by
      have hdiv : a = N * (a / N) + a % N := (Nat.div_add_mod a N).symm
      have hself : rootOfUnity N (N * (a / N)) = 1 := by
        unfold rootOfUnity
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
        have hmul : 2 * ↑Real.pi * Complex.I * ↑(N * (a / N)) / ↑N =
            ↑(a / N) * (2 * ↑Real.pi * Complex.I) := by push_cast; field_simp
        rw [hmul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      conv_rhs => rw [hdiv, hrou_add, hself, one_mul]
    have hshift : S = ω * S := by
      calc S = ∑ a : ZMod N, rootOfUnity N ((a + 1).val * (x i₀).val) :=
            (Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
              (fun a : ZMod N => rootOfUnity N (a.val * (x i₀).val))).symm
        _ = ∑ a : ZMod N, ω * rootOfUnity N (a.val * (x i₀).val) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [mul_comm ω, ← hrou_add, ← hrou_mod ((a + 1).val * (x i₀).val),
              ← hrou_mod (a.val * (x i₀).val + (x i₀).val)]
            congr 1
            have hmod : (((a + 1).val * (x i₀).val : ℕ) : ZMod N) =
                ((a.val * (x i₀).val + (x i₀).val : ℕ) : ZMod N) := by
              push_cast; simp only [ZMod.natCast_zmod_val]; ring
            have h1 := congrArg ZMod.val hmod
            simpa only [ZMod.val_natCast] using h1
        _ = ω * S := by rw [← Finset.mul_sum]
    exact (mul_eq_zero.1 (by linear_combination hshift : (1 - ω) * S = 0)).resolve_left
      (sub_ne_zero.2 hω_ne.symm)

/-- **Exact Dual-Size Identity on `(ℤ / N ℤ)^D`**:
For every `H : AddSubgroup (Fin D → ZMod N)`, `Nat.card H * Nat.card (orthoComp H) = N ^ D`. -/
theorem card_mul_card_orthoComp (H : AddSubgroup (Fin D → ZMod N)) :
    Nat.card H * Nat.card (orthoComp H) = N ^ D := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hrou_add : ∀ a b : ℕ, rootOfUnity N (a + b) = rootOfUnity N a * rootOfUnity N b := fun a b => by
    unfold rootOfUnity; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hrou_mod : ∀ a : ℕ, rootOfUnity N (a % N) = rootOfUnity N a := fun a => by
    have hdiv : a = N * (a / N) + a % N := (Nat.div_add_mod a N).symm
    have hself : rootOfUnity N (N * (a / N)) = 1 := by
      unfold rootOfUnity
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
      have hmul : 2 * ↑Real.pi * Complex.I * ↑(N * (a / N)) / ↑N =
          ↑(a / N) * (2 * ↑Real.pi * Complex.I) := by push_cast; field_simp
      rw [hmul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    conv_rhs => rw [hdiv, hrou_add, hself, one_mul]
  have hrou_eq : ∀ (η x : Fin D → ZMod N),
      rootOfUnity N (∑ i : Fin D, (η i).val * (x i).val) =
      rootOfUnity N (∑ i : Fin D, η i * x i).val := fun η x => by
    rw [← hrou_mod (∑ i : Fin D, (η i).val * (x i).val),
      ← hrou_mod (∑ i : Fin D, η i * x i).val]
    congr 1
    have hmod : ((∑ i : Fin D, (η i).val * (x i).val : ℕ) : ZMod N) =
        (((∑ i : Fin D, η i * x i).val : ℕ) : ZMod N) := by
      push_cast; simp only [ZMod.natCast_zmod_val]
    have h1 := congrArg ZMod.val hmod
    simpa only [ZMod.val_natCast] using h1
  -- Double sum `∑ η, ∑ x : H, ω^(η ⬝ᵥ x)` evaluated both ways.
  have h1 : (∑ η : Fin D → ZMod N, ∑ x : H,
      rootOfUnity N (∑ i : Fin D, (η i).val * (x.1 i).val)) =
      ((Fintype.card H * Fintype.card (orthoComp H) : ℕ) : ℂ) := by
    have hinner : ∀ η : Fin D → ZMod N,
        (∑ x : H, rootOfUnity N (∑ i : Fin D, (η i).val * (x.1 i).val)) =
        if η ∈ orthoComp H then (Fintype.card H : ℂ) else 0 := fun η => by
      simp_rw [hrou_eq]
      exact sum_rootOfUnity_subgroup D N H η
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_mul, mul_comm]
    congr 1
    have hcard : (Finset.univ.filter (fun η : Fin D → ZMod N => η ∈ orthoComp H)).card =
        Fintype.card (orthoComp H) := by
      rw [Fintype.card_subtype]
    exact_mod_cast hcard
  have h2 : (∑ η : Fin D → ZMod N, ∑ x : H,
      rootOfUnity N (∑ i : Fin D, (η i).val * (x.1 i).val)) = ((N ^ D : ℕ) : ℂ) := by
    rw [Finset.sum_comm]
    simp_rw [sum_rootOfUnity_all_chars]
    rw [Finset.sum_eq_single (⟨0, H.zero_mem⟩ : H)]
    · simp
    · intro x _ hne
      have hx0 : x.1 ≠ 0 := fun h => hne (Subtype.ext h)
      simp [hx0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hC : ((Fintype.card H * Fintype.card (orthoComp H) : ℕ) : ℂ) = ((N ^ D : ℕ) : ℂ) :=
    h1.symm.trans h2
  exact_mod_cast hC

/-- **Exact Pontryagin Double-Duality on `(ℤ / N ℤ)^D`**:
`orthoComp (orthoComp H) = H` for every subgroup `H : AddSubgroup (Fin D → ZMod N)`. -/
theorem orthoComp_orthoComp (H : AddSubgroup (Fin D → ZMod N)) :
    orthoComp (orthoComp H) = H := by
  classical
  have hle : H ≤ orthoComp (orthoComp H) := fun x hx η hη => by
    have := hη x hx
    simpa [mul_comm] using this
  have hcard : Fintype.card (orthoComp (orthoComp H)) = Fintype.card H := by
    have h1 := card_mul_card_orthoComp H
    have h2 := card_mul_card_orthoComp (orthoComp H)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1 h2
    have hpos : 0 < Fintype.card (orthoComp H) :=
      Fintype.card_pos_iff.2 ⟨⟨0, (orthoComp H).zero_mem⟩⟩
    have hmul : Fintype.card (orthoComp (orthoComp H)) * Fintype.card (orthoComp H) =
        Fintype.card H * Fintype.card (orthoComp H) := by
      rw [mul_comm (Fintype.card (orthoComp (orthoComp H))), h2, h1]
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  ext x
  constructor
  · intro hx
    by_contra hnx
    have hlt : Fintype.card H < Fintype.card (orthoComp (orthoComp H)) := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact hle hy
      · intro heq
        have hxmem : x ∈ Finset.univ.filter (fun y => y ∈ orthoComp (orthoComp H)) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
        rw [← heq] at hxmem
        exact hnx (Finset.mem_filter.1 hxmem).2
    omega
  · exact fun hx => hle hx

end Pontryagin

/-! ## 2. Bottom-Up Generator Lifting Across `AbelianLayer` & the 4-Level Doubling Tower -/

section GeneratorLifting

variable {G : Type*} [Group G]

/-- **Single-Layer Generator Lifting**:
Given `h : AbelianLayer A A' N D φ`, a subgroup `K : Subgroup G` with `A' ≤ K`, a set `S'`
generating `K ⊓ A'`, and a set `S_H` generating `h.preimage hA'`, the union `S' ∪ φ '' S_H`
generates `K ⊓ A`. -/
theorem abelianLayer_lift_generators {A A' K : Subgroup G} {N D : ℕ}
    {φ : (Fin D → ZMod N) → G} (h : AbelianLayer A A' N D φ) (hA' : A' ≤ K)
    {S' : Set G} (hS' : Subgroup.closure S' = K ⊓ A')
    {S_H : Set (Fin D → ZMod N)} (hSH : AddSubgroup.closure S_H = h.preimage hA') :
    Subgroup.closure (S' ∪ φ '' S_H) = K ⊓ A := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro g (hg | ⟨z, hz, rfl⟩)
    · have hg' : g ∈ K ⊓ A' := hS' ▸ Subgroup.subset_closure hg
      exact ⟨hg'.1, h.le hg'.2⟩
    · have hz' : z ∈ h.preimage hA' := hSH ▸ AddSubgroup.subset_closure hz
      exact ⟨(h.mem_preimage hA' z).1 hz', h.mem z⟩
  · -- First show `K ⊓ A' ≤ closure (S' ∪ φ '' S_H)` and `∀ z ∈ h.preimage hA', φ z ∈ closure`.
    have hKA' : K ⊓ A' ≤ Subgroup.closure (S' ∪ φ '' S_H) := by
      rw [← hS']
      exact Subgroup.closure_mono Set.subset_union_left
    have hφ_mem : ∀ z ∈ h.preimage hA', φ z ∈ Subgroup.closure (S' ∪ φ '' S_H) := by
      intro z hz
      rw [← hSH] at hz
      induction hz using AddSubgroup.closure_induction with
      | mem x hx => exact Subgroup.subset_closure (Set.mem_union_right _ ⟨x, hx, rfl⟩)
      | zero => exact hKA' ⟨hA' h.zero_mem, h.zero_mem⟩
      | add x y _ _ ihx ihy =>
        have hmul := h.hom x y
        -- `(φ (x + y))⁻¹ * (φ x * φ y) ∈ A'`, so `φ (x + y) = (φ x * φ y) * ((φ (x + y))⁻¹ * (φ x * φ y))⁻¹`.
        have herr : ((φ (x + y))⁻¹ * (φ x * φ y))⁻¹ ∈ Subgroup.closure (S' ∪ φ '' S_H) :=
          Subgroup.inv_mem _ (hKA' ⟨hA' hmul, hmul⟩)
        have heq : φ (x + y) = (φ x * φ y) * ((φ (x + y))⁻¹ * (φ x * φ y))⁻¹ := by group
        rw [heq]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ ihx ihy) herr
      | neg x _ ihx =>
        have hmul := h.hom x (-x)
        rw [add_neg_cancel] at hmul
        -- `(φ 0)⁻¹ * (φ x * φ (-x)) ∈ A'`, so `φ (-x) = (φ x)⁻¹ * φ 0 * ((φ 0)⁻¹ * (φ x * φ (-x)))`.
        have h0 : φ 0 ∈ Subgroup.closure (S' ∪ φ '' S_H) := hKA' ⟨hA' h.zero_mem, h.zero_mem⟩
        have herr : (φ 0)⁻¹ * (φ x * φ (-x)) ∈ Subgroup.closure (S' ∪ φ '' S_H) :=
          hKA' ⟨hA' hmul, hmul⟩
        have heq : φ (-x) = (φ x)⁻¹ * φ 0 * ((φ 0)⁻¹ * (φ x * φ (-x))) := by group
        rw [heq]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ ihx) h0) herr
    -- Now take any `g ∈ K ⊓ A`: by `h.onto`, `∃ z, g * (φ z)⁻¹ ∈ A'`.
    intro g ⟨hgK, hgA⟩
    obtain ⟨z, hzA'⟩ := h.onto g hgA
    have hφzK : φ z ∈ K := by
      have h1 : (g * (φ z)⁻¹)⁻¹ * g ∈ K := K.mul_mem (K.inv_mem (hA' hzA')) hgK
      simpa [mul_assoc] using h1
    have hzH : z ∈ h.preimage hA' := (h.mem_preimage hA' z).2 hφzK
    have heq : g = (g * (φ z)⁻¹) * φ z := by group
    rw [heq]
    exact Subgroup.mul_mem _ (hKA' ⟨hA' hzA', hzA'⟩) (hφ_mem z hzH)

/-- **Dedekind Modular Law for Normal Subquotient Layers**:
For any subgroup `H : Subgroup G` (NOT assumed to contain `A'`), `A' ≤ A`, and `A'.Normal`,
`(H ⊔ A') ⊓ A = (H ⊓ A) ⊔ A'`. -/
theorem modular_subquotient_eq {A A' H : Subgroup G} (hAA' : A' ≤ A) [hN : A'.Normal] :
    (H ⊔ A') ⊓ A = (H ⊓ A) ⊔ A' := by
  have hprod : ∀ g ∈ H ⊔ A', ∃ h ∈ H, ∃ a' ∈ A', h * a' = g := by
    intro g hg
    rw [Subgroup.sup_eq_closure_mul] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨h, hh, a', ha', rfl⟩
      exact ⟨h, hh, a', ha', rfl⟩
    | one => exact ⟨1, H.one_mem, 1, A'.one_mem, mul_one 1⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨h₁, hh₁, a₁, ha₁, rfl⟩ := ihx
      obtain ⟨h₂, hh₂, a₂, ha₂, rfl⟩ := ihy
      refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, (h₂⁻¹ * a₁ * h₂) * a₂,
        A'.mul_mem (by simpa [mul_assoc] using hN.conj_mem a₁ ha₁ h₂⁻¹) ha₂, ?_⟩
      group
    | inv x _ ihx =>
      obtain ⟨h, hh, a', ha', rfl⟩ := ihx
      refine ⟨h⁻¹, H.inv_mem hh, h * a'⁻¹ * h⁻¹,
        hN.conj_mem a'⁻¹ (A'.inv_mem ha') h, ?_⟩
      group
  apply le_antisymm
  · intro g ⟨hgHA', hgA⟩
    obtain ⟨h, hh, a', ha', rfl⟩ := hprod g hgHA'
    have hhA : h ∈ A := by
      have := A.mul_mem hgA (A.inv_mem (hAA' ha'))
      simpa [mul_assoc] using this
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨hh, hhA⟩) (Subgroup.mem_sup_right ha')
  · exact sup_le (inf_le_inf_right A le_sup_left) (le_inf le_sup_right hAA')

/-- **Non-Degenerate Single-Layer Sifted Lift (NO `A' ≤ H` assumption)**:
For ANY subgroup `H : Subgroup G` (NOT assumed to contain `A'`), `h : AbelianLayer A A' N D φ`:
- Let `H_mod := h.preimage (le_sup_right : A' ≤ H ⊔ A')` be the preimage of `H ⊔ A'` in `(ℤ / N ℤ)^D`.
- Suppose `S'` generates `H ⊓ A'`, and `S_lift ⊆ H ⊓ A` is a set of sifted elements whose
  cosets mod `A'` cover `H_mod` (i.e., `∀ z ∈ H_mod, ∃ g ∈ Subgroup.closure (S' ∪ S_lift), g * (φ z)⁻¹ ∈ A'`).
Then `Subgroup.closure (S' ∪ S_lift) = H ⊓ A`. -/
theorem abelianLayer_nondegenerate_sifted_lift {A A' H : Subgroup G} {N D : ℕ}
    {φ : (Fin D → ZMod N) → G} (h : AbelianLayer A A' N D φ)
    {S' S_lift : Set G} (hS' : Subgroup.closure S' = H ⊓ A')
    (hSlift_sub : S_lift ⊆ (H ⊓ A : Set G))
    (hcover : ∀ z ∈ h.preimage (le_sup_right : A' ≤ H ⊔ A'),
      ∃ g ∈ Subgroup.closure (S' ∪ S_lift), g * (φ z)⁻¹ ∈ A') :
    Subgroup.closure (S' ∪ S_lift) = H ⊓ A := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro g (hg | hg)
    · have hg' : g ∈ H ⊓ A' := hS' ▸ Subgroup.subset_closure hg
      exact ⟨hg'.1, h.le hg'.2⟩
    · exact hSlift_sub hg
  · have hHA' : H ⊓ A' ≤ Subgroup.closure (S' ∪ S_lift) := by
      rw [← hS']
      exact Subgroup.closure_mono Set.subset_union_left
    intro x ⟨hxH, hxA⟩
    obtain ⟨z, hzA'⟩ := h.onto x hxA
    have hφz : φ z ∈ H ⊔ A' := by
      have hxHA' : x ∈ H ⊔ A' := Subgroup.mem_sup_left hxH
      have h1 : (x * (φ z)⁻¹)⁻¹ * x ∈ H ⊔ A' :=
        (H ⊔ A').mul_mem ((H ⊔ A').inv_mem (Subgroup.mem_sup_right hzA')) hxHA'
      simpa [mul_assoc] using h1
    have hzHmod : z ∈ h.preimage (le_sup_right : A' ≤ H ⊔ A') :=
      (h.mem_preimage le_sup_right z).2 hφz
    obtain ⟨g, hgcl, hgzA'⟩ := hcover z hzHmod
    have hgH : g ∈ H := by
      have hgHA : g ∈ H ⊓ A := by
        have hle : Subgroup.closure (S' ∪ S_lift) ≤ H ⊓ A := by
          rw [Subgroup.closure_le]
          rintro u (hu | hu)
          · have hu' : u ∈ H ⊓ A' := hS' ▸ Subgroup.subset_closure hu
            exact ⟨hu'.1, h.le hu'.2⟩
          · exact hSlift_sub hu
        exact hle hgcl
      exact hgHA.1
    -- `x * g⁻¹ = (x * (φ z)⁻¹) * (g * (φ z)⁻¹)⁻¹ ∈ A'` and `x * g⁻¹ ∈ H`, so `x * g⁻¹ ∈ H ⊓ A'`.
    have hxgA' : x * g⁻¹ ∈ A' := by
      have h1 : (x * (φ z)⁻¹) * (g * (φ z)⁻¹)⁻¹ ∈ A' := A'.mul_mem hzA' (A'.inv_mem hgzA')
      simpa [mul_assoc] using h1
    have hxgH : x * g⁻¹ ∈ H := H.mul_mem hxH (H.inv_mem hgH)
    have heq : x = (x * g⁻¹) * g := by group
    rw [heq]
    exact Subgroup.mul_mem _ (hHA' ⟨hxgH, hxgA'⟩) hgcl

/-- **Non-Degenerate 4-Level Doubling-Tower Generator Recovery (NO `A_k ≤ H` assumptions)**:
For ANY arbitrary subgroup `H : Subgroup G` (NOT assumed to contain `A₁, A₂, A₃`!) and any
4-level `AbelianLayer` tower `A₀ ≥ A₁ ≥ A₂ ≥ A₃ ≥ A₄ = ⊥` (e.g., `doublingSub q 0..4`):
if at each level `k ∈ {0, 1, 2, 3}`, `S_k ⊆ H ⊓ A_k` is a set of sifted lifts covering
`h_k.preimage (le_sup_right : A_{k+1} ≤ H ⊔ A_{k+1})` modulo `A_{k+1}` (using lower-level
generators), then `Subgroup.closure (S₃ ∪ S₂ ∪ S₁ ∪ S₀) = H ⊓ A₀`. -/
theorem doublingTower_4level_nondegenerate_recovery {A₀ A₁ A₂ A₃ A₄ H : Subgroup G}
    {N₀ N₁ N₂ N₃ D : ℕ}
    {φ₀ : (Fin D → ZMod N₀) → G} {φ₁ : (Fin D → ZMod N₁) → G}
    {φ₂ : (Fin D → ZMod N₂) → G} {φ₃ : (Fin D → ZMod N₃) → G}
    (h₀ : AbelianLayer A₀ A₁ N₀ D φ₀) (h₁ : AbelianLayer A₁ A₂ N₁ D φ₁)
    (h₂ : AbelianLayer A₂ A₃ N₂ D φ₂) (h₃ : AbelianLayer A₃ A₄ N₃ D φ₃)
    (hA₄ : A₄ = ⊥)
    {S₃ S₂ S₁ S₀ : Set G}
    (hS₃_sub : S₃ ⊆ (H ⊓ A₃ : Set G))
    (hS₂_sub : S₂ ⊆ (H ⊓ A₂ : Set G))
    (hS₁_sub : S₁ ⊆ (H ⊓ A₁ : Set G))
    (hS₀_sub : S₀ ⊆ (H ⊓ A₀ : Set G))
    (hc₃ : ∀ z ∈ h₃.preimage (le_sup_right : A₄ ≤ H ⊔ A₄),
      ∃ g ∈ Subgroup.closure ((∅ : Set G) ∪ S₃), g * (φ₃ z)⁻¹ ∈ A₄)
    (hc₂ : ∀ z ∈ h₂.preimage (le_sup_right : A₃ ≤ H ⊔ A₃),
      ∃ g ∈ Subgroup.closure (S₃ ∪ S₂), g * (φ₂ z)⁻¹ ∈ A₃)
    (hc₁ : ∀ z ∈ h₁.preimage (le_sup_right : A₂ ≤ H ⊔ A₂),
      ∃ g ∈ Subgroup.closure ((S₃ ∪ S₂) ∪ S₁), g * (φ₁ z)⁻¹ ∈ A₂)
    (hc₀ : ∀ z ∈ h₀.preimage (le_sup_right : A₁ ≤ H ⊔ A₁),
      ∃ g ∈ Subgroup.closure (((S₃ ∪ S₂) ∪ S₁) ∪ S₀), g * (φ₀ z)⁻¹ ∈ A₁) :
    Subgroup.closure (((S₃ ∪ S₂) ∪ S₁) ∪ S₀) = H ⊓ A₀ := by
  have hbot : Subgroup.closure (∅ : Set G) = H ⊓ A₄ := by
    rw [hA₄, Subgroup.closure_empty, inf_bot_eq]
  have c3 : Subgroup.closure S₃ = H ⊓ A₃ := by
    simpa [Set.empty_union] using abelianLayer_nondegenerate_sifted_lift h₃ hbot hS₃_sub hc₃
  have c2 : Subgroup.closure (S₃ ∪ S₂) = H ⊓ A₂ :=
    abelianLayer_nondegenerate_sifted_lift h₂ c3 hS₂_sub hc₂
  have c1 : Subgroup.closure ((S₃ ∪ S₂) ∪ S₁) = H ⊓ A₁ :=
    abelianLayer_nondegenerate_sifted_lift h₁ c2 hS₁_sub hc₁
  exact abelianLayer_nondegenerate_sifted_lift h₀ c1 hS₀_sub hc₀

end GeneratorLifting

end QL.MLKEMn256
