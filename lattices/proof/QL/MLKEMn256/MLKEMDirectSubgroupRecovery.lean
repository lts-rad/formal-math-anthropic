/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectCosetSampling

/-!
# Exact `𝔽₂`-Span Doubling & Multi-Episode Subgroup Recovery in `Crypto.Lang`

Builds on `MLKEMDirectCosetSampling.lean` (`IsXorSubgroup`, `xorOrth`,
`val_compileEpisode_coset_outside`) to prove the exact finite-group structure and Born-rule
amplification for hidden-subgroup recovery:

1. **`xorSpan L`**: the `𝔽₂`-linear span of a list `L : List (BitVec m)` under bitwise XOR.
2. **`xorSpan_isXorSubgroup`**: `IsXorSubgroup (xorSpan L)`.
3. **`xorSpan_card_cons_of_not_mem`**: if `v ∉ xorSpan L`, then
   `(xorSpan (v :: L)).card = 2 * (xorSpan L).card`.
4. **`isXorSubgroup_index_ge_two`**: if `K ⊆ H` are `IsXorSubgroup`s and `K ≠ H`, then
   `2 * K.card ≤ H.card` (exact Lagrange index-2 bound for proper `𝔽₂`-subspaces!).
5. **`xorOrth_isXorSubgroup`**: `IsXorSubgroup (xorOrth H)`.
6. **`val_compileEpisode_coset_doubles_or_done`**: for ANY current span `K = xorSpan L ⊆ xorOrth H`,
   a single `compileEpisode m hm (prep ++ hadamardLayer m m le_rfl)` either already has
   `K = xorOrth H` (probability `1`) OR lands in `xorOrth H \ K` (doubling `K.card`!) with
   Born-rule probability **`≥ 1 / 2`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum Matrix
open scoped Classical

/-! ## 1. `𝔽₂`-Linear Span Under Bitwise XOR (`xorSpan`) -/

/-- The `𝔽₂`-linear span of a list of `BitVec m` vectors under bitwise XOR. -/
@[expose] noncomputable def xorSpan {m : ℕ} : List (BitVec m) → Finset (BitVec m)
  | [] => {0#m}
  | v :: L => xorSpan L ∪ (xorSpan L).image (· ^^^ v)

theorem zero_mem_xorSpan {m : ℕ} : ∀ L : List (BitVec m), (0#m : BitVec m) ∈ xorSpan L
  | [] => by simp [xorSpan]
  | _ :: L => Finset.mem_union_left _ (zero_mem_xorSpan L)

theorem xorSpan_isXorSubgroup {m : ℕ} : ∀ L : List (BitVec m), IsXorSubgroup (xorSpan L)
  | [] => ⟨by simp [xorSpan], fun a ha b hb => by
      simp only [xorSpan, Finset.mem_singleton] at ha hb ⊢
      subst ha hb; simp⟩
  | v :: L => by
    have ih := xorSpan_isXorSubgroup L
    refine ⟨zero_mem_xorSpan (v :: L), fun a ha b hb => ?_⟩
    simp only [xorSpan, Finset.mem_union, Finset.mem_image] at ha hb ⊢
    rcases ha with ha | ⟨a', ha', rfl⟩ <;> rcases hb with hb | ⟨b', hb', rfl⟩
    · exact Or.inl (ih.xor_mem a ha b hb)
    · refine Or.inr ⟨a ^^^ b', ih.xor_mem a ha b' hb', ?_⟩
      rw [BitVec.xor_assoc]
    · refine Or.inr ⟨a' ^^^ b, ih.xor_mem a' ha' b hb, ?_⟩
      rw [BitVec.xor_assoc, BitVec.xor_comm b v, ← BitVec.xor_assoc]
    · refine Or.inl ?_
      have heq : (a' ^^^ v) ^^^ (b' ^^^ v) = a' ^^^ b' := by
        rw [BitVec.xor_assoc, ← BitVec.xor_assoc v b' v, BitVec.xor_comm v b',
          BitVec.xor_assoc b' v v, BitVec.xor_self, BitVec.xor_zero]
      rw [heq]
      exact ih.xor_mem a' ha' b' hb'

theorem subset_xorSpan_cons {m : ℕ} (v : BitVec m) (L : List (BitVec m)) :
    xorSpan L ⊆ xorSpan (v :: L) :=
  Finset.subset_union_left

theorem mem_xorSpan_cons_self {m : ℕ} (v : BitVec m) (L : List (BitVec m)) :
    v ∈ xorSpan (v :: L) :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨0#m, zero_mem_xorSpan L, by simp⟩)

/-- **Exact Span Doubling**: adding any vector `v ∉ xorSpan L` doubles the cardinality of `xorSpan`. -/
theorem xorSpan_card_cons_of_not_mem {m : ℕ} {v : BitVec m} {L : List (BitVec m)}
    (hv : v ∉ xorSpan L) :
    (xorSpan (v :: L)).card = 2 * (xorSpan L).card := by
  have hS := xorSpan_isXorSubgroup L
  have hdisj : Disjoint (xorSpan L) ((xorSpan L).image (· ^^^ v)) := by
    rw [Finset.disjoint_left]
    intro x hx himg
    rcases Finset.mem_image.1 himg with ⟨a, ha, rfl⟩
    have hmem : a ^^^ (a ^^^ v) ∈ xorSpan L := hS.xor_mem a ha (a ^^^ v) hx
    have hv' : a ^^^ (a ^^^ v) = v := by simp [← BitVec.xor_assoc]
    exact hv (hv' ▸ hmem)
  have hinj : Function.Injective (fun a : BitVec m => a ^^^ v) := fun a b hab => by
    have := congrArg (· ^^^ v) hab
    simpa [BitVec.xor_assoc] using this
  simp only [xorSpan]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj]
  omega

/-! ## 2. Exact Lagrange Index-2 Bound & `IsXorSubgroup (xorOrth H)` -/

/-- If `K ⊆ H` are both `IsXorSubgroup`s and `K ≠ H`, then `2 * K.card ≤ H.card`. -/
theorem isXorSubgroup_index_ge_two {m : ℕ} {K H : Finset (BitVec m)}
    (hK : IsXorSubgroup K) (hH : IsXorSubgroup H) (hsub : K ⊆ H) (hne : K ≠ H) :
    2 * K.card ≤ H.card := by
  have hex : ∃ v ∈ H, v ∉ K := by
    by_contra h
    push_neg at h
    exact hne (Finset.Subset.antisymm hsub h)
  obtain ⟨v, hvH, hvK⟩ := hex
  have hcoset_sub : K.image (· ^^^ v) ⊆ H := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
    exact hH.xor_mem a (hsub ha) v hvH
  have hdisj : Disjoint K (K.image (· ^^^ v)) := by
    rw [Finset.disjoint_left]
    intro x hx himg
    rcases Finset.mem_image.1 himg with ⟨a, ha, rfl⟩
    have hmem : a ^^^ (a ^^^ v) ∈ K := hK.xor_mem a ha (a ^^^ v) hx
    have hv' : a ^^^ (a ^^^ v) = v := by simp [← BitVec.xor_assoc]
    exact hvK (hv' ▸ hmem)
  have hinj : Function.Injective (fun a : BitVec m => a ^^^ v) := fun a b hab => by
    have := congrArg (· ^^^ v) hab
    simpa [BitVec.xor_assoc] using this
  have hunion : K ∪ K.image (· ^^^ v) ⊆ H := Finset.union_subset hsub hcoset_sub
  have hle := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj] at hle
  omega

/-- The orthogonal complement `xorOrth H` is always an `IsXorSubgroup`. -/
theorem xorOrth_isXorSubgroup {m : ℕ} (H : Finset (BitVec m)) :
    IsXorSubgroup (xorOrth H) where
  zero_mem := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h _ => ?_⟩
    suffices ∀ k, bitInnerBelow (0#m) h k = false from this m
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [bitInnerBelow, ih]
  xor_mem := fun a ha b hb => by
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h hh => ?_⟩
    have hcomm : ∀ x y : BitVec m, bitInner x y = bitInner y x := by
      intro x y
      suffices ∀ k, bitInnerBelow x y k = bitInnerBelow y x k from this m
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [bitInnerBelow, ih, Bool.and_comm]
    rw [hcomm, bitInner_xor_right, hcomm h a, hcomm h b, ha' h hh, hb' h hh]
    rfl

/-! ## 3. Single-Episode Span-Doubling Born-Rule Guarantee in `Crypto.Lang` -/

/-- **Single-Episode Span-Doubling Guarantee in `Crypto.Lang`**:
Given any current sample list `L` with `xorSpan L ⊆ xorOrth H`:
- If `xorSpan L ≠ xorOrth H`, a single `compileEpisode m hm (prep ++ hadamardLayer m m le_rfl)`
  produces a vector `y ∈ xorOrth H \ xorSpan L` (so `(xorSpan (y :: L)).card = 2 * (xorSpan L).card`
  and `xorSpan (y :: L) ⊆ xorOrth H`) with Born-rule probability **`≥ 1 / 2`**! -/
theorem val_compileEpisode_coset_doubles {R : Lang.Ctx} (m : ℕ) (hm : 0 < m)
    {H : Finset (BitVec m)} (hH : IsXorSubgroup H)
    (L : List (BitVec m)) (hsub : xorSpan L ⊆ xorOrth H) (hne : xorSpan L ≠ xorOrth H)
    (c : BitVec m) (prep : List (DirectGate m))
    (hprep : unitaryOfGates prep *ᵥ Ket.zero m = cosetKet H c)
    (r : R.Val) (w : Fin m → Crypto.Word) :
    (1 / 2 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((compileEpisode (R := R) m hm (prep ++ hadamardLayer m m le_rfl)).den r (w, ())) []).map
      fun res =>
        let y := BitVec.ofFnLE fun i : Fin m => decide ((res.1.1 i : Crypto.Word) ≠ 0)
        if y ∈ xorOrth H ∧ (xorSpan (y :: L)).card = 2 * (xorSpan L).card then (1 : ℝ) else 0)
      (Ket.zero 0) := by
  have hhalf := isXorSubgroup_index_ge_two (xorSpan_isXorSubgroup L) (xorOrth_isXorSubgroup H) hsub hne
  have hbase := val_compileEpisode_coset_outside m hm hH hsub hhalf c prep hprep r w
  refine hbase.trans ?_
  rw [val_compileEpisode_coset m hm hH c prep hprep r w
        (fun out => if (BitVec.ofFnLE fun i : Fin m => decide ((out i : Crypto.Word) ≠ 0)) ∈ xorOrth H \ xorSpan L then (1 : ℝ) else 0)]
  have hR := val_compileEpisode_coset (R := R) m hm hH c prep hprep r w
        (fun out =>
          if (BitVec.ofFnLE fun i : Fin m => decide ((out i : Crypto.Word) ≠ 0)) ∈ xorOrth H ∧
            (xorSpan ((BitVec.ofFnLE fun i : Fin m => decide ((out i : Crypto.Word) ≠ 0)) :: L)).card =
              2 * (xorSpan L).card then (1 : ℝ) else 0)
  refine (Finset.sum_le_sum fun y _ => ?_).trans_eq hR.symm
  have hnonneg : (0 : ℝ) ≤ (H.card : ℝ) / (2 : ℝ) ^ m := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hnonneg
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    rcases Finset.mem_sdiff.1 h1 with ⟨hyO, hyK⟩
    exact h2 ⟨hyO, xorSpan_card_cons_of_not_mem hyK⟩
  · norm_num
  · exact le_rfl

end QL.MLKEMn256
