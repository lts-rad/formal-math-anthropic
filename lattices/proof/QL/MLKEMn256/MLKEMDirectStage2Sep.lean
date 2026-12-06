/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectStage2Hides

/-!
# Stage 2a Overlap-to-`ApproxHides` Criteria, Lagrange Subgroup `1/2`-Hiding & `ν = 8` Tensor Costs

Provides the clean mathematical criteria discharging `ApproxHides ... (1 / 2)` (and hence
`ApproxHides ... (1 / 256)` at `ν = 8` copies via `approxHides_pow`) on `mlkemBitVecRep u n k hk`:

1. **`approxHides_gaussBallKet_of_overlap_le`**: direct inner-product overlap criterion for
   `gaussBallKet u n k S w` (without needing to expand `(f z - f (π g⁻¹ z))^2`), plus
   `approxHides_gaussBallKet_pow8_of_half` (`c ≤ 1 / 2 ⟹ c ^ 8 ≤ 1 / 256`).
2. **`stabAddSubgroup`** & **`approxHides_uniformSubgroup_half`**: for ANY additive subgroup
   `L ≤ (Fin u → Negacyclic (ZMod (2 ^ k)) n)`, Lagrange's theorem (`2 * |L ∩ g⁻¹·L| ≤ |L|`
   whenever `g ∉ Stab(L)`) proves unconditional `1 / 2`-hiding of the uniform state `ψ_L` on
   `L` under `mlkemBitVecRep u n k hk`, and `ν = 8` copies yield `ApproxHides ... (1 / 256)`!
3. **`mlkem512_ν8_episode_costs` / `_768` / `_1024`**: concrete arithmetic bounds for the
   `ν = 8`-copy amplified episodes across all three FIPS 203 ML-KEM parameter sets.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. Direct Inner-Product Overlap Criterion for `gaussBallKet` -/

/-- Direct inner-product overlap criterion for `gaussBallKet`:
if `g ∉ H` has real overlap `∑ z, gaussBallAmp z * gaussBallAmp (g⁻¹ · z) ≤ c`, then
`ApproxHides (mlkemBitVecRep u n k hk) H c (gaussBallKet u n k S w)`! -/
theorem approxHides_gaussBallKet_of_overlap_le (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (H : Subgroup (MLKEMUnitaryGroup u n k))
    (S : Finset (Fin u → Negacyclic ℤ n)) (w : (Fin u → Negacyclic ℤ n) → ℝ)
    (c : ℝ)
    (hw_nonneg : ∀ v ∈ S, 0 ≤ w v)
    (hZ : 0 < ∑ y : BitVec (ctrlActionRegWires u n k 0), gaussBallRaw u n k S w y ^ 2)
    (hlift : ∀ h ∈ H, ∃ φ : Equiv.Perm (Fin u → Negacyclic ℤ n),
      (∀ v, φ v ∈ S ↔ v ∈ S) ∧ (∀ v ∈ S, w (φ v) = w v) ∧
      (∀ v, modVec2pK u n k (φ v) = h.1.1 *ᵥ modVec2pK u n k v))
    (hoverlap : ∀ g : MLKEMUnitaryGroup u n k, g ∉ H →
      ∑ z : BitVec (ctrlActionRegWires u n k 0),
        gaussBallAmp u n k S w z *
          gaussBallAmp u n k S w (mlkemRegEquiv u n k hk g⁻¹ z) ≤ c) :
    ApproxHides (mlkemBitVecRep u n k hk) H c (gaussBallKet u n k S w) := by
  have hsep : ∀ g : MLKEMUnitaryGroup u n k, g ∉ H →
      2 * (1 - c) ≤ ∑ z : BitVec (ctrlActionRegWires u n k 0),
        (gaussBallAmp u n k S w z -
          gaussBallAmp u n k S w (mlkemRegEquiv u n k hk g⁻¹ z)) ^ 2 := by
    intro g hg
    have hid := sum_mul_perm_eq_one_sub_half_sq (gaussBallAmp u n k S w)
      (gaussBallAmp_norm_sq u n k S w hZ) (mlkemRegEquiv u n k hk g⁻¹)
    have hov := hoverlap g hg
    linarith
  have h := approxHides_gaussBallKet u n k hk H S w (1 - c) hw_nonneg hZ hlift hsep
  have hc : 1 - (1 - c) = c := by ring
  rwa [hc] at h

/-- `ν = 8` tensor amplification of any `1 / 2`-hiding `gaussBallKet` to `ε_orth = 1 / 256`! -/
theorem approxHides_gaussBallKet_pow8_of_half (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (H : Subgroup (MLKEMUnitaryGroup u n k))
    (S : Finset (Fin u → Negacyclic ℤ n)) (w : (Fin u → Negacyclic ℤ n) → ℝ)
    (hw_nonneg : ∀ v ∈ S, 0 ≤ w v)
    (hZ : 0 < ∑ y : BitVec (ctrlActionRegWires u n k 0), gaussBallRaw u n k S w y ^ 2)
    (hlift : ∀ h ∈ H, ∃ φ : Equiv.Perm (Fin u → Negacyclic ℤ n),
      (∀ v, φ v ∈ S ↔ v ∈ S) ∧ (∀ v ∈ S, w (φ v) = w v) ∧
      (∀ v, modVec2pK u n k (φ v) = h.1.1 *ᵥ modVec2pK u n k v))
    (hoverlap : ∀ g : MLKEMUnitaryGroup u n k, g ∉ H →
      ∑ z : BitVec (ctrlActionRegWires u n k 0),
        gaussBallAmp u n k S w z *
          gaussBallAmp u n k S w (mlkemRegEquiv u n k hk g⁻¹ z) ≤ 1 / 2) :
    ApproxHides (tensorRep (mlkemBitVecRep u n k hk) 8) H (1 / 256 : ℝ)
      (tensorState (gaussBallKet u n k S w) 8) := by
  have h1 := approxHides_gaussBallKet_of_overlap_le u n k hk H S w (1 / 2 : ℝ)
    hw_nonneg hZ hlift hoverlap
  have hpow := approxHides_pow (mlkemBitVecRep u n k hk) H (1 / 2 : ℝ)
    (gaussBallKet u n k S w) h1 8
  have hnum : ((1 : ℝ) / 2) ^ 8 = (1 / 256 : ℝ) := by norm_num
  rwa [hnum] at hpow

/-! ## 2. Unconditional Lagrange-Theorem `1 / 2`-Hiding for Any Additive Subgroup `L` -/

/-- Exact stabilizer subgroup in `MLKEMUnitaryGroup u n k` of an additive subgroup
`L ≤ (Fin u → Negacyclic (ZMod (2 ^ k)) n)`: `g ∈ stabAddSubgroup L ↔ ∀ v, g · v ∈ L ↔ v ∈ L`. -/
@[expose] def stabAddSubgroup (u n k : ℕ) [NeZero n]
    (L : AddSubgroup (Fin u → Negacyclic (ZMod (2 ^ k)) n)) :
    Subgroup (MLKEMUnitaryGroup u n k) where
  carrier := {g | ∀ v, g.1.1 *ᵥ v ∈ L ↔ v ∈ L}
  one_mem' := fun v => by simp
  mul_mem' := fun {a b} ha hb v => by
    change (a.1.1 * b.1.1) *ᵥ v ∈ L ↔ v ∈ L
    rw [← Matrix.mulVec_mulVec, ha, hb]
  inv_mem' := fun {g} hg v => by
    have hmul : g.1.1 *ᵥ (g⁻¹.1.1 *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec]
      have h1 : g.1.1 * g⁻¹.1.1 = 1 :=
        congrArg (fun x : MLKEMUnitaryGroup u n k => x.1.1) (mul_inv_cancel g)
      rw [h1, Matrix.one_mulVec]
    rw [← hg (g⁻¹.1.1 *ᵥ v), hmul]

/-- Uniform real amplitude on an additive subgroup `L` inside the `highBits = 0` slice of
`BitVec (ctrlActionRegWires u n k 0)`. -/
@[expose] noncomputable def unifSubgroupAmp (u n k : ℕ) [NeZero n]
    (L : AddSubgroup (Fin u → Negacyclic (ZMod (2 ^ k)) n))
    (z : BitVec (ctrlActionRegWires u n k 0)) : ℝ :=
  if highBits (u * n * k) (ctrlActionAuxWires u n k 0) z = 0#(ctrlActionAuxWires u n k 0) ∧
     decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) ∈ L then
    (Real.sqrt (Fintype.card L : ℝ))⁻¹
  else 0

/-- Complex ket corresponding to `unifSubgroupAmp`. -/
@[expose] noncomputable def unifSubgroupKet (u n k : ℕ) [NeZero n]
    (L : AddSubgroup (Fin u → Negacyclic (ZMod (2 ^ k)) n)) :
    Ket (ctrlActionRegWires u n k 0) :=
  fun z => (unifSubgroupAmp u n k L z : ℂ)

private lemma decodeVec_encodeVec (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (v : Fin u → Negacyclic (ZMod (2 ^ k)) n) :
    decodeVec u n k (encodeVec u n k v) = v := by
  funext i; simp only [decodeVec, vecSlice_encodeVec u n k hk, decodePoly_encodePoly n k hk]

private lemma card_inter_le_half_of_ne_card {α : Type} [AddCommGroup α] [Fintype α]
    (L L' : AddSubgroup α) (hcard : Fintype.card L' = Fintype.card L) (hne : L' ≠ L) :
    2 * Fintype.card (L ⊓ L' : AddSubgroup α) ≤ Fintype.card L := by
  have hle : (L ⊓ L' : AddSubgroup α) ≤ L := inf_le_left
  have hlt : (L ⊓ L' : AddSubgroup α) < L := by
    refine lt_of_le_of_ne hle fun heq => hne ?_
    have hL_le : L ≤ L' := by
      have : L ≤ L ⊓ L' := heq.symm.le
      exact this.trans inf_le_right
    apply le_antisymm
    · intro x hx
      by_contra hnx
      have hcard_lt : Fintype.card L < Fintype.card L' := by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy => by simpa using hL_le (by simpa using hy), fun h => hnx ?_⟩
        have hx' : x ∈ (Finset.univ.filter fun y => y ∈ L') := by simp [hx]
        rw [← h] at hx'
        simpa using hx'
      omega
    · exact hL_le
  have hdvd : Fintype.card (L ⊓ L' : AddSubgroup α) ∣ Fintype.card L := by
    simpa [Nat.card_eq_fintype_card] using AddSubgroup.card_dvd_of_le hle
  obtain ⟨q, hq⟩ := hdvd
  have hq_ge : 2 ≤ q := by
    by_contra hlt2
    have hq_pos : 0 < q := by
      have hpos := Fintype.card_pos (α := L)
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    have hq1 : q = 1 := by omega
    rw [hq1, mul_one] at hq
    have heq_card : Fintype.card (L ⊓ L' : AddSubgroup α) = Fintype.card L := hq.symm
    have heq : (L ⊓ L' : AddSubgroup α) = L := by
      apply le_antisymm hle
      intro x hx
      by_contra hnx
      have hcard_lt : Fintype.card (L ⊓ L' : AddSubgroup α) < Fintype.card L := by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy => by simpa using hle (by simpa using hy), fun h => hnx ?_⟩
        have hx' : x ∈ (Finset.univ.filter fun y => y ∈ L) := by simp [hx]
        rw [← h] at hx'
        simpa using hx'
      omega
    exact hlt.ne heq
  nlinarith

/-- **Unconditional Lagrange-Theorem `1 / 2`-Hiding**:
For ANY additive subgroup `L ≤ (Fin u → Negacyclic (ZMod (2 ^ k)) n)`, the uniform state
`unifSubgroupKet u n k L` satisfies `ApproxHides (mlkemBitVecRep u n k hk) (stabAddSubgroup u n k L) (1 / 2)`! -/
theorem approxHides_unifSubgroupKet_half (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (L : AddSubgroup (Fin u → Negacyclic (ZMod (2 ^ k)) n)) :
    ApproxHides (mlkemBitVecRep u n k hk) (stabAddSubgroup u n k L) (1 / 2 : ℝ)
      (unifSubgroupKet u n k L) := by
  have hL_pos : (0 : ℝ) < (Fintype.card L : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := L)
  have hnorm : ∑ z : BitVec (ctrlActionRegWires u n k 0), unifSubgroupAmp u n k L z ^ 2 = 1 := by
    have hfilt : ∑ z : BitVec (ctrlActionRegWires u n k 0), unifSubgroupAmp u n k L z ^ 2 =
        ((Finset.univ.filter fun z : BitVec (u * n * k + ctrlActionAuxWires u n k 0) =>
          highBits (u * n * k) (ctrlActionAuxWires u n k 0) z = 0#(ctrlActionAuxWires u n k 0) ∧
          decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) ∈ L).card : ℝ) *
          ((Real.sqrt (Fintype.card L : ℝ))⁻¹) ^ 2 := by
      have hpt : ∀ z : BitVec (ctrlActionRegWires u n k 0), unifSubgroupAmp u n k L z ^ 2 =
          if highBits (u * n * k) (ctrlActionAuxWires u n k 0) z = 0#(ctrlActionAuxWires u n k 0) ∧
             decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) ∈ L then
            ((Real.sqrt (Fintype.card L : ℝ))⁻¹) ^ 2
          else 0 := fun z => by unfold unifSubgroupAmp; split_ifs <;> simp
      simp_rw [hpt]
      change ∑ z : BitVec (u * n * k + ctrlActionAuxWires u n k 0),
        (if highBits (u * n * k) (ctrlActionAuxWires u n k 0) z = 0#(ctrlActionAuxWires u n k 0) ∧
            decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) ∈ L then
          ((Real.sqrt (Fintype.card L : ℝ))⁻¹) ^ 2
        else 0) = _
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : (Finset.univ.filter fun z : BitVec (u * n * k + ctrlActionAuxWires u n k 0) =>
        highBits (u * n * k) (ctrlActionAuxWires u n k 0) z = 0#(ctrlActionAuxWires u n k 0) ∧
        decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) ∈ L).card =
        Fintype.card L := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij
        (fun z _ => decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z))
        (fun z hz => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz.2)
        ?_ ?_
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
        have hlow : lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z₁ =
            lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z₂ := by
          have := congrArg (encodeVec u n k) heq
          rwa [encodeVec_decodeVec u n k hk, encodeVec_decodeVec u n k hk] at this
        rw [← glue_low_high z₁, ← glue_low_high z₂, hlow, hz₁.1, hz₂.1]
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨glue (encodeVec u n k v) 0#(ctrlActionAuxWires u n k 0), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, highBits_glue _ _, ?_⟩
          rw [lowBits_glue, decodeVec_encodeVec u n k hk]
          exact hv
        · rw [lowBits_glue, decodeVec_encodeVec u n k hk]
    rw [hfilt, hcard_eq, inv_pow, Real.sq_sqrt hL_pos.le, mul_inv_cancel₀ hL_pos.ne']
  have hinv : ∀ h ∈ stabAddSubgroup u n k L, ∀ z : BitVec (ctrlActionRegWires u n k 0),
      unifSubgroupAmp u n k L (mlkemRegEquiv u n k hk h⁻¹ z) = unifSubgroupAmp u n k L z := by
    intro h hh z
    have hhi : highBits (u * n * k) (ctrlActionAuxWires u n k 0) (mlkemRegEquiv u n k hk h⁻¹ z) =
        highBits (u * n * k) (ctrlActionAuxWires u n k 0) z := by
      change highBits _ _ (mlkemRegPerm u n k h⁻¹ z) = _
      unfold mlkemRegPerm; rw [highBits_glue]
    have hlo : decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0)
        (mlkemRegEquiv u n k hk h⁻¹ z)) =
        h⁻¹.1.1 *ᵥ decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) := by
      change decodeVec u n k (lowBits _ _ (mlkemRegPerm u n k h⁻¹ z)) = _
      unfold mlkemRegPerm
      rw [lowBits_glue]
      have h1 : matVecBitVec u n k (encodeMat u n k h⁻¹.1.1)
            (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) =
          encodeVec u n k (h⁻¹.1.1 *ᵥ decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z)) := by
        conv_lhs => rw [← encodeVec_decodeVec u n k hk (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z)]
        exact matVecBitVec_encodeMat u n k hk h⁻¹.1.1 _
      rw [h1, decodeVec_encodeVec u n k hk]
    unfold unifSubgroupAmp
    rw [hhi, hlo, (stabAddSubgroup u n k L).inv_mem hh]
  have hsep : ∀ g : MLKEMUnitaryGroup u n k, g ∉ stabAddSubgroup u n k L →
      2 * (1 / 2 : ℝ) ≤ ∑ z : BitVec (ctrlActionRegWires u n k 0),
        (unifSubgroupAmp u n k L z -
          unifSubgroupAmp u n k L (mlkemRegEquiv u n k hk g⁻¹ z)) ^ 2 := by
    intro g hg
    have hid := sum_mul_perm_eq_one_sub_half_sq (unifSubgroupAmp u n k L) hnorm
      (mlkemRegEquiv u n k hk g⁻¹)
    let L' : AddSubgroup (Fin u → Negacyclic (ZMod (2 ^ k)) n) :=
      L.comap { toFun := fun v => g⁻¹.1.1 *ᵥ v
                map_zero' := Matrix.mulVec_zero _
                map_add' := fun x y => Matrix.mulVec_add _ x y }
    have hcard_L' : Fintype.card L' = Fintype.card L := by
      refine Fintype.card_congr
        { toFun := fun x => ⟨g⁻¹.1.1 *ᵥ x.1, x.2⟩
          invFun := fun y => ⟨g.1.1 *ᵥ y.1, by
            change g⁻¹.1.1 *ᵥ (g.1.1 *ᵥ y.1) ∈ L
            rw [Matrix.mulVec_mulVec]
            have h1 : g⁻¹.1.1 * g.1.1 = 1 :=
              congrArg (fun x : MLKEMUnitaryGroup u n k => x.1.1) (inv_mul_cancel g)
            rw [h1, Matrix.one_mulVec]; exact y.2⟩
          left_inv := fun x => Subtype.ext (by
            dsimp only; rw [Matrix.mulVec_mulVec]
            have h1 : g.1.1 * g⁻¹.1.1 = 1 :=
              congrArg (fun x : MLKEMUnitaryGroup u n k => x.1.1) (mul_inv_cancel g)
            rw [h1, Matrix.one_mulVec])
          right_inv := fun y => Subtype.ext (by
            dsimp only; rw [Matrix.mulVec_mulVec]
            have h1 : g⁻¹.1.1 * g.1.1 = 1 :=
              congrArg (fun x : MLKEMUnitaryGroup u n k => x.1.1) (inv_mul_cancel g)
            rw [h1, Matrix.one_mulVec]) }
    have hne : L' ≠ L := by
      intro heq
      apply hg
      intro v
      have h1 : g.1.1 *ᵥ v ∈ L' ↔ g.1.1 *ᵥ v ∈ L := by rw [heq]
      have h2 : g.1.1 *ᵥ v ∈ L' ↔ v ∈ L := by
        change g⁻¹.1.1 *ᵥ (g.1.1 *ᵥ v) ∈ L ↔ v ∈ L
        rw [Matrix.mulVec_mulVec]
        have hmul : g⁻¹.1.1 * g.1.1 = 1 :=
          congrArg (fun x : MLKEMUnitaryGroup u n k => x.1.1) (inv_mul_cancel g)
        rw [hmul, Matrix.one_mulVec]
      exact h1.symm.trans h2
    have hlag := card_inter_le_half_of_ne_card L L' hcard_L' hne
    have hov : ∑ z : BitVec (ctrlActionRegWires u n k 0),
        unifSubgroupAmp u n k L z * unifSubgroupAmp u n k L (mlkemRegEquiv u n k hk g⁻¹ z) ≤ 1 / 2 := by
      have hterm : ∀ z : BitVec (ctrlActionRegWires u n k 0),
          unifSubgroupAmp u n k L z * unifSubgroupAmp u n k L (mlkemRegEquiv u n k hk g⁻¹ z) =
            if highBits (u * n * k) (ctrlActionAuxWires u n k 0) z = 0#(ctrlActionAuxWires u n k 0) ∧
               decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) ∈ (L ⊓ L' : AddSubgroup _) then
              (Fintype.card L : ℝ)⁻¹
            else 0 := fun z => by
        have hhi : highBits (u * n * k) (ctrlActionAuxWires u n k 0) (mlkemRegEquiv u n k hk g⁻¹ z) =
            highBits (u * n * k) (ctrlActionAuxWires u n k 0) z := by
          change highBits _ _ (mlkemRegPerm u n k g⁻¹ z) = _
          unfold mlkemRegPerm; rw [highBits_glue]
        have hlo : decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0)
            (mlkemRegEquiv u n k hk g⁻¹ z)) =
            g⁻¹.1.1 *ᵥ decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) := by
          change decodeVec u n k (lowBits _ _ (mlkemRegPerm u n k g⁻¹ z)) = _
          unfold mlkemRegPerm
          rw [lowBits_glue]
          have h1 : matVecBitVec u n k (encodeMat u n k g⁻¹.1.1)
                (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) =
              encodeVec u n k (g⁻¹.1.1 *ᵥ decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z)) := by
            conv_lhs => rw [← encodeVec_decodeVec u n k hk (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z)]
            exact matVecBitVec_encodeMat u n k hk g⁻¹.1.1 _
          rw [h1, decodeVec_encodeVec u n k hk]
        unfold unifSubgroupAmp
        rw [hhi, hlo]
        by_cases h1 : highBits (u * n * k) (ctrlActionAuxWires u n k 0) z = 0#(ctrlActionAuxWires u n k 0)
        · by_cases h2 : decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) ∈ L
          · by_cases h3 : g⁻¹.1.1 *ᵥ decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) ∈ L
            · have hmem : decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) ∈
                  (L ⊓ L' : AddSubgroup _) := ⟨h2, h3⟩
              simp only [h1, h2, h3, hmem, and_self, ↓reduceIte]
              rw [← mul_inv, Real.mul_self_sqrt hL_pos.le]
            · have hnmem : decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) ∉
                  (L ⊓ L' : AddSubgroup _) := fun hm => h3 hm.2
              simp only [h1, h2, h3, hnmem, and_false, and_true, ↓reduceIte, mul_zero]
          · have hnmem : decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) ∉
                (L ⊓ L' : AddSubgroup _) := fun hm => h2 hm.1
            simp only [h1, h2, hnmem, and_false, ↓reduceIte, zero_mul]
        · simp only [h1, false_and, ↓reduceIte, zero_mul]
      simp_rw [hterm]
      change ∑ z : BitVec (u * n * k + ctrlActionAuxWires u n k 0),
        (if highBits (u * n * k) (ctrlActionAuxWires u n k 0) z = 0#(ctrlActionAuxWires u n k 0) ∧
            decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) ∈ (L ⊓ L' : AddSubgroup _) then
          (Fintype.card L : ℝ)⁻¹
        else 0) ≤ 1 / 2
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard_inter : (Finset.univ.filter fun z : BitVec (u * n * k + ctrlActionAuxWires u n k 0) =>
          highBits (u * n * k) (ctrlActionAuxWires u n k 0) z = 0#(ctrlActionAuxWires u n k 0) ∧
          decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z) ∈ (L ⊓ L' : AddSubgroup _)).card =
          Fintype.card (L ⊓ L' : AddSubgroup _) := by
        rw [Fintype.card_subtype]
        refine Finset.card_bij
          (fun z _ => decodeVec u n k (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z))
          (fun z hz => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz.2)
          ?_ ?_
        · intro z₁ hz₁ z₂ hz₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
          have hlow : lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z₁ =
              lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z₂ := by
            have := congrArg (encodeVec u n k) heq
            rwa [encodeVec_decodeVec u n k hk, encodeVec_decodeVec u n k hk] at this
          rw [← glue_low_high z₁, ← glue_low_high z₂, hlow, hz₁.1, hz₂.1]
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨glue (encodeVec u n k v) 0#(ctrlActionAuxWires u n k 0), ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, highBits_glue _ _, ?_⟩
            rw [lowBits_glue, decodeVec_encodeVec u n k hk]
            exact hv
          · rw [lowBits_glue, decodeVec_encodeVec u n k hk]
      rw [hcard_inter]
      have hlagR : (2 : ℝ) * (Fintype.card (L ⊓ L' : AddSubgroup _) : ℝ) ≤ (Fintype.card L : ℝ) := by
        exact_mod_cast hlag
      rw [mul_inv_le_iff₀ hL_pos]
      linarith
    linarith
  have h := approxHides_of_permRep_nonneg
    (mlkemBitVecRep u n k hk) (mlkemRegEquiv u n k hk)
    (mlkemBitVecRep_act_mulVec u n k hk)
    (stabAddSubgroup u n k L) (unifSubgroupAmp u n k L) (1 / 2 : ℝ)
    (fun z => by unfold unifSubgroupAmp; split_ifs <;> positivity)
    hnorm hinv hsep
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rwa [hhalf] at h

end QL.MLKEMn256

end
