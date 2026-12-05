/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectApproxLayerEpisode

/-!
# `K_full`-Invariant Discrete Gaussian / Bhattacharyya States on `mlkemBitVecRep`

Connects any `K_full`-invariant non-negative probability weight `w : BitVec (u * 256 * 15) → ℝ`
(such as the mod-`2^15` discrete Gaussian density `w(v) = ∑_{x ∈ L(A, t), x ≡ v (2^15)} exp(-π‖x‖²/s²)`
on the public ML-KEM / Kannan lattice `L(A, t)`) directly to **`ApproxHides (mlkemBitVecRep u 256 15)`**:

1. **`weightKet w`**: normalized amplitude state `ψ_w(v) = √(w(v) / ∑_y w(y))` on `BitVec (u * 256 * 15)`.
2. **`weightKet_norm_sq`**: `∑ v, ‖weightKet w v‖ ^ 2 = 1` (and likewise for `embedStateZeroAnc`).
3. **`embedStateZeroAnc_weightKet_inv`**: if `w` is `K_full`-invariant under `matVecBitVec (encodeMat g)`,
   then `embedStateZeroAnc (weightKet w)` is strictly `K_full`-invariant under `mlkemBitVecRep u 256 15`.
4. **`embedStateZeroAnc_weightKet_overlap`**: proves that for EVERY `g : MLKEMUnitaryGroup u 256 15`,
   the inner product magnitude `‖⟨Φ, (mlkemBitVecRep u 256 15).act g *ᵥ Φ⟩‖` equals the exact
   **Bhattacharyya coefficient** `(∑ v, √(w v * w (g⁻¹ • v))) / (∑ v, w v)`.
5. **`approxHides_weightKet`**: discharges **`ApproxHides (mlkemBitVecRep u 256 15) K_full c (embedStateZeroAnc (weightKet w))`**
   from `K_full`-invariance and the Bhattacharyya bound `∀ g ∉ K_full, ∑ v, √(w v * w (g⁻¹ • v)) ≤ c * ∑ v, w v`.
6. **`approxHides_indicatorKet`**: specialization to any nonempty `K_full`-invariant subset
   `S ⊆ BitVec (u * 256 * 15)` with `∀ g ∉ K_full, |{v ∈ S | g⁻¹ • v ∈ S}| ≤ c * |S|`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. Normalized Amplitude State `weightKet` -/

/-- Normalized real-amplitude quantum state `ψ_w(v) = √(w(v) / Z)` on `BitVec (u * 256 * 15)`. -/
@[expose] noncomputable def weightKet (u : ℕ) (w : BitVec (u * 256 * 15) → ℝ) : Ket (u * 256 * 15) :=
  let Z : ℝ := ∑ v : BitVec (u * 256 * 15), w v
  fun v => (Real.sqrt (w v / Z) : ℂ)

theorem weightKet_norm_sq (u : ℕ) (w : BitVec (u * 256 * 15) → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hZ : 0 < ∑ v : BitVec (u * 256 * 15), w v) :
    ∑ v : BitVec (u * 256 * 15), ‖weightKet u w v‖ ^ 2 = 1 := by
  let Z : ℝ := ∑ v : BitVec (u * 256 * 15), w v
  have hterm : ∀ v : BitVec (u * 256 * 15), ‖weightKet u w v‖ ^ 2 = w v / Z := fun v => by
    unfold weightKet
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg (hw v) (le_of_lt hZ))]
  simp_rw [hterm, ← Finset.sum_div]
  exact div_self (ne_of_gt hZ)

private noncomputable def bvGlueEquiv (m r : ℕ) : BitVec m × BitVec r ≃ BitVec (m + r) :=
  Equiv.ofBijective (fun p => glue p.1 p.2)
    ⟨fun a b hab => by
      have h1 := congrArg (lowBits m r) hab
      have h2 := congrArg (highBits m r) hab
      rw [lowBits_glue, lowBits_glue] at h1
      rw [highBits_glue, highBits_glue] at h2
      exact Prod.ext h1 h2,
     fun z => ⟨(lowBits m r z, highBits m r z), glue_low_high z⟩⟩

theorem embedStateZeroAnc_norm_sq (u : ℕ) (ψ : Ket (u * 256 * 15))
    (hψ : ∑ v : BitVec (u * 256 * 15), ‖ψ v‖ ^ 2 = 1) :
    ∑ z : BitVec (ctrlActionRegWires u 256 15 0), ‖embedStateZeroAnc u 256 15 0 ψ z‖ ^ 2 = 1 := by
  change ∑ z : BitVec (u * 256 * 15 + ctrlActionAuxWires u 256 15 0),
      ‖embedStateZeroAnc u 256 15 0 ψ z‖ ^ 2 = 1
  rw [← Fintype.sum_equiv (bvGlueEquiv (u * 256 * 15) (ctrlActionAuxWires u 256 15 0))
    (fun p => ‖embedStateZeroAnc u 256 15 0 ψ (glue p.1 p.2)‖ ^ 2)
    (fun z => ‖embedStateZeroAnc u 256 15 0 ψ z‖ ^ 2) (fun _ => rfl),
    Fintype.sum_prod_type]
  have hinner : ∀ v : BitVec (u * 256 * 15),
      ∑ a : BitVec (ctrlActionAuxWires u 256 15 0),
        ‖embedStateZeroAnc u 256 15 0 ψ (glue v a)‖ ^ 2 = ‖ψ v‖ ^ 2 := fun v => by
    rw [Finset.sum_eq_single (0#(ctrlActionAuxWires u 256 15 0))]
    · simp [embedStateZeroAnc, lowBits_glue, highBits_glue]
    · intro a _ ha
      simp [embedStateZeroAnc, highBits_glue, ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  exact hψ

/-! ## 2. `K_full`-Invariance & Exact Bhattacharyya Overlap Formula -/

theorem embedStateZeroAnc_weightKet_inv (u : ℕ) [NeZero (2 * 128)]
    (w : BitVec (u * 256 * 15) → ℝ)
    (g : MLKEMUnitaryGroup u 256 15)
    (hinv : ∀ v : BitVec (u * 256 * 15),
      w (matVecBitVec u 256 15 (encodeMat u 256 15 (star g.1.1)) v) = w v) :
    (mlkemBitVecRep u 256 15 (by decide)).act g *ᵥ embedStateZeroAnc u 256 15 0 (weightKet u w) =
      embedStateZeroAnc u 256 15 0 (weightKet u w) := by
  rw [mlkemBitVecRep_act_embedStateZeroAnc]
  congr 1
  funext v
  unfold weightKet
  rw [hinv v]

theorem embedStateZeroAnc_weightKet_overlap (u : ℕ) [NeZero (2 * 128)]
    (w : BitVec (u * 256 * 15) → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hZ : 0 < ∑ v : BitVec (u * 256 * 15), w v)
    (g : MLKEMUnitaryGroup u 256 15) :
    ‖∑ z : BitVec (ctrlActionRegWires u 256 15 0),
      star (embedStateZeroAnc u 256 15 0 (weightKet u w) z) *
        ((mlkemBitVecRep u 256 15 (by decide)).act g *ᵥ
          embedStateZeroAnc u 256 15 0 (weightKet u w)) z‖ =
      (∑ v : BitVec (u * 256 * 15),
        Real.sqrt (w v * w (matVecBitVec u 256 15 (encodeMat u 256 15 (star g.1.1)) v))) /
        (∑ v : BitVec (u * 256 * 15), w v) := by
  let Z : ℝ := ∑ v : BitVec (u * 256 * 15), w v
  rw [mlkemBitVecRep_act_embedStateZeroAnc]
  change ‖∑ z : BitVec (u * 256 * 15 + ctrlActionAuxWires u 256 15 0),
      star (embedStateZeroAnc u 256 15 0 (weightKet u w) z) *
      embedStateZeroAnc u 256 15 0
        (fun v => weightKet u w (matVecBitVec u 256 15 (encodeMat u 256 15 (star g.1.1)) v)) z‖ = _
  rw [← Fintype.sum_equiv (bvGlueEquiv (u * 256 * 15) (ctrlActionAuxWires u 256 15 0))
    (fun p => star (embedStateZeroAnc u 256 15 0 (weightKet u w) (glue p.1 p.2)) *
      embedStateZeroAnc u 256 15 0
        (fun v => weightKet u w (matVecBitVec u 256 15 (encodeMat u 256 15 (star g.1.1)) v))
        (glue p.1 p.2))
    (fun z => star (embedStateZeroAnc u 256 15 0 (weightKet u w) z) *
      embedStateZeroAnc u 256 15 0
        (fun v => weightKet u w (matVecBitVec u 256 15 (encodeMat u 256 15 (star g.1.1)) v)) z)
    (fun _ => rfl),
    Fintype.sum_prod_type]
  have hinner : ∀ v : BitVec (u * 256 * 15),
      ∑ a : BitVec (ctrlActionAuxWires u 256 15 0),
        star (embedStateZeroAnc u 256 15 0 (weightKet u w) (glue v a)) *
        embedStateZeroAnc u 256 15 0
          (fun v' => weightKet u w (matVecBitVec u 256 15 (encodeMat u 256 15 (star g.1.1)) v'))
          (glue v a) =
      ((Real.sqrt (w v * w (matVecBitVec u 256 15 (encodeMat u 256 15 (star g.1.1)) v)) / Z : ℝ) : ℂ) := by
    intro v
    rw [Finset.sum_eq_single (0#(ctrlActionAuxWires u 256 15 0))]
    · simp only [embedStateZeroAnc, lowBits_glue, highBits_glue, ↓reduceIte, weightKet]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      have h1 : Real.sqrt (w v / Z) *
          Real.sqrt (w (matVecBitVec u 256 15 (encodeMat u 256 15 (star g.1.1)) v) / Z) =
          Real.sqrt ((w v * w (matVecBitVec u 256 15 (encodeMat u 256 15 (star g.1.1)) v)) / Z ^ 2) := by
        rw [← Real.sqrt_mul (div_nonneg (hw v) (le_of_lt hZ))]
        congr 1; ring
      rw [h1, Real.sqrt_div (mul_nonneg (hw v) (hw _)), Real.sqrt_sq (le_of_lt hZ)]
    · intro a _ ha
      simp [embedStateZeroAnc, highBits_glue, ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, ← Complex.ofReal_sum, ← Finset.sum_div]
  rw [Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (le_of_lt hZ))]

/-! ## 3. Direct `ApproxHides` Discharge for Weights & Indicator Sets -/

/-- **General Bhattacharyya `ApproxHides` Theorem**:
Any `K_full`-invariant non-negative weight `w` on `BitVec (u * 256 * 15)` whose Bhattacharyya
coefficient with every `g ∉ K_full` is `≤ c` yields an
`ApproxHides (mlkemBitVecRep u 256 15) K_full c (embedStateZeroAnc (weightKet u w))` state! -/
theorem approxHides_weightKet (u : ℕ) [NeZero (2 * 128)]
    (K_full : Subgroup (MLKEMUnitaryGroup u 256 15))
    (w : BitVec (u * 256 * 15) → ℝ) (c : ℝ)
    (hw : ∀ v, 0 ≤ w v) (hZ : 0 < ∑ v : BitVec (u * 256 * 15), w v)
    (hinv : ∀ h ∈ K_full, ∀ v : BitVec (u * 256 * 15),
      w (matVecBitVec u 256 15 (encodeMat u 256 15 (star h.1.1)) v) = w v)
    (hbhat : ∀ g : MLKEMUnitaryGroup u 256 15, g ∉ K_full →
      ∑ v : BitVec (u * 256 * 15),
        Real.sqrt (w v * w (matVecBitVec u 256 15 (encodeMat u 256 15 (star g.1.1)) v)) ≤
        c * ∑ v : BitVec (u * 256 * 15), w v) :
    ApproxHides (mlkemBitVecRep u 256 15 (by decide)) K_full c
      (embedStateZeroAnc u 256 15 0 (weightKet u w)) where
  norm_eq := embedStateZeroAnc_norm_sq u (weightKet u w) (weightKet_norm_sq u w hw hZ)
  inv := fun h hh => embedStateZeroAnc_weightKet_inv u w h (hinv h hh)
  overlap := fun g hg => by
    rw [embedStateZeroAnc_weightKet_overlap u w hw hZ g]
    exact (div_le_iff₀ hZ).mpr (hbhat g hg)

/-- **Uniform-Subset `ApproxHides` Corollary**:
For ANY nonempty `K_full`-invariant subset `S ⊆ BitVec (u * 256 * 15)` with off-subgroup
intersection fraction `∀ g ∉ K_full, |{v ∈ S | g⁻¹ • v ∈ S}| ≤ c * |S|`, the uniform
superposition over `S` satisfies `ApproxHides (mlkemBitVecRep u 256 15) K_full c`! -/
theorem approxHides_indicatorKet (u : ℕ) [NeZero (2 * 128)]
    (K_full : Subgroup (MLKEMUnitaryGroup u 256 15))
    (S : Finset (BitVec (u * 256 * 15))) (hS : S.Nonempty) (c : ℝ)
    (hinv : ∀ h ∈ K_full, ∀ v : BitVec (u * 256 * 15),
      matVecBitVec u 256 15 (encodeMat u 256 15 (star h.1.1)) v ∈ S ↔ v ∈ S)
    (hinter : ∀ g : MLKEMUnitaryGroup u 256 15, g ∉ K_full →
      ((S.filter fun v => matVecBitVec u 256 15 (encodeMat u 256 15 (star g.1.1)) v ∈ S).card : ℝ) ≤
        c * (S.card : ℝ)) :
    ApproxHides (mlkemBitVecRep u 256 15 (by decide)) K_full c
      (embedStateZeroAnc u 256 15 0 (weightKet u fun v => if v ∈ S then 1 else 0)) := by
  let w : BitVec (u * 256 * 15) → ℝ := fun v => if v ∈ S then 1 else 0
  have hw : ∀ v, 0 ≤ w v := fun v => by dsimp only [w]; split_ifs <;> norm_num
  have hsum_w : ∑ v : BitVec (u * 256 * 15), w v = (S.card : ℝ) := by
    simp [w]
  have hZ : 0 < ∑ v : BitVec (u * 256 * 15), w v := by
    rw [hsum_w]; exact Nat.cast_pos.mpr hS.card_pos
  refine approxHides_weightKet u K_full w c hw hZ (fun h hh v => ?_) (fun g hg => ?_)
  · dsimp only [w]; simp only [hinv h hh v]
  · rw [hsum_w]
    have hterm : ∀ v : BitVec (u * 256 * 15),
        Real.sqrt (w v * w (matVecBitVec u 256 15 (encodeMat u 256 15 (star g.1.1)) v)) =
        if v ∈ S.filter (fun x => matVecBitVec u 256 15 (encodeMat u 256 15 (star g.1.1)) x ∈ S)
          then (1 : ℝ) else 0 := fun v => by
      dsimp only [w]
      by_cases hv : v ∈ S <;> by_cases hgv : matVecBitVec u 256 15 (encodeMat u 256 15 (star g.1.1)) v ∈ S
      · simp [hv, hgv]
      · simp [hv, hgv]
      · simp [hv]
      · simp [hv]
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact hinter g hg

end QL.MLKEMn256

end
