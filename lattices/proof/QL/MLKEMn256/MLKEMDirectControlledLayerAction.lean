/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectUnitaryLayerBridge
public import QL.MLKEMn256.MLKEMDirectInPlaceUnitary

/-!
# Controlled In-Place Layer Unitary Action Circuit (`hact` for `val_mlkemUnitaryLayer_episode_ge`)

Assembles the exact zero-garbage controlled in-place unitary action circuit
`ctrlInPlaceLayerActionPlaced` on `m + (u * n * k + auxWires)` qubits:
1. Compute `|x, v, 0, 0, 0, 0⟩ ↦ |x, v, M(x), M(x)^*, 0, 0⟩` via `computeMAdjSLP`
2. Apply `inPlaceUnitaryActionOracle u n k hk` on `(M(x), M(x)^*, v, scratch, mvAnc)`:
   `|x, v, M(x), M(x)^*, 0, 0⟩ ↦ |x, M(x) · v, M(x), M(x)^*, 0, 0⟩`
3. Uncompute `M(x), M(x)^*` via `computeMAdjSLP.reverse`:
   `↦ |x, M(x) · v, 0, 0, 0, 0⟩`!

Proves:
- **`ctrlInPlaceLayerActionPlaced_length`**: exact gate count
  `2 * computeMAdjSLP.length + (inPlaceUnitaryActionOracle u n k hk).length`
  (native `{X, CNOT, CCX}` ONLY, zero `T` gates!).
- **`circuitOperator_ctrlInPlaceLayerActionPlaced_basis`**: exact basis-state action
  `|x, v, 0⟩ ↦ |x, M(x) · v, 0⟩` with zero ancilla garbage.
- **`circuitOperator_ctrlInPlaceLayerActionPlaced_hact`**: exact linear lifting to
  `2^(-m/2) ∑_x |x⟩ ⊗ |ψ, 0⟩ ↦ 2^(-m/2) ∑_x |x⟩ ⊗ |M(x) · ψ, 0⟩`, directly discharging
  the `hact` hypothesis of `val_stabHSPEpisode_outside_ge` and `val_mlkemUnitaryLayer_episode_ge`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. Wire Layout & Controlled In-Place Layer Action Circuit -/

/-- Auxiliary ancilla wire count for `ctrlInPlaceLayerActionPlaced`. -/
@[expose] def ctrlActionAuxWires (u n k compAnc : ℕ) : ℕ :=
  u * u * n * k + (u * u * n * k + (u * n * k + (matVecAncWires u n k + compAnc)))

/-- Total non-`x` register width `r = u * n * k + ctrlActionAuxWires u n k compAnc`. -/
@[expose] def ctrlActionRegWires (u n k compAnc : ℕ) : ℕ :=
  u * n * k + ctrlActionAuxWires u n k compAnc

/-- Embed `inPlaceTotalWires u n k` into `m + ctrlActionRegWires u n k compAnc`. -/
@[expose] def ctrlActionInPlaceEmbed (u n k m compAnc : ℕ)
    (w : Fin (inPlaceTotalWires u n k)) :
    Fin (m + ctrlActionRegWires u n k compAnc) :=
  if h1 : w.val < u * u * n * k then
    ⟨m + u * n * k + w.val, by unfold ctrlActionRegWires ctrlActionAuxWires; omega⟩
  else if h2 : w.val < 2 * (u * u * n * k) then
    ⟨m + u * n * k + w.val, by unfold ctrlActionRegWires ctrlActionAuxWires; omega⟩
  else if h3 : w.val < 2 * (u * u * n * k) + u * n * k then
    ⟨m + (w.val - 2 * (u * u * n * k)), by unfold ctrlActionRegWires ctrlActionAuxWires; omega⟩
  else if h4 : w.val < 2 * (u * u * n * k) + 2 * (u * n * k) then
    ⟨m + u * n * k + 2 * (u * u * n * k) + (w.val - (2 * (u * u * n * k) + u * n * k)), by
      unfold ctrlActionRegWires ctrlActionAuxWires; omega⟩
  else
    ⟨m + u * n * k + 2 * (u * u * n * k) + u * n * k + (w.val - (2 * (u * u * n * k) + 2 * (u * n * k))), by
      unfold ctrlActionRegWires ctrlActionAuxWires inPlaceTotalWires at *; omega⟩

theorem ctrlActionInPlaceEmbed_injective (u n k m compAnc : ℕ) :
    Function.Injective (ctrlActionInPlaceEmbed u n k m compAnc) := by
  intro w₁ w₂ h
  have hv := congrArg Fin.val h
  unfold ctrlActionInPlaceEmbed at hv
  split_ifs at hv <;> (dsimp only at hv; apply Fin.ext; omega)

/-- Full zero-garbage controlled in-place layer unitary action `BoolSLP`:
`computeMAdjSLP ++ inPlaceUnitaryActionSLP ++ computeMAdjSLP.reverse`! -/
@[expose] def ctrlInPlaceLayerActionSLP (u n k m compAnc : ℕ) (hk : 1 ≤ k)
    (computeMAdjSLP : List (BoolGate (m + ctrlActionRegWires u n k compAnc))) :
    List (BoolGate (m + ctrlActionRegWires u n k compAnc)) :=
  computeMAdjSLP ++
  mapBoolSLP (ctrlActionInPlaceEmbed u n k m compAnc)
    (ctrlActionInPlaceEmbed_injective u n k m compAnc)
    (inPlaceUnitaryActionSLP u n k hk) ++
  computeMAdjSLP.reverse

/-- Native `{X, CNOT, CCX}` `Placed` circuit for `ctrlInPlaceLayerActionSLP`. -/
@[expose] def ctrlInPlaceLayerActionPlaced (u n k m compAnc : ℕ) (hk : 1 ≤ k)
    (computeMAdjSLP : List (BoolGate (m + ctrlActionRegWires u n k compAnc))) :
    List (Placed (m + ctrlActionRegWires u n k compAnc) Crypto.Gate) :=
  boolSLPToPlaced (ctrlInPlaceLayerActionSLP u n k m compAnc hk computeMAdjSLP)

/-- Exact native `{X, CNOT, CCX}` gate count of `ctrlInPlaceLayerActionPlaced`. -/
theorem ctrlInPlaceLayerActionPlaced_length (u n k m compAnc : ℕ) (hk : 1 ≤ k)
    (computeMAdjSLP : List (BoolGate (m + ctrlActionRegWires u n k compAnc))) :
    (ctrlInPlaceLayerActionPlaced u n k m compAnc hk computeMAdjSLP).length =
      2 * computeMAdjSLP.length + (inPlaceUnitaryActionOracle u n k hk).length := by
  unfold ctrlInPlaceLayerActionPlaced ctrlInPlaceLayerActionSLP inPlaceUnitaryActionOracle
  rw [boolSLPToPlaced_length, boolSLPToPlaced_length, List.length_append, List.length_append,
    mapBoolSLP_length, List.length_reverse]
  omega

/-! ## 2. Exact Bit-Extraction Helpers & Basis-State Semantics -/

private lemma getLsbD_glue_ge {a b : ℕ} (x : BitVec a) (z : BitVec b) (p : ℕ)
    (hge : a ≤ p) (hlt : p < a + b) :
    (glue x z).getLsbD p = z.getLsbD (p - a) := by
  have hp : p = a + (p - a) := by omega
  conv_lhs => rw [hp]
  exact getLsbD_glue_high x z (p - a) (by omega)

/-- Bit extraction for the 5-part `inPlaceTotalWires` register `glue M (glue Ma (glue v (glue z a)))`. -/
private lemma getLsbD_inPlace5 {mb vb ab : ℕ}
    (M Ma : BitVec mb) (v z : BitVec vb) (a : BitVec ab) (p : ℕ)
    (hp : p < mb + (mb + (vb + (vb + ab)))) :
    (glue M (glue Ma (glue v (glue z a)))).getLsbD p =
      if p < mb then M.getLsbD p
      else if p < 2 * mb then Ma.getLsbD (p - mb)
      else if p < 2 * mb + vb then v.getLsbD (p - 2 * mb)
      else if p < 2 * mb + 2 * vb then z.getLsbD (p - (2 * mb + vb))
      else a.getLsbD (p - (2 * mb + 2 * vb)) := by
  by_cases h1 : p < mb
  · rw [if_pos h1]; exact getLsbD_glue_low M _ p h1
  · rw [if_neg h1, getLsbD_glue_ge M _ p (by omega) hp]
    by_cases h2 : p < 2 * mb
    · rw [if_pos h2]; exact getLsbD_glue_low Ma _ _ (by omega)
    · rw [if_neg h2, getLsbD_glue_ge Ma _ _ (by omega) (by omega)]
      by_cases h3 : p < 2 * mb + vb
      · rw [if_pos h3, getLsbD_glue_low v _ _ (by omega)]; congr 1; omega
      · rw [if_neg h3, getLsbD_glue_ge v _ _ (by omega) (by omega)]
        by_cases h4 : p < 2 * mb + 2 * vb
        · rw [if_pos h4, getLsbD_glue_low z _ _ (by omega)]; congr 1; omega
        · rw [if_neg h4, getLsbD_glue_ge z _ _ (by omega) (by omega)]; congr 1; omega

/-- Bit extraction for the 7-part `ctrlAction` register
`glue x (glue v (glue M (glue Ma (glue z (glue a c)))))`. -/
private lemma getLsbD_ctrl7 {m vb mb ab cb : ℕ}
    (x : BitVec m) (v : BitVec vb) (M Ma : BitVec mb) (z : BitVec vb) (a : BitVec ab) (c : BitVec cb)
    (p : ℕ) (hp : p < m + (vb + (mb + (mb + (vb + (ab + cb)))))) :
    (glue x (glue v (glue M (glue Ma (glue z (glue a c)))))).getLsbD p =
      if p < m then x.getLsbD p
      else if p < m + vb then v.getLsbD (p - m)
      else if p < m + vb + mb then M.getLsbD (p - (m + vb))
      else if p < m + vb + 2 * mb then Ma.getLsbD (p - (m + vb + mb))
      else if p < m + vb + 2 * mb + vb then z.getLsbD (p - (m + vb + 2 * mb))
      else if p < m + vb + 2 * mb + vb + ab then a.getLsbD (p - (m + vb + 2 * mb + vb))
      else c.getLsbD (p - (m + vb + 2 * mb + vb + ab)) := by
  by_cases h0 : p < m
  · rw [if_pos h0]; exact getLsbD_glue_low x _ p h0
  · rw [if_neg h0, getLsbD_glue_ge x _ p (by omega) hp]
    by_cases h1 : p < m + vb
    · rw [if_pos h1]; exact getLsbD_glue_low v _ _ (by omega)
    · rw [if_neg h1, getLsbD_glue_ge v _ _ (by omega) (by omega)]
      by_cases h2 : p < m + vb + mb
      · rw [if_pos h2, getLsbD_glue_low M _ _ (by omega)]; congr 1; omega
      · rw [if_neg h2, getLsbD_glue_ge M _ _ (by omega) (by omega)]
        by_cases h3 : p < m + vb + 2 * mb
        · rw [if_pos h3, getLsbD_glue_low Ma _ _ (by omega)]; congr 1; omega
        · rw [if_neg h3, getLsbD_glue_ge Ma _ _ (by omega) (by omega)]
          by_cases h4 : p < m + vb + 2 * mb + vb
          · rw [if_pos h4, getLsbD_glue_low z _ _ (by omega)]; congr 1; omega
          · rw [if_neg h4, getLsbD_glue_ge z _ _ (by omega) (by omega)]
            by_cases h5 : p < m + vb + 2 * mb + vb + ab
            · rw [if_pos h5, getLsbD_glue_low a _ _ (by omega)]; congr 1; omega
            · rw [if_neg h5, getLsbD_glue_ge a _ _ (by omega) (by omega)]; congr 1; omega

/-- Helper: `evalBoolSLP` action of `inPlaceUnitaryActionSLP` extracted from
`circuitOperator_inPlaceUnitaryActionOracle`. -/
private lemma evalBoolSLP_inPlaceUnitaryActionSLP (u n k : ℕ) (hk : 1 ≤ k)
    (M M_adj : BitVec (u * u * n * k)) (v : BitVec (u * n * k))
    (hinv : matVecBitVec u n k M_adj (matVecBitVec u n k M v) = v) :
    evalBoolSLP (inPlaceUnitaryActionSLP u n k hk)
      (glue M (glue M_adj (glue v (glue 0#(u * n * k) 0#(matVecAncWires u n k))))) =
    glue M (glue M_adj (glue (matVecBitVec u n k M v)
      (glue 0#(u * n * k) 0#(matVecAncWires u n k)))) := by
  have hket := circuitOperator_inPlaceUnitaryActionOracle u n k hk M M_adj v hinv
  unfold inPlaceUnitaryActionOracle at hket
  rw [circuitOperator_boolSLPToPlaced] at hket
  let x0 : BitVec (inPlaceTotalWires u n k) :=
    glue M (glue M_adj (glue v (glue 0#(u * n * k) 0#(matVecAncWires u n k))))
  let y0 : BitVec (inPlaceTotalWires u n k) :=
    glue M (glue M_adj (glue (matVecBitVec u n k M v)
      (glue 0#(u * n * k) 0#(matVecAncWires u n k))))
  change unitaryOfGates (compileBoolSLP (inPlaceUnitaryActionSLP u n k hk)) *ᵥ basisKet x0 = basisKet y0 at hket
  have h1 := congrFun hket (evalBoolSLP (inPlaceUnitaryActionSLP u n k hk) x0)
  simp only [basisKet] at h1
  rw [unitaryOfGates_compileBoolSLP_basis, Pi.single_eq_same] at h1
  by_contra hne
  rw [Pi.single_eq_of_ne hne] at h1
  exact one_ne_zero h1

/-- **Exact Zero-Garbage Basis-State Semantics of `ctrlInPlaceLayerActionPlaced`**:
Whenever `computeMAdjSLP` maps `|x, v, 0⟩ ↦ |x, v, M(x), M(x)^*, 0⟩` for all `x, v` and
`M(x)^* · (M(x) · v) = v`, `ctrlInPlaceLayerActionPlaced` maps
`|x, v, 0⟩ ↦ |x, M(x) · v, 0⟩` with **zero ancilla garbage**! -/
theorem circuitOperator_ctrlInPlaceLayerActionPlaced_basis (u n k m compAnc : ℕ) (hk : 1 ≤ k)
    (computeMAdjSLP : List (BoolGate (m + ctrlActionRegWires u n k compAnc)))
    (matOfBit adjOfBit : BitVec m → BitVec (u * u * n * k))
    (hcomp : ∀ (x : BitVec m) (v : BitVec (u * n * k)),
      evalBoolSLP computeMAdjSLP (glue x (glue v 0#(ctrlActionAuxWires u n k compAnc))) =
        glue x (glue v (glue (matOfBit x) (glue (adjOfBit x)
          (glue 0#(u * n * k) (glue 0#(matVecAncWires u n k) 0#compAnc))))))
    (hinv : ∀ (x : BitVec m) (v : BitVec (u * n * k)),
      matVecBitVec u n k (adjOfBit x) (matVecBitVec u n k (matOfBit x) v) = v)
    (x : BitVec m) (v : BitVec (u * n * k)) :
    circuitOperator (ctrlInPlaceLayerActionPlaced u n k m compAnc hk computeMAdjSLP) *ᵥ
      basisKet (glue x (glue v 0#(ctrlActionAuxWires u n k compAnc))) =
    basisKet (glue x (glue (matVecBitVec u n k (matOfBit x) v) 0#(ctrlActionAuxWires u n k compAnc))) := by
  let mv := matVecBitVec u n k (matOfBit x) v
  let s0 : BitVec (m + ctrlActionRegWires u n k compAnc) :=
    glue x (glue v 0#(ctrlActionAuxWires u n k compAnc))
  let s1 : BitVec (m + ctrlActionRegWires u n k compAnc) :=
    glue x (glue v (glue (matOfBit x) (glue (adjOfBit x)
      (glue 0#(u * n * k) (glue 0#(matVecAncWires u n k) 0#compAnc)))))
  let s2 : BitVec (m + ctrlActionRegWires u n k compAnc) :=
    glue x (glue mv (glue (matOfBit x) (glue (adjOfBit x)
      (glue 0#(u * n * k) (glue 0#(matVecAncWires u n k) 0#compAnc)))))
  let s3 : BitVec (m + ctrlActionRegWires u n k compAnc) :=
    glue x (glue mv 0#(ctrlActionAuxWires u n k compAnc))
  have hstep1 : evalBoolSLP computeMAdjSLP s0 = s1 := hcomp x v
  have hstep2 : evalBoolSLP (mapBoolSLP (ctrlActionInPlaceEmbed u n k m compAnc)
      (ctrlActionInPlaceEmbed_injective u n k m compAnc)
      (inPlaceUnitaryActionSLP u n k hk)) s1 = s2 := by
    have hm := evalBoolSLP_mapBoolSLP (ctrlActionInPlaceEmbed u n k m compAnc)
      (ctrlActionInPlaceEmbed_injective u n k m compAnc) (inPlaceUnitaryActionSLP u n k hk) s1
    have hpull : pullBits (ctrlActionInPlaceEmbed u n k m compAnc) s1 =
        glue (matOfBit x) (glue (adjOfBit x) (glue v (glue 0#(u * n * k) 0#(matVecAncWires u n k)))) := by
      apply BitVec.eq_of_getLsbD_eq; intro p hp
      have hpb := getLsbD_pullBits (ctrlActionInPlaceEmbed u n k m compAnc) s1 ⟨p, hp⟩
      dsimp only at hpb; rw [hpb]
      change (glue x (glue v (glue (matOfBit x) (glue (adjOfBit x)
          (glue 0#(u * n * k) (glue 0#(matVecAncWires u n k) 0#compAnc)))))).getLsbD
          (ctrlActionInPlaceEmbed u n k m compAnc ⟨p, hp⟩).val =
        (glue (matOfBit x) (glue (adjOfBit x) (glue v (glue 0#(u * n * k) 0#(matVecAncWires u n k))))).getLsbD p
      rw [getLsbD_inPlace5 _ _ _ _ _ p hp]
      rw [getLsbD_ctrl7 x v (matOfBit x) (adjOfBit x) 0#(u * n * k) 0#(matVecAncWires u n k) 0#compAnc
        (ctrlActionInPlaceEmbed u n k m compAnc ⟨p, hp⟩).val
        (ctrlActionInPlaceEmbed u n k m compAnc ⟨p, hp⟩).isLt]
      unfold ctrlActionInPlaceEmbed; dsimp only
      by_cases h1 : p < u * u * n * k
      · simp only [h1, ↓reduceDIte, ↓reduceIte]
        have ha : ¬m + u * n * k + p < m := by omega
        have hb : ¬m + u * n * k + p < m + u * n * k := by omega
        have hc : m + u * n * k + p < m + u * n * k + u * u * n * k := by omega
        simp only [ha, hb, hc, ↓reduceIte]; congr 1; omega
      · by_cases h2 : p < 2 * (u * u * n * k)
        · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
          have ha : ¬m + u * n * k + p < m := by omega
          have hb : ¬m + u * n * k + p < m + u * n * k := by omega
          have hc : ¬m + u * n * k + p < m + u * n * k + u * u * n * k := by omega
          have hd : m + u * n * k + p < m + u * n * k + 2 * (u * u * n * k) := by omega
          simp only [ha, hb, hc, hd, ↓reduceIte]; congr 1; omega
        · by_cases h3 : p < 2 * (u * u * n * k) + u * n * k
          · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
            have ha : ¬m + (p - 2 * (u * u * n * k)) < m := by omega
            have hb : m + (p - 2 * (u * u * n * k)) < m + u * n * k := by omega
            simp only [ha, hb, ↓reduceIte]; congr 1; omega
          · by_cases h4 : p < 2 * (u * u * n * k) + 2 * (u * n * k)
            · simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
              have ha : ¬m + u * n * k + 2 * (u * u * n * k) + (p - (2 * (u * u * n * k) + u * n * k)) < m := by omega
              have hb : ¬m + u * n * k + 2 * (u * u * n * k) + (p - (2 * (u * u * n * k) + u * n * k)) < m + u * n * k := by omega
              have hc : ¬m + u * n * k + 2 * (u * u * n * k) + (p - (2 * (u * u * n * k) + u * n * k)) < m + u * n * k + u * u * n * k := by omega
              have hd : ¬m + u * n * k + 2 * (u * u * n * k) + (p - (2 * (u * u * n * k) + u * n * k)) < m + u * n * k + 2 * (u * u * n * k) := by omega
              have he : m + u * n * k + 2 * (u * u * n * k) + (p - (2 * (u * u * n * k) + u * n * k)) < m + u * n * k + 2 * (u * u * n * k) + u * n * k := by omega
              simp only [ha, hb, hc, hd, he, ↓reduceIte, BitVec.getLsbD_zero]
            · simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
              have ha : ¬m + u * n * k + 2 * (u * u * n * k) + u * n * k + (p - (2 * (u * u * n * k) + 2 * (u * n * k))) < m := by omega
              have hb : ¬m + u * n * k + 2 * (u * u * n * k) + u * n * k + (p - (2 * (u * u * n * k) + 2 * (u * n * k))) < m + u * n * k := by omega
              have hc : ¬m + u * n * k + 2 * (u * u * n * k) + u * n * k + (p - (2 * (u * u * n * k) + 2 * (u * n * k))) < m + u * n * k + u * u * n * k := by omega
              have hd : ¬m + u * n * k + 2 * (u * u * n * k) + u * n * k + (p - (2 * (u * u * n * k) + 2 * (u * n * k))) < m + u * n * k + 2 * (u * u * n * k) := by omega
              have he : ¬m + u * n * k + 2 * (u * u * n * k) + u * n * k + (p - (2 * (u * u * n * k) + 2 * (u * n * k))) < m + u * n * k + 2 * (u * u * n * k) + u * n * k := by omega
              have hf : m + u * n * k + 2 * (u * u * n * k) + u * n * k + (p - (2 * (u * u * n * k) + 2 * (u * n * k))) < m + u * n * k + 2 * (u * u * n * k) + u * n * k + matVecAncWires u n k := by
                unfold inPlaceTotalWires at hp; omega
              simp only [ha, hb, hc, hd, he, hf, ↓reduceIte, BitVec.getLsbD_zero]
    have hev := evalBoolSLP_inPlaceUnitaryActionSLP u n k hk (matOfBit x) (adjOfBit x) v (hinv x v)
    apply BitVec.eq_of_getLsbD_eq; intro p hp
    have hp7 : p < m + (u * n * k + (u * u * n * k + (u * u * n * k + (u * n * k + (matVecAncWires u n k + compAnc))))) := hp
    by_cases hm_lt : p < m
    · have hnot : ∀ q : Fin (inPlaceTotalWires u n k), ctrlActionInPlaceEmbed u n k m compAnc q ≠ ⟨p, hp⟩ := by
        intro q heq; have hv := congrArg Fin.val heq; unfold ctrlActionInPlaceEmbed at hv
        split_ifs at hv <;> (dsimp only at hv; omega)
      have hpres := hm.1 ⟨p, hp⟩ hnot; dsimp only at hpres; rw [hpres]
      change (glue x (glue v (glue (matOfBit x) (glue (adjOfBit x)
        (glue 0#(u * n * k) (glue 0#(matVecAncWires u n k) 0#compAnc)))))).getLsbD p =
        (glue x (glue mv (glue (matOfBit x) (glue (adjOfBit x)
        (glue 0#(u * n * k) (glue 0#(matVecAncWires u n k) 0#compAnc)))))).getLsbD p
      rw [getLsbD_ctrl7 _ _ _ _ _ _ _ p hp7, getLsbD_ctrl7 _ _ _ _ _ _ _ p hp7, if_pos hm_lt, if_pos hm_lt]
    · by_cases hC_ge : m + u * n * k + 2 * (u * u * n * k) + u * n * k + matVecAncWires u n k ≤ p
      · have hnot : ∀ q : Fin (inPlaceTotalWires u n k), ctrlActionInPlaceEmbed u n k m compAnc q ≠ ⟨p, hp⟩ := by
          intro q heq; have hv := congrArg Fin.val heq; unfold ctrlActionInPlaceEmbed at hv
          have hqlt : q.val < inPlaceTotalWires u n k := q.isLt
          unfold inPlaceTotalWires at hqlt
          split_ifs at hv <;> (dsimp only at hv; omega)
        have hpres := hm.1 ⟨p, hp⟩ hnot; dsimp only at hpres; rw [hpres]
        change (glue x (glue v (glue (matOfBit x) (glue (adjOfBit x)
          (glue 0#(u * n * k) (glue 0#(matVecAncWires u n k) 0#compAnc)))))).getLsbD p =
          (glue x (glue mv (glue (matOfBit x) (glue (adjOfBit x)
          (glue 0#(u * n * k) (glue 0#(matVecAncWires u n k) 0#compAnc)))))).getLsbD p
        rw [getLsbD_ctrl7 _ _ _ _ _ _ _ p hp7, getLsbD_ctrl7 _ _ _ _ _ _ _ p hp7]
        split_ifs <;> (try omega) <;> rfl
      · -- `p` is in the image of `ctrlActionInPlaceEmbed`: construct its preimage `q`!
        let qv : ℕ :=
          if p < m + u * n * k then 2 * (u * u * n * k) + (p - m)
          else if p < m + u * n * k + 2 * (u * u * n * k) then p - (m + u * n * k)
          else if p < m + u * n * k + 2 * (u * u * n * k) + u * n * k then
            2 * (u * u * n * k) + u * n * k + (p - (m + u * n * k + 2 * (u * u * n * k)))
          else
            2 * (u * u * n * k) + 2 * (u * n * k) + (p - (m + u * n * k + 2 * (u * u * n * k) + u * n * k))
        have hqv : qv < inPlaceTotalWires u n k := by
          unfold qv inPlaceTotalWires; split_ifs <;> omega
        let q : Fin (inPlaceTotalWires u n k) := ⟨qv, hqv⟩
        have hq : ctrlActionInPlaceEmbed u n k m compAnc q = ⟨p, hp⟩ := by
          apply Fin.ext; unfold ctrlActionInPlaceEmbed; dsimp only [q, qv]
          by_cases h1 : p < m + u * n * k
          · simp only [h1, ↓reduceIte]
            have ha : ¬2 * (u * u * n * k) + (p - m) < u * u * n * k := by omega
            have hb : ¬2 * (u * u * n * k) + (p - m) < 2 * (u * u * n * k) := by omega
            have hc : 2 * (u * u * n * k) + (p - m) < 2 * (u * u * n * k) + u * n * k := by omega
            simp only [ha, hb, hc, ↓reduceDIte]; omega
          · by_cases h2 : p < m + u * n * k + 2 * (u * u * n * k)
            · simp only [h1, h2, ↓reduceIte]
              by_cases ha : p - (m + u * n * k) < u * u * n * k
              · simp only [ha, ↓reduceDIte]; omega
              · have hb : p - (m + u * n * k) < 2 * (u * u * n * k) := by omega
                simp only [ha, hb, ↓reduceDIte]; omega
            · by_cases h3 : p < m + u * n * k + 2 * (u * u * n * k) + u * n * k
              · simp only [h1, h2, h3, ↓reduceIte]
                have ha : ¬2 * (u * u * n * k) + u * n * k + (p - (m + u * n * k + 2 * (u * u * n * k))) < u * u * n * k := by omega
                have hb : ¬2 * (u * u * n * k) + u * n * k + (p - (m + u * n * k + 2 * (u * u * n * k))) < 2 * (u * u * n * k) := by omega
                have hc : ¬2 * (u * u * n * k) + u * n * k + (p - (m + u * n * k + 2 * (u * u * n * k))) < 2 * (u * u * n * k) + u * n * k := by omega
                have hd : 2 * (u * u * n * k) + u * n * k + (p - (m + u * n * k + 2 * (u * u * n * k))) < 2 * (u * u * n * k) + 2 * (u * n * k) := by omega
                simp only [ha, hb, hc, hd, ↓reduceDIte]; omega
              · simp only [h1, h2, h3, ↓reduceIte]
                have ha : ¬2 * (u * u * n * k) + 2 * (u * n * k) + (p - (m + u * n * k + 2 * (u * u * n * k) + u * n * k)) < u * u * n * k := by omega
                have hb : ¬2 * (u * u * n * k) + 2 * (u * n * k) + (p - (m + u * n * k + 2 * (u * u * n * k) + u * n * k)) < 2 * (u * u * n * k) := by omega
                have hc : ¬2 * (u * u * n * k) + 2 * (u * n * k) + (p - (m + u * n * k + 2 * (u * u * n * k) + u * n * k)) < 2 * (u * u * n * k) + u * n * k := by omega
                have hd : ¬2 * (u * u * n * k) + 2 * (u * n * k) + (p - (m + u * n * k + 2 * (u * u * n * k) + u * n * k)) < 2 * (u * u * n * k) + 2 * (u * n * k) := by omega
                simp only [ha, hb, hc, hd, ↓reduceDIte]; omega
        have hbit := congrArg (fun bv : BitVec (inPlaceTotalWires u n k) => bv.getLsbD q.val) hm.2
        rw [getLsbD_pullBits, hq, hpull, hev] at hbit; rw [hbit]
        change (glue (matOfBit x) (glue (adjOfBit x) (glue mv (glue 0#(u * n * k) 0#(matVecAncWires u n k))))).getLsbD qv =
          (glue x (glue mv (glue (matOfBit x) (glue (adjOfBit x)
          (glue 0#(u * n * k) (glue 0#(matVecAncWires u n k) 0#compAnc)))))).getLsbD p
        rw [getLsbD_inPlace5 _ _ _ _ _ qv hqv, getLsbD_ctrl7 _ _ _ _ _ _ _ p hp7]
        dsimp only [qv]
        by_cases h1 : p < m + u * n * k
        · simp only [h1, hm_lt, ↓reduceIte]
          have ha : ¬2 * (u * u * n * k) + (p - m) < u * u * n * k := by omega
          have hb : ¬2 * (u * u * n * k) + (p - m) < 2 * (u * u * n * k) := by omega
          have hc : 2 * (u * u * n * k) + (p - m) < 2 * (u * u * n * k) + u * n * k := by omega
          simp only [ha, hb, hc, ↓reduceIte]; congr 1; omega
        · by_cases h2 : p < m + u * n * k + 2 * (u * u * n * k)
          · simp only [h1, h2, hm_lt, ↓reduceIte]
            by_cases ha : p - (m + u * n * k) < u * u * n * k
            · have hb : p < m + u * n * k + u * u * n * k := by omega
              simp only [ha, hb, ↓reduceIte]
            · have hb : ¬p < m + u * n * k + u * u * n * k := by omega
              have hc : p - (m + u * n * k) < 2 * (u * u * n * k) := by omega
              simp only [ha, hb, hc, ↓reduceIte]; congr 1; omega
          · by_cases h3 : p < m + u * n * k + 2 * (u * u * n * k) + u * n * k
            · simp only [h1, h2, h3, hm_lt, ↓reduceIte]
              have ha : ¬p < m + u * n * k + u * u * n * k := by omega
              have hb : ¬2 * (u * u * n * k) + u * n * k + (p - (m + u * n * k + 2 * (u * u * n * k))) < u * u * n * k := by omega
              have hc : ¬2 * (u * u * n * k) + u * n * k + (p - (m + u * n * k + 2 * (u * u * n * k))) < 2 * (u * u * n * k) := by omega
              have hd : ¬2 * (u * u * n * k) + u * n * k + (p - (m + u * n * k + 2 * (u * u * n * k))) < 2 * (u * u * n * k) + u * n * k := by omega
              have he : 2 * (u * u * n * k) + u * n * k + (p - (m + u * n * k + 2 * (u * u * n * k))) < 2 * (u * u * n * k) + 2 * (u * n * k) := by omega
              simp only [ha, hb, hc, hd, he, ↓reduceIte, BitVec.getLsbD_zero]
            · simp only [h1, h2, h3, hm_lt, ↓reduceIte]
              have ha : ¬p < m + u * n * k + u * u * n * k := by omega
              have hb : p < m + u * n * k + 2 * (u * u * n * k) + u * n * k + matVecAncWires u n k := by omega
              have hc : ¬2 * (u * u * n * k) + 2 * (u * n * k) + (p - (m + u * n * k + 2 * (u * u * n * k) + u * n * k)) < u * u * n * k := by omega
              have hd : ¬2 * (u * u * n * k) + 2 * (u * n * k) + (p - (m + u * n * k + 2 * (u * u * n * k) + u * n * k)) < 2 * (u * u * n * k) := by omega
              have he : ¬2 * (u * u * n * k) + 2 * (u * n * k) + (p - (m + u * n * k + 2 * (u * u * n * k) + u * n * k)) < 2 * (u * u * n * k) + u * n * k := by omega
              have hf : ¬2 * (u * u * n * k) + 2 * (u * n * k) + (p - (m + u * n * k + 2 * (u * u * n * k) + u * n * k)) < 2 * (u * u * n * k) + 2 * (u * n * k) := by omega
              simp only [ha, hb, hc, hd, he, hf, ↓reduceIte, BitVec.getLsbD_zero]
  have hstep3 : evalBoolSLP computeMAdjSLP.reverse s2 = s3 := by
    have hfwd : evalBoolSLP computeMAdjSLP s3 = s2 := hcomp x mv
    rw [← hfwd, evalBoolSLP_reverse_self]
  change circuitOperator (boolSLPToPlaced (ctrlInPlaceLayerActionSLP u n k m compAnc hk computeMAdjSLP)) *ᵥ
    basisKet s0 = basisKet s3
  rw [circuitOperator_boolSLPToPlaced]
  have h1 : unitaryOfGates (compileBoolSLP (ctrlInPlaceLayerActionSLP u n k m compAnc hk computeMAdjSLP)) *ᵥ
      basisKet s0 = basisKet (evalBoolSLP (ctrlInPlaceLayerActionSLP u n k m compAnc hk computeMAdjSLP) s0) :=
    funext fun y => unitaryOfGates_compileBoolSLP_basis _ s0 y
  have h2 : evalBoolSLP (ctrlInPlaceLayerActionSLP u n k m compAnc hk computeMAdjSLP) s0 = s3 := by
    unfold ctrlInPlaceLayerActionSLP
    rw [evalBoolSLP_append, evalBoolSLP_append, hstep1, hstep2, hstep3]
  exact h1.trans (congrArg basisKet h2)

/-- Embed a state `ψ : Ket (u * n * k)` into `Ket (ctrlActionRegWires u n k compAnc)` by
tensoring with `|0⟩` on the `ctrlActionAuxWires` ancillas. -/
@[expose] noncomputable def embedStateZeroAnc (u n k compAnc : ℕ) (ψ : Ket (u * n * k)) :
    Ket (ctrlActionRegWires u n k compAnc) :=
  fun z =>
    if highBits (u * n * k) (ctrlActionAuxWires u n k compAnc) z = 0#(ctrlActionAuxWires u n k compAnc) then
      ψ (lowBits (u * n * k) (ctrlActionAuxWires u n k compAnc) z)
    else 0

/-- Permutation action of `M` on `ψ : Ket (u * n * k)`: `(matVecActKet M ψ) v' = ψ (M^* · v')`. -/
@[expose] noncomputable def matVecActKet (u n k : ℕ) (M_adj : BitVec (u * u * n * k))
    (ψ : Ket (u * n * k)) : Ket (u * n * k) :=
  fun v' => ψ (matVecBitVec u n k M_adj v')

/-- **Exact Linear Lifting (`hact` for `val_stabHSPEpisode_outside_ge` & `val_mlkemUnitaryLayer_episode_ge`)**:
`ctrlInPlaceLayerActionPlaced` maps `2^(-m/2) ∑_x |x⟩ ⊗ |ψ, 0⟩` EXACTLY to
`2^(-m/2) ∑_x |x⟩ ⊗ |M(x) · ψ, 0⟩`! -/
theorem circuitOperator_ctrlInPlaceLayerActionPlaced_hact (u n k m compAnc : ℕ) (hk : 1 ≤ k)
    (computeMAdjSLP : List (BoolGate (m + ctrlActionRegWires u n k compAnc)))
    (matOfBit adjOfBit : BitVec m → BitVec (u * u * n * k))
    (hcomp : ∀ (x : BitVec m) (v : BitVec (u * n * k)),
      evalBoolSLP computeMAdjSLP (glue x (glue v 0#(ctrlActionAuxWires u n k compAnc))) =
        glue x (glue v (glue (matOfBit x) (glue (adjOfBit x)
          (glue 0#(u * n * k) (glue 0#(matVecAncWires u n k) 0#compAnc))))))
    (hinv_l : ∀ (x : BitVec m) (v : BitVec (u * n * k)),
      matVecBitVec u n k (adjOfBit x) (matVecBitVec u n k (matOfBit x) v) = v)
    (hinv_r : ∀ (x : BitVec m) (v : BitVec (u * n * k)),
      matVecBitVec u n k (matOfBit x) (matVecBitVec u n k (adjOfBit x) v) = v)
    (ψ : Ket (u * n * k)) :
    circuitOperator (ctrlInPlaceLayerActionPlaced u n k m compAnc hk computeMAdjSLP) *ᵥ
      (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) *
        embedStateZeroAnc u n k compAnc ψ (highBits m (ctrlActionRegWires u n k compAnc) w)) =
    (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) *
      embedStateZeroAnc u n k compAnc
        (matVecActKet u n k (adjOfBit (lowBits m (ctrlActionRegWires u n k compAnc) w)) ψ)
        (highBits m (ctrlActionRegWires u n k compAnc) w)) := by
  let U : Matrix (BitVec (m + ctrlActionRegWires u n k compAnc))
      (BitVec (m + ctrlActionRegWires u n k compAnc)) ℂ :=
    circuitOperator (ctrlInPlaceLayerActionPlaced u n k m compAnc hk computeMAdjSLP)
  have hlhs_decomp : (fun w : BitVec (m + ctrlActionRegWires u n k compAnc) =>
      (((Real.sqrt 2 : ℂ) ^ m)⁻¹) *
        embedStateZeroAnc u n k compAnc ψ (highBits m (ctrlActionRegWires u n k compAnc) w)) =
      fun w => ∑ p : BitVec m × BitVec (u * n * k),
        ((((Real.sqrt 2 : ℂ) ^ m)⁻¹) * ψ p.2) *
          basisKet (glue p.1 (glue p.2 0#(ctrlActionAuxWires u n k compAnc))) w := by
    funext w
    dsimp only [ctrlActionRegWires] at w ⊢
    let x := lowBits m (u * n * k + ctrlActionAuxWires u n k compAnc) w
    let z := highBits m (u * n * k + ctrlActionAuxWires u n k compAnc) w
    let v := lowBits (u * n * k) (ctrlActionAuxWires u n k compAnc) z
    let a := highBits (u * n * k) (ctrlActionAuxWires u n k compAnc) z
    by_cases ha : a = 0#(ctrlActionAuxWires u n k compAnc)
    · have hw_eq : w = glue x (glue v 0#(ctrlActionAuxWires u n k compAnc)) := by
        have h1 : z = glue v 0#(ctrlActionAuxWires u n k compAnc) := by
          rw [← ha]; exact (glue_low_high z).symm
        rw [← h1]; exact (glue_low_high w).symm
      rw [Finset.sum_eq_single (x, v)]
      · unfold embedStateZeroAnc
        change (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * (if a = 0#(ctrlActionAuxWires u n k compAnc) then ψ v else 0) = _
        rw [if_pos ha, hw_eq]
        unfold basisKet; rw [Pi.single_eq_same, mul_one]
      · intro p _ hp
        have hne : w ≠ glue p.1 (glue p.2 0#(ctrlActionAuxWires u n k compAnc)) := by
          intro heq
          apply hp; rw [hw_eq] at heq
          have hx := congrArg (lowBits m (u * n * k + ctrlActionAuxWires u n k compAnc)) heq
          have hz := congrArg (highBits m (u * n * k + ctrlActionAuxWires u n k compAnc)) heq
          rw [lowBits_glue, lowBits_glue] at hx
          rw [highBits_glue, highBits_glue] at hz
          have hv := congrArg (lowBits (u * n * k) (ctrlActionAuxWires u n k compAnc)) hz
          rw [lowBits_glue, lowBits_glue] at hv
          exact Prod.ext hx.symm hv.symm
        unfold basisKet; rw [Pi.single_eq_of_ne hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · unfold embedStateZeroAnc
      change (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * (if a = 0#(ctrlActionAuxWires u n k compAnc) then ψ v else 0) = _
      rw [if_neg ha, mul_zero]
      symm
      refine Finset.sum_eq_zero fun p _ => ?_
      have hne : w ≠ glue p.1 (glue p.2 0#(ctrlActionAuxWires u n k compAnc)) := by
        intro heq
        apply ha
        have hz := congrArg (highBits m (u * n * k + ctrlActionAuxWires u n k compAnc)) heq
        rw [highBits_glue] at hz
        have ha' := congrArg (highBits (u * n * k) (ctrlActionAuxWires u n k compAnc)) hz
        rw [highBits_glue] at ha'
        exact ha'
      unfold basisKet; rw [Pi.single_eq_of_ne hne, mul_zero]
  funext w
  rw [hlhs_decomp]
  change (U *ᵥ fun y => ∑ p : BitVec m × BitVec (u * n * k),
      (((Real.sqrt 2 : ℂ) ^ m)⁻¹ * ψ p.2) *
        basisKet (glue p.1 (glue p.2 0#(ctrlActionAuxWires u n k compAnc))) y) w = _
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep : ∀ p : BitVec m × BitVec (u * n * k),
      ∑ y : BitVec (m + ctrlActionRegWires u n k compAnc),
        U w y * ((((Real.sqrt 2 : ℂ) ^ m)⁻¹ * ψ p.2) *
          basisKet (glue p.1 (glue p.2 0#(ctrlActionAuxWires u n k compAnc))) y) =
      (((Real.sqrt 2 : ℂ) ^ m)⁻¹ * ψ p.2) *
        basisKet (glue p.1 (glue (matVecBitVec u n k (matOfBit p.1) p.2) 0#(ctrlActionAuxWires u n k compAnc))) w := by
    intro p
    have hpull : ∀ y, U w y * ((((Real.sqrt 2 : ℂ) ^ m)⁻¹ * ψ p.2) *
        basisKet (glue p.1 (glue p.2 0#(ctrlActionAuxWires u n k compAnc))) y) =
        (((Real.sqrt 2 : ℂ) ^ m)⁻¹ * ψ p.2) *
          (U w y * basisKet (glue p.1 (glue p.2 0#(ctrlActionAuxWires u n k compAnc))) y) := fun y => by ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    exact congrFun (circuitOperator_ctrlInPlaceLayerActionPlaced_basis u n k m compAnc hk
      computeMAdjSLP matOfBit adjOfBit hcomp hinv_l p.1 p.2) w
  simp_rw [hstep]
  dsimp only [ctrlActionRegWires] at w ⊢
  let x := lowBits m (u * n * k + ctrlActionAuxWires u n k compAnc) w
  let z := highBits m (u * n * k + ctrlActionAuxWires u n k compAnc) w
  let v' := lowBits (u * n * k) (ctrlActionAuxWires u n k compAnc) z
  let a := highBits (u * n * k) (ctrlActionAuxWires u n k compAnc) z
  by_cases ha : a = 0#(ctrlActionAuxWires u n k compAnc)
  · have hw_eq : w = glue x (glue v' 0#(ctrlActionAuxWires u n k compAnc)) := by
      have h1 : z = glue v' 0#(ctrlActionAuxWires u n k compAnc) := by
        rw [← ha]; exact (glue_low_high z).symm
      rw [← h1]; exact (glue_low_high w).symm
    let v0 := matVecBitVec u n k (adjOfBit x) v'
    rw [Finset.sum_eq_single (x, v0)]
    · unfold embedStateZeroAnc matVecActKet
      change _ = (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * (if a = 0#(ctrlActionAuxWires u n k compAnc) then ψ v0 else 0)
      rw [if_pos ha, hinv_r x v', ← hw_eq]
      unfold basisKet; rw [Pi.single_eq_same, mul_one]
    · intro p _ hp
      have hne : w ≠ glue p.1 (glue (matVecBitVec u n k (matOfBit p.1) p.2) 0#(ctrlActionAuxWires u n k compAnc)) := by
        intro heq
        apply hp; rw [hw_eq] at heq
        have hx := congrArg (lowBits m (u * n * k + ctrlActionAuxWires u n k compAnc)) heq
        have hz := congrArg (highBits m (u * n * k + ctrlActionAuxWires u n k compAnc)) heq
        rw [lowBits_glue, lowBits_glue] at hx
        rw [highBits_glue, highBits_glue] at hz
        have hv := congrArg (lowBits (u * n * k) (ctrlActionAuxWires u n k compAnc)) hz
        rw [lowBits_glue, lowBits_glue] at hv
        have hp1 : p.1 = x := hx.symm
        have hp2 : p.2 = v0 := by
          unfold v0; rw [hv, ← hp1, hinv_l p.1 p.2]
        exact Prod.ext hp1 hp2
      unfold basisKet; rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · unfold embedStateZeroAnc
    change _ = (((Real.sqrt 2 : ℂ) ^ m)⁻¹) *
      (if a = 0#(ctrlActionAuxWires u n k compAnc) then matVecActKet u n k (adjOfBit x) ψ v' else 0)
    rw [if_neg ha, mul_zero]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hne : w ≠ glue p.1 (glue (matVecBitVec u n k (matOfBit p.1) p.2) 0#(ctrlActionAuxWires u n k compAnc)) := by
      intro heq
      apply ha
      have hz := congrArg (highBits m (u * n * k + ctrlActionAuxWires u n k compAnc)) heq
      rw [highBits_glue] at hz
      have ha' := congrArg (highBits (u * n * k) (ctrlActionAuxWires u n k compAnc)) hz
      rw [highBits_glue] at ha'
      exact ha'
    unfold basisKet; rw [Pi.single_eq_of_ne hne, mul_zero]

end QL.MLKEMn256

end
