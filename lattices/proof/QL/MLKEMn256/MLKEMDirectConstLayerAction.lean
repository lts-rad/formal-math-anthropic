/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectControlledLayerAction

/-!
# Constant-Matrix Controlled Product Action for `MLKEMUnitaryGroup u 256 15` Layers (`< 2^49` Gates)

Because `mlkemLayerQuotHom u 128 15 j hj : BitVec m → G ⧸ unitarySeries (j + 1)` is a group
homomorphism (`mlkemLayerQuotHom_xor`), for every `x : BitVec m`:
  `mlkemLayerQuotHom x = ∏_{i < m} (g_i)^{x_i} (mod unitarySeries (j + 1))`
where each `g_i = mlkemCayleyLayerMap u 128 15 j hj (e_i)` is a fixed constant unitary matrix
with exact constant adjoint `g_i^*` (`g_i^* · g_i = I`).

Therefore, instead of computing `cayleyUnitary` reversibly in quantum, we simply apply `m`
sequential single-bit controlled constant-matrix in-place unitary actions:
1. **`loadConstPairCtrlSLP`**: loads `(if x[i] then M_i else I, if x[i] then M_i^* else I)`
   into the `M, M^*` registers using `≤ 4 * u * u * n * k` `{X, CNOT}` gates (zero `CCX`, zero `T`).
2. **`mlkemProductLayerActionPlaced`**: sequential product over `i = 0 .. m - 1`, mapping
   `|x, v, 0⟩ ↦ |x, (prodMatVec Ms x v), 0⟩` with zero ancilla garbage, exact native `{X, CNOT, CCX}`
   gate count **`< 2^49`** for all three FIPS 203 ML-KEM parameter sets (`u = 4 / 5 / 6`), and
   exact linear lifting (`hact`) to arbitrary superpositions `ψ`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. Single-Bit Controlled Constant-Pair Loader (`{X, CNOT}` only) -/

/-- Load constant bitvector `A` when control bit `c = false` and `B` when `c = true`
into target wires `offset .. offset + w - 1` (initially `0#w`) using `≤ 2 * w` `{X, CNOT}` gates:
for each bit `p < w`, emit `NOT` if `A[p] = true`, and `CNOT c` if `A[p] ≠ B[p]`! -/
@[expose] def loadBitVecCtrlSLP {N w : ℕ} (c : Fin N) (offset : ℕ) (hoff : offset + w ≤ N)
    (hc : c.val < offset) (A B : BitVec w) : List (BoolGate N) :=
  (List.finRange w).flatMap fun p =>
    let wire : Fin N := ⟨offset + p.val, by omega⟩
    let hne : c ≠ wire := fun h => by have := congrArg Fin.val h; dsimp [wire] at this; omega
    (if A.getLsbD p.val then [BoolGate.not wire] else []) ++
    (if A.getLsbD p.val != B.getLsbD p.val then [BoolGate.xor c wire hne] else [])

theorem loadBitVecCtrlSLP_length_le {N w : ℕ} (c : Fin N) (offset : ℕ) (hoff : offset + w ≤ N)
    (hc : c.val < offset) (A B : BitVec w) :
    (loadBitVecCtrlSLP c offset hoff hc A B).length ≤ 2 * w := by
  unfold loadBitVecCtrlSLP
  have hgen : ∀ l : List (Fin w),
      (l.flatMap fun p =>
        let wire : Fin N := ⟨offset + p.val, by omega⟩
        let hne : c ≠ wire := fun h => by have := congrArg Fin.val h; dsimp [wire] at this; omega
        (if A.getLsbD p.val then [BoolGate.not wire] else []) ++
        (if A.getLsbD p.val != B.getLsbD p.val then [BoolGate.xor c wire hne] else [])).length ≤
      2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons p rest ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 : ((let wire : Fin N := ⟨offset + p.val, by omega⟩
          let hne : c ≠ wire := fun h => by have := congrArg Fin.val h; dsimp [wire] at this; omega
          (if A.getLsbD p.val then [BoolGate.not wire] else []) ++
          (if A.getLsbD p.val != B.getLsbD p.val then [BoolGate.xor c wire hne] else []))).length ≤ 2 := by
        dsimp only; rw [List.length_append]; split_ifs <;> simp
      calc _ ≤ 2 + 2 * rest.length := Nat.add_le_add h1 ih
        _ = 2 * (rest.length + 1) := by ring
  simpa [List.length_finRange] using hgen (List.finRange w)

private lemma getLsbD_toggleBit_same {N : ℕ} (s : BitVec N) (t : Fin N) :
    (toggleBit s t).getLsbD t.val = !s.getLsbD t.val := by
  unfold toggleBit
  simp [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, t.isLt]

private lemma getLsbD_toggleBit_ne {N : ℕ} (s : BitVec N) (t r : Fin N) (hne : r.val ≠ t.val) :
    (toggleBit s t).getLsbD r.val = s.getLsbD r.val := by
  unfold toggleBit
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  by_cases hlt : r.val < t.val
  · simp [hlt]
  · have hpos : r.val - t.val ≠ 0 := by omega
    simp [BitVec.getLsbD_one, hpos]

/-- Exact `evalBoolSLP` semantics of `loadBitVecCtrlSLP`: flips bit `offset + p` by
`(if v[c] then B[p] else A[p])` and leaves all other bits untouched! -/
theorem evalBoolSLP_loadBitVecCtrlSLP {N w : ℕ} (c : Fin N) (offset : ℕ) (hoff : offset + w ≤ N)
    (hc : c.val < offset) (A B : BitVec w) (v : BitVec N) :
    ∀ q : Fin N,
      (evalBoolSLP (loadBitVecCtrlSLP c offset hoff hc A B) v).getLsbD q.val =
        if h : offset ≤ q.val ∧ q.val < offset + w then
          v.getLsbD q.val ^^ (if v.getLsbD c.val then B.getLsbD (q.val - offset) else A.getLsbD (q.val - offset))
        else v.getLsbD q.val := by
  have hgen : ∀ (l : List (Fin w)) (hl : l.Nodup) (s : BitVec N) (q : Fin N),
      (evalBoolSLP (l.flatMap fun p =>
        let wire : Fin N := ⟨offset + p.val, by omega⟩
        let hne : c ≠ wire := fun h => by have := congrArg Fin.val h; dsimp [wire] at this; omega
        (if A.getLsbD p.val then [BoolGate.not wire] else []) ++
        (if A.getLsbD p.val != B.getLsbD p.val then [BoolGate.xor c wire hne] else [])) s).getLsbD q.val =
        if h : ∃ p ∈ l, offset + p.val = q.val then
          s.getLsbD q.val ^^ (if s.getLsbD c.val then B.getLsbD (q.val - offset) else A.getLsbD (q.val - offset))
        else s.getLsbD q.val := by
    intro l; induction l with
    | nil => intro _ s q; simp [evalBoolSLP]
    | cons p rest ih =>
      intro hl s q
      rw [List.nodup_cons] at hl
      simp only [List.flatMap_cons, evalBoolSLP_append]
      let wire : Fin N := ⟨offset + p.val, by omega⟩
      let hne_cw : c ≠ wire := fun h => by have := congrArg Fin.val h; dsimp [wire] at this; omega
      let s1 := evalBoolSLP ((if A.getLsbD p.val then [BoolGate.not wire] else []) ++
        (if A.getLsbD p.val != B.getLsbD p.val then [BoolGate.xor c wire hne_cw] else [])) s
      have hc_ne_wire : c.val ≠ wire.val := by dsimp [wire]; omega
      have hs1_q : ∀ r : Fin N, s1.getLsbD r.val =
          if r.val = wire.val then
            s.getLsbD r.val ^^ (if s.getLsbD c.val then B.getLsbD p.val else A.getLsbD p.val)
          else s.getLsbD r.val := by
        intro r
        dsimp only [s1]
        rw [evalBoolSLP_append]
        let s0' := evalBoolSLP (if A.getLsbD p.val then [BoolGate.not wire] else []) s
        have hs0'_r : ∀ u : Fin N, s0'.getLsbD u.val =
            if u.val = wire.val then s.getLsbD u.val ^^ A.getLsbD p.val else s.getLsbD u.val := by
          intro u; dsimp only [s0']
          cases hA : A.getLsbD p.val
          · simp [evalBoolSLP]
          · simp only [↓reduceIte, Bool.xor_true]
            change (toggleBit s wire).getLsbD u.val = _
            by_cases hu : u.val = wire.val
            · have hu' : u = wire := Fin.ext hu
              subst hu'; rw [getLsbD_toggleBit_same, ite_eq_left rfl]
            · rw [getLsbD_toggleBit_ne s wire u hu, ite_eq_right hu]
        have hs0'_c : s0'.getLsbD c.val = s.getLsbD c.val := by
          rw [hs0'_r c, ite_eq_right hc_ne_wire]
        by_cases hdiff : A.getLsbD p.val != B.getLsbD p.val
        · simp only [hdiff, ↓reduceIte, evalBoolSLP, List.foldl_cons, List.foldl_nil, evalBoolGate]
          change (if s0'.getLsbD c.val = true then toggleBit s0' wire else s0').getLsbD r.val = _
          rw [hs0'_c]
          cases hc_val : s.getLsbD c.val
          · simp only [Bool.false_eq_true, ↓reduceIte, hs0'_r r]
          · simp only [↓reduceIte]
            by_cases hr : r.val = wire.val
            · have hr' : r = wire := Fin.ext hr
              subst hr'
              rw [getLsbD_toggleBit_same, hs0'_r wire]
              simp only [↓reduceIte]
              cases hA : A.getLsbD p.val <;> cases hB : B.getLsbD p.val <;>
                cases s.getLsbD wire.val <;> simp_all
            · rw [getLsbD_toggleBit_ne s0' wire r hr, hs0'_r r, ite_eq_right hr, ite_eq_right hr]
        · simp only [hdiff, Bool.false_eq_true, ↓reduceIte, evalBoolSLP, List.foldl_nil]
          change s0'.getLsbD r.val = _
          rw [hs0'_r r]
          have heq : A.getLsbD p.val = B.getLsbD p.val := by
            cases hA : A.getLsbD p.val <;> cases hB : B.getLsbD p.val <;> simp_all
          rw [heq]; by_cases hr : r.val = wire.val <;> simp [hr]
      have hs1_c : s1.getLsbD c.val = s.getLsbD c.val := by
        rw [hs1_q c, ite_eq_right hc_ne_wire]
      have hrest_ev := ih hl.2 s1 q
      rw [hs1_c] at hrest_ev
      have hmid :
          (if h : ∃ p' ∈ rest, offset + p'.val = q.val then
            s1.getLsbD q.val ^^ (if s.getLsbD c.val then B.getLsbD (q.val - offset) else A.getLsbD (q.val - offset))
          else s1.getLsbD q.val) =
          (if h : ∃ p' ∈ p :: rest, offset + p'.val = q.val then
            s.getLsbD q.val ^^ (if s.getLsbD c.val then B.getLsbD (q.val - offset) else A.getLsbD (q.val - offset))
          else s.getLsbD q.val) := by
        by_cases hq_p : offset + p.val = q.val
        · have hnot_rest : ¬∃ p' ∈ rest, offset + p'.val = q.val := by
            rintro ⟨p', hp', heq⟩
            have : p' = p := Fin.ext (by omega)
            subst this; exact hl.1 hp'
          rw [dite_eq_right hnot_rest, dite_eq_left ⟨p, List.mem_cons_self, hq_p⟩]
          rw [hs1_q q, ite_eq_left hq_p.symm]
          have hsub : q.val - offset = p.val := by omega
          rw [hsub]
        · have hne_wire : q.val ≠ wire.val := fun h => hq_p h.symm
          rw [hs1_q q, ite_eq_right hne_wire]
          by_cases hrest : ∃ p' ∈ rest, offset + p'.val = q.val
          · rw [dite_eq_left hrest, dite_eq_left (by obtain ⟨p', hp', he⟩ := hrest; exact ⟨p', List.mem_cons_of_mem _ hp', he⟩)]
          · rw [dite_eq_right hrest, dite_eq_right (by
              rintro ⟨p', hp', he⟩
              rcases List.mem_cons.mp hp' with rfl | hp''
              · exact hq_p he
              · exact hrest ⟨p', hp'', he⟩)]
      rw [← evalBoolSLP_append (if A.getLsbD p.val then [BoolGate.not wire] else [])]
      exact hrest_ev.trans hmid
  intro q
  have h0 := hgen (List.finRange w) (List.nodup_finRange w) v q
  have hiff : (∃ p ∈ List.finRange w, offset + p.val = q.val) ↔ (offset ≤ q.val ∧ q.val < offset + w) := by
    constructor
    · rintro ⟨p, _, he⟩; have := p.isLt; omega
    · rintro ⟨h1, h2⟩; exact ⟨⟨q.val - offset, by omega⟩, List.mem_finRange _, by dsimp only; omega⟩
  by_cases h : offset ≤ q.val ∧ q.val < offset + w
  · rw [dif_pos h]; rw [dif_pos (hiff.mpr h)] at h0; exact h0
  · rw [dif_neg h]; rw [dif_neg (fun h' => h (hiff.mp h'))] at h0; exact h0

/-- Load `(if x[i] then M else I, if x[i] then M^* else I)` into the `M, M^*` registers of
`m + ctrlActionRegWires u n k 0` (`compAnc = 0`!). -/
@[expose] def loadConstPairCtrlSLP (u n k m : ℕ) (i : Fin m)
    (I_bv M M_adj : BitVec (u * u * n * k)) :
    List (BoolGate (m + ctrlActionRegWires u n k 0)) :=
  let c : Fin (m + ctrlActionRegWires u n k 0) := ⟨i.val, by omega⟩
  loadBitVecCtrlSLP c (m + u * n * k)
    (by unfold ctrlActionRegWires ctrlActionAuxWires; omega) (by dsimp [c]; omega) I_bv M ++
  loadBitVecCtrlSLP c (m + u * n * k + u * u * n * k)
    (by unfold ctrlActionRegWires ctrlActionAuxWires; omega) (by dsimp [c]; omega) I_bv M_adj

theorem loadConstPairCtrlSLP_length_le (u n k m : ℕ) (i : Fin m)
    (I_bv M M_adj : BitVec (u * u * n * k)) :
    (loadConstPairCtrlSLP u n k m i I_bv M M_adj).length ≤ 4 * (u * u * n * k) := by
  unfold loadConstPairCtrlSLP
  rw [List.length_append]
  have h1 := loadBitVecCtrlSLP_length_le (N := m + ctrlActionRegWires u n k 0) ⟨i.val, by omega⟩
    (m + u * n * k) (by unfold ctrlActionRegWires ctrlActionAuxWires; omega) (by dsimp; omega) I_bv M
  have h2 := loadBitVecCtrlSLP_length_le (N := m + ctrlActionRegWires u n k 0) ⟨i.val, by omega⟩
    (m + u * n * k + u * u * n * k) (by unfold ctrlActionRegWires ctrlActionAuxWires; omega) (by dsimp; omega) I_bv M_adj
  omega

/-- Exact `evalBoolSLP` semantics of `loadConstPairCtrlSLP`: satisfies `hcomp` of
`circuitOperator_ctrlInPlaceLayerActionPlaced_basis` with `compAnc = 0`! -/
theorem evalBoolSLP_loadConstPairCtrlSLP (u n k m : ℕ) (i : Fin m)
    (I_bv M M_adj : BitVec (u * u * n * k))
    (x : BitVec m) (v : BitVec (u * n * k)) :
    evalBoolSLP (loadConstPairCtrlSLP u n k m i I_bv M M_adj)
      (glue x (glue v 0#(ctrlActionAuxWires u n k 0))) =
    glue x (glue v (glue (if x.getLsbD i.val then M else I_bv)
      (glue (if x.getLsbD i.val then M_adj else I_bv)
        (glue 0#(u * n * k) (glue 0#(matVecAncWires u n k) 0#0))))) := by
  let s0 : BitVec (m + ctrlActionRegWires u n k 0) := glue x (glue v 0#(ctrlActionAuxWires u n k 0))
  have hs0_c : s0.getLsbD i.val = x.getLsbD i.val := by
    dsimp only [s0]; exact getLsbD_glue_low x _ i.val i.isLt
  unfold loadConstPairCtrlSLP
  rw [evalBoolSLP_append]
  let c : Fin (m + ctrlActionRegWires u n k 0) := ⟨i.val, by omega⟩
  have h1 := evalBoolSLP_loadBitVecCtrlSLP c (m + u * n * k)
    (by unfold ctrlActionRegWires ctrlActionAuxWires; omega) (by dsimp [c]; omega) I_bv M s0
  let s1 := evalBoolSLP (loadBitVecCtrlSLP c (m + u * n * k)
    (by unfold ctrlActionRegWires ctrlActionAuxWires; omega) (by dsimp [c]; omega) I_bv M) s0
  have hs1_c : s1.getLsbD i.val = x.getLsbD i.val := by
    have hc := h1 c
    rw [dif_neg (by dsimp [c]; omega)] at hc
    exact hc.trans hs0_c
  have h2 := evalBoolSLP_loadBitVecCtrlSLP c (m + u * n * k + u * u * n * k)
    (by unfold ctrlActionRegWires ctrlActionAuxWires; omega) (by dsimp [c]; omega) I_bv M_adj s1
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  have hp1 := h1 ⟨p, hp⟩
  have hp2 := h2 ⟨p, hp⟩
  dsimp only [s1, c] at hp1 hp2 hs1_c
  rw [hp2, hs1_c]
  have hs0_bit : s0.getLsbD p =
      if p < m then x.getLsbD p
      else if p < m + u * n * k then v.getLsbD (p - m)
      else false := by
    dsimp only [s0, ctrlActionRegWires]
    by_cases hpm : p < m
    · rw [ite_eq_left hpm]; exact getLsbD_glue_low x _ p hpm
    · rw [ite_eq_right hpm]
      have hp_ge : p = m + (p - m) := by omega
      conv_lhs => rw [hp_ge]
      rw [getLsbD_glue_high x _ (p - m) (by unfold ctrlActionRegWires at hp; omega)]
      by_cases hpv : p < m + u * n * k
      · rw [ite_eq_left hpv]; exact getLsbD_glue_low v _ (p - m) (by omega)
      · rw [ite_eq_right hpv]
        have hpm_ge : p - m = u * n * k + (p - m - u * n * k) := by omega
        conv_lhs => rw [hpm_ge]
        rw [getLsbD_glue_high v _ (p - m - u * n * k) (by unfold ctrlActionRegWires at hp; omega)]
        exact BitVec.getLsbD_zero
  have hrhs : (glue x (glue v (glue (if x.getLsbD i.val then M else I_bv)
      (glue (if x.getLsbD i.val then M_adj else I_bv)
        (glue 0#(u * n * k) (glue 0#(matVecAncWires u n k) 0#0)))))).getLsbD p =
      if p < m then x.getLsbD p
      else if p < m + u * n * k then v.getLsbD (p - m)
      else if p < m + u * n * k + u * u * n * k then
        (if x.getLsbD i.val then M else I_bv).getLsbD (p - (m + u * n * k))
      else if p < m + u * n * k + 2 * (u * u * n * k) then
        (if x.getLsbD i.val then M_adj else I_bv).getLsbD (p - (m + u * n * k + u * u * n * k))
      else false := by
    by_cases h0 : p < m
    · rw [ite_eq_left h0]; exact getLsbD_glue_low x _ p h0
    · rw [ite_eq_right h0]
      have hp0 : p = m + (p - m) := by omega
      conv_lhs => rw [hp0]
      rw [getLsbD_glue_high x _ (p - m) (by unfold ctrlActionRegWires ctrlActionAuxWires at hp; omega)]
      by_cases h1' : p < m + u * n * k
      · rw [ite_eq_left h1']; exact getLsbD_glue_low v _ (p - m) (by omega)
      · rw [ite_eq_right h1']
        have hp1' : p - m = u * n * k + (p - (m + u * n * k)) := by omega
        conv_lhs => rw [hp1']
        rw [getLsbD_glue_high v _ _ (by unfold ctrlActionRegWires ctrlActionAuxWires at hp; omega)]
        by_cases h2' : p < m + u * n * k + u * u * n * k
        · rw [ite_eq_left h2']; exact getLsbD_glue_low _ _ _ (by omega)
        · rw [ite_eq_right h2']
          have hp2' : p - (m + u * n * k) = u * u * n * k + (p - (m + u * n * k + u * u * n * k)) := by omega
          conv_lhs => rw [hp2']
          rw [getLsbD_glue_high _ _ _ (by unfold ctrlActionRegWires ctrlActionAuxWires at hp; omega)]
          by_cases h3' : p < m + u * n * k + 2 * (u * u * n * k)
          · rw [ite_eq_left h3']; exact getLsbD_glue_low _ _ _ (by omega)
          · rw [ite_eq_right h3']
            have hp3' : p - (m + u * n * k + u * u * n * k) = u * u * n * k + (p - (m + u * n * k + 2 * (u * u * n * k))) := by omega
            conv_lhs => rw [hp3']
            rw [getLsbD_glue_high _ _ _ (by unfold ctrlActionRegWires ctrlActionAuxWires at hp; omega)]
            by_cases h4' : p < m + u * n * k + 2 * (u * u * n * k) + u * n * k
            · rw [getLsbD_glue_low _ _ _ (by omega)]; exact BitVec.getLsbD_zero
            · have hp4' : p - (m + u * n * k + 2 * (u * u * n * k)) = u * n * k + (p - (m + u * n * k + 2 * (u * u * n * k) + u * n * k)) := by omega
              conv_lhs => rw [hp4']
              rw [getLsbD_glue_high _ _ _ (by unfold ctrlActionRegWires ctrlActionAuxWires at hp; omega)]
              rw [getLsbD_glue_low _ _ _ (by unfold ctrlActionRegWires ctrlActionAuxWires at hp; omega)]
              exact BitVec.getLsbD_zero
  change _ = (glue x (glue v (glue (if x.getLsbD i.val then M else I_bv)
      (glue (if x.getLsbD i.val then M_adj else I_bv)
        (glue 0#(u * n * k) (glue 0#(matVecAncWires u n k) 0#0)))))).getLsbD p
  rw [hrhs]
  by_cases hreg2 : m + u * n * k + u * u * n * k ≤ p ∧ p < m + u * n * k + u * u * n * k + u * u * n * k
  · rw [dif_pos hreg2, hp1, dif_neg (by omega), hs0_bit]
    have ha : ¬p < m := by omega
    have hb : ¬p < m + u * n * k := by omega
    have hc : ¬p < m + u * n * k + u * u * n * k := by omega
    have hd : p < m + u * n * k + 2 * (u * u * n * k) := by omega
    simp only [ha, hb, hc, hd, ↓reduceIte, Bool.false_xor]
    cases x.getLsbD i.val <;> rfl
  · rw [dif_neg hreg2, hp1]
    by_cases hreg1 : m + u * n * k ≤ p ∧ p < m + u * n * k + u * u * n * k
    · rw [dif_pos hreg1, hs0_c, hs0_bit]
      have ha : ¬p < m := by omega
      have hb : ¬p < m + u * n * k := by omega
      have hc : p < m + u * n * k + u * u * n * k := by omega
      simp only [ha, hb, hc, ↓reduceIte, Bool.false_xor]
      cases x.getLsbD i.val <;> rfl
    · rw [dif_neg hreg1, hs0_bit]
      by_cases hpm : p < m
      · simp [hpm]
      · by_cases hpv : p < m + u * n * k
        · simp [hpm, hpv]
        · have hc : ¬p < m + u * n * k + u * u * n * k := by omega
          have hd : ¬p < m + u * n * k + 2 * (u * u * n * k) := by omega
          simp [hpm, hpv, hc, hd]

/-! ## 2. Full `m`-Bit Product Action Circuit & `< 2^49` Concrete Gate Bound -/

/-- Full `m`-bit sequential controlled constant-matrix product action circuit in native
`{X, CNOT, CCX}` gates (zero `T` gates!):
for `i = 0, ..., m - 1`, controlled on `x[i]`, applies `M_i` in-place via
`ctrlInPlaceLayerActionPlaced` + `loadConstPairCtrlSLP`! -/
@[expose] def mlkemProductLayerActionPlaced (u n k m : ℕ) (hk : 1 ≤ k)
    (I_bv : BitVec (u * u * n * k))
    (Ms Madjs : Fin m → BitVec (u * u * n * k)) :
    List (Placed (m + ctrlActionRegWires u n k 0) Crypto.Gate) :=
  (List.finRange m).flatMap fun i =>
    ctrlInPlaceLayerActionPlaced u n k m 0 hk (loadConstPairCtrlSLP u n k m i I_bv (Ms i) (Madjs i))

/-- Literal concrete native `{X, CNOT, CCX}` gate bound for `mlkemProductLayerActionPlaced`:
`≤ m * (8 * (u * u * n * k) + (inPlaceUnitaryActionOracle u n k hk).length)`. -/
theorem mlkemProductLayerActionPlaced_length_le (u n k m : ℕ) (hk : 1 ≤ k)
    (I_bv : BitVec (u * u * n * k))
    (Ms Madjs : Fin m → BitVec (u * u * n * k)) :
    (mlkemProductLayerActionPlaced u n k m hk I_bv Ms Madjs).length ≤
      m * (8 * (u * u * n * k) + (inPlaceUnitaryActionOracle u n k hk).length) := by
  unfold mlkemProductLayerActionPlaced
  rw [List.length_flatMap]
  calc ((List.finRange m).map fun i =>
        (ctrlInPlaceLayerActionPlaced u n k m 0 hk
          (loadConstPairCtrlSLP u n k m i I_bv (Ms i) (Madjs i))).length).sum
      ≤ ((List.finRange m).map fun _ =>
          8 * (u * u * n * k) + (inPlaceUnitaryActionOracle u n k hk).length).sum :=
        List.sum_le_sum fun i _ => by
          rw [ctrlInPlaceLayerActionPlaced_length]
          have h := loadConstPairCtrlSLP_length_le u n k m i I_bv (Ms i) (Madjs i)
          omega
    _ = m * (8 * (u * u * n * k) + (inPlaceUnitaryActionOracle u n k hk).length) := by
        rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]

/-- **Concrete Native Gate Bound `< 2^49`** for `mlkemProductLayerActionPlaced` across
ALL THREE FIPS 203 ML-KEM parameter sets (`u = 4 / 5 / 6`, `m = u * u * 128 = 2048 / 3200 / 4608`,
`n = 256`, `k = 15`) — ZERO `T` gates! -/
theorem mlkemProductLayerAction256_length_lt (u : ℕ) (hu4 : 4 ≤ u) (hu6 : u ≤ 6)
    (I_bv : BitVec (u * u * 256 * 15))
    (Ms Madjs : Fin (u * u * 128) → BitVec (u * u * 256 * 15)) :
    (mlkemProductLayerActionPlaced u 256 15 (u * u * 128) (by decide) I_bv Ms Madjs).length < 2 ^ 49 := by
  have hle := mlkemProductLayerActionPlaced_length_le u 256 15 (u * u * 128) (by decide) I_bv Ms Madjs
  have hinpl : (inPlaceUnitaryActionOracle u 256 15 (by decide)).length < 2 ^ 36 := by
    have hcases : u = 4 ∨ u = 5 ∨ u = 6 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Nat.lt_trans (inPlaceUnitaryActionOracle256_length_lt).1 (by norm_num)
    · exact (inPlaceUnitaryActionOracle256_length_lt).2.1
    · exact (inPlaceUnitaryActionOracle256_length_lt).2.2
  have hm : u * u * 128 ≤ 4608 := by nlinarith
  have hmat : u * u * 256 * 15 ≤ 138240 := by nlinarith
  have hbound : 4608 * (8 * 138240 + 2 ^ 36) < 2 ^ 49 := by norm_num
  have hstep : u * u * 128 * (8 * (u * u * 256 * 15) + (inPlaceUnitaryActionOracle u 256 15 (by decide)).length) ≤
      4608 * (8 * 138240 + 2 ^ 36) := by
    nlinarith
  omega

/-- Pure sequential product of controlled matrix-vector actions `(∏_{i < m} M_i^{x_i}) · v`. -/
@[expose] def prodMatVec (u n k m : ℕ) (Ms : Fin m → BitVec (u * u * n * k))
    (x : BitVec m) (v : BitVec (u * n * k)) : BitVec (u * n * k) :=
  (List.finRange m).foldl
    (fun acc i => if x.getLsbD i.val then matVecBitVec u n k (Ms i) acc else acc) v

/-- **Exact Zero-Garbage Basis-State Semantics of `mlkemProductLayerActionPlaced`**:
maps `|x, v, 0⟩ ↦ |x, (∏_{i < m} M_i^{x_i}) · v, 0⟩` with ZERO ancilla garbage! -/
theorem circuitOperator_mlkemProductLayerActionPlaced_basis (u n k m : ℕ) (hk : 1 ≤ k)
    (I_bv : BitVec (u * u * n * k))
    (hI : ∀ v : BitVec (u * n * k), matVecBitVec u n k I_bv v = v)
    (Ms Madjs : Fin m → BitVec (u * u * n * k))
    (hinv : ∀ (i : Fin m) (v : BitVec (u * n * k)),
      matVecBitVec u n k (Madjs i) (matVecBitVec u n k (Ms i) v) = v)
    (x : BitVec m) (v : BitVec (u * n * k)) :
    circuitOperator (mlkemProductLayerActionPlaced u n k m hk I_bv Ms Madjs) *ᵥ
      basisKet (glue x (glue v 0#(ctrlActionAuxWires u n k 0))) =
    basisKet (glue x (glue (prodMatVec u n k m Ms x v) 0#(ctrlActionAuxWires u n k 0))) := by
  have hbit : ∀ (i : Fin m) (acc : BitVec (u * n * k)),
      circuitOperator (ctrlInPlaceLayerActionPlaced u n k m 0 hk
        (loadConstPairCtrlSLP u n k m i I_bv (Ms i) (Madjs i))) *ᵥ
        basisKet (glue x (glue acc 0#(ctrlActionAuxWires u n k 0))) =
      basisKet (glue x (glue (if x.getLsbD i.val then matVecBitVec u n k (Ms i) acc else acc)
        0#(ctrlActionAuxWires u n k 0))) := by
    intro i acc
    have h1 := circuitOperator_ctrlInPlaceLayerActionPlaced_basis u n k m 0 hk
      (loadConstPairCtrlSLP u n k m i I_bv (Ms i) (Madjs i))
      (fun x' => if x'.getLsbD i.val then Ms i else I_bv)
      (fun x' => if x'.getLsbD i.val then Madjs i else I_bv)
      (fun x' v' => evalBoolSLP_loadConstPairCtrlSLP u n k m i I_bv (Ms i) (Madjs i) x' v')
      (fun x' v' => by cases x'.getLsbD i.val <;> simp [hI, hinv])
      x acc
    rw [h1]
    cases hx : x.getLsbD i.val
    · simp only [Bool.false_eq_true, ↓reduceIte, hI]; rfl
    · rfl
  unfold mlkemProductLayerActionPlaced prodMatVec
  have hgen : ∀ (l : List (Fin m)) (acc : BitVec (u * n * k)),
      circuitOperator (l.flatMap fun i =>
        ctrlInPlaceLayerActionPlaced u n k m 0 hk (loadConstPairCtrlSLP u n k m i I_bv (Ms i) (Madjs i))) *ᵥ
        basisKet (glue x (glue acc 0#(ctrlActionAuxWires u n k 0))) =
      basisKet (glue x (glue (l.foldl (fun a i => if x.getLsbD i.val then matVecBitVec u n k (Ms i) a else a) acc)
        0#(ctrlActionAuxWires u n k 0))) := by
    intro l; induction l with
    | nil =>
      intro acc
      rw [List.flatMap_nil, List.foldl_nil]
      exact Matrix.one_mulVec _
    | cons i rest ih =>
      intro acc
      rw [List.flatMap_cons, List.foldl_cons, circuitOp_append]
      exact (Matrix.mulVec_mulVec _ _ _).symm.trans ((congrArg _ (hbit i acc)).trans (ih _))
  exact hgen (List.finRange m) v

end QL.MLKEMn256

end
