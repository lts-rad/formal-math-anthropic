/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectTensorEpisode

/-!
# Exact `circuitOperator` Semantics of `remapPlacedList`, `tensorPrepPlaced`, and `tensorCtrlActionPlaced`

Proves the general wire-remapping operator theorem for `Placed` circuits and specializes it to
`ν`-copy tensor-product HSP episodes (`MLKEMDirectTensorEpisode.lean`):

1. **`sliceBits` / `patchBits`** & **`remapPlaced_operator_mulVec`** /
   **`circuitOperator_remapPlacedList_mulVec`**: for ANY injective wire map `f : Fin n → Fin N`
   and ANY circuit `l : List (Placed n Crypto.Gate)`,
   `(circuitOperator (remapPlacedList f hf l) *ᵥ ψ) w =
     (circuitOperator l *ᵥ fun u => ψ (patchBits f w u)) (sliceBits f w)`.
2. **`blockSlice` / `packBlocks`**: bijection `BitVec (ν * r) ≃ (Fin ν → BitVec r)` matching
   `tensorState` and `tensorRep`.
3. **`circuitOperator_tensorPrepPlaced_zero`**: `tensorPrepPlaced m r ν prep` prepares the exact
   `ν`-copy tensor state `|0^m⟩ ⊗ (U_prep |0^r⟩)^{⊗ ν}`!
4. **`circuitOperator_tensorCtrlActionPlaced_mulVec`**: if `action` acts control-diagonally as
   `(U_act *ᵥ (|x⟩ ⊗ |φ⟩)) (glue x y) = (A_x *ᵥ φ) y`, then `tensorCtrlActionPlaced m r ν action`
   acts on `|x⟩ ⊗ |φ⟩^{⊗ ν}` as `|x⟩ ⊗ (A_x *ᵥ φ)^{⊗ ν}`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

private lemma getLsbD_ofFnLE_eq {n : ℕ} (f : Fin n → Bool) (j : ℕ) :
    (BitVec.ofFnLE f).getLsbD j = if h : j < n then f ⟨j, h⟩ else false :=
  Crypto.getLsbD_toBV f j

private lemma circuitOperator_append {n : ℕ} (a b : List (Placed n Crypto.Gate)) :
    circuitOperator (a ++ b) = circuitOperator b * circuitOperator a := by
  induction a with
  | nil => simp [circuitOperator]
  | cons p tl ih =>
    simp only [List.cons_append, circuitOperator, ih, Matrix.mul_assoc]

/-! ## 1. General Wire-Remapping `sliceBits` / `patchBits` & `circuitOperator_remapPlacedList_mulVec` -/

/-- Extract the `n` bits along an injective wire map `f : Fin n → Fin N`. -/
@[expose] def sliceBits {n N : ℕ} (f : Fin n → Fin N) (w : BitVec N) : BitVec n :=
  BitVec.ofFnLE fun j : Fin n => w.getLsbD (f j).val

/-- Overwrite the `n` wires in `range f` of `base : BitVec N` with `u : BitVec n`, leaving all
wires outside `range f` unchanged. -/
@[expose] noncomputable def patchBits {n N : ℕ} (f : Fin n → Fin N)
    (base : BitVec N) (u : BitVec n) : BitVec N :=
  BitVec.ofFnLE fun k : Fin N =>
    if h : ∃ j : Fin n, f j = k then u.getLsbD h.choose.val else base.getLsbD k.val

lemma getLsbD_sliceBits {n N : ℕ} (f : Fin n → Fin N) (w : BitVec N) (j : Fin n) :
    (sliceBits f w).getLsbD j.val = w.getLsbD (f j).val := by
  unfold sliceBits
  rw [getLsbD_ofFnLE_eq, dif_pos j.isLt]

lemma getLsbD_patchBits_mem {n N : ℕ} (f : Fin n → Fin N) (hf : Function.Injective f)
    (base : BitVec N) (u : BitVec n) (j : Fin n) :
    (patchBits f base u).getLsbD (f j).val = u.getLsbD j.val := by
  unfold patchBits
  rw [getLsbD_ofFnLE_eq, dif_pos (f j).isLt]
  have hex : ∃ j' : Fin n, f j' = f j := ⟨j, rfl⟩
  rw [dif_pos hex]
  have hch : hex.choose = j := hf hex.choose_spec
  rw [hch]

lemma getLsbD_patchBits_not_mem {n N : ℕ} (f : Fin n → Fin N)
    (base : BitVec N) (u : BitVec n) (k : Fin N) (hk : ∀ j : Fin n, f j ≠ k) :
    (patchBits f base u).getLsbD k.val = base.getLsbD k.val := by
  unfold patchBits
  rw [getLsbD_ofFnLE_eq, dif_pos k.isLt]
  have hnot : ¬ ∃ j : Fin n, f j = k := fun ⟨j, hj⟩ => hk j hj
  rw [dif_neg hnot]

lemma patchBits_sliceBits {n N : ℕ} (f : Fin n → Fin N) (hf : Function.Injective f)
    (w : BitVec N) : patchBits f w (sliceBits f w) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  let kf : Fin N := ⟨k, hk⟩
  by_cases hmem : ∃ j : Fin n, f j = kf
  · obtain ⟨j, hj⟩ := hmem
    have hval : (f j).val = k := congrArg Fin.val hj
    rw [← hval, getLsbD_patchBits_mem f hf, getLsbD_sliceBits]
  · rw [show k = kf.val from rfl, getLsbD_patchBits_not_mem f w _ kf (fun j hj => hmem ⟨j, hj⟩)]

lemma sliceBits_patchBits {n N : ℕ} (f : Fin n → Fin N) (hf : Function.Injective f)
    (base : BitVec N) (u : BitVec n) : sliceBits f (patchBits f base u) = u := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  let jf : Fin n := ⟨j, hj⟩
  change (sliceBits f (patchBits f base u)).getLsbD jf.val = u.getLsbD jf.val
  rw [getLsbD_sliceBits, getLsbD_patchBits_mem f hf]

lemma patchBits_patchBits {n N : ℕ} (f : Fin n → Fin N) (hf : Function.Injective f)
    (base : BitVec N) (u v : BitVec n) :
    patchBits f (patchBits f base u) v = patchBits f base v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  let kf : Fin N := ⟨k, hk⟩
  by_cases hmem : ∃ j : Fin n, f j = kf
  · obtain ⟨j, hj⟩ := hmem
    have hval : (f j).val = k := congrArg Fin.val hj
    rw [← hval, getLsbD_patchBits_mem f hf, getLsbD_patchBits_mem f hf]
  · have hnot : ∀ j : Fin n, f j ≠ kf := fun j hj => hmem ⟨j, hj⟩
    change (patchBits f (patchBits f base u) v).getLsbD kf.val = (patchBits f base v).getLsbD kf.val
    rw [getLsbD_patchBits_not_mem f _ v kf hnot,
        getLsbD_patchBits_not_mem f base u kf hnot,
        getLsbD_patchBits_not_mem f base v kf hnot]

/-- Single-gate wire-remapping operator identity for ANY injective `f : Fin n → Fin N`. -/
theorem remapPlaced_operator_mulVec {n N : ℕ} (f : Fin n → Fin N) (hf : Function.Injective f)
    (p : Placed n Crypto.Gate) (ψ : BitVec N → ℂ) (w : BitVec N) :
    ((remapPlaced f hf p).operator *ᵥ ψ) w =
      (p.operator *ᵥ (fun u => ψ (patchBits f w u))) (sliceBits f w) := by
  simp only [Matrix.mulVec, dotProduct, Placed.operator, onQubits, Matrix.of_apply, remapPlaced]
  rw [← Finset.sum_subset (Finset.filter_subset (fun y : BitVec N => ∀ k : Fin N, (∀ j, f j ≠ k) → w.getLsbD k.val = y.getLsbD k.val) Finset.univ)]
  · refine Finset.sum_bij'
      (fun y _ => sliceBits f y)
      (fun u _ => patchBits f w u)
      (fun _ _ => Finset.mem_univ _)
      (fun u _ => by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun k hk => ?_⟩
        rw [getLsbD_patchBits_not_mem f w u k hk])
      (fun y hy => by
        rw [Finset.mem_filter] at hy
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        let kf : Fin N := ⟨k, hk⟩
        by_cases hmem : ∃ j : Fin n, f j = kf
        · obtain ⟨j, hj⟩ := hmem
          have hval : (f j).val = k := congrArg Fin.val hj
          rw [← hval, getLsbD_patchBits_mem f hf, getLsbD_sliceBits]
        · have hnot : ∀ j : Fin n, f j ≠ kf := fun j hj => hmem ⟨j, hj⟩
          change (patchBits f w (sliceBits f y)).getLsbD kf.val = y.getLsbD kf.val
          rw [getLsbD_patchBits_not_mem f w _ kf hnot]
          exact hy.2 kf hnot)
      (fun u _ => sliceBits_patchBits f hf w u)
      (fun y hy => by
        rw [Finset.mem_filter] at hy
        have hagree : AgreeOff (fun j => f (p.qubit j)) w y ↔
            AgreeOff p.qubit (sliceBits f w) (sliceBits f y) := by
          constructor
          · intro h k hk
            change (sliceBits f w).getLsbD k.val = (sliceBits f y).getLsbD k.val
            rw [getLsbD_sliceBits, getLsbD_sliceBits]
            exact h (f k) fun j heq => hk j (hf heq)
          · intro h k hk
            by_cases hmem : ∃ j : Fin n, f j = k
            · obtain ⟨j, hj⟩ := hmem
              subst hj
              have h1 : (sliceBits f w).getLsbD j.val = (sliceBits f y).getLsbD j.val :=
                h j fun i heq => hk i (congrArg f heq)
              rwa [getLsbD_sliceBits, getLsbD_sliceBits] at h1
            · exact hy.2 k fun j hj => hmem ⟨j, hj⟩
        have hpick : ∀ z : BitVec N, pick (fun j => f (p.qubit j)) z = pick p.qubit (sliceBits f z) := by
          intro z
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          unfold pick
          rw [getLsbD_ofFnLE_eq, getLsbD_ofFnLE_eq, dite_eq_left hj, dite_eq_left hj]
          exact (getLsbD_sliceBits f z (p.qubit ⟨j, hj⟩)).symm
        have hpat : patchBits f w (sliceBits f y) = y := by
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          let kf : Fin N := ⟨k, hk⟩
          by_cases hmem : ∃ j : Fin n, f j = kf
          · obtain ⟨j, hj⟩ := hmem
            have hval : (f j).val = k := congrArg Fin.val hj
            rw [← hval, getLsbD_patchBits_mem f hf, getLsbD_sliceBits]
          · have hnot : ∀ j : Fin n, f j ≠ kf := fun j hj => hmem ⟨j, hj⟩
            change (patchBits f w (sliceBits f y)).getLsbD kf.val = y.getLsbD kf.val
            rw [getLsbD_patchBits_not_mem f w _ kf hnot]
            exact hy.2 kf hnot
        have hmat : (if AgreeOff (fun j => f (p.qubit j)) w y then
              Gates.Matrices.mat p.gate (pick (fun j => f (p.qubit j)) w) (pick (fun j => f (p.qubit j)) y)
            else 0) =
            (if AgreeOff p.qubit (sliceBits f w) (sliceBits f y) then
              Gates.Matrices.mat p.gate (pick p.qubit (sliceBits f w)) (pick p.qubit (sliceBits f y))
            else 0) := by
          split_ifs with h1 h2 h3
          · rw [hpick w, hpick y]
          · exact absurd (hagree.mp h1) h2
          · exact absurd (hagree.mpr h3) h1
          · rfl
        exact congrArg₂ (· * ·) hmat (congrArg ψ hpat.symm))
  · intro y _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hna : ¬ AgreeOff (fun j => f (p.qubit j)) w y := by
      intro hall
      apply hnot
      intro k hk
      exact hall k fun j heq => hk (p.qubit j) heq
    simp only [hna, ↓reduceIte, zero_mul]

/-- **Circuit-Level Wire-Remapping Theorem**:
for ANY injective `f : Fin n → Fin N` and ANY circuit `l : List (Placed n Crypto.Gate)`,
`circuitOperator (remapPlacedList f hf l)` acts on the `f`-slice of `w` as `circuitOperator l`,
leaving all wires outside `range f` unchanged! -/
theorem circuitOperator_remapPlacedList_mulVec {n N : ℕ} (f : Fin n → Fin N)
    (hf : Function.Injective f) (l : List (Placed n Crypto.Gate))
    (ψ : BitVec N → ℂ) (w : BitVec N) :
    (circuitOperator (remapPlacedList f hf l) *ᵥ ψ) w =
      (circuitOperator l *ᵥ (fun u => ψ (patchBits f w u))) (sliceBits f w) := by
  induction l generalizing ψ with
  | nil =>
    simp only [remapPlacedList, List.map_nil, circuitOperator, Matrix.one_mulVec]
    rw [patchBits_sliceBits f hf w]
  | cons p tl ih =>
    have h1 : circuitOperator (remapPlacedList f hf (p :: tl)) =
        circuitOperator (remapPlacedList f hf tl) * (remapPlaced f hf p).operator := by
      simp [remapPlacedList, circuitOperator]
    have h2 : circuitOperator (p :: tl) = circuitOperator tl * p.operator := by
      simp [circuitOperator]
    rw [h1, h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih]
    congr 1
    funext u
    rw [remapPlaced_operator_mulVec f hf p ψ (patchBits f w u),
        sliceBits_patchBits f hf w u]
    congr 1
    funext v
    rw [patchBits_patchBits f hf w u v]

/-! ## 2. Block-Slice Decomposition `BitVec (ν * r) ≃ (Fin ν → BitVec r)` & Tensor Operator Laws -/

/-- Extract the `c`-th `r`-bit block from `z : BitVec (ν * r)`. -/
@[expose] def blockSlice (r ν : ℕ) (z : BitVec (ν * r)) (c : Fin ν) : BitVec r :=
  BitVec.ofFnLE fun j : Fin r => z.getLsbD (c.val * r + j.val)

/-- Pack `ν` blocks `Fin ν → BitVec r` into `BitVec (ν * r)`. -/
@[expose] def packBlocks (r ν : ℕ) (bs : Fin ν → BitVec r) : BitVec (ν * r) :=
  BitVec.ofFnLE fun k : Fin (ν * r) =>
    if hr : 0 < r then
      (bs ⟨k.val / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm ν r))⟩).getLsbD (k.val % r)
    else false

lemma sliceBits_copyTargetWire (m r ν : ℕ) (c : Fin ν) (x : BitVec m) (z : BitVec (ν * r)) :
    sliceBits (copyTargetWire m r ν c) (glue x z) = blockSlice r ν z c := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  let jf : Fin r := ⟨j, hj⟩
  change (sliceBits (copyTargetWire m r ν c) (glue x z)).getLsbD jf.val = (blockSlice r ν z c).getLsbD jf.val
  rw [getLsbD_sliceBits]
  unfold blockSlice copyTargetWire
  rw [getLsbD_ofFnLE_eq, dite_eq_left hj]
  dsimp only [Fin.val_mk]
  have hlt : c.val * r + j < ν * r := by
    have h1 : (c.val + 1) * r ≤ ν * r := Nat.mul_le_mul_right r c.isLt
    nlinarith
  have heq : m + c.val * r + j = m + (c.val * r + j) := by omega
  rw [heq, getLsbD_glue_high x z (c.val * r + j) hlt]

lemma lowBits_patchBits_copyTargetWire (m r ν : ℕ) (c : Fin ν)
    (w : BitVec (m + ν * r)) (u : BitVec r) :
    lowBits m (ν * r) (patchBits (copyTargetWire m r ν c) w u) = lowBits m (ν * r) w := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [getLsbD_lowBits _ j hj, getLsbD_lowBits _ j hj]
  let jf : Fin (m + ν * r) := ⟨j, by omega⟩
  have hnot : ∀ i : Fin r, copyTargetWire m r ν c i ≠ jf := by
    intro i hi; have hv := congrArg Fin.val hi; dsimp [copyTargetWire, jf] at hv; omega
  exact getLsbD_patchBits_not_mem (copyTargetWire m r ν c) w u jf hnot

lemma blockSlice_patchBits_copyTargetWire (m r ν : ℕ) (c c' : Fin ν)
    (w : BitVec (m + ν * r)) (u : BitVec r) :
    blockSlice r ν (highBits m (ν * r) (patchBits (copyTargetWire m r ν c) w u)) c' =
      if c' = c then u else blockSlice r ν (highBits m (ν * r) w) c' := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  unfold blockSlice
  rw [getLsbD_ofFnLE_eq, dif_pos hj]
  have hlt : c'.val * r + j < ν * r := by
    have h1 : (c'.val + 1) * r ≤ ν * r := Nat.mul_le_mul_right r c'.isLt
    nlinarith
  rw [getLsbD_highBits _ (c'.val * r + j) hlt]
  by_cases heq : c' = c
  · subst heq
    rw [ite_eq_left rfl]
    have hw : m + (c'.val * r + j) = (copyTargetWire m r ν c' ⟨j, hj⟩).val := by
      dsimp [copyTargetWire]; omega
    rw [hw, getLsbD_patchBits_mem (copyTargetWire m r ν c') (copyTargetWire_injective m r ν c')]
  · rw [ite_eq_right heq, getLsbD_ofFnLE_eq, dif_pos hj, getLsbD_highBits _ (c'.val * r + j) hlt]
    let kf : Fin (m + ν * r) := ⟨m + (c'.val * r + j), by omega⟩
    have hnot : ∀ i : Fin r, copyTargetWire m r ν c i ≠ kf := by
      intro i hi
      have hv := congrArg Fin.val hi
      dsimp [copyTargetWire, kf] at hv
      have hdiv : c.val * r + i.val = c'.val * r + j := by omega
      have hr : 0 < r := by omega
      have hc1 : (c.val * r + i.val) / r = c.val := by
        rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
      have hc2 : (c'.val * r + j) / r = c'.val := by
        rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt hj, Nat.add_zero]
      rw [hdiv, hc2] at hc1
      exact heq (Fin.ext hc1)
    exact getLsbD_patchBits_not_mem (copyTargetWire m r ν c) w u kf hnot

/-- **Exact `circuitOperator` Semantics of `tensorPrepPlaced`**:
applying `tensorPrepPlaced m r ν prep` to `Ket.zero (m + ν * r)` prepares the exact `ν`-copy
tensor product state `|0^m⟩ ⊗ (circuitOperator prep *ᵥ Ket.zero r)^{⊗ ν}`! -/
theorem circuitOperator_tensorPrepPlaced_zero (m r ν : ℕ)
    (prep : List (Placed r Crypto.Gate)) (w : BitVec (m + ν * r)) :
    (circuitOperator (tensorPrepPlaced m r ν prep) *ᵥ Ket.zero (m + ν * r)) w =
      if lowBits m (ν * r) w = 0#m then
        ∏ c : Fin ν, (circuitOperator prep *ᵥ Ket.zero r) (blockSlice r ν (highBits m (ν * r) w) c)
      else 0 := by
  have hprefix : ∀ (ls : List (Fin ν)), ls.Nodup → ∀ (w : BitVec (m + ν * r)),
      (circuitOperator (ls.flatMap fun c =>
          remapPlacedList (copyTargetWire m r ν c) (copyTargetWire_injective m r ν c) prep) *ᵥ
        Ket.zero (m + ν * r)) w =
      if lowBits m (ν * r) w = 0#m ∧
         ∀ c : Fin ν, c ∉ ls → blockSlice r ν (highBits m (ν * r) w) c = 0#r then
        ∏ c ∈ ls.toFinset, (circuitOperator prep *ᵥ Ket.zero r) (blockSlice r ν (highBits m (ν * r) w) c)
      else 0 := by
    intro ls
    induction ls using List.reverseRecOn with
    | nil =>
      intro _ w
      simp only [List.flatMap_nil, circuitOperator, Matrix.one_mulVec, List.not_mem_nil,
        not_false_eq_true, forall_const, List.toFinset_nil, Finset.prod_empty]
      unfold Ket.zero
      have hiff : w = 0#(m + ν * r) ↔
          lowBits m (ν * r) w = 0#m ∧ ∀ c : Fin ν, blockSlice r ν (highBits m (ν * r) w) c = 0#r := by
        constructor
        · intro hw; subst hw
          refine ⟨by apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [getLsbD_lowBits _ j hj],
            fun c => by
              apply BitVec.eq_of_getLsbD_eq; intro j hj
              unfold blockSlice; rw [getLsbD_ofFnLE_eq, dif_pos hj]
              have hlt : c.val * r + j < ν * r := by
                have h1 : (c.val + 1) * r ≤ ν * r := Nat.mul_le_mul_right r c.isLt
                nlinarith
              simp [getLsbD_highBits _ (c.val * r + j) hlt]⟩
        · rintro ⟨hlo, hhi⟩
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          simp only [BitVec.getLsbD_zero]
          by_cases hkm : k < m
          · have h1 := congrArg (fun b : BitVec m => b.getLsbD k) hlo
            simpa [getLsbD_lowBits _ k hkm] using h1
          · have hlt : k - m < ν * r := by omega
            have hr : 0 < r := by
              by_contra h0; have : r = 0 := by omega
              rw [this, mul_zero] at hlt; omega
            let c : Fin ν := ⟨(k - m) / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (mul_comm ν r))⟩
            let j : ℕ := (k - m) % r
            have hj : j < r := Nat.mod_lt _ hr
            have h1 := congrArg (fun b : BitVec r => b.getLsbD j) (hhi c)
            unfold blockSlice at h1
            have hcrj : c.val * r + j < ν * r := by
              have := Nat.div_add_mod (k - m) r
              dsimp [c, j]; rw [mul_comm] at this; omega
            rw [getLsbD_ofFnLE_eq, dif_pos hj, getLsbD_highBits _ (c.val * r + j) hcrj] at h1
            have hkm_eq : m + (c.val * r + j) = k := by
              have := Nat.div_add_mod (k - m) r
              dsimp [c, j]; rw [mul_comm] at this; omega
            rw [hkm_eq] at h1
            simpa using h1
      by_cases hw : w = 0#(m + ν * r)
      · rw [ite_eq_left (hiff.mp hw)]; simp [Pi.single_apply, hw]
      · rw [ite_eq_right (fun h => hw (hiff.mpr h))]; simp [Pi.single_apply, hw]
    | append_singleton tl a ih =>
      intro hnd w
      have hnd_tl : tl.Nodup := (List.nodup_append.mp hnd).1
      have ha_not : a ∉ tl := fun hmem => (List.nodup_append.mp hnd).2.2 a hmem a (by simp) rfl
      rw [List.flatMap_append, List.flatMap_singleton, circuitOperator_append, ← Matrix.mulVec_mulVec]
      rw [circuitOperator_remapPlacedList_mulVec (copyTargetWire m r ν a) (copyTargetWire_injective m r ν a)]
      have hslice : sliceBits (copyTargetWire m r ν a) w =
          blockSlice r ν (highBits m (ν * r) w) a := by
        rw [← glue_low_high w, sliceBits_copyTargetWire, highBits_glue]
      rw [hslice]
      have hinner : (fun u : BitVec r =>
          (circuitOperator (tl.flatMap fun c =>
            remapPlacedList (copyTargetWire m r ν c) (copyTargetWire_injective m r ν c) prep) *ᵥ
            Ket.zero (m + ν * r)) (patchBits (copyTargetWire m r ν a) w u)) =
          (if lowBits m (ν * r) w = 0#m ∧
              ∀ c : Fin ν, c ∉ tl ++ [a] → blockSlice r ν (highBits m (ν * r) w) c = 0#r then
            (∏ c ∈ tl.toFinset, (circuitOperator prep *ᵥ Ket.zero r) (blockSlice r ν (highBits m (ν * r) w) c))
           else 0) • Ket.zero r := by
        funext u
        rw [ih hnd_tl (patchBits (copyTargetWire m r ν a) w u),
            lowBits_patchBits_copyTargetWire]
        have hcond : (lowBits m (ν * r) w = 0#m ∧
            ∀ c : Fin ν, c ∉ tl → blockSlice r ν (highBits m (ν * r) (patchBits (copyTargetWire m r ν a) w u)) c = 0#r) ↔
            ((lowBits m (ν * r) w = 0#m ∧
              ∀ c : Fin ν, c ∉ tl ++ [a] → blockSlice r ν (highBits m (ν * r) w) c = 0#r) ∧ u = 0#r) := by
          constructor
          · rintro ⟨hlo, hall⟩
            refine ⟨⟨hlo, fun c hc => ?_⟩, ?_⟩
            · have hc_tl : c ∉ tl := fun h => hc (List.mem_append_left _ h)
              have hc_ne : c ≠ a := fun h => hc (by simp [h])
              have h1 := hall c hc_tl
              rwa [blockSlice_patchBits_copyTargetWire, ite_eq_right hc_ne] at h1
            · have h1 := hall a ha_not
              rwa [blockSlice_patchBits_copyTargetWire, ite_eq_left rfl] at h1
          · rintro ⟨⟨hlo, hall⟩, hu⟩
            refine ⟨hlo, fun c hc => ?_⟩
            rw [blockSlice_patchBits_copyTargetWire]
            by_cases hca : c = a
            · rw [ite_eq_left hca]; exact hu
            · rw [ite_eq_right hca]
              exact hall c (by simp [hc, hca])
        by_cases h1 : lowBits m (ν * r) w = 0#m ∧
            ∀ c : Fin ν, c ∉ tl ++ [a] → blockSlice r ν (highBits m (ν * r) w) c = 0#r
        · by_cases hu : u = 0#r
          · rw [ite_eq_left (hcond.mpr ⟨h1, hu⟩), ite_eq_left h1]
            have hu0 : u = 0 := hu
            simp only [Pi.smul_apply, smul_eq_mul, Ket.zero, Pi.single_apply, hu0, ↓reduceIte, mul_one]
            refine Finset.prod_congr rfl fun c hc => ?_
            have hc_ne : c ≠ a := fun heq => ha_not (heq ▸ List.mem_toFinset.mp hc)
            rw [blockSlice_patchBits_copyTargetWire, ite_eq_right hc_ne]
          · rw [ite_eq_right (fun h => hu (hcond.mp h).2), ite_eq_left h1]
            have hkz : Ket.zero r u = 0 := by
              unfold Ket.zero
              exact Pi.single_eq_of_ne (M := fun _ : BitVec r => ℂ) (show u ≠ 0 from hu) 1
            simp only [Pi.smul_apply, smul_eq_mul, hkz, mul_zero]
        · rw [ite_eq_right (fun h => h1 (hcond.mp h).1), ite_eq_right h1]
          simp
      rw [hinner, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      by_cases h1 : lowBits m (ν * r) w = 0#m ∧
          ∀ c : Fin ν, c ∉ tl ++ [a] → blockSlice r ν (highBits m (ν * r) w) c = 0#r
      · rw [ite_eq_left h1, ite_eq_left h1]
        have hts : (tl ++ [a]).toFinset = insert a tl.toFinset := by
          ext c; simp [or_comm]
        rw [hts, Finset.prod_insert (show a ∉ tl.toFinset by simpa using ha_not)]
        ring
      · rw [ite_eq_right h1, ite_eq_right h1, zero_mul]
  have hfin := hprefix (List.finRange ν) (List.nodup_finRange ν) w
  unfold tensorPrepPlaced
  rw [hfin]
  have hfs : (List.finRange ν).toFinset = Finset.univ := by
    ext c; simp
  simp [hfs]

/-- **Exact `circuitOperator` Semantics of `tensorCtrlActionPlaced` at a Fixed Target State `φ`**:
If `action` acts control-diagonally on `BitVec (m + r)` at the FIXED target state `φ : BitVec r → ℂ`,
i.e. `(circuitOperator action *ᵥ (fun v => α (lowBits m r v) * φ (highBits m r v))) u =
  α (lowBits m r u) * (A (lowBits m r u) *ᵥ φ) (highBits m r u)` for EVERY `α : BitVec m → ℂ`,
then `tensorCtrlActionPlaced m r ν action` applies `A x` independently to ALL `ν` target blocks! -/
theorem circuitOperator_tensorCtrlActionPlaced_mulVec_at (m r ν : ℕ)
    (action : List (Placed (m + r) Crypto.Gate))
    (A : BitVec m → Matrix (BitVec r) (BitVec r) ℂ)
    (φ : BitVec r → ℂ)
    (hact : ∀ (α : BitVec m → ℂ) (u : BitVec (m + r)),
      (circuitOperator action *ᵥ (fun v => α (lowBits m r v) * φ (highBits m r v))) u =
        α (lowBits m r u) * (A (lowBits m r u) *ᵥ φ) (highBits m r u))
    (α : BitVec m → ℂ) (w : BitVec (m + ν * r)) :
    (circuitOperator (tensorCtrlActionPlaced m r ν action) *ᵥ
      (fun v => α (lowBits m (ν * r) v) *
        ∏ c : Fin ν, φ (blockSlice r ν (highBits m (ν * r) v) c))) w =
    α (lowBits m (ν * r) w) *
      ∏ c : Fin ν, (A (lowBits m (ν * r) w) *ᵥ φ) (blockSlice r ν (highBits m (ν * r) w) c) := by
  have hslice_ctrl : ∀ (c : Fin ν) (v : BitVec (m + ν * r)),
      sliceBits (copyCtrlWire m r ν c) v =
        glue (lowBits m (ν * r) v) (blockSlice r ν (highBits m (ν * r) v) c) := by
    intro c v
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    let kf : Fin (m + r) := ⟨k, hk⟩
    change (sliceBits (copyCtrlWire m r ν c) v).getLsbD kf.val = _
    rw [getLsbD_sliceBits]
    unfold copyCtrlWire
    by_cases hkm : k < m
    · rw [dite_eq_left hkm]
      dsimp only [Fin.val_mk]
      rw [getLsbD_glue_low _ _ k hkm, getLsbD_lowBits _ k hkm]
    · rw [dite_eq_right hkm]
      dsimp only [Fin.val_mk]
      have hkr : k - m < r := by omega
      have hk_eq : k = m + (k - m) := by omega
      rw [hk_eq, getLsbD_glue_high _ _ (k - m) hkr]
      unfold blockSlice
      rw [getLsbD_ofFnLE_eq, dite_eq_left hkr]
      have hlt : c.val * r + (k - m) < ν * r := by
        have h1 : (c.val + 1) * r ≤ ν * r := Nat.mul_le_mul_right r c.isLt
        nlinarith
      rw [getLsbD_highBits _ (c.val * r + (k - m)) hlt]
      have heq : m + c.val * r + (k - m) = m + (c.val * r + (k - m)) := by omega
      rw [heq]
  have hlow_patch : ∀ (c : Fin ν) (v : BitVec (m + ν * r)) (u : BitVec (m + r)),
      lowBits m (ν * r) (patchBits (copyCtrlWire m r ν c) v u) = lowBits m r u := by
    intro c v u
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [getLsbD_lowBits _ k hk, getLsbD_lowBits _ k hk]
    have hw : (copyCtrlWire m r ν c ⟨k, by omega⟩).val = k := by
      unfold copyCtrlWire; dsimp only [Fin.val_mk]; rw [dite_eq_left hk]
    have hmem := getLsbD_patchBits_mem (copyCtrlWire m r ν c) (copyCtrlWire_injective m r ν c) v u ⟨k, by omega⟩
    rwa [hw] at hmem
  have hblk_patch : ∀ (c c' : Fin ν) (v : BitVec (m + ν * r)) (u : BitVec (m + r)),
      blockSlice r ν (highBits m (ν * r) (patchBits (copyCtrlWire m r ν c) v u)) c' =
        if c' = c then highBits m r u else blockSlice r ν (highBits m (ν * r) v) c' := by
    intro c c' v u
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    unfold blockSlice
    rw [getLsbD_ofFnLE_eq, dif_pos hj]
    have hlt : c'.val * r + j < ν * r := by
      have h1 : (c'.val + 1) * r ≤ ν * r := Nat.mul_le_mul_right r c'.isLt
      nlinarith
    rw [getLsbD_highBits _ (c'.val * r + j) hlt]
    by_cases heq : c' = c
    · subst heq
      rw [ite_eq_left rfl, getLsbD_highBits _ j hj]
      have hw : m + (c'.val * r + j) = (copyCtrlWire m r ν c' ⟨m + j, by omega⟩).val := by
        unfold copyCtrlWire; simp; omega
      rw [hw, getLsbD_patchBits_mem (copyCtrlWire m r ν c') (copyCtrlWire_injective m r ν c')]
    · rw [ite_eq_right heq, getLsbD_ofFnLE_eq, dif_pos hj, getLsbD_highBits _ (c'.val * r + j) hlt]
      let kf : Fin (m + ν * r) := ⟨m + (c'.val * r + j), by omega⟩
      have hnot : ∀ i : Fin (m + r), copyCtrlWire m r ν c i ≠ kf := by
        intro i hi
        have hv := congrArg Fin.val hi
        unfold copyCtrlWire at hv
        by_cases him : i.val < m
        · simp only [him, ↓reduceDIte] at hv; dsimp [kf] at hv; omega
        · simp only [him, ↓reduceDIte] at hv; dsimp [kf] at hv
          have hdiv : c.val * r + (i.val - m) = c'.val * r + j := by omega
          have hr : 0 < r := by omega
          have hc1 : (c.val * r + (i.val - m)) / r = c.val := by
            rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt (by have := i.isLt; omega), Nat.add_zero]
          have hc2 : (c'.val * r + j) / r = c'.val := by
            rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt hj, Nat.add_zero]
          rw [hdiv, hc2] at hc1
          exact heq (Fin.ext hc1)
      exact getLsbD_patchBits_not_mem (copyCtrlWire m r ν c) v u kf hnot
  have hprefix : ∀ (ls : List (Fin ν)), ls.Nodup → ∀ (w : BitVec (m + ν * r)),
      (circuitOperator (ls.flatMap fun c =>
          remapPlacedList (copyCtrlWire m r ν c) (copyCtrlWire_injective m r ν c) action) *ᵥ
        (fun v => α (lowBits m (ν * r) v) *
          ∏ c : Fin ν, φ (blockSlice r ν (highBits m (ν * r) v) c))) w =
      α (lowBits m (ν * r) w) *
        ∏ c : Fin ν, (if c ∈ ls then (A (lowBits m (ν * r) w) *ᵥ φ) (blockSlice r ν (highBits m (ν * r) w) c)
          else φ (blockSlice r ν (highBits m (ν * r) w) c)) := by
    intro ls
    induction ls using List.reverseRecOn with
    | nil =>
      intro _ w
      simp [circuitOperator]
    | append_singleton tl a ih =>
      intro hnd w
      have hnd_tl : tl.Nodup := (List.nodup_append.mp hnd).1
      have ha_not : a ∉ tl := fun hmem => (List.nodup_append.mp hnd).2.2 a hmem a (by simp) rfl
      rw [List.flatMap_append, List.flatMap_singleton, circuitOperator_append, ← Matrix.mulVec_mulVec]
      rw [circuitOperator_remapPlacedList_mulVec (copyCtrlWire m r ν a) (copyCtrlWire_injective m r ν a)]
      let α' : BitVec m → ℂ := fun x =>
        α x * ∏ c ∈ Finset.univ.erase a,
          (if c ∈ tl then (A x *ᵥ φ) (blockSlice r ν (highBits m (ν * r) w) c)
           else φ (blockSlice r ν (highBits m (ν * r) w) c))
      have hfun : (fun u : BitVec (m + r) =>
          (circuitOperator (tl.flatMap fun c =>
            remapPlacedList (copyCtrlWire m r ν c) (copyCtrlWire_injective m r ν c) action) *ᵥ
            (fun v => α (lowBits m (ν * r) v) *
              ∏ c : Fin ν, φ (blockSlice r ν (highBits m (ν * r) v) c)))
            (patchBits (copyCtrlWire m r ν a) w u)) =
          fun u => α' (lowBits m r u) * φ (highBits m r u) := by
        funext u
        rw [ih hnd_tl (patchBits (copyCtrlWire m r ν a) w u), hlow_patch]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        rw [ite_eq_right ha_not, hblk_patch a a, ite_eq_left rfl]
        have hrest : ∏ c ∈ Finset.univ.erase a,
            (if c ∈ tl then (A (lowBits m r u) *ᵥ φ) (blockSlice r ν (highBits m (ν * r) (patchBits (copyCtrlWire m r ν a) w u)) c)
             else φ (blockSlice r ν (highBits m (ν * r) (patchBits (copyCtrlWire m r ν a) w u)) c)) =
            ∏ c ∈ Finset.univ.erase a,
              (if c ∈ tl then (A (lowBits m r u) *ᵥ φ) (blockSlice r ν (highBits m (ν * r) w) c)
               else φ (blockSlice r ν (highBits m (ν * r) w) c)) := by
          refine Finset.prod_congr rfl fun c hc => ?_
          have hne : c ≠ a := (Finset.mem_erase.mp hc).1
          rw [hblk_patch a c, ite_eq_right hne]
        rw [hrest]; dsimp [α']; ring
      rw [hfun, hact α', hslice_ctrl, lowBits_glue, highBits_glue]
      dsimp [α']
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      have ha_in : a ∈ tl ++ [a] := by simp
      rw [ite_eq_left ha_in]
      have hrest2 : ∏ c ∈ Finset.univ.erase a,
          (if c ∈ tl ++ [a] then (A (lowBits m (ν * r) w) *ᵥ φ) (blockSlice r ν (highBits m (ν * r) w) c)
           else φ (blockSlice r ν (highBits m (ν * r) w) c)) =
          ∏ c ∈ Finset.univ.erase a,
            (if c ∈ tl then (A (lowBits m (ν * r) w) *ᵥ φ) (blockSlice r ν (highBits m (ν * r) w) c)
             else φ (blockSlice r ν (highBits m (ν * r) w) c)) := by
        refine Finset.prod_congr rfl fun c hc => ?_
        have hne : c ≠ a := (Finset.mem_erase.mp hc).1
        simp [hne]
      rw [hrest2]; ring
  have hfin := hprefix (List.finRange ν) (List.nodup_finRange ν) w
  unfold tensorCtrlActionPlaced
  rw [hfin]
  simp

/-- **Exact `circuitOperator` Semantics of `tensorCtrlActionPlaced`**:
If `action` acts control-diagonally on `BitVec (m + r)` as
`(circuitOperator action *ᵥ (fun u => α (lowBits m r u) * φ (highBits m r u))) u =
  α (lowBits m r u) * (A (lowBits m r u) *ᵥ φ) (highBits m r u)` for EVERY `α : BitVec m → ℂ`,
then `tensorCtrlActionPlaced m r ν action` applies `A x` independently to ALL `ν` target blocks! -/
theorem circuitOperator_tensorCtrlActionPlaced_mulVec (m r ν : ℕ)
    (action : List (Placed (m + r) Crypto.Gate))
    (A : BitVec m → Matrix (BitVec r) (BitVec r) ℂ)
    (hact : ∀ (α : BitVec m → ℂ) (φ : BitVec r → ℂ) (u : BitVec (m + r)),
      (circuitOperator action *ᵥ (fun v => α (lowBits m r v) * φ (highBits m r v))) u =
        α (lowBits m r u) * (A (lowBits m r u) *ᵥ φ) (highBits m r u))
    (α : BitVec m → ℂ) (φ : BitVec r → ℂ) (w : BitVec (m + ν * r)) :
    (circuitOperator (tensorCtrlActionPlaced m r ν action) *ᵥ
      (fun v => α (lowBits m (ν * r) v) *
        ∏ c : Fin ν, φ (blockSlice r ν (highBits m (ν * r) v) c))) w =
    α (lowBits m (ν * r) w) *
      ∏ c : Fin ν, (A (lowBits m (ν * r) w) *ᵥ φ) (blockSlice r ν (highBits m (ν * r) w) c) :=
  circuitOperator_tensorCtrlActionPlaced_mulVec_at m r ν action A φ (fun α' u => hact α' φ u) α w

end QL.MLKEMn256

end
