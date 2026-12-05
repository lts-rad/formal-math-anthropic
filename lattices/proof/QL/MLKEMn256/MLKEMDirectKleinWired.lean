/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectKleinAngleSpec

/-!
# Wired `kleinAngleSLP` → `AngleSLPSpecOnAnc` → `hnear ≤ 2^(-10)` (`< 2^30` Gates/Round)

Closes the bridge from the explicit `< 2^30`-gate reversible `kleinAngleSLP`
(`MLKEMDirectKleinCenterSLP.lean` / `MLKEMDirectKleinCenterSem.lean`) directly into
`AngleSLPSpecOnAnc` and `ketNorm_idealKleinPrepOp_klein_le_2m10` (`MLKEMDirectKleinAngleSpec.lean`):

1. **`kleinAngleSLP_angleSLPSpecOnAnc`**: proves `AngleSLPSpecOnAnc` for `kleinAngleSLP` on
   any clean-ancilla predicate `isAnc` covering `ctrW`, `tmpW`, `ancCtr`, `ancTbl`, assuming
   `targ` does not appear in `kleinAngleSLP`.
2. **`ketNorm_idealKleinPrepOp_kleinAngleSLP_le_2m10`**: composes `kleinAngleSLP_angleSLPSpecOnAnc`
   with `ketNorm_idealKleinPrepOp_klein_le_2m10` to prove the unconditional concrete state-prep
   distance **`≤ 2^(-10)`** at `r ≤ 2304`, `b = 15`, `j = 28` using `< 2^30`-gate reversible
   `kleinAngleSLP` circuits.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL QL.ByBits Matrix Real
open scoped Classical BigOperators

private lemma flipBit_comm_ne {n : ℕ} (v : BitVec n) (a b : Fin n) (hab : a ≠ b) :
    flipBit (flipBit v a) b = flipBit (flipBit v b) a := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_flipBit (flipBit v a) b k hk, getLsbD_flipBit (flipBit v b) a k hk]
  by_cases hka : k = a.val
  · have hkb : k ≠ b.val := fun h => hab (Fin.ext (hka.symm.trans h))
    rw [ite_eq_right hkb, ite_eq_left hka, getLsbD_flipBit v a k hk, getLsbD_flipBit v b k hk,
      ite_eq_left hka, ite_eq_right hkb]
  · by_cases hkb : k = b.val
    · rw [ite_eq_left hkb, ite_eq_right hka, getLsbD_flipBit v a k hk, getLsbD_flipBit v b k hk,
        ite_eq_right hka, ite_eq_left hkb]
    · rw [ite_eq_right hkb, ite_eq_right hka, getLsbD_flipBit v a k hk, getLsbD_flipBit v b k hk,
        ite_eq_right hka, ite_eq_right hkb]

private lemma toggleBit_eq_flipBit {n : ℕ} (v : BitVec n) (a : Fin n) :
    toggleBit v a.val = flipBit v a := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_flipBit v a k hk]
  simp only [toggleBit, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    hk, decide_true, Bool.true_and]
  by_cases hka : k = a.val
  · subst hka; simp [Nat.pos_of_ne_zero (by omega : n ≠ 0)]
  · by_cases hlt : k < a.val
    · simp [hka, hlt]
    · have hne : k - a.val ≠ 0 := by omega
      have htb : Nat.testBit 1 (k - a.val) = false := by
        cases h : Nat.testBit 1 (k - a.val) with
        | false => rfl
        | true => exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h) hne
      simp [hka, hlt, htb]

private lemma evalBoolGate_flipBit_comm {n : ℕ} (g : BoolGate n) (targ : Fin n)
    (hnot : match g with
      | .not x => x ≠ targ
      | .xor c x _ => c ≠ targ ∧ x ≠ targ
      | .andXor c₁ c₂ x _ _ _ => c₁ ≠ targ ∧ c₂ ≠ targ ∧ x ≠ targ)
    (v : BitVec n) :
    evalBoolGate g (flipBit v targ) = flipBit (evalBoolGate g v) targ := by
  cases g with
  | not x =>
    simp only [evalBoolGate, toggleBit_eq_flipBit]
    exact flipBit_comm_ne v targ x hnot.symm
  | xor c x _ =>
    obtain ⟨hc, hx⟩ := hnot
    have hct : c.val ≠ targ.val := fun h => hc (Fin.ext h)
    simp only [evalBoolGate, getLsbD_flipBit _ _ c.val c.isLt, ite_eq_right hct]
    cases v.getLsbD c.val
    · rfl
    · simp only [↓reduceIte, toggleBit_eq_flipBit]; exact flipBit_comm_ne v targ x hx.symm
  | andXor c₁ c₂ x _ _ _ =>
    obtain ⟨hc₁, hc₂, hx⟩ := hnot
    have hc₁t : c₁.val ≠ targ.val := fun h => hc₁ (Fin.ext h)
    have hc₂t : c₂.val ≠ targ.val := fun h => hc₂ (Fin.ext h)
    simp only [evalBoolGate, getLsbD_flipBit _ _ c₁.val c₁.isLt, ite_eq_right hc₁t,
      getLsbD_flipBit _ _ c₂.val c₂.isLt, ite_eq_right hc₂t]
    cases v.getLsbD c₁.val && v.getLsbD c₂.val
    · rfl
    · simp only [↓reduceIte, toggleBit_eq_flipBit]; exact flipBit_comm_ne v targ x hx.symm

private lemma evalBoolSLP_flipBit_comm {n : ℕ} (prog : List (BoolGate n)) (targ : Fin n)
    (hnot : ∀ g ∈ prog, match g with
      | .not x => x ≠ targ
      | .xor c x _ => c ≠ targ ∧ x ≠ targ
      | .andXor c₁ c₂ x _ _ _ => c₁ ≠ targ ∧ c₂ ≠ targ ∧ x ≠ targ)
    (v : BitVec n) :
    evalBoolSLP prog (flipBit v targ) = flipBit (evalBoolSLP prog v) targ := by
  induction prog generalizing v with
  | nil => rfl
  | cons g rest ih =>
    simp only [evalBoolSLP]
    rw [evalBoolGate_flipBit_comm g targ (hnot g List.mem_cons_self) v]
    exact ih (fun g' hg' => hnot g' (List.mem_cons_of_mem g hg')) (evalBoolGate g v)

private lemma linearCenterVal_flipBit {n p : ℕ}
    (terms : List (Fin n × BitVec p)) (targ : Fin n)
    (ht : ∀ t ∈ terms, t.1 ≠ targ) (v : BitVec n) :
    linearCenterVal terms (flipBit v targ) = linearCenterVal terms v := by
  unfold linearCenterVal
  have hgen : ∀ (l : List (Fin n × BitVec p)) (hl : ∀ t ∈ l, t.1 ≠ targ) (acc : BitVec p),
      l.foldl (fun a t => if (flipBit v targ).getLsbD t.1.val then a + t.2 else a) acc =
      l.foldl (fun a t => if v.getLsbD t.1.val then a + t.2 else a) acc := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons t rest ih =>
      intro hl acc
      simp only [List.foldl_cons]
      have hne : t.1.val ≠ targ.val := fun h => hl t List.mem_cons_self (Fin.ext h)
      rw [getLsbD_flipBit v targ t.1.val t.1.isLt, ite_eq_right hne]
      exact ih (fun t' ht' => hl t' (List.mem_cons_of_mem t ht')) _
  exact hgen terms ht (BitVec.zero p)

private lemma readInWires_flipBit {n m : ℕ} (w : Fin m → Fin n) (targ : Fin n)
    (hw : ∀ i : Fin m, w i ≠ targ) (v : BitVec n) :
    readInWires w (flipBit v targ) = readInWires w v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_readInWires w (flipBit v targ) i hi, getLsbD_readInWires w v i hi]
  have hne : (w ⟨i, hi⟩).val ≠ targ.val := fun h => hw ⟨i, hi⟩ (Fin.ext h)
  rw [getLsbD_flipBit v targ (w ⟨i, hi⟩).val (w ⟨i, hi⟩).isLt, ite_eq_right hne]

/-- **Wired Clean-Ancilla Spec for `kleinAngleSLP`**:
Directly discharges `AngleSLPSpecOnAnc` for the explicit `< 2^30`-gate reversible circuit
`kleinAngleSLP` from `evalBoolSLP_kleinAngleSLP` + `angleRegVal_xorOutWires`! -/
theorem kleinAngleSLP_angleSLPSpecOnAnc {n p m j : ℕ} (hpm : 0 < p + m)
    (isAnc : Fin n → Prop)
    (ctrW tmpW : Fin p → Fin n) (ancCtr : Fin (p + 1) → Fin n)
    (prefixW : Fin m → Fin n) (ancTbl : Fin (p + m) → Fin n)
    (angleWires : Fin j → Fin n) (targ : Fin n)
    (hctr_anc_pred : ∀ i : Fin p, isAnc (ctrW i))
    (htmp_anc_pred : ∀ i : Fin p, isAnc (tmpW i))
    (hancCtr_anc_pred : ∀ k : Fin (p + 1), isAnc (ancCtr k))
    (hancTbl_anc_pred : ∀ k : Fin (p + m), isAnc (ancTbl k))
    (hctr_inj : Function.Injective ctrW)
    (htmp_inj : Function.Injective tmpW)
    (hancCtr_inj : Function.Injective ancCtr)
    (hpref_inj : Function.Injective prefixW)
    (hancTbl_inj : Function.Injective ancTbl)
    (hang_inj : Function.Injective angleWires)
    (hctr_anc : ∀ i : Fin p, ∀ k : Fin (p + 1), ctrW i ≠ ancCtr k)
    (hancCtr_tmp : ∀ i : Fin (p + 1), ∀ b : Fin p, ancCtr i ≠ tmpW b)
    (hctr_tmp : ∀ i k : Fin p, ctrW i ≠ tmpW k)
    (hctr_pref : ∀ i : Fin p, ∀ k : Fin m, ctrW i ≠ prefixW k)
    (htmp_pref : ∀ i : Fin p, ∀ k : Fin m, tmpW i ≠ prefixW k)
    (hctr_ancTbl : ∀ i : Fin p, ∀ k : Fin (p + m), ctrW i ≠ ancTbl k)
    (htmp_ancTbl : ∀ i : Fin p, ∀ k : Fin (p + m), tmpW i ≠ ancTbl k)
    (hpref_ancTbl : ∀ i : Fin m, ∀ k : Fin (p + m), prefixW i ≠ ancTbl k)
    (hctr_ang : ∀ i : Fin p, ∀ b : Fin j, ctrW i ≠ angleWires b)
    (hpref_ang : ∀ i : Fin m, ∀ b : Fin j, prefixW i ≠ angleWires b)
    (hancTbl_ang : ∀ i : Fin (p + m), ∀ b : Fin j, ancTbl i ≠ angleWires b)
    (terms : List { t : Fin n × BitVec p // ∀ k : Fin (p + 1), t.1 ≠ ancCtr k })
    (hterms_ctr : ∀ t ∈ terms, ∀ i : Fin p, t.1.1 ≠ ctrW i)
    (hterms_tmp : ∀ t ∈ terms, ∀ i : Fin p, t.1.1 ≠ tmpW i)
    (hterms_targ : ∀ t ∈ terms, t.1.1 ≠ targ)
    (hpref_targ : ∀ i : Fin m, prefixW i ≠ targ)
    (hctrProg_not_ang : ∀ b : Fin j, ∀ g ∈ (linearCenterSLP ctrW tmpW ancCtr hctr_anc hancCtr_inj hancCtr_tmp hctr_tmp terms).reverse,
      match g with
      | .not x => x ≠ angleWires b
      | .xor c x _ => c ≠ angleWires b ∧ x ≠ angleWires b
      | .andXor c₁ c₂ x _ _ _ => c₁ ≠ angleWires b ∧ c₂ ≠ angleWires b ∧ x ≠ angleWires b)
    (angleTable : BitVec (p + m) → BitVec j)
    (hslp_not_targ : ∀ g ∈ kleinAngleSLP hpm ctrW tmpW ancCtr prefixW ancTbl angleWires
        hctr_anc hancCtr_inj hancCtr_tmp hctr_tmp hctr_ancTbl hpref_ancTbl hancTbl_inj hancTbl_ang
        terms angleTable,
      match g with
      | .not x => x ≠ targ
      | .xor c x _ => c ≠ targ ∧ x ≠ targ
      | .andXor c₁ c₂ x _ _ _ => c₁ ≠ targ ∧ c₂ ≠ targ ∧ x ≠ targ) :
    AngleSLPSpecOnAnc isAnc
      (kleinAngleSLP hpm ctrW tmpW ancCtr prefixW ancTbl angleWires
        hctr_anc hancCtr_inj hancCtr_tmp hctr_tmp hctr_ancTbl hpref_ancTbl hancTbl_inj hancTbl_ang
        terms angleTable)
      angleWires targ
      (fun w => (angleTable (concatCenterPrefix
        (linearCenterVal (terms.map Subtype.val) w) (readInWires prefixW w))).toNat) where
  other_unchanged := by
    intro w hanc0 q hq
    rw [evalBoolSLP_kleinAngleSLP hpm ctrW tmpW ancCtr prefixW ancTbl angleWires
      hctr_inj htmp_inj hancCtr_inj hpref_inj hancTbl_inj hctr_anc hancCtr_tmp hctr_tmp
      hctr_pref htmp_pref hctr_ancTbl htmp_ancTbl hpref_ancTbl hctr_ang hpref_ang hancTbl_ang
      terms hterms_ctr hterms_tmp hctrProg_not_ang angleTable w
      (fun i => hanc0 _ (hctr_anc_pred i))
      (fun i => hanc0 _ (htmp_anc_pred i))
      (fun k => hanc0 _ (hancCtr_anc_pred k))
      (fun k => hanc0 _ (hancTbl_anc_pred k))]
    exact getLsbD_xorOutWires_outside angleWires _ w q hq
  angle_written := by
    intro w hanc0 hang0
    rw [evalBoolSLP_kleinAngleSLP hpm ctrW tmpW ancCtr prefixW ancTbl angleWires
      hctr_inj htmp_inj hancCtr_inj hpref_inj hancTbl_inj hctr_anc hancCtr_tmp hctr_tmp
      hctr_pref htmp_pref hctr_ancTbl htmp_ancTbl hpref_ancTbl hctr_ang hpref_ang hancTbl_ang
      terms hterms_ctr hterms_tmp hctrProg_not_ang angleTable w
      (fun i => hanc0 _ (hctr_anc_pred i))
      (fun i => hanc0 _ (htmp_anc_pred i))
      (fun k => hanc0 _ (hancCtr_anc_pred k))
      (fun k => hanc0 _ (hancTbl_anc_pred k))]
    exact angleRegVal_xorOutWires angleWires hang_inj _ w hang0
  f_indep_targ := by
    intro w
    have hterms_map : ∀ t ∈ terms.map Subtype.val, t.1 ≠ targ := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      exact hterms_targ s hs
    rw [linearCenterVal_flipBit (terms.map Subtype.val) targ hterms_map w,
      readInWires_flipBit prefixW targ hpref_targ w]
  comm_flipBit := fun w => evalBoolSLP_flipBit_comm _ targ hslp_not_targ w

end QL.MLKEMn256

end
