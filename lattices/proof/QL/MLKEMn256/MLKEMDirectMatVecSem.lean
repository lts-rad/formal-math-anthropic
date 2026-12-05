/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectMatVecOracle
import Crypto.Words.BitVec

/-!
# Exact Zero-Garbage Unitary Semantics of `cleanMatVecOracle`

Proves the exact computational-basis unitary action of `cleanMatVecOracle u n k hk`
(`MLKEMDirectMatVecOracle.lean`):

`circuitOperator (cleanMatVecOracle u n k hk) *ᵥ |M, v, z, 0⟩ = |M, v, z ⊕ (M · v), 0⟩`

where `M · v` is exact `u × u` matrix-vector multiplication over `(ℤ/2^kℤ)[X]/(X^n + 1)`
with **zero ancilla garbage** (all `matVecAncWires u n k` ancilla qubits return cleanly to `|0⟩`).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL Matrix
open scoped Classical

/-! ## 1. General Wire-Disjoint Invariance & Bennett Uncomputation for `BoolSLP` -/

/-- A `BoolGate` touches none of the wires satisfying `P`. -/
@[expose] def boolGateDisjoint {q : ℕ} (P : Fin q → Prop) : BoolGate q → Prop
  | .not t => ¬P t
  | .xor c t _ => ¬P c ∧ ¬P t
  | .andXor c₁ c₂ t _ _ _ => ¬P c₁ ∧ ¬P c₂ ∧ ¬P t

private lemma evalBoolGate_disjoint_agree {q : ℕ} {P : Fin q → Prop} (g : BoolGate q)
    (hg : boolGateDisjoint P g) (v₁ v₂ : BitVec q)
    (hagree : ∀ w : Fin q, ¬P w → v₁.getLsbD w.val = v₂.getLsbD w.val) :
    ∀ w : Fin q, ¬P w → (evalBoolGate g v₁).getLsbD w.val = (evalBoolGate g v₂).getLsbD w.val := by
  intro w hw
  cases g with
  | not t =>
    by_cases hwt : w = t
    · subst hwt
      simp only [evalBoolGate]
      rw [getLsbD_toggleBit _ w.val w.val w.isLt w.isLt,
        getLsbD_toggleBit _ w.val w.val w.isLt w.isLt, if_pos rfl, if_pos rfl, hagree w hw]
    · rw [getLsbD_evalBoolGate_ne _ _ _ (Ne.symm hwt), getLsbD_evalBoolGate_ne _ _ _ (Ne.symm hwt),
        hagree w hw]
  | xor c t hct =>
    by_cases hwt : w = t
    · subst hwt
      simp only [evalBoolGate]
      rw [hagree c hg.1]
      split_ifs
      · rw [getLsbD_toggleBit _ w.val w.val w.isLt w.isLt,
          getLsbD_toggleBit _ w.val w.val w.isLt w.isLt, if_pos rfl, if_pos rfl, hagree w hw]
      · exact hagree w hw
    · rw [getLsbD_evalBoolGate_ne _ _ _ (Ne.symm hwt), getLsbD_evalBoolGate_ne _ _ _ (Ne.symm hwt),
        hagree w hw]
  | andXor c₁ c₂ t h12 h1t h2t =>
    by_cases hwt : w = t
    · subst hwt
      simp only [evalBoolGate]
      rw [hagree c₁ hg.1, hagree c₂ hg.2.1]
      split_ifs
      · rw [getLsbD_toggleBit _ w.val w.val w.isLt w.isLt,
          getLsbD_toggleBit _ w.val w.val w.isLt w.isLt, if_pos rfl, if_pos rfl, hagree w hw]
      · exact hagree w hw
    · rw [getLsbD_evalBoolGate_ne _ _ _ (Ne.symm hwt), getLsbD_evalBoolGate_ne _ _ _ (Ne.symm hwt),
        hagree w hw]

private lemma evalBoolGate_disjoint_preserves {q : ℕ} {P : Fin q → Prop} (g : BoolGate q)
    (hg : boolGateDisjoint P g) (v : BitVec q) (w : Fin q) (hw : P w) :
    (evalBoolGate g v).getLsbD w.val = v.getLsbD w.val := by
  cases g with
  | not t => exact getLsbD_evalBoolGate_ne _ _ _ (fun h => hg (h ▸ hw))
  | xor c t _ => exact getLsbD_evalBoolGate_ne _ _ _ (fun h => hg.2 (h ▸ hw))
  | andXor c₁ c₂ t _ _ _ => exact getLsbD_evalBoolGate_ne _ _ _ (fun h => hg.2.2 (h ▸ hw))

/-- If every gate of `prog` is disjoint from `P`, then:
1. `prog` preserves all wires in `P`.
2. `prog`'s output on wires outside `P` depends only on the input wires outside `P`. -/
theorem evalBoolSLP_disjoint {q : ℕ} {P : Fin q → Prop} (prog : List (BoolGate q))
    (hprog : ∀ g ∈ prog, boolGateDisjoint P g) :
    (∀ v (w : Fin q), P w → (evalBoolSLP prog v).getLsbD w.val = v.getLsbD w.val) ∧
    (∀ v₁ v₂, (∀ w : Fin q, ¬P w → v₁.getLsbD w.val = v₂.getLsbD w.val) →
      ∀ w : Fin q, ¬P w → (evalBoolSLP prog v₁).getLsbD w.val = (evalBoolSLP prog v₂).getLsbD w.val) := by
  induction prog with
  | nil => exact ⟨fun _ _ _ => rfl, fun _ _ h => h⟩
  | cons g gs ih =>
    have hg : boolGateDisjoint P g := hprog g (by simp)
    have hgs : ∀ g' ∈ gs, boolGateDisjoint P g' := fun g' hg' => hprog g' (by simp [hg'])
    obtain ⟨ih1, ih2⟩ := ih hgs
    refine ⟨fun v w hw => ?_, fun v₁ v₂ hagree w hw => ?_⟩
    · simp only [evalBoolSLP]
      rw [ih1 _ w hw, evalBoolGate_disjoint_preserves g hg v w hw]
    · simp only [evalBoolSLP]
      exact ih2 _ _ (evalBoolGate_disjoint_agree g hg v₁ v₂ hagree) w hw

/-- **General Zero-Garbage Bennett Uncomputation**:
if `fwd` is completely disjoint from `P`, and `copy` preserves all wires outside `P`, then
`fwd ++ copy ++ fwd.reverse` restores EVERY wire outside `P` back to its initial value `x`
and leaves EVERY wire inside `P` equal to its value after `fwd ++ copy`! -/
theorem evalBoolSLP_bennett_disjoint {q : ℕ} {P : Fin q → Prop}
    (fwd copy : List (BoolGate q))
    (hfwd : ∀ g ∈ fwd, boolGateDisjoint P g)
    (hcopy : ∀ v (w : Fin q), ¬P w → (evalBoolSLP copy v).getLsbD w.val = v.getLsbD w.val)
    (x : BitVec q) :
    (∀ w : Fin q, ¬P w → (evalBoolSLP (fwd ++ copy ++ fwd.reverse) x).getLsbD w.val = x.getLsbD w.val) ∧
    (∀ w : Fin q, P w → (evalBoolSLP (fwd ++ copy ++ fwd.reverse) x).getLsbD w.val =
      (evalBoolSLP copy (evalBoolSLP fwd x)).getLsbD w.val) := by
  have hrev : ∀ g ∈ fwd.reverse, boolGateDisjoint P g := fun g hg =>
    hfwd g (List.mem_reverse.1 hg)
  obtain ⟨hrev_pres, hrev_agree⟩ := evalBoolSLP_disjoint fwd.reverse hrev
  rw [evalBoolSLP_append, evalBoolSLP_append]
  refine ⟨fun w hw => ?_, fun w hw => hrev_pres _ w hw⟩
  have h1 := hrev_agree (evalBoolSLP copy (evalBoolSLP fwd x)) (evalBoolSLP fwd x)
    (hcopy (evalBoolSLP fwd x)) w hw
  rw [h1, evalBoolSLP_reverse_self]

/-! ## 2. Exact `polyAddMod2pKSLP` Semantics -/

private lemma getLsbD_ofFnLE_m {N : ℕ} (f : Fin N → Bool) (j : ℕ) :
    (BitVec.ofFnLE f).getLsbD j = if h : j < N then f ⟨j, h⟩ else false :=
  Crypto.getLsbD_toBV f j

/-- Coefficient-wise sum mod `2^k` of two packed degree-`n` `k`-bit polynomials. -/
@[expose] def polyAddBitVec (n k : ℕ) (a b : BitVec (n * k)) : BitVec (n * k) :=
  BitVec.ofFnLE fun idx : Fin (n * k) =>
    if _hk : 0 < k then
      let r : Fin n := ⟨idx.val / k, Nat.div_lt_of_lt_mul (mul_comm n k ▸ idx.isLt)⟩
      (coeffSlice n k r a + coeffSlice n k r b).getLsbD (idx.val % k)
    else false

private lemma readReg_eq_toNat_of_slice {N k : ℕ} (wire : Fin k → Fin N) (v : BitVec N)
    (bv : BitVec k) (hbits : ∀ j : Fin k, v.getLsbD (wire j).val = bv.getLsbD j.val) :
    readReg wire v = bv.toNat := by
  unfold readReg
  have h1 : (∑ j : Fin k, if v.getLsbD (wire j).val then 2 ^ j.val else 0) =
      ∑ j : Fin k, if bv.getLsbD j.val then 2 ^ j.val else 0 :=
    Finset.sum_congr rfl fun j _ => by rw [hbits j]
  rw [h1]
  have h2 : ∀ (m : ℕ) (x : BitVec m),
      (∑ j : Fin m, if x.getLsbD j.val then 2 ^ j.val else 0) = x.toNat := by
    intro m x
    induction m with
    | zero => simp [BitVec.toNat_of_zero_length]
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      let lo : BitVec m := BitVec.ofFnLE fun j : Fin m => x.getLsbD j.val
      have hlo : (∑ j : Fin m, if x.getLsbD j.castSucc.val then 2 ^ j.castSucc.val else 0) = lo.toNat := by
        rw [← ih lo]
        apply Finset.sum_congr rfl; intro j _
        dsimp only [lo, Fin.val_castSucc]
        rw [getLsbD_ofFnLE_m, dite_eq_left j.isLt]
      rw [hlo]
      have hlo_eq : lo = x.setWidth m := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        dsimp only [lo]
        rw [getLsbD_ofFnLE_m, dite_eq_left hj, BitVec.getLsbD_setWidth]
        simp [hj]
      rw [hlo_eq, BitVec.toNat_setWidth]
      have hmsb : x.getLsbD m = decide (x.toNat / 2 ^ m % 2 = 1) := by
        rw [BitVec.getLsbD_eq_getElem (Nat.lt_succ_self m), BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_eq_decide_div_mod_eq]
      have hlt : x.toNat < 2 ^ (m + 1) := x.isLt
      have hdiv : x.toNat / 2 ^ m < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ'] using hlt
      have hmod := Nat.div_add_mod x.toNat (2 ^ m)
      have hbit : x.toNat / 2 ^ m = if x.getLsbD m then 1 else 0 := by
        rw [hmsb]
        cases h0 : x.toNat / 2 ^ m with
        | zero => simp
        | succ d =>
          have hd : d = 0 := by omega
          subst hd; simp
      dsimp only [Fin.val_last]
      rw [hbit] at hmod
      split_ifs at hmod ⊢ <;> omega
  exact h2 k bv

/-- Exact semantics of `polyAddMod2pKSLP n k`: on input with `a` in `[0..n*k)`, `b` in
`[n*k..2*n*k)`, and zeros in `[2*n*k..)`, writes `polyAddBitVec n k a b` into `[2*n*k..3*n*k)`. -/
theorem evalBoolSLP_polyAddMod2pKSLP (n k : ℕ) (hk : 1 ≤ k)
    (v : BitVec (polyAddTotalWires n k)) (a b : BitVec (n * k))
    (hA : ∀ idx : Fin (n * k), v.getLsbD idx.val = a.getLsbD idx.val)
    (hB : ∀ idx : Fin (n * k), v.getLsbD (n * k + idx.val) = b.getLsbD idx.val)
    (hZ : ∀ w : Fin (polyAddTotalWires n k), 2 * n * k ≤ w.val → v.getLsbD w.val = false) :
    let v' := evalBoolSLP (polyAddMod2pKSLP n k) v
    (∀ w : Fin (polyAddTotalWires n k), w.val < 2 * n * k → v'.getLsbD w.val = v.getLsbD w.val) ∧
    (∀ idx : Fin (n * k), v'.getLsbD (2 * n * k + idx.val) = (polyAddBitVec n k a b).getLsbD idx.val) := by
  have h2n : 2 * n * k = n * k + n * k := by ring
  have h3n : 3 * n * k = 2 * n * k + n * k := by ring
  have hpref : ∀ t (ht : t ≤ n),
      let vt := evalBoolSLP (polyAddMod2pKPrefixSLP n k t ht) v
      (∀ w : Fin (polyAddTotalWires n k), w.val < 2 * n * k → vt.getLsbD w.val = v.getLsbD w.val) ∧
      (∀ r : Fin n, r.val < t → ∀ j : Fin k,
        vt.getLsbD (2 * n * k + r.val * k + j.val) = (coeffSlice n k r a + coeffSlice n k r b).getLsbD j.val) ∧
      (∀ r : Fin n, t ≤ r.val → ∀ j : Fin k,
        vt.getLsbD (2 * n * k + r.val * k + j.val) = false) ∧
      (∀ r : Fin n, t ≤ r.val → ∀ j : Fin (k + 1),
        vt.getLsbD (3 * n * k + r.val * (k + 1) + j.val) = false) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ _ => rfl, fun _ hr => by omega, fun r _ j => ?_, fun r _ j => ?_⟩
      · have hlt : 2 * n * k + r.val * k + j.val < polyAddTotalWires n k := by
          unfold polyAddTotalWires
          have hm : (r.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k r.isLt
          have hm' : r.val * k + k = (r.val + 1) * k := by ring
          omega
        exact hZ ⟨_, hlt⟩ (by dsimp only; omega)
      · have hlt : 3 * n * k + r.val * (k + 1) + j.val < polyAddTotalWires n k := by
          unfold polyAddTotalWires
          have hm : (r.val + 1) * (k + 1) ≤ n * (k + 1) := Nat.mul_le_mul_right (k + 1) r.isLt
          have hm' : r.val * (k + 1) + (k + 1) = (r.val + 1) * (k + 1) := by ring
          omega
        exact hZ ⟨_, hlt⟩ (by dsimp only; omega)
    | succ s ih =>
      intro hs
      obtain ⟨ih_in, ih_done, ih_zC, ih_zCar⟩ := ih (by omega)
      let r0 : Fin n := ⟨s, hs⟩
      let vs := evalBoolSLP (polyAddMod2pKPrefixSLP n k s (by omega)) v
      have hstep : evalBoolSLP (polyAddMod2pKPrefixSLP n k (s + 1) hs) v =
          evalBoolSLP (mapBoolSLP (polyAddEmbed n k r0) (polyAddEmbed_injective n k r0) (rippleAdderSLP k)) vs := by
        simp only [polyAddMod2pKPrefixSLP, evalBoolSLP_append]; rfl
      let hmap := evalBoolSLP_mapBoolSLP (polyAddEmbed n k r0) (polyAddEmbed_injective n k r0)
        (rippleAdderSLP k) vs
      have hpull_z : ∀ w : Fin (4 * k + 1), 2 * k ≤ w.val → (pullBits (polyAddEmbed n k r0) vs).getLsbD w.val = false := by
        intro w hw
        rw [getLsbD_pullBits]
        unfold polyAddEmbed
        have hn1 : ¬w.val < k := by omega
        have hn2 : ¬w.val < 2 * k := by omega
        simp only [hn1, hn2, ↓reduceDIte]
        by_cases h3 : w.val < 3 * k
        · simp only [h3, ↓reduceDIte]
          exact ih_zC r0 le_rfl ⟨w.val - 2 * k, by omega⟩
        · simp only [h3, ↓reduceDIte]
          exact ih_zCar r0 le_rfl ⟨w.val - 3 * k, by omega⟩
      obtain ⟨hadd_in, hadd_mod⟩ := evalBoolSLP_rippleAdderSLP_mod k (pullBits (polyAddEmbed n k r0) vs) hpull_z
      -- `readReg adderWireA` = `(coeffSlice n k r0 a).toNat`, `readReg adderWireB` = `(coeffSlice n k r0 b).toNat`
      have hA_val : readReg (adderWireA k) (pullBits (polyAddEmbed n k r0) vs) = (coeffSlice n k r0 a).toNat := by
        apply readReg_eq_toNat_of_slice
        intro j
        rw [getLsbD_pullBits]
        unfold polyAddEmbed adderWireA
        simp only [j.isLt, ↓reduceDIte]
        have hlt : r0.val * k + j.val < n * k := by
          have hm : (r0.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k r0.isLt
          have hm' : r0.val * k + k = (r0.val + 1) * k := by ring
          omega
        have hlt2 : r0.val * k + j.val < polyAddTotalWires n k := by unfold polyAddTotalWires; omega
        have hp := ih_in ⟨r0.val * k + j.val, hlt2⟩ (by dsimp only; omega)
        dsimp only at hp
        rw [hp, hA ⟨r0.val * k + j.val, hlt⟩]
        unfold coeffSlice
        rw [getLsbD_ofFnLE_m, dite_eq_left j.isLt]
      have hB_val : readReg (adderWireB k) (pullBits (polyAddEmbed n k r0) vs) = (coeffSlice n k r0 b).toNat := by
        apply readReg_eq_toNat_of_slice
        intro j
        rw [getLsbD_pullBits]
        unfold polyAddEmbed adderWireB
        have hn1 : ¬(k + j.val < k) := by omega
        have h2 : k + j.val < 2 * k := by omega
        simp only [hn1, h2, ↓reduceDIte]
        have hsub : k + j.val - k = j.val := by omega
        rw [hsub]
        have hlt : r0.val * k + j.val < n * k := by
          have hm : (r0.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k r0.isLt
          have hm' : r0.val * k + k = (r0.val + 1) * k := by ring
          omega
        have hlt2 : n * k + r0.val * k + j.val < polyAddTotalWires n k := by unfold polyAddTotalWires; omega
        have hp := ih_in ⟨n * k + r0.val * k + j.val, hlt2⟩ (by dsimp only; omega)
        dsimp only at hp
        have heq : n * k + r0.val * k + j.val = n * k + (r0.val * k + j.val) := by omega
        rw [hp, heq, hB ⟨r0.val * k + j.val, hlt⟩]
        unfold coeffSlice
        rw [getLsbD_ofFnLE_m, dite_eq_left j.isLt]
      have hsum_bv : ∀ j : Fin k,
          (evalBoolSLP (rippleAdderSLP k) (pullBits (polyAddEmbed n k r0) vs)).getLsbD (adderWireS k j).val =
          (coeffSlice n k r0 a + coeffSlice n k r0 b).getLsbD j.val := by
        intro j
        let sout : BitVec k := BitVec.ofFnLE fun i : Fin k =>
          (evalBoolSLP (rippleAdderSLP k) (pullBits (polyAddEmbed n k r0) vs)).getLsbD (adderWireS k i).val
        have hsout_toNat : sout.toNat = (coeffSlice n k r0 a + coeffSlice n k r0 b).toNat := by
          have hr1 := readReg_eq_toNat_of_slice (adderWireS k)
            (evalBoolSLP (rippleAdderSLP k) (pullBits (polyAddEmbed n k r0) vs)) sout
            (fun i => by dsimp only [sout]; rw [getLsbD_ofFnLE_m, dite_eq_left i.isLt])
          rw [← hr1, hadd_mod, hA_val, hB_val, BitVec.toNat_add]
        have hsout_eq : sout = coeffSlice n k r0 a + coeffSlice n k r0 b := BitVec.eq_of_toNat_eq hsout_toNat
        have hbit := congrArg (fun x : BitVec k => x.getLsbD j.val) hsout_eq
        dsimp only [sout] at hbit
        rwa [getLsbD_ofFnLE_m, dite_eq_left j.isLt] at hbit
      dsimp only
      rw [hstep]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro w hw
        by_cases himg : ∃ u : Fin (4 * k + 1), polyAddEmbed n k r0 u = w
        · rcases himg with ⟨u, rfl⟩
          have hbit := congrArg (fun bv : BitVec (4 * k + 1) => bv.getLsbD u.val) hmap.2
          rw [getLsbD_pullBits] at hbit
          rw [hbit]
          have hu : u.val < 2 * k := by
            by_contra hge
            unfold polyAddEmbed at hw
            have hn1 : ¬u.val < k := by omega
            have hn2 : ¬u.val < 2 * k := by omega
            simp only [hn1, hn2, ↓reduceDIte] at hw
            split_ifs at hw <;> (dsimp only at hw; omega)
          rw [hadd_in u hu, getLsbD_pullBits, ih_in _ hw]
        · rw [hmap.1 w (fun u hu => himg ⟨u, hu⟩), ih_in w hw]
      · intro r hr j
        by_cases hrs : r.val = s
        · have hr_eq : r = r0 := Fin.ext hrs
          subst hr_eq
          let u : Fin (4 * k + 1) := adderWireS k j
          have hu : (polyAddEmbed n k r0 u).val = 2 * n * k + r0.val * k + j.val := by
            unfold polyAddEmbed u adderWireS
            have hn1 : ¬(2 * k + j.val < k) := by omega
            have hn2 : ¬(2 * k + j.val < 2 * k) := by omega
            have h3 : 2 * k + j.val < 3 * k := by omega
            simp only [hn1, hn2, h3, ↓reduceDIte]; omega
          have hbit := congrArg (fun bv : BitVec (4 * k + 1) => bv.getLsbD u.val) hmap.2
          rw [getLsbD_pullBits, hu] at hbit
          rw [hbit]
          exact hsum_bv j
        · have hlt : 2 * n * k + r.val * k + j.val < polyAddTotalWires n k := by
            unfold polyAddTotalWires
            have hm : (r.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k r.isLt
            have hm' : r.val * k + k = (r.val + 1) * k := by ring
            omega
          have hnot : ∀ u : Fin (4 * k + 1), polyAddEmbed n k r0 u ≠ ⟨2 * n * k + r.val * k + j.val, hlt⟩ := by
            intro u heq
            have hv := congrArg Fin.val heq
            unfold polyAddEmbed r0 at hv
            have hm1 : (r.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k r.isLt
            have hm1' : r.val * k + k = (r.val + 1) * k := by ring
            have hm2 : (s + 1) * k ≤ n * k := Nat.mul_le_mul_right k hs
            have hm2' : s * k + k = (s + 1) * k := by ring
            split_ifs at hv
            · dsimp only at hv; omega
            · dsimp only at hv; omega
            · dsimp only at hv
              have heq_mul : s * k + (u.val - 2 * k) = r.val * k + j.val := by omega
              have hdiv1 := congrArg (· / k) heq_mul
              rw [Nat.add_comm (s * k), Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
                Nat.zero_add, Nat.add_comm (r.val * k), Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt j.isLt, Nat.zero_add] at hdiv1
              exact hrs hdiv1.symm
            · dsimp only at hv; omega
          have hpres := hmap.1 ⟨_, hlt⟩ hnot
          dsimp only at hpres
          rw [hpres]
          exact ih_done r (by omega) j
      · intro r hr j
        have hlt : 2 * n * k + r.val * k + j.val < polyAddTotalWires n k := by
          unfold polyAddTotalWires
          have hm : (r.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k r.isLt
          have hm' : r.val * k + k = (r.val + 1) * k := by ring
          omega
        have hnot : ∀ u : Fin (4 * k + 1), polyAddEmbed n k r0 u ≠ ⟨2 * n * k + r.val * k + j.val, hlt⟩ := by
          intro u heq
          have hv := congrArg Fin.val heq
          unfold polyAddEmbed r0 at hv
          have hm1 : (r.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k r.isLt
          have hm1' : r.val * k + k = (r.val + 1) * k := by ring
          have hm2 : (s + 1) * k ≤ n * k := Nat.mul_le_mul_right k hs
          have hm2' : s * k + k = (s + 1) * k := by ring
          split_ifs at hv
          · dsimp only at hv; omega
          · dsimp only at hv; omega
          · dsimp only at hv
            have heq_mul : s * k + (u.val - 2 * k) = r.val * k + j.val := by omega
            have hdiv1 := congrArg (· / k) heq_mul
            rw [Nat.add_comm (s * k), Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
              Nat.zero_add, Nat.add_comm (r.val * k), Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt j.isLt, Nat.zero_add] at hdiv1
            omega
          · dsimp only at hv; omega
        have hpres := hmap.1 ⟨_, hlt⟩ hnot
        dsimp only at hpres
        rw [hpres]
        exact ih_zC r (by omega) j
      · intro r hr j
        have hlt : 3 * n * k + r.val * (k + 1) + j.val < polyAddTotalWires n k := by
          unfold polyAddTotalWires
          have hm : (r.val + 1) * (k + 1) ≤ n * (k + 1) := Nat.mul_le_mul_right (k + 1) r.isLt
          have hm' : r.val * (k + 1) + (k + 1) = (r.val + 1) * (k + 1) := by ring
          omega
        have hnot : ∀ u : Fin (4 * k + 1), polyAddEmbed n k r0 u ≠ ⟨3 * n * k + r.val * (k + 1) + j.val, hlt⟩ := by
          intro u heq
          have hv := congrArg Fin.val heq
          unfold polyAddEmbed r0 at hv
          have hm1 : (r.val + 1) * (k + 1) ≤ n * (k + 1) := Nat.mul_le_mul_right (k + 1) r.isLt
          have hm1' : r.val * (k + 1) + (k + 1) = (r.val + 1) * (k + 1) := by ring
          have hm2 : (s + 1) * k ≤ n * k := Nat.mul_le_mul_right k hs
          have hm2' : s * k + k = (s + 1) * k := by ring
          split_ifs at hv
          · dsimp only at hv; omega
          · dsimp only at hv; omega
          · dsimp only at hv; omega
          · dsimp only at hv
            have heq_mul : s * (k + 1) + (u.val - 3 * k) = r.val * (k + 1) + j.val := by omega
            have hdiv1 := congrArg (· / (k + 1)) heq_mul
            rw [Nat.add_comm (s * (k + 1)), Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt (by omega), Nat.zero_add,
              Nat.add_comm (r.val * (k + 1)), Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt j.isLt, Nat.zero_add] at hdiv1
            omega
        have hpres := hmap.1 ⟨_, hlt⟩ hnot
        dsimp only at hpres
        rw [hpres]
        exact ih_zCar r (by omega) j
  obtain ⟨h1, h2, -, -⟩ := hpref n le_rfl
  refine ⟨h1, fun idx => ?_⟩
  let r : Fin n := ⟨idx.val / k, Nat.div_lt_of_lt_mul (mul_comm n k ▸ idx.isLt)⟩
  let j : Fin k := ⟨idx.val % k, Nat.mod_lt _ (by omega)⟩
  have hidx : 2 * n * k + idx.val = 2 * n * k + r.val * k + j.val := by
    have hd := Nat.div_add_mod idx.val k
    dsimp [r, j]; rw [Nat.mul_comm] at hd; omega
  unfold polyAddMod2pKSLP
  rw [hidx, h2 r r.isLt j]
  unfold polyAddBitVec
  rw [getLsbD_ofFnLE_m]
  simp only [idx.isLt, ↓reduceDIte]
  have hk0 : 0 < k := by omega
  rw [dite_eq_left hk0]

/-! ## 3. Exact Clean Zero-Garbage Unitary Semantics of `cleanMatVecOracle` -/

/-- Extract polynomial `M[i, j]` (`n * k` bits) from packed `M : BitVec (u * u * n * k)`. -/
@[expose] def matSlice (u n k : ℕ) (i j : Fin u) (M : BitVec (u * u * n * k)) : BitVec (n * k) :=
  BitVec.ofFnLE fun idx : Fin (n * k) => M.getLsbD (matVecMBase u n k i j + idx.val)

/-- Extract polynomial `v[j]` (`n * k` bits) from packed `v : BitVec (u * n * k)`. -/
@[expose] def vecSlice (u n k : ℕ) (j : Fin u) (v : BitVec (u * n * k)) : BitVec (n * k) :=
  BitVec.ofFnLE fun idx : Fin (n * k) => v.getLsbD (j.val * (n * k) + idx.val)

/-- Partial sum `∑_{j < t} M[i, j] * v[j] mod (X^n + 1, 2^k)` as a `BitVec (n * k)`. -/
@[expose] def matVecRowPrefixBitVec (u n k : ℕ) (M : BitVec (u * u * n * k))
    (v : BitVec (u * n * k)) (i : Fin u) : ∀ t : ℕ, t ≤ u → BitVec (n * k)
  | 0, _ => 0#(n * k)
  | t + 1, ht =>
    polyAddBitVec n k (matVecRowPrefixBitVec u n k M v i t (by omega))
      (negacyclicPolyMulBitVec n k (matSlice u n k i ⟨t, ht⟩ M) (vecSlice u n k ⟨t, ht⟩ v))

/-- Full `u × u` negacyclic matrix-vector product `M · v mod (X^n + 1, 2^k)` as a packed
`BitVec (u * n * k)` whose `i`-th slice is `matVecRowPrefixBitVec u n k M v i u le_rfl`. -/
@[expose] def matVecBitVec (u n k : ℕ) (M : BitVec (u * u * n * k))
    (v : BitVec (u * n * k)) : BitVec (u * n * k) :=
  BitVec.ofFnLE fun idx : Fin (u * n * k) =>
    if _h : 0 < n * k then
      let i : Fin u := ⟨idx.val / (n * k), Nat.div_lt_of_lt_mul (by
        have hmul : u * n * k = (n * k) * u := by ring
        rw [← hmul]; exact idx.isLt)⟩
      (matVecRowPrefixBitVec u n k M v i u le_rfl).getLsbD (idx.val % (n * k))
    else false

/-- Prefix mask of `matVecBitVec` for rows `< r`. -/
private def matVecPrefixBitVec (u n k : ℕ) (M : BitVec (u * u * n * k))
    (v : BitVec (u * n * k)) (r : ℕ) : BitVec (u * n * k) :=
  BitVec.ofFnLE fun idx : Fin (u * n * k) =>
    if _h : 0 < n * k ∧ idx.val < r * (n * k) then
      let i : Fin u := ⟨idx.val / (n * k), Nat.div_lt_of_lt_mul (by
        have hmul : u * n * k = (n * k) * u := by ring
        rw [← hmul]; exact idx.isLt)⟩
      (matVecRowPrefixBitVec u n k M v i u le_rfl).getLsbD (idx.val % (n * k))
    else false

private lemma matVecM_lt (u n k : ℕ) (i j : Fin u) :
    (i.val * u + j.val + 1) * (n * k) ≤ u * u * n * k := by
  have h1 : i.val * u + j.val + 1 ≤ u * u := by
    have hi : i.val + 1 ≤ u := i.isLt
    have hj : j.val + 1 ≤ u := j.isLt
    nlinarith
  calc (i.val * u + j.val + 1) * (n * k) ≤ (u * u) * (n * k) := Nat.mul_le_mul_right _ h1
    _ = u * u * n * k := by ring

/-- Extract `evalBoolSLP` action of `cleanNegacyclicPolyMulSLP` from `circuitOperator_cleanNegacyclicPolyMulOracle`. -/
private lemma evalBoolSLP_cleanNegacyclicPolyMulSLP (n k : ℕ) (hk : 1 ≤ k)
    (a b z : BitVec (n * k)) :
    evalBoolSLP (cleanNegacyclicPolyMulSLP n k hk)
      (glue a (glue b (glue z 0#(negCleanAncWires n k)))) =
    glue a (glue b (glue (z ^^^ negacyclicPolyMulBitVec n k a b) 0#(negCleanAncWires n k))) := by
  have hket := circuitOperator_cleanNegacyclicPolyMulOracle n k hk a b z
  unfold cleanNegacyclicPolyMulOracle at hket
  rw [circuitOperator_boolSLPToPlaced] at hket
  let x0 : BitVec (polyCleanTotalWires n k) := glue a (glue b (glue z 0#(negCleanAncWires n k)))
  let y0 : BitVec (polyCleanTotalWires n k) :=
    glue a (glue b (glue (z ^^^ negacyclicPolyMulBitVec n k a b) 0#(negCleanAncWires n k)))
  change unitaryOfGates (compileBoolSLP (cleanNegacyclicPolyMulSLP n k hk)) *ᵥ basisKet x0 = basisKet y0 at hket
  have h1 := congrFun hket (evalBoolSLP (cleanNegacyclicPolyMulSLP n k hk) x0)
  simp only [basisKet] at h1
  rw [unitaryOfGates_compileBoolSLP_basis, Pi.single_eq_same] at h1
  by_contra hne
  have hne' : evalBoolSLP (cleanNegacyclicPolyMulSLP n k hk) x0 ≠ y0 := hne
  rw [Pi.single_eq_of_ne hne'] at h1
  exact one_ne_zero h1

/-- Output region `Z` predicate for `matVecTotalWires u n k`: wires `[u*u*n*k + u*n*k .. matVecAncBase u n k)`. -/
private def matVecIsZ (u n k : ℕ) (w : Fin (matVecTotalWires u n k)) : Prop :=
  u * u * n * k + u * n * k ≤ w.val ∧ w.val < matVecAncBase u n k

private lemma matVecPolyEmbed_not_Z (u n k : ℕ) (i j : Fin u) (w : Fin (polyCleanTotalWires n k)) :
    ¬matVecIsZ u n k (matVecPolyEmbed u n k i j w) := by
  unfold matVecIsZ matVecPolyEmbed matVecMBase matVecVBase matVecAncBase
  have hle := matVecM_lt u n k i j
  have hmM : (i.val * u + j.val) * (n * k) + n * k = (i.val * u + j.val + 1) * (n * k) := by ring
  have hmV : (j.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) j.isLt
  have hmV' : j.val * (n * k) + n * k = (j.val + 1) * (n * k) := by ring
  have hu : u * (n * k) = u * n * k := by ring
  have h2n : 2 * n * k = n * k + n * k := by ring
  have h3n : 3 * n * k = 2 * n * k + n * k := by ring
  have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
  split_ifs <;> (dsimp only; omega)

private lemma matVecAddEmbed_not_Z (u n k : ℕ) (j : Fin u) (w : Fin (polyAddTotalWires n k)) :
    ¬matVecIsZ u n k (matVecAddEmbed u n k j w) := by
  unfold matVecIsZ matVecAddEmbed matVecAncBase
  split_ifs <;> (dsimp only; omega)

private lemma boolGateDisjoint_map {q₁ q₂ : ℕ} (f : Fin q₁ → Fin q₂) (hf : Function.Injective f)
    {P : Fin q₂ → Prop} (hP : ∀ w, ¬P (f w)) (g : BoolGate q₁) :
    boolGateDisjoint P (mapBoolGate f hf g) := by
  cases g with
  | not t => exact hP t
  | xor c t _ => exact ⟨hP c, hP t⟩
  | andXor c₁ c₂ t _ _ _ => exact ⟨hP c₁, hP c₂, hP t⟩

private lemma matVecRowForwardPrefixSLP_disjoint_Z (u n k : ℕ) (hk : 1 ≤ k) (i : Fin u) :
    ∀ t (ht : t ≤ u) g, g ∈ matVecRowForwardPrefixSLP u n k hk i t ht →
      boolGateDisjoint (matVecIsZ u n k) g := by
  intro t
  induction t with
  | zero => intro _ g hg; simp [matVecRowForwardPrefixSLP] at hg
  | succ s ih =>
    intro hs g hg
    simp only [matVecRowForwardPrefixSLP, List.mem_append] at hg
    rcases hg with ((hg | hg) | hg) | hg
    · exact ih (by omega) g hg
    · unfold mapBoolSLP at hg; rw [List.mem_map] at hg
      rcases hg with ⟨g₀, -, rfl⟩
      exact boolGateDisjoint_map _ _ (matVecPolyEmbed_not_Z u n k i ⟨s, hs⟩) g₀
    · unfold mapBoolSLP at hg; rw [List.mem_map] at hg
      rcases hg with ⟨g₀, -, rfl⟩
      exact boolGateDisjoint_map _ _ (matVecAddEmbed_not_Z u n k ⟨s, hs⟩) g₀
    · unfold mapBoolSLP at hg; rw [List.mem_map] at hg
      rcases hg with ⟨g₀, -, rfl⟩
      exact boolGateDisjoint_map _ _ (matVecPolyEmbed_not_Z u n k i ⟨s, hs⟩) g₀

private lemma matVecRowCopySLP_preserves_not_Z (u n k : ℕ) (i : Fin u) :
    ∀ (x : BitVec (matVecTotalWires u n k)) (w : Fin (matVecTotalWires u n k)),
      ¬matVecIsZ u n k w → (evalBoolSLP (matVecRowCopySLP u n k i) x).getLsbD w.val = x.getLsbD w.val := by
  have hgen : ∀ (l : List (Fin (n * k))) (x : BitVec (matVecTotalWires u n k))
      (w : Fin (matVecTotalWires u n k)), ¬matVecIsZ u n k w →
      (evalBoolSLP (l.map fun idx =>
        BoolGate.xor
          ⟨matVecAncBase u n k + n * k + u * (n * k) + idx.val, by
            unfold matVecTotalWires matVecAncBase matVecAncWires
            have hu1 : (u + 1) * n * k = u * (n * k) + n * k := by ring
            have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
            omega⟩
          ⟨matVecZBase u n k i + idx.val, by
            unfold matVecTotalWires matVecZBase
            have hm : (i.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) i.isLt
            have hm' : i.val * (n * k) + n * k = (i.val + 1) * (n * k) := by ring
            have hu : u * (n * k) = u * n * k := by ring
            omega⟩
          (by
            intro heq
            have hv := congrArg Fin.val heq; dsimp only at hv
            unfold matVecAncBase matVecZBase at hv
            have hm : (i.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) i.isLt
            have hm' : i.val * (n * k) + n * k = (i.val + 1) * (n * k) := by ring
            have hu : u * (n * k) = u * n * k := by ring
            have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
            omega)) x).getLsbD w.val = x.getLsbD w.val := by
    intro l
    induction l with
    | nil => intro _ _ _; rfl
    | cons idx rest ih =>
      intro x w hw
      simp only [List.map_cons, evalBoolSLP]
      rw [ih _ w hw]
      apply getLsbD_evalBoolGate_ne
      intro heq
      apply hw
      unfold matVecIsZ matVecAncBase
      have hv := congrArg Fin.val heq; dsimp only at hv
      unfold matVecZBase at hv
      have hm : (i.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) i.isLt
      have hm' : i.val * (n * k) + n * k = (i.val + 1) * (n * k) := by ring
      have hu : u * (n * k) = u * n * k := by ring
      have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
      omega
  exact fun x w hw => hgen (List.finRange (n * k)) x w hw

private lemma evalBoolSLP_matVecRowCopySLP_Z (u n k : ℕ) (i : Fin u)
    (x : BitVec (matVecTotalWires u n k)) (w : Fin (matVecTotalWires u n k)) :
    (evalBoolSLP (matVecRowCopySLP u n k i) x).getLsbD w.val =
      if h : matVecZBase u n k i ≤ w.val ∧ w.val < matVecZBase u n k i + n * k then
        x.getLsbD w.val ^^ x.getLsbD (matVecAncBase u n k + n * k + u * (n * k) + (w.val - matVecZBase u n k i))
      else x.getLsbD w.val := by
  have hgen : ∀ (l : List (Fin (n * k))), l.Nodup → ∀ (x : BitVec (matVecTotalWires u n k)),
      (evalBoolSLP (l.map fun idx =>
        BoolGate.xor
          ⟨matVecAncBase u n k + n * k + u * (n * k) + idx.val, by
            unfold matVecTotalWires matVecAncBase matVecAncWires
            have hu1 : (u + 1) * n * k = u * (n * k) + n * k := by ring
            have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
            omega⟩
          ⟨matVecZBase u n k i + idx.val, by
            unfold matVecTotalWires matVecZBase
            have hm : (i.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) i.isLt
            have hm' : i.val * (n * k) + n * k = (i.val + 1) * (n * k) := by ring
            have hu : u * (n * k) = u * n * k := by ring
            omega⟩
          (by
            intro heq
            have hv := congrArg Fin.val heq; dsimp only at hv
            unfold matVecAncBase matVecZBase at hv
            have hm : (i.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) i.isLt
            have hm' : i.val * (n * k) + n * k = (i.val + 1) * (n * k) := by ring
            have hu : u * (n * k) = u * n * k := by ring
            have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
            omega)) x).getLsbD w.val =
      if ∃ idx ∈ l, matVecZBase u n k i + idx.val = w.val then
        x.getLsbD w.val ^^ x.getLsbD (matVecAncBase u n k + n * k + u * (n * k) + (w.val - matVecZBase u n k i))
      else x.getLsbD w.val := by
    intro l
    induction l with
    | nil => intro _ x; simp [evalBoolSLP]
    | cons a rest ih =>
      intro hnd x
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, evalBoolSLP]
      rw [ih hnd.2]
      let ga : BoolGate (matVecTotalWires u n k) := BoolGate.xor
        ⟨matVecAncBase u n k + n * k + u * (n * k) + a.val, by
          unfold matVecTotalWires matVecAncBase matVecAncWires
          have hu1 : (u + 1) * n * k = u * (n * k) + n * k := by ring
          have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
          omega⟩
        ⟨matVecZBase u n k i + a.val, by
          unfold matVecTotalWires matVecZBase
          have hm : (i.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) i.isLt
          have hm' : i.val * (n * k) + n * k = (i.val + 1) * (n * k) := by ring
          have hu : u * (n * k) = u * n * k := by ring
          omega⟩
        (by
          intro heq
          have hv := congrArg Fin.val heq; dsimp only at hv
          unfold matVecAncBase matVecZBase at hv
          have hm : (i.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) i.isLt
          have hm' : i.val * (n * k) + n * k = (i.val + 1) * (n * k) := by ring
          have hu : u * (n * k) = u * n * k := by ring
          have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
          omega)
      have hsrc_pres : ∀ idx : Fin (n * k),
          (evalBoolGate ga x).getLsbD
            (matVecAncBase u n k + n * k + u * (n * k) + idx.val) =
          x.getLsbD (matVecAncBase u n k + n * k + u * (n * k) + idx.val) := by
        intro idx
        have hlt : matVecAncBase u n k + n * k + u * (n * k) + idx.val < matVecTotalWires u n k := by
          unfold matVecTotalWires matVecAncBase matVecAncWires
          have hu1 : (u + 1) * n * k = u * (n * k) + n * k := by ring
          have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
          omega
        exact getLsbD_evalBoolGate_ne ga x ⟨_, hlt⟩ (by
          intro heq; have hv := congrArg Fin.val heq; dsimp only [ga] at hv
          unfold matVecAncBase matVecZBase at hv
          have hm : (i.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) i.isLt
          have hm' : i.val * (n * k) + n * k = (i.val + 1) * (n * k) := by ring
          have hu : u * (n * k) = u * n * k := by ring
          have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
          omega)
      by_cases hwa : matVecZBase u n k i + a.val = w.val
      · have hnot_rest : ¬∃ idx ∈ rest, matVecZBase u n k i + idx.val = w.val := by
          rintro ⟨idx, hmem, hidx⟩
          have heq : idx = a := Fin.ext (by omega)
          exact hnd.1 (heq ▸ hmem)
        have hex : ∃ idx ∈ a :: rest, matVecZBase u n k i + idx.val = w.val := ⟨a, by simp, hwa⟩
        rw [ite_eq_right hnot_rest, ite_eq_left hex]
        have hsub : w.val - matVecZBase u n k i = a.val := by omega
        rw [hsub]
        simp only [evalBoolGate]
        split_ifs with hc
        · have hltw : matVecZBase u n k i + a.val < matVecTotalWires u n k := hwa ▸ w.isLt
          have htb := getLsbD_toggleBit x (matVecZBase u n k i + a.val) w.val hltw w.isLt
          rw [htb, ite_eq_left hwa.symm, hwa, hc]; simp
        · simp [hc]
      · have hpres_w : (evalBoolGate ga x).getLsbD w.val = x.getLsbD w.val :=
          getLsbD_evalBoolGate_ne ga x w (by intro heq; exact hwa (congrArg Fin.val heq))
        have hiff : (∃ idx ∈ a :: rest, matVecZBase u n k i + idx.val = w.val) ↔
            (∃ idx ∈ rest, matVecZBase u n k i + idx.val = w.val) := by
          simp [hwa]
        by_cases hr : ∃ idx ∈ rest, matVecZBase u n k i + idx.val = w.val
        · rw [ite_eq_left hr, ite_eq_left (hiff.2 hr), hpres_w]
          rcases hr with ⟨idx, -, hidx⟩
          have hsub : w.val - matVecZBase u n k i = idx.val := by omega
          rw [hsub, hsrc_pres idx]
        · rw [ite_eq_right hr, ite_eq_right (mt hiff.1 hr), hpres_w]
  have h1 := hgen (List.finRange (n * k)) (List.nodup_finRange (n * k)) x
  unfold matVecRowCopySLP
  rw [h1]
  have hiff : (∃ idx ∈ List.finRange (n * k), matVecZBase u n k i + idx.val = w.val) ↔
      (matVecZBase u n k i ≤ w.val ∧ w.val < matVecZBase u n k i + n * k) := by
    constructor
    · rintro ⟨idx, -, hidx⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨⟨w.val - matVecZBase u n k i, by omega⟩, List.mem_finRange _, by dsimp; omega⟩
  by_cases hc : matVecZBase u n k i ≤ w.val ∧ w.val < matVecZBase u n k i + n * k
  · rw [ite_eq_left (hiff.2 hc), dite_eq_left hc]
  · rw [ite_eq_right (mt hiff.1 hc), dite_eq_right hc]

/-- Exact forward pass of row `i`: leaves `M, v, z, prod, polyAnc` unchanged, writes
`matVecRowPrefixBitVec u n k M v i t ht` into `acc[t]`, and keeps `acc[t' > t]` and `carries[t' ≥ t]` at `0`. -/
private lemma evalBoolSLP_matVecRowForwardPrefixSLP (u n k : ℕ) (hk : 1 ≤ k) (i : Fin u)
    (M : BitVec (u * u * n * k)) (v z : BitVec (u * n * k)) :
    ∀ t (ht : t ≤ u),
      let vt := evalBoolSLP (matVecRowForwardPrefixSLP u n k hk i t ht)
        (glue M (glue v (glue z 0#(matVecAncWires u n k))))
      (∀ w : Fin (matVecTotalWires u n k), w.val < matVecAncBase u n k →
        vt.getLsbD w.val = (glue M (glue v (glue z 0#(matVecAncWires u n k)))).getLsbD w.val) ∧
      (∀ idx : Fin (n * k), vt.getLsbD (matVecAncBase u n k + idx.val) = false) ∧
      (∀ idx : Fin (n * k),
        vt.getLsbD (matVecAncBase u n k + n * k + t * (n * k) + idx.val) =
          (matVecRowPrefixBitVec u n k M v i t ht).getLsbD idx.val) ∧
      (∀ s : ℕ, t < s → s ≤ u → ∀ idx : Fin (n * k),
        vt.getLsbD (matVecAncBase u n k + n * k + s * (n * k) + idx.val) = false) ∧
      (∀ s : Fin u, t ≤ s.val → ∀ idx : Fin (n * (k + 1)),
        vt.getLsbD (matVecAncBase u n k + n * k + (u + 1) * n * k + s.val * (n * (k + 1)) + idx.val) = false) ∧
      (∀ idx : Fin (negCleanAncWires n k),
        vt.getLsbD (matVecAncBase u n k + n * k + (u + 1) * n * k + u * n * (k + 1) + idx.val) = false) := by
  have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
  have hu_nk : u * (n * k) = u * n * k := by ring
  have hu1_nk : (u + 1) * (n * k) = (u + 1) * n * k := by ring
  have hu_nk1 : u * (n * (k + 1)) = u * n * (k + 1) := by ring
  let x0 : BitVec (matVecTotalWires u n k) := glue M (glue v (glue z 0#(matVecAncWires u n k)))
  have hx0_anc : ∀ p, matVecAncBase u n k ≤ p → x0.getLsbD p = false := by
    intro p hp
    unfold x0 matVecAncBase at *
    have h1 : ¬(p < u * u * n * k) := by omega
    have h2 : ¬(p - u * u * n * k < u * n * k) := by omega
    have h3 : ¬(p - u * u * n * k - u * n * k < u * n * k) := by omega
    simp only [matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      h1, h2, h3, ↓reduceIte, BitVec.getLsbD_zero]
  have hx0_M : ∀ (j : Fin u) (idx : Fin (n * k)),
      x0.getLsbD (matVecMBase u n k i j + idx.val) = (matSlice u n k i j M).getLsbD idx.val := by
    intro j idx
    have hle := matVecM_lt u n k i j
    have hm : (i.val * u + j.val) * (n * k) + n * k = (i.val * u + j.val + 1) * (n * k) := by ring
    have h1 : matVecMBase u n k i j + idx.val < u * u * n * k := by unfold matVecMBase; omega
    unfold x0 matSlice
    simp only [matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, ↓reduceIte,
      getLsbD_ofFnLE_m, idx.isLt, ↓reduceDIte]
  have hx0_V : ∀ (j : Fin u) (idx : Fin (n * k)),
      x0.getLsbD (matVecVBase u n k j + idx.val) = (vecSlice u n k j v).getLsbD idx.val := by
    intro j idx
    have hm : (j.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) j.isLt
    have hm' : j.val * (n * k) + n * k = (j.val + 1) * (n * k) := by ring
    have h1 : ¬(matVecVBase u n k j + idx.val < u * u * n * k) := by unfold matVecVBase; omega
    have h2 : matVecVBase u n k j + idx.val - u * u * n * k = j.val * (n * k) + idx.val := by
      unfold matVecVBase; omega
    have h3 : j.val * (n * k) + idx.val < u * n * k := by omega
    unfold x0 vecSlice
    simp only [matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      h1, h2, h3, ↓reduceIte, getLsbD_ofFnLE_m, idx.isLt, ↓reduceDIte]
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun _ _ => rfl,
      fun idx => hx0_anc _ (by omega),
      fun idx => by
        simp only [matVecRowPrefixBitVec, BitVec.getLsbD_zero]
        exact hx0_anc _ (by omega),
      fun _ _ _ idx => hx0_anc _ (by omega),
      fun _ _ idx => hx0_anc _ (by omega),
      fun idx => hx0_anc _ (by omega)⟩
  | succ s ih =>
    intro hs
    obtain ⟨ih_in, ih_prod, ih_acc, ih_acc0, ih_car0, ih_panc⟩ := ih (by omega)
    let j : Fin u := ⟨s, hs⟩
    let vs := evalBoolSLP (matVecRowForwardPrefixSLP u n k hk i s (by omega)) x0
    let mul := mapBoolSLP (matVecPolyEmbed u n k i j) (matVecPolyEmbed_injective u n k i j)
      (cleanNegacyclicPolyMulSLP n k hk)
    let add := mapBoolSLP (matVecAddEmbed u n k j) (matVecAddEmbed_injective u n k j)
      (polyAddMod2pKSLP n k)
    let v1 := evalBoolSLP mul vs
    let v2 := evalBoolSLP add v1
    let v3 := evalBoolSLP mul v2
    have hv3_eq : evalBoolSLP (matVecRowForwardPrefixSLP u n k hk i (s + 1) hs) x0 = v3 := by
      change evalBoolSLP (matVecRowForwardPrefixSLP u n k hk i s (by omega) ++ mul ++ add ++ mul) x0 = v3
      rw [evalBoolSLP_append, evalBoolSLP_append, evalBoolSLP_append]
    let aP := matSlice u n k i j M
    let bP := vecSlice u n k j v
    let prodP := negacyclicPolyMulBitVec n k aP bP
    let accS := matVecRowPrefixBitVec u n k M v i s (by omega)
    -- Step 1 (`v1 = evalBoolSLP mul vs`): `prod` becomes `prodP`, everything else unchanged!
    have hm1 := evalBoolSLP_mapBoolSLP (matVecPolyEmbed u n k i j) (matVecPolyEmbed_injective u n k i j)
      (cleanNegacyclicPolyMulSLP n k hk) vs
    have hpull1 : pullBits (matVecPolyEmbed u n k i j) vs =
        glue aP (glue bP (glue 0#(n * k) 0#(negCleanAncWires n k))) := by
      apply BitVec.eq_of_getLsbD_eq; intro p hp
      have hpb := getLsbD_pullBits (matVecPolyEmbed u n k i j) vs ⟨p, hp⟩
      dsimp only at hpb; rw [hpb]
      unfold matVecPolyEmbed; dsimp only
      have h2n : 2 * n * k = n * k + n * k := by ring
      have h3n : 3 * n * k = 2 * n * k + n * k := by ring
      by_cases h1 : p < n * k
      · simp only [h1, ↓reduceDIte]
        have hlt : matVecMBase u n k i j + p < matVecTotalWires u n k := by
          unfold matVecTotalWires matVecMBase
          have hle := matVecM_lt u n k i j
          have hm : (i.val * u + j.val) * (n * k) + n * k = (i.val * u + j.val + 1) * (n * k) := by ring
          omega
        have hltA : matVecMBase u n k i j + p < matVecAncBase u n k := by
          unfold matVecAncBase matVecMBase
          have hle := matVecM_lt u n k i j
          have hm : (i.val * u + j.val) * (n * k) + n * k = (i.val * u + j.val + 1) * (n * k) := by ring
          omega
        have hpres := ih_in ⟨_, hlt⟩ hltA; dsimp only at hpres
        change vs.getLsbD (matVecMBase u n k i j + p) = _
        rw [hpres]
        change x0.getLsbD (matVecMBase u n k i j + p) = _
        rw [hx0_M j ⟨p, h1⟩]
        simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, ↓reduceIte]
        rfl
      · by_cases h2 : p < 2 * n * k
        · simp only [h1, h2, ↓reduceDIte]
          have hlt : matVecVBase u n k j + (p - n * k) < matVecTotalWires u n k := by
            unfold matVecTotalWires matVecVBase
            have hm : (j.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) j.isLt
            have hm' : j.val * (n * k) + n * k = (j.val + 1) * (n * k) := by ring
            omega
          have hltA : matVecVBase u n k j + (p - n * k) < matVecAncBase u n k := by
            unfold matVecAncBase matVecVBase
            have hm : (j.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) j.isLt
            have hm' : j.val * (n * k) + n * k = (j.val + 1) * (n * k) := by ring
            omega
          have hpres := ih_in ⟨_, hlt⟩ hltA; dsimp only at hpres
          have hp2 : p - n * k < n * k := by omega
          change vs.getLsbD (matVecVBase u n k j + (p - n * k)) = _
          rw [hpres]
          change x0.getLsbD (matVecVBase u n k j + (p - n * k)) = _
          rw [hx0_V j ⟨p - n * k, hp2⟩]
          simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
            h1, hp2, ↓reduceIte]
          rfl
        · by_cases h3 : p < 3 * n * k
          · simp only [h1, h2, h3, ↓reduceDIte]
            have hp3 : p - 2 * n * k < n * k := by omega
            rw [ih_prod ⟨p - 2 * n * k, hp3⟩]
            have hnp2 : ¬(p - n * k < n * k) := by omega
            have hp3' : p - n * k - n * k < n * k := by omega
            simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
              h1, hnp2, hp3', ↓reduceIte, BitVec.getLsbD_zero]
          · simp only [h1, h2, h3, ↓reduceDIte]
            have hp4 : p - 3 * n * k < negCleanAncWires n k := by unfold polyCleanTotalWires at hp; omega
            rw [ih_panc ⟨p - 3 * n * k, hp4⟩]
            have hnp2 : ¬(p - n * k < n * k) := by omega
            have hnp3 : ¬(p - n * k - n * k < n * k) := by omega
            simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
              h1, hnp2, hnp3, ↓reduceIte, BitVec.getLsbD_zero]
    have hev1 : evalBoolSLP (cleanNegacyclicPolyMulSLP n k hk)
        (glue aP (glue bP (glue 0#(n * k) 0#(negCleanAncWires n k)))) =
        glue aP (glue bP (glue prodP 0#(negCleanAncWires n k))) := by
      have h0 := evalBoolSLP_cleanNegacyclicPolyMulSLP n k hk aP bP 0#(n * k)
      rw [BitVec.zero_xor] at h0
      exact h0
    have hv1_bit : ∀ w : Fin (matVecTotalWires u n k),
        v1.getLsbD w.val =
          if h : matVecAncBase u n k ≤ w.val ∧ w.val < matVecAncBase u n k + n * k then
            prodP.getLsbD (w.val - matVecAncBase u n k)
          else vs.getLsbD w.val := by
      intro w
      have h2n : 2 * n * k = n * k + n * k := by ring
      have h3n : 3 * n * k = 2 * n * k + n * k := by ring
      by_cases hprod : matVecAncBase u n k ≤ w.val ∧ w.val < matVecAncBase u n k + n * k
      · rw [dite_eq_left hprod]
        let idx := w.val - matVecAncBase u n k
        let q : Fin (polyCleanTotalWires n k) := ⟨2 * n * k + idx, by unfold polyCleanTotalWires; omega⟩
        have hq : matVecPolyEmbed u n k i j q = w := by
          apply Fin.ext; unfold matVecPolyEmbed q; dsimp only [idx]
          have hn1 : ¬2 * n * k + (w.val - matVecAncBase u n k) < n * k := by omega
          have hn2 : ¬2 * n * k + (w.val - matVecAncBase u n k) < 2 * n * k := by omega
          have h3 : 2 * n * k + (w.val - matVecAncBase u n k) < 3 * n * k := by omega
          simp only [hn1, hn2, h3, ↓reduceDIte]; omega
        have hbit := congrArg (fun bv : BitVec (polyCleanTotalWires n k) => bv.getLsbD q.val) hm1.2
        rw [getLsbD_pullBits, hq, hpull1, hev1] at hbit
        rw [hbit]
        have hn1 : ¬q.val < n * k := by dsimp [q]; omega
        have hn2 : ¬q.val - n * k < n * k := by dsimp [q]; omega
        have hsub : q.val - n * k - n * k = w.val - matVecAncBase u n k := by dsimp [q, idx]; omega
        have h3' : w.val - matVecAncBase u n k < n * k := by omega
        simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          hn1, hn2, hsub, h3', ↓reduceIte]
      · rw [dite_eq_right hprod]
        by_cases himg : ∃ q : Fin (polyCleanTotalWires n k), matVecPolyEmbed u n k i j q = w
        · rcases himg with ⟨q, hq⟩
          have hbit := congrArg (fun bv : BitVec (polyCleanTotalWires n k) => bv.getLsbD q.val) hm1.2
          rw [getLsbD_pullBits, hq, hpull1, hev1] at hbit
          rw [hbit]
          have hq_not_prod : ¬(2 * n * k ≤ q.val ∧ q.val < 3 * n * k) := by
            intro hqp
            apply hprod
            have hv := congrArg Fin.val hq; unfold matVecPolyEmbed at hv
            have hn1 : ¬q.val < n * k := by omega
            have hn2 : ¬q.val < 2 * n * k := by omega
            simp only [hn1, hn2, hqp.2, ↓reduceDIte] at hv; omega
          have hpb := getLsbD_pullBits (matVecPolyEmbed u n k i j) vs q
          rw [hq, hpull1] at hpb
          rw [← hpb]
          by_cases hq1 : q.val < n * k
          · simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, hq1, ↓reduceIte]
          · by_cases hq2 : q.val < 2 * n * k
            · have hq2' : q.val - n * k < n * k := by omega
              simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, hq1, hq2', ↓reduceIte]
            · have hq3 : ¬(q.val - n * k < n * k) := by omega
              have hq4 : ¬(q.val - n * k - n * k < n * k) := by omega
              simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
                hq1, hq3, hq4, ↓reduceIte, BitVec.getLsbD_zero]
        · exact hm1.1 w (fun q hq => himg ⟨q, hq⟩)
    -- Step 2 (`v2 = evalBoolSLP add v1`): `acc[s+1]` becomes `polyAddBitVec n k accS prodP`!
    have hm2 := evalBoolSLP_mapBoolSLP (matVecAddEmbed u n k j) (matVecAddEmbed_injective u n k j)
      (polyAddMod2pKSLP n k) v1
    have hadd_A : ∀ idx : Fin (n * k),
        (pullBits (matVecAddEmbed u n k j) v1).getLsbD idx.val = accS.getLsbD idx.val := by
      intro idx
      let q : Fin (polyAddTotalWires n k) := ⟨idx.val, by
        unfold polyAddTotalWires
        have h3 : 3 * n * k = n * k + n * k + n * k := by ring
        omega⟩
      have hpb := getLsbD_pullBits (matVecAddEmbed u n k j) v1 q; dsimp only [q] at hpb
      rw [hpb, hv1_bit]
      have hnot : ¬(matVecAncBase u n k ≤ (matVecAddEmbed u n k j q).val ∧
          (matVecAddEmbed u n k j q).val < matVecAncBase u n k + n * k) := by
        unfold matVecAddEmbed; simp only [q, idx.isLt, ↓reduceDIte]; omega
      rw [dite_eq_right hnot]
      unfold matVecAddEmbed; simp only [q, idx.isLt, ↓reduceDIte]
      exact ih_acc idx
    have hadd_B : ∀ idx : Fin (n * k),
        (pullBits (matVecAddEmbed u n k j) v1).getLsbD (n * k + idx.val) = prodP.getLsbD idx.val := by
      intro idx
      let q : Fin (polyAddTotalWires n k) := ⟨n * k + idx.val, by
        unfold polyAddTotalWires
        have h3 : 3 * n * k = n * k + n * k + n * k := by ring
        omega⟩
      have hpb := getLsbD_pullBits (matVecAddEmbed u n k j) v1 q; dsimp only [q] at hpb
      rw [hpb, hv1_bit]
      have h2n : 2 * n * k = n * k + n * k := by ring
      have hval : (matVecAddEmbed u n k j q).val = matVecAncBase u n k + idx.val := by
        unfold matVecAddEmbed; dsimp only [q]
        have hn1 : ¬(n * k + idx.val < n * k) := by omega
        have h2 : n * k + idx.val < 2 * n * k := by omega
        simp only [hn1, h2, ↓reduceDIte]; omega
      rw [hval, dite_eq_left (by omega : matVecAncBase u n k ≤ matVecAncBase u n k + idx.val ∧
        matVecAncBase u n k + idx.val < matVecAncBase u n k + n * k)]
      congr 1; omega
    have hadd_Z : ∀ q : Fin (polyAddTotalWires n k), 2 * n * k ≤ q.val →
        (pullBits (matVecAddEmbed u n k j) v1).getLsbD q.val = false := by
      intro q hq
      have h2n : 2 * n * k = n * k + n * k := by ring
      have h3n : 3 * n * k = 2 * n * k + n * k := by ring
      rw [getLsbD_pullBits, hv1_bit]
      have hn1 : ¬q.val < n * k := by omega
      have hn2 : ¬q.val < 2 * n * k := by omega
      have hnot : ¬(matVecAncBase u n k ≤ (matVecAddEmbed u n k j q).val ∧
          (matVecAddEmbed u n k j q).val < matVecAncBase u n k + n * k) := by
        unfold matVecAddEmbed; simp only [hn1, hn2, ↓reduceDIte]; split_ifs <;> (dsimp only; omega)
      rw [dite_eq_right hnot]
      unfold matVecAddEmbed; simp only [hn1, hn2, ↓reduceDIte]
      by_cases h3 : q.val < 3 * n * k
      · simp only [h3, ↓reduceDIte]
        exact ih_acc0 (s + 1) (by omega) hs ⟨q.val - 2 * n * k, by omega⟩
      · simp only [h3, ↓reduceDIte]
        exact ih_car0 j le_rfl ⟨q.val - 3 * n * k, by unfold polyAddTotalWires at *; omega⟩
    obtain ⟨hadd_in, hadd_out⟩ := evalBoolSLP_polyAddMod2pKSLP n k hk
      (pullBits (matVecAddEmbed u n k j) v1) accS prodP hadd_A hadd_B hadd_Z
    have hv2_outside_add : ∀ w : Fin (matVecTotalWires u n k),
        ¬(matVecAncBase u n k + n * k + (s + 1) * (n * k) ≤ w.val ∧
          w.val < matVecAncBase u n k + n * k + (s + 2) * (n * k)) →
        ¬(matVecAncBase u n k + n * k + (u + 1) * n * k + s * (n * (k + 1)) ≤ w.val ∧
          w.val < matVecAncBase u n k + n * k + (u + 1) * n * k + (s + 1) * (n * (k + 1))) →
        v2.getLsbD w.val = v1.getLsbD w.val := by
      intro w hna hnc
      by_cases himg : ∃ q : Fin (polyAddTotalWires n k), matVecAddEmbed u n k j q = w
      · rcases himg with ⟨q, hq⟩
        have hbit := congrArg (fun bv : BitVec (polyAddTotalWires n k) => bv.getLsbD q.val) hm2.2
        rw [getLsbD_pullBits, hq] at hbit; rw [hbit]
        have hq_lt : q.val < 2 * n * k := by
          by_contra hge
          have h2n : 2 * n * k = n * k + n * k := by ring
          have h3n : 3 * n * k = 2 * n * k + n * k := by ring
          have hm1' : (s + 1) * (n * k) + n * k = (s + 2) * (n * k) := by ring
          have hm2' : s * (n * (k + 1)) + n * (k + 1) = (s + 1) * (n * (k + 1)) := by ring
          have hv := congrArg Fin.val hq; unfold matVecAddEmbed j at hv
          have hn1 : ¬q.val < n * k := by omega
          have hn2 : ¬q.val < 2 * n * k := by omega
          simp only [hn1, hn2, ↓reduceDIte] at hv
          by_cases h3 : q.val < 3 * n * k
          · simp only [h3, ↓reduceDIte] at hv; exact hna ⟨by omega, by omega⟩
          · simp only [h3, ↓reduceDIte] at hv
            have hqlt : q.val < 3 * n * k + n * (k + 1) := q.isLt
            exact hnc ⟨by omega, by omega⟩
        rw [hadd_in q hq_lt, getLsbD_pullBits, hq]
      · exact hm2.1 w (fun q hq => himg ⟨q, hq⟩)
    -- Step 3 (`v3 = evalBoolSLP mul v2`): uncomputes `prod` back to `0` and leaves everything else unchanged!
    have hm3 := evalBoolSLP_mapBoolSLP (matVecPolyEmbed u n k i j) (matVecPolyEmbed_injective u n k i j)
      (cleanNegacyclicPolyMulSLP n k hk) v2
    have hpoly_pres_v2 : ∀ q : Fin (polyCleanTotalWires n k),
        v2.getLsbD (matVecPolyEmbed u n k i j q).val = v1.getLsbD (matVecPolyEmbed u n k i j q).val := by
      intro q
      apply hv2_outside_add
      · unfold matVecPolyEmbed matVecMBase matVecVBase matVecAncBase
        have hle := matVecM_lt u n k i j
        have hmM : (i.val * u + j.val) * (n * k) + n * k = (i.val * u + j.val + 1) * (n * k) := by ring
        have hmV : (j.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) j.isLt
        have hmV' : j.val * (n * k) + n * k = (j.val + 1) * (n * k) := by ring
        have h2n : 2 * n * k = n * k + n * k := by ring
        have h3n : 3 * n * k = 2 * n * k + n * k := by ring
        have hm2' : (s + 2) * (n * k) ≤ (u + 1) * (n * k) := Nat.mul_le_mul_right (n * k) (by omega)
        split_ifs <;> (dsimp only; omega)
      · unfold matVecPolyEmbed matVecMBase matVecVBase matVecAncBase
        have hle := matVecM_lt u n k i j
        have hmM : (i.val * u + j.val) * (n * k) + n * k = (i.val * u + j.val + 1) * (n * k) := by ring
        have hmV : (j.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) j.isLt
        have hmV' : j.val * (n * k) + n * k = (j.val + 1) * (n * k) := by ring
        have h2n : 2 * n * k = n * k + n * k := by ring
        have h3n : 3 * n * k = 2 * n * k + n * k := by ring
        have hm2' : (s + 1) * (n * (k + 1)) ≤ u * (n * (k + 1)) := Nat.mul_le_mul_right (n * (k + 1)) hs
        split_ifs <;> (dsimp only; omega)
    have hpull3 : pullBits (matVecPolyEmbed u n k i j) v2 =
        glue aP (glue bP (glue prodP 0#(negCleanAncWires n k))) := by
      apply BitVec.eq_of_getLsbD_eq; intro p hp
      have hpb := getLsbD_pullBits (matVecPolyEmbed u n k i j) v2 ⟨p, hp⟩
      dsimp only at hpb; rw [hpb, hpoly_pres_v2]
      have hbit := congrArg (fun bv : BitVec (polyCleanTotalWires n k) => bv.getLsbD p) hm1.2
      have hpb1 := getLsbD_pullBits (matVecPolyEmbed u n k i j) v1 ⟨p, hp⟩
      dsimp only at hpb1; rw [hpb1, hpull1, hev1] at hbit
      exact hbit
    have hev3 := evalBoolSLP_cleanNegacyclicPolyMulSLP n k hk aP bP prodP
    rw [BitVec.xor_self] at hev3
    have hv3_bit : ∀ w : Fin (matVecTotalWires u n k),
        v3.getLsbD w.val =
          if matVecAncBase u n k ≤ w.val ∧ w.val < matVecAncBase u n k + n * k then false
          else v2.getLsbD w.val := by
      intro w
      have h2n : 2 * n * k = n * k + n * k := by ring
      have h3n : 3 * n * k = 2 * n * k + n * k := by ring
      by_cases hprod : matVecAncBase u n k ≤ w.val ∧ w.val < matVecAncBase u n k + n * k
      · rw [ite_eq_left hprod]
        let idx := w.val - matVecAncBase u n k
        let q : Fin (polyCleanTotalWires n k) := ⟨2 * n * k + idx, by unfold polyCleanTotalWires; omega⟩
        have hq : matVecPolyEmbed u n k i j q = w := by
          apply Fin.ext; unfold matVecPolyEmbed q; dsimp only [idx]
          have hn1 : ¬2 * n * k + (w.val - matVecAncBase u n k) < n * k := by omega
          have hn2 : ¬2 * n * k + (w.val - matVecAncBase u n k) < 2 * n * k := by omega
          have h3 : 2 * n * k + (w.val - matVecAncBase u n k) < 3 * n * k := by omega
          simp only [hn1, hn2, h3, ↓reduceDIte]; omega
        have hbit := congrArg (fun bv : BitVec (polyCleanTotalWires n k) => bv.getLsbD q.val) hm3.2
        rw [getLsbD_pullBits, hq, hpull3, hev3] at hbit; rw [hbit]
        have hn1 : ¬q.val < n * k := by dsimp [q]; omega
        have hn2 : ¬q.val - n * k < n * k := by dsimp [q]; omega
        have h3 : q.val - n * k - n * k < n * k := by dsimp [q, idx]; omega
        simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          hn1, hn2, h3, ↓reduceIte, BitVec.getLsbD_zero]
      · rw [ite_eq_right hprod]
        by_cases himg : ∃ q : Fin (polyCleanTotalWires n k), matVecPolyEmbed u n k i j q = w
        · rcases himg with ⟨q, hq⟩
          have hbit := congrArg (fun bv : BitVec (polyCleanTotalWires n k) => bv.getLsbD q.val) hm3.2
          rw [getLsbD_pullBits, hq, hpull3, hev3] at hbit; rw [hbit]
          have hq_not_prod : ¬(2 * n * k ≤ q.val ∧ q.val < 3 * n * k) := by
            intro hqp; apply hprod
            have hv := congrArg Fin.val hq; unfold matVecPolyEmbed at hv
            have hn1 : ¬q.val < n * k := by omega
            have hn2 : ¬q.val < 2 * n * k := by omega
            simp only [hn1, hn2, hqp.2, ↓reduceDIte] at hv; omega
          have hpb := getLsbD_pullBits (matVecPolyEmbed u n k i j) v2 q
          rw [hq, hpull3] at hpb; rw [← hpb]
          by_cases hq1 : q.val < n * k
          · simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, hq1, ↓reduceIte]
          · by_cases hq2 : q.val < 2 * n * k
            · have hq2' : q.val - n * k < n * k := by omega
              simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, hq1, hq2', ↓reduceIte]
            · have hq3 : ¬(q.val - n * k < n * k) := by omega
              have hq4 : ¬(q.val - n * k - n * k < n * k) := by omega
              simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
                hq1, hq3, hq4, ↓reduceIte, BitVec.getLsbD_zero]
        · exact hm3.1 w (fun q hq => himg ⟨q, hq⟩)
    -- Assemble all 6 postconditions for `v3`!
    dsimp only
    rw [hv3_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [hv3_bit w, ite_eq_right (by omega), hv2_outside_add w (by omega) (by omega),
        hv1_bit w, dite_eq_right (by omega)]
      exact ih_in w hw
    · intro idx
      have hlt : matVecAncBase u n k + idx.val < matVecTotalWires u n k := by
        unfold matVecTotalWires matVecAncBase matVecAncWires; omega
      have h := hv3_bit ⟨matVecAncBase u n k + idx.val, hlt⟩; dsimp only at h
      rw [h, ite_eq_left (by omega)]
    · intro idx
      have hlt : matVecAncBase u n k + n * k + (s + 1) * (n * k) + idx.val < matVecTotalWires u n k := by
        unfold matVecTotalWires matVecAncBase matVecAncWires
        have hm : (s + 2) * (n * k) ≤ (u + 1) * (n * k) := Nat.mul_le_mul_right (n * k) (by omega)
        have hm' : (s + 1) * (n * k) + n * k = (s + 2) * (n * k) := by ring
        omega
      have h := hv3_bit ⟨_, hlt⟩; dsimp only at h
      rw [h, ite_eq_right (by omega)]
      let q : Fin (polyAddTotalWires n k) := ⟨2 * n * k + idx.val, by
        unfold polyAddTotalWires
        have h3 : 3 * n * k = 2 * n * k + n * k := by ring
        omega⟩
      have hq : (matVecAddEmbed u n k j q).val = matVecAncBase u n k + n * k + (s + 1) * (n * k) + idx.val := by
        unfold matVecAddEmbed; dsimp only [q, j]
        have h2n : 2 * n * k = n * k + n * k := by ring
        have h3n : 3 * n * k = 2 * n * k + n * k := by ring
        have hn1 : ¬2 * n * k + idx.val < n * k := by omega
        have hn2 : ¬2 * n * k + idx.val < 2 * n * k := by omega
        have h3 : 2 * n * k + idx.val < 3 * n * k := by omega
        simp only [hn1, hn2, h3, ↓reduceDIte]; omega
      have hbit := congrArg (fun bv : BitVec (polyAddTotalWires n k) => bv.getLsbD q.val) hm2.2
      rw [getLsbD_pullBits, hq] at hbit; rw [hbit]
      exact hadd_out idx
    · intro s' hs' hsu idx
      have hlt : matVecAncBase u n k + n * k + s' * (n * k) + idx.val < matVecTotalWires u n k := by
        unfold matVecTotalWires matVecAncBase matVecAncWires
        have hm : (s' + 1) * (n * k) ≤ (u + 1) * (n * k) := Nat.mul_le_mul_right (n * k) (by omega)
        have hm' : s' * (n * k) + n * k = (s' + 1) * (n * k) := by ring
        omega
      have h := hv3_bit ⟨_, hlt⟩; dsimp only at h
      rw [h, ite_eq_right (by omega), hv2_outside_add ⟨_, hlt⟩]
      · rw [hv1_bit ⟨_, hlt⟩, dite_eq_right (by dsimp; omega)]
        exact ih_acc0 s' (by omega) hsu idx
      · dsimp only
        have hm : (s + 2) * (n * k) ≤ s' * (n * k) := Nat.mul_le_mul_right (n * k) (by omega)
        omega
      · dsimp only
        have hm : (s' + 1) * (n * k) ≤ (u + 1) * (n * k) := Nat.mul_le_mul_right (n * k) (by omega)
        have hm' : s' * (n * k) + n * k = (s' + 1) * (n * k) := by ring
        omega
    · intro s' hs' idx
      have hlt : matVecAncBase u n k + n * k + (u + 1) * n * k + s'.val * (n * (k + 1)) + idx.val <
          matVecTotalWires u n k := by
        unfold matVecTotalWires matVecAncBase matVecAncWires
        have hm : (s'.val + 1) * (n * (k + 1)) ≤ u * (n * (k + 1)) := Nat.mul_le_mul_right (n * (k + 1)) s'.isLt
        have hm' : s'.val * (n * (k + 1)) + n * (k + 1) = (s'.val + 1) * (n * (k + 1)) := by ring
        omega
      have h := hv3_bit ⟨_, hlt⟩; dsimp only at h
      rw [h, ite_eq_right (by omega), hv2_outside_add ⟨_, hlt⟩]
      · rw [hv1_bit ⟨_, hlt⟩, dite_eq_right (by dsimp; omega)]
        exact ih_car0 s' (by omega) idx
      · dsimp only
        have hm : (s + 2) * (n * k) ≤ (u + 1) * (n * k) := Nat.mul_le_mul_right (n * k) (by omega)
        omega
      · dsimp only
        have hm : (s + 1) * (n * (k + 1)) ≤ s'.val * (n * (k + 1)) := Nat.mul_le_mul_right (n * (k + 1)) hs'
        omega
    · intro idx
      have hlt : matVecAncBase u n k + n * k + (u + 1) * n * k + u * n * (k + 1) + idx.val <
          matVecTotalWires u n k := by
        unfold matVecTotalWires matVecAncBase matVecAncWires; omega
      have h := hv3_bit ⟨_, hlt⟩; dsimp only at h
      rw [h, ite_eq_right (by omega), hv2_outside_add ⟨_, hlt⟩]
      · rw [hv1_bit ⟨_, hlt⟩, dite_eq_right (by dsimp; omega)]
        exact ih_panc idx
      · dsimp only
        have hm : (s + 2) * (n * k) ≤ (u + 1) * (n * k) := Nat.mul_le_mul_right (n * k) (by omega)
        omega
      · dsimp only
        have hm : (s + 1) * (n * (k + 1)) ≤ u * (n * (k + 1)) := Nat.mul_le_mul_right (n * (k + 1)) hs
        omega

/-- **Exact Zero-Garbage Unitary Action of `cleanMatVecOracle u n k hk`**:
on computational basis state `|M, v, z, 0⟩`, computes
`|M, v, z ⊕ (M · v mod (X^n + 1, 2^k)), 0⟩` with **zero ancilla garbage**! -/
theorem circuitOperator_cleanMatVecOracle (u n k : ℕ) (hk : 1 ≤ k)
    (M : BitVec (u * u * n * k)) (v z : BitVec (u * n * k)) :
    circuitOperator (cleanMatVecOracle u n k hk) *ᵥ
      basisKet (glue M (glue v (glue z 0#(matVecAncWires u n k)))) =
    basisKet (glue M (glue v (glue (z ^^^ matVecBitVec u n k M v) 0#(matVecAncWires u n k)))) := by
  have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
  have hu_nk : u * (n * k) = u * n * k := by ring
  have hpref : ∀ r (hr : r ≤ u),
      evalBoolSLP (cleanMatVecPrefixSLP u n k hk r hr)
        (glue M (glue v (glue z 0#(matVecAncWires u n k)))) =
      glue M (glue v (glue (z ^^^ matVecPrefixBitVec u n k M v r) 0#(matVecAncWires u n k))) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [cleanMatVecPrefixSLP, evalBoolSLP]
      have hz : matVecPrefixBitVec u n k M v 0 = 0#(u * n * k) := by
        apply BitVec.eq_of_getLsbD_eq; intro p hp
        unfold matVecPrefixBitVec; rw [getLsbD_ofFnLE_m]; simp [hp]
      rw [hz, BitVec.xor_zero]
    | succ s ih =>
      intro hs
      let x0 : BitVec (matVecTotalWires u n k) := glue M (glue v (glue z 0#(matVecAncWires u n k)))
      change evalBoolSLP (cleanMatVecPrefixSLP u n k hk s (by omega) ++
        matVecRowCleanSLP u n k hk ⟨s, hs⟩) x0 = _
      rw [evalBoolSLP_append]
      have hih : evalBoolSLP (cleanMatVecPrefixSLP u n k hk s (by omega)) x0 =
          glue M (glue v (glue (z ^^^ matVecPrefixBitVec u n k M v s) 0#(matVecAncWires u n k))) :=
        ih (by omega)
      rw [hih]
      let i : Fin u := ⟨s, hs⟩
      let zCur := z ^^^ matVecPrefixBitVec u n k M v s
      let zNext := z ^^^ matVecPrefixBitVec u n k M v (s + 1)
      let stIn : BitVec (matVecTotalWires u n k) := glue M (glue v (glue zCur 0#(matVecAncWires u n k)))
      have hben := evalBoolSLP_bennett_disjoint (P := matVecIsZ u n k)
        (matVecRowForwardPrefixSLP u n k hk i u le_rfl)
        (matVecRowCopySLP u n k i)
        (matVecRowForwardPrefixSLP_disjoint_Z u n k hk i u le_rfl)
        (matVecRowCopySLP_preserves_not_Z u n k i)
        stIn
      have hfwd := evalBoolSLP_matVecRowForwardPrefixSLP u n k hk i M v zCur u le_rfl
      change evalBoolSLP (matVecRowCleanSLP u n k hk i) stIn =
        glue M (glue v (glue zNext 0#(matVecAncWires u n k)))
      unfold matVecRowCleanSLP
      apply BitVec.eq_of_getLsbD_eq; intro p hp
      let w : Fin (matVecTotalWires u n k) := ⟨p, hp⟩
      by_cases hZ : matVecIsZ u n k w
      · have hZ' : u * u * n * k + u * n * k ≤ p ∧ p < matVecAncBase u n k := hZ
        have hb := hben.2 w hZ; dsimp only [w] at hb; rw [hb]
        rw [evalBoolSLP_matVecRowCopySLP_Z u n k i _ w]
        have hnp1 : ¬(p < u * u * n * k) := by omega
        have hnp2 : ¬(p - u * u * n * k < u * n * k) := by omega
        let q := p - (u * u * n * k + u * n * k)
        have hq : q < u * n * k := by unfold matVecAncBase at hZ'; dsimp [q]; omega
        have hp3 : p - u * u * n * k - u * n * k = q := by dsimp [q]; omega
        by_cases hrow : matVecZBase u n k i ≤ p ∧ p < matVecZBase u n k i + n * k
        · rw [dite_eq_left hrow]
          have hpres := hfwd.1 w hZ'.2
          dsimp only [w] at hpres; rw [hpres]
          let idx : Fin (n * k) := ⟨p - matVecZBase u n k i, by omega⟩
          have hacc := hfwd.2.2.1 idx
          rw [hacc]
          simp only [matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
            hnp1, hnp2, hp3, hq, ↓reduceIte, zCur, zNext, BitVec.getLsbD_xor]
          have hq_ge : s * (n * k) ≤ q := by
            have hz : matVecZBase u n k i = u * u * n * k + u * n * k + s * (n * k) := rfl
            dsimp [q]; omega
          have hq_lt : q < (s + 1) * (n * k) := by
            have hz : matVecZBase u n k i = u * u * n * k + u * n * k + s * (n * k) := rfl
            have hm' : (s + 1) * (n * k) = s * (n * k) + n * k := by ring
            dsimp [q]; omega
          have hp_s : (matVecPrefixBitVec u n k M v s).getLsbD q = false := by
            unfold matVecPrefixBitVec; rw [getLsbD_ofFnLE_m, dite_eq_left hq]
            have hnq : ¬(0 < n * k ∧ q < s * (n * k)) := by omega
            rw [dite_eq_right hnq]
          have hp_s1 : (matVecPrefixBitVec u n k M v (s + 1)).getLsbD q =
              (matVecRowPrefixBitVec u n k M v i u le_rfl).getLsbD idx.val := by
            unfold matVecPrefixBitVec; rw [getLsbD_ofFnLE_m, dite_eq_left hq]
            have hnk : 0 < n * k := by omega
            rw [dite_eq_left ⟨hnk, hq_lt⟩]
            have hq_eq : q = s * (n * k) + idx.val := by
              have hz : matVecZBase u n k i = u * u * n * k + u * n * k + s * (n * k) := rfl
              dsimp [q, idx]; omega
            have hdiv : q / (n * k) = s := by
              rw [hq_eq, Nat.add_comm, Nat.add_mul_div_right _ _ hnk, Nat.div_eq_of_lt idx.isLt, Nat.zero_add]
            have hmod : q % (n * k) = idx.val := by
              rw [hq_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt idx.isLt]
            have hfin : (⟨q / (n * k), Nat.div_lt_of_lt_mul (by
                have hmul : u * n * k = (n * k) * u := by ring
                rw [← hmul]; exact hq)⟩ : Fin u) = i :=
              Fin.ext hdiv
            rw [hfin, hmod]
          rw [hp_s, hp_s1, Bool.xor_false]
        · rw [dite_eq_right hrow]
          have hpres := hfwd.1 w hZ'.2
          dsimp only [w] at hpres; rw [hpres]
          simp only [matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
            hnp1, hnp2, hp3, hq, ↓reduceIte, zCur, zNext, BitVec.getLsbD_xor]
          congr 1
          unfold matVecPrefixBitVec; rw [getLsbD_ofFnLE_m, getLsbD_ofFnLE_m, dite_eq_left hq, dite_eq_left hq]
          have hiff : (0 < n * k ∧ q < s * (n * k)) ↔ (0 < n * k ∧ q < (s + 1) * (n * k)) := by
            have hz : matVecZBase u n k i = u * u * n * k + u * n * k + s * (n * k) := rfl
            have hm' : (s + 1) * (n * k) = s * (n * k) + n * k := by ring
            dsimp [q]; omega
          by_cases hc : 0 < n * k ∧ q < s * (n * k)
          · rw [dite_eq_left hc, dite_eq_left (hiff.1 hc)]
          · rw [dite_eq_right hc, dite_eq_right (mt hiff.2 hc)]
      · have hZ' : ¬(u * u * n * k + u * n * k ≤ p ∧ p < matVecAncBase u n k) := hZ
        have hb := hben.1 w hZ; dsimp only [w] at hb; rw [hb]
        unfold matVecAncBase at hZ'
        by_cases h1 : p < u * u * n * k
        · simp only [stIn, matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, ↓reduceIte]
        · by_cases h2 : p - u * u * n * k < u * n * k
          · simp only [stIn, matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, h2, ↓reduceIte]
          · have h3 : ¬(p - u * u * n * k - u * n * k < u * n * k) := by omega
            simp only [stIn, matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
              h1, h2, h3, ↓reduceIte, BitVec.getLsbD_zero]
  let x0 : BitVec (matVecTotalWires u n k) := glue M (glue v (glue z 0#(matVecAncWires u n k)))
  change circuitOperator (boolSLPToPlaced (cleanMatVecSLP u n k hk)) *ᵥ basisKet x0 = _
  rw [circuitOperator_boolSLPToPlaced]
  have h1 : unitaryOfGates (compileBoolSLP (cleanMatVecSLP u n k hk)) *ᵥ basisKet x0 =
      basisKet (evalBoolSLP (cleanMatVecSLP u n k hk) x0) :=
    funext fun y => unitaryOfGates_compileBoolSLP_basis (cleanMatVecSLP u n k hk) x0 y
  have h2 : evalBoolSLP (cleanMatVecSLP u n k hk) x0 =
      glue M (glue v (glue (z ^^^ matVecPrefixBitVec u n k M v u) 0#(matVecAncWires u n k))) :=
    hpref u le_rfl
  have heq : matVecPrefixBitVec u n k M v u = matVecBitVec u n k M v := by
    apply BitVec.eq_of_getLsbD_eq; intro p hp
    unfold matVecPrefixBitVec matVecBitVec
    rw [getLsbD_ofFnLE_m, getLsbD_ofFnLE_m, dite_eq_left hp, dite_eq_left hp]
    by_cases hnk : 0 < n * k
    · rw [dite_eq_left ⟨hnk, by omega⟩, dite_eq_left hnk]
    · rw [dite_eq_right (by omega), dite_eq_right hnk]
  rw [heq] at h2
  exact h1.trans (congrArg basisKet h2)

end QL.MLKEMn256

end
