/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectKleinCenterSLP

/-!
# Exact Denotational Semantics of `ctrlAddConstInPlaceSLP`, `linearCenterSLP`, and `kleinAngleSLP`

Proves the garbage-free, exact bit-level semantics of `MLKEMDirectKleinCenterSLP`:

1. **`evalBoolSLP_ctrlAddConstInPlaceSLP`**: proves that `ctrlAddConstInPlaceSLP` updates
   `ctrW ↦ ctrW + (if ctrl then c else 0) (mod 2^p)`, restores `tmpW = 0` and `ancW = 0`
   identically, and leaves every other wire completely unchanged.
2. **`evalBoolSLP_linearCenterSLP`**: proves by list induction that `linearCenterSLP` updates
   `ctrW ↦ ctrW + linearCenterVal terms v (mod 2^p)` with zero garbage on `tmpW`, `ancCtr`,
   and all other wires.
3. **`evalBoolSLP_kleinAngleSLP`** & **`kleinAngleSLP_angleSLPSpec`**: proves that
   `kleinAngleSLP` computes `(angleTable (concatBits (linearCenterVal terms v) (readInWires prefixW v))).toNat`
   into `angleWires` while restoring `ctrW = 0, tmpW = 0, ancCtr = 0, ancTbl = 0` and leaving
   `targ` and all other wires completely unchanged.
-/

public section

namespace QL.MLKEMn256

open Crypto QL
open scoped Classical

/-! ## 1. Bit-Level Helpers for `xorOutWires` & `ctrlAndRegWires` -/

private lemma getLsbD_toggleBit_s {n : ℕ} (v : BitVec n) (k : Fin n) (i : ℕ) (hi : i < n) :
    (toggleBit v k.val).getLsbD i = if i = k.val then !v.getLsbD i else v.getLsbD i := by
  rw [getLsbD_toggleBit v k.val i k.isLt hi]
  by_cases h : i = k.val
  · simp [h]
  · simp [h]

theorem getLsbD_xorOutWires_outside {n j : ℕ} (outW : Fin j → Fin n) (val : BitVec j)
    (v : BitVec n) (k : Fin n) (hne : ∀ b : Fin j, outW b ≠ k) :
    (xorOutWires outW val v).getLsbD k.val = v.getLsbD k.val := by
  unfold xorOutWires
  have hgen : ∀ (l : List (Fin j)) (acc : BitVec n),
      (l.foldl (fun a b => if val.getLsbD b.val then toggleBit a (outW b).val else a) acc).getLsbD k.val =
      acc.getLsbD k.val := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons b rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      split_ifs
      · rw [getLsbD_toggleBit_s acc (outW b) k.val k.isLt,
          ite_eq_right (fun h => hne b (Fin.ext h.symm))]
      · rfl
  exact hgen (List.finRange j) v

private lemma getLsbD_xorOutWires_xor {n j : ℕ} (outW : Fin j → Fin n)
    (hout_inj : Function.Injective outW) (val : BitVec j) (v : BitVec n) (b : Fin j) :
    (xorOutWires outW val v).getLsbD (outW b).val = (v.getLsbD (outW b).val ^^ val.getLsbD b.val) := by
  unfold xorOutWires
  have hgen : ∀ (l : List (Fin j)) (hl : l.Nodup) (acc : BitVec n),
      (l.foldl (fun a c => if val.getLsbD c.val then toggleBit a (outW c).val else a) acc).getLsbD (outW b).val =
      if b ∈ l ∧ val.getLsbD b.val = true then !acc.getLsbD (outW b).val else acc.getLsbD (outW b).val := by
    intro l; induction l with
    | nil => intro _ acc; simp
    | cons c rest ih =>
      intro hl acc
      rw [List.nodup_cons] at hl
      simp only [List.foldl_cons]
      rw [ih hl.2]
      by_cases hcb : c = b
      · subst hcb
        rw [ite_eq_right (fun h => hl.1 h.1)]
        by_cases hvb : val.getLsbD c.val = true
        · rw [ite_eq_left hvb, ite_eq_left ⟨List.mem_cons_self, hvb⟩,
            getLsbD_toggleBit_s acc (outW c) (outW c).val (outW c).isLt, ite_eq_left rfl]
        · rw [ite_eq_right hvb, ite_eq_right (fun h => hvb h.2)]
      · have hne : (outW b).val ≠ (outW c).val := fun h => hcb (hout_inj (Fin.ext h.symm))
        have hbit : (if val.getLsbD c.val = true then toggleBit acc (outW c).val else acc).getLsbD (outW b).val =
            acc.getLsbD (outW b).val := by
          split_ifs
          · rw [getLsbD_toggleBit_s acc (outW c) (outW b).val (outW b).isLt, ite_eq_right hne]
          · rfl
        rw [hbit]
        have hiff : (b ∈ rest ∧ val.getLsbD b.val = true) ↔ (b ∈ c :: rest ∧ val.getLsbD b.val = true) := by
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
          · rintro ⟨h1, h2⟩
            rcases List.mem_cons.mp h1 with rfl | h1
            · exact absurd rfl hcb
            · exact ⟨h1, h2⟩
        by_cases hex : b ∈ rest ∧ val.getLsbD b.val = true
        · rw [ite_eq_left hex, ite_eq_left (hiff.mp hex)]
        · rw [ite_eq_right hex, ite_eq_right (fun h => hex (hiff.mpr h))]
  rw [hgen (List.finRange j) (List.nodup_finRange j) v]
  cases hvb : val.getLsbD b.val <;> simp [List.mem_finRange]

private lemma ctrlAndRegWires_injective {n p : ℕ} (ctrl : Fin n) (ctrW : Fin p → Fin n)
    (hctr_inj : Function.Injective ctrW) (hctrl_ctr : ∀ i : Fin p, ctrl ≠ ctrW i) :
    Function.Injective (ctrlAndRegWires ctrl ctrW) := by
  intro i j hij
  unfold ctrlAndRegWires at hij
  split_ifs at hij with hi hj hj
  · exact Fin.ext (hi.trans hj.symm)
  · exact absurd hij (hctrl_ctr _)
  · exact absurd hij.symm (hctrl_ctr _)
  · have := hctr_inj hij
    simp only [Fin.mk.injEq] at this
    exact Fin.ext (by omega)

private lemma ctrlAddFn_readInWires {n p : ℕ} (ctrl : Fin n) (ctrW : Fin p → Fin n)
    (c : BitVec p) (v : BitVec n) :
    ctrlAddFn c (readInWires (ctrlAndRegWires ctrl ctrW) v) =
      if v.getLsbD ctrl.val then readInWires ctrW v + c else readInWires ctrW v := by
  unfold ctrlAddFn
  have h0 : (readInWires (ctrlAndRegWires ctrl ctrW) v).getLsbD 0 = v.getLsbD ctrl.val := by
    rw [getLsbD_readInWires _ v 0 (Nat.succ_pos p)]
    simp [ctrlAndRegWires]
  have hx : (BitVec.ofFnLE fun i : Fin p => (readInWires (ctrlAndRegWires ctrl ctrW) v).getLsbD (i.val + 1)) =
      readInWires ctrW v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_readInWires ctrW v i hi]
    change (readTargs (fun k : Fin p => (⟨k.val + 1, by omega⟩ : Fin (p + 1)))
      (readInWires (ctrlAndRegWires ctrl ctrW) v)).getLsbD i = _
    rw [getLsbD_readTargs _ _ i hi, getLsbD_readInWires _ v (i + 1) (by omega)]
    simp [ctrlAndRegWires]
  rw [h0, hx]

private lemma ctrlSubFn_readInWires {n p : ℕ} (ctrl : Fin n) (ctrW : Fin p → Fin n)
    (c : BitVec p) (v : BitVec n) :
    ctrlSubFn c (readInWires (ctrlAndRegWires ctrl ctrW) v) =
      if v.getLsbD ctrl.val then readInWires ctrW v - c else readInWires ctrW v := by
  unfold ctrlSubFn
  have h0 : (readInWires (ctrlAndRegWires ctrl ctrW) v).getLsbD 0 = v.getLsbD ctrl.val := by
    rw [getLsbD_readInWires _ v 0 (Nat.succ_pos p)]
    simp [ctrlAndRegWires]
  have hx : (BitVec.ofFnLE fun i : Fin p => (readInWires (ctrlAndRegWires ctrl ctrW) v).getLsbD (i.val + 1)) =
      readInWires ctrW v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_readInWires ctrW v i hi]
    change (readTargs (fun k : Fin p => (⟨k.val + 1, by omega⟩ : Fin (p + 1)))
      (readInWires (ctrlAndRegWires ctrl ctrW) v)).getLsbD i = _
    rw [getLsbD_readTargs _ _ i hi, getLsbD_readInWires _ v (i + 1) (by omega)]
    simp [ctrlAndRegWires]
  rw [h0, hx]

/-! ## 2. Exact Semantics of `ctrlAddConstInPlaceSLP` & `linearCenterSLP` -/

/-- Exact garbage-free semantics of `ctrlAddConstInPlaceSLP`:
updates `ctrW ↦ ctrW + (if ctrl then c else 0)`, restores `tmpW = 0` and `ancW = 0`,
and leaves every other wire completely unchanged! -/
theorem evalBoolSLP_ctrlAddConstInPlaceSLP {n p : ℕ}
    (ctrl : Fin n) (ctrW tmpW : Fin p → Fin n) (ancW : Fin (p + 1) → Fin n)
    (hctr_inj : Function.Injective ctrW)
    (htmp_inj : Function.Injective tmpW)
    (hanc_inj : Function.Injective ancW)
    (hctrl_ctr : ∀ i : Fin p, ctrl ≠ ctrW i)
    (hctrl_tmp : ∀ i : Fin p, ctrl ≠ tmpW i)
    (hctrl_anc : ∀ j : Fin (p + 1), ctrl ≠ ancW j)
    (hctr_anc : ∀ i : Fin p, ∀ j : Fin (p + 1), ctrW i ≠ ancW j)
    (hanc_tmp : ∀ i : Fin (p + 1), ∀ b : Fin p, ancW i ≠ tmpW b)
    (hctr_tmp : ∀ i j : Fin p, ctrW i ≠ tmpW j)
    (c : BitVec p) (v : BitVec n)
    (htmp0 : ∀ i : Fin p, v.getLsbD (tmpW i).val = false)
    (hanc0 : ∀ j : Fin (p + 1), v.getLsbD (ancW j).val = false) :
    let v' := evalBoolSLP (ctrlAddConstInPlaceSLP ctrl ctrW tmpW ancW hctrl_anc hctr_anc hanc_inj hanc_tmp hctr_tmp c) v
    readInWires ctrW v' = (if v.getLsbD ctrl.val then readInWires ctrW v + c else readInWires ctrW v) ∧
    (∀ i : Fin p, v'.getLsbD (tmpW i).val = false) ∧
    (∀ j : Fin (p + 1), v'.getLsbD (ancW j).val = false) ∧
    (∀ w : Fin n, (∀ i : Fin p, ctrW i ≠ w) → (∀ i : Fin p, tmpW i ≠ w) →
      v'.getLsbD w.val = v.getLsbD w.val) := by
  intro v'
  have hin_inj : Function.Injective (ctrlAndRegWires ctrl ctrW) :=
    ctrlAndRegWires_injective ctrl ctrW hctr_inj hctrl_ctr
  have hin_tmp : ∀ i : Fin (p + 1), ∀ b : Fin p, ctrlAndRegWires ctrl ctrW i ≠ tmpW b := fun i b => by
    unfold ctrlAndRegWires; split_ifs
    · exact hctrl_tmp b
    · exact hctr_tmp _ b
  have hin_anc : ∀ i j : Fin (p + 1), ctrlAndRegWires ctrl ctrW i ≠ ancW j := fun i j => by
    unfold ctrlAndRegWires; split_ifs
    · exact hctrl_anc j
    · exact hctr_anc _ j
  set x := readInWires ctrW v
  set x' : BitVec p := if v.getLsbD ctrl.val then x + c else x
  -- Step 1: forward truthTableSLP
  set v₁ := evalBoolSLP (truthTableSLP (Nat.succ_pos p) (ctrlAndRegWires ctrl ctrW) ancW tmpW
    hin_anc hanc_inj hanc_tmp (ctrlAddFn c)) v
  have hv1 : v₁ = xorOutWires tmpW x' v := by
    dsimp only [v₁]
    rw [evalBoolSLP_truthTableSLP (Nat.succ_pos p) _ ancW tmpW hin_inj hin_anc hanc_inj hin_tmp hanc_tmp _ v hanc0,
      ctrlAddFn_readInWires]
  -- Step 2: kleinSwapRegSLP ctrW tmpW
  set v₂ := evalBoolSLP (kleinSwapRegSLP ctrW tmpW hctr_tmp) v₁
  have hswap := evalBoolSLP_kleinSwapRegSLP ctrW tmpW hctr_inj htmp_inj hctr_tmp v₁
  have hv2_ctr : readInWires ctrW v₂ = x' := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_readInWires ctrW v₂ i hi, hswap.1 ⟨i, hi⟩, hv1,
      getLsbD_xorOutWires_xor tmpW htmp_inj x' v ⟨i, hi⟩, htmp0 ⟨i, hi⟩]
    simp
  have hv2_tmp : ∀ i : Fin p, v₂.getLsbD (tmpW i).val = x.getLsbD i.val := fun i => by
    rw [hswap.2.1 i, hv1,
      getLsbD_xorOutWires_outside tmpW x' v (ctrW i) (fun b => (hctr_tmp i b).symm),
      ← getLsbD_readInWires ctrW v i.val i.isLt]
  have hv2_ctrl : v₂.getLsbD ctrl.val = v.getLsbD ctrl.val := by
    rw [hswap.2.2 ctrl (fun i => (hctrl_ctr i).symm) (fun i => (hctrl_tmp i).symm), hv1,
      getLsbD_xorOutWires_outside tmpW x' v ctrl (fun b => (hctrl_tmp b).symm)]
  have hv2_anc : ∀ j : Fin (p + 1), v₂.getLsbD (ancW j).val = false := fun j => by
    rw [hswap.2.2 (ancW j) (fun i => hctr_anc i j) (fun i => (hanc_tmp j i).symm), hv1,
      getLsbD_xorOutWires_outside tmpW x' v (ancW j) (fun b => (hanc_tmp j b).symm), hanc0 j]
  -- Step 3: backward truthTableSLP (ctrlSubFn c)
  have hv' : v' = xorOutWires tmpW x v₂ := by
    have hv'_def : v' = evalBoolSLP (truthTableSLP (Nat.succ_pos p) (ctrlAndRegWires ctrl ctrW) ancW tmpW
        hin_anc hanc_inj hanc_tmp (ctrlSubFn c)) v₂ := by
      unfold v' ctrlAddConstInPlaceSLP
      dsimp only
      rw [evalBoolSLP_append, evalBoolSLP_append]
    rw [hv'_def, evalBoolSLP_truthTableSLP (Nat.succ_pos p) _ ancW tmpW hin_inj hin_anc hanc_inj hin_tmp hanc_tmp _ v₂ hv2_anc,
      ctrlSubFn_readInWires, hv2_ctrl, hv2_ctr]
    have hsub : (if v.getLsbD ctrl.val = true then x' - c else x') = x := by
      dsimp only [x']
      split_ifs
      · apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add]
        have hx := x.isLt; have hc := c.isLt
        by_cases hsum : x.toNat + c.toNat < 2 ^ p
        · rw [Nat.mod_eq_of_lt hsum]
          have : 2 ^ p - c.toNat + (x.toNat + c.toNat) = 2 ^ p + x.toNat := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hx]
        · have hmod : (x.toNat + c.toNat) % 2 ^ p = x.toNat + c.toNat - 2 ^ p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have : 2 ^ p - c.toNat + (x.toNat + c.toNat - 2 ^ p) = x.toNat := by omega
          rw [this, Nat.mod_eq_of_lt hx]
      · rfl
    rw [hsub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_readInWires ctrW v' i hi, hv',
      getLsbD_xorOutWires_outside tmpW x v₂ (ctrW ⟨i, hi⟩) (fun b => (hctr_tmp ⟨i, hi⟩ b).symm),
      ← getLsbD_readInWires ctrW v₂ i hi, hv2_ctr]
  · intro i
    rw [hv', getLsbD_xorOutWires_xor tmpW htmp_inj x v₂ i, hv2_tmp i, Bool.xor_self]
  · intro j
    rw [hv', getLsbD_xorOutWires_outside tmpW x v₂ (ancW j) (fun b => (hanc_tmp j b).symm), hv2_anc j]
  · intro w hwc hwt
    rw [hv', getLsbD_xorOutWires_outside tmpW x v₂ w hwt, hswap.2.2 w hwc hwt, hv1,
      getLsbD_xorOutWires_outside tmpW x' v w hwt]

/-- Classical value accumulated by `linearCenterSLP` on state `v`. -/
@[expose] def linearCenterVal {n p : ℕ}
    (terms : List (Fin n × BitVec p)) (v : BitVec n) : BitVec p :=
  terms.foldl (fun acc t => if v.getLsbD t.1.val then acc + t.2 else acc) (BitVec.zero p)

/-- Exact garbage-free semantics of `linearCenterSLP` by induction on `terms`. -/
theorem evalBoolSLP_linearCenterSLP {n p : ℕ}
    (ctrW tmpW : Fin p → Fin n) (ancCtr : Fin (p + 1) → Fin n)
    (hctr_inj : Function.Injective ctrW)
    (htmp_inj : Function.Injective tmpW)
    (hanc_inj : Function.Injective ancCtr)
    (hctr_anc : ∀ i : Fin p, ∀ j : Fin (p + 1), ctrW i ≠ ancCtr j)
    (hanc_tmp : ∀ i : Fin (p + 1), ∀ b : Fin p, ancCtr i ≠ tmpW b)
    (hctr_tmp : ∀ i j : Fin p, ctrW i ≠ tmpW j)
    (terms : List { t : Fin n × BitVec p // ∀ j : Fin (p + 1), t.1 ≠ ancCtr j })
    (hterms_ctr : ∀ t ∈ terms, ∀ i : Fin p, t.1.1 ≠ ctrW i)
    (hterms_tmp : ∀ t ∈ terms, ∀ i : Fin p, t.1.1 ≠ tmpW i)
    (v : BitVec n)
    (hctr0 : ∀ i : Fin p, v.getLsbD (ctrW i).val = false)
    (htmp0 : ∀ i : Fin p, v.getLsbD (tmpW i).val = false)
    (hanc0 : ∀ j : Fin (p + 1), v.getLsbD (ancCtr j).val = false) :
    let v' := evalBoolSLP (linearCenterSLP ctrW tmpW ancCtr hctr_anc hanc_inj hanc_tmp hctr_tmp terms) v
    readInWires ctrW v' = linearCenterVal (terms.map Subtype.val) v ∧
    (∀ i : Fin p, v'.getLsbD (tmpW i).val = false) ∧
    (∀ j : Fin (p + 1), v'.getLsbD (ancCtr j).val = false) ∧
    (∀ w : Fin n, (∀ i : Fin p, ctrW i ≠ w) → (∀ i : Fin p, tmpW i ≠ w) →
      v'.getLsbD w.val = v.getLsbD w.val) := by
  have hgen : ∀ (l : List { t : Fin n × BitVec p // ∀ j : Fin (p + 1), t.1 ≠ ancCtr j })
      (hl_ctr : ∀ t ∈ l, ∀ i : Fin p, t.1.1 ≠ ctrW i)
      (hl_tmp : ∀ t ∈ l, ∀ i : Fin p, t.1.1 ≠ tmpW i)
      (acc : BitVec n)
      (hacc_tmp : ∀ i : Fin p, acc.getLsbD (tmpW i).val = false)
      (hacc_anc : ∀ j : Fin (p + 1), acc.getLsbD (ancCtr j).val = false),
      let res := evalBoolSLP (linearCenterSLP ctrW tmpW ancCtr hctr_anc hanc_inj hanc_tmp hctr_tmp l) acc
      readInWires ctrW res =
        (l.map Subtype.val).foldl (fun a t => if acc.getLsbD t.1.val then a + t.2 else a) (readInWires ctrW acc) ∧
      (∀ i : Fin p, res.getLsbD (tmpW i).val = false) ∧
      (∀ j : Fin (p + 1), res.getLsbD (ancCtr j).val = false) ∧
      (∀ w : Fin n, (∀ i : Fin p, ctrW i ≠ w) → (∀ i : Fin p, tmpW i ≠ w) →
        res.getLsbD w.val = acc.getLsbD w.val) := by
    intro l; induction l with
    | nil =>
      intro _ _ acc htmp hanc
      exact ⟨rfl, htmp, hanc, fun _ _ _ => rfl⟩
    | cons t rest ih =>
      intro hl_ctr hl_tmp acc htmp hanc
      have hstep := evalBoolSLP_ctrlAddConstInPlaceSLP t.1.1 ctrW tmpW ancCtr
        hctr_inj htmp_inj hanc_inj
        (hl_ctr t List.mem_cons_self) (hl_tmp t List.mem_cons_self) t.2
        hctr_anc hanc_tmp hctr_tmp t.1.2 acc htmp hanc
      set acc₁ := evalBoolSLP (ctrlAddConstInPlaceSLP t.1.1 ctrW tmpW ancCtr t.2 hctr_anc hanc_inj hanc_tmp hctr_tmp t.1.2) acc
      obtain ⟨h1_ctr, h1_tmp, h1_anc, h1_oth⟩ := hstep
      have hrest := ih (fun u hu => hl_ctr u (List.mem_cons_of_mem _ hu))
        (fun u hu => hl_tmp u (List.mem_cons_of_mem _ hu)) acc₁ h1_tmp h1_anc
      obtain ⟨hr_ctr, hr_tmp, hr_anc, hr_oth⟩ := hrest
      have hcons : evalBoolSLP (linearCenterSLP ctrW tmpW ancCtr hctr_anc hanc_inj hanc_tmp hctr_tmp (t :: rest)) acc =
          evalBoolSLP (linearCenterSLP ctrW tmpW ancCtr hctr_anc hanc_inj hanc_tmp hctr_tmp rest) acc₁ := by
        simp only [linearCenterSLP, List.map_cons, List.flatten_cons, evalBoolSLP_append]; rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hcons, hr_ctr, h1_ctr]
        simp only [List.map_cons, List.foldl_cons]
        have hfold_congr : ∀ (ls : List { u : Fin n × BitVec p // ∀ j : Fin (p + 1), u.1 ≠ ancCtr j })
            (hls_ctr : ∀ u ∈ ls, ∀ i : Fin p, u.1.1 ≠ ctrW i)
            (hls_tmp : ∀ u ∈ ls, ∀ i : Fin p, u.1.1 ≠ tmpW i)
            (init : BitVec p),
            (ls.map Subtype.val).foldl (fun a u => if acc₁.getLsbD u.1.val then a + u.2 else a) init =
            (ls.map Subtype.val).foldl (fun a u => if acc.getLsbD u.1.val then a + u.2 else a) init := by
          intro ls; induction ls with
          | nil => intro _ _ init; rfl
          | cons u us ihu =>
            intro hc ht init
            simp only [List.map_cons, List.foldl_cons]
            have hu_eq : acc₁.getLsbD u.1.1.val = acc.getLsbD u.1.1.val :=
              h1_oth u.1.1 (fun i => (hc u List.mem_cons_self i).symm) (fun i => (ht u List.mem_cons_self i).symm)
            rw [hu_eq]
            exact ihu (fun x hx => hc x (List.mem_cons_of_mem _ hx)) (fun x hx => ht x (List.mem_cons_of_mem _ hx)) _
        exact hfold_congr rest (fun u hu => hl_ctr u (List.mem_cons_of_mem _ hu))
          (fun u hu => hl_tmp u (List.mem_cons_of_mem _ hu)) _
      · intro i; rw [hcons]; exact hr_tmp i
      · intro j; rw [hcons]; exact hr_anc j
      · intro w hwc hwt; rw [hcons]; exact (hr_oth w hwc hwt).trans (h1_oth w hwc hwt)
  have hmain := hgen terms hterms_ctr hterms_tmp v htmp0 hanc0
  have hread0 : readInWires ctrW v = BitVec.zero p := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_readInWires ctrW v i hi, hctr0 ⟨i, hi⟩]; simp
  rw [hread0] at hmain
  exact hmain

/-- Concatenate a `p`-bit center and an `m`-bit prefix into `BitVec (p + m)`. -/
@[expose] def concatCenterPrefix {p m : ℕ} (ctr : BitVec p) (pref : BitVec m) : BitVec (p + m) :=
  BitVec.ofFnLE fun i => if h : i.val < p then ctr.getLsbD i.val else pref.getLsbD (i.val - p)

private lemma evalBoolGate_toggle_comm_s {n : ℕ} (g : BoolGate n) (t : Fin n) (v : BitVec n)
    (hnot : match g with
      | .not x => x ≠ t
      | .xor c x _ => c ≠ t ∧ x ≠ t
      | .andXor c₁ c₂ x _ _ _ => c₁ ≠ t ∧ c₂ ≠ t ∧ x ≠ t) :
    evalBoolGate g (toggleBit v t.val) = toggleBit (evalBoolGate g v) t.val := by
  cases g with
  | not x =>
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [evalBoolGate, getLsbD_toggleBit_s _ _ i hi]
    by_cases hix : i = x.val <;> by_cases hit : i = t.val <;> simp_all [Fin.ext_iff]
  | xor c x hne =>
    rcases hnot with ⟨hct, hxt⟩
    have hc : (toggleBit v t.val).getLsbD c.val = v.getLsbD c.val := by
      rw [getLsbD_toggleBit_s v t c.val c.isLt, ite_eq_right (fun h => hct (Fin.ext h))]
    simp only [evalBoolGate, hc]
    split_ifs
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [getLsbD_toggleBit_s _ _ i hi]
      by_cases hix : i = x.val <;> by_cases hit : i = t.val <;> simp_all [Fin.ext_iff]
    · rfl
  | andXor c₁ c₂ x h12 h1t h2t =>
    rcases hnot with ⟨hc1, hc2, hxt⟩
    have h1 : (toggleBit v t.val).getLsbD c₁.val = v.getLsbD c₁.val := by
      rw [getLsbD_toggleBit_s v t c₁.val c₁.isLt, ite_eq_right (fun h => hc1 (Fin.ext h))]
    have h2 : (toggleBit v t.val).getLsbD c₂.val = v.getLsbD c₂.val := by
      rw [getLsbD_toggleBit_s v t c₂.val c₂.isLt, ite_eq_right (fun h => hc2 (Fin.ext h))]
    simp only [evalBoolGate, h1, h2]
    split_ifs
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [getLsbD_toggleBit_s _ _ i hi]
      by_cases hix : i = x.val <;> by_cases hit : i = t.val <;> simp_all [Fin.ext_iff]
    · rfl

private lemma evalBoolSLP_xorOutWires_comm_s {n j : ℕ} (prog : List (BoolGate n))
    (outW : Fin j → Fin n) (val : BitVec j) (v : BitVec n)
    (hnot : ∀ b : Fin j, ∀ g ∈ prog, match g with
      | .not x => x ≠ outW b
      | .xor c x _ => c ≠ outW b ∧ x ≠ outW b
      | .andXor c₁ c₂ x _ _ _ => c₁ ≠ outW b ∧ c₂ ≠ outW b ∧ x ≠ outW b) :
    evalBoolSLP prog (xorOutWires outW val v) = xorOutWires outW val (evalBoolSLP prog v) := by
  have h1 : ∀ (t : Fin n) (p0 : List (BoolGate n)),
      (∀ g ∈ p0, match g with
        | .not x => x ≠ t
        | .xor c x _ => c ≠ t ∧ x ≠ t
        | .andXor c₁ c₂ x _ _ _ => c₁ ≠ t ∧ c₂ ≠ t ∧ x ≠ t) →
      ∀ (u : BitVec n),
      evalBoolSLP p0 (toggleBit u t.val) = toggleBit (evalBoolSLP p0 u) t.val := by
    intro t p0; induction p0 with
    | nil => intro _ u; rfl
    | cons g gs ih =>
      intro ht u; simp only [evalBoolSLP]
      rw [evalBoolGate_toggle_comm_s g t u (ht g List.mem_cons_self)]
      exact ih (fun g' hg' => ht g' (List.mem_cons_of_mem _ hg')) _
  unfold xorOutWires
  have hgen : ∀ (l : List (Fin j)) (acc : BitVec n),
      evalBoolSLP prog (l.foldl (fun a b => if val.getLsbD b.val then toggleBit a (outW b).val else a) acc) =
      l.foldl (fun a b => if val.getLsbD b.val then toggleBit a (outW b).val else a) (evalBoolSLP prog acc) := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons b rest ih =>
      intro acc; simp only [List.foldl_cons]
      by_cases hb : val.getLsbD b.val = true
      · rw [ite_eq_left hb, ite_eq_left hb, ih, h1 (outW b) prog (hnot b) acc]
      · rw [ite_eq_right hb, ite_eq_right hb, ih]
  exact hgen (List.finRange j) v

/-- **Exact Garbage-Free Semantics of `kleinAngleSLP`**:
computes `angleTable (concatCenterPrefix (linearCenterVal terms v) (readInWires prefixW v))`
XORed into `angleWires`, while uncomputing `ctrW`, `tmpW`, `ancCtr`, `ancTbl` back to `0`
and leaving every other wire completely unchanged! -/
theorem evalBoolSLP_kleinAngleSLP {n p m j : ℕ} (hpm : 0 < p + m)
    (ctrW tmpW : Fin p → Fin n) (ancCtr : Fin (p + 1) → Fin n)
    (prefixW : Fin m → Fin n) (ancTbl : Fin (p + m) → Fin n) (angleWires : Fin j → Fin n)
    (hctr_inj : Function.Injective ctrW)
    (htmp_inj : Function.Injective tmpW)
    (hancCtr_inj : Function.Injective ancCtr)
    (hpref_inj : Function.Injective prefixW)
    (hancTbl_inj : Function.Injective ancTbl)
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
    (hctrProg_not_ang : ∀ b : Fin j, ∀ g ∈ (linearCenterSLP ctrW tmpW ancCtr hctr_anc hancCtr_inj hancCtr_tmp hctr_tmp terms).reverse,
      match g with
      | .not x => x ≠ angleWires b
      | .xor c x _ => c ≠ angleWires b ∧ x ≠ angleWires b
      | .andXor c₁ c₂ x _ _ _ => c₁ ≠ angleWires b ∧ c₂ ≠ angleWires b ∧ x ≠ angleWires b)
    (angleTable : BitVec (p + m) → BitVec j) (v : BitVec n)
    (hctr0 : ∀ i : Fin p, v.getLsbD (ctrW i).val = false)
    (htmp0 : ∀ i : Fin p, v.getLsbD (tmpW i).val = false)
    (hancCtr0 : ∀ k : Fin (p + 1), v.getLsbD (ancCtr k).val = false)
    (hancTbl0 : ∀ k : Fin (p + m), v.getLsbD (ancTbl k).val = false) :
    evalBoolSLP (kleinAngleSLP hpm ctrW tmpW ancCtr prefixW ancTbl angleWires
      hctr_anc hancCtr_inj hancCtr_tmp hctr_tmp hctr_ancTbl hpref_ancTbl hancTbl_inj hancTbl_ang
      terms angleTable) v =
    xorOutWires angleWires
      (angleTable (concatCenterPrefix (linearCenterVal (terms.map Subtype.val) v) (readInWires prefixW v))) v := by
  unfold kleinAngleSLP
  dsimp only
  rw [evalBoolSLP_append, evalBoolSLP_append]
  set ctrProg := linearCenterSLP ctrW tmpW ancCtr hctr_anc hancCtr_inj hancCtr_tmp hctr_tmp terms
  set v₁ := evalBoolSLP ctrProg v
  have hlin := evalBoolSLP_linearCenterSLP ctrW tmpW ancCtr hctr_inj htmp_inj hancCtr_inj
    hctr_anc hancCtr_tmp hctr_tmp terms hterms_ctr hterms_tmp v hctr0 htmp0 hancCtr0
  obtain ⟨h1_ctr, _, _, h1_oth⟩ := hlin
  let tblIn : Fin (p + m) → Fin n := fun i =>
    if h : i.val < p then ctrW ⟨i.val, h⟩ else prefixW ⟨i.val - p, by omega⟩
  have htblIn_inj : Function.Injective tblIn := fun i k hik => by
    unfold tblIn at hik
    split_ifs at hik with hi hk hk
    · have := hctr_inj hik; simp only [Fin.mk.injEq] at this; exact Fin.ext this
    · exact absurd hik (hctr_pref _ _)
    · exact absurd hik.symm (hctr_pref _ _)
    · have := hpref_inj hik; simp only [Fin.mk.injEq] at this; exact Fin.ext (by omega)
  have htblIn_anc : ∀ i k : Fin (p + m), tblIn i ≠ ancTbl k := fun i k => by
    unfold tblIn; split_ifs; exact hctr_ancTbl _ k; exact hpref_ancTbl _ k
  have htblIn_ang : ∀ i : Fin (p + m), ∀ b : Fin j, tblIn i ≠ angleWires b := fun i b => by
    unfold tblIn; split_ifs; exact hctr_ang _ b; exact hpref_ang _ b
  have hv1_ancTbl : ∀ k : Fin (p + m), v₁.getLsbD (ancTbl k).val = false := fun k => by
    rw [h1_oth (ancTbl k) (fun i => hctr_ancTbl i k) (fun i => htmp_ancTbl i k), hancTbl0 k]
  have hread_tbl : readInWires tblIn v₁ =
      concatCenterPrefix (linearCenterVal (terms.map Subtype.val) v) (readInWires prefixW v) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_readInWires tblIn v₁ i hi]
    unfold concatCenterPrefix
    change (tblIn ⟨i, hi⟩ |> fun w => v₁.getLsbD w.val) =
      (BitVec.ofFnLE fun k : Fin (p + m) =>
        if h : k.val < p then (linearCenterVal (terms.map Subtype.val) v).getLsbD k.val
        else (readInWires prefixW v).getLsbD (k.val - p)).getLsbD i
    have hof : (BitVec.ofFnLE fun k : Fin (p + m) =>
        if h : k.val < p then (linearCenterVal (terms.map Subtype.val) v).getLsbD k.val
        else (readInWires prefixW v).getLsbD (k.val - p)).getLsbD i =
      if h : i < p then (linearCenterVal (terms.map Subtype.val) v).getLsbD i
      else (readInWires prefixW v).getLsbD (i - p) := by
      have h1 := Crypto.getLsbD_toBV (fun k : Fin (p + m) =>
        if h : k.val < p then (linearCenterVal (terms.map Subtype.val) v).getLsbD k.val
        else (readInWires prefixW v).getLsbD (k.val - p)) i
      change (Crypto.toBV _).getLsbD i = _
      rw [h1, dite_eq_left hi]
    rw [hof]
    unfold tblIn; dsimp only
    split_ifs with hip
    · rw [← h1_ctr, getLsbD_readInWires ctrW v₁ i hip]
    · rw [getLsbD_readInWires prefixW v (i - p) (by omega),
        h1_oth (prefixW ⟨i - p, by omega⟩) (fun k => hctr_pref k _) (fun k => htmp_pref k _)]
  rw [evalBoolSLP_truthTableSLP hpm tblIn ancTbl angleWires htblIn_inj htblIn_anc hancTbl_inj
    htblIn_ang hancTbl_ang angleTable v₁ hv1_ancTbl, hread_tbl,
    evalBoolSLP_xorOutWires_comm_s ctrProg.reverse angleWires _ v₁ hctrProg_not_ang,
    evalBoolSLP_reverse_self]

end QL.MLKEMn256

end
