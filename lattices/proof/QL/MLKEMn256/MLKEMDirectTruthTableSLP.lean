/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectGroverRudolphPrep

/-!
# Explicit Reversible Truth-Table `BoolSLP` (`AngleSLPSpec` + Gate Count `≤ 2^m * (4m + j)`)

Constructs an explicit, garbage-free reversible `BoolSLP` (`List (BoolGate n)`) computing
**ANY** function `f : BitVec m → BitVec j` from `m` input wires `inW : Fin m → Fin n` into
`j` clean output wires `outW : Fin j → Fin n` using `m` clean ancilla wires `anc : Fin m → Fin n`:

1. **`mintermComputeSLP` & `mintermSLP`**: Bennett compute-copy-uncompute for a single minterm
   `pat : BitVec m` (`≤ 4 * m + j` gates), restoring all input and ancilla wires identically.
2. **`truthTableSLP`**: concatenates `mintermSLP pat (f pat)` over all `pat : BitVec m`
   (`(truthTableSLP ...).length ≤ 2 ^ m * (4 * m + j)`).
3. **`evalBoolSLP_truthTableSLP`**: exact bit-level semantics on every wire `i : Fin n`.
4. **`truthTableSLP_angleSLPSpec`**: directly discharges `AngleSLPSpec` for
   `MLKEMDirectGroverRudolphPrep.ketNorm_idealKleinPrepOp_sub_target_le`.
-/

public section

namespace QL.MLKEMn256

open Crypto QL
open scoped Classical

/-! ## 1. Basic `BitVec` Wire-Reading & XOR Helpers -/

/-- Read an `m`-bit value from wires `inW : Fin m → Fin n`. -/
@[expose] abbrev readInWires {n m : ℕ} (inW : Fin m → Fin n) (w : BitVec n) : BitVec m :=
  readTargs inW w

theorem getLsbD_readInWires {n m : ℕ} (inW : Fin m → Fin n) (w : BitVec n)
    (i : ℕ) (hi : i < m) :
    (readInWires inW w).getLsbD i = w.getLsbD (inW ⟨i, hi⟩).val :=
  getLsbD_readTargs inW w i hi

/-- XOR a `j`-bit value `val` into `outW : Fin j → Fin n` (leaving all other wires unchanged). -/
@[expose] def xorOutWires {n j : ℕ} (outW : Fin j → Fin n) (val : BitVec j) (w : BitVec n) : BitVec n :=
  (List.finRange j).foldl
    (fun acc b => if val.getLsbD b.val then toggleBit acc (outW b).val else acc) w

private lemma getLsbD_toggleBit_eq {n : ℕ} (v : BitVec n) (k : Fin n) (i : ℕ) (hi : i < n) :
    (toggleBit v k.val).getLsbD i = if i = k.val then !v.getLsbD i else v.getLsbD i := by
  rw [getLsbD_toggleBit v k.val i k.isLt hi]
  by_cases h : i = k.val
  · simp [h]
  · simp [h, Ne.symm h]

private lemma evalBoolSLP_xor_list {n : ℕ} (c : Fin n)
    (outs : List { t : Fin n // c ≠ t }) (v : BitVec n) :
    evalBoolSLP (outs.map fun t => BoolGate.xor c t.1 t.2) v =
      if v.getLsbD c.val then
        outs.foldl (fun acc t => toggleBit acc t.1.val) v
      else v := by
  induction outs generalizing v with
  | nil => simp [evalBoolSLP]
  | cons t rest ih =>
    simp only [List.map_cons, evalBoolSLP, evalBoolGate, List.foldl_cons]
    by_cases hc : v.getLsbD c.val = true
    · rw [if_pos hc, if_pos hc]
      have hc' : (toggleBit v t.1.val).getLsbD c.val = true := by
        rw [getLsbD_toggleBit_eq v t.1 c.val c.isLt]
        have hne : c.val ≠ t.1.val := fun h => t.2 (Fin.ext h)
        rw [if_neg hne]; exact hc
      rw [ih (toggleBit v t.1.val), if_pos hc']
    · rw [if_neg hc, if_neg hc, ih v, if_neg hc]

/-! ## 2. Single-Minterm Compute-Copy-Uncompute `BoolSLP` -/

/-- Flip each `inW i` where `pat.getLsbD i = false`. -/
@[expose] def flipZeroPatSLP {n m : ℕ} (inW : Fin m → Fin n) (pat : BitVec m) : List (BoolGate n) :=
  (List.finRange m).filterMap fun i =>
    if pat.getLsbD i.val then none else some (BoolGate.not (inW i))

theorem flipZeroPatSLP_length_le {n m : ℕ} (inW : Fin m → Fin n) (pat : BitVec m) :
    (flipZeroPatSLP inW pat).length ≤ m := by
  unfold flipZeroPatSLP
  calc ((List.finRange m).filterMap _).length
      ≤ (List.finRange m).length := List.length_filterMap_le _ _
    _ = m := List.length_finRange

/-- Running AND ladder: `anc 0 := inW 0`, `anc (i+1) := anc i ∧ inW (i+1)` (for `m ≥ 1`). -/
@[expose] def andLadderSLP {n m : ℕ} (hm : 0 < m)
    (inW anc : Fin m → Fin n)
    (hdisj : ∀ i j : Fin m, inW i ≠ anc j)
    (hanc_inj : Function.Injective anc) : List (BoolGate n) :=
  BoolGate.xor (inW ⟨0, hm⟩) (anc ⟨0, hm⟩) (hdisj _ _) ::
  (List.finRange (m - 1)).map fun (k : Fin (m - 1)) =>
    have hk1 : k.val + 1 < m := by omega
    have hk0 : k.val < m := by omega
    BoolGate.andXor (anc ⟨k.val, hk0⟩) (inW ⟨k.val + 1, hk1⟩) (anc ⟨k.val + 1, hk1⟩)
      (Ne.symm (hdisj _ _))
      (fun h => by have := hanc_inj h; simp [Fin.ext_iff] at this)
      (hdisj _ _)

theorem andLadderSLP_length {n m : ℕ} (hm : 0 < m)
    (inW anc : Fin m → Fin n)
    (hdisj : ∀ i j : Fin m, inW i ≠ anc j)
    (hanc_inj : Function.Injective anc) :
    (andLadderSLP hm inW anc hdisj hanc_inj).length = m := by
  unfold andLadderSLP
  simp [List.length_finRange]; omega

/-- Compute phase for minterm `pat`: sets `anc (m-1) = 1` iff `readInWires inW w = pat`. -/
@[expose] def mintermComputeSLP {n m : ℕ} (hm : 0 < m)
    (inW anc : Fin m → Fin n)
    (hdisj : ∀ i j : Fin m, inW i ≠ anc j)
    (hanc_inj : Function.Injective anc)
    (pat : BitVec m) : List (BoolGate n) :=
  flipZeroPatSLP inW pat ++ andLadderSLP hm inW anc hdisj hanc_inj

theorem mintermComputeSLP_length_le {n m : ℕ} (hm : 0 < m)
    (inW anc : Fin m → Fin n)
    (hdisj : ∀ i j : Fin m, inW i ≠ anc j)
    (hanc_inj : Function.Injective anc)
    (pat : BitVec m) :
    (mintermComputeSLP hm inW anc hdisj hanc_inj pat).length ≤ 2 * m := by
  unfold mintermComputeSLP
  rw [List.length_append, andLadderSLP_length]
  have h1 := flipZeroPatSLP_length_le inW pat
  omega

/-- Copy phase: XOR `val` into `outW` controlled on `anc (m-1)`. -/
@[expose] def mintermCopySLP {n m j : ℕ} (hm : 0 < m)
    (anc : Fin m → Fin n) (outW : Fin j → Fin n)
    (hanc_out : ∀ i : Fin m, ∀ b : Fin j, anc i ≠ outW b)
    (val : BitVec j) : List (BoolGate n) :=
  (List.finRange j).filterMap fun b =>
    if val.getLsbD b.val then
      some (BoolGate.xor (anc ⟨m - 1, by omega⟩) (outW b) (hanc_out _ b))
    else none

theorem mintermCopySLP_length_le {n m j : ℕ} (hm : 0 < m)
    (anc : Fin m → Fin n) (outW : Fin j → Fin n)
    (hanc_out : ∀ i : Fin m, ∀ b : Fin j, anc i ≠ outW b)
    (val : BitVec j) :
    (mintermCopySLP hm anc outW hanc_out val).length ≤ j := by
  unfold mintermCopySLP
  calc ((List.finRange j).filterMap _).length
      ≤ (List.finRange j).length := List.length_filterMap_le _ _
    _ = j := List.length_finRange

/-- Full Bennett compute-copy-uncompute `BoolSLP` for one minterm `pat ↦ val`. -/
@[expose] def mintermSLP {n m j : ℕ} (hm : 0 < m)
    (inW anc : Fin m → Fin n) (outW : Fin j → Fin n)
    (hdisj : ∀ i k : Fin m, inW i ≠ anc k)
    (hanc_inj : Function.Injective anc)
    (hanc_out : ∀ i : Fin m, ∀ b : Fin j, anc i ≠ outW b)
    (pat : BitVec m) (val : BitVec j) : List (BoolGate n) :=
  let comp := mintermComputeSLP hm inW anc hdisj hanc_inj pat
  comp ++ mintermCopySLP hm anc outW hanc_out val ++ comp.reverse

theorem mintermSLP_length_le {n m j : ℕ} (hm : 0 < m)
    (inW anc : Fin m → Fin n) (outW : Fin j → Fin n)
    (hdisj : ∀ i k : Fin m, inW i ≠ anc k)
    (hanc_inj : Function.Injective anc)
    (hanc_out : ∀ i : Fin m, ∀ b : Fin j, anc i ≠ outW b)
    (pat : BitVec m) (val : BitVec j) :
    (mintermSLP hm inW anc outW hdisj hanc_inj hanc_out pat val).length ≤ 4 * m + j := by
  unfold mintermSLP
  simp only [List.length_append, List.length_reverse]
  have h1 := mintermComputeSLP_length_le hm inW anc hdisj hanc_inj pat
  have h2 := mintermCopySLP_length_le hm anc outW hanc_out val
  omega

/-! ## 3. Exact Semantics of `mintermComputeSLP` and `mintermSLP` -/

/-- A gate `g` commutes with toggling `t` if `g` neither reads nor writes `t`. -/
private lemma evalBoolGate_toggle_comm {n : ℕ} (g : BoolGate n) (t : Fin n) (v : BitVec n)
    (hnot : match g with
      | .not x => x ≠ t
      | .xor c x _ => c ≠ t ∧ x ≠ t
      | .andXor c₁ c₂ x _ _ _ => c₁ ≠ t ∧ c₂ ≠ t ∧ x ≠ t) :
    evalBoolGate g (toggleBit v t.val) = toggleBit (evalBoolGate g v) t.val := by
  cases g with
  | not x =>
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [evalBoolGate, getLsbD_toggleBit_eq _ _ i hi]
    by_cases hix : i = x.val <;> by_cases hit : i = t.val <;> simp_all [Fin.ext_iff]
  | xor c x hne =>
    rcases hnot with ⟨hct, hxt⟩
    have hc : (toggleBit v t.val).getLsbD c.val = v.getLsbD c.val := by
      rw [getLsbD_toggleBit_eq v t c.val c.isLt, if_neg (fun h => hct (Fin.ext h))]
    simp only [evalBoolGate, hc]
    split_ifs
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [getLsbD_toggleBit_eq _ _ i hi]
      by_cases hix : i = x.val <;> by_cases hit : i = t.val <;> simp_all [Fin.ext_iff]
    · rfl
  | andXor c₁ c₂ x h12 h1t h2t =>
    rcases hnot with ⟨hc1, hc2, hxt⟩
    have h1 : (toggleBit v t.val).getLsbD c₁.val = v.getLsbD c₁.val := by
      rw [getLsbD_toggleBit_eq v t c₁.val c₁.isLt, if_neg (fun h => hc1 (Fin.ext h))]
    have h2 : (toggleBit v t.val).getLsbD c₂.val = v.getLsbD c₂.val := by
      rw [getLsbD_toggleBit_eq v t c₂.val c₂.isLt, if_neg (fun h => hc2 (Fin.ext h))]
    simp only [evalBoolGate, h1, h2]
    split_ifs
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [getLsbD_toggleBit_eq _ _ i hi]
      by_cases hix : i = x.val <;> by_cases hit : i = t.val <;> simp_all [Fin.ext_iff]
    · rfl

private lemma evalBoolSLP_toggle_comm {n : ℕ} (prog : List (BoolGate n)) (t : Fin n) (v : BitVec n)
    (hnot : ∀ g ∈ prog, match g with
      | .not x => x ≠ t
      | .xor c x _ => c ≠ t ∧ x ≠ t
      | .andXor c₁ c₂ x _ _ _ => c₁ ≠ t ∧ c₂ ≠ t ∧ x ≠ t) :
    evalBoolSLP prog (toggleBit v t.val) = toggleBit (evalBoolSLP prog v) t.val := by
  induction prog generalizing v with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalBoolSLP]
    rw [evalBoolGate_toggle_comm g t v (hnot g List.mem_cons_self)]
    exact ih (evalBoolGate g v) (fun g' hg' => hnot g' (List.mem_cons_of_mem g hg'))

private lemma evalBoolSLP_xorOutWires_comm {n j : ℕ} (prog : List (BoolGate n))
    (outW : Fin j → Fin n) (val : BitVec j) (v : BitVec n)
    (hnot : ∀ b : Fin j, ∀ g ∈ prog, match g with
      | .not x => x ≠ outW b
      | .xor c x _ => c ≠ outW b ∧ x ≠ outW b
      | .andXor c₁ c₂ x _ _ _ => c₁ ≠ outW b ∧ c₂ ≠ outW b ∧ x ≠ outW b) :
    evalBoolSLP prog (xorOutWires outW val v) = xorOutWires outW val (evalBoolSLP prog v) := by
  unfold xorOutWires
  have hgen : ∀ (l : List (Fin j)) (acc : BitVec n),
      evalBoolSLP prog (l.foldl (fun a b => if val.getLsbD b.val then toggleBit a (outW b).val else a) acc) =
      l.foldl (fun a b => if val.getLsbD b.val then toggleBit a (outW b).val else a) (evalBoolSLP prog acc) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons b rest ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hb : val.getLsbD b.val = true
      · rw [if_pos hb, if_pos hb, ih, evalBoolSLP_toggle_comm prog (outW b) acc (hnot b)]
      · rw [if_neg hb, if_neg hb, ih]
  exact hgen (List.finRange j) v

private lemma evalBoolSLP_mintermCopy {n m j : ℕ} (hm : 0 < m)
    (anc : Fin m → Fin n) (outW : Fin j → Fin n)
    (hanc_out : ∀ i : Fin m, ∀ b : Fin j, anc i ≠ outW b)
    (val : BitVec j) (v : BitVec n) :
    evalBoolSLP (mintermCopySLP hm anc outW hanc_out val) v =
      if v.getLsbD (anc ⟨m - 1, by omega⟩).val then xorOutWires outW val v else v := by
  unfold mintermCopySLP xorOutWires
  have hgen : ∀ (l : List (Fin j)) (acc : BitVec n),
      evalBoolSLP (l.filterMap fun b =>
        if val.getLsbD b.val then
          some (BoolGate.xor (anc ⟨m - 1, by omega⟩) (outW b) (hanc_out _ b))
        else none) acc =
      if acc.getLsbD (anc ⟨m - 1, by omega⟩).val then
        l.foldl (fun a b => if val.getLsbD b.val then toggleBit a (outW b).val else a) acc
      else acc := by
    intro l
    induction l with
    | nil => intro acc; simp [evalBoolSLP]
    | cons b rest ih =>
      intro acc
      simp only [List.filterMap_cons, List.foldl_cons]
      by_cases hb : val.getLsbD b.val = true
      · simp only [hb, ↓reduceIte, evalBoolSLP, evalBoolGate]
        by_cases hc : acc.getLsbD (anc ⟨m - 1, by omega⟩).val = true
        · rw [if_pos hc, if_pos hc]
          have hc' : (toggleBit acc (outW b).val).getLsbD (anc ⟨m - 1, by omega⟩).val = true := by
            rw [getLsbD_toggleBit_eq acc (outW b) _ (anc ⟨m - 1, by omega⟩).isLt,
              if_neg (fun h => hanc_out ⟨m - 1, by omega⟩ b (Fin.ext h))]
            exact hc
          rw [ih (toggleBit acc (outW b).val), if_pos hc']
        · rw [if_neg hc, if_neg hc, ih acc, if_neg hc]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ih acc
  exact hgen (List.finRange j) v

private lemma flipZeroPatSLP_getLsbD_iff {n m : ℕ} (inW : Fin m → Fin n)
    (hin_inj : Function.Injective inW) (pat : BitVec m) (v : BitVec n) (k : Fin n) :
    (evalBoolSLP (flipZeroPatSLP inW pat) v).getLsbD k.val =
      if ∃ i : Fin m, inW i = k ∧ pat.getLsbD i.val = false then !v.getLsbD k.val else v.getLsbD k.val := by
  unfold flipZeroPatSLP
  have hgen : ∀ (l : List (Fin m)) (hl : l.Nodup) (acc : BitVec n),
      (evalBoolSLP (l.filterMap fun i =>
        if pat.getLsbD i.val then none else some (BoolGate.not (inW i))) acc).getLsbD k.val =
      if ∃ i ∈ l, inW i = k ∧ pat.getLsbD i.val = false then !acc.getLsbD k.val else acc.getLsbD k.val := by
    intro l
    induction l with
    | nil => intro _ acc; simp [evalBoolSLP]
    | cons i rest ih =>
      intro hl acc
      rw [List.nodup_cons] at hl
      simp only [List.filterMap_cons]
      by_cases hp : pat.getLsbD i.val = true
      · simp only [hp, ↓reduceIte]
        rw [ih hl.2 acc]
        have hiff : (∃ j ∈ rest, inW j = k ∧ pat.getLsbD j.val = false) ↔
            (∃ j ∈ i :: rest, inW j = k ∧ pat.getLsbD j.val = false) := by
          constructor
          · rintro ⟨j, hj, h1, h2⟩; exact ⟨j, List.mem_cons_of_mem _ hj, h1, h2⟩
          · rintro ⟨j, hj, h1, h2⟩
            rcases List.mem_cons.mp hj with rfl | hj
            · rw [hp] at h2; simp at h2
            · exact ⟨j, hj, h1, h2⟩
        by_cases hex : ∃ j ∈ rest, inW j = k ∧ pat.getLsbD j.val = false
        · rw [if_pos hex, if_pos (hiff.mp hex)]
        · rw [if_neg hex, if_neg (fun h => hex (hiff.mpr h))]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, evalBoolSLP, evalBoolGate]
        rw [ih hl.2 (toggleBit acc (inW i).val)]
        by_cases hik : inW i = k
        · have hno : ¬∃ j ∈ rest, inW j = k ∧ pat.getLsbD j.val = false := by
            rintro ⟨j, hj, hjk, _⟩
            exact hl.1 (by rwa [hin_inj (hik.trans hjk.symm)])
          have hyes : ∃ j ∈ i :: rest, inW j = k ∧ pat.getLsbD j.val = false :=
            ⟨i, List.mem_cons_self, hik, Bool.eq_false_iff.mpr hp⟩
          rw [if_neg hno, if_pos hyes, getLsbD_toggleBit_eq acc (inW i) k.val k.isLt,
            if_pos (by rw [hik])]
        · have hiff : (∃ j ∈ rest, inW j = k ∧ pat.getLsbD j.val = false) ↔
              (∃ j ∈ i :: rest, inW j = k ∧ pat.getLsbD j.val = false) := by
            constructor
            · rintro ⟨j, hj, h1, h2⟩; exact ⟨j, List.mem_cons_of_mem _ hj, h1, h2⟩
            · rintro ⟨j, hj, h1, h2⟩
              rcases List.mem_cons.mp hj with rfl | hj
              · exact absurd h1 hik
              · exact ⟨j, hj, h1, h2⟩
          have hne : k.val ≠ (inW i).val := fun h => hik (Fin.ext h.symm)
          rw [getLsbD_toggleBit_eq acc (inW i) k.val k.isLt, if_neg hne]
          by_cases hex : ∃ j ∈ rest, inW j = k ∧ pat.getLsbD j.val = false
          · rw [if_pos hex, if_pos (hiff.mp hex)]
          · rw [if_neg hex, if_neg (fun h => hex (hiff.mpr h))]
  rw [hgen (List.finRange m) (List.nodup_finRange m) v]
  simp [List.mem_finRange]

private lemma mintermComputeSLP_anc_last {n m : ℕ} (hm : 0 < m)
    (inW anc : Fin m → Fin n)
    (hin_inj : Function.Injective inW)
    (hdisj : ∀ i j : Fin m, inW i ≠ anc j)
    (hanc_inj : Function.Injective anc)
    (pat : BitVec m) (v : BitVec n)
    (hanc0 : ∀ i : Fin m, v.getLsbD (anc i).val = false) :
    (evalBoolSLP (mintermComputeSLP hm inW anc hdisj hanc_inj pat) v).getLsbD (anc ⟨m - 1, by omega⟩).val =
      decide (readInWires inW v = pat) := by
  unfold mintermComputeSLP
  rw [evalBoolSLP_append]
  set v₁ := evalBoolSLP (flipZeroPatSLP inW pat) v
  have hv1_in : ∀ i : Fin m, v₁.getLsbD (inW i).val = (v.getLsbD (inW i).val == pat.getLsbD i.val) := by
    intro i
    have h := flipZeroPatSLP_getLsbD_iff inW hin_inj pat v (inW i)
    change v₁.getLsbD (inW i).val = _ at h
    rw [h]
    have hiff : (∃ j : Fin m, inW j = inW i ∧ pat.getLsbD j.val = false) ↔ pat.getLsbD i.val = false := by
      constructor
      · rintro ⟨j, hji, hjp⟩; rwa [hin_inj hji] at hjp
      · intro hp; exact ⟨i, rfl, hp⟩
    simp only [hiff]
    cases hv : v.getLsbD (inW i).val <;> cases hp : pat.getLsbD i.val <;> rfl
  have hv1_anc : ∀ i : Fin m, v₁.getLsbD (anc i).val = false := by
    intro i
    have h := flipZeroPatSLP_getLsbD_iff inW hin_inj pat v (anc i)
    change v₁.getLsbD (anc i).val = _ at h
    rw [h]
    have hno : ¬∃ j : Fin m, inW j = anc i ∧ pat.getLsbD j.val = false := by
      rintro ⟨j, hji, _⟩; exact hdisj j i hji
    rw [if_neg hno]; exact hanc0 i
  -- Track the running AND through `andLadderSLP`
  unfold andLadderSLP
  simp only [evalBoolSLP]
  set v₂ := evalBoolGate (BoolGate.xor (inW ⟨0, hm⟩) (anc ⟨0, hm⟩) (hdisj _ _)) v₁
  have hv2_in : ∀ i : Fin m, v₂.getLsbD (inW i).val = v₁.getLsbD (inW i).val := fun i => by
    simp only [v₂, evalBoolGate]
    split_ifs
    · rw [getLsbD_toggleBit_eq v₁ (anc ⟨0, hm⟩) _ (inW i).isLt, if_neg (fun h => hdisj i ⟨0, hm⟩ (Fin.ext h))]
    · rfl
  have hv2_anc0 : v₂.getLsbD (anc ⟨0, hm⟩).val = v₁.getLsbD (inW ⟨0, hm⟩).val := by
    simp only [v₂, evalBoolGate]
    by_cases h0 : v₁.getLsbD (inW ⟨0, hm⟩).val = true
    · rw [if_pos h0, getLsbD_toggleBit_eq v₁ (anc ⟨0, hm⟩) _ (anc ⟨0, hm⟩).isLt, if_pos rfl, hv1_anc ⟨0, hm⟩, h0]; rfl
    · rw [if_neg h0, hv1_anc ⟨0, hm⟩]; exact (Bool.eq_false_iff.mpr h0).symm
  have hv2_anc_gt : ∀ j : Fin m, 0 < j.val → v₂.getLsbD (anc j).val = false := fun j hj => by
    simp only [v₂, evalBoolGate]
    split_ifs
    · rw [getLsbD_toggleBit_eq v₁ (anc ⟨0, hm⟩) _ (anc j).isLt,
        if_neg (fun h => by have := hanc_inj (Fin.ext h); simp [Fin.ext_iff] at this; omega)]
      exact hv1_anc j
    · exact hv1_anc j
  -- Induction on prefix length `t ≤ m - 1`
  have hladder : ∀ t (ht : t ≤ m - 1),
      let st := evalBoolSLP (((List.finRange (m - 1)).take t).map fun (k : Fin (m - 1)) =>
        BoolGate.andXor (anc ⟨k.val, by omega⟩) (inW ⟨k.val + 1, by omega⟩) (anc ⟨k.val + 1, by omega⟩)
          (Ne.symm (hdisj _ _))
          (fun h => by have := hanc_inj h; simp [Fin.ext_iff] at this)
          (hdisj _ _)) v₂
      (∀ i : Fin m, st.getLsbD (inW i).val = v₁.getLsbD (inW i).val) ∧
      (∀ j : Fin m, t < j.val → st.getLsbD (anc j).val = false) ∧
      st.getLsbD (anc ⟨t, by omega⟩).val =
        decide (∀ i : Fin m, i.val ≤ t → v.getLsbD (inW i).val = pat.getLsbD i.val) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨hv2_in, hv2_anc_gt, ?_⟩
      simp only [List.take_zero, List.map_nil, evalBoolSLP]
      rw [hv2_anc0, hv1_in ⟨0, hm⟩]
      by_cases h0 : v.getLsbD (inW ⟨0, hm⟩).val = pat.getLsbD 0
      · have hall : ∀ i : Fin m, i.val ≤ 0 → v.getLsbD (inW i).val = pat.getLsbD i.val := fun i hi => by
          have hi0 : i = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
          subst hi0; exact h0
        rw [decide_eq_true hall, h0]; simp
      · have hnot : ¬∀ i : Fin m, i.val ≤ 0 → v.getLsbD (inW i).val = pat.getLsbD i.val :=
          fun h => h0 (h ⟨0, hm⟩ le_rfl)
        rw [decide_eq_false hnot]
        exact beq_false_of_ne h0
    | succ t ih =>
      intro ht
      obtain ⟨hin_prev, hgt_prev, hcur_prev⟩ := ih (Nat.le_of_succ_le ht)
      have htake : (List.finRange (m - 1)).take (t + 1) =
          (List.finRange (m - 1)).take t ++ [⟨t, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; omega)]
        simp
      dsimp only
      rw [htake, List.map_append, List.map_singleton, evalBoolSLP_append, evalBoolSLP, evalBoolSLP]
      set st := evalBoolSLP (((List.finRange (m - 1)).take t).map fun (k : Fin (m - 1)) =>
        BoolGate.andXor (anc ⟨k.val, by omega⟩) (inW ⟨k.val + 1, by omega⟩) (anc ⟨k.val + 1, by omega⟩)
          (Ne.symm (hdisj _ _))
          (fun h => by have := hanc_inj h; simp [Fin.ext_iff] at this)
          (hdisj _ _)) v₂
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [evalBoolGate]
        split_ifs
        · rw [getLsbD_toggleBit_eq st (anc ⟨t + 1, by omega⟩) _ (inW i).isLt, if_neg (fun h => hdisj i _ (Fin.ext h))]
          exact hin_prev i
        · exact hin_prev i
      · intro j hj
        simp only [evalBoolGate]
        split_ifs
        · rw [getLsbD_toggleBit_eq st (anc ⟨t + 1, by omega⟩) _ (anc j).isLt,
            if_neg (fun h => by have := hanc_inj (Fin.ext h); simp [Fin.ext_iff] at this; omega)]
          exact hgt_prev j (Nat.lt_of_succ_lt hj)
        · exact hgt_prev j (Nat.lt_of_succ_lt hj)
      · simp only [evalBoolGate]
        have hzero : st.getLsbD (anc ⟨t + 1, by omega⟩).val = false := hgt_prev ⟨t + 1, by omega⟩ (Nat.lt_succ_self t)
        have h1 := hcur_prev
        have h2 : st.getLsbD (inW ⟨t + 1, by omega⟩).val =
            (v.getLsbD (inW ⟨t + 1, by omega⟩).val == pat.getLsbD (t + 1)) := by
          rw [hin_prev ⟨t + 1, by omega⟩, hv1_in ⟨t + 1, by omega⟩]
        rw [h1, h2]
        by_cases hall : ∀ i : Fin m, i.val ≤ t → v.getLsbD (inW i).val = pat.getLsbD i.val
        · by_cases hnext : v.getLsbD (inW ⟨t + 1, by omega⟩).val = pat.getLsbD (t + 1)
          · have hcond : (decide (∀ i : Fin m, i.val ≤ t → v.getLsbD (inW i).val = pat.getLsbD i.val) &&
                (v.getLsbD (inW ⟨t + 1, by omega⟩).val == pat.getLsbD (t + 1))) = true := by
              rw [decide_eq_true hall, hnext]; simp
            rw [ite_eq_left hcond, getLsbD_toggleBit_eq st (anc ⟨t + 1, by omega⟩) _ (anc ⟨t + 1, by omega⟩).isLt,
              ite_eq_left rfl, hzero]
            change true = _
            symm; rw [decide_eq_true_iff]
            intro i hi
            by_cases hit : i.val ≤ t
            · exact hall i hit
            · have hi1 : i = ⟨t + 1, by have := i.isLt; omega⟩ := by
                apply Fin.ext; dsimp only; omega
              rw [hi1]; exact hnext
          · have hcond : ¬((decide (∀ i : Fin m, i.val ≤ t → v.getLsbD (inW i).val = pat.getLsbD i.val) &&
                (v.getLsbD (inW ⟨t + 1, by omega⟩).val == pat.getLsbD (t + 1))) = true) := by
              rw [decide_eq_true hall, beq_false_of_ne hnext]; simp
            rw [ite_eq_right hcond, hzero]
            symm; rw [decide_eq_false_iff_not]
            intro h; exact hnext (h ⟨t + 1, by omega⟩ le_rfl)
        · have hcond : ¬((decide (∀ i : Fin m, i.val ≤ t → v.getLsbD (inW i).val = pat.getLsbD i.val) &&
              (v.getLsbD (inW ⟨t + 1, by omega⟩).val == pat.getLsbD (t + 1))) = true) := by
            rw [decide_eq_false hall]; simp
          rw [ite_eq_right hcond, hzero]
          symm; rw [decide_eq_false_iff_not]
          intro h; exact hall (fun i hi => h i (Nat.le_succ_of_le hi))
  have hfull := (hladder (m - 1) le_rfl).2.2
  have htake_all : (List.finRange (m - 1)).take (m - 1) = List.finRange (m - 1) := by
    rw [List.take_of_length_le]; simp
  rw [htake_all] at hfull
  rw [hfull]
  congr 1; apply propext
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_readInWires inW v i hi]
    exact h ⟨i, hi⟩ (by omega)
  · intro h i _
    rw [← h, getLsbD_readInWires inW v i.val i.isLt]

/-- Exact action of `mintermSLP`: XORs `val` into `outW` iff `readInWires inW v = pat`,
leaving all other wires (`inW`, `anc`, etc.) completely unchanged! -/
theorem evalBoolSLP_mintermSLP {n m j : ℕ} (hm : 0 < m)
    (inW anc : Fin m → Fin n) (outW : Fin j → Fin n)
    (hin_inj : Function.Injective inW)
    (hdisj : ∀ i k : Fin m, inW i ≠ anc k)
    (hanc_inj : Function.Injective anc)
    (hin_out : ∀ i : Fin m, ∀ b : Fin j, inW i ≠ outW b)
    (hanc_out : ∀ i : Fin m, ∀ b : Fin j, anc i ≠ outW b)
    (pat : BitVec m) (val : BitVec j) (v : BitVec n)
    (hanc0 : ∀ i : Fin m, v.getLsbD (anc i).val = false) :
    evalBoolSLP (mintermSLP hm inW anc outW hdisj hanc_inj hanc_out pat val) v =
      if readInWires inW v = pat then xorOutWires outW val v else v := by
  unfold mintermSLP
  rw [evalBoolSLP_append, evalBoolSLP_append, evalBoolSLP_mintermCopy,
    mintermComputeSLP_anc_last hm inW anc hin_inj hdisj hanc_inj pat v hanc0]
  have hnot_out : ∀ b : Fin j, ∀ g ∈ (mintermComputeSLP hm inW anc hdisj hanc_inj pat).reverse,
      match g with
      | .not x => x ≠ outW b
      | .xor c x _ => c ≠ outW b ∧ x ≠ outW b
      | .andXor c₁ c₂ x _ _ _ => c₁ ≠ outW b ∧ c₂ ≠ outW b ∧ x ≠ outW b := by
    intro b g hg
    rw [List.mem_reverse] at hg
    unfold mintermComputeSLP at hg
    rw [List.mem_append] at hg
    rcases hg with hg1 | hg2
    · unfold flipZeroPatSLP at hg1
      rw [List.mem_filterMap] at hg1
      rcases hg1 with ⟨i, _, hi⟩
      split_ifs at hi
      injection hi with hEq; subst hEq
      exact hin_out i b
    · unfold andLadderSLP at hg2
      rcases List.mem_cons.mp hg2 with rfl | hg2
      · exact ⟨hin_out _ b, hanc_out _ b⟩
      · rw [List.mem_map] at hg2
        rcases hg2 with ⟨k, _, rfl⟩
        exact ⟨hanc_out _ b, hin_out _ b, hanc_out _ b⟩
  by_cases hpat : readInWires inW v = pat
  · simp only [hpat, decide_true, ↓reduceIte]
    rw [evalBoolSLP_xorOutWires_comm _ outW val _ hnot_out, evalBoolSLP_reverse_self]
  · simp only [hpat, decide_false, Bool.false_eq_true, ↓reduceIte, evalBoolSLP_reverse_self]

/-! ## 4. Full Truth-Table `BoolSLP` & `AngleSLPSpec` Discharge -/

/-- Full reversible truth-table `BoolSLP` computing `f : BitVec m → BitVec j` into `outW`. -/
@[expose] def truthTableSLP {n m j : ℕ} (hm : 0 < m)
    (inW anc : Fin m → Fin n) (outW : Fin j → Fin n)
    (hdisj : ∀ i k : Fin m, inW i ≠ anc k)
    (hanc_inj : Function.Injective anc)
    (hanc_out : ∀ i : Fin m, ∀ b : Fin j, anc i ≠ outW b)
    (f : BitVec m → BitVec j) : List (BoolGate n) :=
  ((List.finRange (2 ^ m)).map fun idx =>
    mintermSLP hm inW anc outW hdisj hanc_inj hanc_out (BitVec.ofNat m idx.val) (f (BitVec.ofNat m idx.val))).flatten

theorem truthTableSLP_length_le {n m j : ℕ} (hm : 0 < m)
    (inW anc : Fin m → Fin n) (outW : Fin j → Fin n)
    (hdisj : ∀ i k : Fin m, inW i ≠ anc k)
    (hanc_inj : Function.Injective anc)
    (hanc_out : ∀ i : Fin m, ∀ b : Fin j, anc i ≠ outW b)
    (f : BitVec m → BitVec j) :
    (truthTableSLP hm inW anc outW hdisj hanc_inj hanc_out f).length ≤ 2 ^ m * (4 * m + j) := by
  unfold truthTableSLP
  rw [List.length_flatten, List.map_map]
  have hle : ∀ l : List (Fin (2 ^ m)),
      (l.map fun idx => (mintermSLP hm inW anc outW hdisj hanc_inj hanc_out
        (BitVec.ofNat m idx.val) (f (BitVec.ofNat m idx.val))).length).sum ≤ l.length * (4 * m + j) := by
    intro l; induction l with
    | nil => simp
    | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := mintermSLP_length_le hm inW anc outW hdisj hanc_inj hanc_out
        (BitVec.ofNat m x.val) (f (BitVec.ofNat m x.val))
      nlinarith
  have h := hle (List.finRange (2 ^ m))
  rw [List.length_finRange] at h
  exact h

private lemma getLsbD_xorOutWires_ne {n j : ℕ} (outW : Fin j → Fin n) (val : BitVec j)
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
      · rw [getLsbD_toggleBit_eq acc (outW b) k.val k.isLt,
          if_neg (fun h => hne b (Fin.ext h.symm))]
      · rfl
  exact hgen (List.finRange j) v

private lemma getLsbD_xorOutWires_at {n j : ℕ} (outW : Fin j → Fin n)
    (hout_inj : Function.Injective outW) (val : BitVec j) (v : BitVec n) (b : Fin j)
    (hv0 : v.getLsbD (outW b).val = false) :
    (xorOutWires outW val v).getLsbD (outW b).val = val.getLsbD b.val := by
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
        rw [if_neg (fun h => hl.1 h.1)]
        by_cases hvb : val.getLsbD c.val = true
        · rw [if_pos hvb, if_pos ⟨List.mem_cons_self, hvb⟩,
            getLsbD_toggleBit_eq acc (outW c) (outW c).val (outW c).isLt, if_pos rfl]
        · rw [if_neg hvb, if_neg (fun h => hvb h.2)]
      · have hne : (outW b).val ≠ (outW c).val := fun h => hcb (hout_inj (Fin.ext h.symm))
        have hbit : (if val.getLsbD c.val = true then toggleBit acc (outW c).val else acc).getLsbD (outW b).val =
            acc.getLsbD (outW b).val := by
          split_ifs
          · rw [getLsbD_toggleBit_eq acc (outW c) (outW b).val (outW b).isLt, if_neg hne]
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
        · rw [if_pos hex, if_pos (hiff.mp hex)]
        · rw [if_neg hex, if_neg (fun h => hex (hiff.mpr h))]
  rw [hgen (List.finRange j) (List.nodup_finRange j) v, hv0]
  cases hvb : val.getLsbD b.val <;> simp [List.mem_finRange]

/-- Exact action of `truthTableSLP`: XORs `f (readInWires inW v)` into `outW`,
leaving all other wires unchanged! -/
theorem evalBoolSLP_truthTableSLP {n m j : ℕ} (hm : 0 < m)
    (inW anc : Fin m → Fin n) (outW : Fin j → Fin n)
    (hin_inj : Function.Injective inW)
    (hdisj : ∀ i k : Fin m, inW i ≠ anc k)
    (hanc_inj : Function.Injective anc)
    (hin_out : ∀ i : Fin m, ∀ b : Fin j, inW i ≠ outW b)
    (hanc_out : ∀ i : Fin m, ∀ b : Fin j, anc i ≠ outW b)
    (f : BitVec m → BitVec j) (v : BitVec n)
    (hanc0 : ∀ i : Fin m, v.getLsbD (anc i).val = false) :
    evalBoolSLP (truthTableSLP hm inW anc outW hdisj hanc_inj hanc_out f) v =
      xorOutWires outW (f (readInWires inW v)) v := by
  unfold truthTableSLP
  have hgen : ∀ (l : List (Fin (2 ^ m))) (hl : l.Nodup) (acc : BitVec n),
      readInWires inW acc = readInWires inW v →
      (∀ i : Fin m, acc.getLsbD (anc i).val = false) →
      evalBoolSLP ((l.map fun idx =>
        mintermSLP hm inW anc outW hdisj hanc_inj hanc_out (BitVec.ofNat m idx.val) (f (BitVec.ofNat m idx.val))).flatten) acc =
      if ∃ idx ∈ l, BitVec.ofNat m idx.val = readInWires inW v then
        xorOutWires outW (f (readInWires inW v)) acc
      else acc := by
    intro l; induction l with
    | nil => intro _ acc _ _; simp [evalBoolSLP]
    | cons idx rest ih =>
      intro hl acc hread hanc_acc
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.flatten_cons, evalBoolSLP_append]
      rw [evalBoolSLP_mintermSLP hm inW anc outW hin_inj hdisj hanc_inj hin_out hanc_out
        (BitVec.ofNat m idx.val) (f (BitVec.ofNat m idx.val)) acc hanc_acc, hread]
      by_cases hmatch : readInWires inW v = BitVec.ofNat m idx.val
      · rw [if_pos hmatch]
        have hread' : readInWires inW (xorOutWires outW (f (BitVec.ofNat m idx.val)) acc) = readInWires inW v := by
          rw [← hread]; apply BitVec.eq_of_getLsbD_eq; intro i hi
          rw [getLsbD_readInWires inW _ i hi, getLsbD_readInWires inW _ i hi]
          exact getLsbD_xorOutWires_ne outW _ acc (inW ⟨i, hi⟩) (fun b => (hin_out ⟨i, hi⟩ b).symm)
        have hanc' : ∀ i : Fin m, (xorOutWires outW (f (BitVec.ofNat m idx.val)) acc).getLsbD (anc i).val = false := fun i => by
          rw [getLsbD_xorOutWires_ne outW _ acc (anc i) (fun b => (hanc_out i b).symm)]
          exact hanc_acc i
        rw [ih hl.2 _ hread' hanc']
        have hno : ¬∃ jdx ∈ rest, BitVec.ofNat m jdx.val = readInWires inW v := by
          rintro ⟨jdx, hj, hjeq⟩
          have hval : jdx.val = idx.val := by
            have := congrArg BitVec.toNat (hjeq.trans hmatch)
            simp [BitVec.toNat_ofNat] at this
            omega
          exact hl.1 (Fin.ext hval ▸ hj)
        rw [if_neg hno, if_pos ⟨idx, List.mem_cons_self, hmatch.symm⟩, ← hmatch]
      · rw [if_neg hmatch, ih hl.2 acc hread hanc_acc]
        have hiff : (∃ jdx ∈ rest, BitVec.ofNat m jdx.val = readInWires inW v) ↔
            (∃ jdx ∈ idx :: rest, BitVec.ofNat m jdx.val = readInWires inW v) := by
          constructor
          · rintro ⟨jdx, hj, heq⟩; exact ⟨jdx, List.mem_cons_of_mem _ hj, heq⟩
          · rintro ⟨jdx, hj, heq⟩
            rcases List.mem_cons.mp hj with rfl | hj
            · exact absurd heq.symm hmatch
            · exact ⟨jdx, hj, heq⟩
        by_cases hex : ∃ jdx ∈ rest, BitVec.ofNat m jdx.val = readInWires inW v
        · rw [if_pos hex, if_pos (hiff.mp hex)]
        · rw [if_neg hex, if_neg (fun h => hex (hiff.mpr h))]
  rw [hgen (List.finRange (2 ^ m)) (List.nodup_finRange _) v rfl hanc0]
  have hyes : ∃ idx ∈ List.finRange (2 ^ m), BitVec.ofNat m idx.val = readInWires inW v := by
    refine ⟨⟨(readInWires inW v).toNat, (readInWires inW v).isLt⟩, List.mem_finRange _, ?_⟩
    exact BitVec.eq_of_toNat_eq (by simp)
  rw [ite_eq_left hyes]

/-- Directly discharges `AngleSLPSpec` for `truthTableSLP` whenever `targ` is disjoint from `inW`,
`anc`, and `outW` and `anc` is initialized to `0`! -/
theorem truthTableSLP_angleSLPSpec_of_anc0 {n m j : ℕ} (hm : 0 < m)
    (inW anc : Fin m → Fin n) (outW : Fin j → Fin n) (targ : Fin n)
    (hin_inj : Function.Injective inW)
    (hdisj : ∀ i k : Fin m, inW i ≠ anc k)
    (hanc_inj : Function.Injective anc)
    (hout_inj : Function.Injective outW)
    (hin_out : ∀ i : Fin m, ∀ b : Fin j, inW i ≠ outW b)
    (hanc_out : ∀ i : Fin m, ∀ b : Fin j, anc i ≠ outW b)
    (hin_targ : ∀ i : Fin m, inW i ≠ targ)
    (hout_targ : ∀ b : Fin j, outW b ≠ targ)
    (f : BitVec m → BitVec j) (v : BitVec n)
    (hanc0 : ∀ i : Fin m, v.getLsbD (anc i).val = false)
    (hout0 : ∀ b : Fin j, v.getLsbD (outW b).val = false) :
    angleRegVal outW (evalBoolSLP (truthTableSLP hm inW anc outW hdisj hanc_inj hanc_out f) v) =
      (f (readInWires inW v)).toNat ∧
    (evalBoolSLP (truthTableSLP hm inW anc outW hdisj hanc_inj hanc_out f) v).getLsbD targ.val =
      v.getLsbD targ.val := by
  rw [evalBoolSLP_truthTableSLP hm inW anc outW hin_inj hdisj hanc_inj hin_out hanc_out f v hanc0]
  refine ⟨?_, getLsbD_xorOutWires_ne outW _ v targ hout_targ⟩
  unfold angleRegVal
  have hbits : ∀ b : Fin j, (xorOutWires outW (f (readInWires inW v)) v).getLsbD (outW b).val =
      (f (readInWires inW v)).getLsbD b.val := fun b =>
    getLsbD_xorOutWires_at outW hout_inj (f (readInWires inW v)) v b (hout0 b)
  simp only [hbits]
  -- `∑ b : Fin j, if x.getLsbD b.val then 2^b.val else 0 = x.toNat`
  set x := f (readInWires inW v)
  have hsum : ∀ (k : ℕ) (hk : k ≤ j),
      (∑ b ∈ Finset.univ.filter (fun b : Fin j => b.val < k),
        if x.getLsbD b.val then 2 ^ b.val else 0) = x.toNat % 2 ^ k := by
    intro k; induction k with
    | zero => intro _; simp [Nat.mod_one]
    | succ k ih =>
      intro hk
      have hsplit : Finset.univ.filter (fun b : Fin j => b.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun b : Fin j => b.val < k)) := by
        ext b; simp [Fin.ext_iff]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih (Nat.le_of_succ_le hk)]
      have hbit : x.getLsbD k = x.toNat.testBit k := rfl
      rw [hbit, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      have hmod2 : x.toNat / 2 ^ k % 2 = 0 ∨ x.toNat / 2 ^ k % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases hmod2 with h0 | h1
      · simp [h0]
      · simp [h1]; ring
  have hfull := hsum j le_rfl
  have hall : Finset.univ.filter (fun b : Fin j => b.val < j) = Finset.univ := by
    ext b; simp
  rw [hall, Nat.mod_eq_of_lt x.isLt] at hfull
  exact hfull

end QL.MLKEMn256

end
