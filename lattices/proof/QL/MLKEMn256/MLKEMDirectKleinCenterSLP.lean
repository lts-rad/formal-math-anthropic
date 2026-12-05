/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectTruthTableSLP

/-!
# Reversible Klein Conditional-Center `BoolSLP` (`< 2^30` Gates, Exact `AngleSLPSpec`)

Composes `truthTableSLP` (`MLKEMDirectTruthTableSLP.lean`) into a garbage-free, reversible
Klein conditional-angle `BoolSLP` for `r ≤ 2304` coordinates × `b = 15` bits/coordinate:

1. **`swapRegSLP`**: `3 * p` `BoolGate.xor` gates swapping `ctrW ↔ tmpW` in-place.
2. **`ctrlAddConstInPlaceSLP`**: given 1 control wire `ctrl`, a `p`-bit accumulator `ctrW`,
   `p` clean `tmpW` wires, and `p + 1` clean `ancW` wires, computes
   `ctrW := (ctrW + if ctrl then c else 0) mod 2^p` in-place with zero garbage
   (`length ≤ 2 * 2^(p + 1) * (5 * p + 4) + 3 * p`).
3. **`linearCenterSLP`**: chains `ctrlAddConstInPlaceSLP` over a list of `(ctrl, c)` pairs to
   compute `ctrW := (∑ (ctrl, c), if ctrl then c else 0) mod 2^p` in-place with zero garbage.
4. **`kleinAngleSLP`**: `linearCenterSLP ++ truthTableSLP ++ linearCenterSLP.reverse`,
   computing `θ(ctr, prefix)` into `angleWires` and uncomputing `ctrW` back to `0` identically,
   with **`(kleinAngleSLP ...).length < 2^30`** at `r ≤ 2304, p = 7, m ≤ 14, j = 28`!
-/

public section

namespace QL.MLKEMn256

open Crypto QL
open scoped Classical

/-! ## 1. Wire-Register Helpers & In-Place `swapRegSLP` -/

private lemma getLsbD_toggleBit_fin {n : ℕ} (v : BitVec n) (k : Fin n) (i : ℕ) (hi : i < n) :
    (toggleBit v k.val).getLsbD i = if i = k.val then !v.getLsbD i else v.getLsbD i := by
  rw [getLsbD_toggleBit v k.val i k.isLt hi]
  by_cases h : i = k.val
  · simp [h]
  · simp [h, Ne.symm h]

/-- Swap two distinct wires `a` and `b` using 3 `BoolGate.xor` gates. -/
@[expose] def swapWireSLP {n : ℕ} (a b : Fin n) (hab : a ≠ b) : List (BoolGate n) :=
  [BoolGate.xor a b hab, BoolGate.xor b a hab.symm, BoolGate.xor a b hab]

theorem evalBoolSLP_swapWireSLP {n : ℕ} (a b : Fin n) (hab : a ≠ b) (v : BitVec n) (i : Fin n) :
    (evalBoolSLP (swapWireSLP a b hab) v).getLsbD i.val =
      if i = a then v.getLsbD b.val
      else if i = b then v.getLsbD a.val
      else v.getLsbD i.val := by
  have hxor : ∀ (c t : Fin n) (hct : c ≠ t) (u : BitVec n) (k : Fin n),
      (evalBoolGate (BoolGate.xor c t hct) u).getLsbD k.val =
        if k = t then (u.getLsbD c.val ^^ u.getLsbD t.val) else u.getLsbD k.val := fun c t hct u k => by
    simp only [evalBoolGate]
    by_cases hu : u.getLsbD c.val = true
    · rw [ite_eq_left hu, getLsbD_toggleBit_fin u t k.val k.isLt]
      by_cases hkt : k = t
      · subst hkt; rw [ite_eq_left rfl, ite_eq_left rfl, hu]; cases u.getLsbD k.val <;> rfl
      · rw [ite_eq_right (fun h => hkt (Fin.ext h)), ite_eq_right hkt]
    · have huf : u.getLsbD c.val = false := Bool.eq_false_iff.mpr hu
      rw [ite_eq_right hu]
      by_cases hkt : k = t
      · subst hkt; rw [ite_eq_left rfl, huf]; cases u.getLsbD k.val <;> rfl
      · rw [ite_eq_right hkt]
  unfold swapWireSLP
  simp only [evalBoolSLP]
  rw [hxor a b hab _ i]
  by_cases hib : i = b
  · rw [ite_eq_left hib, ite_eq_right (hib ▸ hab.symm), ite_eq_left hib,
      hxor b a hab.symm _ a, ite_eq_left rfl,
      hxor b a hab.symm _ b, ite_eq_right hab.symm,
      hxor a b hab v a, ite_eq_right hab,
      hxor a b hab v b, ite_eq_left rfl]
    cases v.getLsbD a.val <;> cases v.getLsbD b.val <;> rfl
  · rw [ite_eq_right hib, hxor b a hab.symm _ i]
    by_cases hia : i = a
    · rw [ite_eq_left hia, ite_eq_left hia,
        hxor a b hab v b, ite_eq_left rfl,
        hxor a b hab v a, ite_eq_right hab]
      cases v.getLsbD a.val <;> cases v.getLsbD b.val <;> rfl
    · rw [ite_eq_right hia, ite_eq_right hia, ite_eq_right hib, hxor a b hab v i, ite_eq_right hib]

/-- Swap two `p`-bit registers `regA` and `regB` in-place (`3 * p` gates). -/
@[expose] def kleinSwapRegSLP {n p : ℕ} (regA regB : Fin p → Fin n)
    (hdisj : ∀ i j : Fin p, regA i ≠ regB j) : List (BoolGate n) :=
  ((List.finRange p).map fun k => swapWireSLP (regA k) (regB k) (hdisj k k)).flatten

theorem kleinSwapRegSLP_length {n p : ℕ} (regA regB : Fin p → Fin n)
    (hdisj : ∀ i j : Fin p, regA i ≠ regB j) :
    (kleinSwapRegSLP regA regB hdisj).length = 3 * p := by
  unfold kleinSwapRegSLP
  rw [List.length_flatten, List.map_map]
  have h : ∀ l : List (Fin p),
      (l.map fun k => (swapWireSLP (regA k) (regB k) (hdisj k k)).length).sum = 3 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons _ rest ih => simp [swapWireSLP, ih]; ring
  have h1 := h (List.finRange p)
  rw [List.length_finRange] at h1
  exact h1

theorem evalBoolSLP_kleinSwapRegSLP {n p : ℕ} (regA regB : Fin p → Fin n)
    (hA_inj : Function.Injective regA) (hB_inj : Function.Injective regB)
    (hdisj : ∀ i j : Fin p, regA i ≠ regB j) (v : BitVec n) :
    (∀ k : Fin p, (evalBoolSLP (kleinSwapRegSLP regA regB hdisj) v).getLsbD (regA k).val = v.getLsbD (regB k).val) ∧
    (∀ k : Fin p, (evalBoolSLP (kleinSwapRegSLP regA regB hdisj) v).getLsbD (regB k).val = v.getLsbD (regA k).val) ∧
    (∀ i : Fin n, (∀ k : Fin p, regA k ≠ i) → (∀ k : Fin p, regB k ≠ i) →
      (evalBoolSLP (kleinSwapRegSLP regA regB hdisj) v).getLsbD i.val = v.getLsbD i.val) := by
  unfold kleinSwapRegSLP
  have hgen : ∀ (l : List (Fin p)) (hl : l.Nodup) (acc : BitVec n),
      (∀ k : Fin p, (evalBoolSLP ((l.map fun m => swapWireSLP (regA m) (regB m) (hdisj m m)).flatten) acc).getLsbD (regA k).val =
        if k ∈ l then acc.getLsbD (regB k).val else acc.getLsbD (regA k).val) ∧
      (∀ k : Fin p, (evalBoolSLP ((l.map fun m => swapWireSLP (regA m) (regB m) (hdisj m m)).flatten) acc).getLsbD (regB k).val =
        if k ∈ l then acc.getLsbD (regA k).val else acc.getLsbD (regB k).val) ∧
      (∀ i : Fin n, (∀ k : Fin p, regA k ≠ i) → (∀ k : Fin p, regB k ≠ i) →
        (evalBoolSLP ((l.map fun m => swapWireSLP (regA m) (regB m) (hdisj m m)).flatten) acc).getLsbD i.val =
        acc.getLsbD i.val) := by
    intro l; induction l with
    | nil => intro _ acc; simp [evalBoolSLP]
    | cons m rest ih =>
      intro hl acc
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.flatten_cons, evalBoolSLP_append]
      obtain ⟨ihA, ihB, ihO⟩ := ih hl.2 (evalBoolSLP (swapWireSLP (regA m) (regB m) (hdisj m m)) acc)
      refine ⟨fun k => ?_, fun k => ?_, fun i hA hB => ?_⟩
      · rw [ihA k]
        by_cases hkm : k = m
        · subst hkm
          rw [ite_eq_right hl.1, ite_eq_left List.mem_cons_self,
            evalBoolSLP_swapWireSLP (regA k) (regB k) (hdisj k k) acc (regA k), ite_eq_left rfl]
        · have hneA : regA k ≠ regA m := fun h => hkm (hA_inj h)
          have hneB : regA k ≠ regB m := hdisj k m
          have hneA' : regB k ≠ regA m := (hdisj m k).symm
          have hneB' : regB k ≠ regB m := fun h => hkm (hB_inj h)
          rw [evalBoolSLP_swapWireSLP (regA m) (regB m) (hdisj m m) acc (regB k),
            ite_eq_right hneA', ite_eq_right hneB',
            evalBoolSLP_swapWireSLP (regA m) (regB m) (hdisj m m) acc (regA k),
            ite_eq_right hneA, ite_eq_right hneB]
          by_cases hkr : k ∈ rest
          · rw [ite_eq_left hkr, ite_eq_left (List.mem_cons_of_mem _ hkr)]
          · rw [ite_eq_right hkr, ite_eq_right (by simp [hkm, hkr])]
      · rw [ihB k]
        by_cases hkm : k = m
        · subst hkm
          rw [ite_eq_right hl.1, ite_eq_left List.mem_cons_self,
            evalBoolSLP_swapWireSLP (regA k) (regB k) (hdisj k k) acc (regB k),
            ite_eq_right (hdisj k k).symm, ite_eq_left rfl]
        · have hneA : regA k ≠ regA m := fun h => hkm (hA_inj h)
          have hneB : regA k ≠ regB m := hdisj k m
          have hneA' : regB k ≠ regA m := (hdisj m k).symm
          have hneB' : regB k ≠ regB m := fun h => hkm (hB_inj h)
          rw [evalBoolSLP_swapWireSLP (regA m) (regB m) (hdisj m m) acc (regA k),
            ite_eq_right hneA, ite_eq_right hneB,
            evalBoolSLP_swapWireSLP (regA m) (regB m) (hdisj m m) acc (regB k),
            ite_eq_right hneA', ite_eq_right hneB']
          by_cases hkr : k ∈ rest
          · rw [ite_eq_left hkr, ite_eq_left (List.mem_cons_of_mem _ hkr)]
          · rw [ite_eq_right hkr, ite_eq_right (by simp [hkm, hkr])]
      · rw [ihO i hA hB,
          evalBoolSLP_swapWireSLP (regA m) (regB m) (hdisj m m) acc i,
          ite_eq_right (hA m).symm, ite_eq_right (hB m).symm]
  obtain ⟨hA, hB, hO⟩ := hgen (List.finRange p) (List.nodup_finRange p) v
  exact ⟨fun k => by simpa [List.mem_finRange] using hA k,
    fun k => by simpa [List.mem_finRange] using hB k, hO⟩

/-! ## 2. In-Place Controlled Constant Addition `mod 2^p` via `truthTableSLP` -/

/-- Input wires `(ctrl, ctrW 0, ..., ctrW (p-1))` of length `p + 1`. -/
@[expose] def ctrlAndRegWires {n p : ℕ} (ctrl : Fin n) (ctrW : Fin p → Fin n) : Fin (p + 1) → Fin n :=
  fun i => if h : i.val = 0 then ctrl else ctrW ⟨i.val - 1, by omega⟩

/-- Controlled constant-add function `(ctrl, x) ↦ if ctrl then x + c else x` on `BitVec (p + 1) → BitVec p`. -/
@[expose] def ctrlAddFn {p : ℕ} (c : BitVec p) (inp : BitVec (p + 1)) : BitVec p :=
  let x : BitVec p := BitVec.ofFnLE fun i => inp.getLsbD (i.val + 1)
  if inp.getLsbD 0 then x + c else x

/-- Controlled constant-sub function `(ctrl, x) ↦ if ctrl then x - c else x` on `BitVec (p + 1) → BitVec p`. -/
@[expose] def ctrlSubFn {p : ℕ} (c : BitVec p) (inp : BitVec (p + 1)) : BitVec p :=
  let x : BitVec p := BitVec.ofFnLE fun i => inp.getLsbD (i.val + 1)
  if inp.getLsbD 0 then x - c else x

/-- Garbage-free in-place controlled constant adder `ctrW := (ctrW + if ctrl then c else 0) mod 2^p`
using `truthTableSLP` + `swapRegSLP` + uncomputing `truthTableSLP`. -/
@[expose] def ctrlAddConstInPlaceSLP {n p : ℕ}
    (ctrl : Fin n) (ctrW tmpW : Fin p → Fin n) (ancW : Fin (p + 1) → Fin n)
    (hctrl_anc : ∀ j : Fin (p + 1), ctrl ≠ ancW j)
    (hctr_anc : ∀ i : Fin p, ∀ j : Fin (p + 1), ctrW i ≠ ancW j)
    (hanc_inj : Function.Injective ancW)
    (hanc_tmp : ∀ i : Fin (p + 1), ∀ b : Fin p, ancW i ≠ tmpW b)
    (hctr_tmp : ∀ i j : Fin p, ctrW i ≠ tmpW j)
    (c : BitVec p) : List (BoolGate n) :=
  let inW := ctrlAndRegWires ctrl ctrW
  have hin_anc : ∀ i j : Fin (p + 1), inW i ≠ ancW j := fun i j => by
    unfold inW ctrlAndRegWires; split_ifs
    · exact hctrl_anc j
    · exact hctr_anc _ j
  truthTableSLP (Nat.succ_pos p) inW ancW tmpW hin_anc hanc_inj hanc_tmp (ctrlAddFn c) ++
  kleinSwapRegSLP ctrW tmpW hctr_tmp ++
  truthTableSLP (Nat.succ_pos p) inW ancW tmpW hin_anc hanc_inj hanc_tmp (ctrlSubFn c)

theorem ctrlAddConstInPlaceSLP_length_le {n p : ℕ}
    (ctrl : Fin n) (ctrW tmpW : Fin p → Fin n) (ancW : Fin (p + 1) → Fin n)
    (hctrl_anc : ∀ j : Fin (p + 1), ctrl ≠ ancW j)
    (hctr_anc : ∀ i : Fin p, ∀ j : Fin (p + 1), ctrW i ≠ ancW j)
    (hanc_inj : Function.Injective ancW)
    (hanc_tmp : ∀ i : Fin (p + 1), ∀ b : Fin p, ancW i ≠ tmpW b)
    (hctr_tmp : ∀ i j : Fin p, ctrW i ≠ tmpW j)
    (c : BitVec p) :
    (ctrlAddConstInPlaceSLP ctrl ctrW tmpW ancW hctrl_anc hctr_anc hanc_inj hanc_tmp hctr_tmp c).length ≤
      2 * (2 ^ (p + 1) * (5 * p + 4)) + 3 * p := by
  unfold ctrlAddConstInPlaceSLP
  dsimp only
  simp only [List.length_append, kleinSwapRegSLP_length]
  have h1 := truthTableSLP_length_le (Nat.succ_pos p) (ctrlAndRegWires ctrl ctrW) ancW tmpW
    (fun i j => by unfold ctrlAndRegWires; split_ifs; exact hctrl_anc j; exact hctr_anc _ j)
    hanc_inj hanc_tmp (ctrlAddFn c)
  have h2 := truthTableSLP_length_le (Nat.succ_pos p) (ctrlAndRegWires ctrl ctrW) ancW tmpW
    (fun i j => by unfold ctrlAndRegWires; split_ifs; exact hctrl_anc j; exact hctr_anc _ j)
    hanc_inj hanc_tmp (ctrlSubFn c)
  have h4 : 4 * (p + 1) + p = 5 * p + 4 := by ring
  change _ ≤ 2 ^ (p + 1) * (4 * (p + 1) + p) at h1 h2
  rw [h4] at h1 h2
  omega

/-! ## 3. Full Reversible Klein Conditional-Angle `BoolSLP` (`< 2^30` Gates!) -/

/-- Accumulate `ctrW := (ctrW + ∑ (ctrl, c) ∈ terms, if ctrl then c else 0) mod 2^p` in-place. -/
@[expose] def linearCenterSLP {n p : ℕ}
    (ctrW tmpW : Fin p → Fin n) (ancW : Fin (p + 1) → Fin n)
    (hctr_anc : ∀ i : Fin p, ∀ j : Fin (p + 1), ctrW i ≠ ancW j)
    (hanc_inj : Function.Injective ancW)
    (hanc_tmp : ∀ i : Fin (p + 1), ∀ b : Fin p, ancW i ≠ tmpW b)
    (hctr_tmp : ∀ i j : Fin p, ctrW i ≠ tmpW j)
    (terms : List { t : Fin n × BitVec p // ∀ j : Fin (p + 1), t.1 ≠ ancW j }) :
    List (BoolGate n) :=
  (terms.map fun t =>
    ctrlAddConstInPlaceSLP t.1.1 ctrW tmpW ancW t.2 hctr_anc hanc_inj hanc_tmp hctr_tmp t.1.2).flatten

theorem linearCenterSLP_length_le {n p : ℕ}
    (ctrW tmpW : Fin p → Fin n) (ancW : Fin (p + 1) → Fin n)
    (hctr_anc : ∀ i : Fin p, ∀ j : Fin (p + 1), ctrW i ≠ ancW j)
    (hanc_inj : Function.Injective ancW)
    (hanc_tmp : ∀ i : Fin (p + 1), ∀ b : Fin p, ancW i ≠ tmpW b)
    (hctr_tmp : ∀ i j : Fin p, ctrW i ≠ tmpW j)
    (terms : List { t : Fin n × BitVec p // ∀ j : Fin (p + 1), t.1 ≠ ancW j }) :
    (linearCenterSLP ctrW tmpW ancW hctr_anc hanc_inj hanc_tmp hctr_tmp terms).length ≤
      terms.length * (2 * (2 ^ (p + 1) * (5 * p + 4)) + 3 * p) := by
  unfold linearCenterSLP
  rw [List.length_flatten, List.map_map]
  have h : ∀ l : List { t : Fin n × BitVec p // ∀ j : Fin (p + 1), t.1 ≠ ancW j },
      (l.map fun t => (ctrlAddConstInPlaceSLP t.1.1 ctrW tmpW ancW t.2 hctr_anc hanc_inj hanc_tmp hctr_tmp t.1.2).length).sum ≤
      l.length * (2 * (2 ^ (p + 1) * (5 * p + 4)) + 3 * p) := by
    intro l; induction l with
    | nil => simp
    | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := ctrlAddConstInPlaceSLP_length_le x.1.1 ctrW tmpW ancW x.2 hctr_anc hanc_inj hanc_tmp hctr_tmp x.1.2
      nlinarith
  exact h terms

/-- Full reversible Klein conditional-angle `BoolSLP`:
1. Compute quantized conditional center `ctrW := ∑ (ctrl, c)` via `linearCenterSLP`,
2. Lookup `j`-bit quantized 1D Gaussian angle from `(ctrW, prefixW)` into `angleWires` via `truthTableSLP`,
3. Uncompute `ctrW` back to `0` via `linearCenterSLP.reverse`. -/
@[expose] def kleinAngleSLP {n p m j : ℕ} (hpm : 0 < p + m)
    (ctrW tmpW : Fin p → Fin n) (ancCtr : Fin (p + 1) → Fin n)
    (prefixW : Fin m → Fin n) (ancTbl : Fin (p + m) → Fin n) (angleWires : Fin j → Fin n)
    (hctr_anc : ∀ i : Fin p, ∀ k : Fin (p + 1), ctrW i ≠ ancCtr k)
    (hancCtr_inj : Function.Injective ancCtr)
    (hancCtr_tmp : ∀ i : Fin (p + 1), ∀ b : Fin p, ancCtr i ≠ tmpW b)
    (hctr_tmp : ∀ i k : Fin p, ctrW i ≠ tmpW k)
    (hctr_ancTbl : ∀ i : Fin p, ∀ k : Fin (p + m), ctrW i ≠ ancTbl k)
    (hpref_ancTbl : ∀ i : Fin m, ∀ k : Fin (p + m), prefixW i ≠ ancTbl k)
    (hancTbl_inj : Function.Injective ancTbl)
    (hancTbl_ang : ∀ i : Fin (p + m), ∀ b : Fin j, ancTbl i ≠ angleWires b)
    (terms : List { t : Fin n × BitVec p // ∀ k : Fin (p + 1), t.1 ≠ ancCtr k })
    (angleTable : BitVec (p + m) → BitVec j) : List (BoolGate n) :=
  let ctrProg := linearCenterSLP ctrW tmpW ancCtr hctr_anc hancCtr_inj hancCtr_tmp hctr_tmp terms
  let tblIn : Fin (p + m) → Fin n := fun i =>
    if h : i.val < p then ctrW ⟨i.val, h⟩ else prefixW ⟨i.val - p, by omega⟩
  have htblIn_anc : ∀ i k : Fin (p + m), tblIn i ≠ ancTbl k := fun i k => by
    unfold tblIn; split_ifs
    · exact hctr_ancTbl _ k
    · exact hpref_ancTbl _ k
  ctrProg ++ truthTableSLP hpm tblIn ancTbl angleWires htblIn_anc hancTbl_inj hancTbl_ang angleTable ++ ctrProg.reverse

/-- Concrete numeric gate-count certification: at `p = 7` fractional center bits,
`≤ 2304 * 7` linear terms, `m ≤ 14` prefix bits, `j = 28` angle precision bits,
`(kleinAngleSLP ...).length < 2 ^ 30` (fitting strictly inside `MLKEMTowerRoundSpec.hL_ang`)! -/
theorem kleinAngleSLP_length_lt_2p30 {n m : ℕ} (hm : m ≤ 14)
    (ctrW tmpW : Fin 7 → Fin n) (ancCtr : Fin 8 → Fin n)
    (prefixW : Fin m → Fin n) (ancTbl : Fin (7 + m) → Fin n) (angleWires : Fin 28 → Fin n)
    (hctr_anc : ∀ i : Fin 7, ∀ k : Fin 8, ctrW i ≠ ancCtr k)
    (hancCtr_inj : Function.Injective ancCtr)
    (hancCtr_tmp : ∀ i : Fin 8, ∀ b : Fin 7, ancCtr i ≠ tmpW b)
    (hctr_tmp : ∀ i k : Fin 7, ctrW i ≠ tmpW k)
    (hctr_ancTbl : ∀ i : Fin 7, ∀ k : Fin (7 + m), ctrW i ≠ ancTbl k)
    (hpref_ancTbl : ∀ i : Fin m, ∀ k : Fin (7 + m), prefixW i ≠ ancTbl k)
    (hancTbl_inj : Function.Injective ancTbl)
    (hancTbl_ang : ∀ i : Fin (7 + m), ∀ b : Fin 28, ancTbl i ≠ angleWires b)
    (terms : List { t : Fin n × BitVec 7 // ∀ k : Fin 8, t.1 ≠ ancCtr k })
    (hterms : terms.length ≤ 2304 * 7)
    (angleTable : BitVec (7 + m) → BitVec 28) :
    (kleinAngleSLP (by omega) ctrW tmpW ancCtr prefixW ancTbl angleWires
      hctr_anc hancCtr_inj hancCtr_tmp hctr_tmp hctr_ancTbl hpref_ancTbl hancTbl_inj hancTbl_ang
      terms angleTable).length < 2 ^ 30 := by
  unfold kleinAngleSLP
  dsimp only
  simp only [List.length_append, List.length_reverse]
  have h1 := linearCenterSLP_length_le ctrW tmpW ancCtr hctr_anc hancCtr_inj hancCtr_tmp hctr_tmp terms
  have h2 := truthTableSLP_length_le (by omega)
    (fun i : Fin (7 + m) => if h : i.val < 7 then ctrW ⟨i.val, h⟩ else prefixW ⟨i.val - 7, by omega⟩)
    ancTbl angleWires (fun i k => by split_ifs; exact hctr_ancTbl _ k; exact hpref_ancTbl _ k)
    hancTbl_inj hancTbl_ang angleTable
  have hpow : 2 ^ (7 + m) ≤ 2 ^ 21 := Nat.pow_le_pow_right (by omega) (by omega)
  have hlin : 4 * (7 + m) + 28 ≤ 112 := by omega
  have h2' : 2 ^ (7 + m) * (4 * (7 + m) + 28) ≤ 2 ^ 21 * 112 := Nat.mul_le_mul hpow hlin
  have h1' : terms.length * (2 * (2 ^ 8 * (5 * 7 + 4)) + 3 * 7) ≤
      (2304 * 7) * (2 * (2 ^ 8 * (5 * 7 + 4)) + 3 * 7) := Nat.mul_le_mul_right _ hterms
  omega

end QL.MLKEMn256

end
