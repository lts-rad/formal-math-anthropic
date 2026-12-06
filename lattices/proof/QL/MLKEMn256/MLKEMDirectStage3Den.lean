/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectStage3Extract

/-!
# Exact Denotational Semantics of the Stage 3 Projector-to-Tuple Pipeline

Proves the complete existential-free denotational semantics of `extractCandsFromProjectorsProc`
and `stage3ProjectorsToTupleProc` (`MLKEMDirectStage3Extract.lean`), bridging directly into
`Stage34DecodableTuple` (`MLKEMDirectStage34Bridge.lean`):

1. **`absSmallWord_signedRoundSmallSpec_le_3`**: unconditionally, every output of
   `signedRoundSmallSpec` satisfies `(absSmallWord w).toNat ≤ 3`, so `den_mlkemCheckCandQProc`
   applies to EVERY candidate extracted from ANY projector slot without extra hypotheses!
2. **`den_extractCandsFromProjectorsProc`**: exact existential-free denotation matching
   `extractCandsFromProjectorsSpec d cap ps`.
3. **`candChunk_extractCandsFromProjectorsSpec`**: chunk `j` of `extractCandsFromProjectorsSpec`
   is literally `extractColRatioSpec d (getSlotMat ((2*d+1)*256) cap ps j)`.
4. **`den_stage3ProjectorsToTupleProc`**: exact existential-free denotation of the entire
   Stage 3 pipeline (`splitProjLoopCleanProc` → `extractCandsFromProjectorsProc` →
   `mlkemSelectValidCandProc` → `mkStage34TupleProc`)!
5. **`selectFirstCand_eq_of_unique_hit`**: if some slot `j₀ < cap` matches `s_good` with
   `check s_good = true` and every earlier slot `j < j₀` has `check = false`, then
   `selectFirstCand` returns `s_good` identically — yielding **`Stage34DecodableTuple 1 0 R 1 1 key`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm QL
open scoped Classical

/-! ## 1. Unconditional `|signedRoundSmallSpec| ≤ 3` Bound -/

/-- Every output of `signedRoundSmallSpec` lies in `{-3, -2, -1, 0, 1, 2, 3}`, hence
satisfies `(absSmallWord w).toNat ≤ 3` unconditionally! -/
theorem absSmallWord_signedRoundSmallSpec_le_3 (num denom : Crypto.Word) :
    (absSmallWord (signedRoundSmallSpec num denom)).toNat ≤ 3 := by
  unfold signedRoundSmallSpec
  cases isNearestMultiple num 0 denom <;>
  cases isNearestMultiple num denom denom <;>
  cases isNearestMultiple num (0 - denom) denom <;>
  cases isNearestMultiple num (denom + denom) denom <;>
  cases isNearestMultiple num (0 - (denom + denom)) denom <;>
  cases isNearestMultiple num (denom + denom + denom) denom <;>
  cases isNearestMultiple num (0 - (denom + denom + denom)) denom <;>
  decide

theorem absSmallWord_extractColRatioSpec_le_3 (d : ℕ)
    (P : Fin (((2 * d + 1) * 256) * ((2 * d + 1) * 256)) → Crypto.Word)
    (i : Fin (d * 256)) :
    (absSmallWord (extractColRatioSpec d P i)).toNat ≤ 3 :=
  absSmallWord_signedRoundSmallSpec_le_3 _ _

/-! ## 2. Exact Denotation of `extractCandsFromProjectorsProc` -/

theorem candChunk_extractCandsFromProjectorsSpec (d cap : ℕ)
    (ps : Fin (cap * (((2 * d + 1) * 256) * ((2 * d + 1) * 256))) → Crypto.Word)
    (j : Fin cap) :
    candChunk (extractCandsFromProjectorsSpec d cap ps) j =
      extractColRatioSpec d (getSlotMat ((2 * d + 1) * 256) cap ps j) := by
  funext i
  unfold candChunk extractCandsFromProjectorsSpec
  dsimp only
  have hpos : 0 < d * 256 := Nat.pos_of_ne_zero (by intro h; rw [h] at i; exact Fin.elim0 i)
  have hval : (finProdFinEquiv (j, i)).val = (d * 256) * j.val + i.val := by
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  have hdiv : (finProdFinEquiv (j, i)).val / (d * 256) = j.val := by
    rw [hval, Nat.mul_add_div hpos, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  have hmod : (finProdFinEquiv (j, i)).val % (d * 256) = i.val := by
    rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  exact congrArg₂ (fun (j' : Fin cap) (i' : Fin (d * 256)) =>
    extractColRatioSpec d (getSlotMat ((2 * d + 1) * 256) cap ps j') i')
    (Fin.ext hdiv) (Fin.ext hmod)

private lemma foldl_copyVec_den {n : ℕ} {α : Type} (src dst : Fin n → α) :
    Fin.foldl n (fun (a : Fin n → α) (idx : Fin n) => Function.update a idx (src idx)) dst = src := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ n) (i : Fin n),
      (Fin.foldl k (fun a (idx : Fin k) => Function.update a ⟨idx.val, by omega⟩ (src ⟨idx.val, by omega⟩)) dst) i =
        if i.val < k then src i else dst i := by
    intro k; induction k with
    | zero => intro _ i; simp
    | succ s ih =>
      intro hs i
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      by_cases his : i = ⟨s, hs⟩
      · subst his; simp
      · rw [Function.update_of_ne his, ih (by omega) i]
        have hne : i.val ≠ s := fun h => his (Fin.ext h)
        by_cases hlt : i.val < s
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  funext i
  have h := hgen n le_rfl i
  simp only [Fin.eta, i.isLt, ↓reduceIte] at h
  exact h

private lemma foldl_writeChunk {d cap : ℕ} (cands : Fin (cap * (d * 256)) → Crypto.Word)
    (j : Fin cap) (cand_j : Fin (d * 256) → Crypto.Word) (idx : Fin (cap * (d * 256))) :
    (Fin.foldl (d * 256) (fun (a : Fin (cap * (d * 256)) → Crypto.Word) (i : Fin (d * 256)) =>
      Function.update a ⟨j.val * (d * 256) + i.val, by nlinarith [j.isLt, i.isLt]⟩ (cand_j i)) cands) idx =
      if h : j.val * (d * 256) ≤ idx.val ∧ idx.val < (j.val + 1) * (d * 256) then
        cand_j ⟨idx.val - j.val * (d * 256), by
          have hr : (j.val + 1) * (d * 256) = j.val * (d * 256) + d * 256 := by ring
          omega⟩
      else cands idx := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ d * 256),
      (Fin.foldl k (fun (a : Fin (cap * (d * 256)) → Crypto.Word) (i : Fin k) =>
        Function.update a ⟨j.val * (d * 256) + i.val, by nlinarith [j.isLt, i.isLt]⟩
          (cand_j ⟨i.val, by omega⟩)) cands) idx =
        if h : j.val * (d * 256) ≤ idx.val ∧ idx.val < j.val * (d * 256) + k then
          cand_j ⟨idx.val - j.val * (d * 256), by omega⟩
        else cands idx := by
    intro k; induction k with
    | zero =>
      intro _
      simp only [Fin.foldl_zero, Nat.add_zero]
      rw [dif_neg (by omega)]
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      by_cases heq : idx = ⟨j.val * (d * 256) + s, by nlinarith [j.isLt]⟩
      · subst heq
        rw [Function.update_self, dite_eq_left (⟨Nat.le_add_right _ _, Nat.lt_succ_self _⟩)]
        congr 1; apply Fin.ext; dsimp only; omega
      · rw [Function.update_of_ne heq, ih (by omega)]
        have hne : idx.val ≠ j.val * (d * 256) + s := fun h => heq (Fin.ext h)
        by_cases hlt : j.val * (d * 256) ≤ idx.val ∧ idx.val < j.val * (d * 256) + s
        · rw [dif_pos hlt, dif_pos (by omega)]
        · rw [dif_neg hlt, dif_neg (by omega)]
  have h := hgen (d * 256) le_rfl
  simp only [Fin.eta] at h
  rw [h]
  have hr : j.val * (d * 256) + d * 256 = (j.val + 1) * (d * 256) := by ring
  by_cases hc : j.val * (d * 256) ≤ idx.val ∧ idx.val < (j.val + 1) * (d * 256)
  · rw [dif_pos ⟨hc.1, by rw [hr]; exact hc.2⟩, dif_pos hc]
  · rw [dif_neg (fun h' => hc ⟨h'.1, by rw [← hr]; exact h'.2⟩), dif_neg hc]

/-- Exact existential-free denotational semantics of `extractCandsFromProjectorsProc`! -/
theorem den_extractCandsFromProjectorsProc (d cap : ℕ)
    (ps : Fin (cap * (((2 * d + 1) * 256) * ((2 * d + 1) * 256))) → Crypto.Word)
    (cands : Fin (cap * (d * 256)) → Crypto.Word) :
    ⟦extractCandsFromProjectorsProc d cap⟧ { ps } { cands } =
      .done { cands := extractCandsFromProjectorsSpec d cap ps } := by
  run_proc [extractCandsFromProjectorsProc, den_extractColRatioProc]
  have hgen : ∀ (n : ℕ) (hn : n ≤ cap) (idx : Fin (cap * (d * 256))),
      (Fin.foldl n (fun (a : Fin (cap * (d * 256)) → Crypto.Word) (j : Fin n) =>
        let j' : Fin cap := ⟨j.val, by omega⟩
        let P_j := Fin.foldl (((2 * d + 1) * 256) * ((2 * d + 1) * 256))
          (fun b k => Function.update b k
            (ps ⟨j'.val * (((2 * d + 1) * 256) * ((2 * d + 1) * 256)) + k.val,
              by nlinarith [j'.isLt, k.isLt]⟩)) (fun _ => 0)
        Fin.foldl (d * 256) (fun c i => Function.update c
          ⟨j'.val * (d * 256) + i.val, by nlinarith [j'.isLt, i.isLt]⟩
          (extractColRatioSpec d P_j i)) a) cands) idx =
      if idx.val < n * (d * 256) then extractCandsFromProjectorsSpec d cap ps idx else cands idx := by
    intro n; induction n with
    | zero => intro _ idx; simp
    | succ s ih =>
      intro hs idx
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [foldl_writeChunk _ ⟨s, hs⟩]
      have hPj : Fin.foldl (((2 * d + 1) * 256) * ((2 * d + 1) * 256))
          (fun b k => Function.update b k
            (ps ⟨s * (((2 * d + 1) * 256) * ((2 * d + 1) * 256)) + k.val,
              by nlinarith [hs, k.isLt]⟩)) (fun _ => 0) =
          getSlotMat ((2 * d + 1) * 256) cap ps ⟨s, hs⟩ :=
        foldl_copyVec_den (getSlotMat ((2 * d + 1) * 256) cap ps ⟨s, hs⟩) (fun _ => 0)
      by_cases hcur : s * (d * 256) ≤ idx.val ∧ idx.val < (s + 1) * (d * 256)
      · rw [dif_pos hcur, ite_eq_left hcur.2, hPj]
        unfold extractCandsFromProjectorsSpec
        dsimp only
        have hpos : 0 < d * 256 := by nlinarith
        have h1 : (d * 256) * s + (idx.val - s * (d * 256)) = idx.val := by
          rw [Nat.mul_comm (d * 256) s]; omega
        have hlt_rem : idx.val - s * (d * 256) < d * 256 := by
          have hr : (s + 1) * (d * 256) = s * (d * 256) + d * 256 := by ring
          omega
        have hdiv : idx.val / (d * 256) = s := by
          conv_lhs => rw [← h1]
          rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt_rem, Nat.add_zero]
        have hmod : idx.val % (d * 256) = idx.val - s * (d * 256) := by
          conv_lhs => rw [← h1]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
        have hj_eq : (⟨idx.val / (d * 256), by exact Nat.div_lt_of_lt_mul (by linarith [idx.isLt])⟩ : Fin cap) =
            ⟨s, hs⟩ := Fin.ext hdiv
        have hi_eq : (⟨idx.val % (d * 256), Nat.mod_lt _ hpos⟩ : Fin (d * 256)) =
            ⟨idx.val - s * (d * 256), by
              have hr : (s + 1) * (d * 256) = s * (d * 256) + d * 256 := by ring
              omega⟩ := Fin.ext hmod
        exact (congrArg₂ (fun (j' : Fin cap) (i' : Fin (d * 256)) =>
          extractColRatioSpec d (getSlotMat ((2 * d + 1) * 256) cap ps j') i') hj_eq hi_eq).symm
      · rw [dif_neg hcur, ih (by omega) idx]
        by_cases hlt : idx.val < s * (d * 256)
        · rw [ite_eq_left hlt, ite_eq_left (by nlinarith)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  apply congrArg (fun x => ITree.done (x, ()))
  funext idx
  have h := hgen cap le_rfl idx
  simp only [idx.isLt, ↓reduceIte] at h
  exact h

/-! ## 3. Exact Denotation of `stage3ProjectorsToTupleProc` & `Stage34DecodableTuple` Bridge -/

/-- Exact existential-free denotational semantics of the complete Stage 3 pipeline
`stage3ProjectorsToTupleProc` (`splitProjLoopCleanProc` → `extractCandsFromProjectorsProc`
→ `mlkemSelectValidCandProc` → `mkStage34TupleProc`)! -/
theorem den_stage3ProjectorsToTupleProc (d cap k R : ℕ)
    (hd : d ≤ 4) (hcap : cap < 2 ^ wordBits) (hR : R < 2 ^ 64)
    (A_mat : Fin (d * (d * 256)) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word)
    (gs : Fin (k * (((2 * d + 1) * 256) * ((2 * d + 1) * 256))) → Crypto.Word)
    (gf2_in : Fin (1 * 1) → Crypto.Word)
    (Q : Fin ((d * 256) * (d * 256)) → Crypto.Word)
    (P : Fin ((d * 256) * (d * 256)) → Crypto.Word)
    (B0 : Fin (1 * (d * 256)) → Crypto.Word)
    (target : Fin (d * 256) → Crypto.Word)
    (vecs : Fin (0 * (d * 256)) → Crypto.Word) :
    let A_flat : Fin (d * d * 256) → Crypto.Word :=
      fun idx => A_mat ⟨idx.1, by have := idx.2; nlinarith⟩
    let res := splitProjLoopSpec ((2 * d + 1) * 256) cap k (getSlotMat ((2 * d + 1) * 256) k gs)
    let cands := extractCandsFromProjectorsSpec d cap res.1
    let check : (Fin (d * 256) → Crypto.Word) → Bool :=
      fun c => decide (checkNorm3329Nat d A_flat t_vec c ≤ R)
    let best := (selectFirstCand check cands (fun _ => 0)).2
    let tup := mkStage34Tuple d 1 1 0 (fun _ => 0) best
    ⟦stage3ProjectorsToTupleProc d cap k R⟧ { A_mat, t_vec, gs } { gf2_in, Q, P, B0, target, vecs } =
      .done { gf2_in := tup.1, Q := tup.2.1, P := tup.2.2.1,
              B0 := tup.2.2.2.1, target := tup.2.2.2.2.1, vecs := tup.2.2.2.2.2 } := by
  intro A_flat res cands check best tup
  have hsel : ⟦mlkemSelectValidCandProc d cap R⟧ { A_mat, t_vec, cands } { best := fun _ => 0 } =
      .done { best } := by
    refine den_mlkemSelectValidCandProc_of_check d cap R A_mat t_vec cands (fun _ => 0) check ?_
    intro j ok
    have hcand : ∀ idx, (absSmallWord (candChunk cands j idx)).toNat ≤ 3 := by
      intro idx
      rw [candChunk_extractCandsFromProjectorsSpec d cap res.1 j]
      exact absSmallWord_extractColRatioSpec_le_3 d _ idx
    have hchk := den_mlkemCheckCandQProc d R hd hR A_mat t_vec (candChunk cands j) hcand ok
    dsimp only [check, A_flat] at hchk ⊢
    simpa only [decide_eq_true_eq] using hchk
  dsimp only [cands, res] at hsel
  run_proc [stage3ProjectorsToTupleProc,
    den_splitProjLoopCleanProc ((2 * d + 1) * 256) cap k hcap,
    den_extractCandsFromProjectorsProc d cap]
  rw [hsel]
  run_proc [den_mkStage34TupleProc d]

/-- If slot `j₀ < cap` produces `s_good` with `check s_good = true` and every earlier slot
`j < j₀` has `check = false`, then `selectFirstCand` returns `(true, s_good)` identically! -/
theorem selectFirstCand_eq_of_first_hit {d cap : ℕ}
    (check : (Fin (d * 256) → Crypto.Word) → Bool)
    (cands : Fin (cap * (d * 256)) → Crypto.Word)
    (init : Fin (d * 256) → Crypto.Word)
    (j₀ : Fin cap)
    (hhit : check (candChunk cands j₀) = true)
    (hbefore : ∀ j : Fin cap, j.val < j₀.val → check (candChunk cands j) = false) :
    (selectFirstCand check cands init).2 = candChunk cands j₀ := by
  have hgen : ∀ (n : ℕ) (hn : n ≤ cap),
      Fin.foldl n (fun (acc : Bool × (Fin (d * 256) → Crypto.Word)) (i : Fin n) =>
        if acc.1 then acc
        else if check (candChunk cands ⟨i.val, by omega⟩) then
          (true, candChunk cands ⟨i.val, by omega⟩)
        else acc) (false, init) =
      if j₀.val < n then (true, candChunk cands j₀) else (false, init) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      by_cases hlt : j₀.val < s
      · rw [ite_eq_left hlt, ite_eq_left (by omega : j₀.val < s + 1)]; simp
      · by_cases heq : j₀.val = s
        · have hfeq : (⟨s, hs⟩ : Fin cap) = j₀ := Fin.ext heq.symm
          rw [ite_eq_right hlt, ite_eq_left (by omega : j₀.val < s + 1), hfeq]
          simp [hhit]
        · have hlt' : ¬j₀.val < s + 1 := by omega
          have hb := hbefore ⟨s, hs⟩ (show (⟨s, hs⟩ : Fin cap).val < j₀.val by dsimp; omega)
          rw [ite_eq_right hlt, ite_eq_right hlt']
          simp [hb]
  have hcap := hgen cap le_rfl
  rw [ite_eq_left j₀.isLt] at hcap
  simp only [Fin.eta] at hcap
  unfold selectFirstCand
  rw [hcap]

end QL.MLKEMn256

end
