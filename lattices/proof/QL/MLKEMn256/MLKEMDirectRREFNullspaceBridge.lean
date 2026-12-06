/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectRREFProc

/-!
# End-to-End `𝔽₂` RREF → Nullspace Basis → Hidden Subgroup Recovery Bridge

Connects the executable Gauss-Jordan RREF procedure `rrefProc` (`MLKEMDirectRREFProc.lean`)
directly to the executable nullspace-vector procedure `rrefNullVecProc`
(`MLKEMDirectGF2Nullspace.lean`) and proves **exact hidden-subgroup recovery**:

1. **`partialNullVecSpec` & `den_rrefNullVecProc_partial`**: exact denotational semantics of
   `rrefNullVecProc` when `pivCol : Fin R → Crypto.Word` comes from `rrefProc` (where unpivoted
   zero rows have `pivCol r = C` and are automatically skipped by `rrefNullVecProc`).
2. **`bitInner_matRowBV_partialNullVecBV`**: every free-column nullspace vector
   `partialNullVecBV R C M pivCol f` is `𝔽₂`-orthogonal to every row of `M`.
3. **`eq_xor_partialNullVecBV_of_bitInner_zero`**: every `x : BitVec C` orthogonal to all rows
   of `M` is the exact XOR of `partialNullVecBV R C M pivCol f` over free columns `f` where
   `x.getLsbD f = true`.
4. **`xorSpan_rref_nullspace_eq_hidden`**: for ANY `IsXorSubgroup H` and ANY sample matrix `M`
   whose rows satisfy `xorSpan (List.ofFn (matRowBV M)) = xorOrth H`, running `rrefProc` on `M`
   followed by `rrefNullVecProc` on every free column produces a list of vectors whose
   `xorSpan` equals **`H` identically**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang

/-! ## 1. Pure Partial-RREF Nullspace Vector & `rrefNullVecProc` Denotational Proof -/

/-- Pure specification of `rrefNullVecProc` for an arbitrary `pivCol : Fin R → Crypto.Word`
(allowing unpivoted zero rows with `pivCol r = BitVec.ofNat wordBits C`). -/
@[expose] def partialNullVecSpec (R C : ℕ) (M : Fin (R * C) → Crypto.Word)
    (pivCol : Fin R → Crypto.Word) (f : Fin C) : Fin C → Crypto.Word :=
  Fin.foldl R (fun (v : Fin C → Crypto.Word) (r : Fin R) =>
    Fin.foldl C (fun (v' : Fin C → Crypto.Word) (c : Fin C) =>
      if pivCol r = BitVec.ofNat wordBits c.val then
        Function.update v' c (M ⟨r.val * C + f.val, by nlinarith [r.isLt, f.isLt]⟩ &&& 1)
      else v') v)
    (Function.update (fun _ : Fin C => (0 : Crypto.Word)) f 1)

/-- BitVec view of `partialNullVecSpec`. -/
@[expose] def partialNullVecBV (R C : ℕ) (M : Fin (R * C) → Crypto.Word)
    (pivCol : Fin R → Crypto.Word) (f : Fin C) : BitVec C :=
  BitVec.ofFnLE fun c : Fin C => decide ((partialNullVecSpec R C M pivCol f c &&& 1) = 1)

/-- Exact denotational semantics of `rrefNullVecProc` for ANY `pivCol : Fin R → Crypto.Word`
(directly matching the output of `rrefProc`, including unpivoted zero rows with `pivCol r = C`). -/
theorem den_rrefNullVecProc_partial (R C f : ℕ) (hf : f < C)
    (M : Fin (R * C) → Crypto.Word) (pivCol : Fin R → Crypto.Word)
    (out : Fin C → Crypto.Word) :
    ⟦rrefNullVecProc R C f hf⟧ { M, pivCol } { out } =
      .done { out := partialNullVecSpec R C M pivCol ⟨f, hf⟩ } := by
  have hxor0 : ∀ a b : Crypto.Word, (a ^^^ b = 0) ↔ a = b := by
    intro a b
    have h0 : (0 : Crypto.Word) = 0#wordBits := rfl
    rw [h0, BitVec.xor_eq_zero_iff]
  run_proc [rrefNullVecProc]
  refine congrArg (fun g => ITree.done (g, ())) ?_
  have hfn : (fun (a : Fin C → Crypto.Word) (r : Fin R) =>
      Fin.foldl C (fun (a' : Fin C → Crypto.Word) (c : Fin C) =>
        (if pivCol r ^^^ BitVec.ofNat wordBits c.val = 0 then
          (Function.update a' c (M ⟨r.val * C + f, by nlinarith [r.isLt, hf]⟩ &&& 1), ())
        else (a', ())).1) a) =
    (fun (v : Fin C → Crypto.Word) (r : Fin R) =>
      Fin.foldl C (fun (v' : Fin C → Crypto.Word) (c : Fin C) =>
        if pivCol r = BitVec.ofNat wordBits c.val then
          Function.update v' c (M ⟨r.val * C + f, by nlinarith [r.isLt, hf]⟩ &&& 1)
        else v') v) := by
    funext a r
    congr 1; funext a' c
    by_cases h : pivCol r = BitVec.ofNat wordBits c.val
    · rw [ite_eq_left ((hxor0 _ _).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hx => h ((hxor0 _ _).mp hx)), ite_eq_right h]
  simp only [partialNullVecSpec, BitVec.natCast_eq_ofNat]
  exact congrArg (fun fn => Fin.foldl R fn (Function.update (fun _ : Fin C => (0 : Crypto.Word)) ⟨f, hf⟩ 1)) hfn

/-! ## 2. Entry Evaluation & Orthogonality of `partialNullVecSpec` under `RREFInv` -/

private lemma partialNullVecSpec_inner_apply {C : ℕ} (hC : C < 2 ^ wordBits)
    (piv : Crypto.Word) (val : Crypto.Word) (v : Fin C → Crypto.Word) (c : Fin C) :
    Fin.foldl C (fun (v' : Fin C → Crypto.Word) (j : Fin C) =>
      if piv = BitVec.ofNat wordBits j.val then Function.update v' j val else v') v c =
      if piv = BitVec.ofNat wordBits c.val then val else v c := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ C),
      Fin.foldl m (fun (v' : Fin C → Crypto.Word) (j : Fin m) =>
        if piv = BitVec.ofNat wordBits j.val then Function.update v' ⟨j.val, by omega⟩ val else v') v c =
        if c.val < m ∧ piv = BitVec.ofNat wordBits c.val then val else v c := by
    intro m; induction m with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      by_cases hp : piv = BitVec.ofNat wordBits s
      · rw [ite_eq_left hp]
        by_cases hcs : c = ⟨s, hs⟩
        · subst hcs
          simp only [Function.update_self, Nat.lt_succ_self, hp, and_self, ↓reduceIte]
        · rw [Function.update_of_ne hcs, ih (by omega)]
          have hne_piv : piv ≠ BitVec.ofNat wordBits c.val := by
            intro h
            have hseq : s = c.val :=
              (ofNat_wordBits_eq_iff (by omega) (Nat.lt_trans c.isLt hC)).mp (hp.symm.trans h)
            exact hcs (Fin.ext hseq.symm)
          rw [ite_eq_right (fun h => hne_piv h.2), ite_eq_right (fun h => hne_piv h.2)]
      · rw [ite_eq_right hp, ih (by omega)]
        by_cases hlt : c.val < s
        · by_cases hpc : piv = BitVec.ofNat wordBits c.val
          · rw [ite_eq_left ⟨hlt, hpc⟩, ite_eq_left ⟨Nat.lt_succ_of_lt hlt, hpc⟩]
          · rw [ite_eq_right (fun h => hpc h.2), ite_eq_right (fun h => hpc h.2)]
        · have hnot1 : ¬(c.val < s ∧ piv = BitVec.ofNat wordBits c.val) := fun h => hlt h.1
          have hnot2 : ¬(c.val < s + 1 ∧ piv = BitVec.ofNat wordBits c.val) := by
            intro ⟨h1, h2⟩
            have hceq : c.val = s := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hlt) h1
            rw [hceq] at h2
            exact hp h2
          rw [ite_eq_right hnot1, ite_eq_right hnot2]
  have h := hgen C le_rfl
  simpa only [Fin.eta, c.isLt, true_and] using h

/-- Closed-form entry evaluation of `partialNullVecSpec` under `RREFInv R C C M pivCol`:
- At the free column `f`: entry is `1`.
- At any pivot column `c = pivCol r`: entry is `M[r, f] &&& 1`.
- At any other free column `c ≠ f`: entry is `0`. -/
theorem partialNullVecSpec_apply {R C : ℕ} (hC : C < 2 ^ wordBits)
    {M : Fin (R * C) → Crypto.Word} {pivCol : Fin R → Crypto.Word}
    (hinv : RREFInv R C C M pivCol) {f : Fin C}
    (hfree : ∀ r : Fin R, pivCol r ≠ BitVec.ofNat wordBits f.val) (c : Fin C) :
    (c = f → partialNullVecSpec R C M pivCol f c = 1) ∧
    (∀ r : Fin R, pivCol r = BitVec.ofNat wordBits c.val →
      partialNullVecSpec R C M pivCol f c =
        M ⟨r.val * C + f.val, by nlinarith [r.isLt, f.isLt]⟩ &&& 1) ∧
    (c ≠ f → (∀ r : Fin R, pivCol r ≠ BitVec.ofNat wordBits c.val) →
      partialNullVecSpec R C M pivCol f c = 0) := by
  have hfold : ∀ (m : ℕ) (hm : m ≤ R) (v0 : Fin C → Crypto.Word),
      (∀ r : Fin R, r.val < m → pivCol r = BitVec.ofNat wordBits c.val →
        Fin.foldl m (fun (v : Fin C → Crypto.Word) (q : Fin m) =>
          Fin.foldl C (fun (v' : Fin C → Crypto.Word) (j : Fin C) =>
            if pivCol ⟨q.val, by omega⟩ = BitVec.ofNat wordBits j.val then
              Function.update v' j (M ⟨q.val * C + f.val, by nlinarith [q.isLt, f.isLt]⟩ &&& 1)
            else v') v) v0 c =
          M ⟨r.val * C + f.val, by nlinarith [r.isLt, f.isLt]⟩ &&& 1) ∧
      ((∀ r : Fin R, r.val < m → pivCol r ≠ BitVec.ofNat wordBits c.val) →
        Fin.foldl m (fun (v : Fin C → Crypto.Word) (q : Fin m) =>
          Fin.foldl C (fun (v' : Fin C → Crypto.Word) (j : Fin C) =>
            if pivCol ⟨q.val, by omega⟩ = BitVec.ofNat wordBits j.val then
              Function.update v' j (M ⟨q.val * C + f.val, by nlinarith [q.isLt, f.isLt]⟩ &&& 1)
            else v') v) v0 c = v0 c) := by
    intro m; induction m with
    | zero =>
      intro _ v0
      exact ⟨fun r hr => absurd hr (Nat.not_lt_zero _), fun _ => rfl⟩
    | succ s ih =>
      intro hs v0
      obtain ⟨ih1, ih2⟩ := ih (by omega) v0
      refine ⟨?_, ?_⟩
      · intro r hr hpiv
        rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [partialNullVecSpec_inner_apply hC]
        by_cases hrs : r.val < s
        · have hne : pivCol ⟨s, hs⟩ ≠ BitVec.ofNat wordBits c.val := by
            intro h
            have heq := hinv.piv_inj r ⟨s, hs⟩ c hpiv h
            have hval := congrArg Fin.val heq
            dsimp at hval; omega
          rw [ite_eq_right hne]
          exact ih1 r hrs hpiv
        · have hreq : r = ⟨s, hs⟩ := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hrs) hr)
          subst hreq
          rw [ite_eq_left hpiv]
      · intro hnone
        rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [partialNullVecSpec_inner_apply hC, ite_eq_right (hnone ⟨s, hs⟩ (Nat.lt_succ_self s))]
        exact ih2 (fun r hr => hnone r (Nat.lt_succ_of_lt hr))
  obtain ⟨h1, h2⟩ := hfold R le_rfl (Function.update (fun _ : Fin C => (0 : Crypto.Word)) f 1)
  refine ⟨?_, ?_, ?_⟩
  · intro hcf; subst hcf
    have h := h2 (fun r _ => hfree r)
    simpa only [partialNullVecSpec, Fin.eta, Function.update_self] using h
  · intro r hpiv
    have h := h1 r r.isLt hpiv
    simpa only [partialNullVecSpec, Fin.eta] using h
  · intro hne hnone
    have h := h2 (fun r _ => hnone r)
    simpa only [partialNullVecSpec, Fin.eta, Function.update_of_ne hne] using h

lemma getLsbD_partialNullVecBV {R C : ℕ} (M : Fin (R * C) → Crypto.Word)
    (pivCol : Fin R → Crypto.Word) (f c : Fin C) :
    (partialNullVecBV R C M pivCol f).getLsbD c.val =
      decide ((partialNullVecSpec R C M pivCol f c &&& 1) = 1) := by
  have h1 := Crypto.getLsbD_toBV
    (fun j : Fin C => decide ((partialNullVecSpec R C M pivCol f j &&& 1) = 1)) c.val
  have h2 : (partialNullVecBV R C M pivCol f).getLsbD c.val =
      (Crypto.toBV (fun j : Fin C => decide ((partialNullVecSpec R C M pivCol f j &&& 1) = 1))).getLsbD c.val := rfl
  rw [h2, h1, dite_eq_left c.isLt]

/-- Every free-column nullspace vector `partialNullVecBV` is `𝔽₂`-orthogonal to EVERY row of `M`
(both pivoted rows and unpivoted zero rows)! -/
theorem bitInner_matRowBV_partialNullVecBV {R C : ℕ} (hC : C < 2 ^ wordBits)
    {M : Fin (R * C) → Crypto.Word} {pivCol : Fin R → Crypto.Word}
    (hinv : RREFInv R C C M pivCol) {f : Fin C}
    (hfree : ∀ r : Fin R, pivCol r ≠ BitVec.ofNat wordBits f.val) (r : Fin R) :
    bitInner (matRowBV M r) (partialNullVecBV R C M pivCol f) = false := by
  let a : Fin C → ZMod 2 := fun c => matBit M r c
  let b : Fin C → ZMod 2 := fun c =>
    if (partialNullVecSpec R C M pivCol f c &&& 1) = 1 then 1 else 0
  have ha : matRowBV M r = BitVec.ofFnLE fun c => decide (a c = 1) := rfl
  have hb : partialNullVecBV R C M pivCol f = BitVec.ofFnLE fun c => decide (b c = 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [getLsbD_partialNullVecBV M pivCol f ⟨k, hk⟩]
    have h1 := Crypto.getLsbD_toBV (fun c : Fin C => decide (b c = 1)) k
    have h2 : (BitVec.ofFnLE fun c : Fin C => decide (b c = 1)).getLsbD k =
        (Crypto.toBV (fun c : Fin C => decide (b c = 1))).getLsbD k := rfl
    rw [h2, h1, dite_eq_left hk]
    dsimp only [b]
    by_cases h : (partialNullVecSpec R C M pivCol f ⟨k, hk⟩ &&& 1) = 1
    · simp [h]
    · simp [h]
  rw [ha, hb]
  apply bitInner_eq_false_of_zmod2_sum_zero
  rcases hinv.piv_range r with hrC | ⟨j, _, hrj⟩
  · -- Unpivoted row: every entry `matBit M r c = 0`!
    apply Finset.sum_eq_zero
    intro c _
    simp only [a, hinv.unpiv_zero r c hrC c.isLt, zero_mul]
  · -- Pivoted row with pivot `j`: only `c = j` and `c = f` can be nonzero!
    have hjf : j ≠ f := fun h => hfree r (h ▸ hrj)
    have hterm : ∀ c : Fin C, c ≠ j → c ≠ f → a c * b c = 0 := by
      intro c hcj hcf
      by_cases hpiv : ∃ r' : Fin R, pivCol r' = BitVec.ofNat wordBits c.val
      · rcases hpiv with ⟨r', hr'c⟩
        have hrne : r ≠ r' := fun h => hcj (Fin.ext ((ofNat_wordBits_eq_iff
          (Nat.lt_trans j.isLt hC) (Nat.lt_trans c.isLt hC)).mp (hrj.symm.trans (h ▸ hr'c))).symm)
        simp only [a, hinv.piv_zero r' r c hr'c hrne, zero_mul]
      · push Not at hpiv
        have h0 := (partialNullVecSpec_apply hC hinv hfree c).2.2 hcf hpiv
        simp only [b, h0]
        have : ((0 : Crypto.Word) &&& 1) ≠ 1 := by decide
        rw [ite_eq_right this, mul_zero]
    rw [Finset.sum_eq_add j f hjf (fun c _ hne => hterm c hne.1 hne.2)
      (fun h => absurd (Finset.mem_univ j) h) (fun h => absurd (Finset.mem_univ f) h)]
    have haj : a j = 1 := hinv.piv_one r j hrj
    have hbf : b f = 1 := by
      have hf1 := (partialNullVecSpec_apply hC hinv hfree f).1 rfl
      simp only [b, hf1]; decide
    have hbj : b j = a f := by
      have hj1 := (partialNullVecSpec_apply hC hinv hfree j).2.1 r hrj
      simp only [b, a, matBit, hj1]
      have hand : (M ⟨r.val * C + f.val, by nlinarith [r.isLt, f.isLt]⟩ &&& 1) &&& 1 =
          M ⟨r.val * C + f.val, by nlinarith [r.isLt, f.isLt]⟩ &&& 1 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp only [BitVec.getLsbD_and, Bool.and_assoc, Bool.and_self]
      rw [hand]
      have h01 : M ⟨r.val * C + f.val, by nlinarith [r.isLt, f.isLt]⟩ &&& 1 = 0 ∨
          M ⟨r.val * C + f.val, by nlinarith [r.isLt, f.isLt]⟩ &&& 1 = 1 := by
        by_cases h : (M ⟨r.val * C + f.val, by nlinarith [r.isLt, f.isLt]⟩).getLsbD 0 = true
        · right; apply BitVec.eq_of_getLsbD_eq; intro k hk
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_one]
          cases k with | zero => simp [h] | succ _ => simp
        · left; apply BitVec.eq_of_getLsbD_eq; intro k hk
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_one]
          cases k with
          | zero => have h0 := Bool.eq_false_iff.mpr h; simpa using h0
          | succ _ => simp
      rcases h01 with h0 | h0 <;> rw [h0] <;> decide
    rw [haj, one_mul, hbf, mul_one, hbj]
    exact CharTwo.add_self_eq_zero (a f)

/-- Every `x : BitVec C` orthogonal to all rows of `M` whose free coordinates are all `false`
must be `0`. -/
lemma eq_zero_of_bitInner_matRowBV_and_partial_free_zero {R C : ℕ} (hC : C < 2 ^ wordBits)
    {M : Fin (R * C) → Crypto.Word} {pivCol : Fin R → Crypto.Word}
    (hinv : RREFInv R C C M pivCol) {x : BitVec C}
    (horth : ∀ r : Fin R, bitInner (matRowBV M r) x = false)
    (hfree : ∀ c : Fin C, (∀ r : Fin R, pivCol r ≠ BitVec.ofNat wordBits c.val) →
      x.getLsbD c.val = false) :
    x = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have h0 : (0 : BitVec C).getLsbD k = false := by
    change (0#C).getLsbD k = false; simp
  rw [h0]
  by_cases hpiv : ∃ r : Fin R, pivCol r = BitVec.ofNat wordBits k
  · rcases hpiv with ⟨r, hrk⟩
    have hr := horth r
    have hxb : x = BitVec.ofFnLE fun c : Fin C => decide ((if x.getLsbD c.val then (1 : ZMod 2) else 0) = 1) := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have h1 := Crypto.getLsbD_toBV (fun c : Fin C => decide ((if x.getLsbD c.val then (1 : ZMod 2) else 0) = 1)) j
      have h2 : (BitVec.ofFnLE fun c : Fin C => decide ((if x.getLsbD c.val then (1 : ZMod 2) else 0) = 1)).getLsbD j =
          (Crypto.toBV (fun c : Fin C => decide ((if x.getLsbD c.val then (1 : ZMod 2) else 0) = 1))).getLsbD j := rfl
      rw [h2, h1, dite_eq_left hj]
      cases hxj : x.getLsbD j <;> simp
    by_contra hxk
    have hxk_true : x.getLsbD k = true := Bool.eq_true_of_not_eq_false hxk
    -- Dot product of row `r` with `x` is 1 at `⟨k, hk⟩` and 0 everywhere else, contradicting `horth r`!
    have hsum : (∑ c : Fin C, matBit M r c * (if x.getLsbD c.val then (1 : ZMod 2) else 0)) = 1 := by
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · rw [hinv.piv_one r ⟨k, hk⟩ hrk, hxk_true]; decide
      · intro c _ hck
        by_cases hc_piv : ∃ r' : Fin R, pivCol r' = BitVec.ofNat wordBits c.val
        · rcases hc_piv with ⟨r', hr'c⟩
          have hrne : r ≠ r' := fun h => hck (Fin.ext ((ofNat_wordBits_eq_iff
            (Nat.lt_trans c.isLt hC) (Nat.lt_trans hk hC)).mp ((h ▸ hr'c).symm.trans hrk)))
          rw [hinv.piv_zero r' r c hr'c hrne, zero_mul]
        · push Not at hc_piv
          rw [hfree c hc_piv]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Also show `bitInner (matRowBV M r) x = true` from `hsum = 1`!
    have hstep : ∀ (s : ℕ) (hs : s ≤ C),
        (∑ c : Fin s, matBit M r ⟨c.val, by omega⟩ *
          (if x.getLsbD c.val then (1 : ZMod 2) else 0)) = 1 ↔
          bitInnerBelow (matRowBV M r) x s = true := by
      intro s; induction s with
      | zero => intro _; simp [bitInnerBelow]
      | succ t ih =>
        intro ht
        rw [Fin.sum_univ_castSucc, bitInnerBelow]
        have hprev := ih (by omega)
        have hga := getLsbD_matRowBV M r ⟨t, ht⟩
        simp only [Fin.val_castSucc, Fin.val_last] at hga ⊢
        rw [hga]
        have haux : ∀ (S A : ZMod 2) (B bi : Bool),
            (S = 1 ↔ bi = true) →
            (S + A * (if B then 1 else 0) = 1 ↔ (bi ^^ (decide (A = 1) && B)) = true) := by decide
        exact haux _ _ _ _ hprev
    have hC_iff := hstep C le_rfl
    have hsum' : (∑ c : Fin C, matBit M r ⟨c.val, c.isLt⟩ *
        (if x.getLsbD c.val then (1 : ZMod 2) else 0)) = 1 := by
      simpa only [Fin.eta] using hsum
    have htrue : bitInner (matRowBV M r) x = true := hC_iff.mp hsum'
    rw [hr] at htrue
    exact Bool.false_ne_true htrue
  · push Not at hpiv
    exact hfree ⟨k, hk⟩ hpiv

private lemma bitInner_zero_r {m : ℕ} (a : BitVec m) : bitInner a 0 = false := by
  have h : ∀ k, bitInnerBelow a 0 k = false := by
    intro k; induction k with
    | zero => rfl
    | succ s ih =>
      unfold bitInnerBelow
      rw [ih]
      have h0 : (0 : BitVec m).getLsbD s = false := by
        change (0#m).getLsbD s = false; simp
      rw [h0]; simp
  exact h m

/-- **Exact Nullspace Basis Theorem for `RREFInv`**:
Every `x : BitVec C` orthogonal to all rows of `M` is the exact XOR of
`partialNullVecBV R C M pivCol f` over all free columns `f` where `x.getLsbD f = true`! -/
theorem eq_xor_partialNullVecBV_of_bitInner_zero {R C : ℕ} (hC : C < 2 ^ wordBits)
    {M : Fin (R * C) → Crypto.Word} {pivCol : Fin R → Crypto.Word}
    (hinv : RREFInv R C C M pivCol) {x : BitVec C}
    (horth : ∀ r : Fin R, bitInner (matRowBV M r) x = false) :
    let freeNulls : List (BitVec C) :=
      (List.finRange C).filterMap fun f =>
        if (∀ r : Fin R, pivCol r ≠ BitVec.ofNat wordBits f.val) then
          some (partialNullVecBV R C M pivCol f)
        else none
    x ∈ xorSpan freeNulls := by
  -- Construct the exact XOR over free columns where `x.getLsbD f = true`, and show it equals `x`
  -- AND belongs to `xorSpan freeNulls`!
  let isFree (f : Fin C) : Bool := decide (∀ r : Fin R, pivCol r ≠ BitVec.ofNat wordBits f.val)
  let freeNulls : List (BitVec C) :=
    (List.finRange C).filterMap fun f =>
      if (∀ r : Fin R, pivCol r ≠ BitVec.ofNat wordBits f.val) then
        some (partialNullVecBV R C M pivCol f)
      else none
  let y : BitVec C :=
    (List.finRange C).foldl (fun acc f =>
      if isFree f && x.getLsbD f.val then acc ^^^ partialNullVecBV R C M pivCol f else acc) 0
  have hy_mem : y ∈ xorSpan freeNulls := by
    have hgen : ∀ (l : List (Fin C)) (acc : BitVec C),
        acc ∈ xorSpan freeNulls →
        l.foldl (fun a f =>
          if isFree f && x.getLsbD f.val then a ^^^ partialNullVecBV R C M pivCol f else a) acc ∈
          xorSpan freeNulls := by
      intro l; induction l with
      | nil => intro acc hacc; exact hacc
      | cons f fs ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        apply ih
        by_cases hc : isFree f && x.getLsbD f.val
        · rw [ite_eq_left hc]
          have hf_free : ∀ r : Fin R, pivCol r ≠ BitVec.ofNat wordBits f.val :=
            of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
          have hf_in : partialNullVecBV R C M pivCol f ∈ freeNulls := by
            simp only [freeNulls, List.mem_filterMap, List.mem_finRange, true_and]
            exact ⟨f, by simp [hf_free]⟩
          exact (xorSpan_isXorSubgroup freeNulls).xor_mem acc hacc _
            (xorSpan_mem_set_xor freeNulls _ hf_in)
        · rw [ite_eq_right hc]; exact hacc
    exact hgen (List.finRange C) 0 (xorSpan_isXorSubgroup freeNulls).zero_mem
  have hy_orth : ∀ r : Fin R, bitInner (matRowBV M r) y = false := by
    intro r
    have hgen : ∀ (l : List (Fin C)) (acc : BitVec C),
        bitInner (matRowBV M r) acc = false →
        bitInner (matRowBV M r)
          (l.foldl (fun a f =>
            if isFree f && x.getLsbD f.val then a ^^^ partialNullVecBV R C M pivCol f else a) acc) = false := by
      intro l; induction l with
      | nil => intro acc hacc; exact hacc
      | cons f fs ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        apply ih
        by_cases hc : isFree f && x.getLsbD f.val
        · rw [ite_eq_left hc, bitInner_xor_right, hacc]
          have hf_free : ∀ r : Fin R, pivCol r ≠ BitVec.ofNat wordBits f.val :=
            of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
          rw [bitInner_matRowBV_partialNullVecBV hC hinv hf_free r]; rfl
        · rw [ite_eq_right hc]; exact hacc
    exact hgen (List.finRange C) 0 (bitInner_zero_r _)
  have hy_free : ∀ c : Fin C, (∀ r : Fin R, pivCol r ≠ BitVec.ofNat wordBits c.val) →
      y.getLsbD c.val = x.getLsbD c.val := by
    intro c hc_free
    have hgen : ∀ (l : List (Fin C)), l.Nodup →
        ∀ (acc : BitVec C),
        (l.foldl (fun a f =>
          if isFree f && x.getLsbD f.val then a ^^^ partialNullVecBV R C M pivCol f else a) acc).getLsbD c.val =
        if c ∈ l then acc.getLsbD c.val ^^ x.getLsbD c.val else acc.getLsbD c.val := by
      intro l; induction l with
      | nil => intro _ acc; simp
      | cons f fs ih =>
        intro hnd acc
        rcases List.nodup_cons.mp hnd with ⟨hf_not_in, hnd_fs⟩
        simp only [List.foldl_cons, List.mem_cons]
        rw [ih hnd_fs]
        by_cases hcf : c = f
        · subst hcf
          rw [ite_eq_right hf_not_in, ite_eq_left (Or.inl rfl)]
          have hfree_b : isFree c = true := decide_eq_true hc_free
          cases hxc : x.getLsbD c.val
          · simp [hfree_b]
          · simp only [hfree_b, Bool.and_self, ↓reduceIte, BitVec.getLsbD_xor,
              getLsbD_partialNullVecBV]
            have hc1 := (partialNullVecSpec_apply hC hinv hc_free c).1 rfl
            rw [hc1]
            have : decide (((1 : Crypto.Word) &&& 1) = 1) = true := by decide
            rw [this]
        · have hiff : (c = f ∨ c ∈ fs) ↔ c ∈ fs := ⟨fun h => h.resolve_left hcf, Or.inr⟩
          simp only [hiff]
          by_cases hcond : isFree f && x.getLsbD f.val
          · rw [ite_eq_left hcond, BitVec.getLsbD_xor, getLsbD_partialNullVecBV]
            have hf_free : ∀ r : Fin R, pivCol r ≠ BitVec.ofNat wordBits f.val :=
              of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
            have hc0 := (partialNullVecSpec_apply hC hinv hf_free c).2.2 hcf hc_free
            rw [hc0]
            have : decide (((0 : Crypto.Word) &&& 1) = 1) = false := by decide
            rw [this, Bool.xor_false]
          · rw [ite_eq_right hcond]
    have h := hgen (List.finRange C) (List.nodup_finRange C) 0
    rw [ite_eq_left (List.mem_finRange c)] at h
    have h0 : (0 : BitVec C).getLsbD c.val = false := by
      change (0#C).getLsbD c.val = false; simp
    rw [h0, Bool.false_xor] at h
    exact h
  have hxy_zero : x ^^^ y = 0 := by
    apply eq_zero_of_bitInner_matRowBV_and_partial_free_zero hC hinv
    · intro r; rw [bitInner_xor_right, horth r, hy_orth r]; rfl
    · intro c hc; rw [BitVec.getLsbD_xor, hy_free c hc, Bool.xor_self]
  have hxy : x = y := BitVec.xor_eq_zero_iff.mp hxy_zero
  rw [hxy]
  exact hy_mem

/-! ## 3. Exact Hidden-Subgroup Recovery via `rrefSpec` + `partialNullVecBV` -/

/-- **End-to-End `𝔽₂` RREF → Hidden Subgroup Recovery**:
For ANY `IsXorSubgroup H` (`0 < C < 2^64`) and ANY sample matrix `M : Fin (R * C) → Crypto.Word`
whose rows span `xorOrth H`, running `rrefSpec R C M` (the exact denotation of `rrefProc`) and
collecting `partialNullVecBV` for all free columns (the exact denotation of `rrefNullVecProc`)
produces a generator list whose `xorSpan` equals **`H` identically**! -/
theorem xorSpan_rref_nullspace_eq_hidden {R C : ℕ} (hCpos : 0 < C) (hC : C < 2 ^ wordBits)
    {H : Finset (BitVec C)} (hH : IsXorSubgroup H)
    {M : Fin (R * C) → Crypto.Word}
    (hspan : xorSpan (List.ofFn (matRowBV M)) = xorOrth H) :
    let res := rrefSpec R C M
    let freeNulls : List (BitVec C) :=
      (List.finRange C).filterMap fun f =>
        if (∀ r : Fin R, res.2 r ≠ BitVec.ofNat wordBits f.val) then
          some (partialNullVecBV R C res.1 res.2 f)
        else none
    xorSpan freeNulls = H := by
  set res := rrefSpec R C M
  have hinv : RREFInv R C C res.1 res.2 := rrefInv_rrefSpec hC M
  have hspan' : xorSpan (List.ofFn (matRowBV res.1)) = xorOrth H :=
    (xorSpan_rrefSpec M).trans hspan
  have horth_eq : xorOrth (xorSpan (List.ofFn (matRowBV res.1))) = H :=
    xorOrth_xorSpan_eq_of_eq hCpos hH hspan'
  let freeNulls : List (BitVec C) :=
    (List.finRange C).filterMap fun f =>
      if (∀ r : Fin R, res.2 r ≠ BitVec.ofNat wordBits f.val) then
        some (partialNullVecBV R C res.1 res.2 f)
      else none
  have hmem_orth_iff : ∀ x : BitVec C, x ∈ xorOrth (xorSpan (List.ofFn (matRowBV res.1))) ↔
      ∀ r : Fin R, bitInner (matRowBV res.1 r) x = false := by
    intro x
    simp only [xorOrth, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx r
      rw [bitInner_comm]
      exact hx (matRowBV res.1 r) (xorSpan_mem_set_xor _ _ (List.mem_ofFn.mpr ⟨r, rfl⟩))
    · intro hx y hy
      have hgen : ∀ (l : List (BitVec C)), (∀ u ∈ l, bitInner x u = false) →
          ∀ z ∈ xorSpan l, bitInner x z = false := by
        intro l; induction l with
        | nil =>
          intro _ z hz
          simp only [xorSpan, Finset.mem_singleton] at hz; subst hz
          exact bitInner_zero_r x
        | cons a as ih =>
          intro hall z hz
          simp only [xorSpan, Finset.mem_union, Finset.mem_image] at hz
          rcases hz with hz | ⟨w, hw, rfl⟩
          · exact ih (fun u hu => hall u (List.mem_cons_of_mem a hu)) z hz
          · rw [bitInner_xor_right, ih (fun u hu => hall u (List.mem_cons_of_mem a hu)) w hw,
              hall a (List.mem_cons_self ..)]; rfl
      exact hgen (List.ofFn (matRowBV res.1))
        (fun u hu => by rcases List.mem_ofFn.mp hu with ⟨r, rfl⟩; rw [bitInner_comm]; exact hx r) y hy
  apply Finset.Subset.antisymm
  · rw [← horth_eq]
    intro x hx
    have hsub : ∀ v ∈ freeNulls, v ∈ xorOrth (xorSpan (List.ofFn (matRowBV res.1))) := by
      intro v hv
      simp only [freeNulls, List.mem_filterMap, List.mem_finRange, true_and] at hv
      rcases hv with ⟨f, hf⟩
      by_cases hfr : ∀ r : Fin R, res.2 r ≠ BitVec.ofNat wordBits f.val
      · rw [ite_eq_left hfr] at hf
        injection hf with hf
        subst hf
        exact (hmem_orth_iff _).mpr (bitInner_matRowBV_partialNullVecBV hC hinv hfr)
      · rw [ite_eq_right hfr] at hf
        cases hf
    have hgen : ∀ (l : List (BitVec C)),
        (∀ v ∈ l, v ∈ xorOrth (xorSpan (List.ofFn (matRowBV res.1)))) →
        ∀ z ∈ xorSpan l, z ∈ xorOrth (xorSpan (List.ofFn (matRowBV res.1))) := by
      intro l; induction l with
      | nil =>
        intro _ z hz
        simp only [xorSpan, Finset.mem_singleton] at hz; subst hz
        exact (xorOrth_isXorSubgroup _).zero_mem
      | cons a as ih =>
        intro hall z hz
        simp only [xorSpan, Finset.mem_union, Finset.mem_image] at hz
        rcases hz with hz | ⟨w, hw, rfl⟩
        · exact ih (fun u hu => hall u (List.mem_cons_of_mem a hu)) z hz
        · exact (xorOrth_isXorSubgroup _).xor_mem w
            (ih (fun u hu => hall u (List.mem_cons_of_mem a hu)) w hw)
            a (hall a (List.mem_cons_self ..))
    exact hgen freeNulls hsub x hx
  · rw [← horth_eq]
    intro x hx
    exact eq_xor_partialNullVecBV_of_bitInner_zero hC hinv ((hmem_orth_iff x).mp hx)

end QL.MLKEMn256

end
