/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectNullspaceSpan

/-!
# Executable `Crypto.Lang` In-Place `𝔽₂` Gauss-Jordan RREF (`rrefProc`)

Implements no-swap in-place Gauss-Jordan row reduction over `𝔽₂` on an `R × C` bit-matrix
`M : vec (R * C)` (entries in `{0, 1}` via `&&& 1`) together with a pivot-column map
`pivCol : vec R` (where `pivCol[r] = c < C` if row `r` has its pivot in column `c`, and
`pivCol[r] = C` if row `r` is an unpivoted zero row):

1. **`rrefColProc` & `rrefProc`**: executable `Crypto.Lang` procedures performing column-by-column
   Gauss-Jordan elimination with zero runtime array indexing.
2. **`den_rrefProc`**: exact denotational equivalence with pure `rrefSpec`.
3. **`xorSpan_rrefSpec`**: exact `𝔽₂` row-span invariance:
   `xorSpan (List.ofFn (matRowBV (rrefSpec R C M).1)) = xorSpan (List.ofFn (matRowBV M))`.
4. **`isPartialRREF_rrefSpec`**: output satisfies `IsPartialRREF` (distinct pivot columns,
   `1` at `(r, pivCol r)`, `0` in all other rows of column `pivCol r`, and every unpivoted
   row with `pivCol r = C` is identically zero).
5. **`rrefNullVec_span_xorOrth`**: combining `rrefSpec` with `MLKEMDirectNullspaceSpan`,
   the free-column nullspace vectors `rrefNullVecBV` form an exact `𝔽₂` spanning basis of
   `xorOrth (xorSpan (List.ofFn (matRowBV M)))`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang

/-! ## 1. Pure No-Swap `𝔽₂` Gauss-Jordan RREF Specification -/

/-- XOR row `p` into row `i` (masked to `{0, 1}`) in an `R × C` word-packed bit-matrix. -/
@[expose] def xorRowSpec (R C : ℕ) (M : Fin (R * C) → Crypto.Word) (p i : Fin R) :
    Fin (R * C) → Crypto.Word :=
  fun idx =>
    if idx.val / C = i.val then
      (M idx ^^^ M ⟨p.val * C + idx.val % C, by
        have hC : 0 < C := by
          by_contra h0; push Not at h0
          have hC0 : C = 0 := Nat.le_zero.mp h0
          rw [hC0, Nat.mul_zero] at idx; exact Fin.elim0 idx
        have hmod : idx.val % C < C := Nat.mod_lt _ hC
        nlinarith [p.isLt]⟩) &&& 1
    else M idx

/-- Eliminate column `c` from all rows `i ≠ p` using pivot row `p`. -/
@[expose] def elimColSpec (R C : ℕ) (M : Fin (R * C) → Crypto.Word) (p : Fin R) (c : Fin C) :
    Fin (R * C) → Crypto.Word :=
  fun idx =>
    let i : Fin R := ⟨idx.val / C, by
      have hC : 0 < C := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
      exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using idx.isLt)⟩
    if i ≠ p ∧ (M ⟨i.val * C + c.val, by nlinarith [i.isLt, c.isLt]⟩ &&& 1) = 1 then
      (M idx ^^^ M ⟨p.val * C + idx.val % C, by
        have hC : 0 < C := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
        have hmod : idx.val % C < C := Nat.mod_lt _ hC
        nlinarith [p.isLt]⟩) &&& 1
    else M idx

/-- Single-step scan of row `p` for column `c` in `rrefColProc`. -/
@[expose] def rrefRowStep (R C : ℕ) (c : Fin C)
    (st : (Fin (R * C) → Crypto.Word) × (Fin R → Crypto.Word) × Crypto.Word) (p : Fin R) :
    (Fin (R * C) → Crypto.Word) × (Fin R → Crypto.Word) × Crypto.Word :=
  let (M, pivCol, found) := st
  if found = 0 ∧ pivCol p = BitVec.ofNat wordBits C ∧
      (M ⟨p.val * C + c.val, by nlinarith [p.isLt, c.isLt]⟩ &&& 1) = 1 then
    (elimColSpec R C M p c, Function.update pivCol p (BitVec.ofNat wordBits c.val), 1)
  else
    (M, pivCol, found)

/-- Pure column-`c` step of no-swap Gauss-Jordan RREF. -/
@[expose] def rrefColSpec (R C : ℕ) (c : Fin C)
    (st : (Fin (R * C) → Crypto.Word) × (Fin R → Crypto.Word)) :
    (Fin (R * C) → Crypto.Word) × (Fin R → Crypto.Word) :=
  let res := Fin.foldl R (rrefRowStep R C c) (st.1, st.2, 0)
  (res.1, res.2.1)

/-- Pure full Gauss-Jordan RREF over all columns `c = 0, ..., C - 1`. -/
@[expose] def rrefSpec (R C : ℕ) (M : Fin (R * C) → Crypto.Word) :
    (Fin (R * C) → Crypto.Word) × (Fin R → Crypto.Word) :=
  Fin.foldl C (fun st c => rrefColSpec R C c st) (M, fun _ => BitVec.ofNat wordBits C)

/-! ## 2. `matBit` & Row-Span Properties of `elimColSpec` -/

private lemma bitAndOne_eq (x : Crypto.Word) : x &&& 1 = 0 ∨ x &&& 1 = 1 := by
  by_cases h : x.getLsbD 0 = true
  · right
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_one]
    cases k with
    | zero => simp [h]
    | succ k' => simp
  · left
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_one, BitVec.getLsbD_zero]
    cases k with
    | zero =>
      have h0 : x.getLsbD 0 = false := Bool.eq_false_iff.mpr h
      simpa using h0
    | succ k' => simp

lemma bitAndOne_xor_zmod2 (a b : Crypto.Word) :
    (if ((a ^^^ b) &&& 1) = 0 then (0 : ZMod 2) else 1) =
      (if (a &&& 1) = 0 then (0 : ZMod 2) else 1) +
      (if (b &&& 1) = 0 then (0 : ZMod 2) else 1) := by
  have h0a := bitAndOne_eq a
  have h0b := bitAndOne_eq b
  have hdist : (a ^^^ b) &&& 1 = (a &&& 1) ^^^ (b &&& 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases a.getLsbD k <;> cases b.getLsbD k <;> cases (1 : Crypto.Word).getLsbD k <;> rfl
  rw [hdist]
  rcases h0a with ha | ha <;> rcases h0b with hb | hb <;> rw [ha, hb] <;> decide

lemma matBit_elimColSpec {R C : ℕ} (M : Fin (R * C) → Crypto.Word) (p : Fin R) (c : Fin C)
    (i : Fin R) (j : Fin C) :
    matBit (elimColSpec R C M p c) i j =
      if i ≠ p ∧ matBit M i c = 1 then matBit M i j + matBit M p j else matBit M i j := by
  have hC : 0 < C := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hdiv : (i.val * C + j.val) / C = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * C + j.val) % C = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hbit_eq : ∀ x : Crypto.Word, ((x &&& 1) = 1) ↔ (if (x &&& 1) = 0 then (0 : ZMod 2) else 1) = 1 := by
    intro x
    rcases bitAndOne_eq x with hx | hx <;> rw [hx] <;> decide
  by_cases hcond : i ≠ p ∧ (M ⟨i.val * C + c.val, by nlinarith [i.isLt, c.isLt]⟩ &&& 1) = 1
  · have hcond' : i ≠ p ∧ matBit M i c = 1 := ⟨hcond.1, (hbit_eq _).mp hcond.2⟩
    rw [ite_eq_left hcond']
    simp only [matBit, elimColSpec, hdiv, hmod, Fin.eta]
    rw [ite_eq_left hcond]
    have hand : ((M ⟨i.val * C + j.val, by nlinarith [i.isLt, j.isLt]⟩ ^^^
        M ⟨p.val * C + j.val, by nlinarith [p.isLt, j.isLt]⟩) &&& 1) &&& 1 =
        (M ⟨i.val * C + j.val, by nlinarith [i.isLt, j.isLt]⟩ ^^^
        M ⟨p.val * C + j.val, by nlinarith [p.isLt, j.isLt]⟩) &&& 1 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_and, Bool.and_assoc, Bool.and_self]
    rw [hand]
    exact bitAndOne_xor_zmod2 _ _
  · have hcond' : ¬(i ≠ p ∧ matBit M i c = 1) := by
      intro ⟨h1, h2⟩; exact hcond ⟨h1, (hbit_eq _).mpr h2⟩
    rw [ite_eq_right hcond']
    simp only [matBit, elimColSpec, hdiv, hmod, Fin.eta]
    rw [ite_eq_right hcond]

lemma matRowBV_elimColSpec {R C : ℕ} (M : Fin (R * C) → Crypto.Word) (p : Fin R) (c : Fin C)
    (i : Fin R) :
    matRowBV (elimColSpec R C M p c) i =
      if i ≠ p ∧ matBit M i c = 1 then matRowBV M i ^^^ matRowBV M p else matRowBV M i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 := getLsbD_matRowBV (elimColSpec R C M p c) i ⟨j, hj⟩
  have h2 := getLsbD_matRowBV M i ⟨j, hj⟩
  have h3 := getLsbD_matRowBV M p ⟨j, hj⟩
  simp only at h1 h2 h3
  rw [h1]
  by_cases hcond : i ≠ p ∧ matBit M i c = 1
  · rw [ite_eq_left hcond, BitVec.getLsbD_xor, h2, h3,
      matBit_elimColSpec, ite_eq_left hcond]
    generalize matBit M i ⟨j, hj⟩ = a
    generalize matBit M p ⟨j, hj⟩ = b
    fin_cases a <;> fin_cases b <;> decide
  · rw [ite_eq_right hcond, h2, matBit_elimColSpec, ite_eq_right hcond]

/-- Any `x` in `xorSpan (List.ofFn f)` when every `f i` is in `xorSpan (List.ofFn g)` implies
`xorSpan (List.ofFn f) ⊆ xorSpan (List.ofFn g)`. -/
lemma xorSpan_subset_of_mem_all {m : ℕ} {xs ys : List (BitVec m)}
    (h : ∀ x ∈ xs, x ∈ xorSpan ys) : xorSpan xs ⊆ xorSpan ys := by
  induction xs with
  | nil =>
    intro z hz
    simp only [xorSpan, Finset.mem_singleton] at hz
    subst hz
    exact (xorSpan_isXorSubgroup ys).zero_mem
  | cons a as ih =>
    intro z hz
    simp only [xorSpan, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with hz | ⟨w, hw, rfl⟩
    · exact ih (fun x hx => h x (List.mem_cons_of_mem a hx)) hz
    · exact (xorSpan_isXorSubgroup ys).xor_mem w
        (ih (fun x hx => h x (List.mem_cons_of_mem a hx)) hw)
        a (h a (List.mem_cons_self ..))

/-- `elimColSpec` preserves the `𝔽₂` row span `xorSpan` identically! -/
theorem xorSpan_elimColSpec {R C : ℕ} (M : Fin (R * C) → Crypto.Word) (p : Fin R) (c : Fin C) :
    xorSpan (List.ofFn (matRowBV (elimColSpec R C M p c))) =
      xorSpan (List.ofFn (matRowBV M)) := by
  have hp_mem : matRowBV M p ∈ xorSpan (List.ofFn (matRowBV M)) :=
    xorSpan_mem_set_xor _ _ (List.mem_ofFn.mpr ⟨p, rfl⟩)
  have hp_eq : matRowBV (elimColSpec R C M p c) p = matRowBV M p := by
    rw [matRowBV_elimColSpec, ite_eq_right (by intro h; exact h.1 rfl)]
  have hp_mem' : matRowBV M p ∈ xorSpan (List.ofFn (matRowBV (elimColSpec R C M p c))) := by
    rw [← hp_eq]
    exact xorSpan_mem_set_xor _ _ (List.mem_ofFn.mpr ⟨p, rfl⟩)
  apply Finset.Subset.antisymm
  · apply xorSpan_subset_of_mem_all
    intro x hx
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    rw [matRowBV_elimColSpec]
    by_cases hcond : i ≠ p ∧ matBit M i c = 1
    · rw [ite_eq_left hcond]
      exact (xorSpan_isXorSubgroup _).xor_mem _
        (xorSpan_mem_set_xor _ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)) _ hp_mem
    · rw [ite_eq_right hcond]
      exact xorSpan_mem_set_xor _ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · apply xorSpan_subset_of_mem_all
    intro x hx
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    have hi_mem' : matRowBV (elimColSpec R C M p c) i ∈
        xorSpan (List.ofFn (matRowBV (elimColSpec R C M p c))) :=
      xorSpan_mem_set_xor _ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    by_cases hcond : i ≠ p ∧ matBit M i c = 1
    · have hrec : matRowBV M i = matRowBV (elimColSpec R C M p c) i ^^^ matRowBV M p := by
        rw [matRowBV_elimColSpec, ite_eq_left hcond, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      rw [hrec]
      exact (xorSpan_isXorSubgroup _).xor_mem _ hi_mem' _ hp_mem'
    · have hrec : matRowBV M i = matRowBV (elimColSpec R C M p c) i := by
        rw [matRowBV_elimColSpec, ite_eq_right hcond]
      rw [hrec]
      exact hi_mem'

/-! ## 3. RREF Loop Invariant for `rrefColSpec` and `rrefSpec` -/

/-- Partial RREF invariant after processing columns `0, ..., col - 1`. -/
structure RREFInv (R C col : ℕ) (M : Fin (R * C) → Crypto.Word)
    (pivCol : Fin R → Crypto.Word) : Prop where
  /-- Every `pivCol r` is either `C` (unpivoted) or `< col` (pivoted). -/
  piv_range : ∀ r : Fin R,
    pivCol r = BitVec.ofNat wordBits C ∨
      ∃ j : Fin C, j.val < col ∧ pivCol r = BitVec.ofNat wordBits j.val
  /-- Distinct pivoted rows have distinct pivot columns. -/
  piv_inj : ∀ r₁ r₂ : Fin R, ∀ j : Fin C,
    pivCol r₁ = BitVec.ofNat wordBits j.val →
    pivCol r₂ = BitVec.ofNat wordBits j.val → r₁ = r₂
  /-- Pivoted row `r` with pivot `j` has `matBit M r j = 1`. -/
  piv_one : ∀ r : Fin R, ∀ j : Fin C,
    pivCol r = BitVec.ofNat wordBits j.val → matBit M r j = 1
  /-- Every other row `r' ≠ r` has `matBit M r' j = 0`. -/
  piv_zero : ∀ r r' : Fin R, ∀ j : Fin C,
    pivCol r = BitVec.ofNat wordBits j.val → r' ≠ r → matBit M r' j = 0
  /-- Unpivoted rows (`pivCol r = C`) are zero in all columns `j < col`. -/
  unpiv_zero : ∀ r : Fin R, ∀ j : Fin C,
    pivCol r = BitVec.ofNat wordBits C → j.val < col → matBit M r j = 0

lemma ofNat_wordBits_eq_iff {a b : ℕ} (ha : a < 2 ^ wordBits) (hb : b < 2 ^ wordBits) :
    BitVec.ofNat wordBits a = BitVec.ofNat wordBits b ↔ a = b := by
  constructor
  · intro h
    have hto := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hto
    exact hto
  · intro h; subst h; rfl

lemma rrefRowStep_found_one {R C : ℕ} (c : Fin C)
    (M : Fin (R * C) → Crypto.Word) (pivCol : Fin R → Crypto.Word) (p : Fin R) :
    rrefRowStep R C c (M, pivCol, 1) p = (M, pivCol, 1) := by
  simp only [rrefRowStep]
  have h10 : (1 : Crypto.Word) ≠ 0 := by decide
  rw [ite_eq_right (fun h => h10 h.1)]

lemma foldl_rrefRowStep_found_one {R C : ℕ} (c : Fin C) :
    ∀ (m : ℕ) (hm : m ≤ R) (M : Fin (R * C) → Crypto.Word) (pivCol : Fin R → Crypto.Word),
      Fin.foldl m (fun st (p : Fin m) => rrefRowStep R C c st ⟨p.val, by omega⟩) (M, pivCol, 1) =
        (M, pivCol, 1) := by
  intro m; induction m with
  | zero => intro _ _ _; simp
  | succ s ih =>
    intro hs M pivCol
    rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega) M pivCol]
    exact rrefRowStep_found_one c M pivCol ⟨s, hs⟩

/-- Characterization of `rrefColSpec`: either some unpivoted row `p` has `matBit M p c = 1`
(in which case `rrefColSpec` pivots on that `p`), or NO unpivoted row has `matBit M p c = 1`
(in which case `rrefColSpec` is the identity). -/
lemma rrefColSpec_cases {R C : ℕ} (c : Fin C)
    (M : Fin (R * C) → Crypto.Word) (pivCol : Fin R → Crypto.Word) :
    (∃ p : Fin R, pivCol p = BitVec.ofNat wordBits C ∧ matBit M p c = 1 ∧
      rrefColSpec R C c (M, pivCol) =
        (elimColSpec R C M p c, Function.update pivCol p (BitVec.ofNat wordBits c.val))) ∨
    ((∀ p : Fin R, pivCol p = BitVec.ofNat wordBits C → matBit M p c = 0) ∧
      rrefColSpec R C c (M, pivCol) = (M, pivCol)) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ R),
      (∃ p : Fin R, p.val < m ∧ pivCol p = BitVec.ofNat wordBits C ∧ matBit M p c = 1 ∧
        Fin.foldl m (fun st (q : Fin m) => rrefRowStep R C c st ⟨q.val, by omega⟩) (M, pivCol, 0) =
          (elimColSpec R C M p c, Function.update pivCol p (BitVec.ofNat wordBits c.val), 1)) ∨
      ((∀ p : Fin R, p.val < m → pivCol p = BitVec.ofNat wordBits C → matBit M p c = 0) ∧
        Fin.foldl m (fun st (q : Fin m) => rrefRowStep R C c st ⟨q.val, by omega⟩) (M, pivCol, 0) =
          (M, pivCol, 0)) := by
    intro m; induction m with
    | zero =>
      intro _
      right
      exact ⟨fun p hp => absurd hp (Nat.not_lt_zero _), by simp⟩
    | succ s ih =>
      intro hs
      rcases ih (by omega) with ⟨p, hp_lt, hp_unpiv, hp_one, hfold⟩ | ⟨hzero, hfold⟩
      · left
        refine ⟨p, by omega, hp_unpiv, hp_one, ?_⟩
        rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [hfold]
        exact rrefRowStep_found_one c _ _ ⟨s, hs⟩
      · rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [hfold]
        simp only [rrefRowStep]
        by_cases hcond : pivCol ⟨s, hs⟩ = BitVec.ofNat wordBits C ∧
            (M ⟨s * C + c.val, by nlinarith [hs, c.isLt]⟩ &&& 1) = 1
        · left
          have hmb : matBit M ⟨s, hs⟩ c = 1 := by
            simp only [matBit]; rw [hcond.2]; decide
          refine ⟨⟨s, hs⟩, Nat.lt_succ_self s, hcond.1, hmb, ?_⟩
          rw [ite_eq_left ⟨trivial, hcond.1, hcond.2⟩]
        · right
          refine ⟨?_, ?_⟩
          · intro p hp_lt hp_unpiv
            by_cases hps : p.val < s
            · exact hzero p hps hp_unpiv
            · have hpeq : p = ⟨s, hs⟩ := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hps) hp_lt)
              subst hpeq
              have hne1 : (M ⟨s * C + c.val, by nlinarith [hs, c.isLt]⟩ &&& 1) ≠ 1 :=
                fun h1 => hcond ⟨hp_unpiv, h1⟩
              have h0 : (M ⟨s * C + c.val, by nlinarith [hs, c.isLt]⟩ &&& 1) = 0 :=
                (bitAndOne_eq _).resolve_right hne1
              simp only [matBit, h0, ↓reduceIte]
          · rw [ite_eq_right (fun h => hcond ⟨h.2.1, h.2.2⟩)]
  rcases hgen R le_rfl with ⟨p, _, hp_unpiv, hp_one, hfold⟩ | ⟨hzero, hfold⟩
  · left
    refine ⟨p, hp_unpiv, hp_one, ?_⟩
    simp only [rrefColSpec]
    have hfold' : Fin.foldl R (rrefRowStep R C c) (M, pivCol, 0) =
        (elimColSpec R C M p c, Function.update pivCol p (BitVec.ofNat wordBits c.val), 1) := by
      simpa only [Fin.eta] using hfold
    rw [hfold']
  · right
    refine ⟨fun p hp => hzero p p.isLt hp, ?_⟩
    simp only [rrefColSpec]
    have hfold' : Fin.foldl R (rrefRowStep R C c) (M, pivCol, 0) = (M, pivCol, 0) := by
      simpa only [Fin.eta] using hfold
    rw [hfold']

/-- `rrefColSpec` preserves `xorSpan` identically! -/
theorem xorSpan_rrefColSpec {R C : ℕ} (c : Fin C)
    (M : Fin (R * C) → Crypto.Word) (pivCol : Fin R → Crypto.Word) :
    xorSpan (List.ofFn (matRowBV (rrefColSpec R C c (M, pivCol)).1)) =
      xorSpan (List.ofFn (matRowBV M)) := by
  rcases rrefColSpec_cases c M pivCol with ⟨p, _, _, heq⟩ | ⟨_, heq⟩
  · rw [heq]; exact xorSpan_elimColSpec M p c
  · rw [heq]

/-- Full `rrefSpec` preserves `xorSpan` identically! -/
theorem xorSpan_rrefSpec {R C : ℕ} (M : Fin (R * C) → Crypto.Word) :
    xorSpan (List.ofFn (matRowBV (rrefSpec R C M).1)) =
      xorSpan (List.ofFn (matRowBV M)) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ C),
      xorSpan (List.ofFn (matRowBV (Fin.foldl m (fun st (c : Fin m) =>
        rrefColSpec R C ⟨c.val, by omega⟩ st) (M, fun _ => BitVec.ofNat wordBits C)).1)) =
      xorSpan (List.ofFn (matRowBV M)) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      set st := Fin.foldl s (fun st (c : Fin s) =>
        rrefColSpec R C ⟨c.val, by omega⟩ st) (M, fun _ => BitVec.ofNat wordBits C)
      have h1 := xorSpan_rrefColSpec ⟨s, hs⟩ st.1 st.2
      rw [Prod.mk.eta] at h1
      exact h1.trans (ih (by omega))
  simpa only [rrefSpec, Fin.eta] using hgen C le_rfl

/-- `rrefColSpec` advances `RREFInv R C c` to `RREFInv R C (c + 1)`. -/
theorem rrefInv_rrefColSpec {R C : ℕ} (hC : C < 2 ^ wordBits) (c : Fin C)
    {M : Fin (R * C) → Crypto.Word} {pivCol : Fin R → Crypto.Word}
    (hinv : RREFInv R C c.val M pivCol) :
    RREFInv R C (c.val + 1) (rrefColSpec R C c (M, pivCol)).1
      (rrefColSpec R C c (M, pivCol)).2 := by
  rcases rrefColSpec_cases c M pivCol with ⟨p, hp_unpiv, hp_one, heq⟩ | ⟨hzero, heq⟩
  · rw [heq]
    have hC_ne : ∀ j : Fin C, BitVec.ofNat wordBits C ≠ BitVec.ofNat wordBits j.val := by
      intro j h
      have := (ofNat_wordBits_eq_iff hC (Nat.lt_trans j.isLt hC)).mp h
      omega
    have hc_lt : c.val < 2 ^ wordBits := Nat.lt_trans c.isLt hC
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r
      by_cases hrp : r = p
      · subst hrp
        right
        exact ⟨c, Nat.lt_succ_self c.val, by simp⟩
      · simp only [Function.update_of_ne hrp]
        rcases hinv.piv_range r with h | ⟨j, hj, hpr⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hpr⟩
    · intro r₁ r₂ j h₁ h₂
      have hj_lt : j.val < 2 ^ wordBits := Nat.lt_trans j.isLt hC
      by_cases h1p : r₁ = p <;> by_cases h2p : r₂ = p
      · rw [h1p, h2p]
      · subst h1p
        simp only [Function.update_self, Function.update_of_ne h2p] at h₁ h₂
        have hcj : c.val = j.val := (ofNat_wordBits_eq_iff hc_lt hj_lt).mp h₁
        rcases hinv.piv_range r₂ with h2C | ⟨j', hj', h2j'⟩
        · exact absurd (h2C.symm.trans h₂) (hC_ne j)
        · have hj'j : j'.val = j.val :=
            (ofNat_wordBits_eq_iff (Nat.lt_trans j'.isLt hC) hj_lt).mp (h2j'.symm.trans h₂)
          omega
      · subst h2p
        simp only [Function.update_self, Function.update_of_ne h1p] at h₁ h₂
        have hcj : c.val = j.val := (ofNat_wordBits_eq_iff hc_lt hj_lt).mp h₂
        rcases hinv.piv_range r₁ with h1C | ⟨j', hj', h1j'⟩
        · exact absurd (h1C.symm.trans h₁) (hC_ne j)
        · have hj'j : j'.val = j.val :=
            (ofNat_wordBits_eq_iff (Nat.lt_trans j'.isLt hC) hj_lt).mp (h1j'.symm.trans h₁)
          omega
      · simp only [Function.update_of_ne h1p, Function.update_of_ne h2p] at h₁ h₂
        exact hinv.piv_inj r₁ r₂ j h₁ h₂
    · intro r j hrj
      have hj_lt : j.val < 2 ^ wordBits := Nat.lt_trans j.isLt hC
      rw [matBit_elimColSpec]
      by_cases hrp : r = p
      · subst hrp
        simp only [Function.update_self] at hrj
        have hcj : c = j := Fin.ext ((ofNat_wordBits_eq_iff hc_lt hj_lt).mp hrj)
        subst hcj
        rw [ite_eq_right (fun h => h.1 rfl)]
        exact hp_one
      · simp only [Function.update_of_ne hrp] at hrj
        have hj_lt_c : j.val < c.val := by
          rcases hinv.piv_range r with hC' | ⟨j', hj', hrj'⟩
          · exact absurd (hC'.symm.trans hrj) (hC_ne j)
          · have : j'.val = j.val :=
              (ofNat_wordBits_eq_iff (Nat.lt_trans j'.isLt hC) hj_lt).mp (hrj'.symm.trans hrj)
            omega
        have hpj0 : matBit M p j = 0 := hinv.unpiv_zero p j hp_unpiv hj_lt_c
        have hrj1 : matBit M r j = 1 := hinv.piv_one r j hrj
        by_cases hcond : r ≠ p ∧ matBit M r c = 1
        · rw [ite_eq_left hcond, hrj1, hpj0, add_zero]
        · rw [ite_eq_right hcond, hrj1]
    · intro r r' j hrj hne
      have hj_lt : j.val < 2 ^ wordBits := Nat.lt_trans j.isLt hC
      rw [matBit_elimColSpec]
      by_cases hrp : r = p
      · subst hrp
        simp only [Function.update_self] at hrj
        have hcj : c = j := Fin.ext ((ofNat_wordBits_eq_iff hc_lt hj_lt).mp hrj)
        subst hcj
        by_cases hr'1 : matBit M r' c = 1
        · rw [ite_eq_left ⟨hne, hr'1⟩, hr'1, hp_one]; decide
        · rw [ite_eq_right (fun h => hr'1 h.2)]
          have : matBit M r' c = 0 ∨ matBit M r' c = 1 := by
            generalize matBit M r' c = z; fin_cases z; exact Or.inl rfl; exact Or.inr rfl
          rcases this with h0 | h1
          · exact h0
          · exact absurd h1 hr'1
      · simp only [Function.update_of_ne hrp] at hrj
        have hj_lt_c : j.val < c.val := by
          rcases hinv.piv_range r with hC' | ⟨j', hj', hrj'⟩
          · exact absurd (hC'.symm.trans hrj) (hC_ne j)
          · have : j'.val = j.val :=
              (ofNat_wordBits_eq_iff (Nat.lt_trans j'.isLt hC) hj_lt).mp (hrj'.symm.trans hrj)
            omega
        have hpj0 : matBit M p j = 0 := hinv.unpiv_zero p j hp_unpiv hj_lt_c
        have hr'j0 : matBit M r' j = 0 := hinv.piv_zero r r' j hrj hne
        by_cases hcond : r' ≠ p ∧ matBit M r' c = 1
        · rw [ite_eq_left hcond, hr'j0, hpj0, add_zero]
        · rw [ite_eq_right hcond, hr'j0]
    · intro r j hrC hj_lt
      have hrp : r ≠ p := by
        intro h; subst h
        simp only [Function.update_self] at hrC
        exact hC_ne c hrC.symm
      simp only [Function.update_of_ne hrp] at hrC
      rw [matBit_elimColSpec]
      by_cases hjc : j.val = c.val
      · have hjeq : j = c := Fin.ext hjc
        subst hjeq
        by_cases hrc1 : matBit M r j = 1
        · rw [ite_eq_left ⟨hrp, hrc1⟩, hrc1, hp_one]; decide
        · rw [ite_eq_right (fun h => hrc1 h.2)]
          have : matBit M r j = 0 ∨ matBit M r j = 1 := by
            generalize matBit M r j = z; fin_cases z; exact Or.inl rfl; exact Or.inr rfl
          rcases this with h0 | h1
          · exact h0
          · exact absurd h1 hrc1
      · have hj_lt_c : j.val < c.val := by omega
        have hrj0 : matBit M r j = 0 := hinv.unpiv_zero r j hrC hj_lt_c
        have hpj0 : matBit M p j = 0 := hinv.unpiv_zero p j hp_unpiv hj_lt_c
        by_cases hcond : r ≠ p ∧ matBit M r c = 1
        · rw [ite_eq_left hcond, hrj0, hpj0, add_zero]
        · rw [ite_eq_right hcond, hrj0]
  · rw [heq]
    refine ⟨?_, hinv.piv_inj, hinv.piv_one, hinv.piv_zero, ?_⟩
    · intro r
      rcases hinv.piv_range r with h | ⟨j, hj, hpr⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hpr⟩
    · intro r j hrC hj_lt
      by_cases hjc : j.val = c.val
      · have hjeq : j = c := Fin.ext hjc
        subst hjeq
        exact hzero r hrC
      · exact hinv.unpiv_zero r j hrC (by omega)

/-- Full `rrefSpec` satisfies `RREFInv R C C`: every pivoted row has a unique pivot column with
`1` at `(r, pivCol r)` and `0` in all other rows of that column, and every unpivoted row
(`pivCol r = C`) is identically the zero row! -/
theorem rrefInv_rrefSpec {R C : ℕ} (hC : C < 2 ^ wordBits) (M : Fin (R * C) → Crypto.Word) :
    RREFInv R C C (rrefSpec R C M).1 (rrefSpec R C M).2 := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ C),
      RREFInv R C m
        (Fin.foldl m (fun st (c : Fin m) =>
          rrefColSpec R C ⟨c.val, by omega⟩ st) (M, fun _ => BitVec.ofNat wordBits C)).1
        (Fin.foldl m (fun st (c : Fin m) =>
          rrefColSpec R C ⟨c.val, by omega⟩ st) (M, fun _ => BitVec.ofNat wordBits C)).2 := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨fun _ => Or.inl rfl, ?_, ?_, ?_, fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
      · intro r₁ _ j h₁ _
        have := (ofNat_wordBits_eq_iff hC (Nat.lt_trans j.isLt hC)).mp h₁
        omega
      · intro _ j h₁
        have := (ofNat_wordBits_eq_iff hC (Nat.lt_trans j.isLt hC)).mp h₁
        omega
      · intro _ _ j h₁ _
        have := (ofNat_wordBits_eq_iff hC (Nat.lt_trans j.isLt hC)).mp h₁
        omega
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      set st := Fin.foldl s (fun st (c : Fin s) =>
        rrefColSpec R C ⟨c.val, by omega⟩ st) (M, fun _ => BitVec.ofNat wordBits C)
      have h1 := rrefInv_rrefColSpec hC ⟨s, hs⟩ (ih (by omega))
      rw [Prod.mk.eta] at h1
      exact h1
  simpa only [rrefSpec, Fin.eta] using hgen C le_rfl

/-! ## 4. Executable `Crypto.Lang` Procedures `rrefColProc` & `rrefProc` -/

/-- Executable `Crypto.Lang` procedure performing column `c` of no-swap Gauss-Jordan RREF. -/
@[expose] proc rrefColProc (R C c : ℕ) (hc : c < C)
    (var M : vec (R * C))
    (var pivCol : vec R)
    (var found : word)
    using Arity.empty.withCoin.qsig :=
  found := 0
  for p in range R do
    if found = 0 then
      if pivCol[p] = (C : Crypto.Word) then
        if (M[p * C + c] &&& 1) = 1 then
          found := 1
          pivCol[p] := (c : Crypto.Word)
          for i in range R do
            if i ≠ p then
              if (M[i * C + c] &&& 1) = 1 then
                for k in range C do
                  M[i * C + k] := (M[i * C + k] ^^^ M[p * C + k]) &&& 1

/-- Executable `Crypto.Lang` procedure performing full in-place no-swap `𝔽₂` Gauss-Jordan RREF
on an `R × C` bit-matrix `M` and pivot-column vector `pivCol`. -/
@[expose] proc rrefProc (R C : ℕ)
    (var M : vec (R * C))
    (var pivCol : vec R)
    (var found : word)
    using Arity.empty.withCoin.qsig :=
  for r in range R do
    pivCol[r] := (C : Crypto.Word)
  for c in range C do
    found := 0
    for p in range R do
      if found = 0 then
        if pivCol[p] = (C : Crypto.Word) then
          if (M[p * C + c] &&& 1) = 1 then
            found := 1
            pivCol[p] := (c : Crypto.Word)
            for i in range R do
              if i ≠ p then
                if (M[i * C + c] &&& 1) = 1 then
                  for k in range C do
                    M[i * C + k] := (M[i * C + k] ^^^ M[p * C + k]) &&& 1

/-! ## 5. Exact Denotational Semantics of `rrefProc` -/

private lemma xor_eq_zero_iff_eq (a b : Crypto.Word) :
    (a ^^^ b = 0) ↔ a = b := by
  have h0 : (0 : Crypto.Word) = 0#wordBits := rfl
  rw [h0, BitVec.xor_eq_zero_iff]

/-- Exact denotational semantics of the inner row-XOR loop `for k in range C`. -/
private lemma foldl_xorRow {R C : ℕ} (hC : 0 < C) (M : Fin (R * C) → Crypto.Word)
    (p i : Fin R) (hne : i ≠ p) :
    Fin.foldl C (fun (a : Fin (R * C) → Crypto.Word) (k : Fin C) =>
      Function.update a ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩
        ((a ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩ ^^^
          a ⟨p.val * C + k.val, by nlinarith [p.isLt, k.isLt]⟩) &&& 1)) M =
      xorRowSpec R C M p i := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ C),
      Fin.foldl m (fun (a : Fin (R * C) → Crypto.Word) (k : Fin m) =>
        Function.update a ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩
          ((a ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩ ^^^
            a ⟨p.val * C + k.val, by nlinarith [p.isLt, k.isLt]⟩) &&& 1)) M =
      fun idx =>
        if idx.val / C = i.val ∧ idx.val % C < m then
          (M idx ^^^ M ⟨p.val * C + idx.val % C, by
            have hmod : idx.val % C < C := Nat.mod_lt _ hC
            nlinarith [p.isLt]⟩) &&& 1
        else M idx := by
    intro m; induction m with
    | zero =>
      intro _; funext idx; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      funext idx
      have hdiv_i : (i.val * C + s) / C = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt hs, Nat.add_zero]
      have hmod_i : (i.val * C + s) % C = s := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
      have hdiv_p : (p.val * C + s) / C = p.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt hs, Nat.add_zero]
      have hne_ip : p.val ≠ i.val := fun h => hne (Fin.ext h.symm)
      by_cases hidx : idx = ⟨i.val * C + s, by nlinarith [i.isLt, hs]⟩
      · subst hidx
        simp only [Function.update_self, hdiv_i, hmod_i, hdiv_p, hne_ip,
          lt_self_iff_false, and_false, false_and, ↓reduceIte, Nat.lt_succ_self, and_self]
      · rw [Function.update_of_ne hidx]
        have hne_pair : ¬(idx.val / C = i.val ∧ idx.val % C = s) := by
          intro ⟨hd, hm'⟩
          apply hidx
          apply Fin.ext
          have := Nat.div_add_mod idx.val C
          rw [hd, hm', Nat.mul_comm] at this
          exact this.symm
        by_cases hc1 : idx.val / C = i.val ∧ idx.val % C < s
        · have hc2 : idx.val / C = i.val ∧ idx.val % C < s + 1 := ⟨hc1.1, by omega⟩
          rw [ite_eq_left hc1, ite_eq_left hc2]
        · have hc2 : ¬(idx.val / C = i.val ∧ idx.val % C < s + 1) := by
            intro ⟨hd, hlt⟩
            by_cases hls : idx.val % C < s
            · exact hc1 ⟨hd, hls⟩
            · exact hne_pair ⟨hd, by omega⟩
          rw [ite_eq_right hc1, ite_eq_right hc2]
  by_cases hC0 : C = 0
  · subst hC0; funext idx; rw [Nat.mul_zero] at idx; exact Fin.elim0 idx
  · have hCpos : 0 < C := Nat.pos_of_ne_zero hC0
    have h := hgen C le_rfl
    funext idx
    have hmod : idx.val % C < C := Nat.mod_lt _ hCpos
    have hidx := congrFun h idx
    simpa only [Fin.eta, xorRowSpec, hmod, and_true] using hidx

/-- Exact denotational semantics of the elimination loop `for i in range R`. -/
private lemma foldl_elimCol {R C : ℕ} (M : Fin (R * C) → Crypto.Word)
    (p : Fin R) (c : Fin C) :
    Fin.foldl R (fun (a : Fin (R * C) → Crypto.Word) (i : Fin R) =>
      if i.val ≠ p.val then
        if (a ⟨i.val * C + c.val, by nlinarith [i.isLt, c.isLt]⟩ &&& 1) ^^^ 1 = 0 then
          Fin.foldl C (fun (a' : Fin (R * C) → Crypto.Word) (k : Fin C) =>
            Function.update a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩
              ((a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩ ^^^
                a' ⟨p.val * C + k.val, by nlinarith [p.isLt, k.isLt]⟩) &&& 1)) a
        else a
      else a) M = elimColSpec R C M p c := by
  have hC : 0 < C := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hgen : ∀ (m : ℕ) (hm : m ≤ R),
      Fin.foldl m (fun (a : Fin (R * C) → Crypto.Word) (i : Fin m) =>
        if i.val ≠ p.val then
          if (a ⟨i.val * C + c.val, by nlinarith [i.isLt, c.isLt]⟩ &&& 1) ^^^ 1 = 0 then
            Fin.foldl C (fun (a' : Fin (R * C) → Crypto.Word) (k : Fin C) =>
              Function.update a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩
                ((a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩ ^^^
                  a' ⟨p.val * C + k.val, by nlinarith [p.isLt, k.isLt]⟩) &&& 1)) a
          else a
        else a) M =
      fun idx =>
        if idx.val / C < m then elimColSpec R C M p c idx else M idx := by
    intro m; induction m with
    | zero => intro _; funext idx; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      set f : Fin (R * C) → Crypto.Word :=
        fun idx => if idx.val / C < s then elimColSpec R C M p c idx else M idx
      have hf_s : ∀ j : Fin C, f ⟨s * C + j.val, by nlinarith [hs, j.isLt]⟩ =
          M ⟨s * C + j.val, by nlinarith [hs, j.isLt]⟩ := by
        intro j
        have hdiv : (s * C + j.val) / C = s := by
          rw [Nat.mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        simp only [f, hdiv, lt_self_iff_false, ↓reduceIte]
      have hf_p : ∀ j : Fin C, f ⟨p.val * C + j.val, by nlinarith [p.isLt, j.isLt]⟩ =
          M ⟨p.val * C + j.val, by nlinarith [p.isLt, j.isLt]⟩ := by
        intro j
        have hdiv : (p.val * C + j.val) / C = p.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        simp only [f, hdiv]
        by_cases hps : p.val < s
        · rw [ite_eq_left hps]
          simp only [elimColSpec, hdiv, Fin.eta, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
        · rw [ite_eq_right hps]
      by_cases hsp : s ≠ p.val
      · rw [ite_eq_left hsp, hf_s c]
        simp only [xor_eq_zero_iff_eq]
        have hne_fin : (⟨s, hs⟩ : Fin R) ≠ p := fun h => hsp (congrArg Fin.val h)
        by_cases hbit : (M ⟨s * C + c.val, by nlinarith [hs, c.isLt]⟩ &&& 1) = 1
        · rw [ite_eq_left hbit, foldl_xorRow hC f p ⟨s, hs⟩ hne_fin]
          funext idx
          simp only [xorRowSpec]
          by_cases hd : idx.val / C = s
          · rw [ite_eq_left hd, ite_eq_left (by omega : idx.val / C < s + 1)]
            have hmod : idx.val % C < C := Nat.mod_lt _ hC
            have hfs : f idx = M idx := by simp only [f, hd, lt_self_iff_false, ↓reduceIte]
            rw [hfs, hf_p ⟨idx.val % C, hmod⟩]
            simp only [elimColSpec, hd]
            have hcond : (⟨s, hs⟩ : Fin R) ≠ p ∧
                (M ⟨s * C + c.val, by nlinarith [hs, c.isLt]⟩ &&& 1) = 1 := ⟨hne_fin, hbit⟩
            rw [ite_eq_left hcond]
          · rw [ite_eq_right hd]
            by_cases hlt : idx.val / C < s
            · simp only [f, ite_eq_left hlt, ite_eq_left (by omega : idx.val / C < s + 1)]
            · simp only [f, ite_eq_right hlt, ite_eq_right (by omega : ¬idx.val / C < s + 1)]
        · rw [ite_eq_right hbit]
          funext idx
          by_cases hd : idx.val / C = s
          · simp only [f, hd, lt_self_iff_false, Nat.lt_succ_self, ↓reduceIte, elimColSpec]
            rw [ite_eq_right (fun h => hbit h.2)]
          · by_cases hlt : idx.val / C < s
            · simp only [f, ite_eq_left hlt, ite_eq_left (by omega : idx.val / C < s + 1)]
            · simp only [f, ite_eq_right hlt, ite_eq_right (by omega : ¬idx.val / C < s + 1)]
      · rw [ite_eq_right hsp]
        funext idx
        by_cases hd : idx.val / C = s
        · have hpeq : p = ⟨s, hs⟩ := Fin.ext (not_ne_iff.mp hsp).symm
          simp only [f, hd, lt_self_iff_false, Nat.lt_succ_self, ↓reduceIte, elimColSpec]
          rw [ite_eq_right (fun h => h.1 hpeq.symm)]
        · by_cases hlt : idx.val / C < s
          · simp only [f, ite_eq_left hlt, ite_eq_left (by omega : idx.val / C < s + 1)]
          · simp only [f, ite_eq_right hlt, ite_eq_right (by omega : ¬idx.val / C < s + 1)]
  have h := hgen R le_rfl
  funext idx
  have hd : idx.val / C < R :=
    Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using idx.isLt)
  have hidx := congrFun h idx
  simpa only [Fin.eta, hd, ↓reduceIte] using hidx

/-- Exact denotational semantics of `rrefProc`: computes `rrefSpec R C M` identically! -/
theorem den_rrefProc (R C : ℕ)
    (M : Fin (R * C) → Crypto.Word) (pivCol : Fin R → Crypto.Word) (found : Crypto.Word) :
    ∃ found',
      ⟦rrefProc R C⟧ {} { M, pivCol, found } =
        .done { M := (rrefSpec R C M).1, pivCol := (rrefSpec R C M).2, found := found' } := by
  have hinit : Fin.foldl R (fun (a : Fin R → Crypto.Word) (r : Fin R) =>
      Function.update a r (BitVec.ofNat wordBits C)) pivCol =
      fun _ => BitVec.ofNat wordBits C := by
    have hgen : ∀ (m : ℕ) (hm : m ≤ R),
        Fin.foldl m (fun (a : Fin R → Crypto.Word) (r : Fin m) =>
          Function.update a ⟨r.val, by omega⟩ (BitVec.ofNat wordBits C)) pivCol =
        fun idx => if idx.val < m then BitVec.ofNat wordBits C else pivCol idx := by
      intro m; induction m with
      | zero => intro _; funext idx; simp
      | succ s ih =>
        intro hs
        rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        funext idx
        by_cases hidx : idx = ⟨s, hs⟩
        · subst hidx; simp
        · rw [Function.update_of_ne hidx]
          by_cases hlt : idx.val < s
          · simp [hlt, show idx.val < s + 1 by omega]
          · have hge : ¬idx.val < s + 1 := by
              intro h; exact hidx (Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hlt) h))
            simp [hlt, hge]
    funext idx
    have h := congrFun (hgen R le_rfl) idx
    simpa only [Fin.eta, idx.isLt, ↓reduceIte] using h
  run_proc [rrefProc]
  -- After `run_proc`, extract the final `found'` component and prove the `(M, pivCol)` pair matches `rrefSpec`.
  -- We prove by induction on `m ≤ C` that the outer `Fin.foldl` updates `(M, pivCol)` via `rrefColSpec`.
  have hstep_row : ∀ (c : Fin C) (M' : Fin (R * C) → Crypto.Word)
      (piv' : Fin R → Crypto.Word) (f' : Crypto.Word) (p : Fin R),
      (if f' = 0 then
        if piv' p ^^^ BitVec.ofNat wordBits C = 0 then
          if (M' ⟨p.val * C + c.val, by nlinarith [p.isLt, c.isLt]⟩ &&& 1) ^^^ 1 = 0 then
            (Fin.foldl R (fun (a : Fin (R * C) → Crypto.Word) (i : Fin R) =>
              (if ¬i.val = p.val then
                if (a ⟨i.val * C + c.val, by nlinarith [i.isLt, c.isLt]⟩ &&& 1) ^^^ 1 = 0 then
                  (Fin.foldl C (fun (a' : Fin (R * C) → Crypto.Word) (k : Fin C) =>
                    Function.update a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩
                      ((a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩ ^^^
                        a' ⟨p.val * C + k.val, by nlinarith [p.isLt, k.isLt]⟩) &&& 1)) a, ())
                else (a, ())
              else (a, ())).1) M',
             Function.update piv' p (BitVec.ofNat wordBits c.val), (1 : Crypto.Word))
          else (M', piv', f')
        else (M', piv', f')
      else (M', piv', f')) = rrefRowStep R C c (M', piv', f') p := by
    intro c M' piv' f' p
    have helim : Fin.foldl R (fun (a : Fin (R * C) → Crypto.Word) (i : Fin R) =>
        (if ¬i.val = p.val then
          if (a ⟨i.val * C + c.val, by nlinarith [i.isLt, c.isLt]⟩ &&& 1) ^^^ 1 = 0 then
            (Fin.foldl C (fun (a' : Fin (R * C) → Crypto.Word) (k : Fin C) =>
              Function.update a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩
                ((a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩ ^^^
                  a' ⟨p.val * C + k.val, by nlinarith [p.isLt, k.isLt]⟩) &&& 1)) a, ())
          else (a, ())
        else (a, ())).1) M' = elimColSpec R C M' p c := by
      have hfn : (fun (a : Fin (R * C) → Crypto.Word) (i : Fin R) =>
          (if ¬i.val = p.val then
            if (a ⟨i.val * C + c.val, by nlinarith [i.isLt, c.isLt]⟩ &&& 1) ^^^ 1 = 0 then
              (Fin.foldl C (fun (a' : Fin (R * C) → Crypto.Word) (k : Fin C) =>
                Function.update a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩
                  ((a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩ ^^^
                    a' ⟨p.val * C + k.val, by nlinarith [p.isLt, k.isLt]⟩) &&& 1)) a, ())
            else (a, ())
          else (a, ())).1) =
        (fun (a : Fin (R * C) → Crypto.Word) (i : Fin R) =>
          if i.val ≠ p.val then
            if (a ⟨i.val * C + c.val, by nlinarith [i.isLt, c.isLt]⟩ &&& 1) ^^^ 1 = 0 then
              Fin.foldl C (fun (a' : Fin (R * C) → Crypto.Word) (k : Fin C) =>
                Function.update a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩
                  ((a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩ ^^^
                    a' ⟨p.val * C + k.val, by nlinarith [p.isLt, k.isLt]⟩) &&& 1)) a
            else a
          else a) := by
        funext a i
        by_cases hnev : i.val = p.val
        · have hne' : ¬(i.val ≠ p.val) := fun h => h hnev
          rw [ite_eq_right (not_not.mpr hnev), ite_eq_right hne']
        · rw [ite_eq_left hnev, ite_eq_left hnev]
          by_cases hb : (a ⟨i.val * C + c.val, by nlinarith [i.isLt, c.isLt]⟩ &&& 1) ^^^ 1 = 0
          · rw [ite_eq_left hb, ite_eq_left hb]
          · rw [ite_eq_right hb, ite_eq_right hb]
      rw [hfn]
      exact foldl_elimCol M' p c
    rw [helim]
    simp only [rrefRowStep, xor_eq_zero_iff_eq]
    by_cases h1 : f' = 0
    · rw [ite_eq_left h1]
      by_cases h2 : piv' p = BitVec.ofNat wordBits C
      · rw [ite_eq_left h2]
        by_cases h3 : (M' ⟨p.val * C + c.val, by nlinarith [p.isLt, c.isLt]⟩ &&& 1) = 1
        · rw [ite_eq_left h3, ite_eq_left ⟨h1, h2, h3⟩]
        · rw [ite_eq_right h3, ite_eq_right (fun h => h3 h.2.2)]
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2.1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
  have hcol_match : ∀ (c : Fin C) (M' : Fin (R * C) → Crypto.Word)
      (piv' : Fin R → Crypto.Word),
      ∃ f_out,
        (Fin.foldl R (fun (s : (Fin (R * C) → Crypto.Word) × (Fin R → Crypto.Word) × Crypto.Word × Unit) (p : Fin R) =>
          let t :=
            if s.2.2.1 = 0 then
              if s.2.1 p ^^^ BitVec.ofNat wordBits C = 0 then
                if (s.1 ⟨p.val * C + c.val, by nlinarith [p.isLt, c.isLt]⟩ &&& 1) ^^^ 1 = 0 then
                  (Fin.foldl R (fun (a : Fin (R * C) → Crypto.Word) (i : Fin R) =>
                    (if ¬i.val = p.val then
                      if (a ⟨i.val * C + c.val, by nlinarith [i.isLt, c.isLt]⟩ &&& 1) ^^^ 1 = 0 then
                        (Fin.foldl C (fun (a' : Fin (R * C) → Crypto.Word) (k : Fin C) =>
                          Function.update a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩
                            ((a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩ ^^^
                              a' ⟨p.val * C + k.val, by nlinarith [p.isLt, k.isLt]⟩) &&& 1)) a, ())
                      else (a, ())
                    else (a, ())).1) s.1,
                   Function.update s.2.1 p (BitVec.ofNat wordBits c.val), (1 : Crypto.Word), ())
                else (s.1, s.2.1, s.2.2.1, ())
              else (s.1, s.2.1, s.2.2.1, ())
            else (s.1, s.2.1, s.2.2.1, ())
          (t.1, t.2.1, t.2.2.1, s.2.2.2)) (M', piv', 0, ())) =
        ((rrefColSpec R C c (M', piv')).1, (rrefColSpec R C c (M', piv')).2, f_out, ()) := by
    intro c M' piv'
    have hfold : ∀ (m : ℕ) (hm : m ≤ R),
        Fin.foldl m (fun (s : (Fin (R * C) → Crypto.Word) × (Fin R → Crypto.Word) × Crypto.Word × Unit) (p : Fin m) =>
          let p' : Fin R := ⟨p.val, by omega⟩
          let t :=
            if s.2.2.1 = 0 then
              if s.2.1 p' ^^^ BitVec.ofNat wordBits C = 0 then
                if (s.1 ⟨p'.val * C + c.val, by nlinarith [p'.isLt, c.isLt]⟩ &&& 1) ^^^ 1 = 0 then
                  (Fin.foldl R (fun (a : Fin (R * C) → Crypto.Word) (i : Fin R) =>
                    (if ¬i.val = p'.val then
                      if (a ⟨i.val * C + c.val, by nlinarith [i.isLt, c.isLt]⟩ &&& 1) ^^^ 1 = 0 then
                        (Fin.foldl C (fun (a' : Fin (R * C) → Crypto.Word) (k : Fin C) =>
                          Function.update a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩
                            ((a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩ ^^^
                              a' ⟨p'.val * C + k.val, by nlinarith [p'.isLt, k.isLt]⟩) &&& 1)) a, ())
                      else (a, ())
                    else (a, ())).1) s.1,
                   Function.update s.2.1 p' (BitVec.ofNat wordBits c.val), (1 : Crypto.Word), ())
                else (s.1, s.2.1, s.2.2.1, ())
              else (s.1, s.2.1, s.2.2.1, ())
            else (s.1, s.2.1, s.2.2.1, ())
          (t.1, t.2.1, t.2.2.1, s.2.2.2)) (M', piv', 0, ()) =
        let res := Fin.foldl m (fun st (p : Fin m) => rrefRowStep R C c st ⟨p.val, by omega⟩) (M', piv', 0)
        (res.1, res.2.1, res.2.2, ()) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        generalize Fin.foldl s (fun st (p : Fin s) => rrefRowStep R C c st ⟨p.val, by omega⟩) (M', piv', 0) = res
        rcases res with ⟨Mres, pivres, fres⟩
        have hs' := hstep_row c Mres pivres fres ⟨s, hs⟩
        dsimp only
        by_cases h1 : fres = 0
        · simp only [h1, ↓reduceIte] at hs' ⊢
          by_cases h2 : pivres ⟨s, hs⟩ ^^^ BitVec.ofNat wordBits C = 0
          · simp only [h2, ↓reduceIte] at hs' ⊢
            by_cases h3 : (Mres ⟨s * C + c.val, by nlinarith [hs, c.isLt]⟩ &&& 1) ^^^ 1 = 0
            · simp only [h3, ↓reduceIte] at hs' ⊢
              rw [← hs']
            · simp only [h3, ↓reduceIte] at hs' ⊢
              rw [← hs']
          · simp only [h2, ↓reduceIte] at hs' ⊢
            rw [← hs']
        · simp only [h1, ↓reduceIte] at hs' ⊢
          rw [← hs']
    have hR := hfold R le_rfl
    refine ⟨(Fin.foldl R (rrefRowStep R C c) (M', piv', 0)).2.2, ?_⟩
    simpa only [rrefColSpec, Fin.eta] using hR
  have houter : ∀ (m : ℕ) (hm : m ≤ C),
      ∃ f_out,
        Fin.foldl m (fun (s : (Fin (R * C) → Crypto.Word) × (Fin R → Crypto.Word) × Crypto.Word × Unit) (c : Fin m) =>
          let c' : Fin C := ⟨c.val, by omega⟩
          let t := Fin.foldl R (fun (s' : (Fin (R * C) → Crypto.Word) × (Fin R → Crypto.Word) × Crypto.Word × Unit) (p : Fin R) =>
            let u :=
              if s'.2.2.1 = 0 then
                if s'.2.1 p ^^^ BitVec.ofNat wordBits C = 0 then
                  if (s'.1 ⟨p.val * C + c'.val, by nlinarith [p.isLt, c'.isLt]⟩ &&& 1) ^^^ 1 = 0 then
                    (Fin.foldl R (fun (a : Fin (R * C) → Crypto.Word) (i : Fin R) =>
                      (if ¬i.val = p.val then
                        if (a ⟨i.val * C + c'.val, by nlinarith [i.isLt, c'.isLt]⟩ &&& 1) ^^^ 1 = 0 then
                          (Fin.foldl C (fun (a' : Fin (R * C) → Crypto.Word) (k : Fin C) =>
                            Function.update a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩
                              ((a' ⟨i.val * C + k.val, by nlinarith [i.isLt, k.isLt]⟩ ^^^
                                a' ⟨p.val * C + k.val, by nlinarith [p.isLt, k.isLt]⟩) &&& 1)) a, ())
                        else (a, ())
                      else (a, ())).1) s'.1,
                     Function.update s'.2.1 p (BitVec.ofNat wordBits c'.val), (1 : Crypto.Word), ())
                  else (s'.1, s'.2.1, s'.2.2.1, ())
                else (s'.1, s'.2.1, s'.2.2.1, ())
              else (s'.1, s'.2.1, s'.2.2.1, ())
            (u.1, u.2.1, u.2.2.1, s'.2.2.2)) (s.1, s.2.1, 0, ())
          (t.1, t.2.1, t.2.2.1, s.2.2.2)) (M, fun _ => BitVec.ofNat wordBits C, found, ()) =
        let res := Fin.foldl m (fun st (c : Fin m) => rrefColSpec R C ⟨c.val, by omega⟩ st)
          (M, fun _ => BitVec.ofNat wordBits C)
        (res.1, res.2, f_out, ()) := by
    intro m; induction m with
    | zero => intro _; exact ⟨found, by simp⟩
    | succ s ih =>
      intro hs
      rcases ih (by omega) with ⟨f_prev, hprev⟩
      set res := Fin.foldl s (fun st (c : Fin s) => rrefColSpec R C ⟨c.val, by omega⟩ st)
        (M, fun _ => BitVec.ofNat wordBits C)
      rcases hcol_match ⟨s, hs⟩ res.1 res.2 with ⟨f_next, hnext⟩
      refine ⟨f_next, ?_⟩
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [hprev]
      dsimp only
      rw [hnext]
  rcases houter C le_rfl with ⟨f_out, hout⟩
  dsimp only at hout
  refine ⟨f_out, ?_⟩
  simp only [BitVec.natCast_eq_ofNat, rrefSpec]
  exact congrArg ITree.done hout

end QL.MLKEMn256

end
