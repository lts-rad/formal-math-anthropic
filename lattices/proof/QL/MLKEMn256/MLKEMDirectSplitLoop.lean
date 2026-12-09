/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectSplitByProc
public import QL.MLKEMn256.MLKEMDirectNullspaceSpan
public import QL.P01.Adjoint.Decomposition.Split

/-!
# Executable `Crypto.Lang` `Pair.splitProj` Loop (`splitProjLoopProc`)

Implements the full executable `Crypto.Lang` loop for `P01`'s `QL.Pair.splitProj`
(`Construction 36.4`): given `k` lifted orthogonal-symmetry generators
`gs : vec (k * (m * m))` (with `g_t ≡ I (mod 2)`), maintains a fixed-capacity array
`ps : vec (cap * (m * m))` of active pairwise-orthogonal nonzero projectors (with
`active : vec cap` and running sum `sumP : vec (m * m)`):

1. **`isZeroMatProc` & `den_isZeroMatProc`**: checks whether an `m × m` packed `Crypto.Word`
   matrix is identically zero (`1` if zero, `0` otherwise).
2. **`matAdd64Proc` & `den_matAdd64Proc`**: computes `out := A + B` on packed `m × m` matrices.
3. **`splitByStepProc` & `den_splitByStepProc`**: executes one `Pair.splitBy` refinement step
   by projector `q` on `(ps, active, sumP)`, computing `q_rem = q - q * sumP` and refining
   every active projector `p ↦ (p * q, p - p * q)`.
4. **`splitProjLoopProc` & `den_splitProjLoopProc`**: iterates `halfOneSubProc` +
   `splitByStepProc` over all `k` generators `g_0, ..., g_{k-1}`.
5. **`activeSet_splitByStep_eq_splitBy`**: proves exact set equality between the active
   non-zero projectors of `splitByStepSpec` and `QL.Pair.splitBy` (whenever `cap ≥ m` and
   entries stay within signed 64-bit bounds), lifting directly to `QL.Pair.splitProj`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang QL Matrix

/-! ## 1. Matrix Zero-Test & Addition Primitives -/

/-- Pure specification of zero-matrix test (`1` iff all entries of `A` are `0`). -/
@[expose] def isZeroMatSpec (m : ℕ) (A : Fin (m * m) → Crypto.Word) : Crypto.Word :=
  if ∀ idx : Fin (m * m), A idx = 0 then 1 else 0

/-- Executable `Crypto.Lang` procedure testing whether `A : vec (m * m)` is all-zero. -/
@[expose] proc isZeroMatProc (m : ℕ)
    (in A : vec (m * m))
    (var isZ : word)
    using Arity.empty.withCoin.qsig :=
  isZ := 1
  for idx in range (m * m) do
    if A[idx] ≠ 0 then
      isZ := 0

theorem den_isZeroMatProc (m : ℕ) (A : Fin (m * m) → Crypto.Word) (isZ : Crypto.Word) :
    ⟦isZeroMatProc m⟧ { A } { isZ } = .done { isZ := isZeroMatSpec m A } := by
  run_proc [isZeroMatProc]
  refine congrArg (fun w => ITree.done (w, ())) ?_
  have hgen : ∀ (n : ℕ) (hn : n ≤ m * m),
      Fin.foldl n (fun (acc : Crypto.Word) (idx : Fin n) =>
        (if ¬A ⟨idx.val, by omega⟩ = 0 then ((0 : Crypto.Word), ()) else (acc, ())).1) (1 : Crypto.Word) =
      if ∀ idx : Fin (m * m), idx.val < n → A idx = 0 then 1 else 0 := by
    intro n; induction n with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      by_cases hA : A ⟨s, hs⟩ = 0
      · rw [ite_eq_right (not_not.mpr hA)]
        by_cases hall : ∀ idx : Fin (m * m), idx.val < s → A idx = 0
        · have hall' : ∀ idx : Fin (m * m), idx.val < s + 1 → A idx = 0 := by
            intro idx hlt
            by_cases hls : idx.val < s
            · exact hall idx hls
            · have heq : idx = ⟨s, hs⟩ := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hls) hlt)
              rw [heq]; exact hA
          rw [ite_eq_left hall, ite_eq_left hall']
        · have hall' : ¬∀ idx : Fin (m * m), idx.val < s + 1 → A idx = 0 :=
            fun h => hall (fun idx hlt => h idx (Nat.lt_succ_of_lt hlt))
          rw [ite_eq_right hall, ite_eq_right hall']
      · rw [ite_eq_left hA]
        have hall' : ¬∀ idx : Fin (m * m), idx.val < s + 1 → A idx = 0 :=
          fun h => hA (h ⟨s, hs⟩ (Nat.lt_succ_self s))
        rw [ite_eq_right hall']
  have h := hgen (m * m) le_rfl
  simp only [Fin.eta, Fin.isLt, forall_const] at h
  exact h

/-- Pure specification of `out := A + B` on packed `m × m` matrices. -/
@[expose] def matAdd64Spec (m : ℕ) (A B : Fin (m * m) → Crypto.Word) :
    Fin (m * m) → Crypto.Word :=
  fun idx => A idx + B idx

/-- Executable `Crypto.Lang` procedure computing `out := A + B` on `m × m` matrices. -/
@[expose] proc matAdd64Proc (m : ℕ)
    (in A : vec (m * m))
    (in B : vec (m * m))
    (var out : vec (m * m))
    using Arity.empty.withCoin.qsig :=
  for idx in range (m * m) do
    out[idx] := A[idx] + B[idx]

theorem den_matAdd64Proc (m : ℕ) (A B out : Fin (m * m) → Crypto.Word) :
    ⟦matAdd64Proc m⟧ { A, B } { out } = .done { out := matAdd64Spec m A B } := by
  run_proc [matAdd64Proc]
  refine congrArg (fun f => ITree.done (f, ())) ?_
  have hgen : ∀ (n : ℕ) (hn : n ≤ m * m),
      Fin.foldl n (fun (a : Fin (m * m) → Crypto.Word) (i : Fin n) =>
        Function.update a ⟨i.val, by omega⟩ (A ⟨i.val, by omega⟩ + B ⟨i.val, by omega⟩)) out =
      fun idx => if idx.val < n then A idx + B idx else out idx := by
    intro n; induction n with
    | zero => intro _; funext idx; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      funext idx
      by_cases heq : idx = ⟨s, hs⟩
      · subst heq; simp
      · rw [Function.update_of_ne heq]
        by_cases hlt : idx.val < s
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have hge : ¬idx.val < s + 1 :=
            fun h => heq (Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hlt) h))
          simp [hlt, hge]
  funext idx
  have h := congrFun (hgen (m * m) le_rfl) idx
  simpa only [Fin.eta, idx.isLt, ↓reduceIte, matAdd64Spec] using h

/-! ## 2. Pure Fixed-Capacity `Pair.splitBy` & `Pair.splitProj` Array Specifications -/

/-- Extract slot `j : Fin cap` from a packed `cap × (m * m)` projector bank `ps`. -/
@[expose] def getSlotMat (m cap : ℕ) (ps : Fin (cap * (m * m)) → Crypto.Word) (j : Fin cap) :
    Fin (m * m) → Crypto.Word :=
  fun idx => ps ⟨j.val * (m * m) + idx.val, by nlinarith [j.isLt, idx.isLt]⟩

/-- Overwrite slot `j : Fin cap` in a packed `cap × (m * m)` projector bank `ps` with `M`. -/
@[expose] def setSlotMat (m cap : ℕ) (ps : Fin (cap * (m * m)) → Crypto.Word) (j : Fin cap)
    (M : Fin (m * m) → Crypto.Word) : Fin (cap * (m * m)) → Crypto.Word :=
  fun k =>
    if h : k.val / (m * m) = j.val then
      M ⟨k.val % (m * m), by
        have hm2 : 0 < m * m := by
          by_contra h0
          have hm0 : m * m = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
          rw [hm0, Nat.mul_zero] at k; exact Fin.elim0 k
        exact Nat.mod_lt _ hm2⟩
    else ps k

lemma getSlotMat_setSlotMat_self {m cap : ℕ} (ps : Fin (cap * (m * m)) → Crypto.Word)
    (j : Fin cap) (M : Fin (m * m) → Crypto.Word) :
    getSlotMat m cap (setSlotMat m cap ps j M) j = M := by
  funext idx
  have hm2 : 0 < m * m := Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt
  have hdiv : (j.val * (m * m) + idx.val) / (m * m) = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hm2, Nat.div_eq_of_lt idx.isLt, Nat.add_zero]
  have hmod : (j.val * (m * m) + idx.val) % (m * m) = idx.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt idx.isLt]
  simp only [getSlotMat, setSlotMat, hdiv, ↓reduceDIte, hmod, Fin.eta]

lemma getSlotMat_setSlotMat_ne {m cap : ℕ} (ps : Fin (cap * (m * m)) → Crypto.Word)
    {j j' : Fin cap} (hne : j' ≠ j) (M : Fin (m * m) → Crypto.Word) :
    getSlotMat m cap (setSlotMat m cap ps j M) j' = getSlotMat m cap ps j' := by
  funext idx
  have hm2 : 0 < m * m := Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt
  have hdiv : (j'.val * (m * m) + idx.val) / (m * m) = j'.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hm2, Nat.div_eq_of_lt idx.isLt, Nat.add_zero]
  have hnev : j'.val ≠ j.val := fun h => hne (Fin.ext h)
  simp only [getSlotMat, setSlotMat, hdiv, hnev, ↓reduceDIte]

/-- Insert matrix `M` into the first inactive slot (`active[j] = 0`) of `(ps, active)`. -/
@[expose] def insertFirstFree (m cap : ℕ)
    (ps : Fin (cap * (m * m)) → Crypto.Word) (active : Fin cap → Crypto.Word)
    (M : Fin (m * m) → Crypto.Word) :
    (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) :=
  let res := Fin.foldl cap (fun (st : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × Crypto.Word) (j : Fin cap) =>
    if st.2.2 = 0 ∧ st.2.1 j = 0 then
      (setSlotMat m cap st.1 j M, Function.update st.2.1 j 1, 1)
    else st) (ps, active, 0)
  (res.1, res.2.1)

/-- Refine a single existing active slot `j` by projector `q`:
computes `(p₁, p₂) = (p * q, p - p * q)`.
- If `p₁ ≠ 0` and `p₂ ≠ 0`: replaces slot `j` with `p₁` and inserts `p₂` into the first free slot.
- If `p₁ ≠ 0` and `p₂ = 0`: replaces slot `j` with `p₁`.
- If `p₁ = 0` and `p₂ ≠ 0`: replaces slot `j` with `p₂`.
- Otherwise (`p₁ = 0 ∧ p₂ = 0`): deactivates slot `j`. -/
@[expose] def refineSlotSpec (m cap : ℕ)
    (ps : Fin (cap * (m * m)) → Crypto.Word) (active : Fin cap → Crypto.Word)
    (j : Fin cap) (q : Fin (m * m) → Crypto.Word) :
    (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) :=
  if active j = 1 then
    let p := getSlotMat m cap ps j
    let (p₁, p₂) := splitByPairSpec m p q
    let z₁ := isZeroMatSpec m p₁
    let z₂ := isZeroMatSpec m p₂
    if z₁ = 0 ∧ z₂ = 0 then
      insertFirstFree m cap (setSlotMat m cap ps j p₁) active p₂
    else if z₁ = 0 then
      (setSlotMat m cap ps j p₁, active)
    else if z₂ = 0 then
      (setSlotMat m cap ps j p₂, active)
    else
      (ps, Function.update active j 0)
  else
    (ps, active)

/-- One full `Pair.splitBy` refinement step by projector `q` on `(ps, active, sumP)`:
1. Compute `q_rem = q - q * sumP` (the new component orthogonal to all existing active projectors).
2. Refine all slots `j = 0, ..., cap - 1` that were active BEFORE this step (tracked via snapshot `oldActive`).
3. If `q_rem ≠ 0`: insert `q_rem` into the first free slot and update `sumP := sumP + q_rem`. -/
@[expose] def splitByStepSpec (m cap : ℕ)
    (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word)
    (sumP : Fin (m * m) → Crypto.Word)
    (q : Fin (m * m) → Crypto.Word) :
    (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × (Fin (m * m) → Crypto.Word) :=
  let q_rem := matSub64Spec m q (matMul64 m q sumP)
  let (ps₁, act₁) := Fin.foldl cap (fun st j =>
    if active j = 1 then refineSlotSpec m cap st.1 st.2 j q else st) (ps, active)
  if isZeroMatSpec m q_rem = 0 then
    let (ps₂, act₂) := insertFirstFree m cap ps₁ act₁ q_rem
    (ps₂, act₂, matAdd64Spec m sumP q_rem)
  else
    (ps₁, act₁, sumP)

/-- Full `Pair.splitProj` loop specification over `k` generators `gs : Fin k → Fin (m * m) → Crypto.Word`. -/
@[expose] def splitProjLoopSpec (m cap k : ℕ)
    (gs : Fin k → Fin (m * m) → Crypto.Word) :
    (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × (Fin (m * m) → Crypto.Word) :=
  Fin.foldl k (fun st t =>
    splitByStepSpec m cap st.1 st.2.1 st.2.2 (halfOneSubSpec m (gs t)))
    (fun _ => 0, fun _ => 0, fun _ => 0)

/-! ## 3. Exact Algebraic Correspondence with `QL.Pair.splitBy` & `QL.Pair.splitProj` -/

/-- Decode a packed `m × m` `Crypto.Word` matrix into `Matrix (Fin m) (Fin m) ℚ` via signed
two's-complement integer interpretation `BitVec.toInt`. -/
@[expose] def wordsToRatMat (m : ℕ) (M : Fin (m * m) → Crypto.Word) : Matrix (Fin m) (Fin m) ℚ :=
  fun i j => ((M (finProdFinEquiv (i, j))).toInt : ℚ)

/-- The set of decoded rational matrices stored in the active slots (`active j = 1`) of `(ps, active)`. -/
@[expose] def activeRatSet (m cap : ℕ) (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word) : Set (Matrix (Fin m) (Fin m) ℚ) :=
  { A | ∃ j : Fin cap, active j = 1 ∧ wordsToRatMat m (getSlotMat m cap ps j) = A }

/-- Active-slot list of decoded rational matrices (in slot order). -/
@[expose] def activeRatList (m cap : ℕ) (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word) : List (Matrix (Fin m) (Fin m) ℚ) :=
  (List.finRange cap).filterMap fun j =>
    if active j = 1 then some (wordsToRatMat m (getSlotMat m cap ps j)) else none

lemma mem_activeRatList_iff {m cap : ℕ} (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word) (A : Matrix (Fin m) (Fin m) ℚ) :
    A ∈ activeRatList m cap ps active ↔ A ∈ activeRatSet m cap ps active := by
  simp only [activeRatList, activeRatSet, List.mem_filterMap, List.mem_finRange, true_and, Set.mem_setOf_eq]
  constructor
  · rintro ⟨j, hj⟩
    by_cases h1 : active j = 1
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hj
      exact ⟨j, h1, hj⟩
    · simp only [h1, ↓reduceIte, reduceCtorEq] at hj
  · rintro ⟨j, h1, rfl⟩
    exact ⟨j, by simp [h1]⟩

lemma isZeroMatSpec_eq_one_iff_wordsToRatMat_eq_zero {m : ℕ} (A : Fin (m * m) → Crypto.Word) :
    isZeroMatSpec m A = 1 ↔ wordsToRatMat m A = 0 := by
  unfold isZeroMatSpec wordsToRatMat
  have h10 : (1 : Crypto.Word) ≠ 0 := by decide
  constructor
  · intro h
    have hall : ∀ idx : Fin (m * m), A idx = 0 := by
      by_contra hne
      rw [ite_eq_right hne] at h
      exact h10 h.symm
    ext i j
    simp [hall (finProdFinEquiv (i, j))]
  · intro h
    have hall : ∀ idx : Fin (m * m), A idx = 0 := by
      intro idx
      have hij := congrFun (congrFun h (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
      have hidx : finProdFinEquiv ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2) = idx :=
        finProdFinEquiv.apply_symm_apply idx
      rw [hidx] at hij
      simp only [Matrix.zero_apply, Int.cast_eq_zero] at hij
      exact BitVec.eq_of_toInt_eq (by simpa using hij)
    rw [ite_eq_left hall]

lemma isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero {m : ℕ} (A : Fin (m * m) → Crypto.Word) :
    isZeroMatSpec m A = 0 ↔ wordsToRatMat m A ≠ 0 := by
  rw [ne_eq, ← isZeroMatSpec_eq_one_iff_wordsToRatMat_eq_zero]
  unfold isZeroMatSpec
  by_cases h : ∀ idx : Fin (m * m), A idx = 0
  · simp [h]
  · simp

lemma insertFirstFree_spec {m cap : ℕ}
    (ps : Fin (cap * (m * m)) → Crypto.Word) (active : Fin cap → Crypto.Word)
    (M : Fin (m * m) → Crypto.Word)
    (hfree : ∃ j : Fin cap, active j = 0) :
    ∃ j0 : Fin cap, active j0 = 0 ∧
      insertFirstFree m cap ps active M =
        (setSlotMat m cap ps j0 M, Function.update active j0 1) := by
  have h10 : (1 : Crypto.Word) ≠ 0 := by decide
  have hstep1 : ∀ (n : ℕ) (hn : n ≤ cap) (ps' : Fin (cap * (m * m)) → Crypto.Word) (act' : Fin cap → Crypto.Word),
      Fin.foldl n (fun (st : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × Crypto.Word) (j : Fin n) =>
        if st.2.2 = 0 ∧ st.2.1 ⟨j.val, by omega⟩ = 0 then
          (setSlotMat m cap st.1 ⟨j.val, by omega⟩ M, Function.update st.2.1 ⟨j.val, by omega⟩ 1, 1)
        else st) (ps', act', 1) = (ps', act', 1) := by
    intro n; induction n with
    | zero => intro _ _ _; simp
    | succ s ih =>
      intro hs ps' act'
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega) ps' act']
      rw [ite_eq_right (fun h => h10 h.1)]
  have hgen : ∀ (n : ℕ) (hn : n ≤ cap),
      (∃ j0 : Fin cap, j0.val < n ∧ active j0 = 0 ∧
        Fin.foldl n (fun (st : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × Crypto.Word) (j : Fin n) =>
          if st.2.2 = 0 ∧ st.2.1 ⟨j.val, by omega⟩ = 0 then
            (setSlotMat m cap st.1 ⟨j.val, by omega⟩ M, Function.update st.2.1 ⟨j.val, by omega⟩ 1, 1)
          else st) (ps, active, 0) =
          (setSlotMat m cap ps j0 M, Function.update active j0 1, 1)) ∨
      ((∀ j : Fin cap, j.val < n → active j ≠ 0) ∧
        Fin.foldl n (fun (st : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × Crypto.Word) (j : Fin n) =>
          if st.2.2 = 0 ∧ st.2.1 ⟨j.val, by omega⟩ = 0 then
            (setSlotMat m cap st.1 ⟨j.val, by omega⟩ M, Function.update st.2.1 ⟨j.val, by omega⟩ 1, 1)
          else st) (ps, active, 0) = (ps, active, 0)) := by
    intro n; induction n with
    | zero =>
      intro _; right; exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), by simp⟩
    | succ s ih =>
      intro hs
      rcases ih (by omega) with ⟨j0, hj0, hact0, hfold⟩ | ⟨hnone, hfold⟩
      · left
        refine ⟨j0, Nat.lt_succ_of_lt hj0, hact0, ?_⟩
        rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [hfold]
        rw [ite_eq_right (fun h => h10 h.1)]
      · rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [hfold]
        by_cases hs0 : active ⟨s, hs⟩ = 0
        · left
          refine ⟨⟨s, hs⟩, Nat.lt_succ_self s, hs0, ?_⟩
          rw [ite_eq_left ⟨rfl, hs0⟩]
        · right
          refine ⟨?_, ite_eq_right (fun h => hs0 h.2)⟩
          intro j hj
          by_cases hjs : j.val < s
          · exact hnone j hjs
          · have heq : j = ⟨s, hs⟩ := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hjs) hj)
            rw [heq]; exact hs0
  rcases hgen cap le_rfl with ⟨j0, _, hact0, hfold⟩ | ⟨hnone, _⟩
  · refine ⟨j0, hact0, ?_⟩
    simp only [insertFirstFree]
    have hfold' : Fin.foldl cap (fun (st : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × Crypto.Word) (j : Fin cap) =>
        if st.2.2 = 0 ∧ st.2.1 j = 0 then
          (setSlotMat m cap st.1 j M, Function.update st.2.1 j 1, 1)
        else st) (ps, active, 0) = (setSlotMat m cap ps j0 M, Function.update active j0 1, 1) := by
      simpa only [Fin.eta] using hfold
    rw [hfold']
  · rcases hfree with ⟨j, hj⟩
    exact absurd hj (hnone j j.isLt)

/-! ## 4. Executable `Crypto.Lang` Procedures for `insertFirstFree`, `splitByStep`, `splitProjLoop` -/

/-- Executable `Crypto.Lang` procedure copying slot `j` out of `ps` into `dst`. -/
@[expose] proc readSlotProc (m cap j : ℕ) (hj : j < cap)
    (in ps : vec (cap * (m * m)))
    (var dst : vec (m * m))
    using Arity.empty.withCoin.qsig :=
  for idx in range (m * m) do
    dst[idx] := ps[j * (m * m) + idx]

/-- Executable `Crypto.Lang` procedure writing `src` into slot `j` of `ps`. -/
@[expose] proc writeSlotProc (m cap j : ℕ) (hj : j < cap)
    (in src : vec (m * m))
    (var ps : vec (cap * (m * m)))
    using Arity.empty.withCoin.qsig :=
  for idx in range (m * m) do
    ps[j * (m * m) + idx] := src[idx]

/-- Executable `Crypto.Lang` procedure inserting `src` into the first inactive slot of `(ps, active)`. -/
@[expose] proc insertFirstFreeProc (m cap : ℕ)
    (in src : vec (m * m))
    (var ps : vec (cap * (m * m)))
    (var active : vec cap)
    (var insFlag : word)
    using Arity.empty.withCoin.qsig :=
  insFlag := 0
  for j in range cap do
    if insFlag = 0 then
      if active[j] = 0 then
        insFlag := 1
        active[j] := 1
        for idx in range (m * m) do
          ps[j * (m * m) + idx] := src[idx]

private lemma foldl_setSlotMat {m cap : ℕ} (ps : Fin (cap * (m * m)) → Crypto.Word)
    (j : Fin cap) (src : Fin (m * m) → Crypto.Word) :
    Fin.foldl (m * m) (fun (a : Fin (cap * (m * m)) → Crypto.Word) (idx : Fin (m * m)) =>
      Function.update a ⟨j.val * (m * m) + idx.val, by nlinarith [j.isLt, idx.isLt]⟩ (src idx)) ps =
      setSlotMat m cap ps j src := by
  by_cases hm0 : m * m = 0
  · funext k; rw [hm0, Nat.mul_zero] at k; exact Fin.elim0 k
  · have hm2 : 0 < m * m := Nat.pos_of_ne_zero hm0
    have hgen : ∀ (n : ℕ) (hn : n ≤ m * m),
        Fin.foldl n (fun (a : Fin (cap * (m * m)) → Crypto.Word) (idx : Fin n) =>
          Function.update a ⟨j.val * (m * m) + idx.val, by nlinarith [j.isLt, idx.isLt]⟩
            (src ⟨idx.val, by omega⟩)) ps =
        fun k =>
          if h : k.val / (m * m) = j.val ∧ k.val % (m * m) < n then
            src ⟨k.val % (m * m), Nat.mod_lt _ hm2⟩
          else ps k := by
      intro n; induction n with
      | zero => intro _; funext k; simp
      | succ s ih =>
        intro hs
        rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        funext k
        have hdiv : (j.val * (m * m) + s) / (m * m) = j.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hm2, Nat.div_eq_of_lt hs, Nat.add_zero]
        have hmod : (j.val * (m * m) + s) % (m * m) = s := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
        by_cases hk : k = ⟨j.val * (m * m) + s, by nlinarith [j.isLt, hs]⟩
        · subst hk
          simp only [Function.update_self, hdiv, hmod, Nat.lt_succ_self, and_self, ↓reduceDIte]
        · rw [Function.update_of_ne hk]
          have hne_pair : ¬(k.val / (m * m) = j.val ∧ k.val % (m * m) = s) := by
            intro ⟨hd, hm'⟩
            apply hk; apply Fin.ext
            have := Nat.div_add_mod k.val (m * m)
            rw [hd, hm', Nat.mul_comm] at this; exact this.symm
          by_cases hc1 : k.val / (m * m) = j.val ∧ k.val % (m * m) < s
          · have hc2 : k.val / (m * m) = j.val ∧ k.val % (m * m) < s + 1 := ⟨hc1.1, by omega⟩
            rw [dite_eq_left hc1, dite_eq_left hc2]
          · have hc2 : ¬(k.val / (m * m) = j.val ∧ k.val % (m * m) < s + 1) := by
              intro ⟨hd, hlt⟩
              by_cases hls : k.val % (m * m) < s
              · exact hc1 ⟨hd, hls⟩
              · exact hne_pair ⟨hd, by omega⟩
            rw [dite_eq_right hc1, dite_eq_right hc2]
    have h := hgen (m * m) le_rfl
    funext k
    have hk := congrFun h k
    have hmod : k.val % (m * m) < m * m := Nat.mod_lt _ hm2
    simp only [Fin.eta] at hk
    rw [hk]
    unfold setSlotMat
    by_cases hd : k.val / (m * m) = j.val
    · rw [dite_eq_left ⟨hd, hmod⟩, dite_eq_left hd]
    · rw [dite_eq_right (fun h => hd h.1), dite_eq_right hd]

/-- Exact denotational semantics of `insertFirstFreeProc`: computes `insertFirstFree` identically! -/
theorem den_insertFirstFreeProc (m cap : ℕ)
    (src : Fin (m * m) → Crypto.Word)
    (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word)
    (insFlag : Crypto.Word) :
    ∃ flag',
      ⟦insertFirstFreeProc m cap⟧ { src } { ps, active, insFlag } =
        .done { ps := (insertFirstFree m cap ps active src).1,
                active := (insertFirstFree m cap ps active src).2,
                insFlag := flag' } := by
  run_proc [insertFirstFreeProc]
  let step : ((Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × Crypto.Word) → Fin cap →
      ((Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × Crypto.Word) :=
    fun st j =>
      if st.2.2 = 0 ∧ st.2.1 j = 0 then
        (setSlotMat m cap st.1 j src, Function.update st.2.1 j 1, 1)
      else st
  have hfold : ∀ (n : ℕ) (hn : n ≤ cap),
      Fin.foldl n (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × Crypto.Word × Unit) (j : Fin n) =>
        let j' : Fin cap := ⟨j.val, by omega⟩
        let t :=
          if s.2.2.1 = 0 then
            if s.2.1 j' = 0 then
              (Fin.foldl (m * m) (fun a idx =>
                Function.update a ⟨j'.val * (m * m) + idx.val, by nlinarith [j'.isLt, idx.isLt]⟩ (src idx)) s.1,
               Function.update s.2.1 j' 1, (1 : Crypto.Word), ())
            else (s.1, s.2.1, s.2.2.1, ())
          else (s.1, s.2.1, s.2.2.1, ())
        (t.1, t.2.1, t.2.2.1, s.2.2.2)) (ps, active, 0, ()) =
      let res := Fin.foldl n (fun st (j : Fin n) => step st ⟨j.val, by omega⟩) (ps, active, 0)
      (res.1, res.2.1, res.2.2, ()) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      generalize Fin.foldl s (fun st (j : Fin s) => step st ⟨j.val, by omega⟩) (ps, active, 0) = res
      rcases res with ⟨ps', act', fl'⟩
      dsimp only [step]
      by_cases h1 : fl' = 0
      · by_cases h2 : act' ⟨s, hs⟩ = 0
        · simp only [h1, h2, and_self, ↓reduceIte]
          exact congrArg (fun p => (p, Function.update act' ⟨s, hs⟩ 1, (1 : Crypto.Word), ()))
            (foldl_setSlotMat ps' ⟨s, hs⟩ src)
        · simp only [h1, h2, and_false, ↓reduceIte]
      · simp only [h1, false_and, ↓reduceIte]
  have hcap := hfold cap le_rfl
  dsimp only [step] at hcap
  refine ⟨(Fin.foldl cap (fun st j =>
    if st.2.2 = 0 ∧ st.2.1 j = 0 then
      (setSlotMat m cap st.1 j src, Function.update st.2.1 j 1, 1)
    else st) (ps, active, 0)).2.2, ?_⟩
  simp only [insertFirstFree]
  exact congrArg ITree.done hcap

/-- Executable `Crypto.Lang` procedure performing one `Pair.splitBy` refinement step by `q`
on `(ps, active, sumP)`. -/
@[expose] proc splitByStepProc (m cap : ℕ)
    (in q : vec (m * m))
    (var ps : vec (cap * (m * m)))
    (var active : vec cap)
    (var sumP : vec (m * m))
    (var oldAct : vec cap)
    (var cur : vec (m * m))
    (var p₁ : vec (m * m))
    (var p₂ : vec (m * m))
    (var q_mul : vec (m * m))
    (var q_rem : vec (m * m))
    (var z₁ : word)
    (var z₂ : word)
    (var insFlag : word)
    using Arity.empty.withCoin.qsig :=
  for j in range cap do
    oldAct[j] := active[j]
  mlkemMatMulRectQProc m m q sumP q_mul
  matSub64Proc m q q_mul q_rem
  for j in range cap do
    if oldAct[j] = 1 then
      for idx in range (m * m) do
        cur[idx] := ps[j * (m * m) + idx]
      splitByPairProc m cur q p₁ p₂
      isZeroMatProc m p₁ z₁
      isZeroMatProc m p₂ z₂
      if z₁ = 0 then
        if z₂ = 0 then
          for idx in range (m * m) do
            ps[j * (m * m) + idx] := p₁[idx]
          insertFirstFreeProc m cap p₂ ps active insFlag
        else
          for idx in range (m * m) do
            ps[j * (m * m) + idx] := p₁[idx]
      else
        if z₂ = 0 then
          for idx in range (m * m) do
            ps[j * (m * m) + idx] := p₂[idx]
        else
          active[j] := 0
  isZeroMatProc m q_rem z₁
  if z₁ = 0 then
    insertFirstFreeProc m cap q_rem ps active insFlag
    matAdd64Proc m sumP q_rem cur
    for idx in range (m * m) do
      sumP[idx] := cur[idx]

/-- Executable `Crypto.Lang` procedure running the full `Pair.splitProj` loop over `k` lifted
orthogonal-symmetry generators `gs : vec (k * (m * m))`. -/
@[expose] proc splitProjLoopProc (m cap k : ℕ)
    (in gs : vec (k * (m * m)))
    (var ps : vec (cap * (m * m)))
    (var active : vec cap)
    (var sumP : vec (m * m))
    (var g_cur : vec (m * m))
    (var q_cur : vec (m * m))
    (var oldAct : vec cap)
    (var cur : vec (m * m))
    (var p₁ : vec (m * m))
    (var p₂ : vec (m * m))
    (var q_mul : vec (m * m))
    (var q_rem : vec (m * m))
    (var z₁ : word)
    (var z₂ : word)
    (var insFlag : word)
    using Arity.empty.withCoin.qsig :=
  for idx in range (cap * (m * m)) do
    ps[idx] := 0
  for j in range cap do
    active[j] := 0
  for idx in range (m * m) do
    sumP[idx] := 0
  for t in range k do
    for idx in range (m * m) do
      g_cur[idx] := gs[t * (m * m) + idx]
    halfOneSubProc m g_cur q_cur
    splitByStepProc m cap q_cur ps active sumP oldAct cur p₁ p₂ q_mul q_rem z₁ z₂ insFlag

/-! ## 5. Exact Set-Level Correspondence with `QL.Pair.splitBy` -/

/-- Exactness predicate: 64-bit word matrix arithmetic agrees with exact `Matrix (Fin m) (Fin m) ℚ`
arithmetic on `(A, B)`. -/
@[expose] def ExactMulSub64 (m : ℕ) (A B : Fin (m * m) → Crypto.Word) : Prop :=
  wordsToRatMat m (matMul64 m A B) = wordsToRatMat m A * wordsToRatMat m B ∧
  wordsToRatMat m (matSub64Spec m A (matMul64 m A B)) =
    wordsToRatMat m A - wordsToRatMat m A * wordsToRatMat m B

/-- Active set after `insertFirstFree` when a free slot exists and `active` is `{0, 1}`-valued. -/
lemma activeRatSet_insertFirstFree {m cap : ℕ}
    (ps : Fin (cap * (m * m)) → Crypto.Word) (active : Fin cap → Crypto.Word)
    (M : Fin (m * m) → Crypto.Word)
    (hfree : ∃ j : Fin cap, active j = 0) :
    activeRatSet m cap (insertFirstFree m cap ps active M).1 (insertFirstFree m cap ps active M).2 =
      insert (wordsToRatMat m M) (activeRatSet m cap ps active) := by
  rcases insertFirstFree_spec ps active M hfree with ⟨j0, hact0, heq⟩
  rw [heq]
  have h10 : (1 : Crypto.Word) ≠ 0 := by decide
  ext A
  simp only [activeRatSet, Set.mem_insert_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj1, rfl⟩
    by_cases hjj0 : j = j0
    · subst hjj0
      left
      rw [getSlotMat_setSlotMat_self]
    · right
      rw [Function.update_of_ne hjj0] at hj1
      exact ⟨j, hj1, congrArg (wordsToRatMat m) (getSlotMat_setSlotMat_ne ps hjj0 M).symm⟩
  · rintro (rfl | ⟨j, hj1, rfl⟩)
    · exact ⟨j0, by simp, congrArg (wordsToRatMat m) (getSlotMat_setSlotMat_self ps j0 M)⟩
    · have hne : j ≠ j0 := by
        intro h; subst h; exact h10 (hj1.symm.trans hact0)
      exact ⟨j, by rw [Function.update_of_ne hne]; exact hj1,
        congrArg (wordsToRatMat m) (getSlotMat_setSlotMat_ne ps hne M)⟩

/-- Replacing an active slot `j` by `M` replaces `wordsToRatMat m (getSlotMat m cap ps j)`
with `wordsToRatMat m M` in `activeRatSet` (when no other slot holds the same matrix, or
at the per-slot level). -/
lemma getSlotMat_refineSlotSpec_of_eq {m cap : ℕ}
    (ps : Fin (cap * (m * m)) → Crypto.Word) (active : Fin cap → Crypto.Word)
    (j : Fin cap) (q : Fin (m * m) → Crypto.Word)
    (hact : active j = 1)
    (hex : ExactMulSub64 m (getSlotMat m cap ps j) q)
    (hfree : ∀ (p₁ p₂ : Fin (m * m) → Crypto.Word),
      (p₁, p₂) = splitByPairSpec m (getSlotMat m cap ps j) q →
      isZeroMatSpec m p₁ = 0 → isZeroMatSpec m p₂ = 0 →
      ∃ j0 : Fin cap, active j0 = 0) :
    let res := refineSlotSpec m cap ps active j q
    let p := wordsToRatMat m (getSlotMat m cap ps j)
    let qR := wordsToRatMat m q
    (∀ k : Fin cap, k ≠ j → active k = 1 →
      res.2 k = 1 ∧ getSlotMat m cap res.1 k = getSlotMat m cap ps k) ∧
    (∀ A, A ∈ activeRatSet m cap res.1 res.2 ↔
      (∃ k : Fin cap, k ≠ j ∧ active k = 1 ∧ wordsToRatMat m (getSlotMat m cap ps k) = A) ∨
      ((A = p * qR ∨ A = p - p * qR) ∧ A ≠ 0)) := by
  unfold refineSlotSpec
  rw [ite_eq_left hact]
  dsimp only [splitByPairSpec]
  let pW := getSlotMat m cap ps j
  let p₁ := matMul64 m pW q
  let p₂ := matSub64Spec m pW p₁
  have hp₁R : wordsToRatMat m p₁ = wordsToRatMat m pW * wordsToRatMat m q := hex.1
  have hp₂R : wordsToRatMat m p₂ = wordsToRatMat m pW - wordsToRatMat m pW * wordsToRatMat m q := hex.2
  have h10 : (1 : Crypto.Word) ≠ 0 := by decide
  by_cases hz1 : isZeroMatSpec m p₁ = 0
  · by_cases hz2 : isZeroMatSpec m p₂ = 0
    · have hfr : ∃ j0 : Fin cap, active j0 = 0 := hfree p₁ p₂ rfl hz1 hz2
      rcases insertFirstFree_spec (setSlotMat m cap ps j p₁) active p₂ hfr with ⟨j0, hj0, hins⟩
      have hne_j0 : j0 ≠ j := fun h => h10 (hact.symm.trans (h ▸ hj0))
      rw [ite_eq_left ⟨hz1, hz2⟩, hins]
      refine ⟨fun k hkj hk1 => ?_, fun A => ?_⟩
      · have hkj0 : k ≠ j0 := fun h => h10 (hk1.symm.trans (h ▸ hj0))
        exact ⟨by dsimp only; rw [Function.update_of_ne hkj0]; exact hk1,
          (getSlotMat_setSlotMat_ne _ hkj0 p₂).trans (getSlotMat_setSlotMat_ne _ hkj p₁)⟩
      · have hp1ne : wordsToRatMat m p₁ ≠ 0 :=
          (isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero p₁).mp hz1
        have hp2ne : wordsToRatMat m p₂ ≠ 0 :=
          (isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero p₂).mp hz2
        simp only [activeRatSet, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨k, hk1, rfl⟩
          by_cases hkj0 : k = j0
          · subst hkj0
            rw [getSlotMat_setSlotMat_self]
            exact Or.inr ⟨Or.inr hp₂R, hp2ne⟩
          · rw [Function.update_of_ne hkj0] at hk1
            rw [getSlotMat_setSlotMat_ne _ hkj0 p₂]
            by_cases hkj : k = j
            · subst hkj
              rw [getSlotMat_setSlotMat_self]
              exact Or.inr ⟨Or.inl hp₁R, hp1ne⟩
            · rw [getSlotMat_setSlotMat_ne _ hkj p₁]
              exact Or.inl ⟨k, hkj, hk1, rfl⟩
        · rintro (⟨k, hkj, hk1, rfl⟩ | ⟨rfl | rfl, _⟩)
          · have hkj0 : k ≠ j0 := fun h => h10 (hk1.symm.trans (h ▸ hj0))
            exact ⟨k, by rw [Function.update_of_ne hkj0]; exact hk1,
              by rw [getSlotMat_setSlotMat_ne _ hkj0 p₂, getSlotMat_setSlotMat_ne _ hkj p₁]⟩
          · exact ⟨j, by rw [Function.update_of_ne hne_j0.symm]; exact hact,
              by rw [getSlotMat_setSlotMat_ne _ hne_j0.symm p₂, getSlotMat_setSlotMat_self, hp₁R]⟩
          · exact ⟨j0, by simp, by rw [getSlotMat_setSlotMat_self, hp₂R]⟩
    · rw [ite_eq_right (fun h => hz2 h.2), ite_eq_left hz1]
      have hp1ne : wordsToRatMat m p₁ ≠ 0 :=
        (isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero p₁).mp hz1
      have hp2eq : wordsToRatMat m p₂ = 0 := by
        by_contra hne
        exact hz2 ((isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero p₂).mpr hne)
      refine ⟨fun k hkj hk1 => ⟨hk1, getSlotMat_setSlotMat_ne _ hkj p₁⟩, fun A => ?_⟩
      simp only [activeRatSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk1, rfl⟩
        by_cases hkj : k = j
        · subst hkj; rw [getSlotMat_setSlotMat_self]; exact Or.inr ⟨Or.inl hp₁R, hp1ne⟩
        · rw [getSlotMat_setSlotMat_ne _ hkj p₁]; exact Or.inl ⟨k, hkj, hk1, rfl⟩
      · rintro (⟨k, hkj, hk1, rfl⟩ | ⟨rfl | rfl, hAne⟩)
        · exact ⟨k, hk1, by rw [getSlotMat_setSlotMat_ne _ hkj p₁]⟩
        · exact ⟨j, hact, by rw [getSlotMat_setSlotMat_self, hp₁R]⟩
        · exact absurd (hp₂R.symm.trans hp2eq) hAne
  · rw [ite_eq_right (fun h => hz1 h.1), ite_eq_right hz1]
    have hp1eq : wordsToRatMat m p₁ = 0 := by
      by_contra hne
      exact hz1 ((isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero p₁).mpr hne)
    by_cases hz2 : isZeroMatSpec m p₂ = 0
    · rw [ite_eq_left hz2]
      have hp2ne : wordsToRatMat m p₂ ≠ 0 :=
        (isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero p₂).mp hz2
      refine ⟨fun k hkj hk1 => ⟨hk1, getSlotMat_setSlotMat_ne _ hkj p₂⟩, fun A => ?_⟩
      simp only [activeRatSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk1, rfl⟩
        by_cases hkj : k = j
        · subst hkj; rw [getSlotMat_setSlotMat_self]; exact Or.inr ⟨Or.inr hp₂R, hp2ne⟩
        · rw [getSlotMat_setSlotMat_ne _ hkj p₂]; exact Or.inl ⟨k, hkj, hk1, rfl⟩
      · rintro (⟨k, hkj, hk1, rfl⟩ | ⟨rfl | rfl, hAne⟩)
        · exact ⟨k, hk1, by rw [getSlotMat_setSlotMat_ne _ hkj p₂]⟩
        · exact absurd (hp₁R.symm.trans hp1eq) hAne
        · exact ⟨j, hact, by rw [getSlotMat_setSlotMat_self, hp₂R]⟩
    · rw [ite_eq_right hz2]
      have hp2eq : wordsToRatMat m p₂ = 0 := by
        by_contra hne
        exact hz2 ((isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero p₂).mpr hne)
      refine ⟨fun k hkj hk1 => ⟨by dsimp only; rw [Function.update_of_ne hkj]; exact hk1, rfl⟩, fun A => ?_⟩
      simp only [activeRatSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk1, rfl⟩
        have hkj : k ≠ j := by
          intro h; subst h; simp only [Function.update_self] at hk1; exact h10 hk1.symm
        rw [Function.update_of_ne hkj] at hk1
        exact Or.inl ⟨k, hkj, hk1, rfl⟩
      · rintro (⟨k, hkj, hk1, rfl⟩ | ⟨rfl | rfl, hAne⟩)
        · exact ⟨k, by rw [Function.update_of_ne hkj]; exact hk1, rfl⟩
        · exact absurd (hp₁R.symm.trans hp1eq) hAne
        · exact absurd (hp₂R.symm.trans hp2eq) hAne

/-- Refined slot-level characterization of `refineSlotSpec`: tracks the exact predicate
`P k` ("refined/newly-inserted slots") vs remaining unrefined slots (`¬P k`). -/
lemma refineSlotSpec_partition {m cap : ℕ}
    (ps : Fin (cap * (m * m)) → Crypto.Word) (active : Fin cap → Crypto.Word)
    (j : Fin cap) (q : Fin (m * m) → Crypto.Word)
    (hact : active j = 1)
    (hex : ExactMulSub64 m (getSlotMat m cap ps j) q)
    (hfree : ∀ (p₁ p₂ : Fin (m * m) → Crypto.Word),
      (p₁, p₂) = splitByPairSpec m (getSlotMat m cap ps j) q →
      isZeroMatSpec m p₁ = 0 → isZeroMatSpec m p₂ = 0 →
      ∃ j0 : Fin cap, active j0 = 0)
    (S : Fin cap → Prop) (hjS : ¬S j) (hS_zero : ∀ k, active k = 0 → S k) :
    let res := refineSlotSpec m cap ps active j q
    let p := wordsToRatMat m (getSlotMat m cap ps j)
    let qR := wordsToRatMat m q
    (∀ k : Fin cap, ¬S k → k ≠ j →
      res.2 k = active k ∧ getSlotMat m cap res.1 k = getSlotMat m cap ps k) ∧
    (∀ k : Fin cap, res.2 k = 0 → S k ∨ k = j) ∧
    (∀ A, (∃ k : Fin cap, res.2 k = 1 ∧ (S k ∨ k = j) ∧ wordsToRatMat m (getSlotMat m cap res.1 k) = A) ↔
      (∃ k : Fin cap, active k = 1 ∧ S k ∧ wordsToRatMat m (getSlotMat m cap ps k) = A) ∨
      ((A = p * qR ∨ A = p - p * qR) ∧ A ≠ 0)) := by
  unfold refineSlotSpec
  rw [ite_eq_left hact]
  dsimp only [splitByPairSpec]
  let pW := getSlotMat m cap ps j
  let p₁ := matMul64 m pW q
  let p₂ := matSub64Spec m pW p₁
  have hp₁R : wordsToRatMat m p₁ = wordsToRatMat m pW * wordsToRatMat m q := hex.1
  have hp₂R : wordsToRatMat m p₂ = wordsToRatMat m pW - wordsToRatMat m pW * wordsToRatMat m q := hex.2
  have h10 : (1 : Crypto.Word) ≠ 0 := by decide
  by_cases hz1 : isZeroMatSpec m p₁ = 0
  · by_cases hz2 : isZeroMatSpec m p₂ = 0
    · have hfr : ∃ j0 : Fin cap, active j0 = 0 := hfree p₁ p₂ rfl hz1 hz2
      rcases insertFirstFree_spec (setSlotMat m cap ps j p₁) active p₂ hfr with ⟨j0, hj0, hins⟩
      have hne_j0 : j0 ≠ j := fun h => h10 (hact.symm.trans (h ▸ hj0))
      have hSj0 : S j0 := hS_zero j0 hj0
      rw [ite_eq_left ⟨hz1, hz2⟩, hins]
      dsimp only
      have hp1ne : wordsToRatMat m p₁ ≠ 0 :=
        (isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero p₁).mp hz1
      have hp2ne : wordsToRatMat m p₂ ≠ 0 :=
        (isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero p₂).mp hz2
      refine ⟨?_, ?_, ?_⟩
      · intro k hSk hkj
        have hkj0 : k ≠ j0 := fun h => hSk (h ▸ hSj0)
        exact ⟨Function.update_of_ne hkj0 _ _,
          (getSlotMat_setSlotMat_ne _ hkj0 p₂).trans (getSlotMat_setSlotMat_ne _ hkj p₁)⟩
      · intro k hk0
        by_cases hkj0 : k = j0
        · subst hkj0; simp at hk0
        · rw [Function.update_of_ne hkj0] at hk0
          exact Or.inl (hS_zero k hk0)
      · intro A
        constructor
        · rintro ⟨k, hk1, hSkj, rfl⟩
          by_cases hkj0 : k = j0
          · subst hkj0; rw [getSlotMat_setSlotMat_self]; exact Or.inr ⟨Or.inr hp₂R, hp2ne⟩
          · rw [Function.update_of_ne hkj0] at hk1
            rw [getSlotMat_setSlotMat_ne _ hkj0 p₂]
            by_cases hkj : k = j
            · subst hkj; rw [getSlotMat_setSlotMat_self]; exact Or.inr ⟨Or.inl hp₁R, hp1ne⟩
            · rw [getSlotMat_setSlotMat_ne _ hkj p₁]
              exact Or.inl ⟨k, hk1, hSkj.resolve_right hkj, rfl⟩
        · rintro (⟨k, hk1, hSk, rfl⟩ | ⟨rfl | rfl, _⟩)
          · have hkj0 : k ≠ j0 := fun h => h10 (hk1.symm.trans (h ▸ hj0))
            have hkj : k ≠ j := fun h => hjS (h ▸ hSk)
            exact ⟨k, by rw [Function.update_of_ne hkj0]; exact hk1, Or.inl hSk,
              by rw [getSlotMat_setSlotMat_ne _ hkj0 p₂, getSlotMat_setSlotMat_ne _ hkj p₁]⟩
          · exact ⟨j, by rw [Function.update_of_ne hne_j0.symm]; exact hact, Or.inr rfl,
              by rw [getSlotMat_setSlotMat_ne _ hne_j0.symm p₂, getSlotMat_setSlotMat_self, hp₁R]⟩
          · exact ⟨j0, by simp, Or.inl hSj0, by rw [getSlotMat_setSlotMat_self, hp₂R]⟩
    · rw [ite_eq_right (fun h => hz2 h.2), ite_eq_left hz1]
      dsimp only
      have hp1ne : wordsToRatMat m p₁ ≠ 0 :=
        (isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero p₁).mp hz1
      have hp2eq : wordsToRatMat m p₂ = 0 := by
        by_contra hne; exact hz2 ((isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero p₂).mpr hne)
      refine ⟨fun k _ hkj => ⟨rfl, getSlotMat_setSlotMat_ne _ hkj p₁⟩,
              fun k hk0 => Or.inl (hS_zero k hk0), fun A => ?_⟩
      constructor
      · rintro ⟨k, hk1, hSkj, rfl⟩
        by_cases hkj : k = j
        · subst hkj; rw [getSlotMat_setSlotMat_self]; exact Or.inr ⟨Or.inl hp₁R, hp1ne⟩
        · rw [getSlotMat_setSlotMat_ne _ hkj p₁]
          exact Or.inl ⟨k, hk1, hSkj.resolve_right hkj, rfl⟩
      · rintro (⟨k, hk1, hSk, rfl⟩ | ⟨rfl | rfl, hAne⟩)
        · have hkj : k ≠ j := fun h => hjS (h ▸ hSk)
          exact ⟨k, hk1, Or.inl hSk, by rw [getSlotMat_setSlotMat_ne _ hkj p₁]⟩
        · exact ⟨j, hact, Or.inr rfl, by rw [getSlotMat_setSlotMat_self, hp₁R]⟩
        · exact absurd (hp₂R.symm.trans hp2eq) hAne
  · rw [ite_eq_right (fun h => hz1 h.1), ite_eq_right hz1]
    have hp1eq : wordsToRatMat m p₁ = 0 := by
      by_contra hne; exact hz1 ((isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero p₁).mpr hne)
    by_cases hz2 : isZeroMatSpec m p₂ = 0
    · rw [ite_eq_left hz2]
      dsimp only
      have hp2ne : wordsToRatMat m p₂ ≠ 0 :=
        (isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero p₂).mp hz2
      refine ⟨fun k _ hkj => ⟨rfl, getSlotMat_setSlotMat_ne _ hkj p₂⟩,
              fun k hk0 => Or.inl (hS_zero k hk0), fun A => ?_⟩
      constructor
      · rintro ⟨k, hk1, hSkj, rfl⟩
        by_cases hkj : k = j
        · subst hkj; rw [getSlotMat_setSlotMat_self]; exact Or.inr ⟨Or.inr hp₂R, hp2ne⟩
        · rw [getSlotMat_setSlotMat_ne _ hkj p₂]
          exact Or.inl ⟨k, hk1, hSkj.resolve_right hkj, rfl⟩
      · rintro (⟨k, hk1, hSk, rfl⟩ | ⟨rfl | rfl, hAne⟩)
        · have hkj : k ≠ j := fun h => hjS (h ▸ hSk)
          exact ⟨k, hk1, Or.inl hSk, by rw [getSlotMat_setSlotMat_ne _ hkj p₂]⟩
        · exact absurd (hp₁R.symm.trans hp1eq) hAne
        · exact ⟨j, hact, Or.inr rfl, by rw [getSlotMat_setSlotMat_self, hp₂R]⟩
    · rw [ite_eq_right hz2]
      dsimp only
      have hp2eq : wordsToRatMat m p₂ = 0 := by
        by_contra hne; exact hz2 ((isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero p₂).mpr hne)
      refine ⟨fun k _ hkj => ⟨Function.update_of_ne hkj _ _, rfl⟩, ?_, fun A => ?_⟩
      · intro k hk0
        by_cases hkj : k = j
        · exact Or.inr hkj
        · rw [Function.update_of_ne hkj] at hk0
          exact Or.inl (hS_zero k hk0)
      · constructor
        · rintro ⟨k, hk1, hSkj, rfl⟩
          have hkj : k ≠ j := by
            intro h; subst h; simp only [Function.update_self] at hk1; exact h10 hk1.symm
          rw [Function.update_of_ne hkj] at hk1
          exact Or.inl ⟨k, hk1, hSkj.resolve_right hkj, rfl⟩
        · rintro (⟨k, hk1, hSk, rfl⟩ | ⟨rfl | rfl, hAne⟩)
          · have hkj : k ≠ j := fun h => hjS (h ▸ hSk)
            exact ⟨k, by rw [Function.update_of_ne hkj]; exact hk1, Or.inl hSk, rfl⟩
          · exact absurd (hp₁R.symm.trans hp1eq) hAne
          · exact absurd (hp₂R.symm.trans hp2eq) hAne

/-- **Exact `QL.Pair.splitBy` Set Correspondence**:
Under exact 64-bit arithmetic and sufficient free slots, one step of `splitByStepSpec`
produces the exact set of nonzero matrices in `QL.Pair.splitBy (activeRatList m cap ps active) (wordsToRatMat m q)`! -/
theorem activeRatSet_splitByStepSpec {m cap : ℕ}
    (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word)
    (sumP q : Fin (m * m) → Crypto.Word)
    (hact01 : ∀ j : Fin cap, active j = 0 ∨ active j = 1)
    (hsumP : wordsToRatMat m sumP = (activeRatList m cap ps active).sum)
    (horth : (activeRatList m cap ps active).Pairwise fun p p' => p * p' = 0)
    (hex_rem : ExactMulSub64 m q sumP)
    (hex_slots : ∀ j : Fin cap, active j = 1 → ExactMulSub64 m (getSlotMat m cap ps j) q)
    (hfree_loop : ∀ (n : ℕ) (hn : n < cap),
      let st := Fin.foldl n (fun st (j : Fin n) =>
        if active ⟨j.val, by omega⟩ = 1 then
          refineSlotSpec m cap st.1 st.2 ⟨j.val, by omega⟩ q
        else st) (ps, active)
      active ⟨n, hn⟩ = 1 →
      ∀ p₁ p₂, (p₁, p₂) = splitByPairSpec m (getSlotMat m cap ps ⟨n, hn⟩) q →
        isZeroMatSpec m p₁ = 0 → isZeroMatSpec m p₂ = 0 →
        ∃ j0 : Fin cap, st.2 j0 = 0)
    (hfree_rem :
      let st := Fin.foldl cap (fun st j =>
        if active j = 1 then refineSlotSpec m cap st.1 st.2 j q else st) (ps, active)
      isZeroMatSpec m (matSub64Spec m q (matMul64 m q sumP)) = 0 →
      ∃ j0 : Fin cap, st.2 j0 = 0) :
    let res := splitByStepSpec m cap ps active sumP q
    activeRatSet m cap res.1 res.2.1 =
      { A | A ∈ QL.Pair.splitBy (activeRatList m cap ps active) (wordsToRatMat m q) } := by
  have h10 : (1 : Crypto.Word) ≠ 0 := by decide
  have hloop : ∀ (n : ℕ) (hn : n ≤ cap),
      let st := Fin.foldl n (fun st (j : Fin n) =>
        if active ⟨j.val, by omega⟩ = 1 then
          refineSlotSpec m cap st.1 st.2 ⟨j.val, by omega⟩ q
        else st) (ps, active)
      (∀ k : Fin cap, n ≤ k.val → active k = 1 →
        st.2 k = 1 ∧ getSlotMat m cap st.1 k = getSlotMat m cap ps k) ∧
      (∀ k : Fin cap, st.2 k = 0 → k.val < n ∨ active k ≠ 1) ∧
      (∀ A, (∃ k : Fin cap, st.2 k = 1 ∧ (k.val < n ∨ active k ≠ 1) ∧
          wordsToRatMat m (getSlotMat m cap st.1 k) = A) ↔
        (∃ k₀ : Fin cap, k₀.val < n ∧ active k₀ = 1 ∧
          (A = wordsToRatMat m (getSlotMat m cap ps k₀) * wordsToRatMat m q ∨
           A = wordsToRatMat m (getSlotMat m cap ps k₀) -
               wordsToRatMat m (getSlotMat m cap ps k₀) * wordsToRatMat m q) ∧ A ≠ 0)) := by
    intro n; induction n with
    | zero =>
      intro _
      refine ⟨fun k _ hk1 => ⟨hk1, rfl⟩, fun k hk0 => Or.inr (fun h1 => h10 (h1.symm.trans hk0)), fun A => ?_⟩
      constructor
      · rintro ⟨k, hk1, hk0 | hne, _⟩
        · exact absurd hk0 (Nat.not_lt_zero _)
        · exact absurd hk1 hne
      · rintro ⟨k₀, hk₀, _⟩
        exact absurd hk₀ (Nat.not_lt_zero _)
    | succ s ih =>
      intro hs
      obtain ⟨hI1, hI2, hI3⟩ := ih (by omega)
      set st := Fin.foldl s (fun st (j : Fin s) =>
        if active ⟨j.val, by omega⟩ = 1 then
          refineSlotSpec m cap st.1 st.2 ⟨j.val, by omega⟩ q
        else st) (ps, active)
      have hfold_eq : Fin.foldl (s + 1) (fun st (j : Fin (s + 1)) =>
          if active ⟨j.val, by omega⟩ = 1 then
            refineSlotSpec m cap st.1 st.2 ⟨j.val, by omega⟩ q
          else st) (ps, active) =
        if active ⟨s, hs⟩ = 1 then
          refineSlotSpec m cap st.1 st.2 ⟨s, hs⟩ q
        else st := by
        rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]; rfl
      dsimp only
      rw [hfold_eq]
      by_cases hs1 : active ⟨s, hs⟩ = 1
      · rw [ite_eq_left hs1]
        obtain ⟨hst_act, hst_slot⟩ := hI1 ⟨s, hs⟩ le_rfl hs1
        have hpart := refineSlotSpec_partition st.1 st.2 ⟨s, hs⟩ q hst_act
          (by rw [hst_slot]; exact hex_slots ⟨s, hs⟩ hs1)
          (by rw [hst_slot]; exact hfree_loop s hs hs1)
          (fun k => k.val < s ∨ active k ≠ 1)
          (by intro h; rcases h with hlt | hne; exact Nat.lt_irrefl s hlt; exact hne hs1)
          hI2
        obtain ⟨hp1, hp2, hp3⟩ := hpart
        have hS_iff : ∀ k : Fin cap, ((k.val < s ∨ active k ≠ 1) ∨ k = ⟨s, hs⟩) ↔
            (k.val < s + 1 ∨ active k ≠ 1) := by
          intro k
          constructor
          · rintro ((hlt | hne) | rfl)
            · exact Or.inl (Nat.lt_succ_of_lt hlt)
            · exact Or.inr hne
            · exact Or.inl (Nat.lt_succ_self s)
          · rintro (hlt | hne)
            · by_cases hks : k.val < s
              · exact Or.inl (Or.inl hks)
              · exact Or.inr (Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hks) hlt))
            · exact Or.inl (Or.inr hne)
        refine ⟨?_, ?_, ?_⟩
        · intro k hkge hk1
          have hkne : k ≠ ⟨s, hs⟩ := fun h => by subst h; exact Nat.not_lt_of_ge hkge (Nat.lt_succ_self s)
          have hnotS : ¬(k.val < s ∨ active k ≠ 1) := by
            intro h; rcases h with hlt | hne; omega; exact hne hk1
          obtain ⟨ha, hb⟩ := hp1 k hnotS hkne
          obtain ⟨ha0, hb0⟩ := hI1 k (by omega) hk1
          exact ⟨ha.trans ha0, hb.trans hb0⟩
        · intro k hk0
          exact (hS_iff k).mp (hp2 k hk0)
        · intro A
          have hiff1 : (∃ k : Fin cap, (refineSlotSpec m cap st.1 st.2 ⟨s, hs⟩ q).2 k = 1 ∧
              (k.val < s + 1 ∨ active k ≠ 1) ∧
              wordsToRatMat m (getSlotMat m cap (refineSlotSpec m cap st.1 st.2 ⟨s, hs⟩ q).1 k) = A) ↔
            (∃ k : Fin cap, (refineSlotSpec m cap st.1 st.2 ⟨s, hs⟩ q).2 k = 1 ∧
              ((k.val < s ∨ active k ≠ 1) ∨ k = ⟨s, hs⟩) ∧
              wordsToRatMat m (getSlotMat m cap (refineSlotSpec m cap st.1 st.2 ⟨s, hs⟩ q).1 k) = A) := by
            constructor <;> rintro ⟨k, h1, h2, h3⟩
            · exact ⟨k, h1, (hS_iff k).mpr h2, h3⟩
            · exact ⟨k, h1, (hS_iff k).mp h2, h3⟩
          rw [hiff1, hp3 A, hI3 A, hst_slot]
          constructor
          · rintro (⟨k₀, hk₀, ha, hA⟩ | hAs)
            · exact ⟨k₀, Nat.lt_succ_of_lt hk₀, ha, hA⟩
            · exact ⟨⟨s, hs⟩, Nat.lt_succ_self s, hs1, hAs⟩
          · rintro ⟨k₀, hk₀, ha, hA⟩
            by_cases hks : k₀.val < s
            · exact Or.inl ⟨k₀, hks, ha, hA⟩
            · have heq : k₀ = ⟨s, hs⟩ := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hks) hk₀)
              rw [heq] at hA
              exact Or.inr hA
      · rw [ite_eq_right hs1]
        have hS_iff : ∀ k : Fin cap, (k.val < s + 1 ∨ active k ≠ 1) ↔ (k.val < s ∨ active k ≠ 1) := by
          intro k
          constructor
          · rintro (hlt | hne)
            · by_cases hks : k.val < s
              · exact Or.inl hks
              · have heq : k = ⟨s, hs⟩ := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hks) hlt)
                exact Or.inr (heq ▸ hs1)
            · exact Or.inr hne
          · rintro (hlt | hne)
            · exact Or.inl (Nat.lt_succ_of_lt hlt)
            · exact Or.inr hne
        refine ⟨fun k hkge hk1 => hI1 k (by omega) hk1,
                fun k hk0 => (hS_iff k).mpr (hI2 k hk0), fun A => ?_⟩
        constructor
        · rintro ⟨k, hk1, hSk, hA⟩
          rcases (hI3 A).mp ⟨k, hk1, (hS_iff k).mp hSk, hA⟩ with ⟨k₀, hk₀, ha, hcond⟩
          exact ⟨k₀, Nat.lt_succ_of_lt hk₀, ha, hcond⟩
        · rintro ⟨k₀, hk₀, ha, hcond⟩
          have hks : k₀.val < s := by
            by_contra hge
            have heq : k₀ = ⟨s, hs⟩ := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hge) hk₀)
            exact hs1 (heq ▸ ha)
          rcases (hI3 A).mpr ⟨k₀, hks, ha, hcond⟩ with ⟨k, hk1, hSk, hA⟩
          exact ⟨k, hk1, (hS_iff k).mpr hSk, hA⟩
  obtain ⟨_, _, hcap⟩ := hloop cap le_rfl
  have hps1 : ∀ A, A ∈ activeRatSet m cap
      (Fin.foldl cap (fun st j => if active j = 1 then refineSlotSpec m cap st.1 st.2 j q else st) (ps, active)).1
      (Fin.foldl cap (fun st j => if active j = 1 then refineSlotSpec m cap st.1 st.2 j q else st) (ps, active)).2 ↔
      ∃ p ∈ activeRatList m cap ps active,
        (A = p * wordsToRatMat m q ∨ A = p - p * wordsToRatMat m q) ∧ A ≠ 0 := by
    intro A
    have hcapA := hcap A
    simp only [Fin.eta, Fin.isLt, true_or, true_and] at hcapA
    change (∃ k : Fin cap, _ ∧ _) ↔ _
    rw [hcapA]
    constructor
    · rintro ⟨k₀, hk1, hA⟩
      exact ⟨wordsToRatMat m (getSlotMat m cap ps k₀),
        (mem_activeRatList_iff ps active _).mpr ⟨k₀, hk1, rfl⟩, hA⟩
    · rintro ⟨p, hp, hA⟩
      rcases (mem_activeRatList_iff ps active p).mp hp with ⟨k₀, hk1, rfl⟩
      exact ⟨k₀, hk1, hA⟩
  have hprod : wordsToRatMat m (matSub64Spec m q (matMul64 m q sumP)) =
      wordsToRatMat m q * ((activeRatList m cap ps active).map (1 - ·)).prod := by
    rw [hex_rem.2, hsumP, QL.Pair.prod_one_sub horth, mul_sub, mul_one]
  have hmem_splitBy : ∀ A, A ∈ QL.Pair.splitBy (activeRatList m cap ps active) (wordsToRatMat m q) ↔
      ((∃ p ∈ activeRatList m cap ps active,
          A = p * wordsToRatMat m q ∨ A = p - p * wordsToRatMat m q) ∨
       A = wordsToRatMat m q * ((activeRatList m cap ps active).map (1 - ·)).prod) ∧ A ≠ 0 := by
    intro A
    simp [QL.Pair.splitBy, or_and_right]
  unfold splitByStepSpec
  dsimp only
  set q_rem := matSub64Spec m q (matMul64 m q sumP)
  set st₁ := Fin.foldl cap (fun st j => if active j = 1 then refineSlotSpec m cap st.1 st.2 j q else st) (ps, active)
  by_cases hz : isZeroMatSpec m q_rem = 0
  · rw [ite_eq_left hz]
    dsimp only
    have hfr := hfree_rem hz
    rw [activeRatSet_insertFirstFree st₁.1 st₁.2 q_rem hfr]
    have hqne : wordsToRatMat m q_rem ≠ 0 :=
      (isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero q_rem).mp hz
    ext A
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, hmem_splitBy, hps1]
    rw [hprod] at hqne ⊢
    constructor
    · rintro (rfl | ⟨p, hp, hA, hAne⟩)
      · exact ⟨Or.inr rfl, hqne⟩
      · exact ⟨Or.inl ⟨p, hp, hA⟩, hAne⟩
    · rintro ⟨⟨p, hp, hA⟩ | rfl, hAne⟩
      · exact Or.inr ⟨p, hp, hA, hAne⟩
      · exact Or.inl rfl
  · rw [ite_eq_right hz]
    dsimp only
    have hqeq : wordsToRatMat m q_rem = 0 := by
      by_contra hne; exact hz ((isZeroMatSpec_eq_zero_iff_wordsToRatMat_ne_zero q_rem).mpr hne)
    ext A
    simp only [Set.mem_ofPred_eq, hmem_splitBy, hps1]
    rw [hprod] at hqeq
    constructor
    · rintro ⟨p, hp, hA, hAne⟩
      exact ⟨Or.inl ⟨p, hp, hA⟩, hAne⟩
    · rintro ⟨⟨p, hp, hA⟩ | rfl, hAne⟩
      · exact ⟨p, hp, hA, hAne⟩
      · exact absurd hqeq hAne

/-! ## 6. Unified `B`-Bit Fixed-Point Scaled `Pair.splitBy` & `Pair.splitProj` Loop -/

/-- Decode a packed `m × m` `Crypto.Word` matrix into `Matrix (Fin m) (Fin m) ℚ` under `B`-bit
fixed-point scaling: entry `(i, j)` represents `M[i, j].toInt / 2^B`.
Unifies exact integer coordinates (`B = 0`) and `2^24`-scaled fixed-point coordinates (`B = 24`). -/
@[expose] def wordsToRatMatScaled (m B : ℕ) (M : Fin (m * m) → Crypto.Word) :
    Matrix (Fin m) (Fin m) ℚ :=
  fun i j => ((M (finProdFinEquiv (i, j))).toInt : ℚ) / (2 ^ B : ℚ)

theorem wordsToRatMatScaled_zero (m : ℕ) (M : Fin (m * m) → Crypto.Word) :
    wordsToRatMatScaled m 0 M = wordsToRatMat m M := by
  ext i j
  simp [wordsToRatMatScaled, wordsToRatMat]

/-- Active set of `B`-bit scaled decoded rational matrices stored in `(ps, active)`. -/
@[expose] def activeRatSetScaled (m B cap : ℕ) (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word) : Set (Matrix (Fin m) (Fin m) ℚ) :=
  { A | ∃ j : Fin cap, active j = 1 ∧ wordsToRatMatScaled m B (getSlotMat m cap ps j) = A }

/-- Active-slot list of `B`-bit scaled decoded rational matrices (in slot order). -/
@[expose] def activeRatListScaled (m B cap : ℕ) (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word) : List (Matrix (Fin m) (Fin m) ℚ) :=
  (List.finRange cap).filterMap fun j =>
    if active j = 1 then some (wordsToRatMatScaled m B (getSlotMat m cap ps j)) else none

lemma mem_activeRatListScaled_iff {m B cap : ℕ} (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word) (A : Matrix (Fin m) (Fin m) ℚ) :
    A ∈ activeRatListScaled m B cap ps active ↔ A ∈ activeRatSetScaled m B cap ps active := by
  simp only [activeRatListScaled, activeRatSetScaled, List.mem_filterMap, List.mem_finRange,
    true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj⟩
    by_cases h1 : active j = 1
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hj
      exact ⟨j, h1, hj⟩
    · simp only [h1, ↓reduceIte, reduceCtorEq] at hj
  · rintro ⟨j, h1, rfl⟩
    exact ⟨j, by simp [h1]⟩

lemma isZeroMatSpec_eq_one_iff_wordsToRatMatScaled_eq_zero {m B : ℕ}
    (A : Fin (m * m) → Crypto.Word) :
    isZeroMatSpec m A = 1 ↔ wordsToRatMatScaled m B A = 0 := by
  have hpow : (2 ^ B : ℚ) ≠ 0 := by positivity
  rw [isZeroMatSpec_eq_one_iff_wordsToRatMat_eq_zero]
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [wordsToRatMat, Matrix.zero_apply] at hij
    simp [wordsToRatMatScaled, hij]
  · intro h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [wordsToRatMatScaled, Matrix.zero_apply, div_eq_zero_iff] at hij
    simp only [wordsToRatMat, Matrix.zero_apply]
    exact hij.resolve_right hpow

lemma isZeroMatSpec_eq_zero_iff_wordsToRatMatScaled_ne_zero {m B : ℕ}
    (A : Fin (m * m) → Crypto.Word) :
    isZeroMatSpec m A = 0 ↔ wordsToRatMatScaled m B A ≠ 0 := by
  rw [ne_eq, ← isZeroMatSpec_eq_one_iff_wordsToRatMatScaled_eq_zero (B := B)]
  unfold isZeroMatSpec
  by_cases h : ∀ idx : Fin (m * m), A idx = 0
  · simp [h]
  · simp

/-- Exact rational matrix multiplication/subtraction predicate under `wordsToRatMatScaled m B`:
unifies `B = 0` exact integer coordinates (`ExactMulSub64`) and `B = 24` fixed-point coordinates! -/
@[expose] def ExactMulDivSub64 (m B : ℕ) (A Bmat : Fin (m * m) → Crypto.Word) : Prop :=
  wordsToRatMatScaled m B (matMulScaledSpec m B A Bmat) =
    wordsToRatMatScaled m B A * wordsToRatMatScaled m B Bmat ∧
  wordsToRatMatScaled m B (matSub64Spec m A (matMulScaledSpec m B A Bmat)) =
    wordsToRatMatScaled m B A - wordsToRatMatScaled m B A * wordsToRatMatScaled m B Bmat

theorem exactMulDivSub64_zero_iff (m : ℕ) (A Bmat : Fin (m * m) → Crypto.Word) :
    ExactMulDivSub64 m 0 A Bmat ↔ ExactMulSub64 m A Bmat := by
  simp only [ExactMulDivSub64, ExactMulSub64, wordsToRatMatScaled_zero, matMulScaledSpec_zero]

/-- **Sufficient Condition for `ExactMulDivSub64` at `B = 24, m ≤ 2304`**:
Whenever `|A_ij| ≤ 2^24`, `|B_ij| ≤ 2^24`, `m ≤ 2304`, and every raw dot product
`∑_k A_ik * B_kj` is divisible by `2^24`, both the scaled product `matMulScaledSpec m 24 A Bmat`
and the difference `A - matMulScaledSpec m 24 A Bmat` are overflow-free and exact in `ℚ`! -/
theorem exactMulDivSub64_of_headroom_24 {m : ℕ} (hm : m ≤ 2304)
    (A Bmat : Fin (m * m) → Crypto.Word)
    (hA : ∀ idx : Fin (m * m), |(A idx).toInt| ≤ (2 ^ 24 : ℤ))
    (hB : ∀ idx : Fin (m * m), |(Bmat idx).toInt| ≤ (2 ^ 24 : ℤ))
    (hdiv : ∀ i j : Fin m,
      (2 ^ 24 : ℤ) ∣ ∑ k : Fin m,
        (A (finProdFinEquiv (i, k))).toInt * (Bmat (finProdFinEquiv (k, j))).toInt) :
    ExactMulDivSub64 m 24 A Bmat := by
  have hpow24_ne : (2 ^ 24 : ℚ) ≠ 0 := by norm_num
  have hmul : wordsToRatMatScaled m 24 (matMulScaledSpec m 24 A Bmat) =
      wordsToRatMatScaled m 24 A * wordsToRatMatScaled m 24 Bmat := by
    ext i j
    simp only [wordsToRatMatScaled, Matrix.mul_apply]
    rw [toInt_matMulScaledSpec_headroom_24 hm A Bmat hA hB i j]
    rcases hdiv i j with ⟨q, hq⟩
    rw [hq, Int.mul_ediv_cancel_left q (by norm_num : (2 ^ 24 : ℤ) ≠ 0)]
    have hsum_rat :
        (∑ k : Fin m, ((A (finProdFinEquiv (i, k))).toInt : ℚ) / (2 ^ 24 : ℚ) *
          (((Bmat (finProdFinEquiv (k, j))).toInt : ℚ) / (2 ^ 24 : ℚ))) =
        ((∑ k : Fin m, (A (finProdFinEquiv (i, k))).toInt *
          (Bmat (finProdFinEquiv (k, j))).toInt : ℤ) : ℚ) / ((2 ^ 24 : ℚ) * (2 ^ 24 : ℚ)) := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [hsum_rat, hq]
    push_cast
    field_simp [hpow24_ne]
    ring
  refine ⟨hmul, ?_⟩
  rw [← hmul]
  ext i j
  simp only [wordsToRatMatScaled, matSub64Spec, Matrix.sub_apply]
  have hhd := signed64_matMul_headroom_24 hm A Bmat hA hB i j
  have hq_toInt := toInt_matMulScaledSpec_headroom_24 hm A Bmat hA hB i j
  have hP_bound : |(matMulScaledSpec m 24 A Bmat (finProdFinEquiv (i, j))).toInt| ≤
      2304 * (2 ^ 24 : ℤ) := by
    rw [hq_toInt]
    rcases hdiv i j with ⟨q, hq⟩
    rw [hq, Int.mul_ediv_cancel_left q (by norm_num : (2 ^ 24 : ℤ) ≠ 0)]
    have hq_abs : |2 ^ 24 * q| ≤ 2304 * 2 ^ 48 := by simpa [hq] using hhd.1
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ 24)] at hq_abs
    linarith
  have hA_bound := hA (finProdFinEquiv (i, j))
  have hdiff_bound :
      |(A (finProdFinEquiv (i, j))).toInt -
        (matMulScaledSpec m 24 A Bmat (finProdFinEquiv (i, j))).toInt| < (2 ^ 63 : ℤ) := by
    have h1 := abs_sub (A (finProdFinEquiv (i, j))).toInt
      (matMulScaledSpec m 24 A Bmat (finProdFinEquiv (i, j))).toInt
    have hnum : (2 ^ 24 : ℤ) + 2304 * (2 ^ 24 : ℤ) < (2 ^ 63 : ℤ) := by norm_num
    linarith
  have hsub_toInt :
      (A (finProdFinEquiv (i, j)) - matMulScaledSpec m 24 A Bmat (finProdFinEquiv (i, j))).toInt =
      (A (finProdFinEquiv (i, j))).toInt -
        (matMulScaledSpec m 24 A Bmat (finProdFinEquiv (i, j))).toInt := by
    have hA_eq : A (finProdFinEquiv (i, j)) =
        BitVec.ofInt wordBits (A (finProdFinEquiv (i, j))).toInt := BitVec.ofInt_toInt.symm
    have hM_eq : matMulScaledSpec m 24 A Bmat (finProdFinEquiv (i, j)) =
        BitVec.ofInt wordBits (matMulScaledSpec m 24 A Bmat (finProdFinEquiv (i, j))).toInt :=
      BitVec.ofInt_toInt.symm
    have hsub_bv : BitVec.ofInt wordBits (A (finProdFinEquiv (i, j))).toInt -
        BitVec.ofInt wordBits (matMulScaledSpec m 24 A Bmat (finProdFinEquiv (i, j))).toInt =
        BitVec.ofInt wordBits ((A (finProdFinEquiv (i, j))).toInt -
          (matMulScaledSpec m 24 A Bmat (finProdFinEquiv (i, j))).toInt) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofInt, wordBits]
      omega
    conv_lhs => rw [hA_eq, hM_eq, hsub_bv]
    rw [BitVec.toInt_ofInt]
    simp only [wordBits]
    have habs := abs_lt.mp hdiff_bound
    exact Int.bmod_eq_of_le (by norm_num at *; omega) (by norm_num at *; omega)
  rw [hsub_toInt]
  push_cast
  ring

/-- Pure specification of one `B`-bit scaled slot refinement step. -/
@[expose] def refineSlotScaledSpec (m B cap : ℕ)
    (ps : Fin (cap * (m * m)) → Crypto.Word) (active : Fin cap → Crypto.Word)
    (j : Fin cap) (q : Fin (m * m) → Crypto.Word) :
    (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) :=
  if active j = 1 then
    let p := getSlotMat m cap ps j
    let (p₁, p₂) := splitByPairScaledSpec m B p q
    let z₁ := isZeroMatSpec m p₁
    let z₂ := isZeroMatSpec m p₂
    if z₁ = 0 ∧ z₂ = 0 then
      insertFirstFree m cap (setSlotMat m cap ps j p₁) active p₂
    else if z₁ = 0 then
      (setSlotMat m cap ps j p₁, active)
    else if z₂ = 0 then
      (setSlotMat m cap ps j p₂, active)
    else
      (ps, Function.update active j 0)
  else
    (ps, active)

theorem refineSlotScaledSpec_zero (m cap : ℕ)
    (ps : Fin (cap * (m * m)) → Crypto.Word) (active : Fin cap → Crypto.Word)
    (j : Fin cap) (q : Fin (m * m) → Crypto.Word) :
    refineSlotScaledSpec m 0 cap ps active j q = refineSlotSpec m cap ps active j q := by
  simp only [refineSlotScaledSpec, refineSlotSpec, splitByPairScaledSpec_zero]

/-- Pure specification of one full `B`-bit scaled `Pair.splitBy` refinement step by `q`. -/
@[expose] def splitByStepScaledSpec (m B cap : ℕ)
    (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word)
    (sumP : Fin (m * m) → Crypto.Word)
    (q : Fin (m * m) → Crypto.Word) :
    (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × (Fin (m * m) → Crypto.Word) :=
  let q_rem := matSub64Spec m q (matMulScaledSpec m B q sumP)
  let (ps₁, act₁) := Fin.foldl cap (fun st j =>
    if active j = 1 then refineSlotScaledSpec m B cap st.1 st.2 j q else st) (ps, active)
  if isZeroMatSpec m q_rem = 0 then
    let (ps₂, act₂) := insertFirstFree m cap ps₁ act₁ q_rem
    (ps₂, act₂, matAdd64Spec m sumP q_rem)
  else
    (ps₁, act₁, sumP)

theorem splitByStepScaledSpec_zero (m cap : ℕ)
    (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word)
    (sumP q : Fin (m * m) → Crypto.Word) :
    splitByStepScaledSpec m 0 cap ps active sumP q = splitByStepSpec m cap ps active sumP q := by
  simp only [splitByStepScaledSpec, splitByStepSpec, matMulScaledSpec_zero, refineSlotScaledSpec_zero]

/-- Full `B`-bit scaled `Pair.splitProj` loop specification over `k` scaled generators `gs`. -/
@[expose] def splitProjLoopScaledSpec (m B cap k : ℕ)
    (gs : Fin k → Fin (m * m) → Crypto.Word) :
    (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × (Fin (m * m) → Crypto.Word) :=
  Fin.foldl k (fun st t =>
    splitByStepScaledSpec m B cap st.1 st.2.1 st.2.2 (halfOneSubScaledSpec m B (gs t)))
    (fun _ => 0, fun _ => 0, fun _ => 0)

theorem splitProjLoopScaledSpec_zero (m cap k : ℕ)
    (gs : Fin k → Fin (m * m) → Crypto.Word) :
    splitProjLoopScaledSpec m 0 cap k gs = splitProjLoopSpec m cap k gs := by
  simp only [splitProjLoopScaledSpec, splitProjLoopSpec, splitByStepScaledSpec_zero,
    halfOneSubScaledSpec_zero]

/-! ## 7. Executable `Crypto.Lang` Scaled Procedures & Exact Denotational Proofs -/

private lemma foldl_copyVec_scaled {N : ℕ} (src dst : Fin N → Crypto.Word) :
    Fin.foldl N (fun (a : Fin N → Crypto.Word) (i : Fin N) => Function.update a i (src i)) dst =
      src := by
  have hgen : ∀ (n : ℕ) (hn : n ≤ N),
      Fin.foldl n (fun (a : Fin N → Crypto.Word) (i : Fin n) =>
        Function.update a ⟨i.val, by omega⟩ (src ⟨i.val, by omega⟩)) dst =
      fun k => if k.val < n then src k else dst k := by
    intro n; induction n with
    | zero => intro _; funext k; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      funext k
      by_cases hk : k = ⟨s, hs⟩
      · subst hk; simp
      · rw [Function.update_of_ne hk]
        by_cases hlt : k.val < s
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have hge : ¬k.val < s + 1 :=
            fun h => hk (Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hlt) h))
          simp [hlt, hge]
  funext k
  have h := congrFun (hgen N le_rfl) k
  simpa only [Fin.eta, k.isLt, ↓reduceIte] using h

private lemma bitVec_xor_eq_zero_iff_scaled (a b : Crypto.Word) : (a ^^^ b = 0) ↔ a = b := by
  have h0 : (0 : Crypto.Word) = 0#wordBits := rfl
  rw [h0, BitVec.xor_eq_zero_iff]

private lemma bitVec_ofNat_xor_eq_zero_iff_scaled {cap : ℕ} (hcap : cap < 2 ^ wordBits)
    (j0 j : Fin cap) :
    (BitVec.ofNat wordBits j0.val ^^^ BitVec.ofNat wordBits j.val = 0) ↔ j = j0 := by
  rw [bitVec_xor_eq_zero_iff_scaled]
  constructor
  · intro h
    have hv := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans j0.isLt hcap),
      Nat.mod_eq_of_lt (lt_trans j.isLt hcap)] at hv
    exact Fin.ext hv.symm
  · intro h; subst h; rfl

/-- Local-scratch 2-`var` `insertFirstFree` wrapper. -/
@[expose] proc insertFirstFreeLocalProc (m cap : ℕ)
    (in src : vec (m * m))
    (var ps : vec (cap * (m * m)))
    (var active : vec cap)
    using Arity.empty.withCoin.qsig :=
  var insFlag : word
  insertFirstFreeProc m cap src ps active insFlag

theorem den_insertFirstFreeLocalProc (m cap : ℕ)
    (src : Fin (m * m) → Crypto.Word)
    (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word) :
    ⟦insertFirstFreeLocalProc m cap⟧ { src } { ps, active } =
      .done { ps := (insertFirstFree m cap ps active src).1,
              active := (insertFirstFree m cap ps active src).2 } := by
  have ⟨_, hden⟩ := den_insertFirstFreeProc m cap src ps active 0
  run_proc [insertFirstFreeLocalProc, hden]

/-- Read `active[j_idx]` dynamically. -/
@[expose] proc readActiveSlotProc (cap : ℕ)
    (in j_idx : word)
    (in active : vec cap)
    (var out : word)
    using Arity.empty.withCoin.qsig :=
  out := 0
  for j in range cap do
    if j_idx = (j : Crypto.Word) then
      out := active[j]

/-- Read slot `j_idx` of `ps` dynamically into `out`. -/
@[expose] proc readSlotMatDynProc (m cap : ℕ)
    (in j_idx : word)
    (in ps : vec (cap * (m * m)))
    (var out : vec (m * m))
    using Arity.empty.withCoin.qsig :=
  for j in range cap do
    if j_idx = (j : Crypto.Word) then
      for idx in range (m * m) do
        out[idx] := ps[j * (m * m) + idx]

/-- Write `mat` into slot `j_idx` of `ps` dynamically. -/
@[expose] proc writeSlotMatDynProc (m cap : ℕ)
    (in j_idx : word)
    (in mat : vec (m * m))
    (var ps : vec (cap * (m * m)))
    using Arity.empty.withCoin.qsig :=
  for j in range cap do
    if j_idx = (j : Crypto.Word) then
      for idx in range (m * m) do
        ps[j * (m * m) + idx] := mat[idx]

/-- Clear `active[j_idx] := 0` dynamically. -/
@[expose] proc clearActiveSlotProc (cap : ℕ)
    (in j_idx : word)
    (var active : vec cap)
    using Arity.empty.withCoin.qsig :=
  for j in range cap do
    if j_idx = (j : Crypto.Word) then
      active[j] := 0

theorem den_readActiveSlotProc (cap : ℕ) (hcap : cap < 2 ^ wordBits)
    (j0 : Fin cap) (active : Fin cap → Crypto.Word) (out : Crypto.Word) :
    ⟦readActiveSlotProc cap⟧ { j_idx := BitVec.ofNat wordBits j0.val, active } { out } =
      .done { out := active j0 } := by
  run_proc [readActiveSlotProc]
  have hgen : ∀ (n : ℕ) (hn : n ≤ cap),
      Fin.foldl n (fun (s : Crypto.Word) (j : Fin n) =>
        (if BitVec.ofNat wordBits j0.val ^^^ BitVec.ofNat wordBits j.val = 0 then
          (active ⟨j.val, by omega⟩, ())
        else (s, ())).1) 0 =
      if j0.val < n then active j0 else 0 := by
    intro n; induction n with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      by_cases hjs : (⟨s, hs⟩ : Fin cap) = j0
      · have hj0s : j0.val = s := (congrArg Fin.val hjs).symm
        rw [ite_eq_right (by omega : ¬j0.val < s),
            ite_eq_left ((bitVec_ofNat_xor_eq_zero_iff_scaled hcap j0 ⟨s, hs⟩).mpr hjs),
            ite_eq_left (by omega : j0.val < s + 1), hjs]
      · rw [ite_eq_right (fun h => hjs ((bitVec_ofNat_xor_eq_zero_iff_scaled hcap j0 ⟨s, hs⟩).mp h))]
        by_cases hlt : j0.val < s
        · rw [ite_eq_left hlt, ite_eq_left (by omega : j0.val < s + 1)]
        · have hne : j0.val ≠ s := fun h => hjs (Fin.ext h.symm)
          rw [ite_eq_right hlt, ite_eq_right (by omega : ¬j0.val < s + 1)]
  have hcap_res := hgen cap le_rfl
  rw [ite_eq_left j0.isLt] at hcap_res
  simp only [Fin.eta] at hcap_res
  exact congrArg (fun x => ITree.done (x, ())) hcap_res

theorem den_readSlotMatDynProc (m cap : ℕ) (hcap : cap < 2 ^ wordBits)
    (j0 : Fin cap) (ps : Fin (cap * (m * m)) → Crypto.Word) (out : Fin (m * m) → Crypto.Word) :
    ⟦readSlotMatDynProc m cap⟧ { j_idx := BitVec.ofNat wordBits j0.val, ps } { out } =
      .done { out := getSlotMat m cap ps j0 } := by
  run_proc [readSlotMatDynProc]
  have hgen : ∀ (n : ℕ) (hn : n ≤ cap),
      Fin.foldl n (fun (s : Fin (m * m) → Crypto.Word) (j : Fin n) =>
        (if BitVec.ofNat wordBits j0.val ^^^ BitVec.ofNat wordBits j.val = 0 then
          (Fin.foldl (m * m) (fun a idx => Function.update a idx
            (ps ⟨j.val * (m * m) + idx.val, by nlinarith [show j.val < cap by omega, idx.isLt]⟩)) s, ())
        else (s, ())).1) out =
      if j0.val < n then getSlotMat m cap ps j0 else out := by
    intro n; induction n with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      by_cases hjs : (⟨s, hs⟩ : Fin cap) = j0
      · have hj0s : j0.val = s := (congrArg Fin.val hjs).symm
        rw [ite_eq_right (by omega : ¬j0.val < s),
            ite_eq_left ((bitVec_ofNat_xor_eq_zero_iff_scaled hcap j0 ⟨s, hs⟩).mpr hjs),
            ite_eq_left (by omega : j0.val < s + 1)]
        have hcp : Fin.foldl (m * m) (fun a idx => Function.update a idx
            (ps ⟨s * (m * m) + idx.val, by nlinarith [hs, idx.isLt]⟩)) out =
            getSlotMat m cap ps ⟨s, hs⟩ := foldl_copyVec_scaled (getSlotMat m cap ps ⟨s, hs⟩) out
        rw [hcp, hjs]
      · rw [ite_eq_right (fun h => hjs ((bitVec_ofNat_xor_eq_zero_iff_scaled hcap j0 ⟨s, hs⟩).mp h))]
        by_cases hlt : j0.val < s
        · rw [ite_eq_left hlt, ite_eq_left (by omega : j0.val < s + 1)]
        · have hne : j0.val ≠ s := fun h => hjs (Fin.ext h.symm)
          rw [ite_eq_right hlt, ite_eq_right (by omega : ¬j0.val < s + 1)]
  have hcap_res := hgen cap le_rfl
  rw [ite_eq_left j0.isLt] at hcap_res
  exact congrArg (fun x => ITree.done (x, ())) hcap_res

theorem den_writeSlotMatDynProc (m cap : ℕ) (hcap : cap < 2 ^ wordBits)
    (j0 : Fin cap) (mat : Fin (m * m) → Crypto.Word) (ps : Fin (cap * (m * m)) → Crypto.Word) :
    ⟦writeSlotMatDynProc m cap⟧ { j_idx := BitVec.ofNat wordBits j0.val, mat } { ps } =
      .done { ps := setSlotMat m cap ps j0 mat } := by
  run_proc [writeSlotMatDynProc]
  have hgen : ∀ (n : ℕ) (hn : n ≤ cap),
      Fin.foldl n (fun (s : Fin (cap * (m * m)) → Crypto.Word) (j : Fin n) =>
        (if BitVec.ofNat wordBits j0.val ^^^ BitVec.ofNat wordBits j.val = 0 then
          (Fin.foldl (m * m) (fun a idx => Function.update a
            ⟨j.val * (m * m) + idx.val, by nlinarith [show j.val < cap by omega, idx.isLt]⟩ (mat idx)) s, ())
        else (s, ())).1) ps =
      if j0.val < n then setSlotMat m cap ps j0 mat else ps := by
    intro n; induction n with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      by_cases hjs : (⟨s, hs⟩ : Fin cap) = j0
      · have hj0s : j0.val = s := (congrArg Fin.val hjs).symm
        rw [ite_eq_right (by omega : ¬j0.val < s),
            ite_eq_left ((bitVec_ofNat_xor_eq_zero_iff_scaled hcap j0 ⟨s, hs⟩).mpr hjs),
            ite_eq_left (by omega : j0.val < s + 1)]
        have hst : Fin.foldl (m * m) (fun a idx => Function.update a
            ⟨s * (m * m) + idx.val, by nlinarith [hs, idx.isLt]⟩ (mat idx)) ps =
            setSlotMat m cap ps ⟨s, hs⟩ mat := foldl_setSlotMat ps ⟨s, hs⟩ mat
        rw [hst, hjs]
      · rw [ite_eq_right (fun h => hjs ((bitVec_ofNat_xor_eq_zero_iff_scaled hcap j0 ⟨s, hs⟩).mp h))]
        by_cases hlt : j0.val < s
        · rw [ite_eq_left hlt, ite_eq_left (by omega : j0.val < s + 1)]
        · have hne : j0.val ≠ s := fun h => hjs (Fin.ext h.symm)
          rw [ite_eq_right hlt, ite_eq_right (by omega : ¬j0.val < s + 1)]
  have hcap_res := hgen cap le_rfl
  rw [ite_eq_left j0.isLt] at hcap_res
  exact congrArg (fun x => ITree.done (x, ())) hcap_res

theorem den_clearActiveSlotProc (cap : ℕ) (hcap : cap < 2 ^ wordBits)
    (j0 : Fin cap) (active : Fin cap → Crypto.Word) :
    ⟦clearActiveSlotProc cap⟧ { j_idx := BitVec.ofNat wordBits j0.val } { active } =
      .done { active := Function.update active j0 0 } := by
  run_proc [clearActiveSlotProc]
  have hgen : ∀ (n : ℕ) (hn : n ≤ cap),
      Fin.foldl n (fun (s : Fin cap → Crypto.Word) (j : Fin n) =>
        (if BitVec.ofNat wordBits j0.val ^^^ BitVec.ofNat wordBits j.val = 0 then
          (Function.update s ⟨j.val, by omega⟩ 0, ())
        else (s, ())).1) active =
      if j0.val < n then Function.update active j0 0 else active := by
    intro n; induction n with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      by_cases hjs : (⟨s, hs⟩ : Fin cap) = j0
      · have hj0s : j0.val = s := (congrArg Fin.val hjs).symm
        rw [ite_eq_right (by omega : ¬j0.val < s),
            ite_eq_left ((bitVec_ofNat_xor_eq_zero_iff_scaled hcap j0 ⟨s, hs⟩).mpr hjs),
            ite_eq_left (by omega : j0.val < s + 1), hjs]
      · rw [ite_eq_right (fun h => hjs ((bitVec_ofNat_xor_eq_zero_iff_scaled hcap j0 ⟨s, hs⟩).mp h))]
        by_cases hlt : j0.val < s
        · rw [ite_eq_left hlt, ite_eq_left (by omega : j0.val < s + 1)]
        · have hne : j0.val ≠ s := fun h => hjs (Fin.ext h.symm)
          rw [ite_eq_right hlt, ite_eq_right (by omega : ¬j0.val < s + 1)]
  have hcap_res := hgen cap le_rfl
  rw [ite_eq_left j0.isLt] at hcap_res
  simp only [Fin.eta] at hcap_res
  exact congrArg (fun x => ITree.done (x, ())) hcap_res

/-- Executable `Crypto.Lang` procedure performing one `B`-bit scaled slot refinement. -/
@[expose] proc refineSlotScaledProc (m B cap : ℕ)
    (in q : vec (m * m))
    (in j_idx : word)
    (var ps : vec (cap * (m * m)))
    (var active : vec cap)
    using Arity.empty.withCoin.qsig :=
  var act : word
  readActiveSlotProc cap j_idx active act
  if act = 1 then
    var cur : vec (m * m)
    var p₁ : vec (m * m)
    var p₂ : vec (m * m)
    var z₁ : word
    var z₂ : word
    readSlotMatDynProc m cap j_idx ps cur
    splitByPairScaledProc m B cur q p₁ p₂
    isZeroMatProc m p₁ z₁
    isZeroMatProc m p₂ z₂
    if z₁ = 0 then
      if z₂ = 0 then
        writeSlotMatDynProc m cap j_idx p₁ ps
        insertFirstFreeLocalProc m cap p₂ ps active
      else
        writeSlotMatDynProc m cap j_idx p₁ ps
    else
      if z₂ = 0 then
        writeSlotMatDynProc m cap j_idx p₂ ps
      else
        clearActiveSlotProc cap j_idx active

theorem den_refineSlotScaledProc (m B cap : ℕ) (hcap : cap < 2 ^ wordBits)
    (q : Fin (m * m) → Crypto.Word) (j0 : Fin cap)
    (ps : Fin (cap * (m * m)) → Crypto.Word) (active : Fin cap → Crypto.Word) :
    ⟦refineSlotScaledProc m B cap⟧ { q, j_idx := BitVec.ofNat wordBits j0.val } { ps, active } =
      .done { ps := (refineSlotScaledSpec m B cap ps active j0 q).1,
              active := (refineSlotScaledSpec m B cap ps active j0 q).2 } := by
  run_proc [refineSlotScaledProc, den_readActiveSlotProc cap hcap j0,
    den_readSlotMatDynProc m cap hcap j0, den_splitByPairScaledProc, den_isZeroMatProc,
    den_writeSlotMatDynProc m cap hcap j0, den_insertFirstFreeLocalProc,
    den_clearActiveSlotProc cap hcap j0]
  unfold refineSlotScaledSpec splitByPairScaledSpec
  by_cases ha : active j0 = 1
  · rw [ite_eq_left ((bitVec_xor_eq_zero_iff_scaled _ _).mpr ha), ite_eq_left ha]
    dsimp only
    by_cases hz1 : isZeroMatSpec m (matMulScaledSpec m B (getSlotMat m cap ps j0) q) = 0
    · by_cases hz2 : isZeroMatSpec m (matSub64Spec m (getSlotMat m cap ps j0)
          (matMulScaledSpec m B (getSlotMat m cap ps j0) q)) = 0
      · simp only [hz1, hz2, and_self, ↓reduceIte]
      · simp only [hz1, hz2, and_false, ↓reduceIte]
    · by_cases hz2 : isZeroMatSpec m (matSub64Spec m (getSlotMat m cap ps j0)
          (matMulScaledSpec m B (getSlotMat m cap ps j0) q)) = 0
      · simp only [hz1, hz2, false_and, ↓reduceIte]
      · simp only [hz1, hz2, false_and, ↓reduceIte]
  · rw [ite_eq_right (fun h => ha ((bitVec_xor_eq_zero_iff_scaled _ _).mp h)), ite_eq_right ha]

/-- Executable `Crypto.Lang` procedure performing one `B`-bit scaled `Pair.splitBy` refinement
step by `q` on `(ps, active, sumP)`. -/
@[expose] proc splitByStepScaledProc (m B cap : ℕ)
    (in q : vec (m * m))
    (var ps : vec (cap * (m * m)))
    (var active : vec cap)
    (var sumP : vec (m * m))
    using Arity.empty.withCoin.qsig :=
  var oldAct : vec cap
  var q_mul : vec (m * m)
  var q_rem : vec (m * m)
  var sum_tmp : vec (m * m)
  var z_rem : word
  for j in range cap do
    oldAct[j] := active[j]
  matMulScaledProc m B q sumP q_mul
  matSub64Proc m q q_mul q_rem
  for j in range cap do
    if oldAct[j] = 1 then
      refineSlotScaledProc m B cap q (j : Crypto.Word) ps active
  isZeroMatProc m q_rem z_rem
  if z_rem = 0 then
    insertFirstFreeLocalProc m cap q_rem ps active
    matAdd64Proc m sumP q_rem sum_tmp
    for idx in range (m * m) do
      sumP[idx] := sum_tmp[idx]

theorem den_splitByStepScaledProc (m B cap : ℕ) (hcap : cap < 2 ^ wordBits)
    (q : Fin (m * m) → Crypto.Word)
    (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word)
    (sumP : Fin (m * m) → Crypto.Word) :
    ⟦splitByStepScaledProc m B cap⟧ { q } { ps, active, sumP } =
      .done { ps := (splitByStepScaledSpec m B cap ps active sumP q).1,
              active := (splitByStepScaledSpec m B cap ps active sumP q).2.1,
              sumP := (splitByStepScaledSpec m B cap ps active sumP q).2.2 } := by
  have hxor1 : ∀ w : Crypto.Word, (w ^^^ 1 = 0) ↔ w = 1 := fun w =>
    bitVec_xor_eq_zero_iff_scaled w 1
  run_proc [splitByStepScaledProc, den_matMulScaledProc, den_matSub64Proc,
    den_refineSlotScaledProc m B cap hcap, den_isZeroMatProc,
    den_insertFirstFreeLocalProc, den_matAdd64Proc]
  have hloop : ∀ (n : ℕ) (hn : n ≤ cap),
      Fin.foldl n (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) ×
          (Fin (m * m) → Crypto.Word) × Unit) (j : Fin n) =>
        let j' : Fin cap := ⟨j.val, by omega⟩
        let t :=
          if active j' ^^^ 1 = 0 then
            ((refineSlotScaledSpec m B cap s.1 s.2.1 j' q).1,
             (refineSlotScaledSpec m B cap s.1 s.2.1 j' q).2, ())
          else (s.1, s.2.1, ())
        (t.1, t.2.1, s.2.2)) (ps, active, sumP, ()) =
      let res := Fin.foldl n (fun st (j : Fin n) =>
        if active ⟨j.val, by omega⟩ = 1 then
          refineSlotScaledSpec m B cap st.1 st.2 ⟨j.val, by omega⟩ q
        else st) (ps, active)
      (res.1, res.2, sumP, ()) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      generalize Fin.foldl s (fun st (j : Fin s) =>
        if active ⟨j.val, by omega⟩ = 1 then
          refineSlotScaledSpec m B cap st.1 st.2 ⟨j.val, by omega⟩ q
        else st) (ps, active) = res
      rcases res with ⟨ps', act'⟩
      dsimp only
      by_cases ha : active ⟨s, hs⟩ = 1
      · rw [ite_eq_left ((hxor1 _).mpr ha), ite_eq_left ha]
      · rw [ite_eq_right (fun h => ha ((hxor1 _).mp h)), ite_eq_right ha]
  have hcap_loop := hloop cap le_rfl
  dsimp only at hcap_loop
  simp only [Fin.eta] at hcap_loop
  by_cases hz : isZeroMatSpec m (matSub64Spec m q (matMulScaledSpec m B q sumP)) = 0
  · simp only [hz, ↓reduceIte]
    have h1 :
        ((insertFirstFree m cap
            (Fin.foldl cap (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) ×
              (Fin (m * m) → Crypto.Word) × Unit) (j : Fin cap) =>
              let t :=
                if active j ^^^ 1 = 0 then
                  ((refineSlotScaledSpec m B cap s.1 s.2.1 j q).1,
                   (refineSlotScaledSpec m B cap s.1 s.2.1 j q).2, ())
                else (s.1, s.2.1, ())
              (t.1, t.2.1, s.2.2)) (ps, active, sumP, ())).1
            (Fin.foldl cap (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) ×
              (Fin (m * m) → Crypto.Word) × Unit) (j : Fin cap) =>
              let t :=
                if active j ^^^ 1 = 0 then
                  ((refineSlotScaledSpec m B cap s.1 s.2.1 j q).1,
                   (refineSlotScaledSpec m B cap s.1 s.2.1 j q).2, ())
                else (s.1, s.2.1, ())
              (t.1, t.2.1, s.2.2)) (ps, active, sumP, ())).2.1
            (matSub64Spec m q (matMulScaledSpec m B q sumP))).1,
          (insertFirstFree m cap
            (Fin.foldl cap (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) ×
              (Fin (m * m) → Crypto.Word) × Unit) (j : Fin cap) =>
              let t :=
                if active j ^^^ 1 = 0 then
                  ((refineSlotScaledSpec m B cap s.1 s.2.1 j q).1,
                   (refineSlotScaledSpec m B cap s.1 s.2.1 j q).2, ())
                else (s.1, s.2.1, ())
              (t.1, t.2.1, s.2.2)) (ps, active, sumP, ())).1
            (Fin.foldl cap (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) ×
              (Fin (m * m) → Crypto.Word) × Unit) (j : Fin cap) =>
              let t :=
                if active j ^^^ 1 = 0 then
                  ((refineSlotScaledSpec m B cap s.1 s.2.1 j q).1,
                   (refineSlotScaledSpec m B cap s.1 s.2.1 j q).2, ())
                else (s.1, s.2.1, ())
              (t.1, t.2.1, s.2.2)) (ps, active, sumP, ())).2.1
            (matSub64Spec m q (matMulScaledSpec m B q sumP))).2,
          fun idx => matAdd64Spec m
            (Fin.foldl cap (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) ×
              (Fin (m * m) → Crypto.Word) × Unit) (j : Fin cap) =>
              let t :=
                if active j ^^^ 1 = 0 then
                  ((refineSlotScaledSpec m B cap s.1 s.2.1 j q).1,
                   (refineSlotScaledSpec m B cap s.1 s.2.1 j q).2, ())
                else (s.1, s.2.1, ())
              (t.1, t.2.1, s.2.2)) (ps, active, sumP, ())).2.2.1
            (matSub64Spec m q (matMulScaledSpec m B q sumP)) idx,
          (Fin.foldl cap (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) ×
            (Fin (m * m) → Crypto.Word) × Unit) (j : Fin cap) =>
            let t :=
              if active j ^^^ 1 = 0 then
                ((refineSlotScaledSpec m B cap s.1 s.2.1 j q).1,
                 (refineSlotScaledSpec m B cap s.1 s.2.1 j q).2, ())
              else (s.1, s.2.1, ())
            (t.1, t.2.1, s.2.2)) (ps, active, sumP, ())).2.2.2) =
        ((splitByStepScaledSpec m B cap ps active sumP q).1,
         (splitByStepScaledSpec m B cap ps active sumP q).2.1,
         (splitByStepScaledSpec m B cap ps active sumP q).2.2, ()) := by
      rw [hcap_loop]
      unfold splitByStepScaledSpec
      dsimp only
      simp only [hz, ↓reduceIte]
    exact congrArg ITree.done h1
  · simp only [hz, ↓reduceIte]
    have h2 :
        Fin.foldl cap (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) ×
          (Fin (m * m) → Crypto.Word) × Unit) (j : Fin cap) =>
          let t :=
            if active j ^^^ 1 = 0 then
              ((refineSlotScaledSpec m B cap s.1 s.2.1 j q).1,
               (refineSlotScaledSpec m B cap s.1 s.2.1 j q).2, ())
            else (s.1, s.2.1, ())
          (t.1, t.2.1, s.2.2)) (ps, active, sumP, ()) =
        ((splitByStepScaledSpec m B cap ps active sumP q).1,
         (splitByStepScaledSpec m B cap ps active sumP q).2.1,
         (splitByStepScaledSpec m B cap ps active sumP q).2.2, ()) := by
      rw [hcap_loop]
      unfold splitByStepScaledSpec
      dsimp only
      simp only [hz, ↓reduceIte]
    exact congrArg ITree.done h2

/-- Executable `Crypto.Lang` procedure running the full `B`-bit scaled `Pair.splitProj` loop
over `k` scaled generators `gs : vec (k * (m * m))`. -/
@[expose] proc splitProjLoopScaledProc (m B cap k : ℕ)
    (in gs : vec (k * (m * m)))
    (var ps : vec (cap * (m * m)))
    (var active : vec cap)
    (var sumP : vec (m * m))
    using Arity.empty.withCoin.qsig :=
  var g_cur : vec (m * m)
  var q_cur : vec (m * m)
  for idx in range (cap * (m * m)) do
    ps[idx] := 0
  for j in range cap do
    active[j] := 0
  for idx in range (m * m) do
    sumP[idx] := 0
  for t in range k do
    for idx in range (m * m) do
      g_cur[idx] := gs[t * (m * m) + idx]
    halfOneSubScaledProc m B g_cur q_cur
    splitByStepScaledProc m B cap q_cur ps active sumP

theorem den_splitProjLoopScaledProc (m B cap k : ℕ) (hcap : cap < 2 ^ wordBits)
    (gs : Fin (k * (m * m)) → Crypto.Word)
    (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word)
    (sumP : Fin (m * m) → Crypto.Word) :
    ⟦splitProjLoopScaledProc m B cap k⟧ { gs } { ps, active, sumP } =
      .done
        { ps := (splitProjLoopScaledSpec m B cap k (getSlotMat m k gs)).1,
          active := (splitProjLoopScaledSpec m B cap k (getSlotMat m k gs)).2.1,
          sumP := (splitProjLoopScaledSpec m B cap k (getSlotMat m k gs)).2.2 } := by
  run_proc [splitProjLoopScaledProc, den_halfOneSubScaledProc, den_splitByStepScaledProc m B cap hcap]
  let g_step : ((Fin (m * m) → Crypto.Word) × (Fin (m * m) → Crypto.Word) ×
      (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × (Fin (m * m) → Crypto.Word) × Unit) →
      Fin k →
      ((Fin (m * m) → Crypto.Word) × (Fin (m * m) → Crypto.Word) ×
      (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × (Fin (m * m) → Crypto.Word) × Unit) :=
    fun s t' =>
      let g_t := Fin.foldl (m * m) (fun a idx =>
        Function.update a idx (gs ⟨t'.val * (m * m) + idx.val, by nlinarith [t'.isLt, idx.isLt]⟩)) s.2.1
      let q_t := halfOneSubScaledSpec m B g_t
      let sp := splitByStepScaledSpec m B cap s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 q_t
      (q_t, g_t, sp.1, sp.2.1, sp.2.2, s.2.2.2.2.2)
  have hgen : ∀ (n : ℕ) (hn : n ≤ k),
      let r := Fin.foldl n (fun s (t : Fin n) => g_step s ⟨t.val, by omega⟩)
        (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ())
      r.2.2 =
        let res := Fin.foldl n (fun st (t : Fin n) =>
          splitByStepScaledSpec m B cap st.1 st.2.1 st.2.2
            (halfOneSubScaledSpec m B (getSlotMat m k gs ⟨t.val, by omega⟩)))
          (fun _ => 0, fun _ => 0, fun _ => 0)
        (res.1, res.2.1, res.2.2, ()) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hih := ih (by omega)
      generalize Fin.foldl s (fun s' (t : Fin s) => g_step s' ⟨t.val, by omega⟩)
        (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ()) = prev at hih ⊢
      rcases prev with ⟨q', g', ps', act', sum', u'⟩
      dsimp only [g_step] at hih ⊢
      injection hih with hps' hrest
      injection hrest with hact' hrest2
      injection hrest2 with hsum' _
      rw [hps', hact', hsum']
      have hg : Fin.foldl (m * m) (fun a idx =>
          Function.update a idx (gs ⟨s * (m * m) + idx.val, by nlinarith [hs, idx.isLt]⟩)) g' =
          getSlotMat m k gs ⟨s, hs⟩ := foldl_copyVec_scaled (getSlotMat m k gs ⟨s, hs⟩) g'
      rw [hg]
  have hk := hgen k le_rfl
  dsimp only [g_step] at hk
  simp only [Fin.eta, splitProjLoopScaledSpec] at hk ⊢
  exact congrArg ITree.done hk

/-! ## 8. Exact Scaled Set-Level Correspondence with `QL.Pair.splitBy` -/

lemma activeRatSetScaled_insertFirstFree {m B cap : ℕ}
    (ps : Fin (cap * (m * m)) → Crypto.Word) (active : Fin cap → Crypto.Word)
    (M : Fin (m * m) → Crypto.Word)
    (hfree : ∃ j : Fin cap, active j = 0) :
    activeRatSetScaled m B cap (insertFirstFree m cap ps active M).1
        (insertFirstFree m cap ps active M).2 =
      insert (wordsToRatMatScaled m B M) (activeRatSetScaled m B cap ps active) := by
  rcases insertFirstFree_spec ps active M hfree with ⟨j0, hact0, heq⟩
  rw [heq]
  have h10 : (1 : Crypto.Word) ≠ 0 := by decide
  ext A
  simp only [activeRatSetScaled, Set.mem_insert_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj1, rfl⟩
    by_cases hjj0 : j = j0
    · subst hjj0
      left
      rw [getSlotMat_setSlotMat_self]
    · right
      rw [Function.update_of_ne hjj0] at hj1
      exact ⟨j, hj1, congrArg (wordsToRatMatScaled m B) (getSlotMat_setSlotMat_ne ps hjj0 M).symm⟩
  · rintro (rfl | ⟨j, hj1, rfl⟩)
    · exact ⟨j0, by simp, congrArg (wordsToRatMatScaled m B) (getSlotMat_setSlotMat_self ps j0 M)⟩
    · have hne : j ≠ j0 := by
        intro h; subst h; exact h10 (hj1.symm.trans hact0)
      exact ⟨j, by rw [Function.update_of_ne hne]; exact hj1,
        congrArg (wordsToRatMatScaled m B) (getSlotMat_setSlotMat_ne ps hne M)⟩

lemma refineSlotScaledSpec_partition {m B cap : ℕ}
    (ps : Fin (cap * (m * m)) → Crypto.Word) (active : Fin cap → Crypto.Word)
    (j : Fin cap) (q : Fin (m * m) → Crypto.Word)
    (hact : active j = 1)
    (hex : ExactMulDivSub64 m B (getSlotMat m cap ps j) q)
    (hfree : ∀ (p₁ p₂ : Fin (m * m) → Crypto.Word),
      (p₁, p₂) = splitByPairScaledSpec m B (getSlotMat m cap ps j) q →
      isZeroMatSpec m p₁ = 0 → isZeroMatSpec m p₂ = 0 →
      ∃ j0 : Fin cap, active j0 = 0)
    (S : Fin cap → Prop) (hjS : ¬S j) (hS_zero : ∀ k, active k = 0 → S k) :
    let res := refineSlotScaledSpec m B cap ps active j q
    let p := wordsToRatMatScaled m B (getSlotMat m cap ps j)
    let qR := wordsToRatMatScaled m B q
    (∀ k : Fin cap, ¬S k → k ≠ j →
      res.2 k = active k ∧ getSlotMat m cap res.1 k = getSlotMat m cap ps k) ∧
    (∀ k : Fin cap, res.2 k = 0 → S k ∨ k = j) ∧
    (∀ A, (∃ k : Fin cap, res.2 k = 1 ∧ (S k ∨ k = j) ∧
        wordsToRatMatScaled m B (getSlotMat m cap res.1 k) = A) ↔
      (∃ k : Fin cap, active k = 1 ∧ S k ∧ wordsToRatMatScaled m B (getSlotMat m cap ps k) = A) ∨
      ((A = p * qR ∨ A = p - p * qR) ∧ A ≠ 0)) := by
  unfold refineSlotScaledSpec
  rw [ite_eq_left hact]
  dsimp only [splitByPairScaledSpec]
  let pW := getSlotMat m cap ps j
  let p₁ := matMulScaledSpec m B pW q
  let p₂ := matSub64Spec m pW p₁
  have hp₁R : wordsToRatMatScaled m B p₁ =
      wordsToRatMatScaled m B pW * wordsToRatMatScaled m B q := hex.1
  have hp₂R : wordsToRatMatScaled m B p₂ =
      wordsToRatMatScaled m B pW - wordsToRatMatScaled m B pW * wordsToRatMatScaled m B q := hex.2
  have h10 : (1 : Crypto.Word) ≠ 0 := by decide
  by_cases hz1 : isZeroMatSpec m p₁ = 0
  · by_cases hz2 : isZeroMatSpec m p₂ = 0
    · have hfr : ∃ j0 : Fin cap, active j0 = 0 := hfree p₁ p₂ rfl hz1 hz2
      rcases insertFirstFree_spec (setSlotMat m cap ps j p₁) active p₂ hfr with ⟨j0, hj0, hins⟩
      have hne_j0 : j0 ≠ j := fun h => h10 (hact.symm.trans (h ▸ hj0))
      have hSj0 : S j0 := hS_zero j0 hj0
      rw [ite_eq_left ⟨hz1, hz2⟩, hins]
      dsimp only
      have hp1ne : wordsToRatMatScaled m B p₁ ≠ 0 :=
        (isZeroMatSpec_eq_zero_iff_wordsToRatMatScaled_ne_zero p₁).mp hz1
      have hp2ne : wordsToRatMatScaled m B p₂ ≠ 0 :=
        (isZeroMatSpec_eq_zero_iff_wordsToRatMatScaled_ne_zero p₂).mp hz2
      refine ⟨?_, ?_, ?_⟩
      · intro k hSk hkj
        have hkj0 : k ≠ j0 := fun h => hSk (h ▸ hSj0)
        exact ⟨Function.update_of_ne hkj0 _ _,
          (getSlotMat_setSlotMat_ne _ hkj0 p₂).trans (getSlotMat_setSlotMat_ne _ hkj p₁)⟩
      · intro k hk0
        by_cases hkj0 : k = j0
        · subst hkj0; simp at hk0
        · rw [Function.update_of_ne hkj0] at hk0
          exact Or.inl (hS_zero k hk0)
      · intro A
        constructor
        · rintro ⟨k, hk1, hSkj, rfl⟩
          by_cases hkj0 : k = j0
          · subst hkj0; rw [getSlotMat_setSlotMat_self]; exact Or.inr ⟨Or.inr hp₂R, hp2ne⟩
          · rw [Function.update_of_ne hkj0] at hk1
            rw [getSlotMat_setSlotMat_ne _ hkj0 p₂]
            by_cases hkj : k = j
            · subst hkj; rw [getSlotMat_setSlotMat_self]; exact Or.inr ⟨Or.inl hp₁R, hp1ne⟩
            · rw [getSlotMat_setSlotMat_ne _ hkj p₁]
              exact Or.inl ⟨k, hk1, hSkj.resolve_right hkj, rfl⟩
        · rintro (⟨k, hk1, hSk, rfl⟩ | ⟨rfl | rfl, _⟩)
          · have hkj0 : k ≠ j0 := fun h => h10 (hk1.symm.trans (h ▸ hj0))
            have hkj : k ≠ j := fun h => hjS (h ▸ hSk)
            exact ⟨k, by rw [Function.update_of_ne hkj0]; exact hk1, Or.inl hSk,
              by rw [getSlotMat_setSlotMat_ne _ hkj0 p₂, getSlotMat_setSlotMat_ne _ hkj p₁]⟩
          · exact ⟨j, by rw [Function.update_of_ne hne_j0.symm]; exact hact, Or.inr rfl,
              by rw [getSlotMat_setSlotMat_ne _ hne_j0.symm p₂, getSlotMat_setSlotMat_self, hp₁R]⟩
          · exact ⟨j0, by simp, Or.inl hSj0, by rw [getSlotMat_setSlotMat_self, hp₂R]⟩
    · rw [ite_eq_right (fun h => hz2 h.2), ite_eq_left hz1]
      dsimp only
      have hp1ne : wordsToRatMatScaled m B p₁ ≠ 0 :=
        (isZeroMatSpec_eq_zero_iff_wordsToRatMatScaled_ne_zero p₁).mp hz1
      have hp2eq : wordsToRatMatScaled m B p₂ = 0 := by
        by_contra hne; exact hz2 ((isZeroMatSpec_eq_zero_iff_wordsToRatMatScaled_ne_zero p₂).mpr hne)
      refine ⟨fun k _ hkj => ⟨rfl, getSlotMat_setSlotMat_ne _ hkj p₁⟩,
              fun k hk0 => Or.inl (hS_zero k hk0), fun A => ?_⟩
      constructor
      · rintro ⟨k, hk1, hSkj, rfl⟩
        by_cases hkj : k = j
        · subst hkj; rw [getSlotMat_setSlotMat_self]; exact Or.inr ⟨Or.inl hp₁R, hp1ne⟩
        · rw [getSlotMat_setSlotMat_ne _ hkj p₁]
          exact Or.inl ⟨k, hk1, hSkj.resolve_right hkj, rfl⟩
      · rintro (⟨k, hk1, hSk, rfl⟩ | ⟨rfl | rfl, hAne⟩)
        · have hkj : k ≠ j := fun h => hjS (h ▸ hSk)
          exact ⟨k, hk1, Or.inl hSk, by rw [getSlotMat_setSlotMat_ne _ hkj p₁]⟩
        · exact ⟨j, hact, Or.inr rfl, by rw [getSlotMat_setSlotMat_self, hp₁R]⟩
        · exact absurd (hp₂R.symm.trans hp2eq) hAne
  · rw [ite_eq_right (fun h => hz1 h.1), ite_eq_right hz1]
    have hp1eq : wordsToRatMatScaled m B p₁ = 0 := by
      by_contra hne; exact hz1 ((isZeroMatSpec_eq_zero_iff_wordsToRatMatScaled_ne_zero p₁).mpr hne)
    by_cases hz2 : isZeroMatSpec m p₂ = 0
    · rw [ite_eq_left hz2]
      dsimp only
      have hp2ne : wordsToRatMatScaled m B p₂ ≠ 0 :=
        (isZeroMatSpec_eq_zero_iff_wordsToRatMatScaled_ne_zero p₂).mp hz2
      refine ⟨fun k _ hkj => ⟨rfl, getSlotMat_setSlotMat_ne _ hkj p₂⟩,
              fun k hk0 => Or.inl (hS_zero k hk0), fun A => ?_⟩
      constructor
      · rintro ⟨k, hk1, hSkj, rfl⟩
        by_cases hkj : k = j
        · subst hkj; rw [getSlotMat_setSlotMat_self]; exact Or.inr ⟨Or.inr hp₂R, hp2ne⟩
        · rw [getSlotMat_setSlotMat_ne _ hkj p₂]
          exact Or.inl ⟨k, hk1, hSkj.resolve_right hkj, rfl⟩
      · rintro (⟨k, hk1, hSk, rfl⟩ | ⟨rfl | rfl, hAne⟩)
        · have hkj : k ≠ j := fun h => hjS (h ▸ hSk)
          exact ⟨k, hk1, Or.inl hSk, by rw [getSlotMat_setSlotMat_ne _ hkj p₂]⟩
        · exact absurd (hp₁R.symm.trans hp1eq) hAne
        · exact ⟨j, hact, Or.inr rfl, by rw [getSlotMat_setSlotMat_self, hp₂R]⟩
    · rw [ite_eq_right hz2]
      dsimp only
      have hp2eq : wordsToRatMatScaled m B p₂ = 0 := by
        by_contra hne; exact hz2 ((isZeroMatSpec_eq_zero_iff_wordsToRatMatScaled_ne_zero p₂).mpr hne)
      refine ⟨fun k _ hkj => ⟨Function.update_of_ne hkj _ _, rfl⟩, ?_, fun A => ?_⟩
      · intro k hk0
        by_cases hkj : k = j
        · exact Or.inr hkj
        · rw [Function.update_of_ne hkj] at hk0
          exact Or.inl (hS_zero k hk0)
      · constructor
        · rintro ⟨k, hk1, hSkj, rfl⟩
          have hkj : k ≠ j := by
            intro h; subst h; simp only [Function.update_self] at hk1; exact h10 hk1.symm
          rw [Function.update_of_ne hkj] at hk1
          exact Or.inl ⟨k, hk1, hSkj.resolve_right hkj, rfl⟩
        · rintro (⟨k, hk1, hSk, rfl⟩ | ⟨rfl | rfl, hAne⟩)
          · have hkj : k ≠ j := fun h => hjS (h ▸ hSk)
            exact ⟨k, by rw [Function.update_of_ne hkj]; exact hk1, Or.inl hSk, rfl⟩
          · exact absurd (hp₁R.symm.trans hp1eq) hAne
          · exact absurd (hp₂R.symm.trans hp2eq) hAne

/-- **Exact Scaled `QL.Pair.splitBy` Set Correspondence**:
Under `ExactMulDivSub64` (e.g. `B = 24, m ≤ 2304` or `B = 0` exact integer) and sufficient free
slots, one step of `splitByStepScaledSpec m B cap` produces the exact set of nonzero matrices in
`QL.Pair.splitBy (activeRatListScaled m B cap ps active) (wordsToRatMatScaled m B q)`! -/
theorem activeRatSetScaled_splitByStepScaledSpec {m B cap : ℕ}
    (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word)
    (sumP q : Fin (m * m) → Crypto.Word)
    (_hact01 : ∀ j : Fin cap, active j = 0 ∨ active j = 1)
    (hsumP : wordsToRatMatScaled m B sumP = (activeRatListScaled m B cap ps active).sum)
    (horth : (activeRatListScaled m B cap ps active).Pairwise fun p p' => p * p' = 0)
    (hex_rem : ExactMulDivSub64 m B q sumP)
    (hex_slots : ∀ j : Fin cap, active j = 1 → ExactMulDivSub64 m B (getSlotMat m cap ps j) q)
    (hfree_loop : ∀ (n : ℕ) (hn : n < cap),
      let st := Fin.foldl n (fun st (j : Fin n) =>
        if active ⟨j.val, by omega⟩ = 1 then
          refineSlotScaledSpec m B cap st.1 st.2 ⟨j.val, by omega⟩ q
        else st) (ps, active)
      active ⟨n, hn⟩ = 1 →
      ∀ p₁ p₂, (p₁, p₂) = splitByPairScaledSpec m B (getSlotMat m cap ps ⟨n, hn⟩) q →
        isZeroMatSpec m p₁ = 0 → isZeroMatSpec m p₂ = 0 →
        ∃ j0 : Fin cap, st.2 j0 = 0)
    (hfree_rem :
      let st := Fin.foldl cap (fun st j =>
        if active j = 1 then refineSlotScaledSpec m B cap st.1 st.2 j q else st) (ps, active)
      isZeroMatSpec m (matSub64Spec m q (matMulScaledSpec m B q sumP)) = 0 →
      ∃ j0 : Fin cap, st.2 j0 = 0) :
    let res := splitByStepScaledSpec m B cap ps active sumP q
    activeRatSetScaled m B cap res.1 res.2.1 =
      { A | A ∈ QL.Pair.splitBy (activeRatListScaled m B cap ps active) (wordsToRatMatScaled m B q) } := by
  have h10 : (1 : Crypto.Word) ≠ 0 := by decide
  have hloop : ∀ (n : ℕ) (hn : n ≤ cap),
      let st := Fin.foldl n (fun st (j : Fin n) =>
        if active ⟨j.val, by omega⟩ = 1 then
          refineSlotScaledSpec m B cap st.1 st.2 ⟨j.val, by omega⟩ q
        else st) (ps, active)
      (∀ k : Fin cap, n ≤ k.val → active k = 1 →
        st.2 k = 1 ∧ getSlotMat m cap st.1 k = getSlotMat m cap ps k) ∧
      (∀ k : Fin cap, st.2 k = 0 → k.val < n ∨ active k ≠ 1) ∧
      (∀ A, (∃ k : Fin cap, st.2 k = 1 ∧ (k.val < n ∨ active k ≠ 1) ∧
          wordsToRatMatScaled m B (getSlotMat m cap st.1 k) = A) ↔
        (∃ k₀ : Fin cap, k₀.val < n ∧ active k₀ = 1 ∧
          (A = wordsToRatMatScaled m B (getSlotMat m cap ps k₀) * wordsToRatMatScaled m B q ∨
           A = wordsToRatMatScaled m B (getSlotMat m cap ps k₀) -
               wordsToRatMatScaled m B (getSlotMat m cap ps k₀) * wordsToRatMatScaled m B q) ∧
          A ≠ 0)) := by
    intro n; induction n with
    | zero =>
      intro _
      refine ⟨fun k _ hk1 => ⟨hk1, rfl⟩,
        fun k hk0 => Or.inr (fun h1 => h10 (h1.symm.trans hk0)), fun A => ?_⟩
      constructor
      · rintro ⟨k, hk1, hk0 | hne, _⟩
        · exact absurd hk0 (Nat.not_lt_zero _)
        · exact absurd hk1 hne
      · rintro ⟨k₀, hk₀, _⟩
        exact absurd hk₀ (Nat.not_lt_zero _)
    | succ s ih =>
      intro hs
      obtain ⟨hI1, hI2, hI3⟩ := ih (by omega)
      set st := Fin.foldl s (fun st (j : Fin s) =>
        if active ⟨j.val, by omega⟩ = 1 then
          refineSlotScaledSpec m B cap st.1 st.2 ⟨j.val, by omega⟩ q
        else st) (ps, active)
      have hfold_eq : Fin.foldl (s + 1) (fun st (j : Fin (s + 1)) =>
          if active ⟨j.val, by omega⟩ = 1 then
            refineSlotScaledSpec m B cap st.1 st.2 ⟨j.val, by omega⟩ q
          else st) (ps, active) =
        if active ⟨s, hs⟩ = 1 then
          refineSlotScaledSpec m B cap st.1 st.2 ⟨s, hs⟩ q
        else st := by
        rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]; rfl
      dsimp only
      rw [hfold_eq]
      by_cases hs1 : active ⟨s, hs⟩ = 1
      · rw [ite_eq_left hs1]
        obtain ⟨hst_act, hst_slot⟩ := hI1 ⟨s, hs⟩ le_rfl hs1
        have hpart := refineSlotScaledSpec_partition st.1 st.2 ⟨s, hs⟩ q hst_act
          (by rw [hst_slot]; exact hex_slots ⟨s, hs⟩ hs1)
          (by rw [hst_slot]; exact hfree_loop s hs hs1)
          (fun k => k.val < s ∨ active k ≠ 1)
          (by intro h; rcases h with hlt | hne; exact Nat.lt_irrefl s hlt; exact hne hs1)
          hI2
        obtain ⟨hp1, hp2, hp3⟩ := hpart
        have hS_iff : ∀ k : Fin cap, ((k.val < s ∨ active k ≠ 1) ∨ k = ⟨s, hs⟩) ↔
            (k.val < s + 1 ∨ active k ≠ 1) := by
          intro k
          constructor
          · rintro ((hlt | hne) | rfl)
            · exact Or.inl (Nat.lt_succ_of_lt hlt)
            · exact Or.inr hne
            · exact Or.inl (Nat.lt_succ_self s)
          · rintro (hlt | hne)
            · by_cases hks : k.val < s
              · exact Or.inl (Or.inl hks)
              · exact Or.inr (Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hks) hlt))
            · exact Or.inl (Or.inr hne)
        refine ⟨?_, ?_, ?_⟩
        · intro k hkge hk1
          have hkne : k ≠ ⟨s, hs⟩ := fun h => by
            subst h; exact Nat.not_lt_of_ge hkge (Nat.lt_succ_self s)
          have hnotS : ¬(k.val < s ∨ active k ≠ 1) := by
            intro h; rcases h with hlt | hne; omega; exact hne hk1
          obtain ⟨ha, hb⟩ := hp1 k hnotS hkne
          obtain ⟨ha0, hb0⟩ := hI1 k (by omega) hk1
          exact ⟨ha.trans ha0, hb.trans hb0⟩
        · intro k hk0
          exact (hS_iff k).mp (hp2 k hk0)
        · intro A
          have hiff1 : (∃ k : Fin cap,
              (refineSlotScaledSpec m B cap st.1 st.2 ⟨s, hs⟩ q).2 k = 1 ∧
              (k.val < s + 1 ∨ active k ≠ 1) ∧
              wordsToRatMatScaled m B
                (getSlotMat m cap (refineSlotScaledSpec m B cap st.1 st.2 ⟨s, hs⟩ q).1 k) = A) ↔
            (∃ k : Fin cap,
              (refineSlotScaledSpec m B cap st.1 st.2 ⟨s, hs⟩ q).2 k = 1 ∧
              ((k.val < s ∨ active k ≠ 1) ∨ k = ⟨s, hs⟩) ∧
              wordsToRatMatScaled m B
                (getSlotMat m cap (refineSlotScaledSpec m B cap st.1 st.2 ⟨s, hs⟩ q).1 k) = A) := by
            constructor <;> rintro ⟨k, h1, h2, h3⟩
            · exact ⟨k, h1, (hS_iff k).mpr h2, h3⟩
            · exact ⟨k, h1, (hS_iff k).mp h2, h3⟩
          rw [hiff1, hp3 A, hI3 A, hst_slot]
          constructor
          · rintro (⟨k₀, hk₀, ha, hA⟩ | hAs)
            · exact ⟨k₀, Nat.lt_succ_of_lt hk₀, ha, hA⟩
            · exact ⟨⟨s, hs⟩, Nat.lt_succ_self s, hs1, hAs⟩
          · rintro ⟨k₀, hk₀, ha, hA⟩
            by_cases hks : k₀.val < s
            · exact Or.inl ⟨k₀, hks, ha, hA⟩
            · have heq : k₀ = ⟨s, hs⟩ :=
                Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hks) hk₀)
              rw [heq] at hA
              exact Or.inr hA
      · rw [ite_eq_right hs1]
        have hS_iff : ∀ k : Fin cap,
            (k.val < s + 1 ∨ active k ≠ 1) ↔ (k.val < s ∨ active k ≠ 1) := by
          intro k
          constructor
          · rintro (hlt | hne)
            · by_cases hks : k.val < s
              · exact Or.inl hks
              · have heq : k = ⟨s, hs⟩ :=
                  Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hks) hlt)
                exact Or.inr (heq ▸ hs1)
            · exact Or.inr hne
          · rintro (hlt | hne)
            · exact Or.inl (Nat.lt_succ_of_lt hlt)
            · exact Or.inr hne
        refine ⟨fun k hkge hk1 => hI1 k (by omega) hk1,
                fun k hk0 => (hS_iff k).mpr (hI2 k hk0), fun A => ?_⟩
        constructor
        · rintro ⟨k, hk1, hSk, hA⟩
          rcases (hI3 A).mp ⟨k, hk1, (hS_iff k).mp hSk, hA⟩ with ⟨k₀, hk₀, ha, hcond⟩
          exact ⟨k₀, Nat.lt_succ_of_lt hk₀, ha, hcond⟩
        · rintro ⟨k₀, hk₀, ha, hcond⟩
          have hks : k₀.val < s := by
            by_contra hge
            have heq : k₀ = ⟨s, hs⟩ :=
              Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hge) hk₀)
            exact hs1 (heq ▸ ha)
          rcases (hI3 A).mpr ⟨k₀, hks, ha, hcond⟩ with ⟨k, hk1, hSk, hA⟩
          exact ⟨k, hk1, (hS_iff k).mpr hSk, hA⟩
  obtain ⟨_, _, hcap⟩ := hloop cap le_rfl
  have hps1 : ∀ A, A ∈ activeRatSetScaled m B cap
      (Fin.foldl cap (fun st j =>
        if active j = 1 then refineSlotScaledSpec m B cap st.1 st.2 j q else st) (ps, active)).1
      (Fin.foldl cap (fun st j =>
        if active j = 1 then refineSlotScaledSpec m B cap st.1 st.2 j q else st) (ps, active)).2 ↔
      ∃ p ∈ activeRatListScaled m B cap ps active,
        (A = p * wordsToRatMatScaled m B q ∨ A = p - p * wordsToRatMatScaled m B q) ∧ A ≠ 0 := by
    intro A
    have hcapA := hcap A
    simp only [Fin.eta, Fin.isLt, true_or, true_and] at hcapA
    change (∃ k : Fin cap, _ ∧ _) ↔ _
    rw [hcapA]
    constructor
    · rintro ⟨k₀, hk1, hA⟩
      exact ⟨wordsToRatMatScaled m B (getSlotMat m cap ps k₀),
        (mem_activeRatListScaled_iff ps active _).mpr ⟨k₀, hk1, rfl⟩, hA⟩
    · rintro ⟨p, hp, hA⟩
      rcases (mem_activeRatListScaled_iff ps active p).mp hp with ⟨k₀, hk1, rfl⟩
      exact ⟨k₀, hk1, hA⟩
  have hprod : wordsToRatMatScaled m B (matSub64Spec m q (matMulScaledSpec m B q sumP)) =
      wordsToRatMatScaled m B q * ((activeRatListScaled m B cap ps active).map (1 - ·)).prod := by
    rw [hex_rem.2, hsumP, QL.Pair.prod_one_sub horth, mul_sub, mul_one]
  have hmem_splitBy : ∀ A, A ∈ QL.Pair.splitBy (activeRatListScaled m B cap ps active)
      (wordsToRatMatScaled m B q) ↔
      ((∃ p ∈ activeRatListScaled m B cap ps active,
          A = p * wordsToRatMatScaled m B q ∨ A = p - p * wordsToRatMatScaled m B q) ∨
       A = wordsToRatMatScaled m B q *
         ((activeRatListScaled m B cap ps active).map (1 - ·)).prod) ∧ A ≠ 0 := by
    intro A
    simp [QL.Pair.splitBy, or_and_right]
  unfold splitByStepScaledSpec
  dsimp only
  set q_rem := matSub64Spec m q (matMulScaledSpec m B q sumP)
  set st₁ := Fin.foldl cap (fun st j =>
    if active j = 1 then refineSlotScaledSpec m B cap st.1 st.2 j q else st) (ps, active)
  by_cases hz : isZeroMatSpec m q_rem = 0
  · rw [ite_eq_left hz]
    dsimp only
    have hfr := hfree_rem hz
    rw [activeRatSetScaled_insertFirstFree st₁.1 st₁.2 q_rem hfr]
    have hqne : wordsToRatMatScaled m B q_rem ≠ 0 :=
      (isZeroMatSpec_eq_zero_iff_wordsToRatMatScaled_ne_zero q_rem).mp hz
    ext A
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, hmem_splitBy, hps1]
    rw [hprod] at hqne ⊢
    constructor
    · rintro (rfl | ⟨p, hp, hA, hAne⟩)
      · exact ⟨Or.inr rfl, hqne⟩
      · exact ⟨Or.inl ⟨p, hp, hA⟩, hAne⟩
    · rintro ⟨⟨p, hp, hA⟩ | rfl, hAne⟩
      · exact Or.inr ⟨p, hp, hA, hAne⟩
      · exact Or.inl rfl
  · rw [ite_eq_right hz]
    dsimp only
    have hqeq : wordsToRatMatScaled m B q_rem = 0 := by
      by_contra hne
      exact hz ((isZeroMatSpec_eq_zero_iff_wordsToRatMatScaled_ne_zero q_rem).mpr hne)
    ext A
    simp only [Set.mem_ofPred_eq, hmem_splitBy, hps1]
    rw [hprod] at hqeq
    constructor
    · rintro ⟨p, hp, hA, hAne⟩
      exact ⟨Or.inl ⟨p, hp, hA⟩, hAne⟩
    · rintro ⟨⟨p, hp, hA⟩ | rfl, hAne⟩
      · exact ⟨p, hp, hA, hAne⟩
      · exact absurd hqeq hAne

end QL.MLKEMn256

end
