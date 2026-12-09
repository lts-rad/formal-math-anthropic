/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.QuantumBacktrack.CBDTypicalAndReps
public import QL.MLKEMn256.MLKEMDirectGoodKeysBridge
import Mathlib.Probability.Independence.Integration

/-!
# Exact 3-Level Representation-MitM Specification & Probabilistic Analysis for ML-KEM-512

Provides the complete pure mathematical specification and unconditional probabilistic correctness
proof for the `< 2^500` 3-level Representation-MitM key-recovery algorithm on ML-KEM-512:

1. **Tight `leaf274` Bound (`card_leaf274_le_tight`) & Exact `O(m)` Lexicographic Leaf Enumerator
   (`nextLeaf`, `leafEnumEquiv`)**:
   - Proves `leaf274.card ≤ 5 * 2 ^ 389` using exact `304 / 181` geometric dominance.
   - Defines the 6-line carry-scan `nextLeaf m W` and proves iterating `nextLeaf` from `0` for
     `(leafSet m W).card` steps visits every element of `leafSet m W` bijectively.
2. **Disjoint 3-Level Linear Maps (`h1L`, `h1R`, `h2Val`, `rootVal`, `fullAs`)**:
   - Connects the 274+274+32+148 disjoint coordinate split directly to `NegacyclicRank`'s
     `projH1`, `projH`, `projRoot` with zero trivial `Δs = 0` collisions at every level.
3. **Pure Deterministic Specification of One Outer Trial (`oneOuterTrial`)**:
   - Exact dataflow matching the compiled `Crypto.Lang` implementation:
     - `tbl1`: 1-slot table over `M1 = 3329^36` (built once).
     - `L1_a, L1_b`: capped at `Cap1 = 2^373`, with precomputed `As(v) = A *ᵥ sPair(v)`.
     - `tbl2`: `K2 = 2^48` slots/bucket over `M2 = 3329^32`.
     - `Pass 2b / 2c`: flat cursor loop of `Cap2 = 2^447` ticks inserting into / probing
       `K3 = 8`-slot `tbl3` over `M3 = 8^148 = 2^444`, verifying candidates directly via
       precomputed `As_L + As_R`.
   - `T1 = 256` inner trials per side, `T2 = 65536` outer trials.
4. **Elementary Probability Tools (`paley_zygmund_finset`, `markov_finset`, `prob_wordMod3329_ge`)**:
   - Pointwise `(1 - 3329 / 2^64)^m` lower bound converting exact uniform `ZMod 3329` probabilities
     to `Word.toNat % 3329` 64-bit coin draws.
5. **`GoodKey512` & `forAllButFraction_goodKey512`**:
   - Proves `Minimal.ForAllButFraction (2 ^ (-(256 : ℝ) / 2 ^ 6)) GoodKey512` (`≤ 1 / 16`).
6. **`prob_oneOuterTrial_goodKey512` & `one_sub_pow_65536_le_third`**:
   - Proves every `GoodKey512` key is recovered in one outer trial (with 64-bit coin draws) with
     probability `≥ 1 / 46000`, so `T2 = 65536` independent outer trials succeed with probability
     `≥ 1 - (1 - 1 / 46000)^65536 ≥ 2 / 3`.
-/

public section

namespace QL.MLKEMn256.QuantumBacktrack

open scoped BigOperators
open MeasureTheory ProbabilityTheory Crypto QL.Minimal QL.Minimal.MLKEMLike QL.P01 QL.MLWE QL.KEM Matrix

/-! ### Part 1: Tight `leaf274` Bound & Exact `O(m)` Lexicographic Leaf Enumerator -/

/-- Tight upper bound `leaf274.card ≤ 5 * 2 ^ 389` via exact `304 / 181` geometric dominance
and 8-block `descFactorial` evaluation. -/
theorem card_leaf274_le_tight : leaf274.card ≤ 5 * 2 ^ 389 := by
  rw [leaf274, card_leafSet]
  have hgeom : ∀ k ≤ 123, 181 * ∑ w ∈ Finset.range (k + 1), (274).choose w * 2 ^ w ≤
      304 * ((274).choose k * 2 ^ k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hprev := ih (by omega)
      have hsucc : (k + 1) * (274).choose (k + 1) = (274).choose k * (274 - k) := by
        have h := Nat.choose_succ_right_eq 274 k; linarith
      have hratio : 304 * ((274).choose k * 2 ^ k) ≤ 123 * ((274).choose (k + 1) * 2 ^ (k + 1)) := by
        have h1 : 304 * (274).choose k ≤ 123 * (2 * (274).choose (k + 1)) := by
          have hk1 : k + 1 ≤ 123 := by omega
          have hk2 : 152 ≤ 274 - k := by omega
          have hmul : 304 * (274).choose k * (k + 1) ≤ 123 * (2 * (274).choose (k + 1)) * (k + 1) := by
            calc 304 * (274).choose k * (k + 1)
                = 2 * (k + 1) * (152 * (274).choose k) := by ring
              _ ≤ 2 * 123 * ((274 - k) * (274).choose k) :=
                  Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hk2)
              _ = 2 * 123 * ((274).choose k * (274 - k)) := by ring
              _ = 2 * 123 * ((k + 1) * (274).choose (k + 1)) := by rw [← hsucc]
              _ = 123 * (2 * (274).choose (k + 1)) * (k + 1) := by ring
          exact Nat.le_of_mul_le_mul_right hmul (by omega)
        calc 304 * ((274).choose k * 2 ^ k) = (304 * (274).choose k) * 2 ^ k := by ring
          _ ≤ (123 * (2 * (274).choose (k + 1))) * 2 ^ k := Nat.mul_le_mul_right _ h1
          _ = 123 * ((274).choose (k + 1) * (2 ^ k * 2)) := by ring
          _ = 123 * ((274).choose (k + 1) * 2 ^ (k + 1)) := by rw [pow_succ]
      omega
  have htop0 := hgeom 123 le_rfl
  generalize hC_def : (274).choose 123 = C at htop0
  generalize hF_def : Nat.factorial 123 = F
  generalize hS_def : (∑ w ∈ Finset.range (123 + 1), (274).choose w * 2 ^ w) = S at htop0 ⊢
  have hchoose : 304 * C ≤ 181 * 5 * 2 ^ 266 := by
    have hdesc : C * F = (274).descFactorial 123 := by
      rw [← hC_def, ← hF_def, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have hprod : (274).descFactorial 123 = ∏ i ∈ Finset.range 123, (274 - i) :=
      Nat.descFactorial_eq_prod_range 274 123
    have hfac : F = ∏ i ∈ Finset.range 123, (i + 1) := by
      rw [← hF_def, ← Nat.one_ascFactorial, Nat.ascFactorial_eq_prod_range]
      exact Finset.prod_congr rfl fun _ _ => Nat.add_comm _ _
    have hsplit : ∀ f : ℕ → ℕ,
        ∏ i ∈ Finset.range 123, f i =
          (∏ i ∈ Finset.range 16, f i) *
          (∏ i ∈ Finset.range 16, f (16 + i)) *
          (∏ i ∈ Finset.range 16, f (32 + i)) *
          (∏ i ∈ Finset.range 16, f (48 + i)) *
          (∏ i ∈ Finset.range 16, f (64 + i)) *
          (∏ i ∈ Finset.range 16, f (80 + i)) *
          (∏ i ∈ Finset.range 16, f (96 + i)) *
          (∏ i ∈ Finset.range 11, f (112 + i)) := by
      intro f
      have step : ∀ a b, ∏ i ∈ Finset.range (a + b), f i =
          (∏ i ∈ Finset.range a, f i) * (∏ i ∈ Finset.range b, f (a + i)) :=
        fun a b => Finset.prod_range_add f a b
      rw [show (123 : ℕ) = 112 + 11 by rfl, step 112 11,
        show (112 : ℕ) = 96 + 16 by rfl, step 96 16,
        show (96 : ℕ) = 80 + 16 by rfl, step 80 16,
        show (80 : ℕ) = 64 + 16 by rfl, step 64 16,
        show (64 : ℕ) = 48 + 16 by rfl, step 48 16,
        show (48 : ℕ) = 32 + 16 by rfl, step 32 16,
        show (32 : ℕ) = 16 + 16 by rfl, step 16 16]
    have hnum_le : 304 * (274).descFactorial 123 ≤ 181 * 5 * 2 ^ 266 * F := by
      rw [hprod, hfac, hsplit (fun i => 274 - i), hsplit (fun i => i + 1),
        show (2 : ℕ) ^ 266 = (2 ^ 133) ^ 2 by rw [← pow_mul]]
      norm_num [Finset.prod_range_succ, Finset.prod_range_zero]
    rw [← hdesc, ← mul_assoc] at hnum_le
    exact Nat.le_of_mul_le_mul_right hnum_le (by rw [← hF_def]; exact Nat.factorial_pos 123)
  have h1 : 181 * S ≤ 181 * (5 * 2 ^ 389) := by
    calc 181 * S
        ≤ 304 * (C * 2 ^ 123) := htop0
      _ = (304 * C) * 2 ^ 123 := by ring
      _ ≤ (181 * 5 * 2 ^ 266) * 2 ^ 123 := Nat.mul_le_mul_right _ hchoose
      _ = 181 * (5 * (2 ^ 266 * 2 ^ 123)) := by ring
      _ = 181 * (5 * 2 ^ 389) := by rw [← pow_add, show 266 + 123 = 389 by decide]
  exact Nat.le_of_mul_le_mul_left h1 (by decide)

/-! #### Exact `O(m)` Lexicographic Leaf Enumerator (`nextLeaf`) -/

/-- Base-3 digit of a ternary coordinate `z ∈ {-1, 0, 1}`: `0 ↦ 0, 1 ↦ 1, -1 ↦ 2`. -/
@[expose] def ternDigit (z : ℤ) : ℕ :=
  if z = 0 then 0 else if z = 1 then 1 else 2

/-- Big-endian base-3 lexicographic rank of a vector `u : Fin m → ℤ`. -/
@[expose] def lexRank {m : ℕ} (u : Fin m → ℤ) : ℕ :=
  ∑ i : Fin m, ternDigit (u i) * 3 ^ (m - 1 - i.1)

lemma ternDigit_lt_three (z : ℤ) : ternDigit z < 3 := by
  unfold ternDigit; split_ifs <;> omega

lemma ternDigit_inj {a b : ℤ} (ha : a.natAbs ≤ 1) (hb : b.natAbs ≤ 1)
    (heq : ternDigit a = ternDigit b) : a = b := by
  unfold ternDigit at heq
  have ha' : a = 0 ∨ a = 1 ∨ a = -1 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = -1 := by omega
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> simp_all

lemma lexRank_strictMono_of_first_diff {m : ℕ} {u v : Fin m → ℤ} {k : Fin m}
    (hpre : ∀ i : Fin m, i.1 < k.1 → u i = v i)
    (hdk : ternDigit (u k) < ternDigit (v k)) :
    lexRank u < lexRank v := by
  unfold lexRank
  -- Split sum at i < k, i = k, i > k
  have htail_lt : ∀ (f : Fin m → ℕ), (∀ i, f i < 3) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => k.1 < i.1), f i * 3 ^ (m - 1 - i.1) <
      3 ^ (m - 1 - k.1) := by
    intro f hf
    have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin m => k.1 < i.1), f i * 3 ^ (m - 1 - i.1) ≤
        ∑ j ∈ Finset.range (m - 1 - k.1), 2 * 3 ^ j := by
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => k.1 < i.1), f i * 3 ^ (m - 1 - i.1) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => k.1 < i.1), 2 * 3 ^ (m - 1 - i.1) :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by have := hf i; omega)
      refine h1.trans_eq ?_
      refine Finset.sum_bij (fun i _ => m - 1 - i.1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_range]; omega
      · intro a ha b hb hab
        rw [Finset.mem_filter] at ha hb; apply Fin.ext; omega
      · intro j hj; rw [Finset.mem_range] at hj
        refine ⟨⟨m - 1 - j, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
      · intro i _; rfl
    have hgeom : ∀ t : ℕ, ∑ j ∈ Finset.range t, 2 * 3 ^ j + 1 = 3 ^ t := by
      intro t; induction t with
      | zero => simp
      | succ t ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have := hgeom (m - 1 - k.1)
    omega
  have hsplit : ∀ g : Fin m → ℕ,
      ∑ i : Fin m, g i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k.1), g i) +
        g k +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => k.1 < i.1), g i) := by
    intro g
    have huniv : (Finset.univ : Finset (Fin m)) =
        (Finset.univ.filter (fun i : Fin m => i.1 < k.1)) ∪ {k} ∪
        (Finset.univ.filter (fun i : Fin m => k.1 < i.1)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]; exact lt_trichotomy i.1 k.1 |> fun h => by
          rcases h with h | h | h
          · left; left; exact h
          · left; right; exact Fin.ext h
          · right; exact h
    have hd1 : Disjoint (Finset.univ.filter (fun i : Fin m => i.1 < k.1)) {k} := by
      rw [Finset.disjoint_singleton_right]; simp
    have hd2 : Disjoint ((Finset.univ.filter (fun i : Fin m => i.1 < k.1)) ∪ {k})
        (Finset.univ.filter (fun i : Fin m => k.1 < i.1)) := by
      rw [Finset.disjoint_union_left]
      refine ⟨Finset.disjoint_left.2 fun i h1 h2 => ?_, Finset.disjoint_singleton_left.2 ?_⟩
      · simp only [Finset.mem_filter] at h1 h2; omega
      · simp
    conv_lhs => rw [huniv]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  rw [hsplit, hsplit]
  have hpre_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k.1),
        ternDigit (u i) * 3 ^ (m - 1 - i.1) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k.1),
        ternDigit (v i) * 3 ^ (m - 1 - i.1) :=
    Finset.sum_congr rfl fun i hi => by rw [hpre i (Finset.mem_filter.1 hi).2]
  have htu := htail_lt (fun i => ternDigit (u i)) (fun i => ternDigit_lt_three (u i))
  have hdiff : ternDigit (u k) * 3 ^ (m - 1 - k.1) + 3 ^ (m - 1 - k.1) ≤
      ternDigit (v k) * 3 ^ (m - 1 - k.1) := by
    have : (ternDigit (u k) + 1) * 3 ^ (m - 1 - k.1) ≤ ternDigit (v k) * 3 ^ (m - 1 - k.1) :=
      Nat.mul_le_mul_right _ hdk
    linarith
  omega

/-- Single step of the carry-scan lexicographic successor `nextLeafStep` scanning `m` coordinates
from right (`m - 1`) to left (`0`). State is `(u, wt, done)`. -/
@[expose] def nextLeafStep (m W : ℕ) (st : (Fin m → ℤ) × ℕ × Bool) (revIdx : Fin m) :
    (Fin m → ℤ) × ℕ × Bool :=
  let (u, wt, done) := st
  if done then (u, wt, true)
  else
    let i : Fin m := ⟨m - 1 - revIdx.1, by omega⟩
    let ui := u i
    if ui = 0 then
      if wt < W then (Function.update u i 1, wt + 1, true)
      else (u, wt, false)
    else if ui = 1 then
      (Function.update u i (-1), wt, true)
    else
      (Function.update u i 0, wt - 1, false)

/-- Exact `O(m)` lexicographic successor on `leafSet m W`: returns `(u', wt', ok)`. -/
@[expose] def nextLeaf (m W : ℕ) (u : Fin m → ℤ) (wt : ℕ) : (Fin m → ℤ) × ℕ × Bool :=
  Fin.foldl m (nextLeafStep m W) (u, wt, false)

/-- Iterated `nextLeaf` starting from `(0, 0)` for `t` steps. -/
@[expose] def leafAt (m W : ℕ) : ℕ → (Fin m → ℤ) × ℕ
  | 0 => (fun _ => 0, 0)
  | t + 1 =>
    let p := leafAt m W t
    let r := nextLeaf m W p.1 p.2
    (r.1, r.2.1)

/-- Loop invariant for `Fin.foldl t (nextLeafStep m W) (u, hammingWt u, false)`. -/
private lemma foldl_nextLeafStep_spec {m W : ℕ} {u : Fin m → ℤ} (hu : u ∈ leafSet m W) :
    ∀ (t : ℕ) (ht : t ≤ m),
      let r := Fin.foldl t (fun st (j : Fin t) => nextLeafStep m W st ⟨j.1, by omega⟩)
        (u, hammingWt u, false)
      r.1 ∈ leafSet m W ∧ r.2.1 = hammingWt r.1 ∧
      (r.2.2 = true →
        lexRank u < lexRank r.1 ∧
        ∀ v ∈ leafSet m W, lexRank u < lexRank v → lexRank r.1 ≤ lexRank v) ∧
      (r.2.2 = false →
        (∀ i : Fin m, m - t ≤ i.1 → r.1 i = 0) ∧
        (∀ i : Fin m, i.1 < m - t → r.1 i = u i) ∧
        (∀ v ∈ leafSet m W, (∀ i : Fin m, i.1 < m - t → v i = u i) → lexRank v ≤ lexRank u)) := by
  intro t ht
  induction t with
  | zero =>
    dsimp only; rw [Fin.foldl_zero, Nat.sub_zero]
    refine ⟨hu, rfl, by simp, fun _ => ⟨fun i hi => by omega, fun _ _ => rfl, fun v _ hpre => ?_⟩⟩
    have hv : v = u := funext fun i => hpre i i.2
    rw [hv]
  | succ t ih =>
    rw [Fin.foldl_succ_last]
    have hprev := ih (by omega)
    dsimp only [Fin.val_castSucc, Fin.val_last] at hprev ⊢
    generalize hst_def : Fin.foldl t (fun st (j : Fin t) => nextLeafStep m W st ⟨j.1, by omega⟩)
      (u, hammingWt u, false) = st at hprev ⊢
    obtain ⟨hmem, hwt, htrue, hfalse⟩ := hprev
    have ⟨habs_st, hwt_st⟩ := mem_leafSet_abs.1 hmem
    have ⟨habs_u, hwt_u⟩ := mem_leafSet_abs.1 hu
    by_cases hd : st.2.2 = true
    · simp only [nextLeafStep, hd, ↓reduceIte]
      exact ⟨hmem, hwt, fun _ => htrue hd, by simp⟩
    · have hdf : st.2.2 = false := by cases h : st.2.2 <;> simp_all
      obtain ⟨hzero, hpre, hmax⟩ := hfalse hdf
      let k0 : Fin m := ⟨m - 1 - t, by omega⟩
      have hk0_val : k0.1 = m - 1 - t := rfl
      generalize hk_eq : k0 = k
      have hk_val : k.1 = m - 1 - t := by rw [← hk_eq, hk0_val]
      have hk_lt : k.1 < m - t := by omega
      have hst_k : st.1 k = u k := hpre k hk_lt
      have hk_abs : (st.1 k).natAbs ≤ 1 := habs_st k
      have hstep_eq : nextLeafStep m W st ⟨t, by omega⟩ =
          if st.1 k = 0 then
            if st.2.1 < W then (Function.update st.1 k 1, st.2.1 + 1, true)
            else (st.1, st.2.1, false)
          else if st.1 k = 1 then
            (Function.update st.1 k (-1), st.2.1, true)
          else
            (Function.update st.1 k 0, st.2.1 - 1, false) := by
        rcases st with ⟨s1, s2, s3⟩
        dsimp only at hdf ⊢
        rw [← hk_eq]; simp [nextLeafStep, hdf, k0]
      rw [hstep_eq]
      -- Helper: hammingWt of Function.update
      have hwt_upd : ∀ (f : Fin m → ℤ) (i : Fin m) (a : ℤ),
          hammingWt (Function.update f i a) =
            hammingWt f - (if f i ≠ 0 then 1 else 0) + (if a ≠ 0 then 1 else 0) := by
        intro f i a
        unfold hammingWt
        have hpart : ∀ g : Fin m → ℤ,
            (Finset.univ.filter fun j : Fin m => g j ≠ 0).card =
              ((Finset.univ.erase i).filter fun j : Fin m => g j ≠ 0).card +
              (if g i ≠ 0 then 1 else 0) := by
          intro g
          have hu' : (Finset.univ : Finset (Fin m)) = insert i (Finset.univ.erase i) :=
            (Finset.insert_erase (Finset.mem_univ i)).symm
          conv_lhs => rw [hu']
          rw [Finset.filter_insert]
          split_ifs with hg
          · rw [Finset.card_insert_of_notMem (by simp)]
          · simp
        rw [hpart (Function.update f i a), hpart f, Function.update_self]
        have hcong : ((Finset.univ.erase i).filter fun j : Fin m => Function.update f i a j ≠ 0) =
            ((Finset.univ.erase i).filter fun j : Fin m => f j ≠ 0) := by
          refine Finset.filter_congr fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hcong]; omega
      split_ifs with h0 hlt h1 <;> dsimp only
      · -- Case 1: st.1 k = 0 and st.2.1 < W -> set k to 1, done = true
        have hwt_new : hammingWt (Function.update st.1 k 1) = st.2.1 + 1 := by
          rw [hwt_upd, h0, hwt]; simp
        have hmem_new : Function.update st.1 k 1 ∈ leafSet m W := by
          rw [mem_leafSet_abs]
          refine ⟨fun j => ?_, by omega⟩
          by_cases hjk : j = k
          · subst hjk; simp
          · rw [Function.update_of_ne hjk]; exact habs_st j
        refine ⟨hmem_new, hwt_new.symm, fun _ => ⟨?_, ?_⟩, by simp⟩
        · refine lexRank_strictMono_of_first_diff (k := k) (fun i hi => ?_) ?_
          · rw [Function.update_of_ne (fun h => by subst h; omega)]; exact (hpre i (by omega)).symm
          · rw [Function.update_self, ← hst_k, h0]; decide
        · intro v hv hlt_uv
          by_contra hgt; push Not at hgt
          have hpre_v : ∀ i : Fin m, i.1 < k.1 → v i = u i := by
            by_contra hne; push Not at hne
            have hex : ∃ i : Fin m, i.1 < k.1 ∧ v i ≠ u i := hne
            -- Pick smallest index i < k where v i ≠ u i
            let S := Finset.univ.filter fun i : Fin m => i.1 < k.1 ∧ v i ≠ u i
            have hSne : S.Nonempty := by
              obtain ⟨i, hi1, hi2⟩ := hex; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1, hi2⟩⟩
            let i0 := S.min' hSne
            have hi0 := Finset.mem_filter.1 (S.min'_mem hSne)
            have hmin : ∀ j : Fin m, j.1 < i0.1 → v j = u j := by
              intro j hj; by_contra hne'
              have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_trans hj hi0.2.1, hne'⟩
              have hle := Finset.min'_le S j hjS
              change i0.1 ≤ j.1 at hle; omega
            have habs_v := mem_leafSet_abs.1 hv
            have hdn : ternDigit (v i0) ≠ ternDigit (u i0) :=
              fun heq => hi0.2.2 (ternDigit_inj (habs_v.1 i0) (habs_u i0) heq)
            rcases lt_or_gt_of_ne hdn with hlt' | hgt'
            · have := lexRank_strictMono_of_first_diff (k := i0) hmin hlt'; omega
            · have hmin2 : ∀ j : Fin m, j.1 < i0.1 → Function.update st.1 k 1 j = v j := by
                intro j hj
                rw [Function.update_of_ne (fun h => by subst h; omega), hpre j (by omega)]
                exact (hmin j hj).symm
              have hlt2 : ternDigit (Function.update st.1 k 1 i0) < ternDigit (v i0) := by
                rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega), hpre i0 (by omega)]
                exact hgt'
              have := lexRank_strictMono_of_first_diff (k := i0) hmin2 hlt2; omega
          have hvk : v k = 0 := by
            have habs_v := mem_leafSet_abs.1 hv
            by_contra hne
            have hdk : ternDigit (v k) ≥ 1 := by
              unfold ternDigit; simp [hne]; split_ifs <;> omega
            by_cases hv1 : v k = 1
            · -- v agrees with update st.1 k 1 on ≤ k, and update st.1 k 1 is 0 on > k -> lexRank ≤ lexRank v!
              have hge : lexRank (Function.update st.1 k 1) ≤ lexRank v := by
                by_cases heq_all : ∀ i : Fin m, k.1 < i.1 → v i = 0
                · have hveq : v = Function.update st.1 k 1 := by
                    funext i
                    rcases lt_trichotomy i.1 k.1 with hlt' | heq' | hgt'
                    · rw [Function.update_of_ne (fun h => by subst h; omega), hpre i (by omega)]
                      exact hpre_v i hlt'
                    · have hik : i = k := Fin.ext heq'; subst hik; rw [Function.update_self, hv1]
                    · rw [Function.update_of_ne (fun h => by subst h; omega), hzero i (by omega)]
                      exact heq_all i hgt'
                  rw [hveq]
                · push Not at heq_all
                  let S := Finset.univ.filter fun i : Fin m => k.1 < i.1 ∧ v i ≠ 0
                  have hSne : S.Nonempty := by
                    obtain ⟨i, hi1, hi2⟩ := heq_all; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1, hi2⟩⟩
                  let i0 := S.min' hSne
                  have hi0 := Finset.mem_filter.1 (S.min'_mem hSne)
                  have hmin : ∀ j : Fin m, j.1 < i0.1 → Function.update st.1 k 1 j = v j := by
                    intro j hj
                    rcases lt_trichotomy j.1 k.1 with h1' | h2' | h3'
                    · rw [Function.update_of_ne (fun h => by subst h; omega), hpre j (by omega)]
                      exact (hpre_v j h1').symm
                    · have hjk : j = k := Fin.ext h2'; subst hjk; rw [Function.update_self, hv1]
                    · rw [Function.update_of_ne (fun h => by subst h; omega), hzero j (by omega)]
                      by_contra hne'
                      have hle := Finset.min'_le S j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3', fun hc => hne' hc.symm⟩)
                      change i0.1 ≤ j.1 at hle; omega
                  have hlt2 : ternDigit (Function.update st.1 k 1 i0) < ternDigit (v i0) := by
                    rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega), hzero i0 (by omega)]
                    have hne0 : v i0 ≠ 0 := hi0.2.2
                    unfold ternDigit; simp only [↓reduceIte, hne0]; split_ifs <;> omega
                  exact (lexRank_strictMono_of_first_diff (k := i0) hmin hlt2).le
              omega
            · have hlt2 : ternDigit (Function.update st.1 k 1 k) < ternDigit (v k) := by
                rw [Function.update_self]; unfold ternDigit; simp [hne, hv1]
              have hpre2 : ∀ i : Fin m, i.1 < k.1 → Function.update st.1 k 1 i = v i := fun i hi => by
                rw [Function.update_of_ne (fun h => by subst h; omega), hpre i (by omega)]
                exact (hpre_v i hi).symm
              have := lexRank_strictMono_of_first_diff (k := k) hpre2 hlt2; omega
          have hpre_all : ∀ i : Fin m, i.1 < m - t → v i = u i := fun i hi => by
            by_cases hik : i.1 < k.1
            · exact hpre_v i hik
            · have hkeq : i = k := Fin.ext (by omega)
              rw [hkeq, hvk, ← hst_k, h0]
          have := hmax v hv hpre_all; omega
      · -- Case 2: st.1 k = 0 and st.2.1 = W (not < W) -> keep 0, done = false
        have hwtW : hammingWt st.1 = W := by omega
        refine ⟨hmem, hwt, by simp, fun _ => ⟨?_, ?_, ?_⟩⟩
        · intro i hi
          by_cases hik : i = k
          · rw [hik, h0]
          · exact hzero i (by have := Fin.val_ne_of_ne hik; omega)
        · intro i hi; exact hpre i (by omega)
        · intro v hv hpre_v
          by_cases hvk : v k = 0
          · exact hmax v hv fun i hi => by
              by_cases hlt' : i.1 < m - (t + 1)
              · exact hpre_v i hlt'
              · have hik : i = k := Fin.ext (by omega)
                rw [hik, hvk, ← hst_k, h0]
          · -- Impossible! v agrees with st.1 on i < k (which ALREADY has weight W!) AND v k ≠ 0 -> wt(v) ≥ W + 1!
            exfalso
            have hsub_st : (Finset.univ.filter fun i : Fin m => st.1 i ≠ 0) ⊆
                Finset.univ.filter fun i : Fin m => i.1 < k.1 ∧ v i ≠ 0 := by
              intro i hi
              have hne := (Finset.mem_filter.1 hi).2
              have hilt : i.1 < k.1 := by
                by_contra hge
                by_cases hik : i = k
                · rw [hik, h0] at hne; exact hne rfl
                · have := hzero i (by have := Fin.val_ne_of_ne hik; omega)
                  exact hne this
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hilt, ?_⟩
              rw [hpre_v i (by omega), ← hpre i (by omega)]
              exact hne
            have hsub_v : insert k (Finset.univ.filter fun i : Fin m => i.1 < k.1 ∧ v i ≠ 0) ⊆
                Finset.univ.filter fun i : Fin m => v i ≠ 0 := by
              intro i hi
              rcases Finset.mem_insert.1 hi with rfl | hi'
              · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hvk⟩
              · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi').2.2⟩
            have hnotmem : k ∉ Finset.univ.filter fun i : Fin m => i.1 < k.1 ∧ v i ≠ 0 := by simp
            have hcv := mem_leafSet_abs.1 hv
            have hle1 : W ≤ (Finset.univ.filter fun i : Fin m => i.1 < k.1 ∧ v i ≠ 0).card := by
              rw [← hwtW]; exact Finset.card_le_card hsub_st
            have hle2 := Finset.card_le_card hsub_v
            rw [Finset.card_insert_of_notMem hnotmem] at hle2
            change _ ≤ hammingWt v at hle2
            omega
      · -- Case 3: st.1 k = 1 -> set k to -1, done = true
        have hwt_pos : 1 ≤ hammingWt st.1 := by
          unfold hammingWt
          exact Finset.one_le_card.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩
        have hwt_new : hammingWt (Function.update st.1 k (-1)) = st.2.1 := by
          rw [hwt_upd, h1]; simp; omega
        have hmem_new : Function.update st.1 k (-1) ∈ leafSet m W := by
          rw [mem_leafSet_abs]
          refine ⟨fun j => ?_, by omega⟩
          by_cases hjk : j = k
          · subst hjk; simp
          · rw [Function.update_of_ne hjk]; exact habs_st j
        refine ⟨hmem_new, hwt_new.symm, fun _ => ⟨?_, ?_⟩, by simp⟩
        · refine lexRank_strictMono_of_first_diff (k := k) (fun i hi => ?_) ?_
          · rw [Function.update_of_ne (fun h => by subst h; omega)]; exact (hpre i (by omega)).symm
          · rw [Function.update_self, ← hst_k, h1]; decide
        · intro v hv hlt_uv
          by_contra hgt; push Not at hgt
          have hpre_v : ∀ i : Fin m, i.1 < k.1 → v i = u i := by
            by_contra hne; push Not at hne
            let S := Finset.univ.filter fun i : Fin m => i.1 < k.1 ∧ v i ≠ u i
            have hSne : S.Nonempty := by
              obtain ⟨i, hi1, hi2⟩ := hne; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1, hi2⟩⟩
            let i0 := S.min' hSne
            have hi0 := Finset.mem_filter.1 (S.min'_mem hSne)
            have hmin : ∀ j : Fin m, j.1 < i0.1 → v j = u j := by
              intro j hj; by_contra hne'
              have hle := Finset.min'_le S j (Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_trans hj hi0.2.1, hne'⟩)
              change i0.1 ≤ j.1 at hle; omega
            have habs_v := mem_leafSet_abs.1 hv
            have hdn : ternDigit (v i0) ≠ ternDigit (u i0) :=
              fun heq => hi0.2.2 (ternDigit_inj (habs_v.1 i0) (habs_u i0) heq)
            rcases lt_or_gt_of_ne hdn with hlt' | hgt'
            · have := lexRank_strictMono_of_first_diff (k := i0) hmin hlt'; omega
            · have hmin2 : ∀ j : Fin m, j.1 < i0.1 → Function.update st.1 k (-1) j = v j := fun j hj => by
                rw [Function.update_of_ne (fun h => by subst h; omega), hpre j (by omega)]
                exact (hmin j hj).symm
              have hlt2 : ternDigit (Function.update st.1 k (-1) i0) < ternDigit (v i0) := by
                rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega), hpre i0 (by omega)]; exact hgt'
              have := lexRank_strictMono_of_first_diff (k := i0) hmin2 hlt2; omega
          have habs_v := mem_leafSet_abs.1 hv
          have hvk_cases : v k = 0 ∨ v k = 1 ∨ v k = -1 := by have := habs_v.1 k; omega
          rcases hvk_cases with hv0 | hv1 | hvm1
          · have hlt' : ternDigit (v k) < ternDigit (u k) := by rw [hv0, ← hst_k, h1]; decide
            have := lexRank_strictMono_of_first_diff (k := k) hpre_v hlt'; omega
          · have hpre_all : ∀ i : Fin m, i.1 < m - t → v i = u i := fun i hi => by
              by_cases hik : i.1 < k.1
              · exact hpre_v i hik
              · have hkeq : i = k := Fin.ext (by omega); rw [hkeq, hv1, ← hst_k, h1]
            have := hmax v hv hpre_all; omega
          · -- v k = -1, update st.1 k (-1) is 0 on > k -> lexRank (update) ≤ lexRank v
            have hge : lexRank (Function.update st.1 k (-1)) ≤ lexRank v := by
              by_cases heq_all : ∀ i : Fin m, k.1 < i.1 → v i = 0
              · have hveq : v = Function.update st.1 k (-1) := by
                  funext i
                  rcases lt_trichotomy i.1 k.1 with h1' | h2' | h3'
                  · rw [Function.update_of_ne (fun h => by subst h; omega), hpre i (by omega)]
                    exact hpre_v i h1'
                  · have hik : i = k := Fin.ext h2'; subst hik; rw [Function.update_self, hvm1]
                  · rw [Function.update_of_ne (fun h => by subst h; omega), hzero i (by omega)]
                    exact heq_all i h3'
                rw [hveq]
              · push Not at heq_all
                let S := Finset.univ.filter fun i : Fin m => k.1 < i.1 ∧ v i ≠ 0
                have hSne : S.Nonempty := by
                  obtain ⟨i, hi1, hi2⟩ := heq_all; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1, hi2⟩⟩
                let i0 := S.min' hSne
                have hi0 := Finset.mem_filter.1 (S.min'_mem hSne)
                have hmin : ∀ j : Fin m, j.1 < i0.1 → Function.update st.1 k (-1) j = v j := fun j hj => by
                  rcases lt_trichotomy j.1 k.1 with h1' | h2' | h3'
                  · rw [Function.update_of_ne (fun h => by subst h; omega), hpre j (by omega)]
                    exact (hpre_v j h1').symm
                  · have hjk : j = k := Fin.ext h2'; subst hjk; rw [Function.update_self, hvm1]
                  · rw [Function.update_of_ne (fun h => by subst h; omega), hzero j (by omega)]
                    by_contra hne'
                    have hle := Finset.min'_le S j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3', fun hc => hne' hc.symm⟩)
                    change i0.1 ≤ j.1 at hle; omega
                have hlt2 : ternDigit (Function.update st.1 k (-1) i0) < ternDigit (v i0) := by
                  rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega), hzero i0 (by omega)]
                  have hne0 : v i0 ≠ 0 := hi0.2.2
                  unfold ternDigit; simp only [↓reduceIte, hne0]; split_ifs <;> omega
                exact (lexRank_strictMono_of_first_diff (k := i0) hmin hlt2).le
            omega
      · -- Case 4: st.1 k = -1 -> clear k to 0, wt - 1, done = false
        have hkm1 : st.1 k = -1 := by omega
        have hwt_new : hammingWt (Function.update st.1 k 0) = st.2.1 - 1 := by
          rw [hwt_upd, hkm1, hwt]; simp
        have hmem_new : Function.update st.1 k 0 ∈ leafSet m W := by
          rw [mem_leafSet_abs]
          refine ⟨fun j => ?_, by omega⟩
          by_cases hjk : j = k
          · subst hjk; simp
          · rw [Function.update_of_ne hjk]; exact habs_st j
        refine ⟨hmem_new, hwt_new.symm, by simp, fun _ => ⟨?_, ?_, ?_⟩⟩
        · intro i hi
          by_cases hik : i = k
          · rw [hik, Function.update_self]
          · rw [Function.update_of_ne hik]
            exact hzero i (by have := Fin.val_ne_of_ne hik; omega)
        · intro i hi
          rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega)]
          exact hpre i (by omega)
        · intro v hv hpre_v
          have habs_v := mem_leafSet_abs.1 hv
          by_cases hvk : v k = -1
          · exact hmax v hv fun i hi => by
              by_cases hlt' : i.1 < m - (t + 1)
              · exact hpre_v i hlt'
              · have hik : i = k := Fin.ext (by omega); rw [hik, hvk, ← hst_k, hkm1]
          · have hlt' : ternDigit (v k) < ternDigit (u k) := by
              rw [← hst_k, hkm1]; unfold ternDigit
              have : v k = 0 ∨ v k = 1 := by have := habs_v.1 k; omega
              rcases this with h | h <;> simp [h]
            have hpre_k : ∀ i : Fin m, i.1 < k.1 → v i = u i := fun i hi =>
              hpre_v i (by omega)
            exact (lexRank_strictMono_of_first_diff (k := k) hpre_k hlt').le

/-- `leafAt m W` enumerates every element of `leafSet m W` bijectively in strictly increasing
`lexRank` order! -/
theorem leafAt_bij (m W : ℕ) :
    (∀ t < (leafSet m W).card, (leafAt m W t).1 ∈ leafSet m W ∧ (leafAt m W t).2 = hammingWt (leafAt m W t).1) ∧
    (∀ u ∈ leafSet m W, ∃ t < (leafSet m W).card, (leafAt m W t).1 = u) ∧
    (∀ t₁ < (leafSet m W).card, ∀ t₂ < (leafSet m W).card,
      (leafAt m W t₁).1 = (leafAt m W t₂).1 → t₁ = t₂) := by
  have hzero_mem : (fun _ : Fin m => (0 : ℤ)) ∈ leafSet m W := by
    rw [mem_leafSet_abs]; refine ⟨fun _ => by simp, ?_⟩; simp [hammingWt]
  have hzero_wt : hammingWt (fun _ : Fin m => (0 : ℤ)) = 0 := by simp [hammingWt]
  have hzero_rank : lexRank (fun _ : Fin m => (0 : ℤ)) = 0 := by
    simp [lexRank, ternDigit]
  -- Sort leafSet m W by lexRank; show leafAt t is the t-th element!
  have hinj_rank : Set.InjOn (lexRank (m := m)) (leafSet m W : Set (Fin m → ℤ)) := by
    intro a ha b hb hr
    by_contra hne
    have habs_a := (mem_leafSet_abs.1 ha).1
    have habs_b := (mem_leafSet_abs.1 hb).1
    let S := Finset.univ.filter fun i : Fin m => a i ≠ b i
    have hSne : S.Nonempty := by
      have : ∃ i, a i ≠ b i := by by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨i, hi⟩ := this; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    let i0 := S.min' hSne
    have hi0 := Finset.mem_filter.1 (S.min'_mem hSne)
    have hmin : ∀ j : Fin m, j.1 < i0.1 → a j = b j := fun j hj => by
      by_contra hne'
      have hle := Finset.min'_le S j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne'⟩)
      change i0.1 ≤ j.1 at hle; omega
    have hdn : ternDigit (a i0) ≠ ternDigit (b i0) :=
      fun heq => hi0.2 (ternDigit_inj (habs_a i0) (habs_b i0) heq)
    rcases lt_or_gt_of_ne hdn with hlt | hgt
    · have := lexRank_strictMono_of_first_diff (k := i0) hmin hlt; omega
    · have := lexRank_strictMono_of_first_diff (k := i0) (fun j hj => (hmin j hj).symm) hgt; omega
  -- Count elements strictly below leafAt t is exactly t!
  have hbelow : ∀ t < (leafSet m W).card,
      (leafAt m W t).1 ∈ leafSet m W ∧
      (leafAt m W t).2 = hammingWt (leafAt m W t).1 ∧
      ((leafSet m W).filter fun v => lexRank v < lexRank (leafAt m W t).1).card = t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨hzero_mem, hzero_wt.symm, ?_⟩
      simp [leafAt, hzero_rank]
    | succ t ih =>
      intro ht
      obtain ⟨hmem_t, hwt_t, hcard_t⟩ := ih (by omega)
      have hstep := foldl_nextLeafStep_spec hmem_t m le_rfl
      dsimp only at hstep
      have hfold_eq : Fin.foldl m (fun st (j : Fin m) => nextLeafStep m W st ⟨j.1, by omega⟩)
          ((leafAt m W t).1, hammingWt (leafAt m W t).1, false) =
          nextLeaf m W (leafAt m W t).1 (leafAt m W t).2 := by
        unfold nextLeaf; rw [hwt_t]
      rw [hfold_eq] at hstep
      obtain ⟨hmem_n, hwt_n, htrue, hfalse⟩ := hstep
      have hdone : (nextLeaf m W (leafAt m W t).1 (leafAt m W t).2).2.2 = true := by
        by_contra hnd
        have hndf : (nextLeaf m W (leafAt m W t).1 (leafAt m W t).2).2.2 = false := by
          cases h : (nextLeaf m W (leafAt m W t).1 (leafAt m W t).2).2.2 <;> simp_all
        have hmax := (hfalse hndf).2.2
        -- Every v ∈ leafSet m W has lexRank v ≤ lexRank (leafAt t), so |leafSet| ≤ t + 1, contradicting t + 1 < card!
        have hsub : leafSet m W ⊆ insert (leafAt m W t).1
            ((leafSet m W).filter fun v => lexRank v < lexRank (leafAt m W t).1) := by
          intro v hv
          have hle := hmax v hv (fun i hi => by omega)
          rcases lt_or_eq_of_le hle with hlt' | heq'
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hv, hlt'⟩)
          · exact Finset.mem_insert.2 (Or.inl (hinj_rank hv hmem_t heq'))
        have hcle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        omega
      obtain ⟨hlt_r, hmin_r⟩ := htrue hdone
      refine ⟨hmem_n, hwt_n, ?_⟩
      change ((leafSet m W).filter fun v => lexRank v < lexRank (nextLeaf m W (leafAt m W t).1 (leafAt m W t).2).1).card = t + 1
      have hfilt_eq : ((leafSet m W).filter fun v =>
            lexRank v < lexRank (nextLeaf m W (leafAt m W t).1 (leafAt m W t).2).1) =
          insert (leafAt m W t).1 ((leafSet m W).filter fun v => lexRank v < lexRank (leafAt m W t).1) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hv, hltv⟩
          rcases lt_trichotomy (lexRank v) (lexRank (leafAt m W t).1) with h1 | h2 | h3
          · right; exact ⟨hv, h1⟩
          · left; exact hinj_rank hv hmem_t h2
          · have := hmin_r v hv h3; omega
        · rintro (rfl | ⟨hv, hltv⟩)
          · exact ⟨hmem_t, hlt_r⟩
          · exact ⟨hv, lt_trans hltv hlt_r⟩
      rw [hfilt_eq, Finset.card_insert_of_notMem (by simp), hcard_t]
  have h1 : ∀ t < (leafSet m W).card,
      (leafAt m W t).1 ∈ leafSet m W ∧ (leafAt m W t).2 = hammingWt (leafAt m W t).1 :=
    fun t ht => ⟨(hbelow t ht).1, (hbelow t ht).2.1⟩
  have h3 : ∀ t₁ < (leafSet m W).card, ∀ t₂ < (leafSet m W).card,
      (leafAt m W t₁).1 = (leafAt m W t₂).1 → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hc1 := (hbelow t₁ ht₁).2.2
    have hc2 := (hbelow t₂ ht₂).2.2
    rw [heq] at hc1; omega
  have h2 : ∀ u ∈ leafSet m W, ∃ t < (leafSet m W).card, (leafAt m W t).1 = u := by
    have himg : ((Finset.range (leafSet m W).card).image fun t => (leafAt m W t).1) = leafSet m W := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
        exact (h1 t (Finset.mem_range.1 ht)).1
      · rw [Finset.card_image_of_injOn]
        · simp
        · intro t₁ ht₁ t₂ ht₂ heq
          exact h3 t₁ (Finset.mem_range.1 ht₁) t₂ (Finset.mem_range.1 ht₂) heq
    intro u hu
    rw [← himg] at hu
    obtain ⟨t, ht, htu⟩ := Finset.mem_image.1 hu
    exact ⟨t, Finset.mem_range.1 ht, htu⟩
  exact ⟨h1, h2, h3⟩

/-! ### Part 2: Disjoint 3-Level Coordinate Embedding & Linear Maps -/

/-- Embed `u : Fin 274 → ℤ` as row-0 secret `(s_0, 0) : Fin 2 → Negacyclic ℤ 256`. -/
@[expose] noncomputable def sHalfL (u : Fin 274 → ℤ) : Fin 2 → Negacyclic ℤ (2 ^ 8) := fun i =>
  if i = 0 then Negacyclic.ofCoefficients fun j => u ⟨j.1, by omega⟩ else 0

/-- Embed `u : Fin 274 → ℤ` as row-1 secret `(0, s_1) : Fin 2 → Negacyclic ℤ 256`. -/
@[expose] noncomputable def sHalfR (u : Fin 274 → ℤ) : Fin 2 → Negacyclic ℤ (2 ^ 8) := fun i =>
  if i = 1 then Negacyclic.ofCoefficients fun j => u ⟨j.1, by omega⟩ else 0

/-- Embed `u : Fin 274 → ℤ` as row-0 error `(e_0|_{[0..17]}, 0) : Fin 2 → Fin 18 → ℤ`. -/
@[expose] def eHalfL18 (u : Fin 274 → ℤ) : Fin 2 → Fin 18 → ℤ := fun i j =>
  if i = 0 then u ⟨256 + j.1, by omega⟩ else 0

/-- Embed `u : Fin 274 → ℤ` as row-1 error `(0, e_1|_{[0..17]}) : Fin 2 → Fin 18 → ℤ`. -/
@[expose] def eHalfR18 (u : Fin 274 → ℤ) : Fin 2 → Fin 18 → ℤ := fun i j =>
  if i = 1 then u ⟨256 + j.1, by omega⟩ else 0

/-- Combine two 274-coord halves `(u0, u1)` into a full secret `Fin 2 → Negacyclic ℤ 256`. -/
@[expose] noncomputable def sOfPair (u0 u1 : Fin 274 → ℤ) : Fin 2 → Negacyclic ℤ (2 ^ 8) :=
  sHalfL u0 + sHalfR u1

/-- Combine `(u0, u1)` and `em : Fin 32 → ℤ` into `e|_{[0..33]} : Fin 2 → Fin 34 → ℤ`. -/
@[expose] def e34OfTriple (u0 u1 : Fin 274 → ℤ) (em : Fin 32 → ℤ) : Fin 2 → Fin 34 → ℤ :=
  fun i j =>
    if hj : j.1 < 18 then
      if i = 0 then u0 ⟨256 + j.1, by omega⟩ else u1 ⟨256 + j.1, by omega⟩
    else
      if i = 0 then em ⟨j.1 - 18, by omega⟩ else em ⟨16 + (j.1 - 18), by omega⟩

/-- Level-1 hash of a left leaf `u0 ∈ leaf274` (`Fin 2 → Fin 18 → ZMod 3329`, 36 coords). -/
@[expose] noncomputable def h1L (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (u0 : Fin 274 → ℤ) : Fin 2 → Fin 18 → ZMod 3329 :=
  projH1 A (sHalfL u0) (eHalfL18 u0)

/-- Level-1 hash of a right leaf `u1 ∈ leaf274` (`Fin 2 → Fin 18 → ZMod 3329`, 36 coords). -/
@[expose] noncomputable def h1R (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (u1 : Fin 274 → ℤ) : Fin 2 → Fin 18 → ZMod 3329 :=
  projH1 A (sHalfR u1) (eHalfR18 u1)

/-- Level-2 hash (coords `[18..33]`, 32 coords in `ZMod 3329`) of `(u0, u1, em)`. -/
@[expose] noncomputable def h2Val (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (u0 u1 : Fin 274 → ℤ) (em : Fin 32 → ℤ) : Fin 2 → Fin 16 → ZMod 3329 :=
  fun i j =>
    ((A *ᵥ reduceVector 3329 (sOfPair u0 u1)) i).coefficients ⟨18 + j.1, by omega⟩ +
      ((if i = 0 then em ⟨j.1, by omega⟩ else em ⟨16 + j.1, by omega⟩ : ℤ) : ZMod 3329)

/-- Combined 68-coord hash `H_val A (u0, u1, em) : Fin 2 → Fin 34 → ZMod 3329`. -/
@[expose] noncomputable def hFull (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (u0 u1 : Fin 274 → ℤ) (em : Fin 32 → ℤ) : Fin 2 → Fin 34 → ZMod 3329 :=
  projH A (sOfPair u0 u1) (e34OfTriple u0 u1 em)

/-- Split `r : Fin 2 → Fin 34 → ZMod 3329` into its first 18 and next 16 coords per row. -/
@[expose] def splitR1 (r : Fin 2 → Fin 34 → ZMod 3329) : Fin 2 → Fin 18 → ZMod 3329 :=
  fun i j => r i ⟨j.1, by omega⟩

@[expose] def splitR2 (r : Fin 2 → Fin 34 → ZMod 3329) : Fin 2 → Fin 16 → ZMod 3329 :=
  fun i j => r i ⟨18 + j.1, by omega⟩

lemma sHalfL_add (u v : Fin 274 → ℤ) : sHalfL (u + v) = sHalfL u + sHalfL v := by
  funext i; unfold sHalfL; dsimp only [Pi.add_apply]; split_ifs
  · apply Negacyclic.ext; intro j; simp [map_add, Negacyclic.coefficients_ofCoefficients]
  · simp

lemma sHalfR_add (u v : Fin 274 → ℤ) : sHalfR (u + v) = sHalfR u + sHalfR v := by
  funext i; unfold sHalfR; dsimp only [Pi.add_apply]; split_ifs
  · apply Negacyclic.ext; intro j; simp [map_add, Negacyclic.coefficients_ofCoefficients]
  · simp

lemma sHalfL_sub (u v : Fin 274 → ℤ) : sHalfL (u - v) = sHalfL u - sHalfL v := by
  funext i; unfold sHalfL; dsimp only [Pi.sub_apply]; split_ifs
  · apply Negacyclic.ext; intro j; simp [map_sub, Negacyclic.coefficients_ofCoefficients]
  · simp

lemma sHalfR_sub (u v : Fin 274 → ℤ) : sHalfR (u - v) = sHalfR u - sHalfR v := by
  funext i; unfold sHalfR; dsimp only [Pi.sub_apply]; split_ifs
  · apply Negacyclic.ext; intro j; simp [map_sub, Negacyclic.coefficients_ofCoefficients]
  · simp

lemma sOfPair_add (u0 u1 v0 v1 : Fin 274 → ℤ) :
    sOfPair (u0 + v0) (u1 + v1) = sOfPair u0 u1 + sOfPair v0 v1 := by
  unfold sOfPair; rw [sHalfL_add, sHalfR_add]; abel

lemma sOfPair_sub (u0 u1 v0 v1 : Fin 274 → ℤ) :
    sOfPair (u0 - v0) (u1 - v1) = sOfPair u0 u1 - sOfPair v0 v1 := by
  unfold sOfPair; rw [sHalfL_sub, sHalfR_sub]; abel

lemma e34OfTriple_add (u0 u1 v0 v1 : Fin 274 → ℤ) (em1 em2 : Fin 32 → ℤ) :
    e34OfTriple (u0 + v0) (u1 + v1) (em1 + em2) =
      e34OfTriple u0 u1 em1 + e34OfTriple v0 v1 em2 := by
  funext i j; unfold e34OfTriple; dsimp only [Pi.add_apply]; split_ifs <;> rfl

lemma e34OfTriple_sub (u0 u1 v0 v1 : Fin 274 → ℤ) (em1 em2 : Fin 32 → ℤ) :
    e34OfTriple (u0 - v0) (u1 - v1) (em1 - em2) =
      e34OfTriple u0 u1 em1 - e34OfTriple v0 v1 em2 := by
  funext i j; unfold e34OfTriple; dsimp only [Pi.sub_apply]; split_ifs <;> rfl

lemma reduceVector_add (s1 s2 : Fin 2 → Negacyclic ℤ (2 ^ 8)) :
    reduceVector 3329 (s1 + s2) = reduceVector 3329 s1 + reduceVector 3329 s2 := by
  funext i; simp [reduceVector, map_add]

lemma reduceVector_sub (s1 s2 : Fin 2 → Negacyclic ℤ (2 ^ 8)) :
    reduceVector 3329 (s1 - s2) = reduceVector 3329 s1 - reduceVector 3329 s2 := by
  funext i; simp [reduceVector, map_sub]

lemma projH1_add (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s1 s2 : Fin 2 → Negacyclic ℤ (2 ^ 8)) (e1 e2 : Fin 2 → Fin 18 → ℤ) :
    projH1 A (s1 + s2) (e1 + e2) = projH1 A s1 e1 + projH1 A s2 e2 := by
  funext i j
  simp only [projH1, matBlock, blockProj, Pi.add_apply, reduceVector_add, Matrix.mulVec_add,
    map_add, Int.cast_add]
  ring

lemma projH1_sub (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s1 s2 : Fin 2 → Negacyclic ℤ (2 ^ 8)) (e1 e2 : Fin 2 → Fin 18 → ℤ) :
    projH1 A (s1 - s2) (e1 - e2) = projH1 A s1 e1 - projH1 A s2 e2 := by
  funext i j
  simp only [projH1, matBlock, blockProj, Pi.sub_apply, reduceVector_sub, Matrix.mulVec_sub,
    map_sub, Int.cast_sub]
  ring

lemma projH_add (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s1 s2 : Fin 2 → Negacyclic ℤ (2 ^ 8)) (e1 e2 : Fin 2 → Fin 34 → ℤ) :
    projH A (s1 + s2) (e1 + e2) = projH A s1 e1 + projH A s2 e2 := by
  funext i j
  simp only [projH, matBlock, blockProj, Pi.add_apply, reduceVector_add, Matrix.mulVec_add,
    map_add, Int.cast_add]
  ring

lemma projH_sub (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s1 s2 : Fin 2 → Negacyclic ℤ (2 ^ 8)) (e1 e2 : Fin 2 → Fin 34 → ℤ) :
    projH A (s1 - s2) (e1 - e2) = projH A s1 e1 - projH A s2 e2 := by
  funext i j
  simp only [projH, matBlock, blockProj, Pi.sub_apply, reduceVector_sub, Matrix.mulVec_sub,
    map_sub, Int.cast_sub]
  ring

lemma projRoot_add (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s1 s2 : Fin 2 → Negacyclic ℤ (2 ^ 8)) :
    projRoot A (s1 + s2) = projRoot A s1 + projRoot A s2 := by
  funext i j
  simp only [projRoot, matBlock, blockProj, Pi.add_apply, reduceVector_add, Matrix.mulVec_add,
    map_add]

lemma projRoot_sub (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s1 s2 : Fin 2 → Negacyclic ℤ (2 ^ 8)) :
    projRoot A (s1 - s2) = projRoot A s1 - projRoot A s2 := by
  funext i j
  simp only [projRoot, matBlock, blockProj, Pi.sub_apply, reduceVector_sub, Matrix.mulVec_sub,
    map_sub]

lemma h1L_add_h1R (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (u0 u1 : Fin 274 → ℤ) :
    h1L A u0 + h1R A u1 = projH1 A (sOfPair u0 u1) (eHalfL18 u0 + eHalfR18 u1) := by
  unfold h1L h1R sOfPair; exact (projH1_add A _ _ _ _).symm

lemma hFull_eq_iff (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (u0 u1 : Fin 274 → ℤ) (em : Fin 32 → ℤ) (r : Fin 2 → Fin 34 → ZMod 3329) :
    hFull A u0 u1 em = r ↔
      (h1L A u0 + h1R A u1 = splitR1 r ∧ h2Val A u0 u1 em = splitR2 r) := by
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · funext i j
      have h := congrFun (congrFun heq i) ⟨j.1, by omega⟩
      rw [h1L_add_h1R]
      fin_cases i <;>
        simpa [hFull, projH, projH1, matBlock, blockProj, splitR1, e34OfTriple, eHalfL18, eHalfR18,
          j.2] using h
    · funext i j
      have h := congrFun (congrFun heq i) ⟨18 + j.1, by omega⟩
      simpa [hFull, projH, matBlock, blockProj, h2Val, splitR2, e34OfTriple,
        show ¬(18 + j.1 < 18) by omega] using h
  · rintro ⟨h1, h2⟩
    funext i j
    by_cases hj : j.1 < 18
    · have hh := congrFun (congrFun h1 i) ⟨j.1, hj⟩
      rw [h1L_add_h1R] at hh
      fin_cases i <;>
        simpa [hFull, projH, projH1, matBlock, blockProj, splitR1, e34OfTriple, eHalfL18, eHalfR18,
          hj] using hh
    · have hh := congrFun (congrFun h2 i) ⟨j.1 - 18, by omega⟩
      have hidx : (⟨18 + (j.1 - 18), by omega⟩ : Fin 34) = j := Fin.ext (by dsimp; omega)
      have hidx256 : (⟨18 + (j.1 - 18), by omega⟩ : Fin (2 ^ 8)) = ⟨j.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [hFull, projH, matBlock, blockProj, h2Val, splitR2, e34OfTriple, hj, hidx, hidx256] using hh

lemma hFull_add (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (u0 u1 v0 v1 : Fin 274 → ℤ) (em1 em2 : Fin 32 → ℤ) :
    hFull A (u0 + v0) (u1 + v1) (em1 + em2) = hFull A u0 u1 em1 + hFull A v0 v1 em2 := by
  unfold hFull; rw [sOfPair_add, e34OfTriple_add, projH_add]

lemma hFull_sub (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (u0 u1 v0 v1 : Fin 274 → ℤ) (em1 em2 : Fin 32 → ℤ) :
    hFull A (u0 - v0) (u1 - v1) (em1 - em2) = hFull A u0 u1 em1 - hFull A v0 v1 em2 := by
  unfold hFull; rw [sOfPair_sub, e34OfTriple_sub, projH_sub]

lemma h2Val_add (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (u0 u1 v0 v1 : Fin 274 → ℤ) (em1 em2 : Fin 32 → ℤ) :
    h2Val A (u0 + v0) (u1 + v1) (em1 + em2) = h2Val A u0 u1 em1 + h2Val A v0 v1 em2 := by
  funext i j
  simp only [h2Val, sOfPair_add, reduceVector_add, Matrix.mulVec_add, Pi.add_apply, map_add]
  split_ifs <;> simp <;> ring

lemma sOfPair_vecHalf (s e : Fin 2 → Negacyclic ℤ (2 ^ 8)) :
    sOfPair (vecHalf 0 s e) (vecHalf 1 s e) = s := by
  funext i; fin_cases i
  · apply Negacyclic.ext; intro j
    simp [sOfPair, sHalfL, sHalfR, vecHalf, halfIdx, MLWE.coef, Negacyclic.coefficients_ofCoefficients, j.2]
  · apply Negacyclic.ext; intro j
    simp [sOfPair, sHalfL, sHalfR, vecHalf, halfIdx, MLWE.coef, Negacyclic.coefficients_ofCoefficients, j.2]

lemma e34OfTriple_vecHalf (s e : Fin 2 → Negacyclic ℤ (2 ^ 8)) :
    e34OfTriple (vecHalf 0 s e) (vecHalf 1 s e) (vecEMid s e) =
      fun i j => (e i).coefficients ⟨j.1, by omega⟩ := by
  funext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · by_cases h1 : j.1 < 18
    · simp only [e34OfTriple, h1, ↓reduceDIte, ↓reduceIte, vecHalf, halfIdx,
        Function.Embedding.coeFn_mk, show ¬(256 + j.1 < 256) by omega, MLWE.coef, Sum.elim_inr]
      exact congrArg (Negacyclic.coefficients (e 0)) (Fin.ext (by dsimp; omega))
    · simp only [e34OfTriple, h1, ↓reduceDIte, ↓reduceIte, vecEMid, eMidIdx,
        Function.Embedding.coeFn_mk, show j.1 - 18 < 16 by omega, MLWE.coef, Sum.elim_inr]
      exact congrArg (Negacyclic.coefficients (e 0)) (Fin.ext (by dsimp; omega))
  · have hi1 : i'.succ = 1 := Fin.ext (by have := i'.2; dsimp; omega)
    rw [hi1]
    by_cases h1 : j.1 < 18
    · simp only [e34OfTriple, h1, ↓reduceDIte, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        vecHalf, halfIdx, Function.Embedding.coeFn_mk, show ¬(256 + j.1 < 256) by omega,
        MLWE.coef, Sum.elim_inr]
      exact congrArg (Negacyclic.coefficients (e 1)) (Fin.ext (by dsimp; omega))
    · simp only [e34OfTriple, h1, ↓reduceDIte, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        vecEMid, eMidIdx, Function.Embedding.coeFn_mk, show ¬(16 + (j.1 - 18) < 16) by omega,
        MLWE.coef, Sum.elim_inr]
      exact congrArg (Negacyclic.coefficients (e 1)) (Fin.ext (by dsimp; omega))

/-! #### Zero Trivial `Δs = 0` Collisions at Every Level -/

/-- At Level 0 (`tbl1`), `u ≠ u' ∈ leaf274` with `h1L A u = h1L A u'` implies `secretIdealRank (sHalfL (u - u')) ≥ 1`! -/
lemma secretIdealRank_pos_of_h1L_eq {A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)}
    {u u' : Fin 274 → ℤ} (hu : ∀ i, (u i).natAbs ≤ 1) (hu' : ∀ i, (u' i).natAbs ≤ 1)
    (hne : u ≠ u') (heq : h1L A u = h1L A u') :
    1 ≤ secretIdealRank (sHalfL (u - u')) := by
  by_contra h0
  have hr0 : secretIdealRank (sHalfL (u - u')) = 0 := by omega
  have hred0 := secretIdealRank_eq_zero_iff.1 hr0
  apply hne; funext i
  by_cases hi : i.1 < 256
  · have hc0 := congrArg (fun f : Fin 2 → NegacyclicMod (2 ^ 8) 3329 => (f 0).coefficients ⟨i.1, hi⟩) hred0
    simp only [reduceVector, sHalfL, ↓reduceIte, Pi.zero_apply, map_zero,
      Negacyclic.coefficients_reduce, Negacyclic.coefficients_ofCoefficients, Pi.sub_apply] at hc0
    have hdiff : ((u i - u' i : ℤ) : ZMod 3329) = 0 := by simpa [Fin.eta] using hc0
    have hdvd : (3329 : ℤ) ∣ (u i - u' i) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hdiff
    have ha := hu i; have hb := hu' i; omega
  · have hsub : h1L A (u - u') = 0 := by
      unfold h1L; rw [sHalfL_sub, show eHalfL18 (u - u') = eHalfL18 u - eHalfL18 u' by
        funext r j; unfold eHalfL18; dsimp only [Pi.sub_apply]; split_ifs <;> simp]
      rw [projH1_sub, sub_eq_zero]; exact heq
    have hc := congrFun (congrFun hsub 0) ⟨i.1 - 256, by omega⟩
    simp only [h1L, projH1, matBlock, blockProj, hred0, Matrix.mulVec_zero, Pi.zero_apply,
      map_zero, zero_add, eHalfL18, ↓reduceIte, Pi.sub_apply] at hc
    have hidx : (⟨256 + (i.1 - 256), by omega⟩ : Fin 274) = i := Fin.ext (by dsimp; omega)
    rw [hidx] at hc
    have hdvd : (3329 : ℤ) ∣ (u i - u' i) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc
    have ha := hu i; have hb := hu' i; omega

/-- At Level 1 (`L1` / `midReps`), distinct `(u0, u1) ≠ (u0', u1') ∈ [-2, 2]^274 × [-2, 2]^274`
with `h1L A u0 + h1R A u1 = h1L A u0' + h1R A u1'` imply `secretIdealRank (sOfPair (u0 - u0') (u1 - u1')) ≥ 1`! -/
lemma secretIdealRank_pos_of_h1_pair_eq {A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)}
    {u0 u1 u0' u1' : Fin 274 → ℤ}
    (hb : ∀ i, (u0 i - u0' i).natAbs ≤ 4 ∧ (u1 i - u1' i).natAbs ≤ 4)
    (hne : (u0, u1) ≠ (u0', u1'))
    (heq : h1L A u0 + h1R A u1 = h1L A u0' + h1R A u1') :
    1 ≤ secretIdealRank (sOfPair (u0 - u0') (u1 - u1')) := by
  by_contra h0
  have hr0 : secretIdealRank (sOfPair (u0 - u0') (u1 - u1')) = 0 := by omega
  have hred0 := secretIdealRank_eq_zero_iff.1 hr0
  have hsub : projH1 A (sOfPair (u0 - u0') (u1 - u1')) (eHalfL18 (u0 - u0') + eHalfR18 (u1 - u1')) = 0 := by
    rw [← h1L_add_h1R, show h1L A (u0 - u0') + h1R A (u1 - u1') =
        (h1L A u0 + h1R A u1) - (h1L A u0' + h1R A u1') by
      rw [h1L_add_h1R, h1L_add_h1R, h1L_add_h1R, sOfPair_sub,
        show eHalfL18 (u0 - u0') + eHalfR18 (u1 - u1') =
          (eHalfL18 u0 + eHalfR18 u1) - (eHalfL18 u0' + eHalfR18 u1') by
          funext r j; unfold eHalfL18 eHalfR18; fin_cases r <;> simp,
        projH1_sub]]
    exact sub_eq_zero.2 heq
  apply hne; apply Prod.ext <;> funext i
  · by_cases hi : i.1 < 256
    · have hc0 := congrArg (fun f : Fin 2 → NegacyclicMod (2 ^ 8) 3329 => (f 0).coefficients ⟨i.1, hi⟩) hred0
      simp only [reduceVector, sOfPair, sHalfL, sHalfR, ↓reduceIte, Pi.add_apply, add_zero,
        Pi.zero_apply, map_zero, Negacyclic.coefficients_reduce,
        Negacyclic.coefficients_ofCoefficients, Pi.sub_apply] at hc0
      have hdiff : ((u0 i - u0' i : ℤ) : ZMod 3329) = 0 := by simpa [Fin.eta] using hc0
      have hdvd : (3329 : ℤ) ∣ (u0 i - u0' i) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hdiff
      have := (hb i).1; dsimp only; omega
    · have hc := congrFun (congrFun hsub 0) ⟨i.1 - 256, by omega⟩
      simp only [projH1, matBlock, blockProj, hred0, Matrix.mulVec_zero, Pi.zero_apply,
        map_zero, zero_add, Pi.add_apply, eHalfL18, eHalfR18, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, add_zero, Pi.sub_apply] at hc
      have hidx : (⟨256 + (i.1 - 256), by omega⟩ : Fin 274) = i := Fin.ext (by dsimp; omega)
      rw [hidx] at hc
      have hdvd : (3329 : ℤ) ∣ (u0 i - u0' i) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc
      have := (hb i).1; dsimp only; omega
  · by_cases hi : i.1 < 256
    · have hc1 := congrArg (fun f : Fin 2 → NegacyclicMod (2 ^ 8) 3329 => (f 1).coefficients ⟨i.1, hi⟩) hred0
      simp only [reduceVector, sOfPair, sHalfL, sHalfR, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        Pi.add_apply, zero_add, Pi.zero_apply, map_zero, Negacyclic.coefficients_reduce,
        Negacyclic.coefficients_ofCoefficients, Pi.sub_apply] at hc1
      have hdiff : ((u1 i - u1' i : ℤ) : ZMod 3329) = 0 := by simpa [Fin.eta] using hc1
      have hdvd : (3329 : ℤ) ∣ (u1 i - u1' i) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hdiff
      have := (hb i).2; dsimp only; omega
    · have hc := congrFun (congrFun hsub 1) ⟨i.1 - 256, by omega⟩
      simp only [projH1, matBlock, blockProj, hred0, Matrix.mulVec_zero, Pi.zero_apply,
        map_zero, zero_add, Pi.add_apply, eHalfL18, eHalfR18,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, zero_add, Pi.sub_apply] at hc
      have hidx : (⟨256 + (i.1 - 256), by omega⟩ : Fin 274) = i := Fin.ext (by dsimp; omega)
      rw [hidx] at hc
      have hdvd : (3329 : ℤ) ∣ (u1 i - u1' i) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc
      have := (hb i).2; dsimp only; omega

/-- At Level 2 (`tbl2` / `rootReps`), distinct `(u0, u1, em) ≠ (u0', u1', em')` with difference in `[-4, 4]`
and `hFull A u0 u1 em = hFull A u0' u1' em'` imply `secretIdealRank (sOfPair (u0 - u0') (u1 - u1')) ≥ 1`! -/
lemma secretIdealRank_pos_of_hFull_eq {A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)}
    {u0 u1 u0' u1' : Fin 274 → ℤ} {em em' : Fin 32 → ℤ}
    (hb : (∀ i, (u0 i - u0' i).natAbs ≤ 4 ∧ (u1 i - u1' i).natAbs ≤ 4) ∧
          (∀ j, (em j - em' j).natAbs ≤ 4))
    (hne : (u0, u1, em) ≠ (u0', u1', em'))
    (heq : hFull A u0 u1 em = hFull A u0' u1' em') :
    1 ≤ secretIdealRank (sOfPair (u0 - u0') (u1 - u1')) := by
  by_contra h0
  have hr0 : secretIdealRank (sOfPair (u0 - u0') (u1 - u1')) = 0 := by omega
  have hred0 := secretIdealRank_eq_zero_iff.1 hr0
  have hsub : hFull A (u0 - u0') (u1 - u1') (em - em') = 0 := by
    rw [hFull_sub, sub_eq_zero]; exact heq
  have hpair_eq : (u0, u1) = (u0', u1') := by
    by_contra hne_p
    have h1 := (hFull_eq_iff A u0 u1 em (hFull A u0' u1' em')).1 heq
    have h1' := (hFull_eq_iff A u0' u1' em' (hFull A u0' u1' em')).1 rfl
    have hpos := secretIdealRank_pos_of_h1_pair_eq hb.1 hne_p (h1.1.trans h1'.1.symm)
    omega
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair_eq
  apply hne
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext j
  by_cases hj : j.1 < 16
  · have hc := congrFun (congrFun hsub 0) ⟨18 + j.1, by omega⟩
    simp only [hFull, projH, matBlock, blockProj, hred0, Matrix.mulVec_zero, Pi.zero_apply,
      map_zero, zero_add, e34OfTriple, show ¬(18 + j.1 < 18) by omega,
      ↓reduceDIte, ↓reduceIte, Pi.sub_apply] at hc
    have hidx : (⟨18 + j.1 - 18, by omega⟩ : Fin 32) = j := Fin.ext (by dsimp; omega)
    rw [hidx] at hc
    have hdvd : (3329 : ℤ) ∣ (em j - em' j) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc
    have := hb.2 j; dsimp only; omega
  · have hc := congrFun (congrFun hsub 1) ⟨18 + (j.1 - 16), by omega⟩
    simp only [hFull, projH, matBlock, blockProj, hred0, Matrix.mulVec_zero, Pi.zero_apply,
      map_zero, zero_add, e34OfTriple,
      show ¬(18 + (j.1 - 16) < 18) by omega, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceDIte, ↓reduceIte, Pi.sub_apply] at hc
    have hidx : (⟨16 + (18 + (j.1 - 16) - 18), by omega⟩ : Fin 32) = j := Fin.ext (by dsimp; omega)
    rw [hidx] at hc
    have hdvd : (3329 : ℤ) ∣ (em j - em' j) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc
    have := hb.2 j; dsimp only; omega

/-! ### Part 3: Concrete Algorithm Parameters & Elementary Probability Helpers -/

/-- Concrete verified 3-level MitM parameters (total machine steps `< 2^495 << 2^500`,
bad-key fraction `< 0.061 < 1/16`, good-key recovery probability `> 0.75 > 2/3`). -/
@[expose] def paramT1 : ℕ := 256
@[expose] def paramT2 : ℕ := 65536
@[expose] def paramCap1 : ℕ := 2 ^ 373
@[expose] def paramCap2 : ℕ := 2 ^ 447
@[expose] def paramK2 : ℕ := 2 ^ 48
@[expose] def paramK3 : ℕ := 8
@[expose] def paramM1 : ℕ := 3329 ^ 36
@[expose] def paramM2 : ℕ := 3329 ^ 32
@[expose] def paramM3 : ℕ := 8 ^ 148

/-- Finite-set Paley–Zygmund inequality (pure `ℝ` / Cauchy–Schwarz):
`(∑ x ∈ S, f x)^2 ≤ (S.filter (0 < f ·)).card * (∑ x ∈ S, (f x)^2)`. -/
lemma paley_zygmund_finset {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    (∑ x ∈ S, f x) ^ 2 ≤ ((S.filter fun x => 0 < f x).card : ℝ) * ∑ x ∈ S, (f x) ^ 2 := by
  have hsum_eq : ∑ x ∈ S, f x = ∑ x ∈ S.filter (fun x => 0 < f x), f x := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
    have hnn := hf x hx
    simp only [Finset.mem_filter, hx, true_and, not_lt] at hnot
    linarith
  have hsq_le : ∑ x ∈ S.filter (fun x => 0 < f x), (f x) ^ 2 ≤ ∑ x ∈ S, (f x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hcs : (∑ x ∈ S.filter fun x => 0 < f x, f x) ^ 2 ≤
      ((S.filter fun x => 0 < f x).card : ℝ) * ∑ x ∈ S.filter fun x => 0 < f x, (f x) ^ 2 := by
    set T := S.filter fun x => 0 < f x
    have h0 : 0 ≤ ∑ x ∈ T, ∑ y ∈ T, (f x - f y) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ x ∈ T, ∑ y ∈ T, (f x - f y) ^ 2 =
        2 * ((T.card : ℝ) * ∑ x ∈ T, (f x) ^ 2 - (∑ x ∈ T, f x) ^ 2) := by
      have h1 : ∀ x ∈ T, ∑ y ∈ T, (f x - f y) ^ 2 =
          (T.card : ℝ) * (f x) ^ 2 - 2 * f x * ∑ y ∈ T, f y + ∑ y ∈ T, (f y) ^ 2 := by
        intro x _
        calc ∑ y ∈ T, (f x - f y) ^ 2
            = ∑ y ∈ T, ((f x) ^ 2 - 2 * f x * f y + (f y) ^ 2) :=
                Finset.sum_congr rfl fun _ _ => by ring
          _ = (∑ _y ∈ T, (f x) ^ 2) - (∑ y ∈ T, 2 * f x * f y) + ∑ y ∈ T, (f y) ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (T.card : ℝ) * (f x) ^ 2 - 2 * f x * ∑ y ∈ T, f y + ∑ y ∈ T, (f y) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ x ∈ T, 2 * f x * ∑ y ∈ T, f y = 2 * (∑ x ∈ T, f x) ^ 2 := by
        calc ∑ x ∈ T, 2 * f x * ∑ y ∈ T, f y
            = ∑ x ∈ T, f x * (2 * ∑ y ∈ T, f y) := Finset.sum_congr rfl fun _ _ => by ring
          _ = (∑ x ∈ T, f x) * (2 * ∑ y ∈ T, f y) := (Finset.sum_mul _ _ _).symm
          _ = 2 * (∑ x ∈ T, f x) ^ 2 := by ring
      rw [h2]; ring
    linarith
  rw [hsum_eq]
  exact hcs.trans (mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _))

/-- Finite-set Markov inequality: for `f ≥ 0` and `0 < c`,
`c * (S.filter (c ≤ f ·)).card ≤ ∑ x ∈ S, f x`. -/
lemma markov_finset {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) {c : ℝ} :
    c * ((S.filter fun x => c ≤ f x).card : ℝ) ≤ ∑ x ∈ S, f x := by
  calc c * ((S.filter fun x => c ≤ f x).card : ℝ)
      = ∑ _x ∈ S.filter (fun x => c ≤ f x), c := by simp [mul_comm]
    _ ≤ ∑ x ∈ S.filter (fun x => c ≤ f x), f x :=
        Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 hx).2
    _ ≤ ∑ x ∈ S, f x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ => hf x hx

/-- Strict Markov without sign assumption on `c` (requires `0 ≤ c`). -/
lemma markov_finset_strict {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x)
    {c : ℝ} (hc : 0 ≤ c) :
    c * ((S.filter fun x => c < f x).card : ℝ) ≤ ∑ x ∈ S, f x := by
  have hsub : (S.filter fun x => c < f x).card ≤ (S.filter fun x => c ≤ f x).card :=
    Finset.card_le_card fun x hx => by simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.le⟩
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hsub) hc).trans (markov_finset S f hf)

/-- Single 64-bit word `w : Crypto.Word` reduced modulo `3329` hits every `z : ZMod 3329`
at least `2 ^ 64 / 3329` times! -/
lemma card_word_mod3329_ge (z : ZMod 3329) :
    2 ^ 64 / 3329 ≤ (Finset.univ.filter fun w : Crypto.Word => (w.toNat : ZMod 3329) = z).card := by
  let q := 2 ^ 64 / 3329
  have hsub : (Finset.range q).image (fun k => BitVec.ofNat 64 (k * 3329 + z.val)) ⊆
      Finset.univ.filter fun w : Crypto.Word => (w.toNat : ZMod 3329) = z := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hw
    rw [Finset.mem_range] at hk
    have hlt : k * 3329 + z.val < 2 ^ 64 := by
      have hz := z.val_lt
      have hq : q * 3329 ≤ 2 ^ 64 := Nat.div_mul_le_self (2 ^ 64) 3329
      have : (k + 1) * 3329 ≤ q * 3329 := Nat.mul_le_mul_right 3329 (by omega)
      nlinarith
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have hinj : Set.InjOn (fun k => BitVec.ofNat 64 (k * 3329 + z.val)) (Finset.range q : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have hlt1 : k₁ * 3329 + z.val < 2 ^ 64 := by
      have := z.val_lt; have hq : q * 3329 ≤ 2 ^ 64 := Nat.div_mul_le_self (2 ^ 64) 3329
      have : (k₁ + 1) * 3329 ≤ q * 3329 := Nat.mul_le_mul_right 3329 (by omega); nlinarith
    have hlt2 : k₂ * 3329 + z.val < 2 ^ 64 := by
      have := z.val_lt; have hq : q * 3329 ≤ 2 ^ 64 := Nat.div_mul_le_self (2 ^ 64) 3329
      have : (k₂ + 1) * 3329 ≤ q * 3329 := Nat.mul_le_mul_right 3329 (by omega); nlinarith
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hnat
    omega
  calc q = (Finset.range q).card := (Finset.card_range q).symm
    _ = ((Finset.range q).image fun k => BitVec.ofNat 64 (k * 3329 + z.val)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Pointwise lower bound comparing `m` independent 64-bit `Word.toNat % 3329` draws against
exact uniform `Fin m → ZMod 3329`: for ANY predicate `P` on `Fin m → ZMod 3329` with `m ≤ 20000`,
`(999999 / 1000000) * Pr_unif[P] ≤ Pr_word[P (fun i => (w i).toNat)]`! -/
theorem prob_wordMod3329_ge {m : ℕ} (hm : m ≤ 20000)
    (P : (Fin m → ZMod 3329) → Prop) [DecidablePred P] :
    (999999 / 1000000 : ℝ) *
      (((Finset.univ.filter P).card : ℝ) / ((3329 : ℝ) ^ m)) ≤
    ((Finset.univ.filter fun w : Fin m → Crypto.Word => P (fun i => ((w i).toNat : ZMod 3329))).card : ℝ) /
      ((2 ^ 64 : ℝ) ^ m) := by
  have hfib : ∀ z : Fin m → ZMod 3329,
      (2 ^ 64 / 3329) ^ m ≤
        (Finset.univ.filter fun w : Fin m → Crypto.Word => (fun i => ((w i).toNat : ZMod 3329)) = z).card := by
    intro z
    have heq : (Finset.univ.filter fun w : Fin m → Crypto.Word => (fun i => ((w i).toNat : ZMod 3329)) = z) =
        Fintype.piFinset fun i => Finset.univ.filter fun x : Crypto.Word => (x.toNat : ZMod 3329) = z i := by
      ext w; simp [Fintype.mem_piFinset, funext_iff]
    rw [heq, Fintype.card_piFinset]
    calc (2 ^ 64 / 3329) ^ m = ∏ _i : Fin m, (2 ^ 64 / 3329) := by simp
      _ ≤ ∏ i : Fin m, (Finset.univ.filter fun x : Crypto.Word => (x.toNat : ZMod 3329) = z i).card :=
          Finset.prod_le_prod fun i _ => card_word_mod3329_ge (z i)
  have hsum_card : (Finset.univ.filter P).card * (2 ^ 64 / 3329) ^ m ≤
      (Finset.univ.filter fun w : Fin m → Crypto.Word => P (fun i => ((w i).toNat : ZMod 3329))).card := by
    have hbi : (Finset.univ.filter fun w : Fin m → Crypto.Word => P (fun i => ((w i).toNat : ZMod 3329))) =
        (Finset.univ.filter P).biUnion fun z =>
          Finset.univ.filter fun w : Fin m → Crypto.Word => (fun i => ((w i).toNat : ZMod 3329)) = z := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, hp, he⟩ => he ▸ hp⟩
    rw [hbi, Finset.card_biUnion]
    · calc (Finset.univ.filter P).card * (2 ^ 64 / 3329) ^ m
          = ∑ _z ∈ Finset.univ.filter P, (2 ^ 64 / 3329) ^ m := by simp
        _ ≤ ∑ z ∈ Finset.univ.filter P,
              (Finset.univ.filter fun w : Fin m → Crypto.Word => (fun i => ((w i).toNat : ZMod 3329)) = z).card :=
            Finset.sum_le_sum fun z _ => hfib z
    · intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro w h1 h2
      rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hratio_one : (1 - (3329 : ℝ) / (2 ^ 64 : ℝ)) ≤ (((2 ^ 64 / 3329 : ℕ) : ℝ) * 3329) / (2 ^ 64 : ℝ) := by
    norm_num
  have hbern : (999999 / 1000000 : ℝ) ≤ (1 - (3329 : ℝ) / (2 ^ 64 : ℝ)) ^ m := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(3329 : ℝ) / (2 ^ 64 : ℝ) by norm_num) m
    have h2 : (999999 / 1000000 : ℝ) ≤ 1 + (m : ℝ) * (-(3329 : ℝ) / (2 ^ 64 : ℝ)) := by
      have hmR : (m : ℝ) ≤ 20000 := by exact_mod_cast hm
      nlinarith
    have heq : (1 : ℝ) + -(3329 : ℝ) / (2 ^ 64 : ℝ) = 1 - (3329 : ℝ) / (2 ^ 64 : ℝ) := by ring
    rw [heq] at h1
    exact h2.trans h1
  have hpow : (999999 / 1000000 : ℝ) / ((3329 : ℝ) ^ m) ≤
      (((2 ^ 64 / 3329 : ℕ) : ℝ) ^ m) / ((2 ^ 64 : ℝ) ^ m) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (999999 / 1000000 : ℝ) * (2 ^ 64 : ℝ) ^ m ≤
        (((2 ^ 64 / 3329 : ℕ) : ℝ) * 3329) ^ m := by
      have hpos : (0 : ℝ) ≤ (2 ^ 64 : ℝ) ^ m := by positivity
      have h1 := hbern.trans (pow_le_pow_left₀ (by norm_num) hratio_one m)
      rw [div_pow, le_div_iff₀ (by positivity)] at h1
      exact h1
    rw [mul_pow] at hmul
    linarith
  calc (999999 / 1000000 : ℝ) * (((Finset.univ.filter P).card : ℝ) / ((3329 : ℝ) ^ m))
      = ((Finset.univ.filter P).card : ℝ) * ((999999 / 1000000 : ℝ) / ((3329 : ℝ) ^ m)) := by ring
    _ ≤ ((Finset.univ.filter P).card : ℝ) * ((((2 ^ 64 / 3329 : ℕ) : ℝ) ^ m) / ((2 ^ 64 : ℝ) ^ m)) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = (((Finset.univ.filter P).card * (2 ^ 64 / 3329) ^ m : ℕ) : ℝ) / ((2 ^ 64 : ℝ) ^ m) := by
        push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hsum_card) (by positivity)

end QL.MLKEMn256.QuantumBacktrack
