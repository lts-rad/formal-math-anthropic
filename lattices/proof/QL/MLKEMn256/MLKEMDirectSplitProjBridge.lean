/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectSplitLoop

/-!
# Multi-Step `QL.Pair.splitProj` Induction & Exact Sum-Preservation Bridge

Lifts `activeRatSet_splitByStepSpec` (`MLKEMDirectSplitLoop.lean`) from a single refinement
step to the full `k`-generator loop `splitProjLoopSpec`, proving exact set equality with
`P01`'s `QL.Pair.splitProj`:

1. **`mem_splitBy_of_same_mem`**: if two pairwise-orthogonal `Nodup` lists `l₁, l₂` of
   matrices have the same membership set (`∀ A, A ∈ l₁ ↔ A ∈ l₂`), then `l₁.sum = l₂.sum`
   and `QL.Pair.splitBy l₁ q` and `QL.Pair.splitBy l₂ q` have the **exact same membership set**!
2. **`wordsToRatMat_halfOneSubSpec_eq`**: for any integer matrix `G : Matrix (Fin m) (Fin m) ℤ`
   with `G ≡ I (mod 2)` and `|I - G| < 2^63`, `wordsToRatMat m (halfOneSubSpec m (ofIntMat G))`
   equals `(1 / 2 : ℚ) • (1 - G.map Int.cast)` identically!
3. **`activeRatSet_splitProjLoopSpec_eq_pair_splitProj`**: under exact 64-bit arithmetic,
   distinct active slots, and sufficient capacity, the active matrices output by
   `splitProjLoopSpec m cap k gs` equal **`{ A | A ∈ QL.Pair.splitProj l }`** identically!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang QL Matrix
open scoped Pointwise

/-! ## 1. Set-Extensionality of `QL.Pair.splitBy` for Pairwise-Orthogonal `Nodup` Lists -/

/-- Two `Nodup` lists with identical membership have the same sum (over any `AddCommMonoid`). -/
lemma list_sum_eq_of_nodup_same_mem {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {l₁ l₂ : List α} (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.sum = l₂.sum := by
  have hperm : l₁.Perm l₂ := (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr hmem
  exact hperm.sum_eq

/-- If two `Nodup`, pairwise-orthogonal lists `l₁, l₂` of rational matrices have the same
membership set, then `QL.Pair.splitBy l₁ q` and `QL.Pair.splitBy l₂ q` have the exact same
membership set! -/
theorem mem_splitBy_of_same_mem {m : ℕ}
    {l₁ l₂ : List (Matrix (Fin m) (Fin m) ℚ)}
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (horth₁ : l₁.Pairwise fun p p' => p * p' = 0)
    (horth₂ : l₂.Pairwise fun p p' => p * p' = 0)
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂)
    (q : Matrix (Fin m) (Fin m) ℚ) (A : Matrix (Fin m) (Fin m) ℚ) :
    A ∈ QL.Pair.splitBy l₁ q ↔ A ∈ QL.Pair.splitBy l₂ q := by
  have hsum : l₁.sum = l₂.sum := list_sum_eq_of_nodup_same_mem hnd₁ hnd₂ hmem
  have hprod : (l₁.map (1 - ·)).prod = (l₂.map (1 - ·)).prod := by
    rw [QL.Pair.prod_one_sub horth₁, QL.Pair.prod_one_sub horth₂, hsum]
  simp only [QL.Pair.splitBy, List.mem_filter, List.mem_append, List.mem_flatMap,
    List.mem_singleton, decide_eq_true_eq, hprod]
  constructor
  · rintro ⟨⟨p, hp, hAp⟩ | rfl, hAne⟩
    · exact ⟨Or.inl ⟨p, (hmem p).mp hp, hAp⟩, hAne⟩
    · exact ⟨Or.inr rfl, hAne⟩
  · rintro ⟨⟨p, hp, hAp⟩ | rfl, hAne⟩
    · exact ⟨Or.inl ⟨p, (hmem p).mpr hp, hAp⟩, hAne⟩
    · exact ⟨Or.inr rfl, hAne⟩

/-! ## 2. Exact `(I - G) / 2` Conversion from `halfOneSubSpec` to Rational Matrices -/

/-- Pack an integer matrix `G : Matrix (Fin m) (Fin m) ℤ` into `Fin (m * m) → Crypto.Word`. -/
@[expose] def intMatToWords (m : ℕ) (G : Matrix (Fin m) (Fin m) ℤ) : Fin (m * m) → Crypto.Word :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    BitVec.ofInt wordBits (G p.1 p.2)

/-- Exact rational-matrix soundness of `halfOneSubSpec`:
for any integer matrix `G` with `G ≡ I (mod 2)` and `|I - G| < 2^63` entrywise,
`wordsToRatMat m (halfOneSubSpec m (intMatToWords m G)) = (1 / 2 : ℚ) • (1 - G.map Int.cast)`! -/
theorem wordsToRatMat_halfOneSubSpec_eq {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ)
    (heven : ∀ i j : Fin m, (2 : ℤ) ∣ ((if i = j then (1 : ℤ) else 0) - G i j))
    (hlo : ∀ i j : Fin m, -(2 ^ 63 : ℤ) ≤ (if i = j then (1 : ℤ) else 0) - G i j)
    (hhi : ∀ i j : Fin m, (if i = j then (1 : ℤ) else 0) - G i j < (2 ^ 63 : ℤ)) :
    wordsToRatMat m (halfOneSubSpec m (intMatToWords m G)) =
      (1 / 2 : ℚ) • (1 - G.map (Int.cast : ℤ → ℚ)) := by
  ext i j
  simp only [wordsToRatMat, halfOneSubSpec, intMatToWords, idMat64, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, Equiv.symm_apply_apply, smul_eq_mul]
  rcases heven i j with ⟨k, hk⟩
  have hlo_k : -(2 ^ 62 : ℤ) ≤ k := by have := hlo i j; omega
  have hhi_k : k < (2 ^ 62 : ℤ) := by have := hhi i j; omega
  have hdiff : (if i = j then (1 : Crypto.Word) else 0) - BitVec.ofInt wordBits (G i j) =
      BitVec.ofInt wordBits (2 * k) := by
    have h1 : (if i = j then (1 : Crypto.Word) else 0) =
        BitVec.ofInt wordBits (if i = j then (1 : ℤ) else 0) := by
      by_cases hij : i = j <;> simp [hij]
    rw [h1, ← hk]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofInt, Crypto.wordBits]
    omega
  rw [hdiff, halfOneSubWord_ofInt k hlo_k hhi_k]
  have htoInt : (BitVec.ofInt wordBits k).toInt = k := by
    rw [BitVec.toInt_ofInt]
    simp only [Crypto.wordBits]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [htoInt]
  have hd_rat : (if i = j then (1 : ℚ) else 0) - (G i j : ℚ) = 2 * (k : ℚ) := by
    have h1 : ((if i = j then (1 : ℤ) else 0) - G i j : ℚ) = (2 * k : ℤ) := by
      exact_mod_cast hk
    have hd_def : ((if i = j then (1 : ℤ) else 0) - G i j : ℚ) =
        (if i = j then (1 : ℚ) else 0) - (G i j : ℚ) := by
      split_ifs <;> simp
    rw [← hd_def, h1]
    push_cast; rfl
  rw [hd_rat]; ring

/-! ## 3. Multi-Step Induction: `splitProjLoopSpec` Matches `QL.Pair.splitProj` -/

/-- Exactness & capacity invariant at step `t < k` of `splitProjLoopSpec`:
captures the 64-bit exactness, running-sum, and free-slot conditions needed for
`activeRatSet_splitByStepSpec` at step `t`. -/
structure SplitLoopStepOk (m cap k : ℕ) (gs : Fin k → Fin (m * m) → Crypto.Word)
    (t : Fin k) : Prop where
  st_act01 : ∀ j : Fin cap,
    (Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepSpec m cap st.1 st.2.1 st.2.2 (halfOneSubSpec m (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)).2.1 j = 0 ∨
    (Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepSpec m cap st.1 st.2.1 st.2.2 (halfOneSubSpec m (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)).2.1 j = 1
  st_nodup :
    let st := Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepSpec m cap st.1 st.2.1 st.2.2 (halfOneSubSpec m (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)
    (activeRatList m cap st.1 st.2.1).Nodup
  st_orth :
    let st := Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepSpec m cap st.1 st.2.1 st.2.2 (halfOneSubSpec m (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)
    (activeRatList m cap st.1 st.2.1).Pairwise fun p p' => p * p' = 0
  st_sumP :
    let st := Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepSpec m cap st.1 st.2.1 st.2.2 (halfOneSubSpec m (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)
    wordsToRatMat m st.2.2 = (activeRatList m cap st.1 st.2.1).sum
  hex_rem :
    let st := Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepSpec m cap st.1 st.2.1 st.2.2 (halfOneSubSpec m (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)
    ExactMulSub64 m (halfOneSubSpec m (gs t)) st.2.2
  hex_slots :
    let st := Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepSpec m cap st.1 st.2.1 st.2.2 (halfOneSubSpec m (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)
    ∀ j : Fin cap, st.2.1 j = 1 →
      ExactMulSub64 m (getSlotMat m cap st.1 j) (halfOneSubSpec m (gs t))
  hfree_loop :
    let st := Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepSpec m cap st.1 st.2.1 st.2.2 (halfOneSubSpec m (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)
    ∀ (n : ℕ) (hn : n < cap),
      let st' := Fin.foldl n (fun st' (j : Fin n) =>
        if st.2.1 ⟨j.val, by omega⟩ = 1 then
          refineSlotSpec m cap st'.1 st'.2 ⟨j.val, by omega⟩ (halfOneSubSpec m (gs t))
        else st') (st.1, st.2.1)
      st.2.1 ⟨n, hn⟩ = 1 →
      ∀ p₁ p₂, (p₁, p₂) = splitByPairSpec m (getSlotMat m cap st.1 ⟨n, hn⟩) (halfOneSubSpec m (gs t)) →
        isZeroMatSpec m p₁ = 0 → isZeroMatSpec m p₂ = 0 →
        ∃ j0 : Fin cap, st'.2 j0 = 0
  hfree_rem :
    let st := Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepSpec m cap st.1 st.2.1 st.2.2 (halfOneSubSpec m (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)
    let st' := Fin.foldl cap (fun st' j =>
      if st.2.1 j = 1 then refineSlotSpec m cap st'.1 st'.2 j (halfOneSubSpec m (gs t)) else st')
      (st.1, st.2.1)
    isZeroMatSpec m (matSub64Spec m (halfOneSubSpec m (gs t))
      (matMul64 m (halfOneSubSpec m (gs t)) st.2.2)) = 0 →
    ∃ j0 : Fin cap, st'.2 j0 = 0

/-- **Full Multi-Step `QL.Pair.splitProj` Exact Set Correspondence**:
Whenever `gs` encodes integer generators `Gs : Fin k → Matrix (Fin m) (Fin m) ℤ` satisfying
`Gs t ≡ I (mod 2)` and `|I - Gs t| < 2^63` whose rational halves lie in `QL.Pair.BBE S L N Ω`
(so every intermediate `QL.Pair.splitBy` list is `Nodup` and pairwise orthogonal) and each step
satisfies `SplitLoopStepOk`, the active matrices output by `splitProjLoopSpec m cap k gs`
equal **`{ A | A ∈ QL.Pair.splitProj (List.ofFn (fun t => (Gs t).map Int.cast)) }`** identically! -/
theorem activeRatSet_splitProjLoopSpec_eq_pair_splitProj {m cap k : ℕ}
    {S : Matrix (Fin m) (Fin m) ℚ} {L N : Submodule ℤ (Fin m → ℚ)} {Ω : QL.Pair.EndStr (Fin m)}
    (hP : QL.Pair.IsPair S N L) (hΩ : Ω.Single)
    (Gs : Fin k → Matrix (Fin m) (Fin m) ℤ)
    (hmemG : ∀ t : Fin k, (Gs t).map (Int.cast : ℤ → ℚ) ∈
      ((↑) : GL (Fin m) ℚ → Matrix (Fin m) (Fin m) ℚ) ''
        QL.Pair.OrthQ S L Ω ((2 : ℤ) • QL.Pair.rr L N Ω))
    (heven : ∀ t : Fin k, ∀ i j : Fin m, (2 : ℤ) ∣ ((if i = j then (1 : ℤ) else 0) - Gs t i j))
    (hlo : ∀ t : Fin k, ∀ i j : Fin m, -(2 ^ 63 : ℤ) ≤ (if i = j then (1 : ℤ) else 0) - Gs t i j)
    (hhi : ∀ t : Fin k, ∀ i j : Fin m, (if i = j then (1 : ℤ) else 0) - Gs t i j < (2 ^ 63 : ℤ))
    (hok : ∀ t : Fin k, SplitLoopStepOk m cap k (fun r => intMatToWords m (Gs r)) t) :
    let res := splitProjLoopSpec m cap k (fun r => intMatToWords m (Gs r))
    activeRatSet m cap res.1 res.2.1 =
      { A | A ∈ QL.Pair.splitProj (List.ofFn fun t : Fin k => (Gs t).map (Int.cast : ℤ → ℚ)) } := by
  let gs : Fin k → Fin (m * m) → Crypto.Word := fun r => intMatToWords m (Gs r)
  let qs : Fin k → Matrix (Fin m) (Fin m) ℚ := fun t =>
    (1 / 2 : ℚ) • (1 - (Gs t).map (Int.cast : ℤ → ℚ))
  have hq_eq : ∀ t : Fin k, wordsToRatMat m (halfOneSubSpec m (gs t)) = qs t := fun t =>
    wordsToRatMat_halfOneSubSpec_eq (Gs t) (heven t) (hlo t) (hhi t)
  have hgen : ∀ (n : ℕ) (hn : n ≤ k),
      let st := Fin.foldl n (fun st (r : Fin n) =>
        splitByStepSpec m cap st.1 st.2.1 st.2.2 (halfOneSubSpec m (gs ⟨r.val, by omega⟩)))
        (fun _ => 0, fun _ => 0, fun _ => 0)
      let l_n : List (Matrix (Fin m) (Fin m) ℚ) :=
        (List.ofFn fun r : Fin n => qs ⟨r.val, by omega⟩).foldl QL.Pair.splitBy []
      activeRatSet m cap st.1 st.2.1 = { A | A ∈ l_n } := by
    intro n; induction n with
    | zero =>
      intro _
      ext A
      simp only [Fin.foldl_zero, List.ofFn_zero, List.foldl_nil, List.not_mem_nil,
        Set.mem_ofPred_eq, activeRatSet]
      have h01 : (0 : Crypto.Word) ≠ 1 := by decide
      constructor
      · rintro ⟨_, h, _⟩; exact h01 h
      · intro h; exact False.elim h
    | succ s ih =>
      intro hs
      have hih := ih (by omega)
      set st := Fin.foldl s (fun st (r : Fin s) =>
        splitByStepSpec m cap st.1 st.2.1 st.2.2 (halfOneSubSpec m (gs ⟨r.val, by omega⟩)))
        (fun _ => 0, fun _ => 0, fun _ => 0)
      set l_s : List (Matrix (Fin m) (Fin m) ℚ) :=
        (List.ofFn fun r : Fin s => qs ⟨r.val, by omega⟩).foldl QL.Pair.splitBy []
      have hok_s := hok ⟨s, hs⟩
      have hstep := activeRatSet_splitByStepSpec st.1 st.2.1 st.2.2
        (halfOneSubSpec m (gs ⟨s, hs⟩))
        hok_s.st_act01 hok_s.st_sumP hok_s.st_orth hok_s.hex_rem hok_s.hex_slots
        hok_s.hfree_loop hok_s.hfree_rem
      -- `l_s` is `Nodup` and pairwise orthogonal because all `qs r ∈ BBE S L N Ω`!
      have hl_s_orth : l_s.Pairwise fun p p' => p * p' = 0 := by
        have hmem_qs : ∀ q ∈ List.ofFn (fun r : Fin s => qs ⟨r.val, by omega⟩),
            q ∈ QL.Pair.BBE S L N Ω := by
          intro q hq
          rcases List.mem_ofFn.mp hq with ⟨r, rfl⟩
          obtain ⟨p, hp, hpeq⟩ := (QL.Pair.boolean_BBE hP hΩ).1.surjOn (hmemG ⟨r.val, by omega⟩)
          have hhalf : qs ⟨r.val, by omega⟩ = p := by
            dsimp only [qs]
            rw [← hpeq, sub_sub_cancel, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
            simp
          rw [hhalf]; exact hp
        exact ((QL.Pair.idems_BBE hP).foldl_splitBy hmem_qs).2
      have hl_s_ne0 : ∀ p ∈ l_s, p ≠ 0 := by
        have hmem_qs : ∀ q ∈ List.ofFn (fun r : Fin s => qs ⟨r.val, by omega⟩),
            q ∈ QL.Pair.BBE S L N Ω := by
          intro q hq
          rcases List.mem_ofFn.mp hq with ⟨r, rfl⟩
          obtain ⟨p, hp, hpeq⟩ := (QL.Pair.boolean_BBE hP hΩ).1.surjOn (hmemG ⟨r.val, by omega⟩)
          have hhalf : qs ⟨r.val, by omega⟩ = p := by
            dsimp only [qs]
            rw [← hpeq, sub_sub_cancel, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
            simp
          rw [hhalf]; exact hp
        exact fun p hp => (((QL.Pair.idems_BBE hP).foldl_splitBy hmem_qs).1 p hp).2
      have hl_s_idem : ∀ p ∈ l_s, p * p = p := by
        have hmem_qs : ∀ q ∈ List.ofFn (fun r : Fin s => qs ⟨r.val, by omega⟩),
            q ∈ QL.Pair.BBE S L N Ω := by
          intro q hq
          rcases List.mem_ofFn.mp hq with ⟨r, rfl⟩
          obtain ⟨p, hp, hpeq⟩ := (QL.Pair.boolean_BBE hP hΩ).1.surjOn (hmemG ⟨r.val, by omega⟩)
          have hhalf : qs ⟨r.val, by omega⟩ = p := by
            dsimp only [qs]
            rw [← hpeq, sub_sub_cancel, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
            simp
          rw [hhalf]; exact hp
        exact fun p hp => (((QL.Pair.idems_BBE hP).foldl_splitBy hmem_qs).1 p hp).1.1.1
      have hl_s_nd : l_s.Nodup := by
        rw [List.nodup_iff_pairwise_ne]
        refine hl_s_orth.imp_of_mem fun hp _ hmul heq => ?_
        subst heq
        exact hl_s_ne0 _ hp ((hl_s_idem _ hp).symm.trans hmul)
      have hsame : ∀ A, A ∈ activeRatList m cap st.1 st.2.1 ↔ A ∈ l_s := fun A => by
        rw [mem_activeRatList_iff, hih]; rfl
      have hfold_st :
          Fin.foldl (s + 1) (fun st (r : Fin (s + 1)) =>
            splitByStepSpec m cap st.1 st.2.1 st.2.2 (halfOneSubSpec m (gs ⟨r.val, by omega⟩)))
            (fun _ => 0, fun _ => 0, fun _ => 0) =
          splitByStepSpec m cap st.1 st.2.1 st.2.2 (halfOneSubSpec m (gs ⟨s, hs⟩)) := by
        rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]; rfl
      have hfold_l :
          (List.ofFn fun r : Fin (s + 1) => qs ⟨r.val, by omega⟩).foldl QL.Pair.splitBy [] =
          QL.Pair.splitBy l_s (qs ⟨s, hs⟩) := by
        rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      dsimp only
      rw [hfold_st, hfold_l, hstep, hq_eq ⟨s, hs⟩]
      ext A
      simp only [Set.mem_ofPred_eq]
      exact mem_splitBy_of_same_mem hok_s.st_nodup hl_s_nd hok_s.st_orth hl_s_orth hsame (qs ⟨s, hs⟩) A
  have hk := hgen k le_rfl
  have hsplitProj_eq :
      QL.Pair.splitProj (List.ofFn fun t : Fin k => (Gs t).map (Int.cast : ℤ → ℚ)) =
      (List.ofFn fun r : Fin k => qs ⟨r.val, r.isLt⟩).foldl QL.Pair.splitBy [] := by
    unfold QL.Pair.splitProj QL.Pair.halves
    congr 1
    rw [List.map_ofFn]
    rfl
  rw [hsplitProj_eq]
  simpa only [splitProjLoopSpec, gs, Fin.eta] using hk

/-! ## 4. Unified `B`-Bit Fixed-Point Scaled `QL.Pair.splitProj` Multi-Step Bridge -/

/-- Exact rational-matrix soundness of `halfOneSubScaledSpec m B`:
for any `B ≤ 62` and any `B`-bit scaled integer matrix `G_scaled` (representing
`G = (1 / 2^B) • G_scaled`) satisfying `2 ∣ (2^B · I - G_scaled)` and
`-(2^63) ≤ 2^B · I - G_scaled < 2^63` entrywise,
`wordsToRatMatScaled m B (halfOneSubScaledSpec m B (intMatToWords m G_scaled))`
equals `(1 / 2 : ℚ) • (1 - (1 / 2^B) • G_scaled.map Int.cast)` identically! -/
theorem wordsToRatMatScaled_halfOneSubScaledSpec_eq {m B : ℕ} (hB : B ≤ 62)
    (G_scaled : Matrix (Fin m) (Fin m) ℤ)
    (heven : ∀ i j : Fin m, (2 : ℤ) ∣ ((if i = j then (2 ^ B : ℤ) else 0) - G_scaled i j))
    (hlo : ∀ i j : Fin m, -(2 ^ 63 : ℤ) ≤ (if i = j then (2 ^ B : ℤ) else 0) - G_scaled i j)
    (hhi : ∀ i j : Fin m, (if i = j then (2 ^ B : ℤ) else 0) - G_scaled i j < (2 ^ 63 : ℤ)) :
    wordsToRatMatScaled m B (halfOneSubScaledSpec m B (intMatToWords m G_scaled)) =
      (1 / 2 : ℚ) • (1 - (1 / (2 ^ B : ℚ)) • G_scaled.map (Int.cast : ℤ → ℚ)) := by
  have hpowB_ne : (2 ^ B : ℚ) ≠ 0 := by positivity
  ext i j
  simp only [wordsToRatMatScaled, halfOneSubScaledSpec, intMatToWords, idMatScaled64,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply,
    Equiv.symm_apply_apply, smul_eq_mul]
  rcases heven i j with ⟨k, hk⟩
  have hlo_k : -(2 ^ 62 : ℤ) ≤ k := by have := hlo i j; omega
  have hhi_k : k < (2 ^ 62 : ℤ) := by have := hhi i j; omega
  have hpow_lt : 2 ^ B < 2 ^ 64 := by
    have : 2 ^ B ≤ 2 ^ 62 := Nat.pow_le_pow_right (by norm_num) hB
    omega
  have hdiff :
      (if i = j then BitVec.ofNat wordBits (2 ^ B) else 0) -
        BitVec.ofInt wordBits (G_scaled i j) =
      BitVec.ofInt wordBits (2 * k) := by
    have h1 : (if i = j then BitVec.ofNat wordBits (2 ^ B) else 0) =
        BitVec.ofInt wordBits (if i = j then (2 ^ B : ℤ) else 0) := by
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt, wordBits]
        have hpos : (0 : ℤ) ≤ (2 ^ B : ℤ) := by positivity
        have hlt_z : (2 ^ B : ℤ) < ((2 ^ 64 : ℕ) : ℤ) := by exact_mod_cast hpow_lt
        rw [Int.emod_eq_of_lt hpos hlt_z, Nat.mod_eq_of_lt hpow_lt]
        have hcast : ((2 ^ B : ℤ)).toNat = 2 ^ B := by
          have : ((2 ^ B : ℕ) : ℤ) = (2 ^ B : ℤ) := by push_cast; rfl
          rw [← this, Int.toNat_natCast]
        exact hcast.symm
      · simp [hij]
    rw [h1, ← hk]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofInt, Crypto.wordBits]
    omega
  rw [hdiff, halfOneSubWord_ofInt k hlo_k hhi_k]
  have htoInt : (BitVec.ofInt wordBits k).toInt = k := by
    rw [BitVec.toInt_ofInt]
    simp only [Crypto.wordBits]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [htoInt]
  have hd_rat : (if i = j then (2 ^ B : ℚ) else 0) - (G_scaled i j : ℚ) = 2 * (k : ℚ) := by
    have h1 : ((if i = j then (2 ^ B : ℤ) else 0) - G_scaled i j : ℚ) = (2 * k : ℤ) := by
      exact_mod_cast hk
    have hd_def : ((if i = j then (2 ^ B : ℤ) else 0) - G_scaled i j : ℚ) =
        (if i = j then (2 ^ B : ℚ) else 0) - (G_scaled i j : ℚ) := by
      split_ifs <;> simp
    rw [← hd_def, h1]
    push_cast; rfl
  have hk_rat : (k : ℚ) = ((if i = j then (2 ^ B : ℚ) else 0) - (G_scaled i j : ℚ)) / 2 := by
    linarith
  rw [hk_rat]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    field_simp [hpowB_ne]
  · simp only [hij, ↓reduceIte]
    field_simp [hpowB_ne]
    ring

/-- Exactness & capacity invariant at step `t < k` of `splitProjLoopScaledSpec m B cap k`. -/
structure SplitLoopScaledStepOk (m B cap k : ℕ) (gs : Fin k → Fin (m * m) → Crypto.Word)
    (t : Fin k) : Prop where
  st_act01 : ∀ j : Fin cap,
    (Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepScaledSpec m B cap st.1 st.2.1 st.2.2
        (halfOneSubScaledSpec m B (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)).2.1 j = 0 ∨
    (Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepScaledSpec m B cap st.1 st.2.1 st.2.2
        (halfOneSubScaledSpec m B (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)).2.1 j = 1
  st_nodup :
    let st := Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepScaledSpec m B cap st.1 st.2.1 st.2.2
        (halfOneSubScaledSpec m B (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)
    (activeRatListScaled m B cap st.1 st.2.1).Nodup
  st_orth :
    let st := Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepScaledSpec m B cap st.1 st.2.1 st.2.2
        (halfOneSubScaledSpec m B (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)
    (activeRatListScaled m B cap st.1 st.2.1).Pairwise fun p p' => p * p' = 0
  st_sumP :
    let st := Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepScaledSpec m B cap st.1 st.2.1 st.2.2
        (halfOneSubScaledSpec m B (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)
    wordsToRatMatScaled m B st.2.2 = (activeRatListScaled m B cap st.1 st.2.1).sum
  hex_rem :
    let st := Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepScaledSpec m B cap st.1 st.2.1 st.2.2
        (halfOneSubScaledSpec m B (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)
    ExactMulDivSub64 m B (halfOneSubScaledSpec m B (gs t)) st.2.2
  hex_slots :
    let st := Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepScaledSpec m B cap st.1 st.2.1 st.2.2
        (halfOneSubScaledSpec m B (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)
    ∀ j : Fin cap, st.2.1 j = 1 →
      ExactMulDivSub64 m B (getSlotMat m cap st.1 j) (halfOneSubScaledSpec m B (gs t))
  hfree_loop :
    let st := Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepScaledSpec m B cap st.1 st.2.1 st.2.2
        (halfOneSubScaledSpec m B (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)
    ∀ (n : ℕ) (hn : n < cap),
      let st' := Fin.foldl n (fun st' (j : Fin n) =>
        if st.2.1 ⟨j.val, by omega⟩ = 1 then
          refineSlotScaledSpec m B cap st'.1 st'.2 ⟨j.val, by omega⟩
            (halfOneSubScaledSpec m B (gs t))
        else st') (st.1, st.2.1)
      st.2.1 ⟨n, hn⟩ = 1 →
      ∀ p₁ p₂, (p₁, p₂) = splitByPairScaledSpec m B (getSlotMat m cap st.1 ⟨n, hn⟩)
          (halfOneSubScaledSpec m B (gs t)) →
        isZeroMatSpec m p₁ = 0 → isZeroMatSpec m p₂ = 0 →
        ∃ j0 : Fin cap, st'.2 j0 = 0
  hfree_rem :
    let st := Fin.foldl t.val (fun st (r : Fin t.val) =>
      splitByStepScaledSpec m B cap st.1 st.2.1 st.2.2
        (halfOneSubScaledSpec m B (gs ⟨r.val, by omega⟩)))
      (fun _ => 0, fun _ => 0, fun _ => 0)
    let st' := Fin.foldl cap (fun st' j =>
      if st.2.1 j = 1 then
        refineSlotScaledSpec m B cap st'.1 st'.2 j (halfOneSubScaledSpec m B (gs t))
      else st') (st.1, st.2.1)
    isZeroMatSpec m (matSub64Spec m (halfOneSubScaledSpec m B (gs t))
      (matMulScaledSpec m B (halfOneSubScaledSpec m B (gs t)) st.2.2)) = 0 →
    ∃ j0 : Fin cap, st'.2 j0 = 0

/-- **Full Multi-Step Scaled `QL.Pair.splitProj` Exact Set Correspondence**:
Unifies `B = 0` exact integer coordinates and `B = 24` fixed-point coordinates:
whenever `Gs_scaled : Fin k → Matrix (Fin m) (Fin m) ℤ` encodes rational orthogonal symmetries
`G_t = (1 / 2^B) • Gs_scaled t ∈ OrthQ S L Ω (2 · rr L N Ω)` with `2 ∣ (2^B · I - Gs_scaled t)`
and `-(2^63) ≤ 2^B · I - Gs_scaled t < 2^63`, and each step satisfies `SplitLoopScaledStepOk`,
the active `B`-bit scaled matrices output by `splitProjLoopScaledSpec m B cap k` equal
**`{ A | A ∈ QL.Pair.splitProj (List.ofFn fun t => (1 / 2^B) • (Gs_scaled t).map Int.cast) }`**
identically! -/
theorem activeRatSetScaled_splitProjLoopScaledSpec_eq_pair_splitProj {m B cap k : ℕ}
    (hB : B ≤ 62)
    {S : Matrix (Fin m) (Fin m) ℚ} {L N : Submodule ℤ (Fin m → ℚ)} {Ω : QL.Pair.EndStr (Fin m)}
    (hP : QL.Pair.IsPair S N L) (hΩ : Ω.Single)
    (Gs_scaled : Fin k → Matrix (Fin m) (Fin m) ℤ)
    (hmemG : ∀ t : Fin k,
      (1 / (2 ^ B : ℚ)) • (Gs_scaled t).map (Int.cast : ℤ → ℚ) ∈
        ((↑) : GL (Fin m) ℚ → Matrix (Fin m) (Fin m) ℚ) ''
          QL.Pair.OrthQ S L Ω ((2 : ℤ) • QL.Pair.rr L N Ω))
    (heven : ∀ t : Fin k, ∀ i j : Fin m,
      (2 : ℤ) ∣ ((if i = j then (2 ^ B : ℤ) else 0) - Gs_scaled t i j))
    (hlo : ∀ t : Fin k, ∀ i j : Fin m,
      -(2 ^ 63 : ℤ) ≤ (if i = j then (2 ^ B : ℤ) else 0) - Gs_scaled t i j)
    (hhi : ∀ t : Fin k, ∀ i j : Fin m,
      (if i = j then (2 ^ B : ℤ) else 0) - Gs_scaled t i j < (2 ^ 63 : ℤ))
    (hok : ∀ t : Fin k, SplitLoopScaledStepOk m B cap k (fun r => intMatToWords m (Gs_scaled r)) t) :
    let res := splitProjLoopScaledSpec m B cap k (fun r => intMatToWords m (Gs_scaled r))
    activeRatSetScaled m B cap res.1 res.2.1 =
      { A | A ∈ QL.Pair.splitProj
        (List.ofFn fun t : Fin k => (1 / (2 ^ B : ℚ)) • (Gs_scaled t).map (Int.cast : ℤ → ℚ)) } := by
  let gs : Fin k → Fin (m * m) → Crypto.Word := fun r => intMatToWords m (Gs_scaled r)
  let qs : Fin k → Matrix (Fin m) (Fin m) ℚ := fun t =>
    (1 / 2 : ℚ) • (1 - (1 / (2 ^ B : ℚ)) • (Gs_scaled t).map (Int.cast : ℤ → ℚ))
  have hq_eq : ∀ t : Fin k, wordsToRatMatScaled m B (halfOneSubScaledSpec m B (gs t)) = qs t :=
    fun t => wordsToRatMatScaled_halfOneSubScaledSpec_eq hB (Gs_scaled t) (heven t) (hlo t) (hhi t)
  have hgen : ∀ (n : ℕ) (hn : n ≤ k),
      let st := Fin.foldl n (fun st (r : Fin n) =>
        splitByStepScaledSpec m B cap st.1 st.2.1 st.2.2
          (halfOneSubScaledSpec m B (gs ⟨r.val, by omega⟩)))
        (fun _ => 0, fun _ => 0, fun _ => 0)
      let l_n : List (Matrix (Fin m) (Fin m) ℚ) :=
        (List.ofFn fun r : Fin n => qs ⟨r.val, by omega⟩).foldl QL.Pair.splitBy []
      activeRatSetScaled m B cap st.1 st.2.1 = { A | A ∈ l_n } := by
    intro n; induction n with
    | zero =>
      intro _
      ext A
      simp only [Fin.foldl_zero, List.ofFn_zero, List.foldl_nil, List.not_mem_nil,
        Set.mem_ofPred_eq, activeRatSetScaled]
      have h01 : (0 : Crypto.Word) ≠ 1 := by decide
      constructor
      · rintro ⟨_, h, _⟩; exact h01 h
      · intro h; exact False.elim h
    | succ s ih =>
      intro hs
      have hih := ih (by omega)
      set st := Fin.foldl s (fun st (r : Fin s) =>
        splitByStepScaledSpec m B cap st.1 st.2.1 st.2.2
          (halfOneSubScaledSpec m B (gs ⟨r.val, by omega⟩)))
        (fun _ => 0, fun _ => 0, fun _ => 0)
      set l_s : List (Matrix (Fin m) (Fin m) ℚ) :=
        (List.ofFn fun r : Fin s => qs ⟨r.val, by omega⟩).foldl QL.Pair.splitBy []
      have hok_s := hok ⟨s, hs⟩
      have hstep := activeRatSetScaled_splitByStepScaledSpec st.1 st.2.1 st.2.2
        (halfOneSubScaledSpec m B (gs ⟨s, hs⟩))
        hok_s.st_act01 hok_s.st_sumP hok_s.st_orth hok_s.hex_rem hok_s.hex_slots
        hok_s.hfree_loop hok_s.hfree_rem
      have hmem_qs : ∀ q ∈ List.ofFn (fun r : Fin s => qs ⟨r.val, by omega⟩),
          q ∈ QL.Pair.BBE S L N Ω := by
        intro q hq
        rcases List.mem_ofFn.mp hq with ⟨r, rfl⟩
        obtain ⟨p, hp, hpeq⟩ := (QL.Pair.boolean_BBE hP hΩ).1.surjOn (hmemG ⟨r.val, by omega⟩)
        have hhalf : qs ⟨r.val, by omega⟩ = p := by
          dsimp only [qs]
          rw [← hpeq, sub_sub_cancel, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
          simp
        rw [hhalf]; exact hp
      have hl_s_orth : l_s.Pairwise fun p p' => p * p' = 0 :=
        ((QL.Pair.idems_BBE hP).foldl_splitBy hmem_qs).2
      have hl_s_ne0 : ∀ p ∈ l_s, p ≠ 0 :=
        fun p hp => (((QL.Pair.idems_BBE hP).foldl_splitBy hmem_qs).1 p hp).2
      have hl_s_idem : ∀ p ∈ l_s, p * p = p :=
        fun p hp => (((QL.Pair.idems_BBE hP).foldl_splitBy hmem_qs).1 p hp).1.1.1
      have hl_s_nd : l_s.Nodup := by
        rw [List.nodup_iff_pairwise_ne]
        refine hl_s_orth.imp_of_mem fun hp _ hmul heq => ?_
        subst heq
        exact hl_s_ne0 _ hp ((hl_s_idem _ hp).symm.trans hmul)
      have hsame : ∀ A, A ∈ activeRatListScaled m B cap st.1 st.2.1 ↔ A ∈ l_s := fun A => by
        rw [mem_activeRatListScaled_iff, hih]; rfl
      have hfold_st :
          Fin.foldl (s + 1) (fun st (r : Fin (s + 1)) =>
            splitByStepScaledSpec m B cap st.1 st.2.1 st.2.2
              (halfOneSubScaledSpec m B (gs ⟨r.val, by omega⟩)))
            (fun _ => 0, fun _ => 0, fun _ => 0) =
          splitByStepScaledSpec m B cap st.1 st.2.1 st.2.2
            (halfOneSubScaledSpec m B (gs ⟨s, hs⟩)) := by
        rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]; rfl
      have hfold_l :
          (List.ofFn fun r : Fin (s + 1) => qs ⟨r.val, by omega⟩).foldl QL.Pair.splitBy [] =
          QL.Pair.splitBy l_s (qs ⟨s, hs⟩) := by
        rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rfl
      dsimp only
      rw [hfold_st, hfold_l, hstep, hq_eq ⟨s, hs⟩]
      ext A
      simp only [Set.mem_ofPred_eq]
      exact mem_splitBy_of_same_mem hok_s.st_nodup hl_s_nd hok_s.st_orth hl_s_orth hsame
        (qs ⟨s, hs⟩) A
  have hk := hgen k le_rfl
  have hsplitProj_eq :
      QL.Pair.splitProj
        (List.ofFn fun t : Fin k => (1 / (2 ^ B : ℚ)) • (Gs_scaled t).map (Int.cast : ℤ → ℚ)) =
      (List.ofFn fun r : Fin k => qs ⟨r.val, r.isLt⟩).foldl QL.Pair.splitBy [] := by
    unfold QL.Pair.splitProj QL.Pair.halves
    congr 1
    rw [List.map_ofFn]
    rfl
  rw [hsplitProj_eq]
  simpa only [splitProjLoopScaledSpec, gs, Fin.eta] using hk

end QL.MLKEMn256

end
