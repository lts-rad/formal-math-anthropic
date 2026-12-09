/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.QuantumBacktrack.RepMitMProb
public import QL.MLKEMn256.MLKEMDirectUniqueCheck

/-!
# Exact Deterministic Specification of the 3-Level Representation-MitM Solver

Defines the exact deterministic 3-level MitM algorithm (`buildTbl1`, `buildL1`, `buildTbl2`,
flat-cursor `runFlatCursorLeft` / `runFlatCursorRight`, precomputed-`As` candidate check
`checkCandPrecomp`, `oneOuterTrial`, and `oneOuterTrialWords`) matching the compiled
`Crypto.Lang` RAM program bit-for-bit, and proves:

1. **Exact Precomputed-`As` Verification (`checkCandPrecomp_sound`, `checkCandPrecomp_complete`)**:
   - Soundness under `UniqueAtBall512`: any passing `(sL, sR)` has `sL + sR = polys key.s` and
     `secretWordsOf (sL + sR) = keySecretWords key`.
   - Completeness under `TypicalKeySE`: any split `sL + sR = polys key.s` passes.
2. **Exact Pass-by-Pass Soundness & Completeness**:
   - `buildTbl1_sound` / `buildTbl1_complete`
   - `buildL1Pairs_mem` / `buildL1Pairs_nodup` / `buildL1Pairs_complete`
   - `buildTbl2Pairs_mem` / `buildTbl2Pairs_complete`
   - **`flatCursor_eq_tripleFold`**: whenever `L1_b.length * eLeaf32.card + emittedCount ≤ paramCap2`,
     the `paramCap2`-tick flat cursor visits EVERY matching `(v2, e2, v1)` in exact lexicographic order!
3. **Full Outer Trial Soundness & Witness Completeness (`oneOuterTrial_sound`, `oneOuterTrial_hits_of_witness`)**.
4. **Amplification Arithmetic (`one_sub_pow_65536_le_third`)**: `(1 - 1 / 43000 : ℝ) ^ 65536 ≤ 1 / 3`.
-/

public section

namespace QL.MLKEMn256.QuantumBacktrack

open scoped BigOperators
open Crypto QL.Minimal QL.Minimal.MLKEMLike QL.P01 QL.MLWE QL.KEM Matrix

/-! ### Part 1: Centered Mod-3329 Residual & Precomputed-`As` Candidate Check -/

/-- Centered representative of `z : ZMod 3329` in `[-1664, 1664]`. -/
@[expose] def center3329 (z : ZMod 3329) : ℤ :=
  if z.val ≤ 1664 then (z.val : ℤ) else (z.val : ℤ) - 3329

lemma intCast_center3329 (z : ZMod 3329) : ((center3329 z : ℤ) : ZMod 3329) = z := by
  unfold center3329
  split_ifs
  · simp
  · push_cast
    have hq : (3329 : ZMod 3329) = 0 := by decide
    simp [hq]

lemma center3329_intCast {e : ℤ} (he : |e| ≤ 1664) : center3329 (e : ZMod 3329) = e := by
  unfold center3329
  by_cases h0 : 0 ≤ e
  · have he_le : e ≤ 1664 := (abs_le.1 he).2
    have hval : ((e : ZMod 3329).val : ℤ) = e := by
      have he_eq : e = (e.toNat : ℤ) := (Int.toNat_of_nonneg h0).symm
      rw [he_eq, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos (by omega)]; exact hval
  · have he_ge : -1664 ≤ e := (abs_le.1 he).1
    have hpos : 0 < 3329 + e := by omega
    have hcast : (e : ZMod 3329) = (((3329 + e).toNat : ℕ) : ZMod 3329) := by
      have h1 : ((3329 + e).toNat : ℤ) = 3329 + e := Int.toNat_of_nonneg (by omega)
      have hq : (3329 : ZMod 3329) = 0 := by decide
      calc (e : ZMod 3329) = ((3329 + e : ℤ) : ZMod 3329) := by
              rw [Int.cast_add]; change (e : ZMod 3329) = (3329 : ZMod 3329) + (e : ZMod 3329)
              simp [hq]
        _ = (((3329 + e).toNat : ℕ) : ZMod 3329) := by rw [← Int.cast_natCast, h1]
    have hval : ((e : ZMod 3329).val : ℤ) = 3329 + e := by
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact Int.toNat_of_nonneg (by omega)
    rw [if_neg (by omega)]; omega

/-- Encode a `Fin 2 → Negacyclic ℤ 256` secret polynomial vector into `Fin 512 → Crypto.Word`
matching `keySecretWords`. -/
@[expose] noncomputable def secretWordsOf (s : Fin 2 → Negacyclic ℤ (2 ^ 8)) :
    Fin (2 * 256) → Crypto.Word :=
  fun idx => BitVec.ofInt 64 ((s (finProdFinEquiv.symm idx).1).coefficients (finProdFinEquiv.symm idx).2)

lemma secretWordsOf_polys (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329) :
    secretWordsOf (polys key.s) = keySecretWords (p := ⟨2, 3, 2, 10, 4⟩) key := by
  funext idx
  unfold secretWordsOf keySecretWords
  simp [polys, Negacyclic.coefficients_ofCoefficients]

/-- Fast `O(512)` candidate check using precomputed `AsL = A *ᵥ reduce sL`, `AsR = A *ᵥ reduce sR`:
checks `|sL + sR| ≤ 3`, `|center3329(t - (AsL + AsR))| ≤ 3`, and `‖s‖² + ‖e‖² ≤ 1785`. -/
@[expose] noncomputable def checkCandPrecomp
    (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329)
    (sL sR : Fin 2 → Negacyclic ℤ (2 ^ 8))
    (AsL AsR : Fin 2 → NegacyclicMod (2 ^ 8) 3329) : Bool :=
  let sOk : Bool := decide (∀ (i : Fin 2) (j : Fin (2 ^ 8)),
    ((sL i).coefficients j + (sR i).coefficients j).natAbs ≤ 3)
  let eOk : Bool := decide (∀ (i : Fin 2) (j : Fin (2 ^ 8)),
    (center3329 ((t i).coefficients j - ((AsL i).coefficients j + (AsR i).coefficients j))).natAbs ≤ 3)
  let normSq : ℕ :=
    (∑ i : Fin 2, ∑ j : Fin (2 ^ 8),
      ((sL i).coefficients j + (sR i).coefficients j).natAbs ^ 2) +
    (∑ i : Fin 2, ∑ j : Fin (2 ^ 8),
      (center3329 ((t i).coefficients j - ((AsL i).coefficients j + (AsR i).coefficients j))).natAbs ^ 2)
  sOk && eOk && decide (normSq ≤ 1785)

/-- Soundness of `checkCandPrecomp` under `UniqueAtBall512`: any passing precomputed pair
recovers `s` identically! -/
theorem checkCandPrecomp_sound
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s e : Fin 2 → Negacyclic ℤ (2 ^ 8))
    (huniq : UniqueAtBall512 A s e)
    (sL sR : Fin 2 → Negacyclic ℤ (2 ^ 8))
    (hpass : checkCandPrecomp (MLWE.sample A s e) sL sR
      (A *ᵥ reduceVector 3329 sL) (A *ᵥ reduceVector 3329 sR) = true) :
    sL + sR = s := by
  set t := MLWE.sample A s e
  unfold checkCandPrecomp at hpass
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpass
  obtain ⟨⟨hsOk, heOk⟩, hnorm⟩ := hpass
  let s' : Fin 2 → Negacyclic ℤ (2 ^ 8) := sL + sR
  let e' : Fin 2 → Negacyclic ℤ (2 ^ 8) := fun i =>
    Negacyclic.ofCoefficients fun j =>
      center3329 ((t i).coefficients j -
        (((A *ᵥ reduceVector 3329 sL) i).coefficients j +
         ((A *ᵥ reduceVector 3329 sR) i).coefficients j))
  have hAs_sum : ∀ i j,
      ((A *ᵥ reduceVector 3329 s') i).coefficients j =
        ((A *ᵥ reduceVector 3329 sL) i).coefficients j +
        ((A *ᵥ reduceVector 3329 sR) i).coefficients j := by
    intro i j
    simp only [s', reduceVector_add, Matrix.mulVec_add, Pi.add_apply, map_add]
  have hsol : MLWE.IsSolution A t s' e' := by
    unfold MLWE.IsSolution MLWE.sample
    funext i
    apply Negacyclic.ext; intro j
    simp only [Pi.add_apply, map_add, hAs_sum, reduceVector, e',
      Negacyclic.coefficients_reduce, Negacyclic.coefficients_ofCoefficients, intCast_center3329]
    ring
  have hball : ballOk512 (2 ^ 8) (s', e') := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      have h := hsOk i j
      simp only [KEM.rows, s', Pi.add_apply, map_add]
      have h1 : |((sL i).coefficients j + (sR i).coefficients j)| =
          (((sL i).coefficients j + (sR i).coefficients j).natAbs : ℤ) := Int.abs_eq_natAbs _
      rw [h1]; exact_mod_cast h
    · intro i j
      have h := heOk i j
      simp only [KEM.rows, e', Negacyclic.coefficients_ofCoefficients]
      rw [Int.abs_eq_natAbs]; exact_mod_cast h
    · have hsq : ballSq512 (s', e') ≤ 1785 := by
        have heq : ballSq512 (s', e') =
            (((∑ i : Fin 2, ∑ j : Fin (2 ^ 8),
              ((sL i).coefficients j + (sR i).coefficients j).natAbs ^ 2) +
              (∑ i : Fin 2, ∑ j : Fin (2 ^ 8),
                (center3329 ((t i).coefficients j -
                  (((A *ᵥ reduceVector 3329 sL) i).coefficients j +
                   ((A *ᵥ reduceVector 3329 sR) i).coefficients j))).natAbs ^ 2) : ℕ) : ℤ) := by
          unfold ballSq512
          push_cast
          refine congrArg₂ (· + ·) ?_ ?_
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [KEM.rows, s', Pi.add_apply, map_add]
            exact (sq_abs _).symm
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [KEM.rows, e', Negacyclic.coefficients_ofCoefficients]
            exact (sq_abs _).symm
        rw [heq]; exact_mod_cast hnorm
      omega
  exact (huniq s' e' hsol hball).1

/-- Completeness of `checkCandPrecomp`: for any key satisfying `TypicalKeySE` and `|s|, |e| ≤ 3`,
ANY split `sL + sR = polys key.s` passes `checkCandPrecomp`! -/
theorem checkCandPrecomp_complete
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s e : Fin 2 → Negacyclic ℤ (2 ^ 8))
    (hs3 : ∀ i j, |(s i).coefficients j| ≤ 3)
    (he3 : ∀ i j, |(e i).coefficients j| ≤ 3)
    (hball : ballSq512 (s, e) ≤ 1785)
    (sL sR : Fin 2 → Negacyclic ℤ (2 ^ 8))
    (hsum : sL + sR = s) :
    checkCandPrecomp (MLWE.sample A s e) sL sR
      (A *ᵥ reduceVector 3329 sL) (A *ᵥ reduceVector 3329 sR) = true := by
  unfold checkCandPrecomp
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hs_coef : ∀ i j, (sL i).coefficients j + (sR i).coefficients j = (s i).coefficients j := by
    intro i j
    have h := congrArg (fun f : Fin 2 → Negacyclic ℤ (2 ^ 8) => (f i).coefficients j) hsum
    simpa [Pi.add_apply, map_add] using h
  have he_coef : ∀ i j,
      center3329 (((MLWE.sample A s e) i).coefficients j -
        (((A *ᵥ reduceVector 3329 sL) i).coefficients j +
         ((A *ᵥ reduceVector 3329 sR) i).coefficients j)) = (e i).coefficients j := by
    intro i j
    have hdiff : ((MLWE.sample A s e) i).coefficients j -
        (((A *ᵥ reduceVector 3329 sL) i).coefficients j +
         ((A *ᵥ reduceVector 3329 sR) i).coefficients j) = ((e i).coefficients j : ZMod 3329) := by
      have hAs : (A *ᵥ reduceVector 3329 s) i =
          (A *ᵥ reduceVector 3329 sL) i + (A *ᵥ reduceVector 3329 sR) i := by
        rw [← hsum, reduceVector_add, Matrix.mulVec_add, Pi.add_apply]
      unfold MLWE.sample
      simp only [Pi.add_apply, map_add, hAs, reduceVector, Negacyclic.coefficients_reduce]
      ring
    rw [hdiff]
    exact center3329_intCast ((he3 i j).trans (by norm_num))
  refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, ?_⟩
  · rw [hs_coef]; have h := hs3 i j; rw [Int.abs_eq_natAbs] at h; exact_mod_cast h
  · rw [he_coef]; have h := he3 i j; rw [Int.abs_eq_natAbs] at h; exact_mod_cast h
  · have hcast : (((∑ i : Fin 2, ∑ j : Fin (2 ^ 8),
        ((sL i).coefficients j + (sR i).coefficients j).natAbs ^ 2) +
        (∑ i : Fin 2, ∑ j : Fin (2 ^ 8),
          (center3329 (((MLWE.sample A s e) i).coefficients j -
            (((A *ᵥ reduceVector 3329 sL) i).coefficients j +
             ((A *ᵥ reduceVector 3329 sR) i).coefficients j))).natAbs ^ 2) : ℕ) : ℤ) =
        ballSq512 (s, e) := by
      unfold ballSq512
      push_cast
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hs_coef]; simp only [KEM.rows]; exact sq_abs _
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [he_coef]; simp only [KEM.rows]; exact sq_abs _
    omega

/-! ### Part 2: Exact 3-Level MitM Data Structures & Flat Cursor Specification -/

/-- An entry stored in `L1`, `tbl2`, and `tbl3`: a pair `(s, As)` where `As = A *ᵥ reduce s`.
In the compiled `Crypto.Lang` RAM program, this is stored flat as `1024` 64-bit words. -/
abbrev MitMEntry := (Fin 2 → Negacyclic ℤ (2 ^ 8)) × (Fin 2 → NegacyclicMod (2 ^ 8) 3329)

@[expose] noncomputable def makeEntry (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s : Fin 2 → Negacyclic ℤ (2 ^ 8)) : MitMEntry :=
  (s, A *ᵥ reduceVector 3329 s)

@[expose] noncomputable def addEntry (a b : MitMEntry) : MitMEntry :=
  (a.1 + b.1, a.2 + b.2)

lemma addEntry_makeEntry (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s1 s2 : Fin 2 → Negacyclic ℤ (2 ^ 8)) :
    addEntry (makeEntry A s1) (makeEntry A s2) = makeEntry A (s1 + s2) := by
  unfold addEntry makeEntry
  rw [reduceVector_add, Matrix.mulVec_add]

/-- Level-2 hash from precomputed `As` (`32` additions mod `3329`, zero matrix multiplication!). -/
@[expose] noncomputable def h2OfEntry (v : MitMEntry) (em : Fin 32 → ℤ) :
    Fin 2 → Fin 16 → ZMod 3329 :=
  fun i j =>
    (v.2 i).coefficients ⟨18 + j.1, by omega⟩ +
      ((if i = 0 then em ⟨j.1, by omega⟩ else em ⟨16 + j.1, by omega⟩ : ℤ) : ZMod 3329)

lemma h2OfEntry_makeEntry (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (u0 u1 : Fin 274 → ℤ) (em : Fin 32 → ℤ) :
    h2OfEntry (makeEntry A (sOfPair u0 u1)) em = h2Val A u0 u1 em := rfl

/-- Root projection (`coords [34..107]`) directly from precomputed `As`! -/
@[expose] noncomputable def projRootOfEntry (v : MitMEntry) : Fin 2 → Fin 74 → ZMod 3329 :=
  fun i j => (v.2 i).coefficients ⟨34 + j.1, by omega⟩

lemma projRootOfEntry_makeEntry (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s : Fin 2 → Negacyclic ℤ (2 ^ 8)) :
    projRootOfEntry (makeEntry A s) = projRoot A s := rfl

/-- Public target slices of `t`: `t34 t = t|_{[0..33]}` and `tRoot t = t|_{[34..107]}`. -/
@[expose] noncomputable def t34 (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329) :
    Fin 2 → Fin 34 → ZMod 3329 :=
  fun i j => (t i).coefficients ⟨j.1, by omega⟩

@[expose] noncomputable def tRoot (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329) :
    Fin 2 → Fin 74 → ZMod 3329 :=
  fun i j => (t i).coefficients ⟨34 + j.1, by omega⟩

lemma t34_sample (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s e : Fin 2 → Negacyclic ℤ (2 ^ 8)) :
    t34 (MLWE.sample A s e) = hFull A (vecHalf 0 s e) (vecHalf 1 s e) (vecEMid s e) := by
  funext i j
  rw [hFull, sOfPair_vecHalf, e34OfTriple_vecHalf]
  simp [t34, projH, matBlock, blockProj, MLWE.sample, reduceVector, map_add,
    Negacyclic.coefficients_reduce]

lemma tRoot_sample (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s e : Fin 2 → Negacyclic ℤ (2 ^ 8)) :
    tRoot (MLWE.sample A s e) = projRoot A s +
      fun i j => ((e i).coefficients ⟨34 + j.1, by omega⟩ : ZMod 3329) := by
  funext i j
  simp [tRoot, projRoot, matBlock, blockProj, MLWE.sample, reduceVector, map_add,
    Negacyclic.coefficients_reduce]

/-- Coordinatewise `bucket8` on a `Fin 2 → Fin 74 → ZMod 3329` vector. -/
@[expose] def bucket8Vec (v : Fin 2 → Fin 74 → ZMod 3329) : Fin 2 → Fin 74 → Fin 8 :=
  fun i j => bucket8 (v i j)

/-! #### Pass 0: `buildTbl1` -/

/-- `u ∈ leaf274` has a unique Level-1 left hash in `leaf274` under `A`. -/
@[expose] def tbl1Unique (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (u : Fin 274 → ℤ) : Prop :=
  ∀ u' ∈ leaf274, h1L A u' = h1L A u → u' = u

/-- Pass 0: populate single-slot direct-mapped `tbl1` over all `leaf274` in `leafAt` order. -/
@[expose] noncomputable def buildTbl1
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)) :
    (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ) :=
  Fin.foldl leaf274.card
    (fun tbl (t : Fin leaf274.card) =>
      let u := (leafAt 274 123 t.1).1
      Function.update tbl (h1L A u) (some u))
    (fun _ => none)

lemma buildTbl1_sound (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (k : Fin 2 → Fin 18 → ZMod 3329) (u : Fin 274 → ℤ)
    (h : buildTbl1 A k = some u) :
    u ∈ leaf274 ∧ h1L A u = k := by
  have hinv : ∀ (m : ℕ) (hm : m ≤ leaf274.card),
      let tbl := Fin.foldl m
        (fun tbl (t : Fin m) =>
          let u := (leafAt 274 123 t.1).1
          Function.update tbl (h1L A u) (some u))
        (fun _ => none)
      ∀ k u, tbl k = some u → u ∈ leaf274 ∧ h1L A u = k := by
    intro m hm
    induction m with
    | zero => dsimp only; rw [Fin.foldl_zero]; intro k u h0; cases h0
    | succ m ih =>
      rw [Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      intro k u h1
      by_cases hkeq : k = h1L A (leafAt 274 123 m).1
      · rw [hkeq, Function.update_self] at h1
        injection h1 with hu
        rw [← hu]
        exact ⟨((leafAt_bij 274 123).1 m (by rw [← leaf274]; omega)).1, hkeq.symm⟩
      · rw [Function.update_of_ne hkeq] at h1
        exact ih (by omega) k u h1
  exact hinv leaf274.card le_rfl k u h

lemma buildTbl1_complete (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    {u : Fin 274 → ℤ} (hu : u ∈ leaf274) (huniq : tbl1Unique A u) :
    buildTbl1 A (h1L A u) = some u := by
  obtain ⟨t0, ht0, hleaf⟩ := (leafAt_bij 274 123).2.1 u hu
  have hinv : ∀ (m : ℕ) (hm : m ≤ leaf274.card), t0 < m →
      (Fin.foldl m
        (fun tbl (t : Fin m) =>
          let v := (leafAt 274 123 t.1).1
          Function.update tbl (h1L A v) (some v))
        (fun _ => none)) (h1L A u) = some u := by
    intro m hm htm
    induction m with
    | zero => omega
    | succ m ih =>
      rw [Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      by_cases heqm : m = t0
      · subst heqm; rw [hleaf, Function.update_self]
      · have hne : h1L A u ≠ h1L A (leafAt 274 123 m).1 := by
          intro hheq
          have hv_mem := ((leafAt_bij 274 123).1 m (by rw [← leaf274]; omega)).1
          have hveq : (leafAt 274 123 m).1 = u := huniq _ hv_mem hheq.symm
          exact heqm ((leafAt_bij 274 123).2.2 m (by rw [← leaf274]; omega) t0 ht0 (hveq.trans hleaf.symm))
        rw [Function.update_of_ne hne]
        exact ih (by omega) (by omega)
  exact hinv leaf274.card le_rfl ht0

/-! #### Pass 1: `buildL1` -/

/-- Complete Finset of all `(u0, u1) ∈ leaf274 × leaf274` with `h1L A u0 + h1R A u1 = r1`. -/
@[expose] noncomputable def allL1
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (r1 : Fin 2 → Fin 18 → ZMod 3329) : Finset ((Fin 274 → ℤ) × (Fin 274 → ℤ)) :=
  (leaf274 ×ˢ leaf274).filter fun p => h1L A p.1 + h1R A p.2 = r1

/-- Pass 1 (pair view): enumerate `u1 ∈ leaf274` in `leafAt` order, probe `tbl1[r1 - h1R A u1]`,
cap at `paramCap1`. -/
@[expose] noncomputable def buildL1Pairs
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ))
    (r1 : Fin 2 → Fin 18 → ZMod 3329) : List ((Fin 274 → ℤ) × (Fin 274 → ℤ)) :=
  Fin.foldl leaf274.card
    (fun acc (t : Fin leaf274.card) =>
      let u1 := (leafAt 274 123 t.1).1
      match tbl1 (r1 - h1R A u1) with
      | none => acc
      | some u0 => if acc.length < paramCap1 then acc ++ [(u0, u1)] else acc)
    []

/-- Pass 1 (entry view): stores `(sOfPair u0 u1, A *ᵥ reduce sOfPair u0 u1)`. -/
@[expose] noncomputable def buildL1
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ))
    (r1 : Fin 2 → Fin 18 → ZMod 3329) : List MitMEntry :=
  (buildL1Pairs A tbl1 r1).map fun p => makeEntry A (sOfPair p.1 p.2)

lemma buildL1Pairs_spec (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (r1 : Fin 2 → Fin 18 → ZMod 3329) :
    (∀ p ∈ buildL1Pairs A (buildTbl1 A) r1, p ∈ allL1 A r1) ∧
    (buildL1Pairs A (buildTbl1 A) r1).Nodup ∧
    (buildL1Pairs A (buildTbl1 A) r1).length ≤ paramCap1 ∧
    ((allL1 A r1).card ≤ paramCap1 →
      ∀ u0 u1, (u0, u1) ∈ allL1 A r1 → tbl1Unique A u0 →
        (u0, u1) ∈ buildL1Pairs A (buildTbl1 A) r1) := by
  have hinv : ∀ (m : ℕ) (hm : m ≤ leaf274.card),
      let acc := Fin.foldl m
        (fun acc (t : Fin m) =>
          let u1 := (leafAt 274 123 t.1).1
          match buildTbl1 A (r1 - h1R A u1) with
          | none => acc
          | some u0 => if acc.length < paramCap1 then acc ++ [(u0, u1)] else acc)
        []
      (∀ p ∈ acc, p ∈ allL1 A r1 ∧ ∃ t < m, (leafAt 274 123 t).1 = p.2) ∧
      acc.Nodup ∧
      acc.length ≤ paramCap1 ∧
      ((allL1 A r1).card ≤ paramCap1 →
        ∀ t < m, ∀ u0, (u0, (leafAt 274 123 t).1) ∈ allL1 A r1 → tbl1Unique A u0 →
          (u0, (leafAt 274 123 t).1) ∈ acc) := by
    intro m hm
    induction m with
    | zero =>
      dsimp only; rw [Fin.foldl_zero]
      refine ⟨by simp, List.nodup_nil, Nat.zero_le _, fun _ t ht => by omega⟩
    | succ m ih =>
      rw [Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      obtain ⟨hmem, hnd, hlen, hcomp⟩ := ih (by omega)
      set acc := Fin.foldl m _ []
      set u1 := (leafAt 274 123 m).1
      have hu1_mem : u1 ∈ leaf274 := ((leafAt_bij 274 123).1 m (by rw [← leaf274]; omega)).1
      have hnot_in : ∀ u0, (u0, u1) ∉ acc := fun u0 hin => by
        obtain ⟨_, t, htm, htu⟩ := hmem (u0, u1) hin
        have := (leafAt_bij 274 123).2.2 t (by rw [← leaf274]; omega) m (by rw [← leaf274]; omega) htu
        omega
      cases htb : buildTbl1 A (r1 - h1R A u1) with
      | none =>
        refine ⟨fun p hp => let ⟨ha, t, ht, hu⟩ := hmem p hp; ⟨ha, t, by omega, hu⟩,
          hnd, hlen, fun hcap t ht u0 hall huniq => ?_⟩
        by_cases htm : t = m
        · subst htm
          obtain ⟨hu01, heq1⟩ := Finset.mem_filter.1 hall
          have hu0_mem : u0 ∈ leaf274 := (Finset.mem_product.1 hu01).1
          have hsub : r1 - h1R A u1 = h1L A u0 := eq_sub_of_add_eq heq1 |> Eq.symm
          rw [hsub, buildTbl1_complete A hu0_mem huniq] at htb
          cases htb
        · exact hcomp hcap t (by omega) u0 hall huniq
      | some u0 =>
        obtain ⟨hu0_mem, hh1⟩ := buildTbl1_sound A _ u0 htb
        have hp_all : (u0, u1) ∈ allL1 A r1 := by
          rw [allL1, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hu0_mem, hu1_mem⟩, by rw [hh1]; abel⟩
        have hlen_lt_of_cap : (allL1 A r1).card ≤ paramCap1 → acc.length < paramCap1 := by
          intro hcap
          have hsub : insert (u0, u1) acc.toFinset ⊆ allL1 A r1 := by
            intro p hp
            rcases Finset.mem_insert.1 hp with rfl | hp'
            · exact hp_all
            · exact (hmem p (List.mem_toFinset.1 hp')).1
          have hnot_f : (u0, u1) ∉ acc.toFinset := by simp [hnot_in u0]
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot_f, List.toFinset_card_of_nodup hnd] at hc
          omega
        split_ifs with hlt
        · refine ⟨fun p hp => ?_, ?_, by simp; omega, fun hcap t ht u0' hall huniq => ?_⟩
          · rcases List.mem_append.1 hp with hp1 | hp2
            · obtain ⟨ha, t, ht, hu⟩ := hmem p hp1; exact ⟨ha, t, by omega, hu⟩
            · rw [List.mem_singleton] at hp2; subst hp2; exact ⟨hp_all, m, by omega, rfl⟩
          · rw [List.nodup_append]
            exact ⟨hnd, List.nodup_singleton _, fun a ha b hb heq => by
              rw [List.mem_singleton] at hb; subst hb; subst heq; exact hnot_in u0 ha⟩
          · by_cases htm : t = m
            · subst htm
              obtain ⟨hu01, heq1⟩ := Finset.mem_filter.1 hall
              have hu0'_mem : u0' ∈ leaf274 := (Finset.mem_product.1 hu01).1
              have hsub : r1 - h1R A u1 = h1L A u0' := eq_sub_of_add_eq heq1 |> Eq.symm
              rw [hsub, buildTbl1_complete A hu0'_mem huniq] at htb
              injection htb with hu_eq
              subst hu_eq
              exact List.mem_append_right _ (List.mem_singleton_self _)
            · exact List.mem_append_left _ (hcomp hcap t (by omega) u0' hall huniq)
        · refine ⟨fun p hp => let ⟨ha, t, ht, hu⟩ := hmem p hp; ⟨ha, t, by omega, hu⟩,
            hnd, hlen, fun hcap => absurd (hlen_lt_of_cap hcap) hlt⟩
  obtain ⟨hmem, hnd, hlen, hcomp⟩ := hinv leaf274.card le_rfl
  refine ⟨fun p hp => (hmem p hp).1, hnd, hlen, fun hcap u0 u1 hall huniq => ?_⟩
  have hu1_mem : u1 ∈ leaf274 := (Finset.mem_product.1 (Finset.mem_filter.1 hall).1).2
  obtain ⟨t, ht, htu⟩ := (leafAt_bij 274 123).2.1 u1 hu1_mem
  rw [← htu] at hall ⊢
  exact hcomp hcap t ht u0 hall huniq

/-! #### Pass 2a: `buildTbl2` -/

/-- Complete Finset of all `(u0, u1, e1) ∈ allL1 A r1 × eLeaf32` hitting `b2`. -/
@[expose] noncomputable def allTbl2Bucket
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (r1 : Fin 2 → Fin 18 → ZMod 3329) (b2 : Fin 2 → Fin 16 → ZMod 3329) :
    Finset (((Fin 274 → ℤ) × (Fin 274 → ℤ)) × (Fin 32 → ℤ)) :=
  (allL1 A r1 ×ˢ eLeaf32).filter fun x => h2Val A x.1.1 x.1.2 x.2 = b2

/-- Pass 2a (exact list-pair table): insert every `(v1 ∈ L1_a, e1 ∈ eLeaf32)` into bucket `b2`,
capped at `paramK2`. -/
@[expose] noncomputable def buildTbl2Pairs
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (L1_a : List ((Fin 274 → ℤ) × (Fin 274 → ℤ))) :
    (Fin 2 → Fin 16 → ZMod 3329) → List (((Fin 274 → ℤ) × (Fin 274 → ℤ)) × (Fin 32 → ℤ)) :=
  L1_a.foldl (fun tbl p =>
    Fin.foldl eLeaf32.card (fun tbl' (t : Fin eLeaf32.card) =>
      let e1 := (leafAt 32 12 t.1).1
      let b2 := h2Val A p.1 p.2 e1
      let cur := tbl' b2
      if cur.length < paramK2 then Function.update tbl' b2 (cur ++ [(p, e1)]) else tbl') tbl)
    (fun _ => [])

/-- Entry view of `buildTbl2` (used by the RAM program: stores `makeEntry A (sOfPair p.1 p.2)`). -/
@[expose] noncomputable def buildTbl2
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (L1_a : List MitMEntry) :
    (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry :=
  L1_a.foldl (fun tbl v =>
    Fin.foldl eLeaf32.card (fun tbl' (t : Fin eLeaf32.card) =>
      let e1 := (leafAt 32 12 t.1).1
      let b2 := h2OfEntry v e1
      let cur := tbl' b2
      if cur.length < paramK2 then Function.update tbl' b2 (cur ++ [v]) else tbl') tbl)
    (fun _ => [])

/-- Entry-view `buildTbl2` is literally the pointwise `.map` of `buildTbl2Pairs`! -/
lemma buildTbl2_eq_map_pairs (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (L1_a : List ((Fin 274 → ℤ) × (Fin 274 → ℤ))) (b2 : Fin 2 → Fin 16 → ZMod 3329) :
    buildTbl2 A (L1_a.map fun p => makeEntry A (sOfPair p.1 p.2)) b2 =
      (buildTbl2Pairs A L1_a b2).map fun x => makeEntry A (sOfPair x.1.1 x.1.2) := by
  have hgen : ∀ (L : List ((Fin 274 → ℤ) × (Fin 274 → ℤ)))
      (t0 : (Fin 2 → Fin 16 → ZMod 3329) → List (((Fin 274 → ℤ) × (Fin 274 → ℤ)) × (Fin 32 → ℤ))),
      (L.map fun p => makeEntry A (sOfPair p.1 p.2)).foldl
        (fun tbl v => Fin.foldl eLeaf32.card (fun tbl' (t : Fin eLeaf32.card) =>
          let e1 := (leafAt 32 12 t.1).1
          let b := h2OfEntry v e1
          let cur := tbl' b
          if cur.length < paramK2 then Function.update tbl' b (cur ++ [v]) else tbl') tbl)
        (fun b => (t0 b).map fun x => makeEntry A (sOfPair x.1.1 x.1.2)) =
      fun b => (L.foldl (fun tbl p => Fin.foldl eLeaf32.card (fun tbl' (t : Fin eLeaf32.card) =>
          let e1 := (leafAt 32 12 t.1).1
          let b := h2Val A p.1 p.2 e1
          let cur := tbl' b
          if cur.length < paramK2 then Function.update tbl' b (cur ++ [(p, e1)]) else tbl') tbl)
        t0 b).map fun x => makeEntry A (sOfPair x.1.1 x.1.2) := by
    intro L
    induction L with
    | nil => intro t0; rfl
    | cons p ps ih =>
      intro t0
      simp only [List.map_cons, List.foldl_cons]
      have hinner : ∀ (m : ℕ) (hm : m ≤ eLeaf32.card)
          (s0 : (Fin 2 → Fin 16 → ZMod 3329) → List (((Fin 274 → ℤ) × (Fin 274 → ℤ)) × (Fin 32 → ℤ))),
          Fin.foldl m (fun tbl' (t : Fin m) =>
            let e1 := (leafAt 32 12 t.1).1
            let b := h2OfEntry (makeEntry A (sOfPair p.1 p.2)) e1
            let cur := tbl' b
            if cur.length < paramK2 then Function.update tbl' b (cur ++ [makeEntry A (sOfPair p.1 p.2)])
            else tbl')
            (fun b => (s0 b).map fun x => makeEntry A (sOfPair x.1.1 x.1.2)) =
          fun b => (Fin.foldl m (fun tbl' (t : Fin m) =>
            let e1 := (leafAt 32 12 t.1).1
            let b := h2Val A p.1 p.2 e1
            let cur := tbl' b
            if cur.length < paramK2 then Function.update tbl' b (cur ++ [(p, e1)]) else tbl')
            s0 b).map fun x => makeEntry A (sOfPair x.1.1 x.1.2) := by
        intro m hm
        induction m with
        | zero => intro s0; simp
        | succ m ihm =>
          intro s0
          rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
          dsimp only [Fin.val_castSucc, Fin.val_last]
          rw [ihm (by omega) s0]
          funext b
          rw [h2OfEntry_makeEntry]
          simp only [List.length_map]
          split_ifs with hlt
          · by_cases hbe : b = h2Val A p.1 p.2 (leafAt 32 12 m).1
            · subst hbe; simp
            · simp [Function.update_of_ne hbe]
          · rfl
      rw [hinner eLeaf32.card le_rfl t0]
      exact ih _
  exact congrFun (hgen L1_a (fun _ => [])) b2

/-- Soundness, Nodup, and overflow-free completeness of `buildTbl2Pairs`. -/
lemma buildTbl2Pairs_spec (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (r1 : Fin 2 → Fin 18 → ZMod 3329)
    (L1_a : List ((Fin 274 → ℤ) × (Fin 274 → ℤ)))
    (hL1_mem : ∀ p ∈ L1_a, p ∈ allL1 A r1) (hL1_nd : L1_a.Nodup) :
    (∀ b2 x, x ∈ buildTbl2Pairs A L1_a b2 → x ∈ allTbl2Bucket A r1 b2) ∧
    (∀ b2, (buildTbl2Pairs A L1_a b2).Nodup) ∧
    (∀ b2, (buildTbl2Pairs A L1_a b2).length ≤ paramK2) ∧
    (∀ b2, (allTbl2Bucket A r1 b2).card ≤ paramK2 →
      ∀ p ∈ L1_a, ∀ e1 ∈ eLeaf32, h2Val A p.1 p.2 e1 = b2 →
        (p, e1) ∈ buildTbl2Pairs A L1_a b2) := by
  -- Fold invariant over prefix L of L1_a
  have houter : ∀ (L : List ((Fin 274 → ℤ) × (Fin 274 → ℤ))),
      (∀ p ∈ L, p ∈ allL1 A r1) → L.Nodup →
      let tbl := buildTbl2Pairs A L
      (∀ b2 x, x ∈ tbl b2 → x ∈ allTbl2Bucket A r1 b2 ∧ x.1 ∈ L) ∧
      (∀ b2, (tbl b2).Nodup) ∧
      (∀ b2, (tbl b2).length ≤ paramK2) ∧
      (∀ b2, (allTbl2Bucket A r1 b2).card ≤ paramK2 →
        ∀ p ∈ L, ∀ e1 ∈ eLeaf32, h2Val A p.1 p.2 e1 = b2 → (p, e1) ∈ tbl b2) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ _
      simp [buildTbl2Pairs]
    | append_singleton L p ih =>
      intro hLm hLnd
      have hLm' : ∀ q ∈ L, q ∈ allL1 A r1 := fun q hq => hLm q (List.mem_append_left _ hq)
      have hLnd' : L.Nodup := (List.nodup_append.1 hLnd).1
      have hp_not : p ∉ L := fun hp =>
        (List.nodup_append.1 hLnd).2.2 p hp p (List.mem_singleton_self p) rfl
      have hp_all : p ∈ allL1 A r1 := hLm p (List.mem_append_right _ (List.mem_singleton_self p))
      obtain ⟨hmem0, hnd0, hlen0, hcomp0⟩ := ih hLm' hLnd'
      have hstep : ∀ (m : ℕ) (hm : m ≤ eLeaf32.card),
          let tbl := Fin.foldl m (fun tbl' (t : Fin m) =>
            let e1 := (leafAt 32 12 t.1).1
            let b := h2Val A p.1 p.2 e1
            let cur := tbl' b
            if cur.length < paramK2 then Function.update tbl' b (cur ++ [(p, e1)]) else tbl')
            (buildTbl2Pairs A L)
          (∀ b2 x, x ∈ tbl b2 → x ∈ allTbl2Bucket A r1 b2 ∧
            (x.1 ∈ L ∨ (x.1 = p ∧ ∃ t < m, (leafAt 32 12 t).1 = x.2))) ∧
          (∀ b2, (tbl b2).Nodup) ∧
          (∀ b2, (tbl b2).length ≤ paramK2) ∧
          (∀ b2, (allTbl2Bucket A r1 b2).card ≤ paramK2 →
            (∀ q ∈ L, ∀ e1 ∈ eLeaf32, h2Val A q.1 q.2 e1 = b2 → (q, e1) ∈ tbl b2) ∧
            (∀ t < m, h2Val A p.1 p.2 (leafAt 32 12 t).1 = b2 → (p, (leafAt 32 12 t).1) ∈ tbl b2)) := by
        intro m hm
        induction m with
        | zero =>
          dsimp only; rw [Fin.foldl_zero]
          refine ⟨fun b2 x hx => let ⟨h1, h2⟩ := hmem0 b2 x hx; ⟨h1, Or.inl h2⟩,
            hnd0, hlen0, fun b2 hcap => ⟨hcomp0 b2 hcap, fun t ht => by omega⟩⟩
        | succ m ihm =>
          rw [Fin.foldl_succ_last]
          dsimp only [Fin.val_castSucc, Fin.val_last]
          obtain ⟨hm1, hnd1, hlen1, hc1⟩ := ihm (by omega)
          set tbl := Fin.foldl m _ (buildTbl2Pairs A L)
          set e1 := (leafAt 32 12 m).1
          set b0 := h2Val A p.1 p.2 e1
          have he1_mem : e1 ∈ eLeaf32 := ((leafAt_bij 32 12).1 m (by rw [← eLeaf32]; omega)).1
          have hx_all : (p, e1) ∈ allTbl2Bucket A r1 b0 := by
            rw [allTbl2Bucket, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨hp_all, he1_mem⟩, rfl⟩
          have hx_not : (p, e1) ∉ tbl b0 := fun hin => by
            rcases (hm1 b0 (p, e1) hin).2 with hpL | ⟨_, t, htm, hte⟩
            · exact hp_not hpL
            · have := (leafAt_bij 32 12).2.2 t (by rw [← eLeaf32]; omega) m (by rw [← eLeaf32]; omega) hte
              omega
          have hlt_of_cap : (allTbl2Bucket A r1 b0).card ≤ paramK2 → (tbl b0).length < paramK2 := by
            intro hcap
            have hsub : insert (p, e1) (tbl b0).toFinset ⊆ allTbl2Bucket A r1 b0 := by
              intro x hx
              rcases Finset.mem_insert.1 hx with rfl | hx'
              · exact hx_all
              · exact (hm1 b0 x (List.mem_toFinset.1 hx')).1
            have hnf : (p, e1) ∉ (tbl b0).toFinset := by simp [hx_not]
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnf, List.toFinset_card_of_nodup (hnd1 b0)] at hc
            omega
          split_ifs with hlt
          · refine ⟨fun b2 x hx => ?_, fun b2 => ?_, fun b2 => ?_, fun b2 hcap => ?_⟩
            · by_cases hbe : b2 = b0
              · subst hbe; rw [Function.update_self] at hx
                rcases List.mem_append.1 hx with hx1 | hx2
                · obtain ⟨ha, h2⟩ := hm1 b0 x hx1
                  refine ⟨ha, h2.imp id fun ⟨heq, t, ht, htu⟩ => ⟨heq, t, by omega, htu⟩⟩
                · rw [List.mem_singleton] at hx2; subst hx2
                  exact ⟨hx_all, Or.inr ⟨rfl, m, by omega, rfl⟩⟩
              · rw [Function.update_of_ne hbe] at hx
                obtain ⟨ha, h2⟩ := hm1 b2 x hx
                exact ⟨ha, h2.imp id fun ⟨heq, t, ht, htu⟩ => ⟨heq, t, by omega, htu⟩⟩
            · by_cases hbe : b2 = b0
              · subst hbe; rw [Function.update_self, List.nodup_append]
                exact ⟨hnd1 b0, List.nodup_singleton _, fun a ha b hb heq => by
                  rw [List.mem_singleton] at hb; subst hb; subst heq; exact hx_not ha⟩
              · rw [Function.update_of_ne hbe]; exact hnd1 b2
            · by_cases hbe : b2 = b0
              · subst hbe; rw [Function.update_self]; simp; omega
              · rw [Function.update_of_ne hbe]; exact hlen1 b2
            · refine ⟨fun q hq e' he' hh => ?_, fun t ht hh => ?_⟩
              · have hin := (hc1 b2 hcap).1 q hq e' he' hh
                by_cases hbe : b2 = b0
                · subst hbe; rw [Function.update_self]; exact List.mem_append_left _ hin
                · rw [Function.update_of_ne hbe]; exact hin
              · by_cases htm : t = m
                · subst htm
                  have hbe : b2 = b0 := hh.symm
                  subst hbe; rw [Function.update_self]
                  exact List.mem_append_right _ (List.mem_singleton_self _)
                · have hin := (hc1 b2 hcap).2 t (by omega) hh
                  by_cases hbe : b2 = b0
                  · subst hbe; rw [Function.update_self]; exact List.mem_append_left _ hin
                  · rw [Function.update_of_ne hbe]; exact hin
          · refine ⟨fun b2 x hx => let ⟨ha, h2⟩ := hm1 b2 x hx;
              ⟨ha, h2.imp id fun ⟨heq, t, ht, htu⟩ => ⟨heq, t, by omega, htu⟩⟩,
              hnd1, hlen1, fun b2 hcap => ⟨(hc1 b2 hcap).1, fun t ht hh => ?_⟩⟩
            by_cases htm : t = m
            · subst htm
              have hbe : b2 = b0 := hh.symm
              subst hbe
              exact absurd (hlt_of_cap hcap) hlt
            · exact (hc1 b2 hcap).2 t (by omega) hh
      have hfold_eq : buildTbl2Pairs A (L ++ [p]) =
          Fin.foldl eLeaf32.card (fun tbl' (t : Fin eLeaf32.card) =>
            let e1 := (leafAt 32 12 t.1).1
            let b := h2Val A p.1 p.2 e1
            let cur := tbl' b
            if cur.length < paramK2 then Function.update tbl' b (cur ++ [(p, e1)]) else tbl')
            (buildTbl2Pairs A L) := by
        simp [buildTbl2Pairs]
      rw [hfold_eq]
      obtain ⟨hm, hnd, hlen, hc⟩ := hstep eLeaf32.card le_rfl
      refine ⟨fun b2 x hx => ?_, hnd, hlen, fun b2 hcap q hq e1 he1 hh => ?_⟩
      · obtain ⟨ha, h2⟩ := hm b2 x hx
        refine ⟨ha, ?_⟩
        rcases h2 with hL | ⟨rfl, _⟩
        · exact List.mem_append_left _ hL
        · exact List.mem_append_right _ (List.mem_singleton_self _)
      · rcases List.mem_append.1 hq with hqL | hqp
        · exact (hc b2 hcap).1 q hqL e1 he1 hh
        · rw [List.mem_singleton] at hqp; subst hqp
          obtain ⟨t, ht, hte⟩ := (leafAt_bij 32 12).2.1 e1 he1
          rw [← hte] at hh ⊢
          exact (hc b2 hcap).2 t ht hh
  obtain ⟨hm, hnd, hlen, hc⟩ := houter L1_a hL1_mem hL1_nd
  exact ⟨fun b2 x hx => (hm b2 x hx).1, hnd, hlen, hc⟩

/-! #### Pass 2b & 2c: Generic `paramCap2`-Tick Flat Cursor & Exact Equivalence to Triple Fold -/

/-- State of the `paramCap2`-tick flat cursor over `(i_v < L1_b.length, i_e < eLeaf32.card, j < bucket.length)`. -/
structure CursorState (α : Type*) where
  i_v : ℕ
  i_e : ℕ
  j : ℕ
  acc : α

/-- One tick of the flat cursor (`O(1)` lookup + at most 1 emission + at most 1 `nextLeaf 32 12`). -/
@[expose] noncomputable def flatCursorStep {α : Type*}
    (L1_b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (r2_target : Fin 2 → Fin 16 → ZMod 3329)
    (emit : MitMEntry → MitMEntry → α → α)
    (st : CursorState α) : CursorState α :=
  if hv : st.i_v < L1_b.length then
    let v2 := L1_b[st.i_v]
    let e2 := (leafAt 32 12 st.i_e).1
    let b2 := r2_target - h2OfEntry v2 e2
    let bucket := tbl2 b2
    if hj : st.j < bucket.length then
      ⟨st.i_v, st.i_e, st.j + 1, emit bucket[st.j] v2 st.acc⟩
    else if st.i_e + 1 < eLeaf32.card then
      ⟨st.i_v, st.i_e + 1, 0, st.acc⟩
    else
      ⟨st.i_v + 1, 0, 0, st.acc⟩
  else
    st

/-- Run `N` ticks of `flatCursorStep` from `(0, 0, 0, init)`. -/
@[expose] noncomputable def runFlatCursor {α : Type*}
    (N : ℕ) (L1_b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (r2_target : Fin 2 → Fin 16 → ZMod 3329)
    (emit : MitMEntry → MitMEntry → α → α)
    (init : α) : α :=
  (Nat.iterate (flatCursorStep L1_b tbl2 r2_target emit) N ⟨0, 0, 0, init⟩).acc

/-- Exact triple-nested fold visited by the flat cursor when it completes. -/
@[expose] noncomputable def tripleFold {α : Type*}
    (L1_b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (r2_target : Fin 2 → Fin 16 → ZMod 3329)
    (emit : MitMEntry → MitMEntry → α → α)
    (init : α) : α :=
  L1_b.foldl (fun acc v2 =>
    Fin.foldl eLeaf32.card (fun acc' (t : Fin eLeaf32.card) =>
      let e2 := (leafAt 32 12 t.1).1
      let bucket := tbl2 (r2_target - h2OfEntry v2 e2)
      bucket.foldl (fun a v1 => emit v1 v2 a) acc') acc) init

/-- Total number of emitted pairs in `tripleFold`. -/
@[expose] noncomputable def tripleEmitCount
    (L1_b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (r2_target : Fin 2 → Fin 16 → ZMod 3329) : ℕ :=
  (L1_b.map fun v2 =>
    ∑ t : Fin eLeaf32.card, (tbl2 (r2_target - h2OfEntry v2 (leafAt 32 12 t.1).1)).length).sum

/-- Helper: running `flatCursorStep` across one bucket `(i_v, i_e)` starting at `j = 0` for
`bucket.length + 1` ticks folds `emit` over `bucket` and advances `(i_v, i_e)` to the next leaf! -/
private lemma iterate_flatCursorStep_bucket {α : Type*}
    (L1_b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (r2_target : Fin 2 → Fin 16 → ZMod 3329)
    (emit : MitMEntry → MitMEntry → α → α)
    (i_v : ℕ) (hv : i_v < L1_b.length) (i_e : ℕ) (acc : α) :
    let v2 := L1_b[i_v]
    let bucket := tbl2 (r2_target - h2OfEntry v2 (leafAt 32 12 i_e).1)
    Nat.iterate (flatCursorStep L1_b tbl2 r2_target emit) (bucket.length + 1) ⟨i_v, i_e, 0, acc⟩ =
      if i_e + 1 < eLeaf32.card then
        ⟨i_v, i_e + 1, 0, bucket.foldl (fun a v1 => emit v1 v2 a) acc⟩
      else
        ⟨i_v + 1, 0, 0, bucket.foldl (fun a v1 => emit v1 v2 a) acc⟩ := by
  intro v2 bucket
  have hprefix : ∀ (k : ℕ) (hk : k ≤ bucket.length),
      Nat.iterate (flatCursorStep L1_b tbl2 r2_target emit) k ⟨i_v, i_e, 0, acc⟩ =
        ⟨i_v, i_e, k, (bucket.take k).foldl (fun a v1 => emit v1 v2 a) acc⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega)]
      unfold flatCursorStep
      simp only [hv, ↓reduceDIte]
      have hlt : k < bucket.length := by omega
      change (if hj : k < bucket.length then _ else _) = _
      simp only [hlt, ↓reduceDIte]
      have htake : bucket.take (k + 1) = bucket.take k ++ [bucket[k]] := List.take_succ_eq_append_getElem hlt
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [Function.iterate_succ_apply', hprefix bucket.length le_rfl, List.take_length]
  unfold flatCursorStep
  simp only [hv, ↓reduceDIte]
  change (if hj : bucket.length < bucket.length then _ else _) = _
  simp only [lt_irrefl, ↓reduceDIte]

/-- **Exact Flat-Cursor Completion Theorem**: whenever
`L1_b.length * eLeaf32.card + tripleEmitCount L1_b tbl2 r2_target ≤ N`,
`runFlatCursor N` equals `tripleFold` identically! -/
theorem runFlatCursor_eq_tripleFold {α : Type*}
    (N : ℕ) (L1_b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (r2_target : Fin 2 → Fin 16 → ZMod 3329)
    (emit : MitMEntry → MitMEntry → α → α) (init : α)
    (hN : L1_b.length * eLeaf32.card + tripleEmitCount L1_b tbl2 r2_target ≤ N) :
    runFlatCursor N L1_b tbl2 r2_target emit init =
      tripleFold L1_b tbl2 r2_target emit init := by
  have he_pos : 0 < eLeaf32.card := by rw [card_eLeaf32_eq]; decide
  -- For a single i_v < L1_b.length, iterating across all i_e ∈ [0..eLeaf32.card-1]
  have hrow : ∀ (i_v : ℕ) (hv : i_v < L1_b.length) (acc : α),
      let v2 := L1_b[i_v]
      let rowTicks := eLeaf32.card +
        ∑ t : Fin eLeaf32.card, (tbl2 (r2_target - h2OfEntry v2 (leafAt 32 12 t.1).1)).length
      Nat.iterate (flatCursorStep L1_b tbl2 r2_target emit) rowTicks ⟨i_v, 0, 0, acc⟩ =
        ⟨i_v + 1, 0, 0, Fin.foldl eLeaf32.card (fun acc' (t : Fin eLeaf32.card) =>
          (tbl2 (r2_target - h2OfEntry v2 (leafAt 32 12 t.1).1)).foldl
            (fun a v1 => emit v1 v2 a) acc') acc⟩ := by
    intro i_v hv acc v2
    have hsub : ∀ (m : ℕ) (hm : m ≤ eLeaf32.card),
        let ticks := m + ∑ t : Fin m, (tbl2 (r2_target - h2OfEntry v2 (leafAt 32 12 t.1).1)).length
        Nat.iterate (flatCursorStep L1_b tbl2 r2_target emit) ticks ⟨i_v, 0, 0, acc⟩ =
          if m < eLeaf32.card then
            ⟨i_v, m, 0, Fin.foldl m (fun acc' (t : Fin m) =>
              (tbl2 (r2_target - h2OfEntry v2 (leafAt 32 12 t.1).1)).foldl
                (fun a v1 => emit v1 v2 a) acc') acc⟩
          else
            ⟨i_v + 1, 0, 0, Fin.foldl m (fun acc' (t : Fin m) =>
              (tbl2 (r2_target - h2OfEntry v2 (leafAt 32 12 t.1).1)).foldl
                (fun a v1 => emit v1 v2 a) acc') acc⟩ := by
      intro m hm
      induction m with
      | zero => simp [he_pos]
      | succ m ih =>
        dsimp only
        have hm_lt : m < eLeaf32.card := by omega
        have hprev := ih (by omega)
        simp only [hm_lt, ↓reduceIte] at hprev
        have hticks : (m + 1) + ∑ t : Fin (m + 1),
            (tbl2 (r2_target - h2OfEntry v2 (leafAt 32 12 t.1).1)).length =
            ((tbl2 (r2_target - h2OfEntry v2 (leafAt 32 12 m).1)).length + 1) +
            (m + ∑ t : Fin m, (tbl2 (r2_target - h2OfEntry v2 (leafAt 32 12 t.1).1)).length) := by
          rw [Fin.sum_univ_castSucc]; simp; ring
        rw [hticks, Function.iterate_add_apply, hprev,
          iterate_flatCursorStep_bucket L1_b tbl2 r2_target emit i_v hv m,
          Fin.foldl_succ_last]
        dsimp only [Fin.val_castSucc, Fin.val_last]
    have hfull := hsub eLeaf32.card le_rfl
    simp only [lt_irrefl, ↓reduceIte] at hfull
    exact hfull
  -- Induction over i_v ∈ [0..L1_b.length]
  have hall : ∀ (k : ℕ) (hk : k ≤ L1_b.length),
      let ticks := k * eLeaf32.card +
        ((L1_b.take k).map fun v2 =>
          ∑ t : Fin eLeaf32.card, (tbl2 (r2_target - h2OfEntry v2 (leafAt 32 12 t.1).1)).length).sum
      Nat.iterate (flatCursorStep L1_b tbl2 r2_target emit) ticks ⟨0, 0, 0, init⟩ =
        ⟨k, 0, 0, (L1_b.take k).foldl (fun acc v2 =>
          Fin.foldl eLeaf32.card (fun acc' (t : Fin eLeaf32.card) =>
            (tbl2 (r2_target - h2OfEntry v2 (leafAt 32 12 t.1).1)).foldl
              (fun a v1 => emit v1 v2 a) acc') acc) init⟩ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      dsimp only
      have hk_lt : k < L1_b.length := by omega
      have htake : L1_b.take (k + 1) = L1_b.take k ++ [L1_b[k]] := List.take_succ_eq_append_getElem hk_lt
      have hticks : (k + 1) * eLeaf32.card +
          ((L1_b.take (k + 1)).map fun v2 =>
            ∑ t : Fin eLeaf32.card, (tbl2 (r2_target - h2OfEntry v2 (leafAt 32 12 t.1).1)).length).sum =
          (eLeaf32.card +
            ∑ t : Fin eLeaf32.card, (tbl2 (r2_target - h2OfEntry L1_b[k] (leafAt 32 12 t.1).1)).length) +
          (k * eLeaf32.card +
            ((L1_b.take k).map fun v2 =>
              ∑ t : Fin eLeaf32.card, (tbl2 (r2_target - h2OfEntry v2 (leafAt 32 12 t.1).1)).length).sum) := by
        rw [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]; ring
      rw [hticks, Function.iterate_add_apply, ih (by omega), hrow k hk_lt, htake,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hdone := hall L1_b.length le_rfl
  rw [List.take_length] at hdone
  -- Extra ticks after i_v = L1_b.length are no-ops!
  have hnoop : ∀ (d : ℕ) (acc : α),
      Nat.iterate (flatCursorStep L1_b tbl2 r2_target emit) d ⟨L1_b.length, 0, 0, acc⟩ =
        ⟨L1_b.length, 0, 0, acc⟩ := by
    intro d acc
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold flatCursorStep; simp
  set T := L1_b.length * eLeaf32.card + tripleEmitCount L1_b tbl2 r2_target
  have hN_eq : N = (N - T) + T := by omega
  unfold runFlatCursor tripleFold
  rw [hN_eq, Function.iterate_add_apply]
  change (Nat.iterate (flatCursorStep L1_b tbl2 r2_target emit) (N - T)
    (Nat.iterate (flatCursorStep L1_b tbl2 r2_target emit) T ⟨0, 0, 0, init⟩)).acc = _
  dsimp only [T, tripleEmitCount]
  rw [hdone, hnoop]

/-- Unconditional invariant preservation for `runFlatCursor` (even if `N` truncates early!):
if `P init` and `emit` preserves `P` for every `(v1 ∈ tbl2[r2 - h2(v2, e2)], v2 ∈ L1_b)`, then
`P (runFlatCursor N ... init)` holds! -/
lemma runFlatCursor_invariant {α : Type*}
    (P : α → Prop)
    (N : ℕ) (L1_b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (r2_target : Fin 2 → Fin 16 → ZMod 3329)
    (emit : MitMEntry → MitMEntry → α → α) (init : α)
    (hinit : P init)
    (hstep : ∀ v2 ∈ L1_b, ∀ e2 ∈ eLeaf32, ∀ v1 ∈ tbl2 (r2_target - h2OfEntry v2 e2),
      ∀ a, P a → P (emit v1 v2 a)) :
    P (runFlatCursor N L1_b tbl2 r2_target emit init) := by
  have hinv : ∀ k,
      let st := Nat.iterate (flatCursorStep L1_b tbl2 r2_target emit) k ⟨0, 0, 0, init⟩
      st.i_e < eLeaf32.card ∧ P st.acc := by
    intro k
    have he_pos : 0 < eLeaf32.card := by rw [card_eLeaf32_eq]; decide
    induction k with
    | zero => exact ⟨he_pos, hinit⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hie, hPa⟩ := ih
      set st := Nat.iterate (flatCursorStep L1_b tbl2 r2_target emit) k ⟨0, 0, 0, init⟩
      unfold flatCursorStep
      by_cases hv : st.i_v < L1_b.length
      · simp only [hv, ↓reduceDIte]
        by_cases hj : st.j < (tbl2 (r2_target - h2OfEntry L1_b[st.i_v] (leafAt 32 12 st.i_e).1)).length
        · simp only [hj, ↓reduceDIte]
          exact ⟨hie, hstep L1_b[st.i_v] (List.getElem_mem hv)
            (leafAt 32 12 st.i_e).1 ((leafAt_bij 32 12).1 st.i_e (by rw [← eLeaf32]; exact hie)).1
            _ (List.getElem_mem hj) st.acc hPa⟩
        · simp only [hj, ↓reduceDIte]
          by_cases hnext : st.i_e + 1 < eLeaf32.card
          · simp only [hnext, ↓reduceIte]; exact ⟨trivial, hPa⟩
          · simp only [hnext, ↓reduceIte]; exact ⟨he_pos, hPa⟩
      · simp only [hv, ↓reduceDIte]; exact ⟨hie, hPa⟩
  exact (hinv N).2

/-! #### Full Outer Trial (`oneOuterTrial` & `oneOuterTrialWords`) -/

/-- Coins for one outer trial (in `ZMod 3329`, matching `18648` 64-bit coin words mod `3329`). -/
structure OuterCoins where
  r_root : Fin 2 → Fin 34 → ZMod 3329
  δ : Fin 2 → Fin 74 → ZMod 3329
  r1_L : Fin paramT1 → Fin 2 → Fin 18 → ZMod 3329
  r1_R : Fin paramT1 → Fin 2 → Fin 18 → ZMod 3329

/-- Left-side `tbl3` update emitted by the flat cursor: append `addEntry v1 v2` to
`tbl3[bucket8Vec (projRoot + δ)]` if length `< paramK3`. -/
@[expose] noncomputable def emitLeftTbl3
    (δ : Fin 2 → Fin 74 → ZMod 3329)
    (v1 v2 : MitMEntry)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry) :
    (Fin 2 → Fin 74 → Fin 8) → List MitMEntry :=
  let cand := addEntry v1 v2
  let b3 := bucket8Vec (projRootOfEntry cand + δ)
  let cur := tbl3 b3
  if cur.length < paramK3 then Function.update tbl3 b3 (cur ++ [cand]) else tbl3

/-- Right-side probe emitted by the flat cursor: scan `tbl3[bucket8Vec (tRoot t - projRoot + δ)]`,
checking `checkCandPrecomp` and recording the first valid `secretWordsOf (candL.1 + candR.1)`. -/
@[expose] noncomputable def emitRightProbe
    (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329)
    (δ : Fin 2 → Fin 74 → ZMod 3329)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry)
    (v1 v2 : MitMEntry)
    (found : Option (Fin (2 * 256) → Crypto.Word)) :
    Option (Fin (2 * 256) → Crypto.Word) :=
  let candR := addEntry v1 v2
  let b3 := bucket8Vec (tRoot t - projRootOfEntry candR + δ)
  (tbl3 b3).foldl (fun acc candL =>
    match acc with
    | some w => some w
    | none =>
      if checkCandPrecomp t candL.1 candR.1 candL.2 candR.2 then
        some (secretWordsOf (candL.1 + candR.1))
      else none) found

/-- Exact deterministic specification of ONE outer trial (taking `A`, prebuilt `tbl1`, `t`, and `coins`). -/
@[expose] noncomputable def oneOuterTrial
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ))
    (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329)
    (coins : OuterCoins) : Option (Fin (2 * 256) → Crypto.Word) :=
  let tbl3 := Fin.foldl paramT1 (fun tbl3_cur (tL : Fin paramT1) =>
    let r1_a := coins.r1_L tL
    let r1_b := splitR1 coins.r_root - r1_a
    let L1_a := buildL1 A tbl1 r1_a
    let L1_b := buildL1 A tbl1 r1_b
    let tbl2 := buildTbl2 A L1_a
    runFlatCursor paramCap2 L1_b tbl2 (splitR2 coins.r_root) (emitLeftTbl3 coins.δ) tbl3_cur)
    (fun _ => [])
  let r_right := t34 t - coins.r_root
  Fin.foldl paramT1 (fun found (tR : Fin paramT1) =>
    let r1_a := coins.r1_R tR
    let r1_b := splitR1 r_right - r1_a
    let L1_a := buildL1 A tbl1 r1_a
    let L1_b := buildL1 A tbl1 r1_b
    let tbl2 := buildTbl2 A L1_a
    runFlatCursor paramCap2 L1_b tbl2 (splitR2 r_right) (emitRightProbe t coins.δ tbl3) found)
    none

/-- Total number of `ZMod 3329` coins consumed per outer trial (`68 + 148 + 256*36 + 256*36 = 18648`). -/
@[expose] def outerCoinCount : ℕ := 18648

/-- Bijection between `Fin 18648 → ZMod 3329` and `OuterCoins`. -/
@[expose] def outerCoinsOfVec (v : Fin outerCoinCount → ZMod 3329) : OuterCoins where
  r_root i j := v ⟨i.1 * 34 + j.1, by dsimp [outerCoinCount]; omega⟩
  δ i j := v ⟨68 + i.1 * 74 + j.1, by dsimp [outerCoinCount]; omega⟩
  r1_L t i j := v ⟨216 + t.1 * 36 + i.1 * 18 + j.1, by have := t.2; have := i.2; have := j.2; dsimp [outerCoinCount, paramT1] at *; omega⟩
  r1_R t i j := v ⟨9432 + t.1 * 36 + i.1 * 18 + j.1, by have := t.2; have := i.2; have := j.2; dsimp [outerCoinCount, paramT1] at *; omega⟩

@[expose] def vecOfOuterCoins (c : OuterCoins) : Fin outerCoinCount → ZMod 3329 := fun k =>
  if h1 : k.1 < 68 then
    c.r_root ⟨k.1 / 34, by omega⟩ ⟨k.1 % 34, by omega⟩
  else if h2 : k.1 < 216 then
    c.δ ⟨(k.1 - 68) / 74, by omega⟩ ⟨(k.1 - 68) % 74, by omega⟩
  else if h3 : k.1 < 9432 then
    c.r1_L ⟨(k.1 - 216) / 36, by dsimp [paramT1]; omega⟩
      ⟨((k.1 - 216) % 36) / 18, by omega⟩ ⟨((k.1 - 216) % 36) % 18, by omega⟩
  else
    c.r1_R ⟨(k.1 - 9432) / 36, by have := k.2; dsimp [outerCoinCount, paramT1] at *; omega⟩
      ⟨((k.1 - 9432) % 36) / 18, by omega⟩ ⟨((k.1 - 9432) % 36) % 18, by omega⟩

@[expose] def outerCoinsEquiv : (Fin outerCoinCount → ZMod 3329) ≃ OuterCoins where
  toFun := outerCoinsOfVec
  invFun := vecOfOuterCoins
  left_inv v := by
    funext k
    unfold vecOfOuterCoins outerCoinsOfVec
    split_ifs with h1 h2 h3
    · exact congrArg v (Fin.ext (by dsimp; omega))
    · exact congrArg v (Fin.ext (by dsimp; omega))
    · exact congrArg v (Fin.ext (by dsimp; omega))
    · exact congrArg v (Fin.ext (by dsimp; omega))
  right_inv c := by
    rcases c with ⟨rr, dd, rL, rR⟩
    unfold outerCoinsOfVec vecOfOuterCoins
    congr 1
    · funext i j
      simp only [show i.1 * 34 + j.1 < 68 by omega, ↓reduceDIte]
      have h1 : (⟨(i.1 * 34 + j.1) / 34, by omega⟩ : Fin 2) = i := Fin.ext (by dsimp; omega)
      have h2 : (⟨(i.1 * 34 + j.1) % 34, by omega⟩ : Fin 34) = j := Fin.ext (by dsimp; omega)
      rw [h1, h2]
    · funext i j
      simp only [show ¬(68 + i.1 * 74 + j.1 < 68) by omega,
        show 68 + i.1 * 74 + j.1 < 216 by omega, ↓reduceDIte]
      have h1 : (⟨(68 + i.1 * 74 + j.1 - 68) / 74, by omega⟩ : Fin 2) = i := Fin.ext (by dsimp; omega)
      have h2 : (⟨(68 + i.1 * 74 + j.1 - 68) % 74, by omega⟩ : Fin 74) = j := Fin.ext (by dsimp; omega)
      rw [h1, h2]
    · funext t i j
      have ht := t.2; dsimp [paramT1] at ht
      simp only [show ¬(216 + t.1 * 36 + i.1 * 18 + j.1 < 68) by omega,
        show ¬(216 + t.1 * 36 + i.1 * 18 + j.1 < 216) by omega,
        show 216 + t.1 * 36 + i.1 * 18 + j.1 < 9432 by omega, ↓reduceDIte]
      have h1 : (⟨(216 + t.1 * 36 + i.1 * 18 + j.1 - 216) / 36, by dsimp [paramT1]; omega⟩ : Fin paramT1) = t :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨((216 + t.1 * 36 + i.1 * 18 + j.1 - 216) % 36) / 18, by omega⟩ : Fin 2) = i :=
        Fin.ext (by dsimp; omega)
      have h3 : (⟨((216 + t.1 * 36 + i.1 * 18 + j.1 - 216) % 36) % 18, by omega⟩ : Fin 18) = j :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2, h3]
    · funext t i j
      have ht := t.2; dsimp [paramT1] at ht
      simp only [show ¬(9432 + t.1 * 36 + i.1 * 18 + j.1 < 68) by omega,
        show ¬(9432 + t.1 * 36 + i.1 * 18 + j.1 < 216) by omega,
        show ¬(9432 + t.1 * 36 + i.1 * 18 + j.1 < 9432) by omega, ↓reduceDIte]
      have h1 : (⟨(9432 + t.1 * 36 + i.1 * 18 + j.1 - 9432) / 36, by dsimp [paramT1]; omega⟩ : Fin paramT1) = t :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨((9432 + t.1 * 36 + i.1 * 18 + j.1 - 9432) % 36) / 18, by omega⟩ : Fin 2) = i :=
        Fin.ext (by dsimp; omega)
      have h3 : (⟨((9432 + t.1 * 36 + i.1 * 18 + j.1 - 9432) % 36) % 18, by omega⟩ : Fin 18) = j :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2, h3]

/-- Word-drawn outer trial wrapper: reduces `18648` 64-bit words mod `3329` and runs `oneOuterTrial`. -/
@[expose] noncomputable def oneOuterTrialWords
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ))
    (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329)
    (w : Fin outerCoinCount → Crypto.Word) : Option (Fin (2 * 256) → Crypto.Word) :=
  oneOuterTrial A tbl1 t (outerCoinsOfVec fun k => ((w k).toNat : ZMod 3329))

/-! ### Part 3: Unconditional Soundness & Witness Completeness of `oneOuterTrial` -/

/-- **Unconditional Soundness**: on any `UniqueAtBall512 A s e`, whenever `oneOuterTrial` returns
`some w`, `w = secretWordsOf s`! -/
theorem oneOuterTrial_sound
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s e : Fin 2 → Negacyclic ℤ (2 ^ 8))
    (huniq : UniqueAtBall512 A s e)
    (coins : OuterCoins) (w : Fin (2 * 256) → Crypto.Word)
    (hsome : oneOuterTrial A (buildTbl1 A) (MLWE.sample A s e) coins = some w) :
    w = secretWordsOf s := by
  set tbl1 := buildTbl1 A
  set t : Fin 2 → NegacyclicMod (2 ^ 8) 3329 := MLWE.sample A s e
  have hL1_entry : ∀ r1 v, v ∈ buildL1 A tbl1 r1 → v.2 = A *ᵥ reduceVector 3329 v.1 := by
    intro r1 v hv
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hv
    rfl
  have htbl2_entry : ∀ r1 b2 v, v ∈ buildTbl2 A (buildL1 A tbl1 r1) b2 →
      v.2 = A *ᵥ reduceVector 3329 v.1 := by
    intro r1 b2 v hv
    rw [buildL1, buildTbl2_eq_map_pairs] at hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hv
    rfl
  have htbl3_inv : ∀ (m : ℕ) (hm : m ≤ paramT1),
      let tbl3 := Fin.foldl m (fun tbl3_cur (tL : Fin m) =>
        let r1_a := coins.r1_L ⟨tL.1, by omega⟩
        let r1_b := splitR1 coins.r_root - r1_a
        let L1_a := buildL1 A tbl1 r1_a
        let L1_b := buildL1 A tbl1 r1_b
        let tbl2 := buildTbl2 A L1_a
        runFlatCursor paramCap2 L1_b tbl2 (splitR2 coins.r_root) (emitLeftTbl3 coins.δ) tbl3_cur)
        (fun _ => [])
      ∀ b3 v, v ∈ tbl3 b3 → v.2 = A *ᵥ reduceVector 3329 v.1 := by
    intro m hm
    induction m with
    | zero => dsimp only; rw [Fin.foldl_zero]; intro b3 v hv; cases hv
    | succ m ih =>
      rw [Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      refine runFlatCursor_invariant
        (fun (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry) =>
          ∀ b3 v, v ∈ tbl3 b3 → v.2 = A *ᵥ reduceVector 3329 v.1)
        paramCap2 _ _ _ _ _ (ih (by omega)) ?_
      intro v2 hv2 e2 _ v1 hv1 tbl3 hP b3 v hv
      unfold emitLeftTbl3 at hv
      split_ifs at hv with hlt
      · by_cases hbe : b3 = bucket8Vec (projRootOfEntry (addEntry v1 v2) + coins.δ)
        · subst hbe; rw [Function.update_self] at hv
          rcases List.mem_append.1 hv with hv' | hvs
          · exact hP _ v hv'
          · rw [List.mem_singleton] at hvs; subst hvs
            have h1 := htbl2_entry _ _ v1 hv1
            have h2 := hL1_entry _ v2 hv2
            unfold addEntry; dsimp only
            rw [h1, h2, reduceVector_add, Matrix.mulVec_add]
        · rw [Function.update_of_ne hbe] at hv
          exact hP b3 v hv
      · exact hP b3 v hv
  have htbl3 := htbl3_inv paramT1 le_rfl
  set tbl3 := Fin.foldl paramT1 (fun tbl3_cur (tL : Fin paramT1) =>
    let r1_a := coins.r1_L tL
    let r1_b := splitR1 coins.r_root - r1_a
    let L1_a := buildL1 A tbl1 r1_a
    let L1_b := buildL1 A tbl1 r1_b
    let tbl2 := buildTbl2 A L1_a
    runFlatCursor paramCap2 L1_b tbl2 (splitR2 coins.r_root) (emitLeftTbl3 coins.δ) tbl3_cur)
    (fun _ => [])
  have hright_inv : ∀ (m : ℕ) (hm : m ≤ paramT1),
      let found := Fin.foldl m (fun found (tR : Fin m) =>
        let r1_a := coins.r1_R ⟨tR.1, by omega⟩
        let r1_b := splitR1 (t34 t - coins.r_root) - r1_a
        let L1_a := buildL1 A tbl1 r1_a
        let L1_b := buildL1 A tbl1 r1_b
        let tbl2 := buildTbl2 A L1_a
        runFlatCursor paramCap2 L1_b tbl2 (splitR2 (t34 t - coins.r_root))
          (emitRightProbe t coins.δ tbl3) found) none
      ∀ w', found = some w' → w' = secretWordsOf s := by
    intro m hm
    induction m with
    | zero => dsimp only; rw [Fin.foldl_zero]; intro w' h0; cases h0
    | succ m ih =>
      rw [Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      refine runFlatCursor_invariant
        (fun f => ∀ w', f = some w' → w' = secretWordsOf s)
        paramCap2 _ _ _ _ _ (ih (by omega)) ?_
      intro v2 hv2 e2 _ v1 hv1 acc hacc
      have hvR : (addEntry v1 v2).2 = A *ᵥ reduceVector 3329 (addEntry v1 v2).1 := by
        have h1 := htbl2_entry _ _ v1 hv1
        have h2 := hL1_entry _ v2 hv2
        unfold addEntry; dsimp only
        rw [h1, h2, reduceVector_add, Matrix.mulVec_add]
      unfold emitRightProbe
      set candR := addEntry v1 v2
      set b3 := bucket8Vec (tRoot t - projRootOfEntry candR + coins.δ)
      have hfold_ok : ∀ (L : List MitMEntry),
          (∀ candL ∈ L, candL.2 = A *ᵥ reduceVector 3329 candL.1) →
          ∀ a, (∀ w', a = some w' → w' = secretWordsOf s) →
          ∀ w', L.foldl (fun acc candL =>
            match acc with
            | some w => some w
            | none => if checkCandPrecomp t candL.1 candR.1 candL.2 candR.2
                then some (secretWordsOf (candL.1 + candR.1)) else none) a = some w' →
            w' = secretWordsOf s := by
        intro L
        induction L with
        | nil => intro _ a ha w' hw; exact ha w' hw
        | cons candL Ls ihL =>
          intro hL a ha w' hw
          simp only [List.foldl_cons] at hw
          refine ihL (fun x hx => hL x (List.mem_cons_of_mem _ hx)) _ ?_ w' hw
          intro w'' hw''
          cases a with
          | some w0 => exact ha w'' hw''
          | none =>
            split_ifs at hw'' with hchk
            · have hw_eq := Option.some.inj hw''
              rw [← hw_eq]
              have hL2 := hL candL (List.mem_cons.2 (Or.inl rfl))
              rw [hL2, hvR] at hchk
              rw [checkCandPrecomp_sound A s e huniq candL.1 candR.1 hchk]
      exact hfold_ok (tbl3 b3) (fun c hc => htbl3 b3 c hc) acc hacc
  exact hright_inv paramT1 le_rfl w hsome

/-- Complete Finset of all Level-2 6-tuples `(u0_1, u1_1, u0_2, u1_2, e1, e2)` hitting
`r_full` with first-half hash `r1_a` (and second-half hash `splitR1 r_full - r1_a`). -/
@[expose] noncomputable def allL2Tuples
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (r_full : Fin 2 → Fin 34 → ZMod 3329)
    (r1_a : Fin 2 → Fin 18 → ZMod 3329) :
    Finset (((Fin 274 → ℤ) × (Fin 274 → ℤ)) × ((Fin 274 → ℤ) × (Fin 274 → ℤ)) ×
            (Fin 32 → ℤ) × (Fin 32 → ℤ)) :=
  (allL1 A r1_a ×ˢ allL1 A (splitR1 r_full - r1_a) ×ˢ eLeaf32 ×ˢ eLeaf32).filter fun x =>
    h2Val A x.1.1 x.1.2 x.2.2.1 + h2Val A x.2.1.1 x.2.1.2 x.2.2.2 = splitR2 r_full

/-- `tripleEmitCount` is ALWAYS bounded by `(allL2Tuples A r_full r1_a).card`! -/
lemma tripleEmitCount_le_allL2Tuples
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (r_full : Fin 2 → Fin 34 → ZMod 3329)
    (r1_a : Fin 2 → Fin 18 → ZMod 3329) :
    tripleEmitCount
      (buildL1 A (buildTbl1 A) (splitR1 r_full - r1_a))
      (buildTbl2 A (buildL1 A (buildTbl1 A) r1_a))
      (splitR2 r_full) ≤ (allL2Tuples A r_full r1_a).card := by
  set tbl1 := buildTbl1 A
  set L1a_p := buildL1Pairs A tbl1 r1_a
  set L1b_p := buildL1Pairs A tbl1 (splitR1 r_full - r1_a)
  obtain ⟨hLa_mem, hLa_nd, _, _⟩ := buildL1Pairs_spec A r1_a
  obtain ⟨hLb_mem, hLb_nd, _, _⟩ := buildL1Pairs_spec A (splitR1 r_full - r1_a)
  obtain ⟨ht2_mem, ht2_nd, _, _⟩ := buildTbl2Pairs_spec A r1_a L1a_p hLa_mem hLa_nd
  unfold tripleEmitCount buildL1
  rw [List.map_map]
  have hlist_sum_toFinset : ∀ {α : Type} [DecidableEq α] (L : List α) (f : α → ℕ),
      L.Nodup → (L.map f).sum = ∑ x ∈ L.toFinset, f x := by
    intro α _ L f
    induction L with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.1 hnd
      have hnot' : x ∉ xs.toFinset := by simpa using hnot
      rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot', ih hnd']
  have hsum_eq : (L1b_p.map fun p2 =>
      ∑ t : Fin eLeaf32.card,
        (buildTbl2 A (L1a_p.map fun p => makeEntry A (sOfPair p.1 p.2))
          (splitR2 r_full - h2OfEntry (makeEntry A (sOfPair p2.1 p2.2)) (leafAt 32 12 t.1).1)).length).sum =
      ∑ p2 ∈ L1b_p.toFinset, ∑ t : Fin eLeaf32.card,
        (buildTbl2Pairs A L1a_p (splitR2 r_full - h2Val A p2.1 p2.2 (leafAt 32 12 t.1).1)).length := by
    rw [hlist_sum_toFinset _ _ hLb_nd]
    refine Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun t _ => ?_
    rw [buildTbl2_eq_map_pairs, List.length_map, h2OfEntry_makeEntry]
  change (L1b_p.map _).sum ≤ _
  dsimp only [Function.comp_def]
  rw [hsum_eq]
  -- Each (p2, t, (p1, e1)) injects into allL2Tuples A r_full r1_a!
  have hcard_le : ∀ p2 ∈ L1b_p.toFinset, ∀ t : Fin eLeaf32.card,
      (buildTbl2Pairs A L1a_p (splitR2 r_full - h2Val A p2.1 p2.2 (leafAt 32 12 t.1).1)).length =
      ((buildTbl2Pairs A L1a_p (splitR2 r_full - h2Val A p2.1 p2.2 (leafAt 32 12 t.1).1)).toFinset.image
        fun x => (x.1, p2, x.2, (leafAt 32 12 t.1).1)).card := by
    intro p2 _ t
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup (ht2_nd _)]
    intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 hxy.2.2.1
  calc ∑ p2 ∈ L1b_p.toFinset, ∑ t : Fin eLeaf32.card,
        (buildTbl2Pairs A L1a_p (splitR2 r_full - h2Val A p2.1 p2.2 (leafAt 32 12 t.1).1)).length
      = ∑ p2 ∈ L1b_p.toFinset, ∑ t : Fin eLeaf32.card,
          ((buildTbl2Pairs A L1a_p (splitR2 r_full - h2Val A p2.1 p2.2 (leafAt 32 12 t.1).1)).toFinset.image
            fun x => (x.1, p2, x.2, (leafAt 32 12 t.1).1)).card :=
        Finset.sum_congr rfl fun p2 hp2 => Finset.sum_congr rfl fun t _ => hcard_le p2 hp2 t
    _ = (L1b_p.toFinset.biUnion fun p2 =>
          Finset.univ.biUnion fun t : Fin eLeaf32.card =>
            (buildTbl2Pairs A L1a_p (splitR2 r_full - h2Val A p2.1 p2.2 (leafAt 32 12 t.1).1)).toFinset.image
              fun x => (x.1, p2, x.2, (leafAt 32 12 t.1).1)).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun p2 _ => ?_
          rw [Finset.card_biUnion]
          intro t1 _ t2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          obtain ⟨x1, _, rfl⟩ := Finset.mem_image.1 hz1
          obtain ⟨x2, _, hEq⟩ := Finset.mem_image.1 hz2
          simp only [Prod.mk.injEq] at hEq
          have ht := (leafAt_bij 32 12).2.2 t2.1 t2.2 t1.1 t1.2 hEq.2.2.2
          exact hne (Fin.ext ht.symm)
        · intro p2 _ p2' _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          obtain ⟨t1, _, hz1'⟩ := Finset.mem_biUnion.1 hz1
          obtain ⟨t2, _, hz2'⟩ := Finset.mem_biUnion.1 hz2
          obtain ⟨x1, _, rfl⟩ := Finset.mem_image.1 hz1'
          obtain ⟨x2, _, hEq⟩ := Finset.mem_image.1 hz2'
          simp only [Prod.mk.injEq] at hEq
          exact hne hEq.2.1.symm
    _ ≤ (allL2Tuples A r_full r1_a).card := by
        refine Finset.card_le_card fun z hz => ?_
        obtain ⟨p2, hp2, hz1⟩ := Finset.mem_biUnion.1 hz
        obtain ⟨t, _, hz2⟩ := Finset.mem_biUnion.1 hz1
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz2
        have hx_all := ht2_mem _ x (List.mem_toFinset.1 hx)
        obtain ⟨hx_prod, hx_h2⟩ := Finset.mem_filter.1 hx_all
        obtain ⟨hx_l1, hx_e1⟩ := Finset.mem_product.1 hx_prod
        rw [allL2Tuples, Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
        refine ⟨⟨hx_l1, hLb_mem p2 (List.mem_toFinset.1 hp2), hx_e1,
          ((leafAt_bij 32 12).1 t.1 t.2).1⟩, ?_⟩
        dsimp only
        rw [hx_h2]; abel

/-- **Count of non-target `tbl3` collisions** across all `T1 = 256` left inner trials at target
`(s_L, r_root, δ)`: counts all `(tL, τ)` where `τ ∈ allL2Tuples A r_root (r1_L tL)`,
`s_L' ≠ s_L`, and `bucket8Vec (projRoot A s_L' + δ) = bucket8Vec (projRoot A s_L + δ)`. -/
@[expose] noncomputable def tbl3ForeignCount
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (r_root : Fin 2 → Fin 34 → ZMod 3329)
    (δ : Fin 2 → Fin 74 → ZMod 3329)
    (r1_L : Fin paramT1 → Fin 2 → Fin 18 → ZMod 3329)
    (s_L : Fin 2 → Negacyclic ℤ (2 ^ 8)) : ℕ :=
  ∑ tL : Fin paramT1,
    ((allL2Tuples A r_root (r1_L tL)).filter fun x =>
      let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
      s' ≠ s_L ∧ bucket8Vec (projRoot A s' + δ) = bucket8Vec (projRoot A s_L + δ)).card

/-! #### Modular Helpers for `oneOuterTrial_hits_of_witness` -/

/-- Generic list-fold monotonicity + hit lemma for `tbl3` bucket `b3Star`. -/
private lemma listFoldl_tbl3_mono {β : Type*}
    (b3Star : Fin 2 → Fin 74 → Fin 8) (entryL : MitMEntry)
    (L : List β)
    (f : β → ((Fin 2 → Fin 74 → Fin 8) → List MitMEntry) →
      ((Fin 2 → Fin 74 → Fin 8) → List MitMEntry))
    (hf : ∀ x t3, (t3 b3Star).length ≤ (f x t3 b3Star).length ∧
      (entryL ∈ t3 b3Star → entryL ∈ f x t3 b3Star))
    (t3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry) :
    (t3 b3Star).length ≤ (L.foldl (fun a x => f x a) t3 b3Star).length ∧
    (entryL ∈ t3 b3Star → entryL ∈ L.foldl (fun a x => f x a) t3 b3Star) := by
  induction L generalizing t3 with
  | nil => exact ⟨le_rfl, id⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have h1 := hf x t3
    have h2 := ih (f x t3)
    exact ⟨h1.1.trans h2.1, fun h => h2.2 (h1.2 h)⟩

private lemma listFoldl_tbl3_hit {β : Type*}
    (b3Star : Fin 2 → Fin 74 → Fin 8) (entryL : MitMEntry)
    (L : List β) (x0 : β) (hx0 : x0 ∈ L)
    (f : β → ((Fin 2 → Fin 74 → Fin 8) → List MitMEntry) →
      ((Fin 2 → Fin 74 → Fin 8) → List MitMEntry))
    (hf : ∀ x t3, (t3 b3Star).length ≤ (f x t3 b3Star).length ∧
      (entryL ∈ t3 b3Star → entryL ∈ f x t3 b3Star))
    (t3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry)
    (hlt_out : (L.foldl (fun a x => f x a) t3 b3Star).length < paramK3)
    (hfire : ∀ t3', (f x0 t3' b3Star).length < paramK3 → entryL ∈ f x0 t3' b3Star) :
    entryL ∈ L.foldl (fun a x => f x a) t3 b3Star := by
  induction L generalizing t3 with
  | nil => cases hx0
  | cons x xs ih =>
    simp only [List.foldl_cons] at hlt_out ⊢
    rcases List.mem_cons.1 hx0 with rfl | hxs
    · have h1 := (listFoldl_tbl3_mono b3Star entryL xs f hf (f x0 t3)).1
      exact (listFoldl_tbl3_mono b3Star entryL xs f hf (f x0 t3)).2 (hfire t3 (by omega))
    · exact ih hxs (f x t3) hlt_out

private lemma finFoldl_tbl3_mono
    (b3Star : Fin 2 → Fin 74 → Fin 8) (entryL : MitMEntry)
    (n : ℕ)
    (f : Fin n → ((Fin 2 → Fin 74 → Fin 8) → List MitMEntry) →
      ((Fin 2 → Fin 74 → Fin 8) → List MitMEntry))
    (hf : ∀ j t3, (t3 b3Star).length ≤ (f j t3 b3Star).length ∧
      (entryL ∈ t3 b3Star → entryL ∈ f j t3 b3Star))
    (t3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry) :
    (t3 b3Star).length ≤ (Fin.foldl n (fun a j => f j a) t3 b3Star).length ∧
    (entryL ∈ t3 b3Star → entryL ∈ Fin.foldl n (fun a j => f j a) t3 b3Star) := by
  induction n with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    have h1 := ih (fun j => f j.castSucc) (fun j => hf j.castSucc)
    have h2 := hf (Fin.last n) (Fin.foldl n (fun a j => f j.castSucc a) t3)
    exact ⟨h1.1.trans h2.1, fun h => h2.2 (h1.2 h)⟩

private lemma finFoldl_tbl3_hit
    (b3Star : Fin 2 → Fin 74 → Fin 8) (entryL : MitMEntry)
    (n : ℕ) (j0 : Fin n)
    (f : Fin n → ((Fin 2 → Fin 74 → Fin 8) → List MitMEntry) →
      ((Fin 2 → Fin 74 → Fin 8) → List MitMEntry))
    (hf : ∀ j t3, (t3 b3Star).length ≤ (f j t3 b3Star).length ∧
      (entryL ∈ t3 b3Star → entryL ∈ f j t3 b3Star))
    (t3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry)
    (hlt_out : (Fin.foldl n (fun a j => f j a) t3 b3Star).length < paramK3)
    (hfire : ∀ t3', (f j0 t3' b3Star).length < paramK3 → entryL ∈ f j0 t3' b3Star) :
    entryL ∈ Fin.foldl n (fun a j => f j a) t3 b3Star := by
  induction n with
  | zero => exact Fin.elim0 j0
  | succ n ih =>
    rw [Fin.foldl_succ_last] at hlt_out ⊢
    revert hfire
    refine Fin.lastCases (fun hfire' => hfire' _ hlt_out) (fun j' hfire' => ?_) j0
    have hlast := hf (Fin.last n) (Fin.foldl n (fun a j => f j.castSucc a) t3)
    exact hlast.2 (ih j' (fun j => f j.castSucc) (fun j => hf j.castSucc) (by omega) hfire')

private lemma listFoldl_opt_mono {β γ : Type*}
    (L : List β) (f : β → Option γ → Option γ)
    (hf : ∀ x a, a.isSome = true → (f x a).isSome = true)
    (a : Option γ) (ha : a.isSome = true) :
    (L.foldl (fun acc x => f x acc) a).isSome = true := by
  induction L generalizing a with
  | nil => exact ha
  | cons x xs ih => simp only [List.foldl_cons]; exact ih _ (hf x a ha)

private lemma listFoldl_opt_hit {β γ : Type*}
    (L : List β) (x0 : β) (hx0 : x0 ∈ L) (f : β → Option γ → Option γ)
    (hf : ∀ x a, a.isSome = true → (f x a).isSome = true)
    (hfire : ∀ a, (f x0 a).isSome = true) (a : Option γ) :
    (L.foldl (fun acc x => f x acc) a).isSome = true := by
  induction L generalizing a with
  | nil => cases hx0
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx0 with rfl | hxs
    · exact listFoldl_opt_mono xs f hf _ (hfire a)
    · exact ih hxs (f x a)

private lemma finFoldl_opt_mono {γ : Type*} (n : ℕ)
    (f : Fin n → Option γ → Option γ)
    (hf : ∀ j a, a.isSome = true → (f j a).isSome = true)
    (a : Option γ) (ha : a.isSome = true) :
    (Fin.foldl n (fun acc j => f j acc) a).isSome = true := by
  induction n with
  | zero => simpa [Fin.foldl_zero] using ha
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    exact hf (Fin.last n) _ (ih (fun j => f j.castSucc) (fun j => hf j.castSucc))

private lemma finFoldl_opt_hit {γ : Type*} (n : ℕ) (j0 : Fin n)
    (f : Fin n → Option γ → Option γ)
    (hf : ∀ j a, a.isSome = true → (f j a).isSome = true)
    (hfire : ∀ a, (f j0 a).isSome = true) (a : Option γ) :
    (Fin.foldl n (fun acc j => f j acc) a).isSome = true := by
  induction n with
  | zero => exact Fin.elim0 j0
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    revert hfire
    refine Fin.lastCases (fun hfire => hfire _) (fun j' hfire => ?_) j0
    exact hf (Fin.last n) _ (ih j' (fun j => f j.castSucc) (fun j => hf j.castSucc) hfire)

private lemma emitLeftTbl3_mono
    (δ : Fin 2 → Fin 74 → ZMod 3329) (b3Star : Fin 2 → Fin 74 → Fin 8) (entryL : MitMEntry)
    (v1 v2 : MitMEntry) (t3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry) :
    (t3 b3Star).length ≤ (emitLeftTbl3 δ v1 v2 t3 b3Star).length ∧
    (entryL ∈ t3 b3Star → entryL ∈ emitLeftTbl3 δ v1 v2 t3 b3Star) := by
  unfold emitLeftTbl3
  split_ifs with hlt
  · by_cases hbe : b3Star = bucket8Vec (projRootOfEntry (addEntry v1 v2) + δ)
    · rw [hbe, Function.update_self]; simp
      exact fun h => Or.inl (hbe ▸ h)
    · rw [Function.update_of_ne hbe]; exact ⟨le_rfl, id⟩
  · exact ⟨le_rfl, id⟩

/-- Foreign collision count bound across one `runFlatCursor` call on the left side:
if `entryL ∉ tbl3_out b3Star`, then `entryL ∉ tbl3_in b3Star` AND `(tbl3_out b3Star).length`
grows by at most the number of foreign 6-tuples in `allL2Tuples A r_root r1_a` landing in `b3Star`. -/
private lemma flatCursor_left_foreign_step
    (N : ℕ)
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (r_root : Fin 2 → Fin 34 → ZMod 3329)
    (δ : Fin 2 → Fin 74 → ZMod 3329)
    (r1_a : Fin 2 → Fin 18 → ZMod 3329)
    (sL : Fin 2 → Negacyclic ℤ (2 ^ 8))
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry) :
    let tbl1 := buildTbl1 A
    let r1_b := splitR1 r_root - r1_a
    let L1_a := buildL1 A tbl1 r1_a
    let L1_b := buildL1 A tbl1 r1_b
    let tbl2 := buildTbl2 A L1_a
    let entryL := makeEntry A sL
    let b3Star := bucket8Vec (projRoot A sL + δ)
    let tbl3_out := runFlatCursor N L1_b tbl2 (splitR2 r_root) (emitLeftTbl3 δ) tbl3
    entryL ∉ tbl3_out b3Star →
      entryL ∉ tbl3 b3Star ∧
      (tbl3_out b3Star).length ≤ (tbl3 b3Star).length +
        ((allL2Tuples A r_root r1_a).filter fun x =>
          let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
          s' ≠ sL ∧ bucket8Vec (projRoot A s' + δ) = b3Star).card := by
  intro tbl1 r1_b L1_a L1_b tbl2 entryL b3Star tbl3_out hnot_out
  have hmono : entryL ∈ tbl3 b3Star → entryL ∈ tbl3_out b3Star := fun hin =>
    runFlatCursor_invariant (fun t3 => entryL ∈ t3 b3Star)
      N L1_b tbl2 (splitR2 r_root) (emitLeftTbl3 δ) tbl3 hin
      (fun v2 _ _ _ v1 _ t3 ht3 => (emitLeftTbl3_mono δ b3Star entryL v1 v2 t3).2 ht3)
  refine ⟨fun hin => hnot_out (hmono hin), ?_⟩
  set L1a_p := buildL1Pairs A tbl1 r1_a
  set L1b_p := buildL1Pairs A tbl1 r1_b
  obtain ⟨hLa_mem, hLa_nd, _, _⟩ := buildL1Pairs_spec A r1_a
  obtain ⟨hLb_mem, hLb_nd, _, _⟩ := buildL1Pairs_spec A r1_b
  obtain ⟨ht2_mem, ht2_nd, _, _⟩ := buildTbl2Pairs_spec A r1_a L1a_p hLa_mem hLa_nd
  let F_set := (allL2Tuples A r_root r1_a).filter fun x =>
    let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
    s' ≠ sL ∧ bucket8Vec (projRoot A s' + δ) = b3Star
  let toTuple (iv ie j : ℕ) (hiv : iv < L1b_p.length) (hie : ie < eLeaf32.card)
      (hj : j < (buildTbl2Pairs A L1a_p
        (splitR2 r_root - h2Val A L1b_p[iv].1 L1b_p[iv].2 (leafAt 32 12 ie).1)).length) :=
    let p2 := L1b_p[iv]
    let e2 := (leafAt 32 12 ie).1
    let x := (buildTbl2Pairs A L1a_p (splitR2 r_root - h2Val A p2.1 p2.2 e2))[j]
    (x.1, p2, x.2, e2)
  have he_pos : 0 < eLeaf32.card := by rw [card_eLeaf32_eq]; decide
  have hticks : ∀ k,
      let st := Nat.iterate (flatCursorStep L1_b tbl2 (splitR2 r_root) (emitLeftTbl3 δ)) k ⟨0, 0, 0, tbl3⟩
      st.i_e < eLeaf32.card ∧
      (entryL ∉ st.acc b3Star →
        ∃ S : Finset (((Fin 274 → ℤ) × (Fin 274 → ℤ)) × ((Fin 274 → ℤ) × (Fin 274 → ℤ)) ×
          (Fin 32 → ℤ) × (Fin 32 → ℤ)),
        S ⊆ F_set ∧
        (st.acc b3Star).length ≤ (tbl3 b3Star).length + S.card ∧
        (∀ iv ie j (hiv : iv < L1b_p.length) (hie : ie < eLeaf32.card) hj,
          (st.i_v < iv ∨ (st.i_v = iv ∧ st.i_e < ie) ∨ (st.i_v = iv ∧ st.i_e = ie ∧ st.j ≤ j)) →
          toTuple iv ie j hiv hie hj ∉ S)) := by
    intro k
    induction k with
    | zero => exact ⟨he_pos, fun _ => ⟨∅, Finset.empty_subset _, by simp, by simp⟩⟩
    | succ k ihk =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hie, hrec⟩ := ihk
      set st := Nat.iterate (flatCursorStep L1_b tbl2 (splitR2 r_root) (emitLeftTbl3 δ)) k ⟨0, 0, 0, tbl3⟩
      unfold flatCursorStep
      by_cases hv : st.i_v < L1_b.length
      · simp only [hv, ↓reduceDIte]
        by_cases hj : st.j < (tbl2 (splitR2 r_root - h2OfEntry L1_b[st.i_v] (leafAt 32 12 st.i_e).1)).length
        · simp only [hj, ↓reduceDIte]
          refine ⟨hie, fun hnot_s => ?_⟩
          have hnot_prev : entryL ∉ st.acc b3Star := fun hin =>
            hnot_s ((emitLeftTbl3_mono δ b3Star entryL _ _ st.acc).2 hin)
          obtain ⟨S, hSF, hSlen, hSlex⟩ := hrec hnot_prev
          have hiv_p : st.i_v < L1b_p.length := by simpa [L1_b, buildL1] using hv
          have hv2_eq : L1_b[st.i_v] = makeEntry A (sOfPair L1b_p[st.i_v].1 L1b_p[st.i_v].2) := by
            simp only [L1_b, buildL1, List.getElem_map]; rfl
          set p2 := L1b_p[st.i_v]
          set e2 := (leafAt 32 12 st.i_e).1
          have htb_eq : tbl2 (splitR2 r_root - h2OfEntry L1_b[st.i_v] e2) =
              (buildTbl2Pairs A L1a_p (splitR2 r_root - h2Val A p2.1 p2.2 e2)).map
                fun x => makeEntry A (sOfPair x.1.1 x.1.2) := by
            rw [hv2_eq, h2OfEntry_makeEntry]
            exact buildTbl2_eq_map_pairs A L1a_p _
          have hj_p : st.j < (buildTbl2Pairs A L1a_p
              (splitR2 r_root - h2Val A p2.1 p2.2 e2)).length := by
            simpa [htb_eq] using hj
          set curT := toTuple st.i_v st.i_e st.j hiv_p hie hj_p
          have hcur_notS : curT ∉ S :=
            hSlex st.i_v st.i_e st.j hiv_p hie hj_p (Or.inr (Or.inr ⟨rfl, rfl, le_rfl⟩))
          have hv1_eq : (tbl2 (splitR2 r_root - h2OfEntry L1_b[st.i_v] e2))[st.j] =
              makeEntry A (sOfPair curT.1.1 curT.1.2) := by
            simp only [htb_eq, List.getElem_map]; rfl
          have hcand_eq : addEntry (tbl2 (splitR2 r_root - h2OfEntry L1_b[st.i_v] e2))[st.j] L1_b[st.i_v] =
              makeEntry A (sOfPair (curT.1.1 + curT.2.1.1) (curT.1.2 + curT.2.1.2)) := by
            rw [hv1_eq, hv2_eq, addEntry_makeEntry, ← sOfPair_add]
          have hlex_step : ∀ iv ie j (hiv' : iv < L1b_p.length) (hie' : ie < eLeaf32.card) hj',
              (st.i_v < iv ∨ (st.i_v = iv ∧ st.i_e < ie) ∨ (st.i_v = iv ∧ st.i_e = ie ∧ st.j + 1 ≤ j)) →
              toTuple iv ie j hiv' hie' hj' ∉ S := fun iv ie j hiv' hie' hj' hlex =>
            hSlex iv ie j hiv' hie' hj' (by
              rcases hlex with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl ⟨h1, h2⟩)
              · exact Or.inr (Or.inr ⟨h1, h2, by omega⟩))
          unfold emitLeftTbl3 at hnot_s ⊢
          rw [hcand_eq] at hnot_s ⊢
          by_cases hhit_b3 : b3Star = bucket8Vec (projRootOfEntry
              (makeEntry A (sOfPair (curT.1.1 + curT.2.1.1) (curT.1.2 + curT.2.1.2))) + δ)
          · split_ifs at hnot_s ⊢ with hlt
            · have hsne : sOfPair (curT.1.1 + curT.2.1.1) (curT.1.2 + curT.2.1.2) ≠ sL := by
                intro heqs
                apply hnot_s
                rw [hhit_b3, Function.update_self, heqs]
                exact List.mem_append_right _ (List.mem_singleton_self _)
              have hcur_inF : curT ∈ F_set := by
                refine Finset.mem_filter.2 ⟨?_, hsne, hhit_b3.symm⟩
                have hx_mem := ht2_mem _ _ (List.getElem_mem hj_p)
                obtain ⟨hx_p, hx_h2⟩ := Finset.mem_filter.1 hx_mem
                obtain ⟨hx_l1, hx_e1⟩ := Finset.mem_product.1 hx_p
                rw [allL2Tuples, Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
                refine ⟨⟨hx_l1, hLb_mem p2 (List.getElem_mem hiv_p), hx_e1,
                  ((leafAt_bij 32 12).1 st.i_e (by rw [← eLeaf32]; exact hie)).1⟩, ?_⟩
                dsimp only [curT, toTuple]; rw [hx_h2]; abel
              refine ⟨insert curT S, Finset.insert_subset hcur_inF hSF, ?_, ?_⟩
              · rw [hhit_b3, Function.update_self, List.length_append, List.length_singleton,
                  Finset.card_insert_of_notMem hcur_notS]
                rw [hhit_b3] at hSlen; omega
              · intro iv ie j hiv' hie' hj' hlex hmem_ins
                rcases Finset.mem_insert.1 hmem_ins with heqT | hmemS
                · have hp2_eq : L1b_p[iv] = L1b_p[st.i_v] := congrArg (fun z => z.2.1) heqT
                  have hiv_eq : iv = st.i_v := (List.Nodup.getElem_inj_iff hLb_nd).1 hp2_eq
                  have he2_eq : (leafAt 32 12 ie).1 = (leafAt 32 12 st.i_e).1 := congrArg (fun z => z.2.2.2) heqT
                  have hie_eq : ie = st.i_e :=
                    (leafAt_bij 32 12).2.2 ie (by rw [← eLeaf32]; exact hie') st.i_e (by rw [← eLeaf32]; exact hie) he2_eq
                  subst hiv_eq; subst hie_eq
                  have hx_eq : (buildTbl2Pairs A L1a_p
                      (splitR2 r_root - h2Val A p2.1 p2.2 e2))[j]'hj' =
                      (buildTbl2Pairs A L1a_p
                      (splitR2 r_root - h2Val A p2.1 p2.2 e2))[st.j]'hj_p :=
                    Prod.ext (congrArg (fun z => z.1) heqT) (congrArg (fun z => z.2.2.1) heqT)
                  have hj_eq : j = st.j := (List.Nodup.getElem_inj_iff (ht2_nd _)).1 hx_eq
                  omega
                · exact hlex_step iv ie j hiv' hie' hj' hlex hmemS
            · exact ⟨S, hSF, hSlen, hlex_step⟩
          · refine ⟨S, hSF, ?_, hlex_step⟩
            split_ifs with hlt
            · rw [Function.update_of_ne hhit_b3]; exact hSlen
            · exact hSlen
        · simp only [hj, ↓reduceDIte]
          by_cases hnext : st.i_e + 1 < eLeaf32.card
          · simp only [hnext, ↓reduceIte]
            refine ⟨trivial, fun hnot_s => ?_⟩
            obtain ⟨S, hSF, hSlen, hSlex⟩ := hrec hnot_s
            exact ⟨S, hSF, hSlen, fun iv ie j hiv' hie' hj' hlex =>
              hSlex iv ie j hiv' hie' hj' (by
                rcases hlex with h1 | ⟨h1, h2⟩ | ⟨h1, h2, _⟩
                · exact Or.inl h1
                · exact Or.inr (Or.inl ⟨h1, by omega⟩)
                · exact Or.inr (Or.inl ⟨h1, by omega⟩))⟩
          · simp only [hnext, ↓reduceIte]
            refine ⟨he_pos, fun hnot_s => ?_⟩
            obtain ⟨S, hSF, hSlen, hSlex⟩ := hrec hnot_s
            exact ⟨S, hSF, hSlen, fun iv ie j hiv' hie' hj' hlex =>
              hSlex iv ie j hiv' hie' hj' (by
                rcases hlex with h1 | ⟨h1, _⟩ | ⟨h1, _, _⟩ <;> exact Or.inl (by omega))⟩
      · simp only [hv, ↓reduceDIte]; exact ⟨hie, hrec⟩
  obtain ⟨S, hSF, hSlen, _⟩ := (hticks N).2 hnot_out
  exact hSlen.trans (Nat.add_le_add_left (Finset.card_le_card hSF) _)

/-- Witness membership helper for one side (`L` or `R`): given `hFull A w0 w1 em = r_full`,
a clean split `(u0_1, u0_2, u1_1, u1_2, e1, e2)` hitting `r1_a`, and capacity bounds,
proves `makeEntry A (sOfPair u0_2 u1_2) ∈ L1_b`, `makeEntry A (sOfPair u0_1 u1_1) ∈ tbl2[r2 - h2(v2, e2)]`,
and `L1_b.length * eLeaf32.card + tripleEmitCount ≤ paramCap2`! -/
private lemma side_witness_ready
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (r_full : Fin 2 → Fin 34 → ZMod 3329)
    (r1_a : Fin 2 → Fin 18 → ZMod 3329)
    (w0 w1 : Fin 274 → ℤ) (em : Fin 32 → ℤ)
    (hroot : hFull A w0 w1 em = r_full)
    (u0_1 u0_2 u1_1 u1_2 : Fin 274 → ℤ) (e1 e2 : Fin 32 → ℤ)
    (hu_mem : u0_1 ∈ leaf274 ∧ u0_2 ∈ leaf274 ∧ u1_1 ∈ leaf274 ∧ u1_2 ∈ leaf274 ∧
              e1 ∈ eLeaf32 ∧ e2 ∈ eLeaf32)
    (hu_sum : u0_1 + u0_2 = w0 ∧ u1_1 + u1_2 = w1 ∧ e1 + e2 = em)
    (hhit : h1L A u0_1 + h1R A u1_1 = r1_a)
    (huniq : tbl1Unique A u0_1 ∧ tbl1Unique A u0_2)
    (hcap1 : (allL1 A r1_a).card ≤ paramCap1 ∧ (allL1 A (splitR1 r_full - r1_a)).card ≤ paramCap1)
    (hk2 : (allTbl2Bucket A r1_a (h2Val A u0_1 u1_1 e1)).card ≤ paramK2)
    (hcap2 : (allL2Tuples A r_full r1_a).card ≤ paramCap2 - paramCap1 * eLeaf32.card) :
    let tbl1 := buildTbl1 A
    let L1_a := buildL1 A tbl1 r1_a
    let L1_b := buildL1 A tbl1 (splitR1 r_full - r1_a)
    let tbl2 := buildTbl2 A L1_a
    L1_b.length * eLeaf32.card + tripleEmitCount L1_b tbl2 (splitR2 r_full) ≤ paramCap2 ∧
    makeEntry A (sOfPair u0_2 u1_2) ∈ L1_b ∧
    makeEntry A (sOfPair u0_1 u1_1) ∈
      tbl2 (splitR2 r_full - h2OfEntry (makeEntry A (sOfPair u0_2 u1_2)) e2) := by
  intro tbl1 L1_a L1_b tbl2
  set L1a_p := buildL1Pairs A tbl1 r1_a
  set L1b_p := buildL1Pairs A tbl1 (splitR1 r_full - r1_a)
  have hL1a := buildL1Pairs_spec A r1_a
  have hL1b := buildL1Pairs_spec A (splitR1 r_full - r1_a)
  have hticks : L1_b.length * eLeaf32.card + tripleEmitCount L1_b tbl2 (splitR2 r_full) ≤ paramCap2 := by
    have hLb_len : L1_b.length ≤ paramCap1 := by
      dsimp only [L1_b, buildL1]; rw [List.length_map]; exact hL1b.2.2.1
    have hte : tripleEmitCount L1_b tbl2 (splitR2 r_full) ≤ (allL2Tuples A r_full r1_a).card :=
      tripleEmitCount_le_allL2Tuples A r_full r1_a
    have hprod_le : L1_b.length * eLeaf32.card ≤ paramCap1 * eLeaf32.card :=
      Nat.mul_le_mul_right _ hLb_len
    have hsmall : paramCap1 * eLeaf32.card ≤ paramCap2 := by
      calc paramCap1 * eLeaf32.card
          = 2 ^ 373 * 1272699698817 := by rw [paramCap1, card_eLeaf32_eq]
        _ ≤ 2 ^ 373 * 2 ^ 74 := Nat.mul_le_mul_left _ (by norm_num)
        _ = paramCap2 := by rw [paramCap2, ← pow_add, show 373 + 74 = 447 by decide]
    omega
  have hp1_all : (u0_1, u1_1) ∈ allL1 A r1_a := by
    rw [allL1, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hu_mem.1, hu_mem.2.2.1⟩, hhit⟩
  have hp2_all : (u0_2, u1_2) ∈ allL1 A (splitR1 r_full - r1_a) := by
    rw [allL1, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hu_mem.2.1, hu_mem.2.2.2.1⟩, ?_⟩
    have hsplit1 : h1L A w0 + h1R A w1 = splitR1 r_full :=
      ((hFull_eq_iff A w0 w1 em r_full).1 hroot).1
    have hadd1 : (h1L A u0_1 + h1R A u1_1) + (h1L A u0_2 + h1R A u1_2) = splitR1 r_full := by
      rw [h1L_add_h1R, h1L_add_h1R, ← projH1_add, ← sOfPair_add,
        show (eHalfL18 u0_1 + eHalfR18 u1_1) + (eHalfL18 u0_2 + eHalfR18 u1_2) =
          eHalfL18 w0 + eHalfR18 w1 by
          funext i j; unfold eHalfL18 eHalfR18; rw [← hu_sum.1, ← hu_sum.2.1]
          fin_cases i <;> simp,
        hu_sum.1, hu_sum.2.1, ← h1L_add_h1R]
      exact hsplit1
    rw [hhit] at hadd1
    exact eq_sub_of_add_eq' hadd1
  have hp1_in : (u0_1, u1_1) ∈ L1a_p := hL1a.2.2.2 hcap1.1 u0_1 u1_1 hp1_all huniq.1
  have hp2_in : (u0_2, u1_2) ∈ L1b_p := hL1b.2.2.2 hcap1.2 u0_2 u1_2 hp2_all huniq.2
  have hv2_in : makeEntry A (sOfPair u0_2 u1_2) ∈ L1_b :=
    List.mem_map.2 ⟨(u0_2, u1_2), hp2_in, rfl⟩
  have htb2 := buildTbl2Pairs_spec A r1_a L1a_p hL1a.1 hL1a.2.1
  have h2_sum : h2Val A u0_1 u1_1 e1 + h2Val A u0_2 u1_2 e2 = splitR2 r_full := by
    rw [← h2Val_add, hu_sum.1, hu_sum.2.1, hu_sum.2.2]
    exact ((hFull_eq_iff A w0 w1 em r_full).1 hroot).2
  have hb2_eq : h2Val A u0_1 u1_1 e1 = splitR2 r_full - h2Val A u0_2 u1_2 e2 :=
    eq_sub_of_add_eq h2_sum
  have hx1_in : ((u0_1, u1_1), e1) ∈ buildTbl2Pairs A L1a_p (splitR2 r_full - h2Val A u0_2 u1_2 e2) := by
    rw [← hb2_eq]
    exact htb2.2.2.2 _ hk2 _ hp1_in e1 hu_mem.2.2.2.2.1 rfl
  have hv1_in : makeEntry A (sOfPair u0_1 u1_1) ∈
      tbl2 (splitR2 r_full - h2OfEntry (makeEntry A (sOfPair u0_2 u1_2)) e2) := by
    dsimp only [tbl2, L1_a, buildL1]
    rw [h2OfEntry_makeEntry, buildTbl2_eq_map_pairs]
    exact List.mem_map.2 ⟨((u0_1, u1_1), e1), hx1_in, rfl⟩
  exact ⟨hticks, hv2_in, hv1_in⟩

/-- **Master Deterministic Witness Completeness of `oneOuterTrial`**. -/
theorem oneOuterTrial_hits_of_witness
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (s e : Fin 2 → Negacyclic ℤ (2 ^ 8))
    (huniq : UniqueAtBall512 A s e)
    (htyp : TypicalKeySE s e)
    (hs3 : ∀ i j, |(s i).coefficients j| ≤ 3)
    (he3 : ∀ i j, |(e i).coefficients j| ≤ 3)
    (coins : OuterCoins)
    (w0L w0R w1L w1R : Fin 274 → ℤ) (emL emR : Fin 32 → ℤ)
    (hsum0 : w0L + w0R = vecHalf 0 s e)
    (hsum1 : w1L + w1R = vecHalf 1 s e)
    (hsumE : emL + emR = vecEMid s e)
    (hroot : hFull A w0L w1L emL = coins.r_root)
    -- Left inner witness
    (tL : Fin paramT1)
    (u0L1 u0L2 u1L1 u1L2 : Fin 274 → ℤ) (eL1 eL2 : Fin 32 → ℤ)
    (huL_mem : u0L1 ∈ leaf274 ∧ u0L2 ∈ leaf274 ∧ u1L1 ∈ leaf274 ∧ u1L2 ∈ leaf274 ∧
               eL1 ∈ eLeaf32 ∧ eL2 ∈ eLeaf32)
    (huL_sum : u0L1 + u0L2 = w0L ∧ u1L1 + u1L2 = w1L ∧ eL1 + eL2 = emL)
    (hL_hit : h1L A u0L1 + h1R A u1L1 = coins.r1_L tL)
    (hL_uniq : tbl1Unique A u0L1 ∧ tbl1Unique A u0L2)
    (hL_cap1 : (allL1 A (coins.r1_L tL)).card ≤ paramCap1 ∧
               (allL1 A (splitR1 coins.r_root - coins.r1_L tL)).card ≤ paramCap1)
    (hL_k2 : (allTbl2Bucket A (coins.r1_L tL)
      (h2Val A u0L1 u1L1 eL1)).card ≤ paramK2)
    (hL_cap2 : (allL2Tuples A coins.r_root (coins.r1_L tL)).card ≤
      paramCap2 - paramCap1 * eLeaf32.card)
    -- Right inner witness
    (tR : Fin paramT1)
    (u0R1 u0R2 u1R1 u1R2 : Fin 274 → ℤ) (eR1 eR2 : Fin 32 → ℤ)
    (huR_mem : u0R1 ∈ leaf274 ∧ u0R2 ∈ leaf274 ∧ u1R1 ∈ leaf274 ∧ u1R2 ∈ leaf274 ∧
               eR1 ∈ eLeaf32 ∧ eR2 ∈ eLeaf32)
    (huR_sum : u0R1 + u0R2 = w0R ∧ u1R1 + u1R2 = w1R ∧ eR1 + eR2 = emR)
    (hR_hit : h1L A u0R1 + h1R A u1R1 = coins.r1_R tR)
    (hR_uniq : tbl1Unique A u0R1 ∧ tbl1Unique A u0R2)
    (hR_cap1 : (allL1 A (coins.r1_R tR)).card ≤ paramCap1 ∧
               (allL1 A
                 (splitR1 (t34 (MLWE.sample A s e) - coins.r_root) -
                  coins.r1_R tR)).card ≤ paramCap1)
    (hR_k2 : (allTbl2Bucket A (coins.r1_R tR)
      (h2Val A u0R1 u1R1 eR1)).card ≤ paramK2)
    (hR_cap2 : (allL2Tuples A
      (t34 (MLWE.sample A s e) - coins.r_root)
      (coins.r1_R tR)).card ≤ paramCap2 - paramCap1 * eLeaf32.card)
    -- Root bucket match & < K3 foreign tbl3 collisions
    (hbucket : bucket8Vec (tRoot (MLWE.sample A s e) -
      projRoot A (sOfPair w0R w1R) + coins.δ) =
      bucket8Vec (projRoot A (sOfPair w0L w1L) + coins.δ))
    (htbl3_lt : tbl3ForeignCount A coins.r_root coins.δ coins.r1_L (sOfPair w0L w1L) < paramK3) :
    oneOuterTrial A (buildTbl1 A) (MLWE.sample A s e) coins = some (secretWordsOf s) := by
  set tbl1 := buildTbl1 A
  set t : Fin 2 → NegacyclicMod (2 ^ 8) 3329 := MLWE.sample A s e
  set sL := sOfPair w0L w1L
  set sR := sOfPair w0R w1R
  set entryL := makeEntry A sL
  set entryR := makeEntry A sR
  set b3Star := bucket8Vec (projRoot A sL + coins.δ)
  have hs_sum : sL + sR = s := by
    rw [← sOfPair_add, hsum0, hsum1, sOfPair_vecHalf]
  have hrootR : hFull A w0R w1R emR = t34 t - coins.r_root := by
    have hsum : hFull A w0L w1L emL + hFull A w0R w1R emR = t34 t := by
      rw [← hFull_add, hsum0, hsum1, hsumE, t34_sample]
    rw [← hroot]; exact eq_sub_of_add_eq' hsum
  -- Step 1: Left loop places `entryL` into `tbl3 b3Star`!
  have hL_in_tbl3 : entryL ∈ (Fin.foldl paramT1 (fun tbl3_cur (tL' : Fin paramT1) =>
      let r1_a := coins.r1_L tL'
      let r1_b := splitR1 coins.r_root - r1_a
      let L1_a := buildL1 A tbl1 r1_a
      let L1_b := buildL1 A tbl1 r1_b
      let tbl2 := buildTbl2 A L1_a
      runFlatCursor paramCap2 L1_b tbl2 (splitR2 coins.r_root) (emitLeftTbl3 coins.δ) tbl3_cur)
      (fun _ => [])) b3Star := by
    have hinv : ∀ (m : ℕ) (hm : m ≤ paramT1),
        let tbl3 := Fin.foldl m (fun tbl3_cur (tL' : Fin m) =>
          let r1_a := coins.r1_L ⟨tL'.1, by omega⟩
          let r1_b := splitR1 coins.r_root - r1_a
          let L1_a := buildL1 A tbl1 r1_a
          let L1_b := buildL1 A tbl1 r1_b
          let tbl2 := buildTbl2 A L1_a
          runFlatCursor paramCap2 L1_b tbl2 (splitR2 coins.r_root) (emitLeftTbl3 coins.δ) tbl3_cur)
          (fun _ => [])
        (tL.1 < m → entryL ∈ tbl3 b3Star) ∧
        (entryL ∉ tbl3 b3Star →
          (tbl3 b3Star).length ≤ ∑ j : Fin m,
            ((allL2Tuples A coins.r_root (coins.r1_L ⟨j.1, by omega⟩)).filter fun x =>
              let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
              s' ≠ sL ∧ bucket8Vec (projRoot A s' + coins.δ) = b3Star).card) := by
      intro m hm
      induction m with
      | zero => simp [Fin.foldl_zero]
      | succ m ih =>
        rw [Fin.foldl_succ_last]
        dsimp only [Fin.val_castSucc, Fin.val_last]
        obtain ⟨hhit_prev, hlen_prev⟩ := ih (by omega)
        set tbl3_prev := Fin.foldl m (fun tbl3_cur (tL' : Fin m) =>
          let r1_a := coins.r1_L ⟨tL'.1, by omega⟩
          let r1_b := splitR1 coins.r_root - r1_a
          let L1_a := buildL1 A tbl1 r1_a
          let L1_b := buildL1 A tbl1 r1_b
          let tbl2 := buildTbl2 A L1_a
          runFlatCursor paramCap2 L1_b tbl2 (splitR2 coins.r_root) (emitLeftTbl3 coins.δ) tbl3_cur)
          (fun _ => [])
        set r1_a := coins.r1_L ⟨m, by omega⟩
        set L1_a := buildL1 A tbl1 r1_a
        set L1_b := buildL1 A tbl1 (splitR1 coins.r_root - r1_a)
        set tbl2 := buildTbl2 A L1_a
        have hmono_step : entryL ∈ tbl3_prev b3Star →
            entryL ∈ runFlatCursor paramCap2 L1_b tbl2 (splitR2 coins.r_root)
              (emitLeftTbl3 coins.δ) tbl3_prev b3Star := fun hin =>
          runFlatCursor_invariant (fun t3 => entryL ∈ t3 b3Star)
            paramCap2 L1_b tbl2 (splitR2 coins.r_root) (emitLeftTbl3 coins.δ) tbl3_prev hin
            (fun v2 _ _ _ v1 _ t3 ht3 => (emitLeftTbl3_mono coins.δ b3Star entryL v1 v2 t3).2 ht3)
        refine ⟨fun hlt_m => ?_, fun hnot_out => ?_⟩
        · by_cases htm : tL.1 = m
          · by_contra hnot_out
            have htm_eq : (⟨m, by omega⟩ : Fin paramT1) = tL := Fin.ext htm.symm
            obtain ⟨hnot_prev, hstep_len⟩ :=
              flatCursor_left_foreign_step paramCap2 A coins.r_root coins.δ r1_a sL tbl3_prev hnot_out
            have hprev_len := hlen_prev hnot_prev
            have hsum_le : (∑ j : Fin m, ((allL2Tuples A coins.r_root (coins.r1_L ⟨j.1, by omega⟩)).filter
                fun x => let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
                  s' ≠ sL ∧ bucket8Vec (projRoot A s' + coins.δ) = b3Star).card) +
                ((allL2Tuples A coins.r_root r1_a).filter
                fun x => let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
                  s' ≠ sL ∧ bucket8Vec (projRoot A s' + coins.δ) = b3Star).card ≤
                tbl3ForeignCount A coins.r_root coins.δ coins.r1_L sL := by
              unfold tbl3ForeignCount
              have h1 : (∑ j : Fin (m + 1), ((allL2Tuples A coins.r_root (coins.r1_L ⟨j.1, by omega⟩)).filter
                  fun x => let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
                    s' ≠ sL ∧ bucket8Vec (projRoot A s' + coins.δ) = b3Star).card) =
                  (∑ j : Fin m, ((allL2Tuples A coins.r_root (coins.r1_L ⟨j.1, by omega⟩)).filter
                  fun x => let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
                    s' ≠ sL ∧ bucket8Vec (projRoot A s' + coins.δ) = b3Star).card) +
                  ((allL2Tuples A coins.r_root r1_a).filter
                  fun x => let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
                    s' ≠ sL ∧ bucket8Vec (projRoot A s' + coins.δ) = b3Star).card := by
                rw [Fin.sum_univ_castSucc]; rfl
              rw [← h1]
              let emb : Fin (m + 1) ↪ Fin paramT1 :=
                ⟨fun j => ⟨j.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
              let g : Fin paramT1 → ℕ := fun tL' =>
                ((allL2Tuples A coins.r_root (coins.r1_L tL')).filter fun x =>
                  let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
                  s' ≠ sL ∧ bucket8Vec (projRoot A s' + coins.δ) = b3Star).card
              change ∑ j : Fin (m + 1), g (emb j) ≤ ∑ tL' : Fin paramT1, g tL'
              rw [← Finset.sum_map Finset.univ emb g]
              exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            have hstep_len' : (runFlatCursor paramCap2 L1_b tbl2 (splitR2 coins.r_root)
                (emitLeftTbl3 coins.δ) tbl3_prev b3Star).length ≤ (tbl3_prev b3Star).length +
                ((allL2Tuples A coins.r_root r1_a).filter fun x =>
                  let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
                  s' ≠ sL ∧ bucket8Vec (projRoot A s' + coins.δ) = b3Star).card := hstep_len
            have hout_lt : (runFlatCursor paramCap2 L1_b tbl2 (splitR2 coins.r_root)
                (emitLeftTbl3 coins.δ) tbl3_prev b3Star).length < paramK3 := by omega
            have hr1a_eq : r1_a = coins.r1_L tL := by rw [← htm_eq]
            obtain ⟨hcap_ticks, hv2_in, hv1_in⟩ :=
              side_witness_ready A coins.r_root r1_a w0L w1L emL hroot u0L1 u0L2 u1L1 u1L2 eL1 eL2
                huL_mem huL_sum (hr1a_eq.symm ▸ hL_hit) hL_uniq
                ⟨hr1a_eq.symm ▸ hL_cap1.1, by rw [hr1a_eq]; exact hL_cap1.2⟩
                (by rw [hr1a_eq]; exact hL_k2) (by rw [hr1a_eq]; exact hL_cap2)
            rw [runFlatCursor_eq_tripleFold paramCap2 L1_b tbl2 (splitR2 coins.r_root)
              (emitLeftTbl3 coins.δ) tbl3_prev hcap_ticks] at hnot_out hout_lt
            apply hnot_out
            unfold tripleFold at hout_lt ⊢
            refine listFoldl_tbl3_hit b3Star entryL L1_b (makeEntry A (sOfPair u0L2 u1L2)) hv2_in _
              (fun v2 t3 => finFoldl_tbl3_mono b3Star entryL eLeaf32.card _ (fun j t3' =>
                listFoldl_tbl3_mono b3Star entryL _ _ (fun v1 => emitLeftTbl3_mono coins.δ b3Star entryL v1 v2) t3') t3)
              tbl3_prev hout_lt ?_
            intro t3_1 hlt_1
            obtain ⟨te2, hte2, he2_eq⟩ := (leafAt_bij 32 12).2.1 eL2 huL_mem.2.2.2.2.2
            refine finFoldl_tbl3_hit b3Star entryL eLeaf32.card ⟨te2, by rw [eLeaf32]; exact hte2⟩ _
              (fun j t3' => listFoldl_tbl3_mono b3Star entryL _ _
                (fun v1 => emitLeftTbl3_mono coins.δ b3Star entryL v1 _) t3') t3_1 hlt_1 ?_
            intro t3_2 hlt_2
            dsimp only at hlt_2 ⊢
            rw [he2_eq] at hlt_2 ⊢
            refine listFoldl_tbl3_hit b3Star entryL _ (makeEntry A (sOfPair u0L1 u1L1)) hv1_in _
              (fun v1 => emitLeftTbl3_mono coins.δ b3Star entryL v1 _) t3_2 hlt_2 ?_
            intro t3_3 hlt_3
            have hcand_eq : addEntry (makeEntry A (sOfPair u0L1 u1L1)) (makeEntry A (sOfPair u0L2 u1L2)) = entryL := by
              rw [addEntry_makeEntry, ← sOfPair_add, huL_sum.1, huL_sum.2.1]
            have hcur_lt : (t3_3 b3Star).length < paramK3 :=
              lt_of_le_of_lt (emitLeftTbl3_mono coins.δ b3Star entryL _ _ t3_3).1 hlt_3
            have hupd : emitLeftTbl3 coins.δ (makeEntry A (sOfPair u0L1 u1L1))
                (makeEntry A (sOfPair u0L2 u1L2)) t3_3 b3Star = t3_3 b3Star ++ [entryL] := by
              unfold emitLeftTbl3
              rw [hcand_eq]
              have hb3_id : bucket8Vec (projRootOfEntry entryL + coins.δ) = b3Star := rfl
              rw [hb3_id, if_pos hcur_lt, Function.update_self]
            rw [hupd]
            exact List.mem_append_right _ (List.mem_singleton_self _)
          · exact hmono_step (hhit_prev (by omega))
        · obtain ⟨hnot_prev, hstep_len⟩ :=
            flatCursor_left_foreign_step paramCap2 A coins.r_root coins.δ r1_a sL tbl3_prev hnot_out
          have hprev_len := hlen_prev hnot_prev
          have hstep_len' : (runFlatCursor paramCap2 L1_b tbl2 (splitR2 coins.r_root)
              (emitLeftTbl3 coins.δ) tbl3_prev b3Star).length ≤ (tbl3_prev b3Star).length +
              ((allL2Tuples A coins.r_root r1_a).filter fun x =>
                let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
                s' ≠ sL ∧ bucket8Vec (projRoot A s' + coins.δ) = b3Star).card := hstep_len
          rw [Fin.sum_univ_castSucc]
          dsimp only [Fin.val_castSucc, Fin.val_last]
          exact hstep_len'.trans (Nat.add_le_add_right hprev_len _)
    exact (hinv paramT1 le_rfl).1 tL.2
  -- Step 2: Right loop finds `entryL` in `tbl3 b3Star` and succeeds!
  set tbl3 := Fin.foldl paramT1 (fun tbl3_cur (tL' : Fin paramT1) =>
    let r1_a := coins.r1_L tL'
    let r1_b := splitR1 coins.r_root - r1_a
    let L1_a := buildL1 A tbl1 r1_a
    let L1_b := buildL1 A tbl1 r1_b
    let tbl2 := buildTbl2 A L1_a
    runFlatCursor paramCap2 L1_b tbl2 (splitR2 coins.r_root) (emitLeftTbl3 coins.δ) tbl3_cur)
    (fun _ => [])
  have hprobe_mono : ∀ v1 v2 a, a.isSome = true → (emitRightProbe t coins.δ tbl3 v1 v2 a).isSome = true :=
    fun v1 v2 a ha => listFoldl_opt_mono _ _ (fun _ x hx => by cases x with | none => simp at hx | some _ => rfl) a ha
  have hright_some : (oneOuterTrial A tbl1 t coins).isSome = true := by
    unfold oneOuterTrial
    change (Fin.foldl paramT1 (fun found (tR' : Fin paramT1) =>
      let r1_a := coins.r1_R tR'
      let r1_b := splitR1 (t34 t - coins.r_root) - r1_a
      let L1_a := buildL1 A tbl1 r1_a
      let L1_b := buildL1 A tbl1 r1_b
      let tbl2 := buildTbl2 A L1_a
      runFlatCursor paramCap2 L1_b tbl2 (splitR2 (t34 t - coins.r_root))
        (emitRightProbe t coins.δ tbl3) found) none).isSome = true
    refine finFoldl_opt_hit paramT1 tR _ (fun tR' found hfound =>
      runFlatCursor_invariant (fun f => f.isSome = true) paramCap2 _ _ _
        (emitRightProbe t coins.δ tbl3) found hfound (fun v2 _ _ _ v1 _ a ha => hprobe_mono v1 v2 a ha))
      (fun found => ?_) none
    obtain ⟨hcap_ticks, hv2_in, hv1_in⟩ :=
      side_witness_ready A (t34 t - coins.r_root) (coins.r1_R tR) w0R w1R emR hrootR
        u0R1 u0R2 u1R1 u1R2 eR1 eR2 huR_mem huR_sum hR_hit hR_uniq hR_cap1 hR_k2 hR_cap2
    rw [runFlatCursor_eq_tripleFold paramCap2 _ _ _ _ found hcap_ticks]
    unfold tripleFold
    refine listFoldl_opt_hit _ (makeEntry A (sOfPair u0R2 u1R2)) hv2_in _
      (fun v2 a ha => finFoldl_opt_mono eLeaf32.card _
        (fun j acc hacc => listFoldl_opt_mono _ _ (fun v1 => hprobe_mono v1 v2) acc hacc) a ha)
      (fun a => ?_) found
    obtain ⟨te2, hte2, he2_eq⟩ := (leafAt_bij 32 12).2.1 eR2 huR_mem.2.2.2.2.2
    refine finFoldl_opt_hit eLeaf32.card ⟨te2, by rw [eLeaf32]; exact hte2⟩ _
      (fun j acc hacc => listFoldl_opt_mono _ _ (fun v1 => hprobe_mono v1 _) acc hacc)
      (fun acc => ?_) a
    dsimp only; rw [he2_eq]
    refine listFoldl_opt_hit _ (makeEntry A (sOfPair u0R1 u1R1)) hv1_in _
      (fun v1 => hprobe_mono v1 _) (fun acc' => ?_) acc
    unfold emitRightProbe
    dsimp only
    have hcandR : addEntry (makeEntry A (sOfPair u0R1 u1R1)) (makeEntry A (sOfPair u0R2 u1R2)) = entryR := by
      rw [addEntry_makeEntry, ← sOfPair_add, huR_sum.1, huR_sum.2.1]
    rw [hcandR]
    have hb3_eq : bucket8Vec (tRoot t - projRootOfEntry entryR + coins.δ) = b3Star := hbucket
    rw [hb3_eq]
    refine listFoldl_opt_hit (tbl3 b3Star) entryL hL_in_tbl3 _
      (fun _ x hx => by cases x with | none => simp at hx | some _ => rfl)
      (fun x => ?_) acc'
    cases x with
    | some _ => rfl
    | none =>
      have hchk : checkCandPrecomp t entryL.1 entryR.1 entryL.2 entryR.2 = true :=
        checkCandPrecomp_complete A s e hs3 he3 htyp.2.2.2.2 sL sR hs_sum
      simp [hchk]
  cases hres : oneOuterTrial A tbl1 t coins with
  | none => rw [hres] at hright_some; simp at hright_some
  | some w => rw [oneOuterTrial_sound A s e huniq coins w hres]

/-! ### Part 4: Amplification Arithmetic -/

/-- `(1 - 1 / 43000) ^ 65536 ≤ 1 / 3` via `(1 - x)(1 + x) ≤ 1` and the 3-term binomial lower bound
`(1 + x) ^ n ≥ 1 + n x + (n * (n - 1) / 2) x ^ 2` (zero `Real.exp`, instant verification!). -/
theorem one_sub_pow_65536_le_third : (1 - (1 : ℝ) / 43000) ^ 65536 ≤ (1 : ℝ) / 3 := by
  have hbinom : ∀ (x : ℝ), 0 ≤ x → ∀ (n : ℕ),
      1 + (n : ℝ) * x + ((n * (n - 1) : ℕ) : ℝ) / 2 * x ^ 2 ≤ (1 + x) ^ n := by
    intro x hx n
    induction n with
    | zero => simp
    | succ n ih =>
      have hnat : ((n + 1) * n : ℕ) = n * (n - 1) + 2 * n := by
        cases n with
        | zero => simp
        | succ k => simp; ring
      have hmul : (1 + (n : ℝ) * x + ((n * (n - 1) : ℕ) : ℝ) / 2 * x ^ 2) * (1 + x) ≤
          (1 + x) ^ n * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
      rw [← pow_succ] at hmul
      have hdiff : 1 + ((n + 1 : ℕ) : ℝ) * x + (((n + 1) * n : ℕ) : ℝ) / 2 * x ^ 2 ≤
          (1 + (n : ℝ) * x + ((n * (n - 1) : ℕ) : ℝ) / 2 * x ^ 2) * (1 + x) := by
        rw [hnat]; push_cast
        have h3 : (0 : ℝ) ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 * x ^ 3 := by positivity
        nlinarith
      exact hdiff.trans hmul
  have hlow : (3 : ℝ) ≤ (1 + (1 : ℝ) / 43000) ^ 65536 := by
    have h1 := hbinom ((1 : ℝ) / 43000) (by norm_num) 65536
    have h2 : (3 : ℝ) ≤ 1 + (65536 : ℝ) * ((1 : ℝ) / 43000) +
        ((65536 * (65536 - 1) : ℕ) : ℝ) / 2 * ((1 : ℝ) / 43000) ^ 2 := by norm_num
    exact h2.trans h1
  have hprod : (1 - (1 : ℝ) / 43000) ^ 65536 * (1 + (1 : ℝ) / 43000) ^ 65536 ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hpos : (0 : ℝ) < (1 + (1 : ℝ) / 43000) ^ 65536 := by positivity
  have hdiv : (1 - (1 : ℝ) / 43000) ^ 65536 ≤ 1 / (1 + (1 : ℝ) / 43000) ^ 65536 :=
    (le_div_iff₀ hpos).2 hprod
  exact hdiv.trans (one_div_le_one_div_of_le (by norm_num) hlow)

end QL.MLKEMn256.QuantumBacktrack
