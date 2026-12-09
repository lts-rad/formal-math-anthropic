/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.QuantumBacktrack.HeapAccess
public import QL.MLKEMn256.QuantumBacktrack.RepMitMAnalysis
public import QL.MLKEMn256.MLKEMSolverEndToEnd
public import Crypto.Lang.Ops

/-!
# Word-Level Encodings, 5-Region Disjoint Heap Map, and Non-Heap Helper Procedures

Provides all pure word-level encodings, flat 5-region heap address arithmetic (all `< 2^459`,
pairwise disjoint), and non-heap executable `Crypto.Lang` helper procedures used by
`RepMitMProgram.lean`:

1. **Word-Level Encodings** (`wordOfInt`, `wordOfZMod`, `wordsOfLeaf`, `wordsOfEntry`,
   `wordsOfMatA`, `wordsOfVecT`) matching `MLKEMSolverEndToEnd` (`mlkemParsePubKeyQProc`) and
   `RepMitMSpec` bit-for-bit.
2. **Disjoint 5-Region Flat Heap Addressing** (all addresses `< 2^459 < HeapSize = 2^460`):
   - Region 1 (`tbl1`): `[0, 2^431)`, stride `512`, `3329^36` slots.
   - Region 2 (`L1_a`): `[2^431, 2^432)`, stride `1024`, up to `2^373` entries.
   - Region 3 (`L1_b`): `[2^432, 2^433)`, stride `1024`, up to `2^373` entries.
   - Region 4 (`tbl2`): `[2^434, 2^435)`, stride `2^59`, `3329^32` buckets (2-word header + `2^48` entries).
   - Region 5 (`tbl3`): `[2^458, 2^459)`, stride `16384`, `8^148` buckets (2-word header + `8` entries).
3. **Executable Helper Procedures + Exact Denotational Proofs**:
   - `nextLeafProc m W` (matches `nextLeaf m W` on ternary vectors)
   - `evalH1LProc` / `evalH1RProc` (matches `h1L` / `h1R`)
   - `precompAsProc` (matches `makeEntry A (sOfPair u0 u1)`)
   - `evalH2Proc` (matches `h2OfEntry`)
   - `addEntryProc` (matches `addEntry`)
   - `addrTbl1Proc`, `addrL1aProc`, `addrL1bProc`, `addrTbl2Proc`, `addrTbl3Proc`
   - `checkCandPrecompProc` (matches `checkCandPrecomp`)
-/

public section

namespace QL.MLKEMn256.QuantumBacktrack

open scoped BigOperators
open Crypto Crypto.Lang QL.Minimal QL.Minimal.MLKEMLike QL.P01 QL.MLWE QL.KEM Matrix

/-! ### Part 1: Canonical Word-Level Encodings -/

/-- Signed 64-bit two's-complement word encoding of `z : ℤ`. -/
@[expose] def wordOfInt (z : ℤ) : Crypto.Word := BitVec.ofInt 64 z

/-- Canonical unsigned 64-bit word encoding (`< 3329`) of `z : ZMod 3329`. -/
@[expose] def wordOfZMod (z : ZMod 3329) : Crypto.Word := BitVec.ofNat 64 z.val

lemma wordOfInt_zero : wordOfInt 0 = 0#64 := rfl
lemma wordOfInt_one : wordOfInt 1 = 1#64 := rfl
lemma wordOfInt_neg_one : wordOfInt (-1) = 0#64 - 1#64 := by decide

lemma wordOfInt_add (a b : ℤ) : wordOfInt (a + b) = wordOfInt a + wordOfInt b := by
  unfold wordOfInt; rw [BitVec.ofInt_add]

lemma wordOfZMod_toNat (z : ZMod 3329) : (wordOfZMod z).toNat = z.val := by
  unfold wordOfZMod
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans z.val_lt (by decide))]

lemma wordOfZMod_lt (z : ZMod 3329) : (wordOfZMod z).toNat < 3329 := by
  rw [wordOfZMod_toNat]; exact z.val_lt

lemma wordOfZMod_ofNat_mod (n : ℕ) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n % 3329#64 = wordOfZMod (n : ZMod 3329) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, show (3329 : ℕ) % 2 ^ 64 = 3329 by decide,
    wordOfZMod_toNat, ZMod.val_natCast]

lemma wordOfZMod_add_fast (a b : ZMod 3329) :
    (let s := wordOfZMod a + wordOfZMod b
     if s < 3329#64 then s else s - 3329#64) = wordOfZMod (a + b) := by
  dsimp only
  have ha : (wordOfZMod a).toNat = a.val := wordOfZMod_toNat a
  have hb : (wordOfZMod b).toNat = b.val := wordOfZMod_toNat b
  have ha_lt : a.val < 3329 := a.val_lt
  have hb_lt : b.val < 3329 := b.val_lt
  have hs_nat : (wordOfZMod a + wordOfZMod b).toNat = a.val + b.val := by
    rw [BitVec.toNat_add, ha, hb, show 2 ^ wordBits = 2 ^ 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [wordOfZMod_toNat, ZMod.val_add]
  have h3329 : (3329#64 : Crypto.Word).toNat = 3329 := by decide
  by_cases hlt : a.val + b.val < 3329
  · have hlt' : wordOfZMod a + wordOfZMod b < 3329#64 := by
      rw [BitVec.lt_def, hs_nat, h3329]; exact hlt
    rw [ite_eq_left hlt', hs_nat, Nat.mod_eq_of_lt hlt]
  · have hge' : ¬(wordOfZMod a + wordOfZMod b < 3329#64) := by
      rw [BitVec.lt_def, hs_nat, h3329]; omega
    rw [ite_eq_right hge']
    rw [BitVec.toNat_sub, hs_nat, h3329, show 2 ^ wordBits = 2 ^ 64 from rfl]
    have hmod1 : (2 ^ 64 - 3329 + (a.val + b.val)) % 2 ^ 64 = a.val + b.val - 3329 := by omega
    have hmod2 : (a.val + b.val) % 3329 = a.val + b.val - 3329 := by omega
    rw [hmod1, hmod2]

lemma wordOfZMod_sub_fast (a b : ZMod 3329) :
    (let s := wordOfZMod a + 3329#64 - wordOfZMod b
     if s < 3329#64 then s else s - 3329#64) = wordOfZMod (a - b) := by
  dsimp only
  have ha : (wordOfZMod a).toNat = a.val := wordOfZMod_toNat a
  have hb : (wordOfZMod b).toNat = b.val := wordOfZMod_toNat b
  have ha_lt : a.val < 3329 := a.val_lt
  have hb_lt : b.val < 3329 := b.val_lt
  have hs_nat : (wordOfZMod a + 3329#64 - wordOfZMod b).toNat = a.val + 3329 - b.val := by
    have hadd : (wordOfZMod a + 3329#64).toNat = a.val + 3329 := by
      rw [BitVec.toNat_add, ha, show (3329#64 : Crypto.Word).toNat = 3329 by decide,
        show 2 ^ wordBits = 2 ^ 64 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub, hadd, hb, show 2 ^ wordBits = 2 ^ 64 from rfl]; omega
  have hval_sub : (a - b).val = (a.val + 3329 - b.val) % 3329 := by
    have hcast : ((a.val + 3329 - b.val : ℕ) : ZMod 3329) = a - b := by
      have hge : b.val ≤ a.val + 3329 := by omega
      rw [Nat.cast_sub hge, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_self, add_zero]
    rw [← hcast, ZMod.val_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [wordOfZMod_toNat, hval_sub]
  have h3329 : (3329#64 : Crypto.Word).toNat = 3329 := by decide
  by_cases hlt : a.val + 3329 - b.val < 3329
  · have hlt' : wordOfZMod a + 3329#64 - wordOfZMod b < 3329#64 := by
      rw [BitVec.lt_def, hs_nat, h3329]; exact hlt
    rw [ite_eq_left hlt', hs_nat, Nat.mod_eq_of_lt hlt]
  · have hge' : ¬(wordOfZMod a + 3329#64 - wordOfZMod b < 3329#64) := by
      rw [BitVec.lt_def, hs_nat, h3329]; omega
    rw [ite_eq_right hge', BitVec.toNat_sub, hs_nat, h3329, show 2 ^ wordBits = 2 ^ 64 from rfl]
    omega

/-- Word encoding of a ternary leaf `u : Fin m → ℤ`. -/
@[expose] def wordsOfLeaf {m : ℕ} (u : Fin m → ℤ) : Fin m → Crypto.Word :=
  fun i => wordOfInt (u i)

/-- Word encoding of a `Fin 2 → Fin k → ZMod 3329` hash vector (`2 * k` words). -/
@[expose] def wordsOfHash {k : ℕ} (h : Fin 2 → Fin k → ZMod 3329) : Fin (2 * k) → Crypto.Word :=
  fun idx =>
    have hk : 0 < k := by cases k with | zero => exact absurd idx.2 (by simp) | succ _ => exact Nat.succ_pos _
    wordOfZMod (h ⟨idx.1 / k, Nat.div_lt_of_lt_mul (by have := idx.2; omega)⟩ ⟨idx.1 % k, Nat.mod_lt _ hk⟩)

/-- Flat `1024`-word encoding of `e : MitMEntry`: `s` (`512` signed words) then `As` (`512` mod-3329 words). -/
@[expose] noncomputable def wordsOfEntry (e : MitMEntry) : Fin 1024 → Crypto.Word := fun idx =>
  if h : idx.1 < 512 then
    wordOfInt ((e.1 ⟨idx.1 / 256, by omega⟩).coefficients ⟨idx.1 % 256, Nat.mod_lt _ (by omega)⟩)
  else
    wordOfZMod ((e.2 ⟨(idx.1 - 512) / 256, by omega⟩).coefficients ⟨(idx.1 - 512) % 256, Nat.mod_lt _ (by omega)⟩)

/-- Flat `1024`-word encoding of `A : Matrix (Fin 2) (Fin 2) (NegacyclicMod 256 3329)` matching
`mlkemParsePubKeyQProc`. -/
@[expose] noncomputable def wordsOfMatA (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)) :
    Fin (2 * (2 * 256)) → Crypto.Word := fun idx =>
  wordOfZMod ((A ⟨idx.1 / 512, by omega⟩ ⟨(idx.1 % 512) / 256, by omega⟩).coefficients
    ⟨idx.1 % 256, Nat.mod_lt _ (by omega)⟩)

/-- Flat `512`-word encoding of `t : Fin 2 → NegacyclicMod 256 3329` matching `mlkemParsePubKeyQProc`. -/
@[expose] noncomputable def wordsOfVecT (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329) :
    Fin (2 * 256) → Crypto.Word := fun idx =>
  wordOfZMod ((t ⟨idx.1 / 256, by omega⟩).coefficients ⟨idx.1 % 256, Nat.mod_lt _ (by omega)⟩)

/-- Exact match between `mlkemParsePubKeyQProc_on_keyCoins` output `A'` and `wordsOfMatA (matrixOf key.A)`. -/
lemma parsedA_eq_wordsOfMatA (key : Key512)
    (A' : Fin (2 * (2 * 256)) → Crypto.Word)
    (hA : ∀ idx : Fin (2 * (2 * 256)),
      let idx' : Fin (2 * 2 * 256) := ⟨idx.1, by have := idx.2; omega⟩
      A' idx = BitVec.ofInt 64 ((key.A idx'.divNat.divNat idx'.divNat.modNat idx'.modNat : ℕ) : ℤ)) :
    A' = wordsOfMatA (matrixOf key.A) := by
  funext idx
  rw [hA idx]
  unfold wordsOfMatA wordOfZMod
  simp only [Fin.divNat, Fin.modNat]
  set r0 : Fin 2 := ⟨idx.1 / 512, by omega⟩
  set r1 : Fin 2 := ⟨(idx.1 % 512) / 256, by omega⟩
  set c0 : Fin 256 := ⟨idx.1 % 256, Nat.mod_lt _ (by omega)⟩
  have h1 : (⟨idx.1 / 256 / 2, by omega⟩ : Fin 2) = r0 := Fin.ext (by dsimp [r0]; omega)
  have h2 : (⟨idx.1 / 256 % 2, by omega⟩ : Fin 2) = r1 := Fin.ext (by dsimp [r1]; omega)
  rw [h1, h2]
  have hA_coeff : ((matrixOf key.A) r0 r1).coefficients c0 = ((key.A r0 r1 c0).1 : ZMod 3329) := by
    simp only [matrixOf, matOfRows, Minimal.rows, Matrix.of_apply, Negacyclic.coefficients_reduce,
      Negacyclic.coefficients_ofCoefficients, Int.cast_natCast]
    have hdiv : (finProdFinEquiv (r0, r1)).divNat = r0 := by
      apply Fin.ext; simp [Fin.divNat, finProdFinEquiv]; omega
    have hmod : (finProdFinEquiv (r0, r1)).modNat = r1 := by
      apply Fin.ext; simp [Fin.modNat, finProdFinEquiv]; omega
    rw [hdiv, hmod]
  rw [hA_coeff, ZMod.val_natCast, Nat.mod_eq_of_lt (key.A r0 r1 c0).isLt]
  exact BitVec.ofInt_natCast 64 _

/-- Exact match between `mlkemParsePubKeyQProc_on_keyCoins` output `t'` and
`wordsOfVecT (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e))`. -/
lemma parsedT_eq_wordsOfVecT (key : Key512)
    (t' : Fin (2 * 256) → Crypto.Word)
    (ht : ∀ idx : Fin (2 * 256), t' idx = BitVec.ofInt 64 (key.t idx.divNat idx.modNat)) :
    t' = wordsOfVecT (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) := by
  funext idx
  rw [ht idx]
  unfold wordsOfVecT wordOfZMod
  simp only [Fin.divNat, Fin.modNat]
  set r : Fin 2 := ⟨idx.1 / 256, by omega⟩
  set k : Fin (2 ^ 8) := ⟨idx.1 % 256, Nat.mod_lt _ (by omega)⟩
  have hmat_eq : ((matrixOf key.A *ᵥ reduceVector 3329 (polys key.s)) r).coefficients k =
      ((Minimal.negacyclicMulVec key.A key.s r k : ℤ) : ZMod 3329) := by
    have hA_coeff : ∀ col l, ((matrixOf key.A) r col).coefficients l = ((key.A r col l).1 : ZMod 3329) := by
      intro col l
      simp only [matrixOf, matOfRows, Minimal.rows, Matrix.of_apply, Negacyclic.coefficients_reduce,
        Negacyclic.coefficients_ofCoefficients, Int.cast_natCast]
      have hdiv : (finProdFinEquiv (r, col)).divNat = r := by
        apply Fin.ext; simp [Fin.divNat, finProdFinEquiv]; omega
      have hmod : (finProdFinEquiv (r, col)).modNat = col := by
        apply Fin.ext; simp [Fin.modNat, finProdFinEquiv]; omega
      rw [hdiv, hmod]
    have hmul_col : ∀ col : Fin 2,
        ((matrixOf key.A) r col * reduceVector 3329 (polys key.s) col).coefficients k =
          ((Minimal.negacyclic (fun j => (key.A r col j : ℤ)) (key.s col) k : ℤ) : ZMod 3329) := by
      intro col
      rw [Negacyclic.coefficients_mul]
      simp only [Minimal.negacyclic, Int.cast_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hA_coeff col l, reduceVector, polys, Negacyclic.coefficients_reduce,
        Negacyclic.coefficients_ofCoefficients]
      split_ifs <;> simp
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, Pi.add_apply, hmul_col 0, hmul_col 1]
    simp only [Minimal.negacyclicMulVec, Fin.sum_univ_two, Int.cast_add]
  have hmod : ((MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e) r).coefficients k) =
      ((key.t r k : ℤ) : ZMod 3329) := by
    have hdef : key.t r k = (Minimal.negacyclicMulVec key.A key.s r k + key.e r k) % 3329 := rfl
    rw [hdef]
    have hmod_zmod : (((Minimal.negacyclicMulVec key.A key.s r k + key.e r k) % 3329 : ℤ) : ZMod 3329) =
        ((Minimal.negacyclicMulVec key.A key.s r k : ℤ) : ZMod 3329) + ((key.e r k : ℤ) : ZMod 3329) := by
      have hdiv := Int.emod_add_mul_ediv (Minimal.negacyclicMulVec key.A key.s r k + key.e r k) 3329
      have hc := congrArg (fun z : ℤ => (z : ZMod 3329)) hdiv
      simp only [Int.cast_add, Int.cast_mul, show ((3329 : ℤ) : ZMod 3329) = 0 by decide,
        zero_mul, add_zero] at hc
      exact hc
    rw [hmod_zmod, MLWE.sample, Pi.add_apply, map_add, Pi.add_apply, hmat_eq]
    simp only [reduceVector, polys, Negacyclic.coefficients_reduce, Negacyclic.coefficients_ofCoefficients]
  have ht_nn : 0 ≤ key.t r k := Int.emod_nonneg _ (by decide)
  have ht_lt : key.t r k < 3329 := Int.emod_lt_of_pos _ (by decide)
  set tv := key.t r k
  have htv_eq : tv = (tv.toNat : ℤ) := (Int.toNat_of_nonneg ht_nn).symm
  rw [hmod, htv_eq, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  exact BitVec.ofInt_natCast 64 _

/-! ### Part 2: 5-Region Disjoint Flat Heap Addressing (all `< 2^459`) -/

/-- Horner index base `B` of a `K`-digit sequence `d : Fin K → ℕ`. -/
@[expose] def hornerIdx (B : ℕ) {K : ℕ} (d : Fin K → ℕ) : ℕ :=
  Fin.foldl K (fun acc i => acc * B + d i) 0

lemma hornerIdx_lt (B : ℕ) {K : ℕ} (d : Fin K → ℕ) (hd : ∀ i, d i < B) :
    hornerIdx B d < B ^ K := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ K),
      Fin.foldl k (fun acc (i : Fin k) => acc * B + d ⟨i.1, by omega⟩) 0 < B ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.foldl_succ_last]
      have h1 := ih (by omega)
      have h2 := hd ⟨k, by omega⟩
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [pow_succ]
      set prev := Fin.foldl k (fun acc (i : Fin k) => acc * B + d ⟨i.1, by omega⟩) 0
      have h3 : (prev + 1) * B ≤ B ^ k * B := Nat.mul_le_mul_right B h1
      rw [Nat.add_mul, Nat.one_mul] at h3
      omega
  have hB0 : K = 0 ∨ 0 < K := Nat.eq_zero_or_pos K
  rcases hB0 with rfl | hpos
  · simp [hornerIdx]
  · exact hgen K le_rfl

lemma hornerIdx_inj (B : ℕ) {K : ℕ} {d₁ d₂ : Fin K → ℕ}
    (h1 : ∀ i, d₁ i < B) (h2 : ∀ i, d₂ i < B)
    (heq : hornerIdx B d₁ = hornerIdx B d₂) : d₁ = d₂ := by
  have hB : K = 0 ∨ 0 < B := by
    cases K with
    | zero => exact Or.inl rfl
    | succ _ => exact Or.inr (Nat.pos_of_ne_zero (by have := h1 ⟨0, Nat.succ_pos _⟩; omega))
  rcases hB with rfl | hBpos
  · funext i; exact Fin.elim0 i
  have hgen : ∀ (k : ℕ) (hk : k ≤ K),
      Fin.foldl k (fun acc (i : Fin k) => acc * B + d₁ ⟨i.1, by omega⟩) 0 =
      Fin.foldl k (fun acc (i : Fin k) => acc * B + d₂ ⟨i.1, by omega⟩) 0 →
      ∀ j : Fin k, d₁ ⟨j.1, by omega⟩ = d₂ ⟨j.1, by omega⟩ := by
    intro k hk
    induction k with
    | zero => intro _ j; exact Fin.elim0 j
    | succ k ih =>
      intro hfold j
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last] at hfold
      dsimp only [Fin.val_castSucc, Fin.val_last] at hfold
      set a1 := Fin.foldl k (fun acc (i : Fin k) => acc * B + d₁ ⟨i.1, by omega⟩) 0
      set a2 := Fin.foldl k (fun acc (i : Fin k) => acc * B + d₂ ⟨i.1, by omega⟩) 0
      have hd1 := h1 ⟨k, by omega⟩
      have hd2 := h2 ⟨k, by omega⟩
      have hmod : (a1 * B + d₁ ⟨k, by omega⟩) % B = (a2 * B + d₂ ⟨k, by omega⟩) % B :=
        congrArg (· % B) hfold
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at hmod
      have ha_eq : a1 = a2 := by
        have : a1 * B = a2 * B := by omega
        exact Nat.eq_of_mul_eq_mul_right hBpos this
      by_cases hjk : j.1 < k
      · exact ih (by omega) ha_eq ⟨j.1, hjk⟩
      · have he : j.1 = k := by omega
        simpa only [he] using hmod
  funext j
  exact hgen K le_rfl heq j

/-- Opaque region base constants (non-`abbrev` so `2^431`..`2^458` never blow up `whnf`). -/
@[expose] def baseL1a : ℕ := 2 ^ 431
@[expose] def baseL1b : ℕ := 2 ^ 432
@[expose] def baseTbl2 : ℕ := 2 ^ 434
@[expose] def baseTbl3 : ℕ := 2 ^ 458

lemma baseL1a_eq : baseL1a = 2 ^ 431 := rfl
lemma baseL1b_eq : baseL1b = 2 ^ 432 := rfl
lemma baseTbl2_eq : baseTbl2 = 2 ^ 434 := rfl
lemma baseTbl3_eq : baseTbl3 = 2 ^ 458 := rfl

/-- Single-limb `vec 8` constant helper (exact `natOfWords = v * 2 ^ (64 * limb)`). -/
@[expose] def singleLimb8 (limb : Fin 8) (v : Crypto.Word) : Fin 8 → Crypto.Word :=
  fun i => if i = limb then v else 0#64

lemma natOfWords_singleLimb8 (limb : Fin 8) (v : Crypto.Word) :
    natOfWords (singleLimb8 limb v) = 2 ^ (64 * limb.1) * v.toNat := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ 8),
      wordsNum (List.ofFn fun i : Fin k => singleLimb8 limb v ⟨i.1, by omega⟩) =
        if limb.1 < k then 2 ^ (64 * limb.1) * v.toNat else 0 := by
    intro k hk
    induction k with
    | zero => simp [wordsNum]
    | succ k ih =>
      have hlist : (List.ofFn fun i : Fin (k + 1) => singleLimb8 limb v ⟨i.1, by omega⟩) =
          (List.ofFn fun i : Fin k => singleLimb8 limb v ⟨i.1, by omega⟩) ++
            [singleLimb8 limb v ⟨k, by omega⟩] := by
        apply List.ext_getElem (by simp)
        intro j h1 h2
        simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
        by_cases hj : j < k
        · simp [hj]
        · have : j = k := by simp at h1; omega
          subst this; simp
      rw [hlist, wordsNum_append_single, List.length_ofFn, ih (by omega)]
      by_cases hlt : limb.1 < k
      · have hne : (⟨k, by omega⟩ : Fin 8) ≠ limb := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [hlt, show limb.1 < k + 1 by omega, singleLimb8, hne]
      · by_cases heq : limb.1 = k
        · have hfeq : (⟨k, by omega⟩ : Fin 8) = limb := Fin.ext heq.symm
          simp [hlt, show limb.1 < k + 1 by omega, singleLimb8, hfeq, heq]
        · have hne : (⟨k, by omega⟩ : Fin 8) ≠ limb := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [hlt, show ¬(limb.1 < k + 1) by omega, singleLimb8, hne]
  simpa [natOfWords, limb.2] using hgen 8 le_rfl

@[expose] def wordsBaseL1a : Fin 8 → Crypto.Word := singleLimb8 6 (BitVec.ofNat 64 (2 ^ 47))
@[expose] def wordsBaseL1b : Fin 8 → Crypto.Word := singleLimb8 6 (BitVec.ofNat 64 (2 ^ 48))
@[expose] def wordsBaseTbl2 : Fin 8 → Crypto.Word := singleLimb8 6 (BitVec.ofNat 64 (2 ^ 50))
@[expose] def wordsBaseTbl3 : Fin 8 → Crypto.Word := singleLimb8 7 (BitVec.ofNat 64 (2 ^ 10))
@[expose] def wordsCap1 : Fin 8 → Crypto.Word := singleLimb8 5 (BitVec.ofNat 64 (2 ^ 53))

lemma natOfWords_wordsBaseL1a : natOfWords wordsBaseL1a = baseL1a := by
  rw [wordsBaseL1a, natOfWords_singleLimb8, baseL1a_eq]
  change 2 ^ (64 * 6) * (BitVec.ofNat 64 (2 ^ 47)).toNat = 2 ^ 431
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), ← pow_add]

lemma natOfWords_wordsBaseL1b : natOfWords wordsBaseL1b = baseL1b := by
  rw [wordsBaseL1b, natOfWords_singleLimb8, baseL1b_eq]
  change 2 ^ (64 * 6) * (BitVec.ofNat 64 (2 ^ 48)).toNat = 2 ^ 432
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), ← pow_add]

lemma natOfWords_wordsBaseTbl2 : natOfWords wordsBaseTbl2 = baseTbl2 := by
  rw [wordsBaseTbl2, natOfWords_singleLimb8, baseTbl2_eq]
  change 2 ^ (64 * 6) * (BitVec.ofNat 64 (2 ^ 50)).toNat = 2 ^ 434
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), ← pow_add]

lemma natOfWords_wordsBaseTbl3 : natOfWords wordsBaseTbl3 = baseTbl3 := by
  rw [wordsBaseTbl3, natOfWords_singleLimb8, baseTbl3_eq]
  change 2 ^ (64 * 7) * (BitVec.ofNat 64 (2 ^ 10)).toNat = 2 ^ 458
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), ← pow_add]

lemma natOfWords_wordsCap1 : natOfWords wordsCap1 = paramCap1 := by
  rw [wordsCap1, natOfWords_singleLimb8, paramCap1]
  change 2 ^ (64 * 5) * (BitVec.ofNat 64 (2 ^ 53)).toNat = 2 ^ 373
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), ← pow_add]

/-- Exact slot indices & flat heap addresses for the 5 disjoint regions. -/
@[expose] def idxTbl1 (k : Fin 2 → Fin 18 → ZMod 3329) : ℕ :=
  hornerIdx 3329 (fun c : Fin 36 => (k ⟨c.1 / 18, by omega⟩ ⟨c.1 % 18, Nat.mod_lt _ (by omega)⟩).val)

@[expose] def addrTbl1 (k : Fin 2 → Fin 18 → ZMod 3329) : ℕ := 512 * idxTbl1 k

@[expose] def addrL1a (i : ℕ) : ℕ := baseL1a + 1024 * i
@[expose] def addrL1b (i : ℕ) : ℕ := baseL1b + 1024 * i

@[expose] def idxTbl2 (b2 : Fin 2 → Fin 16 → ZMod 3329) : ℕ :=
  hornerIdx 3329 (fun c : Fin 32 => (b2 ⟨c.1 / 16, by omega⟩ ⟨c.1 % 16, Nat.mod_lt _ (by omega)⟩).val)

@[expose] def addrTbl2 (b2 : Fin 2 → Fin 16 → ZMod 3329) : ℕ := baseTbl2 + 2 ^ 59 * idxTbl2 b2

@[expose] def idxTbl3 (b3 : Fin 2 → Fin 74 → Fin 8) : ℕ :=
  hornerIdx 8 (fun c : Fin 148 => (b3 ⟨c.1 / 74, by omega⟩ ⟨c.1 % 74, Nat.mod_lt _ (by omega)⟩).val)

@[expose] def addrTbl3 (b3 : Fin 2 → Fin 74 → Fin 8) : ℕ := baseTbl3 + 16384 * idxTbl3 b3

lemma idxTbl1_lt (k : Fin 2 → Fin 18 → ZMod 3329) : idxTbl1 k < 3329 ^ 36 :=
  hornerIdx_lt 3329 _ fun _ => ZMod.val_lt _

lemma idxTbl1_inj {k₁ k₂ : Fin 2 → Fin 18 → ZMod 3329} (h : idxTbl1 k₁ = idxTbl1 k₂) : k₁ = k₂ := by
  have hd := hornerIdx_inj 3329 (fun _ => ZMod.val_lt _) (fun _ => ZMod.val_lt _) h
  funext i j
  have hc := congrFun hd ⟨i.1 * 18 + j.1, by omega⟩
  have hi : (⟨(i.1 * 18 + j.1) / 18, by omega⟩ : Fin 2) = i := Fin.ext (by dsimp; omega)
  have hj : (⟨(i.1 * 18 + j.1) % 18, by omega⟩ : Fin 18) = j := Fin.ext (by dsimp; omega)
  rw [hi, hj] at hc
  exact ZMod.val_injective 3329 hc

lemma idxTbl2_lt (b2 : Fin 2 → Fin 16 → ZMod 3329) : idxTbl2 b2 < 3329 ^ 32 :=
  hornerIdx_lt 3329 _ fun _ => ZMod.val_lt _

lemma idxTbl2_inj {b₁ b₂ : Fin 2 → Fin 16 → ZMod 3329} (h : idxTbl2 b₁ = idxTbl2 b₂) : b₁ = b₂ := by
  have hd := hornerIdx_inj 3329 (fun _ => ZMod.val_lt _) (fun _ => ZMod.val_lt _) h
  funext i j
  have hc := congrFun hd ⟨i.1 * 16 + j.1, by omega⟩
  have hi : (⟨(i.1 * 16 + j.1) / 16, by omega⟩ : Fin 2) = i := Fin.ext (by dsimp; omega)
  have hj : (⟨(i.1 * 16 + j.1) % 16, by omega⟩ : Fin 16) = j := Fin.ext (by dsimp; omega)
  rw [hi, hj] at hc
  exact ZMod.val_injective 3329 hc

lemma idxTbl3_lt (b3 : Fin 2 → Fin 74 → Fin 8) : idxTbl3 b3 < 2 ^ 444 := by
  have h1 : idxTbl3 b3 < 8 ^ 148 := hornerIdx_lt 8 _ fun _ => (b3 _ _).isLt
  have h2 : (8 : ℕ) ^ 148 = 2 ^ 444 := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
  rwa [h2] at h1

lemma idxTbl3_inj {b₁ b₂ : Fin 2 → Fin 74 → Fin 8} (h : idxTbl3 b₁ = idxTbl3 b₂) : b₁ = b₂ := by
  have hd := hornerIdx_inj 8 (fun _ => (b₁ _ _).isLt) (fun _ => (b₂ _ _).isLt) h
  funext i j
  have hc := congrFun hd ⟨i.1 * 74 + j.1, by omega⟩
  have hi : (⟨(i.1 * 74 + j.1) / 74, by omega⟩ : Fin 2) = i := Fin.ext (by dsimp; omega)
  have hj : (⟨(i.1 * 74 + j.1) % 74, by omega⟩ : Fin 74) = j := Fin.ext (by dsimp; omega)
  rw [hi, hj] at hc
  exact Fin.ext hc

private lemma pow3329_36_lt : 3329 ^ 36 < 2 ^ 422 := by
  have h1 : 3329 ^ 18 < 2 ^ 211 := by norm_num
  have h2 : (3329 ^ 18) ^ 2 < (2 ^ 211) ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
  rw [← pow_mul, ← pow_mul] at h2
  exact h2

private lemma pow3329_32_lt : 3329 ^ 32 < 2 ^ 375 := by
  have ha : 3329 ^ 16 < 19 * 2 ^ 183 := by norm_num
  have hb : (19 * 2 ^ 183) * (19 * 2 ^ 183) < 2 ^ 375 := by
    have hc : 19 * 19 < 2 ^ 9 := by decide
    calc (19 * 2 ^ 183) * (19 * 2 ^ 183) = (19 * 19) * (2 ^ 183 * 2 ^ 183) := by ring
      _ < 2 ^ 9 * (2 ^ 183 * 2 ^ 183) := Nat.mul_lt_mul_of_pos_right hc (by positivity)
      _ = 2 ^ 375 := by rw [← pow_add, ← pow_add]
  have h4 := (Nat.mul_lt_mul'' ha ha).trans hb
  rwa [← pow_add] at h4

lemma addrTbl1_end_lt (k : Fin 2 → Fin 18 → ZMod 3329) : addrTbl1 k + 512 ≤ baseL1a := by
  unfold addrTbl1
  have h1 : idxTbl1 k + 1 ≤ 2 ^ 422 := (idxTbl1_lt k).trans pow3329_36_lt
  rw [baseL1a_eq]
  calc 512 * idxTbl1 k + 512 = 512 * (idxTbl1 k + 1) := by ring
    _ ≤ 2 ^ 9 * 2 ^ 422 := Nat.mul_le_mul_left 512 h1
    _ = 2 ^ 431 := by rw [← pow_add]

lemma addrL1a_end_lt {i : ℕ} (hi : i < paramCap1) : addrL1a i + 1024 ≤ baseL1b := by
  unfold addrL1a
  rw [baseL1a_eq, baseL1b_eq]
  have h1 : 1024 * (i + 1) ≤ 2 ^ 383 := by
    calc 1024 * (i + 1) ≤ 2 ^ 10 * 2 ^ 373 := Nat.mul_le_mul_left 1024 hi
      _ = 2 ^ 383 := by rw [← pow_add]
  have h2 : 2 ^ 383 ≤ 2 ^ 431 := Nat.pow_le_pow_right (by decide) (by decide)
  have h3 : 2 ^ 431 + 2 ^ 431 = 2 ^ 432 := by
    rw [show (432 : ℕ) = 431 + 1 from rfl, pow_succ]; ring
  calc 2 ^ 431 + 1024 * i + 1024 = 2 ^ 431 + 1024 * (i + 1) := by ring
    _ ≤ 2 ^ 431 + 2 ^ 431 := Nat.add_le_add_left (h1.trans h2) _
    _ = 2 ^ 432 := h3

lemma addrL1b_end_lt {i : ℕ} (hi : i < paramCap1) : addrL1b i + 1024 ≤ baseTbl2 := by
  unfold addrL1b
  rw [baseL1b_eq, baseTbl2_eq]
  have h1 : 1024 * (i + 1) ≤ 2 ^ 383 := by
    calc 1024 * (i + 1) ≤ 2 ^ 10 * 2 ^ 373 := Nat.mul_le_mul_left 1024 hi
      _ = 2 ^ 383 := by rw [← pow_add]
  have h2 : 2 ^ 383 ≤ 2 ^ 432 := Nat.pow_le_pow_right (by decide) (by decide)
  have h3 : 2 ^ 432 + 2 ^ 432 ≤ 2 ^ 434 := by
    have : 2 ^ 432 + 2 ^ 432 = 2 ^ 433 := by rw [show (433 : ℕ) = 432 + 1 from rfl, pow_succ]; ring
    rw [this]; exact Nat.pow_le_pow_right (by decide) (by decide)
  calc 2 ^ 432 + 1024 * i + 1024 = 2 ^ 432 + 1024 * (i + 1) := by ring
    _ ≤ 2 ^ 432 + 2 ^ 432 := Nat.add_le_add_left (h1.trans h2) _
    _ ≤ 2 ^ 434 := h3

lemma addrTbl2_end_lt (b2 : Fin 2 → Fin 16 → ZMod 3329) : addrTbl2 b2 + 2 ^ 59 ≤ baseTbl3 := by
  unfold addrTbl2
  rw [baseTbl2_eq, baseTbl3_eq]
  have h1 : idxTbl2 b2 + 1 ≤ 2 ^ 375 := (idxTbl2_lt b2).trans pow3329_32_lt
  have h2 : 2 ^ 59 * (idxTbl2 b2 + 1) ≤ 2 ^ 434 := by
    calc 2 ^ 59 * (idxTbl2 b2 + 1) ≤ 2 ^ 59 * 2 ^ 375 := Nat.mul_le_mul_left _ h1
      _ = 2 ^ 434 := by rw [← pow_add]
  have h3 : 2 ^ 434 + 2 ^ 434 ≤ 2 ^ 458 := by
    have : 2 ^ 434 + 2 ^ 434 = 2 ^ 435 := by rw [show (435 : ℕ) = 434 + 1 from rfl, pow_succ]; ring
    rw [this]; exact Nat.pow_le_pow_right (by decide) (by decide)
  calc 2 ^ 434 + 2 ^ 59 * idxTbl2 b2 + 2 ^ 59 = 2 ^ 434 + 2 ^ 59 * (idxTbl2 b2 + 1) := by ring
    _ ≤ 2 ^ 434 + 2 ^ 434 := Nat.add_le_add_left h2 _
    _ ≤ 2 ^ 458 := h3

lemma addrTbl3_end_lt (b3 : Fin 2 → Fin 74 → Fin 8) : addrTbl3 b3 + 16384 ≤ 2 ^ 459 := by
  unfold addrTbl3
  rw [baseTbl3_eq]
  have h1 : idxTbl3 b3 + 1 ≤ 2 ^ 444 := idxTbl3_lt b3
  have h2 : 16384 * (idxTbl3 b3 + 1) ≤ 2 ^ 458 := by
    calc 16384 * (idxTbl3 b3 + 1) ≤ 2 ^ 14 * 2 ^ 444 := Nat.mul_le_mul_left 16384 h1
      _ = 2 ^ 458 := by rw [← pow_add]
  have h3 : 2 ^ 458 + 2 ^ 458 = 2 ^ 459 := by
    rw [show (459 : ℕ) = 458 + 1 from rfl, pow_succ]; ring
  calc 2 ^ 458 + 16384 * idxTbl3 b3 + 16384 = 2 ^ 458 + 16384 * (idxTbl3 b3 + 1) := by ring
    _ ≤ 2 ^ 458 + 2 ^ 458 := Nat.add_le_add_left h2 _
    _ = 2 ^ 459 := h3

lemma baseL1a_lt_baseL1b : baseL1a < baseL1b := by
  rw [baseL1a_eq, baseL1b_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
lemma baseL1b_lt_baseTbl2 : baseL1b < baseTbl2 := by
  rw [baseL1b_eq, baseTbl2_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
lemma baseTbl2_lt_baseTbl3 : baseTbl2 < baseTbl3 := by
  rw [baseTbl2_eq, baseTbl3_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
lemma baseTbl3_lt_bound459 : baseTbl3 < 2 ^ 459 := by
  rw [baseTbl3_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)

/-! ### Part 3: Executable Non-Heap Helper Procedures + Exact Denotations -/

/-- Exact `O(m)` lexicographic ternary leaf successor matching `nextLeaf m W`. -/
@[expose] proc nextLeafProc (m W : ℕ)
    (var u : vec m)
    (var wt : vec 1)
    (var ok : vec 1)
    using Arity.empty.withCoin.qsig :=
  ok[0] := 0
  for revIdx in range m do
    if ok[0] = 0 then
      let i := m - 1 - revIdx
      let ui := u[i]
      if ui = 0 then
        if wt[0] < W then
          u[i] := 1
          wt[0] := wt[0] + 1
          ok[0] := 1
      else
        if ui = 1 then
          u[i] := 0 - 1
          ok[0] := 1
        else
          u[i] := 0
          wt[0] := wt[0] - 1

private def nextLeafWordStep (m W : ℕ)
    (st : (Fin m → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit)
    (revIdx : Fin m) :
    (Fin m → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit :=
  if st.2.2.1 0 = 0#64 then
    let i : Fin m := ⟨m - 1 - revIdx.1, by omega⟩
    let ui := st.1 i
    if ui = 0#64 then
      if st.2.1 0 < BitVec.ofNat 64 W then
        (Function.update st.1 i 1#64, Function.update st.2.1 0 (st.2.1 0 + 1#64),
         Function.update st.2.2.1 0 1#64, ())
      else st
    else if ui = 1#64 then
      (Function.update st.1 i (0#64 - 1#64), st.2.1, Function.update st.2.2.1 0 1#64, ())
    else
      (Function.update st.1 i 0#64, Function.update st.2.1 0 (st.2.1 0 - 1#64), st.2.2.1, ())
  else st

theorem den_nextLeafProc (m W : ℕ) (hW : W < 2 ^ 63)
    (u : Fin m → ℤ) (hu : ∀ i, (u i).natAbs ≤ 1)
    (wt : ℕ) (hwt : wt = hammingWt u) (hwt_le : wt ≤ W)
    (ok0 : Fin 1 → Crypto.Word) :
    let res := nextLeaf m W u wt
    ⟦nextLeafProc m W⟧ () (wordsOfLeaf u, fun _ => BitVec.ofNat 64 wt, ok0, ()) =
      .done (wordsOfLeaf res.1, fun _ => BitVec.ofNat 64 res.2.1,
        fun _ => if res.2.2 then 1#64 else 0#64, ()) := by
  dsimp only
  have hgen : ⟦nextLeafProc m W⟧ () (wordsOfLeaf u, fun _ => BitVec.ofNat 64 wt, ok0, ()) =
      .done (Fin.foldl m (nextLeafWordStep m W)
        (wordsOfLeaf u, fun _ => BitVec.ofNat 64 wt, Function.update ok0 0 0#64, ())) := by
    run_proc [nextLeafProc]
    congr 1
    refine congrArg (fun f => Fin.foldl m f _) ?_
    funext st revIdx
    rcases st with ⟨uW, wtW, okW, ⟨⟩⟩
    dsimp only [Kind.Val, Shape.Val] at uW wtW okW ⊢
    unfold nextLeafWordStep
    have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) revIdx.2
    have hidx : (⟨(m - 1 - revIdx.1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨m - 1 - revIdx.1, by omega⟩ :=
      Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])
    simp only [Fin.mk_zero, BitVec.natCast_eq_ofNat,
      show (0 : Crypto.Word) = 0#64 from rfl, show (1 : Crypto.Word) = 1#64 from rfl]
    by_cases hok : (okW 0 : Crypto.Word) = 0#64
    · simp only [hok, ↓reduceIte]
      by_cases h0 : (uW ⟨m - 1 - revIdx.1, by omega⟩ : Crypto.Word) = 0#64
      · simp only [h0, ↓reduceIte]
        simp only [BitVec.lt_def, BitVec.toNat_ofNat, show 2 ^ wordBits = 18446744073709551616 by rfl]
        by_cases hlt : BitVec.toNat (wtW 0) < W % 18446744073709551616 <;> simp [hlt]
      · simp only [h0, ↓reduceIte]
        by_cases h1 : (uW ⟨m - 1 - revIdx.1, by omega⟩ : Crypto.Word) = 1#64
        · simp [h1]
        · simp [h1]
    · simp [hok]
  rw [hgen]
  have hok_init : Function.update ok0 0 0#64 = fun _ => 0#64 := by
    funext j; fin_cases j; simp
  rw [hok_init]
  have hfold : ∀ (k : ℕ) (hk : k ≤ m),
      let r := Fin.foldl k (fun st (j : Fin k) => nextLeafStep m W st ⟨j.1, by omega⟩) (u, wt, false)
      (∀ i, (r.1 i).natAbs ≤ 1) ∧ r.2.1 ≤ W ∧
      (r.2.2 = false → ∀ i : Fin m, i.1 < m - k → r.1 i = u i) ∧
      Fin.foldl k (fun st (revIdx : Fin k) => nextLeafWordStep m W st ⟨revIdx.1, by omega⟩)
        (wordsOfLeaf u, fun _ => BitVec.ofNat 64 wt, fun _ => 0#64, ()) =
      (wordsOfLeaf r.1, fun _ => BitVec.ofNat 64 r.2.1,
       fun _ => if r.2.2 then 1#64 else 0#64, ()) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only
      rw [Fin.foldl_zero, Fin.foldl_zero]
      exact ⟨hu, hwt_le, fun _ _ _ => rfl, rfl⟩
    | succ k ih =>
      obtain ⟨habs, hle, hpre, heq⟩ := ih (by omega)
      dsimp only
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last] at heq ⊢
      rw [heq]
      have hspec_wt : (Fin.foldl k (fun st (j : Fin k) => nextLeafStep m W st ⟨j.1, by omega⟩) (u, wt, false)).2.1 =
          hammingWt (Fin.foldl k (fun st (j : Fin k) => nextLeafStep m W st ⟨j.1, by omega⟩) (u, wt, false)).1 :=
        foldl_nextLeafStep_spec_wt (m := m) (W := W) hu hwt k (by omega)
      have hstep : ∀ (r : (Fin m → ℤ) × ℕ × Bool),
          (∀ i, (r.1 i).natAbs ≤ 1) → r.2.1 ≤ W →
          (r.2.2 = false → ∀ i : Fin m, i.1 < m - k → r.1 i = u i) →
          r.2.1 = hammingWt r.1 →
          (∀ i, ((nextLeafStep m W r ⟨k, by omega⟩).1 i).natAbs ≤ 1) ∧
          (nextLeafStep m W r ⟨k, by omega⟩).2.1 ≤ W ∧
          ((nextLeafStep m W r ⟨k, by omega⟩).2.2 = false →
            ∀ i : Fin m, i.1 < m - (k + 1) → (nextLeafStep m W r ⟨k, by omega⟩).1 i = u i) ∧
          nextLeafWordStep m W
            (wordsOfLeaf r.1, fun _ => BitVec.ofNat 64 r.2.1,
             fun _ => if r.2.2 then 1#64 else 0#64, ()) ⟨k, by omega⟩ =
          (wordsOfLeaf (nextLeafStep m W r ⟨k, by omega⟩).1,
           fun _ => BitVec.ofNat 64 (nextLeafStep m W r ⟨k, by omega⟩).2.1,
           fun _ => if (nextLeafStep m W r ⟨k, by omega⟩).2.2 then 1#64 else 0#64, ()) := by
        intro ⟨ru, rwt, rdone⟩ habs hle hpre hspec_wt
        dsimp only at habs hle hpre hspec_wt ⊢
        cases rdone with
        | true =>
          simp only [nextLeafStep, nextLeafWordStep, ↓reduceIte,
            show (1#64 : Crypto.Word) ≠ 0#64 by decide]
          exact ⟨habs, hle, (fun h => by cases h), trivial⟩
        | false =>
          simp only [nextLeafStep, nextLeafWordStep, Bool.false_eq_true, ↓reduceIte]
          set i : Fin m := ⟨m - 1 - k, by omega⟩
          have hui_cases : ru i = 0 ∨ ru i = 1 ∨ ru i = -1 := by have := habs i; omega
          rcases hui_cases with h0 | h1 | hm1
          · have hw0 : wordsOfLeaf ru i = 0#64 := by simp [wordsOfLeaf, h0, wordOfInt_zero]
            simp only [h0, ↓reduceIte, hw0]
            have hlt_iff : (BitVec.ofNat 64 rwt < BitVec.ofNat 64 W) ↔ rwt < W := by
              rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            by_cases hlt : rwt < W
            · simp only [hlt, ↓reduceIte, hlt_iff.2 hlt]
              refine ⟨fun j => by by_cases hj : j = i <;> simp [hj, habs j], by omega,
                (fun h => by cases h), ?_⟩
              refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
              · funext j; by_cases hj : j = i
                · subst hj; simp [wordsOfLeaf, wordOfInt_one]
                · simp [wordsOfLeaf, hj]
              · funext j; fin_cases j
                simp only [Fin.mk_zero, Function.update_self]
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  show 2 ^ wordBits = 2 ^ 64 from rfl]
                omega
              · funext j; fin_cases j; simp
            · simp only [hlt, ↓reduceIte, show ¬(BitVec.ofNat 64 rwt < BitVec.ofNat 64 W) from mt hlt_iff.1 hlt]
              exact ⟨habs, hle, fun _ j hj => hpre rfl j (by omega), rfl⟩
          · have hw1 : wordsOfLeaf ru i = 1#64 := by simp [wordsOfLeaf, h1, wordOfInt_one]
            simp only [h1, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte, hw1,
              show (1#64 : Crypto.Word) ≠ 0#64 by decide]
            refine ⟨fun j => by by_cases hj : j = i <;> simp [hj, habs j], hle,
              (fun h => by cases h), ?_⟩
            refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl))
            · funext j; by_cases hj : j = i
              · subst hj; simp [wordsOfLeaf, wordOfInt_neg_one]
              · simp [wordsOfLeaf, hj]
            · funext j; fin_cases j; simp
          · have hwm1 : wordsOfLeaf ru i = 0#64 - 1#64 := by simp [wordsOfLeaf, hm1, wordOfInt_neg_one]
            simp only [hm1, show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, hwm1,
              show (0#64 - 1#64 : Crypto.Word) ≠ 0#64 by decide,
              show (0#64 - 1#64 : Crypto.Word) ≠ 1#64 by decide]
            have hr_pos : 1 ≤ rwt := by
              rw [hspec_wt]
              exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩
            refine ⟨fun j => by by_cases hj : j = i <;> simp [hj, habs j],
              Nat.le_trans (Nat.sub_le _ _) hle,
              fun _ j hj => by
                rw [Function.update_of_ne (fun h => by subst h; dsimp [i] at hj; omega)]
                exact hpre rfl j (by omega), ?_⟩
            refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl))
            · funext j; by_cases hj : j = i
              · subst hj; simp [wordsOfLeaf, wordOfInt_zero]
              · simp [wordsOfLeaf, hj]
            · funext j; fin_cases j
              simp only [Fin.mk_zero, Function.update_self]
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                show 2 ^ wordBits = 2 ^ 64 from rfl]
              omega
      exact hstep _ habs hle hpre hspec_wt
  exact congrArg ITree.done (hfold m le_rfl).2.2.2

where
  foldl_nextLeafStep_spec_wt {m W : ℕ} {u : Fin m → ℤ} (hu : ∀ i, (u i).natAbs ≤ 1)
      {wt : ℕ} (hwt : wt = hammingWt u) :
      ∀ (k : ℕ) (hk : k ≤ m),
        (Fin.foldl k (fun st (j : Fin k) => nextLeafStep m W st ⟨j.1, by omega⟩) (u, wt, false)).2.1 =
          hammingWt (Fin.foldl k (fun st (j : Fin k) => nextLeafStep m W st ⟨j.1, by omega⟩) (u, wt, false)).1 := by
    have hwt_upd : ∀ (f : Fin m → ℤ) (i : Fin m) (a : ℤ),
        hammingWt (Function.update f i a) =
          hammingWt f - (if f i ≠ 0 then 1 else 0) + (if a ≠ 0 then 1 else 0) := by
      intro f i a; unfold hammingWt
      have hpart : ∀ g : Fin m → ℤ,
          (Finset.univ.filter fun j : Fin m => g j ≠ 0).card =
            ((Finset.univ.erase i).filter fun j : Fin m => g j ≠ 0).card +
            (if g i ≠ 0 then 1 else 0) := by
        intro g
        have hu' : (Finset.univ : Finset (Fin m)) = insert i (Finset.univ.erase i) :=
          (Finset.insert_erase (Finset.mem_univ i)).symm
        conv_lhs => rw [hu']
        rw [Finset.filter_insert]
        split_ifs <;> simp [Finset.card_insert_of_notMem]
      rw [hpart (Function.update f i a), hpart f, Function.update_self]
      have hcong : ((Finset.univ.erase i).filter fun j : Fin m => Function.update f i a j ≠ 0) =
          ((Finset.univ.erase i).filter fun j : Fin m => f j ≠ 0) :=
        Finset.filter_congr fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hcong]; omega
    intro k hk
    induction k with
    | zero => simpa using hwt
    | succ k ih =>
      rw [Fin.foldl_succ_last]
      have hprev := ih (by omega)
      dsimp only [Fin.val_castSucc, Fin.val_last] at hprev ⊢
      have hstep : ∀ (st : (Fin m → ℤ) × ℕ × Bool), st.2.1 = hammingWt st.1 →
          (nextLeafStep m W st ⟨k, by omega⟩).2.1 = hammingWt (nextLeafStep m W st ⟨k, by omega⟩).1 := by
        intro st hprev
        cases h1 : st.2.2 with
        | true => simp only [nextLeafStep, h1, ↓reduceIte]; exact hprev
        | false =>
          simp only [nextLeafStep, h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : st.1 ⟨m - 1 - k, by omega⟩ = 0
          · simp only [h2, ↓reduceIte]
            by_cases h3 : st.2.1 < W
            · simp only [h3, ↓reduceIte]; rw [hwt_upd, h2, hprev]; simp
            · simp only [h3, ↓reduceIte]; exact hprev
          · simp only [h2, ↓reduceIte]
            by_cases h4 : st.1 ⟨m - 1 - k, by omega⟩ = 1
            · simp only [h4, ↓reduceIte]
              have hpos : 1 ≤ hammingWt st.1 := Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩⟩
              rw [hwt_upd, h4, hprev]; simp; omega
            · simp only [h4, ↓reduceIte]
              have hpos : 1 ≤ hammingWt st.1 := Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩⟩
              rw [hwt_upd, hprev]; simp [h2]
      exact hstep _ hprev

/-- Helper: negacyclic convolution of one polynomial block `A_blk : vec 256` with ternary leaf
`s_blk : vec 256` (`s ∈ {-1, 0, 1}`), accumulated into `acc : vec 1` for output degree `k`. -/
@[expose] proc negacyclicDotTernaryProc (nOut : ℕ) (_hn : nOut ≤ 256)
    (in aBlk : vec 256)
    (in sBlk : vec 256)
    (var outRow : vec nOut)
    using Arity.empty.withCoin.qsig :=
  for k in range nOut do
    var acc : vec 1
    acc[0] := outRow[k]
    for j in range 256 do
      let aVal := aBlk[j]
      if j < k + 1 then
        let sv := sBlk[k - j]
        if sv = 1 then
          acc[0] := acc[0] + aVal
        else
          if sv = 0 then
            acc[0] := acc[0]
          else
            acc[0] := acc[0] + (3329 - aVal)
      else
        let sv := sBlk[(256 + k - j) % 256]
        if sv = 1 then
          acc[0] := acc[0] + (3329 - aVal)
        else
          if sv = 0 then
            acc[0] := acc[0]
          else
            acc[0] := acc[0] + aVal
    outRow[k] := acc[0] % 3329

private def negacyclicInnerStep (aBlk sBlk : Fin 256 → Crypto.Word) (k : ℕ)
    (acc : Crypto.Word) (j : Fin 256) : Crypto.Word :=
  let aVal := aBlk j
  if j.1 < k + 1 then
    let sv := sBlk ⟨(k - j.1) % 256, Nat.mod_lt _ (by omega)⟩
    if sv = 1#64 then acc + aVal
    else if sv = 0#64 then acc
    else acc + (3329#64 - aVal)
  else
    let sv := sBlk ⟨(256 + k - j.1) % 256, Nat.mod_lt _ (by omega)⟩
    if sv = 1#64 then acc + (3329#64 - aVal)
    else if sv = 0#64 then acc
    else acc + aVal

/-- Exact negacyclic convolution identity for `negacyclicDotTernaryProc`:
adds `(A_p * reduceCoefficients 3329 s_p)|_{[0..nOut-1]}` modulo `3329` to `outRow`! -/
theorem den_negacyclicDotTernaryProc (nOut : ℕ) (hn : nOut ≤ 256)
    (aPoly : NegacyclicMod (2 ^ 8) 3329) (sPoly : Fin (2 ^ 8) → ℤ) (hs : ∀ j, (sPoly j).natAbs ≤ 1)
    (initRow : Fin nOut → ZMod 3329)
    (aBlk sBlk : Fin 256 → Crypto.Word) (initW : Fin nOut → Crypto.Word)
    (ha : aBlk = fun j => wordOfZMod (aPoly.coefficients ⟨j.1, j.2⟩))
    (hsb : sBlk = fun j => wordOfInt (sPoly ⟨j.1, j.2⟩))
    (hi : initW = fun k => wordOfZMod (initRow k)) :
    ⟦negacyclicDotTernaryProc nOut hn⟧ (aBlk, sBlk, ()) (initW, ()) =
      .done (fun k : Fin nOut => wordOfZMod (initRow k +
        (aPoly * Negacyclic.reduceCoefficients 3329 (Negacyclic.ofCoefficients sPoly)).coefficients ⟨k.1, by omega⟩), ()) := by
  subst ha hsb hi
  set aBlk : Fin 256 → Crypto.Word := fun j => wordOfZMod (aPoly.coefficients ⟨j.1, j.2⟩)
  set sBlk : Fin 256 → Crypto.Word := fun j => wordOfInt (sPoly ⟨j.1, j.2⟩)
  set initW : Fin nOut → Crypto.Word := fun k => wordOfZMod (initRow k)
  set prod : NegacyclicMod (2 ^ 8) 3329 :=
    aPoly * Negacyclic.reduceCoefficients 3329 (Negacyclic.ofCoefficients sPoly)
  have hden : ⟦negacyclicDotTernaryProc nOut hn⟧ (aBlk, sBlk, ()) (initW, ()) =
      .done (fun k : Fin nOut =>
        (Fin.foldl 256 (negacyclicInnerStep aBlk sBlk k.1) (initW k)) % 3329#64, ()) := by
    run_proc [negacyclicDotTernaryProc]
    refine congrArg ITree.done (Prod.ext ?_ rfl)
    dsimp only
    have hinner : ∀ (t : ℕ) (m : ℕ) (hm : m ≤ 256) (a0 : Crypto.Word),
        Fin.foldl m (fun (a : Fin 1 → Crypto.Word) (j : Fin m) =>
          if j.1 < t + 1 then
            if sBlk ⟨(t - j.1) % 256, Nat.mod_lt _ (by omega)⟩ = 1#64 then
              Function.update a 0 (a 0 + aBlk ⟨j.1, by omega⟩)
            else if sBlk ⟨(t - j.1) % 256, Nat.mod_lt _ (by omega)⟩ = 0#64 then
              Function.update a 0 (a 0)
            else
              Function.update a 0 (a 0 + (3329#64 - aBlk ⟨j.1, by omega⟩))
          else
            if sBlk ⟨(256 + t - j.1) % 256, Nat.mod_lt _ (by omega)⟩ = 1#64 then
              Function.update a 0 (a 0 + (3329#64 - aBlk ⟨j.1, by omega⟩))
            else if sBlk ⟨(256 + t - j.1) % 256, Nat.mod_lt _ (by omega)⟩ = 0#64 then
              Function.update a 0 (a 0)
            else
              Function.update a 0 (a 0 + aBlk ⟨j.1, by omega⟩))
          (Function.update (fun _ => 0#64) 0 a0) 0 =
        Fin.foldl m (fun acc (j : Fin m) => negacyclicInnerStep aBlk sBlk t acc ⟨j.1, by omega⟩) a0 := by
      intro t m hm a0
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
        dsimp only [Fin.val_castSucc, Fin.val_last]
        have hih := ihm (by omega)
        conv_rhs => rw [negacyclicInnerStep]
        dsimp only
        by_cases hlt : m < t + 1
        · simp only [hlt, ↓reduceIte]
          by_cases h1 : sBlk ⟨(t - m) % 256, Nat.mod_lt _ (by omega)⟩ = 1#64
          · simp only [h1, ↓reduceIte, Function.update_self, hih]
          · simp only [h1, ↓reduceIte]
            by_cases h0 : sBlk ⟨(t - m) % 256, Nat.mod_lt _ (by omega)⟩ = 0#64
            · simp only [h0, ↓reduceIte, Function.update_self, hih]
            · simp only [h0, ↓reduceIte, Function.update_self, hih]
        · simp only [hlt, ↓reduceIte]
          by_cases h1 : sBlk ⟨(256 + t - m) % 256, Nat.mod_lt _ (by omega)⟩ = 1#64
          · simp only [h1, ↓reduceIte, Function.update_self, hih]
          · simp only [h1, ↓reduceIte]
            by_cases h0 : sBlk ⟨(256 + t - m) % 256, Nat.mod_lt _ (by omega)⟩ = 0#64
            · simp only [h0, ↓reduceIte, Function.update_self, hih]
            · simp only [h0, ↓reduceIte, Function.update_self, hih]
    have hfold_eq : ∀ (t : ℕ) (ht : t ≤ nOut) (k : Fin nOut),
        Fin.foldl t (fun (arr : Fin nOut → Crypto.Word) (idx : Fin t) =>
          let kk : Fin nOut := ⟨idx.1, by omega⟩
          Function.update arr kk ((Fin.foldl 256 (negacyclicInnerStep aBlk sBlk kk.1) (arr kk)) % 3329#64))
          initW k =
        if k.1 < t then (Fin.foldl 256 (negacyclicInnerStep aBlk sBlk k.1) (initW k)) % 3329#64
        else initW k := by
      intro t ht
      induction t with
      | zero => intro k; simp
      | succ t iht =>
        intro k
        rw [Fin.foldl_succ_last]
        dsimp only [Fin.val_castSucc, Fin.val_last]
        by_cases hkt : k.1 = t
        · have hkeq : k = ⟨t, by omega⟩ := Fin.ext hkt
          rw [hkeq, Function.update_self, iht (by omega) ⟨t, by omega⟩]
          simp only [lt_irrefl, ↓reduceIte, show t < t + 1 by omega]
        · have hne : k ≠ ⟨t, by omega⟩ := fun h => hkt (congrArg Fin.val h)
          rw [Function.update_of_ne hne, iht (by omega) k]
          by_cases hlt : k.1 < t
          · simp [hlt, show k.1 < t + 1 by omega]
          · simp [hlt, show ¬(k.1 < t + 1) by omega]
    trans (Fin.foldl nOut (fun arr kk =>
        Function.update arr kk ((Fin.foldl 256 (negacyclicInnerStep aBlk sBlk kk.1) (arr kk)) % 3329#64)) initW)
    · refine congrArg (fun f => Fin.foldl nOut f initW) ?_
      funext arr kk
      refine congrArg (fun x => Function.update arr kk (x % 3329#64)) ?_
      have h256 := hinner kk.1 256 le_rfl (arr kk)
      have hL : (fun (a : Fin 1 → Crypto.Word) (j : Fin 256) =>
          (if j.1 < kk.1 + 1 then
            if sBlk ⟨kk.1 - j.1, by omega⟩ ^^^ 1 = 0 then (Function.update a ⟨0, by omega⟩ (a ⟨0, by omega⟩ + aBlk j), ())
            else if sBlk ⟨kk.1 - j.1, by omega⟩ = 0 then (a, ())
            else (Function.update a ⟨0, by omega⟩ (a ⟨0, by omega⟩ + (3329 - aBlk j)), ())
          else
            if sBlk ⟨(256 + kk.1 - j.1) % 256, Nat.mod_lt _ (by omega)⟩ ^^^ 1 = 0 then
              (Function.update a ⟨0, by omega⟩ (a ⟨0, by omega⟩ + (3329 - aBlk j)), ())
            else if sBlk ⟨(256 + kk.1 - j.1) % 256, Nat.mod_lt _ (by omega)⟩ = 0 then (a, ())
            else (Function.update a ⟨0, by omega⟩ (a ⟨0, by omega⟩ + aBlk j), ())).1) =
          (fun (a : Fin 1 → Crypto.Word) (j : Fin 256) =>
            if j.1 < kk.1 + 1 then
              if sBlk ⟨(kk.1 - j.1) % 256, Nat.mod_lt _ (by omega)⟩ = 1#64 then
                Function.update a 0 (a 0 + aBlk ⟨j.1, by omega⟩)
              else if sBlk ⟨(kk.1 - j.1) % 256, Nat.mod_lt _ (by omega)⟩ = 0#64 then
                Function.update a 0 (a 0)
              else
                Function.update a 0 (a 0 + (3329#64 - aBlk ⟨j.1, by omega⟩))
            else
              if sBlk ⟨(256 + kk.1 - j.1) % 256, Nat.mod_lt _ (by omega)⟩ = 1#64 then
                Function.update a 0 (a 0 + (3329#64 - aBlk ⟨j.1, by omega⟩))
              else if sBlk ⟨(256 + kk.1 - j.1) % 256, Nat.mod_lt _ (by omega)⟩ = 0#64 then
                Function.update a 0 (a 0)
              else
                Function.update a 0 (a 0 + aBlk ⟨j.1, by omega⟩)) := by
        funext a j
        have hupd : Function.update a 0 (a 0) = a := Function.update_eq_self 0 a
        have hxor : ∀ w : Crypto.Word, (w ^^^ (1 : Crypto.Word) = 0) ↔ w = 1#64 := fun w => by
          constructor
          · intro h
            have h2 := congrArg (· ^^^ 1#64) h
            simpa [show (1 : Crypto.Word) = 1#64 from rfl, show (0 : Crypto.Word) = 0#64 from rfl,
              BitVec.xor_assoc, BitVec.xor_self] using h2
          · intro h; subst h; decide
        have hmod : (⟨(kk.1 - j.1) % 256, Nat.mod_lt _ (by omega)⟩ : Fin 256) = ⟨kk.1 - j.1, by omega⟩ :=
          Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
        simp only [Fin.eta, Fin.mk_zero, hupd, hxor, hmod,
          show (0 : Crypto.Word) = 0#64 from rfl, show (1 : Crypto.Word) = 1#64 from rfl,
          show (3329 : Crypto.Word) = 3329#64 from rfl]
        by_cases hlt : j.1 < kk.1 + 1
        · simp only [hlt, ↓reduceIte]
          by_cases h1 : sBlk ⟨kk.1 - j.1, by omega⟩ = 1#64
          · simp [h1]
          · by_cases h0 : sBlk ⟨kk.1 - j.1, by omega⟩ = 0#64 <;> simp [h1, h0]
        · simp only [hlt, ↓reduceIte]
          by_cases h1 : sBlk ⟨(256 + kk.1 - j.1) % 256, Nat.mod_lt _ (by omega)⟩ = 1#64
          · simp [h1]
          · by_cases h0 : sBlk ⟨(256 + kk.1 - j.1) % 256, Nat.mod_lt _ (by omega)⟩ = 0#64 <;> simp [h1, h0]
      have hR : (fun acc (j : Fin 256) => negacyclicInnerStep aBlk sBlk kk.1 acc ⟨j.1, by omega⟩) =
          negacyclicInnerStep aBlk sBlk kk.1 := by
        funext acc j; simp only [Fin.eta]
      refine Eq.trans (congrArg (fun f => Fin.foldl 256 f (Function.update (fun _ => 0#64) 0 (arr kk)) 0) hL) ?_
      rw [← hR]
      exact h256
    · funext k
      have h := hfold_eq nOut le_rfl k
      simp only [Fin.eta, k.2, ↓reduceIte] at h
      exact h
  rw [hden]
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  funext k
  have hinner_val : ∀ (m : ℕ) (hm : m ≤ 256),
      let accW := Fin.foldl m (fun acc (j : Fin m) => negacyclicInnerStep aBlk sBlk k.1 acc ⟨j.1, by omega⟩) (initW k)
      accW.toNat ≤ (initRow k).val + 3329 * m ∧
      ((accW.toNat : ZMod 3329) = initRow k +
        ∑ j : Fin m,
          if hj : j.1 ≤ k.1 then
            aPoly.coefficients ⟨j.1, by omega⟩ * ((sPoly ⟨k.1 - j.1, by omega⟩ : ℤ) : ZMod 3329)
          else
            -(aPoly.coefficients ⟨j.1, by omega⟩ * ((sPoly ⟨256 + k.1 - j.1, by omega⟩ : ℤ) : ZMod 3329))) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Fin.foldl_zero, mul_zero, add_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact ⟨by simp [initW, wordOfZMod_toNat], by simp [initW, wordOfZMod_toNat]⟩
    | succ m ih =>
      obtain ⟨hle, hsum⟩ := ih (by omega)
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      generalize Fin.foldl m (fun acc (j : Fin m) => negacyclicInnerStep aBlk sBlk k.1 acc ⟨j.1, by omega⟩) (initW k) = acc at hle hsum ⊢
      have hacc_lt : acc.toNat < 3329 * 257 := by have := (initRow k).val_lt; omega
      have ha_val : (aBlk ⟨m, by omega⟩).toNat = (aPoly.coefficients ⟨m, by omega⟩).val :=
        wordOfZMod_toNat _
      have ha_lt : (aBlk ⟨m, by omega⟩).toNat < 3329 := by rw [ha_val]; exact ZMod.val_lt _
      have hsub_val : (3329#64 - aBlk ⟨m, by omega⟩).toNat = 3329 - (aBlk ⟨m, by omega⟩).toNat := by
        rw [BitVec.toNat_sub, show (3329#64 : Crypto.Word).toNat = 3329 by decide,
          show 2 ^ wordBits = 2 ^ 64 from rfl]; omega
      have hadd_pos : ∀ (v : Crypto.Word), v.toNat ≤ 3329 → (acc + v).toNat = acc.toNat + v.toNat := by
        intro v hv
        rw [BitVec.toNat_add, show 2 ^ wordBits = 2 ^ 64 from rfl, Nat.mod_eq_of_lt (by omega)]
      unfold negacyclicInnerStep
      by_cases hle_k : m ≤ k.1
      · have hlt_k : m < k.1 + 1 := by omega
        have hmod_le : (⟨(k.1 - m) % 256, Nat.mod_lt _ (by omega)⟩ : Fin 256) = ⟨k.1 - m, by omega⟩ :=
          Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
        simp only [hlt_k, hle_k, ↓reduceIte, ↓reduceDIte, hmod_le]
        have hs_cases : sPoly ⟨k.1 - m, by omega⟩ = 0 ∨ sPoly ⟨k.1 - m, by omega⟩ = 1 ∨
            sPoly ⟨k.1 - m, by omega⟩ = -1 := by have := hs ⟨k.1 - m, by omega⟩; omega
        rcases hs_cases with h0 | h1 | hm1
        · have hw0 : sBlk ⟨k.1 - m, by omega⟩ = 0#64 := by simp [sBlk, h0, wordOfInt_zero]
          simp only [hw0, show (0#64 : Crypto.Word) ≠ 1#64 by decide, ↓reduceIte, h0,
            Int.cast_zero, mul_zero, add_zero]
          exact ⟨by omega, hsum⟩
        · have hw1 : sBlk ⟨k.1 - m, by omega⟩ = 1#64 := by simp [sBlk, h1, wordOfInt_one]
          simp only [hw1, ↓reduceIte, h1, Int.cast_one, mul_one]
          rw [hadd_pos _ (by omega)]
          refine ⟨by omega, ?_⟩
          rw [Nat.cast_add, hsum, ha_val, ZMod.natCast_zmod_val]; ring
        · have hwm1 : sBlk ⟨k.1 - m, by omega⟩ = 0#64 - 1#64 := by simp [sBlk, hm1, wordOfInt_neg_one]
          simp only [hwm1, show (0#64 - 1#64 : Crypto.Word) ≠ 1#64 by decide,
            show (0#64 - 1#64 : Crypto.Word) ≠ 0#64 by decide, ↓reduceIte, hm1, Int.cast_neg, Int.cast_one]
          rw [hadd_pos _ (by rw [hsub_val]; omega), hsub_val]
          refine ⟨by omega, ?_⟩
          rw [Nat.cast_add, hsum, Nat.cast_sub (by omega), show ((3329 : ℕ) : ZMod 3329) = 0 from ZMod.natCast_self 3329,
            ha_val, ZMod.natCast_zmod_val]; ring
      · have hlt_k : ¬(m < k.1 + 1) := by omega
        have hmod256 : (⟨(256 + k.1 - m) % 256, Nat.mod_lt _ (by omega)⟩ : Fin 256) = ⟨256 + k.1 - m, by omega⟩ :=
          Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
        simp only [hlt_k, hle_k, ↓reduceIte, ↓reduceDIte, hmod256]
        have hs_cases : sPoly ⟨256 + k.1 - m, by omega⟩ = 0 ∨ sPoly ⟨256 + k.1 - m, by omega⟩ = 1 ∨
            sPoly ⟨256 + k.1 - m, by omega⟩ = -1 := by have := hs ⟨256 + k.1 - m, by omega⟩; omega
        rcases hs_cases with h0 | h1 | hm1
        · have hw0 : sBlk ⟨256 + k.1 - m, by omega⟩ = 0#64 := by simp [sBlk, h0, wordOfInt_zero]
          simp only [hw0, show (0#64 : Crypto.Word) ≠ 1#64 by decide, ↓reduceIte, h0,
            Int.cast_zero, mul_zero, neg_zero, add_zero]
          exact ⟨by omega, hsum⟩
        · have hw1 : sBlk ⟨256 + k.1 - m, by omega⟩ = 1#64 := by simp [sBlk, h1, wordOfInt_one]
          simp only [hw1, ↓reduceIte, h1, Int.cast_one, mul_one]
          rw [hadd_pos _ (by rw [hsub_val]; omega), hsub_val]
          refine ⟨by omega, ?_⟩
          rw [Nat.cast_add, hsum, Nat.cast_sub (by omega), show ((3329 : ℕ) : ZMod 3329) = 0 from ZMod.natCast_self 3329,
            ha_val, ZMod.natCast_zmod_val]; ring
        · have hwm1 : sBlk ⟨256 + k.1 - m, by omega⟩ = 0#64 - 1#64 := by simp [sBlk, hm1, wordOfInt_neg_one]
          simp only [hwm1, show (0#64 - 1#64 : Crypto.Word) ≠ 1#64 by decide,
            show (0#64 - 1#64 : Crypto.Word) ≠ 0#64 by decide, ↓reduceIte, hm1, Int.cast_neg, Int.cast_one]
          rw [hadd_pos _ (by omega)]
          refine ⟨by omega, ?_⟩
          rw [Nat.cast_add, hsum, ha_val, ZMod.natCast_zmod_val]; ring
  obtain ⟨_, hmod256⟩ := hinner_val 256 le_rfl
  have hprod_coeff : prod.coefficients ⟨k.1, by omega⟩ =
      ∑ j : Fin 256,
        if hj : j.1 ≤ k.1 then
          aPoly.coefficients j * ((sPoly ⟨k.1 - j.1, by omega⟩ : ℤ) : ZMod 3329)
        else
          -(aPoly.coefficients j * ((sPoly ⟨256 + k.1 - j.1, by omega⟩ : ℤ) : ZMod 3329)) := by
    unfold prod
    rw [Negacyclic.coefficients_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Negacyclic.coefficients_reduce, Negacyclic.coefficients_ofCoefficients]
    by_cases hle : j.1 ≤ k.1
    · have hle' : j ≤ (⟨k.1, by omega⟩ : Fin (2 ^ 8)) := hle
      have hsub : ((⟨k.1, by omega⟩ : Fin (2 ^ 8)) - j) = ⟨k.1 - j.1, by omega⟩ := by
        apply Fin.ext; simp [Fin.sub_def]
        have : (256 - j.1 + k.1) % 256 = k.1 - j.1 := by
          rw [show 256 - j.1 + k.1 = (k.1 - j.1) + 256 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        exact this
      simp only [hle, hle', ↓reduceIte, ↓reduceDIte, hsub]
    · have hle' : ¬(j ≤ (⟨k.1, by omega⟩ : Fin (2 ^ 8))) := hle
      have hsub : ((⟨k.1, by omega⟩ : Fin (2 ^ 8)) - j) = ⟨256 + k.1 - j.1, by omega⟩ := by
        apply Fin.ext; simp [Fin.sub_def]
        have : (256 - j.1 + k.1) % 256 = 256 + k.1 - j.1 := by
          rw [show 256 - j.1 + k.1 = 256 + k.1 - j.1 by omega, Nat.mod_eq_of_lt (by omega)]
        exact this
      simp only [hle, hle', ↓reduceIte, ↓reduceDIte, hsub]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, show (3329#64 : Crypto.Word).toNat = 3329 by decide,
    wordOfZMod_toNat, ← ZMod.val_natCast, hmod256, hprod_coeff]
  congr 1

lemma le_256_18 : 18 ≤ 256 := by decide
lemma le_256_256 : 256 ≤ 256 := le_rfl

/-- Compute Level-1 left hash `h1L A u0` (`36` canonical mod-3329 words). -/
@[expose] proc evalH1LProc
    (in A_mat : vec (2 * (2 * 256)))
    (in u0 : vec 274)
    (var out : vec 36)
    using Arity.empty.withCoin.qsig :=
  for j in range 18 do
    let e0 := u0[256 + j]
    if e0 = 0 then
      out[j] := 0
    else
      if e0 = 1 then
        out[j] := 1
      else
        out[j] := 3328
    out[18 + j] := 0
  negacyclicDotTernaryProc 18 le_256_18 A_mat[0 ..+ 256] u0[0 ..+ 256] out[0 ..+ 18]
  negacyclicDotTernaryProc 18 le_256_18 A_mat[512 ..+ 256] u0[0 ..+ 256] out[18 ..+ 18]

/-- Compute Level-1 right hash `h1R A u1` (`36` canonical mod-3329 words). -/
@[expose] proc evalH1RProc
    (in A_mat : vec (2 * (2 * 256)))
    (in u1 : vec 274)
    (var out : vec 36)
    using Arity.empty.withCoin.qsig :=
  for j in range 18 do
    out[j] := 0
    let e1 := u1[256 + j]
    if e1 = 0 then
      out[18 + j] := 0
    else
      if e1 = 1 then
        out[18 + j] := 1
      else
        out[18 + j] := 3328
  negacyclicDotTernaryProc 18 le_256_18 A_mat[256 ..+ 256] u1[0 ..+ 256] out[0 ..+ 18]
  negacyclicDotTernaryProc 18 le_256_18 A_mat[768 ..+ 256] u1[0 ..+ 256] out[18 ..+ 18]

/-- Initialize `entry` (`1024` words): copy `u0[0..256)` and `u1[0..256)` into `entry[0..512)`
and zero `entry[512..1024)`. -/
@[expose] proc precompAsInitProc
    (in u0 : vec 274)
    (in u1 : vec 274)
    (var entry : vec 1024)
    using Arity.empty.withCoin.qsig :=
  for j in range 256 do
    entry[j] := u0[j]
    entry[256 + j] := u1[j]
    entry[512 + j] := 0
    entry[768 + j] := 0

/-- Compute one row `a0 * u0 + a1 * u1` (`256` mod-3329 words) accumulated into `out`. -/
@[expose] proc precompAsRowProc
    (in a0 : vec 256)
    (in a1 : vec 256)
    (in u0 : vec 274)
    (in u1 : vec 274)
    (var out : vec 256)
    using Arity.empty.withCoin.qsig :=
  negacyclicDotTernaryProc 256 le_256_256 a0 u0[0 ..+ 256] out
  negacyclicDotTernaryProc 256 le_256_256 a1 u1[0 ..+ 256] out

/-- Compute precomputed entry `makeEntry A (sOfPair u0 u1)` (`1024` words: `s` + `As`). -/
@[expose] proc precompAsProc
    (in A_mat : vec (2 * (2 * 256)))
    (in u0 : vec 274)
    (in u1 : vec 274)
    (var entry : vec 1024)
    using Arity.empty.withCoin.qsig :=
  precompAsInitProc u0 u1 entry
  precompAsRowProc A_mat[0 ..+ 256] A_mat[256 ..+ 256] u0 u1 entry[512 ..+ 256]
  precompAsRowProc A_mat[512 ..+ 256] A_mat[768 ..+ 256] u0 u1 entry[768 ..+ 256]

/-- Compute Level-2 hash `h2OfEntry v em` (`32` canonical mod-3329 words). -/
@[expose] proc evalH2Proc
    (in v : vec 1024)
    (in em : vec 32)
    (var out : vec 32)
    using Arity.empty.withCoin.qsig :=
  for j in range 16 do
    let a0 := v[512 + 18 + j]
    let e0 := em[j]
    if e0 = 0 then
      out[j] := a0
    else
      if e0 = 1 then
        if a0 + 1 < 3329 then
          out[j] := a0 + 1
        else
          out[j] := a0 + 1 - 3329
      else
        if a0 + 3328 < 3329 then
          out[j] := a0 + 3328
        else
          out[j] := a0 + 3328 - 3329
  for j in range 16 do
    let a1 := v[768 + 18 + j]
    let e1 := em[16 + j]
    if e1 = 0 then
      out[16 + j] := a1
    else
      if e1 = 1 then
        if a1 + 1 < 3329 then
          out[16 + j] := a1 + 1
        else
          out[16 + j] := a1 + 1 - 3329
      else
        if a1 + 3328 < 3329 then
          out[16 + j] := a1 + 3328
        else
          out[16 + j] := a1 + 3328 - 3329

/-- Add two `1024`-word `MitMEntry`s (`s` in 64-bit signed, `As` mod `3329`). -/
@[expose] proc addEntryProc
    (in a : vec 1024)
    (in b : vec 1024)
    (var out : vec 1024)
    using Arity.empty.withCoin.qsig :=
  for x in a[0 ..+ 512], y in b[0 ..+ 512], z in out[0 ..+ 512] do
    z := x + y
  for x in a[512 ..+ 512], y in b[512 ..+ 512], z in out[512 ..+ 512] do
    let s := x + y
    if s < 3329 then
      z := s
    else
      z := s - 3329

/-- Subtract two `K`-word mod-`3329` vectors (`out[j] := (a[j] + 3329 - b[j]) % 3329`). -/
@[expose] proc subMod3329Proc (K : ℕ)
    (in a : vec K)
    (in b : vec K)
    (var out : vec K)
    using Arity.empty.withCoin.qsig :=
  for j in range K do
    let s := a[j] + 3329 - b[j]
    if s < 3329 then
      out[j] := s
    else
      out[j] := s - 3329

lemma lt_3329_2_32 : 3329 < 2 ^ 32 := by decide
lemma lt_512_2_32 : 512 < 2 ^ 32 := by decide
lemma lt_1024_2_32 : 1024 < 2 ^ 32 := by decide
lemma lt_2_30_2_32 : 1073741824 < 2 ^ 32 := by decide
lemma lt_2_29_2_32 : 536870912 < 2 ^ 32 := by decide
lemma lt_8_2_32 : 8 < 2 ^ 32 := by decide
lemma lt_16384_2_32 : 16384 < 2 ^ 32 := by decide

/-- Generic `K`-digit Horner evaluation in `vec 8` modulo `2^512`. -/
@[expose] proc horner8Proc (K base : ℕ) (hb : base < 2 ^ 32)
    (in digits : vec K)
    (var off : vec 8)
    using Arity.empty.withCoin.qsig :=
  var c : vec 1
  for i in range 8 do
    off[i] := 0
  for i in range K do
    c[0] := digits[i]
    vec8MulConstAddProc base hb c off

/-- Compute `addrTbl1 k = 512 * idxTbl1 k` into `off : vec 8`. -/
@[expose] proc addrTbl1Proc
    (in h : vec 36)
    (var off : vec 8)
    using Arity.empty.withCoin.qsig :=
  var c : vec 1
  horner8Proc 36 3329 lt_3329_2_32 h off
  c[0] := 0
  vec8MulConstAddProc 512 lt_512_2_32 c off

/-- Compute `addrL1a idx = baseL1a + 1024 * idx` into `off : vec 8`. -/
@[expose] proc addrL1aProc
    (in idx : vec 8)
    (var off : vec 8)
    using Arity.empty.withCoin.qsig :=
  var c : vec 1
  var b : vec 8
  for i in range 8 do
    off[i] := idx[i]
  c[0] := 0
  vec8MulConstAddProc 1024 lt_1024_2_32 c off
  b[6] := 140737488355328
  vec8AddProc b off

/-- Compute `addrL1b idx = baseL1b + 1024 * idx` into `off : vec 8`. -/
@[expose] proc addrL1bProc
    (in idx : vec 8)
    (var off : vec 8)
    using Arity.empty.withCoin.qsig :=
  var c : vec 1
  var b : vec 8
  for i in range 8 do
    off[i] := idx[i]
  c[0] := 0
  vec8MulConstAddProc 1024 lt_1024_2_32 c off
  b[6] := 281474976710656
  vec8AddProc b off

/-- Compute `addrTbl2 b2 = baseTbl2 + 2^59 * idxTbl2 b2` into `off : vec 8`. -/
@[expose] proc addrTbl2Proc
    (in h : vec 32)
    (var off : vec 8)
    using Arity.empty.withCoin.qsig :=
  var c : vec 1
  var b : vec 8
  for i in range 8 do
    b[i] := 0
  horner8Proc 32 3329 lt_3329_2_32 h off
  c[0] := 0
  vec8MulConstAddProc 1073741824 lt_2_30_2_32 c off
  vec8MulConstAddProc 536870912 lt_2_29_2_32 c off
  b[6] := 1125899906842624
  vec8AddProc b off

lemma lt_2_24_2_32 : (16777216 : ℕ) < 2 ^ 32 := by decide

/-- Pack `148 = 14 * 10 + 8` mod-`3329` words into `14` base-`8^10` digits and `1` base-`8^8` tail. -/
@[expose] proc packOctal14Proc
    (in h : vec 148)
    (var g : vec 14)
    (var tail : vec 1)
    using Arity.empty.withCoin.qsig :=
  for gOut in g, blk in chunk 14 10 h[0 ..+ 140] do
    var acc : vec 1
    acc[0] := 0
    for x in blk do
      acc[0] := acc[0] * 8 + x / 417
    gOut := acc[0]
  tail[0] := 0
  for x in h[140 ..+ 8] do
    tail[0] := tail[0] * 8 + x / 417

/-- Compute `addrTbl3 (bucket8Vec h) = baseTbl3 + 16384 * idxTbl3 (bucket8Vec h)` into `off : vec 8`.
Groups `148 = 14 * 10 + 8` octal digits into `14` base-`8^10` words + `1` base-`8^8` tail
so only `16` multi-word multiplications are performed instead of `149`. -/
@[expose] proc addrTbl3Proc
    (in h : vec 148)
    (var off : vec 8)
    using Arity.empty.withCoin.qsig :=
  var g : vec 14
  var c : vec 1
  var b : vec 8
  packOctal14Proc h g c
  horner8Proc 14 1073741824 lt_2_30_2_32 g off
  vec8MulConstAddProc 16777216 lt_2_24_2_32 c off
  c[0] := 0
  vec8MulConstAddProc 16384 lt_16384_2_32 c off
  b[7] := 1024
  vec8AddProc b off

/-- Check `sL + sR` bounds (`|s| ≤ 3`) and accumulate `‖s‖²` into `normSq`. -/
@[expose] proc checkCandSProc
    (in candL : vec 1024)
    (in candR : vec 1024)
    (var allOk : vec 1)
    (var normSq : vec 1)
    using Arity.empty.withCoin.qsig :=
  for a in candL[0 ..+ 512], b in candR[0 ..+ 512] do
    let sv := a + b
    if sv < 4 then
      normSq[0] := normSq[0] + sv * sv
    else
      let neg := 0 - sv
      if neg < 4 then
        normSq[0] := normSq[0] + neg * neg
      else
        allOk[0] := 0

/-- Check centered residual `e = center3329 (t - (AsL + AsR))` bounds (`|e| ≤ 3`) and accumulate `‖e‖²`. -/
@[expose] proc checkCandEProc
    (in t_vec : vec 512)
    (in candL : vec 1024)
    (in candR : vec 1024)
    (var allOk : vec 1)
    (var normSq : vec 1)
    using Arity.empty.withCoin.qsig :=
  for tv in t_vec, a in candL[512 ..+ 512], b in candR[512 ..+ 512] do
    let sumA := a + b
    let asMod := sumA % 3329
    let diff := (tv + 3329 - asMod) % 3329
    if diff < 4 then
      normSq[0] := normSq[0] + diff * diff
    else
      if 3325 < diff then
        let neg := 3329 - diff
        normSq[0] := normSq[0] + neg * neg
      else
        allOk[0] := 0

/-- Copy `candL.s + candR.s` into `secretOut` (`512` words). -/
@[expose] proc checkCandCopyProc
    (in candL : vec 1024)
    (in candR : vec 1024)
    (var secretOut : vec 512)
    using Arity.empty.withCoin.qsig :=
  for a in candL[0 ..+ 512], b in candR[0 ..+ 512], dst in secretOut do
    dst := a + b

/-- Fast `O(512)` candidate verifier matching `checkCandPrecomp` bit-for-bit!
Sets `ok[0] := 1` and writes `candL.s + candR.s` into `secretOut` iff `checkCandPrecomp = true`. -/
@[expose] proc checkCandPrecompProc
    (in t_vec : vec 512)
    (in candL : vec 1024)
    (in candR : vec 1024)
    (var ok : vec 1)
    (var secretOut : vec 512)
    using Arity.empty.withCoin.qsig :=
  var allOk : vec 1
  var normSq : vec 1
  allOk[0] := 1
  normSq[0] := 0
  checkCandSProc candL candR allOk normSq
  checkCandEProc t_vec candL candR allOk normSq
  if allOk[0] = 1 then
    if normSq[0] < 1786 then
      ok[0] := 1
      checkCandCopyProc candL candR secretOut
    else
      ok[0] := 0
  else
    ok[0] := 0

/-! ### Part 4: Exact Denotational Proofs for All Sub-Procedures -/

private lemma ternary_to_wordOfZMod (z : ℤ) (hz : z.natAbs ≤ 1) :
    (if wordOfInt z = 0#64 then (0#64 : Crypto.Word)
     else if wordOfInt z = 1#64 then 1#64 else 3328#64) =
      wordOfZMod (z : ZMod 3329) := by
  have hcases : z = 0 ∨ z = 1 ∨ z = -1 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp [wordOfInt_zero, wordOfZMod]
  · simp [wordOfInt_one, wordOfZMod, ZMod.val_one]
  · rw [wordOfInt_neg_one]
    simp only [show (0#64 - 1#64 : Crypto.Word) ≠ 0#64 by decide,
      show (0#64 - 1#64 : Crypto.Word) ≠ 1#64 by decide, ↓reduceIte]
    unfold wordOfZMod
    rw [show ((-1 : ℤ) : ZMod 3329).val = 3328 by decide]

private lemma ternary_add_wordOfZMod (a : ZMod 3329) (z : ℤ) (hz : z.natAbs ≤ 1) :
    (if wordOfInt z = 0#64 then wordOfZMod a
     else if wordOfInt z = 1#64 then
       if wordOfZMod a + 1#64 < 3329#64 then wordOfZMod a + 1#64 else wordOfZMod a + 1#64 - 3329#64
     else
       if wordOfZMod a + 3328#64 < 3329#64 then wordOfZMod a + 3328#64 else wordOfZMod a + 3328#64 - 3329#64) =
      wordOfZMod (a + (z : ZMod 3329)) := by
  have hcases : z = 0 ∨ z = 1 ∨ z = -1 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp [wordOfInt_zero]
  · simp only [wordOfInt_one, show (1#64 : Crypto.Word) ≠ 0#64 by decide, ↓reduceIte, Int.cast_one]
    have h1 : (1#64 : Crypto.Word) = wordOfZMod (1 : ZMod 3329) := by
      unfold wordOfZMod; rw [ZMod.val_one]
    rw [h1]; exact wordOfZMod_add_fast a 1
  · rw [wordOfInt_neg_one]
    simp only [show (0#64 - 1#64 : Crypto.Word) ≠ 0#64 by decide,
      show (0#64 - 1#64 : Crypto.Word) ≠ 1#64 by decide, ↓reduceIte]
    have hm1 : (3328#64 : Crypto.Word) = wordOfZMod ((-1 : ℤ) : ZMod 3329) := by
      unfold wordOfZMod; rw [show ((-1 : ℤ) : ZMod 3329).val = 3328 by decide]
    rw [hm1]; exact wordOfZMod_add_fast a ((-1 : ℤ) : ZMod 3329)

private lemma wordOfZMod_xor1_eq_zero (w : Crypto.Word) :
    (w ^^^ 1#64 = 0#64) ↔ w = 1#64 := by
  constructor
  · intro h
    have h2 := congrArg (· ^^^ 1#64) h
    simpa [BitVec.xor_assoc, BitVec.xor_self] using h2
  · intro h; subst h; decide

private lemma slice_splice_self {α : Type} {n o l : ℕ} (h : o + l ≤ n)
    (f : Fin n → α) (g : Fin l → α) :
    slice o l h (splice o f g) = g := by
  funext j
  simp only [slice, splice, show o ≤ o + j.1 ∧ o + j.1 < o + l by omega, ↓reduceDIte]
  exact congrArg g (Fin.ext (by dsimp; omega))

private lemma slice_splice_disjoint {α : Type} {n o1 l1 o2 l2 : ℕ} (h2 : o2 + l2 ≤ n)
    (hdisj : o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1)
    (f : Fin n → α) (g : Fin l1 → α) :
    slice o2 l2 h2 (splice o1 f g) = slice o2 l2 h2 f := by
  funext j
  simp only [slice, splice, show ¬(o1 ≤ o2 + j.1 ∧ o2 + j.1 < o1 + l1) by omega, ↓reduceDIte]

private lemma slice_wordsOfMatA (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (r c : Fin 2) (h : 512 * r.1 + 256 * c.1 + 256 ≤ 2 * (2 * 256)) :
    slice (512 * r.1 + 256 * c.1) 256 h (wordsOfMatA A) =
      fun j => wordOfZMod ((A r c).coefficients j) := by
  funext j
  unfold slice wordsOfMatA
  have h1 : (⟨(512 * r.1 + 256 * c.1 + j.1) / 512, by omega⟩ : Fin 2) = r := Fin.ext (by dsimp; omega)
  have h2 : (⟨(512 * r.1 + 256 * c.1 + j.1) % 512 / 256, by omega⟩ : Fin 2) = c := Fin.ext (by dsimp; omega)
  have h3 : (⟨(512 * r.1 + 256 * c.1 + j.1) % 256, Nat.mod_lt _ (by omega)⟩ : Fin 256) = j :=
    Fin.ext (by dsimp; omega)
  rw [h1, h2, h3]

/-- Exact denotational theorem for `evalH1LProc`: computes `wordsOfHash (h1L A u0)`. -/
theorem den_evalH1LProc
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (u0 : Fin 274 → ℤ) (hu : ∀ i, (u0 i).natAbs ≤ 1)
    (out0 : Fin 36 → Crypto.Word) :
    ⟦evalH1LProc⟧ (wordsOfMatA A, wordsOfLeaf u0, ()) (out0, ()) =
      .done (wordsOfHash (h1L A u0), ()) := by
  let sPoly : Fin (2 ^ 8) → ℤ := fun j => u0 ⟨j.1, by omega⟩
  have hsPoly : ∀ j, (sPoly j).natAbs ≤ 1 := fun j => hu _
  let init0 : Fin 18 → ZMod 3329 := fun j => ((u0 ⟨256 + j.1, by omega⟩ : ℤ) : ZMod 3329)
  let init1 : Fin 18 → ZMod 3329 := fun _ => 0
  have hloop : ∀ (t : ℕ) (ht : t ≤ 18) (k : Fin 36),
      Fin.foldl t (fun (arr : Fin 36 → Crypto.Word) (j : Fin t) =>
        let arr1 :=
          if wordsOfLeaf u0 ⟨256 + j.1, by omega⟩ = 0#64 then Function.update arr ⟨j.1, by omega⟩ 0#64
          else if wordsOfLeaf u0 ⟨256 + j.1, by omega⟩ = 1#64 then Function.update arr ⟨j.1, by omega⟩ 1#64
          else Function.update arr ⟨j.1, by omega⟩ 3328#64
        Function.update arr1 ⟨18 + j.1, by omega⟩ 0#64) out0 k =
      if hk : k.1 < t then wordOfZMod (init0 ⟨k.1, by omega⟩)
      else if 18 ≤ k.1 ∧ k.1 < 18 + t then 0#64
      else out0 k := by
    intro t ht
    induction t with
    | zero => intro k; simp
    | succ t iht =>
      intro k
      rw [Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      by_cases h18 : k.1 = 18 + t
      · have hk : k = ⟨18 + t, by omega⟩ := Fin.ext h18
        rw [hk, Function.update_self]
        simp [show ¬(18 + t < t + 1) by omega, show 18 ≤ 18 + t by omega, show 18 + t < 18 + (t + 1) by omega]
      · have hne18 : k ≠ ⟨18 + t, by omega⟩ := fun h => h18 (congrArg Fin.val h)
        rw [Function.update_of_ne hne18]
        by_cases ht' : k.1 = t
        · have hk : k = ⟨t, by omega⟩ := Fin.ext ht'
          rw [hk]
          simp only [show t < t + 1 by omega, ↓reduceDIte]
          have htern := ternary_to_wordOfZMod (u0 ⟨256 + t, by omega⟩) (hu _)
          split_ifs with h0 h1
          · rw [Function.update_self]; dsimp only [wordsOfLeaf] at h0; simpa [init0, h0] using htern
          · rw [Function.update_self]; dsimp only [wordsOfLeaf] at h0 h1; simpa [init0, h0, h1] using htern
          · rw [Function.update_self]; dsimp only [wordsOfLeaf] at h0 h1; simpa [init0, h0, h1] using htern
        · have hne_t : k ≠ ⟨t, by omega⟩ := fun h => ht' (congrArg Fin.val h)
          set prev := Fin.foldl t (fun (arr : Fin 36 → Crypto.Word) (j : Fin t) =>
            let arr1 :=
              if wordsOfLeaf u0 ⟨256 + j.1, by omega⟩ = 0#64 then Function.update arr ⟨j.1, by omega⟩ 0#64
              else if wordsOfLeaf u0 ⟨256 + j.1, by omega⟩ = 1#64 then Function.update arr ⟨j.1, by omega⟩ 1#64
              else Function.update arr ⟨j.1, by omega⟩ 3328#64
            Function.update arr1 ⟨18 + j.1, by omega⟩ 0#64) out0
          have hupd_ne : (if wordsOfLeaf u0 ⟨256 + t, by omega⟩ = 0#64 then
                Function.update prev ⟨t, by omega⟩ 0#64
              else if wordsOfLeaf u0 ⟨256 + t, by omega⟩ = 1#64 then
                Function.update prev ⟨t, by omega⟩ 1#64
              else Function.update prev ⟨t, by omega⟩ 3328#64) k = prev k := by
            split_ifs <;> exact Function.update_of_ne hne_t _ _
          rw [hupd_ne]
          dsimp only [prev]
          rw [iht (by omega) k]
          by_cases hlt : k.1 < t
          · simp [hlt, show k.1 < t + 1 by omega]
          · by_cases h18t : 18 ≤ k.1 ∧ k.1 < 18 + t
            · simp [hlt, show ¬(k.1 < t + 1) by omega, h18t, show 18 ≤ k.1 ∧ k.1 < 18 + (t + 1) by omega]
            · simp [hlt, show ¬(k.1 < t + 1) by omega, h18t, show ¬(18 ≤ k.1 ∧ k.1 < 18 + (t + 1)) by omega]
  have hA00 : slice 0 256 (by decide) (wordsOfMatA A) = fun j => wordOfZMod ((A 0 0).coefficients j) :=
    slice_wordsOfMatA A 0 0 (by decide)
  have hA10 : slice 512 256 (by decide) (wordsOfMatA A) = fun j => wordOfZMod ((A 1 0).coefficients j) :=
    slice_wordsOfMatA A 1 0 (by decide)
  have hsEq : slice 0 256 (by decide) (wordsOfLeaf u0) = fun j => wordOfInt (sPoly j) := by
    funext j; simp [slice, wordsOfLeaf, sPoly]
  have hinit_eq : Fin.foldl 18 (fun (x : Fin 36 → Crypto.Word) (i : Fin 18) =>
      Function.update
        (if wordsOfLeaf u0 ⟨256 + i.1, by omega⟩ = 0 then (Function.update x ⟨i.1, by omega⟩ 0, ())
         else if wordsOfLeaf u0 ⟨256 + i.1, by omega⟩ ^^^ 1 = 0 then (Function.update x ⟨i.1, by omega⟩ 1, ())
         else (Function.update x ⟨i.1, by omega⟩ 3328, ())).1
        ⟨18 + i.1, by omega⟩ 0) out0 =
      fun k : Fin 36 => if hk : k.1 < 18 then wordOfZMod (init0 ⟨k.1, hk⟩) else 0#64 := by
    have hfun : (fun (x : Fin 36 → Crypto.Word) (i : Fin 18) =>
        Function.update
          (if wordsOfLeaf u0 ⟨256 + i.1, by omega⟩ = 0 then (Function.update x ⟨i.1, by omega⟩ 0, ())
           else if wordsOfLeaf u0 ⟨256 + i.1, by omega⟩ ^^^ 1 = 0 then (Function.update x ⟨i.1, by omega⟩ 1, ())
           else (Function.update x ⟨i.1, by omega⟩ 3328, ())).1
          ⟨18 + i.1, by omega⟩ 0) =
        (fun (arr : Fin 36 → Crypto.Word) (j : Fin 18) =>
          let arr1 :=
            if wordsOfLeaf u0 ⟨256 + j.1, by omega⟩ = 0#64 then Function.update arr ⟨j.1, by omega⟩ 0#64
            else if wordsOfLeaf u0 ⟨256 + j.1, by omega⟩ = 1#64 then Function.update arr ⟨j.1, by omega⟩ 1#64
            else Function.update arr ⟨j.1, by omega⟩ 3328#64
          Function.update arr1 ⟨18 + j.1, by omega⟩ 0#64) := by
      funext x i
      simp only [show (0 : Crypto.Word) = 0#64 from rfl, show (1 : Crypto.Word) = 1#64 from rfl,
        show (3328 : Crypto.Word) = 3328#64 from rfl, wordOfZMod_xor1_eq_zero]
      split_ifs <;> rfl
    rw [hfun]; funext k
    have h := hloop 18 le_rfl k
    by_cases hk : k.1 < 18
    · simp [hk] at h ⊢; exact h
    · simp [hk, show 18 ≤ k.1 by omega, show k.1 < 36 from k.2] at h ⊢; exact h
  have hsub0 : slice 0 18 (by decide)
      (fun k : Fin 36 => if hk : k.1 < 18 then wordOfZMod (init0 ⟨k.1, hk⟩) else 0#64) =
      fun k => wordOfZMod (init0 k) := by
    funext k; simp [slice, k.2]
  have hsub1 : slice 18 18 (by decide)
      (fun k : Fin 36 => if hk : k.1 < 18 then wordOfZMod (init0 ⟨k.1, hk⟩) else 0#64) =
      fun k => wordOfZMod (init1 k) := by
    funext k; simp [slice, init1, wordOfZMod]
  run_proc [evalH1LProc]
  dsimp only [Ctx.Val, Kind.Val, Kind.ValOf, Shape.Val]
  rw [hinit_eq]
  rw [den_negacyclicDotTernaryProc 18 le_256_18 (A 0 0) sPoly hsPoly init0 _ _ _ hA00 hsEq hsub0]
  dsimp only [ITree.bind]
  rw [den_negacyclicDotTernaryProc 18 le_256_18 (A 1 0) sPoly hsPoly init1 _ _ _ hA10 hsEq
    (by rw [slice_splice_disjoint (by decide) (Or.inl (by omega))]; exact hsub1)]
  dsimp only [ITree.map]
  have hsPolyEq : Negacyclic.ofCoefficients sPoly =
      Negacyclic.ofCoefficients (fun j : Fin (2 ^ 8) => u0 ⟨j.1, by omega⟩) :=
    congrArg Negacyclic.ofCoefficients (funext fun j => rfl)
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  funext idx
  unfold splice wordsOfHash h1L projH1 matBlock blockProj sHalfL eHalfL18
  by_cases hlt : idx.1 < 18
  · have hdiv : (⟨idx.1 / 18, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
    have hmodNat : idx.1 % 18 = idx.1 := Nat.mod_eq_of_lt hlt
    simp only [hlt, show ¬(18 ≤ idx.1 ∧ idx.1 < 18 + 18) by omega, show 0 ≤ idx.1 ∧ idx.1 < 0 + 18 by omega,
      and_self, ↓reduceDIte, ↓reduceIte, Nat.sub_zero, Nat.zero_add, hdiv, hmodNat, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, show (1 : Fin 2) ≠ 0 by decide, reduceVector, map_zero, mul_zero, add_zero,
      init0, hsPolyEq]
    exact congrArg wordOfZMod (add_comm _ _)
  · have hdiv : (⟨idx.1 / 18, by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
    have hmodNat : idx.1 % 18 = idx.1 - 18 := by omega
    simp only [show 18 ≤ idx.1 ∧ idx.1 < 18 + 18 by omega, and_self, ↓reduceDIte, ↓reduceIte, hdiv, hmodNat,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, show (1 : Fin 2) ≠ 0 by decide, reduceVector,
      map_zero, mul_zero, add_zero, Int.cast_zero, init1, zero_add, hsPolyEq]

/-- Exact denotational theorem for `evalH1RProc`: computes `wordsOfHash (h1R A u1)`. -/
theorem den_evalH1RProc
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (u1 : Fin 274 → ℤ) (hu : ∀ i, (u1 i).natAbs ≤ 1)
    (out0 : Fin 36 → Crypto.Word) :
    ⟦evalH1RProc⟧ (wordsOfMatA A, wordsOfLeaf u1, ()) (out0, ()) =
      .done (wordsOfHash (h1R A u1), ()) := by
  let sPoly : Fin (2 ^ 8) → ℤ := fun j => u1 ⟨j.1, by omega⟩
  have hsPoly : ∀ j, (sPoly j).natAbs ≤ 1 := fun j => hu _
  let init0 : Fin 18 → ZMod 3329 := fun _ => 0
  let init1 : Fin 18 → ZMod 3329 := fun j => ((u1 ⟨256 + j.1, by omega⟩ : ℤ) : ZMod 3329)
  have hloop : ∀ (t : ℕ) (ht : t ≤ 18) (k : Fin 36),
      Fin.foldl t (fun (arr : Fin 36 → Crypto.Word) (j : Fin t) =>
        let arr1 := Function.update arr ⟨j.1, by omega⟩ 0#64
        if wordsOfLeaf u1 ⟨256 + j.1, by omega⟩ = 0#64 then Function.update arr1 ⟨18 + j.1, by omega⟩ 0#64
        else if wordsOfLeaf u1 ⟨256 + j.1, by omega⟩ = 1#64 then Function.update arr1 ⟨18 + j.1, by omega⟩ 1#64
        else Function.update arr1 ⟨18 + j.1, by omega⟩ 3328#64) out0 k =
      if k.1 < t then 0#64
      else if hk : 18 ≤ k.1 ∧ k.1 < 18 + t then wordOfZMod (init1 ⟨k.1 - 18, by omega⟩)
      else out0 k := by
    intro t ht
    induction t with
    | zero => intro k; simp
    | succ t iht =>
      intro k
      rw [Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      by_cases h18 : k.1 = 18 + t
      · have hk : k = ⟨18 + t, by omega⟩ := Fin.ext h18
        rw [hk]
        simp only [show ¬(18 + t < t + 1) by omega, show 18 ≤ 18 + t ∧ 18 + t < 18 + (t + 1) by omega,
          ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left]
        have htern := ternary_to_wordOfZMod (u1 ⟨256 + t, by omega⟩) (hu _)
        by_cases h0 : wordsOfLeaf u1 ⟨256 + t, by omega⟩ = 0#64
        · simp only [h0, ↓reduceIte, Function.update_self]
          dsimp only [wordsOfLeaf] at h0; simpa [init1, h0] using htern
        · simp only [h0, ↓reduceIte]
          by_cases h1 : wordsOfLeaf u1 ⟨256 + t, by omega⟩ = 1#64
          · simp only [h1, ↓reduceIte, Function.update_self]
            dsimp only [wordsOfLeaf] at h0 h1; simpa [init1, h0, h1] using htern
          · simp only [h1, ↓reduceIte, Function.update_self]
            dsimp only [wordsOfLeaf] at h0 h1; simpa [init1, h0, h1] using htern
      · have hne18 : k ≠ ⟨18 + t, by omega⟩ := fun h => h18 (congrArg Fin.val h)
        set prev := Fin.foldl t (fun (arr : Fin 36 → Crypto.Word) (j : Fin t) =>
          let arr1 := Function.update arr ⟨j.1, by omega⟩ 0#64
          if wordsOfLeaf u1 ⟨256 + j.1, by omega⟩ = 0#64 then Function.update arr1 ⟨18 + j.1, by omega⟩ 0#64
          else if wordsOfLeaf u1 ⟨256 + j.1, by omega⟩ = 1#64 then Function.update arr1 ⟨18 + j.1, by omega⟩ 1#64
          else Function.update arr1 ⟨18 + j.1, by omega⟩ 3328#64) out0
        have hupd_ne : (if wordsOfLeaf u1 ⟨256 + t, by omega⟩ = 0#64 then
              Function.update (Function.update prev ⟨t, by omega⟩ 0#64) ⟨18 + t, by omega⟩ 0#64
            else if wordsOfLeaf u1 ⟨256 + t, by omega⟩ = 1#64 then
              Function.update (Function.update prev ⟨t, by omega⟩ 0#64) ⟨18 + t, by omega⟩ 1#64
            else Function.update (Function.update prev ⟨t, by omega⟩ 0#64) ⟨18 + t, by omega⟩ 3328#64) k =
            Function.update prev ⟨t, by omega⟩ 0#64 k := by
          split_ifs <;> exact Function.update_of_ne hne18 _ _
        rw [hupd_ne]
        by_cases ht' : k.1 = t
        · have hk : k = ⟨t, by omega⟩ := Fin.ext ht'
          rw [hk, Function.update_self]
          simp [show t < t + 1 by omega]
        · have hne_t : k ≠ ⟨t, by omega⟩ := fun h => ht' (congrArg Fin.val h)
          rw [Function.update_of_ne hne_t]
          dsimp only [prev]
          rw [iht (by omega) k]
          by_cases hlt : k.1 < t
          · simp [hlt, show k.1 < t + 1 by omega]
          · by_cases h18t : 18 ≤ k.1 ∧ k.1 < 18 + t
            · simp [hlt, show ¬(k.1 < t + 1) by omega, h18t, show 18 ≤ k.1 ∧ k.1 < 18 + (t + 1) by omega]
            · simp [hlt, show ¬(k.1 < t + 1) by omega, h18t, show ¬(18 ≤ k.1 ∧ k.1 < 18 + (t + 1)) by omega]
  have hA01 : slice 256 256 (by decide) (wordsOfMatA A) = fun j => wordOfZMod ((A 0 1).coefficients j) :=
    slice_wordsOfMatA A 0 1 (by decide)
  have hA11 : slice 768 256 (by decide) (wordsOfMatA A) = fun j => wordOfZMod ((A 1 1).coefficients j) :=
    slice_wordsOfMatA A 1 1 (by decide)
  have hsEq : slice 0 256 (by decide) (wordsOfLeaf u1) = fun j => wordOfInt (sPoly j) := by
    funext j; simp [slice, wordsOfLeaf, sPoly]
  run_proc [evalH1RProc]
  dsimp only [Ctx.Val, Kind.Val, Kind.ValOf, Shape.Val]
  have hinit_eq : Fin.foldl 18 (fun (x : Fin 36 → Crypto.Word) (i : Fin 18) =>
      (if wordsOfLeaf u1 ⟨256 + i.1, by omega⟩ = 0 then
        (Function.update (Function.update x ⟨i.1, by omega⟩ 0) ⟨18 + i.1, by omega⟩ 0, ())
       else if wordsOfLeaf u1 ⟨256 + i.1, by omega⟩ ^^^ 1 = 0 then
        (Function.update (Function.update x ⟨i.1, by omega⟩ 0) ⟨18 + i.1, by omega⟩ 1, ())
       else
        (Function.update (Function.update x ⟨i.1, by omega⟩ 0) ⟨18 + i.1, by omega⟩ 3328, ())).1) out0 =
      fun k : Fin 36 => if hk : k.1 < 18 then 0#64 else wordOfZMod (init1 ⟨k.1 - 18, by omega⟩) := by
    have hfun : (fun (x : Fin 36 → Crypto.Word) (i : Fin 18) =>
        (if wordsOfLeaf u1 ⟨256 + i.1, by omega⟩ = 0 then
          (Function.update (Function.update x ⟨i.1, by omega⟩ 0) ⟨18 + i.1, by omega⟩ 0, ())
         else if wordsOfLeaf u1 ⟨256 + i.1, by omega⟩ ^^^ 1 = 0 then
          (Function.update (Function.update x ⟨i.1, by omega⟩ 0) ⟨18 + i.1, by omega⟩ 1, ())
         else
          (Function.update (Function.update x ⟨i.1, by omega⟩ 0) ⟨18 + i.1, by omega⟩ 3328, ())).1) =
        (fun (arr : Fin 36 → Crypto.Word) (j : Fin 18) =>
          let arr1 := Function.update arr ⟨j.1, by omega⟩ 0#64
          if wordsOfLeaf u1 ⟨256 + j.1, by omega⟩ = 0#64 then Function.update arr1 ⟨18 + j.1, by omega⟩ 0#64
          else if wordsOfLeaf u1 ⟨256 + j.1, by omega⟩ = 1#64 then Function.update arr1 ⟨18 + j.1, by omega⟩ 1#64
          else Function.update arr1 ⟨18 + j.1, by omega⟩ 3328#64) := by
      funext x i
      simp only [show (0 : Crypto.Word) = 0#64 from rfl, show (1 : Crypto.Word) = 1#64 from rfl,
        show (3328 : Crypto.Word) = 3328#64 from rfl, wordOfZMod_xor1_eq_zero]
      split_ifs <;> rfl
    rw [hfun]; funext k
    have h := hloop 18 le_rfl k
    by_cases hk : k.1 < 18
    · simp [hk] at h ⊢; exact h
    · simp [hk, show 18 ≤ k.1 by omega, show k.1 < 36 from k.2] at h ⊢; exact h
  rw [hinit_eq]
  have hsub0 : slice 0 18 (by decide)
      (fun k : Fin 36 => if hk : k.1 < 18 then 0#64 else wordOfZMod (init1 ⟨k.1 - 18, by omega⟩)) =
      fun k => wordOfZMod (init0 k) := by
    funext k; simp [slice, k.2, init0, wordOfZMod]
  have hsub1 : slice 18 18 (by decide)
      (fun k : Fin 36 => if hk : k.1 < 18 then 0#64 else wordOfZMod (init1 ⟨k.1 - 18, by omega⟩)) =
      fun k => wordOfZMod (init1 k) := by
    funext k; simp [slice]
  rw [den_negacyclicDotTernaryProc 18 le_256_18 (A 0 1) sPoly hsPoly init0 _ _ _ hA01 hsEq hsub0]
  dsimp only [ITree.bind]
  rw [den_negacyclicDotTernaryProc 18 le_256_18 (A 1 1) sPoly hsPoly init1 _ _ _ hA11 hsEq
    (by rw [slice_splice_disjoint (by decide) (Or.inl (by omega))]; exact hsub1)]
  dsimp only [ITree.map]
  have hsPolyEq : Negacyclic.ofCoefficients sPoly =
      Negacyclic.ofCoefficients (fun j : Fin (2 ^ 8) => u1 ⟨j.1, by omega⟩) :=
    congrArg Negacyclic.ofCoefficients (funext fun j => rfl)
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  funext idx
  unfold splice wordsOfHash h1R projH1 matBlock blockProj sHalfR eHalfR18
  by_cases hlt : idx.1 < 18
  · have hdiv : (⟨idx.1 / 18, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
    have hmodNat : idx.1 % 18 = idx.1 := Nat.mod_eq_of_lt hlt
    simp only [hlt, show ¬(18 ≤ idx.1 ∧ idx.1 < 18 + 18) by omega, show 0 ≤ idx.1 ∧ idx.1 < 0 + 18 by omega,
      and_self, ↓reduceDIte, ↓reduceIte, Nat.sub_zero, hdiv, hmodNat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      show (0 : Fin 2) ≠ 1 by decide, reduceVector, map_zero, mul_zero, zero_add, Int.cast_zero, init0, hsPolyEq]
    exact congrArg wordOfZMod (add_zero _).symm
  · have hdiv : (⟨idx.1 / 18, by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
    have hmodNat : idx.1 % 18 = idx.1 - 18 := by omega
    simp only [show 18 ≤ idx.1 ∧ idx.1 < 18 + 18 by omega, and_self, ↓reduceDIte, ↓reduceIte, hdiv, hmodNat,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, show (0 : Fin 2) ≠ 1 by decide, reduceVector,
      map_zero, mul_zero, zero_add, init1, hsPolyEq]
    exact congrArg wordOfZMod (add_comm _ _)

/-- Exact denotational theorem for `precompAsInitProc`. -/
theorem den_precompAsInitProc
    (u0 u1 : Fin 274 → ℤ) (e0 : Fin 1024 → Crypto.Word) :
    ⟦precompAsInitProc⟧ (wordsOfLeaf u0, wordsOfLeaf u1, ()) (e0, ()) =
      .done (fun k : Fin 1024 =>
        if hk : k.1 < 256 then wordsOfLeaf u0 ⟨k.1, by omega⟩
        else if hk2 : k.1 < 512 then wordsOfLeaf u1 ⟨k.1 - 256, by omega⟩
        else 0#64, ()) := by
  have hinit : ∀ (t : ℕ) (ht : t ≤ 256) (k : Fin 1024),
      Fin.foldl t (fun (arr : Fin 1024 → Crypto.Word) (j : Fin t) =>
        Function.update
          (Function.update
            (Function.update
              (Function.update arr ⟨j.1, by omega⟩ (wordsOfLeaf u0 ⟨j.1, by omega⟩))
              ⟨256 + j.1, by omega⟩ (wordsOfLeaf u1 ⟨j.1, by omega⟩))
            ⟨512 + j.1, by omega⟩ 0#64)
          ⟨768 + j.1, by omega⟩ 0#64) e0 k =
      if hk : k.1 < t then wordsOfLeaf u0 ⟨k.1, by omega⟩
      else if hk2 : 256 ≤ k.1 ∧ k.1 < 256 + t then wordsOfLeaf u1 ⟨k.1 - 256, by omega⟩
      else if 512 ≤ k.1 ∧ k.1 < 512 + t then 0#64
      else if 768 ≤ k.1 ∧ k.1 < 768 + t then 0#64
      else e0 k := by
    intro t ht
    induction t with
    | zero =>
      intro k
      simp [show ¬(256 ≤ k.1 ∧ k.1 < 256) by omega, show ¬(512 ≤ k.1 ∧ k.1 < 512) by omega,
        show ¬(768 ≤ k.1 ∧ k.1 < 768) by omega]
    | succ t iht =>
      intro k
      rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      by_cases h768 : k.1 = 768 + t
      · rw [show k = ⟨768 + t, by omega⟩ from Fin.ext h768, Function.update_self]; simp; omega
      rw [Function.update_of_ne (fun h => h768 (congrArg Fin.val h))]
      by_cases h512 : k.1 = 512 + t
      · rw [show k = ⟨512 + t, by omega⟩ from Fin.ext h512, Function.update_self]; simp; omega
      rw [Function.update_of_ne (fun h => h512 (congrArg Fin.val h))]
      by_cases h256 : k.1 = 256 + t
      · rw [show k = ⟨256 + t, by omega⟩ from Fin.ext h256, Function.update_self]
        simp [show ¬(256 + t < t + 1) by omega, show 256 ≤ 256 + t by omega,
          show 256 + t < 256 + (t + 1) by omega]
      rw [Function.update_of_ne (fun h => h256 (congrArg Fin.val h))]
      by_cases h0 : k.1 = t
      · rw [show k = ⟨t, by omega⟩ from Fin.ext h0, Function.update_self]
        simp [show t < t + 1 by omega]
      rw [Function.update_of_ne (fun h => h0 (congrArg Fin.val h)), iht (by omega) k]
      by_cases c1 : k.1 < t
      · simp [c1, show k.1 < t + 1 by omega]
      · by_cases c2 : 256 ≤ k.1 ∧ k.1 < 256 + t
        · simp [c1, show ¬(k.1 < t + 1) by omega, c2, show 256 ≤ k.1 ∧ k.1 < 256 + (t + 1) by omega]
        · by_cases c3 : 512 ≤ k.1 ∧ k.1 < 512 + t
          · simp [c1, show ¬(k.1 < t + 1) by omega, c2, show ¬(256 ≤ k.1 ∧ k.1 < 256 + (t + 1)) by omega,
              c3, show 512 ≤ k.1 ∧ k.1 < 512 + (t + 1) by omega]
          · by_cases c4 : 768 ≤ k.1 ∧ k.1 < 768 + t
            · simp [c1, show ¬(k.1 < t + 1) by omega, c2, show ¬(256 ≤ k.1 ∧ k.1 < 256 + (t + 1)) by omega,
                c3, show ¬(512 ≤ k.1 ∧ k.1 < 512 + (t + 1)) by omega,
                c4, show 768 ≤ k.1 ∧ k.1 < 768 + (t + 1) by omega]
            · simp [c1, show ¬(k.1 < t + 1) by omega, c2, show ¬(256 ≤ k.1 ∧ k.1 < 256 + (t + 1)) by omega,
                c3, show ¬(512 ≤ k.1 ∧ k.1 < 512 + (t + 1)) by omega,
                c4, show ¬(768 ≤ k.1 ∧ k.1 < 768 + (t + 1)) by omega]
  run_proc [precompAsInitProc]
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  dsimp only
  trans (Fin.foldl 256 (fun (arr : Fin 1024 → Crypto.Word) (j : Fin 256) =>
      Function.update
        (Function.update
          (Function.update
            (Function.update arr ⟨j.1, by omega⟩ (wordsOfLeaf u0 ⟨j.1, by omega⟩))
            ⟨256 + j.1, by omega⟩ (wordsOfLeaf u1 ⟨j.1, by omega⟩))
          ⟨512 + j.1, by omega⟩ 0#64)
        ⟨768 + j.1, by omega⟩ 0#64) e0)
  · refine congrArg (fun f => Fin.foldl 256 f e0) ?_
    funext arr j
    simp only [show (0 : Crypto.Word) = 0#64 from rfl]
  · funext k
    rw [hinit 256 le_rfl k]
    by_cases h1 : k.1 < 256
    · simp [h1]
    · by_cases h2 : k.1 < 512
      · simp [h1, h2, show 256 ≤ k.1 by omega]
      · by_cases h3 : k.1 < 768
        · simp [h1, h2, h3, show 512 ≤ k.1 by omega]
        · simp [h1, h2, h3, show 768 ≤ k.1 by omega, show k.1 < 1024 from k.2]

private lemma precompAs_sVec0 (u0 u1 : Fin 274 → ℤ) :
    sOfPair u0 u1 0 = Negacyclic.ofCoefficients (fun j : Fin (2 ^ 8) => u0 ⟨j.1, by omega⟩) := by
  simp only [sOfPair, Pi.add_apply, sHalfL, sHalfR, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, add_zero]

private lemma precompAs_sVec1 (u0 u1 : Fin 274 → ℤ) :
    sOfPair u0 u1 1 = Negacyclic.ofCoefficients (fun j : Fin (2 ^ 8) => u1 ⟨j.1, by omega⟩) := by
  simp only [sOfPair, Pi.add_apply, sHalfL, sHalfR, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, zero_add]

private lemma precompAs_hAsRow
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (u0 u1 : Fin 274 → ℤ) (r : Fin 2) (k : Fin (2 ^ 8)) :
    ((A *ᵥ reduceVector 3329 (sOfPair u0 u1)) r).coefficients k =
      (A r 0 * Negacyclic.reduceCoefficients 3329 (Negacyclic.ofCoefficients (fun j : Fin (2 ^ 8) => u0 ⟨j.1, by omega⟩))).coefficients k +
      (A r 1 * Negacyclic.reduceCoefficients 3329 (Negacyclic.ofCoefficients (fun j : Fin (2 ^ 8) => u1 ⟨j.1, by omega⟩))).coefficients k := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, reduceVector, precompAs_sVec0, precompAs_sVec1,
    map_add, Pi.add_apply]

/-- Exact denotational theorem for `precompAsRowProc` starting from zero `out`. -/
theorem den_precompAsRowProc
    (a0 a1 : NegacyclicMod (2 ^ 8) 3329)
    (u0 u1 : Fin 274 → ℤ) (hu0 : ∀ i, (u0 i).natAbs ≤ 1) (hu1 : ∀ i, (u1 i).natAbs ≤ 1)
    (a0W a1W : Fin 256 → Crypto.Word) (outW : Fin 256 → Crypto.Word)
    (ha0 : a0W = fun j => wordOfZMod (a0.coefficients j))
    (ha1 : a1W = fun j => wordOfZMod (a1.coefficients j))
    (hout : outW = fun _ => wordOfZMod (0 : ZMod 3329)) :
    ⟦precompAsRowProc⟧ (a0W, a1W, wordsOfLeaf u0, wordsOfLeaf u1, ()) (outW, ()) =
      .done (fun j : Fin 256 => wordOfZMod
        ((a0 * Negacyclic.reduceCoefficients 3329 (Negacyclic.ofCoefficients (fun k : Fin (2 ^ 8) => u0 ⟨k.1, by omega⟩))).coefficients ⟨j.1, j.2⟩ +
         (a1 * Negacyclic.reduceCoefficients 3329 (Negacyclic.ofCoefficients (fun k : Fin (2 ^ 8) => u1 ⟨k.1, by omega⟩))).coefficients ⟨j.1, j.2⟩), ()) := by
  let s0 : Fin (2 ^ 8) → ℤ := fun j => u0 ⟨j.1, by omega⟩
  let s1 : Fin (2 ^ 8) → ℤ := fun j => u1 ⟨j.1, by omega⟩
  have hs0 : ∀ j, (s0 j).natAbs ≤ 1 := fun j => hu0 _
  have hs1 : ∀ j, (s1 j).natAbs ≤ 1 := fun j => hu1 _
  have hs0Eq : slice 0 256 (by decide) (wordsOfLeaf u0) = fun j => wordOfInt (s0 j) := by
    funext j; simp [slice, wordsOfLeaf, s0]
  have hs1Eq : slice 0 256 (by decide) (wordsOfLeaf u1) = fun j => wordOfInt (s1 j) := by
    funext j; simp [slice, wordsOfLeaf, s1]
  let p0 : Fin 256 → ZMod 3329 := fun j =>
    (0 : ZMod 3329) + (a0 * Negacyclic.reduceCoefficients 3329 (Negacyclic.ofCoefficients s0)).coefficients ⟨j.1, j.2⟩
  run_proc [precompAsRowProc]
  dsimp only [Ctx.Val, Kind.Val, Kind.ValOf, Shape.Val]
  rw [den_negacyclicDotTernaryProc 256 le_256_256 a0 s0 hs0 (fun _ => 0) a0W _ outW ha0 hs0Eq hout]
  dsimp only [ITree.bind]
  rw [den_negacyclicDotTernaryProc 256 le_256_256 a1 s1 hs1 p0 a1W _ _ ha1 hs1Eq rfl]
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  funext j
  dsimp only [p0, s0, s1]
  rw [zero_add]
  rfl

/-- Exact denotational theorem for `precompAsProc`: computes `wordsOfEntry (makeEntry A (sOfPair u0 u1))`. -/
theorem den_precompAsProc
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (u0 u1 : Fin 274 → ℤ) (hu0 : ∀ i, (u0 i).natAbs ≤ 1) (hu1 : ∀ i, (u1 i).natAbs ≤ 1)
    (e0 : Fin 1024 → Crypto.Word) :
    ⟦precompAsProc⟧ (wordsOfMatA A, wordsOfLeaf u0, wordsOfLeaf u1, ()) (e0, ()) =
      .done (wordsOfEntry (makeEntry A (sOfPair u0 u1)), ()) := by
  have hA00 : slice 0 256 (by decide) (wordsOfMatA A) = fun j => wordOfZMod ((A 0 0).coefficients j) :=
    slice_wordsOfMatA A 0 0 (by decide)
  have hA01 : slice 256 256 (by decide) (wordsOfMatA A) = fun j => wordOfZMod ((A 0 1).coefficients j) :=
    slice_wordsOfMatA A 0 1 (by decide)
  have hA10 : slice 512 256 (by decide) (wordsOfMatA A) = fun j => wordOfZMod ((A 1 0).coefficients j) :=
    slice_wordsOfMatA A 1 0 (by decide)
  have hA11 : slice 768 256 (by decide) (wordsOfMatA A) = fun j => wordOfZMod ((A 1 1).coefficients j) :=
    slice_wordsOfMatA A 1 1 (by decide)
  let initArr : Fin 1024 → Crypto.Word := fun k =>
    if hk : k.1 < 256 then wordsOfLeaf u0 ⟨k.1, by omega⟩
    else if hk2 : k.1 < 512 then wordsOfLeaf u1 ⟨k.1 - 256, by omega⟩
    else 0#64
  have hz512 : slice 512 256 (by decide) initArr = fun _ => wordOfZMod (0 : ZMod 3329) := by
    funext k
    simp only [initArr, slice, wordOfZMod, ZMod.val_zero, show ¬(512 + k.1 < 256) by omega,
      show ¬(512 + k.1 < 512) by omega, ↓reduceDIte]
  have hz768 : slice 768 256 (by decide) initArr = fun _ => wordOfZMod (0 : ZMod 3329) := by
    funext k
    simp only [initArr, slice, wordOfZMod, ZMod.val_zero, show ¬(768 + k.1 < 256) by omega,
      show ¬(768 + k.1 < 512) by omega, ↓reduceDIte]
  run_proc [precompAsProc]
  dsimp only [Ctx.Val, Kind.Val, Kind.ValOf, Shape.Val]
  rw [den_precompAsInitProc]
  dsimp only [ITree.bind]
  rw [den_precompAsRowProc (A 0 0) (A 0 1) u0 u1 hu0 hu1 _ _ _ hA00 hA01 hz512]
  dsimp only [ITree.bind]
  rw [den_precompAsRowProc (A 1 0) (A 1 1) u0 u1 hu0 hu1 _ _ _ hA10 hA11
    (by rw [slice_splice_disjoint (by decide) (Or.inl (by omega))]; exact hz768)]
  dsimp only [ITree.map]
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  funext idx
  by_cases h512 : idx.1 < 512
  · unfold splice wordsOfEntry makeEntry
    simp only [h512, show ¬(768 ≤ idx.1 ∧ idx.1 < 768 + 256) by omega,
      show ¬(512 ≤ idx.1 ∧ idx.1 < 512 + 256) by omega, ↓reduceDIte]
    by_cases h256 : idx.1 < 256
    · have hdiv : (⟨idx.1 / 256, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
      have hmodNat : idx.1 % 256 = idx.1 := Nat.mod_eq_of_lt h256
      simp only [h256, ↓reduceDIte, hdiv, hmodNat, precompAs_sVec0, Negacyclic.coefficients_ofCoefficients,
        wordsOfLeaf]
    · have hdiv : (⟨idx.1 / 256, by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
      have hmodNat : idx.1 % 256 = idx.1 - 256 := by omega
      simp only [h256, ↓reduceDIte, hdiv, hmodNat, precompAs_sVec1, Negacyclic.coefficients_ofCoefficients,
        wordsOfLeaf]
  · by_cases h768 : idx.1 < 768
    · have hdiv : (⟨(idx.1 - 512) / 256, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
      have hk : (⟨(idx.1 - 512) % 256, Nat.mod_lt _ (by omega)⟩ : Fin (2 ^ 8)) = ⟨idx.1 - 512, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      unfold splice wordsOfEntry makeEntry
      simp only [h512, show ¬(768 ≤ idx.1 ∧ idx.1 < 768 + 256) by omega,
        show 512 ≤ idx.1 ∧ idx.1 < 512 + 256 by omega, and_self, ↓reduceDIte]
      rw [hdiv, hk, precompAs_hAsRow A u0 u1 0 ⟨idx.1 - 512, by omega⟩]
    · have hdiv : (⟨(idx.1 - 512) / 256, by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
      have hk : (⟨(idx.1 - 512) % 256, Nat.mod_lt _ (by omega)⟩ : Fin (2 ^ 8)) = ⟨idx.1 - 768, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      unfold splice wordsOfEntry makeEntry
      simp only [h512, show 768 ≤ idx.1 ∧ idx.1 < 768 + 256 by omega, and_self, ↓reduceDIte]
      rw [hdiv, hk, precompAs_hAsRow A u0 u1 1 ⟨idx.1 - 768, by omega⟩]

/-- Exact denotational theorem for `evalH2Proc`: computes `wordsOfHash (h2OfEntry v em)`. -/
theorem den_evalH2Proc
    (v : MitMEntry) (em : Fin 32 → ℤ) (hem : ∀ i, (em i).natAbs ≤ 1)
    (out0 : Fin 32 → Crypto.Word) :
    ⟦evalH2Proc⟧ (wordsOfEntry v, wordsOfLeaf em, ()) (out0, ()) =
      .done (wordsOfHash (h2OfEntry v em), ()) := by
  let stepRow (baseV baseE baseO : ℕ) (hbV : baseV + 16 ≤ 1024) (hbE : baseE + 16 ≤ 32)
      (hbO : baseO + 16 ≤ 32) (arr : Fin 32 → Crypto.Word) (j : Fin 16) : Fin 32 → Crypto.Word :=
    let a := wordsOfEntry v ⟨baseV + j.1, by omega⟩
    let e := wordsOfLeaf em ⟨baseE + j.1, by omega⟩
    Function.update arr ⟨baseO + j.1, by omega⟩
      (if e = 0#64 then a
       else if e = 1#64 then if a + 1#64 < 3329#64 then a + 1#64 else a + 1#64 - 3329#64
       else if a + 3328#64 < 3329#64 then a + 3328#64 else a + 3328#64 - 3329#64)
  have hfoldRow : ∀ (baseV baseE baseO : ℕ) (hbV : baseV + 16 ≤ 1024) (hbE : baseE + 16 ≤ 32)
      (hbO : baseO + 16 ≤ 32) (arr0 : Fin 32 → Crypto.Word) (t : ℕ) (ht : t ≤ 16) (k : Fin 32),
      Fin.foldl t (fun arr (j : Fin t) => stepRow baseV baseE baseO hbV hbE hbO arr ⟨j.1, by omega⟩) arr0 k =
      if hk : baseO ≤ k.1 ∧ k.1 < baseO + t then
        let a := wordsOfEntry v ⟨baseV + (k.1 - baseO), by omega⟩
        let e := wordsOfLeaf em ⟨baseE + (k.1 - baseO), by omega⟩
        if e = 0#64 then a
        else if e = 1#64 then if a + 1#64 < 3329#64 then a + 1#64 else a + 1#64 - 3329#64
        else if a + 3328#64 < 3329#64 then a + 3328#64 else a + 3328#64 - 3329#64
      else arr0 k := by
    intro baseV baseE baseO hbV hbE hbO arr0 t ht
    induction t with
    | zero => intro k; simp
    | succ t iht =>
      intro k
      rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      unfold stepRow
      by_cases hk : k.1 = baseO + t
      · rw [show k = ⟨baseO + t, by omega⟩ from Fin.ext hk, Function.update_self]
        simp [show baseO ≤ baseO + t by omega, show baseO + t < baseO + (t + 1) by omega]
      · rw [Function.update_of_ne (fun h => hk (congrArg Fin.val h)), iht (by omega) k]
        by_cases hlt : baseO ≤ k.1 ∧ k.1 < baseO + t
        · simp [hlt, show baseO ≤ k.1 ∧ k.1 < baseO + (t + 1) by omega]
        · simp [hlt, show ¬(baseO ≤ k.1 ∧ k.1 < baseO + (t + 1)) by omega]
  run_proc [evalH2Proc]
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  dsimp only
  trans (Fin.foldl 16 (stepRow (768 + 18) 16 16 (by omega) (by omega) (by omega))
    (Fin.foldl 16 (stepRow (512 + 18) 0 0 (by omega) (by omega) (by omega)) out0))
  · refine congrArg₂ (fun f1 f2 => Fin.foldl 16 f2 (Fin.foldl 16 f1 out0)) ?_ ?_
    · funext arr j
      unfold stepRow
      simp only [Nat.zero_add, show (0 : Crypto.Word) = 0#64 from rfl, show (1 : Crypto.Word) = 1#64 from rfl,
        show (3328 : Crypto.Word) = 3328#64 from rfl, show (3329 : Crypto.Word) = 3329#64 from rfl,
        wordOfZMod_xor1_eq_zero, BitVec.lt_def]
      split_ifs <;> rfl
    · funext arr j
      unfold stepRow
      simp only [show (0 : Crypto.Word) = 0#64 from rfl, show (1 : Crypto.Word) = 1#64 from rfl,
        show (3328 : Crypto.Word) = 3328#64 from rfl, show (3329 : Crypto.Word) = 3329#64 from rfl,
        wordOfZMod_xor1_eq_zero, BitVec.lt_def]
      split_ifs <;> rfl
  · funext k
    have hR1 := hfoldRow (768 + 18) 16 16 (by omega) (by omega) (by omega)
      (Fin.foldl 16 (stepRow (512 + 18) 0 0 (by omega) (by omega) (by omega)) out0) 16 le_rfl k
    have hR0 := hfoldRow (512 + 18) 0 0 (by omega) (by omega) (by omega) out0 16 le_rfl k
    simp only [Fin.eta] at hR1 hR0
    rw [hR1, hR0]
    by_cases hk16 : k.1 < 16
    · simp only [show ¬(16 ≤ k.1 ∧ k.1 < 16 + 16) by omega, show 0 ≤ k.1 ∧ k.1 < 0 + 16 by omega,
        and_self, ↓reduceDIte, Nat.sub_zero, Nat.zero_add]
      have hv0 : wordsOfEntry v ⟨512 + 18 + k.1, by omega⟩ =
          wordOfZMod ((v.2 0).coefficients ⟨18 + k.1, by omega⟩) := by
        unfold wordsOfEntry
        simp only [show ¬(512 + 18 + k.1 < 512) by omega, ↓reduceDIte]
        have hdiv : (⟨(512 + 18 + k.1 - 512) / 256, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
        have hmod : (⟨(512 + 18 + k.1 - 512) % 256, Nat.mod_lt _ (by omega)⟩ : Fin 256) = ⟨18 + k.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hdiv, hmod]
      have hh0 : wordsOfHash (h2OfEntry v em) k =
          wordOfZMod ((v.2 0).coefficients ⟨18 + k.1, by omega⟩ + ((em ⟨k.1, by omega⟩ : ℤ) : ZMod 3329)) := by
        unfold wordsOfHash h2OfEntry
        dsimp only
        have hdiv : (⟨k.1 / 16, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
        have hmod : k.1 % 16 = k.1 := Nat.mod_eq_of_lt hk16
        simp only [hdiv, hmod, ↓reduceIte]
      rw [hv0, hh0]; exact ternary_add_wordOfZMod _ _ (hem _)
    · simp only [show 16 ≤ k.1 ∧ k.1 < 16 + 16 by omega, and_self, ↓reduceDIte]
      have hv1 : wordsOfEntry v ⟨768 + 18 + (k.1 - 16), by omega⟩ =
          wordOfZMod ((v.2 1).coefficients ⟨18 + (k.1 - 16), by omega⟩) := by
        unfold wordsOfEntry
        simp only [show ¬(768 + 18 + (k.1 - 16) < 512) by omega, ↓reduceDIte]
        have hdiv : (⟨(768 + 18 + (k.1 - 16) - 512) / 256, by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
        have hmod : (⟨(768 + 18 + (k.1 - 16) - 512) % 256, Nat.mod_lt _ (by omega)⟩ : Fin 256) = ⟨18 + (k.1 - 16), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hdiv, hmod]
      have hh1 : wordsOfHash (h2OfEntry v em) k =
          wordOfZMod ((v.2 1).coefficients ⟨18 + (k.1 - 16), by omega⟩ +
            ((em ⟨16 + (k.1 - 16), by omega⟩ : ℤ) : ZMod 3329)) := by
        unfold wordsOfHash h2OfEntry
        dsimp only
        have hdiv : (⟨k.1 / 16, by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
        have hmod : k.1 % 16 = k.1 - 16 := by omega
        simp only [hdiv, hmod, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      rw [hv1, hh1]; exact ternary_add_wordOfZMod _ _ (hem _)

/-- Exact denotational theorem for `addEntryProc`: computes `wordsOfEntry (addEntry a b)`. -/
theorem den_addEntryProc (a b : MitMEntry) (out0 : Fin 1024 → Crypto.Word) :
    ⟦addEntryProc⟧ (wordsOfEntry a, wordsOfEntry b, ()) (out0, ()) =
      .done (wordsOfEntry (addEntry a b), ()) := by
  run_proc [addEntryProc]
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  funext k
  unfold Crypto.Lang.splice Crypto.Lang.slice wordsOfEntry addEntry
  by_cases hlt : k.1 < 512
  · have hnot : ¬(512 ≤ k.1 ∧ k.1 < 512 + 512) := by omega
    have h0 : 0 ≤ k.1 ∧ k.1 < 0 + 512 := by omega
    simp only [hnot, h0, hlt, ↓reduceDIte, and_self, Nat.zero_add, Nat.sub_zero, Pi.add_apply, map_add, wordOfInt_add]
  · have h512 : 512 ≤ k.1 ∧ k.1 < 512 + 512 := ⟨by omega, by have := k.2; omega⟩
    have hadd : 512 + (k.1 - 512) = k.1 := by omega
    simp only [h512, hlt, ↓reduceDIte, and_self, hadd, Pi.add_apply, map_add,
      show (3329 : Crypto.Word) = 3329#64 from rfl, apply_ite Prod.fst]
    exact wordOfZMod_add_fast _ _

/-- Exact denotational theorem for `subMod3329Proc`: componentwise subtraction mod `3329`. -/
theorem den_subMod3329Proc (K : ℕ) (x y : Fin K → ZMod 3329) (out0 : Fin K → Crypto.Word) :
    ⟦subMod3329Proc K⟧ (fun j => wordOfZMod (x j), fun j => wordOfZMod (y j), ()) (out0, ()) =
      .done (fun j => wordOfZMod (x j - y j), ()) := by
  run_proc [subMod3329Proc]
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  dsimp only
  have hfold : ∀ (t : ℕ) (ht : t ≤ K) (k : Fin K),
      Fin.foldl t (fun (arr : Fin K → Crypto.Word) (j : Fin t) =>
        let s := wordOfZMod (x ⟨j.1, by omega⟩) + 3329#64 - wordOfZMod (y ⟨j.1, by omega⟩)
        Function.update arr ⟨j.1, by omega⟩ (if s < 3329#64 then s else s - 3329#64)) out0 k =
      if k.1 < t then wordOfZMod (x k - y k) else out0 k := by
    intro t ht
    induction t with
    | zero => intro k; simp
    | succ t iht =>
      intro k
      rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      by_cases hk : k.1 = t
      · rw [show k = ⟨t, by omega⟩ from Fin.ext hk, Function.update_self]
        simp only [show t < t + 1 by omega, ↓reduceIte]
        exact wordOfZMod_sub_fast _ _
      · rw [Function.update_of_ne (fun h => hk (congrArg Fin.val h)), iht (by omega) k]
        by_cases hlt : k.1 < t
        · simp [hlt, show k.1 < t + 1 by omega]
        · simp [hlt, show ¬(k.1 < t + 1) by omega]
  trans (Fin.foldl K (fun (arr : Fin K → Crypto.Word) (j : Fin K) =>
      let s := wordOfZMod (x j) + 3329#64 - wordOfZMod (y j)
      Function.update arr j (if s < 3329#64 then s else s - 3329#64)) out0)
  · refine congrArg (fun f => Fin.foldl K f out0) ?_
    funext arr j
    simp only [BitVec.lt_def, show (3329 : Crypto.Word) = 3329#64 from rfl]
    split_ifs <;> rfl
  · funext k
    have h := hfold K le_rfl k
    simp only [Fin.eta, k.2, ↓reduceIte] at h
    exact h

/-- Specialized `subMod3329Proc` for `wordsOfHash`. -/
theorem den_subMod3329Proc_hash {k : ℕ} (h1 h2 : Fin 2 → Fin k → ZMod 3329)
    (out0 : Fin (2 * k) → Crypto.Word) :
    ⟦subMod3329Proc (2 * k)⟧ (wordsOfHash h1, wordsOfHash h2, ()) (out0, ()) =
      .done (wordsOfHash (h1 - h2), ()) := by
  have h := den_subMod3329Proc (2 * k)
    (fun idx =>
      have hk : 0 < k := by cases k with | zero => exact absurd idx.2 (by simp) | succ _ => exact Nat.succ_pos _
      h1 ⟨idx.1 / k, Nat.div_lt_of_lt_mul (by have := idx.2; omega)⟩ ⟨idx.1 % k, Nat.mod_lt _ hk⟩)
    (fun idx =>
      have hk : 0 < k := by cases k with | zero => exact absurd idx.2 (by simp) | succ _ => exact Nat.succ_pos _
      h2 ⟨idx.1 / k, Nat.div_lt_of_lt_mul (by have := idx.2; omega)⟩ ⟨idx.1 % k, Nat.mod_lt _ hk⟩)
    out0
  exact h

private lemma natOfWords_lt_512 (w : Fin 8 → Crypto.Word) : natOfWords w < 2 ^ 512 := by
  have h := wordsNum_lt (List.ofFn w)
  simpa [natOfWords, wordBits] using h

/-- Exact denotational theorem for `horner8Proc`: computes `hornerIdx base (fun i => (digits i).toNat) % 2^512`. -/
theorem den_horner8Proc (K base : ℕ) (hb : base < 2 ^ 32)
    (digits : Fin K → Crypto.Word) (hd : ∀ i, (digits i).toNat < 2 ^ 32)
    (off0 : Fin 8 → Crypto.Word) :
    ∃ off' : Fin 8 → Crypto.Word,
      ⟦horner8Proc K base hb⟧ (digits, ()) (off0, ()) = .done (off', ()) ∧
      natOfWords off' = hornerIdx base (fun i => (digits i).toNat) % 2 ^ 512 := by
  have hforM : ∀ (n : ℕ) (ds : Fin n → Crypto.Word) (_hds : ∀ i, (ds i).toNat < 2 ^ 32)
      (c0 : Fin 1 → Crypto.Word) (off_init : Fin 8 → Crypto.Word) (a0 : ℕ)
      (_ha : natOfWords off_init = a0 % 2 ^ 512),
      ∃ (c' : Fin 1 → Crypto.Word) (off' : Fin 8 → Crypto.Word),
        Crypto.forM
          (fun (i : Fin n) (w' : (Fin 1 → Crypto.Word) × (Fin 8 → Crypto.Word) × Unit) =>
            ITree.map (fun a => (Function.update w'.1 ⟨0, by decide⟩ (ds i), a.1, w'.2.2))
              (⟦vec8MulConstAddProc base hb⟧ (Function.update w'.1 ⟨0, by decide⟩ (ds i), ()) (w'.2.1, ())))
          (c0, off_init, ()) = .done (c', off', ()) ∧
        natOfWords off' =
          Fin.foldl n (fun acc (i : Fin n) => acc * base + (ds i).toNat) a0 % 2 ^ 512 := by
    intro n
    induction n with
    | zero =>
      intro ds _ c0 off_init a0 ha
      exact ⟨c0, off_init, rfl, by simpa using ha⟩
    | succ n ih =>
      intro ds hds c0 off_init a0 ha
      rw [Crypto.forM_succ, Fin.foldl_succ]
      have hc0 : (Function.update c0 ⟨0, by decide⟩ (ds 0) 0).toNat < 2 ^ 32 := by
        simp only [Fin.mk_zero, Function.update_self]; exact hds 0
      obtain ⟨off1, hoff1_den, hoff1_nat⟩ :=
        den_vec8MulConstAddProc base hb (Function.update c0 ⟨0, by decide⟩ (ds 0)) hc0 off_init
      rw [hoff1_den]
      dsimp only [ITree.map, ITree.bind]
      have ha1 : natOfWords off1 = (a0 * base + (ds 0).toNat) % 2 ^ 512 := by
        rw [hoff1_nat, Fin.mk_zero, Function.update_self, ha,
          Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      exact ih (fun i => ds i.succ) (fun i => hds i.succ) (Function.update c0 ⟨0, by decide⟩ (ds 0))
        off1 (a0 * base + (ds 0).toNat) ha1
  run_proc [horner8Proc]
  dsimp only [Ctx.Val, Kind.Val, Kind.ValOf, Shape.Val]
  have h0 : natOfWords (fun _ : Fin 8 => (0 : Crypto.Word)) = 0 % 2 ^ 512 := by
    rw [Nat.zero_mod]; decide
  have hforM_apply : ∀ (c0 : Fin 1 → Crypto.Word) (off_init : Fin 8 → Crypto.Word),
      natOfWords off_init = 0 % 2 ^ 512 →
      ∃ off' : Fin 8 → Crypto.Word,
        ITree.map (fun x => x.2)
          (Crypto.forM
            (fun (i : Fin K) (w' : (Fin 1 → Crypto.Word) × (Fin 8 → Crypto.Word) × Unit) =>
              ITree.map (fun a => (Function.update w'.1 ⟨0, by decide⟩ (digits i), a.1, w'.2.2))
                (⟦vec8MulConstAddProc base hb⟧ (Function.update w'.1 ⟨0, by decide⟩ (digits i), ()) (w'.2.1, ())))
            (c0, off_init, ())) = .done (off', ()) ∧
        natOfWords off' = hornerIdx base (fun i => (digits i).toNat) % 2 ^ 512 := by
    intro c0 off_init ha
    obtain ⟨c', off', htree, hnat⟩ := hforM K digits hd c0 off_init 0 ha
    rw [htree]; exact ⟨off', rfl, hnat⟩
  exact hforM_apply _ _ h0

/-- Exact denotational theorem for `addrTbl1Proc`: computes `addrTbl1 k`. -/
theorem den_addrTbl1Proc (k : Fin 2 → Fin 18 → ZMod 3329) (off0 : Fin 8 → Crypto.Word) :
    ∃ off' : Fin 8 → Crypto.Word,
      ⟦addrTbl1Proc⟧ (wordsOfHash k, ()) (off0, ()) = .done (off', ()) ∧
      natOfWords off' = addrTbl1 k := by
  have hd : ∀ i : Fin 36, (wordsOfHash k i).toNat < 2 ^ 32 := fun i => by
    unfold wordsOfHash; rw [wordOfZMod_toNat]
    have := ZMod.val_lt (k ⟨i.1 / 18, by omega⟩ ⟨i.1 % 18, Nat.mod_lt _ (by omega)⟩); omega
  run_proc [addrTbl1Proc]
  dsimp only [Ctx.Val, Kind.Val, Kind.ValOf, Shape.Val]
  obtain ⟨off1, h1, hnat1⟩ := den_horner8Proc 36 3329 lt_3329_2_32 (wordsOfHash k) hd off0
  rw [h1]
  dsimp only [ITree.bind]
  have hc0 : ((fun _ : Fin 1 => (0 : Crypto.Word)) 0).toNat < 2 ^ 32 := by decide
  obtain ⟨off2, h2, hnat2⟩ := den_vec8MulConstAddProc 512 lt_512_2_32 (fun _ => 0) hc0 off1
  rw [h2]
  dsimp only [ITree.map]
  refine ⟨off2, rfl, ?_⟩
  have hhorner_eq : hornerIdx 3329 (fun i : Fin 36 => (wordsOfHash k i).toNat) = idxTbl1 k := by
    unfold idxTbl1
    exact congrArg (hornerIdx 3329) (funext fun i => by unfold wordsOfHash; rw [wordOfZMod_toNat])
  have hlt1 : idxTbl1 k < 2 ^ 512 := (idxTbl1_lt k).trans (pow3329_36_lt.trans (Nat.pow_lt_pow_right (by decide) (by decide)))
  have hlt2 : 512 * idxTbl1 k < 2 ^ 512 := by
    have h1 := addrTbl1_end_lt k
    have h2 : baseL1a < 2 ^ 512 := by rw [baseL1a_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
    exact lt_of_le_of_lt ((Nat.le_add_right _ _).trans h1) h2
  rw [hnat2, show ((fun _ : Fin 1 => (0 : Crypto.Word)) 0).toNat = 0 by decide, add_zero, hnat1,
    hhorner_eq, Nat.mod_eq_of_lt hlt1, mul_comm, Nat.mod_eq_of_lt hlt2]
  rfl

/-- Exact denotational theorem for `addrL1aProc`: computes `addrL1a (natOfWords idx)` for `idx < paramCap1`. -/
theorem den_addrL1aProc (idx : Fin 8 → Crypto.Word) (hidx : natOfWords idx < paramCap1)
    (off0 : Fin 8 → Crypto.Word) :
    ∃ off' : Fin 8 → Crypto.Word,
      ⟦addrL1aProc⟧ (idx, ()) (off0, ()) = .done (off', ()) ∧
      natOfWords off' = addrL1a (natOfWords idx) := by
  run_proc [addrL1aProc]
  dsimp only [Ctx.Val, Kind.Val, Kind.ValOf, Shape.Val]
  have hc0 : ((fun _ : Fin 1 => (0 : Crypto.Word)) 0).toNat < 2 ^ 32 := by decide
  obtain ⟨off1, h1, hnat1⟩ := den_vec8MulConstAddProc 1024 lt_1024_2_32 (fun _ => 0) hc0 idx
  rw [h1]
  dsimp only [ITree.bind]
  have hb_eq : Function.update (fun _ : Fin 8 => (0 : Crypto.Word)) ⟨6, by decide⟩ 140737488355328 = wordsBaseL1a := by
    funext k
    unfold wordsBaseL1a singleLimb8
    rw [show (⟨6, by decide⟩ : Fin 8) = 6 from rfl]
    by_cases hk : k = 6
    · subst hk; simp only [Function.update_self, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp [wordBits]
    · rw [Function.update_of_ne hk]; simp [hk]
  obtain ⟨off2, h2, hnat2⟩ := den_vec8AddProc wordsBaseL1a off1
  rw [hb_eq, h2]
  dsimp only [ITree.map]
  refine ⟨off2, rfl, ?_⟩
  have hlt2 : addrL1a (natOfWords idx) < 2 ^ 512 := by
    have h1 := addrL1a_end_lt hidx
    have h2 : baseL1b < 2 ^ 512 := by rw [baseL1b_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
    exact lt_of_le_of_lt ((Nat.le_add_right _ _).trans h1) h2
  have hlt1 : natOfWords idx * 1024 < 2 ^ 512 := by
    have hle : natOfWords idx * 1024 ≤ addrL1a (natOfWords idx) := by
      unfold addrL1a; rw [mul_comm]; exact Nat.le_add_left _ _
    exact lt_of_le_of_lt hle hlt2
  rw [hnat2, natOfWords_wordsBaseL1a, hnat1,
    show ((fun _ : Fin 1 => (0 : Crypto.Word)) 0).toNat = 0 by decide, add_zero, Nat.mod_eq_of_lt hlt1,
    add_comm, mul_comm, show baseL1a + 1024 * natOfWords idx = addrL1a (natOfWords idx) from rfl,
    Nat.mod_eq_of_lt hlt2]

/-- Exact denotational theorem for `addrL1bProc`: computes `addrL1b (natOfWords idx)` for `idx < paramCap1`. -/
theorem den_addrL1bProc (idx : Fin 8 → Crypto.Word) (hidx : natOfWords idx < paramCap1)
    (off0 : Fin 8 → Crypto.Word) :
    ∃ off' : Fin 8 → Crypto.Word,
      ⟦addrL1bProc⟧ (idx, ()) (off0, ()) = .done (off', ()) ∧
      natOfWords off' = addrL1b (natOfWords idx) := by
  run_proc [addrL1bProc]
  dsimp only [Ctx.Val, Kind.Val, Kind.ValOf, Shape.Val]
  have hc0 : ((fun _ : Fin 1 => (0 : Crypto.Word)) 0).toNat < 2 ^ 32 := by decide
  obtain ⟨off1, h1, hnat1⟩ := den_vec8MulConstAddProc 1024 lt_1024_2_32 (fun _ => 0) hc0 idx
  rw [h1]
  dsimp only [ITree.bind]
  have hb_eq : Function.update (fun _ : Fin 8 => (0 : Crypto.Word)) ⟨6, by decide⟩ 281474976710656 = wordsBaseL1b := by
    funext k
    unfold wordsBaseL1b singleLimb8
    rw [show (⟨6, by decide⟩ : Fin 8) = 6 from rfl]
    by_cases hk : k = 6
    · subst hk; simp only [Function.update_self, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp [wordBits]
    · rw [Function.update_of_ne hk]; simp [hk]
  obtain ⟨off2, h2, hnat2⟩ := den_vec8AddProc wordsBaseL1b off1
  rw [hb_eq, h2]
  dsimp only [ITree.map]
  refine ⟨off2, rfl, ?_⟩
  have hlt2 : addrL1b (natOfWords idx) < 2 ^ 512 := by
    have h1 := addrL1b_end_lt hidx
    have h2 : baseTbl2 < 2 ^ 512 := by rw [baseTbl2_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
    exact lt_of_le_of_lt ((Nat.le_add_right _ _).trans h1) h2
  have hlt1 : natOfWords idx * 1024 < 2 ^ 512 := by
    have hle : natOfWords idx * 1024 ≤ addrL1b (natOfWords idx) := by
      unfold addrL1b; rw [mul_comm]; exact Nat.le_add_left _ _
    exact lt_of_le_of_lt hle hlt2
  rw [hnat2, natOfWords_wordsBaseL1b, hnat1,
    show ((fun _ : Fin 1 => (0 : Crypto.Word)) 0).toNat = 0 by decide, add_zero, Nat.mod_eq_of_lt hlt1,
    add_comm, mul_comm, show baseL1b + 1024 * natOfWords idx = addrL1b (natOfWords idx) from rfl,
    Nat.mod_eq_of_lt hlt2]

private lemma itree_bind_done_of_eq {S : ITree.Sig} {α β : Type} {t : ITree S α} {a : α} {f : α → ITree S β}
    (h : t = .done a) : t.bind f = f a := by rw [h]; rfl

private lemma itree_map_done_of_eq {S : ITree.Sig} {α β : Type} {t : ITree S α} {a : α} {f : α → β}
    (h : t = .done a) : t.map f = .done (f a) := by rw [h]; rfl

/-- Exact denotational theorem for `addrTbl2Proc`: computes `addrTbl2 b2`. -/
theorem den_addrTbl2Proc (b2 : Fin 2 → Fin 16 → ZMod 3329) (off0 : Fin 8 → Crypto.Word) :
    ∃ off' : Fin 8 → Crypto.Word,
      ⟦addrTbl2Proc⟧ (wordsOfHash b2, ()) (off0, ()) = .done (off', ()) ∧
      natOfWords off' = addrTbl2 b2 := by
  have hd : ∀ i : Fin 32, (wordsOfHash b2 i).toNat < 2 ^ 32 := fun i => by
    unfold wordsOfHash; rw [wordOfZMod_toNat]
    have := ZMod.val_lt (b2 ⟨i.1 / 16, by omega⟩ ⟨i.1 % 16, Nat.mod_lt _ (by omega)⟩); omega
  run_proc [addrTbl2Proc]
  obtain ⟨off1, h1, hnat1⟩ := den_horner8Proc 32 3329 lt_3329_2_32 (wordsOfHash b2) hd off0
  have hc0 : ((fun _ : Fin 1 => (0 : Crypto.Word)) 0).toNat < 2 ^ 32 := by decide
  obtain ⟨off2, h2, hnat2⟩ := den_vec8MulConstAddProc 1073741824 lt_2_30_2_32 (fun _ => 0) hc0 off1
  obtain ⟨off3, h3, hnat3⟩ := den_vec8MulConstAddProc 536870912 lt_2_29_2_32 (fun _ => 0) hc0 off2
  have hb_eq : Function.update (fun _ : Fin 8 => (0 : Crypto.Word)) ⟨6, by decide⟩ 1125899906842624 = wordsBaseTbl2 := by
    funext k
    unfold wordsBaseTbl2 singleLimb8
    rw [show (⟨6, by decide⟩ : Fin 8) = 6 from rfl]
    by_cases hk : k = 6
    · subst hk; simp only [Function.update_self, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp [wordBits]
    · rw [Function.update_of_ne hk]; simp [hk]
  obtain ⟨off4, h4, hnat4⟩ := den_vec8AddProc wordsBaseTbl2 off3
  refine ⟨off4, ?_, ?_⟩
  · rw [itree_bind_done_of_eq h1]
    dsimp only
    rw [itree_bind_done_of_eq h2]
    dsimp only
    rw [itree_bind_done_of_eq h3]
    dsimp only
    rw [hb_eq, itree_map_done_of_eq h4]
  · have hhorner_eq : hornerIdx 3329 (fun i : Fin 32 => (wordsOfHash b2 i).toNat) = idxTbl2 b2 := by
      unfold idxTbl2
      exact congrArg (hornerIdx 3329) (funext fun i => by unfold wordsOfHash; rw [wordOfZMod_toNat])
    have h2_30 : (1073741824 : ℕ) = 2 ^ 30 := by norm_num
    have h2_29 : (536870912 : ℕ) = 2 ^ 29 := by norm_num
    have hlt1 : idxTbl2 b2 < 2 ^ 512 := (idxTbl2_lt b2).trans (pow3329_32_lt.trans (Nat.pow_lt_pow_right (by decide) (by decide)))
    have hlt2 : idxTbl2 b2 * 1073741824 < 2 ^ 512 := by
      have : idxTbl2 b2 < 2 ^ 375 := (idxTbl2_lt b2).trans pow3329_32_lt
      rw [h2_30]
      calc idxTbl2 b2 * 2 ^ 30 < 2 ^ 375 * 2 ^ 30 := Nat.mul_lt_mul_of_pos_right this (Nat.pow_pos (by decide))
        _ = 2 ^ 405 := by rw [← pow_add]
        _ < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
    have hlt3 : idxTbl2 b2 * 1073741824 * 536870912 < 2 ^ 512 := by
      have : idxTbl2 b2 < 2 ^ 375 := (idxTbl2_lt b2).trans pow3329_32_lt
      rw [h2_30, h2_29, mul_assoc, ← pow_add]
      calc idxTbl2 b2 * 2 ^ 59 < 2 ^ 375 * 2 ^ 59 := Nat.mul_lt_mul_of_pos_right this (Nat.pow_pos (by decide))
        _ = 2 ^ 434 := by rw [← pow_add]
        _ < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
    have hlt4 : addrTbl2 b2 < 2 ^ 512 := by
      have h1 := addrTbl2_end_lt b2
      have h2 : baseTbl3 < 2 ^ 512 := by rw [baseTbl3_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
      exact lt_of_le_of_lt ((Nat.le_add_right _ _).trans h1) h2
    rw [hnat4, natOfWords_wordsBaseTbl2, hnat3, hnat2, hnat1,
      show ((fun _ : Fin 1 => (0 : Crypto.Word)) 0).toNat = 0 by decide, add_zero, add_zero, hhorner_eq,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3]
    have hmul : idxTbl2 b2 * 1073741824 * 536870912 + baseTbl2 = addrTbl2 b2 := by
      unfold addrTbl2
      rw [h2_30, h2_29, mul_assoc, ← pow_add, add_comm, mul_comm]
    rw [hmul, Nat.mod_eq_of_lt hlt4]

private lemma hornerIdx_congr_len (B : ℕ) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (f₁ : Fin m₁ → ℕ) (f₂ : Fin m₂ → ℕ) (hf : ∀ i : Fin m₁, f₁ i = f₂ ⟨i.1, hm ▸ i.2⟩) :
    hornerIdx B f₁ = hornerIdx B f₂ := by
  subst hm
  exact congrArg (hornerIdx B) (funext hf)

private lemma hornerIdx_prefix_step (B : ℕ) {n : ℕ} (d : Fin n → ℕ) (a m : ℕ) (hm : a + m ≤ n) :
    Fin.foldl m (fun acc (j : Fin m) => acc * B + d ⟨a + j.1, by omega⟩) (hornerIdx B (fun i : Fin a => d ⟨i.1, by omega⟩)) =
      hornerIdx B (fun i : Fin (a + m) => d ⟨i.1, by omega⟩) := by
  induction m with
  | zero =>
    simp only [Fin.foldl_zero]
    unfold hornerIdx
    rfl
  | succ m ih =>
    rw [Fin.foldl_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    unfold hornerIdx
    change Fin.foldl (a + m) (fun acc (i : Fin (a + m)) => acc * B + d ⟨i.1, by omega⟩) 0 * B + d ⟨a + m, by omega⟩ =
      Fin.foldl ((a + m) + 1) (fun acc (i : Fin ((a + m) + 1)) => acc * B + d ⟨i.1, by omega⟩) 0
    rw [Fin.foldl_succ_last]
    rfl

private lemma hornerIdx_foldl_shift (B : ℕ) {m : ℕ} (f : Fin m → ℕ) (init : ℕ) :
    Fin.foldl m (fun acc (j : Fin m) => acc * B + f j) init =
      init * B ^ m + hornerIdx B f := by
  induction m with
  | zero => simp [hornerIdx]
  | succ m ih =>
    rw [Fin.foldl_succ_last, ih (fun j => f j.castSucc)]
    unfold hornerIdx
    rw [Fin.foldl_succ_last]
    ring

private lemma hornerIdx_word_foldl_oct (m : ℕ) (hm : m ≤ 10) (f : Fin m → ℕ) (hf : ∀ j, f j < 8) :
    (Fin.foldl m (fun (acc : Fin 1 → Crypto.Word) (j : Fin m) =>
      Function.update acc 0 (acc 0 * 8#64 + BitVec.ofNat 64 (f j))) (fun _ => 0#64) 0).toNat =
      hornerIdx 8 f ∧
    hornerIdx 8 f < 8 ^ m := by
  induction m with
  | zero =>
    simp [hornerIdx]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega) (fun j => f j.castSucc) (fun j => hf j.castSucc)
    rw [Fin.foldl_succ_last, Function.update_self]
    have hlt_pow : hornerIdx 8 (fun j : Fin m => f j.castSucc) * 8 + f (Fin.last m) < 8 ^ (m + 1) := by
      have hf_last := hf (Fin.last m)
      have : 8 ^ (m + 1) = 8 ^ m * 8 := pow_succ 8 m
      omega
    have hlt_64 : 8 ^ (m + 1) < 2 ^ 64 := by
      calc 8 ^ (m + 1) ≤ 8 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
        _ < 2 ^ 64 := by decide
    have hval : (Fin.foldl m (fun (acc : Fin 1 → Crypto.Word) (j : Fin m) =>
        Function.update acc 0 (acc 0 * 8#64 + BitVec.ofNat 64 (f j.castSucc))) (fun _ => 0#64) 0 * 8#64 +
        BitVec.ofNat 64 (f (Fin.last m))).toNat =
        hornerIdx 8 (fun j : Fin m => f j.castSucc) * 8 + f (Fin.last m) := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, h1, show (8#64 : Crypto.Word).toNat = 8 by decide,
        BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by have := hf (Fin.last m); omega), Nat.mod_eq_of_lt (by omega)]
    have hhor : hornerIdx 8 f = hornerIdx 8 (fun j : Fin m => f j.castSucc) * 8 + f (Fin.last m) := by
      unfold hornerIdx; rw [Fin.foldl_succ_last]
    rw [hhor]
    exact ⟨hval, hlt_pow⟩

private theorem den_packOctal14Proc (h : Fin 2 → Fin 74 → ZMod 3329)
    (g0 : Fin 14 → Crypto.Word) (c0 : Fin 1 → Crypto.Word) :
    let dNat : Fin 148 → ℕ := fun i =>
      (bucket8Vec h ⟨i.1 / 74, by omega⟩ ⟨i.1 % 74, Nat.mod_lt _ (by omega)⟩).val
    let gNat : Fin 14 → ℕ := fun k => hornerIdx 8 (fun j : Fin 10 => dNat ⟨10 * k.1 + j.1, by omega⟩)
    let remNat : ℕ := hornerIdx 8 (fun j : Fin 8 => dNat ⟨140 + j.1, by omega⟩)
    ⟦packOctal14Proc⟧ (wordsOfHash h, ()) (g0, c0, ()) =
      .done (fun k => BitVec.ofNat 64 (gNat k), fun _ => BitVec.ofNat 64 remNat, ()) := by
  intro dNat gNat remNat
  have hd_lt8 : ∀ i : Fin 148, dNat i < 8 := fun i =>
    (bucket8Vec h ⟨i.1 / 74, by omega⟩ ⟨i.1 % 74, Nat.mod_lt _ (by omega)⟩).isLt
  have hdiv_eq : ∀ i : Fin 148, wordsOfHash h i / 417 = BitVec.ofNat 64 (dNat i) := by
    intro k
    apply BitVec.eq_of_toNat_eq
    dsimp only [dNat]
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, show (417 : Crypto.Word).toNat = 417 by decide,
      show 2 ^ wordBits = 2 ^ 64 from rfl]
    unfold wordsOfHash bucket8Vec bucket8
    rw [wordOfZMod_toNat]
    have hlt := ZMod.val_lt (h ⟨k.1 / 74, by omega⟩ ⟨k.1 % 74, Nat.mod_lt _ (by omega)⟩)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hg_lt : ∀ k : Fin 14, gNat k < 8 ^ 10 := fun k =>
    (hornerIdx_word_foldl_oct 10 le_rfl (fun j => dNat ⟨10 * k.1 + j.1, by omega⟩)
      (fun j => hd_lt8 _)).2
  have hrem_lt : remNat < 8 ^ 8 :=
    (hornerIdx_word_foldl_oct 8 (by omega) (fun j => dNat ⟨140 + j.1, by omega⟩)
      (fun j => hd_lt8 _)).2
  have hg_toNat : ∀ k : Fin 14, (BitVec.ofNat 64 (gNat k) : Crypto.Word).toNat = gNat k := fun k => by
    rw [BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl]
    exact Nat.mod_eq_of_lt ((hg_lt k).trans (by norm_num))
  have hrem_toNat : (BitVec.ofNat 64 remNat : Crypto.Word).toNat = remNat := by
    rw [BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl]
    exact Nat.mod_eq_of_lt (hrem_lt.trans (by norm_num))
  run_proc [packOctal14Proc]
  refine congrArg ITree.done (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext k
    dsimp only
    simp only [Fin.mk_zero]
    have hfold_eq : ∀ f,
        (∀ acc (j : Fin 10), f acc j =
          Function.update acc 0 (acc 0 * 8#64 + BitVec.ofNat 64 (dNat ⟨10 * k.1 + j.1, by omega⟩))) →
        Fin.foldl 10 f (fun _ => 0) =
          Fin.foldl 10 (fun (acc : Fin 1 → Crypto.Word) (j : Fin 10) =>
            Function.update acc 0 (acc 0 * 8#64 + BitVec.ofNat 64 (dNat ⟨10 * k.1 + j.1, by omega⟩)))
            (fun _ => 0#64) := by
      intro f hf
      exact congrFun (congrArg (Fin.foldl 10) (funext fun acc => funext fun j => hf acc j)) _
    rw [hfold_eq]
    · apply BitVec.eq_of_toNat_eq
      rw [(hornerIdx_word_foldl_oct 10 le_rfl (fun j => dNat ⟨10 * k.1 + j.1, by omega⟩)
        (fun j => hd_lt8 _)).1, hg_toNat k]
    · intro acc j
      simp only [Crypto.Lang.slice, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
      have hidx : (⟨0 + (j.1 + 10 * k.1), by omega⟩ : Fin 148) = ⟨10 * k.1 + j.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hdiv_eq]; rfl
  · dsimp only
    simp only [Fin.mk_zero]
    have hinit : Function.update c0 0 0 = fun _ => 0#64 := by
      funext i; fin_cases i; simp
    have hfold_eq : ∀ f,
        (∀ acc (j : Fin 8), f acc j =
          Function.update acc 0 (acc 0 * 8#64 + BitVec.ofNat 64 (dNat ⟨140 + j.1, by omega⟩))) →
        Fin.foldl 8 f (Function.update c0 0 0) =
          Fin.foldl 8 (fun (acc : Fin 1 → Crypto.Word) (j : Fin 8) =>
            Function.update acc 0 (acc 0 * 8#64 + BitVec.ofNat 64 (dNat ⟨140 + j.1, by omega⟩)))
            (fun _ => 0#64) := by
      intro f hf
      rw [hinit]
      exact congrFun (congrArg (Fin.foldl 8) (funext fun acc => funext fun j => hf acc j)) _
    rw [hfold_eq]
    · funext i; fin_cases i
      apply BitVec.eq_of_toNat_eq
      change (Fin.foldl 8 (fun (acc : Fin 1 → Crypto.Word) (j : Fin 8) =>
          Function.update acc 0 (acc 0 * 8#64 + BitVec.ofNat 64 (dNat ⟨140 + j.1, by omega⟩)))
          (fun _ => 0#64) 0).toNat = (BitVec.ofNat 64 remNat).toNat
      rw [(hornerIdx_word_foldl_oct 8 (by omega) (fun j => dNat ⟨140 + j.1, by omega⟩)
        (fun j => hd_lt8 _)).1, hrem_toNat]
    · intro acc j
      simp only [Crypto.Lang.slice]
      rw [hdiv_eq]; rfl

/-- Exact denotational theorem for `addrTbl3Proc`: computes `addrTbl3 (bucket8Vec h)`. -/
theorem den_addrTbl3Proc (h : Fin 2 → Fin 74 → ZMod 3329) (off0 : Fin 8 → Crypto.Word) :
    ∃ off' : Fin 8 → Crypto.Word,
      ⟦addrTbl3Proc⟧ (wordsOfHash h, ()) (off0, ()) = .done (off', ()) ∧
      natOfWords off' = addrTbl3 (bucket8Vec h) := by
  let dNat : Fin 148 → ℕ := fun i =>
    (bucket8Vec h ⟨i.1 / 74, by omega⟩ ⟨i.1 % 74, Nat.mod_lt _ (by omega)⟩).val
  have hd_lt8 : ∀ i : Fin 148, dNat i < 8 := fun i =>
    (bucket8Vec h ⟨i.1 / 74, by omega⟩ ⟨i.1 % 74, Nat.mod_lt _ (by omega)⟩).isLt
  let gNat : Fin 14 → ℕ := fun k => hornerIdx 8 (fun j : Fin 10 => dNat ⟨10 * k.1 + j.1, by omega⟩)
  let gVec : Fin 14 → Crypto.Word := fun k => BitVec.ofNat 64 (gNat k)
  let remNat : ℕ := hornerIdx 8 (fun j : Fin 8 => dNat ⟨140 + j.1, by omega⟩)
  have hg_lt : ∀ k : Fin 14, gNat k < 8 ^ 10 := fun k =>
    (hornerIdx_word_foldl_oct 10 le_rfl (fun j => dNat ⟨10 * k.1 + j.1, by omega⟩)
      (fun j => hd_lt8 _)).2
  have hrem_lt : remNat < 8 ^ 8 :=
    (hornerIdx_word_foldl_oct 8 (by omega) (fun j => dNat ⟨140 + j.1, by omega⟩)
      (fun j => hd_lt8 _)).2
  have hg_toNat : ∀ k : Fin 14, (gVec k).toNat = gNat k := fun k => by
    dsimp only [gVec]; rw [BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl]
    exact Nat.mod_eq_of_lt ((hg_lt k).trans (by norm_num))
  have hgVec_lt32 : ∀ k : Fin 14, (gVec k).toNat < 2 ^ 32 := fun k => by
    rw [hg_toNat k]; exact (hg_lt k).trans (by norm_num)
  have hrem_toNat : (BitVec.ofNat 64 remNat : Crypto.Word).toNat = remNat := by
    rw [BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl]
    exact Nat.mod_eq_of_lt (hrem_lt.trans (by norm_num))
  have hrem_lt32 : (BitVec.ofNat 64 remNat : Crypto.Word).toNat < 2 ^ 32 := by
    rw [hrem_toNat]; exact hrem_lt.trans (by norm_num)
  have hhorner_combine : hornerIdx 1073741824 gNat * 16777216 + remNat = idxTbl3 (bucket8Vec h) := by
    have h14 : ∀ (t : ℕ) (ht : t ≤ 14),
        hornerIdx (8 ^ 10) (fun k : Fin t => gNat ⟨k.1, by omega⟩) =
          hornerIdx 8 (fun i : Fin (10 * t) => dNat ⟨i.1, by omega⟩) := by
      intro t ht
      induction t with
      | zero => simp [hornerIdx]
      | succ t ih =>
        have hlhs : hornerIdx (8 ^ 10) (fun k : Fin (t + 1) => gNat ⟨k.1, by omega⟩) =
            hornerIdx (8 ^ 10) (fun k : Fin t => gNat ⟨k.1, by omega⟩) * 8 ^ 10 + gNat ⟨t, by omega⟩ := by
          unfold hornerIdx; rw [Fin.foldl_succ_last]; rfl
        rw [hlhs, ih (by omega)]
        have hstep := hornerIdx_prefix_step 8 dNat (10 * t) 10 (by omega)
        rw [hornerIdx_foldl_shift] at hstep
        exact hstep.trans (hornerIdx_congr_len 8 (by omega) _ _ (fun _ => rfl))
    have h140 := h14 14 le_rfl
    have hrem_step := hornerIdx_prefix_step 8 dNat 140 8 (by omega)
    rw [hornerIdx_foldl_shift] at hrem_step
    rw [show (1073741824 : ℕ) = 8 ^ 10 by norm_num, show (16777216 : ℕ) = 8 ^ 8 by norm_num,
      show hornerIdx (8 ^ 10) gNat = hornerIdx (8 ^ 10) (fun k : Fin 14 => gNat ⟨k.1, k.2⟩) from rfl,
      h140]
    exact hrem_step.trans (hornerIdx_congr_len 8 (by norm_num) _ _ (fun _ => rfl))
  run_proc [addrTbl3Proc]
  have h0 := den_packOctal14Proc h (fun _ => 0) (fun _ => 0)
  obtain ⟨off1, h1, hnat1⟩ := den_horner8Proc 14 1073741824 lt_2_30_2_32 gVec hgVec_lt32 off0
  obtain ⟨off2, h2, hnat2⟩ := den_vec8MulConstAddProc 16777216 lt_2_24_2_32
    (fun _ => BitVec.ofNat 64 remNat) hrem_lt32 off1
  have hc0 : ((fun _ : Fin 1 => (0 : Crypto.Word)) 0).toNat < 2 ^ 32 := by decide
  obtain ⟨off3, h3, hnat3⟩ := den_vec8MulConstAddProc 16384 lt_16384_2_32 (fun _ => 0) hc0 off2
  have hb_eq : Function.update (fun _ : Fin 8 => (0 : Crypto.Word)) ⟨7, by decide⟩ 1024 = wordsBaseTbl3 := by
    funext k
    unfold wordsBaseTbl3 singleLimb8
    rw [show (⟨7, by decide⟩ : Fin 8) = 7 from rfl]
    by_cases hk : k = 7
    · subst hk; simp only [Function.update_self, ↓reduceIte]; decide
    · rw [Function.update_of_ne hk]; simp [hk]
  obtain ⟨off4, h4, hnat4⟩ := den_vec8AddProc wordsBaseTbl3 off3
  have hzero_c : Function.update (fun _ : Fin 1 => BitVec.ofNat 64 remNat) ⟨0, by decide⟩ 0 = fun _ => 0 := by
    funext i; fin_cases i; simp
  have h3' : ⟦vec8MulConstAddProc 16384 lt_16384_2_32⟧
      (Function.update (fun _ : Fin 1 => BitVec.ofNat 64 remNat) ⟨0, by decide⟩ 0, ()) (off2, ()) =
      .done (off3, ()) := by
    rw [hzero_c]; exact h3
  have h4' : ⟦vec8AddProc⟧ (Function.update (fun _ : Fin 8 => (0 : Crypto.Word)) ⟨7, by decide⟩ 1024, ()) (off3, ()) =
      .done (off4, ()) := by
    rw [hb_eq]; exact h4
  refine ⟨off4, ?_, ?_⟩
  · rw [itree_bind_done_of_eq h0]
    dsimp only
    rw [itree_bind_done_of_eq h1]
    dsimp only
    rw [itree_bind_done_of_eq h2]
    dsimp only
    rw [itree_bind_done_of_eq h3']
    dsimp only
    exact itree_map_done_of_eq h4'
  · have hhorner_g : hornerIdx 1073741824 (fun k : Fin 14 => (gVec k).toNat) = hornerIdx 1073741824 gNat :=
      congrArg (hornerIdx 1073741824) (funext hg_toNat)
    have hlt2 : idxTbl3 (bucket8Vec h) < 2 ^ 512 :=
      (idxTbl3_lt _).trans (Nat.pow_lt_pow_right (by decide) (by decide))
    have hlt1 : hornerIdx 1073741824 gNat < 2 ^ 512 := by
      have : hornerIdx 1073741824 gNat ≤ idxTbl3 (bucket8Vec h) := by
        rw [← hhorner_combine]; exact le_trans (Nat.le_mul_of_pos_right _ (by decide)) (Nat.le_add_right _ _)
      exact lt_of_le_of_lt this hlt2
    have hlt4 : addrTbl3 (bucket8Vec h) < 2 ^ 512 := by
      have h1 := addrTbl3_end_lt (bucket8Vec h)
      have h2 : (2 ^ 459 : ℕ) < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
      exact lt_of_le_of_lt ((Nat.le_add_right _ _).trans h1) h2
    have hlt3 : idxTbl3 (bucket8Vec h) * 16384 < 2 ^ 512 := by
      have hle : idxTbl3 (bucket8Vec h) * 16384 ≤ addrTbl3 (bucket8Vec h) := by
        unfold addrTbl3; rw [mul_comm]; exact Nat.le_add_left _ _
      exact lt_of_le_of_lt hle hlt4
    rw [hnat4, natOfWords_wordsBaseTbl3, hnat3, hnat2, hnat1, hhorner_g, hrem_toNat,
      show ((fun _ : Fin 1 => (0 : Crypto.Word)) 0).toNat = 0 by decide, add_zero,
      Nat.mod_eq_of_lt hlt1, hhorner_combine, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3,
      add_comm, mul_comm,
      show baseTbl3 + 16384 * idxTbl3 (bucket8Vec h) = addrTbl3 (bucket8Vec h) from rfl,
      Nat.mod_eq_of_lt hlt4]

private lemma wordOfInt_neg (z : ℤ) : 0#64 - wordOfInt z = wordOfInt (-z) := by
  have h : wordOfInt (-z) + wordOfInt z = 0#64 := by
    rw [← wordOfInt_add, neg_add_cancel, wordOfInt_zero]
  apply BitVec.eq_of_toNat_eq
  have h0 : (0#64 : Crypto.Word).toNat = 0 := by decide
  have ha := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, h0, show 2 ^ wordBits = 2 ^ 64 from rfl] at ha
  rw [BitVec.toNat_sub, h0, show 2 ^ wordBits = 2 ^ 64 from rfl]
  have h1 := (wordOfInt (-z)).isLt
  have h2 := (wordOfInt z).isLt
  rw [show 2 ^ wordBits = 2 ^ 64 from rfl] at h1 h2
  omega

private lemma sum_fin512_eq (f : Fin 2 → Fin (2 ^ 8) → ℕ) :
    (∑ k : Fin 512, f ⟨k.1 / 256, by omega⟩ ⟨k.1 % 256, Nat.mod_lt _ (by omega)⟩) =
      ∑ i : Fin 2, ∑ j : Fin (2 ^ 8), f i j := by
  let e : Fin 512 ≃ Fin 2 × Fin (2 ^ 8) :=
    { toFun := fun k => (⟨k.1 / 256, by omega⟩, ⟨k.1 % 256, Nat.mod_lt _ (by omega)⟩)
      invFun := fun p => ⟨p.1.1 * 256 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
      left_inv := fun k => Fin.ext (by dsimp; omega)
      right_inv := fun p => Prod.ext (Fin.ext (by dsimp; have := p.1.2; have := p.2.2; omega))
        (Fin.ext (by dsimp; have := p.1.2; have := p.2.2; omega)) }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ (fun p => f p.1 p.2) (fun _ => rfl)

private lemma wordOfInt_small_abs (z : ℤ) (hz : z.natAbs < 2 ^ 62) :
    let w := wordOfInt z
    (w < 4#64 ↔ 0 ≤ z ∧ z ≤ 3) ∧
    (¬(w < 4#64) → ((0#64 - w < 4#64) ↔ (-3 ≤ z ∧ z ≤ -1))) ∧
    (0 ≤ z ∧ z ≤ 3 → w.toNat = z.natAbs) ∧
    (-3 ≤ z ∧ z ≤ -1 → (0#64 - w).toNat = z.natAbs) := by
  dsimp only
  have h4 : (4#64 : Crypto.Word).toNat = 4 := by decide
  have hneg : 0#64 - wordOfInt z = wordOfInt (-z) := wordOfInt_neg z
  have hnonneg : ∀ y : ℤ, 0 ≤ y → y < 2 ^ 62 → (wordOfInt y).toNat = y.natAbs := by
    intro y hy hlt
    unfold wordOfInt
    have hy_eq : y = (y.natAbs : ℤ) := (Int.natAbs_of_nonneg hy).symm
    conv_lhs => rw [hy_eq]
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hneg_toNat : ∀ y : ℤ, y < 0 → y.natAbs < 2 ^ 62 → (wordOfInt y).toNat = 2 ^ 64 - y.natAbs := by
    intro y hy hlt
    have heq : wordOfInt y = 0#64 - wordOfInt (-y) := by rw [wordOfInt_neg, neg_neg]
    rw [heq, BitVec.toNat_sub, show (0#64 : Crypto.Word).toNat = 0 by decide,
      hnonneg (-y) (by omega) (by omega), Int.natAbs_neg, show 2 ^ wordBits = 2 ^ 64 from rfl]
    have hpos : 0 < y.natAbs := by omega
    rw [show 2 ^ 64 - y.natAbs + 0 = 2 ^ 64 - y.natAbs by omega, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BitVec.lt_def, h4]
    by_cases h0 : 0 ≤ z
    · rw [hnonneg z h0 (by omega)]; omega
    · rw [hneg_toNat z (by omega) hz]; omega
  · intro hnot
    rw [hneg, BitVec.lt_def, h4]
    by_cases h0 : 0 ≤ z
    · have hge4 : 4 ≤ z := by
        rw [BitVec.lt_def, h4, hnonneg z h0 (by omega)] at hnot; omega
      rw [hneg_toNat (-z) (by omega) (by simpa using hz), Int.natAbs_neg]; omega
    · rw [hnonneg (-z) (by omega) (by omega)]; omega
  · intro h; exact hnonneg z h.1 (by omega)
  · intro h; rw [hneg, hnonneg (-z) (by omega) (by omega), Int.natAbs_neg]

private lemma center3329_small_cases (z : ZMod 3329) :
    (z.val < 4 → (center3329 z).natAbs = z.val ∧ (center3329 z).natAbs ≤ 3) ∧
    (3325 < z.val → (center3329 z).natAbs = 3329 - z.val ∧ (center3329 z).natAbs ≤ 3) ∧
    (¬(z.val < 4) → ¬(3325 < z.val) → ¬((center3329 z).natAbs ≤ 3)) := by
  have hz := ZMod.val_lt z
  unfold center3329
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · simp only [show z.val ≤ 1664 by omega, ↓reduceIte]; omega
  · simp only [show ¬(z.val ≤ 1664) by omega, ↓reduceIte]; omega
  · split_ifs <;> omega

/-- Exact denotational theorem for `checkCandSProc`. -/
theorem den_checkCandSProc
    (eL eR : MitMEntry)
    (hsmall : ∀ i j, ((eL.1 i).coefficients j + (eR.1 i).coefficients j).natAbs < 2 ^ 62)
    (allOk0 : Fin 1 → Crypto.Word) (hok0 : allOk0 0 = 1#64)
    (normSq0 : Fin 1 → Crypto.Word) (hn0 : normSq0 0 = 0#64) :
    ∃ (okF nF : Fin 1 → Crypto.Word),
      ⟦checkCandSProc⟧ (wordsOfEntry eL, wordsOfEntry eR, ()) (allOk0, normSq0, ()) =
        .done (okF, nF, ()) ∧
      (okF 0 = 1#64 ↔ ∀ i j, ((eL.1 i).coefficients j + (eR.1 i).coefficients j).natAbs ≤ 3) ∧
      ((∀ i j, ((eL.1 i).coefficients j + (eR.1 i).coefficients j).natAbs ≤ 3) →
        (nF 0).toNat = ∑ i : Fin 2, ∑ j : Fin (2 ^ 8),
          ((eL.1 i).coefficients j + (eR.1 i).coefficients j).natAbs ^ 2) := by
  let sval (k : ℕ) (hk : k < 512) : ℤ :=
    (eL.1 ⟨k / 256, by omega⟩).coefficients ⟨k % 256, Nat.mod_lt _ (by omega)⟩ +
    (eR.1 ⟨k / 256, by omega⟩).coefficients ⟨k % 256, Nat.mod_lt _ (by omega)⟩
  have hword_sum : ∀ (k : Fin 512),
      wordsOfEntry eL ⟨k.1, by omega⟩ + wordsOfEntry eR ⟨k.1, by omega⟩ = wordOfInt (sval k.1 k.2) := by
    intro k
    unfold wordsOfEntry sval
    simp only [k.2, ↓reduceDIte, wordOfInt_add]
  have hloop : ∀ (t : ℕ) (ht : t ≤ 512),
      let res := Fin.foldl t (fun (st : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit) (k : Fin t) =>
        let sv := wordOfInt (sval k.1 (Nat.lt_of_lt_of_le k.2 ht))
        if sv < 4#64 then (st.1, Function.update st.2.1 0 (st.2.1 0 + sv * sv), ())
        else if 0#64 - sv < 4#64 then (st.1, Function.update st.2.1 0 (st.2.1 0 + (0#64 - sv) * (0#64 - sv)), ())
        else (Function.update st.1 0 0#64, st.2.1, ())) (allOk0, normSq0, ())
      (res.1 0 = 1#64 ↔ ∀ k : Fin t, (sval k.1 (Nat.lt_of_lt_of_le k.2 ht)).natAbs ≤ 3) ∧
      ((∀ k : Fin t, (sval k.1 (Nat.lt_of_lt_of_le k.2 ht)).natAbs ≤ 3) →
        (res.2.1 0).toNat = ∑ k : Fin t, (sval k.1 (Nat.lt_of_lt_of_le k.2 ht)).natAbs ^ 2) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨by simp [hok0], fun _ => by simp [hn0]⟩
    | succ t ih =>
      dsimp only
      rw [Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      obtain ⟨ihOk, ihNorm⟩ := ih (by omega)
      set prev := Fin.foldl t (fun (st : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit) (k : Fin t) =>
        let sv := wordOfInt (sval k.1 (Nat.lt_of_lt_of_le k.2 (by omega)))
        if sv < 4#64 then (st.1, Function.update st.2.1 0 (st.2.1 0 + sv * sv), ())
        else if 0#64 - sv < 4#64 then (st.1, Function.update st.2.1 0 (st.2.1 0 + (0#64 - sv) * (0#64 - sv)), ())
        else (Function.update st.1 0 0#64, st.2.1, ())) (allOk0, normSq0, ())
      have hsm := hsmall ⟨t / 256, by omega⟩ ⟨t % 256, Nat.mod_lt _ (by omega)⟩
      obtain ⟨h1, h2, h3, h4⟩ := wordOfInt_small_abs (sval t (by omega)) hsm
      by_cases hlt4 : wordOfInt (sval t (by omega)) < 4#64
      · have hrange : 0 ≤ sval t (by omega) ∧ sval t (by omega) ≤ 3 := h1.mp hlt4
        have habs_le : (sval t (by omega)).natAbs ≤ 3 := by omega
        have htoNat : (wordOfInt (sval t (by omega))).toNat = (sval t (by omega)).natAbs := h3 hrange
        simp only [hlt4, ↓reduceIte, Function.update_self]
        refine ⟨?_, fun hall => ?_⟩
        · rw [ihOk]
          constructor
          · intro hp k
            by_cases hk : k.1 < t
            · exact hp ⟨k.1, hk⟩
            · have : k.1 = t := by omega
              simp only [this]; exact habs_le
          · intro hall k; exact hall ⟨k.1, by omega⟩
        · have hprev_all : ∀ k : Fin t, (sval k.1 (by omega)).natAbs ≤ 3 := fun k => hall ⟨k.1, by omega⟩
          have hprev_sum := ihNorm hprev_all
          have hprev_le : (prev.2.1 0).toNat ≤ 9 * t := by
            rw [hprev_sum]
            calc ∑ k : Fin t, (sval k.1 (by omega)).natAbs ^ 2
                ≤ ∑ _k : Fin t, 9 := Finset.sum_le_sum fun k _ => by
                  have hk := hprev_all k; exact (Nat.pow_le_pow_left hk 2).trans (by decide)
              _ = 9 * t := by simp [mul_comm]
          have habs_sq : (sval t (by omega)).natAbs ^ 2 ≤ 9 := (Nat.pow_le_pow_left habs_le 2).trans (by decide)
          have hsq : (wordOfInt (sval t (by omega)) * wordOfInt (sval t (by omega))).toNat =
              (sval t (by omega)).natAbs ^ 2 := by
            rw [BitVec.toNat_mul, htoNat, show 2 ^ wordBits = 2 ^ 64 from rfl, ← sq,
              Nat.mod_eq_of_lt (by omega)]
          rw [BitVec.toNat_add, hsq, show 2 ^ wordBits = 2 ^ 64 from rfl,
            Nat.mod_eq_of_lt (by omega), hprev_sum, Fin.sum_univ_castSucc]
          rfl
      · simp only [hlt4, ↓reduceIte]
        by_cases hneg4 : 0#64 - wordOfInt (sval t (by omega)) < 4#64
        · have hrange : -3 ≤ sval t (by omega) ∧ sval t (by omega) ≤ -1 := (h2 hlt4).mp hneg4
          have habs_le : (sval t (by omega)).natAbs ≤ 3 := by omega
          have htoNat : (0#64 - wordOfInt (sval t (by omega))).toNat = (sval t (by omega)).natAbs := h4 hrange
          simp only [hneg4, ↓reduceIte, Function.update_self]
          refine ⟨?_, fun hall => ?_⟩
          · rw [ihOk]
            constructor
            · intro hp k
              by_cases hk : k.1 < t
              · exact hp ⟨k.1, hk⟩
              · have : k.1 = t := by omega
                simp only [this]; exact habs_le
            · intro hall k; exact hall ⟨k.1, by omega⟩
          · have hprev_all : ∀ k : Fin t, (sval k.1 (by omega)).natAbs ≤ 3 := fun k => hall ⟨k.1, by omega⟩
            have hprev_sum := ihNorm hprev_all
            have hprev_le : (prev.2.1 0).toNat ≤ 9 * t := by
              rw [hprev_sum]
              calc ∑ k : Fin t, (sval k.1 (by omega)).natAbs ^ 2
                  ≤ ∑ _k : Fin t, 9 := Finset.sum_le_sum fun k _ => by
                    have hk := hprev_all k; exact (Nat.pow_le_pow_left hk 2).trans (by decide)
                _ = 9 * t := by simp [mul_comm]
            have habs_sq : (sval t (by omega)).natAbs ^ 2 ≤ 9 := (Nat.pow_le_pow_left habs_le 2).trans (by decide)
            have hsq : ((0#64 - wordOfInt (sval t (by omega))) * (0#64 - wordOfInt (sval t (by omega)))).toNat =
                (sval t (by omega)).natAbs ^ 2 := by
              rw [BitVec.toNat_mul, htoNat, show 2 ^ wordBits = 2 ^ 64 from rfl, ← sq,
                Nat.mod_eq_of_lt (by omega)]
            rw [BitVec.toNat_add, hsq, show 2 ^ wordBits = 2 ^ 64 from rfl,
              Nat.mod_eq_of_lt (by omega), hprev_sum, Fin.sum_univ_castSucc]
            rfl
        · have hgt3 : ¬((sval t (by omega)).natAbs ≤ 3) := by
            intro hle
            by_cases h0 : 0 ≤ sval t (by omega)
            · exact hlt4 (h1.mpr ⟨h0, by omega⟩)
            · exact hneg4 ((h2 hlt4).mpr ⟨by omega, by omega⟩)
          simp only [hneg4, ↓reduceIte, Function.update_self]
          refine ⟨?_, fun hall => absurd (hall ⟨t, by omega⟩) hgt3⟩
          constructor
          · intro h01; exact absurd h01 (by decide)
          · intro hall; exact absurd (hall ⟨t, by omega⟩) hgt3
  run_proc [checkCandSProc]
  dsimp only [Ctx.Val, Kind.Val, Kind.ValOf, Shape.Val]
  have hfold_eq : ∀ f,
      (∀ st (k : Fin 512), f st k =
        let sv := wordOfInt (sval k.1 (Nat.lt_of_lt_of_le k.2 le_rfl))
        if sv < 4#64 then (st.1, Function.update st.2.1 0 (st.2.1 0 + sv * sv), ())
        else if 0#64 - sv < 4#64 then (st.1, Function.update st.2.1 0 (st.2.1 0 + (0#64 - sv) * (0#64 - sv)), ())
        else (Function.update st.1 0 0#64, st.2.1, ())) →
      Fin.foldl 512 f (allOk0, normSq0, ()) =
        Fin.foldl 512 (fun (st : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit) (k : Fin 512) =>
          let sv := wordOfInt (sval k.1 (Nat.lt_of_lt_of_le k.2 le_rfl))
          if sv < 4#64 then (st.1, Function.update st.2.1 0 (st.2.1 0 + sv * sv), ())
          else if 0#64 - sv < 4#64 then (st.1, Function.update st.2.1 0 (st.2.1 0 + (0#64 - sv) * (0#64 - sv)), ())
          else (Function.update st.1 0 0#64, st.2.1, ())) (allOk0, normSq0, ()) := by
    intro f hf; exact congrFun (congrArg (Fin.foldl 512) (funext fun st => funext fun k => hf st k)) _
  obtain ⟨hOk, hNorm⟩ := hloop 512 le_rfl
  dsimp only at hOk hNorm
  rw [hfold_eq]
  · generalize hres : Fin.foldl 512 (fun (st : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit) (k : Fin 512) =>
      let sv := wordOfInt (sval k.1 (Nat.lt_of_lt_of_le k.2 le_rfl))
      if sv < 4#64 then (st.1, Function.update st.2.1 0 (st.2.1 0 + sv * sv), ())
      else if 0#64 - sv < 4#64 then (st.1, Function.update st.2.1 0 (st.2.1 0 + (0#64 - sv) * (0#64 - sv)), ())
      else (Function.update st.1 0 0#64, st.2.1, ())) (allOk0, normSq0, ()) = res at hOk hNorm ⊢
    rcases res with ⟨r1, r2, ⟨⟩⟩
    refine ⟨r1, r2, rfl, ?_, ?_⟩
    · rw [hOk]
      constructor
      · intro h i j
        have hk := h ⟨i.1 * 256 + j.1, by omega⟩
        have hi : (⟨(i.1 * 256 + j.1) / 256, by omega⟩ : Fin 2) = i := Fin.ext (by dsimp; omega)
        have hj : (⟨(i.1 * 256 + j.1) % 256, Nat.mod_lt _ (by omega)⟩ : Fin (2 ^ 8)) = j := Fin.ext (by dsimp; omega)
        simpa only [sval, hi, hj] using hk
      · intro h k; exact h _ _
    · intro hall
      have hall' : ∀ k : Fin 512, (sval k.1 k.2).natAbs ≤ 3 := fun k => hall _ _
      rw [hNorm hall']
      have hsum_eq : (∑ k : Fin 512, (sval k.1 k.2).natAbs ^ 2) =
          ∑ i : Fin 2, ∑ j : Fin (2 ^ 8), ((eL.1 i).coefficients j + (eR.1 i).coefficients j).natAbs ^ 2 :=
        sum_fin512_eq (fun i j => ((eL.1 i).coefficients j + (eR.1 i).coefficients j).natAbs ^ 2)
      exact hsum_eq
  · intro st k
    rcases st with ⟨s1, s2, ⟨⟩⟩
    simp only [Crypto.Lang.slice, Nat.zero_add]
    rw [hword_sum k]
    simp only [Fin.mk_zero, show (0 : Crypto.Word) = 0#64 from rfl,
      show (4 : Crypto.Word) = 4#64 from rfl]
    by_cases hc1 : wordOfInt (sval k.1 k.2) < 4#64
    · simp only [hc1, ↓reduceIte]
    · by_cases hc2 : 0#64 - wordOfInt (sval k.1 k.2) < 4#64 <;> simp only [hc1, hc2, ↓reduceIte]

/-- Exact denotational theorem for `checkCandEProc`. -/
theorem den_checkCandEProc
    (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329) (eL eR : MitMEntry)
    (allOk0 : Fin 1 → Crypto.Word)
    (normSq0 : Fin 1 → Crypto.Word) (hn0_le : allOk0 0 = 1#64 → (normSq0 0).toNat ≤ 512 * 9) :
    ∃ (okF nF : Fin 1 → Crypto.Word),
      ⟦checkCandEProc⟧ (wordsOfVecT t, wordsOfEntry eL, wordsOfEntry eR, ()) (allOk0, normSq0, ()) =
        .done (okF, nF, ()) ∧
      (okF 0 = 1#64 ↔
        allOk0 0 = 1#64 ∧
        ∀ i j, (center3329 ((t i).coefficients j - ((eL.2 i).coefficients j + (eR.2 i).coefficients j))).natAbs ≤ 3) ∧
      ((allOk0 0 = 1#64 ∧
        ∀ i j, (center3329 ((t i).coefficients j - ((eL.2 i).coefficients j + (eR.2 i).coefficients j))).natAbs ≤ 3) →
        (nF 0).toNat = (normSq0 0).toNat + ∑ i : Fin 2, ∑ j : Fin (2 ^ 8),
          (center3329 ((t i).coefficients j - ((eL.2 i).coefficients j + (eR.2 i).coefficients j))).natAbs ^ 2) := by
  let evalZ (k : ℕ) (hk : k < 512) : ZMod 3329 :=
    (t ⟨k / 256, by omega⟩).coefficients ⟨k % 256, Nat.mod_lt _ (by omega)⟩ -
    ((eL.2 ⟨k / 256, by omega⟩).coefficients ⟨k % 256, Nat.mod_lt _ (by omega)⟩ +
     (eR.2 ⟨k / 256, by omega⟩).coefficients ⟨k % 256, Nat.mod_lt _ (by omega)⟩)
  have hdiff_eq : ∀ (k : Fin 512),
      (wordsOfVecT t k + 3329#64 - (wordsOfEntry eL ⟨512 + k.1, by omega⟩ + wordsOfEntry eR ⟨512 + k.1, by omega⟩) % 3329#64) % 3329#64 =
        wordOfZMod (evalZ k.1 k.2) := by
    intro k
    have hdiv : (512 + k.1 - 512) / 256 = k.1 / 256 := by omega
    have hmod : (512 + k.1 - 512) % 256 = k.1 % 256 := by omega
    set tv : ZMod 3329 := (t ⟨k.1 / 256, by omega⟩).coefficients ⟨k.1 % 256, Nat.mod_lt _ (by omega)⟩
    set aL : ZMod 3329 := (eL.2 ⟨k.1 / 256, by omega⟩).coefficients ⟨k.1 % 256, Nat.mod_lt _ (by omega)⟩
    set aR : ZMod 3329 := (eR.2 ⟨k.1 / 256, by omega⟩).coefficients ⟨k.1 % 256, Nat.mod_lt _ (by omega)⟩
    have htW : wordsOfVecT t k = wordOfZMod tv := rfl
    have heL : wordsOfEntry eL ⟨512 + k.1, by omega⟩ = wordOfZMod aL := by
      unfold wordsOfEntry; simp only [show ¬(512 + k.1 < 512) by omega, ↓reduceDIte, hdiv, hmod]; rfl
    have heR : wordsOfEntry eR ⟨512 + k.1, by omega⟩ = wordOfZMod aR := by
      unfold wordsOfEntry; simp only [show ¬(512 + k.1 < 512) by omega, ↓reduceDIte, hdiv, hmod]; rfl
    rw [htW, heL, heR]
    have h3329 : (3329#64 : Crypto.Word).toNat = 3329 := by decide
    have hasMod : (wordOfZMod aL + wordOfZMod aR) % 3329#64 = wordOfZMod (aL + aR) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_umod, BitVec.toNat_add, wordOfZMod_toNat, wordOfZMod_toNat, wordOfZMod_toNat,
        h3329, show 2 ^ wordBits = 2 ^ 64 from rfl,
        show (aL.val + aR.val) % 2 ^ 64 = aL.val + aR.val from
          Nat.mod_eq_of_lt (by have := aL.val_lt; have := aR.val_lt; omega), ZMod.val_add]
    rw [hasMod]
    apply BitVec.eq_of_toNat_eq
    have htv_lt := tv.val_lt
    have has_lt := (aL + aR).val_lt
    rw [BitVec.toNat_umod, BitVec.toNat_sub, BitVec.toNat_add, wordOfZMod_toNat, wordOfZMod_toNat,
      wordOfZMod_toNat, h3329, show 2 ^ wordBits = 2 ^ 64 from rfl,
      show (tv.val + 3329) % 2 ^ 64 = tv.val + 3329 from Nat.mod_eq_of_lt (by omega),
      show (2 ^ 64 - (aL + aR).val + (tv.val + 3329)) % 2 ^ 64 =
        tv.val + 3329 - (aL + aR).val by omega]
    have hz : ((tv.val + 3329 - (aL + aR).val : ℕ) : ZMod 3329) = tv - (aL + aR) := by
      have hge : (aL + aR).val ≤ tv.val + 3329 := by omega
      rw [Nat.cast_sub hge, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        show ((3329 : ℕ) : ZMod 3329) = 0 from ZMod.natCast_self 3329, add_zero]
    rw [← ZMod.val_natCast (n := 3329), hz]
  have hloop : ∀ (tStep : ℕ) (ht : tStep ≤ 512),
      let res := Fin.foldl tStep (fun (st : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit) (k : Fin tStep) =>
        let diff := wordOfZMod (evalZ k.1 (Nat.lt_of_lt_of_le k.2 ht))
        if diff < 4#64 then (st.1, Function.update st.2.1 0 (st.2.1 0 + diff * diff), ())
        else if 3325#64 < diff then (st.1, Function.update st.2.1 0 (st.2.1 0 + (3329#64 - diff) * (3329#64 - diff)), ())
        else (Function.update st.1 0 0#64, st.2.1, ())) (allOk0, normSq0, ())
      (res.1 0 = 1#64 ↔ allOk0 0 = 1#64 ∧ ∀ k : Fin tStep, (center3329 (evalZ k.1 (Nat.lt_of_lt_of_le k.2 ht))).natAbs ≤ 3) ∧
      ((allOk0 0 = 1#64 ∧ ∀ k : Fin tStep, (center3329 (evalZ k.1 (Nat.lt_of_lt_of_le k.2 ht))).natAbs ≤ 3) →
        (res.2.1 0).toNat = (normSq0 0).toNat + ∑ k : Fin tStep, (center3329 (evalZ k.1 (Nat.lt_of_lt_of_le k.2 ht))).natAbs ^ 2) := by
    intro tStep ht
    induction tStep with
    | zero =>
      refine ⟨by simp, fun _ => by simp⟩
    | succ tStep ih =>
      dsimp only
      rw [Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      obtain ⟨ihOk, ihNorm⟩ := ih (by omega)
      set prev := Fin.foldl tStep (fun (st : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit) (k : Fin tStep) =>
        let diff := wordOfZMod (evalZ k.1 (Nat.lt_of_lt_of_le k.2 (by omega)))
        if diff < 4#64 then (st.1, Function.update st.2.1 0 (st.2.1 0 + diff * diff), ())
        else if 3325#64 < diff then (st.1, Function.update st.2.1 0 (st.2.1 0 + (3329#64 - diff) * (3329#64 - diff)), ())
        else (Function.update st.1 0 0#64, st.2.1, ())) (allOk0, normSq0, ())
      obtain ⟨hc1, hc2, hc3⟩ := center3329_small_cases (evalZ tStep (by omega))
      have hdiff_toNat : (wordOfZMod (evalZ tStep (by omega))).toNat = (evalZ tStep (by omega)).val := wordOfZMod_toNat _
      have h4 : (4#64 : Crypto.Word).toNat = 4 := by decide
      have h3325 : (3325#64 : Crypto.Word).toNat = 3325 := by decide
      have h3329 : (3329#64 : Crypto.Word).toNat = 3329 := by decide
      by_cases hlt4 : wordOfZMod (evalZ tStep (by omega)) < 4#64
      · have hval4 : (evalZ tStep (by omega)).val < 4 := by rw [BitVec.lt_def, hdiff_toNat, h4] at hlt4; exact hlt4
        obtain ⟨habs_eq, habs_le⟩ := hc1 hval4
        simp only [hlt4, ↓reduceIte, Function.update_self]
        refine ⟨?_, fun ⟨ha0, hall⟩ => ?_⟩
        · rw [ihOk]
          constructor
          · rintro ⟨ha0, hp⟩; refine ⟨ha0, fun k => ?_⟩
            by_cases hk : k.1 < tStep
            · exact hp ⟨k.1, hk⟩
            · have hk' : k = ⟨tStep, by omega⟩ := Fin.ext (by dsimp; have := k.2; omega)
              rw [hk']; exact habs_le
          · rintro ⟨ha0, hall⟩; exact ⟨ha0, fun k => hall ⟨k.1, by omega⟩⟩
        · have hprev_all : ∀ k : Fin tStep, (center3329 (evalZ k.1 (by omega))).natAbs ≤ 3 := fun k => hall ⟨k.1, by omega⟩
          have hprev_sum := ihNorm ⟨ha0, hprev_all⟩
          have hnorm0_le := hn0_le ha0
          have hprev_le : (prev.2.1 0).toNat ≤ 512 * 9 + 9 * tStep := by
            rw [hprev_sum]
            have : ∑ k : Fin tStep, (center3329 (evalZ k.1 (by omega))).natAbs ^ 2 ≤ 9 * tStep := by
              calc ∑ k : Fin tStep, (center3329 (evalZ k.1 (by omega))).natAbs ^ 2
                  ≤ ∑ _k : Fin tStep, 9 := Finset.sum_le_sum fun k _ => by
                    have hk := hprev_all k; exact (Nat.pow_le_pow_left hk 2).trans (by decide)
                _ = 9 * tStep := by simp [mul_comm]
            omega
          have habs_sq : (center3329 (evalZ tStep (by omega))).natAbs ^ 2 ≤ 9 := (Nat.pow_le_pow_left habs_le 2).trans (by decide)
          have hsq : (wordOfZMod (evalZ tStep (by omega)) * wordOfZMod (evalZ tStep (by omega))).toNat =
              (center3329 (evalZ tStep (by omega))).natAbs ^ 2 := by
            rw [BitVec.toNat_mul, hdiff_toNat, ← habs_eq, show 2 ^ wordBits = 2 ^ 64 from rfl, ← sq,
              Nat.mod_eq_of_lt (by omega)]
          rw [BitVec.toNat_add, hsq, show 2 ^ wordBits = 2 ^ 64 from rfl,
            Nat.mod_eq_of_lt (by omega), hprev_sum, Fin.sum_univ_castSucc, add_assoc]
          rfl
      · simp only [hlt4, ↓reduceIte]
        have hnot4 : ¬((evalZ tStep (by omega)).val < 4) := by rw [BitVec.lt_def, hdiff_toNat, h4] at hlt4; exact hlt4
        by_cases hgt3325 : 3325#64 < wordOfZMod (evalZ tStep (by omega))
        · have hval3325 : 3325 < (evalZ tStep (by omega)).val := by rw [BitVec.lt_def, hdiff_toNat, h3325] at hgt3325; exact hgt3325
          obtain ⟨habs_eq, habs_le⟩ := hc2 hval3325
          simp only [hgt3325, ↓reduceIte, Function.update_self]
          refine ⟨?_, fun ⟨ha0, hall⟩ => ?_⟩
          · rw [ihOk]
            constructor
            · rintro ⟨ha0, hp⟩; refine ⟨ha0, fun k => ?_⟩
              by_cases hk : k.1 < tStep
              · exact hp ⟨k.1, hk⟩
              · have hk' : k = ⟨tStep, by omega⟩ := Fin.ext (by dsimp; have := k.2; omega)
                rw [hk']; exact habs_le
            · rintro ⟨ha0, hall⟩; exact ⟨ha0, fun k => hall ⟨k.1, by omega⟩⟩
          · have hprev_all : ∀ k : Fin tStep, (center3329 (evalZ k.1 (by omega))).natAbs ≤ 3 := fun k => hall ⟨k.1, by omega⟩
            have hprev_sum := ihNorm ⟨ha0, hprev_all⟩
            have hnorm0_le := hn0_le ha0
            have hprev_le : (prev.2.1 0).toNat ≤ 512 * 9 + 9 * tStep := by
              rw [hprev_sum]
              have : ∑ k : Fin tStep, (center3329 (evalZ k.1 (by omega))).natAbs ^ 2 ≤ 9 * tStep := by
                calc ∑ k : Fin tStep, (center3329 (evalZ k.1 (by omega))).natAbs ^ 2
                    ≤ ∑ _k : Fin tStep, 9 := Finset.sum_le_sum fun k _ => by
                      have hk := hprev_all k; exact (Nat.pow_le_pow_left hk 2).trans (by decide)
                  _ = 9 * tStep := by simp [mul_comm]
              omega
            have habs_sq : (center3329 (evalZ tStep (by omega))).natAbs ^ 2 ≤ 9 := (Nat.pow_le_pow_left habs_le 2).trans (by decide)
            have hsub_toNat : (3329#64 - wordOfZMod (evalZ tStep (by omega))).toNat = 3329 - (evalZ tStep (by omega)).val := by
              rw [BitVec.toNat_sub, hdiff_toNat, h3329, show 2 ^ wordBits = 2 ^ 64 from rfl]
              have := (evalZ tStep (by omega)).val_lt; omega
            have hsq : ((3329#64 - wordOfZMod (evalZ tStep (by omega))) * (3329#64 - wordOfZMod (evalZ tStep (by omega)))).toNat =
                (center3329 (evalZ tStep (by omega))).natAbs ^ 2 := by
              rw [BitVec.toNat_mul, hsub_toNat, ← habs_eq, show 2 ^ wordBits = 2 ^ 64 from rfl, ← sq,
                Nat.mod_eq_of_lt (by omega)]
            rw [BitVec.toNat_add, hsq, show 2 ^ wordBits = 2 ^ 64 from rfl,
              Nat.mod_eq_of_lt (by omega), hprev_sum, Fin.sum_univ_castSucc, add_assoc]
            rfl
        · have hnot3325 : ¬(3325 < (evalZ tStep (by omega)).val) := by rw [BitVec.lt_def, hdiff_toNat, h3325] at hgt3325; exact hgt3325
          have hbad := hc3 hnot4 hnot3325
          simp only [hgt3325, ↓reduceIte, Function.update_self]
          refine ⟨?_, fun ⟨_, hall⟩ => absurd (hall ⟨tStep, by omega⟩) hbad⟩
          constructor
          · intro h01; exact absurd h01 (by decide)
          · rintro ⟨_, hall⟩; exact absurd (hall ⟨tStep, by omega⟩) hbad
  run_proc [checkCandEProc]
  dsimp only [Ctx.Val, Kind.Val, Kind.ValOf, Shape.Val]
  have hfold_eq : ∀ f,
      (∀ st (k : Fin 512), f st k =
        let diff := wordOfZMod (evalZ k.1 (Nat.lt_of_lt_of_le k.2 le_rfl))
        if diff < 4#64 then (st.1, Function.update st.2.1 0 (st.2.1 0 + diff * diff), ())
        else if 3325#64 < diff then (st.1, Function.update st.2.1 0 (st.2.1 0 + (3329#64 - diff) * (3329#64 - diff)), ())
        else (Function.update st.1 0 0#64, st.2.1, ())) →
      Fin.foldl 512 f (allOk0, normSq0, ()) =
        Fin.foldl 512 (fun (st : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit) (k : Fin 512) =>
          let diff := wordOfZMod (evalZ k.1 (Nat.lt_of_lt_of_le k.2 le_rfl))
          if diff < 4#64 then (st.1, Function.update st.2.1 0 (st.2.1 0 + diff * diff), ())
          else if 3325#64 < diff then (st.1, Function.update st.2.1 0 (st.2.1 0 + (3329#64 - diff) * (3329#64 - diff)), ())
          else (Function.update st.1 0 0#64, st.2.1, ())) (allOk0, normSq0, ()) := by
    intro f hf; exact congrFun (congrArg (Fin.foldl 512) (funext fun st => funext fun k => hf st k)) _
  obtain ⟨hOk, hNorm⟩ := hloop 512 le_rfl
  dsimp only at hOk hNorm
  rw [hfold_eq]
  · generalize hres : Fin.foldl 512 (fun (st : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit) (k : Fin 512) =>
      let diff := wordOfZMod (evalZ k.1 (Nat.lt_of_lt_of_le k.2 le_rfl))
      if diff < 4#64 then (st.1, Function.update st.2.1 0 (st.2.1 0 + diff * diff), ())
      else if 3325#64 < diff then (st.1, Function.update st.2.1 0 (st.2.1 0 + (3329#64 - diff) * (3329#64 - diff)), ())
      else (Function.update st.1 0 0#64, st.2.1, ())) (allOk0, normSq0, ()) = res at hOk hNorm ⊢
    rcases res with ⟨r1, r2, ⟨⟩⟩
    refine ⟨r1, r2, rfl, ?_, ?_⟩
    · rw [hOk]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h i j
        have hk := h ⟨i.1 * 256 + j.1, by omega⟩
        have hi : (⟨(i.1 * 256 + j.1) / 256, by omega⟩ : Fin 2) = i := Fin.ext (by dsimp; omega)
        have hj : (⟨(i.1 * 256 + j.1) % 256, Nat.mod_lt _ (by omega)⟩ : Fin (2 ^ 8)) = j := Fin.ext (by dsimp; omega)
        simpa only [evalZ, hi, hj] using hk
      · intro h k; exact h _ _
    · rintro ⟨ha0, hall⟩
      have hall' : ∀ k : Fin 512, (center3329 (evalZ k.1 k.2)).natAbs ≤ 3 := fun k => hall _ _
      rw [hNorm ⟨ha0, hall'⟩]
      exact congrArg ((normSq0 0).toNat + ·) (sum_fin512_eq (fun i j =>
        (center3329 ((t i).coefficients j - ((eL.2 i).coefficients j + (eR.2 i).coefficients j))).natAbs ^ 2))
  · intro st k
    rcases st with ⟨s1, s2, ⟨⟩⟩
    simp only [Crypto.Lang.slice, Fin.mk_zero, show (0 : Crypto.Word) = 0#64 from rfl,
      show (4 : Crypto.Word) = 4#64 from rfl, show (3325 : Crypto.Word) = 3325#64 from rfl,
      show (3329 : Crypto.Word) = 3329#64 from rfl, hdiff_eq k]
    by_cases hc1 : wordOfZMod (evalZ k.1 k.2) < 4#64
    · simp only [hc1, ↓reduceIte]
    · by_cases hc2 : 3325#64 < wordOfZMod (evalZ k.1 k.2) <;> simp only [hc1, hc2, ↓reduceIte]

/-- Exact denotational theorem for `checkCandCopyProc`. -/
theorem den_checkCandCopyProc (eL eR : MitMEntry) (sec0 : Fin 512 → Crypto.Word) :
    ⟦checkCandCopyProc⟧ (wordsOfEntry eL, wordsOfEntry eR, ()) (sec0, ()) =
      .done (fun k : Fin 512 =>
        wordOfInt ((eL.1 ⟨k.1 / 256, by omega⟩).coefficients ⟨k.1 % 256, Nat.mod_lt _ (by omega)⟩ +
                   (eR.1 ⟨k.1 / 256, by omega⟩).coefficients ⟨k.1 % 256, Nat.mod_lt _ (by omega)⟩), ()) := by
  run_proc [checkCandCopyProc]
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  funext k
  simp only [Crypto.Lang.slice, Nat.zero_add, wordsOfEntry, k.2, ↓reduceDIte, wordOfInt_add]

/-- Exact denotational theorem for `checkCandPrecompProc`: matches `checkCandPrecomp` bit-for-bit! -/
theorem den_checkCandPrecompProc
    (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329) (eL eR : MitMEntry)
    (hsmall : ∀ i j, ((eL.1 i).coefficients j + (eR.1 i).coefficients j).natAbs < 2 ^ 62)
    (ok0 : Fin 1 → Crypto.Word) (sec0 : Fin 512 → Crypto.Word) :
    ⟦checkCandPrecompProc⟧ (wordsOfVecT t, wordsOfEntry eL, wordsOfEntry eR, ()) (ok0, sec0, ()) =
      if checkCandPrecomp t eL.1 eR.1 eL.2 eR.2 then
        .done (Function.update ok0 0 1#64,
          fun k : Fin 512 =>
            wordOfInt ((eL.1 ⟨k.1 / 256, by omega⟩).coefficients ⟨k.1 % 256, Nat.mod_lt _ (by omega)⟩ +
                       (eR.1 ⟨k.1 / 256, by omega⟩).coefficients ⟨k.1 % 256, Nat.mod_lt _ (by omega)⟩), ())
      else
        .done (Function.update ok0 0 0#64, sec0, ()) := by
  run_proc [checkCandPrecompProc]
  dsimp only [Ctx.Val, Kind.Val, Kind.ValOf, Shape.Val]
  have hok_init : Function.update (fun _ : Fin 1 => (0#64 : Crypto.Word)) 0 1#64 0 = 1#64 := Function.update_self _ _ _
  have hn_init : (fun _ : Fin 1 => (0#64 : Crypto.Word)) 0 = 0#64 := rfl
  obtain ⟨ok1, n1, hS_den, hS_ok, hS_norm⟩ :=
    den_checkCandSProc eL eR hsmall (Function.update (fun _ => 0#64) 0 1#64) hok_init
      (fun _ => 0#64) hn_init
  simp only [Fin.mk_zero, show (0 : Crypto.Word) = 0#64 from rfl, show (1 : Crypto.Word) = 1#64 from rfl]
  rw [hS_den]; dsimp only [ITree.bind]
  have hn1_le : ok1 0 = 1#64 → (n1 0).toNat ≤ 512 * 9 := by
    intro h1
    have hs := hS_ok.mp h1
    rw [hS_norm hs]
    calc ∑ i : Fin 2, ∑ j : Fin (2 ^ 8), ((eL.1 i).coefficients j + (eR.1 i).coefficients j).natAbs ^ 2
        ≤ ∑ _i : Fin 2, ∑ _j : Fin (2 ^ 8), 9 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            (Nat.pow_le_pow_left (hs i j) 2).trans (by decide)
      _ = 512 * 9 := by simp
  obtain ⟨ok2, n2, hE_den, hE_ok, hE_norm⟩ := den_checkCandEProc t eL eR ok1 n1 hn1_le
  rw [hE_den]; dsimp only [ITree.bind]
  simp only [wordOfZMod_xor1_eq_zero]
  have h1786 : (1786#64 : Crypto.Word).toNat = 1786 := by decide
  unfold checkCandPrecomp
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases hok2 : ok2 0 = 1#64
  · have ⟨hok1, hallE⟩ := hE_ok.mp hok2
    have hallS := hS_ok.mp hok1
    have hn2_eq : (n2 0).toNat =
        (∑ i : Fin 2, ∑ j : Fin (2 ^ 8), ((eL.1 i).coefficients j + (eR.1 i).coefficients j).natAbs ^ 2) +
        (∑ i : Fin 2, ∑ j : Fin (2 ^ 8),
          (center3329 ((t i).coefficients j - ((eL.2 i).coefficients j + (eR.2 i).coefficients j))).natAbs ^ 2) := by
      rw [hE_norm ⟨hok1, hallE⟩, hS_norm hallS]
    simp only [hok2, ↓reduceIte]
    by_cases hlt : n2 0 < 1786#64
    · have hle : (∑ i : Fin 2, ∑ j : Fin (2 ^ 8), ((eL.1 i).coefficients j + (eR.1 i).coefficients j).natAbs ^ 2) +
          (∑ i : Fin 2, ∑ j : Fin (2 ^ 8),
            (center3329 ((t i).coefficients j - ((eL.2 i).coefficients j + (eR.2 i).coefficients j))).natAbs ^ 2) ≤ 1785 := by
        rw [BitVec.lt_def, h1786, hn2_eq] at hlt; omega
      simp only [show (n2 0 < 1786) ↔ n2 0 < 1786#64 from Iff.rfl, hlt, ↓reduceIte]
      rw [ite_eq_left ⟨⟨hallS, hallE⟩, hle⟩, itree_map_done_of_eq (den_checkCandCopyProc eL eR sec0)]
      rfl
    · have hgt : ¬((∑ i : Fin 2, ∑ j : Fin (2 ^ 8), ((eL.1 i).coefficients j + (eR.1 i).coefficients j).natAbs ^ 2) +
          (∑ i : Fin 2, ∑ j : Fin (2 ^ 8),
            (center3329 ((t i).coefficients j - ((eL.2 i).coefficients j + (eR.2 i).coefficients j))).natAbs ^ 2) ≤ 1785) := by
        rw [BitVec.lt_def, h1786, hn2_eq] at hlt; omega
      simp only [show (n2 0 < 1786) ↔ n2 0 < 1786#64 from Iff.rfl, hlt, ↓reduceIte]
      rw [ite_eq_right (by intro h; exact hgt h.2)]
      rfl
  · have hnot : ¬((∀ i j, ((eL.1 i).coefficients j + (eR.1 i).coefficients j).natAbs ≤ 3) ∧
        (∀ i j, (center3329 ((t i).coefficients j - ((eL.2 i).coefficients j + (eR.2 i).coefficients j))).natAbs ≤ 3)) := by
      rintro ⟨hS, hE⟩
      exact hok2 (hE_ok.mpr ⟨hS_ok.mpr hS, hE⟩)
    simp only [hok2, ↓reduceIte]
    rw [ite_eq_right (by intro h; exact hnot h.1)]
    rfl

/-! ### Part 5: Static Resource Bounds (`ops`, `copies`, `peak`, `stack`, `ancillas`, `calls`) for All Sub-Procs -/

/-- Bundled static bounds on a classical (`Q = []`) `Crypto.Lang.Stmt` yielding an instant
`Stmt.cost` upper bound at any address ceiling `T` via `Stmt.cost_le_of_copies_le`. -/
structure ProcStatic {R W : Crypto.Lang.Ctx} (S : Stmt Arity.empty.withCoin.qsig R W [])
    (copiesB opsB peakB stackB callsB : ℕ) : Prop where
  copies : S.copies ≤ copiesB
  ops : S.ops ≤ opsB
  peak : S.peak ≤ peakB
  stack : S.stack ≤ stackB
  ancillas : S.ancillas = 0
  calls : S.calls Arity.empty.withCoin.prices ≤ callsB

theorem ProcStatic.cost_le {R W : Crypto.Lang.Ctx} {S : Stmt Arity.empty.withCoin.qsig R W []}
    {copiesB opsB peakB stackB callsB T : ℕ}
    (h : ProcStatic S copiesB opsB peakB stackB callsB)
    {E : Env} {A : Bounds} (hE : E.Q.length = 0)
    (hA : A.Within T stackB 0) (hT : peakB ≤ T) :
    S.cost Arity.empty.withCoin.prices E A ≤
      copiesB * Crypto.Asm.copyCost T + opsB * 30 + callsB := by
  have h1 := S.cost_le_of_copies_le (m := copiesB) (n := opsB) (p := Arity.empty.withCoin.prices)
    h.copies h.ops hE (hA.mono h.stack h.ancillas.le) (h.peak.trans hT)
  exact h1.trans (Nat.add_le_add_left h.calls _)

private lemma enat_nsmul_coe (n a : ℕ) : n • (a : ℕ∞) = ((n * a : ℕ) : ℕ∞) := by
  rw [nsmul_eq_mul, Nat.cast_mul]

private lemma enat_coe_max (a b : ℕ) : max (a : ℕ∞) (b : ℕ∞) = ((max a b : ℕ) : ℕ∞) := by
  rcases le_total a b with h | h
  · simp [max_eq_right h, max_eq_right (Nat.cast_le.mpr h)]
  · simp [max_eq_left h, max_eq_left (Nat.cast_le.mpr h)]

private lemma cond_same {α : Type} (b : Bool) (x : α) : cond b x x = x := by
  cases b <;> rfl

local macro "prove_proc_static" : tactic =>
  `(tactic| (
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [static, enat_nsmul_coe, enat_coe_max, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le,
        cond_same]
      try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
      try norm_cast
      try norm_num
      try omega
    · simp only [static, enat_nsmul_coe, enat_coe_max, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le,
        cond_same]
      try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
      try norm_cast
      try norm_num
      try omega
    · simp only [static]; try omega
    · simp only [static]; try omega
    · simp only [static]
    · simp only [static]; try omega))

theorem static_vec8SetConstProc (v : ℕ) :
    ProcStatic (vec8SetConstProc v) (2 ^ 10) (2 ^ 10) (2 ^ 10) 64 0 := by
  prove_proc_static

theorem static_vec8AddWordProc :
    ProcStatic vec8AddWordProc (2 ^ 11) (2 ^ 11) (2 ^ 10) 64 0 := by
  prove_proc_static

theorem static_vec8MulConstAddProc (c : ℕ) (hc : c < 2 ^ 32) :
    ProcStatic (vec8MulConstAddProc c hc) (2 ^ 12) (2 ^ 12) (2 ^ 34) 64 0 := by
  prove_proc_static

theorem static_vec8AddProc :
    ProcStatic vec8AddProc (2 ^ 13) (2 ^ 13) (2 ^ 10) 64 0 := by
  prove_proc_static

theorem static_vec8LtProc :
    ProcStatic vec8LtProc (2 ^ 13) (2 ^ 13) (2 ^ 10) 64 0 := by
  prove_proc_static

theorem static_drawCoinsProc (m : ℕ) (hm : m ≤ 2 ^ 16) :
    ProcStatic (drawCoinsProc m) (2 ^ 24) (2 ^ 24) (2 ^ 20) 64 (m * 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [static, enat_nsmul_coe, enat_coe_max, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le,
      cond_same]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · simp only [static, enat_nsmul_coe, enat_coe_max, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le,
      cond_same]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · simp only [static]; omega
  · simp only [static]; omega
  · simp only [static]
  · simp only [static, Arity.prices, Adjoin.coin, Sum.elim_inl]
    omega

theorem static_nextLeafProc (L k : ℕ) (hL : L ≤ 512) (hk : k ≤ 512) :
    ProcStatic (nextLeafProc L k) (2 ^ 18) (2 ^ 18) (2 ^ 16) 256 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [static, enat_nsmul_coe, enat_coe_max, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le,
      cond_same]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    norm_num
    exact_mod_cast (by omega : 29 + (93 + L * 208) ≤ 262144)
  · simp only [static, enat_nsmul_coe, enat_coe_max, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le,
      cond_same]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    norm_num
    exact_mod_cast (by omega : 29 + (93 + L * 310) ≤ 262144)
  · simp only [static]; omega
  · simp only [static]
  · simp only [static]
  · simp only [static]

theorem static_negacyclicDotTernaryProc (nOut : ℕ) (hn : nOut ≤ 256) :
    ProcStatic (negacyclicDotTernaryProc nOut hn) (2 ^ 25) (2 ^ 25) (2 ^ 16) 256 0 := by
  prove_proc_static

theorem static_evalH1LProc :
    ProcStatic evalH1LProc (2 ^ 24) (2 ^ 24) (2 ^ 16) 1024 0 := by
  prove_proc_static

theorem static_evalH1RProc :
    ProcStatic evalH1RProc (2 ^ 24) (2 ^ 24) (2 ^ 16) 1024 0 := by
  prove_proc_static

theorem static_precompAsProc :
    ProcStatic precompAsProc (2 ^ 28) (2 ^ 28) (2 ^ 16) 2048 0 := by
  prove_proc_static

theorem static_evalH2Proc :
    ProcStatic evalH2Proc 150000 1000000 (2 ^ 16) 1024 0 := by
  prove_proc_static

theorem static_addEntryProc :
    ProcStatic addEntryProc 25000 350000 (2 ^ 16) 256 0 := by
  prove_proc_static

theorem static_subMod3329Proc (m : ℕ) (hm : m ≤ 256) :
    ProcStatic (subMod3329Proc m) (2 ^ 16) (2 ^ 17) (2 ^ 16) 256 0 := by
  prove_proc_static

theorem static_horner8Proc (K base : ℕ) (hK : K ≤ 256) (hb : base < 2 ^ 32) :
    ProcStatic (horner8Proc K base hb) (2 ^ 20) (2 ^ 20) (2 ^ 34) 256 0 := by
  prove_proc_static

theorem static_addrTbl1Proc :
    ProcStatic addrTbl1Proc (2 ^ 18) (2 ^ 19) (2 ^ 34) 256 0 := by
  prove_proc_static

theorem static_addrL1aProc :
    ProcStatic addrL1aProc (2 ^ 14) (2 ^ 15) (2 ^ 34) 256 0 := by
  prove_proc_static

theorem static_addrL1bProc :
    ProcStatic addrL1bProc (2 ^ 14) (2 ^ 15) (2 ^ 34) 256 0 := by
  prove_proc_static

theorem static_addrTbl2Proc :
    ProcStatic addrTbl2Proc 80000 180000 (2 ^ 34) 256 0 := by
  prove_proc_static

theorem static_addrTbl3Proc :
    ProcStatic addrTbl3Proc 55000 120000 (2 ^ 34) 512 0 := by
  prove_proc_static

theorem static_checkCandPrecompProc :
    ProcStatic checkCandPrecompProc 70000 600000 (2 ^ 16) 512 0 := by
  prove_proc_static

theorem static_mlkemParsePubKeyQProc :
    ProcStatic (mlkemParsePubKeyQProc 2 (by omega)) (2 ^ 24) (2 ^ 24) (2 ^ 24) 256 0 := by
  prove_proc_static

theorem static_mlkemEncodeSecretQProc :
    ProcStatic (mlkemEncodeSecretQProc 2 (by omega)) (2 ^ 26) (2 ^ 26) (2 ^ 24) 256 0 := by
  prove_proc_static

end QL.MLKEMn256.QuantumBacktrack
