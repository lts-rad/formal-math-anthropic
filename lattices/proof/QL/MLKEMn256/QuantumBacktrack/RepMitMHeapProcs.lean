/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.QuantumBacktrack.RepMitMSubProcs

/-!
# Disjoint 5-Region Heap Invariants, Compositional Heap-Cost Engine, and Heap-Using Stage Procs

Implements and verifies all heap-using stages of the 3-level Representation-MitM solver over the
`HeapSize = 2 ^ 460`-word flat RAM heap:

1. **5-Region Heap Invariants** (`Tbl1Models`, `L1aModels`, `L1bModels`, `Tbl2Models`, `Tbl3Models`).
2. **Compositional Cost Engine** (`heapWork`, `LitHeapOk`, `Stmt.cost_le_of_litHeap`) at
   `memCeil = 2 ^ 462` (`awt ≤ 8`, `copyCost ≤ 240`, `opCost ≤ 270`, literal heap base `524544`).
3. **Executable Heap-Using Stage Procedures + Exact Denotations + Exact Cost Bounds**:
   - Pass 0: `buildTbl1StepProc` + `buildTbl1Proc`
   - Pass 1: `buildL1StepProc` + `buildL1Proc`
   - Pass 2a: `buildTbl2StepProc` + `buildTbl2Proc`
   - Pass 2b/2c: `flatCursorLeftStepProc` / `flatCursorLeftProc` &
     `flatCursorRightStepProc` / `flatCursorRightProc`
-/

public section

namespace QL.MLKEMn256.QuantumBacktrack

open scoped BigOperators
open Crypto Crypto.Lang Crypto.Asm Crypto.Comp Crypto.Quantum QL.Minimal QL.Minimal.MLKEMLike
  QL.P01 QL.MLWE QL.KEM Matrix

private lemma itree_bind_done_of_eq {E : ITree.Sig} {α β : Type}
    {t : ITree E α} {a : α} (ht : t = .done a) {k : α → ITree E β} :
    t.bind k = k a := by
  rw [ht]; rfl

private lemma itree_map_done_of_eq {E : ITree.Sig} {α β : Type}
    {t : ITree E α} {a : α} (ht : t = .done a) {f : α → β} :
    t.map f = .done (f a) := by
  rw [ht]; rfl

/-! ### Part 1: 5-Region Disjoint Heap Invariants -/

lemma addrTbl1_lt_heap (k : Fin 2 → Fin 18 → ZMod 3329) (j : ℕ) (hj : j < 512) :
    addrTbl1 k + j < HeapSize := by
  have h1 := addrTbl1_end_lt k
  have h2 : baseL1a < 2 ^ 459 := by
    rw [baseL1a_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
  have h3 : (2 ^ 459 : ℕ) < HeapSize := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma addrTbl1_lt_heap0 (k : Fin 2 → Fin 18 → ZMod 3329) : addrTbl1 k < HeapSize := by
  simpa only [Nat.add_zero] using addrTbl1_lt_heap k 0 (by omega)

lemma addrL1a_lt_heap {i : ℕ} (hi : i < paramCap1) (j : ℕ) (hj : j < 1024) :
    addrL1a i + j < HeapSize := by
  have h1 := addrL1a_end_lt hi
  have h2 : baseL1b < 2 ^ 459 := by
    rw [baseL1b_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
  have h3 : (2 ^ 459 : ℕ) < HeapSize := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma addrL1b_lt_heap {i : ℕ} (hi : i < paramCap1) (j : ℕ) (hj : j < 1024) :
    addrL1b i + j < HeapSize := by
  have h1 := addrL1b_end_lt hi
  have h2 : baseTbl2 < 2 ^ 459 := by
    rw [baseTbl2_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
  have h3 : (2 ^ 459 : ℕ) < HeapSize := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma addrTbl2_lt_heap (b2 : Fin 2 → Fin 16 → ZMod 3329) (j : ℕ) (hj : j < 2 ^ 59) :
    addrTbl2 b2 + j < HeapSize := by
  have h1 := addrTbl2_end_lt b2
  have h2 : baseTbl3 < 2 ^ 459 := baseTbl3_lt_bound459
  have h3 : (2 ^ 459 : ℕ) < HeapSize := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma addrTbl2_lt_heap0 (b2 : Fin 2 → Fin 16 → ZMod 3329) : addrTbl2 b2 < HeapSize := by
  simpa only [Nat.add_zero] using addrTbl2_lt_heap b2 0 (by decide)

lemma addrTbl3_lt_heap (b3 : Fin 2 → Fin 74 → Fin 8) (j : ℕ) (hj : j < 16384) :
    addrTbl3 b3 + j < HeapSize := by
  have h1 := addrTbl3_end_lt b3
  have h2 : (2 ^ 459 : ℕ) < HeapSize := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma addrTbl3_lt_heap0 (b3 : Fin 2 → Fin 74 → Fin 8) : addrTbl3 b3 < HeapSize := by
  simpa only [Nat.add_zero] using addrTbl3_lt_heap b3 0 (by omega)

/-- Region 1 (`[0, 2^431)`): models direct-mapped `tbl1`. -/
structure Tbl1Models (heap : Fin HeapSize → Crypto.Word)
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ)) : Prop where
  none_flag : ∀ h, tbl1 h = none → heap ⟨addrTbl1 h, addrTbl1_lt_heap0 h⟩ = 0#64
  some_flag : ∀ h u, tbl1 h = some u → heap ⟨addrTbl1 h, addrTbl1_lt_heap0 h⟩ = 1#64
  some_val : ∀ h u, tbl1 h = some u → ∀ j : Fin 274,
    heap ⟨addrTbl1 h + (1 + j.1), addrTbl1_lt_heap h (1 + j.1) (by omega)⟩ = wordOfInt (u j)

/-- Region 2 (`[2^431, 2^432)`): models `L1_a`. -/
structure L1aModels (heap : Fin HeapSize → Crypto.Word) (L1a : List MitMEntry) : Prop where
  len_le : L1a.length ≤ paramCap1
  entry : ∀ (i : ℕ) (hi : i < L1a.length) (j : Fin 1024),
    heap ⟨addrL1a i + j.1, addrL1a_lt_heap (Nat.lt_of_lt_of_le hi len_le) j.1 j.2⟩ =
      wordsOfEntry (L1a[i]) j

/-- Region 3 (`[2^432, 2^433)`): models `L1_b`. -/
structure L1bModels (heap : Fin HeapSize → Crypto.Word) (L1b : List MitMEntry) : Prop where
  len_le : L1b.length ≤ paramCap1
  entry : ∀ (i : ℕ) (hi : i < L1b.length) (j : Fin 1024),
    heap ⟨addrL1b i + j.1, addrL1b_lt_heap (Nat.lt_of_lt_of_le hi len_le) j.1 j.2⟩ =
      wordsOfEntry (L1b[i]) j

lemma tbl2_entry_off_lt {k : ℕ} (hk : k < paramK2) (j : Fin 1024) :
    1024 + 1024 * k + j.1 < 2 ^ 59 := by
  have hpow : 1024 * (paramK2 + 1) ≤ 2 ^ 59 := by unfold paramK2; norm_num
  have := j.2; omega

/-- Region 4 (`[2^434, 2^435)`): models generation-stamped `tbl2`. -/
structure Tbl2Models (heap : Fin HeapSize → Crypto.Word)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry) (gen2 : ℕ) : Prop where
  gen_pos : 0 < gen2
  gen_lt : gen2 < 2 ^ 63
  hdr_le : ∀ h, (heap ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩).toNat ≤ gen2
  len_le : ∀ h, (tbl2 h).length ≤ paramK2
  nil_ne : ∀ h, tbl2 h = [] → heap ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ ≠ BitVec.ofNat 64 gen2
  ne_gen : ∀ h, tbl2 h ≠ [] → heap ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ = BitVec.ofNat 64 gen2
  ne_cnt : ∀ h, tbl2 h ≠ [] →
    heap ⟨addrTbl2 h + 1, addrTbl2_lt_heap h 1 (by decide)⟩ = BitVec.ofNat 64 (tbl2 h).length
  ne_entry : ∀ h, tbl2 h ≠ [] → ∀ (k : ℕ) (hk : k < (tbl2 h).length) (j : Fin 1024),
    heap ⟨addrTbl2 h + (1024 + 1024 * k + j.1),
      addrTbl2_lt_heap h (1024 + 1024 * k + j.1)
        (tbl2_entry_off_lt (Nat.lt_of_lt_of_le hk (len_le h)) j)⟩ =
      wordsOfEntry ((tbl2 h)[k]) j

lemma tbl3_entry_off_lt {k : ℕ} (hk : k < paramK3) (j : Fin 1024) :
    1024 + 1024 * k + j.1 < 16384 := by
  unfold paramK3 at hk; have := j.2; omega

/-- Region 5 (`[2^458, 2^459)`): models generation-stamped `tbl3`. -/
structure Tbl3Models (heap : Fin HeapSize → Crypto.Word)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry) (gen3 : ℕ) : Prop where
  gen_pos : 0 < gen3
  gen_lt : gen3 < 2 ^ 63
  hdr_le : ∀ b, (heap ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩).toNat ≤ gen3
  len_le : ∀ b, (tbl3 b).length ≤ paramK3
  nil_ne : ∀ b, tbl3 b = [] → heap ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ ≠ BitVec.ofNat 64 gen3
  ne_gen : ∀ b, tbl3 b ≠ [] → heap ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ = BitVec.ofNat 64 gen3
  ne_cnt : ∀ b, tbl3 b ≠ [] →
    heap ⟨addrTbl3 b + 1, addrTbl3_lt_heap b 1 (by omega)⟩ = BitVec.ofNat 64 (tbl3 b).length
  ne_entry : ∀ b, tbl3 b ≠ [] → ∀ (k : ℕ) (hk : k < (tbl3 b).length) (j : Fin 1024),
    heap ⟨addrTbl3 b + (1024 + 1024 * k + j.1),
      addrTbl3_lt_heap b (1024 + 1024 * k + j.1)
        (tbl3_entry_off_lt (Nat.lt_of_lt_of_le hk (len_le b)) j)⟩ =
      wordsOfEntry ((tbl3 b)[k]) j

lemma heapWriteWords_outside {W : ℕ} (heap : Fin HeapSize → Crypto.Word)
    (off : Fin 8 → Crypto.Word) (buf : Fin W → Crypto.Word)
    (idx : Fin HeapSize) (hout : idx.1 < mask459 off ∨ mask459 off + W ≤ idx.1) :
    heapWriteWords W heap off buf idx = heap idx := by
  unfold heapWriteWords
  exact dite_eq_right (by omega)

lemma heapWriteWords_outside_of_eq {W : ℕ} (heap : Fin HeapSize → Crypto.Word)
    (off : Fin 8 → Crypto.Word) (buf : Fin W → Crypto.Word)
    {m : ℕ} (hm : mask459 off = m)
    (idx : Fin HeapSize) (hout : idx.1 < m ∨ m + W ≤ idx.1) :
    heapWriteWords W heap off buf idx = heap idx :=
  heapWriteWords_outside heap off buf idx (hm.symm ▸ hout)

lemma heapWriteWords_inside {W : ℕ} (heap : Fin HeapSize → Crypto.Word)
    (off : Fin 8 → Crypto.Word) (buf : Fin W → Crypto.Word)
    (j : Fin W) (hlt : mask459 off + j.1 < HeapSize) :
    heapWriteWords W heap off buf ⟨mask459 off + j.1, hlt⟩ = buf j := by
  unfold heapWriteWords
  rw [dite_eq_left ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.2 _⟩]
  congr 1; exact Fin.ext (by dsimp; omega)

lemma init_tbl1Models : Tbl1Models (fun _ => 0#64) (fun _ => none) where
  none_flag _ _ := rfl
  some_flag _ _ h := nomatch h
  some_val _ _ h := nomatch h

lemma init_l1aModels : L1aModels (fun _ => 0#64) [] where
  len_le := Nat.zero_le _
  entry _ hi := nomatch hi

lemma init_l1bModels : L1bModels (fun _ => 0#64) [] where
  len_le := Nat.zero_le _
  entry _ hi := nomatch hi

lemma init_tbl2Models : Tbl2Models (fun _ => 0#64) (fun _ => []) 1 where
  gen_pos := by omega
  gen_lt := by decide
  hdr_le _ := by simp
  len_le _ := Nat.zero_le _
  nil_ne _ _ := by decide
  ne_gen _ h := nomatch h rfl
  ne_cnt _ h := nomatch h rfl
  ne_entry _ h := nomatch h rfl

lemma init_tbl3Models : Tbl3Models (fun _ => 0#64) (fun _ => []) 1 where
  gen_pos := by omega
  gen_lt := by decide
  hdr_le _ := by simp
  len_le _ := Nat.zero_le _
  nil_ne _ _ := by decide
  ne_gen _ h := nomatch h rfl
  ne_cnt _ h := nomatch h rfl
  ne_entry _ h := nomatch h rfl

lemma tbl2Models_bump_gen {heap tbl2 gen2} (hm : Tbl2Models heap tbl2 gen2) (hlt : gen2 + 1 < 2 ^ 63) :
    Tbl2Models heap (fun _ => []) (gen2 + 1) where
  gen_pos := by have := hm.gen_pos; omega
  gen_lt := hlt
  hdr_le h := (hm.hdr_le h).trans (Nat.le_succ _)
  len_le _ := Nat.zero_le _
  nil_ne h _ heq := by
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl, Nat.mod_eq_of_lt (by omega)] at h1
    have := hm.hdr_le h; omega
  ne_gen _ h := nomatch h rfl
  ne_cnt _ h := nomatch h rfl
  ne_entry _ h := nomatch h rfl

lemma tbl3Models_bump_gen {heap tbl3 gen3} (hm : Tbl3Models heap tbl3 gen3) (hlt : gen3 + 1 < 2 ^ 63) :
    Tbl3Models heap (fun _ => []) (gen3 + 1) where
  gen_pos := by have := hm.gen_pos; omega
  gen_lt := hlt
  hdr_le b := (hm.hdr_le b).trans (Nat.le_succ _)
  len_le _ := Nat.zero_le _
  nil_ne b _ heq := by
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl, Nat.mod_eq_of_lt (by omega)] at h1
    have := hm.hdr_le b; omega
  ne_gen _ h := nomatch h rfl
  ne_cnt _ h := nomatch h rfl
  ne_entry _ h := nomatch h rfl

/-- Preservation of `Tbl1Models` when writing at offset `≥ baseL1a`. -/
lemma tbl1Models_write_ge_baseL1a {W : ℕ} {heap tbl1} (hm : Tbl1Models heap tbl1)
    (off : Fin 8 → Crypto.Word) (buf : Fin W → Crypto.Word) (hge : baseL1a ≤ mask459 off) :
    Tbl1Models (heapWriteWords W heap off buf) tbl1 where
  none_flag h hn := by
    have hlt0 : addrTbl1 h < mask459 off := lt_of_lt_of_le (by have := addrTbl1_end_lt h; omega) hge
    rw [heapWriteWords_outside _ _ _ _ (Or.inl hlt0)]; exact hm.none_flag h hn
  some_flag h u hu := by
    have hlt0 : addrTbl1 h < mask459 off := lt_of_lt_of_le (by have := addrTbl1_end_lt h; omega) hge
    rw [heapWriteWords_outside _ _ _ _ (Or.inl hlt0)]; exact hm.some_flag h u hu
  some_val h u hu j := by
    have hltj : addrTbl1 h + (1 + j.1) < mask459 off :=
      lt_of_lt_of_le (by have := addrTbl1_end_lt h; have := j.2; omega) hge
    rw [heapWriteWords_outside _ _ _ _ (Or.inl hltj)]; exact hm.some_val h u hu j

/-- Preservation of `L1aModels` when writing outside `[baseL1a, baseL1b)`. -/
lemma l1aModels_write_outside {W : ℕ} {heap L1a} (hm : L1aModels heap L1a)
    (off : Fin 8 → Crypto.Word) (buf : Fin W → Crypto.Word)
    (hout : mask459 off + W ≤ baseL1a ∨ baseL1b ≤ mask459 off) :
    L1aModels (heapWriteWords W heap off buf) L1a := by
  generalize hmask : mask459 off = m at hout
  refine ⟨hm.len_le, fun i hi j => ?_⟩
  have hi_cap : i < paramCap1 := Nat.lt_of_lt_of_le hi hm.len_le
  have hlo : baseL1a ≤ addrL1a i + j.1 := by
    rw [addrL1a]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hhi : addrL1a i + j.1 < baseL1b :=
    lt_of_lt_of_le (Nat.add_lt_add_left j.2 _) (addrL1a_end_lt hi_cap)
  have hidx_out : (⟨addrL1a i + j.1, addrL1a_lt_heap hi_cap j.1 j.2⟩ : Fin HeapSize).1 < m ∨
      m + W ≤ (⟨addrL1a i + j.1, addrL1a_lt_heap hi_cap j.1 j.2⟩ : Fin HeapSize).1 := by
    rcases hout with h | h
    · exact Or.inr (Nat.le_trans h hlo)
    · exact Or.inl (lt_of_lt_of_le hhi h)
  exact (heapWriteWords_outside_of_eq heap off buf hmask ⟨addrL1a i + j.1, addrL1a_lt_heap hi_cap j.1 j.2⟩ hidx_out).trans
    (hm.entry i hi j)

/-- Preservation of `L1bModels` when writing outside `[baseL1b, baseTbl2)`. -/
lemma l1bModels_write_outside {W : ℕ} {heap L1b} (hm : L1bModels heap L1b)
    (off : Fin 8 → Crypto.Word) (buf : Fin W → Crypto.Word)
    (hout : mask459 off + W ≤ baseL1b ∨ baseTbl2 ≤ mask459 off) :
    L1bModels (heapWriteWords W heap off buf) L1b := by
  generalize hmask : mask459 off = m at hout
  refine ⟨hm.len_le, fun i hi j => ?_⟩
  have hi_cap : i < paramCap1 := Nat.lt_of_lt_of_le hi hm.len_le
  have hlo : baseL1b ≤ addrL1b i + j.1 := by
    rw [addrL1b]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hhi : addrL1b i + j.1 < baseTbl2 :=
    lt_of_lt_of_le (Nat.add_lt_add_left j.2 _) (addrL1b_end_lt hi_cap)
  have hidx_out : (⟨addrL1b i + j.1, addrL1b_lt_heap hi_cap j.1 j.2⟩ : Fin HeapSize).1 < m ∨
      m + W ≤ (⟨addrL1b i + j.1, addrL1b_lt_heap hi_cap j.1 j.2⟩ : Fin HeapSize).1 := by
    rcases hout with h | h
    · exact Or.inr (Nat.le_trans h hlo)
    · exact Or.inl (lt_of_lt_of_le hhi h)
  exact (heapWriteWords_outside_of_eq heap off buf hmask ⟨addrL1b i + j.1, addrL1b_lt_heap hi_cap j.1 j.2⟩ hidx_out).trans
    (hm.entry i hi j)

private lemma tbl2Models_congr {heap₁ heap₂ : Fin HeapSize → Crypto.Word} {tbl2 gen2}
    (hm : Tbl2Models heap₁ tbl2 gen2)
    (hcell0 : ∀ h, heap₂ ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ = heap₁ ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩)
    (hcell : ∀ h d (hd : d < 2 ^ 59),
      heap₂ ⟨addrTbl2 h + d, addrTbl2_lt_heap h d hd⟩ = heap₁ ⟨addrTbl2 h + d, addrTbl2_lt_heap h d hd⟩) :
    Tbl2Models heap₂ tbl2 gen2 where
  gen_pos := hm.gen_pos
  gen_lt := hm.gen_lt
  hdr_le h := le_of_eq_of_le (congrArg BitVec.toNat (hcell0 h)) (hm.hdr_le h)
  len_le := hm.len_le
  nil_ne h hn heq := hm.nil_ne h hn ((hcell0 h).symm.trans heq)
  ne_gen h hnn := (hcell0 h).trans (hm.ne_gen h hnn)
  ne_cnt h hnn := (hcell h 1 (by decide)).trans (hm.ne_cnt h hnn)
  ne_entry h hnn k hk j :=
    (hcell h (1024 + 1024 * k + j.1) (tbl2_entry_off_lt (Nat.lt_of_lt_of_le hk (hm.len_le h)) j)).trans
      (hm.ne_entry h hnn k hk j)

/-- Preservation of `Tbl2Models` when writing outside `[baseTbl2, baseTbl3)`. -/
lemma tbl2Models_write_outside {W : ℕ} {heap tbl2 gen2} (hm : Tbl2Models heap tbl2 gen2)
    (off : Fin 8 → Crypto.Word) (buf : Fin W → Crypto.Word)
    (hout : mask459 off + W ≤ baseTbl2 ∨ baseTbl3 ≤ mask459 off) :
    Tbl2Models (heapWriteWords W heap off buf) tbl2 gen2 := by
  generalize hmask : mask459 off = m at hout
  refine tbl2Models_congr hm (fun h => ?_) (fun h d hd => ?_)
  · have hlo : baseTbl2 ≤ addrTbl2 h := by rw [addrTbl2]; exact Nat.le_add_right _ _
    have hhi : addrTbl2 h < baseTbl3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (addrTbl2_end_lt h)
    have hidx_out : (⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ : Fin HeapSize).1 < m ∨
        m + W ≤ (⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ : Fin HeapSize).1 := by
      rcases hout with h' | h'
      · exact Or.inr (Nat.le_trans h' hlo)
      · exact Or.inl (lt_of_lt_of_le hhi h')
    exact heapWriteWords_outside_of_eq heap off buf hmask ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ hidx_out
  · have hlo : baseTbl2 ≤ addrTbl2 h + d := by
      rw [addrTbl2]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hhi : addrTbl2 h + d < baseTbl3 :=
      lt_of_lt_of_le (Nat.add_lt_add_left hd _) (addrTbl2_end_lt h)
    have hidx_out : (⟨addrTbl2 h + d, addrTbl2_lt_heap h d hd⟩ : Fin HeapSize).1 < m ∨
        m + W ≤ (⟨addrTbl2 h + d, addrTbl2_lt_heap h d hd⟩ : Fin HeapSize).1 := by
      rcases hout with h' | h'
      · exact Or.inr (Nat.le_trans h' hlo)
      · exact Or.inl (lt_of_lt_of_le hhi h')
    exact heapWriteWords_outside_of_eq heap off buf hmask ⟨addrTbl2 h + d, addrTbl2_lt_heap h d hd⟩ hidx_out

private lemma tbl3Models_congr {heap₁ heap₂ : Fin HeapSize → Crypto.Word} {tbl3 gen3}
    (hm : Tbl3Models heap₁ tbl3 gen3)
    (hcell0 : ∀ b, heap₂ ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ = heap₁ ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩)
    (hcell : ∀ b d (hd : d < 16384),
      heap₂ ⟨addrTbl3 b + d, addrTbl3_lt_heap b d hd⟩ = heap₁ ⟨addrTbl3 b + d, addrTbl3_lt_heap b d hd⟩) :
    Tbl3Models heap₂ tbl3 gen3 where
  gen_pos := hm.gen_pos
  gen_lt := hm.gen_lt
  hdr_le b := le_of_eq_of_le (congrArg BitVec.toNat (hcell0 b)) (hm.hdr_le b)
  len_le := hm.len_le
  nil_ne b hn heq := hm.nil_ne b hn ((hcell0 b).symm.trans heq)
  ne_gen b hnn := (hcell0 b).trans (hm.ne_gen b hnn)
  ne_cnt b hnn := (hcell b 1 (by omega)).trans (hm.ne_cnt b hnn)
  ne_entry b hnn k hk j :=
    (hcell b (1024 + 1024 * k + j.1) (tbl3_entry_off_lt (Nat.lt_of_lt_of_le hk (hm.len_le b)) j)).trans
      (hm.ne_entry b hnn k hk j)

/-- Preservation of `Tbl3Models` when writing below `baseTbl3`. -/
lemma tbl3Models_write_lt_baseTbl3 {W : ℕ} {heap tbl3 gen3} (hm : Tbl3Models heap tbl3 gen3)
    (off : Fin 8 → Crypto.Word) (buf : Fin W → Crypto.Word)
    (hlt_base : mask459 off + W ≤ baseTbl3) :
    Tbl3Models (heapWriteWords W heap off buf) tbl3 gen3 := by
  generalize hmask : mask459 off = m at hlt_base
  refine tbl3Models_congr hm (fun b => ?_) (fun b d hd => ?_)
  · have hlo : baseTbl3 ≤ addrTbl3 b := by rw [addrTbl3]; exact Nat.le_add_right _ _
    have hidx_out : (⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ : Fin HeapSize).1 < m ∨
        m + W ≤ (⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ : Fin HeapSize).1 :=
      Or.inr (Nat.le_trans hlt_base hlo)
    exact heapWriteWords_outside_of_eq heap off buf hmask ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ hidx_out
  · have hlo : baseTbl3 ≤ addrTbl3 b + d := by
      rw [addrTbl3]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hidx_out : (⟨addrTbl3 b + d, addrTbl3_lt_heap b d hd⟩ : Fin HeapSize).1 < m ∨
        m + W ≤ (⟨addrTbl3 b + d, addrTbl3_lt_heap b d hd⟩ : Fin HeapSize).1 :=
      Or.inr (Nat.le_trans hlt_base hlo)
    exact heapWriteWords_outside_of_eq heap off buf hmask ⟨addrTbl3 b + d, addrTbl3_lt_heap b d hd⟩ hidx_out

/-! ### Part 2: Compositional Heap-Aware `Stmt.cost` Engine (`heapWork`, `LitHeapOk`) -/

/-- Memory ceiling used for all `Stmt.cost` bounds: `2 ^ 462` (`> 524544 + 2^460 + stack`). -/
@[expose] def memCeil : ℕ := 2 ^ 462

/-- Exact literal base address of `heap` in `repMitMMain`'s `Layout`:
`mlkemFullPubKeyWords 2 + mlkemFullSecretWords 2 = 393472 + 131072 = 524544 < 2^64`. -/
@[expose] def heapBaseLit : ℕ := 524544

lemma awt_memCeil_le : Prog.awt memCeil ≤ 8 := by
  have hwt : Prog.wt memCeil ≤ 8 :=
    Prog.wt_le_iff.2 ⟨by decide, by unfold memCeil; exact Nat.pow_lt_pow_right (by decide) (by decide)⟩
  unfold Prog.awt; omega

lemma copyCost_memCeil_le : Crypto.Asm.copyCost memCeil ≤ 240 := by
  unfold Crypto.Asm.copyCost; have := awt_memCeil_le; omega

lemma opCost_memCeil_le : Crypto.Asm.opCost memCeil ≤ 270 := by
  unfold Crypto.Asm.opCost; have := awt_memCeil_le; omega

/-- Finite `Work ℕ∞` counter matching `Stmt.work` on all standard constructors and charging
`.cast (.copyFree 340)` (`340 * 30 = 10200 ≥ 133 + 6 * 1024 = 6277`) on every `Stmt.prim`. -/
@[expose] def heapWork : {R W : Crypto.Lang.Ctx} → {Q : List Crypto.Lang.Shape} →
    Stmt Arity.empty.withCoin.qsig R W Q → Work ℕ∞
  | _, _, _, .skip => 0
  | _, _, _, .seq s t => heapWork s + heapWork t
  | _, _, _, .set p e => .cast ((e.storing p.path.demand).work + .copyFree (e.fill p.path.demand.size))
  | _, _, _, .ite c s t => c.demand.work + max (heapWork s) (heapWork t)
  | _, _, _, .narrow z s t => (Stmt.belowCond z).demand.work + max (heapWork s) (heapWork t)
  | _, _, _, .letR e s | _, _, _, .letW e s => e.declareWork + heapWork s
  | _, _, _, .invoke σ _ s => σ.setup.work + heapWork s
  | _, _, _, .each (n := n) c σ _ s stop =>
    stop.elim id (fun t x => t.exitWork n + x) ((σ.setup c).work + n • ((σ.round c).work + heapWork s))
  | _, _, _, .call (a := a) (b := b) _ p .. => .cast (p.path.address.work + .copyFree (a + b + 1))
  | _, _, _, .gate _ q _ => .cast ((gateDemand q).work + .copyFree 1)
  | _, _, _, .qcall o q _ _ => .cast (q.path.address.work + .copyFree (words (Arity.empty.withCoin.qsig.a o) + words (Arity.empty.withCoin.qsig.b o) + 1))
  | _, _, _, .measure p q => .cast (q.path.address.work + .copyFree 1 + p.path.outcome.work)
  | _, _, Q, .fresh s z _ _ t => .cast ((freshDemand Q z).work + .copyFree (allocOps s.size)) + heapWork t
  | _, _, _, .prim _ => .cast (.copyFree 340)

/-- Every `Stmt.prim` reachable in classical statement `S` under environment `E` has `cost ≤ 10200`
at `A.mem ≤ memCeil` (and `S` contains no quantum constructors). -/
@[expose] def LitHeapOk (E : Env) : {R W : Crypto.Lang.Ctx} → {Q : List Crypto.Lang.Shape} →
    Stmt Arity.empty.withCoin.qsig R W Q → Prop
  | _, _, _, .skip | _, _, _, .set .. | _, _, _, .call .. => True
  | _, _, _, .gate .. | _, _, _, .qcall .. | _, _, _, .measure .. | _, _, _, .fresh .. => False
  | _, _, _, .seq s t | _, _, _, .ite _ s t | _, _, _, .narrow _ s t => LitHeapOk E s ∧ LitHeapOk E t
  | _, _, _, .letR e s => LitHeapOk (e.envR E) s
  | _, _, _, .letW e s => LitHeapOk (e.envW E) s
  | _, _, _, .invoke σ _ s => LitHeapOk ((σ.slots E).env E) s
  | _, _, _, .each c σ _ s _ => LitHeapOk ((σ.slots E (c.e.erase E)).env E) s
  | _, _, _, .prim P => ∀ A p, A.mem ≤ memCeil → P.cost E A p ≤ 10200

/-- A classical statement contains no `Stmt.prim` or quantum nodes anywhere. -/
@[expose] def PrimFree : {R W : Crypto.Lang.Ctx} → {Q : List Crypto.Lang.Shape} →
    Stmt Arity.empty.withCoin.qsig R W Q → Prop
  | _, _, _, .skip | _, _, _, .set .. | _, _, _, .call .. => True
  | _, _, _, .gate .. | _, _, _, .qcall .. | _, _, _, .measure .. | _, _, _, .fresh .. => False
  | _, _, _, .seq s t | _, _, _, .ite _ s t | _, _, _, .narrow _ s t => PrimFree s ∧ PrimFree t
  | _, _, _, .letR _ s | _, _, _, .letW _ s | _, _, _, .invoke _ _ s | _, _, _, .each _ _ _ s _ => PrimFree s
  | _, _, _, .prim _ => False

lemma litHeapOk_of_primFree {R W : Crypto.Lang.Ctx} {Q : List Crypto.Lang.Shape}
    (S : Stmt Arity.empty.withCoin.qsig R W Q) (hp : PrimFree S) (E : Env) : LitHeapOk E S := by
  induction S generalizing E with
  | prim _ | gate _ _ _ | qcall _ _ _ _ | measure _ _ | fresh _ _ _ _ _ => exact nomatch hp
  | seq _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | narrow _ _ _ ih1 ih2 => exact ⟨ih1 hp.1 E, ih2 hp.2 E⟩
  | letR _ _ ih | letW _ _ ih | invoke _ _ _ ih | each _ _ _ _ _ ih => exact ih hp _
  | _ => trivial

lemma heapWork_eq_work_of_primFree {R W : Crypto.Lang.Ctx} {Q : List Crypto.Lang.Shape}
    (S : Stmt Arity.empty.withCoin.qsig R W Q) (hp : PrimFree S) :
    heapWork S = S.work := by
  induction S with
  | skip => rfl
  | seq s t ih1 ih2 => simp only [heapWork, Stmt.work, ih1 hp.1, ih2 hp.2]
  | set _ _ => rfl
  | ite c s t ih1 ih2 => simp only [heapWork, Stmt.work, ih1 hp.1, ih2 hp.2]
  | narrow z s t ih1 ih2 => simp only [heapWork, Stmt.work, ih1 hp.1, ih2 hp.2]
  | letR e s ih => simp only [heapWork, Stmt.work, ih hp]
  | letW e s ih => simp only [heapWork, Stmt.work, ih hp]
  | invoke σ _ s ih => simp only [heapWork, Stmt.work, ih hp]
  | each c σ _ s stop ih => simp only [heapWork, Stmt.work, ih hp]
  | call _ _ _ _ _ _ => rfl
  | gate _ _ _ | qcall _ _ _ _ | measure _ _ | fresh _ _ _ _ _ | prim _ => exact nomatch hp

lemma heapWork_le_of_static {R W : Crypto.Lang.Ctx} {S : Stmt Arity.empty.withCoin.qsig R W []}
    {c o pk st ca : ℕ} (hs : ProcStatic S c o pk st ca) (hp : PrimFree S) :
    (heapWork S).copies ≤ c ∧ (heapWork S).ops ≤ o := by
  rw [heapWork_eq_work_of_primFree S hp]
  exact ⟨hs.copies, hs.ops⟩

lemma litHeapOk_heapLoadStmt (W : ℕ) (hW : W ≤ 1024) (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E (heapLoadStmt W hW) := by
  intro A p hA
  simp only [heapLoadPrim, hheap, Loc.base]
  rw [heapAccessCost_small_lit W heapBaseLit A.mem (by unfold heapBaseLit; decide)]
  have h1 : Prog.awt A.mem ≤ 8 := (Prog.awt_mono hA).trans awt_memCeil_le
  omega

lemma litHeapOk_heapStoreStmt (W : ℕ) (hW : W ≤ 1024) (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E (heapStoreStmt W hW) := by
  intro A p hA
  simp only [heapStorePrim, hheap, Loc.base]
  rw [heapAccessCost_small_lit W heapBaseLit A.mem (by unfold heapBaseLit; decide)]
  have h1 : Prog.awt A.mem ≤ 8 := (Prog.awt_mono hA).trans awt_memCeil_le
  omega

/-- **Master Heap-Aware `Stmt.cost` Bound**: for ANY classical statement `S` satisfying `LitHeapOk E S`,
`(S.cost p E A : ℕ∞) ≤ (heapWork S).steps memCeil + S.calls p`! -/
theorem cost_le_of_litHeap {R W : Crypto.Lang.Ctx} {Q : List Crypto.Lang.Shape}
    (S : Stmt Arity.empty.withCoin.qsig R W Q) {p : Prices (Adjoin Empty) Empty} {E : Env} {A : Bounds}
    (hlit : LitHeapOk E S) (hE : E.Q.length = Q.length)
    (hA : A.Within memCeil S.stack S.ancillas) (hpeak : S.peak ≤ memCeil) :
    (S.cost p E A : ℕ∞) ≤ (heapWork S).steps memCeil + S.calls p := by
  induction S generalizing E A with
  | skip => exact Stmt.cost_le .skip hE hA hpeak
  | seq s t ih1 ih2 =>
    rw [Stmt.peak, Nat.max_le] at hpeak
    exact Work.add_le (ih1 hlit.1 hE (hA.mono le_sup_left le_sup_left) hpeak.1)
      (ih2 hlit.2 hE (hA.mono le_sup_right le_sup_right) hpeak.2)
  | set q e => exact Stmt.cost_le (.set q e) hE hA hpeak
  | ite c s t ih1 ih2 =>
    simp only [Stmt.peak, Nat.max_le] at hpeak
    exact (Nat.cast_le.2 Guard.choose_le).trans <| Work.cast_add_le (Cond.cost_le _ hA hpeak.1)
      (Work.max_le (ih1 hlit.1 hE (hA.mono le_sup_left le_sup_left) hpeak.2.1)
        (ih2 hlit.2 hE (hA.mono le_sup_right le_sup_right) hpeak.2.2))
  | narrow z s t ih1 ih2 =>
    simp only [Stmt.peak, Nat.max_le] at hpeak
    exact (Nat.cast_le.2 Guard.choose_le).trans <| Work.cast_add_le (Cond.cost_le _ hA hpeak.1)
      (Work.max_le (ih1 hlit.1 hE (hA.mono le_sup_left le_sup_left) hpeak.2.1)
        (ih2 hlit.2 hE (hA.mono le_sup_right le_sup_right) hpeak.2.2))
  | letR e s ih =>
    rw [Stmt.peak, Nat.max_le] at hpeak
    exact Work.cast_add_le (e.declareCost_le hA hpeak.1 _) (ih hlit (by cases e <;> exact hE) hA.push hpeak.2)
  | letW e s ih =>
    rw [Stmt.peak, Nat.max_le] at hpeak
    exact Work.cast_add_le (e.declareCost_le hA hpeak.1 _) (ih hlit (by cases e <;> exact hE) hA.push hpeak.2)
  | invoke σ _ s ih =>
    rw [Stmt.peak, Nat.max_le] at hpeak
    exact Work.cast_add_le (σ.setupCost_le hA hpeak.1)
      (ih hlit (by simp [Slots.env, Actuals.slots, LoopArgs.slotsWith, length_mapSlots]) hA hpeak.2)
  | @each _ _ _ _ _ _ n c σ _ s stop ih =>
    have loop (h : max (σ.setup c .self).peak s.peak ≤ memCeil) :=
      (Nat.cast_le.2 (σ.loopCost_le (E := E) hA c (Nat.max_le.1 h).1 _)).trans
        (Work.cast_add_le le_rfl (Work.mul_le
          (Work.cast_add_le le_rfl (ih hlit (σ.length_env (E := E) (c.e.erase E)) hA (Nat.max_le.1 h).2)) _))
    rw [Stmt.cost.eq_each, heapWork, Stmt.calls.eq_each]
    obtain _ | t := stop
    · exact (Nat.cast_le.2 (Nat.add_zero _).le).trans (loop hpeak)
    · replace hpeak := Nat.max_le.1 hpeak
      exact Nat.add_comm .. ▸ Work.cast_add_le (t.exitCost_le hA hpeak.1 (hA.upTo_le (Nat.max_le.1 hpeak.2).1) n)
        (loop hpeak.2)
  | call o q ha hb => exact Stmt.cost_le (.call o q ha hb) hE hA hpeak
  | gate _ _ _ | qcall _ _ _ _ | measure _ _ | fresh _ _ _ _ _ => exact nomatch hlit
  | prim P =>
    exact Work.le_cast (by
      simp only [Stmt.cost, Work.steps_copyFree]
      have hmem : A.mem ≤ memCeil := le_trans (Nat.le_add_right _ _) hA.1
      have hp := hlit A p hmem
      have hc : P.calls p = Stmt.calls p (Stmt.prim P) := rfl
      omega)

/-- Concrete `ℕ` corollary of `cost_le_of_litHeap`: if `(heapWork S).copies ≤ m` and
`(heapWork S).ops ≤ n`, then `S.cost p E A ≤ m * 240 + n * 30 + S.calls p`! -/
theorem cost_le_of_heapWork {R W : Crypto.Lang.Ctx} {Q : List Crypto.Lang.Shape}
    (S : Stmt Arity.empty.withCoin.qsig R W Q) {p : Prices (Adjoin Empty) Empty} {E : Env} {A : Bounds}
    {m n : ℕ} (hm : (heapWork S).copies ≤ m) (hn : (heapWork S).ops ≤ n)
    (hlit : LitHeapOk E S) (hE : E.Q.length = Q.length)
    (hA : A.Within memCeil S.stack S.ancillas) (hpeak : S.peak ≤ memCeil) :
    S.cost p E A ≤ m * 240 + n * 30 + S.calls p := by
  have h1 : (S.cost p E A : ℕ∞) ≤ m * Crypto.Asm.copyCost memCeil + n * 30 + S.calls p :=
    (cost_le_of_litHeap S hlit hE hA hpeak).trans (by rw [Work.steps]; gcongr)
  have h2 : S.cost p E A ≤ m * Crypto.Asm.copyCost memCeil + n * 30 + S.calls p := by
    exact_mod_cast h1
  have h3 := Nat.mul_le_mul_left m copyCost_memCeil_le
  exact h2.trans (Nat.add_le_add_right (Nat.add_le_add_right h3 _) _)

/-! #### `PrimFree` Certificates for All Non-Heap Sub-Procs -/

local macro "prove_primFree" : tactic =>
  `(tactic| (repeat (first | constructor | assumption)))

lemma primFree_vec8SetConstProc (v : ℕ) : PrimFree (vec8SetConstProc v) := by
  unfold vec8SetConstProc; prove_primFree
lemma primFree_vec8AddWordProc : PrimFree vec8AddWordProc := by
  unfold vec8AddWordProc; prove_primFree
lemma primFree_vec8MulConstAddProc (c : ℕ) (hc : c < 2 ^ 32) : PrimFree (vec8MulConstAddProc c hc) := by
  unfold vec8MulConstAddProc vecKMulConstAddProc; prove_primFree
lemma primFree_vec8AddProc : PrimFree vec8AddProc := by
  unfold vec8AddProc; prove_primFree
lemma primFree_vec8LtProc : PrimFree vec8LtProc := by
  unfold vec8LtProc; prove_primFree
lemma primFree_drawCoinsProc (m : ℕ) : PrimFree (drawCoinsProc m) := by
  unfold drawCoinsProc; prove_primFree
lemma primFree_nextLeafProc (L k : ℕ) : PrimFree (nextLeafProc L k) := by
  unfold nextLeafProc; prove_primFree
lemma primFree_negacyclicDotTernaryProc (nOut : ℕ) (hn : nOut ≤ 256) :
    PrimFree (negacyclicDotTernaryProc nOut hn) := by
  unfold negacyclicDotTernaryProc; prove_primFree
lemma primFree_evalH1LProc : PrimFree evalH1LProc := by
  unfold evalH1LProc; simp only [PrimFree, true_and, primFree_negacyclicDotTernaryProc]
lemma primFree_evalH1RProc : PrimFree evalH1RProc := by
  unfold evalH1RProc; simp only [PrimFree, true_and, primFree_negacyclicDotTernaryProc]
lemma primFree_precompAsProc : PrimFree precompAsProc := by
  unfold precompAsProc precompAsInitProc precompAsRowProc
  simp only [PrimFree, true_and, primFree_negacyclicDotTernaryProc]
lemma primFree_evalH2Proc : PrimFree evalH2Proc := by
  unfold evalH2Proc; prove_primFree
lemma primFree_addEntryProc : PrimFree addEntryProc := by
  unfold addEntryProc; prove_primFree
lemma primFree_subMod3329Proc (m : ℕ) : PrimFree (subMod3329Proc m) := by
  unfold subMod3329Proc; prove_primFree
lemma primFree_horner8Proc (K base : ℕ) (hb : base < 2 ^ 32) : PrimFree (horner8Proc K base hb) := by
  unfold horner8Proc; simp only [PrimFree, true_and, primFree_vec8MulConstAddProc]
lemma primFree_addrTbl1Proc : PrimFree addrTbl1Proc := by
  unfold addrTbl1Proc; simp only [PrimFree, true_and, primFree_horner8Proc, primFree_vec8MulConstAddProc]
lemma primFree_addrL1aProc : PrimFree addrL1aProc := by
  unfold addrL1aProc; simp only [PrimFree, true_and, primFree_vec8MulConstAddProc, primFree_vec8AddProc]
lemma primFree_addrL1bProc : PrimFree addrL1bProc := by
  unfold addrL1bProc; simp only [PrimFree, true_and, primFree_vec8MulConstAddProc, primFree_vec8AddProc]
lemma primFree_addrTbl2Proc : PrimFree addrTbl2Proc := by
  unfold addrTbl2Proc; simp only [PrimFree, true_and, primFree_horner8Proc, primFree_vec8MulConstAddProc, primFree_vec8AddProc]
lemma primFree_addrTbl3Proc : PrimFree addrTbl3Proc := by
  unfold addrTbl3Proc packOctal14Proc
  simp only [PrimFree, true_and, primFree_horner8Proc, primFree_vec8MulConstAddProc, primFree_vec8AddProc]
lemma primFree_checkCandPrecompProc : PrimFree checkCandPrecompProc := by
  unfold checkCandPrecompProc checkCandSProc checkCandEProc checkCandCopyProc; prove_primFree
lemma primFree_mlkemParsePubKeyQProc : PrimFree (mlkemParsePubKeyQProc 2 (by omega)) := by
  unfold mlkemParsePubKeyQProc; prove_primFree
lemma primFree_mlkemEncodeSecretQProc : PrimFree (mlkemEncodeSecretQProc 2 (by omega)) := by
  unfold mlkemEncodeSecretQProc; prove_primFree

/-! ### Part 2b: `HeapStatic`, `nextLeaf` Exhaustion, and `EntryBounded` Helpers -/

/-- Bundled static bounds using `heapWork` for any classical (`Q = []`) heap-using `Crypto.Lang.Stmt`. -/
structure HeapStatic {R W : Crypto.Lang.Ctx} (S : Stmt Arity.empty.withCoin.qsig R W [])
    (copiesB opsB peakB stackB callsB : ℕ) : Prop where
  copies : (heapWork S).copies ≤ copiesB
  ops : (heapWork S).ops ≤ opsB
  peak : S.peak ≤ peakB
  stack : S.stack ≤ stackB
  ancillas : S.ancillas = 0
  calls : S.calls Arity.empty.withCoin.prices ≤ callsB

lemma heapStatic_of_procStatic {R W : Crypto.Lang.Ctx} {S : Stmt Arity.empty.withCoin.qsig R W []}
    {c o pk st ca : ℕ} (hs : ProcStatic S c o pk st ca) (hp : PrimFree S) :
    HeapStatic S c o pk st ca where
  copies := (heapWork_le_of_static hs hp).1
  ops := (heapWork_le_of_static hs hp).2
  peak := hs.peak
  stack := hs.stack
  ancillas := hs.ancillas
  calls := hs.calls

theorem HeapStatic.cost_le {R W : Crypto.Lang.Ctx} {S : Stmt Arity.empty.withCoin.qsig R W []}
    {copiesB opsB peakB stackB callsB : ℕ}
    (h : HeapStatic S copiesB opsB peakB stackB callsB)
    {E : Env} {A : Bounds} (hlit : LitHeapOk E S) (hE : E.Q.length = 0)
    (hA : A.Within memCeil stackB 0) (hpeak : peakB ≤ memCeil) :
    S.cost Arity.empty.withCoin.prices E A ≤ copiesB * 240 + opsB * 30 + callsB := by
  have h1 := cost_le_of_heapWork S (p := Arity.empty.withCoin.prices) h.copies h.ops hlit hE
    (hA.mono h.stack h.ancillas.le) (h.peak.trans hpeak)
  exact h1.trans (Nat.add_le_add_left h.calls _)

private lemma enat_nsmul_coe' (n a : ℕ) : n • (a : ℕ∞) = ((n * a : ℕ) : ℕ∞) := by
  rw [nsmul_eq_mul, Nat.cast_mul]

private lemma enat_coe_max' (a b : ℕ) : max (a : ℕ∞) (b : ℕ∞) = ((max a b : ℕ) : ℕ∞) := by
  rcases le_total a b with h | h
  · simp [max_eq_right h, max_eq_right (Nat.cast_le.mpr h)]
  · simp [max_eq_left h, max_eq_left (Nat.cast_le.mpr h)]

private lemma cond_same' {α : Type} (b : Bool) (x : α) : cond b x x = x := by
  cases b <;> rfl

lemma enat_add_le_of_le {a b : ℕ∞} {m n : ℕ} (ha : a ≤ m) (hb : b ≤ n) :
    a + b ≤ ((m + n : ℕ) : ℕ∞) := by
  rw [Nat.cast_add]; exact add_le_add ha hb

lemma enat_max_le_of_le {a b : ℕ∞} {m n : ℕ} (ha : a ≤ m) (hb : b ≤ n) :
    max a b ≤ ((max m n : ℕ) : ℕ∞) := by
  rw [← enat_coe_max']; exact max_le_max ha hb

lemma enat_nsmul_le_of_le {a : ℕ∞} {k m : ℕ} (ha : a ≤ m) :
    k • a ≤ ((k * m : ℕ) : ℕ∞) := by
  rw [← enat_nsmul_coe']; exact nsmul_le_nsmul_right ha k

lemma le_275_1024 : (275 : ℕ) ≤ 1024 := by decide
lemma le_1024_1024 : (1024 : ℕ) ≤ 1024 := by decide
lemma le_2_1024 : (2 : ℕ) ≤ 1024 := by decide

/-- Helper: `forM` with a constant deterministic step iterates `f` `m` times. -/
lemma forM_const_eq_iterate {α : Type} {m : ℕ} (step : α → Comp Arity.empty.withCoin.qsig α)
    (f : α → α) (hstep : ∀ x, step x = .done (f x)) (x0 : α) :
    forM (fun (_ : Fin m) (x : α) => step x) x0 = .done (Nat.iterate f m x0) := by
  induction m generalizing x0 with
  | zero => simp [forM_zero]
  | succ m ih =>
    rw [forM_succ, hstep x0]
    dsimp only [ITree.bind]
    rw [ih (f x0), Function.iterate_succ_apply]

/-- Helper: `forM` on a bounded invariant predicate `Inv : ℕ → α → Prop` where each step `k`
advances `Inv k x` to `Inv (k + 1) x'`. -/
lemma forM_inv {α : Type} {m : ℕ} (step : α → Comp Arity.empty.withCoin.qsig α)
    (Inv : ℕ → α → Prop)
    (hstep : ∀ k < m, ∀ x, Inv k x → ∃ x', step x = .done x' ∧ Inv (k + 1) x')
    {x0 : α} (h0 : Inv 0 x0) :
    ∃ x', forM (fun (_ : Fin m) (x : α) => step x) x0 = .done x' ∧ Inv m x' := by
  suffices hgen : ∀ (k : ℕ) (hk : k ≤ m) (x : α), Inv (m - k) x →
      ∃ x', forM (fun (_ : Fin k) (y : α) => step y) x = .done x' ∧ Inv m x' by
    simpa only [Nat.sub_self] using hgen m le_rfl x0 (by simpa using h0)
  intro k
  induction k with
  | zero =>
    intro _ x hx
    exact ⟨x, by simp [forM_zero], by simpa using hx⟩
  | succ k ih =>
    intro hk x hx
    obtain ⟨x1, h1, hinv1⟩ := hstep (m - (k + 1)) (by omega) x hx
    have hidx : m - (k + 1) + 1 = m - k := by omega
    rw [hidx] at hinv1
    obtain ⟨x2, h2, hinv2⟩ := ih (by omega) x1 hinv1
    refine ⟨x2, ?_, hinv2⟩
    rw [forM_succ, h1]; exact h2

/-- Helper: nested loop `forM` of `A` outer iterations of `B` inner iterations = `A * B` steps. -/
lemma forM_nested_inv {α : Type} {A B : ℕ} (inner : α → Comp Arity.empty.withCoin.qsig α)
    (Inv : ℕ → α → Prop)
    (hinner : ∀ a < A, ∀ x, Inv (a * B) x → ∃ x', inner x = .done x' ∧ Inv ((a + 1) * B) x')
    {x0 : α} (h0 : Inv 0 x0) :
    ∃ x', forM (fun (_ : Fin A) (x : α) => inner x) x0 = .done x' ∧ Inv (A * B) x' := by
  refine forM_inv inner (fun a x => Inv (a * B) x) hinner (by simpa using h0)

/-- Helper: `nextLeaf m W` invariants on `leafSet m W` (`done = true` strictly increases `lexRank`
and stays in `leafSet m W`; `done = false` resets `u = 0` and `wt = 0`). -/
lemma nextLeaf_props (m W : ℕ) {u : Fin m → ℤ} (hu : u ∈ leafSet m W) :
    let r := nextLeaf m W u (hammingWt u)
    r.1 ∈ leafSet m W ∧ r.2.1 = hammingWt r.1 ∧
    (r.2.2 = true → lexRank u < lexRank r.1) ∧
    (r.2.2 = false → r.1 = (fun _ => 0) ∧ r.2.1 = 0) := by
  have habs_u := (mem_leafSet_abs.1 hu).1
  have hwt_u := (mem_leafSet_abs.1 hu).2
  have hinv : ∀ (t : ℕ) (ht : t ≤ m),
      let r := Fin.foldl t (fun st (j : Fin t) => nextLeafStep m W st ⟨j.1, by omega⟩) (u, hammingWt u, false)
      r.1 ∈ leafSet m W ∧ r.2.1 = hammingWt r.1 ∧
      (r.2.2 = true → lexRank u < lexRank r.1) ∧
      (r.2.2 = false →
        (∀ i : Fin m, m - t ≤ i.1 → r.1 i = 0) ∧
        (∀ i : Fin m, i.1 < m - t → r.1 i = u i)) := by
    intro t ht
    induction t with
    | zero =>
      dsimp only; rw [Fin.foldl_zero]
      exact ⟨hu, rfl, (fun h => nomatch h), (fun _ => ⟨fun i hi => by omega, fun _ _ => rfl⟩)⟩
    | succ t ih =>
      rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      obtain ⟨hmem, hwt, htrue, hfalse⟩ := ih (by omega)
      generalize hprev : Fin.foldl t (fun st (j : Fin t) => nextLeafStep m W st ⟨j.1, by omega⟩) (u, hammingWt u, false) = prev
        at hmem hwt htrue hfalse ⊢
      rcases prev with ⟨u1, wt1, done1⟩
      dsimp only at hmem hwt htrue hfalse ⊢
      unfold nextLeafStep
      set k : Fin m := ⟨m - 1 - t, by omega⟩
      have hk_val : k.1 = m - 1 - t := rfl
      cases done1 with
      | true =>
        simp only [↓reduceIte]
        exact ⟨hmem, hwt, fun _ => htrue rfl, fun h => nomatch h⟩
      | false =>
        obtain ⟨hzero, hpre⟩ := hfalse rfl
        have habs1 := (mem_leafSet_abs.1 hmem).1
        have hwt1_le := (mem_leafSet_abs.1 hmem).2
        have hwt_upd : ∀ (val : ℤ),
            hammingWt (Function.update u1 k val) =
              hammingWt u1 - (if u1 k ≠ 0 then 1 else 0) + (if val ≠ 0 then 1 else 0) := by
          intro val
          unfold hammingWt
          have hk_mem : k ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ k
          have h1 : (Finset.univ.filter fun i => Function.update u1 k val i ≠ 0) =
              (if val ≠ 0 then insert k ((Finset.univ.filter fun i => u1 i ≠ 0).erase k)
               else (Finset.univ.filter fun i => u1 i ≠ 0).erase k) := by
            ext i; by_cases hik : i = k
            · subst hik; split_ifs with hv <;> simp [hv]
            · split_ifs with hv <;> simp [hik]
          rw [h1]
          by_cases hu1k : u1 k ≠ 0
          · have hkin : k ∈ Finset.univ.filter fun i => u1 i ≠ 0 := Finset.mem_filter.2 ⟨hk_mem, hu1k⟩
            have hcer := Finset.card_erase_of_mem hkin
            have hpos : 0 < (Finset.univ.filter fun i => u1 i ≠ 0).card := Finset.card_pos.2 ⟨k, hkin⟩
            split_ifs with hv
            · rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _), hcer]
            · rw [hcer]; simp
          · have hknin : k ∉ Finset.univ.filter fun i => u1 i ≠ 0 := by simp [hu1k]
            rw [Finset.erase_eq_of_notMem hknin]
            split_ifs with hv
            · rw [Finset.card_insert_of_notMem hknin]; simp
            · simp
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hu0 : u1 k = 0
        · simp only [hu0, ↓reduceIte]
          by_cases hlt : wt1 < W
          · simp only [hlt, ↓reduceIte]
            have hwt_new : hammingWt (Function.update u1 k 1) = wt1 + 1 := by
              rw [hwt_upd, hu0, hwt]; simp
            have hmem_new : Function.update u1 k 1 ∈ leafSet m W := by
              rw [mem_leafSet_abs]
              refine ⟨fun i => ?_, by omega⟩
              by_cases hik : i = k
              · subst hik; rw [Function.update_self]; decide
              · rw [Function.update_of_ne hik]; exact habs1 i
            have hrank : lexRank u < lexRank (Function.update u1 k 1) := by
              refine lexRank_strictMono_of_first_diff (k := k) (fun i hi => ?_) ?_
              · rw [Function.update_of_ne (by intro h; subst h; omega)]; exact (hpre i (by omega)).symm
              · rw [Function.update_self, ← hpre k (by omega), hu0]; decide
            exact ⟨hmem_new, hwt_new.symm, (fun _ => hrank), (fun h => nomatch h)⟩
          · simp only [hlt, ↓reduceIte]
            refine ⟨hmem, hwt, (fun h => nomatch h), (fun _ => ⟨fun i hi => ?_, fun i hi => hpre i (by omega)⟩)⟩
            by_cases hik : i = k
            · subst hik; exact hu0
            · exact hzero i (by omega)
        · simp only [hu0, ↓reduceIte]
          by_cases hu1' : u1 k = 1
          · simp only [hu1', ↓reduceIte]
            have hwt_new : hammingWt (Function.update u1 k (-1)) = wt1 := by
              rw [hwt_upd, hu1', hwt]; simp
              have hpos : 0 < hammingWt u1 := by
                unfold hammingWt; exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩
              omega
            have hmem_new : Function.update u1 k (-1) ∈ leafSet m W := by
              rw [mem_leafSet_abs]
              refine ⟨fun i => ?_, by omega⟩
              by_cases hik : i = k
              · subst hik; rw [Function.update_self]; decide
              · rw [Function.update_of_ne hik]; exact habs1 i
            have hrank : lexRank u < lexRank (Function.update u1 k (-1)) := by
              refine lexRank_strictMono_of_first_diff (k := k) (fun i hi => ?_) ?_
              · rw [Function.update_of_ne (by intro h; subst h; omega)]; exact (hpre i (by omega)).symm
              · rw [Function.update_self, ← hpre k (by omega), hu1']; decide
            exact ⟨hmem_new, hwt_new.symm, (fun _ => hrank), (fun h => nomatch h)⟩
          · simp only [hu1', ↓reduceIte]
            have hwt_new : hammingWt (Function.update u1 k 0) = wt1 - 1 := by
              rw [hwt_upd, hwt]; simp [hu0]
            have hmem_new : Function.update u1 k 0 ∈ leafSet m W := by
              rw [mem_leafSet_abs]
              refine ⟨fun i => ?_, by omega⟩
              by_cases hik : i = k
              · subst hik; rw [Function.update_self]; decide
              · rw [Function.update_of_ne hik]; exact habs1 i
            refine ⟨hmem_new, hwt_new.symm, (fun h => nomatch h), (fun _ => ⟨fun i hi => ?_, fun i hi => ?_⟩)⟩
            · by_cases hik : i = k
              · subst hik; rw [Function.update_self]
              · rw [Function.update_of_ne hik]; exact hzero i (by omega)
            · rw [Function.update_of_ne (by intro h; subst h; omega)]; exact hpre i (by omega)
  obtain ⟨hmem, hwt, htrue, hfalse⟩ := hinv m le_rfl
  refine ⟨hmem, hwt, htrue, fun hf => ?_⟩
  have hz : (nextLeaf m W u (hammingWt u)).1 = fun _ => 0 :=
    funext fun i => (hfalse hf).1 i (by omega)
  refine ⟨hz, ?_⟩
  change (Fin.foldl m (fun st (j : Fin m) => nextLeafStep m W st ⟨j.1, by omega⟩) (u, hammingWt u, false)).2.1 = 0
  rw [hwt]
  change hammingWt (nextLeaf m W u (hammingWt u)).1 = 0
  rw [hz]; simp [hammingWt]

/-- Exact characterization of `nextLeaf`'s `done` flag on `leafAt m W t`:
it is `true` iff `t + 1 < (leafSet m W).card`, and when `false` it resets to `(0, 0)`! -/
lemma nextLeaf_ok_eq_decide (m W t : ℕ) (ht : t < (leafSet m W).card) :
    let p := leafAt m W t
    let r := nextLeaf m W p.1 p.2
    r.2.2 = decide (t + 1 < (leafSet m W).card) ∧
    (t + 1 = (leafSet m W).card → r.1 = (fun _ => 0) ∧ r.2.1 = 0) := by
  have hmono : ∀ a b, a < b → b < (leafSet m W).card →
      lexRank (leafAt m W a).1 < lexRank (leafAt m W b).1 := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      have hb_lt : b < (leafSet m W).card := by omega
      obtain ⟨hmem_b, hwt_b⟩ := (leafAt_bij m W).1 b hb_lt
      have hpr := nextLeaf_props m W hmem_b
      rw [← hwt_b] at hpr
      have hdone_b : (nextLeaf m W (leafAt m W b).1 (leafAt m W b).2).2.2 = true := by
        cases hd : (nextLeaf m W (leafAt m W b).1 (leafAt m W b).2).2.2
        · have hz := (hpr.2.2.2 hd).1
          have h0 : (leafAt m W (b + 1)).1 = (leafAt m W 0).1 := hz
          have := (leafAt_bij m W).2.2 (b + 1) hb 0 (by omega) h0
          omega
        · rfl
      have hlt_step : lexRank (leafAt m W b).1 < lexRank (leafAt m W (b + 1)).1 := hpr.2.2.1 hdone_b
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt' | rfl
      · exact lt_trans (ih hlt' hb_lt) hlt_step
      · exact hlt_step
  obtain ⟨hmem_t, hwt_t⟩ := (leafAt_bij m W).1 t ht
  have hpr := nextLeaf_props m W hmem_t
  rw [← hwt_t] at hpr
  dsimp only
  by_cases hnext : t + 1 < (leafSet m W).card
  · simp only [hnext, decide_true]
    refine ⟨?_, fun h => by omega⟩
    cases hd : (nextLeaf m W (leafAt m W t).1 (leafAt m W t).2).2.2
    · have hz := (hpr.2.2.2 hd).1
      have h0 : (leafAt m W (t + 1)).1 = (leafAt m W 0).1 := hz
      have := (leafAt_bij m W).2.2 (t + 1) hnext 0 (by omega) h0
      omega
    · rfl
  · simp only [hnext, decide_false]
    have hfalse : (nextLeaf m W (leafAt m W t).1 (leafAt m W t).2).2.2 = false := by
      cases hd : (nextLeaf m W (leafAt m W t).1 (leafAt m W t).2).2.2
      · rfl
      · have hlt_r := hpr.2.2.1 hd
        obtain ⟨s, hs, hseq⟩ := (leafAt_bij m W).2.1 _ hpr.1
        rw [← hseq] at hlt_r
        rcases lt_or_eq_of_le (show s ≤ t by omega) with hst | rfl
        · have := hmono s t hst ht; omega
        · omega
    exact ⟨hfalse, fun _ => hpr.2.2.2 hfalse⟩

/-- Entry coefficient bound (`|s_ij| ≤ B`) ensuring no 64-bit overflow in `checkCandPrecompProc`. -/
@[expose] def EntryBounded (B : ℕ) (e : MitMEntry) : Prop :=
  ∀ (i : Fin 2) (j : Fin (2 ^ 8)), ((e.1 i).coefficients j).natAbs ≤ B

lemma entryBounded_makeEntry_sOfPair (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    {u0 u1 : Fin 274 → ℤ} (h0 : ∀ j, (u0 j).natAbs ≤ 1) (h1 : ∀ j, (u1 j).natAbs ≤ 1) :
    EntryBounded 1 (makeEntry A (sOfPair u0 u1)) := by
  intro i j
  simp only [makeEntry, sOfPair, sHalfL, sHalfR, Pi.add_apply, map_add]
  fin_cases i
  · simp only [Fin.zero_eta, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
      Negacyclic.coefficients_ofCoefficients, map_zero, Pi.zero_apply, add_zero]
    exact h0 ⟨j.1, by omega⟩
  · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      Negacyclic.coefficients_ofCoefficients, map_zero, Pi.zero_apply, zero_add]
    exact h1 ⟨j.1, by omega⟩

lemma entryBounded_addEntry {B1 B2 : ℕ} {a b : MitMEntry}
    (ha : EntryBounded B1 a) (hb : EntryBounded B2 b) :
    EntryBounded (B1 + B2) (addEntry a b) := by
  intro i j
  simp only [addEntry, Pi.add_apply, map_add]
  have h1 := ha i j; have h2 := hb i j
  have htri := Int.natAbs_add_le ((a.1 i).coefficients j) ((b.1 i).coefficients j)
  omega

lemma entryBounded_buildL1 (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (r1 : Fin 2 → Fin 18 → ZMod 3329) :
    ∀ e ∈ buildL1 A (buildTbl1 A) r1, EntryBounded 1 e := by
  intro e he
  unfold buildL1 at he
  rw [List.mem_map] at he
  obtain ⟨⟨u0, u1⟩, hp, rfl⟩ := he
  have hall := (buildL1Pairs_spec A r1).1 (u0, u1) hp
  have hprod := (Finset.mem_filter.1 hall).1
  have hu0 := (mem_leafSet_abs.1 (Finset.mem_product.1 hprod).1).1
  have hu1 := (mem_leafSet_abs.1 (Finset.mem_product.1 hprod).2).1
  exact entryBounded_makeEntry_sOfPair A hu0 hu1

lemma entryBounded_buildTbl2 (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (L1a : List MitMEntry) (hL : ∀ e ∈ L1a, EntryBounded 1 e) :
    ∀ b2, ∀ e ∈ buildTbl2 A L1a b2, EntryBounded 1 e := by
  have hgen : ∀ (L : List MitMEntry) (t0 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry),
      (∀ e ∈ L, EntryBounded 1 e) → (∀ b e, e ∈ t0 b → EntryBounded 1 e) →
      ∀ b e, e ∈ L.foldl (fun tbl v =>
        Fin.foldl eLeaf32.card (fun tbl' (t : Fin eLeaf32.card) =>
          let e1 := (leafAt 32 12 t.1).1
          let b2 := h2OfEntry v e1
          let cur := tbl' b2
          if cur.length < paramK2 then Function.update tbl' b2 (cur ++ [v]) else tbl') tbl) t0 b →
        EntryBounded 1 e := by
    intro L
    induction L with
    | nil => intro t0 _ ht0 b e he; exact ht0 b e he
    | cons v vs ih =>
      intro t0 hLv ht0
      simp only [List.foldl_cons]
      refine ih _ (fun e he => hLv e (List.mem_cons_of_mem _ he)) ?_
      have hinner : ∀ (m : ℕ) (hm : m ≤ eLeaf32.card),
          ∀ b e, e ∈ Fin.foldl m (fun tbl' (t : Fin m) =>
            let e1 := (leafAt 32 12 t.1).1
            let b2 := h2OfEntry v e1
            let cur := tbl' b2
            if cur.length < paramK2 then Function.update tbl' b2 (cur ++ [v]) else tbl') t0 b →
            EntryBounded 1 e := by
        intro m hm
        induction m with
        | zero => intro b e he; rw [Fin.foldl_zero] at he; exact ht0 b e he
        | succ m ihm =>
          intro b e he
          rw [Fin.foldl_succ_last] at he; dsimp only [Fin.val_castSucc, Fin.val_last] at he
          split_ifs at he with hlt
          · by_cases hbe : b = h2OfEntry v (leafAt 32 12 m).1
            · subst hbe; rw [Function.update_self] at he
              rcases List.mem_append.1 he with h1 | h2
              · exact ihm (by omega) _ e h1
              · rw [List.mem_singleton] at h2; subst h2; exact hLv e List.mem_cons_self
            · rw [Function.update_of_ne hbe] at he; exact ihm (by omega) b e he
          · exact ihm (by omega) b e he
      exact hinner eLeaf32.card le_rfl
  exact hgen L1a (fun _ => []) hL (fun _ _ h => nomatch h)

/-! ### Part 3: Pass 0 (`buildTbl1Proc`) -/

/-- Single step of Pass 0 (`buildTbl1`): if `active[0] != 0`, write `(1, u)` into `tbl1[h1L A u]`
and advance `(u, wt, active)` via `nextLeafProc 274 123`. -/
@[expose] proc buildTbl1StepProc
    (in A_mat : vec (2 * (2 * 256)))
    (var heap : vec HeapSize)
    (var u : vec 274)
    (var wt : vec 1)
    (var active : vec 1)
    using Arity.empty.withCoin.qsig :=
  if active[0] ≠ 0 then
    var h : vec 36
    var off : vec 8
    var buf : vec 275
    evalH1LProc A_mat u h
    addrTbl1Proc h off
    buf[0] := 1
    for x in u, dst in buf[1 ..+ 274] do
      dst := x
    heapStoreStmt 275 le_275_1024 off buf heap
    nextLeafProc 274 123 u wt active

/-- Pass 0 (`buildTbl1Proc`): populates `tbl1` over all `leaf274.card ≤ 2^392 = (2^56)^7` leaves. -/
@[expose] proc buildTbl1Proc
    (in A_mat : vec (2 * (2 * 256)))
    (var heap : vec HeapSize)
    using Arity.empty.withCoin.qsig :=
  var u : vec 274
  var wt : vec 1
  var active : vec 1
  active[0] := 1
  for _ in range (2 ^ 56) do
    for _ in range (2 ^ 56) do
      for _ in range (2 ^ 56) do
        for _ in range (2 ^ 56) do
          for _ in range (2 ^ 56) do
            for _ in range (2 ^ 56) do
              for _ in range (2 ^ 56) do
                buildTbl1StepProc A_mat heap u wt active

/-- Helper: updating `tbl1` at key `h0` with `some u` preserves `Tbl1Models`. -/
private lemma tbl1Models_insert {heap tbl1} (hm : Tbl1Models heap tbl1)
    (h0 : Fin 2 → Fin 18 → ZMod 3329) (u : Fin 274 → ℤ)
    (off : Fin 8 → Crypto.Word) (hoff : natOfWords off = addrTbl1 h0)
    (buf : Fin 275 → Crypto.Word)
    (hbuf0 : buf 0 = 1#64) (hbufu : ∀ j : Fin 274, buf ⟨1 + j.1, by omega⟩ = wordOfInt (u j)) :
    Tbl1Models (heapWriteWords 275 heap off buf) (Function.update tbl1 h0 (some u)) := by
  have hlt459 : addrTbl1 h0 < 2 ^ 459 := by
    have h1 := addrTbl1_end_lt h0
    have h2 : baseL1a < 2 ^ 459 := by rw [baseL1a_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
    omega
  have hmask : mask459 off = addrTbl1 h0 := by rw [mask459_eq_of_lt off (by rw [hoff]; exact hlt459), hoff]
  have hdisj : ∀ k, k ≠ h0 → ∀ {d : ℕ}, d < 512 →
      addrTbl1 k + d < mask459 off ∨ mask459 off + 275 ≤ addrTbl1 k + d := by
    intro k hk d hd
    have hidx_ne : idxTbl1 k ≠ idxTbl1 h0 := fun heq => hk (idxTbl1_inj heq)
    rw [hmask]; unfold addrTbl1; omega
  exact
    { none_flag := fun k hnone => by
        by_cases hk : k = h0
        · subst hk; rw [Function.update_self] at hnone; exact nomatch hnone
        · rw [Function.update_of_ne hk] at hnone
          have hd0 := hdisj k hk (d := 0) (by omega); simp only [Nat.add_zero] at hd0
          rw [heapWriteWords_outside _ _ _ _ hd0]; exact hm.none_flag k hnone
      some_flag := fun k u' hu' => by
        by_cases hk : k = h0
        · subst hk
          have h0' : (⟨addrTbl1 k, addrTbl1_lt_heap0 k⟩ : Fin HeapSize) =
              ⟨mask459 off + (0 : Fin 275).1, by rw [hmask]; exact addrTbl1_lt_heap k 0 (by omega)⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h0', heapWriteWords_inside, hbuf0]
        · rw [Function.update_of_ne hk] at hu'
          have hd0 := hdisj k hk (d := 0) (by omega); simp only [Nat.add_zero] at hd0
          rw [heapWriteWords_outside _ _ _ _ hd0]; exact hm.some_flag k u' hu'
      some_val := fun k u' hu' j => by
        by_cases hk : k = h0
        · subst hk; rw [Function.update_self] at hu'
          have heq : u = u' := Option.some.inj hu'
          subst heq
          have hj' : (⟨addrTbl1 k + (1 + j.1), addrTbl1_lt_heap k (1 + j.1) (by omega)⟩ : Fin HeapSize) =
              ⟨mask459 off + (⟨1 + j.1, by omega⟩ : Fin 275).1,
                by rw [hmask]; exact addrTbl1_lt_heap k (1 + j.1) (by omega)⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hj', heapWriteWords_inside, hbufu j]
        · rw [Function.update_of_ne hk] at hu'
          have hdj := hdisj k hk (d := 1 + j.1) (by omega)
          rw [heapWriteWords_outside _ _ _ _ hdj]; exact hm.some_val k u' hu' j }

/-- Exact single-step denotation of `buildTbl1StepProc` preserving `Tbl1Models` + regions 2..5! -/
theorem den_buildTbl1StepProc
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (heap : Fin HeapSize → Crypto.Word)
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ))
    (L1a L1b : List MitMEntry) (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry) (gen2 : ℕ)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry) (gen3 : ℕ)
    (hT1 : Tbl1Models heap tbl1) (hL1a : L1aModels heap L1a) (hL1b : L1bModels heap L1b)
    (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap tbl3 gen3)
    (u : Fin 274 → ℤ) (hu : ∀ j, (u j).natAbs ≤ 1)
    (wt : ℕ) (hwt : wt = hammingWt u) (hwt_le : wt ≤ 123) (act : Bool) :
    ∃ (heap' : Fin HeapSize → Crypto.Word) (u' : Fin 274 → ℤ) (wt' : ℕ) (act' : Bool),
      ⟦buildTbl1StepProc⟧ (wordsOfMatA A, ())
        (heap, wordsOfLeaf u, (fun _ => BitVec.ofNat 64 wt), (fun _ => if act then 1#64 else 0#64), ()) =
        .done (heap', wordsOfLeaf u', (fun _ => BitVec.ofNat 64 wt'), (fun _ => if act' then 1#64 else 0#64), ()) ∧
      (act = true →
        u' = (nextLeaf 274 123 u wt).1 ∧
        wt' = (nextLeaf 274 123 u wt).2.1 ∧
        act' = (nextLeaf 274 123 u wt).2.2 ∧
        Tbl1Models heap' (Function.update tbl1 (h1L A u) (some u))) ∧
      (act = false →
        u' = u ∧ wt' = wt ∧ act' = false ∧ Tbl1Models heap' tbl1) ∧
      L1aModels heap' L1a ∧ L1bModels heap' L1b ∧ Tbl2Models heap' tbl2 gen2 ∧ Tbl3Models heap' tbl3 gen3 := by
  run_proc [buildTbl1StepProc]
  cases act with
  | false =>
    refine ⟨heap, u, wt, false, ?_, (fun h => nomatch h), (fun _ => ⟨rfl, rfl, rfl, hT1⟩),
      hL1a, hL1b, hT2, hT3⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rfl
  | true =>
    have hH1L := den_evalH1LProc A u hu (fun _ => 0)
    obtain ⟨off1, hAddr, hOffNat⟩ := den_addrTbl1Proc (h1L A u) (fun _ => 0)
    have hNext := den_nextLeafProc 274 123 (by omega) u hu wt hwt hwt_le (fun _ => 1#64)
    set buf : Fin 275 → Crypto.Word :=
      Crypto.Lang.splice 1
        (Function.update (fun _ : Fin 275 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1)
        (wordsOfLeaf u)
    have hbuf0 : buf 0 = 1#64 := by
      unfold buf Crypto.Lang.splice; simp
    have hbufu : ∀ j : Fin 274, buf ⟨1 + j.1, by omega⟩ = wordOfInt (u j) := by
      intro j; unfold buf Crypto.Lang.splice
      simp only [show 1 ≤ 1 + j.1 ∧ 1 + j.1 < 1 + 274 by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      rfl
    have hStore := den_heapStoreStmt 275 le_275_1024 off1 buf heap
    have hmask_end : mask459 off1 + 275 ≤ baseL1a := by
      have hlt459 : addrTbl1 (h1L A u) < 2 ^ 459 := by
        have h1 := addrTbl1_end_lt (h1L A u)
        have h2 : baseL1a < 2 ^ 459 := by rw [baseL1a_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
        omega
      rw [mask459_eq_of_lt off1 (by rw [hOffNat]; exact hlt459), hOffNat]
      have := addrTbl1_end_lt (h1L A u); omega
    refine ⟨heapWriteWords 275 heap off1 buf, (nextLeaf 274 123 u wt).1, (nextLeaf 274 123 u wt).2.1,
      (nextLeaf 274 123 u wt).2.2, ?_,
      (fun _ => ⟨rfl, rfl, rfl, tbl1Models_insert hT1 (h1L A u) u off1 hOffNat buf hbuf0 hbufu⟩),
      (fun h => nomatch h),
      l1aModels_write_outside hL1a off1 buf (Or.inl hmask_end),
      l1bModels_write_outside hL1b off1 buf (Or.inl (hmask_end.trans baseL1a_lt_baseL1b.le)),
      tbl2Models_write_outside hT2 off1 buf (Or.inl (hmask_end.trans (baseL1a_lt_baseL1b.trans baseL1b_lt_baseTbl2).le)),
      tbl3Models_write_lt_baseTbl3 hT3 off1 buf (hmask_end.trans (baseL1a_lt_baseL1b.trans (baseL1b_lt_baseTbl2.trans baseTbl2_lt_baseTbl3)).le)⟩
    rw [ite_eq_left (by decide)]
    rw [itree_bind_done_of_eq hH1L]
    dsimp only
    rw [itree_bind_done_of_eq hAddr]
    dsimp only
    rw [itree_bind_done_of_eq hStore]
    simp only [↓reduceIte]
    rw [hNext]
    simp only [ITree.map]

lemma leafAt_succ_fst (m W k : ℕ) :
    (leafAt m W (k + 1)).1 = (nextLeaf m W (leafAt m W k).1 (leafAt m W k).2).1 := rfl

lemma leafAt_succ_snd (m W k : ℕ) :
    (leafAt m W (k + 1)).2 = (nextLeaf m W (leafAt m W k).1 (leafAt m W k).2).2.1 := rfl

/-- Exact full-pass denotation of `buildTbl1Proc`: populates `Tbl1Models heap' (buildTbl1 A)`
while preserving Regions 2..5! -/
theorem den_buildTbl1Proc
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (heap : Fin HeapSize → Crypto.Word)
    (L1a L1b : List MitMEntry) (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry) (gen2 : ℕ)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry) (gen3 : ℕ)
    (hT1 : Tbl1Models heap (fun _ => none)) (hL1a : L1aModels heap L1a) (hL1b : L1bModels heap L1b)
    (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap tbl3 gen3) :
    ∃ heap' : Fin HeapSize → Crypto.Word,
      ⟦buildTbl1Proc⟧ (wordsOfMatA A, ()) (heap, ()) = .done (heap', ()) ∧
      Tbl1Models heap' (buildTbl1 A) ∧
      L1aModels heap' L1a ∧ L1bModels heap' L1b ∧ Tbl2Models heap' tbl2 gen2 ∧ Tbl3Models heap' tbl3 gen3 := by
  have hcard_le : leaf274.card ≤ 2 ^ 392 := by
    have h := card_leaf274_le_tight
    calc leaf274.card ≤ 5 * 2 ^ 389 := h
      _ ≤ 8 * 2 ^ 389 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ 392 := by ring
  let tblAt : ℕ → (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ) := fun k =>
    Fin.foldl (min k leaf274.card)
      (fun tbl (t : Fin (min k leaf274.card)) =>
        let u := (leafAt 274 123 t.1).1
        Function.update tbl (h1L A u) (some u))
      (fun _ => none)
  -- Inner state tuple (heap, u, wt, active, ()) matching `buildTbl1StepProc` directly!
  let RState := (Fin HeapSize → Crypto.Word) × (Fin 274 → Crypto.Word) × (Fin 1 → Crypto.Word) ×
    (Fin 1 → Crypto.Word) × Unit
  let Inv : ℕ → RState → Prop := fun k st =>
    Tbl1Models st.1 (tblAt k) ∧
    L1aModels st.1 L1a ∧ L1bModels st.1 L1b ∧
    Tbl2Models st.1 tbl2 gen2 ∧ Tbl3Models st.1 tbl3 gen3 ∧
    (k < leaf274.card →
      st.2.1 = wordsOfLeaf (leafAt 274 123 k).1 ∧
      st.2.2.1 = (fun _ => BitVec.ofNat 64 (leafAt 274 123 k).2) ∧
      st.2.2.2.1 = (fun _ => 1#64)) ∧
    (leaf274.card ≤ k →
      st.2.1 = wordsOfLeaf (fun _ => 0) ∧
      st.2.2.1 = (fun _ => 0#64) ∧
      st.2.2.2.1 = (fun _ => 0#64))
  let bodyStep : RState → Comp Arity.empty.withCoin.qsig RState := fun w' =>
    ⟦buildTbl1StepProc⟧ (wordsOfMatA A, ()) (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, ())
  have hstep : ∀ k < 2 ^ 392, ∀ st, Inv k st →
      ∃ st', bodyStep st = .done st' ∧ Inv (k + 1) st' := by
    intro k hk st ⟨h1, h2, h3, h4, h5, hlt_st, hge_st⟩
    rcases st with ⟨hp, uW, wtW, actW, ⟨⟩⟩
    dsimp only at h1 h2 h3 h4 h5 hlt_st hge_st
    by_cases hkl : k < leaf274.card
    · obtain ⟨huW, hwtW, hactW⟩ := hlt_st hkl
      subst huW; subst hwtW; subst hactW
      obtain ⟨hmem_k, hwt_k⟩ := (leafAt_bij 274 123).1 k (by rw [← leaf274]; exact hkl)
      have habs_k := (mem_leafSet_abs.1 hmem_k).1
      have hle_k : (leafAt 274 123 k).2 ≤ 123 := by rw [hwt_k]; exact (mem_leafSet_abs.1 hmem_k).2
      obtain ⟨hp', u', wt', act', hden, ht, _, hL1a', hL1b', hT2', hT3'⟩ :=
        den_buildTbl1StepProc A hp (tblAt k) L1a L1b tbl2 gen2 tbl3 gen3 h1 h2 h3 h4 h5
          (leafAt 274 123 k).1 habs_k (leafAt 274 123 k).2 hwt_k hle_k true
      obtain ⟨hu', hwt', hact', hT1'⟩ := ht rfl
      have hok := nextLeaf_ok_eq_decide 274 123 k (by rw [← leaf274]; exact hkl)
      have htbl_succ : Function.update (tblAt k) (h1L A (leafAt 274 123 k).1) (some (leafAt 274 123 k).1) =
          tblAt (k + 1) := by
        dsimp only [tblAt]
        have hm1 : min (k + 1) leaf274.card = min k leaf274.card + 1 := by omega
        have hm0 : min k leaf274.card = k := by omega
        rw [hm1, Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
        rw [hm0]
      refine ⟨(hp', wordsOfLeaf u', fun _ => BitVec.ofNat 64 wt', fun _ => if act' then 1#64 else 0#64, ()),
        by simpa only [↓reduceIte] using hden, ?_, hL1a', hL1b', hT2', hT3', ?_, ?_⟩
      · rw [← htbl_succ]; exact hT1'
      · intro hkn
        have hact_t : act' = true := by rw [hact', hok.1]; simp [show k + 1 < (leafSet 274 123).card by rw [← leaf274]; exact hkn]
        exact ⟨by rw [hu', leafAt_succ_fst], by rw [hwt', leafAt_succ_snd], by simp [hact_t]⟩
      · intro hge
        have heq : k + 1 = (leafSet 274 123).card := by rw [← leaf274]; omega
        have hact_f : act' = false := by rw [hact', hok.1]; simp [show ¬(k + 1 < (leafSet 274 123).card) by omega]
        obtain ⟨hz1, hz2⟩ := hok.2 heq
        exact ⟨by rw [hu', hz1], by rw [hwt', hz2], by simp [hact_f]⟩
    · obtain ⟨huW, hwtW, hactW⟩ := hge_st (by omega)
      subst huW; subst hwtW; subst hactW
      obtain ⟨hp', u', wt', act', hden, _, hf, hL1a', hL1b', hT2', hT3'⟩ :=
        den_buildTbl1StepProc A hp (tblAt k) L1a L1b tbl2 gen2 tbl3 gen3 h1 h2 h3 h4 h5
          (fun _ => 0) (fun _ => by decide) 0 (by simp [hammingWt]) (by decide) false
      obtain ⟨hu', hwt', hact', hT1'⟩ := hf rfl
      have htbl_eq : tblAt (k + 1) = tblAt k := by
        dsimp only [tblAt]
        have hmin1 : min (k + 1) leaf274.card = leaf274.card := by omega
        have hmin0 : min k leaf274.card = leaf274.card := by omega
        rw [hmin1, hmin0]
      refine ⟨(hp', wordsOfLeaf u', fun _ => BitVec.ofNat 64 wt', fun _ => if act' then 1#64 else 0#64, ()),
        by simpa only [Bool.false_eq_true, ↓reduceIte] using hden, ?_, hL1a', hL1b', hT2', hT3',
        (fun h => by omega), (fun _ => ⟨by rw [hu'], by rw [hwt'], by simp [hact']⟩)⟩
      rw [htbl_eq]; exact hT1'
  have hadd_mul : ∀ a b : ℕ, a * b + b = (a + 1) * b := fun a b => by ring
  have hL1 : ∀ base, base + 2 ^ 56 ≤ 2 ^ 392 → ∀ st, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) x => bodyStep x) st = .done st' ∧ Inv (base + 2 ^ 56) st' := by
    intro base hb st hinv
    exact forM_inv bodyStep (fun k x => Inv (base + k) x)
      (fun k hk x hx => by
        obtain ⟨x', h1, h2⟩ := hstep (base + k) (by omega) x hx
        exact ⟨x', h1, by rwa [Nat.add_assoc] at h2⟩) (by simpa using hinv)
  have hL2 : ∀ base, base + 2 ^ 112 ≤ 2 ^ 392 → ∀ st, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) x => forM (fun (_ : Fin (2 ^ 56)) y => bodyStep y) x) st = .done st' ∧
        Inv (base + 2 ^ 112) st' := by
    intro base hb st hinv
    have h := forM_nested_inv (A := 2 ^ 56) (B := 2 ^ 56)
      (fun x => forM (fun (_ : Fin (2 ^ 56)) y => bodyStep y) x)
      (fun k x => Inv (base + k) x)
      (fun a ha x hx => by
        have ha_le : (a + 1) * 2 ^ 56 ≤ 2 ^ 112 := by
          calc (a + 1) * 2 ^ 56 ≤ 2 ^ 56 * 2 ^ 56 := Nat.mul_le_mul_right _ ha
            _ = 2 ^ 112 := by rw [← pow_add]
        have hba : base + a * 2 ^ 56 + 2 ^ 56 ≤ 2 ^ 392 := by
          rw [Nat.add_assoc, hadd_mul]; exact Nat.le_trans (Nat.add_le_add_left ha_le base) hb
        have := hL1 (base + a * 2 ^ 56) hba x hx
        simpa [Nat.add_mul, Nat.add_assoc] using this) (by simpa using hinv)
    simpa [show (2 ^ 56 : ℕ) * 2 ^ 56 = 2 ^ 112 by rw [← pow_add]] using h
  have hL3 : ∀ base, base + 2 ^ 168 ≤ 2 ^ 392 → ∀ st, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) x =>
        forM (fun (_ : Fin (2 ^ 56)) y => forM (fun (_ : Fin (2 ^ 56)) z => bodyStep z) y) x) st = .done st' ∧
        Inv (base + 2 ^ 168) st' := by
    intro base hb st hinv
    have h := forM_nested_inv (A := 2 ^ 56) (B := 2 ^ 112) _ (fun k x => Inv (base + k) x)
      (fun a ha x hx => by
        have ha_le : (a + 1) * 2 ^ 112 ≤ 2 ^ 168 := by
          calc (a + 1) * 2 ^ 112 ≤ 2 ^ 56 * 2 ^ 112 := Nat.mul_le_mul_right _ ha
            _ = 2 ^ 168 := by rw [← pow_add]
        have hba : base + a * 2 ^ 112 + 2 ^ 112 ≤ 2 ^ 392 := by
          rw [Nat.add_assoc, hadd_mul]; exact Nat.le_trans (Nat.add_le_add_left ha_le base) hb
        have := hL2 (base + a * 2 ^ 112) hba x hx
        simpa [Nat.add_mul, Nat.add_assoc] using this) (by simpa using hinv)
    simpa [show (2 ^ 56 : ℕ) * 2 ^ 112 = 2 ^ 168 by rw [← pow_add]] using h
  have hL4 : ∀ base, base + 2 ^ 224 ≤ 2 ^ 392 → ∀ st, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) x1 => forM (fun (_ : Fin (2 ^ 56)) x2 =>
        forM (fun (_ : Fin (2 ^ 56)) x3 => forM (fun (_ : Fin (2 ^ 56)) x4 => bodyStep x4) x3) x2) x1) st = .done st' ∧
        Inv (base + 2 ^ 224) st' := by
    intro base hb st hinv
    have h := forM_nested_inv (A := 2 ^ 56) (B := 2 ^ 168) _ (fun k x => Inv (base + k) x)
      (fun a ha x hx => by
        have ha_le : (a + 1) * 2 ^ 168 ≤ 2 ^ 224 := by
          calc (a + 1) * 2 ^ 168 ≤ 2 ^ 56 * 2 ^ 168 := Nat.mul_le_mul_right _ ha
            _ = 2 ^ 224 := by rw [← pow_add]
        have hba : base + a * 2 ^ 168 + 2 ^ 168 ≤ 2 ^ 392 := by
          rw [Nat.add_assoc, hadd_mul]; exact Nat.le_trans (Nat.add_le_add_left ha_le base) hb
        have := hL3 (base + a * 2 ^ 168) hba x hx
        simpa [Nat.add_mul, Nat.add_assoc] using this) (by simpa using hinv)
    simpa [show (2 ^ 56 : ℕ) * 2 ^ 168 = 2 ^ 224 by rw [← pow_add]] using h
  have hL5 : ∀ base, base + 2 ^ 280 ≤ 2 ^ 392 → ∀ st, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) x1 => forM (fun (_ : Fin (2 ^ 56)) x2 =>
        forM (fun (_ : Fin (2 ^ 56)) x3 => forM (fun (_ : Fin (2 ^ 56)) x4 =>
          forM (fun (_ : Fin (2 ^ 56)) x5 => bodyStep x5) x4) x3) x2) x1) st = .done st' ∧
        Inv (base + 2 ^ 280) st' := by
    intro base hb st hinv
    have h := forM_nested_inv (A := 2 ^ 56) (B := 2 ^ 224) _ (fun k x => Inv (base + k) x)
      (fun a ha x hx => by
        have ha_le : (a + 1) * 2 ^ 224 ≤ 2 ^ 280 := by
          calc (a + 1) * 2 ^ 224 ≤ 2 ^ 56 * 2 ^ 224 := Nat.mul_le_mul_right _ ha
            _ = 2 ^ 280 := by rw [← pow_add]
        have hba : base + a * 2 ^ 224 + 2 ^ 224 ≤ 2 ^ 392 := by
          rw [Nat.add_assoc, hadd_mul]; exact Nat.le_trans (Nat.add_le_add_left ha_le base) hb
        have := hL4 (base + a * 2 ^ 224) hba x hx
        simpa [Nat.add_mul, Nat.add_assoc] using this) (by simpa using hinv)
    have hpow5 : (2 ^ 56 : ℕ) * 2 ^ 224 = 2 ^ 280 := by rw [← pow_add]
    rw [hpow5] at h; exact h
  have hL6 : ∀ base, base + 2 ^ 336 ≤ 2 ^ 392 → ∀ st, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) x1 => forM (fun (_ : Fin (2 ^ 56)) x2 =>
        forM (fun (_ : Fin (2 ^ 56)) x3 => forM (fun (_ : Fin (2 ^ 56)) x4 =>
          forM (fun (_ : Fin (2 ^ 56)) x5 => forM (fun (_ : Fin (2 ^ 56)) x6 => bodyStep x6) x5) x4) x3) x2) x1) st = .done st' ∧
        Inv (base + 2 ^ 336) st' := by
    intro base hb st hinv
    have h := forM_nested_inv (A := 2 ^ 56) (B := 2 ^ 280) _ (fun k x => Inv (base + k) x)
      (fun a ha x hx => by
        have ha_le : (a + 1) * 2 ^ 280 ≤ 2 ^ 336 := by
          calc (a + 1) * 2 ^ 280 ≤ 2 ^ 56 * 2 ^ 280 := Nat.mul_le_mul_right _ ha
            _ = 2 ^ 336 := by rw [← pow_add]
        have hba : base + a * 2 ^ 280 + 2 ^ 280 ≤ 2 ^ 392 := by
          rw [Nat.add_assoc, hadd_mul]; exact Nat.le_trans (Nat.add_le_add_left ha_le base) hb
        have := hL5 (base + a * 2 ^ 280) hba x hx
        simpa [Nat.add_mul, Nat.add_assoc] using this) (by simpa using hinv)
    have hpow6 : (2 ^ 56 : ℕ) * 2 ^ 280 = 2 ^ 336 := by rw [← pow_add]
    rw [hpow6] at h; exact h
  have hidR : ∀ (w' : RState) (t : Comp Arity.empty.withCoin.qsig RState),
      ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, w'.2.2.2.2)) t = t := by
    intro w' t
    have hfun : (fun x : RState => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, w'.2.2.2.2)) = id := by
      funext ⟨a, b, c, d, ⟨⟩⟩; cases w'.2.2.2.2; rfl
    rw [hfun, ITree.map_id]
  have hR_eta : ∀ (w' : RState), (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, ()) = w' := fun ⟨_,_,_,_,⟨⟩⟩ => rfl
  let OState := (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin 274 → Crypto.Word) ×
    (Fin HeapSize → Crypto.Word) × Unit
  let swapO : OState → RState := fun w' => (w'.2.2.2.1, w'.2.2.1, w'.2.1, w'.1, ())
  have h0 : Inv 0 (swapO (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1,
      fun _ => 0, fun _ => 0, heap, ())) := by
    have hpos : 0 < leaf274.card := by
      have : (fun _ : Fin 274 => (0 : ℤ)) ∈ leaf274 := by rw [leaf274, mem_leafSet_abs]; simp [hammingWt]
      exact Finset.card_pos.2 ⟨_, this⟩
    refine ⟨by simpa only [tblAt, Nat.zero_min, Fin.foldl_zero] using hT1, hL1a, hL1b, hT2, hT3,
      fun _ => ⟨rfl, rfl, funext fun j => by fin_cases j; rfl⟩, fun h => by omega⟩
  have hL7 : ∃ st' : OState,
      forM (fun (_ : Fin (2 ^ 56)) (w' : OState) =>
        ITree.map (fun x => (x.2.2.2.1, x.2.2.1, x.2.1, x.1, w'.2.2.2.2))
          (forM (fun (_ : Fin (2 ^ 56)) (x1 : RState) =>
            forM (fun (_ : Fin (2 ^ 56)) (x2 : RState) =>
              forM (fun (_ : Fin (2 ^ 56)) (x3 : RState) =>
                forM (fun (_ : Fin (2 ^ 56)) (x4 : RState) =>
                  forM (fun (_ : Fin (2 ^ 56)) (x5 : RState) =>
                    forM (fun (_ : Fin (2 ^ 56)) (x6 : RState) => bodyStep x6) x5) x4) x3) x2) x1)
            (swapO w')))
        (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1,
          fun _ => 0, fun _ => 0, heap, ()) = .done st' ∧
      Inv (2 ^ 392) (swapO st') := by
    have h := forM_nested_inv (A := 2 ^ 56) (B := 2 ^ 336)
      (fun w' : OState =>
        ITree.map (fun x => (x.2.2.2.1, x.2.2.1, x.2.1, x.1, w'.2.2.2.2))
          (forM (fun (_ : Fin (2 ^ 56)) (x1 : RState) =>
            forM (fun (_ : Fin (2 ^ 56)) (x2 : RState) =>
              forM (fun (_ : Fin (2 ^ 56)) (x3 : RState) =>
                forM (fun (_ : Fin (2 ^ 56)) (x4 : RState) =>
                  forM (fun (_ : Fin (2 ^ 56)) (x5 : RState) =>
                    forM (fun (_ : Fin (2 ^ 56)) (x6 : RState) => bodyStep x6) x5) x4) x3) x2) x1)
            (swapO w')))
      (fun k w' => Inv k (swapO w'))
      (fun a ha w' hw' => by
        have ha_le : (a + 1) * 2 ^ 336 ≤ 2 ^ 392 := by
          calc (a + 1) * 2 ^ 336 ≤ 2 ^ 56 * 2 ^ 336 := Nat.mul_le_mul_right _ ha
            _ = 2 ^ 392 := by rw [← pow_add]
        have hba : a * 2 ^ 336 + 2 ^ 336 ≤ 2 ^ 392 := by rw [hadd_mul]; exact ha_le
        obtain ⟨r', hr', hinv'⟩ := hL6 (a * 2 ^ 336) hba (swapO w') hw'
        refine ⟨(r'.2.2.2.1, r'.2.2.1, r'.2.1, r'.1, w'.2.2.2.2), ?_, ?_⟩
        · rw [hr']; rfl
        · have hsw : swapO (r'.2.2.2.1, r'.2.2.1, r'.2.1, r'.1, w'.2.2.2.2) = r' := by
            rcases r' with ⟨_,_,_,_,⟨⟩⟩; rfl
          rw [hsw]; simpa [hadd_mul] using hinv')
      h0
    have hpow7 : (2 ^ 56 : ℕ) * 2 ^ 336 = 2 ^ 392 := by rw [← pow_add]
    rw [hpow7] at h; exact h
  run_proc [buildTbl1Proc]
  obtain ⟨st', hloop, hinv'⟩ := hL7
  have hfn_eq :
      (fun (_ : Fin (2 ^ 56)) (w' : OState) =>
        ITree.map (fun x => (x.2.2.2.1, x.2.2.1, x.2.1, x.1, w'.2.2.2.2))
          (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
            ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, w'.2.2.2.2))
              (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, w'.2.2.2.2))
                  (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                    ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, w'.2.2.2.2))
                      (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                        ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, w'.2.2.2.2))
                          (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                            ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, w'.2.2.2.2))
                              (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                                ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, w'.2.2.2.2))
                                  (bodyStep w'))
                                (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, ())))
                            (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, ())))
                        (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, ())))
                    (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, ())))
                (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, ())))
            (w'.2.2.2.1, w'.2.2.1, w'.2.1, w'.1, ()))) =
      (fun (_ : Fin (2 ^ 56)) (w' : OState) =>
        ITree.map (fun x => (x.2.2.2.1, x.2.2.1, x.2.1, x.1, w'.2.2.2.2))
          (forM (fun (_ : Fin (2 ^ 56)) (x1 : RState) =>
            forM (fun (_ : Fin (2 ^ 56)) (x2 : RState) =>
              forM (fun (_ : Fin (2 ^ 56)) (x3 : RState) =>
                forM (fun (_ : Fin (2 ^ 56)) (x4 : RState) =>
                  forM (fun (_ : Fin (2 ^ 56)) (x5 : RState) =>
                    forM (fun (_ : Fin (2 ^ 56)) (x6 : RState) => bodyStep x6) x5) x4) x3) x2) x1)
            (swapO w'))) := by
    funext _ w'
    apply congrArg (ITree.map _)
    apply congrArg (fun f => forM f (swapO w'))
    funext _ x1; rw [hidR, hR_eta]
    apply congrArg (fun f => forM f x1)
    funext _ x2; rw [hidR, hR_eta]
    apply congrArg (fun f => forM f x2)
    funext _ x3; rw [hidR, hR_eta]
    apply congrArg (fun f => forM f x3)
    funext _ x4; rw [hidR, hR_eta]
    apply congrArg (fun f => forM f x4)
    funext _ x5; rw [hidR, hR_eta]
    apply congrArg (fun f => forM f x5)
    funext _ x6; rw [hidR]
  have hloop_eq :
      forM (fun (_ : Fin (2 ^ 56)) (w' : OState) =>
        ITree.map (fun x => (x.2.2.2.1, x.2.2.1, x.2.1, x.1, w'.2.2.2.2))
          (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
            ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, w'.2.2.2.2))
              (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, w'.2.2.2.2))
                  (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                    ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, w'.2.2.2.2))
                      (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                        ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, w'.2.2.2.2))
                          (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                            ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, w'.2.2.2.2))
                              (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                                ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, w'.2.2.2.2))
                                  (bodyStep w'))
                                (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, ())))
                            (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, ())))
                        (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, ())))
                    (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, ())))
                (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, ())))
            (w'.2.2.2.1, w'.2.2.1, w'.2.1, w'.1, ())))
        (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1,
          fun _ => 0, fun _ => 0, heap, ()) = ITree.done st' := by
    rw [hfn_eq]; exact hloop
  have htbl_fin : tblAt (2 ^ 392) = buildTbl1 A := by
    dsimp only [tblAt, buildTbl1]
    have hmin : min (2 ^ 392) leaf274.card = leaf274.card := Nat.min_eq_right hcard_le
    simp only [hmin, Fin.val_cast]
  rcases st' with ⟨a', b', c', hp', ⟨⟩⟩
  refine ⟨hp', ?_, htbl_fin ▸ hinv'.1, hinv'.2.1, hinv'.2.2.1, hinv'.2.2.2.1, hinv'.2.2.2.2.1⟩
  dsimp only [bodyStep] at hloop_eq
  dsimp only [Kind.Val, Shape.Val]
  exact congrArg (ITree.map (fun a : OState => a.2.2.2)) hloop_eq

lemma envW_W {R W : Crypto.Lang.Ctx} {k : Kind} (E : Env) (e : Exp R W k) :
    (e.envW E).W = e.loc E true :: E.W := rfl

private lemma withCounter_w (S : Slots) (E : Env) (c : Arith) : (S.withCounter E c).w = S.w := by
  unfold Slots.withCounter; split_ifs <;> rfl

lemma slot_loc_fixed_mem_lit (d t b : ℕ) :
    Slot.loc d t (.fixed ⟨.mem (.lit b), .lit 0⟩) = .mem (.lit b) := rfl

private lemma heapWork_prim_copies {R W : Crypto.Lang.Ctx} {Q : List Crypto.Lang.Shape}
    (P : Prim Arity.empty.withCoin.qsig R W Q) : (heapWork (Stmt.prim P)).copies = ((0 : ℕ) : ℕ∞) := rfl

private lemma heapWork_prim_ops {R W : Crypto.Lang.Ctx} {Q : List Crypto.Lang.Shape}
    (P : Prim Arity.empty.withCoin.qsig R W Q) : (heapWork (Stmt.prim P)).ops = ((340 : ℕ) : ℕ∞) := rfl

private lemma enat_coe_sup' (a b : ℕ) : (a : ℕ∞) ⊔ (b : ℕ∞) = ((max a b : ℕ) : ℕ∞) :=
  enat_coe_max' a b

lemma litHeapOk_buildTbl1StepProc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E buildTbl1StepProc := by
  unfold buildTbl1StepProc
  simp only [LitHeapOk, true_and, and_true,
    litHeapOk_of_primFree _ primFree_evalH1LProc,
    litHeapOk_of_primFree _ primFree_addrTbl1Proc,
    litHeapOk_of_primFree _ (primFree_nextLeafProc 274 123)]
  refine litHeapOk_heapStoreStmt 275 le_275_1024 _ ?_
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slots, LoopArgs.slotsWith,
    withCounter_w, mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

lemma litHeapOk_buildTbl1Proc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E buildTbl1Proc := by
  unfold buildTbl1Proc
  simp only [LitHeapOk, true_and]
  refine litHeapOk_buildTbl1StepProc _ ?_
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slots, LoopArgs.slotsWith,
    withCounter_w, mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

theorem heapStatic_buildTbl1StepProc :
    HeapStatic buildTbl1StepProc (2 ^ 25) (2 ^ 25) (2 ^ 35) 2048 0 := by
  have h1 := heapStatic_of_procStatic static_evalH1LProc primFree_evalH1LProc
  have h2 := heapStatic_of_procStatic static_addrTbl1Proc primFree_addrTbl1Proc
  have h3 := heapStatic_of_procStatic (static_nextLeafProc 274 123 (by omega) (by omega))
    (primFree_nextLeafProc 274 123)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold buildTbl1StepProc
    simp only [heapStoreStmt, heapWork_prim_copies, heapWork, static, cond_same']
    grw [h1.copies, h2.copies, h3.copies]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_nsmul_coe', enat_coe_max', enat_coe_sup', ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold buildTbl1StepProc
    simp only [heapStoreStmt, heapWork_prim_ops, heapWork, static, cond_same']
    grw [h1.ops, h2.ops, h3.ops]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_nsmul_coe', enat_coe_max', enat_coe_sup', ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold buildTbl1StepProc
    simp only [static]
    have := h1.peak; have := h2.peak; have := h3.peak; omega
  · unfold buildTbl1StepProc
    simp only [static]
    have := h1.stack; have := h2.stack; have := h3.stack; omega
  · unfold buildTbl1StepProc
    simp only [h1.ancillas, h2.ancillas, h3.ancillas, static]
  · unfold buildTbl1StepProc
    simp only [static]

private lemma nest7_pow56_gen {a0 a1 a2 a3 a4 a5 a6 a7 b0 : ℕ}
    (h0 : a0 ≤ 2 ^ 20) (h1 : a1 ≤ 2 ^ 20) (h2 : a2 ≤ 2 ^ 20) (h3 : a3 ≤ 2 ^ 20)
    (h4 : a4 ≤ 2 ^ 20) (h5 : a5 ≤ 2 ^ 20) (h6 : a6 ≤ 2 ^ 20) (h7 : a7 ≤ 2 ^ 20)
    (hb : b0 ≤ 2 ^ 25 + 1000) :
    a0 + (a1 + 2 ^ 56 * (a2 + 2 ^ 56 * (a3 + 2 ^ 56 * (a4 + 2 ^ 56 *
      (a5 + 2 ^ 56 * (a6 + 2 ^ 56 * (a7 + 2 ^ 56 * b0))))))) ≤ 2 ^ 418 := by
  have hstep : ∀ a x, a ≤ 2 ^ 20 → a + 2 ^ 56 * x ≤ 2 ^ 56 * (x + 1) := fun a x ha => by
    have : (2 ^ 20 : ℕ) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by decide)
    rw [Nat.mul_add]; linarith
  have hpow_step : ∀ k x : ℕ, 2 ^ k * (x + 1) + 1 ≤ 2 ^ k * (x + 2) := fun k x => by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [Nat.mul_add, Nat.mul_add]; linarith
  have r1 : a7 + 2 ^ 56 * b0 ≤ 2 ^ 56 * (b0 + 1) := hstep a7 b0 h7
  have r2 : a6 + 2 ^ 56 * (a7 + 2 ^ 56 * b0) ≤ 2 ^ 112 * (b0 + 2) := by
    calc _ ≤ 2 ^ 56 * (2 ^ 56 * (b0 + 1) + 1) := (Nat.add_le_add_left (Nat.mul_le_mul_left _ r1) _).trans (hstep a6 _ h6)
      _ ≤ 2 ^ 56 * (2 ^ 56 * (b0 + 2)) := Nat.mul_le_mul_left _ (hpow_step 56 b0)
      _ = 2 ^ 112 * (b0 + 2) := by rw [← mul_assoc, ← pow_add]
  have r3 : a5 + 2 ^ 56 * (a6 + 2 ^ 56 * (a7 + 2 ^ 56 * b0)) ≤ 2 ^ 168 * (b0 + 3) := by
    calc _ ≤ 2 ^ 56 * (2 ^ 112 * (b0 + 2) + 1) := (Nat.add_le_add_left (Nat.mul_le_mul_left _ r2) _).trans (hstep a5 _ h5)
      _ ≤ 2 ^ 56 * (2 ^ 112 * (b0 + 3)) := Nat.mul_le_mul_left _ (hpow_step 112 (b0 + 1))
      _ = 2 ^ 168 * (b0 + 3) := by rw [← mul_assoc, ← pow_add]
  have r4 : a4 + 2 ^ 56 * (a5 + 2 ^ 56 * (a6 + 2 ^ 56 * (a7 + 2 ^ 56 * b0))) ≤ 2 ^ 224 * (b0 + 4) := by
    calc _ ≤ 2 ^ 56 * (2 ^ 168 * (b0 + 3) + 1) := (Nat.add_le_add_left (Nat.mul_le_mul_left _ r3) _).trans (hstep a4 _ h4)
      _ ≤ 2 ^ 56 * (2 ^ 168 * (b0 + 4)) := Nat.mul_le_mul_left _ (hpow_step 168 (b0 + 2))
      _ = 2 ^ 224 * (b0 + 4) := by rw [← mul_assoc, ← pow_add]
  have r5 : a3 + 2 ^ 56 * (a4 + 2 ^ 56 * (a5 + 2 ^ 56 * (a6 + 2 ^ 56 * (a7 + 2 ^ 56 * b0)))) ≤ 2 ^ 280 * (b0 + 5) := by
    calc _ ≤ 2 ^ 56 * (2 ^ 224 * (b0 + 4) + 1) := (Nat.add_le_add_left (Nat.mul_le_mul_left _ r4) _).trans (hstep a3 _ h3)
      _ ≤ 2 ^ 56 * (2 ^ 224 * (b0 + 5)) := Nat.mul_le_mul_left _ (hpow_step 224 (b0 + 3))
      _ = 2 ^ 280 * (b0 + 5) := by rw [← mul_assoc, ← pow_add]
  have r6 : a2 + 2 ^ 56 * (a3 + 2 ^ 56 * (a4 + 2 ^ 56 * (a5 + 2 ^ 56 * (a6 + 2 ^ 56 * (a7 + 2 ^ 56 * b0))))) ≤ 2 ^ 336 * (b0 + 6) := by
    calc _ ≤ 2 ^ 56 * (2 ^ 280 * (b0 + 5) + 1) := (Nat.add_le_add_left (Nat.mul_le_mul_left _ r5) _).trans (hstep a2 _ h2)
      _ ≤ 2 ^ 56 * (2 ^ 280 * (b0 + 6)) := Nat.mul_le_mul_left _ (hpow_step 280 (b0 + 4))
      _ = 2 ^ 336 * (b0 + 6) := by rw [← mul_assoc, ← pow_add]
  have r7 : a1 + 2 ^ 56 * (a2 + 2 ^ 56 * (a3 + 2 ^ 56 * (a4 + 2 ^ 56 * (a5 + 2 ^ 56 * (a6 + 2 ^ 56 * (a7 + 2 ^ 56 * b0)))))) ≤ 2 ^ 392 * (b0 + 7) := by
    calc _ ≤ 2 ^ 56 * (2 ^ 336 * (b0 + 6) + 1) := (Nat.add_le_add_left (Nat.mul_le_mul_left _ r6) _).trans (hstep a1 _ h1)
      _ ≤ 2 ^ 56 * (2 ^ 336 * (b0 + 7)) := Nat.mul_le_mul_left _ (hpow_step 336 (b0 + 5))
      _ = 2 ^ 392 * (b0 + 7) := by rw [← mul_assoc, ← pow_add]
  have ha0 : a0 ≤ 2 ^ 392 := h0.trans (Nat.pow_le_pow_right (by decide) (by decide))
  calc _ ≤ 2 ^ 392 + 2 ^ 392 * (b0 + 7) := Nat.add_le_add ha0 r7
    _ = 2 ^ 392 * (b0 + 8) := by ring
    _ ≤ 2 ^ 392 * 2 ^ 26 := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ 418 := by rw [← pow_add]

theorem heapStatic_buildTbl1Proc :
    HeapStatic buildTbl1Proc (2 ^ 418) (2 ^ 418) (2 ^ 60) 4096 0 := by
  have hs := heapStatic_buildTbl1StepProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold buildTbl1Proc
    simp only [heapWork, static, cond_same', Nat.cast_zero, zero_add]
    grw [hs.copies]
    simp only [← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact nest7_pow56_gen (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · unfold buildTbl1Proc
    simp only [heapWork, static, cond_same', zero_add]
    grw [hs.ops]
    simp only [← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    have hle : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 r1 r2 r3 r4 r5 r6 r7 b0 : ℕ),
        a0 ≤ 2 ^ 20 → a1 ≤ 2 ^ 20 → a2 ≤ 2 ^ 20 → a3 ≤ 2 ^ 20 → a4 ≤ 2 ^ 20 →
        a5 ≤ 2 ^ 20 → a6 ≤ 2 ^ 20 → a7 ≤ 2 ^ 20 →
        r1 ≤ 2 ^ 20 → r2 ≤ 2 ^ 20 → r3 ≤ 2 ^ 20 → r4 ≤ 2 ^ 20 →
        r5 ≤ 2 ^ 20 → r6 ≤ 2 ^ 20 → r7 ≤ 2 ^ 20 → b0 ≤ 2 ^ 25 + 1000 →
        a0 + (a1 + 2 ^ 56 * (r1 + (a2 + 2 ^ 56 * (r2 + (a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 *
          (r4 + (a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * (r7 + b0)))))))))))))) ≤ 2 ^ 418 := by
      intro a0 a1 a2 a3 a4 a5 a6 a7 r1 r2 r3 r4 r5 r6 r7 b0
        ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hb0
      have h1 : r1 + a2 ≤ 2 ^ 21 := by omega
      have h2 : r2 + a3 ≤ 2 ^ 21 := by omega
      have h3 : r3 + a4 ≤ 2 ^ 21 := by omega
      have h4 : r4 + a5 ≤ 2 ^ 21 := by omega
      have h5 : r5 + a6 ≤ 2 ^ 21 := by omega
      have h6 : r6 + a7 ≤ 2 ^ 21 := by omega
      have h7 : r7 + b0 ≤ 2 ^ 25 + 2 ^ 20 + 1000 := by omega
      have hst : ∀ a x, a ≤ 2 ^ 21 → a + 2 ^ 56 * x ≤ 2 ^ 56 * (x + 1) := fun a x ha => by
        have : (2 ^ 21 : ℕ) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by decide)
        rw [Nat.mul_add]; linarith
      have hp : ∀ k x : ℕ, 2 ^ k * (x + 1) + 1 ≤ 2 ^ k * (x + 2) := fun k x => by
        have := Nat.one_le_pow k 2 (by decide); rw [Nat.mul_add, Nat.mul_add]; linarith
      set B := r7 + b0
      have s1 : r6 + (a7 + 2 ^ 56 * B) ≤ 2 ^ 56 * (B + 1) := by
        rw [← Nat.add_assoc]; exact hst _ _ h6
      have s2 : r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * B))) ≤ 2 ^ 112 * (B + 2) := by
        rw [← Nat.add_assoc]
        calc _ ≤ 2 ^ 56 * (2 ^ 56 * (B + 1) + 1) := (Nat.add_le_add_left (Nat.mul_le_mul_left _ s1) _).trans (hst _ _ h5)
          _ ≤ 2 ^ 56 * (2 ^ 56 * (B + 2)) := Nat.mul_le_mul_left _ (hp 56 B)
          _ = 2 ^ 112 * (B + 2) := by rw [← mul_assoc, ← pow_add]
      have s3 : r4 + (a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * B))))) ≤ 2 ^ 168 * (B + 3) := by
        rw [← Nat.add_assoc]
        calc _ ≤ 2 ^ 56 * (2 ^ 112 * (B + 2) + 1) := (Nat.add_le_add_left (Nat.mul_le_mul_left _ s2) _).trans (hst _ _ h4)
          _ ≤ 2 ^ 56 * (2 ^ 112 * (B + 3)) := Nat.mul_le_mul_left _ (hp 112 (B + 1))
          _ = 2 ^ 168 * (B + 3) := by rw [← mul_assoc, ← pow_add]
      have s4 : r3 + (a4 + 2 ^ 56 * (r4 + (a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * B))))))) ≤ 2 ^ 224 * (B + 4) := by
        rw [← Nat.add_assoc]
        calc _ ≤ 2 ^ 56 * (2 ^ 168 * (B + 3) + 1) := (Nat.add_le_add_left (Nat.mul_le_mul_left _ s3) _).trans (hst _ _ h3)
          _ ≤ 2 ^ 56 * (2 ^ 168 * (B + 4)) := Nat.mul_le_mul_left _ (hp 168 (B + 2))
          _ = 2 ^ 224 * (B + 4) := by rw [← mul_assoc, ← pow_add]
      have s5 : r2 + (a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * (r4 + (a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * B))))))))) ≤ 2 ^ 280 * (B + 5) := by
        rw [← Nat.add_assoc]
        calc _ ≤ 2 ^ 56 * (2 ^ 224 * (B + 4) + 1) := (Nat.add_le_add_left (Nat.mul_le_mul_left _ s4) _).trans (hst _ _ h2)
          _ ≤ 2 ^ 56 * (2 ^ 224 * (B + 5)) := Nat.mul_le_mul_left _ (hp 224 (B + 3))
          _ = 2 ^ 280 * (B + 5) := by rw [← mul_assoc, ← pow_add]
      have s6 : r1 + (a2 + 2 ^ 56 * (r2 + (a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * (r4 + (a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * B))))))))))) ≤ 2 ^ 336 * (B + 6) := by
        rw [← Nat.add_assoc]
        calc _ ≤ 2 ^ 56 * (2 ^ 280 * (B + 5) + 1) := (Nat.add_le_add_left (Nat.mul_le_mul_left _ s5) _).trans (hst _ _ h1)
          _ ≤ 2 ^ 56 * (2 ^ 280 * (B + 6)) := Nat.mul_le_mul_left _ (hp 280 (B + 4))
          _ = 2 ^ 336 * (B + 6) := by rw [← mul_assoc, ← pow_add]
      have s7 : a1 + 2 ^ 56 * (r1 + (a2 + 2 ^ 56 * (r2 + (a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * (r4 + (a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * B)))))))))))) ≤ 2 ^ 392 * (B + 7) := by
        calc _ ≤ 2 ^ 56 * (2 ^ 336 * (B + 6) + 1) := (Nat.add_le_add_left (Nat.mul_le_mul_left _ s6) _).trans (hst _ _ (by omega))
          _ ≤ 2 ^ 56 * (2 ^ 336 * (B + 7)) := Nat.mul_le_mul_left _ (hp 336 (B + 5))
          _ = 2 ^ 392 * (B + 7) := by rw [← mul_assoc, ← pow_add]
      have ha0' : a0 ≤ 2 ^ 392 := ha0.trans (Nat.pow_le_pow_right (by decide) (by decide))
      calc _ ≤ 2 ^ 392 + 2 ^ 392 * (B + 7) := Nat.add_le_add ha0' s7
        _ = 2 ^ 392 * (B + 8) := by ring
        _ ≤ 2 ^ 392 * 2 ^ 26 := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ 418 := by rw [← pow_add]
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact hle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · unfold buildTbl1Proc; simp only [static]; have := hs.peak; omega
  · unfold buildTbl1Proc; simp only [static]; have := hs.stack; omega
  · unfold buildTbl1Proc; simp only [hs.ancillas, static]
  · unfold buildTbl1Proc; simp only [static]

/-! ### Part 3b: Reusable Nested-Loop & Static Arithmetic Combinators -/

lemma forM_nest_step {α : Type} {A B M : ℕ}
    (body : α → Comp Arity.empty.withCoin.qsig α) (Inv : ℕ → α → Prop)
    (hbody : ∀ base, base + B ≤ M → ∀ st, Inv base st →
      ∃ st', body st = .done st' ∧ Inv (base + B) st')
    (base : ℕ) (hb : base + A * B ≤ M) {st0 : α} (h0 : Inv base st0) :
    ∃ st', forM (fun (_ : Fin A) x => body x) st0 = .done st' ∧ Inv (base + A * B) st' := by
  have h := forM_nested_inv (A := A) (B := B) body (fun k x => Inv (base + k) x)
    (fun a ha x hx => by
      have ha_le : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B ha
      have hba : base + a * B + B ≤ M := by
        have hmul : a * B + B = (a + 1) * B := by ring
        rw [Nat.add_assoc, hmul]
        exact Nat.le_trans (Nat.add_le_add_left ha_le base) hb
      obtain ⟨x', h1, h2⟩ := hbody (base + a * B) hba x hx
      refine ⟨x', h1, ?_⟩
      simpa [Nat.add_mul, Nat.add_assoc] using h2)
    (by simpa using h0)
  exact h

lemma loop_pow_bound {k a r x y M : ℕ}
    (ha : a ≤ 2 ^ k) (hr : r ≤ M) (hx : x ≤ y) :
    a + 2 ^ k * (r + x) ≤ 2 ^ k * (y + M + 1) := by
  have h1 : 2 ^ k * (r + x) ≤ 2 ^ k * (y + M) := Nat.mul_le_mul_left _ (by omega)
  have h2 : 2 ^ k * (y + M + 1) = 2 ^ k * (y + M) + 2 ^ k := by ring
  omega

lemma nest_pow_step {k m a r x y M : ℕ}
    (ha : a ≤ 2 ^ k) (hr : r ≤ M) (hx : x ≤ 2 ^ m * y) (hM : M ≤ 2 ^ m) :
    a + 2 ^ k * (r + x) ≤ 2 ^ (k + m) * (y + 2) := by
  have h1 : r + x ≤ 2 ^ m * (y + 1) := by
    have : 2 ^ m * (y + 1) = 2 ^ m * y + 2 ^ m := by ring
    omega
  have h2 : a + 2 ^ k * (r + x) ≤ 2 ^ k * (2 ^ m * (y + 1) + 1) := by
    have hmul := Nat.mul_le_mul_left (2 ^ k) h1
    have hexp : 2 ^ k * (2 ^ m * (y + 1) + 1) = 2 ^ k * (2 ^ m * (y + 1)) + 2 ^ k := by ring
    omega
  have h3 : 2 ^ m * (y + 1) + 1 ≤ 2 ^ m * (y + 2) := by
    have h1m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have : 2 ^ m * (y + 2) = 2 ^ m * (y + 1) + 2 ^ m := by ring
    omega
  calc a + 2 ^ k * (r + x)
      ≤ 2 ^ k * (2 ^ m * (y + 1) + 1) := h2
    _ ≤ 2 ^ k * (2 ^ m * (y + 2)) := Nat.mul_le_mul_left _ h3
    _ = 2 ^ (k + m) * (y + 2) := by rw [← mul_assoc, ← pow_add]

lemma nest7_pow56_any {a0 a1 a2 a3 a4 a5 a6 a7 r1 r2 r3 r4 r5 r6 r7 b0 E M : ℕ}
    (ha0 : a0 ≤ 2 ^ 30) (ha1 : a1 ≤ 2 ^ 30) (ha2 : a2 ≤ 2 ^ 30) (ha3 : a3 ≤ 2 ^ 30)
    (ha4 : a4 ≤ 2 ^ 30) (ha5 : a5 ≤ 2 ^ 30) (ha6 : a6 ≤ 2 ^ 30) (ha7 : a7 ≤ 2 ^ 30)
    (hr1 : r1 ≤ 2 ^ 30) (hr2 : r2 ≤ 2 ^ 30) (hr3 : r3 ≤ 2 ^ 30) (hr4 : r4 ≤ 2 ^ 30)
    (hr5 : r5 ≤ 2 ^ 30) (hr6 : r6 ≤ 2 ^ 30) (hr7 : r7 ≤ 2 ^ 30)
    (hb : b0 + 2 ^ 30 + 16 ≤ 2 ^ E) (hM : 392 + E = M) :
    a0 + (a1 + 2 ^ 56 * (r1 + (a2 + 2 ^ 56 * (r2 + (a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 *
      (r4 + (a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * (r7 + b0)))))))))))))) ≤
      2 ^ M := by
  subst hM
  have hle30_56 : (2 ^ 30 : ℕ) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by decide)
  have h1 : a7 + 2 ^ 56 * (r7 + b0) ≤ 2 ^ 56 * (b0 + 2 ^ 30 + 1) :=
    loop_pow_bound (ha7.trans hle30_56) hr7 le_rfl
  have h2 : a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * (r7 + b0))) ≤ 2 ^ 112 * (b0 + 2 ^ 30 + 3) :=
    nest_pow_step (k := 56) (m := 56) (ha6.trans hle30_56) hr6 h1 hle30_56
  have h3 : a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * (r7 + b0))))) ≤ 2 ^ 168 * (b0 + 2 ^ 30 + 5) :=
    nest_pow_step (k := 56) (m := 112) (ha5.trans hle30_56) hr5 h2 (Nat.pow_le_pow_right (by decide) (by decide))
  have h4 : a4 + 2 ^ 56 * (r4 + (a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * (r7 + b0))))))) ≤ 2 ^ 224 * (b0 + 2 ^ 30 + 7) :=
    nest_pow_step (k := 56) (m := 168) (ha4.trans hle30_56) hr4 h3 (Nat.pow_le_pow_right (by decide) (by decide))
  have h5 : a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * (r4 + (a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * (r7 + b0))))))))) ≤ 2 ^ 280 * (b0 + 2 ^ 30 + 9) :=
    nest_pow_step (k := 56) (m := 224) (ha3.trans hle30_56) hr3 h4 (Nat.pow_le_pow_right (by decide) (by decide))
  have h6 : a2 + 2 ^ 56 * (r2 + (a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * (r4 + (a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * (r7 + b0))))))))))) ≤ 2 ^ 336 * (b0 + 2 ^ 30 + 11) :=
    nest_pow_step (k := 56) (m := 280) (ha2.trans hle30_56) hr2 h5 (Nat.pow_le_pow_right (by decide) (by decide))
  have h7 : a1 + 2 ^ 56 * (r1 + (a2 + 2 ^ 56 * (r2 + (a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * (r4 + (a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * (r7 + b0))))))))))))) ≤ 2 ^ 392 * (b0 + 2 ^ 30 + 13) :=
    nest_pow_step (k := 56) (m := 336) (ha1.trans hle30_56) hr1 h6 (Nat.pow_le_pow_right (by decide) (by decide))
  have ha0' : a0 ≤ 2 ^ 392 := ha0.trans (Nat.pow_le_pow_right (by decide) (by decide))
  calc _ ≤ 2 ^ 392 + 2 ^ 392 * (b0 + 2 ^ 30 + 13) := Nat.add_le_add ha0' h7
    _ = 2 ^ 392 * (b0 + 2 ^ 30 + 14) := by ring
    _ ≤ 2 ^ 392 * 2 ^ E := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ (392 + E) := by rw [← pow_add]

lemma nest7_pow56_copies {a0 a1 a2 a3 a4 a5 a6 a7 b0 E M : ℕ}
    (ha0 : a0 ≤ 2 ^ 30) (ha1 : a1 ≤ 2 ^ 30) (ha2 : a2 ≤ 2 ^ 30) (ha3 : a3 ≤ 2 ^ 30)
    (ha4 : a4 ≤ 2 ^ 30) (ha5 : a5 ≤ 2 ^ 30) (ha6 : a6 ≤ 2 ^ 30) (ha7 : a7 ≤ 2 ^ 30)
    (hb : b0 + 2 ^ 30 + 16 ≤ 2 ^ E) (hM : 392 + E = M) :
    a0 + (a1 + 2 ^ 56 * (a2 + 2 ^ 56 * (a3 + 2 ^ 56 * (a4 + 2 ^ 56 *
      (a5 + 2 ^ 56 * (a6 + 2 ^ 56 * (a7 + 2 ^ 56 * b0))))))) ≤ 2 ^ M := by
  simpa only [zero_add] using
    nest7_pow56_any (r1 := 0) (r2 := 0) (r3 := 0) (r4 := 0) (r5 := 0) (r6 := 0) (r7 := 0)
      ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hb hM

lemma nest7_37_56_any {a0 a1 a2 a3 a4 a5 a6 a7 r1 r2 r3 r4 r5 r6 r7 b0 E M : ℕ}
    (ha0 : a0 ≤ 2 ^ 30) (ha1 : a1 ≤ 2 ^ 30) (ha2 : a2 ≤ 2 ^ 30) (ha3 : a3 ≤ 2 ^ 30)
    (ha4 : a4 ≤ 2 ^ 30) (ha5 : a5 ≤ 2 ^ 30) (ha6 : a6 ≤ 2 ^ 30) (ha7 : a7 ≤ 2 ^ 30)
    (hr1 : r1 ≤ 2 ^ 30) (hr2 : r2 ≤ 2 ^ 30) (hr3 : r3 ≤ 2 ^ 30) (hr4 : r4 ≤ 2 ^ 30)
    (hr5 : r5 ≤ 2 ^ 30) (hr6 : r6 ≤ 2 ^ 30) (hr7 : r7 ≤ 2 ^ 30)
    (hb : b0 + 2 ^ 30 + 16 ≤ 2 ^ E) (hM : 373 + E = M) :
    a0 + (a1 + 2 ^ 37 * (r1 + (a2 + 2 ^ 56 * (r2 + (a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 *
      (r4 + (a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * (r7 + b0)))))))))))))) ≤
      2 ^ M := by
  subst hM
  have hle30_56 : (2 ^ 30 : ℕ) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by decide)
  have hle30_37 : (2 ^ 30 : ℕ) ≤ 2 ^ 37 := Nat.pow_le_pow_right (by decide) (by decide)
  have h1 : a7 + 2 ^ 56 * (r7 + b0) ≤ 2 ^ 56 * (b0 + 2 ^ 30 + 1) :=
    loop_pow_bound (ha7.trans hle30_56) hr7 le_rfl
  have h2 : a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * (r7 + b0))) ≤ 2 ^ 112 * (b0 + 2 ^ 30 + 3) :=
    nest_pow_step (k := 56) (m := 56) (ha6.trans hle30_56) hr6 h1 hle30_56
  have h3 : a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * (r7 + b0))))) ≤ 2 ^ 168 * (b0 + 2 ^ 30 + 5) :=
    nest_pow_step (k := 56) (m := 112) (ha5.trans hle30_56) hr5 h2 (Nat.pow_le_pow_right (by decide) (by decide))
  have h4 : a4 + 2 ^ 56 * (r4 + (a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * (r7 + b0))))))) ≤ 2 ^ 224 * (b0 + 2 ^ 30 + 7) :=
    nest_pow_step (k := 56) (m := 168) (ha4.trans hle30_56) hr4 h3 (Nat.pow_le_pow_right (by decide) (by decide))
  have h5 : a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * (r4 + (a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * (r7 + b0))))))))) ≤ 2 ^ 280 * (b0 + 2 ^ 30 + 9) :=
    nest_pow_step (k := 56) (m := 224) (ha3.trans hle30_56) hr3 h4 (Nat.pow_le_pow_right (by decide) (by decide))
  have h6 : a2 + 2 ^ 56 * (r2 + (a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * (r4 + (a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * (r7 + b0))))))))))) ≤ 2 ^ 336 * (b0 + 2 ^ 30 + 11) :=
    nest_pow_step (k := 56) (m := 280) (ha2.trans hle30_56) hr2 h5 (Nat.pow_le_pow_right (by decide) (by decide))
  have h7 : a1 + 2 ^ 37 * (r1 + (a2 + 2 ^ 56 * (r2 + (a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * (r4 + (a5 + 2 ^ 56 * (r5 + (a6 + 2 ^ 56 * (r6 + (a7 + 2 ^ 56 * (r7 + b0))))))))))))) ≤ 2 ^ 373 * (b0 + 2 ^ 30 + 13) :=
    nest_pow_step (k := 37) (m := 336) (ha1.trans hle30_37) hr1 h6 (Nat.pow_le_pow_right (by decide) (by decide))
  have ha0' : a0 ≤ 2 ^ 373 := ha0.trans (Nat.pow_le_pow_right (by decide) (by decide))
  calc _ ≤ 2 ^ 373 + 2 ^ 373 * (b0 + 2 ^ 30 + 13) := Nat.add_le_add ha0' h7
    _ = 2 ^ 373 * (b0 + 2 ^ 30 + 14) := by ring
    _ ≤ 2 ^ 373 * 2 ^ E := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ (373 + E) := by rw [← pow_add]

lemma nest7_37_56_copies {a0 a1 a2 a3 a4 a5 a6 a7 b0 E M : ℕ}
    (ha0 : a0 ≤ 2 ^ 30) (ha1 : a1 ≤ 2 ^ 30) (ha2 : a2 ≤ 2 ^ 30) (ha3 : a3 ≤ 2 ^ 30)
    (ha4 : a4 ≤ 2 ^ 30) (ha5 : a5 ≤ 2 ^ 30) (ha6 : a6 ≤ 2 ^ 30) (ha7 : a7 ≤ 2 ^ 30)
    (hb : b0 + 2 ^ 30 + 16 ≤ 2 ^ E) (hM : 373 + E = M) :
    a0 + (a1 + 2 ^ 37 * (a2 + 2 ^ 56 * (a3 + 2 ^ 56 * (a4 + 2 ^ 56 *
      (a5 + 2 ^ 56 * (a6 + 2 ^ 56 * (a7 + 2 ^ 56 * b0))))))) ≤ 2 ^ M := by
  simpa only [zero_add] using
    nest7_37_56_any (r1 := 0) (r2 := 0) (r3 := 0) (r4 := 0) (r5 := 0) (r6 := 0) (r7 := 0)
      ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hb hM

/-! ### Part 4: Pass 1 (`buildL1Proc`, parameterized for Region 2 `L1a` and Region 3 `L1b`) -/

/-- Dispatch between `addrL1aProc` (`isB = false`) and `addrL1bProc` (`isB = true`). -/
@[expose] def addrL1Proc (isB : Bool) : Stmt Arity.empty.withCoin.qsig [.vec 8] [.vec 8] [] :=
  if isB then addrL1bProc else addrL1aProc

lemma primFree_addrL1Proc (isB : Bool) : PrimFree (addrL1Proc isB) := by
  cases isB <;> simp [addrL1Proc, primFree_addrL1aProc, primFree_addrL1bProc]

lemma static_addrL1Proc (isB : Bool) :
    ProcStatic (addrL1Proc isB) (2 ^ 14) (2 ^ 15) (2 ^ 34) 256 0 := by
  cases isB
  · exact static_addrL1aProc
  · exact static_addrL1bProc

/-- Single step of Pass 1 (`buildL1`): if `active[0] != 0`, probe `tbl1[r1 - h1R A u1]`;
on hit with `lenOut < paramCap1`, compute `precompAs` and append to Region 2 (`L1a`) or Region 3 (`L1b`). -/
@[expose] proc buildL1StepProc (isB : Bool)
    (in A_mat : vec (2 * (2 * 256)))
    (in r1 : vec 36)
    (var heap : vec HeapSize)
    (var lenOut : vec 8)
    (var u1 : vec 274)
    (var wt : vec 1)
    (var active : vec 1)
    using Arity.empty.withCoin.qsig :=
  if active[0] ≠ 0 then
    var h : vec 36
    var key : vec 36
    var off : vec 8
    var buf : vec 275
    evalH1RProc A_mat u1 h
    subMod3329Proc 36 r1 h key
    addrTbl1Proc key off
    heapLoadStmt 275 le_275_1024 off heap buf
    if buf[0] ≠ 0 then
      var capVec : vec 8
      var ltCap : vec 1
      capVec[5] := 9007199254740992
      vec8LtProc lenOut capVec ltCap
      if ltCap[0] ≠ 0 then
        var entry : vec 1024
        var dstOff : vec 8
        var one : vec 1
        precompAsProc A_mat buf[1 ..+ 274] u1 entry
        addrL1Proc isB lenOut dstOff
        heapStoreStmt 1024 le_1024_1024 dstOff entry heap
        one[0] := 1
        vec8AddWordProc one lenOut
    nextLeafProc 274 123 u1 wt active

/-- Pass 1 (`buildL1Proc isB`): populates Region 2 (`isB = false`) or Region 3 (`isB = true`)
with `buildL1 A tbl1 r1`, returning its length in `lenOut : vec 8`. -/
@[expose] proc buildL1Proc (isB : Bool)
    (in A_mat : vec (2 * (2 * 256)))
    (in r1 : vec 36)
    (var heap : vec HeapSize)
    (var lenOut : vec 8)
    using Arity.empty.withCoin.qsig :=
  var u1 : vec 274
  var wt : vec 1
  var active : vec 1
  for i in range 8 do
    lenOut[i] := 0
  active[0] := 1
  for _ in range (2 ^ 56) do
    for _ in range (2 ^ 56) do
      for _ in range (2 ^ 56) do
        for _ in range (2 ^ 56) do
          for _ in range (2 ^ 56) do
            for _ in range (2 ^ 56) do
              for _ in range (2 ^ 56) do
                buildL1StepProc isB A_mat r1 heap lenOut u1 wt active

private lemma natOfWords_cap1_lit :
    natOfWords (Function.update (fun _ : Fin 8 => (0 : Crypto.Word)) ⟨5, by decide⟩ 9007199254740992) =
      paramCap1 := by
  have heq : Function.update (fun _ : Fin 8 => (0 : Crypto.Word)) ⟨5, by decide⟩ 9007199254740992 =
      wordsCap1 := by
    funext i; fin_cases i <;> decide
  rw [heq]; exact natOfWords_wordsCap1

private lemma l1aModels_append {heap L1a} (hm : L1aModels heap L1a) (e : MitMEntry)
    (hlt : L1a.length < paramCap1)
    (off : Fin 8 → Crypto.Word) (hoff : natOfWords off = addrL1a L1a.length) :
    L1aModels (heapWriteWords 1024 heap off (wordsOfEntry e)) (L1a ++ [e]) := by
  have hlt459 : addrL1a L1a.length < 2 ^ 459 := by
    have h1 := addrL1a_end_lt hlt
    have h2 : baseL1b < 2 ^ 459 := by rw [baseL1b_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
    omega
  have hmask : mask459 off = addrL1a L1a.length := by
    rw [mask459_eq_of_lt off (by rw [hoff]; exact hlt459), hoff]
  refine ⟨by simp; omega, fun i hi j => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hil : i < L1a.length
  · have hlo : addrL1a i + j.1 < addrL1a L1a.length := by
      unfold addrL1a; have := j.2; omega
    have hidx_out : (⟨addrL1a i + j.1, addrL1a_lt_heap (by omega) j.1 j.2⟩ : Fin HeapSize).1 < addrL1a L1a.length ∨
        addrL1a L1a.length + 1024 ≤ (⟨addrL1a i + j.1, addrL1a_lt_heap (by omega) j.1 j.2⟩ : Fin HeapSize).1 :=
      Or.inl hlo
    have hw := heapWriteWords_outside_of_eq heap off (wordsOfEntry e) hmask
      ⟨addrL1a i + j.1, addrL1a_lt_heap (by omega) j.1 j.2⟩ hidx_out
    have hget : (L1a ++ [e])[i] = L1a[i] := List.getElem_append_left hil
    rw [hget]
    exact hw.trans (hm.entry i hil j)
  · have hieq : i = L1a.length := by omega
    subst hieq
    have hget : (L1a ++ [e])[L1a.length] = e := by simp
    rw [hget]
    have hfin : (⟨addrL1a L1a.length + j.1, addrL1a_lt_heap hlt j.1 j.2⟩ : Fin HeapSize) =
        ⟨mask459 off + j.1, by rw [hmask]; exact addrL1a_lt_heap hlt j.1 j.2⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin, heapWriteWords_inside]

private lemma l1bModels_append {heap L1b} (hm : L1bModels heap L1b) (e : MitMEntry)
    (hlt : L1b.length < paramCap1)
    (off : Fin 8 → Crypto.Word) (hoff : natOfWords off = addrL1b L1b.length) :
    L1bModels (heapWriteWords 1024 heap off (wordsOfEntry e)) (L1b ++ [e]) := by
  have hlt459 : addrL1b L1b.length < 2 ^ 459 := by
    have h1 := addrL1b_end_lt hlt
    have h2 : baseTbl2 < 2 ^ 459 := by rw [baseTbl2_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
    omega
  have hmask : mask459 off = addrL1b L1b.length := by
    rw [mask459_eq_of_lt off (by rw [hoff]; exact hlt459), hoff]
  refine ⟨by simp; omega, fun i hi j => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hil : i < L1b.length
  · have hlo : addrL1b i + j.1 < addrL1b L1b.length := by
      unfold addrL1b; have := j.2; omega
    have hidx_out : (⟨addrL1b i + j.1, addrL1b_lt_heap (by omega) j.1 j.2⟩ : Fin HeapSize).1 < addrL1b L1b.length ∨
        addrL1b L1b.length + 1024 ≤ (⟨addrL1b i + j.1, addrL1b_lt_heap (by omega) j.1 j.2⟩ : Fin HeapSize).1 :=
      Or.inl hlo
    have hw := heapWriteWords_outside_of_eq heap off (wordsOfEntry e) hmask
      ⟨addrL1b i + j.1, addrL1b_lt_heap (by omega) j.1 j.2⟩ hidx_out
    have hget : (L1b ++ [e])[i] = L1b[i] := List.getElem_append_left hil
    rw [hget]
    exact hw.trans (hm.entry i hil j)
  · have hieq : i = L1b.length := by omega
    subst hieq
    have hget : (L1b ++ [e])[L1b.length] = e := by simp
    rw [hget]
    have hfin : (⟨addrL1b L1b.length + j.1, addrL1b_lt_heap hlt j.1 j.2⟩ : Fin HeapSize) =
        ⟨mask459 off + j.1, by rw [hmask]; exact addrL1b_lt_heap hlt j.1 j.2⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin, heapWriteWords_inside]

/-- Exact single-step denotation of `buildL1StepProc isB` preserving all 5 heap regions! -/
theorem den_buildL1StepProc (isB : Bool)
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (r1 : Fin 2 → Fin 18 → ZMod 3329)
    (heap : Fin HeapSize → Crypto.Word)
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ))
    (htbl1_abs : ∀ k u0, tbl1 k = some u0 → ∀ j, (u0 j).natAbs ≤ 1)
    (L1a L1b : List MitMEntry) (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry) (gen2 : ℕ)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry) (gen3 : ℕ)
    (hT1 : Tbl1Models heap tbl1) (hL1a : L1aModels heap L1a) (hL1b : L1bModels heap L1b)
    (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap tbl3 gen3)
    (lenW : Fin 8 → Crypto.Word) (hlenW : natOfWords lenW = if isB then L1b.length else L1a.length)
    (u1 : Fin 274 → ℤ) (hu1 : ∀ j, (u1 j).natAbs ≤ 1)
    (wt : ℕ) (hwt : wt = hammingWt u1) (hwt_le : wt ≤ 123) (act : Bool) :
    let curL := if isB then L1b else L1a
    let nextL := if act then
      match tbl1 (r1 - h1R A u1) with
      | none => curL
      | some u0 => if curL.length < paramCap1 then curL ++ [makeEntry A (sOfPair u0 u1)] else curL
      else curL
    ∃ (heap' : Fin HeapSize → Crypto.Word) (lenW' : Fin 8 → Crypto.Word)
      (u1' : Fin 274 → ℤ) (wt' : ℕ) (act' : Bool),
      ⟦buildL1StepProc isB⟧ (wordsOfMatA A, wordsOfHash r1, ())
        (heap, lenW, wordsOfLeaf u1, (fun _ => BitVec.ofNat 64 wt), (fun _ => if act then 1#64 else 0#64), ()) =
        .done (heap', lenW', wordsOfLeaf u1', (fun _ => BitVec.ofNat 64 wt'), (fun _ => if act' then 1#64 else 0#64), ()) ∧
      natOfWords lenW' = nextL.length ∧
      (act = true →
        u1' = (nextLeaf 274 123 u1 wt).1 ∧
        wt' = (nextLeaf 274 123 u1 wt).2.1 ∧
        act' = (nextLeaf 274 123 u1 wt).2.2) ∧
      (act = false → u1' = u1 ∧ wt' = wt ∧ act' = false) ∧
      Tbl1Models heap' tbl1 ∧
      L1aModels heap' (if isB then L1a else nextL) ∧
      L1bModels heap' (if isB then nextL else L1b) ∧
      Tbl2Models heap' tbl2 gen2 ∧ Tbl3Models heap' tbl3 gen3 := by
  intro curL nextL
  run_proc [buildL1StepProc]
  cases act with
  | false =>
    refine ⟨heap, lenW, u1, wt, false, ?_, ?_, (fun h => nomatch h), (fun _ => ⟨rfl, rfl, rfl⟩),
      hT1, ?_, ?_, hT2, hT3⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [nextL, curL, Bool.false_eq_true, ↓reduceIte]; cases isB <;> exact hlenW
    · cases isB <;> simpa [nextL, curL] using hL1a
    · cases isB <;> simpa [nextL, curL] using hL1b
  | true =>
    have hH1R := den_evalH1RProc A u1 hu1 (fun _ => 0)
    have hSub := den_subMod3329Proc_hash r1 (h1R A u1) (fun _ => 0)
    obtain ⟨off1, hAddr1, hOff1Nat⟩ := den_addrTbl1Proc (r1 - h1R A u1) (fun _ => 0)
    have hLoad := den_heapLoadStmt 275 le_275_1024 off1 heap (fun _ => 0)
    have hNext := den_nextLeafProc 274 123 (by omega) u1 hu1 wt hwt hwt_le (fun _ => 1#64)
    have hlt459_1 : addrTbl1 (r1 - h1R A u1) < 2 ^ 459 := by
      have h1 := addrTbl1_end_lt (r1 - h1R A u1)
      have h2 : baseL1a < 2 ^ 459 := by rw [baseL1a_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
      omega
    have hmask1 : mask459 off1 = addrTbl1 (r1 - h1R A u1) := by
      rw [mask459_eq_of_lt off1 (by rw [hOff1Nat]; exact hlt459_1), hOff1Nat]
    cases htb : tbl1 (r1 - h1R A u1) with
    | none =>
      have hbuf0 : heapReadWords 275 le_275_1024 heap off1 0 = 0#64 := by
        unfold heapReadWords
        have hfin : (⟨mask459 off1 + (0 : Fin 275).1, by have := mask459_add_lt off1 le_275_1024; omega⟩ : Fin HeapSize) =
            ⟨addrTbl1 (r1 - h1R A u1), addrTbl1_lt_heap0 _⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]; exact hT1.none_flag _ htb
      refine ⟨heap, lenW, (nextLeaf 274 123 u1 wt).1, (nextLeaf 274 123 u1 wt).2.1,
        (nextLeaf 274 123 u1 wt).2.2, ?_, ?_, (fun _ => ⟨rfl, rfl, rfl⟩), (fun h => nomatch h),
        hT1, ?_, ?_, hT2, hT3⟩
      · rw [ite_eq_left (by decide)]
        rw [itree_bind_done_of_eq hH1R]; dsimp only
        rw [itree_bind_done_of_eq hSub]; dsimp only
        rw [itree_bind_done_of_eq hAddr1]; dsimp only
        rw [itree_bind_done_of_eq hLoad]; dsimp only
        simp only [Fin.mk_zero, hbuf0]
        rw [ite_eq_right (by intro h; exact h rfl)]
        simp only [↓reduceIte]; dsimp only [ITree.bind]; rw [hNext]; simp only [ITree.map]
      · simp only [nextL, curL, ↓reduceIte, htb]; cases isB <;> exact hlenW
      · cases isB <;> simpa [nextL, curL, htb] using hL1a
      · cases isB <;> simpa [nextL, curL, htb] using hL1b
    | some u0 =>
      have hbuf0 : heapReadWords 275 le_275_1024 heap off1 0 = 1#64 := by
        unfold heapReadWords
        have hfin : (⟨mask459 off1 + (0 : Fin 275).1, by have := mask459_add_lt off1 le_275_1024; omega⟩ : Fin HeapSize) =
            ⟨addrTbl1 (r1 - h1R A u1), addrTbl1_lt_heap0 _⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]; exact hT1.some_flag _ u0 htb
      have hbufu : Crypto.Lang.slice 1 274 (by omega) (heapReadWords 275 le_275_1024 heap off1) = wordsOfLeaf u0 := by
        funext j; unfold Crypto.Lang.slice heapReadWords wordsOfLeaf
        have hfin : (⟨mask459 off1 + (1 + j.1), by have := mask459_add_lt off1 le_275_1024; omega⟩ : Fin HeapSize) =
            ⟨addrTbl1 (r1 - h1R A u1) + (1 + j.1), addrTbl1_lt_heap _ (1 + j.1) (by omega)⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin]; exact hT1.some_val _ u0 htb j
      have hLt := den_vec8LtProc lenW
        (Function.update (fun _ : Fin 8 => (0 : Crypto.Word)) ⟨5, by decide⟩ 9007199254740992) (fun _ => 0)
      rw [natOfWords_cap1_lit] at hLt
      by_cases hcap : curL.length < paramCap1
      · have hlen_lt : natOfWords lenW < paramCap1 := by rw [hlenW]; cases isB <;> exact hcap
        have hPre := den_precompAsProc A u0 u1 (htbl1_abs _ u0 htb) hu1 (fun _ => 0)
        obtain ⟨dstOff, hAddrL, hDstNat⟩ : ∃ dstOff,
            ⟦addrL1Proc isB⟧ (lenW, ()) (fun _ => 0, ()) = .done (dstOff, ()) ∧
            natOfWords dstOff = (if isB then addrL1b (natOfWords lenW) else addrL1a (natOfWords lenW)) := by
          cases isB
          · obtain ⟨o, h1, h2⟩ := den_addrL1aProc lenW hlen_lt (fun _ => 0)
            exact ⟨o, h1, h2⟩
          · obtain ⟨o, h1, h2⟩ := den_addrL1bProc lenW hlen_lt (fun _ => 0)
            exact ⟨o, h1, h2⟩
        set e := makeEntry A (sOfPair u0 u1)
        have hStore := den_heapStoreStmt 1024 le_1024_1024 dstOff (wordsOfEntry e) heap
        obtain ⟨lenW', hAdd, hLenW'⟩ := den_vec8AddWordProc
          (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) 0 1) lenW
        have hLenW'_eq : natOfWords lenW' = curL.length + 1 := by
          have h1 : (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) 0 1 0).toNat = 1 := by decide
          rw [hLenW', h1, hlenW]
          have hcur_lt : curL.length + 1 < 2 ^ 512 := by
            have : paramCap1 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
            omega
          cases isB <;> exact Nat.mod_eq_of_lt hcur_lt
        have hnext_eq : nextL = curL ++ [e] := by simp [nextL, htb, hcap, e]
        -- Region preservation for `heapWriteWords 1024 heap dstOff (wordsOfEntry e)`
        have hmask_bounds :
            baseL1a ≤ mask459 dstOff ∧
            mask459 dstOff + 1024 ≤ baseTbl2 ∧
            (isB = false → mask459 dstOff + 1024 ≤ baseL1b) ∧
            (isB = true → baseL1b ≤ mask459 dstOff) := by
          cases isB
          · simp only [Bool.false_eq_true, ↓reduceIte] at hDstNat
            have h1 := addrL1a_end_lt hlen_lt
            have hlt459 : addrL1a (natOfWords lenW) < 2 ^ 459 := by
              have h2 : baseL1b < 2 ^ 459 := by rw [baseL1b_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
              omega
            have hm : mask459 dstOff = addrL1a (natOfWords lenW) := by
              rw [mask459_eq_of_lt dstOff (by rw [hDstNat]; exact hlt459), hDstNat]
            rw [hm]
            refine ⟨by rw [addrL1a]; exact Nat.le_add_right _ _, h1.trans baseL1b_lt_baseTbl2.le,
              fun _ => h1, fun h => nomatch h⟩
          · simp only [↓reduceIte] at hDstNat
            have h1 := addrL1b_end_lt hlen_lt
            have hlt459 : addrL1b (natOfWords lenW) < 2 ^ 459 := by
              have h2 : baseTbl2 < 2 ^ 459 := by rw [baseTbl2_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
              omega
            have hm : mask459 dstOff = addrL1b (natOfWords lenW) := by
              rw [mask459_eq_of_lt dstOff (by rw [hDstNat]; exact hlt459), hDstNat]
            rw [hm]
            have hlo : baseL1b ≤ addrL1b (natOfWords lenW) := by rw [addrL1b]; exact Nat.le_add_right _ _
            refine ⟨baseL1a_lt_baseL1b.le.trans hlo, h1, (fun h => nomatch h), (fun _ => hlo)⟩
        refine ⟨heapWriteWords 1024 heap dstOff (wordsOfEntry e), lenW',
          (nextLeaf 274 123 u1 wt).1, (nextLeaf 274 123 u1 wt).2.1, (nextLeaf 274 123 u1 wt).2.2,
          ?_, by rw [hnext_eq, List.length_append, List.length_singleton, hLenW'_eq],
          (fun _ => ⟨rfl, rfl, rfl⟩), (fun h => nomatch h),
          tbl1Models_write_ge_baseL1a hT1 dstOff _ hmask_bounds.1,
          ?_, ?_,
          tbl2Models_write_outside hT2 dstOff _ (Or.inl hmask_bounds.2.1),
          tbl3Models_write_lt_baseTbl3 hT3 dstOff _ (hmask_bounds.2.1.trans baseTbl2_lt_baseTbl3.le)⟩
        · rw [ite_eq_left (by decide)]
          rw [itree_bind_done_of_eq hH1R]; dsimp only
          rw [itree_bind_done_of_eq hSub]; dsimp only
          rw [itree_bind_done_of_eq hAddr1]; dsimp only
          rw [itree_bind_done_of_eq hLoad]; dsimp only
          simp only [Fin.mk_zero, hbuf0]
          rw [ite_eq_left (by decide)]
          rw [itree_bind_done_of_eq hLt]; dsimp only
          rw [ite_eq_left (by simp [hlen_lt])]
          rw [hbufu, itree_bind_done_of_eq hPre]; dsimp only
          rw [itree_bind_done_of_eq hAddrL]; dsimp only
          rw [itree_bind_done_of_eq hStore]; dsimp only
          rw [itree_map_done_of_eq hAdd]; dsimp only [ITree.map, ITree.bind]; simp only [↓reduceIte]
          rw [hNext]; simp only [ITree.map]
        · cases isB
          · simp only [Bool.false_eq_true, ↓reduceIte] at hDstNat hlenW curL ⊢
            rw [hnext_eq]; exact l1aModels_append hL1a e hcap dstOff (by rw [hDstNat, hlenW])
          · exact l1aModels_write_outside hL1a dstOff _ (Or.inr (hmask_bounds.2.2.2 rfl))
        · cases isB
          · exact l1bModels_write_outside hL1b dstOff _ (Or.inl (hmask_bounds.2.2.1 rfl))
          · simp only [↓reduceIte] at hDstNat hlenW curL ⊢
            rw [hnext_eq]; exact l1bModels_append hL1b e hcap dstOff (by rw [hDstNat, hlenW])
      · have hlen_ge : ¬(natOfWords lenW < paramCap1) := by rw [hlenW]; cases isB <;> exact hcap
        refine ⟨heap, lenW, (nextLeaf 274 123 u1 wt).1, (nextLeaf 274 123 u1 wt).2.1,
          (nextLeaf 274 123 u1 wt).2.2, ?_, ?_, (fun _ => ⟨rfl, rfl, rfl⟩), (fun h => nomatch h),
          hT1, ?_, ?_, hT2, hT3⟩
        · rw [ite_eq_left (by decide)]
          rw [itree_bind_done_of_eq hH1R]; dsimp only
          rw [itree_bind_done_of_eq hSub]; dsimp only
          rw [itree_bind_done_of_eq hAddr1]; dsimp only
          rw [itree_bind_done_of_eq hLoad]; dsimp only
          simp only [Fin.mk_zero, hbuf0]
          rw [ite_eq_left (by decide)]
          rw [itree_bind_done_of_eq hLt]; dsimp only
          rw [ite_eq_right (by simp [hlen_ge])]
          simp only [↓reduceIte]; dsimp only [ITree.map, ITree.bind]; rw [hNext]; simp only [ITree.map]
        · simp only [nextL, curL, ↓reduceIte, htb, hcap]; cases isB <;> exact hlenW
        · cases isB
          · simp only [curL, Bool.false_eq_true, ↓reduceIte] at hcap
            simpa only [nextL, curL, Bool.false_eq_true, ↓reduceIte, htb, hcap] using hL1a
          · simpa only [↓reduceIte] using hL1a
        · cases isB
          · simpa only [Bool.false_eq_true, ↓reduceIte] using hL1b
          · simp only [curL, ↓reduceIte] at hcap
            simpa only [nextL, curL, ↓reduceIte, htb, hcap] using hL1b

/-- Exact full-pass denotation of `buildL1Proc isB`: populates `L1a` (`isB = false`) or `L1b`
(`isB = true`) with `buildL1 A tbl1 r1` while preserving all other 4 regions! -/
theorem den_buildL1Proc (isB : Bool)
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (r1 : Fin 2 → Fin 18 → ZMod 3329)
    (heap : Fin HeapSize → Crypto.Word) (len0 : Fin 8 → Crypto.Word)
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ))
    (htbl1_abs : ∀ k u0, tbl1 k = some u0 → ∀ j, (u0 j).natAbs ≤ 1)
    (L1a L1b : List MitMEntry) (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry) (gen2 : ℕ)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry) (gen3 : ℕ)
    (hT1 : Tbl1Models heap tbl1) (hL1a : L1aModels heap L1a) (hL1b : L1bModels heap L1b)
    (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap tbl3 gen3) :
    ∃ (heap' : Fin HeapSize → Crypto.Word) (lenW' : Fin 8 → Crypto.Word),
      ⟦buildL1Proc isB⟧ (wordsOfMatA A, wordsOfHash r1, ()) (heap, len0, ()) = .done (heap', lenW', ()) ∧
      natOfWords lenW' = (buildL1 A tbl1 r1).length ∧
      Tbl1Models heap' tbl1 ∧
      L1aModels heap' (if isB then L1a else buildL1 A tbl1 r1) ∧
      L1bModels heap' (if isB then buildL1 A tbl1 r1 else L1b) ∧
      Tbl2Models heap' tbl2 gen2 ∧ Tbl3Models heap' tbl3 gen3 := by
  have hcard_le : leaf274.card ≤ 2 ^ 392 := by
    calc leaf274.card ≤ 5 * 2 ^ 389 := card_leaf274_le_tight
      _ ≤ 8 * 2 ^ 389 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ 392 := by ring
  let listAt : ℕ → List MitMEntry := fun k =>
    (Fin.foldl (min k leaf274.card)
      (fun acc (t : Fin (min k leaf274.card)) =>
        let u1 := (leafAt 274 123 t.1).1
        match tbl1 (r1 - h1R A u1) with
        | none => acc
        | some u0 => if acc.length < paramCap1 then acc ++ [(u0, u1)] else acc)
      []).map fun p => makeEntry A (sOfPair p.1 p.2)
  let RState := (Fin HeapSize → Crypto.Word) × (Fin 8 → Crypto.Word) ×
    (Fin 274 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit
  let Inv : ℕ → RState → Prop := fun k st =>
    Tbl1Models st.1 tbl1 ∧
    L1aModels st.1 (if isB then L1a else listAt k) ∧
    L1bModels st.1 (if isB then listAt k else L1b) ∧
    Tbl2Models st.1 tbl2 gen2 ∧ Tbl3Models st.1 tbl3 gen3 ∧
    natOfWords st.2.1 = (listAt k).length ∧
    (k < leaf274.card →
      st.2.2.1 = wordsOfLeaf (leafAt 274 123 k).1 ∧
      st.2.2.2.1 = (fun _ => BitVec.ofNat 64 (leafAt 274 123 k).2) ∧
      st.2.2.2.2.1 = (fun _ => 1#64)) ∧
    (leaf274.card ≤ k →
      st.2.2.1 = wordsOfLeaf (fun _ => 0) ∧
      st.2.2.2.1 = (fun _ => 0#64) ∧
      st.2.2.2.2.1 = (fun _ => 0#64))
  let bodyStep : RState → Comp Arity.empty.withCoin.qsig RState := fun w' =>
    ⟦buildL1StepProc isB⟧ (wordsOfMatA A, wordsOfHash r1, ())
      (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, ())
  have hstep : ∀ k < 2 ^ 392, ∀ st, Inv k st →
      ∃ st', bodyStep st = .done st' ∧ Inv (k + 1) st' := by
    intro k hk st ⟨h1, h2, h3, h4, h5, hlen, hlt_st, hge_st⟩
    rcases st with ⟨hp, lenW, uW, wtW, actW, ⟨⟩⟩
    dsimp only at h1 h2 h3 h4 h5 hlen hlt_st hge_st
    have hlen_cur : natOfWords lenW = if isB then (if isB then listAt k else L1b).length else (if isB then L1a else listAt k).length := by
      cases isB <;> simpa using hlen
    by_cases hkl : k < leaf274.card
    · obtain ⟨huW, hwtW, hactW⟩ := hlt_st hkl
      subst huW; subst hwtW; subst hactW
      obtain ⟨hmem_k, hwt_k⟩ := (leafAt_bij 274 123).1 k (by rw [← leaf274]; exact hkl)
      have habs_k := (mem_leafSet_abs.1 hmem_k).1
      have hle_k : (leafAt 274 123 k).2 ≤ 123 := by rw [hwt_k]; exact (mem_leafSet_abs.1 hmem_k).2
      obtain ⟨hp', lenW', u1', wt', act', hden, hlen', ht, _, hT1', hL1a', hL1b', hT2', hT3'⟩ :=
        den_buildL1StepProc isB A r1 hp tbl1 htbl1_abs
          (if isB then L1a else listAt k) (if isB then listAt k else L1b) tbl2 gen2 tbl3 gen3
          h1 h2 h3 h4 h5 lenW hlen_cur (leafAt 274 123 k).1 habs_k (leafAt 274 123 k).2 hwt_k hle_k true
      obtain ⟨hu', hwt', hact'⟩ := ht rfl
      have hok := nextLeaf_ok_eq_decide 274 123 k (by rw [← leaf274]; exact hkl)
      have hlist_succ :
          (match tbl1 (r1 - h1R A (leafAt 274 123 k).1) with
            | none => listAt k
            | some u0 => if (listAt k).length < paramCap1 then listAt k ++ [makeEntry A (sOfPair u0 (leafAt 274 123 k).1)] else listAt k) =
          listAt (k + 1) := by
        dsimp only [listAt]
        have hm1 : min (k + 1) leaf274.card = k + 1 := by omega
        have hm0 : min k leaf274.card = k := by omega
        simp only [hm1, hm0, Fin.foldl_succ_last, Fin.val_castSucc, Fin.val_last, Fin.val_cast]
        cases htb : tbl1 (r1 - h1R A (leafAt 274 123 k).1) with
        | none => rfl
        | some u0 =>
          simp only [List.length_map]
          split_ifs <;> simp
      have hnext_eq :
          (if true = true then
            match tbl1 (r1 - h1R A (leafAt 274 123 k).1) with
            | none => if isB = true then (if isB = true then listAt k else L1b) else if isB = true then L1a else listAt k
            | some u0 =>
                if (if isB = true then (if isB = true then listAt k else L1b) else if isB = true then L1a else listAt k).length < paramCap1 then
                  (if isB = true then (if isB = true then listAt k else L1b) else if isB = true then L1a else listAt k) ++
                    [makeEntry A (sOfPair u0 (leafAt 274 123 k).1)]
                else if isB = true then (if isB = true then listAt k else L1b) else if isB = true then L1a else listAt k
          else if isB = true then (if isB = true then listAt k else L1b) else if isB = true then L1a else listAt k) =
          listAt (k + 1) := by
        cases isB <;> simpa only [↓reduceIte, Bool.false_eq_true] using hlist_succ
      rw [hnext_eq] at hlen' hL1a' hL1b'
      refine ⟨(hp', lenW', wordsOfLeaf u1', fun _ => BitVec.ofNat 64 wt', fun _ => if act' then 1#64 else 0#64, ()),
        by simpa only [↓reduceIte] using hden, hT1',
        by cases isB <;> simpa using hL1a', by cases isB <;> simpa using hL1b',
        hT2', hT3', hlen', ?_, ?_⟩
      · intro hkn
        have hact_t : act' = true := by rw [hact', hok.1]; simp [show k + 1 < (leafSet 274 123).card by rw [← leaf274]; exact hkn]
        exact ⟨by rw [hu', leafAt_succ_fst], by rw [hwt', leafAt_succ_snd], by simp [hact_t]⟩
      · intro hge
        have heq : k + 1 = (leafSet 274 123).card := by rw [← leaf274]; omega
        have hact_f : act' = false := by rw [hact', hok.1]; simp [show ¬(k + 1 < (leafSet 274 123).card) by omega]
        obtain ⟨hz1, hz2⟩ := hok.2 heq
        exact ⟨by rw [hu', hz1], by rw [hwt', hz2], by simp [hact_f]⟩
    · obtain ⟨huW, hwtW, hactW⟩ := hge_st (by omega)
      subst huW; subst hwtW; subst hactW
      obtain ⟨hp', lenW', u1', wt', act', hden, hlen', _, hf, hT1', hL1a', hL1b', hT2', hT3'⟩ :=
        den_buildL1StepProc isB A r1 hp tbl1 htbl1_abs
          (if isB then L1a else listAt k) (if isB then listAt k else L1b) tbl2 gen2 tbl3 gen3
          h1 h2 h3 h4 h5 lenW hlen_cur (fun _ => 0) (fun _ => by decide) 0 (by simp [hammingWt]) (by decide) false
      obtain ⟨hu', hwt', hact'⟩ := hf rfl
      have hlist_eq : listAt (k + 1) = listAt k := by
        dsimp only [listAt]
        have hm1 : min (k + 1) leaf274.card = leaf274.card := by omega
        have hm0 : min k leaf274.card = leaf274.card := by omega
        simp only [hm1, hm0, Fin.val_cast]
      refine ⟨(hp', lenW', wordsOfLeaf u1', fun _ => BitVec.ofNat 64 wt', fun _ => if act' then 1#64 else 0#64, ()),
        by simpa only [Bool.false_eq_true, ↓reduceIte] using hden, hT1',
        by rw [hlist_eq]; cases isB <;> simpa using hL1a', by rw [hlist_eq]; cases isB <;> simpa using hL1b',
        hT2', hT3', by rw [hlist_eq]; cases isB <;> simpa using hlen',
        (fun h => by omega), (fun _ => ⟨by rw [hu'], by rw [hwt'], by simp [hact']⟩)⟩
  have hL1 : ∀ base, base + 2 ^ 56 ≤ 2 ^ 392 → ∀ st, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) x => bodyStep x) st = .done st' ∧ Inv (base + 2 ^ 56) st' :=
    fun base hb st hinv => forM_inv bodyStep (fun k x => Inv (base + k) x)
      (fun k hk x hx => by obtain ⟨x', h1, h2⟩ := hstep (base + k) (by omega) x hx; exact ⟨x', h1, by rwa [Nat.add_assoc] at h2⟩)
      (by simpa using hinv)
  have hL2 : ∀ base, base + 2 ^ 112 ≤ 2 ^ 392 → ∀ st, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) x => forM (fun (_ : Fin (2 ^ 56)) y => bodyStep y) x) st = .done st' ∧ Inv (base + 2 ^ 112) st' :=
    fun base hb st hinv => by
      have h := forM_nest_step (A := 2 ^ 56) (B := 2 ^ 56) (M := 2 ^ 392) _ Inv hL1 base
        (by rwa [show (2 ^ 56 : ℕ) * 2 ^ 56 = 2 ^ 112 by rw [← pow_add]]) hinv
      rwa [show (2 ^ 56 : ℕ) * 2 ^ 56 = 2 ^ 112 by rw [← pow_add]] at h
  have hL3 : ∀ base, base + 2 ^ 168 ≤ 2 ^ 392 → ∀ st, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) x1 => forM (fun (_ : Fin (2 ^ 56)) x2 => forM (fun (_ : Fin (2 ^ 56)) x3 => bodyStep x3) x2) x1) st = .done st' ∧ Inv (base + 2 ^ 168) st' :=
    fun base hb st hinv => by
      have h := forM_nest_step (A := 2 ^ 56) (B := 2 ^ 112) (M := 2 ^ 392) _ Inv hL2 base
        (by rwa [show (2 ^ 56 : ℕ) * 2 ^ 112 = 2 ^ 168 by rw [← pow_add]]) hinv
      rwa [show (2 ^ 56 : ℕ) * 2 ^ 112 = 2 ^ 168 by rw [← pow_add]] at h
  have hL4 : ∀ base, base + 2 ^ 224 ≤ 2 ^ 392 → ∀ st, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) x1 => forM (fun (_ : Fin (2 ^ 56)) x2 => forM (fun (_ : Fin (2 ^ 56)) x3 => forM (fun (_ : Fin (2 ^ 56)) x4 => bodyStep x4) x3) x2) x1) st = .done st' ∧ Inv (base + 2 ^ 224) st' :=
    fun base hb st hinv => by
      have h := forM_nest_step (A := 2 ^ 56) (B := 2 ^ 168) (M := 2 ^ 392) _ Inv hL3 base
        (by rwa [show (2 ^ 56 : ℕ) * 2 ^ 168 = 2 ^ 224 by rw [← pow_add]]) hinv
      rwa [show (2 ^ 56 : ℕ) * 2 ^ 168 = 2 ^ 224 by rw [← pow_add]] at h
  have hL5 : ∀ base, base + 2 ^ 280 ≤ 2 ^ 392 → ∀ st, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) x1 => forM (fun (_ : Fin (2 ^ 56)) x2 => forM (fun (_ : Fin (2 ^ 56)) x3 => forM (fun (_ : Fin (2 ^ 56)) x4 => forM (fun (_ : Fin (2 ^ 56)) x5 => bodyStep x5) x4) x3) x2) x1) st = .done st' ∧ Inv (base + 2 ^ 280) st' :=
    fun base hb st hinv => by
      have hp : (2 ^ 56 : ℕ) * 2 ^ 224 = 2 ^ 280 := by rw [← pow_add]
      have h := forM_nest_step (A := 2 ^ 56) (B := 2 ^ 224) (M := 2 ^ 392) _ Inv hL4 base (by rw [hp]; exact hb) hinv
      rw [hp] at h; exact h
  have hL6 : ∀ base, base + 2 ^ 336 ≤ 2 ^ 392 → ∀ st, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) x1 => forM (fun (_ : Fin (2 ^ 56)) x2 => forM (fun (_ : Fin (2 ^ 56)) x3 => forM (fun (_ : Fin (2 ^ 56)) x4 => forM (fun (_ : Fin (2 ^ 56)) x5 => forM (fun (_ : Fin (2 ^ 56)) x6 => bodyStep x6) x5) x4) x3) x2) x1) st = .done st' ∧ Inv (base + 2 ^ 336) st' :=
    fun base hb st hinv => by
      have hp : (2 ^ 56 : ℕ) * 2 ^ 280 = 2 ^ 336 := by rw [← pow_add]
      have h := forM_nest_step (A := 2 ^ 56) (B := 2 ^ 280) (M := 2 ^ 392) _ Inv hL5 base (by rw [hp]; exact hb) hinv
      rw [hp] at h; exact h
  let OState := (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin 274 → Crypto.Word) ×
    (Fin HeapSize → Crypto.Word) × (Fin 8 → Crypto.Word) × Unit
  let swapO : OState → RState := fun w' => (w'.2.2.2.1, w'.2.2.2.2.1, w'.2.2.1, w'.2.1, w'.1, ())
  have hidR : ∀ (w' : RState) (t : Comp Arity.empty.withCoin.qsig RState),
      ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w'.2.2.2.2.2)) t = t := by
    intro w' t
    have hfun : (fun x : RState => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w'.2.2.2.2.2)) = id := by
      funext ⟨a, b, c, d, e, ⟨⟩⟩; cases w'.2.2.2.2.2; rfl
    rw [hfun, ITree.map_id]
  have hR_eta : ∀ (w' : RState), (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, ()) = w' := fun ⟨_,_,_,_,_,⟨⟩⟩ => rfl
  have hzero8 : (Fin.foldl 8 (fun (w : Fin 8 → Crypto.Word) (i : Fin 8) => Function.update w i 0) len0) = fun _ => 0#64 := by
    have hsub : ∀ (m : ℕ) (hm : m ≤ 8) (i : Fin 8), i.1 < m →
        Fin.foldl m (fun (w : Fin 8 → Crypto.Word) (j : Fin m) => Function.update w ⟨j.1, by omega⟩ 0) len0 i = 0#64 := by
      intro m hm
      induction m with
      | zero => intro _ hi; omega
      | succ m ih =>
        intro i hi
        rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
        by_cases him : i = ⟨m, by omega⟩
        · rw [him, Function.update_self]; rfl
        · rw [Function.update_of_ne him]; exact ih (by omega) i (by have := Fin.ext_iff.not.mp him; dsimp at this; omega)
    funext i; exact hsub 8 le_rfl i i.2
  have h0 : Inv 0 (swapO (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1,
      fun _ => 0, fun _ => 0, heap, fun _ => 0#64, ())) := by
    have hpos : 0 < leaf274.card := by
      have : (fun _ : Fin 274 => (0 : ℤ)) ∈ leaf274 := by rw [leaf274, mem_leafSet_abs]; simp [hammingWt]
      exact Finset.card_pos.2 ⟨_, this⟩
    have hlist0 : listAt 0 = [] := by simp [listAt]
    have hnat0 : natOfWords (fun _ : Fin 8 => (0#64 : Crypto.Word)) = 0 := by
      rw [natOfWords_8]; simp
    refine ⟨hT1, ?_, ?_, hT2, hT3, by rw [hlist0, hnat0]; rfl,
      fun _ => ⟨rfl, rfl, funext fun j => by fin_cases j; rfl⟩, fun h => by omega⟩
    · cases isB
      · rw [hlist0]; exact init_l1aModels |> fun _ => ⟨Nat.zero_le _, fun _ hi => nomatch hi⟩
      · exact hL1a
    · cases isB
      · exact hL1b
      · rw [hlist0]; exact ⟨Nat.zero_le _, fun _ hi => nomatch hi⟩
  have hL7 : ∃ st' : OState,
      forM (fun (_ : Fin (2 ^ 56)) (w' : OState) =>
        ITree.map (fun x => (x.2.2.2.2.1, x.2.2.2.1, x.2.2.1, x.1, x.2.1, w'.2.2.2.2.2))
          (forM (fun (_ : Fin (2 ^ 56)) (x1 : RState) =>
            forM (fun (_ : Fin (2 ^ 56)) (x2 : RState) =>
              forM (fun (_ : Fin (2 ^ 56)) (x3 : RState) =>
                forM (fun (_ : Fin (2 ^ 56)) (x4 : RState) =>
                  forM (fun (_ : Fin (2 ^ 56)) (x5 : RState) =>
                    forM (fun (_ : Fin (2 ^ 56)) (x6 : RState) => bodyStep x6) x5) x4) x3) x2) x1)
            (swapO w')))
        (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1,
          fun _ => 0, fun _ => 0, heap, fun _ => 0#64, ()) = .done st' ∧
      Inv (2 ^ 392) (swapO st') := by
    have h := forM_nested_inv (A := 2 ^ 56) (B := 2 ^ 336)
      (fun w' : OState =>
        ITree.map (fun x => (x.2.2.2.2.1, x.2.2.2.1, x.2.2.1, x.1, x.2.1, w'.2.2.2.2.2))
          (forM (fun (_ : Fin (2 ^ 56)) (x1 : RState) =>
            forM (fun (_ : Fin (2 ^ 56)) (x2 : RState) =>
              forM (fun (_ : Fin (2 ^ 56)) (x3 : RState) =>
                forM (fun (_ : Fin (2 ^ 56)) (x4 : RState) =>
                  forM (fun (_ : Fin (2 ^ 56)) (x5 : RState) =>
                    forM (fun (_ : Fin (2 ^ 56)) (x6 : RState) => bodyStep x6) x5) x4) x3) x2) x1)
            (swapO w')))
      (fun k w' => Inv k (swapO w'))
      (fun a ha w' hw' => by
        have hadd_mul : a * 2 ^ 336 + 2 ^ 336 = (a + 1) * 2 ^ 336 := by ring
        have hba : a * 2 ^ 336 + 2 ^ 336 ≤ 2 ^ 392 := by
          rw [hadd_mul]
          calc (a + 1) * 2 ^ 336 ≤ 2 ^ 56 * 2 ^ 336 := Nat.mul_le_mul_right _ ha
            _ = 2 ^ 392 := by rw [← pow_add]
        obtain ⟨r', hr', hinv'⟩ := hL6 (a * 2 ^ 336) hba (swapO w') hw'
        refine ⟨(r'.2.2.2.2.1, r'.2.2.2.1, r'.2.2.1, r'.1, r'.2.1, w'.2.2.2.2.2), ?_, ?_⟩
        · rw [hr']; rfl
        · have hsw : swapO (r'.2.2.2.2.1, r'.2.2.2.1, r'.2.2.1, r'.1, r'.2.1, w'.2.2.2.2.2) = r' := by
            rcases r' with ⟨_,_,_,_,_,⟨⟩⟩; rfl
          rw [hsw]; simpa [hadd_mul] using hinv')
      h0
    have hp7 : (2 ^ 56 : ℕ) * 2 ^ 336 = 2 ^ 392 := by rw [← pow_add]
    rw [hp7] at h; exact h
  run_proc [buildL1Proc]
  obtain ⟨st', hloop, hinv'⟩ := hL7
  have hfn_eq :
      (fun (_ : Fin (2 ^ 56)) (w' : OState) =>
        ITree.map (fun x => (x.2.2.2.2.1, x.2.2.2.1, x.2.2.1, x.1, x.2.1, w'.2.2.2.2.2))
          (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
            ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w'.2.2.2.2.2))
              (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w'.2.2.2.2.2))
                  (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                    ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w'.2.2.2.2.2))
                      (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                        ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w'.2.2.2.2.2))
                          (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                            ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w'.2.2.2.2.2))
                              (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                                ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w'.2.2.2.2.2))
                                  (bodyStep w'))
                                (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, ())))
                            (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, ())))
                        (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, ())))
                    (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, ())))
                (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, ())))
            (w'.2.2.2.1, w'.2.2.2.2.1, w'.2.2.1, w'.2.1, w'.1, ()))) =
      (fun (_ : Fin (2 ^ 56)) (w' : OState) =>
        ITree.map (fun x => (x.2.2.2.2.1, x.2.2.2.1, x.2.2.1, x.1, x.2.1, w'.2.2.2.2.2))
          (forM (fun (_ : Fin (2 ^ 56)) (x1 : RState) =>
            forM (fun (_ : Fin (2 ^ 56)) (x2 : RState) =>
              forM (fun (_ : Fin (2 ^ 56)) (x3 : RState) =>
                forM (fun (_ : Fin (2 ^ 56)) (x4 : RState) =>
                  forM (fun (_ : Fin (2 ^ 56)) (x5 : RState) =>
                    forM (fun (_ : Fin (2 ^ 56)) (x6 : RState) => bodyStep x6) x5) x4) x3) x2) x1)
            (swapO w'))) := by
    funext _ w'
    apply congrArg (ITree.map _)
    apply congrArg (fun f => forM f (swapO w'))
    funext _ x1; rw [hidR, hR_eta]
    apply congrArg (fun f => forM f x1)
    funext _ x2; rw [hidR, hR_eta]
    apply congrArg (fun f => forM f x2)
    funext _ x3; rw [hidR, hR_eta]
    apply congrArg (fun f => forM f x3)
    funext _ x4; rw [hidR, hR_eta]
    apply congrArg (fun f => forM f x4)
    funext _ x5; rw [hidR, hR_eta]
    apply congrArg (fun f => forM f x5)
    funext _ x6; rw [hidR]
  have hloop_eq :
      forM (fun (_ : Fin (2 ^ 56)) (w' : OState) =>
        ITree.map (fun x => (x.2.2.2.2.1, x.2.2.2.1, x.2.2.1, x.1, x.2.1, w'.2.2.2.2.2))
          (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
            ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w'.2.2.2.2.2))
              (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w'.2.2.2.2.2))
                  (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                    ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w'.2.2.2.2.2))
                      (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                        ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w'.2.2.2.2.2))
                          (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                            ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w'.2.2.2.2.2))
                              (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                                ITree.map (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w'.2.2.2.2.2))
                                  (bodyStep w'))
                                (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, ())))
                            (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, ())))
                        (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, ())))
                    (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, ())))
                (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, ())))
            (w'.2.2.2.1, w'.2.2.2.2.1, w'.2.2.1, w'.2.1, w'.1, ())))
        (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1,
          fun _ => 0, fun _ => 0, heap, fun _ => 0#64, ()) = ITree.done st' := by
    rw [hfn_eq]; exact hloop
  have hlist_fin : listAt (2 ^ 392) = buildL1 A tbl1 r1 := by
    dsimp only [listAt, buildL1, buildL1Pairs]
    have hmin : min (2 ^ 392) leaf274.card = leaf274.card := Nat.min_eq_right hcard_le
    simp only [hmin, Fin.val_cast]
    rfl
  rcases st' with ⟨a', b', c', hp', lenW', ⟨⟩⟩
  refine ⟨hp', lenW', ?_, by rw [← hlist_fin]; exact hinv'.2.2.2.2.2.1,
    hinv'.1, by rw [← hlist_fin]; exact hinv'.2.1, by rw [← hlist_fin]; exact hinv'.2.2.1,
    hinv'.2.2.2.1, hinv'.2.2.2.2.1⟩
  dsimp only [bodyStep] at hloop_eq
  dsimp only [Kind.Val, Shape.Val]
  exact congrArg (ITree.map (fun a : OState => a.2.2.2)) hloop_eq

lemma litHeapOk_buildL1StepProc (isB : Bool) (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E (buildL1StepProc isB) := by
  unfold buildL1StepProc
  simp only [LitHeapOk, true_and, and_true,
    litHeapOk_of_primFree _ primFree_evalH1RProc,
    litHeapOk_of_primFree _ (primFree_subMod3329Proc 36),
    litHeapOk_of_primFree _ primFree_addrTbl1Proc,
    litHeapOk_of_primFree _ primFree_vec8LtProc,
    litHeapOk_of_primFree _ primFree_precompAsProc,
    litHeapOk_of_primFree _ (primFree_addrL1Proc isB),
    litHeapOk_of_primFree _ primFree_vec8AddWordProc,
    litHeapOk_of_primFree _ (primFree_nextLeafProc 274 123)]
  refine ⟨litHeapOk_heapLoadStmt 275 le_275_1024 _ ?_, litHeapOk_heapStoreStmt 1024 le_1024_1024 _ ?_⟩ <;>
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slotsWith,
    mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

lemma litHeapOk_buildL1Proc (isB : Bool) (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E (buildL1Proc isB) := by
  unfold buildL1Proc
  simp only [LitHeapOk, true_and]
  refine litHeapOk_buildL1StepProc isB _ ?_
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slots, LoopArgs.slotsWith,
    withCounter_w, mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

theorem heapStatic_buildL1StepProc (isB : Bool) :
    HeapStatic (buildL1StepProc isB) (2 ^ 29) (2 ^ 29) (2 ^ 54) 4096 0 := by
  have h1 := heapStatic_of_procStatic static_evalH1RProc primFree_evalH1RProc
  have h2 := heapStatic_of_procStatic (static_subMod3329Proc 36 (by omega)) (primFree_subMod3329Proc 36)
  have h3 := heapStatic_of_procStatic static_addrTbl1Proc primFree_addrTbl1Proc
  have h4 := heapStatic_of_procStatic static_vec8LtProc primFree_vec8LtProc
  have h5 := heapStatic_of_procStatic static_precompAsProc primFree_precompAsProc
  have h6 := heapStatic_of_procStatic (static_addrL1Proc isB) (primFree_addrL1Proc isB)
  have h7 := heapStatic_of_procStatic static_vec8AddWordProc primFree_vec8AddWordProc
  have h8 := heapStatic_of_procStatic (static_nextLeafProc 274 123 (by omega) (by omega))
    (primFree_nextLeafProc 274 123)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold buildL1StepProc
    simp only [heapLoadStmt, heapStoreStmt, heapWork, static, cond_same']
    grw [h1.copies, h2.copies, h3.copies, h4.copies, h5.copies, h6.copies, h7.copies, h8.copies]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max', ← Nat.cast_add, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold buildL1StepProc
    simp only [heapLoadStmt, heapStoreStmt, heapWork, static, cond_same']
    grw [h1.ops, h2.ops, h3.ops, h4.ops, h5.ops, h6.ops, h7.ops, h8.ops]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max', ← Nat.cast_add, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold buildL1StepProc; simp only [static]
    have := h1.peak; have := h2.peak; have := h3.peak; have := h4.peak
    have := h5.peak; have := h6.peak; have := h7.peak; have := h8.peak; omega
  · unfold buildL1StepProc; simp only [static]
    have := h1.stack; have := h2.stack; have := h3.stack; have := h4.stack
    have := h5.stack; have := h6.stack; have := h7.stack; have := h8.stack; omega
  · unfold buildL1StepProc
    simp only [h1.ancillas, h2.ancillas, h3.ancillas, h4.ancillas, h5.ancillas, h6.ancillas,
      h7.ancillas, h8.ancillas, static]
  · unfold buildL1StepProc; simp only [static]

theorem heapStatic_buildL1Proc (isB : Bool) :
    HeapStatic (buildL1Proc isB) (2 ^ 423) (2 ^ 423) (2 ^ 60) 8192 0 := by
  have hs := heapStatic_buildL1StepProc isB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold buildL1Proc
    simp only [heapWork, static, cond_same', Nat.cast_zero, zero_add]
    grw [hs.copies]
    simp only [← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact nest7_pow56_copies (E := 31)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) rfl
  · unfold buildL1Proc
    simp only [heapWork, static, cond_same', zero_add]
    grw [hs.ops]
    simp only [← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact nest7_pow56_any (E := 31)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl
  · unfold buildL1Proc; simp only [static]; norm_num
  · unfold buildL1Proc; simp only [static]; decide
  · unfold buildL1Proc; simp only [hs.ancillas, static]
  · unfold buildL1Proc; simp only [static]

/-! ### Part 5: Pass 2a (`buildTbl2Proc`, Region 4 generation-stamped table) -/

lemma bv_xor_eq_zero_iff (a b : Crypto.Word) : (a ^^^ b = 0) ↔ a = b := by
  constructor
  · intro h
    have h2 := congrArg (· ^^^ b) h
    simpa [show (0 : Crypto.Word) = 0#64 from rfl, BitVec.xor_assoc, BitVec.xor_self] using h2
  · intro h; subst h; simp

lemma heapWriteWords_inside_of_eq {W : ℕ} (heap : Fin HeapSize → Crypto.Word)
    (off : Fin 8 → Crypto.Word) (buf : Fin W → Crypto.Word)
    {m : ℕ} (hm : mask459 off = m) (j : Fin W) (hlt : m + j.1 < HeapSize) :
    heapWriteWords W heap off buf ⟨m + j.1, hlt⟩ = buf j := by
  subst hm; exact heapWriteWords_inside heap off buf j hlt

lemma addrTbl2_disjoint {b₁ b₂ : Fin 2 → Fin 16 → ZMod 3329} (hne : b₁ ≠ b₂) :
    addrTbl2 b₁ + 2 ^ 59 ≤ addrTbl2 b₂ ∨ addrTbl2 b₂ + 2 ^ 59 ≤ addrTbl2 b₁ := by
  have hi : idxTbl2 b₁ ≠ idxTbl2 b₂ := fun h => hne (idxTbl2_inj h)
  unfold addrTbl2
  rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
  · left
    have h1 : idxTbl2 b₁ + 1 ≤ idxTbl2 b₂ := hlt
    have h2 : 2 ^ 59 * (idxTbl2 b₁ + 1) ≤ 2 ^ 59 * idxTbl2 b₂ := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add, Nat.mul_one] at h2; omega
  · right
    have h1 : idxTbl2 b₂ + 1 ≤ idxTbl2 b₁ := hgt
    have h2 : 2 ^ 59 * (idxTbl2 b₂ + 1) ≤ 2 ^ 59 * idxTbl2 b₁ := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add, Nat.mul_one] at h2; omega

/-- Appending `v` to bucket `b2` in Region 4 (`tbl2`) updates `Tbl2Models` and preserves
Regions 1, 2, 3, and 5. -/
lemma tbl2Models_append
    {heap : Fin HeapSize → Crypto.Word}
    {tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ)}
    {L1a L1b : List MitMEntry}
    {tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry} {gen2 : ℕ}
    {tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry} {gen3 : ℕ}
    (hT1 : Tbl1Models heap tbl1) (hL1a : L1aModels heap L1a) (hL1b : L1bModels heap L1b)
    (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap tbl3 gen3)
    (b2 : Fin 2 → Fin 16 → ZMod 3329) (v : MitMEntry)
    (hlt : (tbl2 b2).length < paramK2)
    (eOff b2Off : Fin 8 → Crypto.Word) (hdr : Fin 2 → Crypto.Word)
    (heOff : natOfWords eOff = addrTbl2 b2 + (1024 + 1024 * (tbl2 b2).length))
    (hb2Off : natOfWords b2Off = addrTbl2 b2)
    (hhdr0 : hdr 0 = BitVec.ofNat 64 gen2)
    (hhdr1 : hdr 1 = BitVec.ofNat 64 ((tbl2 b2).length + 1)) :
    let heap1 := heapWriteWords 1024 heap eOff (wordsOfEntry v)
    let heap2 := heapWriteWords 2 heap1 b2Off hdr
    Tbl1Models heap2 tbl1 ∧ L1aModels heap2 L1a ∧ L1bModels heap2 L1b ∧
    Tbl2Models heap2 (Function.update tbl2 b2 (tbl2 b2 ++ [v])) gen2 ∧
    Tbl3Models heap2 tbl3 gen3 := by
  intro heap1 heap2
  have hb2_end : addrTbl2 b2 + 2 ^ 59 ≤ baseTbl3 := addrTbl2_end_lt b2
  have hb2_ge : baseTbl2 ≤ addrTbl2 b2 := by unfold addrTbl2; omega
  have h1024_lt : 1024 + 1024 * (tbl2 b2).length + 1024 ≤ 2 ^ 59 := by
    have hpow : 1024 * (paramK2 + 1) ≤ 2 ^ 59 := by unfold paramK2; norm_num
    omega
  have hm1_lt : addrTbl2 b2 + (1024 + 1024 * (tbl2 b2).length) < 2 ^ 459 := by
    have := baseTbl3_lt_bound459; omega
  have hm2_lt : addrTbl2 b2 < 2 ^ 459 := by
    have := baseTbl3_lt_bound459; omega
  have hm1 : mask459 eOff = addrTbl2 b2 + (1024 + 1024 * (tbl2 b2).length) := by
    rw [mask459_eq_of_lt eOff (by rw [heOff]; exact hm1_lt), heOff]
  have hm2 : mask459 b2Off = addrTbl2 b2 := by
    rw [mask459_eq_of_lt b2Off (by rw [hb2Off]; exact hm2_lt), hb2Off]
  have h_ge_l1a : baseL1a ≤ baseTbl2 := by
    rw [baseL1a_eq, baseTbl2_eq]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have h_ge_l1b : baseL1b ≤ baseTbl2 := by
    rw [baseL1b_eq, baseTbl2_eq]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have hT1_1 : Tbl1Models heap1 tbl1 :=
    tbl1Models_write_ge_baseL1a hT1 eOff _ (by rw [hm1]; omega)
  have hT1_2 : Tbl1Models heap2 tbl1 :=
    tbl1Models_write_ge_baseL1a hT1_1 b2Off _ (by rw [hm2]; omega)
  have hL1a_1 : L1aModels heap1 L1a :=
    l1aModels_write_outside hL1a eOff _ (Or.inr (by rw [hm1]; omega))
  have hL1a_2 : L1aModels heap2 L1a :=
    l1aModels_write_outside hL1a_1 b2Off _ (Or.inr (by rw [hm2]; omega))
  have hL1b_1 : L1bModels heap1 L1b :=
    l1bModels_write_outside hL1b eOff _ (Or.inr (by rw [hm1]; omega))
  have hL1b_2 : L1bModels heap2 L1b :=
    l1bModels_write_outside hL1b_1 b2Off _ (Or.inr (by rw [hm2]; omega))
  have hT3_1 : Tbl3Models heap1 tbl3 gen3 :=
    tbl3Models_write_lt_baseTbl3 hT3 eOff _ (by rw [hm1]; omega)
  have hT3_2 : Tbl3Models heap2 tbl3 gen3 :=
    tbl3Models_write_lt_baseTbl3 hT3_1 b2Off _ (by rw [hm2]; omega)
  have hgen_toNat : (BitVec.ofNat 64 gen2).toNat = gen2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hT2.gen_lt (by decide))]
  have hT2_2 : Tbl2Models heap2 (Function.update tbl2 b2 (tbl2 b2 ++ [v])) gen2 := by
    refine ⟨hT2.gen_pos, hT2.gen_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      by_cases heq : h = b2
      · subst heq
        have hread : heap2 ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ = hdr 0 := by
          have := heapWriteWords_inside_of_eq heap1 b2Off hdr hm2 ⟨0, by decide⟩
            (by simpa using addrTbl2_lt_heap0 h)
          simpa using this
        rw [hread, hhdr0, hgen_toNat]
      · have hdisj := addrTbl2_disjoint heq
        have h2 : heap2 ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ = heap1 ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ :=
          heapWriteWords_outside_of_eq heap1 b2Off hdr hm2 _ (by dsimp; omega)
        have h1 : heap1 ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ = heap ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ :=
          heapWriteWords_outside_of_eq heap eOff (wordsOfEntry v) hm1 _ (by dsimp; omega)
        rw [h2, h1]; exact hT2.hdr_le h
    · intro h
      by_cases heq : h = b2
      · subst heq; rw [Function.update_self]; simp; omega
      · rw [Function.update_of_ne heq]; exact hT2.len_le h
    · intro h hnil
      have heq : h ≠ b2 := by
        intro he; subst he; rw [Function.update_self] at hnil; simp at hnil
      rw [Function.update_of_ne heq] at hnil
      have hdisj := addrTbl2_disjoint heq
      have h2 : heap2 ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ = heap1 ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ :=
        heapWriteWords_outside_of_eq heap1 b2Off hdr hm2 _ (by dsimp; omega)
      have h1 : heap1 ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ = heap ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ :=
        heapWriteWords_outside_of_eq heap eOff (wordsOfEntry v) hm1 _ (by dsimp; omega)
      rw [h2, h1]; exact hT2.nil_ne h hnil
    · intro h hne
      by_cases heq : h = b2
      · subst heq
        have hread : heap2 ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ = hdr 0 := by
          have := heapWriteWords_inside_of_eq heap1 b2Off hdr hm2 ⟨0, by decide⟩
            (by simpa using addrTbl2_lt_heap0 h)
          simpa using this
        rw [hread, hhdr0]
      · rw [Function.update_of_ne heq] at hne
        have hdisj := addrTbl2_disjoint heq
        have h2 : heap2 ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ = heap1 ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ :=
          heapWriteWords_outside_of_eq heap1 b2Off hdr hm2 _ (by dsimp; omega)
        have h1 : heap1 ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ = heap ⟨addrTbl2 h, addrTbl2_lt_heap0 h⟩ :=
          heapWriteWords_outside_of_eq heap eOff (wordsOfEntry v) hm1 _ (by dsimp; omega)
        rw [h2, h1]; exact hT2.ne_gen h hne
    · intro h hne
      by_cases heq : h = b2
      · subst heq
        rw [Function.update_self]
        have hread : heap2 ⟨addrTbl2 h + 1, addrTbl2_lt_heap h 1 (by decide)⟩ = hdr 1 :=
          heapWriteWords_inside_of_eq heap1 b2Off hdr hm2 ⟨1, by decide⟩ (addrTbl2_lt_heap h 1 (by decide))
        rw [hread, hhdr1]; simp
      · rw [Function.update_of_ne heq] at hne ⊢
        have hdisj := addrTbl2_disjoint heq
        have h2 : heap2 ⟨addrTbl2 h + 1, addrTbl2_lt_heap h 1 (by decide)⟩ =
            heap1 ⟨addrTbl2 h + 1, addrTbl2_lt_heap h 1 (by decide)⟩ :=
          heapWriteWords_outside_of_eq heap1 b2Off hdr hm2 _ (by dsimp; omega)
        have h1 : heap1 ⟨addrTbl2 h + 1, addrTbl2_lt_heap h 1 (by decide)⟩ =
            heap ⟨addrTbl2 h + 1, addrTbl2_lt_heap h 1 (by decide)⟩ :=
          heapWriteWords_outside_of_eq heap eOff (wordsOfEntry v) hm1 _ (by dsimp; omega)
        rw [h2, h1]; exact hT2.ne_cnt h hne
    · intro h hne i hi j
      by_cases heq : h = b2
      · subst heq
        simp only [Function.update_self] at hi ⊢
        have h2 : heap2 ⟨addrTbl2 h + (1024 + 1024 * i + j.1),
            addrTbl2_lt_heap h (1024 + 1024 * i + j.1) (tbl2_entry_off_lt (by simp at hi; omega) j)⟩ =
            heap1 ⟨addrTbl2 h + (1024 + 1024 * i + j.1),
            addrTbl2_lt_heap h (1024 + 1024 * i + j.1) (tbl2_entry_off_lt (by simp at hi; omega) j)⟩ :=
          heapWriteWords_outside_of_eq heap1 b2Off hdr hm2 _ (by dsimp; omega)
        rw [h2]
        by_cases hik : i = (tbl2 h).length
        · subst hik
          have hidx_eq : addrTbl2 h + (1024 + 1024 * (tbl2 h).length + j.1) =
              addrTbl2 h + (1024 + 1024 * (tbl2 h).length) + j.1 := by omega
          have hfin : (⟨addrTbl2 h + (1024 + 1024 * (tbl2 h).length + j.1),
              addrTbl2_lt_heap h (1024 + 1024 * (tbl2 h).length + j.1)
                (tbl2_entry_off_lt hlt j)⟩ : Fin HeapSize) =
              ⟨addrTbl2 h + (1024 + 1024 * (tbl2 h).length) + j.1,
                by rw [← hidx_eq]; exact addrTbl2_lt_heap h _ (tbl2_entry_off_lt hlt j)⟩ :=
            Fin.ext hidx_eq
          rw [hfin]; dsimp only [heap1]; rw [heapWriteWords_inside_of_eq heap eOff (wordsOfEntry v) hm1 j]
          simp
        · have hi_lt : i < (tbl2 h).length := by simp at hi; omega
          have hne_old : tbl2 h ≠ [] := by intro h0; rw [h0] at hi_lt; simp at hi_lt
          have hj_lt : j.1 < 1024 := j.2
          have h1 : heap1 ⟨addrTbl2 h + (1024 + 1024 * i + j.1),
              addrTbl2_lt_heap h (1024 + 1024 * i + j.1) (tbl2_entry_off_lt (by omega) j)⟩ =
              heap ⟨addrTbl2 h + (1024 + 1024 * i + j.1),
              addrTbl2_lt_heap h (1024 + 1024 * i + j.1) (tbl2_entry_off_lt (by omega) j)⟩ :=
            heapWriteWords_outside_of_eq heap eOff (wordsOfEntry v) hm1 _ (by dsimp; omega)
          rw [h1, hT2.ne_entry h hne_old i hi_lt j, List.getElem_append_left hi_lt]
      · simp only [Function.update_of_ne heq] at hne hi ⊢
        have hdisj := addrTbl2_disjoint heq
        have hioff : 1024 + 1024 * i + j.1 < 2 ^ 59 := tbl2_entry_off_lt (lt_of_lt_of_le hi (hT2.len_le h)) j
        have h2 : heap2 ⟨addrTbl2 h + (1024 + 1024 * i + j.1), addrTbl2_lt_heap h _ hioff⟩ =
            heap1 ⟨addrTbl2 h + (1024 + 1024 * i + j.1), addrTbl2_lt_heap h _ hioff⟩ :=
          heapWriteWords_outside_of_eq heap1 b2Off hdr hm2 _ (by dsimp; omega)
        have h1 : heap1 ⟨addrTbl2 h + (1024 + 1024 * i + j.1), addrTbl2_lt_heap h _ hioff⟩ =
            heap ⟨addrTbl2 h + (1024 + 1024 * i + j.1), addrTbl2_lt_heap h _ hioff⟩ :=
          heapWriteWords_outside_of_eq heap eOff (wordsOfEntry v) hm1 _ (by dsimp; omega)
        rw [h2, h1]; exact hT2.ne_entry h hne i hi j
  exact ⟨hT1_2, hL1a_2, hL1b_2, hT2_2, hT3_2⟩

/-- Inner step of Pass 2a (`buildTbl2`): for fixed `v ∈ L1_a`, if `okE[0] ≠ 0`, compute
`b2 = h2OfEntry v e1`, read generation header of `tbl2[b2]`, append `v` if `cnt < paramK2`,
and advance `(e1, wt, okE)` via `nextLeafProc 32 12`. -/
@[expose] proc buildTbl2InnerStepProc
    (in v : vec 1024)
    (in gen2 : vec 1)
    (var heap : vec HeapSize)
    (var e1 : vec 32)
    (var wt : vec 1)
    (var okE : vec 1)
    using Arity.empty.withCoin.qsig :=
  if okE[0] ≠ 0 then
    var b2 : vec 32
    var b2Off : vec 8
    var hdr : vec 2
    var cnt : vec 1
    evalH2Proc v e1 b2
    addrTbl2Proc b2 b2Off
    heapLoadStmt 2 le_2_1024 b2Off heap hdr
    if hdr[0] = gen2[0] then
      cnt[0] := hdr[1]
    else
      cnt[0] := 0
    if cnt[0] < 281474976710656 then
      var eOff : vec 8
      var delta : vec 1
      for i in range 8 do
        eOff[i] := b2Off[i]
      delta[0] := (cnt[0] + 1) * 1024
      vec8AddWordProc delta eOff
      heapStoreStmt 1024 le_1024_1024 eOff v heap
      hdr[0] := gen2[0]
      hdr[1] := cnt[0] + 1
      heapStoreStmt 2 le_2_1024 b2Off hdr heap
    nextLeafProc 32 12 e1 wt okE

/-- Outer step of Pass 2a (`buildTbl2`): if `iv < lenL1a`, load `v = L1_a[iv]`, iterate
`buildTbl2InnerStepProc` over all `2^40 ≥ eLeaf32.card` steps, and increment `iv`. -/
@[expose] proc buildTbl2OuterStepProc
    (in lenL1a : vec 8)
    (in gen2 : vec 1)
    (var heap : vec HeapSize)
    (var iv : vec 8)
    using Arity.empty.withCoin.qsig :=
  var lt : vec 1
  vec8LtProc iv lenL1a lt
  if lt[0] ≠ 0 then
    var vOff : vec 8
    var v : vec 1024
    var e1 : vec 32
    var wt : vec 1
    var okE : vec 1
    var one : vec 1
    addrL1aProc iv vOff
    heapLoadStmt 1024 le_1024_1024 vOff heap v
    okE[0] := 1
    for _ in range (2 ^ 41) do
      buildTbl2InnerStepProc v gen2 heap e1 wt okE
    one[0] := 1
    vec8AddWordProc one iv

/-- Pass 2a (`buildTbl2Proc`): inserts every `(v ∈ L1_a, e1 ∈ eLeaf32)` into Region 4 (`tbl2`)
under generation stamp `gen2`, iterating `2^37 * (2^56)^6 = paramCap1` outer steps. -/
@[expose] proc buildTbl2Proc
    (in lenL1a : vec 8)
    (in gen2 : vec 1)
    (var heap : vec HeapSize)
    using Arity.empty.withCoin.qsig :=
  var iv : vec 8
  for _ in range (2 ^ 37) do
    for _ in range (2 ^ 56) do
      for _ in range (2 ^ 56) do
        for _ in range (2 ^ 56) do
          for _ in range (2 ^ 56) do
            for _ in range (2 ^ 56) do
              for _ in range (2 ^ 56) do
                buildTbl2OuterStepProc lenL1a gen2 heap iv

lemma den_buildTbl2InnerStepProc
    (v : MitMEntry) (gen2 gen3 : ℕ)
    (heap : Fin HeapSize → Crypto.Word)
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ))
    (L1a L1b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry)
    (hT1 : Tbl1Models heap tbl1) (hL1a : L1aModels heap L1a) (hL1b : L1bModels heap L1b)
    (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap tbl3 gen3)
    (e1 : Fin 32 → ℤ) (wt : ℕ) (active : Bool)
    (he1_abs : ∀ j, (e1 j).natAbs ≤ 1) (hwt : wt = hammingWt e1) (hwt_le : wt ≤ 12) :
    let nextL := nextLeaf 32 12 e1 wt
    let b2 := h2OfEntry v e1
    let tbl2' :=
      if active then
        if (tbl2 b2).length < paramK2 then Function.update tbl2 b2 (tbl2 b2 ++ [v]) else tbl2
      else tbl2
    ∃ heap',
      ⟦buildTbl2InnerStepProc⟧ (wordsOfEntry v, fun _ => BitVec.ofNat 64 gen2, ())
        (heap, wordsOfLeaf e1, fun _ => BitVec.ofNat 64 wt,
         fun _ => if active then 1#64 else 0#64, ()) =
        .done (heap',
          if active then wordsOfLeaf nextL.1 else wordsOfLeaf e1,
          if active then (fun _ => BitVec.ofNat 64 nextL.2.1) else (fun _ => BitVec.ofNat 64 wt),
          if active then (fun _ => if nextL.2.2 then 1#64 else 0#64) else (fun _ => 0#64), ()) ∧
      Tbl1Models heap' tbl1 ∧ L1aModels heap' L1a ∧ L1bModels heap' L1b ∧
      Tbl2Models heap' tbl2' gen2 ∧ Tbl3Models heap' tbl3 gen3 := by
  intro nextL b2 tbl2'
  cases active with
  | false =>
    refine ⟨heap, ?_, hT1, hL1a, hL1b, hT2, hT3⟩
    run_proc [buildTbl2InnerStepProc]
  | true =>
    have hb2_lt459 : addrTbl2 b2 < 2 ^ 459 := by
      have := addrTbl2_end_lt b2; have := baseTbl3_lt_bound459; omega
    obtain ⟨b2Off, hb2Off_den, hb2Off_val⟩ := den_addrTbl2Proc b2 (fun _ => 0)
    have hm2 : mask459 b2Off = addrTbl2 b2 := by
      rw [mask459_eq_of_lt b2Off (by rw [hb2Off_val]; exact hb2_lt459), hb2Off_val]
    have hload_hdr : heapReadWords 2 le_2_1024 heap b2Off =
        fun j : Fin 2 => heap ⟨addrTbl2 b2 + j.1, addrTbl2_lt_heap b2 j.1 (by have := j.2; omega)⟩ := by
      funext j
      unfold heapReadWords
      exact congrArg heap (Fin.ext (by dsimp; rw [hm2]))
    have hhdr0_eq : heapReadWords 2 le_2_1024 heap b2Off 0 = heap ⟨addrTbl2 b2, addrTbl2_lt_heap0 b2⟩ := by
      rw [hload_hdr]; exact congrArg heap (Fin.ext (by dsimp))
    have hhdr1_eq : heapReadWords 2 le_2_1024 heap b2Off 1 =
        heap ⟨addrTbl2 b2 + 1, addrTbl2_lt_heap b2 1 (by decide)⟩ := by
      rw [hload_hdr]; rfl
    have hcnt_eq :
        (if heapReadWords 2 le_2_1024 heap b2Off 0 = BitVec.ofNat 64 gen2 then
          heapReadWords 2 le_2_1024 heap b2Off 1 else 0#64) =
        BitVec.ofNat 64 (tbl2 b2).length := by
      rw [hhdr0_eq, hhdr1_eq]
      by_cases hnil : tbl2 b2 = []
      · rw [ite_eq_right (hT2.nil_ne b2 hnil), hnil]; rfl
      · rw [ite_eq_left (hT2.ne_gen b2 hnil), hT2.ne_cnt b2 hnil]
    have hk_le : (tbl2 b2).length ≤ paramK2 := hT2.len_le b2
    have hcnt_toNat : (BitVec.ofNat 64 (tbl2 b2).length).toNat = (tbl2 b2).length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold paramK2 at hk_le; omega)]
    have hlt_iff : (BitVec.ofNat 64 (tbl2 b2).length < (281474976710656 : Crypto.Word)) ↔
        (tbl2 b2).length < paramK2 := by
      rw [BitVec.lt_def, hcnt_toNat]
      change (tbl2 b2).length < (281474976710656#64 : Crypto.Word).toNat ↔ (tbl2 b2).length < paramK2
      rw [show (281474976710656#64 : Crypto.Word).toNat = 2 ^ 48 by decide]; rfl
    have hnl := den_nextLeafProc 32 12 (by decide) e1 he1_abs wt hwt hwt_le (fun _ => 1#64)
    have hcopy8 : Fin.foldl 8 (fun (a : Fin 8 → Crypto.Word) (i : Fin 8) => Function.update a i (b2Off i))
        (fun _ => 0) = b2Off := by
      have hgen : ∀ (k : ℕ) (hk : k ≤ 8) (j : Fin 8),
          Fin.foldl k (fun (a : Fin 8 → Crypto.Word) (i : Fin k) =>
            Function.update a ⟨i.1, by omega⟩ (b2Off ⟨i.1, by omega⟩)) (fun _ => 0) j =
            if j.1 < k then b2Off j else 0#64 := by
        intro k hk
        induction k with
        | zero => intro j; simp
        | succ k ih =>
          intro j; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
          by_cases hjk : j.1 = k
          · have hjeq : j = ⟨k, by omega⟩ := Fin.ext hjk
            rw [hjeq, Function.update_self]; simp
          · rw [Function.update_of_ne (fun h => hjk (congrArg Fin.val h)), ih (by omega) j]
            by_cases hlt : j.1 < k <;> simp [hlt, show j.1 < k + 1 ↔ j.1 < k by omega]
      funext j; simpa [j.2] using hgen 8 le_rfl j
    have hEvalH2 := den_evalH2Proc v e1 he1_abs (fun _ => 0)
    have hLoad2 := den_heapLoadStmt 2 le_2_1024 b2Off heap (fun _ => 0)
    have hcnt_upd : ∀ {α : Type} (rest : α),
        (if heapReadWords 2 le_2_1024 heap b2Off ⟨0, by decide⟩ = BitVec.ofNat 64 gen2 then
          (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩
            (heapReadWords 2 le_2_1024 heap b2Off ⟨1, by decide⟩), rest)
        else (fun _ : Fin 1 => (0 : Crypto.Word), rest)).1 =
        fun _ => BitVec.ofNat 64 (tbl2 b2).length := by
      intro α rest
      funext j; fin_cases j
      by_cases hge : heapReadWords 2 le_2_1024 heap b2Off 0 = BitVec.ofNat 64 gen2
      · simp only [Fin.mk_zero, Fin.mk_one, hge, ↓reduceIte, Function.update_self] at hcnt_eq ⊢
        exact hcnt_eq
      · simp only [Fin.mk_zero, hge, ↓reduceIte] at hcnt_eq ⊢
        exact hcnt_eq
    have hcnt_snd : ∀ {α : Type} (rest : α),
        (if heapReadWords 2 le_2_1024 heap b2Off ⟨0, by decide⟩ = BitVec.ofNat 64 gen2 then
          (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩
            (heapReadWords 2 le_2_1024 heap b2Off ⟨1, by decide⟩), rest)
        else (fun _ : Fin 1 => (0 : Crypto.Word), rest)).2 = rest := by
      intro α rest; split_ifs <;> rfl
    by_cases hlt : (tbl2 b2).length < paramK2
    · have hdelta_toNat : (((BitVec.ofNat 64 (tbl2 b2).length + 1#64) * 1024#64 : Crypto.Word)).toNat =
          1024 + 1024 * (tbl2 b2).length := by
        rw [BitVec.toNat_mul, BitVec.toNat_add, hcnt_toNat,
          show (1#64 : Crypto.Word).toNat = 1 by decide,
          show (1024#64 : Crypto.Word).toNat = 1024 by decide,
          show 2 ^ wordBits = 2 ^ 64 from rfl]
        unfold paramK2 at hlt
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; ring
      have heOff_sum_lt : addrTbl2 b2 + (1024 + 1024 * (tbl2 b2).length) < 2 ^ 512 := by
        have h1 := addrTbl2_end_lt b2
        have h2 := baseTbl3_lt_bound459
        have h3 : (2 ^ 459 : ℕ) < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
        have h4 : 1024 + 1024 * (tbl2 b2).length < 2 ^ 59 := by
          have hpow : 1024 * (paramK2 + 1) ≤ 2 ^ 59 := by unfold paramK2; norm_num
          omega
        omega
      let deltaW : Fin 1 → Crypto.Word :=
        Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩
          ((BitVec.ofNat 64 (tbl2 b2).length + 1#64) * 1024#64)
      obtain ⟨eOff, heOff_den, heOff_val⟩ := den_vec8AddWordProc deltaW b2Off
      have heOff_eq : natOfWords eOff = addrTbl2 b2 + (1024 + 1024 * (tbl2 b2).length) := by
        have hd0 : (deltaW 0).toNat = 1024 + 1024 * (tbl2 b2).length := by
          simp only [deltaW, Fin.mk_zero, Function.update_self]; exact hdelta_toNat
        rw [heOff_val, hb2Off_val, hd0, Nat.mod_eq_of_lt heOff_sum_lt]
      let hdrW : Fin 2 → Crypto.Word :=
        Function.update (Function.update (heapReadWords 2 le_2_1024 heap b2Off) ⟨0, by decide⟩ (BitVec.ofNat 64 gen2))
          ⟨1, by decide⟩ (BitVec.ofNat 64 (tbl2 b2).length + 1#64)
      have hhdrW0 : hdrW 0 = BitVec.ofNat 64 gen2 := by simp [hdrW]
      have hhdrW1 : hdrW 1 = BitVec.ofNat 64 ((tbl2 b2).length + 1) := by
        simp only [hdrW, Fin.mk_one, Function.update_self]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hcnt_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show 2 ^ wordBits = 2 ^ 64 from rfl]
        unfold paramK2 at hlt; omega
      obtain ⟨hT1', hL1a', hL1b', hT2', hT3'⟩ :=
        tbl2Models_append hT1 hL1a hL1b hT2 hT3 b2 v hlt eOff b2Off hdrW heOff_eq hb2Off_val hhdrW0 hhdrW1
      have hStore1 := den_heapStoreStmt 1024 le_1024_1024 eOff (wordsOfEntry v) heap
      have hStore2 := den_heapStoreStmt 2 le_2_1024 b2Off hdrW (heapWriteWords 1024 heap eOff (wordsOfEntry v))
      refine ⟨heapWriteWords 2 (heapWriteWords 1024 heap eOff (wordsOfEntry v)) b2Off hdrW, ?_,
        hT1', hL1a', hL1b', by simpa [tbl2', hlt] using hT2', hT3'⟩
      run_proc [buildTbl2InnerStepProc]
      rw [ite_eq_left (by decide)]
      rw [itree_bind_done_of_eq hEvalH2]; dsimp only
      rw [itree_bind_done_of_eq hb2Off_den]; dsimp only
      rw [itree_bind_done_of_eq hLoad2]; dsimp only
      simp only [↓reduceIte, bv_xor_eq_zero_iff, hcnt_upd, hcnt_snd]
      rw [ite_eq_left (hlt_iff.2 hlt)]
      simp only [show (1 : Crypto.Word) = 1#64 from rfl, show (1024 : Crypto.Word) = 1024#64 from rfl]
      rw [itree_bind_done_of_eq heOff_den]; dsimp only
      rw [itree_bind_done_of_eq hStore1]; dsimp only
      rw [itree_map_done_of_eq hStore2]; dsimp only [ITree.map, ITree.bind]
      rw [hnl]; rfl
    · refine ⟨heap, ?_, hT1, hL1a, hL1b, by simpa [tbl2', hlt] using hT2, hT3⟩
      run_proc [buildTbl2InnerStepProc]
      rw [ite_eq_left (by decide)]
      rw [itree_bind_done_of_eq hEvalH2]; dsimp only
      rw [itree_bind_done_of_eq hb2Off_den]; dsimp only
      rw [itree_bind_done_of_eq hLoad2]; dsimp only
      simp only [↓reduceIte, bv_xor_eq_zero_iff, hcnt_upd, hcnt_snd]
      rw [ite_eq_right (mt hlt_iff.1 hlt)]
      dsimp only [ITree.bind]
      simp only [hcnt_snd]
      rw [hnl]; rfl

lemma card_eLeaf32_le_pow41 : eLeaf32.card ≤ 2 ^ 41 := by
  rw [card_eLeaf32_eq]; decide

set_option maxHeartbeats 800000 in
lemma den_buildTbl2OuterStepProc
    (lenW ivW : Fin 8 → Crypto.Word) (gen2 gen3 : ℕ)
    (heap : Fin HeapSize → Crypto.Word)
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ))
    (L1a L1b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry)
    (hT1 : Tbl1Models heap tbl1) (hL1a : L1aModels heap L1a) (hL1b : L1bModels heap L1b)
    (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap tbl3 gen3)
    (hlen : natOfWords lenW = L1a.length) (hiv_le : natOfWords ivW ≤ L1a.length) :
    let iv := natOfWords ivW
    let tbl2' :=
      if hv : iv < L1a.length then
        Fin.foldl eLeaf32.card (fun tbl' (t : Fin eLeaf32.card) =>
          let e1 := (leafAt 32 12 t.1).1
          let b2 := h2OfEntry L1a[iv] e1
          let cur := tbl' b2
          if cur.length < paramK2 then Function.update tbl' b2 (cur ++ [L1a[iv]]) else tbl') tbl2
      else tbl2
    ∃ heap' ivW',
      ⟦buildTbl2OuterStepProc⟧ (lenW, fun _ => BitVec.ofNat 64 gen2, ()) (heap, ivW, ()) =
        .done (heap', ivW', ()) ∧
      natOfWords ivW' = (if iv < L1a.length then iv + 1 else iv) ∧
      Tbl1Models heap' tbl1 ∧ L1aModels heap' L1a ∧ L1bModels heap' L1b ∧
      Tbl2Models heap' tbl2' gen2 ∧ Tbl3Models heap' tbl3 gen3 := by
  intro iv tbl2'
  have hlt_den := den_vec8LtProc ivW lenW (fun _ => 0)
  by_cases hv : iv < L1a.length
  · set v : MitMEntry := L1a[iv]
    have hv_lt_cap : iv < paramCap1 := lt_of_lt_of_le hv hL1a.len_le
    have hiv_lt_len : natOfWords ivW < natOfWords lenW := by rw [hlen]; exact hv
    have hvOff_den := den_addrL1aProc ivW hv_lt_cap (fun _ => 0)
    obtain ⟨vOff, hvOff_eq, hvOff_val⟩ := hvOff_den
    have hv_lt459 : addrL1a iv < 2 ^ 459 := by
      have := addrL1a_end_lt hv_lt_cap
      have : baseL1b < 2 ^ 459 := by rw [baseL1b_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
      omega
    have hmv : mask459 vOff = addrL1a iv := by
      rw [mask459_eq_of_lt vOff (by rw [hvOff_val]; exact hv_lt459), hvOff_val]
    have hread_v : heapReadWords 1024 le_1024_1024 heap vOff = wordsOfEntry v := by
      funext j
      unfold heapReadWords
      exact (congrArg heap (Fin.ext (by dsimp; rw [hmv]))).trans (hL1a.entry iv hv j)
    let tblAt (k : ℕ) : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry :=
      Fin.foldl (min k eLeaf32.card) (fun tbl' (t : Fin (min k eLeaf32.card)) =>
        let e1 := (leafAt 32 12 t.1).1
        let b2 := h2OfEntry v e1
        let cur := tbl' b2
        if cur.length < paramK2 then Function.update tbl' b2 (cur ++ [v]) else tbl') tbl2
    let ltW : Fin 1 → Crypto.Word := fun _ => if natOfWords ivW < natOfWords lenW then 1#64 else 0#64
    let IState := (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) ×
      (Fin 32 → Crypto.Word) × (Fin 1024 → Crypto.Word) × (Fin 8 → Crypto.Word) ×
      (Fin 1 → Crypto.Word) × (Fin HeapSize → Crypto.Word) × (Fin 8 → Crypto.Word) × Unit
    let Inv (k : ℕ) (st : IState) : Prop :=
      st.1 = (fun _ => 0) ∧
      st.2.2.2.2.1 = wordsOfEntry v ∧
      st.2.2.2.2.2.1 = vOff ∧
      st.2.2.2.2.2.2.1 = ltW ∧
      st.2.2.2.2.2.2.2.2.1 = ivW ∧
      Tbl1Models st.2.2.2.2.2.2.2.1 tbl1 ∧
      L1aModels st.2.2.2.2.2.2.2.1 L1a ∧
      L1bModels st.2.2.2.2.2.2.2.1 L1b ∧
      Tbl2Models st.2.2.2.2.2.2.2.1 (tblAt k) gen2 ∧
      Tbl3Models st.2.2.2.2.2.2.2.1 tbl3 gen3 ∧
      (k < eLeaf32.card →
        st.2.2.2.1 = wordsOfLeaf (leafAt 32 12 k).1 ∧
        st.2.2.1 = (fun _ => BitVec.ofNat 64 (leafAt 32 12 k).2) ∧
        st.2.1 = (fun _ => 1#64)) ∧
      (eLeaf32.card ≤ k →
        st.2.2.2.1 = wordsOfLeaf (fun _ => 0) ∧
        st.2.2.1 = (fun _ => 0#64) ∧
        st.2.1 = (fun _ => 0#64))
    let stepFn : IState → Comp Arity.empty.withCoin.qsig IState := fun w' =>
      ITree.map (fun x =>
          (w'.1, x.2.2.2.1, x.2.2.1, x.2.1, w'.2.2.2.2.1, w'.2.2.2.2.2.1,
           w'.2.2.2.2.2.2.1, x.1, w'.2.2.2.2.2.2.2.2))
        (⟦buildTbl2InnerStepProc⟧ (w'.2.2.2.2.1, fun _ => BitVec.ofNat 64 gen2, ())
          (w'.2.2.2.2.2.2.2.1, w'.2.2.2.1, w'.2.2.1, w'.2.1, ()))
    have hstep : ∀ k < 2 ^ 41, ∀ st : IState, Inv k st →
        ∃ st', stepFn st = .done st' ∧ Inv (k + 1) st' := by
      intro k hk st ⟨hs1, hsv, hsoff, hslt, hsiv, h1, h2, h3, h4, h5, hlt_inv, hge_inv⟩
      by_cases hkc : k < eLeaf32.card
      · obtain ⟨he_eq, hwt_eq, hok_eq⟩ := hlt_inv hkc
        obtain ⟨hmem_k, hwt⟩ := (leafAt_bij 32 12).1 k (by rw [← eLeaf32]; exact hkc)
        have habs := (mem_leafSet_abs.1 hmem_k).1
        have hwt_le : (leafAt 32 12 k).2 ≤ 12 := by rw [hwt]; exact (mem_leafSet_abs.1 hmem_k).2
        obtain ⟨hp', hden, h1', h2', h3', h4', h5'⟩ :=
          den_buildTbl2InnerStepProc v gen2 gen3 st.2.2.2.2.2.2.2.1 tbl1 L1a L1b (tblAt k) tbl3
            h1 h2 h3 h4 h5 (leafAt 32 12 k).1 (leafAt 32 12 k).2 true habs hwt hwt_le
        have htbl_succ :
            (if (tblAt k (h2OfEntry v (leafAt 32 12 k).1)).length < paramK2 then
              Function.update (tblAt k) (h2OfEntry v (leafAt 32 12 k).1)
                (tblAt k (h2OfEntry v (leafAt 32 12 k).1) ++ [v])
             else tblAt k) = tblAt (k + 1) := by
          have hmin1 : min k eLeaf32.card = k := Nat.min_eq_left (by omega)
          have hmin2 : min (k + 1) eLeaf32.card = k + 1 := Nat.min_eq_left (by omega)
          dsimp only [tblAt]
          simp only [hmin1, hmin2, Fin.foldl_succ_last, Fin.val_castSucc, Fin.val_last, Fin.val_cast]
        have hok_next := nextLeaf_ok_eq_decide 32 12 k (by rw [← eLeaf32]; exact hkc)
        refine ⟨(st.1,
            fun _ => if (nextLeaf 32 12 (leafAt 32 12 k).1 (leafAt 32 12 k).2).2.2 then 1#64 else 0#64,
            fun _ => BitVec.ofNat 64 (nextLeaf 32 12 (leafAt 32 12 k).1 (leafAt 32 12 k).2).2.1,
            wordsOfLeaf (nextLeaf 32 12 (leafAt 32 12 k).1 (leafAt 32 12 k).2).1,
            st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, hp', st.2.2.2.2.2.2.2.2), ?_, ?_⟩
        · dsimp only [stepFn]; rw [hsv, he_eq, hwt_eq, hok_eq]; simp only [↓reduceIte] at hden; rw [hden]; rfl
        · refine ⟨hs1, hsv, hsoff, hslt, hsiv, h1', h2', h3',
            by simpa only [↓reduceIte, htbl_succ] using h4', h5', ?_, ?_⟩
          · intro hlt1
            have hok_t : (nextLeaf 32 12 (leafAt 32 12 k).1 (leafAt 32 12 k).2).2.2 = true := by
              rw [hok_next.1]; simp [show k + 1 < (leafSet 32 12).card by rw [← eLeaf32]; exact hlt1]
            exact ⟨by rw [leafAt_succ_fst], by rw [leafAt_succ_snd], by simp [hok_t]⟩
          · intro hge1
            have hkeq : k + 1 = (leafSet 32 12).card := by rw [← eLeaf32]; omega
            obtain ⟨hz1, hz2⟩ := hok_next.2 hkeq
            have hok_f : (nextLeaf 32 12 (leafAt 32 12 k).1 (leafAt 32 12 k).2).2.2 = false := by
              rw [hok_next.1]; simp [show ¬(k + 1 < (leafSet 32 12).card) by omega]
            exact ⟨by rw [hz1], by rw [hz2], by simp [hok_f]⟩
      · obtain ⟨he_eq, hwt_eq, hok_eq⟩ := hge_inv (by omega)
        obtain ⟨hp', hden, h1', h2', h3', h4', h5'⟩ :=
          den_buildTbl2InnerStepProc v gen2 gen3 st.2.2.2.2.2.2.2.1 tbl1 L1a L1b (tblAt k) tbl3
            h1 h2 h3 h4 h5 (fun _ => 0) 0 false (fun _ => by simp)
            (by simp [hammingWt]) (by decide)
        have htbl_eq : tblAt (k + 1) = tblAt k := by
          have h1m : min k eLeaf32.card = eLeaf32.card := Nat.min_eq_right (by omega)
          have h2m : min (k + 1) eLeaf32.card = eLeaf32.card := Nat.min_eq_right (by omega)
          dsimp only [tblAt]; simp only [h1m, h2m, Fin.val_cast]
        refine ⟨(st.1, fun _ => 0#64, fun _ => BitVec.ofNat 64 0, wordsOfLeaf (fun _ => 0),
            st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, hp', st.2.2.2.2.2.2.2.2),
          ?_, hs1, hsv, hsoff, hslt, hsiv, h1', h2', h3',
          by simpa only [Bool.false_eq_true, ↓reduceIte, htbl_eq] using h4', h5',
          fun hlt1 => by omega, fun _ => ⟨rfl, rfl, rfl⟩⟩
        dsimp only [stepFn]; rw [hsv, he_eq, hwt_eq, hok_eq]; simp only [Bool.false_eq_true, ↓reduceIte] at hden
        rw [hden]; rfl
    have h0 : Inv 0 (fun _ => 0, Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1,
        fun _ => 0, fun _ => 0, wordsOfEntry v, vOff, ltW, heap, ivW, ()) := by
      have h0_card : 0 < eLeaf32.card := by rw [card_eLeaf32_eq]; decide
      refine ⟨rfl, rfl, rfl, rfl, rfl, hT1, hL1a, hL1b,
        by simp only [tblAt, Nat.zero_min, Fin.foldl_zero]; exact hT2, hT3, ?_, fun h => by omega⟩
      intro _
      exact ⟨rfl, rfl, funext fun j => by fin_cases j; rfl⟩
    obtain ⟨st', hloop, hinv'⟩ := forM_inv (m := 2 ^ 41) stepFn Inv hstep h0
    rcases st' with ⟨one', ok', wt', e1', v', vOff', lt', hp', ivF', ⟨⟩⟩
    obtain ⟨hone_eq, _, _, _, hivF_eq, hT1', hL1a', hL1b', hT2', hT3', _, _⟩ := hinv'
    dsimp only at hone_eq hivF_eq hT1' hL1a' hL1b' hT2' hT3'
    have htbl_fin : tblAt (2 ^ 41) = tbl2' := by
      have hmin : min (2 ^ 41) eLeaf32.card = eLeaf32.card := Nat.min_eq_right card_eLeaf32_le_pow41
      dsimp only [tblAt, tbl2']
      simp only [hv, ↓reduceDIte, hmin, Fin.val_cast]
      rfl
    have hiv_succ_lt : natOfWords ivW + 1 < 2 ^ 512 := by
      have h2 : paramCap1 < 2 ^ 512 := by unfold paramCap1; exact Nat.pow_lt_pow_right (by decide) (by decide)
      omega
    obtain ⟨ivW', hivW'_den, hivW'_val⟩ :=
      den_vec8AddWordProc (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1#64) ivW
    have hivW'_eq : natOfWords ivW' = iv + 1 := by
      have h1 : (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1#64 0).toNat = 1 := by decide
      rw [hivW'_val, h1, Nat.mod_eq_of_lt hiv_succ_lt]
    have hLoadV := den_heapLoadStmt 1024 le_1024_1024 vOff heap (fun _ => 0)
    refine ⟨hp', ivW', ?_, by simp [hv, hivW'_eq], hT1', hL1a', hL1b',
      by rw [← htbl_fin]; exact hT2', hT3'⟩
    run_proc [buildTbl2OuterStepProc]
    rw [itree_bind_done_of_eq hlt_den]; dsimp only
    rw [ite_eq_left (by simp [hiv_lt_len])]
    rw [itree_bind_done_of_eq hvOff_eq]; dsimp only
    rw [itree_bind_done_of_eq hLoadV]; dsimp only
    rw [hread_v]
    dsimp only [Kind.Val, Shape.Val]
    let cont : IState → Comp Arity.empty.withCoin.qsig
        ((Fin 1 → Crypto.Word) × (Fin HeapSize → Crypto.Word) × (Fin 8 → Crypto.Word) × Unit) :=
      fun a => ITree.map (fun a_1 => (a.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.1, a_1.1, a.2.2.2.2.2.2.2.2.2))
        (⟦vec8AddWordProc⟧ (Function.update a.1 ⟨0, by decide⟩ 1#64, ()) (a.2.2.2.2.2.2.2.2.1, ()))
    have hstep_bind :
        ITree.map (fun x : (Fin 1 → Crypto.Word) × (Fin HeapSize → Crypto.Word) × (Fin 8 → Crypto.Word) × Unit => x.2)
          ((forM (fun (_ : Fin (2 ^ 41)) (x_1 : IState) => stepFn x_1)
            (fun _ => 0, Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1,
              fun _ => 0, fun _ => 0, wordsOfEntry v, vOff, ltW, heap, ivW, ())).bind cont) =
          .done (hp', ivW', ()) := by
      rw [itree_bind_done_of_eq hloop]; dsimp only [cont]
      rw [hone_eq, hivF_eq, itree_map_done_of_eq hivW'_den]; rfl
    exact hstep_bind
  · have hnot_lt : ¬(natOfWords ivW < natOfWords lenW) := by rw [hlen]; exact hv
    refine ⟨heap, ivW, ?_, by simp only [hv, ↓reduceIte]; rfl, hT1, hL1a, hL1b, by simpa [tbl2', hv] using hT2, hT3⟩
    run_proc [buildTbl2OuterStepProc]
    rw [itree_bind_done_of_eq hlt_den]; dsimp only
    rw [ite_eq_right (by simp [hnot_lt])]; rfl

theorem den_buildTbl2Proc
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (lenW : Fin 8 → Crypto.Word) (gen2 gen3 : ℕ)
    (heap : Fin HeapSize → Crypto.Word)
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ))
    (L1a L1b : List MitMEntry)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry)
    (hT1 : Tbl1Models heap tbl1) (hL1a : L1aModels heap L1a) (hL1b : L1bModels heap L1b)
    (hT2 : Tbl2Models heap (fun _ => []) gen2) (hT3 : Tbl3Models heap tbl3 gen3)
    (hlen : natOfWords lenW = L1a.length) :
    ∃ heap',
      ⟦buildTbl2Proc⟧ (lenW, fun _ => BitVec.ofNat 64 gen2, ()) (heap, ()) = .done (heap', ()) ∧
      Tbl1Models heap' tbl1 ∧ L1aModels heap' L1a ∧ L1bModels heap' L1b ∧
      Tbl2Models heap' (buildTbl2 A L1a) gen2 ∧ Tbl3Models heap' tbl3 gen3 := by
  let tblAt (k : ℕ) : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry :=
    (L1a.take k).foldl (fun tbl v =>
      Fin.foldl eLeaf32.card (fun tbl' (t : Fin eLeaf32.card) =>
        let e1 := (leafAt 32 12 t.1).1
        let b2 := h2OfEntry v e1
        let cur := tbl' b2
        if cur.length < paramK2 then Function.update tbl' b2 (cur ++ [v]) else tbl') tbl)
      (fun _ => [])
  let RState := (Fin HeapSize → Crypto.Word) × (Fin 8 → Crypto.Word) × Unit
  let Inv (k : ℕ) (st : RState) : Prop :=
    Tbl1Models st.1 tbl1 ∧
    L1aModels st.1 L1a ∧
    L1bModels st.1 L1b ∧
    Tbl2Models st.1 (tblAt k) gen2 ∧
    Tbl3Models st.1 tbl3 gen3 ∧
    natOfWords st.2.1 = min k L1a.length
  let bodyStep : RState → Comp Arity.empty.withCoin.qsig RState := fun w' =>
    ⟦buildTbl2OuterStepProc⟧ (lenW, fun _ => BitVec.ofNat 64 gen2, ()) (w'.1, w'.2.1, ())
  have hstep : ∀ k < 2 ^ 373, ∀ st : RState, Inv k st →
      ∃ st', bodyStep st = .done st' ∧ Inv (k + 1) st' := by
    intro k _ st ⟨h1, h2, h3, h4, h5, hiv⟩
    have hiv_le : natOfWords st.2.1 ≤ L1a.length := by rw [hiv]; exact Nat.min_le_right _ _
    obtain ⟨hp', ivW', hden, hiv', h1', h2', h3', h4', h5'⟩ :=
      den_buildTbl2OuterStepProc lenW st.2.1 gen2 gen3 st.1 tbl1 L1a L1b (tblAt k) tbl3
        h1 h2 h3 h4 h5 hlen hiv_le
    refine ⟨(hp', ivW', ()), hden, h1', h2', h3', ?_, h5', ?_⟩
    · by_cases hkl : k < L1a.length
      · have hiv_eq : natOfWords st.2.1 = k := by rw [hiv]; exact Nat.min_eq_left (by omega)
        have htake : L1a.take (k + 1) = L1a.take k ++ [L1a[k]] := List.take_succ_eq_append_getElem hkl
        have htbl_eq : tblAt (k + 1) =
            Fin.foldl eLeaf32.card (fun tbl' (t : Fin eLeaf32.card) =>
              let e1 := (leafAt 32 12 t.1).1
              let b2 := h2OfEntry L1a[k] e1
              let cur := tbl' b2
              if cur.length < paramK2 then Function.update tbl' b2 (cur ++ [L1a[k]]) else tbl')
              (tblAt k) := by
          dsimp only [tblAt]; rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [htbl_eq]
        simpa only [hiv_eq, hkl, ↓reduceDIte] using h4'
      · have hiv_eq : natOfWords st.2.1 = L1a.length := by rw [hiv]; exact Nat.min_eq_right (by omega)
        have htbl_eq : tblAt (k + 1) = tblAt k := by
          dsimp only [tblAt]
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [htbl_eq]
        simpa only [hiv_eq, lt_irrefl, ↓reduceDIte] using h4'
    · rw [hiv', hiv]
      by_cases hkl : k < L1a.length
      · simp [Nat.min_eq_left (by omega : k ≤ L1a.length), hkl]
      · simp [Nat.min_eq_right (by omega : L1a.length ≤ k),
          Nat.min_eq_right (by omega : L1a.length ≤ k + 1)]
  have hL1 : ∀ base, base + 2 ^ 56 ≤ 2 ^ 373 → ∀ st : RState, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) x => bodyStep x) st = .done st' ∧ Inv (base + 2 ^ 56) st' :=
    fun base hb st hst => forM_inv bodyStep (fun k x => Inv (base + k) x)
      (fun k hk x hx => by obtain ⟨x', h1, h2⟩ := hstep (base + k) (by omega) x hx; exact ⟨x', h1, by rwa [Nat.add_assoc] at h2⟩)
      (by simpa using hst)
  have hL2 : ∀ base, base + 2 ^ 112 ≤ 2 ^ 373 → ∀ st : RState, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) (x1 : RState) =>
        forM (fun (_ : Fin (2 ^ 56)) x2 => bodyStep x2) x1) st = .done st' ∧ Inv (base + 2 ^ 112) st' := by
    intro base hb st hst
    have hp : (2 ^ 56 : ℕ) * 2 ^ 56 = 2 ^ 112 := by rw [← pow_add]
    have h := forM_nest_step (A := 2 ^ 56) (B := 2 ^ 56) (M := 2 ^ 373) _ Inv hL1 base (by rw [hp]; exact hb) hst
    rw [hp] at h; exact h
  have hL3 : ∀ base, base + 2 ^ 168 ≤ 2 ^ 373 → ∀ st : RState, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) (x1 : RState) =>
        forM (fun (_ : Fin (2 ^ 56)) (x2 : RState) =>
          forM (fun (_ : Fin (2 ^ 56)) x3 => bodyStep x3) x2) x1) st = .done st' ∧ Inv (base + 2 ^ 168) st' := by
    intro base hb st hst
    have hp : (2 ^ 56 : ℕ) * 2 ^ 112 = 2 ^ 168 := by rw [← pow_add]
    have h := forM_nest_step (A := 2 ^ 56) (B := 2 ^ 112) (M := 2 ^ 373) _ Inv hL2 base (by rw [hp]; exact hb) hst
    rw [hp] at h; exact h
  have hL4 : ∀ base, base + 2 ^ 224 ≤ 2 ^ 373 → ∀ st : RState, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) (x1 : RState) =>
        forM (fun (_ : Fin (2 ^ 56)) (x2 : RState) =>
          forM (fun (_ : Fin (2 ^ 56)) (x3 : RState) =>
            forM (fun (_ : Fin (2 ^ 56)) x4 => bodyStep x4) x3) x2) x1) st = .done st' ∧ Inv (base + 2 ^ 224) st' := by
    intro base hb st hst
    have hp : (2 ^ 56 : ℕ) * 2 ^ 168 = 2 ^ 224 := by rw [← pow_add]
    have h := forM_nest_step (A := 2 ^ 56) (B := 2 ^ 168) (M := 2 ^ 373) _ Inv hL3 base (by rw [hp]; exact hb) hst
    rw [hp] at h; exact h
  have hL5 : ∀ base, base + 2 ^ 280 ≤ 2 ^ 373 → ∀ st : RState, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) (x1 : RState) =>
        forM (fun (_ : Fin (2 ^ 56)) (x2 : RState) =>
          forM (fun (_ : Fin (2 ^ 56)) (x3 : RState) =>
            forM (fun (_ : Fin (2 ^ 56)) (x4 : RState) =>
              forM (fun (_ : Fin (2 ^ 56)) x5 => bodyStep x5) x4) x3) x2) x1) st = .done st' ∧ Inv (base + 2 ^ 280) st' := by
    intro base hb st hst
    have hp : (2 ^ 56 : ℕ) * 2 ^ 224 = 2 ^ 280 := by rw [← pow_add]
    have h := forM_nest_step (A := 2 ^ 56) (B := 2 ^ 224) (M := 2 ^ 373) _ Inv hL4 base (by rw [hp]; exact hb) hst
    rw [hp] at h; exact h
  have hL6 : ∀ base, base + 2 ^ 336 ≤ 2 ^ 373 → ∀ st : RState, Inv base st →
      ∃ st', forM (fun (_ : Fin (2 ^ 56)) (x1 : RState) =>
        forM (fun (_ : Fin (2 ^ 56)) (x2 : RState) =>
          forM (fun (_ : Fin (2 ^ 56)) (x3 : RState) =>
            forM (fun (_ : Fin (2 ^ 56)) (x4 : RState) =>
              forM (fun (_ : Fin (2 ^ 56)) (x5 : RState) =>
                forM (fun (_ : Fin (2 ^ 56)) x6 => bodyStep x6) x5) x4) x3) x2) x1) st = .done st' ∧ Inv (base + 2 ^ 336) st' := by
    intro base hb st hst
    have hp : (2 ^ 56 : ℕ) * 2 ^ 280 = 2 ^ 336 := by rw [← pow_add]
    have h := forM_nest_step (A := 2 ^ 56) (B := 2 ^ 280) (M := 2 ^ 373) _ Inv hL5 base (by rw [hp]; exact hb) hst
    rw [hp] at h; exact h
  let OState := (Fin 8 → Crypto.Word) × (Fin HeapSize → Crypto.Word) × Unit
  let swapO : OState → RState := fun w' => (w'.2.1, w'.1, ())
  have hidR : ∀ (w' : RState) (t : Comp Arity.empty.withCoin.qsig RState),
      ITree.map (fun x : RState => (x.1, x.2.1, w'.2.2)) t = t := by
    intro w' t
    have hfun : (fun x : RState => (x.1, x.2.1, w'.2.2)) = id := by
      funext ⟨_, _, ⟨⟩⟩; rfl
    rw [hfun]; exact ITree.map_id t
  have hR_eta : ∀ (w' : RState), (w'.1, w'.2.1, ()) = w' := fun ⟨_, _, ⟨⟩⟩ => rfl
  have h0 : Inv 0 (swapO (fun _ => 0, heap, ())) := by
    refine ⟨hT1, hL1a, hL1b, by simpa [tblAt] using hT2, hT3, ?_⟩
    simp [swapO, natOfWords_8]
  have hL7 : ∃ st' : OState,
      forM (fun (_ : Fin (2 ^ 37)) (w' : OState) =>
        ITree.map (fun x : RState => (x.2.1, x.1, w'.2.2))
          (forM (fun (_ : Fin (2 ^ 56)) (x1 : RState) =>
            forM (fun (_ : Fin (2 ^ 56)) (x2 : RState) =>
              forM (fun (_ : Fin (2 ^ 56)) (x3 : RState) =>
                forM (fun (_ : Fin (2 ^ 56)) (x4 : RState) =>
                  forM (fun (_ : Fin (2 ^ 56)) (x5 : RState) =>
                    forM (fun (_ : Fin (2 ^ 56)) (x6 : RState) => bodyStep x6) x5) x4) x3) x2) x1)
            (swapO w')))
        (fun _ => 0, heap, ()) = .done st' ∧
      Inv (2 ^ 373) (swapO st') := by
    have h := forM_nested_inv (A := 2 ^ 37) (B := 2 ^ 336)
      (fun w' : OState =>
        ITree.map (fun x : RState => (x.2.1, x.1, w'.2.2))
          (forM (fun (_ : Fin (2 ^ 56)) (x1 : RState) =>
            forM (fun (_ : Fin (2 ^ 56)) (x2 : RState) =>
              forM (fun (_ : Fin (2 ^ 56)) (x3 : RState) =>
                forM (fun (_ : Fin (2 ^ 56)) (x4 : RState) =>
                  forM (fun (_ : Fin (2 ^ 56)) (x5 : RState) =>
                    forM (fun (_ : Fin (2 ^ 56)) (x6 : RState) => bodyStep x6) x5) x4) x3) x2) x1)
            (swapO w')))
      (fun k w' => Inv k (swapO w'))
      (fun a ha w' hw' => by
        have hadd_mul : a * 2 ^ 336 + 2 ^ 336 = (a + 1) * 2 ^ 336 := by ring
        have hba : a * 2 ^ 336 + 2 ^ 336 ≤ 2 ^ 373 := by
          rw [hadd_mul]
          calc (a + 1) * 2 ^ 336 ≤ 2 ^ 37 * 2 ^ 336 := Nat.mul_le_mul_right _ ha
            _ = 2 ^ 373 := by rw [← pow_add]
        obtain ⟨r', hr', hinv'⟩ := hL6 (a * 2 ^ 336) hba (swapO w') hw'
        refine ⟨(r'.2.1, r'.1, w'.2.2), ?_, ?_⟩
        · rw [hr']; rfl
        · have hsw : swapO (r'.2.1, r'.1, w'.2.2) = r' := by rcases r' with ⟨_, _, ⟨⟩⟩; rfl
          rw [hsw]; simpa [hadd_mul] using hinv')
      h0
    have hp7 : (2 ^ 37 : ℕ) * 2 ^ 336 = 2 ^ 373 := by rw [← pow_add]
    rw [hp7] at h; exact h
  run_proc [buildTbl2Proc]
  obtain ⟨st', hloop, hinv'⟩ := hL7
  have hfn_eq :
      (fun (_ : Fin (2 ^ 37)) (w' : OState) =>
        ITree.map (fun x => (x.2.1, x.1, w'.2.2))
          (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
            ITree.map (fun x => (x.1, x.2.1, w'.2.2))
              (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                ITree.map (fun x => (x.1, x.2.1, w'.2.2))
                  (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                    ITree.map (fun x => (x.1, x.2.1, w'.2.2))
                      (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                        ITree.map (fun x => (x.1, x.2.1, w'.2.2))
                          (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                            ITree.map (fun x => (x.1, x.2.1, w'.2.2))
                              (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                                ITree.map (fun x => (x.1, x.2.1, w'.2.2)) (bodyStep w'))
                                (w'.1, w'.2.1, ())))
                            (w'.1, w'.2.1, ())))
                        (w'.1, w'.2.1, ())))
                    (w'.1, w'.2.1, ())))
                (w'.1, w'.2.1, ())))
            (w'.2.1, w'.1, ()))) =
      (fun (_ : Fin (2 ^ 37)) (w' : OState) =>
        ITree.map (fun x => (x.2.1, x.1, w'.2.2))
          (forM (fun (_ : Fin (2 ^ 56)) (x1 : RState) =>
            forM (fun (_ : Fin (2 ^ 56)) (x2 : RState) =>
              forM (fun (_ : Fin (2 ^ 56)) (x3 : RState) =>
                forM (fun (_ : Fin (2 ^ 56)) (x4 : RState) =>
                  forM (fun (_ : Fin (2 ^ 56)) (x5 : RState) =>
                    forM (fun (_ : Fin (2 ^ 56)) (x6 : RState) => bodyStep x6) x5) x4) x3) x2) x1)
            (swapO w'))) := by
    funext _ w'
    apply congrArg (ITree.map _)
    apply congrArg (fun f => forM f (swapO w'))
    funext _ x1; rw [hidR, hR_eta]
    apply congrArg (fun f => forM f x1)
    funext _ x2; rw [hidR, hR_eta]
    apply congrArg (fun f => forM f x2)
    funext _ x3; rw [hidR, hR_eta]
    apply congrArg (fun f => forM f x3)
    funext _ x4; rw [hidR, hR_eta]
    apply congrArg (fun f => forM f x4)
    funext _ x5; rw [hidR, hR_eta]
    apply congrArg (fun f => forM f x5)
    funext _ x6; rw [hidR]
  have hloop_eq :
      forM (fun (_ : Fin (2 ^ 37)) (w' : OState) =>
        ITree.map (fun x => (x.2.1, x.1, w'.2.2))
          (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
            ITree.map (fun x => (x.1, x.2.1, w'.2.2))
              (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                ITree.map (fun x => (x.1, x.2.1, w'.2.2))
                  (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                    ITree.map (fun x => (x.1, x.2.1, w'.2.2))
                      (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                        ITree.map (fun x => (x.1, x.2.1, w'.2.2))
                          (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                            ITree.map (fun x => (x.1, x.2.1, w'.2.2))
                              (forM (fun (_ : Fin (2 ^ 56)) (w' : RState) =>
                                ITree.map (fun x => (x.1, x.2.1, w'.2.2)) (bodyStep w'))
                                (w'.1, w'.2.1, ())))
                            (w'.1, w'.2.1, ())))
                        (w'.1, w'.2.1, ())))
                    (w'.1, w'.2.1, ())))
                (w'.1, w'.2.1, ())))
            (w'.2.1, w'.1, ())))
        (fun _ => 0, heap, ()) = ITree.done st' := by
    rw [hfn_eq]; exact hloop
  have htbl_fin : tblAt (2 ^ 373) = buildTbl2 A L1a := by
    dsimp only [tblAt, buildTbl2]
    rw [List.take_of_length_le (show L1a.length ≤ 2 ^ 373 from hL1a.len_le)]
  rcases st' with ⟨iv', hp', ⟨⟩⟩
  refine ⟨hp', ?_, hinv'.1, hinv'.2.1, hinv'.2.2.1,
    by rw [← htbl_fin]; exact hinv'.2.2.2.1, hinv'.2.2.2.2.1⟩
  dsimp only [bodyStep] at hloop_eq
  dsimp only [Kind.Val, Shape.Val]
  exact congrArg (ITree.map (fun a : OState => a.2)) hloop_eq

lemma litHeapOk_buildTbl2InnerStepProc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E buildTbl2InnerStepProc := by
  unfold buildTbl2InnerStepProc
  simp only [LitHeapOk, true_and, and_true,
    litHeapOk_of_primFree _ primFree_evalH2Proc,
    litHeapOk_of_primFree _ primFree_addrTbl2Proc,
    litHeapOk_of_primFree _ primFree_vec8AddWordProc,
    litHeapOk_of_primFree _ (primFree_nextLeafProc 32 12)]
  refine ⟨litHeapOk_heapLoadStmt 2 le_2_1024 _ ?_,
    litHeapOk_heapStoreStmt 1024 le_1024_1024 _ ?_,
    litHeapOk_heapStoreStmt 2 le_2_1024 _ ?_⟩ <;>
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slotsWith,
    mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

lemma litHeapOk_buildTbl2OuterStepProc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E buildTbl2OuterStepProc := by
  unfold buildTbl2OuterStepProc
  simp only [LitHeapOk, true_and, and_true,
    litHeapOk_of_primFree _ primFree_vec8LtProc,
    litHeapOk_of_primFree _ primFree_addrL1aProc,
    litHeapOk_of_primFree _ primFree_vec8AddWordProc]
  refine ⟨litHeapOk_heapLoadStmt 1024 le_1024_1024 _ ?_,
    litHeapOk_buildTbl2InnerStepProc _ ?_⟩ <;>
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slots, LoopArgs.slotsWith,
    withCounter_w, mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

lemma litHeapOk_buildTbl2Proc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E buildTbl2Proc := by
  unfold buildTbl2Proc
  simp only [LitHeapOk]
  refine litHeapOk_buildTbl2OuterStepProc _ ?_
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slots, LoopArgs.slotsWith,
    withCounter_w, mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

theorem heapStatic_buildTbl2InnerStepProc :
    HeapStatic buildTbl2InnerStepProc (2 ^ 21) (2 ^ 21) (2 ^ 50) 4096 0 := by
  have h1 := heapStatic_of_procStatic static_evalH2Proc primFree_evalH2Proc
  have h2 := heapStatic_of_procStatic static_addrTbl2Proc primFree_addrTbl2Proc
  have h3 := heapStatic_of_procStatic static_vec8AddWordProc primFree_vec8AddWordProc
  have h4 := heapStatic_of_procStatic (static_nextLeafProc 32 12 (by omega) (by omega))
    (primFree_nextLeafProc 32 12)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold buildTbl2InnerStepProc
    simp only [heapLoadStmt, heapStoreStmt, heapWork, static, cond_same']
    grw [h1.copies, h2.copies, h3.copies, h4.copies]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max', ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold buildTbl2InnerStepProc
    simp only [heapLoadStmt, heapStoreStmt, heapWork, static, cond_same']
    grw [h1.ops, h2.ops, h3.ops, h4.ops]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max', ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold buildTbl2InnerStepProc; simp only [static]; norm_num
  · unfold buildTbl2InnerStepProc; simp only [static]; decide
  · unfold buildTbl2InnerStepProc
    simp only [h1.ancillas, h2.ancillas, h3.ancillas, h4.ancillas, static]
  · unfold buildTbl2InnerStepProc; simp only [static]

theorem heapStatic_buildTbl2OuterStepProc :
    HeapStatic buildTbl2OuterStepProc (2 ^ 63) (2 ^ 63) (2 ^ 54) 4096 0 := by
  have h1 := heapStatic_of_procStatic static_vec8LtProc primFree_vec8LtProc
  have h2 := heapStatic_of_procStatic static_addrL1aProc primFree_addrL1aProc
  have h3 := heapStatic_of_procStatic static_vec8AddWordProc primFree_vec8AddWordProc
  have hi := heapStatic_buildTbl2InnerStepProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold buildTbl2OuterStepProc
    simp only [heapLoadStmt, heapWork, static, cond_same']
    grw [h1.copies, h2.copies, h3.copies, hi.copies]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max', ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold buildTbl2OuterStepProc
    simp only [heapLoadStmt, heapWork, static, cond_same']
    grw [h1.ops, h2.ops, h3.ops, hi.ops]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max', ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold buildTbl2OuterStepProc; simp only [static]; norm_num
  · unfold buildTbl2OuterStepProc; simp only [static]; decide
  · unfold buildTbl2OuterStepProc
    simp only [h1.ancillas, h2.ancillas, h3.ancillas, hi.ancillas, static]
  · unfold buildTbl2OuterStepProc; simp only [static]

theorem heapStatic_buildTbl2Proc :
    HeapStatic buildTbl2Proc (2 ^ 437) (2 ^ 437) (2 ^ 60) 8192 0 := by
  have hs := heapStatic_buildTbl2OuterStepProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold buildTbl2Proc
    simp only [heapWork, static, Nat.cast_zero, zero_add]
    grw [hs.copies]
    simp only [← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    exact nest7_37_56_copies (E := 64)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) rfl
  · unfold buildTbl2Proc
    simp only [heapWork, static]
    grw [hs.ops]
    simp only [← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    exact nest7_37_56_any (E := 64)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl
  · unfold buildTbl2Proc
    generalize buildTbl2OuterStepProc = body at hs ⊢
    simp only [static]
    have := hs.peak; omega
  · unfold buildTbl2Proc
    generalize buildTbl2OuterStepProc = body at hs ⊢
    simp only [static]
    have := hs.stack; omega
  · unfold buildTbl2Proc; simp only [hs.ancillas, static]
  · unfold buildTbl2Proc; simp only [static]

end QL.MLKEMn256.QuantumBacktrack
