/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.QuantumBacktrack.RepMitMAnalysis
public import QL.MLKEMn256.MLKEMDirectAmplification
public import QL.MLKEMn256.MLKEMEpisodicMain
public import Crypto.Lang.Program
public import Crypto.Lang.Laws
public import Crypto.Words.Vector
import Crypto.Lang.Tactic

/-!
# Constant-Time Huge-Heap Access Primitives, `vec 8` Arithmetic, and Coin Sampling

Provides the low-level executable building blocks for `RepMitMProgram.lean`:
1. **`HeapSize := 2 ^ 460`** and **`mask459`**: masks an 8-word (`512`-bit) offset into `[0, 2 ^ 459)`
   so every `W ≤ 1024`-word access stays unconditionally inside `[0, HeapSize)`.
2. **`heapLoadPrim W hW`** and **`heapStorePrim W hW`**: `Crypto.Lang.Prim`s using `Atom.ald` + `Code.whileNot`
   that read/write `W` words at `heap[mask459 off ..+ W]` in `≤ 120 + 6 * W` machine steps on any
   `Layout.env` where `heap`'s base address is a literal `< 2 ^ 64` (independent of `HeapSize = 2 ^ 460`!).
3. **`vec 8` (`512`-bit) exact arithmetic procedures**: zero, set-constant, add-word, add-`vec 8`,
   multiply-by-`m < 2^32`-and-add-word, and `< B` comparison, with exact `Crypto.natOfWords` specs.
4. **`drawCoinsProc m`**: draws `m` uniform 64-bit words via `Adjoin.coin` with exact `Comp.val` = `avgFin`.
-/

public section

namespace QL.MLKEMn256.QuantumBacktrack

open Crypto Crypto.Lang Crypto.Asm Crypto.Comp Crypto.Quantum
open Prog (Store awt)

/-! ### Part 1: `HeapSize` and `mask459` -/

/-- Total flat RAM heap size: `2 ^ 460` 64-bit words (holds `tbl1`, `L1_a`, `L1_b`, `tbl2`, `tbl3`). -/
@[expose] abbrev HeapSize : ℕ := 2 ^ 460

/-- Mask an 8-word (`512`-bit) offset to its low `459` bits (`< 2 ^ 459`). -/
@[expose] def mask459Words (off : Fin 8 → Crypto.Word) : Fin 8 → Crypto.Word :=
  fun i => if i.1 = 7 then off 7 &&& 0x7FF#64 else off i

@[expose] def mask459 (off : Fin 8 → Crypto.Word) : ℕ :=
  natOfWords (mask459Words off)

lemma natOfWords_8 (w : Fin 8 → Crypto.Word) :
    natOfWords w =
      (w 0).toNat + 2 ^ 64 * ((w 1).toNat + 2 ^ 64 * ((w 2).toNat + 2 ^ 64 *
        ((w 3).toNat + 2 ^ 64 * ((w 4).toNat + 2 ^ 64 * ((w 5).toNat + 2 ^ 64 *
          ((w 6).toNat + 2 ^ 64 * (w 7).toNat)))))) := by
  simp only [natOfWords, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one,
    wordsNum, mul_zero, add_zero, wordBits]
  rfl

lemma toNat_and_0x7FF (x : Crypto.Word) : (x &&& 0x7FF#64).toNat = x.toNat % 2048 := by
  have h : (0x7FF#64 : Crypto.Word) = BitVec.ofNat 64 (2 ^ 11 - 1) := by decide
  rw [h, BitVec.toNat_and, BitVec.toNat_ofNat]
  change x.toNat &&& (2 ^ 11 - 1) = x.toNat % 2 ^ 11
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 11

lemma mask459_lt (off : Fin 8 → Crypto.Word) : mask459 off < 2 ^ 459 := by
  unfold mask459 natOfWords
  have hsplit : List.ofFn (mask459Words off) =
      List.ofFn (fun i : Fin 7 => off i.castSucc) ++ [off 7 &&& 0x7FF#64] := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    by_cases hi : i < 7
    · simp only [hi, ↓reduceDIte, mask459Words, show ¬(i = 7) by omega, ↓reduceIte, Fin.castSucc_mk]
    · have hi7 : i = 7 := by simp at h1; omega
      subst hi7
      simp [mask459Words]
  rw [hsplit, wordsNum_append_single, List.length_ofFn]
  have hlo : wordsNum (List.ofFn fun i : Fin 7 => off i.castSucc) < 2 ^ 448 := by
    simpa [List.length_ofFn] using wordsNum_lt (List.ofFn fun i : Fin 7 => off i.castSucc)
  have hhi : (off 7 &&& 0x7FF#64).toNat < 2 ^ 11 := by
    rw [toNat_and_0x7FF]; exact Nat.mod_lt _ (by omega)
  have hpow : 2 ^ (64 * 7) * 2 ^ 11 = 2 ^ 459 := by rw [← Nat.pow_add]
  have hmul : 2 ^ (64 * 7) * (off 7 &&& 0x7FF#64).toNat + 2 ^ (64 * 7) ≤ 2 ^ (64 * 7) * 2 ^ 11 := by
    have : (off 7 &&& 0x7FF#64).toNat + 1 ≤ 2 ^ 11 := hhi
    calc 2 ^ (64 * 7) * (off 7 &&& 0x7FF#64).toNat + 2 ^ (64 * 7)
        = 2 ^ (64 * 7) * ((off 7 &&& 0x7FF#64).toNat + 1) := by ring
      _ ≤ 2 ^ (64 * 7) * 2 ^ 11 := Nat.mul_le_mul_left _ this
  calc wordsNum (List.ofFn fun i : Fin 7 => off i.castSucc) + 2 ^ (64 * 7) * (off 7 &&& 0x7FF#64).toNat
      < 2 ^ (64 * 7) + 2 ^ (64 * 7) * (off 7 &&& 0x7FF#64).toNat := Nat.add_lt_add_right hlo _
    _ ≤ 2 ^ 459 := by rw [Nat.add_comm, ← hpow]; exact hmul

lemma mask459_eq_of_lt (off : Fin 8 → Crypto.Word) (h : natOfWords off < 2 ^ 459) :
    mask459 off = natOfWords off := by
  unfold mask459
  congr 1
  funext i
  unfold mask459Words
  split_ifs with hi
  · have hi7 : i = 7 := Fin.ext hi
    subst hi7
    apply BitVec.eq_of_toNat_eq
    rw [toNat_and_0x7FF]
    have hsplit : List.ofFn off = List.ofFn (fun i : Fin 7 => off i.castSucc) ++ [off 7] := by
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      by_cases hj : j < 7
      · simp [hj]
      · have hj7 : j = 7 := by simp at h1; omega
        subst hj7; simp
    have h7 : (off 7).toNat < 2048 := by
      unfold natOfWords at h
      rw [hsplit, wordsNum_append_single, List.length_ofFn] at h
      have hge : 2 ^ (64 * 7) * (off 7).toNat < 2 ^ (64 * 7) * 2048 := by
        have hpow : 2 ^ (64 * 7) * 2048 = 2 ^ 459 := by
          change 2 ^ 448 * 2 ^ 11 = 2 ^ 459; rw [← Nat.pow_add]
        rw [hpow]; exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
      exact Nat.lt_of_mul_lt_mul_left hge
    exact Nat.mod_eq_of_lt h7
  · rfl

lemma mask459_add_lt (off : Fin 8 → Crypto.Word) {W : ℕ} (hW : W ≤ 1024) :
    mask459 off + W < HeapSize := by
  have hlt := mask459_lt off
  have hW_lt : W < 2 ^ 459 := hW.trans_lt (by
    calc 1024 = 2 ^ 10 := by decide
      _ < 2 ^ 459 := Nat.pow_lt_pow_right (by decide) (by decide))
  have hpow : 2 ^ 459 + 2 ^ 459 = HeapSize := by
    unfold HeapSize; rw [show (460 : ℕ) = 459 + 1 from rfl, Nat.pow_succ]; ring
  calc mask459 off + W < 2 ^ 459 + 2 ^ 459 := Nat.add_lt_add hlt hW_lt
    _ = HeapSize := hpow

/-! ### Part 2: Low-Level `Asm` Helpers for `heapLoadPrim` and `heapStorePrim` -/

private lemma readWords_cons_eq (mem : ℕ → Crypto.Word) (base k : ℕ) :
    readWords mem base (k + 1) = mem base :: readWords mem (base + 1) k := by
  unfold readWords
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero, Function.comp_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  congr 1; omega

private lemma readWords_eq_ofFn {n : ℕ} (mem : ℕ → Crypto.Word) (base : ℕ) (f : Fin n → Crypto.Word)
    (hf : ∀ j : Fin n, mem (base + j.1) = f j) :
    readWords mem base n = List.ofFn f := by
  induction n generalizing base with
  | zero => simp [readWords]
  | succ n ih =>
    rw [readWords_cons_eq, List.ofFn_succ]
    congr 1
    · simpa using hf 0
    · exact ih (base + 1) (fun j => f j.succ) (fun j => by
        have := hf j.succ
        simpa [Fin.val_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)

/-- Fast-path check: is a `Loc` a literal memory base `< 2 ^ 64`? -/
@[expose] def locSmallLitBase : Loc → Option ℕ
  | .mem (.lit b) => if b < 2 ^ 64 then some b else none
  | _ => none

/-- Sequential composition of a list of `Code` statements. -/
@[expose] def codeSeqs {Ω Ξ : Type} : List (Code Ω Ξ) → Code Ω Ξ
  | [] => .skip
  | [c] => c
  | c :: cs => .seq c (codeSeqs cs)

private lemma avoids_codeSeqs {Ω Ξ : Type} {q h} {cs : List (Code Ω Ξ)}
    (hcs : ∀ c ∈ cs, c.Avoids q h) : (codeSeqs cs).Avoids q h := by
  induction cs with
  | nil => simp [codeSeqs]
  | cons c cs ih =>
    cases cs with
    | nil => exact hcs c (by simp)
    | cons c' cs' =>
      simp only [codeSeqs, Code.Avoids]
      exact ⟨hcs c (by simp), ih fun x hx => hcs x (by simp [hx])⟩

/-- Helper: `Code.Runs` for a single atom followed by `c`. -/
private lemma runs_atom_seq {Ω Ξ : Type} {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {M : WriteSet} {w : ℕ}
    {u : Atom} {c : Code Ω Ξ} {C : Store} {α : Type} {a : α} {Q : α → Store → ℕ → Prop}
    (hu : u.WritesInside M C)
    (hc : c.Runs Θ p M w (u.act C) (.done a) (after (u.steps C) Q)) :
    (Code.seq (.atom u) c).Runs Θ p M w C (.done a) Q :=
  Code.Runs.seq' (s := .done ()) (k := fun _ => .done a)
    (P := fun _ D n => D = u.act C ∧ n = u.steps C)
    (Code.Runs.atom hu ⟨rfl, rfl⟩)
    (fun _ D n ⟨hD, hn⟩ => hD ▸ hn ▸ hc)

/-- Helper: `Code.Runs` for `whileNot t body` with loop invariant `I : ℕ → Store → ℕ → Prop`
taking `R` rounds. -/
private lemma runs_whileNot {Ω Ξ : Type} {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {M : WriteSet} {w : ℕ}
    {t : Test} {body : Code Ω Ξ} {C : Store} {α : Type} {a : α} {Q : α → Store → ℕ → Prop}
    (I : ℕ → Store → ℕ → Prop) (R : ℕ)
    (hstart : I 0 C 0)
    (hround : ∀ i < R, ∀ D n, I i D n →
      ¬t.Holds D ∧ body.Runs Θ p M w D (.done ()) (fun _ E m => I (i + 1) E (n + (t.size + m + 1))))
    (hexit : ∀ D n, I R D n → t.Holds D ∧ Q a D (n + t.size)) :
    (Code.whileNot t body).Runs Θ p M w C (.done a) Q := by
  suffices h : ∀ r i D n, i + r = R → I i D n →
      (Code.whileNot t body).Runs Θ p M w D (.done a) (after n Q) from
    (h R 0 C 0 (Nat.zero_add R) hstart).mono fun _ _ _ hQ => by simpa [after] using hQ
  intro r
  induction r with
  | zero =>
    rintro i D n rfl hi
    obtain ⟨ht, hQ⟩ := hexit D n hi
    exact Code.Runs.loop_exit ht hQ
  | succ r ih =>
    intro i D n hir hi
    obtain ⟨ht, hbody⟩ := hround i (by omega) D n hi
    refine Code.Runs.loop_body' (s := .done ()) (k := fun _ => .done a) ht hbody
      (fun _ E m hI _ => ?_)
      (fun _ _ _ _ hna => absurd trivial hna)
    have hrec := ih (i + 1) E (n + (t.size + m + 1)) (by omega) hI
    exact hrec.mono fun _ F k hF => by
      simp only [after, Test.size] at hF ⊢
      have heq : n + (t.size + m + 1 + k) = n + (t.size + m + 1) + k := by omega
      rwa [heq]

/-- Clean version of `runs_whileNot` with a decreasing natural measure `μ : Store → ℕ`. -/
private lemma runs_whileNot_wf {Ω Ξ : Type} {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {M : WriteSet} {w : ℕ}
    {t : Test} {body : Code Ω Ξ} {C : Store} {α : Type} {a : α} {Q : α → Store → ℕ → Prop}
    (μ : Store → ℕ) (I : Store → ℕ → Prop)
    (hstart : I C 0)
    (hzero : ∀ D n, I D n → μ D = 0 → t.Holds D ∧ Q a D (n + t.size))
    (hpos : ∀ D n, I D n → 0 < μ D →
      ¬t.Holds D ∧ body.Runs Θ p M w D (.done ()) (fun _ E m => μ E < μ D ∧ I E (n + (t.size + m + 1)))) :
    (Code.whileNot t body).Runs Θ p M w C (.done a) Q := by
  suffices h : ∀ k D n, μ D ≤ k → I D n →
      (Code.whileNot t body).Runs Θ p M w D (.done a) (after n Q) from
    (h (μ C) C 0 le_rfl hstart).mono fun _ _ _ hQ => by simpa [after] using hQ
  intro k
  induction k with
  | zero =>
    intro D n hμ hI
    obtain ⟨ht, hQ⟩ := hzero D n hI (by omega)
    exact Code.Runs.loop_exit ht hQ
  | succ k ih =>
    intro D n hμ hI
    by_cases h0 : μ D = 0
    · obtain ⟨ht, hQ⟩ := hzero D n hI h0
      exact Code.Runs.loop_exit ht hQ
    · obtain ⟨ht, hbody⟩ := hpos D n hI (by omega)
      refine Code.Runs.loop_body' (s := .done ()) (k := fun _ => .done a) ht hbody
        (fun _ E m ⟨hlt, hIE⟩ _ => ?_)
        (fun _ _ _ _ hna => absurd trivial hna)
      have hrec := ih E (n + (t.size + m + 1)) (by omega) hIE
      exact hrec.mono fun _ F s hF => by
        simp only [after, Test.size] at hF ⊢
        have heq : n + (t.size + m + 1 + s) = n + (t.size + m + 1) + s := by omega
        rwa [heq]

/-! #### Phase 1: Copy `off[0..7]` with word-7 masked `& 0x7FF` to `E.top`, then `ald` -/

/-- Copy `k` words from `a_src` to `a_dst` using `d0` (unrolled straight-line `Code`). -/
@[expose] def copyUnrolledCode {Ω Ξ : Type} (d0 a_src a_dst : ℕ) : ℕ → Code Ω Ξ
  | 0 => .skip
  | k + 1 =>
    codeSeqs [
      .atom (.ld d0 (.reg a_src)),
      .atom (.st (.reg a_dst) (.reg d0)),
      .atom (.aadd a_src (.lit 1#64)),
      .atom (.aadd a_dst (.lit 1#64)),
      copyUnrolledCode d0 a_src a_dst k
    ]

private lemma avoids_copyUnrolledCode {Ω Ξ : Type} {q h} (d0 a_src a_dst k : ℕ) :
    (copyUnrolledCode (Ω := Ω) (Ξ := Ξ) d0 a_src a_dst k).Avoids q h := by
  induction k with
  | zero => simp [copyUnrolledCode]
  | succ k ih =>
    unfold copyUnrolledCode
    exact avoids_codeSeqs (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                              rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [ih])

/-- Exact execution of `copyUnrolledCode d0 a_src a_dst k` when `[dst, dst + k)` is disjoint from
`[src, src + k)` and lies inside `M.mem`. -/
private lemma runs_copyUnrolledCode {Ω Ξ : Type} {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {M : WriteSet} {w : ℕ}
    (d0 a_src a_dst k : ℕ) (hne : a_src ≠ a_dst)
    (hd0 : d0 ∈ M.regs) (hsrc : a_src ∈ M.aregs) (hdst : a_dst ∈ M.aregs) :
    ∀ (C : Store),
      (∀ i < k, C.aregs a_dst + i ∈ M.mem) →
      (∀ i < k, ∀ j < k, C.aregs a_dst + i ≠ C.aregs a_src + j) →
      (copyUnrolledCode d0 a_src a_dst k).Runs Θ p M w C (.done ())
        (fun _ D n =>
          n = 4 * k ∧
          D.aregs a_src = C.aregs a_src + k ∧
          D.aregs a_dst = C.aregs a_dst + k ∧
          (∀ a, a ≠ a_src → a ≠ a_dst → D.aregs a = C.aregs a) ∧
          (∀ i < k, D.mem (C.aregs a_dst + i) = C.mem (C.aregs a_src + i)) ∧
          (∀ v, (∀ i < k, v ≠ C.aregs a_dst + i) → D.mem v = C.mem v)) := by
  induction k with
  | zero =>
    intro C _ _
    exact Code.Runs.skip ⟨rfl, rfl, rfl, fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl⟩
  | succ k ih =>
    intro C hmem hdisj
    unfold copyUnrolledCode codeSeqs
    refine runs_atom_seq (u := .ld d0 (.reg a_src)) hd0 ?_
    refine runs_atom_seq (u := .st (.reg a_dst) (.reg d0)) (by simpa using hmem 0 (by omega)) ?_
    refine runs_atom_seq (u := .aadd a_src (.lit 1#64)) hsrc ?_
    refine runs_atom_seq (u := .aadd a_dst (.lit 1#64)) hdst ?_
    set C1 := (((C.setReg d0 (C.mem (C.aregs a_src))).write (C.aregs a_dst)
      [C.mem (C.aregs a_src)]).setAddr a_src (C.aregs a_src + 1)).setAddr a_dst (C.aregs a_dst + 1)
    have hC1_src : C1.aregs a_src = C.aregs a_src + 1 := by
      simp [C1, Store.setAddr, Store.write, Store.setReg, Function.update_of_ne hne]
    have hC1_dst : C1.aregs a_dst = C.aregs a_dst + 1 := by
      simp [C1, Store.setAddr, Store.write, Store.setReg]
    have hC1_other : ∀ a, a ≠ a_src → a ≠ a_dst → C1.aregs a = C.aregs a := by
      intro a h1 h2
      simp [C1, Store.setAddr, Store.write, Store.setReg, Function.update_of_ne h1, Function.update_of_ne h2]
    have hC1_mem_0 : C1.mem (C.aregs a_dst) = C.mem (C.aregs a_src) := by
      simp [C1, Store.setAddr, Store.write, Store.setReg, writeAt]
    have hC1_mem_ne : ∀ v, v ≠ C.aregs a_dst → C1.mem v = C.mem v := by
      intro v hv
      simp only [C1, Store.setAddr, Store.write, Store.setReg]
      exact writeAt_outside _ _ _ (by simp; omega)
    have hC1_act : Atom.act (.aadd a_dst (.lit 1#64)) (Atom.act (.aadd a_src (.lit 1#64))
        (Atom.act (.st (.reg a_dst) (.reg d0)) (Atom.act (.ld d0 (.reg a_src)) C))) = C1 := by
      simp [C1, Atom.act, Store.setAddr, Store.write, Store.setReg, BitVec.toNat_ofNat, wordBits,
        Function.update_of_ne hne.symm]
    rw [hC1_act]
    have hsub := ih C1
      (fun i hi => by rw [hC1_dst, Nat.add_assoc]; exact hmem (1 + i) (by omega))
      (fun i hi j hj => by
        rw [hC1_dst, hC1_src, Nat.add_assoc, Nat.add_assoc]
        exact hdisj (1 + i) (by omega) (1 + j) (by omega))
    refine hsub.mono fun _ D n ⟨hn, hds, hdd, hdo, hdm_in, hdm_out⟩ => ?_
    simp only [after, Atom.steps]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hds, hC1_src]; omega
    · rw [hdd, hC1_dst]; omega
    · intro a h1 h2; rw [hdo a h1 h2, hC1_other a h1 h2]
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, Nat.add_zero]
        have hne_i : ∀ j < k, C.aregs a_dst ≠ C1.aregs a_dst + j := by
          intro j _; rw [hC1_dst]; omega
        rw [hdm_out _ hne_i, hC1_mem_0]
      | succ i =>
        have h1 := hdm_in i (by omega)
        rw [hC1_dst, hC1_src] at h1
        have heq1 : C.aregs a_dst + 1 + i = C.aregs a_dst + (i + 1) := by omega
        have heq2 : C.aregs a_src + 1 + i = C.aregs a_src + (i + 1) := by omega
        rw [heq1, heq2] at h1
        rw [h1, hC1_mem_ne _ (by
          have := hdisj 0 (by omega) (i + 1) hi
          omega)]
    · intro v hv
      have hv_rest : ∀ i < k, v ≠ C1.aregs a_dst + i := by
        intro i hi; rw [hC1_dst]; have := hv (i + 1) (by omega); omega
      rw [hdm_out v hv_rest, hC1_mem_ne v (by simpa using hv 0 (by omega))]

/-- Opaque constant `2 ^ 459` used as the address-register bound witness for `Atom.ald`
(kept non-`abbrev` so `Prog.awt` / `Prog.wt` never unfolds `Acc.rec` on a 459-bit numeral!). -/
@[expose] def bound459 : ℕ := 2 ^ 459

lemma bound459_eq : bound459 = 2 ^ 459 := rfl

lemma awt_bound459_le : awt bound459 ≤ 8 := by
  have hwt : Prog.wt bound459 ≤ 8 :=
    Prog.wt_le_iff.2 ⟨by decide, by rw [bound459_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)⟩
  unfold Prog.awt; omega

/-- Phase 1 code: copies words `0..6` of `off` into `E.top[0..6]`, masks word `7` with `0x7FF`
into `E.top[7]`, loads `B` (`= bound459`) into `a_end` (as the `Atom.ald` address witness),
and loads `mask459 off` into `a_ptr`. -/
@[expose] def loadMask459Code {Ω Ξ : Type} (d0 a_ptr a_src a_dst a_end : ℕ) (b_off b_top : AOp)
    (B : ℕ := bound459) : Code Ω Ξ :=
  codeSeqs [
    .atom (.acopy a_src b_off),
    .atom (.acopy a_dst b_top),
    copyUnrolledCode d0 a_src a_dst 7,
    .atom (.ld d0 (.reg a_src)),
    .atom (.op .and d0 (.reg d0) (.lit 0x7FF#64)),
    .atom (.st (.reg a_dst) (.reg d0)),
    .atom (.acopy a_end (.lit B)),
    .atom (.ald a_ptr b_top (.lit 8))
  ]

private lemma avoids_loadMask459Code {Ω Ξ : Type} {q h} (d0 a_ptr a_src a_dst a_end : ℕ)
    (b_off b_top : AOp) (B : ℕ := bound459) :
    (loadMask459Code (Ω := Ω) (Ξ := Ξ) d0 a_ptr a_src a_dst a_end b_off b_top B).Avoids q h := by
  unfold loadMask459Code
  refine avoids_codeSeqs fun c hc => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | simp | exact avoids_copyUnrolledCode ..

/-- Phase 2 code: adds `b_heap` to `a_ptr`.
- Fast path (`b_heap = .lit base`, `base < 2^64`): single `aadd a_ptr (.lit base)` (1 step!).
- Generic fallback (any other `b_heap`): `whileNot` loop transferring `a_ptr` onto `b_heap`. -/
@[expose] def addBaseCode {Ω Ξ : Type} (d0 a_ptr a_src : ℕ) (b_heap : AOp) : Code Ω Ξ :=
  match b_heap with
  | .lit b =>
    if b < 2 ^ 64 then
      .atom (.aadd a_ptr (.lit (BitVec.ofNat 64 b)))
    else
      codeSeqs [
        .atom (.acopy a_src (.reg a_ptr)),
        .atom (.acopy a_ptr b_heap),
        .whileNot (.eq (.reg a_src) (.lit 0)) (codeSeqs [
          .atom (.aget d0 (.reg a_src)),
          .ite (.zero d0) (.atom (.mov d0 (.lit (BitVec.ofNat 64 (2 ^ 64 - 1))))) .skip,
          .atom (.aadd a_ptr (.reg d0)),
          .atom (.asub a_src (.reg d0))
        ])
      ]
  | _ =>
    codeSeqs [
      .atom (.acopy a_src (.reg a_ptr)),
      .atom (.acopy a_ptr b_heap),
      .whileNot (.eq (.reg a_src) (.lit 0)) (codeSeqs [
        .atom (.aget d0 (.reg a_src)),
        .ite (.zero d0) (.atom (.mov d0 (.lit (BitVec.ofNat 64 (2 ^ 64 - 1))))) .skip,
        .atom (.aadd a_ptr (.reg d0)),
        .atom (.asub a_src (.reg d0))
      ])
    ]

private lemma avoids_addBaseCode {Ω Ξ : Type} {q h} (d0 a_ptr a_src : ℕ) (b_heap : AOp) :
    (addBaseCode (Ω := Ω) (Ξ := Ξ) d0 a_ptr a_src b_heap).Avoids q h := by
  have hfb : (codeSeqs [
        .atom (.acopy a_src (.reg a_ptr)),
        .atom (.acopy a_ptr b_heap),
        .whileNot (.eq (.reg a_src) (.lit 0)) (codeSeqs [
          .atom (.aget d0 (.reg a_src)),
          .ite (.zero d0) (.atom (.mov d0 (.lit (BitVec.ofNat 64 (2 ^ 64 - 1))))) .skip,
          .atom (.aadd a_ptr (.reg d0)),
          .atom (.asub a_src (.reg d0))
        ])
      ] : Code Ω Ξ).Avoids q h := by
    refine avoids_codeSeqs fun c hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · simp
    · simp
    · simp only [Code.whileNot, Code.Avoids]
      refine avoids_codeSeqs fun c' hc' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl <;> simp
  unfold addBaseCode
  cases b_heap with
  | reg r => exact hfb
  | lit b => dsimp only; split_ifs <;> [simp; exact hfb]

/-- Cost bound for `addBaseCode`: literally `1` on the fast path! -/
@[expose] def addBaseCost (b_heap : AOp) (memBound : ℕ) : ℕ :=
  match b_heap with
  | .lit b => if b < 2 ^ 64 then 1 else 20 + 2 * awt memBound + 16 * (2 ^ 459 / (2 ^ 64 - 1) + 2)
  | _ => 20 + 2 * awt memBound + 16 * (2 ^ 459 / (2 ^ 64 - 1) + 2)

/-- Execution proof for the generic fallback of `addBaseCode` (when `a_ptr < 2^459` and `b_heap ≤ memBound`). -/
private lemma runs_addBaseFallback {Ω Ξ : Type} {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {M : WriteSet} {w : ℕ}
    (d0 a_ptr a_src : ℕ) (hne : a_ptr ≠ a_src) (b_heap : AOp) (memBound : ℕ)
    (hd0 : d0 ∈ M.regs) (hptr : a_ptr ∈ M.aregs) (hsrc : a_src ∈ M.aregs)
    (hb_ne_src : b_heap ≠ .reg a_src) (hb_ne_ptr : b_heap ≠ .reg a_ptr)
    (C : Store) (hptr_lt : C.aregs a_ptr < 2 ^ 459) (hb_le : b_heap.eval C.aregs ≤ memBound)
    (hptr_le : C.aregs a_ptr ≤ memBound) :
    (codeSeqs [
      .atom (.acopy a_src (.reg a_ptr)),
      .atom (.acopy a_ptr b_heap),
      .whileNot (.eq (.reg a_src) (.lit 0)) (codeSeqs [
        .atom (.aget d0 (.reg a_src)),
        .ite (.zero d0) (.atom (.mov d0 (.lit (BitVec.ofNat 64 (2 ^ 64 - 1))))) .skip,
        .atom (.aadd a_ptr (.reg d0)),
        .atom (.asub a_src (.reg d0))
      ])
    ]).Runs Θ p M w C (.done ())
      (fun _ D n =>
        n ≤ 20 + 2 * awt memBound + 16 * (2 ^ 459 / (2 ^ 64 - 1) + 2) ∧
        D.aregs a_ptr = b_heap.eval C.aregs + C.aregs a_ptr ∧
        (∀ a, a ≠ a_ptr → a ≠ a_src → D.aregs a = C.aregs a) ∧
        D.mem = C.mem) := by
  unfold codeSeqs
  refine runs_atom_seq (u := .acopy a_src (.reg a_ptr)) hsrc ?_
  refine runs_atom_seq (u := .acopy a_ptr b_heap) hptr ?_
  set C1 := (C.setAddr a_src (C.aregs a_ptr)).setAddr a_ptr (b_heap.eval (C.setAddr a_src (C.aregs a_ptr)).aregs)
  have hb_eq : b_heap.eval (C.setAddr a_src (C.aregs a_ptr)).aregs = b_heap.eval C.aregs := by
    cases b_heap with
    | lit => rfl
    | reg r =>
      have hr : r ≠ a_src := fun h => hb_ne_src (congrArg _ h)
      simp [Store.setAddr, Function.update_of_ne hr]
  have hC1_ptr : C1.aregs a_ptr = b_heap.eval C.aregs := by
    simp only [C1, Store.setAddr, Function.update_self]; exact hb_eq
  have hC1_src : C1.aregs a_src = C.aregs a_ptr := by
    simp [C1, Store.setAddr, Function.update_of_ne hne.symm]
  have hC1_other : ∀ a, a ≠ a_ptr → a ≠ a_src → C1.aregs a = C.aregs a := by
    intro a h1 h2; simp [C1, Store.setAddr, Function.update_of_ne h1, Function.update_of_ne h2]
  have hC1_mem : C1.mem = C.mem := rfl
  -- Measure: `μ D = 2 * (D.aregs a_src / (2^64 - 1)) + if D.aregs a_src % (2^64 - 1) = 0 then 0 else 1`
  -- Wait: even simpler! Each step takes `d0 := rem % 2^64` (if nonzero) or `2^64 - 1` (if `rem % 2^64 = 0`).
  -- Define `chunks (x : ℕ) : ℕ := 2 * (x / (2 ^ 64 - 1)) + if x % (2 ^ 64 - 1) = 0 then 0 else 1`?
  -- Better: `chunks (x : ℕ) : ℕ := (x / 2 ^ 64) * 2 + if x % 2 ^ 64 = 0 then 0 else 1`!
  -- Check:
  --  - If `x = 0`: `chunks 0 = 0`.
  --  - If `x % 2^64 ≠ 0`: `x' = x - x % 2^64`, so `x' / 2^64 = x / 2^64` and `x' % 2^64 = 0`, so `chunks x' = chunks x - 1`!
  --  - If `x > 0` and `x % 2^64 = 0`: `x = (q + 1) * 2^64`, `x' = x - (2^64 - 1) = q * 2^64 + 1`,
  --    so `x' / 2^64 = q = x / 2^64 - 1` and `x' % 2^64 = 1 ≠ 0`, so `chunks x' = 2*q + 1 = 2*(q+1) - 1 = chunks x - 1`!!
  -- EXACTLY DECREASES BY 1 EVERY SINGLE ROUND!!
  let chunks (x : ℕ) : ℕ := 2 * (x / 2 ^ 64) + if x % 2 ^ 64 = 0 then 0 else 1
  let I (D : Store) (n : ℕ) : Prop :=
    D.aregs a_ptr + D.aregs a_src = b_heap.eval C.aregs + C.aregs a_ptr ∧
    n + 8 * chunks (D.aregs a_src) ≤ 8 * chunks (C.aregs a_ptr) ∧
    (∀ a, a ≠ a_ptr → a ≠ a_src → D.aregs a = C.aregs a) ∧
    D.mem = C.mem
  have hloop := runs_whileNot_wf (Θ := Θ) (p := p) (M := M) (w := w) (a := ())
    (t := .eq (.reg a_src) (.lit 0))
    (body := codeSeqs [
      .atom (.aget d0 (.reg a_src)),
      .ite (.zero d0) (.atom (.mov d0 (.lit (BitVec.ofNat 64 (2 ^ 64 - 1))))) .skip,
      .atom (.aadd a_ptr (.reg d0)),
      .atom (.asub a_src (.reg d0))
    ])
    (C := C1)
    (μ := fun D => chunks (D.aregs a_src))
    (I := I)
    (Q := fun _ D n =>
      n ≤ 1 + 8 * chunks (C.aregs a_ptr) ∧
      D.aregs a_ptr = b_heap.eval C.aregs + C.aregs a_ptr ∧
      (∀ a, a ≠ a_ptr → a ≠ a_src → D.aregs a = C.aregs a) ∧
      D.mem = C.mem)
    (⟨by rw [hC1_ptr, hC1_src], by rw [hC1_src]; omega, hC1_other, hC1_mem⟩)
    (fun D n ⟨hsum, hn, hoth, hmem⟩ hcz => by
      have hsrc0 : D.aregs a_src = 0 := by
        dsimp only [chunks] at hcz
        split_ifs at hcz <;> omega
      refine ⟨by simpa using hsrc0, ?_, by omega, hoth, hmem⟩
      simp only [Test.size]; omega)
    (fun D n ⟨hsum, hn, hoth, hmem⟩ hcp => by
      have hsrc_pos : 0 < D.aregs a_src := by
        by_contra h0; push_neg at h0
        have : D.aregs a_src = 0 := by omega
        simp [chunks, this] at hcp
      refine ⟨by simp [Test.Holds]; omega, ?_⟩
      unfold codeSeqs
      refine runs_atom_seq (u := .aget d0 (.reg a_src)) hd0 ?_
      set D1 := D.setReg d0 (BitVec.ofNat wordBits (D.aregs a_src))
      have hd0_val : (D1.regs d0).toNat = D.aregs a_src % 2 ^ 64 := by
        simp [D1, Store.setReg, wordBits]
      by_cases hmod : D.aregs a_src % 2 ^ 64 = 0
      · have hzero : Test.Holds (.zero d0) D1 := by
          simp only [Test.Holds]; apply BitVec.eq_of_toNat_eq; simpa [hd0_val] using hmod
        refine Code.Runs.seq' (s := .done ()) (k := fun _ => .done ())
          (P := fun _ E m => E = D1.setReg d0 (BitVec.ofNat 64 (2 ^ 64 - 1)) ∧ m = 2)
          (Code.Runs.ite_pos hzero (Code.Runs.atom hd0 ⟨rfl, rfl⟩)) ?_
        rintro _ E m ⟨rfl, rfl⟩
        refine runs_atom_seq (u := .aadd a_ptr (.reg d0)) hptr ?_
        refine Code.Runs.atom hsrc ?_
        simp only [after, Atom.steps, Atom.act, Test.size]
        set step : ℕ := 2 ^ 64 - 1
        have hstep_eq : (BitVec.ofNat 64 (2 ^ 64 - 1)).toNat = step := by decide
        have hD_ge : step < D.aregs a_src := by omega
        have hchunks_dec : chunks (D.aregs a_src - step) + 1 = chunks (D.aregs a_src) := by
          have hq : 1 ≤ D.aregs a_src / 2 ^ 64 := by omega
          have hdiv : (D.aregs a_src - step) / 2 ^ 64 = D.aregs a_src / 2 ^ 64 - 1 := by omega
          have hrem : (D.aregs a_src - step) % 2 ^ 64 = 1 := by omega
          simp only [chunks, hmod, hdiv, hrem, ↓reduceIte, show ¬((1 : ℕ) = 0) by omega]
          omega
        set D2 := (D1.setReg d0 (BitVec.ofNat 64 step)).setAddr a_ptr (D.aregs a_ptr + step)
        have hact : Atom.act (.asub a_src (.reg d0)) (Atom.act (.aadd a_ptr (.reg d0))
            (D1.setReg d0 (BitVec.ofNat 64 step))) =
            D2.setAddr a_src (D.aregs a_src - step) := by
          simp only [D2, D1, Atom.act, Store.setAddr, Store.setReg, Operand.eval_reg,
            Function.update_self, Function.update_of_ne hne.symm]
          rw [show (BitVec.ofNat 64 step).toNat = step from hstep_eq]
        change chunks ((Atom.act (.asub a_src (.reg d0)) (Atom.act (.aadd a_ptr (.reg d0))
            (D1.setReg d0 (BitVec.ofNat 64 step)))).aregs a_src) < chunks (D.aregs a_src) ∧
          I (Atom.act (.asub a_src (.reg d0)) (Atom.act (.aadd a_ptr (.reg d0))
            (D1.setReg d0 (BitVec.ofNat 64 step)))) _
        rw [hact]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [D2, Store.setAddr, Function.update_self]; omega
        · simp only [D2, Store.setAddr, Function.update_self, Function.update_of_ne hne,
            Function.update_of_ne hne.symm]; omega
        · simp only [D2, Store.setAddr, Function.update_self]; omega
        · intro a h1 h2
          simp only [D2, Store.setAddr, Function.update_of_ne h1, Function.update_of_ne h2, D1, Store.setReg]
          exact hoth a h1 h2
        · exact hmem
      · have hnz : ¬Test.Holds (.zero d0) D1 := by
          simp only [Test.Holds]; intro h0
          have := congrArg BitVec.toNat h0
          simp [hd0_val] at this; exact hmod this
        refine Code.Runs.seq' (s := .done ()) (k := fun _ => .done ())
          (P := fun _ E m => E = D1 ∧ m = 2)
          (Code.Runs.ite_neg hnz (Code.Runs.skip ⟨rfl, rfl⟩)) ?_
        rintro _ E m ⟨rfl, rfl⟩
        refine runs_atom_seq (u := .aadd a_ptr (.reg d0)) hptr ?_
        refine Code.Runs.atom hsrc ?_
        simp only [after, Atom.steps, Test.size]
        have hchunks_dec : chunks (D.aregs a_src - D.aregs a_src % 2 ^ 64) + 1 = chunks (D.aregs a_src) := by
          have hdiv : (D.aregs a_src - D.aregs a_src % 2 ^ 64) / 2 ^ 64 = D.aregs a_src / 2 ^ 64 := by omega
          have hrem : (D.aregs a_src - D.aregs a_src % 2 ^ 64) % 2 ^ 64 = 0 := by omega
          simp only [chunks, hmod, hdiv, hrem, ↓reduceIte]
        set D2 := D1.setAddr a_ptr (D.aregs a_ptr + D.aregs a_src % 2 ^ 64)
        have hact : Atom.act (.asub a_src (.reg d0)) (Atom.act (.aadd a_ptr (.reg d0)) D1) =
            D2.setAddr a_src (D.aregs a_src - D.aregs a_src % 2 ^ 64) := by
          simp [D2, D1, Atom.act, Store.setAddr, Store.setReg, wordBits, Function.update_of_ne hne.symm]
        rw [hact]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [D2, Store.setAddr, Function.update_self]; omega
        · simp only [D2, Store.setAddr, Function.update_self, Function.update_of_ne hne]
          have : D.aregs a_src % 2 ^ 64 ≤ D.aregs a_src := Nat.mod_le _ _
          omega
        · simp only [D2, Store.setAddr, Function.update_self]; omega
        · intro a h1 h2
          simp only [D2, Store.setAddr, Function.update_of_ne h1, Function.update_of_ne h2, D1, Store.setReg]
          exact hoth a h1 h2
        · exact hmem)
  refine hloop.mono fun _ D n ⟨hn, hptr', hoth, hmem⟩ => ?_
  simp only [after, Atom.steps, Atom.act, Operand.eval_reg]
  have hawt1 : awt (C.aregs a_ptr) ≤ awt memBound := Prog.awt_mono hptr_le
  have hawt2 : awt (b_heap.eval (C.setAddr a_src (C.aregs a_ptr)).aregs) ≤ awt memBound := by
    rw [hb_eq]; exact Prog.awt_mono hb_le
  have hch_le : chunks (C.aregs a_ptr) ≤ 2 * (2 ^ 459 / (2 ^ 64 - 1) + 2) := by
    dsimp only [chunks]
    set B : ℕ := 2 ^ 459 / (2 ^ 64 - 1)
    have h1 : C.aregs a_ptr / 2 ^ 64 ≤ B := by
      calc C.aregs a_ptr / 2 ^ 64 ≤ 2 ^ 459 / 2 ^ 64 := Nat.div_le_div_right hptr_lt.le
        _ ≤ B := Nat.div_le_div_left (by omega) (by omega)
    split_ifs <;> omega
  set B : ℕ := 2 ^ 459 / (2 ^ 64 - 1)
  refine ⟨by omega, hptr', hoth, hmem⟩

/-- Execution proof for `addBaseCode` (both fast path and fallback!). -/
private lemma runs_addBaseCode {Ω Ξ : Type} {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {M : WriteSet} {w : ℕ}
    (d0 a_ptr a_src : ℕ) (hne : a_ptr ≠ a_src) (b_heap : AOp) (memBound : ℕ)
    (hd0 : d0 ∈ M.regs) (hptr : a_ptr ∈ M.aregs) (hsrc : a_src ∈ M.aregs)
    (hb_ne_src : b_heap ≠ .reg a_src) (hb_ne_ptr : b_heap ≠ .reg a_ptr)
    (C : Store) (hptr_lt : C.aregs a_ptr < 2 ^ 459) (hb_le : b_heap.eval C.aregs ≤ memBound)
    (hptr_le : C.aregs a_ptr ≤ memBound) :
    (addBaseCode d0 a_ptr a_src b_heap).Runs Θ p M w C (.done ())
      (fun _ D n =>
        n ≤ addBaseCost b_heap memBound ∧
        D.aregs a_ptr = b_heap.eval C.aregs + C.aregs a_ptr ∧
        (∀ a, a ≠ a_ptr → a ≠ a_src → D.aregs a = C.aregs a) ∧
        D.mem = C.mem) := by
  unfold addBaseCode addBaseCost
  cases b_heap with
  | reg r => exact runs_addBaseFallback d0 a_ptr a_src hne (.reg r) memBound hd0 hptr hsrc hb_ne_src hb_ne_ptr C hptr_lt hb_le hptr_le
  | lit b =>
    dsimp only
    split_ifs with hb
    · refine Code.Runs.atom hptr ?_
      simp only [Atom.steps, Atom.act, Operand.eval_lit, Store.setAddr, Function.update_self,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
      exact ⟨le_rfl, Nat.add_comm _ _, fun a h1 _ => by simp [Function.update_of_ne h1], trivial⟩
    · exact runs_addBaseFallback d0 a_ptr a_src hne (.lit b) memBound hd0 hptr hsrc hb_ne_src hb_ne_ptr C hptr_lt hb_le hptr_le

/-! #### Phase 3: Copy `W` words in a `whileNot` loop (`O(1)` code size, `6 * W + O(1)` steps) -/

/-- Copy `W` words from `src_op` to `dst_op` using a `whileNot` loop (`W ≤ 1024`). -/
@[expose] def copyLoopCode {Ω Ξ : Type} (d0 a_src a_dst a_end : ℕ) (src_op dst_op : AOp) (W : ℕ) :
    Code Ω Ξ :=
  codeSeqs [
    .atom (.acopy a_src src_op),
    .atom (.acopy a_dst dst_op),
    .atom (.acopy a_end (.reg a_dst)),
    .atom (.aadd a_end (.lit (BitVec.ofNat 64 W))),
    .whileNot (.eq (.reg a_dst) (.reg a_end)) (codeSeqs [
      .atom (.ld d0 (.reg a_src)),
      .atom (.st (.reg a_dst) (.reg d0)),
      .atom (.aadd a_src (.lit 1#64)),
      .atom (.aadd a_dst (.lit 1#64))
    ])
  ]

private lemma avoids_copyLoopCode {Ω Ξ : Type} {q h} (d0 a_src a_dst a_end : ℕ) (src_op dst_op : AOp)
    (W : ℕ) :
    (copyLoopCode (Ω := Ω) (Ξ := Ξ) d0 a_src a_dst a_end src_op dst_op W).Avoids q h := by
  unfold copyLoopCode
  refine avoids_codeSeqs fun c hc => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp
  · simp only [Code.whileNot, Code.Avoids]
    refine avoids_codeSeqs fun c' hc' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl <;> simp

private lemma runs_copyLoopCode {Ω Ξ : Type} {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {M : WriteSet} {w : ℕ}
    (d0 a_src a_dst a_end : ℕ) (src_op dst_op : AOp) (W memBound : ℕ) (hW : W ≤ 1024)
    (h12 : a_src ≠ a_dst) (h13 : a_src ≠ a_end) (h23 : a_dst ≠ a_end)
    (hdst_ne_src : dst_op ≠ .reg a_src)
    (hd0 : d0 ∈ M.regs) (hsrc : a_src ∈ M.aregs) (hdst : a_dst ∈ M.aregs) (hend : a_end ∈ M.aregs)
    (C : Store)
    (hsrc_le : src_op.eval C.aregs ≤ memBound) (hdst_le : dst_op.eval C.aregs ≤ memBound)
    (hmem : ∀ i < W, dst_op.eval C.aregs + i ∈ M.mem)
    (hdisj : ∀ i < W, ∀ j < W, dst_op.eval C.aregs + i ≠ src_op.eval C.aregs + j) :
    (copyLoopCode d0 a_src a_dst a_end src_op dst_op W).Runs Θ p M w C (.done ())
      (fun _ D n =>
        n ≤ 5 + 3 * awt memBound + 6 * W ∧
        (∀ a, a ≠ a_src → a ≠ a_dst → a ≠ a_end → D.aregs a = C.aregs a) ∧
        (∀ i < W, D.mem (dst_op.eval C.aregs + i) = C.mem (src_op.eval C.aregs + i)) ∧
        (∀ v, (∀ i < W, v ≠ dst_op.eval C.aregs + i) → D.mem v = C.mem v)) := by
  unfold copyLoopCode codeSeqs
  refine runs_atom_seq (u := .acopy a_src src_op) hsrc ?_
  refine runs_atom_seq (u := .acopy a_dst dst_op) hdst ?_
  refine runs_atom_seq (u := .acopy a_end (.reg a_dst)) hend ?_
  refine runs_atom_seq (u := .aadd a_end (.lit (BitVec.ofNat 64 W))) hend ?_
  set src0 := src_op.eval C.aregs
  set dst0 := dst_op.eval C.aregs
  have hdst_eval : dst_op.eval (C.setAddr a_src src0).aregs = dst0 := by
    cases dst_op with
    | lit => rfl
    | reg r =>
      have hr : r ≠ a_src := fun h => hdst_ne_src (congrArg _ h)
      simp [dst0, Store.setAddr, Function.update_of_ne hr]
  set C1 := (((C.setAddr a_src src0).setAddr a_dst dst0).setAddr a_end dst0).setAddr a_end (dst0 + W)
  have hW_toNat : (BitVec.ofNat 64 W).toNat = W := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hC1_eq : ((((C.setAddr a_src src0).setAddr a_dst (dst_op.eval (C.setAddr a_src src0).aregs)).setAddr
      a_end (((C.setAddr a_src src0).setAddr a_dst (dst_op.eval (C.setAddr a_src src0).aregs)).aregs a_dst)).setAddr
      a_end (((((C.setAddr a_src src0).setAddr a_dst (dst_op.eval (C.setAddr a_src src0).aregs)).setAddr
        a_end (((C.setAddr a_src src0).setAddr a_dst (dst_op.eval (C.setAddr a_src src0).aregs)).aregs a_dst)).aregs a_end)
        + (BitVec.ofNat 64 W).toNat)) = C1 := by
    simp only [C1, Store.setAddr, Function.update_self, hW_toNat]
    have h1 : dst_op.eval (Function.update C.aregs a_src src0) = dst0 := hdst_eval
    rw [h1]
  rw [show Atom.act (.aadd a_end (.lit (BitVec.ofNat 64 W))) _ = C1 from by
    simpa only [Atom.act, Operand.eval_reg, Operand.eval_lit] using hC1_eq]
  have hC1_src : C1.aregs a_src = src0 := by
    simp [C1, Store.setAddr, Function.update_of_ne h13, Function.update_of_ne h12]
  have hC1_dst : C1.aregs a_dst = dst0 := by
    simp [C1, Store.setAddr, Function.update_of_ne h23]
  have hC1_end : C1.aregs a_end = dst0 + W := by simp [C1, Store.setAddr]
  have hC1_oth : ∀ a, a ≠ a_src → a ≠ a_dst → a ≠ a_end → C1.aregs a = C.aregs a := by
    intro a ha1 ha2 ha3
    simp [C1, Store.setAddr, Function.update_of_ne ha1, Function.update_of_ne ha2, Function.update_of_ne ha3]
  have hC1_mem : C1.mem = C.mem := rfl
  let I (i : ℕ) (D : Store) (n : ℕ) : Prop :=
    n = 6 * i ∧
    D.aregs a_src = src0 + i ∧
    D.aregs a_dst = dst0 + i ∧
    D.aregs a_end = dst0 + W ∧
    (∀ a, a ≠ a_src → a ≠ a_dst → a ≠ a_end → D.aregs a = C.aregs a) ∧
    (∀ j < i, D.mem (dst0 + j) = C.mem (src0 + j)) ∧
    (∀ v, (∀ j < i, v ≠ dst0 + j) → D.mem v = C.mem v)
  have hloop := runs_whileNot (Θ := Θ) (p := p) (M := M) (w := w) (a := ())
    (t := .eq (.reg a_dst) (.reg a_end))
    (body := codeSeqs [
      .atom (.ld d0 (.reg a_src)),
      .atom (.st (.reg a_dst) (.reg d0)),
      .atom (.aadd a_src (.lit 1#64)),
      .atom (.aadd a_dst (.lit 1#64))
    ])
    (C := C1) (I := I) (R := W)
    (Q := fun _ D n =>
      n = 6 * W + 1 ∧
      (∀ a, a ≠ a_src → a ≠ a_dst → a ≠ a_end → D.aregs a = C.aregs a) ∧
      (∀ i < W, D.mem (dst0 + i) = C.mem (src0 + i)) ∧
      (∀ v, (∀ i < W, v ≠ dst0 + i) → D.mem v = C.mem v))
    (⟨rfl, by rw [hC1_src, Nat.add_zero], by rw [hC1_dst, Nat.add_zero], hC1_end, hC1_oth,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => congrFun hC1_mem _⟩)
    (fun i hi D n ⟨hn, hds, hdd, hde, hdo, hdm_in, hdm_out⟩ => by
      refine ⟨by simp [Test.Holds, hdd, hde]; omega, ?_⟩
      unfold codeSeqs
      refine runs_atom_seq (u := .ld d0 (.reg a_src)) hd0 ?_
      refine runs_atom_seq (u := .st (.reg a_dst) (.reg d0)) (by
        simp only [Atom.WritesInside, Atom.act, Store.setReg, Operand.eval_reg, hdd]
        exact hmem i hi) ?_
      refine runs_atom_seq (u := .aadd a_src (.lit 1#64)) hsrc ?_
      refine Code.Runs.atom hdst ?_
      simp only [after, Atom.steps, Atom.act, Test.size, Store.setAddr, Store.write, Store.setReg,
        Operand.eval_reg, Operand.eval_lit, Function.update_self,
        Function.update_of_ne h12.symm, BitVec.toNat_ofNat, wordBits, show 1 % 2 ^ 64 = 1 by decide]
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change Function.update (Function.update D.aregs a_src (D.aregs a_src + 1)) a_dst (D.aregs a_dst + 1) a_src = _
        rw [Function.update_of_ne h12, Function.update_self, hds]; omega
      · change Function.update (Function.update D.aregs a_src (D.aregs a_src + 1)) a_dst (D.aregs a_dst + 1) a_dst = _
        rw [Function.update_self, hdd]; omega
      · change Function.update (Function.update D.aregs a_src (D.aregs a_src + 1)) a_dst (D.aregs a_dst + 1) a_end = _
        rw [Function.update_of_ne h23.symm, Function.update_of_ne h13.symm, hde]
      · intro a ha1 ha2 ha3
        change Function.update (Function.update D.aregs a_src (D.aregs a_src + 1)) a_dst (D.aregs a_dst + 1) a = _
        rw [Function.update_of_ne ha2, Function.update_of_ne ha1]
        exact hdo a ha1 ha2 ha3
      · intro j hj
        change writeAt D.mem (D.aregs a_dst) [D.mem (D.aregs a_src)] (dst0 + j) = _
        by_cases hji : j = i
        · subst hji
          rw [hdd, writeAt_single_self, hds]
          exact hdm_out (src0 + j) (fun k hk => (hdisj k (by omega) j hi).symm)
        · rw [hdd, writeAt_single_ne (h := by omega)]
          exact hdm_in j (by omega)
      · intro v hv
        change writeAt D.mem (D.aregs a_dst) [D.mem (D.aregs a_src)] v = _
        rw [hdd, writeAt_single_ne (h := by have := hv i (by omega); omega)]
        exact hdm_out v fun j hj => hv j (by omega))
    (fun D n ⟨hn, _, hdd, hde, hdo, hdm_in, hdm_out⟩ =>
      ⟨by simp [Test.Holds, hdd, hde], by simp [Test.size, hn], hdo, hdm_in, hdm_out⟩)
  refine hloop.mono fun _ D n ⟨hn, hdo, hdm_in, hdm_out⟩ => ?_
  simp only [after, Atom.steps, Atom.act, Operand.eval_reg, Store.setAddr, Function.update_self]
  have h1 : awt (src_op.eval C.aregs) ≤ awt memBound := Prog.awt_mono hsrc_le
  have h2 : awt (dst_op.eval (Function.update C.aregs a_src (src_op.eval C.aregs))) ≤ awt memBound := by
    rw [show dst_op.eval (Function.update C.aregs a_src (src_op.eval C.aregs)) = dst0 from hdst_eval]
    exact Prog.awt_mono hdst_le
  exact ⟨by omega, hdo, hdm_in, hdm_out⟩

/-! #### Combined `heapLoadPrim` and `heapStorePrim` -/

/-- Fast-path + fallback cost formula for `heapLoadPrim` / `heapStorePrim`. -/
@[expose] def heapAccessCost (W : ℕ) (b_heap : AOp) (memBound : ℕ) : ℕ :=
  92 + 5 * awt memBound + addBaseCost b_heap memBound + 6 * W

/-- Fast-path cost bound when `heap` is at a literal address `< 2^64`. -/
lemma heapAccessCost_small_lit (W b memBound : ℕ) (hb : b < 2 ^ 64) :
    heapAccessCost W (.lit b) memBound = 93 + 5 * awt memBound + 6 * W := by
  unfold heapAccessCost addBaseCost; dsimp only; rw [ite_eq_left hb]; omega

private lemma sizeAt_var {Γ : Crypto.Lang.Ctx} {k : Kind} (v : Var Γ k) :
    Crypto.Lang.Ctx.sizeAt Γ v.ix = k.size := by
  induction v with
  | z => simp [Crypto.Lang.Ctx.sizeAt]
  | s v ih => simpa [Crypto.Lang.Ctx.sizeAt] using ih

/-- Helper: extract the memory base `AOp` of a `.vec k` variable from `Env.Models`. -/
private lemma models_vec_mem {C : Store} {A : Bounds} {Γ : Crypto.Lang.Ctx}
    {L : List Loc} {g : Γ.Val} {S O : Set Asm.Cell} {k : ℕ}
    (hkept : Γ.Kept L C g A.mem S O) (v : Var Γ (Kind.vec k)) :
    ∃ b, v.loc L = .mem b ∧ b.eval C.aregs + k ≤ A.mem ∧
      (∀ j < k, C.mem (b.eval C.aregs + j) = (Crypto.Lang.Ctx.flat g v.ix j |> BitVec.ofNat 64)) := by
  have hlaid := hkept.laid v
  have hsuits := hlaid.suits
  simp only [Loc.Suits] at hsuits
  rcases hsuits with h | ⟨b, hb⟩
  · cases h
  · refine ⟨b, hb, ?_, ?_⟩
    · have hend := hlaid.endsBy b hb
      simpa [Kind.size, Shape.size] using hend
    · intro j hj
      have hh := hkept.holds v.ix j (by
        have hs : Crypto.Lang.Ctx.sizeAt Γ v.ix = k := by
          simpa [Kind.size, Shape.size] using sizeAt_var v
        omega)
      have hsite : site L C v.ix j = .inl (.mem, b.eval C.aregs + j) := by
        simp only [site, Var.loc] at hb ⊢
        rw [hb]; rfl
      rw [hsite] at hh
      simp only [Spot.get, Sum.elim_inl, Cell.get] at hh
      rw [← hh, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private lemma ctx_sizeAt_vec0 {k : ℕ} {Γ : Crypto.Lang.Ctx} :
    Crypto.Lang.Ctx.sizeAt (Kind.vec k :: Γ) 0 = k := by
  simp [Crypto.Lang.Ctx.sizeAt, Kind.size, Shape.size]

private lemma ctx_sizeAt_vec1 {k0 k1 : ℕ} {Γ : Crypto.Lang.Ctx} :
    Crypto.Lang.Ctx.sizeAt (Kind.vec k0 :: Kind.vec k1 :: Γ) 1 = k1 := by
  simp [Crypto.Lang.Ctx.sizeAt, Kind.size, Shape.size]

private lemma ctx_flat_vec0 {k : ℕ} {Γ : Crypto.Lang.Ctx} (x : Fin k → Crypto.Word) (g : Γ.Val) (j : ℕ) (hj : j < k) :
    Crypto.Lang.Ctx.flat (Γ := Kind.vec k :: Γ) (x, g) 0 j = (x ⟨j, hj⟩).toNat := by
  simp [Crypto.Lang.Ctx.flat, Kind.flat, Shape.flat, hj]

private lemma ctx_flat_vec1 {k0 k1 : ℕ} {Γ : Crypto.Lang.Ctx} (x0 : Fin k0 → Crypto.Word) (x1 : Fin k1 → Crypto.Word) (g : Γ.Val)
    (j : ℕ) (hj : j < k1) :
    Crypto.Lang.Ctx.flat (Γ := Kind.vec k0 :: Kind.vec k1 :: Γ) (x0, x1, g) 1 j = (x1 ⟨j, hj⟩).toNat := by
  simp [Crypto.Lang.Ctx.flat, Kind.flat, Shape.flat, hj]

private lemma runs_atom_step {Ω Ξ : Type} {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {M : WriteSet} {w : ℕ}
    {u : Atom} {c : Code Ω Ξ} {C : Store} {Q : Unit → Store → ℕ → Prop}
    (hu : u.WritesInside M C) (P : Store → ℕ → Prop) (hP : P (u.act C) (u.steps C))
    (hnext : ∀ D n, P D n → c.Runs Θ p M w D (.done ()) (fun _ E m => Q () E (n + m))) :
    (Code.seq (.atom u) c).Runs Θ p M w C (.done ()) Q :=
  Code.Runs.seq' (s := .done ()) (k := fun _ => .done ())
    (Code.Runs.atom hu (Q := fun _ D n => P D n) hP)
    (fun _ D n hD => (hnext D n hD).mono fun _ E m hQ => hQ)

private lemma runs_loadMask459Code {Ω Ξ : Type} {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {M : WriteSet} {w : ℕ}
    (d0 a_ptr a_src a_dst a_end : ℕ) (b_off b_top : AOp) (B memBound : ℕ)
    (hdist : a_ptr ≠ a_src ∧ a_ptr ≠ a_dst ∧ a_ptr ≠ a_end ∧ a_src ≠ a_dst ∧ a_src ≠ a_end ∧ a_dst ≠ a_end)
    (hd0 : d0 ∈ M.regs) (hptr : a_ptr ∈ M.aregs) (hsrc : a_src ∈ M.aregs)
    (hdst : a_dst ∈ M.aregs) (hend : a_end ∈ M.aregs)
    (htop_ne : b_top ≠ .reg a_src ∧ b_top ≠ .reg a_dst ∧ b_top ≠ .reg a_end)
    (C : Store) (off : Fin 8 → Crypto.Word)
    (hB_le : mask459 off ≤ B) (hB_awt : awt B ≤ 8)
    (hoff_le : b_off.eval C.aregs ≤ memBound) (htop_le : b_top.eval C.aregs ≤ memBound)
    (htop_mem : ∀ i < 8, b_top.eval C.aregs + i ∈ M.mem)
    (htop_disj_off : ∀ i < 8, ∀ j < 8, b_top.eval C.aregs + i ≠ b_off.eval C.aregs + j)
    (hoff_eq : ∀ j : Fin 8, C.mem (b_off.eval C.aregs + j.1) = off j) :
    (loadMask459Code d0 a_ptr a_src a_dst a_end b_off b_top B).Runs Θ p M w C (.done ())
      fun _ D n =>
        n ≤ 80 + 2 * awt memBound ∧
        D.aregs a_ptr = mask459 off ∧
        (∀ a, a ≠ a_ptr → a ≠ a_src → a ≠ a_dst → a ≠ a_end → D.aregs a = C.aregs a) ∧
        (∀ v, (∀ i < 8, v ≠ b_top.eval C.aregs + i) → D.mem v = C.mem v) := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hdist
  obtain ⟨ht1, ht2, ht3⟩ := htop_ne
  have hawt_off : awt (b_off.eval C.aregs) ≤ awt memBound := Prog.awt_mono hoff_le
  have hawt_top : awt (b_top.eval C.aregs) ≤ awt memBound := Prog.awt_mono htop_le
  unfold loadMask459Code codeSeqs
  -- Step 1: acopy a_src b_off
  refine runs_atom_step (u := .acopy a_src b_off) hsrc
    (fun D1 n1 => n1 ≤ 1 + awt memBound ∧ D1.aregs a_src = b_off.eval C.aregs ∧
      b_top.eval D1.aregs = b_top.eval C.aregs ∧
      (∀ a, a ≠ a_src → D1.aregs a = C.aregs a) ∧ D1.mem = C.mem) ?_ ?_
  · refine ⟨by simp only [Atom.steps]; omega, by simp only [Atom.act, Store.setAddr, Function.update_self], ?_,
      fun a ha => by simp only [Atom.act, Store.setAddr, Function.update_of_ne ha], rfl⟩
    cases hb : b_top with
    | lit => rfl
    | reg r0 =>
      have hne : r0 ≠ a_src := fun h => ht1 (by rw [hb, h])
      simp only [Operand.eval_reg, Atom.act, Store.setAddr, Function.update_of_ne hne]
  rintro D1 n1 ⟨hn1, hD1_src, hD1_top, hD1_oth, hD1_mem⟩
  -- Step 2: acopy a_dst b_top
  refine runs_atom_step (u := .acopy a_dst b_top) hdst
    (fun D2 n2 => n2 ≤ 1 + awt memBound ∧ D2.aregs a_src = b_off.eval C.aregs ∧
      D2.aregs a_dst = b_top.eval C.aregs ∧
      (∀ a, a ≠ a_src → a ≠ a_dst → D2.aregs a = C.aregs a) ∧ D2.mem = C.mem) ?_ ?_
  · exact ⟨by simp only [Atom.steps, hD1_top]; omega,
      by simp only [Atom.act, Store.setAddr, Function.update_of_ne h23, hD1_src],
      by simp only [Atom.act, Store.setAddr, Function.update_self, hD1_top],
      fun a h1 h2 => by simp only [Atom.act, Store.setAddr, Function.update_of_ne h2, hD1_oth a h1],
      hD1_mem⟩
  rintro D2 n2 ⟨hn2, hD2_src, hD2_dst, hD2_oth, hD2_mem⟩
  -- Step 3: copyUnrolledCode 7
  refine Code.Runs.seq' (s := .done ()) (k := fun _ => .done ())
    (runs_copyUnrolledCode d0 a_src a_dst 7 h23 hd0 hsrc hdst D2
      (fun i hi => by rw [hD2_dst]; exact htop_mem i (by omega))
      (fun i hi j hj => by rw [hD2_dst, hD2_src]; exact htop_disj_off i (by omega) j (by omega))) ?_
  rintro _ D3 n3 ⟨hn3, hD3_src, hD3_dst, hD3_oth, hD3_in, hD3_out⟩
  rw [hD2_src] at hD3_src hD3_in
  rw [hD2_dst] at hD3_dst hD3_in hD3_out
  -- Step 4: ld d0 (.reg a_src)
  refine runs_atom_step (u := .ld d0 (.reg a_src)) hd0
    (fun D4 n4 => n4 = 1 ∧ D4.regs d0 = off 7 ∧ D4.aregs = D3.aregs ∧ D4.mem = D3.mem) ?_ ?_
  · refine ⟨rfl, ?_, rfl, rfl⟩
    simp only [Atom.act, Store.setReg, Function.update_self, Operand.eval_reg, hD3_src]
    rw [hD3_out _ (fun i hi => (htop_disj_off i (by omega) 7 (by omega)).symm), hD2_mem]
    exact hoff_eq 7
  rintro D4 n4 ⟨hn4, hD4_d0, hD4_aregs, hD4_mem⟩
  -- Step 5: op .and d0 (.reg d0) (.lit 0x7FF#64)
  refine runs_atom_step (u := .op .and d0 (.reg d0) (.lit 0x7FF#64)) hd0
    (fun D5 n5 => n5 = 1 ∧ D5.regs d0 = (off 7 &&& 0x7FF#64) ∧ D5.aregs = D3.aregs ∧ D5.mem = D3.mem) ?_ ?_
  · refine ⟨rfl, ?_, hD4_aregs, hD4_mem⟩
    simp only [Atom.act, Store.setReg, Function.update_self, Operand.eval_reg, Operand.eval_lit, hD4_d0, Op.eval]
  rintro D5 n5 ⟨hn5, hD5_d0, hD5_aregs, hD5_mem⟩
  -- Step 6: st (.reg a_dst) (.reg d0)
  refine runs_atom_step (u := .st (.reg a_dst) (.reg d0))
    (by simp only [Atom.WritesInside, Operand.eval_reg, hD5_aregs, hD3_dst]; exact htop_mem 7 (by omega))
    (fun D6 n6 => n6 = 1 ∧ D6.aregs = D3.aregs ∧
      readWords D6.mem (b_top.eval C.aregs) 8 = List.ofFn (mask459Words off) ∧
      (∀ v, (∀ i < 8, v ≠ b_top.eval C.aregs + i) → D6.mem v = C.mem v)) ?_ ?_
  · refine ⟨rfl, hD5_aregs, ?_, ?_⟩
    · refine readWords_eq_ofFn _ (b_top.eval C.aregs) (mask459Words off) fun j => ?_
      simp only [Atom.act, Store.write, Operand.eval_reg, hD5_aregs, hD3_dst, hD5_d0, hD5_mem]
      by_cases hj7 : j.1 = 7
      · rw [hj7, writeAt_single_self]; simp [mask459Words, hj7]
      · rw [writeAt_single_ne (h := by intro h; omega)]
        rw [hD3_in j.1 (by omega), hD2_mem]
        simp only [mask459Words, hj7, ↓reduceIte]
        exact hoff_eq j
    · intro v hv
      simp only [Atom.act, Store.write, Operand.eval_reg, hD5_aregs, hD3_dst, hD5_mem]
      rw [writeAt_single_ne (h := hv 7 (by omega)), hD3_out v (fun i hi => hv i (by omega)), hD2_mem]
  rintro D6 n6 ⟨hn6, hD6_aregs, hD6_words, hD6_out⟩
  -- Step 7: acopy a_end (.lit B)
  refine runs_atom_step (u := .acopy a_end (.lit B)) hend
    (fun D7 n7 => n7 ≤ 9 ∧ D7.aregs a_end = B ∧ b_top.eval D7.aregs = b_top.eval C.aregs ∧
      (∀ a, a ≠ a_src → a ≠ a_dst → a ≠ a_end → D7.aregs a = C.aregs a) ∧
      D7.mem = D6.mem) ?_ ?_
  · refine ⟨by simp only [Atom.steps, Operand.eval_lit]; omega,
      by simp only [Atom.act, Store.setAddr, Operand.eval_lit, Function.update_self], ?_, ?_, rfl⟩
    · cases hb : b_top with
      | lit => rfl
      | reg r0 =>
        have hne1 : r0 ≠ a_src := fun h => ht1 (by rw [hb, h])
        have hne2 : r0 ≠ a_dst := fun h => ht2 (by rw [hb, h])
        have hne3 : r0 ≠ a_end := fun h => ht3 (by rw [hb, h])
        simp only [Operand.eval_reg, Atom.act, Store.setAddr, Function.update_of_ne hne3,
          hD6_aregs, hD3_oth r0 hne1 hne2, hD2_oth r0 hne1 hne2]
    · intro a ha1 ha2 ha3
      simp only [Atom.act, Store.setAddr, Function.update_of_ne ha3, hD6_aregs,
        hD3_oth a ha1 ha2, hD2_oth a ha1 ha2]
  rintro D7 n7 ⟨hn7, hD7_end, hD7_top, hD7_oth, hD7_mem⟩
  -- Step 8: ald a_ptr b_top (.lit 8)
  dsimp only [codeSeqs]
  refine Code.Runs.atom (u := .ald a_ptr b_top (.lit 8)) ?_ ?_
  · refine ⟨hptr, Or.inl ⟨a_end, ?_⟩⟩
    simp only [Operand.eval_lit, hD7_mem, hD7_top, hD6_words, hD7_end]
    exact hB_le
  · simp only [after]
    refine ⟨by simp only [Atom.steps, Operand.eval_lit]; omega, ?_, ?_, ?_⟩
    · simp only [Atom.act, Store.setAddr, Function.update_self, Operand.eval_lit, hD7_mem, hD7_top, hD6_words]
      rfl
    · intro a ha0 ha1 ha2 ha3
      simp only [Atom.act, Store.setAddr, Function.update_of_ne ha0, hD7_oth a ha1 ha2 ha3]
    · intro v hv
      simp only [Atom.act, Store.setAddr, hD7_mem]
      exact hD6_out v hv

@[expose] def heapLoadCode (W : ℕ) (E : Env) : Code (Adjoin Empty) Empty :=
  let b_off := (E.R.getD 0 (.lit 0)).base
  let b_heap := (E.W.getD 0 (.lit 0)).base
  let b_buf := (E.W.getD 1 (.lit 0)).base
  let d0 := E.nd
  let a_ptr := E.na
  let a_src := E.na + 1
  let a_dst := E.na + 2
  let a_end := E.na + 3
  codeSeqs [
    loadMask459Code d0 a_ptr a_src a_dst a_end b_off E.top,
    addBaseCode d0 a_ptr a_src b_heap,
    copyLoopCode d0 a_src a_dst a_end (.reg a_ptr) b_buf W
  ]

private theorem heapLoadPrim_realizes (W : ℕ) (hW : W ≤ 1024)
    (E : Env) (A : Bounds) (p : Prices (Adjoin Empty) Empty) (wd : ℕ) (C : Store)
    (r : Crypto.Lang.Ctx.Val [.vec 8]) (w : Crypto.Lang.Ctx.Val [.vec HeapSize, .vec W])
    (hM : E.Models C 8 A wd [] r w) :
    (heapLoadCode W E).Runs Arity.empty.withCoin.qsig p
      ⟨E.writes C 8 [.vec HeapSize, .vec W], 0⟩ wd C
      (.done (w.1, (fun j : Fin W => w.1 ⟨mask459 r.1 + j.1, by have := mask459_add_lt r.1 hW; omega⟩), ()))
      fun w' D k =>
        Crypto.Lang.Ctx.Holds (Γ := [.vec HeapSize, .vec W]) E.W D w' ∧
        k ≤ heapAccessCost W (E.W.getD 0 (.lit 0)).base A.mem := by
    unfold heapLoadCode
    obtain ⟨b_off, hb_off, hoff_end, hoff_mem⟩ :=
      models_vec_mem hM.keptR (.z : Var [Kind.vec 8] (Kind.vec 8))
    obtain ⟨b_heap, hb_heap, hheap_end, hheap_mem⟩ :=
      models_vec_mem hM.keptW (.z : Var [Kind.vec HeapSize, Kind.vec W] (Kind.vec HeapSize))
    obtain ⟨b_buf, hb_buf, hbuf_end, _⟩ :=
      models_vec_mem hM.keptW (.s .z : Var [Kind.vec HeapSize, Kind.vec W] (Kind.vec W))
    have hboff_eq : (E.R.getD 0 (.lit 0)).base = b_off := by
      change (Var.loc (.z : Var [Kind.vec 8] (Kind.vec 8)) E.R).base = b_off; rw [hb_off]; rfl
    have hbheap_eq : (E.W.getD 0 (.lit 0)).base = b_heap := by
      change (Var.loc (.z : Var [Kind.vec HeapSize, Kind.vec W] (Kind.vec HeapSize)) E.W).base = b_heap
      rw [hb_heap]; rfl
    have hbbuf_eq : (E.W.getD 1 (.lit 0)).base = b_buf := by
      change (Var.loc (.s .z : Var [Kind.vec HeapSize, Kind.vec W] (Kind.vec W)) E.W).base = b_buf
      rw [hb_buf]; rfl
    set d0 := E.nd
    set a_ptr := E.na
    set a_src := E.na + 1
    set a_dst := E.na + 2
    set a_end := E.na + 3
    set M : WriteSet := ⟨E.writes C 8 [.vec HeapSize, .vec W], 0⟩
    have hd0 : d0 ∈ M.regs := Or.inr (show E.nd ≤ d0 from le_rfl)
    have hptr : a_ptr ∈ M.aregs := Or.inr (Or.inl le_rfl)
    have hsrc : a_src ∈ M.aregs := Or.inr (Or.inl (by omega))
    have hdst : a_dst ∈ M.aregs := Or.inr (Or.inl (by omega))
    have hend : a_end ∈ M.aregs := Or.inr (Or.inl (by omega))
    have htop_mem : ∀ i < 8, E.top.eval C.aregs + i ∈ M.mem := fun i hi =>
      Or.inr ⟨by omega, by omega⟩
    have hbuf_mem : ∀ i < W, b_buf.eval C.aregs + i ∈ M.mem := fun i hi => by
      refine Or.inl ⟨1, i, by simpa [ctx_sizeAt_vec1] using hi, ?_⟩
      simp only [site, Var.loc, Var.ix] at hb_buf ⊢; rw [hb_buf]; rfl
    have hheap_cell : ∀ j < HeapSize, (.mem, b_heap.eval C.aregs + j) ∈
        Crypto.Lang.Ctx.cells [.vec HeapSize, .vec W] E.W C := fun j hj =>
      ⟨0, j, by simpa [ctx_sizeAt_vec0] using hj, by
        simp only [site, Var.loc, Var.ix] at hb_heap ⊢; rw [hb_heap]; rfl⟩
    have hbuf_cell : ∀ j < W, (.mem, b_buf.eval C.aregs + j) ∈
        Crypto.Lang.Ctx.cells [.vec HeapSize, .vec W] E.W C := fun j hj =>
      ⟨1, j, by simpa [ctx_sizeAt_vec1] using hj, by
        simp only [site, Var.loc, Var.ix] at hb_buf ⊢; rw [hb_buf]; rfl⟩
    have hoff_cell : ∀ j < 8, (.mem, b_off.eval C.aregs + j) ∈ Crypto.Lang.Ctx.cells [.vec 8] E.R C := fun j hj =>
      ⟨0, j, by simpa [ctx_sizeAt_vec0] using hj, by
        simp only [site, Var.loc, Var.ix] at hb_off ⊢; rw [hb_off]; rfl⟩
    have htop_disj_off : ∀ i < 8, ∀ j < 8, E.top.eval C.aregs + i ≠ b_off.eval C.aregs + j := by
      intro i hi j hj heq
      have h1 : (.mem, E.top.eval C.aregs + i) ∈ E.writes C 8 [.vec HeapSize, .vec W] :=
        Or.inr ⟨by omega, by omega⟩
      have h2 := hoff_cell j hj
      rw [← heq] at h2
      exact Set.disjoint_left.1 hM.keptR.out h2 h1
    have htop_disj_heap : ∀ i < 8, ∀ j < HeapSize, E.top.eval C.aregs + i ≠ b_heap.eval C.aregs + j := by
      intro i hi j hj heq
      have h1 : (.mem, E.top.eval C.aregs + i) ∈ E.scratch C 8 := ⟨by omega, by omega⟩
      have h2 := hheap_cell j hj
      rw [← heq] at h2
      exact Set.disjoint_left.1 hM.keptW.out h2 h1
    have htop_disj_buf : ∀ i < 8, ∀ j < W, E.top.eval C.aregs + i ≠ b_buf.eval C.aregs + j := by
      intro i hi j hj heq
      have h1 : (.mem, E.top.eval C.aregs + i) ∈ E.scratch C 8 := ⟨by omega, by omega⟩
      have h2 := hbuf_cell j hj
      rw [← heq] at h2
      exact Set.disjoint_left.1 hM.keptW.out h2 h1
    have hbuf_disj_heap : ∀ i < W, ∀ j < HeapSize, b_buf.eval C.aregs + i ≠ b_heap.eval C.aregs + j := by
      intro i hi j hj heq
      have hs := hM.injW 1 i (by simpa [ctx_sizeAt_vec1] using hi) 0 j
        (by simpa [ctx_sizeAt_vec0] using hj) (by
          simp only [site, Var.loc, Var.ix] at hb_buf hb_heap ⊢
          rw [hb_buf, hb_heap]; simp [Loc.site, heq])
      omega
    have hstable_ge : ∀ l : Loc, l.Stable (E.writes C 8 [.vec HeapSize, .vec W]) →
        ∀ a, E.na ≤ a → l.base ≠ .reg a := by
      intro l hst a ha heq
      cases l with
      | mem b =>
        simp only [Loc.base] at heq; subst heq
        exact hst a rfl (Or.inr (Or.inl ha))
      | _ => simp [Loc.base] at heq
    have htop_ne : ∀ a, E.na ≤ a → E.top ≠ .reg a := fun a ha heq =>
      hM.stableTop a (by simp [heq]) (Or.inr (Or.inl ha))
    have hheap_ne : ∀ a, E.na ≤ a → b_heap ≠ .reg a := by
      intro a ha
      have hst : (Loc.mem b_heap).Stable (E.writes C 8 [.vec HeapSize, .vec W]) := by
        rw [← hb_heap]; exact hM.keptW.stable _ (by
          change E.W.getD 0 (.lit 0) ∈ E.W
          cases hEW : E.W with
          | nil => simp [Var.loc, hEW] at hb_heap
          | cons x xs => simp)
      exact hstable_ge (.mem b_heap) hst a ha
    have hbuf_ne : ∀ a, E.na ≤ a → b_buf ≠ .reg a := by
      intro a ha
      have hst : (Loc.mem b_buf).Stable (E.writes C 8 [.vec HeapSize, .vec W]) := by
        rw [← hb_buf]; exact hM.keptW.stable _ (by
          change E.W.getD 1 (.lit 0) ∈ E.W
          rcases hEW : E.W with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp [Var.loc, hEW] at hb_buf ⊢)
      exact hstable_ge (.mem b_buf) hst a ha
    have hoff_eq_val : ∀ j : Fin 8, C.mem (b_off.eval C.aregs + j.1) = r.1 j := by
      intro j
      have h := hoff_mem j.1 j.2
      simp only [Var.ix] at h
      rw [show r = (r.1, r.2) from rfl, ctx_flat_vec0 r.1 r.2 j.1 j.2, BitVec.ofNat_toNat,
        BitVec.setWidth_eq] at h
      exact h
    have hheap_eq_val : ∀ j : Fin HeapSize, C.mem (b_heap.eval C.aregs + j.1) = w.1 j := by
      intro j
      have h := hheap_mem j.1 j.2
      simp only [Var.ix] at h
      rw [show w = (w.1, w.2) from rfl, ctx_flat_vec0 w.1 w.2 j.1 j.2, BitVec.ofNat_toNat,
        BitVec.setWidth_eq] at h
      exact h
    -- Run Phase 1 + Phase 2 + Phase 3!
    rw [hboff_eq, hbheap_eq, hbbuf_eq]
    unfold codeSeqs
    refine Code.Runs.seq' (s := .done ()) (k := fun _ => .done _)
      (runs_loadMask459Code d0 a_ptr a_src a_dst a_end b_off E.top bound459 A.mem
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        hd0 hptr hsrc hdst hend
        ⟨htop_ne a_src (by omega), htop_ne a_dst (by omega), htop_ne a_end (by omega)⟩
        C r.1 (by rw [bound459_eq]; exact (mask459_lt r.1).le) awt_bound459_le
        (by omega) hM.boundTop htop_mem htop_disj_off hoff_eq_val) ?_
    rintro _ D1 n1 ⟨hn1, hD1_ptr, hD1_oth, hD1_mem⟩
    have hD1_heap : b_heap.eval D1.aregs = b_heap.eval C.aregs := by
      cases hb : b_heap with
      | lit => rfl
      | reg r0 =>
        exact hD1_oth r0 (fun h => hheap_ne a_ptr (by omega) (by rw [hb, h]))
          (fun h => hheap_ne a_src (by omega) (by rw [hb, h]))
          (fun h => hheap_ne a_dst (by omega) (by rw [hb, h]))
          (fun h => hheap_ne a_end (by omega) (by rw [hb, h]))
    have hD1_buf : b_buf.eval D1.aregs = b_buf.eval C.aregs := by
      cases hb : b_buf with
      | lit => rfl
      | reg r0 =>
        exact hD1_oth r0 (fun h => hbuf_ne a_ptr (by omega) (by rw [hb, h]))
          (fun h => hbuf_ne a_src (by omega) (by rw [hb, h]))
          (fun h => hbuf_ne a_dst (by omega) (by rw [hb, h]))
          (fun h => hbuf_ne a_end (by omega) (by rw [hb, h]))
    · refine Code.Runs.seq' (s := .done ()) (k := fun _ => .done _)
        (runs_addBaseCode d0 a_ptr a_src (by omega) b_heap A.mem hd0 hptr hsrc
          (hheap_ne a_src (by omega)) (hheap_ne a_ptr (by omega)) D1
          (by rw [hD1_ptr]; exact mask459_lt r.1)
          (by rw [hD1_heap]; omega)
          (by rw [hD1_ptr]; have h1 := mask459_lt r.1; have h2 : 2 ^ 459 ≤ HeapSize :=
              Nat.pow_le_pow_right (by decide) (by decide); omega)) ?_
      rintro _ D2 n2 ⟨hn2, hD2_ptr, hD2_oth, hD2_mem⟩
      rw [hD1_heap, hD1_ptr] at hD2_ptr
      have hD2_buf : b_buf.eval D2.aregs = b_buf.eval C.aregs := by
        rw [← hD1_buf]
        cases hb : b_buf with
        | lit => rfl
        | reg reg0 =>
          have h1 : reg0 ≠ a_ptr := fun h => hbuf_ne a_ptr (by omega) (by rw [hb, h])
          have h2 : reg0 ≠ a_src := fun h => hbuf_ne a_src (by omega) (by rw [hb, h])
          exact hD2_oth reg0 h1 h2
      have hcopy := runs_copyLoopCode (Θ := Arity.empty.withCoin.qsig) (p := p) (M := M) (w := wd)
        d0 a_src a_dst a_end (.reg a_ptr) b_buf W A.mem hW (by omega) (by omega) (by omega)
        (hbuf_ne a_src (by omega)) hd0 hsrc hdst hend D2
        (by simp only [Operand.eval_reg, hD2_ptr]
            have := mask459_add_lt r.1 hW; omega)
        (by rw [hD2_buf]; omega)
        (fun i hi => by rw [hD2_buf]; exact hbuf_mem i hi)
        (fun i hi j hj => by
          simp only [Operand.eval_reg, hD2_ptr, hD2_buf, Nat.add_assoc]
          exact hbuf_disj_heap i hi (mask459 r.1 + j) (by have := mask459_add_lt r.1 hW; omega))
      dsimp only [codeSeqs]
      refine Code.Runs.to_result (hcopy.mono fun _ D3 n3 ⟨hn3, hD3_oth, hD3_in, hD3_out⟩ => ?_)
      simp only [after, Operand.eval_reg, hD2_ptr, hD2_buf] at hD3_in hD3_out ⊢
      have hD3_heap : b_heap.eval D3.aregs = b_heap.eval C.aregs := by
        rw [← hD1_heap]
        cases hb : b_heap with
        | lit => rfl
        | reg reg0 =>
          have h0 : reg0 ≠ a_ptr := fun h => hheap_ne a_ptr (by omega) (by rw [hb, h])
          have h1 : reg0 ≠ a_src := fun h => hheap_ne a_src (by omega) (by rw [hb, h])
          have h2 : reg0 ≠ a_dst := fun h => hheap_ne a_dst (by omega) (by rw [hb, h])
          have h3 : reg0 ≠ a_end := fun h => hheap_ne a_end (by omega) (by rw [hb, h])
          simp only [Operand.eval_reg, hD3_oth reg0 h1 h2 h3, hD2_oth reg0 h0 h1]
      have hD3_buf : b_buf.eval D3.aregs = b_buf.eval C.aregs := by
        rw [← hD2_buf]
        cases hb : b_buf with
        | lit => rfl
        | reg reg0 =>
          have h1 : reg0 ≠ a_src := fun h => hbuf_ne a_src (by omega) (by rw [hb, h])
          have h2 : reg0 ≠ a_dst := fun h => hbuf_ne a_dst (by omega) (by rw [hb, h])
          have h3 : reg0 ≠ a_end := fun h => hbuf_ne a_end (by omega) (by rw [hb, h])
          exact hD3_oth reg0 h1 h2 h3
      refine ⟨?_, ?_⟩
      · intro i j hj
        rcases i with _ | _ | i
        · rw [ctx_sizeAt_vec0] at hj
          have hsite : site E.W D3 0 j = .inl (.mem, b_heap.eval C.aregs + j) := by
            simp only [site, Var.loc, Var.ix] at hb_heap ⊢
            rw [hb_heap]; simp [Loc.site, hD3_heap]
          rw [hsite]
          simp only [Spot.get, Sum.elim_inl, Cell.get, Crypto.Lang.Ctx.flat, Kind.flat, Shape.flat]
          rw [show Shape.one.size = 1 from rfl, Nat.div_one]
          simp only [hj, ↓reduceDIte]
          have hmem3 : D3.mem (b_heap.eval C.aregs + j) = C.mem (b_heap.eval C.aregs + j) := by
            rw [hD3_out _ (fun k hk => (hbuf_disj_heap k hk j hj).symm), hD2_mem]
            exact hD1_mem _ (fun k hk => (htop_disj_heap k hk j hj).symm)
          rw [hmem3, hheap_eq_val ⟨j, hj⟩]
        · rw [ctx_sizeAt_vec1] at hj
          have hsite : site E.W D3 1 j = .inl (.mem, b_buf.eval C.aregs + j) := by
            simp only [site, Var.loc, Var.ix] at hb_buf ⊢
            rw [hb_buf]; simp [Loc.site, hD3_buf]
          rw [hsite]
          simp only [Spot.get, Sum.elim_inl, Cell.get, Crypto.Lang.Ctx.flat, Kind.flat, Shape.flat]
          rw [show Shape.one.size = 1 from rfl, Nat.div_one]
          simp only [hj, ↓reduceDIte]
          rw [hD3_in j hj, hD2_mem, Nat.add_assoc]
          have hidx_lt : mask459 r.1 + j < HeapSize := by
            have := mask459_add_lt r.1 hW; omega
          rw [hD1_mem _ (fun k hk => (htop_disj_heap k hk _ hidx_lt).symm)]
          rw [hheap_eq_val ⟨mask459 r.1 + j, hidx_lt⟩]
        · simp [Crypto.Lang.Ctx.sizeAt] at hj
      · unfold heapAccessCost; omega

/-- **`heapLoadPrim W hW`**: reads `W` words at `heap[mask459 off ..+ W]` into `buf` in
`≤ 93 + 5 * awt A.mem + 6 * W` machine steps on any literal `< 2^64` heap base! -/
@[expose] def heapLoadPrim (W : ℕ) (hW : W ≤ 1024) :
    Prim Arity.empty.withCoin.qsig [.vec 8] [.vec HeapSize, .vec W] [] where
  code := heapLoadCode W
  den := Erased.mk fun r w =>
    .done (w.1, (fun j : Fin W => w.1 ⟨mask459 r.1 + j.1, by have := mask459_add_lt r.1 hW; omega⟩), ())
  cost E A _ := heapAccessCost W (E.W.getD 0 (.lit 0)).base A.mem
  calls _ := 0
  stack := 8
  hosted := 0
  ancillas := 0
  avoids E := by
    unfold heapLoadCode
    refine avoids_codeSeqs fun c hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact avoids_loadMask459Code ..
    · exact avoids_addBaseCode ..
    · exact avoids_copyLoopCode ..
  behaves r w := by
    simpa [Erased.out_mk] using (Comp.Behaves.done (w := 0) (cl := True) (c := fun _ => 0) (a := 0))
  realizes E A p wd C r w hM := by
    simp only [Erased.out_mk, Comp.place, Comp.rename, numQubits]
    exact heapLoadPrim_realizes W hW E A p wd C r w hM

@[expose] def heapStoreCode (W : ℕ) (E : Env) : Code (Adjoin Empty) Empty :=
  let b_off := (E.R.getD 0 (.lit 0)).base
  let b_buf := (E.R.getD 1 (.lit 0)).base
  let b_heap := (E.W.getD 0 (.lit 0)).base
  let d0 := E.nd
  let a_ptr := E.na
  let a_src := E.na + 1
  let a_dst := E.na + 2
  let a_end := E.na + 3
  codeSeqs [
    loadMask459Code d0 a_ptr a_src a_dst a_end b_off E.top,
    addBaseCode d0 a_ptr a_src b_heap,
    copyLoopCode d0 a_src a_dst a_end b_buf (.reg a_ptr) W
  ]

private theorem heapStorePrim_realizes (W : ℕ) (hW : W ≤ 1024)
    (E : Env) (A : Bounds) (p : Prices (Adjoin Empty) Empty) (wd : ℕ) (C : Store)
    (r : Crypto.Lang.Ctx.Val [.vec 8, .vec W]) (w : Crypto.Lang.Ctx.Val [.vec HeapSize])
    (hM : E.Models C 8 A wd [] r w) :
    (heapStoreCode W E).Runs Arity.empty.withCoin.qsig p
      ⟨E.writes C 8 [.vec HeapSize], 0⟩ wd C
      (.done (fun j : Fin HeapSize =>
        if h : mask459 r.1 ≤ j.1 ∧ j.1 < mask459 r.1 + W then
          r.2.1 ⟨j.1 - mask459 r.1, by omega⟩
        else w.1 j, ()))
      fun w' D k =>
        Crypto.Lang.Ctx.Holds (Γ := [.vec HeapSize]) E.W D w' ∧
        k ≤ heapAccessCost W (E.W.getD 0 (.lit 0)).base A.mem := by
    unfold heapStoreCode
    obtain ⟨b_off, hb_off, hoff_end, hoff_mem⟩ :=
      models_vec_mem hM.keptR (.z : Var [Kind.vec 8, Kind.vec W] (Kind.vec 8))
    obtain ⟨b_buf, hb_buf, hbuf_end, hbuf_mem⟩ :=
      models_vec_mem hM.keptR (.s .z : Var [Kind.vec 8, Kind.vec W] (Kind.vec W))
    obtain ⟨b_heap, hb_heap, hheap_end, hheap_mem⟩ :=
      models_vec_mem hM.keptW (.z : Var [Kind.vec HeapSize] (Kind.vec HeapSize))
    have hboff_eq : (E.R.getD 0 (.lit 0)).base = b_off := by
      change (Var.loc (.z : Var [Kind.vec 8, Kind.vec W] (Kind.vec 8)) E.R).base = b_off; rw [hb_off]; rfl
    have hbbuf_eq : (E.R.getD 1 (.lit 0)).base = b_buf := by
      change (Var.loc (.s .z : Var [Kind.vec 8, Kind.vec W] (Kind.vec W)) E.R).base = b_buf; rw [hb_buf]; rfl
    have hbheap_eq : (E.W.getD 0 (.lit 0)).base = b_heap := by
      change (Var.loc (.z : Var [Kind.vec HeapSize] (Kind.vec HeapSize)) E.W).base = b_heap; rw [hb_heap]; rfl
    set d0 := E.nd
    set a_ptr := E.na
    set a_src := E.na + 1
    set a_dst := E.na + 2
    set a_end := E.na + 3
    set M : WriteSet := ⟨E.writes C 8 [.vec HeapSize], 0⟩
    have hd0 : d0 ∈ M.regs := Or.inr (show E.nd ≤ d0 from le_rfl)
    have hptr : a_ptr ∈ M.aregs := Or.inr (Or.inl le_rfl)
    have hsrc : a_src ∈ M.aregs := Or.inr (Or.inl (by omega))
    have hdst : a_dst ∈ M.aregs := Or.inr (Or.inl (by omega))
    have hend : a_end ∈ M.aregs := Or.inr (Or.inl (by omega))
    have htop_mem : ∀ i < 8, E.top.eval C.aregs + i ∈ M.mem := fun i hi => Or.inr ⟨by omega, by omega⟩
    have hheap_cell : ∀ j < HeapSize, (.mem, b_heap.eval C.aregs + j) ∈ Crypto.Lang.Ctx.cells [.vec HeapSize] E.W C :=
      fun j hj => ⟨0, j, by simpa [ctx_sizeAt_vec0] using hj, by
        simp only [site, Var.loc, Var.ix] at hb_heap ⊢; rw [hb_heap]; rfl⟩
    have hoff_cell : ∀ j < 8, (.mem, b_off.eval C.aregs + j) ∈ Crypto.Lang.Ctx.cells [.vec 8, .vec W] E.R C :=
      fun j hj => ⟨0, j, by simpa [ctx_sizeAt_vec0] using hj, by
        simp only [site, Var.loc, Var.ix] at hb_off ⊢; rw [hb_off]; rfl⟩
    have hbuf_cell : ∀ j < W, (.mem, b_buf.eval C.aregs + j) ∈ Crypto.Lang.Ctx.cells [.vec 8, .vec W] E.R C :=
      fun j hj => ⟨1, j, by simpa [ctx_sizeAt_vec1] using hj, by
        simp only [site, Var.loc, Var.ix] at hb_buf ⊢; rw [hb_buf]; rfl⟩
    have htop_disj_off : ∀ i < 8, ∀ j < 8, E.top.eval C.aregs + i ≠ b_off.eval C.aregs + j := by
      intro i hi j hj heq
      have h1 : (.mem, E.top.eval C.aregs + i) ∈ E.writes C 8 [.vec HeapSize] := Or.inr ⟨by omega, by omega⟩
      have h2 := hoff_cell j hj; rw [← heq] at h2
      exact Set.disjoint_left.1 hM.keptR.out h2 h1
    have htop_disj_buf : ∀ i < 8, ∀ j < W, E.top.eval C.aregs + i ≠ b_buf.eval C.aregs + j := by
      intro i hi j hj heq
      have h1 : (.mem, E.top.eval C.aregs + i) ∈ E.writes C 8 [.vec HeapSize] := Or.inr ⟨by omega, by omega⟩
      have h2 := hbuf_cell j hj; rw [← heq] at h2
      exact Set.disjoint_left.1 hM.keptR.out h2 h1
    have htop_disj_heap : ∀ i < 8, ∀ j < HeapSize, E.top.eval C.aregs + i ≠ b_heap.eval C.aregs + j := by
      intro i hi j hj heq
      have h1 : (.mem, E.top.eval C.aregs + i) ∈ E.scratch C 8 := ⟨by omega, by omega⟩
      have h2 := hheap_cell j hj; rw [← heq] at h2
      exact Set.disjoint_left.1 hM.keptW.out h2 h1
    have hheap_disj_buf : ∀ i < HeapSize, ∀ j < W, b_heap.eval C.aregs + i ≠ b_buf.eval C.aregs + j := by
      intro i hi j hj heq
      have h1 : (.mem, b_heap.eval C.aregs + i) ∈ E.writes C 8 [.vec HeapSize] := Or.inl (hheap_cell i hi)
      have h2 := hbuf_cell j hj; rw [← heq] at h2
      exact Set.disjoint_left.1 hM.keptR.out h2 h1
    have hstable_ge : ∀ l : Loc, l.Stable (E.writes C 8 [.vec HeapSize]) →
        ∀ a, E.na ≤ a → l.base ≠ .reg a := by
      intro l hst a ha heq
      cases l with
      | mem b => simp only [Loc.base] at heq; subst heq; exact hst a rfl (Or.inr (Or.inl ha))
      | _ => simp [Loc.base] at heq
    have htop_ne : ∀ a, E.na ≤ a → E.top ≠ .reg a := fun a ha heq =>
      hM.stableTop a (by simp [heq]) (Or.inr (Or.inl ha))
    have hheap_ne : ∀ a, E.na ≤ a → b_heap ≠ .reg a := by
      intro a ha
      have hst : (Loc.mem b_heap).Stable (E.writes C 8 [.vec HeapSize]) := by
        rw [← hb_heap]; exact hM.keptW.stable _ (by
          change E.W.getD 0 (.lit 0) ∈ E.W
          cases hEW : E.W with
          | nil => simp [Var.loc, hEW] at hb_heap
          | cons x xs => simp)
      exact hstable_ge (.mem b_heap) hst a ha
    have hbuf_ne : ∀ a, E.na ≤ a → b_buf ≠ .reg a := by
      intro a ha
      have hst : (Loc.mem b_buf).Stable (E.writes C 8 [.vec HeapSize]) := by
        rw [← hb_buf]; exact hM.keptR.stable _ (by
          change E.R.getD 1 (.lit 0) ∈ E.R
          rcases hER : E.R with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp [Var.loc, hER] at hb_buf ⊢)
      exact hstable_ge (.mem b_buf) hst a ha
    have hoff_eq_val : ∀ j : Fin 8, C.mem (b_off.eval C.aregs + j.1) = r.1 j := by
      intro j
      have h := hoff_mem j.1 j.2
      simp only [Var.ix] at h
      rw [show r = (r.1, r.2) from rfl, ctx_flat_vec0 r.1 r.2 j.1 j.2, BitVec.ofNat_toNat,
        BitVec.setWidth_eq] at h
      exact h
    have hbuf_eq_val : ∀ j : Fin W, C.mem (b_buf.eval C.aregs + j.1) = r.2.1 j := by
      intro j
      have h := hbuf_mem j.1 j.2
      simp only [Var.ix] at h
      rw [show r = (r.1, r.2.1, r.2.2) from rfl, ctx_flat_vec1 r.1 r.2.1 r.2.2 j.1 j.2,
        BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
      exact h
    have hheap_eq_val : ∀ j : Fin HeapSize, C.mem (b_heap.eval C.aregs + j.1) = w.1 j := by
      intro j
      have h := hheap_mem j.1 j.2
      simp only [Var.ix] at h
      rw [show w = (w.1, w.2) from rfl, ctx_flat_vec0 w.1 w.2 j.1 j.2, BitVec.ofNat_toNat,
        BitVec.setWidth_eq] at h
      exact h
    rw [hboff_eq, hbbuf_eq, hbheap_eq]
    unfold codeSeqs
    refine Code.Runs.seq' (s := .done ()) (k := fun _ => .done _)
      (runs_loadMask459Code d0 a_ptr a_src a_dst a_end b_off E.top bound459 A.mem
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        hd0 hptr hsrc hdst hend
        ⟨htop_ne a_src (by omega), htop_ne a_dst (by omega), htop_ne a_end (by omega)⟩
        C r.1 (by rw [bound459_eq]; exact (mask459_lt r.1).le) awt_bound459_le
        (by omega) hM.boundTop htop_mem htop_disj_off hoff_eq_val) ?_
    rintro _ D1 n1 ⟨hn1, hD1_ptr, hD1_oth, hD1_mem⟩
    have hD1_heap : b_heap.eval D1.aregs = b_heap.eval C.aregs := by
      cases hb : b_heap with
      | lit => rfl
      | reg r0 =>
        exact hD1_oth r0 (fun h => hheap_ne a_ptr (by omega) (by rw [hb, h]))
          (fun h => hheap_ne a_src (by omega) (by rw [hb, h]))
          (fun h => hheap_ne a_dst (by omega) (by rw [hb, h]))
          (fun h => hheap_ne a_end (by omega) (by rw [hb, h]))
    have hD1_buf : b_buf.eval D1.aregs = b_buf.eval C.aregs := by
      cases hb : b_buf with
      | lit => rfl
      | reg r0 =>
        exact hD1_oth r0 (fun h => hbuf_ne a_ptr (by omega) (by rw [hb, h]))
          (fun h => hbuf_ne a_src (by omega) (by rw [hb, h]))
          (fun h => hbuf_ne a_dst (by omega) (by rw [hb, h]))
          (fun h => hbuf_ne a_end (by omega) (by rw [hb, h]))
    · refine Code.Runs.seq' (s := .done ()) (k := fun _ => .done _)
        (runs_addBaseCode d0 a_ptr a_src (by omega) b_heap A.mem hd0 hptr hsrc
          (hheap_ne a_src (by omega)) (hheap_ne a_ptr (by omega)) D1
          (by rw [hD1_ptr]; exact mask459_lt r.1)
          (by rw [hD1_heap]; omega)
          (by rw [hD1_ptr]; have h1 := mask459_lt r.1; have h2 : 2 ^ 459 ≤ HeapSize :=
              Nat.pow_le_pow_right (by decide) (by decide); omega)) ?_
      rintro _ D2 n2 ⟨hn2, hD2_ptr, hD2_oth, hD2_mem⟩
      rw [hD1_heap, hD1_ptr] at hD2_ptr
      have hD2_buf : b_buf.eval D2.aregs = b_buf.eval C.aregs := by
        rw [← hD1_buf]
        cases hb : b_buf with
        | lit => rfl
        | reg reg0 =>
          have h1 : reg0 ≠ a_ptr := fun h => hbuf_ne a_ptr (by omega) (by rw [hb, h])
          have h2 : reg0 ≠ a_src := fun h => hbuf_ne a_src (by omega) (by rw [hb, h])
          exact hD2_oth reg0 h1 h2
      have hcopy := runs_copyLoopCode (Θ := Arity.empty.withCoin.qsig) (p := p) (M := M) (w := wd)
        d0 a_src a_dst a_end b_buf (.reg a_ptr) W A.mem hW (by omega) (by omega) (by omega)
        (by intro h; injection h with heq; omega) hd0 hsrc hdst hend D2
        (by rw [hD2_buf]; omega)
        (by simp only [Operand.eval_reg, hD2_ptr]; have := mask459_add_lt r.1 hW; omega)
        (fun i hi => by
          simp only [Operand.eval_reg, hD2_ptr, Nat.add_assoc]
          exact Or.inl (hheap_cell (mask459 r.1 + i) (by have := mask459_add_lt r.1 hW; omega)))
        (fun i hi j hj => by
          simp only [Operand.eval_reg, hD2_ptr, hD2_buf, Nat.add_assoc]
          exact hheap_disj_buf (mask459 r.1 + i) (by have := mask459_add_lt r.1 hW; omega) j hj)
      dsimp only [codeSeqs]
      refine Code.Runs.to_result (hcopy.mono fun _ D3 n3 ⟨hn3, hD3_oth, hD3_in, hD3_out⟩ => ?_)
      simp only [after, Operand.eval_reg, hD2_ptr, hD2_buf] at hD3_in hD3_out ⊢
      have hD3_heap : b_heap.eval D3.aregs = b_heap.eval C.aregs := by
        rw [← hD1_heap]
        cases hb : b_heap with
        | lit => rfl
        | reg reg0 =>
          have h0 : reg0 ≠ a_ptr := fun h => hheap_ne a_ptr (by omega) (by rw [hb, h])
          have h1 : reg0 ≠ a_src := fun h => hheap_ne a_src (by omega) (by rw [hb, h])
          have h2 : reg0 ≠ a_dst := fun h => hheap_ne a_dst (by omega) (by rw [hb, h])
          have h3 : reg0 ≠ a_end := fun h => hheap_ne a_end (by omega) (by rw [hb, h])
          simp only [Operand.eval_reg, hD3_oth reg0 h1 h2 h3, hD2_oth reg0 h0 h1]
      refine ⟨?_, ?_⟩
      · intro i j hj
        rcases i with _ | i
        · rw [ctx_sizeAt_vec0] at hj
          have hsite : site E.W D3 0 j = .inl (.mem, b_heap.eval C.aregs + j) := by
            simp only [site, Var.loc, Var.ix] at hb_heap ⊢
            rw [hb_heap]; simp [Loc.site, hD3_heap]
          rw [hsite]
          simp only [Spot.get, Sum.elim_inl, Cell.get, Crypto.Lang.Ctx.flat, Kind.flat, Shape.flat]
          rw [show Shape.one.size = 1 from rfl, Nat.div_one]
          simp only [hj, ↓reduceDIte]
          by_cases hrange : mask459 r.1 ≤ j ∧ j < mask459 r.1 + W
          · simp only [hrange, and_self, ↓reduceDIte]
            have hidx : b_heap.eval C.aregs + j = b_heap.eval C.aregs + mask459 r.1 + (j - mask459 r.1) := by omega
            rw [hidx, hD3_in (j - mask459 r.1) (by omega), hD2_mem]
            rw [hD1_mem _ (fun k hk => (htop_disj_buf k hk (j - mask459 r.1) (by omega)).symm)]
            rw [hbuf_eq_val ⟨j - mask459 r.1, by omega⟩]
          · simp only [hrange, and_self, ↓reduceDIte]
            rw [hD3_out _ (fun k hk => by omega), hD2_mem]
            rw [hD1_mem _ (fun k hk => (htop_disj_heap k hk j hj).symm)]
            rw [hheap_eq_val ⟨j, hj⟩]
        · simp [Crypto.Lang.Ctx.sizeAt] at hj
      · unfold heapAccessCost; omega

/-- **`heapStorePrim W hW`**: writes `W` words from `buf` into `heap[mask459 off ..+ W]` in
`≤ 93 + 5 * awt A.mem + 6 * W` machine steps on any literal `< 2^64` heap base! -/
@[expose] def heapStorePrim (W : ℕ) (hW : W ≤ 1024) :
    Prim Arity.empty.withCoin.qsig [.vec 8, .vec W] [.vec HeapSize] [] where
  code := heapStoreCode W
  den := Erased.mk fun r w =>
    .done (fun j : Fin HeapSize =>
      if h : mask459 r.1 ≤ j.1 ∧ j.1 < mask459 r.1 + W then
        r.2.1 ⟨j.1 - mask459 r.1, by omega⟩
      else w.1 j, ())
  cost E A _ := heapAccessCost W (E.W.getD 0 (.lit 0)).base A.mem
  calls _ := 0
  stack := 8
  hosted := 0
  ancillas := 0
  avoids E := by
    unfold heapStoreCode
    refine avoids_codeSeqs fun c hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact avoids_loadMask459Code ..
    · exact avoids_addBaseCode ..
    · exact avoids_copyLoopCode ..
  behaves r w := by
    simpa [Erased.out_mk] using (Comp.Behaves.done (w := 0) (cl := True) (c := fun _ => 0) (a := 0))
  realizes E A p wd C r w hM := by
    simp only [Erased.out_mk, Comp.place, Comp.rename, numQubits]
    exact heapStorePrim_realizes W hW E A p wd C r w hM

/-- Callable `Stmt` wrapper for `heapLoadPrim W hW`. -/
@[expose] def heapLoadStmt (W : ℕ) (hW : W ≤ 1024) :
    Stmt Arity.empty.withCoin.qsig [.vec 8] [.vec HeapSize, .vec W] [] :=
  .prim (heapLoadPrim W hW)

/-- Callable `Stmt` wrapper for `heapStorePrim W hW`. -/
@[expose] def heapStoreStmt (W : ℕ) (hW : W ≤ 1024) :
    Stmt Arity.empty.withCoin.qsig [.vec 8, .vec W] [.vec HeapSize] [] :=
  .prim (heapStorePrim W hW)

/-- Pure helper for the updated heap after `heapStoreStmt`. -/
@[expose] def heapWriteWords (W : ℕ) (heap : Fin HeapSize → Crypto.Word) (off : Fin 8 → Crypto.Word)
    (buf : Fin W → Crypto.Word) : Fin HeapSize → Crypto.Word :=
  fun j =>
    if h : mask459 off ≤ j.1 ∧ j.1 < mask459 off + W then
      buf ⟨j.1 - mask459 off, by omega⟩
    else heap j

/-- Pure helper for the slice read by `heapLoadStmt`. -/
@[expose] def heapReadWords (W : ℕ) (hW : W ≤ 1024) (heap : Fin HeapSize → Crypto.Word)
    (off : Fin 8 → Crypto.Word) : Fin W → Crypto.Word :=
  fun j => heap ⟨mask459 off + j.1, by have := mask459_add_lt off hW; omega⟩

@[simp] theorem den_heapLoadStmt (W : ℕ) (hW : W ≤ 1024)
    (off : Fin 8 → Crypto.Word) (heap : Fin HeapSize → Crypto.Word) (buf : Fin W → Crypto.Word) :
    ⟦heapLoadStmt W hW⟧ (off, ()) (heap, buf, ()) =
      .done (heap, heapReadWords W hW heap off, ()) := by
  simp only [heapLoadStmt, Stmt.den_prim, heapLoadPrim, Erased.out_mk]; rfl

@[simp] theorem den_heapStoreStmt (W : ℕ) (hW : W ≤ 1024)
    (off : Fin 8 → Crypto.Word) (buf : Fin W → Crypto.Word) (heap : Fin HeapSize → Crypto.Word) :
    ⟦heapStoreStmt W hW⟧ (off, buf, ()) (heap, ()) =
      .done (heapWriteWords W heap off buf, ()) := by
  simp only [heapStoreStmt, Stmt.den_prim, heapStorePrim, Erased.out_mk]; rfl

/-! ### Part 3: Exact `vec 8` (`512`-bit) Arithmetic Procedures -/

/-- Exact 8-word encoding of `n : ℕ` modulo `2^512`. -/
@[expose] def wordsOfNat8 (n : ℕ) : Fin 8 → Crypto.Word :=
  fun i => BitVec.ofNat 64 (n / 2 ^ (64 * i.1))

lemma natOfWords_wordsOfNat8 (n : ℕ) : natOfWords (wordsOfNat8 n) = n % 2 ^ 512 := by
  suffices h : ∀ k : ℕ,
      wordsNum (List.ofFn fun i : Fin k => BitVec.ofNat 64 (n / 2 ^ (64 * i.1))) =
        n % 2 ^ (64 * k) by
    simpa [natOfWords, wordsOfNat8] using h 8
  intro k
  induction k with
  | zero => simp [wordsNum, Nat.mod_one]
  | succ k ih =>
    have hsplit : (List.ofFn fun i : Fin (k + 1) => BitVec.ofNat 64 (n / 2 ^ (64 * i.1))) =
        (List.ofFn fun i : Fin k => BitVec.ofNat 64 (n / 2 ^ (64 * i.1))) ++
          [BitVec.ofNat 64 (n / 2 ^ (64 * k))] := by
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      by_cases hj : j < k
      · simp [hj]
      · have hjk : j = k := by simp at h1; omega
        subst hjk; simp
    rw [hsplit, wordsNum_append_single, List.length_ofFn, ih, BitVec.toNat_ofNat]
    rw [Nat.mul_succ, Nat.pow_add]
    have hmod_mul : ∀ (a b : ℕ), n % a + a * ((n / a) % b) = n % (a * b) := by
      intro a b
      have h1 := Nat.div_add_mod n a
      have h2 := Nat.div_add_mod (n / a) b
      have h3 : n = a * b * (n / a / b) + (n % a + a * ((n / a) % b)) := by nlinarith
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp only [Nat.mod_zero, mul_zero]; linarith [h1]
        · have hlt : n % a + a * ((n / a) % b) < a * b := by
            have ha1 : n % a < a := Nat.mod_lt n ha
            have hb1 : (n / a) % b + 1 ≤ b := Nat.mod_lt (n / a) hb
            nlinarith
          conv_rhs => rw [h3]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    exact hmod_mul (2 ^ (64 * k)) (2 ^ 64)

lemma natOfWords_wordsOfNat8_of_lt {n : ℕ} (hn : n < 2 ^ 512) :
    natOfWords (wordsOfNat8 n) = n := by
  rw [natOfWords_wordsOfNat8, Nat.mod_eq_of_lt hn]

/-- Set `x : vec 8` to the literal constant `B % 2^512`. -/
@[expose] proc vec8SetConstProc (B : ℕ)
    (var x : vec 8)
    using Arity.empty.withCoin.qsig :=
  x[0] := BitVec.ofNat 64 (B / 2 ^ 0)
  x[1] := BitVec.ofNat 64 (B / 2 ^ 64)
  x[2] := BitVec.ofNat 64 (B / 2 ^ 128)
  x[3] := BitVec.ofNat 64 (B / 2 ^ 192)
  x[4] := BitVec.ofNat 64 (B / 2 ^ 256)
  x[5] := BitVec.ofNat 64 (B / 2 ^ 320)
  x[6] := BitVec.ofNat 64 (B / 2 ^ 384)
  x[7] := BitVec.ofNat 64 (B / 2 ^ 448)

theorem den_vec8SetConstProc (B : ℕ) (x : Fin 8 → Crypto.Word) :
    ⟦vec8SetConstProc B⟧ () (x, ()) = .done (wordsOfNat8 B, ()) := by
  run_proc [vec8SetConstProc]
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  funext i
  fin_cases i <;> rfl

/-- Generic ripple-carry induction for `Fin.foldl 8` over `Fin 8 → Crypto.Word`
(no `Fin.foldl` unrolling, zero exponential term blowup!). -/
private lemma foldl_limb_arith
    (step : Crypto.Word → Crypto.Word → Crypto.Word → Crypto.Word × Crypto.Word)
    (P : Crypto.Word → Prop) (m : ℕ)
    (x y : Fin 8 → Crypto.Word) (car0 : Crypto.Word) (hcar0 : P car0)
    (hstep : ∀ (i : Fin 8) (a car : Crypto.Word), P car →
      P (step a (y i) car).2 ∧
      (step a (y i) car).1.toNat + 2 ^ 64 * (step a (y i) car).2.toNat =
        a.toNat * m + (y i).toNat + car.toNat) :
    let res := Fin.foldl 8 (fun (st : (Fin 8 → Crypto.Word) × Crypto.Word) (i : Fin 8) =>
      let r := step (st.1 i) (y i) st.2
      (Function.update st.1 i r.1, r.2)) (x, car0)
    natOfWords res.1 = (natOfWords x * m + natOfWords y + car0.toNat) % 2 ^ 512 := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ 8),
      let res := Fin.foldl k (fun (st : (Fin 8 → Crypto.Word) × Crypto.Word) (i : Fin k) =>
        let idx : Fin 8 := ⟨i.1, by omega⟩
        let r := step (st.1 idx) (y idx) st.2
        (Function.update st.1 idx r.1, r.2)) (x, car0)
      P res.2 ∧
      (∀ j : Fin 8, k ≤ j.1 → res.1 j = x j) ∧
      wordsNum (List.ofFn fun i : Fin k => res.1 ⟨i.1, by omega⟩) + 2 ^ (64 * k) * res.2.toNat =
        wordsNum (List.ofFn fun i : Fin k => x ⟨i.1, by omega⟩) * m +
        wordsNum (List.ofFn fun i : Fin k => y ⟨i.1, by omega⟩) + car0.toNat := by
    intro k
    induction k with
    | zero =>
      intro _; simp [wordsNum, hcar0]
    | succ k ih =>
      intro hk
      obtain ⟨hPk, htail, hsumk⟩ := ih (by omega)
      set prev := Fin.foldl k (fun (st : (Fin 8 → Crypto.Word) × Crypto.Word) (i : Fin k) =>
        let idx : Fin 8 := ⟨i.1, by omega⟩
        let r := step (st.1 idx) (y idx) st.2
        (Function.update st.1 idx r.1, r.2)) (x, car0)
      have hfold : Fin.foldl (k + 1) (fun (st : (Fin 8 → Crypto.Word) × Crypto.Word) (i : Fin (k + 1)) =>
          let idx : Fin 8 := ⟨i.1, by omega⟩
          let r := step (st.1 idx) (y idx) st.2
          (Function.update st.1 idx r.1, r.2)) (x, car0) =
        let idx : Fin 8 := ⟨k, by omega⟩
        let r := step (prev.1 idx) (y idx) prev.2
        (Function.update prev.1 idx r.1, r.2) := by
        rw [Fin.foldl_succ_last]; rfl
      rw [hfold]
      dsimp only
      have hprev_k : prev.1 ⟨k, by omega⟩ = x ⟨k, by omega⟩ := htail ⟨k, by omega⟩ le_rfl
      rw [hprev_k]
      obtain ⟨hPk1, hst⟩ := hstep ⟨k, by omega⟩ (x ⟨k, by omega⟩) prev.2 hPk
      refine ⟨hPk1, ?_, ?_⟩
      · intro j hj
        rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega)]
        exact htail j (by omega)
      · have hsplit : ∀ (z : Fin 8 → Crypto.Word),
            wordsNum (List.ofFn fun i : Fin (k + 1) => z ⟨i.1, by omega⟩) =
              wordsNum (List.ofFn fun i : Fin k => z ⟨i.1, by omega⟩) +
                2 ^ (64 * k) * (z ⟨k, by omega⟩).toNat := by
          intro z
          have hl : (List.ofFn fun i : Fin (k + 1) => z ⟨i.1, by omega⟩) =
              (List.ofFn fun i : Fin k => z ⟨i.1, by omega⟩) ++ [z ⟨k, by omega⟩] := by
            apply List.ext_getElem (by simp)
            intro j h1 h2
            simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
            by_cases hj : j < k
            · simp [hj]
            · have hjk : j = k := by simp at h1; omega
              subst hjk; simp
          rw [hl, wordsNum_append_single, List.length_ofFn]
        rw [hsplit (Function.update prev.1 ⟨k, by omega⟩ _), hsplit x, hsplit y, Function.update_self]
        have hpref_eq : (List.ofFn fun i : Fin k => Function.update prev.1 ⟨k, by omega⟩
            (step (x ⟨k, by omega⟩) (y ⟨k, by omega⟩) prev.2).1 ⟨i.1, by omega⟩) =
            List.ofFn fun i : Fin k => prev.1 ⟨i.1, by omega⟩ := by
          apply List.ext_getElem (by simp)
          intro j h1 h2
          simp only [List.getElem_ofFn]
          rw [Function.update_of_ne (by
            intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; simp at h1; omega)]
        rw [hpref_eq]
        have hpow : 2 ^ (64 * (k + 1)) = 2 ^ (64 * k) * 2 ^ 64 := by
          rw [Nat.mul_succ, Nat.pow_add]
        rw [hpow]
        set B := 2 ^ (64 * k)
        calc wordsNum (List.ofFn fun i : Fin k => prev.1 ⟨i.1, by omega⟩) +
              B * (step (x ⟨k, by omega⟩) (y ⟨k, by omega⟩) prev.2).1.toNat +
              B * 2 ^ 64 * (step (x ⟨k, by omega⟩) (y ⟨k, by omega⟩) prev.2).2.toNat
            = wordsNum (List.ofFn fun i : Fin k => prev.1 ⟨i.1, by omega⟩) +
              B * ((step (x ⟨k, by omega⟩) (y ⟨k, by omega⟩) prev.2).1.toNat +
                2 ^ 64 * (step (x ⟨k, by omega⟩) (y ⟨k, by omega⟩) prev.2).2.toNat) := by ring
          _ = wordsNum (List.ofFn fun i : Fin k => prev.1 ⟨i.1, by omega⟩) +
              B * ((x ⟨k, by omega⟩).toNat * m + (y ⟨k, by omega⟩).toNat + prev.2.toNat) := by rw [hst]
          _ = (wordsNum (List.ofFn fun i : Fin k => prev.1 ⟨i.1, by omega⟩) + B * prev.2.toNat) +
              B * (x ⟨k, by omega⟩).toNat * m + B * (y ⟨k, by omega⟩).toNat := by ring
          _ = (wordsNum (List.ofFn fun i : Fin k => x ⟨i.1, by omega⟩) * m +
              wordsNum (List.ofFn fun i : Fin k => y ⟨i.1, by omega⟩) + car0.toNat) +
              B * (x ⟨k, by omega⟩).toNat * m + B * (y ⟨k, by omega⟩).toNat := by rw [hsumk]
          _ = (wordsNum (List.ofFn fun i : Fin k => x ⟨i.1, by omega⟩) + B * (x ⟨k, by omega⟩).toNat) * m +
              (wordsNum (List.ofFn fun i : Fin k => y ⟨i.1, by omega⟩) + B * (y ⟨k, by omega⟩).toNat) +
              car0.toNat := by ring
  obtain ⟨_, _, h8⟩ := hprefix 8 le_rfl
  dsimp only
  have h8' : natOfWords (Fin.foldl 8 (fun (st : (Fin 8 → Crypto.Word) × Crypto.Word) (i : Fin 8) =>
        let r := step (st.1 i) (y i) st.2
        (Function.update st.1 i r.1, r.2)) (x, car0)).1 +
      2 ^ 512 * (Fin.foldl 8 (fun (st : (Fin 8 → Crypto.Word) × Crypto.Word) (i : Fin 8) =>
        let r := step (st.1 i) (y i) st.2
        (Function.update st.1 i r.1, r.2)) (x, car0)).2.toNat =
      natOfWords x * m + natOfWords y + car0.toNat := by
    simpa [natOfWords] using h8
  have hlt : natOfWords (Fin.foldl 8 (fun (st : (Fin 8 → Crypto.Word) × Crypto.Word) (i : Fin 8) =>
        let r := step (st.1 i) (y i) st.2
        (Function.update st.1 i r.1, r.2)) (x, car0)).1 < 2 ^ 512 := by
    simpa [natOfWords, List.length_ofFn] using
      wordsNum_lt (List.ofFn (Fin.foldl 8 (fun (st : (Fin 8 → Crypto.Word) × Crypto.Word) (i : Fin 8) =>
        let r := step (st.1 i) (y i) st.2
        (Function.update st.1 i r.1, r.2)) (x, car0)).1)
  rw [← h8', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Lift a `(Fin 1 → Word) × (Fin 8 → Word) × Unit` fold (produced by `run_proc`) to a clean
`(Fin 8 → Word) × Word` fold with ZERO unfolding of `Fin.foldl 8`. -/
private lemma foldl_lift_carry
    (f1 : (Fin 1 → Crypto.Word) × (Fin 8 → Crypto.Word) × Unit → Fin 8 →
      (Fin 1 → Crypto.Word) × (Fin 8 → Crypto.Word) × Unit)
    (f2 : (Fin 8 → Crypto.Word) × Crypto.Word → Fin 8 → (Fin 8 → Crypto.Word) × Crypto.Word)
    (c0 : Fin 1 → Crypto.Word) (x0 : Fin 8 → Crypto.Word) (car0 : Crypto.Word)
    (h0 : c0 0 = car0)
    (hstep : ∀ (car : Fin 1 → Crypto.Word) (x : Fin 8 → Crypto.Word) (i : Fin 8),
      (f1 (car, x, ()) i).2.1 = (f2 (x, car 0) i).1 ∧
      (f1 (car, x, ()) i).1 0 = (f2 (x, car 0) i).2) :
    (Fin.foldl 8 f1 (c0, x0, ())).2.1 = (Fin.foldl 8 f2 (x0, car0)).1 := by
  suffices h : ∀ k (hk : k ≤ 8),
      let r1 := Fin.foldl k (fun st (i : Fin k) => f1 st ⟨i.1, by omega⟩) (c0, x0, ())
      let r2 := Fin.foldl k (fun st (i : Fin k) => f2 st ⟨i.1, by omega⟩) (x0, car0)
      r1.2.1 = r2.1 ∧ r1.1 0 = r2.2 from (h 8 le_rfl).1
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, h0⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    dsimp only [Fin.val_castSucc, Fin.val_last]
    set p1 := Fin.foldl k (fun st (i : Fin k) => f1 st ⟨i.1, by omega⟩) (c0, x0, ())
    set p2 := Fin.foldl k (fun st (i : Fin k) => f2 st ⟨i.1, by omega⟩) (x0, car0)
    rcases p1 with ⟨car1, x1, ⟨⟩⟩
    rcases p2 with ⟨x2, car2⟩
    dsimp only at h1 h2 ⊢
    subst h1; subst h2
    exact hstep car1 x1 ⟨k, by omega⟩

/-- Parameterized `K`-limb version of `vec8AddWordProc` (keeps `Fin.foldl K` unrolled-free!). -/
@[expose] proc vecKAddWordProc (K : ℕ)
    (in c : vec 1)
    (var x : vec K)
    using Arity.empty.withCoin.qsig :=
  var carry : vec 1
  carry[0] := c[0]
  for i in range K do
    let old := x[i]
    let s := old + carry[0]
    x[i] := s
    if s < old then
      carry[0] := 1
    else
      carry[0] := 0

/-- Add a single 64-bit word `c[0]` to `x : vec 8` modulo `2^512`. -/
@[expose] abbrev vec8AddWordProc := vecKAddWordProc 8

theorem den_vec8AddWordProc (c : Fin 1 → Crypto.Word) (x : Fin 8 → Crypto.Word) :
    ∃ x' : Fin 8 → Crypto.Word,
      ⟦vec8AddWordProc⟧ (c, ()) (x, ()) = .done (x', ()) ∧
      natOfWords x' = (natOfWords x + (c 0).toNat) % 2 ^ 512 := by
  have hgen : ∀ (K : ℕ) (xK : Fin K → Crypto.Word),
      ⟦vecKAddWordProc K⟧ (c, ()) (xK, ()) =
        .done ((Fin.foldl K (fun (st : (Fin 1 → Crypto.Word) × (Fin K → Crypto.Word) × Unit) (i : Fin K) =>
          let old := st.2.1 i
          let s := old + st.1 0
          (if s < old then Function.update st.1 0 1#64 else Function.update st.1 0 0#64,
           Function.update st.2.1 i s, ()))
          (Function.update (fun _ => 0#64) 0 (c 0), xK, ())).2.1, ()) := by
    intro K xK
    run_proc [vecKAddWordProc]
    refine congrArg ITree.done (Prod.ext ?_ rfl)
    refine congrArg (fun p : (Fin 1 → Crypto.Word) × (Fin K → Crypto.Word) × Unit => p.2.1) ?_
    have hfn : ∀ (st : (Fin 1 → Crypto.Word) × (Fin K → Crypto.Word) × Unit) (i : Fin K),
        ((if st.2.1 i + st.1 ⟨0, by decide⟩ < st.2.1 i then
            (Function.update st.2.1 i (st.2.1 i + st.1 ⟨0, by decide⟩), Function.update st.1 ⟨0, by decide⟩ 1, ())
          else
            (Function.update st.2.1 i (st.2.1 i + st.1 ⟨0, by decide⟩), Function.update st.1 ⟨0, by decide⟩ 0, ())).2.1,
         (if st.2.1 i + st.1 ⟨0, by decide⟩ < st.2.1 i then
            (Function.update st.2.1 i (st.2.1 i + st.1 ⟨0, by decide⟩), Function.update st.1 ⟨0, by decide⟩ 1, ())
          else
            (Function.update st.2.1 i (st.2.1 i + st.1 ⟨0, by decide⟩), Function.update st.1 ⟨0, by decide⟩ 0, ())).1,
         st.2.2) =
        (if st.2.1 i + st.1 0 < st.2.1 i then Function.update st.1 0 1#64 else Function.update st.1 0 0#64,
         Function.update st.2.1 i (st.2.1 i + st.1 0), ()) := by
      intro st i; rcases st with ⟨s1, s2, ⟨⟩⟩
      simp only [Fin.mk_zero, wordBits]
      split_ifs <;> rfl
    exact congrFun (congrArg (Fin.foldl K) (funext fun st => funext fun i => hfn st i)) _
  rw [show ⟦vec8AddWordProc⟧ (c, ()) (x, ()) = ⟦vecKAddWordProc 8⟧ (c, ()) (x, ()) from rfl, hgen 8 x]
  refine ⟨_, rfl, ?_⟩
  let step : Crypto.Word → Crypto.Word → Crypto.Word → Crypto.Word × Crypto.Word :=
    fun old _ car => (old + car, if old + car < old then 1#64 else 0#64)
  have hmain := foldl_limb_arith step (fun _ => True) 1 x (fun _ => 0#64) (c 0) trivial fun _ old car _ => by
    refine ⟨trivial, ?_⟩
    dsimp only [step]
    have ho : old.toNat < 2 ^ 64 := old.isLt
    have hc : car.toNat < 2 ^ 64 := car.isLt
    by_cases h : old.toNat + car.toNat < 2 ^ 64
    · have hsum : (old + car).toNat = old.toNat + car.toNat := by
        rw [BitVec.toNat_add, show 2 ^ wordBits = 2 ^ 64 from rfl, Nat.mod_eq_of_lt h]
      have hlt : ¬(old + car < old) := by rw [BitVec.lt_def, hsum]; omega
      simp only [hlt, ↓reduceIte, BitVec.toNat_ofNat, wordBits, Nat.zero_mod, mul_zero, add_zero, mul_one, hsum]
    · have hsum : (old + car).toNat = old.toNat + car.toNat - 2 ^ 64 := by
        rw [BitVec.toNat_add, show 2 ^ wordBits = 2 ^ 64 from rfl]; omega
      have hlt : old + car < old := by rw [BitVec.lt_def, hsum]; omega
      simp only [hlt, ↓reduceIte, BitVec.toNat_ofNat, wordBits, show 1 % 2 ^ 64 = 1 by decide, Nat.zero_mod,
        mul_one, add_zero, hsum]
      omega
  have hzero : natOfWords (fun _ : Fin 8 => 0#64) = 0 := by decide
  rw [hzero, mul_one, add_zero] at hmain
  rw [foldl_lift_carry
    (f2 := fun (st : (Fin 8 → Crypto.Word) × Crypto.Word) (i : Fin 8) =>
      let r := step (st.1 i) 0#64 st.2
      (Function.update st.1 i r.1, r.2))
    (car0 := c 0)
    (h0 := by simp)
    (hstep := fun car xv i => by dsimp only [step]; split_ifs <;> simp)]
  exact hmain

/-- Parameterized `K`-limb version of `vec8MulConstAddProc`. -/
@[expose] proc vecKMulConstAddProc (K m : ℕ) (_hm : m < 2 ^ 32)
    (in c : vec 1)
    (var x : vec K)
    using Arity.empty.withCoin.qsig :=
  var carry : vec 1
  carry[0] := c[0]
  for i in range K do
    let lo := x[i] &&& 0xFFFFFFFF#64
    let hi := x[i] >>> 32
    let t0 := lo * BitVec.ofNat 64 m + carry[0]
    let t1 := hi * BitVec.ofNat 64 m + (t0 >>> 32)
    x[i] := (t0 &&& 0xFFFFFFFF#64) ||| (t1 <<< 32)
    carry[0] := t1 >>> 32

/-- Multiply `x : vec 8` by a small constant `m < 2^32` and add `c[0] < 2^32`, modulo `2^512`. -/
@[expose] abbrev vec8MulConstAddProc (m : ℕ) (hm : m < 2 ^ 32) := vecKMulConstAddProc 8 m hm

theorem den_vec8MulConstAddProc (m : ℕ) (hm : m < 2 ^ 32)
    (c : Fin 1 → Crypto.Word) (hc : (c 0).toNat < 2 ^ 32) (x : Fin 8 → Crypto.Word) :
    ∃ x' : Fin 8 → Crypto.Word,
      ⟦vec8MulConstAddProc m hm⟧ (c, ()) (x, ()) = .done (x', ()) ∧
      natOfWords x' = (natOfWords x * m + (c 0).toNat) % 2 ^ 512 := by
  have hgen : ∀ (K : ℕ) (xK : Fin K → Crypto.Word),
      ⟦vecKMulConstAddProc K m hm⟧ (c, ()) (xK, ()) =
        .done ((Fin.foldl K (fun (st : (Fin 1 → Crypto.Word) × (Fin K → Crypto.Word) × Unit) (i : Fin K) =>
          let lo := st.2.1 i &&& 0xFFFFFFFF#64
          let hi := st.2.1 i >>> 32
          let t0 := lo * BitVec.ofNat 64 m + st.1 0
          let t1 := hi * BitVec.ofNat 64 m + (t0 >>> 32)
          (Function.update st.1 0 (t1 >>> 32),
           Function.update st.2.1 i ((t0 &&& 0xFFFFFFFF#64) ||| (t1 <<< 32)), ()))
          (Function.update (fun _ => 0#64) 0 (c 0), xK, ())).2.1, ()) := by
    intro K xK
    run_proc [vecKMulConstAddProc]
  rw [show ⟦vec8MulConstAddProc m hm⟧ (c, ()) (x, ()) = ⟦vecKMulConstAddProc 8 m hm⟧ (c, ()) (x, ()) from rfl,
      hgen 8 x]
  refine ⟨_, rfl, ?_⟩
  have hlimb : ∀ (limb car : Crypto.Word), car.toNat < 2 ^ 32 →
      let lo := limb &&& 0xFFFFFFFF#64
      let hi := limb >>> 32
      let t0 := lo * BitVec.ofNat 64 m + car
      let t1 := hi * BitVec.ofNat 64 m + (t0 >>> 32)
      let res := (t0 &&& 0xFFFFFFFF#64) ||| (t1 <<< 32)
      let car' := t1 >>> 32
      car'.toNat < 2 ^ 32 ∧
      res.toNat + 2 ^ 64 * car'.toNat = limb.toNat * m + car.toNat := by
    intro limb car hcar
    dsimp only
    have hlo : (limb &&& 0xFFFFFFFF#64).toNat = limb.toNat % 2 ^ 32 := by
      have h : (0xFFFFFFFF#64 : Crypto.Word) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
      rw [h, BitVec.toNat_and, BitVec.toNat_ofNat]
      exact Nat.and_two_pow_sub_one_eq_mod limb.toNat 32
    have hhi : (limb >>> 32).toNat = limb.toNat / 2 ^ 32 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlo_lt : (limb &&& 0xFFFFFFFF#64).toNat < 2 ^ 32 := by rw [hlo]; exact Nat.mod_lt _ (by omega)
    have hhi_lt : (limb >>> 32).toNat < 2 ^ 32 := by
      rw [hhi]; have : limb.toNat < 2 ^ 64 := limb.isLt; omega
    have hm64 : (BitVec.ofNat 64 m).toNat = m := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    set lo := limb &&& 0xFFFFFFFF#64
    set hi := limb >>> 32
    set t0 := lo * BitVec.ofNat 64 m + car
    have ht0 : t0.toNat = lo.toNat * m + car.toNat := by
      have hmul_lt : lo.toNat * m < 2 ^ 64 := by nlinarith
      have hadd_lt : lo.toNat * m + car.toNat < 2 ^ 64 := by nlinarith
      simp only [t0, BitVec.toNat_add, BitVec.toNat_mul, wordBits, hm64, Nat.mod_eq_of_lt hmul_lt,
        Nat.mod_eq_of_lt hadd_lt]
    have ht0_hi : (t0 >>> 32).toNat = t0.toNat / 2 ^ 32 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have ht0_hi_lt : (t0 >>> 32).toNat < 2 ^ 32 := by
      rw [ht0_hi]; have : t0.toNat < 2 ^ 64 := t0.isLt; omega
    set t1 := hi * BitVec.ofNat 64 m + (t0 >>> 32)
    have ht1 : t1.toNat = hi.toNat * m + t0.toNat / 2 ^ 32 := by
      have hmul_lt : hi.toNat * m < 2 ^ 64 := by nlinarith
      have hadd_lt : hi.toNat * m + (t0 >>> 32).toNat < 2 ^ 64 := by nlinarith
      simp only [t1, BitVec.toNat_add, BitVec.toNat_mul, wordBits, hm64, Nat.mod_eq_of_lt hmul_lt,
        Nat.mod_eq_of_lt hadd_lt]
      rw [ht0_hi]
    have ht1_hi : (t1 >>> 32).toNat = t1.toNat / 2 ^ 32 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have ht1_hi_lt : (t1 >>> 32).toNat < 2 ^ 32 := by
      rw [ht1_hi]; have : t1.toNat < 2 ^ 64 := t1.isLt; omega
    have hres : ((t0 &&& 0xFFFFFFFF#64) ||| (t1 <<< 32)).toNat =
        t0.toNat % 2 ^ 32 + 2 ^ 32 * (t1.toNat % 2 ^ 32) := by
      have ht0_lo : (t0 &&& 0xFFFFFFFF#64).toNat = t0.toNat % 2 ^ 32 := by
        have h : (0xFFFFFFFF#64 : Crypto.Word) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
        rw [h, BitVec.toNat_and, BitVec.toNat_ofNat]
        exact Nat.and_two_pow_sub_one_eq_mod t0.toNat 32
      have ht1_shl : (t1 <<< 32).toNat = (t1.toNat % 2 ^ 32) * 2 ^ 32 := by
        rw [BitVec.toNat_shiftLeft, show 2 ^ wordBits = 2 ^ 64 from rfl, Nat.shiftLeft_eq]
        have : (t1.toNat * 2 ^ 32) % (2 ^ 32 * 2 ^ 32) = (t1.toNat % 2 ^ 32) * 2 ^ 32 := by
          rw [Nat.mul_mod_mul_right]
        simpa [show (2 ^ 64 : ℕ) = 2 ^ 32 * 2 ^ 32 by decide] using this
      have hdisj : ((t0 &&& 0xFFFFFFFF#64) &&& (t1 <<< 32)) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro k
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
        by_cases hk : k < 32
        · simp [show ¬(32 ≤ k) by omega]
        · have h0 : (0xFFFFFFFF#64 : Crypto.Word).getLsbD k = false := by
            rw [show (0xFFFFFFFF#64 : Crypto.Word) = BitVec.ofNat 64 (2 ^ 32 - 1) by decide,
              BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
            simp [hk]
          simp [h0]
      have hor_add : ((t0 &&& 0xFFFFFFFF#64) ||| (t1 <<< 32)) =
          (t0 &&& 0xFFFFFFFF#64) + (t1 <<< 32) :=
        (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm
      rw [hor_add, BitVec.toNat_add, show 2 ^ wordBits = 2 ^ 64 from rfl, ht0_lo, ht1_shl]
      have hlt : t0.toNat % 2 ^ 32 + (t1.toNat % 2 ^ 32) * 2 ^ 32 < 2 ^ 64 := by
        have := Nat.mod_lt t0.toNat (show 0 < 2 ^ 32 by omega)
        have := Nat.mod_lt t1.toNat (show 0 < 2 ^ 32 by omega)
        omega
      rw [Nat.mod_eq_of_lt hlt]; ring
    refine ⟨ht1_hi_lt, ?_⟩
    rw [hres, ht1_hi]
    have hsplit_limb : limb.toNat = lo.toNat + 2 ^ 32 * hi.toNat := by
      rw [hlo, hhi]; omega
    have hsplit_t0 : t0.toNat = t0.toNat % 2 ^ 32 + 2 ^ 32 * (t0.toNat / 2 ^ 32) := by omega
    have hsplit_t1 : t1.toNat = t1.toNat % 2 ^ 32 + 2 ^ 32 * (t1.toNat / 2 ^ 32) := by omega
    nlinarith
  let step : Crypto.Word → Crypto.Word → Crypto.Word → Crypto.Word × Crypto.Word :=
    fun limb _ car =>
      let lo := limb &&& 0xFFFFFFFF#64
      let hi := limb >>> 32
      let t0 := lo * BitVec.ofNat 64 m + car
      let t1 := hi * BitVec.ofNat 64 m + (t0 >>> 32)
      ((t0 &&& 0xFFFFFFFF#64) ||| (t1 <<< 32), t1 >>> 32)
  have hmain := foldl_limb_arith step (fun car => car.toNat < 2 ^ 32) m x (fun _ => 0#64) (c 0) hc
    fun _ limb car hcar => by
      obtain ⟨h1, h2⟩ := hlimb limb car hcar
      refine ⟨h1, ?_⟩
      change _ + 2 ^ 64 * _ = limb.toNat * m + (0#64 : Crypto.Word).toNat + car.toNat
      simpa only [BitVec.toNat_ofNat, wordBits, Nat.zero_mod, add_zero] using h2
  have hzero : natOfWords (fun _ : Fin 8 => 0#64) = 0 := by decide
  rw [hzero, add_zero] at hmain
  rw [foldl_lift_carry
    (f2 := fun (st : (Fin 8 → Crypto.Word) × Crypto.Word) (i : Fin 8) =>
      let r := step (st.1 i) 0#64 st.2
      (Function.update st.1 i r.1, r.2))
    (car0 := c 0)
    (h0 := by simp)
    (hstep := fun car xv i => by dsimp only [step]; exact ⟨rfl, by simp⟩)]
  exact hmain

/-- Parameterized `K`-limb version of `vec8AddProc`. -/
@[expose] proc vecKAddProc (K : ℕ)
    (in y : vec K)
    (var x : vec K)
    using Arity.empty.withCoin.qsig :=
  var carry : vec 1
  carry[0] := 0
  for i in range K do
    let old := x[i]
    let s1 := old + y[i]
    var c1 : vec 1
    if s1 < old then
      c1[0] := 1
    else
      c1[0] := 0
    let s2 := s1 + carry[0]
    var c2 : vec 1
    if s2 < s1 then
      c2[0] := 1
    else
      c2[0] := 0
    x[i] := s2
    carry[0] := c1[0] + c2[0]

/-- Add two `vec 8` numbers `x := (x + y) mod 2^512`. -/
@[expose] abbrev vec8AddProc := vecKAddProc 8

theorem den_vec8AddProc (y x : Fin 8 → Crypto.Word) :
    ∃ x' : Fin 8 → Crypto.Word,
      ⟦vec8AddProc⟧ (y, ()) (x, ()) = .done (x', ()) ∧
      natOfWords x' = (natOfWords x + natOfWords y) % 2 ^ 512 := by
  have hgen : ∀ (K : ℕ) (yK xK : Fin K → Crypto.Word),
      ⟦vecKAddProc K⟧ (yK, ()) (xK, ()) =
        .done ((Fin.foldl K (fun (st : (Fin 1 → Crypto.Word) × (Fin K → Crypto.Word) × Unit) (i : Fin K) =>
          let old := st.2.1 i
          let s1 := old + yK i
          let c1 : Crypto.Word := if s1 < old then 1#64 else 0#64
          let s2 := s1 + st.1 0
          let c2 : Crypto.Word := if s2 < s1 then 1#64 else 0#64
          (Function.update st.1 0 (c1 + c2), Function.update st.2.1 i s2, ()))
          (Function.update (fun _ => 0#64) 0 0#64, xK, ())).2.1, ()) := by
    intro K yK xK
    run_proc [vecKAddProc]
    refine congrArg ITree.done (Prod.ext ?_ rfl)
    refine congrArg (fun p : (Fin 1 → Crypto.Word) × (Fin K → Crypto.Word) × Unit => p.2.1) ?_
    refine congrFun (congrArg (Fin.foldl K) (funext fun st => funext fun i => ?_)) _
    rcases st with ⟨s1, s2, ⟨⟩⟩
    simp only [Fin.mk_zero]
    split_ifs <;> simp [wordBits] <;> rfl
  rw [show ⟦vec8AddProc⟧ (y, ()) (x, ()) = ⟦vecKAddProc 8⟧ (y, ()) (x, ()) from rfl, hgen 8 y x]
  refine ⟨_, rfl, ?_⟩
  have hlimb : ∀ (a b car : Crypto.Word), car.toNat ≤ 1 →
      let s1 := a + b
      let c1 := if s1 < a then 1#64 else 0#64
      let s2 := s1 + car
      let c2 := if s2 < s1 then 1#64 else 0#64
      (c1 + c2).toNat ≤ 1 ∧
      s2.toNat + 2 ^ 64 * (c1 + c2).toNat = a.toNat + b.toNat + car.toNat := by
    intro a b car hcar
    dsimp only
    have ha : a.toNat < 2 ^ 64 := a.isLt
    have hb : b.toNat < 2 ^ 64 := b.isLt
    by_cases h1 : a.toNat + b.toNat < 2 ^ 64
    · have hs1 : (a + b).toNat = a.toNat + b.toNat := by
        rw [BitVec.toNat_add, show 2 ^ wordBits = 2 ^ 64 from rfl, Nat.mod_eq_of_lt h1]
      have hlt1 : ¬(a + b < a) := by rw [BitVec.lt_def, hs1]; omega
      simp only [hlt1, ↓reduceIte, BitVec.zero_add]
      by_cases h2 : (a + b).toNat + car.toNat < 2 ^ 64
      · have hs2 : (a + b + car).toNat = (a + b).toNat + car.toNat := by
          rw [BitVec.toNat_add]; simp only [wordBits]; exact Nat.mod_eq_of_lt h2
        have hlt2 : ¬(a + b + car < a + b) := by rw [BitVec.lt_def, hs2]; omega
        simp only [hlt2, ↓reduceIte, BitVec.toNat_ofNat, wordBits, Nat.zero_mod, mul_zero, add_zero, hs2, hs1]
        exact ⟨Nat.zero_le _, trivial⟩
      · have hs2 : (a + b + car).toNat = (a + b).toNat + car.toNat - 2 ^ 64 := by
          rw [BitVec.toNat_add]; simp only [wordBits]; omega
        have hlt2 : a + b + car < a + b := by rw [BitVec.lt_def, hs2]; omega
        simp only [hlt2, ↓reduceIte, BitVec.toNat_ofNat, wordBits, show 1 % 2 ^ 64 = 1 by decide, mul_one, hs2, hs1]
        exact ⟨le_rfl, by omega⟩
    · have hs1 : (a + b).toNat = a.toNat + b.toNat - 2 ^ 64 := by
        rw [BitVec.toNat_add]; simp only [wordBits]; omega
      have hlt1 : a + b < a := by rw [BitVec.lt_def, hs1]; omega
      have h2 : (a + b).toNat + car.toNat < 2 ^ 64 := by omega
      have hs2 : (a + b + car).toNat = (a + b).toNat + car.toNat := by
        rw [BitVec.toNat_add, show 2 ^ wordBits = 2 ^ 64 from rfl, Nat.mod_eq_of_lt h2]
      have hlt2 : ¬(a + b + car < a + b) := by rw [BitVec.lt_def, hs2]; omega
      simp only [hlt1, hlt2, ↓reduceIte, BitVec.add_zero, BitVec.toNat_ofNat, wordBits,
        show 1 % 2 ^ 64 = 1 by decide, mul_one, hs2, hs1]
      exact ⟨le_rfl, by omega⟩
  let step : Crypto.Word → Crypto.Word → Crypto.Word → Crypto.Word × Crypto.Word :=
    fun a b car =>
      let s1 := a + b
      let c1 := if s1 < a then 1#64 else 0#64
      let s2 := s1 + car
      let c2 := if s2 < s1 then 1#64 else 0#64
      (s2, c1 + c2)
  have hmain := foldl_limb_arith step (fun car => car.toNat ≤ 1) 1 x y 0#64 (by decide)
    fun i a car hcar => by
      obtain ⟨h1, h2⟩ := hlimb a (y i) car hcar
      exact ⟨h1, by simpa only [mul_one] using h2⟩
  simp only [mul_one, BitVec.toNat_ofNat, wordBits, Nat.zero_mod, add_zero] at hmain
  rw [foldl_lift_carry
    (f2 := fun (st : (Fin 8 → Crypto.Word) × Crypto.Word) (i : Fin 8) =>
      let r := step (st.1 i) (y i) st.2
      (Function.update st.1 i r.1, r.2))
    (car0 := 0#64)
    (h0 := by simp)
    (hstep := fun car xv i => by dsimp only [step]; exact ⟨rfl, by simp⟩)]
  exact hmain

/-- Compare `x < y` on `vec 8`: sets `lt[0] := 1` iff `natOfWords x < natOfWords y`, else `0`. -/
@[expose] proc vec8LtProc
    (in x : vec 8)
    (in y : vec 8)
    (var lt : vec 1)
    using Arity.empty.withCoin.qsig :=
  lt[0] := 0
  for i in range 8 do
    if x[i] < y[i] then
      lt[0] := 1
    else
      if y[i] < x[i] then
        lt[0] := 0

theorem den_vec8LtProc (x y : Fin 8 → Crypto.Word) (lt : Fin 1 → Crypto.Word) :
    ⟦vec8LtProc⟧ (x, y, ()) (lt, ()) =
      .done (fun _ => if natOfWords x < natOfWords y then 1#64 else 0#64, ()) := by
  run_proc [vec8LtProc]
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  funext idx; fin_cases idx
  simp only [apply_ite Prod.fst]
  suffices h : ∀ (k : ℕ) (hk : k ≤ 8),
      (Fin.foldl k (fun (st : Fin 1 → Crypto.Word) (i : Fin k) =>
        if x ⟨i.1, by omega⟩ < y ⟨i.1, by omega⟩ then Function.update st 0 1#64
        else if y ⟨i.1, by omega⟩ < x ⟨i.1, by omega⟩ then Function.update st 0 0#64
        else st) (Function.update lt 0 0#64)) 0 =
      if wordsNum (List.ofFn fun i : Fin k => x ⟨i.1, by omega⟩) <
         wordsNum (List.ofFn fun i : Fin k => y ⟨i.1, by omega⟩)
      then 1#64 else 0#64 by
    have h8 := h 8 le_rfl
    change Fin.foldl 8
        (fun st i =>
          if x ⟨i.1, i.2⟩ < y ⟨i.1, i.2⟩ then Function.update st 0 1#64
          else if y ⟨i.1, i.2⟩ < x ⟨i.1, i.2⟩ then Function.update st 0 0#64 else st)
        (Function.update lt 0 0#64) 0 =
      if wordsNum (List.ofFn fun i : Fin 8 => x ⟨i.1, i.2⟩) <
         wordsNum (List.ofFn fun i : Fin 8 => y ⟨i.1, i.2⟩)
      then 1#64 else 0#64
    exact h8
  intro k
  induction k with
  | zero =>
    intro _; simp [wordsNum]
  | succ k ih =>
    intro hk
    rw [Fin.foldl_succ_last]
    have hsplit : ∀ (z : Fin 8 → Crypto.Word),
        wordsNum (List.ofFn fun i : Fin (k + 1) => z ⟨i.1, by omega⟩) =
          wordsNum (List.ofFn fun i : Fin k => z ⟨i.1, by omega⟩) +
            2 ^ (64 * k) * (z ⟨k, by omega⟩).toNat := by
      intro z
      have hlist : (List.ofFn fun i : Fin (k + 1) => z ⟨i.1, by omega⟩) =
          (List.ofFn fun i : Fin k => z ⟨i.1, by omega⟩) ++ [z ⟨k, by omega⟩] := by
        apply List.ext_getElem (by simp)
        intro j h1 h2
        simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
        by_cases hj : j < k
        · simp [hj]
        · have hjk : j = k := by simp at h1; omega
          subst hjk; simp
      rw [hlist, wordsNum_append_single, List.length_ofFn]
    rw [hsplit x, hsplit y]
    set sx := wordsNum (List.ofFn fun i : Fin k => x ⟨i.1, by omega⟩)
    set sy := wordsNum (List.ofFn fun i : Fin k => y ⟨i.1, by omega⟩)
    have hsx : sx < 2 ^ (64 * k) := by
      simpa [sx, List.length_ofFn] using wordsNum_lt (List.ofFn fun i : Fin k => x ⟨i.1, by omega⟩)
    have hsy : sy < 2 ^ (64 * k) := by
      simpa [sy, List.length_ofFn] using wordsNum_lt (List.ofFn fun i : Fin k => y ⟨i.1, by omega⟩)
    set B := 2 ^ (64 * k)
    have hB : 0 < B := by positivity
    dsimp only [Fin.val_castSucc, Fin.val_last]
    by_cases h1 : x ⟨k, by omega⟩ < y ⟨k, by omega⟩
    · rw [if_pos h1, Function.update_self]
      have hlt : (x ⟨k, by omega⟩).toNat < (y ⟨k, by omega⟩).toNat := BitVec.lt_def.1 h1
      have hsum_lt : sx + B * (x ⟨k, by omega⟩).toNat < sy + B * (y ⟨k, by omega⟩).toNat := by
        have hstep : B * ((x ⟨k, by omega⟩).toNat + 1) ≤ B * (y ⟨k, by omega⟩).toNat :=
          Nat.mul_le_mul_left B hlt
        nlinarith
      rw [if_pos hsum_lt]
    · rw [if_neg h1]
      by_cases h2 : y ⟨k, by omega⟩ < x ⟨k, by omega⟩
      · rw [if_pos h2, Function.update_self]
        have hgt : (y ⟨k, by omega⟩).toNat < (x ⟨k, by omega⟩).toNat := BitVec.lt_def.1 h2
        have hsum_ge : ¬(sx + B * (x ⟨k, by omega⟩).toNat < sy + B * (y ⟨k, by omega⟩).toNat) := by
          have hstep : B * ((y ⟨k, by omega⟩).toNat + 1) ≤ B * (x ⟨k, by omega⟩).toNat :=
            Nat.mul_le_mul_left B hgt
          nlinarith
        rw [if_neg hsum_ge]
      · rw [if_neg h2]
        have heq : (x ⟨k, by omega⟩).toNat = (y ⟨k, by omega⟩).toNat := by
          have h1' : ¬((x ⟨k, by omega⟩).toNat < (y ⟨k, by omega⟩).toNat) := by
            rwa [← BitVec.lt_def]
          have h2' : ¬((y ⟨k, by omega⟩).toNat < (x ⟨k, by omega⟩).toNat) := by
            rwa [← BitVec.lt_def]
          omega
        rw [heq]
        have hiff : (sx + B * (y ⟨k, by omega⟩).toNat < sy + B * (y ⟨k, by omega⟩).toNat) ↔ sx < sy :=
          Nat.add_lt_add_iff_right
        rw [if_congr hiff rfl rfl]
        exact ih (by omega)

/-! ### Part 4: Coin-Sampling Procedure (`drawCoinsProc`) & Exact `Comp.val` = `avgFin` -/

/-- Sample `m` independent uniform 64-bit words from `Adjoin.coin` into `coins : vec m`. -/
@[expose] proc drawCoinsProc (m : ℕ)
    (var coins : vec m)
    using Arity.empty.withCoin.qsig :=
  for c in coins do
    var buf : vec 0 × vec 1
    ask (Adjoin.coin : Adjoin Empty) buf
    c := buf.2[0]

/-- Exact `EpisodicTrace 0` for `drawCoinsProc m` (purely classical coin calls, zero quantum ops). -/
theorem episodic_drawCoinsProc (m : ℕ) (r : Unit) (coins : Fin m → Crypto.Word) :
    (⟦drawCoinsProc m⟧ r (coins, ())).All fun es _ => EpisodicTrace 0 es :=
  episodic_of_stmt_classical (drawCoinsProc m) 0 r (coins, ())

/-- Helper: simulating a single `ask Adjoin.coin` averages uniformly over `Crypto.Word = BitVec 64`. -/
private lemma val_simulate_coin {α : Type} (k : Crypto.Word → Comp Arity.empty.withCoin.qsig α) (f : α → ℝ) :
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      (ITree.ask (S := Arity.empty.withCoin.qsig.effects) (Crypto.Eff.call Adjoin.coin) (BitVec.ofNat 0 0) k) []).map
      fun res => f res.1) (Ket.zero 0) =
    avgFin (fun w : Crypto.Word =>
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (k w) []).map fun res => f res.1) (Ket.zero 0)) := by
  simp only [Comp.simulate, Oracle.withCoin, Comp.place, Comp.rename_map, Comp.rename_sample,
    ITree.bind_map, ITree.map_bind, Comp.val_sample, Ex_uniform]
  rfl

/-- Exact `Comp.val` of `drawCoinsProc m`: averages `f` uniformly over all `w : Fin m → Crypto.Word`! -/
theorem val_drawCoinsProc (m : ℕ) (coins0 : Fin m → Crypto.Word) (f : (Fin m → Crypto.Word) → ℝ) :
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      (⟦drawCoinsProc m⟧ () (coins0, ())) []).map fun res => f res.1.1) (Ket.zero 0) =
    avgFin f := by
  have hden : ⟦drawCoinsProc m⟧ () (coins0, ()) =
      (forM (fun (i : Fin m) (x : Fin m → Crypto.Word) =>
        ITree.ask (S := Arity.empty.withCoin.qsig.effects) (Crypto.Eff.call Adjoin.coin) (BitVec.ofNat 0 0) fun w =>
          .done (Function.update x i w)) coins0).map (·, ()) := by
    run_proc [drawCoinsProc]
    rw [← forM_map (fun x => (x, ()))]
    intro i x
    simp only [ITree.map, wordsOfBits, Crypto.wordBits]
    congr 1; funext w; congr 1; congr 1
    funext j; by_cases hj : j = i <;> simp [hj]
  rw [hden, Comp.simulate_map, ITree.map_map]
  suffices h : ∀ (k : ℕ) (hk : k ≤ m) (x : Fin m → Crypto.Word),
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (forM (fun (i : Fin k) (cur : Fin m → Crypto.Word) =>
          ITree.ask (S := Arity.empty.withCoin.qsig.effects) (Crypto.Eff.call Adjoin.coin) (BitVec.ofNat 0 0) fun w =>
            .done (Function.update cur ⟨m - k + i.1, by omega⟩ w)) x) []).map
        fun res => f res.1) (Ket.zero 0) =
      avgFin (fun v : Fin k → Crypto.Word =>
        f (fun j : Fin m => if hlt : m - k ≤ j.1 then v ⟨j.1 - (m - k), by omega⟩ else x j)) by
    have hm := h m le_rfl coins0
    have hfor_eq : (forM (fun (i : Fin m) (cur : Fin m → Crypto.Word) =>
        ITree.ask (S := Arity.empty.withCoin.qsig.effects) (Crypto.Eff.call Adjoin.coin) (BitVec.ofNat 0 0) fun w =>
          .done (Function.update cur ⟨m - m + i.1, by omega⟩ w)) coins0) =
        forM (fun (i : Fin m) (cur : Fin m → Crypto.Word) =>
          ITree.ask (S := Arity.empty.withCoin.qsig.effects) (Crypto.Eff.call Adjoin.coin) (BitVec.ofNat 0 0) fun w =>
            .done (Function.update cur i w)) coins0 := by
      congr 1; funext i cur; congr 1; funext w; congr 1; congr 1; exact Fin.ext (by simp)
    rw [hfor_eq] at hm
    refine hm.trans ?_
    congr 1; funext v; congr 1; funext j
    simp only [Nat.sub_self, Nat.zero_le, ↓reduceDIte, Nat.sub_zero, Fin.eta]
  intro k
  induction k with
  | zero =>
    intro hk x
    have hnsq : nsq (Ket.zero 0) = 1 := by
      unfold nsq Ket.zero
      rw [Fintype.sum_eq_single (0#0 : BitVec 0) (fun x hx => by simp [hx])]
      simp
    simp only [forM_zero, Comp.simulate, ITree.map, Comp.val, hnsq, mul_one]
    have heq : (fun v : Fin 0 → Crypto.Word =>
        f (fun j : Fin m => if hlt : m - 0 ≤ j.1 then v ⟨j.1 - (m - 0), by omega⟩ else x j)) =
        fun _ => f x := by
      funext v; congr 1; funext j; rw [dite_eq_right (by omega)]
    rw [heq, avgFin_const]
  | succ k ih =>
    intro hk x
    rw [forM_succ]
    simp only [Fin.val_zero]
    have hbind : (ITree.ask (S := Arity.empty.withCoin.qsig.effects) (Crypto.Eff.call Adjoin.coin) (BitVec.ofNat 0 0) fun w =>
        ITree.done (Function.update x ⟨m - (k + 1) + 0, by omega⟩ w)).bind
        (forM fun (i : Fin k) (cur : Fin m → Crypto.Word) =>
          ITree.ask (S := Arity.empty.withCoin.qsig.effects) (Crypto.Eff.call Adjoin.coin) (BitVec.ofNat 0 0) fun w =>
            .done (Function.update cur ⟨m - (k + 1) + i.succ.1, by omega⟩ w)) =
      ITree.ask (S := Arity.empty.withCoin.qsig.effects) (Crypto.Eff.call Adjoin.coin) (BitVec.ofNat 0 0) fun w =>
        forM (fun (i : Fin k) (cur : Fin m → Crypto.Word) =>
          ITree.ask (S := Arity.empty.withCoin.qsig.effects) (Crypto.Eff.call Adjoin.coin) (BitVec.ofNat 0 0) fun w' =>
            .done (Function.update cur ⟨m - k + i.1, by omega⟩ w'))
          (Function.update x ⟨m - (k + 1), by omega⟩ w) := by
      simp only [ITree.bind]
      congr 1; funext w
      rw [show (⟨m - (k + 1) + 0, _⟩ : Fin m) = ⟨m - (k + 1), by omega⟩ from Fin.ext (by simp)]
      congr 1; funext i cur; congr 1; funext w'; congr 1; congr 1; exact Fin.ext (by simp; omega)
    rw [hbind, val_simulate_coin]
    simp_rw [ih (by omega)]
    let eqv : Crypto.Word × (Fin k → Crypto.Word) ≃ (Fin (k + 1) → Crypto.Word) :=
      ⟨fun p => Fin.cons p.1 p.2, fun v => (v 0, fun i => v i.succ),
       fun ⟨w, v⟩ => Prod.ext (by simp) (funext fun i => by simp),
       fun v => funext fun i => by refine Fin.cases ?_ ?_ i <;> simp⟩
    have hprod : avgFin (fun w : Crypto.Word => avgFin (fun v : Fin k → Crypto.Word =>
        f (fun j : Fin m => if hlt : m - k ≤ j.1 then v ⟨j.1 - (m - k), by omega⟩ else
          Function.update x ⟨m - (k + 1), by omega⟩ w j))) =
      avgFin (fun p : Crypto.Word × (Fin k → Crypto.Word) =>
        f (fun j : Fin m => if hlt : m - k ≤ j.1 then p.2 ⟨j.1 - (m - k), by omega⟩ else
          Function.update x ⟨m - (k + 1), by omega⟩ p.1 j)) := by
      unfold avgFin
      rw [Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div, Fintype.sum_prod_type, mul_comm]
    rw [hprod, ← avgFin_equiv eqv]
    congr 1; funext ⟨w, v⟩; congr 1; funext j
    simp only [eqv, Equiv.coe_fn_mk]
    by_cases hge : m - (k + 1) ≤ j.1
    · simp only [hge, ↓reduceDIte]
      by_cases heq : j.1 = m - (k + 1)
      · have hnot : ¬ (m - k ≤ j.1) := by omega
        simp only [hnot, ↓reduceDIte]
        have hj : j = ⟨m - (k + 1), by omega⟩ := Fin.ext heq
        have hupd : Function.update x ⟨m - (k + 1), by omega⟩ w j = w := by
          rw [Function.update_apply, if_pos hj]
        have h0 : (⟨j.1 - (m - (k + 1)), by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by dsimp; omega)
        rw [hupd, h0, Fin.cons_zero]
      · have hge' : m - k ≤ j.1 := by omega
        simp only [hge', ↓reduceDIte]
        have hs : (⟨j.1 - (m - (k + 1)), by omega⟩ : Fin (k + 1)) =
            Fin.succ ⟨j.1 - (m - k), by omega⟩ := Fin.ext (by simp; omega)
        rw [hs, Fin.cons_succ]
    · have hnot : ¬ (m - k ≤ j.1) := by omega
      simp only [hge, hnot, ↓reduceDIte]
      rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]

end QL.MLKEMn256.QuantumBacktrack

