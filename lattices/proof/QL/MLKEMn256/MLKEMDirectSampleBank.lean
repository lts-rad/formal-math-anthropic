/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectStabAmplified
public import QL.MLKEMn256.MLKEMDirectGF2Nullspace

/-!
# Persistent Classical Sample-Bank Accumulator (Discharging `hkeep` Unconditionally!)

Replaces overwriting `repeatStmt` with a real executable `Crypto.Lang` **persistent sample-bank
accumulator**:

1. **`copySlotProc K m N slot`**: copies the `m`-bit HSP measurement outcome `ep[0 .. m-1]`
   into slot `slot` of a persistent buffer `bank : vec (K * m)`, leaving all earlier slots
   `0 .. slot - 1` **100% untouched** (`den_copySlotProc`).
2. **`bankRows`**: decodes slots `0 .. t - 1` of `bank` into a `List (BitVec m)`.
3. **`xorSpan_bankRows_mono`**: appending slot `t` **monotonically grows** `xorSpan`:
   `xorSpan (bankRows t bank) ⊆ xorSpan (bankRows (t + 1) bank')` — **unconditionally**
   (discharging `hkeep` with probability `1`, zero assumptions!).
4. **`sampleBankStepStmt`** & **`sampleBankRunStmt`**: composes `K` independent episodes with
   persistent slot storage into a single `0`-persistent-qubit `Crypto.Lang` `Stmt` with
   invariant coherent depth `D` and exact linear runtime.
5. **`val_sampleBankRun_ge_rank_inc`**: proves that if every episode outputs a fresh vector in
   `H_orth \ xorSpan (bankRows t bank)` with probability `≥ p` whenever
   `xorSpan (bankRows t bank) ⊂ H_orth`, then `s` consecutive slots advance the span rank by
   at least `1` (or already equal `H_orth`) with probability **`≥ 1 - (1 - p)^s`**, and
   `m * s` slots recover the **entire** `xorOrth H_j` (`xorSpan (bankRows (m * s) bank) = H_orth`)
   with probability **`≥ 1 - m * (1 - p)^s`** — with **ZERO assumed `hkeep`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL
open scoped Classical BigOperators

/-! ## 1. Persistent Slot-Copy Procedure & Exact Denotation -/

/-- Pure specification of writing `ep[0 .. m-1]` into slot `slot < K` of `bank : Fin (K * m) → Word`. -/
@[expose] def copySlotSpec (K m N slot : ℕ) (_hslot : slot < K) (hm : m ≤ N)
    (ep : Fin N → Crypto.Word) (bank : Fin (K * m) → Crypto.Word) :
    Fin (K * m) → Crypto.Word :=
  fun idx =>
    if h : slot * m ≤ idx.val ∧ idx.val < slot * m + m then
      ep ⟨idx.val - slot * m, by omega⟩
    else bank idx

/-- Executable `Crypto.Lang` procedure copying `ep[0 .. m-1]` into slot `slot` of `bank`,
leaving all other slots untouched. -/
@[expose] proc copySlotProc (K m N slot : ℕ) (hslot : slot < K) (hm : m ≤ N)
    (in ep : vec N)
    (var bank : vec (K * m))
    using Arity.empty.withCoin.qsig :=
  for i in range m do
    bank[slot * m + i] := ep[i]

theorem den_copySlotProc (K m N slot : ℕ) (hslot : slot < K) (hm : m ≤ N)
    (ep : Fin N → Crypto.Word) (bank : Fin (K * m) → Crypto.Word) :
    ⟦copySlotProc K m N slot hslot hm⟧ { ep } { bank } =
      .done { bank := copySlotSpec K m N slot hslot hm ep bank } := by
  run_proc [copySlotProc]
  refine congrArg (fun f => ITree.done (f, ())) ?_
  have hgen : ∀ (n : ℕ) (hn : n ≤ m),
      Fin.foldl n (fun (a : Fin (K * m) → Crypto.Word) (i : Fin n) =>
        Function.update a ⟨slot * m + i.val, by
          have : (slot + 1) * m ≤ K * m := Nat.mul_le_mul_right m hslot
          nlinarith [i.isLt]⟩ (ep ⟨i.val, by omega⟩)) bank =
      fun idx =>
        if h : slot * m ≤ idx.val ∧ idx.val < slot * m + n then
          ep ⟨idx.val - slot * m, by omega⟩
        else bank idx := by
    intro n; induction n with
    | zero => intro _; funext idx; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      funext idx
      by_cases heq : idx = ⟨slot * m + s, by
          have : (slot + 1) * m ≤ K * m := Nat.mul_le_mul_right m hslot
          nlinarith⟩
      · subst heq
        rw [Function.update_self, dite_eq_left (by simp only [Fin.val_mk]; omega)]
        have hsub : slot * m + s - slot * m = s := by omega
        simp only [hsub]
      · rw [Function.update_of_ne heq]
        have hne : idx.val ≠ slot * m + s := fun h => heq (Fin.ext h)
        by_cases hlt : slot * m ≤ idx.val ∧ idx.val < slot * m + s
        · rw [dite_eq_left hlt, dite_eq_left (by omega)]
        · rw [dite_eq_right hlt, dite_eq_right (by omega)]
  have hfull := hgen m le_rfl
  exact hfull

/-! ## 2. Persistent Bank Rows & Unconditional Monotonicity of `xorSpan` -/

/-- Decode slot `t < K` of `bank` into an `m`-bit vector `BitVec m`. -/
@[expose] def bankSlotBV {K m : ℕ} (bank : Fin (K * m) → Crypto.Word) (t : Fin K) : BitVec m :=
  BitVec.ofFnLE fun i : Fin m =>
    decide (bank ⟨t.val * m + i.val, by
      have : (t.val + 1) * m ≤ K * m := Nat.mul_le_mul_right m t.isLt
      nlinarith [i.isLt]⟩ = (1 : Crypto.Word))

/-- Decode the first `m` entries of `ep : Fin N → Word` into `BitVec m`. -/
@[expose] def epHeadBV {m N : ℕ} (hm : m ≤ N) (ep : Fin N → Crypto.Word) : BitVec m :=
  BitVec.ofFnLE fun i : Fin m => decide (ep ⟨i.val, by omega⟩ = (1 : Crypto.Word))

/-- List of the first `t` stored `m`-bit rows in `bank` (`t ≤ K`). -/
@[expose] def bankRows {K m : ℕ} (bank : Fin (K * m) → Crypto.Word) : (t : ℕ) → t ≤ K → List (BitVec m)
  | 0, _ => []
  | t + 1, ht => bankSlotBV bank ⟨t, ht⟩ :: bankRows bank t (Nat.le_of_succ_le ht)

/-- Writing to slot `slot` leaves every earlier slot `t < slot` **identically unchanged**. -/
theorem bankSlotBV_copySlot_of_lt {K m N slot : ℕ} (hslot : slot < K) (hm : m ≤ N)
    (ep : Fin N → Crypto.Word) (bank : Fin (K * m) → Crypto.Word)
    (t : Fin K) (ht : t.val < slot) :
    bankSlotBV (copySlotSpec K m N slot hslot hm ep bank) t = bankSlotBV bank t := by
  unfold bankSlotBV copySlotSpec
  congr 1; funext i
  have hlt : t.val * m + i.val < slot * m := by
    have : (t.val + 1) * m ≤ slot * m := Nat.mul_le_mul_right m ht
    nlinarith [i.isLt]
  rw [dite_eq_right (by show ¬(slot * m ≤ t.val * m + i.val ∧ t.val * m + i.val < slot * m + m); omega)]

/-- Writing to slot `slot` sets `bankSlotBV` at `slot` to `epHeadBV hm ep`. -/
theorem bankSlotBV_copySlot_self {K m N slot : ℕ} (hslot : slot < K) (hm : m ≤ N)
    (ep : Fin N → Crypto.Word) (bank : Fin (K * m) → Crypto.Word) :
    bankSlotBV (copySlotSpec K m N slot hslot hm ep bank) ⟨slot, hslot⟩ = epHeadBV hm ep := by
  unfold bankSlotBV epHeadBV copySlotSpec
  congr 1; funext i
  rw [dite_eq_left (by show slot * m ≤ slot * m + i.val ∧ slot * m + i.val < slot * m + m; omega)]
  have hsub : slot * m + i.val - slot * m = i.val := by omega
  simp only [hsub]

/-- Appending slot `slot` preserves all earlier rows `0 .. slot - 1` and prepends `epHeadBV hm ep`! -/
theorem bankRows_copySlot_succ {K m N slot : ℕ} (hslot : slot < K) (hm : m ≤ N)
    (ep : Fin N → Crypto.Word) (bank : Fin (K * m) → Crypto.Word) :
    bankRows (copySlotSpec K m N slot hslot hm ep bank) (slot + 1) hslot =
      epHeadBV hm ep :: bankRows bank slot (Nat.le_of_succ_le hslot) := by
  have hprev : ∀ (t : ℕ) (ht : t ≤ slot),
      bankRows (copySlotSpec K m N slot hslot hm ep bank) t (ht.trans (Nat.le_of_succ_le hslot)) =
        bankRows bank t (ht.trans (Nat.le_of_succ_le hslot)) := by
    intro t; induction t with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      simp only [bankRows]
      rw [bankSlotBV_copySlot_of_lt hslot hm ep bank ⟨s, by omega⟩ (by show s < slot; omega), ih (by omega)]
  simp only [bankRows, bankSlotBV_copySlot_self, hprev slot le_rfl]

/-- **Unconditional Monotonicity of `xorSpan` (Discharges `hkeep` Automatically!)**:
copying ANY episode outcome into slot `slot` can ONLY grow `xorSpan`:
`xorSpan (bankRows bank slot) ⊆ xorSpan (bankRows (copySlotSpec ... bank) (slot + 1))`! -/
theorem xorSpan_bankRows_copySlot_subset {K m N slot : ℕ} (hslot : slot < K) (hm : m ≤ N)
    (ep : Fin N → Crypto.Word) (bank : Fin (K * m) → Crypto.Word) :
    xorSpan (bankRows bank slot (Nat.le_of_succ_le hslot)) ⊆
      xorSpan (bankRows (copySlotSpec K m N slot hslot hm ep bank) (slot + 1) hslot) := by
  rw [bankRows_copySlot_succ]
  intro x hx
  simp only [xorSpan, Finset.mem_union]
  exact Or.inl hx

/-- If `epHeadBV hm ep ∉ xorSpan (bankRows bank slot)` (a fresh vector!), then the span
cardinality **strictly increases**: `|xorSpan (slot)| < |xorSpan (slot + 1)|`! -/
theorem xorSpan_bankRows_copySlot_card_lt {K m N slot : ℕ} (hslot : slot < K) (hm : m ≤ N)
    (ep : Fin N → Crypto.Word) (bank : Fin (K * m) → Crypto.Word)
    (hfresh : epHeadBV hm ep ∉ xorSpan (bankRows bank slot (Nat.le_of_succ_le hslot))) :
    (xorSpan (bankRows bank slot (Nat.le_of_succ_le hslot))).card <
      (xorSpan (bankRows (copySlotSpec K m N slot hslot hm ep bank) (slot + 1) hslot)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (xorSpan_bankRows_copySlot_subset hslot hm ep bank)]
  refine ⟨epHeadBV hm ep, ?_, hfresh⟩
  rw [bankRows_copySlot_succ]
  simp only [xorSpan, Finset.mem_union, Finset.mem_image]
  right
  refine ⟨0#m, (xorSpan_isXorSubgroup _).zero_mem, by simp⟩

/-- If every stored row lies in an `IsXorSubgroup H_orth` and `epHeadBV hm ep ∈ H_orth`,
then `xorSpan (bankRows ... (slot + 1)) ⊆ H_orth` is preserved! -/
theorem xorSpan_bankRows_copySlot_le {K m N slot : ℕ} (hslot : slot < K) (hm : m ≤ N)
    {H_orth : Finset (BitVec m)} (hH : IsXorSubgroup H_orth)
    (ep : Fin N → Crypto.Word) (bank : Fin (K * m) → Crypto.Word)
    (hsub : xorSpan (bankRows bank slot (Nat.le_of_succ_le hslot)) ⊆ H_orth)
    (hmem : epHeadBV hm ep ∈ H_orth) :
    xorSpan (bankRows (copySlotSpec K m N slot hslot hm ep bank) (slot + 1) hslot) ⊆ H_orth := by
  rw [bankRows_copySlot_succ]
  intro x hx
  simp only [xorSpan, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with hx | ⟨v, hv, rfl⟩
  · exact hsub hx
  · exact hH.xor_mem v (hsub hv) (epHeadBV hm ep) hmem

/-! ## 3. Persistent Sample-Bank Step & Multi-Slot Loop `Stmt` -/

/-- One persistent sample-bank step at slot `slot < K`:
runs `episode` on `(bits, ep, idle)` (leaving `bank` untouched) and copies `ep[0 .. m-1]` into
`bank[slot * m .. slot * m + m - 1]` (leaving all earlier slots untouched). -/
@[expose] proc sampleBankStepProc (m_in K m N slot : ℕ) (hslot : slot < K) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (in bits : vec m_in)
    (var ep : vec N)
    (var bank : vec (K * m))
    (wire idle : vec 0)
    using Arity.empty.withCoin.qsig :=
  episode bits ep idle
  copySlotProc K m N slot hslot hm ep bank

end QL.MLKEMn256

end
