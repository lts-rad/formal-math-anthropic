/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectFullSolverMain
import QL.Tactic.Kernel.Le

/-!
# Concrete Classical Stage-2 Measurement Unpacker (`extract` `Stmt`) & Verified Cost Bounds

Implements the classical post-measurement extraction procedure `mlkemDirectExtractProc`
matching the exact `extract` interface of `mlkemDirectFullSolverMain` and
`mlkem{512,768,1024}_directFullSolver_of_placed_approx`:

1. **`packWords64Spec`**: pure 64-bit word-packing specification assembling `len` 64-bit
   `Crypto.Word`s from `64 * len` measured 1-bit words starting at offset `off` in `meas : vec q`.
2. **`mlkemUnpackWords64Proc`** & **`den_mlkemUnpackWords64Proc`**: executable `Crypto.Lang`
   procedure and exact denotational semantics proof.
3. **`mlkemDirectExtractProc`** & **`den_mlkemDirectExtractProc`**: unpacks the 6-tuple
   `(gf2_in, Q, P, B0, target, vecs)` from `(pk, meas)` with exact denotational semantics.
4. **`mlkemDirectExtract_cost_bounds`**: `kernel_le`-verified concrete `Crypto.Lang`
   `overhead + cost` bounds across ML-KEM-512 / 768 / 1024.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang

/-! ## 1. Pure 64-Bit Word-Packing Specification -/

/-- Pack `len` 64-bit `Crypto.Word`s from `meas[off .. off + len * 64)`. -/
@[expose] def packWords64Spec (off len q : ℕ) (hoff : off + len * 64 ≤ q)
    (meas : Fin q → Crypto.Word) : Fin len → Crypto.Word :=
  fun i =>
    Fin.foldl 64 (fun acc (b : Fin 64) =>
      acc + ((meas ⟨off + i.val * 64 + b.val, by
        have hm : (i.val + 1) * 64 ≤ len * 64 := Nat.mul_le_mul_right 64 i.isLt
        omega⟩ &&& 1) <<< b.val)) (0 : Crypto.Word)

/-- Bit-count required in `meas` to store all 6 Stage 3/4 output arrays (64 bits per word). -/
@[expose] def mlkemExtractNeedBits (d g K R_gf2 W_gf2 : ℕ) : ℕ :=
  (R_gf2 * W_gf2 + (d * 256) * (d * 256) + (d * 256) * (d * 256) +
    g * (d * 256) + d * 256 + K * (d * 256)) * 64

/-- Pure 6-tuple extraction specification matching `mlkemDirectFullSolverMain`. -/
@[expose] def mlkemDirectExtractFn (d g K R_gf2 W_gf2 q : ℕ)
    (hq : mlkemExtractNeedBits d g K R_gf2 W_gf2 ≤ q)
    (_pk : Fin (mlkemFullPubKeyWords d) → Crypto.Word)
    (meas : Fin q → Crypto.Word) :
    (Fin (R_gf2 * W_gf2) → Crypto.Word) ×
    (Fin ((d * 256) * (d * 256)) → Crypto.Word) ×
    (Fin ((d * 256) * (d * 256)) → Crypto.Word) ×
    (Fin (g * (d * 256)) → Crypto.Word) ×
    (Fin (d * 256) → Crypto.Word) ×
    (Fin (K * (d * 256)) → Crypto.Word) :=
  let o0 := 0
  let o1 := R_gf2 * W_gf2 * 64
  let o2 := o1 + (d * 256) * (d * 256) * 64
  let o3 := o2 + (d * 256) * (d * 256) * 64
  let o4 := o3 + g * (d * 256) * 64
  let o5 := o4 + d * 256 * 64
  (packWords64Spec o0 (R_gf2 * W_gf2) q (by unfold mlkemExtractNeedBits at hq; omega) meas,
   packWords64Spec o1 ((d * 256) * (d * 256)) q (by unfold mlkemExtractNeedBits at hq; omega) meas,
   packWords64Spec o2 ((d * 256) * (d * 256)) q (by unfold mlkemExtractNeedBits at hq; omega) meas,
   packWords64Spec o3 (g * (d * 256)) q (by unfold mlkemExtractNeedBits at hq; omega) meas,
   packWords64Spec o4 (d * 256) q (by unfold mlkemExtractNeedBits at hq; omega) meas,
   packWords64Spec o5 (K * (d * 256)) q (by unfold mlkemExtractNeedBits at hq; omega) meas)

/-! ## 2. Executable `Crypto.Lang` Procedures -/

/-- Executable `Crypto.Lang` procedure packing `len` 64-bit words from `meas[off .. off + len * 64)`. -/
@[expose] proc mlkemUnpackWords64Proc (off len q : ℕ)
    (hoff : off + len * 64 ≤ q)
    (in meas : vec q)
    (var out : vec len)
    using Arity.empty.withCoin.qsig :=
  for i in range len do
    out[i] := 0
    for b in range 64 do
      out[i] := out[i] + ((meas[off + i * 64 + b] &&& 1) <<< b)

/-- Concrete classical `extract` `Stmt` unpacking `(gf2_in, Q, P, B0, target, vecs)` from `(pk, meas)`. -/
@[expose] proc mlkemDirectExtractProc (d g K R_gf2 W_gf2 q : ℕ)
    (hq : mlkemExtractNeedBits d g K R_gf2 W_gf2 ≤ q)
    (in pk : vec (mlkemFullPubKeyWords d))
    (in meas : vec q)
    (var gf2_in : vec (R_gf2 * W_gf2))
    (var Q : vec ((d * 256) * (d * 256)))
    (var P : vec ((d * 256) * (d * 256)))
    (var B0 : vec (g * (d * 256)))
    (var target : vec (d * 256))
    (var vecs : vec (K * (d * 256)))
    using Arity.empty.withCoin.qsig :=
  let o0 := 0
  let o1 := R_gf2 * W_gf2 * 64
  let o2 := o1 + (d * 256) * (d * 256) * 64
  let o3 := o2 + (d * 256) * (d * 256) * 64
  let o4 := o3 + g * (d * 256) * 64
  let o5 := o4 + d * 256 * 64
  mlkemUnpackWords64Proc o0 (R_gf2 * W_gf2) q (by unfold mlkemExtractNeedBits at hq; omega) meas gf2_in
  mlkemUnpackWords64Proc o1 ((d * 256) * (d * 256)) q (by unfold mlkemExtractNeedBits at hq; omega) meas Q
  mlkemUnpackWords64Proc o2 ((d * 256) * (d * 256)) q (by unfold mlkemExtractNeedBits at hq; omega) meas P
  mlkemUnpackWords64Proc o3 (g * (d * 256)) q (by unfold mlkemExtractNeedBits at hq; omega) meas B0
  mlkemUnpackWords64Proc o4 (d * 256) q (by unfold mlkemExtractNeedBits at hq; omega) meas target
  mlkemUnpackWords64Proc o5 (K * (d * 256)) q (by unfold mlkemExtractNeedBits at hq; omega) meas vecs

/-! ## 3. Exact Denotational Semantics -/

private lemma den_mlkemUnpackWords64Proc (off len q : ℕ) (hoff : off + len * 64 ≤ q)
    (meas : Fin q → Crypto.Word) (out : Fin len → Crypto.Word) :
    ⟦mlkemUnpackWords64Proc off len q hoff⟧ { meas } { out } =
      .done { out := packWords64Spec off len q hoff meas } := by
  run_proc [mlkemUnpackWords64Proc]
  have hinner : ∀ (i : Fin len) (st : Fin len → Crypto.Word) (n : ℕ) (hn : n ≤ 64),
      Fin.foldl n (fun acc (b : Fin n) =>
        Function.update acc i
          (acc i + ((meas ⟨off + i.val * 64 + b.val, by
            have hm : (i.val + 1) * 64 ≤ len * 64 := Nat.mul_le_mul_right 64 i.isLt
            omega⟩ &&& 1) <<< b.val))) st =
        Function.update st i
          (Fin.foldl n (fun acc (b : Fin n) =>
            acc + ((meas ⟨off + i.val * 64 + b.val, by
              have hm : (i.val + 1) * 64 ≤ len * 64 := Nat.mul_le_mul_right 64 i.isLt
              omega⟩ &&& 1) <<< b.val)) (st i)) := by
    intro i st n
    induction n with
    | zero => intro _; simp [Function.update_eq_self]
    | succ m ih =>
      intro hm
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      simp only [Function.update_idem, Function.update_self]
  have houter : ∀ (k : ℕ) (hk : k ≤ len),
      Fin.foldl k (fun acc (i : Fin k) =>
        Fin.foldl 64 (fun acc2 (b : Fin 64) =>
          Function.update acc2 ⟨i.val, by omega⟩
            (acc2 ⟨i.val, by omega⟩ +
              ((meas ⟨off + i.val * 64 + b.val, by
                have hm : (i.val + 1) * 64 ≤ len * 64 := Nat.mul_le_mul_right 64 (by omega)
                omega⟩ &&& 1) <<< b.val)))
          (Function.update acc ⟨i.val, by omega⟩ 0)) out =
      fun j : Fin len =>
        if j.val < k then packWords64Spec off len q hoff meas j else out j := by
    intro k
    induction k with
    | zero => intro _; funext j; simp
    | succ m ih =>
      intro hm
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hi := hinner ⟨m, hm⟩
        (Function.update (fun j : Fin len => if j.val < m then packWords64Spec off len q hoff meas j else out j)
          ⟨m, hm⟩ 0) 64 le_rfl
      rw [hi]
      funext j
      by_cases hj : j = ⟨m, hm⟩
      · subst hj
        simp only [Function.update_self, Nat.lt_succ_self, ↓reduceIte, packWords64Spec]
      · have hjne : j.val ≠ m := fun h => hj (Fin.ext h)
        rw [Function.update_of_ne hj, Function.update_of_ne hj]
        by_cases hlt : j.val < m
        · have hlt' : j.val < m + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬(j.val < m + 1) := by omega
          simp [hlt, hlt']
  have hfull : Fin.foldl len
      (fun acc (i : Fin len) =>
        Fin.foldl 64 (fun acc2 (b : Fin 64) =>
          Function.update acc2 ⟨i.val, i.isLt⟩
            (acc2 ⟨i.val, i.isLt⟩ +
              ((meas ⟨off + i.val * 64 + b.val, by
                have hm : (i.val + 1) * 64 ≤ len * 64 := Nat.mul_le_mul_right 64 i.isLt
                omega⟩ &&& 1) <<< b.val)))
          (Function.update acc ⟨i.val, i.isLt⟩ 0)) out =
      packWords64Spec off len q hoff meas :=
    (houter len le_rfl).trans (by funext j; simp [j.isLt])
  exact congrArg (fun f => ITree.done (f, ())) hfull

/-- Exact denotational semantics of `mlkemDirectExtractProc` matching
`mlkem{512,768,1024}_directFullSolver_of_placed_approx`. -/
theorem den_mlkemDirectExtractProc (d g K R_gf2 W_gf2 q : ℕ)
    (hq : mlkemExtractNeedBits d g K R_gf2 W_gf2 ≤ q)
    (pk : Fin (mlkemFullPubKeyWords d) → Crypto.Word)
    (meas : Fin q → Crypto.Word)
    (w0 : (Fin (R_gf2 * W_gf2) → Crypto.Word) ×
          (Fin ((d * 256) * (d * 256)) → Crypto.Word) ×
          (Fin ((d * 256) * (d * 256)) → Crypto.Word) ×
          (Fin (g * (d * 256)) → Crypto.Word) ×
          (Fin (d * 256) → Crypto.Word) ×
          (Fin (K * (d * 256)) → Crypto.Word) × Unit) :
    (mlkemDirectExtractProc d g K R_gf2 W_gf2 q hq).den (pk, meas, ()) w0 =
      .done (let res := mlkemDirectExtractFn d g K R_gf2 W_gf2 q hq pk meas
             (res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2, ())) := by
  rcases w0 with ⟨gf2_in, Q, P, B0, target, vecs, ⟨⟩⟩
  change ⟦mlkemDirectExtractProc d g K R_gf2 W_gf2 q hq⟧ { pk, meas }
      { gf2_in, Q, P, B0, target, vecs } = _
  run_proc [mlkemDirectExtractProc, den_mlkemUnpackWords64Proc]
  rfl

/-! ## 4. Verified Concrete `Crypto.Lang` Cost Bounds (`< 2^31 / 2^32 / 2^33`) -/

/-- Closed body wrapper for timing `mlkemDirectExtractProc` on concrete parameters. -/
@[expose] proc mlkemDirectExtractMainBody (d g K R_gf2 W_gf2 q : ℕ)
    (hq : mlkemExtractNeedBits d g K R_gf2 W_gf2 ≤ q)
    (in pk : vec (mlkemFullPubKeyWords d))
    (var target : vec (d * 256))
    using Arity.empty.withCoin.qsig :=
  var meas : vec q
  var gf2_in : vec (R_gf2 * W_gf2)
  var Q : vec ((d * 256) * (d * 256))
  var P : vec ((d * 256) * (d * 256))
  var B0 : vec (g * (d * 256))
  var vecs : vec (K * (d * 256))
  mlkemDirectExtractProc d g K R_gf2 W_gf2 q hq pk meas gf2_in Q P B0 target vecs

/-- Closed `Crypto.Lang.Main` wrapper for timing `mlkemDirectExtractProc` on concrete parameters. -/
@[expose] def mlkemDirectExtractMain (d g K R_gf2 W_gf2 q : ℕ)
    (hq : mlkemExtractNeedBits d g K R_gf2 W_gf2 ≤ q) :
    Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [] (d * 256) where
  layout := layout%
  body := mlkemDirectExtractMainBody d g K R_gf2 W_gf2 q hq
  result := place% (var target) => target

/-- Concrete `kernel_le`-verified `Crypto.Lang` `overhead + cost` bounds for `mlkemDirectExtractMain`
across all three FIPS 203 ML-KEM parameter sets (with `g = d * 256`, `K = 5 / 5 / 11`,
`R_gf2 = d * 256`, `W_gf2 = d * 4`):
- `ML-KEM-512`: **`≤ 2^31`**
- `ML-KEM-768`: **`≤ 2^32`**
- `ML-KEM-1024`: **`≤ 2^33`** -/
theorem mlkemDirectExtract_cost_bounds :
    ((mlkemDirectExtractMain 2 512 5 512 8 (mlkemExtractNeedBits 2 512 5 512 8) le_rfl).code.overhead +
      (mlkemDirectExtractMain 2 512 5 512 8 (mlkemExtractNeedBits 2 512 5 512 8) le_rfl).cost
        Arity.empty.withCoin.prices ≤ 2 ^ 31) ∧
    ((mlkemDirectExtractMain 3 768 5 768 12 (mlkemExtractNeedBits 3 768 5 768 12) le_rfl).code.overhead +
      (mlkemDirectExtractMain 3 768 5 768 12 (mlkemExtractNeedBits 3 768 5 768 12) le_rfl).cost
        Arity.empty.withCoin.prices ≤ 2 ^ 32) ∧
    ((mlkemDirectExtractMain 4 1024 11 1024 16 (mlkemExtractNeedBits 4 1024 11 1024 16) le_rfl).code.overhead +
      (mlkemDirectExtractMain 4 1024 11 1024 16 (mlkemExtractNeedBits 4 1024 11 1024 16) le_rfl).cost
        Arity.empty.withCoin.prices ≤ 2 ^ 33) := by
  refine ⟨?_, ?_, ?_⟩ <;> kernel_le

end QL.MLKEMn256

end
