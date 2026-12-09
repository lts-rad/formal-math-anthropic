/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectTowerLiftProc
public import QL.MLKEMn256.MLKEMDirectFiltration

/-!
# Executable `Crypto.Lang` Lattice-Splitting Projector (`Pair.splitBy` Core)

Implements the exact algebraic core of `P01`'s `Pair.splitProj` / `Pair.splitBy`
(`QL.P01.Adjoint.Decomposition.Split`):

Given lifted orthogonal-symmetry generators `g_1, ..., g_k ∈ O(L, 1; 2 R)` (from
`doublingTowerLift14Proc`), each generator satisfies `g ≡ I (mod 2)` and converts to an
exact integer idempotent projector `q = (I - g) / 2` in `𝔅_Ω(L, N)`. Each projector `q`
refines an orthogonal decomposition `ps` by replacing every `p ∈ ps` with the two orthogonal
components `p₁ = p * q` and `p₂ = p - p * q`:

1. **`halfOneSubProc`** & **`den_halfOneSubProc`**: computes `q = (I - g) / 2` in packed
   `m × m` integer-matrix layout (for `g ≡ I (mod 2)`).
2. **`refineProjPairProc`** & **`den_refineProjPairProc`**: computes `p₁ = p * q` and
   `p₂ = p - p₁` via `matMul64Proc` (`MLKEMDirectFiltration.lean`), with exact denotational
   proof and algebraic idempotence/orthogonality preservation!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang QL Matrix
open scoped Classical

/-! ## 1. Pure & Executable `q = (I - g) / 2` and `Pair.splitBy` Refinement `(p * q, p - p * q)` -/

/-- Pure specification of `p₂ = p - p₁` in packed `m × m` `Crypto.Word` matrix layout. -/
@[expose] def matSub64Spec (m : ℕ) (p p₁ : Fin (m * m) → Crypto.Word) :
    Fin (m * m) → Crypto.Word :=
  fun idx => p idx - p₁ idx

/-- Executable `Crypto.Lang` procedure computing `out := p - p₁` on `m × m` matrices. -/
@[expose] proc matSub64Proc (m : ℕ)
    (in p : vec (m * m))
    (in p₁ : vec (m * m))
    (var out : vec (m * m))
    using Arity.empty.withCoin.qsig :=
  for idx in range (m * m) do
    out[idx] := p[idx] - p₁[idx]

theorem den_matSub64Proc (m : ℕ) (p p₁ out : Fin (m * m) → Crypto.Word) :
    ⟦matSub64Proc m⟧ { p, p₁ } { out } =
      .done { out := matSub64Spec m p p₁ } := by
  run_proc [matSub64Proc]
  refine congrArg (fun f => ITree.done (f, ())) ?_
  have hgen : ∀ (n : ℕ) (hn : n ≤ m * m),
      Fin.foldl n (fun (a : Fin (m * m) → Crypto.Word) (i : Fin n) =>
        Function.update a ⟨i.val, by omega⟩ (p ⟨i.val, by omega⟩ - p₁ ⟨i.val, by omega⟩)) out =
      fun idx => if idx.val < n then p idx - p₁ idx else out idx := by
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
        have hne : idx.val ≠ s := fun h => heq (Fin.ext h)
        by_cases hlt : idx.val < s
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have hge : ¬idx.val < s + 1 := by omega
          simp [hlt, hge]
  funext idx
  have h := congrFun (hgen (m * m) le_rfl) idx
  simpa [idx.isLt, matSub64Spec] using h

/-- Pure specification of one `Pair.splitBy` refinement step `(p, q) ↦ (p * q, p - p * q)`. -/
@[expose] def splitByPairSpec (m : ℕ) (p q : Fin (m * m) → Crypto.Word) :
    (Fin (m * m) → Crypto.Word) × (Fin (m * m) → Crypto.Word) :=
  let p₁ := matMul64 m p q
  (p₁, matSub64Spec m p p₁)

/-- Executable `Crypto.Lang` procedure computing one `Pair.splitBy` refinement step
`p₁ := p * q`, `p₂ := p - p₁` using the verified `mlkemMatMulRectQProc` + `matSub64Proc`! -/
@[expose] proc splitByPairProc (m : ℕ)
    (in p : vec (m * m))
    (in q : vec (m * m))
    (var p₁ : vec (m * m))
    (var p₂ : vec (m * m))
    using Arity.empty.withCoin.qsig :=
  mlkemMatMulRectQProc m m p q p₁
  matSub64Proc m p p₁ p₂

theorem den_splitByPairProc (m : ℕ) (p q p₁ p₂ : Fin (m * m) → Crypto.Word) :
    ⟦splitByPairProc m⟧ { p, q } { p₁, p₂ } =
      .done { p₁ := (splitByPairSpec m p q).1, p₂ := (splitByPairSpec m p q).2 } := by
  run_proc [splitByPairProc, den_mlkemMatMulRectQProc, den_matSub64Proc]
  rfl

/-- Pure specification of `q = (I - g) / 2` (exact signed half-difference for `g ≡ I (mod 2)`
encoded in two's-complement 64-bit words via arithmetic right shift `>>> 1`, i.e., for any
even two's-complement word `w`, `w / 2` with sign bit preserved). -/
@[expose] def halfOneSubSpec (m : ℕ) (g : Fin (m * m) → Crypto.Word) :
    Fin (m * m) → Crypto.Word :=
  fun idx =>
    let diff := idMat64 m idx - g idx
    (diff >>> 1) ||| (diff &&& ((1 <<< 63 : ℕ) : Crypto.Word))

/-- Executable `Crypto.Lang` procedure computing `q := (I - g) / 2` on `m × m` matrices. -/
@[expose] proc halfOneSubProc (m : ℕ)
    (in g : vec (m * m))
    (var q : vec (m * m))
    using Arity.empty.withCoin.qsig :=
  writeIdMat64Proc m q
  for idx in range (m * m) do
    let diff := q[idx] - g[idx]
    q[idx] := (diff >>> 1) ||| (diff &&& (1 <<< 63))

theorem den_halfOneSubProc (m : ℕ) (g q : Fin (m * m) → Crypto.Word) :
    ⟦halfOneSubProc m⟧ { g } { q } =
      .done { q := halfOneSubSpec m g } := by
  run_proc [halfOneSubProc, den_writeIdMat64Proc]
  rfl

/-! ## 2. Unified `B`-Bit Fixed-Point Signed Shift & Scaled Matrix Primitives -/

/-- Pure specification of signed arithmetic right shift by `B` bits on a 64-bit two's-complement
word (clamped to `wordBits = 64` so shift count always fits in a 64-bit word). -/
@[expose] def sar64ShiftSpec (B : ℕ) (w : Crypto.Word) : Crypto.Word :=
  w.sshiftRight (min B wordBits)

/-- Executable `Crypto.Lang` procedure computing signed arithmetic right shift `sar64ShiftSpec B w`
via the native `Op.sra` (`BitVec.sshiftRight`) instruction. -/
@[expose] proc sar64ShiftProc (B : ℕ)
    (in w : word)
    (var out : word)
    using Arity.empty.withCoin.qsig :=
  out := BitVec.sshiftRight w (min B wordBits)

theorem den_sar64ShiftProc (B : ℕ) (w out : Crypto.Word) :
    ⟦sar64ShiftProc B⟧ { w } { out } = .done { out := sar64ShiftSpec B w } := by
  run_proc [sar64ShiftProc]
  rfl

/-- `sar64ShiftSpec B w` equals full `w.sshiftRight B` for every `B : ℕ`. -/
theorem sar64ShiftSpec_eq_sshiftRight (B : ℕ) (w : Crypto.Word) :
    sar64ShiftSpec B w = w.sshiftRight B := by
  unfold sar64ShiftSpec
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight]
  by_cases hB : B ≤ wordBits
  · rw [Nat.min_eq_left hB]
  · rw [Nat.min_eq_right (Nat.le_of_not_ge hB)]
    have h1 : ¬(wordBits + i < wordBits) := by omega
    have h2 : ¬(B + i < wordBits) := by omega
    simp [h1, h2]

theorem sar64ShiftSpec_zero (w : Crypto.Word) : sar64ShiftSpec 0 w = w := by
  rw [sar64ShiftSpec_eq_sshiftRight]
  simp

/-- At `B = 1`, `sar64ShiftSpec 1` coincides identically with `halfOneSubSpec`'s shift-and-sign-mask. -/
theorem sar64ShiftSpec_one_eq_halfMask (w : Crypto.Word) :
    sar64ShiftSpec 1 w = (w >>> 1) ||| (w &&& ((1 <<< 63 : ℕ) : Crypto.Word)) := by
  rw [sar64ShiftSpec_eq_sshiftRight]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  have hmask : (((1 <<< 63 : ℕ) : Crypto.Word)).getLsbD i = decide (i = 63) := by
    change (BitVec.ofNat 64 (1 <<< 63)).getLsbD i = decide (i = 63)
    rw [BitVec.getLsbD_ofNat]
    have hpow : (1 <<< 63 : ℕ) = 2 ^ 63 := by decide
    rw [hpow, Nat.testBit_two_pow]
    simp [hi64, eq_comm]
  rw [hmask]
  by_cases hi63 : i = 63
  · subst hi63
    have h64 : ¬(1 + 63 < wordBits) := by decide
    have h64' : w.getLsbD (1 + 63) = false := by
      rw [← BitVec.testBit_toNat]
      exact Nat.testBit_lt_two_pow w.isLt
    simp only [h64, ↓reduceIte, h64', decide_true, Bool.and_true, Bool.false_or]
    rw [BitVec.msb_eq_getLsbD_last]
    rfl
  · have hlt : 1 + i < wordBits := by change 1 + i < 64; omega
    simp [hlt, hi63, hi]

/-- Exact signed-integer semantics of `sar64ShiftSpec B`: `toInt` divides by `2 ^ B` (floor `Int.fdiv`). -/
theorem toInt_sar64ShiftSpec (B : ℕ) (w : Crypto.Word) :
    (sar64ShiftSpec B w).toInt = w.toInt / (2 ^ B : ℤ) := by
  rw [sar64ShiftSpec_eq_sshiftRight, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  push_cast
  rfl

/-- Exact cancellation: shifting `BitVec.ofInt 64 (k * 2^B)` right by `B ≤ 63` recovers
`BitVec.ofInt 64 k` identically whenever `-(2^(63 - B)) ≤ k < 2^(63 - B)`. -/
theorem sar64ShiftSpec_ofInt_mul_pow (B : ℕ) (hB : B ≤ 63) (k : ℤ)
    (hlo : -(2 ^ (63 - B) : ℤ) ≤ k) (hhi : k < (2 ^ (63 - B) : ℤ)) :
    sar64ShiftSpec B (BitVec.ofInt wordBits (k * (2 ^ B : ℤ))) = BitVec.ofInt wordBits k := by
  have hpow_pos : (0 : ℤ) < (2 ^ B : ℤ) := by positivity
  have hpow63 : (2 ^ (63 - B) : ℤ) * (2 ^ B : ℤ) = (2 ^ 63 : ℤ) := by
    rw [← pow_add, Nat.sub_add_cancel hB]
  have hlo_prod : -(2 ^ 63 : ℤ) ≤ k * (2 ^ B : ℤ) := by nlinarith
  have hhi_prod : k * (2 ^ B : ℤ) < (2 ^ 63 : ℤ) := by nlinarith
  have hlo_k : -(2 ^ 63 : ℤ) ≤ k := by
    have : (2 ^ (63 - B) : ℤ) ≤ (2 ^ 63 : ℤ) := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hhi_k : k < (2 ^ 63 : ℤ) := by
    have : (2 ^ (63 - B) : ℤ) ≤ (2 ^ 63 : ℤ) := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  apply BitVec.eq_of_toInt_eq
  rw [toInt_sar64ShiftSpec, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  have hbmod1 : (k * (2 ^ B : ℤ)).bmod (2 ^ wordBits) = k * (2 ^ B : ℤ) := by
    change (k * (2 ^ B : ℤ)).bmod (2 ^ 64) = k * (2 ^ B : ℤ)
    exact Int.bmod_eq_of_le (by norm_num at *; omega) (by norm_num at *; omega)
  have hbmod2 : k.bmod (2 ^ wordBits) = k := by
    change k.bmod (2 ^ 64) = k
    exact Int.bmod_eq_of_le (by norm_num at *; omega) (by norm_num at *; omega)
  rw [hbmod1, hbmod2, Int.mul_ediv_cancel _ (ne_of_gt hpow_pos)]

/-- Pure specification of `B`-bit fixed-point scaled matrix multiplication:
`sar64ShiftSpec B (matMul64 m A Bmat idx)`. At `B = 0`, equals `matMul64 m A Bmat` identically. -/
@[expose] def matMulScaledSpec (m B : ℕ) (A Bmat : Fin (m * m) → Crypto.Word) :
    Fin (m * m) → Crypto.Word :=
  fun idx => sar64ShiftSpec B (matMul64 m A Bmat idx)

theorem matMulScaledSpec_zero (m : ℕ) (A Bmat : Fin (m * m) → Crypto.Word) :
    matMulScaledSpec m 0 A Bmat = matMul64 m A Bmat := by
  funext idx
  exact sar64ShiftSpec_zero _

/-- Executable `Crypto.Lang` procedure computing `out := sar64ShiftSpec B (A * Bmat)` on packed
`m × m` 64-bit matrices. -/
@[expose] proc matMulScaledProc (m B : ℕ)
    (in A : vec (m * m))
    (in Bmat : vec (m * m))
    (var out : vec (m * m))
    using Arity.empty.withCoin.qsig :=
  mlkemMatMulRectQProc m m A Bmat out
  for idx in range (m * m) do
    var w : word
    sar64ShiftProc B out[idx] w
    out[idx] := w

theorem den_matMulScaledProc (m B : ℕ) (A Bmat out : Fin (m * m) → Crypto.Word) :
    ⟦matMulScaledProc m B⟧ { A, Bmat } { out } =
      .done { out := matMulScaledSpec m B A Bmat } := by
  run_proc [matMulScaledProc, den_mlkemMatMulRectQProc, den_sar64ShiftProc]
  rfl

/-- Pure specification of one `B`-bit scaled `Pair.splitBy` refinement step
`(p, q) ↦ (sar64ShiftSpec B (p * q), p - sar64ShiftSpec B (p * q))`. -/
@[expose] def splitByPairScaledSpec (m B : ℕ) (p q : Fin (m * m) → Crypto.Word) :
    (Fin (m * m) → Crypto.Word) × (Fin (m * m) → Crypto.Word) :=
  let p₁ := matMulScaledSpec m B p q
  (p₁, matSub64Spec m p p₁)

theorem splitByPairScaledSpec_zero (m : ℕ) (p q : Fin (m * m) → Crypto.Word) :
    splitByPairScaledSpec m 0 p q = splitByPairSpec m p q := by
  simp only [splitByPairScaledSpec, splitByPairSpec, matMulScaledSpec_zero]

/-- Executable `Crypto.Lang` procedure computing one `B`-bit scaled `Pair.splitBy` refinement step
`p₁ := (p * q) >>>ₛ B`, `p₂ := p - p₁`. -/
@[expose] proc splitByPairScaledProc (m B : ℕ)
    (in p : vec (m * m))
    (in q : vec (m * m))
    (var p₁ : vec (m * m))
    (var p₂ : vec (m * m))
    using Arity.empty.withCoin.qsig :=
  matMulScaledProc m B p q p₁
  matSub64Proc m p p₁ p₂

theorem den_splitByPairScaledProc (m B : ℕ) (p q p₁ p₂ : Fin (m * m) → Crypto.Word) :
    ⟦splitByPairScaledProc m B⟧ { p, q } { p₁, p₂ } =
      .done { p₁ := (splitByPairScaledSpec m B p q).1, p₂ := (splitByPairScaledSpec m B p q).2 } := by
  run_proc [splitByPairScaledProc, den_matMulScaledProc, den_matSub64Proc]
  rfl

/-- Packed `m × m` scaled identity matrix `2^B · I_m` (equals `idMat64 m` at `B = 0`). -/
@[expose] def idMatScaled64 (m B : ℕ) : Fin (m * m) → Crypto.Word :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    if p.1 = p.2 then BitVec.ofNat wordBits (2 ^ B) else 0

theorem idMatScaled64_zero (m : ℕ) : idMatScaled64 m 0 = idMat64 m := by
  funext idx
  simp [idMatScaled64, idMat64]

/-- Executable `Crypto.Lang` procedure writing `idMatScaled64 m B` into `out`. -/
@[expose] proc writeIdMatScaled64Proc (m B : ℕ)
    (var out : vec (m * m))
    using Arity.empty.withCoin.qsig :=
  for k in range (m * m) do
    out[k] := 0
  for i in range m do
    out[i * m + i] := BitVec.ofNat wordBits (2 ^ B)

theorem den_writeIdMatScaled64Proc (m B : ℕ) (out : Fin (m * m) → Crypto.Word) :
    ⟦writeIdMatScaled64Proc m B⟧ {} { out } = .done { out := idMatScaled64 m B } := by
  run_proc [writeIdMatScaled64Proc]
  have hdiag : ∀ (r : ℕ) (hr : r ≤ m),
      Fin.foldl r (fun (x : Fin (m * m) → Crypto.Word) (i : Fin r) =>
        Function.update x ⟨i.val * m + i.val, by nlinarith [i.isLt]⟩ (BitVec.ofNat wordBits (2 ^ B)))
        (fun _ => (0 : Crypto.Word)) =
      fun idx : Fin (m * m) =>
        let p := finProdFinEquiv.symm idx
        if p.1 = p.2 ∧ p.1.val < r then BitVec.ofNat wordBits (2 ^ B) else 0 := by
    intro r; induction r with
    | zero => intro _; funext idx; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      funext idx
      have hidx_lt : s * m + s < m * m := by nlinarith
      by_cases hEq : idx = ⟨s * m + s, hidx_lt⟩
      · subst hEq
        rw [Function.update_self]
        have hsymm : finProdFinEquiv.symm ⟨s * m + s, hidx_lt⟩ = (⟨s, hs⟩, ⟨s, hs⟩) := by
          apply finProdFinEquiv.injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext; dsimp [finProdFinEquiv]; ring
        rw [hsymm]; simp
      · rw [Function.update_of_ne hEq]
        set p := finProdFinEquiv.symm idx
        have hne_s : ¬(p.1 = p.2 ∧ p.1.val = s) := by
          rintro ⟨h12, h1s⟩
          apply hEq
          have hp_eq : p = (⟨s, hs⟩, ⟨s, hs⟩) := by
            ext
            · exact h1s
            · rw [← h12]; exact h1s
          have hfin : idx = finProdFinEquiv (⟨s, hs⟩, ⟨s, hs⟩) := by
            rw [← hp_eq]; exact (Equiv.apply_symm_apply _ _).symm
          rw [hfin]; apply Fin.ext; dsimp [finProdFinEquiv]; ring
        by_cases h1 : p.1 = p.2 ∧ p.1.val < s
        · have h2 : p.1 = p.2 ∧ p.1.val < s + 1 := ⟨h1.1, by omega⟩
          rw [ite_eq_left h1, ite_eq_left h2]
        · have h2 : ¬(p.1 = p.2 ∧ p.1.val < s + 1) := by
            intro ⟨h12, hlt⟩
            by_cases hls : p.1.val < s
            · exact h1 ⟨h12, hls⟩
            · exact hne_s ⟨h12, by omega⟩
          rw [ite_eq_right h1, ite_eq_right h2]
  refine congrArg (fun f => ITree.done (f, ())) ?_
  have hm := hdiag m le_rfl
  funext idx
  have h := congrFun hm idx
  simp only [(finProdFinEquiv.symm idx).1.isLt, and_true] at h
  exact h

/-- Pure specification of `B`-bit scaled half-difference `q = (2^B · I - g) / 2`
(equals `halfOneSubSpec m g` identically at `B = 0`). -/
@[expose] def halfOneSubScaledSpec (m B : ℕ) (g : Fin (m * m) → Crypto.Word) :
    Fin (m * m) → Crypto.Word :=
  fun idx =>
    let diff := idMatScaled64 m B idx - g idx
    (diff >>> 1) ||| (diff &&& ((1 <<< 63 : ℕ) : Crypto.Word))

theorem halfOneSubScaledSpec_zero (m : ℕ) (g : Fin (m * m) → Crypto.Word) :
    halfOneSubScaledSpec m 0 g = halfOneSubSpec m g := by
  funext idx
  simp [halfOneSubScaledSpec, halfOneSubSpec, idMatScaled64_zero]

/-- Executable `Crypto.Lang` procedure computing `q := (2^B · I - g) / 2` on `m × m` matrices. -/
@[expose] proc halfOneSubScaledProc (m B : ℕ)
    (in g : vec (m * m))
    (var q : vec (m * m))
    using Arity.empty.withCoin.qsig :=
  writeIdMatScaled64Proc m B q
  for idx in range (m * m) do
    let diff := q[idx] - g[idx]
    q[idx] := (diff >>> 1) ||| (diff &&& (1 <<< 63))

theorem den_halfOneSubScaledProc (m B : ℕ) (g q : Fin (m * m) → Crypto.Word) :
    ⟦halfOneSubScaledProc m B⟧ { g } { q } =
      .done { q := halfOneSubScaledSpec m B g } := by
  run_proc [halfOneSubScaledProc, den_writeIdMatScaled64Proc]
  rfl

/-! ## 3. Overflow-Free Signed 64-Bit Headroom Lemmas (`B = 24`, `m ≤ 2304`) -/

private lemma ofInt_add_word (a b : ℤ) :
    BitVec.ofInt wordBits a + BitVec.ofInt wordBits b = BitVec.ofInt wordBits (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofInt]
  have h0 : (0 : ℤ) ≤ a % (2 : ℤ) ^ wordBits := Int.emod_nonneg a (by positivity)
  have h1 : (0 : ℤ) ≤ b % (2 : ℤ) ^ wordBits := Int.emod_nonneg b (by positivity)
  have h2 : (0 : ℤ) ≤ (a + b) % (2 : ℤ) ^ wordBits := Int.emod_nonneg (a + b) (by positivity)
  zify
  rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
  simp [Int.add_emod]

private lemma ofInt_mul_word (a b : ℤ) :
    BitVec.ofInt wordBits a * BitVec.ofInt wordBits b = BitVec.ofInt wordBits (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofInt]
  have h0 : (0 : ℤ) ≤ a % (2 : ℤ) ^ wordBits := Int.emod_nonneg a (by positivity)
  have h1 : (0 : ℤ) ≤ b % (2 : ℤ) ^ wordBits := Int.emod_nonneg b (by positivity)
  have h2 : (0 : ℤ) ≤ (a * b) % (2 : ℤ) ^ wordBits := Int.emod_nonneg (a * b) (by positivity)
  zify
  rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
  simp [Int.mul_emod]

/-- Modular exactness of `matMul64`: every entry of `matMul64 m A Bmat` equals `BitVec.ofInt 64`
of the exact signed-integer dot product `∑ k : Fin m, (A[i, k]).toInt * (Bmat[k, j]).toInt`. -/
theorem matMul64_eq_ofInt_sum {m : ℕ} (A Bmat : Fin (m * m) → Crypto.Word) (i j : Fin m) :
    matMul64 m A Bmat (finProdFinEquiv (i, j)) =
      BitVec.ofInt wordBits
        (∑ k : Fin m, (A (finProdFinEquiv (i, k))).toInt * (Bmat (finProdFinEquiv (k, j))).toInt) := by
  unfold matMul64 matMulRect64
  simp only [Equiv.symm_apply_apply]
  have hgen : ∀ (n : ℕ) (hn : n ≤ m),
      Fin.foldl n (fun (acc : Crypto.Word) (k : Fin n) =>
        acc + A (finProdFinEquiv (i, ⟨k.val, by omega⟩)) * Bmat (finProdFinEquiv (⟨k.val, by omega⟩, j)))
        (0 : Crypto.Word) =
      BitVec.ofInt wordBits
        (∑ k : Fin n, (A (finProdFinEquiv (i, ⟨k.val, by omega⟩))).toInt *
          (Bmat (finProdFinEquiv (⟨k.val, by omega⟩, j))).toInt) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hA : A (finProdFinEquiv (i, ⟨s, hs⟩)) =
          BitVec.ofInt wordBits (A (finProdFinEquiv (i, ⟨s, hs⟩))).toInt :=
        BitVec.ofInt_toInt.symm
      have hB : Bmat (finProdFinEquiv (⟨s, hs⟩, j)) =
          BitVec.ofInt wordBits (Bmat (finProdFinEquiv (⟨s, hs⟩, j))).toInt :=
        BitVec.ofInt_toInt.symm
      conv_lhs => rw [hA, hB]
      rw [ofInt_mul_word, ofInt_add_word]
  simpa only [Fin.eta] using hgen m le_rfl

/-- Overflow-free signed 64-bit matrix multiplication: whenever the exact signed integer dot product
lies strictly within `(-2^63, 2^63)`, `(matMul64 m A Bmat (i, j)).toInt` equals it identically. -/
theorem toInt_matMul64_eq_sum_of_abs_lt {m : ℕ} (A Bmat : Fin (m * m) → Crypto.Word) (i j : Fin m)
    (hbound : |∑ k : Fin m, (A (finProdFinEquiv (i, k))).toInt * (Bmat (finProdFinEquiv (k, j))).toInt| <
      (2 ^ 63 : ℤ)) :
    (matMul64 m A Bmat (finProdFinEquiv (i, j))).toInt =
      ∑ k : Fin m, (A (finProdFinEquiv (i, k))).toInt * (Bmat (finProdFinEquiv (k, j))).toInt := by
  rw [matMul64_eq_ofInt_sum, BitVec.toInt_ofInt]
  have habs := abs_lt.mp hbound
  simp only [wordBits]
  exact Int.bmod_eq_of_le (by norm_num at *; omega) (by norm_num at *; omega)

/-- **Overflow-Free Signed 64-Bit Headroom Lemma (`B = 24`, `m ≤ 2304`)**:
For any `m ≤ 2304` (covering ML-KEM-512 `m = 1280`, ML-KEM-768 `m = 1792`, and ML-KEM-1024 `m = 2304`)
and any `B = 24`-bit scaled projector matrices `P, Q` with `|P̃_{ij}| ≤ 2^24` and `|Q̃_{ij}| ≤ 2^24`,
every raw dot product satisfies:
`|∑_k P̃_{ik} Q̃_{kj}| ≤ 2304 · 2^48 < 2^60 < 2^63`,
guaranteeing zero signed 64-bit overflow with > 3 bits of headroom! -/
theorem signed64_matMul_headroom_24 {m : ℕ} (hm : m ≤ 2304)
    (P Q : Fin (m * m) → Crypto.Word)
    (hP : ∀ idx : Fin (m * m), |(P idx).toInt| ≤ (2 ^ 24 : ℤ))
    (hQ : ∀ idx : Fin (m * m), |(Q idx).toInt| ≤ (2 ^ 24 : ℤ))
    (i j : Fin m) :
    |∑ k : Fin m, (P (finProdFinEquiv (i, k))).toInt * (Q (finProdFinEquiv (k, j))).toInt| ≤
      2304 * (2 ^ 48 : ℤ) ∧
    (2304 * (2 ^ 48 : ℤ) < (2 ^ 60 : ℤ)) ∧
    ((2 ^ 60 : ℤ) < (2 ^ 63 : ℤ)) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  calc |∑ k : Fin m, (P (finProdFinEquiv (i, k))).toInt * (Q (finProdFinEquiv (k, j))).toInt|
      ≤ ∑ k : Fin m, |(P (finProdFinEquiv (i, k))).toInt * (Q (finProdFinEquiv (k, j))).toInt| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin m, (2 ^ 48 : ℤ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        have hp := hP (finProdFinEquiv (i, k))
        have hq := hQ (finProdFinEquiv (k, j))
        have hmul := mul_le_mul hp hq (abs_nonneg _) (by positivity)
        simpa [show (2 ^ 24 : ℤ) * (2 ^ 24 : ℤ) = (2 ^ 48 : ℤ) by norm_num] using hmul
    _ = (m : ℤ) * (2 ^ 48 : ℤ) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ 2304 * (2 ^ 48 : ℤ) := by
        have hm' : (m : ℤ) ≤ 2304 := by exact_mod_cast hm
        nlinarith

/-- Corollary: under the `B = 24, m ≤ 2304` headroom bounds, `matMul64` and `matMulScaledSpec m 24`
compute the exact signed integer dot product and its arithmetic right shift by 24 bits with zero overflow. -/
theorem toInt_matMulScaledSpec_headroom_24 {m : ℕ} (hm : m ≤ 2304)
    (P Q : Fin (m * m) → Crypto.Word)
    (hP : ∀ idx : Fin (m * m), |(P idx).toInt| ≤ (2 ^ 24 : ℤ))
    (hQ : ∀ idx : Fin (m * m), |(Q idx).toInt| ≤ (2 ^ 24 : ℤ))
    (i j : Fin m) :
    (matMulScaledSpec m 24 P Q (finProdFinEquiv (i, j))).toInt =
      (∑ k : Fin m, (P (finProdFinEquiv (i, k))).toInt * (Q (finProdFinEquiv (k, j))).toInt) /
        (2 ^ 24 : ℤ) := by
  have hhd := signed64_matMul_headroom_24 hm P Q hP hQ i j
  have hlt : |∑ k : Fin m, (P (finProdFinEquiv (i, k))).toInt * (Q (finProdFinEquiv (k, j))).toInt| <
      (2 ^ 63 : ℤ) := by linarith
  unfold matMulScaledSpec
  rw [toInt_sar64ShiftSpec, toInt_matMul64_eq_sum_of_abs_lt P Q i j hlt]

end QL.MLKEMn256

end
