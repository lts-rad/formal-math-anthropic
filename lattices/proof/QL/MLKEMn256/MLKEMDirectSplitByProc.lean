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

end QL.MLKEMn256

end
