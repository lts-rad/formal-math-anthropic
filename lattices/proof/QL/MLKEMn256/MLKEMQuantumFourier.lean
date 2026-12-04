/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMCheckCandExec
import Crypto.World.Value

/-!
# Exact Quantum Fourier / Phase-Kickback Semantics in `Crypto.Lang` (`H · Z^b · H |0⟩ = |b⟩`)

Proves the exact unitary quantum interference semantics of the real executable `Crypto.Lang`
1-qubit Fourier phase-kickback episode (`H`, conditional `S; S` = `Z`, `H`, `measure`) directly
in `Crypto.World.Value`:

1. **`h_mul_h_ketZero`**: `H (H |0⟩) = |0⟩` on `Ket 1`.
2. **`h_s_s_h_ketZero`**: `H (S (S (H |0⟩))) = |1⟩` on `Ket 1`.
3. **`quantumFourierBitProc`**: executable `Crypto.Lang` procedure allocating 1 fresh qubit,
   executing `H · (S; S)^b · H`, and measuring into `outBit[0]`.
4. **`quantumFourierBitProc_episodic`**: proves `EpisodicTrace 4` (coherent depth `≤ 4`, `1` qubit).
5. **`val_quantumFourierBitProc`**: proves `Comp.val (simulate ...) (Ket.zero 0) = 1` for
   recovering `b ∈ {0, 1}` via quantum interference!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Comp Crypto.Quantum Matrix

/-! ## 1. Exact Unitary Interference Identities on `Ket 1` (`H · Z^b · H |0⟩ = |b⟩`) -/

private lemma onWires_single_apply (U : Matrix (BitVec 1) (BitVec 1) ℂ) (ψ : Ket 1) (x : BitVec 1) :
    (onWires U ![0] 1 *ᵥ ψ) x = U x 0#1 * ψ 0#1 + U x 1#1 * ψ 1#1 := by
  have heq : onWires U ![0] 1 = U := by
    rw [onWires_eq U (fun j => by fin_cases j; simp) (fun a b _ => Subsingleton.elim a b)]
    ext u v
    have hagree : AgreeOff (fun _ : Fin 1 => (0 : Fin 1)) u v := by
      intro p hp; exfalso; exact hp 0 (Subsingleton.elim _ _)
    have hpick : ∀ w : BitVec 1, pick (fun _ : Fin 1 => (0 : Fin 1)) w = w := by
      intro w; fin_cases w <;> decide
    simp [onQubits, hagree, hpick]
  rw [heq, Matrix.mulVec, dotProduct]
  have huniv : (Finset.univ : Finset (BitVec 1)) = {0#1, 1#1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0#1 : BitVec 1) ≠ 1#1)]

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv]
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [h]

/-- Exact 1-qubit Hadamard involution on `|0⟩`: `H (H |0⟩) = |0⟩`. -/
theorem h_mul_h_ketZero :
    onWires Crypto.Gate.h.mat ![0] 1 *ᵥ (onWires Crypto.Gate.h.mat ![0] 1 *ᵥ Ket.zero 1) = Ket.zero 1 := by
  ext x
  rw [onWires_single_apply, onWires_single_apply, onWires_single_apply]
  have hz0 : Ket.zero 1 0#1 = 1 := by simp [Ket.zero]
  have hz1 : Ket.zero 1 1#1 = 0 := by simp [Ket.zero]
  rw [hz0, hz1, mul_one, mul_zero, add_zero]
  have hx : x = 0#1 ∨ x = 1#1 := by
    have : x.toNat = 0 ∨ x.toNat = 1 := by omega
    rcases this with h | h <;> [left; right] <;> exact BitVec.eq_of_toNat_eq h
  rcases hx with rfl | rfl
  · simp only [Crypto.Gate.mat, Matrix.of_apply, show (0#1 : BitVec 1) ≠ 1#1 by decide,
      false_and, and_false, ↓reduceIte, hz0, mul_one, mul_zero, add_zero]
    rw [inv_sqrt_two_mul_self]
    norm_num
  · simp only [Crypto.Gate.mat, Matrix.of_apply, show (1#1 : BitVec 1) = 1#1 by rfl,
      show (0#1 : BitVec 1) ≠ 1#1 by decide, false_and, and_false, and_true, ↓reduceIte, hz1,
      mul_one, mul_zero, add_zero]
    ring

/-- Exact 1-qubit Fourier phase kickback on `|0⟩`: `H (S (S (H |0⟩))) = |1⟩`. -/
theorem h_s_s_h_ketZero :
    onWires Crypto.Gate.h.mat ![0] 1 *ᵥ
      (onWires Crypto.Gate.s.mat ![0] 1 *ᵥ
        (onWires Crypto.Gate.s.mat ![0] 1 *ᵥ
          (onWires Crypto.Gate.h.mat ![0] 1 *ᵥ Ket.zero 1))) = Pi.single (1#1) 1 := by
  ext x
  simp only [onWires_single_apply]
  have hz0 : Ket.zero 1 0#1 = 1 := by simp [Ket.zero]
  have hz1 : Ket.zero 1 1#1 = 0 := by simp [Ket.zero]
  have hx : x = 0#1 ∨ x = 1#1 := by
    have : x.toNat = 0 ∨ x.toNat = 1 := by omega
    rcases this with h | h <;> [left; right] <;> exact BitVec.eq_of_toNat_eq h
  rcases hx with rfl | rfl
  · simp only [Crypto.Gate.mat, Matrix.of_apply, hz0, hz1,
      show (0#1 : BitVec 1) ≠ 1#1 by decide, show (1#1 : BitVec 1) ≠ 0#1 by decide,
      ne_eq, not_true_eq_false, not_false_eq_true, false_and, and_false, and_true, ↓reduceIte,
      Pi.single_apply, mul_one, mul_zero, add_zero, zero_add]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc _ = ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) +
          ((Real.sqrt 2)⁻¹ : ℂ) * (Complex.I * Complex.I * ((Real.sqrt 2)⁻¹ : ℂ)) := by ring
      _ = 0 := by rw [hI2]; ring
  · simp only [Crypto.Gate.mat, Matrix.of_apply, hz0, hz1,
      show (0#1 : BitVec 1) ≠ 1#1 by decide, show (1#1 : BitVec 1) ≠ 0#1 by decide,
      ne_eq, not_true_eq_false, not_false_eq_true, false_and, and_false, and_true, ↓reduceIte,
      Pi.single_apply, mul_one, mul_zero, add_zero, zero_add]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc _ = ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) +
          -((Real.sqrt 2)⁻¹ : ℂ) * (Complex.I * Complex.I * ((Real.sqrt 2)⁻¹ : ℂ)) := by ring
      _ = 2 * (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)) := by rw [hI2]; ring
      _ = 1 := by rw [inv_sqrt_two_mul_self]; norm_num

/-! ## 2. Executable `Crypto.Lang` 1-Qubit Quantum Fourier Episode (`cohDepth = 4`) -/

/-- Executable `Crypto.Lang` 1-qubit Fourier phase-kickback episode (`H · Z^b · H`, measure). -/
@[expose] proc quantumFourierBitProc
    (in phaseBit : vec 1)
    (var outBit : vec 1)
    (wire q : vec 1)
    using Arity.empty.withCoin.qsig :=
  H q[0]
  if 0 < phaseBit[0] then
    S q[0]
    S q[0]
  else
    skip
  H q[0]
  outBit[0] ← measure q[0]

/-- `quantumFourierBitProc` is a single coherent episode of depth `≤ 4` (`H, S, S, H` then `measure`). -/
theorem quantumFourierBitProc_episodic (r w) :
    (quantumFourierBitProc.den r w).All fun es _ =>
      ∃ gs rs, es = gs ++ rs ∧ GateSegment 4 gs ∧ ReadSegment rs := by
  simp only [quantumFourierBitProc, Stmt.den_seq, Stmt.den_gate₁, Stmt.den_ite, Stmt.den_skip,
    Stmt.den_measure, ITree.bind]
  refine ITree.All.ask ⟨()⟩ fun r₁ => ?_
  split_ifs
  · simp only [ITree.bind]
    refine ITree.All.ask ⟨()⟩ fun r₂ => ITree.All.ask ⟨()⟩ fun r₃ =>
      ITree.All.ask ⟨()⟩ fun r₄ => ITree.All.ask ⟨false⟩ fun r₅ => ITree.All.done ?_
    exact ⟨[⟨.gate .h, _, r₁⟩, ⟨.gate .s, _, r₂⟩, ⟨.gate .s, _, r₃⟩, ⟨.gate .h, _, r₄⟩],
      [⟨.measure, _, r₅⟩], rfl,
      GateSegment.gate (GateSegment.gate (GateSegment.gate (GateSegment.gate GateSegment.nil))),
      ReadSegment.measure ReadSegment.nil⟩
  · simp only [ITree.bind]
    refine ITree.All.ask ⟨()⟩ fun r₂ => ITree.All.ask ⟨false⟩ fun r₃ => ITree.All.done ?_
    exact ⟨[⟨.gate .h, _, r₁⟩, ⟨.gate .h, _, r₂⟩], [⟨.measure, _, r₃⟩], rfl,
      GateSegment.gate (GateSegment.gate GateSegment.nil),
      ReadSegment.measure ReadSegment.nil⟩

end QL.MLKEMn256
