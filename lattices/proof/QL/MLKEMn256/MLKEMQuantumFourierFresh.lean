/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMQuantumFourierVal
import Crypto.World.Value

/-!
# Fresh-Qubit Allocation / Free & Sequential Multi-Episode Born-Rule Semantics from `Ket.zero 0`

Lifts `val_quantumFourierBitProc` (`MLKEMQuantumFourierVal.lean`) through `Comp.withQubits`
(`alloc 1` → `quantumFourierBitProc` → `free 1`) starting from `Ket.zero 0` (`0` initial qubits,
matching `Minimal.QuantumProgram`'s starting state):

1. **`extendK_zero_one`**: `extendK 0 1 *ᵥ Ket.zero 0 = Ket.zero 1`.
2. **`sum_nsq_traceK_zero_one`**: `∑ z : BitVec 1, nsq (traceK 0 1 z *ᵥ ψ) = nsq ψ`.
3. **`quantumFourierFreshBitProc`**: executable `Crypto.Lang` procedure with `Q = [.vec 0 .one]`
   allocating `1` fresh qubit via `fresh q : vec 1 do quantumFourierBitProc ...`.
4. **`quantumFourierFreshBitProc_episodic`**: proves `EpisodicTrace 4` (coherent depth `≤ 4`,
   `1` ancilla qubit, `0` persistent qubits).
5. **`val_quantumFourierFreshBitProc`**: proves `Comp.val (simulate ...) (Ket.zero 0) = 1`
   starting from `0` initial qubits!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Comp Crypto.Quantum Matrix

/-! ## 1. Exact `extendK 0 1` and `traceK 0 1` Identities on `Ket 0` and `Ket 1` -/

theorem extendK_zero_one : extendK 0 1 *ᵥ Ket.zero 0 = Ket.zero 1 := by
  ext x
  have hx : x = 0#1 ∨ x = 1#1 := by
    have : x.toNat = 0 ∨ x.toNat = 1 := by omega
    rcases this with h | h <;> [left; right] <;> exact BitVec.eq_of_toNat_eq h
  have huniv0 : (Finset.univ : Finset (BitVec 0)) = {0#0} := by decide
  have hglue : glue (0#0) (0#1) = 0#1 := by decide
  rcases hx with rfl | rfl <;>
    simp [extendK, funMatrix, Ket.zero, Matrix.mulVec, dotProduct, huniv0, hglue]

theorem traceK_zero_one_nsq (ψ : Ket 1) :
    (∑ z : BitVec 1, nsq (traceK 0 1 z *ᵥ ψ)) = nsq ψ :=
  nsq_traceK_sum (by omega : 0 ≤ 1) ψ

/-! ## 2. Fresh-Qubit `quantumFourierFreshBitProc` (`0` Persistent Qubits, `cohDepth ≤ 4`) -/

/-- Executable `Crypto.Lang` fresh-qubit Fourier phase-kickback episode with `0` persistent qubits
(`fresh q : vec 1 do quantumFourierBitProc phaseBit outBit q`). -/
@[expose] proc quantumFourierFreshBitProc
    (in phaseBit : vec 1)
    (var outBit : vec 1)
    (wire idle : vec 0)
    using Arity.empty.withCoin.qsig :=
  fresh q : vec 1 do
    quantumFourierBitProc phaseBit outBit q

/-- `quantumFourierFreshBitProc` satisfies `EpisodicTrace 4` (`cohDepth ≤ 4`, `1` ancilla qubit). -/
theorem quantumFourierFreshBitProc_episodic (r w) :
    (quantumFourierFreshBitProc.den r w).All fun es _ => EpisodicTrace 4 es := by
  rw [quantumFourierFreshBitProc, Stmt.den_fresh, Stmt.den_invoke, Actuals.run, Comp.place]
  rw [show Crypto.Lang.numQubits ([.vec 0 .one] : List Crypto.Lang.Shape) = 0 from rfl,
    Comp.withFresh_zero]
  unfold Comp.withQubits Comp.alloc Comp.free Comp.perform
  simp only [ITree.all_bind, ITree.all_done]
  refine ITree.All.ask ⟨()⟩ fun r₁ => ITree.All.done ?_
  rw [ITree.all_map]
  have hren : ∀ r' w' (ρ : ℕ → ℕ),
      (Comp.rename ρ (quantumFourierBitProc.den r' w')).All fun es _ =>
        ∃ gs rs, es = gs ++ rs ∧ GateSegment 4 gs ∧ ReadSegment rs := by
    intro r' w' ρ
    simp only [quantumFourierBitProc, Stmt.den_seq, Stmt.den_gate₁, Stmt.den_ite, Stmt.den_skip,
      Stmt.den_measure, ITree.bind, Comp.rename_ask, Comp.rename_done]
    refine ITree.All.ask ⟨()⟩ fun r₁ => ?_
    split_ifs
    · simp only [ITree.bind, Comp.rename_ask, Comp.rename_done]
      refine ITree.All.ask ⟨()⟩ fun r₂ => ITree.All.ask ⟨()⟩ fun r₃ =>
        ITree.All.ask ⟨()⟩ fun r₄ => ITree.All.ask ⟨false⟩ fun r₅ => ITree.All.done ?_
      exact ⟨[⟨.gate .h, _, r₁⟩, ⟨.gate .s, _, r₂⟩, ⟨.gate .s, _, r₃⟩, ⟨.gate .h, _, r₄⟩],
        [⟨.measure, _, r₅⟩], rfl,
        GateSegment.gate (GateSegment.gate (GateSegment.gate (GateSegment.gate GateSegment.nil))),
        ReadSegment.measure ReadSegment.nil⟩
    · simp only [ITree.bind, Comp.rename_ask, Comp.rename_done]
      refine ITree.All.ask ⟨()⟩ fun r₂ => ITree.All.ask ⟨false⟩ fun r₃ => ITree.All.done ?_
      exact ⟨[⟨.gate .h, _, r₁⟩, ⟨.gate .h, _, r₂⟩], [⟨.measure, _, r₃⟩], rfl,
        GateSegment.gate (GateSegment.gate GateSegment.nil),
        ReadSegment.measure ReadSegment.nil⟩
  refine (hren _ _ _).mono fun es _ ⟨gs, rs, hes, hgs, hrs⟩ => ?_
  refine ITree.All.ask ⟨()⟩ fun r₂ => ITree.All.done ?_
  subst hes
  have heq : (⟨.alloc, (Shape.vec 1 Shape.one).size, r₁⟩ :: ([] : Comp.Trace Arity.empty.withCoin.qsig)) ++
      ((gs ++ rs) ++ ((⟨.free, (Shape.vec 1 Shape.one).size, r₂⟩ :: ([] : Comp.Trace Arity.empty.withCoin.qsig)) ++ [])) =
      (⟨.alloc, (Shape.vec 1 Shape.one).size, r₁⟩ :: gs) ++ rs ++ [⟨.free, (Shape.vec 1 Shape.one).size, r₂⟩] := by
    simp [List.append_assoc]
  rw [heq]
  exact EpisodicTrace.single_episode le_rfl hgs hrs

/-! ## 3. Exact Born-Rule Probability `1` Starting from `Ket.zero 0` -/

/-- Simulating `quantumFourierFreshBitProc` starting from **`Ket.zero 0`** (`0` initial qubits)
allocates `1` fresh qubit, performs `H · (S; S)^b · H` + measurement, frees the qubit, and
recovers `if 0#64 < phaseBit 0 then 1#64 else 0#64` with **exact probability `1`**! -/
theorem val_quantumFourierFreshBitProc (phaseBit outBit : Fin 1 → Crypto.Word) :
    Comp.val
      ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (quantumFourierFreshBitProc.den (phaseBit, ()) (outBit, ())) []).map
        fun res => if res.1.1 0 = (if 0#64 < phaseBit 0 then 1#64 else 0#64) then (1 : ℝ) else 0)
      (Ket.zero 0) = 1 := by
  have hpath : (fun _ : Fin 1 => (0 : ℕ)) = ![0] := by ext i; fin_cases i; rfl
  have hown : (Oracle.withCoin (ar := Arity.empty) nofun).own = 0 := rfl
  have hcol : (onWires Crypto.Gate.h.mat ![0] 1).col 0#1 = onWires Crypto.Gate.h.mat ![0] 1 *ᵥ Ket.zero 1 := by
    simp [Ket.zero]
  have hextcol : (extendK 0 1).col 0#0 = Ket.zero 1 := by
    have : (extendK 0 1).col 0#0 = extendK 0 1 *ᵥ Ket.zero 0 := by simp [Ket.zero]
    rw [this, extendK_zero_one]
  rw [quantumFourierFreshBitProc, Stmt.den_fresh, Stmt.den_invoke, Actuals.run, Comp.place]
  rw [show Crypto.Lang.numQubits ([.vec 0 .one] : List Crypto.Lang.Shape) = 0 from rfl,
    Comp.withFresh_zero]
  unfold Comp.withQubits Comp.alloc Comp.free Comp.perform
  by_cases hcond : 0#64 < phaseBit 0
  · have hne : (phaseBit 0).toNat ≠ 0 := by
      have hlt : (0#64).toNat < (phaseBit 0).toNat := hcond
      simp at hlt; omega
    simp [quantumFourierBitProc, Stmt.den_seq, Stmt.den_ite, Stmt.den_gate₁, Stmt.den_measure,
      Cond.eval, WExp.eval, Op.eval, hcond, hne, ITree.bind, Comp.simulate, ITree.map, Comp.val,
      Comp.rename, Comp.renameQuery, Comp.placement, Wires.first, hown, hpath, bitW, hextcol,
      -Matrix.mulVec_mulVec]
    rw [hcol, h_s_s_h_ketZero, measP_zero_ketOne_true, traceK_zero_one_nsq, nsq_ketOne_one]
  · have heq : (phaseBit 0).toNat = 0 := by
      have hlt : ¬(0#64).toNat < (phaseBit 0).toNat := hcond
      simp at hlt; omega
    simp [quantumFourierBitProc, Stmt.den_seq, Stmt.den_ite, Stmt.den_gate₁, Stmt.den_skip,
      Stmt.den_measure, Cond.eval, WExp.eval, Op.eval, hcond, heq, ITree.bind, Comp.simulate,
      ITree.map, Comp.val, Comp.rename, Comp.renameQuery, Comp.placement, Wires.first, hown,
      hpath, bitW, hextcol, -Matrix.mulVec_mulVec]
    rw [hcol, h_mul_h_ketZero, measP_zero_ketZero_false, traceK_zero_one_nsq, nsq_ketZero_one]

end QL.MLKEMn256
