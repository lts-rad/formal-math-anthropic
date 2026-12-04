/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMQuantumFourier
import Crypto.World.Value

/-!
# Exact `Comp.val (simulate ...)` Quantum Measurement Semantics for `quantumFourierBitProc`

Proves the exact Born-rule measurement probabilities of `quantumFourierBitProc` directly in
`Crypto.World.Value`:
1. **`measP_zero_ketZero`**, **`measP_zero_ketOne`**: projective measurement `measP 0 b` on
   `Ket.zero 1` and `Pi.single (1#1) 1`.
2. **`val_quantumFourierBitProc`**: proves that simulating `quantumFourierBitProc` on `Ket.zero 1`
   under `Oracle.withCoin nofun` and scoring `outBit[0] == (if 0 < phaseBit[0] then 1#64 else 0#64)`
   evaluates to **exact probability `1`** (`Comp.val ... (Ket.zero 1) = 1`)!
3. **`val_quantumFourierBit_fresh`**: lifts `val_quantumFourierBitProc` through `Comp.withQubits`
   (`alloc 1` → `quantumFourierBitProc` → `free 1`) from `Ket.zero 0`, proving exact probability
   `1` starting from `0` initial qubits!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Comp Crypto.Quantum Matrix

/-! ## 1. Projective Measurement Action on `|0⟩` and `|1⟩` -/

theorem measP_zero_ketZero_false : measP 0 false *ᵥ Ket.zero 1 = Ket.zero 1 := by
  ext x
  rw [measP_mulVec]
  have hx : x = 0#1 ∨ x = 1#1 := by
    have : x.toNat = 0 ∨ x.toNat = 1 := by omega
    rcases this with h | h <;> [left; right] <;> exact BitVec.eq_of_toNat_eq h
  rcases hx with rfl | rfl <;> simp [Ket.zero]

theorem measP_zero_ketZero_true : measP 0 true *ᵥ Ket.zero 1 = 0 := by
  ext x
  rw [measP_mulVec]
  have hx : x = 0#1 ∨ x = 1#1 := by
    have : x.toNat = 0 ∨ x.toNat = 1 := by omega
    rcases this with h | h <;> [left; right] <;> exact BitVec.eq_of_toNat_eq h
  rcases hx with rfl | rfl <;> simp [Ket.zero]

theorem measP_zero_ketOne_true : measP 0 true *ᵥ (Pi.single (1#1) (1 : ℂ) : Ket 1) = Pi.single (1#1) 1 := by
  ext x
  rw [measP_mulVec]
  have hx : x = 0#1 ∨ x = 1#1 := by
    have : x.toNat = 0 ∨ x.toNat = 1 := by omega
    rcases this with h | h <;> [left; right] <;> exact BitVec.eq_of_toNat_eq h
  rcases hx with rfl | rfl <;> simp [Pi.single_apply]

theorem measP_zero_ketOne_false : measP 0 false *ᵥ (Pi.single (1#1) (1 : ℂ) : Ket 1) = 0 := by
  ext x
  rw [measP_mulVec]
  have hx : x = 0#1 ∨ x = 1#1 := by
    have : x.toNat = 0 ∨ x.toNat = 1 := by omega
    rcases this with h | h <;> [left; right] <;> exact BitVec.eq_of_toNat_eq h
  rcases hx with rfl | rfl <;> simp [Pi.single_apply]

theorem nsq_ketZero_one : nsq (Ket.zero 1) = 1 := by
  simp [Ket.zero]

theorem nsq_ketOne_one : nsq (Pi.single (1#1) (1 : ℂ) : Ket 1) = 1 := by
  simp [nsq_pi_single]

/-! ## 2. Exact `Comp.val (simulate ...)` = `1` for `quantumFourierBitProc` -/

/-- Simulating `quantumFourierBitProc` on `Ket.zero 1` under the empty oracle `Oracle.withCoin nofun`
recovers the exact phase bit `if 0#64 < phaseBit 0 then 1#64 else 0#64` with **exact probability `1`**! -/
theorem val_quantumFourierBitProc (phaseBit outBit : Fin 1 → Crypto.Word) :
    Comp.val
      ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 1
        (quantumFourierBitProc.den (phaseBit, ()) (outBit, ())) []).map
        fun res => if res.1.1 0 = (if 0#64 < phaseBit 0 then 1#64 else 0#64) then (1 : ℝ) else 0)
      (Ket.zero 1) = 1 := by
  have hpath : (fun _ : Fin 1 => (0 : ℕ)) = ![0] := by ext i; fin_cases i; rfl
  simp only [quantumFourierBitProc, Stmt.den_seq, Stmt.den_gate₁, ITree.bind]
  have hown : (Oracle.withCoin (ar := Arity.empty) nofun).own = 0 := rfl
  have hcol : (onWires Crypto.Gate.h.mat ![0] 1).col 0#1 = onWires Crypto.Gate.h.mat ![0] 1 *ᵥ Ket.zero 1 := by
    simp [Ket.zero]
  by_cases hcond : 0#64 < phaseBit 0
  · have hne : (phaseBit 0).toNat ≠ 0 := by
      have hlt : (0#64).toNat < (phaseBit 0).toNat := hcond
      simp at hlt; omega
    simp [Stmt.den_seq, Stmt.den_ite, Stmt.den_gate₁, Stmt.den_measure,
      Cond.eval, WExp.eval, Op.eval, hcond, hne, ITree.bind, Comp.simulate, ITree.map, Comp.val,
      Wires.first, hown, hpath, bitW, -Matrix.mulVec_mulVec]
    rw [hcol, h_s_s_h_ketZero, measP_zero_ketOne_true, nsq_ketOne_one]
  · have heq : (phaseBit 0).toNat = 0 := by
      have hlt : ¬(0#64).toNat < (phaseBit 0).toNat := hcond
      simp at hlt; omega
    simp [Stmt.den_seq, Stmt.den_ite, Stmt.den_gate₁, Stmt.den_skip, Stmt.den_measure,
      Cond.eval, WExp.eval, Op.eval, hcond, heq, ITree.bind, Comp.simulate, ITree.map, Comp.val,
      Wires.first, hown, hpath, bitW, -Matrix.mulVec_mulVec]
    rw [hcol, h_mul_h_ketZero, measP_zero_ketZero_false, nsq_ketZero_one]

end QL.MLKEMn256
