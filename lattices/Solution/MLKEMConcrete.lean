/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperDefs.P01.MLKEMConcrete
import QL.MLKEMn256.MLKEMSmallJEndToEnd

/-!
# Solution to the Resource-Bounded ML-KEM `n = 256, q = 3329` Key-Recovery Challenge

Closes all three NIST FIPS 203 parameter sets (`ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024`)
at literal `n = 256, q = 3329` with a single closed, unconditional `Minimal.QuantumProgram`
using the sharp `J = 5 / 5 / 11` decoder (`MLWE.solutions` with list sizes `≤ 81 / 81 / 59,049`
and filtration query ranks `≤ 9 / 9 / 21`, down from `J = 51` / rank `101` / list size
`3^50 ≈ 2^79`) and proved finite `Crypto.Prog.Uses` certificates
(`time`, `qubits`, `space`, `queries := 0`).
-/

private theorem solve_param {p : QL.Minimal.MLKEMLike.ParameterSet}
    (hp : p ∈ QL.Minimal.MLKEMLike.parameterSets) :
    QL.MLKEMConcrete.ResourceBoundedMLKEMKeyRecovery p := by
  obtain ⟨program, c, h⟩ := QL.MLKEMn256.mlkem3329_smallJ_end_to_end_with_uses
  obtain ⟨huses, hsolves⟩ := h p hp
  exact ⟨program, 2 ^ (c * 8 ^ 2), 2 ^ (c * 8 ^ 2), 2 ^ (c * 8 ^ 2), huses, hsolves⟩

theorem QL.MLKEMConcrete.mlkem512_concrete_key_recovery :
    _root_.QL.MLKEMConcrete.ConcreteMLKEM512 :=
  solve_param (by simp [QL.Minimal.MLKEMLike.parameterSets])

theorem QL.MLKEMConcrete.mlkem768_concrete_key_recovery :
    _root_.QL.MLKEMConcrete.ConcreteMLKEM768 :=
  solve_param (by simp [QL.Minimal.MLKEMLike.parameterSets])

theorem QL.MLKEMConcrete.mlkem1024_concrete_key_recovery :
    _root_.QL.MLKEMConcrete.ConcreteMLKEM1024 :=
  solve_param (by simp [QL.Minimal.MLKEMLike.parameterSets])
