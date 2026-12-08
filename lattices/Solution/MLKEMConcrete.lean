/-
Copyright (c) 2026. All rights reserved.
-/
import PaperDefs.P01.MLKEMConcrete
import QL.MLKEMn256.MLKEMSmallJConcreteExp

/-!
# Solution to the Resource-Bounded ML-KEM `n = 256, q = 3329` Key-Recovery Challenge

Closes all three NIST FIPS 203 parameter sets (`ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024`)
at literal `n = 256, q = 3329` with the named, closed, choice-free `Minimal.QuantumProgram`
`QL.MLKEMn256.smallJKeyFinder` (`#named`-verified via `QL.Extract`), using the sharp
`J = 5 / 5 / 11` decoder (`MLWE.solutions` with list sizes `≤ 81 / 81 / 59,049` and filtration
query ranks `≤ 9 / 9 / 21`, down from `J = 51` / rank `101` / list size `3^50 ≈ 2^79`) and
kernel-verified explicit literal `Crypto.Prog.Uses` resource certificates
(`time = qubits = space = 2 ^ (2 ^ 114183642914349)`, `queries := 0`).
-/

private theorem solve_param {p : QL.Minimal.MLKEMLike.ParameterSet}
    (hp : p ∈ QL.Minimal.MLKEMLike.parameterSets) :
    QL.MLKEMConcrete.ResourceBoundedMLKEMKeyRecovery p := by
  obtain ⟨huses, hsolves⟩ := QL.MLKEMn256.smallJKeyFinder_uses_and_solves_concrete p hp
  exact ⟨QL.MLKEMn256.smallJKeyFinder,
    2 ^ (2 ^ 114183642914349),
    2 ^ (2 ^ 114183642914349),
    2 ^ (2 ^ 114183642914349),
    huses, hsolves⟩

theorem QL.MLKEMConcrete.mlkem512_concrete_key_recovery :
    _root_.QL.MLKEMConcrete.ConcreteMLKEM512 :=
  solve_param (by simp [QL.Minimal.MLKEMLike.parameterSets])

theorem QL.MLKEMConcrete.mlkem768_concrete_key_recovery :
    _root_.QL.MLKEMConcrete.ConcreteMLKEM768 :=
  solve_param (by simp [QL.Minimal.MLKEMLike.parameterSets])

theorem QL.MLKEMConcrete.mlkem1024_concrete_key_recovery :
    _root_.QL.MLKEMConcrete.ConcreteMLKEM1024 :=
  solve_param (by simp [QL.Minimal.MLKEMLike.parameterSets])
