/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperDefs.P01.MLKEMConcrete
import QL.MLKEMn256.LRR26SharpenedMLKEM

/-!
# Solution to the Resource-Bounded ML-KEM `n = 256, q = 3329` Key-Recovery Challenge

Closes all three NIST FIPS 203 parameter sets (`ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024`)
at literal `n = 256, q = 3329` with a single closed, unconditional `Minimal.QuantumProgram`
and proved finite `Crypto.Prog.Uses` certificates (`time`, `qubits`, `space`, `queries := 0`).
-/

private lemma prime_3329 : Nat.Prime 3329 := by norm_num

private lemma mem_Icc_3329 : 3329 ∈ Set.Icc (13 * 256) (2 ^ 256) := by
  refine ⟨by norm_num, ?_⟩
  calc (3329 : ℕ) ≤ 2 ^ 12 := by norm_num
    _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) (by norm_num)

private lemma isPowerOfTwo_256 : Nat.isPowerOfTwo 256 := ⟨8, by norm_num⟩

private theorem solve_param {p : QL.Minimal.MLKEMLike.ParameterSet}
    (hp : p ∈ QL.Minimal.MLKEMLike.parameterSets) :
    QL.MLKEMConcrete.ResourceBoundedMLKEMKeyRecovery p := by
  obtain ⟨program, c, h⟩ := QL.MLKEMn256.lrr26_sharpened_mlkem_key_recovery_with_uses
  obtain ⟨huses, hsolves⟩ := h p hp 256 (by norm_num) isPowerOfTwo_256 3329 mem_Icc_3329 prime_3329
  exact ⟨program, 2 ^ (c * (256 : ℕ).log2 ^ 2), 2 ^ (c * (256 : ℕ).log2 ^ 2),
    2 ^ (c * (256 : ℕ).log2 ^ 2), huses, hsolves⟩

theorem QL.MLKEMConcrete.mlkem512_concrete_key_recovery :
    _root_.QL.MLKEMConcrete.ConcreteMLKEM512 :=
  solve_param (by simp [QL.Minimal.MLKEMLike.parameterSets])

theorem QL.MLKEMConcrete.mlkem768_concrete_key_recovery :
    _root_.QL.MLKEMConcrete.ConcreteMLKEM768 :=
  solve_param (by simp [QL.Minimal.MLKEMLike.parameterSets])

theorem QL.MLKEMConcrete.mlkem1024_concrete_key_recovery :
    _root_.QL.MLKEMConcrete.ConcreteMLKEM1024 :=
  solve_param (by simp [QL.Minimal.MLKEMLike.parameterSets])
