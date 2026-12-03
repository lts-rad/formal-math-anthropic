/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperDefs.P01.MLKEMConcrete

/-! # Resource-Bounded ML-KEM `n = 256, q = 3329` Key-Recovery Challenge -/

/-- Closed, unconditional `Minimal.QuantumProgram` solving `Minimal.MLKEMLike.keyRecovery` for
ML-KEM-512 at `n = 256, q = 3329` with proved finite `Crypto.Prog.Uses` bounds
(`time`, `qubits`, `space`, `queries := 0`). -/
theorem QL.MLKEMConcrete.mlkem512_concrete_key_recovery :
    _root_.QL.MLKEMConcrete.ConcreteMLKEM512 := by sorry

/-- Closed, unconditional `Minimal.QuantumProgram` solving `Minimal.MLKEMLike.keyRecovery` for
ML-KEM-768 at `n = 256, q = 3329` with proved finite `Crypto.Prog.Uses` bounds
(`time`, `qubits`, `space`, `queries := 0`). -/
theorem QL.MLKEMConcrete.mlkem768_concrete_key_recovery :
    _root_.QL.MLKEMConcrete.ConcreteMLKEM768 := by sorry

/-- Closed, unconditional `Minimal.QuantumProgram` solving `Minimal.MLKEMLike.keyRecovery` for
ML-KEM-1024 at `n = 256, q = 3329` with proved finite `Crypto.Prog.Uses` bounds
(`time`, `qubits`, `space`, `queries := 0`). -/
theorem QL.MLKEMConcrete.mlkem1024_concrete_key_recovery :
    _root_.QL.MLKEMConcrete.ConcreteMLKEM1024 := by sorry
