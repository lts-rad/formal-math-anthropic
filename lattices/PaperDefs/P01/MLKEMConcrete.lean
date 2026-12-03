/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperDefs.P01.Cases

/-!
# Resource-Bounded ML-KEM `n = 256, q = 3329` Key-Recovery Challenge Specification

Specifies a closed, unconditional `Minimal.QuantumProgram` solving
`Minimal.MLKEMLike.keyRecovery p 256 3329` with proved finite `Crypto.Prog.Uses`
resource certificates (`time`, `qubits`, `space`, `queries := 0`) at literal NIST
parameters (`n = 256`, `q = 3329`).
-/

@[expose] public section

namespace QL.MLKEMConcrete

/-- A closed `Minimal.QuantumProgram` (`Crypto.Prog (Adjoin Empty) Empty`) with proved finite
`Crypto.Prog.Uses` resource bounds `(T, Q, S)` and `queries := 0` (ignoring coin flips via
`Option.isSome`) that solves `Minimal.MLKEMLike.keyRecovery p 256 3329` on all but at most
`2^(-256 / 2^6) = 1/16` of keys. -/
def ResourceBoundedMLKEMKeyRecovery (p : Minimal.MLKEMLike.ParameterSet) : Prop :=
  ∃ (program : Minimal.QuantumProgram) (T Q S : ℕ),
    program.Uses (Minimal.MLKEMLike.keyRecovery p 256 3329).ar.withCoin [256, p.rank]
      { time := T, qubits := Q, space := S, queries := 0 } Option.isSome ∧
    program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery p 256 3329)
      (told := [256, p.rank]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6))

/-- Resource-bounded ML-KEM-512 (`⟨2, 3, 2, 10, 4⟩`) key recovery at `n = 256, q = 3329`. -/
def ConcreteMLKEM512 : Prop :=
  ResourceBoundedMLKEMKeyRecovery ⟨2, 3, 2, 10, 4⟩

/-- Resource-bounded ML-KEM-768 (`⟨3, 2, 2, 10, 4⟩`) key recovery at `n = 256, q = 3329`. -/
def ConcreteMLKEM768 : Prop :=
  ResourceBoundedMLKEMKeyRecovery ⟨3, 2, 2, 10, 4⟩

/-- Resource-bounded ML-KEM-1024 (`⟨4, 2, 2, 11, 5⟩`) key recovery at `n = 256, q = 3329`. -/
def ConcreteMLKEM1024 : Prop :=
  ResourceBoundedMLKEMKeyRecovery ⟨4, 2, 2, 11, 5⟩

end QL.MLKEMConcrete
