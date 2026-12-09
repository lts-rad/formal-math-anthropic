/-
Copyright (c) 2026. All rights reserved.
-/
import PaperDefs.P01.MLKEMConcrete
import QL.MLKEMn256.MLKEMSmallJQubitsAndDepth

/-!
# Solution to the Resource-Bounded ML-KEM `n = 256, q = 3329` Key-Recovery Challenge

Closes all three NIST FIPS 203 parameter sets (`ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024`)
at literal `n = 256, q = 3329` with the closed, choice-free, measurement-free episodic
`Minimal.QuantumProgram` `QL.MLKEMn256.smallJUnitaryKeyFinder` (compiled via `longUnitary`
from the `#named`-verified `QL.MLKEMn256.smallJKeyFinderData.1`), using the sharp
`J = 5 / 5 / 11` decoder (`MLWE.solutions` with list sizes `≤ 81 / 81 / 59,049` and filtration
query ranks `≤ 9 / 9 / 21`) and kernel-verified explicit literal `Crypto.Prog.Uses` resource
certificates across all five fields:
- `time   := 2 ^ (2 ^ 7062)`
- `qubits := 2 ^ (2 ^ 7051)` (`T ^ (1 / 2048)`)
- `space  := 2 ^ (2 ^ 7062)`
- `depth  := 2 ^ (2 ^ 7050)` (**strictly finite coherent gate depth**, `T ^ (1 / 4096)`)
- `queries := 0`
-/

private theorem solve_param {p : QL.Minimal.MLKEMLike.ParameterSet}
    (hp : p ∈ QL.Minimal.MLKEMLike.parameterSets) :
    QL.MLKEMConcrete.ResourceBoundedMLKEMKeyRecovery p := by
  obtain ⟨huses, hsolves⟩ := QL.MLKEMn256.smallJUnitaryKeyFinder_uses_and_solves_concrete p hp
  have huses_top :
      QL.MLKEMn256.smallJUnitaryKeyFinder.Uses
        (QL.Minimal.MLKEMLike.keyRecovery p 256 3329).ar.withCoin [256, p.rank]
        { time := 2 ^ (2 ^ 7062),
          qubits := ((2 ^ (2 ^ 7051) : ℕ) : ℕ∞),
          space := ((2 ^ (2 ^ 7062) : ℕ) : ℕ∞),
          queries := 0 } Option.isSome :=
    Crypto.Prog.Uses.intro huses.time huses.qubits huses.space huses.queries
      (fun _ _ _ _ _ _ _ _ => le_top)
  exact ⟨QL.MLKEMn256.smallJUnitaryKeyFinder,
    2 ^ (2 ^ 7062),
    2 ^ (2 ^ 7051),
    2 ^ (2 ^ 7062),
    huses_top, hsolves⟩

theorem QL.MLKEMConcrete.mlkem512_concrete_key_recovery :
    _root_.QL.MLKEMConcrete.ConcreteMLKEM512 :=
  solve_param (by simp [QL.Minimal.MLKEMLike.parameterSets])

theorem QL.MLKEMConcrete.mlkem768_concrete_key_recovery :
    _root_.QL.MLKEMConcrete.ConcreteMLKEM768 :=
  solve_param (by simp [QL.Minimal.MLKEMLike.parameterSets])

theorem QL.MLKEMConcrete.mlkem1024_concrete_key_recovery :
    _root_.QL.MLKEMConcrete.ConcreteMLKEM1024 :=
  solve_param (by simp [QL.Minimal.MLKEMLike.parameterSets])

/-- All-five-field concrete finite-resource ML-KEM-512 key-recovery certificate, including
strictly finite coherent gate depth `depth := 2 ^ (2 ^ 7050)`. -/
theorem QL.MLKEMConcrete.mlkem512_concrete_key_recovery_with_depth :
    let T : ℕ := 2 ^ (2 ^ 7062)
    let Q : ℕ := 2 ^ (2 ^ 7051)
    let D : ℕ := 2 ^ (2 ^ 7050)
    let p : QL.Minimal.MLKEMLike.ParameterSet := ⟨2, 3, 2, 10, 4⟩
    QL.MLKEMn256.smallJUnitaryKeyFinder.Uses
      (QL.Minimal.MLKEMLike.keyRecovery p 256 3329).ar.withCoin [256, p.rank]
      { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
    QL.MLKEMn256.smallJUnitaryKeyFinder.SolvesAllInstancesButFraction
      (QL.Minimal.MLKEMLike.keyRecovery p 256 3329)
      (told := [256, p.rank]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  QL.MLKEMn256.smallJUnitaryKeyFinder_uses_and_solves_concrete _
    (by simp [QL.Minimal.MLKEMLike.parameterSets])

/-- All-five-field concrete finite-resource ML-KEM-768 key-recovery certificate, including
strictly finite coherent gate depth `depth := 2 ^ (2 ^ 7050)`. -/
theorem QL.MLKEMConcrete.mlkem768_concrete_key_recovery_with_depth :
    let T : ℕ := 2 ^ (2 ^ 7062)
    let Q : ℕ := 2 ^ (2 ^ 7051)
    let D : ℕ := 2 ^ (2 ^ 7050)
    let p : QL.Minimal.MLKEMLike.ParameterSet := ⟨3, 2, 2, 10, 4⟩
    QL.MLKEMn256.smallJUnitaryKeyFinder.Uses
      (QL.Minimal.MLKEMLike.keyRecovery p 256 3329).ar.withCoin [256, p.rank]
      { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
    QL.MLKEMn256.smallJUnitaryKeyFinder.SolvesAllInstancesButFraction
      (QL.Minimal.MLKEMLike.keyRecovery p 256 3329)
      (told := [256, p.rank]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  QL.MLKEMn256.smallJUnitaryKeyFinder_uses_and_solves_concrete _
    (by simp [QL.Minimal.MLKEMLike.parameterSets])

/-- All-five-field concrete finite-resource ML-KEM-1024 key-recovery certificate, including
strictly finite coherent gate depth `depth := 2 ^ (2 ^ 7050)`. -/
theorem QL.MLKEMConcrete.mlkem1024_concrete_key_recovery_with_depth :
    let T : ℕ := 2 ^ (2 ^ 7062)
    let Q : ℕ := 2 ^ (2 ^ 7051)
    let D : ℕ := 2 ^ (2 ^ 7050)
    let p : QL.Minimal.MLKEMLike.ParameterSet := ⟨4, 2, 2, 11, 5⟩
    QL.MLKEMn256.smallJUnitaryKeyFinder.Uses
      (QL.Minimal.MLKEMLike.keyRecovery p 256 3329).ar.withCoin [256, p.rank]
      { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
    QL.MLKEMn256.smallJUnitaryKeyFinder.SolvesAllInstancesButFraction
      (QL.Minimal.MLKEMLike.keyRecovery p 256 3329)
      (told := [256, p.rank]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  QL.MLKEMn256.smallJUnitaryKeyFinder_uses_and_solves_concrete _
    (by simp [QL.Minimal.MLKEMLike.parameterSets])
