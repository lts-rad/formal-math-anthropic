/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.MLKEMSmallJDepthBound
import QL.MLKEMn256.SmallJ.ABounds
import QL.MLKEMn256.SmallJ.ExpBridge
import QL.Named.MLKEMSmallJ
import Crypto.Spec.Solves

/-!
# Concrete Explicit Exponent Certificate for `smallJKeyFinder`

Combines the kernel-verified structural/log-scale bounds:
- `smallJKeyFinderData_code_depth_le` (`MLKEMSmallJDepthBound.lean`):
  `treeDepth (QL.Machine.hosted smallJKeyFinderData.1.code) ≤ 110722284408244`
- `smallJKeyFinderData_a1_le`, `smallJKeyFinderData_a2_le` (`SmallJ/ABounds.lean`):
  `smallJKeyFinderData.1.a.1 ≤ 2 ^ 114183642914334`
  `smallJKeyFinderData.1.a.2 ≤ 2 ^ 114183642914070`

through the bignum-free bridge `smallJKeyFinderExponent_le_two_pow_of_log_bounds_le`
(`SmallJ/ExpBridge.lean`) to certify:

```lean
smallJKeyFinderExponent ≤ 2 ^ 114183642914343
```

and lifts `smallJKeyFinder_uses_and_solves` monotonically to the completely explicit,
concrete literal resource bound `T = Q = S = 2 ^ (2 ^ 114183642914349)`, `queries := 0`
across all three NIST FIPS 203 parameter sets (`ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024`)
at literal `n = 256, q = 3329`.
-/

namespace QL.MLKEMn256

open QL Crypto QL.Minimal QL.Minimal.MLKEMLike

/-- Concrete binary-exponent upper bound on `smallJKeyFinderExponent`:
`smallJKeyFinderExponent ≤ 2 ^ 114183642914343`. -/
theorem smallJKeyFinderExponent_le_concrete :
    smallJKeyFinderExponent ≤ 2 ^ 114183642914343 :=
  smallJKeyFinderExponent_le_two_pow_of_log_bounds_le
    smallJKeyFinderData_code_depth_le
    smallJKeyFinderData_a1_le
    smallJKeyFinderData_a2_le
    (by decide)

private theorem two_pow_mul64_le {c k₁ k₂ : ℕ} (h : c ≤ 2 ^ k₁) (hk : k₁ + 6 ≤ k₂) :
    2 ^ (c * 8 ^ 2) ≤ 2 ^ (2 ^ k₂) := by
  refine Nat.pow_le_pow_right (by omega) ?_
  calc c * 8 ^ 2
      ≤ 2 ^ k₁ * 2 ^ 6 := Nat.mul_le_mul h (by decide)
    _ = 2 ^ (k₁ + 6) := (pow_add 2 k₁ 6).symm
    _ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by omega) hk

/-- Concrete literal time/qubit/space bound
`2 ^ (smallJKeyFinderExponent * 8 ^ 2) ≤ 2 ^ (2 ^ 114183642914349)`. -/
theorem smallJKeyFinder_time_le_concrete :
    2 ^ (smallJKeyFinderExponent * 8 ^ 2) ≤ 2 ^ (2 ^ 114183642914349) :=
  two_pow_mul64_le smallJKeyFinderExponent_le_concrete (by decide)

private theorem enat_two_pow_le_cast {e T₂ : ℕ} (h : 2 ^ e ≤ T₂) :
    ((2 : ℕ∞) ^ e) ≤ (T₂ : ℕ∞) := by
  have hcast : ((2 : ℕ∞) ^ e) = ((2 ^ e : ℕ) : ℕ∞) := by
    rw [Nat.cast_pow]; rfl
  rw [hcast]
  exact Nat.cast_le.mpr h

private theorem uses_and_solves_mono {p : ParameterSet} {P : QuantumProgram}
    {e T₂ : ℕ} {frac : ℝ} (hT : 2 ^ e ≤ T₂)
    (huses : P.Uses (keyRecovery p 256 3329).ar.withCoin [256, p.rank]
      { time := 2 ^ e, qubits := 2 ^ e, space := 2 ^ e, queries := 0 } Option.isSome)
    (hsolves : P.SolvesAllInstancesButFraction (keyRecovery p 256 3329)
      (told := [256, p.rank]) (time := 2 ^ e) (fraction := frac)) :
    P.Uses (keyRecovery p 256 3329).ar.withCoin [256, p.rank]
      { time := T₂, qubits := T₂, space := T₂, queries := 0 } Option.isSome ∧
    P.SolvesAllInstancesButFraction (keyRecovery p 256 3329)
      (told := [256, p.rank]) (time := T₂) (fraction := frac) := by
  have hT_enat : ((2 : ℕ∞) ^ e) ≤ (T₂ : ℕ∞) := enat_two_pow_le_cast hT
  have huses' :
      P.Uses (keyRecovery p 256 3329).ar.withCoin [256, p.rank]
        { time := T₂, qubits := T₂, space := T₂, queries := 0 } Option.isSome :=
    Prog.Uses.intro
      (huses.time.mono hT)
      (fun O R l fuel r hr => le_trans (huses.qubits O R l fuel r hr) hT_enat)
      (huses.space.imp fun _ hs => le_trans hs hT_enat)
      huses.queries
      huses.depth
  have hprob : ∀ x,
      (keyRecovery p 256 3329).successProb P [256, p.rank] T₂ x =
      (keyRecovery p 256 3329).successProb P [256, p.rank] (2 ^ e) x := by
    intro x
    rw [Problem.successProb_eq, Problem.successProb_eq,
      huses.time.timed_eq trivial hT, huses.time.timed_eq trivial le_rfl]
  have hsolves' :
      P.SolvesAllInstancesButFraction (keyRecovery p 256 3329)
        (told := [256, p.rank]) (time := T₂) (fraction := frac) := by
    simpa only [QuantumProgram.SolvesAllInstancesButFraction, hprob] using hsolves
  exact ⟨huses', hsolves'⟩

/-- End-to-end `Uses` + `SolvesAllInstancesButFraction` for the named closed program
`smallJKeyFinder` with completely explicit literal resource bounds
`time = qubits = space = 2 ^ (2 ^ 114183642914349)`, `queries := 0` across all three
NIST FIPS 203 parameter sets at literal `n = 256, q = 3329`. -/
theorem smallJKeyFinder_uses_and_solves_concrete :
    ∀ p ∈ parameterSets,
      let T : ℕ := 2 ^ (2 ^ 114183642914349)
      smallJKeyFinder.Uses (keyRecovery p 256 3329).ar.withCoin [256, p.rank]
        { time := T, qubits := T, space := T, queries := 0 } Option.isSome ∧
      smallJKeyFinder.SolvesAllInstancesButFraction (keyRecovery p 256 3329)
        (told := [256, p.rank]) (time := T)
        (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) := by
  intro p hp
  obtain ⟨huses, hsolves⟩ := smallJKeyFinder_uses_and_solves p hp
  exact uses_and_solves_mono smallJKeyFinder_time_le_concrete huses hsolves

end QL.MLKEMn256
