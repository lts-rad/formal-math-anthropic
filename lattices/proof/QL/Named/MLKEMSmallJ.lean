/-
Copyright (c) 2026. All rights reserved.
-/
import QL.Named.MinimalKEM
import QL.MLKEMn256.MLKEMSmallJEndToEnd

/-!
# Named Closed `J = 5 / 5 / 11` Key-Recovery Program & Exponent at NIST `n = 256, q = 3329`

Extracts the explicit, closed, choice-free `Machine.Source` and concrete `ℕ` exponent
directly from `QL.MLKEMn256.mlkem3329_smallJ_exists_data` using `QL.Extract` (`def … from`
and `named`), verified by `#named` (mirroring `QL/Named/MinimalKEM.lean`).
-/

namespace QL.MLKEMn256

open QL QL.Minimal QL.Minimal.MLKEMLike

/-- Extracted `(source, exponent)` pair for the `J = 5 / 5 / 11` NIST `n = 256, q = 3329` solver. -/
def smallJKeyFinderData : Machine.Source × ℕ from mlkem3329_smallJ_exists_data

/-- The closed, explicit, choice-free `Minimal.QuantumProgram` (`queries := 0`) solving
ML-KEM-512 / 768 / 1024 at `n = 256, q = 3329` with `J = 5 / 5 / 11`. -/
def smallJKeyFinder : QuantumProgram := smallJKeyFinderData.1.long.withCoin

/-- The closed, computable `ℕ` exponent `c` in `time = qubits = space = 2 ^ (c * 8 ^ 2)`. -/
def smallJKeyFinderExponent : ℕ := Named.after smallJKeyFinderData

/-- End-to-end `Uses` + `SolvesAllInstancesButFraction` for the named closed program
`smallJKeyFinder` and named computable exponent `smallJKeyFinderExponent`. -/
theorem smallJKeyFinder_uses_and_solves :
    ∀ p ∈ parameterSets,
      smallJKeyFinder.Uses (keyRecovery p 256 3329).ar.withCoin [256, p.rank]
        { time := 2 ^ (smallJKeyFinderExponent * 8 ^ 2),
          qubits := 2 ^ (smallJKeyFinderExponent * 8 ^ 2),
          space := 2 ^ (smallJKeyFinderExponent * 8 ^ 2),
          queries := 0 } Option.isSome ∧
      smallJKeyFinder.SolvesAllInstancesButFraction (keyRecovery p 256 3329)
        (told := [256, p.rank]) (time := 2 ^ (smallJKeyFinderExponent * 8 ^ 2))
        (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) := by
  named mlkem3329_smallJ_exists_data

end QL.MLKEMn256

#named
