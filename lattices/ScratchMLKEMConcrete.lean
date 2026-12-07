import QL.MLKEMn256.MLKEMSolverEndToEnd

set_option autoImplicit false

namespace ScratchMLKEMConcrete

open Crypto Crypto.Lang Crypto.Quantum QL QL.MLKEMn256
open QL.Minimal QL.Minimal.MLKEMLike QL.MLWE QL.KEM

abbrev parameter : Minimal.MLKEMLike.ParameterSet := ⟨2, 3, 2, 10, 4⟩

abbrev Solver :=
  Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 2)

def RecoveryAt (time depth : ℕ) : Prop :=
  ∃ (program : Minimal.QuantumProgram) (qubits : ℕ),
    program.Uses (Minimal.MLKEMLike.keyRecovery parameter 256 3329).ar.withCoin [256, 2]
      { time := time, qubits := qubits, space := time, depth := depth, queries := 0 }
      Option.isSome ∧
    program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery parameter 256 3329)
      (told := [256, 2]) (time := time) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6))

structure ImplementationCertificate (solver : Solver) (time depth : ℕ) : Prop where
  episodic : ∀ registers workspace,
    (solver.body.den registers workspace).All fun events _ => EpisodicTrace depth events
  cost : solver.code.overhead + (Prog.wt 256 + Prog.wt 2) +
    solver.cost Arity.empty.withCoin.prices ≤ time
  success : ∀ key : Minimal.MLKEMLike.KeyCoins parameter 256 3329,
    MLWE.Decodable 1 (1311 / 1000) (√1785)
      (matrixOf key.A) (polys key.s) (polys key.e) →
    2 / 3 ≤ Comp.val
      ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (solver.body.den (solver.layout.readR (memOf key.publicKey))
          (solver.layout.readW (memOf key.publicKey))) []).map
        fun result =>
          if Minimal.read 256
              (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery parameter 256 3329).outLen
                (solver.result.get (solver.layout.readR (memOf key.publicKey)) result.1 result.1)) = key.s
          then (1 : ℝ) else 0)
      (Ket.zero 0)

theorem recovery_of_certificate (solver : Solver) (time depth : ℕ)
    (certificate : ImplementationCertificate solver time depth) : RecoveryAt time depth := by
  exact mlkem512_concrete_of_body_val depth time solver
    certificate.episodic certificate.cost certificate.success

def ConcreteTarget : Prop := RecoveryAt (2 ^ 256) (2 ^ 76)

theorem concrete_target_of_implementation
    (implementation : ∃ solver : Solver,
      ImplementationCertificate solver (2 ^ 256) (2 ^ 76)) : ConcreteTarget := by
  obtain ⟨solver, certificate⟩ := implementation
  exact recovery_of_certificate solver (2 ^ 256) (2 ^ 76) certificate

#print axioms concrete_target_of_implementation

end ScratchMLKEMConcrete
