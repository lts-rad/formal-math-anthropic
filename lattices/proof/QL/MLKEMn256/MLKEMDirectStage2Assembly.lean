/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectEpisodeOverhead
public import QL.Quantum.GateSets.Words.Machine

/-!
# Clean Stage-2 `QL.GateSet.nine` Assembly & `phase16` Native Clifford+T Approximation

Connects `MLKEMDirectEpisodeOverhead.lean` (`mlkemDirectFullSolverMain_placed_runtime_le_fourteen`),
`MLKEMDirectNineGateExpand.lean` (`mlkem{512,768,1024}_directFullSolver_of_nine_circuit`), and
`QL.Quantum.GateSets.Words.Machine` (`Gates.universalUpToPhase_placed`) into a single clean
interface for instantiating Stage 2:

1. **`ketNorm_mulVec_le_l2OpNorm`**: `ketNorm (A *ᵥ ψ) ≤ ‖A‖_L2 * ketNorm ψ` for any
   `A : Matrix (BitVec n) (BitVec n) ℂ` and `ψ : Ket n`.
2. **`exists_phase16_approx`**: for every `δ > 0`, there exist native 2-qubit circuits
   `w16, w16adj : List (Placed 2 Crypto.Gate)` and unit-norm phases `φ16, φ16adj` approximating
   `GateSet.phase16` and `GateSet.phase16ᴴ` to ket-norm error `≤ δ`.
3. **`mlkem512_directFullSolver_of_nine_symbolic`**,
   **`mlkem768_directFullSolver_of_nine_symbolic`**,
   **`mlkem1024_directFullSolver_of_nine_symbolic`**:
   combines `mlkem{512,768,1024}_directFullSolver_of_nine_circuit` with
   `mlkemDirectFullSolverMain_placed_runtime_le_fourteen`, replacing the raw `M.code.overhead + M.cost ≤ T`
   obligation with the symbolic budget `M_stub + stage2_empty + extract + 14 * max 15 B * l.length ≤ T`
   (zero kernel traversal of `l`)!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm Crypto.Quantum QL QL.Minimal QL.Minimal.MLKEMLike QL.MLWE QL.KEM Matrix
open scoped Classical Matrix.Norms.L2Operator

/-! ## 1. L2 Operator Norm → `ketNorm` Bridge & Native `phase16` Approximation -/

/-- `ketNorm ψ` equals the Euclidean `ℓ²`-norm `‖WithLp.toLp 2 ψ‖`. -/
theorem ketNorm_eq_euclideanNorm {n : ℕ} (ψ : Ket n) :
    ketNorm ψ = ‖WithLp.toLp 2 ψ‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

/-- For any `A : Matrix (BitVec n) (BitVec n) ℂ` and `ψ : Ket n`,
`ketNorm (A *ᵥ ψ) ≤ ‖A‖ * ketNorm ψ` (in the L2 operator norm). -/
theorem ketNorm_mulVec_le_l2OpNorm {n : ℕ} (A : Matrix (BitVec n) (BitVec n) ℂ) (ψ : Ket n) :
    ketNorm (A *ᵥ ψ) ≤ ‖A‖ * ketNorm ψ := by
  rw [ketNorm_eq_euclideanNorm, ketNorm_eq_euclideanNorm]
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 ψ)
  simpa using h

/-- **Unconditional Existence of Native Clifford+T Approximations to `phase16` and `phase16ᴴ`**:
For every `δ > 0`, there exist native 2-qubit circuits `w16, w16adj : List (Placed 2 Crypto.Gate)`
and unit-norm phases `φ16, φ16adj` approximating `GateSet.phase16` and `GateSet.phase16ᴴ` to
ket-norm error `≤ δ`! -/
theorem exists_phase16_approx (δ : ℝ) (hδ : 0 < δ) :
    ∃ (w16 w16adj : List (Placed 2 Crypto.Gate)) (φ16 φ16adj : ℂ),
      ‖φ16‖ = 1 ∧ ‖φ16adj‖ = 1 ∧
      (∀ ψ : Ket 2, ketNorm ((circuitOperator w16 - φ16 • GateSet.phase16) *ᵥ ψ) ≤ δ * ketNorm ψ) ∧
      (∀ ψ : Ket 2, ketNorm ((circuitOperator w16adj - φ16adj • GateSet.phase16ᴴ) *ᵥ ψ) ≤ δ * ketNorm ψ) := by
  have huniv : VMW12.UniversalUpToPhase (Placed.unitary : Placed 2 Crypto.Gate → _) :=
    Gates.universalUpToPhase_placed (k := 2) (G := Crypto.Gate) fun p => ⟨p, rfl⟩
  have hU16 : GateSet.phase16 ∈ unitaryGroup (BitVec 2) ℂ :=
    mem_unitaryGroup_iff'.2 (Ket.isUnitary_diagonal fun x => by split <;> simp [Complex.norm_exp])
  have hU16adj : GateSet.phase16ᴴ ∈ unitaryGroup (BitVec 2) ℂ :=
    Unitary.star_mem hU16
  obtain ⟨w16, c16, hc16, hnear16⟩ := huniv ⟨GateSet.phase16, hU16⟩ δ hδ
  obtain ⟨w16adj, c16adj, hc16adj, hnear16adj⟩ := huniv ⟨GateSet.phase16ᴴ, hU16adj⟩ δ hδ
  rw [word_unitary] at hnear16 hnear16adj
  have flip : ∀ (U V : Matrix (BitVec 2) (BitVec 2) ℂ) (c : ℂ),
      ‖c‖ = 1 → ‖U - c • V‖ ≤ δ →
      ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ ψ : Ket 2, ketNorm ((V - φ • U) *ᵥ ψ) ≤ δ * ketNorm ψ := by
    intro U V c hc hle
    refine ⟨c⁻¹, by simp [hc], fun ψ => ?_⟩
    have hnorm_eq : ‖V - c⁻¹ • U‖ = ‖U - c • V‖ := by
      have h1 : V - c⁻¹ • U = (-c⁻¹) • (U - c • V) := by
        rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ (by intro h0; simp [h0] at hc),
          neg_one_smul, sub_neg_eq_add, neg_smul, add_comm, sub_eq_add_neg]
      rw [h1, norm_smul, norm_neg, norm_inv, hc, inv_one, one_mul]
    calc ketNorm ((V - c⁻¹ • U) *ᵥ ψ)
        ≤ ‖V - c⁻¹ • U‖ * ketNorm ψ := ketNorm_mulVec_le_l2OpNorm _ ψ
      _ = ‖U - c • V‖ * ketNorm ψ := by rw [hnorm_eq]
      _ ≤ δ * ketNorm ψ := mul_le_mul_of_nonneg_right hle (ketNorm_nonneg ψ)
  obtain ⟨φ16, hφ16, h16⟩ := flip GateSet.phase16 (circuitOperator w16) c16 hc16 hnear16
  obtain ⟨φ16adj, hφ16adj, h16adj⟩ := flip GateSet.phase16ᴴ (circuitOperator w16adj) c16adj hc16adj hnear16adj
  exact ⟨w16, w16adj, φ16, φ16adj, hφ16, hφ16adj, h16, h16adj⟩

/-! ## 2. Symbolic-Budget Direct Plug-Ins for `QL.GateSet.nine` Circuits (ML-KEM-512 / 768 / 1024) -/

/-- **ML-KEM-512 Symbolic-Budget `QL.GateSet.nine` Circuit Plug-In**:
Discharges `hT` symbolically via `mlkemDirectFullSolverMain_placed_runtime_le_fourteen`
(`≤ M_stub + stage2_empty + extract + 14 * max 15 B * l.length`) with zero kernel traversal of `l`! -/
theorem mlkem512_directFullSolver_of_nine_symbolic (g K R R_gf2 W_gf2 q B T : ℕ)
    (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (hq : 0 < q) (hqw : q < maxWord) (hm : mlkemPubKeyBitLen 2 ≤ q)
    (w16 w16adj : List (Placed 2 Crypto.Gate))
    (hw16 : w16.length ≤ B) (hw16adj : w16adj.length ≤ B)
    (φ16 φ16adj : ℂ) (hφ16 : ‖φ16‖ = 1) (hφ16adj : ‖φ16adj‖ = 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (h16 : ∀ ψ : Ket 2, ketNorm ((circuitOperator w16 - φ16 • GateSet.phase16) *ᵥ ψ) ≤ δ * ketNorm ψ)
    (h16adj : ∀ ψ : Ket 2, ketNorm ((circuitOperator w16adj - φ16adj • GateSet.phase16ᴴ) *ᵥ ψ) ≤ δ * ketNorm ψ)
    (l : List (Placed q GateSet.nine.Gate))
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords 2) .one), .data (.vec q .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((2 * 256) * (2 * 256)) .one),
       .data (.vec ((2 * 256) * (2 * 256)) .one),
       .data (.vec (g * (2 * 256)) .one),
       .data (.vec (2 * 256) .one),
       .data (.vec (K * (2 * 256)) .one)] [])
    (extractFn : (Fin (mlkemFullPubKeyWords 2) → Crypto.Word) → (Fin q → Crypto.Word) →
      (Fin (R_gf2 * W_gf2) → Crypto.Word) ×
      (Fin ((2 * 256) * (2 * 256)) → Crypto.Word) ×
      (Fin ((2 * 256) * (2 * 256)) → Crypto.Word) ×
      (Fin (g * (2 * 256)) → Crypto.Word) ×
      (Fin (2 * 256) → Crypto.Word) ×
      (Fin (K * (2 * 256)) → Crypto.Word))
    (hextract : ∀ pk meas w0,
      extract.den (pk, meas, ()) w0 =
        .done (let res := extractFn pk meas
               (res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2, ())))
    (hT_sym :
      let stage2_empty := compileLoadedPlacedEpisode q (mlkemPubKeyBitLen 2) hq hm []
      let M_stub := mlkemDirectFullSolverMain 2 g K R R_gf2 W_gf2 q (by decide) hR_gf2 hW_gf2 .skip .skip
      ∀ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
        M_stub.code.overhead + (Prog.wt 256 + Prog.wt 2) + M_stub.cost Arity.empty.withCoin.prices +
        (stage2_empty.code E_s2).overhead + stage2_empty.cost Arity.empty.withCoin.prices E_s2 B_s2 +
        (extract.code E_ex).overhead + extract.cost Arity.empty.withCoin.prices E_ex B_ex +
        14 * (max 15 B * l.length) ≤ T)
    (hideal : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) →
      let pk : Fin (mlkemFullPubKeyWords 2) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' := (den_mlkemParsePubKeyQProc_done 2 (by decide) pk (fun _ => 0) (fun _ => 0)).choose
      let t' := (den_mlkemParsePubKeyQProc_done 2 (by decide) pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
      2 / 3 + 2 * ((l.length : ℝ) * δ) ≤ ∑ x : BitVec q,
        ‖(circuitOperator l *ᵥ basisKet (bitsOfWordsMask q (mlkemPubKeyBitLen 2) (packPubKeyBits64 2 A' t'))) x‖ ^ 2 *
          (if Stage34DecodableTuple g K R R_gf2 W_gf2 key
              (extractFn pk (fun i => bitW (x.getLsbD i.val))) then (1 : ℝ) else 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
        { time := T, qubits := Q, space := T,
          depth := mlkemPubKeyBitLen 2 + (expandPlacedList (nineApproxWord w16 w16adj) l).length,
          queries := 0 }
        Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329)
        (told := [256, 2]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) := by
  refine mlkem512_directFullSolver_of_nine_circuit g K R R_gf2 W_gf2 q B T hR_gf2 hW_gf2 hK hR hq hm
    w16 w16adj hw16 hw16adj φ16 φ16adj hφ16 hφ16adj δ hδ h16 h16adj l extract extractFn hextract ?_ hideal
  obtain ⟨E_s2, E_ex, B_s2, B_ex, hrun⟩ :=
    mlkemDirectFullSolverMain_placed_runtime_le_fourteen 2 g K R R_gf2 W_gf2 q (by decide) hR_gf2 hW_gf2
      hq hqw hm (expandPlacedList (nineApproxWord w16 w16adj) l) extract Arity.empty.withCoin.prices
  have hlen : (expandPlacedList (nineApproxWord w16 w16adj) l).length ≤ max 15 B * l.length :=
    (ketNorm_expandNine_approx w16 w16adj hw16 hw16adj φ16 φ16adj hφ16 hφ16adj δ hδ h16 h16adj l).1
  have hsym := hT_sym E_s2 E_ex B_s2 B_ex
  have hmul : 14 * (expandPlacedList (nineApproxWord w16 w16adj) l).length ≤ 14 * (max 15 B * l.length) :=
    Nat.mul_le_mul_left 14 hlen
  exact hrun.trans (by omega)

/-- **ML-KEM-768 Symbolic-Budget `QL.GateSet.nine` Circuit Plug-In**. -/
theorem mlkem768_directFullSolver_of_nine_symbolic (g K R R_gf2 W_gf2 q B T : ℕ)
    (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (hq : 0 < q) (hqw : q < maxWord) (hm : mlkemPubKeyBitLen 3 ≤ q)
    (w16 w16adj : List (Placed 2 Crypto.Gate))
    (hw16 : w16.length ≤ B) (hw16adj : w16adj.length ≤ B)
    (φ16 φ16adj : ℂ) (hφ16 : ‖φ16‖ = 1) (hφ16adj : ‖φ16adj‖ = 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (h16 : ∀ ψ : Ket 2, ketNorm ((circuitOperator w16 - φ16 • GateSet.phase16) *ᵥ ψ) ≤ δ * ketNorm ψ)
    (h16adj : ∀ ψ : Ket 2, ketNorm ((circuitOperator w16adj - φ16adj • GateSet.phase16ᴴ) *ᵥ ψ) ≤ δ * ketNorm ψ)
    (l : List (Placed q GateSet.nine.Gate))
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords 3) .one), .data (.vec q .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((3 * 256) * (3 * 256)) .one),
       .data (.vec ((3 * 256) * (3 * 256)) .one),
       .data (.vec (g * (3 * 256)) .one),
       .data (.vec (3 * 256) .one),
       .data (.vec (K * (3 * 256)) .one)] [])
    (extractFn : (Fin (mlkemFullPubKeyWords 3) → Crypto.Word) → (Fin q → Crypto.Word) →
      (Fin (R_gf2 * W_gf2) → Crypto.Word) ×
      (Fin ((3 * 256) * (3 * 256)) → Crypto.Word) ×
      (Fin ((3 * 256) * (3 * 256)) → Crypto.Word) ×
      (Fin (g * (3 * 256)) → Crypto.Word) ×
      (Fin (3 * 256) → Crypto.Word) ×
      (Fin (K * (3 * 256)) → Crypto.Word))
    (hextract : ∀ pk meas w0,
      extract.den (pk, meas, ()) w0 =
        .done (let res := extractFn pk meas
               (res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2, ())))
    (hT_sym :
      let stage2_empty := compileLoadedPlacedEpisode q (mlkemPubKeyBitLen 3) hq hm []
      let M_stub := mlkemDirectFullSolverMain 3 g K R R_gf2 W_gf2 q (by decide) hR_gf2 hW_gf2 .skip .skip
      ∀ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
        M_stub.code.overhead + (Prog.wt 256 + Prog.wt 3) + M_stub.cost Arity.empty.withCoin.prices +
        (stage2_empty.code E_s2).overhead + stage2_empty.cost Arity.empty.withCoin.prices E_s2 B_s2 +
        (extract.code E_ex).overhead + extract.cost Arity.empty.withCoin.prices E_ex B_ex +
        14 * (max 15 B * l.length) ≤ T)
    (hideal : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e) →
      let pk : Fin (mlkemFullPubKeyWords 3) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' := (den_mlkemParsePubKeyQProc_done 3 (by decide) pk (fun _ => 0) (fun _ => 0)).choose
      let t' := (den_mlkemParsePubKeyQProc_done 3 (by decide) pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
      2 / 3 + 2 * ((l.length : ℝ) * δ) ≤ ∑ x : BitVec q,
        ‖(circuitOperator l *ᵥ basisKet (bitsOfWordsMask q (mlkemPubKeyBitLen 3) (packPubKeyBits64 3 A' t'))) x‖ ^ 2 *
          (if Stage34DecodableTuple g K R R_gf2 W_gf2 key
              (extractFn pk (fun i => bitW (x.getLsbD i.val))) then (1 : ℝ) else 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 3]
        { time := T, qubits := Q, space := T,
          depth := mlkemPubKeyBitLen 3 + (expandPlacedList (nineApproxWord w16 w16adj) l).length,
          queries := 0 }
        Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329)
        (told := [256, 3]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) := by
  refine mlkem768_directFullSolver_of_nine_circuit g K R R_gf2 W_gf2 q B T hR_gf2 hW_gf2 hK hR hq hm
    w16 w16adj hw16 hw16adj φ16 φ16adj hφ16 hφ16adj δ hδ h16 h16adj l extract extractFn hextract ?_ hideal
  obtain ⟨E_s2, E_ex, B_s2, B_ex, hrun⟩ :=
    mlkemDirectFullSolverMain_placed_runtime_le_fourteen 3 g K R R_gf2 W_gf2 q (by decide) hR_gf2 hW_gf2
      hq hqw hm (expandPlacedList (nineApproxWord w16 w16adj) l) extract Arity.empty.withCoin.prices
  have hlen : (expandPlacedList (nineApproxWord w16 w16adj) l).length ≤ max 15 B * l.length :=
    (ketNorm_expandNine_approx w16 w16adj hw16 hw16adj φ16 φ16adj hφ16 hφ16adj δ hδ h16 h16adj l).1
  have hsym := hT_sym E_s2 E_ex B_s2 B_ex
  have hmul : 14 * (expandPlacedList (nineApproxWord w16 w16adj) l).length ≤ 14 * (max 15 B * l.length) :=
    Nat.mul_le_mul_left 14 hlen
  exact hrun.trans (by omega)

/-- **ML-KEM-1024 Symbolic-Budget `QL.GateSet.nine` Circuit Plug-In**. -/
theorem mlkem1024_directFullSolver_of_nine_symbolic (g K R R_gf2 W_gf2 q B T : ℕ)
    (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (hq : 0 < q) (hqw : q < maxWord) (hm : mlkemPubKeyBitLen 4 ≤ q)
    (w16 w16adj : List (Placed 2 Crypto.Gate))
    (hw16 : w16.length ≤ B) (hw16adj : w16adj.length ≤ B)
    (φ16 φ16adj : ℂ) (hφ16 : ‖φ16‖ = 1) (hφ16adj : ‖φ16adj‖ = 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (h16 : ∀ ψ : Ket 2, ketNorm ((circuitOperator w16 - φ16 • GateSet.phase16) *ᵥ ψ) ≤ δ * ketNorm ψ)
    (h16adj : ∀ ψ : Ket 2, ketNorm ((circuitOperator w16adj - φ16adj • GateSet.phase16ᴴ) *ᵥ ψ) ≤ δ * ketNorm ψ)
    (l : List (Placed q GateSet.nine.Gate))
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords 4) .one), .data (.vec q .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((4 * 256) * (4 * 256)) .one),
       .data (.vec ((4 * 256) * (4 * 256)) .one),
       .data (.vec (g * (4 * 256)) .one),
       .data (.vec (4 * 256) .one),
       .data (.vec (K * (4 * 256)) .one)] [])
    (extractFn : (Fin (mlkemFullPubKeyWords 4) → Crypto.Word) → (Fin q → Crypto.Word) →
      (Fin (R_gf2 * W_gf2) → Crypto.Word) ×
      (Fin ((4 * 256) * (4 * 256)) → Crypto.Word) ×
      (Fin ((4 * 256) * (4 * 256)) → Crypto.Word) ×
      (Fin (g * (4 * 256)) → Crypto.Word) ×
      (Fin (4 * 256) → Crypto.Word) ×
      (Fin (K * (4 * 256)) → Crypto.Word))
    (hextract : ∀ pk meas w0,
      extract.den (pk, meas, ()) w0 =
        .done (let res := extractFn pk meas
               (res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2, ())))
    (hT_sym :
      let stage2_empty := compileLoadedPlacedEpisode q (mlkemPubKeyBitLen 4) hq hm []
      let M_stub := mlkemDirectFullSolverMain 4 g K R R_gf2 W_gf2 q (by decide) hR_gf2 hW_gf2 .skip .skip
      ∀ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
        M_stub.code.overhead + (Prog.wt 256 + Prog.wt 4) + M_stub.cost Arity.empty.withCoin.prices +
        (stage2_empty.code E_s2).overhead + stage2_empty.cost Arity.empty.withCoin.prices E_s2 B_s2 +
        (extract.code E_ex).overhead + extract.cost Arity.empty.withCoin.prices E_ex B_ex +
        14 * (max 15 B * l.length) ≤ T)
    (hideal : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329,
      MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e) →
      let pk : Fin (mlkemFullPubKeyWords 4) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' := (den_mlkemParsePubKeyQProc_done 4 (by decide) pk (fun _ => 0) (fun _ => 0)).choose
      let t' := (den_mlkemParsePubKeyQProc_done 4 (by decide) pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
      2 / 3 + 2 * ((l.length : ℝ) * δ) ≤ ∑ x : BitVec q,
        ‖(circuitOperator l *ᵥ basisKet (bitsOfWordsMask q (mlkemPubKeyBitLen 4) (packPubKeyBits64 4 A' t'))) x‖ ^ 2 *
          (if Stage34DecodableTuple g K R R_gf2 W_gf2 key
              (extractFn pk (fun i => bitW (x.getLsbD i.val))) then (1 : ℝ) else 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329).ar.withCoin [256, 4]
        { time := T, qubits := Q, space := T,
          depth := mlkemPubKeyBitLen 4 + (expandPlacedList (nineApproxWord w16 w16adj) l).length,
          queries := 0 }
        Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329)
        (told := [256, 4]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) := by
  refine mlkem1024_directFullSolver_of_nine_circuit g K R R_gf2 W_gf2 q B T hR_gf2 hW_gf2 hK hR hq hm
    w16 w16adj hw16 hw16adj φ16 φ16adj hφ16 hφ16adj δ hδ h16 h16adj l extract extractFn hextract ?_ hideal
  obtain ⟨E_s2, E_ex, B_s2, B_ex, hrun⟩ :=
    mlkemDirectFullSolverMain_placed_runtime_le_fourteen 4 g K R R_gf2 W_gf2 q (by decide) hR_gf2 hW_gf2
      hq hqw hm (expandPlacedList (nineApproxWord w16 w16adj) l) extract Arity.empty.withCoin.prices
  have hlen : (expandPlacedList (nineApproxWord w16 w16adj) l).length ≤ max 15 B * l.length :=
    (ketNorm_expandNine_approx w16 w16adj hw16 hw16adj φ16 φ16adj hφ16 hφ16adj δ hδ h16 h16adj l).1
  have hsym := hT_sym E_s2 E_ex B_s2 B_ex
  have hmul : 14 * (expandPlacedList (nineApproxWord w16 w16adj) l).length ≤ 14 * (max 15 B * l.length) :=
    Nat.mul_le_mul_left 14 hlen
  exact hrun.trans (by omega)

end QL.MLKEMn256
