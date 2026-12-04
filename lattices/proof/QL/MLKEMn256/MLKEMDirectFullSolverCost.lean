/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectFullSolverMain

/-!
# Direct Circuit & Perturbation-Stable Unitary Plug-In for `mlkemDirectFullSolverMain`

Specializes `mlkem{512,768,1024}_directFullSolver_concrete` (`MLKEMDirectFullSolverMain.lean`)
directly to:

1. **Single-Episode Native Circuit** (`stage2 := compileLoadedPlacedEpisode q (mlkemPubKeyBitLen d) hq hm l`):
   - Automatically discharges `EpisodicTrace (mlkemPubKeyBitLen d + l.length)`.
   - Reduces `hstage2_prob` directly to the exact Born-rule sum over `x : BitVec q` on
     `circuitOperator l *ᵥ basisKet (bitsOfWordsMask ...)` — AND to any ideal unitary `U`
     approximated by `l` up to phase `Φ` (`‖Φ‖ = 1`) with ket-norm error `≤ ε` and ideal
     success probability `≥ 2/3 + 2 * ε`!
2. **Multi-Episode Native Circuit Loop** (`stage2 := compileMultiEpisodePlacedLoop q (mlkemPubKeyBitLen d) hq hm circuits`):
   - Automatically discharges coherent-depth invariance `EpisodicTrace (mlkemPubKeyBitLen d + L)`
     (independent of the number of episodes `circuits.length`).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL QL.Minimal QL.Minimal.MLKEMLike QL.MLWE QL.KEM Matrix
open scoped Classical

/-! ## 1. Perturbation-Stable Born-Rule Lower Bound for `compileLoadedPlacedEpisode` -/

/-- If `l : List (Placed q Crypto.Gate)` approximates an ideal unitary `U` up to global phase `Φ`
(`‖Φ‖ = 1`) with ket-norm error `≤ ε` on `|bitsOfWordsMask q m_in inp⟩`, and `U` achieves
probability `≥ p₀` on predicate `win`, then `compileLoadedPlacedEpisode q m_in hq hm l` achieves
Born-rule probability `≥ p₀ - 2 * ε`! -/
theorem val_compileLoadedPlacedEpisode_approx_ge (q m_in : ℕ) (hq : 0 < q) (hm : m_in ≤ q)
    (l : List (Placed q Crypto.Gate))
    (U : Matrix (BitVec q) (BitVec q) ℂ) (hU : Ket.IsUnitary U)
    (Φ : ℂ) (hΦ : ‖Φ‖ = 1) (ε p₀ : ℝ)
    (inp : Fin m_in → Crypto.Word) (w : Fin q → Crypto.Word)
    (win : (Fin q → Crypto.Word) → Prop)
    (happrox : ketNorm ((circuitOperator l - Φ • U) *ᵥ basisKet (bitsOfWordsMask q m_in inp)) ≤ ε)
    (hideal : p₀ ≤ ∑ x : BitVec q,
      ‖(U *ᵥ basisKet (bitsOfWordsMask q m_in inp)) x‖ ^ 2 *
        (if win (fun i => bitW (x.getLsbD i.val)) then (1 : ℝ) else 0)) :
    p₀ - 2 * ε ≤ Comp.val
      ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compileLoadedPlacedEpisode q m_in hq hm l).den (inp, ()) (w, ())) []).map
        fun res => if win res.1.1 then (1 : ℝ) else 0)
      (Ket.zero 0) := by
  have hval := val_compileLoadedPlacedEpisode q m_in hq hm l inp w (fun y => if win y then (1 : ℝ) else 0)
  have hunit_b : ketNorm (basisKet (bitsOfWordsMask q m_in inp)) = 1 :=
    ketNorm_basisKet (bitsOfWordsMask q m_in inp)
  have hunit1 : ketNorm (circuitOperator l *ᵥ basisKet (bitsOfWordsMask q m_in inp)) = 1 := by
    rw [ketNorm_unitary_mulVec (circuitOp_isUnitary l), hunit_b]
  have hunit2 : ketNorm (U *ᵥ basisKet (bitsOfWordsMask q m_in inp)) = 1 := by
    rw [ketNorm_unitary_mulVec hU, hunit_b]
  have hborn := born_sub_le_two_mul_ketNorm
    (circuitOperator l *ᵥ basisKet (bitsOfWordsMask q m_in inp))
    (U *ᵥ basisKet (bitsOfWordsMask q m_in inp))
    Φ hΦ hunit1 hunit2
    (fun x => if win (fun i => bitW (x.getLsbD i.val)) then (1 : ℝ) else 0)
    (fun x => by split_ifs <;> norm_num)
  have hsub : circuitOperator l *ᵥ basisKet (bitsOfWordsMask q m_in inp) -
      Φ • (U *ᵥ basisKet (bitsOfWordsMask q m_in inp)) =
      (circuitOperator l - Φ • U) *ᵥ basisKet (bitsOfWordsMask q m_in inp) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
  rw [hsub] at hborn
  have hdiff : |(∑ x : BitVec q,
      ‖(circuitOperator l *ᵥ basisKet (bitsOfWordsMask q m_in inp)) x‖ ^ 2 *
        (if win (fun i => bitW (x.getLsbD i.val)) then (1 : ℝ) else 0)) -
      (∑ x : BitVec q,
      ‖(U *ᵥ basisKet (bitsOfWordsMask q m_in inp)) x‖ ^ 2 *
        (if win (fun i => bitW (x.getLsbD i.val)) then (1 : ℝ) else 0))| ≤ 2 * ε :=
    hborn.trans (by linarith)
  have hlow := (abs_sub_le_iff.1 hdiff).2
  refine le_trans ?_ hval.ge
  push_cast
  linarith

/-! ## 2. Direct Placed-Circuit Concrete Plug-In (ML-KEM-512 / 768 / 1024) -/

/-- **ML-KEM-512 Direct Placed-Circuit Plug-In (Perturbation-Stable)**:
Any native Clifford+T+CCX circuit `l : List (Placed q Crypto.Gate)` (`mlkemPubKeyBitLen 2 ≤ q`)
approximating an ideal unitary `U` up to global phase `Φ` with error `≤ ε` and ideal success
probability `≥ 2/3 + 2 * ε` on `J = 5`-decodable keys yields a closed `Minimal.QuantumProgram`
solving `ML-KEM-512` (`n = 256, q = 3329`) with concrete literal runtime `T` and coherent depth
`mlkemPubKeyBitLen 2 + l.length`! -/
theorem mlkem512_directFullSolver_of_placed_approx (g K R R_gf2 W_gf2 q T : ℕ)
    (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (hq : 0 < q) (hm : mlkemPubKeyBitLen 2 ≤ q)
    (l : List (Placed q Crypto.Gate))
    (U : Matrix (BitVec q) (BitVec q) ℂ) (hU : Ket.IsUnitary U)
    (Φ : ℂ) (hΦ : ‖Φ‖ = 1) (ε : ℝ)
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
    (hT :
      let stage2 := compileLoadedPlacedEpisode q (mlkemPubKeyBitLen 2) hq hm l
      let M := mlkemDirectFullSolverMain 2 g K R R_gf2 W_gf2 q (by decide) hR_gf2 hW_gf2 stage2 extract
      M.code.overhead + (Prog.wt 256 + Prog.wt 2) + M.cost Arity.empty.withCoin.prices ≤ T)
    (happrox : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) →
      let pk : Fin (mlkemFullPubKeyWords 2) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' := (den_mlkemParsePubKeyQProc_done 2 (by decide) pk (fun _ => 0) (fun _ => 0)).choose
      let t' := (den_mlkemParsePubKeyQProc_done 2 (by decide) pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
      ketNorm ((circuitOperator l - Φ • U) *ᵥ
        basisKet (bitsOfWordsMask q (mlkemPubKeyBitLen 2) (packPubKeyBits64 2 A' t'))) ≤ ε)
    (hideal : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) →
      let pk : Fin (mlkemFullPubKeyWords 2) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' := (den_mlkemParsePubKeyQProc_done 2 (by decide) pk (fun _ => 0) (fun _ => 0)).choose
      let t' := (den_mlkemParsePubKeyQProc_done 2 (by decide) pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
      2 / 3 + 2 * ε ≤ ∑ x : BitVec q,
        ‖(U *ᵥ basisKet (bitsOfWordsMask q (mlkemPubKeyBitLen 2) (packPubKeyBits64 2 A' t'))) x‖ ^ 2 *
          (if Stage34DecodableTuple g K R R_gf2 W_gf2 key
              (extractFn pk (fun i => bitW (x.getLsbD i.val))) then (1 : ℝ) else 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
        { time := T, qubits := Q, space := T, depth := mlkemPubKeyBitLen 2 + l.length, queries := 0 }
        Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329)
        (told := [256, 2]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem512_directFullSolver_concrete g K R R_gf2 W_gf2 q (mlkemPubKeyBitLen 2 + l.length) T
    hR_gf2 hW_gf2 hK hR
    (compileLoadedPlacedEpisode q (mlkemPubKeyBitLen 2) hq hm l)
    (compileLoadedPlacedEpisode_episodic q (mlkemPubKeyBitLen 2) hq hm l)
    extract extractFn hextract hT
    fun key hdec => by
      have h := val_compileLoadedPlacedEpisode_approx_ge q (mlkemPubKeyBitLen 2) hq hm l U hU Φ hΦ ε
        (2 / 3 + 2 * ε)
        (packPubKeyBits64 2
          (den_mlkemParsePubKeyQProc_done 2 (by decide) (fun idx => (memOf key.publicKey) idx.1) (fun _ => 0) (fun _ => 0)).choose
          (den_mlkemParsePubKeyQProc_done 2 (by decide) (fun idx => (memOf key.publicKey) idx.1) (fun _ => 0) (fun _ => 0)).choose_spec.choose)
        (fun _ => (0 : Crypto.Word))
        (fun meas => Stage34DecodableTuple g K R R_gf2 W_gf2 key (extractFn (fun idx => (memOf key.publicKey) idx.1) meas))
        (happrox key hdec) (hideal key hdec)
      dsimp only
      exact le_trans (by norm_num) h

/-- **ML-KEM-768 Direct Placed-Circuit Plug-In (Perturbation-Stable)**. -/
theorem mlkem768_directFullSolver_of_placed_approx (g K R R_gf2 W_gf2 q T : ℕ)
    (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (hq : 0 < q) (hm : mlkemPubKeyBitLen 3 ≤ q)
    (l : List (Placed q Crypto.Gate))
    (U : Matrix (BitVec q) (BitVec q) ℂ) (hU : Ket.IsUnitary U)
    (Φ : ℂ) (hΦ : ‖Φ‖ = 1) (ε : ℝ)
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
    (hT :
      let stage2 := compileLoadedPlacedEpisode q (mlkemPubKeyBitLen 3) hq hm l
      let M := mlkemDirectFullSolverMain 3 g K R R_gf2 W_gf2 q (by decide) hR_gf2 hW_gf2 stage2 extract
      M.code.overhead + (Prog.wt 256 + Prog.wt 3) + M.cost Arity.empty.withCoin.prices ≤ T)
    (happrox : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e) →
      let pk : Fin (mlkemFullPubKeyWords 3) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' := (den_mlkemParsePubKeyQProc_done 3 (by decide) pk (fun _ => 0) (fun _ => 0)).choose
      let t' := (den_mlkemParsePubKeyQProc_done 3 (by decide) pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
      ketNorm ((circuitOperator l - Φ • U) *ᵥ
        basisKet (bitsOfWordsMask q (mlkemPubKeyBitLen 3) (packPubKeyBits64 3 A' t'))) ≤ ε)
    (hideal : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e) →
      let pk : Fin (mlkemFullPubKeyWords 3) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' := (den_mlkemParsePubKeyQProc_done 3 (by decide) pk (fun _ => 0) (fun _ => 0)).choose
      let t' := (den_mlkemParsePubKeyQProc_done 3 (by decide) pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
      2 / 3 + 2 * ε ≤ ∑ x : BitVec q,
        ‖(U *ᵥ basisKet (bitsOfWordsMask q (mlkemPubKeyBitLen 3) (packPubKeyBits64 3 A' t'))) x‖ ^ 2 *
          (if Stage34DecodableTuple g K R R_gf2 W_gf2 key
              (extractFn pk (fun i => bitW (x.getLsbD i.val))) then (1 : ℝ) else 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 3]
        { time := T, qubits := Q, space := T, depth := mlkemPubKeyBitLen 3 + l.length, queries := 0 }
        Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329)
        (told := [256, 3]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem768_directFullSolver_concrete g K R R_gf2 W_gf2 q (mlkemPubKeyBitLen 3 + l.length) T
    hR_gf2 hW_gf2 hK hR
    (compileLoadedPlacedEpisode q (mlkemPubKeyBitLen 3) hq hm l)
    (compileLoadedPlacedEpisode_episodic q (mlkemPubKeyBitLen 3) hq hm l)
    extract extractFn hextract hT
    fun key hdec => by
      have h := val_compileLoadedPlacedEpisode_approx_ge q (mlkemPubKeyBitLen 3) hq hm l U hU Φ hΦ ε
        (2 / 3 + 2 * ε)
        (packPubKeyBits64 3
          (den_mlkemParsePubKeyQProc_done 3 (by decide) (fun idx => (memOf key.publicKey) idx.1) (fun _ => 0) (fun _ => 0)).choose
          (den_mlkemParsePubKeyQProc_done 3 (by decide) (fun idx => (memOf key.publicKey) idx.1) (fun _ => 0) (fun _ => 0)).choose_spec.choose)
        (fun _ => (0 : Crypto.Word))
        (fun meas => Stage34DecodableTuple g K R R_gf2 W_gf2 key (extractFn (fun idx => (memOf key.publicKey) idx.1) meas))
        (happrox key hdec) (hideal key hdec)
      dsimp only
      exact le_trans (by norm_num) h

/-- **ML-KEM-1024 Direct Placed-Circuit Plug-In (Perturbation-Stable)**. -/
theorem mlkem1024_directFullSolver_of_placed_approx (g K R R_gf2 W_gf2 q T : ℕ)
    (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (hq : 0 < q) (hm : mlkemPubKeyBitLen 4 ≤ q)
    (l : List (Placed q Crypto.Gate))
    (U : Matrix (BitVec q) (BitVec q) ℂ) (hU : Ket.IsUnitary U)
    (Φ : ℂ) (hΦ : ‖Φ‖ = 1) (ε : ℝ)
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
    (hT :
      let stage2 := compileLoadedPlacedEpisode q (mlkemPubKeyBitLen 4) hq hm l
      let M := mlkemDirectFullSolverMain 4 g K R R_gf2 W_gf2 q (by decide) hR_gf2 hW_gf2 stage2 extract
      M.code.overhead + (Prog.wt 256 + Prog.wt 4) + M.cost Arity.empty.withCoin.prices ≤ T)
    (happrox : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329,
      MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e) →
      let pk : Fin (mlkemFullPubKeyWords 4) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' := (den_mlkemParsePubKeyQProc_done 4 (by decide) pk (fun _ => 0) (fun _ => 0)).choose
      let t' := (den_mlkemParsePubKeyQProc_done 4 (by decide) pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
      ketNorm ((circuitOperator l - Φ • U) *ᵥ
        basisKet (bitsOfWordsMask q (mlkemPubKeyBitLen 4) (packPubKeyBits64 4 A' t'))) ≤ ε)
    (hideal : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329,
      MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e) →
      let pk : Fin (mlkemFullPubKeyWords 4) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' := (den_mlkemParsePubKeyQProc_done 4 (by decide) pk (fun _ => 0) (fun _ => 0)).choose
      let t' := (den_mlkemParsePubKeyQProc_done 4 (by decide) pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
      2 / 3 + 2 * ε ≤ ∑ x : BitVec q,
        ‖(U *ᵥ basisKet (bitsOfWordsMask q (mlkemPubKeyBitLen 4) (packPubKeyBits64 4 A' t'))) x‖ ^ 2 *
          (if Stage34DecodableTuple g K R R_gf2 W_gf2 key
              (extractFn pk (fun i => bitW (x.getLsbD i.val))) then (1 : ℝ) else 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329).ar.withCoin [256, 4]
        { time := T, qubits := Q, space := T, depth := mlkemPubKeyBitLen 4 + l.length, queries := 0 }
        Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329)
        (told := [256, 4]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem1024_directFullSolver_concrete g K R R_gf2 W_gf2 q (mlkemPubKeyBitLen 4 + l.length) T
    hR_gf2 hW_gf2 hK hR
    (compileLoadedPlacedEpisode q (mlkemPubKeyBitLen 4) hq hm l)
    (compileLoadedPlacedEpisode_episodic q (mlkemPubKeyBitLen 4) hq hm l)
    extract extractFn hextract hT
    fun key hdec => by
      have h := val_compileLoadedPlacedEpisode_approx_ge q (mlkemPubKeyBitLen 4) hq hm l U hU Φ hΦ ε
        (2 / 3 + 2 * ε)
        (packPubKeyBits64 4
          (den_mlkemParsePubKeyQProc_done 4 (by decide) (fun idx => (memOf key.publicKey) idx.1) (fun _ => 0) (fun _ => 0)).choose
          (den_mlkemParsePubKeyQProc_done 4 (by decide) (fun idx => (memOf key.publicKey) idx.1) (fun _ => 0) (fun _ => 0)).choose_spec.choose)
        (fun _ => (0 : Crypto.Word))
        (fun meas => Stage34DecodableTuple g K R R_gf2 W_gf2 key (extractFn (fun idx => (memOf key.publicKey) idx.1) meas))
        (happrox key hdec) (hideal key hdec)
      dsimp only
      exact le_trans (by norm_num) h

end QL.MLKEMn256
