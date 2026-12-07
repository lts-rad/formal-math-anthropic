/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectUniqueCheck
public import QL.MLKEMn256.MLKEMDirectStage3Correct
import QL.MLKEMn256.MLKEMFilterVerify

/-!
# Good-Keys Full-Solver Lifts, Box+Norm Candidate Verifier (`mlkemCheckCandBoxQProc`), & Unconditional `hunique_box`

Closes the **GoodKeys + UniqueCheck + `hunique`** gap cleanly across ML-KEM-512, ML-KEM-768, and
ML-KEM-1024 without modifying any existing module signatures:

1. **Joint `Decodable ∧ Unique` Full-Solver Lifts**:
   - `mlkem512_resourceBounded_of_good_key_den`, `mlkem768_resourceBounded_of_good_key_den`,
     `mlkem1024_resourceBounded_of_good_key_den`
   - `mlkem512_concrete_of_good_key_body_val`, `mlkem768_concrete_of_good_key_body_val`,
     `mlkem1024_concrete_of_good_key_body_val`
   - **`mlkem512_directFullSolver_of_good_key`**, **`mlkem768_directFullSolver_of_good_key`**,
     **`mlkem1024_directFullSolver_of_good_key`**: identical to `mlkem{512,768,1024}_directFullSolver_concrete`
     (`MLKEMDirectFullSolverMain.lean`) except `hstage2_prob` receives BOTH
     `MLWE.Decodable 1 γ₀ (√R) (matrixOf key.A) (polys key.s) (polys key.e)` AND
     `UniqueAtBall512` (512) / `UniqueAt 2 2` (768/1024) via
     `mlkem{512,768,1024}_forAllButFraction_decodable_and_unique`.

2. **Executable Box + Norm Candidate Verifier (`mlkemCheckCandBoxQProc`)**:
   - Pure specification **`checkCandBoxProp d η₁ R A_mat t_vec cand`** asserting:
     `(∀ idx, (absSmallWord (cand idx)).toNat ≤ η₁) ∧ (∀ i j, (checkResidualInt d A_mat t_vec cand i j).natAbs ≤ η₁) ∧ checkNorm3329Nat d A_mat t_vec cand ≤ R`.
   - Executable `Crypto.Lang` procedure **`mlkemCheckCandBoxQProc d η₁ R`** over
     `Arity.empty.withCoin.qsig` checking BOTH `|s'| ≤ η₁`, `|e'| ≤ η₁`, AND `checkNorm3329Nat ≤ R`,
     with exact unconditional denotation **`den_mlkemCheckCandBoxQProc`** (for all `d ≤ 4`,
     `η₁ ≤ 3`, `R < 2^64`, and arbitrary `cand : Fin (d * 256) → Crypto.Word`).

3. **Unconditional `hunique_box` Discharge for ML-KEM-512 / 768 / 1024**:
   - **`parsedAFlat_eq_keyAMat`** & **`parsedTOfPk_eq_keyTVec`**: exact equality between parsed
     public-key arrays from `memOf key.publicKey` and `(keyAMat key, keyTVec key)`.
   - **`checkCandBoxProp_keySecretWords_of_decodable`**: on every `Decodable` key, the true secret
     `keySecretWords key` passes `checkCandBoxProp`.
   - **`mlkem512_hunique_box`** (`η₁ = 3, R = 1785`), **`mlkem768_hunique_box`** (`η₁ = 2, R = 1775`),
     and **`mlkem1024_hunique_box`** (`η₁ = 2, R = 2215`), plus full equivalences
     **`mlkem{512,768,1024}_checkCandBoxProp_iff_of_good_key`** directly from `Decodable ∧ UniqueAt*`.

4. **Executable Box Candidate-List Selector (`mlkemSelectValidCandBoxProc`)**:
   - Scans `L` candidates using `mlkemCheckCandBoxQProc d η₁ R` with proved denotation
     **`den_mlkemSelectValidCandBoxProc`** and unconditional good-key recovery theorems
     **`selectFirstCand_box_eq_keySecret_of_hit_{512,768,1024}`**.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL QL.Minimal QL.Minimal.MLKEMLike QL.MLWE QL.KEM Matrix
open scoped Classical BigOperators

/-! ## 1. Joint `Decodable ∧ Unique` Full-Solver Lift Theorems -/

private lemma forAllButFraction_mono_good {α : Type} [Fintype α] {f : ℝ} {P Q : α → Prop}
    (hP : Minimal.ForAllButFraction f P) (himp : ∀ x, P x → Q x) :
    Minimal.ForAllButFraction f Q := by
  unfold Minimal.ForAllButFraction at hP ⊢
  refine le_trans ?_ hP
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Nat.cast_le.2 (Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact fun hp => hx (himp x hp))

/-- **ML-KEM-512 Concrete Resource-Bounded Constructor from `Decodable ∧ UniqueAtBall512` Denotation**. -/
theorem mlkem512_resourceBounded_of_good_key_den (D T : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 2))
    (hepisodic : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace D es)
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt 2) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hden : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) →
      UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e) →
      2 / 3 ≤ Problem.prob (A := Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329) key 0
        ((M.den (memOf key.publicKey)).map
          (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).outLen))) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329)
        (told := [256, 2]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem_resourceBounded_of_main_den ⟨2, 3, 2, 10, 4⟩ D T M hepisodic hT
    (forAllButFraction_mono_good mlkem512_forAllButFraction_decodable_and_unique
      fun key ⟨hdec, huniq⟩ => hden key hdec huniq)

/-- **ML-KEM-768 Concrete Resource-Bounded Constructor from `Decodable ∧ UniqueAt 2 2` Denotation**. -/
theorem mlkem768_resourceBounded_of_good_key_den (D T : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 3))
    (hepisodic : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace D es)
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt 3) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hden : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e) →
      UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e) →
      2 / 3 ≤ Problem.prob (A := Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329) key 0
        ((M.den (memOf key.publicKey)).map
          (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329).outLen))) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 3]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329)
        (told := [256, 3]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem_resourceBounded_of_main_den ⟨3, 2, 2, 10, 4⟩ D T M hepisodic hT
    (forAllButFraction_mono_good mlkem768_forAllButFraction_decodable_and_unique
      fun key ⟨hdec, huniq⟩ => hden key hdec huniq)

/-- **ML-KEM-1024 Concrete Resource-Bounded Constructor from `Decodable ∧ UniqueAt 2 2` Denotation**. -/
theorem mlkem1024_resourceBounded_of_good_key_den (D T : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 4))
    (hepisodic : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace D es)
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt 4) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hden : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329,
      MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e) →
      UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e) →
      2 / 3 ≤ Problem.prob (A := Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329) key 0
        ((M.den (memOf key.publicKey)).map
          (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329).outLen))) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329).ar.withCoin [256, 4]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329)
        (told := [256, 4]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem_resourceBounded_of_main_den ⟨4, 2, 2, 11, 5⟩ D T M hepisodic hT
    (forAllButFraction_mono_good mlkem1024_forAllButFraction_decodable_and_unique
      fun key ⟨hdec, huniq⟩ => hden key hdec huniq)

/-- **ML-KEM-512 Top-Down `body.den` Target Supplying `Decodable ∧ UniqueAtBall512`**. -/
theorem mlkem512_concrete_of_good_key_body_val (D T : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 2))
    (hepisodic : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace D es)
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt 2) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hval : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) →
      UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e) →
      2 / 3 ≤ Comp.val
        ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (M.body.den (M.layout.readR (memOf key.publicKey)) (M.layout.readW (memOf key.publicKey))) []).map
          fun res =>
            if Minimal.read 256
                (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).outLen
                  (M.result.get (M.layout.readR (memOf key.publicKey)) res.1 res.1)) = key.s
            then (1 : ℝ) else 0)
        (Ket.zero 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329)
        (told := [256, 2]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem512_resourceBounded_of_good_key_den D T M hepisodic hT fun key hdec huniq =>
    mlkem_problem_prob_ge_two_thirds_of_body_val ⟨2, 3, 2, 10, 4⟩ M key (hval key hdec huniq)

/-- **ML-KEM-768 Top-Down `body.den` Target Supplying `Decodable ∧ UniqueAt 2 2`**. -/
theorem mlkem768_concrete_of_good_key_body_val (D T : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 3))
    (hepisodic : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace D es)
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt 3) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hval : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e) →
      UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e) →
      2 / 3 ≤ Comp.val
        ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (M.body.den (M.layout.readR (memOf key.publicKey)) (M.layout.readW (memOf key.publicKey))) []).map
          fun res =>
            if Minimal.read 256
                (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329).outLen
                  (M.result.get (M.layout.readR (memOf key.publicKey)) res.1 res.1)) = key.s
            then (1 : ℝ) else 0)
        (Ket.zero 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 3]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329)
        (told := [256, 3]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem768_resourceBounded_of_good_key_den D T M hepisodic hT fun key hdec huniq =>
    mlkem_problem_prob_ge_two_thirds_of_body_val ⟨3, 2, 2, 10, 4⟩ M key (hval key hdec huniq)

/-- **ML-KEM-1024 Top-Down `body.den` Target Supplying `Decodable ∧ UniqueAt 2 2`**. -/
theorem mlkem1024_concrete_of_good_key_body_val (D T : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 4))
    (hepisodic : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace D es)
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt 4) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hval : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329,
      MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e) →
      UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e) →
      2 / 3 ≤ Comp.val
        ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (M.body.den (M.layout.readR (memOf key.publicKey)) (M.layout.readW (memOf key.publicKey))) []).map
          fun res =>
            if Minimal.read 256
                (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329).outLen
                  (M.result.get (M.layout.readR (memOf key.publicKey)) res.1 res.1)) = key.s
            then (1 : ℝ) else 0)
        (Ket.zero 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329).ar.withCoin [256, 4]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329)
        (told := [256, 4]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem1024_resourceBounded_of_good_key_den D T M hepisodic hT fun key hdec huniq =>
    mlkem_problem_prob_ge_two_thirds_of_body_val ⟨4, 2, 2, 11, 5⟩ M key (hval key hdec huniq)

/-- **ML-KEM-512 Concrete Literal-`T` Full-Solver Lift Supplying `Decodable ∧ UniqueAtBall512`**:
matches `mlkem512_directFullSolver_concrete` (`MLKEMDirectFullSolverMain.lean`) while giving
`hstage2_prob` BOTH `MLWE.Decodable 1 (1311 / 1000) (√1785)` and `UniqueAtBall512` via
`mlkem512_forAllButFraction_decodable_and_unique`. -/
theorem mlkem512_directFullSolver_of_good_key (g K R R_gf2 W_gf2 q_meas D T : ℕ)
    (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen 2) .one)] [.data (.vec q_meas .one)] [.vec 0 .one])
    (hstage2_ep : ∀ r w, (stage2.den r w).All fun es _ => EpisodicTrace D es)
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords 2) .one), .data (.vec q_meas .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((2 * 256) * (2 * 256)) .one),
       .data (.vec ((2 * 256) * (2 * 256)) .one),
       .data (.vec (g * (2 * 256)) .one),
       .data (.vec (2 * 256) .one),
       .data (.vec (K * (2 * 256)) .one)] [])
    (extractFn : (Fin (mlkemFullPubKeyWords 2) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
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
      let M := mlkemDirectFullSolverMain 2 g K R R_gf2 W_gf2 q_meas (by decide) hR_gf2 hW_gf2 stage2 extract
      M.code.overhead + (Prog.wt 256 + Prog.wt 2) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hstage2_prob : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) →
      UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e) →
      let pk : Fin (mlkemFullPubKeyWords 2) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' := (den_mlkemParsePubKeyQProc_done 2 (by decide) pk (fun _ => 0) (fun _ => 0)).choose
      let t' := (den_mlkemParsePubKeyQProc_done 2 (by decide) pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
      2 / 3 ≤ Comp.val
        ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (stage2.den (packPubKeyBits64 2 A' t', ()) (fun _ => (0 : Crypto.Word), ())) []).map
          fun res => if Stage34DecodableTuple g K R R_gf2 W_gf2 key (extractFn pk res.1.1) then (1 : ℝ) else 0)
        (Ket.zero 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329)
        (told := [256, 2]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem512_concrete_of_good_key_body_val D T
    (mlkemDirectFullSolverMain 2 g K R R_gf2 W_gf2 q_meas (by decide) hR_gf2 hW_gf2 stage2 extract)
    (mlkemDirectFullSolverMain_episodic 2 g K R R_gf2 W_gf2 q_meas D (by decide) hR_gf2 hW_gf2
      stage2 hstage2_ep extract extractFn hextract)
    hT
    (fun key hdec huniq =>
      mlkemDirectFullSolverMain_val_ge (p := ⟨2, 3, 2, 10, 4⟩) (by decide) (by decide) (by decide)
        g K R R_gf2 W_gf2 q_meas hR_gf2 hW_gf2 hK hR stage2 extract extractFn hextract key
        (hstage2_prob key hdec huniq))

/-- **ML-KEM-768 Concrete Literal-`T` Full-Solver Lift Supplying `Decodable ∧ UniqueAt 2 2`**:
matches `mlkem768_directFullSolver_concrete` (`MLKEMDirectFullSolverMain.lean`) while giving
`hstage2_prob` BOTH `MLWE.Decodable 1 (1311 / 1000) (√1775)` and `UniqueAt 2 2` via
`mlkem768_forAllButFraction_decodable_and_unique`. -/
theorem mlkem768_directFullSolver_of_good_key (g K R R_gf2 W_gf2 q_meas D T : ℕ)
    (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen 3) .one)] [.data (.vec q_meas .one)] [.vec 0 .one])
    (hstage2_ep : ∀ r w, (stage2.den r w).All fun es _ => EpisodicTrace D es)
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords 3) .one), .data (.vec q_meas .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((3 * 256) * (3 * 256)) .one),
       .data (.vec ((3 * 256) * (3 * 256)) .one),
       .data (.vec (g * (3 * 256)) .one),
       .data (.vec (3 * 256) .one),
       .data (.vec (K * (3 * 256)) .one)] [])
    (extractFn : (Fin (mlkemFullPubKeyWords 3) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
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
      let M := mlkemDirectFullSolverMain 3 g K R R_gf2 W_gf2 q_meas (by decide) hR_gf2 hW_gf2 stage2 extract
      M.code.overhead + (Prog.wt 256 + Prog.wt 3) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hstage2_prob : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e) →
      UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e) →
      let pk : Fin (mlkemFullPubKeyWords 3) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' := (den_mlkemParsePubKeyQProc_done 3 (by decide) pk (fun _ => 0) (fun _ => 0)).choose
      let t' := (den_mlkemParsePubKeyQProc_done 3 (by decide) pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
      2 / 3 ≤ Comp.val
        ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (stage2.den (packPubKeyBits64 3 A' t', ()) (fun _ => (0 : Crypto.Word), ())) []).map
          fun res => if Stage34DecodableTuple g K R R_gf2 W_gf2 key (extractFn pk res.1.1) then (1 : ℝ) else 0)
        (Ket.zero 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 3]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329)
        (told := [256, 3]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem768_concrete_of_good_key_body_val D T
    (mlkemDirectFullSolverMain 3 g K R R_gf2 W_gf2 q_meas (by decide) hR_gf2 hW_gf2 stage2 extract)
    (mlkemDirectFullSolverMain_episodic 3 g K R R_gf2 W_gf2 q_meas D (by decide) hR_gf2 hW_gf2
      stage2 hstage2_ep extract extractFn hextract)
    hT
    (fun key hdec huniq =>
      mlkemDirectFullSolverMain_val_ge (p := ⟨3, 2, 2, 10, 4⟩) (by decide) (by decide) (by decide)
        g K R R_gf2 W_gf2 q_meas hR_gf2 hW_gf2 hK hR stage2 extract extractFn hextract key
        (hstage2_prob key hdec huniq))

/-- **ML-KEM-1024 Concrete Literal-`T` Full-Solver Lift Supplying `Decodable ∧ UniqueAt 2 2`**:
matches `mlkem1024_directFullSolver_concrete` (`MLKEMDirectFullSolverMain.lean`) while giving
`hstage2_prob` BOTH `MLWE.Decodable 1 (1170 / 1000) (√2215)` and `UniqueAt 2 2` via
`mlkem1024_forAllButFraction_decodable_and_unique`. -/
theorem mlkem1024_directFullSolver_of_good_key (g K R R_gf2 W_gf2 q_meas D T : ℕ)
    (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen 4) .one)] [.data (.vec q_meas .one)] [.vec 0 .one])
    (hstage2_ep : ∀ r w, (stage2.den r w).All fun es _ => EpisodicTrace D es)
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords 4) .one), .data (.vec q_meas .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((4 * 256) * (4 * 256)) .one),
       .data (.vec ((4 * 256) * (4 * 256)) .one),
       .data (.vec (g * (4 * 256)) .one),
       .data (.vec (4 * 256) .one),
       .data (.vec (K * (4 * 256)) .one)] [])
    (extractFn : (Fin (mlkemFullPubKeyWords 4) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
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
      let M := mlkemDirectFullSolverMain 4 g K R R_gf2 W_gf2 q_meas (by decide) hR_gf2 hW_gf2 stage2 extract
      M.code.overhead + (Prog.wt 256 + Prog.wt 4) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hstage2_prob : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329,
      MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e) →
      UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e) →
      let pk : Fin (mlkemFullPubKeyWords 4) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' := (den_mlkemParsePubKeyQProc_done 4 (by decide) pk (fun _ => 0) (fun _ => 0)).choose
      let t' := (den_mlkemParsePubKeyQProc_done 4 (by decide) pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
      2 / 3 ≤ Comp.val
        ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (stage2.den (packPubKeyBits64 4 A' t', ()) (fun _ => (0 : Crypto.Word), ())) []).map
          fun res => if Stage34DecodableTuple g K R R_gf2 W_gf2 key (extractFn pk res.1.1) then (1 : ℝ) else 0)
        (Ket.zero 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329).ar.withCoin [256, 4]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329)
        (told := [256, 4]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem1024_concrete_of_good_key_body_val D T
    (mlkemDirectFullSolverMain 4 g K R R_gf2 W_gf2 q_meas (by decide) hR_gf2 hW_gf2 stage2 extract)
    (mlkemDirectFullSolverMain_episodic 4 g K R R_gf2 W_gf2 q_meas D (by decide) hR_gf2 hW_gf2
      stage2 hstage2_ep extract extractFn hextract)
    hT
    (fun key hdec huniq =>
      mlkemDirectFullSolverMain_val_ge (p := ⟨4, 2, 2, 11, 5⟩) (by decide) (by decide) (by decide)
        g K R R_gf2 W_gf2 q_meas hR_gf2 hW_gf2 hK hR stage2 extract extractFn hextract key
        (hstage2_prob key hdec huniq))

/-! ## 2. Executable Box + Norm Candidate Verifier (`mlkemCheckCandBoxQProc`) & Exact Denotation -/

/-- Pure specification of the box + norm candidate check:
`cand` has `|s'|_∞ ≤ η₁`, its centered mod-`3329` residual `e' = t - A s'` has `|e'|_∞ ≤ η₁`,
and `checkNorm3329Nat d A_mat t_vec cand ≤ R`. -/
@[expose] def checkCandBoxProp (d η₁ R : ℕ)
    (A_mat : Fin (d * d * 256) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word)
    (cand : Fin (d * 256) → Crypto.Word) : Prop :=
  (∀ idx : Fin (d * 256), (absSmallWord (cand idx)).toNat ≤ η₁) ∧
  (∀ (i : Fin d) (j : Fin 256), (checkResidualInt d A_mat t_vec cand i j).natAbs ≤ η₁) ∧
  checkNorm3329Nat d A_mat t_vec cand ≤ R

/-- Pass 1 of `mlkemCheckCandBoxQProc`: checks `(absSmallWord (cand idx)).toNat ≤ η₁` for every
`idx` (setting `sOk[0] := 1` iff all entries lie in `[-η₁, η₁]`) and accumulates `‖cand‖²` into
`sNormSq[0]`. -/
@[expose] proc mlkemCheckSBoxNormQProc (d η₁ : ℕ)
    (in cand : vec (d * 256))
    (var sOk : vec 1)
    (var sNormSq : vec 1)
    using Arity.empty.withCoin.qsig :=
  sOk[0] := 1
  sNormSq[0] := 0
  for cWord in cand do
    let v := cWord
    if v < 4 then
      if v <= η₁ then
        sNormSq[0] := sNormSq[0] + v * v
      else
        sOk[0] := 0
    else
      let negv := 0 - v
      if negv <= η₁ then
        sNormSq[0] := sNormSq[0] + negv * negv
      else
        sOk[0] := 0

/-- Helper: computes one row `(A_row * cand) mod 3329` (`256` coefficients) in the negacyclic ring
`ℤ[X]/(X^256 + 1)`. -/
@[expose] proc mlkemNegacyclicAccRowQProc (d : ℕ)
    (in aRow : vec (d * 256))
    (in cand : vec (d * 256))
    (var outPoly : vec 256)
    using Arity.empty.withCoin.qsig :=
  for j in range 256 do
    var acc : vec 1
    acc[0] := 0
    for aPoly in chunk d 256 aRow, cPoly in chunk d 256 cand do
      for l in range 256 do
        let aVal := aPoly[l] % 3329
        let cRaw := cPoly[(256 + j - l) % 256]
        if l <= j then
          if cRaw < 4 then
            acc[0] := (acc[0] + aVal * cRaw) % 3329
          else
            acc[0] := (acc[0] + aVal * (3329 + cRaw)) % 3329
        else
          if cRaw < 4 then
            acc[0] := (acc[0] + (3329 - aVal) * cRaw) % 3329
          else
            acc[0] := (acc[0] + (3329 - aVal) * (3329 + cRaw)) % 3329
    outPoly[j] := acc[0]

/-- Pass 2 of `mlkemCheckCandBoxQProc`: checks `|centered(t - A * cand mod 3329)| ≤ η₁` at every
coordinate `(i, j)` (setting `eOk[0] := 1` iff all residual coordinates lie in `[-η₁, η₁]`) and
accumulates `‖e'‖²` into `eNormSq[0]`. -/
@[expose] proc mlkemCheckEBoxNormQProc (d η₁ : ℕ)
    (in A_mat : vec (d * (d * 256)))
    (in t_vec : vec (d * 256))
    (in cand : vec (d * 256))
    (var eOk : vec 1)
    (var eNormSq : vec 1)
    using Arity.empty.withCoin.qsig :=
  eOk[0] := 1
  eNormSq[0] := 0
  for aRow in chunk d (d * 256) A_mat, tPoly in chunk d 256 t_vec do
    var accPoly : vec 256
    mlkemNegacyclicAccRowQProc d aRow cand accPoly
    for j in range 256 do
      let tVal := tPoly[j] % 3329
      let diff := (tVal + 3329 - accPoly[j]) % 3329
      if diff < 1665 then
        if diff <= η₁ then
          eNormSq[0] := eNormSq[0] + diff * diff
        else
          eOk[0] := 0
      else
        let absE := 3329 - diff
        if absE <= η₁ then
          eNormSq[0] := eNormSq[0] + absE * absE
        else
          eOk[0] := 0

/-- **Executable Box + Norm Candidate Verifier (`mlkemCheckCandBoxQProc`)**:
checks BOTH `|s'|_∞ ≤ η₁`, `|e'|_∞ ≤ η₁`, AND `checkNorm3329Nat ≤ R`, writing `ok[0] := 1`
iff all three hold! Guarding Pass 2 on `sOk[0] = 1` ensures zero overflow for arbitrary `cand`
with `η₁ ≤ 3`. -/
@[expose] proc mlkemCheckCandBoxQProc (d η₁ R : ℕ)
    (in A_mat : vec (d * (d * 256)))
    (in t_vec : vec (d * 256))
    (in cand : vec (d * 256))
    (var ok : vec 1)
    using Arity.empty.withCoin.qsig :=
  var sOk : vec 1
  var sNormSq : vec 1
  mlkemCheckSBoxNormQProc d η₁ cand sOk sNormSq
  if sOk[0] = 1 then
    var eOk : vec 1
    var eNormSq : vec 1
    mlkemCheckEBoxNormQProc d η₁ A_mat t_vec cand eOk eNormSq
    if eOk[0] = 1 then
      let totalNorm := sNormSq[0] + eNormSq[0]
      if totalNorm <= R then
        ok[0] := 1
      else
        ok[0] := 0
    else
      ok[0] := 0
  else
    ok[0] := 0

/-! ### Helper Lemmas for `den_mlkemCheckCandBoxQProc` -/

private lemma word_not_lt_nat_iff (w : Crypto.Word) {B : ℕ} (hB : B < 2 ^ 64) :
    (¬((B : Crypto.Word) < w)) ↔ w.toNat ≤ B := by
  have hB_cast : (B : Crypto.Word) = BitVec.ofNat 64 B := rfl
  rw [hB_cast, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB, Nat.not_lt]

private lemma foldl_word_add_nat_box {n : ℕ} (f : Fin n → ℕ) (init : ℕ) :
    Fin.foldl n (fun (acc : Crypto.Word) i => acc + BitVec.ofNat 64 (f i)) (BitVec.ofNat 64 init) =
      BitVec.ofNat 64 (init + ∑ i : Fin n, f i) := by
  induction n generalizing init with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.sum_univ_succ]
    have hstep : BitVec.ofNat 64 init + BitVec.ofNat 64 (f 0) = BitVec.ofNat 64 (init + f 0) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]
    rw [hstep, ih (fun i => f i.succ) (init + f 0), add_assoc]

private lemma foldl_mod3329_eq_box {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i, f i < 2 ^ 32)
    (init : ℕ) (hinit : init < 3329) :
    Fin.foldl n (fun (acc : Crypto.Word) i => (acc + BitVec.ofNat 64 (f i)) % 3329#64)
      (BitVec.ofNat 64 init) =
      BitVec.ofNat 64 ((init + ∑ i : Fin n, f i) % 3329) := by
  induction n generalizing init with
  | zero =>
    rw [Fin.foldl_zero]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.mod_eq_of_lt hinit]
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.sum_univ_succ]
    have hstep : (BitVec.ofNat 64 init + BitVec.ofNat 64 (f 0)) % 3329#64 =
        BitVec.ofNat 64 ((init + f 0) % 3329) := by
      apply BitVec.eq_of_toNat_eq
      have h0 := hf 0
      simp only [BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : init % 2 ^ 64 = init := Nat.mod_eq_of_lt (by omega)
      have h2 : f 0 % 2 ^ 64 = f 0 := Nat.mod_eq_of_lt (by omega)
      have h3 : (init + f 0) % 2 ^ 64 = init + f 0 := Nat.mod_eq_of_lt (by omega)
      have h4 : 3329 % 2 ^ 64 = 3329 := by decide
      have h5 : (init + f 0) % 3329 % 2 ^ 64 = (init + f 0) % 3329 :=
        Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
      rw [h1, h2, h3, h4, h5]
    rw [hstep, ih (fun i => f i.succ) (fun i => hf i.succ) ((init + f 0) % 3329)
      (Nat.mod_lt _ (by decide))]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma fin_foldl_congr_box {n : ℕ} {α : Type} {f g : α → Fin n → α} {init₁ init₂ : α}
    (hinit : init₁ = init₂) (h : ∀ s i, f s i = g s i) :
    Fin.foldl n f init₁ = Fin.foldl n g init₂ := by
  subst hinit
  have : f = g := funext fun s => funext fun i => h s i
  rw [this]

private lemma foldl_vec1_congr_zero_box {n : ℕ} (z : Fin 1)
    (f : (Fin 1 → Crypto.Word) → Fin n → (Fin 1 → Crypto.Word))
    (step : Crypto.Word → Fin n → Crypto.Word)
    (h : ∀ v i, (f v i) z = step (v z) i)
    (init : Fin 1 → Crypto.Word) :
    (Fin.foldl n f init) z = Fin.foldl n step (init z) := by
  induction n generalizing init with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ, ← h init 0]
    exact ih (fun v i => f v i.succ) (fun w i => step w i.succ) (fun v i => h v i.succ) (f init 0)

private lemma mod3329SmallWord_toNat_lt_box {w : Crypto.Word} (hw : (absSmallWord w).toNat ≤ 3) :
    (mod3329SmallWord w).toNat < 3329 := by
  unfold absSmallWord at hw
  unfold mod3329SmallWord
  split_ifs with hlt
  · have : w.toNat < 4 := by simpa [BitVec.lt_def] using hlt
    omega
  · have hsub : (0#64 - w).toNat ≤ 3 := by simpa [hlt, Crypto.wordBits] using hw
    have hw_ge4 : 4 ≤ w.toNat := by
      have : ¬(w.toNat < 4) := by simpa [BitVec.lt_def] using hlt
      omega
    have hwlt : w.toNat < 2 ^ 64 := w.isLt
    have hwrap : (0#64 - w).toNat = 2 ^ 64 - w.toNat := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega
    have hadd : (3329#64 + w).toNat = 3329 - (2 ^ 64 - w.toNat) := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
      have h3329 : 3329 % 2 ^ 64 = 3329 := by decide
      rw [h3329]
      have hsum : 3329 + w.toNat = 2 ^ 64 + (3329 - (2 ^ 64 - w.toNat)) := by omega
      rw [hsum, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    omega

private lemma fin256_sub_eq_box (j l : Fin 256) :
    (⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩ : Fin 256) = j - l := by
  ext
  simp only [Fin.val_sub]
  have hj := j.2; have hl := l.2
  by_cases hlj : l.1 ≤ j.1
  · have h1 : (256 + j.1 - l.1) % 256 = j.1 - l.1 := by omega
    have h2 : (256 - l.1 + j.1) % 256 = j.1 - l.1 := by omega
    omega
  · have h1 : (256 + j.1 - l.1) % 256 = 256 + j.1 - l.1 := by omega
    have h2 : (256 - l.1 + j.1) % 256 = 256 - l.1 + j.1 := by omega
    omega

/-- Exact denotation of Pass 1 (`mlkemCheckSBoxNormQProc d η₁`): for any `η₁ < 2^64` and ANY
`cand : Fin (d * 256) → Crypto.Word`, sets `sOk[0] = 1` iff `∀ idx, (absSmallWord (cand idx)).toNat ≤ η₁`,
and when `sOk[0] = 1`, `sNormSq[0] = BitVec.ofNat 64 (∑ idx, (absSmallWord (cand idx)).toNat ^ 2)`. -/
theorem den_mlkemCheckSBoxNormQProc (d η₁ : ℕ) (hη64 : η₁ < 2 ^ 64)
    (cand : Fin (d * 256) → Crypto.Word)
    (sOk sNormSq : Fin 1 → Crypto.Word) :
    ∃ (sOk' sNormSq' : Fin 1 → Crypto.Word),
      ⟦mlkemCheckSBoxNormQProc d η₁⟧ { cand } { sOk, sNormSq } =
        .done { sOk := sOk', sNormSq := sNormSq' } ∧
      sOk' 0 = (if ∀ idx : Fin (d * 256), (absSmallWord (cand idx)).toNat ≤ η₁ then 1#64 else 0#64) ∧
      ((∀ idx : Fin (d * 256), (absSmallWord (cand idx)).toNat ≤ η₁) →
        sNormSq' 0 = BitVec.ofNat 64 (∑ idx : Fin (d * 256), (absSmallWord (cand idx)).toNat ^ 2)) := by
  run_proc [mlkemCheckSBoxNormQProc]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · suffices h : ∀ (k : ℕ) (hk : k ≤ d * 256),
        let st := Fin.foldl k
          (fun (x : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit) (i : Fin k) =>
            let idx : Fin (d * 256) := ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
            if cand idx < 4 then
              if ¬((η₁ : Crypto.Word) < cand idx) then
                (x.1, Function.update x.2.1 ⟨0, Nat.zero_lt_one⟩ (x.2.1 ⟨0, Nat.zero_lt_one⟩ + cand idx * cand idx), ())
              else
                (Function.update x.1 ⟨0, Nat.zero_lt_one⟩ 0, x.2.1, ())
            else
              if ¬((η₁ : Crypto.Word) < 0 - cand idx) then
                (x.1, Function.update x.2.1 ⟨0, Nat.zero_lt_one⟩
                  (x.2.1 ⟨0, Nat.zero_lt_one⟩ + (0 - cand idx) * (0 - cand idx)), ())
              else
                (Function.update x.1 ⟨0, Nat.zero_lt_one⟩ 0, x.2.1, ()))
          (Function.update sOk ⟨0, Nat.zero_lt_one⟩ 1, Function.update sNormSq ⟨0, Nat.zero_lt_one⟩ 0, ())
        st.1 0 = (if ∀ i : Fin k, (absSmallWord (cand ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)).toNat ≤ η₁
                  then 1#64 else 0#64) by
      exact h (d * 256) le_rfl
    intro k hk
    induction k with
    | zero =>
      simp [Fin.foldl_zero]
    | succ k ih =>
      rw [Fin.foldl_succ_last]
      have hle : k ≤ d * 256 := Nat.le_of_succ_le hk
      have ihk := ih hle
      dsimp only [Fin.val_castSucc, Fin.val_last] at ihk ⊢
      have hstep_iff : (∀ i : Fin (k + 1), (absSmallWord (cand ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)).toNat ≤ η₁) ↔
          ((∀ i : Fin k, (absSmallWord (cand ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩)).toNat ≤ η₁) ∧
           (absSmallWord (cand ⟨k, hk⟩)).toNat ≤ η₁) := by
        constructor
        · intro hall
          exact ⟨fun i => hall i.castSucc, hall (Fin.last k)⟩
        · rintro ⟨hprev, hlast⟩ i
          refine Fin.lastCases hlast (fun j => hprev j) i
      simp only [hstep_iff]
      by_cases hlt : cand ⟨k, hk⟩ < 4
      · have hlt' : cand ⟨k, hk⟩ < 4#64 := hlt
        have habs : absSmallWord (cand ⟨k, hk⟩) = cand ⟨k, hk⟩ := by
          unfold absSmallWord; simp [hlt']
        rw [ite_eq_left hlt]
        by_cases hleη : ¬((η₁ : Crypto.Word) < cand ⟨k, hk⟩)
        · have hbound : (absSmallWord (cand ⟨k, hk⟩)).toNat ≤ η₁ := by
            rw [habs]; exact (word_not_lt_nat_iff _ hη64).mp hleη
          rw [ite_eq_left hleη]
          simpa [hbound] using ihk
        · have hnot : ¬((absSmallWord (cand ⟨k, hk⟩)).toNat ≤ η₁) := by
            rw [habs]; intro h; exact hleη ((word_not_lt_nat_iff _ hη64).mpr h)
          rw [ite_eq_right hleη]
          simp [hnot]
      · have hlt' : ¬(cand ⟨k, hk⟩ < 4#64) := hlt
        have habs : absSmallWord (cand ⟨k, hk⟩) = 0 - cand ⟨k, hk⟩ := by
          unfold absSmallWord; simp [hlt']
        rw [ite_eq_right hlt]
        by_cases hleη : ¬((η₁ : Crypto.Word) < 0 - cand ⟨k, hk⟩)
        · have hbound : (absSmallWord (cand ⟨k, hk⟩)).toNat ≤ η₁ := by
            rw [habs]; exact (word_not_lt_nat_iff _ hη64).mp hleη
          rw [ite_eq_left hleη]
          simpa [hbound] using ihk
        · have hnot : ¬((absSmallWord (cand ⟨k, hk⟩)).toNat ≤ η₁) := by
            rw [habs]; intro h; exact hleη ((word_not_lt_nat_iff _ hη64).mpr h)
          rw [ite_eq_right hleη]
          simp [hnot]
  · intro hall
    suffices h : ∀ (k : ℕ) (hk : k ≤ d * 256),
        let st := Fin.foldl k
          (fun (x : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit) (i : Fin k) =>
            let idx : Fin (d * 256) := ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
            if cand idx < 4 then
              if ¬((η₁ : Crypto.Word) < cand idx) then
                (x.1, Function.update x.2.1 ⟨0, Nat.zero_lt_one⟩ (x.2.1 ⟨0, Nat.zero_lt_one⟩ + cand idx * cand idx), ())
              else
                (Function.update x.1 ⟨0, Nat.zero_lt_one⟩ 0, x.2.1, ())
            else
              if ¬((η₁ : Crypto.Word) < 0 - cand idx) then
                (x.1, Function.update x.2.1 ⟨0, Nat.zero_lt_one⟩
                  (x.2.1 ⟨0, Nat.zero_lt_one⟩ + (0 - cand idx) * (0 - cand idx)), ())
              else
                (Function.update x.1 ⟨0, Nat.zero_lt_one⟩ 0, x.2.1, ()))
          (Function.update sOk ⟨0, Nat.zero_lt_one⟩ 1, Function.update sNormSq ⟨0, Nat.zero_lt_one⟩ 0, ())
        st.2.1 0 = BitVec.ofNat 64 (∑ i : Fin k, (absSmallWord (cand ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)).toNat ^ 2) by
      exact h (d * 256) le_rfl
    intro k hk
    induction k with
    | zero =>
      simp [Fin.foldl_zero]
    | succ k ih =>
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      have hle : k ≤ d * 256 := Nat.le_of_succ_le hk
      have ihk := ih hle
      dsimp only [Fin.val_castSucc, Fin.val_last] at ihk ⊢
      have hcur : (absSmallWord (cand ⟨k, hk⟩)).toNat ≤ η₁ := hall ⟨k, hk⟩
      by_cases hlt : cand ⟨k, hk⟩ < 4
      · have hlt' : cand ⟨k, hk⟩ < 4#64 := hlt
        have habs : absSmallWord (cand ⟨k, hk⟩) = cand ⟨k, hk⟩ := by
          unfold absSmallWord; simp [hlt']
        have hleη : ¬((η₁ : Crypto.Word) < cand ⟨k, hk⟩) :=
          (word_not_lt_nat_iff _ hη64).mpr (habs ▸ hcur)
        rw [ite_eq_left hlt, ite_eq_left hleη]
        dsimp only
        have hupd : ∀ (f : Fin 1 → Crypto.Word) (v : Crypto.Word),
            Function.update f ⟨0, Nat.zero_lt_one⟩ v 0 = v := fun f v => by simp [Function.update_self]
        rw [hupd]
        have hprev : (Fin.foldl k (fun (x : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit) (i : Fin k) =>
              let idx : Fin (d * 256) := ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
              if cand idx < 4 then
                if ¬((η₁ : Crypto.Word) < cand idx) then
                  (x.1, Function.update x.2.1 ⟨0, Nat.zero_lt_one⟩ (x.2.1 ⟨0, Nat.zero_lt_one⟩ + cand idx * cand idx), ())
                else
                  (Function.update x.1 ⟨0, Nat.zero_lt_one⟩ 0, x.2.1, ())
              else
                if ¬((η₁ : Crypto.Word) < 0 - cand idx) then
                  (x.1, Function.update x.2.1 ⟨0, Nat.zero_lt_one⟩
                    (x.2.1 ⟨0, Nat.zero_lt_one⟩ + (0 - cand idx) * (0 - cand idx)), ())
                else
                  (Function.update x.1 ⟨0, Nat.zero_lt_one⟩ 0, x.2.1, ()))
            (Function.update sOk ⟨0, Nat.zero_lt_one⟩ 1, Function.update sNormSq ⟨0, Nat.zero_lt_one⟩ 0, ())).2.1 ⟨0, Nat.zero_lt_one⟩ =
            BitVec.ofNat 64 (∑ i : Fin k, (absSmallWord (cand ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩)).toNat ^ 2) := ihk
        rw [hprev, habs]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, pow_two,
          Nat.add_mod_mod, Nat.mod_add_mod]
      · have hlt' : ¬(cand ⟨k, hk⟩ < 4#64) := hlt
        have habs : absSmallWord (cand ⟨k, hk⟩) = 0 - cand ⟨k, hk⟩ := by
          unfold absSmallWord; simp [hlt']
        have hleη : ¬((η₁ : Crypto.Word) < 0 - cand ⟨k, hk⟩) :=
          (word_not_lt_nat_iff _ hη64).mpr (habs ▸ hcur)
        rw [ite_eq_right hlt, ite_eq_left hleη]
        dsimp only
        have hupd : ∀ (f : Fin 1 → Crypto.Word) (v : Crypto.Word),
            Function.update f ⟨0, Nat.zero_lt_one⟩ v 0 = v := fun f v => by simp [Function.update_self]
        rw [hupd]
        have hprev : (Fin.foldl k (fun (x : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit) (i : Fin k) =>
              let idx : Fin (d * 256) := ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
              if cand idx < 4 then
                if ¬((η₁ : Crypto.Word) < cand idx) then
                  (x.1, Function.update x.2.1 ⟨0, Nat.zero_lt_one⟩ (x.2.1 ⟨0, Nat.zero_lt_one⟩ + cand idx * cand idx), ())
                else
                  (Function.update x.1 ⟨0, Nat.zero_lt_one⟩ 0, x.2.1, ())
              else
                if ¬((η₁ : Crypto.Word) < 0 - cand idx) then
                  (x.1, Function.update x.2.1 ⟨0, Nat.zero_lt_one⟩
                    (x.2.1 ⟨0, Nat.zero_lt_one⟩ + (0 - cand idx) * (0 - cand idx)), ())
                else
                  (Function.update x.1 ⟨0, Nat.zero_lt_one⟩ 0, x.2.1, ()))
            (Function.update sOk ⟨0, Nat.zero_lt_one⟩ 1, Function.update sNormSq ⟨0, Nat.zero_lt_one⟩ 0, ())).2.1 ⟨0, Nat.zero_lt_one⟩ =
            BitVec.ofNat 64 (∑ i : Fin k, (absSmallWord (cand ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩)).toNat ^ 2) := ihk
        rw [hprev, habs]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, pow_two,
          Nat.add_mod_mod, Nat.mod_add_mod]

/-- Helper: inner negacyclic accumulator of `mlkemCheckEBoxNormQProc` equals `BitVec.ofNat 64 (acc % 3329)`. -/
private lemma mlkemCheckEBox_acc_eq {d : ℕ}
    (A_mat : Fin (d * (d * 256)) → Crypto.Word)
    (cand : Fin (d * 256) → Crypto.Word)
    (hcand : ∀ idx, (absSmallWord (cand idx)).toNat ≤ 3)
    (i : Fin d) (j : Fin 256) :
    let A_flat : Fin (d * d * 256) → Crypto.Word :=
      fun idx => A_mat ⟨idx.1, by have := idx.2; nlinarith⟩
    (Fin.foldl d
      (fun (x_2 : Fin 1 → Crypto.Word) (k : Fin d) =>
        Fin.foldl 256
          (fun (x_3 : Fin 1 → Crypto.Word) (l : Fin 256) =>
            (if ¬j.1 < l.1 then
              if cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) < 4 then
                (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                  ((x_3 ⟨0, Nat.zero_lt_one⟩ + (A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) % 3329) *
                    cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩))) % 3329), ())
              else
                (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                  ((x_3 ⟨0, Nat.zero_lt_one⟩ + (A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) % 3329) *
                    (3329 + cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)))) % 3329), ())
            else
              if cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) < 4 then
                (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                  ((x_3 ⟨0, Nat.zero_lt_one⟩ + (3329 - A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) % 3329) *
                    cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩))) % 3329), ())
              else
                (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                  ((x_3 ⟨0, Nat.zero_lt_one⟩ + (3329 - A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) % 3329) *
                    (3329 + cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)))) % 3329), ())).1)
          x_2)
      (fun _ => (0 : Crypto.Word))) ⟨0, Nat.zero_lt_one⟩ =
    BitVec.ofNat 64 ((∑ k : Fin d, ∑ l : Fin 256,
      let a := (A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by
        have := i.2; have := k.2; have := l.2; nlinarith⟩).toNat % 3329
      if l.1 ≤ j.1 then
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
          have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        a * c
      else
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
          have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        (3329 - a) * c) % 3329) := by
  intro A_flat
  let term (k : Fin d) (l : Fin 256) : ℕ :=
    let a := (A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by
      have := i.2; have := k.2; have := l.2; nlinarith⟩).toNat % 3329
    let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
      have := k.2; have := (j - l).2; nlinarith⟩)).toNat
    if l.1 ≤ j.1 then a * c else (3329 - a) * c
  have hterm_lt : ∀ k l, term k l < 2 ^ 32 := by
    intro k l; dsimp only [term]
    have ha : (A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by have := i.2; have := k.2; have := l.2; nlinarith⟩).toNat % 3329 < 3329 :=
      Nat.mod_lt _ (by decide)
    have hc : (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by have := k.2; have := (j - l).2; nlinarith⟩)).toNat < 3329 :=
      mod3329SmallWord_toNat_lt_box (hcand _)
    by_cases hlj : l.1 ≤ j.1
    · simp only [hlj, ↓reduceIte]; nlinarith
    · simp only [hlj, ↓reduceIte]
      have hle : 3329 - (A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by have := i.2; have := k.2; have := l.2; nlinarith⟩).toNat % 3329 ≤ 3329 :=
        Nat.sub_le _ _
      nlinarith
  have hterm_eq : ∀ (k : Fin d) (l : Fin 256) (acc : Crypto.Word),
      (if ¬j.1 < l.1 then
        if cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) < 4 then
          (acc + (A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) % 3329) *
            cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩))) % 3329
        else
          (acc + (A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) % 3329) *
            (3329 + cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)))) % 3329
      else
        if cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) < 4 then
          (acc + (3329 - A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) % 3329) *
            cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩))) % 3329
        else
          (acc + (3329 - A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) % 3329) *
            (3329 + cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)))) % 3329) =
      (acc + BitVec.ofNat 64 (term k l)) % 3329#64 := by
    intro k l acc
    have hA_idx : A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) =
        A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by have := i.2; have := k.2; have := l.2; nlinarith⟩ := by
      dsimp only [A_flat]; apply congrArg A_mat; apply Fin.ext; simp [finProdFinEquiv]; ring
    have hc_idx : cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) =
        cand ⟨k.1 * 256 + (j - l).1, by have := k.2; have := (j - l).2; nlinarith⟩ := by
      rw [fin256_sub_eq_box j l]; apply congrArg cand; apply Fin.ext; simp [finProdFinEquiv]; ring
    rw [hA_idx, hc_idx]
    set aW := A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by have := i.2; have := k.2; have := l.2; nlinarith⟩
    set cW := cand ⟨k.1 * 256 + (j - l).1, by have := k.2; have := (j - l).2; nlinarith⟩
    have ha_eq : (aW % 3329).toNat = aW.toNat % 3329 := by simp [BitVec.toNat_umod]
    have ha_lt : aW.toNat % 3329 < 3329 := Nat.mod_lt _ (by decide)
    have hsub_eq : (3329 - aW % 3329).toNat = 3329 - aW.toNat % 3329 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha_eq]; exact ha_lt.le)]; simp
    have hle_iff : (¬j.1 < l.1) ↔ l.1 ≤ j.1 := Nat.not_lt
    dsimp only [term]
    simp only [hle_iff, mod3329SmallWord]
    by_cases hlj : l.1 ≤ j.1 <;> by_cases hc : cW < 4 <;>
      have hc' : (cW < 4#64) ↔ (cW < 4) := Iff.rfl
    all_goals
      simp only [hlj, hc, ↓reduceIte]
      apply congrArg (· % 3329#64)
      apply congrArg (acc + ·)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, ha_eq, hsub_eq, Crypto.wordBits]
      simp only [aW, cW, hc, hc', ↓reduceIte]
      try rfl
  have houter : ∀ (k : ℕ) (hk : k ≤ d),
      (Fin.foldl k (fun (x_2 : Fin 1 → Crypto.Word) (r : Fin k) =>
          Fin.foldl 256 (fun (x_3 : Fin 1 → Crypto.Word) (l : Fin 256) =>
            (if ¬j.1 < l.1 then
              if cand (finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) < 4 then
                (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                  ((x_3 ⟨0, Nat.zero_lt_one⟩ + (A_mat (finProdFinEquiv (i, finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, l))) % 3329) *
                    cand (finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩))) % 3329), ())
              else
                (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                  ((x_3 ⟨0, Nat.zero_lt_one⟩ + (A_mat (finProdFinEquiv (i, finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, l))) % 3329) *
                    (3329 + cand (finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)))) % 3329), ())
            else
              if cand (finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) < 4 then
                (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                  ((x_3 ⟨0, Nat.zero_lt_one⟩ + (3329 - A_mat (finProdFinEquiv (i, finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, l))) % 3329) *
                    cand (finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩))) % 3329), ())
              else
                (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                  ((x_3 ⟨0, Nat.zero_lt_one⟩ + (3329 - A_mat (finProdFinEquiv (i, finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, l))) % 3329) *
                    (3329 + cand (finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)))) % 3329), ())).1)
            x_2)
        (fun _ => (0 : Crypto.Word))) ⟨0, Nat.zero_lt_one⟩ =
      BitVec.ofNat 64 ((∑ r : Fin k, ∑ l : Fin 256, term ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩ l) % 3329) := by
    intro k hk
    induction k with
    | zero => simp [Fin.foldl_zero]
    | succ k ih =>
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      dsimp only [Fin.val_last, Fin.val_castSucc]
      have hprev := ih (Nat.le_of_succ_le hk)
      rw [foldl_vec1_congr_zero_box ⟨0, Nat.zero_lt_one⟩ _ (fun acc l => (acc + BitVec.ofNat 64 (term ⟨k, hk⟩ l)) % 3329#64)
        (fun x_3 l => by
          have hs := hterm_eq ⟨k, hk⟩ l (x_3 ⟨0, Nat.zero_lt_one⟩)
          by_cases h1 : j.1 < l.1 <;>
            by_cases h2 : cand (finProdFinEquiv (⟨k, hk⟩, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) < 4 <;>
            simp only [h1, h2, not_true_eq_false, not_false_eq_true, ↓reduceIte, Function.update_self] at hs ⊢ <;> exact hs),
        hprev, foldl_mod3329_eq_box (fun l => term ⟨k, hk⟩ l) (fun l => hterm_lt ⟨k, hk⟩ l) _ (Nat.mod_lt _ (by decide))]
      apply congrArg (BitVec.ofNat 64)
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  simpa only [term] using houter d le_rfl

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2000 in
/-- Exact denotation of `mlkemNegacyclicAccRowQProc d`: computes the exact mod-`3329` negacyclic
row product `(aRow * cand) mod 3329` into `outPoly`. -/
theorem den_mlkemNegacyclicAccRowQProc (d : ℕ)
    (aRow : Fin (d * 256) → Crypto.Word)
    (cand : Fin (d * 256) → Crypto.Word)
    (hcand : ∀ idx, (absSmallWord (cand idx)).toNat ≤ 3)
    (outPoly : Fin 256 → Crypto.Word) :
    ⟦mlkemNegacyclicAccRowQProc d⟧ { aRow, cand } { outPoly } =
      .done { outPoly := fun j : Fin 256 =>
        BitVec.ofNat 64 ((∑ k : Fin d, ∑ l : Fin 256,
          let a := (aRow ⟨k.1 * 256 + l.1, by have := k.2; have := l.2; nlinarith⟩).toNat % 3329
          if l.1 ≤ j.1 then
            let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
              have := k.2; have := (j - l).2; nlinarith⟩)).toNat
            a * c
          else
            let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
              have := k.2; have := (j - l).2; nlinarith⟩)).toNat
            (3329 - a) * c) % 3329) } := by
  have hacc : ∀ (j : Fin 256),
      (Fin.foldl d
        (fun (x_2 : Fin 1 → Crypto.Word) (k : Fin d) =>
          Fin.foldl 256
            (fun (x_3 : Fin 1 → Crypto.Word) (l : Fin 256) =>
              (if ¬j.1 < l.1 then
                if cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) < 4 then
                  (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                    ((x_3 ⟨0, Nat.zero_lt_one⟩ + (aRow (finProdFinEquiv (k, l)) % 3329) *
                      cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩))) % 3329), ())
                else
                  (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                    ((x_3 ⟨0, Nat.zero_lt_one⟩ + (aRow (finProdFinEquiv (k, l)) % 3329) *
                      (3329 + cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)))) % 3329), ())
              else
                if cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) < 4 then
                  (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                    ((x_3 ⟨0, Nat.zero_lt_one⟩ + (3329 - aRow (finProdFinEquiv (k, l)) % 3329) *
                      cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩))) % 3329), ())
                else
                  (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                    ((x_3 ⟨0, Nat.zero_lt_one⟩ + (3329 - aRow (finProdFinEquiv (k, l)) % 3329) *
                      (3329 + cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)))) % 3329), ())).1)
            x_2)
        (fun _ => (0 : Crypto.Word))) ⟨0, Nat.zero_lt_one⟩ =
      BitVec.ofNat 64 ((∑ k : Fin d, ∑ l : Fin 256,
        let a := (aRow ⟨k.1 * 256 + l.1, by have := k.2; have := l.2; nlinarith⟩).toNat % 3329
        if l.1 ≤ j.1 then
          let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
            have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          a * c
        else
          let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
            have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          (3329 - a) * c) % 3329) := by
    intro j
    let A_mat : Fin (d * (d * 256)) → Crypto.Word :=
      fun idx => aRow ⟨idx.1 % (d * 256), Nat.mod_lt _ (by
        by_contra h
        have h0 : d * 256 = 0 := by omega
        rw [h0, mul_zero] at idx; exact Fin.elim0 idx)⟩
    have hd_pos : 0 < d ∨ d = 0 := by omega
    rcases hd_pos with hd_pos | rfl
    · have h0 := mlkemCheckEBox_acc_eq A_mat cand hcand ⟨0, hd_pos⟩ j
      have hA_eq : ∀ (k : Fin d) (l : Fin 256),
          A_mat (finProdFinEquiv (⟨0, hd_pos⟩, finProdFinEquiv (k, l))) = aRow (finProdFinEquiv (k, l)) := by
        intro k l
        dsimp only [A_mat]
        apply congrArg aRow
        apply Fin.ext
        have hlt : (finProdFinEquiv (k, l)).1 < d * 256 := (finProdFinEquiv (k, l)).2
        have hval : (finProdFinEquiv (⟨0, hd_pos⟩, finProdFinEquiv (k, l))).1 = (finProdFinEquiv (k, l)).1 := by
          simp [finProdFinEquiv]
        simp only [hval, Nat.mod_eq_of_lt hlt]
      have hAflat_eq : ∀ (k : Fin d) (l : Fin 256),
          A_mat ⟨((0 : ℕ) * d + k.1) * 256 + l.1, by have := k.2; have := l.2; nlinarith⟩ =
            aRow ⟨k.1 * 256 + l.1, by have := k.2; have := l.2; nlinarith⟩ := by
        intro k l
        dsimp only [A_mat]
        apply congrArg aRow
        apply Fin.ext
        have hlt : k.1 * 256 + l.1 < d * 256 := by have := k.2; have := l.2; nlinarith
        simp [Nat.mod_eq_of_lt hlt]
      simpa only [hA_eq, hAflat_eq] using h0
    · simp [Fin.foldl_zero]
  let target : Fin 256 → Crypto.Word := fun j =>
    BitVec.ofNat 64 ((∑ k : Fin d, ∑ l : Fin 256,
      let a := (aRow ⟨k.1 * 256 + l.1, by have := k.2; have := l.2; nlinarith⟩).toNat % 3329
      if l.1 ≤ j.1 then
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
          have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        a * c
      else
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
          have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        (3329 - a) * c) % 3329)
  run_proc [mlkemNegacyclicAccRowQProc]
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  dsimp only
  trans Fin.foldl 256 (fun x j => Function.update x j (target j)) outPoly
  · refine fin_foldl_congr_box rfl fun x j => ?_
    apply congrArg (Function.update x j)
    exact hacc j
  · exact Crypto.foldl_update (fun j _ => target j) outPoly

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2000 in
/-- Exact denotation of Pass 2 (`mlkemCheckEBoxNormQProc d η₁`): whenever `η₁ < 2^64` and
`∀ idx, (absSmallWord (cand idx)).toNat ≤ 3`, sets `eOk[0] = 1` iff every centered mod-`3329`
residual coordinate satisfies `(checkResidualInt d A_flat t_vec cand i j).natAbs ≤ η₁`, and
when `eOk[0] = 1`, `eNormSq[0] = BitVec.ofNat 64 (∑ i, ∑ j, (checkResidualInt ...).natAbs ^ 2)`. -/
theorem den_mlkemCheckEBoxNormQProc (d η₁ : ℕ) (hη64 : η₁ < 2 ^ 64)
    (A_mat : Fin (d * (d * 256)) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word)
    (cand : Fin (d * 256) → Crypto.Word)
    (hcand : ∀ idx, (absSmallWord (cand idx)).toNat ≤ 3)
    (eOk eNormSq : Fin 1 → Crypto.Word) :
    let A_flat : Fin (d * d * 256) → Crypto.Word :=
      fun idx => A_mat ⟨idx.1, by have := idx.2; nlinarith⟩
    ∃ (eOk' eNormSq' : Fin 1 → Crypto.Word),
      ⟦mlkemCheckEBoxNormQProc d η₁⟧ { A_mat, t_vec, cand } { eOk, eNormSq } =
        .done { eOk := eOk', eNormSq := eNormSq' } ∧
      eOk' 0 = (if ∀ (i : Fin d) (j : Fin 256), (checkResidualInt d A_flat t_vec cand i j).natAbs ≤ η₁
                then 1#64 else 0#64) ∧
      ((∀ (i : Fin d) (j : Fin 256), (checkResidualInt d A_flat t_vec cand i j).natAbs ≤ η₁) →
        eNormSq' 0 = BitVec.ofNat 64
          (∑ i : Fin d, ∑ j : Fin 256, (checkResidualInt d A_flat t_vec cand i j).natAbs ^ 2)) := by
  intro A_flat
  have hdiff_eq : ∀ (i : Fin d) (j : Fin 256),
      let acc := (∑ k : Fin d, ∑ l : Fin 256,
        let a := (A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by
          have := i.2; have := k.2; have := l.2; nlinarith⟩).toNat % 3329
        if l.1 ≤ j.1 then
          let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
            have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          a * c
        else
          let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
            have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          (3329 - a) * c) % 3329
      let t := (t_vec ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).toNat % 3329
      (t_vec (finProdFinEquiv (i, j)) % 3329 + ((3329 : ℕ) : Crypto.Word) - BitVec.ofNat 64 acc) % 3329 =
        BitVec.ofNat 64 ((t + 3329 - acc) % 3329) := by
    intro i j acc t
    have ht_idx : t_vec (finProdFinEquiv (i, j)) =
        t_vec ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩ := by
      congr 1; ext; simp [finProdFinEquiv]; ring
    rw [ht_idx]
    have ht_eq : (t_vec ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩ % 3329).toNat = t := by
      simp [t, BitVec.toNat_umod]
    have ht_lt : t < 3329 := Nat.mod_lt _ (by decide)
    have hacc_lt : acc < 3329 := Nat.mod_lt _ (by decide)
    have h3329 : (3329 : Crypto.Word).toNat = 3329 := by decide
    have h3329c : ((3329 : ℕ) : Crypto.Word).toNat = 3329 := by decide
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_sub_of_le]
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ht_eq, h3329, h3329c, Crypto.wordBits]
      have h1 : (t + 3329) % 2 ^ 64 = t + 3329 := Nat.mod_eq_of_lt (by omega)
      have h2 : acc % 2 ^ 64 = acc := Nat.mod_eq_of_lt (by omega)
      have h4 : (t + 3329 - acc) % 3329 % 2 ^ 64 = (t + 3329 - acc) % 3329 :=
        Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
      rw [h1, h2, h4]
    · rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat, ht_eq, h3329c]
      have h1 : (t + 3329) % 2 ^ 64 = t + 3329 := Nat.mod_eq_of_lt (by omega)
      have h2 : acc % 2 ^ 64 = acc := Nat.mod_eq_of_lt (by omega)
      omega
  let diffWord (i : Fin d) (j : Fin 256) : Crypto.Word :=
    BitVec.ofNat 64
      (((t_vec ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).toNat % 3329 + 3329 -
        (∑ k : Fin d, ∑ l : Fin 256,
          let a := (A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by have := i.2; have := k.2; have := l.2; nlinarith⟩).toNat % 3329
          if l.1 ≤ j.1 then
            a * (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          else
            (3329 - a) * (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by have := k.2; have := (j - l).2; nlinarith⟩)).toNat) % 3329) % 3329)
  have hres_abs : ∀ (i : Fin d) (j : Fin 256),
      (absCentered3329 (diffWord i j)).toNat = (checkResidualInt d A_flat t_vec cand i j).natAbs :=
    fun i j => absCentered3329_eq_natAbs_residual d A_flat t_vec cand i j
  let coordStep (i : Fin d) (j : Fin 256)
      (st : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit) :
      (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit :=
    let dW := diffWord i j
    if dW < 1665 then
      if ¬((η₁ : Crypto.Word) < dW) then
        (st.1, Function.update st.2.1 ⟨0, Nat.zero_lt_one⟩ (st.2.1 ⟨0, Nat.zero_lt_one⟩ + dW * dW), ())
      else
        (Function.update st.1 ⟨0, Nat.zero_lt_one⟩ 0, st.2.1, ())
    else
      if ¬((η₁ : Crypto.Word) < 3329 - dW) then
        (st.1, Function.update st.2.1 ⟨0, Nat.zero_lt_one⟩
          (st.2.1 ⟨0, Nat.zero_lt_one⟩ + (3329 - dW) * (3329 - dW)), ())
      else
        (Function.update st.1 ⟨0, Nat.zero_lt_one⟩ 0, st.2.1, ())
  have hcoord_spec : ∀ (i : Fin d) (j : Fin 256)
      (st : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit),
      (coordStep i j st).1 0 =
        (if (checkResidualInt d A_flat t_vec cand i j).natAbs ≤ η₁ then st.1 0 else 0#64) ∧
      ((checkResidualInt d A_flat t_vec cand i j).natAbs ≤ η₁ →
        (coordStep i j st).2.1 0 =
          st.2.1 0 + BitVec.ofNat 64 ((checkResidualInt d A_flat t_vec cand i j).natAbs ^ 2)) := by
    intro i j st
    dsimp only [coordStep]
    have habs_eq := hres_abs i j
    by_cases hlt : diffWord i j < 1665
    · have hlt' : diffWord i j < 1665#64 := hlt
      have habs : absCentered3329 (diffWord i j) = diffWord i j := by
        unfold absCentered3329; simp [hlt']
      rw [ite_eq_left hlt]
      by_cases hleη : ¬((η₁ : Crypto.Word) < diffWord i j)
      · have hbound : (checkResidualInt d A_flat t_vec cand i j).natAbs ≤ η₁ := by
          rw [← habs_eq, habs]; exact (word_not_lt_nat_iff _ hη64).mp hleη
        rw [ite_eq_left hleη, ite_eq_left hbound]
        refine ⟨rfl, fun _ => ?_⟩
        dsimp only
        have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
        simp only [h0, Function.update_self]
        rw [← habs_eq, habs]
        apply congrArg (st.2.1 0 + ·)
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat, pow_two]
      · have hnot : ¬((checkResidualInt d A_flat t_vec cand i j).natAbs ≤ η₁) := by
          rw [← habs_eq, habs]; intro h; exact hleη ((word_not_lt_nat_iff _ hη64).mpr h)
        rw [ite_eq_right hleη, ite_eq_right hnot]
        exact ⟨by simp [Function.update_self], fun h => absurd h hnot⟩
    · have hlt' : ¬(diffWord i j < 1665#64) := hlt
      have habs : absCentered3329 (diffWord i j) = 3329 - diffWord i j := by
        unfold absCentered3329; simp [hlt']
      rw [ite_eq_right hlt]
      by_cases hleη : ¬((η₁ : Crypto.Word) < 3329 - diffWord i j)
      · have hbound : (checkResidualInt d A_flat t_vec cand i j).natAbs ≤ η₁ := by
          rw [← habs_eq, habs]; exact (word_not_lt_nat_iff _ hη64).mp hleη
        rw [ite_eq_left hleη, ite_eq_left hbound]
        refine ⟨rfl, fun _ => ?_⟩
        dsimp only
        have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
        simp only [h0, Function.update_self]
        rw [← habs_eq, habs]
        apply congrArg (st.2.1 0 + ·)
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat, pow_two]
      · have hnot : ¬((checkResidualInt d A_flat t_vec cand i j).natAbs ≤ η₁) := by
          rw [← habs_eq, habs]; intro h; exact hleη ((word_not_lt_nat_iff _ hη64).mpr h)
        rw [ite_eq_right hleη, ite_eq_right hnot]
        exact ⟨by simp [Function.update_self], fun h => absurd h hnot⟩
  have hinner_fold : ∀ (i : Fin d) (st0 : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit),
      let res := Fin.foldl 256 (fun st j => coordStep i j st) st0
      res.1 0 = (if ∀ j : Fin 256, (checkResidualInt d A_flat t_vec cand i j).natAbs ≤ η₁ then st0.1 0 else 0#64) ∧
      ((∀ j : Fin 256, (checkResidualInt d A_flat t_vec cand i j).natAbs ≤ η₁) →
        res.2.1 0 = st0.2.1 0 + BitVec.ofNat 64 (∑ j : Fin 256, (checkResidualInt d A_flat t_vec cand i j).natAbs ^ 2)) := by
    intro i st0
    suffices h : ∀ (k : ℕ) (hk : k ≤ 256),
        let res := Fin.foldl k (fun st (j : Fin k) => coordStep i ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ st) st0
        res.1 0 = (if ∀ j : Fin k, (checkResidualInt d A_flat t_vec cand i ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩).natAbs ≤ η₁
                   then st0.1 0 else 0#64) ∧
        ((∀ j : Fin k, (checkResidualInt d A_flat t_vec cand i ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩).natAbs ≤ η₁) →
          res.2.1 0 = st0.2.1 0 + BitVec.ofNat 64
            (∑ j : Fin k, (checkResidualInt d A_flat t_vec cand i ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩).natAbs ^ 2)) by
      exact h 256 le_rfl
    intro k hk
    induction k with
    | zero =>
      simp [Fin.foldl_zero]
    | succ k ih =>
      rw [Fin.foldl_succ_last]
      have hle : k ≤ 256 := Nat.le_of_succ_le hk
      obtain ⟨ih1, ih2⟩ := ih hle
      dsimp only [Fin.val_castSucc, Fin.val_last] at ih1 ih2 ⊢
      obtain ⟨hc1, hc2⟩ := hcoord_spec i ⟨k, hk⟩
        (Fin.foldl k (fun st (j : Fin k) => coordStep i ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩ st) st0)
      have hall_iff : (∀ j : Fin (k + 1), (checkResidualInt d A_flat t_vec cand i ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩).natAbs ≤ η₁) ↔
          ((∀ j : Fin k, (checkResidualInt d A_flat t_vec cand i ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩).natAbs ≤ η₁) ∧
           (checkResidualInt d A_flat t_vec cand i ⟨k, hk⟩).natAbs ≤ η₁) := by
        constructor
        · intro hall; exact ⟨fun j => hall j.castSucc, hall (Fin.last k)⟩
        · rintro ⟨hp, hl⟩ j; exact Fin.lastCases hl (fun m => hp m) j
      constructor
      · rw [hc1, ih1]
        simp only [hall_iff]
        by_cases h1 : (checkResidualInt d A_flat t_vec cand i ⟨k, hk⟩).natAbs ≤ η₁ <;> simp [h1]
      · intro hall
        rw [hall_iff] at hall
        rw [hc2 hall.2, ih2 hall.1, Fin.sum_univ_castSucc]
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.add_mod]
  have houter_fold : ∀ (st0 : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit),
      let res := Fin.foldl d (fun st i => Fin.foldl 256 (fun st' j => coordStep i j st') st) st0
      res.1 0 = (if ∀ (i : Fin d) (j : Fin 256), (checkResidualInt d A_flat t_vec cand i j).natAbs ≤ η₁
                 then st0.1 0 else 0#64) ∧
      ((∀ (i : Fin d) (j : Fin 256), (checkResidualInt d A_flat t_vec cand i j).natAbs ≤ η₁) →
        res.2.1 0 = st0.2.1 0 + BitVec.ofNat 64
          (∑ i : Fin d, ∑ j : Fin 256, (checkResidualInt d A_flat t_vec cand i j).natAbs ^ 2)) := by
    intro st0
    suffices h : ∀ (k : ℕ) (hk : k ≤ d),
        let res := Fin.foldl k (fun st (i : Fin k) =>
          Fin.foldl 256 (fun st' j => coordStep ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ j st') st) st0
        res.1 0 = (if ∀ (i : Fin k) (j : Fin 256),
                      (checkResidualInt d A_flat t_vec cand ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ j).natAbs ≤ η₁
                   then st0.1 0 else 0#64) ∧
        ((∀ (i : Fin k) (j : Fin 256),
            (checkResidualInt d A_flat t_vec cand ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ j).natAbs ≤ η₁) →
          res.2.1 0 = st0.2.1 0 + BitVec.ofNat 64
            (∑ i : Fin k, ∑ j : Fin 256,
              (checkResidualInt d A_flat t_vec cand ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ j).natAbs ^ 2)) by
      exact h d le_rfl
    intro k hk
    induction k with
    | zero => simp [Fin.foldl_zero]
    | succ k ih =>
      rw [Fin.foldl_succ_last]
      have hle : k ≤ d := Nat.le_of_succ_le hk
      obtain ⟨ih1, ih2⟩ := ih hle
      dsimp only [Fin.val_castSucc, Fin.val_last] at ih1 ih2 ⊢
      obtain ⟨hi1, hi2⟩ := hinner_fold ⟨k, hk⟩
        (Fin.foldl k (fun st (i : Fin k) =>
          Fin.foldl 256 (fun st' j => coordStep ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ j st') st) st0)
      have hall_iff : (∀ (i : Fin (k + 1)) (j : Fin 256),
            (checkResidualInt d A_flat t_vec cand ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ j).natAbs ≤ η₁) ↔
          ((∀ (i : Fin k) (j : Fin 256),
            (checkResidualInt d A_flat t_vec cand ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ j).natAbs ≤ η₁) ∧
           (∀ j : Fin 256, (checkResidualInt d A_flat t_vec cand ⟨k, hk⟩ j).natAbs ≤ η₁)) := by
        constructor
        · intro hall; exact ⟨fun i j => hall i.castSucc j, fun j => hall (Fin.last k) j⟩
        · rintro ⟨hp, hl⟩ i j; exact Fin.lastCases hl (fun m => hp m) i j
      constructor
      · rw [hi1, ih1]
        simp only [hall_iff]
        by_cases h1 : ∀ j : Fin 256, (checkResidualInt d A_flat t_vec cand ⟨k, hk⟩ j).natAbs ≤ η₁ <;>
          simp [h1]
      · intro hall
        rw [hall_iff] at hall
        rw [hi2 hall.2, ih2 hall.1]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        rw [BitVec.add_assoc]
        apply congrArg (st0.2.1 0 + ·)
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Fin.val_castSucc, Fin.val_last,
          Nat.mod_add_mod, Nat.add_mod_mod]
  have hrow_den : ∀ (aRow : Fin (d * 256) → Crypto.Word) (outPoly : Fin 256 → Crypto.Word),
      ⟦mlkemNegacyclicAccRowQProc d⟧ { aRow, cand } { outPoly } =
        .done { outPoly := fun j : Fin 256 =>
          BitVec.ofNat 64 ((∑ k : Fin d, ∑ l : Fin 256,
            let a := (aRow ⟨k.1 * 256 + l.1, by have := k.2; have := l.2; nlinarith⟩).toNat % 3329
            if l.1 ≤ j.1 then
              let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
                have := k.2; have := (j - l).2; nlinarith⟩)).toNat
              a * c
            else
              let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
                have := k.2; have := (j - l).2; nlinarith⟩)).toNat
              (3329 - a) * c) % 3329) } :=
    fun aRow outPoly => den_mlkemNegacyclicAccRowQProc d aRow cand hcand outPoly
  run_proc [mlkemCheckEBoxNormQProc, hrow_den]
  have hgoal : ∀ st : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit,
      st = Fin.foldl d (fun st i => Fin.foldl 256 (fun st' j => coordStep i j st') st)
        (Function.update eOk ⟨0, Nat.zero_lt_one⟩ 1, Function.update eNormSq ⟨0, Nat.zero_lt_one⟩ 0, ()) →
      ∃ (eOk' eNormSq' : Fin 1 → Crypto.Word),
        (ITree.done st : Comp Arity.empty.withCoin.qsig _) = ITree.done (eOk', eNormSq', ()) ∧
        eOk' 0 = (if ∀ (i : Fin d) (j : Fin 256), (checkResidualInt d A_flat t_vec cand i j).natAbs ≤ η₁
                  then 1#64 else 0#64) ∧
        ((∀ (i : Fin d) (j : Fin 256), (checkResidualInt d A_flat t_vec cand i j).natAbs ≤ η₁) →
          eNormSq' 0 = BitVec.ofNat 64
            (∑ i : Fin d, ∑ j : Fin 256, (checkResidualInt d A_flat t_vec cand i j).natAbs ^ 2)) := by
    intro st hst; subst hst
    set st_res := Fin.foldl d (fun st i => Fin.foldl 256 (fun st' j => coordStep i j st') st)
      (Function.update eOk ⟨0, Nat.zero_lt_one⟩ 1, Function.update eNormSq ⟨0, Nat.zero_lt_one⟩ 0, ())
    obtain ⟨ho1, ho2⟩ := houter_fold
      (Function.update eOk ⟨0, Nat.zero_lt_one⟩ 1, Function.update eNormSq ⟨0, Nat.zero_lt_one⟩ 0, ())
    refine ⟨st_res.1, st_res.2.1, ?_, ?_, fun hall => ?_⟩
    · rcases st_res with ⟨a, b, ⟨⟩⟩
      rfl
    · rw [show st_res.1 0 = _ from ho1]
      dsimp only
      have h1 : (Function.update eOk ⟨0, Nat.zero_lt_one⟩ (1 : Crypto.Word)) 0 = 1#64 := by
        simp [Function.update_self]
      rw [h1]
    · have h0 := ho2 hall
      dsimp only at h0
      have hinit : (Function.update eNormSq ⟨0, Nat.zero_lt_one⟩ (0 : Crypto.Word)) 0 = 0#64 := rfl
      rw [hinit, BitVec.zero_add] at h0
      exact h0
  refine hgoal _ ?_
  refine fin_foldl_congr_box ?_ fun s i => ?_
  · rfl
  rcases s with ⟨s1, s2, ⟨⟩⟩
  dsimp only
  have hinner_wrap : ∀ {α β : Type} (p : α × β × Unit), (p.1, p.2.1, ()) = p := by
    intro α β ⟨a, b, ⟨⟩⟩; rfl
  rw [hinner_wrap]
  refine fin_foldl_congr_box rfl fun x j => ?_
  rcases x with ⟨x1, x2, ⟨⟩⟩
  have hA_idx : ∀ (k : Fin d) (l : Fin 256),
      A_mat (finProdFinEquiv (i, ⟨k.1 * 256 + l.1, by have := k.2; have := l.2; nlinarith⟩)) =
        A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by have := i.2; have := k.2; have := l.2; nlinarith⟩ := by
    intro k l; dsimp only [A_flat]; apply congrArg A_mat; apply Fin.ext
    simp [finProdFinEquiv]; nlinarith
  have hdW : (t_vec (finProdFinEquiv (i, j)) % 3329 + 3329 -
      BitVec.ofNat 64 ((∑ k : Fin d, ∑ l : Fin 256,
        let a := (A_mat (finProdFinEquiv (i, ⟨k.1 * 256 + l.1, by have := k.2; have := l.2; nlinarith⟩))).toNat % 3329
        if l.1 ≤ j.1 then
          let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
            have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          a * c
        else
          let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
            have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          (3329 - a) * c) % 3329)) % 3329 = diffWord i j := by
    simp only [hA_idx]
    exact hdiff_eq i j
  dsimp only [coordStep]
  rw [hdW]
  split_ifs <;> rfl

/-- **Exact Unconditional Denotation of `mlkemCheckCandBoxQProc d η₁ R`**:
for every `d ≤ 4`, `η₁ ≤ 3`, `R < 2^64`, and **arbitrary** `A_mat`, `t_vec`, `cand` (with NO
precondition on `cand`!), `mlkemCheckCandBoxQProc d η₁ R` terminates with `ok[0] = 1` iff
`checkCandBoxProp d η₁ R A_flat t_vec cand` holds! -/
theorem den_mlkemCheckCandBoxQProc (d η₁ R : ℕ) (hd : d ≤ 4) (hη : η₁ ≤ 3) (hR : R < 2 ^ 64)
    (A_mat : Fin (d * (d * 256)) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word)
    (cand : Fin (d * 256) → Crypto.Word)
    (ok : Fin 1 → Crypto.Word) :
    let A_flat : Fin (d * d * 256) → Crypto.Word :=
      fun idx => A_mat ⟨idx.1, by have := idx.2; nlinarith⟩
    ⟦mlkemCheckCandBoxQProc d η₁ R⟧ { A_mat, t_vec, cand } { ok } =
      .done { ok := fun _ => if checkCandBoxProp d η₁ R A_flat t_vec cand then 1#64 else 0#64 } := by
  intro A_flat
  have hη64 : η₁ < 2 ^ 64 := lt_of_le_of_lt hη (by decide)
  obtain ⟨sOk', sNormSq', hsden, hsOk_eq, hsNorm_eq⟩ :=
    den_mlkemCheckSBoxNormQProc d η₁ hη64 cand (fun _ => 0) (fun _ => 0)
  run_proc [mlkemCheckCandBoxQProc]
  rw [hsden]
  simp only [ITree.done_bind]
  by_cases hs : ∀ idx : Fin (d * 256), (absSmallWord (cand idx)).toNat ≤ η₁
  · have hcand3 : ∀ idx : Fin (d * 256), (absSmallWord (cand idx)).toNat ≤ 3 :=
      fun idx => (hs idx).trans hη
    have hsOk1 : sOk' ⟨0, Nat.zero_lt_one⟩ = 1 := by simpa [hs] using hsOk_eq
    have hxor1 : (sOk' ⟨0, Nat.zero_lt_one⟩ : Crypto.Word) ^^^ 1 = 0 := by
      rw [hsOk1]; decide
    simp only [hxor1, ↓reduceIte]
    obtain ⟨eOk', eNormSq', heden, heOk_eq, heNorm_eq⟩ :=
      den_mlkemCheckEBoxNormQProc d η₁ hη64 A_mat t_vec cand hcand3 (fun _ => 0) (fun _ => 0)
    rw [heden]
    simp only [ITree.map]
    refine congrArg ITree.done (Prod.ext ?_ rfl)
    funext z; have hz : z = 0 := Subsingleton.elim z 0; subst hz
    by_cases he : ∀ (i : Fin d) (j : Fin 256), (checkResidualInt d A_flat t_vec cand i j).natAbs ≤ η₁
    · have heOk1 : eOk' ⟨0, Nat.zero_lt_one⟩ = 1 := by
        change eOk' 0 = 1#64
        rw [heOk_eq]
        exact ite_eq_left he
      have hxor_e : (eOk' ⟨0, Nat.zero_lt_one⟩ : Crypto.Word) ^^^ 1 = 0 := by
        rw [heOk1]; decide
      simp only [hxor_e, ↓reduceIte]
      have htot_eq : sNormSq' ⟨0, Nat.zero_lt_one⟩ + eNormSq' ⟨0, Nat.zero_lt_one⟩ =
          BitVec.ofNat 64 (checkNorm3329Nat d A_flat t_vec cand) := by
        have h1 : sNormSq' ⟨0, Nat.zero_lt_one⟩ =
            BitVec.ofNat 64 (∑ idx : Fin (d * 256), (absSmallWord (cand idx)).toNat ^ 2) :=
          hsNorm_eq hs
        have h2 : eNormSq' ⟨0, Nat.zero_lt_one⟩ =
            BitVec.ofNat 64 (∑ i : Fin d, ∑ j : Fin 256, (checkResidualInt d A_flat t_vec cand i j).natAbs ^ 2) :=
          heNorm_eq he
        rw [h1, h2]
        have hsum_eq :
            (∑ idx : Fin (d * 256), (absSmallWord (cand idx)).toNat ^ 2) +
            (∑ i : Fin d, ∑ j : Fin 256, (checkResidualInt d A_flat t_vec cand i j).natAbs ^ 2) =
            checkNorm3329Nat d A_flat t_vec cand := by
          unfold checkNorm3329Nat
          refine congrArg ((∑ idx : Fin (d * 256), (absSmallWord (cand idx)).toNat ^ 2) + ·) ?_
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          exact congrArg (· ^ 2) (absCentered3329_eq_natAbs_residual d A_flat t_vec cand i j).symm
        rw [← hsum_eq]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.add_mod]
      have hlt64 : checkNorm3329Nat d A_flat t_vec cand < 2 ^ 64 :=
        (checkNorm3329Nat_lt_two_pow_32 hd A_flat t_vec cand hcand3).trans (by decide)
      have hle_iff : (¬((R : Crypto.Word) < sNormSq' ⟨0, Nat.zero_lt_one⟩ + eNormSq' ⟨0, Nat.zero_lt_one⟩)) ↔
          checkNorm3329Nat d A_flat t_vec cand ≤ R := by
        rw [htot_eq, word_not_lt_nat_iff _ hR, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      have hprop_iff : checkCandBoxProp d η₁ R A_flat t_vec cand ↔
          checkNorm3329Nat d A_flat t_vec cand ≤ R := by
        unfold checkCandBoxProp
        exact ⟨fun h => h.2.2, fun h => ⟨hs, he, h⟩⟩
      by_cases hnorm : checkNorm3329Nat d A_flat t_vec cand ≤ R
      · have hc1 : ¬((R : Crypto.Word) < sNormSq' ⟨0, Nat.zero_lt_one⟩ + eNormSq' ⟨0, Nat.zero_lt_one⟩) :=
          hle_iff.mpr hnorm
        have hc2 : checkCandBoxProp d η₁ R A_flat t_vec cand := hprop_iff.mpr hnorm
        simp only [hc1, hc2, ↓reduceIte]; rfl
      · have hc1 : (R : Crypto.Word) < sNormSq' ⟨0, Nat.zero_lt_one⟩ + eNormSq' ⟨0, Nat.zero_lt_one⟩ :=
          Classical.byContradiction fun hn => hnorm (hle_iff.mp hn)
        have hc2 : ¬checkCandBoxProp d η₁ R A_flat t_vec cand := fun h => hnorm (hprop_iff.mp h)
        simp only [hc1, hc2, not_true_eq_false, ↓reduceIte]; rfl
    · have heOk0 : eOk' ⟨0, Nat.zero_lt_one⟩ = 0 := by
        change eOk' 0 = 0#64
        rw [heOk_eq]
        exact ite_eq_right he
      have hxor_e : ¬((eOk' ⟨0, Nat.zero_lt_one⟩ : Crypto.Word) ^^^ 1 = 0) := by
        rw [heOk0]; decide
      have hnot : ¬checkCandBoxProp d η₁ R A_flat t_vec cand := fun h => he h.2.1
      simp only [hxor_e, hnot, ↓reduceIte]; rfl
  · have hsOk0 : sOk' ⟨0, Nat.zero_lt_one⟩ = 0 := by simpa [hs] using hsOk_eq
    have hxor0 : ¬((sOk' ⟨0, Nat.zero_lt_one⟩ : Crypto.Word) ^^^ 1 = 0) := by
      rw [hsOk0]; decide
    have hnot : ¬checkCandBoxProp d η₁ R A_flat t_vec cand := fun h => hs h.1
    simp only [hxor0, hnot, ↓reduceIte, ITree.map]
    refine congrArg ITree.done (Prod.ext ?_ rfl)
    funext z; have hz : z = 0 := Subsingleton.elim z 0; subst hz; rfl

/-! ## 3. Parsed Public-Key Bridge & Unconditional `hunique_box` Discharge -/

/-- The flattened `A`-matrix parsed from `memOf key.publicKey` equals `keyAMat key` verbatim. -/
theorem parsedAFlat_eq_keyAMat {p : Minimal.MLKEMLike.ParameterSet} (hd : 1 ≤ p.rank)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) :
    (fun idx : Fin (p.rank * p.rank * 256) =>
      (memOf key.publicKey) (256 + 256 * idx.1)) = keyAMat key := by
  funext idx
  have h1 := (mlkemParsePubKey_on_keyCoins hd key).1 idx
  dsimp only at h1
  have hdiv : idx.divNat = ⟨idx.1 / 256, by have := idx.2; omega⟩ := by
    apply Fin.ext; rfl
  have hmod : idx.modNat = ⟨idx.1 % 256, Nat.mod_lt _ (by decide)⟩ := by
    apply Fin.ext; rfl
  change key.publicKey.getD (256 + 256 * idx.1) 0#64 = _
  rw [h1]
  unfold keyAMat
  simp only [hdiv, hmod]

/-- The `t`-vector parsed from `memOf key.publicKey` equals `keyTVec key` verbatim. -/
theorem parsedTOfPk_eq_keyTVec {p : Minimal.MLKEMLike.ParameterSet} (hd : 1 ≤ p.rank)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) :
    (fun idx : Fin (p.rank * 256) =>
      (memOf key.publicKey) (256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1)) = keyTVec key := by
  funext idx
  have h2 := (mlkemParsePubKey_on_keyCoins hd key).2 idx
  dsimp only at h2
  have hidx_eq : 256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1 =
      256 + p.rank * p.rank * 256 * 256 + 256 * idx.1 := by ring
  change key.publicKey.getD (256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1) 0#64 = _
  rw [hidx_eq, h2]
  unfold keyTVec
  have hsymm : finProdFinEquiv.symm idx = (idx.divNat, idx.modNat) := by
    apply finProdFinEquiv.injective
    rw [finProdFinEquiv.apply_symm_apply]
    apply Fin.ext
    simp [finProdFinEquiv, Fin.divNat, Fin.modNat]
    omega
  rw [hsymm]

/-- On every ML-KEM key (`p.η₁ ≤ 3`), `checkResidualInt` on `keySecretWords key` recovers
`key.e i j` with exact `natAbs`. -/
theorem checkResidualInt_keySecretWords_natAbs {p : Minimal.MLKEMLike.ParameterSet} (hη : p.η₁ ≤ 3)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) (i : Fin p.rank) (j : Fin 256) :
    (checkResidualInt p.rank (keyAMat key) (keyTVec key) (keySecretWords key) i j).natAbs =
      (key.e i j).natAbs := by
  rw [← absCentered3329_eq_natAbs_residual]
  -- Reuse the exact mod-3329 residual computation via `checkNorm3329Nat_on_keyCoins`'s ingredients
  have hacc_mod :
      ((∑ k : Fin p.rank, ∑ l : Fin 256,
        let a := (keyAMat key ⟨(i.1 * p.rank + k.1) * 256 + l.1, idxA_lt i k l.2⟩).toNat % 3329
        if l ≤ j then
          let c := (mod3329SmallWord (keySecretWords key ⟨k.1 * 256 + (j - l).1,
            by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          a * c
        else
          let c := (mod3329SmallWord (keySecretWords key ⟨k.1 * 256 + (j - l).1,
            by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          (3329 - a) * c : ℕ) : ℤ) % 3329 =
      (Minimal.negacyclicMulVec key.A key.s i j) % 3329 := by
    simp only [Minimal.negacyclicMulVec, Minimal.negacyclic, Nat.cast_sum]
    have hsum_mod : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → ℤ),
        (∀ x ∈ s, f x % 3329 = g x % 3329) → (∑ x ∈ s, f x) % 3329 = (∑ x ∈ s, g x) % 3329 := by
      intro ι _ s f g hfg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.add_emod,
          hfg a (Finset.mem_insert_self _ _), ih (fun x hx => hfg x (Finset.mem_insert_of_mem hx)),
          ← Int.add_emod]
    refine hsum_mod _ _ _ fun k _ => hsum_mod _ _ _ fun l _ => ?_
    have hidx_kl : finProdFinEquiv.symm ⟨k.1 * 256 + (j - l).1,
        by have := k.2; have := (j - l).2; nlinarith⟩ = (k, j - l) := by
      apply finProdFinEquiv.injective
      ext; simp [finProdFinEquiv]; omega
    have hcand_kl : keySecretWords key ⟨k.1 * 256 + (j - l).1,
        by have := k.2; have := (j - l).2; nlinarith⟩ =
        BitVec.ofInt 64 (key.s k (j - l)) := by
      simp only [keySecretWords, hidx_kl]
    have hA : (keyAMat key ⟨(i.1 * p.rank + k.1) * 256 + l.1, idxA_lt i k l.2⟩).toNat % 3329 =
        (key.A i k l).1 := by
      have hdiv : ((i.1 * p.rank + k.1) * 256 + l.1) / 256 = i.1 * p.rank + k.1 := by
        have := l.2; omega
      have hmod : ((i.1 * p.rank + k.1) * 256 + l.1) % 256 = l.1 := by
        have := l.2; omega
      have hij_div : (i.1 * p.rank + k.1) / p.rank = i.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := k.2; omega),
          Nat.div_eq_of_lt k.2, zero_add]
      have hij_mod : (i.1 * p.rank + k.1) % p.rank = k.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
      have hval : keyAMat key ⟨(i.1 * p.rank + k.1) * 256 + l.1, idxA_lt i k l.2⟩ =
          BitVec.ofInt 64 (key.A i k l).1 := by
        simp only [keyAMat, Fin.divNat, Fin.modNat, hdiv, hmod, hij_div, hij_mod]
      rw [hval, BitVec.toNat_ofInt]
      have ha_lt : (key.A i k l).1 < 3329 := (key.A i k l).2
      have : (((key.A i k l).1 : ℤ) % (2 : ℤ) ^ 64).toNat = (key.A i k l).1 := by
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast _
      rw [show ((2 ^ 64 : ℕ) : ℤ) = (2 : ℤ) ^ 64 by norm_num, this, Nat.mod_eq_of_lt ha_lt]
    obtain ⟨⟨hs_lo, hs_hi⟩, -⟩ := mlkem_keyCoins_s_e_bounds hη key k (j - l)
    by_cases hlj : l ≤ j
    · simp only [hlj, ↓reduceIte, hcand_kl, hA]
      exact (negacyclicTerm_mod3329 (key.A i k l) (key.s k (j - l)) hs_lo hs_hi).1
    · simp only [hlj, ↓reduceIte, hcand_kl, hA]
      have h2 := (negacyclicTerm_mod3329 (key.A i k l) (key.s k (j - l)) hs_lo hs_hi).2
      simpa only [neg_mul] using h2
  have hidx_ij : finProdFinEquiv.symm ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩ = (i, j) := by
    apply finProdFinEquiv.injective; ext; simp [finProdFinEquiv]; omega
  have ht_ij : (keyTVec key ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).toNat % 3329 =
      (key.t i j).toNat := by
    simp only [keyTVec, hidx_ij, BitVec.toNat_ofInt]
    have ht_nn : 0 ≤ key.t i j := Int.emod_nonneg _ (by decide)
    have ht_lt : key.t i j < 3329 := Int.emod_lt_of_pos _ (by decide)
    rw [show ((2 ^ 64 : ℕ) : ℤ) = (2 : ℤ) ^ 64 by norm_num,
      Int.emod_eq_of_lt ht_nn (by omega), Nat.mod_eq_of_lt (by omega)]
  set accN := (∑ k : Fin p.rank, ∑ l : Fin 256,
      let a := (keyAMat key ⟨(i.1 * p.rank + k.1) * 256 + l.1, idxA_lt i k l.2⟩).toNat % 3329
      if l ≤ j then
        let c := (mod3329SmallWord (keySecretWords key ⟨k.1 * 256 + (j - l).1,
          by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        a * c
      else
        let c := (mod3329SmallWord (keySecretWords key ⟨k.1 * 256 + (j - l).1,
          by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        (3329 - a) * c) % 3329
  have hacc_lt : accN < 3329 := Nat.mod_lt _ (by decide)
  have haccZ : (accN : ℤ) = (Minimal.negacyclicMulVec key.A key.s i j) % 3329 :=
    (Int.natCast_emod _ _).trans hacc_mod
  have hdiff : ((keyTVec key ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).toNat % 3329 +
      3329 - accN) % 3329 = (key.e i j % 3329).toNat := by
    rw [ht_ij]
    have ht_nn : 0 ≤ key.t i j := Int.emod_nonneg _ (by decide)
    have he_nn : 0 ≤ key.e i j % 3329 := Int.emod_nonneg _ (by decide)
    have hsub_eq : (((key.t i j).toNat + 3329 - accN : ℕ) : ℤ) % 3329 = key.e i j % 3329 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Int.toNat_of_nonneg ht_nn, haccZ]
      push_cast
      show ((Minimal.negacyclicMulVec key.A key.s i j + key.e i j) % 3329 + 3329 -
        Minimal.negacyclicMulVec key.A key.s i j % 3329) % 3329 = key.e i j % 3329
      rw [Int.sub_emod, Int.add_emod, Int.emod_self, add_zero, Int.emod_emod, Int.emod_emod,
        ← Int.sub_emod]
      have hcancel : (Minimal.negacyclicMulVec key.A key.s i j + key.e i j -
          Minimal.negacyclicMulVec key.A key.s i j) = key.e i j := by ring
      rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod, hcancel]
    have hcast : ((((key.t i j).toNat + 3329 - accN) % 3329 : ℕ) : ℤ) = key.e i j % 3329 := by
      rw [Int.natCast_emod]; exact hsub_eq
    omega
  obtain ⟨-, he_lo, he_hi⟩ := mlkem_keyCoins_s_e_bounds hη key i j
  rw [hdiff, absCentered3329_ofInt he_lo he_hi]

/-- **Completeness**: on EVERY `MLWE.Decodable 1 γ₀ (√R)` key (`1 ≤ p.rank`, `p.η₁ ≤ 3`),
`keySecretWords key` unconditionally satisfies `checkCandBoxProp p.rank p.η₁ R` against the
parsed public key `(A_flat, t')`! -/
theorem checkCandBoxProp_keySecretWords_of_decodable {p : Minimal.MLKEMLike.ParameterSet}
    (hd : 1 ≤ p.rank) (hη : p.η₁ ≤ 3) {γ₀ : ℝ} {R : ℕ}
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (hdec : MLWE.Decodable 1 γ₀ (√(R : ℝ)) (matrixOf key.A) (polys key.s) (polys key.e)) :
    let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
    let A_flat : Fin (p.rank * p.rank * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    let t' : Fin (p.rank * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1, by
        have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    checkCandBoxProp p.rank p.η₁ R A_flat t' (keySecretWords key) := by
  intro pk A_flat t'
  have hA : A_flat = keyAMat key := parsedAFlat_eq_keyAMat hd key
  have ht : t' = keyTVec key := parsedTOfPk_eq_keyTVec hd key
  rw [hA, ht]
  refine ⟨?_, ?_, checkNorm3329Nat_le_of_decodable hη key hdec⟩
  · intro idx
    unfold keySecretWords
    set i := (finProdFinEquiv.symm idx).1
    set j := (finProdFinEquiv.symm idx).2
    have hcb := centeredBinomial_bounds (key.secretBits i j)
    have hs_lo : -3 ≤ key.s i j := by
      change -(p.η₁ : ℤ) ≤ key.s i j ∧ key.s i j ≤ (p.η₁ : ℤ) at hcb; omega
    have hs_hi : key.s i j ≤ 3 := by
      change -(p.η₁ : ℤ) ≤ key.s i j ∧ key.s i j ≤ (p.η₁ : ℤ) at hcb; omega
    rw [absSmallWord_ofInt hs_lo hs_hi]
    change -(p.η₁ : ℤ) ≤ key.s i j ∧ key.s i j ≤ (p.η₁ : ℤ) at hcb
    omega
  · intro i j
    rw [checkResidualInt_keySecretWords_natAbs hη key i j]
    have hcb := centeredBinomial_bounds (key.errorBits i j)
    change -(p.η₁ : ℤ) ≤ key.e i j ∧ key.e i j ≤ (p.η₁ : ℤ) at hcb
    omega

/-- **Unconditional `hunique_box` for ML-KEM-512 (`η₁ = 3, R = 1785`)**:
from `UniqueAtBall512`, EVERY candidate passing `checkCandBoxProp 2 3 1785` equals
`keySecretWords key`! -/
theorem mlkem512_hunique_box
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (huniq : UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e)) :
    let pk : Fin (mlkemFullPubKeyWords 2) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
    let A_flat : Fin (2 * 2 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    let t' : Fin (2 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 2 * (2 * 256) * 256 + 256 * idx.1, by
        have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    ∀ cand : Fin (2 * 256) → Crypto.Word,
      checkCandBoxProp 2 3 1785 A_flat t' cand →
      cand = keySecretWords (p := ⟨2, 3, 2, 10, 4⟩) key := by
  intro pk A_flat t' cand hbox
  have hA : A_flat = keyAMat (p := ⟨2, 3, 2, 10, 4⟩) key := parsedAFlat_eq_keyAMat (by decide) key
  have ht : t' = keyTVec (p := ⟨2, 3, 2, 10, 4⟩) key := parsedTOfPk_eq_keyTVec (by decide) key
  rw [hA, ht] at hbox
  exact eq_keySecretWords_of_uniqueAtBall512 key huniq cand hbox.1 hbox.2.1 hbox.2.2

/-- **Unconditional `hunique_box` for ML-KEM-768 (`η₁ = 2, R = 1775`)**:
from `UniqueAt 2 2`, EVERY candidate passing `checkCandBoxProp 3 2 1775` equals
`keySecretWords key`! -/
theorem mlkem768_hunique_box
    (key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329)
    (huniq : UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e)) :
    let pk : Fin (mlkemFullPubKeyWords 3) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
    let A_flat : Fin (3 * 3 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    let t' : Fin (3 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 3 * (3 * 256) * 256 + 256 * idx.1, by
        have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    ∀ cand : Fin (3 * 256) → Crypto.Word,
      checkCandBoxProp 3 2 1775 A_flat t' cand →
      cand = keySecretWords (p := ⟨3, 2, 2, 10, 4⟩) key := by
  intro pk A_flat t' cand hbox
  have hA : A_flat = keyAMat (p := ⟨3, 2, 2, 10, 4⟩) key := parsedAFlat_eq_keyAMat (by decide) key
  have ht : t' = keyTVec (p := ⟨3, 2, 2, 10, 4⟩) key := parsedTOfPk_eq_keyTVec (by decide) key
  rw [hA, ht] at hbox
  exact eq_keySecretWords_of_uniqueAt (p := ⟨3, 2, 2, 10, 4⟩) (by decide) key huniq cand
    hbox.1 hbox.2.1

/-- **Unconditional `hunique_box` for ML-KEM-1024 (`η₁ = 2, R = 2215`)**:
from `UniqueAt 2 2`, EVERY candidate passing `checkCandBoxProp 4 2 2215` equals
`keySecretWords key`! -/
theorem mlkem1024_hunique_box
    (key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329)
    (huniq : UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e)) :
    let pk : Fin (mlkemFullPubKeyWords 4) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
    let A_flat : Fin (4 * 4 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    let t' : Fin (4 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 4 * (4 * 256) * 256 + 256 * idx.1, by
        have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    ∀ cand : Fin (4 * 256) → Crypto.Word,
      checkCandBoxProp 4 2 2215 A_flat t' cand →
      cand = keySecretWords (p := ⟨4, 2, 2, 11, 5⟩) key := by
  intro pk A_flat t' cand hbox
  have hA : A_flat = keyAMat (p := ⟨4, 2, 2, 11, 5⟩) key := parsedAFlat_eq_keyAMat (by decide) key
  have ht : t' = keyTVec (p := ⟨4, 2, 2, 11, 5⟩) key := parsedTOfPk_eq_keyTVec (by decide) key
  rw [hA, ht] at hbox
  exact eq_keySecretWords_of_uniqueAt (p := ⟨4, 2, 2, 11, 5⟩) (by decide) key huniq cand
    hbox.1 hbox.2.1

/-- **Exact Good-Key Characterization for ML-KEM-512**: on every `(Decodable ∧ UniqueAtBall512)` key,
`checkCandBoxProp 2 3 1785 A_flat t' cand ↔ cand = keySecretWords key`! -/
theorem mlkem512_checkCandBoxProp_iff_of_good_key
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (hdec : MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e))
    (huniq : UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e)) :
    let pk : Fin (mlkemFullPubKeyWords 2) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
    let A_flat : Fin (2 * 2 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    let t' : Fin (2 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 2 * (2 * 256) * 256 + 256 * idx.1, by
        have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    ∀ cand : Fin (2 * 256) → Crypto.Word,
      checkCandBoxProp 2 3 1785 A_flat t' cand ↔ cand = keySecretWords (p := ⟨2, 3, 2, 10, 4⟩) key := by
  intro pk A_flat t' cand
  refine ⟨mlkem512_hunique_box key huniq cand, fun h => ?_⟩
  subst h
  exact checkCandBoxProp_keySecretWords_of_decodable (p := ⟨2, 3, 2, 10, 4⟩) (by decide) (by decide) key hdec

/-- **Exact Good-Key Characterization for ML-KEM-768**: on every `(Decodable ∧ UniqueAt 2 2)` key,
`checkCandBoxProp 3 2 1775 A_flat t' cand ↔ cand = keySecretWords key`! -/
theorem mlkem768_checkCandBoxProp_iff_of_good_key
    (key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329)
    (hdec : MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e))
    (huniq : UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e)) :
    let pk : Fin (mlkemFullPubKeyWords 3) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
    let A_flat : Fin (3 * 3 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    let t' : Fin (3 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 3 * (3 * 256) * 256 + 256 * idx.1, by
        have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    ∀ cand : Fin (3 * 256) → Crypto.Word,
      checkCandBoxProp 3 2 1775 A_flat t' cand ↔ cand = keySecretWords (p := ⟨3, 2, 2, 10, 4⟩) key := by
  intro pk A_flat t' cand
  refine ⟨mlkem768_hunique_box key huniq cand, fun h => ?_⟩
  subst h
  exact checkCandBoxProp_keySecretWords_of_decodable (p := ⟨3, 2, 2, 10, 4⟩) (by decide) (by decide) key hdec

/-- **Exact Good-Key Characterization for ML-KEM-1024**: on every `(Decodable ∧ UniqueAt 2 2)` key,
`checkCandBoxProp 4 2 2215 A_flat t' cand ↔ cand = keySecretWords key`! -/
theorem mlkem1024_checkCandBoxProp_iff_of_good_key
    (key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329)
    (hdec : MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e))
    (huniq : UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e)) :
    let pk : Fin (mlkemFullPubKeyWords 4) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
    let A_flat : Fin (4 * 4 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    let t' : Fin (4 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 4 * (4 * 256) * 256 + 256 * idx.1, by
        have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    ∀ cand : Fin (4 * 256) → Crypto.Word,
      checkCandBoxProp 4 2 2215 A_flat t' cand ↔ cand = keySecretWords (p := ⟨4, 2, 2, 11, 5⟩) key := by
  intro pk A_flat t' cand
  refine ⟨mlkem1024_hunique_box key huniq cand, fun h => ?_⟩
  subst h
  exact checkCandBoxProp_keySecretWords_of_decodable (p := ⟨4, 2, 2, 11, 5⟩) (by decide) (by decide) key hdec

/-! ## 4. Executable Box Candidate-List Selector (`mlkemSelectValidCandBoxProc`) & Unconditional Good-Key Recovery -/

/-- Executable `Crypto.Lang` procedure over `Arity.empty.withCoin.qsig` scanning `L` candidate
secret vectors, verifying each with `mlkemCheckCandBoxQProc d η₁ R` (`|s'| ≤ η₁`, `|e'| ≤ η₁`,
`checkNorm3329Nat ≤ R`), and storing the first passing candidate into `best`. -/
@[expose] proc mlkemSelectValidCandBoxProc (d L η₁ R : ℕ)
    (in A_mat : vec (d * (d * 256)))
    (in t_vec : vec (d * 256))
    (in cands : vec (L * (d * 256)))
    (var best : vec (d * 256))
    using Arity.empty.withCoin.qsig :=
  var ok : vec 1
  var found : vec 1
  found[0] := 0
  for cand in chunk L (d * 256) cands do
    if found[0] = 0 then
      mlkemCheckCandBoxQProc d η₁ R A_mat t_vec cand ok
      if ok[0] = 1 then
        for i in range (d * 256) do
          best[i] := cand[i]
        found[0] := 1

/-- Exact unconditional denotation of `mlkemSelectValidCandBoxProc`: selects the first candidate
in `cands` satisfying `checkCandBoxProp d η₁ R A_flat t_vec`! -/
theorem den_mlkemSelectValidCandBoxProc (d L η₁ R : ℕ) (hd : d ≤ 4) (hη : η₁ ≤ 3) (hR : R < 2 ^ 64)
    (A_mat : Fin (d * (d * 256)) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word)
    (cands : Fin (L * (d * 256)) → Crypto.Word)
    (best : Fin (d * 256) → Crypto.Word) :
    let A_flat : Fin (d * d * 256) → Crypto.Word :=
      fun idx => A_mat ⟨idx.1, by have := idx.2; nlinarith⟩
    let check : (Fin (d * 256) → Crypto.Word) → Bool :=
      fun c => decide (checkCandBoxProp d η₁ R A_flat t_vec c)
    ⟦mlkemSelectValidCandBoxProc d L η₁ R⟧ { A_mat, t_vec, cands } { best } =
      .done { best := (selectFirstCand check cands best).2 } := by
  intro A_flat check
  run_proc [mlkemSelectValidCandBoxProc]
  have hchunk : ∀ (i : Fin L),
      (Shape.Iso.chunk L (d * 256) Shape.one).hom cands i = candChunk cands i := fun _ => rfl
  let step (i : Fin L)
      (w' : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin (d * 256) → Crypto.Word) × Unit) :
      (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin (d * 256) → Crypto.Word) × Unit :=
    if w'.1 0 = 0 then
      if check (candChunk cands i) = true then
        (Function.update w'.1 0 1, fun _ => 1#64, candChunk cands i, ())
      else
        (w'.1, fun _ => 0#64, w'.2.2.1, ())
    else
      (w'.1, w'.2.1, w'.2.2.1, ())
  have hbody : ∀ (i : Fin L) w',
      ITree.map (fun x => (x.2.2.1, x.2.1, x.1, w'.2.2.2))
        (if w'.1 ⟨0, by decide⟩ = 0 then
          ITree.map
            (fun a =>
              if (a.1 ⟨0, by decide⟩ : Crypto.Word) ^^^ 1#64 = 0#64 then
                (fun i_1 => cands (finProdFinEquiv (i, i_1)), a.1, Function.update w'.1 ⟨0, by decide⟩ 1, ())
              else (w'.2.2.1, a.1, w'.1, ()))
            (⟦mlkemCheckCandBoxQProc d η₁ R⟧ (A_mat, t_vec, (Shape.Iso.chunk L (d * 256) Shape.one).hom cands i, ())
              (w'.2.1, ()))
        else ITree.done (w'.2.2.1, w'.2.1, w'.1, ())) =
      ITree.done (step i w') := by
    intro i w'
    dsimp only [step]
    by_cases hw : w'.1 ⟨0, by decide⟩ = 0
    · have hw' : w'.1 0 = 0 := hw
      have hchk := den_mlkemCheckCandBoxQProc d η₁ R hd hη hR A_mat t_vec (candChunk cands i) w'.2.1
      dsimp only at hchk
      simp only [hw, hw', ↓reduceIte, hchunk, hchk, ITree.map]
      by_cases hc : check (candChunk cands i) = true
      · have hp : checkCandBoxProp d η₁ R (fun idx => A_mat ⟨idx.1, by have := idx.2; nlinarith⟩)
            t_vec (candChunk cands i) := of_decide_eq_true hc
        simp only [hc, hp, ↓reduceIte]
        have h11 : (1#64 : Crypto.Word) ^^^ 1#64 = 0#64 := by decide
        simp only [h11, ↓reduceIte]; rfl
      · have hcf : check (candChunk cands i) = false := Bool.eq_false_iff.2 hc
        have hnp : ¬checkCandBoxProp d η₁ R (fun idx => A_mat ⟨idx.1, by have := idx.2; nlinarith⟩)
            t_vec (candChunk cands i) := of_decide_eq_false hcf
        simp only [hcf, hnp, Bool.false_eq_true, ↓reduceIte]
        have h01 : ¬((0#64 : Crypto.Word) ^^^ 1#64 = 0#64) := by decide
        simp only [h01, ↓reduceIte]
    · have hw' : ¬w'.1 0 = 0 := hw
      simp only [hw, hw', ↓reduceIte]; rfl
  trans ITree.map (fun a => a.2.2)
    (Crypto.forM (fun (i : Fin L) w' => ITree.done (step i w'))
      (fun _ => 0, fun _ => 0, best, ()))
  · congr 1; congr 1; funext i w'; exact hbody i w'
  rw [Crypto.forM_done, ITree.map]
  have hinv : ∀ (k : ℕ) (hk : k ≤ L),
      let res := Fin.foldl k (fun a (i : Fin k) => step ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ a)
        (fun _ => 0, fun _ => 0, best, ())
      let spec := Fin.foldl k (fun st (i : Fin k) =>
        let c : Fin L := ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
        if st.1 then st
        else if check (candChunk cands c) then (true, candChunk cands c)
        else st) (false, best)
      (res.1 0 = if spec.1 then 1#64 else 0#64) ∧ res.2.2.1 = spec.2 := by
    intro k hk
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have hle : k ≤ L := Nat.le_of_succ_le hk
      obtain ⟨ih1, ih2⟩ := ih hle
      dsimp only
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      set res_k := Fin.foldl k (fun a (i : Fin k) => step ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ a)
        (fun _ => 0, fun _ => 0, best, ())
      set spec_k := Fin.foldl k (fun st (i : Fin k) =>
        if st.1 then st
        else if check (candChunk cands ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩) then
          (true, candChunk cands ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩)
        else st) (false, best)
      change (step ⟨k, hk⟩ res_k).1 0 =
          (if (if spec_k.1 then spec_k
            else if check (candChunk cands ⟨k, hk⟩) = true then (true, candChunk cands ⟨k, hk⟩)
            else spec_k).1 then 1#64 else 0#64) ∧
        (step ⟨k, hk⟩ res_k).2.2.1 =
          (if spec_k.1 then spec_k
            else if check (candChunk cands ⟨k, hk⟩) = true then (true, candChunk cands ⟨k, hk⟩)
            else spec_k).2
      dsimp only [step]
      cases hs : spec_k.1
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at ih1 ⊢
        rw [ih1]
        by_cases hc : check (candChunk cands ⟨k, hk⟩) = true
        · simp [hc]
        · simp [hc, hs, ih1, ih2]
      · simp only [hs, ↓reduceIte] at ih1 ⊢
        rw [ih1]
        have h10 : (1#64 : Crypto.Word) ≠ 0#64 := by decide
        simp [h10, ih1, ih2]
  have hL := (hinv L le_rfl).2
  exact congrArg (fun b => ITree.done (b, ())) hL

/-- **Unconditional Good-Key Box Selection for ML-KEM-512**: on any `(Decodable ∧ UniqueAtBall512)`
key, if `keySecretWords key` appears in ANY slot `j₀ < L`, `selectFirstCand` with `checkCandBoxProp 2 3 1785`
returns `keySecretWords key` with ZERO `hunique` hypothesis! -/
theorem selectFirstCand_box_eq_keySecret_of_hit_512 {L : ℕ}
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (hdec : MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e))
    (huniq : UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e))
    (cands : Fin (L * (2 * 256)) → Crypto.Word)
    (init : Fin (2 * 256) → Crypto.Word)
    (j₀ : Fin L) (hhit : candChunk cands j₀ = keySecretWords (p := ⟨2, 3, 2, 10, 4⟩) key) :
    let pk : Fin (mlkemFullPubKeyWords 2) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
    let A_flat : Fin (2 * 2 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    let t' : Fin (2 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 2 * (2 * 256) * 256 + 256 * idx.1, by
        have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    (selectFirstCand (fun c => decide (checkCandBoxProp 2 3 1785 A_flat t' c)) cands init).2 =
      keySecretWords (p := ⟨2, 3, 2, 10, 4⟩) key := by
  intro pk A_flat t'
  have hiff := mlkem512_checkCandBoxProp_iff_of_good_key key hdec huniq
  refine selectFirstCand_eq_of_unique_hit _ cands init _ j₀ hhit ?_ ?_
  · exact decide_eq_true ((hiff _).mpr rfl)
  · intro j hj
    exact (hiff _).mp (of_decide_eq_true hj)

/-- **Unconditional Good-Key Box Selection for ML-KEM-768**: on any `(Decodable ∧ UniqueAt 2 2)`
key, if `keySecretWords key` appears in ANY slot `j₀ < L`, `selectFirstCand` with `checkCandBoxProp 3 2 1775`
returns `keySecretWords key` with ZERO `hunique` hypothesis! -/
theorem selectFirstCand_box_eq_keySecret_of_hit_768 {L : ℕ}
    (key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329)
    (hdec : MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e))
    (huniq : UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e))
    (cands : Fin (L * (3 * 256)) → Crypto.Word)
    (init : Fin (3 * 256) → Crypto.Word)
    (j₀ : Fin L) (hhit : candChunk cands j₀ = keySecretWords (p := ⟨3, 2, 2, 10, 4⟩) key) :
    let pk : Fin (mlkemFullPubKeyWords 3) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
    let A_flat : Fin (3 * 3 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    let t' : Fin (3 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 3 * (3 * 256) * 256 + 256 * idx.1, by
        have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    (selectFirstCand (fun c => decide (checkCandBoxProp 3 2 1775 A_flat t' c)) cands init).2 =
      keySecretWords (p := ⟨3, 2, 2, 10, 4⟩) key := by
  intro pk A_flat t'
  have hiff := mlkem768_checkCandBoxProp_iff_of_good_key key hdec huniq
  refine selectFirstCand_eq_of_unique_hit _ cands init _ j₀ hhit ?_ ?_
  · exact decide_eq_true ((hiff _).mpr rfl)
  · intro j hj
    exact (hiff _).mp (of_decide_eq_true hj)

/-- **Unconditional Good-Key Box Selection for ML-KEM-1024**: on any `(Decodable ∧ UniqueAt 2 2)`
key, if `keySecretWords key` appears in ANY slot `j₀ < L`, `selectFirstCand` with `checkCandBoxProp 4 2 2215`
returns `keySecretWords key` with ZERO `hunique` hypothesis! -/
theorem selectFirstCand_box_eq_keySecret_of_hit_1024 {L : ℕ}
    (key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329)
    (hdec : MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e))
    (huniq : UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e))
    (cands : Fin (L * (4 * 256)) → Crypto.Word)
    (init : Fin (4 * 256) → Crypto.Word)
    (j₀ : Fin L) (hhit : candChunk cands j₀ = keySecretWords (p := ⟨4, 2, 2, 11, 5⟩) key) :
    let pk : Fin (mlkemFullPubKeyWords 4) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
    let A_flat : Fin (4 * 4 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    let t' : Fin (4 * 256) → Crypto.Word := fun idx =>
      pk ⟨256 + 4 * (4 * 256) * 256 + 256 * idx.1, by
        have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
    (selectFirstCand (fun c => decide (checkCandBoxProp 4 2 2215 A_flat t' c)) cands init).2 =
      keySecretWords (p := ⟨4, 2, 2, 11, 5⟩) key := by
  intro pk A_flat t'
  have hiff := mlkem1024_checkCandBoxProp_iff_of_good_key key hdec huniq
  refine selectFirstCand_eq_of_unique_hit _ cands init _ j₀ hhit ?_ ?_
  · exact decide_eq_true ((hiff _).mpr rfl)
  · intro j hj
    exact (hiff _).mp (of_decide_eq_true hj)

end QL.MLKEMn256

end
