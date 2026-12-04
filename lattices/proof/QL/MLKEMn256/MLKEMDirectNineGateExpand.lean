/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectFullSolverCost
public import QL.Quantum.GateSets.Elementary
public import QL.Quantum.Texts.Gates.Undo

/-!
# Direct `QL.GateSet.nine` → Native `Crypto.Gate` Compiler & Plug-In to `mlkemDirectFullSolverMain`

Compiles ANY `P01` circuit `l : List (Placed q QL.GateSet.nine.Gate)` directly into native
machine gates `List (Placed q Crypto.Gate)` (`{x, h, s, t, cnot, ccx}`) and plugs it straight
into `mlkem{512,768,1024}_directFullSolver_of_placed_approx` (`MLKEMDirectFullSolverCost.lean`)
with **zero `QL.Play` host overhead**:

1. **7 of the 9 gates of `QL.GateSet.nine` compile EXACTLY (0 error!)** via
   `GateSet.exists_machine_words` (`QL.Quantum.Texts.Gates.Undo`):
   - `x`, `h`, `t`, `cnot`, `ccx`: `1` native gate each (exact).
   - `tᴴ`: `≤ 7` native gates (exact).
   - `controlledHadamard`: `≤ 15` native gates (exact).
2. **`nineApproxWord`**: given any 1-qubit native Clifford+T approximations `w16`, `w16adj` of
   `phase16` and `phase16ᴴ` (length `≤ B`, ket-operator-norm error `≤ δ` up to global phase),
   produces the complete 9-gate dictionary of max word length `≤ max 15 B`.
3. **`ketNorm_expandNine_approx`**: proves `expandPlacedList (nineApproxWord w16 w16adj) l` has
   length `≤ max 15 B * l.length` and approximates `circuitOperator l` up to a unit-norm global
   phase `Φ` with ket-norm error `≤ l.length * δ`!
4. **`mlkem{512,768,1024}_directFullSolver_of_nine_circuit`**: direct plug-in from any
   `QL.GateSet.nine` circuit `l` to closed `Minimal.QuantumProgram`s with **concrete literal `T`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL QL.Minimal QL.Minimal.MLKEMLike QL.MLWE QL.KEM Matrix
open scoped Classical

/-! ## 1. Exact Native Words for 7 of the 9 Gates of `QL.GateSet.nine` -/

/-- Exact 1-gate native word for a native `Crypto.Gate`. -/
@[expose] def nativeSingleWord (g : Crypto.Gate) : List (Placed g.numQubits Crypto.Gate) :=
  [⟨g, id, Function.injective_id⟩]

theorem circuitOperator_nativeSingleWord (g : Crypto.Gate) :
    circuitOperator (nativeSingleWord g) = g.mat := by
  simp only [nativeSingleWord, circuitOperator, Matrix.one_mul]
  exact onQubits_id g.mat

/-- Exact native word for `Crypto.Gate.t.matᴴ` (`length ≤ 7`, from `GateSet.exists_machine_words`). -/
@[expose] noncomputable def nativeTAdjWord : List (Placed 1 Crypto.Gate) :=
  (GateSet.exists_machine_words.1 1 ⟨.t, id, Function.injective_id⟩).choose

theorem nativeTAdjWord_length_le : nativeTAdjWord.length ≤ 7 := by
  unfold nativeTAdjWord
  exact (GateSet.exists_machine_words.1 1 ⟨.t, id, Function.injective_id⟩).choose_spec.1

theorem circuitOperator_nativeTAdjWord :
    circuitOperator nativeTAdjWord = Crypto.Gate.t.matᴴ := by
  unfold nativeTAdjWord
  have h := (GateSet.exists_machine_words.1 1 ⟨.t, id, Function.injective_id⟩).choose_spec.2
  refine h.trans ?_
  change (onQubits Crypto.Gate.t.mat id)ᴴ = Crypto.Gate.t.matᴴ
  rw [onQubits_id]

/-- Exact native word for `GateSet.controlledHadamard` (`length ≤ 15`, from `GateSet.exists_machine_words`). -/
@[expose] noncomputable def nativeCHWord : List (Placed 2 Crypto.Gate) :=
  GateSet.exists_machine_words.2.choose

theorem nativeCHWord_length_le : nativeCHWord.length ≤ 15 := by
  unfold nativeCHWord
  exact GateSet.exists_machine_words.2.choose_spec.1

theorem circuitOperator_nativeCHWord :
    circuitOperator nativeCHWord = GateSet.controlledHadamard := by
  unfold nativeCHWord
  exact GateSet.exists_machine_words.2.choose_spec.2

/-! ## 2. Complete 9-Gate Dictionary for `QL.GateSet.nine` -/

/-- Complete 9-gate dictionary `QL.GateSet.nine.Gate → List (Placed _ Crypto.Gate)`,
using exact native words on 7 gates and `(w16, w16adj)` on `(phase16, phase16ᴴ)`. -/
@[expose] noncomputable def nineApproxWord
    (w16 w16adj : List (Placed 2 Crypto.Gate)) :
    ∀ g : GateSet.nine.Gate, List (Placed (Gates.arity g) Crypto.Gate)
  | ⟨0, _⟩ => nativeSingleWord .x
  | ⟨1, _⟩ => nativeSingleWord .h
  | ⟨2, _⟩ => nativeSingleWord .t
  | ⟨3, _⟩ => nativeSingleWord .cnot
  | ⟨4, _⟩ => nativeSingleWord .ccx
  | ⟨5, _⟩ => nativeCHWord
  | ⟨6, _⟩ => w16
  | ⟨7, _⟩ => nativeTAdjWord
  | ⟨8, _⟩ => w16adj

/-- Phase table for `nineApproxWord` (`1` on all 7 exact gates, `φ16` / `φ16adj` on `phase16` / `phase16ᴴ`). -/
@[expose] def nineApproxPhase (φ16 φ16adj : ℂ) : GateSet.nine.Gate → ℂ
  | ⟨6, _⟩ => φ16
  | ⟨8, _⟩ => φ16adj
  | _ => 1

theorem nineApproxWord_length_le (w16 w16adj : List (Placed 2 Crypto.Gate)) (B : ℕ)
    (hw16 : w16.length ≤ B) (hw16adj : w16adj.length ≤ B)
    (g : GateSet.nine.Gate) :
    (nineApproxWord w16 w16adj g).length ≤ max 15 B := by
  match g with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
    exact le_trans (by decide : 1 ≤ 15) (le_max_left 15 B)
  | ⟨5, _⟩ => exact nativeCHWord_length_le.trans (le_max_left 15 B)
  | ⟨6, _⟩ => exact hw16.trans (le_max_right 15 B)
  | ⟨7, _⟩ => exact (nativeTAdjWord_length_le.trans (by decide : 7 ≤ 15)).trans (le_max_left 15 B)
  | ⟨8, _⟩ => exact hw16adj.trans (le_max_right 15 B)

/-- **Circuit-Level Approximation Theorem for `QL.GateSet.nine` → Native `Crypto.Gate`**:
Every `q`-qubit `QL.GateSet.nine` circuit `l` compiles via `expandPlacedList (nineApproxWord w16 w16adj) l`
into a native `List (Placed q Crypto.Gate)` circuit of length `≤ max 15 B * l.length`
approximating `circuitOperator l` up to a unit-norm global phase `Φ` with ket-norm error
`≤ l.length * δ`! -/
theorem ketNorm_expandNine_approx {q B : ℕ}
    (w16 w16adj : List (Placed 2 Crypto.Gate))
    (hw16 : w16.length ≤ B) (hw16adj : w16adj.length ≤ B)
    (φ16 φ16adj : ℂ) (hφ16 : ‖φ16‖ = 1) (hφ16adj : ‖φ16adj‖ = 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (h16 : ∀ ψ : Ket 2, ketNorm ((circuitOperator w16 - φ16 • GateSet.phase16) *ᵥ ψ) ≤ δ * ketNorm ψ)
    (h16adj : ∀ ψ : Ket 2, ketNorm ((circuitOperator w16adj - φ16adj • GateSet.phase16ᴴ) *ᵥ ψ) ≤ δ * ketNorm ψ)
    (l : List (Placed q GateSet.nine.Gate)) :
    (expandPlacedList (nineApproxWord w16 w16adj) l).length ≤ max 15 B * l.length ∧
    ∃ Φ : ℂ, ‖Φ‖ = 1 ∧ ∀ ψ : Ket q,
      ketNorm ((circuitOperator (expandPlacedList (nineApproxWord w16 w16adj) l) -
        Φ • circuitOperator l) *ᵥ ψ) ≤ (l.length : ℝ) * δ * ketNorm ψ := by
  refine ⟨expandPlacedList_length_le (nineApproxWord w16 w16adj)
    (nineApproxWord_length_le w16 w16adj B hw16 hw16adj) l, ?_⟩
  refine ketNorm_expandPlacedList_approx (nineApproxWord w16 w16adj) (nineApproxPhase φ16 φ16adj)
    (fun g => by
      match g with
      | ⟨6, _⟩ => exact hφ16
      | ⟨8, _⟩ => exact hφ16adj
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨7, _⟩ =>
        change ‖(1 : ℂ)‖ = 1; exact norm_one)
    δ hδ (fun g =>
      have hzero {k : ℕ} (M : Matrix (BitVec k) (BitVec k) ℂ) (ψ : Ket k) :
          ketNorm ((M - (1 : ℂ) • M) *ᵥ ψ) ≤ δ * ketNorm ψ := by
        rw [one_smul, sub_self, Matrix.zero_mulVec]
        have hz : ketNorm (0 : Ket k) = 0 := by simp [ketNorm]
        rw [hz]
        exact mul_nonneg hδ (ketNorm_nonneg ψ)
      match g with
      | ⟨0, _⟩ => fun ψ => by
        change ketNorm ((circuitOperator (nativeSingleWord .x) - (1 : ℂ) • Crypto.Gate.x.mat) *ᵥ (ψ : Ket 1)) ≤ δ * ketNorm (ψ : Ket 1)
        rw [circuitOperator_nativeSingleWord]; exact hzero _ ψ
      | ⟨1, _⟩ => fun ψ => by
        change ketNorm ((circuitOperator (nativeSingleWord .h) - (1 : ℂ) • Crypto.Gate.h.mat) *ᵥ (ψ : Ket 1)) ≤ δ * ketNorm (ψ : Ket 1)
        rw [circuitOperator_nativeSingleWord]; exact hzero _ ψ
      | ⟨2, _⟩ => fun ψ => by
        change ketNorm ((circuitOperator (nativeSingleWord .t) - (1 : ℂ) • Crypto.Gate.t.mat) *ᵥ (ψ : Ket 1)) ≤ δ * ketNorm (ψ : Ket 1)
        rw [circuitOperator_nativeSingleWord]; exact hzero _ ψ
      | ⟨3, _⟩ => fun ψ => by
        change ketNorm ((circuitOperator (nativeSingleWord .cnot) - (1 : ℂ) • Crypto.Gate.cnot.mat) *ᵥ (ψ : Ket 2)) ≤ δ * ketNorm (ψ : Ket 2)
        rw [circuitOperator_nativeSingleWord]; exact hzero _ ψ
      | ⟨4, _⟩ => fun ψ => by
        change ketNorm ((circuitOperator (nativeSingleWord .ccx) - (1 : ℂ) • Crypto.Gate.ccx.mat) *ᵥ (ψ : Ket 3)) ≤ δ * ketNorm (ψ : Ket 3)
        rw [circuitOperator_nativeSingleWord]; exact hzero _ ψ
      | ⟨5, _⟩ => fun ψ => by
        change ketNorm ((circuitOperator nativeCHWord - (1 : ℂ) • GateSet.controlledHadamard) *ᵥ (ψ : Ket 2)) ≤ δ * ketNorm (ψ : Ket 2)
        rw [circuitOperator_nativeCHWord]; exact hzero _ ψ
      | ⟨6, _⟩ => fun ψ => h16 ψ
      | ⟨7, _⟩ => fun ψ => by
        change ketNorm ((circuitOperator nativeTAdjWord - (1 : ℂ) • Crypto.Gate.t.matᴴ) *ᵥ (ψ : Ket 1)) ≤ δ * ketNorm (ψ : Ket 1)
        rw [circuitOperator_nativeTAdjWord]; exact hzero _ ψ
      | ⟨8, _⟩ => fun ψ => h16adj ψ) l

/-! ## 3. Direct Plug-In from Any `QL.GateSet.nine` Circuit to Concrete ML-KEM-512 / 768 / 1024 -/

/-- **ML-KEM-512 Direct `QL.GateSet.nine` Circuit Plug-In**:
Any `q`-qubit `QL.GateSet.nine` circuit `l` achieving ideal Born-rule success probability
`≥ 2/3 + 2 * (l.length * δ)` on `J = 5`-decodable ML-KEM-512 keys compiles directly via
`nineApproxWord` into `mlkemDirectFullSolverMain` with concrete literal runtime `T` and
coherent depth `mlkemPubKeyBitLen 2 + (expandPlacedList ... l).length`! -/
theorem mlkem512_directFullSolver_of_nine_circuit (g K R R_gf2 W_gf2 q B T : ℕ)
    (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (hq : 0 < q) (hm : mlkemPubKeyBitLen 2 ≤ q)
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
    (hT :
      let l_nat := expandPlacedList (nineApproxWord w16 w16adj) l
      let stage2 := compileLoadedPlacedEpisode q (mlkemPubKeyBitLen 2) hq hm l_nat
      let M := mlkemDirectFullSolverMain 2 g K R R_gf2 W_gf2 q (by decide) hR_gf2 hW_gf2 stage2 extract
      M.code.overhead + (Prog.wt 256 + Prog.wt 2) + M.cost Arity.empty.withCoin.prices ≤ T)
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
  obtain ⟨-, Φ, hΦ, hkn⟩ := ketNorm_expandNine_approx w16 w16adj hw16 hw16adj φ16 φ16adj hφ16 hφ16adj δ hδ h16 h16adj l
  exact mlkem512_directFullSolver_of_placed_approx g K R R_gf2 W_gf2 q T hR_gf2 hW_gf2 hK hR hq hm
    (expandPlacedList (nineApproxWord w16 w16adj) l) (circuitOperator l) (circuitOp_isUnitary l)
    Φ hΦ ((l.length : ℝ) * δ) extract extractFn hextract hT
    (fun key _ => by
      have h1 := hkn (basisKet (bitsOfWordsMask q (mlkemPubKeyBitLen 2) (packPubKeyBits64 2
        (den_mlkemParsePubKeyQProc_done 2 (by decide) (fun idx => (memOf key.publicKey) idx.1) (fun _ => 0) (fun _ => 0)).choose
        (den_mlkemParsePubKeyQProc_done 2 (by decide) (fun idx => (memOf key.publicKey) idx.1) (fun _ => 0) (fun _ => 0)).choose_spec.choose)))
      rwa [ketNorm_basisKet, mul_one] at h1)
    hideal

/-- **ML-KEM-768 Direct `QL.GateSet.nine` Circuit Plug-In**. -/
theorem mlkem768_directFullSolver_of_nine_circuit (g K R R_gf2 W_gf2 q B T : ℕ)
    (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (hq : 0 < q) (hm : mlkemPubKeyBitLen 3 ≤ q)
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
    (hT :
      let l_nat := expandPlacedList (nineApproxWord w16 w16adj) l
      let stage2 := compileLoadedPlacedEpisode q (mlkemPubKeyBitLen 3) hq hm l_nat
      let M := mlkemDirectFullSolverMain 3 g K R R_gf2 W_gf2 q (by decide) hR_gf2 hW_gf2 stage2 extract
      M.code.overhead + (Prog.wt 256 + Prog.wt 3) + M.cost Arity.empty.withCoin.prices ≤ T)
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
  obtain ⟨-, Φ, hΦ, hkn⟩ := ketNorm_expandNine_approx w16 w16adj hw16 hw16adj φ16 φ16adj hφ16 hφ16adj δ hδ h16 h16adj l
  exact mlkem768_directFullSolver_of_placed_approx g K R R_gf2 W_gf2 q T hR_gf2 hW_gf2 hK hR hq hm
    (expandPlacedList (nineApproxWord w16 w16adj) l) (circuitOperator l) (circuitOp_isUnitary l)
    Φ hΦ ((l.length : ℝ) * δ) extract extractFn hextract hT
    (fun key _ => by
      have h1 := hkn (basisKet (bitsOfWordsMask q (mlkemPubKeyBitLen 3) (packPubKeyBits64 3
        (den_mlkemParsePubKeyQProc_done 3 (by decide) (fun idx => (memOf key.publicKey) idx.1) (fun _ => 0) (fun _ => 0)).choose
        (den_mlkemParsePubKeyQProc_done 3 (by decide) (fun idx => (memOf key.publicKey) idx.1) (fun _ => 0) (fun _ => 0)).choose_spec.choose)))
      rwa [ketNorm_basisKet, mul_one] at h1)
    hideal

/-- **ML-KEM-1024 Direct `QL.GateSet.nine` Circuit Plug-In**. -/
theorem mlkem1024_directFullSolver_of_nine_circuit (g K R R_gf2 W_gf2 q B T : ℕ)
    (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (hq : 0 < q) (hm : mlkemPubKeyBitLen 4 ≤ q)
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
    (hT :
      let l_nat := expandPlacedList (nineApproxWord w16 w16adj) l
      let stage2 := compileLoadedPlacedEpisode q (mlkemPubKeyBitLen 4) hq hm l_nat
      let M := mlkemDirectFullSolverMain 4 g K R R_gf2 W_gf2 q (by decide) hR_gf2 hW_gf2 stage2 extract
      M.code.overhead + (Prog.wt 256 + Prog.wt 4) + M.cost Arity.empty.withCoin.prices ≤ T)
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
  obtain ⟨-, Φ, hΦ, hkn⟩ := ketNorm_expandNine_approx w16 w16adj hw16 hw16adj φ16 φ16adj hφ16 hφ16adj δ hδ h16 h16adj l
  exact mlkem1024_directFullSolver_of_placed_approx g K R R_gf2 W_gf2 q T hR_gf2 hW_gf2 hK hR hq hm
    (expandPlacedList (nineApproxWord w16 w16adj) l) (circuitOperator l) (circuitOp_isUnitary l)
    Φ hΦ ((l.length : ℝ) * δ) extract extractFn hextract hT
    (fun key _ => by
      have h1 := hkn (basisKet (bitsOfWordsMask q (mlkemPubKeyBitLen 4) (packPubKeyBits64 4
        (den_mlkemParsePubKeyQProc_done 4 (by decide) (fun idx => (memOf key.publicKey) idx.1) (fun _ => 0) (fun _ => 0)).choose
        (den_mlkemParsePubKeyQProc_done 4 (by decide) (fun idx => (memOf key.publicKey) idx.1) (fun _ => 0) (fun _ => 0)).choose_spec.choose)))
      rwa [ketNorm_basisKet, mul_one] at h1)
    hideal

end QL.MLKEMn256
