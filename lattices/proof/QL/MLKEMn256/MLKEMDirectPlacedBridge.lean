/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectUncompute
public import QL.Quantum.Ops.Placed

/-!
# Zero-Overhead 1-to-1 Bridge: `P01`'s `Placed n Crypto.Gate` → `DirectGate n` → `compileEpisode`

Connects `P01`'s native elementary gate list `l : List (Placed n Crypto.Gate)` (`QL.Quantum.Ops.Placed`)
directly into our `compileEpisode` `Crypto.Lang.Stmt` compiler (`MLKEMDirectCircuitCompiler.lean`,
`MLKEMDirectUncompute.lean`), bypassing `QL.Play.Host`'s `J^4` / `D.unit` blowup completely:

1. **`ofPlaced`** & **`ofPlacedList`**: 1-to-1 translation `Placed n Crypto.Gate → DirectGate n`
   with exact length `(ofPlacedList l).length = l.length`.
2. **`mat_ofPlaced`** & **`unitaryOfGates_ofPlacedList`**: proves
   `(ofPlaced p).mat = p.operator` and `unitaryOfGates (ofPlacedList l) = circuitOperator l`.
3. **`compilePlacedEpisode`**: executable `0`-persistent-qubit `Crypto.Lang.Stmt` for any `P01`
   elementary gate list `l : List (Placed n Crypto.Gate)`.
4. **`val_compilePlacedEpisode`**: proves exact Born-rule expectation
   `∑ x : BitVec n, ‖(circuitOperator l *ᵥ Ket.zero n) x‖ ^ 2 * g x`.
5. **`compilePlacedEpisode_resources`**: proves exact cycle-accurate `Crypto.Lang` cost
   `Asm.Code.allocCost n + l.length + 2 * n` (`1` step/gate!), coherent depth `EpisodicTrace l.length`,
   `ancillas = n`, `stack = 0`, and `hosted = Asm.Code.allocSpace n`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix
open scoped Classical

/-! ## 1. 1-to-1 Translation `Placed n Crypto.Gate → DirectGate n` -/

/-- Translate a `P01` `Placed n Crypto.Gate` directly into a `DirectGate n`. -/
@[expose] def ofPlaced {n : ℕ} (p : Placed n Crypto.Gate) : DirectGate n where
  g := p.gate
  wires := p.qubit
  hinj := p.distinct

/-- Translate a `P01` elementary circuit `l : List (Placed n Crypto.Gate)` 1-to-1. -/
@[expose] def ofPlacedList {n : ℕ} (l : List (Placed n Crypto.Gate)) : List (DirectGate n) :=
  l.map ofPlaced

@[simp] theorem ofPlacedList_length {n : ℕ} (l : List (Placed n Crypto.Gate)) :
    (ofPlacedList l).length = l.length :=
  List.length_map _

/-- Exact gate-matrix identity: `(ofPlaced p).mat = p.operator`. -/
theorem mat_ofPlaced {n : ℕ} (p : Placed n Crypto.Gate) :
    (ofPlaced p).mat = p.operator := by
  have hvalid : (∀ j : Fin p.gate.numQubits, (p.qubit j).val < n) ∧
      Function.Injective (fun j : Fin p.gate.numQubits => (p.qubit j).val) :=
    ⟨fun j => (p.qubit j).isLt, fun j₁ j₂ h => p.distinct (Fin.ext h)⟩
  unfold DirectGate.mat ofPlaced Placed.operator onWires onQubits
  dsimp only
  rw [dif_pos hvalid]
  rfl

/-- **Exact Circuit-Operator Identity**:
`unitaryOfGates (ofPlacedList l) = circuitOperator l` for every `P01` circuit `l`. -/
theorem unitaryOfGates_ofPlacedList {n : ℕ} (l : List (Placed n Crypto.Gate)) :
    unitaryOfGates (ofPlacedList l) = circuitOperator l := by
  induction l with
  | nil => simp [ofPlacedList, circuitOperator]
  | cons p l ih =>
    change unitaryOfGates (ofPlaced p :: ofPlacedList l) = circuitOperator l * p.operator
    rw [unitaryOfGates_cons, ih, mat_ofPlaced]

/-! ## 2. Executable `compilePlacedEpisode`: Exact Born Rule & Cycle-Accurate Resources -/

/-- Executable `0`-persistent-qubit `Crypto.Lang.Stmt` directly executing any `P01` circuit
`l : List (Placed n Crypto.Gate)` followed by full computational-basis readout. -/
@[expose] def compilePlacedEpisode {R : Lang.Ctx} (n : ℕ) (hn : 0 < n)
    (l : List (Placed n Crypto.Gate)) :
    Stmt Arity.empty.withCoin.qsig R [.data (.vec n .one)] [.vec 0 .one] :=
  compileEpisode n hn (ofPlacedList l)

/-- **Exact Born-Rule Semantics of `compilePlacedEpisode`**:
Measures `circuitOperator l *ᵥ Ket.zero n` in the computational basis with exact Born-rule
probabilities `‖(circuitOperator l *ᵥ Ket.zero n) x‖ ^ 2`. -/
theorem val_compilePlacedEpisode {R : Lang.Ctx} (n : ℕ) (hn : 0 < n)
    (l : List (Placed n Crypto.Gate)) (rc : R.Val) (w : Fin n → Crypto.Word)
    (f : (Fin n → Crypto.Word) → ℝ) :
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((compilePlacedEpisode (R := R) n hn l).den rc (w, ())) []).map fun res => f res.1.1)
      (Ket.zero 0) =
    ∑ x : BitVec n, ‖(circuitOperator l *ᵥ Ket.zero n) x‖ ^ 2 *
      f (fun i => bitW (x.getLsbD i.val)) :=
  (val_compileEpisode (R := R) n hn (ofPlacedList l) rc w f).trans (by
    rw [unitaryOfGates_ofPlacedList])

/-- **Complete 5-Property Cycle-Accurate Resource Certificate for Any `P01` Circuit `l`**:
1. Coherent depth: `EpisodicTrace l.length`
2. Ancillas: `= n`
3. Stack: `= 0`
4. Hosted space: `= Asm.Code.allocSpace n`
5. Exact `Stmt.cost`: **`Asm.Code.allocCost n + l.length + 2 * n`** (`1` step per gate!). -/
theorem compilePlacedEpisode_resources {R : Lang.Ctx} {b : ℕ} (n : ℕ) (hn : 0 < n)
    (l : List (Placed n Crypto.Gate)) (p : Prices (Adjoin Empty) Empty) (E : Env) (A : Bounds)
    {wrest : List Loc} (hQ : E.Q = [.mem (.lit 0)]) (hW : E.W = .mem (.lit b) :: wrest)
    (rc : R.Val) (w : Ctx.Val [.data (.vec n .one)]) :
    let ep := compilePlacedEpisode (R := R) n hn l
    (ep.den rc w).All (fun es _ => EpisodicTrace l.length es) ∧
    ep.ancillas = n ∧
    ep.stack = 0 ∧
    ep.hosted = Asm.Code.allocSpace n ∧
    ep.cost p E A = Asm.Code.allocCost n + l.length + 2 * n := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := compileEpisode_episodic n hn (ofPlacedList l) rc w
    rwa [ofPlacedList_length] at h
  · exact compileEpisode_ancillas n hn (ofPlacedList l)
  · exact compileEpisode_stack n hn (ofPlacedList l)
  · exact compileEpisode_hosted n hn (ofPlacedList l)
  · rw [compilePlacedEpisode, compileEpisode_cost_closed_form n hn (ofPlacedList l) p E A hQ hW,
      ofPlacedList_length]

end QL.MLKEMn256
