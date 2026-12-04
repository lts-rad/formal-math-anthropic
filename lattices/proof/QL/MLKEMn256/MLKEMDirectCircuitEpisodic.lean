/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectCircuitCompiler
public import QL.MLKEMn256.EpisodicProgUses

/-!
# Episodic Coherent-Depth & Ancilla Certificate for `compileEpisode`

Proves that every directly compiled quantum episode `compileEpisode q hq gs`
(`MLKEMDirectCircuitCompiler.lean`) has:
1. **`compileGates_gateSegment`**: `compileGates gs` produces a pure `GateSegment gs.length`
   (depth = exact gate count `gs.length`, zero measurements/allocs/frees inside the gate block).
2. **`measureFrom_readSegment`** & **`measureAll_readSegment`**: `measureAll q` produces a pure
   `ReadSegment` (pure computational-basis readout).
3. **`compileEpisode_episodic`**: `compileEpisode q hq gs` satisfies `EpisodicTrace gs.length`
   (`0` persistent qubits, coherent depth `≤ gs.length`!).
4. **`compileEpisode_ancillas`**: `(compileEpisode q hq gs).ancillas = q` (exact qubit count `q`!).

Combined with `val_compileEpisode` (`MLKEMDirectCircuitCompiler.lean`) and `val_iter_union_bound`
(`MLKEMMultiEpisodeProgram.lean`), any sequence of directly compiled quantum episodes composes
with exact Born-rule semantics and bounded coherent depth `max_i gs_i.length`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang

/-! ## 1. `GateSegment` for `compileGates` -/

/-- `compileGates gs` executes exactly `gs.length` gates (a pure `GateSegment gs.length`). -/
theorem compileGates_gateSegment {R W : Lang.Ctx} {q : ℕ}
    (gs : List (DirectGate q)) (r : R.Val) (w : W.Val) :
    ((compileGates (R := R) (W := W) gs).den r w).All fun es _ => GateSegment gs.length es := by
  induction gs with
  | nil =>
    simp only [compileGates, Stmt.den_skip, List.length_nil]
    exact ITree.All.done GateSegment.nil
  | cons dg gs ih =>
    simp only [compileGates, Stmt.den_seq, List.length_cons]
    rw [ITree.all_bind]
    have hgate : ((compileGate (R := R) (W := W) dg).den r w).All fun es w' =>
        ∃ inp out, es = [⟨.gate dg.g, inp, out⟩] ∧ w' = w := by
      change ITree.All (ITree.ask (S := Arity.empty.withCoin.qsig.effects)
        (Eff.gate dg.g) (fun j => (qWire (R := R) (W := W) (dg.wires j)).first r w)
        (fun _ => .done w)) _
      refine ITree.All.ask ⟨()⟩ fun out => ITree.All.done ⟨_, out, rfl, rfl⟩
    refine hgate.mono fun es₁ w' ⟨inp, out, he, hw'⟩ => ?_
    subst he hw'
    refine ih.mono fun es₂ _ hseg => ?_
    simpa [List.cons_append] using GateSegment.gate hseg

/-! ## 2. `ReadSegment` for `measureFrom` & `measureAll` -/

/-- `measureFrom q k hk` executes only computational-basis measurements (a pure `ReadSegment`). -/
theorem measureFrom_readSegment {R : Lang.Ctx} (q : ℕ) (r : R.Val) :
    ∀ (k : ℕ) (hk : k ≤ q) (w : Ctx.Val [.data (.vec q .one)]),
      ((measureFrom (R := R) q k hk).den r w).All fun es _ => ReadSegment es
  | 0, _, w => by
    simp only [measureFrom, Stmt.den_skip]
    exact ITree.All.done ReadSegment.nil
  | k + 1, hk, w => by
    simp only [measureFrom, Stmt.den_seq]
    rw [ITree.all_bind]
    rw [Stmt.den_measure]
    refine ITree.All.ask ⟨false⟩ fun b => ITree.All.done ?_
    refine (measureFrom_readSegment q r k (by omega) _).mono fun es₂ _ hread => ?_
    simpa [List.cons_append] using ReadSegment.measure hread

/-- `measureAll q` executes only computational-basis measurements (a pure `ReadSegment`). -/
theorem measureAll_readSegment {R : Lang.Ctx} (q : ℕ) (r : R.Val)
    (w : Ctx.Val [.data (.vec q .one)]) :
    ((measureAll (R := R) q).den r w).All fun es _ => ReadSegment es :=
  measureFrom_readSegment q r q le_rfl w

/-! ## 3. `EpisodicTrace gs.length` & Exact Qubit Count `q` for `compileEpisode` -/

/-- **Episodic Coherent-Depth Certificate for `compileEpisode`**:
Every directly compiled episode `compileEpisode q hq gs` satisfies `EpisodicTrace gs.length`
(coherent depth `≤ gs.length`, `0` persistent qubits). -/
theorem compileEpisode_episodic {R : Lang.Ctx} (q : ℕ) (hq : 0 < q)
    (gs : List (DirectGate q)) (r : R.Val) (w : Ctx.Val [.data (.vec q .one)]) :
    ((compileEpisode (R := R) q hq gs).den r w).All fun es _ => EpisodicTrace gs.length es := by
  have hsz : (Shape.vec q .one).size = q := by simp
  have h0sz : (Shape.vec 0 .one).size = 0 := by simp
  have hex : Comp.exchange 0 q = id := by
    funext i; simp only [Comp.exchange, id]; split_ifs <;> omega
  simp only [compileEpisode, Stmt.den_fresh, Comp.withFresh, Comp.withQubits, hsz,
    Crypto.Lang.numQubits, h0sz, Nat.add_zero, hex, Comp.rename_id, Stmt.den_seq]
  have halloc : (Comp.alloc (Θ := Arity.empty.withCoin.qsig) q) =
      ITree.ask (S := Arity.empty.withCoin.qsig.effects) Eff.alloc q .done := by
    simp [Comp.alloc, hq.ne']
  have hfree : (Comp.free (Θ := Arity.empty.withCoin.qsig) q) =
      ITree.ask (S := Arity.empty.withCoin.qsig.effects) Eff.free q .done := by
    simp [Comp.free, hq.ne']
  rw [halloc, hfree]
  simp only [ITree.all_bind, ITree.all_done]
  refine ITree.All.ask ⟨()⟩ fun r₁ => ITree.All.done ?_
  refine (compileGates_gateSegment gs r w).mono fun gsTr w₁ hgs => ?_
  refine (measureAll_readSegment q r w₁).mono fun rsTr w₂ hrs => ?_
  refine ITree.All.ask ⟨()⟩ fun r₂ => ITree.All.done ?_
  have heq : ([⟨.alloc, q, r₁⟩] : Comp.Trace Arity.empty.withCoin.qsig) ++
      (gsTr ++ rsTr ++ ([⟨.free, q, r₂⟩] ++ [])) =
      (⟨.alloc, q, r₁⟩ :: gsTr) ++ rsTr ++ [⟨.free, q, r₂⟩] := by
    simp [List.append_assoc]
  rw [heq]
  exact EpisodicTrace.single_episode le_rfl hgs hrs

/-- Exact ancilla qubit count of `compileGates gs` is `0`. -/
theorem compileGates_ancillas {R W : Lang.Ctx} {q : ℕ} (gs : List (DirectGate q)) :
    (compileGates (R := R) (W := W) gs).ancillas = 0 := by
  induction gs with
  | nil => rfl
  | cons dg gs ih => simp [compileGates, compileGate, Stmt.ancillas, ih]

/-- Exact ancilla qubit count of `measureFrom q k hk` is `0`. -/
theorem measureFrom_ancillas {R : Lang.Ctx} (q : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ q), (measureFrom (R := R) q k hk).ancillas = 0
  | 0, _ => rfl
  | k + 1, hk => by simp [measureFrom, Stmt.ancillas, measureFrom_ancillas q k (by omega)]

/-- **Exact Qubit Count of `compileEpisode q hq gs` is `q`** (zero wasted ancillas!). -/
theorem compileEpisode_ancillas {R : Lang.Ctx} (q : ℕ) (hq : 0 < q) (gs : List (DirectGate q)) :
    (compileEpisode (R := R) q hq gs).ancillas = q := by
  simp [compileEpisode, Stmt.ancillas, compileGates_ancillas, measureAll, measureFrom_ancillas]

end QL.MLKEMn256
