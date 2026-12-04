/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectQuantumEpisode
public import QL.MLKEMn256.MLKEMDirectCircuitEpisodic
public import QL.MLKEMn256.MLKEMDirectExactGateCost

/-!
# Episodic Coherent-Depth, Exact Cost & Classical-Postprocessing Composition for `compileLoadedPlacedEpisode`

Completes the resource and compositional semantics package for `compileLoadedPlacedEpisode`
(`MLKEMDirectQuantumEpisode.lean`):

1. **`loadBitsFrom_gateSegment`**: `loadBitsFrom q m_in hm k hk` executes at most `k` Pauli-`X`
   gates (`GateSegment k`), with zero measurements, allocations, or frees.
2. **`compileLoadedPlacedEpisode_episodic`**: `compileLoadedPlacedEpisode q hq m_in hm l`
   satisfies `EpisodicTrace (m_in + l.length)` (0 persistent qubits, coherent depth
   `≤ m_in + l.length`).
3. **`compileLoadedPlacedEpisode_cost_eq`**: exact closed-form `Crypto.Lang` cost:
   `freshCost E A (.lit q) + (loadBitsPrefix q m_in hm).cost p (E.fresh (.lit q)) (A.fresh q) + l.length + (measureAll q).cost p (E.fresh (.lit q)) (A.fresh q)`
   (zero per-gate compilation overhead on `l` via `compileGates_cost_eq_length`).
4. **`val_compileLoadedPlacedEpisode_seq_post`**: exact Born-rule expectation when composing
   `compileLoadedPlacedEpisode` with any classical deterministic post-processing `Stmt`
   (such as `mlkemFiltDecodeStage134Body`).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix
open scoped Classical

/-! ## 1. `GateSegment` for `loadBitsFrom` & `EpisodicTrace` for `compileLoadedPlacedEpisode` -/

private lemma gateSegment_mono {D₁ D₂ : ℕ} (h : D₁ ≤ D₂)
    {es : List (ITree.Event Arity.empty.withCoin.qsig.effects)}
    (hs : GateSegment D₁ es) : GateSegment D₂ es := by
  induction hs generalizing D₂ with
  | nil => exact GateSegment.nil
  | gate _ ih =>
    cases D₂ with
    | zero => omega
    | succ d => exact GateSegment.gate (ih (by omega))
  | classical hc _ ih =>
    exact GateSegment.classical hc (ih h)

private lemma gateSegment_append {D₁ D₂ : ℕ}
    {es₁ es₂ : List (ITree.Event Arity.empty.withCoin.qsig.effects)}
    (h₁ : GateSegment D₁ es₁) (h₂ : GateSegment D₂ es₂) :
    GateSegment (D₁ + D₂) (es₁ ++ es₂) := by
  induction h₁ with
  | nil =>
    simpa using gateSegment_mono (Nat.le_add_left D₂ _) h₂
  | gate _ ih =>
    simpa [Nat.succ_add, List.cons_append] using GateSegment.gate ih
  | classical hc _ ih =>
    simpa [List.cons_append] using GateSegment.classical hc ih

/-- `loadBitsFrom q m_in hm k hk` executes at most `k` Pauli-`X` gates (`GateSegment k`). -/
theorem loadBitsFrom_gateSegment (q m_in : ℕ) (hm : m_in ≤ q)
    (r : Ctx.Val [.data (.vec m_in .one)]) (w : Ctx.Val [.data (.vec q .one)]) :
    ∀ (k : ℕ) (hk : k ≤ m_in),
      ((loadBitsFrom q m_in hm k hk).den r w).All fun es w' =>
        GateSegment k es ∧ w' = w
  | 0, _ => by
    simp only [loadBitsFrom, Stmt.den_skip]
    exact ITree.All.done ⟨GateSegment.nil, rfl⟩
  | k + 1, hk => by
    simp only [loadBitsFrom, Stmt.den_seq]
    rw [ITree.all_bind]
    have hstep :
        ((Stmt.ite
            (Cond.zero (.get (.r (Lang.Place.sub (.var .z)
              (.elem (.lit (m_in - (k + 1)) (by omega)) .one)))))
            .skip
            (Stmt.gate (Θ := Arity.empty.withCoin.qsig)
              (R := [.data (.vec m_in .one)]) (W := [.data (.vec q .one)])
              (Q := [.vec q .one, .vec 0 .one])
              .x (fun _ => qWire ⟨m_in - (k + 1), by omega⟩)
              (fun _ _ a b _ => Subsingleton.elim a b))).den r w).All
          fun es₁ w' => GateSegment 1 es₁ ∧ w' = w := by
      simp only [Stmt.den_ite]
      split
      · simp only [Stmt.den_skip]
        exact ITree.All.done ⟨GateSegment.nil, rfl⟩
      · exact ITree.All.ask ⟨()⟩ fun out =>
          ITree.All.done ⟨GateSegment.gate GateSegment.nil, rfl⟩
    refine hstep.mono fun es₁ w' ⟨hseg₁, hw'⟩ => ?_
    subst hw'
    refine (loadBitsFrom_gateSegment q m_in hm r w' k (by omega)).mono fun es₂ w'' ⟨hseg₂, hw''⟩ => ?_
    exact ⟨by simpa [Nat.add_comm] using gateSegment_append hseg₁ hseg₂, hw''⟩

/-- Every `compileLoadedPlacedEpisode q m_in hq hm l` satisfies `EpisodicTrace (m_in + l.length)`
(`0` persistent qubits, coherent depth `≤ m_in + l.length`). -/
theorem compileLoadedPlacedEpisode_episodic (q m_in : ℕ) (hq : 0 < q) (hm : m_in ≤ q)
    (l : List (Placed q Crypto.Gate))
    (r : Ctx.Val [.data (.vec m_in .one)]) (w : Ctx.Val [.data (.vec q .one)]) :
    ((compileLoadedPlacedEpisode q m_in hq hm l).den r w).All fun es _ =>
      EpisodicTrace (m_in + l.length) es := by
  simp only [compileLoadedPlacedEpisode, Stmt.den_fresh, Stmt.den_seq,
    Crypto.Lang.Shape.size, Nat.mul_one, Comp.withFresh, Crypto.Lang.numQubits,
    Nat.add_zero]
  have hex : Comp.exchange 0 q = id := by
    funext x; simp only [Comp.exchange, id_eq]; split_ifs <;> omega
  rw [hex, Comp.rename_id, Comp.withQubits]
  rw [ITree.all_bind]
  have halloc : (Comp.alloc (Θ := Arity.empty.withCoin.qsig) q).All fun es _ =>
      ∃ out, es = [⟨.alloc, q, out⟩] := by
    simp only [Comp.alloc, hq.ne', ↓reduceIte]
    exact ITree.All.ask ⟨()⟩ fun out => ITree.All.done ⟨out, rfl⟩
  refine halloc.mono fun esA _ ⟨outA, hesA⟩ => ?_
  subst hesA
  rw [ITree.all_bind]
  rw [ITree.all_bind]
  dsimp only [loadBitsPrefix]
  refine (loadBitsFrom_gateSegment q m_in hm r w m_in le_rfl).mono fun esL wL ⟨hL, hwL⟩ => ?_
  subst hwL
  simp only [Stmt.den_seq]
  rw [ITree.all_bind]
  refine (compileGates_gateSegment (R := [.data (.vec m_in .one)]) (W := [.data (.vec q .one)])
    (ofPlacedList l) r wL).mono fun esG wG hG => ?_
  refine (measureAll_readSegment (R := [.data (.vec m_in .one)]) q r wG).mono fun esM wM hM => ?_
  have hfree : ((Comp.free (Θ := Arity.empty.withCoin.qsig) q).bind fun _ => .done wM).All fun es _ =>
      ∃ out, es = [⟨.free, q, out⟩] := by
    simp only [Comp.free, hq.ne', ↓reduceIte]
    rw [ITree.all_bind]
    exact ITree.All.ask ⟨()⟩ fun out => ITree.All.done (ITree.All.done ⟨out, rfl⟩)
  refine hfree.mono fun esF _ ⟨outF, hesF⟩ => ?_
  subst hesF
  have hLG : GateSegment (m_in + l.length) (esL ++ esG) := by
    simpa [ofPlacedList_length] using gateSegment_append hL hG
  have heq : [⟨.alloc, q, outA⟩] ++ (esL ++ (esG ++ esM) ++ [⟨.free, q, outF⟩]) =
      ⟨.alloc, q, outA⟩ :: (esL ++ esG) ++ esM ++ [⟨.free, q, outF⟩] := by
    simp [List.append_assoc]
  rw [heq]
  exact EpisodicTrace.episode le_rfl hLG hM EpisodicTrace.nil

/-! ## 2. Exact Closed-Form `Stmt.cost` for `compileLoadedPlacedEpisode` -/

/-- Exact closed-form `Stmt.cost` of `compileLoadedPlacedEpisode q m_in hq hm l`:
`freshCost` + `loadBitsPrefix` cost + exact `l.length` (zero per-gate overhead!) + `measureAll` cost. -/
theorem compileLoadedPlacedEpisode_cost_eq (q m_in : ℕ) (hq : 0 < q) (hm : m_in ≤ q)
    (l : List (Placed q Crypto.Gate))
    (p : Prices (Adjoin Empty) Empty) (E : Env) (A : Bounds) :
    (compileLoadedPlacedEpisode q m_in hq hm l).cost p E A =
      freshCost E A (Sz.lit (R := [.data (.vec m_in .one)]) (W := [.data (.vec q .one)]) q) +
      (loadBitsPrefix q m_in hm).cost p (E.fresh (.lit q)) (A.fresh q) +
      l.length +
      (measureAll (R := [.data (.vec m_in .one)]) q).cost p (E.fresh (.lit q)) (A.fresh q) := by
  have hfc : freshCost E A (Sz.lit (R := [.data (.vec m_in .one)]) (W := [.data (.vec q .one)]) (q * 1)) =
      freshCost E A (Sz.lit (R := [.data (.vec m_in .one)]) (W := [.data (.vec q .one)]) q) := by
    rw [Nat.mul_one]
  have hQ : (E.fresh (.lit q)).Q = .mem (.lit 0) :: _ := rfl
  simp only [compileLoadedPlacedEpisode, Stmt.cost, Crypto.Lang.Shape.size, hfc, Ix.erase,
    Nat.mul_one]
  rw [compileGates_cost_eq_length (ofPlacedList l) p (E.fresh (.lit q)) (A.fresh q) hQ, ofPlacedList_length]
  omega

/-! ## 3. Composition with Classical Deterministic Post-Processing -/

/-- Composing `compileLoadedPlacedEpisode` with any classical deterministic post-processing
`Stmt` `post` (which maps `(inp, meas)` to `out_post inp meas` without touching qubits) yields
exact Born-rule expectation `∑ x, ‖(U_l |inp⟩)_x‖^2 * f (out_post inp (bits x))`. -/
theorem val_compileLoadedPlacedEpisode_seq_post (q m_in : ℕ) (hq : 0 < q) (hm : m_in ≤ q)
    (l : List (Placed q Crypto.Gate))
    (post : Stmt Arity.empty.withCoin.qsig [.data (.vec m_in .one)] [.data (.vec q .one)] [.vec 0 .one])
    (out_post : (Fin m_in → Crypto.Word) → (Fin q → Crypto.Word) → (Fin q → Crypto.Word))
    (hpost : ∀ inp meas, post.den (inp, ()) (meas, ()) = .done (out_post inp meas, ()))
    (inp : Fin m_in → Crypto.Word) (w : Fin q → Crypto.Word)
    (f : (Fin q → Crypto.Word) → ℝ) :
    Comp.val
      ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (((compileLoadedPlacedEpisode q m_in hq hm l).seq post).den (inp, ()) (w, ())) []).map
        fun res => f res.1.1)
      (Ket.zero 0) =
    ∑ x : BitVec q,
      ‖(circuitOperator l *ᵥ basisKet (bitsOfWordsMask q m_in inp)) x‖ ^ 2 *
        f (out_post inp (fun i => bitW (x.getLsbD i.val))) := by
  have hsc : ((compileLoadedPlacedEpisode q m_in hq hm l).den (inp, ()) (w, ())).Scoped 0 := by
    have h0 : Crypto.Lang.numQubits ([.vec 0 .one] : List Crypto.Lang.Shape) = 0 := by
      simp [Crypto.Lang.numQubits]
    simpa only [h0] using (compileLoadedPlacedEpisode q m_in hq hm l).isScoped (inp, ()) (w, ())
  simp only [Stmt.den_seq]
  rw [Comp.simulate_bind hsc, ITree.map_bind]
  have hmap :
      ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          ((compileLoadedPlacedEpisode q m_in hq hm l).den (inp, ()) (w, ())) []).bind
        fun a => ITree.map (fun res => f res.1.1)
          (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
            (post.den (inp, ()) a.1) a.2)) =
      (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          ((compileLoadedPlacedEpisode q m_in hq hm l).den (inp, ()) (w, ())) []).map
        fun res => f (out_post inp res.1.1) := by
    have hmap_eq : ∀ {α β : Type} (g : α → β) (t : Comp world α),
        t.map g = t.bind fun a => .done (g a) := fun g t => by
      induction t with
      | done a => rfl
      | ask e q k ih =>
        change ITree.ask e q (fun r => ITree.map g (k r)) =
          ITree.ask e q (fun r => ITree.bind (k r) fun a => ITree.done (g a))
        congr 1; funext r; exact ih r
    rw [hmap_eq]
    congr 1; funext a
    rcases a with ⟨⟨meas, ⟨⟩⟩, cs⟩
    rw [hpost inp meas]
    rfl
  rw [hmap]
  exact val_compileLoadedPlacedEpisode q m_in hq hm l inp w (fun meas => f (out_post inp meas))

end QL.MLKEMn256
