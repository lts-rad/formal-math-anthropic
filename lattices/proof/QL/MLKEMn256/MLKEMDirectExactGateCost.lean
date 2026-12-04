/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectCircuitCost

/-!
# Exact 1-Step-Per-Gate `Crypto.Lang` Cost Theorem for `compileEpisode`

Proves that inside `compileEpisode q hq gs` (where `Env.fresh` places the freshly allocated
`q`-qubit register at `E.Q[0] = .mem (.lit 0)`), EVERY compiled `DirectGate q` (`X`, `H`, `S`,
`T`, `CNOT`, `CCX`) has **exact `Stmt.cost = 1`**, yielding **zero per-gate compilation overhead**:

1. **`compileGate_cost_eq_one`**: if `E.Q = .mem (.lit 0) :: rest`, then
   `(compileGate g).cost p E A = 1`.
2. **`compileGates_cost_eq_length`**: if `E.Q = .mem (.lit 0) :: rest`, then
   `(compileGates gs).cost p E A = gs.length`.
3. **`compileEpisode_cost_eq`**:
   `(compileEpisode q hq gs).cost p E A = freshCost E A (.lit q) + gs.length + (measureAll q).cost p (E.fresh (.lit q)) (A.fresh q)`.
4. **`linearHSPEpisode_cost_le`**:
   `(linearHSPEpisode m r hmr A).cost p E B ≤ freshCost E B (.lit (m + r)) + (m * r + 2 * m) + (measureAll (m + r)).cost p (E.fresh (.lit (m + r))) (B.fresh (m + r))`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang
open scoped Classical

/-! ## 1. Exact 1-Step Cost for Every `DirectGate q` -/

private lemma erase_qWire_head_zero {R W : Lang.Ctx} {q : ℕ}
    (E : Env) {rest : List Loc} (hQ : E.Q = .mem (.lit 0) :: rest) (i : Fin q) :
    (qWire (R := R) (W := W) i).erase E = ⟨.mem (.lit 0), .lit i.val⟩ := by
  simp [qWire, Wires.erase, Path.erase, Step.erase, Env.pointer, Var.loc, Loc.base,
    hQ, Ix.erase, Stride.scale, Stride.one, Access.shift, Asm.Arith.mkAdd,
    Asm.Arith.mkMul]

private lemma access_bind_mem_zero_lit (t td ta k : ℕ) :
    (Access.bind t td ta ⟨.mem (.lit 0), .lit k⟩).1 = [] := by
  cases k <;> rfl

private lemma mapSlots_fixed_mem_zero_flatten (ls : List ℕ) (nd na td ta : ℕ) :
    (mapSlots (fun d t => Slot.setup d t td ta) nd na
      (ls.map fun k => Slot.fixed ⟨.mem (.lit 0), .lit k⟩)).flatten = [] := by
  induction ls generalizing nd na with
  | nil => rfl
  | cons k ks ih =>
    simp [mapSlots, Slot.setup, access_bind_mem_zero_lit, ih]

private lemma block_gateSlots_nil {R W : Lang.Ctx} {q : ℕ}
    (E : Env) {rest : List Loc} (hQ : E.Q = .mem (.lit 0) :: rest) (g : DirectGate q) :
    (gateSlots E fun j : Fin g.g.numQubits => qWire (R := R) (W := W) (g.wires j)).block E Slot.setup = [] := by
  have herase : ∀ j : Fin g.g.numQubits,
      (qWire (R := R) (W := W) (g.wires j)).erase E = ⟨.mem (.lit 0), .lit (g.wires j).val⟩ :=
    fun j => erase_qWire_head_zero E hQ (g.wires j)
  unfold gateSlots Slots.block Slots.all
  simp only [List.nil_append, List.append_nil, List.ofFn_eq_map]
  have hmap : (List.finRange g.g.numQubits).map
      (fun j => Slot.fixed ((qWire (R := R) (W := W) (g.wires j)).erase E)) =
      ((List.finRange g.g.numQubits).map fun j => (g.wires j).val).map
        fun k => Slot.fixed ⟨.mem (.lit 0), .lit k⟩ := by
    rw [List.map_map]
    apply List.map_congr_left; intro j _; exact congrArg Slot.fixed (herase j)
  rw [hmap]
  exact mapSlots_fixed_mem_zero_flatten _ _ _ _ _

/-- **Exact 1-Step-Per-Gate Theorem**:
For any `g : DirectGate q` (`X`, `H`, `S`, `T`, `CNOT`, `CCX`) in any environment `E` whose
top quantum register is `.mem (.lit 0)` (which holds automatically inside `compileEpisode`),
`(compileGate g).cost p E A = 1`. -/
theorem compileGate_cost_eq_one {R W : Lang.Ctx} {q : ℕ} (g : DirectGate q)
    (p : Prices (Adjoin Empty) Empty) (E : Env) (A : Bounds)
    {rest : List Loc} (hQ : E.Q = .mem (.lit 0) :: rest) :
    (compileGate (R := R) (W := W) g).cost p E A = 1 := by
  simp only [compileGate, Stmt.cost]
  rw [block_gateSlots_nil E hQ g]
  simp [Asm.Block.cost]

/-- **Exact Zero-Overhead Circuit Cost**:
For any gate list `gs : List (DirectGate q)` in an environment with `E.Q = .mem (.lit 0) :: rest`,
`(compileGates gs).cost p E A = gs.length`. -/
theorem compileGates_cost_eq_length {R W : Lang.Ctx} {q : ℕ} (gs : List (DirectGate q))
    (p : Prices (Adjoin Empty) Empty) (E : Env) (A : Bounds)
    {rest : List Loc} (hQ : E.Q = .mem (.lit 0) :: rest) :
    (compileGates (R := R) (W := W) gs).cost p E A = gs.length := by
  rw [compileGates_cost]
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      compileGate_cost_eq_one g p E A hQ, ih, Nat.add_comm]

/-! ## 2. Exact Cycle-Accurate Cost of `measureAll q` (`2 * q`) -/

private lemma erase_outPlace_head_lit {R : Lang.Ctx} {q b : ℕ}
    (E : Env) {wrest : List Loc} (hW : E.W = .mem (.lit b) :: wrest) (i : Fin q) :
    (outPlace (R := R) i).erase E E.W = ⟨.mem (.lit b), .lit i.val⟩ := by
  simp [outPlace, Place.erase, Path.erase, Step.erase, Var.loc, hW, Ix.erase,
    Stride.scale, Stride.one, Access.shift, Asm.Arith.mkAdd, Asm.Arith.mkMul]

private lemma measureInto_mem_lit_cost_eq (E : Env) (b k m a : ℕ) :
    ((Access.mk (.mem (.lit b)) (.lit k)).measureInto E).2.cost m a = 1 := by
  have hblk : ((Access.mk (.mem (.lit b)) (.lit k)).measureInto E).2 =
      [Asm.Macro.atom (Asm.Atom.st (.lit (b + k)) (.reg E.nd))] := by
    cases k <;> rfl
  rw [hblk]; simp [Asm.Block.cost, Asm.Macro.cost]

/-- **Exact Cycle-Accurate Measurement Cost (`2 * k`)**:
Measuring `k` qubits into a statically addressed output vector `E.W = .mem (.lit b) :: wrest`
costs **exactly** `2 * k` machine steps (`1` measurement + `1` `st` instruction per qubit). -/
theorem measureFrom_cost_eq {R : Lang.Ctx} {q b : ℕ} (k : ℕ) (hk : k ≤ q)
    (p : Prices (Adjoin Empty) Empty) (E : Env) (A : Bounds)
    {qrest wrest : List Loc} (hQ : E.Q = .mem (.lit 0) :: qrest)
    (hW : E.W = .mem (.lit b) :: wrest) :
    (measureFrom (R := R) q k hk).cost p E A = 2 * k := by
  induction k with
  | zero => simp [measureFrom, Stmt.cost]
  | succ k ih =>
    simp only [measureFrom, Stmt.cost]
    let idx : Fin q := ⟨q - (k + 1), by omega⟩
    rw [erase_qWire_head_zero E hQ idx, erase_outPlace_head_lit E hW idx]
    have haddr : ((Access.mk (.mem (.lit 0)) (.lit idx.val)).addr.addr E.nd E.na).1 = [] := rfl
    rw [haddr]
    have hst : Asm.Block.cost
        ((Access.mk (.mem (.lit b)) (.lit idx.val)).measureInto E).2
        (A.upTo (outPlace (R := R) idx).path.demand.peak)
        (outPlace (R := R) idx).path.demand.addend = 1 :=
      measureInto_mem_lit_cost_eq E b idx.val _ _
    have h0 : Asm.Block.cost []
        (A.upTo (qWire (R := R) (W := [.data (.vec q .one)]) idx).path.demand.peak)
        (qWire (R := R) (W := [.data (.vec q .one)]) idx).path.demand.addend = 0 := rfl
    rw [h0, ih (by omega)]
    dsimp only [idx] at hst ⊢
    rw [hst]
    omega

theorem measureAll_cost_eq {R : Lang.Ctx} {q b : ℕ}
    (p : Prices (Adjoin Empty) Empty) (E : Env) (A : Bounds)
    {qrest wrest : List Loc} (hQ : E.Q = .mem (.lit 0) :: qrest)
    (hW : E.W = .mem (.lit b) :: wrest) :
    (measureAll (R := R) q).cost p E A = 2 * q :=
  measureFrom_cost_eq q le_rfl p E A hQ hW

/-! ## 3. Exact Cycle-Accurate `compileEpisode` Cost Formula & `linearHSPEpisode` Bound -/

/-- **Exact `compileEpisode` Cost Formula**:
`(compileEpisode q hq gs).cost p E A = freshCost E A (.lit q) + gs.length + (measureAll q).cost p (E.fresh (.lit q)) (A.fresh q)`. -/
theorem compileEpisode_cost_eq {R : Lang.Ctx} (q : ℕ) (hq : 0 < q) (gs : List (DirectGate q))
    (p : Prices (Adjoin Empty) Empty) (E : Env) (A : Bounds) :
    (compileEpisode (R := R) q hq gs).cost p E A =
      freshCost E A (Sz.lit (R := R) (W := [.data (.vec q .one)]) q) + gs.length +
        (measureAll (R := R) q).cost p (E.fresh (.lit q)) (A.fresh q) := by
  have hfc : freshCost E A (Sz.lit (R := R) (W := [.data (.vec q .one)]) (q * 1)) =
      freshCost E A (Sz.lit (R := R) (W := [.data (.vec q .one)]) q) :=
    congrArg (fun n => freshCost E A (Sz.lit (R := R) (W := [.data (.vec q .one)]) n)) (Nat.mul_one q)
  simp only [compileEpisode, Stmt.cost, Lang.Shape.size, Ix.erase]
  rw [hfc, Nat.mul_one,
    compileGates_cost_eq_length gs p (E.fresh (.lit q)) (A.fresh q) (rest := _) rfl]
  omega

/-- **Exact Closed-Form `compileEpisode` Cost Formula (`freshCost + gs.length + 2 * q`)**:
Cycle-accurate to the single machine step (`1` step per gate + `2` steps per measured qubit)! -/
theorem compileEpisode_cost_exact {R : Lang.Ctx} {b : ℕ} (q : ℕ) (hq : 0 < q)
    (gs : List (DirectGate q)) (p : Prices (Adjoin Empty) Empty) (E : Env) (A : Bounds)
    {wrest : List Loc} (hW : E.W = .mem (.lit b) :: wrest) :
    (compileEpisode (R := R) q hq gs).cost p E A =
      freshCost E A (Sz.lit (R := R) (W := [.data (.vec q .one)]) q) +
        gs.length + 2 * q := by
  rw [compileEpisode_cost_eq,
    measureAll_cost_eq p (E.fresh (.lit q)) (A.fresh q) (qrest := _) (wrest := wrest) rfl hW]

/-- **Explicit Cost Bound for `linearHSPEpisode`**:
The gate portion is bounded by `m * r + 2 * m` (1 step per gate, zero overhead!). -/
theorem linearHSPEpisode_cost_le {R : Lang.Ctx} (m r : ℕ) (hmr : 0 < m + r)
    (A : Fin r → BitVec m) (p : Prices (Adjoin Empty) Empty) (E : Env) (B : Bounds) :
    (linearHSPEpisode (R := R) m r hmr A).cost p E B ≤
      freshCost E B (Sz.lit (R := R) (W := [.data (.vec (m + r) .one)]) (m + r)) + (m * r + 2 * m) +
        (measureAll (R := R) (m + r)).cost p (E.fresh (.lit (m + r))) (B.fresh (m + r)) := by
  rw [linearHSPEpisode, compileEpisode_cost_eq]
  have hlen :
      (hadamardLayer (m + r) m (Nat.le_add_right m r) ++
       compileLinearOracle A ++
       hadamardLayer (m + r) m (Nat.le_add_right m r)).length ≤ m * r + 2 * m := by
    simp only [List.length_append, hadamardLayer_length]
    have h1 := compileLinearOracle_length_le A
    omega
  omega

end QL.MLKEMn256
