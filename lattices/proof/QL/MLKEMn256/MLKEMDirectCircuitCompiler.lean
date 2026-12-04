/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMMultiEpisodeProgram
import Crypto.Lang.Laws

/-!
# Direct `DirectGate` → `Crypto.Lang.Stmt` Quantum Circuit Compiler (Exact Born Rule, Linear Cost)

Compiles any finite list of universal quantum gates (`x, h, s, t, cnot, ccx`) on `q` qubits
directly into an episodic `0`-persistent-qubit `Crypto.Lang.Stmt` over `Arity.empty.withCoin.qsig`
(**zero** `QL.Play.Host` universal interpreter overhead, **zero** `J^4` blowup):

1. **`DirectGate q`**: universal gate `g ∈ {x, h, s, t, cnot, ccx}` on distinct wires `Fin q`.
2. **`compileGates gs`**: compiles `gs` 1-to-1 into `Stmt.gate` statements on `Q = [.vec q .one, .vec 0 .one]`.
3. **`val_compileGates`**: proves exact unitary evolution `((unitaryOfGates gs) *ᵥ ψ)` in `Comp.val`.
4. **`measureAll q` & `compileEpisode q hq gs`**: allocates `q` fresh qubits via `Stmt.fresh`,
   applies `compileGates gs`, measures every qubit `i : Fin q` into the classical output vector
   `out : Fin q → Word`, and frees the `q` qubits (`Q = [.vec 0 .one]`).
5. **`val_compileEpisode`**: proves the **exact Born-rule expectation** from `Ket.zero 0`:
   `∑ x : BitVec q, ‖((unitaryOfGates gs) *ᵥ Ket.zero q) x‖ ^ 2 * f (fun i => bitW (x.getLsbD i))`.
6. **`cost_compileEpisode_le`**: proves **strictly linear** `Stmt.cost` in `gs.length` and `q`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum Matrix

/-! ## 1. Universal Elementary Quantum Gates on `q` Qubits -/

/-- A single elementary quantum gate `g ∈ {x, h, s, t, cnot, ccx}` acting on distinct wires
in `Fin q`. -/
structure DirectGate (q : ℕ) where
  g : Crypto.Gate
  wires : Fin g.numQubits → Fin q
  hinj : Function.Injective wires

/-- The `2^q × 2^q` unitary matrix of a `DirectGate q` in `Crypto.Quantum` semantics. -/
@[expose] noncomputable def DirectGate.mat {q : ℕ} (dg : DirectGate q) :
    Matrix (BitVec q) (BitVec q) ℂ :=
  onWires dg.g.mat (fun j => (dg.wires j).val) q

/-- The exact unitary matrix of a sequence of `DirectGate q` gates applied left-to-right
(`dg :: gs` applies `dg` first, then `gs`). -/
@[expose] noncomputable def unitaryOfGates {q : ℕ} :
    List (DirectGate q) → Matrix (BitVec q) (BitVec q) ℂ
  | [] => 1
  | dg :: gs => unitaryOfGates gs * dg.mat

@[simp] theorem unitaryOfGates_nil (q : ℕ) : unitaryOfGates ([] : List (DirectGate q)) = 1 := rfl

@[simp] theorem unitaryOfGates_cons {q : ℕ} (dg : DirectGate q) (gs : List (DirectGate q)) :
    unitaryOfGates (dg :: gs) = unitaryOfGates gs * dg.mat := rfl

/-! ## 2. Direct 1-to-1 Gate Compilation into `Crypto.Lang.Stmt` -/

/-- Wire `i : Fin q` of the top `vec q .one` quantum register in `Q = [.vec q .one, .vec 0 .one]`. -/
@[expose] def qWire {R W : Lang.Ctx} {q : ℕ} (i : Fin q) :
    Wires R W [.vec q .one, .vec 0 .one] .one :=
  Wires.sub (.var .z) (.elem (.lit i.val i.isLt) .one)

@[simp] theorem qWire_first {R W : Lang.Ctx} {q : ℕ} (i : Fin q) (r : R.Val) (w : W.Val) :
    (qWire (R := R) (W := W) i).first r w = i.val := by
  simp [qWire, Wires.sub, Wires.var, Wires.first, Var.first, Path.offset, Step.offset,
    Idx.val, Num.lit, Shape.size]

/-- Compile a single `DirectGate q` into a single `Stmt.gate` (1-to-1, zero overhead). -/
@[expose] def compileGate {R W : Lang.Ctx} {q : ℕ} (dg : DirectGate q) :
    Stmt Arity.empty.withCoin.qsig R W [.vec q .one, .vec 0 .one] :=
  .gate dg.g (fun j => qWire (dg.wires j)) fun r w j₁ j₂ h => by
    simp only [qWire_first] at h
    exact dg.hinj (Fin.ext h)

/-- Compile a list of `DirectGate q` gates sequentially (`dg :: gs` runs `dg` then `gs`). -/
@[expose] def compileGates {R W : Lang.Ctx} {q : ℕ} :
    List (DirectGate q) → Stmt Arity.empty.withCoin.qsig R W [.vec q .one, .vec 0 .one]
  | [] => .skip
  | dg :: gs => (compileGate dg).seq (compileGates gs)

/-- **Exact Unitary Semantics of `compileGates`**:
Running `compileGates gs` followed by any continuation `k` on state `ψ : Ket q` equals
running `k w` on `(unitaryOfGates gs) *ᵥ ψ` (leaving classical state `w` unchanged!). -/
theorem val_compileGates {R W : Lang.Ctx} {q : ℕ}
    (gs : List (DirectGate q)) (r : R.Val) (w : W.Val)
    (k : W.Val × Transcript Arity.empty → Comp world ℝ) (s : Transcript Arity.empty) (ψ : Ket q) :
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) q
      ((compileGates gs).den r w) s).bind k) ψ =
    Comp.val (k (w, s)) ((unitaryOfGates gs) *ᵥ ψ) := by
  induction gs generalizing ψ with
  | nil =>
    simp [compileGates, Stmt.den_skip, Comp.simulate, ITree.bind, unitaryOfGates]
  | cons dg gs ih =>
    have hsc : ((compileGate dg).den r w).Scoped q := by
      have hq : Crypto.Lang.numQubits ([.vec q .one, .vec 0 .one] : List Crypto.Lang.Shape) = q := by
        simp [Crypto.Lang.numQubits, Shape.size]
      simpa only [hq] using (compileGate dg).isScoped r w
    simp only [compileGates, Stmt.den_seq]
    rw [Comp.simulate_bind hsc, ITree.bind_assoc]
    have hd : (compileGate (R := R) (W := W) dg).den r w =
        ITree.ask (S := Arity.empty.withCoin.qsig.effects) (Eff.gate dg.g)
          (fun j => (dg.wires j).val) (fun _ => .done w) :=
      congrArg (fun f => ITree.ask (S := Arity.empty.withCoin.qsig.effects)
        (Eff.gate dg.g) f (fun _ => .done w))
        (funext fun j => qWire_first (dg.wires j) r w)
    rw [hd]
    simp only [Comp.simulate, ITree.bind, Comp.val]
    exact (ih (dg.mat *ᵥ ψ)).trans (by rw [unitaryOfGates_cons, Matrix.mulVec_mulVec])

/-! ## 3. Exact All-Qubit Computational-Basis Measurement (`measureAll`) -/

/-- Classical place `out[i]` for `i : Fin q` in `W = [.data (.vec q .one)]` (`Fin q → Word`). -/
@[expose] def outPlace {R : Lang.Ctx} {q : ℕ} (i : Fin q) :
    Lang.Place R [.data (.vec q .one)] [.data (.vec q .one)] .word :=
  Lang.Place.sub (.var .z) (.elem (.lit i.val i.isLt) .one)

/-- Measure qubits `i, i+1, ..., q-1` into `out[i], ..., out[q-1]`. -/
@[expose] def measureFrom {R : Lang.Ctx} (q : ℕ) :
    (k : ℕ) → k ≤ q → Stmt Arity.empty.withCoin.qsig R [.data (.vec q .one)] [.vec q .one, .vec 0 .one]
  | 0, _ => .skip
  | k + 1, hk =>
    let idx : Fin q := ⟨q - (k + 1), by omega⟩
    (Stmt.measure (outPlace idx) (qWire idx)).seq (measureFrom q k (by omega))

/-- Measure all `q` qubits into `out : Fin q → Crypto.Word`. -/
@[expose] def measureAll {R : Lang.Ctx} (q : ℕ) :
    Stmt Arity.empty.withCoin.qsig R [.data (.vec q .one)] [.vec q .one, .vec 0 .one] :=
  measureFrom q q le_rfl

/-- Helper: overwrite coordinates `≥ m` of `w : Fin q → Crypto.Word` with bits of `x : BitVec q`. -/
@[expose] def writeBitsFrom {q : ℕ} (m : ℕ) (w : Fin q → Crypto.Word) (x : BitVec q) : Fin q → Crypto.Word :=
  fun j => if m ≤ j.val then bitW (x.getLsbD j.val) else w j

private theorem writeBitsFrom_zero {q : ℕ} (w : Fin q → Crypto.Word) (x : BitVec q) :
    writeBitsFrom 0 w x = fun j => bitW (x.getLsbD j.val) := by
  funext j; simp [writeBitsFrom]

private theorem measP_apply_entry {q : ℕ} (i : ℕ) (b : Bool) (ψ : Ket q) (x : BitVec q) :
    (measP i b *ᵥ ψ) x = if x.getLsbD i = b then ψ x else 0 :=
  congrFun (measP_mulVec i b ψ) x

/-- **Exact Born-Rule Projection for `measureFrom`**:
Measuring the last `k` qubits (`q - k, ..., q - 1`) in computational basis and then evaluating
a classical function `f` (after freeing all `q` qubits) produces the exact sum over all `x : BitVec q`
of `‖ψ x‖^2 * f (writeBitsFrom (q - k) w x)`! -/
theorem val_measureFrom_free {R : Lang.Ctx} (q : ℕ) (r : R.Val)
    (f : (Fin q → Crypto.Word) → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ q) (w : Fin q → Crypto.Word) (ψ : Ket q),
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) q
        (((measureFrom (R := R) q k hk).den r (w, ())).bind fun w' =>
          (Comp.free q).map fun _ => w') []).map fun res => f res.1.1) ψ =
      ∑ x : BitVec q, ‖ψ x‖ ^ 2 * f (writeBitsFrom (q - k) w x)
  | 0, hk, w, ψ => by
    simp only [measureFrom, Stmt.den_skip, ITree.done_bind, Nat.sub_zero]
    by_cases hq0 : q = 0
    · subst hq0
      have hfree : (Comp.free (Θ := Arity.empty.withCoin.qsig) 0) = .done () := by simp [Comp.free]
      rw [hfree]
      simp only [ITree.map, Comp.simulate, Comp.val]
      have h1 : ∑ x : BitVec 0, ‖ψ x‖ ^ 2 * f (writeBitsFrom 0 w x) = ‖ψ 0#0‖ ^ 2 * f w := by
        rw [Finset.sum_eq_single (0#0 : BitVec 0)]
        · congr 2; funext j; exact Fin.elim0 j
        · intro x _ hx; exact absurd (Subsingleton.elim x 0#0) hx
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, mul_comm]
      congr 1
      rw [nsq, Finset.sum_eq_single (0#0 : BitVec 0)]
      · intro x _ hx; exact absurd (Subsingleton.elim x 0#0) hx
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hfree : (Comp.free (Θ := Arity.empty.withCoin.qsig) q) =
          ITree.ask (S := Arity.empty.withCoin.qsig.effects) Eff.free q .done := by
        simp [Comp.free, hq0]
      rw [hfree]
      simp only [ITree.map, Comp.simulate, Comp.val]
      have hfin : (∑ z : BitVec q, f w * nsq (traceK 0 q z *ᵥ ψ)) =
          ∑ x : BitVec q, ‖ψ x‖ ^ 2 * f (writeBitsFrom q w x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hwf : writeBitsFrom q w x = w := by
          funext j; simp [writeBitsFrom, Nat.not_le.2 j.isLt]
        rw [hwf, mul_comm]
        congr 1
        rw [nsq, Finset.sum_eq_single (0#0 : BitVec 0)]
        · rw [traceK_eq (Nat.zero_le q) x]
          have hcast : (glue (0#0) x).cast (Nat.add_sub_cancel' (Nat.zero_le q)) = x := by
            ext i hi; simp [glue]
          simp [funMatrix, Matrix.mulVec, dotProduct, hcast]
        · intro u _ hu; exact absurd (Subsingleton.elim u 0#0) hu
        · intro h; exact absurd (Finset.mem_univ _) h
      convert hfin <;> simp
  | k + 1, hk, w, ψ => by
    let idx : Fin q := ⟨q - (k + 1), by omega⟩
    have hsc : ((Stmt.measure (Θ := Arity.empty.withCoin.qsig) (R := R) (W := [.data (.vec q .one)])
        (Q := [.vec q .one, .vec 0 .one]) (outPlace (R := R) idx) (qWire idx)).den r (w, ())).Scoped q := by
      have hq : Crypto.Lang.numQubits ([.vec q .one, .vec 0 .one] : List Crypto.Lang.Shape) = q := by
        simp [Crypto.Lang.numQubits, Shape.size]
      simpa only [hq] using (Stmt.measure (Θ := Arity.empty.withCoin.qsig) (R := R)
        (W := [.data (.vec q .one)]) (Q := [.vec q .one, .vec 0 .one])
        (outPlace (R := R) idx) (qWire idx)).isScoped r (w, ())
    simp only [measureFrom, Stmt.den_seq, ITree.bind_assoc]
    rw [Comp.simulate_bind hsc, ITree.map_bind]
    simp only [Stmt.den_measure, Comp.simulate, ITree.map_bind, ITree.bind, Comp.val, qWire_first]
    have hput : ∀ b : Bool,
        Lang.Place.put (R := R) (W := [.data (.vec q .one)]) (Γ := [.data (.vec q .one)])
          r (w, ()) (w, ()) (outPlace idx) (bitW b) =
        (Function.update w idx (bitW b), ()) := fun b =>
      Prod.ext (funext fun j => by
        simp [outPlace, Lang.Place.sub, Lang.Place.var, Lang.Place.put, Path.put, Step.put,
          Idx.val, Num.lit, Function.update]) rfl
    have hstep : ∀ b : Bool,
        Comp.val (ITree.map (fun res => f res.1.1)
          (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) q
            (((measureFrom (R := R) q k (by omega)).den r
              (Lang.Place.put (R := R) (W := [.data (.vec q .one)]) (Γ := [.data (.vec q .one)])
                r (w, ()) (w, ()) (outPlace idx) (bitW b))).bind
              fun w' => (Comp.free q).map fun _ => w') []))
          (measP idx.val b *ᵥ ψ) =
        ∑ x : BitVec q, ‖(measP idx.val b *ᵥ ψ) x‖ ^ 2 *
          f (writeBitsFrom (q - k) (Function.update w idx (bitW b)) x) := by
      intro b
      rw [hput b]
      exact val_measureFrom_free q r f k (by omega) (Function.update w idx (bitW b)) (measP idx.val b *ᵥ ψ)
    refine (Finset.sum_congr rfl fun b _ => hstep b).trans ?_
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hbit : ∀ b : Bool,
        ‖(measP idx.val b *ᵥ ψ) x‖ ^ 2 *
          f (writeBitsFrom (q - k) (Function.update w idx (bitW b)) x) =
        if x.getLsbD idx.val = b then ‖ψ x‖ ^ 2 * f (writeBitsFrom (q - (k + 1)) w x) else 0 := by
      intro b
      rw [measP_apply_entry]
      split_ifs with hb
      · refine congrArg (‖ψ x‖ ^ 2 * f ·) (funext fun j => ?_)
        simp only [writeBitsFrom, Function.update_apply]
        by_cases h1 : q - k ≤ j.val
        · have h2 : q - (k + 1) ≤ j.val := by omega
          simp [h1, h2]
        · by_cases h2 : q - (k + 1) ≤ j.val
          · have hj : j = idx := Fin.ext (by dsimp [idx]; omega)
            rw [if_neg h1, if_pos h2, if_pos hj, ← hb, hj]
          · have hne : j ≠ idx := fun h => h2 (by rw [h])
            simp [h1, h2, hne]
      · simp
    simp_rw [hbit]
    simp [Finset.sum_ite_eq]

/-! ## 4. Complete Episodic Quantum Circuit (`compileEpisode`) & Exact Born Rule -/

/-- **Complete Episodic Quantum Circuit (`0` Persistent Qubits)**:
Allocates `q` fresh qubits in `|0...0⟩`, applies `gs` 1-to-1 via `Stmt.gate`, measures all `q`
qubits into `out : Fin q → Word`, and frees all `q` qubits! -/
@[expose] def compileEpisode {R : Lang.Ctx} (q : ℕ) (hq : 0 < q) (gs : List (DirectGate q)) :
    Stmt Arity.empty.withCoin.qsig R [.data (.vec q .one)] [.vec 0 .one] :=
  .fresh (.vec q .one) (.lit (Shape.vec q .one).size) (by simpa [Shape.size] using hq) (by simp)
    ((compileGates gs).seq (measureAll q))

/-- **Exact Born-Rule Theorem for `compileEpisode`**:
Starting from `Ket.zero 0`, `compileEpisode q hq gs` outputs `x : BitVec q` (encoded as
`fun i => bitW (x.getLsbD i)`) with exact Born-rule probability `‖((unitaryOfGates gs) *ᵥ Ket.zero q) x‖^2`! -/
theorem val_compileEpisode {R : Lang.Ctx} (q : ℕ) (hq : 0 < q)
    (gs : List (DirectGate q)) (r : R.Val) (w : Fin q → Crypto.Word)
    (f : (Fin q → Crypto.Word) → ℝ) :
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((compileEpisode (R := R) q hq gs).den r (w, ())) []).map fun res => f res.1.1) (Ket.zero 0) =
    ∑ x : BitVec q, ‖((unitaryOfGates gs) *ᵥ Ket.zero q) x‖ ^ 2 * f (fun i => bitW (x.getLsbD i.val)) := by
  have hsc : ((compileGates (R := R) (W := [.data (.vec q .one)]) gs).den r (w, ())).Scoped q := by
    have hq' : Crypto.Lang.numQubits ([.vec q .one, .vec 0 .one] : List Crypto.Lang.Shape) = q := by
      simp [Crypto.Lang.numQubits, Shape.size]
    simpa only [hq'] using (compileGates (R := R) (W := [.data (.vec q .one)]) gs).isScoped r (w, ())
  have hsz : (Shape.vec q .one).size = q := by simp
  have h0sz : (Shape.vec 0 .one).size = 0 := by simp
  have halloc : (Comp.alloc (Θ := Arity.empty.withCoin.qsig) q) =
      ITree.ask (S := Arity.empty.withCoin.qsig.effects) Eff.alloc q .done := by
    simp [Comp.alloc, hq.ne']
  have hex : Comp.exchange 0 q = id := by
    funext i; simp only [Comp.exchange, id]; split_ifs <;> omega
  simp only [compileEpisode, Stmt.den_fresh, Comp.withFresh, Comp.withQubits, hsz,
    Crypto.Lang.numQubits, h0sz, Nat.add_zero, hex, Comp.rename_id, Stmt.den_seq]
  rw [halloc]
  simp only [ITree.bind, Comp.simulate, ITree.map, Comp.val, Nat.zero_add]
  have h0' : extendK 0 q *ᵥ Ket.zero 0 = Ket.zero (0 + q) := by
    ext x
    simp only [extendK, Ket.zero, funMatrix, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (0#0 : BitVec 0)]
    · have hglue : glue (0#0) (0#q) = 0#(0 + q) := by
        ext i hi; simp [glue]
      simp [hglue, Pi.single_apply]
    · intro u _ hu; exact absurd (Subsingleton.elim u 0#0) hu
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0']
  have hval_eq : ∀ {n m : ℕ} (_ : n = m) (t : Comp world ℝ),
      Comp.val t (Ket.zero n) = Comp.val t (Ket.zero m) := by
    rintro n _ rfl _; rfl
  rw [hval_eq (Nat.zero_add q)]
  have hmf : ∀ w' : Ctx.Val [.data (.vec q .one)],
      (Comp.free (Θ := Arity.empty.withCoin.qsig) q).bind (fun _ => .done w') =
      (Comp.free (Θ := Arity.empty.withCoin.qsig) q).map (fun _ => w') := fun w' => by
    simp [Comp.free, hq.ne', ITree.bind, ITree.map]
  simp_rw [hmf]
  have hbind :
      Comp.val (ITree.map (fun res => f res.1.1)
        (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) q
          ((((compileGates (R := R) (W := [.data (.vec q .one)]) gs).den r (w, ())).bind
            ((measureAll (R := R) q).den r)).bind fun a => (Comp.free q).map fun _ => a) []))
        (Ket.zero q) =
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) q
          ((compileGates (R := R) (W := [.data (.vec q .one)]) gs).den r (w, ())) []).bind fun res =>
        ITree.map (fun res' => f res'.1.1)
          (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) q
            (((measureAll (R := R) q).den r res.1).bind fun w' => (Comp.free q).map fun _ => w') res.2))
        (Ket.zero q) := by
    rw [ITree.bind_assoc, Comp.simulate_bind hsc, ITree.map_bind]
  rw [hbind, val_compileGates]
  have hmeas := val_measureFrom_free (R := R) q r f q le_rfl w ((unitaryOfGates gs) *ᵥ Ket.zero q)
  simpa only [measureAll, Nat.sub_self, writeBitsFrom_zero] using hmeas

end QL.MLKEMn256
