/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectStubCost
public import QL.MLKEMn256.MLKEMDirectStabAmplified

/-!
# Multi-Episode `repeatStmt` / `seqList` Runtime Bounds for `mlkemDirectFullSolverMain`

Provides exact additive `Code.overhead` and `Stmt.cost` bounds for `repeatStmt s` and
`seqList`, combining directly with `mlkemDirectFullSolverMain_general_runtime_le`
(`MLKEMDirectStubCost.lean`) to bound the full multi-episode amplified tower inside
`mlkemDirectFullSolverMain` with zero kernel traversal!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm QL
open scoped Classical

theorem repeatStmt_overhead_le {R W : Lang.Ctx}
    (s : ℕ) (st : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]) (E : Env) :
    ((repeatStmt s st).code E).overhead ≤ s * (st.code E).overhead := by
  induction s with
  | zero =>
    simp only [repeatStmt, Stmt.code, Nat.zero_mul]
    exact Nat.le_of_eq rfl
  | succ s ih =>
    simp only [repeatStmt, Stmt.code]
    have h1 := Code.overhead_seq_le (st.code E) ((repeatStmt s st).code E)
    calc ((st.code E).seq ((repeatStmt s st).code E)).overhead
        ≤ (st.code E).overhead + ((repeatStmt s st).code E).overhead := h1
      _ ≤ (st.code E).overhead + s * (st.code E).overhead := Nat.add_le_add_left ih _
      _ = (s + 1) * (st.code E).overhead := by ring

theorem repeatStmt_cost_eq {R W : Lang.Ctx}
    (s : ℕ) (st : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]) (p : Prices (Adjoin Empty) Empty)
    (E : Env) (B : Bounds) :
    (repeatStmt s st).cost p E B = s * st.cost p E B := by
  induction s with
  | zero => simp [repeatStmt, Stmt.cost]
  | succ s ih =>
    simp only [repeatStmt, Stmt.cost, ih]
    ring

theorem seqList_overhead_le {R W : Lang.Ctx}
    (l : List (Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one])) (E : Env) :
    ((seqList l).code E).overhead ≤ (l.map fun st => (st.code E).overhead).sum := by
  induction l with
  | nil =>
    change Code.skip.overhead ≤ 0
    exact Nat.le_of_eq rfl
  | cons st rest ih =>
    simp only [seqList, Stmt.code, List.map_cons, List.sum_cons]
    have h1 := Code.overhead_seq_le (st.code E) ((seqList rest).code E)
    omega

/-- Combined multi-episode bound: for `stage2 := seqList (rounds.map (repeatStmt s))`,
`(stage2.code E).overhead + stage2.cost p E B ≤ s * ∑ r ∈ rounds, ((r.code E).overhead + r.cost p E B)`. -/
theorem seqList_repeatStmt_overhead_and_cost_le {R W : Lang.Ctx}
    (s : ℕ) (rounds : List (Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]))
    (p : Prices (Adjoin Empty) Empty) (E : Env) (B : Bounds) :
    ((seqList (rounds.map (repeatStmt s))).code E).overhead +
      (seqList (rounds.map (repeatStmt s))).cost p E B ≤
    s * (rounds.map fun st => (st.code E).overhead + st.cost p E B).sum := by
  have hov := seqList_overhead_le (rounds.map (repeatStmt s)) E
  have hcost : (seqList (rounds.map (repeatStmt s))).cost p E B =
      ((rounds.map (repeatStmt s)).map fun st => st.cost p E B).sum := by
    have hgen : ∀ l : List (Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]),
        (seqList l).cost p E B = (l.map fun st => st.cost p E B).sum := by
      intro l; induction l with
      | nil => simp [seqList, Stmt.cost]
      | cons st rest ih => simp [seqList, Stmt.cost, ih]
    exact hgen (rounds.map (repeatStmt s))
  have hsum : ∀ l : List (Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]),
      ((l.map (repeatStmt s)).map fun st => (st.code E).overhead).sum +
        ((l.map (repeatStmt s)).map fun st => st.cost p E B).sum ≤
      s * (l.map fun st => (st.code E).overhead + st.cost p E B).sum := by
    intro l; induction l with
    | nil => simp
    | cons st rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := repeatStmt_overhead_le s st E
      have h2 := repeatStmt_cost_eq s st p E B
      rw [h2]
      calc ((repeatStmt s st).code E).overhead +
              ((rest.map (repeatStmt s)).map fun x => (x.code E).overhead).sum +
            (s * st.cost p E B +
              ((rest.map (repeatStmt s)).map fun x => x.cost p E B).sum)
          = (((repeatStmt s st).code E).overhead + s * st.cost p E B) +
            (((rest.map (repeatStmt s)).map fun x => (x.code E).overhead).sum +
              ((rest.map (repeatStmt s)).map fun x => x.cost p E B).sum) := by ring
        _ ≤ (s * (st.code E).overhead + s * st.cost p E B) +
            s * (rest.map fun x => (x.code E).overhead + x.cost p E B).sum := by omega
        _ = s * ((st.code E).overhead + st.cost p E B +
            (rest.map fun x => (x.code E).overhead + x.cost p E B).sum) := by ring
  have hfin := hsum rounds
  omega

end QL.MLKEMn256

end
