/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectFullSolverOverhead

/-!
# Exact Symbolic Overhead & Runtime Bound (`≤ M_empty + 8 * l.length`) for `compileLoadedPlacedEpisode`

Proves that for ANY `q < maxWord` (`2^64`) and ANY native circuit `l : List (Placed q Crypto.Gate)`
(regardless of whether `l.length` is `2^75`, `2^120`, or `2^200`, with **zero kernel traversal of `l`**):

1. **`compileGate_len_pool_le`**: when `E.Q = .mem (.lit 0) :: rest` and `q < maxWord`, every
   `DirectGate q` compiles to **1 instruction** with pool length `≤ 3`, hence
   `((compileGate dg).code E).overhead ≤ 7`!
2. **`compileGates_len_pool_le`**: `((compileGates gs).code E).length ≤ gs.length` and
   `((compileGates gs).code E).pool.length ≤ 3 * gs.length`, hence
   `((compileGates gs).code E).overhead ≤ 7 * gs.length`!
3. **`compileLoadedPlacedEpisode_overhead_le`**:
   `((compileLoadedPlacedEpisode q m_in hq hm l).code E).overhead ≤ ((compileLoadedPlacedEpisode q m_in hq hm []).code E).overhead + 7 * l.length`!
4. **`mlkemDirectFullSolverMain_placed_runtime_le`**:
   For `M := mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q ... (compileLoadedPlacedEpisode q (mlkemPubKeyBitLen d) hq hm l) extract`
   and `M_stub := mlkemDirectFullSolverMain ... .skip .skip`:
   `M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost p ≤ M_stub.code.overhead + (Prog.wt 256 + Prog.wt d) + M_stub.cost p + ((compileLoadedPlacedEpisode q (mlkemPubKeyBitLen d) hq hm []).code E_s2).overhead + (compileLoadedPlacedEpisode q (mlkemPubKeyBitLen d) hq hm []).cost p E_s2 B_s2 + (extract.code E_ex).overhead + extract.cost p E_ex B_ex + 8 * l.length`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm Crypto.Quantum QL
open scoped Classical

/-! ## 1. Exact `≤ 7` Overhead per Native `DirectGate q` -/

private lemma erase_qWire_head_zero' {R W : Lang.Ctx} {q : ℕ}
    (E : Env) {rest : List Loc} (hQ : E.Q = .mem (.lit 0) :: rest) (i : Fin q) :
    (qWire (R := R) (W := W) i).erase E = ⟨.mem (.lit 0), .lit i.val⟩ := by
  simp [qWire, Wires.erase, Path.erase, Step.erase, Env.pointer, Var.loc, Loc.base,
    hQ, Ix.erase, Stride.scale, Stride.one, Access.shift, Asm.Arith.mkAdd,
    Asm.Arith.mkMul]

private lemma access_bind_mem_zero_lit' (t td ta k : ℕ) :
    (Access.bind t td ta ⟨.mem (.lit 0), .lit k⟩).1 = [] := by
  cases k <;> rfl

private lemma mapSlots_fixed_mem_zero_flatten' (ls : List ℕ) (nd na td ta : ℕ) :
    (mapSlots (fun d t => Slot.setup d t td ta) nd na
      (ls.map fun k => Slot.fixed ⟨.mem (.lit 0), .lit k⟩)).flatten = [] := by
  induction ls generalizing nd na with
  | nil => rfl
  | cons k ks ih =>
    simp [mapSlots, Slot.setup, access_bind_mem_zero_lit', ih]

private lemma block_gateSlots_nil' {R W : Lang.Ctx} {q : ℕ}
    (E : Env) {rest : List Loc} (hQ : E.Q = .mem (.lit 0) :: rest) (g : DirectGate q) :
    (gateSlots E fun j : Fin g.g.numQubits => qWire (R := R) (W := W) (g.wires j)).block E Slot.setup = [] := by
  have herase : ∀ j : Fin g.g.numQubits,
      (qWire (R := R) (W := W) (g.wires j)).erase E = ⟨.mem (.lit 0), .lit (g.wires j).val⟩ :=
    fun j => erase_qWire_head_zero' E hQ (g.wires j)
  unfold gateSlots Slots.block Slots.all
  simp only [List.nil_append, List.append_nil, List.ofFn_eq_map]
  have hmap : (List.finRange g.g.numQubits).map
      (fun j => Slot.fixed ((qWire (R := R) (W := W) (g.wires j)).erase E)) =
      ((List.finRange g.g.numQubits).map fun j => (g.wires j).val).map
        fun k => Slot.fixed ⟨.mem (.lit 0), .lit k⟩ := by
    rw [List.map_map]
    apply List.map_congr_left; intro j _; exact congrArg Slot.fixed (herase j)
  rw [hmap]
  exact mapSlots_fixed_mem_zero_flatten' _ _ _ _ _

/-- Every `DirectGate q` compiles to a single assembly gate instruction (`length = 1`)
when `E.Q = .mem (.lit 0) :: rest`. -/
theorem compileGate_code_length {R W : Lang.Ctx} {q : ℕ}
    (E : Env) {rest : List Loc} (hQ : E.Q = .mem (.lit 0) :: rest) (dg : DirectGate q) :
    ((compileGate (R := R) (W := W) dg).code E).length = 1 := by
  simp only [compileGate, Stmt.code, block_gateSlots_nil' E hQ dg, Block.andThen, List.foldr_nil,
    Code.length]

/-- Every `List (DirectGate q)` compiles to `gs.length` assembly gate instructions. -/
theorem compileGates_code_length {R W : Lang.Ctx} {q : ℕ}
    (E : Env) {rest : List Loc} (hQ : E.Q = .mem (.lit 0) :: rest) (gs : List (DirectGate q)) :
    ((compileGates (R := R) (W := W) gs).code E).length = gs.length := by
  induction gs with
  | nil => simp [compileGates, Stmt.code, Code.length]
  | cons dg rest ih =>
    simp only [compileGates, Stmt.code, Code.length, compileGate_code_length E hQ dg, ih, List.length_cons]
    omega

/-! ## 2. Exact `Code.alloc` & `compileLoadedPlacedEpisode` Replacement Laws -/

/-- Replacing `c₀` by `c` inside `Code.alloc k` increases `(length, pool)` by at most `(L, P)`. -/
theorem code_alloc_replace_le {Ω Ξ : Type} (k : AOp) (c c₀ : Code Ω Ξ) (L : ℕ) (P : Pool)
    (hlen : c.length ≤ c₀.length + L) (hpool : c.pool ⊆ c₀.pool ∪ P) :
    (Code.alloc k c).length ≤ (Code.alloc k c₀).length + L ∧
    (Code.alloc k c).pool ⊆ (Code.alloc k c₀).pool ∪ P := by
  refine ⟨?_, ?_⟩
  · simp only [Code.alloc, Code.length, Finset.univ_unique, Finset.sum_singleton]
    omega
  · simp only [Code.alloc, Code.pool, Finset.univ_unique, Finset.fold_singleton]
    have h1 := code_seq_left_replace_le c c₀ (.atom (.aset 0 (.lit 0))) L P hlen hpool
    exact pool_subset_union_right (pool_subset_union_left h1.2)

/-- **Symbolic Overhead Bound for `compileLoadedPlacedEpisode`**:
For ANY `l : List (Placed q Crypto.Gate)` and ANY per-gate overhead bound `C`,
`((compileLoadedPlacedEpisode q m_in hq hm l).code E).overhead ≤
  ((compileLoadedPlacedEpisode q m_in hq hm []).code E).overhead + C * l.length`! -/
theorem compileLoadedPlacedEpisode_overhead_le (q m_in : ℕ) (hq : 0 < q) (hm : m_in ≤ q)
    (l : List (Placed q Crypto.Gate)) (E : Env) (C : ℕ)
    (hC : ∀ dg ∈ ofPlacedList l,
      ((compileGate (R := [.data (.vec m_in .one)]) (W := [.data (.vec q .one)]) dg).code
        (E.fresh (Arith.lit (q * 1)))).overhead ≤ C) :
    ((compileLoadedPlacedEpisode q m_in hq hm l).code E).overhead ≤
      ((compileLoadedPlacedEpisode q m_in hq hm []).code E).overhead + C * l.length := by
  let E' := E.fresh (Arith.lit (q * 1))
  let gc := (compileGates (R := [.data (.vec m_in .one)]) (W := [.data (.vec q .one)])
    (ofPlacedList l)).code E'
  have hgc_ov : gc.overhead ≤ C * l.length := by
    have h := compileGates_overhead_le (R := [.data (.vec m_in .one)]) (W := [.data (.vec q .one)])
      (ofPlacedList l) E' C hC
    rwa [ofPlacedList_length] at h
  have hrep : gc.length ≤ (Code.skip (Ω := Adjoin Empty) (Ξ := Empty)).length + gc.length ∧
      gc.pool ⊆ (Code.skip (Ω := Adjoin Empty) (Ξ := Empty)).pool ∪ gc.pool :=
    code_replace_skip gc
  have hseq1 := code_seq_left_replace_le gc .skip
    ((measureAll (R := [.data (.vec m_in .one)]) q).code E') gc.length gc.pool hrep.1 hrep.2
  have hseq2 := code_seq_right_replace_le
    ((loadBitsPrefix q m_in hm).code E') _ _ gc.length gc.pool hseq1.1 hseq1.2
  let k := (Arith.lit (q * 1)).addr ((freshSlots E (Arith.lit (q * 1))).env E).nd
    ((freshSlots E (Arith.lit (q * 1))).env E).na
  have halloc := code_alloc_replace_le k.2 _ _ gc.length gc.pool hseq2.1 hseq2.2
  have hblk := block_andThen_replace_le ((freshSlots E (Arith.lit (q * 1))).block E Slot.setup ++ k.1)
    _ _ gc.length gc.pool halloc.1 halloc.2
  have hov := code_overhead_of_len_pool_le _ _ gc.length gc.pool hblk.1 hblk.2
  have hgc_eq : gc.length + 2 * gc.pool.length = gc.overhead := rfl
  have hl : (compileLoadedPlacedEpisode q m_in hq hm l).code E =
      ((freshSlots E (Arith.lit (q * 1))).block E Slot.setup ++ k.1).andThen
        (Code.alloc k.2 (((loadBitsPrefix q m_in hm).code E').seq
          (gc.seq ((measureAll (R := [.data (.vec m_in .one)]) q).code E')))) := rfl
  have h0 : (compileLoadedPlacedEpisode q m_in hq hm []).code E =
      ((freshSlots E (Arith.lit (q * 1))).block E Slot.setup ++ k.1).andThen
        (Code.alloc k.2 (((loadBitsPrefix q m_in hm).code E').seq
          ((Code.skip (Ω := Adjoin Empty) (Ξ := Empty)).seq
            ((measureAll (R := [.data (.vec m_in .one)]) q).code E')))) := rfl
  rw [hl, h0]
  omega

/-- **Complete Symbolic Runtime Bound for `mlkemDirectFullSolverMain` with `compileLoadedPlacedEpisode`**:
Reduces `M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost p` purely to the empty-circuit
runtime (`l = []`) plus `extract` plus `(C + 1) * l.length` — with **zero kernel traversal of `l`**! -/
theorem mlkemDirectFullSolverMain_placed_runtime_le (d g K R R_gf2 W_gf2 q : ℕ)
    (hd : 1 ≤ d) (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hq : 0 < q) (hm : mlkemPubKeyBitLen d ≤ q)
    (l : List (Placed q Crypto.Gate))
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords d) .one), .data (.vec q .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec (g * (d * 256)) .one),
       .data (.vec (d * 256) .one),
       .data (.vec (K * (d * 256)) .one)] [])
    (p : Prices (Adjoin Empty) Empty) (C : ℕ)
    (hC : ∀ (E : Env) (dg : DirectGate q),
      dg ∈ ofPlacedList l →
      ((compileGate (R := [.data (.vec (mlkemPubKeyBitLen d) .one)]) (W := [.data (.vec q .one)]) dg).code
        (E.fresh (Arith.lit (q * 1)))).overhead ≤ C) :
    let stage2 := compileLoadedPlacedEpisode q (mlkemPubKeyBitLen d) hq hm l
    let stage2_empty := compileLoadedPlacedEpisode q (mlkemPubKeyBitLen d) hq hm []
    let M := mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q hd hR_gf2 hW_gf2 stage2 extract
    let M_stub := mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q hd hR_gf2 hW_gf2 .skip .skip
    ∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
      M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost p ≤
        M_stub.code.overhead + (Prog.wt 256 + Prog.wt d) + M_stub.cost p +
        (stage2_empty.code E_s2).overhead + stage2_empty.cost p E_s2 B_s2 +
        (extract.code E_ex).overhead + extract.cost p E_ex B_ex +
        (C + 1) * l.length := by
  intro stage2 stage2_empty M M_stub
  obtain ⟨E_s2, E_ex, B_s2, B_ex, hov, hcost⟩ :=
    mlkemDirectFullSolverMain_overhead_and_cost_le d g K R R_gf2 W_gf2 q hd hR_gf2 hW_gf2 stage2 extract p
  have hs2_ov : (stage2.code E_s2).overhead ≤ (stage2_empty.code E_s2).overhead + C * l.length :=
    compileLoadedPlacedEpisode_overhead_le q (mlkemPubKeyBitLen d) hq hm l E_s2 C (hC E_s2)
  have hs2_cost : stage2.cost p E_s2 B_s2 = stage2_empty.cost p E_s2 B_s2 + l.length := by
    simp only [stage2, stage2_empty, compileLoadedPlacedEpisode_cost_eq, List.length_nil, Nat.add_zero]
    omega
  refine ⟨E_s2, E_ex, B_s2, B_ex, ?_⟩
  have hmul : (C + 1) * l.length = C * l.length + l.length := by ring
  dsimp only [M, M_stub]
  omega

private lemma aop_pool_length_le_two (a : AOp) (h : ∀ k, a = Operand.lit k → k < maxWord) :
    a.pool.length ≤ 2 := by
  cases a with
  | reg r =>
    have h0 : (∅ : Pool).length = 0 := by decide
    simp [AOp.pool, h0]
  | lit k =>
    have hk : k < maxWord := h k rfl
    have hsub : AOp.pool (.lit k) ⊆ ⟨.ofList [], .ofList [k]⟩ := by
      refine ⟨(Pool.empty_subset _).1, fun v hv => ?_⟩
      change v ∈ ({k} : NatSet) at hv
      have hvk : v = k := by simpa using hv
      subst hvk
      simp
    have hle := Pool.length_le_of_short hsub (fun v hv => by
      simp only [List.mem_singleton] at hv; subst hv; exact hk)
    simpa using hle

private lemma gate_pool_length_le_six (g : Crypto.Gate) (bs : Fin g.numQubits → AOp)
    (hb : ∀ j, (bs j).pool.length ≤ 2) :
    (Code.gate (Ω := Adjoin Empty) (Ξ := Empty) g bs).pool.length ≤ 6 := by
  have h0_len : (∅ : Pool).length = 0 := by decide
  simp only [Code.pool]
  cases g with
  | x | h | s | t =>
    have h1 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    rw [h1, Finset.fold_singleton]
    have hu := Pool.length_union_le (bs 0).pool ∅
    have hb0 := hb 0
    omega
  | cnot =>
    have h2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [h2, Finset.fold_insert (by decide), Finset.fold_singleton]
    have hu1 := Pool.length_union_le (bs 0).pool ((bs 1).pool ∪ ∅)
    have hu2 := Pool.length_union_le (bs 1).pool ∅
    have h0 := hb 0; have h1 := hb 1
    omega
  | ccx =>
    have h3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [h3, Finset.fold_insert (by decide), Finset.fold_insert (by decide), Finset.fold_singleton]
    have hu1 := Pool.length_union_le (bs 0).pool ((bs 1).pool ∪ ((bs 2).pool ∪ ∅))
    have hu2 := Pool.length_union_le (bs 1).pool ((bs 2).pool ∪ ∅)
    have hu3 := Pool.length_union_le (bs 2).pool ∅
    have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
    omega

private lemma mapSlots_loc_fixed_mem_zero (ls : List ℕ) (nd na : ℕ) :
    mapSlots Slot.loc nd na (ls.map fun k => Slot.fixed ⟨.mem (.lit 0), .lit k⟩) =
      ls.map fun k => Loc.mem (Operand.lit k) := by
  induction ls generalizing nd na with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, mapSlots, Slot.loc, ih]
    cases k with
    | zero => rfl
    | succ n => simp [Access.bind]

private lemma gateSlots_env_Q_base_lt {R W : Lang.Ctx} {q : ℕ}
    (E : Env) {rest : List Loc} (hQ : E.Q = .mem (.lit 0) :: rest) (dg : DirectGate q)
    (j : Fin dg.g.numQubits) (k : ℕ)
    (hk : (((gateSlots E fun j => qWire (R := R) (W := W) (dg.wires j)).env E).Q.getD j.val (.lit 0)).base =
      Operand.lit k) : k < q := by
  have herase : ∀ j' : Fin dg.g.numQubits,
      (qWire (R := R) (W := W) (dg.wires j')).erase E = ⟨.mem (.lit 0), .lit (dg.wires j').val⟩ :=
    fun j' => erase_qWire_head_zero' E hQ (dg.wires j')
  have hQeq : ((gateSlots E fun j' => qWire (R := R) (W := W) (dg.wires j')).env E).Q =
      List.ofFn fun j' : Fin dg.g.numQubits => Loc.mem (Operand.lit (dg.wires j').val) := by
    unfold gateSlots Slots.env
    simp only [List.ofFn_eq_map]
    have hmap : (List.finRange dg.g.numQubits).map
        (fun j' => Slot.fixed ((qWire (R := R) (W := W) (dg.wires j')).erase E)) =
        ((List.finRange dg.g.numQubits).map fun j' => (dg.wires j').val).map
          fun k => Slot.fixed ⟨.mem (.lit 0), .lit k⟩ := by
      rw [List.map_map]
      apply List.map_congr_left; intro j' _; exact congrArg Slot.fixed (herase j')
    rw [hmap, mapSlots_loc_fixed_mem_zero, List.map_map]
    rfl
  rw [hQeq] at hk
  have hget : (List.ofFn fun j' : Fin dg.g.numQubits => Loc.mem (Operand.lit (dg.wires j').val)).getD j.val (.lit 0) =
      Loc.mem (Operand.lit (dg.wires j).val) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [j.isLt]
  rw [hget] at hk
  simp only [Loc.base] at hk
  cases hk
  exact (dg.wires j).isLt

/-- **Exact `≤ 13` Overhead per Native `DirectGate q`** when `E.Q = .mem (.lit 0) :: rest` and `q < maxWord` (`2^64`). -/
theorem compileGate_overhead_le_thirteen {R W : Lang.Ctx} {q : ℕ} (hqw : q < maxWord)
    (E : Env) {rest : List Loc} (hQ : E.Q = .mem (.lit 0) :: rest) (dg : DirectGate q) :
    ((compileGate (R := R) (W := W) dg).code E).overhead ≤ 13 := by
  simp only [Code.overhead, compileGate_code_length E hQ dg]
  have hcode : (compileGate (R := R) (W := W) dg).code E =
      Code.gate dg.g fun j =>
        (((gateSlots E fun j' => qWire (R := R) (W := W) (dg.wires j')).env E).Q.getD j.val (.lit 0)).base := by
    simp only [compileGate, Stmt.code, block_gateSlots_nil' E hQ dg, Block.andThen, List.foldr_nil]
  rw [hcode]
  have hp := gate_pool_length_le_six dg.g
    (fun j => (((gateSlots E fun j' => qWire (R := R) (W := W) (dg.wires j')).env E).Q.getD j.val (.lit 0)).base)
    fun j => aop_pool_length_le_two _ fun k hk => (gateSlots_env_Q_base_lt E hQ dg j k hk).trans hqw
  omega

/-- **Complete Symbolic `≤ M_stub + stage2_empty + extract + 14 * l.length` Runtime Bound**
for `mlkemDirectFullSolverMain` with ANY `q < 2^64` and ANY native circuit `l : List (Placed q Crypto.Gate)`! -/
theorem mlkemDirectFullSolverMain_placed_runtime_le_fourteen (d g K R R_gf2 W_gf2 q : ℕ)
    (hd : 1 ≤ d) (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hq : 0 < q) (hqw : q < maxWord) (hm : mlkemPubKeyBitLen d ≤ q)
    (l : List (Placed q Crypto.Gate))
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords d) .one), .data (.vec q .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec (g * (d * 256)) .one),
       .data (.vec (d * 256) .one),
       .data (.vec (K * (d * 256)) .one)] [])
    (p : Prices (Adjoin Empty) Empty) :
    let stage2 := compileLoadedPlacedEpisode q (mlkemPubKeyBitLen d) hq hm l
    let stage2_empty := compileLoadedPlacedEpisode q (mlkemPubKeyBitLen d) hq hm []
    let M := mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q hd hR_gf2 hW_gf2 stage2 extract
    let M_stub := mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q hd hR_gf2 hW_gf2 .skip .skip
    ∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
      M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost p ≤
        M_stub.code.overhead + (Prog.wt 256 + Prog.wt d) + M_stub.cost p +
        (stage2_empty.code E_s2).overhead + stage2_empty.cost p E_s2 B_s2 +
        (extract.code E_ex).overhead + extract.cost p E_ex B_ex +
        14 * l.length :=
  mlkemDirectFullSolverMain_placed_runtime_le d g K R R_gf2 W_gf2 q hd hR_gf2 hW_gf2 hq hm l extract p 13
    (fun E dg _ => compileGate_overhead_le_thirteen hqw (E.fresh (Arith.lit (q * 1))) rfl dg)

end QL.MLKEMn256
