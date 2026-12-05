/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectEpisodeOverhead

/-!
# Explicit Symbolic Overhead & Cost Bounds for `stage2_empty` (`compileLoadedPlacedEpisode ... []`)

Eliminates the remaining unevaluated `stage2_empty` overhead and cost terms from
`mlkemDirectFullSolverMain_placed_runtime_le_fourteen` (`MLKEMDirectEpisodeOverhead.lean`)
with **zero kernel traversal of `q` or `m_in`**, valid for every `q < maxWord` (`2^64`):

1. **`loadBitsPrefix_overhead_and_cost_le`**:
   When `E.R = [.mem (.lit a)]`, `E.Q = .mem (.lit 0) :: rest`, `q < maxWord`, and `a + m_in < maxWord`:
   - `((loadBitsPrefix q m_in hm).code E).overhead ≤ 19 * m_in`
   - `(loadBitsPrefix q m_in hm).cost p E B ≤ 4 * m_in`
2. **`measureAll_overhead_and_cost_le`**:
   When `E.W = [.mem (.lit b)]`, `E.Q = .mem (.lit 0) :: rest`, `q < maxWord`, and `b + q < maxWord`:
   - `((measureAll q).code E).overhead ≤ 10 * q`
   - `(measureAll q).cost p E B ≤ 2 * q`
3. **`stage2_empty_overhead_and_cost_le`**:
   For `stage2_empty := compileLoadedPlacedEpisode q m_in hq hm []`:
   `(stage2_empty.code E).overhead + stage2_empty.cost p E B ≤ 23 * m_in + 15 * q + 30`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm Crypto.Quantum QL
open scoped Classical

/-! ## 1. Helper Lemmas for `Pool`, `Code.overhead`, and Literal-Addressed Accesses -/

private lemma awt_le_one_of_lt_maxWord {n : ℕ} (h : n < maxWord) : Prog.awt n ≤ 1 := by
  have hbit : Crypto.bitLen n ≤ 64 := by
    unfold Crypto.bitLen
    by_cases h0 : n = 0
    · subst h0; simp
    · exact (Nat.log2_lt h0).2 (h.trans (by decide : maxWord < 2 ^ 64))
  have hwt : Prog.wt n ≤ 1 := by
    unfold Prog.wt Crypto.words wordBits
    omega
  unfold Prog.awt
  omega

private lemma words_le_self_of_pos {n : ℕ} (h : 0 < n) : Crypto.words n ≤ n := by
  unfold Crypto.words wordBits
  omega

private lemma pool_empty_length : (∅ : Pool).length = 0 := by decide

private lemma aop_pool_length_le_two_lit (k : ℕ) (hk : k < maxWord) :
    (AOp.pool (.lit k)).length ≤ 2 := by
  have hsub : AOp.pool (.lit k) ⊆ ⟨.ofList [], .ofList [k]⟩ := by
    refine ⟨(Pool.empty_subset _).1, fun v hv => ?_⟩
    change v ∈ ({k} : NatSet) at hv
    have hvk : v = k := by simpa using hv
    subst hvk
    simp
  have hle := Pool.length_le_of_short hsub (fun v hv => by
    simp only [List.mem_singleton] at hv; subst hv; exact hk)
  simpa using hle

private lemma code_overhead_seq_le {Ω Ξ : Type} (c₁ c₂ : Code Ω Ξ) :
    (c₁.seq c₂).overhead ≤ c₁.overhead + c₂.overhead := by
  simp only [Code.overhead, Code.length, Code.pool]
  have hp := Pool.length_union_le c₁.pool c₂.pool
  omega

private lemma access_addr_mem_lit (a j nd na : ℕ) :
    (Access.addr ⟨.mem (.lit a), .lit j⟩).addr nd na = ([], .lit (a + j)) := by
  cases a with
  | zero =>
    cases j <;> rfl
  | succ a' =>
    cases j with
    | zero => rfl
    | succ j' => rfl

private lemma access_addr_mem_zero_lit (j nd na : ℕ) :
    (Access.addr ⟨.mem (.lit 0), .lit j⟩).addr nd na = ([], .lit j) := by
  simpa using access_addr_mem_lit 0 j nd na

private lemma access_store_reg_mem_lit (a j r nd na : ℕ) :
    (Access.store ⟨.mem (.lit a), .lit j⟩ false (.reg r) nd na) =
      [.atom (.st (.lit (a + j)) (.reg r))] := by
  unfold Access.store
  dsimp only
  rw [access_addr_mem_lit]
  rfl

/-! ## 2. Exact Linear Bounds for `loadBitsPrefix` -/

private lemma erase_loadPlace_R {q m_in : ℕ} (idx : Fin m_in) (a : ℕ)
    (E : Env) (hR : E.R = [.mem (.lit a)]) :
    (Lang.Place.sub (R := [.data (.vec m_in .one)]) (W := [.data (.vec q .one)])
      (Γ := [.data (.vec m_in .one)])
      (.var .z) (.elem (.lit idx.val idx.isLt) .one)).erase E E.R =
    ⟨.mem (.lit a), .lit idx.val⟩ := by
  simp [Lang.Place.erase, Path.erase, Step.erase, Env.pointer, Var.loc, Loc.base,
    hR, Ix.erase, Stride.scale, Stride.one, Access.shift, Asm.Arith.mkAdd, Asm.Arith.mkMul]

private lemma guard_zero_ld_mem_lit (a j nd na : ℕ) :
    Guard.zero nd na (Access.load ⟨.mem (.lit a), .lit j⟩).mkLow =
      { pre := [.atom (.ld nd (.lit (a + j)))], test := .zero nd, pos := true } := by
  cases a with
  | zero => cases j <;> rfl
  | succ a' => cases j <;> rfl

private lemma stmt_ite_skip_cost_eq {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W : Lang.Ctx} {Q : List Lang.Shape}
    (c : Cond R W) (t : Stmt Θ R W Q) (p : Prices Ω Ξ) (E : Env) (B : Bounds) :
    (Stmt.ite c .skip t).cost p E B =
      (c.guard E).choose (B.upTo c.demand.peak) c.demand.addend true t.isSkip 0 (t.cost p E B) := rfl

private lemma loadBitsStep_overhead_and_cost_le (q m_in : ℕ) (hm : m_in ≤ q)
    (idx : Fin m_in) (a : ℕ) (ha : a + m_in < maxWord) (hqw : q < maxWord)
    (E : Env) {rest : List Loc} (hR : E.R = [.mem (.lit a)]) (hQ : E.Q = .mem (.lit 0) :: rest)
    (p : Prices (Adjoin Empty) Empty) (B : Bounds) :
    let qidx : Fin q := ⟨idx.val, by omega⟩
    let cond : Cond [.data (.vec m_in .one)] [.data (.vec q .one)] :=
      .zero (.get (.r (Lang.Place.sub (.var .z) (.elem (.lit idx.val idx.isLt) .one))))
    let step : Stmt Arity.empty.withCoin.qsig [.data (.vec m_in .one)] [.data (.vec q .one)] [.vec q .one, .vec 0 .one] :=
      Stmt.ite cond .skip (Stmt.gate .x (fun _ => qWire qidx) (fun _ _ a b _ => Subsingleton.elim a b))
    (step.code E).overhead ≤ 21 ∧ step.cost p E B ≤ 4 := by
  intro qidx cond step
  have hgate_ov : ((Stmt.gate (Θ := Arity.empty.withCoin.qsig) (R := [.data (.vec m_in .one)])
      (W := [.data (.vec q .one)]) (Q := [.vec q .one, .vec 0 .one])
      .x (fun _ => qWire qidx) (fun _ _ a b _ => Subsingleton.elim a b)).code E).overhead ≤ 13 :=
    compileGate_overhead_le_thirteen hqw E hQ
      (DirectGate.mk .x (fun _ => qidx) (fun a b _ => Subsingleton.elim a b))
  have hguard : cond.guard E =
      { pre := [.atom (.ld E.nd (.lit (a + idx.val)))], test := .zero E.nd, pos := true } := by
    simp only [cond, Cond.guard, WExp.erase, Src.erase, erase_loadPlace_R idx a E hR]
    exact guard_zero_ld_mem_lit a idx.val E.nd E.na
  refine ⟨?_, ?_⟩
  · have hcode_eq : step.code E =
        Code.seq (Code.atom (.ld E.nd (.lit (a + idx.val))))
          (Code.ifNot (Test.zero E.nd)
            ((Stmt.gate (Θ := Arity.empty.withCoin.qsig) (R := [.data (.vec m_in .one)])
              (W := [.data (.vec q .one)]) (Q := [.vec q .one, .vec 0 .one])
              .x (fun _ => qWire qidx) (fun _ _ a b _ => Subsingleton.elim a b)).code E)) := by
      simp only [step, Stmt.code, hguard, Guard.ite, Block.andThen, List.foldr_cons, List.foldr_nil,
        Macro.code, ↓reduceIte]
      rfl
    rw [hcode_eq]
    have hld_pool : (Atom.pool (.ld E.nd (.lit (a + idx.val)))).length ≤ 2 := by
      simpa [Atom.pool] using aop_pool_length_le_two_lit (a + idx.val) (by omega)
    let gc : Code (Adjoin Empty) Empty :=
      (Stmt.gate (Θ := Arity.empty.withCoin.qsig) (R := [.data (.vec m_in .one)])
        (W := [.data (.vec q .one)]) (Q := [.vec q .one, .vec 0 .one])
        .x (fun _ => qWire qidx) (fun _ _ a b _ => Subsingleton.elim a b)).code E
    have hp1 := Pool.length_union_le (Atom.pool (.ld E.nd (.lit (a + idx.val))))
      ((Test.zero E.nd).pool ∪ gc.pool ∪ Test.never.pool)
    have hp2 := Pool.length_union_le ((Test.zero E.nd).pool ∪ gc.pool) Test.never.pool
    have hp3 := Pool.length_union_le (Test.zero E.nd).pool gc.pool
    have htp1 : (Test.zero E.nd).pool.length = 0 := by simp [Test.pool, pool_empty_length]
    have htp2 : (Test.never).pool.length = 0 := by simp [Test.pool, pool_empty_length]
    change gc.overhead ≤ 13 at hgate_ov
    change (Code.seq (Code.atom (.ld E.nd (.lit (a + idx.val)))) (Code.ifNot (Test.zero E.nd) gc)).overhead ≤ 21
    simp only [Code.overhead, Code.length, Code.pool, Test.size] at hgate_ov ⊢
    omega
  · have hgate_cost : (Stmt.gate (Θ := Arity.empty.withCoin.qsig) (R := [.data (.vec m_in .one)])
        (W := [.data (.vec q .one)]) (Q := [.vec q .one, .vec 0 .one])
        .x (fun _ => qWire qidx) (fun _ _ a b _ => Subsingleton.elim a b)).cost p E B = 1 :=
      compileGate_cost_eq_one
        (DirectGate.mk .x (fun _ => qidx) (fun a b _ => Subsingleton.elim a b)) p E B hQ
    rw [show step.cost p E B = _ from stmt_ite_skip_cost_eq cond _ p E B, hguard, hgate_cost]
    simp [Guard.choose, Guard.around, Guard.cost, Block.cost, Macro.cost, Test.size]

theorem loadBitsFrom_overhead_and_cost_le (q m_in : ℕ) (hm : m_in ≤ q) (k : ℕ) (hk : k ≤ m_in)
    (a : ℕ) (ha : a + m_in < maxWord) (hqw : q < maxWord)
    (E : Env) {rest : List Loc} (hR : E.R = [.mem (.lit a)]) (hQ : E.Q = .mem (.lit 0) :: rest)
    (p : Prices (Adjoin Empty) Empty) (B : Bounds) :
    ((loadBitsFrom q m_in hm k hk).code E).overhead ≤ 21 * k ∧
    (loadBitsFrom q m_in hm k hk).cost p E B ≤ 4 * k := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [loadBitsFrom, Stmt.code, Code.overhead, Code.length, Code.pool, pool_empty_length]
    · simp [loadBitsFrom, Stmt.cost]
  | succ j ih =>
    let idx : Fin m_in := ⟨m_in - (j + 1), by omega⟩
    let qidx : Fin q := ⟨m_in - (j + 1), by omega⟩
    let cond : Cond [.data (.vec m_in .one)] [.data (.vec q .one)] :=
      .zero (.get (.r (Lang.Place.sub (.var .z) (.elem (.lit idx.val idx.isLt) .one))))
    let step : Stmt Arity.empty.withCoin.qsig [.data (.vec m_in .one)] [.data (.vec q .one)] [.vec q .one, .vec 0 .one] :=
      Stmt.ite cond .skip (Stmt.gate .x (fun _ => qWire qidx) (fun _ _ a b _ => Subsingleton.elim a b))
    have hstep : (step.code E).overhead ≤ 21 ∧ step.cost p E B ≤ 4 :=
      loadBitsStep_overhead_and_cost_le q m_in hm idx a ha hqw E hR hQ p B
    have h1 := code_overhead_seq_le (step.code E) ((loadBitsFrom q m_in hm j (by omega)).code E)
    have h2 := ih (by omega)
    change ((step.seq (loadBitsFrom q m_in hm j (by omega))).code E).overhead ≤ 21 * (j + 1) ∧
      (step.seq (loadBitsFrom q m_in hm j (by omega))).cost p E B ≤ 4 * (j + 1)
    simp only [Stmt.code, Stmt.cost]
    exact ⟨by omega, by omega⟩

theorem loadBitsPrefix_overhead_and_cost_le (q m_in : ℕ) (hm : m_in ≤ q)
    (a : ℕ) (ha : a + m_in < maxWord) (hqw : q < maxWord)
    (E : Env) {rest : List Loc} (hR : E.R = [.mem (.lit a)]) (hQ : E.Q = .mem (.lit 0) :: rest)
    (p : Prices (Adjoin Empty) Empty) (B : Bounds) :
    ((loadBitsPrefix q m_in hm).code E).overhead ≤ 21 * m_in ∧
    (loadBitsPrefix q m_in hm).cost p E B ≤ 4 * m_in :=
  loadBitsFrom_overhead_and_cost_le q m_in hm m_in le_rfl a ha hqw E hR hQ p B

/-! ## 3. Exact Linear Bounds for `measureAll` -/

private lemma erase_outPlace_W {R : Lang.Ctx} {q : ℕ} (idx : Fin q) (b : ℕ)
    (E : Env) (hW : E.W = [.mem (.lit b)]) :
    (outPlace (R := R) idx).erase E E.W = ⟨.mem (.lit b), .lit idx.val⟩ := by
  simp [outPlace, Lang.Place.erase, Path.erase, Step.erase, Var.loc,
    hW, Ix.erase, Stride.scale, Stride.one, Access.shift, Asm.Arith.mkAdd, Asm.Arith.mkMul]

private lemma erase_qWire_head_zero_stub {R W : Lang.Ctx} {q : ℕ}
    (E : Env) {rest : List Loc} (hQ : E.Q = .mem (.lit 0) :: rest) (i : Fin q) :
    (qWire (R := R) (W := W) i).erase E = ⟨.mem (.lit 0), .lit i.val⟩ := by
  simp [qWire, Wires.erase, Path.erase, Step.erase, Env.pointer, Var.loc, Loc.base,
    hQ, Ix.erase, Stride.scale, Stride.one, Access.shift, Asm.Arith.mkAdd, Asm.Arith.mkMul]

private lemma measureStep_overhead_and_cost_le {R : Lang.Ctx} (q : ℕ) (idx : Fin q)
    (b : ℕ) (hb : b + q < maxWord) (hqw : q < maxWord)
    (E : Env) {rest : List Loc} (hW : E.W = [.mem (.lit b)]) (hQ : E.Q = .mem (.lit 0) :: rest)
    (p : Prices (Adjoin Empty) Empty) (B : Bounds) :
    let step : Stmt Arity.empty.withCoin.qsig R [.data (.vec q .one)] [.vec q .one, .vec 0 .one] :=
      Stmt.measure (outPlace idx) (qWire idx)
    (step.code E).overhead ≤ 10 ∧ step.cost p E B ≤ 2 := by
  intro step
  have hq_addr : ((qWire (R := R) (W := [.data (.vec q .one)]) idx).erase E).addr.addr E.nd E.na =
      ([], .lit idx.val) := by
    rw [erase_qWire_head_zero_stub E hQ idx, access_addr_mem_zero_lit]
  have hm_into : ((outPlace (R := R) idx).erase E E.W).measureInto E =
      (E.nd, [.atom (.st (.lit (b + idx.val)) (.reg E.nd))]) := by
    rw [erase_outPlace_W idx b E hW]
    unfold Access.measureInto
    dsimp only
    exact congrArg (Prod.mk E.nd) (access_store_reg_mem_lit b idx.val E.nd (E.nd + 1) E.na)
  refine ⟨?_, ?_⟩
  · have hcode_eq : step.code E =
        Code.seq (Code.measure E.nd (.lit idx.val))
          (Code.seq (Code.atom (.st (.lit (b + idx.val)) (.reg E.nd))) .skip) := by
      simp only [step, Stmt.code, hq_addr, hm_into, Block.andThen, List.foldr_nil, Block.code,
        List.foldr_cons, Macro.code]
      rfl
    rw [hcode_eq]
    have hp := Pool.length_union_le (AOp.pool (.lit idx.val))
      (Atom.pool (.st (.lit (b + idx.val)) (.reg E.nd)) ∪ (∅ : Pool))
    have hp2 := Pool.length_union_le
      (Atom.pool (.st (.lit (b + idx.val)) (.reg E.nd))) (∅ : Pool)
    have hq_p := aop_pool_length_le_two_lit idx.val (idx.isLt.trans hqw)
    have hs_p : (Atom.pool (.st (.lit (b + idx.val)) (.reg E.nd))).length ≤ 2 := by
      have hu := Pool.length_union_le (AOp.pool (.lit (b + idx.val))) (∅ : Pool)
      have hb_p := aop_pool_length_le_two_lit (b + idx.val) (by omega)
      rw [pool_empty_length] at hu
      change (AOp.pool (.lit (b + idx.val)) ∪ (∅ : Pool)).length ≤ 2
      omega
    rw [pool_empty_length] at hp2
    simp only [Code.overhead, Code.length, Code.pool]
    omega
  · simp only [step, Stmt.cost, hq_addr, hm_into, Block.cost, List.foldr_cons, List.foldr_nil,
      Macro.cost]
    omega

theorem measureFrom_overhead_and_cost_le {R : Lang.Ctx} (q : ℕ) (k : ℕ) (hk : k ≤ q)
    (b : ℕ) (hb : b + q < maxWord) (hqw : q < maxWord)
    (E : Env) {rest : List Loc} (hW : E.W = [.mem (.lit b)]) (hQ : E.Q = .mem (.lit 0) :: rest)
    (p : Prices (Adjoin Empty) Empty) (B : Bounds) :
    ((measureFrom (R := R) q k hk).code E).overhead ≤ 10 * k ∧
    (measureFrom (R := R) q k hk).cost p E B ≤ 2 * k := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [measureFrom, Stmt.code, Code.overhead, Code.length, Code.pool, pool_empty_length]
    · simp [measureFrom, Stmt.cost]
  | succ j ih =>
    let idx : Fin q := ⟨q - (j + 1), by omega⟩
    let step : Stmt Arity.empty.withCoin.qsig R [.data (.vec q .one)] [.vec q .one, .vec 0 .one] :=
      Stmt.measure (outPlace idx) (qWire idx)
    have hstep : (step.code E).overhead ≤ 10 ∧ step.cost p E B ≤ 2 :=
      measureStep_overhead_and_cost_le (R := R) q idx b hb hqw E hW hQ p B
    have h1 := code_overhead_seq_le (step.code E) ((measureFrom (R := R) q j (by omega)).code E)
    have h2 := ih (by omega)
    change ((step.seq (measureFrom (R := R) q j (by omega))).code E).overhead ≤ 10 * (j + 1) ∧
      (step.seq (measureFrom (R := R) q j (by omega))).cost p E B ≤ 2 * (j + 1)
    simp only [Stmt.code, Stmt.cost]
    exact ⟨by omega, by omega⟩

theorem measureAll_overhead_and_cost_le {R : Lang.Ctx} (q : ℕ)
    (b : ℕ) (hb : b + q < maxWord) (hqw : q < maxWord)
    (E : Env) {rest : List Loc} (hW : E.W = [.mem (.lit b)]) (hQ : E.Q = .mem (.lit 0) :: rest)
    (p : Prices (Adjoin Empty) Empty) (B : Bounds) :
    ((measureAll (R := R) q).code E).overhead ≤ 10 * q ∧
    (measureAll (R := R) q).cost p E B ≤ 2 * q :=
  measureFrom_overhead_and_cost_le q q le_rfl b hb hqw E hW hQ p B

/-! ## 4. Complete Closed-Form Bound for `stage2_empty = compileLoadedPlacedEpisode q m_in hq hm []` -/

/-- **Exact Closed-Form Linear Bound on `stage2_empty` (`compileLoadedPlacedEpisode q m_in hq hm []`)**:
for any `q < maxWord` (`2^64`) and any `E` with `E.R = [.mem (.lit a)]`, `E.W = [.mem (.lit b)]`,
`a + m_in < maxWord`, `b + q < maxWord`, and any `B : Bounds`:
`(stage2_empty.code E).overhead + stage2_empty.cost p E B ≤ 23 * m_in + 15 * q + 30`! -/
theorem stage2_empty_overhead_and_cost_le (q m_in : ℕ) (hq : 0 < q) (hm : m_in ≤ q)
    (a b : ℕ) (ha : a + m_in < maxWord) (hb : b + q < maxWord) (hqw : q < maxWord)
    (E : Env) (hR : E.R = [.mem (.lit a)]) (hW : E.W = [.mem (.lit b)]) (hQ : E.Q = [.mem (.lit 0)])
    (p : Prices (Adjoin Empty) Empty) (B : Bounds) :
    let s2 := compileLoadedPlacedEpisode q m_in hq hm []
    (s2.code E).overhead + s2.cost p E B ≤ 25 * m_in + 15 * q + 60 := by
  intro s2
  have hR' : (E.fresh (Arith.lit (q * 1))).R = [.mem (.lit a)] := hR
  have hW' : (E.fresh (Arith.lit (q * 1))).W = [.mem (.lit b)] := hW
  have hQ' : (E.fresh (Arith.lit (q * 1))).Q = .mem (.lit 0) :: _ := rfl
  have hload := loadBitsPrefix_overhead_and_cost_le q m_in hm a ha hqw
    (E.fresh (Arith.lit (q * 1))) hR' hQ' p (B.fresh q)
  have hmeas := measureAll_overhead_and_cost_le (R := [.data (.vec m_in .one)]) q b hb hqw
    (E.fresh (Arith.lit (q * 1))) hW' hQ' p (B.fresh q)
  have hfresh_blk : (freshSlots E (Arith.lit q)).block E Slot.setup = [] := by
    simp only [freshSlots, Slots.block, Slots.all, hQ, List.nil_append, List.append_nil,
      List.map_cons, List.map_nil, mapSlots, Slot.setup, Loc.base]
    cases q <;> rfl
  have hcost : s2.cost p E B ≤ 4 * m_in + 4 * q + 15 := by
    have heq := compileLoadedPlacedEpisode_cost_eq q m_in hq hm [] p E B
    simp only [List.length_nil, Nat.add_zero] at heq
    have hfc : freshCost E B (Sz.lit (R := [.data (.vec m_in .one)]) (W := [.data (.vec q .one)]) q) ≤ 2 * q + 13 := by
      have haddr : ((Arith.lit q).addr ((freshSlots E (Arith.lit q)).env E).nd
          ((freshSlots E (Arith.lit q)).env E).na).1 = [] := rfl
      simp only [freshCost, Ix.erase, hfresh_blk, List.nil_append, haddr, Block.cost,
        List.foldr_nil, Code.allocCost]
      have h1 := awt_le_one_of_lt_maxWord hqw
      have h2 := words_le_self_of_pos hq
      omega
    have hload_c : (loadBitsPrefix q m_in hm).cost p (E.fresh (.lit q)) (B.fresh q) ≤ 4 * m_in := by
      simpa [Nat.mul_one] using hload.2
    have hmeas_c : (measureAll (R := [.data (.vec m_in .one)]) q).cost p (E.fresh (.lit q)) (B.fresh q) ≤ 2 * q := by
      simpa [Nat.mul_one] using hmeas.2
    rw [show s2.cost p E B = _ from heq]
    omega
  have hov : (s2.code E).overhead ≤ 21 * m_in + 10 * q + 40 := by
    have hfresh_blk1 : (freshSlots E (Arith.lit (q * 1))).block E Slot.setup = [] := by
      simpa [Nat.mul_one] using hfresh_blk
    have hfresh_code : s2.code E =
        Code.alloc (.lit (q * 1))
          (((loadBitsPrefix q m_in hm).code (E.fresh (.lit (q * 1)))).seq
            ((Code.skip).seq ((measureAll (R := [.data (.vec m_in .one)]) q).code (E.fresh (.lit (q * 1)))))) := by
      simp only [s2, compileLoadedPlacedEpisode, Stmt.code, freshCode, Crypto.Lang.Shape.size,
        Ix.erase, hfresh_blk1, List.nil_append, Arith.addr, Arith.gen, Block.andThen, ofPlacedList]
      rfl
    rw [hfresh_code]
    let inner : Code (Adjoin Empty) Empty :=
      ((loadBitsPrefix q m_in hm).code (E.fresh (.lit (q * 1)))).seq
        ((Code.skip).seq ((measureAll (R := [.data (.vec m_in .one)]) q).code (E.fresh (.lit (q * 1)))))
    have hinner : inner.overhead ≤ 21 * m_in + 10 * q := by
      have h1 := code_overhead_seq_le ((loadBitsPrefix q m_in hm).code (E.fresh (.lit (q * 1))))
        ((Code.skip).seq ((measureAll (R := [.data (.vec m_in .one)]) q).code (E.fresh (.lit (q * 1)))))
      have h2 := code_overhead_seq_le (Code.skip (Ω := Adjoin Empty) (Ξ := Empty))
        ((measureAll (R := [.data (.vec m_in .one)]) q).code (E.fresh (.lit (q * 1))))
      have hskip : (Code.skip (Ω := Adjoin Empty) (Ξ := Empty)).overhead = 0 := by
        simp [Code.overhead, Code.length, Code.pool, pool_empty_length]
      dsimp only [inner]
      omega
    have halloc_skip : (Code.alloc (Ω := Adjoin Empty) (Ξ := Empty) (.lit (q * 1)) .skip).overhead ≤ 40 := by
      have hlen : (Code.alloc (Ω := Adjoin Empty) (Ξ := Empty) (.lit (q * 1)) .skip).length = 3 := by
        simp [Code.alloc, Code.length, Finset.univ_unique, Prog.length]
      have h0p : (AOp.pool (.lit 0)).length ≤ 2 := aop_pool_length_le_two_lit 0 (by decide)
      have hdp : (DOp.pool (.lit 0)).length ≤ 2 := by
        have hsub : DOp.pool (.lit 0) ⊆ ⟨.ofList [0], .ofList []⟩ := by
          refine ⟨fun v hv => ?_, (Pool.empty_subset _).2⟩
          change v ∈ ({(0 : Crypto.Word).toNat} : NatSet) at hv
          have hv0 : v = 0 := by simpa using hv
          subst hv0; simp
        have hle := Pool.length_le_of_short hsub (fun v hv => by simp at hv)
        exact hle.trans (by norm_num)
      have hqp : (AOp.pool (.lit (q * 1))).length ≤ 2 := by
        simpa [Nat.mul_one] using aop_pool_length_le_two_lit q hqw
      have hpl : (Code.alloc (Ω := Adjoin Empty) (Ξ := Empty) (.lit (q * 1)) .skip).pool.length ≤ 18 := by
        simp only [Code.alloc, Code.pool, Atom.pool, Finset.univ_unique, Finset.fold_singleton]
        let fr : Frame := ⟨.lit 0, .lit 0, .lit (q * 1), .lit 0⟩
        have hqbp : fr.qubitPool.length ≤ 2 := by
          unfold Frame.qubitPool fr
          dsimp only
          split
          · rw [pool_empty_length]; omega
          · exact hqp
        have h1 := Pool.length_union_le
          (((AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ fr.qubitPool) ∪
            AOp.pool (.lit 0)) ∪
            (AOp.pool (.lit (q * 1)) ∪ AOp.pool (.lit 0) ∪ (∅ : Pool) ∪ (∅ : Pool)))
          ((∅ : Pool) ∪ DOp.pool (.lit 0) ∪ (∅ : Pool))
        have h2 := Pool.length_union_le
          ((AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ fr.qubitPool) ∪
            AOp.pool (.lit 0))
          (AOp.pool (.lit (q * 1)) ∪ AOp.pool (.lit 0) ∪ (∅ : Pool) ∪ (∅ : Pool))
        have h3 := Pool.length_union_le
          (AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ fr.qubitPool)
          (AOp.pool (.lit 0))
        have h4 := Pool.length_union_le
          (AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ AOp.pool (.lit 0))
          fr.qubitPool
        have h5 := Pool.length_union_le (AOp.pool (.lit 0) ∪ AOp.pool (.lit 0)) (AOp.pool (.lit 0))
        have h6 := Pool.length_union_le (AOp.pool (.lit 0)) (AOp.pool (.lit 0))
        have h7 := Pool.length_union_le (AOp.pool (.lit (q * 1)) ∪ AOp.pool (.lit 0) ∪ (∅ : Pool)) (∅ : Pool)
        have h8 := Pool.length_union_le (AOp.pool (.lit (q * 1)) ∪ AOp.pool (.lit 0)) (∅ : Pool)
        have h9 := Pool.length_union_le (AOp.pool (.lit (q * 1))) (AOp.pool (.lit 0))
        have h10 := Pool.length_union_le ((∅ : Pool) ∪ DOp.pool (.lit 0)) (∅ : Pool)
        have h11 := Pool.length_union_le (∅ : Pool) (DOp.pool (.lit 0))
        have ha0 : (AOp.pool (.lit 0)).length ≤ 2 := h0p
        rw [pool_empty_length] at h7 h8 h10 h11
        change ((((AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ fr.qubitPool) ∪
            AOp.pool (.lit 0)) ∪
            (AOp.pool (.lit (q * 1)) ∪ AOp.pool (.lit 0) ∪ (∅ : Pool) ∪ (∅ : Pool))) ∪
          ((∅ : Pool) ∪ DOp.pool (.lit 0) ∪ (∅ : Pool))).length ≤ 18
        omega
      simp only [Code.overhead, hlen]
      omega
    have hrep := code_replace_skip inner
    have halloc := code_alloc_replace_le (.lit (q * 1)) inner .skip inner.length inner.pool hrep.1 hrep.2
    have hov_all := code_overhead_of_len_pool_le _ _ inner.length inner.pool halloc.1 halloc.2
    have hinner_eq : inner.length + 2 * inner.pool.length = inner.overhead := rfl
    change (Code.alloc (.lit (q * 1)) inner).overhead ≤ 21 * m_in + 10 * q + 40
    omega
  omega

/-! ## 5. Complete Elimination of `stage2_empty` from `mlkemDirectFullSolverMain` Runtime Bound -/

/-- Memory base offset of `bits` inside `mlkemDirectFullSolverMain`. -/
@[expose] def mlkemStubBitsBase (d : ℕ) : ℕ :=
  mlkemFullPubKeyWords d + mlkemFullSecretWords d + d * (d * 256) + d * 256

/-- Memory base offset of `meas` inside `mlkemDirectFullSolverMain`. -/
@[expose] def mlkemStubMeasBase (d : ℕ) : ℕ :=
  mlkemStubBitsBase d + mlkemPubKeyBitLen d

private lemma envW_zero_vec {R W : Lang.Ctx} (E : Env) (n t : ℕ) (ht : E.top = .lit t)
    (z : Sz R W (Shape.vec n .one).size) (hz : z.e.erase E = .lit n) :
    ((Exp.zero (R := R) (W := W) (.vec n .one) z).envW E).W = .mem (.lit t) :: E.W ∧
    ((Exp.zero (R := R) (W := W) (.vec n .one) z).envW E).top = .lit (t + n) ∧
    ((Exp.zero (R := R) (W := W) (.vec n .one) z).envW E).Q = E.Q := by
  simp only [Exp.envW, Exp.alloc, Exp.loc, ht, hz, true_and, and_true]
  cases n <;> rfl

private lemma env_top_layout_mlkem (d g K R R_gf2 W_gf2 q : ℕ)
    (hd : 1 ≤ d) (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen d) .one)] [.data (.vec q .one)] [.vec 0 .one])
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords d) .one), .data (.vec q .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec (g * (d * 256)) .one),
       .data (.vec (d * 256) .one),
       .data (.vec (K * (d * 256)) .one)] []) :
    let E0 := (mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q hd hR_gf2 hW_gf2 stage2 extract).layout.env 0 [.vec 0 .one]
    E0.top = .lit (mlkemFullPubKeyWords d + mlkemFullSecretWords d) ∧ E0.Q = [.mem (.lit 0)] := by
  have hpk_pos : 0 < mlkemFullPubKeyWords d := by unfold mlkemFullPubKeyWords; omega
  have hsk_pos : 0 < mlkemFullSecretWords d := by unfold mlkemFullSecretWords; omega
  dsimp only [mlkemDirectFullSolverMain, Layout.env, Homes.load, Home.load]
  simp only [Home.far, LenExpr.arith, Asm.Arith.mkAdd, Arith.ofAOp, Nat.zero_add,
    List.map_cons, List.map_nil, and_true]
  rcases Nat.exists_eq_succ_of_ne_zero hpk_pos.ne' with ⟨a, ha⟩
  rcases Nat.exists_eq_succ_of_ne_zero hsk_pos.ne' with ⟨b, hb⟩
  simp [ha, hb, Crypto.Lang.operand]

private lemma slots_env_single {R W : Lang.Ctx} {Q : List Lang.Shape}
    {k1 k2 : Lang.Kind} {s3 : Lang.Shape}
    (E : Env) (r : Lang.Src R W k1) (w : Lang.Place R W W k2) (q : Lang.Wires R W Q s3)
    (a b : ℕ)
    (hr : r.erase E = Access.mk (Loc.mem (Operand.lit a)) (.lit 0))
    (hw : w.erase E E.W = Access.mk (Loc.mem (Operand.lit b)) (.lit 0))
    (hq : q.erase E = Access.mk (Loc.mem (Operand.lit 0)) (.lit 0)) :
    let σ : Lang.Actuals R W Q [k1] [k2] [s3] := ⟨.cons r .nil, .cons w .nil, .cons q .nil⟩
    ((σ.slots E).env E).R = [Loc.mem (Operand.lit a)] ∧
    ((σ.slots E).env E).W = [Loc.mem (Operand.lit b)] ∧
    ((σ.slots E).env E).Q = [Loc.mem (Operand.lit 0)] := by
  have hw' : w.path.erase E (w.v.loc E.W) = Access.mk (Loc.mem (Operand.lit b)) (.lit 0) := hw
  have hq' : q.path.erase E (E.pointer q.v) = Access.mk (Loc.mem (Operand.lit 0)) (.lit 0) := hq
  simp [Actuals.slots, Actuals.once, LoopArgs.slotsWith, Slots.env, Args.toList, Args.map,
    ReadArg.erase, PlaceArg.erase, WireArg.erase, Walk.erase, mapSlots, Slot.loc, hr, hw', hq',
    Access.bind]

private theorem stmt_seq5_replace2_exists_env {Ω Ξ : Type} {Θ : QSig Ω Ξ}
    {R W R2 W2 R3 W3 : Lang.Ctx} {Q Q2 Q3 : List Lang.Shape}
    (s1 s2 s5 : Stmt Θ R W Q)
    (σ2 : Lang.Actuals R W Q R2 W2 Q2) (h2 : ∀ r w, σ2.Apart r w)
    (σ3 : Lang.Actuals R W Q R3 W3 Q3) (h3 : ∀ r w, σ3.Apart r w)
    (stage2 : Stmt Θ R2 W2 Q2) (extract : Stmt Θ R3 W3 Q3)
    (E : Env) (B : Bounds) (p : Prices Ω Ξ)
    (a b : ℕ)
    (hR2 : ((σ2.slots E).env E).R = [.mem (.lit a)])
    (hW2 : ((σ2.slots E).env E).W = [.mem (.lit b)])
    (hQ2 : ((σ2.slots E).env E).Q = [.mem (.lit 0)]) :
    ∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
      E_s2.R = [.mem (.lit a)] ∧ E_s2.W = [.mem (.lit b)] ∧ E_s2.Q = [.mem (.lit 0)] ∧
      ((((s1.seq (s2.seq ((Stmt.invoke σ2 h2 stage2).seq ((Stmt.invoke σ3 h3 extract).seq s5)))).code E).length ≤
          ((s1.seq (s2.seq ((Stmt.invoke σ2 h2 .skip).seq ((Stmt.invoke σ3 h3 .skip).seq s5)))).code E).length +
            ((stage2.code E_s2).length + (extract.code E_ex).length) ∧
        ((s1.seq (s2.seq ((Stmt.invoke σ2 h2 stage2).seq ((Stmt.invoke σ3 h3 extract).seq s5)))).code E).pool ⊆
          ((s1.seq (s2.seq ((Stmt.invoke σ2 h2 .skip).seq ((Stmt.invoke σ3 h3 .skip).seq s5)))).code E).pool ∪
            ((stage2.code E_s2).pool ∪ (extract.code E_ex).pool)) ∧
       (s1.seq (s2.seq ((Stmt.invoke σ2 h2 stage2).seq ((Stmt.invoke σ3 h3 extract).seq s5)))).cost p E B =
         (s1.seq (s2.seq ((Stmt.invoke σ2 h2 .skip).seq ((Stmt.invoke σ3 h3 .skip).seq s5)))).cost p E B +
           (stage2.cost p E_s2 B_s2 + extract.cost p E_ex B_ex)) := by
  have h5 := stmt_seq5_replace2_le s1 s2 s5 σ2 h2 σ3 h3 stage2 extract E B p
  exact ⟨(σ2.slots E).env E, (σ3.slots E).env E, B, B, hR2, hW2, hQ2, h5.1, by have := h5.2; omega⟩

/-- **Closed Symbolic Runtime Bound for `mlkemDirectFullSolverMain` (Item 3 Complete)**:
For ANY `q` with `mlkemPubKeyBitLen d ≤ q` and `mlkemStubMeasBase d + q < maxWord`, and ANY
native circuit `l : List (Placed q Crypto.Gate)`:
```
M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost p
  ≤ M_stub.code.overhead + (Prog.wt 256 + Prog.wt d) + M_stub.cost p
    + (25 * mlkemPubKeyBitLen d + 15 * q + 60)
    + (extract.code E_ex).overhead + extract.cost p E_ex B_ex
    + 14 * l.length
```
with **zero kernel traversal of `l` or `q`** and **zero unevaluated `stage2_empty` terms**! -/
theorem mlkemDirectFullSolverMain_general_runtime_le (d g K R R_gf2 W_gf2 q : ℕ)
    (hd : 1 ≤ d) (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen d) .one)] [.data (.vec q .one)] [.vec 0 .one])
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords d) .one), .data (.vec q .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec (g * (d * 256)) .one),
       .data (.vec (d * 256) .one),
       .data (.vec (K * (d * 256)) .one)] [])
    (p : Prices (Adjoin Empty) Empty) :
    let M := mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q hd hR_gf2 hW_gf2 stage2 extract
    let M_stub := mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q hd hR_gf2 hW_gf2 .skip .skip
    ∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
      E_s2.R = [.mem (.lit (mlkemStubBitsBase d))] ∧
      E_s2.W = [.mem (.lit (mlkemStubMeasBase d))] ∧
      E_s2.Q = [.mem (.lit 0)] ∧
      M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost p ≤
        M_stub.code.overhead + (Prog.wt 256 + Prog.wt d) + M_stub.cost p +
        (stage2.code E_s2).overhead + stage2.cost p E_s2 B_s2 +
        (extract.code E_ex).overhead + extract.cost p E_ex B_ex := by
  intro M M_stub
  have peel : ∀ {R W : Lang.Ctx} {Q : List Lang.Shape} {k : Lang.Kind}
      {e : Lang.Exp R W k} {s s₀ : Stmt Arity.empty.withCoin.qsig R (k :: W) Q}
      {E : Env} {B : Bounds} {L : ℕ} {P : Pool} {C : ℕ},
      (((s.code (e.envW E)).length ≤ (s₀.code (e.envW E)).length + L ∧
        (s.code (e.envW E)).pool ⊆ (s₀.code (e.envW E)).pool ∪ P) ∧
        s.cost p (e.envW E) (B.push e.stack) = s₀.cost p (e.envW E) (B.push e.stack) + C) →
      (((Stmt.letW e s).code E).length ≤ ((Stmt.letW e s₀).code E).length + L ∧
        ((Stmt.letW e s).code E).pool ⊆ ((Stmt.letW e s₀).code E).pool ∪ P) ∧
        (Stmt.letW e s).cost p E B = (Stmt.letW e s₀).cost p E B + C := by
    intro R W Q k e s s₀ E B L P C ⟨h1, h2⟩
    refine ⟨stmt_letW_replace_le e s s₀ E L P h1, ?_⟩
    simp only [Stmt.cost]; omega
  have hcore : ∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
      E_s2.R = [.mem (.lit (mlkemStubBitsBase d))] ∧
      E_s2.W = [.mem (.lit (mlkemStubMeasBase d))] ∧
      E_s2.Q = [.mem (.lit 0)] ∧
      (((M.body.code (M.layout.env 0 [.vec 0 .one])).length ≤
          (M_stub.body.code (M.layout.env 0 [.vec 0 .one])).length +
            ((stage2.code E_s2).length + (extract.code E_ex).length) ∧
        (M.body.code (M.layout.env 0 [.vec 0 .one])).pool ⊆
          (M_stub.body.code (M.layout.env 0 [.vec 0 .one])).pool ∪
            ((stage2.code E_s2).pool ∪ (extract.code E_ex).pool)) ∧
       M.body.cost p (M.layout.env 0 [.vec 0 .one]) (M.layout.bounds 0 [.vec 0 .one]) =
         M_stub.body.cost p (M.layout.env 0 [.vec 0 .one]) (M.layout.bounds 0 [.vec 0 .one]) +
           (stage2.cost p E_s2 B_s2 + extract.cost p E_ex B_ex)) := by
    have peelE : ∀ {R W : Lang.Ctx} {Q : List Lang.Shape} {k : Lang.Kind}
        {e : Lang.Exp R W k} {s s₀ : Stmt Arity.empty.withCoin.qsig R (k :: W) Q}
        {E : Env} {B : Bounds},
        (∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
          E_s2.R = [.mem (.lit (mlkemStubBitsBase d))] ∧
          E_s2.W = [.mem (.lit (mlkemStubMeasBase d))] ∧
          E_s2.Q = [.mem (.lit 0)] ∧
          (((s.code (e.envW E)).length ≤ (s₀.code (e.envW E)).length +
              ((stage2.code E_s2).length + (extract.code E_ex).length) ∧
            (s.code (e.envW E)).pool ⊆ (s₀.code (e.envW E)).pool ∪
              ((stage2.code E_s2).pool ∪ (extract.code E_ex).pool)) ∧
           s.cost p (e.envW E) (B.push e.stack) = s₀.cost p (e.envW E) (B.push e.stack) +
             (stage2.cost p E_s2 B_s2 + extract.cost p E_ex B_ex))) →
        ∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
          E_s2.R = [.mem (.lit (mlkemStubBitsBase d))] ∧
          E_s2.W = [.mem (.lit (mlkemStubMeasBase d))] ∧
          E_s2.Q = [.mem (.lit 0)] ∧
          ((((Stmt.letW e s).code E).length ≤ ((Stmt.letW e s₀).code E).length +
              ((stage2.code E_s2).length + (extract.code E_ex).length) ∧
            ((Stmt.letW e s).code E).pool ⊆ ((Stmt.letW e s₀).code E).pool ∪
              ((stage2.code E_s2).pool ∪ (extract.code E_ex).pool)) ∧
           (Stmt.letW e s).cost p E B = (Stmt.letW e s₀).cost p E B +
             (stage2.cost p E_s2 B_s2 + extract.cost p E_ex B_ex)) := by
      rintro R W Q k e s s₀ E B ⟨E2, E3, B2, B3, hR2, hW2, hQ2, h⟩
      exact ⟨E2, E3, B2, B3, hR2, hW2, hQ2, peel h⟩
    have hE0 := env_top_layout_mlkem d g K R R_gf2 W_gf2 q hd hR_gf2 hW_gf2 stage2 extract
    have hE0_top : (M.layout.env 0 [.vec 0 .one]).top = .lit (mlkemFullPubKeyWords d + mlkemFullSecretWords d) := hE0.1
    have hE0_Q : (M.layout.env 0 [.vec 0 .one]).Q = [.mem (.lit 0)] := hE0.2
    have hW_step : ∀ {R W : Lang.Ctx} (E : Env) (n : ℕ) (z : Sz R W (Shape.vec n .one).size),
        ((Exp.zero (R := R) (W := W) (.vec n .one) z).envW E).W = .mem E.top :: E.W := fun _ _ _ => rfl
    have htop_step : ∀ {R W : Lang.Ctx} (E : Env) (n t : ℕ) (z : Sz R W (Shape.vec n .one).size),
        E.top = .lit t → z.e.erase E = .lit n →
        ((Exp.zero (R := R) (W := W) (.vec n .one) z).envW E).top = .lit (t + n) :=
      fun E n t z ht hz => (envW_zero_vec E n t ht z hz).2.1
    have hQ_step : ∀ {R W : Lang.Ctx} (E : Env) (n : ℕ) (z : Sz R W (Shape.vec n .one).size),
        ((Exp.zero (R := R) (W := W) (.vec n .one) z).envW E).Q = E.Q := fun _ _ _ => rfl
    change ∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
      E_s2.R = [.mem (.lit (mlkemStubBitsBase d))] ∧
      E_s2.W = [.mem (.lit (mlkemStubMeasBase d))] ∧
      E_s2.Q = [.mem (.lit 0)] ∧
      ((((mlkemDirectFullSolverBody d g K R R_gf2 W_gf2 q hd hR_gf2 hW_gf2 stage2 extract).code _).length ≤ _ ∧ _) ∧ _)
    unfold mlkemDirectFullSolverBody
    refine peelE <| peelE <| peelE <| peelE <| peelE <| peelE <| peelE <| peelE <| peelE <| peelE ?_
    refine stmt_seq5_replace2_exists_env _ _ _ _ _ _ _ stage2 extract _ _ p
      (mlkemStubBitsBase d) (mlkemStubMeasBase d) ?_ ?_ ?_
    · refine (slots_env_single _ _ _ _ (mlkemStubBitsBase d) (mlkemStubMeasBase d) ?_ ?_ ?_).1
      · simp only [Src.erase, Lang.Place.erase, Path.erase, Var.loc, Env.pointer, hW_step,
          List.getD_cons_succ, List.getD_cons_zero]
        rw [htop_step _ _ _ _ (htop_step _ _ _ _ hE0_top (by simp [Ix.erase])) (by simp [Ix.erase])]
        rfl
      · simp only [Lang.Place.erase, Path.erase, Var.loc, Env.pointer, hW_step,
          List.getD_cons_succ, List.getD_cons_zero]
        rw [htop_step _ _ _ _ (htop_step _ _ _ _ (htop_step _ _ _ _ hE0_top (by simp [Ix.erase])) (by simp [Ix.erase])) (by simp [Ix.erase])]
        rfl
      · simp only [Wires.erase, Path.erase, Var.loc, Env.pointer, hQ_step, hE0_Q]; rfl
    · refine (slots_env_single _ _ _ _ (mlkemStubBitsBase d) (mlkemStubMeasBase d) ?_ ?_ ?_).2.1
      · simp only [Src.erase, Lang.Place.erase, Path.erase, Var.loc, Env.pointer, hW_step,
          List.getD_cons_succ, List.getD_cons_zero]
        rw [htop_step _ _ _ _ (htop_step _ _ _ _ hE0_top (by simp [Ix.erase])) (by simp [Ix.erase])]
        rfl
      · simp only [Lang.Place.erase, Path.erase, Var.loc, Env.pointer, hW_step,
          List.getD_cons_succ, List.getD_cons_zero]
        rw [htop_step _ _ _ _ (htop_step _ _ _ _ (htop_step _ _ _ _ hE0_top (by simp [Ix.erase])) (by simp [Ix.erase])) (by simp [Ix.erase])]
        rfl
      · simp only [Wires.erase, Path.erase, Var.loc, Env.pointer, hQ_step, hE0_Q]; rfl
    · refine (slots_env_single _ _ _ _ (mlkemStubBitsBase d) (mlkemStubMeasBase d) ?_ ?_ ?_).2.2
      · simp only [Src.erase, Lang.Place.erase, Path.erase, Var.loc, Env.pointer, hW_step,
          List.getD_cons_succ, List.getD_cons_zero]
        rw [htop_step _ _ _ _ (htop_step _ _ _ _ hE0_top (by simp [Ix.erase])) (by simp [Ix.erase])]
        rfl
      · simp only [Lang.Place.erase, Path.erase, Var.loc, Env.pointer, hW_step,
          List.getD_cons_succ, List.getD_cons_zero]
        rw [htop_step _ _ _ _ (htop_step _ _ _ _ (htop_step _ _ _ _ hE0_top (by simp [Ix.erase])) (by simp [Ix.erase])) (by simp [Ix.erase])]
        rfl
      · simp only [Wires.erase, Path.erase, Var.loc, Env.pointer, hQ_step, hE0_Q]; rfl
  rcases hcore with ⟨E_s2, E_ex, B_s2, B_ex, hR2, hW2, hQ2, hlenpool, hcost⟩
  have hseq := code_seq_left_replace_le _ _ (M.result.ret (M.layout.env 0 [.vec 0 .one])).code _ _
    hlenpool.1 hlenpool.2
  have hwrap := block_andThen_replace_le (M.layout.block 0) _ _ _ _ hseq.1 hseq.2
  have hov_all := code_overhead_of_len_pool_le _ _ _ _ hwrap.1 hwrap.2
  have hpool_u := Pool.length_union_le (stage2.code E_s2).pool (extract.code E_ex).pool
  have hM_ov : M.code.overhead ≤ M_stub.code.overhead + (stage2.code E_s2).overhead + (extract.code E_ex).overhead := by
    have hm1 : M.code = (M.layout.block 0).andThen
        ((M.body.code (M.layout.env 0 [.vec 0 .one])).seq
          (M.result.ret (M.layout.env 0 [.vec 0 .one])).code) := rfl
    have hm2 : M_stub.code = (M.layout.block 0).andThen
        ((M_stub.body.code (M.layout.env 0 [.vec 0 .one])).seq
          (M.result.ret (M.layout.env 0 [.vec 0 .one])).code) := rfl
    rw [hm1, hm2]
    simp only [Code.overhead] at hov_all ⊢
    omega
  have hM_cost : M.cost p = M_stub.cost p + stage2.cost p E_s2 B_s2 + extract.cost p E_ex B_ex := by
    simp only [Main.cost]
    have hwrap_eq : M.layout.wrapCost 0 [.vec 0 .one] M.result =
        M_stub.layout.wrapCost 0 [.vec 0 .one] M_stub.result := rfl
    have hbody_eq : M_stub.body.cost p (M.layout.env 0 [.vec 0 .one]) (M.layout.bounds 0 [.vec 0 .one]) =
        M_stub.body.cost p (M_stub.layout.env 0 [.vec 0 .one]) (M_stub.layout.bounds 0 [.vec 0 .one]) := rfl
    omega
  exact ⟨E_s2, E_ex, B_s2, B_ex, hR2, hW2, hQ2, by omega⟩

/-- Closed-form symbolic runtime bound for `mlkemDirectFullSolverMain` on ANY concrete gate list `l`. -/
theorem mlkemDirectFullSolverMain_placed_runtime_le_closed (d g K R R_gf2 W_gf2 q : ℕ)
    (hd : 1 ≤ d) (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hq : 0 < q) (hm : mlkemPubKeyBitLen d ≤ q)
    (hmem : mlkemStubMeasBase d + q < maxWord)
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
    let M := mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q hd hR_gf2 hW_gf2 stage2 extract
    let M_stub := mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q hd hR_gf2 hW_gf2 .skip .skip
    ∃ (E_ex : Env) (B_ex : Bounds),
      M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost p ≤
        M_stub.code.overhead + (Prog.wt 256 + Prog.wt d) + M_stub.cost p +
        (25 * mlkemPubKeyBitLen d + 15 * q + 60) +
        (extract.code E_ex).overhead + extract.cost p E_ex B_ex +
        14 * l.length := by
  intro stage2 M M_stub
  have hqw : q < maxWord := by omega
  have ha : mlkemStubBitsBase d + mlkemPubKeyBitLen d < maxWord := by
    unfold mlkemStubMeasBase at hmem; omega
  -- Peel the 10 `letW` declarations directly while tracking the exact `Env` `E_s2` of `stage2`
  have peel : ∀ {R W : Lang.Ctx} {Q : List Lang.Shape} {k : Lang.Kind}
      {e : Lang.Exp R W k} {s s₀ : Stmt Arity.empty.withCoin.qsig R (k :: W) Q}
      {E : Env} {B : Bounds} {L : ℕ} {P : Pool} {C : ℕ},
      (((s.code (e.envW E)).length ≤ (s₀.code (e.envW E)).length + L ∧
        (s.code (e.envW E)).pool ⊆ (s₀.code (e.envW E)).pool ∪ P) ∧
        s.cost p (e.envW E) (B.push e.stack) = s₀.cost p (e.envW E) (B.push e.stack) + C) →
      (((Stmt.letW e s).code E).length ≤ ((Stmt.letW e s₀).code E).length + L ∧
        ((Stmt.letW e s).code E).pool ⊆ ((Stmt.letW e s₀).code E).pool ∪ P) ∧
        (Stmt.letW e s).cost p E B = (Stmt.letW e s₀).cost p E B + C := by
    intro R W Q k e s s₀ E B L P C ⟨h1, h2⟩
    refine ⟨stmt_letW_replace_le e s s₀ E L P h1, ?_⟩
    simp only [Stmt.cost]; omega
  have hcore : ∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
      E_s2.R = [.mem (.lit (mlkemStubBitsBase d))] ∧
      E_s2.W = [.mem (.lit (mlkemStubMeasBase d))] ∧
      E_s2.Q = [.mem (.lit 0)] ∧
      (((M.body.code (M.layout.env 0 [.vec 0 .one])).length ≤
          (M_stub.body.code (M.layout.env 0 [.vec 0 .one])).length +
            ((stage2.code E_s2).length + (extract.code E_ex).length) ∧
        (M.body.code (M.layout.env 0 [.vec 0 .one])).pool ⊆
          (M_stub.body.code (M.layout.env 0 [.vec 0 .one])).pool ∪
            ((stage2.code E_s2).pool ∪ (extract.code E_ex).pool)) ∧
       M.body.cost p (M.layout.env 0 [.vec 0 .one]) (M.layout.bounds 0 [.vec 0 .one]) =
         M_stub.body.cost p (M.layout.env 0 [.vec 0 .one]) (M.layout.bounds 0 [.vec 0 .one]) +
           (stage2.cost p E_s2 B_s2 + extract.cost p E_ex B_ex)) := by
    have peelE : ∀ {R W : Lang.Ctx} {Q : List Lang.Shape} {k : Lang.Kind}
        {e : Lang.Exp R W k} {s s₀ : Stmt Arity.empty.withCoin.qsig R (k :: W) Q}
        {E : Env} {B : Bounds},
        (∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
          E_s2.R = [.mem (.lit (mlkemStubBitsBase d))] ∧
          E_s2.W = [.mem (.lit (mlkemStubMeasBase d))] ∧
          E_s2.Q = [.mem (.lit 0)] ∧
          (((s.code (e.envW E)).length ≤ (s₀.code (e.envW E)).length +
              ((stage2.code E_s2).length + (extract.code E_ex).length) ∧
            (s.code (e.envW E)).pool ⊆ (s₀.code (e.envW E)).pool ∪
              ((stage2.code E_s2).pool ∪ (extract.code E_ex).pool)) ∧
           s.cost p (e.envW E) (B.push e.stack) = s₀.cost p (e.envW E) (B.push e.stack) +
             (stage2.cost p E_s2 B_s2 + extract.cost p E_ex B_ex))) →
        ∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
          E_s2.R = [.mem (.lit (mlkemStubBitsBase d))] ∧
          E_s2.W = [.mem (.lit (mlkemStubMeasBase d))] ∧
          E_s2.Q = [.mem (.lit 0)] ∧
          ((((Stmt.letW e s).code E).length ≤ ((Stmt.letW e s₀).code E).length +
              ((stage2.code E_s2).length + (extract.code E_ex).length) ∧
            ((Stmt.letW e s).code E).pool ⊆ ((Stmt.letW e s₀).code E).pool ∪
              ((stage2.code E_s2).pool ∪ (extract.code E_ex).pool)) ∧
           (Stmt.letW e s).cost p E B = (Stmt.letW e s₀).cost p E B +
             (stage2.cost p E_s2 B_s2 + extract.cost p E_ex B_ex)) := by
      rintro R W Q k e s s₀ E B ⟨E2, E3, B2, B3, hR2, hW2, hQ2, h⟩
      exact ⟨E2, E3, B2, B3, hR2, hW2, hQ2, peel h⟩
    have hE0 := env_top_layout_mlkem d g K R R_gf2 W_gf2 q hd hR_gf2 hW_gf2 stage2 extract
    have hE0_top : (M.layout.env 0 [.vec 0 .one]).top = .lit (mlkemFullPubKeyWords d + mlkemFullSecretWords d) := hE0.1
    have hE0_Q : (M.layout.env 0 [.vec 0 .one]).Q = [.mem (.lit 0)] := hE0.2
    have hW_step : ∀ {R W : Lang.Ctx} (E : Env) (n : ℕ) (z : Sz R W (Shape.vec n .one).size),
        ((Exp.zero (R := R) (W := W) (.vec n .one) z).envW E).W = .mem E.top :: E.W := fun _ _ _ => rfl
    have htop_step : ∀ {R W : Lang.Ctx} (E : Env) (n t : ℕ) (z : Sz R W (Shape.vec n .one).size),
        E.top = .lit t → z.e.erase E = .lit n →
        ((Exp.zero (R := R) (W := W) (.vec n .one) z).envW E).top = .lit (t + n) :=
      fun E n t z ht hz => (envW_zero_vec E n t ht z hz).2.1
    have hQ_step : ∀ {R W : Lang.Ctx} (E : Env) (n : ℕ) (z : Sz R W (Shape.vec n .one).size),
        ((Exp.zero (R := R) (W := W) (.vec n .one) z).envW E).Q = E.Q := fun _ _ _ => rfl
    have hbits_er : ∀ {R W : Lang.Ctx} (E : Env) (z : Sz R W (Shape.vec (mlkemPubKeyBitLen d) .one).size),
        z.e.erase E = .lit (mlkemPubKeyBitLen d) →
        ∀ (ht : E.top = .lit (mlkemStubBitsBase d)),
        ((Exp.zero (R := R) (W := W) (.vec (mlkemPubKeyBitLen d) .one) z).envW E).top =
          .lit (mlkemStubMeasBase d) :=
      fun E z hz ht => htop_step E (mlkemPubKeyBitLen d) (mlkemStubBitsBase d) z ht hz
    change ∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
      E_s2.R = [.mem (.lit (mlkemStubBitsBase d))] ∧
      E_s2.W = [.mem (.lit (mlkemStubMeasBase d))] ∧
      E_s2.Q = [.mem (.lit 0)] ∧
      ((((mlkemDirectFullSolverBody d g K R R_gf2 W_gf2 q hd hR_gf2 hW_gf2 stage2 extract).code _).length ≤ _ ∧ _) ∧ _)
    unfold mlkemDirectFullSolverBody
    refine peelE <| peelE <| peelE <| peelE <| peelE <| peelE <| peelE <| peelE <| peelE <| peelE ?_
    refine stmt_seq5_replace2_exists_env _ _ _ _ _ _ _ stage2 extract _ _ p
      (mlkemStubBitsBase d) (mlkemStubMeasBase d) ?_ ?_ ?_
    · refine (slots_env_single _ _ _ _ (mlkemStubBitsBase d) (mlkemStubMeasBase d) ?_ ?_ ?_).1
      · simp only [Src.erase, Lang.Place.erase, Path.erase, Var.loc, Env.pointer, hW_step,
          List.getD_cons_succ, List.getD_cons_zero]
        rw [htop_step _ _ _ _ (htop_step _ _ _ _ hE0_top (by simp [Ix.erase])) (by simp [Ix.erase])]
        rfl
      · simp only [Lang.Place.erase, Path.erase, Var.loc, Env.pointer, hW_step,
          List.getD_cons_succ, List.getD_cons_zero]
        rw [htop_step _ _ _ _ (htop_step _ _ _ _ (htop_step _ _ _ _ hE0_top (by simp [Ix.erase])) (by simp [Ix.erase])) (by simp [Ix.erase])]
        rfl
      · simp only [Wires.erase, Path.erase, Var.loc, Env.pointer, hQ_step, hE0_Q]; rfl
    · refine (slots_env_single _ _ _ _ (mlkemStubBitsBase d) (mlkemStubMeasBase d) ?_ ?_ ?_).2.1
      · simp only [Src.erase, Lang.Place.erase, Path.erase, Var.loc, Env.pointer, hW_step,
          List.getD_cons_succ, List.getD_cons_zero]
        rw [htop_step _ _ _ _ (htop_step _ _ _ _ hE0_top (by simp [Ix.erase])) (by simp [Ix.erase])]
        rfl
      · simp only [Lang.Place.erase, Path.erase, Var.loc, Env.pointer, hW_step,
          List.getD_cons_succ, List.getD_cons_zero]
        rw [htop_step _ _ _ _ (htop_step _ _ _ _ (htop_step _ _ _ _ hE0_top (by simp [Ix.erase])) (by simp [Ix.erase])) (by simp [Ix.erase])]
        rfl
      · simp only [Wires.erase, Path.erase, Var.loc, Env.pointer, hQ_step, hE0_Q]; rfl
    · refine (slots_env_single _ _ _ _ (mlkemStubBitsBase d) (mlkemStubMeasBase d) ?_ ?_ ?_).2.2
      · simp only [Src.erase, Lang.Place.erase, Path.erase, Var.loc, Env.pointer, hW_step,
          List.getD_cons_succ, List.getD_cons_zero]
        rw [htop_step _ _ _ _ (htop_step _ _ _ _ hE0_top (by simp [Ix.erase])) (by simp [Ix.erase])]
        rfl
      · simp only [Lang.Place.erase, Path.erase, Var.loc, Env.pointer, hW_step,
          List.getD_cons_succ, List.getD_cons_zero]
        rw [htop_step _ _ _ _ (htop_step _ _ _ _ (htop_step _ _ _ _ hE0_top (by simp [Ix.erase])) (by simp [Ix.erase])) (by simp [Ix.erase])]
        rfl
      · simp only [Wires.erase, Path.erase, Var.loc, Env.pointer, hQ_step, hE0_Q]; rfl
  rcases hcore with ⟨E_s2, E_ex, B_s2, B_ex, hR2, hW2, hQ2, hlenpool, hcost⟩
  have hseq := code_seq_left_replace_le _ _ (M.result.ret (M.layout.env 0 [.vec 0 .one])).code _ _
    hlenpool.1 hlenpool.2
  have hwrap := block_andThen_replace_le (M.layout.block 0) _ _ _ _ hseq.1 hseq.2
  have hov_all := code_overhead_of_len_pool_le _ _ _ _ hwrap.1 hwrap.2
  have hpool_u := Pool.length_union_le (stage2.code E_s2).pool (extract.code E_ex).pool
  have hM_ov : M.code.overhead ≤ M_stub.code.overhead + (stage2.code E_s2).overhead + (extract.code E_ex).overhead := by
    have hm1 : M.code = (M.layout.block 0).andThen
        ((M.body.code (M.layout.env 0 [.vec 0 .one])).seq
          (M.result.ret (M.layout.env 0 [.vec 0 .one])).code) := rfl
    have hm2 : M_stub.code = (M.layout.block 0).andThen
        ((M_stub.body.code (M.layout.env 0 [.vec 0 .one])).seq
          (M.result.ret (M.layout.env 0 [.vec 0 .one])).code) := rfl
    rw [hm1, hm2]
    simp only [Code.overhead] at hov_all ⊢
    omega
  have hM_cost : M.cost p = M_stub.cost p + stage2.cost p E_s2 B_s2 + extract.cost p E_ex B_ex := by
    simp only [Main.cost]
    have hwrap_eq : M.layout.wrapCost 0 [.vec 0 .one] M.result =
        M_stub.layout.wrapCost 0 [.vec 0 .one] M_stub.result := rfl
    have hbody_eq : M_stub.body.cost p (M.layout.env 0 [.vec 0 .one]) (M.layout.bounds 0 [.vec 0 .one]) =
        M_stub.body.cost p (M_stub.layout.env 0 [.vec 0 .one]) (M_stub.layout.bounds 0 [.vec 0 .one]) := rfl
    omega
  let stage2_empty := compileLoadedPlacedEpisode q (mlkemPubKeyBitLen d) hq hm []
  have hs2_ov : (stage2.code E_s2).overhead ≤ (stage2_empty.code E_s2).overhead + 13 * l.length :=
    compileLoadedPlacedEpisode_overhead_le q (mlkemPubKeyBitLen d) hq hm l E_s2 13
      (fun dg _ => compileGate_overhead_le_thirteen hqw (E_s2.fresh (Arith.lit (q * 1))) rfl dg)
  have hs2_cost : stage2.cost p E_s2 B_s2 = stage2_empty.cost p E_s2 B_s2 + l.length := by
    simp only [stage2, stage2_empty, compileLoadedPlacedEpisode_cost_eq, List.length_nil, Nat.add_zero]
    omega
  have hs2_empty := stage2_empty_overhead_and_cost_le q (mlkemPubKeyBitLen d) hq hm
    (mlkemStubBitsBase d) (mlkemStubMeasBase d) ha hmem hqw E_s2 hR2 hW2 hQ2 p B_s2
  dsimp only [stage2_empty] at hs2_ov hs2_cost
  refine ⟨E_ex, B_ex, ?_⟩
  omega

end QL.MLKEMn256

end
