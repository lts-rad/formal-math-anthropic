/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.MLKEMSmallJBound
import QL.Tree.Size.Nat
import Lean

/-!
# Kernel-Verified `treeDepth` Upper Bound on `QL.Machine.hosted smallJKeyFinderData.1.code`

Builds a memoized, `let`-shared kernel proof term bounding
`treeDepth (QL.Machine.hosted smallJKeyFinderData.1.code) ≤ D`
without ever materializing the unshared `BinaryTree` in Lean's kernel.
-/

namespace QL.MLKEMn256

open QL QL.BinaryTree

/-! ## 1. Structural `treeDepth` Lemmas -/

/-- **Depth is bounded by the leaf count** (`treeDepth t < t.size = leafCount t` for encoded
data).  This is the single bridge that removes every list/fold shape from the walker. -/
theorem depth_lt_leaves (t : BinaryTree) : treeDepth t < t.size := by
  induction t with
  | nil =>
    change treeDepth BinaryTree.nil < 1
    simp [treeDepth]
  | cons a b ha hb =>
    change max (treeDepth a) (treeDepth b) + 1 < a.size + b.size
    have pa : 1 ≤ a.size := binaryTree_size_pos _
    have pb : 1 ≤ b.size := binaryTree_size_pos _
    omega

/-- An `if` with a condition we do not resolve: bound both branches. -/
theorem treeDepth_ite_le {c : Prop} [Decidable c] {t e : BinaryTree} {dt de : ℕ}
    (ht : treeDepth t ≤ dt) (he : treeDepth e ≤ de) :
    treeDepth (if c then t else e) ≤ Max.max dt de := by
  split
  · exact le_trans ht (le_max_left _ _)
  · exact le_trans he (le_max_right _ _)

/-- An encoded datum has depth at most its leaf count. -/
theorem treeDepth_enc_le_leafCount {α : Type} [Enc α] (a : α) :
    treeDepth (QL.enc a) ≤ leafCount a := (depth_lt_leaves _).le

/-- A `Nat` encoder whose width is bounded: the leaf-count bound `2 * k + 1` transports to depth. -/
theorem depth_enc_nat_le_of_width {n k : ℕ} (hk : n.size ≤ k) :
    treeDepth (QL.enc n) ≤ 2 * k + 1 :=
  (treeDepth_enc_le_leafCount n).trans (leafCount_le_of_size_le hk)

/-- The same with a value bound, which is the shape the walker can produce. -/
theorem depth_enc_nat_le_of_le {n N : ℕ} (h : n ≤ N) : treeDepth (QL.enc n) ≤ 2 * N + 1 :=
  (treeDepth_enc_le_leafCount n).trans (leafCount_le_of_le h)

theorem treeDepth_nil_le : treeDepth BinaryTree.nil ≤ 0 := le_refl 0

theorem treeDepth_cons_le {a b : BinaryTree} {da db : ℕ}
    (ha : treeDepth a ≤ da) (hb : treeDepth b ≤ db) :
    treeDepth (a ⫶ b) ≤ max da db + 1 := by
  simp only [treeDepth]
  omega

theorem treeDepth_le_of_eq_le {a b : BinaryTree} {d : ℕ}
    (hab : a = b) (hb : treeDepth b ≤ d) : treeDepth a ≤ d := by
  rwa [hab]

theorem treeDepth_le_mono {a : BinaryTree} {d₁ d₂ : ℕ}
    (h1 : treeDepth a ≤ d₁) (h12 : d₁ ≤ d₂) : treeDepth a ≤ d₂ :=
  le_trans h1 h12

theorem treeDepth_hosted_le {c : BinaryTree} {d : ℕ} (hc : treeDepth c ≤ d) :
    treeDepth (QL.Machine.hosted c) ≤ max 7 (max 15 d + 1) + 1 := by
  have hcirc : treeDepth (QL.BinaryTree.circ.quote.pair QL.BinaryTree.id) = 15 := by decide
  have h7 : treeDepth (ofUnary 7) = 7 := by decide
  change treeDepth (ofUnary 7 ⫶ ((QL.BinaryTree.circ.quote.pair QL.BinaryTree.id) ⫶ c)) ≤ _
  simp only [treeDepth, hcirc, h7]
  omega

theorem treeDepth_quote_le {a : BinaryTree} {da : ℕ} (ha : treeDepth a ≤ da) :
    treeDepth (BinaryTree.quote a) ≤ max 1 da + 1 := by
  have h1 : treeDepth (ofUnary 1) = 1 := by decide
  change treeDepth (ofUnary 1 ⫶ a) ≤ _
  simp only [treeDepth, h1]
  omega

theorem treeDepth_pair_le {a b : BinaryTree} {da db : ℕ}
    (ha : treeDepth a ≤ da) (hb : treeDepth b ≤ db) :
    treeDepth (BinaryTree.pair a b) ≤ max 4 (max da db + 1) + 1 := by
  have h4 : treeDepth (ofUnary 4) = 4 := by decide
  change treeDepth (ofUnary 4 ⫶ (a ⫶ b)) ≤ _
  simp only [treeDepth, h4]
  omega

theorem treeDepth_comp_le {a b : BinaryTree} {da db : ℕ}
    (ha : treeDepth a ≤ da) (hb : treeDepth b ≤ db) :
    treeDepth (BinaryTree.comp a b) ≤ max 7 (max da db + 1) + 1 := by
  have h7 : treeDepth (ofUnary 7) = 7 := by decide
  change treeDepth (ofUnary 7 ⫶ (a ⫶ b)) ≤ _
  simp only [treeDepth, h7]
  omega

theorem treeDepth_cond_le {a b : BinaryTree} {da db : ℕ}
    (ha : treeDepth a ≤ da) (hb : treeDepth b ≤ db) :
    treeDepth (BinaryTree.cond a b) ≤ max 8 (max da db + 1) + 1 := by
  have h8 : treeDepth (ofUnary 8) = 8 := by decide
  change treeDepth (ofUnary 8 ⫶ (a ⫶ b)) ≤ _
  simp only [treeDepth, h8]
  omega

theorem treeDepth_loop_le {a : BinaryTree} {da : ℕ} (ha : treeDepth a ≤ da) :
    treeDepth (BinaryTree.loop a) ≤ max 9 da + 1 := by
  have h9 : treeDepth (ofUnary 9) = 9 := by decide
  change treeDepth (ofUnary 9 ⫶ a) ≤ _
  simp only [treeDepth, h9]
  omega

theorem treeDepth_id_le : treeDepth BinaryTree.id ≤ 1 := by decide
theorem treeDepth_fst_le : treeDepth BinaryTree.fst ≤ 3 := by decide
theorem treeDepth_snd_le : treeDepth BinaryTree.snd ≤ 4 := by decide
theorem treeDepth_apply_le : treeDepth BinaryTree.apply ≤ 11 := by decide

theorem treeDepth_list_le {xs : List BinaryTree} {B : ℕ}
    (h : ∀ x ∈ xs, treeDepth x ≤ B) :
    treeDepth (BinaryTree.list xs) ≤ xs.length + B := by
  induction xs with
  | nil => simp [BinaryTree.list, treeDepth]
  | cons a tl ih =>
    have ha : treeDepth a ≤ B := h a (List.mem_cons_self ..)
    have htl : treeDepth (BinaryTree.list tl) ≤ tl.length + B :=
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [BinaryTree.list, List.foldr_cons, treeDepth, List.length_cons] at htl ⊢
    omega

theorem treeDepth_enc_bool_le (b : Bool) : treeDepth (QL.enc b) ≤ 1 := by
  cases b <;> decide

theorem treeDepth_enc_nat_le (n : ℕ) : treeDepth (QL.enc n) ≤ n.size + 1 := by
  change treeDepth (BinaryTree.list (List.map QL.enc n.bits)) ≤ n.size + 1
  have h1 := treeDepth_list_le (xs := List.map QL.enc n.bits) (B := 1) (by
    intro x hx
    rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
    exact treeDepth_enc_bool_le b)
  have hlen : (List.map QL.enc n.bits).length = n.size := by
    rw [List.length_map]
    clear h1
    induction n using Nat.binaryRec with
    | zero => simp
    | bit b m ih =>
      by_cases hm : m = 0
      · subst hm; cases b <;> simp [Nat.bit]
      · rw [Nat.bits_append_bit m b (fun h => absurd h hm), List.length_cons, ih]
        simp [Nat.size_bit (show Nat.bit b m ≠ 0 by cases b <;> simp [Nat.bit]; omega)]
  omega

theorem treeDepth_enc_finset_fin_le (n : ℕ) (s : Finset (Fin n)) :
    treeDepth (QL.enc s) ≤ n + n.size + 1 := by
  change treeDepth (BinaryTree.list (List.map QL.enc
    ((Multiset.map QL.enc s.val).sort fun x1 x2 => x1 ≤ x2))) ≤ n + n.size + 1
  have h1 := treeDepth_list_le
    (xs := List.map QL.enc ((Multiset.map QL.enc s.val).sort fun x1 x2 => x1 ≤ x2))
    (B := n.size + 1) (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      rw [Multiset.mem_sort] at ht
      rcases Multiset.mem_map.mp ht with ⟨i, _, rfl⟩
      change treeDepth (QL.enc (QL.enc i.val)) ≤ n.size + 1
      have hsz : i.val.size ≤ n.size := Nat.size_le_size (le_of_lt i.isLt)
      have hn := treeDepth_enc_nat_le i.val
      change treeDepth (QL.enc i.val) ≤ n.size + 1
      omega)
  have hlen : (List.map QL.enc ((Multiset.map QL.enc s.val).sort fun x1 x2 => x1 ≤ x2)).length ≤ n := by
    rw [List.length_map, Multiset.length_sort, Multiset.card_map]
    calc s.card ≤ Fintype.card (Fin n) := Finset.card_le_univ s
      _ = n := Fintype.card_fin n
  omega

/-! ## 2. Memoized Proof-Producing `treeDepth` DAG Bounder -/

namespace DepthBoundMeta

open Lean Meta

structure Binding where
  fvar : Expr
  name : Name
  type : Expr
  val  : Expr

structure State where
  /-- Maps a `BinaryTree` expression `e` to `(D, fvar_proof)` where `fvar_proof : treeDepth e ≤ D`. -/
  depthCache : Std.HashMap Expr (Nat × Expr) := {}
  /-- Maps a non-`BinaryTree` expression `e` to its reduced WHNF (defeq to `e`). -/
  whnfCache  : Std.HashMap Expr Expr := {}
  /-- Ordered `let`-bindings emitted so far. -/
  bindings   : Array Binding := #[]
  /-- Counter for fresh local names. -/
  nextId     : Nat := 0
  /-- Total steps. -/
  steps      : Nat := 0
  /-- `Enc` sites whose argument could not be reduced to a literal: `(α, a, note)`. -/
  encSites   : Array (Expr × Expr × String) := #[]
  /-- Uniform numeral width `W` granted to open encoder arguments (obligations `a ≤ W`). -/
  width      : Nat := 0
  /-- Conditional obligations collected so far, each `a ≤ width`. -/
  obligations : Array Expr := #[]
  /-- Subtrees we refuse to (or cannot) analyse: hypothesis `treeDepth t ≤ width`. -/
  stuckSites : Array (Expr × String) := #[]

abbrev M := StateRefT State MetaM

def addBinding (e : Expr) (d : Nat) (proof : Expr) : M (Nat × Expr) := do
  let st ← get
  let idx := st.nextId
  if idx > 0 && idx % 500 == 0 then
    logInfo m!"[depth] {idx} shared subtrees bound so far ({st.steps} whnf steps)"
  let nm := Name.mkSimple s!"_hd_{idx}"
  let ty := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat)
    (mkApp (mkConst ``QL.MLKEMn256.treeDepth) e) (mkNatLit d)
  let fv ← mkFreshFVarId
  let fvExpr := mkFVar fv
  modify fun s => {
    s with
    depthCache := s.depthCache.insert e (d, fvExpr)
    bindings := s.bindings.push { fvar := fvExpr, name := nm, type := ty, val := proof }
    nextId := idx + 1
  }
  return (d, fvExpr)

/-- Wrap `body` in all accumulated `let`-bindings in reverse order (abstracting each `fvar`). -/
def wrapBindings (bindings : Array Binding) (body : Expr) : Expr :=
  bindings.foldr (init := body) fun b acc =>
    mkLet b.name b.type b.val (acc.abstract #[b.fvar])

/-- Fast defeq WHNF for `.xdata` / `Prod` / `let` / projections (NEVER unfolds `BinaryTree` constructors or combinators). -/
partial def whnfTree (e : Expr) : M Expr := do
  let st ← get
  if let some r := st.whnfCache[e]? then return r
  modify fun s => { s with steps := s.steps + 1 }
  let r ← whnfTreeStep e
  modify fun s => { s with whnfCache := s.whnfCache.insert e r }
  return r
where
  whnfTreeStep (e : Expr) : M Expr := do
    match e with
    | .letE _ _ v b _ => whnfTree (b.instantiate1 v)
    | .mdata _ b => whnfTree b
    | .proj ``Prod idx s =>
      let sv ← whnfTree s
      match sv with
      | .app (.app (.app (.app (.const ``Prod.mk _) _) _) a) b =>
        whnfTree (if idx == 0 then a else b)
      | _ => return .proj ``Prod idx sv
    | .proj sn idx s =>
      let sv ← whnfTree s
      match (← getEnv).find? sn with
      | some (.inductInfo ind) =>
        match ind.ctors with
        | [ctor] =>
          if sv.getAppFn.isConstOf ctor then
            let args := sv.getAppArgs
            let i := ind.numParams + idx
            if h : i < args.size then whnfTree args[i] else return .proj sn idx sv
          else return .proj sn idx sv
        | _ => return .proj sn idx sv
      | _ => return .proj sn idx sv
    | _ =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      match fn with
      | .lam .. =>
        let r := e.headBeta
        if r != e then whnfTree r else return e
      | .const nm lvls =>
        if nm == ``QL.BinaryTree.nil || nm == ``QL.BinaryTree.cons ||
           nm == ``QL.BinaryTree.quote || nm == ``QL.BinaryTree.pair ||
           nm == ``QL.BinaryTree.comp || nm == ``QL.BinaryTree.cond ||
           nm == ``QL.BinaryTree.loop || nm == ``QL.BinaryTree.id ||
           nm == ``QL.BinaryTree.fst || nm == ``QL.BinaryTree.snd ||
           nm == ``QL.BinaryTree.apply || nm == ``QL.Machine.hosted ||
           nm == ``Prod.mk then
          return e
        else if nm == ``QL.Named.keep && args.size >= 2 then
          whnfTree (mkAppN args[1]! args[2:])
        else if nm == ``QL.Named.memo && args.size >= 4 then
          whnfTree (mkAppN (mkApp args[3]! (mkConst ``Unit.unit)) args[4:])
        else if nm == ``QL.Named.remember && args.size >= 3 then
          let f := args[2]!
          let p := mkApp4 (mkConst ``Prod.mk [0, 0]) (← inferType f) (mkConst ``Unit) f (mkConst ``Unit.unit)
          whnfTree (mkAppN p args[3:])
        else if nm == ``Prod.fst && args.size >= 3 then
          let sv ← whnfTree args[2]!
          match sv with
          | .app (.app (.app (.app (.const ``Prod.mk _) _) _) a) _ => whnfTree (mkAppN a args[3:])
          | _ => return mkAppN (mkApp3 fn args[0]! args[1]! sv) args[3:]
        else if nm == ``Prod.snd && args.size >= 3 then
          let sv ← whnfTree args[2]!
          match sv with
          | .app (.app (.app (.app (.const ``Prod.mk _) _) _) _) b => whnfTree (mkAppN b args[3:])
          | _ => return mkAppN (mkApp3 fn args[0]! args[1]! sv) args[3:]
        else if nm == ``ite && args.size >= 5 then
          -- Resolve the condition under a *small* heartbeat budget: an `ite` whose guard needs a
          -- Pol-sized computation is left in place and bounded branch-wise by `proveDepth`.
          let res : Option Expr ←
            if e.getUsedConstants.any (fun n =>
                n.toString.endsWith ".xdata" || n.toString.contains "Pol" || n.toString.contains "Tier") then
              -- The guard reads program data: resolving it is the computation we are avoiding.
              pure none
            else
              try
                pure (← withTransparency .all
                  (Meta.reduce (mkApp2 (mkConst ``decide) args[1]! args[2]!)
                    (explicitOnly := false) (skipProofs := true)))
              catch _ => pure none
          match res with
          | some c =>
            if c.isConstOf ``Bool.true then whnfTree (mkAppN args[3]! args[5:])
            else whnfTree (mkAppN args[4]! args[5:])
          | none => return e
        else
          return e
      | _ =>
        let fn' ← whnfTree fn
        if fn' != fn then whnfTree (mkAppN fn' args).headBeta
        else return e

/-- The encoder boundary.  `@Enc.enc α inst a` (or `QL.enc a`) builds a tree whose *shape* is a
list fold over the bits of `a`; bounding it through `leafCount a` (which is definitionally
`(enc a).size`) removes that whole layer from the walker. -/
def proveEncNode (tv : Expr) : M (Nat × Expr) := do
  let args := tv.getAppArgs
  unless args.size >= 3 do throwError "proveEncNode: unexpected shape {tv}"
  let α := args[0]!
  let a := args[2]!
  if α.isConstOf ``Nat then
    -- NEVER `reduce` the argument: it can be a `Tier.bits`-style quantity whose evaluation is the
    -- very computation this whole file exists to avoid.  Either it is already a literal, or it
    -- becomes an obligation `a ≤ W` and the bound is parametric in `W`.
    match a.rawNatLit? with
    | some n =>
      let pf := mkApp3 (mkConst ``QL.MLKEMn256.depth_enc_nat_le_of_le) (mkNatLit n) (mkNatLit n)
        (mkApp (mkConst ``Nat.le_refl) (mkNatLit n))
      return (2 * n + 1, pf)
    | none =>
      let st ← get
      let W := st.width
      let hTy := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) a (mkNatLit W)
      let h ← mkFreshExprMVar hTy (userName := `widthObl)
      modify fun st => { st with
        encSites := st.encSites.push (α, a, "width obligation a ≤ " ++ toString W),
        obligations := st.obligations.push h }
      let pf := mkApp3 (mkConst ``QL.MLKEMn256.depth_enc_nat_le_of_le) a (mkNatLit W) h
      return (2 * W + 1, pf)
  else
    modify fun st => { st with encSites := st.encSites.push (α, a, "encoder at type " ++ toString α) }
    throwError "proveEncNode: encoder at a type with no leafCount rule yet: {toString α}"

/-- Grant an unanalysed subtree the opaque bound `treeDepth t ≤ W` as a fresh hypothesis. -/
def opaqueDepth (tv : Expr) (why : String) : M (Nat × Expr) := do
  let st ← get
  let W := st.width
  let hTy := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat)
    (mkApp (mkConst ``QL.MLKEMn256.treeDepth) tv) (mkNatLit W)
  let h ← mkFreshExprMVar hTy (userName := `opaqueSubtree)
  modify fun st => { st with stuckSites := st.stuckSites.push (tv, why) }
  return (W, h)

/-- Construct a kernel proof `h : treeDepth e ≤ D` with `let`-memoization. -/
partial def proveDepth (e : Expr) : M (Nat × Expr) := do
  if let some res := (← get).depthCache[e]? then return res
  let tv ← whnfTree e
  if tv != e then
    if let some (d, pf) := (← get).depthCache[tv]? then
      -- `e` and `tv` are defeq, so `pf : treeDepth tv ≤ d` already has type `treeDepth e ≤ d`!
      modify fun s => { s with depthCache := s.depthCache.insert e (d, pf) }
      return (d, pf)
  if tv.getAppFn.isConstOf ``ite && tv.getAppArgs.size >= 5 then
    let args := tv.getAppArgs
    let (dt, pt) ← proveDepth (mkAppN args[3]! args[5:])
    let (de, pe) ← proveDepth (mkAppN args[4]! args[5:])
    let pf := mkAppN (mkConst ``QL.MLKEMn256.treeDepth_ite_le)
      #[args[1]!, args[2]!, args[3]!, args[4]!, mkNatLit dt, mkNatLit de, pt, pe]
    let (d, fv) ← addBinding tv (Max.max dt de) pf
    if tv != e then modify fun st => { st with depthCache := st.depthCache.insert e (d, fv) }
    return (d, fv)
  if (tv.getAppFn.isConstOf ``QL.Enc.enc || tv.getAppFn.isConstOf ``QL.enc) &&
      !tv.getAppFn.isConstOf ``QL.BinaryTree.nil then
    let (d, pf) ← proveEncNode tv
    let (d, fv) ← addBinding tv d pf
    if tv != e then modify fun s => { s with depthCache := s.depthCache.insert e (d, fv) }
    return (d, fv)
  let (d, pf) ← match tv with
    | .const ``QL.BinaryTree.nil _ =>
      pure (0, mkConst ``QL.MLKEMn256.treeDepth_nil_le)
    | .const ``QL.BinaryTree.id _ =>
      pure (1, mkConst ``QL.MLKEMn256.treeDepth_id_le)
    | .const ``QL.BinaryTree.fst _ =>
      pure (3, mkConst ``QL.MLKEMn256.treeDepth_fst_le)
    | .const ``QL.BinaryTree.snd _ =>
      pure (4, mkConst ``QL.MLKEMn256.treeDepth_snd_le)
    | .const ``QL.BinaryTree.apply _ =>
      pure (11, mkConst ``QL.MLKEMn256.treeDepth_apply_le)
    | .app (.const ``QL.Machine.hosted _) c =>
      let (dc, hfc) ← proveDepth c
      let d := max 7 (max 15 dc + 1) + 1
      let pf := mkApp3 (mkConst ``QL.MLKEMn256.treeDepth_hosted_le) c (mkNatLit dc) hfc
      pure (d, pf)
    | .app (.const ``QL.BinaryTree.quote _) a =>
      let (da, hfa) ← proveDepth a
      let d := max 1 da + 1
      let pf := mkApp3 (mkConst ``QL.MLKEMn256.treeDepth_quote_le) a (mkNatLit da) hfa
      pure (d, pf)
    | .app (.const ``QL.BinaryTree.loop _) a =>
      let (da, hfa) ← proveDepth a
      let d := max 9 da + 1
      let pf := mkApp3 (mkConst ``QL.MLKEMn256.treeDepth_loop_le) a (mkNatLit da) hfa
      pure (d, pf)
    | .app (.app (.const ``QL.BinaryTree.cons _) a) b =>
      let (da, hfa) ← proveDepth a
      let (db, hfb) ← proveDepth b
      let d := max da db + 1
      let pf := mkApp6 (mkConst ``QL.MLKEMn256.treeDepth_cons_le) a b (mkNatLit da) (mkNatLit db) hfa hfb
      pure (d, pf)
    | .app (.app (.const ``QL.BinaryTree.pair _) a) b =>
      let (da, hfa) ← proveDepth a
      let (db, hfb) ← proveDepth b
      let d := max 4 (max da db + 1) + 1
      let pf := mkApp6 (mkConst ``QL.MLKEMn256.treeDepth_pair_le) a b (mkNatLit da) (mkNatLit db) hfa hfb
      pure (d, pf)
    | .app (.app (.const ``QL.BinaryTree.comp _) a) b =>
      let (da, hfa) ← proveDepth a
      let (db, hfb) ← proveDepth b
      let d := max 7 (max da db + 1) + 1
      let pf := mkApp6 (mkConst ``QL.MLKEMn256.treeDepth_comp_le) a b (mkNatLit da) (mkNatLit db) hfa hfb
      pure (d, pf)
    | .app (.app (.const ``QL.BinaryTree.cond _) a) b =>
      let (da, hfa) ← proveDepth a
      let (db, hfb) ← proveDepth b
      let d := max 8 (max da db + 1) + 1
      let pf := mkApp6 (mkConst ``QL.MLKEMn256.treeDepth_cond_le) a b (mkNatLit da) (mkNatLit db) hfa hfb
      pure (d, pf)
    | .app (.app (.app (.const ``QL.Enc.enc _) (.app (.const ``Finset _) (.app (.const ``Fin _) nExpr))) _) sExpr =>
      let nRed ← withTransparency .all <| Meta.reduce nExpr (explicitOnly := false) (skipProofs := true)
      match nRed.rawNatLit? with
      | some n =>
        let d := n + n.size + 1
        let pf := mkApp2 (mkConst ``QL.MLKEMn256.treeDepth_enc_finset_fin_le) (mkNatLit n) sExpr
        pure (d, pf)
      | none =>
        throwError s!"proveDepth: Finset (Fin n) with non-nat n: {nExpr}"
    | _ =>
      -- Anything unrecognised.  Preference order: (i) reduce it outright, but only when the node
      -- mentions no program data (that reduction is exactly what this file avoids); (ii) unfold
      -- its head definition one step and retry; (iii) grant it an opaque depth bound, which
      -- becomes a *hypothesis* of the generated theorem rather than an assumption of truth.
      let heavy := tv.getUsedConstants.any (fun n =>
        let u := n.toString
        u.endsWith ".xdata" || u.contains "Pol" || u.contains "Tier" || u.contains "Named")
      if !heavy then
        let tdExpr := mkApp (mkConst ``QL.MLKEMn256.treeDepth) tv
        let res ← try
            pure (some (← withTransparency .all <| Meta.reduce tdExpr
              (explicitOnly := false) (skipProofs := true)))
          catch _ => pure none
        match res >>= fun x => x.rawNatLit? with
        | some d =>
          let pf := mkApp (mkConst ``Nat.le_refl) (mkNatLit d)
          pure (d, pf)
        | none =>
          let (d, pf) ← opaqueDepth tv "reduce did not yield a literal"
          pure (d, pf)
      else
        let fn := tv.getAppFn
        let args := tv.getAppArgs
        match fn with
        | .const nm lvls =>
          match (← getEnv).find? nm with
          | some (.defnInfo info) =>
            let body := info.value.instantiateLevelParams info.levelParams lvls
            let (d, pf) ← proveDepth (mkAppN body args).headBeta
            return (d, pf)
          | _ =>
            let (d, pf) ← opaqueDepth tv "no analysis for {nm}"
            pure (d, pf)
        | _ =>
          let res ← try pure (some (← withTransparency .all <| whnf tv)) catch _ => pure none
          match res with
          | some tv' => if tv' != tv then proveDepth tv' else opaqueDepth tv "stuck head" >>= pure
          | none => opaqueDepth tv "whnf refused" >>= pure
  let (d, fv) ← addBinding tv d pf
  if tv != e then
    modify fun s => { s with depthCache := s.depthCache.insert e (d, fv) }
  return (d, fv)

end DepthBoundMeta

open Lean Elab Tactic Meta in
private def proveDepthTactic (width : Nat) : TacticM Unit := do
  let goal ← getMainGoal
  let target ← goal.getType
  -- Expect `treeDepth e ≤ D`
  let some (_, lhs, rhs) := target.le? | throwError "prove_tree_depth: expected `≤` goal"
  let .app (.const ``QL.MLKEMn256.treeDepth _) e := lhs
    | throwError "prove_tree_depth: expected `treeDepth e ≤ D`"
  let ((d, pf), st) ← (DepthBoundMeta.proveDepth e).run { width := width }
  logInfo m!"prove_tree_depth: computed D = {d}, {st.bindings.size} let-bindings, \
    {st.steps} whnf steps, {st.obligations.size} width obligation(s), \
    {st.stuckSites.size} opaque subtree(s) (granted width {width})"
  unless st.stuckSites.isEmpty do
    let lines := (st.stuckSites.toList.take 25).map fun (t, why) =>
      "  · " ++ why ++ " | " ++ (toString t).take 90
    throwError ("DepthBoundMeta: " ++ toString st.stuckSites.size ++
      " opaque subtree(s):\n" ++ String.intercalate "\n" lines)
  unless st.encSites.isEmpty do
    let lines := (st.encSites.toList.take 25).map fun (α, a, note) =>
      "  · " ++ note ++ " | α := " ++ (toString α).take 40 ++ " | arg := " ++ (toString a).take 80
    throwError ("DepthBoundMeta: " ++ toString st.encSites.size ++
      " open encoder site(s):\n" ++ String.intercalate "\n" lines)
  let rhsRed ← Meta.reduce rhs
  let some D := rhsRed.rawNatLit? | throwError s!"prove_tree_depth: RHS is not a nat literal: {rhsRed}"
  if d > D then
    throwError s!"prove_tree_depth: computed depth {d} exceeds target {D}"
  let finalPf :=
    if d == D then pf
    else
      let decInst := mkApp2 (mkConst ``Nat.decLe) (mkNatLit d) (mkNatLit D)
      let pProp := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat)
        (mkNatLit d) (mkNatLit D)
      let hle := mkApp3 (mkConst ``of_decide_eq_true) pProp decInst
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
      mkApp5 (mkConst ``QL.MLKEMn256.treeDepth_le_mono) e (mkNatLit d) (mkNatLit D) pf hle
  let fullProof := DepthBoundMeta.wrapBindings st.bindings finalPf
  goal.assign fullProof

open Lean Elab Tactic Meta in
elab "prove_tree_depth" : tactic => proveDepthTactic 0

open Lean Elab Tactic Meta in
elab "prove_tree_depth_at " w:num : tactic => do
  -- `prove_tree_depth_at W` grants every open encoder width the bound `a ≤ W`, turning those
  -- sites into obligations that the concrete instance discharges from `A₁`, `A₂`, …
  let some n := w.raw.isNatLit? | throwError "prove_tree_depth_at: width must be a numeral"
  proveDepthTactic n

end QL.MLKEMn256
