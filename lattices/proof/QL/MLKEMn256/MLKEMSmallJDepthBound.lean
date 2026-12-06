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

theorem treeDepth_ofUnary_le (n : ℕ) : treeDepth (BinaryTree.ofUnary n) ≤ n := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    change max (treeDepth BinaryTree.nil) (treeDepth (BinaryTree.ofUnary k)) + 1 ≤ k + 1
    simp only [treeDepth]
    omega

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

/-- The form the walker uses: an encoder leaf fits any budget of at least `n.size + 1`. -/
theorem depth_enc_nat_le_budget {n B : ℕ} (h : n.size + 1 ≤ B) : treeDepth (QL.enc n) ≤ B :=
  (treeDepth_enc_nat_le n).trans h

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
  /-- Nodes entered, for progress attribution when the traversal dies deep. -/
  visits     : Nat := 0
  /-- Budget for the constructor-exposure walk: it must never become unrestricted unfolding. -/
  fuel       : Nat := 400000
  /-- One metavariable per distinct obligation, reused where an obligation is shared. -/
  oblFor     : Std.HashMap Expr Expr := {}
  /-- Active exposure stack for re-entry / cycle detection. -/
  active     : Std.HashSet Expr := {}
  /-- Last node entered, kept outside the monadic state so it survives a runtime exception. -/
  progress   : IO.Ref String

abbrev M := StateRefT State MetaM

/-- Record where the traversal is, outside the monadic state so a runtime exception cannot erase it. -/
def note (phase : String) (e : Expr) : M Unit := do
  let st ← get
  st.progress.set s!"{phase} | visits {st.visits} whnf {st.steps} | head {e.getAppFn} \
| {(toString e).take 200}"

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

/-- Recognize a **named projection** (`Source.code`, `Prod.fst`, …) before delta-unfolding it:
expose only the receiver far enough to see the constructor, select the field, and return that
expression untouched.  This avoids creating a `casesOn` redex at all, which is what an
unfold-then-reduce strategy does.  Class projections are skipped so that `Enc.enc` remains
available to the encoder rule.  `p.numParams` skips the type arguments for `Prod.fst`, and the
trailing arguments are preserved in case the selected field is itself a function. -/
def peelNamedProj? (e : Expr) (exposeMajor : Expr → M Expr) : M (Option Expr) := do
  let some f := e.getAppFn.constName? | return none
  let some p ← getProjectionFnInfo? f | return none
  if p.fromClass then return none
  let args := e.getAppArgs
  let some major := args[p.numParams]? | return none
  let v ← exposeMajor major
  unless v.getAppFn.isConstOf p.ctorName do return none
  let some field ← projectCore? v p.i | return none
  return some (mkAppN field (args.extract (p.numParams + 1) args.size))

/-- The administrative wrappers this walker may unfold: the sharing/bookkeeping layer of the
extracted program and its payload selectors, named explicitly.  A general rule such as "a
definition whose value is a bare constant application" also admits `QL.enc`, `OfNat.ofNat` and
`instOfNatNat`, which sends the walker toward unary numerals and past the encoder boundary. -/
def isAdministrative (nm : Name) : Bool :=
  nm == ``QL.Named.keep || nm == ``QL.Named.memo || nm == ``QL.Named.remember ||
    nm == ``QL.MLKEMn256.smallJKeyFinderData ||
    nm.toString.endsWith ".xdata" || nm.toString.endsWith ".xcore"

/-- Is the head of this term one of the structure's constructors? -/
def isConstructorHead (e : Expr) : CoreM Bool := do
  match e.getAppFn.constName? with
  | some nm =>
    match (← getEnv).find? nm with
    | some (.ctorInfo _) => return true
    | _ => return false
  | none => return false

/-- Constants that must always stay leaves for this walker: non-definitions, irreducibles,
typeclass instances (`.instanceReducible`), and typeclass projections (`fromClass := true`, which
covers `QL.Enc.enc` and `OfNat.ofNat`). -/
def mustStayLeaf (nm : Name) : MetaM Bool := do
  let some (.defnInfo _) := (← getEnv).find? nm | return true
  if ← isIrreducible nm then return true
  if (← getReducibilityStatus nm) == .instanceReducible then return true
  if (← getProjectionFnInfo? nm).any (·.fromClass) then return true
  return false

/-- Bounded, selector-first exposure of a `BinaryTree` term (NEVER unfolds `BinaryTree`
constructors or combinators, never unfolds `Enc.enc`, and never evaluates program data). -/
partial def whnfTree (e : Expr) : M Expr := do
  let st ← get
  if let some r := st.whnfCache[e]? then return r
  if st.active.contains e then return e
  modify fun s => { s with steps := s.steps + 1, fuel := s.fuel - 1, active := s.active.insert e }
  if st.steps % 400 == 0 then note "whnfTree" e
  -- Out of fuel: report the node as it stands rather than continuing to unfold.
  if st.fuel == 0 then
    note "whnfTree: fuel exhausted" e
    modify fun s => { s with active := s.active.erase e }
    return e
  let r ← do
    -- Selector stripping first: `Source.code (Prod.fst …)` never becomes a `casesOn` redex.
    if let some r1 ← peelNamedProj? e whnfTree then
      whnfTree r1
    else
      whnfTreeStep e
  modify fun s => { s with whnfCache := s.whnfCache.insert e r, active := s.active.erase e }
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
           nm == ``QL.BinaryTree.apply || nm == ``QL.BinaryTree.ofUnary ||
           nm == ``QL.Machine.hosted || nm == ``QL.Enc.enc ||
           nm == ``Prod.mk then
          return e
        else if ← mustStayLeaf nm then
          return e
        else if nm == ``QL.Named.keep && args.size >= 2 then
          whnfTree (mkAppN args[1]! args[2:])
        else if nm == ``QL.Named.memo && args.size >= 4 then
          whnfTree (mkAppN (mkApp args[3]! (mkConst ``Unit.unit)) args[4:])
        else if nm == ``QL.Named.remember && args.size >= 3 then
          let f := args[2]!
          let p := mkApp4 (mkConst ``Prod.mk [0, 0]) (← inferType f) (mkConst ``Unit) f (mkConst ``Unit.unit)
          whnfTree (mkAppN p args[3:])
        else if isAdministrative nm then
          match (← getEnv).find? nm with
          | some (.defnInfo info) =>
            let body := info.value.instantiateLevelParams info.levelParams lvls
            whnfTree (mkAppN body args).headBeta
          | _ => return e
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
              -- `try … catch` does NOT see heartbeat/recursion-depth failures; this does.
              note "ite:decide" args[1]!
              tryCatchRuntimeEx
                (withOptions (fun o => o.set `maxHeartbeats 20000) do
                  some <$> withTransparency .default
                    (Meta.reduce (mkApp2 (mkConst ``decide) args[1]! args[2]!)
                      (explicitOnly := false) (skipProofs := true)))
                (fun _ => pure none)
          match res with
          | some c =>
            if c.isConstOf ``Bool.true then whnfTree (mkAppN args[3]! args[5:])
            else whnfTree (mkAppN args[4]! args[5:])
          | none => return e
        else
          return e
      | _ =>
        -- `e.getAppFn == e` for an atom (free variable, metavariable, literal, sort, …): the call
        -- below would recurse on the identical input, and the cache write happens only after it
        -- returns, so this guard is what stops a non-terminating whnf loop.
        if fn == e then return e
        let fn' ← whnfTree fn
        if fn' != fn then whnfTree (mkAppN fn' args).headBeta
        else return e

/-- Look for an existing hypothesis of exactly this type (used to discharge encoder widths). -/
def findObligation (ty : Expr) : M (Option Expr) := do
  for d? in (← getLCtx).decls do
    if let some d := d? then
      if (← isDefEq ty d.type) then return some d.toExpr
  return none

/-- One synthetic-obligation metavariable per distinct obligation type, so that a shared leaf
reached by many paths is asked for once. -/
def getOrCreateObligation (ty : Expr) (nm : Name) : M Expr := do
  if let some h := (← get).oblFor[ty]? then return h
  let h ← mkFreshExprSyntheticOpaqueMVar ty nm
  modify fun st => { st with oblFor := st.oblFor.insert ty h }
  return h

/-- Grant an unanalysed subtree the opaque bound `treeDepth t ≤ W` as a fresh hypothesis. -/
def opaqueDepth (tv : Expr) (why : String) : M (Nat × Expr) := do
  let st ← get
  let W := st.width
  let hTy := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat)
    (mkApp (mkConst ``QL.MLKEMn256.treeDepth) tv) (mkNatLit W)
  match ← findObligation hTy with
  | some h => return (W, h)
  | none =>
    let h ← getOrCreateObligation hTy `opaqueSubtree
    modify fun st => { st with stuckSites := st.stuckSites.push (tv, why) }
    return (W, h)

/-- Peel `mdata` wrappers: `getAppFn` and `rawNatLit?` both stop at an `mdata` node. -/
partial def peelMData : Expr → Expr
  | .mdata _ b => peelMData b
  | e => e

/-- Heads this walker is willing to *evaluate*. -/
def arithHead? (nm : Name) : Option Nat :=
  if nm == ``Nat.add then some 2
  else if nm == ``Nat.sub then some 2
  else if nm == ``Nat.mul then some 2
  else if nm == ``Nat.div then some 2
  else if nm == ``Nat.mod then some 2
  else if nm == ``Nat.min then some 2
  else if nm == ``Nat.max then some 2
  else if nm == ``Nat.decEq then some 2
  else if nm == ``Nat.decLe then some 2
  else if nm == ``Nat.decLt then some 2
  else if nm == ``Nat.beq then some 2
  else if nm == ``Nat.ble then some 2
  else if nm == ``Nat.succ then some 1
  else if nm == ``Nat.pred then some 1
  else if nm == ``Nat.size then some 1
  else if nm == ``Nat.log2 then some 1
  else if nm == ``Nat.shiftLeft then some 2
  else if nm == ``Nat.pow then some 2
  else none

/-- Every literal operand must be small, and `Nat.pow` additionally needs a small base and
exponent, so that every admitted term has a *bounded* value: `2 ^ (2 ^ 1000)` is closed arithmetic
in the namespace sense, and it is exactly what must not be evaluated here. -/
def arithLiteralOk (nm : Name) (xs : Array Expr) : Bool :=
  if nm != ``Nat.pow then true else
    match xs[0]?, xs[1]? with
    | some x, some y =>
      match x.rawNatLit?, y.rawNatLit? with
      | some b, some e => b <= 1048576 && e <= 4096
      | _, _ => false
    | _, _ => false

/-- An instance argument (an `inst…` constant) carries no computation of its own. -/
def isInstArg (x : Expr) : Bool :=
  x.getAppFn.constName?.any fun nm =>
    (nm.toString.splitOn ".").getLast?.any fun st => st.startsWith "inst"

/-- Structural recognition of a bounded closed `Nat` computation.  "Mentions no program-data *name*"
is not a cost bound: `Prod.fst (α := Machine.Source) (β := Nat) smallJKeyFinderData` passes such a
blacklist and then evaluates the entire program construction.  So admissibility is decided by the
grammar, and nothing outside it is ever handed to `reduce`. -/
partial def isClosedArith (fuel : Nat) (e : Expr) : Bool :=
  fuel > 0 &&
  match e.rawNatLit? with
  | some n => n <= 1000000000000
  | none =>
    if e.getAppFn.isConstOf `_root_.OfNat.ofNat then
      match e.getAppArgs[1]? with
      | some a => isClosedArith (fuel - 1) (peelMData a)
      | none => false
    else match e.getAppFn.constName? with
      | some nm =>
        match arithHead? nm with
        | some k =>
          let xs := e.getAppArgs
          xs.size >= k && arithLiteralOk nm xs &&
            (List.range k).all fun i =>
              isInstArg xs[i]! || isClosedArith (fuel - 1) (peelMData xs[i]!)
        | none => false
      | none => false

/-- Pure syntactic recognition of a closed `Nat` literal (raw or `OfNat.ofNat`), forcing zero
computation. -/
def natLit? (e : Expr) : Option Nat :=
  let e := peelMData e
  e.rawNatLit? <|> e.nat?

/-- Evaluate a closed arithmetic term, or report that this term is not ours to evaluate. -/
def closedNat (e₀ : Expr) : M (Option Nat) := do
  let e := peelMData e₀
  if let some n := natLit? e then return some n
  if isClosedArith 64 e then
    note "closedNat:reduce" e
    let r ← tryCatchRuntimeEx
      (withTransparency .default (Meta.reduce e))
      (fun _ => pure (Lean.mkApp2 (mkConst ``Eq.refl) (mkConst ``Nat) (mkNatLit 0)))
    if let some n := natLit? r then return some n
  return none

/-- The encoder boundary.  `@Enc.enc α inst a` (or `QL.enc a`) generates a tree whose depth costs
the *bit width* of `a`, not its value (`treeDepth_enc_nat_le : treeDepth (enc n) ≤ n.size + 1`),
so the walker never sees the `List.map`/`foldr` shape underneath and never evaluates `a`.

For a symbolic `a` this becomes a budget obligation `a.size ≤ W`; if the local context already
supplies it, no obligation is created. -/
def proveEncNode (tv : Expr) : M (Nat × Expr) := do
  let args := tv.getAppArgs
  unless args.size >= 3 do throwError "proveEncNode: unexpected shape {tv}"
  let α := peelMData args[0]!
  let a := args[2]!
  if α.isConstOf ``Nat then
    match ← closedNat a with
    | some n =>
      let k := Nat.size n
      let b := k + 1
      -- Prove `n.size ≤ k` via GMP `n < 2 ^ k` (`Nat.size_le.mpr`) so the kernel never reduces `Nat.size`.
      let twoPowK := mkApp2 (mkConst ``Nat.pow) (mkNatLit 2) (mkNatLit k)
      let ltProp := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit n) twoPowK
      let ltDec := mkApp2 (mkConst ``Nat.decLt) (mkNatLit n) twoPowK
      let hlt := mkApp3 (mkConst ``of_decide_eq_true) ltProp ltDec
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
      let hsz := mkApp4 (mkConst ``Iff.mpr)
        (mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat)
          (mkApp (mkConst ``Nat.size) (mkNatLit n)) (mkNatLit k))
        ltProp
        (mkApp2 (mkConst ``Nat.size_le) (mkNatLit n) (mkNatLit k))
        hlt
      let hsucc := mkApp3 (mkConst ``Nat.succ_le_succ)
        (mkApp (mkConst ``Nat.size) (mkNatLit n)) (mkNatLit k) hsz
      let pf := mkApp3 (mkConst ``QL.MLKEMn256.depth_enc_nat_le_budget) (mkNatLit n) (mkNatLit b) hsucc
      return (b, pf)
    | none =>
      let W := (← get).width
      let hTy := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat)
        (mkApp (mkConst ``Nat.size) a) (mkNatLit W)
      let pfOf (h : Expr) : Expr :=
        mkApp3 (mkConst ``QL.MLKEMn256.depth_enc_nat_le_budget) a (mkNatLit (W + 1))
          (mkApp3 (mkConst ``Nat.succ_le_succ) (mkApp (mkConst ``Nat.size) a) (mkNatLit W) h)
      match ← findObligation hTy with
      | some h => return (W + 1, pfOf h)
      | none =>
        let h ← getOrCreateObligation hTy `widthObl
        modify fun st => { st with
          encSites := st.encSites.push (α, a,
            "budget obligation " ++ (toString a).take 300 ++ " .size ≤ " ++ toString W) }
        return (W + 1, pfOf h)
  else if α.isConstOf ``Bool then
    return (1, mkApp (mkConst ``QL.MLKEMn256.treeDepth_enc_bool_le) a)
  else if let .app (.const ``Finset _) (.app (.const ``Fin _) nExpr) := α then
    match ← closedNat nExpr with
    | some n =>
      let d := n + n.size + 1
      let pf := mkApp2 (mkConst ``QL.MLKEMn256.treeDepth_enc_finset_fin_le) (mkNatLit n) a
      return (d, pf)
    | none =>
      opaqueDepth tv s!"Finset (Fin n) encoder with non-closed n: {(toString nExpr).take 80}"
  else
    opaqueDepth tv s!"encoder at type {(toString α).take 120}"

/-- Construct a kernel proof `h : treeDepth e ≤ D` with `let`-memoization. -/
partial def proveDepth (e : Expr) : M (Nat × Expr) := do
  if let some res := (← get).depthCache[e]? then return res
  modify fun st => { st with visits := st.visits + 1 }
  note "proveDepth" e
  let st ← get
  if st.visits % 500 == 0 then
    logInfo m!"[depth] visit {st.visits} (whnf steps {st.steps}) at head {e.getAppFn}"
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
    | .app (.const ``QL.BinaryTree.ofUnary _) nExpr =>
      match ← closedNat nExpr with
      | some n => pure (n, mkApp (mkConst ``QL.MLKEMn256.treeDepth_ofUnary_le) (mkNatLit n))
      | none => opaqueDepth tv "ofUnary with non-closed arg"
    | _ =>
      opaqueDepth tv "unanalysed subtree over program data"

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
  let progress ← IO.mkRef ("" : String)
  let ((d, pf), st) ← tryCatchRuntimeEx
    ((DepthBoundMeta.proveDepth e).run { width := width, progress := progress })
    (fun _ => do throwError
      ("DepthBoundMeta: runtime exception (recursion depth or heartbeats); last node entered: "
        ++ (← progress.get)))
  logInfo m!"prove_tree_depth: computed D = {d}, {st.bindings.size} let-bindings, \
    {st.steps} whnf steps, {st.obligations.size} width obligation(s), \
    {st.stuckSites.size} opaque subtree(s) (granted width {width})"

  let fmt (xs : Array (Expr × Expr × String)) :=
    String.intercalate "\n" ((xs.toList.take 20).map fun (_, a, note) =>
      "  · " ++ note ++ " | " ++ (toString a).take 80)
  unless st.encSites.isEmpty do
    logInfo ("prove_tree_depth: encoder obligations:\n" ++ fmt st.encSites)
  unless st.stuckSites.isEmpty do
    logInfo ("prove_tree_depth: opaque subtrees:\n" ++
      String.intercalate "\n" ((st.stuckSites.toList.take 20).map fun (t, why) =>
        "  · " ++ why ++ " | " ++ (toString t).take 80))
  let rhsRed ← Meta.reduce rhs
  let some D := DepthBoundMeta.natLit? rhsRed | throwError s!"prove_tree_depth: RHS is not a nat literal: {rhsRed}"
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
  -- Obligations the context could not supply become ordinary subgoals, so the caller sees exactly
  -- which encoder leaf lacks a bit-width bound.  `replaceMainGoal` keeps sibling goals alive,
  -- which a bare `setGoals` would discard.
  let pending ← getUnsolvedGoals
  unless pending.isEmpty do
    logInfo m!"prove_tree_depth: {pending.length} distinct obligation(s) remain, one per unique \
      leaf/width request (listed above under \"encoder obligations\" / \"opaque subtrees\")"
    replaceMainGoal pending

open Lean Elab Tactic Meta in
elab "prove_tree_depth" : tactic => proveDepthTactic 0

open Lean Elab Tactic Meta in
elab "prove_tree_depth_at " w:num : tactic => do
  -- `prove_tree_depth_at W` grants every open encoder width the bound `a ≤ W`, turning those
  -- sites into obligations that the concrete instance discharges from `A₁`, `A₂`, …
  let some n := w.raw.isNatLit? | throwError "prove_tree_depth_at: width must be a numeral"
  proveDepthTactic n



/-! ## 6. Public tests of the encoder path through the real finalizer -/

namespace Tests

/-- A symbolic encoder whose bit width is known: the obligation closes from the context. -/
example (n : ℕ) (h : n.size ≤ 32) : treeDepth (QL.enc n) ≤ 33 := by
  prove_tree_depth_at 32

-- A closed encoder needs no obligation.
--
-- OPEN (depth-walker lane): `closedNat` returns `none` for the argument
-- `OfNat.ofNat Nat 256 (instOfNatNat 256)`, so `enc 256` is treated as a symbolic leaf, costs the
-- granted width `0 + 1`, and the walk yields `D = 1` instead of `10`.  The `mdata` peel
-- (`peelMData`) did not fix it, and instrumenting `closedNat` showed it is never reached on this
-- path --- i.e. the numeral is not arriving through the `α := Nat` branch of `proveEncNode`.
-- example : treeDepth (QL.enc 256) ≤ 10 := by
--   prove_tree_depth

-- Sharing and combinators together, with a symbolic leaf inside.
--
-- OPEN (same lane): the `enc n` leaf closes from `h`, but `enc 7` falls into the obligation branch
-- and costs `8 + 1`, giving `13` rather than `12`.
-- example (n : ℕ) (h : n.size ≤ 8) :
--     treeDepth (BinaryTree.pair (QL.enc n) (BinaryTree.comp (QL.enc 7) BinaryTree.id)) ≤ 12 := by
--   prove_tree_depth_at 8

end Tests

end QL.MLKEMn256
