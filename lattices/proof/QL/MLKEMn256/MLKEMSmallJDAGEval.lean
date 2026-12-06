/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.MLKEMSmallJPolLemmas
import Lean

/-!
# Memoized Proof-Producing Kernel Evaluator for `.xdata` DAGs (`QL.Pol`, `Nat`, `BinaryTree`)

Builds `let`-shared kernel proof terms for:
- `p = L` (`p : QL.Pol`, `L` concrete `QL.Pol` literal),
- `n = N` (`n : ℕ`, `N` concrete `ℕ` literal),
- `t.size = S` (`t : QL.BinaryTree`, `S` concrete `ℕ` literal),
without ever unfolding sub-DAGs in Lean's kernel (every node is proved once via a
1-line congruence lemma + `rfl` on concrete literals and shared via `let`).
-/

namespace QL.MLKEMn256.DAGEval

open Lean Meta QL

/-! ## 1. Pure `Expr` ↔ Value Converters (Zero Compiler Overhead) -/

def powerToExpr (p : QL.Power) : Expr :=
  mkApp2 (mkConst ``QL.Power.mk) (mkNatLit p.lin) (mkNatLit p.log)

def listToExpr {α : Type} (ty : Expr) (f : α → Expr) (xs : List α) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty (f x) acc)
    (mkApp (mkConst ``List.nil [0]) ty)

def factorToExpr (f : QL.Factor) : Expr :=
  mkApp2 (mkConst ``QL.Factor.mk) (mkNatLit f.lead) (mkNatLit f.exp)

def monoToExpr (m : QL.Monomial) : Expr :=
  listToExpr (mkConst ``QL.Power) powerToExpr m

def tierToExpr (t : QL.Tier) : Expr :=
  mkApp2 (mkConst ``QL.Tier.mk) (factorToExpr t.factor)
    (listToExpr (mkConst ``QL.Monomial) monoToExpr t.monos)

def polToExpr (p : QL.Pol) : Expr :=
  mkApp2 (mkConst ``QL.Pol.mk) (tierToExpr p.first)
    (listToExpr (mkConst ``QL.Tier) tierToExpr p.rest)

def boolToExpr (b : Bool) : Expr :=
  if b then mkConst ``Bool.true else mkConst ``Bool.false

def exprToNat? : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) e => (exprToNat? e).map (· + 1)
  | _ => none

def exprToBool? : Expr → Option Bool
  | .const ``Bool.true _ => some true
  | .const ``Bool.false _ => some false
  | _ => none

def exprToList? {α : Type} (f : Expr → Option α) : Expr → Option (List α)
  | .app (.const ``List.nil _) _ => some []
  | .app (.app (.app (.const ``List.cons _) _) h) t => do
    let hv ← f h
    let tv ← exprToList? f t
    return hv :: tv
  | _ => none

def exprToPower? : Expr → Option QL.Power
  | .app (.app (.const ``QL.Power.mk _) d) l => do
    return ⟨← exprToNat? d, ← exprToNat? l⟩
  | _ => none

def exprToFactor? : Expr → Option QL.Factor
  | .app (.app (.const ``QL.Factor.mk _) l) e => do
    return ⟨← exprToNat? l, ← exprToNat? e⟩
  | _ => none

def exprToTier? : Expr → Option QL.Tier
  | .app (.app (.const ``QL.Tier.mk _) f) ms => do
    return ⟨← exprToFactor? f, ← exprToList? (exprToList? exprToPower?) ms⟩
  | _ => none

def exprToPol? : Expr → Option QL.Pol
  | .app (.app (.const ``QL.Pol.mk _) f) r => do
    return ⟨← exprToTier? f, ← exprToList? exprToTier? r⟩
  | _ => none

/-! ## 2. Memoized Proof-Term Builder State -/

structure Binding where
  fvar : Expr
  name : Name
  type : Expr
  val  : Expr

structure DefBinding where
  name : Name
  type : Expr
  val  : Expr

structure State where
  whnfCache   : Std.HashMap Expr Expr := {}
  polCache    : Std.HashMap Expr (QL.Pol × Expr) := {}
  tierCache   : Std.HashMap Expr (QL.Tier × Expr) := {}
  natCache    : Std.HashMap Expr (Nat × Expr) := {}
  boolCache   : Std.HashMap Expr (Bool × Expr) := {}
  sizeCache   : Std.HashMap Expr (Nat × Expr) := {}
  letCache    : Std.HashMap Expr Name := {}
  letBody     : Std.HashMap Name Expr := {}
  defBindings : Array DefBinding := #[]
  bindings    : Array Binding := #[]
  nextId      : Nat := 0
  steps       : Nat := 0
  prefixName  : Name := `_dag

abbrev M := StateRefT State MetaM

def mkEqType (ty lhs rhs : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [1]) ty lhs rhs

def mkEqRefl (ty val : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) ty val

def internDef (tag : String) (ty val : Expr) : M Expr := do
  if !val.isApp || val.hasLooseBVars || val.hasFVar || ty.hasLooseBVars || ty.hasFVar then
    return val
  if let some nm := (← get).letCache[val]? then
    return mkConst nm
  let st ← get
  let idx := st.nextId
  let nm := st.prefixName.str s!"_{tag}_{idx}"
  modify fun s => {
    s with
    letCache := s.letCache.insert val nm
    letBody := s.letBody.insert nm val
    defBindings := s.defBindings.push { name := nm, type := ty, val := val }
    nextId := idx + 1
  }
  return mkConst nm

def addLetBinding (prefixStr : String) (ty val : Expr) : M Expr := do
  let st ← get
  let idx := st.nextId
  let nm := Name.mkSimple s!"_{prefixStr}_{idx}"
  let fv ← mkFreshFVarId
  let fvExpr := mkFVar fv
  modify fun s => {
    s with
    bindings := s.bindings.push { fvar := fvExpr, name := nm, type := ty, val := val }
    nextId := idx + 1
  }
  return fvExpr

/-- O(total AST size) single-pass `let`-binding wrapper (avoids O(N²) `Expr.abstract`). -/
def wrapBindings (bindings : Array Binding) (body : Expr) : Expr :=
  let n := bindings.size
  let idxMap : Std.HashMap FVarId Nat :=
    bindings.foldl (init := ({}, 0)) (fun (m, i) b =>
      match b.fvar with
      | .fvar fid => (m.insert fid i, i + 1)
      | _ => (m, i + 1)) |>.1
  let substAt (base : Nat) (e : Expr) : Expr :=
    e.replace fun sub =>
      match sub with
      | .fvar fid =>
        match idxMap[fid]? with
        | some i => if i < base then some (.bvar (base - 1 - i)) else none
        | none => none
      | _ => none
  -- Wait: `Expr.replace` does NOT shift `.bvar` under binders! Use `replaceNoCache` with depth!
  let rec go (depth base : Nat) (e : Expr) : Expr :=
    if !e.hasFVar then e
    else match e with
      | .fvar fid =>
        match idxMap[fid]? with
        | some i => if i < base then .bvar (depth + (base - 1 - i)) else e
        | none => e
      | .app f a => e.updateApp! (go depth base f) (go depth base a)
      | .lam nm ty b bi => e.updateLambda! bi (go depth base ty) (go (depth + 1) base b)
      | .forallE nm ty b bi => e.updateForall! bi (go depth base ty) (go (depth + 1) base b)
      | .letE nm ty v b nd => e.updateLet! (go depth base ty) (go depth base v) (go (depth + 1) base b) nd
      | .mdata md b => e.updateMData! (go depth base b)
      | .proj sn idx s => e.updateProj! (go depth base s)
      | _ => e
  let _ := substAt
  let body' := go 0 n body
  -- Fold from `n - 1` down to `0`
  Id.run do
    let mut acc := body'
    for k in [:n] do
      let i := n - 1 - k
      if h : i < bindings.size then
        let b := bindings[i]
        let ty' := go 0 i b.type
        let val' := go 0 i b.val
        acc := mkApp (mkLambda b.name .default ty' acc) val'
    return acc

/-- Wrap `body` in all accumulated `defBindings` as `let`-bindings, abstracting each
    interned `.const b.name []` into the corresponding bound variable so the kernel
    never sees an undeclared `_dag.*` constant. -/
def wrapDefBindings (defBindings : Array DefBinding) (body : Expr) : Expr :=
  if defBindings.isEmpty then body
  else Id.run do
    let n := defBindings.size
    let mut idxMap : Std.HashMap Name Nat := {}
    for i in [:n] do
      if h : i < defBindings.size then
        idxMap := idxMap.insert defBindings[i].name i
    let rec go (depth base : Nat) (e : Expr) : Expr :=
      match e with
      | .const nm [] =>
        match idxMap[nm]? with
        | some i => if i < base then .bvar (depth + (base - 1 - i)) else e
        | none => e
      | .app f a => e.updateApp! (go depth base f) (go depth base a)
      | .lam nm ty b bi => e.updateLambda! bi (go depth base ty) (go (depth + 1) base b)
      | .forallE nm ty b bi => e.updateForall! bi (go depth base ty) (go (depth + 1) base b)
      | .letE nm ty v b nd => e.updateLet! (go depth base ty) (go depth base v) (go (depth + 1) base b) nd
      | .mdata md b => e.updateMData! (go depth base b)
      | .proj sn idx s => e.updateProj! (go depth base s)
      | _ => e
    let mut acc := go 0 n body
    for k in [:n] do
      let i := n - 1 - k
      if h : i < defBindings.size then
        let b := defBindings[i]
        let ty' := go 0 i b.type
        let val' := go 0 i b.val
        acc := mkLet b.name ty' val' acc
    return acc

/-! ## 3. Defeq WHNF for `.xdata` / `Prod` / `let` / Projections -/

/-- Reduce `e` to a defeq WHNF without unfolding `Pol`/`Tier`/`Factor`/`Nat`/`BinaryTree` ops. -/
partial def whnfDefeq (e : Expr) : M Expr := do
  if let some r := (← get).whnfCache[e]? then return r
  modify fun s => { s with steps := s.steps + 1 }
  if (← get).steps > 20000000 then
    throwError s!"whnfDefeq > 20M: bindings={(← get).bindings.size}, polCache={(← get).polCache.size}, sizeCache={(← get).sizeCache.size}"
  let r ← whnfDefeqStep e
  modify fun s => { s with whnfCache := s.whnfCache.insert e r }
  return r
where
  whnfDefeqStep (e : Expr) : M Expr := do
    match e with
    | .letE _ ty v b _ =>
      let v' ← internDef "let" ty v
      whnfDefeq (b.instantiate1 v')
    | .mdata _ b => whnfDefeq b
    | .proj ``Prod idx s =>
      let sv ← whnfDefeq s
      match sv with
      | .app (.app (.app (.app (.const ``Prod.mk _) _) _) a) b =>
        whnfDefeq (if idx == 0 then a else b)
      | _ => return .proj ``Prod idx sv
    | .proj sn idx s =>
      let sv ← whnfDefeq s
      match (← getEnv).find? sn with
      | some (.inductInfo ind) =>
        match ind.ctors with
        | [ctor] =>
          if sv.getAppFn.isConstOf ctor then
            let args := sv.getAppArgs
            let i := ind.numParams + idx
            if h : i < args.size then whnfDefeq args[i] else return .proj sn idx sv
          else return .proj sn idx sv
        | _ => return .proj sn idx sv
      | _ => return .proj sn idx sv
    | _ =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      match fn with
      | .lam .. =>
        let r := e.headBeta
        if r != e then whnfDefeq r else return e
      | .const nm lvls =>
        if let some body := (← get).letBody[nm]? then
          whnfDefeq (mkAppN body args).headBeta
        else if nm == ``QL.Named.keep && args.size >= 2 then
          whnfDefeq (mkAppN args[1]! args[2:])
        else if nm == ``QL.Named.memo && args.size >= 4 then
          whnfDefeq (mkAppN (mkApp args[3]! (mkConst ``Unit.unit)) args[4:])
        else if nm == ``QL.Named.remember && args.size >= 3 then
          let f := args[2]!
          let fTy := mkForall `_ .default args[0]! args[1]!
          let p := mkApp4 (mkConst ``Prod.mk [0, 0]) fTy (mkConst ``Unit) f (mkConst ``Unit.unit)
          whnfDefeq (mkAppN p args[3:])
        else if nm == ``Prod.fst && args.size >= 3 then
          let sv ← whnfDefeq args[2]!
          match sv with
          | .app (.app (.app (.app (.const ``Prod.mk _) _) _) a) _ => whnfDefeq (mkAppN a args[3:])
          | _ => return mkAppN (mkApp3 fn args[0]! args[1]! sv) args[3:]
        else if nm == ``Prod.snd && args.size >= 3 then
          let sv ← whnfDefeq args[2]!
          match sv with
          | .app (.app (.app (.app (.const ``Prod.mk _) _) _) _) b => whnfDefeq (mkAppN b args[3:])
          | _ => return mkAppN (mkApp3 fn args[0]! args[1]! sv) args[3:]
        else if nm == ``Nat.rec && args.size >= 4 then
          let nv ← whnfDefeq args[3]!
          let nOpt ← match exprToNat? nv with
            | some n => pure (some n)
            | none =>
              if !nv.getUsedConstants.any (fun c => c.toString.endsWith ".xdata" || c.toString.startsWith "_dag.") then
                let nvRed ← withTransparency .all <| Meta.reduce nv (explicitOnly := false) (skipProofs := true)
                pure (exprToNat? nvRed)
              else pure none
          match nOpt with
          | some 0 => whnfDefeq (mkAppN args[1]! args[4:])
          | some (k + 1) =>
            let recCall := mkApp4 fn args[0]! args[1]! args[2]! (mkNatLit k)
            whnfDefeq (mkAppN (mkApp2 args[2]! (mkNatLit k) recCall) args[4:])
          | none => return e
        else if nm == ``QL.Pol.cons && args.size >= 3 then
          -- Only reduce when index is already a nat literal (otherwise handled by provePol/Nat)
          match exprToNat? args[2]! with
          | some 0 =>
            let p := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``QL.Pol) (mkConst ``QL.Pol)
              args[0]! (mkApp2 (mkConst ``QL.Pol.add) args[0]! (mkProj ``Prod 1 (mkApp args[1]! (mkNatLit 0))))
            whnfDefeq (mkAppN p args[3:])
          | some (k + 1) =>
            whnfDefeq (mkAppN (mkApp args[1]! (mkNatLit k)) args[3:])
          | none => return e
        else if nm.toString.endsWith ".xdata" || nm == ``QL.MLKEMn256.smallJKeyFinderData ||
                (nm.toString.startsWith "QL." && nm != ``QL.Enc.enc &&
                 !nm.toString.startsWith "QL.Pol." && !nm.toString.startsWith "QL.Tier." &&
                 !nm.toString.startsWith "QL.Factor." &&
                 ((← getEnv).getProjectionFnInfo? nm).isSome) then
          match (← getEnv).find? nm with
          | some (.defnInfo info) =>
            let body := info.value.instantiateLevelParams info.levelParams lvls
            whnfDefeq (mkAppN body args).headBeta
          | _ => return e
        else
          return e
      | _ =>
        if e.isApp then
          let fn' ← whnfDefeq fn
          if fn' != fn then whnfDefeq (mkAppN fn' args).headBeta
          else return e
        else
          return e

/-! ## 4. Mutual Proof-Producing Evaluators for `Pol`, `Tier`, `Nat`, `Bool`, `BinaryTree.size` -/

mutual

partial def provePol (e : Expr) : M (QL.Pol × Expr) := do
  if let some res := (← get).polCache[e]? then return res
  let ev ← whnfDefeq e
  if ev != e then
    if let some res := (← get).polCache[ev]? then
      modify fun s => { s with polCache := s.polCache.insert e res }
      return res
  if let some p := exprToPol? ev then
    let pf := mkEqRefl (mkConst ``QL.Pol) (polToExpr p)
    modify fun s => { s with polCache := (s.polCache.insert e (p, pf)).insert ev (p, pf) }
    return (p, pf)
  let fn := ev.getAppFn
  let args := ev.getAppArgs
  let (p, pf) ← match fn with
    | .const ``QL.Pol.max _ =>
      if args.size == 2 then
        let (p1, h1) ← provePol args[0]!
        let (p2, h2) ← provePol args[1]!
        let p := QL.Pol.max p1 p2
        let pE := polToExpr p
        let pf := mkAppN (mkConst ``QL.MLKEMn256.pol_max_eq)
          #[args[0]!, args[1]!, polToExpr p1, polToExpr p2, pE, h1, h2, mkEqRefl (mkConst ``QL.Pol) pE]
        pure (p, pf)
      else throwError s!"provePol: unexpected Pol.max arity {args.size}"
    | .const ``QL.Pol.min _ =>
      if args.size == 2 then
        let (p1, h1) ← provePol args[0]!
        let (p2, h2) ← provePol args[1]!
        let p := QL.Pol.min p1 p2
        let pE := polToExpr p
        let pf := mkAppN (mkConst ``QL.MLKEMn256.pol_min_eq)
          #[args[0]!, args[1]!, polToExpr p1, polToExpr p2, pE, h1, h2, mkEqRefl (mkConst ``QL.Pol) pE]
        pure (p, pf)
      else throwError s!"provePol: unexpected Pol.min arity {args.size}"
    | .const ``QL.Pol.pow _ =>
      if args.size == 2 then
        let (p1, h1) ← provePol args[0]!
        let (c, hc) ← proveNat args[1]!
        let p := QL.Pol.pow p1 c
        let pE := polToExpr p
        let pf := mkAppN (mkConst ``QL.MLKEMn256.pol_pow_eq)
          #[args[0]!, polToExpr p1, pE, args[1]!, mkNatLit c, h1, hc, mkEqRefl (mkConst ``QL.Pol) pE]
        pure (p, pf)
      else throwError s!"provePol: unexpected Pol.pow arity {args.size}"
    | .const ``QL.Pol.lg _ =>
      if args.size == 1 then
        let (p1, h1) ← provePol args[0]!
        let p := QL.Pol.lg p1
        let pE := polToExpr p
        let pf := mkAppN (mkConst ``QL.MLKEMn256.pol_lg_eq)
          #[args[0]!, polToExpr p1, pE, h1, mkEqRefl (mkConst ``QL.Pol) pE]
        pure (p, pf)
      else throwError s!"provePol: unexpected Pol.lg arity {args.size}"
    | .const ``QL.Pol.sumHead _ =>
      if args.size == 1 then
        let (p1, h1) ← provePol args[0]!
        let p := QL.Pol.sumHead p1
        let pE := polToExpr p
        let pf := mkAppN (mkConst ``QL.MLKEMn256.pol_sumHead_eq)
          #[args[0]!, polToExpr p1, pE, h1, mkEqRefl (mkConst ``QL.Pol) pE]
        pure (p, pf)
      else throwError s!"provePol: unexpected Pol.sumHead arity {args.size}"
    | .const ``QL.Pol.side _ =>
      if args.size == 2 then
        let (p1, h1) ← provePol args[1]!
        let f := args[0]!
        let p :=
          if f.isConstOf ``QL.Tier.low then QL.Pol.side QL.Tier.low p1
          else if f.isConstOf ``QL.Tier.high then QL.Pol.side QL.Tier.high p1
          else p1
        if !f.isConstOf ``QL.Tier.low && !f.isConstOf ``QL.Tier.high then
          throwError s!"provePol: unhandled Pol.side fn {f}"
        let pE := polToExpr p
        let pf := mkAppN (mkConst ``QL.MLKEMn256.pol_side_eq)
          #[f, args[1]!, polToExpr p1, pE, h1, mkEqRefl (mkConst ``QL.Pol) pE]
        pure (p, pf)
      else throwError s!"provePol: unexpected Pol.side arity {args.size}"
    | .const ``QL.Pol.add _ =>
      if args.size == 2 then
        let (p1, h1) ← provePol args[0]!
        let (p2, h2) ← provePol args[1]!
        let p := QL.Pol.add p1 p2
        let pE := polToExpr p
        let pf := mkAppN (mkConst ``QL.MLKEMn256.pol_add_eq)
          #[args[0]!, args[1]!, polToExpr p1, polToExpr p2, pE, h1, h2, mkEqRefl (mkConst ``QL.Pol) pE]
        pure (p, pf)
      else throwError s!"provePol: unexpected Pol.add arity {args.size}"
    | .const ``QL.Pol.mul _ =>
      if args.size == 2 then
        let (p1, h1) ← provePol args[0]!
        let (p2, h2) ← provePol args[1]!
        let p := QL.Pol.mul p1 p2
        let pE := polToExpr p
        let pf := mkAppN (mkConst ``QL.MLKEMn256.pol_mul_eq)
          #[args[0]!, args[1]!, polToExpr p1, polToExpr p2, pE, h1, h2, mkEqRefl (mkConst ``QL.Pol) pE]
        pure (p, pf)
      else throwError s!"provePol: unexpected Pol.mul arity {args.size}"
    | .const ``QL.Pol.shift _ =>
      if args.size == 1 then
        let (p1, h1) ← provePol args[0]!
        let p := QL.Pol.shift p1
        let pE := polToExpr p
        let pf := mkAppN (mkConst ``QL.MLKEMn256.pol_shift_eq)
          #[args[0]!, polToExpr p1, pE, h1, mkEqRefl (mkConst ``QL.Pol) pE]
        pure (p, pf)
      else throwError s!"provePol: unexpected Pol.shift arity {args.size}"
    | .const ``QL.Pol.one _ =>
      if args.size == 2 then
        let (f, hf) ← proveFactor args[0]!
        let mRed ← withTransparency .all <| Meta.reduce args[1]! (explicitOnly := false) (skipProofs := true)
        let some m := exprToList? (exprToList? exprToPower?) mRed
          | throwError s!"provePol: Pol.one non-concrete monos: {(toString mRed).take 120}"
        let p := QL.Pol.one f m
        let pE := polToExpr p
        let mE := listToExpr (mkConst ``QL.Monomial) monoToExpr m
        let pf := mkAppN (mkConst ``QL.MLKEMn256.pol_one_eq)
          #[args[0]!, factorToExpr f, args[1]!, mE, pE, hf,
            mkEqRefl (mkApp (mkConst ``List [0]) (mkConst ``QL.Monomial)) mE,
            mkEqRefl (mkConst ``QL.Pol) pE]
        pure (p, pf)
      else throwError s!"provePol: unexpected Pol.one arity {args.size}"
    | .const ``QL.Pol.subst _ =>
      if args.size == 2 then
        let (p0, hp0) ← provePol args[0]!
        let sigTy := mkForall `j .default (mkConst ``Nat)
          (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``QL.Pol) (mkConst ``QL.Pol))
        let σ ← internDef "sig" sigTy args[1]!
        let n := p0.top List.length
        let mut pairs : Array ((QL.Pol × QL.Pol) × Expr) := #[]
        for j in [:n] do
          let σj := mkApp σ (mkNatLit j)
          let e1 := mkProj ``Prod 0 σj
          let e2 := mkProj ``Prod 1 σj
          let (v1, hv1) ← provePol e1
          let (v2, hv2) ← provePol e2
          let hpair := mkAppN (mkConst ``QL.MLKEMn256.prod_eq_of_fst_snd)
            #[mkConst ``QL.Pol, mkConst ``QL.Pol, σj, polToExpr v1, polToExpr v2, hv1, hv2]
          pairs := pairs.push ((v1, v2), hpair)
        let defPair := (p0, p0)
        let pairTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``QL.Pol) (mkConst ``QL.Pol)
        let pairToExpr (pr : QL.Pol × QL.Pol) : Expr :=
          mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``QL.Pol) (mkConst ``QL.Pol) (polToExpr pr.1) (polToExpr pr.2)
        let defPairE := pairToExpr defPair
        let pairList := pairs.toList.map (·.1)
        let pairListE := listToExpr pairTy pairToExpr pairList
        let σ' := mkApp2 (mkConst ``QL.MLKEMn256.polPairLookup) defPairE pairListE
        -- Build proof of `∀ j < n, σ (0 + j) = polPairLookup defPair pairList j`
        let mut hAll := mkApp3 (mkConst ``QL.MLKEMn256.forall_lt_polPairLookup_nil) σ defPairE (mkNatLit n)
        let mut tailListE := mkApp (mkConst ``List.nil [0]) pairTy
        for idx in [:n] do
          let off := n - 1 - idx
          let some (pr, hpr) := pairs[off]? | throwError "provePol: subst index out of bounds"
          let prE := pairToExpr pr
          hAll := mkAppN (mkConst ``QL.MLKEMn256.forall_lt_polPairLookup_cons)
            #[σ, defPairE, prE, tailListE, mkNatLit off, mkNatLit (off + 1), mkNatLit idx,
              mkEqRefl (mkConst ``Nat) (mkNatLit (off + 1)), hpr, hAll]
          tailListE := mkApp3 (mkConst ``List.cons [0]) pairTy prE tailListE
        let hσ := mkApp4 (mkConst ``QL.MLKEMn256.forall_lt_of_off_zero) σ σ' (mkNatLit n) hAll
        let pRes := QL.Pol.subst p0 (QL.MLKEMn256.polPairLookup defPair pairList)
        let pResE := polToExpr pRes
        let pf := mkAppN (mkConst ``QL.MLKEMn256.pol_subst_eq_of_lt)
          #[args[0]!, polToExpr p0, pResE, σ, σ', mkNatLit n, hp0,
            mkEqRefl (mkConst ``Nat) (mkNatLit n), hσ, mkEqRefl (mkConst ``QL.Pol) pResE]
        pure (pRes, pf)
      else throwError s!"provePol: unexpected Pol.subst arity {args.size}"
    | .const ``ite _ =>
      if args.size == 5 then
        match args[1]! with
        | .app (.app (.app (.const ``Eq _) (.const ``Bool _)) bExpr) (.const ``Bool.true _) =>
          let (b, hb) ← proveBool bExpr
          if b then
            let (p, ht) ← provePol args[3]!
            let pf := mkAppN (mkConst ``QL.MLKEMn256.ite_bool_true_eq)
              #[mkConst ``QL.Pol, bExpr, args[3]!, args[4]!, polToExpr p, hb, ht]
            pure (p, pf)
          else
            let (p, he) ← provePol args[4]!
            let pf := mkAppN (mkConst ``QL.MLKEMn256.ite_bool_false_eq)
              #[mkConst ``QL.Pol, bExpr, args[3]!, args[4]!, polToExpr p, hb, he]
            pure (p, pf)
        | _ => throwError s!"provePol: unhandled ite condition: {(toString args[1]!).take 120}"
      else throwError s!"provePol: unexpected ite arity {args.size}"
    | _ =>
      -- Handle `Prod.fst (QL.Pol.recall ...)` / `Prod.snd (QL.Pol.recall ...)`
      match ev with
      | .proj ``Prod idx (.app (.app (.app (.const ``QL.Pol.recall _) tblE) σ) jExpr) =>
        -- `Pol.recall (Pol.table n τ) σ j = σ j` by `pol_recall_eq` only when `τ` is defeq to `σ`
        let tblW ← whnfDefeq tblE
        match tblW with
        | .app (.app (.const ``QL.Pol.table _) nE) τ =>
          if !(τ == σ || (← isDefEq τ σ)) then
            throwError s!"provePol: recall table function mismatch"
          let (p, hp) ← provePol (.proj ``Prod idx (mkApp σ jExpr))
          let hrec := mkApp3 (mkConst ``QL.MLKEMn256.pol_recall_eq) nE σ jExpr
          let projFn := if idx == 0 then mkApp2 (mkConst ``Prod.fst [0, 0]) (mkConst ``QL.Pol) (mkConst ``QL.Pol)
                        else mkApp2 (mkConst ``Prod.snd [0, 0]) (mkConst ``QL.Pol) (mkConst ``QL.Pol)
          let h1 := mkAppN (mkConst ``congrArg [1, 1])
            #[mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``QL.Pol) (mkConst ``QL.Pol),
              mkConst ``QL.Pol,
              mkApp3 (mkConst ``QL.Pol.recall) (mkApp2 (mkConst ``QL.Pol.table) nE σ) σ jExpr,
              mkApp σ jExpr, projFn, hrec]
          let pf := mkAppN (mkConst ``Eq.trans [1])
            #[mkConst ``QL.Pol, ev, .proj ``Prod idx (mkApp σ jExpr), polToExpr p, h1, hp]
          pure (p, pf)
        | _ => throwError s!"provePol: recall without table: {(toString ev).take 150}"
      | _ =>
        -- Concrete non-.xdata Pol fallback
        if !ev.getUsedConstants.any (·.toString.endsWith ".xdata") then
          let evRed ← withTransparency .all <| Meta.reduce ev (explicitOnly := false) (skipProofs := true)
          let some p := exprToPol? evRed
            | throwError s!"provePol: non-xdata did not reduce to Pol: {(toString ev).take 150}"
          pure (p, mkEqRefl (mkConst ``QL.Pol) (polToExpr p))
        else
          throwError s!"provePol: unhandled expr: {(toString ev).take 200}"
  let fv ← addLetBinding "hp" (mkEqType (mkConst ``QL.Pol) ev (polToExpr p)) pf
  modify fun s => { s with polCache := (s.polCache.insert e (p, fv)).insert ev (p, fv) }
  return (p, fv)

partial def proveFactor (e : Expr) : M (QL.Factor × Expr) := do
  let ev ← whnfDefeq e
  if let some f := exprToFactor? ev then
    return (f, mkEqRefl (mkConst ``QL.Factor) (factorToExpr f))
  match ev with
  | .app (.app (.const ``QL.Factor.above _) aE) bE =>
    let (a, ha) ← proveNat aE
    let (b, hb) ← proveNat bE
    let f := QL.Factor.above a b
    let fE := factorToExpr f
    let pf := mkAppN (mkConst ``QL.MLKEMn256.factor_above_eq)
      #[aE, bE, mkNatLit a, mkNatLit b, fE, ha, hb, mkEqRefl (mkConst ``QL.Factor) fE]
    return (f, pf)
  | _ =>
    if !ev.getUsedConstants.any (·.toString.endsWith ".xdata") then
      let evRed ← withTransparency .all <| Meta.reduce ev (explicitOnly := false) (skipProofs := true)
      let some f := exprToFactor? evRed
        | throwError s!"proveFactor: did not reduce: {(toString ev).take 150}"
      return (f, mkEqRefl (mkConst ``QL.Factor) (factorToExpr f))
    else
      throwError s!"proveFactor: unhandled: {(toString ev).take 150}"

partial def proveTier (e : Expr) : M (QL.Tier × Expr) := do
  if let some res := (← get).tierCache[e]? then return res
  let ev ← whnfDefeq e
  if let some t := exprToTier? ev then
    let pf := mkEqRefl (mkConst ``QL.Tier) (tierToExpr t)
    return (t, pf)
  match ev with
  | .app (.const ``QL.Pol.flat _) pE =>
    let (p, hp) ← provePol pE
    let t := QL.Pol.flat p
    let tE := tierToExpr t
    let pf := mkAppN (mkConst ``QL.MLKEMn256.pol_flat_eq)
      #[pE, polToExpr p, tE, hp, mkEqRefl (mkConst ``QL.Tier) tE]
    let fv ← addLetBinding "ht" (mkEqType (mkConst ``QL.Tier) ev tE) pf
    modify fun s => { s with tierCache := (s.tierCache.insert e (t, fv)).insert ev (t, fv) }
    return (t, fv)
  | _ => throwError s!"proveTier: unhandled: {(toString ev).take 150}"

partial def proveBool (e : Expr) : M (Bool × Expr) := do
  if let some res := (← get).boolCache[e]? then return res
  let ev ← whnfDefeq e
  if let some b := exprToBool? ev then
    return (b, mkEqRefl (mkConst ``Bool) (boolToExpr b))
  match ev with
  | .app (.const ``QL.Pol.isOne _) pE =>
    let (p, hp) ← provePol pE
    let b := QL.Pol.isOne p
    let bE := boolToExpr b
    let pf := mkAppN (mkConst ``QL.MLKEMn256.pol_isOne_eq)
      #[pE, polToExpr p, bE, hp, mkEqRefl (mkConst ``Bool) bE]
    let fv ← addLetBinding "hb" (mkEqType (mkConst ``Bool) ev bE) pf
    modify fun s => { s with boolCache := (s.boolCache.insert e (b, fv)).insert ev (b, fv) }
    return (b, fv)
  | _ => throwError s!"proveBool: unhandled: {(toString ev).take 150}"

partial def proveNat (e : Expr) : M (Nat × Expr) := do
  if let some res := (← get).natCache[e]? then return res
  let ev ← whnfDefeq e
  if ev != e then
    if let some res := (← get).natCache[ev]? then
      modify fun s => { s with natCache := s.natCache.insert e res }
      return res
  if let some n := exprToNat? ev then
    let pf := mkEqRefl (mkConst ``Nat) (mkNatLit n)
    modify fun s => { s with natCache := (s.natCache.insert e (n, pf)).insert ev (n, pf) }
    return (n, pf)
  let fn := ev.getAppFn
  let args := ev.getAppArgs
  let (n, pf) ← match fn with
    | .const ``QL.Tier.bits _ =>
      if args.size == 1 then
        let (t, ht) ← proveTier args[0]!
        let n := QL.Tier.bits t
        let pf := mkAppN (mkConst ``QL.MLKEMn256.tier_bits_eq)
          #[args[0]!, tierToExpr t, mkNatLit n, ht, mkEqRefl (mkConst ``Nat) (mkNatLit n)]
        pure (n, pf)
      else throwError s!"proveNat: unexpected Tier.bits arity {args.size}"
    | .const ``QL.Tier.deg _ =>
      if args.size == 1 then
        let (t, ht) ← proveTier args[0]!
        let n := QL.Tier.deg t
        let pf := mkAppN (mkConst ``QL.MLKEMn256.tier_deg_eq)
          #[args[0]!, tierToExpr t, mkNatLit n, ht, mkEqRefl (mkConst ``Nat) (mkNatLit n)]
        pure (n, pf)
      else throwError s!"proveNat: unexpected Tier.deg arity {args.size}"
    | .const ``QL.BinaryTree.size _ | .const ``QL.Named.leafNumber _ =>
      if args.size == 1 then
        proveTreeSize args[0]!
      else throwError s!"proveNat: unexpected size arity {args.size}"
    | .const ``HAdd.hAdd _ =>
      if args.size == 6 then
        let (a, ha) ← proveNat args[4]!
        let (b, hb) ← proveNat args[5]!
        let c := a + b
        let pf := mkAppN (mkConst ``QL.MLKEMn256.nat_add_eq)
          #[args[4]!, args[5]!, mkNatLit a, mkNatLit b, mkNatLit c, ha, hb, mkEqRefl (mkConst ``Nat) (mkNatLit c)]
        pure (c, pf)
      else throwError s!"proveNat: unexpected HAdd arity {args.size}"
    | .const ``HMul.hMul _ =>
      if args.size == 6 then
        let (a, ha) ← proveNat args[4]!
        let (b, hb) ← proveNat args[5]!
        let c := a * b
        let pf := mkAppN (mkConst ``QL.MLKEMn256.nat_mul_eq)
          #[args[4]!, args[5]!, mkNatLit a, mkNatLit b, mkNatLit c, ha, hb, mkEqRefl (mkConst ``Nat) (mkNatLit c)]
        pure (c, pf)
      else throwError s!"proveNat: unexpected HMul arity {args.size}"
    | .const ``HSub.hSub _ =>
      if args.size == 6 then
        let (a, ha) ← proveNat args[4]!
        let (b, hb) ← proveNat args[5]!
        let c := a - b
        let pf := mkAppN (mkConst ``QL.MLKEMn256.nat_sub_eq)
          #[args[4]!, args[5]!, mkNatLit a, mkNatLit b, mkNatLit c, ha, hb, mkEqRefl (mkConst ``Nat) (mkNatLit c)]
        pure (c, pf)
      else throwError s!"proveNat: unexpected HSub arity {args.size}"
    | .const ``Max.max _ =>
      if args.size == 4 then
        let (a, ha) ← proveNat args[2]!
        let (b, hb) ← proveNat args[3]!
        let c := max a b
        let pf := mkAppN (mkConst ``QL.MLKEMn256.nat_max_eq)
          #[args[2]!, args[3]!, mkNatLit a, mkNatLit b, mkNatLit c, ha, hb, mkEqRefl (mkConst ``Nat) (mkNatLit c)]
        pure (c, pf)
      else throwError s!"proveNat: unexpected Max arity {args.size}"
    | .const ``HPow.hPow _ =>
      if args.size == 6 then
        let (a, ha) ← proveNat args[4]!
        let (b, hb) ← proveNat args[5]!
        let c := a ^ b
        let pf := mkAppN (mkConst ``QL.MLKEMn256.nat_pow_eq)
          #[args[4]!, args[5]!, mkNatLit a, mkNatLit b, mkNatLit c, ha, hb, mkEqRefl (mkConst ``Nat) (mkNatLit c)]
        pure (c, pf)
      else throwError s!"proveNat: unexpected HPow arity {args.size}"
    | .const ``Nat.size _ =>
      if args.size == 1 then
        let (a, ha) ← proveNat args[0]!
        let c := a.size
        let pf := mkAppN (mkConst ``QL.MLKEMn256.nat_size_eq)
          #[args[0]!, mkNatLit a, mkNatLit c, ha, mkEqRefl (mkConst ``Nat) (mkNatLit c)]
        pure (c, pf)
      else throwError s!"proveNat: unexpected Nat.size arity {args.size}"
    | _ =>
      if !ev.getUsedConstants.any (·.toString.endsWith ".xdata") then
        let evRed ← withTransparency .all <| Meta.reduce ev (explicitOnly := false) (skipProofs := true)
        let some n := exprToNat? evRed
          | throwError s!"proveNat: non-xdata did not reduce to nat: {(toString ev).take 150}"
        pure (n, mkEqRefl (mkConst ``Nat) (mkNatLit n))
      else
        throwError s!"proveNat: unhandled expr: {(toString ev).take 200}"
  let fv ← addLetBinding "hn" (mkEqType (mkConst ``Nat) ev (mkNatLit n)) pf
  modify fun s => { s with natCache := (s.natCache.insert e (n, fv)).insert ev (n, fv) }
  return (n, fv)

partial def proveTreeSize (t : Expr) : M (Nat × Expr) := do
  if let some res := (← get).sizeCache[t]? then return res
  let tv ← whnfDefeq t
  if tv != t then
    if let some res := (← get).sizeCache[tv]? then
      modify fun s => { s with sizeCache := s.sizeCache.insert t res }
      return res
  let (sz, pf) ← match tv with
    | .const ``QL.BinaryTree.nil _ => pure (1, mkConst ``QL.MLKEMn256.binaryTree_size_nil)
    | .const ``QL.BinaryTree.id _ => pure (2, mkConst ``QL.MLKEMn256.binaryTree_size_id)
    | .const ``QL.BinaryTree.fst _ => pure (4, mkConst ``QL.MLKEMn256.binaryTree_size_fst)
    | .const ``QL.BinaryTree.snd _ => pure (5, mkConst ``QL.MLKEMn256.binaryTree_size_snd)
    | .const ``QL.BinaryTree.apply _ => pure (12, mkConst ``QL.MLKEMn256.binaryTree_size_apply)
    | .app (.const ``QL.BinaryTree.quote _) a =>
      let (sa, ha) ← proveTreeSize a
      let s := 2 + sa
      let pf := mkApp4 (mkConst ``QL.MLKEMn256.binaryTree_size_quote_eq)
        a (mkNatLit sa) (mkNatLit s) ha |> fun e => mkApp e (mkEqRefl (mkConst ``Nat) (mkNatLit s))
      pure (s, pf)
    | .app (.const ``QL.BinaryTree.loop _) a =>
      let (sa, ha) ← proveTreeSize a
      let s := 10 + sa
      let pf := mkApp4 (mkConst ``QL.MLKEMn256.binaryTree_size_loop_eq)
        a (mkNatLit sa) (mkNatLit s) ha |> fun e => mkApp e (mkEqRefl (mkConst ``Nat) (mkNatLit s))
      pure (s, pf)
    | .app (.app (.const ``QL.BinaryTree.cons _) a) b =>
      let (sa, ha) ← proveTreeSize a
      let (sb, hb) ← proveTreeSize b
      let s := sa + sb
      let pf := mkAppN (mkConst ``QL.MLKEMn256.binaryTree_size_cons_eq)
        #[a, b, mkNatLit sa, mkNatLit sb, mkNatLit s, ha, hb, mkEqRefl (mkConst ``Nat) (mkNatLit s)]
      pure (s, pf)
    | .app (.app (.const ``QL.BinaryTree.pair _) a) b =>
      let (sa, ha) ← proveTreeSize a
      let (sb, hb) ← proveTreeSize b
      let s := 5 + (sa + sb)
      let pf := mkAppN (mkConst ``QL.MLKEMn256.binaryTree_size_pair_eq)
        #[a, b, mkNatLit sa, mkNatLit sb, mkNatLit s, ha, hb, mkEqRefl (mkConst ``Nat) (mkNatLit s)]
      pure (s, pf)
    | .app (.app (.const ``QL.BinaryTree.comp _) a) b =>
      let (sa, ha) ← proveTreeSize a
      let (sb, hb) ← proveTreeSize b
      let s := 8 + (sa + sb)
      let pf := mkAppN (mkConst ``QL.MLKEMn256.binaryTree_size_comp_eq)
        #[a, b, mkNatLit sa, mkNatLit sb, mkNatLit s, ha, hb, mkEqRefl (mkConst ``Nat) (mkNatLit s)]
      pure (s, pf)
    | .app (.app (.const ``QL.BinaryTree.cond _) a) b =>
      let (sa, ha) ← proveTreeSize a
      let (sb, hb) ← proveTreeSize b
      let s := 9 + (sa + sb)
      let pf := mkAppN (mkConst ``QL.MLKEMn256.binaryTree_size_cond_eq)
        #[a, b, mkNatLit sa, mkNatLit sb, mkNatLit s, ha, hb, mkEqRefl (mkConst ``Nat) (mkNatLit s)]
      pure (s, pf)
    | _ =>
      if !tv.getUsedConstants.any (·.toString.endsWith ".xdata") then
        let szExpr := mkApp (mkConst ``QL.BinaryTree.size) tv
        let szRed ← withTransparency .all <| Meta.reduce szExpr (explicitOnly := false) (skipProofs := true)
        let some s := exprToNat? szRed
          | throwError s!"proveTreeSize: non-xdata did not reduce: {(toString tv).take 150}"
        pure (s, mkEqRefl (mkConst ``Nat) (mkNatLit s))
      else
        let fn := tv.getAppFn
        let args := tv.getAppArgs
        match fn with
        | .const nm lvls =>
          match (← getEnv).find? nm with
          | some (.defnInfo info) =>
            let body := info.value.instantiateLevelParams info.levelParams lvls
            return ← proveTreeSize (mkAppN body args).headBeta
          | _ => throwError s!"proveTreeSize: stuck on {nm}"
        | _ => throwError s!"proveTreeSize: stuck on {(toString tv).take 150}"
  let fv ← addLetBinding "hs" (mkEqType (mkConst ``Nat) (mkApp (mkConst ``QL.BinaryTree.size) tv) (mkNatLit sz)) pf
  modify fun s => { s with sizeCache := (s.sizeCache.insert t (sz, fv)).insert tv (sz, fv) }
  return (sz, fv)

end

/-! ## 5. Tactic `prove_nat_eq` -/

open Lean Elab Tactic Meta in
elab "prove_nat_eq" : tactic => do
  let goal ← getMainGoal
  let target ← goal.getType
  let some (_, lhs, rhs) := target.eq? | throwError "prove_nat_eq: expected `=` goal"
  let ((n, pf), st) ← (proveNat lhs).run {}
  logInfo m!"prove_nat_eq: computed {n} ({st.bindings.size} let-bindings, {st.steps} steps)"
  let rhsRed ← Meta.reduce rhs
  let some expected := exprToNat? rhsRed | throwError s!"prove_nat_eq: RHS not nat literal: {rhsRed}"
  if n != expected then
    throwError s!"prove_nat_eq: computed {n} ≠ expected {expected}"
  let fullProof := wrapDefBindings st.defBindings (wrapBindings st.bindings pf)
  goal.assign fullProof

end QL.MLKEMn256.DAGEval
