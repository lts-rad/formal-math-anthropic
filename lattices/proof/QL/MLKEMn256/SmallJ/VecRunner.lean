/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.VecPolStep
import QL.MLKEMn256.SmallJ.FastRunner
import QL.MLKEMn256.SmallJ.ABoundsRunner

/-!
# Per-Variable Vector Log-Degree Proof Engine (`VecRunner`)

Mirrors `PolEvalMeta` + `FastRunnerMeta`, replacing scalar `LogSummary` / `LogSubstLe`
with per-variable `VecLogSummary` / `VecSubstLe` (`VecLogTight` + `VecPolStep`).

Eliminates cross-variable degree collapse across `Ctx.Bounds.toOver`, `PBd.of_ext`,
`Ctx.Unary.ext`, and `Ctx.Unary.cons` — collapsing `E1, E2` from `24.7M` down to `O(10^3–10^4)`
and `treeDepth` from `1.1 × 10^14` down to `O(10^4)` — strictly outside `proof/QL/P01/`.

Exports tactics:
- `prove_smallJ_depth_vec`
- `prove_smallJ_nat_pow_vec`
- `prove_smallJ_nat_pow_pair_vec`
-/

namespace QL.MLKEMn256

open QL QL.BinaryTree

namespace VecRunnerMeta

open Lean Meta DepthCoreMeta PolEvalMeta FastRunnerMeta

/-! ## 1. `VecLogSummary` Literal Expr Builders & State -/

def boolTrueRefl : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

def mkOptNatExpr : Option Nat → Expr
  | none => mkApp (mkConst ``Option.none [0]) (mkConst ``Nat)
  | some n => mkApp2 (mkConst ``Option.some [0]) (mkConst ``Nat) (mkNatLit n)

def mkListOptNatExpr (xs : List (Option Nat)) : Expr :=
  let ty := mkApp (mkConst ``Option [0]) (mkConst ``Nat)
  xs.foldr (fun o acc => mkApp3 (mkConst ``List.cons [0]) ty (mkOptNatExpr o) acc)
    (mkApp (mkConst ``List.nil [0]) ty)

def mkVecSummaryExpr (s : VecLogSummary) : Expr :=
  mkApp6 (mkConst ``VecLogSummary.mk)
    (mkNatLit s.eb)
    (mkNatLit s.width)
    (mkListOptNatExpr s.degs)
    (mkListOptNatExpr s.tails)
    (mkNatLit s.count)
    (mkNatLit s.tiers)

def mkVecPairExpr (p : VecLogSummary × VecLogSummary) : Expr :=
  mkApp4 (mkConst ``Prod.mk [0, 0])
    (mkConst ``VecLogSummary) (mkConst ``VecLogSummary)
    (mkVecSummaryExpr p.1) (mkVecSummaryExpr p.2)

def mkVecEntryListExpr (es : List (VecLogSummary × VecLogSummary)) : Expr :=
  let ty := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``VecLogSummary) (mkConst ``VecLogSummary)
  es.foldr (fun p acc => mkApp3 (mkConst ``List.cons [0]) ty (mkVecPairExpr p) acc)
    (mkApp (mkConst ``List.nil [0]) ty)

def mkVecLogPolLeType (p : Expr) (s : VecLogSummary) : Expr :=
  mkApp2 (mkConst ``VecLogPolLe) p (mkVecSummaryExpr s)

def mkVecSubstLeType (σ : Expr) (es : List (VecLogSummary × VecLogSummary)) : Expr :=
  mkApp2 (mkConst ``VecSubstLe) σ (mkVecEntryListExpr es)

def mkVecPair2LeType (x : Expr) (s1 s2 : VecLogSummary) : Expr :=
  mkApp3 (mkConst ``VecLogPolPair2Le) x (mkVecSummaryExpr s1) (mkVecSummaryExpr s2)

structure VecState where
  vPolCache        : Std.HashMap Expr (VecLogSummary × Expr) := {}
  vSubstCache      : Std.HashMap (Expr × Nat) (List (VecLogSummary × VecLogSummary) × Expr) := {}
  vPairCache       : Std.HashMap Expr (VecLogSummary × VecLogSummary × Expr) := {}
  vUnaryPolCache   : Std.HashMap (Expr × VecLogSummary) (VecLogSummary × VecLogSummary × Expr) := {}
  vNatCache        : Std.HashMap Expr (Nat × Expr) := {}
  vUnaryDepthCache : Std.HashMap (Expr × VecLogSummary) (Nat × Expr) := {}
  vSumCache        : Std.HashMap VecLogSummary Expr := {}
  vListCache       : Std.HashMap (List (VecLogSummary × VecLogSummary)) Expr := {}
  vPolNodes        : Nat := 0
  vSubstNodes      : Nat := 0
  vNatNodes        : Nat := 0

abbrev VecM := ReaderT (IO.Ref VecState) PolM

def emitEntry (pfx : String) (ty val : Expr) : PolM Expr := do
  let fid ← mkFreshFVarId
  let fv := mkFVar fid
  modify fun st =>
    let idx := st.nextPfId
    { st with
      entries := st.entries.push { fvar := fid, name := Name.mkSimple s!"{pfx}_{idx}", type := ty, val := val }
      nextPfId := idx + 1 }
  return fv

/-- Heap-share `VecLogSummary` literals via `vSumCache` (zero extra `let` binders, `hasFVar = false`
so `wrapLiveBindingsDepthOnly` skips them in O(1) and keeps peak RSS ~13 GB). -/
def getVecSum (s : VecLogSummary) : VecM Expr := do
  if let some e := (← (← read).get).vSumCache[s]? then return e
  let lit := mkVecSummaryExpr s
  (← read).modify fun st => { st with vSumCache := st.vSumCache.insert s lit }
  return lit

/-- Heap-share small lists (`length ≤ 2`) and `let`-intern larger `List (VecLogSummary × VecLogSummary)`
values (`length ≥ 3`) so `emitted` stays well below `2^20` while keeping kernel ASTs tiny. -/
def getVecList (es : List (VecLogSummary × VecLogSummary)) : VecM Expr := do
  let ty := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``VecLogSummary) (mkConst ``VecLogSummary)
  if es.isEmpty then return mkApp (mkConst ``List.nil [0]) ty
  if let some e := (← (← read).get).vListCache[es]? then return e
  let mut acc := mkApp (mkConst ``List.nil [0]) ty
  for p in es.reverse do
    let e1 ← getVecSum p.1
    let e2 ← getVecSum p.2
    let pExpr := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``VecLogSummary) (mkConst ``VecLogSummary) e1 e2
    acc := mkApp3 (mkConst ``List.cons [0]) ty pExpr acc
  let res ←
    if es.length < 3 then pure acc
    else
      let listTy := mkApp (mkConst ``List [0]) ty
      liftM (emitEntry "_vel" listTy acc)
  (← read).modify fun st => { st with vListCache := st.vListCache.insert es res }
  return res

def emitVPolProof (p : Expr) (s : VecLogSummary) (pf : Expr) : VecM (VecLogSummary × Expr) := do
  let sExpr ← getVecSum s
  let fv ← liftM (emitEntry "_vp" (mkApp2 (mkConst ``VecLogPolLe) p sExpr) pf)
  (← read).modify fun st => { st with vPolCache := st.vPolCache.insert p (s, fv) }
  return (s, fv)

def emitVSubstProof (σ : Expr) (w : Nat) (es : List (VecLogSummary × VecLogSummary)) (pf : Expr) :
    VecM (List (VecLogSummary × VecLogSummary) × Expr) := do
  let esExpr ← getVecList es
  let fv ← liftM (emitEntry "_vs" (mkApp2 (mkConst ``VecSubstLe) σ esExpr) pf)
  (← read).modify fun st => { st with vSubstCache := st.vSubstCache.insert (σ, w) (es, fv) }
  return (es, fv)

def emitVPairProof (x : Expr) (s1 s2 : VecLogSummary) (pf : Expr) :
    VecM (VecLogSummary × VecLogSummary × Expr) := do
  let s1E ← getVecSum s1
  let s2E ← getVecSum s2
  let fv ← liftM (emitEntry "_vpr" (mkApp3 (mkConst ``VecLogPolPair2Le) x s1E s2E) pf)
  (← read).modify fun st => { st with vPairCache := st.vPairCache.insert x (s1, s2, fv) }
  return (s1, s2, fv)

def emitVUnaryPolProof (h : Expr) (s s1 s2 : VecLogSummary) (pf : Expr) :
    VecM (VecLogSummary × VecLogSummary × Expr) := do
  let sE ← getVecSum s
  let s1E ← getVecSum s1
  let s2E ← getVecSum s2
  let ty :=
    mkForall `q .default (mkConst ``QL.Pol) <|
    mkForall `hq .default (mkApp2 (mkConst ``VecLogPolLe) (mkBVar 0) sE) <|
    mkApp3 (mkConst ``VecLogPolPair2Le) (mkApp h (mkBVar 1)) s1E s2E
  let fv ← liftM (emitEntry "_vup" ty pf)
  (← read).modify fun st => { st with vUnaryPolCache := st.vUnaryPolCache.insert (h, s) (s1, s2, fv) }
  return (s1, s2, fv)

def emitVNatProof (e : Expr) (ek : Nat) (pf : Expr) : VecM (Nat × Expr) := do
  let rhs := mkNatPow2 ek
  let ty := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) e rhs
  let fv ← liftM (emitEntry "_vn" ty pf)
  (← read).modify fun st => { st with vNatCache := st.vNatCache.insert e (ek, fv) }
  return (ek, fv)

def emitVUnaryDepthProof (vecRef : IO.Ref VecState) (h : Expr) (s : VecLogSummary) (dOut : Nat) (pf : Expr) :
    DepthCoreMeta.M (Nat × Expr) := do
  let ty :=
    mkForall `q .default (mkConst ``QL.Pol) <|
    mkForall `hq .default (mkVecLogPolLeType (mkBVar 0) s) <|
    mkApp2 (mkConst ``TreeDepthOf) (mkApp h (mkBVar 1)) (mkNatLit dOut)
  let fid ← mkFreshFVarId
  let fv := mkFVar fid
  modify fun st =>
    let idx := st.nextPfId
    { st with
      entries := st.entries.push { fvar := fid, name := Name.mkSimple s!"_vud_{idx}", type := ty, val := pf }
      nextPfId := idx + 1 }
  vecRef.modify fun st => { st with vUnaryDepthCache := st.vUnaryDepthCache.insert (h, s) (dOut, fv) }
  return (dOut, fv)

/-! ## 2. Closed Monomial List Parser for Exact `Pol.one` Bounds -/

partial def parseClosedPower? (e : Expr) : PolM (Option (Nat × Nat)) := do
  let ev ← PolEvalMeta.expandSynth 64 (← whnfPol e)
  if let some n := natLit? ev then
    return some (n, 0)
  let fn := ev.getAppFn
  let args := ev.getAppArgs
  if fn.isConstOf ``QL.Power.mk && args.size == 2 then
    match ← evalSmallClosedNat? args[0]!, ← evalSmallClosedNat? args[1]! with
    | some a, some b => return some (a, b)
    | _, _ => return none
  else if fn.isConstOf ``QL.Power.digits && args.size == 0 then
    return some (0, 1)
  else
    match ← evalSmallClosedNat? (mkApp (mkConst ``QL.Power.lin) ev),
          ← evalSmallClosedNat? (mkApp (mkConst ``QL.Power.log) ev) with
    | some a, some b => return some (a, b)
    | _, _ => return none

partial def parseClosedPowerList? (e : Expr) : PolM (Option (List (Nat × Nat))) := do
  let ev ← whnfPol e
  let fn := ev.getAppFn
  let args := ev.getAppArgs
  if fn.isConstOf ``List.nil then return some []
  else if fn.isConstOf ``List.cons && args.size == 3 then
    match ← parseClosedPower? args[1]!, ← parseClosedPowerList? args[2]! with
    | some p, some r => return some (p :: r)
    | _, _ => return none
  else return none

partial def parseClosedMonomialList? (e : Expr) : PolM (Option (List (List (Nat × Nat)))) := do
  let ev ← whnfPol e
  let fn := ev.getAppFn
  let args := ev.getAppArgs
  if fn.isConstOf ``List.nil then return some []
  else if fn.isConstOf ``List.cons && args.size == 3 then
    match ← parseClosedPowerList? args[1]!, ← parseClosedMonomialList? args[2]! with
    | some m, some r => return some (m :: r)
    | _, _ => return none
  else return none

def vecSummaryOfMonos (eb : Nat) (ms : List (List (Nat × Nat))) : VecLogSummary := Id.run do
  let mut maxW : Nat := 0
  let mut degs : Array (Option Nat) := #[]
  let mut tails : Array (Option Nat) := #[]
  for a in ms do
    maxW := max maxW a.length
    for idx in [:a.length] do
      let (ln, lg) := a.getD idx (0, 0)
      let d := ln + lg
      if d > 0 then
        let ed := Nat.size (d - 1)
        if idx + 1 == a.length then
          while tails.size <= idx do tails := tails.push none
          tails := tails.set! idx (optMax tails[idx]! (some ed))
        else
          while degs.size <= idx do degs := degs.push none
          degs := degs.set! idx (optMax degs[idx]! (some ed))
  return ⟨eb, maxW, trimOpt degs.toList, trimOpt tails.toList, ms.length, 1⟩

/-! ## 3. Core Mutual Per-Variable Vector Engine -/

mutual

partial def runDepthInVec (t : Expr) : VecM (Nat × Expr) := do
  let vecRef ← read
  let stP0 ← liftM (get : PolM PolEvalMeta.State)
  if let some (.const d, pf) := stP0.depthCache[t]? then
    return (d, pf)
  let dc := stP0.depthCalls + 1
  if dc ≤ 10 || dc % 500 == 0 then
    let stV ← vecRef.get
    traceLog s!"[runDepthInVec #{dc}] vPolNodes={stV.vPolNodes} depthCache={stP0.depthCache.size} head={t.getAppFn}"
  let oldEntries := stP0.entries
  let dCache := stP0.depthCache
  let dWhnf := stP0.depthWhnfCache
  let fDef := stP0.fvarDef
  let v2f := stP0.valToFVar
  let nextV := stP0.nextValId
  liftM ((set ({} : PolEvalMeta.State)) : PolM Unit)
  let polRef ← IO.mkRef { stP0 with
    entries := #[],
    fvarDef := {},
    valToFVar := {},
    depthCache := {},
    depthWhnfCache := {},
    depthCalls := dc,
    extraStopPol := stP0.extraStopPol }
  let ((b, pfD), stD) ← (DepthCoreMeta.proveDepthCore boundaryStop (vecBoundaryHook polRef vecRef) t
      (some (depthExpose polRef))).run
    { fvarDef := fDef,
      valToFVar := v2f,
      nextValId := nextV,
      depthCache := dCache,
      whnfCache := dWhnf }
  let stP1 ← polRef.get
  polRef.set {}
  liftM ((set { stP1 with
    entries := oldEntries ++ stD.entries,
    fvarDef := stD.fvarDef,
    valToFVar := stD.valToFVar,
    nextValId := stD.nextValId,
    depthCache := stD.depthCache,
    depthWhnfCache := stD.whnfCache }) : PolM Unit)
  match b with
  | .const d => return (d, pfD)
  | .param _ => throwError "runDepthInVec: unexpected param depth for {t}"

partial def proveVecDepthUnaryAt (polRef : IO.Ref PolEvalMeta.State) (vecRef : IO.Ref VecState)
    (h : Expr) (s : VecLogSummary) : DepthCoreMeta.M (Nat × Expr) := do
  if let some res := (← vecRef.get).vUnaryDepthCache[(h, s)]? then return res
  let (hv, heq?) ← whnfDepthWithEq polRef boundaryStop h
  let sExpr := mkVecSummaryExpr s
  let wrapResult (dOut : Nat) (fvHv : Expr) : DepthCoreMeta.M (Nat × Expr) := do
    match heq? with
    | none =>
      if hv != h then
        vecRef.modify fun st => { st with vUnaryDepthCache := st.vUnaryDepthCache.insert (h, s) (dOut, fvHv) }
      return (dOut, fvHv)
    | some heq =>
      let pfH := mkApp6 (mkConst ``treeDepthOf_unary_of_eq_vec) h hv sExpr (mkNatLit dOut) heq fvHv
      emitVUnaryDepthProof vecRef h s dOut pfH
  if hv != h then
    if let some (dOut, fvHv) := (← vecRef.get).vUnaryDepthCache[(hv, s)]? then
      return ← wrapResult dOut fvHv
  let fn := hv.getAppFn
  let args := hv.getAppArgs
  let (dOut, fvHv) ←
    if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata && args.size == 1 then
      let d0 := args[0]!
      let (b0, pf0) ← proveDepthCore boundaryStop (vecBoundaryHook polRef vecRef) (.proj ``Prod 0 (.proj ``Prod 0 d0))
        (some (depthExpose polRef))
      let d0Val ← match b0 with
        | .const d => pure d
        | .param _ => throwError "proveVecDepthUnaryAt: param d0"
      let pf0 := mkApp3 (mkConst ``td_fst11_of_proj11) d0 (mkNatLit d0Val) pf0
      let ls := s.toLogSummary
      let dOut := logUnaryOfSzBound d0Val ls
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkVecLogPolLeType (mkBVar 0) s) <|
        mkApp6 (mkConst ``treeDepthOf_unary_of_sz_log_le) d0 (mkBVar 1) (mkNatLit d0Val)
          (mkLogSummaryExpr ls) pf0 (mkApp3 (mkConst ``VecLogPolLe.toLogPolLe) (mkBVar 1) sExpr (mkBVar 0))
      emitVUnaryDepthProof vecRef hv s dOut pf
    else if fn.isConstOf unaryDgsParsName && args.size == 0 then
      let ls := s.toLogSummary
      let dOut := logUnaryDgsParsBound ls
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkVecLogPolLeType (mkBVar 0) s) <|
        mkApp3 (mkConst ``treeDepthOf_unary_dgsPars_log_le) (mkBVar 1) (mkLogSummaryExpr ls)
          (mkApp3 (mkConst ``VecLogPolLe.toLogPolLe) (mkBVar 1) sExpr (mkBVar 0))
      emitVUnaryDepthProof vecRef hv s dOut pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata && args.size == 1 then
      let h' := args[0]!
      let (dH, hh') ← proveVecDepthUnaryAt polRef vecRef h' s
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkVecLogPolLeType (mkBVar 0) s) <|
        mkApp4 (mkConst ``treeDepthOf_unary_sub_le) h' (mkBVar 1) (mkNatLit dH)
          (mkApp2 hh' (mkBVar 1) (mkBVar 0))
      emitVUnaryDepthProof vecRef hv s dH pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata && args.size == 1 then
      let h' := args[0]!
      let sArg := vExtArgCap s
      let (dH, hh') ← proveVecDepthUnaryAt polRef vecRef h' sArg
      let dOut := Nat.add (fastMax dH (Nat.add s.headEd 105)) 200
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkVecLogPolLeType (mkBVar 0) s) <|
        mkApp6 (mkConst ``treeDepthOf_unary_ext_vec_at) h' (mkBVar 1) sExpr (mkNatLit dH) (mkBVar 0) hh'
      emitVUnaryDepthProof vecRef hv s dOut pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata && args.size == 1 then
      let h' := args[0]!
      let sSub := vConsSelfCap s
      let sArg := vExtArgCap sSub
      let (dH, hh') ← proveVecDepthUnaryAt polRef vecRef h' sArg
      let dOut := Nat.add (fastMax dH (Nat.add sSub.headEd 105)) 212
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkVecLogPolLeType (mkBVar 0) s) <|
        mkApp6 (mkConst ``treeDepthOf_unary_cons_vec_at) h' (mkBVar 1) sExpr (mkNatLit dH) (mkBVar 0) hh'
      emitVUnaryDepthProof vecRef hv s dOut pf
    else match hv with
      | .lam _ _ body _ =>
        let rec zetaBody : Expr → Expr
          | .letE _ _ v b _ => zetaBody (b.instantiate1 v)
          | .mdata _ b => zetaBody b
          | e => e
        let zb := zetaBody body
        if zb.isApp && zb.appArg! == .bvar 0 && !zb.appFn!.hasLooseBVar 0 then
          proveVecDepthUnaryAt polRef vecRef zb.appFn! s
        else if zb.getAppFn.isConstOf `QL.Named.Library.Poly.QL.PolyU.le.xdata && zb.getAppNumArgs == 2 then
          let arg0 := zb.getAppArgs[0]!
          let cExpr := zb.getAppArgs[1]!
          if arg0.isApp && arg0.appArg! == .bvar 0 && !arg0.appFn!.hasLooseBVar 0 && !cExpr.hasLooseBVar 0 then
            let h' := arg0.appFn!
            let (bc, pfc) ← proveDepthCore boundaryStop (vecBoundaryHook polRef vecRef) (.proj ``Prod 0 (.proj ``Prod 0 cExpr))
              (some (depthExpose polRef))
            let dc ← match bc with | .const d => pure d | .param _ => throwError "proveVecDepthUnaryAt: param dc"
            let pfc := mkApp3 (mkConst ``td_fst11_of_proj11_ctx) cExpr (mkNatLit dc) pfc
            let (dH, hh') ← proveVecDepthUnaryAt polRef vecRef h' s
            let dOut := Nat.add (fastMax 7 (Nat.add (fastMax dc dH) 1)) 1
            let pf :=
              mkLambda `q .default (mkConst ``QL.Pol) <|
              mkLambda `hq .default (mkVecLogPolLeType (mkBVar 0) s) <|
              mkAppN (mkConst ``treeDepthOf_unary_polyU_le_vec_at)
                #[h', cExpr, mkBVar 1, sExpr, mkNatLit dc, mkNatLit dH, pfc, mkBVar 0, hh']
            emitVUnaryDepthProof vecRef hv s dOut pf
          else throwError "proveVecDepthUnaryAt: unhandled PolyU.le lambda: {zb}"
        else if zb.getAppFn.isConstOf `QL.Named.Library.Poly.QL.PolyU.of_bd.xdata && zb.getAppNumArgs == 2 then
          let a1 := zb.getAppArgs[0]!
          let a2 := zb.getAppArgs[1]!
          match matchProdProj? a1, matchProdProj? a2 with
          | some (0, .app f1 (.bvar 0)), some (1, .app f2 (.bvar 0)) =>
            if f1 == f2 && !f1.hasLooseBVar 0 then
              let fv ← whnfCBN (fun nm => boundaryStop nm || nm == `QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata) f1
              if fv.getAppFn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata && fv.getAppNumArgs == 3 then
                let hx := fv.getAppArgs[0]!
                let hy := fv.getAppArgs[1]!
                let hz := fv.getAppArgs[2]!
                let (bx, pfx) ← proveDepthCore boundaryStop (vecBoundaryHook polRef vecRef) (.proj ``Prod 0 (.proj ``Prod 0 hx)) (some (depthExpose polRef))
                let (by_, pfy) ← proveDepthCore boundaryStop (vecBoundaryHook polRef vecRef) (.proj ``Prod 0 (.proj ``Prod 0 hy)) (some (depthExpose polRef))
                let (bz, pfz) ← proveDepthCore boundaryStop (vecBoundaryHook polRef vecRef) (.proj ``Prod 0 (.proj ``Prod 0 hz)) (some (depthExpose polRef))
                let dx ← match bx with | .const d => pure d | .param _ => throwError "proveVecDepthUnaryAt: param dx"
                let dy ← match by_ with | .const d => pure d | .param _ => throwError "proveVecDepthUnaryAt: param dy"
                let dz ← match bz with | .const d => pure d | .param _ => throwError "proveVecDepthUnaryAt: param dz"
                let pfx := mkApp3 (mkConst ``td_fst11_of_proj11) hx (mkNatLit dx) pfx
                let pfy := mkApp3 (mkConst ``td_fst11_of_proj11) hy (mkNatLit dy) pfy
                let pfz := mkApp3 (mkConst ``td_fst11_of_proj11) hz (mkNatLit dz) pfz
                let ls := s.toLogSummary
                let dOut := logUnaryThreeBinaryBound dx dy dz ls
                let pf :=
                  mkLambda `q .default (mkConst ``QL.Pol) <|
                  mkLambda `hq .default (mkVecLogPolLeType (mkBVar 0) s) <|
                  mkAppN (mkConst ``treeDepthOf_of_bd_three_binary_log_le)
                    #[hx, hy, hz, mkBVar 1, mkNatLit dx, mkNatLit dy, mkNatLit dz, mkLogSummaryExpr ls,
                      pfx, pfy, pfz, mkApp3 (mkConst ``VecLogPolLe.toLogPolLe) (mkBVar 1) sExpr (mkBVar 0)]
                emitVUnaryDepthProof vecRef hv s dOut pf
              else throwError "proveVecDepthUnaryAt: unhandled of_bd inner fn: {fv}"
            else throwError "proveVecDepthUnaryAt: unhandled of_bd lambda: {zb}"
          | _, _ => throwError "proveVecDepthUnaryAt: unhandled of_bd args: {zb}"
        else throwError "proveVecDepthUnaryAt: unhandled lambda: {hv}"
      | _ => throwError "proveVecDepthUnaryAt: unhandled base: {hv}"
  wrapResult dOut fvHv

partial def vecBoundaryHook (polRef : IO.Ref PolEvalMeta.State) (vecRef : IO.Ref VecState) (tv : Expr) :
    DepthCoreMeta.M (Option (Bound × Expr)) := do
  if tv.getAppFn.isConstOf ``QL.Enc.enc && tv.getAppNumArgs >= 3 then
    let args := tv.getAppArgs
    let α ← DepthCoreMeta.expandSynth 128 args[0]!
    if α.isConstOf ``Nat then
      let a := args[2]!
      if (natLit? a).isSome then return none
      let (ea, ha) ← runPolInDepth polRef ((proveVecNatLogBound a).run vecRef)
      let pf := mkApp3 (mkConst ``td_enc_nat_of_le_pow) a (mkNatLit ea) ha
      return some (.const (ea + 2), pf)
    else
      let aV ← DepthCoreMeta.whnfCBN boundaryStop args[2]!
      if let some d := matchPolValList? aV then
        let (s, hP) ← runPolInDepth polRef ((proveVecPol d).run vecRef)
        let ls := s.toLogSummary
        let bound := ls.tiers + max 19 (max (ls.eb + 4) (ls.count + ls.ed + 14))
        let hLog := mkApp3 (mkConst ``VecLogPolLe.toLogPolLe) d (mkVecSummaryExpr s) hP
        let pf := mkApp3 (mkConst ``td_enc_pol_val_list_spread_log) d (mkLogSummaryExpr ls) hLog
        return some (.const bound, pf)
  if let some nm := tv.getAppFn.constName? then
    if nm.toString.endsWith ".ifNil" then
      if let some (.defnInfo info) := (← getEnv).find? nm then
        let lvls := match tv.getAppFn with | .const _ ls => ls | _ => []
        let body := info.value.instantiateLevelParams info.levelParams lvls
        let args := tv.getAppArgs
        let next ← if body.isLambda && args.size > 0 then DepthCoreMeta.cbnHeadBeta body args else pure (mkAppN body args)
        let res ← proveDepthCore boundaryStop (vecBoundaryHook polRef vecRef) next (some (depthExpose polRef))
        return some res
  match matchProdProj? tv with
  | some (0, outer) =>
    let (ov, heqOuter?) ← whnfDepthWithEq polRef boundaryStop outer
    match matchProdProj? ov with
    | some (0, inner) =>
      let (iv, heqInner?) ← whnfDepthWithEq polRef boundaryStop inner
      let tvRaw := match tv.consumeMData with | .proj ``Prod 0 _ => true | _ => false
      let ovRaw := match ov.consumeMData with | .proj ``Prod 0 _ => true | _ => false
      let wrapPairEq (d : Nat) (pf : Expr) : DepthCoreMeta.M (Option (Bound × Expr)) := do
        let dExpr := mkNatLit d
        let pfOv := match tvRaw, ovRaw with
          | true, true =>
            let p0 := mkApp3 (mkConst ``td_proj11_of_fst11) iv dExpr pf
            match heqInner? with
            | none => p0
            | some heq => mkApp5 (mkConst ``treeDepth_of_pair_eq) inner iv dExpr heq p0
          | true, false =>
            let p0 := mkApp3 (mkConst ``td_proj1_fst_of_fst11) iv dExpr pf
            match heqInner? with
            | none => p0
            | some heq => mkApp5 (mkConst ``treeDepth_of_proj1_fst_eq) inner iv dExpr heq p0
          | false, true =>
            let p0 := mkApp3 (mkConst ``td_fst_proj1_of_fst11) iv dExpr pf
            match heqInner? with
            | none => p0
            | some heq => mkApp5 (mkConst ``treeDepth_of_fst_proj1_eq) inner iv dExpr heq p0
          | false, false =>
            match heqInner? with
            | none => pf
            | some heq => mkApp5 (mkConst ``treeDepth_of_fst11_eq) inner iv dExpr heq pf
        let pfTv := match heqOuter? with
          | none => pfOv
          | some heqO =>
            if tvRaw then mkApp5 (mkConst ``treeDepth_of_proj1_eq) outer ov dExpr heqO pfOv
            else mkApp5 (mkConst ``treeDepth_of_fst_eq) outer ov dExpr heqO pfOv
        return some (.const d, pfTv)
      let fn := iv.getAppFn
      let args := iv.getAppArgs
      if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata && args.size == 1 then
        let c := args[0]!
        let (ec, hc) ← runPolInDepth polRef ((proveVecNatLogBound c).run vecRef)
        let d := ec + 89
        let pf := mkApp3 (mkConst ``treeDepth_un_const_xcore_of_le_pow) c (mkNatLit ec) hc
        wrapPairEq d pf
      else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata && args.size == 1 then
        let k := args[0]!
        let (ek, hk) ← runPolInDepth polRef ((proveVecNatLogBound k).run vecRef)
        let d := ek + 105
        let pf := mkApp3 (mkConst ``treeDepth_un_pow_xcore_of_le_pow) k (mkNatLit ek) hk
        wrapPairEq d pf
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata && args.size == 1 then
        let dPol := args[0]!
        let (s, hd) ← runPolInDepth polRef ((proveVecPol dPol).run vecRef)
        let ls := s.toLogSummary
        let d := logPolValHole ls + 400
        let hdLog := mkApp3 (mkConst ``VecLogPolLe.toLogPolLe) dPol (mkVecSummaryExpr s) hd
        let pf := mkApp3 (mkConst ``treeDepth_pol_val_xcore_log_le) dPol (mkLogSummaryExpr ls) hdLog
        wrapPairEq d pf
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata && args.size == 2 then
        let d0 := args[0]!
        let p := args[1]!
        let (b0, pf0) ← proveDepthCore boundaryStop (vecBoundaryHook polRef vecRef) (.proj ``Prod 0 (.proj ``Prod 0 d0))
          (some (depthExpose polRef))
        let d0Val ← match b0 with | .const d => pure d | .param _ => throwError "vecBoundaryHook: param d0"
        let pf0 := mkApp3 (mkConst ``td_fst11_of_proj11) d0 (mkNatLit d0Val) pf0
        let (s, hp) ← runPolInDepth polRef ((proveVecPol p).run vecRef)
        let ls := s.toLogSummary
        let d := logUnaryOfSzBound d0Val ls
        let hpLog := mkApp3 (mkConst ``VecLogPolLe.toLogPolLe) p (mkVecSummaryExpr s) hp
        let pf := mkApp6 (mkConst ``treeDepth_unary_of_sz_log_le) d0 p (mkNatLit d0Val) (mkLogSummaryExpr ls) pf0 hpLog
        wrapPairEq d pf
      else if fn.isConstOf unaryDgsParsName && args.size == 1 then
        let p := args[0]!
        let (s, hp) ← runPolInDepth polRef ((proveVecPol p).run vecRef)
        let ls := s.toLogSummary
        let d := logUnaryDgsParsBound ls
        let hpLog := mkApp3 (mkConst ``VecLogPolLe.toLogPolLe) p (mkVecSummaryExpr s) hp
        let pf := mkApp3 (mkConst ``treeDepth_unary_dgsPars_log_le) p (mkLogSummaryExpr ls) hpLog
        wrapPairEq d pf
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata && args.size == 2 then
        let h := args[0]!
        let p := args[1]!
        let (s, hp) ← runPolInDepth polRef ((proveVecPol p).run vecRef)
        let (d, hh) ← proveVecDepthUnaryAt polRef vecRef h s
        let pf := mkApp4 (mkConst ``treeDepth_unary_sub_le) h p (mkNatLit d) (.proj ``TreeDepthOf 0 (mkApp2 hh p hp))
        wrapPairEq d pf
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata && args.size == 2 then
        let h := args[0]!
        let p := args[1]!
        let (s, hp) ← runPolInDepth polRef ((proveVecPol p).run vecRef)
        let sArg := vExtArgCap s
        let (dH, hh) ← proveVecDepthUnaryAt polRef vecRef h sArg
        let d := Nat.add (fastMax dH (Nat.add s.headEd 105)) 200
        let pfOf := mkApp6 (mkConst ``treeDepthOf_unary_ext_vec_at) h p (mkVecSummaryExpr s) (mkNatLit dH) hp hh
        wrapPairEq d (.proj ``TreeDepthOf 0 pfOf)
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata && args.size == 2 then
        let h := args[0]!
        let p := args[1]!
        let (s, hp) ← runPolInDepth polRef ((proveVecPol p).run vecRef)
        let sSub := vConsSelfCap s
        let sArg := vExtArgCap sSub
        let (dH, hh) ← proveVecDepthUnaryAt polRef vecRef h sArg
        let d := Nat.add (fastMax dH (Nat.add sSub.headEd 105)) 212
        let pfOf := mkApp6 (mkConst ``treeDepthOf_unary_cons_vec_at) h p (mkVecSummaryExpr s) (mkNatLit dH) hp hh
        wrapPairEq d (.proj ``TreeDepthOf 0 pfOf)
      else return none
    | _ => return none
  | _ => return none

partial def proveVecNatLogBound (e : Expr) : VecM (Nat × Expr) := do
  if let some res := (← (← read).get).vNatCache[e]? then return res
  (← read).modify fun st => { st with vNatNodes := st.vNatNodes + 1 }
  let (tv, heq?) ← liftM (whnfPolWithEq e true (some (mkConst ``Nat, Lean.Level.one)))
  let wrapNat (res : Nat × Expr) : VecM (Nat × Expr) := do
    match heq? with
    | none =>
      if tv != e then
        (← read).modify fun st => { st with vNatCache := st.vNatCache.insert e res }
      return res
    | some heq =>
      let (ek, hTv) := res
      let pfE := mkApp5 (mkConst ``nat_le_pow_of_eq) e tv (mkNatLit ek) heq hTv
      emitVNatProof e ek pfE
  if tv != e then
    if let some res := (← (← read).get).vNatCache[tv]? then
      return ← wrapNat res
  let (ek, pf) ← do
    if let some n := natLit? tv then
      let k := Nat.size n
      pure (k, mkNatLitLePow2Proof n k)
    else
      let fn := tv.getAppFn
      let args := tv.getAppArgs
      if fn.isConstOf ``QL.Named.keep && args.size == 2 then
        let (ea, pfa) ← proveVecNatLogBound args[1]!
        pure (ea, mkApp3 (mkConst ``nat_le_pow_of_keep) args[1]! (mkNatLit ea) pfa)
      else if fn.isConstOf ``QL.Const.Ca && args.size == 0 then
        pure (880, mkConst ``const_Ca_le_pow)
      else if (fn.isConstOf ``Nat.add && args.size == 2) ||
         (fn.isConstOf ``HAdd.hAdd && args.size == 6) then
        let a := if fn.isConstOf ``Nat.add then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.add then args[1]! else args[5]!
        let (ea, pfa) ← proveVecNatLogBound a
        let (eb, pfb) ← proveVecNatLogBound b
        let ek := Nat.add (fastMax ea eb) 1
        pure (ek, mkAppN (mkConst ``nat_add_le_pow_to)
          #[a, b, mkNatLit ea, mkNatLit eb, mkNatLit ek, pfa, pfb, boolTrueRefl])
      else if fn.isConstOf ``Nat.succ && args.size == 1 then
        let a := args[0]!
        let (ea, pfa) ← proveVecNatLogBound a
        let ek := Nat.add ea 1
        pure (ek, mkApp5 (mkConst ``nat_succ_le_pow_to) a (mkNatLit ea) (mkNatLit ek) pfa boolTrueRefl)
      else if (fn.isConstOf ``Nat.mul && args.size == 2) ||
              (fn.isConstOf ``HMul.hMul && args.size == 6) then
        let a := if fn.isConstOf ``Nat.mul then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.mul then args[1]! else args[5]!
        let (ea, pfa) ← proveVecNatLogBound a
        let (eb, pfb) ← proveVecNatLogBound b
        let ek := Nat.add ea eb
        pure (ek, mkAppN (mkConst ``nat_mul_le_pow_to)
          #[a, b, mkNatLit ea, mkNatLit eb, mkNatLit ek, pfa, pfb, boolTrueRefl])
      else if (fn.isConstOf ``Nat.sub && args.size == 2) ||
              (fn.isConstOf ``HSub.hSub && args.size == 6) then
        let a := if fn.isConstOf ``Nat.sub then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.sub then args[1]! else args[5]!
        let (ea, pfa) ← proveVecNatLogBound a
        pure (ea, mkApp4 (mkConst ``nat_sub_le_pow) a b (mkNatLit ea) pfa)
      else if (fn.isConstOf ``Nat.div && args.size == 2) ||
              (fn.isConstOf ``HDiv.hDiv && args.size == 6) then
        let a := if fn.isConstOf ``Nat.div then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.div then args[1]! else args[5]!
        let (ea, pfa) ← proveVecNatLogBound a
        pure (ea, mkApp4 (mkConst ``nat_div_le_pow) a b (mkNatLit ea) pfa)
      else if (fn.isConstOf ``Nat.mod && args.size == 2) ||
              (fn.isConstOf ``HMod.hMod && args.size == 6) then
        let a := if fn.isConstOf ``Nat.mod then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.mod then args[1]! else args[5]!
        let (ea, pfa) ← proveVecNatLogBound a
        pure (ea, mkApp4 (mkConst ``nat_mod_le_pow) a b (mkNatLit ea) pfa)
      else if (fn.isConstOf ``Nat.max && args.size == 2) ||
              (fn.isConstOf ``Max.max && args.size == 4) then
        let a := if fn.isConstOf ``Nat.max then args[0]! else args[2]!
        let b := if fn.isConstOf ``Nat.max then args[1]! else args[3]!
        let (ea, pfa) ← proveVecNatLogBound a
        let (eb, pfb) ← proveVecNatLogBound b
        let ek := fastMax ea eb
        pure (ek, mkAppN (mkConst ``nat_max_le_pow_to)
          #[a, b, mkNatLit ea, mkNatLit eb, mkNatLit ek, pfa, pfb, boolTrueRefl])
      else if (fn.isConstOf ``Nat.min && args.size == 2) ||
              (fn.isConstOf ``Min.min && args.size == 4) then
        let a := if fn.isConstOf ``Nat.min then args[0]! else args[2]!
        let b := if fn.isConstOf ``Nat.min then args[1]! else args[3]!
        let (ea, pfa) ← proveVecNatLogBound a
        let (eb, pfb) ← proveVecNatLogBound b
        let ek := cond (Nat.ble ea eb) ea eb
        pure (ek, mkAppN (mkConst ``nat_min_le_pow_to)
          #[a, b, mkNatLit ea, mkNatLit eb, mkNatLit ek, pfa, pfb, boolTrueRefl])
      else if (fn.isConstOf ``Nat.pow && args.size == 2) ||
              (fn.isConstOf ``HPow.hPow && args.size == 6) then
        let a := if fn.isConstOf ``Nat.pow then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.pow then args[1]! else args[5]!
        match ← liftM (evalSmallClosedNat? b) with
        | some bLit =>
          if natLit? a == some 2 then
            let lem := if fn.isConstOf ``Nat.pow then ``nat_pow2_le_pow_to else ``nat_hpow2_le_pow_to
            pure (bLit, mkApp3 (mkConst lem) b (mkNatLit bLit) boolTrueRefl)
          else
            let (ea, pfa) ← proveVecNatLogBound a
            let ek := Nat.mul ea bLit
            pure (ek, mkApp6 (mkConst ``nat_pow_le_pow_to) a b (mkNatLit ea) (mkNatLit ek) pfa boolTrueRefl)
        | none => throwError "proveVecNatLogBound: non-closed exponent in pow: {tv}"
      else if fn.isConstOf ``Nat.size && args.size == 1 then
        let a := args[0]!
        let (ea, pfa) ← proveVecNatLogBound a
        let ek := fastSize (Nat.add ea 1)
        pure (ek, mkApp5 (mkConst ``nat_size_le_pow_to) a (mkNatLit ea) (mkNatLit ek) pfa boolTrueRefl)
      else if fn.isConstOf ``Nat.log2 && args.size == 1 then
        let a := args[0]!
        let (ea, pfa) ← proveVecNatLogBound a
        let ek := fastSize (Nat.add ea 1)
        pure (ek, mkApp5 (mkConst ``nat_log2_le_pow_to) a (mkNatLit ea) (mkNatLit ek) pfa boolTrueRefl)
      else if fn.isConstOf ``ite && args.size == 5 then
        let (ea, pfa) ← proveVecNatLogBound args[3]!
        let (eb, pfb) ← proveVecNatLogBound args[4]!
        let ek := fastMax ea eb
        pure (ek, mkAppN (mkConst ``nat_ite_le_pow_to)
          #[args[1]!, args[2]!, args[3]!, args[4]!, mkNatLit ea, mkNatLit eb, mkNatLit ek, pfa, pfb, boolTrueRefl])
      else if fn.isConstOf ``QL.Tier.bits && args.size == 1 then
        let t ← liftM (whnfPol args[0]!)
        if t.getAppFn.isConstOf ``QL.Pol.flat && t.getAppNumArgs == 1 then
          let p := t.getAppArgs[0]!
          let (s, hP) ← proveVecPol p
          let ek := Nat.add (fastMax s.eb (fastSize (Nat.mul 3 s.tiers))) 1
          pure (ek, mkApp5 (mkConst ``vpol_flat_bits_le_pow_to) p (← getVecSum s) hP (mkNatLit ek) boolTrueRefl)
        else throwError "proveVecNatLogBound: unexpected Tier.bits arg: {t}"
      else if fn.isConstOf ``QL.Tier.deg && args.size == 1 then
        let t ← liftM (whnfPol args[0]!)
        if t.getAppFn.isConstOf ``QL.Pol.flat && t.getAppNumArgs == 1 then
          let p := t.getAppArgs[0]!
          let (s, hP) ← proveVecPol p
          let ek := Nat.add (fastSize s.width) s.maxEd
          pure (ek, mkApp5 (mkConst ``vpol_flat_deg_le_pow_to) p (← getVecSum s) hP (mkNatLit ek) boolTrueRefl)
        else throwError "proveVecNatLogBound: unexpected Tier.deg arg: {t}"
      else if fn.isConstOf ``QL.Tier.top && args.size == 2 then
        let t ← liftM (whnfPol args[0]!)
        if t.getAppFn.isConstOf ``QL.Pol.flat && t.getAppNumArgs == 1 then
          let p := t.getAppArgs[0]!
          match args[1]! with
          | .lam _ _ (.app (.app (.const ``QL.Monomial.degAt _) (.bvar 0)) jExpr) _ =>
            let (s, hP) ← proveVecPol p
            let ek := Nat.add (fastSize s.width) s.maxEd
            pure (ek, mkApp6 (mkConst ``vpol_flat_top_degAt_le_pow_to) p jExpr (← getVecSum s) hP (mkNatLit ek) boolTrueRefl)
          | _ => throwError "proveVecNatLogBound: unexpected Tier.top fn: {args[1]!}"
        else throwError "proveVecNatLogBound: unexpected Tier.top arg: {t}"
      else if fn.isConstOf ``QL.Pol.top && args.size == 2 then
        let p := args[0]!
        let (s, hP) ← proveVecPol p
        pure (s.headEd, mkApp5 (mkConst ``vpol_top_headD_deg_le_pow_to) p (← getVecSum s) hP (mkNatLit s.headEd) boolTrueRefl)
      else if let some d := matchPolValE? tv then
        let (s, hP) ← proveVecPol d
        let ek := fastMax s.eb (Nat.add (fastSize s.width) s.maxEd)
        pure (ek, mkApp5 (mkConst ``vpol_val_E_le_pow_to) d (← getVecSum s) hP (mkNatLit ek) boolTrueRefl)
      else if fn.isConstOf ``QL.leafCount && args.size == 3 then
        let α ← liftM (PolEvalMeta.expandSynth 128 args[0]!)
        let a := args[2]!
        if α.isConstOf ``Nat then
          let (ea, pfa) ← proveVecNatLogBound a
          let ek := Nat.add ea 2
          pure (ek, mkApp5 (mkConst ``leafCount_nat_le_pow_to) a (mkNatLit ea) (mkNatLit ek) pfa boolTrueRefl)
        else if α.isConstOf ``QL.UnaryNumber then
          let av ← liftM (whnfPol a)
          if av.getAppFn.isConstOf ``QL.UnaryNumber.mk && av.getAppNumArgs == 1 then
            let inner ← liftM (whnfPol av.getAppArgs[0]!)
            if (inner.getAppFn.isConstOf ``HMod.hMod && inner.getAppNumArgs == 6 &&
                natLit? inner.getAppArgs[5]! == some 64) then
              pure (63, mkApp (mkConst ``leafCount_unaryNumber_mod64_le_pow) inner.getAppArgs[4]!)
            else if (inner.getAppFn.isConstOf ``Nat.mod && inner.getAppNumArgs == 2 &&
                natLit? inner.getAppArgs[1]! == some 64) then
              pure (63, mkApp (mkConst ``leafCount_unaryNumber_mod64_le_pow) inner.getAppArgs[0]!)
            else
              match ← liftM (evalSmallClosedNat? tv) with
              | some n => pure (Nat.size n, mkNatLitLePow2Proof n (Nat.size n))
              | none => throwError "proveVecNatLogBound: non-closed leafCount UnaryNumber: {av}"
          else
            match ← liftM (evalSmallClosedNat? tv) with
            | some n => pure (Nat.size n, mkNatLitLePow2Proof n (Nat.size n))
            | none => throwError "proveVecNatLogBound: non-closed leafCount UnaryNumber: {av}"
        else if let some d := matchPolValList? (← liftM (whnfPol a)) then
          let (s, hP) ← proveVecPol d
          let ek := Nat.add s.tiers (fastMax 19 (fastMax (Nat.add s.eb 4) (Nat.add (Nat.add s.count s.maxEd) 14)))
          pure (ek, mkApp5 (mkConst ``vleafCount_pol_val_list_le_pow_to) d (← getVecSum s) hP (mkNatLit ek) boolTrueRefl)
        else
          match ← liftM (evalSmallClosedNat? tv) with
          | some n => pure (Nat.size n, mkNatLitLePow2Proof n (Nat.size n))
          | none =>
            let encExpr := mkApp3 (mkConst ``QL.Enc.enc) args[0]! args[1]! args[2]!
            let (d, pfD) ← runDepthInVec encExpr
            pure (d, mkApp3 (mkConst ``treeSize_le_two_pow_of_depth) encExpr (mkNatLit d) pfD)
      else if fn.isConstOf ``QL.BinaryTree.size && args.size == 1 then
        let t := args[0]!
        let (d, pfD) ← runDepthInVec t
        pure (d, mkApp3 (mkConst ``treeSize_le_two_pow_of_depth) t (mkNatLit d) pfD)
      else
        match ← liftM (evalSmallClosedNat? tv) with
        | some n =>
          let k := Nat.size n
          pure (k, mkNatLitLePow2Proof n k)
        | none => throwError "proveVecNatLogBound: unhandled Nat expression: {tv}"
  let resTv ← emitVNatProof tv ek pf
  wrapNat resTv

partial def proveVecFactorLogBound (c : Expr) : VecM (Nat × Expr × Expr) := do
  let cv ← liftM (whnfPol c)
  let fn := cv.getAppFn
  let args := cv.getAppArgs
  if fn.isConstOf ``OfNat.ofNat && natLit? cv == some 1 then
    return (0, mkConst ``factor_one_lead_lt, mkConst ``factor_bits_one_le)
  else if fn.isConstOf ``QL.Factor.above && args.size == 2 then
    let (en, hN) ← proveVecNatLogBound args[0]!
    let (ee, hE) ← proveVecNatLogBound args[1]!
    let eb := Nat.add (fastMax (fastSize (Nat.add en 3)) ee) 1
    let hlead := mkApp2 (mkConst ``factor_above_lead_lt) args[0]! args[1]!
    let hbits := mkAppN (mkConst ``factor_bits_above_log_to)
      #[args[0]!, args[1]!, mkNatLit en, mkNatLit ee, mkNatLit eb, hN, hE, boolTrueRefl]
    return (eb, hlead, hbits)
  else if fn.isConstOf ``QL.Factor.mk && args.size == 2 then
    let lExp ← liftM (PolEvalMeta.expandSynth 128 (← whnfPol args[0]!))
    if let some lLit := natLit? lExp then
      if lLit < 65536 then
        let (ee, hE) ← proveVecNatLogBound args[1]!
        let el := Nat.size lLit
        let eb := Nat.add (fastMax (fastSize (Nat.add el 1)) ee) 1
        let ltProp := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit lLit) (mkNatPow2 16)
        let ltDec := mkApp2 (mkConst ``Nat.decLt) (mkNatLit lLit) (mkNatPow2 16)
        let hlead := mkApp3 (mkConst ``of_decide_eq_true) ltProp ltDec
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
        let hL := mkNatLitLePow2Proof lLit el
        let hbits := mkAppN (mkConst ``factor_bits_mk_log_to)
          #[args[0]!, args[1]!, mkNatLit el, mkNatLit ee, mkNatLit eb, hL, hE, boolTrueRefl]
        return (eb, hlead, hbits)
    throwError "proveVecFactorLogBound: Factor.mk with non-small lead: {cv}"
  else
    let cExp ← liftM (PolEvalMeta.expandSynth 128 cv)
    let lead? ← liftM (evalSmallClosedNat? (mkApp (mkConst ``QL.Factor.lead) cExp))
    let bits? ← liftM (evalSmallClosedNat? (mkApp (mkConst ``QL.Factor.bits) cExp))
    match lead?, bits? with
    | some l, some b =>
      if l < 65536 then
        let eb := Nat.size b
        let ltProp := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat)
          (mkApp (mkConst ``QL.Factor.lead) c) (mkNatPow2 16)
        let ltDec := mkApp2 (mkConst ``Nat.decLt) (mkApp (mkConst ``QL.Factor.lead) c) (mkNatPow2 16)
        let hlead := mkApp3 (mkConst ``of_decide_eq_true) ltProp ltDec
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
        let leProp := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat)
          (mkApp (mkConst ``QL.Factor.bits) c) (mkNatPow2 eb)
        let leDec := mkApp2 (mkConst ``Nat.decLe) (mkApp (mkConst ``QL.Factor.bits) c) (mkNatPow2 eb)
        let hbits := mkApp3 (mkConst ``of_decide_eq_true) leProp leDec
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
        return (eb, hlead, hbits)
      else throwError "proveVecFactorLogBound: closed factor lead ≥ 2^16: {l}"
    | _, _ => throwError "proveVecFactorLogBound: unhandled Factor: {cExp}"

partial def proveVecSubst (σ : Expr) (w : Nat) : VecM (List (VecLogSummary × VecLogSummary) × Expr) := do
  if w == 0 then
    return ([], mkApp (mkConst ``VecSubstLe.nil) σ)
  if let some res := (← (← read).get).vSubstCache[(σ, w)]? then return res
  (← read).modify fun st => { st with vSubstNodes := st.vSubstNodes + 1 }
  let substTy := mkForall `n .default (mkConst ``Nat) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``QL.Pol) (mkConst ``QL.Pol))
  let (tv, heq?) ← liftM (whnfPolWithEq σ true (some (substTy, Lean.Level.one)))
  let wrapSubst (res : List (VecLogSummary × VecLogSummary) × Expr) :
      VecM (List (VecLogSummary × VecLogSummary) × Expr) := do
    match heq? with
    | none =>
      if tv != σ then
        (← read).modify fun st => { st with vSubstCache := st.vSubstCache.insert (σ, w) res }
      return res
    | some heq =>
      let (es, hTv) := res
      let pfσ := mkApp5 (mkConst ``VecSubstLe.of_eq) σ tv (← getVecList es) heq hTv
      emitVSubstProof σ w es pfσ
  if tv != σ then
    if let some res := (← (← read).get).vSubstCache[(tv, w)]? then
      return ← wrapSubst res
  let fn := tv.getAppFn
  let args := tv.getAppArgs
  let (es, pf) ← do
    if fn.isConstOf ``QL.Named.keep && args.size == 2 then
      let (es1, h1) ← proveVecSubst args[1]! w
      pure (es1, mkApp3 (mkConst ``VecSubstLe.of_keep) args[1]! (← getVecList es1) h1)
    else if fn.isConstOf ``QL.Pol.self && args.size == 0 then
      pure (vSelfEntries w, mkApp (mkConst ``VecSubstLe.of_self) (mkNatLit w))
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.same.xdata && args.size == 0 then
      pure (vSelfEntries w, mkApp (mkConst ``VecSubstLe.of_bounds_same) (mkNatLit w))
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.of_parts.xdata && args.size == 0 then
      pure (vSelfEntries w, mkApp (mkConst ``VecSubstLe.of_bounds_of_parts) (mkNatLit w))
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.refl.xdata && args.size == 0 then
      pure (vSelfEntries w, mkApp (mkConst ``VecSubstLe.of_bounds_refl) (mkNatLit w))
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.toOver.xdata && args.size == 2 then
      let τ := args[0]!
      let p := args[1]!
      let (sP, hP) ← proveVecPol p
      let (esτ, hτ) ← proveVecSubst τ (Max.max (w - 1) 1)
      match esτ with
      | (s01, s02) :: rest =>
        let esOut := ((sP, vAddCap sP s02) :: (s01, s02) :: rest).take w
        let pf := mkAppN (mkConst ``VecSubstLe.of_bounds_toOver)
          #[τ, p, mkNatLit w, (← getVecSum sP), (← getVecSum s01), (← getVecSum s02),
            (← getVecList rest), hP, hτ]
        pure (esOut, pf)
      | [] => throwError "proveVecSubst: impossible empty esτ in toOver"
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.older.xdata && args.size == 1 then
      let σ' := args[0]!
      let (es', h') ← proveVecSubst σ' w
      let esOut := es'.map fun p => (vShiftCap p.1, vShiftCap p.2)
      pure (esOut, mkApp3 (mkConst ``VecSubstLe.of_bounds_older) σ' (← getVecList es') h')
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.trans.xdata && args.size == 2 then
      let σ' := args[0]!
      let τ' := args[1]!
      let (esτ, hτ) ← proveVecSubst τ' w
      let wNeed := vEntriesMaxWidth esτ
      let (esσ, hσ) ← proveVecSubst σ' wNeed
      let esOut := esτ.map fun p => (vSubstCap p.1 esσ, vSubstCap p.2 esσ)
      let hw := mkNatLeProof wNeed esσ.length
      pure (esOut, mkAppN (mkConst ``VecSubstLe.of_bounds_trans)
        #[σ', τ', (← getVecList esτ), (← getVecList esσ), hτ, hσ, hw])
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.of_sz.xdata && args.size == 1 then
      let p := args[0]!
      let (sP, hP) ← proveVecPol p
      pure (List.replicate w (sP, sP),
        mkApp4 (mkConst ``VecSubstLe.of_bounds_of_sz) p (mkNatLit w) (← getVecSum sP) hP)
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.pull.xdata && args.size == 1 then
      let σ' := args[0]!
      let (es', h') ← proveVecSubst σ' w
      pure (es', mkApp3 (mkConst ``VecSubstLe.of_bounds_pull) σ' (← getVecList es') h')
    else if fn.isConstOf ``QL.Pol.recall && args.size == 2 then
      let tbl ← liftM (whnfPol args[0]!)
      if tbl.getAppFn.isConstOf ``QL.Pol.table && tbl.getAppNumArgs == 2 then
        let nExpr := tbl.getAppArgs[0]!
        let τ := args[1]!
        let (esτ, hτ) ← proveVecSubst τ w
        pure (esτ, mkApp4 (mkConst ``VecSubstLe.of_recall) nExpr τ (← getVecList esτ) hτ)
      else throwError "proveVecSubst: unexpected Pol.recall table: {tbl}"
    else if fn.isConstOf ``QL.Pol.cons && args.size == 2 then
      let p := args[0]!
      let τ := args[1]!
      let (sP, hP) ← proveVecPol p
      let (esτ, hτ) ← proveVecSubst τ (Max.max (w - 1) 1)
      match esτ with
      | (s01, s02) :: rest =>
        let esOut := ((sP, vAddCap sP s02) :: (s01, s02) :: rest).take w
        let pf := mkAppN (mkConst ``VecSubstLe.of_cons_take)
          #[p, τ, (← getVecSum sP), (← getVecSum s01), (← getVecSum s02),
            (← getVecList rest), mkNatLit w, hP, hτ]
        pure (esOut, pf)
      | [] => throwError "proveVecSubst: impossible empty esτ in Pol.cons"
    else if fn.isConstOf ``QL.Pol.consWith && args.size == 3 then
      let p := args[0]!
      let sThunk := args[1]!
      let τ := args[2]!
      let (sP, hP) ← proveVecPol p
      let sGetExpr := mkApp2 (mkConst ``Thunk.get [0]) (mkConst ``QL.Pol) sThunk
      let (sS, hS) ← proveVecPol sGetExpr
      let (esτ, hτ) ← proveVecSubst τ (w - 1)
      let esOut := (sP, sS) :: esτ
      pure (esOut, mkAppN (mkConst ``VecSubstLe.of_consWith)
        #[p, sThunk, τ, (← getVecSum sP), (← getVecSum sS), (← getVecList esτ), hP, hS, hτ])
    else match tv with
      | .lam _ _ body _ =>
        if !body.hasLooseBVar 0 then
          let bv ← liftM (whnfPol body)
          if bv.getAppFn.isConstOf ``Prod.mk && bv.getAppNumArgs == 4 then
            let bargs := bv.getAppArgs
            let p1 := bargs[2]!
            let p2 := bargs[3]!
            let (s1, h1) ← proveVecPol p1
            let (s2, h2) ← proveVecPol p2
            pure (List.replicate w (s1, s2),
              mkAppN (mkConst ``VecSubstLe.of_const)
                #[p1, p2, (← getVecSum s1), (← getVecSum s2), mkNatLit w, h1, h2])
          else throwError "proveVecSubst: non-Prod constant lambda: {bv}"
        else
          match body with
          | .app (.app (.app (.app (.const ``Prod.mk _) _) _) p1) p2 =>
            match p1, p2 with
            | .app (.const ``QL.Pol.shift _) x1, .app (.const ``QL.Pol.shift _) x2 =>
              match matchProdProj? x1, matchProdProj? x2 with
              | some (0, .app σ' (.bvar 0)), some (1, .app σ'' (.bvar 0)) =>
                if σ' == σ'' then
                  let (es', h') ← proveVecSubst σ' w
                  let esOut := es'.map fun p => (vShiftCap p.1, vShiftCap p.2)
                  pure (esOut, mkApp3 (mkConst ``VecSubstLe.of_shift) σ' (← getVecList es') h')
                else throwError "proveVecSubst: shift mismatch"
              | _, _ => throwError "proveVecSubst: unexpected shift lambda body: {p1}"
            | .app (.app (.const ``QL.Pol.subst _) x1) τ1, .app (.app (.const ``QL.Pol.subst _) x2) τ2 =>
              match matchProdProj? x1, matchProdProj? x2 with
              | some (0, .app σ' (.bvar 0)), some (1, .app σ'' (.bvar 0)) =>
                if σ' == σ'' && τ1 == τ2 then
                  let (es', h') ← proveVecSubst σ' w
                  let wNeed := vEntriesMaxWidth es'
                  let (esτ, hτ) ← proveVecSubst τ1 wNeed
                  let esOut := es'.map fun p => (vSubstCap p.1 esτ, vSubstCap p.2 esτ)
                  let hw := mkNatLeProof wNeed esτ.length
                  pure (esOut, mkAppN (mkConst ``VecSubstLe.of_trans)
                    #[σ', τ1, (← getVecList es'), (← getVecList esτ), h', hτ, hw])
                else throwError "proveVecSubst: trans mismatch"
              | _, _ => throwError "proveVecSubst: unexpected trans lambda body: {p1}"
            | _, _ => throwError "proveVecSubst: unexpected Prod.mk lambda: {body}"
          | _ =>
            if body.isApp && body.appArg! == .bvar 0 && !body.appFn!.hasLooseBVar 0 then
              proveVecSubst body.appFn! w
            else throwError "proveVecSubst: unhandled lambda body: {body}"
      | _ => throwError "proveVecSubst: unhandled substitution term: {tv}"
  let resTv ← emitVSubstProof tv w es pf
  wrapSubst resTv

partial def proveVecUnaryAt (h : Expr) (s : VecLogSummary) :
    VecM (VecLogSummary × VecLogSummary × Expr) := do
  if let some res := (← (← read).get).vUnaryPolCache[(h, s)]? then return res
  let (hv, heq?) ← liftM (whnfPolWithEq h)
  let sExpr ← getVecSum s
  let wrapResult (s1 s2 : VecLogSummary) (fvHv : Expr) : VecM (VecLogSummary × VecLogSummary × Expr) := do
    match heq? with
    | none =>
      if hv != h then
        (← read).modify fun st => { st with vUnaryPolCache := st.vUnaryPolCache.insert (h, s) (s1, s2, fvHv) }
      return (s1, s2, fvHv)
    | some heq =>
      let pfH := mkApp7 (mkConst ``VecLogPolPair2Le.unary_of_eq) h hv sExpr
        (← getVecSum s1) (← getVecSum s2) heq fvHv
      emitVUnaryPolProof h s s1 s2 pfH
  if hv != h then
    if let some (s1, s2, fvHv) := (← (← read).get).vUnaryPolCache[(hv, s)]? then
      return ← wrapResult s1 s2 fvHv
  let fn := hv.getAppFn
  let args := hv.getAppArgs
  let (s1, s2, fvHv) ←
    if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata && args.size == 1 then
      let d0 := args[0]!
      let (sd12, hd) ← proveVecPol (.proj ``Prod 1 (.proj ``Prod 0 d0))
      let s1 := VecLogSummary.ofLogSummary (lUnaryOfSzPolCap sd12.toLogSummary s.toLogSummary)
      let s2 := VecLogSummary.ofLogSummary (lUnaryOfSzPol2CapFast s.toLogSummary)
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkApp2 (mkConst ``VecLogPolLe) (mkBVar 0) sExpr) <|
        mkApp6 (mkConst ``vecPair2_unary_of_sz) d0 (mkBVar 1) (← getVecSum sd12) sExpr hd (mkBVar 0)
      emitVUnaryPolProof hv s s1 s2 pf
    else if fn.isConstOf unaryDgsParsName && args.size == 0 then
      let sOut := VecLogSummary.ofLogSummary (lUnaryDgsParsPolCap s.toLogSummary)
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkApp2 (mkConst ``VecLogPolLe) (mkBVar 0) sExpr) <|
        mkApp3 (mkConst ``vecPair2_unary_dgsPars) (mkBVar 1) sExpr (mkBVar 0)
      emitVUnaryPolProof hv s sOut sOut pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata && args.size == 1 then
      let h' := args[0]!
      let (sH1, sH2, hh') ← proveVecUnaryAt h' s
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkApp2 (mkConst ``VecLogPolLe) (mkBVar 0) sExpr) <|
        mkApp7 (mkConst ``vecPair2_unary_sub_at) h' (mkBVar 1) sExpr
          (← getVecSum sH1) (← getVecSum sH2) (mkBVar 0) hh'
      emitVUnaryPolProof hv s sH1 sH2 pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata && args.size == 1 then
      let h' := args[0]!
      let sArg := vExtArgCap s
      let (sH1, sH2, hh') ← proveVecUnaryAt h' sArg
      let s1 := vUnaryExt12Cap sH1 sH2 s.headEd
      let s2 := vUnaryExt2Cap sH2 s.headEd
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkApp2 (mkConst ``VecLogPolLe) (mkBVar 0) sExpr) <|
        mkApp7 (mkConst ``vecPair2_unary_ext_at) h' (mkBVar 1) sExpr
          (← getVecSum sH1) (← getVecSum sH2) (mkBVar 0) hh'
      emitVUnaryPolProof hv s s1 s2 pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata && args.size == 1 then
      let h' := args[0]!
      let sSub := vConsSelfCap s
      let sArg := vExtArgCap sSub
      let (sH1, sH2, hh') ← proveVecUnaryAt h' sArg
      let s1 := vUnaryCons12Cap sH1 sH2 s
      let s2 := vUnaryCons2Cap sH2 s
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkApp2 (mkConst ``VecLogPolLe) (mkBVar 0) sExpr) <|
        mkApp7 (mkConst ``vecPair2_unary_cons_at) h' (mkBVar 1) sExpr
          (← getVecSum sH1) (← getVecSum sH2) (mkBVar 0) hh'
      emitVUnaryPolProof hv s s1 s2 pf
    else match hv with
      | .lam _ _ body _ =>
        let rec zetaBody : Expr → Expr
          | .letE _ _ v b _ => zetaBody (b.instantiate1 v)
          | .mdata _ b => zetaBody b
          | e => e
        let zb := zetaBody body
        if zb.isApp && zb.appArg! == .bvar 0 && !zb.appFn!.hasLooseBVar 0 then
          proveVecUnaryAt zb.appFn! s
        else if zb.getAppFn.isConstOf `QL.Named.Library.Poly.QL.PolyU.le.xdata && zb.getAppNumArgs == 2 then
          let arg0 := zb.getAppArgs[0]!
          let cExpr := zb.getAppArgs[1]!
          if arg0.isApp && arg0.appArg! == .bvar 0 && !arg0.appFn!.hasLooseBVar 0 && !cExpr.hasLooseBVar 0 then
            let h' := arg0.appFn!
            let (sH1, sH2, hh') ← proveVecUnaryAt h' s
            let wNeed := fastMax sH1.width sH2.width
            let (sc1, hc1) ← proveVecPol (.proj ``Prod 1 (.proj ``Prod 0 cExpr))
            let (entries, hc2) ← proveVecSubst (.proj ``Prod 1 cExpr) wNeed
            let s1 := vUnaryPolyULe12Cap sH1 sc1 entries
            let s2 := vUnaryPolyULe2Cap sH2 entries
            let hw1 := mkNatLeProof sH1.width entries.length
            let hw2 := mkNatLeProof sH2.width entries.length
            let pf :=
              mkLambda `q .default (mkConst ``QL.Pol) <|
              mkLambda `hq .default (mkApp2 (mkConst ``VecLogPolLe) (mkBVar 0) sExpr) <|
              mkAppN (mkConst ``vecPair2_unary_polyU_le_at)
                #[h', cExpr, mkBVar 1, sExpr, (← getVecSum sH1), (← getVecSum sH2),
                  (← getVecSum sc1), (← getVecList entries), mkBVar 0, hc1, hc2, hw1, hw2, hh']
            emitVUnaryPolProof hv s s1 s2 pf
          else throwError "proveVecUnaryAt: unhandled PolyU.le lambda: {zb}"
        else if zb.getAppFn.isConstOf `QL.Named.Library.Poly.QL.PolyU.of_bd.xdata && zb.getAppNumArgs == 2 then
          let a1 := zb.getAppArgs[0]!
          let a2 := zb.getAppArgs[1]!
          match matchProdProj? a1, matchProdProj? a2 with
          | some (0, .app f1 (.bvar 0)), some (1, .app f2 (.bvar 0)) =>
            if f1 == f2 && !f1.hasLooseBVar 0 then
              let fv ← liftM (exposeThreeBinary 64 f1)
              if fv.getAppFn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata && fv.getAppNumArgs == 3 then
                let hx := fv.getAppArgs[0]!
                let hy := fv.getAppArgs[1]!
                let hz := fv.getAppArgs[2]!
                let (sx12, hhx1) ← proveVecPol (.proj ``Prod 1 (.proj ``Prod 0 hx))
                let (sx2, hhx2) ← proveVecPol (.proj ``Prod 1 hx)
                let (sy12, hhy1) ← proveVecPol (.proj ``Prod 1 (.proj ``Prod 0 hy))
                let (sy2, hhy2) ← proveVecPol (.proj ``Prod 1 hy)
                let (sz12, hhz1) ← proveVecPol (.proj ``Prod 1 (.proj ``Prod 0 hz))
                let (sz2, hhz2) ← proveVecPol (.proj ``Prod 1 hz)
                let s1 := vThreeBinaryOfBd12Cap sx12 sx2 sy12 sy2 sz12 sz2 s
                let s2 := vThreeBinaryOfBd2Cap sx2 sy2 sz2 s
                let pf :=
                  mkLambda `q .default (mkConst ``QL.Pol) <|
                  mkLambda `hq .default (mkApp2 (mkConst ``VecLogPolLe) (mkBVar 0) sExpr) <|
                  mkAppN (mkConst ``vecPair2_of_bd_three_binary)
                    #[hx, hy, hz, mkBVar 1,
                      (← getVecSum sx12), (← getVecSum sx2),
                      (← getVecSum sy12), (← getVecSum sy2),
                      (← getVecSum sz12), (← getVecSum sz2),
                      sExpr, hhx1, hhx2, hhy1, hhy2, hhz1, hhz2, mkBVar 0]
                emitVUnaryPolProof hv s s1 s2 pf
              else throwError "proveVecUnaryAt: unhandled of_bd inner fn: {fv}"
            else throwError "proveVecUnaryAt: unhandled of_bd lambda: {zb}"
          | _, _ => throwError "proveVecUnaryAt: unhandled of_bd args: {zb}"
        else throwError "proveVecUnaryAt: unhandled lambda: {hv}"
      | _ => throwError "proveVecUnaryAt: unhandled base: {hv}"
  wrapResult s1 s2 fvHv

partial def proveVecPair? (x : Expr) : VecM (Option (VecLogSummary × VecLogSummary × Expr)) := do
  if let some res := (← (← read).get).vPairCache[x]? then return some res
  let provePair (a : Expr) : VecM (VecLogSummary × VecLogSummary × Expr) := do
    if let some res := (← (← read).get).vPairCache[a]? then return res
    let (av, heq?) ← liftM (whnfPolWithEq a)
    let (s1, s2, fvAv) ← do
      if let some res ← proveVecPair? av then pure res
      else
        let (s1, h1) ← proveVecPol (.proj ``Prod 1 (.proj ``Prod 0 av))
        let (s2, h2) ← proveVecPol (.proj ``Prod 1 av)
        let pf := mkApp5 (mkConst ``vecPair2_of_parts) av (← getVecSum s1) (← getVecSum s2) h1 h2
        emitVPairProof av s1 s2 pf
    match heq? with
    | none => return (s1, s2, fvAv)
    | some heq =>
      let pfA := mkApp6 (mkConst ``VecLogPolPair2Le.of_eq) a av (← getVecSum s1) (← getVecSum s2) heq fvAv
      emitVPairProof a s1 s2 pfA
  let fn := x.getAppFn
  let args := x.getAppArgs
  if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata && args.size == 1 then
    let c := args[0]!
    let (ec, hc) ← proveVecNatLogBound c
    let s1 := VecLogSummary.ofLogSummary (lUnConstXCore12Cap ec)
    let s2 := VecLogSummary.ofLogSummary (lUnConstXCore2Cap ec)
    let pf := mkApp3 (mkConst ``vecPair2_un_const_xcore) c (mkNatLit ec) hc
    return some (← emitVPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_const.xdata && args.size == 1 then
    let c := args[0]!
    let (ec, hc) ← proveVecNatLogBound c
    let s1 := VecLogSummary.ofLogSummary (lUnConst12Cap ec)
    let s2 := VecLogSummary.ofLogSummary (lUnConst2Cap ec)
    let pf := mkApp3 (mkConst ``vecPair2_un_const) c (mkNatLit ec) hc
    return some (← emitVPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata && args.size == 1 then
    let k := args[0]!
    let (ek, hk) ← proveVecNatLogBound k
    let s1 := VecLogSummary.ofLogSummary (lUnPowXCoreCap ek)
    let s2 := VecLogSummary.ofLogSummary (lUnPowXCore2Cap ek)
    let pf := mkApp3 (mkConst ``vecPair2_un_pow_xcore) k (mkNatLit ek) hk
    return some (← emitVPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_pow.xdata && args.size == 2 then
    let a := args[0]!
    let c := args[1]!
    let (sA1, sA2, hA) ← provePair a
    let (ec, hc) ← proveVecNatLogBound c
    let s1 := vUnPow12Cap sA1 sA2 ec
    let s2 := vUnPow2Cap sA2 ec
    let pf := mkApp7 (mkConst ``vecPair2_un_pow) a (← getVecSum sA1) (← getVecSum sA2) hA c (mkNatLit ec) hc
    return some (← emitVPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_add.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sA1, sA2, hA) ← provePair a
    let (sB1, sB2, hB) ← provePair b
    let s1 := vUnAdd12Cap sA1 sA2 sB1 sB2
    let s2 := vAddCap sA2 sB2
    let pf := mkAppN (mkConst ``vecPair2_un_add)
      #[a, b, (← getVecSum sA1), (← getVecSum sA2), (← getVecSum sB1), (← getVecSum sB2), hA, hB]
    return some (← emitVPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_mul.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sA1, sA2, hA) ← provePair a
    let (sB1, sB2, hB) ← provePair b
    let s1 := vUnMul12Cap sA1 sA2 sB1 sB2
    let s2 := vUnMul2Cap sA2 sB2
    let pf := mkAppN (mkConst ``vecPair2_un_mul)
      #[a, b, (← getVecSum sA1), (← getVecSum sA2), (← getVecSum sB1), (← getVecSum sB2), hA, hB]
    return some (← emitVPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_succ.xdata && args.size == 1 then
    let a := args[0]!
    let (sA1, sA2, hA) ← provePair a
    let s1 := vUnSucc12Cap sA1
    let s2 := vAddCap vConst1 sA2
    let pf := mkApp4 (mkConst ``vecPair2_un_succ) a (← getVecSum sA1) (← getVecSum sA2) hA
    return some (← emitVPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.PolyU.of_bd.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sa12, ha1) ← proveVecPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveVecPol (.proj ``Prod 1 a)
    let (sb, hb) ← proveVecPol b
    let s1 := vOfBd12Cap sa12 sa2 sb
    let s2 := vOfBd2Cap sa2 sb
    let pf := mkAppN (mkConst ``vecPair2_of_bd)
      #[a, b, (← getVecSum sa12), (← getVecSum sa2), (← getVecSum sb), ha1, ha2, hb]
    return some (← emitVPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.PolyU.toPoly.xdata && args.size == 1 then
    let a := args[0]!
    let (sa12, ha1) ← proveVecPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveVecPol (.proj ``Prod 1 a)
    let s1 := vToPoly12Cap sa12 sa2
    let s2 := vToPoly2Cap sa2
    let pf := mkApp5 (mkConst ``vecPair2_toPoly) a (← getVecSum sa12) (← getVecSum sa2) ha1 ha2
    return some (← emitVPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.nat_mul.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sa12, ha1) ← proveVecPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveVecPol (.proj ``Prod 1 a)
    let (sb12, hb1) ← proveVecPol (.proj ``Prod 1 (.proj ``Prod 0 b))
    let (sb2, hb2) ← proveVecPol (.proj ``Prod 1 b)
    let s1 := vNatMul12Cap sa12 sa2 sb12 sb2
    let s2 := vNatMul2Cap sa2 sb2
    let pf := mkAppN (mkConst ``vecPair2_nat_mul)
      #[a, b, (← getVecSum sa12), (← getVecSum sa2), (← getVecSum sb12), (← getVecSum sb2), ha1, ha2, hb1, hb2]
    return some (← emitVPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.nat_pow.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sa12, ha1) ← proveVecPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveVecPol (.proj ``Prod 1 a)
    let (sb12, hb1) ← proveVecPol (.proj ``Prod 1 (.proj ``Prod 0 b))
    let (sb2, hb2) ← proveVecPol (.proj ``Prod 1 b)
    let s1 := vNatPow12Cap sa12 sa2 sb12 sb2
    let s2 := vNatPow2Cap sa2 sb2
    let pf := mkAppN (mkConst ``vecPair2_nat_pow)
      #[a, b, (← getVecSum sa12), (← getVecSum sa2), (← getVecSum sb12), (← getVecSum sb2), ha1, ha2, hb1, hb2]
    return some (← emitVPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.nat_sub.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sa12, ha1) ← proveVecPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveVecPol (.proj ``Prod 1 a)
    let (sb12, hb1) ← proveVecPol (.proj ``Prod 1 (.proj ``Prod 0 b))
    let (sb2, hb2) ← proveVecPol (.proj ``Prod 1 b)
    let s1 := vNatSub12Cap sa12 sa2 sb12 sb2
    let s2 := vNatSub2Cap sa2 sb2
    let pf := mkAppN (mkConst ``vecPair2_nat_sub)
      #[a, b, (← getVecSum sa12), (← getVecSum sa2), (← getVecSum sb12), (← getVecSum sb2), ha1, ha2, hb1, hb2]
    return some (← emitVPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.nat_succ.xdata && args.size == 1 then
    let a := args[0]!
    let (sa12, ha1) ← proveVecPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveVecPol (.proj ``Prod 1 a)
    let s1 := vNatSucc12Cap sa12 sa2
    let s2 := vNatSucc2Cap sa2
    let pf := mkApp5 (mkConst ``vecPair2_nat_succ) a (← getVecSum sa12) (← getVecSum sa2) ha1 ha2
    return some (← emitVPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata && args.size == 1 then
    let d := args[0]!
    let (s, hd) ← proveVecPol d
    let s1 := VecLogSummary.ofLogSummary (lPolValXCore12Cap s.toLogSummary)
    let s2 := VecLogSummary.ofLogSummary (lPolValXCore2Cap s.toLogSummary)
    let pf := mkApp3 (mkConst ``vecPair2_pol_val_xcore) d (← getVecSum s) hd
    return some (← emitVPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata && args.size == 2 then
    let d0 := args[0]!
    let p := args[1]!
    let (sd12, hd) ← proveVecPol (.proj ``Prod 1 (.proj ``Prod 0 d0))
    let (s, hp) ← proveVecPol p
    let s1 := VecLogSummary.ofLogSummary (lUnaryOfSzPolCap sd12.toLogSummary s.toLogSummary)
    let s2 := VecLogSummary.ofLogSummary (lUnaryOfSzPol2CapFast s.toLogSummary)
    let pf := mkApp6 (mkConst ``vecPair2_unary_of_sz) d0 p (← getVecSum sd12) (← getVecSum s) hd hp
    return some (← emitVPairProof x s1 s2 pf)
  else if fn.isConstOf unaryDgsParsName && args.size == 1 then
    let p := args[0]!
    let (s, hp) ← proveVecPol p
    let sOut := VecLogSummary.ofLogSummary (lUnaryDgsParsPolCap s.toLogSummary)
    let pf := mkApp3 (mkConst ``vecPair2_unary_dgsPars) p (← getVecSum s) hp
    return some (← emitVPairProof x sOut sOut pf)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata && args.size == 2 then
    let h := args[0]!
    let p := args[1]!
    let (s, hp) ← proveVecPol p
    let (sH1, sH2, hh) ← proveVecUnaryAt h s
    let pf := mkApp7 (mkConst ``vecPair2_unary_sub_at) h p (← getVecSum s)
      (← getVecSum sH1) (← getVecSum sH2) hp hh
    return some (← emitVPairProof x sH1 sH2 pf)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata && args.size == 2 then
    let h := args[0]!
    let p := args[1]!
    let (s, hp) ← proveVecPol p
    let sArg := vExtArgCap s
    let (sH1, sH2, hh) ← proveVecUnaryAt h sArg
    let s1 := vUnaryExt12Cap sH1 sH2 s.headEd
    let s2 := vUnaryExt2Cap sH2 s.headEd
    let pf := mkApp7 (mkConst ``vecPair2_unary_ext_at) h p (← getVecSum s)
      (← getVecSum sH1) (← getVecSum sH2) hp hh
    return some (← emitVPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata && args.size == 2 then
    let h := args[0]!
    let p := args[1]!
    let (s, hp) ← proveVecPol p
    let sSub := vConsSelfCap s
    let sArg := vExtArgCap sSub
    let (sH1, sH2, hh) ← proveVecUnaryAt h sArg
    let s1 := vUnaryCons12Cap sH1 sH2 s
    let s2 := vUnaryCons2Cap sH2 s
    let pf := mkApp7 (mkConst ``vecPair2_unary_cons_at) h p (← getVecSum s)
      (← getVecSum sH1) (← getVecSum sH2) hp hh
    return some (← emitVPairProof x s1 s2 pf)
  else return none

partial def proveVecPol (e : Expr) : VecM (VecLogSummary × Expr) := do
  if let some res := (← (← read).get).vPolCache[e]? then return res
  (← read).modify fun st => { st with vPolNodes := st.vPolNodes + 1 }
  let pn := (← (← read).get).vPolNodes
  if pn % 50000 == 0 then
    let stV ← (← read).get
    let stP ← liftM (get : PolM PolEvalMeta.State)
    traceLog s!"[vpol] vPolNodes={pn} vSubstNodes={stV.vSubstNodes} vNatNodes={stV.vNatNodes} vPair={stV.vPairCache.size} entries={stP.entries.size}"
  let (tv, heq?) ← liftM (whnfPolWithEq e true (some (mkConst ``QL.Pol, Lean.Level.one)))
  let wrapPol (res : VecLogSummary × Expr) : VecM (VecLogSummary × Expr) := do
    match heq? with
    | none =>
      if tv != e then
        (← read).modify fun st => { st with vPolCache := st.vPolCache.insert e res }
      return res
    | some heq =>
      let (s, hTv) := res
      let pfE := mkApp5 (mkConst ``VecLogPolLe.of_eq) e tv (← getVecSum s) heq hTv
      emitVPolProof e s pfE
  if tv != e then
    if let some res := (← (← read).get).vPolCache[tv]? then
      return ← wrapPol res
  let fn := tv.getAppFn
  let args := tv.getAppArgs
  let (s, pf) ← do
    if fn.isConstOf ``QL.Named.keep && args.size == 2 then
      let (s1, h1) ← proveVecPol args[1]!
      pure (s1, mkApp3 (mkConst ``VecLogPolLe.of_keep) args[1]! (← getVecSum s1) h1)
    else
    match matchProdProj? tv with
    | some (0, inner) =>
      let iv ← liftM (whnfPol inner)
      if iv.getAppFn.isConstOf ``QL.Pol.self && iv.getAppNumArgs == 1 then
        match ← liftM (evalSmallClosedNat? iv.getAppArgs[0]!) with
        | some k => pure (vSelf1Summary k, mkApp (mkConst ``VecLogPolLe.of_self_fst) iv.getAppArgs[0]!)
        | none => throwError "proveVecPol: non-closed Pol.self index: {iv}"
      else throwError "proveVecPol: unhandled .1 projection: {tv}"
    | some (1, inner) =>
      let (iv, heqInner?) ← liftM (whnfPolWithEq inner)
      if let some (s1, s2, hPair) ← proveVecPair? iv then
        let s1E ← getVecSum s1
        let s2E ← getVecSum s2
        let (xPair, hPair') ← match heqInner? with
          | none => pure (iv, hPair)
          | some heq =>
            let pfEq := mkApp6 (mkConst ``VecLogPolPair2Le.of_eq) inner iv s1E s2E heq hPair
            pure (inner, (← emitVPairProof inner s1 s2 pfEq).2.2)
        let pfOut := match tv.consumeMData with
          | .proj ``Prod 1 _ => mkApp4 (mkConst ``VecLogPolPair2Le.p2_proj) xPair s1E s2E hPair'
          | _ => .proj ``VecLogPolPair2Le 1 hPair'
        pure (s2, pfOut)
      else if iv.getAppFn.isConstOf ``QL.Pol.self && iv.getAppNumArgs == 1 then
        match ← liftM (evalSmallClosedNat? iv.getAppArgs[0]!) with
        | some k => pure (vSelf2Summary k, mkApp (mkConst ``VecLogPolLe.of_self_snd) iv.getAppArgs[0]!)
        | none => throwError "proveVecPol: non-closed Pol.self index: {iv}"
      else
        match matchProdProj? iv with
        | some (0, inner2) =>
          let (iv2, heqInner2?) ← liftM (whnfPolWithEq inner2)
          if let some (s1, s2, hPair) ← proveVecPair? iv2 then
            let s1E ← getVecSum s1
            let s2E ← getVecSum s2
            let (xPair, hPair') ← match heqInner2? with
              | none => pure (iv2, hPair)
              | some heq =>
                let pfEq := mkApp6 (mkConst ``VecLogPolPair2Le.of_eq) inner2 iv2 s1E s2E heq hPair
                pure (inner2, (← emitVPairProof inner2 s1 s2 pfEq).2.2)
            let isRawProj12 := match tv.consumeMData, iv.consumeMData with
              | .proj ``Prod 1 _, .proj ``Prod 0 _ => true
              | _, _ => false
            let pfBase :=
              if isRawProj12 then
                mkApp4 (mkConst ``VecLogPolPair2Le.p12_proj) xPair s1E s2E hPair'
              else
                .proj ``VecLogPolPair2Le 0 hPair'
            let pfOut := match heqInner?, tv.consumeMData with
              | some heqOuter, .proj ``Prod 1 _ =>
                mkApp5 (mkConst ``VecLogPolLe.of_proj2_eq) inner iv s1E heqOuter pfBase
              | _, _ => pfBase
            pure (s1, pfOut)
          else throwError "proveVecPol: unhandled .1.2 projection: {tv}"
        | _ => throwError "proveVecPol: unhandled .2 projection: {tv}"
    | some (_, _) => throwError "proveVecPol: unexpected Prod projection index: {tv}"
    | none =>
      if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.add.xdata && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (s2, h2) ← proveVecPol args[1]!
        pure (vAddCap s1 s2,
          mkApp6 (mkConst ``VecLogPolLe.of_pbd_add) args[0]! args[1]! (← getVecSum s1) (← getVecSum s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.max.xdata && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (s2, h2) ← proveVecPol args[1]!
        pure (vMaxCap s1 s2,
          mkApp6 (mkConst ``VecLogPolLe.of_pbd_max) args[0]! args[1]! (← getVecSum s1) (← getVecSum s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.min.xdata && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (s2, h2) ← proveVecPol args[1]!
        pure (VecLogSummary.max s1 s2,
          mkApp6 (mkConst ``VecLogPolLe.of_pbd_min) args[0]! args[1]! (← getVecSum s1) (← getVecSum s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.mul.xdata && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (s2, h2) ← proveVecPol args[1]!
        pure (vPbdMulCap s1 s2,
          mkApp6 (mkConst ``VecLogPolLe.of_pbd_mul) args[0]! args[1]! (← getVecSum s1) (← getVecSum s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.succ_mul.xdata && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (s2, h2) ← proveVecPol args[1]!
        pure (vMulCap s1 s2,
          mkApp6 (mkConst ``VecLogPolLe.of_pbd_succ_mul) args[0]! args[1]! (← getVecSum s1) (← getVecSum s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.along.xdata && args.size == 2 then
        let (sP, hP) ← proveVecPol args[0]!
        let (es, hσ) ← proveVecSubst args[1]! sP.width
        let hw := mkNatLeProof sP.width es.length
        pure (vSubstCap sP es,
          mkApp7 (mkConst ``VecLogPolLe.of_pbd_along) args[0]! args[1]! (← getVecSum sP) (← getVecList es) hP hσ hw)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.le.xdata && args.size == 2 then
        let (sP, hP) ← proveVecPol args[0]!
        let (es, hσ) ← proveVecSubst (.proj ``Prod 1 args[1]!) sP.width
        let hw := mkNatLeProof sP.width es.length
        pure (vSubstCap sP es,
          mkApp7 (mkConst ``VecLogPolLe.of_pbd_le) args[0]! args[1]! (← getVecSum sP) (← getVecList es) hP hσ hw)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_bounds.xdata && args.size == 2 then
        let (sP, hP) ← proveVecPol args[0]!
        let (es, hσ) ← proveVecSubst args[1]! sP.width
        let hw := mkNatLeProof sP.width es.length
        pure (vSubstCap sP es,
          mkApp7 (mkConst ``VecLogPolLe.of_pbd_of_bounds) args[0]! args[1]! (← getVecSum sP) (← getVecList es) hP hσ hw)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.older.xdata && args.size == 1 then
        let (s1, h1) ← proveVecPol args[0]!
        pure (vShiftCap s1, mkApp3 (mkConst ``VecLogPolLe.of_pbd_older) args[0]! (← getVecSum s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.succ_pow.xdata && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (ek, hk) ← proveVecNatLogBound args[1]!
        pure (vPowerCap s1 ek,
          mkApp6 (mkConst ``VecLogPolLe.of_pbd_succ_pow) args[0]! (← getVecSum s1) args[1]! (mkNatLit ek) h1 hk)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.lg.xdata && args.size == 1 then
        let (s1, h1) ← proveVecPol args[0]!
        pure (vLgCap s1, mkApp3 (mkConst ``VecLogPolLe.of_pbd_lg) args[0]! (← getVecSum s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.const.xdata && args.size == 1 then
        let (ec, hc) ← proveVecNatLogBound args[0]!
        pure (⟨Nat.add (fastSize (Nat.add ec 4)) 1, 0, [], [], 0, 1⟩,
          mkApp3 (mkConst ``VecLogPolLe.of_pbd_const) args[0]! (mkNatLit ec) hc)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.two_pow.xdata && args.size == 1 then
        let (ek, hk) ← proveVecNatLogBound args[0]!
        pure (⟨ek, 0, [], [], 0, 1⟩,
          mkApp3 (mkConst ``VecLogPolLe.of_pbd_two_pow) args[0]! (mkNatLit ek) hk)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.sz.xdata && args.size == 0 then
        pure (vSzSummary, mkConst ``VecLogPolLe.of_pbd_sz)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.part.xdata && args.size == 1 then
        match ← liftM (evalSmallClosedNat? args[0]!) with
        | some j => pure (vSelf1Summary j, mkApp (mkConst ``VecLogPolLe.of_pbd_part) args[0]!)
        | none => throwError "proveVecPol: non-closed PBd.part index: {tv}"
      else if (fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_over.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_ext.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_ext_fun.xdata) && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (s2, h2) ← proveVecPol args[1]!
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_over.xdata then ``VecLogPolLe.of_pbd_of_over
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_ext.xdata then ``VecLogPolLe.of_pbd_of_ext
          else ``VecLogPolLe.of_pbd_of_ext_fun
        pure (vPbdOfOverCap s1 s2,
          mkApp6 (mkConst lem) args[0]! args[1]! (← getVecSum s1) (← getVecSum s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.sum_mem.xdata && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (s2, h2) ← proveVecPol args[1]!
        pure (vPbdSumMemCap s1 s2,
          mkApp6 (mkConst ``VecLogPolLe.of_pbd_sum_mem) args[0]! args[1]! (← getVecSum s1) (← getVecSum s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.pol_val.xdata && args.size == 4 then
        let (s0, h0) ← proveVecPol args[0]!
        let (s1, h1) ← proveVecPol args[1]!
        let (s2, h2) ← proveVecPol args[2]!
        let (s3, h3) ← proveVecPol args[3]!
        pure (vPbdPolValCap s0 s1 s2 s3,
          mkAppN (mkConst ``VecLogPolLe.of_pbd_pol_val)
            #[args[0]!, args[1]!, args[2]!, args[3]!,
              (← getVecSum s0), (← getVecSum s1), (← getVecSum s2), (← getVecSum s3),
              h0, h1, h2, h3])
      else if (fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_fiber.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.via.xdata) && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (s2, h2) ← proveVecPol args[1]!
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_fiber.xdata then ``VecLogPolLe.of_pbd_of_fiber
          else ``VecLogPolLe.of_pbd_via
        pure (vSubstCap s1 (List.replicate s1.width (s2, s2)),
          mkApp6 (mkConst lem) args[0]! args[1]! (← getVecSum s1) (← getVecSum s2) h1 h2)
      else if (fn.isConstOf `QL.Named.Library.Poly.QL.PBd.cases.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.cond.xdata) && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (s2, h2) ← proveVecPol args[1]!
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.cases.xdata then ``VecLogPolLe.of_pbd_cases
          else ``VecLogPolLe.of_pbd_cond
        pure (vMaxCap s1 s2,
          mkApp6 (mkConst lem) args[0]! args[1]! (← getVecSum s1) (← getVecSum s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.better.xdata && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (s2, h2) ← proveVecPol args[1]!
        pure (VecLogSummary.max s1 s2,
          mkApp6 (mkConst ``VecLogPolLe.of_pbd_better) args[0]! args[1]! (← getVecSum s1) (← getVecSum s2) h1 h2)
      else if (fn.isConstOf `QL.Named.Library.Poly.QL.PBd.give.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.weaken.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.allow.xdata) && args.size == 1 then
        let (s1, h1) ← proveVecPol args[0]!
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.give.xdata then ``VecLogPolLe.of_pbd_give
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.weaken.xdata then ``VecLogPolLe.of_pbd_weaken
          else ``VecLogPolLe.of_pbd_allow
        pure (vShiftCap s1, mkApp3 (mkConst lem) args[0]! (← getVecSum s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.clog_two.xdata && args.size == 1 then
        let (s1, h1) ← proveVecPol args[0]!
        pure (vLgCap s1, mkApp3 (mkConst ``VecLogPolLe.of_pbd_clog_two) args[0]! (← getVecSum s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.leafCount_un.xdata && args.size == 1 then
        let (s1, h1) ← proveVecPol args[0]!
        pure (vAddCap s1 vConst1,
          mkApp3 (mkConst ``VecLogPolLe.of_pbd_leafCount_un) args[0]! (← getVecSum s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.bitSize.xdata && args.size == 1 then
        let (s1, h1) ← proveVecPol args[0]!
        pure (vPbdMulCap vConst2 s1,
          mkApp3 (mkConst ``VecLogPolLe.of_pbd_bitSize) args[0]! (← getVecSum s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.pow.xdata && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (ek, hk) ← proveVecNatLogBound args[1]!
        pure (vMaxCap (vPowerCap s1 ek) ⟨1, 0, [], [], 0, 1⟩,
          mkApp6 (mkConst ``VecLogPolLe.of_pbd_pow) args[0]! (← getVecSum s1) args[1]! (mkNatLit ek) h1 hk)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.newest.xdata && args.size == 0 then
        pure (vSelf1Summary 0, mkConst ``VecLogPolLe.of_pbd_newest)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.var.xdata && args.size == 0 then
        pure (vSelf1Summary 0, mkConst ``VecLogPolLe.of_pbd_var)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.allowed.xdata && args.size == 0 then
        pure (vSelf1Summary 0, mkConst ``VecLogPolLe.of_pbd_allowed)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.one_of_two.xdata && args.size == 0 then
        pure (vSelf1Summary 0, mkConst ``VecLogPolLe.of_pbd_one_of_two)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.two_of_two.xdata && args.size == 0 then
        pure (vShiftCap vSzSummary, mkConst ``VecLogPolLe.of_pbd_two_of_two)
      else if args.size == 1 && (
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.div.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.fin_val.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.min_left.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.min_right.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_le.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_lt.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_pull.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_sub.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.pull.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.sub.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.val.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.weakenSub.xdata) then
        let (s1, h1) ← proveVecPol args[0]!
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.div.xdata then ``VecLogPolLe.of_pbd_id_div
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.fin_val.xdata then ``VecLogPolLe.of_pbd_id_fin_val
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.min_left.xdata then ``VecLogPolLe.of_pbd_id_min_left
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.min_right.xdata then ``VecLogPolLe.of_pbd_id_min_right
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_le.xdata then ``VecLogPolLe.of_pbd_id_of_le
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_lt.xdata then ``VecLogPolLe.of_pbd_id_of_lt
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_pull.xdata then ``VecLogPolLe.of_pbd_id_of_pull
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_sub.xdata then ``VecLogPolLe.of_pbd_id_of_sub
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.pull.xdata then ``VecLogPolLe.of_pbd_id_pull
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.sub.xdata then ``VecLogPolLe.of_pbd_id_sub
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.val.xdata then ``VecLogPolLe.of_pbd_id_val
          else ``VecLogPolLe.of_pbd_id_weakenSub
        pure (s1, mkApp3 (mkConst lem) args[0]! (← getVecSum s1) h1)
      else if args.size == 1 && (
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.size.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.length.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.card_fin.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.cells.xdata) then
        let (s1, h1) ← proveVecPol (.proj ``Prod 1 args[0]!)
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.size.xdata then ``VecLogPolLe.of_pbd_size
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.length.xdata then ``VecLogPolLe.of_pbd_length
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.card_fin.xdata then ``VecLogPolLe.of_pbd_card_fin
          else ``VecLogPolLe.of_pbd_cells
        pure (s1, mkApp3 (mkConst lem) args[0]! (← getVecSum s1) h1)
      else if fn.isConstOf ``QL.Pol.add && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (s2, h2) ← proveVecPol args[1]!
        pure (vAddCap s1 s2,
          mkApp6 (mkConst ``VecLogPolLe.of_add) args[0]! args[1]! (← getVecSum s1) (← getVecSum s2) h1 h2)
      else if fn.isConstOf ``QL.Pol.max && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (s2, h2) ← proveVecPol args[1]!
        pure (vMaxCap s1 s2,
          mkApp6 (mkConst ``VecLogPolLe.of_max) args[0]! args[1]! (← getVecSum s1) (← getVecSum s2) h1 h2)
      else if fn.isConstOf ``QL.Pol.mul && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (s2, h2) ← proveVecPol args[1]!
        pure (vMulCap s1 s2,
          mkApp6 (mkConst ``VecLogPolLe.of_mul) args[0]! args[1]! (← getVecSum s1) (← getVecSum s2) h1 h2)
      else if fn.isConstOf ``QL.Pol.min && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (s2, h2) ← proveVecPol args[1]!
        pure (VecLogSummary.max s1 s2,
          mkApp6 (mkConst ``VecLogPolLe.of_min) args[0]! args[1]! (← getVecSum s1) (← getVecSum s2) h1 h2)
      else if fn.isConstOf ``QL.Pol.shift && args.size == 1 then
        let (s1, h1) ← proveVecPol args[0]!
        pure (vShiftCap s1, mkApp3 (mkConst ``VecLogPolLe.of_shift) args[0]! (← getVecSum s1) h1)
      else if fn.isConstOf ``QL.Pol.lg && args.size == 1 then
        let (s1, h1) ← proveVecPol args[0]!
        pure (vLgCap s1, mkApp3 (mkConst ``VecLogPolLe.of_lg) args[0]! (← getVecSum s1) h1)
      else if fn.isConstOf ``QL.Pol.sumHead && args.size == 1 then
        let (s1, h1) ← proveVecPol args[0]!
        pure (vSumHeadCap s1, mkApp3 (mkConst ``VecLogPolLe.of_sumHead) args[0]! (← getVecSum s1) h1)
      else if fn.isConstOf ``QL.Pol.side && args.size == 2 then
        let sideFn := args[0]!
        let (s1, h1) ← proveVecPol args[1]!
        if sideFn.isConstOf ``QL.Tier.low then
          pure (vSideCap s1, mkApp3 (mkConst ``VecLogPolLe.of_side_low) args[1]! (← getVecSum s1) h1)
        else if sideFn.isConstOf ``QL.Tier.high then
          pure (vSideCap s1, mkApp3 (mkConst ``VecLogPolLe.of_side_high) args[1]! (← getVecSum s1) h1)
        else throwError "proveVecPol: unexpected Pol.side fn: {sideFn}"
      else if fn.isConstOf ``QL.Pol.pow && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let (ek, hk) ← proveVecNatLogBound args[1]!
        pure (vPowerCap s1 ek,
          mkApp6 (mkConst ``VecLogPolLe.of_pow_log) args[0]! (← getVecSum s1) args[1]! (mkNatLit ek) h1 hk)
      else if fn.isConstOf ``QL.Pol.power && args.size == 2 then
        let (s1, h1) ← proveVecPol args[0]!
        let degExpr := mkApp (mkConst ``QL.Power.deg) args[1]!
        let (ed0, hd0) ← proveVecNatLogBound degExpr
        pure (vPowerCap s1 ed0,
          mkApp6 (mkConst ``VecLogPolLe.of_power_log) args[0]! (← getVecSum s1) args[1]! (mkNatLit ed0) h1 hd0)
      else if fn.isConstOf ``QL.Pol.subst && args.size == 2 then
        let (sP, hP) ← proveVecPol args[0]!
        let (es, hσ) ← proveVecSubst args[1]! sP.width
        let hw := mkNatLeProof sP.width es.length
        pure (vSubstCap sP es,
          mkApp7 (mkConst ``VecLogPolLe.of_subst) args[0]! args[1]! (← getVecSum sP) (← getVecList es) hP hσ hw)
      else if fn.isConstOf ``ite && args.size == 5 then
        let (s1, h1) ← proveVecPol args[3]!
        let (s2, h2) ← proveVecPol args[4]!
        pure (VecLogSummary.max s1 s2,
          mkAppN (mkConst ``VecLogPolLe.of_ite)
            #[args[1]!, args[2]!, args[3]!, args[4]!, (← getVecSum s1), (← getVecSum s2), h1, h2])
      else if fn.isConstOf ``QL.Pol.one && args.size == 2 then
        let cExpr := args[0]!
        let aExpr := args[1]!
        let aV ← liftM (whnfPol aExpr)
        if aV.getAppFn.isConstOf ``List.nil then
          let cv ← liftM (whnfPol cExpr)
          if cv.getAppFn.isConstOf ``OfNat.ofNat && natLit? cv == some 1 then
            pure (vOneUnit, mkConst ``VecLogPolLe.of_one_1_nil)
          else if cv.getAppFn.isConstOf ``QL.Factor.above && cv.getAppNumArgs == 2 then
            let (en, hN) ← proveVecNatLogBound cv.getAppArgs[0]!
            let (ee, hE) ← proveVecNatLogBound cv.getAppArgs[1]!
            let sOut : VecLogSummary := ⟨Nat.add (fastMax (fastSize (Nat.add en 3)) ee) 1, 0, [], [], 0, 1⟩
            pure (sOut, mkApp6 (mkConst ``VecLogPolLe.of_one_above_log)
              cv.getAppArgs[0]! cv.getAppArgs[1]! (mkNatLit en) (mkNatLit ee) hN hE)
          else if cv.getAppFn.isConstOf ``QL.Factor.mk && cv.getAppNumArgs == 2 &&
                  natLit? (← liftM (PolEvalMeta.expandSynth 128 (← whnfPol cv.getAppArgs[0]!))) == some 0 then
            let (ee, hE) ← proveVecNatLogBound cv.getAppArgs[1]!
            pure (⟨ee, 0, [], [], 0, 1⟩,
              mkApp3 (mkConst ``VecLogPolLe.of_one_mk0_log) cv.getAppArgs[1]! (mkNatLit ee) hE)
          else
            let (eb, hlead, hbits) ← proveVecFactorLogBound cExpr
            let hm := mkApp (mkConst ``Nat.le_refl) (mkNatLit 0)
            let hA := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
            pure (⟨eb, 0, [], [], 0, 1⟩,
              mkAppN (mkConst ``VecLogPolLe.of_one_vec_general)
                #[cExpr, aExpr, mkNatLit eb, mkNatLit 0, mkNatLit 0,
                  mkListOptNatExpr [], mkListOptNatExpr [], hlead, hbits, hm, hA])
        else
          let (eb, hlead, hbits) ← proveVecFactorLogBound cExpr
          match ← liftM (parseClosedMonomialList? aV) with
          | some ms =>
            let sOut := vecSummaryOfMonos eb ms
            let hmProp := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat)
              (mkApp2 (mkConst ``List.length [0]) (mkConst ``QL.Monomial) aExpr) (mkNatLit sOut.count)
            let hmDec := mkApp2 (mkConst ``Nat.decLe)
              (mkApp2 (mkConst ``List.length [0]) (mkConst ``QL.Monomial) aExpr) (mkNatLit sOut.count)
            let hm := mkApp3 (mkConst ``of_decide_eq_true) hmProp hmDec
              (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
            let hA := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
            pure (sOut,
              mkAppN (mkConst ``VecLogPolLe.of_one_vec_general)
                #[cExpr, aExpr, mkNatLit eb, mkNatLit sOut.width, mkNatLit sOut.count,
                  mkListOptNatExpr sOut.degs, mkListOptNatExpr sOut.tails, hlead, hbits, hm, hA])
          | none =>
            -- Fallback: closed scalar summary lifted via `of_one_general` + `of_logPolLe`
            let aExp ← liftM (PolEvalMeta.expandSynth 128 aV)
            let m? ← liftM (evalSmallClosedNat? (mkApp2 (mkConst ``List.length [0]) (mkConst ``QL.Monomial) aExp))
            let wExpr := mkApp3 (mkConst ``List.foldr [0, 0]) (mkConst ``QL.Monomial) (mkConst ``Nat)
              (mkLambda `a .default (mkConst ``QL.Monomial) (mkLambda `acc .default (mkConst ``Nat)
                (mkApp2 (mkConst ``Nat.max) (mkApp2 (mkConst ``List.length [0]) (mkConst ``QL.Power) (mkBVar 1)) (mkBVar 0))))
              |>.app (mkNatLit 0) |>.app aExp
            let w? ← liftM (evalSmallClosedNat? wExpr)
            let dExpr := mkApp3 (mkConst ``List.foldr [0, 0]) (mkConst ``QL.Monomial) (mkConst ``Nat)
              (mkLambda `a .default (mkConst ``QL.Monomial) (mkLambda `acc .default (mkConst ``Nat)
                (mkApp2 (mkConst ``Nat.max)
                  (mkApp3 (mkConst ``List.foldr [0, 0]) (mkConst ``QL.Power) (mkConst ``Nat)
                    (mkLambda `p .default (mkConst ``QL.Power) (mkLambda `m .default (mkConst ``Nat)
                      (mkApp2 (mkConst ``Nat.max) (mkApp (mkConst ``QL.Power.deg) (mkBVar 1)) (mkBVar 0))))
                    |>.app (mkNatLit 0) |>.app (mkBVar 1))
                  (mkBVar 0))))
              |>.app (mkNatLit 0) |>.app aExp
            let d? ← liftM (evalSmallClosedNat? dExpr)
            match w?, d?, m? with
            | some w, some d, some m =>
              let ed := Nat.size d
              let ls : LogSummary := ⟨eb, w, ed, m, 1⟩
              let hmProp := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat)
                (mkApp2 (mkConst ``List.length [0]) (mkConst ``QL.Monomial) aExpr) (mkNatLit m)
              let hmDec := mkApp2 (mkConst ``Nat.decLe)
                (mkApp2 (mkConst ``List.length [0]) (mkConst ``QL.Monomial) aExpr) (mkNatLit m)
              let hm := mkApp3 (mkConst ``of_decide_eq_true) hmProp hmDec
                (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
              let hA := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
              let hLog := mkAppN (mkConst ``LogPolLe.of_one_general)
                #[cExpr, aExpr, mkNatLit eb, mkNatLit w, mkNatLit ed, mkNatLit m, hlead, hbits, hm, hA]
              pure (VecLogSummary.ofLogSummary ls,
                mkApp3 (mkConst ``VecLogPolLe.of_logPolLe) tv (mkLogSummaryExpr ls) hLog)
            | _, _, _ => throwError "proveVecPol: non-closed monomial list in Pol.one: {aExp}"
      else throwError "proveVecPol: unhandled Pol expression: {tv}"
  let resTv ← emitVPolProof tv s pf
  wrapPol resTv

end

/-! ## 3B. Memory-Bounded Closed-Theorem Chunking (`wrapVecBindingsChunked`) -/

private def isVecProofBindingName (nm : Name) : Bool :=
  let s := nm.toString
  s.startsWith "_vp_" || s.startsWith "_vs_" || s.startsWith "_vpr_" ||
  s.startsWith "_vup_" || s.startsWith "_vn_" || s.startsWith "_vud_" ||
  s.startsWith "_hd_" || s.startsWith "_hp_" || s.startsWith "_hq_" ||
  s.startsWith "_hs_" || s.startsWith "_hn_" || s.startsWith "_hu_" ||
  s.startsWith "_hdu_" || s.startsWith "_heq_" || s.startsWith "_hdef_"

private partial def vCollectFVars (out : Array FVarId) (e : Expr) : Array FVarId :=
  if !e.hasFVar then out
  else match e with
  | .fvar fid => out.push fid
  | .app f a => vCollectFVars (vCollectFVars out f) a
  | .lam _ d b _ => vCollectFVars (vCollectFVars out d) b
  | .forallE _ d b _ => vCollectFVars (vCollectFVars out d) b
  | .letE _ t v b _ => vCollectFVars (vCollectFVars (vCollectFVars out t) v) b
  | .mdata _ b => vCollectFVars out b
  | .proj _ _ b => vCollectFVars out b
  | _ => out

private partial def vCountFVars (counts : Std.HashMap FVarId Nat) (underBinder : Bool) (e : Expr) :
    Std.HashMap FVarId Nat :=
  if !e.hasFVar then counts
  else match e with
  | .fvar fid =>
    let prev := counts.getD fid 0
    if prev >= 2 then counts
    else counts.insert fid (if underBinder then 2 else prev + 1)
  | .app f a => vCountFVars (vCountFVars counts underBinder f) underBinder a
  | .lam _ d b _ => vCountFVars (vCountFVars counts underBinder d) true b
  | .forallE _ d b _ => vCountFVars (vCountFVars counts underBinder d) true b
  | .letE _ t v b _ => vCountFVars (vCountFVars (vCountFVars counts underBinder t) underBinder v) true b
  | .mdata _ b => vCountFVars counts underBinder b
  | .proj _ _ b => vCountFVars counts underBinder b
  | _ => counts

private partial def vSubstInlinedDepth (constMap : Std.HashMap FVarId Expr)
    (inlineMap : Std.HashMap FVarId (Expr × Nat)) (e : Expr) :
    Expr × Nat :=
  if !e.hasFVar then (e, 0)
  else match e with
  | .fvar fid =>
    if let some c := constMap[fid]? then (c, 0)
    else match inlineMap[fid]? with
    | some v => v
    | none => (e, 0)
  | .app f a =>
    let (f', df) := vSubstInlinedDepth constMap inlineMap f
    let (a', da) := vSubstInlinedDepth constMap inlineMap a
    (e.updateApp! f' a', max df da)
  | .lam _ d b _ =>
    let (d', dd) := vSubstInlinedDepth constMap inlineMap d
    let (b', db) := vSubstInlinedDepth constMap inlineMap b
    (e.updateLambdaE! d' b', max dd db)
  | .forallE _ d b _ =>
    let (d', dd) := vSubstInlinedDepth constMap inlineMap d
    let (b', db) := vSubstInlinedDepth constMap inlineMap b
    (e.updateForallE! d' b', max dd db)
  | .letE _ t v b _ =>
    let (t', dt) := vSubstInlinedDepth constMap inlineMap t
    let (v', dv) := vSubstInlinedDepth constMap inlineMap v
    let (b', db) := vSubstInlinedDepth constMap inlineMap b
    (e.updateLetE! t' v' b', max dt (max dv db))
  | .mdata _ b =>
    let (b', db) := vSubstInlinedDepth constMap inlineMap b
    (e.updateMData! b', db)
  | .proj _ _ b =>
    let (b', db) := vSubstInlinedDepth constMap inlineMap b
    (e.updateProj! b', db)
  | _ => (e, 0)

private partial def vAbstractFVars (idxOf : Std.HashMap FVarId Nat) (depth : Nat) (e : Expr) : Expr :=
  if !e.hasFVar then e
  else match e with
  | .fvar fid =>
    match idxOf[fid]? with
    | some idx => if idx < depth then .bvar (depth - 1 - idx) else e
    | none => e
  | .app f a => e.updateApp! (vAbstractFVars idxOf depth f) (vAbstractFVars idxOf depth a)
  | .lam _ d b _ => e.updateLambdaE! (vAbstractFVars idxOf depth d) (vAbstractFVars idxOf (depth + 1) b)
  | .forallE _ d b _ => e.updateForallE! (vAbstractFVars idxOf depth d) (vAbstractFVars idxOf (depth + 1) b)
  | .letE _ t v b _ => e.updateLetE! (vAbstractFVars idxOf depth t) (vAbstractFVars idxOf depth v) (vAbstractFVars idxOf (depth + 1) b)
  | .mdata _ b => e.updateMData! (vAbstractFVars idxOf depth b)
  | .proj _ _ b => e.updateProj! (vAbstractFVars idxOf depth b)
  | _ => e

private partial def vScanDeps (fvarToIdx : Std.HashMap FVarId Nat) (hasOpen : Array Bool)
    (j : Nat) (lastUse : Array Nat) (openJ : Bool) (e : Expr) : Array Nat × Bool :=
  if !e.hasFVar then (lastUse, openJ)
  else match e with
  | .fvar fid =>
    match fvarToIdx[fid]? with
    | none => (lastUse, true)
    | some depIdx =>
      let openJ' := openJ || hasOpen[depIdx]!
      let prevLu := lastUse[depIdx]!
      let lu' := if j > prevLu then lastUse.set! depIdx j else lastUse
      (lu', openJ')
  | .app f a =>
    let (lu1, o1) := vScanDeps fvarToIdx hasOpen j lastUse openJ f
    vScanDeps fvarToIdx hasOpen j lu1 o1 a
  | .lam _ d b _ =>
    let (lu1, o1) := vScanDeps fvarToIdx hasOpen j lastUse openJ d
    vScanDeps fvarToIdx hasOpen j lu1 o1 b
  | .forallE _ d b _ =>
    let (lu1, o1) := vScanDeps fvarToIdx hasOpen j lastUse openJ d
    vScanDeps fvarToIdx hasOpen j lu1 o1 b
  | .letE _ t v b _ =>
    let (lu1, o1) := vScanDeps fvarToIdx hasOpen j lastUse openJ t
    let (lu2, o2) := vScanDeps fvarToIdx hasOpen j lu1 o1 v
    vScanDeps fvarToIdx hasOpen j lu2 o2 b
  | .mdata _ b => vScanDeps fvarToIdx hasOpen j lastUse openJ b
  | .proj _ _ b => vScanDeps fvarToIdx hasOpen j lastUse openJ b
  | _ => (lastUse, openJ)

private def vHeadSummary (entries : Array LetEntry) : String := Id.run do
  let mut counts : Std.HashMap String Nat := {}
  for b in entries do
    let fn := b.val.getAppFn
    let key := match fn with
      | .const nm _ => nm.toString
      | .proj nm i _ => s!"proj:{nm}.{i}"
      | .lam .. => "lam"
      | .fvar _ => "fvar"
      | _ => "other"
    counts := counts.insert key (counts.getD key 0 + 1)
  let top := (counts.toArray.qsort fun a b => a.2 > b.2).extract 0 6
  String.intercalate ", " (top.toList.map fun (k, n) => s!"{k}={n}")

private def vWrapConeDepthOnly (kept : Array LetEntry) (fvarToIdx : Std.HashMap FVarId Nat)
    (rootVal : Expr) (constMap : Std.HashMap FVarId Expr) (maxDv : Nat := 48) :
    Expr × Nat × Nat × String := Id.run do
  let mut refCount : Std.HashMap FVarId Nat := vCountFVars {} false rootVal
  let mut visited : Std.HashSet Nat := {}
  let mut idxs : Array Nat := #[]
  let mut stack : Array Nat := #[]
  for fid in vCollectFVars #[] rootVal do
    if !constMap.contains fid then
      if let some idx := fvarToIdx[fid]? then
        if !visited.contains idx then
          visited := visited.insert idx
          stack := stack.push idx
  while !stack.isEmpty do
    let idx := stack.back!
    stack := stack.pop
    idxs := idxs.push idx
    let b := kept[idx]!
    refCount := vCountFVars (vCountFVars refCount false b.type) false b.val
    for fid in vCollectFVars (vCollectFVars #[] b.type) b.val do
      if !constMap.contains fid then
        if let some depIdx := fvarToIdx[fid]? then
          if !visited.contains depIdx then
            visited := visited.insert depIdx
            stack := stack.push depIdx
  let sorted := idxs.qsort (· < ·)
  let liveCount := sorted.size
  let mut inlineMap : Std.HashMap FVarId (Expr × Nat) := {}
  let mut emitted : Array LetEntry := #[]
  for idx in sorted do
    let b := kept[idx]!
    let (ty', _) := vSubstInlinedDepth constMap inlineMap b.type
    let (val', dv) := vSubstInlinedDepth constMap inlineMap b.val
    if refCount.getD b.fvar 0 == 1 && dv < maxDv then
      inlineMap := inlineMap.insert b.fvar (val', dv + 1)
    else
      emitted := emitted.push { b with type := ty', val := val' }
  let (body', _) := vSubstInlinedDepth constMap inlineMap rootVal
  let k := emitted.size
  let mut idxOf : Std.HashMap FVarId Nat := {}
  for j in [:k] do
    idxOf := idxOf.insert emitted[j]!.fvar j
  let mut acc := vAbstractFVars idxOf k body'
  for revIdx in [:k] do
    let j := k - 1 - revIdx
    let b := emitted[j]!
    let ty'' := vAbstractFVars idxOf j b.type
    let val'' := vAbstractFVars idxOf j b.val
    acc := mkLet b.name ty'' val'' acc
  let heads := vHeadSummary emitted
  return (acc, liveCount, k, heads)

private partial def vSubstConsts (constMap : Std.HashMap FVarId Expr) (e : Expr) : Expr :=
  if !e.hasFVar then e
  else match e with
  | .fvar fid => constMap.getD fid e
  | .app f a => e.updateApp! (vSubstConsts constMap f) (vSubstConsts constMap a)
  | .lam _ d b _ => e.updateLambdaE! (vSubstConsts constMap d) (vSubstConsts constMap b)
  | .forallE _ d b _ => e.updateForallE! (vSubstConsts constMap d) (vSubstConsts constMap b)
  | .letE _ t v b _ => e.updateLetE! (vSubstConsts constMap t) (vSubstConsts constMap v) (vSubstConsts constMap b)
  | .mdata _ b => e.updateMData! (vSubstConsts constMap b)
  | .proj _ _ b => e.updateProj! (vSubstConsts constMap b)
  | _ => e

private partial def mkBalancedAnd (items : Array (FVarId × Expr × Expr)) (lo hi : Nat) : Expr × Expr :=
  if lo + 1 >= hi then
    let (_, ty, fv) := items[lo]!
    (ty, fv)
  else
    let mid := (lo + hi) / 2
    let (tyL, valL) := mkBalancedAnd items lo mid
    let (tyR, valR) := mkBalancedAnd items mid hi
    (mkApp2 (mkConst ``And) tyL tyR, mkApp4 (mkConst ``And.intro) tyL tyR valL valR)

private partial def insertBalancedAndProjs (items : Array (FVarId × Expr × Expr)) (lo hi : Nat)
    (cur : Expr) (constMap : Std.HashMap FVarId Expr) : Std.HashMap FVarId Expr :=
  if lo + 1 >= hi then
    constMap.insert items[lo]!.1 cur
  else
    let mid := (lo + hi) / 2
    let m1 := insertBalancedAndProjs items lo mid (.proj ``And 0 cur) constMap
    insertBalancedAndProjs items mid hi (.proj ``And 1 cur) m1

/-- Keep precisely the unexported bindings in this interval needed by a later
slice (including the final body). Dependencies precede their users, so one
backward pass propagates reachability through unexported bindings. -/
private def retireSlice (kept : Array LetEntry) (idxOf : Std.HashMap FVarId Nat)
    (lastUse : Array Nat) (exported : Std.HashMap FVarId Expr) (lo hi : Nat) :
    Array LetEntry := Id.run do
  let mut kept := kept
  let mut needed : Std.HashSet Nat := {}
  for offset in [:hi - lo] do
    let i := hi - 1 - offset
    let b := kept[i]!
    if !exported.contains b.fvar && (lastUse[i]! >= hi || needed.contains i) then
      for fid in vCollectFVars (vCollectFVars #[] b.type) b.val do
        if let some dep := idxOf[fid]? then
          if dep >= lo then needed := needed.insert dep
    else
      kept := kept.set! i default
  return kept

/-- Imported constants and projections indexed by position in the live proof DAG.
All proofs referred to here have already been accepted as declarations. -/
structure SliceCheckpoint where
  key : Name
  liveEntries : Nat
  completedCuts : Nat
  lastCut : Nat
  defs : Nat
  constants : Array (Nat × Expr)
  deriving Inhabited

private def rememberCheckpoint (s : NameMap SliceCheckpoint) (c : SliceCheckpoint) :=
  match s.find? c.key with
  | some prev => if prev.lastCut > c.lastCut then s else s.insert c.key c
  | none => s.insert c.key c

initialize sliceCheckpoints : SimplePersistentEnvExtension SliceCheckpoint (NameMap SliceCheckpoint) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := rememberCheckpoint
    addImportedFn := mkStateFromImportedEntries rememberCheckpoint {} }

inductive SliceResult where
  | complete (proof : Expr) (live emitted chunks : Nat)
  | saved (completed total : Nat)
  deriving Inhabited

/-- Topological slice-frontier chunker for `VecRunner`: partitions the `m`-node proof DAG into
sequential slices of `~sliceStep` live entries at minimum-frontier closed cuts (`openCross == 0`).
At each cut:
1. All live-out data bindings (`_pv_`, `_v_`, `_vel_`) plus any data FVars in live-out proof types
   are hoisted as transparent private `Declaration.defnDecl`s.
2. All live-out proof bindings are bundled into ONE balanced binary `And`-tree `Declaration.thmDecl`
   whose cone covers ONLY the current slice (`emit ≈ 50K–80K`), and mapped back via zero-overhead
   `Expr.proj ``And 0/1` projections!
Every slice permanently retires 100% of its entries and frees Lean's C++ kernel cache upon return,
keeping peak RSS flat (~15–17 GB) even on 5.7M-entry shared DAGs! -/
def checkVecSlices (entries : Array LetEntry) (body : Expr)
    (sliceStep : Nat) (key : Name := .anonymous) (throughPercent : Nat := 100) :
    MetaM SliceResult := do
  unless 0 < throughPercent && throughPercent <= 100 do
    throwError "slice percentage must be between 1 and 100"
  let tP0 ← IO.monoMsNow
  let entryCount := entries.size
  -- Pass 1: global backward liveness from `body`, then drop `keptRev`/`refCount` immediately!
  let (kept, fvarToIdx, singleUse, m) := Id.run do
    let mut refCount : Std.HashMap FVarId Nat := vCountFVars {} false body
    let mut keptRev : Array LetEntry := #[]
    let mut remaining := entries
    for _ in [:entryCount] do
      let b := remaining.back!
      remaining := remaining.pop
      if refCount.getD b.fvar 0 > 0 then
        keptRev := keptRev.push b
        refCount := vCountFVars (vCountFVars refCount false b.type) false b.val
    let m := keptRev.size
    let mut kept : Array LetEntry := Array.mkEmpty m
    let mut singleUse : Array Bool := Array.mkEmpty m
    let mut fvarToIdx : Std.HashMap FVarId Nat := {}
    for j in [:m] do
      let b := keptRev[m - 1 - j]!
      kept := kept.push b
      singleUse := singleUse.push (refCount.getD b.fvar 0 == 1)
      fvarToIdx := fvarToIdx.insert b.fvar j
    (kept, fvarToIdx, singleUse, m)
  let tP1 ← IO.monoMsNow
  traceLog s!"[vsliced] pass1 done in {tP1 - tP0}ms: totalLive={m} (entries={entryCount})"
  if m <= sliceStep + 8000 && throughPercent == 100 then
    let (pf, lc, ec, _) := vWrapConeDepthOnly kept fvarToIdx body {} 64
    traceLog s!"[vsliced] single-shot totalLive={m} emit={ec}"
    return .complete pf lc ec 0
  -- Pass 2: O(m) zero-allocation `hasOpenFVar` + `lastUse` sweep-line to find minimum-frontier cuts!
  let (hasOpen, lastUse, cuts) := Id.run do
    let mut hasOpen : Array Bool := Array.replicate m false
    let mut lastUse : Array Nat := Array.replicate m 0
    for j in [:m] do
      let b := kept[j]!
      let open0 : Bool := b.type.hasMVar || b.type.hasLevelParam || b.val.hasMVar || b.val.hasLevelParam
      let (lu1, open1) := vScanDeps fvarToIdx hasOpen j lastUse open0 b.type
      let (lu2, open2) := vScanDeps fvarToIdx hasOpen j lu1 open1 b.val
      lastUse := lu2
      if open2 then hasOpen := hasOpen.set! j true
    for fid in vCollectFVars #[] body do
      if let some depIdx := fvarToIdx[fid]? then
        lastUse := lastUse.set! depIdx m
    -- Sweep-line counts of bindings crossing each cut point `c` (created `< c` and `lastUse ≥ c`)
    -- IMPORTANT: bind `prev` BEFORE `Array.set!` so Lean keeps RC=1 and mutates in-place!
    let mut endDelta : Array Int := Array.replicate (m + 1) 0
    let mut openEndDelta : Array Int := Array.replicate (m + 1) 0
    for j in [:m] do
      let lu := lastUse[j]!
      if lu > j then
        let d1 := endDelta[j + 1]!
        endDelta := endDelta.set! (j + 1) (d1 + 1)
        if lu < m then
          let d2 := endDelta[lu + 1]!
          endDelta := endDelta.set! (lu + 1) (d2 - 1)
        if hasOpen[j]! then
          let o1 := openEndDelta[j + 1]!
          openEndDelta := openEndDelta.set! (j + 1) (o1 + 1)
          if lu < m then
            let o2 := openEndDelta[lu + 1]!
            openEndDelta := openEndDelta.set! (lu + 1) (o2 - 1)
    let mut liveCross : Array Nat := Array.replicate (m + 1) 0
    let mut openCross : Array Nat := Array.replicate (m + 1) 0
    let mut curLive : Int := 0
    let mut curOpen : Int := 0
    for c in [:m + 1] do
      curLive := curLive + endDelta[c]!
      curOpen := curOpen + openEndDelta[c]!
      liveCross := liveCross.set! c curLive.toNat
      openCross := openCross.set! c curOpen.toNat
    -- Pick minimum-frontier closed cut (`openCross[c] == 0`) inside each `sliceStep` window;
    -- if a window is entirely inside an open binder (`openCross > 0`), fall back to min `liveCross`
    -- Weighted cut planner: weight EVERY `vSubstCap`-reducing proof head directly (not just
    -- `_vel_`/`_vs_`), and search backwards in `[winLo : j + 1]` so NO slice can overshoot
    -- `sliceStep` (`10000`)! This caps every slice at `≤ 12` `vSubstCap`s (`< 6s`, `< 1 GB`
    -- transient kernel cache) while keeping normal `Eq.trans`/`congrArg` slices at `~10,000`
    -- entries (`~1s` each).
    let rec stripLams (fuel : Nat) (e : Expr) : Expr :=
      match fuel, e with
      | n + 1, .lam _ _ b _ => stripLams n b
      | n + 1, .mdata _ b => stripLams n b
      | _, e => e
    let entryWeight (b : LetEntry) : Nat :=
      let s := b.name.toString
      match (stripLams 4 b.val).getAppFn with
      | .const nm _ =>
        if nm == ``VecSubstLe.of_bounds_trans || nm == ``VecSubstLe.of_trans ||
           nm == `QL.MLKEMn256.VecNatSubstLe.of_bounds_trans || nm == `QL.MLKEMn256.VecNatSubstLe.of_trans then 2000
        else if nm == ``vecPair2_unary_polyU_le_at || nm == `QL.MLKEMn256.vnPair2_unary_polyU_le_at ||
                nm == `QL.MLKEMn256.vnPair2_un_pow || nm == `QL.MLKEMn256.vnPair2_un_pow_xcore ||
                nm == `QL.MLKEMn256.vnPair2_pol_val_xcore then 1000
        else if nm == ``treeDepthOf_unary_polyU_le_vec_at || nm == `QL.MLKEMn256.treeDepthOf_unary_polyU_le_vn_at then 500
        else if nm == ``VecLogPolLe.of_pbd_via || nm == ``VecLogPolLe.of_pbd_of_fiber ||
                nm == ``VecLogPolLe.of_pbd_pol_val ||
                nm == `QL.MLKEMn256.VecNatPolLe.of_pbd_via || nm == `QL.MLKEMn256.VecNatPolLe.of_pbd_of_fiber ||
                nm == `QL.MLKEMn256.VecNatPolLe.of_pbd_pol_val then 400
        else if nm == ``VecLogPolLe.of_pbd_le || nm == ``VecLogPolLe.of_pbd_along ||
                nm == ``VecLogPolLe.of_pbd_of_bounds || nm == ``VecLogPolLe.of_subst ||
                nm == `QL.MLKEMn256.VecNatPolLe.of_pbd_le || nm == `QL.MLKEMn256.VecNatPolLe.of_pbd_along ||
                nm == `QL.MLKEMn256.VecNatPolLe.of_pbd_of_bounds || nm == `QL.MLKEMn256.VecNatPolLe.of_subst then 150
        else if nm == ``VecSubstLe.of_bounds_of_sz || nm == ``VecSubstLe.of_bounds_same ||
                nm == `QL.MLKEMn256.VecNatSubstLe.of_bounds_of_sz || nm == `QL.MLKEMn256.VecNatSubstLe.of_bounds_same then 150
        else if s.startsWith "_vel_" then 150
        else if s.startsWith "_vs_" then 60
        else if s.startsWith "_vp_" then 6
        else 1
      | _ =>
        if s.startsWith "_vel_" then 150
        else if s.startsWith "_vs_" then 60
        else if s.startsWith "_vp_" then 6
        else 1
    let mut cuts : Array Nat := #[]
    let mut lastCut : Nat := 0
    let mut curW : Nat := 0
    let mut j : Nat := 0
    while j + 1000 < m do
      curW := curW + entryWeight kept[j]!
      j := j + 1
      if curW >= sliceStep && j > lastCut + 6 then
        let span := j - lastCut
        let win := min 800 (max 6 (span / 4))
        let winLo := max (lastCut + 4) (if j > win then j - win else 1)
        let winHi := min (m - 1) (j + 1)
        let mut bestC : Nat := 0
        let mut bestF : Nat := 1000000000
        for c in [winLo:winHi] do
          if openCross[c]! == 0 && liveCross[c]! < bestF then
            bestF := liveCross[c]!
            bestC := c
        if bestC == 0 then
          for c in [winLo:winHi] do
            if liveCross[c]! < bestF then
              bestF := liveCross[c]!
              bestC := c
        if bestC > lastCut then
          cuts := cuts.push bestC
          lastCut := bestC
          j := bestC
          curW := 0
        else
          curW := 0
    (hasOpen, lastUse, cuts)
  let tP2 ← IO.monoMsNow
  traceLog s!"[vsliced] pass2 done in {tP2 - tP1}ms: plannedCuts={cuts.size} (first={cuts[0]?}, last={cuts.back?})"
  -- Pass 3: execute each slice sequentially, hoisting frontier data defs + 1 balanced-And thmDecl!
  let mut constMap : Std.HashMap FVarId Expr := {}
  let mut chunks : Nat := 0
  let mut defCount : Nat := 0
  let mut prevCut : Nat := 0
  let mut start : Nat := 0
  let finish := if throughPercent == 100 then cuts.size else
    (cuts.takeWhile (· ≤ m * throughPercent / 100)).size
  let mut kept := kept
  if !key.isAnonymous then
    if let some c := (sliceCheckpoints.getState (← getEnv)).find? key then
      unless c.liveEntries == m && c.completedCuts > 0 &&
          cuts[c.completedCuts - 1]? == some c.lastCut do
        throwError "checkpoint for {key} does not match the current proof DAG"
      for (i, e) in c.constants do
        unless i < c.lastCut do throwError "invalid checkpoint index {i}"
        constMap := constMap.insert kept[i]!.fvar e
      start := c.completedCuts
      prevCut := c.lastCut
      defCount := c.defs
      kept := retireSlice kept fvarToIdx lastUse constMap 0 prevCut
  if throughPercent < 100 then
    unless start < finish do throwError "no new closed cut at {throughPercent}%"
    kept := kept.shrink cuts[finish - 1]!
  for cut in cuts.extract start finish do
    -- Gather all frontier indices `i ∈ [prevCut, cut)` with `lastUse[i] ≥ cut` (not yet in `constMap`)
    let mut frontData : Array Nat := #[]
    let mut frontProof : Array Nat := #[]
    for i in [prevCut:cut] do
      if lastUse[i]! >= cut && !hasOpen[i]! then
        let b := kept[i]!
        if !constMap.contains b.fvar then
          if isVecProofBindingName b.name then
            frontProof := frontProof.push i
          else
            frontData := frontData.push i
    -- Also collect any data FVars referenced in `frontProof` types, and transitively close over
    -- `d.type` and `d.val`. Single-use internal data bindings (`singleUse[depIdx]`) that only
    -- appear inside another data binding's `val` are NOT hoisted as separate `defnDecl`s (they
    -- are inlined directly into their sole consumer by `vWrapConeDepthOnly`), cutting `.olean`
    -- constant count and serialization memory dramatically while preserving 100% DAG sharing!
    let mut hoistSet : Std.HashSet Nat := {}
    let mut visited : Std.HashSet Nat := {}
    let mut stack : Array Nat := #[]
    for idx in frontData do
      hoistSet := hoistSet.insert idx
      if !visited.contains idx then
        visited := visited.insert idx
        stack := stack.push idx
    let mut cleanProofs : Array Nat := #[]
    for idx in frontProof do
      let b := kept[idx]!
      -- Verify `b.type` only references data bindings (no proof FVars)
      let mut tyOk := true
      let mut tyData : Array Nat := #[]
      for fid in vCollectFVars #[] b.type do
        if !constMap.contains fid then
          match fvarToIdx[fid]? with
          | none => tyOk := false
          | some depIdx =>
            if isVecProofBindingName kept[depIdx]!.name || hasOpen[depIdx]! then tyOk := false
            else tyData := tyData.push depIdx
      if tyOk then
        cleanProofs := cleanProofs.push idx
        for depIdx in tyData do
          hoistSet := hoistSet.insert depIdx
          if !visited.contains depIdx then
            visited := visited.insert depIdx
            stack := stack.push depIdx
    while !stack.isEmpty do
      let idx := stack.back!
      stack := stack.pop
      let d := kept[idx]!
      for fid in vCollectFVars #[] d.type do
        if !constMap.contains fid then
          if let some depIdx := fvarToIdx[fid]? then
            if !isVecProofBindingName kept[depIdx]!.name && !hasOpen[depIdx]! then
              hoistSet := hoistSet.insert depIdx
              if !visited.contains depIdx then
                visited := visited.insert depIdx
                stack := stack.push depIdx
      for fid in vCollectFVars #[] d.val do
        if !constMap.contains fid then
          if let some depIdx := fvarToIdx[fid]? then
            if !isVecProofBindingName kept[depIdx]!.name && !hasOpen[depIdx]! then
              if !singleUse[depIdx]! then
                hoistSet := hoistSet.insert depIdx
              if !visited.contains depIdx then
                visited := visited.insert depIdx
                stack := stack.push depIdx
    let sortedData := hoistSet.toArray.qsort (· < ·)
    -- Step 3a: hoist frontier/shared data bindings as transparent private `defnDecl`s.
    -- Use `hints := .regular (10000000 + defCount)` so Lean's `lazy_delta_reduction` ALWAYS
    -- unfolds `_smallJ_vdef_*` BEFORE any `QL.Named.*` constant (never unfolding repo DAGs!).
    let tD0 ← IO.monoMsNow
    let mut hoistedDefs : Nat := 0
    let mut skippedDefs : Nat := 0
    for depIdx in sortedData do
      let d := kept[depIdx]!
      if !constMap.contains d.fvar then
        let dTy := vSubstConsts constMap d.type
        if !dTy.hasFVar then
          let dVal0 := vSubstConsts constMap d.val
          let dValOpt : Option Expr :=
            if !dVal0.hasFVar then some dVal0
            else
              let (dVal, _, dEmit, _) := vWrapConeDepthOnly kept fvarToIdx d.val constMap 48
              if !dVal.hasFVar && dEmit <= 2000 then some dVal else none
          if let some dVal := dValOpt then
            let defName ← Lean.mkAuxDeclName (kind := `_smallJ_vdef)
            defCount := defCount + 1
            Lean.addDecl (Declaration.defnDecl {
              name := defName
              levelParams := []
              type := dTy
              value := dVal
              hints := .regular (10000000 + defCount.toUInt32)
              safety := .safe
            })
            constMap := constMap.insert d.fvar (mkConst defName)
            hoistedDefs := hoistedDefs + 1
          else
            skippedDefs := skippedDefs + 1
    let tD1 ← IO.monoMsNow
    -- Step 3b: collect all proof frontier items whose substituted types are now closed
    let mut items : Array (FVarId × Expr × Expr) := #[]
    for idx in cleanProofs do
      let b := kept[idx]!
      if !constMap.contains b.fvar then
        let tyC := vSubstConsts constMap b.type
        if !tyC.hasFVar then
          items := items.push (b.fvar, tyC, mkFVar b.fvar)
    if !items.isEmpty then
      let (conjTy, conjBody) := mkBalancedAnd items 0 items.size
      let (conePf, coneLive, coneEmit, coneHeads) := vWrapConeDepthOnly kept fvarToIdx conjBody constMap 48
      traceLog s!"[vslice #{chunks + 1}/{cuts.size} PREP] cut={cut}/{m} defs={hoistedDefs} (skip={skippedDefs}, {tD1 - tD0}ms) proofs={items.size} live={coneLive} emit={coneEmit} heads=[{coneHeads}]"
      if coneEmit < 250000 then
        let t0 ← IO.monoMsNow
        let auxName ← Lean.mkAuxDeclName (kind := `_smallJ_vslice)
        Lean.addDecl (Declaration.thmDecl {
          name := auxName
          levelParams := []
          type := conjTy
          value := conePf
        })
        let t1 ← IO.monoMsNow
        chunks := chunks + 1
        constMap := insertBalancedAndProjs items 0 items.size (mkConst auxName) constMap
        traceLog s!"[vslice #{chunks}/{cuts.size} DONE] cut={cut}/{m} emit={coneEmit} addDecl={t1 - t0}ms"
      else
        traceLog s!"[vslice SKIP] cut={cut}/{m} coneEmit={coneEmit} >= 250000"
    kept := retireSlice kept fvarToIdx lastUse constMap prevCut cut
    prevCut := cut
  if throughPercent < 100 then
    -- Fresh FVarIds differ across module elaborations. Restore by topological
    -- position and retain the kernel-checked constant or conjunction projection.
    let mut constants := Array.mkEmpty constMap.size
    for (fid, e) in constMap do
      constants := constants.push (fvarToIdx[fid]!, e)
    let checkpoint : SliceCheckpoint := {
      key, liveEntries := m, completedCuts := finish, lastCut := prevCut,
      defs := defCount, constants }
    modifyEnv fun env => sliceCheckpoints.addEntry env checkpoint
    return .saved finish cuts.size
  let (finalPf, finalLive, finalEmit, finalHeads) := vWrapConeDepthOnly kept fvarToIdx body constMap 64
  traceLog s!"[vsliced] final PREP: slices={chunks}, defs={defCount}, finalLive={finalLive}, finalEmit={finalEmit} heads=[{finalHeads}]"
  if finalEmit >= 250000 then
    throwError "wrapVecBindingsChunked: finalEmit={finalEmit} >= 250000 (chunks={chunks}, defs={defCount}, finalLive={finalLive})"
  traceLog s!"[vsliced] done: slices={chunks}, defs={defCount}, finalLive={finalLive}, finalEmit={finalEmit}"
  return .complete finalPf finalLive finalEmit chunks

def wrapVecBindingsChunked (entries : Array LetEntry) (body : Expr)
    (sliceStep : Nat := 25000) : MetaM (Expr × Nat × Nat × Nat) := do
  match ← checkVecSlices entries body sliceStep with
  | .complete pf lc ec chunks => return (pf, lc, ec, chunks)
  | .saved .. => throwError "unexpected partial proof"

/-! ## 4. Exported Tactics -/

open Elab Tactic in
elab "prove_smallJ_depth_vec" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let some (lhs, rhs) := matchLe? gType
      | throwError "prove_smallJ_depth_vec: goal is not an inequality: {gType}"
    let .app (.const ``QL.MLKEMn256.treeDepth _) e := lhs.consumeMData
      | throwError "prove_smallJ_depth_vec: LHS is not `treeDepth e`: {lhs}"
    let some dTarget := natLit? rhs
      | throwError "prove_smallJ_depth_vec: RHS is not a Nat literal: {rhs}"
    let t0 ← IO.monoMsNow
    let (d, nEntries, nPol, _nSubst, _nNat, nPair, entries, pf) ← do
      let polRef ← IO.mkRef ({ extraStopPol := fastExtraStop } : PolEvalMeta.State)
      let vecRef ← IO.mkRef ({} : VecState)
      let ((b, pf), stD) ← (proveDepthCore boundaryStop (vecBoundaryHook polRef vecRef) e
        (some (depthExpose polRef))).run {}
      let stV ← vecRef.get
      let nEntries := stD.entries.size
      let nPol := stV.vPolNodes
      let nSubst := stV.vSubstNodes
      let nNat := stV.vNatNodes
      let nPair := stV.vPairCache.size
      let entries := stD.entries
      polRef.set {}
      vecRef.set {}
      let t1 ← IO.monoMsNow
      let d ← match b with
        | .const d => pure d
        | .param _ => throwError "prove_smallJ_depth_vec: unexpected param bound"
      traceLog s!"[depth_vec] walk done in {t1 - t0} ms: D={d}, entries={nEntries}, vPol={nPol}, vSubst={nSubst}, vNat={nNat}, vPair={nPair}"
      if d > dTarget then
        throwError "prove_smallJ_depth_vec: computed D = {d} > target {dTarget}"
      pure (d, nEntries, nPol, nSubst, nNat, nPair, entries, pf)
    let (fullPf, liveCnt, emitCnt, chunks) ← do
      let t1 ← IO.monoMsNow
      let res ← wrapVecBindingsChunked entries pf
      let t2 ← IO.monoMsNow
      traceLog s!"[depth_vec] wrapVecBindingsChunked done in {t2 - t1} ms: chunks={res.2.2.2}, live={res.2.1}, emitted={res.2.2.1}"
      pure res
    logInfo m!"prove_smallJ_depth_vec: computed D = {d} (target {dTarget}), entries={nEntries}, chunks={chunks}, live={liveCnt}, emitted={emitCnt}, vPol={nPol}, vPair={nPair}"
    let pfFinal :=
      if d == dTarget then fullPf
      else mkApp5 (mkConst ``td_mono) e (mkNatLit d) (mkNatLit dTarget) fullPf (mkNatLeProof d dTarget)
    let t3 ← IO.monoMsNow
    let auxName ← Lean.mkAuxDeclName (kind := `_smallJ_vec_depth)
    Lean.addDecl (Declaration.thmDecl {
      name := auxName
      levelParams := []
      type := gType
      value := pfFinal
    })
    let t4 ← IO.monoMsNow
    traceLog s!"[depth_vec] final Lean.addDecl ({auxName}) KERNEL OK in {t4 - t3} ms!"
    goal.assign (mkConst auxName)

open Elab Tactic in
elab "prove_smallJ_nat_pow_vec" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let some (lhs, rhs) := matchLe? gType
      | throwError "prove_smallJ_nat_pow_vec: goal is not an inequality: {gType}"
    let rhsC := rhs.consumeMData
    let eTarget? :=
      if rhsC.getAppFn.isConstOf ``Nat.pow && rhsC.getAppNumArgs == 2 then natLit? rhsC.getAppArgs[1]!
      else if rhsC.getAppFn.isConstOf ``HPow.hPow && rhsC.getAppNumArgs == 6 then natLit? rhsC.getAppArgs[5]!
      else none
    let some eTarget := eTarget?
      | throwError "prove_smallJ_nat_pow_vec: RHS is not `2 ^ E`: {rhs}"
    let t0 ← IO.monoMsNow
    let (ek, nEntries, nPol, _nSubst, nPair, entries, pf) ← do
      let vecRef ← IO.mkRef ({} : VecState)
      let ((ek, pf), stP) ← ((proveVecNatLogBound lhs).run vecRef).run { extraStopPol := fastExtraStop }
      let stV ← vecRef.get
      let nEntries := stP.entries.size
      let nPol := stV.vPolNodes
      let nSubst := stV.vSubstNodes
      let nPair := stV.vPairCache.size
      let entries := stP.entries
      vecRef.set {}
      let t1 ← IO.monoMsNow
      traceLog s!"[nat_pow_vec] walk done in {t1 - t0} ms: E={ek}, entries={nEntries}, vPol={nPol}, vSubst={nSubst}, vPair={nPair}"
      if ek > eTarget then
        throwError "prove_smallJ_nat_pow_vec: computed E = {ek} > target {eTarget}"
      pure (ek, nEntries, nPol, nSubst, nPair, entries, pf)
    let (fullPf, liveCnt, emitCnt, chunks) ← do
      let t1 ← IO.monoMsNow
      let res ← wrapVecBindingsChunked entries pf
      let t2 ← IO.monoMsNow
      traceLog s!"[nat_pow_vec] wrapVecBindingsChunked done in {t2 - t1} ms: chunks={res.2.2.2}, live={res.2.1}, emitted={res.2.2.1}"
      pure res
    logInfo m!"prove_smallJ_nat_pow_vec: computed E = {ek} (target {eTarget}), entries={nEntries}, chunks={chunks}, live={liveCnt}, emitted={emitCnt}, vPol={nPol}, vPair={nPair}"
    let pfFinal :=
      if ek == eTarget then fullPf
      else mkApp5 (mkConst ``nat_le_pow_mono) lhs (mkNatLit ek) (mkNatLit eTarget) fullPf (mkNatLeProof ek eTarget)
    let auxName ← Lean.mkAuxDeclName (kind := `_smallJ_vec_nat)
    Lean.addDecl (Declaration.thmDecl {
      name := auxName
      levelParams := []
      type := gType
      value := pfFinal
    })
    goal.assign (mkConst auxName)

open Elab Tactic in
elab "prove_smallJ_nat_pow_pair_vec" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let .app (.app (.const ``And _) g1) g2 := gType.consumeMData
      | throwError "prove_smallJ_nat_pow_pair_vec: expected `a ≤ 2 ^ E1 ∧ b ≤ 2 ^ E2`, got {gType}"
    let some (lhs1, rhs1) := matchLe? g1 | throwError "prove_smallJ_nat_pow_pair_vec: bad g1"
    let some (lhs2, rhs2) := matchLe? g2 | throwError "prove_smallJ_nat_pow_pair_vec: bad g2"
    let getExp (rhs : Expr) : Option Nat :=
      let rhsC := rhs.consumeMData
      if rhsC.getAppFn.isConstOf ``Nat.pow && rhsC.getAppNumArgs == 2 then natLit? rhsC.getAppArgs[1]!
      else if rhsC.getAppFn.isConstOf ``HPow.hPow && rhsC.getAppNumArgs == 6 then natLit? rhsC.getAppArgs[5]!
      else none
    let some eT1 := getExp rhs1 | throwError "prove_smallJ_nat_pow_pair_vec: rhs1 not 2^E: {rhs1}"
    let some eT2 := getExp rhs2 | throwError "prove_smallJ_nat_pow_pair_vec: rhs2 not 2^E: {rhs2}"
    let t0 ← IO.monoMsNow
    -- Scope 1: walk only, then immediately drop `stP` and `vecRef` before chunking!
    let (e1, e2, nEntries, nPol, nSubst, nPair, nSums, nLists, entries, pairPf) ← do
      let vecRef ← IO.mkRef ({} : VecState)
      let (((e1, pf1), (e2, pf2)), stP) ← ((do
        let r1 ← proveVecNatLogBound lhs1
        let r2 ← proveVecNatLogBound lhs2
        return (r1, r2)).run vecRef).run { extraStopPol := fastExtraStop }
      let stV ← vecRef.get
      let nEntries := stP.entries.size
      let nPol := stV.vPolNodes
      let nSubst := stV.vSubstNodes
      let nPair := stV.vPairCache.size
      let nSums := stV.vSumCache.size
      let nLists := stV.vListCache.size
      let entries := stP.entries
      vecRef.set {}
      let t1 ← IO.monoMsNow
      traceLog s!"[nat_pow_pair_vec] walk done in {t1 - t0} ms: E1={e1}, E2={e2}, entries={nEntries}, vPol={nPol}, vSubst={nSubst}, vPair={nPair}, vSums={nSums}, vLists={nLists}"
      if e1 > eT1 then throwError "prove_smallJ_nat_pow_pair_vec: E1={e1} > target {eT1}"
      if e2 > eT2 then throwError "prove_smallJ_nat_pow_pair_vec: E2={e2} > target {eT2}"
      let pf1' := if e1 == eT1 then pf1 else mkApp5 (mkConst ``nat_le_pow_mono) lhs1 (mkNatLit e1) (mkNatLit eT1) pf1 (mkNatLeProof e1 eT1)
      let pf2' := if e2 == eT2 then pf2 else mkApp5 (mkConst ``nat_le_pow_mono) lhs2 (mkNatLit e2) (mkNatLit eT2) pf2 (mkNatLeProof e2 eT2)
      let pairPf := mkApp4 (mkConst ``And.intro) g1 g2 pf1' pf2'
      pure (e1, e2, nEntries, nPol, nSubst, nPair, nSums, nLists, entries, pairPf)
    -- Scope 2: chunked kernel verification (frees C++ kernel caches after every chunk!)
    let (fullPf, liveCnt, emitCnt, chunks) ← do
      let t1 ← IO.monoMsNow
      let res ← wrapVecBindingsChunked entries pairPf
      let t2 ← IO.monoMsNow
      traceLog s!"[nat_pow_pair_vec] wrapVecBindingsChunked done in {t2 - t1} ms: chunks={res.2.2.2}, finalLive={res.2.1}, finalEmit={res.2.2.1}"
      pure res
    -- Scope 3: final kernel check on tiny remainder!
    let t3 ← IO.monoMsNow
    let auxName ← Lean.mkAuxDeclName (kind := `_smallJ_vec_pair)
    Lean.addDecl (Declaration.thmDecl {
      name := auxName
      levelParams := []
      type := gType
      value := fullPf
    })
    let t4 ← IO.monoMsNow
    traceLog s!"[nat_pow_pair_vec] final Lean.addDecl ({auxName}) KERNEL OK in {t4 - t3} ms!"
    logInfo m!"prove_smallJ_nat_pow_pair_vec: computed E1 = {e1} (target {eT1}), E2 = {e2} (target {eT2}), entries={nEntries}, chunks={chunks}, finalLive={liveCnt}, finalEmit={emitCnt}, vPol={nPol}, vSubst={nSubst}, vPair={nPair}, vSums={nSums}, vLists={nLists}"
    goal.assign (mkConst auxName)

end VecRunnerMeta

end QL.MLKEMn256
