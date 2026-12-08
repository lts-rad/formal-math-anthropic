/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.PolEval
import QL.MLKEMn256.SmallJ.PolExtStep
import QL.MLKEMn256.SmallJ.PolUnaryBases

/-!
# O(L) Compositional `FastRunner` Engine

Connects `PolEvalMeta` with the 1-call-per-layer `Ctx.Unary` step theorems (`PolExtStep`) and
base theorems (`PolUnaryBases`), collapsing the `3^L` branching of `Ctx.Unary.ext.xdata` inside
`proveLogPol` down to strictly `O(L)` (1 call per layer) and handling `un_const.xcore`,
`un_pow.xcore`, and `pol_val.xcore` in O(1) via compositional log-scale bounds.

Exports tactics:
- `prove_smallJ_depth_fast`
- `prove_smallJ_nat_pow_fast`
- `prove_smallJ_nat_pow_pair_fast`
-/

namespace QL.MLKEMn256

open QL QL.BinaryTree

/-! ## 1. Pair-Cap Wrappers & Polymorphic `LogSubstLe` Combinators -/

theorem logPolPair_of_parts {x : (BinaryTree × Pol) × Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe x.1.2 s1) (h2 : LogPolLe x.2 s2) :
    LogPolPairLe x (LogSummary.max s1 s2) :=
  ⟨h1.mono_max_left, h2.mono_max_right⟩

def lOfBdPairCap (sa12 sa2 sb : LogSummary) : LogSummary :=
  LogSummary.max (lOfBd12Cap sa12 sa2 sb) (lOfBd2Cap sa2 sb)

theorem logPolPair_of_bd (a : (BinaryTree × Pol) × Pol) (b : Pol) {sa12 sa2 sb : LogSummary}
    (ha1 : LogPolLe a.1.2 sa12) (ha2 : LogPolLe a.2 sa2) (hb : LogPolLe b sb) :
    LogPolPairLe (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata a b) (lOfBdPairCap sa12 sa2 sb) :=
  let h := lpol_of_bd ha1 ha2 hb
  ⟨h.1.mono_max_left, h.2.mono_max_right⟩

def lToPolyPairCap (sa12 sa2 : LogSummary) : LogSummary :=
  LogSummary.max (lNatUn12Cap ⟨199, 14, 131, 256, 3⟩ sa12 sa2) (lToPoly2Cap sa2)

theorem logPolPair_toPoly (a : (BinaryTree × Pol) × Pol) {sa12 sa2 : LogSummary}
    (ha1 : LogPolLe a.1.2 sa12) (ha2 : LogPolLe a.2 sa2) :
    LogPolPairLe (QL.Named.Library.Poly.QL.PolyU.toPoly.xdata a) (lToPolyPairCap sa12 sa2) :=
  ⟨(lpol_toPoly_12 ha1 ha2).mono_max_left, (lpol_toPoly_2 ha2).mono_max_right⟩

def lNatMulPairCap (sa12 sa2 sb12 sb2 : LogSummary) : LogSummary :=
  LogSummary.max (lNatBin12Cap ⟨248, 18, 186, 256, 3⟩ sa12 sa2 sb12 sb2) (lNatBin2Cap ⟨11, 3, 1, 256, 3⟩ sa2 sb2)

theorem logPolPair_nat_mul (a b : (BinaryTree × Pol) × Pol) {sa12 sa2 sb12 sb2 : LogSummary}
    (ha1 : LogPolLe a.1.2 sa12) (ha2 : LogPolLe a.2 sa2)
    (hb1 : LogPolLe b.1.2 sb12) (hb2 : LogPolLe b.2 sb2) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.nat_mul.xdata a b) (lNatMulPairCap sa12 sa2 sb12 sb2) :=
  let h := lpol_nat_mul ha1 ha2 hb1 hb2
  ⟨h.1.mono_max_left, h.2.mono_max_right⟩

def lNatPowPairCap (sa12 sa2 sb12 sb2 : LogSummary) : LogSummary :=
  LogSummary.max (lNatBin12Cap ⟨316, 15, 230, 256, 3⟩ sb12 sb2 sa12 sa2) (lNatBin2Cap ⟨24, 5, 6, 256, 3⟩ sb2 sa2)

theorem logPolPair_nat_pow (a b : (BinaryTree × Pol) × Pol) {sa12 sa2 sb12 sb2 : LogSummary}
    (ha1 : LogPolLe a.1.2 sa12) (ha2 : LogPolLe a.2 sa2)
    (hb1 : LogPolLe b.1.2 sb12) (hb2 : LogPolLe b.2 sb2) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.nat_pow.xdata a b) (lNatPowPairCap sa12 sa2 sb12 sb2) :=
  let h := lpol_nat_pow ha1 ha2 hb1 hb2
  ⟨h.1.mono_max_left, h.2.mono_max_right⟩

def lNatSubPairCap (sa12 sa2 sb12 sb2 : LogSummary) : LogSummary :=
  LogSummary.max (lNatBin12Cap ⟨167, 18, 91, 256, 3⟩ sa12 sa2 sb12 sb2) (lNatBin2Cap ⟨27, 5, 8, 256, 3⟩ sa2 sb2)

theorem logPolPair_nat_sub (a b : (BinaryTree × Pol) × Pol) {sa12 sa2 sb12 sb2 : LogSummary}
    (ha1 : LogPolLe a.1.2 sa12) (ha2 : LogPolLe a.2 sa2)
    (hb1 : LogPolLe b.1.2 sb12) (hb2 : LogPolLe b.2 sb2) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.nat_sub.xdata a b) (lNatSubPairCap sa12 sa2 sb12 sb2) :=
  let h := lpol_nat_sub ha1 ha2 hb1 hb2
  ⟨h.1.mono_max_left, h.2.mono_max_right⟩

def lNatSuccPairCap (sa12 sa2 : LogSummary) : LogSummary :=
  LogSummary.max (lNatUn12Cap ⟨137, 16, 90, 256, 3⟩ sa12 sa2) (lNatUn2Cap ⟨11, 2, 1, 256, 3⟩ sa2)

theorem logPolPair_nat_succ (a : (BinaryTree × Pol) × Pol) {sa12 sa2 : LogSummary}
    (ha1 : LogPolLe a.1.2 sa12) (ha2 : LogPolLe a.2 sa2) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata a) (lNatSuccPairCap sa12 sa2) :=
  let h := lpol_nat_succ ha1 ha2
  ⟨h.1.mono_max_left, h.2.mono_max_right⟩

def lUnConstPairCap (ec : ℕ) : LogSummary :=
  LogSummary.max (lUnConst12Cap ec) (lUnConst2Cap ec)

theorem logPolPair_un_const (c : ℕ) {ec : ℕ} (hc : c ≤ 2 ^ ec) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.un_const.xdata c) (lUnConstPairCap ec) :=
  let h := lpol_un_const hc
  ⟨h.1.mono_max_left, h.2.mono_max_right⟩

def lUnConstXCorePairCap (ec : ℕ) : LogSummary :=
  LogSummary.max (lUnConstXCore12Cap ec) (lUnConstXCore2Cap ec)

theorem logPolPair_un_const_xcore (c : ℕ) {ec : ℕ} (hc : c ≤ 2 ^ ec) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata c) (lUnConstXCorePairCap ec) :=
  let h := lpol_un_const_xcore hc
  ⟨h.1.mono_max_left, h.2.mono_max_right⟩

def lPolValXCorePairCap (ls : LogSummary) : LogSummary :=
  LogSummary.max (lPolValXCore12Cap ls) (lPolValXCore2Cap ls)

theorem logPolPair_pol_val_xcore (d : Pol) {ls : LogSummary} (hd : LogPolLe d ls) :
    LogPolPairLe (QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata d) (lPolValXCorePairCap ls) :=
  let h := logPol_pol_val_xcore d hd
  ⟨h.1.mono_max_left, h.2.mono_max_right⟩

def lUnaryExtStepCap (H : LogSummary → LogSummary) (ls : LogSummary) : LogSummary :=
  lUnaryExtOutCap (H (lExtArgCap ls)) ls.ed

theorem logPolPair_unary_ext_step'
    (h : Pol → (BinaryTree × Pol) × Pol) (H : LogSummary → LogSummary)
    (hh : ∀ q lq, LogPolLe q lq → LogPolPairLe (h q) (H lq))
    (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    LogPolPairLe (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p) (lUnaryExtStepCap H ls) :=
  logPolPair_unary_ext_step h H hh p hp

def lUnaryPolyULeStepCap (sc1 : LogSummary) (Sc2 : ℕ → LogSummary)
    (H : LogSummary → LogSummary) (ls : LogSummary) : LogSummary :=
  lPolyULeOutCap sc1 (Sc2 (H ls).width) (H ls)

theorem logPolPair_unary_polyU_le_step'
    (h : Pol → (BinaryTree × Pol) × Pol)
    (c : (BinaryTree × Pol) × (ℕ → Pol × Pol))
    (H : LogSummary → LogSummary)
    (sc1 : LogSummary) (Sc2 : ℕ → LogSummary)
    (hc1 : LogPolLe c.1.2 sc1)
    (hc2 : ∀ w, LogSubstLe c.2 w (Sc2 w))
    (hh : ∀ q lq, LogPolLe q lq → LogPolPairLe (h q) (H lq))
    (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    LogPolPairLe (QL.Named.Library.Poly.QL.PolyU.le.xdata (h p) c)
      (lUnaryPolyULeStepCap sc1 Sc2 H ls) :=
  logPolPair_unary_polyU_le_step h c H sc1 Sc2 hc1 hc2 hh p hp

def lSubstSelfFn (w : ℕ) : LogSummary := ⟨0, w + 1, 0, 1, 1⟩
def lSubstConstFn (s : LogSummary) (_ : ℕ) : LogSummary := s
def lSubstConsFn (sP : LogSummary) (Sτ : ℕ → LogSummary) (w : ℕ) : LogSummary :=
  lConsCap sP (Sτ (Max.max w 1))
def lSubstConsWithFn (sP sS : LogSummary) (Sτ : ℕ → LogSummary) (w : ℕ) : LogSummary :=
  LogSummary.max sP (LogSummary.max sS (Sτ w))
def lSubstShiftFn (Sτ : ℕ → LogSummary) (w : ℕ) : LogSummary :=
  lShiftCap (Sτ w)
def lSubstTransFn (S1 S2 : ℕ → LogSummary) (w : ℕ) : LogSummary :=
  lSubstCap (S1 w) (S2 (S1 w).width)

/-! ## 2. O(L) `FastRunnerMeta` Engine -/

namespace FastRunnerMeta

open Lean Meta DepthCoreMeta PolEvalMeta

def fastExtraStop (nm : Name) : Bool :=
  nm == `QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata ||
  nm == `QL.Named.Library.Poly.QL.Poly.un_const.xdata ||
  nm == `QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata ||
  nm == `QL.Named.Library.Poly.QL.Poly.un_pow.xdata ||
  nm == `QL.Named.Library.Poly.QL.Poly.un_add.xdata ||
  nm == `QL.Named.Library.Poly.QL.Poly.un_mul.xdata ||
  nm == `QL.Named.Library.Poly.QL.Poly.un_succ.xdata ||
  nm == `QL.Named.Library.Poly.QL.PolyU.of_bd.xdata ||
  nm == `QL.Named.Library.Poly.QL.PolyU.toPoly.xdata ||
  nm == `QL.Named.Library.Poly.QL.Poly.nat_mul.xdata ||
  nm == `QL.Named.Library.Poly.QL.Poly.nat_pow.xdata ||
  nm == `QL.Named.Library.Poly.QL.Poly.nat_sub.xdata ||
  nm == `QL.Named.Library.Poly.QL.Poly.nat_succ.xdata ||
  nm == `QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata ||
  nm == `QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata ||
  nm == unaryDgsParsName ||
  nm == `QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata ||
  nm == `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata ||
  nm == `QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata

/-- Lightweight WHNF stopping at `Ctx.Three.binary.xdata` without mutating `whnfCache`. -/
partial def exposeThreeBinary (fuel : Nat) (e : Expr) : PolM Expr := do
  if fuel == 0 then return e
  let e := e.consumeMData
  match e with
  | .fvar fid =>
    match (← get).fvarDef[fid]? with
    | some (_, v) => exposeThreeBinary (fuel - 1) v
    | none => return e
  | .letE _ _ v b _ => exposeThreeBinary (fuel - 1) (b.instantiate1 v)
  | .proj sn idx s =>
    let sv ← exposeThreeBinary (fuel - 1) s
    match (← getEnv).find? sn with
    | some (.inductInfo ind) =>
      match ind.ctors with
      | [ctor] =>
        if sv.getAppFn.isConstOf ctor then
          let args := sv.getAppArgs
          let i := ind.numParams + idx
          if h : i < args.size then exposeThreeBinary (fuel - 1) args[i] else return .proj sn idx sv
        else return .proj sn idx sv
      | _ => return .proj sn idx sv
    | _ => return .proj sn idx sv
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const nm lvls =>
      if nm == `QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata || stopPol nm || fastExtraStop nm then
        return e
      else if nm == ``QL.Named.keep && args.size >= 2 then
        exposeThreeBinary (fuel - 1) (mkAppN args[1]! args[2:])
      else if nm == ``QL.Named.memo && args.size >= 4 then
        exposeThreeBinary (fuel - 1) (mkAppN (mkApp args[3]! (mkConst ``Unit.unit)) args[4:])
      else if nm == ``QL.Named.remember && args.size >= 3 then
        let f := args[2]!
        let fTy := mkForall `x .default args[0]! args[1]!
        let p := mkApp4 (mkConst ``Prod.mk [0, 0]) fTy (mkConst ``Unit) f (mkConst ``Unit.unit)
        exposeThreeBinary (fuel - 1) (mkAppN p args[3:])
      else if nm == ``Prod.fst && args.size >= 3 then
        exposeThreeBinary (fuel - 1) (mkAppN (.proj ``Prod 0 args[2]!) args[3:])
      else if nm == ``Prod.snd && args.size >= 3 then
        exposeThreeBinary (fuel - 1) (mkAppN (.proj ``Prod 1 args[2]!) args[3:])
      else if !(← mustStayLeaf nm) && isAdminDef nm then
        match (← getEnv).find? nm with
        | some (.defnInfo info) =>
          let body := info.value.instantiateLevelParams info.levelParams lvls
          if body.isLambda && args.size > 0 then
            exposeThreeBinary (fuel - 1) (← cbnHeadBeta body args)
          else
            exposeThreeBinary (fuel - 1) (mkAppN body args)
        | _ => return e
      else return e
    | .lam .. =>
      if args.size > 0 then exposeThreeBinary (fuel - 1) (← cbnHeadBeta fn args)
      else return e
    | .fvar fid =>
      match (← get).fvarDef[fid]? with
      | some (_, v) => exposeThreeBinary (fuel - 1) (mkAppN v args)
      | none => return e
    | _ => return e

/-- Prove `∀ w, LogSubstLe σ w (S_expr w)` uniformly across `w : ℕ`. -/
partial def proveLogSubstForall (σ : Expr) : PolM ((Nat → LogSummary) × Expr × Expr) := do
  let substTy := mkForall `n .default (mkConst ``Nat) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``QL.Pol) (mkConst ``QL.Pol))
  let (tv, heq?) ← whnfPolWithEq σ true (some (substTy, Lean.Level.one))
  let wrapForall (res : (Nat → LogSummary) × Expr × Expr) : PolM ((Nat → LogSummary) × Expr × Expr) := do
    match heq? with
    | none => return res
    | some heq =>
      let (sFn, sExpr, pfTv) := res
      return (sFn, sExpr, mkApp5 (mkConst ``logSubst_forall_of_eq) σ tv sExpr heq pfTv)
  let fn := tv.getAppFn
  let args := tv.getAppArgs
  let resTv ← (do
    if fn.isConstOf ``QL.Named.keep && args.size == 2 then
      let (sFn', sExpr', h') ← proveLogSubstForall args[1]!
      let pf :=
        mkLambda `w .default (mkConst ``Nat) <|
        mkApp4 (mkConst ``LogSubstLe.of_keep) args[1]! (mkBVar 0) (mkApp sExpr' (mkBVar 0)) (mkApp h' (mkBVar 0))
      pure (sFn', sExpr', pf)
    else if fn.isConstOf ``QL.Pol.self && args.size == 0 then
      pure (lSubstSelfFn, mkConst ``lSubstSelfFn, mkConst ``LogSubstLe.of_self)
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.same.xdata && args.size == 0 then
      pure (lSubstSelfFn, mkConst ``lSubstSelfFn, mkConst ``LogSubstLe.of_bounds_same)
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.of_parts.xdata && args.size == 0 then
      pure (lSubstSelfFn, mkConst ``lSubstSelfFn, mkConst ``LogSubstLe.of_bounds_of_parts)
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.refl.xdata && args.size == 0 then
      pure (lSubstSelfFn, mkConst ``lSubstSelfFn, mkConst ``LogSubstLe.of_bounds_refl)
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.toOver.xdata && args.size == 2 then
      let τ := args[0]!
      let p := args[1]!
      let (sP, hP) ← proveLogPol p
      let (sFnτ, sExprτ, hτ) ← proveLogSubstForall τ
      let sPExpr := mkLogSummaryExpr sP
      let sFn := lSubstConsFn sP sFnτ
      let sExpr := mkApp2 (mkConst ``lSubstConsFn) sPExpr sExprτ
      let maxW1 := mkApp2 (mkConst ``Nat.max) (mkBVar 0) (mkNatLit 1)
      let pf :=
        mkLambda `w .default (mkConst ``Nat) <|
        mkAppN (mkConst ``LogSubstLe.of_bounds_toOver)
          #[τ, p, mkBVar 0, sPExpr, mkApp sExprτ maxW1, hP, mkApp hτ maxW1]
      pure (sFn, sExpr, pf)
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.older.xdata && args.size == 1 then
      let σ' := args[0]!
      let (sFn', sExpr', h') ← proveLogSubstForall σ'
      let sFn := lSubstShiftFn sFn'
      let sExpr := mkApp (mkConst ``lSubstShiftFn) sExpr'
      let pf :=
        mkLambda `w .default (mkConst ``Nat) <|
        mkApp4 (mkConst ``LogSubstLe.of_bounds_older) σ' (mkBVar 0) (mkApp sExpr' (mkBVar 0)) (mkApp h' (mkBVar 0))
      pure (sFn, sExpr, pf)
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.trans.xdata && args.size == 2 then
      let σ' := args[0]!
      let τ' := args[1]!
      let (sFn1, sExpr1, h1) ← proveLogSubstForall τ'
      let (sFn2, sExpr2, h2) ← proveLogSubstForall σ'
      let sFn := lSubstTransFn sFn1 sFn2
      let sExpr := mkApp2 (mkConst ``lSubstTransFn) sExpr1 sExpr2
      let s1w := mkApp sExpr1 (mkBVar 0)
      let w1 := mkApp (mkConst ``LogSummary.width) s1w
      let pf :=
        mkLambda `w .default (mkConst ``Nat) <|
        mkAppN (mkConst ``LogSubstLe.of_bounds_trans)
          #[σ', τ', mkBVar 0, s1w, mkApp sExpr2 w1, mkApp h1 (mkBVar 0), mkApp h2 w1]
      pure (sFn, sExpr, pf)
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.of_sz.xdata && args.size == 1 then
      let p := args[0]!
      let (sP, hP) ← proveLogPol p
      let sRes := LogSummary.max sP sP
      let sFn := lSubstConstFn sRes
      let sExpr := mkApp (mkConst ``lSubstConstFn) (mkLogSummaryExpr sRes)
      let pf :=
        mkLambda `w .default (mkConst ``Nat) <|
        mkApp4 (mkConst ``LogSubstLe.of_bounds_of_sz) p (mkBVar 0) (mkLogSummaryExpr sP) hP
      pure (sFn, sExpr, pf)
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.pull.xdata && args.size == 1 then
      let σ' := args[0]!
      let (sFn', sExpr', h') ← proveLogSubstForall σ'
      let pf :=
        mkLambda `w .default (mkConst ``Nat) <|
        mkApp4 (mkConst ``LogSubstLe.of_bounds_pull) σ' (mkBVar 0) (mkApp sExpr' (mkBVar 0)) (mkApp h' (mkBVar 0))
      pure (sFn', sExpr', pf)
    else if fn.isConstOf ``QL.Pol.recall && args.size == 2 then
      let tbl ← whnfPol args[0]!
      if tbl.getAppFn.isConstOf ``QL.Pol.table && tbl.getAppNumArgs == 2 then
        let nExpr := tbl.getAppArgs[0]!
        let τ := args[1]!
        let (sFn, sExpr, hτ) ← proveLogSubstForall τ
        let pf :=
          mkLambda `w .default (mkConst ``Nat) <|
          mkApp5 (mkConst ``LogSubstLe.of_recall) nExpr τ (mkBVar 0) (mkApp sExpr (mkBVar 0)) (mkApp hτ (mkBVar 0))
        pure (sFn, sExpr, pf)
      else throwError "proveLogSubstForall: recall without Pol.table: {tv}"
    else if fn.isConstOf ``QL.Pol.cons && args.size == 2 then
      let p := args[0]!
      let τ := args[1]!
      let (sP, hP) ← proveLogPol p
      let (sFnτ, sExprτ, hτ) ← proveLogSubstForall τ
      let sPExpr := mkLogSummaryExpr sP
      let sFn := lSubstConsFn sP sFnτ
      let sExpr := mkApp2 (mkConst ``lSubstConsFn) sPExpr sExprτ
      let maxW1 := mkApp2 (mkConst ``Nat.max) (mkBVar 0) (mkNatLit 1)
      let pf :=
        mkLambda `w .default (mkConst ``Nat) <|
        mkAppN (mkConst ``LogSubstLe.of_cons)
          #[p, τ, mkBVar 0, sPExpr, mkApp sExprτ maxW1, hP, mkApp hτ maxW1]
      pure (sFn, sExpr, pf)
    else if fn.isConstOf ``QL.Pol.consWith && args.size == 3 then
      let p := args[0]!
      let sThunk := args[1]!
      let τ := args[2]!
      let (sP, hP) ← proveLogPol p
      let sGet := mkApp2 (mkConst ``Thunk.get [0]) (mkConst ``QL.Pol) sThunk
      let (sS, hS) ← proveLogPol sGet
      let (sFnτ, sExprτ, hτ) ← proveLogSubstForall τ
      let sPExpr := mkLogSummaryExpr sP
      let sSExpr := mkLogSummaryExpr sS
      let sFn := lSubstConsWithFn sP sS sFnτ
      let sExpr := mkApp3 (mkConst ``lSubstConsWithFn) sPExpr sSExpr sExprτ
      let pf :=
        mkLambda `w .default (mkConst ``Nat) <|
        mkAppN (mkConst ``LogSubstLe.of_consWith)
          #[p, sThunk, τ, mkBVar 0, sPExpr, sSExpr, mkApp sExprτ (mkBVar 0), hP, hS, mkApp hτ (mkBVar 0)]
      pure (sFn, sExpr, pf)
    else match tv with
      | .lam _ _ body _ =>
        if !body.hasLooseBVar 0 then
          let bv ← whnfPol body
          if bv.getAppFn.isConstOf ``Prod.mk && bv.getAppNumArgs == 4 then
            let bargs := bv.getAppArgs
            let p1 := bargs[2]!
            let p2 := bargs[3]!
            let (s1, h1) ← proveLogPol p1
            let (s2, h2) ← proveLogPol p2
            let sRes := LogSummary.max s1 s2
            let sFn := lSubstConstFn sRes
            let sExpr := mkApp (mkConst ``lSubstConstFn) (mkLogSummaryExpr sRes)
            let pf :=
              mkLambda `w .default (mkConst ``Nat) <|
              mkAppN (mkConst ``LogSubstLe.of_const)
                #[p1, p2, mkLogSummaryExpr s1, mkLogSummaryExpr s2, mkBVar 0, h1, h2]
            pure (sFn, sExpr, pf)
          else throwError "proveLogSubstForall: non-Prod constant lambda: {bv}"
        else
          match body with
          | .app (.app (.app (.app (.const ``Prod.mk _) _) _) p1) p2 =>
            match p1, p2 with
            | .app (.const ``QL.Pol.shift _) x1, .app (.const ``QL.Pol.shift _) x2 =>
              match matchProdProj? x1, matchProdProj? x2 with
              | some (0, .app σ' (.bvar 0)), some (1, .app σ'' (.bvar 0)) =>
                if σ' == σ'' then
                  let (sFn', sExpr', h') ← proveLogSubstForall σ'
                  let sFn := lSubstShiftFn sFn'
                  let sExpr := mkApp (mkConst ``lSubstShiftFn) sExpr'
                  let pf :=
                    mkLambda `w .default (mkConst ``Nat) <|
                    mkApp4 (mkConst ``LogSubstLe.of_shift) σ' (mkBVar 0) (mkApp sExpr' (mkBVar 0)) (mkApp h' (mkBVar 0))
                  pure (sFn, sExpr, pf)
                else throwError "proveLogSubstForall: shift mismatch"
              | _, _ => throwError "proveLogSubstForall: unexpected shift body: {p1}"
            | .app (.app (.const ``QL.Pol.subst _) x1) τ1, .app (.app (.const ``QL.Pol.subst _) x2) τ2 =>
              match matchProdProj? x1, matchProdProj? x2 with
              | some (0, .app σ' (.bvar 0)), some (1, .app σ'' (.bvar 0)) =>
                if σ' == σ'' && τ1 == τ2 then
                  let (sFn1, sExpr1, h1) ← proveLogSubstForall σ'
                  let (sFn2, sExpr2, h2) ← proveLogSubstForall τ1
                  let sFn := lSubstTransFn sFn1 sFn2
                  let sExpr := mkApp2 (mkConst ``lSubstTransFn) sExpr1 sExpr2
                  let s1w := mkApp sExpr1 (mkBVar 0)
                  let w1 := mkApp (mkConst ``LogSummary.width) s1w
                  let pf :=
                    mkLambda `w .default (mkConst ``Nat) <|
                    mkAppN (mkConst ``LogSubstLe.of_trans)
                      #[σ', τ1, mkBVar 0, s1w, mkApp sExpr2 w1, mkApp h1 (mkBVar 0), mkApp h2 w1]
                  pure (sFn, sExpr, pf)
                else throwError "proveLogSubstForall: trans mismatch"
              | _, _ => throwError "proveLogSubstForall: unexpected trans body: {p1}"
            | _, _ => throwError "proveLogSubstForall: unexpected Prod.mk body: {body}"
          | _ =>
            if body.isApp && body.appArg! == .bvar 0 && !body.appFn!.hasLooseBVar 0 then
              proveLogSubstForall body.appFn!
            else throwError "proveLogSubstForall: unhandled lambda body: {body}"
      | _ => throwError "proveLogSubstForall: unhandled subst term: {tv}")
  wrapForall resTv

/-- Prove `∀ q, LogPolLe q ls → LogPolPairLe (h q) sOut` at concrete literal `ls`
with `let`-memoization at every layer (zero higher-order WHNF duplication!). -/
partial def provePolUnaryAt (h : Expr) (ls : LogSummary) :
    PolM (LogSummary × Expr) := do
  if let some res := (← get).unaryPolCache[(h, lsKey ls)]? then return res
  let (hv, heq?) ← whnfPolWithEq h
  let lsExpr := mkLogSummaryExpr ls
  let wrapResult (sOut : LogSummary) (fvHv : Expr) : PolM (LogSummary × Expr) := do
    match heq? with
    | none =>
      if hv != h then
        modify fun st => { st with unaryPolCache := st.unaryPolCache.insert (h, lsKey ls) (sOut, fvHv) }
      return (sOut, fvHv)
    | some heq =>
      let pfH := mkApp6 (mkConst ``logPolPair_unary_of_eq) h hv lsExpr (mkLogSummaryExpr sOut) heq fvHv
      emitUnaryPolProof h ls sOut pfH
  if hv != h then
    if let some (sOut, fvHv) := (← get).unaryPolCache[(hv, lsKey ls)]? then
      return ← wrapResult sOut fvHv
  let fn := hv.getAppFn
  let args := hv.getAppArgs
  let (sOut, fvHv) ←
    if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata && args.size == 1 then
      let d0 := args[0]!
      let (sd12, hd) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 d0))
      let sdExpr := mkLogSummaryExpr sd12
      let sOut := lUnaryOfSzPolCap sd12 ls
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkLogPolLeType (mkBVar 0) ls) <|
        mkApp6 (mkConst ``logPol_unary_of_sz) d0 (mkBVar 1) sdExpr lsExpr hd (mkBVar 0)
      emitUnaryPolProof hv ls sOut pf
    else if fn.isConstOf unaryDgsParsName && args.size == 0 then
      let sOut := lUnaryDgsParsPolCap ls
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkLogPolLeType (mkBVar 0) ls) <|
        mkApp3 (mkConst ``logPol_unary_dgsPars) (mkBVar 1) lsExpr (mkBVar 0)
      emitUnaryPolProof hv ls sOut pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata && args.size == 1 then
      let h' := args[0]!
      let (sH, hh') ← provePolUnaryAt h' ls
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkLogPolLeType (mkBVar 0) ls) <|
        mkApp6 (mkConst ``logPolPair_unary_sub_at) h' (mkBVar 1) lsExpr (mkLogSummaryExpr sH) (mkBVar 0) hh'
      emitUnaryPolProof hv ls sH pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata && args.size == 1 then
      let h' := args[0]!
      let sArg := lExtArgCap ls
      let (sH, hh') ← provePolUnaryAt h' sArg
      let sOut := lUnaryExtOutCap sH ls.ed
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkLogPolLeType (mkBVar 0) ls) <|
        mkApp6 (mkConst ``logPolPair_unary_ext_at) h' (mkBVar 1) lsExpr (mkLogSummaryExpr sH) (mkBVar 0) hh'
      emitUnaryPolProof hv ls sOut pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata && args.size == 1 then
      let h' := args[0]!
      let sSub := lConsSelfCap ls
      let sArg := lExtArgCap sSub
      let (sH, hh') ← provePolUnaryAt h' sArg
      let sOut := lPolyULeSelfCap ⟨3, 0, 0, 0, 1⟩ (lUnaryExtOutCap sH sSub.ed)
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkLogPolLeType (mkBVar 0) ls) <|
        mkApp6 (mkConst ``logPolPair_unary_cons_at) h' (mkBVar 1) lsExpr (mkLogSummaryExpr sH) (mkBVar 0) hh'
      emitUnaryPolProof hv ls sOut pf
    else match hv with
      | .lam _ _ body _ =>
        let rec zetaBody : Expr → Expr
          | .letE _ _ v b _ => zetaBody (b.instantiate1 v)
          | .mdata _ b => zetaBody b
          | e => e
        let zb := zetaBody body
        if zb.isApp && zb.appArg! == .bvar 0 && !zb.appFn!.hasLooseBVar 0 then
          provePolUnaryAt zb.appFn! ls
        else if zb.getAppFn.isConstOf `QL.Named.Library.Poly.QL.PolyU.le.xdata && zb.getAppNumArgs == 2 then
          let arg0 := zb.getAppArgs[0]!
          let cExpr := zb.getAppArgs[1]!
          if arg0.isApp && arg0.appArg! == .bvar 0 && !arg0.appFn!.hasLooseBVar 0 && !cExpr.hasLooseBVar 0 then
            let h' := arg0.appFn!
            let (sH, hh') ← provePolUnaryAt h' ls
            let (sc1, hc1) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 cExpr))
            let (sc2, hc2) ← proveLogSubst (.proj ``Prod 1 cExpr) sH.width
            let sOut := lPolyULeOutCap sc1 sc2 sH
            let pf :=
              mkLambda `q .default (mkConst ``QL.Pol) <|
              mkLambda `hq .default (mkLogPolLeType (mkBVar 0) ls) <|
              mkAppN (mkConst ``logPolPair_unary_polyU_le_at)
                #[h', cExpr, mkBVar 1, lsExpr, mkLogSummaryExpr sH, mkLogSummaryExpr sc1, mkLogSummaryExpr sc2,
                  mkBVar 0, hc1, hc2, hh']
            emitUnaryPolProof hv ls sOut pf
          else throwError "provePolUnaryAt: unhandled PolyU.le lambda: {zb}"
        else if zb.getAppFn.isConstOf `QL.Named.Library.Poly.QL.PolyU.of_bd.xdata && zb.getAppNumArgs == 2 then
          let a1 := zb.getAppArgs[0]!
          let a2 := zb.getAppArgs[1]!
          match matchProdProj? a1, matchProdProj? a2 with
          | some (0, .app f1 (.bvar 0)), some (1, .app f2 (.bvar 0)) =>
            if f1 == f2 && !f1.hasLooseBVar 0 then
              let fv ← exposeThreeBinary 64 f1
              if fv.getAppFn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata && fv.getAppNumArgs == 3 then
                let hx := fv.getAppArgs[0]!
                let hy := fv.getAppArgs[1]!
                let hz := fv.getAppArgs[2]!
                let (sx12, hhx1) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 hx))
                let (sx2, hhx2) ← proveLogPol (.proj ``Prod 1 hx)
                let (sy12, hhy1) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 hy))
                let (sy2, hhy2) ← proveLogPol (.proj ``Prod 1 hy)
                let (sz12, hhz1) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 hz))
                let (sz2, hhz2) ← proveLogPol (.proj ``Prod 1 hz)
                let sOut := lThreeBinaryOfBdCap sx12 sx2 sy12 sy2 sz12 sz2 ls
                let pf :=
                  mkLambda `q .default (mkConst ``QL.Pol) <|
                  mkLambda `hq .default (mkLogPolLeType (mkBVar 0) ls) <|
                  mkAppN (mkConst ``logPol_of_bd_three_binary)
                    #[hx, hy, hz, mkBVar 1,
                      mkLogSummaryExpr sx12, mkLogSummaryExpr sx2,
                      mkLogSummaryExpr sy12, mkLogSummaryExpr sy2,
                      mkLogSummaryExpr sz12, mkLogSummaryExpr sz2,
                      lsExpr, hhx1, hhx2, hhy1, hhy2, hhz1, hhz2, mkBVar 0]
                emitUnaryPolProof hv ls sOut pf
              else throwError "provePolUnaryAt: unhandled of_bd inner fn: {fv}"
            else throwError "provePolUnaryAt: unhandled of_bd lambda: {zb}"
          | _, _ => throwError "provePolUnaryAt: unhandled of_bd args: {zb}"
        else throwError "provePolUnaryAt: unhandled lambda: {hv}"
      | _ => throwError "provePolUnaryAt: unhandled base: {hv}"
  wrapResult sOut fvHv

/-- O(L) pair hook installed into `PolEvalMeta.pairHookRef` during fast runs. -/
partial def fastPairHook (x : Expr) : PolM (Option (LogSummary × Expr)) := do
  if let some res := (← get).pairCache[x]? then return some res
  let provePair (a : Expr) : PolM (LogSummary × Expr) := do
    if let some res := (← get).pairCache[a]? then return res
    let (av, heq?) ← whnfPolWithEq a
    let (sOut, fvAv) ← do
      if let some res ← fastPairHook av then pure res
      else
        let (s1, h1) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 av))
        let (s2, h2) ← proveLogPol (.proj ``Prod 1 av)
        let sOut := LogSummary.max s1 s2
        let pf := mkApp5 (mkConst ``logPolPair_of_parts) av (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) h1 h2
        emitPairProof av sOut pf
    match heq? with
    | none => return (sOut, fvAv)
    | some heq =>
      let pfA := mkApp5 (mkConst ``logPolPair_of_eq) a av (mkLogSummaryExpr sOut) heq fvAv
      emitPairProof a sOut pfA
  let fn := x.getAppFn
  let args := x.getAppArgs
  if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata && args.size == 1 then
    let c := args[0]!
    let (ec, hc) ← proveNatLogBound c
    let sOut := lUnConstXCorePairCap ec
    let pf := mkApp3 (mkConst ``logPolPair_un_const_xcore) c (mkNatLit ec) hc
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_const.xdata && args.size == 1 then
    let c := args[0]!
    let (ec, hc) ← proveNatLogBound c
    let sOut := lUnConstPairCap ec
    let pf := mkApp3 (mkConst ``logPolPair_un_const) c (mkNatLit ec) hc
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata && args.size == 1 then
    let k := args[0]!
    let (ek, hk) ← proveNatLogBound k
    let sOut := lUnPowXCoreCap ek
    let pf := mkApp3 (mkConst ``logPolPair_un_pow_xcore_le) k (mkNatLit ek) hk
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_pow.xdata && args.size == 2 then
    let a := args[0]!
    let c := args[1]!
    let (sA, hA) ← provePair a
    let (ec, hc) ← proveNatLogBound c
    let sOut := lUnPowCap sA ec
    let pf := mkApp6 (mkConst ``logPolPair_un_pow) a (mkLogSummaryExpr sA) hA c (mkNatLit ec) hc
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_add.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sA, hA) ← provePair a
    let (sB, hB) ← provePair b
    let sOut := lUnAddCap sA sB
    let pf := mkApp6 (mkConst ``logPolPair_un_add) a b (mkLogSummaryExpr sA) (mkLogSummaryExpr sB) hA hB
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_mul.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sA, hA) ← provePair a
    let (sB, hB) ← provePair b
    let sOut := lUnMulCap sA sB
    let pf := mkApp6 (mkConst ``logPolPair_un_mul) a b (mkLogSummaryExpr sA) (mkLogSummaryExpr sB) hA hB
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_succ.xdata && args.size == 1 then
    let a := args[0]!
    let (sA, hA) ← provePair a
    let sOut := lUnSuccCap sA
    let pf := mkApp3 (mkConst ``logPolPair_un_succ) a (mkLogSummaryExpr sA) hA
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.PolyU.of_bd.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sa12, ha1) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveLogPol (.proj ``Prod 1 a)
    let (sb, hb) ← proveLogPol b
    let sOut := lOfBdPairCap sa12 sa2 sb
    let pf := mkAppN (mkConst ``logPolPair_of_bd)
      #[a, b, mkLogSummaryExpr sa12, mkLogSummaryExpr sa2, mkLogSummaryExpr sb, ha1, ha2, hb]
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.PolyU.toPoly.xdata && args.size == 1 then
    let a := args[0]!
    let (sa12, ha1) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveLogPol (.proj ``Prod 1 a)
    let sOut := lToPolyPairCap sa12 sa2
    let pf := mkApp5 (mkConst ``logPolPair_toPoly) a (mkLogSummaryExpr sa12) (mkLogSummaryExpr sa2) ha1 ha2
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.nat_mul.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sa12, ha1) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveLogPol (.proj ``Prod 1 a)
    let (sb12, hb1) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 b))
    let (sb2, hb2) ← proveLogPol (.proj ``Prod 1 b)
    let sOut := lNatMulPairCap sa12 sa2 sb12 sb2
    let pf := mkAppN (mkConst ``logPolPair_nat_mul)
      #[a, b, mkLogSummaryExpr sa12, mkLogSummaryExpr sa2, mkLogSummaryExpr sb12, mkLogSummaryExpr sb2, ha1, ha2, hb1, hb2]
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.nat_pow.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sa12, ha1) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveLogPol (.proj ``Prod 1 a)
    let (sb12, hb1) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 b))
    let (sb2, hb2) ← proveLogPol (.proj ``Prod 1 b)
    let sOut := lNatPowPairCap sa12 sa2 sb12 sb2
    let pf := mkAppN (mkConst ``logPolPair_nat_pow)
      #[a, b, mkLogSummaryExpr sa12, mkLogSummaryExpr sa2, mkLogSummaryExpr sb12, mkLogSummaryExpr sb2, ha1, ha2, hb1, hb2]
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.nat_sub.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sa12, ha1) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveLogPol (.proj ``Prod 1 a)
    let (sb12, hb1) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 b))
    let (sb2, hb2) ← proveLogPol (.proj ``Prod 1 b)
    let sOut := lNatSubPairCap sa12 sa2 sb12 sb2
    let pf := mkAppN (mkConst ``logPolPair_nat_sub)
      #[a, b, mkLogSummaryExpr sa12, mkLogSummaryExpr sa2, mkLogSummaryExpr sb12, mkLogSummaryExpr sb2, ha1, ha2, hb1, hb2]
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.nat_succ.xdata && args.size == 1 then
    let a := args[0]!
    let (sa12, ha1) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveLogPol (.proj ``Prod 1 a)
    let sOut := lNatSuccPairCap sa12 sa2
    let pf := mkApp5 (mkConst ``logPolPair_nat_succ) a (mkLogSummaryExpr sa12) (mkLogSummaryExpr sa2) ha1 ha2
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata && args.size == 1 then
    let d := args[0]!
    let (ls, hd) ← proveLogPol d
    let sOut := lPolValXCorePairCap ls
    let pf := mkApp3 (mkConst ``logPolPair_pol_val_xcore) d (mkLogSummaryExpr ls) hd
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata && args.size == 2 then
    let d0 := args[0]!
    let p := args[1]!
    let (sd12, hd) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 d0))
    let (ls, hp) ← proveLogPol p
    let sOut := lUnaryOfSzPolCap sd12 ls
    let pf := mkApp6 (mkConst ``logPol_unary_of_sz) d0 p (mkLogSummaryExpr sd12) (mkLogSummaryExpr ls) hd hp
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf unaryDgsParsName && args.size == 1 then
    let p := args[0]!
    let (ls, hp) ← proveLogPol p
    let sOut := lUnaryDgsParsPolCap ls
    let pf := mkApp3 (mkConst ``logPol_unary_dgsPars) p (mkLogSummaryExpr ls) hp
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata && args.size == 2 then
    let h := args[0]!
    let p := args[1]!
    let (ls, hp) ← proveLogPol p
    let (sH, hh) ← provePolUnaryAt h ls
    let pf := mkApp6 (mkConst ``logPolPair_unary_sub_at) h p (mkLogSummaryExpr ls) (mkLogSummaryExpr sH) hp hh
    return some (← emitPairProof x sH pf)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata && args.size == 2 then
    let h := args[0]!
    let p := args[1]!
    let (ls, hp) ← proveLogPol p
    let sArg := lExtArgCap ls
    let (sH, hh) ← provePolUnaryAt h sArg
    let sOut := lUnaryExtOutCap sH ls.ed
    let pf := mkApp6 (mkConst ``logPolPair_unary_ext_at) h p (mkLogSummaryExpr ls) (mkLogSummaryExpr sH) hp hh
    return some (← emitPairProof x sOut pf)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata && args.size == 2 then
    let h := args[0]!
    let p := args[1]!
    let (ls, hp) ← proveLogPol p
    let sSub := lConsSelfCap ls
    let sArg := lExtArgCap sSub
    let (sH, hh) ← provePolUnaryAt h sArg
    let sOut := lPolyULeSelfCap ⟨3, 0, 0, 0, 1⟩ (lUnaryExtOutCap sH sSub.ed)
    let pf := mkApp6 (mkConst ``logPolPair_unary_cons_at) h p (mkLogSummaryExpr ls) (mkLogSummaryExpr sH) hp hh
    return some (← emitPairProof x sOut pf)
  else
    return none

def withFastPairHook {α : Type} (act : MetaM α) : MetaM α := do
  let prev ← pairHookRef.get
  pairHookRef.set fastPairHook
  try act finally pairHookRef.set prev

open Elab Tactic in
elab "prove_smallJ_depth_fast" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let some (lhs, rhs) := matchLe? gType
      | throwError "prove_smallJ_depth_fast: goal is not an inequality: {gType}"
    let .app (.const ``QL.MLKEMn256.treeDepth _) e := lhs.consumeMData
      | throwError "prove_smallJ_depth_fast: LHS is not `treeDepth e`: {lhs}"
    let some dTarget := natLit? rhs
      | throwError "prove_smallJ_depth_fast: RHS is not a Nat literal: {rhs}"
    withFastPairHook do
      let t0 ← IO.monoMsNow
      let polRef ← IO.mkRef ({ extraStopPol := fastExtraStop } : PolEvalMeta.State)
      let ((b, pf), stD) ← (proveDepthCore boundaryStop (fullBoundaryHook polRef) e
        (some (depthExpose polRef))).run {}
      let stP ← polRef.get
      let nEntries := stD.entries.size
      let nPol := stP.polNodes
      let nSubst := stP.substNodes
      let nNat := stP.natNodes
      let nPair := stP.pairCache.size
      let entries := stD.entries
      -- Release all walk caches before wrapping/kernel-checking to save ~5-8 GB RAM
      polRef.set {}
      let t1 ← IO.monoMsNow
      let d ← match b with
        | .const d => pure d
        | .param _ => throwError "prove_smallJ_depth_fast: unexpected param bound"
      traceLog s!"[depth_fast] walk done in {t1 - t0} ms: D={d}, entries={nEntries}, polNodes={nPol}, substNodes={nSubst}, natNodes={nNat}, pairCache={nPair}"
      if d > dTarget then
        throwError "prove_smallJ_depth_fast: computed D = {d} > target {dTarget}"
      let (fullPf, liveCnt, emitCnt, chunks) ← DepthCoreMeta.wrapLiveBindingsChunked entries pf
      let t2 ← IO.monoMsNow
      traceLog s!"[depth_fast] wrapLiveBindingsChunked done in {t2 - t1} ms: chunks={chunks}, live={liveCnt}, emitted={emitCnt} (assigning to kernel)..."
      logInfo m!"prove_smallJ_depth_fast: computed D = {d} (target {dTarget}), entries={nEntries}, chunks={chunks}, live={liveCnt}, emitted={emitCnt}, polNodes={nPol}, pairCache={nPair}"
      let pfFinal :=
        if d == dTarget then fullPf
        else mkApp5 (mkConst ``td_mono) e (mkNatLit d) (mkNatLit dTarget) fullPf (mkNatLeProof d dTarget)
      let t3 ← IO.monoMsNow
      let auxName ← Lean.mkAuxDeclName (kind := `_smallJ_final)
      Lean.addDecl (Declaration.thmDecl {
        name := auxName
        levelParams := []
        type := gType
        value := pfFinal
      })
      let t4 ← IO.monoMsNow
      traceLog s!"[depth_fast] final Lean.addDecl ({auxName}) KERNEL OK in {t4 - t3} ms!"
      goal.assign (mkConst auxName)

open Elab Tactic in
elab "prove_smallJ_nat_pow_fast" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let some (lhs, rhs) := matchLe? gType
      | throwError "prove_smallJ_nat_pow_fast: goal is not an inequality: {gType}"
    let rhsC := rhs.consumeMData
    let eTarget? :=
      if rhsC.getAppFn.isConstOf ``Nat.pow && rhsC.getAppNumArgs == 2 then natLit? rhsC.getAppArgs[1]!
      else if rhsC.getAppFn.isConstOf ``HPow.hPow && rhsC.getAppNumArgs == 6 then natLit? rhsC.getAppArgs[5]!
      else none
    let some eTarget := eTarget?
      | throwError "prove_smallJ_nat_pow_fast: RHS is not `2 ^ E`: {rhs}"
    withFastPairHook do
      let t0 ← IO.monoMsNow
      let ((ek, pf), stP) ← (proveNatLogBound lhs).run { extraStopPol := fastExtraStop }
      let t1 ← IO.monoMsNow
      traceLog s!"[nat_pow_fast] walk done in {t1 - t0} ms: E={ek}, entries={stP.entries.size}, polNodes={stP.polNodes}, substNodes={stP.substNodes}, natNodes={stP.natNodes}, pairCache={stP.pairCache.size}"
      if ek > eTarget then
        throwError "prove_smallJ_nat_pow_fast: computed E = {ek} > target {eTarget}"
      let (fullPf, liveCnt, emitCnt, chunks) ← DepthCoreMeta.wrapLiveBindingsChunked stP.entries pf
      let t2 ← IO.monoMsNow
      traceLog s!"[nat_pow_fast] wrapLiveBindingsChunked done in {t2 - t1} ms: chunks={chunks}, live={liveCnt}, emitted={emitCnt} (assigning to kernel)..."
      logInfo m!"prove_smallJ_nat_pow_fast: computed E = {ek} (target {eTarget}), entries={stP.entries.size}, chunks={chunks}, live={liveCnt}, emitted={emitCnt}, polNodes={stP.polNodes}, pairCache={stP.pairCache.size}"
      let pfFinal :=
        if ek == eTarget then fullPf
        else mkApp5 (mkConst ``nat_le_pow_mono) lhs (mkNatLit ek) (mkNatLit eTarget) fullPf (mkNatLeProof ek eTarget)
      let t3 ← IO.monoMsNow
      let auxName ← Lean.mkAuxDeclName (kind := `_smallJ_final)
      Lean.addDecl (Declaration.thmDecl {
        name := auxName
        levelParams := []
        type := gType
        value := pfFinal
      })
      let t4 ← IO.monoMsNow
      traceLog s!"[nat_pow_fast] final Lean.addDecl ({auxName}) KERNEL OK in {t4 - t3} ms!"
      goal.assign (mkConst auxName)

open Elab Tactic in
elab "prove_smallJ_nat_pow_pair_fast" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let .app (.app (.const ``And _) g1) g2 := gType.consumeMData
      | throwError "prove_smallJ_nat_pow_pair_fast: expected `a ≤ 2 ^ E1 ∧ b ≤ 2 ^ E2`, got {gType}"
    let some (lhs1, rhs1) := matchLe? g1 | throwError "prove_smallJ_nat_pow_pair_fast: bad g1"
    let some (lhs2, rhs2) := matchLe? g2 | throwError "prove_smallJ_nat_pow_pair_fast: bad g2"
    let getExp (rhs : Expr) : Option Nat :=
      let rhsC := rhs.consumeMData
      if rhsC.getAppFn.isConstOf ``Nat.pow && rhsC.getAppNumArgs == 2 then natLit? rhsC.getAppArgs[1]!
      else if rhsC.getAppFn.isConstOf ``HPow.hPow && rhsC.getAppNumArgs == 6 then natLit? rhsC.getAppArgs[5]!
      else none
    let some eT1 := getExp rhs1 | throwError "prove_smallJ_nat_pow_pair_fast: rhs1 not 2^E: {rhs1}"
    let some eT2 := getExp rhs2 | throwError "prove_smallJ_nat_pow_pair_fast: rhs2 not 2^E: {rhs2}"
    withFastPairHook do
      let t0 ← IO.monoMsNow
      let (((e1, pf1), (e2, pf2)), stP) ← (do
        let r1 ← proveNatLogBound lhs1
        let r2 ← proveNatLogBound lhs2
        return (r1, r2)).run { extraStopPol := fastExtraStop }
      let nEntries := stP.entries.size
      let nPol := stP.polNodes
      let nSubst := stP.substNodes
      let nPair := stP.pairCache.size
      let entries := stP.entries
      let t1 ← IO.monoMsNow
      traceLog s!"[nat_pow_pair_fast] walk done in {t1 - t0} ms: E1={e1}, E2={e2}, entries={nEntries}, polNodes={nPol}, substNodes={nSubst}, pairCache={nPair}"
      if e1 > eT1 then throwError "prove_smallJ_nat_pow_pair_fast: E1={e1} > target {eT1}"
      if e2 > eT2 then throwError "prove_smallJ_nat_pow_pair_fast: E2={e2} > target {eT2}"
      let pf1' := if e1 == eT1 then pf1 else mkApp5 (mkConst ``nat_le_pow_mono) lhs1 (mkNatLit e1) (mkNatLit eT1) pf1 (mkNatLeProof e1 eT1)
      let pf2' := if e2 == eT2 then pf2 else mkApp5 (mkConst ``nat_le_pow_mono) lhs2 (mkNatLit e2) (mkNatLit eT2) pf2 (mkNatLeProof e2 eT2)
      let pairPf := mkApp4 (mkConst ``And.intro) g1 g2 pf1' pf2'
      let (fullPf, liveCnt, emitCnt, chunks) ← DepthCoreMeta.wrapLiveBindingsChunked entries pairPf
      let t2 ← IO.monoMsNow
      traceLog s!"[nat_pow_pair_fast] wrapLiveBindingsChunked done in {t2 - t1} ms: chunks={chunks}, live={liveCnt}, emitted={emitCnt} (assigning to kernel)..."
      logInfo m!"prove_smallJ_nat_pow_pair_fast: computed E1 = {e1} (target {eT1}), E2 = {e2} (target {eT2}), entries={nEntries}, chunks={chunks}, live={liveCnt}, emitted={emitCnt}, polNodes={nPol}, pairCache={nPair}"
      let t3 ← IO.monoMsNow
      let auxName ← Lean.mkAuxDeclName (kind := `_smallJ_final)
      Lean.addDecl (Declaration.thmDecl {
        name := auxName
        levelParams := []
        type := gType
        value := fullPf
      })
      let t4 ← IO.monoMsNow
      traceLog s!"[nat_pow_pair_fast] final Lean.addDecl ({auxName}) KERNEL OK in {t4 - t3} ms!"
      goal.assign (mkConst auxName)

end FastRunnerMeta

end QL.MLKEMn256
