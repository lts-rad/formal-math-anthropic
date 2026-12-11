/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.VecNatTight
import QL.MLKEMn256.SmallJ.PolExtStep
import QL.MLKEMn256.SmallJ.PolUnaryBases
import Lean

/-!
# Compositional Exact-`Nat` Per-Variable Rules for `PBd.*`, `Ctx.Bounds.*`, `Poly.*`, and `Ctx.Unary.*`

Mirrors `QL.MLKEMn256.SmallJ.VecPolStep` on top of `QL.MLKEMn256.SmallJ.VecNatTight`, with
**zero** `LogSummary` / `ofLogSummary` lifts anywhere:
1. Exact `decide +kernel` `VecNatPolLe` bounds for all closed `xcore` combinators
   (including `un_mul.xcore.xdata.1.2`, `of_bd.xcore.xdata.1.2`, `poly_valAt.xcore`,
   `dgs_polyU_budget`, `nat_list_sum.xcore`, `list_reverseAux.xcore`, etc.).
2. Exact-`Nat` split `VecNatPolPair2Le` compositional rules for `un_const`, `un_pow`, `un_add`,
   `un_mul`, `un_succ`, `of_bd`, `toPoly`, `nat_mul/pow/sub/succ`, `pol_val.xcore`, `pol_val`,
   `Ctx.Unary.of_sz`, `unary_dgsPars`, `Ctx.Unary.sub`, `Ctx.Unary.ext`, `Ctx.Unary.cons`,
   `PolyU.le`, `Three.binary`.
3. All 1-line `PBd.*` transfer wrappers on `VecNatPolLe`.
4. Exact-`Nat` readout lemmas & head-degree `treeDepth` bridges for `Ctx.Unary`.
-/

namespace QL.MLKEMn256

open QL QL.Power QL.Monomial

/-! ## 0. Self & Cons-Self Substitution Helpers on `VecNatPolLe` -/

def vnSubstSelfCap (s : VecNatSummary) : VecNatSummary :=
  vnSubstCap s (vnSelfEntries s.width)

theorem VecNatPolLe.of_subst_self {P : Pol} {s : VecNatSummary} (hP : VecNatPolLe P s) :
    VecNatPolLe (P.subst Pol.self) (vnSubstSelfCap s) :=
  hP.of_subst (VecNatSubstLe.of_self s.width) (by rw [vnSelfEntries_length])

def vnSubstConsSelfCap (s1 s2 : VecNatSummary) : VecNatSummary :=
  let w := fastMax s1.width 1
  let selfEs := vnSelfEntries w
  let s02 := vnSelf2Summary 0
  vnSubstCap s1 ((s2, vnAddCap s2 s02) :: selfEs)

theorem VecNatPolLe.of_subst_cons_self {P Q : Pol} {s1 s2 : VecNatSummary}
    (hP : VecNatPolLe P s1) (hQ : VecNatPolLe Q s2) :
    VecNatPolLe (P.subst (Pol.cons Q Pol.self)) (vnSubstConsSelfCap s1 s2) := by
  have hw : 1 ≤ fastMax s1.width 1 := le_fastMax_right _ _
  have hself : VecNatSubstLe Pol.self
      ((vnSelf1Summary 0, vnSelf2Summary 0) :: vnSelfEntriesFrom 1 (fastMax s1.width 1 - 1)) := by
    have heq : vnSelfEntries (fastMax s1.width 1) =
        (vnSelf1Summary 0, vnSelf2Summary 0) :: vnSelfEntriesFrom 1 (fastMax s1.width 1 - 1) := by
      unfold vnSelfEntries
      cases h : fastMax s1.width 1 with
      | zero => omega
      | succ k => rfl
    rw [← heq]; exact VecNatSubstLe.of_self _
  have hcons := VecNatSubstLe.of_cons hQ hself
  have heq2 : ((s2, vnAddCap s2 (vnSelf2Summary 0)) :: vnSelfEntries (fastMax s1.width 1)) =
      ((s2, vnAddCap s2 (vnSelf2Summary 0)) :: (vnSelf1Summary 0, vnSelf2Summary 0) ::
        vnSelfEntriesFrom 1 (fastMax s1.width 1 - 1)) := by
    unfold vnSelfEntries
    cases h : fastMax s1.width 1 with
    | zero => omega
    | succ k => rfl
  rw [← heq2] at hcons
  exact hP.of_subst hcons (by simp [vnSelfEntries_length, fastMax_eq_max]; omega)

/-! ## 0b. Closed Exact-`Nat` `VecNatPolLe` Proof Tactic (`prove_closed_vn_pol`) -/

section ClosedVecNatTactic

open Lean Meta Elab Tactic

private def mkListNatExpr : List ℕ → Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)
  | x :: r => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) (mkNatLit x) (mkListNatExpr r)

private def mkVecNatSummaryExpr (s : VecNatSummary) : Expr :=
  mkApp6 (mkConst ``VecNatSummary.mk)
    (mkNatLit s.bits) (mkNatLit s.width)
    (mkListNatExpr s.degs) (mkListNatExpr s.tails)
    (mkNatLit s.count) (mkNatLit s.tiers)

private def mkEntriesExpr : List (VecNatSummary × VecNatSummary) → Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero])
      (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``VecNatSummary) (mkConst ``VecNatSummary))
  | (s1, s2) :: r =>
    let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``VecNatSummary) (mkConst ``VecNatSummary)
    let p := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
      (mkConst ``VecNatSummary) (mkConst ``VecNatSummary)
      (mkVecNatSummaryExpr s1) (mkVecNatSummaryExpr s2)
    mkApp3 (mkConst ``List.cons [Level.zero]) pairTy p (mkEntriesExpr r)

private structure ClosedVnState where
  cache : Std.HashMap Expr (VecNatSummary × Expr) := {}

private abbrev ClosedVnM := StateT ClosedVnState MetaM

private def evalNatClosed (e : Expr) : MetaM ℕ := do
  let e' ← whnf e
  if let some n := e'.rawNatLit? then return n
  throwError "evalNatClosed: expected Nat literal, got {e'}"

private def evalFactorClosed (e : Expr) : MetaM Factor := do
  let e' ← whnf e
  let .app (.app (.const ``Factor.mk _) l) ex := e'.consumeMData
    | throwError "evalFactorClosed: expected Factor.mk, got {e'}"
  return ⟨← evalNatClosed l, ← evalNatClosed ex⟩

private def evalPowerClosed (e : Expr) : MetaM Power := do
  let e' ← whnf e
  let .app (.app (.const ``Power.mk _) l) g := e'.consumeMData
    | throwError "evalPowerClosed: expected Power.mk, got {e'}"
  return ⟨← evalNatClosed l, ← evalNatClosed g⟩

private partial def evalListClosed {α : Type} (f : Expr → MetaM α) (e : Expr) : MetaM (List α) := do
  let e' ← whnf e
  match e'.consumeMData with
  | .app (.const ``List.nil _) _ => return []
  | .app (.app (.app (.const ``List.cons _) _) h) t =>
    return (← f h) :: (← evalListClosed f t)
  | _ => throwError "evalListClosed: expected List, got {e'}"

private def exactMonoShape : Monomial → List ℕ × List ℕ
  | [] => ([], [])
  | [p] => ([], [p.deg])
  | p :: q :: r =>
    let (ds, ts) := exactMonoShape (q :: r)
    (p.deg :: ds, 0 :: ts)

mutual
private partial def proveClosedSubst (σ : Expr) (w : ℕ) :
    ClosedVnM (List (VecNatSummary × VecNatSummary) × Expr) := do
  if w == 0 then
    return ([], mkApp (mkConst ``VecNatSubstLe.nil) σ)
  let σ' ← whnfCore σ
  let fn := σ'.getAppFn
  let args := σ'.getAppArgs
  if fn.isConstOf ``QL.Named.keep && args.size == 2 then
    let (es, pf) ← proveClosedSubst args[1]! w
    return (es, mkApp3 (mkConst ``VecNatSubstLe.of_keep) args[1]! (mkEntriesExpr es) pf)
  if fn.isConstOf ``Pol.recall && args.size == 3 then
    if args[0]!.isAppOfArity ``Pol.table 2 then
      let nExpr := args[0]!.getAppArgs[0]!
      let σInner := args[1]!
      let (es, pf) ← proveClosedSubst σInner w
      return (es, mkApp4 (mkConst ``VecNatSubstLe.of_recall) nExpr σInner (mkEntriesExpr es) pf)
  if fn.isConstOf ``Pol.self && args.size == 0 then
    let es := vnSelfEntries w
    return (es, mkApp (mkConst ``VecNatSubstLe.of_self) (mkNatLit w))
  if fn.isConstOf ``Pol.cons && args.size == 2 then
    let (sP, pfP) ← proveClosedPol args[0]!
    let (esTail, pfTail) ← proveClosedSubst args[1]! (max w 1)
    match esTail with
    | (s01, s02) :: rest =>
      let es := ((sP, vnAddCap sP s02) :: (s01, s02) :: rest).take w
      let pf := mkAppN (mkConst ``VecNatSubstLe.of_cons_take)
        #[args[0]!, args[1]!, mkVecNatSummaryExpr sP, mkVecNatSummaryExpr s01, mkVecNatSummaryExpr s02,
          mkEntriesExpr rest, mkNatLit w, pfP, pfTail]
      return (es, pf)
    | [] => throwError "proveClosedSubst: unexpected empty tail"
  let rec go (j k : ℕ) : ClosedVnM (List (VecNatSummary × VecNatSummary) × Expr) := do
    if k == 0 then
      let σj := Lean.mkLambda `i .default (mkConst ``Nat)
        (mkApp σ (mkApp2 (mkConst ``Nat.add) (mkNatLit j) (mkBVar 0)))
      return ([], mkApp (mkConst ``VecNatSubstLe.nil) σj)
    else
      let val := mkApp σ (mkNatLit j)
      let p1 := mkProj ``Prod 0 val
      let p2 := mkProj ``Prod 1 val
      let (s1, pf1) ← proveClosedPol p1
      let (s2, pf2) ← proveClosedPol p2
      let (rest, pfRest) ← go (j + 1) (k - 1)
      let pairPf ← mkAppM ``And.intro #[pf1, pf2]
      let allPf ← mkAppM ``And.intro #[pairPf, pfRest]
      return ((s1, s2) :: rest, allPf)
  go 0 w

private partial def proveClosedPol (p : Expr) : ClosedVnM (VecNatSummary × Expr) := do
  if let some res := (← get).cache.get? p then
    return res
  let res ← proveClosedPolUncached p
  modify fun st => { st with cache := st.cache.insert p res }
  return res

private partial def proveClosedPolUncached (p : Expr) : ClosedVnM (VecNatSummary × Expr) := do
  let p0 ← whnfCore p
  let fn := p0.getAppFn
  let args := p0.getAppArgs
  if fn.isConstOf ``QL.Named.keep && args.size == 2 then
    return ← proveClosedPol args[1]!
  if fn.isConstOf ``Pol.one && args.size == 2 then
    let c ← evalFactorClosed args[0]!
    let monos ← evalListClosed (evalListClosed evalPowerClosed) args[1]!
    let w := monos.foldr (fun a m => max a.length m) 0
    let (ds, ts) := monos.foldr (fun a (d, t) =>
      let (ad, at_) := exactMonoShape a
      (listNatZipMax ad d, listNatZipMax at_ t)) ([], [])
    let s : VecNatSummary := ⟨c.bits, w, trimNat ds, trimNat ts, monos.length, 1⟩
    let sExpr := mkVecNatSummaryExpr s
    let eqPf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let pf := mkApp3 (mkConst ``VecNatPolLe.of_check) p0 sExpr eqPf
    return (s, pf)
  if fn.isConstOf ``Pol.add && args.size == 2 then
    let (s1, pf1) ← proveClosedPol args[0]!
    let (s2, pf2) ← proveClosedPol args[1]!
    let s := vnAddCap s1 s2
    let pf := mkApp6 (mkConst ``VecNatPolLe.of_add) args[0]! args[1]!
      (mkVecNatSummaryExpr s1) (mkVecNatSummaryExpr s2) pf1 pf2
    return (s, pf)
  if fn.isConstOf ``Pol.max && args.size == 2 then
    let (s1, pf1) ← proveClosedPol args[0]!
    let (s2, pf2) ← proveClosedPol args[1]!
    let s := vnMaxCap s1 s2
    let pf := mkApp6 (mkConst ``VecNatPolLe.of_max) args[0]! args[1]!
      (mkVecNatSummaryExpr s1) (mkVecNatSummaryExpr s2) pf1 pf2
    return (s, pf)
  if fn.isConstOf ``Pol.mul && args.size == 2 then
    let (s1, pf1) ← proveClosedPol args[0]!
    let (s2, pf2) ← proveClosedPol args[1]!
    let s := vnMulCap s1 s2
    let pf := mkApp6 (mkConst ``VecNatPolLe.of_mul) args[0]! args[1]!
      (mkVecNatSummaryExpr s1) (mkVecNatSummaryExpr s2) pf1 pf2
    return (s, pf)
  if fn.isConstOf ``Pol.min && args.size == 2 then
    let (s1, pf1) ← proveClosedPol args[0]!
    let (s2, pf2) ← proveClosedPol args[1]!
    let s := VecNatSummary.max s1 s2
    let pf := mkApp6 (mkConst ``VecNatPolLe.of_min) args[0]! args[1]!
      (mkVecNatSummaryExpr s1) (mkVecNatSummaryExpr s2) pf1 pf2
    return (s, pf)
  if fn.isConstOf ``Pol.shift && args.size == 1 then
    let (s1, pf1) ← proveClosedPol args[0]!
    let s := vnShiftCap s1
    let pf := mkApp3 (mkConst ``VecNatPolLe.of_shift) args[0]! (mkVecNatSummaryExpr s1) pf1
    return (s, pf)
  if fn.isConstOf ``Pol.lg && args.size == 1 then
    let (s1, pf1) ← proveClosedPol args[0]!
    let s := vnLgCap s1
    let pf := mkApp3 (mkConst ``VecNatPolLe.of_lg) args[0]! (mkVecNatSummaryExpr s1) pf1
    return (s, pf)
  if fn.isConstOf ``Pol.sumHead && args.size == 1 then
    let (s1, pf1) ← proveClosedPol args[0]!
    let s := vnSumHeadCap s1
    let pf := mkApp3 (mkConst ``VecNatPolLe.of_sumHead) args[0]! (mkVecNatSummaryExpr s1) pf1
    return (s, pf)
  if fn.isConstOf ``Pol.pow && args.size == 2 then
    let (s1, pf1) ← proveClosedPol args[0]!
    let k ← evalNatClosed args[1]!
    let s := vnPowerCap s1 k
    let pf := mkApp6 (mkConst ``VecNatPolLe.of_pow) args[0]! (mkVecNatSummaryExpr s1)
      args[1]! (mkNatLit k) pf1 (mkApp (mkConst ``Nat.le_refl) (mkNatLit k))
    return (s, pf)
  if fn.isConstOf ``Pol.power && args.size == 2 then
    let (s1, pf1) ← proveClosedPol args[0]!
    let e ← evalPowerClosed args[1]!
    let d := e.deg
    let s := vnPowerCap s1 d
    let pf := mkApp6 (mkConst ``VecNatPolLe.of_power) args[0]! (mkVecNatSummaryExpr s1)
      args[1]! (mkNatLit d) pf1 (mkApp (mkConst ``Nat.le_refl) (mkNatLit d))
    return (s, pf)
  if fn.isConstOf ``Pol.side && args.size == 2 then
    let (s1, pf1) ← proveClosedPol args[0]!
    let s := vnSideCap s1
    if args[1]!.isConstOf ``Tier.low then
      let pf := mkApp3 (mkConst ``VecNatPolLe.of_side_low) args[0]! (mkVecNatSummaryExpr s1) pf1
      return (s, pf)
    if args[1]!.isConstOf ``Tier.high then
      let pf := mkApp3 (mkConst ``VecNatPolLe.of_side_high) args[0]! (mkVecNatSummaryExpr s1) pf1
      return (s, pf)
    throwError "proveClosedPol: unknown Pol.side {args[1]!}"
  if fn.isConstOf ``Pol.subst && args.size == 2 then
    let (s1, pf1) ← proveClosedPol args[0]!
    let (es, pfσ) ← proveClosedSubst args[1]! s1.width
    let s := vnSubstCap s1 es
    let hw := mkApp (mkConst ``Nat.le_refl) (mkNatLit s1.width)
    let pf := mkApp7 (mkConst ``VecNatPolLe.of_subst) args[0]! args[1]!
      (mkVecNatSummaryExpr s1) (mkEntriesExpr es) pf1 pfσ hw
    return (s, pf)
  if fn.isConstOf ``ite && args.size == 5 then
    let (s1, pf1) ← proveClosedPol args[3]!
    let (s2, pf2) ← proveClosedPol args[4]!
    let s := VecNatSummary.max s1 s2
    let pf := mkAppN (mkConst ``VecNatPolLe.of_ite)
      #[args[1]!, args[2]!, args[3]!, args[4]!,
        mkVecNatSummaryExpr s1, mkVecNatSummaryExpr s2, pf1, pf2]
    return (s, pf)
  if let .proj ``Prod i inner := p0 then
    let inner' ← whnfCore inner
    if inner'.isAppOfArity ``Pol.self 1 then
      let k ← evalNatClosed inner'.getAppArgs[0]!
      if i == 0 then
        return (vnSelf1Summary k, mkApp (mkConst ``VecNatPolLe.of_self_fst) (mkNatLit k))
      else
        return (vnSelf2Summary k, mkApp (mkConst ``VecNatPolLe.of_self_snd) (mkNatLit k))
    if inner'.isAppOfArity ``Prod.mk 4 then
      return ← proveClosedPol inner'.getAppArgs[2 + i]!
    if let some innerU ← unfoldDefinition? inner' then
      return ← proveClosedPol (mkProj ``Prod i innerU)
  if let some pU ← unfoldDefinition? p0 then
    return ← proveClosedPol pU
  throwError "proveClosedPol: stuck at {p0}"
end

elab "prove_closed_vn_pol" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let .app (.app (.const ``VecNatPolLe _) pExpr) sTarget := gType.consumeMData
      | throwError "prove_closed_vn_pol: expected VecNatPolLe, got {gType}"
    let ((s, pf), _) ← (proveClosedPol pExpr).run {}
    let sExpr := mkVecNatSummaryExpr s
    if !(← isDefEq sExpr sTarget) then
      throwError "prove_closed_vn_pol: computed {repr s}, target {sTarget}"
    goal.assign pf

end ClosedVecNatTactic

/-! ## 1. Closed `xcore` Exact Bounds (`decide +kernel` & `prove_closed_vn_pol`) -/

def vnConst1 : VecNatSummary := ⟨1, 0, [], [], 0, 1⟩
def vnConst2 : VecNatSummary := ⟨2, 0, [], [], 0, 1⟩
def vnConst3 : VecNatSummary := ⟨2, 0, [], [], 0, 1⟩
def vnConst20 : VecNatSummary := ⟨5, 0, [], [], 0, 1⟩
def vnConst63 : VecNatSummary := ⟨6, 0, [], [], 0, 1⟩
def vnPbdConst1 : VecNatSummary := ⟨1, 0, [], [], 0, 1⟩

private theorem vnpol_const1 : VecNatPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata 1) vnConst1 :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_const2 : VecNatPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata 2) vnConst2 :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_const3 : VecNatPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata 3) vnConst3 :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_const20 : VecNatPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata 20) vnConst20 :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_const63 : VecNatPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata 63) vnConst63 :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_cons_le_ext_12 :
    VecNatPolLe QL.Named.Library.Poly.QL.Ctx.cons_le_ext.xdata.1.2 ⟨4, 0, [], [], 0, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_list_append_xcore_12 :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.list_append.xcore.xdata.1.2
      ⟨11, 3, [0, 1], [], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_un_mul_xcore_12 :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.un_mul.xcore.xdata.1.2
      ⟨3369363, 3, [3, 3], [], 256, 3⟩ := by
  prove_closed_vn_pol

private theorem vnpol_un_mul_xcore_2 :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.un_mul.xcore.xdata.2
      ⟨0, 3, [1, 1], [], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_nat_succ_xcore_12 :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.nat_succ.xcore.xdata.1.2
      ⟨12, 2, [1], [], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_nat_succ_xcore_2 :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.nat_succ.xcore.xdata.2
      ⟨2, 2, [1], [], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_nat_mul_xcore_12 :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.nat_mul.xcore.xdata.1.2
      ⟨17, 3, [1, 1], [], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_nat_mul_xcore_2 :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.nat_mul.xcore.xdata.2
      ⟨2, 3, [1, 1], [], 2, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_nat_sub_xcore_12 :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.nat_sub.xcore.xdata.1.2
      ⟨13, 3, [1, 1], [], 2, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_nat_sub_xcore_2 :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.nat_sub.xcore.xdata.2
      ⟨4, 3, [0, 1], [], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_nat_pow_xcore_12 :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.nat_pow.xcore.xdata.1.2
      ⟨23, 3, [2, 2], [], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_nat_pow_xcore_2 :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.nat_pow.xcore.xdata.2
      ⟨4, 3, [1, 1], [], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_of_bd_xcore_12 :
    VecNatPolLe QL.Named.Library.Poly.QL.PolyU.of_bd.xcore.xdata.1.2
      ⟨2500640, 3, [2, 1], [], 256, 3⟩ := by
  prove_closed_vn_pol

private theorem vnpol_of_bd_xcore_2 :
    VecNatPolLe QL.Named.Library.Poly.QL.PolyU.of_bd.xcore.xdata.2
      ⟨2, 3, [0, 1], [], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_polyU_count_xcore_12 :
    VecNatPolLe polyU_count_xcore_xdata.1.2
      ⟨16, 2, [2], [], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_poly_const1_2 :
    VecNatPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata 1).2 vnConst3 :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_poly_const2_12 :
    VecNatPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata 2).1.2 vnConst1 :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_poly_const2_2 :
    VecNatPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata 2).2 ⟨3, 0, [], [], 0, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private def vnUnaryExtHx : (BinaryTree × Pol) × Pol :=
  QL.Named.Library.Poly.QL.Poly.resize.xdata
    (QL.Named.Library.Poly.QL.Poly.un_succ.xdata
      (QL.Named.Library.Poly.QL.Poly.un_leafCount.xdata
        QL.Named.Library.Poly.QL.Poly.var.xdata))
    (QL.Named.Library.Poly.QL.PBd.add.xdata
      QL.Named.Library.Poly.QL.PBd.var.xdata
      (QL.Named.Library.Poly.QL.PBd.const.xdata 2))

private theorem vnpol_unaryExtHx :
    VecNatPolPair2Le vnUnaryExtHx
      ⟨18, 2, [1], [], 1, 1⟩ ⟨2, 2, [1], [], 1, 1⟩ :=
  ⟨VecNatPolLe.of_check (by decide +kernel), VecNatPolLe.of_check (by decide +kernel)⟩

/-! ## 2. Basic Context / `Poly.le` / `PBd.*` Wrappers -/

def vnGive12Cap (sf sa : VecNatSummary) : VecNatSummary :=
  vnAddCap (vnAddCap sf sa) vnConst3

def vnPolyLe12Cap (sx12 sc12 : VecNatSummary) (entries : List (VecNatSummary × VecNatSummary)) : VecNatSummary :=
  vnAddCap (vnAddCap sc12 (vnSubstCap sx12 entries)) vnConst1

private theorem vnpol_bare_12 :
    VecNatPolLe QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata.1.2 vnConst1 := vnpol_const1

private theorem vnsubst_bare (w : ℕ) :
    VecNatSubstLe QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata.2 (List.replicate w (vnOneUnit, vnOneUnit)) :=
  VecNatSubstLe.of_const w VecNatPolLe.of_one_1_nil VecNatPolLe.of_one_1_nil

private theorem vnpol_give_12 {f : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {a : (BinaryTree × Pol) × Pol}
    {sf sa : VecNatSummary} (hf : VecNatPolLe f.1.2 sf) (ha : VecNatPolLe a.1.2 sa) :
    VecNatPolLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata f a).1.2 (vnGive12Cap sf sa) :=
  (hf.of_add ha).of_add vnpol_const3

private theorem vnpol_poly_le_12 {x : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {sx sc1 : VecNatSummary}
    {entries : List (VecNatSummary × VecNatSummary)}
    (hx : VecNatPolLe x.1.2 sx) (hc1 : VecNatPolLe c.1.2 sc1)
    (hc2 : VecNatSubstLe c.2 entries) (hw : sx.width ≤ entries.length) :
    VecNatPolLe (QL.Named.Library.Poly.QL.Poly.le.xdata x c).1.2 (vnPolyLe12Cap sx sc1 entries) :=
  (hc1.of_add (hx.of_subst hc2 hw)).of_add vnpol_const1

private theorem vnpol_poly_le_2 {x : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {sx : VecNatSummary}
    {entries : List (VecNatSummary × VecNatSummary)}
    (hx : VecNatPolLe x.2 sx) (hc2 : VecNatSubstLe c.2 entries) (hw : sx.width ≤ entries.length) :
    VecNatPolLe (QL.Named.Library.Poly.QL.Poly.le.xdata x c).2 (vnSubstCap sx entries) :=
  hx.of_subst hc2 hw

private theorem vnpol_poly_le_self_12 {x : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {sx sc1 : VecNatSummary}
    (hx : VecNatPolLe x.1.2 sx) (hc1 : VecNatPolLe c.1.2 sc1) (hc2 : c.2 = Pol.self) :
    VecNatPolLe (QL.Named.Library.Poly.QL.Poly.le.xdata x c).1.2
      (vnAddCap (vnAddCap sc1 (vnSubstSelfCap sx)) vnConst1) := by
  change VecNatPolLe ((c.1.2.add (x.1.2.subst c.2)).add (QL.Named.Library.Poly.QL.PBd.const.xdata 1)) _
  rw [hc2]
  exact (hc1.of_add hx.of_subst_self).of_add vnpol_const1

private theorem vnpol_poly_le_self_2 {x : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {sx : VecNatSummary}
    (hx : VecNatPolLe x.2 sx) (hc2 : c.2 = Pol.self) :
    VecNatPolLe (QL.Named.Library.Poly.QL.Poly.le.xdata x c).2 (vnSubstSelfCap sx) := by
  change VecNatPolLe (x.2.subst c.2) _
  rw [hc2]
  exact hx.of_subst_self

/-! ### `PBd.*` Wrappers on `VecNatPolLe` -/

theorem VecNatPolLe.of_pbd_add {p1 p2 : Pol} {s1 s2 : VecNatSummary}
    (h1 : VecNatPolLe p1 s1) (h2 : VecNatPolLe p2 s2) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.add.xdata p1 p2) (vnAddCap s1 s2) := h1.of_add h2

theorem VecNatPolLe.of_pbd_max {p1 p2 : Pol} {s1 s2 : VecNatSummary}
    (h1 : VecNatPolLe p1 s1) (h2 : VecNatPolLe p2 s2) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.max.xdata p1 p2) (vnMaxCap s1 s2) := h1.of_max h2

theorem VecNatPolLe.of_pbd_min {p1 p2 : Pol} {s1 s2 : VecNatSummary}
    (h1 : VecNatPolLe p1 s1) (h2 : VecNatPolLe p2 s2) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.min.xdata p1 p2) (VecNatSummary.max s1 s2) := h1.of_min h2

def vnPbdMulCap (s1 s2 : VecNatSummary) : VecNatSummary :=
  VecNatSummary.max s1 (VecNatSummary.max s2 (vnMulCap s1 s2))

theorem VecNatPolLe.of_pbd_mul {p1 p2 : Pol} {s1 s2 : VecNatSummary}
    (h1 : VecNatPolLe p1 s1) (h2 : VecNatPolLe p2 s2) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.mul.xdata p1 p2) (vnPbdMulCap s1 s2) :=
  VecNatPolLe.of_ite h1 (VecNatPolLe.of_ite h2 (h1.of_mul h2))

theorem VecNatPolLe.of_pbd_succ_mul {p1 p2 : Pol} {s1 s2 : VecNatSummary}
    (h1 : VecNatPolLe p1 s1) (h2 : VecNatPolLe p2 s2) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.succ_mul.xdata p1 p2) (vnMulCap s1 s2) := h1.of_mul h2

theorem VecNatPolLe.of_pbd_along {p : Pol} {σ : ℕ → Pol × Pol} {s1 : VecNatSummary}
    {entries : List (VecNatSummary × VecNatSummary)}
    (h1 : VecNatPolLe p s1) (h2 : VecNatSubstLe σ entries) (hw : s1.width ≤ entries.length) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.along.xdata p σ) (vnSubstCap s1 entries) :=
  h1.of_subst h2 hw

theorem VecNatPolLe.of_pbd_le {p : Pol} {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {s1 : VecNatSummary}
    {entries : List (VecNatSummary × VecNatSummary)}
    (h1 : VecNatPolLe p s1) (h2 : VecNatSubstLe c.2 entries) (hw : s1.width ≤ entries.length) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.le.xdata p c) (vnSubstCap s1 entries) :=
  h1.of_subst h2 hw

theorem VecNatPolLe.of_pbd_of_bounds {p : Pol} {σ : ℕ → Pol × Pol} {s1 : VecNatSummary}
    {entries : List (VecNatSummary × VecNatSummary)}
    (h1 : VecNatPolLe p s1) (h2 : VecNatSubstLe σ entries) (hw : s1.width ≤ entries.length) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.of_bounds.xdata p σ) (vnSubstCap s1 entries) :=
  h1.of_subst h2 hw

theorem VecNatPolLe.of_pbd_older {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.older.xdata p) (vnShiftCap s) := h.of_shift

theorem VecNatPolLe.of_pbd_succ_pow {p : Pol} {s : VecNatSummary} {k K : ℕ}
    (h : VecNatPolLe p s) (hk : k ≤ K) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.succ_pow.xdata p k) (vnPowerCap s K) := h.of_pow hk

theorem VecNatPolLe.of_pbd_lg {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.lg.xdata p) (vnLgCap s) := h.of_lg

theorem VecNatPolLe.of_pbd_const {c C : ℕ} (hc : c ≤ C) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata c)
      ⟨Nat.add (fastSizeWide (Nat.add C 1)) 4, 0, [], [], 0, 1⟩ := by
  have h := VecNatPolLe.of_one_above (Nat.succ_le_succ hc) (le_refl 0)
  exact h.mono_le ⟨by
    change C.succ.size + 0 + 4 ≤ Nat.add (fastSizeWide (Nat.add C 1)) 4
    have hsz : C.succ.size ≤ fastSizeWide (C + 1) := size_le_fastSizeWide (C + 1)
    simp only [Nat.add_eq]
    omega,
    le_refl _, listNatLe_refl _, listNatLe_refl _, le_refl _, le_refl _⟩

theorem VecNatPolLe.of_pbd_two_pow {k K : ℕ} (hk : k ≤ K) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.two_pow.xdata k) ⟨K, 0, [], [], 0, 1⟩ :=
  VecNatPolLe.of_one_mk0 hk

def vnSzSummary : VecNatSummary := ⟨0, 1, [], [1], 1, 1⟩

theorem VecNatPolLe.of_pbd_sz :
    VecNatPolLe QL.Named.Library.Poly.QL.PBd.sz.xdata vnSzSummary :=
  VecNatPolLe.of_check (by decide +kernel)

theorem VecNatPolLe.of_pbd_part (j : ℕ) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.part.xdata j) (vnSelf1Summary j) :=
  VecNatPolLe.of_self_fst j

def vnPbdOfOverCap (s1 s2 : VecNatSummary) : VecNatSummary :=
  vnSubstConsSelfCap s1 s2

theorem VecNatPolLe.of_pbd_of_over {p q : Pol} {s1 s2 : VecNatSummary}
    (h1 : VecNatPolLe p s1) (h2 : VecNatPolLe q s2) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.of_over.xdata p q) (vnPbdOfOverCap s1 s2) :=
  h1.of_subst_cons_self h2

theorem VecNatPolLe.of_pbd_of_ext {p q : Pol} {s1 s2 : VecNatSummary}
    (h1 : VecNatPolLe p s1) (h2 : VecNatPolLe q s2) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.of_ext.xdata p q) (vnPbdOfOverCap s1 s2) :=
  VecNatPolLe.of_pbd_of_over h1 h2

theorem VecNatPolLe.of_pbd_of_ext_fun {p q : Pol} {s1 s2 : VecNatSummary}
    (h1 : VecNatPolLe p s1) (h2 : VecNatPolLe q s2) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.of_ext_fun.xdata p q) (vnPbdOfOverCap s1 s2) :=
  VecNatPolLe.of_pbd_of_over h1 h2

def vnPbdSumMemCap (s1 s2 : VecNatSummary) : VecNatSummary :=
  let sh := vnSumHeadCap s1
  vnAddCap (vnPbdOfOverCap sh (vnAddCap s2 s2)) vnConst1

theorem VecNatPolLe.of_pbd_sum_mem {p q : Pol} {s1 s2 : VecNatSummary}
    (h1 : VecNatPolLe p s1) (h2 : VecNatPolLe q s2) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.sum_mem.xdata p q) (vnPbdSumMemCap s1 s2) :=
  (VecNatPolLe.of_pbd_of_over h1.of_sumHead (h2.of_add h2)).of_add vnpol_const1

def vnPbdPolValCap (s0 s1 s2 s3 : VecNatSummary) : VecNatSummary :=
  let s12 := vnAddCap s1 s2
  let s02 := vnAddCap s0 s12
  let es := (s0, s02) :: (s1, s12) :: List.replicate s3.width (s2, s2)
  vnAddCap (vnSubstCap s3 es) vnConst1

theorem VecNatPolLe.of_pbd_pol_val {p0 p1 p2 p3 : Pol} {s0 s1 s2 s3 : VecNatSummary}
    (h0 : VecNatPolLe p0 s0) (h1 : VecNatPolLe p1 s1) (h2 : VecNatPolLe p2 s2) (h3 : VecNatPolLe p3 s3) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.pol_val.xdata p0 p1 p2 p3) (vnPbdPolValCap s0 s1 s2 s3) := by
  have hc : VecNatSubstLe (fun _ => (p2, p2)) ((s2, s2) :: List.replicate s3.width (s2, s2)) :=
    VecNatSubstLe.of_const (s3.width + 1) h2 h2
  have h1c := VecNatSubstLe.of_cons h1 hc
  have h0c := VecNatSubstLe.of_cons h0 h1c
  have hsub : VecNatSubstLe (Pol.cons p0 (Pol.cons p1 (fun _ => (p2, p2))))
      ((s0, vnAddCap s0 (vnAddCap s1 s2)) :: (s1, vnAddCap s1 s2) :: List.replicate s3.width (s2, s2)) :=
    ⟨h0c.1, h1c.1, VecNatSubstLe.of_const s3.width h2 h2⟩
  exact (h3.of_subst hsub (by simp; omega)).of_add vnpol_const1

theorem VecNatPolLe.of_pbd_of_fiber {p q : Pol} {s1 s2 : VecNatSummary}
    (h1 : VecNatPolLe p s1) (h2 : VecNatPolLe q s2) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.of_fiber.xdata p q)
      (vnSubstCap s1 (List.replicate s1.width (s2, s2))) :=
  h1.of_subst (VecNatSubstLe.of_const s1.width h2 h2) (by simp)

theorem VecNatPolLe.of_pbd_via {p q : Pol} {s1 s2 : VecNatSummary}
    (h1 : VecNatPolLe p s1) (h2 : VecNatPolLe q s2) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.via.xdata p q)
      (vnSubstCap s1 (List.replicate s1.width (s2, s2))) :=
  h1.of_subst (VecNatSubstLe.of_const s1.width h2 h2) (by simp)

theorem VecNatPolLe.of_pbd_cases {p1 p2 : Pol} {s1 s2 : VecNatSummary}
    (h1 : VecNatPolLe p1 s1) (h2 : VecNatPolLe p2 s2) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.cases.xdata p1 p2) (vnMaxCap s1 s2) := h1.of_max h2

theorem VecNatPolLe.of_pbd_cond {p1 p2 : Pol} {s1 s2 : VecNatSummary}
    (h1 : VecNatPolLe p1 s1) (h2 : VecNatPolLe p2 s2) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.cond.xdata p1 p2) (vnMaxCap s1 s2) := h1.of_max h2

theorem VecNatPolLe.of_pbd_better {p1 p2 : Pol} {s1 s2 : VecNatSummary}
    (h1 : VecNatPolLe p1 s1) (h2 : VecNatPolLe p2 s2) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.better.xdata p1 p2) (VecNatSummary.max s1 s2) := h1.of_min h2

theorem VecNatPolLe.of_pbd_give {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.give.xdata p) (vnShiftCap s) := h.of_shift

theorem VecNatPolLe.of_pbd_weaken {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.weaken.xdata p) (vnShiftCap s) := h.of_shift

theorem VecNatPolLe.of_pbd_allow {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.allow.xdata p) (vnShiftCap s) := h.of_shift

theorem VecNatPolLe.of_pbd_clog_two {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.clog_two.xdata p) (vnLgCap s) := h.of_lg

theorem VecNatPolLe.of_pbd_leafCount_un {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.leafCount_un.xdata p) (vnAddCap s vnConst1) := h.of_add vnpol_const1

theorem VecNatPolLe.of_pbd_bitSize {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.bitSize.xdata p) (vnPbdMulCap vnConst2 s) :=
  VecNatPolLe.of_pbd_mul vnpol_const2 h

theorem VecNatPolLe.of_pbd_pow {p : Pol} {s : VecNatSummary} {k K : ℕ}
    (h : VecNatPolLe p s) (hk : k ≤ K) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.pow.xdata p k) (vnMaxCap (vnPowerCap s K) ⟨1, 0, [], [], 0, 1⟩) :=
  (h.of_pow hk).of_max (VecNatPolLe.of_pbd_two_pow (K := 1) (le_refl 1))

def vnPBdMonomialCap (sd : VecNatSummary) (K D : ℕ) : VecNatSummary :=
  vnAddCap (vnMulCap ⟨K, 0, [], [], 0, 1⟩ (vnPowerCap sd D)) vnConst1

theorem VecNatPolLe.of_pbd_monomial {d : Pol} {sd : VecNatSummary} {k d₁ K D : ℕ}
    (hd : VecNatPolLe d sd) (hk : k ≤ K) (hd₁ : d₁ ≤ D) :
    VecNatPolLe (QL.Named.Library.Texts.QL.PBd.monomial.xdata d k d₁) (vnPBdMonomialCap sd K D) :=
  ((VecNatPolLe.of_one_mk0 hk).of_mul (hd.of_pow hd₁)).of_add vnpol_const1

theorem VecNatPolLe.of_pbd_newest : VecNatPolLe QL.Named.Library.Poly.QL.PBd.newest.xdata (vnSelf1Summary 0) :=
  VecNatPolLe.of_self_fst 0
theorem VecNatPolLe.of_pbd_var : VecNatPolLe QL.Named.Library.Poly.QL.PBd.var.xdata (vnSelf1Summary 0) :=
  VecNatPolLe.of_self_fst 0
theorem VecNatPolLe.of_pbd_allowed : VecNatPolLe QL.Named.Library.Poly.QL.PBd.allowed.xdata (vnSelf1Summary 0) :=
  VecNatPolLe.of_self_fst 0
theorem VecNatPolLe.of_pbd_one_of_two : VecNatPolLe QL.Named.Library.Poly.QL.PBd.one_of_two.xdata (vnSelf1Summary 0) :=
  VecNatPolLe.of_self_fst 0
theorem VecNatPolLe.of_pbd_two_of_two :
    VecNatPolLe QL.Named.Library.Poly.QL.PBd.two_of_two.xdata (vnShiftCap vnSzSummary) :=
  VecNatPolLe.of_pbd_sz.of_shift

theorem VecNatPolLe.of_pbd_id_div {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.div.xdata p) s := h
theorem VecNatPolLe.of_pbd_id_fin_val {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.fin_val.xdata p) s := h
theorem VecNatPolLe.of_pbd_id_min_left {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.min_left.xdata p) s := h
theorem VecNatPolLe.of_pbd_id_min_right {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.min_right.xdata p) s := h
theorem VecNatPolLe.of_pbd_id_of_le {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.of_le.xdata p) s := h
theorem VecNatPolLe.of_pbd_id_of_lt {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.of_lt.xdata p) s := h
theorem VecNatPolLe.of_pbd_id_of_pull {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.of_pull.xdata p) s := h
theorem VecNatPolLe.of_pbd_id_of_sub {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.of_sub.xdata p) s := h
theorem VecNatPolLe.of_pbd_id_pull {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.pull.xdata p) s := h
theorem VecNatPolLe.of_pbd_id_sub {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.sub.xdata p) s := h
theorem VecNatPolLe.of_pbd_id_val {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.val.xdata p) s := h
theorem VecNatPolLe.of_pbd_id_weakenSub {p : Pol} {s : VecNatSummary} (h : VecNatPolLe p s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.weakenSub.xdata p) s := h
theorem VecNatPolLe.of_pbd_size {d : (BinaryTree × Pol) × Pol} {s : VecNatSummary} (h : VecNatPolLe d.2 s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.size.xdata d) s := h
theorem VecNatPolLe.of_pbd_length {d : (BinaryTree × Pol) × Pol} {s : VecNatSummary} (h : VecNatPolLe d.2 s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.length.xdata d) s := h
theorem VecNatPolLe.of_pbd_card_fin {d : (BinaryTree × Pol) × Pol} {s : VecNatSummary} (h : VecNatPolLe d.2 s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.card_fin.xdata d) s := h
theorem VecNatPolLe.of_pbd_cells {d : (BinaryTree × Pol) × Pol} {s : VecNatSummary} (h : VecNatPolLe d.2 s) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.cells.xdata d) s := h

/-! ## 3. Exact-`Nat` `VecNatPolPair2Le` Rules for All `Poly.*` & `Ctx.Unary.*` Combinators -/

theorem vnPair2_of_parts (x : (BinaryTree × Pol) × Pol) {s1 s2 : VecNatSummary}
    (h1 : VecNatPolLe x.1.2 s1) (h2 : VecNatPolLe x.2 s2) :
    VecNatPolPair2Le x s1 s2 := ⟨h1, h2⟩

def vnGive1Entries (sa2 : VecNatSummary) (w : ℕ) : List (VecNatSummary × VecNatSummary) :=
  (sa2, vnAddCap sa2 vnOneUnit) :: List.replicate w (vnOneUnit, vnOneUnit)

def vnGive2Entries (sa2 sb2 : VecNatSummary) (w : ℕ) : List (VecNatSummary × VecNatSummary) :=
  let sA := vnAddCap sa2 vnOneUnit
  (sb2, vnAddCap sb2 sA) :: (sa2, sA) :: List.replicate w (vnOneUnit, vnOneUnit)

def vnGive3Entries (sa2 sb2 sc2 : VecNatSummary) (w : ℕ) : List (VecNatSummary × VecNatSummary) :=
  let sA := vnAddCap sa2 vnOneUnit
  let sB := vnAddCap sb2 sA
  (sc2, vnAddCap sc2 sB) :: (sb2, sB) :: (sa2, sA) :: List.replicate w (vnOneUnit, vnOneUnit)

@[simp] theorem vnGive1Entries_length (sa2 : VecNatSummary) (w : ℕ) :
    (vnGive1Entries sa2 w).length = w + 1 := by simp [vnGive1Entries]

@[simp] theorem vnGive2Entries_length (sa2 sb2 : VecNatSummary) (w : ℕ) :
    (vnGive2Entries sa2 sb2 w).length = w + 2 := by simp [vnGive2Entries]

@[simp] theorem vnGive3Entries_length (sa2 sb2 sc2 : VecNatSummary) (w : ℕ) :
    (vnGive3Entries sa2 sb2 sc2 w).length = w + 3 := by simp [vnGive3Entries]

private theorem vnsubst_give1 {a : (BinaryTree × Pol) × Pol} {sa2 : VecNatSummary}
    (ha2 : VecNatPolLe a.2 sa2) (w : ℕ) :
    VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata a).2 (vnGive1Entries sa2 w) := by
  have h := VecNatSubstLe.of_cons ha2 (vnsubst_bare (w + 1))
  exact ⟨h.1, vnsubst_bare w⟩

private theorem vnsubst_give2 {a b : (BinaryTree × Pol) × Pol} {sa2 sb2 : VecNatSummary}
    (ha2 : VecNatPolLe a.2 sa2) (hb2 : VecNatPolLe b.2 sb2) (w : ℕ) :
    VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
        QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata a) b).2 (vnGive2Entries sa2 sb2 w) :=
  VecNatSubstLe.of_cons hb2 (vnsubst_give1 ha2 w)

private theorem vnsubst_give3 {a b c : (BinaryTree × Pol) × Pol} {sa2 sb2 sc2 : VecNatSummary}
    (ha2 : VecNatPolLe a.2 sa2) (hb2 : VecNatPolLe b.2 sb2) (hc2 : VecNatPolLe c.2 sc2) (w : ℕ) :
    VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
        (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
          QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata a) b) c).2 (vnGive3Entries sa2 sb2 sc2 w) :=
  VecNatSubstLe.of_cons hc2 (vnsubst_give2 ha2 hb2 w)

private theorem vnsubst_allow_give {a : (BinaryTree × Pol) × Pol} {b : Pol} {sa2 sb : VecNatSummary}
    (ha2 : VecNatPolLe a.2 sa2) (hb : VecNatPolLe b sb) (w : ℕ) :
    VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.allow.xdata
        QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata b) a).2 (vnGive2Entries sb sa2 w) := by
  have h1 := VecNatSubstLe.of_cons hb (vnsubst_bare (w + 1))
  have h1' : VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.allow.xdata
      QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata b).2 (vnGive1Entries sb w) :=
    ⟨h1.1, vnsubst_bare w⟩
  exact VecNatSubstLe.of_cons ha2 h1'

/-! ### Core `Poly.*` & `PolyU.*` Exact-`Nat` Rules -/

def vnUnAdd12Cap (sA1 sA2 sB1 sB2 : VecNatSummary) : VecNatSummary :=
  vnPolyLe12Cap ⟨11, 3, [0, 1], [], 1, 1⟩
    (vnGive12Cap (vnGive12Cap vnConst1 sA1) sB1) (vnGive2Entries sA2 sB2 1)

theorem vnPair2_un_add {a b : (BinaryTree × Pol) × Pol} {sA1 sA2 sB1 sB2 : VecNatSummary}
    (ha : VecNatPolPair2Le a sA1 sA2) (hb : VecNatPolPair2Le b sB1 sB2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_add.xdata a b)
      (vnUnAdd12Cap sA1 sA2 sB1 sB2) (vnAddCap sA2 sB2) := by
  have hc1 := vnpol_give_12 (vnpol_give_12 vnpol_bare_12 ha.p12) hb.p12
  exact ⟨vnpol_poly_le_12 vnpol_list_append_xcore_12 hc1 (vnsubst_give2 ha.p2 hb.p2 1) (by simp),
         ha.p2.of_add hb.p2⟩

def vnUnMul12Cap (sA1 sA2 sB1 sB2 : VecNatSummary) : VecNatSummary :=
  vnPolyLe12Cap ⟨3369363, 3, [3, 3], [], 256, 3⟩
    (vnGive12Cap (vnGive12Cap vnConst1 sA1) sB1) (vnGive2Entries sA2 sB2 1)

def vnUnMul2Cap (sA2 sB2 : VecNatSummary) : VecNatSummary :=
  vnSubstCap ⟨0, 3, [1, 1], [], 1, 1⟩ (vnGive2Entries sA2 sB2 1)

theorem vnPair2_un_mul {a b : (BinaryTree × Pol) × Pol} {sA1 sA2 sB1 sB2 : VecNatSummary}
    (ha : VecNatPolPair2Le a sA1 sA2) (hb : VecNatPolPair2Le b sB1 sB2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_mul.xdata a b)
      (vnUnMul12Cap sA1 sA2 sB1 sB2) (vnUnMul2Cap sA2 sB2) := by
  have hc1 := vnpol_give_12 (vnpol_give_12 vnpol_bare_12 ha.p12) hb.p12
  exact ⟨vnpol_poly_le_12 vnpol_un_mul_xcore_12 hc1 (vnsubst_give2 ha.p2 hb.p2 1) (by simp),
         vnpol_poly_le_2 vnpol_un_mul_xcore_2 (vnsubst_give2 ha.p2 hb.p2 1) (by simp)⟩

def vnUnSucc12Cap (sA1 : VecNatSummary) : VecNatSummary :=
  vnAddCap (vnAddCap vnConst1 sA1) vnConst3

theorem vnPair2_un_succ {a : (BinaryTree × Pol) × Pol} {sA1 sA2 : VecNatSummary}
    (ha : VecNatPolPair2Le a sA1 sA2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_succ.xdata a)
      (vnUnSucc12Cap sA1) (vnAddCap vnConst1 sA2) :=
  ⟨(vnpol_const1.of_add ha.p12).of_add vnpol_const3, vnpol_const1.of_add ha.p2⟩

def vnOfBd12Cap (sa12 sa2 sb : VecNatSummary) : VecNatSummary :=
  vnPolyLe12Cap ⟨2500640, 3, [2, 1], [], 256, 3⟩ (vnGive12Cap vnConst1 sa12) (vnGive2Entries sb sa2 1)

def vnOfBd2Cap (sa2 sb : VecNatSummary) : VecNatSummary :=
  vnSubstCap ⟨2, 3, [0, 1], [], 1, 1⟩ (vnGive2Entries sb sa2 1)

theorem vnPair2_of_bd {a : (BinaryTree × Pol) × Pol} {b : Pol} {sa12 sa2 sb : VecNatSummary}
    (ha1 : VecNatPolLe a.1.2 sa12) (ha2 : VecNatPolLe a.2 sa2) (hb : VecNatPolLe b sb) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata a b)
      (vnOfBd12Cap sa12 sa2 sb) (vnOfBd2Cap sa2 sb) := by
  have hc1 := vnpol_give_12 vnpol_bare_12 ha1
  exact ⟨vnpol_poly_le_12 vnpol_of_bd_xcore_12 hc1 (vnsubst_allow_give ha2 hb 1) (by simp),
         vnpol_poly_le_2 vnpol_of_bd_xcore_2 (vnsubst_allow_give ha2 hb 1) (by simp)⟩

def vnToPoly12Cap (sa12 sa2 : VecNatSummary) : VecNatSummary :=
  vnPolyLe12Cap ⟨16, 2, [2], [], 1, 1⟩ (vnGive12Cap vnConst1 sa12) (vnGive1Entries sa2 1)

def vnToPoly2Cap (sa2 : VecNatSummary) : VecNatSummary :=
  vnAddCap (vnPbdMulCap vnConst2 (vnLgCap sa2)) vnConst3

theorem vnPair2_toPoly {a : (BinaryTree × Pol) × Pol} {sa12 sa2 : VecNatSummary}
    (ha1 : VecNatPolLe a.1.2 sa12) (ha2 : VecNatPolLe a.2 sa2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.PolyU.toPoly.xdata a)
      (vnToPoly12Cap sa12 sa2) (vnToPoly2Cap sa2) := by
  have hc1 := vnpol_give_12 vnpol_bare_12 ha1
  exact ⟨vnpol_poly_le_12 vnpol_polyU_count_xcore_12 hc1 (vnsubst_give1 ha2 1) (by simp),
         (VecNatPolLe.of_pbd_mul vnpol_const2 ha2.of_lg).of_add vnpol_const3⟩

def vnNatMul12Cap (sa12 sa2 sb12 sb2 : VecNatSummary) : VecNatSummary :=
  vnPolyLe12Cap ⟨17, 3, [1, 1], [], 1, 1⟩
    (vnGive12Cap (vnGive12Cap vnConst1 sa12) sb12) (vnGive2Entries sa2 sb2 1)

def vnNatMul2Cap (sa2 sb2 : VecNatSummary) : VecNatSummary :=
  vnSubstCap ⟨2, 3, [1, 1], [], 2, 1⟩ (vnGive2Entries sa2 sb2 1)

theorem vnPair2_nat_mul {a b : (BinaryTree × Pol) × Pol} {sa12 sa2 sb12 sb2 : VecNatSummary}
    (ha1 : VecNatPolLe a.1.2 sa12) (ha2 : VecNatPolLe a.2 sa2)
    (hb1 : VecNatPolLe b.1.2 sb12) (hb2 : VecNatPolLe b.2 sb2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.nat_mul.xdata a b)
      (vnNatMul12Cap sa12 sa2 sb12 sb2) (vnNatMul2Cap sa2 sb2) := by
  have hc1 := vnpol_give_12 (vnpol_give_12 vnpol_bare_12 ha1) hb1
  exact ⟨vnpol_poly_le_12 vnpol_nat_mul_xcore_12 hc1 (vnsubst_give2 ha2 hb2 1) (by simp),
         vnpol_poly_le_2 vnpol_nat_mul_xcore_2 (vnsubst_give2 ha2 hb2 1) (by simp)⟩

def vnNatPow12Cap (sa12 sa2 sb12 sb2 : VecNatSummary) : VecNatSummary :=
  vnPolyLe12Cap ⟨23, 3, [2, 2], [], 1, 1⟩
    (vnGive12Cap (vnGive12Cap vnConst1 sb12) sa12) (vnGive2Entries sb2 sa2 1)

def vnNatPow2Cap (sa2 sb2 : VecNatSummary) : VecNatSummary :=
  vnSubstCap ⟨4, 3, [1, 1], [], 1, 1⟩ (vnGive2Entries sb2 sa2 1)

theorem vnPair2_nat_pow {a b : (BinaryTree × Pol) × Pol} {sa12 sa2 sb12 sb2 : VecNatSummary}
    (ha1 : VecNatPolLe a.1.2 sa12) (ha2 : VecNatPolLe a.2 sa2)
    (hb1 : VecNatPolLe b.1.2 sb12) (hb2 : VecNatPolLe b.2 sb2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.nat_pow.xdata a b)
      (vnNatPow12Cap sa12 sa2 sb12 sb2) (vnNatPow2Cap sa2 sb2) := by
  have hc1 := vnpol_give_12 (vnpol_give_12 vnpol_bare_12 hb1) ha1
  exact ⟨vnpol_poly_le_12 vnpol_nat_pow_xcore_12 hc1 (vnsubst_give2 hb2 ha2 1) (by simp),
         vnpol_poly_le_2 vnpol_nat_pow_xcore_2 (vnsubst_give2 hb2 ha2 1) (by simp)⟩

def vnNatSub12Cap (sa12 sa2 sb12 sb2 : VecNatSummary) : VecNatSummary :=
  vnPolyLe12Cap ⟨13, 3, [1, 1], [], 2, 1⟩
    (vnGive12Cap (vnGive12Cap vnConst1 sa12) sb12) (vnGive2Entries sa2 sb2 1)

def vnNatSub2Cap (sa2 sb2 : VecNatSummary) : VecNatSummary :=
  vnSubstCap ⟨4, 3, [0, 1], [], 1, 1⟩ (vnGive2Entries sa2 sb2 1)

theorem vnPair2_nat_sub {a b : (BinaryTree × Pol) × Pol} {sa12 sa2 sb12 sb2 : VecNatSummary}
    (ha1 : VecNatPolLe a.1.2 sa12) (ha2 : VecNatPolLe a.2 sa2)
    (hb1 : VecNatPolLe b.1.2 sb12) (hb2 : VecNatPolLe b.2 sb2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.nat_sub.xdata a b)
      (vnNatSub12Cap sa12 sa2 sb12 sb2) (vnNatSub2Cap sa2 sb2) := by
  have hc1 := vnpol_give_12 (vnpol_give_12 vnpol_bare_12 ha1) hb1
  exact ⟨vnpol_poly_le_12 vnpol_nat_sub_xcore_12 hc1 (vnsubst_give2 ha2 hb2 1) (by simp),
         vnpol_poly_le_2 vnpol_nat_sub_xcore_2 (vnsubst_give2 ha2 hb2 1) (by simp)⟩

def vnNatSucc12Cap (sa12 sa2 : VecNatSummary) : VecNatSummary :=
  vnPolyLe12Cap ⟨12, 2, [1], [], 1, 1⟩ (vnGive12Cap vnConst1 sa12) (vnGive1Entries sa2 1)

def vnNatSucc2Cap (sa2 : VecNatSummary) : VecNatSummary :=
  vnSubstCap ⟨2, 2, [1], [], 1, 1⟩ (vnGive1Entries sa2 1)

theorem vnPair2_nat_succ {a : (BinaryTree × Pol) × Pol} {sa12 sa2 : VecNatSummary}
    (ha1 : VecNatPolLe a.1.2 sa12) (ha2 : VecNatPolLe a.2 sa2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata a)
      (vnNatSucc12Cap sa12 sa2) (vnNatSucc2Cap sa2) := by
  have hc1 := vnpol_give_12 vnpol_bare_12 ha1
  exact ⟨vnpol_poly_le_12 vnpol_nat_succ_xcore_12 hc1 (vnsubst_give1 ha2 1) (by simp),
         vnpol_poly_le_2 vnpol_nat_succ_xcore_2 (vnsubst_give1 ha2 1) (by simp)⟩

/-! ### Exact-`Nat` `Poly.const` & `Poly.un_const` (Zero `LogSummary`!) -/

def vnConstNat2Cap (C : ℕ) : VecNatSummary :=
  ⟨Nat.add (fastSizeWide C) 6, 0, [], [], 0, 1⟩

private theorem vnPair2_const_nat {c C : ℕ} (hc : c ≤ C) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.const.xdata c) vnConst1 (vnConstNat2Cap C) := by
  refine ⟨vnpol_const1, ?_⟩
  have hdepth : treeDepth (QL.enc c) ≤ C.size + 1 :=
    td_enc_nat_of_size (Nat.size_le_size hc)
  have hsize : (QL.enc c).size ≤ 2 ^ (C.size + 1) := treeSize_le_two_pow_of_depth hdepth
  have hbits : (Factor.above ((QL.enc c).size + 1) 0).bits ≤ Nat.add (fastSizeWide C) 6 := by
    have h1 := factor_bits_above_le ((QL.enc c).size + 1) 0
    have hsz : C.size ≤ fastSizeWide C := size_le_fastSizeWide C
    have hlt2 : (QL.enc c).size + 1 < 2 ^ (C.size + 2) := by
      by_cases hC0 : C.size = 0
      · have hc0 : c = 0 := by
          have := Nat.size_le_size hc; rw [hC0] at this
          exact Nat.size_eq_zero.mp (Nat.eq_zero_of_le_zero this)
        subst hc0; rw [hC0]; decide
      · have hgt1 : 1 < 2 ^ (C.size + 1) := by
          have : 1 ≤ C.size := Nat.pos_of_ne_zero hC0
          have : 2 ^ 2 ≤ 2 ^ (C.size + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have h2p : 2 ^ (C.size + 2) = 2 ^ (C.size + 1) + 2 ^ (C.size + 1) := by
          rw [Nat.pow_succ]; omega
        omega
    have h2' : ((QL.enc c).size + 1).size ≤ C.size + 2 := Nat.size_le.mpr hlt2
    simp only [Nat.add_eq]; omega
  exact VecNatPolLe.of_one_const (factor_above_lead_lt _ _) hbits

private theorem vnpol_const_mod64 (c : ℕ) :
    VecNatPolLe (unConstBr0 c).1.2 vnConst1 ∧
    VecNatPolLe (unConstBr0 c).2 ⟨68, 0, [], [], 0, 1⟩ := by
  refine ⟨vnpol_const1, ?_⟩
  have hsz : (QL.enc (QL.UnaryNumber.mk (c % 64))).size ≤ 2 ^ 63 := leafCount_unaryNumber_mod64_le_pow c
  have hlt : (QL.enc (QL.UnaryNumber.mk (c % 64))).size + 1 < 2 ^ 64 := by
    have : 2 ^ 63 + 1 < 2 ^ 64 := by decide
    omega
  have hbits : (Factor.above ((QL.enc (QL.UnaryNumber.mk (c % 64))).size + 1) 0).bits ≤ 68 := by
    have h1 := factor_bits_above_le ((QL.enc (QL.UnaryNumber.mk (c % 64))).size + 1) 0
    have h2 : ((QL.enc (QL.UnaryNumber.mk (c % 64))).size + 1).size ≤ 64 := Nat.size_le.mpr hlt
    omega
  exact VecNatPolLe.of_one_const (factor_above_lead_lt _ _) hbits

private theorem VecNatPolLe.of_un_const_12 (c : ℕ) {s0 s1 : VecNatSummary}
    (h0 : VecNatPolLe (unConstBr0 c).1.2 s0)
    (h1 : VecNatPolLe (unConstBr1 c).1.2 s1) :
    VecNatPolLe (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata c).1.2 (VecNatSummary.max s0 s1) := by
  change VecNatPolLe (Nat.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (unConstBr0 c) (fun _ _ => unConstBr1 c) (min (c / 64) 1)).1.2 _
  have hle : min (c / 64) 1 ≤ 1 := Nat.min_le_right _ _
  cases h : min (c / 64) 1 with
  | zero => exact h0.mono_le (VecNatSummary.le_max_left _ _)
  | succ k =>
    cases k with
    | zero => exact h1.mono_le (VecNatSummary.le_max_right _ _)
    | succ _ => omega

private theorem VecNatPolLe.of_un_const_2 (c : ℕ) {s0 s1 : VecNatSummary}
    (h0 : VecNatPolLe (unConstBr0 c).2 s0)
    (h1 : VecNatPolLe (unConstBr1 c).2 s1) :
    VecNatPolLe (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata c).2 (VecNatSummary.max s0 s1) := by
  change VecNatPolLe (Nat.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (unConstBr0 c) (fun _ _ => unConstBr1 c) (min (c / 64) 1)).2 _
  have hle : min (c / 64) 1 ≤ 1 := Nat.min_le_right _ _
  cases h : min (c / 64) 1 with
  | zero => exact h0.mono_le (VecNatSummary.le_max_left _ _)
  | succ k =>
    cases k with
    | zero => exact h1.mono_le (VecNatSummary.le_max_right _ _)
    | succ _ => omega

def vnUnConstXCore12Cap (C : ℕ) : VecNatSummary :=
  VecNatSummary.max vnConst1
    (vnOfBd12Cap vnConst1 (vnConstNat2Cap C) ⟨Nat.add (fastSizeWide (Nat.add C 1)) 4, 0, [], [], 0, 1⟩)

def vnUnConstXCore2Cap (C : ℕ) : VecNatSummary :=
  VecNatSummary.max ⟨68, 0, [], [], 0, 1⟩
    (vnOfBd2Cap (vnConstNat2Cap C) ⟨Nat.add (fastSizeWide (Nat.add C 1)) 4, 0, [], [], 0, 1⟩)

theorem vnPair2_un_const_xcore (c : ℕ) {C : ℕ} (hc : c ≤ C) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata c)
      (vnUnConstXCore12Cap C) (vnUnConstXCore2Cap C) := by
  have h0 := vnpol_const_mod64 c
  have hcn := vnPair2_const_nat hc
  have hbd := VecNatPolLe.of_pbd_const hc
  have h1 := vnPair2_of_bd hcn.p12 hcn.p2 hbd
  exact ⟨VecNatPolLe.of_un_const_12 c h0.1 h1.p12, VecNatPolLe.of_un_const_2 c h0.2 h1.p2⟩

def vnUnConst12Cap (C : ℕ) : VecNatSummary :=
  vnPolyLe12Cap (vnUnConstXCore12Cap C) vnConst1 []

def vnUnConst2Cap (C : ℕ) : VecNatSummary :=
  vnSubstCap (vnUnConstXCore2Cap C) []

theorem vnPair2_un_const (c : ℕ) {C : ℕ} (hc : c ≤ C) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_const.xdata c)
      (vnUnConst12Cap C) (vnUnConst2Cap C) := by
  have hx := vnPair2_un_const_xcore c hc
  have hw1 : (vnUnConstXCore12Cap C).width ≤ 0 := by
    dsimp [vnUnConstXCore12Cap, vnOfBd12Cap, vnPolyLe12Cap, vnGive12Cap, vnGive2Entries,
      vnConst1, vnConst3, vnOneUnit, vnConstNat2Cap, vnAddCap, vnSubstCap, vnLargestCap,
      vnMulCap, vnSubstMonGo, vnSubstMonStep, vnMulCapKeepTiers, vnPowerCap, VecNatSummary.max,
      fastMax]
    decide
  have hw2 : (vnUnConstXCore2Cap C).width ≤ 0 := by
    dsimp [vnUnConstXCore2Cap, vnOfBd2Cap, vnGive2Entries, vnOneUnit, vnConstNat2Cap,
      vnAddCap, vnSubstCap, vnLargestCap, vnMulCap, vnSubstMonGo, vnSubstMonStep,
      vnMulCapKeepTiers, vnPowerCap, VecNatSummary.max, fastMax]
    decide
  exact ⟨vnpol_poly_le_12 hx.p12 vnpol_bare_12 (vnsubst_bare 0) hw1,
         vnpol_poly_le_2 hx.p2 (vnsubst_bare 0) hw2⟩

/-! ### Exact-`Nat` `Poly.un_pow.xcore` & `Poly.un_pow` (Zero `LogSummary`!) -/

section VnUnPow

local elab "vn_poly_ascend_xdata" : term =>
  pure <| Lean.mkConst <|
    Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr
      (Lean.Name.mkNum `QL.Named.Library.Poly.QL.priv.QL.Data.Basic.Descent 0) "QL") "Poly") "ascend") "xdata"

local elab "vn_poly_small_un_pow_xdata" : term =>
  pure <| Lean.mkConst <|
    Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr
      (Lean.Name.mkNum `QL.Named.Library.Poly.QL.priv.QL.Data.Number.Binary 0) "QL") "Poly") "small_un_pow") "xdata"

local elab "vn_poly_half_xdata" : term =>
  pure <| Lean.mkConst <|
    Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr
      (Lean.Name.mkNum `QL.Named.Library.Poly.QL.priv.QL.Data.Number.Nat 0) "QL") "Poly") "half") "xdata"

private theorem vnpol_nat_eq_zero_var :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.nat_eq_zero.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
      ⟨5, 0, [], [], 0, 1⟩ ⟨2, 0, [], [], 0, 1⟩ :=
  ⟨VecNatPolLe.of_check (by decide +kernel), VecNatPolLe.of_check (by decide +kernel)⟩

private theorem vnpol_half_var :
    VecNatPolPair2Le (vn_poly_half_xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
      ⟨4, 0, [], [], 0, 1⟩ ⟨0, 2, [1], [], 1, 1⟩ :=
  ⟨VecNatPolLe.of_check (by decide +kernel), VecNatPolLe.of_check (by decide +kernel)⟩

private theorem vnpol_const_un1 :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.const.xdata (QL.UnaryNumber.mk 1))
      vnConst1 vnConst3 :=
  ⟨VecNatPolLe.of_check (by decide +kernel), VecNatPolLe.of_check (by decide +kernel)⟩

private theorem vnpol_mod_two_fst_var :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.mod_two.xdata
      (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata))
      ⟨8, 0, [], [], 0, 1⟩ ⟨3, 2, [1], [], 1, 1⟩ :=
  ⟨VecNatPolLe.of_check (by decide +kernel), VecNatPolLe.of_check (by decide +kernel)⟩

private theorem vnpol_var_12 :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.var.xdata.1.2 ⟨3, 0, [], [], 0, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_var_2 :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.var.xdata.2 (vnSelf1Summary 0) :=
  VecNatPolLe.of_self_fst 0

private theorem vnpol_fst_var :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
      ⟨4, 0, [], [], 0, 1⟩ (vnSelf1Summary 0) :=
  ⟨VecNatPolLe.of_check (by decide +kernel), VecNatPolLe.of_check (by decide +kernel)⟩

private theorem vnpol_snd_var :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
      ⟨4, 0, [], [], 0, 1⟩ (vnSelf1Summary 0) :=
  ⟨VecNatPolLe.of_check (by decide +kernel), VecNatPolLe.of_check (by decide +kernel)⟩

private theorem vnpol_nil :
    VecNatPolPair2Le QL.Named.Library.Poly.QL.Poly.nil.xdata vnConst1 vnConst1 :=
  ⟨vnpol_const1, vnpol_const1⟩

private def vnWeaken12Cap (s1 : VecNatSummary) : VecNatSummary :=
  vnAddCap (vnAddCap vnConst1 (vnShiftCap s1)) vnConst1

private theorem vnPair2_weaken {a : (BinaryTree × Pol) × Pol} {s1 s2 : VecNatSummary}
    (ha : VecNatPolPair2Le a s1 s2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.weaken.xdata a)
      (vnWeaken12Cap s1) (vnShiftCap s2) :=
  ⟨(vnpol_const1.of_add ha.p12.of_shift).of_add vnpol_const1, ha.p2.of_shift⟩

private def vnProj12Cap (s1 : VecNatSummary) : VecNatSummary :=
  vnAddCap (vnAddCap s1 vnConst1) vnConst1

private theorem vnPair2_fst {a : (BinaryTree × Pol) × Pol} {s1 s2 : VecNatSummary}
    (ha : VecNatPolPair2Le a s1 s2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.fst.xdata a) (vnProj12Cap s1) s2 :=
  ⟨(ha.p12.of_add vnpol_const1).of_add vnpol_const1, ha.p2⟩

private theorem vnPair2_snd {a : (BinaryTree × Pol) × Pol} {s1 s2 : VecNatSummary}
    (ha : VecNatPolPair2Le a s1 s2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.snd.xdata a) (vnProj12Cap s1) s2 :=
  ⟨(ha.p12.of_add vnpol_const1).of_add vnpol_const1, ha.p2⟩

private theorem vnPair2_mk {a b : (BinaryTree × Pol) × Pol} {sA1 sA2 sB1 sB2 : VecNatSummary}
    (ha : VecNatPolPair2Le a sA1 sA2) (hb : VecNatPolPair2Le b sB1 sB2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.mk.xdata a b)
      (vnGive12Cap sA1 sB1) (vnAddCap sA2 sB2) :=
  ⟨(ha.p12.of_add hb.p12).of_add vnpol_const3, ha.p2.of_add hb.p2⟩

private theorem vnPair2_cons {a b : (BinaryTree × Pol) × Pol} {sA1 sA2 sB1 sB2 : VecNatSummary}
    (ha : VecNatPolPair2Le a sA1 sA2) (hb : VecNatPolPair2Le b sB1 sB2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.cons.xdata a b)
      (vnGive12Cap sA1 sB1) (vnAddCap sA2 sB2) :=
  vnPair2_mk ha hb

private theorem vnPair2_inl {a : (BinaryTree × Pol) × Pol} {s1 s2 : VecNatSummary}
    (ha : VecNatPolPair2Le a s1 s2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.inl.xdata a)
      (vnGive12Cap vnConst1 s1) (vnAddCap vnConst1 s2) :=
  vnPair2_mk vnpol_nil ha

private theorem vnPair2_inr {a : (BinaryTree × Pol) × Pol} {s1 s2 : VecNatSummary}
    (ha : VecNatPolPair2Le a s1 s2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.inr.xdata a)
      (vnGive12Cap vnConst1 s1) (vnAddCap vnConst2 s2) :=
  vnPair2_mk ⟨vnpol_const1, vnpol_const2⟩ ha

private def vnCond12Cap (sC sA1 sB1 : VecNatSummary) : VecNatSummary :=
  let sCons := vnAddCap (vnAddCap sC vnConst1) vnConst3
  vnAddCap (vnAddCap sCons (vnAddCap (vnMaxCap sA1 sB1) vnConst1)) vnConst1

private theorem vnPair2_cond {c : BinaryTree × Pol} {a b : (BinaryTree × Pol) × Pol}
    {sC sA1 sA2 sB1 sB2 : VecNatSummary}
    (hc : VecNatPolLe c.2 sC) (ha : VecNatPolPair2Le a sA1 sA2) (hb : VecNatPolPair2Le b sB1 sB2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.cond.xdata c a b)
      (vnCond12Cap sC sA1 sB1) (vnMaxCap sA2 sB2) :=
  ⟨(((hc.of_add vnpol_const1).of_add vnpol_const3).of_add
     ((ha.p12.of_max hb.p12).of_add vnpol_const1)).of_add vnpol_const1,
   ha.p2.of_max hb.p2⟩

private def vnLoop12Cap (sBound sInit1 sInv sBody1 : VecNatSummary) : VecNatSummary :=
  let sD4 := vnAddCap (vnAddCap vnConst1 sInit1) vnConst3
  let sG2 := vnPbdOfOverCap sBody1 sInv
  let sRun := vnPbdMulCap (vnAddCap sBound vnConst1)
    (vnAddCap (vnAddCap sG2 vnConst20) vnConst3)
  vnAddCap (vnAddCap sD4 (vnAddCap (vnAddCap sRun vnConst1) vnConst1)) vnConst1

private theorem vnPair2_loop {bound inv : Pol} {init body : (BinaryTree × Pol) × Pol}
    {sBound sInit1 sInit2 sInv sBody1 sBody2 : VecNatSummary}
    (hb : VecNatPolLe bound sBound) (hinit : VecNatPolPair2Le init sInit1 sInit2)
    (hinv : VecNatPolLe inv sInv) (hbody : VecNatPolPair2Le body sBody1 sBody2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.loop.xdata bound init inv body)
      (vnLoop12Cap sBound sInit1 sInv sBody1) (vnPbdOfOverCap sBody2 sInv) := by
  have hd4 : VecNatPolLe (QL.Named.Library.Poly.QL.Computes.cons.xdata
      QL.Named.Library.Poly.QL.Computes.inp.xdata init.1).2
      (vnAddCap (vnAddCap vnConst1 sInit1) vnConst3) :=
    (vnpol_const1.of_add hinit.p12).of_add vnpol_const3
  have hg2 := VecNatPolLe.of_pbd_of_ext hbody.p12 hinv
  have hg3 := VecNatPolLe.of_pbd_of_ext hbody.p2 hinv
  have hrun := VecNatPolLe.of_pbd_mul (hb.of_add vnpol_const1)
    ((hg2.of_add vnpol_const20).of_add vnpol_const3)
  exact ⟨(hd4.of_add ((hrun.of_add vnpol_const1).of_add vnpol_const1)).of_add vnpol_const1, hg3⟩

private def vnExtReflEntries (w : ℕ) : List (VecNatSummary × VecNatSummary) :=
  (vnSelfEntries w).map fun p => (vnShiftCap p.1, vnShiftCap p.2)

private def vnExt2ReflEntries (w : ℕ) : List (VecNatSummary × VecNatSummary) :=
  (vnExtReflEntries w).map fun p => (vnShiftCap p.1, vnShiftCap p.2)

private def vnConsExtEntries (sA : VecNatSummary) (w : ℕ) : List (VecNatSummary × VecNatSummary) :=
  let tail := vnExtReflEntries (fastMax w 1)
  (sA, vnAddCap sA (vnShiftCap (vnSelf2Summary 0))) :: tail

private def vnConsExt2Entries (sA : VecNatSummary) (w : ℕ) : List (VecNatSummary × VecNatSummary) :=
  let tail := vnExt2ReflEntries (fastMax w 1)
  (sA, vnAddCap sA (vnShiftCap (vnShiftCap (vnSelf2Summary 0)))) :: tail

private def vnConsSelfEntries (sA : VecNatSummary) (w : ℕ) : List (VecNatSummary × VecNatSummary) :=
  let tail := vnSelfEntries (fastMax w 1)
  (sA, vnAddCap sA (vnSelf2Summary 0)) :: tail

private theorem vnsubst_ext_refl (w : ℕ) :
    VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata
      QL.Named.Library.Poly.QL.Ctx.Le.refl.xdata).2 (vnExtReflEntries w) :=
  VecNatSubstLe.of_shift (VecNatSubstLe.of_self w)

private theorem vnsubst_cons_ext {a : (BinaryTree × Pol) × Pol} {sA : VecNatSummary}
    (ha : VecNatPolLe a.2 sA) (w : ℕ) :
    VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.cut.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata QL.Named.Library.Poly.QL.Ctx.Le.refl.xdata) a).2
      (vnConsExtEntries sA w) := by
  have hw : 1 ≤ fastMax w 1 := le_fastMax_right _ _
  have hself : VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata
      QL.Named.Library.Poly.QL.Ctx.Le.refl.xdata).2
      ((vnShiftCap (vnSelf1Summary 0), vnShiftCap (vnSelf2Summary 0)) ::
        (vnSelfEntriesFrom 1 (fastMax w 1 - 1)).map fun p => (vnShiftCap p.1, vnShiftCap p.2)) := by
    have heq : vnExtReflEntries (fastMax w 1) =
        (vnShiftCap (vnSelf1Summary 0), vnShiftCap (vnSelf2Summary 0)) ::
        (vnSelfEntriesFrom 1 (fastMax w 1 - 1)).map fun p => (vnShiftCap p.1, vnShiftCap p.2) := by
      unfold vnExtReflEntries vnSelfEntries
      cases h : fastMax w 1 with
      | zero => omega
      | succ k => rfl
    rw [← heq]; exact vnsubst_ext_refl _
  have hcons := VecNatSubstLe.of_cons ha hself
  have heq2 : vnConsExtEntries sA w =
      (sA, vnAddCap sA (vnShiftCap (vnSelf2Summary 0))) ::
      (vnShiftCap (vnSelf1Summary 0), vnShiftCap (vnSelf2Summary 0)) ::
      (vnSelfEntriesFrom 1 (fastMax w 1 - 1)).map fun p => (vnShiftCap p.1, vnShiftCap p.2) := by
    unfold vnConsExtEntries vnExtReflEntries vnSelfEntries
    cases h : fastMax w 1 with
    | zero => omega
    | succ k => rfl
  rw [heq2]; exact hcons

private theorem vnsubst_cons_ext2 {a : (BinaryTree × Pol) × Pol} {sA : VecNatSummary}
    (ha : VecNatPolLe a.2 sA) (w : ℕ) :
    VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.cut.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata
        (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata QL.Named.Library.Poly.QL.Ctx.Le.refl.xdata)) a).2
      (vnConsExt2Entries sA w) := by
  have hw : 1 ≤ fastMax w 1 := le_fastMax_right _ _
  have hself : VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata QL.Named.Library.Poly.QL.Ctx.Le.refl.xdata)).2
      ((vnShiftCap (vnShiftCap (vnSelf1Summary 0)), vnShiftCap (vnShiftCap (vnSelf2Summary 0))) ::
        ((vnSelfEntriesFrom 1 (fastMax w 1 - 1)).map fun p => (vnShiftCap p.1, vnShiftCap p.2)).map
          fun p => (vnShiftCap p.1, vnShiftCap p.2)) := by
    have heq : vnExt2ReflEntries (fastMax w 1) =
        (vnShiftCap (vnShiftCap (vnSelf1Summary 0)), vnShiftCap (vnShiftCap (vnSelf2Summary 0))) ::
        ((vnSelfEntriesFrom 1 (fastMax w 1 - 1)).map fun p => (vnShiftCap p.1, vnShiftCap p.2)).map
          fun p => (vnShiftCap p.1, vnShiftCap p.2) := by
      unfold vnExt2ReflEntries vnExtReflEntries vnSelfEntries
      cases h : fastMax w 1 with
      | zero => omega
      | succ k => rfl
    rw [← heq]; exact VecNatSubstLe.of_shift (vnsubst_ext_refl _)
  have hcons := VecNatSubstLe.of_cons ha hself
  have heq2 : vnConsExt2Entries sA w =
      (sA, vnAddCap sA (vnShiftCap (vnShiftCap (vnSelf2Summary 0)))) ::
      (vnShiftCap (vnShiftCap (vnSelf1Summary 0)), vnShiftCap (vnShiftCap (vnSelf2Summary 0))) ::
      ((vnSelfEntriesFrom 1 (fastMax w 1 - 1)).map fun p => (vnShiftCap p.1, vnShiftCap p.2)).map
        fun p => (vnShiftCap p.1, vnShiftCap p.2) := by
    unfold vnConsExt2Entries vnExt2ReflEntries vnExtReflEntries vnSelfEntries
    cases h : fastMax w 1 with
    | zero => omega
    | succ k => rfl
  rw [heq2]; exact hcons

private theorem vnsubst_cons_self {a : (BinaryTree × Pol) × Pol} {sA : VecNatSummary}
    (ha : VecNatPolLe a.2 sA) (w : ℕ) :
    VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.cut.xdata
      QL.Named.Library.Poly.QL.Ctx.Le.refl.xdata a).2 (vnConsSelfEntries sA w) := by
  have hw : 1 ≤ fastMax w 1 := le_fastMax_right _ _
  have hself : VecNatSubstLe QL.Named.Library.Poly.QL.Ctx.Le.refl.xdata.2
      ((vnSelf1Summary 0, vnSelf2Summary 0) :: vnSelfEntriesFrom 1 (fastMax w 1 - 1)) := by
    have heq : vnSelfEntries (fastMax w 1) =
        (vnSelf1Summary 0, vnSelf2Summary 0) :: vnSelfEntriesFrom 1 (fastMax w 1 - 1) := by
      unfold vnSelfEntries
      cases h : fastMax w 1 with
      | zero => omega
      | succ k => rfl
    rw [← heq]; exact VecNatSubstLe.of_self _
  have hcons := VecNatSubstLe.of_cons ha hself
  have heq2 : vnConsSelfEntries sA w =
      (sA, vnAddCap sA (vnSelf2Summary 0)) ::
      (vnSelf1Summary 0, vnSelf2Summary 0) :: vnSelfEntriesFrom 1 (fastMax w 1 - 1) := by
    unfold vnConsSelfEntries vnSelfEntries
    cases h : fastMax w 1 with
    | zero => omega
    | succ k => rfl
  rw [heq2]; exact hcons

private theorem vnpol_ext_refl_12 :
    VecNatPolLe (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata
      QL.Named.Library.Poly.QL.Ctx.Le.refl.xdata).1.2 (vnWeaken12Cap vnConst1) :=
  (vnpol_const1.of_add vnpol_const1.of_shift).of_add vnpol_const1

private theorem vnpol_ext2_refl_12 :
    VecNatPolLe (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata QL.Named.Library.Poly.QL.Ctx.Le.refl.xdata)).1.2
      (vnWeaken12Cap (vnWeaken12Cap vnConst1)) :=
  (vnpol_const1.of_add vnpol_ext_refl_12.of_shift).of_add vnpol_const1

private def vnAtExt12Cap (sF1 sA1 sA2 : VecNatSummary) : VecNatSummary :=
  vnPolyLe12Cap sF1 (vnGive12Cap (vnWeaken12Cap vnConst1) sA1) (vnConsExtEntries sA2 sF1.width)

private def vnAtExt2Cap (sF2 sA2 : VecNatSummary) : VecNatSummary :=
  vnSubstCap sF2 (vnConsExtEntries sA2 sF2.width)

private theorem vnPair2_atExt {f a : (BinaryTree × Pol) × Pol} {sF1 sF2 sA1 sA2 : VecNatSummary}
    (hf : VecNatPolPair2Le f sF1 sF2) (ha : VecNatPolPair2Le a sA1 sA2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.atExt.xdata f a)
      (vnAtExt12Cap sF1 sA1 sA2) (vnAtExt2Cap sF2 sA2) := by
  have hc1 := vnpol_give_12 vnpol_ext_refl_12 ha.p12
  exact ⟨vnpol_poly_le_12 hf.p12 hc1 (vnsubst_cons_ext ha.p2 sF1.width)
      (by simp [vnConsExtEntries, vnExtReflEntries, vnSelfEntries_length, fastMax_eq_max]; omega),
    vnpol_poly_le_2 hf.p2 (vnsubst_cons_ext ha.p2 sF2.width)
      (by simp [vnConsExtEntries, vnExtReflEntries, vnSelfEntries_length, fastMax_eq_max]; omega)⟩

private def vnListCases12Cap (sD1 sD2 s1_1 _s1_2 s2_1 _s2_2 : VecNatSummary) : VecNatSummary :=
  let sBr2_1 := vnPolyLe12Cap s2_1 (vnGive12Cap (vnWeaken12Cap vnConst1) ⟨3, 0, [], [], 0, 1⟩)
    (vnConsExtEntries (vnSelf1Summary 0) s2_1.width)
  let sBr1_1 := vnPolyLe12Cap s1_1 (vnWeaken12Cap vnConst1) (vnExtReflEntries s1_1.width)
  let sCond_1 := vnCond12Cap ⟨3, 0, [], [], 0, 1⟩ sBr2_1 sBr1_1
  vnPolyLe12Cap sCond_1 (vnGive12Cap vnConst1 sD1) (vnConsSelfEntries sD2 sCond_1.width)

private def vnListCases2Cap (sD2 s1_2 s2_2 : VecNatSummary) : VecNatSummary :=
  let sBr2_2 := vnSubstCap s2_2 (vnConsExtEntries (vnSelf1Summary 0) s2_2.width)
  let sBr1_2 := vnSubstCap s1_2 (vnExtReflEntries s1_2.width)
  let sCond_2 := vnMaxCap sBr2_2 sBr1_2
  vnSubstCap sCond_2 (vnConsSelfEntries sD2 sCond_2.width)

private theorem vnPair2_listCases {d d1 d2 : (BinaryTree × Pol) × Pol}
    {sD1 sD2 s1_1 s1_2 s2_1 s2_2 : VecNatSummary}
    (hd : VecNatPolPair2Le d sD1 sD2)
    (h1 : VecNatPolPair2Le d1 s1_1 s1_2)
    (h2 : VecNatPolPair2Le d2 s2_1 s2_2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.listCases.xdata d d1 d2)
      (vnListCases12Cap sD1 sD2 s1_1 s1_2 s2_1 s2_2)
      (vnListCases2Cap sD2 s1_2 s2_2) := by
  have hbr2_1 := vnpol_poly_le_12 h2.p12 (vnpol_give_12 vnpol_ext_refl_12 vnpol_var_12)
    (vnsubst_cons_ext vnpol_var_2 s2_1.width)
    (by simp [vnConsExtEntries, vnExtReflEntries, vnSelfEntries_length, fastMax_eq_max]; omega)
  have hbr2_2 := vnpol_poly_le_2 h2.p2 (vnsubst_cons_ext vnpol_var_2 s2_2.width)
    (by simp [vnConsExtEntries, vnExtReflEntries, vnSelfEntries_length, fastMax_eq_max]; omega)
  have hbr1_1 := vnpol_poly_le_12 h1.p12 vnpol_ext_refl_12 (vnsubst_ext_refl s1_1.width)
    (by simp [vnExtReflEntries, vnSelfEntries_length])
  have hbr1_2 := vnpol_poly_le_2 h1.p2 (vnsubst_ext_refl s1_2.width)
    (by simp [vnExtReflEntries, vnSelfEntries_length])
  have hcond := vnPair2_cond vnpol_var_12 ⟨hbr2_1, hbr2_2⟩ ⟨hbr1_1, hbr1_2⟩
  exact ⟨vnpol_poly_le_12 hcond.p12 (vnpol_give_12 vnpol_const1 hd.p12)
      (vnsubst_cons_self hd.p2 _)
      (by simp [vnConsSelfEntries, vnSelfEntries_length, fastMax_eq_max]; omega),
    vnpol_poly_le_2 hcond.p2 (vnsubst_cons_self hd.p2 _)
      (by simp [vnConsSelfEntries, vnSelfEntries_length, fastMax_eq_max]; omega)⟩

private def vnSmallUnPowCap (C : ℕ) : VecNatSummary :=
  vnAddCap (vnAddCap (vnPowerCap (vnSelf1Summary 0) C) vnConst1) vnConst1

private theorem vnpol_small_un_pow {c C : ℕ} (hc : c ≤ C) :
    VecNatPolLe (vn_poly_small_un_pow_xdata QL.Named.Library.Poly.QL.PolyT.given.xdata.2 c)
      (vnSmallUnPowCap C) :=
  ((VecNatPolLe.of_self_fst 0).of_pow hc |>.of_add vnpol_const1).of_add vnpol_const1

private def vnHolding1Cap : VecNatSummary :=
  vnAddCap (vnAddCap vnConst1 vnConst1) vnConst1

private theorem vnpol_holding_12 :
    VecNatPolLe QL.Named.Library.Poly.QL.Ctx.Le.holding.xdata.1.2 vnHolding1Cap :=
  (vnpol_const1.of_add vnpol_const1).of_add vnpol_const1

private def vnUnderHolding1Cap : VecNatSummary :=
  vnGive12Cap (vnWeaken12Cap vnHolding1Cap) ⟨3, 0, [], [], 0, 1⟩

private theorem vnpol_under_holding_12 :
    VecNatPolLe (QL.Named.Library.Poly.QL.Ctx.Le.under.xdata
      QL.Named.Library.Poly.QL.Ctx.Le.holding.xdata).1.2 vnUnderHolding1Cap :=
  vnpol_give_12 ((vnpol_const1.of_add vnpol_holding_12.of_shift).of_add vnpol_const1) vnpol_var_12

private theorem vnsubst_under_holding (w : ℕ) :
    VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.under.xdata
      QL.Named.Library.Poly.QL.Ctx.Le.holding.xdata).2 (vnConsExtEntries (vnSelf1Summary 0) w) :=
  vnsubst_cons_ext vnpol_var_2 w

private def vnFoldlOfLength12Cap (sList1 sList2 sLen sInit1 _sInit2 sStep1 sStep2 sInv : VecNatSummary) :
    VecNatSummary :=
  let sArg1_1 := vnProj12Cap (vnWeaken12Cap ⟨3, 0, [], [], 0, 1⟩)
  let sArg1_2 := vnShiftCap (vnShiftCap sInv)
  let sArg2_1 := ⟨4, 0, [], [], 0, 1⟩
  let sArg2_2 := vnShiftCap (vnShiftCap sList2)
  let sPair_1 := vnGive12Cap sArg1_1 sArg2_1
  let sPair_2 := vnAddCap sArg1_2 sArg2_2
  let sFeed_1 := vnPolyLe12Cap sStep1
    (vnGive12Cap (vnWeaken12Cap (vnWeaken12Cap vnConst1)) sPair_1)
    (vnConsExt2Entries sPair_2 sStep1.width)
  let sFeed_2 := vnSubstCap sStep2 (vnConsExt2Entries sPair_2 sStep2.width)
  let sBr1_1 := vnGive12Cap vnConst1 ⟨4, 0, [], [], 0, 1⟩
  let sBr1_2 := vnAddCap vnConst2 (vnSelf1Summary 0)
  let sBr2_1 := vnGive12Cap vnConst1 (vnGive12Cap ⟨4, 0, [], [], 0, 1⟩ sFeed_1)
  let sBr2_2 := vnAddCap vnConst1 (vnAddCap (vnSelf1Summary 0) sFeed_2)
  let sBody_1 := vnListCases12Cap ⟨4, 0, [], [], 0, 1⟩ (vnSelf1Summary 0) sBr1_1 sBr1_2 sBr2_1 sBr2_2
  vnLoop12Cap sLen (vnGive12Cap sList1 sInit1) (vnAddCap sList2 sInv) sBody_1

private theorem vnpol_foldl_of_length_12 {xs init step : (BinaryTree × Pol) × Pol}
    {len inv : Pol} {sList1 sList2 sLen sInit1 sInit2 sStep1 sStep2 sInv : VecNatSummary}
    (hxs : VecNatPolPair2Le xs sList1 sList2) (hlen : VecNatPolLe len sLen)
    (hinit : VecNatPolPair2Le init sInit1 sInit2) (hstep : VecNatPolPair2Le step sStep1 sStep2)
    (hinv : VecNatPolLe inv sInv) :
    VecNatPolLe (QL.Named.Library.Poly.QL.Poly.foldl_of_length.xdata xs len init step inv).1.2
      (vnFoldlOfLength12Cap sList1 sList2 sLen sInit1 sInit2 sStep1 sStep2 sInv) := by
  have harg1 : VecNatPolPair2Le
      (QL.Named.Library.Poly.QL.Poly.resize.xdata
        (QL.Named.Library.Poly.QL.Poly.snd.xdata
          (QL.Named.Library.Poly.QL.Poly.weaken.xdata QL.Named.Library.Poly.QL.Poly.var.xdata))
        inv.shift.shift)
      (vnProj12Cap (vnWeaken12Cap ⟨3, 0, [], [], 0, 1⟩)) (vnShiftCap (vnShiftCap sInv)) :=
    ⟨(vnPair2_snd (vnPair2_weaken ⟨vnpol_var_12, vnpol_var_2⟩)).p12, hinv.of_shift.of_shift⟩
  have harg2 : VecNatPolPair2Le
      (QL.Named.Library.Poly.QL.Poly.resize.xdata
        (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
        xs.2.shift.shift)
      ⟨4, 0, [], [], 0, 1⟩ (vnShiftCap (vnShiftCap sList2)) :=
    ⟨vnpol_fst_var.p12, hxs.p2.of_shift.of_shift⟩
  have hpair := vnPair2_mk harg1 harg2
  have hfeed : VecNatPolPair2Le _ _ _ :=
    ⟨vnpol_poly_le_12 hstep.p12 (vnpol_give_12 vnpol_ext2_refl_12 hpair.p12)
      (vnsubst_cons_ext2 hpair.p2 sStep1.width)
      (by simp [vnConsExt2Entries, vnExt2ReflEntries, vnExtReflEntries, vnSelfEntries_length, fastMax_eq_max]; omega),
     vnpol_poly_le_2 hstep.p2 (vnsubst_cons_ext2 hpair.p2 sStep2.width)
      (by simp [vnConsExt2Entries, vnExt2ReflEntries, vnExtReflEntries, vnSelfEntries_length, fastMax_eq_max]; omega)⟩
  have hbody := vnPair2_listCases vnpol_fst_var
    (vnPair2_inr vnpol_snd_var)
    (vnPair2_inl (vnPair2_mk vnpol_snd_var hfeed))
  have hloop := vnPair2_loop hlen (vnPair2_mk hxs hinit) (hxs.p2.of_add hinv) hbody
  exact hloop.p12

private def vnRecDownLoop1Cap (sD1 sBound sElem sCond1 sStep1 sBase1 : VecNatSummary) : VecNatSummary :=
  let sArg1 : VecNatSummary := ⟨4, 0, [], [], 0, 1⟩
  let sArg2 := vnShiftCap sElem
  let sAtCond1 := vnAtExt12Cap sCond1 sArg1 sArg2
  let sAtBase1 := vnAtExt12Cap sBase1 sArg1 sArg2
  let sAtStep1 := vnAtExt12Cap sStep1 sArg1 sArg2
  let sBr1_1 := vnGive12Cap vnConst1 (vnGive12Cap sAtBase1 ⟨4, 0, [], [], 0, 1⟩)
  let sBr2_1 := vnGive12Cap vnConst1 (vnGive12Cap sAtStep1 (vnGive12Cap ⟨4, 0, [], [], 0, 1⟩ ⟨4, 0, [], [], 0, 1⟩))
  let sBody1 := vnCond12Cap sAtCond1 sBr1_1 sBr2_1
  let sLoopInv := vnAddCap sElem (vnAddCap (vnPbdMulCap sBound sElem) vnConst1)
  vnLoop12Cap sBound (vnGive12Cap sD1 vnConst1) sLoopInv sBody1

private def vnRecDownLoop2Cap (sBound sElem sStep2 sBase2 : VecNatSummary) : VecNatSummary :=
  let sArg2 := vnShiftCap sElem
  let sAtBase2 := vnAtExt2Cap sBase2 sArg2
  let sAtStep2 := vnAtExt2Cap sStep2 sArg2
  let sBr1_2 := vnAddCap vnConst2 (vnAddCap sAtBase2 (vnSelf1Summary 0))
  let sBr2_2 := vnAddCap vnConst1 (vnAddCap sAtStep2 (vnAddCap (vnSelf1Summary 0) (vnSelf1Summary 0)))
  let sLoopInv := vnAddCap sElem (vnAddCap (vnPbdMulCap sBound sElem) vnConst1)
  vnPbdOfOverCap (vnMaxCap sBr1_2 sBr2_2) sLoopInv

private def vnRecDown12Cap (sD1 sBound sElem sInv sCond1 sStep1 sStep2 sBase1 sBase2 sUp1 sUp2 : VecNatSummary) :
    VecNatSummary :=
  let sLoop1 := vnRecDownLoop1Cap sD1 sBound sElem sCond1 sStep1 sBase1
  let sLoop2 := vnRecDownLoop2Cap sBound sElem sStep2 sBase2
  let sElemD := vnSubstSelfCap sElem
  let sInvD := vnSubstSelfCap sInv
  let sUpU1 := vnPolyLe12Cap sUp1 vnUnderHolding1Cap (vnConsExtEntries (vnSelf1Summary 0) sUp1.width)
  let sUpU2 := vnSubstCap sUp2 (vnConsExtEntries (vnSelf1Summary 0) sUp2.width)
  let sPairA1 := vnGive12Cap ⟨4, 0, [], [], 0, 1⟩ ⟨4, 0, [], [], 0, 1⟩
  let sPairA2 := vnAddCap (vnShiftCap sElemD) (vnShiftCap sInvD)
  let sFeedA1 := vnAtExt12Cap sUpU1 sPairA1 sPairA2
  let sFeedA2 := vnAtExt2Cap sUpU2 sPairA2
  let sStepM1 := vnAtExt12Cap sFeedA1 ⟨3, 0, [], [], 0, 1⟩ (vnSelf1Summary 0)
  let sStepM2 := vnAtExt2Cap sFeedA2 (vnSelf1Summary 0)
  let sAsc1 := vnFoldlOfLength12Cap (vnProj12Cap vnHolding1Cap) sLoop2 sBound
    (vnProj12Cap vnHolding1Cap) sInvD sStepM1 sStepM2 sInvD
  vnAddCap (vnAddCap (vnGive12Cap vnConst1 sLoop1) (vnSubstSelfCap sAsc1)) vnConst1

private theorem vn_recDown_eq (d : (BinaryTree × Pol) × Pol) (bound elem inv : Pol)
    (cond step base up : (BinaryTree × Pol) × Pol) :
    QL.Named.Library.Poly.QL.Poly.recDown.xdata d bound elem inv cond step base up =
    (let lp := QL.Named.Library.Poly.QL.Poly.loop.xdata bound
        (QL.Named.Library.Poly.QL.Poly.mk.xdata d QL.Named.Library.Poly.QL.Poly.nil.xdata)
        (QL.Named.Library.Poly.QL.Small.prod.xdata elem
          (QL.Named.Library.Poly.QL.Small.list.xdata elem bound))
        (QL.Named.Library.Poly.QL.Poly.ite'.xdata
          (QL.Named.Library.Poly.QL.Poly.atExt.xdata cond
            (QL.Named.Library.Poly.QL.Poly.resize_small.xdata
              (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
              (QL.Named.Library.Poly.QL.Small.weaken.xdata elem)))
          (QL.Named.Library.Poly.QL.Poly.inr.xdata
            (QL.Named.Library.Poly.QL.Poly.mk.xdata
              (QL.Named.Library.Poly.QL.Poly.atExt.xdata base
                (QL.Named.Library.Poly.QL.Poly.resize_small.xdata
                  (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
                  (QL.Named.Library.Poly.QL.Small.weaken.xdata elem)))
              (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)))
          (QL.Named.Library.Poly.QL.Poly.inl.xdata
            (QL.Named.Library.Poly.QL.Poly.mk.xdata
              (QL.Named.Library.Poly.QL.Poly.atExt.xdata step
                (QL.Named.Library.Poly.QL.Poly.resize_small.xdata
                  (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
                  (QL.Named.Library.Poly.QL.Small.weaken.xdata elem)))
              (QL.Named.Library.Poly.QL.Poly.cons.xdata
                (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
                (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)))))
      let down := QL.Named.Library.Poly.QL.Ctx.Le.holding.xdata
      let held := QL.Named.Library.Poly.QL.PolyT.held.xdata lp
      let asc := QL.Named.Library.Poly.QL.Poly.foldl_of_length.xdata
        (QL.Named.Library.Poly.QL.Poly.snd.xdata held) bound
        (QL.Named.Library.Poly.QL.Poly.resize_small.xdata
          (QL.Named.Library.Poly.QL.Poly.fst.xdata held)
          (QL.Named.Library.Poly.QL.Small.le.xdata inv down))
        (QL.Named.Library.Poly.QL.Poly.atExt.xdata
          (QL.Named.Library.Poly.QL.Poly.atExt.xdata
            (QL.Named.Library.Poly.QL.Poly.le.xdata up (QL.Named.Library.Poly.QL.Ctx.Le.under.xdata down))
            (QL.Named.Library.Poly.QL.Poly.mk.xdata
              (QL.Named.Library.Poly.QL.Poly.resize_small.xdata
                (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
                (QL.Named.Library.Poly.QL.Small.weaken.xdata (QL.Named.Library.Poly.QL.Small.le.xdata elem down)))
              (QL.Named.Library.Poly.QL.Poly.resize_small.xdata
                (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
                (QL.Named.Library.Poly.QL.Small.weaken.xdata (QL.Named.Library.Poly.QL.Small.le.xdata inv down)))))
          QL.Named.Library.Poly.QL.Poly.var.xdata)
        (QL.Named.Library.Poly.QL.Small.le.xdata inv down)
      QL.Named.Library.Poly.QL.Poly.le.xdata asc (QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata lp)) := rfl

private theorem vnPair2_poly_le_under {x : (BinaryTree × Pol) × Pol} {s1 s2 : VecNatSummary}
    (hx : VecNatPolPair2Le x s1 s2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.le.xdata x
      (QL.Named.Library.Poly.QL.Ctx.Le.under.xdata QL.Named.Library.Poly.QL.Ctx.Le.holding.xdata))
      (vnPolyLe12Cap s1 vnUnderHolding1Cap (vnConsExtEntries (vnSelf1Summary 0) s1.width))
      (vnSubstCap s2 (vnConsExtEntries (vnSelf1Summary 0) s2.width)) :=
  ⟨vnpol_poly_le_12 hx.p12 vnpol_under_holding_12 (vnsubst_under_holding s1.width)
    (by simp [vnConsExtEntries, vnExtReflEntries, vnSelfEntries_length, fastMax_eq_max]; omega),
   vnpol_poly_le_2 hx.p2 (vnsubst_under_holding s2.width)
    (by simp [vnConsExtEntries, vnExtReflEntries, vnSelfEntries_length, fastMax_eq_max]; omega)⟩

private theorem vn_foldl_of_length_2_eq (xs : (BinaryTree × Pol) × Pol) (len : Pol)
    (init step : (BinaryTree × Pol) × Pol) (inv : Pol) :
    (QL.Named.Library.Poly.QL.Poly.foldl_of_length.xdata xs len init step inv).2 = inv := rfl

private theorem vnPair2_ite' {c a b : (BinaryTree × Pol) × Pol} {sC sA1 sA2 sB1 sB2 : VecNatSummary}
    (hc : VecNatPolLe c.1.2 sC) (ha : VecNatPolPair2Le a sA1 sA2) (hb : VecNatPolPair2Le b sB1 sB2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.ite'.xdata c a b)
      (vnCond12Cap sC sA1 sB1) (vnMaxCap sA2 sB2) :=
  vnPair2_cond hc ha hb

private def vnRecDownAsc12Cap (sLoop1 sLoop2 sBound sElem sInv sUp1 sUp2 : VecNatSummary) :
    VecNatSummary :=
  let sElemD := vnSubstSelfCap sElem
  let sInvD := vnSubstSelfCap sInv
  let sUpU1 := vnPolyLe12Cap sUp1 vnUnderHolding1Cap (vnConsExtEntries (vnSelf1Summary 0) sUp1.width)
  let sUpU2 := vnSubstCap sUp2 (vnConsExtEntries (vnSelf1Summary 0) sUp2.width)
  let sPairA1 := vnGive12Cap ⟨4, 0, [], [], 0, 1⟩ ⟨4, 0, [], [], 0, 1⟩
  let sPairA2 := vnAddCap (vnShiftCap sElemD) (vnShiftCap sInvD)
  let sFeedA1 := vnAtExt12Cap sUpU1 sPairA1 sPairA2
  let sFeedA2 := vnAtExt2Cap sUpU2 sPairA2
  let sStepM1 := vnAtExt12Cap sFeedA1 ⟨3, 0, [], [], 0, 1⟩ (vnSelf1Summary 0)
  let sStepM2 := vnAtExt2Cap sFeedA2 (vnSelf1Summary 0)
  let sAsc1 := vnFoldlOfLength12Cap (vnProj12Cap vnHolding1Cap) sLoop2 sBound
    (vnProj12Cap vnHolding1Cap) sInvD sStepM1 sStepM2 sInvD
  vnAddCap (vnAddCap (vnGive12Cap vnConst1 sLoop1) (vnSubstSelfCap sAsc1)) vnConst1

private theorem vnPair2_recDown_loop
    {d cond step base : (BinaryTree × Pol) × Pol}
    {bound elem : Pol}
    {sD1 sD2 sBound sElem sCond1 sCond2 sStep1 sStep2 sBase1 sBase2 : VecNatSummary}
    (hd : VecNatPolPair2Le d sD1 sD2) (hbound : VecNatPolLe bound sBound)
    (helem : VecNatPolLe elem sElem)
    (hcond : VecNatPolPair2Le cond sCond1 sCond2) (hstep : VecNatPolPair2Le step sStep1 sStep2)
    (hbase : VecNatPolPair2Le base sBase1 sBase2) :
    VecNatPolPair2Le
      (QL.Named.Library.Poly.QL.Poly.loop.xdata bound
        (QL.Named.Library.Poly.QL.Poly.mk.xdata d QL.Named.Library.Poly.QL.Poly.nil.xdata)
        (QL.Named.Library.Poly.QL.Small.prod.xdata elem
          (QL.Named.Library.Poly.QL.Small.list.xdata elem bound))
        (QL.Named.Library.Poly.QL.Poly.ite'.xdata
          (QL.Named.Library.Poly.QL.Poly.atExt.xdata cond
            (QL.Named.Library.Poly.QL.Poly.resize_small.xdata
              (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
              (QL.Named.Library.Poly.QL.Small.weaken.xdata elem)))
          (QL.Named.Library.Poly.QL.Poly.inr.xdata
            (QL.Named.Library.Poly.QL.Poly.mk.xdata
              (QL.Named.Library.Poly.QL.Poly.atExt.xdata base
                (QL.Named.Library.Poly.QL.Poly.resize_small.xdata
                  (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
                  (QL.Named.Library.Poly.QL.Small.weaken.xdata elem)))
              (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)))
          (QL.Named.Library.Poly.QL.Poly.inl.xdata
            (QL.Named.Library.Poly.QL.Poly.mk.xdata
              (QL.Named.Library.Poly.QL.Poly.atExt.xdata step
                (QL.Named.Library.Poly.QL.Poly.resize_small.xdata
                  (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
                  (QL.Named.Library.Poly.QL.Small.weaken.xdata elem)))
              (QL.Named.Library.Poly.QL.Poly.cons.xdata
                (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
                (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata))))))
      (vnRecDownLoop1Cap sD1 sBound sElem sCond1 sStep1 sBase1)
      (vnRecDownLoop2Cap sBound sElem sStep2 sBase2) := by
  have harg : VecNatPolPair2Le
      (QL.Named.Library.Poly.QL.Poly.resize_small.xdata
        (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
        (QL.Named.Library.Poly.QL.Small.weaken.xdata elem))
      ⟨4, 0, [], [], 0, 1⟩ (vnShiftCap sElem) :=
    ⟨vnpol_fst_var.p12, helem.of_shift⟩
  have hat_cond := vnPair2_atExt hcond harg
  have hat_base := vnPair2_atExt hbase harg
  have hat_step := vnPair2_atExt hstep harg
  have hbr1 := vnPair2_inr (vnPair2_mk hat_base vnpol_snd_var)
  have hbr2 := vnPair2_inl (vnPair2_mk hat_step (vnPair2_cons vnpol_fst_var vnpol_snd_var))
  have hbody := vnPair2_ite' hat_cond.p12 hbr1 hbr2
  have hloopInv : VecNatPolLe
      (QL.Named.Library.Poly.QL.Small.prod.xdata elem
        (QL.Named.Library.Poly.QL.Small.list.xdata elem bound))
      (vnAddCap sElem (vnAddCap (vnPbdMulCap sBound sElem) vnConst1)) :=
    helem.of_add ((VecNatPolLe.of_pbd_mul hbound helem).of_add vnpol_const1)
  exact vnPair2_loop hbound (vnPair2_mk hd vnpol_nil) hloopInv hbody

private theorem vnPair2_recDown_asc
    {lp up : (BinaryTree × Pol) × Pol}
    {bound elem inv : Pol}
    {sLoop1 sLoop2 sBound sElem sInv sUp1 sUp2 : VecNatSummary}
    (hloop : VecNatPolPair2Le lp sLoop1 sLoop2)
    (hbound : VecNatPolLe bound sBound) (helem : VecNatPolLe elem sElem)
    (hinv : VecNatPolLe inv sInv) (hup : VecNatPolPair2Le up sUp1 sUp2) :
    let down := QL.Named.Library.Poly.QL.Ctx.Le.holding.xdata
    let held := QL.Named.Library.Poly.QL.PolyT.held.xdata lp
    let asc := QL.Named.Library.Poly.QL.Poly.foldl_of_length.xdata
      (QL.Named.Library.Poly.QL.Poly.snd.xdata held) bound
      (QL.Named.Library.Poly.QL.Poly.resize_small.xdata
        (QL.Named.Library.Poly.QL.Poly.fst.xdata held)
        (QL.Named.Library.Poly.QL.Small.le.xdata inv down))
      (QL.Named.Library.Poly.QL.Poly.atExt.xdata
        (QL.Named.Library.Poly.QL.Poly.atExt.xdata
          (QL.Named.Library.Poly.QL.Poly.le.xdata up (QL.Named.Library.Poly.QL.Ctx.Le.under.xdata down))
          (QL.Named.Library.Poly.QL.Poly.mk.xdata
            (QL.Named.Library.Poly.QL.Poly.resize_small.xdata
              (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
              (QL.Named.Library.Poly.QL.Small.weaken.xdata (QL.Named.Library.Poly.QL.Small.le.xdata elem down)))
            (QL.Named.Library.Poly.QL.Poly.resize_small.xdata
              (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
              (QL.Named.Library.Poly.QL.Small.weaken.xdata (QL.Named.Library.Poly.QL.Small.le.xdata inv down)))))
        QL.Named.Library.Poly.QL.Poly.var.xdata)
      (QL.Named.Library.Poly.QL.Small.le.xdata inv down)
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.le.xdata asc (QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata lp))
      (vnRecDownAsc12Cap sLoop1 sLoop2 sBound sElem sInv sUp1 sUp2)
      (vnSubstSelfCap (vnSubstSelfCap sInv)) := by
  intro down held asc
  have hheld : VecNatPolPair2Le held vnHolding1Cap sLoop2 := ⟨vnpol_holding_12, hloop.p2⟩
  have helemD : VecNatPolLe (QL.Named.Library.Poly.QL.Small.le.xdata elem down) (vnSubstSelfCap sElem) :=
    helem.of_subst_self
  have hinvD : VecNatPolLe (QL.Named.Library.Poly.QL.Small.le.xdata inv down) (vnSubstSelfCap sInv) :=
    hinv.of_subst_self
  have hupU := vnPair2_poly_le_under hup
  have hpairA := vnPair2_mk
    (a := QL.Named.Library.Poly.QL.Poly.resize_small.xdata
      (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
      (QL.Named.Library.Poly.QL.Small.weaken.xdata (QL.Named.Library.Poly.QL.Small.le.xdata elem down)))
    (b := QL.Named.Library.Poly.QL.Poly.resize_small.xdata
      (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
      (QL.Named.Library.Poly.QL.Small.weaken.xdata (QL.Named.Library.Poly.QL.Small.le.xdata inv down)))
    ⟨vnpol_snd_var.p12, helemD.of_shift⟩
    ⟨vnpol_fst_var.p12, hinvD.of_shift⟩
  have hfeedA := vnPair2_atExt hupU hpairA
  have hstepM := vnPair2_atExt hfeedA ⟨vnpol_var_12, vnpol_var_2⟩
  have hasc1 : VecNatPolLe asc.1.2
      (vnFoldlOfLength12Cap (vnProj12Cap vnHolding1Cap) sLoop2 sBound
        (vnProj12Cap vnHolding1Cap) (vnSubstSelfCap sInv) _ _ (vnSubstSelfCap sInv)) :=
    vnpol_foldl_of_length_12 (vnPair2_snd hheld) hbound
      ⟨(vnPair2_fst hheld).p12, hinvD⟩ hstepM hinvD
  have hasc2 : VecNatPolLe asc.2 (vnSubstSelfCap sInv) := by
    dsimp only [asc]; rw [vn_foldl_of_length_2_eq]; exact hinvD
  have hhold12 : VecNatPolLe (QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata lp).1.2
      (vnGive12Cap vnConst1 sLoop1) :=
    (vnpol_const1.of_add hloop.p12).of_add vnpol_const3
  exact ⟨vnpol_poly_le_self_12 hasc1 hhold12 rfl, vnpol_poly_le_self_2 hasc2 rfl⟩

private theorem vnPair2_recDown
    {d cond step base up : (BinaryTree × Pol) × Pol}
    {bound elem inv : Pol}
    {sD1 sD2 sBound sElem sInv sCond1 sCond2 sStep1 sStep2 sBase1 sBase2 sUp1 sUp2 : VecNatSummary}
    (hd : VecNatPolPair2Le d sD1 sD2) (hbound : VecNatPolLe bound sBound)
    (helem : VecNatPolLe elem sElem) (hinv : VecNatPolLe inv sInv)
    (hcond : VecNatPolPair2Le cond sCond1 sCond2) (hstep : VecNatPolPair2Le step sStep1 sStep2)
    (hbase : VecNatPolPair2Le base sBase1 sBase2) (hup : VecNatPolPair2Le up sUp1 sUp2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.recDown.xdata d bound elem inv cond step base up)
      (vnRecDownAsc12Cap
        (vnRecDownLoop1Cap sD1 sBound sElem sCond1 sStep1 sBase1)
        (vnRecDownLoop2Cap sBound sElem sStep2 sBase2)
        sBound sElem sInv sUp1 sUp2)
      (vnSubstSelfCap (vnSubstSelfCap sInv)) := by
  rw [vn_recDown_eq]
  exact vnPair2_recDown_asc (vnPair2_recDown_loop hd hbound helem hcond hstep hbase) hbound helem hinv hup

private def vnUnPowUp1Cap (C : ℕ) : VecNatSummary :=
  let sS12_1 : VecNatSummary := ⟨4, 0, [], [], 0, 1⟩
  let sS12_2 := vnShiftCap (vnSmallUnPowCap C)
  let sEven1 := vnUnMul12Cap sS12_1 sS12_2 sS12_1 sS12_2
  let sEven2 := vnUnMul2Cap sS12_2 sS12_2
  let sWk1 := vnWeaken12Cap ⟨3, 0, [], [], 0, 1⟩
  let sWk2 := vnShiftCap (vnSelf1Summary 0)
  let sOdd1 := vnUnMul12Cap sEven1 sEven2 sWk1 sWk2
  vnCond12Cap ⟨8, 0, [], [], 0, 1⟩ sOdd1 sEven1

private def vnUnPowUp2Cap (C : ℕ) : VecNatSummary :=
  let sS12_2 := vnShiftCap (vnSmallUnPowCap C)
  let sEven2 := vnUnMul2Cap sS12_2 sS12_2
  let sWk2 := vnShiftCap (vnSelf1Summary 0)
  let sOdd2 := vnUnMul2Cap sEven2 sWk2
  vnMaxCap sOdd2 sEven2

def vnUnPowXCore12Cap (C : ℕ) : VecNatSummary :=
  let sD2 := vnConstNat2Cap C
  vnRecDownAsc12Cap
    (vnRecDownLoop1Cap vnConst1 sD2 (vnPbdMulCap vnConst2 sD2)
      ⟨5, 0, [], [], 0, 1⟩ ⟨4, 0, [], [], 0, 1⟩ (vnWeaken12Cap vnConst1))
    (vnRecDownLoop2Cap sD2 (vnPbdMulCap vnConst2 sD2)
      ⟨0, 2, [1], [], 1, 1⟩ (vnShiftCap vnConst3))
    sD2 (vnPbdMulCap vnConst2 sD2) (vnSmallUnPowCap C)
    (vnUnPowUp1Cap C) (vnUnPowUp2Cap C)

def vnUnPowXCore2Cap (C : ℕ) : VecNatSummary :=
  vnSubstSelfCap (vnSubstSelfCap (vnSmallUnPowCap C))

theorem vnPair2_un_pow_xcore (c : ℕ) {C : ℕ} (hc : c ≤ C) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata c)
      (vnUnPowXCore12Cap C) (vnUnPowXCore2Cap C) := by
  have hhalf1 : (c - 1) / 2 ≤ C := le_trans (Nat.div_le_self _ _) (le_trans (Nat.sub_le _ _) hc)
  have hhalf2 : c / 2 ≤ C := le_trans (Nat.div_le_self _ _) hc
  have hd := vnPair2_const_nat hc
  have hinv := vnpol_small_un_pow hc
  have hinv1 := vnpol_small_un_pow hhalf1
  have hinv2 := vnpol_small_un_pow hhalf2
  have hs1 : VecNatPolPair2Le
      (QL.Named.Library.Poly.QL.Poly.resize_small.xdata
        (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
        (QL.Named.Library.Poly.QL.Small.weaken.xdata
          (vn_poly_small_un_pow_xdata QL.Named.Library.Poly.QL.PolyT.given.xdata.2 ((c - 1) / 2))))
      ⟨4, 0, [], [], 0, 1⟩ (vnShiftCap (vnSmallUnPowCap C)) :=
    ⟨vnpol_snd_var.p12, hinv1.of_shift⟩
  have hs2 : VecNatPolPair2Le
      (QL.Named.Library.Poly.QL.Poly.resize_small.xdata
        (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
        (QL.Named.Library.Poly.QL.Small.weaken.xdata
          (vn_poly_small_un_pow_xdata QL.Named.Library.Poly.QL.PolyT.given.xdata.2 (c / 2))))
      ⟨4, 0, [], [], 0, 1⟩ (vnShiftCap (vnSmallUnPowCap C)) :=
    ⟨vnpol_snd_var.p12, hinv2.of_shift⟩
  have heven := vnPair2_un_mul hs2 hs2
  have hodd1 := vnPair2_un_mul hs1 hs1
  have hwk_var := vnPair2_weaken ⟨vnpol_var_12, vnpol_var_2⟩
  have hodd := vnPair2_un_mul hodd1 hwk_var
  have hup : VecNatPolPair2Le _ (vnUnPowUp1Cap C) (vnUnPowUp2Cap C) :=
    vnPair2_cond vnpol_mod_two_fst_var.p12 hodd heven
  have helem : VecNatPolLe (QL.Named.Library.Poly.QL.Small.nat_le.xdata
      (QL.Named.Library.Poly.QL.Poly.const.xdata c)) (vnPbdMulCap vnConst2 (vnConstNat2Cap C)) :=
    VecNatPolLe.of_pbd_mul vnpol_const2 hd.p2
  have hbase := vnPair2_weaken vnpol_const_un1
  exact vnPair2_recDown hd hd.p2 helem hinv vnpol_nat_eq_zero_var vnpol_half_var hbase hup

def vnUnPow12Cap (sA1 sA2 : VecNatSummary) (C : ℕ) : VecNatSummary :=
  let sX1 := vnUnPowXCore12Cap C
  vnPolyLe12Cap sX1 (vnGive12Cap vnConst1 sA1) (vnGive1Entries sA2 sX1.width)

def vnUnPow2Cap (sA2 : VecNatSummary) (C : ℕ) : VecNatSummary :=
  let sX2 := vnUnPowXCore2Cap C
  vnSubstCap sX2 (vnGive1Entries sA2 sX2.width)

theorem vnPair2_un_pow {a : (BinaryTree × Pol) × Pol} {sA1 sA2 : VecNatSummary}
    (ha : VecNatPolPair2Le a sA1 sA2) {c C : ℕ} (hc : c ≤ C) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_pow.xdata a c)
      (vnUnPow12Cap sA1 sA2 C) (vnUnPow2Cap sA2 C) := by
  have hx := vnPair2_un_pow_xcore c hc
  have hc1 := vnpol_give_12 vnpol_bare_12 ha.p12
  exact ⟨vnpol_poly_le_12 hx.p12 hc1 (vnsubst_give1 ha.p2 _) (by simp),
         vnpol_poly_le_2 hx.p2 (vnsubst_give1 ha.p2 _) (by simp)⟩

end VnUnPow

/-! ### Exact-`Nat` `Ctx.Unary.of_sz` & `unary_dgsPars` (Zero `LogSummary`!) -/

private theorem vnpol_of_sz_resize_bd :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.succ_mul.xdata
      QL.Named.Library.Poly.QL.PBd.sz.xdata (QL.Named.Library.Poly.QL.PBd.two_pow.xdata 1))
      ⟨1, 1, [], [1], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_monomial_base_bd :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.add.xdata
      (QL.Named.Library.Poly.QL.PBd.mul.xdata (QL.Named.Library.Poly.QL.PBd.const.xdata 2)
        (QL.Named.Library.Poly.QL.PBd.lg.xdata QL.Named.Library.Poly.QL.PBd.sz.xdata))
      (QL.Named.Library.Poly.QL.PBd.const.xdata 1))
      ⟨3, 1, [], [1], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

def vnUnaryOfSz12Cap (sd12 s : VecNatSummary) : VecNatSummary :=
  let K := Nat.add s.bits (Nat.mul 3 s.tiers)
  let D := s.maxDeg
  let sBase12 := vnToPoly12Cap sd12 ⟨1, 1, [], [1], 1, 1⟩
  let sBase2 : VecNatSummary := ⟨3, 1, [], [1], 1, 1⟩
  let sSucc12 := vnNatSucc12Cap sBase12 sBase2
  let sSucc2 := vnNatSucc2Cap sBase2
  let sPow1_12 := vnNatPow12Cap vnConst1 ⟨3, 0, [], [], 0, 1⟩ (vnUnConst12Cap K) (vnUnConst2Cap K)
  let sPow1_2 := vnNatPow2Cap ⟨3, 0, [], [], 0, 1⟩ (vnUnConst2Cap K)
  let sPow2_12 := vnNatPow12Cap sSucc12 sSucc2 (vnUnConst12Cap D) (vnUnConst2Cap D)
  let sPow2_2 := vnNatPow2Cap sSucc2 (vnUnConst2Cap D)
  let sMul12 := vnNatMul12Cap sPow1_12 sPow1_2 sPow2_12 sPow2_2
  let sMul2 := vnNatMul2Cap sPow1_2 sPow2_2
  vnOfBd12Cap sMul12 sMul2 (vnPBdMonomialCap vnSzSummary K D)

def vnUnaryOfSz2Cap (s : VecNatSummary) : VecNatSummary :=
  let K := Nat.add s.bits (Nat.mul 3 s.tiers)
  let D := s.maxDeg
  let sSucc2 := vnNatSucc2Cap ⟨3, 1, [], [1], 1, 1⟩
  let sPow1_2 := vnNatPow2Cap ⟨3, 0, [], [], 0, 1⟩ (vnUnConst2Cap K)
  let sPow2_2 := vnNatPow2Cap sSucc2 (vnUnConst2Cap D)
  let sMul2 := vnNatMul2Cap sPow1_2 sPow2_2
  vnOfBd2Cap sMul2 (vnPBdMonomialCap vnSzSummary K D)

theorem vnPair2_unary_of_sz (d0 : (BinaryTree × Pol) × Pol) (p : Pol)
    {sd12 s : VecNatSummary} (hd : VecNatPolLe d0.1.2 sd12) (hp : VecNatPolLe p s) :
    VecNatPolPair2Le (QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata d0 p)
      (vnUnaryOfSz12Cap sd12 s) (vnUnaryOfSz2Cap s) := by
  have hk : (QL.Named.Library.Poly.QL.PBd.exists_lt.xdata p).1 ≤ Nat.add s.bits (Nat.mul 3 s.tiers) := by
    simp only [Nat.add_eq, Nat.mul_eq]; exact hp.flat_bits_le
  have hd1 : (QL.Named.Library.Poly.QL.PBd.exists_lt.xdata p).2 ≤ s.maxDeg := hp.flat_deg_le
  let base := QL.Named.Library.Poly.QL.Poly.resize.xdata
    (QL.Named.Library.Poly.QL.PolyU.toPoly.xdata
      (QL.Named.Library.Poly.QL.Poly.resize.xdata d0
        (QL.Named.Library.Poly.QL.PBd.succ_mul.xdata QL.Named.Library.Poly.QL.PBd.sz.xdata
          (QL.Named.Library.Poly.QL.PBd.two_pow.xdata 1))))
    (QL.Named.Library.Poly.QL.PBd.add.xdata
      (QL.Named.Library.Poly.QL.PBd.mul.xdata (QL.Named.Library.Poly.QL.PBd.const.xdata 2)
        (QL.Named.Library.Poly.QL.PBd.lg.xdata QL.Named.Library.Poly.QL.PBd.sz.xdata))
      (QL.Named.Library.Poly.QL.PBd.const.xdata 1))
  have hBase12 : VecNatPolLe base.1.2 (vnToPoly12Cap sd12 ⟨1, 1, [], [1], 1, 1⟩) :=
    (vnPair2_toPoly (a := QL.Named.Library.Poly.QL.Poly.resize.xdata d0
      (QL.Named.Library.Poly.QL.PBd.succ_mul.xdata QL.Named.Library.Poly.QL.PBd.sz.xdata
        (QL.Named.Library.Poly.QL.PBd.two_pow.xdata 1))) hd vnpol_of_sz_resize_bd).p12
  have hBase2 : VecNatPolLe base.2 ⟨3, 1, [], [1], 1, 1⟩ := vnpol_monomial_base_bd
  have hSucc := vnPair2_nat_succ hBase12 hBase2
  have hUnK := vnPair2_un_const _ hk
  have hUnD := vnPair2_un_const _ hd1
  have hPow1 := vnPair2_nat_pow vnpol_poly_const2_12 vnpol_poly_const2_2 hUnK.p12 hUnK.p2
  have hPow2 := vnPair2_nat_pow hSucc.p12 hSucc.p2 hUnD.p12 hUnD.p2
  have hMul := vnPair2_nat_mul hPow1.p12 hPow1.p2 hPow2.p12 hPow2.p2
  have hMon := VecNatPolLe.of_pbd_monomial VecNatPolLe.of_pbd_sz hk hd1
  exact vnPair2_of_bd hMul.p12 hMul.p2 hMon

private theorem vnpol_dgs_budget_12 :
    VecNatPolLe dgs_polyU_budget_xdata.1.2 ⟨22862736, 2, [1, 24], [0, 24], 256, 3⟩ := by
  prove_closed_vn_pol

private theorem vnpol_dgs_budget_2 :
    VecNatPolLe dgs_polyU_budget_xdata.2 ⟨2, 2, [1], [], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_dgs_pars_size_12 :
    VecNatPolLe (QL.Named.Library.Poly.QL.Poly.fst.xdata
      (QL.Named.Library.Poly.QL.Poly.snd.xdata
        (QL.Named.Library.Poly.QL.Poly.snd.xdata dgs_poly_dgsPars_xdata))).1.2 ⟨4, 0, [], [], 0, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_dgs_pars_size_2 :
    VecNatPolLe (QL.Named.Library.Poly.QL.Poly.fst.xdata
      (QL.Named.Library.Poly.QL.Poly.snd.xdata
        (QL.Named.Library.Poly.QL.Poly.snd.xdata dgs_poly_dgsPars_xdata))).2 ⟨3, 2, [], [0, 1], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_dgs_b1 :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.add.xdata
      QL.Named.Library.Poly.QL.PBd.one_of_two.xdata (QL.Named.Library.Poly.QL.PBd.const.xdata 1))
      ⟨2, 2, [1], [], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_dgs_b2 :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.add.xdata
      QL.Named.Library.Poly.QL.PBd.two_of_two.xdata (QL.Named.Library.Poly.QL.PBd.const.xdata 1))
      ⟨2, 2, [], [0, 1], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

def vnUnaryDgsPars12Cap (s : VecNatSummary) : VecNatSummary :=
  let K := Nat.add s.bits (Nat.mul 3 s.tiers)
  let D := s.maxDeg
  let sOfBdC12 (N : ℕ) := vnOfBd12Cap vnConst1 (vnConstNat2Cap N) ⟨Nat.add (fastSizeWide (Nat.add N 1)) 4, 0, [], [], 0, 1⟩
  let sOfBdC2 (N : ℕ) := vnOfBd2Cap (vnConstNat2Cap N) ⟨Nat.add (fastSizeWide (Nat.add N 1)) 4, 0, [], [], 0, 1⟩
  let sBdg12 := vnToPoly12Cap ⟨22862736, 2, [1, 24], [0, 24], 256, 3⟩ ⟨2, 2, [1], [], 1, 1⟩
  let sBdg2 := vnToPoly2Cap ⟨2, 2, [1], [], 1, 1⟩
  let sBdgS12 := vnNatSucc12Cap sBdg12 sBdg2
  let sBdgS2 := vnNatSucc2Cap sBdg2
  let sSz12 := vnToPoly12Cap ⟨4, 0, [], [], 0, 1⟩ ⟨3, 2, [], [0, 1], 1, 1⟩
  let sSz2 := vnToPoly2Cap ⟨3, 2, [], [0, 1], 1, 1⟩
  let sSzS12 := vnNatSucc12Cap sSz12 sSz2
  let sSzS2 := vnNatSucc2Cap sSz2
  let sP1_12 := vnNatPow12Cap vnConst1 ⟨3, 0, [], [], 0, 1⟩ (sOfBdC12 K) (sOfBdC2 K)
  let sP1_2 := vnNatPow2Cap ⟨3, 0, [], [], 0, 1⟩ (sOfBdC2 K)
  let sP2_12 := vnNatPow12Cap sBdgS12 sBdgS2 (sOfBdC12 D) (sOfBdC2 D)
  let sP2_2 := vnNatPow2Cap sBdgS2 (sOfBdC2 D)
  let sP3_12 := vnNatPow12Cap sSzS12 sSzS2 (sOfBdC12 D) (sOfBdC2 D)
  let sP3_2 := vnNatPow2Cap sSzS2 (sOfBdC2 D)
  let sM23_12 := vnNatMul12Cap sP2_12 sP2_2 sP3_12 sP3_2
  let sM23_2 := vnNatMul2Cap sP2_2 sP3_2
  let sM123_12 := vnNatMul12Cap sP1_12 sP1_2 sM23_12 sM23_2
  let sM123_2 := vnNatMul2Cap sP1_2 sM23_2
  let sBd := vnPbdMulCap (vnMaxCap (vnPowerCap vnConst2 K) ⟨1, 0, [], [], 0, 1⟩)
    (vnPbdMulCap (vnMaxCap (vnPowerCap ⟨2, 2, [1], [], 1, 1⟩ D) ⟨1, 0, [], [], 0, 1⟩)
                 (vnMaxCap (vnPowerCap ⟨2, 2, [], [0, 1], 1, 1⟩ D) ⟨1, 0, [], [], 0, 1⟩))
  vnOfBd12Cap sM123_12 sM123_2 sBd

def vnUnaryDgsPars2Cap (s : VecNatSummary) : VecNatSummary :=
  let K := Nat.add s.bits (Nat.mul 3 s.tiers)
  let D := s.maxDeg
  let sOfBdC2 (N : ℕ) := vnOfBd2Cap (vnConstNat2Cap N) ⟨Nat.add (fastSizeWide (Nat.add N 1)) 4, 0, [], [], 0, 1⟩
  let sBdgS2 := vnNatSucc2Cap (vnToPoly2Cap ⟨2, 2, [1], [], 1, 1⟩)
  let sSzS2 := vnNatSucc2Cap (vnToPoly2Cap ⟨3, 2, [], [0, 1], 1, 1⟩)
  let sP1_2 := vnNatPow2Cap ⟨3, 0, [], [], 0, 1⟩ (sOfBdC2 K)
  let sP2_2 := vnNatPow2Cap sBdgS2 (sOfBdC2 D)
  let sP3_2 := vnNatPow2Cap sSzS2 (sOfBdC2 D)
  let sM23_2 := vnNatMul2Cap sP2_2 sP3_2
  let sM123_2 := vnNatMul2Cap sP1_2 sM23_2
  let sBd := vnPbdMulCap (vnMaxCap (vnPowerCap vnConst2 K) ⟨1, 0, [], [], 0, 1⟩)
    (vnPbdMulCap (vnMaxCap (vnPowerCap ⟨2, 2, [1], [], 1, 1⟩ D) ⟨1, 0, [], [], 0, 1⟩)
                 (vnMaxCap (vnPowerCap ⟨2, 2, [], [0, 1], 1, 1⟩ D) ⟨1, 0, [], [], 0, 1⟩))
  vnOfBd2Cap sM123_2 sBd

theorem vnPair2_unary_dgsPars (p : Pol) {s : VecNatSummary} (hp : VecNatPolLe p s) :
    VecNatPolPair2Le (unary_dgsPars_xdata p)
      (vnUnaryDgsPars12Cap s) (vnUnaryDgsPars2Cap s) := by
  have hk : (QL.Named.Library.Poly.QL.PBd.exists_two.xdata p).1 ≤ Nat.add s.bits (Nat.mul 3 s.tiers) := by
    simp only [Nat.add_eq, Nat.mul_eq]; exact hp.flat_bits_le
  have hd1 : (QL.Named.Library.Poly.QL.PBd.exists_two.xdata p).2.1 ≤ s.maxDeg := hp.flat_top_degAt_le 0
  have hd2 : (QL.Named.Library.Poly.QL.PBd.exists_two.xdata p).2.2 ≤ s.maxDeg := hp.flat_top_degAt_le 1
  have hOfBdC : ∀ {c N : ℕ} (hc : c ≤ N),
      VecNatPolPair2Le (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata
        (QL.Named.Library.Poly.QL.Poly.const.xdata c) (QL.Named.Library.Poly.QL.PBd.const.xdata c))
        (vnOfBd12Cap vnConst1 (vnConstNat2Cap N) ⟨Nat.add (fastSizeWide (Nat.add N 1)) 4, 0, [], [], 0, 1⟩)
        (vnOfBd2Cap (vnConstNat2Cap N) ⟨Nat.add (fastSizeWide (Nat.add N 1)) 4, 0, [], [], 0, 1⟩) := by
    intro c N hc
    have hcn := vnPair2_const_nat hc
    exact vnPair2_of_bd hcn.p12 hcn.p2 (VecNatPolLe.of_pbd_const hc)
  have hCk := hOfBdC hk
  have hCd1 := hOfBdC hd1
  have hCd2 := hOfBdC hd2
  have hBdg0 := vnPair2_toPoly vnpol_dgs_budget_12 vnpol_dgs_budget_2
  have hBdg := vnPair2_nat_succ hBdg0.p12 hBdg0.p2
  have hSz0 := vnPair2_toPoly vnpol_dgs_pars_size_12 vnpol_dgs_pars_size_2
  have hSz := vnPair2_nat_succ hSz0.p12 hSz0.p2
  have hP1 := vnPair2_nat_pow vnpol_poly_const2_12 vnpol_poly_const2_2 hCk.p12 hCk.p2
  have hP2 := vnPair2_nat_pow hBdg.p12 hBdg.p2 hCd1.p12 hCd1.p2
  have hP3 := vnPair2_nat_pow hSz.p12 hSz.p2 hCd2.p12 hCd2.p2
  have hM23 := vnPair2_nat_mul hP2.p12 hP2.p2 hP3.p12 hP3.p2
  have hM123 := vnPair2_nat_mul hP1.p12 hP1.p2 hM23.p12 hM23.p2
  have hBd1 := VecNatPolLe.of_pbd_pow vnpol_const2 hk
  have hBd2 := VecNatPolLe.of_pbd_pow vnpol_dgs_b1 hd1
  have hBd3 := VecNatPolLe.of_pbd_pow vnpol_dgs_b2 hd2
  have hBd := VecNatPolLe.of_pbd_mul hBd1 (VecNatPolLe.of_pbd_mul hBd2 hBd3)
  exact vnPair2_of_bd hM123.p12 hM123.p2 hBd

/-! ### Exact-`Nat` `Poly.pol_val.xcore`, `Poly.pol_val`, & `Three.binary` (Zero `LogSummary`!) -/

section VnPolVal

private theorem vnpol_poly_valAt_xcore_12 :
    VecNatPolLe poly_valAt_xcore_xdata.1.2 ⟨9686374, 4, [4, 4, 4], [], 256, 3⟩ := by
  prove_closed_vn_pol

private theorem vnpol_poly_valAt_xcore_2 :
    VecNatPolLe poly_valAt_xcore_xdata.2 ⟨2628741, 4, [1, 1, 2], [], 256, 3⟩ := by
  prove_closed_vn_pol

private theorem vnpol_nat_list_sum_xcore_12 :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.nat_list_sum.xcore.xdata.1.2 ⟨19, 2, [2], [], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_nat_list_sum_xcore_2 :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.nat_list_sum.xcore.xdata.2 ⟨4, 2, [1], [], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_list_reverseAux_xcore_12 :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.list_reverseAux.xcore.xdata.1.2 ⟨10, 3, [0, 1], [], 1, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_lrs_cut_12 :
    VecNatPolLe (QL.Named.Library.Poly.QL.Ctx.Le.cut.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.cut.xdata
        (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata
          (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata QL.Named.Library.Poly.QL.Ctx.Le.refl.xdata))
        (QL.Named.Library.Poly.QL.Poly.weaken.xdata QL.Named.Library.Poly.QL.Poly.var.xdata))
      QL.Named.Library.Poly.QL.Poly.var.xdata).1.2 ⟨6, 0, [], [], 0, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private def vnLrsCutEntries (w : ℕ) : List (VecNatSummary × VecNatSummary) :=
  let sV := vnSelf1Summary 0
  let sV1 := vnShiftCap sV
  let s02 := vnShiftCap (vnShiftCap (vnSelf2Summary 0))
  let s1 := vnAddCap sV1 s02
  let s2 := vnAddCap sV s1
  let tail := (vnSelfEntries (fastMax w 1)).map fun p => (vnShiftCap (vnShiftCap p.1), vnShiftCap (vnShiftCap p.2))
  (sV, s2) :: (sV1, s1) :: tail

private theorem vnsubst_lrs_cut (w : ℕ) :
    VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.cut.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.cut.xdata
        (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata
          (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata QL.Named.Library.Poly.QL.Ctx.Le.refl.xdata))
        (QL.Named.Library.Poly.QL.Poly.weaken.xdata QL.Named.Library.Poly.QL.Poly.var.xdata))
      QL.Named.Library.Poly.QL.Poly.var.xdata).2 (vnLrsCutEntries w) := by
  have hw : 1 ≤ fastMax w 1 := le_fastMax_right _ _
  have htail : VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata QL.Named.Library.Poly.QL.Ctx.Le.refl.xdata)).2
      ((vnShiftCap (vnShiftCap (vnSelf1Summary 0)), vnShiftCap (vnShiftCap (vnSelf2Summary 0))) ::
        (vnSelfEntriesFrom 1 (fastMax w 1 - 1)).map fun p => (vnShiftCap (vnShiftCap p.1), vnShiftCap (vnShiftCap p.2))) := by
    have heq : ((vnSelfEntries (fastMax w 1)).map fun p => (vnShiftCap p.1, vnShiftCap p.2)).map
        (fun p => (vnShiftCap p.1, vnShiftCap p.2)) =
        (vnShiftCap (vnShiftCap (vnSelf1Summary 0)), vnShiftCap (vnShiftCap (vnSelf2Summary 0))) ::
        (vnSelfEntriesFrom 1 (fastMax w 1 - 1)).map fun p => (vnShiftCap (vnShiftCap p.1), vnShiftCap (vnShiftCap p.2)) := by
      rw [List.map_map]
      unfold vnSelfEntries
      cases h : fastMax w 1 with
      | zero => omega
      | succ k => rfl
    rw [← heq]
    exact VecNatSubstLe.of_shift (VecNatSubstLe.of_shift (VecNatSubstLe.of_self _))
  have hc1 := VecNatSubstLe.of_cons (VecNatPolLe.of_self_fst 0).of_shift htail
  have hc2 := VecNatSubstLe.of_cons (VecNatPolLe.of_self_fst 0) hc1
  have heq2 : vnLrsCutEntries w =
      (vnSelf1Summary 0, vnAddCap (vnSelf1Summary 0) (vnAddCap (vnShiftCap (vnSelf1Summary 0)) (vnShiftCap (vnShiftCap (vnSelf2Summary 0))))) ::
      (vnShiftCap (vnSelf1Summary 0), vnAddCap (vnShiftCap (vnSelf1Summary 0)) (vnShiftCap (vnShiftCap (vnSelf2Summary 0)))) ::
      (vnShiftCap (vnShiftCap (vnSelf1Summary 0)), vnShiftCap (vnShiftCap (vnSelf2Summary 0))) ::
      (vnSelfEntriesFrom 1 (fastMax w 1 - 1)).map fun p => (vnShiftCap (vnShiftCap p.1), vnShiftCap (vnShiftCap p.2)) := by
    unfold vnLrsCutEntries vnSelfEntries
    cases h : fastMax w 1 with
    | zero => omega
    | succ k => rfl
  rw [heq2]; exact hc2

private theorem vnpol_pv_hold_d1_12 :
    VecNatPolLe (QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata
      (QL.Named.Library.Poly.QL.Poly.nat_add.xdata
        (QL.Named.Library.Poly.QL.PolyT.give.xdata QL.Named.Library.Poly.QL.PolyT.given.xdata)
        QL.Named.Library.Poly.QL.PolyT.given.xdata)).1.2 ⟨13, 3, [1, 1], [], 2, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private def vnPvD2 : (BinaryTree × Pol) × Pol :=
  let fact1 := QL.Named.Library.Poly.QL.PolyT.give.xdata (QL.Named.Library.Poly.QL.PolyT.give.xdata QL.Named.Library.Poly.QL.PolyT.given.xdata)
  let fact2 := QL.Named.Library.Poly.QL.PolyT.give.xdata QL.Named.Library.Poly.QL.PolyT.given.xdata
  let fact3 := QL.Named.Library.Poly.QL.PolyT.given.xdata
  let d1 := QL.Named.Library.Poly.QL.Poly.nat_add.xdata fact2 fact3
  let down := QL.Named.Library.Poly.QL.Ctx.Le.holding.xdata
  let kept0 := QL.Named.Library.Poly.QL.PolyT.held.xdata d1
  let f1 := QL.Named.Library.Poly.QL.Poly.le.xdata fact1 down
  let f2 := QL.Named.Library.Poly.QL.Poly.le.xdata fact2 down
  let f3 := QL.Named.Library.Poly.QL.Poly.le.xdata fact3 down
  let f106 :=
    let d := QL.Named.Library.Poly.QL.Poly.nat_add.xdata (QL.Named.Library.Poly.QL.Poly.le.xdata fact1 down) kept0
    let k := QL.Named.Library.Poly.QL.PolyT.held.xdata d
    let k' := QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata k)
                (QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata (QL.Named.Library.Poly.QL.Poly.nat_size.xdata k)) QL.Named.Library.Poly.QL.Poly.nil.xdata)
    QL.Named.Library.Poly.QL.Poly.le.xdata k' (QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata d)
  let f149 := QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata kept0)
                (QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata (QL.Named.Library.Poly.QL.Poly.nat_size.xdata kept0)) f106)
  let f234 := QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata f3)
                (QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata (QL.Named.Library.Poly.QL.Poly.nat_size.xdata f3)) f149)
  let f124 := QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata f2)
                (QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata (QL.Named.Library.Poly.QL.Poly.nat_size.xdata f2)) f234)
  QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata f1)
    (QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata (QL.Named.Library.Poly.QL.Poly.nat_size.xdata f1)) f124)

private theorem vnpol_pv_hold_d2_12 :
    VecNatPolLe (QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata vnPvD2).1.2 ⟨23, 4, [2, 2, 2], [], 3, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_pv_wk_held_d2_12 :
    VecNatPolLe (QL.Named.Library.Poly.QL.Poly.weaken.xdata (QL.Named.Library.Poly.QL.PolyT.held.xdata vnPvD2)).1.2
      ⟨4, 0, [], [], 0, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_pv_wk_held_d2_2 :
    VecNatPolLe (QL.Named.Library.Poly.QL.Poly.weaken.xdata (QL.Named.Library.Poly.QL.PolyT.held.xdata vnPvD2)).2
      ⟨9, 5, [0, 1, 1, 1], [], 3, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_fst_var_12' :
    VecNatPolLe (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata).1.2 ⟨4, 0, [], [], 0, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_snd_var_12' :
    VecNatPolLe (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata).1.2 ⟨4, 0, [], [], 0, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private theorem vnpol_var_12' :
    VecNatPolLe QL.Named.Library.Poly.QL.Poly.var.xdata.1.2 ⟨3, 0, [], [], 0, 1⟩ :=
  VecNatPolLe.of_check (by decide +kernel)

private def vnFoldlSum12Cap (sd12 sd2 sd1_12 sd2p sd3_12 : VecNatSummary) : VecNatSummary :=
  let sHcost := vnAddCap (vnPbdOfOverCap sd3_12 (vnShiftCap sd2p)) vnConst63
  let sD4 := vnGive12Cap vnConst1 (vnGive12Cap sd12 sd1_12)
  vnAddCap (vnAddCap sD4 (vnAddCap (vnPbdSumMemCap sHcost sd2) vnConst63)) vnConst1

private theorem vnpol_foldl_sum {d d_1 d_3 : (BinaryTree × Pol) × Pol} {d_2 : Pol}
    {sd12 sd2 sd1_12 sd2p sd3_12 : VecNatSummary}
    (hd1 : VecNatPolLe d.1.2 sd12) (hd2 : VecNatPolLe d.2 sd2)
    (hd1_1 : VecNatPolLe d_1.1.2 sd1_12)
    (hd2p : VecNatPolLe d_2 sd2p)
    (hd3_1 : VecNatPolLe d_3.1.2 sd3_12) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.foldl_sum.xdata d d_1 d_2 d_3)
      (vnFoldlSum12Cap sd12 sd2 sd1_12 sd2p sd3_12) sd2p := by
  have hHcost := (VecNatPolLe.of_pbd_of_ext hd3_1 hd2p.of_shift).of_add vnpol_const63
  have hD4 : VecNatPolLe _ (vnGive12Cap vnConst1 (vnGive12Cap sd12 sd1_12)) :=
    (vnpol_const1.of_add ((hd1.of_add hd1_1).of_add vnpol_const3)).of_add vnpol_const3
  have h12 := (hD4.of_add ((VecNatPolLe.of_pbd_sum_mem hHcost hd2).of_add vnpol_const63)).of_add vnpol_const1
  exact ⟨h12, hd2p⟩

private def vnListMap2Cap (sa2 sf2 : VecNatSummary) : VecNatSummary :=
  vnAddCap (vnPbdSumMemCap sf2 sa2) vnConst1

private def vnListMap12Cap (sa12 sa2 sf12 sf2 : VecNatSummary) : VecNatSummary :=
  let sSize := vnListMap2Cap sa2 sf2
  let sRev12 := vnPolyLe12Cap ⟨10, 3, [0, 1], [], 1, 1⟩
    (vnGive12Cap (vnGive12Cap vnConst1 sa12) vnConst1) (vnGive2Entries sa2 vnConst1 1)
  let sWk12 := vnAddCap (vnAddCap vnConst1 (vnShiftCap sf12)) vnConst1
  let sCons12 := vnGive12Cap sWk12 ⟨3, 0, [], [], 0, 1⟩
  let sStep12 := vnPolyLe12Cap sCons12 ⟨6, 0, [], [], 0, 1⟩ (vnLrsCutEntries sCons12.width)
  vnFoldlSum12Cap sRev12 sa2 vnConst1 sSize sStep12

private theorem vnPair2_list_map {a f : (BinaryTree × Pol) × Pol} {sa12 sa2 sf12 sf2 : VecNatSummary}
    (ha1 : VecNatPolLe a.1.2 sa12) (ha2 : VecNatPolLe a.2 sa2)
    (hf1 : VecNatPolLe f.1.2 sf12) (hf2 : VecNatPolLe f.2 sf2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.list_map.xdata a f)
      (vnListMap12Cap sa12 sa2 sf12 sf2) (vnListMap2Cap sa2 sf2) := by
  have hEq : QL.Named.Library.Poly.QL.Poly.list_map.xdata a f =
      QL.Named.Library.Poly.QL.Poly.foldl_sum.xdata
        (QL.Named.Library.Poly.QL.Poly.list_reverse.xdata a)
        QL.Named.Library.Poly.QL.Poly.nil.xdata
        (QL.Named.Library.Poly.QL.PBd.add.xdata
          (QL.Named.Library.Poly.QL.PBd.sum_mem.xdata f.2 a.2)
          (QL.Named.Library.Poly.QL.PBd.const.xdata 1))
        (QL.Named.Library.Poly.QL.Poly.le.xdata
          (QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.weaken.xdata f)
            QL.Named.Library.Poly.QL.Poly.var.xdata)
          (QL.Named.Library.Poly.QL.Ctx.Le.cut.xdata
            (QL.Named.Library.Poly.QL.Ctx.Le.cut.xdata
              (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata
                (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata QL.Named.Library.Poly.QL.Ctx.Le.refl.xdata))
              (QL.Named.Library.Poly.QL.Poly.weaken.xdata QL.Named.Library.Poly.QL.Poly.var.xdata))
            QL.Named.Library.Poly.QL.Poly.var.xdata)) := rfl
  rw [hEq]
  have hSize := (VecNatPolLe.of_pbd_sum_mem hf2 ha2).of_add vnpol_const1
  have hRev12 := vnpol_poly_le_12 vnpol_list_reverseAux_xcore_12
    (vnpol_give_12 (vnpol_give_12 vnpol_bare_12 ha1) (a := QL.Named.Library.Poly.QL.Poly.nil.xdata) vnpol_const1)
    (vnsubst_give2 (b := QL.Named.Library.Poly.QL.Poly.nil.xdata) ha2 vnpol_const1 1) (by simp)
  have hWk12 : VecNatPolLe (QL.Named.Library.Poly.QL.Poly.weaken.xdata f).1.2 _ :=
    (vnpol_const1.of_add hf1.of_shift).of_add vnpol_const1
  have hCons12 : VecNatPolLe (QL.Named.Library.Poly.QL.Poly.cons.xdata
      (QL.Named.Library.Poly.QL.Poly.weaken.xdata f) QL.Named.Library.Poly.QL.Poly.var.xdata).1.2 _ :=
    (hWk12.of_add vnpol_var_12').of_add vnpol_const3
  have hStep12 := vnpol_poly_le_12 hCons12 vnpol_lrs_cut_12
    (vnsubst_lrs_cut (vnGive12Cap (vnAddCap (vnAddCap vnConst1 (vnShiftCap sf12)) vnConst1) ⟨3, 0, [], [], 0, 1⟩).width)
    (by simp [vnLrsCutEntries, vnSelfEntries_length, fastMax_eq_max, vnGive12Cap]; omega)
  exact vnpol_foldl_sum hRev12 ha2 vnpol_const1 hSize hStep12

def vnPolValListBits (s : VecNatSummary) : ℕ :=
  Nat.add (Nat.add s.tiers
    (fastMax 19 (fastMax (Nat.add (fastSizeWide s.bits) 3)
      (Nat.add (Nat.add s.count (fastSizeWide s.maxCoordDeg)) 13)))) 5

def vnPolValXCore12Cap (s : VecNatSummary) : VecNatSummary :=
  let E := fastMax s.bits s.maxDeg
  let sCL2 : VecNatSummary := ⟨vnPolValListBits s, 0, [], [], 0, 1⟩
  let sUE12 := vnOfBd12Cap vnConst1 (vnConstNat2Cap E) ⟨Nat.add (fastSizeWide (Nat.add E 1)) 4, 0, [], [], 0, 1⟩
  let sUE2 := vnOfBd2Cap (vnConstNat2Cap E) ⟨Nat.add (fastSizeWide (Nat.add E 1)) 4, 0, [], [], 0, 1⟩
  let sPvAt12 := vnPolyLe12Cap ⟨9686374, 4, [4, 4, 4], [], 256, 3⟩
    (vnGive12Cap (vnGive12Cap (vnGive12Cap vnConst1 sUE12) ⟨4, 0, [], [], 0, 1⟩) ⟨4, 0, [], [], 0, 1⟩)
    (vnGive3Entries sUE2 ⟨9, 5, [0, 1, 1, 1], [], 3, 1⟩ (vnSelf1Summary 0) 1)
  let sPvAt2 := vnSubstCap ⟨2628741, 4, [1, 1, 2], [], 256, 3⟩
    (vnGive3Entries sUE2 ⟨9, 5, [0, 1, 1, 1], [], 3, 1⟩ (vnSelf1Summary 0) 1)
  let sBody12 := vnNatMul12Cap ⟨4, 0, [], [], 0, 1⟩ (vnSelf1Summary 0) sPvAt12 sPvAt2
  let sBody2 := vnNatMul2Cap (vnSelf1Summary 0) sPvAt2
  let sMap12 := vnListMap12Cap vnConst1 sCL2 sBody12 sBody2
  let sMap2 := vnListMap2Cap sCL2 sBody2
  let sSum12 := vnPolyLe12Cap ⟨19, 2, [2], [], 1, 1⟩ (vnGive12Cap vnConst1 sMap12) (vnGive1Entries sMap2 1)
  let sOut2_12 := vnAddCap (vnAddCap ⟨23, 4, [2, 2, 2], [], 3, 1⟩ (vnSubstSelfCap sSum12)) vnConst1
  vnAddCap (vnAddCap ⟨13, 3, [1, 1], [], 2, 1⟩ (vnSubstSelfCap sOut2_12)) vnConst1

def vnPolValXCore2Cap (s : VecNatSummary) : VecNatSummary :=
  let E := fastMax s.bits s.maxDeg
  let sCL2 : VecNatSummary := ⟨vnPolValListBits s, 0, [], [], 0, 1⟩
  let sUE2 := vnOfBd2Cap (vnConstNat2Cap E) ⟨Nat.add (fastSizeWide (Nat.add E 1)) 4, 0, [], [], 0, 1⟩
  let sPvAt2 := vnSubstCap ⟨2628741, 4, [1, 1, 2], [], 256, 3⟩
    (vnGive3Entries sUE2 ⟨9, 5, [0, 1, 1, 1], [], 3, 1⟩ (vnSelf1Summary 0) 1)
  let sBody2 := vnNatMul2Cap (vnSelf1Summary 0) sPvAt2
  let sMap2 := vnListMap2Cap sCL2 sBody2
  let sSum2 := vnSubstCap ⟨4, 2, [1], [], 1, 1⟩ (vnGive1Entries sMap2 1)
  vnSubstSelfCap (vnSubstSelfCap sSum2)

theorem vnPair2_pol_val_xcore (d : Pol) {s : VecNatSummary} (hd : VecNatPolLe d s) :
    VecNatPolPair2Le (QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata d)
      (vnPolValXCore12Cap s) (vnPolValXCore2Cap s) := by
  have hE : List.foldr max 0 (List.map (fun t => max t.factor.exp t.deg) d.tiers) ≤ fastMax s.bits s.maxDeg := by
    rw [fastMax_eq_max]; exact hd.val_E_le
  have hLsz : (QL.enc (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map pol_spread t.monos)) d.tiers)).size ≤
      2 ^ (s.tiers + max 19 (max (s.bits.size + 3) (s.count + s.maxCoordDeg.size + 13))) :=
    hd.leafCount_pol_val_list_le
  have hCL2 : VecNatPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata
      (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map pol_spread t.monos)) d.tiers)).2
      ⟨vnPolValListBits s, 0, [], [], 0, 1⟩ := by
    refine VecNatPolLe.of_one_const (factor_above_lead_lt _ _) ?_
    set D := s.tiers + max 19 (max (s.bits.size + 3) (s.count + s.maxCoordDeg.size + 13))
    have hD19 : 19 ≤ D := by omega
    have hlt : (QL.enc (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map pol_spread t.monos)) d.tiers)).size + 1 < 2 ^ (D + 1) := by
      have hgt1 : 1 < 2 ^ D := by
        have : 2 ^ 1 ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h2p : 2 ^ (D + 1) = 2 ^ D + 2 ^ D := by rw [Nat.pow_succ]; omega
      omega
    have h1 := factor_bits_above_le ((QL.enc (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map pol_spread t.monos)) d.tiers)).size + 1) 0
    have h2 : ((QL.enc (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map pol_spread t.monos)) d.tiers)).size + 1).size ≤ D + 1 :=
      Nat.size_le.mpr hlt
    have hDle : D + 5 ≤ vnPolValListBits s := by
      dsimp only [vnPolValListBits, D]
      have hb := size_le_fastSizeWide s.bits
      have hm := size_le_fastSizeWide s.maxCoordDeg
      simp only [fastMax_eq_max, Nat.add_eq]; omega
    omega
  have hEc := vnPair2_const_nat hE
  have hUE := vnPair2_of_bd hEc.p12 hEc.p2 (VecNatPolLe.of_pbd_const hE)
  have hPvAt12 : VecNatPolLe (poly_valAt_xdata
      (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata
        (QL.Named.Library.Poly.QL.Poly.const.xdata (List.foldr max 0 (List.map (fun t => max t.factor.exp t.deg) d.tiers)))
        (QL.Named.Library.Poly.QL.PBd.const.xdata (List.foldr max 0 (List.map (fun t => max t.factor.exp t.deg) d.tiers))))
      (QL.Named.Library.Poly.QL.Poly.weaken.xdata (QL.Named.Library.Poly.QL.PolyT.held.xdata vnPvD2))
      (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)).1.2 _ :=
    vnpol_poly_le_12 vnpol_poly_valAt_xcore_12
      (vnpol_give_12 (vnpol_give_12 (vnpol_give_12 vnpol_bare_12 hUE.p12) vnpol_pv_wk_held_d2_12) vnpol_snd_var_12')
      (vnsubst_give3 hUE.p2 vnpol_pv_wk_held_d2_2 (VecNatPolLe.of_self_fst 0) 1) (by simp)
  have hPvAt2 : VecNatPolLe (poly_valAt_xdata
      (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata
        (QL.Named.Library.Poly.QL.Poly.const.xdata (List.foldr max 0 (List.map (fun t => max t.factor.exp t.deg) d.tiers)))
        (QL.Named.Library.Poly.QL.PBd.const.xdata (List.foldr max 0 (List.map (fun t => max t.factor.exp t.deg) d.tiers))))
      (QL.Named.Library.Poly.QL.Poly.weaken.xdata (QL.Named.Library.Poly.QL.PolyT.held.xdata vnPvD2))
      (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)).2 _ :=
    vnpol_poly_le_2 vnpol_poly_valAt_xcore_2
      (vnsubst_give3 hUE.p2 vnpol_pv_wk_held_d2_2 (VecNatPolLe.of_self_fst 0) 1) (by simp)
  have hBody := vnPair2_nat_mul
    (a := QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
    vnpol_fst_var_12' (VecNatPolLe.of_self_fst 0) hPvAt12 hPvAt2
  have hMap := vnPair2_list_map
    (a := QL.Named.Library.Poly.QL.Poly.const.xdata
      (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map pol_spread t.monos)) d.tiers))
    vnpol_const1 hCL2 hBody.p12 hBody.p2
  have hSum12 := vnpol_poly_le_12 vnpol_nat_list_sum_xcore_12 (vnpol_give_12 vnpol_bare_12 hMap.p12)
    (vnsubst_give1 hMap.p2 1) (by simp)
  have hSum2 := vnpol_poly_le_2 vnpol_nat_list_sum_xcore_2 (vnsubst_give1 hMap.p2 1) (by simp)
  have hOut2_12 := vnpol_poly_le_self_12 (x := QL.Named.Library.Poly.QL.Poly.nat_list_sum.xdata _)
    (c := QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata vnPvD2) hSum12 vnpol_pv_hold_d2_12 rfl
  have hOut2_2 := vnpol_poly_le_self_2 (x := QL.Named.Library.Poly.QL.Poly.nat_list_sum.xdata _)
    (c := QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata vnPvD2) hSum2 rfl
  have hOut1_12 := vnpol_poly_le_self_12
    (c := QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata
      (QL.Named.Library.Poly.QL.Poly.nat_add.xdata
        (QL.Named.Library.Poly.QL.PolyT.give.xdata QL.Named.Library.Poly.QL.PolyT.given.xdata)
        QL.Named.Library.Poly.QL.PolyT.given.xdata))
    hOut2_12 vnpol_pv_hold_d1_12 rfl
  have hOut1_2 := vnpol_poly_le_self_2
    (c := QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata
      (QL.Named.Library.Poly.QL.Poly.nat_add.xdata
        (QL.Named.Library.Poly.QL.PolyT.give.xdata QL.Named.Library.Poly.QL.PolyT.given.xdata)
        QL.Named.Library.Poly.QL.PolyT.given.xdata))
    hOut2_2 rfl
  exact ⟨hOut1_12, hOut1_2⟩

def vnPolVal12Cap (sx12 sx2 sy12 sy2 sz12 sz2 sd : VecNatSummary) : VecNatSummary :=
  let pvX1 := vnPolValXCore12Cap sd
  let e3 := vnGive3Entries sx2 sy2 sz2 pvX1.width
  let c1 := vnGive12Cap (vnGive12Cap (vnGive12Cap vnConst1 sx12) sy12) sz12
  vnPolyLe12Cap pvX1 c1 e3

def vnPolVal2Cap (sx2 sy2 sz2 sd : VecNatSummary) : VecNatSummary :=
  let pvX2 := vnPolValXCore2Cap sd
  vnSubstCap pvX2 (vnGive3Entries sx2 sy2 sz2 pvX2.width)

theorem vnPair2_pol_val
    (hx hy hz : (BinaryTree × Pol) × Pol) (d : Pol)
    {sx12 sx2 sy12 sy2 sz12 sz2 sd : VecNatSummary}
    (hhx1 : VecNatPolLe hx.1.2 sx12) (hhx2 : VecNatPolLe hx.2 sx2)
    (hhy1 : VecNatPolLe hy.1.2 sy12) (hhy2 : VecNatPolLe hy.2 sy2)
    (hhz1 : VecNatPolLe hz.1.2 sz12) (hhz2 : VecNatPolLe hz.2 sz2)
    (hd : VecNatPolLe d sd) :
    VecNatPolPair2Le (QL.Named.Library.Texts.QL.Poly.pol_val.xdata hx hy hz d)
      (vnPolVal12Cap sx12 sx2 sy12 sy2 sz12 sz2 sd)
      (vnPolVal2Cap sx2 sy2 sz2 sd) := by
  have hpvx := vnPair2_pol_val_xcore d hd
  have hc1 := vnpol_give_12 (vnpol_give_12 (vnpol_give_12 vnpol_bare_12 hhx1) hhy1) hhz1
  exact ⟨vnpol_poly_le_12 hpvx.p12 hc1 (vnsubst_give3 hhx2 hhy2 hhz2 _) (by simp),
         vnpol_poly_le_2 hpvx.p2 (vnsubst_give3 hhx2 hhy2 hhz2 _) (by simp)⟩

end VnPolVal

/-! ### `Ctx.Unary.sub`, `Ctx.Unary.ext`, `Ctx.Unary.cons`, `PolyU.le`, `Three.binary` -/

theorem vnPair2_unary_sub_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {s sH1 sH2 : VecNatSummary}
    (hp : VecNatPolLe p s) (hh : ∀ q, VecNatPolLe q s → VecNatPolPair2Le (h q) sH1 sH2) :
    VecNatPolPair2Le (QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata h p) sH1 sH2 :=
  hh p hp

def vnExtInlCap (s : VecNatSummary) : VecNatSummary :=
  vnAddCap (vnSideCap s) (vnAddCap (vnSideCap s) ⟨1, 0, [], [], 1, 1⟩)

def vnExtArgCap (s : VecNatSummary) : VecNatSummary :=
  VecNatSummary.max (vnSideCap s) (vnExtInlCap s)

theorem VecNatPolLe.of_ext_low {p : Pol} {s : VecNatSummary} (hp : VecNatPolLe p s) :
    VecNatPolLe (p.side Tier.low) (vnExtArgCap s) :=
  hp.of_side_low.mono_le (VecNatSummary.le_max_left _ _)

theorem VecNatPolLe.of_ext_high {p : Pol} {s : VecNatSummary} (hp : VecNatPolLe p s) :
    VecNatPolLe (p.side Tier.high) (vnExtArgCap s) :=
  hp.of_side_high.mono_le (VecNatSummary.le_max_left _ _)

theorem VecNatPolLe.of_ext_inl {p : Pol} {s : VecNatSummary} (hp : VecNatPolLe p s) :
    VecNatPolLe ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) [])))
      (vnExtArgCap s) := by
  have h1 : VecNatPolLe (Pol.one (Factor.above (1 + 1) 0) []) ⟨1, 0, [], [], 1, 1⟩ :=
    VecNatPolLe.of_one (factor_above_lead_lt _ _) (by decide) (by simp) (fun _ h => by cases h)
  exact (hp.of_side_low.of_add (hp.of_side_high.of_add h1)).mono_le (VecNatSummary.le_max_right _ _)

def vnUnaryWeaken12Cap (s1 : VecNatSummary) : VecNatSummary :=
  vnAddCap (vnAddCap vnConst1 (vnShiftCap s1)) vnConst1

private theorem vnPair2_weaken_ext {a : (BinaryTree × Pol) × Pol} {s1 s2 : VecNatSummary}
    (ha : VecNatPolPair2Le a s1 s2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.Poly.weaken.xdata a)
      (vnUnaryWeaken12Cap s1) (vnShiftCap s2) :=
  ⟨(vnpol_const1.of_add ha.p12.of_shift).of_add vnpol_const1, ha.p2.of_shift⟩

def vnUnaryExt12Cap (sH1 sH2 : VecNatSummary) (d0 : ℕ) : VecNatSummary :=
  let sPow1 := vnUnPow12Cap ⟨18, 2, [1], [], 1, 1⟩ ⟨2, 2, [1], [], 1, 1⟩ d0
  let sPow2 := vnUnPow2Cap ⟨2, 2, [1], [], 1, 1⟩ d0
  let sWkHi1 := vnUnaryWeaken12Cap (vnUnSucc12Cap sH1)
  let sWkHi2 := vnShiftCap (vnAddCap vnConst1 sH2)
  let sMul1 := vnUnMul12Cap sPow1 sPow2 sWkHi1 sWkHi2
  let sMul2 := vnUnMul2Cap sPow2 sWkHi2
  let sInr1 := vnUnAdd12Cap (vnUnaryWeaken12Cap sH1) (vnShiftCap sH2) sMul1 sMul2
  VecNatSummary.max (vnUnaryWeaken12Cap sH1) sInr1

def vnUnaryExt2Cap (sH2 : VecNatSummary) (d0 : ℕ) : VecNatSummary :=
  let sVarPow := vnPowerCap (vnSelf1Summary 0) d0
  let sInr2 := vnAddCap (vnShiftCap sH2) (vnAddCap (vnMulCap sVarPow (vnShiftCap sH2)) vnConst2)
  VecNatSummary.max (vnShiftCap sH2) sInr2

theorem vnPair2_unary_ext_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {s sH1 sH2 : VecNatSummary}
    (hp : VecNatPolLe p s)
    (hh : ∀ q, VecNatPolLe q (vnExtArgCap s) → VecNatPolPair2Le (h q) sH1 sH2) :
    VecNatPolPair2Le (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p)
      (vnUnaryExt12Cap sH1 sH2 s.headDeg) (vnUnaryExt2Cap sH2 s.headDeg) := by
  change VecNatPolPair2Le (PSum.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (fun _ => QL.Named.Library.Poly.QL.Poly.weaken.xdata
      (h ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) [])))))
    (fun _ => QL.Named.Library.Poly.QL.Poly.resize.xdata
      (QL.Named.Library.Poly.QL.Poly.un_add.xdata
        (QL.Named.Library.Poly.QL.Poly.weaken.xdata (h (p.side Tier.low)))
        (QL.Named.Library.Poly.QL.Poly.un_mul.xdata
          (QL.Named.Library.Poly.QL.Poly.un_pow.xdata vnUnaryExtHx
            (p.top fun x => (x.headD 0).deg))
          (QL.Named.Library.Poly.QL.Poly.weaken.xdata
            (QL.Named.Library.Poly.QL.Poly.un_succ.xdata (h (p.side Tier.high))))))
      (QL.Named.Library.Poly.QL.PBd.add.xdata
        (QL.Named.Library.Poly.QL.PBd.weaken.xdata (h (p.side Tier.low)).2)
        (QL.Named.Library.Poly.QL.PBd.add.xdata
          (QL.Named.Library.Poly.QL.PBd.succ_mul.xdata
            (QL.Named.Library.Poly.QL.PBd.succ_pow.xdata QL.Named.Library.Poly.QL.PBd.var.xdata
              (p.top fun x => (x.headD 0).deg))
            (QL.Named.Library.Poly.QL.PBd.weaken.xdata (h (p.side Tier.high)).2))
          (QL.Named.Library.Poly.QL.PBd.const.xdata 2))))
    (if unread : (p.top fun x => (x.headD 0).deg) = 0 then PSum.inl unread else PSum.inr unread)) _ _
  split
  · dsimp only
    have hw := vnPair2_weaken_ext (hh _ hp.of_ext_inl)
    exact ⟨hw.p12.mono_le (VecNatSummary.le_max_left _ _),
           hw.p2.mono_le (VecNatSummary.le_max_left _ _)⟩
  · dsimp only
    have hlow := hh _ hp.of_ext_low
    have hhi := hh _ hp.of_ext_high
    have hd : (p.top fun x => (x.headD 0).deg) ≤ s.headDeg := hp.top_headD_deg_le
    have hpow := vnPair2_un_pow vnpol_unaryExtHx hd
    have hmul := vnPair2_un_mul hpow (vnPair2_weaken_ext (vnPair2_un_succ hhi))
    have hadd := vnPair2_un_add (vnPair2_weaken_ext hlow) hmul
    have hbnd : VecNatPolLe _ (vnAddCap (vnShiftCap sH2)
        (vnAddCap (vnMulCap (vnPowerCap (vnSelf1Summary 0) s.headDeg) (vnShiftCap sH2)) vnConst2)) :=
      hlow.p2.of_shift.of_add (((VecNatPolLe.of_self_fst 0).of_pow hd).of_mul hhi.p2.of_shift |>.of_add vnpol_const2)
    exact ⟨hadd.p12.mono_le (VecNatSummary.le_max_right _ _),
           hbnd.mono_le (VecNatSummary.le_max_right _ _)⟩

def vnConsSelfCap (s : VecNatSummary) : VecNatSummary :=
  vnSubstSelfCap s

def vnUnaryCons12Cap (sH1 sH2 s : VecNatSummary) : VecNatSummary :=
  let sExt1 := vnUnaryExt12Cap sH1 sH2 (vnConsSelfCap s).headDeg
  vnAddCap (vnAddCap ⟨4, 0, [], [], 0, 1⟩ (vnSubstSelfCap sExt1)) vnConst1

def vnUnaryCons2Cap (sH2 s : VecNatSummary) : VecNatSummary :=
  let sExt2 := vnUnaryExt2Cap sH2 (vnConsSelfCap s).headDeg
  vnSubstSelfCap sExt2

private theorem vn_unary_cons_eq (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) :
    QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata h p =
    QL.Named.Library.Poly.QL.Poly.le.xdata
      (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h (p.subst Pol.self))
      QL.Named.Library.Poly.QL.Ctx.cons_le_ext.xdata := rfl

private theorem vn_cons_le_ext_2_eq :
    QL.Named.Library.Poly.QL.Ctx.cons_le_ext.xdata.2 = Pol.self := rfl

theorem vnPair2_unary_cons_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {s sH1 sH2 : VecNatSummary}
    (hp : VecNatPolLe p s)
    (hh : ∀ q, VecNatPolLe q (vnExtArgCap (vnConsSelfCap s)) → VecNatPolPair2Le (h q) sH1 sH2) :
    VecNatPolPair2Le (QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata h p)
      (vnUnaryCons12Cap sH1 sH2 s) (vnUnaryCons2Cap sH2 s) := by
  rw [vn_unary_cons_eq]
  dsimp only [vnUnaryCons12Cap, vnUnaryCons2Cap]
  have hsub : VecNatPolLe (p.subst Pol.self) (vnConsSelfCap s) := hp.of_subst_self
  have hext := vnPair2_unary_ext_at h (p.subst Pol.self) hsub hh
  generalize hs1 : vnUnaryExt12Cap sH1 sH2 (vnConsSelfCap s).headDeg = sExt1 at hext ⊢
  generalize hs2 : vnUnaryExt2Cap sH2 (vnConsSelfCap s).headDeg = sExt2 at hext ⊢
  exact ⟨vnpol_poly_le_self_12 hext.p12 vnpol_cons_le_ext_12 vn_cons_le_ext_2_eq,
         vnpol_poly_le_self_2 hext.p2 vn_cons_le_ext_2_eq⟩

def vnUnaryPolyULe12Cap (sH1 sc1 : VecNatSummary) (entries : List (VecNatSummary × VecNatSummary)) : VecNatSummary :=
  vnPolyLe12Cap sH1 sc1 entries

def vnUnaryPolyULe2Cap (sH2 : VecNatSummary) (entries : List (VecNatSummary × VecNatSummary)) : VecNatSummary :=
  vnSubstCap sH2 entries

theorem vnPair2_unary_polyU_le_at
    (h : Pol → (BinaryTree × Pol) × Pol) (c : (BinaryTree × Pol) × (ℕ → Pol × Pol))
    (p : Pol) {s sH1 sH2 sc1 : VecNatSummary} {entries : List (VecNatSummary × VecNatSummary)}
    (hp : VecNatPolLe p s) (hc1 : VecNatPolLe c.1.2 sc1) (hc2 : VecNatSubstLe c.2 entries)
    (hw1 : sH1.width ≤ entries.length) (hw2 : sH2.width ≤ entries.length)
    (hh : ∀ q, VecNatPolLe q s → VecNatPolPair2Le (h q) sH1 sH2) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.PolyU.le.xdata (h p) c)
      (vnUnaryPolyULe12Cap sH1 sc1 entries) (vnUnaryPolyULe2Cap sH2 entries) := by
  have hhp := hh p hp
  exact ⟨vnpol_poly_le_12 hhp.p12 hc1 hc2 hw1, vnpol_poly_le_2 hhp.p2 hc2 hw2⟩

theorem vnPair2_polyU_le {a : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)}
    {sA1 sA2 sc1 : VecNatSummary} {entries : List (VecNatSummary × VecNatSummary)}
    (ha : VecNatPolPair2Le a sA1 sA2) (hc1 : VecNatPolLe c.1.2 sc1) (hc2 : VecNatSubstLe c.2 entries)
    (hw1 : sA1.width ≤ entries.length) (hw2 : sA2.width ≤ entries.length) :
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.PolyU.le.xdata a c)
      (vnPolyLe12Cap sA1 sc1 entries) (vnSubstCap sA2 entries) :=
  ⟨vnpol_poly_le_12 ha.p12 hc1 hc2 hw1, vnpol_poly_le_2 ha.p2 hc2 hw2⟩

def vnThreeBinaryOfBd12Cap (sx12 sx2 sy12 sy2 sz12 sz2 sd : VecNatSummary) : VecNatSummary :=
  let pv12 := vnPolVal12Cap sx12 sx2 sy12 sy2 sz12 sz2 sd
  let pv2 := vnPolVal2Cap sx2 sy2 sz2 sd
  let sub12 := vnNatSub12Cap pv12 pv2 vnConst1 vnConst3
  let sub2 := vnNatSub2Cap pv2 vnConst3
  vnOfBd12Cap sub12 sub2 sd

def vnThreeBinaryOfBd2Cap (sx2 sy2 sz2 sd : VecNatSummary) : VecNatSummary :=
  let pv2 := vnPolVal2Cap sx2 sy2 sz2 sd
  let sub2 := vnNatSub2Cap pv2 vnConst3
  vnOfBd2Cap sub2 sd

theorem vnPair2_of_bd_three_binary
    (hx hy hz : (BinaryTree × Pol) × Pol) (d : Pol)
    {sx12 sx2 sy12 sy2 sz12 sz2 sd : VecNatSummary}
    (hhx1 : VecNatPolLe hx.1.2 sx12) (hhx2 : VecNatPolLe hx.2 sx2)
    (hhy1 : VecNatPolLe hy.1.2 sy12) (hhy2 : VecNatPolLe hy.2 sy2)
    (hhz1 : VecNatPolLe hz.1.2 sz12) (hhz2 : VecNatPolLe hz.2 sz2)
    (hd : VecNatPolLe d sd) :
    let r := QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata hx hy hz d
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata r.1 r.2)
      (vnThreeBinaryOfBd12Cap sx12 sx2 sy12 sy2 sz12 sz2 sd)
      (vnThreeBinaryOfBd2Cap sx2 sy2 sz2 sd) := by
  have hpv := vnPair2_pol_val hx hy hz d hhx1 hhx2 hhy1 hhy2 hhz1 hhz2 hd
  have h1 : VecNatPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata 1).1.2 vnConst1 := vnpol_const1
  have h2 : VecNatPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata 1).2 vnConst3 := vnpol_poly_const1_2
  have hsub := vnPair2_nat_sub hpv.p12 hpv.p2 h1 h2
  exact vnPair2_of_bd hsub.p12 hsub.p2 hd

theorem vnPair2_three_binary
    (hx hy hz : (BinaryTree × Pol) × Pol) (d : Pol)
    {sx12 sx2 sy12 sy2 sz12 sz2 sd : VecNatSummary}
    (hhx1 : VecNatPolLe hx.1.2 sx12) (hhx2 : VecNatPolLe hx.2 sx2)
    (hhy1 : VecNatPolLe hy.1.2 sy12) (hhy2 : VecNatPolLe hy.2 sy2)
    (hhz1 : VecNatPolLe hz.1.2 sz12) (hhz2 : VecNatPolLe hz.2 sz2)
    (hd : VecNatPolLe d sd) :
    let r := QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata hx hy hz d
    VecNatPolPair2Le (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata r.1 r.2)
      (vnThreeBinaryOfBd12Cap sx12 sx2 sy12 sy2 sz12 sz2 sd)
      (vnThreeBinaryOfBd2Cap sx2 sy2 sz2 sd) :=
  vnPair2_of_bd_three_binary hx hy hz d hhx1 hhx2 hhy1 hhy2 hhz1 hhz2 hd

/-! ## 4. Exact-`Nat` Readout Lemmas & Tight `treeDepth` Bridges -/

theorem vnpol_flat_bits_le_to (p : Pol) (s : VecNatSummary) (hp : VecNatPolLe p s) (B : ℕ)
    (hB : Nat.ble (Nat.add s.bits (Nat.mul 3 s.tiers)) B = true) :
    p.flat.bits ≤ B :=
  le_trans hp.flat_bits_le (by have := Nat.ble_eq.mp hB; simp only [Nat.add_eq, Nat.mul_eq] at this; exact this)

theorem vnpol_flat_deg_le_to (p : Pol) (s : VecNatSummary) (hp : VecNatPolLe p s) (D : ℕ)
    (hD : Nat.ble s.maxDeg D = true) :
    p.flat.deg ≤ D :=
  le_trans hp.flat_deg_le (Nat.ble_eq.mp hD)

theorem vnpol_flat_top_degAt_le_to (p : Pol) (j : ℕ) (s : VecNatSummary) (hp : VecNatPolLe p s) (D : ℕ)
    (hD : Nat.ble s.maxDeg D = true) :
    p.flat.top (fun x => x.degAt j) ≤ D :=
  le_trans (hp.flat_top_degAt_le j) (Nat.ble_eq.mp hD)

theorem vnpol_top_headD_deg_le_to (p : Pol) (s : VecNatSummary) (hp : VecNatPolLe p s) (D : ℕ)
    (hD : Nat.ble s.headDeg D = true) :
    (p.top fun x => (x.headD 0).deg) ≤ D :=
  le_trans hp.top_headD_deg_le (Nat.ble_eq.mp hD)

theorem vnpol_val_E_le_to (d : Pol) (s : VecNatSummary) (hd : VecNatPolLe d s) (E : ℕ)
    (hE : Nat.ble (fastMax s.bits s.maxDeg) E = true) :
    (d.tiers.map fun t => Max.max t.factor.exp t.deg).foldr Max.max 0 ≤ E :=
  le_trans hd.val_E_le (by have := Nat.ble_eq.mp hE; rwa [fastMax_eq_max] at this)

theorem vnleafCount_pol_val_list_le_pow_to (d : Pol) (s : VecNatSummary) (hd : VecNatPolLe d s) (E : ℕ)
    (hE : Nat.ble (Nat.add s.tiers (fastMax 19 (fastMax (Nat.add (fastSizeWide s.bits) 3)
      (Nat.add (Nat.add s.count (fastSizeWide s.maxCoordDeg)) 13)))) E = true) :
    QL.leafCount (d.tiers.map fun t => (t.factor.lead + 1, t.factor.exp, t.monos.map pol_spread)) ≤ 2 ^ E := by
  have h1 := hd.leafCount_pol_val_list_le
  have h2 := Nat.ble_eq.mp hE
  have hb := size_le_fastSizeWide s.bits
  have hm := size_le_fastSizeWide s.maxCoordDeg
  simp only [fastMax_eq_max, Nat.add_eq] at h2
  exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))

private theorem td_unary_ext_inr_vn (a b : (BinaryTree × Pol) × Pol) (d : ℕ) {B : ℕ}
    (ha : treeDepth a.1.1 ≤ B) (hb : treeDepth b.1.1 ≤ B)
    (hd : treeDepth (QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata d).1.1 ≤ B) :
    treeDepth (QL.Named.Library.Poly.QL.Poly.resize.xdata
      (QL.Named.Library.Poly.QL.Poly.un_add.xdata
        (QL.Named.Library.Poly.QL.Poly.weaken.xdata a)
        (QL.Named.Library.Poly.QL.Poly.un_mul.xdata
          (QL.Named.Library.Poly.QL.Poly.un_pow.xdata
            (QL.Named.Library.Poly.QL.Poly.resize.xdata
              (QL.Named.Library.Poly.QL.Poly.un_succ.xdata
                (QL.Named.Library.Poly.QL.Poly.un_leafCount.xdata
                  QL.Named.Library.Poly.QL.Poly.var.xdata))
              (QL.Named.Library.Poly.QL.PBd.add.xdata
                QL.Named.Library.Poly.QL.PBd.var.xdata
                (QL.Named.Library.Poly.QL.PBd.const.xdata 2))) d)
          (QL.Named.Library.Poly.QL.Poly.weaken.xdata
            (QL.Named.Library.Poly.QL.Poly.un_succ.xdata b))))
      (QL.Named.Library.Poly.QL.PBd.add.xdata
        (QL.Named.Library.Poly.QL.PBd.weaken.xdata a.2)
        (QL.Named.Library.Poly.QL.PBd.add.xdata
          (QL.Named.Library.Poly.QL.PBd.succ_mul.xdata
            (QL.Named.Library.Poly.QL.PBd.succ_pow.xdata
              QL.Named.Library.Poly.QL.PBd.var.xdata d)
            (QL.Named.Library.Poly.QL.PBd.weaken.xdata b.2))
          (QL.Named.Library.Poly.QL.PBd.const.xdata 2)))).1.1 ≤ B + 200 := by
  depth_core_param B

/-- Exact per-variable `treeDepth` step for `Ctx.Unary.ext` using exact `s.headDeg`. -/
theorem treeDepthOf_unary_ext_vn_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {s : VecNatSummary} {dH : ℕ}
    (hp : VecNatPolLe p s)
    (hh : ∀ q, VecNatPolLe q (vnExtArgCap s) → TreeDepthOf (h q) dH) :
    TreeDepthOf (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p)
      (Nat.add (fastMax dH (Nat.add (fastSizeWide s.headDeg) 105)) 200) := by
  refine ⟨?_⟩
  change treeDepth (PSum.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (fun _ => QL.Named.Library.Poly.QL.Poly.weaken.xdata
      (h ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) [])))))
    (fun _ => QL.Named.Library.Poly.QL.Poly.resize.xdata
      (QL.Named.Library.Poly.QL.Poly.un_add.xdata
        (QL.Named.Library.Poly.QL.Poly.weaken.xdata (h (p.side Tier.low)))
        (QL.Named.Library.Poly.QL.Poly.un_mul.xdata
          (QL.Named.Library.Poly.QL.Poly.un_pow.xdata vnUnaryExtHx
            (p.top fun x => (x.headD 0).deg))
          (QL.Named.Library.Poly.QL.Poly.weaken.xdata
            (QL.Named.Library.Poly.QL.Poly.un_succ.xdata (h (p.side Tier.high))))))
      _)
    (if unread : (p.top fun x => (x.headD 0).deg) = 0 then PSum.inl unread else PSum.inr unread)).1.1 ≤ _
  rw [fastMax_eq_max]; simp only [Nat.add_eq]
  split
  · dsimp only
    have hrec := (hh _ hp.of_ext_inl).le
    have hw : treeDepth (QL.Named.Library.Poly.QL.Poly.weaken.xdata
        (h ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) []))))).1.1 ≤
        max 7 (max 3 dH + 1) + 1 := by
      rw [xdata_poly_weaken_eq]; exact td_comp td_fst hrec
    omega
  · dsimp only
    have ha : treeDepth (h (p.side Tier.low)).1.1 ≤ dH := (hh _ hp.of_ext_low).le
    have hb : treeDepth (h (p.side Tier.high)).1.1 ≤ dH := (hh _ hp.of_ext_high).le
    have hd : treeDepth (QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata (p.top fun x => (x.headD 0).deg)).1.1 ≤
        fastSizeWide s.headDeg + 105 := by
      have hsz : (p.top fun x => (x.headD 0).deg).size ≤ fastSizeWide s.headDeg :=
        le_trans (Nat.size_le_size hp.top_headD_deg_le) (size_le_fastSizeWide s.headDeg)
      exact (treeDepth_un_pow_xcore_le (p.top fun x => (x.headD 0).deg)).trans (by omega)
    exact td_unary_ext_inr_vn (h (p.side Tier.low)) (h (p.side Tier.high))
      (p.top fun x => (x.headD 0).deg) (B := max dH (fastSizeWide s.headDeg + 105)) (by omega) (by omega) (by omega)

theorem treeDepthOf_unary_cons_vn_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {s : VecNatSummary} {dH : ℕ}
    (hp : VecNatPolLe p s)
    (hh : ∀ q, VecNatPolLe q (vnExtArgCap (vnConsSelfCap s)) → TreeDepthOf (h q) dH) :
    TreeDepthOf (QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata h p)
      (Nat.add (fastMax dH (Nat.add (fastSizeWide (vnConsSelfCap s).headDeg) 105)) 212) := by
  refine ⟨?_⟩
  change treeDepth (BinaryTree.comp
    QL.Named.Library.Poly.QL.Ctx.cons_le_ext.xdata.1.1
    (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h (p.subst Pol.self)).1.1) ≤ _
  have hsub : VecNatPolLe (p.subst Pol.self) (vnConsSelfCap s) := hp.of_subst_self
  have hext := (treeDepthOf_unary_ext_vn_at h (p.subst Pol.self) hsub hh).le
  have hcomp := td_comp td_cons_le_ext hext
  rw [fastMax_eq_max] at hcomp ⊢; simp only [Nat.add_eq] at hcomp ⊢; omega

theorem treeDepthOf_unary_polyU_le_vn_at
    (h : Pol → (BinaryTree × Pol) × Pol) (c : (BinaryTree × Pol) × (ℕ → Pol × Pol))
    (p : Pol) {s : VecNatSummary} {Dc dH : ℕ}
    (hc : treeDepth c.1.1 ≤ Dc) (hp : VecNatPolLe p s)
    (hh : ∀ q, VecNatPolLe q s → TreeDepthOf (h q) dH) :
    TreeDepthOf (QL.Named.Library.Poly.QL.PolyU.le.xdata (h p) c)
      (Nat.add (fastMax 7 (Nat.add (fastMax Dc dH) 1)) 1) := by
  refine ⟨?_⟩; rw [fastMax_eq_max, fastMax_eq_max]; exact td_comp hc (hh p hp).le

theorem treeDepthOf_unary_of_eq_vn {h1 h2 : Pol → (BinaryTree × Pol) × Pol} {s : VecNatSummary} {dOut : ℕ}
    (heq : h1 = h2) (hh : ∀ q, VecNatPolLe q s → TreeDepthOf (h2 q) dOut) :
    ∀ q, VecNatPolLe q s → TreeDepthOf (h1 q) dOut := heq ▸ hh

end QL.MLKEMn256
