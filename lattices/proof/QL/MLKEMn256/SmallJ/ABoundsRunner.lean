/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.FastRunner

/-!
# Single-Shot Zero-Duplication Wrapper for `SmallJ.ABounds`

Lives in a standalone module importing `FastRunner` so `MLKEMSmallJDepthBound.olean` stays cached.
Because `SmallJ.ABounds` has `5,739,653` live bindings of which `4,853,471` have `refCount == 1`
and only `886,182` have `refCount >= 2` (`< 2^20`), inlining single-use (`refCount == 1`) bindings
up to AST depth `maxDv = 64` (with zero node duplication!) collapses the entire proof to a single
`890,897`-`let` term (`< 2^20 = 1,048,576`) checked directly by the C++ kernel via `Lean.addDecl`.
-/

namespace QL.MLKEMn256

namespace ABoundsRunnerMeta

open Lean Meta DepthCoreMeta PolEvalMeta FastRunnerMeta

private partial def countFVars (counts : Std.HashMap FVarId Nat) (underBinder : Bool) (e : Expr) :
    Std.HashMap FVarId Nat :=
  if !e.hasFVar then counts
  else match e with
  | .fvar fid =>
    let prev := counts.getD fid 0
    if prev >= 2 then counts
    else counts.insert fid (if underBinder then 2 else prev + 1)
  | .app f a => countFVars (countFVars counts underBinder f) underBinder a
  | .lam _ d b _ => countFVars (countFVars counts underBinder d) true b
  | .forallE _ d b _ => countFVars (countFVars counts underBinder d) true b
  | .letE _ t v b _ => countFVars (countFVars (countFVars counts underBinder t) underBinder v) true b
  | .mdata _ b => countFVars counts underBinder b
  | .proj _ _ b => countFVars counts underBinder b
  | _ => counts

private partial def substInlinedDepth (inlineMap : Std.HashMap FVarId (Expr × Nat)) (e : Expr) :
    Expr × Nat :=
  if !e.hasFVar then (e, 0)
  else match e with
  | .fvar fid =>
    match inlineMap[fid]? with
    | some v => v
    | none => (e, 0)
  | .app f a =>
    let (f', df) := substInlinedDepth inlineMap f
    let (a', da) := substInlinedDepth inlineMap a
    (e.updateApp! f' a', max df da)
  | .lam _ d b _ =>
    let (d', dd) := substInlinedDepth inlineMap d
    let (b', db) := substInlinedDepth inlineMap b
    (e.updateLambdaE! d' b', max dd db)
  | .forallE _ d b _ =>
    let (d', dd) := substInlinedDepth inlineMap d
    let (b', db) := substInlinedDepth inlineMap b
    (e.updateForallE! d' b', max dd db)
  | .letE _ t v b _ =>
    let (t', dt) := substInlinedDepth inlineMap t
    let (v', dv) := substInlinedDepth inlineMap v
    let (b', db) := substInlinedDepth inlineMap b
    (e.updateLetE! t' v' b', max dt (max dv db))
  | .mdata _ b =>
    let (b', db) := substInlinedDepth inlineMap b
    (e.updateMData! b', db)
  | .proj _ _ b =>
    let (b', db) := substInlinedDepth inlineMap b
    (e.updateProj! b', db)
  | _ => (e, 0)

private partial def abstractFVars (idxOf : Std.HashMap FVarId Nat) (depth : Nat) (e : Expr) : Expr :=
  if !e.hasFVar then e
  else match e with
  | .fvar fid =>
    match idxOf[fid]? with
    | some idx => if idx < depth then .bvar (depth - 1 - idx) else e
    | none => e
  | .app f a => e.updateApp! (abstractFVars idxOf depth f) (abstractFVars idxOf depth a)
  | .lam _ d b _ => e.updateLambdaE! (abstractFVars idxOf depth d) (abstractFVars idxOf (depth + 1) b)
  | .forallE _ d b _ => e.updateForallE! (abstractFVars idxOf depth d) (abstractFVars idxOf (depth + 1) b)
  | .letE _ t v b _ => e.updateLetE! (abstractFVars idxOf depth t) (abstractFVars idxOf depth v) (abstractFVars idxOf (depth + 1) b)
  | .mdata _ b => e.updateMData! (abstractFVars idxOf depth b)
  | .proj _ _ b => e.updateProj! (abstractFVars idxOf depth b)
  | _ => e

/-- Single-shot zero-duplication `let` wrapper: inlines `refCount == 1` bindings up to AST depth
`maxDv` (no node-count cap, since single-use inlining duplicates zero nodes!). Verifies
`emitCnt < 1040000` before `abstractFVars` so Lean's `2^20` bound-variable limit is never hit. -/
def wrapLiveBindingsDepthOnly (entries : Array LetEntry) (body : Expr) (maxDv : Nat := 64) :
    MetaM (Expr × Nat × Nat) := do
  -- Backward liveness + exact refcount (clamped at 2; under-binder bumped to 2)
  let mut refCount : Std.HashMap FVarId Nat := countFVars {} false body
  let mut keptRev : Array LetEntry := #[]
  for i in [:entries.size] do
    let b := entries[entries.size - 1 - i]!
    if refCount.getD b.fvar 0 > 0 then
      keptRev := keptRev.push b
      refCount := countFVars (countFVars refCount false b.type) false b.val
  let liveCount := keptRev.size
  -- Forward pass: inline all `refCount == 1` bindings with `dv < maxDv`
  let mut inlineMap : Std.HashMap FVarId (Expr × Nat) := {}
  let mut emitted : Array LetEntry := #[]
  for j in [:liveCount] do
    let b := keptRev[liveCount - 1 - j]!
    let (ty', _) := substInlinedDepth inlineMap b.type
    let (val', dv) := substInlinedDepth inlineMap b.val
    if refCount.getD b.fvar 0 == 1 && dv < maxDv then
      inlineMap := inlineMap.insert b.fvar (val', dv + 1)
    else
      emitted := emitted.push { b with type := ty', val := val' }
  let (body', _) := substInlinedDepth inlineMap body
  let k := emitted.size
  if k >= 1040000 then
    throwError "wrapLiveBindingsDepthOnly: emitted={k} >= 1040000 (live={liveCount})"
  let mut idxOf : Std.HashMap FVarId Nat := {}
  for j in [:k] do
    idxOf := idxOf.insert emitted[j]!.fvar j
  let mut acc := abstractFVars idxOf k body'
  for revIdx in [:k] do
    let j := k - 1 - revIdx
    let b := emitted[j]!
    let ty'' := abstractFVars idxOf j b.type
    let val'' := abstractFVars idxOf j b.val
    acc := mkLet b.name ty'' val'' acc
  return (acc, liveCount, k)

open Elab Tactic in
elab "prove_smallJ_nat_pow_pair_abounds" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let .app (.app (.const ``And _) g1) g2 := gType.consumeMData
      | throwError "prove_smallJ_nat_pow_pair_abounds: expected `a ≤ 2 ^ E1 ∧ b ≤ 2 ^ E2`, got {gType}"
    let some (lhs1, rhs1) := matchLe? g1 | throwError "prove_smallJ_nat_pow_pair_abounds: bad g1"
    let some (lhs2, rhs2) := matchLe? g2 | throwError "prove_smallJ_nat_pow_pair_abounds: bad g2"
    let getExp (rhs : Expr) : Option Nat :=
      let rhsC := rhs.consumeMData
      if rhsC.getAppFn.isConstOf ``Nat.pow && rhsC.getAppNumArgs == 2 then natLit? rhsC.getAppArgs[1]!
      else if rhsC.getAppFn.isConstOf ``HPow.hPow && rhsC.getAppNumArgs == 6 then natLit? rhsC.getAppArgs[5]!
      else none
    let some eT1 := getExp rhs1 | throwError "prove_smallJ_nat_pow_pair_abounds: rhs1 not 2^E: {rhs1}"
    let some eT2 := getExp rhs2 | throwError "prove_smallJ_nat_pow_pair_abounds: rhs2 not 2^E: {rhs2}"
    withFastPairHook do
      let t0 ← IO.monoMsNow
      let (e1, e2, nEntries, nPol, nSubst, nPair, fullPf, liveCnt, emitCnt) ← do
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
        traceLog s!"[abounds] walk done in {t1 - t0} ms: E1={e1}, E2={e2}, entries={nEntries}, polNodes={nPol}, substNodes={nSubst}, pairCache={nPair}"
        if e1 > eT1 then throwError "prove_smallJ_nat_pow_pair_abounds: E1={e1} > target {eT1}"
        if e2 > eT2 then throwError "prove_smallJ_nat_pow_pair_abounds: E2={e2} > target {eT2}"
        let pf1' := if e1 == eT1 then pf1 else mkApp5 (mkConst ``nat_le_pow_mono) lhs1 (mkNatLit e1) (mkNatLit eT1) pf1 (mkNatLeProof e1 eT1)
        let pf2' := if e2 == eT2 then pf2 else mkApp5 (mkConst ``nat_le_pow_mono) lhs2 (mkNatLit e2) (mkNatLit eT2) pf2 (mkNatLeProof e2 eT2)
        let pairPf := mkApp4 (mkConst ``And.intro) g1 g2 pf1' pf2'
        let (fullPf, liveCnt, emitCnt) ← wrapLiveBindingsDepthOnly entries pairPf 64
        let t2 ← IO.monoMsNow
        traceLog s!"[abounds] wrapLiveBindingsDepthOnly done in {t2 - t1} ms: live={liveCnt}, emitted={emitCnt} (handing to kernel)..."
        pure (e1, e2, nEntries, nPol, nSubst, nPair, fullPf, liveCnt, emitCnt)
      let t3 ← IO.monoMsNow
      let auxName ← Lean.mkAuxDeclName (kind := `_smallJ_ab_final)
      Lean.addDecl (Declaration.thmDecl {
        name := auxName
        levelParams := []
        type := gType
        value := fullPf
      })
      let t4 ← IO.monoMsNow
      traceLog s!"[abounds] final Lean.addDecl ({auxName}) KERNEL OK in {t4 - t3} ms!"
      logInfo m!"prove_smallJ_nat_pow_pair_abounds: computed E1 = {e1} (target {eT1}), E2 = {e2} (target {eT2}), entries={nEntries}, live={liveCnt}, emitted={emitCnt}, polNodes={nPol}, substNodes={nSubst}, pairCache={nPair}"
      goal.assign (mkConst auxName)

end ABoundsRunnerMeta

end QL.MLKEMn256
