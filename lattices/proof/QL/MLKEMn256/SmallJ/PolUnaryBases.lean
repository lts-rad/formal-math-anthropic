/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.PolEval
import QL.MLKEMn256.SmallJ.CapBounds

/-!
# Compositional `LogPolLe` Bounds for the `Ctx.Unary` Base Constructors

Proves O(1), side-condition-free, bignum-free `LogPolLe` bounds for both `.1.2` and `.2` of:
1. `QL.Poly.un_const.xcore.xdata c` (given `c ≤ 2 ^ ec`)
2. `QL.Ctx.Unary.of_sz.xdata d₀ p` (given `LogPolLe` on `d₀` and `p`)
3. `unary_dgsPars.xdata p` (given `LogPolLe` on `p`)
4. `QL.Poly.pol_val.xcore.xdata d` and `PolyU.of_bd (Three.binary hx hy hz d)` (given `LogPolLe` on `hx, hy, hz, d`)

Together with `SmallJ.PolExtStep`, this eliminates the `3^L` branching explosion inside
`PolEvalMeta` across nested `Ctx.Unary.{ext, cons, sub}` stacks.
-/

namespace QL.MLKEMn256

open QL QL.BinaryTree

/-! ## 1. Helper Tactic for Closed `LogPolLe` Constants -/

section ClosedLogPolTactic

open Lean Meta Elab Tactic DepthCoreMeta PolEvalMeta

elab "prove_closed_log_pol" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let .app (.app (.const ``LogPolLe _) pExpr) sTarget := gType.consumeMData
      | throwError "prove_closed_log_pol: expected `LogPolLe P ls`, got {gType}"
    let ((ls, pf), stP) ← (proveLogPol pExpr).run {}
    let fullPf := DepthCoreMeta.wrapLiveBindings stP.entries pf
    let sComputed := mkLogSummaryExpr ls
    if !(← isDefEq sComputed sTarget) then
      throwError "prove_closed_log_pol: computed {repr ls}, target {sTarget}"
    goal.assign fullPf

end ClosedLogPolTactic

/-! ## 2. Closed `.xcore` Summaries (Verified in Milliseconds) -/

private theorem lpol_of_bd_xcore_12 :
    LogPolLe QL.Named.Library.Poly.QL.PolyU.of_bd.xcore.xdata.1.2 ⟨160, 16, 90, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_of_bd_xcore_2 :
    LogPolLe QL.Named.Library.Poly.QL.PolyU.of_bd.xcore.xdata.2 ⟨27, 5, 7, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_nat_mul_xcore_12 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.nat_mul.xcore.xdata.1.2 ⟨248, 18, 186, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_nat_mul_xcore_2 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.nat_mul.xcore.xdata.2 ⟨11, 3, 1, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_nat_pow_xcore_12 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.nat_pow.xcore.xdata.1.2 ⟨316, 15, 230, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_nat_pow_xcore_2 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.nat_pow.xcore.xdata.2 ⟨24, 5, 6, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_nat_sub_xcore_12 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.nat_sub.xcore.xdata.1.2 ⟨167, 18, 91, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_nat_sub_xcore_2 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.nat_sub.xcore.xdata.2 ⟨27, 5, 8, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_nat_succ_xcore_12 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.nat_succ.xcore.xdata.1.2 ⟨137, 16, 90, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_nat_succ_xcore_2 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.nat_succ.xcore.xdata.2 ⟨11, 2, 1, 256, 3⟩ := by
  prove_closed_log_pol

elab "polyU_count_xcore_xdata" : term =>
  pure <| Lean.mkConst <|
    Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr
      (Lean.Name.mkNum `QL.Named.Library.Poly.QL.priv.QL.Data.Number.Binary 0) "QL") "PolyU") "count") "xcore") "xdata"

private theorem lpol_polyU_count_xcore_12 :
    LogPolLe polyU_count_xcore_xdata.1.2 ⟨199, 14, 131, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_polyU_count_xcore_2 :
    LogPolLe polyU_count_xcore_xdata.2 ⟨13, 2, 2, 256, 3⟩ := by
  prove_closed_log_pol

elab "dgs_polyU_budget_xdata" : term =>
  pure <| Lean.mkConst <|
    Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr
      (Lean.Name.mkNum `QL.Named.Shared.Reports.QL.priv.QL.P01.Dense.Gauss 0) "QL") "polyU_budget") "xdata"

elab "dgs_poly_dgsPars_xdata" : term =>
  pure <| Lean.mkConst <|
    Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr
      (Lean.Name.mkNum `QL.Named.Shared.Reports.QL.priv.QL.P01.Dense.Gauss 0) "QL") "poly_dgsPars") "xdata"

private theorem lpol_dgs_budget_12 :
    LogPolLe dgs_polyU_budget_xdata.1.2 ⟨378, 2, 285, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_dgs_budget_2 :
    LogPolLe dgs_polyU_budget_xdata.2 ⟨163, 2, 71, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_dgs_pars_size_12 :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.fst.xdata
      (QL.Named.Library.Poly.QL.Poly.snd.xdata
        (QL.Named.Library.Poly.QL.Poly.snd.xdata dgs_poly_dgsPars_xdata))).1.2 ⟨13, 0, 0, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_dgs_pars_size_2 :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.fst.xdata
      (QL.Named.Library.Poly.QL.Poly.snd.xdata
        (QL.Named.Library.Poly.QL.Poly.snd.xdata dgs_poly_dgsPars_xdata))).2 ⟨9, 2, 2, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_const_two_12 :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata (2 : ℕ)).1.2 ⟨4, 0, 0, 0, 1⟩ := by
  prove_closed_log_pol

private theorem lpol_const_two_2 :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata (2 : ℕ)).2 ⟨4, 0, 0, 0, 1⟩ := by
  prove_closed_log_pol

private theorem lpol_const_one_12 :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata (1 : ℕ)).1.2 ⟨4, 0, 0, 0, 1⟩ := by
  prove_closed_log_pol

private theorem lpol_const_one_2 :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata (1 : ℕ)).2 ⟨4, 0, 0, 0, 1⟩ := by
  prove_closed_log_pol

/-! ## 3. Core Combinator `LogPolLe` Lemmas -/

theorem LogPolLe.mono_max_left {P : Pol} {s t : LogSummary} (h : LogPolLe P s) :
    LogPolLe P (LogSummary.max s t) :=
  h.mono (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _)

theorem LogPolLe.mono_max_right {P : Pol} {s t : LogSummary} (h : LogPolLe P t) :
    LogPolLe P (LogSummary.max s t) :=
  h.mono (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _)

private theorem lpol_const_small (n : ℕ) (hn : n ≤ 63) :
    LogPolLe (Pol.one (Factor.above (n + 1) 0) []) ⟨4, 0, 0, 0, 1⟩ := by
  refine LogPolLe.of_one (factor_above_lead_lt _ _) ?_ (by simp) (fun _ h => by cases h)
  have h1 := factor_bits_above_le (n + 1) 0
  have h2 : (n + 1).size ≤ 7 := Nat.size_le.mpr (by omega)
  have h3 : (2 : ℕ) ^ 4 = 16 := by decide
  omega

private theorem lpol_above_pow {n e : ℕ} (hn : n ≤ 2 ^ e) :
    LogPolLe (Pol.one (Factor.above (n + 1) 0) []) ⟨(e + 4).size, 0, 0, 0, 1⟩ :=
  LogPolLe.of_one_above_le_pow hn

private theorem lpol_bare_12 :
    LogPolLe QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata.1.2 ⟨4, 0, 0, 0, 1⟩ := by
  prove_closed_log_pol

private theorem lsubst_bare (w : ℕ) :
    LogSubstLe QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata.2 w ⟨0, 0, 0, 0, 1⟩ :=
  LogSubstLe.of_const w LogPolLe.of_one_1_nil LogPolLe.of_one_1_nil

def lGive12Cap (sf sa : LogSummary) : LogSummary :=
  lAddCap (lAddCap sf sa) ⟨4, 0, 0, 0, 1⟩

private theorem lpol_give_12 {f : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {a : (BinaryTree × Pol) × Pol}
    {sf sa : LogSummary} (hf : LogPolLe f.1.2 sf) (ha : LogPolLe a.1.2 sa) :
    LogPolLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata f a).1.2 (lGive12Cap sf sa) :=
  (hf.of_add ha).of_add (lpol_const_small 3 (by decide))

private theorem lsubst_give {f : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {a : (BinaryTree × Pol) × Pol}
    {w : ℕ} {sf sa : LogSummary} (hf : LogSubstLe f.2 (Max.max w 1) sf) (ha : LogPolLe a.2 sa) :
    LogSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata f a).2 w (lConsCap sa sf) :=
  LogSubstLe.of_cons ha hf

private theorem lsubst_allow {f : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {p : Pol}
    {w : ℕ} {sf sp : LogSummary} (hf : LogSubstLe f.2 (Max.max w 1) sf) (hp : LogPolLe p sp) :
    LogSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.allow.xdata f p).2 w (lConsCap sp sf) :=
  LogSubstLe.of_cons hp hf

def lPolyLe12Cap (sx12 sc12 sc2 : LogSummary) : LogSummary :=
  lAddCap (lAddCap sc12 (lSubstCap sx12 sc2)) ⟨4, 0, 0, 0, 1⟩

private theorem lpol_poly_le_12 {x : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {sx sc1 sc2 : LogSummary}
    (hx : LogPolLe x.1.2 sx) (hc1 : LogPolLe c.1.2 sc1) (hc2 : LogSubstLe c.2 sx.width sc2) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.le.xdata x c).1.2 (lPolyLe12Cap sx sc1 sc2) :=
  (hc1.of_add (hx.of_subst hc2)).of_add (lpol_const_small 1 (by decide))

private theorem lpol_poly_le_2 {x : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {sx sc2 : LogSummary}
    (hx : LogPolLe x.2 sx) (hc2 : LogSubstLe c.2 sx.width sc2) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.le.xdata x c).2 (lSubstCap sx sc2) :=
  hx.of_subst hc2

def lOfBd12Cap (sa12 sa2 sb : LogSummary) : LogSummary :=
  let sc12 := lGive12Cap ⟨4, 0, 0, 0, 1⟩ sa12
  let sc2 := lConsCap sa2 (lConsCap sb ⟨0, 0, 0, 0, 1⟩)
  lPolyLe12Cap ⟨160, 16, 90, 256, 3⟩ sc12 sc2

def lOfBd2Cap (sa2 sb : LogSummary) : LogSummary :=
  let sc2 := lConsCap sa2 (lConsCap sb ⟨0, 0, 0, 0, 1⟩)
  lSubstCap ⟨27, 5, 7, 256, 3⟩ sc2

theorem lpol_of_bd {a : (BinaryTree × Pol) × Pol} {b : Pol} {sa12 sa2 sb : LogSummary}
    (ha1 : LogPolLe a.1.2 sa12) (ha2 : LogPolLe a.2 sa2) (hb : LogPolLe b sb) :
    LogPolLe (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata a b).1.2 (lOfBd12Cap sa12 sa2 sb) ∧
    LogPolLe (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata a b).2 (lOfBd2Cap sa2 sb) := by
  have hc1 : LogPolLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.allow.xdata QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata b) a).1.2
      (lGive12Cap ⟨4, 0, 0, 0, 1⟩ sa12) := lpol_give_12 lpol_bare_12 ha1
  have hc2 : ∀ w, LogSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.allow.xdata QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata b) a).2 w
      (lConsCap sa2 (lConsCap sb ⟨0, 0, 0, 0, 1⟩)) :=
    fun w => lsubst_give (lsubst_allow (lsubst_bare _) hb) ha2
  exact ⟨lpol_poly_le_12 lpol_of_bd_xcore_12 hc1 (hc2 _),
         lpol_poly_le_2 lpol_of_bd_xcore_2 (hc2 _)⟩

def lNatBin12Cap (sx12 sa12 sa2 sb12 sb2 : LogSummary) : LogSummary :=
  let sc12 := lGive12Cap (lGive12Cap ⟨4, 0, 0, 0, 1⟩ sa12) sb12
  let sc2 := lConsCap sb2 (lConsCap sa2 ⟨0, 0, 0, 0, 1⟩)
  lPolyLe12Cap sx12 sc12 sc2

def lNatBin2Cap (sx2 sa2 sb2 : LogSummary) : LogSummary :=
  let sc2 := lConsCap sb2 (lConsCap sa2 ⟨0, 0, 0, 0, 1⟩)
  lSubstCap sx2 sc2

theorem lpol_nat_mul {a b : (BinaryTree × Pol) × Pol} {sa12 sa2 sb12 sb2 : LogSummary}
    (ha1 : LogPolLe a.1.2 sa12) (ha2 : LogPolLe a.2 sa2)
    (hb1 : LogPolLe b.1.2 sb12) (hb2 : LogPolLe b.2 sb2) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.nat_mul.xdata a b).1.2
      (lNatBin12Cap ⟨248, 18, 186, 256, 3⟩ sa12 sa2 sb12 sb2) ∧
    LogPolLe (QL.Named.Library.Poly.QL.Poly.nat_mul.xdata a b).2
      (lNatBin2Cap ⟨11, 3, 1, 256, 3⟩ sa2 sb2) := by
  have hc1 := lpol_give_12 (lpol_give_12 lpol_bare_12 ha1) hb1
  have hc2 : ∀ w, LogSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata a) b).2 w
      (lConsCap sb2 (lConsCap sa2 ⟨0, 0, 0, 0, 1⟩)) :=
    fun w => lsubst_give (lsubst_give (lsubst_bare _) ha2) hb2
  exact ⟨lpol_poly_le_12 lpol_nat_mul_xcore_12 hc1 (hc2 _),
         lpol_poly_le_2 lpol_nat_mul_xcore_2 (hc2 _)⟩

-- Note: `nat_pow.xdata a b` passes `b` first then `a` into `Ctx.Le.give`!
theorem lpol_nat_pow {a b : (BinaryTree × Pol) × Pol} {sa12 sa2 sb12 sb2 : LogSummary}
    (ha1 : LogPolLe a.1.2 sa12) (ha2 : LogPolLe a.2 sa2)
    (hb1 : LogPolLe b.1.2 sb12) (hb2 : LogPolLe b.2 sb2) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.nat_pow.xdata a b).1.2
      (lNatBin12Cap ⟨316, 15, 230, 256, 3⟩ sb12 sb2 sa12 sa2) ∧
    LogPolLe (QL.Named.Library.Poly.QL.Poly.nat_pow.xdata a b).2
      (lNatBin2Cap ⟨24, 5, 6, 256, 3⟩ sb2 sa2) := by
  have hc1 := lpol_give_12 (lpol_give_12 lpol_bare_12 hb1) ha1
  have hc2 : ∀ w, LogSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata b) a).2 w
      (lConsCap sa2 (lConsCap sb2 ⟨0, 0, 0, 0, 1⟩)) :=
    fun w => lsubst_give (lsubst_give (lsubst_bare _) hb2) ha2
  exact ⟨lpol_poly_le_12 lpol_nat_pow_xcore_12 hc1 (hc2 _),
         lpol_poly_le_2 lpol_nat_pow_xcore_2 (hc2 _)⟩

theorem lpol_nat_sub {a b : (BinaryTree × Pol) × Pol} {sa12 sa2 sb12 sb2 : LogSummary}
    (ha1 : LogPolLe a.1.2 sa12) (ha2 : LogPolLe a.2 sa2)
    (hb1 : LogPolLe b.1.2 sb12) (hb2 : LogPolLe b.2 sb2) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.nat_sub.xdata a b).1.2
      (lNatBin12Cap ⟨167, 18, 91, 256, 3⟩ sa12 sa2 sb12 sb2) ∧
    LogPolLe (QL.Named.Library.Poly.QL.Poly.nat_sub.xdata a b).2
      (lNatBin2Cap ⟨27, 5, 8, 256, 3⟩ sa2 sb2) := by
  have hc1 := lpol_give_12 (lpol_give_12 lpol_bare_12 ha1) hb1
  have hc2 : ∀ w, LogSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata a) b).2 w
      (lConsCap sb2 (lConsCap sa2 ⟨0, 0, 0, 0, 1⟩)) :=
    fun w => lsubst_give (lsubst_give (lsubst_bare _) ha2) hb2
  exact ⟨lpol_poly_le_12 lpol_nat_sub_xcore_12 hc1 (hc2 _),
         lpol_poly_le_2 lpol_nat_sub_xcore_2 (hc2 _)⟩

def lNatUn12Cap (sx12 sa12 sa2 : LogSummary) : LogSummary :=
  let sc12 := lGive12Cap ⟨4, 0, 0, 0, 1⟩ sa12
  let sc2 := lConsCap sa2 ⟨0, 0, 0, 0, 1⟩
  lPolyLe12Cap sx12 sc12 sc2

def lNatUn2Cap (sx2 sa2 : LogSummary) : LogSummary :=
  let sc2 := lConsCap sa2 ⟨0, 0, 0, 0, 1⟩
  lSubstCap sx2 sc2

theorem lpol_nat_succ {a : (BinaryTree × Pol) × Pol} {sa12 sa2 : LogSummary}
    (ha1 : LogPolLe a.1.2 sa12) (ha2 : LogPolLe a.2 sa2) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata a).1.2
      (lNatUn12Cap ⟨137, 16, 90, 256, 3⟩ sa12 sa2) ∧
    LogPolLe (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata a).2
      (lNatUn2Cap ⟨11, 2, 1, 256, 3⟩ sa2) := by
  have hc1 := lpol_give_12 lpol_bare_12 ha1
  have hc2 : ∀ w, LogSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata a).2 w (lConsCap sa2 ⟨0, 0, 0, 0, 1⟩) :=
    fun w => lsubst_give (lsubst_bare _) ha2
  exact ⟨lpol_poly_le_12 lpol_nat_succ_xcore_12 hc1 (hc2 _),
         lpol_poly_le_2 lpol_nat_succ_xcore_2 (hc2 _)⟩

theorem lpol_toPoly_12 {a : (BinaryTree × Pol) × Pol} {sa12 sa2 : LogSummary}
    (ha1 : LogPolLe a.1.2 sa12) (ha2 : LogPolLe a.2 sa2) :
    LogPolLe (QL.Named.Library.Poly.QL.PolyU.toPoly.xdata a).1.2
      (lNatUn12Cap ⟨199, 14, 131, 256, 3⟩ sa12 sa2) := by
  have hc1 := lpol_give_12 lpol_bare_12 ha1
  have hc2 : ∀ w, LogSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata a).2 w (lConsCap sa2 ⟨0, 0, 0, 0, 1⟩) :=
    fun w => lsubst_give (lsubst_bare _) ha2
  exact lpol_poly_le_12 lpol_polyU_count_xcore_12 hc1 (hc2 _)

def lPBdMulCap (s t : LogSummary) : LogSummary :=
  LogSummary.max (LogSummary.max s t) (lMulCap s t)

private theorem lpol_pbd_mul_le {P Q : Pol} {s t : LogSummary}
    (hP : LogPolLe P s) (hQ : LogPolLe Q t) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.mul.xdata P Q) (lPBdMulCap s t) := by
  change LogPolLe (if P.isOne then P else if Q.isOne then Q else P.mul Q) _
  split
  · exact hP.mono_max_left.mono_max_left
  · split
    · exact hQ.mono_max_right.mono_max_left
    · exact (hP.of_mul hQ).mono_max_right

def lToPoly2Cap (sa2 : LogSummary) : LogSummary :=
  lAddCap (lPBdMulCap ⟨4, 0, 0, 0, 1⟩ (lLgCap sa2)) ⟨4, 0, 0, 0, 1⟩

theorem lpol_toPoly_2 {a : (BinaryTree × Pol) × Pol} {sa2 : LogSummary}
    (ha2 : LogPolLe a.2 sa2) :
    LogPolLe (QL.Named.Library.Poly.QL.PolyU.toPoly.xdata a).2 (lToPoly2Cap sa2) := by
  have h2 : LogPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata 2) ⟨4, 0, 0, 0, 1⟩ := lpol_const_small 2 (by decide)
  have h3 : LogPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata 3) ⟨4, 0, 0, 0, 1⟩ := lpol_const_small 3 (by decide)
  exact (lpol_pbd_mul_le h2 ha2.of_lg).of_add h3

def lConstNat12Cap : LogSummary := ⟨4, 0, 0, 0, 1⟩

def lConstNat2Cap (ec : ℕ) : LogSummary :=
  ⟨(ec + 6).size, 0, 0, 0, 1⟩

private theorem lpol_const_nat {c ec : ℕ} (hc : c ≤ 2 ^ ec) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata c).1.2 lConstNat12Cap ∧
    LogPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata c).2 (lConstNat2Cap ec) := by
  have hsz : (QL.enc c).size ≤ 2 ^ (ec + 2) := leafCount_nat_le_pow hc
  have h1 : LogPolLe (Pol.one (Factor.above ((QL.enc c).size + 1) 0) []) ⟨(ec + 6).size, 0, 0, 0, 1⟩ :=
    LogPolLe.of_one_above_le_pow hsz
  have h2 : LogPolLe (Pol.one (Factor.above (1 + 1) 0) []) ⟨4, 0, 0, 0, 1⟩ := lpol_const_small 1 (by decide)
  exact ⟨h2, h1⟩

private theorem lpol_const_mod64 (c : ℕ) :
    LogPolLe (unConstBr0 c).1.2 ⟨4, 0, 0, 0, 1⟩ ∧
    LogPolLe (unConstBr0 c).2 ⟨7, 0, 0, 0, 1⟩ := by
  have hsz : (QL.enc (QL.UnaryNumber.mk (c % 64))).size ≤ 2 ^ 63 := leafCount_unaryNumber_mod64_le_pow c
  have h1 : LogPolLe (Pol.one (Factor.above ((QL.enc (QL.UnaryNumber.mk (c % 64))).size + 1) 0) []) ⟨(63 + 4).size, 0, 0, 0, 1⟩ :=
    LogPolLe.of_one_above_le_pow hsz
  have h1' : LogPolLe (Pol.one (Factor.above ((QL.enc (QL.UnaryNumber.mk (c % 64))).size + 1) 0) []) ⟨7, 0, 0, 0, 1⟩ :=
    h1.mono (by decide) (le_refl _) (le_refl _) (le_refl _) (le_refl _)
  have h2 : LogPolLe (Pol.one (Factor.above (1 + 1) 0) []) ⟨4, 0, 0, 0, 1⟩ := lpol_const_small 1 (by decide)
  exact ⟨h2, h1'⟩

def lUnConstXCore12Cap (ec : ℕ) : LogSummary :=
  LogSummary.max ⟨4, 0, 0, 0, 1⟩
    (lOfBd12Cap lConstNat12Cap (lConstNat2Cap ec) ⟨(ec + 4).size, 0, 0, 0, 1⟩)

def lUnConstXCore2Cap (ec : ℕ) : LogSummary :=
  LogSummary.max ⟨7, 0, 0, 0, 1⟩
    (lOfBd2Cap (lConstNat2Cap ec) ⟨(ec + 4).size, 0, 0, 0, 1⟩)

theorem lpol_un_const_xcore {c ec : ℕ} (hc : c ≤ 2 ^ ec) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata c).1.2 (lUnConstXCore12Cap ec) ∧
    LogPolLe (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata c).2 (lUnConstXCore2Cap ec) := by
  have h0 := lpol_const_mod64 c
  have hcn := lpol_const_nat hc
  have hbd : LogPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata c) ⟨(ec + 4).size, 0, 0, 0, 1⟩ :=
    lpol_above_pow hc
  have h1 := lpol_of_bd hcn.1 hcn.2 hbd
  exact ⟨LogPolLe.of_un_const_12 c h0.1 h1.1, LogPolLe.of_un_const_2 c h0.2 h1.2⟩

def lUnConst12Cap (ec : ℕ) : LogSummary :=
  lPolyLe12Cap (lUnConstXCore12Cap ec) ⟨4, 0, 0, 0, 1⟩ ⟨0, 0, 0, 0, 1⟩

def lUnConst2Cap (ec : ℕ) : LogSummary :=
  lSubstCap (lUnConstXCore2Cap ec) ⟨0, 0, 0, 0, 1⟩

theorem lpol_un_const {c ec : ℕ} (hc : c ≤ 2 ^ ec) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.un_const.xdata c).1.2 (lUnConst12Cap ec) ∧
    LogPolLe (QL.Named.Library.Poly.QL.Poly.un_const.xdata c).2 (lUnConst2Cap ec) := by
  have hx := lpol_un_const_xcore hc
  exact ⟨lpol_poly_le_12 hx.1 lpol_bare_12 (lsubst_bare _),
         lpol_poly_le_2 hx.2 (lsubst_bare _)⟩

/-! ## 3b. Monotonicity Helpers for `PolUnaryBases` Combinator Caps -/

private theorem lGive12Cap_le_mono {sf sa sf' sa' : LogSummary}
    (hf : sf.Le sf') (ha : sa.Le sa') (htf : sf'.tiers ≤ 3) (hta : sa'.tiers ≤ 3) :
    (lGive12Cap sf sa).Le
      ⟨max sf'.eb sa'.eb + 26, max sf'.width sa'.width, max sf'.ed sa'.ed, max (max sf'.count sa'.count) 256, 3⟩ := by
  have h1 := lAddCap_le_mono hf ha htf hta
  have h2 := lAddCap_le_mono h1 (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl (by decide)
  dsimp only [lGive12Cap]
  refine h2.trans (by constructor <;> (dsimp only []; omega))

private theorem lPolyLe12Cap_le_mono {sx sc1 sc2 sx' sc1' sc2' : LogSummary}
    (hx : sx.Le sx') (h1 : sc1.Le sc1') (h2 : sc2.Le sc2')
    (htx : sx'.tiers ≤ 3) (ht1 : sc1'.tiers ≤ 3) (ht2 : sc2'.tiers ≤ 3) :
    (lPolyLe12Cap sx sc1 sc2).Le
      ⟨max sc1'.eb (max sx'.eb (sx'.width / 4 + sx'.ed + max sc2'.eb (sc2'.width / 4 + sc2'.ed) + sx'.count / 4)) + 64,
       max sc1'.width sc2'.width,
       max sc1'.ed (sx'.width / 4 + sx'.ed + sc2'.ed + 6),
       max (max sc1'.count (max sc2'.count (2 * sc2'.width))) 256,
       3⟩ := by
  have hsub := lSubstCap_le_mono hx h2 htx ht2
  have ha1 := lAddCap_le_mono h1 hsub ht1 le_rfl
  have ha2 := lAddCap_le_mono ha1 (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl (by decide)
  dsimp only [lPolyLe12Cap]
  refine ha2.trans (by constructor <;> (dsimp only []; omega))

private theorem lOfBd12Cap_le_mono {sa12 sa2 sb sa12' sa2' sb' : LogSummary}
    (h12 : sa12.Le sa12') (h2 : sa2.Le sa2') (hb : sb.Le sb')
    (ht12 : sa12'.tiers ≤ 3) (ht2 : sa2'.tiers ≤ 3) (htb : sb'.tiers ≤ 3) :
    (lOfBd12Cap sa12 sa2 sb).Le
      ⟨max sa12'.eb (max (max sa2'.eb sb'.eb) (max sa2'.width sb'.width / 4 + max sa2'.ed sb'.ed)) + 250,
       max sa12'.width (max sa2'.width sb'.width),
       max sa12'.ed (max sa2'.ed sb'.ed + 100),
       max (max sa12'.count (max (max sa2'.count sb'.count) (2 * max sa2'.width sb'.width))) 256,
       3⟩ := by
  have hc12 := (lGive12Cap_le_mono (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) h12 (by decide) ht12).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨sa12'.eb + 30, sa12'.width, sa12'.ed, max sa12'.count 256, 3⟩)
  have hc2a := lConsCap_le_mono hb (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) htb (by decide)
  have hc2 := (lConsCap_le_mono h2 hc2a ht2 le_rfl).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨max sa2'.eb sb'.eb + 22, max sa2'.width sb'.width, max sa2'.ed sb'.ed, max (max sa2'.count sb'.count) 256, 3⟩)
  have hp := lPolyLe12Cap_le_mono (LogSummary.Le.refl ⟨160, 16, 90, 256, 3⟩) hc12 hc2 le_rfl le_rfl le_rfl
  dsimp only [lOfBd12Cap]
  refine hp.trans ?_
  clear hc12 hc2a hc2 hp
  set eb2G := max sa2'.eb sb'.eb
  set w2G := max sa2'.width sb'.width
  set ed2G := max sa2'.ed sb'.ed
  set c2G := max sa2'.count sb'.count
  clear_value eb2G w2G ed2G c2G
  constructor <;> (dsimp only []; omega)

private theorem lOfBd2Cap_le_mono {sa2 sb sa2' sb' : LogSummary}
    (h2 : sa2.Le sa2') (hb : sb.Le sb') (ht2 : sa2'.tiers ≤ 3) (htb : sb'.tiers ≤ 3) :
    (lOfBd2Cap sa2 sb).Le
      ⟨max (max sa2'.eb sb'.eb) (max sa2'.width sb'.width / 4 + max sa2'.ed sb'.ed) + 135,
       max sa2'.width sb'.width,
       max sa2'.ed sb'.ed + 14,
       max (max (max sa2'.count sb'.count) (2 * max sa2'.width sb'.width)) 256,
       3⟩ := by
  have hc2a := lConsCap_le_mono hb (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) htb (by decide)
  have hc2 := lConsCap_le_mono h2 hc2a ht2 le_rfl
  have hs := lSubstCap_le_mono (LogSummary.Le.refl ⟨27, 5, 7, 256, 3⟩) hc2 le_rfl le_rfl
  dsimp only [lOfBd2Cap]
  refine hs.trans (by constructor <;> (dsimp only []; omega))

private theorem lNatUn12Cap_le_mono {sx12 sa12 sa2 sx12' sa12' sa2' : LogSummary}
    (hx : sx12.Le sx12') (h12 : sa12.Le sa12') (h2 : sa2.Le sa2')
    (htx : sx12'.tiers ≤ 3) (ht12 : sa12'.tiers ≤ 3) (ht2 : sa2'.tiers ≤ 3) :
    (lNatUn12Cap sx12 sa12 sa2).Le
      ⟨max (sa12'.eb + 30) (max sx12'.eb (sx12'.width / 4 + sx12'.ed + max (sa2'.eb + 11) (sa2'.width / 4 + sa2'.ed) + sx12'.count / 4)) + 64,
       max sa12'.width sa2'.width,
       max sa12'.ed (sx12'.width / 4 + sx12'.ed + sa2'.ed + 6),
       max (max sa12'.count (max sa2'.count (2 * sa2'.width))) 256,
       3⟩ := by
  have hc12 := lGive12Cap_le_mono (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) h12 (by decide) ht12
  have hc2 := lConsCap_le_mono h2 (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) ht2 (by decide)
  have hp := lPolyLe12Cap_le_mono hx hc12 hc2 htx le_rfl le_rfl
  dsimp only [lNatUn12Cap]
  refine hp.trans (by constructor <;> (dsimp only []; omega))

private theorem lNatUn2Cap_le_mono {sx2 sa2 sx2' sa2' : LogSummary}
    (hx : sx2.Le sx2') (h2 : sa2.Le sa2') (htx : sx2'.tiers ≤ 3) (ht2 : sa2'.tiers ≤ 3) :
    (lNatUn2Cap sx2 sa2).Le
      ⟨max sx2'.eb (sx2'.width / 4 + sx2'.ed + max (sa2'.eb + 11) (sa2'.width / 4 + sa2'.ed) + sx2'.count / 4) + 38,
       sa2'.width,
       sx2'.width / 4 + sx2'.ed + sa2'.ed + 6,
       max (max sa2'.count (2 * sa2'.width)) 256,
       3⟩ := by
  have hc2 := lConsCap_le_mono h2 (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) ht2 (by decide)
  have hs := lSubstCap_le_mono hx hc2 htx le_rfl
  dsimp only [lNatUn2Cap]
  refine hs.trans (by constructor <;> (dsimp only []; omega))

private theorem lNatBin12Cap_le_mono {sx12 sa12 sa2 sb12 sb2 sx12' sa12' sa2' sb12' sb2' : LogSummary}
    (hx : sx12.Le sx12') (ha1 : sa12.Le sa12') (ha2 : sa2.Le sa2') (hb1 : sb12.Le sb12') (hb2 : sb2.Le sb2')
    (htx : sx12'.tiers ≤ 3) (hta1 : sa12'.tiers ≤ 3) (hta2 : sa2'.tiers ≤ 3) (htb1 : sb12'.tiers ≤ 3) (htb2 : sb2'.tiers ≤ 3) :
    (lNatBin12Cap sx12 sa12 sa2 sb12 sb2).Le
      ⟨max (max sa12'.eb sb12'.eb + 56) (max sx12'.eb (sx12'.width / 4 + sx12'.ed + max (max sa2'.eb sb2'.eb + 22) (max sa2'.width sb2'.width / 4 + max sa2'.ed sb2'.ed) + sx12'.count / 4)) + 64,
       max (max sa12'.width sb12'.width) (max sa2'.width sb2'.width),
       max (max sa12'.ed sb12'.ed) (sx12'.width / 4 + sx12'.ed + max sa2'.ed sb2'.ed + 6),
       max (max (max sa12'.count sb12'.count) (max (max sa2'.count sb2'.count) (2 * max sa2'.width sb2'.width))) 256,
       3⟩ := by
  have hg1 := lGive12Cap_le_mono (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) ha1 (by decide) hta1
  have hg2 := (lGive12Cap_le_mono hg1 hb1 le_rfl htb1).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨max sa12'.eb sb12'.eb + 56, max sa12'.width sb12'.width, max sa12'.ed sb12'.ed, max (max sa12'.count sb12'.count) 256, 3⟩)
  have hc1 := lConsCap_le_mono ha2 (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) hta2 (by decide)
  have hc2 := (lConsCap_le_mono hb2 hc1 htb2 le_rfl).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨max sa2'.eb sb2'.eb + 22, max sa2'.width sb2'.width, max sa2'.ed sb2'.ed, max (max sa2'.count sb2'.count) 256, 3⟩)
  have hp := lPolyLe12Cap_le_mono hx hg2 hc2 htx le_rfl le_rfl
  dsimp only [lNatBin12Cap]
  refine hp.trans ?_
  clear hg1 hg2 hc1 hc2 hp
  set eb1G := max sa12'.eb sb12'.eb
  set eb2G := max sa2'.eb sb2'.eb
  set w1G := max sa12'.width sb12'.width
  set w2G := max sa2'.width sb2'.width
  set ed1G := max sa12'.ed sb12'.ed
  set ed2G := max sa2'.ed sb2'.ed
  set c1G := max sa12'.count sb12'.count
  set c2G := max sa2'.count sb2'.count
  clear_value eb1G eb2G w1G w2G ed1G ed2G c1G c2G
  constructor <;> (dsimp only []; omega)

private theorem lNatBin2Cap_le_mono {sx2 sa2 sb2 sx2' sa2' sb2' : LogSummary}
    (hx : sx2.Le sx2') (ha2 : sa2.Le sa2') (hb2 : sb2.Le sb2')
    (htx : sx2'.tiers ≤ 3) (hta2 : sa2'.tiers ≤ 3) (htb2 : sb2'.tiers ≤ 3) :
    (lNatBin2Cap sx2 sa2 sb2).Le
      ⟨max sx2'.eb (sx2'.width / 4 + sx2'.ed + max (max sa2'.eb sb2'.eb + 22) (max sa2'.width sb2'.width / 4 + max sa2'.ed sb2'.ed) + sx2'.count / 4) + 38,
       max sa2'.width sb2'.width,
       sx2'.width / 4 + sx2'.ed + max sa2'.ed sb2'.ed + 6,
       max (max (max sa2'.count sb2'.count) (2 * max sa2'.width sb2'.width)) 256,
       3⟩ := by
  have hc1 := lConsCap_le_mono ha2 (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) hta2 (by decide)
  have hc2 := (lConsCap_le_mono hb2 hc1 htb2 le_rfl).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨max sa2'.eb sb2'.eb + 22, max sa2'.width sb2'.width, max sa2'.ed sb2'.ed, max (max sa2'.count sb2'.count) 256, 3⟩)
  have hs := lSubstCap_le_mono hx hc2 htx le_rfl
  dsimp only [lNatBin2Cap]
  refine hs.trans ?_
  clear hc1 hc2 hs
  set eb2G := max sa2'.eb sb2'.eb
  set w2G := max sa2'.width sb2'.width
  set ed2G := max sa2'.ed sb2'.ed
  set c2G := max sa2'.count sb2'.count
  clear_value eb2G w2G ed2G c2G
  constructor <;> (dsimp only []; omega)

private theorem lPBdMulCap_le_mono {s t s' t' : LogSummary}
    (hs : s.Le s') (ht : t.Le t') (hts : s'.tiers ≤ 3) (htt : t'.tiers ≤ 3) :
    (lPBdMulCap s t).Le
      ⟨max s'.eb t'.eb + 12, max s'.width t'.width, max s'.ed t'.ed + 1, max (max s'.count t'.count) 256, 3⟩ := by
  have h1 := lMaxS_le_mono hs ht
  have h2 := lMulCap_le_mono hs ht hts htt
  have h3 := lMaxS_le_mono h1 h2
  dsimp only [lPBdMulCap]
  refine h3.trans (by constructor <;> (dsimp only []; omega))

private theorem lUnConst12Cap_le (ec : ℕ) :
    (lUnConst12Cap ec).Le ⟨ec + 330, 0, 106, 256, 3⟩ := by
  have hsz1 : (ec + 6).size ≤ ec + 6 := Nat.size_le_self _
  have hsz2 : (ec + 4).size ≤ ec + 6 := le_trans (Nat.size_le_self _) (by omega)
  have hcn2 : (lConstNat2Cap ec).Le ⟨ec + 6, 0, 0, 0, 1⟩ := ⟨hsz1, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hbd : (⟨(ec + 4).size, 0, 0, 0, 1⟩ : LogSummary).Le ⟨ec + 6, 0, 0, 0, 1⟩ := ⟨hsz2, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hob := lOfBd12Cap_le_mono (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) hcn2 hbd (by decide) (le_of_lt (by decide : 1 < 3)) (le_of_lt (by decide : 1 < 3))
  have hxc : (lUnConstXCore12Cap ec).Le ⟨ec + 260, 0, 100, 256, 3⟩ := by
    dsimp only [lUnConstXCore12Cap, lConstNat12Cap]
    exact (lMaxS_le_mono (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) hob).trans (by constructor <;> (dsimp only []; omega))
  dsimp only [lUnConst12Cap]
  exact (lPolyLe12Cap_le_mono hxc (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) le_rfl (by decide) (by decide)).trans
    (by constructor <;> (dsimp only []; omega))

private theorem lUnConst2Cap_le (ec : ℕ) :
    (lUnConst2Cap ec).Le ⟨ec + 190, 0, 20, 256, 3⟩ := by
  have hsz1 : (ec + 6).size ≤ ec + 6 := Nat.size_le_self _
  have hsz2 : (ec + 4).size ≤ ec + 6 := le_trans (Nat.size_le_self _) (by omega)
  have hcn2 : (lConstNat2Cap ec).Le ⟨ec + 6, 0, 0, 0, 1⟩ := ⟨hsz1, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hbd : (⟨(ec + 4).size, 0, 0, 0, 1⟩ : LogSummary).Le ⟨ec + 6, 0, 0, 0, 1⟩ := ⟨hsz2, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hob := lOfBd2Cap_le_mono hcn2 hbd (le_of_lt (by decide : 1 < 3)) (le_of_lt (by decide : 1 < 3))
  have hxc : (lUnConstXCore2Cap ec).Le ⟨ec + 145, 0, 14, 256, 3⟩ := by
    dsimp only [lUnConstXCore2Cap]
    exact (lMaxS_le_mono (LogSummary.Le.refl ⟨7, 0, 0, 0, 1⟩) hob).trans (by constructor <;> (dsimp only []; omega))
  dsimp only [lUnConst2Cap]
  exact (lSubstCap_le_mono hxc (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) le_rfl (by decide)).trans
    (by constructor <;> (dsimp only []; omega))

/-! ## 4. Base 1 (`Ctx.Unary.of_sz.xdata`) & Base 2 (`unary_dgsPars.xdata`) -/

def lPBdMonomialCap (sd2 : LogSummary) (ek ed : ℕ) : LogSummary :=
  lAddCap (lMulCap ⟨ek, 0, 0, 0, 1⟩ (lPowCap sd2 ed)) ⟨4, 0, 0, 0, 1⟩

private theorem lpol_pbd_monomial {d : Pol} {sd2 : LogSummary} {k d₁ ek ed : ℕ}
    (hd : LogPolLe d sd2) (hk : k ≤ 2 ^ ek) (hd₁ : d₁ ≤ 2 ^ ed) :
    LogPolLe (QL.Named.Library.Texts.QL.PBd.monomial.xdata d k d₁) (lPBdMonomialCap sd2 ek ed) :=
  ((LogPolLe.of_one_mk0_log hk).of_mul (hd.of_pow_log hd₁)).of_add (lpol_const_small 1 (by decide))

private theorem lpol_pbd_sz : LogPolLe QL.Named.Library.Poly.QL.PBd.sz.xdata ⟨0, 1, 1, 1, 1⟩ := by
  prove_closed_log_pol

private theorem lpol_of_sz_resize_bd :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.succ_mul.xdata
      QL.Named.Library.Poly.QL.PBd.sz.xdata (QL.Named.Library.Poly.QL.PBd.two_pow.xdata 1))
      ⟨6, 1, 2, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_monomial_base_bd :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.add.xdata
      (QL.Named.Library.Poly.QL.PBd.mul.xdata (QL.Named.Library.Poly.QL.PBd.const.xdata 2)
        (QL.Named.Library.Poly.QL.PBd.lg.xdata QL.Named.Library.Poly.QL.PBd.sz.xdata))
      (QL.Named.Library.Poly.QL.PBd.const.xdata 1))
      ⟨13, 1, 3, 256, 3⟩ := by
  prove_closed_log_pol

def lUnaryOfSzPol12Cap (sd12 : LogSummary) (ls : LogSummary) : LogSummary :=
  let ek := Max.max ls.eb (3 * ls.tiers).size + 1
  let ed := ls.width.size + ls.ed
  let sBase12 := lNatUn12Cap ⟨199, 14, 131, 256, 3⟩ sd12 ⟨6, 1, 2, 256, 3⟩
  let sBase2 : LogSummary := ⟨13, 1, 3, 256, 3⟩
  let sSucc12 := lNatUn12Cap ⟨137, 16, 90, 256, 3⟩ sBase12 sBase2
  let sSucc2 := lNatUn2Cap ⟨11, 2, 1, 256, 3⟩ sBase2
  let sPow1_12 := lNatBin12Cap ⟨316, 15, 230, 256, 3⟩ (lUnConst12Cap ek) (lUnConst2Cap ek) ⟨4, 0, 0, 0, 1⟩ ⟨4, 0, 0, 0, 1⟩
  let sPow1_2 := lNatBin2Cap ⟨24, 5, 6, 256, 3⟩ (lUnConst2Cap ek) ⟨4, 0, 0, 0, 1⟩
  let sPow2_12 := lNatBin12Cap ⟨316, 15, 230, 256, 3⟩ (lUnConst12Cap ed) (lUnConst2Cap ed) sSucc12 sSucc2
  let sPow2_2 := lNatBin2Cap ⟨24, 5, 6, 256, 3⟩ (lUnConst2Cap ed) sSucc2
  let sMul12 := lNatBin12Cap ⟨248, 18, 186, 256, 3⟩ sPow1_12 sPow1_2 sPow2_12 sPow2_2
  let sMul2 := lNatBin2Cap ⟨11, 3, 1, 256, 3⟩ sPow1_2 sPow2_2
  lOfBd12Cap sMul12 sMul2 (lPBdMonomialCap ⟨0, 1, 1, 1, 1⟩ ek ed)

def lUnaryOfSzPol2Cap (ls : LogSummary) : LogSummary :=
  let ek := Max.max ls.eb (3 * ls.tiers).size + 1
  let ed := ls.width.size + ls.ed
  let sBase2 : LogSummary := ⟨13, 1, 3, 256, 3⟩
  let sSucc2 := lNatUn2Cap ⟨11, 2, 1, 256, 3⟩ sBase2
  let sPow1_2 := lNatBin2Cap ⟨24, 5, 6, 256, 3⟩ (lUnConst2Cap ek) ⟨4, 0, 0, 0, 1⟩
  let sPow2_2 := lNatBin2Cap ⟨24, 5, 6, 256, 3⟩ (lUnConst2Cap ed) sSucc2
  let sMul2 := lNatBin2Cap ⟨11, 3, 1, 256, 3⟩ sPow1_2 sPow2_2
  lOfBd2Cap sMul2 (lPBdMonomialCap ⟨0, 1, 1, 1, 1⟩ ek ed)

private def lUnaryOfSzPolCapRaw (sd12 : LogSummary) (ls : LogSummary) : LogSummary :=
  LogSummary.max (lUnaryOfSzPol12Cap sd12 ls) (lUnaryOfSzPol2Cap ls)

def lUnaryOfSzPolCapFast (sd12 : LogSummary) (ls : LogSummary) : LogSummary :=
  let ek := Nat.add (fastMax ls.eb (fastSize (Nat.mul 3 ls.tiers))) 1
  let ed := Nat.add (fastSize ls.width) ls.ed
  let m := fastMax ek ed
  ⟨Nat.add (fastMax sd12.eb m) 1150,
   fastMax sd12.width 1,
   Nat.add (fastMax sd12.ed m) 265,
   fastMax sd12.count 256,
   3⟩

def lUnaryOfSzPolCap (sd12 : LogSummary) (ls : LogSummary) : LogSummary :=
  cond (Nat.ble sd12.tiers 3)
    (lUnaryOfSzPolCapFast sd12 ls)
    (lUnaryOfSzPolCapRaw sd12 ls)

private theorem lUnaryOfSzPolCapRaw_le_fast {sd12 ls : LogSummary} (hsd : sd12.tiers ≤ 3) :
    (lUnaryOfSzPolCapRaw sd12 ls).Le (lUnaryOfSzPolCapFast sd12 ls) := by
  set ek := Max.max ls.eb (3 * ls.tiers).size + 1
  set ed := ls.width.size + ls.ed
  have hBase12 : (lNatUn12Cap ⟨199, 14, 131, 256, 3⟩ sd12 ⟨6, 1, 2, 256, 3⟩).Le
      ⟨max sd12.eb 190 + 95, max sd12.width 1, max sd12.ed 145, max sd12.count 256, 3⟩ :=
    (lNatUn12Cap_le_mono (LogSummary.Le.refl ⟨199, 14, 131, 256, 3⟩) (LogSummary.Le.refl sd12) (LogSummary.Le.refl ⟨6, 1, 2, 256, 3⟩) le_rfl hsd le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hSucc12 : (lNatUn12Cap ⟨137, 16, 90, 256, 3⟩ _ ⟨13, 1, 3, 256, 3⟩).Le
      ⟨max sd12.eb 190 + 190, max sd12.width 1, max sd12.ed 145, max sd12.count 256, 3⟩ :=
    (lNatUn12Cap_le_mono (LogSummary.Le.refl ⟨137, 16, 90, 256, 3⟩) hBase12 (LogSummary.Le.refl ⟨13, 1, 3, 256, 3⟩) le_rfl le_rfl le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hSucc2 : (lNatUn2Cap ⟨11, 2, 1, 256, 3⟩ ⟨13, 1, 3, 256, 3⟩).Le ⟨130, 1, 15, 256, 3⟩ := by decide
  have hPow1_12 : (lNatBin12Cap ⟨316, 15, 230, 256, 3⟩ (lUnConst12Cap ek) (lUnConst2Cap ek) ⟨4, 0, 0, 0, 1⟩ ⟨4, 0, 0, 0, 1⟩).Le
      ⟨ek + 575, 0, 260, 256, 3⟩ :=
    (lNatBin12Cap_le_mono (LogSummary.Le.refl ⟨316, 15, 230, 256, 3⟩) (lUnConst12Cap_le ek) (lUnConst2Cap_le ek) (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl le_rfl le_rfl (by decide) (by decide)).trans
      (by constructor <;> (dsimp only []; omega))
  have hPow1_2 : (lNatBin2Cap ⟨24, 5, 6, 256, 3⟩ (lUnConst2Cap ek) ⟨4, 0, 0, 0, 1⟩).Le
      ⟨ek + 325, 0, 35, 256, 3⟩ :=
    (lNatBin2Cap_le_mono (LogSummary.Le.refl ⟨24, 5, 6, 256, 3⟩) (lUnConst2Cap_le ek) (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl le_rfl (by decide)).trans
      (by constructor <;> (dsimp only []; omega))
  have hPow2_12 : (lNatBin12Cap ⟨316, 15, 230, 256, 3⟩ (lUnConst12Cap ed) (lUnConst2Cap ed) _ _).Le
      ⟨max sd12.eb ed + 575, max sd12.width 1, max sd12.ed 260, max sd12.count 256, 3⟩ :=
    (lNatBin12Cap_le_mono (LogSummary.Le.refl ⟨316, 15, 230, 256, 3⟩) (lUnConst12Cap_le ed) (lUnConst2Cap_le ed) hSucc12 hSucc2 le_rfl le_rfl le_rfl le_rfl le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hPow2_2 : (lNatBin2Cap ⟨24, 5, 6, 256, 3⟩ (lUnConst2Cap ed) _).Le
      ⟨ed + 325, 1, 35, 256, 3⟩ :=
    (lNatBin2Cap_le_mono (LogSummary.Le.refl ⟨24, 5, 6, 256, 3⟩) (lUnConst2Cap_le ed) hSucc2 le_rfl le_rfl le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hMul12 : (lNatBin12Cap ⟨248, 18, 186, 256, 3⟩ _ _ _ _).Le
      ⟨max sd12.eb (max ek ed) + 700, max sd12.width 1, max sd12.ed 260, max sd12.count 256, 3⟩ :=
    (lNatBin12Cap_le_mono (LogSummary.Le.refl ⟨248, 18, 186, 256, 3⟩) hPow1_12 hPow1_2 hPow2_12 hPow2_2 le_rfl le_rfl le_rfl le_rfl le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hMul2 : (lNatBin2Cap ⟨11, 3, 1, 256, 3⟩ _ _).Le
      ⟨max ek ed + 450, 1, 45, 256, 3⟩ :=
    (lNatBin2Cap_le_mono (LogSummary.Le.refl ⟨11, 3, 1, 256, 3⟩) hPow1_2 hPow2_2 le_rfl le_rfl le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hMon : (lPBdMonomialCap ⟨0, 1, 1, 1, 1⟩ ek ed).Le ⟨max ek ed + 35, 1, ed + 2, 256, 3⟩ := by
    have hp := lPowCap_le_of_tiers3 (a := ⟨0, 1, 1, 1, 1⟩) (by decide) ed
    have hm := lMulCap_le_mono (LogSummary.Le.refl ⟨ek, 0, 0, 0, 1⟩) hp (le_of_lt (by decide : 1 < 3)) le_rfl
    have ha := lAddCap_le_mono hm (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl (by decide)
    dsimp only [lPBdMonomialCap]; exact ha.trans (by constructor <;> (dsimp only []; omega))
  have h12 := lOfBd12Cap_le_mono hMul12 hMul2 hMon le_rfl le_rfl le_rfl
  have h2 := lOfBd2Cap_le_mono hMul2 hMon le_rfl le_rfl
  have htot := lMaxS_le_mono h12 h2
  dsimp only [lUnaryOfSzPolCapRaw, lUnaryOfSzPol12Cap, lUnaryOfSzPol2Cap]
  refine htot.trans ?_
  clear hBase12 hSucc12 hSucc2 hPow1_12 hPow1_2 hPow2_12 hPow2_2 hMul12 hMul2 hMon h12 h2 htot
  dsimp only [lUnaryOfSzPolCapFast]
  have hek : Nat.add (fastMax ls.eb (fastSize (Nat.mul 3 ls.tiers))) 1 = ek := by
    dsimp only [ek]; simp only [fastMax_eq_max, fastSize_eq_size, Nat.add_eq, Nat.mul_eq]
  have hed : Nat.add (fastSize ls.width) ls.ed = ed := by
    dsimp only [ed]; simp only [fastSize_eq_size, Nat.add_eq]
  rw [hek, hed]
  constructor
  all_goals (
    dsimp only []
    try simp only [fastMax_eq_max, Nat.add_eq]
    omega)

theorem logPol_unary_of_sz (d₀ : (BinaryTree × Pol) × Pol) (p : Pol)
    {sd12 ls : LogSummary} (hd : LogPolLe d₀.1.2 sd12) (hp : LogPolLe p ls) :
    LogPolPairLe (QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata d₀ p) (lUnaryOfSzPolCap sd12 ls) := by
  have hraw : LogPolPairLe (QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata d₀ p) (lUnaryOfSzPolCapRaw sd12 ls) := by
    have hk : (QL.Named.Library.Poly.QL.PBd.exists_lt.xdata p).1 ≤ 2 ^ (Max.max ls.eb (3 * ls.tiers).size + 1) :=
      hp.flat_bits_le_pow
    have hd₁ : (QL.Named.Library.Poly.QL.PBd.exists_lt.xdata p).2 ≤ 2 ^ (ls.width.size + ls.ed) :=
      hp.flat_deg_le_pow
    let base := QL.Named.Library.Poly.QL.Poly.resize.xdata
      (QL.Named.Library.Poly.QL.PolyU.toPoly.xdata
        (QL.Named.Library.Poly.QL.Poly.resize.xdata d₀
          (QL.Named.Library.Poly.QL.PBd.succ_mul.xdata QL.Named.Library.Poly.QL.PBd.sz.xdata
            (QL.Named.Library.Poly.QL.PBd.two_pow.xdata 1))))
      (QL.Named.Library.Poly.QL.PBd.add.xdata
        (QL.Named.Library.Poly.QL.PBd.mul.xdata (QL.Named.Library.Poly.QL.PBd.const.xdata 2)
          (QL.Named.Library.Poly.QL.PBd.lg.xdata QL.Named.Library.Poly.QL.PBd.sz.xdata))
        (QL.Named.Library.Poly.QL.PBd.const.xdata 1))
    have hBase12 : LogPolLe base.1.2 _ := lpol_toPoly_12
      (a := QL.Named.Library.Poly.QL.Poly.resize.xdata d₀
        (QL.Named.Library.Poly.QL.PBd.succ_mul.xdata QL.Named.Library.Poly.QL.PBd.sz.xdata
          (QL.Named.Library.Poly.QL.PBd.two_pow.xdata 1))) hd lpol_of_sz_resize_bd
    have hBase2 : LogPolLe base.2 ⟨13, 1, 3, 256, 3⟩ := lpol_monomial_base_bd
    have hSucc := lpol_nat_succ hBase12 hBase2
    have hUnK := lpol_un_const hk
    have hUnD := lpol_un_const hd₁
    have hPow1 := lpol_nat_pow lpol_const_two_12 lpol_const_two_2 hUnK.1 hUnK.2
    have hPow2 := lpol_nat_pow hSucc.1 hSucc.2 hUnD.1 hUnD.2
    have hMul := lpol_nat_mul hPow1.1 hPow1.2 hPow2.1 hPow2.2
    have hMon := lpol_pbd_monomial lpol_pbd_sz hk hd₁
    have hRes := lpol_of_bd hMul.1 hMul.2 hMon
    exact ⟨hRes.1.mono_max_left, hRes.2.mono_max_right⟩
  unfold lUnaryOfSzPolCap
  cases hble : Nat.ble sd12.tiers 3
  · simp only [Bool.cond_false]; exact hraw
  · simp only [Bool.cond_true]
    have hle := lUnaryOfSzPolCapRaw_le_fast (ls := ls) (Nat.ble_eq.mp hble)
    exact ⟨hraw.1.mono_le hle, hraw.2.mono_le hle⟩

-- Base 2: `unary_dgsPars_xdata p`
private theorem lpol_pbd_pow_le {P : Pol} {s : LogSummary} {k ek : ℕ}
    (hP : LogPolLe P s) (hk : k ≤ 2 ^ ek) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.pow.xdata P k)
      (lMaxCap (lPowCap s ek) ⟨1, 0, 0, 0, 1⟩) :=
  (hP.of_pow_log hk).of_max (LogPolLe.of_one_mk0_log (e := 1) (ee := 1) (by decide))

private theorem lpol_dgs_b1 :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.add.xdata
      QL.Named.Library.Poly.QL.PBd.one_of_two.xdata (QL.Named.Library.Poly.QL.PBd.const.xdata 1))
      ⟨8, 2, 0, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_dgs_b2 :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.add.xdata
      QL.Named.Library.Poly.QL.PBd.two_of_two.xdata (QL.Named.Library.Poly.QL.PBd.const.xdata 1))
      ⟨8, 2, 1, 256, 3⟩ := by
  prove_closed_log_pol

private def lUnaryDgsParsPolCapRaw (ls : LogSummary) : LogSummary :=
  let ek := Max.max ls.eb (3 * ls.tiers).size + 1
  let ed := ls.width.size + ls.ed
  let sOfBdConst12 (e : ℕ) := lOfBd12Cap lConstNat12Cap (lConstNat2Cap e) ⟨(e + 4).size, 0, 0, 0, 1⟩
  let sOfBdConst2 (e : ℕ) := lOfBd2Cap (lConstNat2Cap e) ⟨(e + 4).size, 0, 0, 0, 1⟩
  let sBdg12 := lNatUn12Cap ⟨199, 14, 131, 256, 3⟩ ⟨378, 2, 285, 256, 3⟩ ⟨163, 2, 71, 256, 3⟩
  let sBdg2 := lToPoly2Cap ⟨163, 2, 71, 256, 3⟩
  let sBdgS12 := lNatUn12Cap ⟨137, 16, 90, 256, 3⟩ sBdg12 sBdg2
  let sBdgS2 := lNatUn2Cap ⟨11, 2, 1, 256, 3⟩ sBdg2
  let sSz12 := lNatUn12Cap ⟨199, 14, 131, 256, 3⟩ ⟨13, 0, 0, 256, 3⟩ ⟨9, 2, 2, 256, 3⟩
  let sSz2 := lToPoly2Cap ⟨9, 2, 2, 256, 3⟩
  let sSzS12 := lNatUn12Cap ⟨137, 16, 90, 256, 3⟩ sSz12 sSz2
  let sSzS2 := lNatUn2Cap ⟨11, 2, 1, 256, 3⟩ sSz2
  let sP1_12 := lNatBin12Cap ⟨316, 15, 230, 256, 3⟩ (sOfBdConst12 ek) (sOfBdConst2 ek) ⟨4, 0, 0, 0, 1⟩ ⟨4, 0, 0, 0, 1⟩
  let sP1_2 := lNatBin2Cap ⟨24, 5, 6, 256, 3⟩ (sOfBdConst2 ek) ⟨4, 0, 0, 0, 1⟩
  let sP2_12 := lNatBin12Cap ⟨316, 15, 230, 256, 3⟩ (sOfBdConst12 ed) (sOfBdConst2 ed) sBdgS12 sBdgS2
  let sP2_2 := lNatBin2Cap ⟨24, 5, 6, 256, 3⟩ (sOfBdConst2 ed) sBdgS2
  let sP3_12 := lNatBin12Cap ⟨316, 15, 230, 256, 3⟩ (sOfBdConst12 ed) (sOfBdConst2 ed) sSzS12 sSzS2
  let sP3_2 := lNatBin2Cap ⟨24, 5, 6, 256, 3⟩ (sOfBdConst2 ed) sSzS2
  let sM23_12 := lNatBin12Cap ⟨248, 18, 186, 256, 3⟩ sP2_12 sP2_2 sP3_12 sP3_2
  let sM23_2 := lNatBin2Cap ⟨11, 3, 1, 256, 3⟩ sP2_2 sP3_2
  let sM123_12 := lNatBin12Cap ⟨248, 18, 186, 256, 3⟩ sP1_12 sP1_2 sM23_12 sM23_2
  let sM123_2 := lNatBin2Cap ⟨11, 3, 1, 256, 3⟩ sP1_2 sM23_2
  let sBd := lPBdMulCap (lMaxCap (lPowCap ⟨4, 0, 0, 0, 1⟩ ek) ⟨1, 0, 0, 0, 1⟩)
    (lPBdMulCap (lMaxCap (lPowCap ⟨8, 2, 0, 256, 3⟩ ed) ⟨1, 0, 0, 0, 1⟩)
                (lMaxCap (lPowCap ⟨8, 2, 1, 256, 3⟩ ed) ⟨1, 0, 0, 0, 1⟩))
  LogSummary.max (lOfBd12Cap sM123_12 sM123_2 sBd) (lOfBd2Cap sM123_2 sBd)

def lUnaryDgsParsPolCap (ls : LogSummary) : LogSummary :=
  let ek := Nat.add (fastMax ls.eb (fastSize (Nat.mul 3 ls.tiers))) 1
  let ed := Nat.add (fastSize ls.width) ls.ed
  let m := fastMax ek ed
  ⟨Nat.add m 1700, 2, Nat.add m 450, 256, 3⟩

private theorem lUnaryDgsParsPolCapRaw_le (ls : LogSummary) :
    (lUnaryDgsParsPolCapRaw ls).Le (lUnaryDgsParsPolCap ls) := by
  set ek := Max.max ls.eb (3 * ls.tiers).size + 1
  set ed := ls.width.size + ls.ed
  have hOfBd12 : ∀ e, (lOfBd12Cap lConstNat12Cap (lConstNat2Cap e) ⟨(e + 4).size, 0, 0, 0, 1⟩).Le ⟨e + 260, 0, 100, 256, 3⟩ := fun e => by
    have h1 : (lConstNat2Cap e).Le ⟨e + 6, 0, 0, 0, 1⟩ := ⟨Nat.size_le_self _, le_rfl, le_rfl, le_rfl, le_rfl⟩
    have h2 : (⟨(e + 4).size, 0, 0, 0, 1⟩ : LogSummary).Le ⟨e + 6, 0, 0, 0, 1⟩ :=
      ⟨le_trans (Nat.size_le_self _) (Nat.add_le_add_left (by decide) e), le_rfl, le_rfl, le_rfl, le_rfl⟩
    dsimp only [lConstNat12Cap]
    exact (lOfBd12Cap_le_mono (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) h1 h2 (by decide) (le_of_lt (by decide : 1 < 3)) (le_of_lt (by decide : 1 < 3))).trans
      (by constructor <;> (dsimp only []; omega))
  have hOfBd2 : ∀ e, (lOfBd2Cap (lConstNat2Cap e) ⟨(e + 4).size, 0, 0, 0, 1⟩).Le ⟨e + 145, 0, 14, 256, 3⟩ := fun e => by
    have h1 : (lConstNat2Cap e).Le ⟨e + 6, 0, 0, 0, 1⟩ := ⟨Nat.size_le_self _, le_rfl, le_rfl, le_rfl, le_rfl⟩
    have h2 : (⟨(e + 4).size, 0, 0, 0, 1⟩ : LogSummary).Le ⟨e + 6, 0, 0, 0, 1⟩ :=
      ⟨le_trans (Nat.size_le_self _) (Nat.add_le_add_left (by decide) e), le_rfl, le_rfl, le_rfl, le_rfl⟩
    exact (lOfBd2Cap_le_mono h1 h2 (le_of_lt (by decide : 1 < 3)) (le_of_lt (by decide : 1 < 3))).trans
      (by constructor <;> (dsimp only []; omega))
  have hBdgS12 : (lNatUn12Cap ⟨137, 16, 90, 256, 3⟩
      (lNatUn12Cap ⟨199, 14, 131, 256, 3⟩ ⟨378, 2, 285, 256, 3⟩ ⟨163, 2, 71, 256, 3⟩)
      (lToPoly2Cap ⟨163, 2, 71, 256, 3⟩)).Le ⟨650, 2, 300, 256, 3⟩ := by decide
  have hBdgS2 : (lNatUn2Cap ⟨11, 2, 1, 256, 3⟩ (lToPoly2Cap ⟨163, 2, 71, 256, 3⟩)).Le ⟨250, 2, 100, 256, 3⟩ := by decide
  have hSzS12 : (lNatUn12Cap ⟨137, 16, 90, 256, 3⟩
      (lNatUn12Cap ⟨199, 14, 131, 256, 3⟩ ⟨13, 0, 0, 256, 3⟩ ⟨9, 2, 2, 256, 3⟩)
      (lToPoly2Cap ⟨9, 2, 2, 256, 3⟩)).Le ⟨450, 2, 200, 256, 3⟩ := by decide
  have hSzS2 : (lNatUn2Cap ⟨11, 2, 1, 256, 3⟩ (lToPoly2Cap ⟨9, 2, 2, 256, 3⟩)).Le ⟨250, 2, 100, 256, 3⟩ := by decide
  have hP1_12 := (lNatBin12Cap_le_mono (LogSummary.Le.refl ⟨316, 15, 230, 256, 3⟩) (hOfBd12 ek) (hOfBd2 ek) (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl le_rfl le_rfl (by decide) (by decide)).trans (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨ek + 575, 0, 260, 256, 3⟩)
  have hP1_2 := (lNatBin2Cap_le_mono (LogSummary.Le.refl ⟨24, 5, 6, 256, 3⟩) (hOfBd2 ek) (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl le_rfl (by decide)).trans (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨ek + 280, 0, 28, 256, 3⟩)
  have hP2_12 := (lNatBin12Cap_le_mono (LogSummary.Le.refl ⟨316, 15, 230, 256, 3⟩) (hOfBd12 ed) (hOfBd2 ed) hBdgS12 hBdgS2 le_rfl le_rfl le_rfl le_rfl le_rfl).trans (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨ed + 775, 2, 340, 256, 3⟩)
  have hP2_2 := (lNatBin2Cap_le_mono (LogSummary.Le.refl ⟨24, 5, 6, 256, 3⟩) (hOfBd2 ed) hBdgS2 le_rfl le_rfl le_rfl).trans (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨ed + 390, 2, 115, 256, 3⟩)
  have hP3_12 := (lNatBin12Cap_le_mono (LogSummary.Le.refl ⟨316, 15, 230, 256, 3⟩) (hOfBd12 ed) (hOfBd2 ed) hSzS12 hSzS2 le_rfl le_rfl le_rfl le_rfl le_rfl).trans (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨ed + 675, 2, 340, 256, 3⟩)
  have hP3_2 := (lNatBin2Cap_le_mono (LogSummary.Le.refl ⟨24, 5, 6, 256, 3⟩) (hOfBd2 ed) hSzS2 le_rfl le_rfl le_rfl).trans (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨ed + 390, 2, 115, 256, 3⟩)
  have hM23_12 := (lNatBin12Cap_le_mono (LogSummary.Le.refl ⟨248, 18, 186, 256, 3⟩) hP2_12 hP2_2 hP3_12 hP3_2 le_rfl le_rfl le_rfl le_rfl le_rfl).trans (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨ed + 900, 2, 340, 256, 3⟩)
  have hM23_2 := (lNatBin2Cap_le_mono (LogSummary.Le.refl ⟨11, 3, 1, 256, 3⟩) hP2_2 hP3_2 le_rfl le_rfl le_rfl).trans (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨ed + 520, 2, 125, 256, 3⟩)
  have hM123_12 := (lNatBin12Cap_le_mono (LogSummary.Le.refl ⟨248, 18, 186, 256, 3⟩) hP1_12 hP1_2 hM23_12 hM23_2 le_rfl le_rfl le_rfl le_rfl le_rfl).trans (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨max ek ed + 1025, 2, 340, 256, 3⟩)
  have hM123_2 := (lNatBin2Cap_le_mono (LogSummary.Le.refl ⟨11, 3, 1, 256, 3⟩) hP1_2 hM23_2 le_rfl le_rfl le_rfl).trans (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨max ek ed + 650, 2, 135, 256, 3⟩)
  have hBd1 := lMaxCap_le_mono (lPowCap_le_of_tiers3 (a := ⟨4, 0, 0, 0, 1⟩) (by decide) ek) (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)
  have hBd2 := lMaxCap_le_mono (lPowCap_le_of_tiers3 (a := ⟨8, 2, 0, 256, 3⟩) le_rfl ed) (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)
  have hBd3 := lMaxCap_le_mono (lPowCap_le_of_tiers3 (a := ⟨8, 2, 1, 256, 3⟩) le_rfl ed) (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)
  have hBd := (lPBdMulCap_le_mono hBd1 (lPBdMulCap_le_mono hBd2 hBd3 le_rfl le_rfl) le_rfl le_rfl).trans (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨max ek ed + 60, 2, max ek ed + 5, 256, 3⟩)
  have h12 := lOfBd12Cap_le_mono hM123_12 hM123_2 hBd le_rfl le_rfl le_rfl
  have h2 := lOfBd2Cap_le_mono hM123_2 hBd le_rfl le_rfl
  have htot := lMaxS_le_mono h12 h2
  dsimp only [lUnaryDgsParsPolCapRaw]
  refine htot.trans ?_
  clear hOfBd12 hOfBd2 hBdgS12 hBdgS2 hSzS12 hSzS2 hP1_12 hP1_2 hP2_12 hP2_2 hP3_12 hP3_2 hM23_12 hM23_2 hM123_12 hM123_2 hBd1 hBd2 hBd3 hBd h12 h2 htot
  dsimp only [lUnaryDgsParsPolCap]
  have hek : Nat.add (fastMax ls.eb (fastSize (Nat.mul 3 ls.tiers))) 1 = ek := by
    dsimp only [ek]; simp only [fastMax_eq_max, fastSize_eq_size, Nat.add_eq, Nat.mul_eq]
  have hed : Nat.add (fastSize ls.width) ls.ed = ed := by
    dsimp only [ed]; simp only [fastSize_eq_size, Nat.add_eq]
  rw [hek, hed]
  constructor
  all_goals (
    dsimp only []
    try simp only [fastMax_eq_max, Nat.add_eq]
    generalize max ek ed = mG
    omega)

theorem logPol_unary_dgsPars (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    LogPolPairLe (unary_dgsPars_xdata p) (lUnaryDgsParsPolCap ls) := by
  have hraw : LogPolPairLe (unary_dgsPars_xdata p) (lUnaryDgsParsPolCapRaw ls) := by
    have hk : (QL.Named.Library.Poly.QL.PBd.exists_two.xdata p).1 ≤ 2 ^ (Max.max ls.eb (3 * ls.tiers).size + 1) :=
      hp.flat_bits_le_pow
    have hd1 : (QL.Named.Library.Poly.QL.PBd.exists_two.xdata p).2.1 ≤ 2 ^ (ls.width.size + ls.ed) :=
      pol_flat_top_degAt_le_pow p 0 hp
    have hd2 : (QL.Named.Library.Poly.QL.PBd.exists_two.xdata p).2.2 ≤ 2 ^ (ls.width.size + ls.ed) :=
      pol_flat_top_degAt_le_pow p 1 hp
    have hOfBdC : ∀ {c e : ℕ} (hc : c ≤ 2 ^ e),
        LogPolLe (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata
          (QL.Named.Library.Poly.QL.Poly.const.xdata c) (QL.Named.Library.Poly.QL.PBd.const.xdata c)).1.2
          (lOfBd12Cap lConstNat12Cap (lConstNat2Cap e) ⟨(e + 4).size, 0, 0, 0, 1⟩) ∧
        LogPolLe (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata
          (QL.Named.Library.Poly.QL.Poly.const.xdata c) (QL.Named.Library.Poly.QL.PBd.const.xdata c)).2
          (lOfBd2Cap (lConstNat2Cap e) ⟨(e + 4).size, 0, 0, 0, 1⟩) := by
      intro c e hc
      have hcn := lpol_const_nat hc
      exact lpol_of_bd hcn.1 hcn.2 (lpol_above_pow hc)
    have hCk := hOfBdC hk
    have hCd1 := hOfBdC hd1
    have hCd2 := hOfBdC hd2
    have hBdg := lpol_nat_succ (lpol_toPoly_12 lpol_dgs_budget_12 lpol_dgs_budget_2) (lpol_toPoly_2 lpol_dgs_budget_2)
    have hSz := lpol_nat_succ (lpol_toPoly_12 lpol_dgs_pars_size_12 lpol_dgs_pars_size_2) (lpol_toPoly_2 lpol_dgs_pars_size_2)
    have hP1 := lpol_nat_pow lpol_const_two_12 lpol_const_two_2 hCk.1 hCk.2
    have hP2 := lpol_nat_pow hBdg.1 hBdg.2 hCd1.1 hCd1.2
    have hP3 := lpol_nat_pow hSz.1 hSz.2 hCd2.1 hCd2.2
    have hM23 := lpol_nat_mul hP2.1 hP2.2 hP3.1 hP3.2
    have hM123 := lpol_nat_mul hP1.1 hP1.2 hM23.1 hM23.2
    have hBd1 := lpol_pbd_pow_le (lpol_const_small 2 (by decide)) hk
    have hBd2 := lpol_pbd_pow_le lpol_dgs_b1 hd1
    have hBd3 := lpol_pbd_pow_le lpol_dgs_b2 hd2
    have hBd := lpol_pbd_mul_le hBd1 (lpol_pbd_mul_le hBd2 hBd3)
    have hRes := lpol_of_bd hM123.1 hM123.2 hBd
    exact ⟨hRes.1.mono_max_left, hRes.2.mono_max_right⟩
  have hle := lUnaryDgsParsPolCapRaw_le ls
  exact ⟨hraw.1.mono_le hle, hraw.2.mono_le hle⟩

/-! ## 5. Base 3 (`Poly.pol_val.xcore` and `PolyU.of_bd (Ctx.Three.binary hx hy hz d)`) -/

elab "poly_valAt_xcore_xdata" : term =>
  pure <| Lean.mkConst <|
    Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr
      (Lean.Name.mkNum `QL.Named.Library.Texts.QL.priv.QL.Data.Sizes.Binary 0) "QL") "poly_valAt") "xcore") "xdata"

elab "poly_valAt_xdata" : term =>
  pure <| Lean.mkConst <|
    Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr
      (Lean.Name.mkNum `QL.Named.Library.Texts.QL.priv.QL.Data.Sizes.Binary 0) "QL") "poly_valAt") "xdata"

private theorem lpol_poly_valAt_xcore_12 :
    LogPolLe poly_valAt_xcore_xdata.1.2 ⟨454, 11, 368, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_poly_valAt_xcore_2 :
    LogPolLe poly_valAt_xcore_xdata.2 ⟨139, 6, 56, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_nat_list_sum_xcore_12 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.nat_list_sum.xcore.xdata.1.2 ⟨215, 2, 136, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_nat_list_sum_xcore_2 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.nat_list_sum.xcore.xdata.2 ⟨23, 2, 4, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_list_reverseAux_xcore_12 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.list_reverseAux.xcore.xdata.1.2 ⟨71, 10, 21, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_list_reverseAux_xcore_2 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.list_reverseAux.xcore.xdata.2 ⟨8, 3, 0, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_nil_12 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.nil.xdata.1.2 ⟨4, 0, 0, 0, 1⟩ := by
  prove_closed_log_pol

private theorem lpol_nil_2 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.nil.xdata.2 ⟨4, 0, 0, 0, 1⟩ := by
  prove_closed_log_pol

private theorem lpol_fst_var_12 :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata).1.2 ⟨11, 0, 0, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_fst_var_2 :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata).2 ⟨0, 2, 0, 1, 1⟩ := by
  prove_closed_log_pol

private theorem lpol_snd_var_12 :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata).1.2 ⟨11, 0, 0, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_snd_var_2 :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata).2 ⟨0, 2, 0, 1, 1⟩ := by
  prove_closed_log_pol

private theorem lpol_inp_2 :
    LogPolLe QL.Named.Library.Poly.QL.Computes.inp.xdata.2 ⟨4, 0, 0, 0, 1⟩ := by
  prove_closed_log_pol

private theorem lpol_var_12 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.var.xdata.1.2 ⟨9, 0, 0, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_var_2 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.var.xdata.2 ⟨0, 2, 0, 1, 1⟩ := by
  prove_closed_log_pol

private theorem lpol_lrs_cut_12 :
    LogPolLe (QL.Named.Library.Poly.QL.Ctx.Le.cut.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.cut.xdata
        (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata
          (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata QL.Named.Library.Poly.QL.Ctx.Le.refl.xdata))
        (QL.Named.Library.Poly.QL.Poly.weaken.xdata QL.Named.Library.Poly.QL.Poly.var.xdata))
      QL.Named.Library.Poly.QL.Poly.var.xdata).1.2 ⟨15, 2, 0, 256, 3⟩ := by
  prove_closed_log_pol

def lLrsCutSubstCap (w : ℕ) : LogSummary :=
  lConsCap ⟨0, 2, 0, 1, 1⟩
    (lConsCap (lShiftCap ⟨0, 2, 0, 1, 1⟩)
      (lShiftCap (lShiftCap ⟨0, Max.max (Max.max w 1) 1 + 1, 0, 1, 1⟩)))

private theorem lsubst_lrs_cut (w : ℕ) :
    LogSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.cut.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.cut.xdata
        (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata
          (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata QL.Named.Library.Poly.QL.Ctx.Le.refl.xdata))
        (QL.Named.Library.Poly.QL.Poly.weaken.xdata QL.Named.Library.Poly.QL.Poly.var.xdata))
      QL.Named.Library.Poly.QL.Poly.var.xdata).2 w (lLrsCutSubstCap w) := by
  exact LogSubstLe.of_cons lpol_var_2
    (LogSubstLe.of_cons lpol_var_2.of_shift
      (LogSubstLe.of_shift (LogSubstLe.of_shift (LogSubstLe.of_self _))))

private theorem lpol_pv_hold_d1_12 :
    LogPolLe (QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata
      (QL.Named.Library.Poly.QL.Poly.nat_add.xdata
        (QL.Named.Library.Poly.QL.PolyT.give.xdata QL.Named.Library.Poly.QL.PolyT.given.xdata)
        QL.Named.Library.Poly.QL.PolyT.given.xdata)).1.2 ⟨159, 3, 97, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_pv_hold_d2_12 :
    LogPolLe (QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata
      (let fact1 := QL.Named.Library.Poly.QL.PolyT.give.xdata (QL.Named.Library.Poly.QL.PolyT.give.xdata QL.Named.Library.Poly.QL.PolyT.given.xdata)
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
         (QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata (QL.Named.Library.Poly.QL.Poly.nat_size.xdata f1)) f124))).1.2 ⟨237, 6, 151, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_pv_wk_held_d2_12 :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.weaken.xdata
      (QL.Named.Library.Poly.QL.PolyT.held.xdata
        (let fact1 := QL.Named.Library.Poly.QL.PolyT.give.xdata (QL.Named.Library.Poly.QL.PolyT.give.xdata QL.Named.Library.Poly.QL.PolyT.given.xdata)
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
           (QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata (QL.Named.Library.Poly.QL.Poly.nat_size.xdata f1)) f124)))).1.2 ⟨11, 1, 0, 256, 3⟩ := by
  prove_closed_log_pol

private theorem lpol_pv_wk_held_d2_2 :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.weaken.xdata
      (QL.Named.Library.Poly.QL.PolyT.held.xdata
        (let fact1 := QL.Named.Library.Poly.QL.PolyT.give.xdata (QL.Named.Library.Poly.QL.PolyT.give.xdata QL.Named.Library.Poly.QL.PolyT.given.xdata)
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
           (QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata (QL.Named.Library.Poly.QL.Poly.nat_size.xdata f1)) f124)))).2 ⟨90, 7, 21, 256, 3⟩ := by
  prove_closed_log_pol

def lSumMemCap (sP sQ : LogSummary) : LogSummary :=
  let sh := lSumHeadCap sP
  lAddCap (lSubstCap sh (lConsCap (lAddCap sQ sQ) ⟨0, Max.max sh.width 1 + 1, 0, 1, 1⟩)) ⟨4, 0, 0, 0, 1⟩

private theorem lpol_sum_mem {P Q : Pol} {sP sQ : LogSummary}
    (hP : LogPolLe P sP) (hQ : LogPolLe Q sQ) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.sum_mem.xdata P Q) (lSumMemCap sP sQ) :=
  (hP.of_sumHead.of_subst (LogSubstLe.of_cons (hQ.of_add hQ) (LogSubstLe.of_self _))).of_add
    (lpol_const_small 1 (by decide))

def lOfExtCap (sP sQ : LogSummary) : LogSummary :=
  lSubstCap sP (lConsCap sQ ⟨0, Max.max sP.width 1 + 1, 0, 1, 1⟩)

private theorem lpol_of_ext {P Q : Pol} {sP sQ : LogSummary}
    (hP : LogPolLe P sP) (hQ : LogPolLe Q sQ) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.of_ext.xdata P Q) (lOfExtCap sP sQ) :=
  hP.of_subst (LogSubstLe.of_cons hQ (LogSubstLe.of_self _))

def lWeaken12Cap (s : LogSummary) : LogSummary :=
  lAddCap (lAddCap ⟨4, 0, 0, 0, 1⟩ (lShiftCap s)) ⟨4, 0, 0, 0, 1⟩

private theorem lpol_weaken_12 {a : (BinaryTree × Pol) × Pol} {sa12 : LogSummary}
    (ha : LogPolLe a.1.2 sa12) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.weaken.xdata a).1.2 (lWeaken12Cap sa12) :=
  ((lpol_const_small 1 (by decide)).of_add ha.of_shift).of_add (lpol_const_small 1 (by decide))

private theorem lpol_computes_cons_2 {a b : BinaryTree × Pol} {sa sb : LogSummary}
    (ha : LogPolLe a.2 sa) (hb : LogPolLe b.2 sb) :
    LogPolLe (QL.Named.Library.Poly.QL.Computes.cons.xdata a b).2 (lGive12Cap sa sb) :=
  (ha.of_add hb).of_add (lpol_const_small 3 (by decide))

def lFoldlSum12Cap (sd12 sd2 sd1_12 sd2p sd3_12 : LogSummary) : LogSummary :=
  let sHcost := lAddCap (lOfExtCap sd3_12 (lShiftCap sd2p)) ⟨4, 0, 0, 0, 1⟩
  let sD4 := lGive12Cap ⟨4, 0, 0, 0, 1⟩ (lGive12Cap sd12 sd1_12)
  lAddCap (lAddCap sD4 (lAddCap (lSumMemCap sHcost sd2) ⟨4, 0, 0, 0, 1⟩)) ⟨4, 0, 0, 0, 1⟩

private theorem lpol_foldl_sum {d d_1 d_3 : (BinaryTree × Pol) × Pol} {d_2 : Pol}
    {sd12 sd2 sd1_12 sd2p sd3_12 : LogSummary}
    (hd1 : LogPolLe d.1.2 sd12) (hd2 : LogPolLe d.2 sd2)
    (hd1_1 : LogPolLe d_1.1.2 sd1_12)
    (hd2p : LogPolLe d_2 sd2p)
    (hd3_1 : LogPolLe d_3.1.2 sd3_12) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.foldl_sum.xdata d d_1 d_2 d_3).1.2
      (lFoldlSum12Cap sd12 sd2 sd1_12 sd2p sd3_12) ∧
    LogPolLe (QL.Named.Library.Poly.QL.Poly.foldl_sum.xdata d d_1 d_2 d_3).2 sd2p := by
  have hHcost := (lpol_of_ext hd3_1 hd2p.of_shift).of_add (lpol_const_small 63 (by decide))
  have hD4 := lpol_computes_cons_2 lpol_inp_2 (lpol_computes_cons_2 hd1 hd1_1)
  have h12 := (hD4.of_add ((lpol_sum_mem hHcost hd2).of_add (lpol_const_small 63 (by decide)))).of_add
    (lpol_const_small 1 (by decide))
  exact ⟨h12, hd2p⟩

def lListMap2Cap (sa2 sf2 : LogSummary) : LogSummary :=
  lAddCap (lSumMemCap sf2 sa2) ⟨4, 0, 0, 0, 1⟩

def lListMap12Cap (sa12 sa2 sf12 sf2 : LogSummary) : LogSummary :=
  let sSize := lListMap2Cap sa2 sf2
  let sRev12 := lNatBin12Cap ⟨71, 10, 21, 256, 3⟩ sa12 sa2 ⟨4, 0, 0, 0, 1⟩ ⟨4, 0, 0, 0, 1⟩
  let sCons12 := lGive12Cap (lWeaken12Cap sf12) ⟨9, 0, 0, 256, 3⟩
  let sStep12 := lPolyLe12Cap sCons12 ⟨15, 2, 0, 256, 3⟩ (lLrsCutSubstCap sCons12.width)
  lFoldlSum12Cap sRev12 sa2 ⟨4, 0, 0, 0, 1⟩ sSize sStep12

private theorem lpol_list_map {a f : (BinaryTree × Pol) × Pol} {sa12 sa2 sf12 sf2 : LogSummary}
    (ha1 : LogPolLe a.1.2 sa12) (ha2 : LogPolLe a.2 sa2)
    (hf1 : LogPolLe f.1.2 sf12) (hf2 : LogPolLe f.2 sf2) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.list_map.xdata a f).1.2 (lListMap12Cap sa12 sa2 sf12 sf2) ∧
    LogPolLe (QL.Named.Library.Poly.QL.Poly.list_map.xdata a f).2 (lListMap2Cap sa2 sf2) := by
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
  have hSize : LogPolLe (QL.Named.Library.Poly.QL.PBd.add.xdata
      (QL.Named.Library.Poly.QL.PBd.sum_mem.xdata f.2 a.2)
      (QL.Named.Library.Poly.QL.PBd.const.xdata 1)) (lListMap2Cap sa2 sf2) :=
    (lpol_sum_mem hf2 ha2).of_add (lpol_const_small 1 (by decide))
  have hRev12 : LogPolLe (QL.Named.Library.Poly.QL.Poly.list_reverse.xdata a).1.2
      (lNatBin12Cap ⟨71, 10, 21, 256, 3⟩ sa12 sa2 ⟨4, 0, 0, 0, 1⟩ ⟨4, 0, 0, 0, 1⟩) :=
    lpol_poly_le_12 lpol_list_reverseAux_xcore_12
      (lpol_give_12 (lpol_give_12 lpol_bare_12 ha1) lpol_nil_12)
      (lsubst_give (lsubst_give (lsubst_bare _) ha2) lpol_nil_2)
  have hRev2 : LogPolLe (QL.Named.Library.Poly.QL.Poly.list_reverse.xdata a).2 sa2 := ha2
  have hCons12 : LogPolLe (QL.Named.Library.Poly.QL.Poly.cons.xdata
      (QL.Named.Library.Poly.QL.Poly.weaken.xdata f) QL.Named.Library.Poly.QL.Poly.var.xdata).1.2
      (lGive12Cap (lWeaken12Cap sf12) ⟨9, 0, 0, 256, 3⟩) :=
    lpol_computes_cons_2 (lpol_weaken_12 hf1) lpol_var_12
  have hStep12 := lpol_poly_le_12 hCons12 lpol_lrs_cut_12 (lsubst_lrs_cut _)
  exact lpol_foldl_sum hRev12 hRev2 lpol_nil_12 hSize hStep12

def lNatTer12Cap (sx12 sa12 sa2 sb12 sb2 sc12 sc2 : LogSummary) : LogSummary :=
  let sG12 := lGive12Cap (lGive12Cap (lGive12Cap ⟨4, 0, 0, 0, 1⟩ sa12) sb12) sc12
  let sG2 := lConsCap sc2 (lConsCap sb2 (lConsCap sa2 ⟨0, 0, 0, 0, 1⟩))
  lPolyLe12Cap sx12 sG12 sG2

def lNatTer2Cap (sx2 sa2 sb2 sc2 : LogSummary) : LogSummary :=
  let sG2 := lConsCap sc2 (lConsCap sb2 (lConsCap sa2 ⟨0, 0, 0, 0, 1⟩))
  lSubstCap sx2 sG2

private theorem lNatTer12Cap_le_mono {sx12 sa12 sa2 sb12 sb2 sc12 sc2 sx12' sa12' sa2' sb12' sb2' sc12' sc2' : LogSummary}
    (hx : sx12.Le sx12') (ha1 : sa12.Le sa12') (ha2 : sa2.Le sa2') (hb1 : sb12.Le sb12') (hb2 : sb2.Le sb2') (hc1 : sc12.Le sc12') (hc2 : sc2.Le sc2')
    (htx : sx12'.tiers ≤ 3) (hta1 : sa12'.tiers ≤ 3) (hta2 : sa2'.tiers ≤ 3) (htb1 : sb12'.tiers ≤ 3) (htb2 : sb2'.tiers ≤ 3) (htc1 : sc12'.tiers ≤ 3) (htc2 : sc2'.tiers ≤ 3) :
    (lNatTer12Cap sx12 sa12 sa2 sb12 sb2 sc12 sc2).Le
      ⟨max (max (max sa12'.eb sb12'.eb) sc12'.eb + 82)
        (max sx12'.eb (sx12'.width / 4 + sx12'.ed + max (max (max sa2'.eb sb2'.eb) sc2'.eb + 33) (max (max sa2'.width sb2'.width) sc2'.width / 4 + max (max sa2'.ed sb2'.ed) sc2'.ed) + sx12'.count / 4)) + 64,
       max (max (max sa12'.width sb12'.width) sc12'.width) (max (max sa2'.width sb2'.width) sc2'.width),
       max (max (max sa12'.ed sb12'.ed) sc12'.ed) (sx12'.width / 4 + sx12'.ed + max (max sa2'.ed sb2'.ed) sc2'.ed + 6),
       max (max (max (max sa12'.count sb12'.count) sc12'.count) (max (max (max sa2'.count sb2'.count) sc2'.count) (2 * max (max sa2'.width sb2'.width) sc2'.width))) 256,
       3⟩ := by
  have hg1 := lGive12Cap_le_mono (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) ha1 (by decide) hta1
  have hg2 := (lGive12Cap_le_mono hg1 hb1 le_rfl htb1).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨max sa12'.eb sb12'.eb + 56, max sa12'.width sb12'.width, max sa12'.ed sb12'.ed, max (max sa12'.count sb12'.count) 256, 3⟩)
  have hg3 := (lGive12Cap_le_mono hg2 hc1 le_rfl htc1).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨max (max sa12'.eb sb12'.eb) sc12'.eb + 82, max (max sa12'.width sb12'.width) sc12'.width, max (max sa12'.ed sb12'.ed) sc12'.ed, max (max (max sa12'.count sb12'.count) sc12'.count) 256, 3⟩)
  have h1 := lConsCap_le_mono ha2 (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) hta2 (by decide)
  have h2 := (lConsCap_le_mono hb2 h1 htb2 le_rfl).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨max sa2'.eb sb2'.eb + 22, max sa2'.width sb2'.width, max sa2'.ed sb2'.ed, max (max sa2'.count sb2'.count) 256, 3⟩)
  have h3 := (lConsCap_le_mono hc2 h2 htc2 le_rfl).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨max (max sa2'.eb sb2'.eb) sc2'.eb + 33, max (max sa2'.width sb2'.width) sc2'.width, max (max sa2'.ed sb2'.ed) sc2'.ed, max (max (max sa2'.count sb2'.count) sc2'.count) 256, 3⟩)
  have hp := lPolyLe12Cap_le_mono hx hg3 h3 htx le_rfl le_rfl
  dsimp only [lNatTer12Cap]
  refine hp.trans ?_
  clear hg1 hg2 hg3 h1 h2 h3 hp
  set eb1G := max (max sa12'.eb sb12'.eb) sc12'.eb
  set eb2G := max (max sa2'.eb sb2'.eb) sc2'.eb
  set w1G := max (max sa12'.width sb12'.width) sc12'.width
  set w2G := max (max sa2'.width sb2'.width) sc2'.width
  set ed1G := max (max sa12'.ed sb12'.ed) sc12'.ed
  set ed2G := max (max sa2'.ed sb2'.ed) sc2'.ed
  set c1G := max (max sa12'.count sb12'.count) sc12'.count
  set c2G := max (max sa2'.count sb2'.count) sc2'.count
  clear_value eb1G eb2G w1G w2G ed1G ed2G c1G c2G
  constructor <;> (dsimp only []; omega)

private theorem lNatTer2Cap_le_mono {sx2 sa2 sb2 sc2 sx2' sa2' sb2' sc2' : LogSummary}
    (hx : sx2.Le sx2') (ha2 : sa2.Le sa2') (hb2 : sb2.Le sb2') (hc2 : sc2.Le sc2')
    (htx : sx2'.tiers ≤ 3) (hta2 : sa2'.tiers ≤ 3) (htb2 : sb2'.tiers ≤ 3) (htc2 : sc2'.tiers ≤ 3) :
    (lNatTer2Cap sx2 sa2 sb2 sc2).Le
      ⟨max sx2'.eb (sx2'.width / 4 + sx2'.ed + max (max (max sa2'.eb sb2'.eb) sc2'.eb + 33) (max (max sa2'.width sb2'.width) sc2'.width / 4 + max (max sa2'.ed sb2'.ed) sc2'.ed) + sx2'.count / 4) + 38,
       max (max sa2'.width sb2'.width) sc2'.width,
       sx2'.width / 4 + sx2'.ed + max (max sa2'.ed sb2'.ed) sc2'.ed + 6,
       max (max (max (max sa2'.count sb2'.count) sc2'.count) (2 * max (max sa2'.width sb2'.width) sc2'.width)) 256,
       3⟩ := by
  have h1 := lConsCap_le_mono ha2 (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) hta2 (by decide)
  have h2 := (lConsCap_le_mono hb2 h1 htb2 le_rfl).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨max sa2'.eb sb2'.eb + 22, max sa2'.width sb2'.width, max sa2'.ed sb2'.ed, max (max sa2'.count sb2'.count) 256, 3⟩)
  have h3 := (lConsCap_le_mono hc2 h2 htc2 le_rfl).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨max (max sa2'.eb sb2'.eb) sc2'.eb + 33, max (max sa2'.width sb2'.width) sc2'.width, max (max sa2'.ed sb2'.ed) sc2'.ed, max (max (max sa2'.count sb2'.count) sc2'.count) 256, 3⟩)
  have hs := lSubstCap_le_mono hx h3 htx le_rfl
  dsimp only [lNatTer2Cap]
  refine hs.trans ?_
  clear h1 h2 h3 hs
  set eb2G := max (max sa2'.eb sb2'.eb) sc2'.eb
  set w2G := max (max sa2'.width sb2'.width) sc2'.width
  set ed2G := max (max sa2'.ed sb2'.ed) sc2'.ed
  set c2G := max (max sa2'.count sb2'.count) sc2'.count
  clear_value eb2G w2G ed2G c2G
  constructor <;> (dsimp only []; omega)

private theorem lSumMemCap_le_mono {sP sQ sP' sQ' : LogSummary}
    (hP : sP.Le sP') (hQ : sQ.Le sQ') (htP : sP'.tiers ≤ 3) (htQ : sQ'.tiers ≤ 3) :
    (lSumMemCap sP sQ).Le
      ⟨max (max (max sP'.eb sP'.ed + 1) (sP'.count / 4 + 10) + 1)
        (max sP'.width 2 / 4 + sP'.ed + max (sQ'.eb + 22) (max sQ'.width (max sP'.width 2 + 1) / 4 + sQ'.ed) + 64) + 49,
       max sQ'.width (max sP'.width 2 + 1),
       max sP'.width 2 / 4 + sP'.ed + sQ'.ed + 6,
       max (max (max sQ'.count 256) (2 * max sQ'.width (max sP'.width 2 + 1))) 256,
       3⟩ := by
  have hsh := lSumHeadCap_le_mono hP
  have hqq := lAddCap_le_mono hQ hQ htQ htQ
  have hτ : (⟨0, Max.max (lSumHeadCap sP).width 1 + 1, 0, 1, 1⟩ : LogSummary).Le ⟨0, max sP'.width 2 + 1, 0, 1, 1⟩ :=
    ⟨le_rfl, by have := hsh.width; dsimp only [] at this ⊢; omega, le_rfl, le_rfl, le_rfl⟩
  have hcons := lConsCap_le_mono hqq hτ le_rfl (le_of_lt (by decide : 1 < 3))
  have hsub := lSubstCap_le_mono hsh hcons htP le_rfl
  have hadd := lAddCap_le_mono hsub (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl (by decide)
  dsimp only [lSumMemCap]
  refine hadd.trans (by clear hsh hqq hτ hcons hsub hadd; constructor <;> (dsimp only []; (try simp only [Nat.max_zero]); omega))

private theorem lOfExtCap_le_mono {sP sQ sP' sQ' : LogSummary}
    (hP : sP.Le sP') (hQ : sQ.Le sQ') (htP : sP'.tiers ≤ 3) (htQ : sQ'.tiers ≤ 3) :
    (lOfExtCap sP sQ).Le
      ⟨max sP'.eb (sP'.width / 4 + sP'.ed + max (sQ'.eb + 11) (max sQ'.width (max sP'.width 1 + 1) / 4 + sQ'.ed) + sP'.count / 4) + 38,
       max sQ'.width (max sP'.width 1 + 1),
       sP'.width / 4 + sP'.ed + sQ'.ed + 6,
       max (max (max sQ'.count 256) (2 * max sQ'.width (max sP'.width 1 + 1))) 256,
       3⟩ := by
  have hτ : (⟨0, Max.max sP.width 1 + 1, 0, 1, 1⟩ : LogSummary).Le ⟨0, max sP'.width 1 + 1, 0, 1, 1⟩ :=
    ⟨le_rfl, by have := hP.width; dsimp only [] at this ⊢; omega, le_rfl, le_rfl, le_rfl⟩
  have hcons := lConsCap_le_mono hQ hτ htQ (le_of_lt (by decide : 1 < 3))
  have hsub := lSubstCap_le_mono hP hcons htP le_rfl
  dsimp only [lOfExtCap]
  refine hsub.trans (by clear hτ hcons hsub; constructor <;> (dsimp only []; (try simp only [Nat.max_zero]); omega))

private def lPolValXCore12CapRaw (ls : LogSummary) : LogSummary :=
  let eE := Max.max ls.eb (ls.width.size + ls.ed)
  let dL := ls.tiers + max 19 (max (ls.eb + 4) (ls.count + ls.ed + 14))
  let sCL2 : LogSummary := ⟨(dL + 4).size, 0, 0, 0, 1⟩
  let sUE12 := lOfBd12Cap lConstNat12Cap (lConstNat2Cap eE) ⟨(eE + 4).size, 0, 0, 0, 1⟩
  let sUE2 := lOfBd2Cap (lConstNat2Cap eE) ⟨(eE + 4).size, 0, 0, 0, 1⟩
  let sPvAt12 := lNatTer12Cap ⟨454, 11, 368, 256, 3⟩ sUE12 sUE2 ⟨11, 1, 0, 256, 3⟩ ⟨90, 7, 21, 256, 3⟩ ⟨11, 0, 0, 256, 3⟩ ⟨0, 2, 0, 1, 1⟩
  let sPvAt2 := lNatTer2Cap ⟨139, 6, 56, 256, 3⟩ sUE2 ⟨90, 7, 21, 256, 3⟩ ⟨0, 2, 0, 1, 1⟩
  let sBody12 := lNatBin12Cap ⟨248, 18, 186, 256, 3⟩ ⟨11, 0, 0, 256, 3⟩ ⟨0, 2, 0, 1, 1⟩ sPvAt12 sPvAt2
  let sBody2 := lNatBin2Cap ⟨11, 3, 1, 256, 3⟩ ⟨0, 2, 0, 1, 1⟩ sPvAt2
  let sMap12 := lListMap12Cap ⟨4, 0, 0, 0, 1⟩ sCL2 sBody12 sBody2
  let sMap2 := lListMap2Cap sCL2 sBody2
  let sSum12 := lNatUn12Cap ⟨215, 2, 136, 256, 3⟩ sMap12 sMap2
  let sOut2_12 := lPolyLe12Cap sSum12 ⟨237, 6, 151, 256, 3⟩ ⟨0, sSum12.width + 1, 0, 1, 1⟩
  lPolyLe12Cap sOut2_12 ⟨159, 3, 97, 256, 3⟩ ⟨0, sOut2_12.width + 1, 0, 1, 1⟩

private def lPolValXCore2CapRaw (ls : LogSummary) : LogSummary :=
  let eE := Max.max ls.eb (ls.width.size + ls.ed)
  let dL := ls.tiers + max 19 (max (ls.eb + 4) (ls.count + ls.ed + 14))
  let sCL2 : LogSummary := ⟨(dL + 4).size, 0, 0, 0, 1⟩
  let sUE2 := lOfBd2Cap (lConstNat2Cap eE) ⟨(eE + 4).size, 0, 0, 0, 1⟩
  let sPvAt2 := lNatTer2Cap ⟨139, 6, 56, 256, 3⟩ sUE2 ⟨90, 7, 21, 256, 3⟩ ⟨0, 2, 0, 1, 1⟩
  let sBody2 := lNatBin2Cap ⟨11, 3, 1, 256, 3⟩ ⟨0, 2, 0, 1, 1⟩ sPvAt2
  let sMap2 := lListMap2Cap sCL2 sBody2
  let sSum2 := lNatUn2Cap ⟨23, 2, 4, 256, 3⟩ sMap2
  let sOut2_2 := lSubstCap sSum2 ⟨0, sSum2.width + 1, 0, 1, 1⟩
  lSubstCap sOut2_2 ⟨0, sOut2_2.width + 1, 0, 1, 1⟩

/-- Logarithmic key size for `lPolValXCore{12,2}Cap` (evaluates in ~25 kernel heartbeats). -/
def lPolValKeySize (ls : LogSummary) : ℕ :=
  let eE := fastMax ls.eb (Nat.add (fastSize ls.width) ls.ed)
  let dL := Nat.add ls.tiers (fastMax 19 (fastMax (Nat.add ls.eb 4) (Nat.add (Nat.add ls.count ls.ed) 14)))
  fastSize (Nat.add (fastMax eE dL) 6)

def lPolValXCore12Cap (ls : LogSummary) : LogSummary :=
  ⟨Nat.add (lPolValKeySize ls) 1450, 15, 560, 256, 3⟩

def lPolValXCore2Cap (ls : LogSummary) : LogSummary :=
  ⟨Nat.add (lPolValKeySize ls) 750, 10, 140, 256, 3⟩

private theorem lPolValXCoreCaps_le (ls : LogSummary) :
    (lPolValXCore12CapRaw ls).Le (lPolValXCore12Cap ls) ∧
    (lPolValXCore2CapRaw ls).Le (lPolValXCore2Cap ls) := by
  set eE := Max.max ls.eb (ls.width.size + ls.ed)
  set dL := ls.tiers + max 19 (max (ls.eb + 4) (ls.count + ls.ed + 14))
  set k := lPolValKeySize ls
  have hk_eq : k = (max eE dL + 6).size := by
    dsimp only [k, lPolValKeySize, eE, dL]
    simp only [fastMax_eq_max, fastSize_eq_size, Nat.add_eq]
  have heE6 : (eE + 6).size ≤ k := by rw [hk_eq]; exact Nat.size_le_size (by omega)
  have heE4 : (eE + 4).size ≤ k := by rw [hk_eq]; exact Nat.size_le_size (by omega)
  have hdL4 : (dL + 4).size ≤ k := by rw [hk_eq]; exact Nat.size_le_size (by omega)
  let sCL2 : LogSummary := ⟨(dL + 4).size, 0, 0, 0, 1⟩
  let sUE12 := lOfBd12Cap lConstNat12Cap (lConstNat2Cap eE) ⟨(eE + 4).size, 0, 0, 0, 1⟩
  let sUE2 := lOfBd2Cap (lConstNat2Cap eE) ⟨(eE + 4).size, 0, 0, 0, 1⟩
  let sPvAt12 := lNatTer12Cap ⟨454, 11, 368, 256, 3⟩ sUE12 sUE2 ⟨11, 1, 0, 256, 3⟩ ⟨90, 7, 21, 256, 3⟩ ⟨11, 0, 0, 256, 3⟩ ⟨0, 2, 0, 1, 1⟩
  let sPvAt2 := lNatTer2Cap ⟨139, 6, 56, 256, 3⟩ sUE2 ⟨90, 7, 21, 256, 3⟩ ⟨0, 2, 0, 1, 1⟩
  let sBody12 := lNatBin12Cap ⟨248, 18, 186, 256, 3⟩ ⟨11, 0, 0, 256, 3⟩ ⟨0, 2, 0, 1, 1⟩ sPvAt12 sPvAt2
  let sBody2 := lNatBin2Cap ⟨11, 3, 1, 256, 3⟩ ⟨0, 2, 0, 1, 1⟩ sPvAt2
  let sMap2 := lListMap2Cap sCL2 sBody2
  have hCL2 : sCL2.Le ⟨k, 0, 0, 0, 1⟩ := ⟨hdL4, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hCE6 : (lConstNat2Cap eE).Le ⟨k, 0, 0, 0, 1⟩ := ⟨heE6, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hCE4 : (⟨(eE + 4).size, 0, 0, 0, 1⟩ : LogSummary).Le ⟨k, 0, 0, 0, 1⟩ := ⟨heE4, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hUE12 : sUE12.Le ⟨k + 255, 0, 100, 256, 3⟩ := by
    dsimp only [sUE12, lConstNat12Cap]
    exact (lOfBd12Cap_le_mono (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) hCE6 hCE4 (by decide) (le_of_lt (by decide : 1 < 3)) (le_of_lt (by decide : 1 < 3))).trans
      (by constructor <;> (dsimp only []; omega))
  have hUE2 : sUE2.Le ⟨k + 135, 0, 14, 256, 3⟩ :=
    (lOfBd2Cap_le_mono hCE6 hCE4 (le_of_lt (by decide : 1 < 3)) (le_of_lt (by decide : 1 < 3))).trans (by constructor <;> (dsimp only []; omega))
  have hPvAt12 : sPvAt12.Le ⟨k + 670, 7, 400, 256, 3⟩ :=
    (lNatTer12Cap_le_mono (LogSummary.Le.refl ⟨454, 11, 368, 256, 3⟩) hUE12 hUE2
      (LogSummary.Le.refl ⟨11, 1, 0, 256, 3⟩) (LogSummary.Le.refl ⟨90, 7, 21, 256, 3⟩)
      (LogSummary.Le.refl ⟨11, 0, 0, 256, 3⟩) (LogSummary.Le.refl ⟨0, 2, 0, 1, 1⟩)
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by decide)).trans
      (by constructor <;> (dsimp only []; omega))
  have hPvAt2 : sPvAt2.Le ⟨k + 330, 7, 85, 256, 3⟩ :=
    (lNatTer2Cap_le_mono (LogSummary.Le.refl ⟨139, 6, 56, 256, 3⟩) hUE2
      (LogSummary.Le.refl ⟨90, 7, 21, 256, 3⟩) (LogSummary.Le.refl ⟨0, 2, 0, 1, 1⟩)
      le_rfl le_rfl le_rfl (by decide)).trans
      (by constructor <;> (dsimp only []; omega))
  have hBody12 : sBody12.Le ⟨k + 790, 7, 400, 256, 3⟩ :=
    (lNatBin12Cap_le_mono (LogSummary.Le.refl ⟨248, 18, 186, 256, 3⟩)
      (LogSummary.Le.refl ⟨11, 0, 0, 256, 3⟩) (LogSummary.Le.refl ⟨0, 2, 0, 1, 1⟩) hPvAt12 hPvAt2
      le_rfl le_rfl (by decide) le_rfl le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hBody2 : sBody2.Le ⟨k + 455, 7, 92, 256, 3⟩ :=
    (lNatBin2Cap_le_mono (LogSummary.Le.refl ⟨11, 3, 1, 256, 3⟩)
      (LogSummary.Le.refl ⟨0, 2, 0, 1, 1⟩) hPvAt2 le_rfl (by decide) le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hMap2 : sMap2.Le ⟨k + 520, 8, 99, 256, 3⟩ := by
    have hsm := lSumMemCap_le_mono hBody2 hCL2 le_rfl (le_of_lt (by decide : 1 < 3))
    have had := lAddCap_le_mono hsm (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl (by decide)
    dsimp only [sMap2, lListMap2Cap]
    exact had.trans (by constructor <;> (dsimp only []; omega))
  constructor
  · let sRev12 := lNatBin12Cap ⟨71, 10, 21, 256, 3⟩ ⟨4, 0, 0, 0, 1⟩ sCL2 ⟨4, 0, 0, 0, 1⟩ ⟨4, 0, 0, 0, 1⟩
    let sWk12 := lWeaken12Cap sBody12
    let sCons12 := lGive12Cap sWk12 ⟨9, 0, 0, 256, 3⟩
    let sStep12 := lPolyLe12Cap sCons12 ⟨15, 2, 0, 256, 3⟩ (lLrsCutSubstCap sCons12.width)
    let sHcost := lAddCap (lOfExtCap sStep12 (lShiftCap sMap2)) ⟨4, 0, 0, 0, 1⟩
    let sMap12 := lListMap12Cap ⟨4, 0, 0, 0, 1⟩ sCL2 sBody12 sBody2
    let sSum12 := lNatUn12Cap ⟨215, 2, 136, 256, 3⟩ sMap12 sMap2
    let sOut2_12 := lPolyLe12Cap sSum12 ⟨237, 6, 151, 256, 3⟩ ⟨0, sSum12.width + 1, 0, 1, 1⟩
    have hRev12 : sRev12.Le ⟨k + 180, 0, 30, 256, 3⟩ :=
      (lNatBin12Cap_le_mono (LogSummary.Le.refl ⟨71, 10, 21, 256, 3⟩) (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) hCL2
        (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩)
        le_rfl (by decide) (le_of_lt (by decide : 1 < 3)) (by decide) (by decide)).trans
        (by constructor <;> (dsimp only []; omega))
    have hWk12 : sWk12.Le ⟨k + 815, 8, 400, 256, 3⟩ := by
      have hsh := lShiftCap_le_mono hBody12
      have ha1 := lAddCap_le_mono (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) hsh (by decide) le_rfl
      have ha2 := lAddCap_le_mono ha1 (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl (by decide)
      dsimp only [sWk12, lWeaken12Cap]
      exact ha2.trans (by constructor <;> (dsimp only []; omega))
    have hCons12 : sCons12.Le ⟨k + 845, 8, 400, 256, 3⟩ :=
      (lGive12Cap_le_mono hWk12 (LogSummary.Le.refl ⟨9, 0, 0, 256, 3⟩) le_rfl le_rfl).trans
        (by constructor <;> (dsimp only []; omega))
    have hLrsCut : (lLrsCutSubstCap sCons12.width).Le ⟨25, 11, 0, 256, 3⟩ := by
      have hbase : (lShiftCap (lShiftCap ⟨0, Max.max (Max.max sCons12.width 1) 1 + 1, 0, 1, 1⟩)).Le ⟨0, 11, 0, 1, 1⟩ := by
        have hw := hCons12.width
        dsimp only [lShiftCap] at hw ⊢; constructor <;> (dsimp only []; (try simp only [Nat.add_eq]); omega)
      have hc1 := lConsCap_le_mono (lShiftCap_le ⟨0, 2, 0, 1, 1⟩) hbase (by decide) (by decide)
      have hc2 := lConsCap_le_mono (LogSummary.Le.refl ⟨0, 2, 0, 1, 1⟩) hc1 (by decide) le_rfl
      dsimp only [lLrsCutSubstCap]
      exact hc2.trans (by constructor <;> (dsimp only []; omega))
    have hStep12 : sStep12.Le ⟨k + 910, 11, 410, 256, 3⟩ :=
      (lPolyLe12Cap_le_mono hCons12 (LogSummary.Le.refl ⟨15, 2, 0, 256, 3⟩) hLrsCut le_rfl le_rfl le_rfl).trans
        (by constructor <;> (dsimp only []; omega))
    have hHcost : sHcost.Le ⟨k + 1065, 12, 520, 256, 3⟩ := by
      have hoe := lOfExtCap_le_mono hStep12 (lShiftCap_le_mono hMap2) le_rfl le_rfl
      have had := lAddCap_le_mono hoe (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl (by decide)
      exact had.trans (by constructor <;> (dsimp only []; omega))
    have hMap12 : sMap12.Le ⟨k + 1160, 13, 530, 256, 3⟩ := by
      have hD4a := lGive12Cap_le_mono hRev12 (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl (by decide)
      have hD4 := lGive12Cap_le_mono (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) hD4a (by decide) le_rfl
      have hsm := lSumMemCap_le_mono hHcost hCL2 le_rfl (le_of_lt (by decide : 1 < 3))
      have ha1 := lAddCap_le_mono hsm (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl (by decide)
      have ha2 := lAddCap_le_mono hD4 ha1 le_rfl le_rfl
      have ha3 := lAddCap_le_mono ha2 (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl (by decide)
      dsimp only [sMap12, lListMap12Cap, lFoldlSum12Cap]
      exact ha3.trans (by constructor <;> (dsimp only []; omega))
    have hSum12 : sSum12.Le ⟨k + 1260, 13, 530, 256, 3⟩ :=
      (lNatUn12Cap_le_mono (LogSummary.Le.refl ⟨215, 2, 136, 256, 3⟩) hMap12 hMap2 le_rfl le_rfl le_rfl).trans
        (by constructor <;> (dsimp only []; omega))
    have hτ1 : (⟨0, sSum12.width + 1, 0, 1, 1⟩ : LogSummary).Le ⟨0, 14, 0, 1, 1⟩ :=
      ⟨le_rfl, by have := hSum12.width; dsimp only [] at this ⊢; omega, le_rfl, le_rfl, le_rfl⟩
    have hOut2_12 : sOut2_12.Le ⟨k + 1330, 14, 540, 256, 3⟩ :=
      (lPolyLe12Cap_le_mono hSum12 (LogSummary.Le.refl ⟨237, 6, 151, 256, 3⟩) hτ1 le_rfl le_rfl (by decide)).trans
        (by constructor <;> (dsimp only []; omega))
    have hτ2 : (⟨0, sOut2_12.width + 1, 0, 1, 1⟩ : LogSummary).Le ⟨0, 15, 0, 1, 1⟩ :=
      ⟨le_rfl, by have := hOut2_12.width; dsimp only [] at this ⊢; omega, le_rfl, le_rfl, le_rfl⟩
    have hOut1_12 := lPolyLe12Cap_le_mono hOut2_12 (LogSummary.Le.refl ⟨159, 3, 97, 256, 3⟩) hτ2 le_rfl le_rfl (by decide)
    dsimp only [lPolValXCore12CapRaw]
    refine hOut1_12.trans ?_
    dsimp only [lPolValXCore12Cap]
    constructor <;> (simp only [Nat.add_eq]; omega)
  · let sSum2 := lNatUn2Cap ⟨23, 2, 4, 256, 3⟩ sMap2
    let sOut2_2 := lSubstCap sSum2 ⟨0, sSum2.width + 1, 0, 1, 1⟩
    have hSum2 : sSum2.Le ⟨k + 645, 8, 110, 256, 3⟩ :=
      (lNatUn2Cap_le_mono (LogSummary.Le.refl ⟨23, 2, 4, 256, 3⟩) hMap2 le_rfl le_rfl).trans
        (by constructor <;> (dsimp only []; omega))
    have hτ1 : (⟨0, sSum2.width + 1, 0, 1, 1⟩ : LogSummary).Le ⟨0, 9, 0, 1, 1⟩ :=
      ⟨le_rfl, by have := hSum2.width; dsimp only [] at this ⊢; omega, le_rfl, le_rfl, le_rfl⟩
    have hOut2_2 : sOut2_2.Le ⟨k + 685, 9, 120, 256, 3⟩ :=
      (lSubstCap_le_mono hSum2 hτ1 le_rfl (by decide)).trans (by constructor <;> (dsimp only []; omega))
    have hτ2 : (⟨0, sOut2_2.width + 1, 0, 1, 1⟩ : LogSummary).Le ⟨0, 10, 0, 1, 1⟩ :=
      ⟨le_rfl, by have := hOut2_2.width; dsimp only [] at this ⊢; omega, le_rfl, le_rfl, le_rfl⟩
    have hOut1_2 := lSubstCap_le_mono hOut2_2 hτ2 le_rfl (by decide)
    dsimp only [lPolValXCore2CapRaw]
    refine hOut1_2.trans ?_
    dsimp only [lPolValXCore2Cap]
    constructor <;> (simp only [Nat.add_eq]; omega)

theorem logPol_pol_val_xcore (d : Pol) {ls : LogSummary} (hd : LogPolLe d ls) :
    LogPolLe (QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata d).1.2 (lPolValXCore12Cap ls) ∧
    LogPolLe (QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata d).2 (lPolValXCore2Cap ls) := by
  have hraw : LogPolLe (QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata d).1.2 (lPolValXCore12CapRaw ls) ∧
      LogPolLe (QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata d).2 (lPolValXCore2CapRaw ls) := by
    have hE : List.foldr max 0 (List.map (fun t => max t.factor.exp t.deg) d.tiers) ≤
        2 ^ Max.max ls.eb (ls.width.size + ls.ed) := by
      have h1 := TightPolLe.pol_val_E_le hd.1
      have hwd : ls.width * 2 ^ ls.ed ≤ 2 ^ (ls.width.size + ls.ed) := nat_mul_two_pow_le ls.width ls.ed
      refine le_trans h1 (max_le ?_ ?_)
      · exact Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      · exact le_trans hwd (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hLsz : (QL.enc (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map pol_spread t.monos)) d.tiers)).size ≤
        2 ^ (ls.tiers + max 19 (max (ls.eb + 4) (ls.count + ls.ed + 14))) :=
      treeSize_le_two_pow_of_depth (td_enc_pol_val_list_log d hd pol_spread (fun a ha => pol_spread_le a ha))
    have hCL12 : LogPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata
        (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map pol_spread t.monos)) d.tiers)).1.2 ⟨4, 0, 0, 0, 1⟩ :=
      lpol_const_small 1 (by decide)
    have hCL2 : LogPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata
        (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map pol_spread t.monos)) d.tiers)).2
        ⟨(ls.tiers + max 19 (max (ls.eb + 4) (ls.count + ls.ed + 14)) + 4).size, 0, 0, 0, 1⟩ :=
      LogPolLe.of_one_above_le_pow hLsz
    have hEc := lpol_const_nat hE
    have hUE := lpol_of_bd hEc.1 hEc.2 (lpol_above_pow hE)
    have hPvAt12 : LogPolLe (poly_valAt_xdata
        (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata
          (QL.Named.Library.Poly.QL.Poly.const.xdata (List.foldr max 0 (List.map (fun t => max t.factor.exp t.deg) d.tiers)))
          (QL.Named.Library.Poly.QL.PBd.const.xdata (List.foldr max 0 (List.map (fun t => max t.factor.exp t.deg) d.tiers))))
        (QL.Named.Library.Poly.QL.Poly.weaken.xdata
          (QL.Named.Library.Poly.QL.PolyT.held.xdata
            (let fact1 := QL.Named.Library.Poly.QL.PolyT.give.xdata (QL.Named.Library.Poly.QL.PolyT.give.xdata QL.Named.Library.Poly.QL.PolyT.given.xdata)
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
               (QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata (QL.Named.Library.Poly.QL.Poly.nat_size.xdata f1)) f124))))
        (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)).1.2
        (let eE := Max.max ls.eb (ls.width.size + ls.ed)
         lNatTer12Cap ⟨454, 11, 368, 256, 3⟩
           (lOfBd12Cap lConstNat12Cap (lConstNat2Cap eE) ⟨(eE + 4).size, 0, 0, 0, 1⟩)
           (lOfBd2Cap (lConstNat2Cap eE) ⟨(eE + 4).size, 0, 0, 0, 1⟩)
           ⟨11, 1, 0, 256, 3⟩ ⟨90, 7, 21, 256, 3⟩ ⟨11, 0, 0, 256, 3⟩ ⟨0, 2, 0, 1, 1⟩) :=
      lpol_poly_le_12 lpol_poly_valAt_xcore_12
        (lpol_give_12 (lpol_give_12 (lpol_give_12 lpol_bare_12 hUE.1) lpol_pv_wk_held_d2_12) lpol_snd_var_12)
        (lsubst_give (lsubst_give (lsubst_give (lsubst_bare _) hUE.2) lpol_pv_wk_held_d2_2) lpol_snd_var_2)
    have hPvAt2 : LogPolLe (poly_valAt_xdata
        (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata
          (QL.Named.Library.Poly.QL.Poly.const.xdata (List.foldr max 0 (List.map (fun t => max t.factor.exp t.deg) d.tiers)))
          (QL.Named.Library.Poly.QL.PBd.const.xdata (List.foldr max 0 (List.map (fun t => max t.factor.exp t.deg) d.tiers))))
        (QL.Named.Library.Poly.QL.Poly.weaken.xdata
          (QL.Named.Library.Poly.QL.PolyT.held.xdata
            (let fact1 := QL.Named.Library.Poly.QL.PolyT.give.xdata (QL.Named.Library.Poly.QL.PolyT.give.xdata QL.Named.Library.Poly.QL.PolyT.given.xdata)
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
               (QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata (QL.Named.Library.Poly.QL.Poly.nat_size.xdata f1)) f124))))
        (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)).2
        (let eE := Max.max ls.eb (ls.width.size + ls.ed)
         lNatTer2Cap ⟨139, 6, 56, 256, 3⟩
           (lOfBd2Cap (lConstNat2Cap eE) ⟨(eE + 4).size, 0, 0, 0, 1⟩)
           ⟨90, 7, 21, 256, 3⟩ ⟨0, 2, 0, 1, 1⟩) :=
      lpol_poly_le_2 lpol_poly_valAt_xcore_2
        (lsubst_give (lsubst_give (lsubst_give (lsubst_bare _) hUE.2) lpol_pv_wk_held_d2_2) lpol_snd_var_2)
    have hBody := lpol_nat_mul lpol_fst_var_12 lpol_fst_var_2 hPvAt12 hPvAt2
    have hMap := lpol_list_map hCL12 hCL2 hBody.1 hBody.2
    have hSum12 := lpol_poly_le_12 lpol_nat_list_sum_xcore_12 (lpol_give_12 lpol_bare_12 hMap.1)
      (lsubst_give (lsubst_bare _) hMap.2)
    have hSum2 := lpol_poly_le_2 lpol_nat_list_sum_xcore_2 (lsubst_give (lsubst_bare _) hMap.2)
    have hOut2_12 := lpol_poly_le_12 hSum12 lpol_pv_hold_d2_12 (LogSubstLe.of_self _)
    have hOut2_2 := lpol_poly_le_2
      (c := QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata
        (let fact1 := QL.Named.Library.Poly.QL.PolyT.give.xdata (QL.Named.Library.Poly.QL.PolyT.give.xdata QL.Named.Library.Poly.QL.PolyT.given.xdata)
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
           (QL.Named.Library.Poly.QL.Poly.cons.xdata (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata (QL.Named.Library.Poly.QL.Poly.nat_size.xdata f1)) f124)))
      hSum2 (LogSubstLe.of_self _)
    have hOut1_12 := lpol_poly_le_12 hOut2_12 lpol_pv_hold_d1_12 (LogSubstLe.of_self _)
    have hOut1_2 := lpol_poly_le_2
      (c := QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata
        (QL.Named.Library.Poly.QL.Poly.nat_add.xdata
          (QL.Named.Library.Poly.QL.PolyT.give.xdata QL.Named.Library.Poly.QL.PolyT.given.xdata)
          QL.Named.Library.Poly.QL.PolyT.given.xdata))
      hOut2_2 (LogSubstLe.of_self _)
    exact ⟨hOut1_12, hOut1_2⟩
  have hle := lPolValXCoreCaps_le ls
  exact ⟨hraw.1.mono_le hle.1, hraw.2.mono_le hle.2⟩

private def lThreeBinaryOfBdCapRaw (sx12 sx2 sy12 sy2 sz12 sz2 ls : LogSummary) : LogSummary :=
  let sPv12 := lNatTer12Cap (lPolValXCore12Cap ls) sx12 sx2 sy12 sy2 sz12 sz2
  let sPv2 := lNatTer2Cap (lPolValXCore2Cap ls) sx2 sy2 sz2
  let sSub12 := lNatBin12Cap ⟨167, 18, 91, 256, 3⟩ sPv12 sPv2 ⟨4, 0, 0, 0, 1⟩ ⟨4, 0, 0, 0, 1⟩
  let sSub2 := lNatBin2Cap ⟨27, 5, 8, 256, 3⟩ sPv2 ⟨4, 0, 0, 0, 1⟩
  LogSummary.max (lOfBd12Cap sSub12 sSub2 ls) (lOfBd2Cap sSub2 ls)

def lThreeBinaryOfBdCapFast (sx12 sx2 sy12 sy2 sz12 sz2 ls : LogSummary) : LogSummary :=
  let k := lPolValKeySize ls
  let eb12 := fastMax (fastMax sx12.eb sy12.eb) sz12.eb
  let eb2 := fastMax (fastMax sx2.eb sy2.eb) sz2.eb
  let w12 := fastMax (fastMax sx12.width sy12.width) sz12.width
  let w2 := fastMax (fastMax sx2.width sy2.width) sz2.width
  let ed12 := fastMax (fastMax sx12.ed sy12.ed) sz12.ed
  let ed2 := fastMax (fastMax sx2.ed sy2.ed) sz2.ed
  let c12 := fastMax (fastMax sx12.count sy12.count) sz12.count
  let c2 := fastMax (fastMax sx2.count sy2.count) sz2.count
  let w2l := fastMax w2 ls.width
  ⟨Nat.add (fastMax (fastMax (fastMax eb12 k) (fastMax eb2 ls.eb)) (Nat.add (Nat.div w2l 4) (fastMax ed2 ls.ed))) 2100,
   fastMax w12 w2l,
   fastMax (fastMax ed12 (Nat.add ed2 580)) (Nat.add ls.ed 100),
   fastMax (fastMax (fastMax c12 (fastMax c2 ls.count)) (Nat.mul 2 w2l)) 256,
   3⟩

def lThreeBinaryOfBdCap (sx12 sx2 sy12 sy2 sz12 sz2 ls : LogSummary) : LogSummary :=
  let tMax := fastMax (fastMax (fastMax sx12.tiers sx2.tiers) (fastMax sy12.tiers sy2.tiers))
    (fastMax (fastMax sz12.tiers sz2.tiers) ls.tiers)
  cond (Nat.ble tMax 3)
    (lThreeBinaryOfBdCapFast sx12 sx2 sy12 sy2 sz12 sz2 ls)
    (lThreeBinaryOfBdCapRaw sx12 sx2 sy12 sy2 sz12 sz2 ls)

private theorem lThreeBinaryOfBdCapRaw_le_fast {sx12 sx2 sy12 sy2 sz12 sz2 ls : LogSummary}
    (hx1 : sx12.tiers ≤ 3) (hx2 : sx2.tiers ≤ 3) (hy1 : sy12.tiers ≤ 3) (hy2 : sy2.tiers ≤ 3)
    (hz1 : sz12.tiers ≤ 3) (hz2 : sz2.tiers ≤ 3) (hls : ls.tiers ≤ 3) :
    (lThreeBinaryOfBdCapRaw sx12 sx2 sy12 sy2 sz12 sz2 ls).Le
      (lThreeBinaryOfBdCapFast sx12 sx2 sy12 sy2 sz12 sz2 ls) := by
  set k := lPolValKeySize ls
  set eb12 := max (max sx12.eb sy12.eb) sz12.eb
  set eb2 := max (max sx2.eb sy2.eb) sz2.eb
  set w12 := max (max sx12.width sy12.width) sz12.width
  set w2 := max (max sx2.width sy2.width) sz2.width
  set ed12 := max (max sx12.ed sy12.ed) sz12.ed
  set ed2 := max (max sx2.ed sy2.ed) sz2.ed
  set c12 := max (max sx12.count sy12.count) sz12.count
  set c2 := max (max sx2.count sy2.count) sz2.count
  have heb12 : max (max sx12.eb sy12.eb) sz12.eb = eb12 := rfl
  have heb2 : max (max sx2.eb sy2.eb) sz2.eb = eb2 := rfl
  have hw12 : max (max sx12.width sy12.width) sz12.width = w12 := rfl
  have hw2 : max (max sx2.width sy2.width) sz2.width = w2 := rfl
  have hed12 : max (max sx12.ed sy12.ed) sz12.ed = ed12 := rfl
  have hed2 : max (max sx2.ed sy2.ed) sz2.ed = ed2 := rfl
  have hc12 : max (max sx12.count sy12.count) sz12.count = c12 := rfl
  have hc2 : max (max sx2.count sy2.count) sz2.count = c2 := rfl
  have hPv12 : (lNatTer12Cap (lPolValXCore12Cap ls) sx12 sx2 sy12 sy2 sz12 sz2).Le
      ⟨max (max eb12 k) (max eb2 (w2 / 4 + ed2)) + 1520, max w12 w2, max ed12 (ed2 + 570), max (max c12 (max c2 (2 * w2))) 256, 3⟩ := by
    have h := lNatTer12Cap_le_mono (LogSummary.Le.refl (lPolValXCore12Cap ls))
      (LogSummary.Le.refl sx12) (LogSummary.Le.refl sx2) (LogSummary.Le.refl sy12) (LogSummary.Le.refl sy2)
      (LogSummary.Le.refl sz12) (LogSummary.Le.refl sz2) (by dsimp [lPolValXCore12Cap]; exact le_rfl) hx1 hx2 hy1 hy2 hz1 hz2
    refine h.trans ?_
    clear h
    dsimp only [lPolValXCore12Cap]
    constructor <;> (dsimp only []; (try simp only [Nat.add_eq, heb12, heb2, hw12, hw2, hed12, hed2, hc12, hc2]); clear_value eb12 eb2 w12 w2 ed12 ed2 c12 c2; omega)
  have hPv2 : (lNatTer2Cap (lPolValXCore2Cap ls) sx2 sy2 sz2).Le
      ⟨max k (max eb2 (w2 / 4 + ed2)) + 790, w2, ed2 + 150, max (max c2 (2 * w2)) 256, 3⟩ := by
    have h := lNatTer2Cap_le_mono (LogSummary.Le.refl (lPolValXCore2Cap ls))
      (LogSummary.Le.refl sx2) (LogSummary.Le.refl sy2) (LogSummary.Le.refl sz2) (by dsimp [lPolValXCore2Cap]; exact le_rfl) hx2 hy2 hz2
    refine h.trans ?_
    clear h
    dsimp only [lPolValXCore2Cap]
    constructor <;> (dsimp only []; (try simp only [Nat.add_eq, heb2, hw2, hed2, hc2]); clear_value eb2 w2 ed2 c2; omega)
  have hSub12 : (lNatBin12Cap ⟨167, 18, 91, 256, 3⟩ _ _ ⟨4, 0, 0, 0, 1⟩ ⟨4, 0, 0, 0, 1⟩).Le
      ⟨max (max eb12 k) (max eb2 (w2 / 4 + ed2)) + 1650, max w12 w2, max ed12 (ed2 + 570), max (max c12 (max c2 (2 * w2))) 256, 3⟩ :=
    (lNatBin12Cap_le_mono (LogSummary.Le.refl ⟨167, 18, 91, 256, 3⟩) hPv12 hPv2
      (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl le_rfl le_rfl (by decide) (by decide)).trans
      (by clear_value eb12 eb2 w12 w2 ed12 ed2 c12 c2; constructor <;> (dsimp only []; (try simp only [Nat.max_zero]); omega))
  have hSub2 : (lNatBin2Cap ⟨27, 5, 8, 256, 3⟩ _ ⟨4, 0, 0, 0, 1⟩).Le
      ⟨max k (max eb2 (w2 / 4 + ed2)) + 930, w2, ed2 + 166, max (max c2 (2 * w2)) 256, 3⟩ :=
    (lNatBin2Cap_le_mono (LogSummary.Le.refl ⟨27, 5, 8, 256, 3⟩) hPv2 (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl le_rfl (by decide)).trans
      (by clear_value eb2 w2 ed2 c2; constructor <;> (dsimp only []; (try simp only [Nat.max_zero]); omega))
  have h12 : (lOfBd12Cap (lNatBin12Cap ⟨167, 18, 91, 256, 3⟩ (lNatTer12Cap (lPolValXCore12Cap ls) sx12 sx2 sy12 sy2 sz12 sz2)
        (lNatTer2Cap (lPolValXCore2Cap ls) sx2 sy2 sz2) ⟨4, 0, 0, 0, 1⟩ ⟨4, 0, 0, 0, 1⟩)
      (lNatBin2Cap ⟨27, 5, 8, 256, 3⟩ (lNatTer2Cap (lPolValXCore2Cap ls) sx2 sy2 sz2) ⟨4, 0, 0, 0, 1⟩) ls).Le
      ⟨max (max (max eb12 k) (max eb2 ls.eb)) (max w2 ls.width / 4 + max ed2 ls.ed) + 2100,
       max w12 (max w2 ls.width),
       max (max ed12 (ed2 + 580)) (ls.ed + 100),
       max (max (max c12 (max c2 ls.count)) (2 * max w2 ls.width)) 256,
       3⟩ := by
    have h := lOfBd12Cap_le_mono hSub12 hSub2 (LogSummary.Le.refl ls) le_rfl le_rfl hls
    refine h.trans ?_
    clear hPv12 hPv2 hSub12 hSub2 h
    clear_value eb12 eb2 w12 w2 ed12 ed2 c12 c2
    have hdiv : w2 / 4 ≤ max w2 ls.width / 4 := Nat.div_le_div_right (le_max_left _ _)
    refine ⟨?_, ?_, ?_, ?_, le_rfl⟩
    · dsimp only []
      set a1 := max (max eb12 k) (max eb2 ls.eb)
      set a2 := max w2 ls.width / 4 + max ed2 ls.ed
      have : eb12 ≤ a1 := le_trans (le_max_left _ _) (le_max_left _ _)
      have : k ≤ a1 := le_trans (le_max_right _ _) (le_max_left _ _)
      have : eb2 ≤ a1 := le_trans (le_max_left _ _) (le_max_right _ _)
      have : ls.eb ≤ a1 := le_trans (le_max_right _ _) (le_max_right _ _)
      have : w2 / 4 + ed2 ≤ a2 := Nat.add_le_add hdiv (le_max_left _ _)
      have : max w2 ls.width / 4 + max (ed2 + 166) ls.ed ≤ a2 + 166 := by omega
      clear_value a1 a2; omega
    · dsimp only []; omega
    · dsimp only []; omega
    · dsimp only []
      set b1 := max (max c12 (max c2 ls.count)) (2 * max w2 ls.width)
      have : c12 ≤ b1 := le_trans (le_max_left _ _) (le_max_left _ _)
      have : c2 ≤ b1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
      have : ls.count ≤ b1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
      have : 2 * w2 ≤ b1 := le_trans (Nat.mul_le_mul_left 2 (le_max_left _ _)) (le_max_right _ _)
      have : 2 * max w2 ls.width ≤ b1 := le_max_right _ _
      clear_value b1; omega
  have h2 : (lOfBd2Cap (lNatBin2Cap ⟨27, 5, 8, 256, 3⟩ (lNatTer2Cap (lPolValXCore2Cap ls) sx2 sy2 sz2) ⟨4, 0, 0, 0, 1⟩) ls).Le
      ⟨max (max (max eb12 k) (max eb2 ls.eb)) (max w2 ls.width / 4 + max ed2 ls.ed) + 2100,
       max w12 (max w2 ls.width),
       max (max ed12 (ed2 + 580)) (ls.ed + 100),
       max (max (max c12 (max c2 ls.count)) (2 * max w2 ls.width)) 256,
       3⟩ := by
    have h := lOfBd2Cap_le_mono hSub2 (LogSummary.Le.refl ls) le_rfl hls
    refine h.trans ?_
    clear hPv12 hPv2 hSub12 hSub2 h12 h
    clear_value eb12 eb2 w12 w2 ed12 ed2 c12 c2
    have hdiv : w2 / 4 ≤ max w2 ls.width / 4 := Nat.div_le_div_right (le_max_left _ _)
    refine ⟨?_, ?_, ?_, ?_, le_rfl⟩
    · dsimp only []
      set a1 := max (max eb12 k) (max eb2 ls.eb)
      set a2 := max w2 ls.width / 4 + max ed2 ls.ed
      have : k ≤ a1 := le_trans (le_max_right _ _) (le_max_left _ _)
      have : eb2 ≤ a1 := le_trans (le_max_left _ _) (le_max_right _ _)
      have : ls.eb ≤ a1 := le_trans (le_max_right _ _) (le_max_right _ _)
      have : w2 / 4 + ed2 ≤ a2 := Nat.add_le_add hdiv (le_max_left _ _)
      have : max w2 ls.width / 4 + max (ed2 + 166) ls.ed ≤ a2 + 166 := by omega
      clear_value a1 a2; omega
    · dsimp only []; omega
    · dsimp only []; omega
    · dsimp only []
      set b1 := max (max c12 (max c2 ls.count)) (2 * max w2 ls.width)
      have : c2 ≤ b1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
      have : ls.count ≤ b1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
      have : 2 * w2 ≤ b1 := le_trans (Nat.mul_le_mul_left 2 (le_max_left _ _)) (le_max_right _ _)
      have : 2 * max w2 ls.width ≤ b1 := le_max_right _ _
      clear_value b1; omega
  have htot := lMaxS_le_mono h12 h2
  dsimp only [lThreeBinaryOfBdCapRaw]
  refine htot.trans ?_
  clear hPv12 hPv2 hSub12 hSub2 h12 h2 htot
  dsimp only [lThreeBinaryOfBdCapFast]
  constructor
  all_goals (
    dsimp only []
    (try simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq, nat_div_eq_hdiv, heb12, heb2, hw12, hw2, hed12, hed2, hc12, hc2])
    clear_value eb12 eb2 w12 w2 ed12 ed2 c12 c2
    omega)

theorem logPol_of_bd_three_binary
    (hx hy hz : (BinaryTree × Pol) × Pol) (d : Pol)
    {sx12 sx2 sy12 sy2 sz12 sz2 ls : LogSummary}
    (hhx1 : LogPolLe hx.1.2 sx12) (hhx2 : LogPolLe hx.2 sx2)
    (hhy1 : LogPolLe hy.1.2 sy12) (hhy2 : LogPolLe hy.2 sy2)
    (hhz1 : LogPolLe hz.1.2 sz12) (hhz2 : LogPolLe hz.2 sz2)
    (hd : LogPolLe d ls) :
    let r := QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata hx hy hz d
    LogPolPairLe (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata r.1 r.2)
      (lThreeBinaryOfBdCap sx12 sx2 sy12 sy2 sz12 sz2 ls) := by
  have hraw :
      let r := QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata hx hy hz d
      LogPolPairLe (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata r.1 r.2)
        (lThreeBinaryOfBdCapRaw sx12 sx2 sy12 sy2 sz12 sz2 ls) := by
    have hpvx := logPol_pol_val_xcore d hd
    have hPv12 : LogPolLe (QL.Named.Library.Texts.QL.Poly.pol_val.xdata hx hy hz d).1.2
        (lNatTer12Cap (lPolValXCore12Cap ls) sx12 sx2 sy12 sy2 sz12 sz2) :=
      lpol_poly_le_12 hpvx.1
        (lpol_give_12 (lpol_give_12 (lpol_give_12 lpol_bare_12 hhx1) hhy1) hhz1)
        (lsubst_give (lsubst_give (lsubst_give (lsubst_bare _) hhx2) hhy2) hhz2)
    have hPv2 : LogPolLe (QL.Named.Library.Texts.QL.Poly.pol_val.xdata hx hy hz d).2
        (lNatTer2Cap (lPolValXCore2Cap ls) sx2 sy2 sz2) :=
      lpol_poly_le_2 hpvx.2
        (lsubst_give (lsubst_give (lsubst_give (lsubst_bare _) hhx2) hhy2) hhz2)
    have hSub := lpol_nat_sub hPv12 hPv2 lpol_const_one_12 lpol_const_one_2
    have hRes := lpol_of_bd hSub.1 hSub.2 hd
    exact ⟨hRes.1.mono_max_left, hRes.2.mono_max_right⟩
  dsimp only [lThreeBinaryOfBdCap] at hraw ⊢
  cases hble : Nat.ble (fastMax (fastMax (fastMax sx12.tiers sx2.tiers) (fastMax sy12.tiers sy2.tiers))
      (fastMax (fastMax sz12.tiers sz2.tiers) ls.tiers)) 3
  · simp only [Bool.cond_false]; exact hraw
  · simp only [Bool.cond_true]
    have ht := Nat.ble_eq.mp hble
    simp only [fastMax_eq_max] at ht
    have hle : (lThreeBinaryOfBdCapRaw sx12 sx2 sy12 sy2 sz12 sz2 ls).Le
        (lThreeBinaryOfBdCapFast sx12 sx2 sy12 sy2 sz12 sz2 ls) :=
      lThreeBinaryOfBdCapRaw_le_fast (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨hraw.1.mono_le hle, hraw.2.mono_le hle⟩

/-! ## 6. Split `LogPolPair2Le` Versions of the 3 Unary Bases (Zero `.1.2 → .2` Pollution!) -/

def lUnaryOfSzPol2CapFast (ls : LogSummary) : LogSummary :=
  let ek := Nat.add (fastMax ls.eb (fastSize (Nat.mul 3 ls.tiers))) 1
  let ed := Nat.add (fastSize ls.width) ls.ed
  ⟨Nat.add (fastMax ek ed) 620, 1, Nat.add ed 62, 256, 3⟩

private theorem lUnaryOfSzPol2Cap_le_fast (ls : LogSummary) :
    (lUnaryOfSzPol2Cap ls).Le (lUnaryOfSzPol2CapFast ls) := by
  set ek := Max.max ls.eb (3 * ls.tiers).size + 1
  set ed := ls.width.size + ls.ed
  have hSucc2 : (lNatUn2Cap ⟨11, 2, 1, 256, 3⟩ ⟨13, 1, 3, 256, 3⟩).Le ⟨130, 1, 15, 256, 3⟩ := by decide
  have hPow1_2 : (lNatBin2Cap ⟨24, 5, 6, 256, 3⟩ (lUnConst2Cap ek) ⟨4, 0, 0, 0, 1⟩).Le
      ⟨ek + 325, 0, 35, 256, 3⟩ :=
    (lNatBin2Cap_le_mono (LogSummary.Le.refl ⟨24, 5, 6, 256, 3⟩) (lUnConst2Cap_le ek) (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl le_rfl (by decide)).trans
      (by constructor <;> (dsimp only []; omega))
  have hPow2_2 : (lNatBin2Cap ⟨24, 5, 6, 256, 3⟩ (lUnConst2Cap ed) _).Le
      ⟨ed + 325, 1, 35, 256, 3⟩ :=
    (lNatBin2Cap_le_mono (LogSummary.Le.refl ⟨24, 5, 6, 256, 3⟩) (lUnConst2Cap_le ed) hSucc2 le_rfl le_rfl le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hMul2 : (lNatBin2Cap ⟨11, 3, 1, 256, 3⟩ _ _).Le ⟨max ek ed + 450, 1, 45, 256, 3⟩ :=
    (lNatBin2Cap_le_mono (LogSummary.Le.refl ⟨11, 3, 1, 256, 3⟩) hPow1_2 hPow2_2 le_rfl le_rfl le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hMon : (lPBdMonomialCap ⟨0, 1, 1, 1, 1⟩ ek ed).Le ⟨max ek ed + 35, 1, ed + 2, 256, 3⟩ := by
    have hp := lPowCap_le_of_tiers3 (a := ⟨0, 1, 1, 1, 1⟩) (by decide) ed
    have hm := lMulCap_le_mono (LogSummary.Le.refl ⟨ek, 0, 0, 0, 1⟩) hp (le_of_lt (by decide : 1 < 3)) le_rfl
    have ha := lAddCap_le_mono hm (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl (by decide)
    dsimp only [lPBdMonomialCap]; exact ha.trans (by constructor <;> (dsimp only []; omega))
  have h2 := lOfBd2Cap_le_mono hMul2 hMon le_rfl le_rfl
  dsimp only [lUnaryOfSzPol2Cap]
  refine h2.trans ?_
  dsimp only [lUnaryOfSzPol2CapFast]
  have hek : Nat.add (fastMax ls.eb (fastSize (Nat.mul 3 ls.tiers))) 1 = ek := by
    dsimp only [ek]; simp only [fastMax_eq_max, fastSize_eq_size, Nat.add_eq, Nat.mul_eq]
  have hed : Nat.add (fastSize ls.width) ls.ed = ed := by
    dsimp only [ed]; simp only [fastSize_eq_size, Nat.add_eq]
  rw [hek, hed]
  constructor <;> (dsimp only []; (try simp only [fastMax_eq_max, Nat.add_eq]); omega)

theorem logPolPair2_unary_of_sz (d₀ : (BinaryTree × Pol) × Pol) (p : Pol)
    {sd12 ls : LogSummary} (hd : LogPolLe d₀.1.2 sd12) (hp : LogPolLe p ls) :
    LogPolPair2Le (QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata d₀ p)
      (lUnaryOfSzPolCap sd12 ls) (lUnaryOfSzPol2CapFast ls) := by
  refine ⟨(logPol_unary_of_sz d₀ p hd hp).p12, ?_⟩
  have hk : (QL.Named.Library.Poly.QL.PBd.exists_lt.xdata p).1 ≤ 2 ^ (Max.max ls.eb (3 * ls.tiers).size + 1) :=
    hp.flat_bits_le_pow
  have hd₁ : (QL.Named.Library.Poly.QL.PBd.exists_lt.xdata p).2 ≤ 2 ^ (ls.width.size + ls.ed) :=
    hp.flat_deg_le_pow
  let base := QL.Named.Library.Poly.QL.Poly.resize.xdata
    (QL.Named.Library.Poly.QL.PolyU.toPoly.xdata
      (QL.Named.Library.Poly.QL.Poly.resize.xdata d₀
        (QL.Named.Library.Poly.QL.PBd.succ_mul.xdata QL.Named.Library.Poly.QL.PBd.sz.xdata
          (QL.Named.Library.Poly.QL.PBd.two_pow.xdata 1))))
    (QL.Named.Library.Poly.QL.PBd.add.xdata
      (QL.Named.Library.Poly.QL.PBd.mul.xdata (QL.Named.Library.Poly.QL.PBd.const.xdata 2)
        (QL.Named.Library.Poly.QL.PBd.lg.xdata QL.Named.Library.Poly.QL.PBd.sz.xdata))
      (QL.Named.Library.Poly.QL.PBd.const.xdata 1))
  have hBase12 : LogPolLe base.1.2 _ := lpol_toPoly_12
    (a := QL.Named.Library.Poly.QL.Poly.resize.xdata d₀
      (QL.Named.Library.Poly.QL.PBd.succ_mul.xdata QL.Named.Library.Poly.QL.PBd.sz.xdata
        (QL.Named.Library.Poly.QL.PBd.two_pow.xdata 1))) hd lpol_of_sz_resize_bd
  have hBase2 : LogPolLe base.2 ⟨13, 1, 3, 256, 3⟩ := lpol_monomial_base_bd
  have hSucc := lpol_nat_succ hBase12 hBase2
  have hUnK := lpol_un_const hk
  have hUnD := lpol_un_const hd₁
  have hPow1 := lpol_nat_pow lpol_const_two_12 lpol_const_two_2 hUnK.1 hUnK.2
  have hPow2 := lpol_nat_pow hSucc.1 hSucc.2 hUnD.1 hUnD.2
  have hMul := lpol_nat_mul hPow1.1 hPow1.2 hPow2.1 hPow2.2
  have hMon := lpol_pbd_monomial lpol_pbd_sz hk hd₁
  have hRes := lpol_of_bd hMul.1 hMul.2 hMon
  exact hRes.2.mono_le (lUnaryOfSzPol2Cap_le_fast ls)

theorem logPolPair2_unary_dgsPars (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    LogPolPair2Le (unary_dgsPars_xdata p)
      (lUnaryDgsParsPolCap ls) (lUnaryDgsParsPolCap ls) :=
  LogPolPair2Le.ofPairLe (logPol_unary_dgsPars p hp)

def lThreeBinaryOfBd2CapFast (sx2 sy2 sz2 ls : LogSummary) : LogSummary :=
  let k := lPolValKeySize ls
  let eb2 := fastMax (fastMax sx2.eb sy2.eb) sz2.eb
  let w2 := fastMax (fastMax sx2.width sy2.width) sz2.width
  let ed2 := fastMax (fastMax sx2.ed sy2.ed) sz2.ed
  let c2 := fastMax (fastMax sx2.count sy2.count) sz2.count
  ⟨Nat.add (fastMax (fastMax k (fastMax eb2 ls.eb))
     (Nat.add (Nat.div (fastMax w2 ls.width) 4) (fastMax ed2 ls.ed))) 1350,
   fastMax w2 ls.width,
   Nat.add (fastMax (Nat.add ed2 185) ls.ed) 20,
   fastMax (fastMax (fastMax c2 ls.count) (Nat.mul 2 (fastMax w2 ls.width))) 256,
   3⟩

def lThreeBinaryOfBd2Cap (sx2 sy2 sz2 ls : LogSummary) : LogSummary :=
  cond (Nat.ble (fastMax (fastMax sx2.tiers sy2.tiers) (fastMax sz2.tiers ls.tiers)) 3)
    (lThreeBinaryOfBd2CapFast sx2 sy2 sz2 ls)
    (lOfBd2Cap (lNatBin2Cap ⟨27, 5, 8, 256, 3⟩ (lNatTer2Cap (lPolValXCore2Cap ls) sx2 sy2 sz2) ⟨4, 0, 0, 0, 1⟩) ls)

private theorem lThreeBinaryOfBd2CapRaw_le_fast
    {sx2 sy2 sz2 ls : LogSummary}
    (hx2 : sx2.tiers ≤ 3) (hy2 : sy2.tiers ≤ 3) (hz2 : sz2.tiers ≤ 3) (hls : ls.tiers ≤ 3) :
    (lOfBd2Cap (lNatBin2Cap ⟨27, 5, 8, 256, 3⟩ (lNatTer2Cap (lPolValXCore2Cap ls) sx2 sy2 sz2) ⟨4, 0, 0, 0, 1⟩) ls).Le
      (lThreeBinaryOfBd2CapFast sx2 sy2 sz2 ls) := by
  set k := lPolValKeySize ls
  set eb2 := max (max sx2.eb sy2.eb) sz2.eb
  set w2 := max (max sx2.width sy2.width) sz2.width
  set ed2 := max (max sx2.ed sy2.ed) sz2.ed
  set c2 := max (max sx2.count sy2.count) sz2.count
  have hPv2 : (lNatTer2Cap (lPolValXCore2Cap ls) sx2 sy2 sz2).Le
      ⟨max (k + 750) (142 + max (eb2 + 33) (w2 / 4 + ed2)) + 102,
       w2, ed2 + 148, max (max c2 (2 * w2)) 256, 3⟩ := by
    have h := lNatTer2Cap_le_mono (LogSummary.Le.refl (lPolValXCore2Cap ls))
      (LogSummary.Le.refl sx2) (LogSummary.Le.refl sy2) (LogSummary.Le.refl sz2) le_rfl hx2 hy2 hz2
    refine h.trans ?_
    dsimp only [lPolValXCore2Cap]
    constructor <;> (dsimp only []; (try simp only [Nat.add_eq]); omega)
  have hSub2 : (lNatBin2Cap ⟨27, 5, 8, 256, 3⟩ (lNatTer2Cap (lPolValXCore2Cap ls) sx2 sy2 sz2) ⟨4, 0, 0, 0, 1⟩).Le
      ⟨max (k + 750) (142 + max (eb2 + 33) (w2 / 4 + ed2)) + 266,
       w2, ed2 + 166, max (max c2 (2 * w2)) 256, 3⟩ := by
    have h := lNatBin2Cap_le_mono (LogSummary.Le.refl ⟨27, 5, 8, 256, 3⟩) hPv2
      (LogSummary.Le.refl ⟨4, 0, 0, 0, 1⟩) le_rfl le_rfl (by decide)
    refine h.trans ?_
    clear h hPv2; clear_value k eb2 w2 ed2 c2
    constructor <;> (dsimp only []; omega)
  have h := lOfBd2Cap_le_mono hSub2 (LogSummary.Le.refl ls) le_rfl hls
  refine h.trans ?_
  clear h hSub2 hPv2
  dsimp only [lThreeBinaryOfBd2CapFast]
  simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq, nat_div_eq_hdiv]
  change (LogSummary.Le _ ⟨max (max k (max eb2 ls.eb)) (max w2 ls.width / 4 + max ed2 ls.ed) + 1350,
    max w2 ls.width, max (ed2 + 185) ls.ed + 20,
    max (max (max c2 ls.count) (2 * max w2 ls.width)) 256, 3⟩)
  clear_value k eb2 w2 ed2 c2
  have hdiv : w2 / 4 ≤ max w2 ls.width / 4 := Nat.div_le_div_right (le_max_left _ _)
  refine ⟨?_, ?_, ?_, ?_, le_rfl⟩
  · dsimp only []
    set a1 := max k (max eb2 ls.eb)
    set a2 := max w2 ls.width / 4 + max ed2 ls.ed
    have : k ≤ a1 := le_max_left _ _
    have : eb2 ≤ a1 := le_trans (le_max_left _ _) (le_max_right _ _)
    have : ls.eb ≤ a1 := le_trans (le_max_right _ _) (le_max_right _ _)
    have : w2 / 4 + ed2 ≤ a2 := Nat.add_le_add hdiv (le_max_left _ _)
    have : max w2 ls.width / 4 + max (ed2 + 166) ls.ed ≤ a2 + 166 := by omega
    clear_value a1 a2; omega
  · dsimp only []; omega
  · dsimp only []; omega
  · dsimp only []
    set b1 := max (max c2 ls.count) (2 * max w2 ls.width)
    have : c2 ≤ b1 := le_trans (le_max_left _ _) (le_max_left _ _)
    have : ls.count ≤ b1 := le_trans (le_max_right _ _) (le_max_left _ _)
    have : 2 * w2 ≤ b1 := le_trans (Nat.mul_le_mul_left 2 (le_max_left _ _)) (le_max_right _ _)
    have : 2 * max w2 ls.width ≤ b1 := le_max_right _ _
    clear_value b1; omega

theorem logPolPair2_of_bd_three_binary
    (hx hy hz : (BinaryTree × Pol) × Pol) (d : Pol)
    {sx12 sx2 sy12 sy2 sz12 sz2 ls : LogSummary}
    (hhx1 : LogPolLe hx.1.2 sx12) (hhx2 : LogPolLe hx.2 sx2)
    (hhy1 : LogPolLe hy.1.2 sy12) (hhy2 : LogPolLe hy.2 sy2)
    (hhz1 : LogPolLe hz.1.2 sz12) (hhz2 : LogPolLe hz.2 sz2)
    (hd : LogPolLe d ls) :
    let r := QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata hx hy hz d
    LogPolPair2Le (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata r.1 r.2)
      (lThreeBinaryOfBdCap sx12 sx2 sy12 sy2 sz12 sz2 ls)
      (lThreeBinaryOfBd2Cap sx2 sy2 sz2 ls) := by
  refine ⟨(logPol_of_bd_three_binary hx hy hz d hhx1 hhx2 hhy1 hhy2 hhz1 hhz2 hd).p12, ?_⟩
  have hraw2 :
      let r := QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata hx hy hz d
      LogPolLe (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata r.1 r.2).2
        (lOfBd2Cap (lNatBin2Cap ⟨27, 5, 8, 256, 3⟩ (lNatTer2Cap (lPolValXCore2Cap ls) sx2 sy2 sz2) ⟨4, 0, 0, 0, 1⟩) ls) := by
    have hpvx := logPol_pol_val_xcore d hd
    have hPv12 : LogPolLe (QL.Named.Library.Texts.QL.Poly.pol_val.xdata hx hy hz d).1.2
        (lNatTer12Cap (lPolValXCore12Cap ls) sx12 sx2 sy12 sy2 sz12 sz2) :=
      lpol_poly_le_12 hpvx.1
        (lpol_give_12 (lpol_give_12 (lpol_give_12 lpol_bare_12 hhx1) hhy1) hhz1)
        (lsubst_give (lsubst_give (lsubst_give (lsubst_bare _) hhx2) hhy2) hhz2)
    have hPv2 : LogPolLe (QL.Named.Library.Texts.QL.Poly.pol_val.xdata hx hy hz d).2
        (lNatTer2Cap (lPolValXCore2Cap ls) sx2 sy2 sz2) :=
      lpol_poly_le_2 hpvx.2
        (lsubst_give (lsubst_give (lsubst_give (lsubst_bare _) hhx2) hhy2) hhz2)
    have hSub := lpol_nat_sub hPv12 hPv2 lpol_const_one_12 lpol_const_one_2
    exact (lpol_of_bd hSub.1 hSub.2 hd).2
  dsimp only [lThreeBinaryOfBd2Cap]
  cases hble : Nat.ble (fastMax (fastMax sx2.tiers sy2.tiers) (fastMax sz2.tiers ls.tiers)) 3
  · simp only [Bool.cond_false]; exact hraw2
  · simp only [Bool.cond_true]
    have ht := Nat.ble_eq.mp hble
    simp only [fastMax_eq_max] at ht
    exact hraw2.mono_le (lThreeBinaryOfBd2CapRaw_le_fast (by omega) (by omega) (by omega) (by omega))

end QL.MLKEMn256
