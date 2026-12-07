/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.PolEval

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
  h.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)

theorem LogPolLe.mono_max_right {P : Pol} {s t : LogSummary} (h : LogPolLe P t) :
    LogPolLe P (LogSummary.max s t) :=
  h.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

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

def lUnaryOfSzPolCap (sd12 : LogSummary) (ls : LogSummary) : LogSummary :=
  LogSummary.max (lUnaryOfSzPol12Cap sd12 ls) (lUnaryOfSzPol2Cap ls)

theorem logPol_unary_of_sz (d₀ : (BinaryTree × Pol) × Pol) (p : Pol)
    {sd12 ls : LogSummary} (hd : LogPolLe d₀.1.2 sd12) (hp : LogPolLe p ls) :
    LogPolLe (QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata d₀ p).1.2 (lUnaryOfSzPolCap sd12 ls) ∧
    LogPolLe (QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata d₀ p).2 (lUnaryOfSzPolCap sd12 ls) := by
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

def lUnaryDgsParsPolCap (ls : LogSummary) : LogSummary :=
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

theorem logPol_unary_dgsPars (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    LogPolLe (unary_dgsPars_xdata p).1.2 (lUnaryDgsParsPolCap ls) ∧
    LogPolLe (unary_dgsPars_xdata p).2 (lUnaryDgsParsPolCap ls) := by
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

def lPolValXCore12Cap (ls : LogSummary) : LogSummary :=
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

def lPolValXCore2Cap (ls : LogSummary) : LogSummary :=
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

theorem logPol_pol_val_xcore (d : Pol) {ls : LogSummary} (hd : LogPolLe d ls) :
    LogPolLe (QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata d).1.2 (lPolValXCore12Cap ls) ∧
    LogPolLe (QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata d).2 (lPolValXCore2Cap ls) := by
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

def lThreeBinaryOfBdCap (sx12 sx2 sy12 sy2 sz12 sz2 ls : LogSummary) : LogSummary :=
  let sPv12 := lNatTer12Cap (lPolValXCore12Cap ls) sx12 sx2 sy12 sy2 sz12 sz2
  let sPv2 := lNatTer2Cap (lPolValXCore2Cap ls) sx2 sy2 sz2
  let sSub12 := lNatBin12Cap ⟨167, 18, 91, 256, 3⟩ sPv12 sPv2 ⟨4, 0, 0, 0, 1⟩ ⟨4, 0, 0, 0, 1⟩
  let sSub2 := lNatBin2Cap ⟨27, 5, 8, 256, 3⟩ sPv2 ⟨4, 0, 0, 0, 1⟩
  LogSummary.max (lOfBd12Cap sSub12 sSub2 ls) (lOfBd2Cap sSub2 ls)

theorem logPol_of_bd_three_binary
    (hx hy hz : (BinaryTree × Pol) × Pol) (d : Pol)
    {sx12 sx2 sy12 sy2 sz12 sz2 ls : LogSummary}
    (hhx1 : LogPolLe hx.1.2 sx12) (hhx2 : LogPolLe hx.2 sx2)
    (hhy1 : LogPolLe hy.1.2 sy12) (hhy2 : LogPolLe hy.2 sy2)
    (hhz1 : LogPolLe hz.1.2 sz12) (hhz2 : LogPolLe hz.2 sz2)
    (hd : LogPolLe d ls) :
    let r := QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata hx hy hz d
    LogPolLe (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata r.1 r.2).1.2
      (lThreeBinaryOfBdCap sx12 sx2 sy12 sy2 sz12 sz2 ls) ∧
    LogPolLe (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata r.1 r.2).2
      (lThreeBinaryOfBdCap sx12 sx2 sy12 sy2 sz12 sz2 ls) := by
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

end QL.MLKEMn256
