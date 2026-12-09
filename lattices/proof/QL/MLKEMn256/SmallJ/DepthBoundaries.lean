/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.LogTight
import QL.MLKEMn256.SmallJ.DepthCore
import Lean

/-!
# Parametric `treeDepth` Boundary Theorems for the 5 Non-Trivial `.xdata` Boundaries

Proves kernel-verified, side-condition-free parametric `treeDepth` bounds for the exact 5
`Pol`/`Nat`-dependent boundaries encountered when walking `smallJKeyFinderData.1.code`:
1. `QL.Poly.un_const.xcore.xdata` (`Nat.rec` on `min (c / 64) 1`)
2. `QL.Poly.un_pow.xcore.xdata` (`k : ℕ`)
3. `QL.Poly.pol_val.xcore.xdata` (`d : Pol`, using `TightPolLe d s`)
4. `QL.Ctx.Unary.of_sz.xdata` & `unary_dgsPars.xdata` (the two `Ctx.Unary` bases)
5. `QL.Ctx.Unary.ext.xdata`, `Ctx.Unary.cons.xdata`, `Ctx.Unary.sub.xdata` (the `Ctx.Unary`
   inductive step and wrappers, eliminating exponential `2^L` branching over `PSum.rec`).
-/

namespace QL.MLKEMn256

open QL QL.BinaryTree

/-! ## 0. Helper Tactic Wrapping `DepthCoreMeta.proveDepthCore` -/

section DepthCoreTactic

open Lean Meta Elab Tactic DepthCoreMeta

/-- Run `proveDepthCore` on the goal `treeDepth e ≤ B + C` (with `bVar` optional) and close it.
Automatically prints the discovered bound if `C` is too small. -/
def runDepthCoreTactic (bVar? : Option Expr) (extraStop : Name → Bool := fun _ => false)
    (hook : BoundaryHook M := fun _ => pure none) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let some (lhs, rhs) := matchLe? gType
      | throwError "depth_core: goal is not an inequality: {gType}"
    let .app (.const ``QL.MLKEMn256.treeDepth _) e := lhs.consumeMData
      | throwError "depth_core: LHS is not `treeDepth e`: {lhs}"
    let ((b, pf), st) ← (proveDepthCore extraStop hook e).run { bVar? := bVar? }
    let fullPf := wrapLiveBindings st.entries pf
    let matchAdd? (x : Expr) : Option (Expr × Expr) :=
      match x.consumeMData with
      | .app (.app (.const ``Nat.add _) a) b => some (a, b)
      | .app (.app (.app (.app (.app (.app (.const ``HAdd.hAdd _) _) _) _) _) a) b => some (a, b)
      | _ => none
    -- Determine target constant `cTarget` from `rhs` (`cTarget` or `B + cTarget`)
    let pfFinal ← match b, bVar? with
      | .const c, none =>
        match natLit? rhs with
        | some cTgt =>
          if c == cTgt then pure fullPf
          else if c ≤ cTgt then
            pure (mkApp5 (mkConst ``td_mono) e (mkNatLit c) (mkNatLit cTgt) fullPf (mkNatLeProof c cTgt))
          else throwError "depth_core: computed const bound {c} > target {cTgt}"
        | none => throwError "depth_core: RHS is not a Nat literal: {rhs}"
      | .const c, some bVar =>
        match matchAdd? rhs with
        | some (_, cTgtExpr) =>
          let some cTgt := natLit? cTgtExpr
            | throwError "depth_core: RHS offset is not a Nat literal: {cTgtExpr}"
          if c ≤ cTgt then
            let pfLift := mkApp3 (mkConst ``td_lift_const) e (mkNatLit c) fullPf |>.app bVar
            if c == cTgt then pure pfLift
            else pure (mkApp6 (mkConst ``td_param_mono) e bVar (mkNatLit c) (mkNatLit cTgt) pfLift (mkNatLeProof c cTgt))
          else throwError "depth_core: computed const bound {c} > target offset {cTgt}"
        | none =>
          if rhs == bVar && c == 0 then
            pure (mkApp3 (mkConst ``td_lift_const) e (mkNatLit 0) fullPf |>.app bVar)
          else throwError "depth_core: unexpected parametric RHS: {rhs}"
      | .param c, some bVar =>
        match matchAdd? rhs with
        | some (_, cTgtExpr) =>
          let some cTgt := natLit? cTgtExpr
            | throwError "depth_core: RHS offset is not a Nat literal: {cTgtExpr}"
          if c == cTgt then pure fullPf
          else if c ≤ cTgt then
            pure (mkApp6 (mkConst ``td_param_mono) e bVar (mkNatLit c) (mkNatLit cTgt) fullPf (mkNatLeProof c cTgt))
          else throwError "depth_core: computed param bound B + {c} > target B + {cTgt}"
        | none =>
          if rhs == bVar && c == 0 then pure fullPf
          else throwError "depth_core: computed param bound B + {c}, unexpected RHS: {rhs}"
      | .param _, none =>
        throwError "depth_core: internal error (param bound without bVar)"
    goal.assign pfFinal

elab "depth_core" : tactic => runDepthCoreTactic none
elab "depth_core_param" b:ident : tactic => withMainContext do
  let bExpr ← Elab.Term.elabTerm b none
  runDepthCoreTactic (some bExpr)
elab "depth_core_param_stop" b:ident s:ident : tactic => withMainContext do
  let bExpr ← Elab.Term.elabTerm b none
  let stopName ← Lean.realizeGlobalConstNoOverload s
  runDepthCoreTactic (some bExpr) (extraStop := fun nm => nm == stopName)

end DepthCoreTactic

/-! ## 1. `QL.Poly.un_pow.xcore.xdata` and `QL.Poly.un_const.xcore.xdata` -/

theorem treeDepth_un_pow_xcore_le (k : ℕ) :
    treeDepth (QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata k).1.1 ≤ k.size + 104 := by
  generalize hB : k.size = B
  have hk : k.size ≤ B := le_of_eq hB
  depth_core_param B

private theorem td_un_const_br0 (c : ℕ) :
    treeDepth (QL.Named.Library.Poly.QL.Poly.const.xdata (QL.UnaryNumber.mk (c % 64))).1.1 ≤ 65 := by
  have hu : treeDepth (QL.enc (QL.UnaryNumber.mk (c % 64))) ≤ 63 :=
    td_enc_unaryNumber_of_le (by dsimp; omega)
  depth_core

private theorem td_un_const_br1 (c : ℕ) :
    treeDepth (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata
      (QL.Named.Library.Poly.QL.Poly.const.xdata c)
      (QL.Named.Library.Poly.QL.PBd.const.xdata c)).1.1 ≤ c.size + 88 := by
  generalize hB : c.size = B
  have hc : c.size ≤ B := le_of_eq hB
  depth_core_param B

theorem treeDepth_un_const_xcore_le (c : ℕ) :
    treeDepth (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata c).1.1 ≤ c.size + 88 := by
  change treeDepth (Nat.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (QL.Named.Library.Poly.QL.Poly.const.xdata (QL.UnaryNumber.mk (c % 64)))
    (fun _ _ => QL.Named.Library.Poly.QL.PolyU.of_bd.xdata
      (QL.Named.Library.Poly.QL.Poly.const.xdata c)
      (QL.Named.Library.Poly.QL.PBd.const.xdata c))
    (min (c / 64) 1)).1.1 ≤ c.size + 88
  have hle : min (c / 64) 1 ≤ 1 := Nat.min_le_right _ _
  cases h : min (c / 64) 1 with
  | zero =>
    exact (td_un_const_br0 c).trans (by omega)
  | succ k =>
    cases k with
    | zero =>
      exact td_un_const_br1 c
    | succ _ =>
      omega

theorem treeDepth_un_const_xcore_of_le {c N : ℕ} (h : c ≤ N) :
    treeDepth (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata c).1.1 ≤ N.size + 88 :=
  (treeDepth_un_const_xcore_le c).trans (Nat.add_le_add_right (Nat.size_le_size h) 88)

/-! ## 2. `QL.Poly.pol_val.xcore.xdata` -/

/-- Parametric hole bound for `QL.Poly.pol_val.xcore.xdata d` given `TightPolLe d s`. -/
@[reducible] def polValHole (s : PolSummary) : ℕ :=
  max ((max s.bits (s.width * s.maxDeg)).size + 1)
      (s.tiers + max (s.bits + 3) (s.count + s.maxDeg.size + 13))

private theorem size_succ_le_bits_succ (f : Factor) : (f.lead + 1).size ≤ f.bits + 1 := by
  have h1 : f.lead < 2 ^ f.lead.size := Nat.lt_size_self f.lead
  have h2 : f.lead + 1 < 2 ^ (f.lead.size + 1) := by
    rw [pow_succ]; have : 1 ≤ 2 ^ f.lead.size := Nat.one_le_two_pow; omega
  have h3 : (f.lead + 1).size ≤ f.lead.size + 1 := Nat.size_le.mpr h2
  have h4 : f.lead.size ≤ f.bits := by unfold Factor.bits; omega
  omega

private theorem td_enc_pol_val_list (d : Pol) {s : PolSummary} (hs : TightPolLe d s)
    (f : Monomial → List ℕ)
    (hf : ∀ a, MonoLe a s.width s.maxDeg → (f a).length ≤ 10 ∧ ∀ x ∈ f a, x ≤ s.maxDeg) :
    treeDepth (QL.enc (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map f t.monos)) d.tiers)) ≤
      s.tiers + max (s.bits + 3) (s.count + s.maxDeg.size + 13) := by
  have hlist := td_enc_list (xs := List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map f t.monos)) d.tiers)
    (B := max (s.bits + 3) (s.count + s.maxDeg.size + 13)) (by
      intro y hy
      rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
      let ⟨htb, htl, htm⟩ := hs.2 t ht
      have hlead : treeDepth (QL.enc (t.factor.lead + 1)) ≤ s.bits + 2 := by
        have hsz := size_succ_le_bits_succ t.factor
        exact (td_enc_nat (t.factor.lead + 1)).trans (by omega)
      have hexp : treeDepth (QL.enc t.factor.exp) ≤ s.bits.size + 1 := by
        have he : t.factor.exp ≤ s.bits := by
          have : t.factor.exp ≤ t.factor.bits := by unfold Factor.bits; omega
          omega
        exact td_enc_nat_of_le he
      have hmonos : treeDepth (QL.enc (List.map f t.monos)) ≤ s.count + s.maxDeg.size + 11 := by
        have hm1 := td_enc_list (xs := List.map f t.monos) (B := s.maxDeg.size + 11) (by
          intro z hz
          rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
          let ⟨hlen, hmem⟩ := hf a (htm a ha)
          have hl1 := td_enc_list (xs := f a) (B := s.maxDeg.size + 1) (fun x hx =>
            td_enc_nat_of_le (hmem x hx))
          omega)
        have hmlen : (List.map f t.monos).length ≤ s.count := by
          rw [List.length_map]; exact htl
        omega
      have hp1 := td_enc_prod hexp hmonos
      have hp2 := td_enc_prod hlead hp1
      have hbsz : s.bits.size ≤ s.bits := Nat.size_le_self s.bits
      omega)
  have hlen : (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map f t.monos)) d.tiers).length ≤ s.tiers := by
    rw [List.length_map]; exact hs.1
  omega

private theorem power_lin_le_deg (p : Power) : p.lin ≤ p.deg := by
  unfold Power.deg; omega

private theorem power_log_le_deg (p : Power) : p.log ≤ p.deg := by
  unfold Power.deg; omega

/-- Access the private `QL.spread` constant cleanly by its exact environment name. -/
elab "pol_spread" : term =>
  pure <| Lean.mkConst <|
    Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `_private.QL.Data.Sizes.Binary 0) "QL") "spread"

theorem pol_spread_le (a : Monomial) {w d : ℕ} (ha : MonoLe a w d) :
    (pol_spread a).length ≤ 10 ∧ ∀ x ∈ pol_spread a, x ≤ d := by
  rcases a with _ | ⟨p, _ | ⟨q, _ | ⟨r, tl⟩⟩⟩
  · change ([] : List ℕ).length ≤ 10 ∧ ∀ x ∈ ([] : List ℕ), x ≤ d
    simp
  · change ([0, 0, 0, 0, 0, 0, 0, 0, p.lin, p.log] : List ℕ).length ≤ 10 ∧
      ∀ x ∈ ([0, 0, 0, 0, 0, 0, 0, 0, p.lin, p.log] : List ℕ), x ≤ d
    have hp : p.deg ≤ d := ha.2 p (List.mem_cons_self ..)
    have h1 := power_lin_le_deg p; have h2 := power_log_le_deg p
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · change ([p.lin, p.log, 0, 0, 0, 0, q.lin, q.log] : List ℕ).length ≤ 10 ∧
      ∀ x ∈ ([p.lin, p.log, 0, 0, 0, 0, q.lin, q.log] : List ℕ), x ≤ d
    have hp : p.deg ≤ d := ha.2 p (List.mem_cons_self ..)
    have hq : q.deg ≤ d := ha.2 q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h1 := power_lin_le_deg p; have h2 := power_log_le_deg p
    have h3 := power_lin_le_deg q; have h4 := power_log_le_deg q
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · change ([p.lin, p.log, q.lin, q.log, r.lin, r.log] : List ℕ).length ≤ 10 ∧
      ∀ x ∈ ([p.lin, p.log, q.lin, q.log, r.lin, r.log] : List ℕ), x ≤ d
    have hp : p.deg ≤ d := ha.2 p (List.mem_cons_self ..)
    have hq : q.deg ≤ d := ha.2 q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hr : r.deg ≤ d := ha.2 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have h1 := power_lin_le_deg p; have h2 := power_log_le_deg p
    have h3 := power_lin_le_deg q; have h4 := power_log_le_deg q
    have h5 := power_lin_le_deg r; have h6 := power_log_le_deg r
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Parametric `treeDepth` bound for `QL.Poly.pol_val.xcore.xdata d` given `TightPolLe d s`. -/
theorem treeDepth_pol_val_xcore_le (d : Pol) {s : PolSummary} (hs : TightPolLe d s) :
    treeDepth (QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata d).1.1 ≤ polValHole s + 400 := by
  generalize hB : polValHole s = B
  have hE : treeDepth (QL.enc (List.foldr max 0 (List.map (fun t => max t.factor.exp t.deg) d.tiers))) ≤ B := by
    have h1 := td_enc_nat_of_le (TightPolLe.pol_val_E_le hs)
    rw [← hB]; unfold polValHole; omega
  have hL : treeDepth (QL.enc (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map pol_spread t.monos)) d.tiers)) ≤ B := by
    have h1 := td_enc_pol_val_list d hs pol_spread (fun a ha => pol_spread_le a ha)
    rw [← hB]; unfold polValHole; omega
  depth_core_param B

/-! ## 3. `QL.Ctx.Unary.of_sz.xdata` and `unary_dgsPars.xdata` -/

theorem treeDepth_unary_of_sz_le (d₀ : (BinaryTree × Pol) × Pol) (p : Pol)
    {D₀ : ℕ} {s : PolSummary}
    (hd : treeDepth d₀.1.1 ≤ D₀) (hp : TightPolLe p s) :
    treeDepth (QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata d₀ p).1.1 ≤
      max D₀ (max ((s.bits + 3 * s.tiers).size + 88) ((s.width * s.maxDeg).size + 88)) + 200 := by
  generalize hB : max D₀ (max ((s.bits + 3 * s.tiers).size + 88) ((s.width * s.maxDeg).size + 88)) = B
  have hd' : treeDepth d₀.1.1 ≤ B := by omega
  have hbits : treeDepth (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata (QL.Named.Library.Poly.QL.PBd.exists_lt.xdata p).1).1.1 ≤ B := by
    have h1 := treeDepth_un_const_xcore_of_le hp.flat_bits_le
    exact h1.trans (by omega)
  have hdeg : treeDepth (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata (QL.Named.Library.Poly.QL.PBd.exists_lt.xdata p).2).1.1 ≤ B := by
    have h1 := treeDepth_un_const_xcore_of_le hp.flat_deg_le
    exact h1.trans (by omega)
  have hbits' : treeDepth (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata p.flat.bits).1.1 ≤ B := hbits
  have hdeg' : treeDepth (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata p.flat.deg).1.1 ≤ B := hdeg
  depth_core_param_stop B QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata
elab "unary_dgsPars_xdata" : term =>
  pure <| Lean.mkConst <|
    Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr
      (Lean.Name.mkNum `QL.Named.Shared.Reports.QL.priv.QL.P01.Dense.Gauss 0) "QL") "unary_dgsPars") "xdata"

private theorem mem_deg_le_sum_deg {a : Monomial} {p : Power} (hp : p ∈ a) : p.deg ≤ a.sum.deg := by
  induction a with
  | nil => cases hp
  | cons q r ih =>
    have hadd : (q + r.sum).deg = q.deg + r.sum.deg := by
      unfold Power.deg
      change (q.lin + r.sum.lin) + (q.log + r.sum.log) = (q.lin + q.log) + (r.sum.lin + r.sum.log)
      omega
    rw [List.sum_cons, hadd]
    rcases List.mem_cons.mp hp with rfl | hr
    · omega
    · have := ih hr; omega

theorem tier_top_degAt_le_deg (t : Tier) (j : ℕ) : t.top (fun x => x.degAt j) ≤ t.deg := by
  unfold Tier.deg Tier.top
  have aux : ∀ A : List Monomial, (A.map (fun x => x.degAt j)).foldr Max.max 0 ≤ (A.map (·.sum.deg)).foldr Max.max 0 := by
    intro A; induction A with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.foldr_cons]
      have h1 : a.degAt j ≤ a.sum.deg := by
        unfold Monomial.degAt
        by_cases hj : j < a.length
        · rw [List.getD_eq_getElem _ _ hj]
          exact mem_deg_le_sum_deg (List.getElem_mem hj)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
          cases a with
          | nil => simp only [List.headD_nil]; exact Nat.zero_le _
          | cons q r' => exact mem_deg_le_sum_deg (List.mem_cons_self ..)
      omega
  exact aux t.monos

set_option maxRecDepth 20000 in
theorem treeDepth_unary_dgsPars_le (p : Pol) {s : PolSummary} (hp : TightPolLe p s) :
    treeDepth (unary_dgsPars_xdata p).1.1 ≤
      max (s.bits + 3 * s.tiers).size (s.width * s.maxDeg).size + 500 := by
  generalize hB : max (s.bits + 3 * s.tiers).size (s.width * s.maxDeg).size = B
  have h1 : (QL.Named.Library.Poly.QL.PBd.exists_two.xdata p).1.size ≤ B := by
    have := Nat.size_le_size hp.flat_bits_le; change p.flat.bits.size ≤ B; omega
  have h2 : (QL.Named.Library.Poly.QL.PBd.exists_two.xdata p).2.1.size ≤ B := by
    have := Nat.size_le_size ((tier_top_degAt_le_deg p.flat 0).trans hp.flat_deg_le)
    change (p.flat.top fun x => x.degAt 0).size ≤ B; omega
  have h3 : (QL.Named.Library.Poly.QL.PBd.exists_two.xdata p).2.2.size ≤ B := by
    have := Nat.size_le_size ((tier_top_degAt_le_deg p.flat 1).trans hp.flat_deg_le)
    change (p.flat.top fun x => x.degAt 1).size ≤ B; omega
  depth_core_param B

/-! ## 4. `QL.Ctx.Unary.ext.xdata`, `Ctx.Unary.cons.xdata`, `Ctx.Unary.sub.xdata` -/

theorem treeDepth_unary_sub_le (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {D : ℕ}
    (hd : treeDepth (h p).1.1 ≤ D) :
    treeDepth (QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata h p).1.1 ≤ D := hd

private theorem td_unary_ext_inr (a b : (BinaryTree × Pol) × Pol) (d : ℕ) {B : ℕ}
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
                (QL.Named.Library.Poly.QL.PBd.const.xdata 2)))
            d)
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

/-- Summary for the `.inl` recursive call of `Ctx.Unary.ext`. -/
@[reducible] def extInlCap (s : PolSummary) : PolSummary :=
  tAddCap (tSideCap s) (tAddCap (tSideCap s) ⟨1, 0, 0, 1, 1⟩)

theorem treeDepth_unary_ext_le
    (h : Pol → (BinaryTree × Pol) × Pol) (H : PolSummary → ℕ)
    (hh : ∀ q sq, TightPolLe q sq → treeDepth (h q).1.1 ≤ H sq)
    (p : Pol) {s : PolSummary} (hp : TightPolLe p s) :
    treeDepth (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p).1.1 ≤
      max (H (extInlCap s)) (max (H (tSideCap s)) (s.maxDeg.size + 104)) + 200 := by
  change treeDepth (PSum.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (fun _ => QL.Named.Library.Poly.QL.Poly.weaken.xdata
      (h ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) [])))))
    (fun _ => QL.Named.Library.Poly.QL.Poly.resize.xdata
      (QL.Named.Library.Poly.QL.Poly.un_add.xdata
        (QL.Named.Library.Poly.QL.Poly.weaken.xdata (h (p.side Tier.low)))
        (QL.Named.Library.Poly.QL.Poly.un_mul.xdata
          (QL.Named.Library.Poly.QL.Poly.un_pow.xdata
            (QL.Named.Library.Poly.QL.Poly.resize.xdata
              (QL.Named.Library.Poly.QL.Poly.un_succ.xdata
                (QL.Named.Library.Poly.QL.Poly.un_leafCount.xdata
                  QL.Named.Library.Poly.QL.Poly.var.xdata))
              (QL.Named.Library.Poly.QL.PBd.add.xdata
                QL.Named.Library.Poly.QL.PBd.var.xdata
                (QL.Named.Library.Poly.QL.PBd.const.xdata 2)))
            (p.top fun x => (x.headD 0).deg))
          (QL.Named.Library.Poly.QL.Poly.weaken.xdata
            (QL.Named.Library.Poly.QL.Poly.un_succ.xdata (h (p.side Tier.high))))))
      _)
    (if unread : (p.top fun x => (x.headD 0).deg) = 0 then PSum.inl unread else PSum.inr unread)).1.1 ≤ _
  split
  · dsimp only
    have h1 : TightPolLe (Pol.one (Factor.above (1 + 1) 0) []) ⟨1, 0, 0, 1, 1⟩ :=
      TightPolLe.of_one (by decide) (by simp) (fun _ h => by cases h)
    have hinl : TightPolLe ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) [])))
        (extInlCap s) :=
      hp.of_side_low.of_add (hp.of_side_high.of_add h1)
    have hrec := hh _ _ hinl
    have hw : treeDepth (QL.Named.Library.Poly.QL.Poly.weaken.xdata
        (h ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) []))))).1.1 ≤
        max 7 (max 3 (H (extInlCap s)) + 1) + 1 := by
      rw [xdata_poly_weaken_eq]
      exact td_comp td_fst hrec
    omega
  · dsimp only
    have ha := hh _ _ hp.of_side_low
    have hb := hh _ _ hp.of_side_high
    have hd := (treeDepth_un_pow_xcore_le (p.top fun x => (x.headD 0).deg)).trans
      (Nat.add_le_add_right (Nat.size_le_size hp.top_headD_deg_le) 104)
    let B := max (H (extInlCap s)) (max (H (tSideCap s)) (s.maxDeg.size + 104))
    have hres := td_unary_ext_inr (h (p.side Tier.low)) (h (p.side Tier.high))
      (p.top fun x => (x.headD 0).deg) (B := B) (by omega) (by omega) (by omega)
    exact hres

theorem td_cons_le_ext :
    treeDepth QL.Named.Library.Poly.QL.Ctx.cons_le_ext.xdata.1.1 ≤ 10 := by
  depth_core

/-- `Pol.self` summary: every `j` maps to `(Pol.one 1 [replicate j 0 ++ [1, 0]], Pol.one 1 [replicate j 0 ++ [1]])`.
WAIT: notice `Pol.self j` has width `j + 2`, so `Pol.subst Pol.self` on `p` with width `s.width` uses
only `j < s.width`, giving width `≤ s.width + 1`! -/
theorem treeDepth_unary_cons_le
    (h : Pol → (BinaryTree × Pol) × Pol) (H : PolSummary → ℕ)
    (hh : ∀ q sq, TightPolLe q sq → treeDepth (h q).1.1 ≤ H sq)
    (p : Pol) {s : PolSummary} (hp : TightPolLe (p.subst Pol.self) s) :
    treeDepth (QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata h p).1.1 ≤
      max (H (extInlCap s)) (max (H (tSideCap s)) (s.maxDeg.size + 104)) + 212 := by
  change treeDepth (BinaryTree.comp
    QL.Named.Library.Poly.QL.Ctx.cons_le_ext.xdata.1.1
    (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h (p.subst Pol.self)).1.1) ≤ _
  have hext := treeDepth_unary_ext_le h H hh (p.subst Pol.self) hp
  have hcomp := td_comp td_cons_le_ext hext
  omega

/-! ## 5. Log-Scale (`LogPolLe`) Boundary Theorems & `BinaryTree.size` Bridge -/

theorem treeSize_le_two_pow_depth (t : BinaryTree) : t.size ≤ 2 ^ treeDepth t := by
  induction t with
  | nil =>
    change 1 ≤ 2 ^ 0
    decide
  | cons a b iha ihb =>
    change a.size + b.size ≤ 2 ^ (max (treeDepth a) (treeDepth b) + 1)
    exact le_trans (Nat.add_le_add iha ihb) (two_pow_add_two_pow_le _ _)

theorem treeSize_le_two_pow_of_depth {t : BinaryTree} {D : ℕ} (h : treeDepth t ≤ D) :
    t.size ≤ 2 ^ D :=
  le_trans (treeSize_le_two_pow_depth t) (Nat.pow_le_pow_right (by omega) h)

theorem LogPolLe.of_one_above_le_pow {n e : ℕ} (hn : n ≤ 2 ^ e) :
    LogPolLe (Pol.one (Factor.above (n + 1) 0) []) ⟨(e + 4).size, 0, 0, 0, 1⟩ :=
  LogPolLe.of_one_above_size (le_trans (Nat.size_le_size hn) (size_two_pow_le e))

theorem treeDepth_un_const_xcore_of_le_pow {c e : ℕ} (h : c ≤ 2 ^ e) :
    treeDepth (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata c).1.1 ≤ e + 89 := by
  have h1 := treeDepth_un_const_xcore_of_le h
  have h2 := size_two_pow_le e
  omega

theorem treeDepth_un_pow_xcore_of_le_pow {k e : ℕ} (h : k ≤ 2 ^ e) :
    treeDepth (QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata k).1.1 ≤ e + 105 := by
  have h1 := treeDepth_un_pow_xcore_le k
  have h2 : k.size ≤ e + 1 := le_trans (Nat.size_le_size h) (size_two_pow_le e)
  omega

/-- Bignum-free log-scale hole bound for `QL.Poly.pol_val.xcore.xdata d` given `LogPolLe d ls`. -/
@[reducible] def logPolValHole (ls : LogSummary) : ℕ :=
  max (Max.max ls.eb (ls.width.size + ls.ed) + 2)
      (ls.tiers + max 19 (max (ls.eb + 4) (ls.count + ls.ed + 14)))

theorem td_enc_pol_val_list_log (d : Pol) {ls : LogSummary} (hs : LogPolLe d ls)
    (f : Monomial → List ℕ)
    (hf : ∀ a, MonoLe a ls.width (2 ^ ls.ed) → (f a).length ≤ 10 ∧ ∀ x ∈ f a, x ≤ 2 ^ ls.ed) :
    treeDepth (QL.enc (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map f t.monos)) d.tiers)) ≤
      ls.tiers + max 19 (max (ls.eb + 4) (ls.count + ls.ed + 14)) := by
  have hlist := td_enc_list (xs := List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map f t.monos)) d.tiers)
    (B := max 19 (max (ls.eb + 4) (ls.count + ls.ed + 14))) (by
      intro y hy
      rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
      let ⟨htb, htl, htm⟩ := hs.1.2 t ht
      dsimp only [LogSummary.toPolSummary] at htb htl htm
      have hlead_lt : t.factor.lead < 2 ^ 16 := hs.2 t ht
      have hlead : treeDepth (QL.enc (t.factor.lead + 1)) ≤ 18 := by
        have hle : t.factor.lead + 1 ≤ 2 ^ 16 := hlead_lt
        have hsz : (t.factor.lead + 1).size ≤ 17 :=
          le_trans (Nat.size_le_size hle) (size_two_pow_le 16)
        exact td_enc_nat_of_size hsz
      have hexp : treeDepth (QL.enc t.factor.exp) ≤ ls.eb + 2 := by
        have he : t.factor.exp ≤ 2 ^ ls.eb := by
          have : t.factor.exp ≤ t.factor.bits := by unfold Factor.bits; omega
          omega
        exact td_enc_nat_of_size (le_trans (Nat.size_le_size he) (size_two_pow_le ls.eb))
      have hmonos : treeDepth (QL.enc (List.map f t.monos)) ≤ ls.count + ls.ed + 12 := by
        have hm1 := td_enc_list (xs := List.map f t.monos) (B := ls.ed + 12) (by
          intro z hz
          rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
          let ⟨hlen, hmem⟩ := hf a (htm a ha)
          have hl1 := td_enc_list (xs := f a) (B := ls.ed + 2) (fun x hx =>
            td_enc_nat_of_size (le_trans (Nat.size_le_size (hmem x hx)) (size_two_pow_le ls.ed)))
          omega)
        have hmlen : (List.map f t.monos).length ≤ ls.count := by
          rw [List.length_map]; exact htl
        omega
      have hp1 := td_enc_prod hexp hmonos
      have hp2 := td_enc_prod hlead hp1
      omega)
  have hlen : (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map f t.monos)) d.tiers).length ≤ ls.tiers := by
    rw [List.length_map]; exact hs.1.1
  omega

theorem treeDepth_pol_val_xcore_log_le (d : Pol) {ls : LogSummary} (hs : LogPolLe d ls) :
    treeDepth (QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata d).1.1 ≤ logPolValHole ls + 400 := by
  generalize hB : logPolValHole ls = B
  have hE : treeDepth (QL.enc (List.foldr max 0 (List.map (fun t => max t.factor.exp t.deg) d.tiers))) ≤ B := by
    have h1 := TightPolLe.pol_val_E_le hs.1
    have hwd : ls.width * 2 ^ ls.ed ≤ 2 ^ (ls.width.size + ls.ed) := nat_mul_two_pow_le ls.width ls.ed
    have h2 : List.foldr max 0 (List.map (fun t => max t.factor.exp t.deg) d.tiers) ≤
        2 ^ Max.max ls.eb (ls.width.size + ls.ed) := by
      refine le_trans h1 (max_le ?_ ?_)
      · exact Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      · exact le_trans hwd (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have h3 := td_enc_nat_of_size (le_trans (Nat.size_le_size h2) (size_two_pow_le _))
    rw [← hB]; unfold logPolValHole; omega
  have hL : treeDepth (QL.enc (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map pol_spread t.monos)) d.tiers)) ≤ B := by
    have h1 := td_enc_pol_val_list_log d hs pol_spread (fun a ha => pol_spread_le a ha)
    rw [← hB]; unfold logPolValHole; omega
  depth_core_param B

@[reducible] def logUnaryOfSzBound (D₀ : ℕ) (ls : LogSummary) : ℕ :=
  max D₀ (max (Max.max ls.eb (3 * ls.tiers).size + 90) (ls.width.size + ls.ed + 89)) + 200

theorem treeDepth_unary_of_sz_log_le (d₀ : (BinaryTree × Pol) × Pol) (p : Pol)
    {D₀ : ℕ} {ls : LogSummary}
    (hd : treeDepth d₀.1.1 ≤ D₀) (hp : LogPolLe p ls) :
    treeDepth (QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata d₀ p).1.1 ≤
      logUnaryOfSzBound D₀ ls := by
  have h1 := treeDepth_unary_of_sz_le d₀ p hd hp.1
  have hb : (2 ^ ls.eb + 3 * ls.tiers).size ≤ Max.max ls.eb (3 * ls.tiers).size + 2 :=
    size_two_pow_add_nat_le ls.eb (3 * ls.tiers)
  have hd' : (ls.width * 2 ^ ls.ed).size ≤ ls.width.size + ls.ed + 1 :=
    le_trans (Nat.size_le_size (nat_mul_two_pow_le ls.width ls.ed)) (size_two_pow_le _)
  unfold logUnaryOfSzBound
  dsimp only [LogSummary.toPolSummary] at h1
  omega

@[reducible] def logUnaryDgsParsBound (ls : LogSummary) : ℕ :=
  max (Max.max ls.eb (3 * ls.tiers).size + 2) (ls.width.size + ls.ed + 1) + 500

theorem treeDepth_unary_dgsPars_log_le (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    treeDepth (unary_dgsPars_xdata p).1.1 ≤ logUnaryDgsParsBound ls := by
  have h1 := treeDepth_unary_dgsPars_le p hp.1
  have hb : (2 ^ ls.eb + 3 * ls.tiers).size ≤ Max.max ls.eb (3 * ls.tiers).size + 2 :=
    size_two_pow_add_nat_le ls.eb (3 * ls.tiers)
  have hd' : (ls.width * 2 ^ ls.ed).size ≤ ls.width.size + ls.ed + 1 :=
    le_trans (Nat.size_le_size (nat_mul_two_pow_le ls.width ls.ed)) (size_two_pow_le _)
  unfold logUnaryDgsParsBound
  dsimp only [LogSummary.toPolSummary] at h1
  omega

@[reducible] def lExtInlCap (ls : LogSummary) : LogSummary :=
  lAddCap (lSideCap ls) (lAddCap (lSideCap ls) ⟨1, 0, 0, 1, 1⟩)

/-- Unified single summary bounding all three recursive arguments of `Ctx.Unary.ext`
(`p.side low`, `p.side high`, and `p.side low + p.side high + 1`), reducing `2^L` / `3^L`
stack recursion to strictly O(L) = 1 call per layer! -/
@[reducible] def lExtArgCap (ls : LogSummary) : LogSummary :=
  LogSummary.max (lSideCap ls) (lExtInlCap ls)

theorem LogPolLe.of_ext_low {p : Pol} {ls : LogSummary} (hp : LogPolLe p ls) :
    LogPolLe (p.side Tier.low) (lExtArgCap ls) :=
  hp.of_side_low.mono (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _)
    (le_fastMax_left (lSideCap ls).count (lExtInlCap ls).count) (le_fastMax_left _ _)

theorem LogPolLe.of_ext_high {p : Pol} {ls : LogSummary} (hp : LogPolLe p ls) :
    LogPolLe (p.side Tier.high) (lExtArgCap ls) :=
  hp.of_side_high.mono (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _)
    (le_fastMax_left (lSideCap ls).count (lExtInlCap ls).count) (le_fastMax_left _ _)

theorem LogPolLe.of_ext_inl {p : Pol} {ls : LogSummary} (hp : LogPolLe p ls) :
    LogPolLe ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) [])))
      (lExtArgCap ls) := by
  have h1 : LogPolLe (Pol.one (Factor.above (1 + 1) 0) []) ⟨1, 0, 0, 1, 1⟩ :=
    LogPolLe.of_one (factor_above_lead_lt _ _) (by decide) (by simp) (fun _ h => by cases h)
  exact (hp.of_side_low.of_add (hp.of_side_high.of_add h1)).mono
    (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _)
    (le_fastMax_right (lSideCap ls).count (lExtInlCap ls).count) (le_fastMax_right _ _)

theorem treeDepth_unary_ext_log_le
    (h : Pol → (BinaryTree × Pol) × Pol) (H : LogSummary → ℕ)
    (hh : ∀ q lq, LogPolLe q lq → treeDepth (h q).1.1 ≤ H lq)
    (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    treeDepth (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p).1.1 ≤
      max (H (lExtArgCap ls)) (ls.ed + 105) + 200 := by
  change treeDepth (PSum.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (fun _ => QL.Named.Library.Poly.QL.Poly.weaken.xdata
      (h ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) [])))))
    (fun _ => QL.Named.Library.Poly.QL.Poly.resize.xdata
      (QL.Named.Library.Poly.QL.Poly.un_add.xdata
        (QL.Named.Library.Poly.QL.Poly.weaken.xdata (h (p.side Tier.low)))
        (QL.Named.Library.Poly.QL.Poly.un_mul.xdata
          (QL.Named.Library.Poly.QL.Poly.un_pow.xdata
            (QL.Named.Library.Poly.QL.Poly.resize.xdata
              (QL.Named.Library.Poly.QL.Poly.un_succ.xdata
                (QL.Named.Library.Poly.QL.Poly.un_leafCount.xdata
                  QL.Named.Library.Poly.QL.Poly.var.xdata))
              (QL.Named.Library.Poly.QL.PBd.add.xdata
                QL.Named.Library.Poly.QL.PBd.var.xdata
                (QL.Named.Library.Poly.QL.PBd.const.xdata 2)))
            (p.top fun x => (x.headD 0).deg))
          (QL.Named.Library.Poly.QL.Poly.weaken.xdata
            (QL.Named.Library.Poly.QL.Poly.un_succ.xdata (h (p.side Tier.high))))))
      _)
    (if unread : (p.top fun x => (x.headD 0).deg) = 0 then PSum.inl unread else PSum.inr unread)).1.1 ≤ _
  split
  · dsimp only
    have hrec := hh _ _ hp.of_ext_inl
    have hw : treeDepth (QL.Named.Library.Poly.QL.Poly.weaken.xdata
        (h ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) []))))).1.1 ≤
        max 7 (max 3 (H (lExtArgCap ls)) + 1) + 1 := by
      rw [xdata_poly_weaken_eq]
      exact td_comp td_fst hrec
    omega
  · dsimp only
    have ha := hh _ _ hp.of_ext_low
    have hb := hh _ _ hp.of_ext_high
    have hd := (treeDepth_un_pow_xcore_le (p.top fun x => (x.headD 0).deg)).trans
      (Nat.add_le_add_right hp.top_headD_deg_size_le 104)
    let B := max (H (lExtArgCap ls)) (ls.ed + 105)
    have hres := td_unary_ext_inr (h (p.side Tier.low)) (h (p.side Tier.high))
      (p.top fun x => (x.headD 0).deg) (B := B) (by omega) (by omega) (by omega)
    exact hres

@[reducible] def lConsSelfCap (ls : LogSummary) : LogSummary :=
  lSubstCap ls ⟨0, ls.width + 1, 0, 1, 1⟩

theorem treeDepth_unary_cons_log_le
    (h : Pol → (BinaryTree × Pol) × Pol) (H : LogSummary → ℕ)
    (hh : ∀ q lq, LogPolLe q lq → treeDepth (h q).1.1 ≤ H lq)
    (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    treeDepth (QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata h p).1.1 ≤
      max (H (lExtArgCap (lConsSelfCap ls))) ((lConsSelfCap ls).ed + 105) + 212 := by
  change treeDepth (BinaryTree.comp
    QL.Named.Library.Poly.QL.Ctx.cons_le_ext.xdata.1.1
    (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h (p.subst Pol.self)).1.1) ≤ _
  have hsub : LogPolLe (p.subst Pol.self) (lConsSelfCap ls) :=
    hp.of_subst (LogSubstLe.of_self ls.width)
  have hext := treeDepth_unary_ext_log_le h H hh (p.subst Pol.self) hsub
  have hcomp := td_comp td_cons_le_ext hext
  omega

@[reducible] def logUnaryThreeBinaryBound (Dx Dy Dz : ℕ) (ls : LogSummary) : ℕ :=
  max (max Dx (max Dy Dz)) (logPolValHole ls + 400) + 99

theorem treeDepth_of_bd_three_binary_log_le
    (hx hy hz : (BinaryTree × Pol) × Pol) (d : Pol)
    {Dx Dy Dz : ℕ} {ls : LogSummary}
    (hhx : treeDepth hx.1.1 ≤ Dx) (hhy : treeDepth hy.1.1 ≤ Dy) (hhz : treeDepth hz.1.1 ≤ Dz)
    (hd : LogPolLe d ls) :
    treeDepth (let r := QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata hx hy hz d
               QL.Named.Library.Poly.QL.PolyU.of_bd.xdata r.1 r.2).1.1 ≤
      logUnaryThreeBinaryBound Dx Dy Dz ls := by
  unfold logUnaryThreeBinaryBound
  generalize hB : max (max Dx (max Dy Dz)) (logPolValHole ls + 400) = B
  have hx' : treeDepth hx.1.1 ≤ B := by omega
  have hy' : treeDepth hy.1.1 ≤ B := by omega
  have hz' : treeDepth hz.1.1 ≤ B := by omega
  have hpv : treeDepth (QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata d).1.1 ≤ B :=
    (treeDepth_pol_val_xcore_log_le d hd).trans (by omega)
  depth_core_param_stop B QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata

/-! ## Concrete-Point (`_at`) Unary Stack Step Theorems (zero higher-order WHNF duplication) -/

/-- Raw kernel `.proj` projections (avoiding `@Prod.fst`/`@Prod.snd` height-1 definitions that
cause Lean's kernel `isDefEq` to unfold high-height `.xdata` terms before unfolding `Prod.fst`!). -/
elab "proj11 " x:term : term => do
  let e ← Lean.Elab.Term.elabTerm x none
  return Lean.Expr.proj ``Prod 0 (Lean.Expr.proj ``Prod 0 e)

elab "proj12 " x:term : term => do
  let e ← Lean.Elab.Term.elabTerm x none
  return Lean.Expr.proj ``Prod 1 (Lean.Expr.proj ``Prod 0 e)

elab "proj2 " x:term : term => do
  let e ← Lean.Elab.Term.elabTerm x none
  return Lean.Expr.proj ``Prod 1 e

/-- Opaque-head wrapper for `LogPolLe x.1.2 s ∧ LogPolLe x.2 s` so Lean's kernel `isDefEq`
matches `LogPolPairLe x s` at the head before projecting `x.1.2`/`x.2`, preventing `whnf` from
unfolding `Ctx.Unary.ext.xdata` on a free variable `q : Pol`. -/
structure LogPolPairLe (x : (BinaryTree × Pol) × Pol) (s : LogSummary) : Prop where
  p12 : LogPolLe x.1.2 s
  p2 : LogPolLe x.2 s

/-- Split opaque-head wrapper for `LogPolLe x.1.2 s1 ∧ LogPolLe x.2 s2` keeping the runtime
summary `s1` completely separate from the size-bound summary `s2` (so runtime blowups never
pollute `.2` across `Ctx.Unary.ext` stacks). -/
structure LogPolPair2Le (x : (BinaryTree × Pol) × Pol) (s1 s2 : LogSummary) : Prop where
  p12 : LogPolLe x.1.2 s1
  p2 : LogPolLe x.2 s2

theorem LogPolPair2Le.toPairLe {x : (BinaryTree × Pol) × Pol} {s1 s2 : LogSummary}
    (h : LogPolPair2Le x s1 s2) : LogPolPairLe x (LogSummary.max s1 s2) :=
  ⟨h.p12.mono (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _),
   h.p2.mono (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _)⟩

theorem LogPolPair2Le.ofPairLe {x : (BinaryTree × Pol) × Pol} {s : LogSummary}
    (h : LogPolPairLe x s) : LogPolPair2Le x s s :=
  ⟨h.p12, h.p2⟩

/-- Opaque-head wrapper for `treeDepth x.1.1 ≤ d` so Lean's kernel `isDefEq` matches
`TreeDepthOf x d` at the head before projecting `x.1.1`. -/
structure TreeDepthOf (x : (BinaryTree × Pol) × Pol) (d : ℕ) : Prop where
  le : treeDepth x.1.1 ≤ d

theorem treeDepthOf_unary_of_sz_log_le (d₀ : (BinaryTree × Pol) × Pol) (p : Pol)
    {d0 : ℕ} {ls : LogSummary} (hd : treeDepth d₀.1.1 ≤ d0) (hp : LogPolLe p ls) :
    TreeDepthOf (QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata d₀ p) (logUnaryOfSzBound d0 ls) :=
  ⟨treeDepth_unary_of_sz_log_le d₀ p hd hp⟩

theorem treeDepthOf_unary_dgsPars_log_le (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    TreeDepthOf (unary_dgsPars_xdata p) (logUnaryDgsParsBound ls) :=
  ⟨treeDepth_unary_dgsPars_log_le p hp⟩

theorem treeDepthOf_unary_sub_le (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {D : ℕ}
    (hd : TreeDepthOf (h p) D) :
    TreeDepthOf (QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata h p) D := hd

theorem treeDepth_unary_ext_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {ls : LogSummary} {dH : ℕ}
    (hp : LogPolLe p ls)
    (hh : ∀ q, LogPolLe q (lExtArgCap ls) → TreeDepthOf (h q) dH) :
    treeDepth (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p).1.1 ≤
      Nat.add (fastMax dH (Nat.add ls.ed 105)) 200 := by
  rw [fastMax_eq_max]
  change treeDepth _ ≤ max dH (ls.ed + 105) + 200
  change treeDepth (PSum.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (fun _ => QL.Named.Library.Poly.QL.Poly.weaken.xdata
      (h ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) [])))))
    (fun _ => QL.Named.Library.Poly.QL.Poly.resize.xdata
      (QL.Named.Library.Poly.QL.Poly.un_add.xdata
        (QL.Named.Library.Poly.QL.Poly.weaken.xdata (h (p.side Tier.low)))
        (QL.Named.Library.Poly.QL.Poly.un_mul.xdata
          (QL.Named.Library.Poly.QL.Poly.un_pow.xdata
            (QL.Named.Library.Poly.QL.Poly.resize.xdata
              (QL.Named.Library.Poly.QL.Poly.un_succ.xdata
                (QL.Named.Library.Poly.QL.Poly.un_leafCount.xdata
                  QL.Named.Library.Poly.QL.Poly.var.xdata))
              (QL.Named.Library.Poly.QL.PBd.add.xdata
                QL.Named.Library.Poly.QL.PBd.var.xdata
                (QL.Named.Library.Poly.QL.PBd.const.xdata 2)))
            (p.top fun x => (x.headD 0).deg))
          (QL.Named.Library.Poly.QL.Poly.weaken.xdata
            (QL.Named.Library.Poly.QL.Poly.un_succ.xdata (h (p.side Tier.high))))))
      _)
    (if unread : (p.top fun x => (x.headD 0).deg) = 0 then PSum.inl unread else PSum.inr unread)).1.1 ≤ _
  split
  · dsimp only
    have hrec := (hh _ hp.of_ext_inl).le
    have hw : treeDepth (QL.Named.Library.Poly.QL.Poly.weaken.xdata
        (h ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) []))))).1.1 ≤
        max 7 (max 3 dH + 1) + 1 := by
      rw [xdata_poly_weaken_eq]
      exact td_comp td_fst hrec
    omega
  · dsimp only
    have ha : treeDepth (h (p.side Tier.low)).1.1 ≤ dH := (hh _ hp.of_ext_low).le
    have hb : treeDepth (h (p.side Tier.high)).1.1 ≤ dH := (hh _ hp.of_ext_high).le
    have hd := (treeDepth_un_pow_xcore_le (p.top fun x => (x.headD 0).deg)).trans
      (Nat.add_le_add_right hp.top_headD_deg_size_le 104)
    let B := max dH (ls.ed + 105)
    exact td_unary_ext_inr (h (p.side Tier.low)) (h (p.side Tier.high))
      (p.top fun x => (x.headD 0).deg) (B := B) (by omega) (by omega) (by omega)

theorem treeDepthOf_unary_ext_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {ls : LogSummary} {dH : ℕ}
    (hp : LogPolLe p ls)
    (hh : ∀ q, LogPolLe q (lExtArgCap ls) → TreeDepthOf (h q) dH) :
    TreeDepthOf (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p)
      (Nat.add (fastMax dH (Nat.add ls.ed 105)) 200) :=
  ⟨treeDepth_unary_ext_at h p hp hh⟩

theorem treeDepth_unary_cons_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {ls : LogSummary} {dH : ℕ}
    (hp : LogPolLe p ls)
    (hh : ∀ q, LogPolLe q (lExtArgCap (lConsSelfCap ls)) → TreeDepthOf (h q) dH) :
    treeDepth (QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata h p).1.1 ≤
      Nat.add (fastMax dH (Nat.add (lConsSelfCap ls).ed 105)) 212 := by
  change treeDepth (BinaryTree.comp
    QL.Named.Library.Poly.QL.Ctx.cons_le_ext.xdata.1.1
    (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h (p.subst Pol.self)).1.1) ≤ _
  have hsub : LogPolLe (p.subst Pol.self) (lConsSelfCap ls) :=
    hp.of_subst (LogSubstLe.of_self ls.width)
  have hext := treeDepth_unary_ext_at h (p.subst Pol.self) hsub hh
  have hcomp := td_comp td_cons_le_ext hext
  rw [fastMax_eq_max] at hcomp ⊢
  simp only [Nat.add_eq] at hcomp ⊢
  omega

theorem treeDepthOf_unary_cons_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {ls : LogSummary} {dH : ℕ}
    (hp : LogPolLe p ls)
    (hh : ∀ q, LogPolLe q (lExtArgCap (lConsSelfCap ls)) → TreeDepthOf (h q) dH) :
    TreeDepthOf (QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata h p)
      (Nat.add (fastMax dH (Nat.add (lConsSelfCap ls).ed 105)) 212) :=
  ⟨treeDepth_unary_cons_at h p hp hh⟩

theorem treeDepthOf_unary_polyU_le_at
    (h : Pol → (BinaryTree × Pol) × Pol) (c : (BinaryTree × Pol) × (ℕ → Pol × Pol))
    (p : Pol) {ls : LogSummary} {Dc dH : ℕ}
    (hc : treeDepth c.1.1 ≤ Dc) (hp : LogPolLe p ls)
    (hh : ∀ q, LogPolLe q ls → TreeDepthOf (h q) dH) :
    TreeDepthOf (QL.Named.Library.Poly.QL.PolyU.le.xdata (h p) c)
      (Nat.add (fastMax 7 (Nat.add (fastMax Dc dH) 1)) 1) := by
  refine ⟨?_⟩
  rw [fastMax_eq_max, fastMax_eq_max]
  exact td_comp hc (hh p hp).le

theorem treeDepthOf_of_bd_three_binary_log_le
    (hx hy hz : (BinaryTree × Pol) × Pol) (d : Pol)
    {Dx Dy Dz : ℕ} {ls : LogSummary}
    (hhx : treeDepth hx.1.1 ≤ Dx) (hhy : treeDepth hy.1.1 ≤ Dy) (hhz : treeDepth hz.1.1 ≤ Dz)
    (hd : LogPolLe d ls) :
    TreeDepthOf (let r := QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata hx hy hz d
                 QL.Named.Library.Poly.QL.PolyU.of_bd.xdata r.1 r.2)
      (logUnaryThreeBinaryBound Dx Dy Dz ls) :=
  ⟨treeDepth_of_bd_three_binary_log_le hx hy hz d hhx hhy hhz hd⟩

/-! ## Zero-Unfolding Equality Transport Lemmas (Preventing `keep` Height-1 Inversion) -/

theorem keep_eq.{u} {α : Type u} (a : α) : QL.Named.keep a = a := rfl
theorem memo_eq.{u} {β : Type u} (n : Lean.Name) (ks : List QL.Named.Any) (v : Unit → β) :
    QL.Named.memo n ks v = v () := rfl
theorem remember_eq {α β : Type} (f : α → β) :
    QL.Named.remember f = (f, ()) := rfl
theorem prod_fst_eq.{u, v} {α : Type u} {β : Type v} (p : α × β) : Prod.fst p = p.1 := rfl
theorem prod_snd_eq.{u, v} {α : Type u} {β : Type v} (p : α × β) : Prod.snd p = p.2 := rfl
theorem eq_of_rfl.{u} {α : Sort u} {a b : α} (h : a = b) : a = b := h

theorem logPolPair_unary_of_eq {h₁ h₂ : Pol → (BinaryTree × Pol) × Pol} {ls sOut : LogSummary}
    (heq : h₁ = h₂) (hh : ∀ q, LogPolLe q ls → LogPolPairLe (h₂ q) sOut) :
    ∀ q, LogPolLe q ls → LogPolPairLe (h₁ q) sOut :=
  heq ▸ hh

theorem logPolPair2_unary_of_eq {h₁ h₂ : Pol → (BinaryTree × Pol) × Pol} {ls s1 s2 : LogSummary}
    (heq : h₁ = h₂) (hh : ∀ q, LogPolLe q ls → LogPolPair2Le (h₂ q) s1 s2) :
    ∀ q, LogPolLe q ls → LogPolPair2Le (h₁ q) s1 s2 :=
  heq ▸ hh

theorem treeDepthOf_unary_of_eq {h₁ h₂ : Pol → (BinaryTree × Pol) × Pol} {ls : LogSummary} {dOut : ℕ}
    (heq : h₁ = h₂) (hh : ∀ q, LogPolLe q ls → TreeDepthOf (h₂ q) dOut) :
    ∀ q, LogPolLe q ls → TreeDepthOf (h₁ q) dOut :=
  heq ▸ hh

theorem logPolPair_of_eq {x y : (BinaryTree × Pol) × Pol} {s : LogSummary}
    (heq : x = y) (h : LogPolPairLe y s) : LogPolPairLe x s :=
  heq ▸ h

theorem logPolPair2_of_eq {x y : (BinaryTree × Pol) × Pol} {s1 s2 : LogSummary}
    (heq : x = y) (h : LogPolPair2Le y s1 s2) : LogPolPair2Le x s1 s2 :=
  heq ▸ h

theorem logPol_of_eq {p q : Pol} {s : LogSummary}
    (heq : p = q) (h : LogPolLe q s) : LogPolLe p s :=
  heq ▸ h

theorem logSubst_of_eq {σ τ : ℕ → Pol × Pol} {w : ℕ} {s : LogSummary}
    (heq : σ = τ) (h : LogSubstLe τ w s) : LogSubstLe σ w s :=
  heq ▸ h

theorem logSubst_forall_of_eq {σ τ : ℕ → Pol × Pol} {sFn : ℕ → LogSummary}
    (heq : σ = τ) (h : ∀ w, LogSubstLe τ w (sFn w)) : ∀ w, LogSubstLe σ w (sFn w) :=
  heq ▸ h

theorem nat_le_pow_of_eq {a b e : ℕ}
    (heq : a = b) (h : b ≤ 2 ^ e) : a ≤ 2 ^ e :=
  heq ▸ h

theorem thunk_get_mk_eq.{u} {α : Type u} (f : Unit → α) : Thunk.get (Thunk.mk f) = f () := rfl
theorem thunk_get_pure_eq.{u} {α : Type u} (a : α) : Thunk.get (Thunk.pure a) = a := rfl

theorem LogPolPairLe.p12_proj (x : (BinaryTree × Pol) × Pol) {s : LogSummary}
    (h : LogPolPairLe x s) : LogPolLe (proj12 x) s := h.p12

theorem LogPolPairLe.p2_proj (x : (BinaryTree × Pol) × Pol) {s : LogSummary}
    (h : LogPolPairLe x s) : LogPolLe (proj2 x) s := h.p2

theorem LogPolPair2Le.p12_proj (x : (BinaryTree × Pol) × Pol) {s1 s2 : LogSummary}
    (h : LogPolPair2Le x s1 s2) : LogPolLe (proj12 x) s1 := h.p12

theorem LogPolPair2Le.p2_proj (x : (BinaryTree × Pol) × Pol) {s1 s2 : LogSummary}
    (h : LogPolPair2Le x s1 s2) : LogPolLe (proj2 x) s2 := h.p2

theorem td_proj11_of_fst11 (x : (BinaryTree × Pol) × Pol) {d : ℕ}
    (h : treeDepth x.1.1 ≤ d) : treeDepth (proj11 x) ≤ d := h

theorem td_fst11_of_proj11 (x : (BinaryTree × Pol) × Pol) {d : ℕ}
    (h : treeDepth (proj11 x) ≤ d) : treeDepth x.1.1 ≤ d := h

theorem td_fst11_of_proj11_ctx (x : (BinaryTree × Pol) × (ℕ → Pol × Pol)) {d : ℕ}
    (h : treeDepth (proj11 x) ≤ d) : treeDepth x.1.1 ≤ d := h

theorem treeDepth_of_pair_eq {x y : (BinaryTree × Pol) × Pol} {d : ℕ}
    (heq : x = y) (h : treeDepth (proj11 y) ≤ d) : treeDepth (proj11 x) ≤ d :=
  heq ▸ h

theorem treeDepth_of_fst11_eq {x y : (BinaryTree × Pol) × Pol} {d : ℕ}
    (heq : x = y) (h : treeDepth y.1.1 ≤ d) : treeDepth x.1.1 ≤ d :=
  heq ▸ h

elab "proj1_p " x:term : term => do
  let e ← Lean.Elab.Term.elabTerm x none
  return Lean.Expr.proj ``Prod 0 e

elab "proj2_p " x:term : term => do
  let e ← Lean.Elab.Term.elabTerm x none
  return Lean.Expr.proj ``Prod 1 e

theorem prod_rec_eq.{w, u, v} {α : Type u} {β : Type v} {γ : Sort w}
    (f : α → β → γ) (p : α × β) :
    Prod.rec (motive := fun _ => γ) f p = f (proj1_p p) (proj2_p p) := by cases p; rfl

theorem prod_casesOn_eq.{w, u, v} {α : Type u} {β : Type v} {γ : Sort w}
    (p : α × β) (f : α → β → γ) :
    Prod.casesOn (motive := fun _ => γ) p f = f (proj1_p p) (proj2_p p) := by cases p; rfl

theorem td_proj1_fst_of_fst11 (x : (BinaryTree × Pol) × Pol) {d : ℕ}
    (h : treeDepth x.1.1 ≤ d) : treeDepth (proj1_p x.1) ≤ d := h

theorem td_fst_proj1_of_fst11 (x : (BinaryTree × Pol) × Pol) {d : ℕ}
    (h : treeDepth x.1.1 ≤ d) : treeDepth (proj1_p x).1 ≤ d := h

theorem treeDepth_of_proj1_fst_eq {x y : (BinaryTree × Pol) × Pol} {d : ℕ}
    (heq : x = y) (h : treeDepth (proj1_p y.1) ≤ d) : treeDepth (proj1_p x.1) ≤ d :=
  heq ▸ h

theorem treeDepth_of_fst_proj1_eq {x y : (BinaryTree × Pol) × Pol} {d : ℕ}
    (heq : x = y) (h : treeDepth (proj1_p y).1 ≤ d) : treeDepth (proj1_p x).1 ≤ d :=
  heq ▸ h

theorem treeDepth_of_proj1_eq {x y : BinaryTree × Pol} {d : ℕ}
    (heq : x = y) (h : treeDepth (proj1_p y) ≤ d) : treeDepth (proj1_p x) ≤ d :=
  heq ▸ h

theorem treeDepth_of_fst_eq {x y : BinaryTree × Pol} {d : ℕ}
    (heq : x = y) (h : treeDepth y.1 ≤ d) : treeDepth x.1 ≤ d :=
  heq ▸ h

theorem logPol_of_proj2_eq {x y : BinaryTree × Pol} {s : LogSummary}
    (heq : x = y) (h : LogPolLe (proj2_p y) s) : LogPolLe (proj2_p x) s :=
  heq ▸ h

/-! ## Raw-`.proj` 1-Line `rfl` Shortcuts for the 13 Hot `.xdata` Combinators -/

theorem xdata_computes_cons_proj (a b : BinaryTree × Pol) :
    (proj1_p (QL.Named.Library.Poly.QL.Computes.cons.xdata a b)) =
      BinaryTree.pair (proj1_p a) (proj1_p b) := rfl

theorem xdata_computes_le_proj (a : BinaryTree × Pol)
    (f : (BinaryTree × Pol) × (ℕ → Pol × Pol)) :
    (proj1_p (QL.Named.Library.Poly.QL.Computes.le.xdata a f)) =
      BinaryTree.comp (proj11 f) (proj1_p a) := rfl

theorem xdata_computes_beside_proj (a : BinaryTree × Pol) :
    (proj1_p (QL.Named.Library.Poly.QL.Computes.beside.xdata a)) =
      BinaryTree.comp BinaryTree.fst (proj1_p a) := rfl

theorem xdata_computes_weaken_proj (a : BinaryTree × Pol) :
    (proj1_p (QL.Named.Library.Poly.QL.Computes.weaken.xdata a)) =
      BinaryTree.comp BinaryTree.fst (proj1_p a) := rfl

theorem xdata_polyT_le_proj (a : (BinaryTree × Pol) × Pol)
    (f : (BinaryTree × Pol) × (ℕ → Pol × Pol)) :
    (proj11 (QL.Named.Library.Poly.QL.PolyT.le.xdata a f)) =
      BinaryTree.comp (proj11 f) (proj11 a) := rfl

theorem xdata_poly_le_proj (a : (BinaryTree × Pol) × Pol)
    (f : (BinaryTree × Pol) × (ℕ → Pol × Pol)) :
    (proj11 (QL.Named.Library.Poly.QL.Poly.le.xdata a f)) =
      BinaryTree.comp (proj11 f) (proj11 a) := rfl

theorem xdata_ctx_le_toOver_proj (f : (BinaryTree × Pol) × (ℕ → Pol × Pol))
    (a : BinaryTree × Pol) (p : Pol) :
    (proj11 (QL.Named.Library.Poly.QL.Ctx.Le.toOver.xdata f a p)) = (proj1_p a) := rfl

theorem xdata_ctx_le_give_proj (f : (BinaryTree × Pol) × (ℕ → Pol × Pol))
    (a : (BinaryTree × Pol) × Pol) :
    (proj11 (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata f a)) =
      BinaryTree.pair (proj11 f) (proj11 a) := rfl

theorem xdata_stk_intro_proj {c : BinaryTree} (p₀ p₁ p₂ p₃ : Pol) :
    (proj11 (@QL.Named.Library.Poly.QL.Stk.intro.xdata c p₀ p₁ p₂ p₃)) = c := rfl

theorem xdata_polyT_cons_proj (a b : (BinaryTree × Pol) × Pol) :
    (proj11 (QL.Named.Library.Poly.QL.PolyT.cons.xdata a b)) =
      BinaryTree.pair (proj11 a) (proj11 b) := rfl

theorem xdata_poly_resize_proj (a : (BinaryTree × Pol) × Pol) (p : Pol) :
    (proj11 (QL.Named.Library.Poly.QL.Poly.resize.xdata a p)) = (proj11 a) := rfl

theorem xdata_poly_mk_proj (a b : (BinaryTree × Pol) × Pol) :
    (proj11 (QL.Named.Library.Poly.QL.Poly.mk.xdata a b)) =
      BinaryTree.pair (proj11 a) (proj11 b) := rfl

theorem xdata_poly_weaken_proj (a : (BinaryTree × Pol) × Pol) :
    (proj11 (QL.Named.Library.Poly.QL.Poly.weaken.xdata a)) =
      BinaryTree.comp BinaryTree.fst (proj11 a) := rfl

end QL.MLKEMn256
