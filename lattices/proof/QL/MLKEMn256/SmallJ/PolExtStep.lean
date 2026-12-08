/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.DepthBoundaries

/-!
# Compositional 1-Call-Per-Layer `LogPolLe` Step Theorems for `Ctx.Unary` & `Poly.un_pow.xcore`

Eliminates the `3^L` recursive blowup of `Ctx.Unary.ext.xdata` in `PolEval` by sharing the single
unified summary `lExtArgCap ls` across all three recursive arguments (`p.side low`, `p.side high`,
and `p.side low + p.side high + 1`), reducing `3^L` to strictly `O(L)` (1 call to `H` per layer).

Exposes:
- `LogPolPairLe`
- `lUnPowXCoreCap`, `logPolPair_un_pow_xcore_le`
- `logPolPair_unary_sub_step`
- `lUnaryExtOutCap`, `logPolPair_unary_ext_step`
- `lUnaryConsOutCap`, `logPolPair_unary_cons_step`
- `lPolyULeOutCap`, `logPolPair_unary_polyU_le_step`

All cap functions are closed-form and completely bignum-free (zero `2^...`), using plain `def`s
for composed caps so symbolic `isDefEq` matches at the head without exponential unfolding.
-/

namespace QL.MLKEMn256

open QL QL.BinaryTree

/-! ## 1. `LogPolPairLe`, `LogCtxLe`, and Core `LogPolLe` Utilities -/

/-- Joint `LogPolLe` bound on both the time bound (`x.1.2`) and size bound (`x.2`) of a `Poly`/`PolyU` xdata value. -/
abbrev LogPolPairLe (x : (BinaryTree × Pol) × Pol) (s : LogSummary) : Prop :=
  LogPolLe x.1.2 s ∧ LogPolLe x.2 s

/-- Joint `LogPolLe` + `LogSubstLe` bound on a `Ctx.Le` xdata value `(c.1, c.2)`. -/
abbrev LogCtxLe (c : (BinaryTree × Pol) × (ℕ → Pol × Pol))
    (s1 : LogSummary) (S2 : ℕ → LogSummary) : Prop :=
  LogPolLe c.1.2 s1 ∧ ∀ w, LogSubstLe c.2 w (S2 w)

theorem LogPolLe.of_le_max_left {P : Pol} {a b : LogSummary} (h : LogPolLe P a) :
    LogPolLe P (LogSummary.max a b) :=
  h.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)

theorem LogPolLe.of_le_max_right {P : Pol} {a b : LogSummary} (h : LogPolLe P b) :
    LogPolLe P (LogSummary.max a b) :=
  h.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

theorem LogPolPairLe.mono {x : (BinaryTree × Pol) × Pol} {a b : LogSummary} (h : LogPolPairLe x a)
    (heb : a.eb ≤ b.eb) (hw : a.width ≤ b.width) (hed : a.ed ≤ b.ed)
    (hm : a.count ≤ b.count) (hn : a.tiers ≤ b.tiers) : LogPolPairLe x b :=
  ⟨h.1.mono heb hw hed hm hn, h.2.mono heb hw hed hm hn⟩

theorem LogPolPairLe.of_le_max_left {x : (BinaryTree × Pol) × Pol} {a b : LogSummary}
    (h : LogPolPairLe x a) : LogPolPairLe x (LogSummary.max a b) :=
  ⟨h.1.of_le_max_left, h.2.of_le_max_left⟩

theorem LogPolPairLe.of_le_max_right {x : (BinaryTree × Pol) × Pol} {a b : LogSummary}
    (h : LogPolPairLe x b) : LogPolPairLe x (LogSummary.max a b) :=
  ⟨h.1.of_le_max_right, h.2.of_le_max_right⟩

private def checkMonoLe (a : Monomial) (w d : ℕ) : Bool :=
  a.length ≤ w && a.all (fun p => p.deg ≤ d)

private def checkTierLe (t : Tier) (b w d m : ℕ) : Bool :=
  t.factor.lead < 65536 && t.factor.bits ≤ b && t.monos.length ≤ m &&
  t.monos.all (fun a => checkMonoLe a w d)

private def checkLogPolLe (P : Pol) (ls : LogSummary) : Bool :=
  P.tiers.length ≤ ls.tiers &&
  P.tiers.all (fun t => checkTierLe t (2 ^ ls.eb) ls.width (2 ^ ls.ed) ls.count)

private theorem LogPolLe.of_check {P : Pol} {ls : LogSummary}
    (h : checkLogPolLe P ls = true) : LogPolLe P ls := by
  unfold checkLogPolLe at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨⟨h.1, fun t ht => ?_⟩, fun t ht => ?_⟩
  · have h1 := h.2 t ht
    unfold checkTierLe at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
    refine ⟨h1.1.1.2, h1.1.2, fun a ha => ?_⟩
    have h2 := h1.2 a ha
    unfold checkMonoLe at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h2
    exact ⟨h2.1, fun p hp => h2.2 p hp⟩
  · have h1 := h.2 t ht
    unfold checkTierLe at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1.1

private theorem logPolLe_one_1 : LogPolLe (Pol.one 1 []) ⟨0, 0, 0, 0, 1⟩ :=
  LogPolLe.of_one factor_one_lead_lt (by decide) (by simp) (fun _ h => by cases h)

private theorem logPolLe_self_fst (k : ℕ) : LogPolLe (Pol.self k).1 ⟨0, k + 2, 0, 1, 1⟩ :=
  (LogSubstLe.of_self (k + 1) k (Nat.lt_succ_self k)).1

private theorem logPolLe_pbd_const1 :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata 1) ⟨0, 0, 0, 0, 1⟩ :=
  LogPolLe.of_one (factor_above_lead_lt _ _) (by decide) (by simp) (fun _ h => by cases h)

private theorem logPolLe_pbd_const2 :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata 2) ⟨1, 0, 0, 0, 1⟩ :=
  LogPolLe.of_one (factor_above_lead_lt _ _) (by decide) (by simp) (fun _ h => by cases h)

private theorem logPolLe_pbd_const3 :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata 3) ⟨1, 0, 0, 0, 1⟩ :=
  LogPolLe.of_one (factor_above_lead_lt _ _) (by decide) (by simp) (fun _ h => by cases h)

private theorem logPolLe_pbd_const20 :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata 20) ⟨3, 0, 0, 0, 1⟩ :=
  LogPolLe.of_one (factor_above_lead_lt _ _) (by decide) (by simp) (fun _ h => by cases h)

private theorem logPolLe_pbd_var :
    LogPolLe QL.Named.Library.Poly.QL.PBd.var.xdata ⟨0, 2, 0, 1, 1⟩ :=
  logPolLe_self_fst 0

def lPbdMulCap (s t : LogSummary) : LogSummary :=
  LogSummary.max s (LogSummary.max t (lMulCap s t))

private theorem logPolLe_pbd_mul {p q : Pol} {sp sq : LogSummary}
    (hp : LogPolLe p sp) (hq : LogPolLe q sq) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.mul.xdata p q) (lPbdMulCap sp sq) :=
  LogPolLe.of_ite hp (LogPolLe.of_ite hq (hp.of_mul hq))

def lPbdOfExtCap (sp sq : LogSummary) : LogSummary :=
  lSubstCap sp (lConsCap sq ⟨0, Max.max sp.width 1 + 1, 0, 1, 1⟩)

private theorem logPolLe_pbd_of_ext {p q : Pol} {sp sq : LogSummary}
    (hp : LogPolLe p sp) (hq : LogPolLe q sq) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.of_ext.xdata p q) (lPbdOfExtCap sp sq) :=
  hp.of_subst (LogSubstLe.of_cons hq (LogSubstLe.of_self (Max.max sp.width 1)))

def lSmallUnCap (s : LogSummary) : LogSummary :=
  lAddCap s ⟨0, 0, 0, 0, 1⟩

def lSmallNatLeCap (s : LogSummary) : LogSummary :=
  lPbdMulCap ⟨1, 0, 0, 0, 1⟩ s

def lSmallListCap (sElem sLen : LogSummary) : LogSummary :=
  lAddCap (lPbdMulCap sLen sElem) ⟨0, 0, 0, 0, 1⟩

/-! ## 2. `Poly.le` / `PolyU.le` and `Ctx.Le` Combinator Lemmas -/

/-- Output `LogSummary` cap for `PolyU.le.xdata a c` (`Poly.le.xdata a c`) given
`LogPolLe c.1.2 sc1`, `LogSubstLe c.2 sA.width sc2`, and `LogPolPairLe a sA`. -/
def lPolyULeOutCap (sc1 sc2 sA : LogSummary) : LogSummary :=
  LogSummary.max (lAddCap (lAddCap sc1 (lSubstCap sA sc2)) ⟨0, 0, 0, 0, 1⟩) (lSubstCap sA sc2)

theorem logPolPair_poly_le {a : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)}
    {sA sc1 sc2 : LogSummary}
    (ha : LogPolPairLe a sA) (hc1 : LogPolLe c.1.2 sc1) (hc2 : LogSubstLe c.2 sA.width sc2) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.le.xdata a c) (lPolyULeOutCap sc1 sc2 sA) := by
  refine ⟨?_, ?_⟩
  · exact ((hc1.of_add (ha.1.of_subst hc2)).of_add logPolLe_pbd_const1).of_le_max_left
  · exact (ha.2.of_subst hc2).of_le_max_right

theorem logPolPair_polyU_le {a : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)}
    {sA sc1 sc2 : LogSummary}
    (ha : LogPolPairLe a sA) (hc1 : LogPolLe c.1.2 sc1) (hc2 : LogSubstLe c.2 sA.width sc2) :
    LogPolPairLe (QL.Named.Library.Poly.QL.PolyU.le.xdata a c) (lPolyULeOutCap sc1 sc2 sA) :=
  logPolPair_poly_le ha hc1 hc2

theorem logPolPair_poly_le_ctx {a : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)}
    {sA sc1 : LogSummary} {Sc2 : ℕ → LogSummary}
    (ha : LogPolPairLe a sA) (hc : LogCtxLe c sc1 Sc2) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.le.xdata a c)
      (lPolyULeOutCap sc1 (Sc2 sA.width) sA) :=
  logPolPair_poly_le ha hc.1 (hc.2 sA.width)

/-- `Poly.le` / `PolyU.le` cap specialized to identity (`Pol.self`) substitution `Sc2 w = ⟨0, w + 1, 0, 1, 1⟩`,
avoiding eager `.width` projection during symbolic `isDefEq`. -/
def lPolyULeSelfCap (sc1 sA : LogSummary) : LogSummary :=
  lPolyULeOutCap sc1 ⟨0, sA.width + 1, 0, 1, 1⟩ sA

private theorem logPolPair_poly_le_self {a : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {sA sc1 : LogSummary}
    (ha : LogPolPairLe a sA) (hc : LogCtxLe c sc1 (fun w => ⟨0, w + 1, 0, 1, 1⟩)) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.le.xdata a c) (lPolyULeSelfCap sc1 sA) := by
  unfold lPolyULeSelfCap
  exact logPolPair_poly_le ha hc.1 (hc.2 sA.width)

private theorem logCtxLe_bare :
    LogCtxLe QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata ⟨0, 0, 0, 0, 1⟩ (fun _ => ⟨0, 0, 0, 0, 1⟩) :=
  ⟨logPolLe_pbd_const1, fun w => LogSubstLe.of_const w logPolLe_one_1 logPolLe_one_1⟩

private theorem logCtxLe_refl :
    LogCtxLe QL.Named.Library.Poly.QL.Ctx.Le.refl.xdata ⟨0, 0, 0, 0, 1⟩ (fun w => ⟨0, w + 1, 0, 1, 1⟩) :=
  ⟨logPolLe_pbd_const1, fun w => LogSubstLe.of_self w⟩

def lGive1Cap (sc1 sA : LogSummary) : LogSummary :=
  lAddCap (lAddCap sc1 sA) ⟨1, 0, 0, 0, 1⟩

def lGive2Cap (sA : LogSummary) (Sc2 : ℕ → LogSummary) (w : ℕ) : LogSummary :=
  lConsCap sA (Sc2 (Max.max w 1))

private theorem logCtxLe_give {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)}
    {a : (BinaryTree × Pol) × Pol} {sc1 sA : LogSummary} {Sc2 : ℕ → LogSummary}
    (hc : LogCtxLe c sc1 Sc2) (ha : LogPolPairLe a sA) :
    LogCtxLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata c a)
      (lGive1Cap sc1 sA) (lGive2Cap sA Sc2) :=
  ⟨(hc.1.of_add ha.1).of_add logPolLe_pbd_const3,
   fun w => LogSubstLe.of_cons ha.2 (hc.2 (Max.max w 1))⟩

private theorem logCtxLe_cut {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)}
    {a : (BinaryTree × Pol) × Pol} {sc1 sA : LogSummary} {Sc2 : ℕ → LogSummary}
    (hc : LogCtxLe c sc1 Sc2) (ha : LogPolPairLe a sA) :
    LogCtxLe (QL.Named.Library.Poly.QL.Ctx.Le.cut.xdata c a)
      (lGive1Cap sc1 sA) (lGive2Cap sA Sc2) :=
  logCtxLe_give hc ha

def lCtxExt1Cap (sc1 : LogSummary) : LogSummary :=
  lAddCap (lAddCap ⟨0, 0, 0, 0, 1⟩ (lShiftCap sc1)) ⟨0, 0, 0, 0, 1⟩

def lCtxExt2Cap (Sc2 : ℕ → LogSummary) (w : ℕ) : LogSummary :=
  lShiftCap (Sc2 w)

private theorem logCtxLe_ext {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)}
    {sc1 : LogSummary} {Sc2 : ℕ → LogSummary} (hc : LogCtxLe c sc1 Sc2) :
    LogCtxLe (QL.Named.Library.Poly.QL.Ctx.Le.ext.xdata c)
      (lCtxExt1Cap sc1) (lCtxExt2Cap Sc2) :=
  ⟨(logPolLe_pbd_const1.of_add hc.1.of_shift).of_add logPolLe_pbd_const1,
   fun w => (hc.2 w).of_shift⟩

private theorem logCtxLe_sub {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)}
    {sc1 : LogSummary} {Sc2 : ℕ → LogSummary} (hc : LogCtxLe c sc1 Sc2) :
    LogCtxLe (QL.Named.Library.Poly.QL.Ctx.Le.sub.xdata c) sc1 Sc2 := hc

private theorem logCtxLe_toSub {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)}
    {sc1 : LogSummary} {Sc2 : ℕ → LogSummary} (hc : LogCtxLe c sc1 Sc2) :
    LogCtxLe (QL.Named.Library.Poly.QL.Ctx.Le.toSub.xdata c) sc1 Sc2 := hc

def lCtxHolding1Cap : LogSummary :=
  lAddCap (lAddCap ⟨0, 0, 0, 0, 1⟩ ⟨0, 0, 0, 0, 1⟩) ⟨0, 0, 0, 0, 1⟩

private theorem logCtxLe_holding :
    LogCtxLe QL.Named.Library.Poly.QL.Ctx.Le.holding.xdata lCtxHolding1Cap (fun w => ⟨0, w + 1, 0, 1, 1⟩) :=
  ⟨(logPolLe_pbd_const1.of_add logPolLe_pbd_const1).of_add logPolLe_pbd_const1,
   fun w => LogSubstLe.of_self w⟩

def lCtxHold1Cap (sA : LogSummary) : LogSummary :=
  lAddCap (lAddCap ⟨0, 0, 0, 0, 1⟩ sA) ⟨1, 0, 0, 0, 1⟩

private theorem logCtxLe_hold {a : (BinaryTree × Pol) × Pol} {sA : LogSummary}
    (ha : LogPolPairLe a sA) :
    LogCtxLe (QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata a) (lCtxHold1Cap sA) (fun w => ⟨0, w + 1, 0, 1, 1⟩) :=
  ⟨(logPolLe_pbd_const1.of_add ha.1).of_add logPolLe_pbd_const3,
   fun w => LogSubstLe.of_self w⟩

private theorem logCtxLe_cons_le_ext :
    LogCtxLe QL.Named.Library.Poly.QL.Ctx.cons_le_ext.xdata ⟨3, 0, 0, 0, 1⟩ (fun w => ⟨0, w + 1, 0, 1, 1⟩) :=
  ⟨LogPolLe.of_check (by decide +kernel), fun w => LogSubstLe.of_self w⟩

/-! ## 3. Core `Poly` Combinator Lemmas -/

def lWeakenCap (s : LogSummary) : LogSummary :=
  LogSummary.max (lAddCap (lAddCap ⟨0, 0, 0, 0, 1⟩ (lShiftCap s)) ⟨0, 0, 0, 0, 1⟩) (lShiftCap s)

theorem logPolPair_weaken {a : (BinaryTree × Pol) × Pol} {s : LogSummary}
    (ha : LogPolPairLe a s) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.weaken.xdata a) (lWeakenCap s) :=
  ⟨((logPolLe_pbd_const1.of_add ha.1.of_shift).of_add logPolLe_pbd_const1).of_le_max_left,
   ha.2.of_shift.of_le_max_right⟩

private theorem logPolPair_polyT_give {a : (BinaryTree × Pol) × Pol} {s : LogSummary}
    (ha : LogPolPairLe a s) :
    LogPolPairLe (QL.Named.Library.Poly.QL.PolyT.give.xdata a) (lWeakenCap s) :=
  ⟨((logPolLe_pbd_const1.of_add ha.1.of_shift).of_add logPolLe_pbd_const1).of_le_max_left,
   ha.2.of_shift.of_le_max_right⟩

def lResizeCap (sA sB : LogSummary) : LogSummary :=
  LogSummary.max sA sB

theorem logPolPair_resize {a : (BinaryTree × Pol) × Pol} {b : Pol} {sA sB : LogSummary}
    (ha : LogPolPairLe a sA) (hb : LogPolLe b sB) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.resize.xdata a b) (lResizeCap sA sB) :=
  ⟨ha.1.of_le_max_left, hb.of_le_max_right⟩

theorem logPolPair_resize_small {a : (BinaryTree × Pol) × Pol} {b : Pol} {sA sB : LogSummary}
    (ha : LogPolPairLe a sA) (hb : LogPolLe b sB) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.resize_small.xdata a b) (lResizeCap sA sB) :=
  logPolPair_resize ha hb

def lConsPairCap (sA sB : LogSummary) : LogSummary :=
  LogSummary.max (lAddCap (lAddCap sA sB) ⟨1, 0, 0, 0, 1⟩) (lAddCap sA sB)

private theorem logPolPair_polyT_cons {a b : (BinaryTree × Pol) × Pol} {sA sB : LogSummary}
    (ha : LogPolPairLe a sA) (hb : LogPolPairLe b sB) :
    LogPolPairLe (QL.Named.Library.Poly.QL.PolyT.cons.xdata a b) (lConsPairCap sA sB) :=
  ⟨((ha.1.of_add hb.1).of_add logPolLe_pbd_const3).of_le_max_left,
   (ha.2.of_add hb.2).of_le_max_right⟩

private theorem logPolPair_mk {a b : (BinaryTree × Pol) × Pol} {sA sB : LogSummary}
    (ha : LogPolPairLe a sA) (hb : LogPolPairLe b sB) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.mk.xdata a b) (lConsPairCap sA sB) :=
  logPolPair_polyT_cons ha hb

private theorem logPolPair_cons {a b : (BinaryTree × Pol) × Pol} {sA sB : LogSummary}
    (ha : LogPolPairLe a sA) (hb : LogPolPairLe b sB) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.cons.xdata a b) (lConsPairCap sA sB) :=
  logPolPair_polyT_cons ha hb

private theorem logPolPair_nil :
    LogPolPairLe QL.Named.Library.Poly.QL.Poly.nil.xdata ⟨0, 0, 0, 0, 1⟩ :=
  ⟨logPolLe_pbd_const1, logPolLe_pbd_const1⟩

def lUnSuccCap (s : LogSummary) : LogSummary :=
  lConsPairCap ⟨0, 0, 0, 0, 1⟩ s

theorem logPolPair_un_succ {a : (BinaryTree × Pol) × Pol} {s : LogSummary}
    (ha : LogPolPairLe a s) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.un_succ.xdata a) (lUnSuccCap s) :=
  logPolPair_polyT_cons logPolPair_nil ha

private theorem logPolPair_inl {a : (BinaryTree × Pol) × Pol} {s : LogSummary}
    (ha : LogPolPairLe a s) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.inl.xdata a) (lUnSuccCap s) :=
  logPolPair_polyT_cons logPolPair_nil ha

def lInrCap (s : LogSummary) : LogSummary :=
  lConsPairCap ⟨1, 0, 0, 0, 1⟩ s

private theorem logPolPair_inr {a : (BinaryTree × Pol) × Pol} {s : LogSummary}
    (ha : LogPolPairLe a s) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.inr.xdata a) (lInrCap s) :=
  logPolPair_polyT_cons
    ⟨logPolLe_pbd_const1.mono (Nat.zero_le 1) (le_refl _) (le_refl _) (le_refl _) (le_refl _),
     logPolLe_pbd_const2⟩ ha

def lProjCap (s : LogSummary) : LogSummary :=
  LogSummary.max (lAddCap (lAddCap s ⟨0, 0, 0, 0, 1⟩) ⟨0, 0, 0, 0, 1⟩) s

private theorem logPolPair_fst {a : (BinaryTree × Pol) × Pol} {s : LogSummary}
    (ha : LogPolPairLe a s) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.fst.xdata a) (lProjCap s) :=
  ⟨((ha.1.of_add logPolLe_pbd_const1).of_add logPolLe_pbd_const1).of_le_max_left,
   ha.2.of_le_max_right⟩

private theorem logPolPair_snd {a : (BinaryTree × Pol) × Pol} {s : LogSummary}
    (ha : LogPolPairLe a s) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.snd.xdata a) (lProjCap s) :=
  ⟨((ha.1.of_add logPolLe_pbd_const1).of_add logPolLe_pbd_const1).of_le_max_left,
   ha.2.of_le_max_right⟩

def lVarCap : LogSummary :=
  LogSummary.max lCtxHolding1Cap ⟨0, 2, 0, 1, 1⟩

private theorem logPolPair_var :
    LogPolPairLe QL.Named.Library.Poly.QL.Poly.var.xdata lVarCap :=
  ⟨((logPolLe_pbd_const1.of_add logPolLe_pbd_const1).of_add logPolLe_pbd_const1).of_le_max_left,
   logPolLe_pbd_var.of_le_max_right⟩

private theorem logPolPair_given :
    LogPolPairLe QL.Named.Library.Poly.QL.PolyT.given.xdata lVarCap :=
  logPolPair_var

def lHeldCap (s : LogSummary) : LogSummary :=
  LogSummary.max lCtxHolding1Cap s

private theorem logPolPair_held {a : (BinaryTree × Pol) × Pol} {s : LogSummary}
    (ha : LogPolPairLe a s) :
    LogPolPairLe (QL.Named.Library.Poly.QL.PolyT.held.xdata a) (lHeldCap s) :=
  ⟨((logPolLe_pbd_const1.of_add logPolLe_pbd_const1).of_add logPolLe_pbd_const1).of_le_max_left,
   ha.2.of_le_max_right⟩

def lCondCap (sC sA sB : LogSummary) : LogSummary :=
  let sCons := lAddCap (lAddCap sC ⟨0, 0, 0, 0, 1⟩) ⟨1, 0, 0, 0, 1⟩
  let sTime := lAddCap (lAddCap sCons (lAddCap (lMaxCap sA sB) ⟨0, 0, 0, 0, 1⟩)) ⟨0, 0, 0, 0, 1⟩
  LogSummary.max sTime (lMaxCap sA sB)

private theorem logPolPair_cond {c : BinaryTree × Pol} {a b : (BinaryTree × Pol) × Pol}
    {sC sA sB : LogSummary}
    (hc : LogPolLe c.2 sC) (ha : LogPolPairLe a sA) (hb : LogPolPairLe b sB) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.cond.xdata c a b) (lCondCap sC sA sB) := by
  refine ⟨?_, ?_⟩
  · exact (((hc.of_add logPolLe_pbd_const1).of_add logPolLe_pbd_const3).of_add
      ((ha.1.of_max hb.1).of_add logPolLe_pbd_const1)).of_add logPolLe_pbd_const1 |>.of_le_max_left
  · exact (ha.2.of_max hb.2).of_le_max_right

private theorem logPolPair_ite {c a b : (BinaryTree × Pol) × Pol} {sC sA sB : LogSummary}
    (hc : LogPolPairLe c sC) (ha : LogPolPairLe a sA) (hb : LogPolPairLe b sB) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.ite.xdata c a b) (lCondCap sC sA sB) :=
  logPolPair_cond hc.1 ha hb

private theorem logPolPair_ite' {c a b : (BinaryTree × Pol) × Pol} {sC sA sB : LogSummary}
    (hc : LogPolPairLe c sC) (ha : LogPolPairLe a sA) (hb : LogPolPairLe b sB) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.ite'.xdata c a b) (lCondCap sC sA sB) :=
  logPolPair_cond hc.1 ha hb

def lFeed2Cap (sF sc1 : LogSummary) (Sc2 : ℕ → LogSummary)
    (sA sB : LogSummary) : LogSummary :=
  let sPair := lConsPairCap sA sB
  lPolyULeOutCap (lGive1Cap sc1 sPair) (lGive2Cap sPair Sc2 sF.width) sF

private theorem logPolPair_feed2 {f a b : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)}
    {sF sc1 sA sB : LogSummary} {Sc2 : ℕ → LogSummary}
    (hf : LogPolPairLe f sF) (hc : LogCtxLe c sc1 Sc2)
    (ha : LogPolPairLe a sA) (hb : LogPolPairLe b sB) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.feed₂.xdata f c a b)
      (lFeed2Cap sF sc1 Sc2 sA sB) :=
  logPolPair_poly_le_ctx hf (logCtxLe_cut hc (logPolPair_mk ha hb))

def lAtExtCap (sF sA : LogSummary) : LogSummary :=
  let sc1 := lCtxExt1Cap ⟨0, 0, 0, 0, 1⟩
  let Sc2 := lCtxExt2Cap (fun w => ⟨0, w + 1, 0, 1, 1⟩)
  lPolyULeOutCap (lGive1Cap sc1 sA) (lGive2Cap sA Sc2 sF.width) sF

private theorem logPolPair_atExt {f a : (BinaryTree × Pol) × Pol} {sF sA : LogSummary}
    (hf : LogPolPairLe f sF) (ha : LogPolPairLe a sA) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.atExt.xdata f a) (lAtExtCap sF sA) :=
  logPolPair_poly_le_ctx hf (logCtxLe_cut (logCtxLe_ext logCtxLe_refl) ha)

def lExtMonoCap (sF : LogSummary) : LogSummary :=
  let sc1 := lCtxExt1Cap ⟨0, 0, 0, 0, 1⟩
  let Sc2 := lCtxExt2Cap (fun w => ⟨0, w + 1, 0, 1, 1⟩)
  lPolyULeOutCap (lGive1Cap sc1 lVarCap) (lGive2Cap lVarCap Sc2 sF.width) sF

private theorem logPolPair_extMono2 {f : (BinaryTree × Pol) × Pol} {sF : LogSummary}
    (hf : LogPolPairLe f sF) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.extMono₂.xdata f) (lExtMonoCap sF) :=
  logPolPair_poly_le_ctx hf (logCtxLe_cut (logCtxLe_ext logCtxLe_refl) logPolPair_var)

def lListCasesCap (sD s1 s2 : LogSummary) : LogSummary :=
  let sExt1 := lCtxExt1Cap ⟨0, 0, 0, 0, 1⟩
  let SExt2 := lCtxExt2Cap (fun w => ⟨0, w + 1, 0, 1, 1⟩)
  let sBr2 := lPolyULeOutCap (lGive1Cap sExt1 lVarCap) (lGive2Cap lVarCap SExt2 s2.width) s2
  let sBr1 := lPolyULeOutCap sExt1 (SExt2 s1.width) s1
  let sCond := lCondCap lVarCap sBr2 sBr1
  lPolyULeOutCap (lGive1Cap ⟨0, 0, 0, 0, 1⟩ sD)
    (lGive2Cap sD (fun w => ⟨0, w + 1, 0, 1, 1⟩) sCond.width) sCond

private theorem logPolPair_listCases {d d1 d2 : (BinaryTree × Pol) × Pol}
    {sD s1 s2 : LogSummary}
    (hd : LogPolPairLe d sD) (h1 : LogPolPairLe d1 s1) (h2 : LogPolPairLe d2 s2) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.listCases.xdata d d1 d2)
      (lListCasesCap sD s1 s2) := by
  have hext := logCtxLe_sub (logCtxLe_ext logCtxLe_refl)
  have hbr2 := logPolPair_poly_le_ctx h2 (logCtxLe_cut hext logPolPair_var)
  have hbr1 := logPolPair_poly_le_ctx h1 (logCtxLe_toSub hext)
  have hcond := logPolPair_cond logPolPair_var.1 hbr2 hbr1
  exact logPolPair_poly_le_ctx hcond (logCtxLe_cut logCtxLe_refl hd)

def lLoopCap (sBound sInit sInv sBody : LogSummary) : LogSummary :=
  let sD4 := lAddCap (lAddCap ⟨0, 0, 0, 0, 1⟩ sInit) ⟨1, 0, 0, 0, 1⟩
  let sG2 := lPbdOfExtCap sBody sInv
  let sRun := lPbdMulCap (lAddCap sBound ⟨0, 0, 0, 0, 1⟩)
    (lAddCap (lAddCap sG2 ⟨3, 0, 0, 0, 1⟩) ⟨1, 0, 0, 0, 1⟩)
  let sTime := lAddCap (lAddCap sD4 (lAddCap (lAddCap sRun ⟨0, 0, 0, 0, 1⟩) ⟨0, 0, 0, 0, 1⟩)) ⟨0, 0, 0, 0, 1⟩
  LogSummary.max sTime sG2

private theorem logPolPair_loop {bound inv : Pol} {init body : (BinaryTree × Pol) × Pol}
    {sBound sInit sInv sBody : LogSummary}
    (hb : LogPolLe bound sBound) (hinit : LogPolPairLe init sInit)
    (hinv : LogPolLe inv sInv) (hbody : LogPolPairLe body sBody) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.loop.xdata bound init inv body)
      (lLoopCap sBound sInit sInv sBody) := by
  have hd4 : LogPolLe (QL.Named.Library.Poly.QL.Computes.cons.xdata
      QL.Named.Library.Poly.QL.Computes.inp.xdata init.1).2
      (lAddCap (lAddCap ⟨0, 0, 0, 0, 1⟩ sInit) ⟨1, 0, 0, 0, 1⟩) :=
    (logPolLe_pbd_const1.of_add hinit.1).of_add logPolLe_pbd_const3
  have hg2 := logPolLe_pbd_of_ext hbody.1 hinv
  have hg3 := logPolLe_pbd_of_ext hbody.2 hinv
  have hrun := logPolLe_pbd_mul (hb.of_add logPolLe_pbd_const1)
    ((hg2.of_add logPolLe_pbd_const20).of_add logPolLe_pbd_const3)
  refine ⟨?_, hg3.of_le_max_right⟩
  exact (hd4.of_add ((hrun.of_add logPolLe_pbd_const1).of_add logPolLe_pbd_const1)).of_add
    logPolLe_pbd_const1 |>.of_le_max_left

def lFoldlOfLengthCap (sList sLen sInit sStep sInv : LogSummary) : LogSummary :=
  let sExt2_1 := lCtxExt1Cap (lCtxExt1Cap ⟨0, 0, 0, 0, 1⟩)
  let SExt2_2 := lCtxExt2Cap (lCtxExt2Cap (fun w => ⟨0, w + 1, 0, 1, 1⟩))
  let sArg1 := lResizeCap (lProjCap (lWeakenCap lVarCap)) (lShiftCap (lShiftCap sInv))
  let sArg2 := lResizeCap (lProjCap lVarCap) (lShiftCap (lShiftCap sList))
  let sFeed := lFeed2Cap sStep sExt2_1 SExt2_2 sArg1 sArg2
  let sBody := lListCasesCap (lProjCap lVarCap)
    (lInrCap (lProjCap lVarCap))
    (lUnSuccCap (lConsPairCap (lProjCap lVarCap) sFeed))
  let sLoop := lLoopCap sLen (lConsPairCap sList sInit) (lAddCap sList sInv) sBody
  lResizeCap sLoop sInv

private theorem logPolPair_foldl_of_length {xs init step : (BinaryTree × Pol) × Pol}
    {len inv : Pol} {sList sLen sInit sStep sInv : LogSummary}
    (hxs : LogPolPairLe xs sList) (hlen : LogPolLe len sLen)
    (hinit : LogPolPairLe init sInit) (hstep : LogPolPairLe step sStep)
    (hinv : LogPolLe inv sInv) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.foldl_of_length.xdata xs len init step inv)
      (lFoldlOfLengthCap sList sLen sInit sStep sInv) := by
  have hext2 := logCtxLe_ext (logCtxLe_ext logCtxLe_refl)
  have harg1 := logPolPair_resize (logPolPair_snd (logPolPair_weaken logPolPair_var))
    hinv.of_shift.of_shift
  have harg2 := logPolPair_resize (logPolPair_fst logPolPair_var) hxs.2.of_shift.of_shift
  have hfeed := logPolPair_feed2 hstep hext2 harg1 harg2
  have hbody := logPolPair_listCases (logPolPair_fst logPolPair_var)
    (logPolPair_inr (logPolPair_snd logPolPair_var))
    (logPolPair_inl (logPolPair_mk (logPolPair_snd logPolPair_var) hfeed))
  have hloop := logPolPair_loop hlen (logPolPair_mk hxs hinit) (hxs.2.of_add hinv) hbody
  exact logPolPair_resize hloop hinv

/-! ## 4. Closed Core Constants (`list_append.xcore`, `un_mul.xcore`, `un_add`, `un_mul`) -/

private theorem logPolPair_list_append_xcore :
    LogPolPairLe QL.Named.Library.Poly.QL.Poly.list_append.xcore.xdata ⟨4, 3, 1, 2, 1⟩ :=
  ⟨LogPolLe.of_check (by decide +kernel), LogPolLe.of_check (by decide +kernel)⟩

private def lListReplicateXCoreCap : LogSummary :=
  let sInner := lAddCap
    (lAddCap
      (lSubstCap (lSumHeadCap (lShiftCap ⟨0, 2, 0, 1, 1⟩))
        (lConsCap (lAddCap (lShiftCap (lShiftCap ⟨0, 2, 0, 1, 1⟩))
          (lShiftCap (lShiftCap ⟨0, 2, 0, 1, 1⟩)))
          ⟨0, Max.max (lSumHeadCap (lShiftCap ⟨0, 2, 0, 1, 1⟩)).width 1 + 1, 0, 1, 1⟩))
      ⟨0, 0, 0, 0, 1⟩)
    ⟨0, 0, 0, 0, 1⟩
  let s2 := lSubstCap sInner (lConsCap ⟨0, 2, 0, 1, 1⟩ ⟨0, Max.max sInner.width 1 + 1, 0, 1, 1⟩)
  LogSummary.max ⟨6, 3, 2, 4, 3⟩ s2

private theorem logPolPair_list_replicate_xcore :
    LogPolPairLe QL.Named.Library.Poly.QL.Poly.list_replicate.xcore.xdata lListReplicateXCoreCap := by
  refine ⟨(LogPolLe.of_check (by decide +kernel)).of_le_max_left, ?_⟩
  have h0 : LogPolLe (Pol.self 0).1 ⟨0, 2, 0, 1, 1⟩ := logPolLe_self_fst 0
  have h1 := h0.of_shift
  have h2 := h1.of_shift
  have hsh := h1.of_sumHead
  have hsub1 := hsh.of_subst (LogSubstLe.of_cons (h2.of_add h2) (LogSubstLe.of_self _))
  have hsz := (hsub1.of_add logPolLe_pbd_const1).of_add logPolLe_pbd_const1
  exact (hsz.of_subst (LogSubstLe.of_cons h0 (LogSubstLe.of_self _))).of_le_max_right

private theorem logPolPair_list_flatten_xcore :
    LogPolPairLe QL.Named.Library.Poly.QL.Poly.list_flatten.xcore.xdata ⟨6, 3, 2, 4, 3⟩ :=
  ⟨LogPolLe.of_check (by decide +kernel), LogPolLe.of_check (by decide +kernel)⟩

def lUnMulXCoreCap : LogSummary :=
  let sG1 := lWeakenCap lVarCap
  let sG2 := lVarCap
  let sRep := lPolyULeOutCap
    (lGive1Cap (lGive1Cap ⟨0, 0, 0, 0, 1⟩ sG1) sG2)
    (lGive2Cap sG2 (lGive2Cap sG1 (fun _ => ⟨0, 0, 0, 0, 1⟩)) lListReplicateXCoreCap.width)
    lListReplicateXCoreCap
  let sFlat := lPolyULeOutCap
    (lGive1Cap ⟨0, 0, 0, 0, 1⟩ sRep)
    (lGive2Cap sRep (fun _ => ⟨0, 0, 0, 0, 1⟩) 3)
    ⟨6, 3, 2, 4, 3⟩
  lResizeCap sFlat ⟨0, 3, 1, 1, 1⟩

private theorem logPolPair_un_mul_xcore :
    LogPolPairLe QL.Named.Library.Poly.QL.Poly.un_mul.xcore.xdata lUnMulXCoreCap := by
  have hg1 : LogPolPairLe (QL.Named.Library.Poly.QL.PolyT.give.xdata
      QL.Named.Library.Poly.QL.PolyT.given.xdata) (lWeakenCap lVarCap) :=
    logPolPair_polyT_give logPolPair_given
  have hg2 : LogPolPairLe QL.Named.Library.Poly.QL.PolyT.given.xdata lVarCap := logPolPair_given
  have hrep := logPolPair_poly_le_ctx logPolPair_list_replicate_xcore
    (logCtxLe_give (logCtxLe_give logCtxLe_bare hg1) hg2)
  have hflat := logPolPair_poly_le_ctx logPolPair_list_flatten_xcore
    (logCtxLe_give logCtxLe_bare hrep)
  exact logPolPair_resize hflat (LogPolLe.of_check (by decide +kernel))

def lUnAddCap (sA sB : LogSummary) : LogSummary :=
  let sApp := lPolyULeOutCap
    (lGive1Cap (lGive1Cap ⟨0, 0, 0, 0, 1⟩ sA) sB)
    (lGive2Cap sB (lGive2Cap sA (fun _ => ⟨0, 0, 0, 0, 1⟩)) 3)
    ⟨4, 3, 1, 2, 1⟩
  lResizeCap sApp (lAddCap sA sB)

theorem logPolPair_un_add {a b : (BinaryTree × Pol) × Pol} {sA sB : LogSummary}
    (ha : LogPolPairLe a sA) (hb : LogPolPairLe b sB) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.un_add.xdata a b) (lUnAddCap sA sB) :=
  logPolPair_resize
    (logPolPair_poly_le_ctx logPolPair_list_append_xcore
      (logCtxLe_give (logCtxLe_give logCtxLe_bare ha) hb))
    (ha.2.of_add hb.2)

def lUnMulCap (sA sB : LogSummary) : LogSummary :=
  lPolyULeOutCap
    (lGive1Cap (lGive1Cap ⟨0, 0, 0, 0, 1⟩ sA) sB)
    (lGive2Cap sB (lGive2Cap sA (fun _ => ⟨0, 0, 0, 0, 1⟩)) lUnMulXCoreCap.width)
    lUnMulXCoreCap

theorem logPolPair_un_mul {a b : (BinaryTree × Pol) × Pol} {sA sB : LogSummary}
    (ha : LogPolPairLe a sA) (hb : LogPolPairLe b sB) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.un_mul.xdata a b) (lUnMulCap sA sB) :=
  logPolPair_poly_le_ctx logPolPair_un_mul_xcore
    (logCtxLe_give (logCtxLe_give logCtxLe_bare ha) hb)

/-! ## 5. `Poly.un_pow.xcore.xdata` and `Poly.un_pow.xdata` -/

section UnPowXCore

local elab "poly_ascend_xdata" : term =>
  pure <| Lean.mkConst <|
    Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr
      (Lean.Name.mkNum `QL.Named.Library.Poly.QL.priv.QL.Data.Basic.Descent 0) "QL") "Poly") "ascend") "xdata"

local elab "poly_small_un_pow_xdata" : term =>
  pure <| Lean.mkConst <|
    Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr
      (Lean.Name.mkNum `QL.Named.Library.Poly.QL.priv.QL.Data.Number.Binary 0) "QL") "Poly") "small_un_pow") "xdata"

local elab "poly_half_xdata" : term =>
  pure <| Lean.mkConst <|
    Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr
      (Lean.Name.mkNum `QL.Named.Library.Poly.QL.priv.QL.Data.Number.Nat 0) "QL") "Poly") "half") "xdata"

def lAscendCap (sList sLen sInit sElem sInv sStep : LogSummary) : LogSummary :=
  let sExt1 := lCtxExt1Cap ⟨0, 0, 0, 0, 1⟩
  let SExt2 := lCtxExt2Cap (fun w => ⟨0, w + 1, 0, 1, 1⟩)
  let sFeed := lFeed2Cap sStep sExt1 SExt2
    (lResizeCap (lProjCap lVarCap) (lShiftCap sElem))
    (lResizeCap (lProjCap lVarCap) (lShiftCap sInv))
  lFoldlOfLengthCap sList sLen (lResizeCap sInit sInv) (lExtMonoCap sFeed) sInv

private theorem logPolPair_ascend {xs init step : (BinaryTree × Pol) × Pol}
    {len elem inv : Pol} {sList sLen sInit sElem sInv sStep : LogSummary}
    (hxs : LogPolPairLe xs sList) (hlen : LogPolLe len sLen)
    (hinit : LogPolPairLe init sInit) (helem : LogPolLe elem sElem)
    (hinv : LogPolLe inv sInv) (hstep : LogPolPairLe step sStep) :
    LogPolPairLe (poly_ascend_xdata xs len init elem inv step)
      (lAscendCap sList sLen sInit sElem sInv sStep) := by
  have hfeed := logPolPair_feed2 hstep (logCtxLe_ext logCtxLe_refl)
    (logPolPair_resize_small (logPolPair_snd logPolPair_var) helem.of_shift)
    (logPolPair_resize_small (logPolPair_fst logPolPair_var) hinv.of_shift)
  exact logPolPair_foldl_of_length hxs hlen (logPolPair_resize_small hinit hinv)
    (logPolPair_extMono2 hfeed) hinv

def lCtxUnder1Cap (sc1 : LogSummary) : LogSummary :=
  lGive1Cap (lCtxExt1Cap sc1) lVarCap

def lCtxUnder2Cap (Sc2 : ℕ → LogSummary) (w : ℕ) : LogSummary :=
  lGive2Cap lVarCap (lCtxExt2Cap Sc2) w

private theorem logCtxLe_under {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)}
    {sc1 : LogSummary} {Sc2 : ℕ → LogSummary} (hc : LogCtxLe c sc1 Sc2) :
    LogCtxLe (QL.Named.Library.Poly.QL.Ctx.Le.under.xdata c)
      (lCtxUnder1Cap sc1) (lCtxUnder2Cap Sc2) :=
  logCtxLe_cut (logCtxLe_ext hc) logPolPair_var

private theorem logPolLe_small_le {p : Pol} {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)}
    {sp sc1 : LogSummary} {Sc2 : ℕ → LogSummary}
    (hp : LogPolLe p sp) (hc : LogCtxLe c sc1 Sc2) :
    LogPolLe (QL.Named.Library.Poly.QL.Small.le.xdata p c) (lSubstCap sp (Sc2 sp.width)) :=
  hp.of_subst (hc.2 sp.width)

def lRecDownCap (sD sBound sElem sInv sCond sStep sBase sUp : LogSummary) : LogSummary :=
  let sArg := lResizeCap (lProjCap lVarCap) (lShiftCap sElem)
  let sBody := lCondCap (lAtExtCap sCond sArg)
    (lInrCap (lConsPairCap (lAtExtCap sBase sArg) (lProjCap lVarCap)))
    (lUnSuccCap (lConsPairCap (lAtExtCap sStep sArg) (lConsPairCap (lProjCap lVarCap) (lProjCap lVarCap))))
  let sLoop := lLoopCap sBound (lConsPairCap sD ⟨0, 0, 0, 0, 1⟩)
    (lAddCap sElem (lSmallListCap sElem sBound)) sBody
  let sHeld := lHeldCap sLoop
  let sDown1 := lCtxHolding1Cap
  let SDown2 := fun w => ⟨0, w + 1, 0, 1, 1⟩
  let sUnder1 := lCtxUnder1Cap sDown1
  let SUnder2 := lCtxUnder2Cap SDown2
  let sAsc := lAscendCap
    (lProjCap sHeld) sBound (lProjCap sHeld)
    (lSubstCap sElem (SDown2 sElem.width))
    (lSubstCap sInv (SDown2 sInv.width))
    (lPolyULeOutCap sUnder1 (SUnder2 sUp.width) sUp)
  lPolyULeSelfCap (lCtxHold1Cap sLoop) sAsc

private theorem poly_recDown_eq (d : (BinaryTree × Pol) × Pol) (bound elem inv : Pol)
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
      let asc := poly_ascend_xdata
        (QL.Named.Library.Poly.QL.Poly.snd.xdata held) bound
        (QL.Named.Library.Poly.QL.Poly.fst.xdata held)
        (QL.Named.Library.Poly.QL.Small.le.xdata elem down)
        (QL.Named.Library.Poly.QL.Small.le.xdata inv down)
        (QL.Named.Library.Poly.QL.Poly.le.xdata up (QL.Named.Library.Poly.QL.Ctx.Le.under.xdata down))
      QL.Named.Library.Poly.QL.Poly.le.xdata asc (QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata lp)) := rfl

private theorem logPolPair_recDown
    {d cond step base up : (BinaryTree × Pol) × Pol}
    {bound elem inv : Pol}
    {sD sBound sElem sInv sCond sStep sBase sUp : LogSummary}
    (hd : LogPolPairLe d sD) (hbound : LogPolLe bound sBound)
    (helem : LogPolLe elem sElem) (hinv : LogPolLe inv sInv)
    (hcond : LogPolPairLe cond sCond) (hstep : LogPolPairLe step sStep)
    (hbase : LogPolPairLe base sBase) (hup : LogPolPairLe up sUp) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.recDown.xdata d bound elem inv cond step base up)
      (lRecDownCap sD sBound sElem sInv sCond sStep sBase sUp) := by
  rw [poly_recDown_eq]
  have harg := logPolPair_resize_small (logPolPair_fst logPolPair_var) helem.of_shift
  have hbody := logPolPair_ite'
    (logPolPair_atExt hcond harg)
    (logPolPair_inr (logPolPair_mk (logPolPair_atExt hbase harg) (logPolPair_snd logPolPair_var)))
    (logPolPair_inl (logPolPair_mk (logPolPair_atExt hstep harg)
      (logPolPair_cons (logPolPair_fst logPolPair_var) (logPolPair_snd logPolPair_var))))
  have hloopInv : LogPolLe (QL.Named.Library.Poly.QL.Small.prod.xdata elem
      (QL.Named.Library.Poly.QL.Small.list.xdata elem bound))
      (lAddCap sElem (lSmallListCap sElem sBound)) :=
    helem.of_add ((logPolLe_pbd_mul hbound helem).of_add logPolLe_pbd_const1)
  have hloop := logPolPair_loop hbound (logPolPair_mk hd logPolPair_nil) hloopInv hbody
  have hheld := logPolPair_held hloop
  have hdown := logCtxLe_holding
  have hunder := logCtxLe_under hdown
  have hasc := logPolPair_ascend
    (logPolPair_snd hheld) hbound (logPolPair_fst hheld)
    (logPolLe_small_le helem hdown)
    (logPolLe_small_le hinv hdown)
    (logPolPair_poly_le_ctx hup hunder)
  exact logPolPair_poly_le_self hasc (logCtxLe_hold hloop)

private theorem logPolPair_nat_eq_zero_var :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.nat_eq_zero.xdata
      QL.Named.Library.Poly.QL.Poly.var.xdata) ⟨3, 0, 0, 0, 1⟩ :=
  ⟨LogPolLe.of_check (by decide +kernel), LogPolLe.of_check (by decide +kernel)⟩

private theorem logPolPair_half_var :
    LogPolPairLe (poly_half_xdata QL.Named.Library.Poly.QL.Poly.var.xdata) ⟨3, 2, 1, 1, 1⟩ :=
  ⟨LogPolLe.of_check (by decide +kernel), LogPolLe.of_check (by decide +kernel)⟩

private theorem logPolPair_const_un1 :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.const.xdata (QL.UnaryNumber.mk 1)) ⟨2, 0, 0, 0, 1⟩ :=
  ⟨LogPolLe.of_check (by decide +kernel), LogPolLe.of_check (by decide +kernel)⟩

private theorem logPolPair_mod_two_fst_var :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.mod_two.xdata
      (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata))
      ⟨4, 2, 1, 1, 1⟩ :=
  ⟨LogPolLe.of_check (by decide +kernel), LogPolLe.of_check (by decide +kernel)⟩

def lConstNatCap (ed : ℕ) : LogSummary :=
  ⟨(ed + 6).size, 0, 0, 0, 1⟩

private theorem logPolPair_const_nat {c ed : ℕ} (hc : c ≤ 2 ^ ed) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.const.xdata c) (lConstNatCap ed) := by
  refine ⟨logPolLe_pbd_const1.mono (Nat.zero_le _) (le_refl _) (le_refl _) (le_refl _) (le_refl _), ?_⟩
  have hdepth : treeDepth (QL.enc c) ≤ ed + 2 :=
    td_enc_nat_of_size (le_trans (Nat.size_le_size hc) (size_two_pow_le ed))
  have hsize : (QL.enc c).size ≤ 2 ^ (ed + 2) := treeSize_le_two_pow_of_depth hdepth
  exact LogPolLe.of_one_above_le_pow hsize

def lSmallUnPowCap (ed : ℕ) : LogSummary :=
  lSmallUnCap (lAddCap (lPowCap ⟨0, 2, 0, 1, 1⟩ ed) ⟨0, 0, 0, 0, 1⟩)

private theorem logPolLe_small_un_pow {k ed : ℕ} (hk : k ≤ 2 ^ ed) :
    LogPolLe (poly_small_un_pow_xdata QL.Named.Library.Poly.QL.PolyT.given.xdata.2 k)
      (lSmallUnPowCap ed) :=
  ((logPolLe_pbd_var.of_pow_log hk).of_add logPolLe_pbd_const1).of_add logPolLe_pbd_const1

/-- Bignum-free closed-form `LogSummary` cap for `Poly.un_pow.xcore.xdata c` given `c ≤ 2 ^ ed`. -/
def lUnPowXCoreCap (ed : ℕ) : LogSummary :=
  let sD := lConstNatCap ed
  let sInv := lSmallUnPowCap ed
  let sSnd := lResizeCap (lProjCap lVarCap) (lShiftCap sInv)
  let sOdd := lUnMulCap (lUnMulCap sSnd sSnd) (lWeakenCap lVarCap)
  let sEven := lUnMulCap sSnd sSnd
  let sUp := lCondCap ⟨4, 2, 1, 1, 1⟩ sOdd sEven
  lRecDownCap sD sD (lSmallNatLeCap sD) sInv
    ⟨3, 0, 0, 0, 1⟩ ⟨3, 2, 1, 1, 1⟩ (lWeakenCap ⟨2, 0, 0, 0, 1⟩) sUp

/-- Parametric `LogPolPairLe` bound for `QL.Poly.un_pow.xcore.xdata c` given `c ≤ 2 ^ ed`. -/
theorem logPolPair_un_pow_xcore_le (c : ℕ) {ed : ℕ} (hc : c ≤ 2 ^ ed) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata c) (lUnPowXCoreCap ed) := by
  have hhalf1 : (c - 1) / 2 ≤ 2 ^ ed :=
    le_trans (Nat.div_le_self _ _) (le_trans (Nat.sub_le _ _) hc)
  have hhalf2 : c / 2 ≤ 2 ^ ed :=
    le_trans (Nat.div_le_self _ _) hc
  have hd := logPolPair_const_nat hc
  have hinv := logPolLe_small_un_pow hc
  have hs1 := logPolPair_resize_small (logPolPair_snd logPolPair_var)
    (logPolLe_small_un_pow hhalf1).of_shift
  have hs2 := logPolPair_resize_small (logPolPair_snd logPolPair_var)
    (logPolLe_small_un_pow hhalf2).of_shift
  have hodd := logPolPair_un_mul (logPolPair_un_mul hs1 hs1) (logPolPair_weaken logPolPair_given)
  have heven := logPolPair_un_mul hs2 hs2
  have hup := logPolPair_ite logPolPair_mod_two_fst_var hodd heven
  have helem : LogPolLe (QL.Named.Library.Poly.QL.Small.nat_le.xdata
      (QL.Named.Library.Poly.QL.Poly.const.xdata c)) (lSmallNatLeCap (lConstNatCap ed)) :=
    logPolLe_pbd_mul logPolLe_pbd_const2 hd.2
  exact logPolPair_recDown hd hd.2 helem hinv
    logPolPair_nat_eq_zero_var logPolPair_half_var
    (logPolPair_weaken logPolPair_const_un1) hup

end UnPowXCore

def lUnPowCap (sA : LogSummary) (ed : ℕ) : LogSummary :=
  lPolyULeOutCap
    (lGive1Cap ⟨0, 0, 0, 0, 1⟩ sA)
    (lGive2Cap sA (fun _ => ⟨0, 0, 0, 0, 1⟩) (lUnPowXCoreCap ed).width)
    (lUnPowXCoreCap ed)

theorem logPolPair_un_pow {a : (BinaryTree × Pol) × Pol} {sA : LogSummary}
    (ha : LogPolPairLe a sA) {c ed : ℕ} (hc : c ≤ 2 ^ ed) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.un_pow.xdata a c) (lUnPowCap sA ed) :=
  logPolPair_poly_le_ctx (logPolPair_un_pow_xcore_le c hc) (logCtxLe_give logCtxLe_bare ha)

/-! ## 6. The 4 Compositional 1-Call-Per-Layer `Ctx.Unary` Step Theorems -/

/-- Step theorem 1: `Ctx.Unary.sub.xdata h p` passes `LogPolPairLe` through directly. -/
theorem logPolPair_unary_sub_step
    (h : Pol → (BinaryTree × Pol) × Pol) (H : LogSummary → LogSummary)
    (hh : ∀ q lq, LogPolLe q lq → LogPolPairLe (h q) (H lq))
    (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    LogPolPairLe (QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata h p) (H ls) :=
  hh p ls hp

private def unaryExtHx : (BinaryTree × Pol) × Pol :=
  QL.Named.Library.Poly.QL.Poly.resize.xdata
    (QL.Named.Library.Poly.QL.Poly.un_succ.xdata
      (QL.Named.Library.Poly.QL.Poly.un_leafCount.xdata
        QL.Named.Library.Poly.QL.Poly.var.xdata))
    (QL.Named.Library.Poly.QL.PBd.add.xdata
      QL.Named.Library.Poly.QL.PBd.var.xdata
      (QL.Named.Library.Poly.QL.PBd.const.xdata 2))

private theorem logPolPair_unaryExtHx :
    LogPolPairLe unaryExtHx ⟨5, 2, 1, 1, 1⟩ :=
  ⟨LogPolLe.of_check (by decide +kernel), LogPolLe.of_check (by decide +kernel)⟩

/-- Output cap for the `.inr` branch of `Ctx.Unary.ext.xdata h p`, given `sH = H (lExtArgCap ls)` and `ed = ls.ed`. -/
def lUnaryExtInrCap (sH : LogSummary) (ed : ℕ) : LogSummary :=
  let sPow := lUnPowCap ⟨5, 2, 1, 1, 1⟩ ed
  let sBody := lUnAddCap (lWeakenCap sH) (lUnMulCap sPow (lWeakenCap (lUnSuccCap sH)))
  let sBnd := lAddCap (lShiftCap sH)
    (lAddCap (lMulCap (lPowCap ⟨0, 2, 0, 1, 1⟩ ed) (lShiftCap sH)) ⟨1, 0, 0, 0, 1⟩)
  lResizeCap sBody sBnd

/-- Output cap for `Ctx.Unary.ext.xdata h p` given `sH = H (lExtArgCap ls)` and `ed = ls.ed`.
Calls `H` ONLY ONCE per layer via `lExtArgCap ls`. -/
def lUnaryExtOutCap (sH : LogSummary) (ed : ℕ) : LogSummary :=
  LogSummary.max (lWeakenCap sH) (lUnaryExtInrCap sH ed)

/-- Step theorem 2: 1-call-per-layer `LogPolPairLe` step for `Ctx.Unary.ext.xdata`. -/
theorem logPolPair_unary_ext_step
    (h : Pol → (BinaryTree × Pol) × Pol) (H : LogSummary → LogSummary)
    (hh : ∀ q lq, LogPolLe q lq → LogPolPairLe (h q) (H lq))
    (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    LogPolPairLe (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p)
      (lUnaryExtOutCap (H (lExtArgCap ls)) ls.ed) := by
  change LogPolPairLe (PSum.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (fun _ => QL.Named.Library.Poly.QL.Poly.weaken.xdata
      (h ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) [])))))
    (fun _ => QL.Named.Library.Poly.QL.Poly.resize.xdata
      (QL.Named.Library.Poly.QL.Poly.un_add.xdata
        (QL.Named.Library.Poly.QL.Poly.weaken.xdata (h (p.side Tier.low)))
        (QL.Named.Library.Poly.QL.Poly.un_mul.xdata
          (QL.Named.Library.Poly.QL.Poly.un_pow.xdata unaryExtHx
            (p.top fun x => (x.headD 0).deg))
          (QL.Named.Library.Poly.QL.Poly.weaken.xdata
            (QL.Named.Library.Poly.QL.Poly.un_succ.xdata (h (p.side Tier.high))))))
      (QL.Named.Library.Poly.QL.PBd.add.xdata
        (QL.Named.Library.Poly.QL.PBd.weaken.xdata (h (p.side Tier.low)).2)
        (QL.Named.Library.Poly.QL.PBd.add.xdata
          (QL.Named.Library.Poly.QL.PBd.succ_mul.xdata
            (QL.Named.Library.Poly.QL.PBd.succ_pow.xdata
              QL.Named.Library.Poly.QL.PBd.var.xdata (p.top fun x => (x.headD 0).deg))
            (QL.Named.Library.Poly.QL.PBd.weaken.xdata (h (p.side Tier.high)).2))
          (QL.Named.Library.Poly.QL.PBd.const.xdata 2))))
    (if unread : (p.top fun x => (x.headD 0).deg) = 0 then PSum.inl unread else PSum.inr unread)) _
  split
  · dsimp only
    exact (logPolPair_weaken (hh _ _ hp.of_ext_inl)).of_le_max_left
  · dsimp only
    have ha := hh _ _ hp.of_ext_low
    have hb := hh _ _ hp.of_ext_high
    have hd : p.top (fun x => (x.headD 0).deg) ≤ 2 ^ ls.ed := hp.top_headD_deg_le_pow
    have hpow := logPolPair_un_pow logPolPair_unaryExtHx hd
    have hbody := logPolPair_un_add (logPolPair_weaken ha)
      (logPolPair_un_mul hpow (logPolPair_weaken (logPolPair_un_succ hb)))
    have hbnd : LogPolLe (QL.Named.Library.Poly.QL.PBd.add.xdata
        (QL.Named.Library.Poly.QL.PBd.weaken.xdata (h (p.side Tier.low)).2)
        (QL.Named.Library.Poly.QL.PBd.add.xdata
          (QL.Named.Library.Poly.QL.PBd.succ_mul.xdata
            (QL.Named.Library.Poly.QL.PBd.succ_pow.xdata
              QL.Named.Library.Poly.QL.PBd.var.xdata (p.top fun x => (x.headD 0).deg))
            (QL.Named.Library.Poly.QL.PBd.weaken.xdata (h (p.side Tier.high)).2))
          (QL.Named.Library.Poly.QL.PBd.const.xdata 2)))
        (lAddCap (lShiftCap (H (lExtArgCap ls)))
          (lAddCap (lMulCap (lPowCap ⟨0, 2, 0, 1, 1⟩ ls.ed) (lShiftCap (H (lExtArgCap ls))))
            ⟨1, 0, 0, 0, 1⟩)) :=
      ha.2.of_shift.of_add (((logPolLe_pbd_var.of_pow_log hd).of_mul hb.2.of_shift).of_add logPolLe_pbd_const2)
    exact (logPolPair_resize hbody hbnd).of_le_max_right

/-- Output cap for `Ctx.Unary.cons.xdata h p`. Calls `H` ONLY ONCE on `lExtArgCap (lConsSelfCap ls)`. -/
def lUnaryConsOutCap (H : LogSummary → LogSummary) (ls : LogSummary) : LogSummary :=
  let sSub := lConsSelfCap ls
  lPolyULeSelfCap ⟨3, 0, 0, 0, 1⟩ (lUnaryExtOutCap (H (lExtArgCap sSub)) sSub.ed)

private theorem unary_cons_eq (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) :
    QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata h p =
    QL.Named.Library.Poly.QL.Poly.le.xdata
      (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h (p.subst Pol.self))
      QL.Named.Library.Poly.QL.Ctx.cons_le_ext.xdata := rfl

/-- Step theorem 3: 1-call-per-layer `LogPolPairLe` step for `Ctx.Unary.cons.xdata`. -/
theorem logPolPair_unary_cons_step
    (h : Pol → (BinaryTree × Pol) × Pol) (H : LogSummary → LogSummary)
    (hh : ∀ q lq, LogPolLe q lq → LogPolPairLe (h q) (H lq))
    (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    LogPolPairLe (QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata h p)
      (lUnaryConsOutCap H ls) := by
  rw [unary_cons_eq]
  have hsub : LogPolLe (p.subst Pol.self) (lConsSelfCap ls) :=
    hp.of_subst (LogSubstLe.of_self ls.width)
  exact logPolPair_poly_le_self (logPolPair_unary_ext_step h H hh (p.subst Pol.self) hsub) logCtxLe_cons_le_ext

/-- Step theorem 4: `LogPolPairLe` step for `PolyU.le.xdata (h p) c`. -/
theorem logPolPair_unary_polyU_le_step
    (h : Pol → (BinaryTree × Pol) × Pol)
    (c : (BinaryTree × Pol) × (ℕ → Pol × Pol))
    (H : LogSummary → LogSummary)
    (sc1 : LogSummary) (Sc2 : ℕ → LogSummary)
    (hc1 : LogPolLe c.1.2 sc1)
    (hc2 : ∀ w, LogSubstLe c.2 w (Sc2 w))
    (hh : ∀ q lq, LogPolLe q lq → LogPolPairLe (h q) (H lq))
    (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    LogPolPairLe (QL.Named.Library.Poly.QL.PolyU.le.xdata (h p) c)
      (lPolyULeOutCap sc1 (Sc2 (H ls).width) (H ls)) :=
  logPolPair_polyU_le (hh p ls hp) hc1 (hc2 (H ls).width)

end QL.MLKEMn256
