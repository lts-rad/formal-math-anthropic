/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.DepthBoundaries
import QL.MLKEMn256.SmallJ.CapBounds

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

/-- Joint `LogPolLe` + `LogSubstLe` bound on a `Ctx.Le` xdata value `(c.1, c.2)`. -/
abbrev LogCtxLe (c : (BinaryTree × Pol) × (ℕ → Pol × Pol))
    (s1 : LogSummary) (S2 : ℕ → LogSummary) : Prop :=
  LogPolLe c.1.2 s1 ∧ ∀ w, LogSubstLe c.2 w (S2 w)

theorem LogPolLe.of_le_max_left {P : Pol} {a b : LogSummary} (h : LogPolLe P a) :
    LogPolLe P (LogSummary.max a b) :=
  h.mono (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _)

theorem LogPolLe.of_le_max_right {P : Pol} {a b : LogSummary} (h : LogPolLe P b) :
    LogPolLe P (LogSummary.max a b) :=
  h.mono (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _)

theorem LogPolPairLe.mono {x : (BinaryTree × Pol) × Pol} {a b : LogSummary} (h : LogPolPairLe x a)
    (heb : a.eb ≤ b.eb) (hw : a.width ≤ b.width) (hed : a.ed ≤ b.ed)
    (hm : a.count ≤ b.count) (hn : a.tiers ≤ b.tiers) : LogPolPairLe x b :=
  ⟨h.1.mono heb hw hed hm hn, h.2.mono heb hw hed hm hn⟩

theorem LogPolPairLe.mono_le {x : (BinaryTree × Pol) × Pol} {a b : LogSummary}
    (h : LogPolPairLe x a) (hle : a.Le b) : LogPolPairLe x b :=
  ⟨h.1.mono_le hle, h.2.mono_le hle⟩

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

private theorem lPolyULeOutCap_le_of_tiers3 {sc1 sc2 sA : LogSummary}
    (hc1 : sc1.tiers ≤ 3) (hc2 : sc2.tiers ≤ 3) (hA : sA.tiers ≤ 3) :
    (lPolyULeOutCap sc1 sc2 sA).Le
      ⟨max sc1.eb (max sA.eb (sA.width / 4 + sA.ed + max sc2.eb (sc2.width / 4 + sc2.ed) + sA.count / 4)) + 60,
       max sc1.width sc2.width,
       max sc1.ed (sA.width / 4 + sA.ed + sc2.ed + 6),
       max (max sc1.count (max sc2.count (2 * sc2.width))) 256,
       3⟩ := by
  have hsub := lSubstCap_le_of_tiers3 hA hc2
  have ha1 := lAddCap_le_mono (LogSummary.Le.refl sc1) hsub hc1 le_rfl
  have ha2 := lAddCap_le_mono ha1 (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) le_rfl (by decide)
  have hm := lMaxS_le_mono ha2 hsub
  dsimp only [lPolyULeOutCap]
  refine hm.trans (by constructor <;> (dsimp only []; omega))

private theorem lPolyULeOutCap_le_mono {sc1 sc2 sA sc1' sc2' sA' : LogSummary}
    (h1 : sc1.Le sc1') (h2 : sc2.Le sc2') (hA : sA.Le sA')
    (ht1 : sc1'.tiers ≤ 3) (ht2 : sc2'.tiers ≤ 3) (htA : sA'.tiers ≤ 3) :
    (lPolyULeOutCap sc1 sc2 sA).Le
      ⟨max sc1'.eb (max sA'.eb (sA'.width / 4 + sA'.ed + max sc2'.eb (sc2'.width / 4 + sc2'.ed) + sA'.count / 4)) + 60,
       max sc1'.width sc2'.width,
       max sc1'.ed (sA'.width / 4 + sA'.ed + sc2'.ed + 6),
       max (max sc1'.count (max sc2'.count (2 * sc2'.width))) 256,
       3⟩ := by
  have hsub := lSubstCap_le_mono hA h2 htA ht2
  have ha1 := lAddCap_le_mono h1 hsub ht1 le_rfl
  have ha2 := lAddCap_le_mono ha1 (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) le_rfl (by decide)
  have hm := lMaxS_le_mono ha2 hsub
  dsimp only [lPolyULeOutCap]
  refine hm.trans (by constructor <;> (dsimp only []; omega))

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
private def lPolyULeSelfCapRaw (sc1 sA : LogSummary) : LogSummary :=
  lPolyULeOutCap sc1 ⟨0, sA.width + 1, 0, 1, 1⟩ sA

def lPolyULeSelfCapFast (sc1 sA : LogSummary) : LogSummary :=
  ⟨Nat.add (fastMax sc1.eb (fastMax sA.eb (Nat.add (Nat.add (Nat.div sA.width 4) sA.ed) (Nat.add (Nat.div (Nat.add sA.width 1) 4) (Nat.div sA.count 4))))) 65,
   fastMax sc1.width (Nat.add sA.width 1),
   fastMax sc1.ed (Nat.add (Nat.add (Nat.div sA.width 4) sA.ed) 6),
   fastMax (fastMax sc1.count (Nat.mul 2 (Nat.add sA.width 1))) 256,
   3⟩

def lPolyULeSelfCap (sc1 sA : LogSummary) : LogSummary :=
  cond (Nat.ble (fastMax sc1.tiers sA.tiers) 3)
    (lPolyULeSelfCapFast sc1 sA)
    (lPolyULeSelfCapRaw sc1 sA)

private theorem lPolyULeSelfCapRaw_le_fast {sc1 sA : LogSummary} (hc1 : sc1.tiers ≤ 3) (hA : sA.tiers ≤ 3) :
    (lPolyULeSelfCapRaw sc1 sA).Le (lPolyULeSelfCapFast sc1 sA) := by
  have hp := lPolyULeOutCap_le_of_tiers3 hc1 (sc2 := ⟨0, sA.width + 1, 0, 1, 1⟩) (le_of_lt (by decide : 1 < 3)) hA
  dsimp only [lPolyULeSelfCapRaw]
  refine hp.trans ?_
  dsimp only [lPolyULeSelfCapFast]
  constructor <;> (simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq, nat_div_eq_hdiv]; omega)

private theorem logPolPair_poly_le_self {a : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {sA sc1 : LogSummary}
    (ha : LogPolPairLe a sA) (hc : LogCtxLe c sc1 (fun w => ⟨0, w + 1, 0, 1, 1⟩)) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.le.xdata a c) (lPolyULeSelfCap sc1 sA) := by
  have hraw : LogPolPairLe (QL.Named.Library.Poly.QL.Poly.le.xdata a c) (lPolyULeSelfCapRaw sc1 sA) :=
    logPolPair_poly_le ha hc.1 (hc.2 sA.width)
  unfold lPolyULeSelfCap
  cases h : Nat.ble (fastMax sc1.tiers sA.tiers) 3
  · simp only [Bool.cond_false]; exact hraw
  · simp only [Bool.cond_true]
    have ht : max sc1.tiers sA.tiers ≤ 3 := by rw [← fastMax_eq_max]; exact Nat.ble_eq.mp h
    exact hraw.mono_le (lPolyULeSelfCapRaw_le_fast (by omega) (by omega))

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

private def lUnMulXCoreCapRaw : LogSummary :=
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

def lUnMulXCoreCap : LogSummary := ⟨54, 3, 16, 256, 3⟩

private theorem lUnMulXCoreCapRaw_eq : lUnMulXCoreCapRaw = lUnMulXCoreCap := by decide

private theorem logPolPair_un_mul_xcore :
    LogPolPairLe QL.Named.Library.Poly.QL.Poly.un_mul.xcore.xdata lUnMulXCoreCap := by
  rw [← lUnMulXCoreCapRaw_eq]
  have hg1 : LogPolPairLe (QL.Named.Library.Poly.QL.PolyT.give.xdata
      QL.Named.Library.Poly.QL.PolyT.given.xdata) (lWeakenCap lVarCap) :=
    logPolPair_polyT_give logPolPair_given
  have hg2 : LogPolPairLe QL.Named.Library.Poly.QL.PolyT.given.xdata lVarCap := logPolPair_given
  have hrep := logPolPair_poly_le_ctx logPolPair_list_replicate_xcore
    (logCtxLe_give (logCtxLe_give logCtxLe_bare hg1) hg2)
  have hflat := logPolPair_poly_le_ctx logPolPair_list_flatten_xcore
    (logCtxLe_give logCtxLe_bare hrep)
  exact logPolPair_resize hflat (LogPolLe.of_check (by decide +kernel))

private def lUnAddCapRaw (sA sB : LogSummary) : LogSummary :=
  let sApp := lPolyULeOutCap
    (lGive1Cap (lGive1Cap ⟨0, 0, 0, 0, 1⟩ sA) sB)
    (lGive2Cap sB (lGive2Cap sA (fun _ => ⟨0, 0, 0, 0, 1⟩)) 3)
    ⟨4, 3, 1, 2, 1⟩
  lResizeCap sApp (lAddCap sA sB)

def lUnAddCapFast (sA sB : LogSummary) : LogSummary :=
  let eb := fastMax sA.eb sB.eb
  let w := fastMax sA.width sB.width
  let ed := fastMax sA.ed sB.ed
  let c := fastMax (fastMax sA.count sB.count) 256
  ⟨Nat.add (fastMax eb (Nat.add (Nat.div w 4) ed)) 110,
   w,
   Nat.add ed 10,
   fastMax c (Nat.mul 2 w),
   3⟩

def lUnAddCap (sA sB : LogSummary) : LogSummary :=
  cond (Nat.ble (fastMax sA.tiers sB.tiers) 3)
    (lUnAddCapFast sA sB)
    (lUnAddCapRaw sA sB)

private theorem lUnAddCapRaw_le_fast {sA sB : LogSummary} (hA : sA.tiers ≤ 3) (hB : sB.tiers ≤ 3) :
    (lUnAddCapRaw sA sB).Le (lUnAddCapFast sA sB) := by
  have h1 := lAddCap_le_mono (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) (LogSummary.Le.refl sA) (by decide) hA
  have h2 := lAddCap_le_mono h1 (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)
  have h3 := lAddCap_le_mono h2 (LogSummary.Le.refl sB) le_rfl hB
  have h4 := lAddCap_le_mono h3 (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)
  have c1 := lConsCap_le_mono (LogSummary.Le.refl sA) (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) hA (by decide)
  have c2 := lConsCap_le_mono (LogSummary.Le.refl sB) c1 hB le_rfl
  have hp := lPolyULeOutCap_le_mono h4 c2 (LogSummary.Le.refl ⟨4, 3, 1, 2, 1⟩) le_rfl le_rfl (by decide)
  have had := lAddCap_le_of_tiers3 hA hB
  have hres := lMaxS_le_mono hp had
  dsimp only [lUnAddCapRaw, lResizeCap, lGive1Cap, lGive2Cap]
  refine hres.trans ?_
  clear h1 h2 h3 h4 c1 c2 hp had hres
  dsimp only [lUnAddCapFast]
  constructor
  all_goals (
    dsimp only []
    try simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq, nat_div_eq_hdiv, Nat.zero_max, Nat.max_zero]
    omega)

theorem logPolPair_un_add {a b : (BinaryTree × Pol) × Pol} {sA sB : LogSummary}
    (ha : LogPolPairLe a sA) (hb : LogPolPairLe b sB) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.un_add.xdata a b) (lUnAddCap sA sB) := by
  have hraw : LogPolPairLe (QL.Named.Library.Poly.QL.Poly.un_add.xdata a b) (lUnAddCapRaw sA sB) :=
    logPolPair_resize
      (logPolPair_poly_le_ctx logPolPair_list_append_xcore
        (logCtxLe_give (logCtxLe_give logCtxLe_bare ha) hb))
      (ha.2.of_add hb.2)
  unfold lUnAddCap
  cases h : Nat.ble (fastMax sA.tiers sB.tiers) 3
  · simp only [Bool.cond_false]; exact hraw
  · simp only [Bool.cond_true]
    have ht : max sA.tiers sB.tiers ≤ 3 := by rw [← fastMax_eq_max]; exact Nat.ble_eq.mp h
    exact hraw.mono_le (lUnAddCapRaw_le_fast (by omega) (by omega))

private def lUnMulCapRaw (sA sB : LogSummary) : LogSummary :=
  lPolyULeOutCap
    (lGive1Cap (lGive1Cap ⟨0, 0, 0, 0, 1⟩ sA) sB)
    (lGive2Cap sB (lGive2Cap sA (fun _ => ⟨0, 0, 0, 0, 1⟩)) 3)
    ⟨54, 3, 16, 256, 3⟩

def lUnMulCapFast (sA sB : LogSummary) : LogSummary :=
  let eb := fastMax sA.eb sB.eb
  let w := fastMax sA.width sB.width
  let ed := fastMax sA.ed sB.ed
  let c := fastMax (fastMax sA.count sB.count) 256
  ⟨Nat.add (fastMax eb (Nat.add (Nat.div w 4) ed)) 180,
   w,
   Nat.add ed 25,
   fastMax c (Nat.mul 2 w),
   3⟩

def lUnMulCap (sA sB : LogSummary) : LogSummary :=
  cond (Nat.ble (fastMax sA.tiers sB.tiers) 3)
    (lUnMulCapFast sA sB)
    (lUnMulCapRaw sA sB)

private theorem lUnMulCapRaw_le_fast {sA sB : LogSummary} (hA : sA.tiers ≤ 3) (hB : sB.tiers ≤ 3) :
    (lUnMulCapRaw sA sB).Le (lUnMulCapFast sA sB) := by
  have h1 := lAddCap_le_mono (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) (LogSummary.Le.refl sA) (by decide) hA
  have h2 := lAddCap_le_mono h1 (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)
  have h3 := lAddCap_le_mono h2 (LogSummary.Le.refl sB) le_rfl hB
  have h4 := lAddCap_le_mono h3 (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)
  have c1 := lConsCap_le_mono (LogSummary.Le.refl sA) (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) hA (by decide)
  have c2 := lConsCap_le_mono (LogSummary.Le.refl sB) c1 hB le_rfl
  have hp := lPolyULeOutCap_le_mono h4 c2 (LogSummary.Le.refl ⟨54, 3, 16, 256, 3⟩) le_rfl le_rfl le_rfl
  dsimp only [lUnMulCapRaw, lGive1Cap, lGive2Cap]
  refine hp.trans ?_
  clear h1 h2 h3 h4 c1 c2 hp
  dsimp only [lUnMulCapFast]
  constructor
  all_goals (
    dsimp only []
    try simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq, nat_div_eq_hdiv, Nat.zero_max, Nat.max_zero]
    omega)

theorem logPolPair_un_mul {a b : (BinaryTree × Pol) × Pol} {sA sB : LogSummary}
    (ha : LogPolPairLe a sA) (hb : LogPolPairLe b sB) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.un_mul.xdata a b) (lUnMulCap sA sB) := by
  have hraw : LogPolPairLe (QL.Named.Library.Poly.QL.Poly.un_mul.xdata a b) (lUnMulCapRaw sA sB) :=
    logPolPair_poly_le_ctx logPolPair_un_mul_xcore
      (logCtxLe_give (logCtxLe_give logCtxLe_bare ha) hb)
  unfold lUnMulCap
  cases h : Nat.ble (fastMax sA.tiers sB.tiers) 3
  · simp only [Bool.cond_false]; exact hraw
  · simp only [Bool.cond_true]
    have ht : max sA.tiers sB.tiers ≤ 3 := by rw [← fastMax_eq_max]; exact Nat.ble_eq.mp h
    exact hraw.mono_le (lUnMulCapRaw_le_fast (by omega) (by omega))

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

/-- Fast closed-form `LogSummary` cap for `Poly.un_pow.xcore.xdata c` given `c ≤ 2 ^ ed`
(evaluates in ~50 kernel heartbeats instead of ~470,000 heartbeats). -/
def lUnPowXCoreCap (ed : ℕ) : LogSummary :=
  ⟨Nat.add (Nat.mul 4 ed) 2700, 17, Nat.add (Nat.mul 4 ed) 300, 256, 3⟩

private theorem lWeakenCap_le_t3 {s : LogSummary} (hs : s.tiers ≤ 3) :
    (lWeakenCap s).Le ⟨s.eb + 22, s.width + 1, s.ed, max s.count 256, 3⟩ := by
  have hsh := lShiftCap_le s
  have ha1 := lAddCap_le_mono (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) hsh (by decide) hs
  have ha2 := lAddCap_le_mono ha1 (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) le_rfl (by decide)
  have hm := lMaxS_le_mono ha2 hsh
  dsimp only [lWeakenCap]
  refine hm.trans (by constructor <;> (dsimp only []; omega))

private theorem lConsPairCap_le_mono {sA sB sA' sB' : LogSummary}
    (hA : sA.Le sA') (hB : sB.Le sB') (htA : sA'.tiers ≤ 3) (htB : sB'.tiers ≤ 3) :
    (lConsPairCap sA sB).Le ⟨max sA'.eb sB'.eb + 22, max sA'.width sB'.width, max sA'.ed sB'.ed, max (max sA'.count sB'.count) 256, 3⟩ := by
  have ha1 := lAddCap_le_mono hA hB htA htB
  have ha2 := lAddCap_le_mono ha1 (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)
  have hm := lMaxS_le_mono ha2 ha1
  dsimp only [lConsPairCap]
  refine hm.trans (by constructor <;> (dsimp only []; omega))

private theorem lConsPairCap_le_t3 {sA sB : LogSummary} (hA : sA.tiers ≤ 3) (hB : sB.tiers ≤ 3) :
    (lConsPairCap sA sB).Le ⟨max sA.eb sB.eb + 22, max sA.width sB.width, max sA.ed sB.ed, max (max sA.count sB.count) 256, 3⟩ :=
  lConsPairCap_le_mono (LogSummary.Le.refl sA) (LogSummary.Le.refl sB) hA hB

private theorem lProjCap_le_t3 {s : LogSummary} (hs : s.tiers ≤ 3) :
    (lProjCap s).Le ⟨s.eb + 22, s.width, s.ed, max s.count 256, 3⟩ := by
  have ha1 := lAddCap_le_mono (LogSummary.Le.refl s) (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) hs (by decide)
  have ha2 := lAddCap_le_mono ha1 (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) le_rfl (by decide)
  have hm := lMaxS_le_mono ha2 (LogSummary.Le.refl s)
  dsimp only [lProjCap]
  refine hm.trans (by constructor <;> (dsimp only []; omega))

private theorem lCondCap_le_mono {sC sA sB sC' sA' sB' : LogSummary}
    (hC : sC.Le sC') (hA : sA.Le sA') (hB : sB.Le sB')
    (htC : sC'.tiers ≤ 3) (htA : sA'.tiers ≤ 3) (htB : sB'.tiers ≤ 3) :
    (lCondCap sC sA sB).Le
      ⟨max sC'.eb (max sA'.eb sB'.eb) + 55, max sC'.width (max sA'.width sB'.width),
       max sC'.ed (max sA'.ed sB'.ed), max (max sC'.count (max sA'.count sB'.count)) 256, 3⟩ := by
  have h1 := lAddCap_le_mono hC (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) htC (by decide)
  have h2 := lAddCap_le_mono h1 (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)
  have h3 := lMaxCap_le_mono hA hB htA htB
  have h4 := lAddCap_le_mono h3 (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) le_rfl (by decide)
  have h5 := lAddCap_le_mono h2 h4 le_rfl le_rfl
  have h6 := lAddCap_le_mono h5 (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) le_rfl (by decide)
  have hm := lMaxS_le_mono h6 h3
  dsimp only [lCondCap]
  refine hm.trans (by constructor <;> (dsimp only []; omega))

private theorem lCondCap_le_t3 {sC sA sB : LogSummary} (hC : sC.tiers ≤ 3) (hA : sA.tiers ≤ 3) (hB : sB.tiers ≤ 3) :
    (lCondCap sC sA sB).Le
      ⟨max sC.eb (max sA.eb sB.eb) + 55, max sC.width (max sA.width sB.width),
       max sC.ed (max sA.ed sB.ed), max (max sC.count (max sA.count sB.count)) 256, 3⟩ :=
  lCondCap_le_mono (LogSummary.Le.refl sC) (LogSummary.Le.refl sA) (LogSummary.Le.refl sB) hC hA hB

private theorem lPbdMulCap_le_t3 {s t : LogSummary} (hs : s.tiers ≤ 3) (ht : t.tiers ≤ 3) :
    (lPbdMulCap s t).Le ⟨max s.eb t.eb + 12, max s.width t.width, max s.ed t.ed + 1, max (max s.count t.count) 256, 3⟩ := by
  have hm := lMulCap_le_of_tiers3 hs ht
  have h1 := lMaxS_le_mono (LogSummary.Le.refl t) hm
  have h2 := lMaxS_le_mono (LogSummary.Le.refl s) h1
  dsimp only [lPbdMulCap]
  refine h2.trans (by constructor <;> (dsimp only []; omega))

private theorem lPbdOfExtCap_le_mono {sp sq sp' sq' : LogSummary}
    (hp : sp.Le sp') (hq : sq.Le sq') (htp : sp'.tiers ≤ 3) (htq : sq'.tiers ≤ 3) :
    (lPbdOfExtCap sp sq).Le
      ⟨max sp'.eb (sp'.width / 4 + sp'.ed + max (sq'.eb + 11) (max sq'.width (max sp'.width 1 + 1) / 4 + sq'.ed) + sp'.count / 4) + 38,
       max sq'.width (max sp'.width 1 + 1),
       sp'.width / 4 + sp'.ed + sq'.ed + 6,
       max (max (max sq'.count 256) (2 * max sq'.width (max sp'.width 1 + 1))) 256,
       3⟩ := by
  have hτ : (⟨0, Max.max sp.width 1 + 1, 0, 1, 1⟩ : LogSummary).Le ⟨0, max sp'.width 1 + 1, 0, 1, 1⟩ :=
    ⟨le_rfl, by have := hp.width; dsimp only []; omega, le_rfl, le_rfl, le_rfl⟩
  have hc := lConsCap_le_mono hq hτ htq (le_of_lt (by decide : 1 < 3))
  have hs := lSubstCap_le_mono hp hc htp le_rfl
  dsimp only [lPbdOfExtCap]
  refine hs.trans (by clear hτ hc hs; constructor <;> (dsimp only []; (try simp only [Nat.max_zero]); omega))

private theorem lPbdMulCap_le_mono {s t s' t' : LogSummary}
    (hs : s.Le s') (ht : t.Le t') (hs' : s'.tiers ≤ 3) (ht' : t'.tiers ≤ 3) :
    (lPbdMulCap s t).Le
      ⟨max s'.eb t'.eb + 12, max s'.width t'.width, max s'.ed t'.ed + 1, max (max s'.count t'.count) 256, 3⟩ := by
  have hm := lMulCap_le_mono hs ht hs' ht'
  have h1 := lMaxS_le_mono ht hm
  have h2 := lMaxS_le_mono hs h1
  dsimp only [lPbdMulCap]
  refine h2.trans (by constructor <;> (dsimp only []; omega))

private theorem lLoopCap_le_mono {sBound sInit sInv sBody sBound' sInit' sInv' sBody' : LogSummary}
    (hb : sBound.Le sBound') (hi : sInit.Le sInit') (hv : sInv.Le sInv') (hd : sBody.Le sBody')
    (htb : sBound'.tiers ≤ 3) (hti : sInit'.tiers ≤ 3) (htv : sInv'.tiers ≤ 3) (htd : sBody'.tiers ≤ 3) :
    (lLoopCap sBound sInit sInv sBody).Le
      ⟨max (max sBound'.eb sInit'.eb)
        (max sBody'.eb (sBody'.width / 4 + sBody'.ed + max (sInv'.eb + 11) (max sInv'.width (max sBody'.width 1 + 1) / 4 + sInv'.ed) + sBody'.count / 4) + 38) + 90,
       max (max sBound'.width sInit'.width) (max sInv'.width (max sBody'.width 1 + 1)),
       max (max sBound'.ed sInit'.ed) (sBody'.width / 4 + sBody'.ed + sInv'.ed + 6) + 1,
       max (max (max sBound'.count sInit'.count) (max (max sInv'.count 256) (2 * max sInv'.width (max sBody'.width 1 + 1)))) 256,
       3⟩ := by
  set ebBI := max sBound'.eb sInit'.eb
  set wBI := max sBound'.width sInit'.width
  set edBI := max sBound'.ed sInit'.ed
  set cBI := max sBound'.count sInit'.count
  set wIB := max sInv'.width (max sBody'.width 1 + 1)
  set ebB := max sBody'.eb (sBody'.width / 4 + sBody'.ed + max (sInv'.eb + 11) (wIB / 4 + sInv'.ed) + sBody'.count / 4)
  set edB := sBody'.width / 4 + sBody'.ed + sInv'.ed + 6
  set cIB := max (max sInv'.count 256) (2 * wIB)
  have hd1 := lAddCap_le_mono (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) hi (by decide) hti
  have hd2 := (lAddCap_le_mono hd1 (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨sInit'.eb + 23, sInit'.width, sInit'.ed, max sInit'.count 256, 3⟩)
  have hg2 : (lPbdOfExtCap sBody sInv).Le ⟨ebB + 38, wIB, edB, max cIB 256, 3⟩ :=
    lPbdOfExtCap_le_mono hd hv htd htv
  have hb1 := (lAddCap_le_mono hb (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) htb (by decide)).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨sBound'.eb + 11, sBound'.width, sBound'.ed, max sBound'.count 256, 3⟩)
  have hg3 := lAddCap_le_mono hg2 (LogSummary.Le.refl ⟨3, 0, 0, 0, 1⟩) le_rfl (by decide)
  have hg4 := (lAddCap_le_mono hg3 (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨ebB + 60, wIB, edB, max cIB 256, 3⟩)
  have hrun := (lPbdMulCap_le_mono hb1 hg4 le_rfl le_rfl).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨max (sBound'.eb + 11) (ebB + 60) + 12, max sBound'.width wIB, max sBound'.ed edB + 1, max (max sBound'.count cIB) 256, 3⟩)
  have hr1 := lAddCap_le_mono hrun (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) le_rfl (by decide)
  have hr2 := (lAddCap_le_mono hr1 (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) le_rfl (by decide)).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨max (sBound'.eb + 11) (ebB + 60) + 34, max sBound'.width wIB, max sBound'.ed edB + 1, max (max sBound'.count cIB) 256, 3⟩)
  have ht1 := lAddCap_le_mono hd2 hr2 le_rfl le_rfl
  have ht2 := (lAddCap_le_mono ht1 (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) le_rfl (by decide)).trans
    (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨max ebBI (ebB + 38) + 90, max wBI wIB, max edBI edB + 1, max (max cBI cIB) 256, 3⟩)
  have hm := lMaxS_le_mono ht2 hg2
  dsimp only [lLoopCap]
  refine hm.trans ?_
  clear hd1 hd2 hg2 hb1 hg3 hg4 hrun hr1 hr2 ht1 ht2 hm
  clear_value ebBI wBI edBI cBI wIB ebB edB cIB
  constructor <;> (dsimp only []; omega)

private theorem lLoopCap_le_t3 {sBound sInit sInv sBody : LogSummary}
    (hb : sBound.tiers ≤ 3) (hi : sInit.tiers ≤ 3) (hv : sInv.tiers ≤ 3) (hd : sBody.tiers ≤ 3) :
    (lLoopCap sBound sInit sInv sBody).Le
      ⟨max (max sBound.eb sInit.eb)
        (max sBody.eb (sBody.width / 4 + sBody.ed + max (sInv.eb + 11) (max sInv.width (max sBody.width 1 + 1) / 4 + sInv.ed) + sBody.count / 4) + 38) + 90,
       max (max sBound.width sInit.width) (max sInv.width (max sBody.width 1 + 1)),
       max (max sBound.ed sInit.ed) (sBody.width / 4 + sBody.ed + sInv.ed + 6) + 1,
       max (max (max sBound.count sInit.count) (max (max sInv.count 256) (2 * max sInv.width (max sBody.width 1 + 1)))) 256,
       3⟩ :=
  lLoopCap_le_mono (LogSummary.Le.refl sBound) (LogSummary.Le.refl sInit) (LogSummary.Le.refl sInv) (LogSummary.Le.refl sBody) hb hi hv hd

private theorem lAtExtCap_le_t3 {sF sA : LogSummary} (hF : sF.tiers ≤ 3) (hA : sA.tiers ≤ 3) :
    (lAtExtCap sF sA).Le
      ⟨max sA.eb (max sF.eb (sF.width / 4 + sF.ed + max (sA.eb + 11) (max sA.width (max sF.width 1 + 2) / 4 + sA.ed) + sF.count / 4)) + 105,
       max sA.width (max sF.width 1 + 2),
       max sA.ed (sF.width / 4 + sF.ed + sA.ed + 6),
       max (max sA.count (2 * max sA.width (max sF.width 1 + 2))) 256,
       3⟩ := by
  have he1 : lCtxExt1Cap ⟨0, 0, 0, 0, 1⟩ = ⟨9, 1, 0, 256, 3⟩ := by decide
  have hg1a := lAddCap_le_mono (LogSummary.Le.refl ⟨9, 1, 0, 256, 3⟩) (LogSummary.Le.refl sA) le_rfl hA
  have hg1b := lAddCap_le_mono hg1a (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)
  have hsh : (lShiftCap ⟨0, Max.max sF.width 1 + 1, 0, 1, 1⟩).Le ⟨0, max sF.width 1 + 2, 0, 1, 1⟩ := by
    dsimp only [lShiftCap]; constructor <;> (simp only [Nat.add_eq]; omega)
  have hc := lConsCap_le_mono (LogSummary.Le.refl sA) hsh hA (le_of_lt (by decide : 1 < 3))
  have hp := lPolyULeOutCap_le_mono hg1b hc (LogSummary.Le.refl sF) le_rfl le_rfl hF
  dsimp only [lAtExtCap, lGive1Cap, lGive2Cap, lCtxExt2Cap]
  rw [he1]
  refine hp.trans (by constructor <;> (dsimp only []; omega))

private theorem lVarCap_eq : lVarCap = ⟨9, 2, 0, 256, 3⟩ := by decide
private theorem lCtxHolding1Cap_eq : lCtxHolding1Cap = ⟨9, 0, 0, 256, 3⟩ := by decide

private theorem lSmallUnPowCap_le (ed : ℕ) :
    (lSmallUnPowCap ed).Le ⟨ed + 40, 2, ed + 2, 256, 3⟩ := by
  have h1 := lPowCap_le_of_tiers3 (a := ⟨0, 2, 0, 1, 1⟩) (by decide) ed
  have h2 := lAddCap_le_mono h1 (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) le_rfl (by decide)
  have h3 := lAddCap_le_mono h2 (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) le_rfl (by decide)
  dsimp only [lSmallUnPowCap, lSmallUnCap]
  refine h3.trans (by constructor <;> (dsimp only []; omega))

private theorem lFoldlOfLengthCap_un_pow_le (ed : ℕ) :
    (lFoldlOfLengthCap ⟨ed / 4 + 555, 5, 19, 256, 3⟩ ⟨ed / 4 + 6, 0, 0, 0, 1⟩
      ⟨ed + 555, 5, ed + 19, 256, 3⟩ ⟨2 * ed + 920, 9, 2 * ed + 90, 256, 3⟩
      ⟨ed + 150, 3, ed + 9, 256, 3⟩).Le
      ⟨4 * ed + 2500, 16, 4 * ed + 250, 256, 3⟩ := by
  dsimp only [lFoldlOfLengthCap]
  have he21 : (lCtxExt1Cap (lCtxExt1Cap ⟨0, 0, 0, 0, 1⟩)).Le ⟨25, 2, 0, 256, 3⟩ := by decide
  have hpw : (lProjCap (lWeakenCap lVarCap)).Le ⟨35, 3, 0, 256, 3⟩ := by decide
  have hpv : (lProjCap lVarCap).Le ⟨25, 2, 0, 256, 3⟩ := by decide
  have he1 : (lCtxExt1Cap ⟨0, 0, 0, 0, 1⟩).Le ⟨10, 1, 0, 256, 3⟩ := by decide
  have hbr1_lc : (lPolyULeOutCap (lCtxExt1Cap ⟨0, 0, 0, 0, 1⟩)
      (lCtxExt2Cap (fun w => ⟨0, w + 1, 0, 1, 1⟩) (lInrCap (lProjCap lVarCap)).width)
      (lInrCap (lProjCap lVarCap))).Le ⟨80, 5, 5, 256, 3⟩ := by decide
  have hsh1 : (lShiftCap (lShiftCap ⟨ed + 150, 3, ed + 9, 256, 3⟩)).Le ⟨ed + 150, 5, ed + 9, 256, 3⟩ := by
    dsimp only [lShiftCap]; constructor <;> (simp only [Nat.add_eq]; omega)
  have hsh2 : (lShiftCap (lShiftCap ⟨ed / 4 + 555, 5, 19, 256, 3⟩)).Le ⟨ed / 4 + 555, 7, 19, 256, 3⟩ := by
    dsimp only [lShiftCap]; constructor <;> (simp only [Nat.add_eq]; omega)
  let sArg1 := lResizeCap (lProjCap (lWeakenCap lVarCap)) (lShiftCap (lShiftCap ⟨ed + 150, 3, ed + 9, 256, 3⟩))
  let sArg2 := lResizeCap (lProjCap lVarCap) (lShiftCap (lShiftCap ⟨ed / 4 + 555, 5, 19, 256, 3⟩))
  have harg1' : sArg1.Le ⟨ed + 150, 5, ed + 9, 256, 3⟩ := by
    dsimp only [sArg1, lResizeCap]; exact (lMaxS_le_mono hpw hsh1).trans (by constructor <;> (dsimp only []; omega))
  have harg2' : sArg2.Le ⟨ed / 4 + 555, 7, 19, 256, 3⟩ := by
    dsimp only [sArg2, lResizeCap]; exact (lMaxS_le_mono hpv hsh2).trans (by constructor <;> (dsimp only []; omega))
  have hcp_a' : (lConsPairCap sArg1 sArg2).Le ⟨ed + 580, 7, ed + 19, 256, 3⟩ :=
    (lConsPairCap_le_mono harg1' harg2' le_rfl le_rfl).trans (by constructor <;> (dsimp only []; omega))
  have hg1f1 := lAddCap_le_mono he21 hcp_a' le_rfl le_rfl
  have hg1f2 : (lAddCap (lAddCap (lCtxExt1Cap (lCtxExt1Cap ⟨0, 0, 0, 0, 1⟩)) (lConsPairCap sArg1 sArg2)) ⟨1, 0, 0, 0, 1⟩).Le
      ⟨ed + 605, 7, ed + 19, 256, 3⟩ :=
    (lAddCap_le_mono hg1f1 (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)).trans (by constructor <;> (dsimp only []; omega))
  have hτf : (lShiftCap (lShiftCap ⟨0, Max.max 9 1 + 1, 0, 1, 1⟩)).Le ⟨0, 12, 0, 1, 1⟩ := by decide
  have hc2f : (lConsCap (lConsPairCap sArg1 sArg2) (lShiftCap (lShiftCap ⟨0, Max.max 9 1 + 1, 0, 1, 1⟩))).Le
      ⟨ed + 595, 12, ed + 19, 256, 3⟩ :=
    (lConsCap_le_mono hcp_a' hτf le_rfl (by decide)).trans (by constructor <;> (dsimp only []; omega))
  let sFeed2 := lFeed2Cap ⟨2 * ed + 920, 9, 2 * ed + 90, 256, 3⟩
      (lCtxExt1Cap (lCtxExt1Cap ⟨0, 0, 0, 0, 1⟩))
      (lCtxExt2Cap (lCtxExt2Cap (fun w => ⟨0, w + 1, 0, 1, 1⟩))) sArg1 sArg2
  have hfeed2' : sFeed2.Le ⟨3 * ed + 1650, 12, 3 * ed + 118, 256, 3⟩ := by
    dsimp only [sFeed2, lFeed2Cap, lGive1Cap, lGive2Cap, lCtxExt2Cap]
    exact (lPolyULeOutCap_le_mono hg1f2 hc2f (LogSummary.Le.refl ⟨2 * ed + 920, 9, 2 * ed + 90, 256, 3⟩) le_rfl le_rfl le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hcp_b : (lConsPairCap (lProjCap lVarCap) sFeed2).Le ⟨3 * ed + 1675, 12, 3 * ed + 118, 256, 3⟩ :=
    (lConsPairCap_le_mono hpv hfeed2' le_rfl le_rfl).trans (by constructor <;> (dsimp only []; omega))
  let sSuccB := lUnSuccCap (lConsPairCap (lProjCap lVarCap) sFeed2)
  have hsucc_b' : sSuccB.Le ⟨3 * ed + 1700, 12, 3 * ed + 118, 256, 3⟩ := by
    dsimp only [sSuccB, lUnSuccCap]
    exact (lConsPairCap_le_mono (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) hcp_b (by decide) le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hvar_le : lVarCap.Le ⟨9, 2, 0, 256, 3⟩ := by rw [lVarCap_eq]; exact LogSummary.Le.refl _
  have hlc_g1a := lAddCap_le_mono he1 hvar_le le_rfl le_rfl
  have hlc_g1b : (lAddCap (lAddCap (lCtxExt1Cap ⟨0, 0, 0, 0, 1⟩) lVarCap) ⟨1, 0, 0, 0, 1⟩).Le ⟨35, 2, 0, 256, 3⟩ :=
    (lAddCap_le_mono hlc_g1a (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)).trans (by constructor <;> (dsimp only []; omega))
  have hlc_τ : (lShiftCap ⟨0, Max.max sSuccB.width 1 + 1, 0, 1, 1⟩).Le ⟨0, 14, 0, 1, 1⟩ := by
    have hw := hsucc_b'.width
    dsimp only [lShiftCap] at hw ⊢; constructor <;> (dsimp only []; (try simp only [Nat.add_eq]); omega)
  have hlc_c2 : (lConsCap lVarCap (lShiftCap ⟨0, Max.max sSuccB.width 1 + 1, 0, 1, 1⟩)).Le ⟨22, 14, 0, 256, 3⟩ :=
    (lConsCap_le_mono hvar_le hlc_τ le_rfl (by decide)).trans (by constructor <;> (dsimp only []; omega))
  let sBr2 := lPolyULeOutCap (lGive1Cap (lCtxExt1Cap ⟨0, 0, 0, 0, 1⟩) lVarCap)
      (lGive2Cap lVarCap (lCtxExt2Cap (fun w => ⟨0, w + 1, 0, 1, 1⟩)) sSuccB.width) sSuccB
  have hbr2_lc' : sBr2.Le ⟨3 * ed + 1850, 14, 3 * ed + 128, 256, 3⟩ := by
    dsimp only [sBr2, lGive1Cap, lGive2Cap, lCtxExt2Cap]
    exact (lPolyULeOutCap_le_mono hlc_g1b hlc_c2 hsucc_b' le_rfl le_rfl le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  let sBr1 := lPolyULeOutCap (lCtxExt1Cap ⟨0, 0, 0, 0, 1⟩)
      (lCtxExt2Cap (fun w => ⟨0, w + 1, 0, 1, 1⟩) (lInrCap (lProjCap lVarCap)).width)
      (lInrCap (lProjCap lVarCap))
  let sCond := lCondCap lVarCap sBr2 sBr1
  have hcond_lc' : sCond.Le ⟨3 * ed + 1910, 14, 3 * ed + 128, 256, 3⟩ :=
    (lCondCap_le_mono hvar_le hbr2_lc' hbr1_lc le_rfl le_rfl le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hlc_og1a := lAddCap_le_mono (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) hpv (by decide) le_rfl
  have hlc_og1b : (lAddCap (lAddCap ⟨0, 0, 0, 0, 1⟩ (lProjCap lVarCap)) ⟨1, 0, 0, 0, 1⟩).Le ⟨50, 2, 0, 256, 3⟩ :=
    (lAddCap_le_mono hlc_og1a (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)).trans (by constructor <;> (dsimp only []; omega))
  have hlc_oτ : (⟨0, Max.max sCond.width 1 + 1, 0, 1, 1⟩ : LogSummary).Le ⟨0, 15, 0, 1, 1⟩ :=
    ⟨le_rfl, by have := hcond_lc'.width; dsimp only [] at this ⊢; omega, le_rfl, le_rfl, le_rfl⟩
  have hlc_oc2 : (lConsCap (lProjCap lVarCap) ⟨0, Max.max sCond.width 1 + 1, 0, 1, 1⟩).Le ⟨40, 15, 0, 256, 3⟩ :=
    (lConsCap_le_mono hpv hlc_oτ le_rfl (by decide)).trans (by constructor <;> (dsimp only []; omega))
  have hlc_out' : (lListCasesCap (lProjCap lVarCap) (lInrCap (lProjCap lVarCap)) sSuccB).Le ⟨3 * ed + 2070, 15, 3 * ed + 138, 256, 3⟩ := by
    dsimp only [lListCasesCap, lGive1Cap, lGive2Cap]
    exact (lPolyULeOutCap_le_mono hlc_og1b hlc_oc2 hcond_lc' le_rfl le_rfl le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hlp_init : (lConsPairCap ⟨ed / 4 + 555, 5, 19, 256, 3⟩ ⟨ed + 555, 5, ed + 19, 256, 3⟩).Le
      ⟨ed + 580, 5, ed + 19, 256, 3⟩ :=
    (lConsPairCap_le_t3 (sA := ⟨ed / 4 + 555, 5, 19, 256, 3⟩) (sB := ⟨ed + 555, 5, ed + 19, 256, 3⟩) le_rfl le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hlp_inv : (lAddCap ⟨ed / 4 + 555, 5, 19, 256, 3⟩ ⟨ed + 150, 3, ed + 9, 256, 3⟩).Le
      ⟨ed + 570, 5, ed + 19, 256, 3⟩ :=
    (lAddCap_le_of_tiers3 (a := ⟨ed / 4 + 555, 5, 19, 256, 3⟩) (b := ⟨ed + 150, 3, ed + 9, 256, 3⟩) le_rfl le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hlp_out : (lLoopCap ⟨ed / 4 + 6, 0, 0, 0, 1⟩
      (lConsPairCap ⟨ed / 4 + 555, 5, 19, 256, 3⟩ ⟨ed + 555, 5, ed + 19, 256, 3⟩)
      (lAddCap ⟨ed / 4 + 555, 5, 19, 256, 3⟩ ⟨ed + 150, 3, ed + 9, 256, 3⟩)
      (lListCasesCap (lProjCap lVarCap) (lInrCap (lProjCap lVarCap)) sSuccB)).Le
      ⟨4 * ed + 2500, 16, 4 * ed + 250, 256, 3⟩ :=
    (lLoopCap_le_mono (LogSummary.Le.refl ⟨ed / 4 + 6, 0, 0, 0, 1⟩) hlp_init hlp_inv hlc_out'
      (le_of_lt (by decide : 1 < 3)) le_rfl le_rfl le_rfl).trans
      (by constructor <;> (dsimp only []; omega))
  have hfin := lMaxS_le_mono hlp_out (LogSummary.Le.refl ⟨ed + 150, 3, ed + 9, 256, 3⟩)
  dsimp only [lResizeCap]
  refine hfin.trans (by constructor <;> (dsimp only []; omega))

private theorem lPolyULeSelfCap_un_pow_le (ed : ℕ) :
    (lPolyULeSelfCap (lCtxHold1Cap ⟨ed / 4 + 530, 5, 19, 256, 3⟩) ⟨4 * ed + 2500, 16, 4 * ed + 250, 256, 3⟩).Le
      (lUnPowXCoreCap ed) := by
  set sH := lCtxHold1Cap ⟨ed / 4 + 530, 5, 19, 256, 3⟩
  have hh2 : sH.Le ⟨ed / 4 + 555, 5, 19, 256, 3⟩ := by
    have hh1 := lAddCap_le_of_tiers3 (a := ⟨0, 0, 0, 0, 1⟩) (b := ⟨ed / 4 + 530, 5, 19, 256, 3⟩) (by decide) le_rfl
    dsimp only [sH, lCtxHold1Cap]
    exact (lAddCap_le_mono hh1 (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)).trans
      (by constructor <;> (dsimp only []; omega))
  clear_value sH
  dsimp only [lPolyULeSelfCap]
  have hble : Nat.ble (fastMax sH.tiers 3) 3 = true := by
    rw [fastMax_eq_max]; exact Nat.ble_eq.mpr (max_le hh2.tiers le_rfl)
  rw [hble]; simp only [Bool.cond_true]
  dsimp only [lPolyULeSelfCapFast, lUnPowXCoreCap]
  have he1 := hh2.eb; have hw1 := hh2.width; have hd1 := hh2.ed; have hc1 := hh2.count
  dsimp only [] at he1 hw1 hd1 hc1
  constructor <;> (dsimp only []; (try simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq, nat_div_eq_hdiv]); omega)

/-- Parametric `LogPolPairLe` bound for `QL.Poly.un_pow.xcore.xdata c` given `c ≤ 2 ^ ed`. -/
theorem logPolPair_un_pow_xcore_le (c : ℕ) {ed : ℕ} (hc : c ≤ 2 ^ ed) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata c) (lUnPowXCoreCap ed) := by
  have hhalf1 : (c - 1) / 2 ≤ 2 ^ ed :=
    le_trans (Nat.div_le_self _ _) (le_trans (Nat.sub_le _ _) hc)
  have hhalf2 : c / 2 ≤ 2 ^ ed :=
    le_trans (Nat.div_le_self _ _) hc
  have hd : LogPolPairLe (QL.Named.Library.Poly.QL.Poly.const.xdata c) ⟨ed / 4 + 6, 0, 0, 0, 1⟩ := by
    have h := logPolPair_const_nat hc
    have hsz : (ed + 6).size ≤ ed / 4 + 6 := by have := size_le_div4 (ed + 6); omega
    exact h.mono hsz le_rfl le_rfl le_rfl le_rfl
  have hinv : LogPolLe (poly_small_un_pow_xdata QL.Named.Library.Poly.QL.PolyT.given.xdata.2 c)
      ⟨ed + 40, 2, ed + 2, 256, 3⟩ :=
    (logPolLe_small_un_pow hc).mono_le (lSmallUnPowCap_le ed)
  have hinv1 : LogPolLe (poly_small_un_pow_xdata QL.Named.Library.Poly.QL.PolyT.given.xdata.2 ((c - 1) / 2))
      ⟨ed + 40, 2, ed + 2, 256, 3⟩ :=
    (logPolLe_small_un_pow hhalf1).mono_le (lSmallUnPowCap_le ed)
  have hinv2 : LogPolLe (poly_small_un_pow_xdata QL.Named.Library.Poly.QL.PolyT.given.xdata.2 (c / 2))
      ⟨ed + 40, 2, ed + 2, 256, 3⟩ :=
    (logPolLe_small_un_pow hhalf2).mono_le (lSmallUnPowCap_le ed)
  have hvar : LogPolPairLe QL.Named.Library.Poly.QL.Poly.var.xdata ⟨9, 2, 0, 256, 3⟩ :=
    lVarCap_eq ▸ logPolPair_var
  have hgiv : LogPolPairLe QL.Named.Library.Poly.QL.PolyT.given.xdata ⟨9, 2, 0, 256, 3⟩ := hvar
  have hwk_var : LogPolPairLe (QL.Named.Library.Poly.QL.Poly.weaken.xdata QL.Named.Library.Poly.QL.PolyT.given.xdata)
      ⟨32, 3, 0, 256, 3⟩ :=
    (logPolPair_weaken hgiv).mono_le ((lWeakenCap_le_t3 (by decide)).trans (by decide))
  have hsnd_var : LogPolPairLe (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
      ⟨32, 2, 0, 256, 3⟩ :=
    (logPolPair_snd hvar).mono_le ((lProjCap_le_t3 (by decide)).trans (by decide))
  have hs1 : LogPolPairLe _ ⟨ed + 40, 3, ed + 2, 256, 3⟩ :=
    (logPolPair_resize_small hsnd_var hinv1.of_shift).mono_le (by
      have hm := lMaxS_le (a := ⟨32, 2, 0, 256, 3⟩) (b := lShiftCap ⟨ed + 40, 2, ed + 2, 256, 3⟩)
      dsimp only [lResizeCap]; refine hm.trans ?_
      dsimp only [lShiftCap]; constructor <;> (simp only [Nat.add_eq]; omega))
  have hs2 : LogPolPairLe _ ⟨ed + 40, 3, ed + 2, 256, 3⟩ :=
    (logPolPair_resize_small hsnd_var hinv2.of_shift).mono_le (by
      have hm := lMaxS_le (a := ⟨32, 2, 0, 256, 3⟩) (b := lShiftCap ⟨ed + 40, 2, ed + 2, 256, 3⟩)
      dsimp only [lResizeCap]; refine hm.trans ?_
      dsimp only [lShiftCap]; constructor <;> (simp only [Nat.add_eq]; omega))
  have heven : LogPolPairLe _ ⟨ed + 225, 3, ed + 27, 256, 3⟩ :=
    (logPolPair_un_mul hs2 hs2).mono_le (by
      dsimp only [lUnMulCap, lUnMulCapFast]
      have hble : Nat.ble (fastMax 3 3) 3 = true := by decide
      rw [hble]; simp only [Bool.cond_true]
      constructor <;> (simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq, nat_div_eq_hdiv]; omega))
  have hodd1 : LogPolPairLe _ ⟨ed + 225, 3, ed + 27, 256, 3⟩ :=
    (logPolPair_un_mul hs1 hs1).mono_le (by
      dsimp only [lUnMulCap, lUnMulCapFast]
      have hble : Nat.ble (fastMax 3 3) 3 = true := by decide
      rw [hble]; simp only [Bool.cond_true]
      constructor <;> (simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq, nat_div_eq_hdiv]; omega))
  have hodd : LogPolPairLe _ ⟨ed + 410, 3, ed + 52, 256, 3⟩ :=
    (logPolPair_un_mul hodd1 hwk_var).mono_le (by
      dsimp only [lUnMulCap, lUnMulCapFast]
      have hble : Nat.ble (fastMax 3 3) 3 = true := by decide
      rw [hble]; simp only [Bool.cond_true]
      constructor <;> (simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq, nat_div_eq_hdiv]; omega))
  have hup : LogPolPairLe _ ⟨ed + 470, 3, ed + 52, 256, 3⟩ :=
    (logPolPair_ite logPolPair_mod_two_fst_var hodd heven).mono_le (by
      have hc' := lCondCap_le_t3 (sC := ⟨4, 2, 1, 1, 1⟩) (sA := ⟨ed + 410, 3, ed + 52, 256, 3⟩)
        (sB := ⟨ed + 225, 3, ed + 27, 256, 3⟩) (by decide) (le_rfl) (le_rfl)
      refine hc'.trans (by constructor <;> (dsimp only []; omega)))
  have helem : LogPolLe (QL.Named.Library.Poly.QL.Small.nat_le.xdata
      (QL.Named.Library.Poly.QL.Poly.const.xdata c)) ⟨ed / 4 + 20, 0, 1, 256, 3⟩ :=
    (logPolLe_pbd_mul logPolLe_pbd_const2 hd.2).mono_le (by
      have hm := lPbdMulCap_le_t3 (s := ⟨1, 0, 0, 0, 1⟩) (t := ⟨ed / 4 + 6, 0, 0, 0, 1⟩) (by decide) (le_of_lt (by decide : 1 < 3))
      refine hm.trans (by constructor <;> (dsimp only []; omega)))
  have hbase : LogPolPairLe (QL.Named.Library.Poly.QL.Poly.weaken.xdata
      (QL.Named.Library.Poly.QL.Poly.const.xdata (QL.UnaryNumber.mk 1))) ⟨24, 1, 0, 256, 3⟩ :=
    (logPolPair_weaken logPolPair_const_un1).mono_le (lWeakenCap_le_t3 (by decide))
  -- Now inline `poly_recDown_eq` with step-by-step `.mono_le`!
  change LogPolPairLe (QL.Named.Library.Poly.QL.Poly.recDown.xdata _ _ _ _ _ _ _ _) _
  rw [poly_recDown_eq]
  have hfst_var : LogPolPairLe (QL.Named.Library.Poly.QL.Poly.fst.xdata QL.Named.Library.Poly.QL.Poly.var.xdata)
      ⟨32, 2, 0, 256, 3⟩ :=
    (logPolPair_fst hvar).mono_le ((lProjCap_le_t3 (by decide)).trans (by decide))
  have harg : LogPolPairLe _ ⟨ed / 4 + 35, 2, 1, 256, 3⟩ :=
    (logPolPair_resize_small hfst_var helem.of_shift).mono_le (by
      have hm := lMaxS_le (a := ⟨32, 2, 0, 256, 3⟩) (b := lShiftCap ⟨ed / 4 + 20, 0, 1, 256, 3⟩)
      dsimp only [lResizeCap]; refine hm.trans ?_; dsimp only [lShiftCap]; constructor <;> (simp only [Nat.add_eq]; omega))
  have hat_cond : LogPolPairLe _ ⟨ed / 4 + 160, 3, 8, 256, 3⟩ :=
    (logPolPair_atExt logPolPair_nat_eq_zero_var harg).mono_le (by
      have ha := lAtExtCap_le_t3 (sF := ⟨3, 0, 0, 0, 1⟩) (sA := ⟨ed / 4 + 35, 2, 1, 256, 3⟩) (by decide) le_rfl
      refine ha.trans (by constructor <;> (dsimp only []; omega)))
  have hat_base : LogPolPairLe _ ⟨ed / 4 + 220, 3, 8, 256, 3⟩ :=
    (logPolPair_atExt hbase harg).mono_le (by
      have ha := lAtExtCap_le_t3 (sF := ⟨24, 1, 0, 256, 3⟩) (sA := ⟨ed / 4 + 35, 2, 1, 256, 3⟩) (by decide) le_rfl
      refine ha.trans (by constructor <;> (dsimp only []; omega)))
  have hat_step : LogPolPairLe _ ⟨ed / 4 + 160, 4, 9, 256, 3⟩ :=
    (logPolPair_atExt logPolPair_half_var harg).mono_le (by
      have ha := lAtExtCap_le_t3 (sF := ⟨3, 2, 1, 1, 1⟩) (sA := ⟨ed / 4 + 35, 2, 1, 256, 3⟩) (by decide) le_rfl
      refine ha.trans (by constructor <;> (dsimp only []; omega)))
  have hbr1 : LogPolPairLe _ ⟨ed / 4 + 265, 3, 8, 256, 3⟩ :=
    (logPolPair_inr (logPolPair_mk hat_base hsnd_var)).mono_le (by
      have hc1 := lConsPairCap_le_t3 (sA := ⟨ed / 4 + 220, 3, 8, 256, 3⟩) (sB := ⟨32, 2, 0, 256, 3⟩) le_rfl (by decide)
      have hc2 := lConsPairCap_le_mono (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) hc1 (by decide) le_rfl
      dsimp only [lInrCap]
      refine hc2.trans (by constructor <;> (dsimp only []; omega)))
  have hbr2 : LogPolPairLe _ ⟨ed / 4 + 205, 4, 9, 256, 3⟩ :=
    (logPolPair_inl (logPolPair_mk hat_step (logPolPair_cons hfst_var hsnd_var))).mono_le (by
      have hc0 := lConsPairCap_le_t3 (sA := ⟨32, 2, 0, 256, 3⟩) (sB := ⟨32, 2, 0, 256, 3⟩) (by decide) (by decide)
      have hc1 := lConsPairCap_le_mono (LogSummary.Le.refl ⟨ed / 4 + 160, 4, 9, 256, 3⟩) hc0 le_rfl le_rfl
      have hc2 := lConsPairCap_le_mono (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) hc1 (by decide) le_rfl
      dsimp only [lUnSuccCap]
      refine hc2.trans (by constructor <;> (dsimp only []; omega)))
  have hbody : LogPolPairLe _ ⟨ed / 4 + 325, 4, 9, 256, 3⟩ :=
    (logPolPair_ite' hat_cond hbr1 hbr2).mono_le (by
      have hc := lCondCap_le_t3 (sC := ⟨ed / 4 + 160, 3, 8, 256, 3⟩) (sA := ⟨ed / 4 + 265, 3, 8, 256, 3⟩)
        (sB := ⟨ed / 4 + 205, 4, 9, 256, 3⟩) le_rfl le_rfl le_rfl
      refine hc.trans (by constructor <;> (dsimp only []; omega)))
  have hloopInv : LogPolLe (QL.Named.Library.Poly.QL.Small.prod.xdata _
      (QL.Named.Library.Poly.QL.Small.list.xdata _ _)) ⟨ed / 4 + 55, 0, 2, 256, 3⟩ :=
    (helem.of_add ((logPolLe_pbd_mul hd.2 helem).of_add logPolLe_pbd_const1)).mono_le (by
      have hm := lPbdMulCap_le_t3 (s := ⟨ed / 4 + 6, 0, 0, 0, 1⟩) (t := ⟨ed / 4 + 20, 0, 1, 256, 3⟩) (le_of_lt (by decide : 1 < 3)) le_rfl
      have ha1 := lAddCap_le_mono hm (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) le_rfl (by decide)
      have ha2 := lAddCap_le_mono (LogSummary.Le.refl ⟨ed / 4 + 20, 0, 1, 256, 3⟩) ha1 le_rfl le_rfl
      refine ha2.trans (by constructor <;> (dsimp only []; omega)))
  have hinit_lp : LogPolPairLe _ ⟨ed / 4 + 30, 0, 0, 256, 3⟩ :=
    (logPolPair_mk hd logPolPair_nil).mono_le (by
      have hc := lConsPairCap_le_t3 (sA := ⟨ed / 4 + 6, 0, 0, 0, 1⟩) (sB := ⟨0, 0, 0, 0, 1⟩) (le_of_lt (by decide : 1 < 3)) (by decide)
      refine hc.trans (by constructor <;> (dsimp only []; omega)))
  have hloop : LogPolPairLe _ ⟨ed / 4 + 530, 5, 19, 256, 3⟩ :=
    (logPolPair_loop hd.2 hinit_lp hloopInv hbody).mono_le (by
      have hl := lLoopCap_le_t3 (sBound := ⟨ed / 4 + 6, 0, 0, 0, 1⟩) (sInit := ⟨ed / 4 + 30, 0, 0, 256, 3⟩)
        (sInv := ⟨ed / 4 + 55, 0, 2, 256, 3⟩) (sBody := ⟨ed / 4 + 325, 4, 9, 256, 3⟩)
        (le_of_lt (by decide : 1 < 3)) le_rfl le_rfl le_rfl
      refine hl.trans (by constructor <;> (dsimp only []; omega)))
  have hheld : LogPolPairLe _ ⟨ed / 4 + 530, 5, 19, 256, 3⟩ :=
    (logPolPair_held hloop).mono_le (by
      dsimp only [lHeldCap]; rw [lCtxHolding1Cap_eq]
      have hm := lMaxS_le (a := ⟨9, 0, 0, 256, 3⟩) (b := ⟨ed / 4 + 530, 5, 19, 256, 3⟩)
      refine hm.trans (by constructor <;> (dsimp only []; omega)))
  have hheld_s : LogPolPairLe _ ⟨ed / 4 + 555, 5, 19, 256, 3⟩ :=
    (logPolPair_snd hheld).mono_le ((lProjCap_le_t3 le_rfl).trans (by constructor <;> (dsimp only []; omega)))
  have hheld_f : LogPolPairLe _ ⟨ed / 4 + 555, 5, 19, 256, 3⟩ :=
    (logPolPair_fst hheld).mono_le ((lProjCap_le_t3 le_rfl).trans (by constructor <;> (dsimp only []; omega)))
  have hdown := logCtxLe_holding
  have hunder := logCtxLe_under hdown
  have helem_d : LogPolLe _ ⟨ed / 4 + 130, 1, 8, 256, 3⟩ :=
    (logPolLe_small_le helem hdown).mono_le (by
      have hs := lSubstCap_le_of_tiers3 (s := ⟨ed / 4 + 20, 0, 1, 256, 3⟩) (sσ := ⟨0, 1, 0, 1, 1⟩) le_rfl (by decide)
      refine hs.trans (by constructor <;> (dsimp only []; omega)))
  have hinv_d : LogPolLe _ ⟨ed + 150, 3, ed + 9, 256, 3⟩ :=
    (logPolLe_small_le hinv hdown).mono_le (by
      have hs := lSubstCap_le_of_tiers3 (s := ⟨ed + 40, 2, ed + 2, 256, 3⟩) (sσ := ⟨0, 3, 0, 1, 1⟩) le_rfl (by decide)
      refine hs.trans (by constructor <;> (dsimp only []; omega)))
  have hup_u : LogPolPairLe _ ⟨ed + 600, 5, ed + 60, 256, 3⟩ :=
    (logPolPair_poly_le_ctx hup hunder).mono_le (by
      have hu1 : (lCtxUnder1Cap lCtxHolding1Cap).Le ⟨60, 2, 0, 256, 3⟩ := by decide
      have hu2 : (lCtxUnder2Cap (fun w => ⟨0, w + 1, 0, 1, 1⟩) 3).Le ⟨25, 5, 0, 256, 3⟩ := by decide
      have hp := lPolyULeOutCap_le_mono hu1 hu2 (LogSummary.Le.refl ⟨ed + 470, 3, ed + 52, 256, 3⟩) le_rfl le_rfl le_rfl
      refine hp.trans (by constructor <;> (dsimp only []; omega)))
  -- Now inline `logPolPair_ascend` + `logPolPair_foldl_of_length` with `_le_mono`!
  have hfeed : LogPolPairLe _ ⟨2 * ed + 800, 7, 2 * ed + 80, 256, 3⟩ :=
    (logPolPair_feed2 hup_u (logCtxLe_ext logCtxLe_refl)
      (logPolPair_resize_small hsnd_var helem_d.of_shift)
      (logPolPair_resize_small hfst_var hinv_d.of_shift)).mono_le (by
      have hsh1 : (lShiftCap ⟨ed / 4 + 130, 1, 8, 256, 3⟩).Le ⟨ed / 4 + 130, 2, 8, 256, 3⟩ := by
        dsimp only [lShiftCap]; constructor <;> (simp only [Nat.add_eq]; omega)
      have hsh2 : (lShiftCap ⟨ed + 150, 3, ed + 9, 256, 3⟩).Le ⟨ed + 150, 4, ed + 9, 256, 3⟩ := by
        dsimp only [lShiftCap]; constructor <;> (simp only [Nat.add_eq]; omega)
      have hr1 := (lMaxS_le_mono (LogSummary.Le.refl ⟨32, 2, 0, 256, 3⟩) hsh1).trans
        (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨ed / 4 + 130, 2, 8, 256, 3⟩)
      have hr2 := (lMaxS_le_mono (LogSummary.Le.refl ⟨32, 2, 0, 256, 3⟩) hsh2).trans
        (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨ed + 150, 4, ed + 9, 256, 3⟩)
      have hcp := (lConsPairCap_le_mono hr1 hr2 le_rfl le_rfl).trans
        (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨ed + 175, 4, ed + 9, 256, 3⟩)
      have he1 : lCtxExt1Cap ⟨0, 0, 0, 0, 1⟩ = ⟨9, 1, 0, 256, 3⟩ := by decide
      have hg1a := lAddCap_le_mono (LogSummary.Le.refl ⟨9, 1, 0, 256, 3⟩) hcp le_rfl le_rfl
      have hg1b := (lAddCap_le_mono hg1a (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)).trans
        (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨ed + 200, 4, ed + 9, 256, 3⟩)
      have hτ : (lShiftCap ⟨0, Max.max 5 1 + 1, 0, 1, 1⟩).Le ⟨0, 7, 0, 1, 1⟩ := by decide
      have hc2 := (lConsCap_le_mono hcp hτ le_rfl (by decide)).trans
        (by constructor <;> (dsimp only []; omega) : LogSummary.Le _ ⟨ed + 190, 7, ed + 9, 256, 3⟩)
      have hp := lPolyULeOutCap_le_mono hg1b hc2 (LogSummary.Le.refl ⟨ed + 600, 5, ed + 60, 256, 3⟩) le_rfl le_rfl le_rfl
      dsimp only [lFeed2Cap, lGive1Cap, lGive2Cap, lCtxExt2Cap, lResizeCap]
      rw [he1]
      refine hp.trans (by constructor <;> (dsimp only []; omega)))
  have hstep_m : LogPolPairLe _ ⟨2 * ed + 920, 9, 2 * ed + 90, 256, 3⟩ :=
    (logPolPair_extMono2 hfeed).mono_le (by
      have he1 : lCtxExt1Cap ⟨0, 0, 0, 0, 1⟩ = ⟨9, 1, 0, 256, 3⟩ := by decide
      have hg1a := lAddCap_le_mono (LogSummary.Le.refl ⟨9, 1, 0, 256, 3⟩) (LogSummary.Le.refl ⟨9, 2, 0, 256, 3⟩) le_rfl le_rfl
      have hg1b := lAddCap_le_mono hg1a (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)
      have hτ : (lShiftCap ⟨0, Max.max 7 1 + 1, 0, 1, 1⟩).Le ⟨0, 9, 0, 1, 1⟩ := by decide
      have hc2 := lConsCap_le_mono (LogSummary.Le.refl ⟨9, 2, 0, 256, 3⟩) hτ le_rfl (by decide)
      have hp := lPolyULeOutCap_le_mono hg1b hc2 (LogSummary.Le.refl ⟨2 * ed + 800, 7, 2 * ed + 80, 256, 3⟩) le_rfl le_rfl le_rfl
      dsimp only [lExtMonoCap, lGive1Cap, lGive2Cap, lCtxExt2Cap]
      rw [he1, lVarCap_eq]
      refine hp.trans (by constructor <;> (dsimp only []; omega)))
  have hinit_a : LogPolPairLe _ ⟨ed + 555, 5, ed + 19, 256, 3⟩ :=
    (logPolPair_resize_small hheld_f hinv_d).mono_le (by
      have hm := lMaxS_le (a := ⟨ed / 4 + 555, 5, 19, 256, 3⟩) (b := ⟨ed + 150, 3, ed + 9, 256, 3⟩)
      dsimp only [lResizeCap]; refine hm.trans (by constructor <;> (dsimp only []; omega)))
  have hasc : LogPolPairLe _ ⟨4 * ed + 2500, 16, 4 * ed + 250, 256, 3⟩ :=
    (logPolPair_foldl_of_length hheld_s hd.2 hinit_a hstep_m hinv_d).mono_le (lFoldlOfLengthCap_un_pow_le ed)
  -- Final `poly_le_self hasc (logCtxLe_hold hloop)`
  exact (logPolPair_poly_le_self hasc (logCtxLe_hold hloop)).mono_le (lPolyULeSelfCap_un_pow_le ed)

/-- Tight `.2` cap for `QL.Poly.un_pow.xcore.xdata c`: linear `1 * ed + 18` (zero `4 * ed`!). -/
def lUnPowXCore2Cap (ed : ℕ) : LogSummary :=
  ⟨Nat.add ed 200, 4, Nat.add ed 18, 256, 3⟩

private theorem poly_recDown_2_eq (d : (BinaryTree × Pol) × Pol) (bound elem inv : Pol)
    (cond step base up : (BinaryTree × Pol) × Pol) :
    (QL.Named.Library.Poly.QL.Poly.recDown.xdata d bound elem inv cond step base up).2 =
    (QL.Named.Library.Poly.QL.Small.le.xdata inv QL.Named.Library.Poly.QL.Ctx.Le.holding.xdata).subst
      (QL.Named.Library.Poly.QL.Ctx.Le.hold.xdata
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
                  (QL.Named.Library.Poly.QL.Poly.snd.xdata QL.Named.Library.Poly.QL.Poly.var.xdata))))))).2 := by
  rw [poly_recDown_eq]
  rfl

theorem logPol2_un_pow_xcore_le (c : ℕ) {ed : ℕ} (hc : c ≤ 2 ^ ed) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata c).2 (lUnPowXCore2Cap ed) := by
  have hinv : LogPolLe (poly_small_un_pow_xdata QL.Named.Library.Poly.QL.PolyT.given.xdata.2 c)
      ⟨ed + 40, 2, ed + 2, 256, 3⟩ :=
    (logPolLe_small_un_pow hc).mono_le (lSmallUnPowCap_le ed)
  have hinv_d : LogPolLe _ ⟨ed + 150, 3, ed + 9, 256, 3⟩ :=
    (logPolLe_small_le hinv logCtxLe_holding).mono_le (by
      have hs := lSubstCap_le_of_tiers3 (s := ⟨ed + 40, 2, ed + 2, 256, 3⟩) (sσ := ⟨0, 3, 0, 1, 1⟩) le_rfl (by decide)
      refine hs.trans (by constructor <;> (dsimp only []; omega)))
  change LogPolLe (QL.Named.Library.Poly.QL.Poly.recDown.xdata _ _ _ _ _ _ _ _).2 _
  rw [poly_recDown_2_eq]
  have hsub : LogPolLe _ (lSubstCap ⟨ed + 150, 3, ed + 9, 256, 3⟩ ⟨0, 4, 0, 1, 1⟩) :=
    hinv_d.of_subst (LogSubstLe.of_self 3)
  refine hsub.mono_le ?_
  have hs := lSubstCap_le_of_tiers3 (s := ⟨ed + 150, 3, ed + 9, 256, 3⟩) (sσ := ⟨0, 4, 0, 1, 1⟩) le_rfl (by decide)
  dsimp only [lUnPowXCore2Cap]
  exact hs.trans (by constructor <;> (dsimp only []; (try simp only [Nat.add_eq]); omega))

end UnPowXCore

private def lUnPowCapRaw (sA : LogSummary) (ed : ℕ) : LogSummary :=
  lPolyULeOutCap
    (lGive1Cap ⟨0, 0, 0, 0, 1⟩ sA)
    (lGive2Cap sA (fun _ => ⟨0, 0, 0, 0, 1⟩) 17)
    (lUnPowXCoreCap ed)

def lUnPowCapFast (sA : LogSummary) (ed : ℕ) : LogSummary :=
  ⟨Nat.add (fastMax sA.eb (Nat.add (Nat.mul 4 ed) (fastMax sA.eb (Nat.add (Nat.div sA.width 4) sA.ed)))) 2850,
   sA.width,
   Nat.add (Nat.add (Nat.mul 4 ed) sA.ed) 350,
   fastMax (fastMax sA.count (Nat.mul 2 sA.width)) 256,
   3⟩

def lUnPowCap (sA : LogSummary) (ed : ℕ) : LogSummary :=
  cond (Nat.ble sA.tiers 3)
    (lUnPowCapFast sA ed)
    (lUnPowCapRaw sA ed)

private theorem lUnPowCapRaw_le_fast {sA : LogSummary} (hA : sA.tiers ≤ 3) (ed : ℕ) :
    (lUnPowCapRaw sA ed).Le (lUnPowCapFast sA ed) := by
  have h1 := lAddCap_le_mono (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) (LogSummary.Le.refl sA) (by decide) hA
  have h2 := lAddCap_le_mono h1 (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)
  have hc := lConsCap_le_mono (LogSummary.Le.refl sA) (LogSummary.Le.refl ⟨0, 0, 0, 0, 1⟩) hA (by decide)
  have hp := lPolyULeOutCap_le_mono h2 hc (LogSummary.Le.refl (lUnPowXCoreCap ed)) le_rfl le_rfl (by dsimp [lUnPowXCoreCap]; exact le_rfl)
  dsimp only [lUnPowCapRaw, lGive1Cap, lGive2Cap]
  refine hp.trans ?_
  dsimp only [lUnPowCapFast, lUnPowXCoreCap]
  constructor <;> (simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq, nat_div_eq_hdiv]; omega)

theorem logPolPair_un_pow {a : (BinaryTree × Pol) × Pol} {sA : LogSummary}
    (ha : LogPolPairLe a sA) {c ed : ℕ} (hc : c ≤ 2 ^ ed) :
    LogPolPairLe (QL.Named.Library.Poly.QL.Poly.un_pow.xdata a c) (lUnPowCap sA ed) := by
  have hraw : LogPolPairLe (QL.Named.Library.Poly.QL.Poly.un_pow.xdata a c) (lUnPowCapRaw sA ed) :=
    logPolPair_poly_le_ctx (logPolPair_un_pow_xcore_le c hc) (logCtxLe_give logCtxLe_bare ha)
  unfold lUnPowCap
  cases h : Nat.ble sA.tiers 3
  · simp only [Bool.cond_false]; exact hraw
  · simp only [Bool.cond_true]
    exact hraw.mono_le (lUnPowCapRaw_le_fast (Nat.ble_eq.mp h) ed)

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

private def lUnaryExtOutCapRaw (sH : LogSummary) (ed : ℕ) : LogSummary :=
  LogSummary.max (lWeakenCap sH) (lUnaryExtInrCap sH ed)

def lUnaryExtOutCapFast (sH : LogSummary) (ed : ℕ) : LogSummary :=
  let w := fastMax (Nat.add sH.width 1) 2
  ⟨Nat.add (fastMax sH.eb (Nat.add (Nat.div w 4) (fastMax sH.ed (Nat.mul 4 ed)))) 3250,
   w,
   Nat.add (fastMax sH.ed (Nat.mul 4 ed)) 450,
   fastMax (fastMax sH.count (Nat.mul 2 w)) 256,
   3⟩

/-- Output cap for `Ctx.Unary.ext.xdata h p` given `sH = H (lExtArgCap ls)` and `ed = ls.ed`.
Evaluates in ~100 kernel heartbeats (down from ~546,000 heartbeats) whenever `sH.tiers ≤ 3`. -/
def lUnaryExtOutCap (sH : LogSummary) (ed : ℕ) : LogSummary :=
  cond (Nat.ble sH.tiers 3)
    (lUnaryExtOutCapFast sH ed)
    (lUnaryExtOutCapRaw sH ed)

private theorem lUnaryExtOutCapRaw_le_fast {sH : LogSummary} (hH : sH.tiers ≤ 3) (ed : ℕ) :
    (lUnaryExtOutCapRaw sH ed).Le (lUnaryExtOutCapFast sH ed) := by
  have hwk := lWeakenCap_le_t3 hH
  have hsu : (lUnSuccCap sH).Le ⟨sH.eb + 22, sH.width, sH.ed, max sH.count 256, 3⟩ := by
    have h := lConsPairCap_le_t3 (sA := ⟨0, 0, 0, 0, 1⟩) (by decide) hH
    dsimp only [lUnSuccCap]; refine h.trans (by constructor <;> (dsimp only []; omega))
  have hwksu : (lWeakenCap (lUnSuccCap sH)).Le ⟨sH.eb + 44, sH.width + 1, sH.ed, max sH.count 256, 3⟩ := by
    have h := lWeakenCap_le_t3 hsu.tiers
    refine h.trans ⟨by have := hsu.eb; dsimp only [] at this ⊢; omega,
      by have := hsu.width; dsimp only [] at this ⊢; omega,
      by have := hsu.ed; dsimp only [] at this ⊢; omega,
      by have := hsu.count; dsimp only [] at this ⊢; omega, le_rfl⟩
  have hpow : (lUnPowCap ⟨5, 2, 1, 1, 1⟩ ed).Le ⟨4 * ed + 2860, 2, 4 * ed + 355, 256, 3⟩ := by
    dsimp only [lUnPowCap, lUnPowCapFast]
    have hble : Nat.ble 1 3 = true := rfl
    rw [hble]; simp only [Bool.cond_true]
    constructor <;> (simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq, nat_div_eq_hdiv]; omega)
  have hmul : (lUnMulCap (lUnPowCap ⟨5, 2, 1, 1, 1⟩ ed) (lWeakenCap (lUnSuccCap sH))).Le
      ⟨max sH.eb (max (sH.width + 1) 2 / 4 + max sH.ed (4 * ed)) + 3080,
       max (sH.width + 1) 2,
       max sH.ed (4 * ed) + 385,
       max (max sH.count (2 * max (sH.width + 1) 2)) 256, 3⟩ := by
    dsimp only [lUnMulCap]
    have hble : Nat.ble (fastMax (lUnPowCap ⟨5, 2, 1, 1, 1⟩ ed).tiers (lWeakenCap (lUnSuccCap sH)).tiers) 3 = true := by
      rw [fastMax_eq_max]; exact Nat.ble_eq.mpr (max_le hpow.tiers hwksu.tiers)
    rw [hble]; simp only [Bool.cond_true]
    dsimp only [lUnMulCapFast]
    have pw1 := hpow.eb; have pw2 := hpow.width; have pw3 := hpow.ed; have pw4 := hpow.count
    have ws1 := hwksu.eb; have ws2 := hwksu.width; have ws3 := hwksu.ed; have ws4 := hwksu.count
    dsimp only [] at pw1 pw2 pw3 pw4 ws1 ws2 ws3 ws4
    have hdiv : max (lUnPowCap ⟨5, 2, 1, 1, 1⟩ ed).width (lWeakenCap (lUnSuccCap sH)).width / 4 ≤
        max (sH.width + 1) 2 / 4 := Nat.div_le_div_right (by omega)
    constructor <;> (simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq, nat_div_eq_hdiv]; omega)
  have hbody : (lUnAddCap (lWeakenCap sH) (lUnMulCap (lUnPowCap ⟨5, 2, 1, 1, 1⟩ ed) (lWeakenCap (lUnSuccCap sH)))).Le
      ⟨max sH.eb (max (sH.width + 1) 2 / 4 + max sH.ed (4 * ed)) + 3220,
       max (sH.width + 1) 2,
       max sH.ed (4 * ed) + 400,
       max (max sH.count (2 * max (sH.width + 1) 2)) 256, 3⟩ := by
    dsimp only [lUnAddCap]
    have hble : Nat.ble (fastMax (lWeakenCap sH).tiers (lUnMulCap (lUnPowCap ⟨5, 2, 1, 1, 1⟩ ed) (lWeakenCap (lUnSuccCap sH))).tiers) 3 = true := by
      rw [fastMax_eq_max]; exact Nat.ble_eq.mpr (max_le hwk.tiers hmul.tiers)
    rw [hble]; simp only [Bool.cond_true]
    dsimp only [lUnAddCapFast]
    have wk1 := hwk.eb; have wk2 := hwk.width; have wk3 := hwk.ed; have wk4 := hwk.count
    have ml1 := hmul.eb; have ml2 := hmul.width; have ml3 := hmul.ed; have ml4 := hmul.count
    dsimp only [] at wk1 wk2 wk3 wk4 ml1 ml2 ml3 ml4
    have hdiv : max (lWeakenCap sH).width (lUnMulCap (lUnPowCap ⟨5, 2, 1, 1, 1⟩ ed) (lWeakenCap (lUnSuccCap sH))).width / 4 ≤
        max (sH.width + 1) 2 / 4 := Nat.div_le_div_right (by omega)
    constructor <;> (simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq, nat_div_eq_hdiv]; omega)
  have hp1 := lPowCap_le_of_tiers3 (a := ⟨0, 2, 0, 1, 1⟩) (by decide) ed
  have hsh := lShiftCap_le sH
  have hm1 := lMulCap_le_mono hp1 hsh le_rfl hH
  have ha1 := lAddCap_le_mono hm1 (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)
  have hbnd := lAddCap_le_mono hsh ha1 hH le_rfl
  have hres := lMaxS_le_mono hbody hbnd
  have hout := lMaxS_le_mono hwk hres
  dsimp only [lUnaryExtOutCapRaw, lUnaryExtInrCap, lResizeCap]
  refine hout.trans ?_
  dsimp only [lUnaryExtOutCapFast]
  constructor <;> (simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq, nat_div_eq_hdiv]; omega)

private theorem logPolPair_unary_ext_step_raw
    (h : Pol → (BinaryTree × Pol) × Pol) (H : LogSummary → LogSummary)
    (hh : ∀ q lq, LogPolLe q lq → LogPolPairLe (h q) (H lq))
    (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    LogPolPairLe (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p)
      (lUnaryExtOutCapRaw (H (lExtArgCap ls)) ls.ed) := by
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

/-- Step theorem 2: 1-call-per-layer `LogPolPairLe` step for `Ctx.Unary.ext.xdata`. -/
theorem logPolPair_unary_ext_step
    (h : Pol → (BinaryTree × Pol) × Pol) (H : LogSummary → LogSummary)
    (hh : ∀ q lq, LogPolLe q lq → LogPolPairLe (h q) (H lq))
    (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    LogPolPairLe (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p)
      (lUnaryExtOutCap (H (lExtArgCap ls)) ls.ed) := by
  have hraw := logPolPair_unary_ext_step_raw h H hh p hp
  unfold lUnaryExtOutCap
  cases hble : Nat.ble (H (lExtArgCap ls)).tiers 3
  · simp only [Bool.cond_false]; exact hraw
  · simp only [Bool.cond_true]
    exact hraw.mono_le (lUnaryExtOutCapRaw_le_fast (Nat.ble_eq.mp hble) ls.ed)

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

/-! ## 7. Concrete-Point (`_at`) Unary Stack Step Theorems (zero higher-order WHNF duplication) -/

theorem logPolPair_unary_sub_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {ls sH : LogSummary}
    (hp : LogPolLe p ls)
    (hh : ∀ q, LogPolLe q ls → LogPolPairLe (h q) sH) :
    LogPolPairLe (QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata h p) sH :=
  hh p hp

theorem logPolPair_unary_ext_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {ls sH : LogSummary}
    (hp : LogPolLe p ls)
    (hh : ∀ q, LogPolLe q (lExtArgCap ls) → LogPolPairLe (h q) sH) :
    LogPolPairLe (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p) (lUnaryExtOutCap sH ls.ed) := by
  have hraw : LogPolPairLe (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p) (lUnaryExtOutCapRaw sH ls.ed) := by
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
      exact (logPolPair_weaken (hh _ hp.of_ext_inl)).of_le_max_left
    · dsimp only
      have ha := hh _ hp.of_ext_low
      have hb := hh _ hp.of_ext_high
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
          (lAddCap (lShiftCap sH)
            (lAddCap (lMulCap (lPowCap ⟨0, 2, 0, 1, 1⟩ ls.ed) (lShiftCap sH))
              ⟨1, 0, 0, 0, 1⟩)) :=
        ha.2.of_shift.of_add (((logPolLe_pbd_var.of_pow_log hd).of_mul hb.2.of_shift).of_add logPolLe_pbd_const2)
      exact (logPolPair_resize hbody hbnd).of_le_max_right
  unfold lUnaryExtOutCap
  cases hble : Nat.ble sH.tiers 3
  · simp only [Bool.cond_false]; exact hraw
  · simp only [Bool.cond_true]
    exact hraw.mono_le (lUnaryExtOutCapRaw_le_fast (Nat.ble_eq.mp hble) ls.ed)

theorem logPolPair_unary_cons_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {ls sH : LogSummary}
    (hp : LogPolLe p ls)
    (hh : ∀ q, LogPolLe q (lExtArgCap (lConsSelfCap ls)) → LogPolPairLe (h q) sH) :
    LogPolPairLe (QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata h p)
      (lPolyULeSelfCap ⟨3, 0, 0, 0, 1⟩ (lUnaryExtOutCap sH (lConsSelfCap ls).ed)) := by
  rw [unary_cons_eq]
  have hsub : LogPolLe (p.subst Pol.self) (lConsSelfCap ls) :=
    hp.of_subst (LogSubstLe.of_self ls.width)
  exact logPolPair_poly_le_self (logPolPair_unary_ext_at h (p.subst Pol.self) hsub hh) logCtxLe_cons_le_ext

theorem logPolPair_unary_polyU_le_at
    (h : Pol → (BinaryTree × Pol) × Pol) (c : (BinaryTree × Pol) × (ℕ → Pol × Pol))
    (p : Pol) {ls sH sc1 sc2 : LogSummary}
    (hp : LogPolLe p ls) (hc1 : LogPolLe c.1.2 sc1) (hc2 : LogSubstLe c.2 sH.width sc2)
    (hh : ∀ q, LogPolLe q ls → LogPolPairLe (h q) sH) :
    LogPolPairLe (QL.Named.Library.Poly.QL.PolyU.le.xdata (h p) c)
      (lPolyULeOutCap sc1 sc2 sH) :=
  logPolPair_polyU_le (hh p hp) hc1 hc2

/-! ## 8. Split `LogPolPair2Le` Combinators & Unary Step Theorems (Zero `.1.2 → .2` Pollution!) -/

theorem LogPolPair2Le.mono_le {x : (BinaryTree × Pol) × Pol} {a1 a2 b1 b2 : LogSummary}
    (h : LogPolPair2Le x a1 a2) (h1 : a1.Le b1) (h2 : a2.Le b2) : LogPolPair2Le x b1 b2 :=
  ⟨h.p12.mono_le h1, h.p2.mono_le h2⟩

theorem logPolPair2_un_pow_xcore_le (c : ℕ) {ed : ℕ} (hc : c ≤ 2 ^ ed) :
    LogPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata c)
      (lUnPowXCoreCap ed) (lUnPowXCore2Cap ed) :=
  ⟨(logPolPair_un_pow_xcore_le c hc).p12, logPol2_un_pow_xcore_le c hc⟩

def lUnPow2Cap (sA2 : LogSummary) (ed : ℕ) : LogSummary :=
  lSubstCap (lUnPowXCore2Cap ed) (lConsCap sA2 ⟨0, 0, 0, 0, 1⟩)

private theorem logPol2_poly_le {a : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {sA2 sc2 : LogSummary}
    (ha : LogPolLe a.2 sA2) (hc2 : LogSubstLe c.2 sA2.width sc2) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.le.xdata a c).2 (lSubstCap sA2 sc2) :=
  ha.of_subst hc2

theorem logPolPair2_un_pow {a : (BinaryTree × Pol) × Pol} {sA1 sA2 : LogSummary}
    (ha : LogPolPair2Le a sA1 sA2) {c ed : ℕ} (hc : c ≤ 2 ^ ed) :
    LogPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_pow.xdata a c)
      (lUnPowCap (LogSummary.max sA1 sA2) ed) (lUnPow2Cap sA2 ed) := by
  refine ⟨(logPolPair_un_pow ha.toPairLe hc).p12, ?_⟩
  dsimp only [lUnPow2Cap]
  have hsub : LogSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata a).2 (lUnPowXCore2Cap ed).width
      (lConsCap sA2 ⟨0, 0, 0, 0, 1⟩) :=
    LogSubstLe.of_cons ha.p2 (LogSubstLe.of_const _ logPolLe_one_1 logPolLe_one_1)
  exact logPol2_poly_le (logPol2_un_pow_xcore_le c hc) hsub

theorem logPolPair2_un_succ {a : (BinaryTree × Pol) × Pol} {sA1 sA2 : LogSummary}
    (ha : LogPolPair2Le a sA1 sA2) :
    LogPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_succ.xdata a)
      (lUnSuccCap (LogSummary.max sA1 sA2)) (lAddCap ⟨0, 0, 0, 0, 1⟩ sA2) :=
  ⟨(logPolPair_un_succ ha.toPairLe).p12, logPolLe_pbd_const1.of_add ha.p2⟩

theorem logPolPair2_un_add {a b : (BinaryTree × Pol) × Pol} {sA1 sA2 sB1 sB2 : LogSummary}
    (ha : LogPolPair2Le a sA1 sA2) (hb : LogPolPair2Le b sB1 sB2) :
    LogPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_add.xdata a b)
      (lUnAddCap (LogSummary.max sA1 sA2) (LogSummary.max sB1 sB2)) (lAddCap sA2 sB2) :=
  ⟨(logPolPair_un_add ha.toPairLe hb.toPairLe).p12, ha.p2.of_add hb.p2⟩

def lUnMul2Cap (sA2 sB2 : LogSummary) : LogSummary :=
  lSubstCap ⟨0, 3, 1, 1, 1⟩ (lConsCap sB2 (lConsCap sA2 ⟨0, 0, 0, 0, 1⟩))

theorem logPolPair2_un_mul {a b : (BinaryTree × Pol) × Pol} {sA1 sA2 sB1 sB2 : LogSummary}
    (ha : LogPolPair2Le a sA1 sA2) (hb : LogPolPair2Le b sB1 sB2) :
    LogPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_mul.xdata a b)
      (lUnMulCap (LogSummary.max sA1 sA2) (LogSummary.max sB1 sB2)) (lUnMul2Cap sA2 sB2) := by
  refine ⟨(logPolPair_un_mul ha.toPairLe hb.toPairLe).p12, ?_⟩
  dsimp only [lUnMul2Cap]
  have h2 : LogPolLe QL.Named.Library.Poly.QL.Poly.un_mul.xcore.xdata.2 ⟨0, 3, 1, 1, 1⟩ :=
    LogPolLe.of_check (by decide +kernel)
  exact h2.of_subst
    (LogSubstLe.of_cons hb.p2
      (LogSubstLe.of_cons ha.p2
        (LogSubstLe.of_const _ logPolLe_one_1 logPolLe_one_1)))

private def lUnaryExt2CapRaw (sH2 : LogSummary) (ed : ℕ) : LogSummary :=
  LogSummary.max (lShiftCap sH2)
    (lAddCap (lShiftCap sH2)
      (lAddCap (lMulCap (lPowCap ⟨0, 2, 0, 1, 1⟩ ed) (lShiftCap sH2)) ⟨1, 0, 0, 0, 1⟩))

def lUnaryExt2CapFast (sH2 : LogSummary) (ed : ℕ) : LogSummary :=
  ⟨Nat.add (fastMax sH2.eb ed) 46,
   fastMax (Nat.add sH2.width 1) 2,
   Nat.add (fastMax sH2.ed ed) 1,
   fastMax sH2.count 256,
   3⟩

/-- Tight `.2` cap for `Ctx.Unary.ext.xdata h p`: grows `ed` additively by `+ 1` (`max sH2.ed ed + 1`),
completely eliminating the `4 * ed` amplification across `Ctx.Unary.ext` stacks! -/
def lUnaryExt2Cap (sH2 : LogSummary) (ed : ℕ) : LogSummary :=
  cond (Nat.ble sH2.tiers 3)
    (lUnaryExt2CapFast sH2 ed)
    (lUnaryExt2CapRaw sH2 ed)

private theorem lUnaryExt2CapRaw_le_fast {sH2 : LogSummary} (hH : sH2.tiers ≤ 3) (ed : ℕ) :
    (lUnaryExt2CapRaw sH2 ed).Le (lUnaryExt2CapFast sH2 ed) := by
  have hp1 := lPowCap_le_of_tiers3 (a := ⟨0, 2, 0, 1, 1⟩) (by decide) ed
  have hsh := lShiftCap_le sH2
  have hm1 := lMulCap_le_mono hp1 hsh le_rfl hH
  have ha1 := lAddCap_le_mono hm1 (LogSummary.Le.refl ⟨1, 0, 0, 0, 1⟩) le_rfl (by decide)
  have hbnd := lAddCap_le_mono hsh ha1 hH le_rfl
  have hout := lMaxS_le_mono hsh hbnd
  dsimp only [lUnaryExt2CapRaw]
  refine hout.trans ?_
  dsimp only [lUnaryExt2CapFast]
  constructor <;> (simp only [fastMax_eq_max, Nat.add_eq]; omega)

theorem logPolPair2_unary_sub_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {ls sH1 sH2 : LogSummary}
    (hp : LogPolLe p ls)
    (hh : ∀ q, LogPolLe q ls → LogPolPair2Le (h q) sH1 sH2) :
    LogPolPair2Le (QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata h p) sH1 sH2 :=
  hh p hp

theorem logPolPair2_unary_ext_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {ls sH1 sH2 : LogSummary}
    (hp : LogPolLe p ls)
    (hh : ∀ q, LogPolLe q (lExtArgCap ls) → LogPolPair2Le (h q) sH1 sH2) :
    LogPolPair2Le (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p)
      (lUnaryExtOutCap (LogSummary.max sH1 sH2) ls.ed) (lUnaryExt2Cap sH2 ls.ed) := by
  refine ⟨(logPolPair_unary_ext_at h p hp (fun q hq => (hh q hq).toPairLe)).p12, ?_⟩
  have hraw : LogPolLe (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p).2
      (lUnaryExt2CapRaw sH2 ls.ed) := by
    change LogPolLe (PSum.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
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
      (if unread : (p.top fun x => (x.headD 0).deg) = 0 then PSum.inl unread else PSum.inr unread)).2 _
    split
    · dsimp only
      exact ((hh _ hp.of_ext_inl).p2.of_shift).of_le_max_left
    · dsimp only
      have ha := (hh _ hp.of_ext_low).p2
      have hb := (hh _ hp.of_ext_high).p2
      have hd : p.top (fun x => (x.headD 0).deg) ≤ 2 ^ ls.ed := hp.top_headD_deg_le_pow
      exact (ha.of_shift.of_add (((logPolLe_pbd_var.of_pow_log hd).of_mul hb.of_shift).of_add logPolLe_pbd_const2)).of_le_max_right
  unfold lUnaryExt2Cap
  cases hble : Nat.ble sH2.tiers 3
  · simp only [Bool.cond_false]; exact hraw
  · simp only [Bool.cond_true]
    exact hraw.mono_le (lUnaryExt2CapRaw_le_fast (Nat.ble_eq.mp hble) ls.ed)

def lUnaryCons2Cap (sH2 : LogSummary) (ls : LogSummary) : LogSummary :=
  let sSub := lConsSelfCap ls
  let sExt2 := lUnaryExt2Cap sH2 sSub.ed
  lSubstCap sExt2 ⟨0, sExt2.width + 1, 0, 1, 1⟩

private theorem poly_le_2_eq (a : (BinaryTree × Pol) × Pol)
    (c : (BinaryTree × Pol) × (ℕ → Pol × Pol)) :
    (QL.Named.Library.Poly.QL.Poly.le.xdata a c).2 = a.2.subst c.2 := rfl

theorem logPolPair2_unary_cons_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {ls sH1 sH2 : LogSummary}
    (hp : LogPolLe p ls)
    (hh : ∀ q, LogPolLe q (lExtArgCap (lConsSelfCap ls)) → LogPolPair2Le (h q) sH1 sH2) :
    LogPolPair2Le (QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata h p)
      (lPolyULeSelfCap ⟨3, 0, 0, 0, 1⟩ (lUnaryExtOutCap (LogSummary.max sH1 sH2) (lConsSelfCap ls).ed))
      (lUnaryCons2Cap sH2 ls) := by
  rw [unary_cons_eq]
  have hsub : LogPolLe (p.subst Pol.self) (lConsSelfCap ls) :=
    hp.of_subst (LogSubstLe.of_self ls.width)
  have hext := logPolPair2_unary_ext_at h (p.subst Pol.self) hsub hh
  refine ⟨(logPolPair_poly_le_self (logPolPair_unary_ext_at h (p.subst Pol.self) hsub
      (fun q hq => (hh q hq).toPairLe)) logCtxLe_cons_le_ext).p12, ?_⟩
  rw [poly_le_2_eq]
  dsimp only [lUnaryCons2Cap]
  exact hext.p2.of_subst (logCtxLe_cons_le_ext.2 _)

theorem logPolPair2_unary_polyU_le_at
    (h : Pol → (BinaryTree × Pol) × Pol) (c : (BinaryTree × Pol) × (ℕ → Pol × Pol))
    (p : Pol) {ls sH1 sH2 sc1 sc2 : LogSummary}
    (hp : LogPolLe p ls) (hc1 : LogPolLe c.1.2 sc1)
    (hc2 : LogSubstLe c.2 (LogSummary.max sH1 sH2).width sc2)
    (hh : ∀ q, LogPolLe q ls → LogPolPair2Le (h q) sH1 sH2) :
    LogPolPair2Le (QL.Named.Library.Poly.QL.PolyU.le.xdata (h p) c)
      (lPolyULeOutCap sc1 sc2 (LogSummary.max sH1 sH2))
      (lSubstCap sH2 sc2) := by
  have hhp := hh p hp
  have hc2' : LogSubstLe c.2 sH2.width sc2 := fun j hj =>
    hc2 j (lt_of_lt_of_le hj (le_fastMax_right _ _))
  exact ⟨(logPolPair_polyU_le hhp.toPairLe hc1 hc2).p12, hhp.p2.of_subst hc2'⟩

end QL.MLKEMn256
