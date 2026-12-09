/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.VecLogTight
import QL.MLKEMn256.SmallJ.PolExtStep
import QL.MLKEMn256.SmallJ.PolUnaryBases

/-!
# Compositional Per-Variable Rules for `PBd.*`, `Ctx.Bounds.*`, `Poly.*`, and `Ctx.Unary.*`

Builds on `VecLogTight.lean` to provide:
1. Exact `decide +kernel` `VecLogPolPair2Le` bounds for all closed `xcore` combinators
   (`nat_succ`, `nat_mul`, `nat_sub`, `nat_pow`, `of_bd`, `toPoly`, `un_mul`, `list_append`, `unaryExtHx`).
2. Split `VecLogPolPair2Le` compositional rules for `un_const`, `un_pow`, `un_add`, `un_mul`,
   `un_succ`, `of_bd`, `toPoly`, `nat_mul/pow/sub/succ`, `pol_val.xcore`, `Ctx.Unary.of_sz`,
   `unary_dgsPars`, `Ctx.Unary.sub`, `Ctx.Unary.ext`, `Ctx.Unary.cons`, `PolyU.le`, `Three.binary`.
3. All 1-line `PBd.*` and `Ctx.Bounds.*` transfer wrappers on `VecLogPolLe` / `VecSubstLe`.
4. Exact head-degree `treeDepth` rules for `Ctx.Unary.ext` / `Ctx.Unary.cons` / `of_sz` / `pol_val`.
-/

namespace QL.MLKEMn256

open QL QL.Power QL.Monomial

/-! ## 1. Closed `xcore` Exact Bounds (`decide +kernel`) -/

def vConst1 : VecLogSummary := ⟨0, 0, [], [], 0, 1⟩
def vConst2 : VecLogSummary := ⟨1, 0, [], [], 0, 1⟩
def vConst3 : VecLogSummary := ⟨1, 0, [], [], 0, 1⟩
def vPbdConst1 : VecLogSummary := ⟨4, 0, [], [], 0, 1⟩

private theorem vpol_const1 : VecLogPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata 1) vConst1 :=
  VecLogPolLe.of_check (by decide +kernel)

private theorem vpol_const2 : VecLogPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata 2) vConst2 :=
  VecLogPolLe.of_check (by decide +kernel)

private theorem vpol_const3 : VecLogPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata 3) vConst3 :=
  VecLogPolLe.of_check (by decide +kernel)

private theorem vpol_cons_le_ext_12 :
    VecLogPolLe QL.Named.Library.Poly.QL.Ctx.cons_le_ext.xdata.1.2 ⟨2, 0, [], [], 0, 1⟩ :=
  VecLogPolLe.of_check (by decide +kernel)

private theorem vpol_list_append_xcore_12 :
    VecLogPolLe QL.Named.Library.Poly.QL.Poly.list_append.xcore.xdata.1.2
      ⟨4, 3, [none, some 0], [], 1, 1⟩ :=
  VecLogPolLe.of_check (by decide +kernel)

private theorem lpol_un_mul_xcore_12 :
    LogPolLe QL.Named.Library.Poly.QL.Poly.un_mul.xcore.xdata.1.2
      ⟨105, 3, 70, 256, 3⟩ := by
  prove_closed_log_pol

private theorem vpol_un_mul_xcore_2 :
    VecLogPolLe QL.Named.Library.Poly.QL.Poly.un_mul.xcore.xdata.2
      ⟨0, 3, [some 0, some 0], [], 1, 1⟩ :=
  VecLogPolLe.of_check (by decide +kernel)

private theorem vpol_nat_succ_xcore_12 :
    VecLogPolLe QL.Named.Library.Poly.QL.Poly.nat_succ.xcore.xdata.1.2
      ⟨4, 2, [some 0], [], 1, 1⟩ :=
  VecLogPolLe.of_check (by decide +kernel)

private theorem vpol_nat_succ_xcore_2 :
    VecLogPolLe QL.Named.Library.Poly.QL.Poly.nat_succ.xcore.xdata.2
      ⟨1, 2, [some 0], [], 1, 1⟩ :=
  VecLogPolLe.of_check (by decide +kernel)

private theorem vpol_nat_mul_xcore_12 :
    VecLogPolLe QL.Named.Library.Poly.QL.Poly.nat_mul.xcore.xdata.1.2
      ⟨5, 3, [some 0, some 0], [], 1, 1⟩ :=
  VecLogPolLe.of_check (by decide +kernel)

private theorem vpol_nat_mul_xcore_2 :
    VecLogPolLe QL.Named.Library.Poly.QL.Poly.nat_mul.xcore.xdata.2
      ⟨1, 3, [some 0, some 0], [], 2, 1⟩ :=
  VecLogPolLe.of_check (by decide +kernel)

private theorem vpol_nat_sub_xcore_12 :
    VecLogPolLe QL.Named.Library.Poly.QL.Poly.nat_sub.xcore.xdata.1.2
      ⟨4, 3, [some 0, some 0], [], 2, 1⟩ :=
  VecLogPolLe.of_check (by decide +kernel)

private theorem vpol_nat_sub_xcore_2 :
    VecLogPolLe QL.Named.Library.Poly.QL.Poly.nat_sub.xcore.xdata.2
      ⟨2, 3, [none, some 0], [], 1, 1⟩ :=
  VecLogPolLe.of_check (by decide +kernel)

private theorem vpol_nat_pow_xcore_12 :
    VecLogPolLe QL.Named.Library.Poly.QL.Poly.nat_pow.xcore.xdata.1.2
      ⟨5, 3, [some 1, some 1], [], 1, 1⟩ :=
  VecLogPolLe.of_check (by decide +kernel)

private theorem vpol_nat_pow_xcore_2 :
    VecLogPolLe QL.Named.Library.Poly.QL.Poly.nat_pow.xcore.xdata.2
      ⟨2, 3, [some 0, some 0], [], 1, 1⟩ :=
  VecLogPolLe.of_check (by decide +kernel)

private theorem lpol_of_bd_xcore_12 :
    LogPolLe QL.Named.Library.Poly.QL.PolyU.of_bd.xcore.xdata.1.2
      ⟨160, 16, 90, 256, 3⟩ := by
  prove_closed_log_pol

private theorem vpol_of_bd_xcore_2 :
    VecLogPolLe QL.Named.Library.Poly.QL.PolyU.of_bd.xcore.xdata.2
      ⟨1, 3, [none, some 0], [], 1, 1⟩ :=
  VecLogPolLe.of_check (by decide +kernel)

private theorem vpol_polyU_count_xcore_12 :
    VecLogPolLe polyU_count_xcore_xdata.1.2
      ⟨4, 2, [some 1], [], 1, 1⟩ :=
  VecLogPolLe.of_check (by decide +kernel)

private theorem vpol_poly_const1_2 :
    VecLogPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata 1).2 vConst3 :=
  VecLogPolLe.of_check (by decide +kernel)

private def vUnaryExtHx : (BinaryTree × Pol) × Pol :=
  QL.Named.Library.Poly.QL.Poly.resize.xdata
    (QL.Named.Library.Poly.QL.Poly.un_succ.xdata
      (QL.Named.Library.Poly.QL.Poly.un_leafCount.xdata
        QL.Named.Library.Poly.QL.Poly.var.xdata))
    (QL.Named.Library.Poly.QL.PBd.add.xdata
      QL.Named.Library.Poly.QL.PBd.var.xdata
      (QL.Named.Library.Poly.QL.PBd.const.xdata 2))

private theorem vpol_unaryExtHx :
    VecLogPolPair2Le vUnaryExtHx
      ⟨5, 2, [some 0], [], 1, 1⟩ ⟨1, 2, [some 0], [], 1, 1⟩ :=
  ⟨VecLogPolLe.of_check (by decide +kernel), VecLogPolLe.of_check (by decide +kernel)⟩

/-! ## 2. Basic Context / `Poly.le` / `PBd.*` / `Ctx.Bounds.*` Wrappers -/

def vGive12Cap (sf sa : VecLogSummary) : VecLogSummary :=
  vAddCap (vAddCap sf sa) vConst3

def vPolyLe12Cap (sx12 sc12 : VecLogSummary) (entries : List (VecLogSummary × VecLogSummary)) : VecLogSummary :=
  vAddCap (vAddCap sc12 (vSubstCap sx12 entries)) vConst1

private theorem vpol_bare_12 :
    VecLogPolLe QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata.1.2 vConst1 := vpol_const1

private theorem vsubst_bare (w : ℕ) :
    VecSubstLe QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata.2 (List.replicate w (vOneUnit, vOneUnit)) :=
  VecSubstLe.of_const w VecLogPolLe.of_one_1_nil VecLogPolLe.of_one_1_nil

private theorem vpol_give_12 {f : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {a : (BinaryTree × Pol) × Pol}
    {sf sa : VecLogSummary} (hf : VecLogPolLe f.1.2 sf) (ha : VecLogPolLe a.1.2 sa) :
    VecLogPolLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata f a).1.2 (vGive12Cap sf sa) :=
  (hf.of_add ha).of_add vpol_const3

private theorem vpol_poly_le_12 {x : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {sx sc1 : VecLogSummary}
    {entries : List (VecLogSummary × VecLogSummary)}
    (hx : VecLogPolLe x.1.2 sx) (hc1 : VecLogPolLe c.1.2 sc1)
    (hc2 : VecSubstLe c.2 entries) (hw : sx.width ≤ entries.length) :
    VecLogPolLe (QL.Named.Library.Poly.QL.Poly.le.xdata x c).1.2 (vPolyLe12Cap sx sc1 entries) :=
  (hc1.of_add (hx.of_subst hc2 hw)).of_add vpol_const1

private theorem vpol_poly_le_2 {x : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {sx : VecLogSummary}
    {entries : List (VecLogSummary × VecLogSummary)}
    (hx : VecLogPolLe x.2 sx) (hc2 : VecSubstLe c.2 entries) (hw : sx.width ≤ entries.length) :
    VecLogPolLe (QL.Named.Library.Poly.QL.Poly.le.xdata x c).2 (vSubstCap sx entries) :=
  hx.of_subst hc2 hw

/-! ### `PBd.*` Wrappers on `VecLogPolLe` -/

theorem VecLogPolLe.of_one_above_log {n e en ee : ℕ} (hn : n ≤ 2 ^ en) (he : e ≤ 2 ^ ee) :
    VecLogPolLe (Pol.one (Factor.above n e) []) ⟨Nat.add (fastMax (fastSize (Nat.add en 3)) ee) 1, 0, [], [], 0, 1⟩ :=
  VecLogPolLe.of_one_const (factor_above_lead_lt n e)
    (factor_bits_above_log_to hn he (Nat.ble_eq.mpr (le_refl _)))

theorem VecLogPolLe.of_one_mk0_log {e ee : ℕ} (he : e ≤ 2 ^ ee) :
    VecLogPolLe (Pol.one (Factor.mk 0 e) []) ⟨ee, 0, [], [], 0, 1⟩ :=
  VecLogPolLe.of_one_const (by show 0 < 2 ^ 16; omega) (by simpa [Factor.bits] using he)

private theorem optPowLe_of_check' {p : Power} {o : Option ℕ} (h : optPowCheck p o = true) :
    optPowLe p o := by
  cases o with
  | none => exact of_decide_eq_true (p := p = 0) h
  | some d => exact of_decide_eq_true (p := p.deg ≤ 2 ^ d) h

private theorem vecMonoShape_of_check' : ∀ {a : Monomial} {ds ts : List (Option ℕ)},
    vecMonoShapeCheck a ds ts = true → VecMonoShape a ds ts
  | [], _, _, _ => trivial
  | [p], _, _, h => optPowLe_of_check' h
  | p :: q :: r, _, _, h => by
    simp only [vecMonoShapeCheck, Bool.and_eq_true] at h
    exact ⟨optPowLe_of_check' h.1, vecMonoShape_of_check' h.2⟩

theorem VecLogPolLe.of_one_vec_general {c : Factor} {A : List Monomial} {eb w m : ℕ}
    {degs tails : List (Option ℕ)}
    (hlead : c.lead < 2 ^ 16) (hbits : c.bits ≤ 2 ^ eb) (hlen : A.length ≤ m)
    (hA : (A.all fun a => decide (a.length ≤ w) && vecMonoShapeCheck a degs tails) = true) :
    VecLogPolLe (Pol.one c A) ⟨eb, w, degs, tails, m, 1⟩ := by
  refine VecLogPolLe.of_one hlead hbits hlen fun a ha => ?_
  have h1 := List.all_eq_true.mp hA a ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1, vecMonoShape_of_check' h1.2⟩

theorem VecLogPolLe.of_pbd_add {p1 p2 : Pol} {s1 s2 : VecLogSummary}
    (h1 : VecLogPolLe p1 s1) (h2 : VecLogPolLe p2 s2) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.add.xdata p1 p2) (vAddCap s1 s2) := h1.of_add h2

theorem VecLogPolLe.of_pbd_max {p1 p2 : Pol} {s1 s2 : VecLogSummary}
    (h1 : VecLogPolLe p1 s1) (h2 : VecLogPolLe p2 s2) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.max.xdata p1 p2) (vMaxCap s1 s2) := h1.of_max h2

theorem VecLogPolLe.of_pbd_min {p1 p2 : Pol} {s1 s2 : VecLogSummary}
    (h1 : VecLogPolLe p1 s1) (h2 : VecLogPolLe p2 s2) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.min.xdata p1 p2) (VecLogSummary.max s1 s2) := h1.of_min h2

def vPbdMulCap (s1 s2 : VecLogSummary) : VecLogSummary :=
  VecLogSummary.max s1 (VecLogSummary.max s2 (vMulCap s1 s2))

theorem VecLogPolLe.of_pbd_mul {p1 p2 : Pol} {s1 s2 : VecLogSummary}
    (h1 : VecLogPolLe p1 s1) (h2 : VecLogPolLe p2 s2) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.mul.xdata p1 p2) (vPbdMulCap s1 s2) :=
  VecLogPolLe.of_ite h1 (VecLogPolLe.of_ite h2 (h1.of_mul h2))

theorem VecLogPolLe.of_pbd_succ_mul {p1 p2 : Pol} {s1 s2 : VecLogSummary}
    (h1 : VecLogPolLe p1 s1) (h2 : VecLogPolLe p2 s2) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.succ_mul.xdata p1 p2) (vMulCap s1 s2) := h1.of_mul h2

theorem VecLogPolLe.of_pbd_along {p : Pol} {σ : ℕ → Pol × Pol} {s1 : VecLogSummary}
    {entries : List (VecLogSummary × VecLogSummary)}
    (h1 : VecLogPolLe p s1) (h2 : VecSubstLe σ entries) (hw : s1.width ≤ entries.length) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.along.xdata p σ) (vSubstCap s1 entries) :=
  h1.of_subst h2 hw

theorem VecLogPolLe.of_pbd_le {p : Pol} {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {s1 : VecLogSummary}
    {entries : List (VecLogSummary × VecLogSummary)}
    (h1 : VecLogPolLe p s1) (h2 : VecSubstLe c.2 entries) (hw : s1.width ≤ entries.length) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.le.xdata p c) (vSubstCap s1 entries) :=
  h1.of_subst h2 hw

theorem VecLogPolLe.of_pbd_of_bounds {p : Pol} {σ : ℕ → Pol × Pol} {s1 : VecLogSummary}
    {entries : List (VecLogSummary × VecLogSummary)}
    (h1 : VecLogPolLe p s1) (h2 : VecSubstLe σ entries) (hw : s1.width ≤ entries.length) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.of_bounds.xdata p σ) (vSubstCap s1 entries) :=
  h1.of_subst h2 hw

theorem VecLogPolLe.of_pbd_older {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.older.xdata p) (vShiftCap s) := h.of_shift

theorem VecLogPolLe.of_pbd_succ_pow {p : Pol} {s : VecLogSummary} {k ek : ℕ}
    (h : VecLogPolLe p s) (hk : k ≤ 2 ^ ek) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.succ_pow.xdata p k) (vPowerCap s ek) := h.of_pow_log hk

theorem VecLogPolLe.of_pbd_lg {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.lg.xdata p) (vLgCap s) := h.of_lg

theorem VecLogPolLe.of_pbd_const {c ec : ℕ} (hc : c ≤ 2 ^ ec) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata c)
      ⟨Nat.add (fastSize (Nat.add ec 4)) 1, 0, [], [], 0, 1⟩ := by
  have h := VecLogPolLe.of_one_above_log (nat_succ_le_pow hc) nat_le_pow_zero
  exact h.mono_le ⟨by
    change Nat.add (fastMax (fastSize (Nat.add (ec + 1) 3)) 0) 1 ≤ Nat.add (fastSize (Nat.add ec 4)) 1
    simp only [fastMax_eq_max, Nat.add_eq, Nat.max_zero]
    have : ec + 1 + 3 = ec + 4 := by omega
    rw [this],
    le_refl _, listOptLe_refl _, listOptLe_refl _, le_refl _, le_refl _⟩

theorem VecLogPolLe.of_pbd_two_pow {k ek : ℕ} (hk : k ≤ 2 ^ ek) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.two_pow.xdata k) ⟨ek, 0, [], [], 0, 1⟩ :=
  VecLogPolLe.of_one_mk0_log hk

def vSzSummary : VecLogSummary := ⟨0, 1, [], [some 0], 1, 1⟩

theorem VecLogPolLe.of_pbd_sz :
    VecLogPolLe QL.Named.Library.Poly.QL.PBd.sz.xdata vSzSummary :=
  VecLogPolLe.of_check (by decide +kernel)

theorem VecLogPolLe.of_pbd_part (j : ℕ) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.part.xdata j) (vSelf1Summary j) :=
  VecLogPolLe.of_self_fst j

def vPbdOfOverCap (s1 s2 : VecLogSummary) : VecLogSummary :=
  vSubstConsSelfCap s1 s2

theorem VecLogPolLe.of_pbd_of_over {p q : Pol} {s1 s2 : VecLogSummary}
    (h1 : VecLogPolLe p s1) (h2 : VecLogPolLe q s2) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.of_over.xdata p q) (vPbdOfOverCap s1 s2) :=
  h1.of_subst_cons_self h2

theorem VecLogPolLe.of_pbd_of_ext {p q : Pol} {s1 s2 : VecLogSummary}
    (h1 : VecLogPolLe p s1) (h2 : VecLogPolLe q s2) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.of_ext.xdata p q) (vPbdOfOverCap s1 s2) :=
  VecLogPolLe.of_pbd_of_over h1 h2

theorem VecLogPolLe.of_pbd_of_ext_fun {p q : Pol} {s1 s2 : VecLogSummary}
    (h1 : VecLogPolLe p s1) (h2 : VecLogPolLe q s2) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.of_ext_fun.xdata p q) (vPbdOfOverCap s1 s2) :=
  VecLogPolLe.of_pbd_of_over h1 h2

def vPbdSumMemCap (s1 s2 : VecLogSummary) : VecLogSummary :=
  let sh := vSumHeadCap s1
  vAddCap (vPbdOfOverCap sh (vAddCap s2 s2)) vConst1

theorem VecLogPolLe.of_pbd_sum_mem {p q : Pol} {s1 s2 : VecLogSummary}
    (h1 : VecLogPolLe p s1) (h2 : VecLogPolLe q s2) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.sum_mem.xdata p q) (vPbdSumMemCap s1 s2) :=
  (VecLogPolLe.of_pbd_of_over h1.of_sumHead (h2.of_add h2)).of_add vpol_const1

def vPbdPolValCap (s0 s1 s2 s3 : VecLogSummary) : VecLogSummary :=
  let s12 := vAddCap s1 s2
  let s02 := vAddCap s0 s12
  let es := (s0, s02) :: (s1, s12) :: List.replicate s3.width (s2, s2)
  vAddCap (vSubstCap s3 es) vConst1

theorem VecLogPolLe.of_pbd_pol_val {p0 p1 p2 p3 : Pol} {s0 s1 s2 s3 : VecLogSummary}
    (h0 : VecLogPolLe p0 s0) (h1 : VecLogPolLe p1 s1) (h2 : VecLogPolLe p2 s2) (h3 : VecLogPolLe p3 s3) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.pol_val.xdata p0 p1 p2 p3) (vPbdPolValCap s0 s1 s2 s3) := by
  have hc : VecSubstLe (fun _ => (p2, p2)) ((s2, s2) :: List.replicate s3.width (s2, s2)) :=
    VecSubstLe.of_const (s3.width + 1) h2 h2
  have h1c := VecSubstLe.of_cons h1 hc
  have h0c := VecSubstLe.of_cons h0 h1c
  have hsub : VecSubstLe (Pol.cons p0 (Pol.cons p1 (fun _ => (p2, p2))))
      ((s0, vAddCap s0 (vAddCap s1 s2)) :: (s1, vAddCap s1 s2) :: List.replicate s3.width (s2, s2)) :=
    ⟨h0c.1, h1c.1, VecSubstLe.of_const s3.width h2 h2⟩
  exact (h3.of_subst hsub (by simp; omega)).of_add vpol_const1

theorem VecLogPolLe.of_pbd_of_fiber {p q : Pol} {s1 s2 : VecLogSummary}
    (h1 : VecLogPolLe p s1) (h2 : VecLogPolLe q s2) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.of_fiber.xdata p q)
      (vSubstCap s1 (List.replicate s1.width (s2, s2))) :=
  h1.of_subst (VecSubstLe.of_const s1.width h2 h2) (by simp)

theorem VecLogPolLe.of_pbd_via {p q : Pol} {s1 s2 : VecLogSummary}
    (h1 : VecLogPolLe p s1) (h2 : VecLogPolLe q s2) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.via.xdata p q)
      (vSubstCap s1 (List.replicate s1.width (s2, s2))) :=
  h1.of_subst (VecSubstLe.of_const s1.width h2 h2) (by simp)

theorem VecLogPolLe.of_pbd_cases {p1 p2 : Pol} {s1 s2 : VecLogSummary}
    (h1 : VecLogPolLe p1 s1) (h2 : VecLogPolLe p2 s2) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.cases.xdata p1 p2) (vMaxCap s1 s2) := h1.of_max h2

theorem VecLogPolLe.of_pbd_cond {p1 p2 : Pol} {s1 s2 : VecLogSummary}
    (h1 : VecLogPolLe p1 s1) (h2 : VecLogPolLe p2 s2) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.cond.xdata p1 p2) (vMaxCap s1 s2) := h1.of_max h2

theorem VecLogPolLe.of_pbd_better {p1 p2 : Pol} {s1 s2 : VecLogSummary}
    (h1 : VecLogPolLe p1 s1) (h2 : VecLogPolLe p2 s2) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.better.xdata p1 p2) (VecLogSummary.max s1 s2) := h1.of_min h2

theorem VecLogPolLe.of_pbd_give {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.give.xdata p) (vShiftCap s) := h.of_shift
theorem VecLogPolLe.of_pbd_weaken {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.weaken.xdata p) (vShiftCap s) := h.of_shift
theorem VecLogPolLe.of_pbd_allow {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.allow.xdata p) (vShiftCap s) := h.of_shift
theorem VecLogPolLe.of_pbd_clog_two {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.clog_two.xdata p) (vLgCap s) := h.of_lg
theorem VecLogPolLe.of_pbd_leafCount_un {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.leafCount_un.xdata p) (vAddCap s vConst1) := h.of_add vpol_const1
theorem VecLogPolLe.of_pbd_bitSize {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.bitSize.xdata p) (vPbdMulCap vConst2 s) :=
  VecLogPolLe.of_pbd_mul vpol_const2 h
theorem VecLogPolLe.of_pbd_pow {p : Pol} {s : VecLogSummary} {k ek : ℕ}
    (h : VecLogPolLe p s) (hk : k ≤ 2 ^ ek) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.pow.xdata p k) (vMaxCap (vPowerCap s ek) ⟨1, 0, [], [], 0, 1⟩) :=
  (h.of_pow_log hk).of_max (VecLogPolLe.of_pbd_two_pow (ek := 1) (by decide))

theorem VecLogPolLe.of_pbd_newest : VecLogPolLe QL.Named.Library.Poly.QL.PBd.newest.xdata (vSelf1Summary 0) :=
  VecLogPolLe.of_self_fst 0
theorem VecLogPolLe.of_pbd_var : VecLogPolLe QL.Named.Library.Poly.QL.PBd.var.xdata (vSelf1Summary 0) :=
  VecLogPolLe.of_self_fst 0
theorem VecLogPolLe.of_pbd_allowed : VecLogPolLe QL.Named.Library.Poly.QL.PBd.allowed.xdata (vSelf1Summary 0) :=
  VecLogPolLe.of_self_fst 0
theorem VecLogPolLe.of_pbd_one_of_two : VecLogPolLe QL.Named.Library.Poly.QL.PBd.one_of_two.xdata (vSelf1Summary 0) :=
  VecLogPolLe.of_self_fst 0
theorem VecLogPolLe.of_pbd_two_of_two :
    VecLogPolLe QL.Named.Library.Poly.QL.PBd.two_of_two.xdata (vShiftCap vSzSummary) :=
  VecLogPolLe.of_pbd_sz.of_shift

theorem VecLogPolLe.of_pbd_id_div {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.div.xdata p) s := h
theorem VecLogPolLe.of_pbd_id_fin_val {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.fin_val.xdata p) s := h
theorem VecLogPolLe.of_pbd_id_min_left {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.min_left.xdata p) s := h
theorem VecLogPolLe.of_pbd_id_min_right {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.min_right.xdata p) s := h
theorem VecLogPolLe.of_pbd_id_of_le {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.of_le.xdata p) s := h
theorem VecLogPolLe.of_pbd_id_of_lt {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.of_lt.xdata p) s := h
theorem VecLogPolLe.of_pbd_id_of_pull {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.of_pull.xdata p) s := h
theorem VecLogPolLe.of_pbd_id_of_sub {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.of_sub.xdata p) s := h
theorem VecLogPolLe.of_pbd_id_pull {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.pull.xdata p) s := h
theorem VecLogPolLe.of_pbd_id_sub {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.sub.xdata p) s := h
theorem VecLogPolLe.of_pbd_id_val {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.val.xdata p) s := h
theorem VecLogPolLe.of_pbd_id_weakenSub {p : Pol} {s : VecLogSummary} (h : VecLogPolLe p s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.weakenSub.xdata p) s := h
theorem VecLogPolLe.of_pbd_size {d : (BinaryTree × Pol) × Pol} {s : VecLogSummary} (h : VecLogPolLe d.2 s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.size.xdata d) s := h
theorem VecLogPolLe.of_pbd_length {d : (BinaryTree × Pol) × Pol} {s : VecLogSummary} (h : VecLogPolLe d.2 s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.length.xdata d) s := h
theorem VecLogPolLe.of_pbd_card_fin {d : (BinaryTree × Pol) × Pol} {s : VecLogSummary} (h : VecLogPolLe d.2 s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.card_fin.xdata d) s := h
theorem VecLogPolLe.of_pbd_cells {d : (BinaryTree × Pol) × Pol} {s : VecLogSummary} (h : VecLogPolLe d.2 s) :
    VecLogPolLe (QL.Named.Library.Poly.QL.PBd.cells.xdata d) s := h

/-! ### `Ctx.Bounds.*` Wrappers on `VecSubstLe` -/

theorem VecSubstLe.of_bounds_toOver {σ : ℕ → Pol × Pol} {p : Pol} {w : ℕ}
    {sP s01 s02 : VecLogSummary} {rest : List (VecLogSummary × VecLogSummary)}
    (hP : VecLogPolLe p sP) (hσ : VecSubstLe σ ((s01, s02) :: rest)) :
    VecSubstLe (QL.Named.Library.Poly.QL.Ctx.Bounds.toOver.xdata σ p)
      (((sP, vAddCap sP s02) :: (s01, s02) :: rest).take w) :=
  VecSubstLe.of_cons_take hP hσ

theorem VecSubstLe.of_bounds_older {σ : ℕ → Pol × Pol} {entries : List (VecLogSummary × VecLogSummary)}
    (h : VecSubstLe σ entries) :
    VecSubstLe (QL.Named.Library.Poly.QL.Ctx.Bounds.older.xdata σ)
      (entries.map fun p => (vShiftCap p.1, vShiftCap p.2)) :=
  VecSubstLe.of_shift h

theorem VecSubstLe.of_bounds_trans {σ τ : ℕ → Pol × Pol}
    {eτ eσ : List (VecLogSummary × VecLogSummary)}
    (hτ : VecSubstLe τ eτ) (hσ : VecSubstLe σ eσ) (hw : vEntriesMaxWidth eτ ≤ eσ.length) :
    VecSubstLe (QL.Named.Library.Poly.QL.Ctx.Bounds.trans.xdata σ τ)
      (eτ.map fun p => (vSubstCap p.1 eσ, vSubstCap p.2 eσ)) := by
  unfold QL.Named.Library.Poly.QL.Ctx.Bounds.trans.xdata QL.Named.keep
  exact VecSubstLe.of_recall 128 (VecSubstLe.of_trans hτ hσ hw)

theorem VecSubstLe.of_bounds_of_sz {p : Pol} {w : ℕ} {s : VecLogSummary} (hp : VecLogPolLe p s) :
    VecSubstLe (QL.Named.Library.Poly.QL.Ctx.Bounds.of_sz.xdata p) (List.replicate w (s, s)) :=
  VecSubstLe.of_const w hp hp

theorem VecSubstLe.of_bounds_same (w : ℕ) :
    VecSubstLe QL.Named.Library.Poly.QL.Ctx.Bounds.same.xdata (vSelfEntries w) :=
  VecSubstLe.of_self w

theorem VecSubstLe.of_bounds_of_parts (w : ℕ) :
    VecSubstLe QL.Named.Library.Poly.QL.Ctx.Bounds.of_parts.xdata (vSelfEntries w) :=
  VecSubstLe.of_self w

theorem VecSubstLe.of_bounds_refl (w : ℕ) :
    VecSubstLe QL.Named.Library.Poly.QL.Ctx.Bounds.refl.xdata (vSelfEntries w) :=
  VecSubstLe.of_self w

theorem VecSubstLe.of_bounds_pull {σ : ℕ → Pol × Pol} {entries : List (VecLogSummary × VecLogSummary)}
    (h : VecSubstLe σ entries) :
    VecSubstLe (QL.Named.Library.Poly.QL.Ctx.Bounds.pull.xdata σ) entries := h

/-! ## 3. Split `VecLogPolPair2Le` Rules for All `Poly.*` & `Ctx.Unary.*` Combinators -/

theorem vecPair2_of_parts (x : (BinaryTree × Pol) × Pol) {s1 s2 : VecLogSummary}
    (h1 : VecLogPolLe x.1.2 s1) (h2 : VecLogPolLe x.2 s2) :
    VecLogPolPair2Le x s1 s2 := ⟨h1, h2⟩

theorem vecPair2_un_const_xcore (c : ℕ) {ec : ℕ} (hc : c ≤ 2 ^ ec) :
    VecLogPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata c)
      (VecLogSummary.ofLogSummary (lUnConstXCore12Cap ec))
      (VecLogSummary.ofLogSummary (lUnConstXCore2Cap ec)) :=
  VecLogPolPair2Le.of_logPair2 ⟨(lpol_un_const_xcore hc).1, (lpol_un_const_xcore hc).2⟩

theorem vecPair2_un_const (c : ℕ) {ec : ℕ} (hc : c ≤ 2 ^ ec) :
    VecLogPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_const.xdata c)
      (VecLogSummary.ofLogSummary (lUnConst12Cap ec))
      (VecLogSummary.ofLogSummary (lUnConst2Cap ec)) :=
  VecLogPolPair2Le.of_logPair2 ⟨(lpol_un_const hc).1, (lpol_un_const hc).2⟩

theorem vecPair2_un_pow_xcore (k : ℕ) {ek : ℕ} (hk : k ≤ 2 ^ ek) :
    VecLogPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata k)
      (VecLogSummary.ofLogSummary (lUnPowXCoreCap ek))
      (VecLogSummary.ofLogSummary (lUnPowXCore2Cap ek)) :=
  VecLogPolPair2Le.of_logPair2 (logPolPair2_un_pow_xcore_le k hk)

def vGive1Entries (sa2 : VecLogSummary) (w : ℕ) : List (VecLogSummary × VecLogSummary) :=
  (sa2, vAddCap sa2 vOneUnit) :: List.replicate w (vOneUnit, vOneUnit)

def vGive2Entries (sa2 sb2 : VecLogSummary) (w : ℕ) : List (VecLogSummary × VecLogSummary) :=
  let sA := vAddCap sa2 vOneUnit
  (sb2, vAddCap sb2 sA) :: (sa2, sA) :: List.replicate w (vOneUnit, vOneUnit)

@[simp] theorem vGive1Entries_length (sa2 : VecLogSummary) (w : ℕ) :
    (vGive1Entries sa2 w).length = w + 1 := by simp [vGive1Entries]

@[simp] theorem vGive2Entries_length (sa2 sb2 : VecLogSummary) (w : ℕ) :
    (vGive2Entries sa2 sb2 w).length = w + 2 := by simp [vGive2Entries]

private theorem vsubst_give1 {a : (BinaryTree × Pol) × Pol} {sa2 : VecLogSummary}
    (ha2 : VecLogPolLe a.2 sa2) (w : ℕ) :
    VecSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata a).2 (vGive1Entries sa2 w) := by
  have h := VecSubstLe.of_cons ha2 (vsubst_bare (w + 1))
  exact ⟨h.1, vsubst_bare w⟩

private theorem vsubst_give2 {a b : (BinaryTree × Pol) × Pol} {sa2 sb2 : VecLogSummary}
    (ha2 : VecLogPolLe a.2 sa2) (hb2 : VecLogPolLe b.2 sb2) (w : ℕ) :
    VecSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
        QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata a) b).2 (vGive2Entries sa2 sb2 w) :=
  VecSubstLe.of_cons hb2 (vsubst_give1 ha2 w)

private theorem vsubst_allow_give {a : (BinaryTree × Pol) × Pol} {b : Pol} {sa2 sb : VecLogSummary}
    (ha2 : VecLogPolLe a.2 sa2) (hb : VecLogPolLe b sb) (w : ℕ) :
    VecSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.allow.xdata
        QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata b) a).2 (vGive2Entries sb sa2 w) := by
  have h1 := VecSubstLe.of_cons hb (vsubst_bare (w + 1))
  have h1' : VecSubstLe (QL.Named.Library.Poly.QL.Ctx.Le.allow.xdata
      QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata b).2 (vGive1Entries sb w) :=
    ⟨h1.1, vsubst_bare w⟩
  exact VecSubstLe.of_cons ha2 h1'

def vPolyLePrefix12Cap (ls : LogSummary) (sc12 : VecLogSummary)
    (entries : List (VecLogSummary × VecLogSummary)) : VecLogSummary :=
  vAddCap (vAddCap sc12 (vSubstLogPrefixCap ls entries)) vConst1

def vGive1Prefix (sa2 : VecLogSummary) : List (VecLogSummary × VecLogSummary) :=
  [(sa2, vAddCap sa2 vOneUnit)]

def vGive2Prefix (sa2 sb2 : VecLogSummary) : List (VecLogSummary × VecLogSummary) :=
  let sA := vAddCap sa2 vOneUnit
  [(sb2, vAddCap sb2 sA), (sa2, sA)]

def vGive3Prefix (sx2 sy2 sz2 : VecLogSummary) : List (VecLogSummary × VecLogSummary) :=
  let sX := vAddCap sx2 vOneUnit
  let sY := vAddCap sy2 sX
  [(sz2, vAddCap sz2 sY), (sy2, sY), (sx2, sX)]

private theorem vsubst_bare_tail :
    VecSubstConstOneTail QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata.2 [] :=
  fun _ => rfl

private theorem vsubst_give1_prefix {a : (BinaryTree × Pol) × Pol} {sa2 : VecLogSummary}
    (ha2 : VecLogPolLe a.2 sa2) :
    VecSubstConstOneTail (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata a).2 (vGive1Prefix sa2) :=
  ⟨⟨ha2, ha2.of_add VecLogPolLe.of_one_1_nil⟩, vsubst_bare_tail⟩

private theorem vsubst_give2_prefix {a b : (BinaryTree × Pol) × Pol} {sa2 sb2 : VecLogSummary}
    (ha2 : VecLogPolLe a.2 sa2) (hb2 : VecLogPolLe b.2 sb2) :
    VecSubstConstOneTail (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
        QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata a) b).2 (vGive2Prefix sa2 sb2) :=
  ⟨⟨hb2, hb2.of_add (ha2.of_add VecLogPolLe.of_one_1_nil)⟩, vsubst_give1_prefix ha2⟩

private theorem vsubst_allow_give_prefix {a : (BinaryTree × Pol) × Pol} {b : Pol} {sa2 sb : VecLogSummary}
    (ha2 : VecLogPolLe a.2 sa2) (hb : VecLogPolLe b sb) :
    VecSubstConstOneTail (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.allow.xdata
        QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata b) a).2 (vGive2Prefix sb sa2) :=
  ⟨⟨ha2, ha2.of_add (hb.of_add VecLogPolLe.of_one_1_nil)⟩,
   ⟨⟨hb, hb.of_add VecLogPolLe.of_one_1_nil⟩, vsubst_bare_tail⟩⟩

private theorem vsubst_give3_prefix {x y z : (BinaryTree × Pol) × Pol} {sx2 sy2 sz2 : VecLogSummary}
    (hx2 : VecLogPolLe x.2 sx2) (hy2 : VecLogPolLe y.2 sy2) (hz2 : VecLogPolLe z.2 sz2) :
    VecSubstConstOneTail (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
      (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
        (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata
          QL.Named.Library.Poly.QL.Ctx.Le.bare.xdata x) y) z).2 (vGive3Prefix sx2 sy2 sz2) :=
  ⟨⟨hz2, hz2.of_add (hy2.of_add (hx2.of_add VecLogPolLe.of_one_1_nil))⟩, vsubst_give2_prefix hx2 hy2⟩

private theorem vpol_poly_le_prefix_12 {x : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {ls : LogSummary} {sc1 : VecLogSummary}
    {entries : List (VecLogSummary × VecLogSummary)}
    (hx : LogPolLe x.1.2 ls) (hc1 : VecLogPolLe c.1.2 sc1)
    (hc2 : VecSubstConstOneTail c.2 entries) :
    VecLogPolLe (QL.Named.Library.Poly.QL.Poly.le.xdata x c).1.2 (vPolyLePrefix12Cap ls sc1 entries) :=
  (hc1.of_add (VecLogPolLe.of_subst_logPrefix hx hc2)).of_add vpol_const1

private theorem vpol_poly_le_prefix_2 {x : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {ls : LogSummary}
    {entries : List (VecLogSummary × VecLogSummary)}
    (hx : LogPolLe x.2 ls) (hc2 : VecSubstConstOneTail c.2 entries) :
    VecLogPolLe (QL.Named.Library.Poly.QL.Poly.le.xdata x c).2 (vSubstLogPrefixCap ls entries) :=
  VecLogPolLe.of_subst_logPrefix hx hc2

def vUnPow12Cap (sA1 sA2 : VecLogSummary) (ek : ℕ) : VecLogSummary :=
  vPolyLePrefix12Cap (lUnPowXCoreCap ek) (vGive12Cap vConst1 sA1) (vGive1Prefix sA2)

def vUnPow2Cap (sA2 : VecLogSummary) (ek : ℕ) : VecLogSummary :=
  vSubstLogPrefixCap (lUnPowXCore2Cap ek) (vGive1Prefix sA2)

theorem vecPair2_un_pow {a : (BinaryTree × Pol) × Pol} {sA1 sA2 : VecLogSummary}
    (ha : VecLogPolPair2Le a sA1 sA2) {c ec : ℕ} (hc : c ≤ 2 ^ ec) :
    VecLogPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_pow.xdata a c)
      (vUnPow12Cap sA1 sA2 ec) (vUnPow2Cap sA2 ec) := by
  have hx := logPolPair2_un_pow_xcore_le c hc
  have hc1 := vpol_give_12 vpol_bare_12 ha.p12
  exact ⟨vpol_poly_le_prefix_12 hx.p12 hc1 (vsubst_give1_prefix ha.p2),
         vpol_poly_le_prefix_2 hx.p2 (vsubst_give1_prefix ha.p2)⟩

def vUnAdd12Cap (sA1 sA2 sB1 sB2 : VecLogSummary) : VecLogSummary :=
  vPolyLe12Cap ⟨4, 3, [none, some 0], [], 1, 1⟩
    (vGive12Cap (vGive12Cap vConst1 sA1) sB1) (vGive2Entries sA2 sB2 1)

theorem vecPair2_un_add {a b : (BinaryTree × Pol) × Pol} {sA1 sA2 sB1 sB2 : VecLogSummary}
    (ha : VecLogPolPair2Le a sA1 sA2) (hb : VecLogPolPair2Le b sB1 sB2) :
    VecLogPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_add.xdata a b)
      (vUnAdd12Cap sA1 sA2 sB1 sB2) (vAddCap sA2 sB2) := by
  have hc1 := vpol_give_12 (vpol_give_12 vpol_bare_12 ha.p12) hb.p12
  exact ⟨vpol_poly_le_12 vpol_list_append_xcore_12 hc1 (vsubst_give2 ha.p2 hb.p2 1) (by simp),
         ha.p2.of_add hb.p2⟩

def vUnMul12Cap (sA1 sA2 sB1 sB2 : VecLogSummary) : VecLogSummary :=
  vPolyLePrefix12Cap ⟨105, 3, 70, 256, 3⟩
    (vGive12Cap (vGive12Cap vConst1 sA1) sB1) (vGive2Prefix sA2 sB2)

def vUnMul2Cap (sA2 sB2 : VecLogSummary) : VecLogSummary :=
  vSubstCap ⟨0, 3, [some 0, some 0], [], 1, 1⟩ (vGive2Entries sA2 sB2 1)

theorem vecPair2_un_mul {a b : (BinaryTree × Pol) × Pol} {sA1 sA2 sB1 sB2 : VecLogSummary}
    (ha : VecLogPolPair2Le a sA1 sA2) (hb : VecLogPolPair2Le b sB1 sB2) :
    VecLogPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_mul.xdata a b)
      (vUnMul12Cap sA1 sA2 sB1 sB2) (vUnMul2Cap sA2 sB2) := by
  have hc1 := vpol_give_12 (vpol_give_12 vpol_bare_12 ha.p12) hb.p12
  exact ⟨vpol_poly_le_prefix_12 lpol_un_mul_xcore_12 hc1 (vsubst_give2_prefix ha.p2 hb.p2),
         vpol_poly_le_2 vpol_un_mul_xcore_2 (vsubst_give2 ha.p2 hb.p2 1) (by simp)⟩

def vUnSucc12Cap (sA1 : VecLogSummary) : VecLogSummary :=
  vAddCap (vAddCap vConst1 sA1) vConst3

theorem vecPair2_un_succ {a : (BinaryTree × Pol) × Pol} {sA1 sA2 : VecLogSummary}
    (ha : VecLogPolPair2Le a sA1 sA2) :
    VecLogPolPair2Le (QL.Named.Library.Poly.QL.Poly.un_succ.xdata a)
      (vUnSucc12Cap sA1) (vAddCap vConst1 sA2) :=
  ⟨(vpol_const1.of_add ha.p12).of_add vpol_const3, vpol_const1.of_add ha.p2⟩

def vOfBd12Cap (sa12 sa2 sb : VecLogSummary) : VecLogSummary :=
  vPolyLePrefix12Cap ⟨160, 16, 90, 256, 3⟩ (vGive12Cap vConst1 sa12) (vGive2Prefix sb sa2)

def vOfBd2Cap (sa2 sb : VecLogSummary) : VecLogSummary :=
  vSubstCap ⟨1, 3, [none, some 0], [], 1, 1⟩ (vGive2Entries sb sa2 1)

theorem vecPair2_of_bd {a : (BinaryTree × Pol) × Pol} {b : Pol} {sa12 sa2 sb : VecLogSummary}
    (ha1 : VecLogPolLe a.1.2 sa12) (ha2 : VecLogPolLe a.2 sa2) (hb : VecLogPolLe b sb) :
    VecLogPolPair2Le (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata a b)
      (vOfBd12Cap sa12 sa2 sb) (vOfBd2Cap sa2 sb) := by
  have hc1 := vpol_give_12 vpol_bare_12 ha1
  exact ⟨vpol_poly_le_prefix_12 lpol_of_bd_xcore_12 hc1 (vsubst_allow_give_prefix ha2 hb),
         vpol_poly_le_2 vpol_of_bd_xcore_2 (vsubst_allow_give ha2 hb 1) (by simp)⟩

def vToPoly12Cap (sa12 sa2 : VecLogSummary) : VecLogSummary :=
  vPolyLe12Cap ⟨4, 2, [some 1], [], 1, 1⟩ (vGive12Cap vConst1 sa12) (vGive1Entries sa2 2)

def vToPoly2Cap (sa2 : VecLogSummary) : VecLogSummary :=
  vAddCap (vPbdMulCap vConst2 (vLgCap sa2)) vConst3

theorem vecPair2_toPoly {a : (BinaryTree × Pol) × Pol} {sa12 sa2 : VecLogSummary}
    (ha1 : VecLogPolLe a.1.2 sa12) (ha2 : VecLogPolLe a.2 sa2) :
    VecLogPolPair2Le (QL.Named.Library.Poly.QL.PolyU.toPoly.xdata a)
      (vToPoly12Cap sa12 sa2) (vToPoly2Cap sa2) := by
  have hc1 := vpol_give_12 vpol_bare_12 ha1
  exact ⟨vpol_poly_le_12 vpol_polyU_count_xcore_12 hc1 (vsubst_give1 ha2 2) (by simp),
         (VecLogPolLe.of_pbd_mul vpol_const2 ha2.of_lg).of_add vpol_const3⟩

def vNatMul12Cap (sa12 sa2 sb12 sb2 : VecLogSummary) : VecLogSummary :=
  vPolyLe12Cap ⟨5, 3, [some 0, some 0], [], 1, 1⟩
    (vGive12Cap (vGive12Cap vConst1 sa12) sb12) (vGive2Entries sa2 sb2 2)

def vNatMul2Cap (sa2 sb2 : VecLogSummary) : VecLogSummary :=
  vSubstCap ⟨1, 3, [some 0, some 0], [], 2, 1⟩ (vGive2Entries sa2 sb2 2)

theorem vecPair2_nat_mul {a b : (BinaryTree × Pol) × Pol} {sa12 sa2 sb12 sb2 : VecLogSummary}
    (ha1 : VecLogPolLe a.1.2 sa12) (ha2 : VecLogPolLe a.2 sa2)
    (hb1 : VecLogPolLe b.1.2 sb12) (hb2 : VecLogPolLe b.2 sb2) :
    VecLogPolPair2Le (QL.Named.Library.Poly.QL.Poly.nat_mul.xdata a b)
      (vNatMul12Cap sa12 sa2 sb12 sb2) (vNatMul2Cap sa2 sb2) := by
  have hc1 := vpol_give_12 (vpol_give_12 vpol_bare_12 ha1) hb1
  exact ⟨vpol_poly_le_12 vpol_nat_mul_xcore_12 hc1 (vsubst_give2 ha2 hb2 2) (by simp),
         vpol_poly_le_2 vpol_nat_mul_xcore_2 (vsubst_give2 ha2 hb2 2) (by simp)⟩

def vNatPow12Cap (sa12 sa2 sb12 sb2 : VecLogSummary) : VecLogSummary :=
  vPolyLe12Cap ⟨5, 3, [some 1, some 1], [], 1, 1⟩
    (vGive12Cap (vGive12Cap vConst1 sb12) sa12) (vGive2Entries sb2 sa2 2)

def vNatPow2Cap (sa2 sb2 : VecLogSummary) : VecLogSummary :=
  vSubstCap ⟨2, 3, [some 0, some 0], [], 1, 1⟩ (vGive2Entries sb2 sa2 2)

theorem vecPair2_nat_pow {a b : (BinaryTree × Pol) × Pol} {sa12 sa2 sb12 sb2 : VecLogSummary}
    (ha1 : VecLogPolLe a.1.2 sa12) (ha2 : VecLogPolLe a.2 sa2)
    (hb1 : VecLogPolLe b.1.2 sb12) (hb2 : VecLogPolLe b.2 sb2) :
    VecLogPolPair2Le (QL.Named.Library.Poly.QL.Poly.nat_pow.xdata a b)
      (vNatPow12Cap sa12 sa2 sb12 sb2) (vNatPow2Cap sa2 sb2) := by
  have hc1 := vpol_give_12 (vpol_give_12 vpol_bare_12 hb1) ha1
  exact ⟨vpol_poly_le_12 vpol_nat_pow_xcore_12 hc1 (vsubst_give2 hb2 ha2 2) (by simp),
         vpol_poly_le_2 vpol_nat_pow_xcore_2 (vsubst_give2 hb2 ha2 2) (by simp)⟩

def vNatSub12Cap (sa12 sa2 sb12 sb2 : VecLogSummary) : VecLogSummary :=
  vPolyLe12Cap ⟨4, 3, [some 0, some 0], [], 2, 1⟩
    (vGive12Cap (vGive12Cap vConst1 sa12) sb12) (vGive2Entries sa2 sb2 2)

def vNatSub2Cap (sa2 sb2 : VecLogSummary) : VecLogSummary :=
  vSubstCap ⟨2, 3, [none, some 0], [], 1, 1⟩ (vGive2Entries sa2 sb2 2)

theorem vecPair2_nat_sub {a b : (BinaryTree × Pol) × Pol} {sa12 sa2 sb12 sb2 : VecLogSummary}
    (ha1 : VecLogPolLe a.1.2 sa12) (ha2 : VecLogPolLe a.2 sa2)
    (hb1 : VecLogPolLe b.1.2 sb12) (hb2 : VecLogPolLe b.2 sb2) :
    VecLogPolPair2Le (QL.Named.Library.Poly.QL.Poly.nat_sub.xdata a b)
      (vNatSub12Cap sa12 sa2 sb12 sb2) (vNatSub2Cap sa2 sb2) := by
  have hc1 := vpol_give_12 (vpol_give_12 vpol_bare_12 ha1) hb1
  exact ⟨vpol_poly_le_12 vpol_nat_sub_xcore_12 hc1 (vsubst_give2 ha2 hb2 2) (by simp),
         vpol_poly_le_2 vpol_nat_sub_xcore_2 (vsubst_give2 ha2 hb2 2) (by simp)⟩

def vNatSucc12Cap (sa12 sa2 : VecLogSummary) : VecLogSummary :=
  vPolyLe12Cap ⟨4, 2, [some 0], [], 1, 1⟩ (vGive12Cap vConst1 sa12) (vGive1Entries sa2 2)

def vNatSucc2Cap (sa2 : VecLogSummary) : VecLogSummary :=
  vSubstCap ⟨1, 2, [some 0], [], 1, 1⟩ (vGive1Entries sa2 2)

theorem vecPair2_nat_succ {a : (BinaryTree × Pol) × Pol} {sa12 sa2 : VecLogSummary}
    (ha1 : VecLogPolLe a.1.2 sa12) (ha2 : VecLogPolLe a.2 sa2) :
    VecLogPolPair2Le (QL.Named.Library.Poly.QL.Poly.nat_succ.xdata a)
      (vNatSucc12Cap sa12 sa2) (vNatSucc2Cap sa2) := by
  have hc1 := vpol_give_12 vpol_bare_12 ha1
  exact ⟨vpol_poly_le_12 vpol_nat_succ_xcore_12 hc1 (vsubst_give1 ha2 2) (by simp),
         vpol_poly_le_2 vpol_nat_succ_xcore_2 (vsubst_give1 ha2 2) (by simp)⟩

theorem vecPair2_pol_val_xcore (d : Pol) {s : VecLogSummary} (hd : VecLogPolLe d s) :
    VecLogPolPair2Le (QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata d)
      (VecLogSummary.ofLogSummary (lPolValXCore12Cap s.toLogSummary))
      (VecLogSummary.ofLogSummary (lPolValXCore2Cap s.toLogSummary)) :=
  VecLogPolPair2Le.of_logPair2 ⟨(logPol_pol_val_xcore d hd.toLogPolLe).1, (logPol_pol_val_xcore d hd.toLogPolLe).2⟩

theorem vecPair2_unary_of_sz (d0 : (BinaryTree × Pol) × Pol) (p : Pol)
    {sd12 s : VecLogSummary} (hd : VecLogPolLe d0.1.2 sd12) (hp : VecLogPolLe p s) :
    VecLogPolPair2Le (QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata d0 p)
      (VecLogSummary.ofLogSummary (lUnaryOfSzPolCap sd12.toLogSummary s.toLogSummary))
      (VecLogSummary.ofLogSummary (lUnaryOfSzPol2CapFast s.toLogSummary)) :=
  VecLogPolPair2Le.of_logPair2 (logPolPair2_unary_of_sz d0 p hd.toLogPolLe hp.toLogPolLe)

theorem vecPair2_unary_dgsPars (p : Pol) {s : VecLogSummary} (hp : VecLogPolLe p s) :
    VecLogPolPair2Le (unary_dgsPars_xdata p)
      (VecLogSummary.ofLogSummary (lUnaryDgsParsPolCap s.toLogSummary))
      (VecLogSummary.ofLogSummary (lUnaryDgsParsPolCap s.toLogSummary)) :=
  VecLogPolPair2Le.of_logPair2 (logPolPair2_unary_dgsPars p hp.toLogPolLe)

theorem vecPair2_unary_sub_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {s sH1 sH2 : VecLogSummary}
    (hp : VecLogPolLe p s) (hh : ∀ q, VecLogPolLe q s → VecLogPolPair2Le (h q) sH1 sH2) :
    VecLogPolPair2Le (QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata h p) sH1 sH2 :=
  hh p hp

/-! ### `Ctx.Unary.ext` & `Ctx.Unary.cons` (Exact Variable-0 Head-Degree Split!) -/

def vExtInlCap (s : VecLogSummary) : VecLogSummary :=
  vAddCap (vSideCap s) (vAddCap (vSideCap s) ⟨1, 0, [], [], 1, 1⟩)

def vExtArgCap (s : VecLogSummary) : VecLogSummary :=
  VecLogSummary.max (vSideCap s) (vExtInlCap s)

theorem VecLogPolLe.of_ext_low {p : Pol} {s : VecLogSummary} (hp : VecLogPolLe p s) :
    VecLogPolLe (p.side Tier.low) (vExtArgCap s) :=
  hp.of_side_low.mono_le (VecLogSummary.le_max_left _ _)

theorem VecLogPolLe.of_ext_high {p : Pol} {s : VecLogSummary} (hp : VecLogPolLe p s) :
    VecLogPolLe (p.side Tier.high) (vExtArgCap s) :=
  hp.of_side_high.mono_le (VecLogSummary.le_max_left _ _)

theorem VecLogPolLe.of_ext_inl {p : Pol} {s : VecLogSummary} (hp : VecLogPolLe p s) :
    VecLogPolLe ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) [])))
      (vExtArgCap s) := by
  have h1 : VecLogPolLe (Pol.one (Factor.above (1 + 1) 0) []) ⟨1, 0, [], [], 1, 1⟩ :=
    VecLogPolLe.of_one (factor_above_lead_lt _ _) (by decide) (by simp) (fun _ h => by cases h)
  exact (hp.of_side_low.of_add (hp.of_side_high.of_add h1)).mono_le (VecLogSummary.le_max_right _ _)

def vWeaken12Cap (s1 : VecLogSummary) : VecLogSummary :=
  vAddCap (vAddCap vConst1 (vShiftCap s1)) vConst1

private theorem vecPair2_weaken {a : (BinaryTree × Pol) × Pol} {s1 s2 : VecLogSummary}
    (ha : VecLogPolPair2Le a s1 s2) :
    VecLogPolPair2Le (QL.Named.Library.Poly.QL.Poly.weaken.xdata a)
      (vWeaken12Cap s1) (vShiftCap s2) :=
  ⟨(vpol_const1.of_add ha.p12.of_shift).of_add vpol_const1, ha.p2.of_shift⟩

def vUnaryExt12Cap (sH1 sH2 : VecLogSummary) (ed0 : ℕ) : VecLogSummary :=
  let sPow1 := vUnPow12Cap ⟨5, 2, [some 0], [], 1, 1⟩ ⟨1, 2, [some 0], [], 1, 1⟩ ed0
  let sPow2 := vUnPow2Cap ⟨1, 2, [some 0], [], 1, 1⟩ ed0
  let sWkHi1 := vWeaken12Cap (vUnSucc12Cap sH1)
  let sWkHi2 := vShiftCap (vAddCap vConst1 sH2)
  let sMul1 := vUnMul12Cap sPow1 sPow2 sWkHi1 sWkHi2
  let sMul2 := vUnMul2Cap sPow2 sWkHi2
  let sInr1 := vUnAdd12Cap (vWeaken12Cap sH1) (vShiftCap sH2) sMul1 sMul2
  VecLogSummary.max (vWeaken12Cap sH1) sInr1

def vUnaryExt2Cap (sH2 : VecLogSummary) (ed0 : ℕ) : VecLogSummary :=
  let sVarPow := vPowerCap (vSelf1Summary 0) ed0
  let sInr2 := vAddCap (vShiftCap sH2) (vAddCap (vMulCap sVarPow (vShiftCap sH2)) vConst2)
  VecLogSummary.max (vShiftCap sH2) sInr2

theorem vecPair2_unary_ext_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {s sH1 sH2 : VecLogSummary}
    (hp : VecLogPolLe p s)
    (hh : ∀ q, VecLogPolLe q (vExtArgCap s) → VecLogPolPair2Le (h q) sH1 sH2) :
    VecLogPolPair2Le (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p)
      (vUnaryExt12Cap sH1 sH2 s.headEd) (vUnaryExt2Cap sH2 s.headEd) := by
  change VecLogPolPair2Le (PSum.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (fun _ => QL.Named.Library.Poly.QL.Poly.weaken.xdata
      (h ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) [])))))
    (fun _ => QL.Named.Library.Poly.QL.Poly.resize.xdata
      (QL.Named.Library.Poly.QL.Poly.un_add.xdata
        (QL.Named.Library.Poly.QL.Poly.weaken.xdata (h (p.side Tier.low)))
        (QL.Named.Library.Poly.QL.Poly.un_mul.xdata
          (QL.Named.Library.Poly.QL.Poly.un_pow.xdata vUnaryExtHx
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
    have hw := vecPair2_weaken (hh _ hp.of_ext_inl)
    exact ⟨hw.p12.mono_le (VecLogSummary.le_max_left _ _),
           hw.p2.mono_le (VecLogSummary.le_max_left _ _)⟩
  · dsimp only
    have hlow := hh _ hp.of_ext_low
    have hhi := hh _ hp.of_ext_high
    have hd : (p.top fun x => (x.headD 0).deg) ≤ 2 ^ s.headEd := hp.top_headD_deg_le_pow
    have hpow := vecPair2_un_pow vpol_unaryExtHx hd
    have hmul := vecPair2_un_mul hpow (vecPair2_weaken (vecPair2_un_succ hhi))
    have hadd := vecPair2_un_add (vecPair2_weaken hlow) hmul
    have hbnd : VecLogPolLe _ (vAddCap (vShiftCap sH2)
        (vAddCap (vMulCap (vPowerCap (vSelf1Summary 0) s.headEd) (vShiftCap sH2)) vConst2)) :=
      hlow.p2.of_shift.of_add (((VecLogPolLe.of_self_fst 0).of_pow_log hd).of_mul hhi.p2.of_shift |>.of_add vpol_const2)
    exact ⟨hadd.p12.mono_le (VecLogSummary.le_max_right _ _),
           hbnd.mono_le (VecLogSummary.le_max_right _ _)⟩

def vConsSelfCap (s : VecLogSummary) : VecLogSummary :=
  vSubstSelfCap s

def vUnaryCons12Cap (sH1 sH2 s : VecLogSummary) : VecLogSummary :=
  let sExt1 := vUnaryExt12Cap sH1 sH2 (vConsSelfCap s).headEd
  vAddCap (vAddCap ⟨2, 0, [], [], 0, 1⟩ (vSubstSelfCap sExt1)) vConst1

def vUnaryCons2Cap (sH2 s : VecLogSummary) : VecLogSummary :=
  let sExt2 := vUnaryExt2Cap sH2 (vConsSelfCap s).headEd
  vSubstSelfCap sExt2

private theorem v_unary_cons_eq (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) :
    QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata h p =
    QL.Named.Library.Poly.QL.Poly.le.xdata
      (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h (p.subst Pol.self))
      QL.Named.Library.Poly.QL.Ctx.cons_le_ext.xdata := rfl

private theorem v_cons_le_ext_2_eq :
    QL.Named.Library.Poly.QL.Ctx.cons_le_ext.xdata.2 = Pol.self := rfl

private theorem vpol_poly_le_self_12 {x : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {sx sc1 : VecLogSummary}
    (hx : VecLogPolLe x.1.2 sx) (hc1 : VecLogPolLe c.1.2 sc1) (hc2 : c.2 = Pol.self) :
    VecLogPolLe (QL.Named.Library.Poly.QL.Poly.le.xdata x c).1.2
      (vAddCap (vAddCap sc1 (vSubstSelfCap sx)) vConst1) := by
  change VecLogPolLe ((c.1.2.add (x.1.2.subst c.2)).add (QL.Named.Library.Poly.QL.PBd.const.xdata 1)) _
  rw [hc2]
  exact (hc1.of_add hx.of_subst_self).of_add vpol_const1

private theorem vpol_poly_le_self_2 {x : (BinaryTree × Pol) × Pol}
    {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {sx : VecLogSummary}
    (hx : VecLogPolLe x.2 sx) (hc2 : c.2 = Pol.self) :
    VecLogPolLe (QL.Named.Library.Poly.QL.Poly.le.xdata x c).2 (vSubstSelfCap sx) := by
  change VecLogPolLe (x.2.subst c.2) _
  rw [hc2]
  exact hx.of_subst_self

theorem vecPair2_unary_cons_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {s sH1 sH2 : VecLogSummary}
    (hp : VecLogPolLe p s)
    (hh : ∀ q, VecLogPolLe q (vExtArgCap (vConsSelfCap s)) → VecLogPolPair2Le (h q) sH1 sH2) :
    VecLogPolPair2Le (QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata h p)
      (vUnaryCons12Cap sH1 sH2 s) (vUnaryCons2Cap sH2 s) := by
  rw [v_unary_cons_eq]
  dsimp only [vUnaryCons12Cap, vUnaryCons2Cap]
  have hsub : VecLogPolLe (p.subst Pol.self) (vConsSelfCap s) := hp.of_subst_self
  have hext := vecPair2_unary_ext_at h (p.subst Pol.self) hsub hh
  generalize hs1 : vUnaryExt12Cap sH1 sH2 (vConsSelfCap s).headEd = sExt1 at hext ⊢
  generalize hs2 : vUnaryExt2Cap sH2 (vConsSelfCap s).headEd = sExt2 at hext ⊢
  exact ⟨vpol_poly_le_self_12 hext.p12 vpol_cons_le_ext_12 v_cons_le_ext_2_eq,
         vpol_poly_le_self_2 hext.p2 v_cons_le_ext_2_eq⟩

def vUnaryPolyULe12Cap (sH1 sc1 : VecLogSummary) (entries : List (VecLogSummary × VecLogSummary)) : VecLogSummary :=
  vPolyLe12Cap sH1 sc1 entries

def vUnaryPolyULe2Cap (sH2 : VecLogSummary) (entries : List (VecLogSummary × VecLogSummary)) : VecLogSummary :=
  vSubstCap sH2 entries

theorem vecPair2_unary_polyU_le_at
    (h : Pol → (BinaryTree × Pol) × Pol) (c : (BinaryTree × Pol) × (ℕ → Pol × Pol))
    (p : Pol) {s sH1 sH2 sc1 : VecLogSummary} {entries : List (VecLogSummary × VecLogSummary)}
    (hp : VecLogPolLe p s) (hc1 : VecLogPolLe c.1.2 sc1) (hc2 : VecSubstLe c.2 entries)
    (hw1 : sH1.width ≤ entries.length) (hw2 : sH2.width ≤ entries.length)
    (hh : ∀ q, VecLogPolLe q s → VecLogPolPair2Le (h q) sH1 sH2) :
    VecLogPolPair2Le (QL.Named.Library.Poly.QL.PolyU.le.xdata (h p) c)
      (vUnaryPolyULe12Cap sH1 sc1 entries) (vUnaryPolyULe2Cap sH2 entries) := by
  have hhp := hh p hp
  exact ⟨vpol_poly_le_12 hhp.p12 hc1 hc2 hw1, vpol_poly_le_2 hhp.p2 hc2 hw2⟩

def vThreeBinaryOfBd12Cap (sx12 sx2 sy12 sy2 sz12 sz2 sd : VecLogSummary) : VecLogSummary :=
  let lsD := sd.toLogSummary
  let e3 := vGive3Prefix sx2 sy2 sz2
  let c1 := vGive12Cap (vGive12Cap (vGive12Cap vConst1 sx12) sy12) sz12
  let pv12 := vPolyLePrefix12Cap (lPolValXCore12Cap lsD) c1 e3
  let pv2 := vSubstLogPrefixCap (lPolValXCore2Cap lsD) e3
  let sub12 := vNatSub12Cap pv12 pv2 vConst1 vConst1
  let sub2 := vNatSub2Cap pv2 vConst1
  vOfBd12Cap sub12 sub2 sd

def vThreeBinaryOfBd2Cap (sx2 sy2 sz2 sd : VecLogSummary) : VecLogSummary :=
  let pv2 := vSubstLogPrefixCap (lPolValXCore2Cap sd.toLogSummary) (vGive3Prefix sx2 sy2 sz2)
  let sub2 := vNatSub2Cap pv2 vConst3
  vOfBd2Cap sub2 sd

theorem vecPair2_of_bd_three_binary
    (hx hy hz : (BinaryTree × Pol) × Pol) (d : Pol)
    {sx12 sx2 sy12 sy2 sz12 sz2 sd : VecLogSummary}
    (hhx1 : VecLogPolLe hx.1.2 sx12) (hhx2 : VecLogPolLe hx.2 sx2)
    (hhy1 : VecLogPolLe hy.1.2 sy12) (hhy2 : VecLogPolLe hy.2 sy2)
    (hhz1 : VecLogPolLe hz.1.2 sz12) (hhz2 : VecLogPolLe hz.2 sz2)
    (hd : VecLogPolLe d sd) :
    let r := QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata hx hy hz d
    VecLogPolPair2Le (QL.Named.Library.Poly.QL.PolyU.of_bd.xdata r.1 r.2)
      (vThreeBinaryOfBd12Cap sx12 sx2 sy12 sy2 sz12 sz2 sd)
      (vThreeBinaryOfBd2Cap sx2 sy2 sz2 sd) := by
  have hpvx := logPol_pol_val_xcore d hd.toLogPolLe
  have hc1 := vpol_give_12 (vpol_give_12 (vpol_give_12 vpol_bare_12 hhx1) hhy1) hhz1
  have hc2 := vsubst_give3_prefix hhx2 hhy2 hhz2
  have hpv12 : VecLogPolLe (QL.Named.Library.Texts.QL.Poly.pol_val.xdata hx hy hz d).1.2 _ :=
    vpol_poly_le_prefix_12 hpvx.1 hc1 hc2
  have hpv2 : VecLogPolLe (QL.Named.Library.Texts.QL.Poly.pol_val.xdata hx hy hz d).2 _ :=
    vpol_poly_le_prefix_2 hpvx.2 hc2
  have h1 : VecLogPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata 1).1.2 vConst1 := vpol_const1
  have h2 : VecLogPolLe (QL.Named.Library.Poly.QL.Poly.const.xdata 1).2 vConst3 := vpol_poly_const1_2
  have hsub := vecPair2_nat_sub hpv12 hpv2 h1 h2
  exact vecPair2_of_bd hsub.p12 hsub.p2 hd

/-! ## 4. Nat Log-Bound Readout Lemmas & Tight `treeDepth` Bridges -/

theorem vpol_flat_bits_le_pow_to (p : Pol) (s : VecLogSummary) (hp : VecLogPolLe p s) (E : ℕ)
    (hE : Nat.ble (Nat.add (fastMax s.eb (fastSize (Nat.mul 3 s.tiers))) 1) E = true) :
    p.flat.bits ≤ 2 ^ E :=
  pol_flat_bits_le_pow_to p hp.toLogPolLe E hE

theorem vpol_flat_deg_le_pow_to (p : Pol) (s : VecLogSummary) (hp : VecLogPolLe p s) (E : ℕ)
    (hE : Nat.ble (Nat.add (fastSize s.width) s.maxEd) E = true) :
    p.flat.deg ≤ 2 ^ E :=
  pol_flat_deg_le_pow_to p hp.toLogPolLe E hE

theorem vpol_flat_top_degAt_le_pow_to (p : Pol) (j : ℕ) (s : VecLogSummary) (hp : VecLogPolLe p s) (E : ℕ)
    (hE : Nat.ble (Nat.add (fastSize s.width) s.maxEd) E = true) :
    p.flat.top (fun x => x.degAt j) ≤ 2 ^ E :=
  pol_flat_top_degAt_le_pow_to p j hp.toLogPolLe E hE

theorem vpol_top_headD_deg_le_pow_to (p : Pol) (s : VecLogSummary) (hp : VecLogPolLe p s) (E : ℕ)
    (hE : Nat.ble s.headEd E = true) :
    (p.top fun x => (x.headD 0).deg) ≤ 2 ^ E :=
  nat_le_pow_mono hp.top_headD_deg_le_pow (Nat.ble_eq.mp hE)

theorem vpol_val_E_le_pow_to (d : Pol) (s : VecLogSummary) (hd : VecLogPolLe d s) (E : ℕ)
    (hE : Nat.ble (fastMax s.eb (Nat.add (fastSize s.width) s.maxEd)) E = true) :
    (d.tiers.map fun t => Max.max t.factor.exp t.deg).foldr Max.max 0 ≤ 2 ^ E :=
  pol_val_E_le_pow_to d hd.toLogPolLe E hE

theorem vleafCount_pol_val_list_le_pow_to (d : Pol) (s : VecLogSummary) (hd : VecLogPolLe d s) (E : ℕ)
    (hE : Nat.ble (Nat.add s.tiers (fastMax 19 (fastMax (Nat.add s.eb 4) (Nat.add (Nat.add s.count s.maxEd) 14)))) E = true) :
    QL.leafCount (d.tiers.map fun t => (t.factor.lead + 1, t.factor.exp, t.monos.map pol_spread)) ≤ 2 ^ E :=
  leafCount_pol_val_list_le_pow_to d hd.toLogPolLe E hE

private theorem td_unary_ext_inr_vec (a b : (BinaryTree × Pol) × Pol) (d : ℕ) {B : ℕ}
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

/-- Exact per-variable `treeDepth` step for `Ctx.Unary.ext`: uses `s.headEd` (NOT `s.maxEd`!). -/
theorem treeDepthOf_unary_ext_vec_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {s : VecLogSummary} {dH : ℕ}
    (hp : VecLogPolLe p s)
    (hh : ∀ q, VecLogPolLe q (vExtArgCap s) → TreeDepthOf (h q) dH) :
    TreeDepthOf (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p)
      (Nat.add (fastMax dH (Nat.add s.headEd 105)) 200) := by
  refine ⟨?_⟩
  change treeDepth (PSum.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (fun _ => QL.Named.Library.Poly.QL.Poly.weaken.xdata
      (h ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) [])))))
    (fun _ => QL.Named.Library.Poly.QL.Poly.resize.xdata
      (QL.Named.Library.Poly.QL.Poly.un_add.xdata
        (QL.Named.Library.Poly.QL.Poly.weaken.xdata (h (p.side Tier.low)))
        (QL.Named.Library.Poly.QL.Poly.un_mul.xdata
          (QL.Named.Library.Poly.QL.Poly.un_pow.xdata vUnaryExtHx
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
    have hd : treeDepth (QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata (p.top fun x => (x.headD 0).deg)).1.1 ≤ s.headEd + 105 := by
      have hsz : (p.top fun x => (x.headD 0).deg).size ≤ s.headEd + 1 :=
        le_trans (Nat.size_le_size hp.top_headD_deg_le_pow) (size_two_pow_le _)
      exact (treeDepth_un_pow_xcore_le (p.top fun x => (x.headD 0).deg)).trans (by omega)
    exact td_unary_ext_inr_vec (h (p.side Tier.low)) (h (p.side Tier.high))
      (p.top fun x => (x.headD 0).deg) (B := max dH (s.headEd + 105)) (by omega) (by omega) (by omega)

theorem treeDepthOf_unary_cons_vec_at
    (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {s : VecLogSummary} {dH : ℕ}
    (hp : VecLogPolLe p s)
    (hh : ∀ q, VecLogPolLe q (vExtArgCap (vConsSelfCap s)) → TreeDepthOf (h q) dH) :
    TreeDepthOf (QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata h p)
      (Nat.add (fastMax dH (Nat.add (vConsSelfCap s).headEd 105)) 212) := by
  refine ⟨?_⟩
  change treeDepth (BinaryTree.comp
    QL.Named.Library.Poly.QL.Ctx.cons_le_ext.xdata.1.1
    (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h (p.subst Pol.self)).1.1) ≤ _
  have hsub : VecLogPolLe (p.subst Pol.self) (vConsSelfCap s) := hp.of_subst_self
  have hext := (treeDepthOf_unary_ext_vec_at h (p.subst Pol.self) hsub hh).le
  have hcomp := td_comp td_cons_le_ext hext
  rw [fastMax_eq_max] at hcomp ⊢; simp only [Nat.add_eq] at hcomp ⊢; omega

theorem treeDepthOf_unary_polyU_le_vec_at
    (h : Pol → (BinaryTree × Pol) × Pol) (c : (BinaryTree × Pol) × (ℕ → Pol × Pol))
    (p : Pol) {s : VecLogSummary} {Dc dH : ℕ}
    (hc : treeDepth c.1.1 ≤ Dc) (hp : VecLogPolLe p s)
    (hh : ∀ q, VecLogPolLe q s → TreeDepthOf (h q) dH) :
    TreeDepthOf (QL.Named.Library.Poly.QL.PolyU.le.xdata (h p) c)
      (Nat.add (fastMax 7 (Nat.add (fastMax Dc dH) 1)) 1) := by
  refine ⟨?_⟩; rw [fastMax_eq_max, fastMax_eq_max]; exact td_comp hc (hh p hp).le

theorem treeDepthOf_unary_of_eq_vec {h1 h2 : Pol → (BinaryTree × Pol) × Pol} {s : VecLogSummary} {dOut : ℕ}
    (heq : h1 = h2) (hh : ∀ q, VecLogPolLe q s → TreeDepthOf (h2 q) dOut) :
    ∀ q, VecLogPolLe q s → TreeDepthOf (h1 q) dOut := heq ▸ hh

end QL.MLKEMn256
