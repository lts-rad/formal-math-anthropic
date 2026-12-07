/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.DepthBoundaries
import Lean

/-!
# Compiled Bignum-Free `LogPolLe` & `Nat` Log-Bound Proof Producer (`PolEvalMeta`)

Produces kernel-verified, `let`-memoized, dead-binding-pruned proof terms for:
- `LogPolLe P ls` (all `Pol` constructors, `Pol.subst` via compositional `LogSubstLe`,
  `un_const.xcore.xdata`, `Ctx.Unary.ext.xdata`, `ite`/`dite`)
- `LogSubstLe σ w sσ` (all 6 substitution combinators in `QL.Pol`)
- `n ≤ 2 ^ e` (closed `Nat`s, arithmetic, `Nat.size`, `QL.leafCount`, `BinaryTree.size`,
  `Pol.flat.bits/deg`, `Pol.top`, `pol_val` list/E readouts)

Zero GMP bignums are ever materialized in meta or in the kernel.
-/

namespace QL.MLKEMn256

open QL QL.BinaryTree

/-! ## 1. `Nat` Log-Bound (`a ≤ 2 ^ e`) and `LogPolLe` Combinator Lemmas -/

theorem nat_le_pow_zero : (0 : ℕ) ≤ 2 ^ 0 := Nat.zero_le _

theorem nat_le_pow_mono {a e₁ e₂ : ℕ} (ha : a ≤ 2 ^ e₁) (hle : e₁ ≤ e₂) : a ≤ 2 ^ e₂ :=
  le_trans ha (Nat.pow_le_pow_right (by omega) hle)

theorem nat_add_le_pow {a b ea eb : ℕ} (ha : a ≤ 2 ^ ea) (hb : b ≤ 2 ^ eb) :
    a + b ≤ 2 ^ (Max.max ea eb + 1) :=
  le_trans (Nat.add_le_add ha hb) (two_pow_add_two_pow_le ea eb)

theorem nat_succ_le_pow {a ea : ℕ} (ha : a ≤ 2 ^ ea) :
    a + 1 ≤ 2 ^ (ea + 1) := by
  have h1 : 1 ≤ 2 ^ ea := Nat.one_le_two_pow
  rw [pow_succ]; omega

theorem nat_mul_le_pow {a b ea eb : ℕ} (ha : a ≤ 2 ^ ea) (hb : b ≤ 2 ^ eb) :
    a * b ≤ 2 ^ (ea + eb) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem nat_sub_le_pow {a b ea : ℕ} (ha : a ≤ 2 ^ ea) : a - b ≤ 2 ^ ea :=
  le_trans (Nat.sub_le a b) ha

theorem nat_div_le_pow {a b ea : ℕ} (ha : a ≤ 2 ^ ea) : a / b ≤ 2 ^ ea :=
  le_trans (Nat.div_le_self a b) ha

theorem nat_mod_le_pow {a b ea : ℕ} (ha : a ≤ 2 ^ ea) : a % b ≤ 2 ^ ea :=
  le_trans (Nat.mod_le a b) ha

theorem nat_max_le_pow {a b ea eb : ℕ} (ha : a ≤ 2 ^ ea) (hb : b ≤ 2 ^ eb) :
    Max.max a b ≤ 2 ^ Max.max ea eb :=
  max_le (nat_le_pow_mono ha (le_max_left _ _)) (nat_le_pow_mono hb (le_max_right _ _))

theorem nat_min_le_pow {a b ea eb : ℕ} (ha : a ≤ 2 ^ ea) (hb : b ≤ 2 ^ eb) :
    Min.min a b ≤ 2 ^ Min.min ea eb := by
  by_cases h : ea ≤ eb
  · rw [min_eq_left h]; exact le_trans (min_le_left a b) ha
  · rw [min_eq_right (le_of_not_ge h)]; exact le_trans (min_le_right a b) hb

theorem nat_pow_le_pow {a b ea : ℕ} (ha : a ≤ 2 ^ ea) : a ^ b ≤ 2 ^ (ea * b) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left ha b

theorem nat_two_pow_le_pow {b eb : ℕ} (hb : b ≤ eb) : 2 ^ b ≤ 2 ^ eb :=
  Nat.pow_le_pow_right (by omega) hb

theorem nat_size_le_pow {a ea : ℕ} (ha : a ≤ 2 ^ ea) : a.size ≤ 2 ^ (ea + 1).size :=
  le_trans (le_trans (Nat.size_le_size ha) (size_two_pow_le ea)) (nat_le_two_pow_size (ea + 1))

theorem nat_log2_le_pow {a ea : ℕ} (ha : a ≤ 2 ^ ea) : a.log2 ≤ 2 ^ (ea + 1).size := by
  have hlog : a.log2 ≤ a.size := by
    by_cases h : a = 0
    · subst h; simp
    · have h1 : 2 ^ a.log2 ≤ a := Nat.log2_self_le h
      have h2 : a < 2 ^ a.size := Nat.lt_size_self a
      have h3 : 2 ^ a.log2 < 2 ^ a.size := lt_of_le_of_lt h1 h2
      exact le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h3)
  exact le_trans hlog (nat_size_le_pow ha)

theorem nat_ite_le_pow {c : Prop} [Decidable c] {a b ea eb : ℕ}
    (ha : a ≤ 2 ^ ea) (hb : b ≤ 2 ^ eb) :
    (if c then a else b) ≤ 2 ^ Max.max ea eb := by
  split
  · exact nat_le_pow_mono ha (le_max_left _ _)
  · exact nat_le_pow_mono hb (le_max_right _ _)

theorem nat_dite_le_pow {c : Prop} [Decidable c] {a : c → ℕ} {b : ¬ c → ℕ} {ea eb : ℕ}
    (ha : ∀ h, a h ≤ 2 ^ ea) (hb : ∀ h, b h ≤ 2 ^ eb) :
    (dite c a b) ≤ 2 ^ Max.max ea eb := by
  split
  · exact nat_le_pow_mono (ha _) (le_max_left _ _)
  · exact nat_le_pow_mono (hb _) (le_max_right _ _)

theorem leafCount_nat_le_pow {n e : ℕ} (hn : n ≤ 2 ^ e) :
    QL.leafCount n ≤ 2 ^ (e + 2) := by
  have hd : treeDepth (QL.enc n) ≤ e + 2 :=
    td_enc_nat_of_size (le_trans (Nat.size_le_size hn) (size_two_pow_le e))
  exact treeSize_le_two_pow_of_depth hd

theorem leafCount_unaryNumber_mod64_le_pow (c : ℕ) :
    QL.leafCount (QL.UnaryNumber.mk (c % 64)) ≤ 2 ^ 63 := by
  have hd : treeDepth (QL.enc (QL.UnaryNumber.mk (c % 64))) ≤ 63 :=
    td_enc_unaryNumber_of_le (by dsimp; omega)
  exact treeSize_le_two_pow_of_depth hd

theorem leafCount_pol_val_list_le_pow (d : Pol) {ls : LogSummary} (hs : LogPolLe d ls) :
    QL.leafCount (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map pol_spread t.monos)) d.tiers) ≤
      2 ^ (ls.tiers + max 19 (max (ls.eb + 4) (ls.count + ls.ed + 14))) :=
  treeSize_le_two_pow_of_depth (td_enc_pol_val_list_log d hs pol_spread (fun a ha => pol_spread_le a ha))

theorem pol_val_E_le_pow (d : Pol) {ls : LogSummary} (hs : LogPolLe d ls) :
    List.foldr max 0 (List.map (fun t => max t.factor.exp t.deg) d.tiers) ≤
      2 ^ Max.max ls.eb (ls.width.size + ls.ed) := by
  have h1 := TightPolLe.pol_val_E_le hs.1
  have hwd : ls.width * 2 ^ ls.ed ≤ 2 ^ (ls.width.size + ls.ed) := nat_mul_two_pow_le ls.width ls.ed
  refine le_trans h1 (max_le ?_ ?_)
  · exact Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  · exact le_trans hwd (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

theorem pol_flat_top_degAt_le_pow (d : Pol) (j : ℕ) {ls : LogSummary} (hs : LogPolLe d ls) :
    d.flat.top (fun x => x.degAt j) ≤ 2 ^ (ls.width.size + ls.ed) :=
  le_trans (tier_top_degAt_le_deg d.flat j) hs.flat_deg_le_pow

theorem const_Ca_le_pow : QL.Const.Ca ≤ 2 ^ 880 := by
  unfold QL.Const.Ca
  have h : 23 * QL.Const.Cc + 6 = 880 := by decide
  rw [h]

@[reducible] def logUnaryExtStep (H : LogSummary → ℕ) (ls : LogSummary) : ℕ :=
  max (H (lExtArgCap ls)) (ls.ed + 105) + 200

@[reducible] def logUnaryConsStep (H : LogSummary → ℕ) (ls : LogSummary) : ℕ :=
  let s := lConsSelfCap ls
  max (H (lExtArgCap s)) (s.ed + 105) + 212

theorem treeDepth_unary_ext_step
    (h : Pol → (BinaryTree × Pol) × Pol) (H : LogSummary → ℕ)
    (hh : ∀ q lq, LogPolLe q lq → treeDepth (h q).1.1 ≤ H lq)
    (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    treeDepth (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p).1.1 ≤
      logUnaryExtStep H ls :=
  treeDepth_unary_ext_log_le h H hh p hp

theorem treeDepth_unary_cons_step
    (h : Pol → (BinaryTree × Pol) × Pol) (H : LogSummary → ℕ)
    (hh : ∀ q lq, LogPolLe q lq → treeDepth (h q).1.1 ≤ H lq)
    (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    treeDepth (QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata h p).1.1 ≤
      logUnaryConsStep H ls :=
  treeDepth_unary_cons_log_le h H hh p hp

theorem td_enc_nat_of_le_pow {n e : ℕ} (h : n ≤ 2 ^ e) :
    treeDepth (QL.enc n) ≤ e + 2 :=
  td_enc_nat_of_size (le_trans (Nat.size_le_size h) (size_two_pow_le e))

theorem td_enc_pol_val_list_spread_log (d : Pol) {ls : LogSummary} (hs : LogPolLe d ls) :
    treeDepth (QL.enc (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map pol_spread t.monos)) d.tiers)) ≤
      ls.tiers + max 19 (max (ls.eb + 4) (ls.count + ls.ed + 14)) :=
  td_enc_pol_val_list_log d hs pol_spread (fun a ha => pol_spread_le a ha)

@[reducible] def logUnaryPolyULeStep (Dc : ℕ) (H : LogSummary → ℕ) (ls : LogSummary) : ℕ :=
  max 7 (max Dc (H ls) + 1) + 1

theorem treeDepth_unary_polyU_le_step
    (h : Pol → (BinaryTree × Pol) × Pol) (c : (BinaryTree × Pol) × (ℕ → Pol × Pol))
    (Dc : ℕ) (H : LogSummary → ℕ)
    (hc : treeDepth c.1.1 ≤ Dc)
    (hh : ∀ q lq, LogPolLe q lq → treeDepth (h q).1.1 ≤ H lq)
    (p : Pol) {ls : LogSummary} (hp : LogPolLe p ls) :
    treeDepth (QL.Named.Library.Poly.QL.PolyU.le.xdata (h p) c).1.1 ≤
      logUnaryPolyULeStep Dc H ls :=
  td_comp hc (hh p ls hp)

/-! ## 2. Additional `LogPolLe` Helpers & Branch Combinators -/

theorem LogPolLe.of_one_1_nil : LogPolLe (Pol.one 1 []) ⟨0, 0, 0, 0, 1⟩ :=
  LogPolLe.of_one factor_one_lead_lt (by decide) (by simp) (fun _ h => by cases h)

theorem LogPolLe.of_one_above_log {n e en ee : ℕ} (hn : n ≤ 2 ^ en) (he : e ≤ 2 ^ ee) :
    LogPolLe (Pol.one (Factor.above n e) []) ⟨Max.max (en + 3).size ee + 1, 0, 0, 0, 1⟩ := by
  refine LogPolLe.of_one (factor_above_lead_lt n e) ?_ (by simp) (fun _ h => by cases h)
  have h1 := factor_bits_above_le n e
  have hsz : n.size + 2 ≤ 2 ^ (en + 3).size := by
    have hns : n.size ≤ en + 1 := le_trans (Nat.size_le_size hn) (size_two_pow_le en)
    exact le_trans (by omega : n.size + 2 ≤ en + 3) (nat_le_two_pow_size (en + 3))
  have hsum := two_pow_add_two_pow_le (en + 3).size ee
  omega

theorem factor_bits_above_log {n e en ee : ℕ} (hn : n ≤ 2 ^ en) (he : e ≤ 2 ^ ee) :
    (Factor.above n e).bits ≤ 2 ^ (Max.max (en + 3).size ee + 1) := by
  have h1 := factor_bits_above_le n e
  have hsz : n.size + 2 ≤ 2 ^ (en + 3).size := by
    have hns : n.size ≤ en + 1 := le_trans (Nat.size_le_size hn) (size_two_pow_le en)
    exact le_trans (by omega : n.size + 2 ≤ en + 3) (nat_le_two_pow_size (en + 3))
  have hsum := two_pow_add_two_pow_le (en + 3).size ee
  omega

theorem factor_bits_one_le : (1 : Factor).bits ≤ 2 ^ 0 := by decide

theorem factor_bits_mk_log {l e el ee : ℕ} (hl : l ≤ 2 ^ el) (he : e ≤ 2 ^ ee) :
    (Factor.mk l e).bits ≤ 2 ^ (Max.max (el + 1).size ee + 1) := by
  unfold Factor.bits; dsimp only
  have hls : l.size ≤ 2 ^ (el + 1).size := nat_size_le_pow hl
  have hsum := two_pow_add_two_pow_le (el + 1).size ee
  omega

theorem LogPolLe.of_one_general {c : Factor} {A : List Monomial} {eb w ed m : ℕ}
    (hlead : c.lead < 2 ^ 16) (hb : c.bits ≤ 2 ^ eb)
    (hm : A.length ≤ m)
    (hA : (A.all fun a => decide (a.length ≤ w) && a.all fun p => decide (p.deg ≤ 2 ^ ed)) = true) :
    LogPolLe (Pol.one c A) ⟨eb, w, ed, m, 1⟩ := by
  refine LogPolLe.of_one hlead hb hm fun a ha => ?_
  rw [List.all_eq_true] at hA
  have ha' := hA a ha
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha'
  exact ⟨ha'.1, fun p hp => of_decide_eq_true (ha'.2 p hp)⟩

theorem LogPolLe.of_self_fst (k : ℕ) : LogPolLe (Pol.self k).1 ⟨0, k + 2, 0, 1, 1⟩ :=
  (LogSubstLe.of_self (k + 1) k (Nat.lt_succ_self k)).1

theorem LogPolLe.of_self_snd (k : ℕ) : LogPolLe (Pol.self k).2 ⟨0, k + 2, 0, 1, 1⟩ :=
  (LogSubstLe.of_self (k + 1) k (Nat.lt_succ_self k)).2

theorem LogPolLe.of_dite {c : Prop} [Decidable c] {P : c → Pol} {Q : ¬ c → Pol} {s t : LogSummary}
    (hP : ∀ h, LogPolLe (P h) s) (hQ : ∀ h, LogPolLe (Q h) t) :
    LogPolLe (dite c P Q) (LogSummary.max s t) := by
  split
  · exact (hP _).mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  · exact (hQ _).mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

@[reducible] def unConstBr0 (c : ℕ) : (BinaryTree × Pol) × Pol :=
  QL.Named.Library.Poly.QL.Poly.const.xdata (QL.UnaryNumber.mk (c % 64))

@[reducible] def unConstBr1 (c : ℕ) : (BinaryTree × Pol) × Pol :=
  QL.Named.Library.Poly.QL.PolyU.of_bd.xdata
    (QL.Named.Library.Poly.QL.Poly.const.xdata c)
    (QL.Named.Library.Poly.QL.PBd.const.xdata c)

theorem LogPolLe.of_un_const_12 (c : ℕ) {s0 s1 : LogSummary}
    (h0 : LogPolLe (unConstBr0 c).1.2 s0)
    (h1 : LogPolLe (unConstBr1 c).1.2 s1) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata c).1.2 (LogSummary.max s0 s1) := by
  change LogPolLe (Nat.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (unConstBr0 c) (fun _ _ => unConstBr1 c) (min (c / 64) 1)).1.2 _
  have hle : min (c / 64) 1 ≤ 1 := Nat.min_le_right _ _
  cases h : min (c / 64) 1 with
  | zero => exact h0.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  | succ k =>
    cases k with
    | zero => exact h1.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    | succ _ => omega

theorem LogPolLe.of_un_const_2 (c : ℕ) {s0 s1 : LogSummary}
    (h0 : LogPolLe (unConstBr0 c).2 s0)
    (h1 : LogPolLe (unConstBr1 c).2 s1) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata c).2 (LogSummary.max s0 s1) := by
  change LogPolLe (Nat.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (unConstBr0 c) (fun _ _ => unConstBr1 c) (min (c / 64) 1)).2 _
  have hle : min (c / 64) 1 ≤ 1 := Nat.min_le_right _ _
  cases h : min (c / 64) 1 with
  | zero => exact h0.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  | succ k =>
    cases k with
    | zero => exact h1.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    | succ _ => omega

/-- The two branches of `Ctx.Unary.ext.xdata h p` factored out cleanly so `PolEvalMeta` can bound
either `.1.2` or `.2` branch-wise without duplicating the large body expression. -/
@[reducible] def unaryExtInl (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) : (BinaryTree × Pol) × Pol :=
  QL.Named.Library.Poly.QL.Poly.weaken.xdata
    (h ((p.side Tier.low).add ((p.side Tier.high).add (Pol.one (Factor.above (1 + 1) 0) []))))

@[reducible] def unaryExtInr (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) : (BinaryTree × Pol) × Pol :=
  QL.Named.Library.Poly.QL.Poly.resize.xdata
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
    (QL.Named.Library.Poly.QL.PBd.add.xdata
      (QL.Named.Library.Poly.QL.PBd.weaken.xdata (h (p.side Tier.low)).2)
      (QL.Named.Library.Poly.QL.PBd.add.xdata
        (QL.Named.Library.Poly.QL.PBd.succ_mul.xdata
          (QL.Named.Library.Poly.QL.PBd.succ_pow.xdata
            QL.Named.Library.Poly.QL.PBd.var.xdata (p.top fun x => (x.headD 0).deg))
          (QL.Named.Library.Poly.QL.PBd.weaken.xdata (h (p.side Tier.high)).2))
        (QL.Named.Library.Poly.QL.PBd.const.xdata 2)))

theorem LogPolLe.of_unary_ext_12 (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {s0 s1 : LogSummary}
    (h0 : LogPolLe (unaryExtInl h p).1.2 s0)
    (h1 : LogPolLe (unaryExtInr h p).1.2 s1) :
    LogPolLe (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p).1.2 (LogSummary.max s0 s1) := by
  change LogPolLe (PSum.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (fun _ => unaryExtInl h p) (fun _ => unaryExtInr h p)
    (if unread : (p.top fun x => (x.headD 0).deg) = 0 then PSum.inl unread else PSum.inr unread)).1.2 _
  split
  · exact h0.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  · exact h1.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

theorem LogPolLe.of_unary_ext_2 (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {s0 s1 : LogSummary}
    (h0 : LogPolLe (unaryExtInl h p).2 s0)
    (h1 : LogPolLe (unaryExtInr h p).2 s1) :
    LogPolLe (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p).2 (LogSummary.max s0 s1) := by
  change LogPolLe (PSum.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (fun _ => unaryExtInl h p) (fun _ => unaryExtInr h p)
    (if unread : (p.top fun x => (x.headD 0).deg) = 0 then PSum.inl unread else PSum.inr unread)).2 _
  split
  · exact h0.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  · exact h1.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

/-! ## 3. Compiled Proof-Producing Engine (`PolEvalMeta`) -/

namespace PolEvalMeta

open Lean Meta DepthCoreMeta

structure State where
  fvarDef        : Std.HashMap FVarId (Expr × Expr) := {}
  valToFVar      : Std.HashMap Expr Expr := {}
  entries        : Array LetEntry := #[]
  polCache       : Std.HashMap Expr (LogSummary × Expr) := {}
  pairCache      : Std.HashMap Expr (LogSummary × Expr) := {}
  substCache     : Std.HashMap (Expr × Nat) (LogSummary × Expr) := {}
  natCache       : Std.HashMap Expr (Nat × Expr) := {}
  whnfCache      : Std.HashMap Expr Expr := {}
  depthCache     : Std.HashMap Expr (DepthCoreMeta.Bound × Expr) := {}
  depthWhnfCache : Std.HashMap Expr Expr := {}
  active         : Std.HashSet Expr := {}
  nextValId      : Nat := 0
  nextPfId       : Nat := 0
  polNodes       : Nat := 0
  substNodes     : Nat := 0
  natNodes       : Nat := 0
  depthCalls     : Nat := 0
  syncedD        : Nat := 0
  fuel           : Nat := 20000000
  extraStopPol   : Name → Bool := fun _ => false

abbrev PolM := StateRefT State MetaM

def mkLogSummaryExpr (ls : LogSummary) : Expr :=
  mkApp5 (mkConst ``LogSummary.mk)
    (mkNatLit ls.eb) (mkNatLit ls.width) (mkNatLit ls.ed)
    (mkNatLit ls.count) (mkNatLit ls.tiers)

/-- Canonical `Nat.pow 2 e` expression (defeq to `2 ^ e`). -/
def mkNatPow2 (e : Nat) : Expr :=
  mkApp2 (mkConst ``Nat.pow) (mkNatLit 2) (mkNatLit e)

def mkNatLePowType (a : Expr) (e : Nat) : Expr :=
  mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) a (mkNatPow2 e)

def mkLogPolLeType (p : Expr) (ls : LogSummary) : Expr :=
  mkApp2 (mkConst ``LogPolLe) p (mkLogSummaryExpr ls)

def mkLogSubstLeType (σ : Expr) (w : Nat) (sσ : LogSummary) : Expr :=
  mkApp3 (mkConst ``LogSubstLe) σ (mkNatLit w) (mkLogSummaryExpr sσ)

def internVal (ty v : Expr) : PolM Expr := do
  let v := v.consumeMData
  if isSmallAtom v then return v
  if let some fv := (← get).valToFVar[v]? then return fv
  let fid ← mkFreshFVarId
  let idx := (← get).nextValId
  let nm := Name.mkSimple s!"_pv_{idx}"
  let fv := mkFVar fid
  modify fun s => { s with
    fvarDef := s.fvarDef.insert fid (ty, v)
    valToFVar := s.valToFVar.insert v fv
    entries := s.entries.push { fvar := fid, name := nm, type := ty, val := v }
    nextValId := idx + 1 }
  return fv

def emitPolProof (p : Expr) (ls : LogSummary) (pf : Expr) : PolM (LogSummary × Expr) := do
  let st ← get
  let idx := st.nextPfId
  let nm := Name.mkSimple s!"_hp_{idx}"
  let ty := mkLogPolLeType p ls
  let fid ← mkFreshFVarId
  let fv := mkFVar fid
  modify fun s => { s with
    polCache := s.polCache.insert p (ls, fv)
    entries := s.entries.push { fvar := fid, name := nm, type := ty, val := pf }
    nextPfId := idx + 1 }
  return (ls, fv)

def emitPairProof (x : Expr) (ls : LogSummary) (pf : Expr) : PolM (LogSummary × Expr) := do
  let st ← get
  let idx := st.nextPfId
  let nm := Name.mkSimple s!"_hq_{idx}"
  let ty := mkApp2 (mkConst ``And)
    (mkLogPolLeType (.proj ``Prod 1 (.proj ``Prod 0 x)) ls)
    (mkLogPolLeType (.proj ``Prod 1 x) ls)
  let fid ← mkFreshFVarId
  let fv := mkFVar fid
  modify fun s => { s with
    pairCache := s.pairCache.insert x (ls, fv)
    entries := s.entries.push { fvar := fid, name := nm, type := ty, val := pf }
    nextPfId := idx + 1 }
  return (ls, fv)

def emitSubstProof (σ : Expr) (w : Nat) (sσ : LogSummary) (pf : Expr) : PolM (LogSummary × Expr) := do
  let st ← get
  let idx := st.nextPfId
  let nm := Name.mkSimple s!"_hs_{idx}"
  let ty := mkLogSubstLeType σ w sσ
  let fid ← mkFreshFVarId
  let fv := mkFVar fid
  modify fun s => { s with
    substCache := s.substCache.insert (σ, w) (sσ, fv)
    entries := s.entries.push { fvar := fid, name := nm, type := ty, val := pf }
    nextPfId := idx + 1 }
  return (sσ, fv)

def emitNatProof (a : Expr) (e : Nat) (pf : Expr) : PolM (Nat × Expr) := do
  let st ← get
  let idx := st.nextPfId
  let nm := Name.mkSimple s!"_hn_{idx}"
  let ty := mkNatLePowType a e
  let fid ← mkFreshFVarId
  let fv := mkFVar fid
  modify fun s => { s with
    natCache := s.natCache.insert a (e, fv)
    entries := s.entries.push { fvar := fid, name := nm, type := ty, val := pf }
    nextPfId := idx + 1 }
  return (e, fv)

def cbnHeadBeta (fn : Expr) (args : Array Expr) : PolM Expr := do
  let mut cur := fn
  let mut doms : Array Expr := #[]
  let mut i := 0
  while i < args.size && cur.isLambda do
    doms := doms.push cur.bindingDomain!
    cur := cur.bindingBody!
    i := i + 1
  let k := doms.size
  let mut subst : Array Expr := #[]
  for j in [:k] do
    let arg := args[j]!
    let bIdx := k - 1 - j
    if isSmallAtom arg || DepthCoreMeta.usesBVarAtMostOnce bIdx cur then
      subst := subst.push arg
    else
      let dom := doms[j]!.instantiateRev subst
      let fv ← internVal dom arg
      subst := subst.push fv
  return mkAppN (cur.instantiateRev subst) (args.extract k args.size)

/-- Resolve `fvarDef` with DAG memoization and a node budget (never blows up exponentially on shared DAGs!). -/
partial def expandSynth (fuel : Nat) (e : Expr) : PolM Expr := do
  let fvarDef := (← get).fvarDef
  let rec go (d : Nat) (x : Expr) : StateM (Std.HashMap Expr Expr × Nat) Expr := do
    if d == 0 || !x.hasFVar then return x
    let (memo, rem) ← get
    if rem == 0 then return x
    if let some r := memo[x]? then return r
    set (memo, rem - 1)
    let r ← match x with
      | .fvar fid =>
        match fvarDef[fid]? with
        | some (_, v) => go (d - 1) v
        | none => pure x
      | .app f a => pure (.app (← go (d - 1) f) (← go (d - 1) a))
      | .proj s i y => pure (.proj s i (← go (d - 1) y))
      | .mdata _ b => go d b
      | _ => pure x
    modify fun (m, rem') => (m.insert x r, rem')
    return r
  return (go fuel e).run' ({}, 4000)

def stopPol (nm : Name) : Bool :=
  nm == ``QL.Pol.add || nm == ``QL.Pol.mul || nm == ``QL.Pol.max || nm == ``QL.Pol.min ||
  nm == ``QL.Pol.shift || nm == ``QL.Pol.pow || nm == ``QL.Pol.power || nm == ``QL.Pol.lg ||
  nm == ``QL.Pol.one || nm == ``QL.Pol.subst || nm == ``QL.Pol.sumHead || nm == ``QL.Pol.side ||
  nm == ``QL.Pol.collapse || nm == ``QL.Pol.flat || nm == ``QL.Pol.top ||
  nm == ``QL.Pol.self || nm == ``QL.Pol.cons || nm == ``QL.Pol.consWith || nm == ``QL.Pol.recall ||
  nm == `QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata ||
  nm == `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata ||
  nm == ``Prod.mk || nm == ``ite || nm == ``dite

partial def peelNamedProj? (e : Expr) (expose : Expr → PolM Expr) : PolM (Option Expr) := do
  let some f := e.getAppFn.constName? | return none
  let some p ← getProjectionFnInfo? f | return none
  if p.fromClass then return none
  let args := e.getAppArgs
  let some major := args[p.numParams]? | return none
  let v ← expose major
  unless v.getAppFn.isConstOf p.ctorName do return none
  let some field ← projectCore? v p.i | return none
  return some (mkAppN field (args.extract (p.numParams + 1) args.size))

partial def whnfPol (e : Expr) : PolM Expr := do
  let st ← get
  if let some r := st.whnfCache[e]? then return r
  if st.active.contains e || st.fuel == 0 then return e
  modify fun s => { s with fuel := s.fuel - 1, active := s.active.insert e }
  let r ← do
    if let some r1 ← peelNamedProj? e whnfPol then
      whnfPol r1
    else match e with
      | .letE _ ty v b _ =>
        if isSmallAtom v || DepthCoreMeta.usesBVarAtMostOnce 0 b then
          whnfPol (b.instantiate1 v)
        else
          let fv ← internVal ty v
          whnfPol (b.instantiate1 fv)
      | .mdata _ b => whnfPol b
      | .fvar fid =>
        match (← get).fvarDef[fid]? with
        | some (_, v) => whnfPol v
        | none => return e
      | .proj sn idx s =>
        let sv ← whnfPol s
        match (← getEnv).find? sn with
        | some (.inductInfo ind) =>
          match ind.ctors with
          | [ctor] =>
            if sv.getAppFn.isConstOf ctor then
              let args := sv.getAppArgs
              let i := ind.numParams + idx
              if h : i < args.size then whnfPol args[i] else return .proj sn idx sv
            else return .proj sn idx sv
          | _ => return .proj sn idx sv
        | _ => return .proj sn idx sv
      | _ =>
        let fn := e.getAppFn
        let args := e.getAppArgs
        match fn with
        | .lam .. =>
          if args.size > 0 then
            let r ← cbnHeadBeta fn args
            if r != e then whnfPol r else return e
          else return e
        | .fvar fid =>
          match (← get).fvarDef[fid]? with
          | some (_, v) =>
            let fn' ← whnfPol v
            if fn' != v || fn' != fn then
              if fn'.isLambda && args.size > 0 then whnfPol (← cbnHeadBeta fn' args)
              else whnfPol (mkAppN fn' args)
            else return e
          | none => return e
        | .const nm lvls =>
          if stopPol nm || (← get).extraStopPol nm then return e
          else if nm == ``Prod.rec && args.size >= 5 then
            let f := args[3]!
            let pv ← whnfPol args[4]!
            let (a, b) :=
              if pv.getAppFn.isConstOf ``Prod.mk && pv.getAppNumArgs == 4 then
                (pv.getAppArgs[2]!, pv.getAppArgs[3]!)
              else
                (.proj ``Prod 0 pv, .proj ``Prod 1 pv)
            let next ← if f.isLambda then cbnHeadBeta f (#[a, b] ++ args.extract 5 args.size)
              else pure (mkAppN (mkApp2 f a b) (args.extract 5 args.size))
            whnfPol next
          else if nm == ``Prod.casesOn && args.size >= 5 then
            let pv ← whnfPol args[3]!
            let f := args[4]!
            let (a, b) :=
              if pv.getAppFn.isConstOf ``Prod.mk && pv.getAppNumArgs == 4 then
                (pv.getAppArgs[2]!, pv.getAppArgs[3]!)
              else
                (.proj ``Prod 0 pv, .proj ``Prod 1 pv)
            let next ← if f.isLambda then cbnHeadBeta f (#[a, b] ++ args.extract 5 args.size)
              else pure (mkAppN (mkApp2 f a b) (args.extract 5 args.size))
            whnfPol next
          else if nm == ``Thunk.get && args.size >= 2 then
            let tv ← whnfPol args[1]!
            let tfn := tv.getAppFn
            let targs := tv.getAppArgs
            if tfn.isConstOf ``Thunk.mk && targs.size == 2 then
              whnfPol (mkAppN (mkApp targs[1]! (mkConst ``Unit.unit)) args[2:])
            else if tfn.isConstOf ``Thunk.pure && targs.size == 2 then
              whnfPol (mkAppN targs[1]! args[2:])
            else return e
          else if nm == ``QL.Named.keep && args.size >= 2 then
            whnfPol (mkAppN args[1]! args[2:])
          else if nm == ``QL.Named.memo && args.size >= 4 then
            whnfPol (mkAppN (mkApp args[3]! (mkConst ``Unit.unit)) args[4:])
          else if nm == ``QL.Named.remember && args.size >= 3 then
            let f := args[2]!
            let fTy := mkForall `x .default args[0]! args[1]!
            let p := mkApp4 (mkConst ``Prod.mk [0, 0]) fTy (mkConst ``Unit) f (mkConst ``Unit.unit)
            whnfPol (mkAppN p args[3:])
          else if nm == ``QL.MLKEMn256.unaryExtInl || nm == ``QL.MLKEMn256.unaryExtInr ||
                  nm == ``QL.MLKEMn256.unConstBr0 || nm == ``QL.MLKEMn256.unConstBr1 then
            match (← getEnv).find? nm with
            | some (.defnInfo info) =>
              let body := info.value.instantiateLevelParams info.levelParams lvls
              if body.isLambda && args.size > 0 then whnfPol (← cbnHeadBeta body args)
              else whnfPol (mkAppN body args)
            | _ => return e
          else if !(← mustStayLeaf nm) && isAdminDef nm then
            match (← getEnv).find? nm with
            | some (.defnInfo info) =>
              let body := info.value.instantiateLevelParams info.levelParams lvls
              if body.isLambda && args.size > 0 then whnfPol (← cbnHeadBeta body args)
              else whnfPol (mkAppN body args)
            | _ => return e
          else return e
        | _ =>
          if fn == e then return e
          let fn' ← whnfPol fn
          if fn' != fn then
            if fn'.isLambda && args.size > 0 then whnfPol (← cbnHeadBeta fn' args)
            else whnfPol (mkAppN fn' args)
          else return e
  modify fun s => { s with whnfCache := s.whnfCache.insert e r, active := s.active.erase e }
  return r

def matchProdProj? (e : Expr) : Option (Nat × Expr) :=
  match e.consumeMData with
  | .proj ``Prod i x => some (i, x)
  | _ =>
    let fn := e.consumeMData.getAppFn
    let args := e.consumeMData.getAppArgs
    if fn.isConstOf ``Prod.fst && args.size == 3 then some (0, args[2]!)
    else if fn.isConstOf ``Prod.snd && args.size == 3 then some (1, args[2]!)
    else none

/-- Prove `n ≤ 2 ^ e` for concrete `Nat` literals `n, e` via GMP `Nat.decLe` (when `e ≤ 64`) or
`Nat.le_of_lt (Nat.lt_size_self n)` (when `e = n.size`). -/
def mkNatLitLePow2Proof (n e : Nat) : Expr :=
  if n == 0 && e == 0 then
    mkConst ``nat_le_pow_zero
  else
    -- `n ≤ 2 ^ e` via `of_decide_eq_true (Nat.decLe n (Nat.pow 2 e)) rfl`
    -- Since `n` is a source literal (`n < 2^64`), `2 ^ e` is a single machine word!
    let rhs := mkNatPow2 e
    let pProp := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) (mkNatLit n) rhs
    let decInst := mkApp2 (mkConst ``Nat.decLe) (mkNatLit n) rhs
    mkApp3 (mkConst ``of_decide_eq_true) pProp decInst
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))

/-- Evaluate a small closed `Nat` expression (guaranteed free of `Pol`/`Tier`/`fvar`/`.xdata`). -/
def evalSmallClosedNat? (e : Expr) : PolM (Option Nat) := do
  let e' ← expandSynth 128 (← whnfPol e)
  if let some n := natLit? e' then return some n
  let bad := e'.find? fun sub =>
    match sub with
    | .const nm _ =>
      let s := nm.toString
      s.startsWith "QL.Pol." || s.startsWith "QL.Tier." || s.endsWith ".xdata" || s.endsWith ".xcore"
    | .fvar _ => true
    | _ => false
  if bad.isSome then return none
  let r1 ← tryCatchRuntimeEx
    (withHeartbeatBudget 50000 <|
      withTransparency .default (Meta.reduce e' (explicitOnly := false) (skipProofs := true)))
    (fun _ => pure (mkConst ``Unit.unit))
  if let some n := natLit? r1 then return some n
  let r2 ← tryCatchRuntimeEx
    (withHeartbeatBudget 50000 <|
      withTransparency .all (Meta.reduce e' (explicitOnly := false) (skipProofs := true)))
    (fun _ => pure (mkConst ``Unit.unit))
  return natLit? r2

/-- Match `e` as `List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map pol_spread t.monos)) d.tiers`
and return `some d`. -/
def matchPolValList? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf ``List.map && e.getAppNumArgs == 4 then
    let xs := e.getAppArgs[3]!.consumeMData
    if xs.getAppFn.isConstOf ``QL.Pol.tiers && xs.getAppNumArgs == 1 then
      -- Check the mapping function mentions `spread`
      let f := e.getAppArgs[2]!
      let hasSpread := (f.find? fun sub =>
        match sub with
        | .const nm _ => nm.toString.endsWith ".spread"
        | _ => false).isSome
      if hasSpread then some xs.getAppArgs[0]! else none
    else none
  else none

/-- Match `e` as `List.foldr max 0 (List.map (fun t => max t.factor.exp t.deg) d.tiers)` and return `some d`. -/
def matchPolValE? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf ``List.foldr && e.getAppNumArgs == 5 then
    let xs := e.getAppArgs[4]!.consumeMData
    if xs.getAppFn.isConstOf ``List.map && xs.getAppNumArgs == 4 then
      let ys := xs.getAppArgs[3]!.consumeMData
      if ys.getAppFn.isConstOf ``QL.Pol.tiers && ys.getAppNumArgs == 1 then
        let f := xs.getAppArgs[2]!
        let hasExp := (f.find? fun sub =>
          match sub with
          | .const nm _ => nm == ``QL.Factor.exp
          | _ => false).isSome
        if hasExp then some ys.getAppArgs[0]! else none
      else none
    else none
  else none

def unaryDgsParsName : Name :=
  Name.mkStr (Name.mkStr (Name.mkStr
    (Name.mkNum `QL.Named.Shared.Reports.QL.priv.QL.P01.Dense.Gauss 0) "QL") "unary_dgsPars") "xdata"

def boundaryStop (nm : Name) : Bool :=
  nm == `QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata ||
  nm == `QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata ||
  nm == `QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata ||
  nm == `QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata ||
  nm == `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata ||
  nm == `QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata ||
  nm == `QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata ||
  nm == unaryDgsParsName

/-- Run a `PolM` action transferring single-owner (refcount-1) ownership of `fvarDef`, `valToFVar`,
`depthCache`, and `whnfCache` between `DepthCoreMeta.M` and `PolM` with ZERO HashMap copies! -/
def runPolInDepth {α : Type} (polRef : IO.Ref PolEvalMeta.State) (act : PolM α) : DepthCoreMeta.M α := do
  let stD ← get
  set ({} : DepthCoreMeta.State)
  let fvarDefD := stD.fvarDef
  let valToFVarD := stD.valToFVar
  let nextValIdD := stD.nextValId
  let dCache := stD.depthCache
  let dWhnf := stD.whnfCache
  let stD_light : DepthCoreMeta.State :=
    { stD with fvarDef := {}, valToFVar := {}, depthCache := {}, whnfCache := {} }
  let stP0 ← polRef.get
  polRef.set {}
  let (res, stP1) ← act.run { stP0 with
    entries := #[],
    fvarDef := fvarDefD,
    valToFVar := valToFVarD,
    nextValId := nextValIdD,
    depthCache := dCache,
    depthWhnfCache := dWhnf }
  let newEntries := stP1.entries
  let fvarDefOut := stP1.fvarDef
  let valToFVarOut := stP1.valToFVar
  let nextValIdOut := stP1.nextValId
  let dCacheOut := stP1.depthCache
  let dWhnfOut := stP1.depthWhnfCache
  polRef.set { stP1 with entries := #[], fvarDef := {}, valToFVar := {}, depthCache := {}, depthWhnfCache := {} }
  set { stD_light with
    entries := if newEntries.isEmpty then stD_light.entries else stD_light.entries ++ newEntries,
    fvarDef := fvarDefOut,
    valToFVar := valToFVarOut,
    nextValId := nextValIdOut,
    depthCache := dCacheOut,
    whnfCache := dWhnfOut }
  return res

/-- Optional hook invoked by `proveLogPol` when it encounters a `.2` or `.1.2` projection
of a `(BinaryTree × Pol) × Pol` expression (e.g., `Ctx.Unary.*`, `pol_val.xcore`, `un_const.xcore`,
`un_pow.xcore`). Returns `some (ls, hPair)` where `hPair : LogPolLe x.1.2 ls ∧ LogPolLe x.2 ls`. -/
initialize pairHookRef : IO.Ref (Expr → PolM (Option (LogSummary × Expr))) ←
  IO.mkRef (fun _ => pure none)

mutual

/-- Run `DepthCoreMeta.proveDepthCore` with the full boundary hook from inside `PolM`,
sharing `depthCache`, `depthWhnfCache`, and `entries` in topological order. -/
partial def runDepthInPol (t : Expr) : PolM (Nat × Expr) := do
  let stP0 ← get
  if let some (.const d, pf) := stP0.depthCache[t]? then
    return (d, pf)
  let dc := stP0.depthCalls + 1
  if dc ≤ 10 || dc % 500 == 0 then
    traceLog s!"[runDepthInPol #{dc}] polNodes={stP0.polNodes} depthCache={stP0.depthCache.size} head={t.getAppFn}"
  let oldEntries := stP0.entries
  let dCache := stP0.depthCache
  let dWhnf := stP0.depthWhnfCache
  let fDef := stP0.fvarDef
  let v2f := stP0.valToFVar
  let nextV := stP0.nextValId
  set ({} : PolEvalMeta.State)
  let polRef ← IO.mkRef { stP0 with
    entries := #[],
    fvarDef := {},
    valToFVar := {},
    depthCache := {},
    depthWhnfCache := {},
    depthCalls := dc,
    extraStopPol := stP0.extraStopPol }
  let ((b, pfD), stD) ← (DepthCoreMeta.proveDepthCore boundaryStop (fullBoundaryHook polRef) t).run
    { fvarDef := fDef,
      valToFVar := v2f,
      nextValId := nextV,
      depthCache := dCache,
      whnfCache := dWhnf }
  let stP1 ← polRef.get
  polRef.set {}
  set { stP1 with
    entries := oldEntries ++ stD.entries,
    fvarDef := stD.fvarDef,
    valToFVar := stD.valToFVar,
    nextValId := stD.nextValId,
    depthCache := stD.depthCache,
    depthWhnfCache := stD.whnfCache }
  match b with
  | .const d => return (d, pfD)
  | .param _ => throwError "runDepthInPol: unexpected param depth for {t}"

/-- Build `(H_fn, H_expr, hh_expr)` for a `Ctx.Unary` stack `h : Pol → (BinaryTree × Pol) × Pol`. -/
partial def buildUnaryStack (polRef : IO.Ref PolEvalMeta.State) (h : Expr) :
    DepthCoreMeta.M ((LogSummary → Nat) × Expr × Expr) := do
  let hv ← whnfCBN boundaryStop h
  let fn := hv.getAppFn
  let args := hv.getAppArgs
  if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata && args.size == 1 then
    let d0 := args[0]!
    let (b0, pf0) ← proveDepthCore boundaryStop (fullBoundaryHook polRef) (.proj ``Prod 0 (.proj ``Prod 0 d0))
    let d0Val ← match b0 with
      | .const d => pure d
      | .param _ => throwError "buildUnaryStack: unexpected param bound for of_sz"
    let hFn := logUnaryOfSzBound d0Val
    let hExpr := mkApp (mkConst ``logUnaryOfSzBound) (mkNatLit d0Val)
    let hhExpr :=
      mkLambda `q .default (mkConst ``QL.Pol) <|
      mkLambda `lq .default (mkConst ``LogSummary) <|
      mkLambda `hq .default (mkApp2 (mkConst ``LogPolLe) (mkBVar 1) (mkBVar 0)) <|
      mkApp6 (mkConst ``treeDepth_unary_of_sz_log_le) d0 (mkBVar 2) (mkNatLit d0Val) (mkBVar 1) pf0 (mkBVar 0)
    return (hFn, hExpr, hhExpr)
  else if fn.isConstOf unaryDgsParsName && args.size == 0 then
    let hFn := logUnaryDgsParsBound
    let hExpr := mkConst ``logUnaryDgsParsBound
    let hhExpr :=
      mkLambda `q .default (mkConst ``QL.Pol) <|
      mkLambda `lq .default (mkConst ``LogSummary) <|
      mkLambda `hq .default (mkApp2 (mkConst ``LogPolLe) (mkBVar 1) (mkBVar 0)) <|
      mkApp3 (mkConst ``treeDepth_unary_dgsPars_log_le) (mkBVar 2) (mkBVar 1) (mkBVar 0)
    return (hFn, hExpr, hhExpr)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata && args.size == 1 then
    let h' := args[0]!
    let (hFn, hExpr, hh') ← buildUnaryStack polRef h'
    let hhExpr :=
      mkLambda `q .default (mkConst ``QL.Pol) <|
      mkLambda `lq .default (mkConst ``LogSummary) <|
      mkLambda `hq .default (mkApp2 (mkConst ``LogPolLe) (mkBVar 1) (mkBVar 0)) <|
      mkApp4 (mkConst ``treeDepth_unary_sub_le) h' (mkBVar 2) (mkApp hExpr (mkBVar 1))
        (mkApp3 hh' (mkBVar 2) (mkBVar 1) (mkBVar 0))
    return (hFn, hExpr, hhExpr)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata && args.size == 1 then
    let h' := args[0]!
    let (hFn', hExpr', hh') ← buildUnaryStack polRef h'
    let hFn := logUnaryExtStep hFn'
    let hExpr := mkApp (mkConst ``logUnaryExtStep) hExpr'
    let hhExpr :=
      mkLambda `q .default (mkConst ``QL.Pol) <|
      mkLambda `lq .default (mkConst ``LogSummary) <|
      mkLambda `hq .default (mkApp2 (mkConst ``LogPolLe) (mkBVar 1) (mkBVar 0)) <|
      mkApp6 (mkConst ``treeDepth_unary_ext_step) h' hExpr' hh' (mkBVar 2) (mkBVar 1) (mkBVar 0)
    return (hFn, hExpr, hhExpr)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata && args.size == 1 then
    let h' := args[0]!
    let (hFn', hExpr', hh') ← buildUnaryStack polRef h'
    let hFn := logUnaryConsStep hFn'
    let hExpr := mkApp (mkConst ``logUnaryConsStep) hExpr'
    let hhExpr :=
      mkLambda `q .default (mkConst ``QL.Pol) <|
      mkLambda `lq .default (mkConst ``LogSummary) <|
      mkLambda `hq .default (mkApp2 (mkConst ``LogPolLe) (mkBVar 1) (mkBVar 0)) <|
      mkApp6 (mkConst ``treeDepth_unary_cons_step) h' hExpr' hh' (mkBVar 2) (mkBVar 1) (mkBVar 0)
    return (hFn, hExpr, hhExpr)
  else match hv with
    | .lam _ _ body _ =>
      let rec zetaBody : Expr → Expr
        | .letE _ _ v b _ => zetaBody (b.instantiate1 v)
        | .mdata _ b => zetaBody b
        | e => e
      let zb := zetaBody body
      if zb.isApp && zb.appArg! == .bvar 0 && !zb.appFn!.hasLooseBVar 0 then
        buildUnaryStack polRef zb.appFn!
      else if zb.getAppFn.isConstOf `QL.Named.Library.Poly.QL.PolyU.le.xdata && zb.getAppNumArgs == 2 then
        let arg0 := zb.getAppArgs[0]!
        let cExpr := zb.getAppArgs[1]!
        if arg0.isApp && arg0.appArg! == .bvar 0 && !arg0.appFn!.hasLooseBVar 0 && !cExpr.hasLooseBVar 0 then
          let h' := arg0.appFn!
          let (bc, pfc) ← proveDepthCore boundaryStop (fullBoundaryHook polRef) (.proj ``Prod 0 (.proj ``Prod 0 cExpr))
          let dc ← match bc with | .const d => pure d | .param _ => throwError "buildUnaryStack: param dc"
          let (hFn', hExpr', hh') ← buildUnaryStack polRef h'
          let hFn := logUnaryPolyULeStep dc hFn'
          let hExpr := mkApp2 (mkConst ``logUnaryPolyULeStep) (mkNatLit dc) hExpr'
          let hhExpr :=
            mkLambda `q .default (mkConst ``QL.Pol) <|
            mkLambda `lq .default (mkConst ``LogSummary) <|
            mkLambda `hq .default (mkApp2 (mkConst ``LogPolLe) (mkBVar 1) (mkBVar 0)) <|
            mkAppN (mkConst ``treeDepth_unary_polyU_le_step)
              #[h', cExpr, mkNatLit dc, hExpr', pfc, hh', mkBVar 2, mkBVar 1, mkBVar 0]
          return (hFn, hExpr, hhExpr)
        else
          throwError "buildUnaryStack: unhandled PolyU.le lambda in Ctx.Unary stack: {zb}"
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
              let (bx, pfx) ← proveDepthCore boundaryStop (fullBoundaryHook polRef) (.proj ``Prod 0 (.proj ``Prod 0 hx))
              let (by_, pfy) ← proveDepthCore boundaryStop (fullBoundaryHook polRef) (.proj ``Prod 0 (.proj ``Prod 0 hy))
              let (bz, pfz) ← proveDepthCore boundaryStop (fullBoundaryHook polRef) (.proj ``Prod 0 (.proj ``Prod 0 hz))
              let dx ← match bx with | .const d => pure d | .param _ => throwError "buildUnaryStack: param dx"
              let dy ← match by_ with | .const d => pure d | .param _ => throwError "buildUnaryStack: param dy"
              let dz ← match bz with | .const d => pure d | .param _ => throwError "buildUnaryStack: param dz"
              let hFn := logUnaryThreeBinaryBound dx dy dz
              let hExpr := mkApp3 (mkConst ``logUnaryThreeBinaryBound) (mkNatLit dx) (mkNatLit dy) (mkNatLit dz)
              let hhExpr :=
                mkLambda `q .default (mkConst ``QL.Pol) <|
                mkLambda `lq .default (mkConst ``LogSummary) <|
                mkLambda `hq .default (mkApp2 (mkConst ``LogPolLe) (mkBVar 1) (mkBVar 0)) <|
                mkAppN (mkConst ``treeDepth_of_bd_three_binary_log_le)
                  #[hx, hy, hz, mkBVar 2, mkNatLit dx, mkNatLit dy, mkNatLit dz, mkBVar 1, pfx, pfy, pfz, mkBVar 0]
              return (hFn, hExpr, hhExpr)
            else
              throwError "buildUnaryStack: unhandled of_bd inner fn in Ctx.Unary stack: {fv}"
          else
            throwError "buildUnaryStack: unhandled of_bd lambda in Ctx.Unary stack: {zb}"
        | _, _ =>
          throwError "buildUnaryStack: unhandled of_bd args in Ctx.Unary stack: {zb}"
      else
        throwError "buildUnaryStack: unhandled lambda in Ctx.Unary stack: {hv}"
    | _ =>
      throwError "buildUnaryStack: unhandled base in Ctx.Unary stack: {hv}"

/-- Full boundary hook connecting `DepthCoreMeta` with `DepthBoundaries` (log-scale) and `PolEvalMeta`. -/
partial def fullBoundaryHook (polRef : IO.Ref PolEvalMeta.State) (tv : Expr) :
    DepthCoreMeta.M (Option (Bound × Expr)) := do
  -- Handle non-literal `QL.Enc.enc Nat _ a` via `proveNatLogBound` (literals handled directly in O(1))
  -- and `QL.Enc.enc (List ...) _ (List.map ... d.tiers)` (from `pol_val`) via `td_enc_pol_val_list_spread_log`
  if tv.getAppFn.isConstOf ``QL.Enc.enc && tv.getAppNumArgs >= 3 then
    let args := tv.getAppArgs
    let α ← DepthCoreMeta.expandSynth 128 args[0]!
    if α.isConstOf ``Nat then
      let a := args[2]!
      if (natLit? a).isSome then return none
      let (ea, ha) ← runPolInDepth polRef (proveNatLogBound a)
      let pf := mkApp3 (mkConst ``td_enc_nat_of_le_pow) a (mkNatLit ea) ha
      return some (.const (ea + 2), pf)
    else
      let aV ← DepthCoreMeta.whnfCBN boundaryStop args[2]!
      if let some d := matchPolValList? aV then
        let (ls, hP) ← runPolInDepth polRef (proveLogPol d)
        let bound := ls.tiers + max 19 (max (ls.eb + 4) (ls.count + ls.ed + 14))
        let pf := mkApp3 (mkConst ``td_enc_pol_val_list_spread_log) d (mkLogSummaryExpr ls) hP
        return some (.const bound, pf)
  -- Handle `...ifNil` (private stream combinator that appears once in `code`)
  if let some nm := tv.getAppFn.constName? then
    if nm.toString.endsWith ".ifNil" then
      if let some (.defnInfo info) := (← getEnv).find? nm then
        let lvls := match tv.getAppFn with | .const _ ls => ls | _ => []
        let body := info.value.instantiateLevelParams info.levelParams lvls
        let args := tv.getAppArgs
        let next ← if body.isLambda && args.size > 0 then DepthCoreMeta.cbnHeadBeta body args else pure (mkAppN body args)
        let res ← proveDepthCore boundaryStop (fullBoundaryHook polRef) next
        return some res
  -- Check `.1.1` projection of a boundary `.xdata` call
  match matchProdProj? tv with
  | some (0, outer) =>
    let ov ← whnfCBN boundaryStop outer
    match matchProdProj? ov with
    | some (0, inner) =>
      let iv ← whnfCBN boundaryStop inner
      let fn := iv.getAppFn
      let args := iv.getAppArgs
      if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata && args.size == 1 then
        let c := args[0]!
        let (ec, hc) ← runPolInDepth polRef (proveNatLogBound c)
        let d := ec + 89
        let pf := mkApp3 (mkConst ``treeDepth_un_const_xcore_of_le_pow) c (mkNatLit ec) hc
        return some (.const d, pf)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata && args.size == 1 then
        let k := args[0]!
        let (ek, hk) ← runPolInDepth polRef (proveNatLogBound k)
        let d := ek + 105
        let pf := mkApp3 (mkConst ``treeDepth_un_pow_xcore_of_le_pow) k (mkNatLit ek) hk
        return some (.const d, pf)
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata && args.size == 1 then
        let dPol := args[0]!
        let (ls, hd) ← runPolInDepth polRef (proveLogPol dPol)
        let d := logPolValHole ls + 400
        let pf := mkApp3 (mkConst ``treeDepth_pol_val_xcore_log_le) dPol (mkLogSummaryExpr ls) hd
        return some (.const d, pf)
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata && args.size == 2 then
        let d0 := args[0]!
        let p := args[1]!
        let (b0, pf0) ← proveDepthCore boundaryStop (fullBoundaryHook polRef) (.proj ``Prod 0 (.proj ``Prod 0 d0))
        let d0Val ← match b0 with
          | .const d => pure d
          | .param _ => throwError "fullBoundaryHook: unexpected param bound for of_sz"
        let (ls, hp) ← runPolInDepth polRef (proveLogPol p)
        let d := logUnaryOfSzBound d0Val ls
        let pf := mkApp6 (mkConst ``treeDepth_unary_of_sz_log_le) d0 p (mkNatLit d0Val) (mkLogSummaryExpr ls) pf0 hp
        return some (.const d, pf)
      else if fn.isConstOf unaryDgsParsName && args.size == 1 then
        let p := args[0]!
        let (ls, hp) ← runPolInDepth polRef (proveLogPol p)
        let d := logUnaryDgsParsBound ls
        let pf := mkApp3 (mkConst ``treeDepth_unary_dgsPars_log_le) p (mkLogSummaryExpr ls) hp
        return some (.const d, pf)
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata && args.size == 2 then
        let h := args[0]!
        let p := args[1]!
        let (hFn, hExpr, hh) ← buildUnaryStack polRef h
        let (ls, hp) ← runPolInDepth polRef (proveLogPol p)
        let d := hFn ls
        let pf := mkApp4 (mkConst ``treeDepth_unary_sub_le) h p (mkApp hExpr (mkLogSummaryExpr ls))
          (mkApp3 hh p (mkLogSummaryExpr ls) hp)
        return some (.const d, pf)
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata && args.size == 2 then
        let h := args[0]!
        let p := args[1]!
        let (hFn, hExpr, hh) ← buildUnaryStack polRef h
        let (ls, hp) ← runPolInDepth polRef (proveLogPol p)
        let d := logUnaryExtStep hFn ls
        let pf := mkApp6 (mkConst ``treeDepth_unary_ext_step) h hExpr hh p (mkLogSummaryExpr ls) hp
        return some (.const d, pf)
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata && args.size == 2 then
        let h := args[0]!
        let p := args[1]!
        let (hFn, hExpr, hh) ← buildUnaryStack polRef h
        let (ls, hp) ← runPolInDepth polRef (proveLogPol p)
        let d := logUnaryConsStep hFn ls
        let pf := mkApp6 (mkConst ``treeDepth_unary_cons_step) h hExpr hh p (mkLogSummaryExpr ls) hp
        return some (.const d, pf)
      else return none
    | _ => return none
  | _ => return none

/-- Prove `e ≤ 2 ^ ek` for any `Nat`-valued expression `e` appearing in `Pol` or `code`. -/
partial def proveNatLogBound (e : Expr) : PolM (Nat × Expr) := do
  if let some res := (← get).natCache[e]? then return res
  modify fun st => { st with natNodes := st.natNodes + 1 }
  let tv ← whnfPol e
  if tv != e then
    if let some res := (← get).natCache[tv]? then
      modify fun st => { st with natCache := st.natCache.insert e res }
      return res
  let (ek, pf) ← do
    if let some n := natLit? tv then
      let k := Nat.size n
      pure (k, mkNatLitLePow2Proof n k)
    else
      let fn := tv.getAppFn
      let args := tv.getAppArgs
      if fn.isConstOf ``QL.Const.Ca && args.size == 0 then
        pure (880, mkConst ``const_Ca_le_pow)
      else if (fn.isConstOf ``Nat.add && args.size == 2) ||
         (fn.isConstOf ``HAdd.hAdd && args.size == 6) then
        let a := if fn.isConstOf ``Nat.add then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.add then args[1]! else args[5]!
        let (ea, pfa) ← proveNatLogBound a
        let (eb, pfb) ← proveNatLogBound b
        pure (Max.max ea eb + 1, mkApp6 (mkConst ``nat_add_le_pow) a b (mkNatLit ea) (mkNatLit eb) pfa pfb)
      else if fn.isConstOf ``Nat.succ && args.size == 1 then
        let a := args[0]!
        let (ea, pfa) ← proveNatLogBound a
        pure (ea + 1, mkApp3 (mkConst ``nat_succ_le_pow) a (mkNatLit ea) pfa)
      else if (fn.isConstOf ``Nat.mul && args.size == 2) ||
              (fn.isConstOf ``HMul.hMul && args.size == 6) then
        let a := if fn.isConstOf ``Nat.mul then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.mul then args[1]! else args[5]!
        let (ea, pfa) ← proveNatLogBound a
        let (eb, pfb) ← proveNatLogBound b
        pure (ea + eb, mkApp6 (mkConst ``nat_mul_le_pow) a b (mkNatLit ea) (mkNatLit eb) pfa pfb)
      else if (fn.isConstOf ``Nat.sub && args.size == 2) ||
              (fn.isConstOf ``HSub.hSub && args.size == 6) then
        let a := if fn.isConstOf ``Nat.sub then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.sub then args[1]! else args[5]!
        let (ea, pfa) ← proveNatLogBound a
        pure (ea, mkApp4 (mkConst ``nat_sub_le_pow) a b (mkNatLit ea) pfa)
      else if (fn.isConstOf ``Nat.div && args.size == 2) ||
              (fn.isConstOf ``HDiv.hDiv && args.size == 6) then
        let a := if fn.isConstOf ``Nat.div then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.div then args[1]! else args[5]!
        let (ea, pfa) ← proveNatLogBound a
        pure (ea, mkApp4 (mkConst ``nat_div_le_pow) a b (mkNatLit ea) pfa)
      else if (fn.isConstOf ``Nat.mod && args.size == 2) ||
              (fn.isConstOf ``HMod.hMod && args.size == 6) then
        let a := if fn.isConstOf ``Nat.mod then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.mod then args[1]! else args[5]!
        let (ea, pfa) ← proveNatLogBound a
        pure (ea, mkApp4 (mkConst ``nat_mod_le_pow) a b (mkNatLit ea) pfa)
      else if (fn.isConstOf ``Nat.max && args.size == 2) ||
              (fn.isConstOf ``Max.max && args.size == 4) then
        let a := if fn.isConstOf ``Nat.max then args[0]! else args[2]!
        let b := if fn.isConstOf ``Nat.max then args[1]! else args[3]!
        let (ea, pfa) ← proveNatLogBound a
        let (eb, pfb) ← proveNatLogBound b
        pure (Max.max ea eb, mkApp6 (mkConst ``nat_max_le_pow) a b (mkNatLit ea) (mkNatLit eb) pfa pfb)
      else if (fn.isConstOf ``Nat.min && args.size == 2) ||
              (fn.isConstOf ``Min.min && args.size == 4) then
        let a := if fn.isConstOf ``Nat.min then args[0]! else args[2]!
        let b := if fn.isConstOf ``Nat.min then args[1]! else args[3]!
        let (ea, pfa) ← proveNatLogBound a
        let (eb, pfb) ← proveNatLogBound b
        pure (Min.min ea eb, mkApp6 (mkConst ``nat_min_le_pow) a b (mkNatLit ea) (mkNatLit eb) pfa pfb)
      else if (fn.isConstOf ``Nat.pow && args.size == 2) ||
              (fn.isConstOf ``HPow.hPow && args.size == 6) then
        let a := if fn.isConstOf ``Nat.pow then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.pow then args[1]! else args[5]!
        match ← evalSmallClosedNat? b with
        | some bLit =>
          if natLit? (← expandSynth 6 (← whnfPol a)) == some 2 then
            pure (bLit, mkApp (mkConst ``Nat.le_refl) (mkNatPow2 bLit))
          else
            let (ea, pfa) ← proveNatLogBound a
            pure (ea * bLit, mkApp4 (mkConst ``nat_pow_le_pow) a b (mkNatLit ea) pfa)
        | none =>
          throwError "proveNatLogBound: non-closed exponent in pow: {tv}"
      else if fn.isConstOf ``Nat.size && args.size == 1 then
        let a := args[0]!
        let (ea, pfa) ← proveNatLogBound a
        pure ((ea + 1).size, mkApp3 (mkConst ``nat_size_le_pow) a (mkNatLit ea) pfa)
      else if fn.isConstOf ``Nat.log2 && args.size == 1 then
        let a := args[0]!
        let (ea, pfa) ← proveNatLogBound a
        pure ((ea + 1).size, mkApp3 (mkConst ``nat_log2_le_pow) a (mkNatLit ea) pfa)
      else if fn.isConstOf ``ite && args.size == 5 then
        let (ea, pfa) ← proveNatLogBound args[3]!
        let (eb, pfb) ← proveNatLogBound args[4]!
        pure (Max.max ea eb,
          mkAppN (mkConst ``nat_ite_le_pow) #[args[1]!, args[2]!, args[3]!, args[4]!, mkNatLit ea, mkNatLit eb, pfa, pfb])
      else if fn.isConstOf ``QL.Tier.bits && args.size == 1 then
        let t ← whnfPol args[0]!
        if t.getAppFn.isConstOf ``QL.Pol.flat && t.getAppNumArgs == 1 then
          let p := t.getAppArgs[0]!
          let (ls, hP) ← proveLogPol p
          let ek := Max.max ls.eb (3 * ls.tiers).size + 1
          pure (ek, mkApp3 (mkConst ``LogPolLe.flat_bits_le_pow) p (mkLogSummaryExpr ls) hP)
        else
          throwError "proveNatLogBound: unexpected Tier.bits arg: {t}"
      else if fn.isConstOf ``QL.Tier.deg && args.size == 1 then
        let t ← whnfPol args[0]!
        if t.getAppFn.isConstOf ``QL.Pol.flat && t.getAppNumArgs == 1 then
          let p := t.getAppArgs[0]!
          let (ls, hP) ← proveLogPol p
          let ek := ls.width.size + ls.ed
          pure (ek, mkApp3 (mkConst ``LogPolLe.flat_deg_le_pow) p (mkLogSummaryExpr ls) hP)
        else
          throwError "proveNatLogBound: unexpected Tier.deg arg: {t}"
      else if fn.isConstOf ``QL.Tier.top && args.size == 2 then
        let t ← whnfPol args[0]!
        if t.getAppFn.isConstOf ``QL.Pol.flat && t.getAppNumArgs == 1 then
          let p := t.getAppArgs[0]!
          -- Check `fun x => x.degAt j`
          match args[1]! with
          | .lam _ _ (.app (.app (.const ``QL.Monomial.degAt _) (.bvar 0)) jExpr) _ =>
            let (ls, hP) ← proveLogPol p
            let ek := ls.width.size + ls.ed
            pure (ek, mkApp4 (mkConst ``pol_flat_top_degAt_le_pow) p jExpr (mkLogSummaryExpr ls) hP)
          | _ => throwError "proveNatLogBound: unexpected Tier.top fn: {args[1]!}"
        else
          throwError "proveNatLogBound: unexpected Tier.top arg: {t}"
      else if fn.isConstOf ``QL.Pol.top && args.size == 2 then
        let p := args[0]!
        let (ls, hP) ← proveLogPol p
        pure (ls.ed, mkApp3 (mkConst ``LogPolLe.top_headD_deg_le_pow) p (mkLogSummaryExpr ls) hP)
      else if let some d := matchPolValE? tv then
        let (ls, hP) ← proveLogPol d
        let ek := Max.max ls.eb (ls.width.size + ls.ed)
        pure (ek, mkApp3 (mkConst ``pol_val_E_le_pow) d (mkLogSummaryExpr ls) hP)
      else if fn.isConstOf ``QL.leafCount && args.size == 3 then
        let α ← expandSynth 128 args[0]!
        let a := args[2]!
        if α.isConstOf ``Nat then
          let (ea, pfa) ← proveNatLogBound a
          pure (ea + 2, mkApp3 (mkConst ``leafCount_nat_le_pow) a (mkNatLit ea) pfa)
        else if α.isConstOf ``QL.UnaryNumber then
          let av ← whnfPol a
          if av.getAppFn.isConstOf ``QL.UnaryNumber.mk && av.getAppNumArgs == 1 then
            let inner ← whnfPol av.getAppArgs[0]!
            -- Check `c % 64`
            if (inner.getAppFn.isConstOf ``HMod.hMod && inner.getAppNumArgs == 6 &&
                natLit? inner.getAppArgs[5]! == some 64) then
              pure (63, mkApp (mkConst ``leafCount_unaryNumber_mod64_le_pow) inner.getAppArgs[4]!)
            else if (inner.getAppFn.isConstOf ``Nat.mod && inner.getAppNumArgs == 2 &&
                natLit? inner.getAppArgs[1]! == some 64) then
              pure (63, mkApp (mkConst ``leafCount_unaryNumber_mod64_le_pow) inner.getAppArgs[0]!)
            else
              match ← evalSmallClosedNat? tv with
              | some n => pure (Nat.size n, mkNatLitLePow2Proof n (Nat.size n))
              | none => throwError "proveNatLogBound: non-closed leafCount UnaryNumber: {av}"
          else
            match ← evalSmallClosedNat? tv with
            | some n => pure (Nat.size n, mkNatLitLePow2Proof n (Nat.size n))
            | none => throwError "proveNatLogBound: non-closed leafCount UnaryNumber: {av}"
        else if let some d := matchPolValList? (← whnfPol a) then
          let (ls, hP) ← proveLogPol d
          let ek := ls.tiers + max 19 (max (ls.eb + 4) (ls.count + ls.ed + 14))
          pure (ek, mkApp3 (mkConst ``leafCount_pol_val_list_le_pow) d (mkLogSummaryExpr ls) hP)
        else
          -- Closed small `leafCount a`: compute via `evalSmallClosedNat?` or full `runDepthInPol`
          match ← evalSmallClosedNat? tv with
          | some n => pure (Nat.size n, mkNatLitLePow2Proof n (Nat.size n))
          | none =>
            let encExpr := mkApp3 (mkConst ``QL.Enc.enc) args[0]! args[1]! args[2]!
            let (d, pfD) ← runDepthInPol encExpr
            pure (d, mkApp3 (mkConst ``treeSize_le_two_pow_of_depth) encExpr (mkNatLit d) pfD)
      else if fn.isConstOf ``QL.BinaryTree.size && args.size == 1 then
        let t := args[0]!
        match ← evalSmallClosedNat? tv with
        | some n => pure (Nat.size n, mkNatLitLePow2Proof n (Nat.size n))
        | none =>
          let (d, pfD) ← runDepthInPol t
          pure (d, mkApp3 (mkConst ``treeSize_le_two_pow_of_depth) t (mkNatLit d) pfD)
      else
        -- Closed Nat constant fallback
        match ← evalSmallClosedNat? tv with
        | some n =>
          let k := Nat.size n
          pure (k, mkNatLitLePow2Proof n k)
        | none =>
          throwError "proveNatLogBound: unhandled Nat expression: {tv}"
  let res ← emitNatProof tv ek pf
  if tv != e then modify fun st => { st with natCache := st.natCache.insert e res }
  return res

/-- Prove `c.lead < 2 ^ 16` and `c.bits ≤ 2 ^ eb` for a `Factor` expression `c`. -/
partial def proveFactorLogBound (c : Expr) : PolM (Nat × Expr × Expr) := do
  let cv ← whnfPol c
  let fn := cv.getAppFn
  let args := cv.getAppArgs
  if fn.isConstOf ``OfNat.ofNat && natLit? cv == some 1 then
    return (0, mkConst ``factor_one_lead_lt, mkConst ``factor_bits_one_le)
  else if fn.isConstOf ``QL.Factor.above && args.size == 2 then
    let (en, hN) ← proveNatLogBound args[0]!
    let (ee, hE) ← proveNatLogBound args[1]!
    let eb := Max.max (en + 3).size ee + 1
    let hlead := mkApp2 (mkConst ``factor_above_lead_lt) args[0]! args[1]!
    let hbits := mkApp6 (mkConst ``factor_bits_above_log) args[0]! args[1]! (mkNatLit en) (mkNatLit ee) hN hE
    return (eb, hlead, hbits)
  else if fn.isConstOf ``QL.Factor.mk && args.size == 2 then
    let lExp ← expandSynth 128 (← whnfPol args[0]!)
    if let some lLit := natLit? lExp then
      if lLit < 65536 then
        let (ee, hE) ← proveNatLogBound args[1]!
        let el := Nat.size lLit
        let eb := Max.max (el + 1).size ee + 1
        let ltProp := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit lLit) (mkNatPow2 16)
        let ltDec := mkApp2 (mkConst ``Nat.decLt) (mkNatLit lLit) (mkNatPow2 16)
        let hlead := mkApp3 (mkConst ``of_decide_eq_true) ltProp ltDec
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
        let hL := mkNatLitLePow2Proof lLit el
        let hbits := mkApp6 (mkConst ``factor_bits_mk_log) args[0]! args[1]! (mkNatLit el) (mkNatLit ee) hL hE
        return (eb, hlead, hbits)
    throwError "proveFactorLogBound: Factor.mk with non-small lead: {cv}"
  else
    -- Closed `Factor` fallback
    let cExp ← expandSynth 128 cv
    let lead? ← evalSmallClosedNat? (mkApp (mkConst ``QL.Factor.lead) cExp)
    let bits? ← evalSmallClosedNat? (mkApp (mkConst ``QL.Factor.bits) cExp)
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
      else throwError "proveFactorLogBound: closed factor lead ≥ 2^16: {l}"
    | _, _ => throwError "proveFactorLogBound: unhandled Factor: {cExp}"

/-- Compositional `LogSubstLe σ w sσ` proof producer covering all 6 `σ` combinators in `QL.Pol`. -/
partial def proveLogSubst (σ : Expr) (w : Nat) : PolM (LogSummary × Expr) := do
  if w == 0 then
    let s0 : LogSummary := ⟨0, 0, 0, 0, 0⟩
    return (s0, mkApp2 (mkConst ``LogSubstLe.zero) σ (mkLogSummaryExpr s0))
  if let some res := (← get).substCache[(σ, w)]? then return res
  modify fun st => { st with substNodes := st.substNodes + 1 }
  let tv ← whnfPol σ
  if tv != σ then
    if let some res := (← get).substCache[(tv, w)]? then
      modify fun st => { st with substCache := st.substCache.insert (σ, w) res }
      return res
  let fn := tv.getAppFn
  let args := tv.getAppArgs
  let (sσ, pf) ← do
    if fn.isConstOf ``QL.Pol.self && args.size == 0 then
      pure (⟨0, w + 1, 0, 1, 1⟩, mkApp (mkConst ``LogSubstLe.of_self) (mkNatLit w))
    else if fn.isConstOf ``QL.Pol.recall && args.size == 2 then
      -- `Pol.recall (Pol.table n τ) τ`
      let tbl ← whnfPol args[0]!
      if tbl.getAppFn.isConstOf ``QL.Pol.table && tbl.getAppNumArgs == 2 then
        let nExpr := tbl.getAppArgs[0]!
        let τ := args[1]!
        let (sτ, hτ) ← proveLogSubst τ w
        pure (sτ, mkApp5 (mkConst ``LogSubstLe.of_recall) nExpr τ (mkNatLit w) (mkLogSummaryExpr sτ) hτ)
      else
        throwError "proveLogSubst: unexpected Pol.recall table: {tbl}"
    else if fn.isConstOf ``QL.Pol.cons && args.size == 2 then
      let p := args[0]!
      let τ := args[1]!
      let (sP, hP) ← proveLogPol p
      let (sτ, hτ) ← proveLogSubst τ (Max.max w 1)
      let sRes := lConsCap sP sτ
      pure (sRes, mkAppN (mkConst ``LogSubstLe.of_cons)
        #[p, τ, mkNatLit w, mkLogSummaryExpr sP, mkLogSummaryExpr sτ, hP, hτ])
    else if fn.isConstOf ``QL.Pol.consWith && args.size == 3 then
      let p := args[0]!
      let sThunk := args[1]!
      let τ := args[2]!
      let (sP, hP) ← proveLogPol p
      let sGetExpr := mkApp2 (mkConst ``Thunk.get [0]) (mkConst ``QL.Pol) sThunk
      let (sS, hS) ← proveLogPol sGetExpr
      let (sτ, hτ) ← proveLogSubst τ w
      let sRes := LogSummary.max sP (LogSummary.max sS sτ)
      pure (sRes, mkAppN (mkConst ``LogSubstLe.of_consWith)
        #[p, sThunk, τ, mkNatLit w, mkLogSummaryExpr sP, mkLogSummaryExpr sS, mkLogSummaryExpr sτ, hP, hS, hτ])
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
            pure (sRes, mkAppN (mkConst ``LogSubstLe.of_const)
              #[p1, p2, mkLogSummaryExpr s1, mkLogSummaryExpr s2, mkNatLit w, h1, h2])
          else
            throwError "proveLogSubst: non-Prod constant lambda: {bv}"
        else
          match body with
          | .app (.app (.app (.app (.const ``Prod.mk _) _) _) p1) p2 =>
            match p1, p2 with
            | .app (.const ``QL.Pol.shift _) x1, .app (.const ``QL.Pol.shift _) x2 =>
              match matchProdProj? x1, matchProdProj? x2 with
              | some (0, .app σ' (.bvar 0)), some (1, .app σ'' (.bvar 0)) =>
                if σ' == σ'' then
                  let (s', h') ← proveLogSubst σ' w
                  pure (lShiftCap s', mkApp4 (mkConst ``LogSubstLe.of_shift) σ' (mkNatLit w) (mkLogSummaryExpr s') h')
                else throwError "proveLogSubst: shift mismatch {σ'} vs {σ''}"
              | _, _ => throwError "proveLogSubst: unexpected shift lambda body: {p1}"
            | .app (.app (.const ``QL.Pol.subst _) x1) τ1, .app (.app (.const ``QL.Pol.subst _) x2) τ2 =>
              match matchProdProj? x1, matchProdProj? x2 with
              | some (0, .app σ' (.bvar 0)), some (1, .app σ'' (.bvar 0)) =>
                if σ' == σ'' && τ1 == τ2 then
                  let (s', h') ← proveLogSubst σ' w
                  let (sτ, hτ) ← proveLogSubst τ1 s'.width
                  pure (lSubstCap s' sτ,
                    mkAppN (mkConst ``LogSubstLe.of_trans)
                      #[σ', τ1, mkNatLit w, mkLogSummaryExpr s', mkLogSummaryExpr sτ, h', hτ])
                else throwError "proveLogSubst: trans mismatch"
              | _, _ => throwError "proveLogSubst: unexpected trans lambda body: {p1}"
            | _, _ => throwError "proveLogSubst: unexpected Prod.mk lambda: {body}"
          | _ =>
            if body.isApp && body.appArg! == .bvar 0 && !body.appFn!.hasLooseBVar 0 then
              -- Eta-expanded `fun j => σ' j` (defeq to `σ'`!)
              proveLogSubst body.appFn! w
            else
              throwError "proveLogSubst: unhandled lambda body: {body}"
      | _ =>
        throwError "proveLogSubst: unhandled substitution term: {tv}"
  let res ← emitSubstProof tv w sσ pf
  if tv != σ then modify fun st => { st with substCache := st.substCache.insert (σ, w) res }
  return res

/-- Core recursive `LogPolLe e ls` proof producer. -/
partial def proveLogPol (e : Expr) : PolM (LogSummary × Expr) := do
  if let some res := (← get).polCache[e]? then return res
  modify fun st => { st with polNodes := st.polNodes + 1 }
  let pn := (← get).polNodes
  if pn % 25000 == 0 then
    let st ← get
    traceLog s!"[pol] polNodes={pn} substNodes={st.substNodes} natNodes={st.natNodes} depthCache={st.depthCache.size} entries={st.entries.size}"
  let tv ← whnfPol e
  if tv != e then
    if let some res := (← get).polCache[tv]? then
      modify fun st => { st with polCache := st.polCache.insert e res }
      return res
  let fn := tv.getAppFn
  let args := tv.getAppArgs
  let (ls, pf) ← do
    -- Boundary 1: `(un_const.xcore.xdata c).1.2` / `.2` and `(Ctx.Unary.ext.xdata h p).1.2` / `.2`
    -- and `(Pol.self k).1` / `.2`
    match matchProdProj? tv with
    | some (0, inner) =>
      let iv ← whnfPol inner
      if iv.getAppFn.isConstOf ``QL.Pol.self && iv.getAppNumArgs == 1 then
        match ← evalSmallClosedNat? iv.getAppArgs[0]! with
        | some k => pure (⟨0, k + 2, 0, 1, 1⟩, mkApp (mkConst ``LogPolLe.of_self_fst) iv.getAppArgs[0]!)
        | none => throwError "proveLogPol: non-closed Pol.self index: {iv}"
      else
        throwError "proveLogPol: unhandled .1 projection: {tv}"
    | some (1, inner) =>
      let iv ← whnfPol inner
      let hook ← pairHookRef.get
      if let some (sPair, hPair) ← hook iv then
        pure (sPair, .proj ``And 1 hPair)
      else if iv.getAppFn.isConstOf ``QL.Pol.self && iv.getAppNumArgs == 1 then
        match ← evalSmallClosedNat? iv.getAppArgs[0]! with
        | some k => pure (⟨0, k + 2, 0, 1, 1⟩, mkApp (mkConst ``LogPolLe.of_self_snd) iv.getAppArgs[0]!)
        | none => throwError "proveLogPol: non-closed Pol.self index: {iv}"
      else if iv.getAppFn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata && iv.getAppNumArgs == 1 then
        let c := iv.getAppArgs[0]!
        let br0 := mkApp (mkConst ``unConstBr0) c
        let br1 := mkApp (mkConst ``unConstBr1) c
        let (s0, h0) ← proveLogPol (.proj ``Prod 1 br0)
        let (s1, h1) ← proveLogPol (.proj ``Prod 1 br1)
        pure (LogSummary.max s0 s1,
          mkApp5 (mkConst ``LogPolLe.of_un_const_2) c (mkLogSummaryExpr s0) (mkLogSummaryExpr s1) h0 h1)
      else if iv.getAppFn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata && iv.getAppNumArgs == 2 then
        let h := iv.getAppArgs[0]!
        let p := iv.getAppArgs[1]!
        let br0 := mkApp2 (mkConst ``unaryExtInl) h p
        let br1 := mkApp2 (mkConst ``unaryExtInr) h p
        let (s0, h0) ← proveLogPol (.proj ``Prod 1 br0)
        let (s1, h1) ← proveLogPol (.proj ``Prod 1 br1)
        pure (LogSummary.max s0 s1,
          mkApp6 (mkConst ``LogPolLe.of_unary_ext_2) h p (mkLogSummaryExpr s0) (mkLogSummaryExpr s1) h0 h1)
      else
        match matchProdProj? iv with
        | some (0, inner2) =>
          let iv2 ← whnfPol inner2
          if let some (sPair, hPair) ← hook iv2 then
            pure (sPair, .proj ``And 0 hPair)
          else if iv2.getAppFn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata && iv2.getAppNumArgs == 1 then
            let c := iv2.getAppArgs[0]!
            let br0 := mkApp (mkConst ``unConstBr0) c
            let br1 := mkApp (mkConst ``unConstBr1) c
            let (s0, h0) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 br0))
            let (s1, h1) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 br1))
            pure (LogSummary.max s0 s1,
              mkApp5 (mkConst ``LogPolLe.of_un_const_12) c (mkLogSummaryExpr s0) (mkLogSummaryExpr s1) h0 h1)
          else if iv2.getAppFn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata && iv2.getAppNumArgs == 2 then
            let h := iv2.getAppArgs[0]!
            let p := iv2.getAppArgs[1]!
            let br0 := mkApp2 (mkConst ``unaryExtInl) h p
            let br1 := mkApp2 (mkConst ``unaryExtInr) h p
            let (s0, h0) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 br0))
            let (s1, h1) ← proveLogPol (.proj ``Prod 1 (.proj ``Prod 0 br1))
            pure (LogSummary.max s0 s1,
              mkApp6 (mkConst ``LogPolLe.of_unary_ext_12) h p (mkLogSummaryExpr s0) (mkLogSummaryExpr s1) h0 h1)
          else
            throwError "proveLogPol: unhandled .1.2 projection: {tv}"
        | _ => throwError "proveLogPol: unhandled .2 projection: {tv}"
    | some (_, _) => throwError "proveLogPol: unexpected Prod projection index: {tv}"
    | none =>
      if fn.isConstOf ``QL.Pol.add && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (s2, h2) ← proveLogPol args[1]!
        pure (lAddCap s1 s2,
          mkApp6 (mkConst ``LogPolLe.of_add) args[0]! args[1]! (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) h1 h2)
      else if fn.isConstOf ``QL.Pol.max && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (s2, h2) ← proveLogPol args[1]!
        pure (lMaxCap s1 s2,
          mkApp6 (mkConst ``LogPolLe.of_max) args[0]! args[1]! (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) h1 h2)
      else if fn.isConstOf ``QL.Pol.mul && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (s2, h2) ← proveLogPol args[1]!
        pure (lMulCap s1 s2,
          mkApp6 (mkConst ``LogPolLe.of_mul) args[0]! args[1]! (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) h1 h2)
      else if fn.isConstOf ``QL.Pol.min && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (s2, h2) ← proveLogPol args[1]!
        pure (LogSummary.max s1 s2,
          mkApp6 (mkConst ``LogPolLe.of_min) args[0]! args[1]! (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) h1 h2)
      else if fn.isConstOf ``QL.Pol.shift && args.size == 1 then
        let (s1, h1) ← proveLogPol args[0]!
        pure (lShiftCap s1,
          mkApp3 (mkConst ``LogPolLe.of_shift) args[0]! (mkLogSummaryExpr s1) h1)
      else if fn.isConstOf ``QL.Pol.lg && args.size == 1 then
        let (s1, h1) ← proveLogPol args[0]!
        pure (lLgCap s1,
          mkApp3 (mkConst ``LogPolLe.of_lg) args[0]! (mkLogSummaryExpr s1) h1)
      else if fn.isConstOf ``QL.Pol.sumHead && args.size == 1 then
        let (s1, h1) ← proveLogPol args[0]!
        pure (lSumHeadCap s1,
          mkApp3 (mkConst ``LogPolLe.of_sumHead) args[0]! (mkLogSummaryExpr s1) h1)
      else if fn.isConstOf ``QL.Pol.side && args.size == 2 then
        let sideFn := args[0]!
        let (s1, h1) ← proveLogPol args[1]!
        if sideFn.isConstOf ``QL.Tier.low then
          pure (lSideCap s1, mkApp3 (mkConst ``LogPolLe.of_side_low) args[1]! (mkLogSummaryExpr s1) h1)
        else if sideFn.isConstOf ``QL.Tier.high then
          pure (lSideCap s1, mkApp3 (mkConst ``LogPolLe.of_side_high) args[1]! (mkLogSummaryExpr s1) h1)
        else
          throwError "proveLogPol: unexpected Pol.side fn: {sideFn}"
      else if fn.isConstOf ``QL.Pol.pow && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (ek, hk) ← proveNatLogBound args[1]!
        pure (lPowCap s1 ek,
          mkApp6 (mkConst ``LogPolLe.of_pow_log) args[0]! (mkLogSummaryExpr s1) args[1]! (mkNatLit ek) h1 hk)
      else if fn.isConstOf ``QL.Pol.power && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let degExpr := mkApp (mkConst ``QL.Power.deg) args[1]!
        let (ed0, hd0) ← proveNatLogBound degExpr
        pure (lPowerCap s1 ed0,
          mkApp6 (mkConst ``LogPolLe.of_power_log) args[0]! (mkLogSummaryExpr s1) args[1]! (mkNatLit ed0) h1 hd0)
      else if fn.isConstOf ``QL.Pol.subst && args.size == 2 then
        let (sP, hP) ← proveLogPol args[0]!
        let (sσ, hσ) ← proveLogSubst args[1]! sP.width
        pure (lSubstCap sP sσ,
          mkApp6 (mkConst ``LogPolLe.of_subst) args[0]! args[1]! (mkLogSummaryExpr sP) (mkLogSummaryExpr sσ) hP hσ)
      else if fn.isConstOf ``ite && args.size == 5 then
        let (s1, h1) ← proveLogPol args[3]!
        let (s2, h2) ← proveLogPol args[4]!
        pure (LogSummary.max s1 s2,
          mkAppN (mkConst ``LogPolLe.of_ite)
            #[args[1]!, args[2]!, args[3]!, args[4]!, mkLogSummaryExpr s1, mkLogSummaryExpr s2, h1, h2])
      else if fn.isConstOf ``QL.Pol.one && args.size == 2 then
        let cExpr := args[0]!
        let aExpr := args[1]!
        let aV ← whnfPol aExpr
        if aV.getAppFn.isConstOf ``List.nil then
          let cv ← whnfPol cExpr
          if cv.getAppFn.isConstOf ``OfNat.ofNat && natLit? cv == some 1 then
            pure (⟨0, 0, 0, 0, 1⟩, mkConst ``LogPolLe.of_one_1_nil)
          else if cv.getAppFn.isConstOf ``QL.Factor.above && cv.getAppNumArgs == 2 then
            let (en, hN) ← proveNatLogBound cv.getAppArgs[0]!
            let (ee, hE) ← proveNatLogBound cv.getAppArgs[1]!
            let ls : LogSummary := ⟨Max.max (en + 3).size ee + 1, 0, 0, 0, 1⟩
            pure (ls, mkApp6 (mkConst ``LogPolLe.of_one_above_log)
              cv.getAppArgs[0]! cv.getAppArgs[1]! (mkNatLit en) (mkNatLit ee) hN hE)
          else if cv.getAppFn.isConstOf ``QL.Factor.mk && cv.getAppNumArgs == 2 &&
                  natLit? (← expandSynth 128 (← whnfPol cv.getAppArgs[0]!)) == some 0 then
            let (ee, hE) ← proveNatLogBound cv.getAppArgs[1]!
            pure (⟨ee, 0, 0, 0, 1⟩,
              mkApp3 (mkConst ``LogPolLe.of_one_mk0_log) cv.getAppArgs[1]! (mkNatLit ee) hE)
          else
            let (eb, hlead, hbits) ← proveFactorLogBound cExpr
            let hm := mkApp (mkConst ``Nat.le_refl) (mkNatLit 0)
            let hA := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
            pure (⟨eb, 0, 0, 0, 1⟩,
              mkAppN (mkConst ``LogPolLe.of_one_general)
                #[cExpr, aExpr, mkNatLit eb, mkNatLit 0, mkNatLit 0, mkNatLit 0, hlead, hbits, hm, hA])
        else
          -- Non-empty closed monomial list `A`
          let (eb, hlead, hbits) ← proveFactorLogBound cExpr
          let aExp ← expandSynth 128 aV
          let m? ← evalSmallClosedNat? (mkApp2 (mkConst ``List.length [0]) (mkConst ``QL.Monomial) aExp)
          let wExpr := mkApp3 (mkConst ``List.foldr [0, 0]) (mkConst ``QL.Monomial) (mkConst ``Nat)
            (mkLambda `a .default (mkConst ``QL.Monomial) (mkLambda `acc .default (mkConst ``Nat)
              (mkApp2 (mkConst ``Nat.max) (mkApp2 (mkConst ``List.length [0]) (mkConst ``QL.Power) (mkBVar 1)) (mkBVar 0))))
            |>.app (mkNatLit 0) |>.app aExp
          let w? ← evalSmallClosedNat? wExpr
          let dExpr := mkApp3 (mkConst ``List.foldr [0, 0]) (mkConst ``QL.Monomial) (mkConst ``Nat)
            (mkLambda `a .default (mkConst ``QL.Monomial) (mkLambda `acc .default (mkConst ``Nat)
              (mkApp2 (mkConst ``Nat.max)
                (mkApp3 (mkConst ``List.foldr [0, 0]) (mkConst ``QL.Power) (mkConst ``Nat)
                  (mkLambda `p .default (mkConst ``QL.Power) (mkLambda `m .default (mkConst ``Nat)
                    (mkApp2 (mkConst ``Nat.max) (mkApp (mkConst ``QL.Power.deg) (mkBVar 1)) (mkBVar 0))))
                  |>.app (mkNatLit 0) |>.app (mkBVar 1))
                (mkBVar 0))))
            |>.app (mkNatLit 0) |>.app aExp
          let d? ← evalSmallClosedNat? dExpr
          match w?, d?, m? with
          | some w, some d, some m =>
            let ed := Nat.size d
            let hmProp := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat)
              (mkApp2 (mkConst ``List.length [0]) (mkConst ``QL.Monomial) aExpr) (mkNatLit m)
            let hmDec := mkApp2 (mkConst ``Nat.decLe)
              (mkApp2 (mkConst ``List.length [0]) (mkConst ``QL.Monomial) aExpr) (mkNatLit m)
            let hm := mkApp3 (mkConst ``of_decide_eq_true) hmProp hmDec
              (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
            let hA := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
            pure (⟨eb, w, ed, m, 1⟩,
              mkAppN (mkConst ``LogPolLe.of_one_general)
                #[cExpr, aExpr, mkNatLit eb, mkNatLit w, mkNatLit ed, mkNatLit m, hlead, hbits, hm, hA])
          | _, _, _ =>
            throwError "proveLogPol: non-closed monomial list in Pol.one: {aExp}"
      else
        throwError "proveLogPol: unhandled Pol expression: {tv}"
  let res ← emitPolProof tv ls pf
  if tv != e then modify fun st => { st with polCache := st.polCache.insert e res }
  return res

end

open Elab Tactic in
elab "prove_smallJ_depth" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let some (lhs, rhs) := matchLe? gType
      | throwError "prove_smallJ_depth: goal is not an inequality: {gType}"
    let .app (.const ``QL.MLKEMn256.treeDepth _) e := lhs.consumeMData
      | throwError "prove_smallJ_depth: LHS is not `treeDepth e`: {lhs}"
    let some dTarget := natLit? rhs
      | throwError "prove_smallJ_depth: RHS is not a Nat literal: {rhs}"
    let t0 ← IO.monoMsNow
    let polRef ← IO.mkRef ({} : PolEvalMeta.State)
    let ((b, pf), stD) ← (proveDepthCore boundaryStop (fullBoundaryHook polRef) e).run {}
    let stP ← polRef.get
    let t1 ← IO.monoMsNow
    let d ← match b with
      | .const d => pure d
      | .param _ => throwError "prove_smallJ_depth: unexpected param bound"
    traceLog s!"[depth] walk done in {t1 - t0} ms: D={d}, entries={stD.entries.size}, polNodes={stP.polNodes}, substNodes={stP.substNodes}, natNodes={stP.natNodes}"
    let fullPf := DepthCoreMeta.wrapLiveBindings stD.entries pf
    let t2 ← IO.monoMsNow
    traceLog s!"[depth] wrapLiveBindings done in {t2 - t1} ms (assigning to kernel)..."
    logInfo m!"prove_smallJ_depth: computed D = {d} (target {dTarget}), total entries={stD.entries.size}, polNodes={stP.polNodes}, substNodes={stP.substNodes}, natNodes={stP.natNodes}"
    if d > dTarget then
      throwError "prove_smallJ_depth: computed D = {d} > target {dTarget}"
    let pfFinal :=
      if d == dTarget then fullPf
      else mkApp5 (mkConst ``td_mono) e (mkNatLit d) (mkNatLit dTarget) fullPf (mkNatLeProof d dTarget)
    goal.assign pfFinal

open Elab Tactic in
elab "prove_smallJ_nat_pow" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let some (lhs, rhs) := matchLe? gType
      | throwError "prove_smallJ_nat_pow: goal is not an inequality: {gType}"
    -- Extract target exponent `eTarget` from `2 ^ eTarget`
    let rhsC := rhs.consumeMData
    let eTarget? :=
      if rhsC.getAppFn.isConstOf ``Nat.pow && rhsC.getAppNumArgs == 2 then natLit? rhsC.getAppArgs[1]!
      else if rhsC.getAppFn.isConstOf ``HPow.hPow && rhsC.getAppNumArgs == 6 then natLit? rhsC.getAppArgs[5]!
      else none
    let some eTarget := eTarget?
      | throwError "prove_smallJ_nat_pow: RHS is not `2 ^ E`: {rhs}"
    let t0 ← IO.monoMsNow
    let ((ek, pf), stP) ← (proveNatLogBound lhs).run {}
    let t1 ← IO.monoMsNow
    traceLog s!"[nat_pow] walk done in {t1 - t0} ms: E={ek}, entries={stP.entries.size}, polNodes={stP.polNodes}, substNodes={stP.substNodes}, natNodes={stP.natNodes}"
    let fullPf := DepthCoreMeta.wrapLiveBindings stP.entries pf
    let t2 ← IO.monoMsNow
    traceLog s!"[nat_pow] wrapLiveBindings done in {t2 - t1} ms (assigning to kernel)..."
    logInfo m!"prove_smallJ_nat_pow: computed E = {ek} (target {eTarget}), total entries={stP.entries.size}, polNodes={stP.polNodes}, substNodes={stP.substNodes}, natNodes={stP.natNodes}"
    if ek > eTarget then
      throwError "prove_smallJ_nat_pow: computed E = {ek} > target {eTarget}"
    let pfFinal :=
      if ek == eTarget then fullPf
      else mkApp5 (mkConst ``nat_le_pow_mono) lhs (mkNatLit ek) (mkNatLit eTarget) fullPf (mkNatLeProof ek eTarget)
    goal.assign pfFinal

open Elab Tactic in
elab "prove_smallJ_nat_pow_pair" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let .app (.app (.const ``And _) g1) g2 := gType.consumeMData
      | throwError "prove_smallJ_nat_pow_pair: expected `a ≤ 2 ^ E1 ∧ b ≤ 2 ^ E2`, got {gType}"
    let some (lhs1, rhs1) := matchLe? g1 | throwError "prove_smallJ_nat_pow_pair: bad g1"
    let some (lhs2, rhs2) := matchLe? g2 | throwError "prove_smallJ_nat_pow_pair: bad g2"
    let getExp (rhs : Expr) : Option Nat :=
      let rhsC := rhs.consumeMData
      if rhsC.getAppFn.isConstOf ``Nat.pow && rhsC.getAppNumArgs == 2 then natLit? rhsC.getAppArgs[1]!
      else if rhsC.getAppFn.isConstOf ``HPow.hPow && rhsC.getAppNumArgs == 6 then natLit? rhsC.getAppArgs[5]!
      else none
    let some eT1 := getExp rhs1 | throwError "prove_smallJ_nat_pow_pair: rhs1 not 2^E: {rhs1}"
    let some eT2 := getExp rhs2 | throwError "prove_smallJ_nat_pow_pair: rhs2 not 2^E: {rhs2}"
    let t0 ← IO.monoMsNow
    let (((e1, pf1), (e2, pf2)), stP) ← (do
      let r1 ← proveNatLogBound lhs1
      let r2 ← proveNatLogBound lhs2
      return (r1, r2)).run {}
    let t1 ← IO.monoMsNow
    traceLog s!"[nat_pow_pair] walk done in {t1 - t0} ms: E1={e1}, E2={e2}, entries={stP.entries.size}, polNodes={stP.polNodes}, substNodes={stP.substNodes}"
    if e1 > eT1 then throwError "prove_smallJ_nat_pow_pair: E1={e1} > target {eT1}"
    if e2 > eT2 then throwError "prove_smallJ_nat_pow_pair: E2={e2} > target {eT2}"
    let pf1' := if e1 == eT1 then pf1 else mkApp5 (mkConst ``nat_le_pow_mono) lhs1 (mkNatLit e1) (mkNatLit eT1) pf1 (mkNatLeProof e1 eT1)
    let pf2' := if e2 == eT2 then pf2 else mkApp5 (mkConst ``nat_le_pow_mono) lhs2 (mkNatLit e2) (mkNatLit eT2) pf2 (mkNatLeProof e2 eT2)
    let pairPf := mkApp4 (mkConst ``And.intro) g1 g2 pf1' pf2'
    let fullPf := DepthCoreMeta.wrapLiveBindings stP.entries pairPf
    let t2 ← IO.monoMsNow
    traceLog s!"[nat_pow_pair] wrapLiveBindings done in {t2 - t1} ms (assigning to kernel)..."
    logInfo m!"prove_smallJ_nat_pow_pair: computed E1 = {e1} (target {eT1}), E2 = {e2} (target {eT2}), entries={stP.entries.size}"
    goal.assign fullPf

end PolEvalMeta

end QL.MLKEMn256
