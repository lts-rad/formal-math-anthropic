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

/-! ### Exact-Exponent `_to` Variants (Zero Kernel `Nat.pow` Reduction!)

Each `_to` lemma takes an explicit literal exponent `E : ℕ` and a kernel-fast `Nat.ble ... E = true`
side condition (checked by `Eq.refl true` in ~5 steps without `Nat.size`/`WellFounded.fix`), so its
conclusion is syntactically `... ≤ 2 ^ E`. Combined with `mkNatPow2` producing the exact same
`HPow.hPow` term, Lean's kernel verifies `isDefEq` by syntactic identity without ever invoking
`reduce_nat` on `Nat.pow 2 E` — even when `E > 10^13`! -/

theorem nat_add_le_pow_to {a b ea eb E : ℕ} (ha : a ≤ 2 ^ ea) (hb : b ≤ 2 ^ eb)
    (hE : Nat.ble (Nat.add (fastMax ea eb) 1) E = true) : a + b ≤ 2 ^ E :=
  nat_le_pow_mono (nat_add_le_pow ha hb) (by
    have h := Nat.ble_eq.mp hE
    rw [fastMax_eq_max] at h; exact h)

theorem nat_succ_le_pow_to {a ea E : ℕ} (ha : a ≤ 2 ^ ea)
    (hE : Nat.ble (Nat.add ea 1) E = true) : a + 1 ≤ 2 ^ E :=
  nat_le_pow_mono (nat_succ_le_pow ha) (Nat.ble_eq.mp hE)

theorem nat_mul_le_pow_to {a b ea eb E : ℕ} (ha : a ≤ 2 ^ ea) (hb : b ≤ 2 ^ eb)
    (hE : Nat.ble (Nat.add ea eb) E = true) : a * b ≤ 2 ^ E :=
  nat_le_pow_mono (nat_mul_le_pow ha hb) (Nat.ble_eq.mp hE)

theorem nat_max_le_pow_to {a b ea eb E : ℕ} (ha : a ≤ 2 ^ ea) (hb : b ≤ 2 ^ eb)
    (hE : Nat.ble (fastMax ea eb) E = true) : Max.max a b ≤ 2 ^ E :=
  nat_le_pow_mono (nat_max_le_pow ha hb) (by
    have h := Nat.ble_eq.mp hE
    rw [fastMax_eq_max] at h; exact h)

theorem nat_min_le_pow_to {a b ea eb E : ℕ} (ha : a ≤ 2 ^ ea) (hb : b ≤ 2 ^ eb)
    (hE : Nat.ble (cond (Nat.ble ea eb) ea eb) E = true) : Min.min a b ≤ 2 ^ E :=
  nat_le_pow_mono (nat_min_le_pow ha hb) (by
    have h := Nat.ble_eq.mp hE
    cases hle : Nat.ble ea eb
    · simp only [hle, Bool.cond_false] at h
      exact le_trans (min_le_right ea eb) h
    · simp only [hle, Bool.cond_true] at h
      exact le_trans (min_le_left ea eb) h)

theorem nat_pow_le_pow_to {a b ea E : ℕ} (ha : a ≤ 2 ^ ea)
    (hE : Nat.ble (Nat.mul ea b) E = true) : a ^ b ≤ 2 ^ E :=
  nat_le_pow_mono (nat_pow_le_pow ha) (Nat.ble_eq.mp hE)

theorem nat_pow2_le_pow_to {b E : ℕ} (hE : Nat.ble b E = true) : Nat.pow 2 b ≤ 2 ^ E :=
  Nat.pow_le_pow_right (by omega) (Nat.ble_eq.mp hE)

theorem nat_hpow2_le_pow_to {b E : ℕ} (hE : Nat.ble b E = true) : (2 : ℕ) ^ b ≤ 2 ^ E :=
  Nat.pow_le_pow_right (by omega) (Nat.ble_eq.mp hE)

theorem nat_size_le_pow_to {a ea E : ℕ} (ha : a ≤ 2 ^ ea)
    (hE : Nat.ble (fastSize (Nat.add ea 1)) E = true) : a.size ≤ 2 ^ E :=
  nat_le_pow_mono (nat_size_le_pow ha)
    (le_trans (size_le_fastSize (ea + 1)) (Nat.ble_eq.mp hE))

theorem nat_log2_le_pow_to {a ea E : ℕ} (ha : a ≤ 2 ^ ea)
    (hE : Nat.ble (fastSize (Nat.add ea 1)) E = true) : a.log2 ≤ 2 ^ E :=
  nat_le_pow_mono (nat_log2_le_pow ha)
    (le_trans (size_le_fastSize (ea + 1)) (Nat.ble_eq.mp hE))

theorem nat_ite_le_pow_to {c : Prop} [Decidable c] {a b ea eb E : ℕ}
    (ha : a ≤ 2 ^ ea) (hb : b ≤ 2 ^ eb)
    (hE : Nat.ble (fastMax ea eb) E = true) : (if c then a else b) ≤ 2 ^ E :=
  nat_le_pow_mono (nat_ite_le_pow ha hb) (by
    have h := Nat.ble_eq.mp hE
    rw [fastMax_eq_max] at h; exact h)

theorem leafCount_nat_le_pow_to {n e E : ℕ} (hn : n ≤ 2 ^ e)
    (hE : Nat.ble (Nat.add e 2) E = true) : QL.leafCount n ≤ 2 ^ E :=
  nat_le_pow_mono (leafCount_nat_le_pow hn) (Nat.ble_eq.mp hE)

theorem leafCount_pol_val_list_le_pow_to (d : Pol) {ls : LogSummary} (hs : LogPolLe d ls) (E : ℕ)
    (hE : Nat.ble (Nat.add ls.tiers (fastMax 19 (fastMax (Nat.add ls.eb 4) (Nat.add (Nat.add ls.count ls.ed) 14)))) E = true) :
    QL.leafCount (List.map (fun t => (t.factor.lead + 1, t.factor.exp, List.map pol_spread t.monos)) d.tiers) ≤ 2 ^ E :=
  nat_le_pow_mono (leafCount_pol_val_list_le_pow d hs) (by
    have h := Nat.ble_eq.mp hE
    simp only [fastMax_eq_max] at h; exact h)

theorem pol_val_E_le_pow_to (d : Pol) {ls : LogSummary} (hs : LogPolLe d ls) (E : ℕ)
    (hE : Nat.ble (fastMax ls.eb (Nat.add (fastSize ls.width) ls.ed)) E = true) :
    List.foldr max 0 (List.map (fun t => max t.factor.exp t.deg) d.tiers) ≤ 2 ^ E :=
  nat_le_pow_mono (pol_val_E_le_pow d hs) (by
    have h := Nat.ble_eq.mp hE
    rw [fastMax_eq_max] at h
    exact le_trans (max_le_max_left ls.eb (Nat.add_le_add_right (size_le_fastSize ls.width) ls.ed)) h)

theorem pol_flat_top_degAt_le_pow_to (d : Pol) (j : ℕ) {ls : LogSummary} (hs : LogPolLe d ls) (E : ℕ)
    (hE : Nat.ble (Nat.add (fastSize ls.width) ls.ed) E = true) :
    d.flat.top (fun x => x.degAt j) ≤ 2 ^ E :=
  nat_le_pow_mono (pol_flat_top_degAt_le_pow d j hs)
    (le_trans (Nat.add_le_add_right (size_le_fastSize ls.width) ls.ed) (Nat.ble_eq.mp hE))

theorem pol_flat_bits_le_pow_to (p : Pol) {ls : LogSummary} (hs : LogPolLe p ls) (E : ℕ)
    (hE : Nat.ble (Nat.add (fastMax ls.eb (fastSize (Nat.mul 3 ls.tiers))) 1) E = true) :
    p.flat.bits ≤ 2 ^ E :=
  nat_le_pow_mono hs.flat_bits_le_pow (by
    have h := Nat.ble_eq.mp hE
    rw [fastMax_eq_max] at h
    exact le_trans (Nat.add_le_add_right (max_le_max_left ls.eb (size_le_fastSize (3 * ls.tiers))) 1) h)

theorem pol_flat_deg_le_pow_to (p : Pol) {ls : LogSummary} (hs : LogPolLe p ls) (E : ℕ)
    (hE : Nat.ble (Nat.add (fastSize ls.width) ls.ed) E = true) :
    p.flat.deg ≤ 2 ^ E :=
  nat_le_pow_mono hs.flat_deg_le_pow
    (le_trans (Nat.add_le_add_right (size_le_fastSize ls.width) ls.ed) (Nat.ble_eq.mp hE))

theorem pol_top_headD_deg_le_pow_to (p : Pol) {ls : LogSummary} (hs : LogPolLe p ls) (E : ℕ)
    (hE : Nat.ble ls.ed E = true) :
    p.top (fun a => (a.headD 0).deg) ≤ 2 ^ E :=
  nat_le_pow_mono hs.top_headD_deg_le_pow (Nat.ble_eq.mp hE)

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

theorem factor_bits_above_log_to {n e en ee E : ℕ} (hn : n ≤ 2 ^ en) (he : e ≤ 2 ^ ee)
    (hE : Nat.ble (Nat.add (fastMax (fastSize (Nat.add en 3)) ee) 1) E = true) :
    (Factor.above n e).bits ≤ 2 ^ E :=
  nat_le_pow_mono (factor_bits_above_log hn he) (by
    have h := Nat.ble_eq.mp hE
    rw [fastMax_eq_max] at h
    exact le_trans (Nat.add_le_add_right (max_le_max_right ee (size_le_fastSize (en + 3))) 1) h)

theorem factor_bits_mk_log_to {l e el ee E : ℕ} (hl : l ≤ 2 ^ el) (he : e ≤ 2 ^ ee)
    (hE : Nat.ble (Nat.add (fastMax (fastSize (Nat.add el 1)) ee) 1) E = true) :
    (Factor.mk l e).bits ≤ 2 ^ E :=
  nat_le_pow_mono (factor_bits_mk_log hl he) (by
    have h := Nat.ble_eq.mp hE
    rw [fastMax_eq_max] at h
    exact le_trans (Nat.add_le_add_right (max_le_max_right ee (size_le_fastSize (el + 1))) 1) h)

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

/-! ### 1-Line `PBd.*` and `Ctx.Bounds.*` Wrappers (Avoid Exposing `Pol.add`/`Pol.subst` to `.proj` Defeq) -/

theorem nat_le_pow_of_keep {a e : ℕ} (h : a ≤ 2 ^ e) : QL.Named.keep a ≤ 2 ^ e := h

theorem LogPolLe.of_keep {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.keep p) s := h

theorem LogSubstLe.of_keep {σ : ℕ → Pol × Pol} {w : ℕ} {s : LogSummary} (h : LogSubstLe σ w s) :
    LogSubstLe (QL.Named.keep σ) w s := h

theorem LogPolLe.of_pbd_add {p1 p2 : Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe p1 s1) (h2 : LogPolLe p2 s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.add.xdata p1 p2) (lAddCap s1 s2) :=
  LogPolLe.of_add h1 h2

theorem LogPolLe.of_pbd_max {p1 p2 : Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe p1 s1) (h2 : LogPolLe p2 s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.max.xdata p1 p2) (lMaxCap s1 s2) :=
  LogPolLe.of_max h1 h2

theorem LogPolLe.of_pbd_min {p1 p2 : Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe p1 s1) (h2 : LogPolLe p2 s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.min.xdata p1 p2) (LogSummary.max s1 s2) :=
  LogPolLe.of_min h1 h2

theorem LogPolLe.of_pbd_mul {p1 p2 : Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe p1 s1) (h2 : LogPolLe p2 s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.mul.xdata p1 p2)
      (LogSummary.max s1 (LogSummary.max s2 (lMulCap s1 s2))) :=
  LogPolLe.of_ite h1 (LogPolLe.of_ite h2 (LogPolLe.of_mul h1 h2))

theorem LogPolLe.of_pbd_succ_mul {p1 p2 : Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe p1 s1) (h2 : LogPolLe p2 s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.succ_mul.xdata p1 p2) (lMulCap s1 s2) :=
  LogPolLe.of_mul h1 h2

theorem LogPolLe.of_pbd_along {p : Pol} {σ : ℕ → Pol × Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe p s1) (h2 : LogSubstLe σ s1.width s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.along.xdata p σ) (lSubstCap s1 s2) :=
  LogPolLe.of_subst h1 h2

theorem LogPolLe.of_pbd_le {p : Pol} {c : (BinaryTree × Pol) × (ℕ → Pol × Pol)} {s1 s2 : LogSummary}
    (h1 : LogPolLe p s1) (h2 : LogSubstLe c.2 s1.width s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.le.xdata p c) (lSubstCap s1 s2) :=
  LogPolLe.of_subst h1 h2

theorem LogPolLe.of_pbd_of_bounds {p : Pol} {σ : ℕ → Pol × Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe p s1) (h2 : LogSubstLe σ s1.width s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.of_bounds.xdata p σ) (lSubstCap s1 s2) :=
  LogPolLe.of_subst h1 h2

theorem LogPolLe.of_pbd_older {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.older.xdata p) (lShiftCap s) :=
  LogPolLe.of_shift h

theorem LogPolLe.of_pbd_succ_pow {p : Pol} {s : LogSummary} {k ek : ℕ}
    (h : LogPolLe p s) (hk : k ≤ 2 ^ ek) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.succ_pow.xdata p k) (lPowCap s ek) :=
  LogPolLe.of_pow_log h hk

theorem LogPolLe.of_pbd_lg {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.lg.xdata p) (lLgCap s) :=
  LogPolLe.of_lg h

theorem LogPolLe.of_pbd_const {c ec : ℕ} (hc : c ≤ 2 ^ ec) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata c) ⟨Nat.add (fastSize (Nat.add ec 4)) 1, 0, 0, 0, 1⟩ := by
  have h := LogPolLe.of_one_above_log (nat_succ_le_pow hc) nat_le_pow_zero
  have hs : (ec + 4).size ≤ fastSize (Nat.add ec 4) := size_le_fastSize (Nat.add ec 4)
  exact h.mono (by change Max.max (ec + 4).size 0 + 1 ≤ fastSize (Nat.add ec 4) + 1; omega)
    (le_refl _) (le_refl _) (le_refl _) (le_refl _)

theorem LogPolLe.of_pbd_two_pow {k ek : ℕ} (hk : k ≤ 2 ^ ek) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.two_pow.xdata k) ⟨ek, 0, 0, 0, 1⟩ :=
  LogPolLe.of_one_mk0_log hk

theorem LogPolLe.of_pbd_sz :
    LogPolLe QL.Named.Library.Poly.QL.PBd.sz.xdata ⟨0, 1, 1, 1, 1⟩ :=
  LogPolLe.of_one_general factor_one_lead_lt factor_bits_one_le (by decide) (by decide)

theorem LogPolLe.of_pbd_part (j : ℕ) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.part.xdata j) ⟨0, j + 2, 0, 1, 1⟩ :=
  LogPolLe.of_self_fst j

theorem LogPolLe.of_pbd_of_over {p q : Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe p s1) (h2 : LogPolLe q s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.of_over.xdata p q)
      (lSubstCap s1 (lConsCap s2 ⟨0, Nat.add (fastMax s1.width 1) 1, 0, 1, 1⟩)) := by
  have hself : LogSubstLe Pol.self (Max.max s1.width 1) ⟨0, Nat.add (fastMax s1.width 1) 1, 0, 1, 1⟩ := by
    rw [fastMax_eq_max]; exact LogSubstLe.of_self _
  exact LogPolLe.of_subst h1 (LogSubstLe.of_cons h2 hself)

theorem LogPolLe.of_pbd_of_ext {p q : Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe p s1) (h2 : LogPolLe q s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.of_ext.xdata p q)
      (lSubstCap s1 (lConsCap s2 ⟨0, Nat.add (fastMax s1.width 1) 1, 0, 1, 1⟩)) :=
  LogPolLe.of_pbd_of_over h1 h2

theorem LogPolLe.of_pbd_of_ext_fun {p q : Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe p s1) (h2 : LogPolLe q s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.of_ext_fun.xdata p q)
      (lSubstCap s1 (lConsCap s2 ⟨0, Nat.add (fastMax s1.width 1) 1, 0, 1, 1⟩)) :=
  LogPolLe.of_pbd_of_ext h1 h2

@[reducible] def lPbdSumMemCap (s1 s2 : LogSummary) : LogSummary :=
  let sh := lSumHeadCap s1
  lAddCap (lSubstCap sh (lConsCap (lAddCap s2 s2) ⟨0, Nat.add (fastMax sh.width 1) 1, 0, 1, 1⟩)) ⟨4, 0, 0, 0, 1⟩

theorem LogPolLe.of_pbd_sum_mem {p q : Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe p s1) (h2 : LogPolLe q s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.sum_mem.xdata p q) (lPbdSumMemCap s1 s2) := by
  have hsh := LogPolLe.of_sumHead h1
  have hself : LogSubstLe Pol.self (Max.max (lSumHeadCap s1).width 1)
      ⟨0, Nat.add (fastMax (lSumHeadCap s1).width 1) 1, 0, 1, 1⟩ := by
    rw [fastMax_eq_max]; exact LogSubstLe.of_self _
  have hc1 : LogPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata 1) ⟨4, 0, 0, 0, 1⟩ :=
    LogPolLe.of_pbd_const (c := 1) (ec := 1) (by decide)
  exact LogPolLe.of_pbd_add (LogPolLe.of_subst hsh (LogSubstLe.of_cons (LogPolLe.of_pbd_add h2 h2) hself)) hc1

@[reducible] def lPbdPolValCap (s0 s1 s2 s3 : LogSummary) : LogSummary :=
  lAddCap (lSubstCap s3 (lConsCap s0 (lConsCap s1 (LogSummary.max s2 s2)))) ⟨4, 0, 0, 0, 1⟩

theorem LogPolLe.of_pbd_pol_val {p0 p1 p2 p3 : Pol} {s0 s1 s2 s3 : LogSummary}
    (h0 : LogPolLe p0 s0) (h1 : LogPolLe p1 s1) (h2 : LogPolLe p2 s2) (h3 : LogPolLe p3 s3) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.pol_val.xdata p0 p1 p2 p3) (lPbdPolValCap s0 s1 s2 s3) := by
  have hc1 : LogPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata 1) ⟨4, 0, 0, 0, 1⟩ :=
    LogPolLe.of_pbd_const (c := 1) (ec := 1) (by decide)
  exact LogPolLe.of_pbd_add
    (LogPolLe.of_subst h3 (LogSubstLe.of_cons h0 (LogSubstLe.of_cons h1 (LogSubstLe.of_const _ h2 h2)))) hc1

theorem LogPolLe.of_pbd_of_fiber {p q : Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe p s1) (h2 : LogPolLe q s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.of_fiber.xdata p q)
      (lSubstCap s1 (LogSummary.max s2 s2)) :=
  LogPolLe.of_subst h1 (LogSubstLe.of_const _ h2 h2)

theorem LogPolLe.of_pbd_via {p q : Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe p s1) (h2 : LogPolLe q s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.via.xdata p q)
      (lSubstCap s1 (LogSummary.max s2 s2)) :=
  LogPolLe.of_subst h1 (LogSubstLe.of_const _ h2 h2)

theorem LogPolLe.of_pbd_cases {p1 p2 : Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe p1 s1) (h2 : LogPolLe p2 s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.cases.xdata p1 p2) (lMaxCap s1 s2) :=
  LogPolLe.of_max h1 h2

theorem LogPolLe.of_pbd_cond {p1 p2 : Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe p1 s1) (h2 : LogPolLe p2 s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.cond.xdata p1 p2) (lMaxCap s1 s2) :=
  LogPolLe.of_max h1 h2

theorem LogPolLe.of_pbd_better {p1 p2 : Pol} {s1 s2 : LogSummary}
    (h1 : LogPolLe p1 s1) (h2 : LogPolLe p2 s2) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.better.xdata p1 p2) (LogSummary.max s1 s2) :=
  LogPolLe.of_min h1 h2

theorem LogPolLe.of_pbd_give {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.give.xdata p) (lShiftCap s) :=
  LogPolLe.of_shift h

theorem LogPolLe.of_pbd_weaken {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.weaken.xdata p) (lShiftCap s) :=
  LogPolLe.of_shift h

theorem LogPolLe.of_pbd_allow {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.allow.xdata p) (lShiftCap s) :=
  LogPolLe.of_shift h

theorem LogPolLe.of_pbd_clog_two {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.clog_two.xdata p) (lLgCap s) :=
  LogPolLe.of_lg h

theorem LogPolLe.of_pbd_leafCount_un {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.leafCount_un.xdata p) (lAddCap s ⟨4, 0, 0, 0, 1⟩) :=
  LogPolLe.of_pbd_add h (LogPolLe.of_pbd_const (ec := 1) (by decide))

theorem LogPolLe.of_pbd_bitSize {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.bitSize.xdata p)
      (LogSummary.max ⟨4, 0, 0, 0, 1⟩ (LogSummary.max s (lMulCap ⟨4, 0, 0, 0, 1⟩ s))) :=
  LogPolLe.of_pbd_mul (LogPolLe.of_pbd_const (c := 2) (ec := 2) (by decide)) h

theorem LogPolLe.of_pbd_pow {p : Pol} {s : LogSummary} {k ek : ℕ}
    (h : LogPolLe p s) (hk : k ≤ 2 ^ ek) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.pow.xdata p k) (lMaxCap (lPowCap s ek) ⟨1, 0, 0, 0, 1⟩) :=
  LogPolLe.of_pbd_max (LogPolLe.of_pbd_succ_pow h hk) (LogPolLe.of_pbd_two_pow (ek := 1) (by decide))

theorem LogPolLe.of_pbd_newest : LogPolLe QL.Named.Library.Poly.QL.PBd.newest.xdata ⟨0, 2, 0, 1, 1⟩ :=
  LogPolLe.of_pbd_part 0

theorem LogPolLe.of_pbd_var : LogPolLe QL.Named.Library.Poly.QL.PBd.var.xdata ⟨0, 2, 0, 1, 1⟩ :=
  LogPolLe.of_pbd_part 0

theorem LogPolLe.of_pbd_allowed : LogPolLe QL.Named.Library.Poly.QL.PBd.allowed.xdata ⟨0, 2, 0, 1, 1⟩ :=
  LogPolLe.of_pbd_part 0

theorem LogPolLe.of_pbd_one_of_two : LogPolLe QL.Named.Library.Poly.QL.PBd.one_of_two.xdata ⟨0, 2, 0, 1, 1⟩ :=
  LogPolLe.of_pbd_part 0

theorem LogPolLe.of_pbd_two_of_two :
    LogPolLe QL.Named.Library.Poly.QL.PBd.two_of_two.xdata (lShiftCap ⟨0, 1, 1, 1, 1⟩) :=
  LogPolLe.of_pbd_older LogPolLe.of_pbd_sz

theorem LogPolLe.of_pbd_id_div {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.div.xdata p) s := h
theorem LogPolLe.of_pbd_id_fin_val {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.fin_val.xdata p) s := h
theorem LogPolLe.of_pbd_id_min_left {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.min_left.xdata p) s := h
theorem LogPolLe.of_pbd_id_min_right {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.min_right.xdata p) s := h
theorem LogPolLe.of_pbd_id_of_le {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.of_le.xdata p) s := h
theorem LogPolLe.of_pbd_id_of_lt {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.of_lt.xdata p) s := h
theorem LogPolLe.of_pbd_id_of_pull {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.of_pull.xdata p) s := h
theorem LogPolLe.of_pbd_id_of_sub {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.of_sub.xdata p) s := h
theorem LogPolLe.of_pbd_id_pull {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.pull.xdata p) s := h
theorem LogPolLe.of_pbd_id_sub {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.sub.xdata p) s := h
theorem LogPolLe.of_pbd_id_val {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.val.xdata p) s := h
theorem LogPolLe.of_pbd_id_weakenSub {p : Pol} {s : LogSummary} (h : LogPolLe p s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.weakenSub.xdata p) s := h
theorem LogPolLe.of_pbd_size {d : (BinaryTree × Pol) × Pol} {s : LogSummary} (h : LogPolLe d.2 s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.size.xdata d) s := h
theorem LogPolLe.of_pbd_length {d : (BinaryTree × Pol) × Pol} {s : LogSummary} (h : LogPolLe d.2 s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.length.xdata d) s := h
theorem LogPolLe.of_pbd_card_fin {d : (BinaryTree × Pol) × Pol} {s : LogSummary} (h : LogPolLe d.2 s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.card_fin.xdata d) s := h
theorem LogPolLe.of_pbd_cells {d : (BinaryTree × Pol) × Pol} {s : LogSummary} (h : LogPolLe d.2 s) :
    LogPolLe (QL.Named.Library.Poly.QL.PBd.cells.xdata d) s := h

theorem LogSubstLe.of_bounds_toOver {σ : ℕ → Pol × Pol} {p : Pol} {w : ℕ} {sP sσ : LogSummary}
    (hP : LogPolLe p sP) (hσ : LogSubstLe σ (Max.max w 1) sσ) :
    LogSubstLe (QL.Named.Library.Poly.QL.Ctx.Bounds.toOver.xdata σ p) w (lConsCap sP sσ) :=
  LogSubstLe.of_cons hP hσ

theorem LogSubstLe.of_bounds_older {σ : ℕ → Pol × Pol} {w : ℕ} {s : LogSummary}
    (h : LogSubstLe σ w s) :
    LogSubstLe (QL.Named.Library.Poly.QL.Ctx.Bounds.older.xdata σ) w (lShiftCap s) :=
  LogSubstLe.of_shift h

theorem LogSubstLe.of_bounds_trans {σ τ : ℕ → Pol × Pol} {w : ℕ} {sτ sσ : LogSummary}
    (hτ : LogSubstLe τ w sτ) (hσ : LogSubstLe σ sτ.width sσ) :
    LogSubstLe (QL.Named.Library.Poly.QL.Ctx.Bounds.trans.xdata σ τ) w (lSubstCap sτ sσ) := by
  unfold QL.Named.Library.Poly.QL.Ctx.Bounds.trans.xdata QL.Named.keep
  exact LogSubstLe.of_recall (n := 128) (LogSubstLe.of_trans hτ hσ)

theorem LogSubstLe.of_bounds_of_sz {p : Pol} {w : ℕ} {s : LogSummary}
    (hp : LogPolLe p s) :
    LogSubstLe (QL.Named.Library.Poly.QL.Ctx.Bounds.of_sz.xdata p) w (LogSummary.max s s) :=
  LogSubstLe.of_const w hp hp

theorem LogSubstLe.of_bounds_same (w : ℕ) :
    LogSubstLe QL.Named.Library.Poly.QL.Ctx.Bounds.same.xdata w ⟨0, w + 1, 0, 1, 1⟩ :=
  LogSubstLe.of_self w

theorem LogSubstLe.of_bounds_of_parts (w : ℕ) :
    LogSubstLe QL.Named.Library.Poly.QL.Ctx.Bounds.of_parts.xdata w ⟨0, w + 1, 0, 1, 1⟩ :=
  LogSubstLe.of_self w

theorem LogSubstLe.of_bounds_refl (w : ℕ) :
    LogSubstLe QL.Named.Library.Poly.QL.Ctx.Bounds.refl.xdata w ⟨0, w + 1, 0, 1, 1⟩ :=
  LogSubstLe.of_self w

theorem LogSubstLe.of_bounds_pull {σ : ℕ → Pol × Pol} {w : ℕ} {s : LogSummary}
    (h : LogSubstLe σ w s) :
    LogSubstLe (QL.Named.Library.Poly.QL.Ctx.Bounds.pull.xdata σ) w s := h

theorem LogPolLe.of_dite {c : Prop} [Decidable c] {P : c → Pol} {Q : ¬ c → Pol} {s t : LogSummary}
    (hP : ∀ h, LogPolLe (P h) s) (hQ : ∀ h, LogPolLe (Q h) t) :
    LogPolLe (dite c P Q) (LogSummary.max s t) := by
  split
  · exact (hP _).mono (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _)
  · exact (hQ _).mono (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _)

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
  | zero => exact h0.mono (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _)
  | succ k =>
    cases k with
    | zero => exact h1.mono (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _)
    | succ _ => omega

theorem LogPolLe.of_un_const_2 (c : ℕ) {s0 s1 : LogSummary}
    (h0 : LogPolLe (unConstBr0 c).2 s0)
    (h1 : LogPolLe (unConstBr1 c).2 s1) :
    LogPolLe (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata c).2 (LogSummary.max s0 s1) := by
  change LogPolLe (Nat.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (unConstBr0 c) (fun _ _ => unConstBr1 c) (min (c / 64) 1)).2 _
  have hle : min (c / 64) 1 ≤ 1 := Nat.min_le_right _ _
  cases h : min (c / 64) 1 with
  | zero => exact h0.mono (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _)
  | succ k =>
    cases k with
    | zero => exact h1.mono (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _)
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
  · exact h0.mono (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _)
  · exact h1.mono (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _)

theorem LogPolLe.of_unary_ext_2 (h : Pol → (BinaryTree × Pol) × Pol) (p : Pol) {s0 s1 : LogSummary}
    (h0 : LogPolLe (unaryExtInl h p).2 s0)
    (h1 : LogPolLe (unaryExtInr h p).2 s1) :
    LogPolLe (QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata h p).2 (LogSummary.max s0 s1) := by
  change LogPolLe (PSum.rec (motive := fun _ => (BinaryTree × Pol) × Pol)
    (fun _ => unaryExtInl h p) (fun _ => unaryExtInr h p)
    (if unread : (p.top fun x => (x.headD 0).deg) = 0 then PSum.inl unread else PSum.inr unread)).2 _
  split
  · exact h0.mono (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _)
  · exact h1.mono (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _)

/-! ## 3. Compiled Proof-Producing Engine (`PolEvalMeta`) -/

namespace PolEvalMeta

open Lean Meta DepthCoreMeta

structure State where
  fvarDef        : Std.HashMap FVarId (Expr × Expr) := {}
  valToFVar      : Std.HashMap Expr Expr := {}
  entries        : Array LetEntry := #[]
  polCache       : Std.HashMap Expr (LogSummary × Expr) := {}
  pairCache      : Std.HashMap Expr (LogSummary × LogSummary × Expr) := {}
  unaryPolCache  : Std.HashMap (Expr × Nat × Nat × Nat × Nat × Nat) (LogSummary × LogSummary × Expr) := {}
  substCache     : Std.HashMap (Expr × Nat) (LogSummary × Expr) := {}
  natCache       : Std.HashMap Expr (Nat × Expr) := {}
  whnfCache      : Std.HashMap Expr Expr := {}
  whnfKeepCache  : Std.HashMap Expr Expr := {}
  eqCache        : Std.HashMap (Nat × Expr) (Expr × Option Expr) := {}
  stepFnCache    : Std.HashMap (Name × Nat) Expr := {}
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

private def natHPowInst : Expr :=
  mkApp3 (mkConst ``instHPow [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
    (mkApp2 (mkConst ``NPow.toPow [0]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Monoid.toNPow [0]) (mkConst ``Nat) (mkConst ``Nat.instMonoid)))

/-- Canonical `(2 : ℕ) ^ e` expression — syntactically identical to Lean/Mathlib's elaboration of
`2 ^ e`, so kernel `isDefEq` succeeds by O(1) structural identity without ever calling
`reduce_nat` on `Nat.pow 2 e`. -/
def mkNatPow2 (e : Nat) : Expr :=
  mkApp6 (mkConst ``HPow.hPow [0, 0, 0])
    (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
    natHPowInst (mkNatLit 2) (mkNatLit e)

private def boolTrueRefl : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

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

def emitPairProof (x : Expr) (s1 s2 : LogSummary) (pf : Expr) : PolM (LogSummary × LogSummary × Expr) := do
  let st ← get
  let idx := st.nextPfId
  let nm := Name.mkSimple s!"_hq_{idx}"
  let ty := mkApp3 (mkConst ``LogPolPair2Le) x (mkLogSummaryExpr s1) (mkLogSummaryExpr s2)
  let fid ← mkFreshFVarId
  let fv := mkFVar fid
  modify fun s => { s with
    pairCache := s.pairCache.insert x (s1, s2, fv)
    entries := s.entries.push { fvar := fid, name := nm, type := ty, val := pf }
    nextPfId := idx + 1 }
  return (s1, s2, fv)

def lsKey (ls : LogSummary) : Nat × Nat × Nat × Nat × Nat :=
  (ls.eb, ls.width, ls.ed, ls.count, ls.tiers)

def mkUnaryPolLeType (h : Expr) (ls s1 s2 : LogSummary) : Expr :=
  mkForall `q .default (mkConst ``QL.Pol) <|
    mkForall `hq .default (mkLogPolLeType (mkBVar 0) ls) <|
      mkApp3 (mkConst ``LogPolPair2Le) (mkApp h (mkBVar 1)) (mkLogSummaryExpr s1) (mkLogSummaryExpr s2)

def emitUnaryPolProof (h : Expr) (ls s1 s2 : LogSummary) (pf : Expr) : PolM (LogSummary × LogSummary × Expr) := do
  let st ← get
  let idx := st.nextPfId
  let nm := Name.mkSimple s!"_hu_{idx}"
  let ty := mkUnaryPolLeType h ls s1 s2
  let fid ← mkFreshFVarId
  let fv := mkFVar fid
  modify fun s => { s with
    unaryPolCache := s.unaryPolCache.insert (h, lsKey ls) (s1, s2, fv)
    entries := s.entries.push { fvar := fid, name := nm, type := ty, val := pf }
    nextPfId := idx + 1 }
  return (s1, s2, fv)

def mkUnaryDepthLeType (h : Expr) (ls : LogSummary) (dOut : Nat) : Expr :=
  mkForall `q .default (mkConst ``QL.Pol) <|
    mkForall `hq .default (mkLogPolLeType (mkBVar 0) ls) <|
      mkApp2 (mkConst ``TreeDepthOf) (mkApp h (mkBVar 1)) (mkNatLit dOut)

def emitUnaryDepthProof (h : Expr) (ls : LogSummary) (dOut : Nat) (pf : Expr) : DepthCoreMeta.M (Nat × Expr) := do
  let st ← get
  let idx := st.nextPfId
  let nm := Name.mkSimple s!"_hdu_{idx}"
  let ty := mkUnaryDepthLeType h ls dOut
  let fid ← mkFreshFVarId
  let fv := mkFVar fid
  modify fun s => { s with
    entries := s.entries.push { fvar := fid, name := nm, type := ty, val := pf }
    nextPfId := idx + 1 }
  return (dOut, fv)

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
  nm == `QL.Named.Library.Poly.QL.PBd.add.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.max.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.min.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.mul.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.succ_mul.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.along.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.le.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.of_bounds.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.older.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.succ_pow.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.lg.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.const.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.two_pow.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.sz.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.part.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.of_over.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.of_ext.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.of_ext_fun.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.of_fiber.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.via.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.cases.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.cond.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.better.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.give.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.weaken.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.allow.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.clog_two.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.leafCount_un.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.bitSize.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.pow.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.newest.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.var.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.allowed.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.one_of_two.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.two_of_two.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.div.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.fin_val.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.min_left.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.min_right.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.of_le.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.of_lt.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.of_pull.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.of_sub.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.pull.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.sub.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.val.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.weakenSub.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.size.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.length.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.card_fin.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.cells.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.sum_mem.xdata ||
  nm == `QL.Named.Library.Poly.QL.PBd.pol_val.xdata ||
  nm == `QL.Named.Library.Poly.QL.Ctx.Bounds.toOver.xdata ||
  nm == `QL.Named.Library.Poly.QL.Ctx.Bounds.older.xdata ||
  nm == `QL.Named.Library.Poly.QL.Ctx.Bounds.trans.xdata ||
  nm == `QL.Named.Library.Poly.QL.Ctx.Bounds.of_sz.xdata ||
  nm == `QL.Named.Library.Poly.QL.Ctx.Bounds.same.xdata ||
  nm == `QL.Named.Library.Poly.QL.Ctx.Bounds.of_parts.xdata ||
  nm == `QL.Named.Library.Poly.QL.Ctx.Bounds.refl.xdata ||
  nm == `QL.Named.Library.Poly.QL.Ctx.Bounds.pull.xdata ||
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

partial def whnfPol (e : Expr) (stopKeep : Bool := false) : PolM Expr := do
  let st ← get
  let cached? := if stopKeep then st.whnfKeepCache[e]? else st.whnfCache[e]?
  if let some r := cached? then return r
  if st.active.contains e || st.fuel == 0 then return e
  modify fun s => { s with fuel := s.fuel - 1, active := s.active.insert e }
  let r ← do
    if let some r1 ← peelNamedProj? e (fun x => whnfPol x false) then
      whnfPol r1 stopKeep
    else match e with
      | .letE _ ty v b _ =>
        if isSmallAtom v || DepthCoreMeta.usesBVarAtMostOnce 0 b then
          whnfPol (b.instantiate1 v) stopKeep
        else
          let fv ← internVal ty v
          whnfPol (b.instantiate1 fv) stopKeep
      | .mdata _ b => whnfPol b stopKeep
      | .fvar fid =>
        match (← get).fvarDef[fid]? with
        | some (_, v) => whnfPol v stopKeep
        | none => return e
      | .proj sn idx s =>
        let sv ← whnfPol s false
        match (← getEnv).find? sn with
        | some (.inductInfo ind) =>
          match ind.ctors with
          | [ctor] =>
            if sv.getAppFn.isConstOf ctor then
              let args := sv.getAppArgs
              let i := ind.numParams + idx
              if h : i < args.size then whnfPol args[i] stopKeep else return .proj sn idx sv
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
            if r != e then whnfPol r stopKeep else return e
          else return e
        | .fvar fid =>
          match (← get).fvarDef[fid]? with
          | some (_, v) =>
            let fn' ← whnfPol v false
            if fn' != v || fn' != fn then
              if fn'.isLambda && args.size > 0 then whnfPol (← cbnHeadBeta fn' args) stopKeep
              else whnfPol (mkAppN fn' args) stopKeep
            else return e
          | none => return e
        | .const nm lvls =>
          if stopPol nm || (← get).extraStopPol nm then return e
          else if nm == ``Prod.rec && args.size >= 5 then
            let f := args[3]!
            let pv ← whnfPol args[4]! false
            let (a, b) :=
              if pv.getAppFn.isConstOf ``Prod.mk && pv.getAppNumArgs == 4 then
                (pv.getAppArgs[2]!, pv.getAppArgs[3]!)
              else
                (.proj ``Prod 0 pv, .proj ``Prod 1 pv)
            let next ← if f.isLambda then cbnHeadBeta f (#[a, b] ++ args.extract 5 args.size)
              else pure (mkAppN (mkApp2 f a b) (args.extract 5 args.size))
            whnfPol next stopKeep
          else if nm == ``Prod.casesOn && args.size >= 5 then
            let pv ← whnfPol args[3]! false
            let f := args[4]!
            let (a, b) :=
              if pv.getAppFn.isConstOf ``Prod.mk && pv.getAppNumArgs == 4 then
                (pv.getAppArgs[2]!, pv.getAppArgs[3]!)
              else
                (.proj ``Prod 0 pv, .proj ``Prod 1 pv)
            let next ← if f.isLambda then cbnHeadBeta f (#[a, b] ++ args.extract 5 args.size)
              else pure (mkAppN (mkApp2 f a b) (args.extract 5 args.size))
            whnfPol next stopKeep
          else if nm == ``Thunk.get && args.size >= 2 then
            let tv ← whnfPol args[1]! false
            let tfn := tv.getAppFn
            let targs := tv.getAppArgs
            if tfn.isConstOf ``Thunk.mk && targs.size == 2 then
              whnfPol (mkAppN (mkApp targs[1]! (mkConst ``Unit.unit)) args[2:]) stopKeep
            else if tfn.isConstOf ``Thunk.pure && targs.size == 2 then
              whnfPol (mkAppN targs[1]! args[2:]) stopKeep
            else return e
          else if nm == ``QL.Named.keep && args.size >= 2 then
            if stopKeep && args.size == 2 then return e
            else whnfPol (mkAppN args[1]! args[2:]) stopKeep
          else if nm == ``QL.Named.memo && args.size >= 4 then
            whnfPol (mkAppN (mkApp args[3]! (mkConst ``Unit.unit)) args[4:]) stopKeep
          else if nm == ``QL.Named.remember && args.size >= 3 then
            let f := args[2]!
            let fTy := mkForall `x .default args[0]! args[1]!
            let p := mkApp4 (mkConst ``Prod.mk [0, 0]) fTy (mkConst ``Unit) f (mkConst ``Unit.unit)
            whnfPol (mkAppN p args[3:]) stopKeep
          else if nm == ``QL.MLKEMn256.unaryExtInl || nm == ``QL.MLKEMn256.unaryExtInr ||
                  nm == ``QL.MLKEMn256.unConstBr0 || nm == ``QL.MLKEMn256.unConstBr1 then
            match (← getEnv).find? nm with
            | some (.defnInfo info) =>
              let body := info.value.instantiateLevelParams info.levelParams lvls
              if body.isLambda && args.size > 0 then whnfPol (← cbnHeadBeta body args) stopKeep
              else whnfPol (mkAppN body args) stopKeep
            | _ => return e
          else if !(← mustStayLeaf nm) && isAdminDef nm then
            match (← getEnv).find? nm with
            | some (.defnInfo info) =>
              let body := info.value.instantiateLevelParams info.levelParams lvls
              if body.isLambda && args.size > 0 then whnfPol (← cbnHeadBeta body args) stopKeep
              else whnfPol (mkAppN body args) stopKeep
            | _ => return e
          else return e
        | _ =>
          if fn == e then return e
          let fn' ← whnfPol fn false
          if fn' != fn then
            if fn'.isLambda && args.size > 0 then whnfPol (← cbnHeadBeta fn' args) stopKeep
            else whnfPol (mkAppN fn' args) stopKeep
          else return e
  modify fun s =>
    if stopKeep then { s with whnfKeepCache := s.whnfKeepCache.insert e r, active := s.active.erase e }
    else { s with whnfCache := s.whnfCache.insert e r, active := s.active.erase e }
  return r

/-- Temporarily add any `fvarDef`-registered fvars occurring in `es` to `LocalContext`
so `Meta.inferType` can infer their types in O(1) without touching the rest of the DAG. -/
def withExprFVars {α : Type} (lookupFVar : FVarId → MetaM (Option (Expr × Expr)))
    (es : Array Expr) (act : MetaM α) : MetaM α := do
  let mut seen : Std.HashSet FVarId := {}
  let mut fids : Array FVarId := #[]
  let rec collect (x : Expr) : StateM (Std.HashSet FVarId × Array FVarId) Unit := do
    if !x.hasFVar then return
    match x with
    | .fvar fid =>
      let (s, a) ← get
      if !s.contains fid then
        set (s.insert fid, a.push fid)
    | .app f arg => collect f; collect arg
    | .proj _ _ y => collect y
    | .mdata _ y => collect y
    | .lam _ t b _ => collect t; collect b
    | .forallE _ t b _ => collect t; collect b
    | .letE _ t v b _ => collect t; collect v; collect b
    | _ => pure ()
  let mut st := (seen, fids)
  for e in es do
    st := (collect e).run st |>.2
  let mut lctx' ← getLCtx
  for fid in st.2 do
    if !lctx'.contains fid then
      if let some (ty, _) ← lookupFVar fid then
        lctx' := lctx'.mkLocalDecl fid `v ty .default .default
  withLCtx lctx' (← getLocalInstances) act

private def isTypeZeroFast : Expr → Bool
  | .const ``QL.Pol _ | .const ``QL.BinaryTree _ | .const ``Nat _ | .const ``Bool _ | .const ``Unit _ => true
  | .app (.app (.const ``Prod [0, 0]) a) b => isTypeZeroFast a && isTypeZeroFast b
  | .forallE _ d b _ => isTypeZeroFast d && isTypeZeroFast b
  | _ => false

private def getLevelFast (lookupFVar : FVarId → MetaM (Option (Expr × Expr))) (ty : Expr) : MetaM Lean.Level :=
  if isTypeZeroFast ty then pure Lean.Level.one
  else withExprFVars lookupFVar #[ty] (getLevel ty)

private def mkTransOpt (lookupFVar : FVarId → MetaM (Option (Expr × Expr)))
    (a b c : Expr) (h1? h2? : Option Expr) (ty? : Option (Expr × Lean.Level) := none) : MetaM (Option Expr) := do
  match h1?, h2? with
  | none, none => return none
  | some h1, none => return some h1
  | none, some h2 => return some h2
  | some h1, some h2 =>
    let (ty, u) ← match ty? with
      | some tl => pure tl
      | none =>
        withExprFVars lookupFVar #[a] do
          let ty ← withTransparency .reducible (inferType a)
          pure (ty, ← getLevelFast lookupFVar ty)
    return some (mkApp6 (mkConst ``Eq.trans [u]) ty a b c h1 h2)

private def mkCongrProj (lookupFVar : FVarId → MetaM (Option (Expr × Expr)))
    (sn : Name) (idx : Nat) (s sv heqS : Expr)
    (sTy? : Option (Expr × Lean.Level) := none) (pTy? : Option (Expr × Lean.Level) := none) : MetaM Expr := do
  let (sTy, u1) ← match sTy? with
    | some tl => pure tl
    | none =>
      withExprFVars lookupFVar #[s] do
        let ty ← withTransparency .reducible (inferType s)
        pure (ty, ← getLevelFast lookupFVar ty)
  let (pTy, u2) ← match pTy? with
    | some tl => pure tl
    | none =>
      withExprFVars lookupFVar #[s] do
        let ty ← withTransparency .reducible (inferType (.proj sn idx s))
        pure (ty, ← getLevelFast lookupFVar ty)
  let f := mkLambda `z .default sTy (.proj sn idx (.bvar 0))
  return mkApp6 (mkConst ``congrArg [u1, u2]) sTy pTy s sv f heqS

private def mkCongrFuns (lookupFVar : FVarId → MetaM (Option (Expr × Expr)))
    (f g heq : Expr) (trailing : Array Expr) : MetaM Expr := do
  if trailing.isEmpty then return heq
  withExprFVars lookupFVar (#[f] ++ trailing) do
    let mut curF := f
    let mut curG := g
    let mut curH := heq
    for a in trailing do
      let fTy ← withTransparency .reducible (whnf (← inferType curF))
      match fTy with
      | .forallE n dom body bi =>
        let u1 ← getLevel dom
        let bFn := mkLambda n bi dom body
        let rTy := body.instantiate1 a
        let u2 ← getLevel rTy
        curH := mkApp6 (mkConst ``congrFun [u1, u2]) dom bFn curF curG curH a
        curF := mkApp curF a
        curG := mkApp curG a
      | _ => throwError "whnfWithEq: expected forall type for {curF}, got {fTy}"
    return curH

private def peelNLambdas (e : Expr) (n : Nat) : Expr :=
  match n, e with
  | 0, e => e
  | k + 1, .lam _ _ b _ => peelNLambdas b k
  | _, e => e

private def countLeadingLambdas : Expr → Nat
  | .lam _ _ b _ => countLeadingLambdas b + 1
  | _ => 0

def isHotXData (nm : Name) : Bool :=
  nm == `QL.Named.Library.Poly.QL.Computes.cons.xdata ||
  nm == `QL.Named.Library.Poly.QL.Computes.le.xdata ||
  nm == `QL.Named.Library.Poly.QL.Computes.beside.xdata ||
  nm == `QL.Named.Library.Poly.QL.Computes.weaken.xdata ||
  nm == `QL.Named.Library.Poly.QL.PolyT.le.xdata ||
  nm == `QL.Named.Library.Poly.QL.Poly.le.xdata ||
  nm == `QL.Named.Library.Poly.QL.Ctx.Le.toOver.xdata ||
  nm == `QL.Named.Library.Poly.QL.Ctx.Le.give.xdata ||
  nm == `QL.Named.Library.Poly.QL.Stk.intro.xdata ||
  nm == `QL.Named.Library.Poly.QL.PolyT.cons.xdata ||
  nm == `QL.Named.Library.Poly.QL.Poly.resize.xdata ||
  nm == `QL.Named.Library.Poly.QL.Poly.mk.xdata ||
  nm == `QL.Named.Library.Poly.QL.Poly.weaken.xdata

/-- O(1) proof-producing peel for the 13 hottest `.xdata` combinators using their raw-`.proj`
1-line `rfl` lemmas (`xdata_*_proj`), avoiding unfolding their `Pol` components! -/
def peelHotXDataWithEq? (e : Expr) : Option (Expr × Expr) :=
  match e with
  | .proj ``Prod 0 s =>
    let fn := s.getAppFn
    let args := s.getAppArgs
    if fn.isConstOf `QL.Named.Library.Poly.QL.Computes.cons.xdata && args.size == 2 then
      some (mkApp2 (mkConst ``QL.BinaryTree.pair) (.proj ``Prod 0 args[0]!) (.proj ``Prod 0 args[1]!),
            mkApp2 (mkConst ``xdata_computes_cons_proj) args[0]! args[1]!)
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Computes.le.xdata && args.size == 2 then
      some (mkApp2 (mkConst ``QL.BinaryTree.comp) (.proj ``Prod 0 (.proj ``Prod 0 args[1]!)) (.proj ``Prod 0 args[0]!),
            mkApp2 (mkConst ``xdata_computes_le_proj) args[0]! args[1]!)
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Computes.beside.xdata && args.size == 1 then
      some (mkApp2 (mkConst ``QL.BinaryTree.comp) (mkConst ``QL.BinaryTree.fst) (.proj ``Prod 0 args[0]!),
            mkApp (mkConst ``xdata_computes_beside_proj) args[0]!)
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Computes.weaken.xdata && args.size == 1 then
      some (mkApp2 (mkConst ``QL.BinaryTree.comp) (mkConst ``QL.BinaryTree.fst) (.proj ``Prod 0 args[0]!),
            mkApp (mkConst ``xdata_computes_weaken_proj) args[0]!)
    else
      match s with
      | .proj ``Prod 0 inner =>
        let ifn := inner.getAppFn
        let iargs := inner.getAppArgs
        if ifn.isConstOf `QL.Named.Library.Poly.QL.PolyT.le.xdata && iargs.size == 2 then
          some (mkApp2 (mkConst ``QL.BinaryTree.comp) (.proj ``Prod 0 (.proj ``Prod 0 iargs[1]!)) (.proj ``Prod 0 (.proj ``Prod 0 iargs[0]!)),
                mkApp2 (mkConst ``xdata_polyT_le_proj) iargs[0]! iargs[1]!)
        else if ifn.isConstOf `QL.Named.Library.Poly.QL.Poly.le.xdata && iargs.size == 2 then
          some (mkApp2 (mkConst ``QL.BinaryTree.comp) (.proj ``Prod 0 (.proj ``Prod 0 iargs[1]!)) (.proj ``Prod 0 (.proj ``Prod 0 iargs[0]!)),
                mkApp2 (mkConst ``xdata_poly_le_proj) iargs[0]! iargs[1]!)
        else if ifn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Le.toOver.xdata && iargs.size == 3 then
          some (.proj ``Prod 0 iargs[1]!,
                mkApp3 (mkConst ``xdata_ctx_le_toOver_proj) iargs[0]! iargs[1]! iargs[2]!)
        else if ifn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Le.give.xdata && iargs.size == 2 then
          some (mkApp2 (mkConst ``QL.BinaryTree.pair) (.proj ``Prod 0 (.proj ``Prod 0 iargs[0]!)) (.proj ``Prod 0 (.proj ``Prod 0 iargs[1]!)),
                mkApp2 (mkConst ``xdata_ctx_le_give_proj) iargs[0]! iargs[1]!)
        else if ifn.isConstOf `QL.Named.Library.Poly.QL.Stk.intro.xdata && iargs.size == 5 then
          some (iargs[0]!,
                mkApp5 (mkConst ``xdata_stk_intro_proj) iargs[0]! iargs[1]! iargs[2]! iargs[3]! iargs[4]!)
        else if ifn.isConstOf `QL.Named.Library.Poly.QL.PolyT.cons.xdata && iargs.size == 2 then
          some (mkApp2 (mkConst ``QL.BinaryTree.pair) (.proj ``Prod 0 (.proj ``Prod 0 iargs[0]!)) (.proj ``Prod 0 (.proj ``Prod 0 iargs[1]!)),
                mkApp2 (mkConst ``xdata_polyT_cons_proj) iargs[0]! iargs[1]!)
        else if ifn.isConstOf `QL.Named.Library.Poly.QL.Poly.resize.xdata && iargs.size == 2 then
          some (.proj ``Prod 0 (.proj ``Prod 0 iargs[0]!),
                mkApp2 (mkConst ``xdata_poly_resize_proj) iargs[0]! iargs[1]!)
        else if ifn.isConstOf `QL.Named.Library.Poly.QL.Poly.mk.xdata && iargs.size == 2 then
          some (mkApp2 (mkConst ``QL.BinaryTree.pair) (.proj ``Prod 0 (.proj ``Prod 0 iargs[0]!)) (.proj ``Prod 0 (.proj ``Prod 0 iargs[1]!)),
                mkApp2 (mkConst ``xdata_poly_mk_proj) iargs[0]! iargs[1]!)
        else if ifn.isConstOf `QL.Named.Library.Poly.QL.Poly.weaken.xdata && iargs.size == 1 then
          some (mkApp2 (mkConst ``QL.BinaryTree.comp) (mkConst ``QL.BinaryTree.fst) (.proj ``Prod 0 (.proj ``Prod 0 iargs[0]!)),
                mkApp (mkConst ``xdata_poly_weaken_proj) iargs[0]!)
        else none
      | _ => none
  | _ => none

private def peelProjs : Expr → List (Name × Nat) × Expr
  | .proj sn i inner =>
    let (ps, base) := peelProjs inner
    ((sn, i) :: ps, base)
  | x => ([], x)

private def reProjs (ps : List (Name × Nat)) (base : Expr) : Expr :=
  match ps with
  | [] => base
  | (sn, i) :: rest => .proj sn i (reProjs rest base)

private def isSafeBase (e : Expr) : Bool :=
  let e := e.consumeMData
  if isSmallAtom e then false
  else match e with
    | .app .. => e.getAppFn.consumeMData.isConst
    | .lam .. | .forallE .. => true
    | _ => false

private def endsInProj : Expr → Bool
  | .mdata _ b => endsInProj b
  | .letE _ _ _ b _ => endsInProj b
  | .proj .. => true
  | _ => false

/-- Step-by-step WHNF producing an explicit, `let`-interned, cached zero-unfolding equality proof
`e = ev` whenever any delta step (especially `QL.Named.keep`/`memo`/`remember` or `.xdata` admin
defs) occurs. Interns `stepFn` once per `(nm, r)`, interns `rhs0` before `Eq.trans`, and caches
all intermediate `e = ev` proofs so term size stays O(1) (~200 bytes) instead of duplicating
`rawBody` across layers. -/
partial def whnfWithEqCore (mode : Nat) (stop : Name → Bool)
    (lookupFVar : FVarId → MetaM (Option (Expr × Expr)))
    (intern : Expr → Expr → MetaM Expr)
    (emitLet : String → Expr → Expr → MetaM Expr)
    (getEq : Nat → Expr → MetaM (Option (Expr × Option Expr)))
    (setEq : Nat → Expr → Expr × Option Expr → MetaM Unit)
    (getStepFn : Name → Nat → MetaM (Option Expr))
    (setStepFn : Name → Nat → Expr → MetaM Unit)
    (fuel : Nat) (e : Expr) (stopKeep : Bool := false)
    (expectedTy? : Option (Expr × Lean.Level) := none) : MetaM (Expr × Option Expr) := do
  if fuel == 0 then return (e, none)
  let e := e.consumeMData
  -- Fast O(1) exit for already-stopped heads without touching `eqCache`!
  match e with
  | .const nm _ =>
    if stop nm then return (e, none)
  | .app .. =>
    match e.getAppFn.consumeMData with
    | .const nm _ =>
      if stop nm || (stopKeep && nm == ``QL.Named.keep && e.getAppNumArgs == 2) then
        return (e, none)
    | _ => pure ()
  | _ => pure ()
  let cacheMode := if stopKeep then mode + 10 else mode
  if let some cached ← getEq cacheMode e then return cached
  let recSelf := fun (sk : Bool) (x : Expr) (ty? : Option (Expr × Lean.Level)) =>
    whnfWithEqCore mode stop lookupFVar intern emitLet getEq setEq getStepFn setStepFn (fuel - 1) x sk ty?
  let getTyLvl (x : Expr) (ty? : Option (Expr × Lean.Level)) : MetaM (Expr × Lean.Level) :=
    match ty? with
    | some tl => pure tl
    | none =>
      withExprFVars lookupFVar #[x] do
        let ty ← withTransparency .reducible (inferType x)
        pure (ty, ← getLevelFast lookupFVar ty)
  let (res, heqRaw?) ← match e with
    | .letE nm ty v b _ =>
      if DepthCoreMeta.usesBVarAtMostOnce 0 b then
        recSelf stopKeep (b.instantiate1 v) expectedTy?
      else
        -- Peel any outer `.proj`s on `v` and transport `base = fvBase` via `congrArg`,
        -- so nested `.letE`s NEVER ask the kernel to compare `.proj (... base ...) =?= .proj (... fvBase ...)`!
        let (ps, base) := peelProjs v
        if !isSafeBase base then
          recSelf stopKeep (b.instantiate1 v) expectedTy?
        else
          let baseTy ←
            if ps.isEmpty then pure ty
            else withExprFVars lookupFVar #[base] (withTransparency .reducible (inferType base))
          let (isDep, retTy, vLvl) ← match expectedTy? with
            | some (rt, vl) =>
              if isTypeZeroFast rt then pure (false, rt, vl)
              else withExprFVars lookupFVar #[e, base] do
                withLocalDeclD nm baseTy fun x => do
                  let t ← withTransparency .reducible (inferType (b.instantiate1 (reProjs ps x)))
                  pure (t.containsFVar x.fvarId!, t, ← getLevelFast lookupFVar t)
            | none =>
              withExprFVars lookupFVar #[e, base] do
                withLocalDeclD nm baseTy fun x => do
                  let t ← withTransparency .reducible (inferType (b.instantiate1 (reProjs ps x)))
                  pure (t.containsFVar x.fvarId!, t, ← getLevelFast lookupFVar t)
          if isDep then
            recSelf stopKeep (b.instantiate1 v) expectedTy?
          else
            let fvBase ← intern baseTy base
            let vRe := reProjs ps fvBase
            let next := b.instantiate1 vRe
            let u ← getLevelFast lookupFVar baseTy
            let fnLam := Expr.lam nm baseTy (b.instantiate1 (reProjs ps (.bvar 0))) .default
            let hArg := mkApp4 (mkConst ``eq_of_rfl [u]) baseTy base fvBase
              (mkApp2 (mkConst ``Eq.refl [u]) baseTy fvBase)
            let hLet := mkApp6 (mkConst ``congrArg [u, vLvl]) baseTy retTy base fvBase fnLam hArg
            let rtOpt := some (retTy, vLvl)
            let (res, hRest?) ← recSelf stopKeep next rtOpt
            pure (res, ← mkTransOpt lookupFVar e next res (some hLet) hRest? rtOpt)
    | .fvar fid =>
      match ← lookupFVar fid with
      | some (fty, v) =>
        let tyOpt ← match expectedTy? with
          | some tl => pure (some tl)
          | none => pure (some (fty, ← getLevelFast lookupFVar fty))
        let (res, heqV?) ← recSelf stopKeep v tyOpt
        match heqV? with
        | some h => pure (res, some h)
        | none =>
          -- Emit a 1-step `eq_of_rfl : e = res` whenever an interned data FVar reduces
          -- definitionally with `heqV? = none` (e.g. `v = Prod.mk ...`). Without this, a
          -- surrounding `.proj` drops `e` with `heqProj? = none` and chains onto a sibling
          -- projection `other.2.2.2`, causing Lean's kernel `is_def_eq (e.2.2.2) (other.2.2.2)`
          -- to compare `e =?= other` structurally and unfold huge DAGs when `e ≠ other`!
          if res == e then pure (res, none)
          else
            let (ty, u) ← getTyLvl e tyOpt
            pure (res, some (mkApp4 (mkConst ``eq_of_rfl [u]) ty e res
              (mkApp2 (mkConst ``Eq.refl [u]) ty res)))
      | none => pure (e, none)
    | .proj sn idx s =>
      let tryPeel := if mode == 2 then peelHotXDataWithEq? e else none
      if let some (peeled, hPeel) := tryPeel then
        let (res, heqRest?) ← recSelf stopKeep peeled expectedTy?
        let heq ← mkTransOpt lookupFVar e peeled res (some hPeel) heqRest? expectedTy?
        pure (res, heq)
      else
      let sTyOpt ←
        match s.consumeMData with
        | .fvar fid =>
          match ← lookupFVar fid with
          | some (fty, _) => pure (some (fty, ← getLevelFast lookupFVar fty))
          | none => pure none
        | _ =>
          withExprFVars lookupFVar #[s] do
            let sty ← withTransparency .reducible (inferType s)
            pure (some (sty, ← getLevelFast lookupFVar sty))
      let (sv, heqS?) ← recSelf false s sTyOpt
      let pTyOpt ← match expectedTy? with
        | some tl => pure (some tl)
        | none =>
          match sTyOpt with
          | some (.app (.app (.const ``Prod [0, 0]) a) b, _) =>
            let pty := if idx == 0 then a else b
            pure (some (pty, ← getLevelFast lookupFVar pty))
          | _ => pure none
      let heqProj? ← match heqS? with
        | none => pure none
        | some hS => pure (some (← mkCongrProj lookupFVar sn idx s sv hS sTyOpt pTyOpt))
      let projSv := .proj sn idx sv
      if mode == 2 then
        if let some (peeled, hPeel) := peelHotXDataWithEq? projSv then
          let hStep ← mkTransOpt lookupFVar e projSv peeled heqProj? (some hPeel) pTyOpt
          let (res, heqRest?) ← recSelf stopKeep peeled pTyOpt
          let heq ← mkTransOpt lookupFVar e peeled res hStep heqRest? pTyOpt
          pure (res, heq)
        else
          match (← getEnv).find? sn with
          | some (.inductInfo ind) =>
            match ind.ctors with
            | [ctor] =>
              if sv.getAppFn.isConstOf ctor then
                let args := sv.getAppArgs
                let i := ind.numParams + idx
                if h : i < args.size then
                  let next := args[i]
                  let (res, heqNext?) ← recSelf stopKeep next pTyOpt
                  let heq ← mkTransOpt lookupFVar e next res heqProj? heqNext? pTyOpt
                  pure (res, heq)
                else pure (projSv, heqProj?)
              else pure (projSv, heqProj?)
            | _ => pure (projSv, heqProj?)
          | _ => pure (projSv, heqProj?)
      else
        match (← getEnv).find? sn with
        | some (.inductInfo ind) =>
          match ind.ctors with
          | [ctor] =>
            if sv.getAppFn.isConstOf ctor then
              let args := sv.getAppArgs
              let i := ind.numParams + idx
              if h : i < args.size then
                let next := args[i]
                let (res, heqNext?) ← recSelf stopKeep next pTyOpt
                let heq ← mkTransOpt lookupFVar e next res heqProj? heqNext? pTyOpt
                pure (res, heq)
              else pure (projSv, heqProj?)
            else pure (projSv, heqProj?)
          | _ => pure (projSv, heqProj?)
        | _ => pure (projSv, heqProj?)
    | _ =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      match fn with
      | .lam nm dom b _ =>
        if args.size > 0 then
          let arg0 := args[0]!
          let restArgs := args.extract 1 args.size
          if DepthCoreMeta.usesBVarAtMostOnce 0 b then
            recSelf stopKeep (mkAppN (b.instantiate1 arg0) restArgs) expectedTy?
          else
            let (ps, base) := peelProjs arg0
            if !isSafeBase base then
              recSelf stopKeep (mkAppN (b.instantiate1 arg0) restArgs) expectedTy?
            else
              let baseTy ←
                if ps.isEmpty then pure dom
                else withExprFVars lookupFVar #[base] (withTransparency .reducible (inferType base))
              let (isDep, retTy, vLvl) ← match expectedTy? with
                | some (rt, vl) =>
                  if isTypeZeroFast rt then pure (false, rt, vl)
                  else withExprFVars lookupFVar #[e, base] do
                    withLocalDeclD nm baseTy fun x => do
                      let t ← withTransparency .reducible (inferType (mkAppN (b.instantiate1 (reProjs ps x)) restArgs))
                      pure (t.containsFVar x.fvarId!, t, ← getLevelFast lookupFVar t)
                | none =>
                  withExprFVars lookupFVar #[e, base] do
                    withLocalDeclD nm baseTy fun x => do
                      let t ← withTransparency .reducible (inferType (mkAppN (b.instantiate1 (reProjs ps x)) restArgs))
                      pure (t.containsFVar x.fvarId!, t, ← getLevelFast lookupFVar t)
              if isDep then
                recSelf stopKeep (mkAppN (b.instantiate1 arg0) restArgs) expectedTy?
              else
                let fvBase ← intern baseTy base
                let next := mkAppN (b.instantiate1 (reProjs ps fvBase)) restArgs
                let u ← getLevelFast lookupFVar baseTy
                let fnLam := Expr.lam nm baseTy (mkAppN (b.instantiate1 (reProjs ps (.bvar 0))) restArgs) .default
                let hArg := mkApp4 (mkConst ``eq_of_rfl [u]) baseTy base fvBase
                  (mkApp2 (mkConst ``Eq.refl [u]) baseTy fvBase)
                let hBeta := mkApp6 (mkConst ``congrArg [u, vLvl]) baseTy retTy base fvBase fnLam hArg
                let rtOpt := some (retTy, vLvl)
                let (res, hRest?) ← recSelf stopKeep next rtOpt
                pure (res, ← mkTransOpt lookupFVar e next res (some hBeta) hRest? rtOpt)
        else pure (e, none)
      | .fvar fid =>
        match ← lookupFVar fid with
        | some (_, v) => recSelf stopKeep (mkAppN v args) expectedTy?
        | none => pure (e, none)
      | .const nm lvls =>
        if stop nm then pure (e, none)
        else if nm == ``QL.Named.keep && args.size >= 2 then
          if stopKeep && args.size == 2 then pure (e, none)
          else
            let h0 := mkApp2 (mkConst ``keep_eq lvls) args[0]! args[1]!
            let lhs0 := mkApp2 fn args[0]! args[1]!
            let rhs0 := args[1]!
            let trailing := args.extract 2 args.size
            let tyOpt ← match expectedTy? with
              | some tl => pure (some tl)
              | none =>
                if trailing.isEmpty then pure (some (args[0]!, ← getLevelFast lookupFVar args[0]!))
                else pure none
            let hStep ← mkCongrFuns lookupFVar lhs0 rhs0 h0 trailing
            let next := mkAppN rhs0 trailing
            let (res, hRest?) ← recSelf stopKeep next tyOpt
            pure (res, ← mkTransOpt lookupFVar e next res (some hStep) hRest? tyOpt)
        else if nm == ``QL.Named.memo && args.size >= 4 then
          let h0 := mkApp4 (mkConst ``memo_eq lvls) args[0]! args[1]! args[2]! args[3]!
          let lhs0 := mkApp4 fn args[0]! args[1]! args[2]! args[3]!
          let rhs0 := mkApp args[3]! (mkConst ``Unit.unit)
          let trailing := args.extract 4 args.size
          let tyOpt ← match expectedTy? with
            | some tl => pure (some tl)
            | none =>
              if trailing.isEmpty then pure (some (args[0]!, ← getLevelFast lookupFVar args[0]!))
              else pure none
          let hStep ← mkCongrFuns lookupFVar lhs0 rhs0 h0 trailing
          let next := mkAppN rhs0 trailing
          let (res, hRest?) ← recSelf stopKeep next tyOpt
          pure (res, ← mkTransOpt lookupFVar e next res (some hStep) hRest? tyOpt)
        else if nm == ``QL.Named.remember && args.size >= 3 then
          let f := args[2]!
          let fTy := mkForall `x .default args[0]! args[1]!
          let rhs0 := mkApp4 (mkConst ``Prod.mk [0, 0]) fTy (mkConst ``Unit) f (mkConst ``Unit.unit)
          let h0 := mkApp3 (mkConst ``remember_eq) args[0]! args[1]! f
          let lhs0 := mkApp3 fn args[0]! args[1]! f
          let hStep ← mkCongrFuns lookupFVar lhs0 rhs0 h0 (args.extract 3 args.size)
          let next := mkAppN rhs0 (args.extract 3 args.size)
          let (res, hRest?) ← recSelf stopKeep next expectedTy?
          pure (res, ← mkTransOpt lookupFVar e next res (some hStep) hRest? expectedTy?)
        else if nm == ``Prod.fst && args.size >= 3 then
          let rhs0 := .proj ``Prod 0 args[2]!
          let h0 := mkApp3 (mkConst ``prod_fst_eq lvls) args[0]! args[1]! args[2]!
          let lhs0 := mkApp3 fn args[0]! args[1]! args[2]!
          let trailing := args.extract 3 args.size
          let tyOpt ← match expectedTy? with
            | some tl => pure (some tl)
            | none =>
              if trailing.isEmpty then pure (some (args[0]!, ← getLevelFast lookupFVar args[0]!))
              else pure none
          let hStep ← mkCongrFuns lookupFVar lhs0 rhs0 h0 trailing
          let next := mkAppN rhs0 trailing
          let (res, hRest?) ← recSelf stopKeep next tyOpt
          pure (res, ← mkTransOpt lookupFVar e next res (some hStep) hRest? tyOpt)
        else if nm == ``Prod.snd && args.size >= 3 then
          let rhs0 := .proj ``Prod 1 args[2]!
          let h0 := mkApp3 (mkConst ``prod_snd_eq lvls) args[0]! args[1]! args[2]!
          let lhs0 := mkApp3 fn args[0]! args[1]! args[2]!
          let trailing := args.extract 3 args.size
          let tyOpt ← match expectedTy? with
            | some tl => pure (some tl)
            | none =>
              if trailing.isEmpty then pure (some (args[1]!, ← getLevelFast lookupFVar args[1]!))
              else pure none
          let hStep ← mkCongrFuns lookupFVar lhs0 rhs0 h0 trailing
          let next := mkAppN rhs0 trailing
          let (res, hRest?) ← recSelf stopKeep next tyOpt
          pure (res, ← mkTransOpt lookupFVar e next res (some hStep) hRest? tyOpt)
        else if nm == ``Thunk.get && args.size >= 2 then
          let tArg := args[1]!
          let tTy := mkApp (mkConst ``Thunk lvls) args[0]!
          let u1 ← getLevelFast lookupFVar tTy
          let (tv, heqT?) ← recSelf false tArg (some (tTy, u1))
          let tfn := tv.getAppFn
          let targs := tv.getAppArgs
          let trailing := args.extract 2 args.size
          if (tfn.isConstOf ``Thunk.mk || tfn.isConstOf ``Thunk.pure) && targs.size == 2 then
            let lhs0 := mkApp2 fn args[0]! tArg
            let mid0 := mkApp2 fn args[0]! tv
            let rTy := args[0]!
            let u2 ← getLevelFast lookupFVar rTy
            let hArg? := match heqT? with
              | none => none
              | some hT =>
                let fLam := mkLambda `t .default tTy (mkApp2 fn args[0]! (.bvar 0))
                some (mkApp6 (mkConst ``congrArg [u1, u2]) tTy rTy tArg tv fLam hT)
            let (rhs0, hRed) :=
              if tfn.isConstOf ``Thunk.mk then
                (mkApp targs[1]! (mkConst ``Unit.unit), mkApp2 (mkConst ``thunk_get_mk_eq lvls) args[0]! targs[1]!)
              else
                (targs[1]!, mkApp2 (mkConst ``thunk_get_pure_eq lvls) args[0]! targs[1]!)
            let some h0 ← mkTransOpt lookupFVar lhs0 mid0 rhs0 hArg? (some hRed) (some (rTy, u2))
              | pure (e, none)
            let hStep ← mkCongrFuns lookupFVar lhs0 rhs0 h0 trailing
            let next := mkAppN rhs0 trailing
            let tyOpt := if trailing.isEmpty then some (rTy, u2) else expectedTy?
            let (res, hRest?) ← recSelf stopKeep next tyOpt
            pure (res, ← mkTransOpt lookupFVar e next res (some hStep) hRest? tyOpt)
          else pure (e, none)
        else if nm == ``Prod.rec && args.size >= 5 &&
            args[2]!.isLambda && !args[2]!.bindingBody!.hasLooseBVar 0 then
          let γ := args[2]!.bindingBody!
          let lhs0 := mkApp5 fn args[0]! args[1]! args[2]! args[3]! args[4]!
          let rhs0 := mkApp2 args[3]! (.proj ``Prod 0 args[4]!) (.proj ``Prod 1 args[4]!)
          let h0 := mkApp5 (mkConst ``prod_rec_eq lvls) args[0]! args[1]! γ args[3]! args[4]!
          let trailing := args.extract 5 args.size
          let tyOpt ← match expectedTy? with
            | some tl => pure (some tl)
            | none =>
              if trailing.isEmpty then pure (some (γ, ← getLevelFast lookupFVar γ))
              else pure none
          let hStep ← mkCongrFuns lookupFVar lhs0 rhs0 h0 trailing
          let next := mkAppN rhs0 trailing
          let (res, hRest?) ← recSelf stopKeep next tyOpt
          pure (res, ← mkTransOpt lookupFVar e next res (some hStep) hRest? tyOpt)
        else if nm == ``Prod.casesOn && args.size >= 5 &&
            args[2]!.isLambda && !args[2]!.bindingBody!.hasLooseBVar 0 then
          let γ := args[2]!.bindingBody!
          let lhs0 := mkApp5 fn args[0]! args[1]! args[2]! args[3]! args[4]!
          let rhs0 := mkApp2 args[4]! (.proj ``Prod 0 args[3]!) (.proj ``Prod 1 args[3]!)
          let h0 := mkApp5 (mkConst ``prod_casesOn_eq lvls) args[0]! args[1]! γ args[3]! args[4]!
          let trailing := args.extract 5 args.size
          let tyOpt ← match expectedTy? with
            | some tl => pure (some tl)
            | none =>
              if trailing.isEmpty then pure (some (γ, ← getLevelFast lookupFVar γ))
              else pure none
          let hStep ← mkCongrFuns lookupFVar lhs0 rhs0 h0 trailing
          let next := mkAppN rhs0 trailing
          let (res, hRest?) ← recSelf stopKeep next tyOpt
          pure (res, ← mkTransOpt lookupFVar e next res (some hStep) hRest? tyOpt)
        else if !(← mustStayLeaf nm) &&
            (isAdminDef nm ||
             nm == ``QL.MLKEMn256.unaryExtInl || nm == ``QL.MLKEMn256.unaryExtInr ||
             nm == ``QL.MLKEMn256.unConstBr0 || nm == ``QL.MLKEMn256.unConstBr1) then
          match (← getEnv).find? nm with
          | some (.defnInfo info) =>
            let body := info.value.instantiateLevelParams info.levelParams lvls
            let r := min args.size (countLeadingLambdas body)
            let fvStepFn ← match ← getStepFn nm r with
              | some fv => pure fv
              | none =>
                let (stepTy, stepVal) ← lambdaBoundedTelescope body r fun xs rawBody => do
                  let lhsPat := mkAppN fn xs
                  let retTy ← withTransparency .reducible (inferType lhsPat)
                  let u ← getLevel retTy
                  let eqTy := mkApp3 (mkConst ``Eq [u]) retTy lhsPat rawBody
                  let pfInner := mkApp4 (mkConst ``eq_of_rfl [u]) retTy lhsPat rawBody
                    (mkApp2 (mkConst ``Eq.refl [u]) retTy lhsPat)
                  pure (← mkForallFVars xs eqTy, ← mkLambdaFVars xs pfInner)
                let fv ← if lvls.isEmpty then do
                  let fv ← emitLet "_hdef" stepTy stepVal
                  setStepFn nm r fv
                  pure fv
                else emitLet "_hdef" stepTy stepVal
                pure fv
            let mut curB := body
            let mut doms : Array Expr := #[]
            for _ in [:r] do
              doms := doms.push curB.bindingDomain!
              curB := curB.bindingBody!
            let trailing := args.extract r args.size
            let headTyOpt ←
              if trailing.isEmpty && expectedTy?.isSome then pure expectedTy?
              else do
                let origHead := mkAppN fn (args.extract 0 r)
                let ht ← withExprFVars lookupFVar #[origHead] (withTransparency .reducible (inferType origHead))
                pure (some (ht, ← getLevelFast lookupFVar ht))
            let mut substArgs : Array Expr := #[]
            let mut curHeadArgs := args.extract 0 r
            let mut hPre? : Option Expr := none
            for j in [:r] do
              let arg := args[j]!
              let bIdx := r - 1 - j
              if DepthCoreMeta.usesBVarAtMostOnce bIdx curB then
                substArgs := substArgs.push arg
              else
                let (ps, base) := peelProjs arg
                if !isSafeBase base then
                  substArgs := substArgs.push arg
                else if ps.isEmpty then
                  let dom := doms[j]!.instantiateRev substArgs
                  let fv ← intern dom arg
                  substArgs := substArgs.push fv
                else
                  let baseTy ← withExprFVars lookupFVar #[base] (withTransparency .reducible (inferType base))
                  let beforeExpr := mkAppN fn curHeadArgs
                  let (isDep, retTy, vLvl) ← match headTyOpt with
                    | some (ht, hl) =>
                      if isTypeZeroFast ht then pure (false, ht, hl)
                      else withExprFVars lookupFVar #[beforeExpr, base] do
                        withLocalDeclD `x baseTy fun x => do
                          let appX := mkAppN fn (curHeadArgs.set! j (reProjs ps x))
                          let t ← withTransparency .reducible (inferType appX)
                          pure (t.containsFVar x.fvarId!, t, ← getLevelFast lookupFVar t)
                    | none =>
                      withExprFVars lookupFVar #[beforeExpr, base] do
                        withLocalDeclD `x baseTy fun x => do
                          let appX := mkAppN fn (curHeadArgs.set! j (reProjs ps x))
                          let t ← withTransparency .reducible (inferType appX)
                          pure (t.containsFVar x.fvarId!, t, ← getLevelFast lookupFVar t)
                  if isDep then
                    substArgs := substArgs.push arg
                  else
                    let fvBase ← intern baseTy base
                    let arg' := reProjs ps fvBase
                    let afterArgs := curHeadArgs.set! j arg'
                    let afterExpr := mkAppN fn afterArgs
                    let u ← getLevelFast lookupFVar baseTy
                    let fnLam := Expr.lam `x baseTy (mkAppN fn (curHeadArgs.set! j (reProjs ps (.bvar 0)))) .default
                    let hArg := mkApp4 (mkConst ``eq_of_rfl [u]) baseTy base fvBase
                      (mkApp2 (mkConst ``Eq.refl [u]) baseTy fvBase)
                    let hCong := mkApp6 (mkConst ``congrArg [u, vLvl]) baseTy retTy base fvBase fnLam hArg
                    hPre? ← mkTransOpt lookupFVar (mkAppN fn (args.extract 0 r)) beforeExpr afterExpr hPre? (some hCong) headTyOpt
                    curHeadArgs := afterArgs
                    substArgs := substArgs.push arg'
            let h0 := mkAppN fvStepFn substArgs
            let lhs0 := mkAppN fn substArgs
            let rawRhs0 := curB.instantiateRev substArgs
            let rhs0Atom ← if isSmallAtom rawRhs0 || endsInProj rawRhs0 then pure rawRhs0
              else do
                let rhsTy ← match headTyOpt with
                  | some (ht, _) => pure ht
                  | none => withExprFVars lookupFVar #[lhs0] (withTransparency .reducible (inferType lhs0))
                intern rhsTy rawRhs0
            let h0Full ← match hPre? with
              | none => pure h0
              | some hPre =>
                let origHead := mkAppN fn (args.extract 0 r)
                let midHead := mkAppN fn curHeadArgs
                let some hComb ← mkTransOpt lookupFVar origHead midHead rhs0Atom (some hPre) (some h0) headTyOpt
                  | pure h0
                pure hComb
            let origHead := mkAppN fn (args.extract 0 r)
            let hStep ← mkCongrFuns lookupFVar origHead rhs0Atom h0Full trailing
            let mid := mkAppN rhs0Atom trailing
            let next := mkAppN rawRhs0 trailing
            let nextTyOpt := if trailing.isEmpty then headTyOpt else expectedTy?
            let (res, hRest?) ← recSelf stopKeep next nextTyOpt
            pure (res, ← mkTransOpt lookupFVar e mid res (some hStep) hRest? nextTyOpt)
          | _ => pure (e, none)
        else
          -- Check non-class structure projection (e.g. `Foo.field (Foo.mk ...)`)
          match ← getProjectionFnInfo? nm with
          | some p =>
            if !p.fromClass && args.size > p.numParams then
              let major := args[p.numParams]!
              let (mv, heqM?) ← recSelf false major none
              if mv.getAppFn.isConstOf p.ctorName then
                if let some field ← projectCore? mv p.i then
                  let headArgs := args.extract 0 p.numParams
                  let trailing := args.extract (p.numParams + 1) args.size
                  let lhs0 := mkApp (mkAppN fn headArgs) major
                  let hArg? ← match heqM? with
                    | none => pure none
                    | some hM =>
                      withExprFVars lookupFVar #[lhs0, major] do
                        let mTy ← withTransparency .reducible (inferType major)
                        let rTy ← withTransparency .reducible (inferType lhs0)
                        let u1 ← getLevelFast lookupFVar mTy
                        let u2 ← getLevelFast lookupFVar rTy
                        let fLam := mkLambda `m .default mTy (mkApp (mkAppN fn headArgs) (.bvar 0))
                        pure (some (mkApp6 (mkConst ``congrArg [u1, u2]) mTy rTy major mv fLam hM))
                  let hStep? ← match hArg? with
                    | none => pure none
                    | some hA => pure (some (← mkCongrFuns lookupFVar lhs0 field hA trailing))
                  let next := mkAppN field trailing
                  let (res, hRest?) ← recSelf stopKeep next expectedTy?
                  pure (res, ← mkTransOpt lookupFVar e next res hStep? hRest? expectedTy?)
                else pure (e, none)
              else pure (e, none)
            else pure (e, none)
          | none => pure (e, none)
      | _ =>
        if fn == e then pure (e, none)
        else
          let (fn', heqFn?) ← recSelf false fn none
          if fn' == fn then pure (e, none)
          else
            let hStep? ← match heqFn? with
              | none => pure none
              | some hF => pure (some (← mkCongrFuns lookupFVar fn fn' hF args))
            let next := mkAppN fn' args
            let (res, hRest?) ← recSelf stopKeep next expectedTy?
            pure (res, ← mkTransOpt lookupFVar e next res hStep? hRest? expectedTy?)
  let heqFinal? ← match heqRaw? with
    | none => pure none
    | some heq =>
      if heq.isFVar then pure (some heq)
      else do
        let (ty, u) ← getTyLvl e expectedTy?
        let eqTy := mkApp3 (mkConst ``Eq [u]) ty e res
        let fv ← emitLet "_heq" eqTy heq
        pure (some fv)
  setEq cacheMode e (res, heqFinal?)
  return (res, heqFinal?)

def whnfPolWithEq (e : Expr) (stopKeep : Bool := false)
    (expectedTy? : Option (Expr × Lean.Level) := none) : PolM (Expr × Option Expr) := fun stRef => do
  let extraStop := (← stRef.get).extraStopPol
  let stop := fun nm => stopPol nm || extraStop nm
  let lookupFVar : FVarId → MetaM (Option (Expr × Expr)) := fun fid => do
    return (← stRef.get).fvarDef[fid]?
  let intern : Expr → Expr → MetaM Expr := fun ty v =>
    (internVal ty v) stRef
  let emitLet : String → Expr → Expr → MetaM Expr := fun pfx ty val => do
    let fid ← mkFreshFVarId
    let fv := mkFVar fid
    stRef.modify fun st =>
      let idx := st.nextPfId
      { st with
        entries := st.entries.push { fvar := fid, name := Name.mkSimple s!"{pfx}_{idx}", type := ty, val := val }
        nextPfId := idx + 1 }
    return fv
  let getEq : Nat → Expr → MetaM (Option (Expr × Option Expr)) := fun d x => do
    return (← stRef.get).eqCache[(d, x)]?
  let setEq : Nat → Expr → Expr × Option Expr → MetaM Unit := fun d x r =>
    stRef.modify fun s => { s with eqCache := s.eqCache.insert (d, x) r }
  let getStepFn : Name → Nat → MetaM (Option Expr) := fun nm r => do
    return (← stRef.get).stepFnCache[(nm, r)]?
  let setStepFn : Name → Nat → Expr → MetaM Unit := fun nm r fv =>
    stRef.modify fun s => { s with stepFnCache := s.stepFnCache.insert (nm, r) fv }
  whnfWithEqCore 0 stop lookupFVar intern emitLet getEq setEq getStepFn setStepFn 256 e stopKeep expectedTy?

def whnfDepthWithEq (polRef : IO.Ref PolEvalMeta.State) (stop : Name → Bool) (e : Expr)
    (mode : Nat := 1) (expectedTy? : Option (Expr × Lean.Level) := none) :
    DepthCoreMeta.M (Expr × Option Expr) := fun stRef => do
  let lookupFVar : FVarId → MetaM (Option (Expr × Expr)) := fun fid => do
    return (← stRef.get).fvarDef[fid]?
  let intern : Expr → Expr → MetaM Expr := fun ty v =>
    (DepthCoreMeta.internVal ty v) stRef
  let emitLet : String → Expr → Expr → MetaM Expr := fun pfx ty val => do
    let fid ← mkFreshFVarId
    let fv := mkFVar fid
    stRef.modify fun st =>
      let idx := st.nextPfId
      { st with
        entries := st.entries.push { fvar := fid, name := Name.mkSimple s!"{pfx}_{idx}", type := ty, val := val }
        nextPfId := idx + 1 }
    return fv
  let getEq : Nat → Expr → MetaM (Option (Expr × Option Expr)) := fun d x => do
    return (← polRef.get).eqCache[(d, x)]?
  let setEq : Nat → Expr → Expr × Option Expr → MetaM Unit := fun d x r =>
    polRef.modify fun s => { s with eqCache := s.eqCache.insert (d, x) r }
  let getStepFn : Name → Nat → MetaM (Option Expr) := fun nm r => do
    return (← polRef.get).stepFnCache[(nm, r)]?
  let setStepFn : Name → Nat → Expr → MetaM Unit := fun nm r fv =>
    polRef.modify fun s => { s with stepFnCache := s.stepFnCache.insert (nm, r) fv }
  whnfWithEqCore mode stop lookupFVar intern emitLet getEq setEq getStepFn setStepFn 256 e false expectedTy?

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

def depthExpose (polRef : IO.Ref PolEvalMeta.State) (e : Expr) :
    DepthCoreMeta.M (Expr × Option Expr) :=
  whnfDepthWithEq polRef (fun nm => DepthCoreMeta.isStopHead nm || boundaryStop nm || isHotXData nm) e 2
    (some (mkConst ``QL.BinaryTree, Lean.Level.one))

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
initialize pairHookRef : IO.Ref (Expr → PolM (Option (LogSummary × LogSummary × Expr))) ←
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
  let ((b, pfD), stD) ← (DepthCoreMeta.proveDepthCore boundaryStop (fullBoundaryHook polRef) t
      (some (depthExpose polRef))).run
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

/-- Prove `∀ q, LogPolLe q ls → treeDepth (h q).1.1 ≤ dOut` at concrete literal `ls`
with `let`-memoization at every layer (zero higher-order WHNF duplication!). -/
partial def proveDepthUnaryAt (polRef : IO.Ref PolEvalMeta.State) (h : Expr) (ls : LogSummary) :
    DepthCoreMeta.M (Nat × Expr) := do
  let (hv, heq?) ← whnfDepthWithEq polRef boundaryStop h
  let fn := hv.getAppFn
  let args := hv.getAppArgs
  let lsExpr := mkLogSummaryExpr ls
  let (dOut, fvHv) ←
    if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata && args.size == 1 then
      let d0 := args[0]!
      let (b0, pf0) ← proveDepthCore boundaryStop (fullBoundaryHook polRef) (.proj ``Prod 0 (.proj ``Prod 0 d0))
        (some (depthExpose polRef))
      let d0Val ← match b0 with
        | .const d => pure d
        | .param _ => throwError "proveDepthUnaryAt: unexpected param bound for of_sz"
      let pf0 := mkApp3 (mkConst ``td_fst11_of_proj11) d0 (mkNatLit d0Val) pf0
      let dOut := logUnaryOfSzBound d0Val ls
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkLogPolLeType (mkBVar 0) ls) <|
        mkApp6 (mkConst ``treeDepthOf_unary_of_sz_log_le) d0 (mkBVar 1) (mkNatLit d0Val) lsExpr pf0 (mkBVar 0)
      emitUnaryDepthProof hv ls dOut pf
    else if fn.isConstOf unaryDgsParsName && args.size == 0 then
      let dOut := logUnaryDgsParsBound ls
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkLogPolLeType (mkBVar 0) ls) <|
        mkApp3 (mkConst ``treeDepthOf_unary_dgsPars_log_le) (mkBVar 1) lsExpr (mkBVar 0)
      emitUnaryDepthProof hv ls dOut pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata && args.size == 1 then
      let h' := args[0]!
      let (dH, hh') ← proveDepthUnaryAt polRef h' ls
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkLogPolLeType (mkBVar 0) ls) <|
        mkApp4 (mkConst ``treeDepthOf_unary_sub_le) h' (mkBVar 1) (mkNatLit dH)
          (mkApp2 hh' (mkBVar 1) (mkBVar 0))
      emitUnaryDepthProof hv ls dH pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata && args.size == 1 then
      let h' := args[0]!
      let sArg := lExtArgCap ls
      let (dH, hh') ← proveDepthUnaryAt polRef h' sArg
      let dOut := Nat.add (fastMax dH (Nat.add ls.ed 105)) 200
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkLogPolLeType (mkBVar 0) ls) <|
        mkApp6 (mkConst ``treeDepthOf_unary_ext_at) h' (mkBVar 1) lsExpr (mkNatLit dH) (mkBVar 0) hh'
      emitUnaryDepthProof hv ls dOut pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata && args.size == 1 then
      let h' := args[0]!
      let sSub := lConsSelfCap ls
      let sArg := lExtArgCap sSub
      let (dH, hh') ← proveDepthUnaryAt polRef h' sArg
      let dOut := Nat.add (fastMax dH (Nat.add sSub.ed 105)) 212
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkLogPolLeType (mkBVar 0) ls) <|
        mkApp6 (mkConst ``treeDepthOf_unary_cons_at) h' (mkBVar 1) lsExpr (mkNatLit dH) (mkBVar 0) hh'
      emitUnaryDepthProof hv ls dOut pf
    else match hv with
      | .lam _ _ body _ =>
        let rec zetaBody : Expr → Expr
          | .letE _ _ v b _ => zetaBody (b.instantiate1 v)
          | .mdata _ b => zetaBody b
          | e => e
        let zb := zetaBody body
        if zb.isApp && zb.appArg! == .bvar 0 && !zb.appFn!.hasLooseBVar 0 then
          proveDepthUnaryAt polRef zb.appFn! ls
        else if zb.getAppFn.isConstOf `QL.Named.Library.Poly.QL.PolyU.le.xdata && zb.getAppNumArgs == 2 then
          let arg0 := zb.getAppArgs[0]!
          let cExpr := zb.getAppArgs[1]!
          if arg0.isApp && arg0.appArg! == .bvar 0 && !arg0.appFn!.hasLooseBVar 0 && !cExpr.hasLooseBVar 0 then
            let h' := arg0.appFn!
            let (bc, pfc) ← proveDepthCore boundaryStop (fullBoundaryHook polRef) (.proj ``Prod 0 (.proj ``Prod 0 cExpr))
              (some (depthExpose polRef))
            let dc ← match bc with | .const d => pure d | .param _ => throwError "proveDepthUnaryAt: param dc"
            let pfc := mkApp3 (mkConst ``td_fst11_of_proj11_ctx) cExpr (mkNatLit dc) pfc
            let (dH, hh') ← proveDepthUnaryAt polRef h' ls
            let dOut := Nat.add (fastMax 7 (Nat.add (fastMax dc dH) 1)) 1
            let pf :=
              mkLambda `q .default (mkConst ``QL.Pol) <|
              mkLambda `hq .default (mkLogPolLeType (mkBVar 0) ls) <|
              mkAppN (mkConst ``treeDepthOf_unary_polyU_le_at)
                #[h', cExpr, mkBVar 1, lsExpr, mkNatLit dc, mkNatLit dH, pfc, mkBVar 0, hh']
            emitUnaryDepthProof hv ls dOut pf
          else
            throwError "proveDepthUnaryAt: unhandled PolyU.le lambda in Ctx.Unary stack: {zb}"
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
                let (bx, pfx) ← proveDepthCore boundaryStop (fullBoundaryHook polRef) (.proj ``Prod 0 (.proj ``Prod 0 hx)) (some (depthExpose polRef))
                let (by_, pfy) ← proveDepthCore boundaryStop (fullBoundaryHook polRef) (.proj ``Prod 0 (.proj ``Prod 0 hy)) (some (depthExpose polRef))
                let (bz, pfz) ← proveDepthCore boundaryStop (fullBoundaryHook polRef) (.proj ``Prod 0 (.proj ``Prod 0 hz)) (some (depthExpose polRef))
                let dx ← match bx with | .const d => pure d | .param _ => throwError "proveDepthUnaryAt: param dx"
                let dy ← match by_ with | .const d => pure d | .param _ => throwError "proveDepthUnaryAt: param dy"
                let dz ← match bz with | .const d => pure d | .param _ => throwError "proveDepthUnaryAt: param dz"
                let pfx := mkApp3 (mkConst ``td_fst11_of_proj11) hx (mkNatLit dx) pfx
                let pfy := mkApp3 (mkConst ``td_fst11_of_proj11) hy (mkNatLit dy) pfy
                let pfz := mkApp3 (mkConst ``td_fst11_of_proj11) hz (mkNatLit dz) pfz
                let dOut := logUnaryThreeBinaryBound dx dy dz ls
                let pf :=
                  mkLambda `q .default (mkConst ``QL.Pol) <|
                  mkLambda `hq .default (mkLogPolLeType (mkBVar 0) ls) <|
                  mkAppN (mkConst ``treeDepthOf_of_bd_three_binary_log_le)
                    #[hx, hy, hz, mkBVar 1, mkNatLit dx, mkNatLit dy, mkNatLit dz, lsExpr, pfx, pfy, pfz, mkBVar 0]
                emitUnaryDepthProof hv ls dOut pf
              else
                throwError "proveDepthUnaryAt: unhandled of_bd inner fn in Ctx.Unary stack: {fv}"
            else
              throwError "proveDepthUnaryAt: unhandled of_bd lambda in Ctx.Unary stack: {zb}"
          | _, _ =>
            throwError "proveDepthUnaryAt: unhandled of_bd args in Ctx.Unary stack: {zb}"
        else
          throwError "proveDepthUnaryAt: unhandled lambda in Ctx.Unary stack: {hv}"
      | _ =>
        throwError "proveDepthUnaryAt: unhandled base in Ctx.Unary stack: {hv}"
  match heq? with
  | none => return (dOut, fvHv)
  | some heq =>
    let pfH := mkApp6 (mkConst ``treeDepthOf_unary_of_eq) h hv lsExpr (mkNatLit dOut) heq fvHv
    emitUnaryDepthProof h ls dOut pfH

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
    else if α.isConstOf ``QL.UnaryNumber then
      let a := args[2]!
      let nExpr := mkApp (mkConst ``QL.UnaryNumber.n) a
      let nValue ← DepthCoreMeta.whnfCBN boundaryStop nExpr
      if let some n := natLit? nValue then
        return some (.const n, mkApp (mkConst ``td_enc_unaryNumber) a)
      return none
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
        let res ← proveDepthCore boundaryStop (fullBoundaryHook polRef) next (some (depthExpose polRef))
        return some res
  -- Check `.1.1` projection of a boundary `.xdata` call
  match matchProdProj? tv with
  | some (0, outer) =>
    let (ov, heqOuter?) ← whnfDepthWithEq polRef boundaryStop outer
    match matchProdProj? ov with
    | some (0, inner) =>
      let (iv, heqInner?) ← whnfDepthWithEq polRef boundaryStop inner
      let tvRaw := match tv.consumeMData with | .proj ``Prod 0 _ => true | _ => false
      let ovRaw := match ov.consumeMData with | .proj ``Prod 0 _ => true | _ => false
      let wrapPairEq (d : Nat) (pf : Expr) : DepthCoreMeta.M (Option (Bound × Expr)) := do
        let dExpr := mkNatLit d
        let pfOv := match tvRaw, ovRaw with
          | true, true =>
            let p0 := mkApp3 (mkConst ``td_proj11_of_fst11) iv dExpr pf
            match heqInner? with
            | none => p0
            | some heq => mkApp5 (mkConst ``treeDepth_of_pair_eq) inner iv dExpr heq p0
          | true, false =>
            let p0 := mkApp3 (mkConst ``td_proj1_fst_of_fst11) iv dExpr pf
            match heqInner? with
            | none => p0
            | some heq => mkApp5 (mkConst ``treeDepth_of_proj1_fst_eq) inner iv dExpr heq p0
          | false, true =>
            let p0 := mkApp3 (mkConst ``td_fst_proj1_of_fst11) iv dExpr pf
            match heqInner? with
            | none => p0
            | some heq => mkApp5 (mkConst ``treeDepth_of_fst_proj1_eq) inner iv dExpr heq p0
          | false, false =>
            match heqInner? with
            | none => pf
            | some heq => mkApp5 (mkConst ``treeDepth_of_fst11_eq) inner iv dExpr heq pf
        let pfTv := match heqOuter? with
          | none => pfOv
          | some heqO =>
            if tvRaw then mkApp5 (mkConst ``treeDepth_of_proj1_eq) outer ov dExpr heqO pfOv
            else mkApp5 (mkConst ``treeDepth_of_fst_eq) outer ov dExpr heqO pfOv
        return some (.const d, pfTv)
      let fn := iv.getAppFn
      let args := iv.getAppArgs
      if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata && args.size == 1 then
        let c := args[0]!
        let (ec, hc) ← runPolInDepth polRef (proveNatLogBound c)
        let d := ec + 89
        let pf := mkApp3 (mkConst ``treeDepth_un_const_xcore_of_le_pow) c (mkNatLit ec) hc
        wrapPairEq d pf
      else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata && args.size == 1 then
        let k := args[0]!
        let (ek, hk) ← runPolInDepth polRef (proveNatLogBound k)
        let d := ek + 105
        let pf := mkApp3 (mkConst ``treeDepth_un_pow_xcore_of_le_pow) k (mkNatLit ek) hk
        wrapPairEq d pf
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata && args.size == 1 then
        let dPol := args[0]!
        let (ls, hd) ← runPolInDepth polRef (proveLogPol dPol)
        let d := logPolValHole ls + 400
        let pf := mkApp3 (mkConst ``treeDepth_pol_val_xcore_log_le) dPol (mkLogSummaryExpr ls) hd
        wrapPairEq d pf
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata && args.size == 2 then
        let d0 := args[0]!
        let p := args[1]!
        let (b0, pf0) ← proveDepthCore boundaryStop (fullBoundaryHook polRef) (.proj ``Prod 0 (.proj ``Prod 0 d0))
          (some (depthExpose polRef))
        let d0Val ← match b0 with
          | .const d => pure d
          | .param _ => throwError "fullBoundaryHook: unexpected param bound for of_sz"
        let pf0 := mkApp3 (mkConst ``td_fst11_of_proj11) d0 (mkNatLit d0Val) pf0
        let (ls, hp) ← runPolInDepth polRef (proveLogPol p)
        let d := logUnaryOfSzBound d0Val ls
        let pf := mkApp6 (mkConst ``treeDepth_unary_of_sz_log_le) d0 p (mkNatLit d0Val) (mkLogSummaryExpr ls) pf0 hp
        wrapPairEq d pf
      else if fn.isConstOf unaryDgsParsName && args.size == 1 then
        let p := args[0]!
        let (ls, hp) ← runPolInDepth polRef (proveLogPol p)
        let d := logUnaryDgsParsBound ls
        let pf := mkApp3 (mkConst ``treeDepth_unary_dgsPars_log_le) p (mkLogSummaryExpr ls) hp
        wrapPairEq d pf
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata && args.size == 2 then
        let h := args[0]!
        let p := args[1]!
        let (ls, hp) ← runPolInDepth polRef (proveLogPol p)
        let (d, hh) ← proveDepthUnaryAt polRef h ls
        let pf := mkApp4 (mkConst ``treeDepth_unary_sub_le) h p (mkNatLit d) (.proj ``TreeDepthOf 0 (mkApp2 hh p hp))
        wrapPairEq d pf
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata && args.size == 2 then
        let h := args[0]!
        let p := args[1]!
        let (ls, hp) ← runPolInDepth polRef (proveLogPol p)
        let sArg := lExtArgCap ls
        let (dH, hh) ← proveDepthUnaryAt polRef h sArg
        let d := Nat.add (fastMax dH (Nat.add ls.ed 105)) 200
        let pf := mkApp6 (mkConst ``treeDepth_unary_ext_at) h p (mkLogSummaryExpr ls) (mkNatLit dH) hp hh
        wrapPairEq d pf
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata && args.size == 2 then
        let h := args[0]!
        let p := args[1]!
        let (ls, hp) ← runPolInDepth polRef (proveLogPol p)
        let sSub := lConsSelfCap ls
        let sArg := lExtArgCap sSub
        let (dH, hh) ← proveDepthUnaryAt polRef h sArg
        let d := Nat.add (fastMax dH (Nat.add sSub.ed 105)) 212
        let pf := mkApp6 (mkConst ``treeDepth_unary_cons_at) h p (mkLogSummaryExpr ls) (mkNatLit dH) hp hh
        wrapPairEq d pf
      else return none
    | _ => return none
  | _ => return none

/-- Prove `e ≤ 2 ^ ek` for any `Nat`-valued expression `e` appearing in `Pol` or `code`. -/
partial def proveNatLogBound (e : Expr) : PolM (Nat × Expr) := do
  if let some res := (← get).natCache[e]? then return res
  modify fun st => { st with natNodes := st.natNodes + 1 }
  let (tv, heq?) ← whnfPolWithEq e true (some (mkConst ``Nat, Lean.Level.one))
  let wrapNat (res : Nat × Expr) : PolM (Nat × Expr) := do
    match heq? with
    | none =>
      if tv != e then modify fun st => { st with natCache := st.natCache.insert e res }
      return res
    | some heq =>
      let (ek, hTv) := res
      let pfE := mkApp5 (mkConst ``nat_le_pow_of_eq) e tv (mkNatLit ek) heq hTv
      emitNatProof e ek pfE
  if tv != e then
    if let some res := (← get).natCache[tv]? then
      return ← wrapNat res
  let (ek, pf) ← do
    if let some n := natLit? tv then
      let k := Nat.size n
      pure (k, mkNatLitLePow2Proof n k)
    else
      let fn := tv.getAppFn
      let args := tv.getAppArgs
      if fn.isConstOf ``QL.Named.keep && args.size == 2 then
        let (ea, pfa) ← proveNatLogBound args[1]!
        pure (ea, mkApp3 (mkConst ``nat_le_pow_of_keep) args[1]! (mkNatLit ea) pfa)
      else if fn.isConstOf ``QL.Const.Ca && args.size == 0 then
        pure (880, mkConst ``const_Ca_le_pow)
      else if (fn.isConstOf ``Nat.add && args.size == 2) ||
         (fn.isConstOf ``HAdd.hAdd && args.size == 6) then
        let a := if fn.isConstOf ``Nat.add then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.add then args[1]! else args[5]!
        let (ea, pfa) ← proveNatLogBound a
        let (eb, pfb) ← proveNatLogBound b
        let ek := Nat.add (fastMax ea eb) 1
        pure (ek, mkAppN (mkConst ``nat_add_le_pow_to)
          #[a, b, mkNatLit ea, mkNatLit eb, mkNatLit ek, pfa, pfb, boolTrueRefl])
      else if fn.isConstOf ``Nat.succ && args.size == 1 then
        let a := args[0]!
        let (ea, pfa) ← proveNatLogBound a
        let ek := Nat.add ea 1
        pure (ek, mkApp5 (mkConst ``nat_succ_le_pow_to) a (mkNatLit ea) (mkNatLit ek) pfa boolTrueRefl)
      else if (fn.isConstOf ``Nat.mul && args.size == 2) ||
              (fn.isConstOf ``HMul.hMul && args.size == 6) then
        let a := if fn.isConstOf ``Nat.mul then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.mul then args[1]! else args[5]!
        let (ea, pfa) ← proveNatLogBound a
        let (eb, pfb) ← proveNatLogBound b
        let ek := Nat.add ea eb
        pure (ek, mkAppN (mkConst ``nat_mul_le_pow_to)
          #[a, b, mkNatLit ea, mkNatLit eb, mkNatLit ek, pfa, pfb, boolTrueRefl])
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
        let ek := fastMax ea eb
        pure (ek, mkAppN (mkConst ``nat_max_le_pow_to)
          #[a, b, mkNatLit ea, mkNatLit eb, mkNatLit ek, pfa, pfb, boolTrueRefl])
      else if (fn.isConstOf ``Nat.min && args.size == 2) ||
              (fn.isConstOf ``Min.min && args.size == 4) then
        let a := if fn.isConstOf ``Nat.min then args[0]! else args[2]!
        let b := if fn.isConstOf ``Nat.min then args[1]! else args[3]!
        let (ea, pfa) ← proveNatLogBound a
        let (eb, pfb) ← proveNatLogBound b
        let ek := cond (Nat.ble ea eb) ea eb
        pure (ek, mkAppN (mkConst ``nat_min_le_pow_to)
          #[a, b, mkNatLit ea, mkNatLit eb, mkNatLit ek, pfa, pfb, boolTrueRefl])
      else if (fn.isConstOf ``Nat.pow && args.size == 2) ||
              (fn.isConstOf ``HPow.hPow && args.size == 6) then
        let a := if fn.isConstOf ``Nat.pow then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.pow then args[1]! else args[5]!
        match ← evalSmallClosedNat? b with
        | some bLit =>
          if natLit? a == some 2 then
            let lem := if fn.isConstOf ``Nat.pow then ``nat_pow2_le_pow_to else ``nat_hpow2_le_pow_to
            pure (bLit, mkApp3 (mkConst lem) b (mkNatLit bLit) boolTrueRefl)
          else
            let (ea, pfa) ← proveNatLogBound a
            let ek := Nat.mul ea bLit
            pure (ek, mkApp6 (mkConst ``nat_pow_le_pow_to) a b (mkNatLit ea) (mkNatLit ek) pfa boolTrueRefl)
        | none =>
          throwError "proveNatLogBound: non-closed exponent in pow: {tv}"
      else if fn.isConstOf ``Nat.size && args.size == 1 then
        let a := args[0]!
        let (ea, pfa) ← proveNatLogBound a
        let ek := fastSize (Nat.add ea 1)
        pure (ek, mkApp5 (mkConst ``nat_size_le_pow_to) a (mkNatLit ea) (mkNatLit ek) pfa boolTrueRefl)
      else if fn.isConstOf ``Nat.log2 && args.size == 1 then
        let a := args[0]!
        let (ea, pfa) ← proveNatLogBound a
        let ek := fastSize (Nat.add ea 1)
        pure (ek, mkApp5 (mkConst ``nat_log2_le_pow_to) a (mkNatLit ea) (mkNatLit ek) pfa boolTrueRefl)
      else if fn.isConstOf ``ite && args.size == 5 then
        let (ea, pfa) ← proveNatLogBound args[3]!
        let (eb, pfb) ← proveNatLogBound args[4]!
        let ek := fastMax ea eb
        pure (ek, mkAppN (mkConst ``nat_ite_le_pow_to)
          #[args[1]!, args[2]!, args[3]!, args[4]!, mkNatLit ea, mkNatLit eb, mkNatLit ek, pfa, pfb, boolTrueRefl])
      else if fn.isConstOf ``QL.Tier.bits && args.size == 1 then
        let t ← whnfPol args[0]!
        if t.getAppFn.isConstOf ``QL.Pol.flat && t.getAppNumArgs == 1 then
          let p := t.getAppArgs[0]!
          let (ls, hP) ← proveLogPol p
          let ek := Nat.add (fastMax ls.eb (fastSize (Nat.mul 3 ls.tiers))) 1
          pure (ek, mkApp5 (mkConst ``pol_flat_bits_le_pow_to) p (mkLogSummaryExpr ls) hP (mkNatLit ek) boolTrueRefl)
        else
          throwError "proveNatLogBound: unexpected Tier.bits arg: {t}"
      else if fn.isConstOf ``QL.Tier.deg && args.size == 1 then
        let t ← whnfPol args[0]!
        if t.getAppFn.isConstOf ``QL.Pol.flat && t.getAppNumArgs == 1 then
          let p := t.getAppArgs[0]!
          let (ls, hP) ← proveLogPol p
          let ek := Nat.add (fastSize ls.width) ls.ed
          pure (ek, mkApp5 (mkConst ``pol_flat_deg_le_pow_to) p (mkLogSummaryExpr ls) hP (mkNatLit ek) boolTrueRefl)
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
            let ek := Nat.add (fastSize ls.width) ls.ed
            pure (ek, mkApp6 (mkConst ``pol_flat_top_degAt_le_pow_to) p jExpr (mkLogSummaryExpr ls) hP (mkNatLit ek) boolTrueRefl)
          | _ => throwError "proveNatLogBound: unexpected Tier.top fn: {args[1]!}"
        else
          throwError "proveNatLogBound: unexpected Tier.top arg: {t}"
      else if fn.isConstOf ``QL.Pol.top && args.size == 2 then
        let p := args[0]!
        let (ls, hP) ← proveLogPol p
        pure (ls.ed, mkApp5 (mkConst ``pol_top_headD_deg_le_pow_to) p (mkLogSummaryExpr ls) hP (mkNatLit ls.ed) boolTrueRefl)
      else if let some d := matchPolValE? tv then
        let (ls, hP) ← proveLogPol d
        let ek := fastMax ls.eb (Nat.add (fastSize ls.width) ls.ed)
        pure (ek, mkApp5 (mkConst ``pol_val_E_le_pow_to) d (mkLogSummaryExpr ls) hP (mkNatLit ek) boolTrueRefl)
      else if fn.isConstOf ``QL.leafCount && args.size == 3 then
        let α ← expandSynth 128 args[0]!
        let a := args[2]!
        if α.isConstOf ``Nat then
          let (ea, pfa) ← proveNatLogBound a
          let ek := Nat.add ea 2
          pure (ek, mkApp5 (mkConst ``leafCount_nat_le_pow_to) a (mkNatLit ea) (mkNatLit ek) pfa boolTrueRefl)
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
          let ek := Nat.add ls.tiers (fastMax 19 (fastMax (Nat.add ls.eb 4) (Nat.add (Nat.add ls.count ls.ed) 14)))
          pure (ek, mkApp5 (mkConst ``leafCount_pol_val_list_le_pow_to) d (mkLogSummaryExpr ls) hP (mkNatLit ek) boolTrueRefl)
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
  let resTv ← emitNatProof tv ek pf
  wrapNat resTv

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
    let eb := Nat.add (fastMax (fastSize (Nat.add en 3)) ee) 1
    let hlead := mkApp2 (mkConst ``factor_above_lead_lt) args[0]! args[1]!
    let hbits := mkAppN (mkConst ``factor_bits_above_log_to)
      #[args[0]!, args[1]!, mkNatLit en, mkNatLit ee, mkNatLit eb, hN, hE, boolTrueRefl]
    return (eb, hlead, hbits)
  else if fn.isConstOf ``QL.Factor.mk && args.size == 2 then
    let lExp ← expandSynth 128 (← whnfPol args[0]!)
    if let some lLit := natLit? lExp then
      if lLit < 65536 then
        let (ee, hE) ← proveNatLogBound args[1]!
        let el := Nat.size lLit
        let eb := Nat.add (fastMax (fastSize (Nat.add el 1)) ee) 1
        let ltProp := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit lLit) (mkNatPow2 16)
        let ltDec := mkApp2 (mkConst ``Nat.decLt) (mkNatLit lLit) (mkNatPow2 16)
        let hlead := mkApp3 (mkConst ``of_decide_eq_true) ltProp ltDec
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
        let hL := mkNatLitLePow2Proof lLit el
        let hbits := mkAppN (mkConst ``factor_bits_mk_log_to)
          #[args[0]!, args[1]!, mkNatLit el, mkNatLit ee, mkNatLit eb, hL, hE, boolTrueRefl]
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
  let substTy := mkForall `n .default (mkConst ``Nat) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``QL.Pol) (mkConst ``QL.Pol))
  let (tv, heq?) ← whnfPolWithEq σ true (some (substTy, Lean.Level.one))
  let wrapSubst (res : LogSummary × Expr) : PolM (LogSummary × Expr) := do
    match heq? with
    | none =>
      if tv != σ then modify fun st => { st with substCache := st.substCache.insert (σ, w) res }
      return res
    | some heq =>
      let (sσ, hTv) := res
      let pfσ := mkApp6 (mkConst ``logSubst_of_eq) σ tv (mkNatLit w) (mkLogSummaryExpr sσ) heq hTv
      emitSubstProof σ w sσ pfσ
  if tv != σ then
    if let some res := (← get).substCache[(tv, w)]? then
      return ← wrapSubst res
  let fn := tv.getAppFn
  let args := tv.getAppArgs
  let (sσ, pf) ← do
    if fn.isConstOf ``QL.Named.keep && args.size == 2 then
      let (s1, h1) ← proveLogSubst args[1]! w
      pure (s1, mkApp4 (mkConst ``LogSubstLe.of_keep) args[1]! (mkNatLit w) (mkLogSummaryExpr s1) h1)
    else if fn.isConstOf ``QL.Pol.self && args.size == 0 then
      pure (⟨0, w + 1, 0, 1, 1⟩, mkApp (mkConst ``LogSubstLe.of_self) (mkNatLit w))
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.same.xdata && args.size == 0 then
      pure (⟨0, w + 1, 0, 1, 1⟩, mkApp (mkConst ``LogSubstLe.of_bounds_same) (mkNatLit w))
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.of_parts.xdata && args.size == 0 then
      pure (⟨0, w + 1, 0, 1, 1⟩, mkApp (mkConst ``LogSubstLe.of_bounds_of_parts) (mkNatLit w))
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.refl.xdata && args.size == 0 then
      pure (⟨0, w + 1, 0, 1, 1⟩, mkApp (mkConst ``LogSubstLe.of_bounds_refl) (mkNatLit w))
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.toOver.xdata && args.size == 2 then
      let τ := args[0]!
      let p := args[1]!
      let (sP, hP) ← proveLogPol p
      let (sτ, hτ) ← proveLogSubst τ (Max.max w 1)
      pure (lConsCap sP sτ,
        mkAppN (mkConst ``LogSubstLe.of_bounds_toOver)
          #[τ, p, mkNatLit w, mkLogSummaryExpr sP, mkLogSummaryExpr sτ, hP, hτ])
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.older.xdata && args.size == 1 then
      let σ' := args[0]!
      let (s', h') ← proveLogSubst σ' w
      pure (lShiftCap s',
        mkApp4 (mkConst ``LogSubstLe.of_bounds_older) σ' (mkNatLit w) (mkLogSummaryExpr s') h')
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.trans.xdata && args.size == 2 then
      let σ' := args[0]!
      let τ' := args[1]!
      let (sτ, hτ) ← proveLogSubst τ' w
      let (sσ', hσ') ← proveLogSubst σ' sτ.width
      pure (lSubstCap sτ sσ',
        mkAppN (mkConst ``LogSubstLe.of_bounds_trans)
          #[σ', τ', mkNatLit w, mkLogSummaryExpr sτ, mkLogSummaryExpr sσ', hτ, hσ'])
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.of_sz.xdata && args.size == 1 then
      let p := args[0]!
      let (sP, hP) ← proveLogPol p
      pure (LogSummary.max sP sP,
        mkApp4 (mkConst ``LogSubstLe.of_bounds_of_sz) p (mkNatLit w) (mkLogSummaryExpr sP) hP)
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.pull.xdata && args.size == 1 then
      let σ' := args[0]!
      let (s', h') ← proveLogSubst σ' w
      pure (s', mkApp4 (mkConst ``LogSubstLe.of_bounds_pull) σ' (mkNatLit w) (mkLogSummaryExpr s') h')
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
  let resTv ← emitSubstProof tv w sσ pf
  wrapSubst resTv

/-- Core recursive `LogPolLe e ls` proof producer. -/
partial def proveLogPol (e : Expr) : PolM (LogSummary × Expr) := do
  if let some res := (← get).polCache[e]? then return res
  modify fun st => { st with polNodes := st.polNodes + 1 }
  let pn := (← get).polNodes
  if pn % 25000 == 0 then
    let st ← get
    traceLog s!"[pol] polNodes={pn} substNodes={st.substNodes} natNodes={st.natNodes} depthCache={st.depthCache.size} entries={st.entries.size}"
  let (tv, heq?) ← whnfPolWithEq e true (some (mkConst ``QL.Pol, Lean.Level.one))
  let wrapPol (res : LogSummary × Expr) : PolM (LogSummary × Expr) := do
    match heq? with
    | none =>
      if tv != e then modify fun st => { st with polCache := st.polCache.insert e res }
      return res
    | some heq =>
      let (ls, hTv) := res
      let pfE := mkApp5 (mkConst ``logPol_of_eq) e tv (mkLogSummaryExpr ls) heq hTv
      emitPolProof e ls pfE
  if tv != e then
    if let some res := (← get).polCache[tv]? then
      return ← wrapPol res
  let fn := tv.getAppFn
  let args := tv.getAppArgs
  let (ls, pf) ← do
    if fn.isConstOf ``QL.Named.keep && args.size == 2 then
      let (s1, h1) ← proveLogPol args[1]!
      pure (s1, mkApp3 (mkConst ``LogPolLe.of_keep) args[1]! (mkLogSummaryExpr s1) h1)
    else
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
      let (iv, heqInner?) ← whnfPolWithEq inner
      let hook ← pairHookRef.get
      if let some (s1, s2, hPair) ← hook iv then
        let (xPair, hPair') ← match heqInner? with
          | none => pure (iv, hPair)
          | some heq =>
            let pfEq := mkApp6 (mkConst ``logPolPair2_of_eq) inner iv (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) heq hPair
            pure (inner, (← emitPairProof inner s1 s2 pfEq).2.2)
        let pfOut := match tv.consumeMData with
          | .proj ``Prod 1 _ => mkApp4 (mkConst ``LogPolPair2Le.p2_proj) xPair (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) hPair'
          | _ => .proj ``LogPolPair2Le 1 hPair'
        pure (s2, pfOut)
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
          let (iv2, heqInner2?) ← whnfPolWithEq inner2
          if let some (s1, s2, hPair) ← hook iv2 then
            let (xPair, hPair') ← match heqInner2? with
              | none => pure (iv2, hPair)
              | some heq =>
                let pfEq := mkApp6 (mkConst ``logPolPair2_of_eq) inner2 iv2 (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) heq hPair
                pure (inner2, (← emitPairProof inner2 s1 s2 pfEq).2.2)
            let isRawProj12 := match tv.consumeMData, iv.consumeMData with
              | .proj ``Prod 1 _, .proj ``Prod 0 _ => true
              | _, _ => false
            let pfBase :=
              if isRawProj12 then
                mkApp4 (mkConst ``LogPolPair2Le.p12_proj) xPair (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) hPair'
              else
                .proj ``LogPolPair2Le 0 hPair'
            let pfOut := match heqInner?, tv.consumeMData with
              | some heqOuter, .proj ``Prod 1 _ =>
                mkApp5 (mkConst ``logPol_of_proj2_eq) inner iv (mkLogSummaryExpr s1) heqOuter pfBase
              | _, _ => pfBase
            pure (s1, pfOut)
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
      if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.add.xdata && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (s2, h2) ← proveLogPol args[1]!
        pure (lAddCap s1 s2,
          mkApp6 (mkConst ``LogPolLe.of_pbd_add) args[0]! args[1]! (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.max.xdata && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (s2, h2) ← proveLogPol args[1]!
        pure (lMaxCap s1 s2,
          mkApp6 (mkConst ``LogPolLe.of_pbd_max) args[0]! args[1]! (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.min.xdata && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (s2, h2) ← proveLogPol args[1]!
        pure (LogSummary.max s1 s2,
          mkApp6 (mkConst ``LogPolLe.of_pbd_min) args[0]! args[1]! (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.mul.xdata && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (s2, h2) ← proveLogPol args[1]!
        pure (LogSummary.max s1 (LogSummary.max s2 (lMulCap s1 s2)),
          mkApp6 (mkConst ``LogPolLe.of_pbd_mul) args[0]! args[1]! (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.succ_mul.xdata && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (s2, h2) ← proveLogPol args[1]!
        pure (lMulCap s1 s2,
          mkApp6 (mkConst ``LogPolLe.of_pbd_succ_mul) args[0]! args[1]! (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.along.xdata && args.size == 2 then
        let (sP, hP) ← proveLogPol args[0]!
        let (sσ, hσ) ← proveLogSubst args[1]! sP.width
        pure (lSubstCap sP sσ,
          mkApp6 (mkConst ``LogPolLe.of_pbd_along) args[0]! args[1]! (mkLogSummaryExpr sP) (mkLogSummaryExpr sσ) hP hσ)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.le.xdata && args.size == 2 then
        let (sP, hP) ← proveLogPol args[0]!
        let (sσ, hσ) ← proveLogSubst (.proj ``Prod 1 args[1]!) sP.width
        pure (lSubstCap sP sσ,
          mkApp6 (mkConst ``LogPolLe.of_pbd_le) args[0]! args[1]! (mkLogSummaryExpr sP) (mkLogSummaryExpr sσ) hP hσ)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_bounds.xdata && args.size == 2 then
        let (sP, hP) ← proveLogPol args[0]!
        let (sσ, hσ) ← proveLogSubst args[1]! sP.width
        pure (lSubstCap sP sσ,
          mkApp6 (mkConst ``LogPolLe.of_pbd_of_bounds) args[0]! args[1]! (mkLogSummaryExpr sP) (mkLogSummaryExpr sσ) hP hσ)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.older.xdata && args.size == 1 then
        let (s1, h1) ← proveLogPol args[0]!
        pure (lShiftCap s1,
          mkApp3 (mkConst ``LogPolLe.of_pbd_older) args[0]! (mkLogSummaryExpr s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.succ_pow.xdata && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (ek, hk) ← proveNatLogBound args[1]!
        pure (lPowCap s1 ek,
          mkApp6 (mkConst ``LogPolLe.of_pbd_succ_pow) args[0]! (mkLogSummaryExpr s1) args[1]! (mkNatLit ek) h1 hk)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.lg.xdata && args.size == 1 then
        let (s1, h1) ← proveLogPol args[0]!
        pure (lLgCap s1,
          mkApp3 (mkConst ``LogPolLe.of_pbd_lg) args[0]! (mkLogSummaryExpr s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.const.xdata && args.size == 1 then
        let (ec, hc) ← proveNatLogBound args[0]!
        pure (⟨Nat.add (fastSize (Nat.add ec 4)) 1, 0, 0, 0, 1⟩,
          mkApp3 (mkConst ``LogPolLe.of_pbd_const) args[0]! (mkNatLit ec) hc)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.two_pow.xdata && args.size == 1 then
        let (ek, hk) ← proveNatLogBound args[0]!
        pure (⟨ek, 0, 0, 0, 1⟩,
          mkApp3 (mkConst ``LogPolLe.of_pbd_two_pow) args[0]! (mkNatLit ek) hk)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.sz.xdata && args.size == 0 then
        pure (⟨0, 1, 1, 1, 1⟩, mkConst ``LogPolLe.of_pbd_sz)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.part.xdata && args.size == 1 then
        match ← evalSmallClosedNat? args[0]! with
        | some j => pure (⟨0, j + 2, 0, 1, 1⟩, mkApp (mkConst ``LogPolLe.of_pbd_part) args[0]!)
        | none => throwError "proveLogPol: non-closed PBd.part index: {tv}"
      else if (fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_over.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_ext.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_ext_fun.xdata) && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (s2, h2) ← proveLogPol args[1]!
        let sOut := lSubstCap s1 (lConsCap s2 ⟨0, Nat.add (fastMax s1.width 1) 1, 0, 1, 1⟩)
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_over.xdata then ``LogPolLe.of_pbd_of_over
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_ext.xdata then ``LogPolLe.of_pbd_of_ext
          else ``LogPolLe.of_pbd_of_ext_fun
        pure (sOut, mkApp6 (mkConst lem) args[0]! args[1]! (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.sum_mem.xdata && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (s2, h2) ← proveLogPol args[1]!
        pure (lPbdSumMemCap s1 s2,
          mkApp6 (mkConst ``LogPolLe.of_pbd_sum_mem) args[0]! args[1]! (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.pol_val.xdata && args.size == 4 then
        let (s0, h0) ← proveLogPol args[0]!
        let (s1, h1) ← proveLogPol args[1]!
        let (s2, h2) ← proveLogPol args[2]!
        let (s3, h3) ← proveLogPol args[3]!
        pure (lPbdPolValCap s0 s1 s2 s3,
          mkAppN (mkConst ``LogPolLe.of_pbd_pol_val)
            #[args[0]!, args[1]!, args[2]!, args[3]!,
              mkLogSummaryExpr s0, mkLogSummaryExpr s1, mkLogSummaryExpr s2, mkLogSummaryExpr s3,
              h0, h1, h2, h3])
      else if (fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_fiber.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.via.xdata) && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (s2, h2) ← proveLogPol args[1]!
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_fiber.xdata then ``LogPolLe.of_pbd_of_fiber
          else ``LogPolLe.of_pbd_via
        pure (lSubstCap s1 (LogSummary.max s2 s2),
          mkApp6 (mkConst lem) args[0]! args[1]! (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) h1 h2)
      else if (fn.isConstOf `QL.Named.Library.Poly.QL.PBd.cases.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.cond.xdata) && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (s2, h2) ← proveLogPol args[1]!
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.cases.xdata then ``LogPolLe.of_pbd_cases
          else ``LogPolLe.of_pbd_cond
        pure (lMaxCap s1 s2,
          mkApp6 (mkConst lem) args[0]! args[1]! (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.better.xdata && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (s2, h2) ← proveLogPol args[1]!
        pure (LogSummary.max s1 s2,
          mkApp6 (mkConst ``LogPolLe.of_pbd_better) args[0]! args[1]! (mkLogSummaryExpr s1) (mkLogSummaryExpr s2) h1 h2)
      else if (fn.isConstOf `QL.Named.Library.Poly.QL.PBd.give.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.weaken.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.allow.xdata) && args.size == 1 then
        let (s1, h1) ← proveLogPol args[0]!
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.give.xdata then ``LogPolLe.of_pbd_give
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.weaken.xdata then ``LogPolLe.of_pbd_weaken
          else ``LogPolLe.of_pbd_allow
        pure (lShiftCap s1, mkApp3 (mkConst lem) args[0]! (mkLogSummaryExpr s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.clog_two.xdata && args.size == 1 then
        let (s1, h1) ← proveLogPol args[0]!
        pure (lLgCap s1, mkApp3 (mkConst ``LogPolLe.of_pbd_clog_two) args[0]! (mkLogSummaryExpr s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.leafCount_un.xdata && args.size == 1 then
        let (s1, h1) ← proveLogPol args[0]!
        pure (lAddCap s1 ⟨4, 0, 0, 0, 1⟩,
          mkApp3 (mkConst ``LogPolLe.of_pbd_leafCount_un) args[0]! (mkLogSummaryExpr s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.bitSize.xdata && args.size == 1 then
        let (s1, h1) ← proveLogPol args[0]!
        pure (LogSummary.max ⟨4, 0, 0, 0, 1⟩ (LogSummary.max s1 (lMulCap ⟨4, 0, 0, 0, 1⟩ s1)),
          mkApp3 (mkConst ``LogPolLe.of_pbd_bitSize) args[0]! (mkLogSummaryExpr s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.pow.xdata && args.size == 2 then
        let (s1, h1) ← proveLogPol args[0]!
        let (ek, hk) ← proveNatLogBound args[1]!
        pure (lMaxCap (lPowCap s1 ek) ⟨1, 0, 0, 0, 1⟩,
          mkApp6 (mkConst ``LogPolLe.of_pbd_pow) args[0]! (mkLogSummaryExpr s1) args[1]! (mkNatLit ek) h1 hk)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.newest.xdata && args.size == 0 then
        pure (⟨0, 2, 0, 1, 1⟩, mkConst ``LogPolLe.of_pbd_newest)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.var.xdata && args.size == 0 then
        pure (⟨0, 2, 0, 1, 1⟩, mkConst ``LogPolLe.of_pbd_var)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.allowed.xdata && args.size == 0 then
        pure (⟨0, 2, 0, 1, 1⟩, mkConst ``LogPolLe.of_pbd_allowed)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.one_of_two.xdata && args.size == 0 then
        pure (⟨0, 2, 0, 1, 1⟩, mkConst ``LogPolLe.of_pbd_one_of_two)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.two_of_two.xdata && args.size == 0 then
        pure (lShiftCap ⟨0, 1, 1, 1, 1⟩, mkConst ``LogPolLe.of_pbd_two_of_two)
      else if args.size == 1 && (
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.div.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.fin_val.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.min_left.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.min_right.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_le.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_lt.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_pull.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_sub.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.pull.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.sub.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.val.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.weakenSub.xdata) then
        let (s1, h1) ← proveLogPol args[0]!
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.div.xdata then ``LogPolLe.of_pbd_id_div
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.fin_val.xdata then ``LogPolLe.of_pbd_id_fin_val
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.min_left.xdata then ``LogPolLe.of_pbd_id_min_left
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.min_right.xdata then ``LogPolLe.of_pbd_id_min_right
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_le.xdata then ``LogPolLe.of_pbd_id_of_le
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_lt.xdata then ``LogPolLe.of_pbd_id_of_lt
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_pull.xdata then ``LogPolLe.of_pbd_id_of_pull
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_sub.xdata then ``LogPolLe.of_pbd_id_of_sub
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.pull.xdata then ``LogPolLe.of_pbd_id_pull
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.sub.xdata then ``LogPolLe.of_pbd_id_sub
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.val.xdata then ``LogPolLe.of_pbd_id_val
          else ``LogPolLe.of_pbd_id_weakenSub
        pure (s1, mkApp3 (mkConst lem) args[0]! (mkLogSummaryExpr s1) h1)
      else if args.size == 1 && (
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.size.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.length.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.card_fin.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.cells.xdata) then
        let (s1, h1) ← proveLogPol (.proj ``Prod 1 args[0]!)
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.size.xdata then ``LogPolLe.of_pbd_size
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.length.xdata then ``LogPolLe.of_pbd_length
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.card_fin.xdata then ``LogPolLe.of_pbd_card_fin
          else ``LogPolLe.of_pbd_cells
        pure (s1, mkApp3 (mkConst lem) args[0]! (mkLogSummaryExpr s1) h1)
      else if fn.isConstOf ``QL.Pol.add && args.size == 2 then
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
  let resTv ← emitPolProof tv ls pf
  wrapPol resTv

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
    let ((b, pf), stD) ← (proveDepthCore boundaryStop (fullBoundaryHook polRef) e
      (some (depthExpose polRef))).run {}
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
