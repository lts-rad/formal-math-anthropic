/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.MLKEMSmallJBound
import QL.Poly.Bound.Subst
import QL.Poly.Bound.Head

/-!
# Sound 5-`Nat` Monotone Representation Bounds for `QL.Pol`

Defines `PolSummary` (`bits`, `width`, `maxDeg`, `count`, `tiers`) and `PolLe P s`
bounding every tier and monomial of `P : QL.Pol`.

Crucially, `count` is tracked alongside `(bits, width, maxDeg)` so that both
`Tier.sumHead` (which uses `P.monos.length + 1` in `Factor.above`) and
`Tier.power` (pure-log expansion `m' ≤ m * w` via `Monomial.maximal`) have
completely sound, O(1)-arithmetic transfer lemmas with zero `List.mergeSort`
evaluation in Lean's kernel.
-/

namespace QL.MLKEMn256

open QL

/-! ## 1. `Factor.bits` Transfer Lemmas -/

private theorem size_shiftRight_add_le (x s : ℕ) : (x >>> s).size + s ≤ max x.size s := by
  by_cases hx : x >>> s = 0
  · rw [hx, Nat.size_zero, zero_add]; exact le_max_right _ _
  · refine le_trans ?_ (le_max_left x.size s)
    have hlt : x >>> s < 2 ^ (x.size - s) := by
      rw [Nat.shiftRight_eq_div_pow]
      have hxs : x < 2 ^ x.size := Nat.lt_size_self x
      by_cases hle : s ≤ x.size
      · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← pow_add, Nat.sub_add_cancel hle]
        exact hxs
      · exfalso
        have hlt2 : x < 2 ^ s := lt_of_lt_of_le hxs (Nat.pow_le_pow_right (by omega) (by omega))
        have hzero : x / 2 ^ s = 0 := Nat.div_eq_of_lt hlt2
        exact hx (by rw [Nat.shiftRight_eq_div_pow]; exact hzero)
    have hsz : (x >>> s).size ≤ x.size - s := Nat.size_le.mpr hlt
    have hle : s ≤ x.size := by
      by_contra hgt
      have hlt2 : x < 2 ^ s := lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by omega) (by omega))
      exact hx (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlt2)
    omega

theorem factor_bits_above_le (n e : ℕ) : (Factor.above n e).bits ≤ n.size + e := by
  simp only [Factor.bits, Factor.above]
  have h1 := size_shiftRight_add_le (n - 1) (n.log2 - 15)
  have h2 : (n - 1).size ≤ n.size := Nat.size_le_size (Nat.sub_le n 1)
  have h3 : n.log2 ≤ n.size := by
    by_cases hn : n = 0
    · subst hn; simp
    · have hlog : 2 ^ n.log2 ≤ n := Nat.log2_self_le hn
      have hsz : n < 2 ^ n.size := Nat.lt_size_self n
      have hlt : 2 ^ n.log2 < 2 ^ n.size := lt_of_le_of_lt hlog hsz
      exact le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt)
  omega

theorem factor_units_lt (a : Factor) (e : ℕ) : a.units e < 2 ^ (a.bits + 1 - e) + 1 := by
  simp only [Factor.units]
  split_ifs with hle
  · rw [Nat.shiftLeft_eq]
    have hlt : a.lead + 1 ≤ 2 ^ a.lead.size := Nat.lt_size_self a.lead
    have h1 : (a.lead + 1) * 2 ^ (a.exp - e) ≤ 2 ^ a.lead.size * 2 ^ (a.exp - e) :=
      Nat.mul_le_mul_right _ hlt
    rw [← pow_add] at h1
    have hexp : a.lead.size + (a.exp - e) ≤ a.bits + 1 - e := by
      simp only [Factor.bits]; omega
    exact lt_of_le_of_lt (le_trans h1 (Nat.pow_le_pow_right (by omega) hexp)) (Nat.lt_succ_self _)
  · rw [Nat.shiftRight_eq_div_pow]
    have hlt : a.lead < 2 ^ a.lead.size := Nat.lt_size_self a.lead
    have hdiv : a.lead / 2 ^ (e - a.exp) < 2 ^ (a.bits + 1 - e) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
      have hexp : a.lead.size ≤ a.bits + 1 - e + (e - a.exp) := by
        simp only [Factor.bits]; omega
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hexp)
    omega

theorem factor_bits_max_le (a b : Factor) : (Max.max a b).bits ≤ max a.bits b.bits + 2 := by
  change (Factor.combine a b Max.max).bits ≤ max a.bits b.bits + 2
  simp only [Factor.combine]
  set e := max a.exp b.exp - 32
  have h1 := factor_bits_above_le (max (a.units e) (b.units e)) e
  have ha := factor_units_lt a e
  have hb := factor_units_lt b e
  have hmax : max (a.units e) (b.units e) < 2 ^ (max a.bits b.bits + 2 - e) := by
    have hpow : 2 ^ (max a.bits b.bits + 1 - e) + 1 ≤ 2 ^ (max a.bits b.bits + 2 - e) := by
      have he : e ≤ max a.bits b.bits := by
        simp only [e, Factor.bits]; omega
      have hEq : max a.bits b.bits + 2 - e = (max a.bits b.bits + 1 - e) + 1 := by omega
      rw [hEq, pow_succ]
      have hpos : 1 ≤ 2 ^ (max a.bits b.bits + 1 - e) := Nat.one_le_two_pow
      omega
    have ha' : a.units e < 2 ^ (max a.bits b.bits + 1 - e) + 1 :=
      lt_of_lt_of_le ha (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by omega)) 1)
    have hb' : b.units e < 2 ^ (max a.bits b.bits + 1 - e) + 1 :=
      lt_of_lt_of_le hb (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by omega)) 1)
    exact lt_of_lt_of_le (max_lt ha' hb') hpow
  have hsz : (max (a.units e) (b.units e)).size ≤ max a.bits b.bits + 2 - e := Nat.size_le.mpr hmax
  have he : e ≤ max a.bits b.bits := by simp only [e, Factor.bits]; omega
  omega

theorem factor_bits_add_le (a b : Factor) : (a + b).bits ≤ max a.bits b.bits + 3 := by
  change (Factor.combine a b (· + ·)).bits ≤ max a.bits b.bits + 3
  simp only [Factor.combine]
  set e := max a.exp b.exp - 32
  have h1 := factor_bits_above_le (a.units e + b.units e) e
  have ha := factor_units_lt a e
  have hb := factor_units_lt b e
  have he : e ≤ max a.bits b.bits := by simp only [e, Factor.bits]; omega
  have hsum : a.units e + b.units e < 2 ^ (max a.bits b.bits + 3 - e) := by
    have ha' : a.units e < 2 ^ (max a.bits b.bits + 1 - e) + 1 :=
      lt_of_lt_of_le ha (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by omega)) 1)
    have hb' : b.units e < 2 ^ (max a.bits b.bits + 1 - e) + 1 :=
      lt_of_lt_of_le hb (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by omega)) 1)
    have hEq : max a.bits b.bits + 3 - e = (max a.bits b.bits + 1 - e) + 2 := by omega
    rw [hEq, pow_add]
    have hpos : 1 ≤ 2 ^ (max a.bits b.bits + 1 - e) := Nat.one_le_two_pow
    omega
  have hsz : (a.units e + b.units e).size ≤ max a.bits b.bits + 3 - e := Nat.size_le.mpr hsum
  omega

theorem factor_bits_mul_le (a b : Factor) : (a * b).bits ≤ a.bits + b.bits + 2 := by
  change (Factor.above ((a.lead + 1) * (b.lead + 1)) (a.exp + b.exp)).bits ≤ a.bits + b.bits + 2
  have h1 := factor_bits_above_le ((a.lead + 1) * (b.lead + 1)) (a.exp + b.exp)
  have ha : a.lead + 1 ≤ 2 ^ a.lead.size := Nat.lt_size_self a.lead
  have hb : b.lead + 1 ≤ 2 ^ b.lead.size := Nat.lt_size_self b.lead
  have hprod : (a.lead + 1) * (b.lead + 1) < 2 ^ (a.lead.size + b.lead.size + 1) := by
    calc (a.lead + 1) * (b.lead + 1) ≤ 2 ^ a.lead.size * 2 ^ b.lead.size := Nat.mul_le_mul ha hb
      _ = 2 ^ (a.lead.size + b.lead.size) := (pow_add 2 _ _).symm
      _ < 2 ^ (a.lead.size + b.lead.size + 1) := by rw [pow_succ]; have := Nat.two_pow_pos (a.lead.size + b.lead.size); omega
  have hsz : ((a.lead + 1) * (b.lead + 1)).size ≤ a.lead.size + b.lead.size + 1 := Nat.size_le.mpr hprod
  simp only [Factor.bits] at h1 ⊢
  omega

theorem factor_bits_pow_le (a : Factor) (c : ℕ) : (a ^ c).bits ≤ c * (a.bits + 6) + 2 := by
  let F : ℕ → Factor := fun k => k.binaryRec (1 : Factor) fun odd _ x => bif odd then x * x * a else x * x
  suffices h : (F c).bits + 2 ≤ max 1 c * (a.bits + 6) by
    change (F c).bits ≤ c * (a.bits + 6) + 2
    by_cases hc : c = 0
    · subst hc; simp [F, Factor.bits]; decide
    · have hm : max 1 c = c := max_eq_right (by omega)
      rw [hm] at h; omega
  refine Nat.binaryRec (motive := fun k => (F k).bits + 2 ≤ max 1 k * (a.bits + 6)) ?_ ?_ c
  · have h10 : (1 : Factor).bits = 0 := by decide
    simp only [F, Nat.binaryRec_zero, h10, max_eq_left (Nat.zero_le 1), one_mul]; omega
  · intro b m ih
    have hF : F (Nat.bit b m) = bif b then F m * F m * a else F m * F m := by
      simp only [F]
      rw [Nat.binaryRec_eq]
      exact Or.inl (by simp only [Bool.cond_false]; decide)
    rw [hF]
    cases b
    · simp only [Bool.cond_false, Nat.bit_false]
      by_cases hm0 : m = 0
      · subst hm0
        have h11 : ((1 : Factor) * 1).bits = 0 := by decide
        simp only [F, Nat.binaryRec_zero, h11, Nat.mul_zero, max_eq_left (Nat.zero_le 1), one_mul]; omega
      · have h2 := factor_bits_mul_le (F m) (F m)
        have hm1 : max 1 m = m := max_eq_right (by omega)
        have hm2 : max 1 (2 * m) = 2 * m := max_eq_right (by omega)
        rw [hm1] at ih; rw [hm2]
        have hmul : 2 * m * (a.bits + 6) = 2 * (m * (a.bits + 6)) := by ring
        omega
    · simp only [Bool.cond_true, Nat.bit_true]
      have h1 := factor_bits_mul_le (F m * F m) a
      have h2 := factor_bits_mul_le (F m) (F m)
      by_cases hm0 : m = 0
      · subst hm0
        have h11 : ((1 : Factor) * 1).bits = 0 := by decide
        have h1a := factor_bits_mul_le (1 * 1) a
        rw [h11] at h1a
        simp only [F, Nat.binaryRec_zero, Nat.mul_zero, zero_add, max_self, one_mul]
        omega
      · have hm1 : max 1 m = m := max_eq_right (by omega)
        have hm2 : max 1 (2 * m + 1) = 2 * m + 1 := max_eq_right (by omega)
        rw [hm1] at ih; rw [hm2]
        have hmul : (2 * m + 1) * (a.bits + 6) = 2 * (m * (a.bits + 6)) + (a.bits + 6) := by ring
        omega

/-! ## 2. `Power` and `Monomial` Invariant Lemmas -/

def MonoLe (m : Monomial) (w d : ℕ) : Prop :=
  m.length ≤ w ∧ ∀ e ∈ m, e.deg ≤ d

theorem power_deg_max_le (e f : Power) : (Max.max e f).deg ≤ max e.deg f.deg := by
  change max e.lin f.lin + (max e.deg f.deg - max e.lin f.lin) ≤ max e.deg f.deg
  have h1 : e.lin ≤ e.deg := Nat.le_add_right _ _
  have h2 : f.lin ≤ f.deg := Nat.le_add_right _ _
  omega

theorem power_deg_add_le (e f : Power) : (e + f).deg ≤ e.deg + f.deg := by
  change (e.lin + f.lin) + (e.log + f.log) ≤ (e.lin + e.log) + (f.lin + f.log)
  omega

theorem mono_join_max_le {a b : Monomial} {w d : ℕ}
    (ha : MonoLe a w d) (hb : MonoLe b w d) :
    MonoLe (Monomial.join Max.max a b) w d := by
  fun_induction Monomial.join Max.max a b generalizing w with
  | case1 b => exact hb
  | case2 a => exact ha
  | case3 s b =>
    refine ⟨by simpa using hb.1, fun e he => ?_⟩
    rcases List.mem_map.mp he with ⟨t, ht, rfl⟩
    have hs : s.deg ≤ d := ha.2 s (List.mem_singleton_self s)
    have htd : t.deg ≤ d := hb.2 t ht
    have hmax := power_deg_max_le s t
    omega
  | case4 a t =>
    refine ⟨by simpa using ha.1, fun e he => ?_⟩
    rcases List.mem_map.mp he with ⟨s, hs, rfl⟩
    have hsd : s.deg ≤ d := ha.2 s hs
    have htd : t.deg ≤ d := hb.2 t (List.mem_singleton_self t)
    have hmax := power_deg_max_le s t
    omega
  | case5 a b r c d' u ih =>
    have ha_tl : MonoLe (b :: r) (w - 1) d :=
      ⟨by have h1 := ha.1; simp only [List.length_cons] at h1 ⊢; omega, fun e he => ha.2 e (List.mem_cons_of_mem a he)⟩
    have hb_tl : MonoLe (d' :: u) (w - 1) d :=
      ⟨by have h1 := hb.1; simp only [List.length_cons] at h1 ⊢; omega, fun e he => hb.2 e (List.mem_cons_of_mem c he)⟩
    have hrec := ih ha_tl hb_tl
    refine ⟨by have h1 := ha.1; have h2 := hrec.1; simp only [List.length_cons] at h1 ⊢; omega,
            fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | htl
    · have := power_deg_max_le a c
      have := ha.2 a (List.mem_cons_self ..)
      have := hb.2 c (List.mem_cons_self ..)
      omega
    · exact hrec.2 e htl

theorem mono_join_add_le {a b : Monomial} {w₁ w₂ d₁ d₂ : ℕ}
    (ha : MonoLe a w₁ d₁) (hb : MonoLe b w₂ d₂) :
    MonoLe (Monomial.join (· + ·) a b) (max w₁ w₂) (d₁ + d₂) := by
  fun_induction Monomial.join (· + ·) a b generalizing w₁ w₂ with
  | case1 b =>
    exact ⟨le_trans hb.1 (le_max_right _ _), fun e he => le_trans (hb.2 e he) (Nat.le_add_left _ _)⟩
  | case2 a =>
    exact ⟨le_trans ha.1 (le_max_left _ _), fun e he => le_trans (ha.2 e he) (Nat.le_add_right _ _)⟩
  | case3 s b =>
    refine ⟨by simpa using le_trans hb.1 (le_max_right w₁ w₂), fun e he => ?_⟩
    rcases List.mem_map.mp he with ⟨t, ht, rfl⟩
    have := power_deg_add_le s t
    have := ha.2 s (List.mem_singleton_self s)
    have := hb.2 t ht
    omega
  | case4 a t =>
    refine ⟨by simpa using le_trans ha.1 (le_max_left w₁ w₂), fun e he => ?_⟩
    rcases List.mem_map.mp he with ⟨s, hs, rfl⟩
    have := power_deg_add_le s t
    have := ha.2 s hs
    have := hb.2 t (List.mem_singleton_self t)
    omega
  | case5 a b r c d' u ih =>
    have ha_tl : MonoLe (b :: r) (w₁ - 1) d₁ :=
      ⟨by have h1 := ha.1; simp only [List.length_cons] at h1 ⊢; omega, fun e he => ha.2 e (List.mem_cons_of_mem a he)⟩
    have hb_tl : MonoLe (d' :: u) (w₂ - 1) d₂ :=
      ⟨by have h1 := hb.1; simp only [List.length_cons] at h1 ⊢; omega, fun e he => hb.2 e (List.mem_cons_of_mem c he)⟩
    have hrec := ih ha_tl hb_tl
    refine ⟨?_, fun e he => ?_⟩
    · simp only [List.length_cons]
      have h1 := ha.1; have h2 := hb.1
      simp only [List.length_cons] at h1 h2
      have h3 := hrec.1
      omega
    · simp only [List.mem_cons] at he
      rcases he with rfl | htl
      · have := power_deg_add_le a c
        have := ha.2 a (List.mem_cons_self ..)
        have := hb.2 c (List.mem_cons_self ..)
        omega
      · exact hrec.2 e htl

/-! ## 3. `PolSummary`, `TierLe`, `PolLe`, and `flat` Extraction -/

structure PolSummary where
  bits   : ℕ
  width  : ℕ
  maxDeg : ℕ
  count  : ℕ
  tiers  : ℕ
deriving Repr, DecidableEq

def PolSummary.max (s₁ s₂ : PolSummary) : PolSummary :=
  ⟨Max.max s₁.bits s₂.bits, Max.max s₁.width s₂.width,
   Max.max s₁.maxDeg s₂.maxDeg, Max.max s₁.count s₂.count, Max.max s₁.tiers s₂.tiers⟩

def TierLe (t : Tier) (b w d c : ℕ) : Prop :=
  t.factor.bits ≤ b ∧
  t.monos.length ≤ c ∧
  ∀ m ∈ t.monos, MonoLe m w d

def PolLe (P : Pol) (s : PolSummary) : Prop :=
  P.tiers.length ≤ s.tiers ∧
  ∀ t ∈ P.tiers, TierLe t s.bits s.width s.maxDeg s.count

theorem TierLe.mono {t : Tier} {b₁ b₂ w₁ w₂ d₁ d₂ c₁ c₂ : ℕ}
    (h : TierLe t b₁ w₁ d₁ c₁)
    (hb : b₁ ≤ b₂) (hw : w₁ ≤ w₂) (hd : d₁ ≤ d₂) (hc : c₁ ≤ c₂) :
    TierLe t b₂ w₂ d₂ c₂ :=
  ⟨le_trans h.1 hb, le_trans h.2.1 hc, fun m hm =>
    ⟨le_trans (h.2.2 m hm).1 hw, fun e he => le_trans ((h.2.2 m hm).2 e he) hd⟩⟩

theorem PolLe.mono {P : Pol} {s₁ s₂ : PolSummary}
    (h : PolLe P s₁)
    (hb : s₁.bits ≤ s₂.bits) (hw : s₁.width ≤ s₂.width)
    (hd : s₁.maxDeg ≤ s₂.maxDeg) (hc : s₁.count ≤ s₂.count) (ht : s₁.tiers ≤ s₂.tiers) :
    PolLe P s₂ :=
  ⟨le_trans h.1 ht, fun t ht' => (h.2 t ht').mono hb hw hd hc⟩

theorem PolLe.mono_max_left {P : Pol} {s₁ s₂ : PolSummary} (h : PolLe P s₁) :
    PolLe P (s₁.max s₂) :=
  h.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)

theorem PolLe.mono_max_right {P : Pol} {s₁ s₂ : PolSummary} (h : PolLe P s₂) :
    PolLe P (s₁.max s₂) :=
  h.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

/-- `Monomial.put` preserves `MonoLe` and increases length by at most 1. -/
theorem mono_put_le {a : Monomial} {B : List Monomial} {w d : ℕ}
    (ha : MonoLe a w d) (hB : ∀ m ∈ B, MonoLe m w d) :
    (Monomial.put a B).length ≤ B.length + 1 ∧ ∀ m ∈ Monomial.put a B, MonoLe m w d := by
  simp only [Monomial.put]
  split_ifs
  · exact ⟨Nat.le_succ _, hB⟩
  · refine ⟨by simp only [List.length_cons]; exact Nat.add_le_add_right (List.length_filter_le _ _) 1,
            fun m hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | htl
    · exact ha
    · exact hB m (List.mem_of_mem_filter htl)

/-- `Monomial.closest` returns either `a` or an element of `B`, so preserves `MonoLe`. -/
theorem mono_closest_le {a : Monomial} {B : List Monomial} {w d : ℕ}
    (ha : MonoLe a w d) (hB : ∀ m ∈ B, MonoLe m w d) :
    MonoLe (Monomial.closest a B) w d := by
  simp only [Monomial.closest]
  have hfold : ∀ (init : Option (ℕ × Monomial)),
      (∀ p, init = some p → MonoLe p.2 w d) →
      ∀ p, B.foldl (fun best b =>
        let loss := 2 * Monomial.joinDeg a b - b.sum.deg
        if best.all (loss < ·.1) then some (loss, b) else best) init = some p →
      MonoLe p.2 w d := by
    induction B with
    | nil => intro init hi p hp; exact hi p hp
    | cons b tl ih =>
      intro init hi p hp
      simp only [List.foldl_cons] at hp
      refine ih (fun m hm => hB m (List.mem_cons_of_mem b hm)) _ ?_ p hp
      intro q hq
      split_ifs at hq
      · cases hq; exact hB b (List.mem_cons_self ..)
      · exact hi q hq
  cases h : B.foldl (fun best b =>
    let loss := 2 * Monomial.joinDeg a b - b.sum.deg
    if best.all (loss < ·.1) then some (loss, b) else best) none with
  | none => simpa [h] using ha
  | some p => exact hfold none (fun _ h0 => by cases h0) p h

/-- `Monomial.absorb` preserves `MonoLe` and caps length at `max B.length Monomial.room` (or `+ 1`). -/
theorem mono_absorb_le {a : Monomial} {B : List Monomial} {w d : ℕ}
    (ha : MonoLe a w d) (hB : ∀ m ∈ B, MonoLe m w d) :
    (Monomial.absorb a B).length ≤ B.length + 1 ∧ ∀ m ∈ Monomial.absorb a B, MonoLe m w d := by
  simp only [Monomial.absorb]
  split_ifs
  · exact mono_put_le ha hB
  · exact mono_put_le (mono_join_max_le ha (mono_closest_le ha hB)) hB

theorem mono_sorted_le {A : List Monomial} {w d : ℕ} (hA : ∀ m ∈ A, MonoLe m w d) :
    (Monomial.sorted A).length = A.length ∧ ∀ m ∈ Monomial.sorted A, MonoLe m w d := by
  have hperm : (Monomial.sorted A).Perm A := by
    simp only [Monomial.sorted]
    have h1 := List.mergeSort_perm (A.map fun a => (a.sum.weight, a)) (fun x1 x2 => decide (x1.1 ≤ x2.1))
    have h2 := h1.map Prod.snd
    simpa [List.map_map, Function.comp_def] using h2
  exact ⟨hperm.length_eq, fun m hm => hA m (hperm.mem_iff.mp hm)⟩

theorem mono_prune_le {A : List Monomial} {w d : ℕ} (hA : ∀ m ∈ A, MonoLe m w d) :
    (Monomial.prune A).length ≤ A.length ∧ ∀ m ∈ Monomial.prune A, MonoLe m w d := by
  have hfold : ∀ (L : List Monomial), (∀ m ∈ L, MonoLe m w d) →
      (L.foldr Monomial.absorb []).length ≤ L.length ∧ ∀ m ∈ L.foldr Monomial.absorb [], MonoLe m w d := by
    intro L hL
    induction L with
    | nil => simp
    | cons x tl ih =>
      have htl := ih (fun m hm => hL m (List.mem_cons_of_mem x hm))
      have habs := mono_absorb_le (hL x (List.mem_cons_self ..)) htl.2
      exact ⟨by simp only [List.foldr_cons, List.length_cons]; omega, habs.2⟩
  have hs := mono_sorted_le hA
  have hf := hfold (Monomial.sorted A) hs.2
  exact ⟨by simp only [Monomial.prune]; omega, hf.2⟩

theorem mono_union_le {A B : List Monomial} {w d : ℕ}
    (hA : ∀ m ∈ A, MonoLe m w d) (hB : ∀ m ∈ B, MonoLe m w d) :
    (Monomial.union A B).length ≤ A.length + B.length ∧ ∀ m ∈ Monomial.union A B, MonoLe m w d := by
  have hputFold : ∀ (X Y : List Monomial), (∀ m ∈ X, MonoLe m w d) → (∀ m ∈ Y, MonoLe m w d) →
      (X.foldr Monomial.put Y).length ≤ X.length + Y.length ∧ ∀ m ∈ X.foldr Monomial.put Y, MonoLe m w d := by
    intro X Y hX hY
    induction X with
    | nil => exact ⟨by simp, hY⟩
    | cons x tl ih =>
      have htl := ih (fun m hm => hX m (List.mem_cons_of_mem x hm))
      have hp := mono_put_le (hX x (List.mem_cons_self ..)) htl.2
      exact ⟨by simp only [List.foldr_cons, List.length_cons]; omega, hp.2⟩
  have habsFold : ∀ (X Y : List Monomial), (∀ m ∈ X, MonoLe m w d) → (∀ m ∈ Y, MonoLe m w d) →
      (X.foldr Monomial.absorb Y).length ≤ X.length + Y.length ∧ ∀ m ∈ X.foldr Monomial.absorb Y, MonoLe m w d := by
    intro X Y hX hY
    induction X with
    | nil => exact ⟨by simp, hY⟩
    | cons x tl ih =>
      have htl := ih (fun m hm => hX m (List.mem_cons_of_mem x hm))
      have hp := mono_absorb_le (hX x (List.mem_cons_self ..)) htl.2
      exact ⟨by simp only [List.foldr_cons, List.length_cons]; omega, hp.2⟩
  simp only [Monomial.union]
  set C := if A.length ≤ B.length then A.foldr Monomial.put B else B.foldr Monomial.put A
  have hC : C.length ≤ A.length + B.length ∧ ∀ m ∈ C, MonoLe m w d := by
    by_cases hle : A.length ≤ B.length
    · simp only [C, hle, ↓reduceIte]; exact hputFold A B hA hB
    · simp only [C, hle, ↓reduceIte]
      have h := hputFold B A hB hA
      exact ⟨by omega, h.2⟩
  by_cases hroom : C.length ≤ Monomial.room
  · simp only [hroom, ↓reduceIte]; exact hC
  · simp only [hroom, ↓reduceIte, List.splitAt_eq]
    have hs := mono_sorted_le hC.2
    have hlow : ∀ m ∈ (Monomial.sorted C).take (C.length - Monomial.room), MonoLe m w d :=
      fun m hm => hs.2 m (List.mem_of_mem_take hm)
    have hhigh : ∀ m ∈ (Monomial.sorted C).drop (C.length - Monomial.room), MonoLe m w d :=
      fun m hm => hs.2 m (List.mem_of_mem_drop hm)
    have hf := habsFold _ _ hlow hhigh
    refine ⟨?_, hf.2⟩
    have hlen : ((Monomial.sorted C).take (C.length - Monomial.room)).length +
                ((Monomial.sorted C).drop (C.length - Monomial.room)).length = C.length := by
      rw [← List.length_append, List.take_append_drop, hs.1]
    omega

theorem tier_add_le {P Q : Tier} {b₁ b₂ w d c₁ c₂ : ℕ}
    (hP : TierLe P b₁ w d c₁) (hQ : TierLe Q b₂ w d c₂) :
    TierLe (P.add Q) (max b₁ b₂ + 3) w d (c₁ + c₂) := by
  have hb := factor_bits_add_le P.factor Q.factor
  have hu := mono_union_le hP.2.2 hQ.2.2
  refine ⟨?_, ?_, hu.2⟩
  · change (P.factor + Q.factor).bits ≤ max b₁ b₂ + 3
    have := hP.1; have := hQ.1; omega
  · exact le_trans hu.1 (Nat.add_le_add hP.2.1 hQ.2.1)

/-- Final extraction: `PolLe P s` directly bounds `P.flat.bits` and `P.flat.deg`! -/
theorem PolLe.flat_bits_le {P : Pol} {s : PolSummary} (h : PolLe P s) :
    P.flat.bits ≤ s.bits + 3 * s.tiers := by
  have hfold : ∀ (l : List Tier) (acc : Tier) (bAcc : ℕ),
      acc.factor.bits ≤ bAcc →
      (∀ t ∈ l, t.factor.bits ≤ s.bits) →
      (l.foldr Tier.add acc).factor.bits ≤ max bAcc s.bits + 3 * l.length := by
    intro l acc bAcc hAcc hl
    induction l with
    | nil => simp; omega
    | cons t tl ih =>
      simp only [List.foldr_cons, List.length_cons]
      have htl := ih (fun x hx => hl x (List.mem_cons_of_mem t hx))
      have hadd := factor_bits_add_le t.factor (tl.foldr Tier.add acc).factor
      have ht : t.factor.bits ≤ s.bits := hl t (List.mem_cons_self ..)
      change (t.factor + (tl.foldr Tier.add acc).factor).bits ≤ _
      omega
  have hfirst : P.first.factor.bits ≤ s.bits := (h.2 P.first (List.mem_cons_self ..)).1
  have hrest : ∀ t ∈ P.rest, t.factor.bits ≤ s.bits :=
    fun t ht => (h.2 t (List.mem_cons_of_mem P.first ht)).1
  have hf := hfold P.rest P.first s.bits hfirst hrest
  have hlen : P.rest.length + 1 ≤ s.tiers := h.1
  change (P.rest.foldr Tier.add P.first).factor.bits ≤ s.bits + 3 * s.tiers
  omega

theorem PolLe.flat_deg_le {P : Pol} {s : PolSummary} (h : PolLe P s) :
    P.flat.deg ≤ s.width * s.maxDeg := by
  have hfold : ∀ (l : List Tier) (acc : Tier),
      (∀ m ∈ acc.monos, MonoLe m s.width s.maxDeg) →
      (∀ t ∈ l, ∀ m ∈ t.monos, MonoLe m s.width s.maxDeg) →
      ∀ m ∈ (l.foldr Tier.add acc).monos, MonoLe m s.width s.maxDeg := by
    intro l acc hAcc hl
    induction l with
    | nil => exact hAcc
    | cons t tl ih =>
      have htl := ih (fun x hx => hl x (List.mem_cons_of_mem t hx))
      exact (mono_union_le (hl t (List.mem_cons_self ..)) htl).2
  have hmonos : ∀ m ∈ P.flat.monos, MonoLe m s.width s.maxDeg :=
    hfold P.rest P.first (h.2 P.first (List.mem_cons_self ..)).2.2
      (fun t ht => (h.2 t (List.mem_cons_of_mem P.first ht)).2.2)
  -- Every monomial `m` with `MonoLe m w d` has `m.sum.deg ≤ w * d`
  have hsumDeg : ∀ (m : Monomial), MonoLe m s.width s.maxDeg → m.sum.deg ≤ s.width * s.maxDeg := by
    intro m hm
    have haux : ∀ (xs : Monomial), (∀ e ∈ xs, e.deg ≤ s.maxDeg) → xs.sum.deg ≤ xs.length * s.maxDeg := by
      intro xs hxs
      induction xs with
      | nil => exact Nat.zero_le _
      | cons e tl ih =>
        have he : e.deg ≤ s.maxDeg := hxs e (List.mem_cons_self ..)
        have htl := ih (fun x hx => hxs x (List.mem_cons_of_mem e hx))
        have hadd := power_deg_add_le e tl.sum
        simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
    exact le_trans (haux m hm.2) (Nat.mul_le_mul_right s.maxDeg hm.1)
  have htop : ∀ (ms : List Monomial), (∀ m ∈ ms, m.sum.deg ≤ s.width * s.maxDeg) →
      (ms.map (·.sum.deg)).foldr Max.max 0 ≤ s.width * s.maxDeg := by
    intro ms hms
    induction ms with
    | nil => simp
    | cons m tl ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (hms m (List.mem_cons_self ..)) (ih fun x hx => hms x (List.mem_cons_of_mem m hx))
  exact htop P.flat.monos (fun m hm => hsumDeg m (hmonos m hm))

end QL.MLKEMn256
