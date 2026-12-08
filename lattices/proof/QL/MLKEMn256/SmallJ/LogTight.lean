/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.Tight

/-!
# Bignum-Free Log-Exponent Summary Bounds (`LogPolLe`) for `QL.Pol`

Wraps `TightPolLe` so that `bits` and `maxDeg` are tracked by their binary exponents `(eb, ed)`
(`bits ≤ 2 ^ eb`, `maxDeg ≤ 2 ^ ed`) alongside `t.factor.lead < 2 ^ 16`:
1. Every number in `LogSummary` stays a small machine integer (`< 10^6`) across arbitrarily deep
   chains of `Pol.subst` — zero GMP bignums are ever materialized in meta or in the kernel.
2. Every `Nat.size` readout (`P.flat.bits.size`, `P.flat.deg.size`, `polValHole`) depends ONLY
   linearly on `(eb, ed)`, keeping the `treeDepth` bound `D` a small concrete integer!
3. All `Pol` and `Subst` transfer lemmas (`of_add`, `of_max`, `of_mul`, `of_min`, `of_ite`,
   `of_shift`, `of_pow_log`, `of_lg`, `of_side_low/high`, `of_sumHead`, `of_subst`, `LogSubstLe.*`)
   are completely side-condition-free.
-/

namespace QL.MLKEMn256

open QL QL.Power QL.Monomial

/-! ## 1. Elementary `2^k` and `Factor.lead < 2^16` Helpers -/

theorem factor_above_lead_lt (n e : ℕ) : (Factor.above n e).lead < 2 ^ 16 := by
  change (n - 1) >>> (n.log2 - 15) < 2 ^ 16
  rw [Nat.shiftRight_eq_div_pow]
  by_cases hn : n = 0
  · subst hn; decide
  · have hlt : n - 1 < 2 ^ (n.log2 + 1) := by
      have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
      omega
    by_cases h15 : n.log2 ≤ 15
    · have h0 : n.log2 - 15 = 0 := Nat.sub_eq_zero_of_le h15
      rw [h0, pow_zero, Nat.div_one]
      have hpow : 2 ^ (n.log2 + 1) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hsum : (n.log2 - 15) + 16 = n.log2 + 1 := by omega
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm, hsum]
      exact hlt

theorem factor_one_lead_lt : (1 : Factor).lead < 2 ^ 16 := by decide
theorem factor_add_lead_lt (a b : Factor) : (a + b).lead < 2 ^ 16 := factor_above_lead_lt _ _
theorem factor_max_lead_lt (a b : Factor) : (Max.max a b).lead < 2 ^ 16 := factor_above_lead_lt _ _
theorem factor_mul_lead_lt (a b : Factor) : (a * b).lead < 2 ^ 16 := factor_above_lead_lt _ _

theorem factor_pow_lead_lt (a : Factor) (c : ℕ) : (a ^ c).lead < 2 ^ 16 := by
  change (Nat.binaryRec (motive := fun _ => Factor) (1 : Factor) (fun odd _ x => bif odd then x * x * a else x * x) c).lead < 2 ^ 16
  induction c using Nat.binaryRec with
  | zero => exact factor_one_lead_lt
  | bit b n _ =>
    rw [Nat.binaryRec_eq _ _ (Or.inl rfl)]
    cases b <;> dsimp only [cond]
    · exact factor_mul_lead_lt _ _
    · exact factor_mul_lead_lt _ _

theorem two_pow_add_two_pow_le (a b : ℕ) : 2 ^ a + 2 ^ b ≤ 2 ^ (Max.max a b + 1) := by
  have ha : 2 ^ a ≤ 2 ^ Max.max a b := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hb : 2 ^ b ≤ 2 ^ Max.max a b := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  rw [pow_succ]; omega

theorem nat_le_two_pow_size (n : ℕ) : n ≤ 2 ^ n.size :=
  le_of_lt (Nat.lt_size_self n)

theorem two_pow_add_nat_le (a c : ℕ) : 2 ^ a + c ≤ 2 ^ (Max.max a c.size + 1) :=
  le_trans (Nat.add_le_add_left (nat_le_two_pow_size c) _) (two_pow_add_two_pow_le a c.size)

theorem size_two_pow_le (k : ℕ) : (2 ^ k).size ≤ k + 1 := by
  refine Nat.size_le.mpr ?_
  exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)

theorem size_two_pow_add_nat_le (k c : ℕ) : (2 ^ k + c).size ≤ Max.max k c.size + 2 :=
  le_trans (Nat.size_le_size (two_pow_add_nat_le k c)) (size_two_pow_le _)

theorem nat_mul_two_pow_le (a k : ℕ) : a * 2 ^ k ≤ 2 ^ (a.size + k) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (nat_le_two_pow_size a)

theorem two_pow_mul_two_pow_eq (a b : ℕ) : 2 ^ a * 2 ^ b = 2 ^ (a + b) :=
  (pow_add 2 a b).symm

private theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl

/-- Kernel-fast `max` using raw `Nat.ble` + `Bool.cond` (avoids `Max`/`DecidableLE` typeclass reduction). -/
def fastMax (a b : ℕ) : ℕ :=
  cond (Nat.ble a b) b a

theorem fastMax_eq_max (a b : ℕ) : fastMax a b = Max.max a b := by
  unfold fastMax
  cases h : Nat.ble a b
  · simp only [Bool.cond_false]
    have hnot : ¬ (a ≤ b) := fun hle => by
      have ht : Nat.ble a b = true := Nat.ble_eq.mpr hle
      rw [h] at ht; cases ht
    omega
  · simp only [Bool.cond_true]
    have hle : a ≤ b := Nat.ble_eq.mp h
    omega

theorem le_fastMax_left (a b : ℕ) : a ≤ fastMax a b := by
  rw [fastMax_eq_max]; exact le_max_left a b

theorem le_fastMax_right (a b : ℕ) : b ≤ fastMax a b := by
  rw [fastMax_eq_max]; exact le_max_right a b

/-- Kernel-fast exact `Nat.size n` for `n < 2^64` via a 5-comparison `Nat.ble` binary tree
(falling back to `Nat.size n` for `n ≥ 2^64`). Avoids `WellFounded.fix` in the kernel while
staying bit-for-bit equal to `Nat.size n` across all machine-word sizes. -/
def fastSize (n : ℕ) : ℕ :=
  cond (Nat.ble n 65535)
    (cond (Nat.ble n 255)
      (cond (Nat.ble n 15)
        (cond (Nat.ble n 3)
          (cond (Nat.ble n 1)
            (cond (Nat.ble n 0) 0 1)
            2)
          (cond (Nat.ble n 7) 3 4))
        (cond (Nat.ble n 63)
          (cond (Nat.ble n 31) 5 6)
          (cond (Nat.ble n 127) 7 8)))
      (cond (Nat.ble n 4095)
        (cond (Nat.ble n 1023)
          (cond (Nat.ble n 511) 9 10)
          (cond (Nat.ble n 2047) 11 12))
        (cond (Nat.ble n 16383)
          (cond (Nat.ble n 8191) 13 14)
          (cond (Nat.ble n 32767) 15 16))))
    (cond (Nat.ble n 4294967295)
      (cond (Nat.ble n 16777215)
        (cond (Nat.ble n 1048575)
          (cond (Nat.ble n 262143)
            (cond (Nat.ble n 131071) 17 18)
            (cond (Nat.ble n 524287) 19 20))
          (cond (Nat.ble n 4194303)
            (cond (Nat.ble n 2097151) 21 22)
            (cond (Nat.ble n 8388607) 23 24)))
        (cond (Nat.ble n 268435455)
          (cond (Nat.ble n 67108863)
            (cond (Nat.ble n 33554431) 25 26)
            (cond (Nat.ble n 134217727) 27 28))
          (cond (Nat.ble n 1073741823)
            (cond (Nat.ble n 536870911) 29 30)
            (cond (Nat.ble n 2147483647) 31 32))))
      (cond (Nat.ble n 281474976710655)
        (cond (Nat.ble n 1099511627775)
          (cond (Nat.ble n 68719476735)
            (cond (Nat.ble n 17179869183)
              (cond (Nat.ble n 8589934591) 33 34)
              (cond (Nat.ble n 34359738367) 35 36))
            (cond (Nat.ble n 274877906943)
              (cond (Nat.ble n 137438953471) 37 38)
              (cond (Nat.ble n 549755813887) 39 40)))
          (cond (Nat.ble n 17592186044415)
            (cond (Nat.ble n 4398046511103)
              (cond (Nat.ble n 2199023255551) 41 42)
              (cond (Nat.ble n 8796093022207) 43 44))
            (cond (Nat.ble n 70368744177663)
              (cond (Nat.ble n 35184372088831) 45 46)
              (cond (Nat.ble n 140737488355327) 47 48))))
        (cond (Nat.ble n 18446744073709551615)
          (cond (Nat.ble n 72057594037927935)
            (cond (Nat.ble n 4503599627370495)
              (cond (Nat.ble n 1125899906842623)
                (cond (Nat.ble n 562949953421311) 49 50)
                (cond (Nat.ble n 2251799813685247) 51 52))
              (cond (Nat.ble n 18014398509481983)
                (cond (Nat.ble n 9007199254740991) 53 54)
                (cond (Nat.ble n 36028797018963967) 55 56)))
            (cond (Nat.ble n 1152921504606846975)
              (cond (Nat.ble n 288230376151711743)
                (cond (Nat.ble n 144115188075855871) 57 58)
                (cond (Nat.ble n 576460752303423487) 59 60))
              (cond (Nat.ble n 4611686018427387903)
                (cond (Nat.ble n 2305843009213693951) 61 62)
                (cond (Nat.ble n 9223372036854775807) 63 64))))
          n.size)))

private theorem size_le_cond_ble {n k a b : ℕ}
    (h1 : n ≤ k → n.size ≤ a) (h2 : k < n → n.size ≤ b) :
    n.size ≤ cond (Nat.ble n k) a b := by
  cases h : Nat.ble n k
  · simp only [Bool.cond_false]
    have hnot : ¬ (n ≤ k) := fun hle => by
      have ht : Nat.ble n k = true := Nat.ble_eq.mpr hle
      rw [h] at ht; cases ht
    exact h2 (Nat.lt_of_not_ge hnot)
  · simp only [Bool.cond_true]; exact h1 (Nat.ble_eq.mp h)

theorem size_le_fastSize (n : ℕ) : n.size ≤ fastSize n := by
  unfold fastSize
  repeat (any_goals refine size_le_cond_ble (fun _ => ?_) (fun _ => ?_))
  all_goals first | exact le_refl _ | exact Nat.size_le.mpr (by omega)

theorem nat_le_two_pow_fastSize (n : ℕ) : n ≤ 2 ^ fastSize n :=
  le_trans (nat_le_two_pow_size n) (Nat.pow_le_pow_right (by omega) (size_le_fastSize n))

theorem two_pow_add_nat_le_fast (a c : ℕ) : 2 ^ a + c ≤ 2 ^ Nat.add (fastMax a (fastSize c)) 1 := by
  rw [fastMax_eq_max]
  exact le_trans (two_pow_add_nat_le a c)
    (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (max_le_max_left a (size_le_fastSize c)) 1))

theorem two_pow_add_two_le_fast (k : ℕ) : 2 ^ k + 2 ≤ 2 ^ Nat.add (fastMax k 2) 1 := by
  have h := two_pow_add_nat_le k 2
  have hsz2 : (2 : ℕ).size = 2 := by decide
  rw [hsz2] at h
  simpa only [nat_add_eq, fastMax_eq_max] using h

theorem two_pow_add_two_pow_le_fast (a b : ℕ) : 2 ^ a + 2 ^ b ≤ 2 ^ Nat.add (fastMax a b) 1 := by
  simpa only [nat_add_eq, fastMax_eq_max] using two_pow_add_two_pow_le a b

theorem nat_mul_two_pow_le_fast (a k : ℕ) : a * 2 ^ k ≤ 2 ^ Nat.add (fastSize a) k :=
  le_trans (nat_mul_two_pow_le a k)
    (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (size_le_fastSize a) k))

def fastSumBits (b n : ℕ) : ℕ :=
  Nat.add (Nat.add b (Nat.mul 15 (Nat.mul n n))) (Nat.mul 3 n)

theorem fastSumBits_eq (b n : ℕ) : fastSumBits b n = sumBits b n := rfl

/-! ## 2. `LogSummary` and `LogPolLe` -/

structure LogSummary where
  eb    : ℕ
  width : ℕ
  ed    : ℕ
  count : ℕ
  tiers : ℕ
  deriving DecidableEq, Repr, Inhabited

@[reducible] def LogSummary.toPolSummary (ls : LogSummary) : PolSummary :=
  ⟨2 ^ ls.eb, ls.width, 2 ^ ls.ed, ls.count, ls.tiers⟩

@[reducible] def LogSummary.max (a b : LogSummary) : LogSummary :=
  ⟨fastMax a.eb b.eb, fastMax a.width b.width, fastMax a.ed b.ed,
   fastMax a.count b.count, fastMax a.tiers b.tiers⟩

def LogPolLe (P : Pol) (ls : LogSummary) : Prop :=
  TightPolLe P ls.toPolSummary ∧ ∀ t ∈ P.tiers, t.factor.lead < 2 ^ 16

theorem LogPolLe.mono {P : Pol} {a b : LogSummary} (h : LogPolLe P a)
    (heb : a.eb ≤ b.eb) (hw : a.width ≤ b.width) (hed : a.ed ≤ b.ed)
    (hm : a.count ≤ b.count) (hn : a.tiers ≤ b.tiers) : LogPolLe P b :=
  ⟨h.1.mono (Nat.pow_le_pow_right (by omega) heb) hw (Nat.pow_le_pow_right (by omega) hed) hm hn, h.2⟩

/-! ## 3. Lead-Cap Preservation Across `Pol.sum` and `Pol.pair` -/

private theorem lead_cede {P Q : Tier} (hP : P.factor.lead < 2 ^ 16) (hQ : Q.factor.lead < 2 ^ 16) :
    (P.cede Q).1.factor.lead < 2 ^ 16 ∧ (P.cede Q).2.factor.lead < 2 ^ 16 := by
  unfold Tier.cede; dsimp only; split
  · exact ⟨hP, hQ⟩
  · exact ⟨hP, factor_add_lead_lt Q.factor P.factor⟩

private theorem lead_put (θ : ℕ) : ∀ (l : List Tier) (t : Tier),
    t.factor.lead < 2 ^ 16 → (∀ s ∈ l, s.factor.lead < 2 ^ 16) →
    ∀ s ∈ Pol.put θ t l, s.factor.lead < 2 ^ 16 := by
  intro l; induction l with
  | nil =>
    intro t ht _ s hs
    simp only [Pol.put, List.mem_singleton] at hs; subst hs; exact ht
  | cons s r ih =>
    intro t ht hsr x hx
    have hs := hsr s (List.mem_cons_self ..)
    have hr := fun y hy => hsr y (List.mem_cons_of_mem s hy)
    simp only [Pol.put] at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hxr
      · exact factor_add_lead_lt s.factor t.factor
      · exact hr x hxr
    · set p := if s.bits ≤ t.bits then s.cede t else (t.cede s).swap
      have hp : p.1.factor.lead < 2 ^ 16 ∧ p.2.factor.lead < 2 ^ 16 := by
        unfold p; split
        · exact lead_cede hs ht
        · have h := lead_cede ht hs; exact ⟨h.2, h.1⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact hp.1
      · exact ih p.2 hp.2 hr x hxr

private theorem lead_foldr_put (θ : ℕ) : ∀ (l : List Tier),
    (∀ s ∈ l, s.factor.lead < 2 ^ 16) →
    ∀ s ∈ l.foldr (Pol.put θ) [], s.factor.lead < 2 ^ 16 := by
  intro l; induction l with
  | nil => intro _ _ h; cases h
  | cons t r ih =>
    intro htr s hs
    exact lead_put θ _ t (htr t (List.mem_cons_self ..)) (ih (fun x hx => htr x (List.mem_cons_of_mem t hx))) s hs

private theorem lead_foldr_add : ∀ (l : List Tier),
    (l.foldr Tier.add ⟨1, []⟩).factor.lead < 2 ^ 16 := by
  intro l; induction l with
  | nil => exact factor_one_lead_lt
  | cons t r _ => exact factor_add_lead_lt t.factor _

private theorem lead_join : ∀ (ts : List ℕ) (l : List Tier),
    (∀ s ∈ l, s.factor.lead < 2 ^ 16) →
    ∀ s ∈ Pol.join l ts, s.factor.lead < 2 ^ 16 := by
  intro ts; induction ts with
  | nil =>
    intro l _ s hs
    simp only [Pol.join, List.mem_singleton] at hs; subst hs
    exact lead_foldr_add l
  | cons θ r ih =>
    intro l hl s hs
    simp only [Pol.join] at hs
    have hp := lead_foldr_put θ l hl
    split at hs
    · exact hp s hs
    · exact ih _ hp s hs

private theorem lead_sum (l : List Tier) (hl : ∀ s ∈ l, s.factor.lead < 2 ^ 16) :
    ∀ s ∈ (Pol.sum l).tiers, s.factor.lead < 2 ^ 16 := by
  cases l with
  | nil =>
    have hj := lead_join [1, 2, 4, 16, 256] [] hl
    change ∀ s ∈ (match Pol.join [] [1, 2, 4, 16, 256] with | [] => Pol.one 1 [] | t :: r => ⟨t, r⟩).tiers, _
    cases hjeq : Pol.join [] [1, 2, 4, 16, 256] with
    | nil =>
      intro s hs; simp only [Pol.tiers, Pol.one, List.mem_singleton] at hs; subst hs
      exact factor_one_lead_lt
    | cons t r => rw [hjeq] at hj; exact hj
  | cons t₀ r₀ =>
    cases r₀ with
    | nil => exact hl
    | cons t₁ r₁ =>
      have hj := lead_join [1, 2, 4, 16, 256] (t₀ :: t₁ :: r₁) hl
      change ∀ s ∈ (match Pol.join (t₀ :: t₁ :: r₁) [1, 2, 4, 16, 256] with | [] => Pol.one 1 [] | t :: r => ⟨t, r⟩).tiers, _
      cases hjeq : Pol.join (t₀ :: t₁ :: r₁) [1, 2, 4, 16, 256] with
      | nil =>
        intro s hs; simp only [Pol.tiers, Pol.one, List.mem_singleton] at hs; subst hs
        exact factor_one_lead_lt
      | cons t r => rw [hjeq] at hj; exact hj

private theorem lead_pair : ∀ (l₂ l₁ : List Tier),
    (∀ t ∈ l₁, t.factor.lead < 2 ^ 16) → (∀ t ∈ l₂, t.factor.lead < 2 ^ 16) →
    ∀ t ∈ Pol.pair l₁ l₂, t.factor.lead < 2 ^ 16 := by
  intro l₂; induction l₂ with
  | nil => intro l₁ h₁ _; exact h₁
  | cons t r ih =>
    intro l₁ h₁ h₂ x hx
    rw [Pol.pair_equation] at hx
    cases hfind : l₁.find? (Pol.near 1 t) with
    | none =>
      rw [hfind] at hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact h₂ x (List.mem_cons_self ..)
      · exact ih l₁ h₁ (fun y hy => h₂ y (List.mem_cons_of_mem t hy)) x hxr
    | some s =>
      rw [hfind] at hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact factor_max_lead_lt s.factor t.factor
      · exact ih (l₁.erase s) (fun y hy => h₁ y (List.mem_of_mem_erase hy))
          (fun y hy => h₂ y (List.mem_cons_of_mem t hy)) x hxr

/-! ## 4. Log-Scale Cap Functions & Transfer Lemmas -/

@[reducible] def sumBitsExp (eb n : ℕ) : ℕ :=
  Nat.add (fastMax eb (fastSize (Nat.add (Nat.mul 15 (Nat.mul n n)) (Nat.mul 3 n)))) 1

private theorem sumBits_le_two_pow (eb n : ℕ) :
    sumBits (2 ^ eb) n ≤ 2 ^ sumBitsExp eb n := by
  unfold sumBits sumBitsExp
  have h1 := two_pow_add_nat_le_fast eb (15 * (n * n) + 3 * n)
  simp only [nat_add_eq, nat_mul_eq] at h1 ⊢
  omega

@[reducible] def lAddCap (s t : LogSummary) : LogSummary :=
  ⟨sumBitsExp (fastMax s.eb t.eb) (Nat.add s.tiers t.tiers),
   fastMax s.width t.width, fastMax s.ed t.ed,
   fastMax (fastMax s.count t.count) 256, 3⟩

theorem LogPolLe.of_add {P Q : Pol} {s t : LogSummary}
    (hP : LogPolLe P s) (hQ : LogPolLe Q t) :
    LogPolLe (P.add Q) (lAddCap s t) := by
  refine ⟨(hP.1.of_add hQ.1).mono ?_ (by simp only [fastMax_eq_max]; exact le_refl _) ?_ (by simp only [fastMax_eq_max]; exact le_refl _) (le_refl _),
    lead_sum (P.tiers ++ Q.tiers) fun x hx => ?_⟩
  · dsimp only [tAddCap, lAddCap, LogSummary.toPolSummary, sumBits]
    have hmax : Max.max (2 ^ s.eb) (2 ^ t.eb) ≤ 2 ^ fastMax s.eb t.eb := by
      rw [fastMax_eq_max]
      exact max_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
                   (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hs := sumBits_le_two_pow (fastMax s.eb t.eb) (Nat.add s.tiers t.tiers)
    unfold sumBits at hs
    simp only [nat_add_eq] at hs ⊢; omega
  · dsimp only [tAddCap, lAddCap, LogSummary.toPolSummary]
    rw [fastMax_eq_max]
    exact max_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
                 (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  · rcases List.mem_append.mp hx with hxP | hxQ
    · exact hP.2 x hxP
    · exact hQ.2 x hxQ

@[reducible] def lMaxCap (s t : LogSummary) : LogSummary :=
  ⟨sumBitsExp (Nat.add (fastMax (fastMax s.eb t.eb) 2) 1) (Nat.add s.tiers t.tiers),
   fastMax s.width t.width, fastMax s.ed t.ed,
   fastMax (fastMax s.count t.count) 256, 3⟩

theorem LogPolLe.of_max {P Q : Pol} {s t : LogSummary}
    (hP : LogPolLe P s) (hQ : LogPolLe Q t) :
    LogPolLe (P.max Q) (lMaxCap s t) := by
  refine ⟨(hP.1.of_max hQ.1).mono ?_ (by simp only [fastMax_eq_max]; exact le_refl _) ?_ (by simp only [fastMax_eq_max]; exact le_refl _) (le_refl _),
    lead_sum (Pol.pair P.tiers Q.tiers) (lead_pair Q.tiers P.tiers hP.2 hQ.2)⟩
  · dsimp only [tMaxCap, lMaxCap, LogSummary.toPolSummary]
    have h1 : Max.max (2 ^ s.eb) (2 ^ t.eb) ≤ 2 ^ fastMax s.eb t.eb := by
      rw [fastMax_eq_max]
      exact max_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
                   (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hmax : Max.max (2 ^ s.eb) (2 ^ t.eb) + 2 ≤ 2 ^ Nat.add (fastMax (fastMax s.eb t.eb) 2) 1 :=
      le_trans (Nat.add_le_add_right h1 2) (two_pow_add_two_le_fast _)
    have hs := sumBits_le_two_pow (Nat.add (fastMax (fastMax s.eb t.eb) 2) 1) (Nat.add s.tiers t.tiers)
    have hadd_eq : Nat.add s.tiers t.tiers = s.tiers + t.tiers := rfl
    unfold sumBits at hs ⊢
    rw [hadd_eq] at hs
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right hmax _) _) hs
  · dsimp only [tMaxCap, lMaxCap, LogSummary.toPolSummary]
    rw [fastMax_eq_max]
    exact max_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
                 (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

@[reducible] def lMulCap (s t : LogSummary) : LogSummary :=
  ⟨sumBitsExp (Nat.add (fastMax (Nat.add (fastMax s.eb t.eb) 1) 2) 1) (Nat.mul s.tiers t.tiers),
   fastMax s.width t.width, Nat.add (fastMax s.ed t.ed) 1,
   fastMax (fastMax s.count t.count) 256, 3⟩

theorem LogPolLe.of_mul {P Q : Pol} {s t : LogSummary}
    (hP : LogPolLe P s) (hQ : LogPolLe Q t) :
    LogPolLe (P.mul Q) (lMulCap s t) := by
  refine ⟨(hP.1.of_mul hQ.1).mono ?_ (by simp only [fastMax_eq_max]; exact le_refl _) ?_ (by simp only [fastMax_eq_max]; exact le_refl _) (le_refl _),
    lead_sum _ fun x hx => ?_⟩
  · dsimp only [tMulCap, lMulCap, LogSummary.toPolSummary]
    have h12 : 2 ^ s.eb + 2 ^ t.eb + 2 ≤ 2 ^ Nat.add (fastMax (Nat.add (fastMax s.eb t.eb) 1) 2) 1 :=
      le_trans (Nat.add_le_add_right (two_pow_add_two_pow_le_fast s.eb t.eb) 2) (two_pow_add_two_le_fast _)
    have hs := sumBits_le_two_pow (Nat.add (fastMax (Nat.add (fastMax s.eb t.eb) 1) 2) 1) (Nat.mul s.tiers t.tiers)
    have hmul_eq : Nat.mul s.tiers t.tiers = s.tiers * t.tiers := rfl
    unfold sumBits at hs ⊢
    rw [hmul_eq] at hs
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right h12 _) _) hs
  · dsimp only [tMulCap, lMulCap, LogSummary.toPolSummary]
    simp only [nat_add_eq, fastMax_eq_max]
    exact two_pow_add_two_pow_le s.ed t.ed
  · rcases List.mem_flatMap.mp hx with ⟨a, _, hx'⟩
    rcases List.mem_map.mp hx' with ⟨b, _, rfl⟩
    exact factor_mul_lead_lt a.factor b.factor

theorem LogPolLe.of_min {P Q : Pol} {s t : LogSummary}
    (hP : LogPolLe P s) (hQ : LogPolLe Q t) :
    LogPolLe (P.min Q) (LogSummary.max s t) := by
  unfold Pol.min; split
  · exact hP.mono (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _)
  · exact hQ.mono (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _)

theorem LogPolLe.of_ite {c : Prop} [Decidable c] {P Q : Pol} {s t : LogSummary}
    (hP : LogPolLe P s) (hQ : LogPolLe Q t) :
    LogPolLe (if c then P else Q) (LogSummary.max s t) := by
  split
  · exact hP.mono (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _)
  · exact hQ.mono (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _)

theorem LogPolLe.of_one {c : Factor} {A : List Monomial} {eb w ed m : ℕ}
    (hlead : c.lead < 2 ^ 16) (hb : c.bits ≤ 2 ^ eb) (hm : A.length ≤ m)
    (hA : ∀ a ∈ A, MonoLe a w (2 ^ ed)) :
    LogPolLe (Pol.one c A) ⟨eb, w, ed, m, 1⟩ := by
  refine ⟨TightPolLe.of_one hb hm hA, fun t ht => ?_⟩
  simp only [Pol.tiers, Pol.one, List.mem_singleton] at ht; subst ht; exact hlead

theorem LogPolLe.of_one_mk0_log {e ee : ℕ} (he : e ≤ 2 ^ ee) :
    LogPolLe (Pol.one ⟨0, e⟩ []) ⟨ee, 0, 0, 0, 1⟩ :=
  LogPolLe.of_one (by change (0 : ℕ) < 2 ^ 16; decide) (by change (0 : ℕ).size + e ≤ 2 ^ ee; simp; exact he)
    (by simp) (fun _ h => by cases h)

theorem LogPolLe.of_one_above_size {n k : ℕ} (hn : n.size ≤ k) :
    LogPolLe (Pol.one (Factor.above (n + 1) 0) []) ⟨(k + 3).size, 0, 0, 0, 1⟩ := by
  refine LogPolLe.of_one (factor_above_lead_lt _ _) ?_ (by simp) (fun _ h => by cases h)
  have h1 := factor_bits_above_le (n + 1) 0
  have h2 : (n + 1).size ≤ k + 1 := by
    refine Nat.size_le.mpr ?_
    have hlt : n < 2 ^ n.size := Nat.lt_size_self n
    have hpow : 2 ^ n.size ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hn
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have h3 := nat_le_two_pow_size (k + 3)
  omega

@[reducible] def lShiftCap (s : LogSummary) : LogSummary :=
  ⟨s.eb, Nat.add s.width 1, s.ed, s.count, s.tiers⟩

theorem LogPolLe.of_shift {P : Pol} {s : LogSummary} (hP : LogPolLe P s) :
    LogPolLe P.shift (lShiftCap s) := by
  refine ⟨hP.1.of_shift, fun t ht => ?_⟩
  change t ∈ P.tiers.map Tier.shift at ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  exact hP.2 x hx

@[reducible] def lPowCap (s : LogSummary) (ek : ℕ) : LogSummary :=
  let eb1 := Nat.add (fastMax s.eb (fastSize (Nat.add (fastSize s.tiers) 8))) 1
  let eb2 := Nat.add (fastMax (Nat.add ek eb1) 2) 1
  ⟨sumBitsExp eb2 s.tiers, s.width, Nat.add ek s.ed, fastMax s.count 256, fastMax s.tiers 3⟩

theorem LogPolLe.of_pow_log {P : Pol} {s : LogSummary} {k ek : ℕ}
    (hP : LogPolLe P s) (hk : k ≤ 2 ^ ek) :
    LogPolLe (P.pow k) (lPowCap s ek) := by
  refine ⟨(hP.1.of_pow k).mono ?_ (le_refl _) ?_ (by simp only [fastMax_eq_max]; exact le_refl _) (by simp only [fastMax_eq_max]; exact le_refl _), ?_⟩
  · dsimp only [tPowCap, lPowCap, LogSummary.toPolSummary, sumBits]
    have hts : s.tiers.size ≤ fastSize s.tiers := size_le_fastSize s.tiers
    have h1 := two_pow_add_nat_le_fast s.eb (Nat.add (fastSize s.tiers) 8)
    have hmul : k * (2 ^ s.eb + s.tiers.size + 8) ≤
        2 ^ Nat.add ek (Nat.add (fastMax s.eb (fastSize (Nat.add (fastSize s.tiers) 8))) 1) := by
      rw [nat_add_eq, pow_add]
      exact Nat.mul_le_mul hk (by simp only [nat_add_eq] at h1 ⊢; omega)
    set eb1 := Nat.add (fastMax s.eb (fastSize (Nat.add (fastSize s.tiers) 8))) 1
    have h2 : 2 ^ Nat.add ek eb1 + 2 ≤ 2 ^ Nat.add (fastMax (Nat.add ek eb1) 2) 1 := by
      simp only [nat_add_eq, fastMax_eq_max]
      have := two_pow_add_nat_le (ek + eb1) 2
      have hsz2 : (2 : ℕ).size = 2 := by decide
      rw [hsz2] at this; omega
    have hs := sumBits_le_two_pow (Nat.add (fastMax (Nat.add ek eb1) 2) 1) s.tiers
    unfold sumBits at hs; omega
  · dsimp only [tPowCap, lPowCap, LogSummary.toPolSummary]
    rw [nat_add_eq, pow_add]; exact Nat.mul_le_mul_right _ hk
  · unfold Pol.pow; split
    · exact hP.2
    · refine lead_sum _ fun t ht => ?_
      rcases List.mem_map.mp ht with ⟨x, _, rfl⟩
      exact factor_pow_lead_lt x.factor k

@[reducible] def lPowerCap (s : LogSummary) (ed₀ : ℕ) : LogSummary :=
  let eb1 := Nat.add (fastMax s.eb (fastSize (Nat.add (fastSize s.tiers) 8))) 1
  let eLogArg := Nat.add (fastMax (Nat.add (fastMax s.eb (fastSize (Nat.add (fastSize s.tiers) 2))) 1)
    (fastMax (Nat.add (fastSize (fastMax s.width 1)) s.ed) 1)) 2
  let ebLog := fastSize (Nat.add eLogArg 6)
  let eTerm1 := Nat.add (fastMax (Nat.add ed₀ eb1) 2) 1
  let eTerm2 := Nat.add (fastMax (Nat.add ed₀ ebLog) 2) 1
  let eSum := Nat.add (fastMax (Nat.add (fastMax eTerm1 eTerm2) 1) 2) 1
  ⟨sumBitsExp eSum s.tiers, s.width, Nat.add (Nat.add ed₀ s.ed) 1,
   fastMax (fastMax s.count (Nat.mul 2 s.width)) 256, fastMax s.tiers 3⟩

private theorem tPowerBits_le_lPowerCap_eb (s : LogSummary) (ed₀ : ℕ) :
    (tPowerCap s.toPolSummary ⟨2 ^ ed₀, 2 ^ ed₀⟩).bits ≤ 2 ^ (lPowerCap s ed₀).eb := by
  dsimp only [tPowerCap, lPowerCap, LogSummary.toPolSummary, sumBits, tPowerBits]
  have hts : s.tiers.size ≤ fastSize s.tiers := size_le_fastSize s.tiers
  have h1 := two_pow_add_nat_le_fast s.eb (Nat.add (fastSize s.tiers) 8)
  set eb1 := Nat.add (fastMax s.eb (fastSize (Nat.add (fastSize s.tiers) 8))) 1
  have hmul1 : 2 ^ ed₀ * (2 ^ s.eb + s.tiers.size + 2 + 6) ≤ 2 ^ Nat.add ed₀ eb1 := by
    rw [nat_add_eq, pow_add]; exact Nat.mul_le_mul_left _ (by simp only [nat_add_eq] at h1 ⊢; omega)
  have ht1 : 2 ^ ed₀ * (2 ^ s.eb + s.tiers.size + 2 + 6) + 2 ≤
      2 ^ Nat.add (fastMax (Nat.add ed₀ eb1) 2) 1 :=
    le_trans (Nat.add_le_add_right hmul1 2) (two_pow_add_two_le_fast _)
  have hb1 : 2 ^ s.eb + s.tiers.size + 2 ≤ 2 ^ Nat.add (fastMax s.eb (fastSize (Nat.add (fastSize s.tiers) 2))) 1 := by
    have := two_pow_add_nat_le_fast s.eb (Nat.add (fastSize s.tiers) 2)
    simp only [nat_add_eq] at this ⊢; omega
  have hwd : Max.max (Max.max s.width 1 * 2 ^ s.ed) 1 ≤
      2 ^ fastMax (Nat.add (fastSize (fastMax s.width 1)) s.ed) 1 := by
    rw [fastMax_eq_max]
    refine max_le ?_ Nat.one_le_two_pow
    have hw : Max.max s.width 1 = fastMax s.width 1 := (fastMax_eq_max s.width 1).symm
    rw [hw]
    exact le_trans (nat_mul_two_pow_le_fast _ _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hsum_arg : (2 ^ s.eb + s.tiers.size + 2 + Max.max (Max.max s.width 1 * 2 ^ s.ed) 1).size ≤
      Nat.add (fastMax (Nat.add (fastMax s.eb (fastSize (Nat.add (fastSize s.tiers) 2))) 1)
        (fastMax (Nat.add (fastSize (fastMax s.width 1)) s.ed) 1)) 2 := by
    set a := Nat.add (fastMax s.eb (fastSize (Nat.add (fastSize s.tiers) 2))) 1
    set b := fastMax (Nat.add (fastSize (fastMax s.width 1)) s.ed) 1
    have ha := two_pow_add_two_pow_le a b
    rw [nat_add_eq, fastMax_eq_max]
    exact le_trans (Nat.size_le_size (by omega)) (size_two_pow_le _)
  set eLogArg := Nat.add (fastMax (Nat.add (fastMax s.eb (fastSize (Nat.add (fastSize s.tiers) 2))) 1)
    (fastMax (Nat.add (fastSize (fastMax s.width 1)) s.ed) 1)) 2
  have hmul2 : 2 ^ ed₀ * ((2 ^ s.eb + s.tiers.size + 2 + Max.max (Max.max s.width 1 * 2 ^ s.ed) 1).size + 6) ≤
      2 ^ Nat.add ed₀ (fastSize (Nat.add eLogArg 6)) := by
    rw [nat_add_eq, pow_add]
    exact Nat.mul_le_mul_left _ (le_trans (Nat.add_le_add_right hsum_arg 6) (nat_le_two_pow_fastSize _))
  have ht2 : 2 ^ ed₀ * ((2 ^ s.eb + s.tiers.size + 2 + Max.max (Max.max s.width 1 * 2 ^ s.ed) 1).size + 6) + 2 ≤
      2 ^ Nat.add (fastMax (Nat.add ed₀ (fastSize (Nat.add eLogArg 6))) 2) 1 :=
    le_trans (Nat.add_le_add_right hmul2 2) (two_pow_add_two_le_fast _)
  set eTerm1 := Nat.add (fastMax (Nat.add ed₀ eb1) 2) 1
  set eTerm2 := Nat.add (fastMax (Nat.add ed₀ (fastSize (Nat.add eLogArg 6))) 2) 1
  have h122 : 2 ^ eTerm1 + 2 ^ eTerm2 + 2 ≤ 2 ^ Nat.add (fastMax (Nat.add (fastMax eTerm1 eTerm2) 1) 2) 1 :=
    le_trans (Nat.add_le_add_right (two_pow_add_two_pow_le_fast eTerm1 eTerm2) 2) (two_pow_add_two_le_fast _)
  have hs := sumBits_le_two_pow (Nat.add (fastMax (Nat.add (fastMax eTerm1 eTerm2) 1) 2) 1) s.tiers
  unfold sumBits at hs
  omega

theorem LogPolLe.of_power_log {P : Pol} {s : LogSummary} {e : Power} {ed₀ : ℕ}
    (hP : LogPolLe P s) (he : e.deg ≤ 2 ^ ed₀) :
    LogPolLe (P.power e) (lPowerCap s ed₀) := by
  refine ⟨(hP.1.of_power_le he).mono (tPowerBits_le_lPowerCap_eb s ed₀) (le_refl _) ?_ (by simp only [nat_mul_eq, fastMax_eq_max]; exact le_refl _) (by simp only [fastMax_eq_max]; exact le_refl _), ?_⟩
  · dsimp only [tPowerCap, lPowerCap, LogSummary.toPolSummary]
    have hmul : 2 ^ ed₀ * 2 ^ s.ed = 2 ^ (ed₀ + s.ed) := (pow_add 2 ed₀ s.ed).symm
    have h2 : 2 ^ ed₀ ≤ 2 ^ (ed₀ + s.ed) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    change 2 ^ ed₀ * 2 ^ s.ed + 2 ^ ed₀ ≤ 2 ^ (ed₀ + s.ed + 1)
    rw [hmul, pow_succ]; omega
  · unfold Pol.power; split
    · unfold Pol.pow; split
      · exact hP.2
      · refine lead_sum _ fun t ht => ?_
        rcases List.mem_map.mp ht with ⟨x, _, rfl⟩
        exact factor_pow_lead_lt x.factor e.lin
    · refine lead_sum _ fun t ht => ?_
      rcases List.mem_map.mp ht with ⟨x, _, rfl⟩
      exact factor_mul_lead_lt _ _

@[reducible] def lLgCap (s : LogSummary) : LogSummary := lPowerCap s 0

theorem LogPolLe.of_lg {P : Pol} {s : LogSummary} (hP : LogPolLe P s) :
    LogPolLe P.lg (lLgCap s) :=
  hP.of_power_log (by decide)

@[reducible] def lSideCap (s : LogSummary) : LogSummary :=
  ⟨Nat.add (fastMax (Nat.add (fastMax s.eb s.ed) 1) 2) 1, s.width, s.ed, 256, s.tiers⟩

theorem LogPolLe.of_side_low {P : Pol} {s : LogSummary} (hP : LogPolLe P s) :
    LogPolLe (P.side Tier.low) (lSideCap s) := by
  refine ⟨hP.1.of_side_low.mono ?_ (le_refl _) (le_refl _) (le_refl _) (le_refl _), fun t ht => ?_⟩
  · dsimp only [tSideCap, lSideCap, LogSummary.toPolSummary]
    exact le_trans (Nat.add_le_add_right (two_pow_add_two_pow_le_fast s.eb s.ed) 2) (two_pow_add_two_le_fast _)
  · change t ∈ P.tiers.map (Tier.side Tier.low) at ht
    rcases List.mem_map.mp ht with ⟨x, _, rfl⟩
    exact factor_mul_lead_lt x.factor _

theorem LogPolLe.of_side_high {P : Pol} {s : LogSummary} (hP : LogPolLe P s) :
    LogPolLe (P.side Tier.high) (lSideCap s) := by
  refine ⟨hP.1.of_side_high.mono ?_ (le_refl _) (le_refl _) (le_refl _) (le_refl _), fun t ht => ?_⟩
  · dsimp only [tSideCap, lSideCap, LogSummary.toPolSummary]
    exact le_trans (Nat.add_le_add_right (two_pow_add_two_pow_le_fast s.eb s.ed) 2) (two_pow_add_two_le_fast _)
  · change t ∈ P.tiers.map (Tier.side Tier.high) at ht
    rcases List.mem_map.mp ht with ⟨x, _, rfl⟩
    exact factor_mul_lead_lt x.factor _

@[reducible] def lSumHeadCap (s : LogSummary) : LogSummary :=
  ⟨Nat.add (fastMax (Nat.add (fastMax s.eb s.ed) 1) (fastSize (Nat.add (fastSize (Nat.add s.count 1)) 3))) 1,
   fastMax s.width 2, s.ed, 256, s.tiers⟩

theorem LogPolLe.of_sumHead {P : Pol} {s : LogSummary} (hP : LogPolLe P s) :
    LogPolLe P.sumHead (lSumHeadCap s) := by
  refine ⟨hP.1.of_sumHead.mono ?_ (by simp only [fastMax_eq_max]; exact le_refl _) ?_ (le_refl _) (le_refl _), fun t ht => ?_⟩
  · dsimp only [tSumHeadCap, lSumHeadCap, LogSummary.toPolSummary]
    have h1 := two_pow_add_two_pow_le_fast s.eb s.ed
    have hcs : (s.count + 1).size ≤ fastSize (Nat.add s.count 1) := size_le_fastSize _
    have h2 := two_pow_add_nat_le_fast (Nat.add (fastMax s.eb s.ed) 1) (Nat.add (fastSize (Nat.add s.count 1)) 3)
    have hsum : 2 ^ s.eb + 2 ^ s.ed + ((s.count + 1).size + 3) ≤
        2 ^ Nat.add (fastMax s.eb s.ed) 1 + Nat.add (fastSize (Nat.add s.count 1)) 3 :=
      Nat.add_le_add h1 (Nat.add_le_add_right hcs 3)
    exact le_trans (by omega) (le_trans hsum h2)
  · dsimp only [tSumHeadCap, lSumHeadCap, LogSummary.toPolSummary]
    exact max_le (le_refl _) Nat.one_le_two_pow
  · change t ∈ P.tiers.map Tier.sumHead at ht
    rcases List.mem_map.mp ht with ⟨x, _, rfl⟩
    exact factor_mul_lead_lt x.factor _

@[reducible] def lSubstCap (s sσ : LogSummary) : LogSummary :=
  let sp := lPowerCap sσ s.ed
  let n := fastMax sσ.tiers 3
  let step := fastSumBits 2 (Nat.mul n n)
  let eb_sm := Nat.add (fastSize s.width) (Nat.add (fastMax sp.eb (fastSize step)) 1)
  let ed_sm := Nat.add (fastSize s.width) sp.ed
  let n_lg := fastMax n 3
  let nn := Nat.add n_lg n_lg
  let lg_step := Nat.add 2 (Nat.add (Nat.mul 15 (Nat.mul nn nn)) (Nat.mul 3 nn))
  let eb_lg := Nat.add (fastMax eb_sm (fastSize (Nat.mul s.count lg_step))) 1
  let eb_st := sumBitsExp (Nat.add (fastMax (Nat.add (fastMax s.eb eb_lg) 1) 2) 1) (Nat.mul 1 n_lg)
  ⟨sumBitsExp eb_st (Nat.mul s.tiers 3), sp.width, ed_sm, fastMax sp.count 256, 3⟩

/-- Bounded log-scale substitution invariant. -/
abbrev LogSubstLe (σ : ℕ → Pol × Pol) (w : ℕ) (sσ : LogSummary) : Prop :=
  ∀ j < w, LogPolLe (σ j).1 sσ ∧ LogPolLe (σ j).2 sσ

theorem LogPolLe.of_subst {P : Pol} {σ : ℕ → Pol × Pol} {s sσ : LogSummary}
    (hP : LogPolLe P s) (hσ : LogSubstLe σ s.width sσ) :
    LogPolLe (P.subst σ) (lSubstCap s sσ) := by
  have hσT : SubstLe σ s.width sσ.toPolSummary := fun j hj => ⟨(hσ j hj).1.1, (hσ j hj).2.1⟩
  have hsub := hP.1.of_subst hσT
  refine ⟨?_, ?_⟩
  · have hpow_bits : (tPowerCap sσ.toPolSummary ⟨2 ^ s.ed, 2 ^ s.ed⟩).bits ≤ 2 ^ (lPowerCap sσ s.ed).eb :=
      tPowerBits_le_lPowerCap_eb sσ s.ed
    have hpow_deg : (tPowerCap sσ.toPolSummary ⟨2 ^ s.ed, 2 ^ s.ed⟩).maxDeg ≤ 2 ^ (lPowerCap sσ s.ed).ed := by
      dsimp only [tPowerCap, lPowerCap, LogSummary.toPolSummary]
      have hmul : 2 ^ s.ed * 2 ^ sσ.ed = 2 ^ (s.ed + sσ.ed) := (pow_add 2 s.ed sσ.ed).symm
      have h2 : 2 ^ s.ed ≤ 2 ^ (s.ed + sσ.ed) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
      change 2 ^ s.ed * 2 ^ sσ.ed + 2 ^ s.ed ≤ 2 ^ (s.ed + sσ.ed + 1)
      rw [hmul, pow_succ]; omega
    refine hsub.mono ?_ (by dsimp only [tSubstCap, tMulCap, tLargestCap, tSubstMonCap, tPowerCap, lSubstCap, lPowerCap, LogSummary.toPolSummary]; omega) ?_ ?_ (le_refl _)
    · dsimp only [tSubstCap, tMulCap, tLargestCap, tSubstMonCap, lSubstCap, LogSummary.toPolSummary]
      set sp_eb := (lPowerCap sσ s.ed).eb
      set n := fastMax sσ.tiers 3
      have hn_eq : n = Max.max sσ.tiers 3 := fastMax_eq_max _ _
      set step := fastSumBits 2 (Nat.mul n n)
      have hstep_eq : step = sumBits 2 (Max.max sσ.tiers 3 * Max.max sσ.tiers 3) := by
        show fastSumBits 2 (n * n) = _; rw [fastSumBits_eq, hn_eq]
      have hsm_b : s.width * ((tPowerCap sσ.toPolSummary ⟨2 ^ s.ed, 2 ^ s.ed⟩).bits + step) ≤
          2 ^ Nat.add (fastSize s.width) (Nat.add (fastMax sp_eb (fastSize step)) 1) := by
        have h1 : (tPowerCap sσ.toPolSummary ⟨2 ^ s.ed, 2 ^ s.ed⟩).bits + step ≤
            2 ^ Nat.add (fastMax sp_eb (fastSize step)) 1 :=
          le_trans (Nat.add_le_add_right hpow_bits step) (two_pow_add_nat_le_fast sp_eb step)
        exact le_trans (Nat.mul_le_mul_left s.width h1) (nat_mul_two_pow_le_fast s.width _)
      set eb_sm := Nat.add (fastSize s.width) (Nat.add (fastMax sp_eb (fastSize step)) 1)
      set n_lg := fastMax n 3
      have hn_lg_eq : n_lg = Max.max (Max.max sσ.tiers 3) 3 := by
        show fastMax n 3 = _; rw [fastMax_eq_max, hn_eq]
      set nn := Nat.add n_lg n_lg
      set lg_step := Nat.add 2 (Nat.add (Nat.mul 15 (Nat.mul nn nn)) (Nat.mul 3 nn))
      have hlg_b : s.width * ((tPowerCap sσ.toPolSummary ⟨2 ^ s.ed, 2 ^ s.ed⟩).bits + step) + s.count * lg_step ≤
          2 ^ Nat.add (fastMax eb_sm (fastSize (Nat.mul s.count lg_step))) 1 :=
        le_trans (Nat.add_le_add_right hsm_b _) (two_pow_add_nat_le_fast eb_sm _)
      set eb_lg := Nat.add (fastMax eb_sm (fastSize (Nat.mul s.count lg_step))) 1
      have hst_b : sumBits (2 ^ s.eb + (s.width * ((tPowerCap sσ.toPolSummary ⟨2 ^ s.ed, 2 ^ s.ed⟩).bits + step) +
          s.count * lg_step) + 2) (1 * n_lg) ≤
          2 ^ sumBitsExp (Nat.add (fastMax (Nat.add (fastMax s.eb eb_lg) 1) 2) 1) (Nat.mul 1 n_lg) := by
        have h12 : 2 ^ s.eb + (s.width * ((tPowerCap sσ.toPolSummary ⟨2 ^ s.ed, 2 ^ s.ed⟩).bits + step) +
            s.count * lg_step) + 2 ≤ 2 ^ Nat.add (fastMax (Nat.add (fastMax s.eb eb_lg) 1) 2) 1 :=
          le_trans (Nat.add_le_add_right (le_trans (Nat.add_le_add_left hlg_b _) (two_pow_add_two_pow_le_fast s.eb eb_lg)) 2)
            (two_pow_add_two_le_fast _)
        have hs := sumBits_le_two_pow (Nat.add (fastMax (Nat.add (fastMax s.eb eb_lg) 1) 2) 1) (Nat.mul 1 n_lg)
        change sumBits (2 ^ s.eb + (s.width * ((tPowerCap sσ.toPolSummary ⟨2 ^ s.ed, 2 ^ s.ed⟩).bits + step) +
            s.count * lg_step) + 2) (Nat.mul 1 n_lg) ≤ _
        exact le_trans (by unfold sumBits; exact Nat.add_le_add_right (Nat.add_le_add_right h12 _) _) hs
      set eb_st := sumBitsExp (Nat.add (fastMax (Nat.add (fastMax s.eb eb_lg) 1) 2) 1) (Nat.mul 1 n_lg)
      have hfin := sumBits_le_two_pow eb_st (Nat.mul s.tiers 3)
      unfold sumBits at hst_b hfin ⊢
      dsimp only [tPowerCap, sumBits, LogSummary.toPolSummary] at hst_b ⊢
      have hlg_eq : lg_step = 2 + 15 * ((n_lg + n_lg) * (n_lg + n_lg)) + 3 * (n_lg + n_lg) := by
        show Nat.add 2 (Nat.add (Nat.mul 15 (Nat.mul (Nat.add n_lg n_lg) (Nat.add n_lg n_lg))) (Nat.mul 3 (Nat.add n_lg n_lg))) = _
        simp only [nat_add_eq, nat_mul_eq]; omega
      have hstep_eq' : step = 2 + 15 * (Max.max sσ.tiers 3 * Max.max sσ.tiers 3 * (Max.max sσ.tiers 3 * Max.max sσ.tiers 3)) + 3 * (Max.max sσ.tiers 3 * Max.max sσ.tiers 3) := hstep_eq
      rw [hstep_eq', hlg_eq, hn_lg_eq] at hst_b
      simp only [nat_mul_eq] at hfin ⊢
      omega
    · dsimp only [tSubstCap, tMulCap, tLargestCap, tSubstMonCap, lSubstCap, LogSummary.toPolSummary]
      have h1 : s.width * (tPowerCap sσ.toPolSummary ⟨2 ^ s.ed, 2 ^ s.ed⟩).maxDeg ≤
          s.width * 2 ^ (lPowerCap sσ s.ed).ed := Nat.mul_le_mul_left _ hpow_deg
      dsimp only [tPowerCap, lPowerCap, LogSummary.toPolSummary] at h1
      exact le_trans (by omega) (nat_mul_two_pow_le_fast s.width _)
    · dsimp only [tSubstCap, tMulCap, tLargestCap, tSubstMonCap, tPowerCap, lSubstCap, lPowerCap, LogSummary.toPolSummary]
      simp only [nat_mul_eq, fastMax_eq_max]
      omega
  · unfold Pol.subst; dsimp only
    refine lead_sum _ fun x hx => ?_
    rcases List.mem_flatMap.mp hx with ⟨t, _, hx'⟩
    unfold Pol.mul at hx'
    refine lead_sum _ (fun y hy => ?_) x hx'
    rcases List.mem_flatMap.mp hy with ⟨a, _, hy'⟩
    rcases List.mem_map.mp hy' with ⟨b, _, rfl⟩
    exact factor_mul_lead_lt a.factor b.factor

/-! ## 5. Compositional `LogSubstLe` Lemmas -/

theorem LogSubstLe.zero (σ : ℕ → Pol × Pol) (sσ : LogSummary) : LogSubstLe σ 0 sσ :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem LogSubstLe.of_self (w : ℕ) : LogSubstLe Pol.self w ⟨0, w + 1, 0, 1, 1⟩ := by
  intro j hj
  have hT := SubstLe.of_self w j hj
  refine ⟨⟨hT.1.mono (by simp) (le_refl _) (by simp) (le_refl _) (le_refl _), fun t ht => ?_⟩,
          ⟨hT.2.mono (by simp) (le_refl _) (by simp) (le_refl _) (le_refl _), fun t ht => ?_⟩⟩
  · unfold Pol.self at ht; simp only [Pol.tiers, Pol.one, List.mem_singleton] at ht; subst ht
    exact factor_one_lead_lt
  · unfold Pol.self at ht; simp only [Pol.tiers, Pol.one, List.mem_singleton] at ht; subst ht
    exact factor_one_lead_lt

theorem LogSubstLe.of_const {P Q : Pol} {sP sQ : LogSummary} (w : ℕ)
    (hP : LogPolLe P sP) (hQ : LogPolLe Q sQ) :
    LogSubstLe (fun _ => (P, Q)) w (LogSummary.max sP sQ) := fun _ _ =>
  ⟨hP.mono (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _),
   hQ.mono (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _) (le_fastMax_right _ _)⟩

theorem LogSubstLe.of_shift {σ : ℕ → Pol × Pol} {w : ℕ} {sσ : LogSummary}
    (h : LogSubstLe σ w sσ) :
    LogSubstLe (fun j => ((σ j).1.shift, (σ j).2.shift)) w (lShiftCap sσ) := fun j hj =>
  ⟨(h j hj).1.of_shift, (h j hj).2.of_shift⟩

theorem LogSubstLe.of_recall (n : ℕ) {σ : ℕ → Pol × Pol} {w : ℕ} {sσ : LogSummary}
    (h : LogSubstLe σ w sσ) :
    LogSubstLe (Pol.recall (Pol.table n σ) σ) w sσ := by
  rw [Pol.recall_table]; exact h

theorem LogSubstLe.of_trans {σ τ : ℕ → Pol × Pol} {w : ℕ} {sσ sτ : LogSummary}
    (hσ : LogSubstLe σ w sσ) (hτ : LogSubstLe τ sσ.width sτ) :
    LogSubstLe (fun j => ((σ j).1.subst τ, (σ j).2.subst τ)) w (lSubstCap sσ sτ) := fun j hj =>
  ⟨(hσ j hj).1.of_subst hτ, (hσ j hj).2.of_subst hτ⟩

@[reducible] def lConsCap (sP sσ : LogSummary) : LogSummary :=
  LogSummary.max sP (LogSummary.max sσ (lAddCap sP sσ))

theorem LogSubstLe.of_cons {P : Pol} {σ : ℕ → Pol × Pol} {w : ℕ} {sP sσ : LogSummary}
    (hP : LogPolLe P sP) (hσ : LogSubstLe σ (Max.max w 1) sσ) :
    LogSubstLe (Pol.cons P σ) w (lConsCap sP sσ) := by
  intro j hj
  cases j with
  | zero =>
    change LogPolLe P _ ∧ LogPolLe (P.add (σ 0).2) _
    have hadd := hP.of_add (hσ 0 (by omega)).2
    exact ⟨hP.mono (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _),
      hadd.mono (le_trans (le_fastMax_right _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_right _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_right _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_right _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_right _ _) (le_fastMax_right _ _))⟩
  | succ k =>
    change LogPolLe (σ k).1 _ ∧ LogPolLe (σ k).2 _
    have hk := hσ k (by omega)
    exact ⟨hk.1.mono (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _)),
      hk.2.mono (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _))⟩

theorem LogSubstLe.of_consWith {P : Pol} {S : Thunk Pol} {σ : ℕ → Pol × Pol} {w : ℕ} {sP sS sσ : LogSummary}
    (hP : LogPolLe P sP) (hS : LogPolLe S.get sS) (hσ : LogSubstLe σ w sσ) :
    LogSubstLe (Pol.consWith P S σ) w (LogSummary.max sP (LogSummary.max sS sσ)) := by
  intro j hj
  cases j with
  | zero =>
    change LogPolLe P _ ∧ LogPolLe S.get _
    exact ⟨hP.mono (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _) (le_fastMax_left _ _),
      hS.mono (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _))⟩
  | succ k =>
    change LogPolLe (σ k).1 _ ∧ LogPolLe (σ k).2 _
    have hk := hσ k (by omega)
    exact ⟨hk.1.mono (le_trans (le_fastMax_right _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_right _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_right _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_right _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_right _ _) (le_fastMax_right _ _)),
      hk.2.mono (le_trans (le_fastMax_right _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_right _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_right _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_right _ _) (le_fastMax_right _ _))
        (le_trans (le_fastMax_right _ _) (le_fastMax_right _ _))⟩

/-! ## 6. Log-Scale Readouts (Zero `2^K` Materialization!) -/

theorem LogPolLe.flat_bits_le_pow {P : Pol} {ls : LogSummary} (h : LogPolLe P ls) :
    P.flat.bits ≤ 2 ^ (Max.max ls.eb (3 * ls.tiers).size + 1) :=
  le_trans h.1.flat_bits_le (two_pow_add_nat_le ls.eb (3 * ls.tiers))

theorem LogPolLe.flat_bits_size_le {P : Pol} {ls : LogSummary} (h : LogPolLe P ls) :
    P.flat.bits.size ≤ Max.max ls.eb (3 * ls.tiers).size + 2 :=
  le_trans (Nat.size_le_size h.flat_bits_le_pow) (size_two_pow_le _)

theorem LogPolLe.flat_deg_le_pow {P : Pol} {ls : LogSummary} (h : LogPolLe P ls) :
    P.flat.deg ≤ 2 ^ (ls.width.size + ls.ed) :=
  le_trans h.1.flat_deg_le (nat_mul_two_pow_le ls.width ls.ed)

theorem LogPolLe.flat_deg_size_le {P : Pol} {ls : LogSummary} (h : LogPolLe P ls) :
    P.flat.deg.size ≤ ls.width.size + ls.ed + 1 :=
  le_trans (Nat.size_le_size h.flat_deg_le_pow) (size_two_pow_le _)

theorem LogPolLe.top_headD_deg_le_pow {P : Pol} {ls : LogSummary} (h : LogPolLe P ls) :
    P.top (fun a => (a.headD 0).deg) ≤ 2 ^ ls.ed :=
  h.1.top_headD_deg_le

theorem LogPolLe.top_headD_deg_size_le {P : Pol} {ls : LogSummary} (h : LogPolLe P ls) :
    (P.top (fun a => (a.headD 0).deg)).size ≤ ls.ed + 1 :=
  le_trans (Nat.size_le_size h.top_headD_deg_le_pow) (size_two_pow_le _)

end QL.MLKEMn256
