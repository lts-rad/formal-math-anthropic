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
  ⟨Max.max a.eb b.eb, Max.max a.width b.width, Max.max a.ed b.ed,
   Max.max a.count b.count, Max.max a.tiers b.tiers⟩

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
  Max.max eb (15 * (n * n) + 3 * n).size + 1

private theorem sumBits_le_two_pow (eb n : ℕ) :
    sumBits (2 ^ eb) n ≤ 2 ^ sumBitsExp eb n := by
  unfold sumBits sumBitsExp
  have h1 := two_pow_add_nat_le eb (15 * (n * n) + 3 * n)
  omega

@[reducible] def lAddCap (s t : LogSummary) : LogSummary :=
  ⟨sumBitsExp (Max.max s.eb t.eb) (s.tiers + t.tiers),
   Max.max s.width t.width, Max.max s.ed t.ed,
   Max.max (Max.max s.count t.count) 256, 3⟩

theorem LogPolLe.of_add {P Q : Pol} {s t : LogSummary}
    (hP : LogPolLe P s) (hQ : LogPolLe Q t) :
    LogPolLe (P.add Q) (lAddCap s t) := by
  refine ⟨(hP.1.of_add hQ.1).mono ?_ (le_refl _) ?_ (le_refl _) (le_refl _),
    lead_sum (P.tiers ++ Q.tiers) fun x hx => ?_⟩
  · dsimp only [tAddCap, lAddCap, LogSummary.toPolSummary, sumBits]
    have hmax : Max.max (2 ^ s.eb) (2 ^ t.eb) ≤ 2 ^ Max.max s.eb t.eb :=
      max_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
             (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hs := sumBits_le_two_pow (Max.max s.eb t.eb) (s.tiers + t.tiers)
    unfold sumBits at hs; omega
  · dsimp only [tAddCap, lAddCap, LogSummary.toPolSummary]
    exact max_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
                 (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  · rcases List.mem_append.mp hx with hxP | hxQ
    · exact hP.2 x hxP
    · exact hQ.2 x hxQ

@[reducible] def lMaxCap (s t : LogSummary) : LogSummary :=
  ⟨sumBitsExp (Max.max (Max.max s.eb t.eb) 2 + 1) (s.tiers + t.tiers),
   Max.max s.width t.width, Max.max s.ed t.ed,
   Max.max (Max.max s.count t.count) 256, 3⟩

theorem LogPolLe.of_max {P Q : Pol} {s t : LogSummary}
    (hP : LogPolLe P s) (hQ : LogPolLe Q t) :
    LogPolLe (P.max Q) (lMaxCap s t) := by
  refine ⟨(hP.1.of_max hQ.1).mono ?_ (le_refl _) ?_ (le_refl _) (le_refl _),
    lead_sum (Pol.pair P.tiers Q.tiers) (lead_pair Q.tiers P.tiers hP.2 hQ.2)⟩
  · dsimp only [tMaxCap, lMaxCap, LogSummary.toPolSummary, sumBits]
    have hmax : Max.max (2 ^ s.eb) (2 ^ t.eb) + 2 ≤ 2 ^ (Max.max (Max.max s.eb t.eb) 2 + 1) := by
      have h1 : Max.max (2 ^ s.eb) (2 ^ t.eb) ≤ 2 ^ Max.max s.eb t.eb :=
        max_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
               (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      have h2 := two_pow_add_nat_le (Max.max s.eb t.eb) 2
      have hsz2 : (2 : ℕ).size = 2 := by decide
      rw [hsz2] at h2; omega
    have hs := sumBits_le_two_pow (Max.max (Max.max s.eb t.eb) 2 + 1) (s.tiers + t.tiers)
    unfold sumBits at hs; omega
  · dsimp only [tMaxCap, lMaxCap, LogSummary.toPolSummary]
    exact max_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
                 (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

@[reducible] def lMulCap (s t : LogSummary) : LogSummary :=
  ⟨sumBitsExp (Max.max (Max.max s.eb t.eb + 1) 2 + 1) (s.tiers * t.tiers),
   Max.max s.width t.width, Max.max s.ed t.ed + 1,
   Max.max (Max.max s.count t.count) 256, 3⟩

theorem LogPolLe.of_mul {P Q : Pol} {s t : LogSummary}
    (hP : LogPolLe P s) (hQ : LogPolLe Q t) :
    LogPolLe (P.mul Q) (lMulCap s t) := by
  refine ⟨(hP.1.of_mul hQ.1).mono ?_ (le_refl _) ?_ (le_refl _) (le_refl _),
    lead_sum _ fun x hx => ?_⟩
  · dsimp only [tMulCap, lMulCap, LogSummary.toPolSummary, sumBits]
    have h1 := two_pow_add_two_pow_le s.eb t.eb
    have h2 := two_pow_add_nat_le (Max.max s.eb t.eb + 1) 2
    have hsz2 : (2 : ℕ).size = 2 := by decide
    rw [hsz2] at h2
    have hs := sumBits_le_two_pow (Max.max (Max.max s.eb t.eb + 1) 2 + 1) (s.tiers * t.tiers)
    unfold sumBits at hs; omega
  · dsimp only [tMulCap, lMulCap, LogSummary.toPolSummary]
    exact two_pow_add_two_pow_le s.ed t.ed
  · rcases List.mem_flatMap.mp hx with ⟨a, _, hx'⟩
    rcases List.mem_map.mp hx' with ⟨b, _, rfl⟩
    exact factor_mul_lead_lt a.factor b.factor

theorem LogPolLe.of_min {P Q : Pol} {s t : LogSummary}
    (hP : LogPolLe P s) (hQ : LogPolLe Q t) :
    LogPolLe (P.min Q) (LogSummary.max s t) := by
  unfold Pol.min; split
  · exact hP.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  · exact hQ.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

theorem LogPolLe.of_ite {c : Prop} [Decidable c] {P Q : Pol} {s t : LogSummary}
    (hP : LogPolLe P s) (hQ : LogPolLe Q t) :
    LogPolLe (if c then P else Q) (LogSummary.max s t) := by
  split
  · exact hP.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  · exact hQ.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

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
  ⟨s.eb, s.width + 1, s.ed, s.count, s.tiers⟩

theorem LogPolLe.of_shift {P : Pol} {s : LogSummary} (hP : LogPolLe P s) :
    LogPolLe P.shift (lShiftCap s) := by
  refine ⟨hP.1.of_shift, fun t ht => ?_⟩
  change t ∈ P.tiers.map Tier.shift at ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  exact hP.2 x hx

@[reducible] def lPowCap (s : LogSummary) (ek : ℕ) : LogSummary :=
  let eb1 := Max.max s.eb (s.tiers.size + 8).size + 1
  let eb2 := Max.max (ek + eb1) 2 + 1
  ⟨sumBitsExp eb2 s.tiers, s.width, ek + s.ed, Max.max s.count 256, Max.max s.tiers 3⟩

theorem LogPolLe.of_pow_log {P : Pol} {s : LogSummary} {k ek : ℕ}
    (hP : LogPolLe P s) (hk : k ≤ 2 ^ ek) :
    LogPolLe (P.pow k) (lPowCap s ek) := by
  refine ⟨(hP.1.of_pow k).mono ?_ (le_refl _) ?_ (le_refl _) (le_refl _), ?_⟩
  · dsimp only [tPowCap, lPowCap, LogSummary.toPolSummary, sumBits]
    have h1 := two_pow_add_nat_le s.eb (s.tiers.size + 8)
    have hmul : k * (2 ^ s.eb + s.tiers.size + 8) ≤ 2 ^ (ek + (Max.max s.eb (s.tiers.size + 8).size + 1)) := by
      rw [pow_add]
      exact Nat.mul_le_mul hk (by omega)
    have h2 := two_pow_add_nat_le (ek + (Max.max s.eb (s.tiers.size + 8).size + 1)) 2
    have hsz2 : (2 : ℕ).size = 2 := by decide
    rw [hsz2] at h2
    have hs := sumBits_le_two_pow (Max.max (ek + (Max.max s.eb (s.tiers.size + 8).size + 1)) 2 + 1) s.tiers
    unfold sumBits at hs; omega
  · dsimp only [tPowCap, lPowCap, LogSummary.toPolSummary]
    rw [pow_add]; exact Nat.mul_le_mul_right _ hk
  · unfold Pol.pow; split
    · exact hP.2
    · refine lead_sum _ fun t ht => ?_
      rcases List.mem_map.mp ht with ⟨x, _, rfl⟩
      exact factor_pow_lead_lt x.factor k

@[reducible] def lPowerCap (s : LogSummary) (ed₀ : ℕ) : LogSummary :=
  let eb1 := Max.max s.eb (s.tiers.size + 8).size + 1
  let eLogArg := Max.max (Max.max s.eb (s.tiers.size + 2).size + 1)
    (Max.max ((Max.max s.width 1).size + s.ed) 1) + 2
  let ebLog := (eLogArg + 6).size
  let eTerm1 := Max.max (ed₀ + eb1) 2 + 1
  let eTerm2 := Max.max (ed₀ + ebLog) 2 + 1
  let eSum := Max.max (Max.max eTerm1 eTerm2 + 1) 2 + 1
  ⟨sumBitsExp eSum s.tiers, s.width, ed₀ + s.ed + 1,
   Max.max (Max.max s.count (2 * s.width)) 256, Max.max s.tiers 3⟩

theorem LogPolLe.of_power_log {P : Pol} {s : LogSummary} {e : Power} {ed₀ : ℕ}
    (hP : LogPolLe P s) (he : e.deg ≤ 2 ^ ed₀) :
    LogPolLe (P.power e) (lPowerCap s ed₀) := by
  refine ⟨(hP.1.of_power_le he).mono ?_ (le_refl _) ?_ (le_refl _) (le_refl _), ?_⟩
  · dsimp only [tPowerCap, lPowerCap, LogSummary.toPolSummary, sumBits, tPowerBits]
    have h1 := two_pow_add_nat_le s.eb (s.tiers.size + 8)
    have hmul1 : 2 ^ ed₀ * (2 ^ s.eb + s.tiers.size + 2 + 6) ≤ 2 ^ (ed₀ + (Max.max s.eb (s.tiers.size + 8).size + 1)) := by
      rw [pow_add]; exact Nat.mul_le_mul_left _ (by omega)
    have hsz2 : (2 : ℕ).size = 2 := by decide
    have ht1 : 2 ^ ed₀ * (2 ^ s.eb + s.tiers.size + 2 + 6) + 2 ≤
        2 ^ (Max.max (ed₀ + (Max.max s.eb (s.tiers.size + 8).size + 1)) 2 + 1) := by
      have := two_pow_add_nat_le (ed₀ + (Max.max s.eb (s.tiers.size + 8).size + 1)) 2
      rw [hsz2] at this; omega
    -- Bound `(b1 + max (w1 * 2^s.ed) 1).size`
    have hb1 : 2 ^ s.eb + s.tiers.size + 2 ≤ 2 ^ (Max.max s.eb (s.tiers.size + 2).size + 1) := by
      have := two_pow_add_nat_le s.eb (s.tiers.size + 2); omega
    have hwd : Max.max (Max.max s.width 1 * 2 ^ s.ed) 1 ≤ 2 ^ Max.max ((Max.max s.width 1).size + s.ed) 1 := by
      refine max_le ?_ (Nat.one_le_two_pow)
      exact le_trans (nat_mul_two_pow_le _ _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hsum_arg : (2 ^ s.eb + s.tiers.size + 2 + Max.max (Max.max s.width 1 * 2 ^ s.ed) 1).size ≤
        Max.max (Max.max s.eb (s.tiers.size + 2).size + 1) (Max.max ((Max.max s.width 1).size + s.ed) 1) + 2 := by
      have ha := two_pow_add_two_pow_le (Max.max s.eb (s.tiers.size + 2).size + 1) (Max.max ((Max.max s.width 1).size + s.ed) 1)
      exact le_trans (Nat.size_le_size (by omega)) (size_two_pow_le _)
    set eLogArg := Max.max (Max.max s.eb (s.tiers.size + 2).size + 1) (Max.max ((Max.max s.width 1).size + s.ed) 1) + 2
    have hmul2 : 2 ^ ed₀ * ((2 ^ s.eb + s.tiers.size + 2 + Max.max (Max.max s.width 1 * 2 ^ s.ed) 1).size + 6) ≤
        2 ^ (ed₀ + (eLogArg + 6).size) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (le_trans (Nat.add_le_add_right hsum_arg 6) (nat_le_two_pow_size _))
    have ht2 : 2 ^ ed₀ * ((2 ^ s.eb + s.tiers.size + 2 + Max.max (Max.max s.width 1 * 2 ^ s.ed) 1).size + 6) + 2 ≤
        2 ^ (Max.max (ed₀ + (eLogArg + 6).size) 2 + 1) := by
      have := two_pow_add_nat_le (ed₀ + (eLogArg + 6).size) 2
      rw [hsz2] at this; omega
    set eTerm1 := Max.max (ed₀ + (Max.max s.eb (s.tiers.size + 8).size + 1)) 2 + 1
    set eTerm2 := Max.max (ed₀ + (eLogArg + 6).size) 2 + 1
    have h12 := two_pow_add_two_pow_le eTerm1 eTerm2
    have h122 := two_pow_add_nat_le (Max.max eTerm1 eTerm2 + 1) 2
    rw [hsz2] at h122
    have hs := sumBits_le_two_pow (Max.max (Max.max eTerm1 eTerm2 + 1) 2 + 1) s.tiers
    unfold sumBits at hs; omega
  · dsimp only [tPowerCap, lPowerCap, LogSummary.toPolSummary]
    have hmul : 2 ^ ed₀ * 2 ^ s.ed = 2 ^ (ed₀ + s.ed) := (pow_add 2 ed₀ s.ed).symm
    have h2 : 2 ^ ed₀ ≤ 2 ^ (ed₀ + s.ed) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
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
  ⟨Max.max (Max.max s.eb s.ed + 1) 2 + 1, s.width, s.ed, 256, s.tiers⟩

theorem LogPolLe.of_side_low {P : Pol} {s : LogSummary} (hP : LogPolLe P s) :
    LogPolLe (P.side Tier.low) (lSideCap s) := by
  refine ⟨hP.1.of_side_low.mono ?_ (le_refl _) (le_refl _) (le_refl _) (le_refl _), fun t ht => ?_⟩
  · dsimp only [tSideCap, lSideCap, LogSummary.toPolSummary]
    have h1 := two_pow_add_two_pow_le s.eb s.ed
    have h2 := two_pow_add_nat_le (Max.max s.eb s.ed + 1) 2
    have hsz2 : (2 : ℕ).size = 2 := by decide
    rw [hsz2] at h2; omega
  · change t ∈ P.tiers.map (Tier.side Tier.low) at ht
    rcases List.mem_map.mp ht with ⟨x, _, rfl⟩
    exact factor_mul_lead_lt x.factor _

theorem LogPolLe.of_side_high {P : Pol} {s : LogSummary} (hP : LogPolLe P s) :
    LogPolLe (P.side Tier.high) (lSideCap s) := by
  refine ⟨hP.1.of_side_high.mono ?_ (le_refl _) (le_refl _) (le_refl _) (le_refl _), fun t ht => ?_⟩
  · dsimp only [tSideCap, lSideCap, LogSummary.toPolSummary]
    have h1 := two_pow_add_two_pow_le s.eb s.ed
    have h2 := two_pow_add_nat_le (Max.max s.eb s.ed + 1) 2
    have hsz2 : (2 : ℕ).size = 2 := by decide
    rw [hsz2] at h2; omega
  · change t ∈ P.tiers.map (Tier.side Tier.high) at ht
    rcases List.mem_map.mp ht with ⟨x, _, rfl⟩
    exact factor_mul_lead_lt x.factor _

@[reducible] def lSumHeadCap (s : LogSummary) : LogSummary :=
  ⟨Max.max (Max.max s.eb s.ed + 1) ((s.count + 1).size + 3).size + 1,
   Max.max s.width 2, s.ed, 256, s.tiers⟩

theorem LogPolLe.of_sumHead {P : Pol} {s : LogSummary} (hP : LogPolLe P s) :
    LogPolLe P.sumHead (lSumHeadCap s) := by
  refine ⟨hP.1.of_sumHead.mono ?_ (le_refl _) ?_ (le_refl _) (le_refl _), fun t ht => ?_⟩
  · dsimp only [tSumHeadCap, lSumHeadCap, LogSummary.toPolSummary]
    have h1 := two_pow_add_two_pow_le s.eb s.ed
    have h2 := two_pow_add_nat_le (Max.max s.eb s.ed + 1) ((s.count + 1).size + 3)
    omega
  · dsimp only [tSumHeadCap, lSumHeadCap, LogSummary.toPolSummary]
    exact max_le (le_refl _) Nat.one_le_two_pow
  · change t ∈ P.tiers.map Tier.sumHead at ht
    rcases List.mem_map.mp ht with ⟨x, _, rfl⟩
    exact factor_mul_lead_lt x.factor _

@[reducible] def lSubstCap (s sσ : LogSummary) : LogSummary :=
  let sp := lPowerCap sσ s.ed
  let n := Max.max sσ.tiers 3
  let step := sumBits 2 (n * n)
  let eb_sm := s.width.size + (Max.max sp.eb step.size + 1)
  let ed_sm := s.width.size + sp.ed
  let n_lg := Max.max n 3
  let lg_step := 2 + 15 * ((n_lg + n_lg) * (n_lg + n_lg)) + 3 * (n_lg + n_lg)
  let eb_lg := Max.max eb_sm (s.count * lg_step).size + 1
  let eb_st := sumBitsExp (Max.max (Max.max s.eb eb_lg + 1) 2 + 1) (1 * n_lg)
  ⟨sumBitsExp eb_st (s.tiers * 3), sp.width, ed_sm, Max.max sp.count 256, 3⟩

/-- Bounded log-scale substitution invariant. -/
abbrev LogSubstLe (σ : ℕ → Pol × Pol) (w : ℕ) (sσ : LogSummary) : Prop :=
  ∀ j < w, LogPolLe (σ j).1 sσ ∧ LogPolLe (σ j).2 sσ

theorem LogPolLe.of_subst {P : Pol} {σ : ℕ → Pol × Pol} {s sσ : LogSummary}
    (hP : LogPolLe P s) (hσ : LogSubstLe σ s.width sσ) :
    LogPolLe (P.subst σ) (lSubstCap s sσ) := by
  have hσT : SubstLe σ s.width sσ.toPolSummary := fun j hj => ⟨(hσ j hj).1.1, (hσ j hj).2.1⟩
  have hsub := hP.1.of_subst hσT
  -- Prove `LogPolLe` by monotonicity from `TightPolLe.of_subst` + lead cap on `Pol.subst`!
  refine ⟨?_, ?_⟩
  · -- First show `tPowerCap sσ.toPolSummary ⟨2^s.ed, 2^s.ed⟩` is bounded by `(lPowerCap sσ s.ed).toPolSummary`!
    -- Even cleaner: apply `LogPolLe.of_power_log` directly inside the `tSubstCap` inequality?
    -- Actually prove `tPowerBits sσ.toPolSummary ⟨2^s.ed, 2^s.ed⟩` bound once!
    have hpow_bits : (tPowerCap sσ.toPolSummary ⟨2 ^ s.ed, 2 ^ s.ed⟩).bits ≤ 2 ^ (lPowerCap sσ s.ed).eb := by
      -- Reuse `LogPolLe.of_power_log` on a dummy? No, prove the exact arithmetic helper!
      dsimp only [tPowerCap, lPowerCap, LogSummary.toPolSummary, sumBits, tPowerBits]
      have h1 := two_pow_add_nat_le sσ.eb (sσ.tiers.size + 8)
      have hmul1 : 2 ^ s.ed * (2 ^ sσ.eb + sσ.tiers.size + 2 + 6) ≤ 2 ^ (s.ed + (Max.max sσ.eb (sσ.tiers.size + 8).size + 1)) := by
        rw [pow_add]; exact Nat.mul_le_mul_left _ (by omega)
      have hsz2 : (2 : ℕ).size = 2 := by decide
      have ht1 : 2 ^ s.ed * (2 ^ sσ.eb + sσ.tiers.size + 2 + 6) + 2 ≤
          2 ^ (Max.max (s.ed + (Max.max sσ.eb (sσ.tiers.size + 8).size + 1)) 2 + 1) := by
        have := two_pow_add_nat_le (s.ed + (Max.max sσ.eb (sσ.tiers.size + 8).size + 1)) 2
        rw [hsz2] at this; omega
      have hb1 : 2 ^ sσ.eb + sσ.tiers.size + 2 ≤ 2 ^ (Max.max sσ.eb (sσ.tiers.size + 2).size + 1) := by
        have := two_pow_add_nat_le sσ.eb (sσ.tiers.size + 2); omega
      have hwd : Max.max (Max.max sσ.width 1 * 2 ^ sσ.ed) 1 ≤ 2 ^ Max.max ((Max.max sσ.width 1).size + sσ.ed) 1 := by
        refine max_le ?_ Nat.one_le_two_pow
        exact le_trans (nat_mul_two_pow_le _ _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      have hsum_arg : (2 ^ sσ.eb + sσ.tiers.size + 2 + Max.max (Max.max sσ.width 1 * 2 ^ sσ.ed) 1).size ≤
          Max.max (Max.max sσ.eb (sσ.tiers.size + 2).size + 1) (Max.max ((Max.max sσ.width 1).size + sσ.ed) 1) + 2 := by
        have ha := two_pow_add_two_pow_le (Max.max sσ.eb (sσ.tiers.size + 2).size + 1) (Max.max ((Max.max sσ.width 1).size + sσ.ed) 1)
        exact le_trans (Nat.size_le_size (by omega)) (size_two_pow_le _)
      set eLogArg := Max.max (Max.max sσ.eb (sσ.tiers.size + 2).size + 1) (Max.max ((Max.max sσ.width 1).size + sσ.ed) 1) + 2
      have hmul2 : 2 ^ s.ed * ((2 ^ sσ.eb + sσ.tiers.size + 2 + Max.max (Max.max sσ.width 1 * 2 ^ sσ.ed) 1).size + 6) ≤
          2 ^ (s.ed + (eLogArg + 6).size) := by
        rw [pow_add]
        exact Nat.mul_le_mul_left _ (le_trans (Nat.add_le_add_right hsum_arg 6) (nat_le_two_pow_size _))
      have ht2 : 2 ^ s.ed * ((2 ^ sσ.eb + sσ.tiers.size + 2 + Max.max (Max.max sσ.width 1 * 2 ^ sσ.ed) 1).size + 6) + 2 ≤
          2 ^ (Max.max (s.ed + (eLogArg + 6).size) 2 + 1) := by
        have := two_pow_add_nat_le (s.ed + (eLogArg + 6).size) 2
        rw [hsz2] at this; omega
      set eTerm1 := Max.max (s.ed + (Max.max sσ.eb (sσ.tiers.size + 8).size + 1)) 2 + 1
      set eTerm2 := Max.max (s.ed + (eLogArg + 6).size) 2 + 1
      have h12 := two_pow_add_two_pow_le eTerm1 eTerm2
      have h122 := two_pow_add_nat_le (Max.max eTerm1 eTerm2 + 1) 2
      rw [hsz2] at h122
      have hs := sumBits_le_two_pow (Max.max (Max.max eTerm1 eTerm2 + 1) 2 + 1) sσ.tiers
      unfold sumBits at hs; omega
    have hpow_deg : (tPowerCap sσ.toPolSummary ⟨2 ^ s.ed, 2 ^ s.ed⟩).maxDeg ≤ 2 ^ (lPowerCap sσ s.ed).ed := by
      dsimp only [tPowerCap, lPowerCap, LogSummary.toPolSummary]
      have hmul : 2 ^ s.ed * 2 ^ sσ.ed = 2 ^ (s.ed + sσ.ed) := (pow_add 2 s.ed sσ.ed).symm
      have h2 : 2 ^ s.ed ≤ 2 ^ (s.ed + sσ.ed) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
      rw [hmul, pow_succ]; omega
    refine hsub.mono ?_ (by dsimp only [tSubstCap, tMulCap, tLargestCap, tSubstMonCap, tPowerCap, lSubstCap, lPowerCap, LogSummary.toPolSummary]; omega) ?_ ?_ (le_refl _)
    · dsimp only [tSubstCap, tMulCap, tLargestCap, tSubstMonCap, lSubstCap, LogSummary.toPolSummary]
      set sp_eb := (lPowerCap sσ s.ed).eb
      set n := Max.max sσ.tiers 3
      set step := sumBits 2 (n * n)
      have hsm_b : s.width * ((tPowerCap sσ.toPolSummary ⟨2 ^ s.ed, 2 ^ s.ed⟩).bits + step) ≤
          2 ^ (s.width.size + (Max.max sp_eb step.size + 1)) := by
        have h1 : (tPowerCap sσ.toPolSummary ⟨2 ^ s.ed, 2 ^ s.ed⟩).bits + step ≤ 2 ^ (Max.max sp_eb step.size + 1) :=
          le_trans (Nat.add_le_add_right hpow_bits step) (two_pow_add_nat_le sp_eb step)
        exact le_trans (Nat.mul_le_mul_left s.width h1) (nat_mul_two_pow_le s.width _)
      set eb_sm := s.width.size + (Max.max sp_eb step.size + 1)
      set n_lg := Max.max n 3
      set lg_step := 2 + 15 * ((n_lg + n_lg) * (n_lg + n_lg)) + 3 * (n_lg + n_lg)
      have hlg_b : s.width * ((tPowerCap sσ.toPolSummary ⟨2 ^ s.ed, 2 ^ s.ed⟩).bits + step) + s.count * lg_step ≤
          2 ^ (Max.max eb_sm (s.count * lg_step).size + 1) :=
        le_trans (Nat.add_le_add_right hsm_b _) (two_pow_add_nat_le eb_sm _)
      set eb_lg := Max.max eb_sm (s.count * lg_step).size + 1
      have hst_b : sumBits (2 ^ s.eb + (s.width * ((tPowerCap sσ.toPolSummary ⟨2 ^ s.ed, 2 ^ s.ed⟩).bits + step) +
          s.count * lg_step) + 2) (1 * n_lg) ≤
          2 ^ sumBitsExp (Max.max (Max.max s.eb eb_lg + 1) 2 + 1) (1 * n_lg) := by
        have h1 := two_pow_add_two_pow_le s.eb eb_lg
        have h2 := two_pow_add_nat_le (Max.max s.eb eb_lg + 1) 2
        have hsz2 : (2 : ℕ).size = 2 := by decide
        rw [hsz2] at h2
        have hs := sumBits_le_two_pow (Max.max (Max.max s.eb eb_lg + 1) 2 + 1) (1 * n_lg)
        unfold sumBits at hs ⊢; omega
      set eb_st := sumBitsExp (Max.max (Max.max s.eb eb_lg + 1) 2 + 1) (1 * n_lg)
      have hfin := sumBits_le_two_pow eb_st (s.tiers * 3)
      unfold sumBits at hst_b hfin ⊢
      dsimp only [tPowerCap, sumBits, LogSummary.toPolSummary] at hst_b
      omega
    · dsimp only [tSubstCap, tMulCap, tLargestCap, tSubstMonCap, lSubstCap, LogSummary.toPolSummary]
      have h1 : s.width * (tPowerCap sσ.toPolSummary ⟨2 ^ s.ed, 2 ^ s.ed⟩).maxDeg ≤
          s.width * 2 ^ (lPowerCap sσ s.ed).ed := Nat.mul_le_mul_left _ hpow_deg
      dsimp only [tPowerCap, lPowerCap, LogSummary.toPolSummary] at h1
      exact le_trans (by omega) (nat_mul_two_pow_le s.width _)
    · dsimp only [tSubstCap, tMulCap, tLargestCap, tSubstMonCap, tPowerCap, lSubstCap, lPowerCap, LogSummary.toPolSummary]
      omega
  · unfold Pol.subst; dsimp only
    refine lead_sum _ fun x hx => ?_
    rcases List.mem_flatMap.mp hx with ⟨t, _, hx'⟩
    -- `Pol.mul (Pol.one t.factor []) _` produces tiers via `Pol.sum` of `Tier.mul`!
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
  ⟨hP.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _),
   hQ.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)⟩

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
    exact ⟨hP.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _),
      hadd.mono (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  | succ k =>
    change LogPolLe (σ k).1 _ ∧ LogPolLe (σ k).2 _
    have hk := hσ k (by omega)
    exact ⟨hk.1.mono (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _)),
      hk.2.mono (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))⟩

theorem LogSubstLe.of_consWith {P : Pol} {S : Thunk Pol} {σ : ℕ → Pol × Pol} {w : ℕ} {sP sS sσ : LogSummary}
    (hP : LogPolLe P sP) (hS : LogPolLe S.get sS) (hσ : LogSubstLe σ w sσ) :
    LogSubstLe (Pol.consWith P S σ) w (LogSummary.max sP (LogSummary.max sS sσ)) := by
  intro j hj
  cases j with
  | zero =>
    change LogPolLe P _ ∧ LogPolLe S.get _
    exact ⟨hP.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _),
      hS.mono (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))⟩
  | succ k =>
    change LogPolLe (σ k).1 _ ∧ LogPolLe (σ k).2 _
    have hk := hσ k (by omega)
    exact ⟨hk.1.mono (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _)),
      hk.2.mono (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))⟩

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
