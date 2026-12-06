/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.MLKEMn256.SmallJ.Pol

/-!
# `Tier.power`, `Pol.power` and `Pol.lg`

`PBd.lg` produces `d.lg = d.power Power.digits` and `PBd.succ_pow` produces `d.pow c`, while
`Pol.substMon` reaches `Pol.power` through `(σ j).1.power a`, so the exponent spine cannot be
bounded without these two operations.

The definition of `Tier.power` unfolds to

    factor := P.factor ^ e.lin * Factor.above (P.bits + max P.deg 1) 0 ^ e.log
    monos  := Monomial.maximal (P.monos.flatMap (Tier.powers e))

and the whole file is the cost of that one line: `Tier.parts` is *linear* in the monomial
(`length_parts_le`, and its members are only the original powers plus `Power.digits` and `0`),
so `Tier.powers` is bounded by `max (w*w) 1` monomials of degree at most `e.lin*d + e.log·(w·max d 1)`,
and `Monomial.maximal = foldr Monomial.put []` is *length-preserving*.  The degree of a tier is
`width · maxDeg` (`mtier_deg_le`), which is what the `Factor.above (bits + max deg 1)` term needs.
-/

namespace QL.MLKEMn256

open QL

/-! ## 1. `Tier.parts` and `Tier.powers` are linear -/

theorem parts_nil : Tier.parts [] = [] := rfl

theorem parts_one (t : Power) : Tier.parts [t] = if t.deg = 0 then [] else [[Power.digits]] := rfl

theorem parts_cons_two (a b : Power) (r : Monomial) :
    Tier.parts (a :: b :: r) =
      (if a.deg = 0 then [] else [[Power.digits, 0]]) ++ List.map (fun x => 0 :: x) (Tier.parts (b :: r)) := rfl

theorem power_digits_deg : Power.digits.deg = 1 := rfl

private theorem power_zero_deg : (0 : Power).deg = 0 := rfl

/-- `Tier.parts` is linear in the monomial. -/
theorem length_parts_le (a : Monomial) : (Tier.parts a).length ≤ a.length := by
  induction a with
  | nil => simp [parts_nil]
  | cons x tl ih =>
    rcases tl with _ | ⟨y, r⟩
    · rw [parts_one]
      split
      · simp
      · simp
    · rw [parts_cons_two, List.length_append]
      have h1 : (if x.deg = 0 then [] else [[Power.digits, 0]]).length ≤ 1 := by
        split <;> simp
      have h2 : (List.map (fun z => 0 :: z) (Tier.parts (y :: r))).length ≤ (y :: r).length :=
        Nat.le_trans ((List.length_map (f := _)).le) ih
      refine le_trans (Nat.add_le_add h1 h2) ?_
      simp only [List.length_cons]
      omega

/-- Every part is no longer than the monomial it came from and only reuses its powers. -/
theorem parts_member (a : Monomial) :
    ∀ x ∈ Tier.parts a, x.length ≤ a.length ∧ ∀ e ∈ x, e = Power.digits ∨ e = 0 ∨ e ∈ a := by
  induction a with
  | nil => intro x hx; exact absurd hx (by simp [parts_nil])
  | cons y tl ih =>
    rcases tl with _ | ⟨z, r⟩
    · intro x hx
      rw [parts_one] at hx
      split at hx
      · exact absurd hx (by simp at hx)
      · rcases List.mem_singleton.mp hx with rfl
        exact ⟨by simp, fun e he => by rcases List.mem_singleton.mp he with rfl; exact Or.inl rfl⟩
    · intro x hx
      rw [parts_cons_two] at hx
      rcases List.mem_append.mp hx with h1 | h2
      · split at h1
        · exact absurd h1 (by simp at h1)
        · rcases List.mem_singleton.mp h1 with rfl
          refine ⟨by simp, fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | he'
          · exact Or.inl rfl
          · rcases List.mem_singleton.mp he' with rfl
            exact Or.inr (Or.inl rfl)
      · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩
        obtain ⟨hl, hm⟩ := ih u hu
        refine ⟨?_, fun e he => ?_⟩
        · simp only [List.length_cons] at hl ⊢
          omega
        · rcases List.mem_cons.mp he with rfl | he'
          · exact Or.inr (Or.inl rfl)
          · rcases hm e he' with q | q | q
            · exact Or.inl q
            · exact Or.inr (Or.inl q)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ q))

theorem powers_log0 (e : Power) (a : Monomial) (h : e.lin = 0) :
    Tier.powers e a = List.map (fun x => List.map (fun y => y.times e.log) x) (Tier.parts a) := by
  show (if e.lin = 0 then _ else _) = _
  rw [ite_eq_left h]

theorem powers_pos (e : Power) (a : Monomial) (h : 0 < e.lin) :
    Tier.powers e a = [List.map (fun x => if x.deg = 0 then 0 else x.times e.lin + { lin := 0, log := e.log }) a] := by
  show (if e.lin = 0 then _ else _) = _
  rw [ite_eq_right (Nat.ne_of_gt h)]

/-- The monomials produced by raising one monomial: at most `max (w*w) 1` of them. -/
theorem length_powers_le (e : Power) {a : Monomial} {w : ℕ} (h : a.length ≤ w) :
    (Tier.powers e a).length ≤ Max.max (w * w) 1 := by
  rcases Nat.eq_zero_or_pos e.lin with h0 | h0
  · rw [powers_log0 e a h0, List.length_map]
    refine le_trans (length_parts_le a) (le_trans h ?_)
    rcases Nat.eq_zero_or_pos w with hw | hw
    · rw [hw, Nat.mul_zero]
      exact Nat.zero_le _
    · exact le_trans (Nat.le_mul_of_pos_right _ hw) (le_max_left _ _)
  · rw [powers_pos e a h0]
    rw [List.length_cons, List.length_nil, Nat.add_zero]
    exact le_max_right _ _

/-- The degree of a sum of powers is at most `length · d`. -/
theorem sum_deg_le_of {m : Monomial} {d : ℕ} (h : ∀ e ∈ m, e.deg ≤ d) : m.sum.deg ≤ m.length * d := by
  induction m with
  | nil => simp
  | cons x tl ih =>
    have h1 : x.deg ≤ d := h x (by simp)
    have h2 : tl.sum.deg ≤ tl.length * d := ih (fun e he => h e (List.mem_cons_of_mem x he))
    change (x + tl.sum).deg ≤ (tl.length + 1) * d
    refine le_trans (power_deg_add_le x tl.sum) ?_
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Degrees inside the monomials produced by raising one monomial.  The `1 ≤ w` hypothesis is
only needed to make the statement uniform in the empty-monomial case. -/
theorem mem_powers_deg_le (e : Power) {a : Monomial} {w d : ℕ} (hw : 1 ≤ w) (hlen : a.length ≤ w)
    (h : ∀ x ∈ a, x.deg ≤ d) :
    ∀ m ∈ Tier.powers e a, ∀ y ∈ m, y.deg ≤ e.lin * d + e.log * Max.max (w * Max.max d 1) 1 := by
  have hd1 : 1 ≤ Max.max (w * Max.max d 1) 1 := Nat.le_max_right _ _
  have hd2 : Max.max d 1 ≤ Max.max (w * Max.max d 1) 1 :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < w)) (le_max_left _ _)
  rcases Nat.eq_zero_or_pos e.lin with h0 | h0
  · rw [powers_log0 e a h0]
    intro m hm y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hx' : x.deg ≤ Max.max (w * Max.max d 1) 1 := by
      rcases (parts_member a u hu).2 x hx with rfl | rfl | hx2
      · rw [power_digits_deg]
        exact hd1
      · rw [power_zero_deg]
        exact Nat.zero_le _
      · exact le_trans (h x hx2) (le_trans (Nat.le_max_left _ _) hd2)
    rw [h0, Nat.zero_mul, Nat.zero_add]
    exact le_trans (power_times_deg_le x e.log) (Nat.mul_le_mul_left _ hx')
  · rw [powers_pos e a h0]
    intro m hm y hy
    rcases List.mem_singleton.mp hm with rfl
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    split
    · rw [power_zero_deg]
      exact Nat.zero_le _
    · refine le_trans (power_deg_add_le _ _) ?_
      have hx' : (x.times e.lin).deg ≤ e.lin * d :=
        le_trans (power_times_deg_le x e.lin) (Nat.mul_le_mul_left _ (h x hx))
      have h2 : (({ lin := 0, log := e.log } : Power)).deg ≤ e.log * Max.max (w * Max.max d 1) 1 := by
        show 0 + e.log ≤ _
        rw [Nat.zero_add]
        exact le_trans ((Nat.mul_one e.log).ge) (Nat.mul_le_mul_left _ hd1)
      exact Nat.add_le_add hx' h2

/-! ## 2. The degree of a tier, and `Monomial.maximal` -/

private theorem foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : l.foldr Max.max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons x r ih =>
    exact Nat.max_le.2 ⟨h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem x hy))⟩

/-- A tier's degree is at most `width · maxDeg`. -/
theorem mtier_deg_le {t : Tier} {M w d : ℕ} (h : MTierLe t M w d) : t.deg ≤ w * d := by
  show t.top (fun x => (List.sum x).deg) ≤ w * d
  show (List.map (fun x => (List.sum x).deg) t.monos).foldr Max.max 0 ≤ w * d
  refine foldr_max_le ?_
  intro y hy
  rcases List.mem_map.mp hy with ⟨m, hm, rfl⟩
  obtain ⟨hlen, hdg⟩ := h.2.2 m hm
  exact le_trans (sum_deg_le_of hdg) (Nat.mul_le_mul_right _ hlen)

/-- `Monomial.maximal = foldr Monomial.put []` is length-preserving and keeps the member bounds. -/
theorem mono_maximal_le {A : List Monomial} {w d : ℕ} (h : ∀ m ∈ A, MonoLe m w d) :
    (Monomial.maximal A).length ≤ A.length ∧ ∀ m ∈ Monomial.maximal A, MonoLe m w d := by
  show (A.foldr Monomial.put []).length ≤ A.length ∧ ∀ m ∈ A.foldr Monomial.put [], MonoLe m w d
  induction A with
  | nil => exact ⟨by simp, fun m hm => absurd hm (by simp)⟩
  | cons x r ih =>
    have htail := ih (fun m hm => h m (List.mem_cons_of_mem x hm))
    obtain ⟨hl, hm⟩ := mono_put_le (h x (by simp)) htail.2
    have hlen : (List.foldr Monomial.put [] r).length + 1 ≤ (x :: r).length := by
      show (List.foldr Monomial.put [] r).length + 1 ≤ r.length + 1
      exact Nat.add_le_add_right htail.1 1
    exact ⟨le_trans hl hlen, hm⟩

/-! ## 3. `Tier.power` and `Pol.power` -/

/-- Bits cap for `Tier.power t e`: the two factor powers, the `Factor.above` sizing, and the
number of resulting monomials (which must fit under the same cap, since `MTierLe` squares bits
and count). -/
@[reducible] def tierPowerBits (M w d : ℕ) (e : Power) : ℕ :=
  e.lin * (M + 6) + 2 + (e.log * ((M + Max.max (w * d) 1).size + 6) + 2) + 2 +
    M * Max.max (w * w) 1

/-- Degree cap for `Tier.power t e`. -/
@[reducible] def tierPowerDeg (w d : ℕ) (e : Power) : ℕ :=
  e.lin * d + e.log * Max.max (w * Max.max d 1) 1

/-- Each monomial that `Tier.powers` produces has at most `max (w*w) 1` factors: in the
`e.lin = 0` branch it is the image of a `Tier.parts` member (which `parts_member` bounds by
`a.length`), and otherwise it is the image of `a` itself. -/
theorem mem_powers_length_le (e : Power) {a : Monomial} {w : ℕ} (hw : 1 ≤ w)
    (hlen : a.length ≤ w) : ∀ m ∈ Tier.powers e a, m.length ≤ Max.max (w * w) 1 := by
  have hw2 : w ≤ Max.max (w * w) 1 :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < w)) (Nat.le_max_left _ _)
  rcases Nat.eq_zero_or_pos e.lin with h0 | h0
  · rw [powers_log0 e a h0]
    intro m hm
    rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
    exact Nat.le_trans
      (Nat.le_trans (Nat.le_trans ((List.length_map (f := _)).le) (parts_member a x hx).1) hlen)
      hw2
  · rw [powers_pos e a h0]
    intro m hm
    rcases List.mem_singleton.mp hm with rfl
    exact Nat.le_trans ((List.length_map (f := _)).le.trans hlen) hw2

/-- Widen the width component of a tier bound; needed to supply the `1 ≤ w` that the
`Tier.powers` bounds require. -/
theorem MTierLe.mono_width {t : Tier} {M w d w' : ℕ} (h : MTierLe t M w d) (hw : w ≤ w') :
    MTierLe t M w' d :=
  TierLe.mono h (Nat.le_refl M) hw (Nat.le_refl d) (Nat.le_refl M)

/-- The bits cap of `Tier.power` dominates its input bits cap: the final summand alone is
`M * max (w * w) 1`, and that multiplier is at least `1`. -/
theorem tierPowerBits_ge (M w d : ℕ) (e : Power) : M ≤ tierPowerBits M w d e := by
  unfold tierPowerBits
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  have h2 : M * 1 ≤ M * Max.max (w * w) 1 :=
    Nat.mul_le_mul (Nat.le_refl M) (Nat.le_max_right _ _)
  simpa [Nat.mul_one] using h2

/-- Membership in a `flatMap`, in the form needed here.  `List.mem_flatMap` bundles an extra
equality whose elimination must subst through a list stuck on a decidable test, which Lean refuses
to do; this induction avoids it. -/
theorem mem_flatMap_of_mem {α β : Type} {f : α → List β} {m : β} {l : List α}
    (h : m ∈ l.flatMap f) : ∃ a ∈ l, m ∈ f a := by
  induction l with
  | nil => exact absurd h (by simpa using (List.not_mem_nil (a := m)))
  | cons x r ih =>
    rw [List.flatMap_cons] at h
    rcases List.mem_append.mp h with h1 | h2
    · exact ⟨x, by simp, h1⟩
    · obtain ⟨a, ha, hm⟩ := ih h2
      exact ⟨a, List.mem_cons_of_mem x ha, hm⟩

/-- The linear part of the bits cap: `Factor.pow` alone costs `e.lin * (M + 6) + 2 + M`, and the
`Tier.power` cap contains that sum as an initial segment. -/
theorem tierPowerBits_ge_lin (M w d : ℕ) (e : Power) :
    e.lin * (M + 6) + 2 + M ≤ tierPowerBits M w d e := by
  have hM : M ≤ M * Max.max (w * w) 1 := by
    simpa [Nat.mul_one] using
      Nat.mul_le_mul (Nat.le_refl M) (Nat.le_max_right (w * w) 1)
  unfold tierPowerBits
  have h0 : 0 ≤ e.lin * (M + 6) := Nat.zero_le _
  have h1 : 0 ≤ e.log * ((M + Max.max (w * d) 1).size + 6) := Nat.zero_le _
  omega

/-- Raising a tier to a `Power`.  The `1 ≤ w` requirement is only there because the degree bound
`Tier.powers` proves for itself is stated with `w · max d 1`, which needs `w` positive. -/
theorem mtier_power_le {t : Tier} {M w d : ℕ} (hW : 1 ≤ w) (h : MTierLe t M w d) (e : Power) :
    MTierLe (t.power e) (tierPowerBits M w d e) (Max.max (w * w) 1) (tierPowerDeg w d e) := by
  have hdg : t.deg ≤ w * d := mtier_deg_le h
  have hX : (t.bits + Max.max t.deg 1).size ≤ (M + Max.max (w * d) 1).size :=
    Nat.size_le_size (Nat.add_le_add h.1
      (Nat.max_le.2 ⟨le_trans (mtier_deg_le h) (le_max_left _ _), Nat.le_max_right _ _⟩))
  have hf1 : (t.factor ^ e.lin).bits ≤ e.lin * (M + 6) + 2 :=
    le_trans (factor_bits_pow_le t.factor e.lin)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right h.1 6)) 2)
  have hf2 : (Factor.above (t.bits + Max.max t.deg 1) 0 ^ e.log).bits ≤
      e.log * ((M + Max.max (w * d) 1).size + 6) + 2 := by
    refine le_trans (factor_bits_pow_le _ e.log) (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) 2)
    show (Factor.above (t.bits + Max.max t.deg 1) 0).bits + 6 ≤ (M + Max.max (w * d) 1).size + 6
    exact Nat.add_le_add_right
      (le_trans (factor_bits_above_le _ _) ((Nat.add_zero _).ge.trans hX)) 6
  have hflat : (List.flatMap (Tier.powers e) t.monos).length ≤ M * Max.max (w * w) 1 :=
    le_trans (length_flatMap_le t.monos (Tier.powers e) (Max.max (w * w) 1)
      (fun m hm => length_powers_le e ((h.2.2 m hm).1)))
      (Nat.mul_le_mul_right _ h.2.1)
  have hmem : ∀ m ∈ List.flatMap (Tier.powers e) t.monos,
      MonoLe m (Max.max (w * w) 1) (tierPowerDeg w d e) := by
    intro m hm
    obtain ⟨a, ha, h2⟩ := mem_flatMap_of_mem hm
    obtain ⟨hlen, hdg⟩ := h.2.2 a ha
    refine ⟨mem_powers_length_le e hW hlen m h2,
      fun y hy => mem_powers_deg_le e hW hlen hdg m h2 y hy⟩
  obtain ⟨mcnt, mmem⟩ := mono_maximal_le hmem
  refine ⟨?_, ?_, mmem⟩
  · show (t.factor ^ e.lin * Factor.above (t.bits + Max.max t.deg 1) 0 ^ e.log).bits ≤
        tierPowerBits M w d e
    refine le_trans (factor_bits_mul_le _ _) ?_
    unfold tierPowerBits
    omega
  · show (Monomial.maximal (List.flatMap (Tier.powers e) t.monos)).length ≤ tierPowerBits M w d e
    refine le_trans (le_trans mcnt hflat) ?_
    unfold tierPowerBits
    exact Nat.le_add_left _ _

/-- `Pol.power`: raising a polynomial to a `Power`.  Both branches of the `e.log` test are
carried to the same summary, so no side condition on `e` is needed.
 -/
theorem PolLe.of_power {P : Pol} {b w d n : ℕ} (hP : PolLe P ⟨b, w, d, b, n⟩)
    (hb : 4 ≤ b) (hn : 1 ≤ n) (e : Power) :
    PolLe (Pol.power P e)
      ⟨joinCap 6 n (tierPowerBits (mulCap (max b (n.size + 1))) (max w 1) d e),
        Max.max (max w 1 * max w 1) 1, tierPowerDeg (max w 1) d e,
        joinCap 6 n (tierPowerBits (mulCap (max b (n.size + 1))) (max w 1) d e), n⟩ := by
  set X := mulCap (max b (n.size + 1))
  set B := tierPowerBits X (max w 1) d e
  have hx4 : (4 : ℕ) ≤ X := le_trans hb (le_trans (le_max_left _ _) (mulCap_ge _))
  have hxB : X ≤ B := Nat.le_trans (Nat.le_add_left X _) (tierPowerBits_ge_lin _ _ _ _)
  have hcap : b ≤ joinCap 6 n B :=
    le_trans (Nat.le_max_left _ _) (le_trans (mulCap_ge _) (le_trans hxB (joinCap_ge _ _ _)))
  have hw : max w 1 ≤ Max.max (max w 1 * max w 1) 1 := by
    have h2 : max w 1 * 1 ≤ max w 1 * max w 1 :=
      Nat.mul_le_mul (Nat.le_refl _) (Nat.le_max_right w 1)
    simpa [Nat.mul_one] using Nat.le_trans h2 (Nat.le_max_left _ _)
  have hdeg : e.lin * d ≤ tierPowerDeg (max w 1) d e := by
    unfold tierPowerDeg
    omega
  show PolLe (if e.log = 0 then P.pow e.lin else Pol.sum (List.map (fun x => x.power e) P.alone))
    ⟨joinCap 6 n B, Max.max (max w 1 * max w 1) 1, tierPowerDeg (max w 1) d e, joinCap 6 n B, n⟩
  by_cases he : e.log = 0
  · rw [ite_eq_left he]
    have hpow : joinCap 6 n (e.lin * (X + 6) + 2 + X) ≤ joinCap 6 n B :=
      joinCap_mono 6 n (tierPowerBits_ge_lin X (Max.max w 1) d e)
    refine PolLe.mono (hP.of_pow hb hn (c := e.lin)) hpow hw hdeg hpow (Nat.le_refl _)
  · rw [ite_eq_right he]
    obtain ⟨haln, hamem⟩ := mpol_alone_le hP
    have hB4 : (4 : ℕ) ≤ B := le_trans hx4 hxB
    have hmem : ∀ s ∈ List.map (fun x => x.power e) P.alone,
        MTierLe s B (Max.max (max w 1 * max w 1) 1) (tierPowerDeg (max w 1) d e) := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
      exact mtier_power_le (Nat.le_max_right w 1) (hamem t ht) e
    have hlen : (List.map (fun x => x.power e) P.alone).length ≤ n :=
      le_trans ((List.length_map (f := _)).le) haln
    exact (mpol_sum hB4 hmem).mono_summary
      (joinCap_mono_left (Nat.max_le.2 ⟨hlen, hn⟩)) (Nat.max_le.2 ⟨hlen, hn⟩)

/-- `Pol.lg` is `Pol.power` at `Power.digits`. -/
theorem PolLe.of_lg {P : Pol} {b w d n : ℕ} (hP : PolLe P ⟨b, w, d, b, n⟩)
    (hb : 4 ≤ b) (hn : 1 ≤ n) :
    PolLe (Pol.lg P)
      ⟨joinCap 6 n (tierPowerBits (mulCap (max b (n.size + 1))) (max w 1) d Power.digits),
        Max.max (max w 1 * max w 1) 1, tierPowerDeg (max w 1) d Power.digits,
        joinCap 6 n (tierPowerBits (mulCap (max b (n.size + 1))) (max w 1) d Power.digits), n⟩ := by
  show PolLe (Pol.power P Power.digits) _
  exact hP.of_power hb hn Power.digits

end QL.MLKEMn256
