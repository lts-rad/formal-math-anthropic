/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.MLKEMn256.MLKEMSmallJPolBound
import QL.MLKEMn256.SmallJ.Caps

/-!
# Tier-level bounds

Part of the `SmallJ` scalar size-bound API for the small-J key finder.  Caps are stated once
and reused by every operation; see `MLKEMSmallJPolOps.lean` for the re-export list.
-/

namespace QL.MLKEMn256

open QL

/-! ## 1. One-cap tier bounds -/

/-- A tier whose factor bits and monomial count are both at most `M`, with every monomial
bounded by `(w, d)`. -/
def MTierLe (t : Tier) (M w d : ℕ) : Prop := TierLe t M w d M

theorem MTierLe.mono {t : Tier} {M₁ M₂ w d : ℕ} (h : MTierLe t M₁ w d) (hM : M₁ ≤ M₂) :
    MTierLe t M₂ w d := TierLe.mono h hM (le_refl _) (le_refl _) hM

theorem MTierLe.le {t : Tier} {M w d : ℕ} (h : MTierLe t M w d) : TierLe t M w d M := h

theorem mtierLe_of {t : Tier} {b c w d M : ℕ} (h : TierLe t b w d c) (hb : b ≤ M) (hc : c ≤ M) :
    MTierLe t M w d := ⟨le_trans h.1 hb, le_trans h.2.1 hc, h.2.2⟩

private theorem monoLe_mono {m : Monomial} {w₁ w₂ d₁ d₂ : ℕ} (h : MonoLe m w₁ d₁)
    (hw : w₁ ≤ w₂) (hd : d₁ ≤ d₂) : MonoLe m w₂ d₂ :=
  ⟨le_trans h.1 hw, fun e he => le_trans (h.2 e he) hd⟩


/-! ## 3. Tiers: `add`, `max`, `cede`, `mul` -/

theorem mono_cede_le {P Q : Tier} {w d : ℕ}
    (hP : ∀ m ∈ P.monos, MonoLe m w d) (hQ : ∀ m ∈ Q.monos, MonoLe m w d) :
    (∀ m ∈ (P.cede Q).1.monos, MonoLe m w d) ∧ (∀ m ∈ (P.cede Q).2.monos, MonoLe m w d) := by
  unfold Tier.cede
  dsimp only
  refine ⟨?_, ?_⟩
  · split
    · exact hP
    · exact fun m hm => hP m (List.mem_filter.mp hm).1
  · split
    · exact hQ
    · exact hQ

/-- `Tier.cede` never increases the total number of monomials. -/
theorem cede_monos_le (P Q : Tier) :
    (P.cede Q).1.monos.length + (P.cede Q).2.monos.length ≤ P.monos.length + Q.monos.length := by
  unfold Tier.cede
  dsimp only
  split
  · exact Nat.le_refl _
  · refine Nat.add_le_add (List.length_filter_le (fun a => !Q.monos.any a.ble) P.monos)
      (le_refl _)

/-- Neither component of `Tier.cede` gains more than the sum of bits plus 3. -/
theorem cede_bits_le (P Q : Tier) :
    (P.cede Q).1.bits ≤ P.bits + Q.bits + 3 ∧
    (P.cede Q).2.bits ≤ P.bits + Q.bits + 3 := by
  unfold Tier.cede
  dsimp only
  refine ⟨?_, ?_⟩
  · split
    · simp only [Tier.bits]
      omega
    · simp only [Tier.bits]
      omega
  · split
    · simp only [Tier.bits]
      omega
    · simp only [Tier.bits]
      exact le_trans (factor_bits_add_le Q.factor P.factor) (by omega)

theorem mtier_cede_le {P Q : Tier} {M w d : ℕ}
    (hP : MTierLe P M w d) (hQ : MTierLe Q M w d) :
    MTierLe (P.cede Q).1 (putStep M) w d ∧ MTierLe (P.cede Q).2 (putStep M) w d := by
  obtain ⟨hb1, hb2⟩ := cede_bits_le P Q
  have hm := cede_monos_le P Q
  have hmono := mono_cede_le hP.2.2 hQ.2.2
  have hbP : P.factor.bits ≤ M := hP.1
  have hbQ : Q.factor.bits ≤ M := hQ.1
  have hcP : P.monos.length ≤ M := hP.2.1
  have hcQ : Q.monos.length ≤ M := hQ.2.1
  have hsum : P.monos.length + Q.monos.length ≤ M + M := Nat.add_le_add hcP hcQ
  have hbits1 : (P.cede Q).1.factor.bits ≤ putStep M := by
    show (P.cede Q).1.bits ≤ 3 * M + 3
    simp only [Tier.bits] at hb1 hbP hbQ ⊢
    omega
  have hbits2 : (P.cede Q).2.factor.bits ≤ putStep M := by
    show (P.cede Q).2.bits ≤ 3 * M + 3
    simp only [Tier.bits] at hb2 hbP hbQ ⊢
    omega
  have hcnt1 : (P.cede Q).1.monos.length ≤ putStep M := by
    show (P.cede Q).1.monos.length ≤ 3 * M + 3
    exact le_trans (Nat.le_add_right _ _) (le_trans hm
      (le_trans (Nat.add_le_add hcP hcQ) (by omega)))
  have hcnt2 : (P.cede Q).2.monos.length ≤ putStep M := by
    show (P.cede Q).2.monos.length ≤ 3 * M + 3
    exact le_trans (Nat.le_add_left _ _) (le_trans hm
      (le_trans (Nat.add_le_add hcP hcQ) (by omega)))
  exact ⟨⟨hbits1, hcnt1, hmono.1⟩, ⟨hbits2, hcnt2, hmono.2⟩⟩

/-- `Tier.max` costs at most `max` of the bits plus 2, and adds the monomial counts. -/
theorem tier_max_le {P Q : Tier} {b₁ b₂ w d c₁ c₂ : ℕ}
    (hP : TierLe P b₁ w d c₁) (hQ : TierLe Q b₂ w d c₂) :
    TierLe (P.max Q) (max b₁ b₂ + 2) w d (c₁ + c₂) := by
  have hb := factor_bits_max_le P.factor Q.factor
  have hu := mono_union_le hP.2.2 hQ.2.2
  refine ⟨?_, ?_, hu.2⟩
  · change (Max.max P.factor Q.factor).bits ≤ max b₁ b₂ + 2
    have := hP.1
    have := hQ.1
    omega
  · exact le_trans hu.1 (Nat.add_le_add hP.2.1 hQ.2.1)

theorem mtier_add_le {P Q : Tier} {M w d : ℕ}
    (hP : MTierLe P M w d) (hQ : MTierLe Q M w d) : MTierLe (P.add Q) (putStep M) w d :=
  mtierLe_of (tier_add_le hP.le hQ.le)
    (by show max M M + 3 ≤ 3 * M + 3; omega) (by show M + M ≤ 3 * M + 3; omega)

theorem mtier_max_le {P Q : Tier} {M w d : ℕ}
    (hP : MTierLe P M w d) (hQ : MTierLe Q M w d) : MTierLe (P.max Q) (putStep M) w d :=
  mtierLe_of (tier_max_le hP.le hQ.le)
    (by show max M M + 2 ≤ 3 * M + 3; omega) (by show M + M ≤ 3 * M + 3; omega)



theorem length_flatMap_join_le {A B : List Monomial} :
    (List.flatMap (fun a => List.map (Monomial.join (· + ·) a) B) A).length ≤
        A.length * B.length := by
  induction A with
  | nil => simp
  | cons a tl ih =>
    show (List.map (Monomial.join (· + ·) a) B ++
        List.flatMap (fun a' => List.map (Monomial.join (· + ·) a') B) tl).length ≤ _
    rw [List.length_append]
    refine le_trans (Nat.add_le_add ((List.length_map _).le) ih) ?_
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem mono_products_le {A B : List Monomial} {w₁ w₂ d₁ d₂ w d : ℕ}
    (hA : ∀ m ∈ A, MonoLe m w₁ d₁) (hB : ∀ m ∈ B, MonoLe m w₂ d₂)
    (hw : max w₁ w₂ ≤ w) (hd : d₁ + d₂ ≤ d) :
    (Monomial.products A B).length ≤ max A.length (max B.length (A.length * B.length)) ∧
      ∀ m ∈ Monomial.products A B, MonoLe m w d := by
  have hmem : ∀ a ∈ A, ∀ m ∈ List.map (Monomial.join (· + ·) a) B, MonoLe m w d := by
    intro a ha m hm
    rcases List.mem_map.mp hm with ⟨b, hb, rfl⟩
    exact monoLe_mono (mono_join_add_le (hA a ha) (hB b hb)) hw hd
  have hflat : ∀ m ∈ List.flatMap (fun a => List.map (Monomial.join (· + ·) a) B) A,
      MonoLe m w d := by
    intro m hm
    rcases List.mem_flatMap.mp hm with ⟨a, ha, hm2⟩
    exact hmem a ha m hm2
  obtain ⟨hlen, hprune⟩ := mono_prune_le hflat
  simp only [Monomial.products]
  split_ifs with h1 h2
  · subst h1
    exact ⟨by simp, fun m hm =>
      monoLe_mono (hB m hm) (le_trans (le_max_right _ _) hw) (le_trans (Nat.le_add_left _ _) hd)⟩
  · subst h2
    exact ⟨by simp, fun m hm =>
      monoLe_mono (hA m hm) (le_trans (le_max_left _ _) hw) (le_trans (Nat.le_add_right _ _) hd)⟩
  · exact ⟨le_trans hlen (le_trans length_flatMap_join_le
      (le_max_right _ _ |>.trans (le_max_right _ _))), hprune⟩

theorem tier_mul_le {P Q : Tier} {b₁ b₂ w₁ w₂ d₁ d₂ w d c₁ c₂ : ℕ}
    (hP : TierLe P b₁ w₁ d₁ c₁) (hQ : TierLe Q b₂ w₂ d₂ c₂)
    (hw : max w₁ w₂ ≤ w) (hd : d₁ + d₂ ≤ d) :
    TierLe (P.mul Q) (b₁ + b₂ + 2) w d (max c₁ (max c₂ (c₁ * c₂))) := by
  have hb := factor_bits_mul_le P.factor Q.factor
  obtain ⟨hlen, hm⟩ := mono_products_le hP.2.2 hQ.2.2 hw hd
  have hbits : (P.mul Q).factor.bits ≤ b₁ + b₂ + 2 :=
    le_trans hb (Nat.add_le_add (Nat.add_le_add hP.1 hQ.1) (le_refl _))
  have e1 : P.monos.length ≤ max c₁ (max c₂ (c₁ * c₂)) := le_trans hP.2.1 (le_max_left _ _)
  have e2 : Q.monos.length ≤ max c₁ (max c₂ (c₁ * c₂)) :=
    le_trans hQ.2.1 (le_max_left _ _ |>.trans (le_max_right _ _))
  have e3 : P.monos.length * Q.monos.length ≤ max c₁ (max c₂ (c₁ * c₂)) :=
    le_trans (Nat.mul_le_mul hP.2.1 hQ.2.1) (le_max_right _ _ |>.trans (le_max_right _ _))
  have hcnt : (P.mul Q).monos.length ≤ max c₁ (max c₂ (c₁ * c₂)) :=
    le_trans hlen (Nat.max_le.2 ⟨e1, Nat.max_le.2 ⟨e2, e3⟩⟩)
  exact ⟨hbits, hcnt, hm⟩

theorem mtier_mul_le {P Q : Tier} {M w₁ w₂ d₁ d₂ w d : ℕ}
    (hP : MTierLe P M w₁ d₁) (hQ : MTierLe Q M w₂ d₂)
    (hw : max w₁ w₂ ≤ w) (hd : d₁ + d₂ ≤ d) : MTierLe (P.mul Q) (mulCap M) w d :=
  mtierLe_of (tier_mul_le hP.le hQ.le hw hd)
    (by show M + M + 2 ≤ mulCap M; simp only [mulCap]; omega)
    (by show max M (max M (M * M)) ≤ mulCap M; simp only [mulCap]; omega)


theorem length_flatMap_le {α β : Type} (A : List α) (f : α → List β) (k : ℕ)
    (h : ∀ a ∈ A, (f a).length ≤ k) : (A.flatMap f).length ≤ A.length * k := by
  induction A with
  | nil => simp
  | cons a tl ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    refine Nat.le_trans (Nat.add_le_add h1 h2) ?_
    show k + tl.length * k ≤ (tl.length + 1) * k
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

end QL.MLKEMn256
