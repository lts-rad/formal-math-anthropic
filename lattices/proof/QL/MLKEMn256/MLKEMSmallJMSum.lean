/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.MLKEMn256.MLKEMSmallJMono

/-!
# `MSummary`, `MTierLe`, `MPolLe`, and per-coordinate `Monomial` list operations.
-/

namespace QL.MLKEMn256

open QL

/-! ## 2. `MSummary`, `MTierLe`, `MPolLe`, and `Monomial` List Operations -/

structure MSummary where
  bits  : ℕ
  mono  : Monomial
  count : ℕ
  tiers : ℕ
deriving DecidableEq

def MSummary.max (s₁ s₂ : MSummary) : MSummary :=
  ⟨Max.max s₁.bits s₂.bits,
   Monomial.join Max.max s₁.mono s₂.mono,
   Max.max s₁.count s₂.count,
   Max.max s₁.tiers s₂.tiers⟩

def MTierLe (t : Tier) (b : ℕ) (B : Monomial) (c : ℕ) : Prop :=
  t.factor.bits ≤ b ∧
  t.monos.length ≤ c ∧
  ∀ m ∈ t.monos, MonoVecLe m B

def MPolLe (P : Pol) (s : MSummary) : Prop :=
  P.tiers.length ≤ s.tiers ∧
  ∀ t ∈ P.tiers, MTierLe t s.bits s.mono s.count

theorem MTierLe.mono {t : Tier} {b₁ b₂ c₁ c₂ : ℕ} {B₁ B₂ : Monomial}
    (h : MTierLe t b₁ B₁ c₁) (hb : b₁ ≤ b₂) (hB : MonoVecLe B₁ B₂) (hc : c₁ ≤ c₂) :
    MTierLe t b₂ B₂ c₂ :=
  ⟨le_trans h.1 hb, le_trans h.2.1 hc, fun m hm => (h.2.2 m hm).trans hB⟩

theorem MPolLe.mono {P : Pol} {s₁ s₂ : MSummary}
    (h : MPolLe P s₁)
    (hb : s₁.bits ≤ s₂.bits) (hB : MonoVecLe s₁.mono s₂.mono)
    (hc : s₁.count ≤ s₂.count) (ht : s₁.tiers ≤ s₂.tiers) :
    MPolLe P s₂ :=
  ⟨le_trans h.1 ht, fun t ht' => (h.2 t ht').mono hb hB hc⟩

theorem MPolLe.mono_max_left {P : Pol} {s₁ s₂ : MSummary} (h : MPolLe P s₁) :
    MPolLe P (s₁.max s₂) :=
  h.mono (le_max_left _ _) (monoVecLe_join_max_left _ _) (le_max_left _ _) (le_max_left _ _)

theorem MPolLe.mono_max_right {P : Pol} {s₁ s₂ : MSummary} (h : MPolLe P s₂) :
    MPolLe P (s₁.max s₂) :=
  h.mono (le_max_right _ _) (monoVecLe_join_max_right _ _) (le_max_right _ _) (le_max_right _ _)

theorem MPolLe.of_ite {c : Prop} [Decidable c] {P Q : Pol} {s₁ s₂ : MSummary}
    (hP : MPolLe P s₁) (hQ : MPolLe Q s₂) :
    MPolLe (if c then P else Q) (s₁.max s₂) := by
  split_ifs
  · exact hP.mono_max_left
  · exact hQ.mono_max_right

theorem monoVec_put_le {a : Monomial} {L : List Monomial} {B : Monomial}
    (ha : MonoVecLe a B) (hL : ∀ m ∈ L, MonoVecLe m B) :
    (Monomial.put a L).length ≤ L.length + 1 ∧ ∀ m ∈ Monomial.put a L, MonoVecLe m B := by
  simp only [Monomial.put]
  split_ifs
  · exact ⟨Nat.le_succ _, hL⟩
  · refine ⟨by simp only [List.length_cons]; exact Nat.add_le_add_right (List.length_filter_le _ _) 1,
            fun m hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | htl
    · exact ha
    · exact hL m (List.mem_of_mem_filter htl)

theorem monoVec_closest_le {a : Monomial} {L : List Monomial} {B : Monomial}
    (ha : MonoVecLe a B) (hL : ∀ m ∈ L, MonoVecLe m B) :
    MonoVecLe (Monomial.closest a L) B := by
  simp only [Monomial.closest]
  have hfold : ∀ (init : Option (ℕ × Monomial)),
      (∀ p, init = some p → MonoVecLe p.2 B) →
      ∀ p, L.foldl (fun best b =>
        let loss := 2 * Monomial.joinDeg a b - b.sum.deg
        if best.all (loss < ·.1) then some (loss, b) else best) init = some p →
      MonoVecLe p.2 B := by
    induction L with
    | nil => intro init hi p hp; exact hi p hp
    | cons b tl ih =>
      intro init hi p hp
      simp only [List.foldl_cons] at hp
      refine ih (fun m hm => hL m (List.mem_cons_of_mem b hm)) _ ?_ p hp
      intro q hq
      split_ifs at hq
      · cases hq; exact hL b (List.mem_cons_self ..)
      · exact hi q hq
  cases h : L.foldl (fun best b =>
    let loss := 2 * Monomial.joinDeg a b - b.sum.deg
    if best.all (loss < ·.1) then some (loss, b) else best) none with
  | none => simpa [h] using ha
  | some p => exact hfold none (fun _ h0 => by cases h0) p h

theorem monoVec_absorb_le {a : Monomial} {L : List Monomial} {B : Monomial}
    (ha : MonoVecLe a B) (hL : ∀ m ∈ L, MonoVecLe m B) :
    (Monomial.absorb a L).length ≤ L.length + 1 ∧ ∀ m ∈ Monomial.absorb a L, MonoVecLe m B := by
  simp only [Monomial.absorb]
  split_ifs
  · exact monoVec_put_le ha hL
  · exact monoVec_put_le (monoVecLe_join_max_same ha (monoVec_closest_le ha hL)) hL

theorem monoVec_sorted_le {A : List Monomial} {B : Monomial} (hA : ∀ m ∈ A, MonoVecLe m B) :
    (Monomial.sorted A).length = A.length ∧ ∀ m ∈ Monomial.sorted A, MonoVecLe m B := by
  have hperm : (Monomial.sorted A).Perm A := by
    simp only [Monomial.sorted]
    have h1 := List.mergeSort_perm (A.map fun a => (a.sum.weight, a)) (fun x1 x2 => decide (x1.1 ≤ x2.1))
    have h2 := h1.map Prod.snd
    simpa [List.map_map, Function.comp_def] using h2
  exact ⟨hperm.length_eq, fun m hm => hA m (hperm.mem_iff.mp hm)⟩

theorem monoVec_prune_le {A : List Monomial} {B : Monomial} (hA : ∀ m ∈ A, MonoVecLe m B) :
    (Monomial.prune A).length ≤ A.length ∧ ∀ m ∈ Monomial.prune A, MonoVecLe m B := by
  have hfold : ∀ (L : List Monomial), (∀ m ∈ L, MonoVecLe m B) →
      (L.foldr Monomial.absorb []).length ≤ L.length ∧ ∀ m ∈ L.foldr Monomial.absorb [], MonoVecLe m B := by
    intro L hL
    induction L with
    | nil => simp
    | cons x tl ih =>
      have htl := ih (fun m hm => hL m (List.mem_cons_of_mem x hm))
      have habs := monoVec_absorb_le (hL x (List.mem_cons_self ..)) htl.2
      exact ⟨by simp only [List.foldr_cons, List.length_cons]; omega, habs.2⟩
  have hs := monoVec_sorted_le hA
  have hf := hfold (Monomial.sorted A) hs.2
  exact ⟨by simp only [Monomial.prune]; omega, hf.2⟩

theorem monoVec_union_le {A L : List Monomial} {B : Monomial}
    (hA : ∀ m ∈ A, MonoVecLe m B) (hL : ∀ m ∈ L, MonoVecLe m B) :
    (Monomial.union A L).length ≤ A.length + L.length ∧ ∀ m ∈ Monomial.union A L, MonoVecLe m B := by
  have hputFold : ∀ (X Y : List Monomial), (∀ m ∈ X, MonoVecLe m B) → (∀ m ∈ Y, MonoVecLe m B) →
      (X.foldr Monomial.put Y).length ≤ X.length + Y.length ∧ ∀ m ∈ X.foldr Monomial.put Y, MonoVecLe m B := by
    intro X Y hX hY
    induction X with
    | nil => exact ⟨by simp, hY⟩
    | cons x tl ih =>
      have htl := ih (fun m hm => hX m (List.mem_cons_of_mem x hm))
      have hp := monoVec_put_le (hX x (List.mem_cons_self ..)) htl.2
      exact ⟨by simp only [List.foldr_cons, List.length_cons]; omega, hp.2⟩
  have habsFold : ∀ (X Y : List Monomial), (∀ m ∈ X, MonoVecLe m B) → (∀ m ∈ Y, MonoVecLe m B) →
      (X.foldr Monomial.absorb Y).length ≤ X.length + Y.length ∧ ∀ m ∈ X.foldr Monomial.absorb Y, MonoVecLe m B := by
    intro X Y hX hY
    induction X with
    | nil => exact ⟨by simp, hY⟩
    | cons x tl ih =>
      have htl := ih (fun m hm => hX m (List.mem_cons_of_mem x hm))
      have hp := monoVec_absorb_le (hX x (List.mem_cons_self ..)) htl.2
      exact ⟨by simp only [List.foldr_cons, List.length_cons]; omega, hp.2⟩
  simp only [Monomial.union]
  set C := if A.length ≤ L.length then A.foldr Monomial.put L else L.foldr Monomial.put A
  have hC : C.length ≤ A.length + L.length ∧ ∀ m ∈ C, MonoVecLe m B := by
    by_cases hle : A.length ≤ L.length
    · simp only [C, hle, ↓reduceIte]; exact hputFold A L hA hL
    · simp only [C, hle, ↓reduceIte]
      have h := hputFold L A hL hA
      exact ⟨by omega, h.2⟩
  by_cases hroom : C.length ≤ Monomial.room
  · simp only [hroom, ↓reduceIte]; exact hC
  · simp only [hroom, ↓reduceIte, List.splitAt_eq]
    have hs := monoVec_sorted_le hC.2
    have hlow : ∀ m ∈ (Monomial.sorted C).take (C.length - Monomial.room), MonoVecLe m B :=
      fun m hm => hs.2 m (List.mem_of_mem_take hm)
    have hhigh : ∀ m ∈ (Monomial.sorted C).drop (C.length - Monomial.room), MonoVecLe m B :=
      fun m hm => hs.2 m (List.mem_of_mem_drop hm)
    have hf := habsFold _ _ hlow hhigh
    refine ⟨?_, hf.2⟩
    have hlen : ((Monomial.sorted C).take (C.length - Monomial.room)).length +
                ((Monomial.sorted C).drop (C.length - Monomial.room)).length = C.length := by
      rw [← List.length_append, List.take_append_drop, hs.1]
    omega

theorem monoVec_products_le {A L : List Monomial} {B₁ B₂ : Monomial}
    (hA : ∀ m ∈ A, MonoVecLe m B₁) (hL : ∀ m ∈ L, MonoVecLe m B₂) :
    (Monomial.products A L).length ≤ max A.length (max L.length (A.length * L.length)) ∧
    ∀ m ∈ Monomial.products A L, MonoVecLe m (Monomial.join (· + ·) B₁ B₂) := by
  have hB1 : ∀ m ∈ A, MonoVecLe m (Monomial.join (· + ·) B₁ B₂) := fun m hm =>
    (hA m hm).trans ⟨by rw [length_join]; exact le_max_left _ _, fun i => by
      rw [monoAt_join (· + ·) power_add_zero_left power_add_zero_right]
      exact ⟨by rw [power_add_lin]; exact Nat.le_add_right _ _,
             by rw [power_add_deg]; exact Nat.le_add_right _ _⟩⟩
  have hB2 : ∀ m ∈ L, MonoVecLe m (Monomial.join (· + ·) B₁ B₂) := fun m hm =>
    (hL m hm).trans ⟨by rw [length_join]; exact le_max_right _ _, fun i => by
      rw [monoAt_join (· + ·) power_add_zero_left power_add_zero_right]
      exact ⟨by rw [power_add_lin]; exact Nat.le_add_left _ _,
             by rw [power_add_deg]; exact Nat.le_add_left _ _⟩⟩
  simp only [Monomial.products]
  split_ifs with h1 h2
  · subst h1; exact ⟨by simp, hB2⟩
  · subst h2; exact ⟨by simp, hB1⟩
  · have hflat : ∀ m ∈ A.flatMap (fun a => L.map fun b => Monomial.join (· + ·) a b),
        MonoVecLe m (Monomial.join (· + ·) B₁ B₂) := by
      intro m hm
      rcases List.mem_flatMap.mp hm with ⟨a, ha, hm2⟩
      rcases List.mem_map.mp hm2 with ⟨b, hb, rfl⟩
      exact monoVecLe_join_add (hA a ha) (hL b hb)
    have hpr := monoVec_prune_le hflat
    refine ⟨?_, hpr.2⟩
    have hlen : (A.flatMap (fun a => L.map fun b => Monomial.join (· + ·) a b)).length = A.length * L.length := by
      induction A with
      | nil => simp
      | cons _ tl ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
    have h1 : (Monomial.prune (A.flatMap (fun a => L.map fun b => Monomial.join (· + ·) a b))).length ≤ A.length * L.length := by
      rw [← hlen]; exact hpr.1
    exact le_trans h1 (le_trans (le_max_right _ _) (le_max_right _ _))

theorem mtier_add_le {P Q : Tier} {b₁ b₂ c₁ c₂ : ℕ} {B : Monomial}
    (hP : MTierLe P b₁ B c₁) (hQ : MTierLe Q b₂ B c₂) :
    MTierLe (P.add Q) (max b₁ b₂ + 3) B (c₁ + c₂) := by
  have hb := factor_bits_add_le P.factor Q.factor
  have hu := monoVec_union_le hP.2.2 hQ.2.2
  refine ⟨?_, ?_, hu.2⟩
  · change (P.factor + Q.factor).bits ≤ max b₁ b₂ + 3
    have := hP.1; have := hQ.1; omega
  · exact le_trans hu.1 (Nat.add_le_add hP.2.1 hQ.2.1)

theorem mtier_mul_le {P Q : Tier} {b₁ b₂ c₁ c₂ : ℕ} {B₁ B₂ : Monomial}
    (hP : MTierLe P b₁ B₁ c₁) (hQ : MTierLe Q b₂ B₂ c₂) :
    MTierLe (P.mul Q) (b₁ + b₂ + 2) (Monomial.join (· + ·) B₁ B₂)
      (max c₁ (max c₂ (c₁ * c₂))) := by
  have hb := factor_bits_mul_le P.factor Q.factor
  have hp := monoVec_products_le hP.2.2 hQ.2.2
  refine ⟨?_, ?_, hp.2⟩
  · change (P.factor * Q.factor).bits ≤ b₁ + b₂ + 2
    have := hP.1; have := hQ.1; omega
  · have h1 := hP.2.1; have h2 := hQ.2.1
    have h3 : P.monos.length * Q.monos.length ≤ c₁ * c₂ := Nat.mul_le_mul h1 h2
    have h4 : (P.mul Q).monos.length ≤ max P.monos.length (max Q.monos.length (P.monos.length * Q.monos.length)) := hp.1
    exact le_trans h4 (max_le_max h1 (max_le_max h2 h3))

/-! ## 3. `Tier.cede`, `Tier.max`, `Pol.put`, `Pol.join`, `Pol.sum`, and Core `Pol` Ops -/

theorem mtier_cede_le {P Q : Tier} {b cP cQ : ℕ} {B : Monomial}
    (hP : MTierLe P b B cP) (hQ : MTierLe Q b B cQ) :
    MTierLe (P.cede Q).1 b B cP ∧ MTierLe (P.cede Q).2 (b + 3) B cQ := by
  unfold Tier.cede
  dsimp only
  split_ifs
  · exact ⟨hP, hQ.mono (by omega) (MonoVecLe.refl B) (le_refl _)⟩
  · refine ⟨⟨hP.1, le_trans (List.length_filter_le _ _) hP.2.1,
              fun m hm => hP.2.2 m (List.mem_of_mem_filter hm)⟩,
            ⟨?_, hQ.2.1, hQ.2.2⟩⟩
    have hadd := factor_bits_add_le Q.factor P.factor
    change (Q.factor + P.factor).bits ≤ b + 3
    have := hP.1; have := hQ.1; omega

theorem mtier_max_le {P Q : Tier} {b₁ b₂ c₁ c₂ : ℕ} {B : Monomial}
    (hP : MTierLe P b₁ B c₁) (hQ : MTierLe Q b₂ B c₂) :
    MTierLe (P.max Q) (max b₁ b₂ + 2) B (c₁ + c₂) := by
  have hb := factor_bits_max_le P.factor Q.factor
  have hu := monoVec_union_le hP.2.2 hQ.2.2
  refine ⟨?_, le_trans hu.1 (Nat.add_le_add hP.2.1 hQ.2.1), hu.2⟩
  change (P.factor ⊔ Q.factor).bits ≤ max b₁ b₂ + 2
  have h1 := hP.1; have h2 := hQ.1; omega
/-! ## 2b. Length-only bounds for the `Monomial` list operations -/

theorem length_put_le (a : Monomial) (L : List Monomial) :
    (Monomial.put a L).length ≤ L.length + 1 := by
  simp only [Monomial.put]
  split_ifs
  · omega
  · simp only [List.length_cons]
    exact Nat.add_le_add_right (List.length_filter_le _ _) 1

theorem length_absorb_le (a : Monomial) (L : List Monomial) :
    (Monomial.absorb a L).length ≤ L.length + 1 := by
  simp only [Monomial.absorb]
  split_ifs
  · exact length_put_le a L
  · exact length_put_le _ L

theorem length_sorted_le (A : List Monomial) :
    (Monomial.sorted A).length = A.length := by
  have hperm : (Monomial.sorted A).Perm A := by
    simp only [Monomial.sorted]
    have h1 := List.mergeSort_perm (A.map fun a => (a.sum.weight, a)) (fun x1 x2 => decide (x1.1 ≤ x2.1))
    have h2 := h1.map Prod.snd
    simpa [List.map_map, Function.comp_def] using h2
  exact hperm.length_eq

theorem length_prune_le (A : List Monomial) : (Monomial.prune A).length ≤ A.length := by
  have hfold : ∀ (L : List Monomial), (L.foldr Monomial.absorb []).length ≤ L.length := by
    intro L
    induction L with
    | nil => simp
    | cons x tl ih =>
      have h1 := length_absorb_le x (tl.foldr Monomial.absorb [])
      simp only [List.foldr_cons, List.length_cons] at h1 ⊢
      omega
  have hs := length_sorted_le A
  simpa [Monomial.prune, hs] using hfold (Monomial.sorted A)

theorem length_foldr_put_le (X Y : List Monomial) :
    (X.foldr Monomial.put Y).length ≤ X.length + Y.length := by
  induction X with
  | nil => simp
  | cons x tl ih =>
    have h1 := length_put_le x (tl.foldr Monomial.put Y)
    simp only [List.foldr_cons, List.length_cons] at h1 ⊢
    omega

theorem length_foldr_absorb_le (X Y : List Monomial) :
    (X.foldr Monomial.absorb Y).length ≤ X.length + Y.length := by
  induction X with
  | nil => simp
  | cons x tl ih =>
    have h1 := length_absorb_le x (tl.foldr Monomial.absorb Y)
    simp only [List.foldr_cons, List.length_cons] at h1 ⊢
    omega

theorem length_union_le (A L : List Monomial) :
    (Monomial.union A L).length ≤ A.length + L.length := by
  set C := if A.length ≤ L.length then List.foldr Monomial.put L A else List.foldr Monomial.put A L
  have hC : C.length ≤ A.length + L.length := by
    by_cases hle : A.length ≤ L.length
    · simpa [C, hle] using length_foldr_put_le A L
    · have h := length_foldr_put_le L A
      simpa [C, hle] using le_trans h (by omega : L.length + A.length ≤ A.length + L.length)
  have hunion : Monomial.union A L =
      if C.length ≤ Monomial.room then C else
        match List.splitAt (C.length - Monomial.room) (Monomial.sorted C) with
        | (low, high) => List.foldr Monomial.absorb high low := by
    unfold Monomial.union C
    rfl
  rw [hunion]
  by_cases hroom : C.length ≤ Monomial.room
  · simpa [hroom] using hC
  · set k := C.length - Monomial.room
    set low := List.take k (Monomial.sorted C)
    set high := List.drop k (Monomial.sorted C)
    have hsplit : low.length + high.length = C.length := by
      have h1 : low.length + high.length = (Monomial.sorted C).length := by
        show (List.take k (Monomial.sorted C)).length + (List.drop k (Monomial.sorted C)).length = _
        rw [← List.length_append, List.take_append_drop]
      rw [h1, length_sorted_le C]
    have h := length_foldr_absorb_le low high
    simpa [hroom, low, high, k] using le_trans h (by omega)

theorem length_products_le (A L : List Monomial) :
    (Monomial.products A L).length ≤ max A.length (max L.length (A.length * L.length)) := by
  simp only [Monomial.products]
  split_ifs with h1 h2
  · subst h1; simp
  · subst h2; simp
  · have hlen : (A.flatMap (fun a => L.map fun b => Monomial.join (· + ·) a b)).length =
        A.length * L.length := by
      induction A with
      | nil => simp
      | cons _ tl ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
    exact le_trans (length_prune_le _) (by rw [hlen]; omega)

