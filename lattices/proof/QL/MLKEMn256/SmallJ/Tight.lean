/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.Power

/-!
# Tight, Additive-Bits, `tiers ≤ 3`, `monos ≤ 256` Summary Bounds for `QL.Pol`

Proves side-condition-free transfer lemmas for every `QL.Pol` and `QL.Pol.Bounds` (`σ : ℕ → Pol × Pol`)
combinator, using:
- `tiers ≤ 3` from `Pol.sum` (5-pass `Pol.join` + final fold),
- `t.monos.length ≤ 256` unconditionally from `Monomial.room := 256` in `prune` / `union` / `products`,
- exact width-preserving (`width ≤ s.width`) and degree-tight (`e.lin * s.maxDeg + e.log`) `tPowerCap`,
- O(1) closed-form `tSubstMonCap` (no `w`-step loop), and
- O(1) compositional `SubstLe` lemmas for all 6 `σ : ℕ → Pol × Pol` constructors.
-/

namespace QL.MLKEMn256

open QL QL.Power QL.Monomial

/-! ## 1. Unconditional `room := 256` Length Caps on `prune`, `union`, `products` -/

private theorem power_le_refl (e : Power) : e ≤ e := ⟨le_refl _, le_refl _⟩

private theorem power_add_zero (e : Power) : e + 0 = e := by
  cases e; change Power.mk (_ + 0) (_ + 0) = _; simp

private theorem ble_refl : ∀ a : Monomial, ble a a = true
  | [] => by decide
  | [t] => by
    simp only [ble, List.sum_cons, List.sum_nil, power_add_zero]
    exact decide_eq_true (power_le_refl t)
  | a :: b :: r => by
    simp only [ble, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨power_le_refl a, ble_refl (b :: r)⟩

private theorem ble_nil_left : ∀ b : Monomial, ble [] b = true
  | [] => by decide
  | [t] => by
    simp only [ble, List.sum_nil]
    exact decide_eq_true ⟨Nat.zero_le _, Nat.zero_le _⟩
  | _ :: _ :: _ => rfl

private theorem ble_map_le {f : Power → Power} (hf : ∀ e, e ≤ f e) :
    ∀ b : Monomial, ble b (b.map f) = true
  | [] => ble_nil_left []
  | [t] => by
    simp only [List.map_cons, List.map_nil, ble, List.sum_cons, List.sum_nil, power_add_zero]
    exact decide_eq_true (hf t)
  | a :: b :: r => by
    simp only [List.map_cons, ble, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hf a, ble_map_le hf (b :: r)⟩

private theorem ble_singleton_map_le (t : Power) {f : Power → Power} (hf : ∀ e, t ≤ f e) :
    ∀ a : Monomial, a ≠ [] → ble [t] (a.map f) = true
  | [], h => absurd rfl h
  | [x], _ => by
    simp only [List.map_cons, List.map_nil, ble, List.sum_cons, List.sum_nil, power_add_zero]
    exact decide_eq_true (hf x)
  | x :: y :: r, _ => by
    simp only [List.map_cons, ble, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hf x, ble_singleton_map_le t hf (y :: r) (by simp)⟩

private theorem ble_join_max_right : ∀ a b : Monomial, ble b (join max a b) = true
  | [], b => ble_refl b
  | a :: ar, [] => ble_nil_left (a :: ar)
  | [s], c :: cr => ble_map_le (fun _ => Power.le_max_right) (c :: cr)
  | a :: b :: r, [t] =>
    ble_singleton_map_le t (fun _ => Power.le_max_right) (a :: b :: r) (by simp)
  | a :: b :: r, c :: d :: u => by
    have hne : join max (b :: r) (d :: u) ≠ [] := join_ne_nil (by simp)
    rcases List.exists_cons_of_ne_nil hne with ⟨h, t, hEq⟩
    simp only [join, hEq, ble, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨Power.le_max_right, ?_⟩
    rw [← hEq]
    exact ble_join_max_right (b :: r) (d :: u)

private theorem closest_mem (a : Monomial) : ∀ {B : List Monomial}, B ≠ [] → closest a B ∈ B := by
  intro B hB
  unfold closest
  have hfold : ∀ (l : List Monomial) (acc : Option (ℕ × Monomial)),
      (∀ p, acc = some p → p.2 ∈ B) →
      (∀ x ∈ l, x ∈ B) →
      (acc.isSome ∨ l ≠ []) →
      ∃ p, l.foldl (fun best b => let loss := 2 * joinDeg a b - b.sum.deg
        if best.all (loss < ·.1) then some (loss, b) else best) acc = some p ∧ p.2 ∈ B := by
    intro l
    induction l with
    | nil =>
      intro acc hacc _ hor
      rcases hor with hsome | hne
      · cases acc with
        | none => simp at hsome
        | some p => exact ⟨p, rfl, hacc p rfl⟩
      · exact absurd rfl hne
    | cons x r ih =>
      intro acc hacc hmem _
      simp only [List.foldl_cons]
      let next := let loss := 2 * joinDeg a x - x.sum.deg
        if acc.all (loss < ·.1) then some (loss, x) else acc
      have hnext : ∀ p, next = some p → p.2 ∈ B := by
        intro p hp
        dsimp only [next] at hp
        split at hp
        · cases hp; exact hmem x (List.mem_cons_self ..)
        · exact hacc p hp
      have hsome : next.isSome := by
        dsimp only [next]
        split
        · rfl
        · cases acc with
          | none => contradiction
          | some _ => rfl
      exact ih next hnext (fun y hy => hmem y (List.mem_cons_of_mem x hy)) (Or.inl hsome)
  rcases hfold B none (fun _ h => by cases h) (fun _ h => h) (Or.inr hB) with ⟨p, hp, hmem⟩
  rw [hp]
  exact hmem

private theorem length_filter_lt_of_mem {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l) (hpx : p x = false) : (l.filter p).length < l.length := by
  induction l with
  | nil => cases hx
  | cons a r ih =>
    simp only [List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp hx with rfl | hr
    · rw [hpx]; simp only [Bool.false_eq_true, ↓reduceIte]
      have := List.length_filter_le p r; omega
    · have hlt := ih hr
      by_cases hpa : p a = true
      · simp only [hpa, ↓reduceIte, List.length_cons]; omega
      · simp only [hpa, Bool.false_eq_true, ↓reduceIte]; omega

private theorem length_put_le (a : Monomial) (B : List Monomial) :
    (put a B).length ≤ B.length + 1 := by
  unfold put; split
  · omega
  · simp only [List.length_cons]; have := List.length_filter_le (fun x => !ble x a) B; omega

theorem length_absorb_le (a : Monomial) (B : List Monomial) (hB : B.length ≤ Monomial.room) :
    (absorb a B).length ≤ Monomial.room := by
  unfold absorb
  split
  · rename_i hcond
    rcases Bool.or_eq_true_iff.mp hcond with hlt | hany
    · have hlt' : B.length < Monomial.room := by simpa using hlt
      have := length_put_le a B; omega
    · unfold put
      have hor : (a.all (fun x => decide (x.deg = 0)) || B.any (ble a)) = true := by
        simp [hany]
      rw [hor]; simp [hB]
  · rename_i hnot
    have hge : Monomial.room ≤ B.length := by
      by_contra hlt
      have h1 : decide (B.length < Monomial.room) = true := decide_eq_true_eq.mpr (Nat.lt_of_not_ge hlt)
      exact hnot (by simp [h1])
    have hne : B ≠ [] := by intro he; subst he; simp [Monomial.room] at hge
    have hc : closest a B ∈ B := closest_mem a hne
    have hble : ble (closest a B) (join max a (closest a B)) = true := ble_join_max_right a (closest a B)
    unfold put
    split
    · exact hB
    · simp only [List.length_cons]
      have hlt := length_filter_lt_of_mem (p := fun x => !ble x (join max a (closest a B))) hc (by simp [hble])
      omega

private theorem length_foldr_absorb_le (A B : List Monomial) (hB : B.length ≤ Monomial.room) :
    (A.foldr absorb B).length ≤ Monomial.room := by
  induction A with
  | nil => exact hB
  | cons a r ih => exact length_absorb_le a _ ih

theorem length_prune_le_256 (A : List Monomial) : (prune A).length ≤ 256 :=
  length_foldr_absorb_le (sorted A) [] (by simp [Monomial.room])

theorem length_union_le_256 (A B : List Monomial) : (union A B).length ≤ 256 := by
  unfold union
  generalize hC : (if A.length ≤ B.length then A.foldr put B else B.foldr put A) = C
  dsimp only
  split
  · rename_i hle; exact hle
  · rename_i hgt
    have hhigh_len : ((sorted C).splitAt (C.length - Monomial.room)).2.length ≤ Monomial.room := by
      simp only [List.splitAt_eq, List.length_drop]
      have hslen : (sorted C).length = C.length := by
        unfold sorted; simp [List.length_mergeSort]
      unfold Monomial.room; omega
    exact length_foldr_absorb_le _ _ hhigh_len

theorem length_products_le_256 (A B : List Monomial) :
    (products A B).length ≤ Max.max (Max.max A.length B.length) 256 := by
  unfold products
  split
  · omega
  · split
    · omega
    · have := length_prune_le_256 (A.flatMap fun a => B.map (join (· + ·) a)); omega

/-! ## 2. Exact Width & Degree Lemmas for `Tier.parts` and `Tier.powers` -/

private theorem parts_shape : ∀ a : Monomial,
    (Tier.parts a).length ≤ a.length ∧
    ∀ m ∈ Tier.parts a, m.length ≤ a.length ∧ ∀ y ∈ m, y.deg ≤ 1
  | [] => ⟨by simp [Tier.parts], fun _ h => by simp [Tier.parts] at h⟩
  | [t] => by
    unfold Tier.parts; split
    · exact ⟨by simp, fun _ h => by cases h⟩
    · refine ⟨by simp, fun m hm => ?_⟩
      simp only [List.mem_singleton] at hm; subst hm
      refine ⟨by simp, fun y hy => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy; decide
  | a :: b :: r => by
    have ih := parts_shape (b :: r)
    unfold Tier.parts
    refine ⟨?_, fun m hm => ?_⟩
    · rw [List.length_append, List.length_map]
      have h1 := ih.1
      split <;> simp only [List.length_nil, List.length_cons] at h1 ⊢ <;> omega
    · rcases List.mem_append.mp hm with h1 | h2
      · split at h1
        · cases h1
        · simp only [List.mem_singleton] at h1; subst h1
          refine ⟨by simp, fun y hy => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> decide
      · rcases List.mem_map.mp h2 with ⟨m', hm', rfl⟩
        let ⟨hml, hmd⟩ := ih.2 m' hm'
        refine ⟨by simp only [List.length_cons] at hml ⊢; omega, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · decide
        · exact hmd y hy'

private theorem powers_shape_tight (e : Power) (a : Monomial) {w d : ℕ} (ha : MonoLe a w d) :
    (Tier.powers e a).length ≤ Max.max w 1 ∧
    ∀ m ∈ Tier.powers e a, MonoLe m w (e.lin * d + e.log) := by
  unfold Tier.powers
  split
  · rename_i hlin
    have hp := parts_shape a
    refine ⟨by rw [List.length_map]; have := ha.1; omega, fun m hm => ?_⟩
    rcases List.mem_map.mp hm with ⟨m', hm', rfl⟩
    let ⟨hml, hmd⟩ := hp.2 m' hm'
    refine ⟨by rw [List.length_map]; exact le_trans hml ha.1, fun y hy => ?_⟩
    rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
    have hz1 := hmd z hz
    have htd : (z.times e.log).deg = z.deg * e.log := by
      unfold Power.times Power.deg; dsimp only; ring
    rw [htd]
    have : z.deg * e.log ≤ 1 * e.log := Nat.mul_le_mul_right e.log hz1
    omega
  · refine ⟨by simp, fun m hm => ?_⟩
    simp only [List.mem_singleton] at hm; subst hm
    refine ⟨by rw [List.length_map]; exact ha.1, fun y hy => ?_⟩
    rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
    have hzd := ha.2 z hz
    split
    · change (0 : Power).deg ≤ _; rw [Power.deg_zero]; exact Nat.zero_le _
    · have hadd : (z.times e.lin + ⟨0, e.log⟩).deg = z.deg * e.lin + e.log := by
        unfold Power.times Power.deg; change (z.lin * e.lin + 0) + (z.log * e.lin + e.log) = (z.lin + z.log) * e.lin + e.log; ring
      rw [hadd]
      have : z.deg * e.lin ≤ d * e.lin := Nat.mul_le_mul_right e.lin hzd
      have : d * e.lin = e.lin * d := Nat.mul_comm d e.lin
      omega

/-! ## 3. `TightListLe` and `TightPolLe` (Per-Tier `monos ≤ m`, `tiers ≤ n`) -/

/-- Tight list-of-tiers invariant: bounds length, per-tier factor bits, per-tier monomial count, and monomial shape. -/
def TightListLe (l : List Tier) (b w d m n : ℕ) : Prop :=
  l.length ≤ n ∧
  ∀ t ∈ l, t.factor.bits ≤ b ∧ t.monos.length ≤ m ∧ ∀ a ∈ t.monos, MonoLe a w d

/-- Tight `Pol` invariant using `PolSummary` (`s.count` bounds per-tier `t.monos.length`, `s.tiers` bounds `P.tiers.length`). -/
def TightPolLe (P : Pol) (s : PolSummary) : Prop :=
  TightListLe P.tiers s.bits s.width s.maxDeg s.count s.tiers

theorem TightListLe.mono {l : List Tier} {b₁ b₂ w₁ w₂ d₁ d₂ m₁ m₂ n₁ n₂ : ℕ}
    (h : TightListLe l b₁ w₁ d₁ m₁ n₁)
    (hb : b₁ ≤ b₂) (hw : w₁ ≤ w₂) (hd : d₁ ≤ d₂) (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    TightListLe l b₂ w₂ d₂ m₂ n₂ :=
  ⟨le_trans h.1 hn, fun t ht =>
    let ⟨htb, htl, htm⟩ := h.2 t ht
    ⟨le_trans htb hb, le_trans htl hm, fun a ha =>
      let ⟨haw, had⟩ := htm a ha
      ⟨le_trans haw hw, fun e he => le_trans (had e he) hd⟩⟩⟩

theorem TightPolLe.mono {P : Pol} {s₁ s₂ : PolSummary} (h : TightPolLe P s₁)
    (hb : s₁.bits ≤ s₂.bits) (hw : s₁.width ≤ s₂.width) (hd : s₁.maxDeg ≤ s₂.maxDeg)
    (hm : s₁.count ≤ s₂.count) (hn : s₁.tiers ≤ s₂.tiers) :
    TightPolLe P s₂ :=
  TightListLe.mono h hb hw hd hm hn

theorem TightPolLe.toPolLe {P : Pol} {s : PolSummary} (h : TightPolLe P s) : PolLe P s := h

theorem TightPolLe.flat_bits_le {P : Pol} {s : PolSummary} (h : TightPolLe P s) :
    P.flat.bits ≤ s.bits + 3 * s.tiers :=
  h.toPolLe.flat_bits_le

theorem TightPolLe.flat_deg_le {P : Pol} {s : PolSummary} (h : TightPolLe P s) :
    P.flat.deg ≤ s.width * s.maxDeg :=
  h.toPolLe.flat_deg_le

/-! ## 4. Exact Tight Bounds for `Pol.put`, `Pol.join`, and `Pol.sum` -/

theorem tight_cede (P Q : Tier) {b w d m : ℕ}
    (hP : P.factor.bits ≤ b ∧ P.monos.length ≤ m ∧ ∀ a ∈ P.monos, MonoLe a w d)
    (hQ : Q.factor.bits ≤ b ∧ Q.monos.length ≤ m ∧ ∀ a ∈ Q.monos, MonoLe a w d) :
    (P.cede Q).1.factor.bits ≤ b + 3 ∧ (P.cede Q).1.monos.length ≤ m ∧
    (P.cede Q).2.factor.bits ≤ b + 3 ∧ (P.cede Q).2.monos.length ≤ m ∧
    (∀ a ∈ (P.cede Q).1.monos, MonoLe a w d) ∧
    (∀ a ∈ (P.cede Q).2.monos, MonoLe a w d) := by
  have hm := mono_cede_le hP.2.2 hQ.2.2
  have hb1 : (P.cede Q).1.factor.bits ≤ b + 3 := by
    unfold Tier.cede; dsimp only; split <;> dsimp only <;> omega
  have hb2 : (P.cede Q).2.factor.bits ≤ b + 3 := by
    unfold Tier.cede; dsimp only; split
    · dsimp only; omega
    · dsimp only; have := factor_bits_add_le Q.factor P.factor; omega
  have hl1 : (P.cede Q).1.monos.length ≤ m := by
    unfold Tier.cede; dsimp only; split
    · dsimp only; exact hP.2.1
    · dsimp only; exact le_trans (List.length_filter_le _ _) hP.2.1
  have hl2 : (P.cede Q).2.monos.length ≤ m := by
    unfold Tier.cede; dsimp only; split <;> dsimp only <;> exact hQ.2.1
  exact ⟨hb1, hl1, hb2, hl2, hm.1, hm.2⟩

theorem tight_put (θ : ℕ) : ∀ (l : List Tier) (t : Tier) (b w d m : ℕ),
    (t.factor.bits ≤ b ∧ t.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ t.monos, MonoLe a w d) →
    (∀ s ∈ l, s.factor.bits ≤ b ∧ s.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ s.monos, MonoLe a w d) →
    (Pol.put θ t l).length ≤ l.length + 1 ∧
    ∀ s ∈ Pol.put θ t l,
      s.factor.bits ≤ b + 3 * l.length ∧ s.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ s.monos, MonoLe a w d := by
  intro l
  induction l with
  | nil =>
    intro t b w d m ht _
    refine ⟨by simp [Pol.put], fun s hs => ?_⟩
    simp only [Pol.put, List.mem_singleton] at hs; subst hs
    exact ⟨by omega, ht.2.1, ht.2.2⟩
  | cons s r ih =>
    intro t b w d m ht hsr
    have hs := hsr s (List.mem_cons_self ..)
    have hr := fun x hx => hsr x (List.mem_cons_of_mem s hx)
    simp only [Pol.put]
    split
    · have hadd_b : (s.add t).factor.bits ≤ b + 3 :=
        le_trans (factor_bits_add_le s.factor t.factor) (by omega)
      have hadd_m := mono_union_le hs.2.2 ht.2.2
      have hadd_l : (s.add t).monos.length ≤ Max.max m 256 :=
        le_trans (length_union_le_256 s.monos t.monos) (le_max_right _ _)
      refine ⟨by simp, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact ⟨by simp only [List.length_cons]; omega, hadd_l, hadd_m.2⟩
      · have hx' := hr x hxr
        exact ⟨by simp only [List.length_cons]; omega, hx'.2.1, hx'.2.2⟩
    · set p := if s.bits ≤ t.bits then s.cede t else (t.cede s).swap
      have hp : p.1.factor.bits ≤ b + 3 ∧ p.1.monos.length ≤ Max.max m 256 ∧
          p.2.factor.bits ≤ b + 3 ∧ p.2.monos.length ≤ Max.max m 256 ∧
          (∀ a ∈ p.1.monos, MonoLe a w d) ∧ (∀ a ∈ p.2.monos, MonoLe a w d) := by
        unfold p; split
        · exact tight_cede s t hs ht
        · have hts := tight_cede t s ht hs
          simp only [Prod.fst_swap, Prod.snd_swap]
          exact ⟨hts.2.2.1, hts.2.2.2.1, hts.1, hts.2.1, hts.2.2.2.2.2, hts.2.2.2.2.1⟩
      have hr' : ∀ x ∈ r, x.factor.bits ≤ b + 3 ∧ x.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ x.monos, MonoLe a w d :=
        fun x hx => let ⟨hxb, hxl, hxm⟩ := hr x hx; ⟨by omega, hxl, hxm⟩
      have hrec := ih p.2 (b + 3) w d m ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2⟩ hr'
      refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact ⟨by simp only [List.length_cons]; omega, hp.2.1, hp.2.2.2.2.1⟩
      · have hx' := hrec.2 x hxr
        exact ⟨by simp only [List.length_cons]; omega, hx'.2.1, hx'.2.2⟩

theorem tight_foldr_put (θ : ℕ) : ∀ (l : List Tier) (b w d m : ℕ),
    (∀ s ∈ l, s.factor.bits ≤ b ∧ s.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ s.monos, MonoLe a w d) →
    (l.foldr (Pol.put θ) []).length ≤ l.length ∧
    ∀ s ∈ l.foldr (Pol.put θ) [],
      s.factor.bits ≤ b + 3 * (l.length * l.length) ∧ s.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ s.monos, MonoLe a w d := by
  intro l
  induction l with
  | nil => intro b w d m _; exact ⟨by simp, fun _ h => by cases h⟩
  | cons t r ih =>
    intro b w d m htr
    have ht := htr t (List.mem_cons_self ..)
    have hr := fun x hx => htr x (List.mem_cons_of_mem t hx)
    have hrec := ih b w d m hr
    set b' := b + 3 * (r.length * r.length)
    have ht' : t.factor.bits ≤ b' ∧ t.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ t.monos, MonoLe a w d :=
      ⟨by omega, ht.2.1, ht.2.2⟩
    have hput := tight_put θ (r.foldr (Pol.put θ) []) t b' w d m ht' hrec.2
    refine ⟨by simp only [List.foldr_cons, List.length_cons]; omega, fun s hs => ?_⟩
    have h1 := hput.2 s hs
    have hlen : (r.foldr (Pol.put θ) []).length ≤ r.length := hrec.1
    refine ⟨?_, h1.2.1, h1.2.2⟩
    simp only [List.length_cons]
    have hmul : r.length * r.length + r.length ≤ (r.length + 1) * (r.length + 1) := by nlinarith
    omega

theorem tight_foldr_add : ∀ (l : List Tier) (b w d : ℕ),
    (∀ s ∈ l, s.factor.bits ≤ b ∧ ∀ a ∈ s.monos, MonoLe a w d) →
    (l.foldr Tier.add ⟨1, []⟩).factor.bits ≤ b + 3 * l.length ∧
    (l.foldr Tier.add ⟨1, []⟩).monos.length ≤ 256 ∧
    ∀ a ∈ (l.foldr Tier.add ⟨1, []⟩).monos, MonoLe a w d := by
  intro l
  induction l with
  | nil =>
    intro b w d _
    have h1 : (1 : Factor).bits = 0 := by decide
    exact ⟨by simp [h1], by simp, fun _ h => by cases h⟩
  | cons t r ih =>
    intro b w d htr
    have ht := htr t (List.mem_cons_self ..)
    have hr := ih b w d (fun x hx => htr x (List.mem_cons_of_mem t hx))
    have hadd_b := factor_bits_add_le t.factor (r.foldr Tier.add ⟨1, []⟩).factor
    have hadd_m := mono_union_le ht.2 hr.2.2
    refine ⟨by simp only [List.foldr_cons, Tier.add, List.length_cons]; omega,
      length_union_le_256 t.monos _, hadd_m.2⟩

theorem tight_join : ∀ (ts : List ℕ) (l : List Tier) (b w d m n : ℕ),
    TightListLe l b w d (Max.max m 256) n →
    TightListLe (Pol.join l ts) (b + 3 * ts.length * (n * n) + 3 * n) w d (Max.max m 256) 3 := by
  intro ts
  induction ts with
  | nil =>
    intro l b w d m n hl
    have hf := tight_foldr_add l b w d (fun t ht => ⟨(hl.2 t ht).1, (hl.2 t ht).2.2⟩)
    refine ⟨by simp [Pol.join], fun s hs => ?_⟩
    simp only [Pol.join, List.mem_singleton] at hs; subst hs
    exact ⟨by have := hl.1; simp only [List.length_nil]; omega, le_trans hf.2.1 (le_max_right _ _), hf.2.2⟩
  | cons θ r ih =>
    intro l b w d m n hl
    simp only [Pol.join]
    have hp := tight_foldr_put θ l b w d m hl.2
    set l' := l.foldr (Pol.put θ) []
    have hlen_le : l'.length ≤ n := le_trans hp.1 hl.1
    have hsq : l.length * l.length ≤ n * n := Nat.mul_le_mul hl.1 hl.1
    have hl' : TightListLe l' (b + 3 * (n * n)) w d (Max.max m 256) n :=
      ⟨hlen_le, fun s hs => let ⟨hb, hl0, hm⟩ := hp.2 s hs; ⟨by omega, hl0, hm⟩⟩
    split
    · rename_i hle3
      refine ⟨hle3, fun s hs => ?_⟩
      let ⟨hb, hl0, hm⟩ := hl'.2 s hs
      refine ⟨?_, hl0, hm⟩
      simp only [List.length_cons]
      have : 3 * (n * n) ≤ 3 * (r.length + 1) * (n * n) := by nlinarith
      omega
    · have hrec := ih l' (b + 3 * (n * n)) w d m n hl'
      refine TightListLe.mono hrec ?_ (le_refl _) (le_refl _) (le_refl _) (le_refl _)
      simp only [List.length_cons]; nlinarith

/-- Every `Pol.sum l` has `tiers ≤ 3`, per-tier `monos ≤ max m 256`, and additive `bits`. -/
theorem TightPolLe.of_sum {l : List Tier} {b w d m n : ℕ} (hl : TightListLe l b w d m n) :
    TightPolLe (Pol.sum l) ⟨b + 15 * (n * n) + 3 * n, w, d, Max.max m 256, 3⟩ := by
  have hl' : TightListLe l b w d (Max.max m 256) n :=
    hl.mono (le_refl _) (le_refl _) (le_refl _) (le_max_left _ _) (le_refl _)
  have h1 : (1 : Factor).bits = 0 := by decide
  have hnilCase : TightPolLe (Pol.one 1 []) ⟨b + 15 * (n * n) + 3 * n, w, d, Max.max m 256, 3⟩ := by
    refine ⟨by simp [Pol.tiers, Pol.one], fun s hs => ?_⟩
    simp only [Pol.tiers, Pol.one, List.mem_singleton] at hs; subst hs
    exact ⟨by dsimp only; omega, by simp, fun _ h => by cases h⟩
  cases l with
  | nil =>
    have hj := tight_join [1, 2, 4, 16, 256] [] b w d m n hl'
    change TightPolLe (match Pol.join [] [1, 2, 4, 16, 256] with | [] => Pol.one 1 [] | t :: r => ⟨t, r⟩) _
    cases hjeq : Pol.join [] [1, 2, 4, 16, 256] with
    | nil => exact hnilCase
    | cons t r =>
      rw [hjeq] at hj
      exact TightListLe.mono hj (by dsimp only; simp only [List.length_cons, List.length_nil]; omega)
        (le_refl _) (le_refl _) (le_refl _) (le_refl _)
  | cons t₀ r₀ =>
    cases r₀ with
    | nil =>
      change TightPolLe ⟨t₀, []⟩ _
      refine ⟨by simp [Pol.tiers], fun s hs => ?_⟩
      let ⟨hb, hl0, hm⟩ := hl'.2 s hs
      exact ⟨by dsimp only; omega, hl0, hm⟩
    | cons t₁ r₁ =>
      have hj := tight_join [1, 2, 4, 16, 256] (t₀ :: t₁ :: r₁) b w d m n hl'
      change TightPolLe (match Pol.join (t₀ :: t₁ :: r₁) [1, 2, 4, 16, 256] with | [] => Pol.one 1 [] | t :: r => ⟨t, r⟩) _
      cases hjeq : Pol.join (t₀ :: t₁ :: r₁) [1, 2, 4, 16, 256] with
      | nil => exact hnilCase
      | cons t r =>
        rw [hjeq] at hj
        exact TightListLe.mono hj (by dsimp only; simp only [List.length_cons, List.length_nil]; omega)
          (le_refl _) (le_refl _) (le_refl _) (le_refl _)

/-! ## 5. Side-Condition-Free Cap Functions and Transfer Lemmas -/

@[reducible] def sumBits (b n : ℕ) : ℕ := b + 15 * (n * n) + 3 * n

@[reducible] def tAddCap (s t : PolSummary) : PolSummary :=
  ⟨sumBits (Max.max s.bits t.bits) (s.tiers + t.tiers),
   Max.max s.width t.width, Max.max s.maxDeg t.maxDeg,
   Max.max (Max.max s.count t.count) 256, 3⟩

theorem TightPolLe.of_add {P Q : Pol} {s t : PolSummary}
    (hP : TightPolLe P s) (hQ : TightPolLe Q t) :
    TightPolLe (P.add Q) (tAddCap s t) := by
  have hl : TightListLe (P.tiers ++ Q.tiers)
      (Max.max s.bits t.bits) (Max.max s.width t.width) (Max.max s.maxDeg t.maxDeg)
      (Max.max s.count t.count) (s.tiers + t.tiers) := by
    refine ⟨by simp only [List.length_append]; exact Nat.add_le_add hP.1 hQ.1, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hxP | hxQ
    · let ⟨hb, hlen, hm⟩ := hP.2 x hxP
      exact ⟨le_trans hb (le_max_left _ _), le_trans hlen (le_max_left _ _), fun a ha =>
        let ⟨hw, hd⟩ := hm a ha
        ⟨le_trans hw (le_max_left _ _), fun e he => le_trans (hd e he) (le_max_left _ _)⟩⟩
    · let ⟨hb, hlen, hm⟩ := hQ.2 x hxQ
      exact ⟨le_trans hb (le_max_right _ _), le_trans hlen (le_max_right _ _), fun a ha =>
        let ⟨hw, hd⟩ := hm a ha
        ⟨le_trans hw (le_max_right _ _), fun e he => le_trans (hd e he) (le_max_right _ _)⟩⟩
  exact TightPolLe.of_sum hl

private theorem tight_pair : ∀ (l₂ l₁ : List Tier) (b w d m : ℕ),
    (∀ t ∈ l₁, t.factor.bits ≤ b ∧ t.monos.length ≤ m ∧ ∀ a ∈ t.monos, MonoLe a w d) →
    (∀ t ∈ l₂, t.factor.bits ≤ b ∧ t.monos.length ≤ m ∧ ∀ a ∈ t.monos, MonoLe a w d) →
    (Pol.pair l₁ l₂).length ≤ l₁.length + l₂.length ∧
    ∀ t ∈ Pol.pair l₁ l₂,
      t.factor.bits ≤ b + 2 ∧ t.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ t.monos, MonoLe a w d := by
  intro l₂
  induction l₂ with
  | nil =>
    intro l₁ b w d m h₁ _
    exact ⟨by simp [Pol.pair],
      fun t ht => let ⟨hb, hlen, hm⟩ := h₁ t ht; ⟨by omega, le_trans hlen (le_max_left _ _), hm⟩⟩
  | cons t r ih =>
    intro l₁ b w d m h₁ h₂
    have ht := h₂ t (List.mem_cons_self ..)
    have hr := fun x hx => h₂ x (List.mem_cons_of_mem t hx)
    rw [Pol.pair_equation]
    cases hfind : l₁.find? (Pol.near 1 t) with
    | none =>
      have hrec := ih l₁ b w d m h₁ hr
      refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact ⟨by omega, le_trans ht.2.1 (le_max_left _ _), ht.2.2⟩
      · exact hrec.2 x hxr
    | some s =>
      have hs_mem : s ∈ l₁ := List.mem_of_find?_eq_some hfind
      have hs := h₁ s hs_mem
      have h1_er : ∀ x ∈ l₁.erase s, x.factor.bits ≤ b ∧ x.monos.length ≤ m ∧ ∀ a ∈ x.monos, MonoLe a w d :=
        fun x hx => h₁ x (List.mem_of_mem_erase hx)
      have hrec := ih (l₁.erase s) b w d m h1_er hr
      have hmax_b : (s.max t).factor.bits ≤ b + 2 :=
        le_trans (factor_bits_max_le s.factor t.factor) (by omega)
      have hmax_m := mono_union_le hs.2.2 ht.2.2
      have her_len : (l₁.erase s).length ≤ l₁.length := List.length_erase_le
      refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact ⟨hmax_b, le_trans (length_union_le_256 s.monos t.monos) (le_max_right _ _), hmax_m.2⟩
      · exact hrec.2 x hxr

@[reducible] def tMaxCap (s t : PolSummary) : PolSummary :=
  ⟨sumBits (Max.max s.bits t.bits + 2) (s.tiers + t.tiers),
   Max.max s.width t.width, Max.max s.maxDeg t.maxDeg,
   Max.max (Max.max s.count t.count) 256, 3⟩

theorem TightPolLe.of_max {P Q : Pol} {s t : PolSummary}
    (hP : TightPolLe P s) (hQ : TightPolLe Q t) :
    TightPolLe (P.max Q) (tMaxCap s t) := by
  let b := Max.max s.bits t.bits
  let w := Max.max s.width t.width
  let d := Max.max s.maxDeg t.maxDeg
  let m := Max.max s.count t.count
  have hP' : ∀ x ∈ P.tiers, x.factor.bits ≤ b ∧ x.monos.length ≤ m ∧ ∀ a ∈ x.monos, MonoLe a w d := fun x hx =>
    let ⟨hb, hlen, hm⟩ := hP.2 x hx
    ⟨le_trans hb (le_max_left _ _), le_trans hlen (le_max_left _ _), fun a ha =>
      let ⟨hw, hd⟩ := hm a ha
      ⟨le_trans hw (le_max_left _ _), fun e he => le_trans (hd e he) (le_max_left _ _)⟩⟩
  have hQ' : ∀ x ∈ Q.tiers, x.factor.bits ≤ b ∧ x.monos.length ≤ m ∧ ∀ a ∈ x.monos, MonoLe a w d := fun x hx =>
    let ⟨hb, hlen, hm⟩ := hQ.2 x hx
    ⟨le_trans hb (le_max_right _ _), le_trans hlen (le_max_right _ _), fun a ha =>
      let ⟨hw, hd⟩ := hm a ha
      ⟨le_trans hw (le_max_right _ _), fun e he => le_trans (hd e he) (le_max_right _ _)⟩⟩
  have hp := tight_pair Q.tiers P.tiers b w d m hP' hQ'
  have hl : TightListLe (Pol.pair P.tiers Q.tiers) (b + 2) w d (Max.max m 256) (s.tiers + t.tiers) :=
    ⟨le_trans hp.1 (Nat.add_le_add hP.1 hQ.1), hp.2⟩
  exact (TightPolLe.of_sum hl).mono (le_refl _) (le_refl _) (le_refl _) (by dsimp only [tMaxCap]; omega) (le_refl _)

@[reducible] def tMulCap (s t : PolSummary) : PolSummary :=
  ⟨sumBits (s.bits + t.bits + 2) (s.tiers * t.tiers),
   Max.max s.width t.width, s.maxDeg + t.maxDeg,
   Max.max (Max.max s.count t.count) 256, 3⟩

theorem TightPolLe.of_mul {P Q : Pol} {s t : PolSummary}
    (hP : TightPolLe P s) (hQ : TightPolLe Q t) :
    TightPolLe (P.mul Q) (tMulCap s t) := by
  have hl : TightListLe (P.tiers.flatMap fun x => Q.tiers.map x.mul)
      (s.bits + t.bits + 2) (Max.max s.width t.width) (s.maxDeg + t.maxDeg)
      (Max.max (Max.max s.count t.count) 256) (s.tiers * t.tiers) := by
    refine ⟨?_, fun x hx => ?_⟩
    · exact le_trans (length_flatMap_le P.tiers (fun a => Q.tiers.map a.mul) t.tiers
        (fun a _ => by rw [List.length_map]; exact hQ.1)) (Nat.mul_le_mul_right _ hP.1)
    · rcases List.mem_flatMap.mp hx with ⟨a, ha, hx'⟩
      rcases List.mem_map.mp hx' with ⟨b, hb, rfl⟩
      let ⟨hab, hal, ham⟩ := hP.2 a ha
      let ⟨hbb, hbl, hbm⟩ := hQ.2 b hb
      have hmb := factor_bits_mul_le a.factor b.factor
      have hpl := length_products_le_256 a.monos b.monos
      have hmm := mono_products_le (w := Max.max s.width t.width) (d := s.maxDeg + t.maxDeg)
        ham hbm (le_refl _) (le_refl _)
      exact ⟨by simp only [Tier.mul]; omega, by simp only [Tier.mul]; omega, hmm.2⟩
  exact (TightPolLe.of_sum hl).mono (le_refl _) (le_refl _) (le_refl _) (by dsimp only [tMulCap]; omega) (le_refl _)

theorem TightPolLe.of_min {P Q : Pol} {s t : PolSummary}
    (hP : TightPolLe P s) (hQ : TightPolLe Q t) :
    TightPolLe (P.min Q) (PolSummary.max s t) := by
  unfold Pol.min
  split
  · exact hP.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  · exact hQ.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

theorem TightPolLe.of_ite {c : Prop} [Decidable c] {P Q : Pol} {s t : PolSummary}
    (hP : TightPolLe P s) (hQ : TightPolLe Q t) :
    TightPolLe (if c then P else Q) (PolSummary.max s t) := by
  split
  · exact hP.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  · exact hQ.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

theorem TightPolLe.of_one {c : Factor} {A : List Monomial} {b w d m : ℕ}
    (hb : c.bits ≤ b) (hm : A.length ≤ m) (hA : ∀ a ∈ A, MonoLe a w d) :
    TightPolLe (Pol.one c A) ⟨b, w, d, m, 1⟩ := by
  refine ⟨by simp [Pol.tiers, Pol.one], fun t ht => ?_⟩
  simp only [Pol.tiers, Pol.one, List.mem_singleton] at ht; subst ht
  exact ⟨hb, hm, hA⟩

@[reducible] def tShiftCap (s : PolSummary) : PolSummary :=
  ⟨s.bits, s.width + 1, s.maxDeg, s.count, s.tiers⟩

private theorem power_zero_deg' : (0 : Power).deg = 0 := rfl
private theorem power_one_deg' : (1 : Power).deg = 1 := rfl

theorem TightPolLe.of_shift {P : Pol} {s : PolSummary} (hP : TightPolLe P s) :
    TightPolLe P.shift (tShiftCap s) := by
  have htiers : P.shift.tiers = P.tiers.map Tier.shift := rfl
  refine ⟨by rw [htiers, List.length_map]; exact hP.1, fun t ht => ?_⟩
  rw [htiers] at ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  let ⟨hxb, hxl, hxm⟩ := hP.2 x hx
  refine ⟨hxb, by simp [Tier.shift, hxl], fun a ha => ?_⟩
  rcases List.mem_map.mp ha with ⟨m, hm, rfl⟩
  let ⟨hmw, hmd⟩ := hxm m hm
  refine ⟨by simp only [List.length_cons]; omega, fun e he => ?_⟩
  rcases List.mem_cons.mp he with rfl | hem
  · rw [power_zero_deg']; exact Nat.zero_le _
  · exact hmd e hem

theorem tight_alone {P : Pol} {s : PolSummary} (hP : TightPolLe P s) :
    TightListLe P.alone (s.bits + s.tiers.size + 2) s.width s.maxDeg s.count s.tiers := by
  unfold Pol.alone
  refine ⟨by rw [List.length_map]; exact hP.1, fun t ht => ?_⟩
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  let ⟨hxb, hxl, hxm⟩ := hP.2 x hx
  have hmul := factor_bits_mul_le x.factor (Factor.above P.tiers.length 0)
  have hab := factor_bits_above_le P.tiers.length 0
  have hsz : P.tiers.length.size ≤ s.tiers.size := Nat.size_le_size hP.1
  have hprod : products x.monos [] = x.monos := by
    unfold products; cases x.monos <;> simp
  refine ⟨by simp only [Tier.mul]; omega, by simp only [Tier.mul, hprod]; exact hxl, by simp only [Tier.mul, hprod]; exact hxm⟩

@[reducible] def tPowCap (s : PolSummary) (c : ℕ) : PolSummary :=
  ⟨sumBits (c * (s.bits + s.tiers.size + 8) + 2) s.tiers,
   s.width, c * s.maxDeg, Max.max s.count 256, Max.max s.tiers 3⟩

theorem TightPolLe.of_pow {P : Pol} {s : PolSummary} (hP : TightPolLe P s) (c : ℕ) :
    TightPolLe (P.pow c) (tPowCap s c) := by
  unfold Pol.pow
  split
  · subst ‹c = 1›
    exact hP.mono (by dsimp only [tPowCap, sumBits]; omega) (le_refl _) (by dsimp only [tPowCap]; omega)
      (le_max_left _ _) (le_max_left _ _)
  · have hal := tight_alone hP
    have hmap : TightListLe (P.alone.map (·.pow c))
        (c * (s.bits + s.tiers.size + 8) + 2) s.width (c * s.maxDeg) s.count s.tiers := by
      refine ⟨by rw [List.length_map]; exact hal.1, fun t ht => ?_⟩
      rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
      let ⟨hxb, hxl, hxm⟩ := hal.2 x hx
      have hfb := factor_bits_pow_le x.factor c
      have hmul : c * (x.factor.bits + 6) ≤ c * (s.bits + s.tiers.size + 8) :=
        Nat.mul_le_mul_left c (by omega)
      refine ⟨by simp only [Tier.pow]; omega, ?_, fun a ha => ?_⟩
      · simp only [Tier.pow]; split <;> simp [hxl]
      · simp only [Tier.pow] at ha
        split at ha
        · cases ha
        · rcases List.mem_map.mp ha with ⟨m, hm, rfl⟩
          let ⟨hmw, hmd⟩ := hxm m hm
          refine ⟨by rw [List.length_map]; exact hmw, fun e he => ?_⟩
          rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
          have hpd := hmd p hp
          have htimes : (p.times c).deg = c * p.deg := by
            unfold Power.times Power.deg; dsimp only; ring
          rw [htimes]
          exact Nat.mul_le_mul_left c hpd
    exact (TightPolLe.of_sum hmap).mono (le_refl _) (le_refl _) (le_refl _) (le_refl _) (le_max_right _ _)

@[reducible] def tPowerBits (s : PolSummary) (e : Power) : ℕ :=
  let b1 := s.bits + s.tiers.size + 2
  let w1 := Max.max s.width 1
  e.lin * (b1 + 6) + 2 + (e.log * ((b1 + Max.max (w1 * s.maxDeg) 1).size + 6) + 2) + 2

private theorem nodup_put {a : Monomial} {B : List Monomial} (hB : B.Nodup) : (put a B).Nodup := by
  unfold put
  split
  · exact hB
  · rename_i hnot
    refine List.nodup_cons.mpr ⟨?_, hB.filter _⟩
    intro ha
    have haB : a ∈ B := (List.mem_filter.mp ha).1
    have hany : B.any (ble a) = true := List.any_eq_true.mpr ⟨a, haB, ble_refl a⟩
    exact hnot (by simp [hany])

private theorem nodup_maximal (A : List Monomial) : (maximal A).Nodup := by
  unfold maximal
  induction A with
  | nil => exact List.nodup_nil
  | cons a r ih => exact nodup_put ih

private theorem mem_put_subset {a : Monomial} {B : List Monomial} {m : Monomial}
    (hm : m ∈ put a B) : m = a ∨ m ∈ B := by
  unfold put at hm
  split at hm
  · exact Or.inr hm
  · rcases List.mem_cons.mp hm with rfl | hf
    · exact Or.inl rfl
    · exact Or.inr (List.mem_filter.mp hf).1

private theorem mem_maximal_subset {A : List Monomial} {m : Monomial} (hm : m ∈ maximal A) : m ∈ A := by
  unfold maximal at hm
  induction A with
  | nil => cases hm
  | cons a r ih =>
    rcases mem_put_subset hm with rfl | hr
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem a (ih hr)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {A U : List α}
    (hnd : A.Nodup) (hsub : ∀ x ∈ A, x ∈ U) : A.length ≤ U.length := by
  induction A generalizing U with
  | nil => simp
  | cons a r ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hr_nd⟩
    have haU : a ∈ U := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ r, x ∈ U.erase a := fun x hx =>
      List.mem_erase_of_ne (fun h => ha_not (by subst h; exact hx)) |>.mpr (hsub x (List.mem_cons_of_mem a hx))
    have hrec := ih hr_nd hsub'
    have her : (U.erase a).length + 1 = U.length := by
      rw [List.length_erase_of_mem haU]
      have : 0 < U.length := List.length_pos_of_mem haU
      omega
    simp only [List.length_cons]; omega

private def logPartPool (w k : ℕ) : List Monomial :=
  (List.range w).flatMap fun i =>
    [List.replicate i 0 ++ [Power.digits.times k], List.replicate i 0 ++ [Power.digits.times k, 0]]

private theorem length_logPartPool (w k : ℕ) : (logPartPool w k).length = 2 * w := by
  unfold logPartPool
  have aux : ∀ l : List ℕ, (l.flatMap fun i =>
      [List.replicate i 0 ++ [Power.digits.times k], List.replicate i 0 ++ [Power.digits.times k, 0]]).length =
      2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons x r ih => simp [List.flatMap_cons, ih]; omega
  rw [aux, List.length_range]

private theorem mem_parts_in_pool : ∀ (a : Monomial) (m : Monomial),
    m ∈ Tier.parts a → ∃ i < a.length, m = List.replicate i 0 ++ [Power.digits] ∨ m = List.replicate i 0 ++ [Power.digits, 0]
  | [], _, h => by simp [Tier.parts] at h
  | [t], m, hm => by
    unfold Tier.parts at hm
    split at hm
    · cases hm
    · simp only [List.mem_singleton] at hm; subst hm
      exact ⟨0, by simp, Or.inl rfl⟩
  | a :: b :: r, m, hm => by
    unfold Tier.parts at hm
    rcases List.mem_append.mp hm with h1 | h2
    · split at h1
      · cases h1
      · simp only [List.mem_singleton] at h1; subst h1
        exact ⟨0, by simp, Or.inr rfl⟩
    · rcases List.mem_map.mp h2 with ⟨m', hm', rfl⟩
      rcases mem_parts_in_pool (b :: r) m' hm' with ⟨i, hi, heq | heq⟩
      · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, Or.inl (by rw [heq, List.replicate_succ, List.cons_append])⟩
      · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, Or.inr (by rw [heq, List.replicate_succ, List.cons_append])⟩

private theorem mem_powers_zero_in_pool {a : Monomial} {w k : ℕ} (ha : a.length ≤ w)
    {m : Monomial} (hm : m ∈ (Tier.parts a).map (·.map (·.times k))) :
    m ∈ logPartPool w k := by
  rcases List.mem_map.mp hm with ⟨m', hm', rfl⟩
  rcases mem_parts_in_pool a m' hm' with ⟨i, hi, rfl | rfl⟩
  · have hzero : (0 : Power).times k = 0 := by unfold Power.times; change Power.mk (0 * k) (0 * k) = Power.mk 0 0; simp
    have hmap : (List.replicate i (0 : Power) ++ [Power.digits]).map (·.times k) =
        List.replicate i 0 ++ [Power.digits.times k] := by
      rw [List.map_append, List.map_replicate, hzero, List.map_cons, List.map_nil]
    rw [hmap]; unfold logPartPool
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (lt_of_lt_of_le hi ha), by simp⟩
  · have hzero : (0 : Power).times k = 0 := by unfold Power.times; change Power.mk (0 * k) (0 * k) = Power.mk 0 0; simp
    have hmap : (List.replicate i (0 : Power) ++ [Power.digits, 0]).map (·.times k) =
        List.replicate i 0 ++ [Power.digits.times k, 0] := by
      rw [List.map_append, List.map_replicate, hzero, List.map_cons, List.map_cons, List.map_nil, hzero]
    rw [hmap]; unfold logPartPool
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (lt_of_lt_of_le hi ha), by simp⟩

@[reducible] def tPowerCap (s : PolSummary) (e : Power) : PolSummary :=
  ⟨sumBits (tPowerBits s e) s.tiers,
   s.width,
   e.lin * s.maxDeg + e.log,
   Max.max (Max.max s.count (2 * s.width)) 256,
   Max.max s.tiers 3⟩

theorem TightPolLe.of_power {P : Pol} {s : PolSummary} (hP : TightPolLe P s) (e : Power) :
    TightPolLe (P.power e) (tPowerCap s e) := by
  unfold Pol.power
  split
  · have hpow := hP.of_pow e.lin
    refine hpow.mono ?_ (le_refl _) ?_ ?_ (le_refl _)
    · dsimp only [tPowCap, tPowerCap, sumBits, tPowerBits]
      have h8 : s.bits + s.tiers.size + 8 = s.bits + s.tiers.size + 2 + 6 := by omega
      rw [h8]; omega
    · dsimp only [tPowCap, tPowerCap]; omega
    · dsimp only [tPowCap, tPowerCap]; omega
  · have hal := tight_alone hP
    let b1 := s.bits + s.tiers.size + 2
    let w1 := Max.max s.width 1
    let d2 := e.lin * s.maxDeg + e.log
    let m2 := Max.max s.count (2 * s.width)
    have hmap : TightListLe (P.alone.map (·.power e)) (tPowerBits s e) s.width d2 m2 s.tiers := by
      refine ⟨by rw [List.length_map]; exact hal.1, fun t ht => ?_⟩
      rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
      let ⟨hxb, hxl, hxm⟩ := hal.2 x hx
      have hdeg_x : x.deg ≤ w1 * s.maxDeg := by
        unfold Tier.deg Tier.top
        have aux : ∀ A : List Monomial, (∀ a ∈ A, MonoLe a s.width s.maxDeg) →
            (A.map (·.sum.deg)).foldr Max.max 0 ≤ w1 * s.maxDeg := by
          intro A hA; induction A with
          | nil => simp
          | cons a r iha =>
            simp only [List.map_cons, List.foldr_cons]
            have ha := hA a (List.mem_cons_self ..)
            have hsum := sum_deg_le_of ha.2
            have : a.length ≤ w1 := le_trans ha.1 (le_max_left _ _)
            have : a.length * s.maxDeg ≤ w1 * s.maxDeg := Nat.mul_le_mul_right _ this
            have := iha (fun b hb => hA b (List.mem_cons_of_mem a hb))
            omega
        exact aux x.monos hxm
      have hfb1 := factor_bits_pow_le x.factor e.lin
      have hfb2 := factor_bits_pow_le (Factor.above (x.bits + Max.max x.deg 1) 0) e.log
      have hfa := factor_bits_above_le (x.bits + Max.max x.deg 1) 0
      have hsz : (x.bits + Max.max x.deg 1).size ≤ (b1 + Max.max (w1 * s.maxDeg) 1).size :=
        Nat.size_le_size (by unfold Tier.bits; omega)
      have hfm := factor_bits_mul_le (x.factor ^ e.lin)
        (Factor.above (x.bits + Max.max x.deg 1) 0 ^ e.log)
      have hmem : ∀ m ∈ x.monos.flatMap (Tier.powers e), MonoLe m s.width d2 := by
        intro m hm
        rcases List.mem_flatMap.mp hm with ⟨a, ha, hm'⟩
        exact (powers_shape_tight e a (hxm a ha)).2 m hm'
      have hmax := mono_maximal_le hmem
      have hmlen : (x.power e).monos.length ≤ m2 := by
        by_cases hlin0 : e.lin = 0
        · have hsub : ∀ m ∈ (x.power e).monos, m ∈ logPartPool s.width e.log := by
            intro m hm
            have hm' := mem_maximal_subset hm
            rcases List.mem_flatMap.mp hm' with ⟨a, ha, hma⟩
            unfold Tier.powers at hma
            rw [ite_eq_left hlin0] at hma
            exact mem_powers_zero_in_pool (hxm a ha).1 hma
          have hle := nodup_length_le_of_subset (nodup_maximal _) hsub
          rw [length_logPartPool] at hle
          exact le_trans hle (le_max_right _ _)
        · have hfl : (x.monos.flatMap (Tier.powers e)).length ≤ x.monos.length := by
            have := length_flatMap_le x.monos (Tier.powers e) 1 fun a _ => by
              unfold Tier.powers; rw [ite_eq_right hlin0]; simp
            omega
          exact le_trans (le_trans hmax.1 hfl) (le_trans hxl (le_max_left _ _))
      refine ⟨?_, hmlen, hmax.2⟩
      change (x.factor ^ e.lin * Factor.above (x.bits + Max.max x.deg 1) 0 ^ e.log).bits ≤ tPowerBits s e
      have hmul1 : e.lin * (x.factor.bits + 6) ≤ e.lin * (b1 + 6) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmul2 : e.log * ((Factor.above (x.bits + Max.max x.deg 1) 0).bits + 6) ≤
          e.log * ((b1 + Max.max (w1 * s.maxDeg) 1).size + 6) :=
        Nat.mul_le_mul_left _ (by omega)
      show (x.factor ^ e.lin * Factor.above (x.bits + Max.max x.deg 1) 0 ^ e.log).bits ≤
        e.lin * (b1 + 6) + 2 + (e.log * ((b1 + Max.max (w1 * s.maxDeg) 1).size + 6) + 2) + 2
      omega
    exact (TightPolLe.of_sum hmap).mono (le_refl _) (le_refl _) (le_refl _) (le_refl _) (le_max_right _ _)

theorem TightPolLe.of_power_le {P : Pol} {s : PolSummary} (hP : TightPolLe P s) {e : Power} {d : ℕ}
    (he : e.deg ≤ d) : TightPolLe (P.power e) (tPowerCap s ⟨d, d⟩) := by
  have hlin : e.lin ≤ d := by unfold Power.deg at he; omega
  have hlog : e.log ≤ d := by unfold Power.deg at he; omega
  refine (hP.of_power e).mono ?_ (le_refl _) ?_ (le_refl _) (le_refl _)
  · dsimp only [tPowerCap, sumBits, tPowerBits]
    have h1 := Nat.mul_le_mul_right (s.bits + s.tiers.size + 2 + 6) hlin
    have h2 := Nat.mul_le_mul_right ((s.bits + s.tiers.size + 2 + Max.max (Max.max s.width 1 * s.maxDeg) 1).size + 6) hlog
    omega
  · dsimp only [tPowerCap]
    have h1 := Nat.mul_le_mul_right s.maxDeg hlin
    omega

@[reducible] def tLgCap (s : PolSummary) : PolSummary := tPowerCap s Power.digits

theorem TightPolLe.of_lg {P : Pol} {s : PolSummary} (hP : TightPolLe P s) :
    TightPolLe P.lg (tLgCap s) :=
  hP.of_power Power.digits

/-! ## 6. `Pol.side`, `Pol.sumHead`, `Pol.collapse` -/

private theorem top_whole_le {t : Tier} {w d : ℕ} (ht : ∀ a ∈ t.monos, MonoLe a w d) :
    t.top Tier.whole ≤ d := by
  unfold Tier.top
  have aux : ∀ A : List Monomial, (∀ a ∈ A, MonoLe a w d) → (A.map Tier.whole).foldr Max.max 0 ≤ d := by
    intro A hA; induction A with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.foldr_cons]
      have ha := hA a (List.mem_cons_self ..)
      have hwa : Tier.whole a ≤ d := by
        cases a with
        | nil => simp [Tier.whole]
        | cons p pr =>
          cases pr with
          | nil => exact ha.2 p (List.mem_cons_self ..)
          | cons _ _ => simp [Tier.whole]
      have ihr := ih (fun b hb => hA b (List.mem_cons_of_mem a hb))
      omega
  exact aux t.monos ht

@[reducible] def tSideCap (s : PolSummary) : PolSummary :=
  ⟨s.bits + s.maxDeg + 2, s.width, s.maxDeg, 256, s.tiers⟩

theorem TightPolLe.of_side {f : Monomial → List Monomial} {P : Pol} {s : PolSummary}
    (hP : TightPolLe P s)
    (hf_mono : ∀ a, MonoLe a s.width s.maxDeg → ∀ b ∈ f a, MonoLe b s.width s.maxDeg) :
    TightPolLe (P.side f) (tSideCap s) := by
  have htiers : (P.side f).tiers = P.tiers.map (Tier.side f) := rfl
  refine ⟨by rw [htiers, List.length_map]; exact hP.1, fun t ht => ?_⟩
  rw [htiers] at ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  let ⟨hxb, _, hxm⟩ := hP.2 x hx
  have hfm := factor_bits_mul_le x.factor ⟨0, x.top Tier.whole⟩
  have h0 : (Factor.mk 0 (x.top Tier.whole)).bits = x.top Tier.whole := by simp [Factor.bits]
  have htw := top_whole_le hxm
  have hpr := mono_prune_le (w := s.width) (d := s.maxDeg) (A := x.monos.flatMap f) (by
    intro b hb
    rcases List.mem_flatMap.mp hb with ⟨a, ha, hba⟩
    exact hf_mono a (hxm a ha) b hba)
  exact ⟨by simp only [Tier.side]; omega, length_prune_le_256 _, hpr.2⟩

theorem TightPolLe.of_side_low {P : Pol} {s : PolSummary} (hP : TightPolLe P s) :
    TightPolLe (P.side Tier.low) (tSideCap s) :=
  hP.of_side fun a ha b hb => by
    rcases a with _ | ⟨x, _ | ⟨y, r⟩⟩
    · simp [Tier.low] at hb
    · simp [Tier.low] at hb; subst hb; exact ha
    · simp [Tier.low] at hb; rcases hb with ⟨_, rfl⟩
      exact ⟨by have := ha.1; simp only [List.length_cons] at this ⊢; omega,
        fun e he => ha.2 e (List.mem_cons_of_mem x he)⟩

theorem TightPolLe.of_side_high {P : Pol} {s : PolSummary} (hP : TightPolLe P s) :
    TightPolLe (P.side Tier.high) (tSideCap s) :=
  hP.of_side fun a ha b hb => by
    rcases a with _ | ⟨x, _ | ⟨y, r⟩⟩
    · simp [Tier.high] at hb
    · simp [Tier.high] at hb
    · simp [Tier.high] at hb; rcases hb with ⟨_, rfl⟩
      exact ⟨by have := ha.1; simp only [List.length_cons] at this ⊢; omega,
        fun e he => ha.2 e (List.mem_cons_of_mem x he)⟩

@[reducible] def tSumHeadCap (s : PolSummary) : PolSummary :=
  ⟨s.bits + (s.count + 1).size + s.maxDeg + 3, Max.max s.width 2, Max.max s.maxDeg 1,
   256, s.tiers⟩

private theorem bump_mono_le {a : Monomial} {w d : ℕ} (ha : MonoLe a w d) :
    ∀ b ∈ Tier.bump a, MonoLe b (Max.max w 2) (Max.max d 1) := by
  intro b hb
  rcases a with _ | ⟨p, _ | ⟨q, r⟩⟩
  · simp [Tier.bump] at hb; subst hb
    refine ⟨by simp, fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rw [power_one_deg']; exact le_max_right _ _
    · rw [power_zero_deg']; exact Nat.zero_le _
  · simp [Tier.bump] at hb
    have hp : p.deg ≤ d := ha.2 p (List.mem_cons_self ..)
    rcases hb with rfl | rfl
    · refine ⟨by simp, fun e he => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · have hpm := power_deg_max_le p 1; rw [power_one_deg'] at hpm; omega
      · rw [power_zero_deg']; exact Nat.zero_le _
    · refine ⟨by simp, fun e he => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [power_one_deg']; exact le_max_right _ _
      · omega
  · simp [Tier.bump] at hb; subst hb
    have hp : p.deg ≤ d := ha.2 p (List.mem_cons_self ..)
    refine ⟨by have := ha.1; simp at this ⊢; omega, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | her
    · have hpm := power_deg_max_le p 1; rw [power_one_deg'] at hpm; omega
    · exact le_trans (ha.2 e (List.mem_cons_of_mem p her)) (le_max_left _ _)

theorem TightPolLe.of_sumHead {P : Pol} {s : PolSummary} (hP : TightPolLe P s) :
    TightPolLe P.sumHead (tSumHeadCap s) := by
  have htiers : P.sumHead.tiers = P.tiers.map Tier.sumHead := rfl
  have hmem_flat : ∀ x : Tier, (∀ a ∈ x.monos, MonoLe a s.width s.maxDeg) →
      ∀ b ∈ ([] :: x.monos).flatMap Tier.bump, MonoLe b (Max.max s.width 2) (Max.max s.maxDeg 1) := by
    intro x hxm b hb
    rcases List.mem_flatMap.mp hb with ⟨a, ha, hba⟩
    rcases List.mem_cons.mp ha with rfl | hax
    · exact bump_mono_le ⟨by simp, fun _ h => by cases h⟩ b hba
    · exact bump_mono_le (hxm a hax) b hba
  refine ⟨by rw [htiers, List.length_map]; exact hP.1, fun t ht => ?_⟩
  rw [htiers] at ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  let ⟨hxb, hxl, hxm⟩ := hP.2 x hx
  have hfm := factor_bits_mul_le x.factor (Factor.above (x.monos.length + 1) (x.top Tier.whole + 1))
  have hfa := factor_bits_above_le (x.monos.length + 1) (x.top Tier.whole + 1)
  have hsz : (x.monos.length + 1).size ≤ (s.count + 1).size := Nat.size_le_size (Nat.succ_le_succ hxl)
  have htw := top_whole_le hxm
  have hpr := mono_prune_le (hmem_flat x hxm)
  exact ⟨by simp only [Tier.sumHead]; omega, length_prune_le_256 _, hpr.2⟩

theorem TightPolLe.of_collapse {f : Monomial → ℕ} {P : Pol} {s : PolSummary} {D : ℕ}
    (hP : TightPolLe P s) (hf : ∀ a, MonoLe a s.width s.maxDeg → f a ≤ D) :
    TightPolLe (P.collapse f) ⟨s.bits, 1, D, s.count, s.tiers⟩ := by
  have htiers : (P.collapse f).tiers = P.tiers.map (·.collapse f) := rfl
  refine ⟨by rw [htiers, List.length_map]; exact hP.1, fun t ht => ?_⟩
  rw [htiers] at ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  let ⟨hxb, hxl, hxm⟩ := hP.2 x hx
  refine ⟨hxb, by simp [Tier.collapse, hxl], fun a ha => ?_⟩
  rcases List.mem_map.mp ha with ⟨m, hm, rfl⟩
  refine ⟨by simp, fun e he => ?_⟩
  simp only [List.mem_singleton] at he; subst he
  show (Power.mk (f m) 0).deg ≤ D
  simpa [Power.deg] using hf m (hxm m hm)

/-! ## 7. O(1) Closed-Form `Pol.subst` and Compositional `SubstLe` -/

/-- `Pol.largest l`: preserves `count ≤ max s.count 256` (no multiplication by `k`!). -/
@[reducible] def tLargestCap (s : PolSummary) (k : ℕ) : PolSummary :=
  let n := Max.max s.tiers 3
  ⟨s.bits + k * (2 + 15 * ((n + n) * (n + n)) + 3 * (n + n)),
   s.width, s.maxDeg, Max.max s.count 256, n⟩

theorem TightPolLe.of_largest {l : List Pol} {s : PolSummary}
    (hl : ∀ P ∈ l, TightPolLe P s) :
    TightPolLe (Pol.largest l) (tLargestCap s l.length) := by
  unfold Pol.largest
  split
  · have haux : ∀ (xs : List Pol), (∀ P ∈ xs, TightPolLe P s) →
        ((xs.map (·.first)).foldr Tier.max ⟨1, []⟩).factor.bits ≤ s.bits + 2 * xs.length ∧
        ((xs.map (·.first)).foldr Tier.max ⟨1, []⟩).monos.length ≤ 256 ∧
        ∀ a ∈ ((xs.map (·.first)).foldr Tier.max ⟨1, []⟩).monos, MonoLe a s.width s.maxDeg := by
      intro xs hxs
      induction xs with
      | nil =>
        have h1 : (1 : Factor).bits = 0 := by decide
        exact ⟨by simp [h1], by simp, fun _ h => by cases h⟩
      | cons P r ih =>
        simp only [List.map_cons, List.foldr_cons, List.length_cons]
        have hP := hxs P (List.mem_cons_self ..)
        have hPf := hP.2 P.first (List.mem_cons_self ..)
        have hr := ih (fun Q hQ => hxs Q (List.mem_cons_of_mem P hQ))
        have hmb := factor_bits_max_le P.first.factor ((r.map (·.first)).foldr Tier.max ⟨1, []⟩).factor
        have hmm := mono_union_le hPf.2.2 hr.2.2
        exact ⟨by simp only [Tier.max]; omega, length_union_le_256 P.first.monos _, hmm.2⟩
    have h1 := haux l hl
    refine ⟨by dsimp only [tLargestCap]; simp [Pol.tiers], fun t ht => ?_⟩
    simp only [Pol.tiers, List.mem_singleton] at ht; subst ht
    refine ⟨?_, le_trans h1.2.1 (le_max_right _ _), h1.2.2⟩
    dsimp only [tLargestCap]
    have h2le : 2 ≤ 2 + 15 * ((Max.max s.tiers 3 + Max.max s.tiers 3) * (Max.max s.tiers 3 + Max.max s.tiers 3)) +
        3 * (Max.max s.tiers 3 + Max.max s.tiers 3) := by omega
    have : 2 * l.length ≤ l.length * (2 + 15 * ((Max.max s.tiers 3 + Max.max s.tiers 3) * (Max.max s.tiers 3 + Max.max s.tiers 3)) +
        3 * (Max.max s.tiers 3 + Max.max s.tiers 3)) := by
      calc 2 * l.length = l.length * 2 := Nat.mul_comm ..
        _ ≤ _ := Nat.mul_le_mul_left _ h2le
    omega
  · clear ‹¬_›
    induction l with
    | nil =>
      have h1 : (1 : Factor).bits = 0 := by decide
      refine ⟨by dsimp only [tLargestCap]; simp [Pol.tiers, Pol.one], fun t ht => ?_⟩
      simp only [List.foldr_nil, Pol.tiers, Pol.one, List.mem_singleton] at ht; subst ht
      exact ⟨by dsimp only [tLargestCap]; omega, by simp, fun _ h => by cases h⟩
    | cons P r ih =>
      simp only [List.foldr_cons, List.length_cons]
      have hP := hl P (List.mem_cons_self ..)
      have hr := ih (fun Q hQ => hl Q (List.mem_cons_of_mem P hQ))
      have hP' : TightPolLe P ⟨s.bits, s.width, s.maxDeg, s.count, Max.max s.tiers 3⟩ :=
        hP.mono (le_refl _) (le_refl _) (le_refl _) (le_refl _) (le_max_left _ _)
      have hm := hP'.of_max hr
      refine hm.mono ?_ (by simp) (by simp) (by dsimp only [tMaxCap, tLargestCap]; omega) (le_max_right _ _)
      unfold tMaxCap sumBits tLargestCap
      dsimp only
      simp only [Nat.max_eq_right (Nat.le_add_right s.bits _)]
      nlinarith

/-- O(1) closed-form `Pol.substMon` bound (zero `go w` loop!). -/
@[reducible] def tSubstMonCap (sσ : PolSummary) (w d : ℕ) : PolSummary :=
  let sp := tPowerCap sσ ⟨d, d⟩
  let n := Max.max sσ.tiers 3
  let step := sumBits 2 (n * n)
  ⟨w * (sp.bits + step), sp.width, w * sp.maxDeg, sp.count, n⟩

theorem TightPolLe.of_substMon {σ : ℕ → Pol × Pol} {sσ : PolSummary} {bound : ℕ}
    (hσ : ∀ k < bound, TightPolLe (σ k).1 sσ ∧ TightPolLe (σ k).2 sσ)
    {d : ℕ} : ∀ (w j : ℕ) (a : Monomial), MonoLe a w d → j + w ≤ bound →
    TightPolLe (Pol.substMon σ j a) (tSubstMonCap sσ w d) := by
  intro w
  induction w with
  | zero =>
    intro j a ha _
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ha.1)
    subst ha0
    simp only [Pol.substMon, tSubstMonCap]
    have h1 : (1 : Factor).bits = 0 := by decide
    exact (TightPolLe.of_one (b := 0) (w := sσ.width) (d := 0) (m := (tPowerCap sσ ⟨d, d⟩).count)
      (by omega) (by simp) (fun _ h => by cases h)).mono
      (by simp) (le_refl _) (by simp) (le_refl _) (by dsimp only; omega)
  | succ w ih =>
    intro j a ha hjw
    have hmono_prev : ∀ P, TightPolLe P (tSubstMonCap sσ w d) →
        TightPolLe P (tSubstMonCap sσ (w + 1) d) := by
      intro P hP
      dsimp only [tSubstMonCap] at hP ⊢
      exact hP.mono (by dsimp only; nlinarith) (le_refl _) (by dsimp only; nlinarith) (le_refl _) (le_refl _)
    have hmono_sp : ∀ P, TightPolLe P (tPowerCap sσ ⟨d, d⟩) →
        TightPolLe P (tSubstMonCap sσ (w + 1) d) := by
      intro P hP
      dsimp only [tSubstMonCap]
      refine hP.mono ?_ (le_refl _) ?_ (le_refl _) (le_refl _)
      · exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos w))
      · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos w)
    cases a with
    | nil =>
      exact hmono_prev _ (ih j [] ⟨by simp, fun _ h => by cases h⟩ (by omega))
    | cons p pr =>
      cases pr with
      | nil =>
        simp only [Pol.substMon]
        split
        · exact hmono_prev _ (ih j [] ⟨by simp, fun _ h => by cases h⟩ (by omega))
        · exact hmono_sp _ ((hσ j (by omega)).2.of_power_le (ha.2 p (List.mem_cons_self ..)))
      | cons q qr =>
        have htail : MonoLe (q :: qr) w d :=
          ⟨by have := ha.1; simp at this ⊢; omega, fun e he => ha.2 e (List.mem_cons_of_mem p he)⟩
        have hrec := ih (j + 1) (q :: qr) htail (by omega)
        simp only [Pol.substMon]
        split
        · exact hmono_prev _ hrec
        · have hp := (hσ j (by omega)).1.of_power_le (ha.2 p (List.mem_cons_self ..))
          have hmul := hp.of_mul hrec
          refine hmul.mono ?_ (by simp) ?_ ?_ (by dsimp only [tSubstMonCap]; omega)
          · dsimp only [tMulCap, tSubstMonCap, sumBits, tPowerCap]
            ring_nf; omega
          · dsimp only [tMulCap, tSubstMonCap]
            ring_nf; omega
          · dsimp only [tMulCap, tSubstMonCap, tPowerCap]; omega

@[reducible] def tSubstCap (s sσ : PolSummary) : PolSummary :=
  let sm := tSubstMonCap sσ s.width s.maxDeg
  let sl := tLargestCap sm s.count
  let st := tMulCap ⟨s.bits, 0, 0, 0, 1⟩ sl
  ⟨sumBits st.bits (s.tiers * st.tiers), st.width, st.maxDeg, Max.max st.count 256, 3⟩

theorem TightPolLe.of_subst {P : Pol} {σ : ℕ → Pol × Pol} {s sσ : PolSummary}
    (hP : TightPolLe P s) (hσ : ∀ j < s.width, TightPolLe (σ j).1 sσ ∧ TightPolLe (σ j).2 sσ) :
    TightPolLe (P.subst σ) (tSubstCap s sσ) := by
  unfold Pol.subst
  dsimp only
  rw [Pol.recall_table]
  let sm := tSubstMonCap sσ s.width s.maxDeg
  let sl := tLargestCap sm s.count
  let st := tMulCap ⟨s.bits, 0, 0, 0, 1⟩ sl
  have htier : ∀ t ∈ P.tiers, TightPolLe (Pol.mul (Pol.one t.factor []) (Pol.largest (t.monos.map (Pol.substMon σ 0)))) st := by
    intro t ht
    let ⟨htb, htl, htm⟩ := hP.2 t ht
    have h1 : TightPolLe (Pol.one t.factor []) ⟨s.bits, 0, 0, 0, 1⟩ :=
      TightPolLe.of_one htb (by simp) (fun _ h => by cases h)
    have hml : ∀ Q ∈ t.monos.map (Pol.substMon σ 0), TightPolLe Q sm := by
      intro Q hQ
      rcases List.mem_map.mp hQ with ⟨a, ha, rfl⟩
      exact TightPolLe.of_substMon hσ s.width 0 a (htm a ha) (by omega)
    have hlg := TightPolLe.of_largest hml
    have hlen : (t.monos.map (Pol.substMon σ 0)).length ≤ s.count := by
      rw [List.length_map]; exact htl
    have hlg' : TightPolLe (Pol.largest (t.monos.map (Pol.substMon σ 0))) sl := by
      refine hlg.mono ?_ (le_refl _) (le_refl _) (le_refl _) (le_refl _)
      dsimp only [sl, tLargestCap]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _
    exact h1.of_mul hlg'
  have hl : TightListLe (P.tiers.flatMap fun t =>
      (Pol.mul (Pol.one t.factor []) (Pol.largest (t.monos.map (Pol.substMon σ 0)))).tiers)
      st.bits st.width st.maxDeg st.count (s.tiers * st.tiers) := by
    refine ⟨?_, fun x hx => ?_⟩
    · exact le_trans (length_flatMap_le P.tiers _ st.tiers (fun t ht => (htier t ht).1))
        (Nat.mul_le_mul_right _ hP.1)
    · rcases List.mem_flatMap.mp hx with ⟨t, ht, hxt⟩
      exact (htier t ht).2 x hxt
  exact TightPolLe.of_sum hl

/-! ## 8. Readouts for `Poly.pol_val`, `Ctx.Unary`, and Compositional `SubstLe` -/

theorem TightPolLe.top_headD_deg_le {P : Pol} {s : PolSummary} (hP : TightPolLe P s) :
    P.top (fun a => (a.headD 0).deg) ≤ s.maxDeg := by
  unfold Pol.top
  have aux : ∀ l : List Tier, (∀ t ∈ l, ∀ a ∈ t.monos, MonoLe a s.width s.maxDeg) →
      (l.map (·.top (fun a => (a.headD 0).deg))).foldr Max.max 0 ≤ s.maxDeg := by
    intro l hl
    induction l with
    | nil => simp
    | cons t r ih =>
      simp only [List.map_cons, List.foldr_cons]
      have ht : t.top (fun a => (a.headD 0).deg) ≤ s.maxDeg := by
        unfold Tier.top
        have aux2 : ∀ A : List Monomial, (∀ a ∈ A, MonoLe a s.width s.maxDeg) →
            (A.map (fun a => (a.headD 0).deg)).foldr Max.max 0 ≤ s.maxDeg := by
          intro A hA; induction A with
          | nil => simp
          | cons a r' iha =>
            simp only [List.map_cons, List.foldr_cons]
            have ha : (a.headD 0).deg ≤ s.maxDeg := by
              cases a with
              | nil => simp only [List.headD_nil]; rw [power_zero_deg']; exact Nat.zero_le _
              | cons p _ => exact (hA _ (List.mem_cons_self ..)).2 p (List.mem_cons_self ..)
            have := iha (fun b hb => hA b (List.mem_cons_of_mem a hb))
            omega
        exact aux2 t.monos (hl t (List.mem_cons_self ..))
      have := ih (fun u hu => hl u (List.mem_cons_of_mem t hu))
      omega
  exact aux P.tiers (fun t ht => (hP.2 t ht).2.2)

theorem TightPolLe.pol_val_E_le {P : Pol} {s : PolSummary} (hP : TightPolLe P s) :
    (P.tiers.map fun t => Max.max t.factor.exp t.deg).foldr Max.max 0 ≤
      Max.max s.bits (s.width * s.maxDeg) := by
  have aux : ∀ l : List Tier, (∀ t ∈ l, t.factor.bits ≤ s.bits ∧ ∀ a ∈ t.monos, MonoLe a s.width s.maxDeg) →
      (l.map fun t => Max.max t.factor.exp t.deg).foldr Max.max 0 ≤ Max.max s.bits (s.width * s.maxDeg) := by
    intro l hl
    induction l with
    | nil => simp
    | cons t r ih =>
      simp only [List.map_cons, List.foldr_cons]
      let ⟨htb, htm⟩ := hl t (List.mem_cons_self ..)
      have hexp : t.factor.exp ≤ s.bits := by
        have : t.factor.exp ≤ t.factor.bits := by unfold Factor.bits; omega
        omega
      have hdeg : t.deg ≤ s.width * s.maxDeg := by
        unfold Tier.deg Tier.top
        have aux2 : ∀ A : List Monomial, (∀ a ∈ A, MonoLe a s.width s.maxDeg) →
            (A.map (·.sum.deg)).foldr Max.max 0 ≤ s.width * s.maxDeg := by
          intro A hA; induction A with
          | nil => simp
          | cons a r' iha =>
            simp only [List.map_cons, List.foldr_cons]
            have ha := hA a (List.mem_cons_self ..)
            have := sum_deg_le_of ha.2
            have := Nat.mul_le_mul_right s.maxDeg ha.1
            have := iha (fun b hb => hA b (List.mem_cons_of_mem a hb))
            omega
        exact aux2 t.monos htm
      have := ih (fun u hu => hl u (List.mem_cons_of_mem t hu))
      omega
  exact aux P.tiers (fun t ht => ⟨(hP.2 t ht).1, (hP.2 t ht).2.2⟩)

/-- Bounded substitution invariant: `∀ j < w, TightPolLe (σ j).1 sσ ∧ TightPolLe (σ j).2 sσ`. -/
abbrev SubstLe (σ : ℕ → Pol × Pol) (w : ℕ) (sσ : PolSummary) : Prop :=
  ∀ j < w, TightPolLe (σ j).1 sσ ∧ TightPolLe (σ j).2 sσ

theorem SubstLe.zero (σ : ℕ → Pol × Pol) (sσ : PolSummary) : SubstLe σ 0 sσ :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem SubstLe.mono {σ : ℕ → Pol × Pol} {w₁ w₂ : ℕ} {s₁ s₂ : PolSummary}
    (h : SubstLe σ w₂ s₁) (hw : w₁ ≤ w₂)
    (hb : s₁.bits ≤ s₂.bits) (hwi : s₁.width ≤ s₂.width) (hd : s₁.maxDeg ≤ s₂.maxDeg)
    (hm : s₁.count ≤ s₂.count) (hn : s₁.tiers ≤ s₂.tiers) :
    SubstLe σ w₁ s₂ := fun j hj =>
  let ⟨h1, h2⟩ := h j (lt_of_lt_of_le hj hw)
  ⟨h1.mono hb hwi hd hm hn, h2.mono hb hwi hd hm hn⟩

theorem SubstLe.of_self (w : ℕ) : SubstLe Pol.self w ⟨0, w + 1, 1, 1, 1⟩ := by
  intro j hj
  unfold Pol.self; dsimp only
  have h1bits : (1 : Factor).bits = 0 := by decide
  have hp0 : (0 : Power).deg = 0 := by decide
  have hp1 : (1 : Power).deg = 1 := by decide
  constructor
  · refine TightPolLe.of_one (by omega) (by simp) (fun a ha => ?_)
    simp only [List.mem_singleton] at ha; subst ha
    refine ⟨by simp; omega, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨_, rfl⟩ | rfl | rfl <;> omega
  · refine TightPolLe.of_one (by omega) (by simp) (fun a ha => ?_)
    simp only [List.mem_singleton] at ha; subst ha
    refine ⟨by simp; omega, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨_, rfl⟩ | rfl <;> omega

theorem SubstLe.of_const {P Q : Pol} {sP sQ : PolSummary} (w : ℕ)
    (hP : TightPolLe P sP) (hQ : TightPolLe Q sQ) :
    SubstLe (fun _ => (P, Q)) w (PolSummary.max sP sQ) := fun _ _ =>
  ⟨hP.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _),
   hQ.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)⟩

theorem SubstLe.of_shift {σ : ℕ → Pol × Pol} {w : ℕ} {sσ : PolSummary}
    (h : SubstLe σ w sσ) :
    SubstLe (fun j => ((σ j).1.shift, (σ j).2.shift)) w (tShiftCap sσ) := fun j hj =>
  ⟨(h j hj).1.of_shift, (h j hj).2.of_shift⟩

theorem SubstLe.of_recall (n : ℕ) {σ : ℕ → Pol × Pol} {w : ℕ} {sσ : PolSummary}
    (h : SubstLe σ w sσ) :
    SubstLe (Pol.recall (Pol.table n σ) σ) w sσ := by
  rw [Pol.recall_table]; exact h

theorem SubstLe.of_trans {σ τ : ℕ → Pol × Pol} {w : ℕ} {sσ sτ : PolSummary}
    (hσ : SubstLe σ w sσ) (hτ : SubstLe τ sσ.width sτ) :
    SubstLe (fun j => ((σ j).1.subst τ, (σ j).2.subst τ)) w (tSubstCap sσ sτ) := fun j hj =>
  ⟨(hσ j hj).1.of_subst hτ, (hσ j hj).2.of_subst hτ⟩

@[reducible] def tConsCap (sP sσ : PolSummary) : PolSummary :=
  PolSummary.max sP (PolSummary.max sσ (tAddCap sP sσ))

theorem SubstLe.of_cons {P : Pol} {σ : ℕ → Pol × Pol} {w : ℕ} {sP sσ : PolSummary}
    (hP : TightPolLe P sP) (hσ : SubstLe σ (Max.max w 1) sσ) :
    SubstLe (Pol.cons P σ) w (tConsCap sP sσ) := by
  intro j hj
  cases j with
  | zero =>
    change TightPolLe P _ ∧ TightPolLe (P.add (σ 0).2) _
    have h0 := (hσ 0 (by omega)).2
    have hadd := hP.of_add h0
    refine ⟨hP.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _),
      hadd.mono (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  | succ k =>
    change TightPolLe (σ k).1 _ ∧ TightPolLe (σ k).2 _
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

theorem SubstLe.of_consWith {P : Pol} {S : Thunk Pol} {σ : ℕ → Pol × Pol} {w : ℕ} {sP sS sσ : PolSummary}
    (hP : TightPolLe P sP) (hS : TightPolLe S.get sS) (hσ : SubstLe σ w sσ) :
    SubstLe (Pol.consWith P S σ) w (PolSummary.max sP (PolSummary.max sS sσ)) := by
  intro j hj
  cases j with
  | zero =>
    change TightPolLe P _ ∧ TightPolLe S.get _
    exact ⟨hP.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _),
      hS.mono (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))⟩
  | succ k =>
    change TightPolLe (σ k).1 _ ∧ TightPolLe (σ k).2 _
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

theorem TightPolLe.of_subst_self {P : Pol} {s : PolSummary} (hP : TightPolLe P s) :
    TightPolLe (P.subst Pol.self) (tSubstCap s ⟨0, s.width + 1, 1, 1, 1⟩) :=
  hP.of_subst (SubstLe.of_self s.width)

end QL.MLKEMn256
