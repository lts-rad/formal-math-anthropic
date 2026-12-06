/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.MLKEMn256.MLKEMSmallJPolBound
import QL.MLKEMn256.SmallJ.Tier

/-!
# Polynomial-level transfers

Part of the `SmallJ` scalar size-bound API for the small-J key finder.  Caps are stated once
and reused by every operation; see `MLKEMSmallJPolOps.lean` for the re-export list.
-/

namespace QL.MLKEMn256

open QL

/-! ## 4. `Pol.put`, the threshold pass, `Pol.join` and `Pol.sum` -/

theorem Pol.put_equation (θ : ℕ) (t s : Tier) (r : List Tier) :
    Pol.put θ t (s :: r) =
      if Pol.near θ s t then s.add t :: r else
        (if s.bits ≤ t.bits then s.cede t else (t.cede s).swap).1 ::
          Pol.put θ (if s.bits ≤ t.bits then s.cede t else (t.cede s).swap).2 r := rfl

/-- One `Pol.put` over a list of `k` tiers: `k + 1` tiers, all of size `putIter k M`. -/
theorem mpol_put (θ : ℕ) : ∀ (r : List Tier) (M w d : ℕ),
    (∀ s ∈ r, MTierLe s M w d) → ∀ (t : Tier), MTierLe t M w d →
      (Pol.put θ t r).length ≤ r.length + 1 ∧
        ∀ s ∈ Pol.put θ t r, MTierLe s (putIter r.length M) w d := by
  intro r
  induction r with
  | nil =>
    intro M w d _ t ht
    refine ⟨by simp [Pol.put], ?_⟩
    intro s hs
    simp only [Pol.put, List.mem_singleton] at hs
    subst hs
    simpa [putIter] using ht
  | cons s tl ih =>
    intro M w d hr t ht
    have hsl := hr s (List.mem_cons_self ..)
    have hmono : ∀ x ∈ tl, MTierLe x (putStep M) w d :=
      fun x hx => (hr x (List.mem_cons_of_mem s hx)).mono (putStep_ge _)
    have h1 : putStep M ≤ putIter (tl.length + 1) M := by
      rw [← putIter_one]
      exact putIter_le_of_le (by omega)
    have hgrow : putIter tl.length (putStep M) ≤ putIter (tl.length + 1) M := by
      rw [← putIter_one]
      exact putIter_add tl.length 1 M
    rw [Pol.put_equation]
    by_cases hnear : Pol.near θ s t = true
    · rw [ite_eq_left hnear]
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | h2
      · exact (mtier_add_le hsl ht).mono h1
      · exact (hr x (List.mem_cons_of_mem s h2)).mono (putIter_ge _ _)
    · rw [ite_eq_right hnear]
      by_cases hb : s.bits ≤ t.bits
      · rw [ite_eq_left hb]
        obtain ⟨hc1, hc2⟩ := mtier_cede_le hsl ht
        obtain ⟨hln, hsz⟩ := ih (putStep M) w d hmono (s.cede t).2 hc2
        refine ⟨by simpa using Nat.succ_le_succ hln, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | h2
        · exact hc1.mono h1
        · exact (hsz x h2).mono hgrow
      · rw [ite_eq_right hb]
        obtain ⟨hc1, hc2⟩ := mtier_cede_le ht hsl
        have hswap1 : MTierLe ((t.cede s).swap).1 (putStep M) w d := hc2
        have hswap2 : MTierLe ((t.cede s).swap).2 (putStep M) w d := hc1
        obtain ⟨hln, hsz⟩ := ih (putStep M) w d hmono ((t.cede s).swap).2 hswap2
        refine ⟨by simpa using Nat.succ_le_succ hln, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | h2
        · exact hswap1.mono h1
        · exact (hsz x h2).mono hgrow

/-- A threshold pass `l.foldr (Pol.put θ) []`: at most `l.length` tiers, all of size
`putIter (l.length * l.length) M`. -/
theorem mpol_foldr_put (θ : ℕ) : ∀ (l : List Tier) (M w d : ℕ),
    (∀ s ∈ l, MTierLe s M w d) →
      (l.foldr (Pol.put θ) []).length ≤ l.length ∧
        ∀ s ∈ l.foldr (Pol.put θ) [], MTierLe s (putIter (l.length * l.length) M) w d := by
  intro l
  induction l with
  | nil =>
    intro M w d _
    exact ⟨by simp, by intro s hs; exact absurd hs (by simp)⟩
  | cons x tl ih =>
    intro M w d hl
    obtain ⟨hln, hsz⟩ := ih M w d (fun s hs => hl s (List.mem_cons_of_mem x hs))
    have hx := hl x (List.mem_cons_self ..)
    have hput := mpol_put θ (List.foldr (Pol.put θ) [] tl) (putIter (tl.length * tl.length) M) w d
      hsz x (hx.mono (putIter_ge _ _))
    refine ⟨Nat.le_trans hput.1 (Nat.succ_le_succ hln), ?_⟩
    intro s hs
    have hidx : (List.foldr (Pol.put θ) [] tl).length + tl.length * tl.length ≤
        (tl.length + 1) * (tl.length + 1) := by
      have h5 : (tl.length + 1) * tl.length = tl.length * tl.length + tl.length := by
        rw [Nat.add_mul, Nat.one_mul]
      have h6 : (tl.length + 1) * tl.length ≤ (tl.length + 1) * (tl.length + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      have h7 := hln
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at h5 h6 ⊢
      omega
    exact (hput.2 s hs).mono (putIter_add (List.foldr (Pol.put θ) [] tl).length
      (tl.length * tl.length) M |>.trans (putIter_le_of_le hidx))

theorem mpol_pass (θ : ℕ) {l : List Tier} {M w d : ℕ}
    (hl : ∀ s ∈ l, MTierLe s M w d) :
    (l.foldr (Pol.put θ) []).length ≤ l.length ∧
      ∀ s ∈ l.foldr (Pol.put θ) [], MTierLe s (passCap l.length M) w d := by
  obtain ⟨h1, h2⟩ := mpol_foldr_put θ l M w d hl
  exact ⟨h1, fun s hs => (h2 s hs).mono (putIter_le_of_le (by nlinarith))⟩

theorem Pol.join_equation (l : List Tier) (θ : ℕ) (ths : List ℕ) :
    Pol.join l (θ :: ths) =
      (let l' := l.foldr (Pol.put θ) []
       if l'.length ≤ 3 then l' else Pol.join l' ths) := rfl

theorem joinCap_one (n M : ℕ) : joinCap 1 n M = passCap n M := rfl

/-- The fold `l.foldr Tier.add ⟨1, []⟩` of the degenerate `Pol.join` threshold. -/
theorem mfoldr_add_le {l : List Tier} {M w d : ℕ} (hM : 4 ≤ M)
    (hl : ∀ s ∈ l, MTierLe s M w d) : MTierLe (l.foldr Tier.add ⟨1, []⟩) (putIter l.length M) w d := by
  have hbase : MTierLe (⟨1, []⟩ : Tier) M w d := by
    refine ⟨(by decide : (⟨1, []⟩ : Tier).factor.bits ≤ 4).trans hM, by simp, ?_⟩
    intro m hm
    exact absurd hm (by simp)
  induction l with
  | nil => simpa [List.foldr, putIter] using hbase
  | cons x tl ih =>
    have hrec := ih (fun s hs => hl s (List.mem_cons_of_mem x hs))
    have hx : MTierLe x (putIter tl.length M) w d :=
      (hl x (List.mem_cons_self ..)).mono (putIter_ge _ _)
    show MTierLe (Tier.add x (List.foldr Tier.add ⟨1, []⟩ tl)) (putIter (tl.length + 1) M) w d
    rw [putIter_succ]
    exact mtier_add_le hx hrec

/-- `Pol.join l thrs`: at most `max l.length 1` tiers, all of size `joinCap (thrs.length + 1)`. -/
theorem mpol_join : ∀ (thrs : List ℕ) (l : List Tier) (M w d : ℕ),
    (∀ s ∈ l, MTierLe s M w d) → 4 ≤ M →
      (Pol.join l thrs).length ≤ Max.max l.length 1 ∧
        ∀ s ∈ Pol.join l thrs, MTierLe s (joinCap (thrs.length + 1) l.length M) w d := by
  intro thrs
  induction thrs with
  | nil =>
    intro l' M w d hl hM
    have h := mfoldr_add_le hM hl
    refine ⟨by simp [Pol.join], ?_⟩
    intro s hs
    simp only [Pol.join, List.mem_singleton] at hs
    subst hs
    exact h.mono (by
      show putIter l'.length M ≤ joinCap 1 l'.length M
      rw [joinCap_one]
      exact putIter_le_of_le (by nlinarith))
  | cons θ ths ih =>
    intro l' M w d hl hM
    rw [Pol.join_equation]
    dsimp only
    obtain ⟨hln, hsz⟩ := mpol_pass θ hl
    split_ifs with hle
    · refine ⟨hln.trans (Nat.le_max_left _ _), ?_⟩
      intro s hs
      exact (hsz s hs).mono (by
        have h1 : joinCap 1 l'.length M = passCap l'.length M := joinCap_one _ _
        calc passCap l'.length M = joinCap 1 l'.length M := h1.symm
          _ ≤ joinCap ((θ :: ths).length + 1) l'.length M :=
            joinCap_le_joinCap (by simp))
    · obtain ⟨h1, h2⟩ := ih (List.foldr (Pol.put θ) [] l') (passCap l'.length M) w d
        (fun s hs => hsz s hs) (le_trans hM (passCap_ge _ _))
      refine ⟨le_trans h1 (Nat.max_le.2 ⟨hln.trans (Nat.le_max_left _ _),
          Nat.le_max_right _ _⟩), ?_⟩
      intro s hs
      exact (h2 s hs).mono (by
        have h3 : joinCap (ths.length + 1) (List.foldr (Pol.put θ) [] l').length
            (joinCap 1 l'.length M) ≤
            joinCap (ths.length + 1) l'.length (joinCap 1 l'.length M) :=
          joinCap_mono_left hln
        calc joinCap (ths.length + 1) (List.foldr (Pol.put θ) [] l').length
              (joinCap 1 l'.length M) ≤
              joinCap (ths.length + 1) l'.length (joinCap 1 l'.length M) := h3
          _ ≤ joinCap (ths.length + 1 + 1) l'.length M :=
            joinCap_add (ths.length + 1) 1 l'.length M)

theorem polLe_of_MTiers {P : Pol} {b w d N : ℕ}
    (hln : P.tiers.length ≤ N) (h : ∀ t ∈ P.tiers, MTierLe t b w d) :
    PolLe P ⟨b, w, d, b, N⟩ := ⟨hln, fun t ht => h t ht⟩

private def sumMatch (j : List Tier) : Pol :=
  match j with | [] => Pol.one 1 [] | a :: c => ⟨a, c⟩

private theorem sum_nil : Pol.sum ([] : List Tier) = Pol.one 1 [] := rfl
private theorem sum_one (t : Tier) : Pol.sum [t] = (⟨t, []⟩ : Pol) := rfl

private theorem sum_cons_two {t u : Tier} (r : List Tier) :
    Pol.sum (t :: u :: r) = sumMatch (Pol.join (t :: u :: r) [1, 2, 4, 16, 256]) := rfl

private theorem mtierLe_one : ∀ {b w d : ℕ}, 4 ≤ b → MTierLe (Pol.one 1 []).first b w d := by
  intro b w d hb
  exact ⟨(by decide : (Pol.one 1 []).first.factor.bits ≤ 4).trans hb,
    by simp [Pol.one], fun m hm => absurd hm (by simp [Pol.one])⟩

private theorem polLe_sumMatch {j : List Tier} {b w d N : ℕ} (hb : 4 ≤ b) (h1 : 1 ≤ N)
    (h : ∀ x ∈ j, MTierLe x b w d) (hln : j.length ≤ N) :
    PolLe (sumMatch j) ⟨b, w, d, b, N⟩ := by
  cases j with
  | nil =>
    refine ⟨h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | h2
    · exact mtierLe_one hb
    · exact absurd h2 List.not_mem_nil
  | cons a c => exact ⟨hln, fun x hx => h x hx⟩

theorem mpol_sum {l : List Tier} {M w d : ℕ} (hM : 4 ≤ M) (hl : ∀ s ∈ l, MTierLe s M w d) :
    PolLe (Pol.sum l) ⟨joinCap 6 (Max.max l.length 1) M, w, d,
      joinCap 6 (Max.max l.length 1) M, Max.max l.length 1⟩ := by
  have hcap : M ≤ joinCap 6 (Max.max l.length 1) M :=
    le_trans (joinCap_ge _ _ _) (joinCap_mono_left (Nat.le_max_left _ _))
  rcases l with _ | ⟨t, _ | ⟨u, r2⟩⟩
  · rw [sum_nil]
    refine ⟨Nat.le_max_right _ _, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | h2
    · exact (mtierLe_one hM).mono hcap
    · exact absurd h2 (List.not_mem_nil)
  · rw [sum_one]
    refine ⟨Nat.le_max_right _ _, fun x hx => ?_⟩
    have h3 : x = t := (List.mem_cons.mp hx).resolve_right
      (fun h4 => absurd h4 List.not_mem_nil)
    rw [h3]
    exact (hl t (List.mem_singleton_self t)).mono hcap
  · obtain ⟨hln, hsz⟩ := mpol_join [1, 2, 4, 16, 256] (t :: u :: r2) M w d
      (by simpa using hl) hM
    rw [sum_cons_two]
    refine polLe_sumMatch (b := joinCap 6 (Max.max (t :: u :: r2).length 1) M)
      (le_trans hM (joinCap_ge _ _ _)) (Nat.le_max_right _ _) ?_ hln
    intro x hx
    exact (hsz x hx).mono (joinCap_mono_left (Nat.le_max_left _ _))


theorem PolLe.mono_summary {P : Pol} {b₁ b₂ w d n₁ n₂ : ℕ}
    (h : PolLe P ⟨b₁, w, d, b₁, n₁⟩) (hb : b₁ ≤ b₂) (hn : n₁ ≤ n₂) :
    PolLe P ⟨b₂, w, d, b₂, n₂⟩ :=
  PolLe.mono h hb (le_refl _) (le_refl _) hb (by simpa using hn)

theorem Pol.pair_equation (l₁ : List Tier) (t : Tier) (r : List Tier) :
    Pol.pair l₁ (t :: r) =
      match l₁.find? (Pol.near 1 t) with
      | some s => s.max t :: Pol.pair (l₁.erase s) r
      | none => t :: Pol.pair l₁ r := rfl

/-- `Pol.pair`: pairwise maxima of two lists of tiers. -/
theorem mpol_pair : ∀ (l₂ : List Tier) (l₁ : List Tier) (M w d : ℕ),
    (∀ s ∈ l₁, MTierLe s M w d) → (∀ s ∈ l₂, MTierLe s M w d) →
      (Pol.pair l₁ l₂).length ≤ l₁.length + l₂.length ∧
        ∀ s ∈ Pol.pair l₁ l₂, MTierLe s (putStep M) w d := by
  intro l₂
  induction l₂ with
  | nil =>
    intro l₁ M w d h1 h2
    refine ⟨by simp [Pol.pair], ?_⟩
    intro s hs
    exact (h1 s hs).mono (putStep_ge _)
  | cons t tl ih =>
    intro l₁ M w d h1 h2
    rw [Pol.pair_equation]
    have htl : ∀ s ∈ tl, MTierLe s M w d := fun s hs => h2 s (List.mem_cons_of_mem t hs)
    have ht : MTierLe t M w d := h2 t (List.mem_cons_self ..)
    cases h : l₁.find? (Pol.near 1 t) with
    | none =>
      obtain ⟨hln, hsz⟩ := ih l₁ M w d h1 htl
      refine ⟨Nat.succ_le_succ hln, ?_⟩
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | h2'
      · exact ht.mono (putStep_ge _)
      · exact hsz s h2'
    | some a =>
      have ham : a ∈ l₁ := List.mem_of_find?_eq_some h
      have he : (l₁.erase a).length ≤ l₁.length := by
        rw [List.length_erase]
        split <;> omega
      obtain ⟨hln, hsz⟩ := ih (l₁.erase a) M w d
        (fun s hs => h1 s (List.mem_of_mem_erase hs)) htl
      refine ⟨?_, ?_⟩
      · show (a.max t :: Pol.pair (l₁.erase a) tl).length ≤ l₁.length + (t :: tl).length
        simp only [List.length_cons]
        omega
      · intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | h2'
        · exact mtier_max_le (h1 a ham) ht
        · exact hsz s h2'

/-- `Pol.add = Pol.sum (P.tiers ++ Q.tiers)`. -/
theorem PolLe.of_add {P Q : Pol} {b w d n : ℕ}
    (hP : PolLe P ⟨b, w, d, b, n⟩) (hQ : PolLe Q ⟨b, w, d, b, n⟩) (hb : 4 ≤ b) (hn : 1 ≤ n) :
    PolLe (P.add Q) ⟨joinCap 6 (n + n) b, w, d, joinCap 6 (n + n) b, n + n⟩ := by
  have h : (P.add Q) = Pol.sum (P.tiers ++ Q.tiers) := rfl
  rw [h]
  have hsum := mpol_sum hb (fun s hs => by
    rcases List.mem_append.mp hs with h1 | h2
    · exact hP.2 s h1
    · exact hQ.2 s h2)
  have hcaps : Max.max (P.tiers ++ Q.tiers).length 1 ≤ n + n :=
    Nat.max_le.2 ⟨Nat.le_trans (List.length_append.le) (Nat.add_le_add hP.1 hQ.1),
      le_trans hn (Nat.le_add_right _ _)⟩
  exact hsum.mono_summary (joinCap_mono_left hcaps) hcaps

/-- `Pol.max = Pol.sum (Pol.pair P.tiers Q.tiers)`. -/
theorem PolLe.of_max {P Q : Pol} {b w d n : ℕ}
    (hP : PolLe P ⟨b, w, d, b, n⟩) (hQ : PolLe Q ⟨b, w, d, b, n⟩) (hb : 4 ≤ b) (hn : 1 ≤ n) :
    PolLe (P.max Q) ⟨joinCap 6 (n + n) (putStep b), w, d,
      joinCap 6 (n + n) (putStep b), n + n⟩ := by
  have h : (P.max Q) = Pol.sum (Pol.pair P.tiers Q.tiers) := rfl
  rw [h]
  obtain ⟨hpl, hpsz⟩ := mpol_pair Q.tiers P.tiers b w d
    (fun s hs => hP.2 s hs) (fun s hs => hQ.2 s hs)
  have hlen : (Pol.pair P.tiers Q.tiers).length ≤ n + n :=
    Nat.le_trans hpl (Nat.add_le_add hP.1 hQ.1)
  have hcaps : Max.max (Pol.pair P.tiers Q.tiers).length 1 ≤ n + n :=
    Nat.max_le.2 ⟨hlen, le_trans hn (Nat.le_add_right _ _)⟩
  have hsum := mpol_sum (le_trans hb (putStep_ge b)) hpsz
  exact hsum.mono_summary (joinCap_mono_left hcaps) hcaps

/-- `Pol.mul = Pol.sum (P.tiers.flatMap fun s => Q.tiers.map (Tier.mul s))`. -/
theorem PolLe.of_mul {P Q : Pol} {b w d n : ℕ}
    (hP : PolLe P ⟨b, w, d, b, n⟩) (hQ : PolLe Q ⟨b, w, d, b, n⟩) (hb : 4 ≤ b) (hn : 1 ≤ n) :
    PolLe (P.mul Q)
      ⟨joinCap 6 (n * n) (mulCap b), w, d + d,
        joinCap 6 (n * n) (mulCap b), n * n⟩ := by
  have h : (P.mul Q) = Pol.sum (P.tiers.flatMap fun s => Q.tiers.map (Tier.mul s)) := rfl
  rw [h]
  have hlen : (P.tiers.flatMap fun s => Q.tiers.map (Tier.mul s)).length ≤ n * n :=
    Nat.le_trans (length_flatMap_le P.tiers (fun s => Q.tiers.map (Tier.mul s)) n
      (fun s hs => le_trans ((List.length_map _).le) hQ.1)) (Nat.mul_le_mul hP.1 (le_refl _))
  have hcaps : Max.max (P.tiers.flatMap fun s => Q.tiers.map (Tier.mul s)).length 1 ≤ n * n :=
    Nat.max_le.2 ⟨hlen, by nlinarith⟩
  have hmem : ∀ s ∈ P.tiers.flatMap fun s => Q.tiers.map (Tier.mul s),
      MTierLe s (mulCap b) w (d + d) := by
    intro s hs
    simp only [List.mem_flatMap] at hs
    rcases hs with ⟨a, ha, hm⟩
    rcases List.mem_map.mp hm with ⟨u, hu, rfl⟩
    exact mtier_mul_le (hP.2 a ha) (hQ.2 u hu) (Nat.max_le.2 ⟨le_refl _, le_refl _⟩)
      (Nat.le_refl _)
  have hsum := mpol_sum (le_trans hb (mulCap_ge b)) hmem
  exact hsum.mono_summary (joinCap_mono_left hcaps) hcaps



/-! ## 6. Structural `PolLe` constructors: `one`, `map`, `ite`, `shift`, `alone`, `pow` -/

theorem mtierLe_mk {c : Factor} {A : List Monomial} {M w d : ℕ}
    (hc : c.bits ≤ M) (hl : A.length ≤ M) (hA : ∀ m ∈ A, MonoLe m w d) : MTierLe ⟨c, A⟩ M w d :=
  ⟨hc, hl, hA⟩

/-- `Pol.one c A`: a single tier. -/
theorem PolLe.of_one {c : Factor} {A : List Monomial} {b w d : ℕ}
    (hc : c.bits ≤ b) (hl : A.length ≤ b) (hA : ∀ m ∈ A, MonoLe m w d) :
    PolLe (Pol.one c A) ⟨b, w, d, b, 1⟩ := by
  refine ⟨(by show 1 ≤ 1; exact Nat.le_refl _), fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | h2
  · exact mtierLe_mk hc hl hA
  · exact absurd h2 List.not_mem_nil

/-- An `if` between two copies of the same summary. -/
theorem PolLe.of_ite {c : Prop} [inst : Decidable c] {P Q : Pol} {s : PolSummary}
    (hP : PolLe P s) (hQ : PolLe Q s) : PolLe (if c then P else Q) s := by
  split
  · assumption
  · assumption

/-- Mapping a tier function over a bound. -/
theorem PolLe.of_map {P : Pol} {f : Tier → Tier} {M M' w w' d d' N : ℕ}
    (hP : PolLe P ⟨M, w, d, M, N⟩)
    (hf : ∀ t ∈ P.tiers, MTierLe (f t) M' w' d') :
    PolLe (P.map f) ⟨M', w', d', M', N⟩ := by
  have htiers : (P.map f).tiers = f P.first :: List.map f P.rest := rfl
  refine ⟨?_, fun x hx => ?_⟩
  · rw [htiers]
    refine Nat.le_trans (Nat.add_le_add_right (List.length_map (f := f)).le 1) ?_
    simpa [Pol.tiers] using hP.1
  · rw [htiers] at hx
    rcases List.mem_cons.mp hx with rfl | h2
    · exact hf P.first (List.mem_cons_self ..)
    · rcases List.mem_map.mp h2 with ⟨t, ht, rfl⟩
      exact hf t (List.mem_cons_of_mem P.first ht)

/-- `Tier.shift` keeps the factor and the number of monomials, and adds one per monomial. -/
theorem mtier_shift_le {P : Tier} {M w d : ℕ} (hP : MTierLe P M w d) :
    MTierLe (Tier.shift P) M (w + 1) d := by
  refine ⟨hP.1, Nat.le_trans ((List.length_map (f := _)).le) hP.2.1, ?_⟩
  intro m hm
  rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
  obtain ⟨hl, hd⟩ := hP.2.2 x hx
  refine ⟨Nat.add_le_add_right hl 1, ?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | h2
  · exact Nat.zero_le _
  · exact hd e h2

/-- `Pol.shift`. -/
theorem PolLe.of_shift {P : Pol} {M w d N : ℕ} (hP : PolLe P ⟨M, w, d, M, N⟩) :
    PolLe (Pol.shift P) ⟨M, w + 1, d, M, N⟩ :=
  hP.of_map (fun t _ => mtier_shift_le (hP.2 t ‹_›))

theorem power_times_deg_le (e : Power) (c : ℕ) : (e.times c).deg ≤ c * e.deg := by
  have h : e.deg = e.lin + e.log := rfl
  show e.lin * c + e.log * c ≤ c * e.deg
  rw [h, Nat.mul_comm c, Nat.add_mul]

/-- `Tier.pow`: the factor exponent grows by `c`, every monomial degree multiplies by `c`. -/
theorem mtier_pow_le {P : Tier} {M w d : ℕ} (hP : MTierLe P M w d) (c : ℕ) :
    MTierLe (P.pow c) (c * (M + 6) + 2 + M) w (c * d) := by
  have hf := factor_bits_pow_le P.factor c
  refine ⟨?_, ?_, ?_⟩
  · show (P.factor ^ c).bits ≤ c * (M + 6) + 2 + M
    refine le_trans hf (le_trans ?_ (Nat.le_add_right _ _))
    exact Nat.add_le_add_right (Nat.mul_le_mul_left c (Nat.add_le_add_right hP.1 6)) 2
  · have hM2 : M ≤ c * (M + 6) + 2 + M := Nat.le_add_left _ _
    simp only [Tier.pow]
    split
    · simp
    · exact Nat.le_trans ((List.length_map (f := _)).le) (le_trans hP.2.1 hM2)
  · intro m hm
    simp only [Tier.pow] at hm
    split at hm
    · exact absurd hm (by simp)
    · rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
      obtain ⟨hl, hd⟩ := hP.2.2 x hx
      refine ⟨Nat.le_trans ((List.length_map _).le) hl, fun e he => ?_⟩
      rcases List.mem_map.mp he with ⟨y, hy, rfl⟩
      exact le_trans (power_times_deg_le y c) (Nat.mul_le_mul_left c (hd y hy))

/-- `Pol.alone`: the tiers, each multiplied by a constant factor. -/
theorem mpol_alone_le {P : Pol} {M w d N : ℕ} (hP : PolLe P ⟨M, w, d, M, N⟩) :
    P.alone.length ≤ N ∧
      ∀ t ∈ P.alone, MTierLe t (mulCap (max M (N.size + 1))) (max w 1) d := by
  have hc : MTierLe (⟨Factor.above P.tiers.length 0, []⟩ : Tier) (N.size + 1) 1 0 := by
    refine ⟨le_trans (factor_bits_above_le _ _)
        (le_trans (Nat.add_le_add_right (Nat.size_le_size hP.1) 0) (Nat.le_add_right _ _)),
      by simp, fun m hm => absurd hm (by simp)⟩
  refine ⟨Nat.le_trans ((List.length_map (f := _)).le) hP.1, fun t ht => ?_⟩
  rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
  have hA : M ≤ max M (N.size + 1) := le_max_left _ _
  exact mtier_mul_le (mtierLe_of (hP.2 s hs) hA hA)
    (mtierLe_of hc (le_max_right _ _) (le_max_right _ _)) (le_refl _)
    ((Nat.add_zero _).le)

/-- `Pol.pow`: one power of a bound. -/
theorem PolLe.of_pow {P : Pol} {b w d n c : ℕ} (hP : PolLe P ⟨b, w, d, b, n⟩)
    (hb : 4 ≤ b) (hn : 1 ≤ n) :
    PolLe (Pol.pow P c)
      ⟨joinCap 6 n (c * (mulCap (max b (n.size + 1)) + 6) + 2 + mulCap (max b (n.size + 1))),
        max w 1, c * d,
        joinCap 6 n (c * (mulCap (max b (n.size + 1)) + 6) + 2 + mulCap (max b (n.size + 1))),
        n⟩ := by
  set X := mulCap (max b (n.size + 1))
  set B := c * (X + 6) + 2 + X
  have hxb : b ≤ X := le_trans (le_max_left _ _) (mulCap_ge _)
  have hxB : X ≤ B := Nat.le_add_left _ _
  have hcap : b ≤ joinCap 6 n B := le_trans hxb (le_trans hxB (joinCap_ge _ _ _))
  have hB4 : (4 : ℕ) ≤ B := le_trans (by omega : (4 : ℕ) ≤ X) hxB
  show PolLe (if c = 1 then P else Pol.sum (List.map (fun x => x.pow c) P.alone))
    ⟨joinCap 6 n B, max w 1, c * d, joinCap 6 n B, n⟩
  by_cases hc : c = 1
  · rw [ite_eq_left hc]
    refine PolLe.mono hP hcap (le_max_left _ _) (by rw [hc, Nat.one_mul]) hcap (le_refl _)
  · rw [ite_eq_right hc]
    obtain ⟨haln, hamem⟩ := mpol_alone_le hP
    have hmem : ∀ s ∈ List.map (fun x => x.pow c) P.alone, MTierLe s B (max w 1) (c * d) := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
      exact mtier_pow_le (hamem t ht) c
    have hlen : (List.map (fun x => x.pow c) P.alone).length ≤ n :=
      le_trans ((List.length_map (f := _)).le) haln
    refine (mpol_sum hB4 hmem).mono_summary
      (joinCap_mono_left (Nat.max_le.2 ⟨hlen, hn⟩)) (Nat.max_le.2 ⟨hlen, hn⟩)

/-- `Pol.min P Q` picks one of the two, so either summary serves. -/
theorem PolLe.of_min {P Q : Pol} {s : PolSummary} (hP : PolLe P s) (hQ : PolLe Q s) :
    PolLe (Pol.min P Q) s := by
  show PolLe (if P.weight ≤ Q.weight then P else Q) s
  split
  · assumption
  · assumption

end QL.MLKEMn256
