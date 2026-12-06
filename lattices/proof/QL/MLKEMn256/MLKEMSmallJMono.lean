/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.MLKEMn256.MLKEMSmallJPolBound

/-!
# Per-Coordinate Monomial Bounds (`PowerLe`, `monoAt`, `MonoVecLe`) for `QL.Monomial`

Models `QL.Monomial.join`'s tail-repeating coordinate semantics with a single pointwise order, so
that every `QL.Pol` operation transfers to a per-coordinate bounding monomial (see
`MLKEMSmallJMSum` and `MLKEMSmallJJoin`).
-/

namespace QL.MLKEMn256

open QL

/-! ## 1. `PowerLe`, `monoAt`, and `MonoVecLe` -/

/-- Order on `QL.Power` matching `Power.instMax`, `+`, and `Power.times`. -/
def PowerLe (a b : Power) : Prop :=
  a.lin ≤ b.lin ∧ a.deg ≤ b.deg

theorem PowerLe.refl (a : Power) : PowerLe a a := ⟨le_refl _, le_refl _⟩

theorem PowerLe.trans {a b c : Power} (h1 : PowerLe a b) (h2 : PowerLe b c) : PowerLe a c :=
  ⟨le_trans h1.1 h2.1, le_trans h1.2 h2.2⟩

theorem PowerLe.zero_left (a : Power) : PowerLe ⟨0, 0⟩ a := ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem PowerLe.deg_le {a b : Power} (h : PowerLe a b) : a.deg ≤ b.deg := h.2

theorem PowerLe.log_le_deg {a b : Power} (h : PowerLe a b) : a.log ≤ b.deg := by
  have h2 := h.2
  change a.lin + a.log ≤ b.deg at h2
  omega

theorem power_max_lin (e f : Power) : (Max.max e f).lin = max e.lin f.lin := rfl

theorem power_max_deg (e f : Power) : (Max.max e f).deg = max e.deg f.deg := by
  change max e.lin f.lin + (max (e.lin + e.log) (f.lin + f.log) - max e.lin f.lin) =
         max (e.lin + e.log) (f.lin + f.log)
  omega

theorem power_add_lin (e f : Power) : (e + f).lin = e.lin + f.lin := rfl

theorem power_add_deg (e f : Power) : (e + f).deg = e.deg + f.deg := by
  change (e.lin + f.lin) + (e.log + f.log) = (e.lin + e.log) + (f.lin + f.log)
  omega

theorem power_times_lin (e : Power) (c : ℕ) : (e.times c).lin = e.lin * c := rfl

theorem power_times_deg (e : Power) (c : ℕ) : (e.times c).deg = e.deg * c := by
  simp only [Power.times, Power.deg, Nat.add_mul]

theorem PowerLe.max_le {a₁ a₂ b₁ b₂ : Power} (h1 : PowerLe a₁ b₁) (h2 : PowerLe a₂ b₂) :
    PowerLe (Max.max a₁ a₂) (Max.max b₁ b₂) :=
  ⟨by rw [power_max_lin, power_max_lin]; exact max_le_max h1.1 h2.1,
   by rw [power_max_deg, power_max_deg]; exact max_le_max h1.2 h2.2⟩

theorem PowerLe.add_le {a₁ a₂ b₁ b₂ : Power} (h1 : PowerLe a₁ b₁) (h2 : PowerLe a₂ b₂) :
    PowerLe (a₁ + a₂) (b₁ + b₂) :=
  ⟨by rw [power_add_lin, power_add_lin]; exact Nat.add_le_add h1.1 h2.1,
   by rw [power_add_deg, power_add_deg]; exact Nat.add_le_add h1.2 h2.2⟩

theorem PowerLe.times_le {a b : Power} (c : ℕ) (h : PowerLe a b) :
    PowerLe (a.times c) (b.times c) :=
  ⟨by rw [power_times_lin, power_times_lin]; exact Nat.mul_le_mul_right c h.1,
   by rw [power_times_deg, power_times_deg]; exact Nat.mul_le_mul_right c h.2⟩

/-- Tail-repeating coordinate lookup matching `QL.Monomial.join` semantics. -/
def monoAt : Monomial → ℕ → Power
  | [], _ => ⟨0, 0⟩
  | [a], _ => a
  | a :: _ :: _, 0 => a
  | _ :: b :: r, i + 1 => monoAt (b :: r) i

@[simp] theorem monoAt_nil (i : ℕ) : monoAt [] i = ⟨0, 0⟩ := rfl
@[simp] theorem monoAt_singleton (a : Power) (i : ℕ) : monoAt [a] i = a := rfl
@[simp] theorem monoAt_cons_cons_zero (a b : Power) (r : Monomial) :
    monoAt (a :: b :: r) 0 = a := rfl
@[simp] theorem monoAt_cons_cons_succ (a b : Power) (r : Monomial) (i : ℕ) :
    monoAt (a :: b :: r) (i + 1) = monoAt (b :: r) i := rfl

theorem monoAt_map (f : Power → Power) (hf0 : f ⟨0, 0⟩ = ⟨0, 0⟩) (m : Monomial) (i : ℕ) :
    monoAt (m.map f) i = f (monoAt m i) := by
  induction m generalizing i with
  | nil => simp [hf0]
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b r =>
      cases i with
      | zero => simp
      | succ k => simpa using ih k

theorem monoAt_map_nonempty (f : Power → Power) (a : Power) (tl : Monomial) (i : ℕ) :
    monoAt ((a :: tl).map f) i = f (monoAt (a :: tl) i) := by
  induction tl generalizing a i with
  | nil => simp
  | cons b r ih =>
    cases i with
    | zero => simp
    | succ k => simpa using ih b k

theorem monoAt_join (op : Power → Power → Power)
    (h0l : ∀ p, op ⟨0, 0⟩ p = p) (h0r : ∀ p, op p ⟨0, 0⟩ = p)
    (a b : Monomial) (i : ℕ) :
    monoAt (Monomial.join op a b) i = op (monoAt a i) (monoAt b i) := by
  induction a, b using Monomial.join.induct generalizing i with
  | case1 b => simp [Monomial.join, h0l]
  | case2 a => simp [Monomial.join, h0r]
  | case3 s b =>
    cases b with
    | nil => simp [Monomial.join, h0r]
    | cons y ys =>
      simp only [Monomial.join, monoAt_singleton]
      exact monoAt_map_nonempty (op s) y ys i
  | case4 a t =>
    cases a with
    | nil => simp [Monomial.join, h0l]
    | cons x xs =>
      simp only [Monomial.join, monoAt_singleton]
      exact monoAt_map_nonempty (op · t) x xs i
  | case5 a b r c d u ih =>
    have hne : Monomial.join op (b :: r) (d :: u) ≠ [] := by
      cases r <;> cases u <;> simp [Monomial.join]
    cases h : Monomial.join op (b :: r) (d :: u) with
    | nil => exact absurd h hne
    | cons z zs =>
      cases i with
      | zero => simp [Monomial.join, h]
      | succ k =>
        simp only [Monomial.join, h, monoAt_cons_cons_succ]
        rw [← h]; exact ih k

theorem length_join (op : Power → Power → Power) (a b : Monomial) :
    (Monomial.join op a b).length = max a.length b.length := by
  induction a, b using Monomial.join.induct with
  | case1 b => simp [Monomial.join]
  | case2 a => simp [Monomial.join]
  | case3 s b =>
    cases b with
    | nil => simp [Monomial.join]
    | cons y ys => simp [Monomial.join]
  | case4 a t =>
    cases a with
    | nil => simp [Monomial.join]
    | cons x xs => simp [Monomial.join]
  | case5 a b r c d u ih =>
    simp only [Monomial.join, List.length_cons, ih]
    omega

/-- Per-coordinate monomial bound: `m.length ≤ B.length` and `monoAt m i ≤ monoAt B i` for all `i`. -/
def MonoVecLe (m B : Monomial) : Prop :=
  m.length ≤ B.length ∧ ∀ i : ℕ, PowerLe (monoAt m i) (monoAt B i)

theorem MonoVecLe.refl (B : Monomial) : MonoVecLe B B :=
  ⟨le_refl _, fun _ => PowerLe.refl _⟩

theorem MonoVecLe.trans {a b c : Monomial} (h1 : MonoVecLe a b) (h2 : MonoVecLe b c) :
    MonoVecLe a c :=
  ⟨le_trans h1.1 h2.1, fun i => (h1.2 i).trans (h2.2 i)⟩

theorem MonoVecLe.nil_left (B : Monomial) : MonoVecLe [] B :=
  ⟨Nat.zero_le _, fun _ => PowerLe.zero_left _⟩

theorem power_max_zero_left (p : Power) : Max.max ⟨0, 0⟩ p = p := by
  cases p with | mk l g =>
    change Power.mk (max 0 l) (max (0 + 0) (l + g) - max 0 l) = Power.mk l g
    congr 1 <;> omega

theorem power_max_zero_right (p : Power) : Max.max p ⟨0, 0⟩ = p := by
  cases p with | mk l g =>
    change Power.mk (max l 0) (max (l + g) (0 + 0) - max l 0) = Power.mk l g
    congr 1 <;> omega

theorem power_max_self (p : Power) : Max.max p p = p := by
  cases p with | mk l g =>
    change Power.mk (max l l) (max (l + g) (l + g) - max l l) = Power.mk l g
    congr 1 <;> omega

theorem power_add_zero_left (p : Power) : (⟨0, 0⟩ : Power) + p = p := by
  cases p; change Power.mk (0 + _) (0 + _) = _; simp

theorem power_add_zero_right (p : Power) : p + (⟨0, 0⟩ : Power) = p := by
  cases p; change Power.mk (_ + 0) (_ + 0) = _; simp

theorem monoVecLe_join_max {a b B₁ B₂ : Monomial}
    (ha : MonoVecLe a B₁) (hb : MonoVecLe b B₂) :
    MonoVecLe (Monomial.join Max.max a b) (Monomial.join Max.max B₁ B₂) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [length_join, length_join]; exact max_le_max ha.1 hb.1
  · rw [monoAt_join Max.max power_max_zero_left power_max_zero_right,
        monoAt_join Max.max power_max_zero_left power_max_zero_right]
    exact PowerLe.max_le (ha.2 i) (hb.2 i)

theorem monoVecLe_join_max_same {a b B : Monomial}
    (ha : MonoVecLe a B) (hb : MonoVecLe b B) :
    MonoVecLe (Monomial.join Max.max a b) B := by
  refine ⟨?_, fun i => ?_⟩
  · rw [length_join]; exact max_le ha.1 hb.1
  · rw [monoAt_join Max.max power_max_zero_left power_max_zero_right]
    have h := PowerLe.max_le (ha.2 i) (hb.2 i)
    rwa [power_max_self] at h

theorem monoVecLe_join_max_left (B₁ B₂ : Monomial) :
    MonoVecLe B₁ (Monomial.join Max.max B₁ B₂) := by
  refine ⟨by rw [length_join]; exact le_max_left _ _, fun i => ?_⟩
  rw [monoAt_join Max.max power_max_zero_left power_max_zero_right]
  exact ⟨by rw [power_max_lin]; exact le_max_left _ _, by rw [power_max_deg]; exact le_max_left _ _⟩

theorem monoVecLe_join_max_right (B₁ B₂ : Monomial) :
    MonoVecLe B₂ (Monomial.join Max.max B₁ B₂) := by
  refine ⟨by rw [length_join]; exact le_max_right _ _, fun i => ?_⟩
  rw [monoAt_join Max.max power_max_zero_left power_max_zero_right]
  exact ⟨by rw [power_max_lin]; exact le_max_right _ _, by rw [power_max_deg]; exact le_max_right _ _⟩

theorem monoVecLe_join_add {a b B₁ B₂ : Monomial}
    (ha : MonoVecLe a B₁) (hb : MonoVecLe b B₂) :
    MonoVecLe (Monomial.join (· + ·) a b) (Monomial.join (· + ·) B₁ B₂) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [length_join, length_join]; exact max_le_max ha.1 hb.1
  · rw [monoAt_join (· + ·) power_add_zero_left power_add_zero_right,
        monoAt_join (· + ·) power_add_zero_left power_add_zero_right]
    exact PowerLe.add_le (ha.2 i) (hb.2 i)

theorem monoVecLe_times {a B : Monomial} (c : ℕ) (ha : MonoVecLe a B) :
    MonoVecLe (a.map (·.times c)) (B.map (·.times c)) := by
  have hf0 : Power.times ⟨0, 0⟩ c = ⟨0, 0⟩ := by simp [Power.times]
  refine ⟨by simpa using ha.1, fun i => ?_⟩
  rw [monoAt_map (·.times c) hf0, monoAt_map (·.times c) hf0]
  exact (ha.2 i).times_le c

/-- Every monomial `m` with `MonoVecLe m B` has `m.sum.deg ≤ B.sum.deg`. -/
theorem monoVecLe_sum_deg_le {m B : Monomial} (h : MonoVecLe m B) :
    m.sum.deg ≤ B.sum.deg := by
  have hsum : ∀ (xs ys : Monomial), MonoVecLe xs ys → PowerLe xs.sum ys.sum := by
    intro xs
    induction xs with
    | nil =>
      intro ys _; change PowerLe ⟨0, 0⟩ ys.sum; exact PowerLe.zero_left _
    | cons a tl ih =>
      intro ys hxy
      cases ys with
      | nil => exact absurd hxy.1 (by simp)
      | cons b r =>
        cases tl with
        | nil =>
          have h0 : PowerLe a b := by
            have := hxy.2 0
            cases r <;> simpa using this
          have hsub : PowerLe b (b :: r).sum := by
            simp only [List.sum_cons]
            exact ⟨by rw [power_add_lin]; exact Nat.le_add_right _ _,
                   by rw [power_add_deg]; exact Nat.le_add_right _ _⟩
          have ha1 : [a].sum = a := by
            change a + ⟨0, 0⟩ = a; exact power_add_zero_right a
          rw [ha1]; exact h0.trans hsub
        | cons a2 tl2 =>
          cases r with
          | nil => exact absurd hxy.1 (by simp)
          | cons b2 r2 =>
            have h0 : PowerLe a b := by simpa using hxy.2 0
            have htl : MonoVecLe (a2 :: tl2) (b2 :: r2) :=
              ⟨by have := hxy.1; simp at this ⊢; omega, fun i => by simpa using hxy.2 (i + 1)⟩
            have hrec := ih (b2 :: r2) htl
            simpa [List.sum_cons] using PowerLe.add_le h0 hrec
  exact (hsum m B h).deg_le

end QL.MLKEMn256
