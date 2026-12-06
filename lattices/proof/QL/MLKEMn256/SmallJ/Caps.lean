/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.MLKEMn256.MLKEMSmallJPolBound

/-!
# Scalar caps

Part of the `SmallJ` scalar size-bound API for the small-J key finder.  Caps are stated once
and reused by every operation; see `MLKEMSmallJPolOps.lean` for the re-export list.
-/

namespace QL.MLKEMn256

open QL

/-! ## 2. The step cap `M ↦ 3 * M + 3` -/

/-- One `Pol.put` step: factor bits grow by at most `3`, monomial counts at most double. -/
def putStep (M : ℕ) : ℕ := 3 * M + 3

/-- `k` successive `Pol.put` steps. -/
def putIter : ℕ → ℕ → ℕ
  | 0, M => M
  | k + 1, M => putStep (putIter k M)

theorem putStep_ge (M : ℕ) : M ≤ putStep M := by
  show M ≤ 3 * M + 3
  omega

theorem putStep_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : putStep M₁ ≤ putStep M₂ := by
  show 3 * M₁ + 3 ≤ 3 * M₂ + 3
  omega

theorem putIter_succ (n M : ℕ) : putIter (n + 1) M = putStep (putIter n M) := rfl

theorem putIter_one (M : ℕ) : putIter 1 M = putStep M := rfl

theorem putIter_ge (k M : ℕ) : M ≤ putIter k M := by
  induction k with
  | zero => simp [putIter]
  | succ k ih =>
    rw [putIter_succ]
    exact le_trans ih (putStep_ge _)

theorem putIter_mono (k : ℕ) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : putIter k M₁ ≤ putIter k M₂ := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [putIter_succ, putIter_succ]
    exact putStep_mono ih

theorem putIter_le_of_le {k₁ k₂ M : ℕ} (h : k₁ ≤ k₂) : putIter k₁ M ≤ putIter k₂ M := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
  subst hc
  have aux : ∀ c : ℕ, putIter k₁ M ≤ putIter (k₁ + c) M := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      calc putIter k₁ M ≤ putIter (k₁ + c) M := ih
        _ ≤ putStep (putIter (k₁ + c) M) := putStep_ge _
        _ = putIter ((k₁ + c) + 1) M := (putIter_succ _ _).symm
  exact aux c

theorem putIter_add (a b M : ℕ) : putIter a (putIter b M) ≤ putIter (a + b) M := by
  induction a with
  | zero => simp [putIter]
  | succ k ih =>
    have hidx : k + 1 + b = (k + b) + 1 := by omega
    rw [putIter_succ, hidx, putIter_succ]
    exact putStep_mono ih

/-- One threshold pass `l.foldr (Pol.put θ) []` over at most `n` tiers, together with the
degenerate `Pol.join l []` fold of `Tier.add`. -/
def passCap (n M : ℕ) : ℕ := putIter (n * n + n + 1) M

theorem passCap_le_passCap {n₁ n₂ M : ℕ} (h : n₁ ≤ n₂) :
    passCap n₁ M ≤ passCap n₂ M :=
  putIter_le_of_le (by nlinarith)

theorem passCap_mono {n M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : passCap n M₁ ≤ passCap n M₂ :=
  putIter_mono _ h

theorem passCap_ge (n M : ℕ) : M ≤ passCap n M := putIter_ge _ _

/-- `q` threshold passes of `Pol.join` over at most `n` tiers. -/
def joinCap : ℕ → ℕ → ℕ → ℕ
  | 0, _, M => M
  | q + 1, n, M => passCap n (joinCap q n M)

theorem joinCap_succ (q n M : ℕ) : joinCap (q + 1) n M = passCap n (joinCap q n M) := rfl

theorem joinCap_ge (q n M : ℕ) : M ≤ joinCap q n M := by
  induction q with
  | zero => simp [joinCap]
  | succ q ih =>
    rw [joinCap_succ]
    exact le_trans ih (passCap_ge _ _)

theorem joinCap_mono (q n : ℕ) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    joinCap q n M₁ ≤ joinCap q n M₂ := by
  induction q with
  | zero => exact h
  | succ q ih =>
    rw [joinCap_succ, joinCap_succ]
    exact passCap_mono ih

theorem joinCap_le_succ (q n M : ℕ) : joinCap q n M ≤ joinCap (q + 1) n M := by
  rw [joinCap_succ]
  exact passCap_ge _ _

theorem joinCap_le_joinCap {q₁ q₂ n M : ℕ} (h : q₁ ≤ q₂) :
    joinCap q₁ n M ≤ joinCap q₂ n M := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
  subst hc
  have aux : ∀ c : ℕ, joinCap q₁ n M ≤ joinCap (q₁ + c) n M := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      calc joinCap q₁ n M ≤ joinCap (q₁ + c) n M := ih
        _ ≤ joinCap ((q₁ + c) + 1) n M := joinCap_le_succ _ _ _
  exact aux c

theorem joinCap_mono_left {q n₁ n₂ M : ℕ} (h : n₁ ≤ n₂) :
    joinCap q n₁ M ≤ joinCap q n₂ M := by
  induction q with
  | zero => simp [joinCap]
  | succ q ih =>
    rw [joinCap_succ, joinCap_succ]
    exact (passCap_le_passCap (M := joinCap q n₁ M) h).trans
      (passCap_mono (n := n₂) (M₁ := joinCap q n₁ M) (M₂ := joinCap q n₂ M) ih)

theorem joinCap_add (q q' n M : ℕ) :
    joinCap q n (joinCap q' n M) ≤ joinCap (q + q') n M := by
  induction q with
  | zero => simp [joinCap]
  | succ q ih =>
    rw [joinCap_succ]
    rw [show q + 1 + q' = (q + q') + 1 from by omega, joinCap_succ]
    exact passCap_mono ih


/-- The `Tier.mul` cap: factor bits add, monomials are the pruned products. -/
def mulCap (M : ℕ) : ℕ := 2 * M + 2 + max M (max M (M * M))

/-- `mulCap` is monotone: its only nonlinear part is `M * M`. -/
theorem mulCap_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : mulCap M₁ ≤ mulCap M₂ := by
  have h1 : M₁ ≤ Max.max M₂ (Max.max M₂ (M₂ * M₂)) := Nat.le_trans h (Nat.le_max_left _ _)
  have h2 : M₁ * M₁ ≤ Max.max M₂ (Max.max M₂ (M₂ * M₂)) :=
    Nat.le_trans (Nat.mul_le_mul h h)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hmax : Max.max M₁ (Max.max M₁ (M₁ * M₁)) ≤ Max.max M₂ (Max.max M₂ (M₂ * M₂)) :=
    Nat.max_le.2 ⟨h1, Nat.max_le.2 ⟨h1, h2⟩⟩
  show 2 * M₁ + 2 + Max.max M₁ (Max.max M₁ (M₁ * M₁)) ≤
    2 * M₂ + 2 + Max.max M₂ (Max.max M₂ (M₂ * M₂))
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.le_refl _)) hmax

theorem mulCap_ge (M : ℕ) : M ≤ mulCap M := by
  show M ≤ 2 * M + 2 + max M (max M (M * M))
  omega

end QL.MLKEMn256
