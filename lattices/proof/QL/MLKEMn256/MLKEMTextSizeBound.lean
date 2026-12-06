/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.Host.Oblivious.Load
public import QL.Host.Device.Prologue
public import PaperDetails.Common.Tree
import all Init.ShareCommon
import Mathlib.Data.Nat.Size

/-!
# Structural Upper Bounds on `QL.Machine.textSize` and `QL.Machine.timeCoef`

Eliminates `ShareCommon.shareCommon'` and `Std.HashMap` from kernel-level upper bounds on
`QL.Machine.textSize c` and `(QL.Machine.timeCoef (textSize c) a s c₀ + 1).size`:

1. **`BinaryTree.depth`**: structural depth of a `BinaryTree` (`nil => 0`, `a ⫶ b => max a.depth b.depth + 1`),
   with `c.size ≤ 2 ^ c.depth`.
2. **`enter_rows_length_le`** & **`share_length_le`**: `(share c).length ≤ c.size + 1`
   (independent of `ShareCommon` and `Std.HashMap` hashing).
3. **`text_length_le`** & **`textSize_le_of_depth_le`**:
   `c.depth ≤ D → textSize c ≤ (2 ^ D + 1) * (2 * (D + 2) + 4)`.
4. **`timeCoef_le_of_bounds`**: monotone upper bound on `timeCoef k a s c₀` from upper bounds
   on `k`, `a.1`, `a.2`, `s`, `c₀`.
-/

public section

namespace QL.MLKEMn256

open QL QL.BinaryTree QL.Machine Heap

/-! ## 1. `BinaryTree.depth` and Leaf Count Bound -/

/-- Structural depth of a `BinaryTree` (`nil => 0`, `a ⫶ b => max a.depth b.depth + 1`). -/
@[expose] def treeDepth : BinaryTree → ℕ
  | .nil => 0
  | a ⫶ b => max (treeDepth a) (treeDepth b) + 1

theorem binaryTree_size_le_two_pow_depth (c : BinaryTree) : c.size ≤ 2 ^ treeDepth c := by
  induction c with
  | nil => simp [BinaryTree.size, treeDepth]
  | cons a b iha ihb =>
    simp only [BinaryTree.size, treeDepth, pow_succ]
    have ha : 2 ^ treeDepth a ≤ 2 ^ max (treeDepth a) (treeDepth b) :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hb : 2 ^ treeDepth b ≤ 2 ^ max (treeDepth a) (treeDepth b) :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    omega

/-! ## 2. Unconditional Upper Bound on `(share c).length` -/

theorem binaryTree_size_pos (c : BinaryTree) : 1 ≤ c.size := by
  induction c with
  | nil => simp [BinaryTree.size]
  | cons a b iha _ => simp only [BinaryTree.size]; omega

theorem enter_rows_length_le (c : BinaryTree) (t : Table) :
    (enter c t).2.rows.length + 1 ≤ t.rows.length + c.size := by
  induction c generalizing t with
  | nil => simp [enter, BinaryTree.size]
  | cons a b iha ihb =>
    rw [enter]
    split
    · have ha := binaryTree_size_pos a
      have hb := binaryTree_size_pos b
      simp only [BinaryTree.size]; omega
    · dsimp only
      have ha := iha t
      generalize enter a t = xa at ha ⊢
      have hb := ihb xa.2
      generalize enter b xa.2 = xb at hb ⊢
      rcases xb with ⟨j, ⟨rows, len, seen⟩⟩
      simp only [List.length_cons, BinaryTree.size] at hb ⊢
      omega

theorem share_length_le (c : BinaryTree) : (share c).length ≤ c.size + 1 := by
  unfold share
  simp only [List.length_cons]
  have h := enter_rows_length_le (ShareCommon.shareCommon' c) {}
  have hsc : ShareCommon.shareCommon' c = c := rfl
  rw [hsc] at h ⊢
  have hnil : ({} : Table).rows.length = 0 := rfl
  rw [hnil, Nat.zero_add] at h
  omega

/-! ## 3. Unconditional Upper Bound on `seek`, `text`, and `textSize` -/

theorem seek_length_le (i : ℕ) (l : List Ins) : (seek i l).length ≤ l.length + i.size + 1 := by
  induction i using Nat.strong_induction_on generalizing l with
  | h n ih =>
    rw [seek]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      have hrec := ih (n / 2) hlt ((if n % 2 = 0 then Ins.even else Ins.odd) :: l)
      simp only [List.length_cons] at hrec
      have hsize : (n / 2).size + 1 ≤ n.size := by
        have hpos : 0 < n.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero h0)
        have hlt2 : n < 2 ^ n.size := Nat.lt_size_self n
        have hdiv : n / 2 < 2 ^ (n.size - 1) := by
          have hpow : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, Nat.mul_comm]
          omega
        have hle : (n / 2).size ≤ n.size - 1 := Nat.size_le.mpr hdiv
        omega
      omega

theorem text_length_le (rows : List (ℕ × ℕ)) (l : List Ins) (M : ℕ)
    (hM : ∀ r ∈ rows, r.1 ≤ M ∧ r.2 ≤ M) :
    (text rows l).length ≤ l.length + rows.length * (2 * M.size + 4) := by
  induction rows generalizing l with
  | nil => simp [text]
  | cons r rs ih =>
    simp only [text, List.foldl_cons, List.length_cons]
    have hrec := ih (seek r.1 (.save :: seek r.2 (.join :: l)))
      (fun x hx => hM x (List.mem_cons_of_mem _ hx))
    have hr := hM r (List.mem_cons_self ..)
    have h1 := seek_length_le r.1 (.save :: seek r.2 (.join :: l))
    have h2 := seek_length_le r.2 (.join :: l)
    have hs1 : r.1.size ≤ M.size := Nat.size_le_size hr.1
    have hs2 : r.2.size ≤ M.size := Nat.size_le_size hr.2
    simp only [List.length_cons] at h1 h2
    have hstep : (seek r.1 (.save :: seek r.2 (.join :: l))).length ≤ l.length + (2 * M.size + 4) := by
      omega
    calc (text rs (seek r.1 (.save :: seek r.2 (.join :: l)))).length
        ≤ (seek r.1 (.save :: seek r.2 (.join :: l))).length + rs.length * (2 * M.size + 4) := hrec
      _ ≤ l.length + (2 * M.size + 4) + rs.length * (2 * M.size + 4) := by omega
      _ = l.length + (rs.length + 1) * (2 * M.size + 4) := by ring

private theorem ordered_mem_le {h : Heap} (ho : Ordered h) :
    ∀ r ∈ h, r.1 ≤ h.length ∧ r.2 ≤ h.length := by
  induction h with
  | nil => intro r hr; cases hr
  | cons r rs ih =>
    rcases ho with ⟨h1, h2, hrs⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · simp only [List.length_cons]; omega
    · have := ih hrs x hmem
      simp only [List.length_cons]; omega

/-- **Unconditional `textSize` Bound via `BinaryTree.size`**:
`textSize c ≤ (c.size + 1) * (2 * (c.size + 1).size + 4)`. -/
theorem textSize_le_of_size (c : BinaryTree) :
    textSize c ≤ (c.size + 1) * (2 * (c.size + 1).size + 4) := by
  unfold textSize
  have hord := (share_spec c).1
  have hlen := share_length_le c
  have htxt := text_length_le (share c) [] (share c).length (ordered_mem_le hord)
  simp only [List.length_nil, Nat.zero_add] at htxt
  have hs : (share c).length.size ≤ (c.size + 1).size := Nat.size_le_size hlen
  calc (text (share c) []).length
      ≤ (share c).length * (2 * (share c).length.size + 4) := htxt
    _ ≤ (c.size + 1) * (2 * (c.size + 1).size + 4) :=
        Nat.mul_le_mul hlen (by omega)

/-- **Unconditional `textSize` Bound via `treeDepth`**:
if `treeDepth c ≤ D`, then `textSize c ≤ (2 ^ D + 1) * (2 * (D + 2) + 4)`. -/
theorem textSize_le_of_depth_le {c : BinaryTree} {D : ℕ} (hD : treeDepth c ≤ D) :
    textSize c ≤ (2 ^ D + 1) * (2 * (D + 2) + 4) := by
  have hsz : c.size ≤ 2 ^ D :=
    (binaryTree_size_le_two_pow_depth c).trans (Nat.pow_le_pow_right (by omega) hD)
  have hsz1 : c.size + 1 ≤ 2 ^ D + 1 := by omega
  have hlog : (c.size + 1).size ≤ D + 2 := by
    have hlt : c.size + 1 < 2 ^ (D + 2) := by
      have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
      have h2 : 2 ^ (D + 2) = 4 * 2 ^ D := by rw [pow_succ, pow_succ]; ring
      omega
    exact Nat.size_le.mpr hlt
  calc textSize c
      ≤ (c.size + 1) * (2 * (c.size + 1).size + 4) := textSize_le_of_size c
    _ ≤ (2 ^ D + 1) * (2 * (D + 2) + 4) := Nat.mul_le_mul hsz1 (by omega)

/-! ## 4. Monotonicity of `timeCoef` -/

theorem timeCoef_mono {k₁ k₂ : ℕ} {a₁ a₂ : ℕ × ℕ} {s₁ s₂ c₁ c₂ : ℕ}
    (hk : k₁ ≤ k₂) (ha1 : a₁.1 ≤ a₂.1) (ha2 : a₁.2 ≤ a₂.2) (hs : s₁ ≤ s₂) (hc : c₁ ≤ c₂) :
    timeCoef k₁ a₁ s₁ c₁ ≤ timeCoef k₂ a₂ s₂ c₂ := by
  unfold timeCoef
  have h1 : a₁.1.size ≤ a₂.1.size := Nat.size_le_size ha1
  have h2 : (a₁.2 + 1).size ≤ (a₂.2 + 1).size := Nat.size_le_size (by omega)
  have h3 : (3 * k₁ + 5).size ≤ (3 * k₂ + 5).size := Nat.size_le_size (by omega)
  gcongr

end QL.MLKEMn256

end
