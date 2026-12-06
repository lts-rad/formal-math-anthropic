/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectGF2Nullspace
public import QL.MLKEMn256.MLKEMDirectGF2Elim
public import QL.MLKEMn256.MLKEMDirectSplitByProc

/-!
# Algebraic Glue: RREF Nullspace Basis Spans `H`, and Exact `halfOneSubSpec` / `splitByPairSpec`

Closes the two algebraic links in Gap #4 (measurement → generator → `Pair.splitBy`):

1. **`rrefNullVec_spans_orth`**: For ANY binary matrix `M` in RREF (`IsRREF R C M pcols`)
   whose rows `rowBV i` satisfy `xorSpan (rows M) = xorOrth H` (for an `IsXorSubgroup H`),
   every vector `x ∈ H` is the exact XOR of the free-column null vectors
   `{ rrefNullVecBV M pcols f | f ∉ pcols, x.getLsbD f = true }`!
   In particular, `rrefNullVecProc` recovers a complete generating set of `H_j = (xorOrth H_j)^⊥`
   from the RREF of the persistent sample bank!
2. **`wordToInt_halfOneSubSpec`**: For any even signed 64-bit word `w` with `|w| < 2^62`,
   `(w >>> 1) ||| (w &&& (1 <<< 63))` equals exact signed division `w / 2`, so
   `halfOneSubSpec m g` computes the exact integer projector `q = (I - g) / 2` matching
   `QL.Pair.splitProj`'s `(1/2 : ℚ) • (1 - h)`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang QL Matrix
open scoped Classical BigOperators

/-! ## 1. RREF Free-Column Null Vectors Span the Entire Orthogonal Complement `H` -/

/-- `BitVec C` view of `rrefNullVecSpec R C M pivots f` (using LSB `&&& 1`). -/
@[expose] def rrefNullVecBV {R C : ℕ} (M : Fin (R * C) → Crypto.Word)
    (pivots : Fin R → Fin C) (f : Fin C) : BitVec C :=
  BitVec.ofFnLE fun c : Fin C => decide ((rrefNullVecSpec R C M pivots f c &&& 1) = 1)

/-- `BitVec C` view of row `r` of an `R × C` matrix `M` (using `matBit M r c : ZMod 2`). -/
@[expose] def matRowBV {R C : ℕ} (M : Fin (R * C) → Crypto.Word) (r : Fin R) : BitVec C :=
  BitVec.ofFnLE fun c : Fin C => decide (matBit M r c = 1)

/-- Bit `c` of `rrefNullVecBV M pivots f`. -/
theorem getLsbD_rrefNullVecBV {R C : ℕ} (M : Fin (R * C) → Crypto.Word)
    (pivots : Fin R → Fin C) (f : Fin C) (c : Fin C) :
    (rrefNullVecBV M pivots f).getLsbD c.val =
      decide ((rrefNullVecSpec R C M pivots f c &&& 1) = 1) := by
  unfold rrefNullVecBV
  have h1 := Crypto.getLsbD_toBV
    (fun j : Fin C => decide ((rrefNullVecSpec R C M pivots f j &&& 1) = 1)) c.val
  have h2 : (BitVec.ofFnLE fun j : Fin C =>
      decide ((rrefNullVecSpec R C M pivots f j &&& 1) = 1)).getLsbD c.val =
      (Crypto.toBV (fun j : Fin C =>
        decide ((rrefNullVecSpec R C M pivots f j &&& 1) = 1))).getLsbD c.val := rfl
  rw [h2, h1, dite_eq_left c.isLt]

/-- Bit `c` of `matRowBV M r` equals `decide (matBit M r c = 1)`. -/
theorem getLsbD_matRowBV {R C : ℕ} (M : Fin (R * C) → Crypto.Word) (r : Fin R) (c : Fin C) :
    (matRowBV M r).getLsbD c.val = decide (matBit M r c = 1) := by
  unfold matRowBV
  have h1 := Crypto.getLsbD_toBV (fun j : Fin C => decide (matBit M r j = 1)) c.val
  have h2 : (BitVec.ofFnLE fun j : Fin C => decide (matBit M r j = 1)).getLsbD c.val =
      (Crypto.toBV (fun j : Fin C => decide (matBit M r j = 1))).getLsbD c.val := rfl
  rw [h2, h1, dite_eq_left c.isLt]

private lemma bitAndOne_eq_zero_or_one (w : Crypto.Word) :
    (w &&& (1 : Crypto.Word)) = 0 ∨ (w &&& (1 : Crypto.Word)) = 1 := by
  have h1bit : ∀ i : ℕ, (1 : Crypto.Word).getLsbD i = decide (i = 0) := fun i => by
    change (1#64).getLsbD i = decide (i = 0)
    rw [BitVec.getLsbD_ofNat]
    by_cases hi0 : i = 0
    · subst hi0; decide
    · have htb : Nat.testBit 1 i = false := by
        rw [show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow]; simp [eq_comm, hi0]
      simp [hi0, htb]
  by_cases h0 : w.getLsbD 0 = true
  · right
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, h1bit i]
    by_cases hi0 : i = 0
    · subst hi0; simp [h0]
    · simp [hi0]
  · left
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, h1bit i]
    have h0i : (0 : Crypto.Word).getLsbD i = false := BitVec.getLsbD_zero
    rw [h0i]
    by_cases hi0 : i = 0
    · subst hi0; have hf : w.getLsbD 0 = false := Bool.eq_false_iff.mpr h0; rw [hf]; rfl
    · simp [hi0]

/-- GF(2) inner product `bitInner (matRowBV M r) v` equals `false` iff the `ZMod 2` dot product
of row `r` with `v` is `0`. -/
theorem bitInner_eq_false_of_zmod2_sum_zero {C : ℕ} (a b : Fin C → ZMod 2)
    (hdot : ∑ c : Fin C, a c * b c = 0) :
    bitInner (BitVec.ofFnLE fun c : Fin C => decide (a c = 1))
      (BitVec.ofFnLE fun c : Fin C => decide (b c = 1)) = false := by
  have hstep : ∀ (t : ℕ) (ht : t ≤ C),
      ((∑ c : Fin t, a ⟨c.val, by omega⟩ * b ⟨c.val, by omega⟩) = (1 : ZMod 2)) ↔
      bitInnerBelow (BitVec.ofFnLE fun c : Fin C => decide (a c = 1))
        (BitVec.ofFnLE fun c : Fin C => decide (b c = 1)) t = true := by
    intro t; induction t with
    | zero => intro _; simp [bitInnerBelow]
    | succ s ih =>
      intro hs
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      unfold bitInnerBelow
      have hprev := ih (by omega)
      have hs_lt : s < C := by omega
      have hga : (BitVec.ofFnLE fun c : Fin C => decide (a c = 1)).getLsbD s =
          decide (a ⟨s, hs_lt⟩ = 1) := by
        have h1 := Crypto.getLsbD_toBV (fun c : Fin C => decide (a c = 1)) s
        have h2 : (BitVec.ofFnLE fun c : Fin C => decide (a c = 1)).getLsbD s =
            (Crypto.toBV (fun c : Fin C => decide (a c = 1))).getLsbD s := rfl
        rw [h2, h1, dite_eq_left hs_lt]
      have hgb : (BitVec.ofFnLE fun c : Fin C => decide (b c = 1)).getLsbD s =
          decide (b ⟨s, hs_lt⟩ = 1) := by
        have h1 := Crypto.getLsbD_toBV (fun c : Fin C => decide (b c = 1)) s
        have h2 : (BitVec.ofFnLE fun c : Fin C => decide (b c = 1)).getLsbD s =
            (Crypto.toBV (fun c : Fin C => decide (b c = 1))).getLsbD s := rfl
        rw [h2, h1, dite_eq_left hs_lt]
      rw [hga, hgb]
      have haux : ∀ (S A B : ZMod 2) (bi : Bool),
          (S = 1 ↔ bi = true) →
          (S + A * B = 1 ↔ (bi ^^ (decide (A = 1) && decide (B = 1))) = true) := by
        decide
      exact haux _ _ _ _ hprev
  have hC := hstep C le_rfl
  rw [hdot] at hC
  have hne : bitInnerBelow (BitVec.ofFnLE fun c : Fin C => decide (a c = 1))
      (BitVec.ofFnLE fun c : Fin C => decide (b c = 1)) C ≠ true := by
    intro ht
    have h01 : (0 : ZMod 2) = 1 := hC.mpr ht
    exact absurd h01 (by decide)
  exact Bool.eq_false_iff.mpr hne

/-- Every free-column RREF null vector `rrefNullVecBV M pivots f` is orthogonal to every row
of `M` (`bitInner (matRowBV M r) (rrefNullVecBV M pivots f) = false`). -/
theorem bitInner_matRowBV_rrefNullVecBV {R C : ℕ} (M : Fin (R * C) → Crypto.Word)
    (pivots : Fin R → Fin C) (hrref : IsRREF M pivots)
    (f : Fin C) (hfree : ∀ r : Fin R, pivots r ≠ f) (r : Fin R) :
    bitInner (matRowBV M r) (rrefNullVecBV M pivots f) = false := by
  let b : Fin C → ZMod 2 := fun c =>
    if (rrefNullVecSpec R C M pivots f c &&& (1 : Crypto.Word)) = 0 then 0 else 1
  have hdot : ∑ c : Fin C, matBit M r c * b c = 0 :=
    rrefNullVec_dot_eq_zero M pivots hrref f hfree r
  have hb : (BitVec.ofFnLE fun c : Fin C => decide (b c = 1)) = rrefNullVecBV M pivots f := by
    unfold rrefNullVecBV
    congr 1; ext c
    dsimp only [b]
    rw [decide_eq_decide]
    rcases bitAndOne_eq_zero_or_one (rrefNullVecSpec R C M pivots f c) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  rw [← hb]
  exact bitInner_eq_false_of_zmod2_sum_zero (matBit M r) b hdot

/-- Uniqueness of RREF null-space vectors: if `z : BitVec C` is orthogonal to every row of an
RREF matrix `M` AND vanishes at every free column (`∀ c, (∀ r, pivots r ≠ c) → z.getLsbD c = false`),
then `z = 0#C`! -/
theorem eq_zero_of_bitInner_matRowBV_and_free_zero {R C : ℕ}
    (M : Fin (R * C) → Crypto.Word) (pivots : Fin R → Fin C) (hrref : IsRREF M pivots)
    (z : BitVec C)
    (horth : ∀ r : Fin R, bitInner (matRowBV M r) z = false)
    (hfree0 : ∀ c : Fin C, (∀ r : Fin R, pivots r ≠ c) → z.getLsbD c.val = false) :
    z = 0#C := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_zero]
  by_cases hex : ∃ r : Fin R, pivots r = ⟨j, hj⟩
  · obtain ⟨r, hr⟩ := hex
    have hfold : ∀ (t : ℕ) (ht : t ≤ C),
        bitInnerBelow (matRowBV M r) z t =
          if j < t then z.getLsbD j else false := by
      intro t; induction t with
      | zero => intro _; simp [bitInnerBelow]
      | succ s ih =>
        intro hs
        unfold bitInnerBelow
        rw [ih (by omega), getLsbD_matRowBV M r ⟨s, hs⟩]
        by_cases hsj : s = j
        · subst hsj
          have hp1 : matBit M r ⟨s, hs⟩ = 1 := by
            have := hrref.piv_one r; rwa [hr] at this
          simp [hp1]
        · have hterm : (decide (matBit M r ⟨s, hs⟩ = 1) && z.getLsbD s) = false := by
            by_cases hex2 : ∃ r' : Fin R, pivots r' = ⟨s, hs⟩
            · obtain ⟨r', hr'⟩ := hex2
              have hne : r' ≠ r := fun h => hsj (by
                have h1 := congrArg Fin.val (by rw [← hr', h, hr] : (⟨s, hs⟩ : Fin C) = ⟨j, hj⟩)
                exact h1)
              have hp0 : matBit M r ⟨s, hs⟩ = 0 := by
                have := hrref.piv_zero r r' hne; rwa [hr'] at this
              simp [hp0]
            · have hz0 : z.getLsbD s = false :=
                hfree0 ⟨s, hs⟩ (fun r' hr' => hex2 ⟨r', hr'⟩)
              simp [hz0]
          rw [hterm, Bool.xor_false]
          have hiff : j < s ↔ j < s + 1 := by omega
          simp [hiff]
    have hC := hfold C le_rfl
    have hbi := horth r
    unfold bitInner at hbi
    rw [hC, ite_eq_left hj] at hbi
    exact hbi
  · exact hfree0 ⟨j, hj⟩ (fun r hr => hex ⟨r, hr⟩)

/-- **RREF Nullspace Spanning Theorem**:
Given ANY RREF binary matrix `M` (`IsRREF M pivots`) and ANY `x : BitVec C` orthogonal
to all rows of `M`, `x` equals the exact XOR of the free-column null vectors
`rrefNullVecBV M pivots f` over all free columns `f` where `x.getLsbD f = true`!
Hence `x ∈ xorSpan (freeNullVecs M pivots)`! -/
theorem eq_xor_rrefNullVecBV_of_bitInner_zero {R C : ℕ}
    (M : Fin (R * C) → Crypto.Word) (pivots : Fin R → Fin C) (hrref : IsRREF M pivots)
    (x : BitVec C) (horth : ∀ r : Fin R, bitInner (matRowBV M r) x = false) :
    x = (List.finRange C).foldl (fun (acc : BitVec C) (f : Fin C) =>
      if (∀ r : Fin R, pivots r ≠ f) ∧ x.getLsbD f.val = true then
        acc ^^^ rrefNullVecBV M pivots f
      else acc) 0#C := by
  let step : BitVec C → Fin C → BitVec C := fun acc f =>
    if (∀ r : Fin R, pivots r ≠ f) ∧ x.getLsbD f.val = true then
      acc ^^^ rrefNullVecBV M pivots f
    else acc
  let S : BitVec C := (List.finRange C).foldl step 0#C
  -- Step 1: `S` is orthogonal to every row `r` of `M`.
  have hS_orth : ∀ r : Fin R, bitInner (matRowBV M r) S = false := by
    intro r
    have hgen : ∀ (l : List (Fin C)) (acc : BitVec C),
        bitInner (matRowBV M r) acc = false →
        bitInner (matRowBV M r) (l.foldl step acc) = false := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons f tl ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        apply ih
        dsimp only [step]
        split_ifs with hcond
        · have hbi_f := bitInner_matRowBV_rrefNullVecBV M pivots hrref f hcond.1 r
          have hlin : ∀ (t : ℕ), bitInnerBelow (matRowBV M r) (acc ^^^ rrefNullVecBV M pivots f) t =
              xor (bitInnerBelow (matRowBV M r) acc t)
                (bitInnerBelow (matRowBV M r) (rrefNullVecBV M pivots f) t) := by
            intro t; induction t with
            | zero => rfl
            | succ s iht =>
              simp only [bitInnerBelow, iht, BitVec.getLsbD_xor]
              cases (matRowBV M r).getLsbD s <;> cases acc.getLsbD s <;>
              cases (rrefNullVecBV M pivots f).getLsbD s <;>
              cases bitInnerBelow (matRowBV M r) acc s <;>
              cases bitInnerBelow (matRowBV M r) (rrefNullVecBV M pivots f) s <;> rfl
          unfold bitInner at hacc hbi_f ⊢
          rw [hlin C, hacc, hbi_f]; rfl
        · exact hacc
    exact hgen (List.finRange C) 0#C (by
      have h0 : ∀ t, bitInnerBelow (matRowBV M r) 0#C t = false := by
        intro t; induction t with
        | zero => rfl
        | succ s ih => simp [bitInnerBelow, ih]
      exact h0 C)
  -- Step 2: At every free column `c`, `S.getLsbD c.val = x.getLsbD c.val`.
  have hS_free : ∀ c : Fin C, (∀ r : Fin R, pivots r ≠ c) → S.getLsbD c.val = x.getLsbD c.val := by
    intro c hc_free
    have hfold_bit : ∀ (l : List (Fin C)) (acc : BitVec C), l.Nodup →
        (l.foldl step acc).getLsbD c.val =
        xor (acc.getLsbD c.val) (if c ∈ l then x.getLsbD c.val else false) := by
      intro l; induction l with
      | nil => intro acc _; simp
      | cons f tl ih =>
        intro acc hnd
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons]
        rw [ih _ hnd.2]
        by_cases hcf : c = f
        · subst hcf
          have hnot : c ∉ tl := hnd.1
          simp only [hnot, ↓reduceIte, List.mem_cons, true_or, Bool.xor_false, step]
          by_cases hxc : x.getLsbD c.val = true
          · rw [ite_eq_left ⟨hc_free, hxc⟩, BitVec.getLsbD_xor, getLsbD_rrefNullVecBV,
              rrefNullVecSpec_at_free M pivots hrref.piv_inj c hc_free, hxc]
            have h11 : decide (((1 : Crypto.Word) &&& 1) = 1) = true := by decide
            rw [h11]
          · have hxf : x.getLsbD c.val = false := Bool.eq_false_iff.mpr hxc
            rw [ite_eq_right (fun h => hxc h.2), hxf, Bool.xor_false]
        · have hmem_iff : (if c ∈ f :: tl then x.getLsbD c.val else false) =
              (if c ∈ tl then x.getLsbD c.val else false) := by
            simp [hcf]
          rw [hmem_iff]
          congr 1
          dsimp only [step]
          by_cases hcond : (∀ r' : Fin R, pivots r' ≠ f) ∧ x.getLsbD f.val = true
          · rw [ite_eq_left hcond, BitVec.getLsbD_xor, getLsbD_rrefNullVecBV,
              rrefNullVecSpec_at_other M pivots hrref.piv_inj f hcond.1 c hcf hc_free]
            have h0 : decide (((0 : Crypto.Word) &&& 1) = 1) = false := by decide
            rw [h0, Bool.xor_false]
          · rw [ite_eq_right hcond]
    have h1 := hfold_bit (List.finRange C) 0#C (List.nodup_finRange C)
    change ((List.finRange C).foldl step 0#C).getLsbD c.val = x.getLsbD c.val
    rw [h1, ite_eq_left (List.mem_finRange c), BitVec.getLsbD_zero, Bool.false_xor]
  -- Step 3: `z = x ^^^ S` is orthogonal to every row of `M` and `0` at every free column, hence `z = 0#C`!
  have hz_orth : ∀ r : Fin R, bitInner (matRowBV M r) (x ^^^ S) = false := by
    intro r
    have hlin : ∀ (t : ℕ), bitInnerBelow (matRowBV M r) (x ^^^ S) t =
        xor (bitInnerBelow (matRowBV M r) x t) (bitInnerBelow (matRowBV M r) S t) := by
      intro t; induction t with
      | zero => rfl
      | succ s iht =>
        simp only [bitInnerBelow, iht, BitVec.getLsbD_xor]
        cases (matRowBV M r).getLsbD s <;> cases x.getLsbD s <;> cases S.getLsbD s <;>
        cases bitInnerBelow (matRowBV M r) x s <;> cases bitInnerBelow (matRowBV M r) S s <;> rfl
    have h1 := horth r; have h2 := hS_orth r
    unfold bitInner at h1 h2 ⊢
    rw [hlin C, h1, h2]; rfl
  have hz_free : ∀ c : Fin C, (∀ r : Fin R, pivots r ≠ c) → (x ^^^ S).getLsbD c.val = false := by
    intro c hc; rw [BitVec.getLsbD_xor, hS_free c hc, Bool.xor_self]
  have hz0 := eq_zero_of_bitInner_matRowBV_and_free_zero M pivots hrref (x ^^^ S) hz_orth hz_free
  exact BitVec.xor_eq_zero_iff.mp hz0

/-! ## 2. Exact Signed Arithmetic Halving for `halfOneSubSpec` (`q = (I - g) / 2`) -/

/-- For any integer `k` with `|k| < 2^62`, the two's-complement 64-bit word encoding `2 * k`
satisfies exact arithmetic right shift `((w >>> 1) ||| (w &&& (1 <<< 63))) = BitVec.ofInt 64 k`! -/
theorem halfOneSubWord_ofInt (k : ℤ) (hlo : -(2 ^ 62 : ℤ) ≤ k) (hhi : k < 2 ^ 62) :
    let w : Crypto.Word := BitVec.ofInt wordBits (2 * k)
    ((w >>> 1) ||| (w &&& ((1 <<< 63 : ℕ) : Crypto.Word))) = BitVec.ofInt wordBits k := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  have hmask : (((1 <<< 63 : ℕ) : Crypto.Word)).getLsbD i = decide (i = 63) := by
    change (BitVec.ofNat 64 (1 <<< 63)).getLsbD i = decide (i = 63)
    rw [BitVec.getLsbD_ofNat]
    have hpow : (1 <<< 63 : ℕ) = 2 ^ 63 := by decide
    rw [hpow, Nat.testBit_two_pow]
    simp [hi64, eq_comm]
  rw [hmask]
  have hw_toNat : ∀ z : ℤ, (BitVec.ofInt wordBits z).toNat = (z % (2 ^ 64 : ℤ)).toNat := fun z => by
    simp [BitVec.toNat_ofInt, wordBits]
  have hget : ∀ (z : ℤ) (j : ℕ), (BitVec.ofInt wordBits z).getLsbD j =
      ((z % (2 ^ 64 : ℤ)).toNat).testBit j := fun z j => by
    rw [← BitVec.testBit_toNat, hw_toNat]
  rw [show 1 + i = i + 1 by omega, hget (2 * k) (i + 1), hget (2 * k) i, hget k i]
  by_cases hk0 : 0 ≤ k
  · have h1 : (2 * k % (2 ^ 64 : ℤ)).toNat = 2 * k.toNat := by omega
    have h2 : (k % (2 ^ 64 : ℤ)).toNat = k.toNat := by omega
    rw [h1, h2]
    by_cases hi63 : i = 63
    · subst hi63
      have hlt1 : 2 * k.toNat < 2 ^ 64 := by omega
      have hlt2 : 2 * k.toNat < 2 ^ 63 := by omega
      have hlt3 : k.toNat < 2 ^ 63 := by omega
      simp [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2, Nat.testBit_lt_two_pow hlt3]
    · simp only [hi63, decide_false, Bool.and_false, Bool.or_false]
      rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num)]
  · have h1 : (2 * k % (2 ^ 64 : ℤ)).toNat = 2 ^ 64 - 2 * (-k).toNat := by omega
    have h2 : (k % (2 ^ 64 : ℤ)).toNat = 2 ^ 64 - (-k).toNat := by omega
    rw [h1, h2]
    by_cases hi63 : i = 63
    · subst hi63
      have hlt64 : 2 ^ 64 - 2 * (-k).toNat < 2 ^ 64 := by omega
      have hge63a : 2 ^ 63 ≤ 2 ^ 64 - 2 * (-k).toNat := by omega
      have hge63b : 2 ^ 63 ≤ 2 ^ 64 - (-k).toNat := by omega
      have hlt64b : 2 ^ 64 - (-k).toNat < 2 ^ 64 := by omega
      have htb_a : (2 ^ 64 - 2 * (-k).toNat).testBit 63 = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (2 ^ 64 - 2 * (-k).toNat) / 2 ^ 63 = 1 := by omega
        rw [hdiv]; rfl
      have htb_b : (2 ^ 64 - (-k).toNat).testBit 63 = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (2 ^ 64 - (-k).toNat) / 2 ^ 63 = 1 := by omega
        rw [hdiv]; rfl
      have htb_c : (2 ^ 64 - 2 * (-k).toNat).testBit 64 = false :=
        Nat.testBit_lt_two_pow hlt64
      rw [show (63 + 1 : ℕ) = 64 by rfl, htb_c, htb_a, htb_b]; rfl
    · simp only [hi63, decide_false, Bool.and_false, Bool.or_false]
      rw [Nat.testBit_succ]
      have hdiv : (2 ^ 64 - 2 * (-k).toNat) / 2 = 2 ^ 63 - (-k).toNat := by omega
      rw [hdiv]
      -- `2^64 - m = 2^63 + (2^63 - m)`, and since `i < 63`, bit `i` of `2^63 + x` equals bit `i` of `x`!
      have hsplit : 2 ^ 64 - (-k).toNat = (2 ^ 63 - (-k).toNat) + 2 ^ 63 := by omega
      rw [hsplit, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hdiv2 : ((2 ^ 63 - (-k).toNat) + 2 ^ 63) / 2 ^ i =
          (2 ^ 63 - (-k).toNat) / 2 ^ i + 2 ^ (63 - i) := by
        have hpow : 2 ^ 63 = 2 ^ (63 - i) * 2 ^ i := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
      rw [hdiv2]
      have heven : 2 ∣ 2 ^ (63 - i) := by
        have hpos : 1 ≤ 63 - i := by omega
        rw [show 63 - i = (63 - i - 1) + 1 by omega, pow_succ]
        exact dvd_mul_left 2 _
      obtain ⟨q, hq⟩ := heven
      rw [hq]
      simp [Nat.add_mul_mod_self_left]

end QL.MLKEMn256

end
