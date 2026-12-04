/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectUnitaryActionSLP

/-!
# Formally Verified Reversible `BoolSLP` for Negacyclic Polynomial Multiplication mod `2^k`

Constructs the concrete, executable reversible `BoolSLP` computing any coefficient `r : Fin n`
of the negacyclic polynomial product `a * b ∈ (ℤ/2^kℤ)[X]/(X^n + 1)` (at NIST `n = 256, k = 15`),
built directly from `macMod2pKSLP` and `macSubMod2pKSLP` (`MLKEMDirectAddMod3329.lean` &
`MLKEMDirectUnitaryActionSLP.lean`), and compiles it 1-to-1 into native `List (Placed q Crypto.Gate)`:

1. **`negacyclicTermMod`**: exact `i`-th term contributing to `(a * b)[r] mod 2^k`:
   - `+ a[i] * b[r - i]` if `i ≤ r`
   - `+ ((2^k - a[i]) % 2^k) * b[r + n - i]` if `r < i` (since `X^n = -1`).
2. **`negacyclicPrefixSum`**: partial sum `∑_{i < t} negacyclicTermMod n k a b r i (mod 2^k)`.
3. **`negacyclicCoeffSLP n k hk r`**: concrete reversible `BoolSLP` chaining `n` stages of
   `macMod2pKSLP k` (`i ≤ r`) and `macSubMod2pKSLP k hk` (`r < i`) on disjoint per-stage scratch
   blocks, with:
   - Exact length bound: `(negacyclicCoeffSLP n k hk r).length ≤ n * (6 * k^2 + 12 * k + 1)`
     (at `n = 256, k = 15`: `≤ 391,936` native `{X, CNOT, CCX}` gates).
   - Exact functional correctness: **`evalBoolSLP_negacyclicCoeffSLP`** proves that for ANY
     `n`-coefficient polynomials `a, b` loaded into the input registers (and zero-initialized
     ancillas), the output register equals `negacyclicPrefixSum n k a b r n` while preserving
     every bit of `a` and `b`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix

/-! ## 1. Exact Mathematical Specification of Negacyclic Product Coefficient `r` -/

/-- The `i`-th term contributing to coefficient `r` of `a * b ∈ (ℤ/2^kℤ)[X]/(X^n + 1)`:
`a[i] * b[r - i]` when `i ≤ r`, and `((2^k - a[i]) % 2^k) * b[r + n - i]` when `r < i`. -/
@[expose] def negacyclicTermMod (n k : ℕ) (a b : Fin n → ℕ) (r : Fin n) (i : ℕ) (hi : i < n) : ℕ :=
  if hle : i ≤ r.val then
    a ⟨i, hi⟩ * b ⟨r.val - i, by omega⟩
  else
    ((2 ^ k - a ⟨i, hi⟩) % 2 ^ k) * b ⟨r.val + n - i, by omega⟩

/-- Partial sum of the first `t` terms of coefficient `r` of `a * b mod 2^k`. -/
@[expose] def negacyclicPrefixSum (n k : ℕ) (a b : Fin n → ℕ) (r : Fin n) : (t : ℕ) → t ≤ n → ℕ
  | 0, _ => 0
  | t + 1, ht =>
    (negacyclicPrefixSum n k a b r t (by omega) + negacyclicTermMod n k a b r t ht) % 2 ^ k

/-! ## 2. Wire Layout for `negacyclicCoeffSLP n k hk r` -/

/-- Number of scratch+output wires per stage `t ∈ {0, ..., n-1}`:
each stage gets its own disjoint block of `macSubNumWires k` wires (enough for both
`macMod2pKSLP k` and `macSubMod2pKSLP k hk`), with the stage's `k`-bit accumulator output
placed at the top `k` wires of the stage block. -/
@[expose] def negCoeffStageWidth (k : ℕ) : ℕ := macSubNumWires k

/-- Total wires for `negacyclicCoeffSLP n k`:
- `[0 .. n*k - 1]`: input polynomial `a` (`a[i]` at `[i*k .. (i+1)*k - 1]`)
- `[n*k .. 2*n*k - 1]`: input polynomial `b` (`b[j]` at `[n*k + j*k .. n*k + (j+1)*k - 1]`)
- `[2*n*k .. 2*n*k + k - 1]`: initial zero accumulator `Acc_0`
- `[2*n*k + k + t * stageWidth .. 2*n*k + k + (t+1) * stageWidth - 1]`: stage `t` block. -/
@[expose] def negCoeffNumWires (n k : ℕ) : ℕ :=
  2 * n * k + k + n * negCoeffStageWidth k

/-- Input wire `a[idx][bit]`. -/
@[expose] def negCoeffWireA (n k : ℕ) (idx : Fin n) (bit : Fin k) : Fin (negCoeffNumWires n k) :=
  ⟨idx.val * k + bit.val, by
    unfold negCoeffNumWires
    have h1 : idx.val * k + bit.val < n * k := by
      calc idx.val * k + bit.val < idx.val * k + k := by omega
        _ = (idx.val + 1) * k := by ring
        _ ≤ n * k := Nat.mul_le_mul_right k idx.isLt
    have h2 : 2 * n * k = n * k + n * k := by ring
    omega⟩

/-- Input wire `b[idx][bit]`. -/
@[expose] def negCoeffWireB (n k : ℕ) (idx : Fin n) (bit : Fin k) : Fin (negCoeffNumWires n k) :=
  ⟨n * k + idx.val * k + bit.val, by
    unfold negCoeffNumWires
    have h1 : idx.val * k + bit.val < n * k := by
      calc idx.val * k + bit.val < idx.val * k + k := by omega
        _ = (idx.val + 1) * k := by ring
        _ ≤ n * k := Nat.mul_le_mul_right k idx.isLt
    have h2 : 2 * n * k = n * k + n * k := by ring
    omega⟩

/-- Base offset of stage `t`'s private block (`t < n`). -/
@[expose] def negCoeffStageBase (n k t : ℕ) : ℕ :=
  2 * n * k + k + t * negCoeffStageWidth k

/-- Output wire of stage `t` (for `t = 0`: initial zero accumulator `[2*n*k .. 2*n*k + k - 1]`;
for `t = s + 1`: the output register of stage `s` inside stage `s`'s block). -/
@[expose] def negCoeffAccWire (n k : ℕ) (r : Fin n) :
    (t : ℕ) → t ≤ n → Fin k → Fin (negCoeffNumWires n k)
  | 0, _, bit => ⟨2 * n * k + bit.val, by unfold negCoeffNumWires; omega⟩
  | s + 1, hs, bit =>
    if s ≤ r.val then
      ⟨negCoeffStageBase n k s + (macWireOut k bit).val, by
        unfold negCoeffStageBase negCoeffNumWires negCoeffStageWidth macSubNumWires
        have h1 : (macWireOut k bit).val < macNumWires k := (macWireOut k bit).isLt
        have h2 : (s + 1) * (3 * k + (negNumWires k - k) + macNumWires k) ≤
            n * (3 * k + (negNumWires k - k) + macNumWires k) :=
          Nat.mul_le_mul_right _ hs
        have h3 : (s + 1) * (3 * k + (negNumWires k - k) + macNumWires k) =
            s * (3 * k + (negNumWires k - k) + macNumWires k) +
              (3 * k + (negNumWires k - k) + macNumWires k) := by ring
        omega⟩
    else
      ⟨negCoeffStageBase n k s + (macSubWireOut k bit).val, by
        unfold negCoeffStageBase negCoeffNumWires negCoeffStageWidth
        have h1 : (macSubWireOut k bit).val < macSubNumWires k := (macSubWireOut k bit).isLt
        have h2 : (s + 1) * macSubNumWires k ≤ n * macSubNumWires k := Nat.mul_le_mul_right _ hs
        have h3 : (s + 1) * macSubNumWires k = s * macSubNumWires k + macSubNumWires k := by ring
        omega⟩

private lemma negCoeffAccWire_lt_stageBase (n k : ℕ) (r : Fin n) (t : ℕ) (ht : t ≤ n) (bit : Fin k) :
    (negCoeffAccWire n k r t ht bit).val < negCoeffStageBase n k t := by
  cases t with
  | zero =>
    simp only [negCoeffAccWire, negCoeffStageBase]
    omega
  | succ s =>
    simp only [negCoeffAccWire, negCoeffStageBase, negCoeffStageWidth]
    split_ifs <;> dsimp only
    · have h1 : (macWireOut k bit).val < macNumWires k := (macWireOut k bit).isLt
      have h2 : (s + 1) * macSubNumWires k = s * macSubNumWires k + macSubNumWires k := by ring
      unfold macSubNumWires at h2 ⊢; omega
    · have h1 : (macSubWireOut k bit).val < macSubNumWires k := (macSubWireOut k bit).isLt
      have h2 : (s + 1) * macSubNumWires k = s * macSubNumWires k + macSubNumWires k := by ring
      omega

private lemma negCoeffAccWire_ge_inputs (n k : ℕ) (r : Fin n) (t : ℕ) (ht : t ≤ n) (bit : Fin k) :
    2 * n * k ≤ (negCoeffAccWire n k r t ht bit).val := by
  cases t with
  | zero => simp only [negCoeffAccWire]; omega
  | succ s => simp only [negCoeffAccWire, negCoeffStageBase]; split_ifs <;> dsimp only <;> omega

private lemma negCoeffAccWire_injective (n k : ℕ) (r : Fin n) (t : ℕ) (ht : t ≤ n) :
    Function.Injective (negCoeffAccWire n k r t ht) := by
  intro b₁ b₂ h
  cases t with
  | zero =>
    simp only [negCoeffAccWire] at h
    exact Fin.ext (by have := Fin.mk.inj h; omega)
  | succ s =>
    simp only [negCoeffAccWire] at h
    split_ifs at h with hs
    · have hval := congrArg Fin.val h; dsimp only at hval
      have hwo : (macWireOut k b₁).val = (macWireOut k b₂).val := by omega
      unfold macWireOut at hwo; dsimp only at hwo
      exact Fin.ext (by omega)
    · have hval := congrArg Fin.val h; dsimp only at hval
      have hwo : macSubWireOut k b₁ = macSubWireOut k b₂ := Fin.ext (by omega)
      unfold macSubWireOut at hwo
      have hm := macSubMacEmbed_injective k hwo
      have hmv := congrArg Fin.val hm
      unfold macWireOut at hmv; dsimp only at hmv
      exact Fin.ext (by omega)

/-! ## 3. Stage Embeddings for `macMod2pKSLP` (`s ≤ r`) and `macSubMod2pKSLP` (`r < s`) -/

/-- Embedding of `macMod2pKSLP k` for positive stage `s ≤ r.val` (`j = r - s`). -/
@[expose] def negCoeffMacEmbed (n k : ℕ) (r : Fin n) (s : ℕ) (hs : s < n) (hle : s ≤ r.val)
    (w : Fin (macNumWires k)) : Fin (negCoeffNumWires n k) :=
  if h1 : w.val < k then
    negCoeffWireA n k ⟨s, hs⟩ ⟨w.val, h1⟩
  else if h2 : w.val < 2 * k then
    negCoeffWireB n k ⟨r.val - s, by omega⟩ ⟨w.val - k, by omega⟩
  else if h3 : mulNumWires k ≤ w.val ∧ w.val < mulNumWires k + k then
    negCoeffAccWire n k r s (by omega) ⟨w.val - mulNumWires k, by omega⟩
  else
    ⟨negCoeffStageBase n k s + w.val, by
      unfold negCoeffStageBase negCoeffNumWires negCoeffStageWidth macSubNumWires
      have h1 : w.val < macNumWires k := w.isLt
      have h2 : (s + 1) * (3 * k + (negNumWires k - k) + macNumWires k) ≤
          n * (3 * k + (negNumWires k - k) + macNumWires k) :=
        Nat.mul_le_mul_right _ hs
      have h3 : (s + 1) * (3 * k + (negNumWires k - k) + macNumWires k) =
          s * (3 * k + (negNumWires k - k) + macNumWires k) +
            (3 * k + (negNumWires k - k) + macNumWires k) := by ring
      omega⟩

private lemma negCoeffWireA_lt (n k : ℕ) (idx : Fin n) (bit : Fin k) :
    (negCoeffWireA n k idx bit).val < n * k := by
  unfold negCoeffWireA; dsimp only
  calc idx.val * k + bit.val < idx.val * k + k := by omega
    _ = (idx.val + 1) * k := by ring
    _ ≤ n * k := Nat.mul_le_mul_right k idx.isLt

private lemma negCoeffWireB_bounds (n k : ℕ) (idx : Fin n) (bit : Fin k) :
    n * k ≤ (negCoeffWireB n k idx bit).val ∧ (negCoeffWireB n k idx bit).val < 2 * n * k := by
  unfold negCoeffWireB; dsimp only
  have h1 : idx.val * k + bit.val < n * k := by
    calc idx.val * k + bit.val < idx.val * k + k := by omega
      _ = (idx.val + 1) * k := by ring
      _ ≤ n * k := Nat.mul_le_mul_right k idx.isLt
  have h2 : 2 * n * k = n * k + n * k := by ring
  omega

theorem negCoeffMacEmbed_injective (n k : ℕ) (r : Fin n) (s : ℕ) (hs : s < n) (hle : s ≤ r.val) :
    Function.Injective (negCoeffMacEmbed n k r s hs hle) := by
  intro w₁ w₂ h
  unfold negCoeffMacEmbed at h
  have hA := fun b => negCoeffWireA_lt n k ⟨s, hs⟩ b
  have hB := fun b => negCoeffWireB_bounds n k ⟨r.val - s, by omega⟩ b
  have hAcc1 := fun b => negCoeffAccWire_ge_inputs n k r s (by omega) b
  have hAcc2 := fun b => negCoeffAccWire_lt_stageBase n k r s (by omega) b
  have h2n : 2 * n * k = 2 * (n * k) := by ring
  split_ifs at h with a1 b1 b2 b3 a2 b1' b2' b3' a3 b1'' b2'' b3'' b1''' b2''' b3'''
  · have := congrArg Fin.val h; unfold negCoeffWireA at this; dsimp only at this; exact Fin.ext (by omega)
  · exfalso; have := hA ⟨w₁.val, a1⟩; have := (hB ⟨w₂.val - k, by omega⟩).1; have := congrArg Fin.val h; omega
  · exfalso; have := hA ⟨w₁.val, a1⟩; have := hAcc1 ⟨w₂.val - mulNumWires k, by omega⟩; have := congrArg Fin.val h; omega
  · exfalso; have := hA ⟨w₁.val, a1⟩; have := congrArg Fin.val h; unfold negCoeffStageBase at this; dsimp only at this; omega
  · exfalso; have := (hB ⟨w₁.val - k, by omega⟩).1; have := hA ⟨w₂.val, b1'⟩; have := congrArg Fin.val h; omega
  · have := congrArg Fin.val h; unfold negCoeffWireB at this; dsimp only at this; exact Fin.ext (by omega)
  · exfalso; have := (hB ⟨w₁.val - k, by omega⟩).2; have := hAcc1 ⟨w₂.val - mulNumWires k, by omega⟩; have := congrArg Fin.val h; omega
  · exfalso; have := (hB ⟨w₁.val - k, by omega⟩).2; have := congrArg Fin.val h; unfold negCoeffStageBase at this; dsimp only at this; omega
  · exfalso; have := hAcc1 ⟨w₁.val - mulNumWires k, by omega⟩; have := hA ⟨w₂.val, b1''⟩; have := congrArg Fin.val h; omega
  · exfalso; have := hAcc1 ⟨w₁.val - mulNumWires k, by omega⟩; have := (hB ⟨w₂.val - k, by omega⟩).2; have := congrArg Fin.val h; omega
  · have hinj := negCoeffAccWire_injective n k r s (by omega) h
    have := congrArg Fin.val hinj; dsimp only at this; exact Fin.ext (by omega)
  · exfalso; have := hAcc2 ⟨w₁.val - mulNumWires k, by omega⟩; have := congrArg Fin.val h; dsimp only at this; omega
  · exfalso; have := hA ⟨w₂.val, b1'''⟩; have := congrArg Fin.val h; unfold negCoeffStageBase at this; dsimp only at this; omega
  · exfalso; have := (hB ⟨w₂.val - k, by omega⟩).2; have := congrArg Fin.val h; unfold negCoeffStageBase at this; dsimp only at this; omega
  · exfalso; have := hAcc2 ⟨w₂.val - mulNumWires k, by omega⟩; have := congrArg Fin.val h; dsimp only at this; omega
  · have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)

/-- Embedding of `macSubMod2pKSLP k hk` for negative wraparound stage `r.val < s` (`j = r + n - s`). -/
@[expose] def negCoeffMacSubEmbed (n k : ℕ) (r : Fin n) (s : ℕ) (hs : s < n) (hlt : r.val < s)
    (w : Fin (macSubNumWires k)) : Fin (negCoeffNumWires n k) :=
  if h1 : w.val < k then
    negCoeffWireA n k ⟨s, hs⟩ ⟨w.val, h1⟩
  else if h2 : w.val < 2 * k then
    negCoeffWireB n k ⟨r.val + n - s, by omega⟩ ⟨w.val - k, by omega⟩
  else if h3 : w.val < 3 * k then
    negCoeffAccWire n k r s (by omega) ⟨w.val - 2 * k, by omega⟩
  else
    ⟨negCoeffStageBase n k s + w.val, by
      unfold negCoeffStageBase negCoeffNumWires negCoeffStageWidth
      have h1 : w.val < macSubNumWires k := w.isLt
      have h2 : (s + 1) * macSubNumWires k ≤ n * macSubNumWires k := Nat.mul_le_mul_right _ hs
      have h3 : (s + 1) * macSubNumWires k = s * macSubNumWires k + macSubNumWires k := by ring
      omega⟩

theorem negCoeffMacSubEmbed_injective (n k : ℕ) (r : Fin n) (s : ℕ) (hs : s < n) (hlt : r.val < s) :
    Function.Injective (negCoeffMacSubEmbed n k r s hs hlt) := by
  intro w₁ w₂ h
  unfold negCoeffMacSubEmbed at h
  have hA := fun b => negCoeffWireA_lt n k ⟨s, hs⟩ b
  have hB := fun b => negCoeffWireB_bounds n k ⟨r.val + n - s, by omega⟩ b
  have hAcc1 := fun b => negCoeffAccWire_ge_inputs n k r s (by omega) b
  have hAcc2 := fun b => negCoeffAccWire_lt_stageBase n k r s (by omega) b
  have h2n : 2 * n * k = 2 * (n * k) := by ring
  split_ifs at h with a1 b1 b2 b3 a2 b1' b2' b3' a3 b1'' b2'' b3'' b1''' b2''' b3'''
  · have := congrArg Fin.val h; unfold negCoeffWireA at this; dsimp only at this; exact Fin.ext (by omega)
  · exfalso; have := hA ⟨w₁.val, a1⟩; have := (hB ⟨w₂.val - k, by omega⟩).1; have := congrArg Fin.val h; omega
  · exfalso; have := hA ⟨w₁.val, a1⟩; have := hAcc1 ⟨w₂.val - 2 * k, by omega⟩; have := congrArg Fin.val h; omega
  · exfalso; have := hA ⟨w₁.val, a1⟩; have := congrArg Fin.val h; unfold negCoeffStageBase at this; dsimp only at this; omega
  · exfalso; have := (hB ⟨w₁.val - k, by omega⟩).1; have := hA ⟨w₂.val, b1'⟩; have := congrArg Fin.val h; omega
  · have := congrArg Fin.val h; unfold negCoeffWireB at this; dsimp only at this; exact Fin.ext (by omega)
  · exfalso; have := (hB ⟨w₁.val - k, by omega⟩).2; have := hAcc1 ⟨w₂.val - 2 * k, by omega⟩; have := congrArg Fin.val h; omega
  · exfalso; have := (hB ⟨w₁.val - k, by omega⟩).2; have := congrArg Fin.val h; unfold negCoeffStageBase at this; dsimp only at this; omega
  · exfalso; have := hAcc1 ⟨w₁.val - 2 * k, by omega⟩; have := hA ⟨w₂.val, b1''⟩; have := congrArg Fin.val h; omega
  · exfalso; have := hAcc1 ⟨w₁.val - 2 * k, by omega⟩; have := (hB ⟨w₂.val - k, by omega⟩).2; have := congrArg Fin.val h; omega
  · have hinj := negCoeffAccWire_injective n k r s (by omega) h
    have := congrArg Fin.val hinj; dsimp only at this; exact Fin.ext (by omega)
  · exfalso; have := hAcc2 ⟨w₁.val - 2 * k, by omega⟩; have := congrArg Fin.val h; dsimp only at this; omega
  · exfalso; have := hA ⟨w₂.val, b1'''⟩; have := congrArg Fin.val h; unfold negCoeffStageBase at this; dsimp only at this; omega
  · exfalso; have := (hB ⟨w₂.val - k, by omega⟩).2; have := congrArg Fin.val h; unfold negCoeffStageBase at this; dsimp only at this; omega
  · exfalso; have := hAcc2 ⟨w₂.val - 2 * k, by omega⟩; have := congrArg Fin.val h; dsimp only at this; omega
  · have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)

/-! ## 4. Concrete `negacyclicCoeffPrefixSLP` & Exact Gate Count Bound -/

/-- Single stage `s` of `negacyclicCoeffSLP`: `macMod2pKSLP k` if `s ≤ r.val`,
else `macSubMod2pKSLP k hk`. -/
@[expose] def negCoeffStageSLP (n k : ℕ) (hk : 1 ≤ k) (r : Fin n) (s : ℕ) (hs : s < n) :
    List (BoolGate (negCoeffNumWires n k)) :=
  if hle : s ≤ r.val then
    mapBoolSLP (negCoeffMacEmbed n k r s hs hle) (negCoeffMacEmbed_injective n k r s hs hle)
      (macMod2pKSLP k)
  else
    mapBoolSLP (negCoeffMacSubEmbed n k r s hs (by omega))
      (negCoeffMacSubEmbed_injective n k r s hs (by omega))
      (macSubMod2pKSLP k hk)

theorem negCoeffStageSLP_length_le (n k : ℕ) (hk : 1 ≤ k) (r : Fin n) (s : ℕ) (hs : s < n) :
    (negCoeffStageSLP n k hk r s hs).length ≤ 6 * k ^ 2 + 12 * k + 1 := by
  unfold negCoeffStageSLP
  split_ifs with hle
  · rw [mapBoolSLP_length]
    have h := macMod2pKSLP_length_le k
    omega
  · rw [mapBoolSLP_length]
    exact macSubMod2pKSLP_length_le k hk

/-- First `t` stages (`0 .. t - 1`) of `negacyclicCoeffSLP`. -/
@[expose] def negacyclicCoeffPrefixSLP (n k : ℕ) (hk : 1 ≤ k) (r : Fin n) :
    (t : ℕ) → t ≤ n → List (BoolGate (negCoeffNumWires n k))
  | 0, _ => []
  | t + 1, ht =>
    negacyclicCoeffPrefixSLP n k hk r t (by omega) ++ negCoeffStageSLP n k hk r t ht

/-- Complete reversible `BoolSLP` computing coefficient `r` of `a * b ∈ (ℤ/2^kℤ)[X]/(X^n + 1)`. -/
@[expose] def negacyclicCoeffSLP (n k : ℕ) (hk : 1 ≤ k) (r : Fin n) :
    List (BoolGate (negCoeffNumWires n k)) :=
  negacyclicCoeffPrefixSLP n k hk r n le_rfl

theorem negacyclicCoeffPrefixSLP_length_le (n k : ℕ) (hk : 1 ≤ k) (r : Fin n) :
    ∀ (t : ℕ) (ht : t ≤ n),
      (negacyclicCoeffPrefixSLP n k hk r t ht).length ≤ t * (6 * k ^ 2 + 12 * k + 1)
  | 0, _ => by simp [negacyclicCoeffPrefixSLP]
  | t + 1, ht => by
    simp only [negacyclicCoeffPrefixSLP, List.length_append]
    have ih := negacyclicCoeffPrefixSLP_length_le n k hk r t (by omega)
    have hst := negCoeffStageSLP_length_le n k hk r t ht
    calc
      (negacyclicCoeffPrefixSLP n k hk r t (by omega)).length + (negCoeffStageSLP n k hk r t ht).length
          ≤ t * (6 * k ^ 2 + 12 * k + 1) + (6 * k ^ 2 + 12 * k + 1) := Nat.add_le_add ih hst
      _ = (t + 1) * (6 * k ^ 2 + 12 * k + 1) := by ring

/-- **Exact Compiled Native Gate Count for `negacyclicCoeffSLP n k hk r`**:
`≤ n * (6 * k^2 + 12 * k + 1)` native `{X, CNOT, CCX}` gates!
At NIST ML-KEM `n = 256, k = 15`: `≤ 391,936` gates per coefficient (`< 2^27` for all 256). -/
theorem negacyclicCoeffSLP_placed_length_le (n k : ℕ) (hk : 1 ≤ k) (r : Fin n) :
    (boolSLPToPlaced (negacyclicCoeffSLP n k hk r)).length ≤ n * (6 * k ^ 2 + 12 * k + 1) := by
  rw [boolSLPToPlaced_length]
  exact negacyclicCoeffPrefixSLP_length_le n k hk r n le_rfl

theorem negacyclicCoeff256_mod2p15_placed_le (r : Fin 256) :
    (boolSLPToPlaced (negacyclicCoeffSLP 256 15 (by decide) r)).length ≤ 391936 :=
  (negacyclicCoeffSLP_placed_length_le 256 15 (by decide) r).trans (by decide)

/-! ## 5. Exact Functional Correctness of `negacyclicCoeffSLP` -/

private lemma negCoeffMacEmbed_val_lt_next (n k : ℕ) (r : Fin n) (s : ℕ) (hs : s < n) (hle : s ≤ r.val)
    (w : Fin (macNumWires k)) :
    (negCoeffMacEmbed n k r s hs hle w).val < negCoeffStageBase n k (s + 1) := by
  unfold negCoeffMacEmbed
  have h2n : 2 * n * k = 2 * (n * k) := by ring
  have hbase : negCoeffStageBase n k (s + 1) = negCoeffStageBase n k s + negCoeffStageWidth k := by
    unfold negCoeffStageBase; ring
  have hsb : negCoeffStageBase n k s < negCoeffStageBase n k (s + 1) := by
    rw [hbase]; unfold negCoeffStageWidth macSubNumWires negNumWires macNumWires mulNumWires; omega
  split_ifs with c1 c2 c3
  · have := negCoeffWireA_lt n k ⟨s, hs⟩ ⟨w.val, c1⟩
    unfold negCoeffStageBase at hsb ⊢; omega
  · have := (negCoeffWireB_bounds n k ⟨r.val - s, by omega⟩ ⟨w.val - k, by omega⟩).2
    unfold negCoeffStageBase at hsb ⊢; omega
  · exact (negCoeffAccWire_lt_stageBase n k r s (by omega) _).trans hsb
  · rw [hbase]; unfold negCoeffStageWidth macSubNumWires; dsimp only; omega

private lemma negCoeffMacSubEmbed_val_lt_next (n k : ℕ) (r : Fin n) (s : ℕ) (hs : s < n) (hlt : r.val < s)
    (w : Fin (macSubNumWires k)) :
    (negCoeffMacSubEmbed n k r s hs hlt w).val < negCoeffStageBase n k (s + 1) := by
  unfold negCoeffMacSubEmbed
  have h2n : 2 * n * k = 2 * (n * k) := by ring
  have hbase : negCoeffStageBase n k (s + 1) = negCoeffStageBase n k s + negCoeffStageWidth k := by
    unfold negCoeffStageBase; ring
  have hsb : negCoeffStageBase n k s < negCoeffStageBase n k (s + 1) := by
    rw [hbase]; unfold negCoeffStageWidth macSubNumWires negNumWires macNumWires mulNumWires; omega
  split_ifs with c1 c2 c3
  · have := negCoeffWireA_lt n k ⟨s, hs⟩ ⟨w.val, c1⟩
    unfold negCoeffStageBase at hsb ⊢; omega
  · have := (negCoeffWireB_bounds n k ⟨r.val + n - s, by omega⟩ ⟨w.val - k, by omega⟩).2
    unfold negCoeffStageBase at hsb ⊢; omega
  · exact (negCoeffAccWire_lt_stageBase n k r s (by omega) _).trans hsb
  · rw [hbase]; unfold negCoeffStageWidth; dsimp only; omega

/-- **Inductive Functional Correctness of `negacyclicCoeffPrefixSLP`**:
after `t` stages (`0 ≤ t ≤ n`), starting from any state `v` with all ancillas
`[2*n*k .. negCoeffNumWires n k - 1]` initialized to `false`:
1. All input bits `< 2*n*k` (polynomials `a` and `b`) are unchanged.
2. All wires `≥ negCoeffStageBase n k t` (future stages) remain `false`.
3. `readReg (negCoeffAccWire n k r t ht) v_t = negacyclicPrefixSum n k a_val b_val r t ht`. -/
theorem evalBoolSLP_negacyclicCoeffPrefixSLP (n k : ℕ) (hk : 1 ≤ k) (r : Fin n)
    (v : BitVec (negCoeffNumWires n k))
    (hzero : ∀ w : Fin (negCoeffNumWires n k), 2 * n * k ≤ w.val → v.getLsbD w.val = false) :
    ∀ (t : ℕ) (ht : t ≤ n),
      let v' := evalBoolSLP (negacyclicCoeffPrefixSLP n k hk r t ht) v
      (∀ w : Fin (negCoeffNumWires n k), w.val < 2 * n * k → v'.getLsbD w.val = v.getLsbD w.val) ∧
      (∀ w : Fin (negCoeffNumWires n k), negCoeffStageBase n k t ≤ w.val → v'.getLsbD w.val = false) ∧
      readReg (negCoeffAccWire n k r t ht) v' =
        negacyclicPrefixSum n k (fun i => readReg (negCoeffWireA n k i) v)
          (fun j => readReg (negCoeffWireB n k j) v) r t ht := by
  intro t
  induction t with
  | zero =>
    intro ht
    refine ⟨fun _ _ => rfl, fun w hw => hzero w (by unfold negCoeffStageBase at hw; omega), ?_⟩
    change readReg (negCoeffAccWire n k r 0 ht) v = 0
    unfold readReg
    apply Finset.sum_eq_zero
    intro i _
    have hz : v.getLsbD (negCoeffAccWire n k r 0 ht i).val = false :=
      hzero _ (negCoeffAccWire_ge_inputs n k r 0 ht i)
    rw [hz]; rfl
  | succ s ih =>
    intro hs
    obtain ⟨ih_in, ih_zero, ih_acc⟩ := ih (by omega)
    let vs := evalBoolSLP (negacyclicCoeffPrefixSLP n k hk r s (by omega)) v
    have hv_step : evalBoolSLP (negacyclicCoeffPrefixSLP n k hk r (s + 1) hs) v =
        evalBoolSLP (negCoeffStageSLP n k hk r s hs) vs := by
      simp [negacyclicCoeffPrefixSLP, evalBoolSLP_append, vs]
    rw [hv_step]
    have h2n : 2 * n * k = 2 * (n * k) := by ring
    unfold negCoeffStageSLP
    split_ifs with hle
    · -- Positive stage: `s ≤ r.val`, runs `macMod2pKSLP k`
      let emb := negCoeffMacEmbed n k r s hs hle
      have hinj := negCoeffMacEmbed_injective n k r s hs hle
      have hmap := evalBoolSLP_mapBoolSLP emb hinj (macMod2pKSLP k) vs
      let vm : BitVec (macNumWires k) := pullBits emb vs
      have hvm1 : ∀ w : Fin (macNumWires k), 2 * k ≤ w.val → w.val < mulNumWires k → vm.getLsbD w.val = false := by
        intro w hge hlt
        change (pullBits emb vs).getLsbD w.val = false
        rw [getLsbD_pullBits]
        apply ih_zero
        unfold emb negCoeffMacEmbed
        split_ifs <;> (try dsimp only) <;> omega
      have hvm2 : ∀ w : Fin (macNumWires k), mulNumWires k + k ≤ w.val → vm.getLsbD w.val = false := by
        intro w hge
        change (pullBits emb vs).getLsbD w.val = false
        rw [getLsbD_pullBits]
        apply ih_zero
        unfold emb negCoeffMacEmbed
        have hmul : 2 * k ≤ mulNumWires k := by unfold mulNumWires; omega
        split_ifs <;> (try dsimp only) <;> omega
      have hmac := evalBoolSLP_macMod2pKSLP k vm hvm1 hvm2
      refine ⟨?_, ?_, ?_⟩
      · -- Inputs `< 2*n*k` preserved
        intro w hw
        by_cases hmem : ∃ u : Fin (macNumWires k), emb u = w
        · rcases hmem with ⟨u, rfl⟩
          have hp := congrArg (fun bv : BitVec (macNumWires k) => bv.getLsbD u.val) hmap.2
          rw [getLsbD_pullBits] at hp
          rw [hp]
          have hu : u.val < 2 * k := by
            by_contra hge
            have h3 : (negCoeffMacEmbed n k r s hs hle u).val < 2 * n * k := hw
            unfold negCoeffMacEmbed at h3
            have hn1 : ¬ u.val < k := by omega
            have hn2 : ¬ u.val < 2 * k := by omega
            simp only [hn1, hn2, ↓reduceDIte] at h3
            split_ifs at h3 with c3
            · have := negCoeffAccWire_ge_inputs n k r s (by omega) ⟨u.val - mulNumWires k, by omega⟩; omega
            · unfold negCoeffStageBase at h3; dsimp only at h3; omega
          by_cases hu1 : u.val < k
          · have hpres := hmac.1 ⟨u.val, hu1⟩
            change (evalBoolSLP (macMod2pKSLP k) vm).getLsbD u.val = vm.getLsbD u.val at hpres
            rw [hpres]; change (pullBits emb vs).getLsbD u.val = _; rw [getLsbD_pullBits]
            exact ih_in _ hw
          · have hpres := hmac.2.1 ⟨u.val - k, by omega⟩
            have huv : (macWireB k ⟨u.val - k, by omega⟩).val = u.val := by
              unfold macWireB; dsimp only; omega
            rw [huv] at hpres
            rw [hpres]; change (pullBits emb vs).getLsbD u.val = _; rw [getLsbD_pullBits]
            exact ih_in _ hw
        · rw [hmap.1 w (fun u hu => hmem ⟨u, hu⟩), ih_in w hw]
      · -- Wires `≥ negCoeffStageBase n k (s + 1)` remain `false`
        intro w hw
        rw [hmap.1 w (fun u hu => by
          have hlt : (emb u).val < negCoeffStageBase n k (s + 1) :=
            negCoeffMacEmbed_val_lt_next n k r s hs hle u
          rw [hu] at hlt; omega)]
        apply ih_zero
        have hbase : negCoeffStageBase n k s ≤ negCoeffStageBase n k (s + 1) := by
          unfold negCoeffStageBase
          have hmul : s * negCoeffStageWidth k ≤ (s + 1) * negCoeffStageWidth k :=
            Nat.mul_le_mul_right (negCoeffStageWidth k) (Nat.le_succ s)
          omega
        omega
      · -- Accumulator output matches `negacyclicPrefixSum`
        have hout_eq : readReg (negCoeffAccWire n k r (s + 1) hs)
            (evalBoolSLP (mapBoolSLP emb hinj (macMod2pKSLP k)) vs) =
            readReg (macWireOut k) (evalBoolSLP (macMod2pKSLP k) vm) := by
          unfold readReg
          apply Finset.sum_congr rfl; intro i _
          have hemb : emb (macWireOut k i) = negCoeffAccWire n k r (s + 1) hs i := by
            ext; unfold emb negCoeffMacEmbed
            simp only [negCoeffAccWire, macWireOut, hle, ↓reduceIte]
            have hmul : 2 * k ≤ mulNumWires k := by unfold mulNumWires; omega
            have hn1 : ¬ mulNumWires k + k + i.val < k := by omega
            have hn2 : ¬ mulNumWires k + k + i.val < 2 * k := by omega
            have hn3 : ¬ (mulNumWires k ≤ mulNumWires k + k + i.val ∧ mulNumWires k + k + i.val < mulNumWires k + k) := by omega
            simp only [hn1, hn2, hn3, ↓reduceDIte]
          have hp := congrArg (fun bv : BitVec (macNumWires k) => bv.getLsbD (macWireOut k i).val) hmap.2
          rw [getLsbD_pullBits, hemb] at hp
          rw [hp]
        have hA_eq : readReg (macWireA k) vm = readReg (negCoeffWireA n k ⟨s, hs⟩) v := by
          unfold readReg
          apply Finset.sum_congr rfl; intro i _
          have hemb : emb (macWireA k i) = negCoeffWireA n k ⟨s, hs⟩ i := by
            ext; unfold emb negCoeffMacEmbed macWireA; dsimp only
            split_ifs <;> (try dsimp only) <;> omega
          change (if (pullBits emb vs).getLsbD (macWireA k i).val then 2 ^ i.val else 0) = _
          rw [getLsbD_pullBits, hemb, ih_in _ (by have := negCoeffWireA_lt n k ⟨s, hs⟩ i; omega)]
        have hB_eq : readReg (macWireB k) vm = readReg (negCoeffWireB n k ⟨r.val - s, by omega⟩) v := by
          unfold readReg
          apply Finset.sum_congr rfl; intro i _
          have hemb : emb (macWireB k i) = negCoeffWireB n k ⟨r.val - s, by omega⟩ i := by
            ext; unfold emb negCoeffMacEmbed macWireB; dsimp only
            split_ifs <;> (try dsimp only)
            · omega
            · unfold negCoeffWireB; dsimp only; omega
            · omega
            · omega
          change (if (pullBits emb vs).getLsbD (macWireB k i).val then 2 ^ i.val else 0) = _
          rw [getLsbD_pullBits, hemb, ih_in _ (negCoeffWireB_bounds n k ⟨r.val - s, by omega⟩ i).2]
        have hAcc_eq : readReg (macWireAcc k) vm = readReg (negCoeffAccWire n k r s (by omega)) vs := by
          unfold readReg
          apply Finset.sum_congr rfl; intro i _
          have hemb : emb (macWireAcc k i) = negCoeffAccWire n k r s (by omega) i := by
            unfold emb negCoeffMacEmbed macWireAcc
            have hmul : 2 * k ≤ mulNumWires k := by unfold mulNumWires; omega
            dsimp only
            split_ifs
            · omega
            · omega
            · congr 1; exact Fin.ext (by dsimp only; omega)
            · omega
          change (if (pullBits emb vs).getLsbD (macWireAcc k i).val then 2 ^ i.val else 0) = _
          rw [getLsbD_pullBits, hemb]
        rw [hout_eq, hmac.2.2.2, hAcc_eq, ih_acc, hA_eq, hB_eq]
        simp [negacyclicPrefixSum, negacyclicTermMod, hle]
    · -- Negative wraparound stage: `r.val < s`, runs `macSubMod2pKSLP k hk`
      let emb := negCoeffMacSubEmbed n k r s hs (by omega)
      have hinj := negCoeffMacSubEmbed_injective n k r s hs (by omega)
      have hmap := evalBoolSLP_mapBoolSLP emb hinj (macSubMod2pKSLP k hk) vs
      let vm : BitVec (macSubNumWires k) := pullBits emb vs
      have hvmz : ∀ w : Fin (macSubNumWires k), 3 * k ≤ w.val → vm.getLsbD w.val = false := by
        intro w hge
        change (pullBits emb vs).getLsbD w.val = false
        rw [getLsbD_pullBits]
        apply ih_zero
        unfold emb negCoeffMacSubEmbed
        split_ifs <;> (try dsimp only) <;> omega
      have hmac := evalBoolSLP_macSubMod2pKSLP k hk vm hvmz
      refine ⟨?_, ?_, ?_⟩
      · -- Inputs `< 2*n*k` preserved
        intro w hw
        by_cases hmem : ∃ u : Fin (macSubNumWires k), emb u = w
        · rcases hmem with ⟨u, rfl⟩
          have hp := congrArg (fun bv : BitVec (macSubNumWires k) => bv.getLsbD u.val) hmap.2
          rw [getLsbD_pullBits] at hp
          rw [hp]
          have hu : u.val < 2 * k := by
            by_contra hge
            have h3 : (negCoeffMacSubEmbed n k r s hs (by omega) u).val < 2 * n * k := hw
            unfold negCoeffMacSubEmbed at h3
            have hn1 : ¬ u.val < k := by omega
            have hn2 : ¬ u.val < 2 * k := by omega
            simp only [hn1, hn2, ↓reduceDIte] at h3
            split_ifs at h3 with c3
            · have := negCoeffAccWire_ge_inputs n k r s (by omega) ⟨u.val - 2 * k, by omega⟩; omega
            · unfold negCoeffStageBase at h3; dsimp only at h3; omega
          by_cases hu1 : u.val < k
          · have hpres := hmac.1 ⟨u.val, hu1⟩
            change (evalBoolSLP (macSubMod2pKSLP k hk) vm).getLsbD u.val = vm.getLsbD u.val at hpres
            rw [hpres]; change (pullBits emb vs).getLsbD u.val = _; rw [getLsbD_pullBits]
            exact ih_in _ hw
          · have hpres := hmac.2.1 ⟨u.val - k, by omega⟩
            have huv : (macSubWireB k ⟨u.val - k, by omega⟩).val = u.val := by
              unfold macSubWireB; dsimp only; omega
            rw [huv] at hpres
            rw [hpres]; change (pullBits emb vs).getLsbD u.val = _; rw [getLsbD_pullBits]
            exact ih_in _ hw
        · rw [hmap.1 w (fun u hu => hmem ⟨u, hu⟩), ih_in w hw]
      · -- Wires `≥ negCoeffStageBase n k (s + 1)` remain `false`
        intro w hw
        rw [hmap.1 w (fun u hu => by
          have hlt : (emb u).val < negCoeffStageBase n k (s + 1) :=
            negCoeffMacSubEmbed_val_lt_next n k r s hs (by omega) u
          rw [hu] at hlt; omega)]
        apply ih_zero
        have hbase : negCoeffStageBase n k s ≤ negCoeffStageBase n k (s + 1) := by
          unfold negCoeffStageBase
          have hmul : s * negCoeffStageWidth k ≤ (s + 1) * negCoeffStageWidth k :=
            Nat.mul_le_mul_right (negCoeffStageWidth k) (Nat.le_succ s)
          omega
        omega
      · -- Accumulator output matches `negacyclicPrefixSum`
        have hout_eq : readReg (negCoeffAccWire n k r (s + 1) hs)
            (evalBoolSLP (mapBoolSLP emb hinj (macSubMod2pKSLP k hk)) vs) =
            readReg (macSubWireOut k) (evalBoolSLP (macSubMod2pKSLP k hk) vm) := by
          unfold readReg
          apply Finset.sum_congr rfl; intro i _
          have hwo_ge : 3 * k ≤ (macSubWireOut k i).val := by
            unfold macSubWireOut macSubMacEmbed macWireOut
            have hmul : 2 * k ≤ mulNumWires k := by unfold mulNumWires; omega
            dsimp only
            split_ifs <;> (try dsimp only) <;> omega
          have hemb : emb (macSubWireOut k i) = negCoeffAccWire n k r (s + 1) hs i := by
            ext; unfold emb negCoeffMacSubEmbed
            simp only [negCoeffAccWire, hle, ↓reduceIte]
            have hn1 : ¬ (macSubWireOut k i).val < k := by omega
            have hn2 : ¬ (macSubWireOut k i).val < 2 * k := by omega
            have hn3 : ¬ (macSubWireOut k i).val < 3 * k := by omega
            simp only [hn1, hn2, hn3, ↓reduceDIte]
          have hp := congrArg (fun bv : BitVec (macSubNumWires k) => bv.getLsbD (macSubWireOut k i).val) hmap.2
          rw [getLsbD_pullBits, hemb] at hp
          rw [hp]
        have hA_eq : readReg (macSubWireA k) vm = readReg (negCoeffWireA n k ⟨s, hs⟩) v := by
          unfold readReg
          apply Finset.sum_congr rfl; intro i _
          have hemb : emb (macSubWireA k i) = negCoeffWireA n k ⟨s, hs⟩ i := by
            ext; unfold emb negCoeffMacSubEmbed macSubWireA; dsimp only
            split_ifs <;> (try dsimp only) <;> omega
          change (if (pullBits emb vs).getLsbD (macSubWireA k i).val then 2 ^ i.val else 0) = _
          rw [getLsbD_pullBits, hemb, ih_in _ (by have := negCoeffWireA_lt n k ⟨s, hs⟩ i; omega)]
        have hB_eq : readReg (macSubWireB k) vm = readReg (negCoeffWireB n k ⟨r.val + n - s, by omega⟩) v := by
          unfold readReg
          apply Finset.sum_congr rfl; intro i _
          have hemb : emb (macSubWireB k i) = negCoeffWireB n k ⟨r.val + n - s, by omega⟩ i := by
            ext; unfold emb negCoeffMacSubEmbed macSubWireB; dsimp only
            split_ifs <;> (try dsimp only)
            · omega
            · unfold negCoeffWireB; dsimp only; omega
            · omega
            · omega
          change (if (pullBits emb vs).getLsbD (macSubWireB k i).val then 2 ^ i.val else 0) = _
          rw [getLsbD_pullBits, hemb, ih_in _ (negCoeffWireB_bounds n k ⟨r.val + n - s, by omega⟩ i).2]
        have hAcc_eq : readReg (macSubWireAcc k) vm = readReg (negCoeffAccWire n k r s (by omega)) vs := by
          unfold readReg
          apply Finset.sum_congr rfl; intro i _
          have hemb : emb (macSubWireAcc k i) = negCoeffAccWire n k r s (by omega) i := by
            unfold emb negCoeffMacSubEmbed macSubWireAcc; dsimp only
            split_ifs
            · omega
            · omega
            · congr 1; exact Fin.ext (by dsimp only; omega)
            · omega
          change (if (pullBits emb vs).getLsbD (macSubWireAcc k i).val then 2 ^ i.val else 0) = _
          rw [getLsbD_pullBits, hemb]
        rw [hout_eq, hmac.2.2.2, hAcc_eq, ih_acc, hA_eq, hB_eq]
        simp [negacyclicPrefixSum, negacyclicTermMod, hle]

/-- **Exact Functional Correctness of `negacyclicCoeffSLP n k hk r`**:
starting from any `v` with zero-initialized ancillas `[2*n*k .. negCoeffNumWires n k - 1]`,
`negacyclicCoeffSLP n k hk r` preserves every input bit of `a` and `b` and computes the exact
`r`-th negacyclic product coefficient `negacyclicPrefixSum n k a b r n le_rfl`! -/
theorem evalBoolSLP_negacyclicCoeffSLP (n k : ℕ) (hk : 1 ≤ k) (r : Fin n)
    (v : BitVec (negCoeffNumWires n k))
    (hzero : ∀ w : Fin (negCoeffNumWires n k), 2 * n * k ≤ w.val → v.getLsbD w.val = false) :
    let v' := evalBoolSLP (negacyclicCoeffSLP n k hk r) v
    (∀ w : Fin (negCoeffNumWires n k), w.val < 2 * n * k → v'.getLsbD w.val = v.getLsbD w.val) ∧
    readReg (negCoeffAccWire n k r n le_rfl) v' =
      negacyclicPrefixSum n k (fun i => readReg (negCoeffWireA n k i) v)
        (fun j => readReg (negCoeffWireB n k j) v) r n le_rfl :=
  let h := evalBoolSLP_negacyclicCoeffPrefixSLP n k hk r v hzero n le_rfl
  ⟨h.1, h.2.2⟩

end QL.MLKEMn256
