/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectReversibleMul

/-!
# Verified `k`-Bit Reversible Schoolbook Multiplier Mod `2^k` (`BoolSLP`)

Composes `partialProdPrefix` (`MLKEMDirectReversibleMul.lean`), `mapBoolSLP`, and `rippleAdderSLP`
(`MLKEMDirectReversibleArith.lean`) into a complete `k`-bit reversible multiplier mod `2^k`:

1. **`mulMod2pKSLP k`**: `≤ 6 * k^2` `BoolGate`s on `3 * k + k * (3 * k + 1)` wires
   (`≤ 1,350` gates at `k = 15` for `MLKEMUnitaryGroup u 256 15`; `≤ 864` gates at `k = 12`).
2. **`mulMod2pKSLP_length_le`**: `(mulMod2pKSLP k).length ≤ 6 * k ^ 2`.
3. **`evalBoolSLP_mulMod2pKSLP_mod`**: when all ancilla/accumulator wires (`≥ 2 * k`) start at `0`,
   preserves all `2 * k` input bits and writes `(readReg a v * readReg b v) % 2^k` into the
   final `k`-bit accumulator register `mulWireAcc k k`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum Matrix
open scoped Classical

/-! ## 1. Wire Layout for `mulMod2pKSLP k` -/

/-- Total wires for `mulMod2pKSLP k`:
- `[0 .. k)`: input `a`
- `[k .. 2k)`: input `b`
- `[2k .. 3k)`: initial accumulator `acc_0` (stays `0`)
- For each step `j ∈ {0, ..., k - 1}`, block `j` at base `3k + j * (3k + 1)` has:
  - `[base .. base + k)`: partial product `pp_j`
  - `[base + k .. base + 2k)`: next accumulator `acc_{j+1}`
  - `[base + 2k .. base + 3k + 1)`: ripple-adder carries `carry_j` (`k + 1` wires). -/
@[expose] abbrev mulNumWires (k : ℕ) : ℕ := 3 * k + k * (3 * k + 1)

@[expose] def mulWireA (k : ℕ) (i : Fin k) : Fin (mulNumWires k) :=
  ⟨i.val, by dsimp [mulNumWires]; omega⟩

@[expose] def mulWireB (k : ℕ) (i : Fin k) : Fin (mulNumWires k) :=
  ⟨k + i.val, by dsimp [mulNumWires]; omega⟩

lemma mulWirePP_lt (k : ℕ) (j i : Fin k) :
    3 * k + j.val * (3 * k + 1) + i.val < mulNumWires k := by
  dsimp [mulNumWires]
  have h1 : (j.val + 1) * (3 * k + 1) ≤ k * (3 * k + 1) :=
    Nat.mul_le_mul_right _ j.isLt
  have h2 : (j.val + 1) * (3 * k + 1) = j.val * (3 * k + 1) + (3 * k + 1) := by ring
  have hi := i.isLt
  omega

lemma mulWireAcc_nz_lt (k : ℕ) (s : Fin (k + 1)) (hs : s.val ≠ 0) (i : Fin k) :
    3 * k + (s.val - 1) * (3 * k + 1) + k + i.val < mulNumWires k := by
  dsimp [mulNumWires]
  have h1 : s.val * (3 * k + 1) ≤ k * (3 * k + 1) :=
    Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 s.isLt)
  have h2 : (s.val - 1) * (3 * k + 1) + (3 * k + 1) = s.val * (3 * k + 1) := by
    cases h : s.val with
    | zero => exact absurd h hs
    | succ m => simp only [Nat.add_sub_cancel]; ring
  have hi := i.isLt
  omega

lemma mulWireCarry_lt (k : ℕ) (j : Fin k) (i : Fin (k + 1)) :
    3 * k + j.val * (3 * k + 1) + 2 * k + i.val < mulNumWires k := by
  dsimp [mulNumWires]
  have h1 : (j.val + 1) * (3 * k + 1) ≤ k * (3 * k + 1) :=
    Nat.mul_le_mul_right _ j.isLt
  have h2 : (j.val + 1) * (3 * k + 1) = j.val * (3 * k + 1) + (3 * k + 1) := by ring
  have hi := i.isLt
  omega

@[expose] def mulWirePP (k : ℕ) (j : Fin k) (i : Fin k) : Fin (mulNumWires k) :=
  ⟨3 * k + j.val * (3 * k + 1) + i.val, mulWirePP_lt k j i⟩

@[expose] def mulWireAcc (k : ℕ) (s : Fin (k + 1)) (i : Fin k) : Fin (mulNumWires k) :=
  if h : s.val = 0 then
    ⟨2 * k + i.val, by dsimp [mulNumWires]; omega⟩
  else
    ⟨3 * k + (s.val - 1) * (3 * k + 1) + k + i.val, mulWireAcc_nz_lt k s h i⟩

@[expose] def mulWireCarry (k : ℕ) (j : Fin k) (i : Fin (k + 1)) : Fin (mulNumWires k) :=
  ⟨3 * k + j.val * (3 * k + 1) + 2 * k + i.val, mulWireCarry_lt k j i⟩

/-- Injective wire embedding of `rippleAdderSLP k` (`4 * k + 1` wires) into step `j` of
`mulMod2pKSLP k`: maps `(A, B, S, C)` to `(acc_j, pp_j, acc_{j+1}, carry_j)`. -/
@[expose] def mulAdderEmbed (k : ℕ) (j : Fin k) (w : Fin (4 * k + 1)) : Fin (mulNumWires k) :=
  if h1 : w.val < k then
    mulWireAcc k ⟨j.val, by omega⟩ ⟨w.val, h1⟩
  else if h2 : w.val < 2 * k then
    mulWirePP k j ⟨w.val - k, by omega⟩
  else if h3 : w.val < 3 * k then
    mulWireAcc k ⟨j.val + 1, by omega⟩ ⟨w.val - 2 * k, by omega⟩
  else
    mulWireCarry k j ⟨w.val - 3 * k, by omega⟩

private lemma mulWireAcc_lt_block (k : ℕ) (j : Fin k) (i : Fin k) :
    (mulWireAcc k ⟨j.val, by omega⟩ i).val < 3 * k + j.val * (3 * k + 1) := by
  unfold mulWireAcc
  split_ifs with h
  · dsimp; omega
  · dsimp
    have h1 : (j.val - 1) * (3 * k + 1) + (3 * k + 1) = j.val * (3 * k + 1) := by
      cases hj : j.val with
      | zero => exact absurd hj h
      | succ m => simp only [Nat.add_sub_cancel]; ring
    omega

private lemma mulWireAcc_succ_val (k : ℕ) (j : Fin k) (i : Fin k) :
    (mulWireAcc k ⟨j.val + 1, by omega⟩ i).val = 3 * k + j.val * (3 * k + 1) + k + i.val := by
  unfold mulWireAcc
  simp

lemma mulAdderEmbed_injective (k : ℕ) (j : Fin k) : Function.Injective (mulAdderEmbed k j) := by
  intro w₁ w₂ heq
  have hval := congrArg Fin.val heq
  unfold mulAdderEmbed at hval
  by_cases h1 : w₁.val < k <;> by_cases h1' : w₂.val < k
  · simp only [h1, h1', ↓reduceDIte] at hval
    unfold mulWireAcc at hval
    split_ifs at hval <;> (dsimp at hval; exact Fin.ext (by omega))
  · simp only [h1, h1', ↓reduceDIte] at hval
    have hlt := mulWireAcc_lt_block k j ⟨w₁.val, h1⟩
    split_ifs at hval
    · simp only [mulWirePP] at hval; omega
    · rw [mulWireAcc_succ_val] at hval; omega
    · simp only [mulWireCarry] at hval; omega
  · simp only [h1, h1', ↓reduceDIte] at hval
    have hlt := mulWireAcc_lt_block k j ⟨w₂.val, h1'⟩
    split_ifs at hval
    · simp only [mulWirePP] at hval; omega
    · rw [mulWireAcc_succ_val] at hval; omega
    · simp only [mulWireCarry] at hval; omega
  · simp only [h1, h1', ↓reduceDIte] at hval
    by_cases h2 : w₁.val < 2 * k <;> by_cases h2' : w₂.val < 2 * k
    · simp only [h2, h2', ↓reduceDIte, mulWirePP] at hval
      exact Fin.ext (by omega)
    · simp only [h2, h2', ↓reduceDIte, mulWirePP] at hval
      split_ifs at hval
      · rw [mulWireAcc_succ_val] at hval; omega
      · simp only [mulWireCarry] at hval; omega
    · simp only [h2, h2', ↓reduceDIte, mulWirePP] at hval
      split_ifs at hval
      · rw [mulWireAcc_succ_val] at hval; omega
      · simp only [mulWireCarry] at hval; omega
    · simp only [h2, h2', ↓reduceDIte] at hval
      by_cases h3 : w₁.val < 3 * k <;> by_cases h3' : w₂.val < 3 * k
      · simp only [h3, h3', ↓reduceDIte] at hval
        rw [mulWireAcc_succ_val, mulWireAcc_succ_val] at hval
        dsimp at hval
        exact Fin.ext (by omega)
      · simp only [h3, h3', ↓reduceDIte, mulWireCarry] at hval
        rw [mulWireAcc_succ_val] at hval; dsimp at hval; omega
      · simp only [h3, h3', ↓reduceDIte, mulWireCarry] at hval
        rw [mulWireAcc_succ_val] at hval; dsimp at hval; omega
      · simp only [h3, h3', ↓reduceDIte, mulWireCarry] at hval
        exact Fin.ext (by omega)

/-! ## 2. `mulMod2pKPrefix` & `mulMod2pKSLP` (`≤ 6 * k^2` `BoolGate`s) -/

lemma mulWireA_ne_B (k : ℕ) (j i : Fin k) : mulWireA k j ≠ mulWireB k i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [mulWireA, mulWireB] at hv; omega

lemma mulWireA_ne_PP (k : ℕ) (j i : Fin k) : mulWireA k j ≠ mulWirePP k j i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [mulWireA, mulWirePP] at hv; omega

lemma mulWireB_ne_PP (k : ℕ) (j i l : Fin k) : mulWireB k i ≠ mulWirePP k j l := by
  intro h; have hv := congrArg Fin.val h; dsimp only [mulWireB, mulWirePP] at hv; omega

/-- Step `j` of the `k`-bit multiplier: computes `pp_j = a_j · (b << j) mod 2^k` and adds
`acc_j + pp_j mod 2^k` into `acc_{j+1}` (`≤ 6 * k` `BoolGate`s). -/
@[expose] def mulStepSLP (k : ℕ) (j : Fin k) : List (BoolGate (mulNumWires k)) :=
  partialProdPrefix (mulWireA k j) (mulWireB k) (mulWirePP k j) j.val
    (mulWireA_ne_B k j) (mulWireA_ne_PP k j) (mulWireB_ne_PP k j) k le_rfl ++
  mapBoolSLP (mulAdderEmbed k j) (mulAdderEmbed_injective k j) (rippleAdderSLP k)

theorem mulStepSLP_length_le (k : ℕ) (j : Fin k) : (mulStepSLP k j).length ≤ 6 * k := by
  unfold mulStepSLP
  rw [List.length_append, mapBoolSLP_length, rippleAdderSLP_length]
  have hpp := partialProdPrefix_length_le (mulWireA k j) (mulWireB k) (mulWirePP k j) j.val
    (mulWireA_ne_B k j) (mulWireA_ne_PP k j) (mulWireB_ne_PP k j) k le_rfl
  omega

/-- Prefix of `mulMod2pKSLP k` covering bits `0 .. n - 1` of `a` (`≤ 6 * n * k` `BoolGate`s). -/
@[expose] def mulMod2pKPrefix (k : ℕ) : ∀ n : ℕ, n ≤ k → List (BoolGate (mulNumWires k))
  | 0, _ => []
  | n + 1, hn => mulMod2pKPrefix k n (by omega) ++ mulStepSLP k ⟨n, by omega⟩

/-- Complete `k`-bit reversible schoolbook multiplier mod `2^k` (`≤ 6 * k^2` `BoolGate`s). -/
@[expose] def mulMod2pKSLP (k : ℕ) : List (BoolGate (mulNumWires k)) :=
  mulMod2pKPrefix k k le_rfl

theorem mulMod2pKPrefix_length_le (k : ℕ) :
    ∀ n (hn : n ≤ k), (mulMod2pKPrefix k n hn).length ≤ 6 * n * k
  | 0, _ => by simp [mulMod2pKPrefix]
  | n + 1, hn => by
    simp only [mulMod2pKPrefix, List.length_append]
    have h1 := mulMod2pKPrefix_length_le k n (by omega)
    have h2 := mulStepSLP_length_le k ⟨n, by omega⟩
    nlinarith

theorem mulMod2pKSLP_length_le (k : ℕ) : (mulMod2pKSLP k).length ≤ 6 * k ^ 2 := by
  unfold mulMod2pKSLP
  have h := mulMod2pKPrefix_length_le k k le_rfl
  nlinarith

/-! ## 3. Exact Algebraic Correctness of `mulMod2pKSLP k` -/

private lemma mulWireA_val (k : ℕ) (i : Fin k) : (mulWireA k i).val = i.val := rfl
private lemma mulWireB_val (k : ℕ) (i : Fin k) : (mulWireB k i).val = k + i.val := rfl
private lemma mulWirePP_val (k : ℕ) (j i : Fin k) :
    (mulWirePP k j i).val = 3 * k + j.val * (3 * k + 1) + i.val := rfl
private lemma mulWireCarry_val (k : ℕ) (j : Fin k) (i : Fin (k + 1)) :
    (mulWireCarry k j i).val = 3 * k + j.val * (3 * k + 1) + 2 * k + i.val := rfl

private lemma mulAdderEmbed_ge_block (k : ℕ) (j : Fin k) (w : Fin (4 * k + 1)) :
    (mulAdderEmbed k j w).val < 3 * k + (j.val + 1) * (3 * k + 1) := by
  have hmul : (j.val + 1) * (3 * k + 1) = j.val * (3 * k + 1) + (3 * k + 1) := by ring
  rw [hmul]
  have hw := w.isLt
  unfold mulAdderEmbed
  split_ifs with h1 h2 h3
  · have hlt := mulWireAcc_lt_block k j ⟨w.val, h1⟩
    omega
  · rw [mulWirePP_val]; dsimp; omega
  · rw [mulWireAcc_succ_val]; dsimp; omega
  · rw [mulWireCarry_val]; dsimp; omega

private lemma mulAdderEmbed_ge_2k (k : ℕ) (j : Fin k) (w : Fin (4 * k + 1)) :
    2 * k ≤ (mulAdderEmbed k j w).val := by
  unfold mulAdderEmbed
  split_ifs with h1 h2 h3
  · unfold mulWireAcc; split_ifs <;> (dsimp; omega)
  · rw [mulWirePP_val]; omega
  · rw [mulWireAcc_succ_val]; omega
  · rw [mulWireCarry_val]; omega

private lemma mulWirePP_ne_mulAdderEmbed_ge (k : ℕ) (j : Fin k)
    (w : Fin (4 * k + 1)) (hw : 2 * k ≤ w.val) (l : Fin k) :
    mulWirePP k j l ≠ mulAdderEmbed k j w := by
  intro h
  have hv := congrArg Fin.val h
  unfold mulAdderEmbed at hv
  have h1 : ¬(w.val < k) := by omega
  have h2 : ¬(w.val < 2 * k) := by omega
  simp only [h1, h2, ↓reduceDIte] at hv
  have hl := l.isLt
  rw [mulWirePP_val] at hv
  split_ifs at hv
  · rw [mulWireAcc_succ_val] at hv; dsimp at hv; omega
  · rw [mulWireCarry_val] at hv; dsimp at hv; omega

private lemma mulAdderEmbed_ge_block_start (k : ℕ) (j : Fin k)
    (w : Fin (4 * k + 1)) (hw : 2 * k ≤ w.val) :
    3 * k + j.val * (3 * k + 1) ≤ (mulAdderEmbed k j w).val := by
  unfold mulAdderEmbed
  have h1 : ¬(w.val < k) := by omega
  have h2 : ¬(w.val < 2 * k) := by omega
  simp only [h1, h2, ↓reduceDIte]
  split_ifs
  · rw [mulWireAcc_succ_val]; omega
  · rw [mulWireCarry_val]; omega

/-- **Exact Inductive Invariant of `mulMod2pKPrefix k n hn`**:
When all wires `≥ 2 * k` start at `0`:
1. All input wires `< 2 * k` are preserved.
2. All wires `≥ 3 * k + n * (3 * k + 1)` remain `false`.
3. `readReg (mulWireAcc k ⟨n, _⟩) v' = ((∑ i : Fin n, a[i] * 2^i) * readReg b v) % 2^k`. -/
theorem evalBoolSLP_mulMod2pKPrefix (k : ℕ) (v : BitVec (mulNumWires k))
    (hzero : ∀ w : Fin (mulNumWires k), 2 * k ≤ w.val → v.getLsbD w.val = false) :
    ∀ (n : ℕ) (hn : n ≤ k),
      let v' := evalBoolSLP (mulMod2pKPrefix k n hn) v
      (∀ w : Fin (mulNumWires k), w.val < 2 * k → v'.getLsbD w.val = v.getLsbD w.val) ∧
      (∀ w : Fin (mulNumWires k), 3 * k + n * (3 * k + 1) ≤ w.val → v'.getLsbD w.val = false) ∧
      readReg (mulWireAcc k ⟨n, by omega⟩) v' =
        ((∑ i : Fin n, if v.getLsbD (mulWireA k ⟨i.val, by omega⟩).val then 2 ^ i.val else 0) *
          readReg (mulWireB k) v) % 2 ^ k
  | 0, _ => by
    dsimp only [mulMod2pKPrefix, evalBoolSLP]
    refine ⟨fun _ _ => rfl, fun w hw => hzero w (by omega), ?_⟩
    simp only [Fin.sum_univ_zero, zero_mul, Nat.zero_mod, readReg]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : v.getLsbD (mulWireAcc k ⟨0, by omega⟩ i).val = false :=
      hzero _ (by dsimp only [mulWireAcc]; simp)
    rw [h0]; simp
  | n + 1, hn => by
    obtain ⟨ih_in, ih_z, ih_acc⟩ := evalBoolSLP_mulMod2pKPrefix k v hzero n (by omega)
    let j : Fin k := ⟨n, by omega⟩
    let v0 := evalBoolSLP (mulMod2pKPrefix k n (by omega)) v
    let pp := partialProdPrefix (mulWireA k j) (mulWireB k) (mulWirePP k j) j.val
      (mulWireA_ne_B k j) (mulWireA_ne_PP k j) (mulWireB_ne_PP k j) k le_rfl
    let v1 := evalBoolSLP pp v0
    have hpp_inj : Function.Injective (mulWirePP k j) := fun i₁ i₂ h => by
      have hv := congrArg Fin.val h; rw [mulWirePP_val, mulWirePP_val] at hv; exact Fin.ext (by omega)
    have hpp_zero : ∀ i : Fin k, v0.getLsbD (mulWirePP k j i).val = false :=
      fun i => ih_z (mulWirePP k j i) (by rw [mulWirePP_val]; dsimp [j]; omega)
    obtain ⟨hpp_out, -, -⟩ := evalBoolSLP_partialProdPrefix
      (mulWireA k j) (mulWireB k) (mulWirePP k j) j.val
      (mulWireA_ne_B k j) (mulWireA_ne_PP k j) (mulWireB_ne_PP k j) hpp_inj v0 hpp_zero k le_rfl
    have hpp_val : readReg (mulWirePP k j) v1 =
        ((if v.getLsbD (mulWireA k j).val then 1 else 0) * (readReg (mulWireB k) v * 2 ^ n)) % 2 ^ k := by
      have h := readReg_partialProd (mulWireA k j) (mulWireB k) (mulWirePP k j) j.val
        (mulWireA_ne_B k j) (mulWireA_ne_PP k j) (mulWireB_ne_PP k j) hpp_inj v0 hpp_zero
      have ha : v0.getLsbD (mulWireA k j).val = v.getLsbD (mulWireA k j).val :=
        ih_in (mulWireA k j) (by rw [mulWireA_val]; omega)
      have hb : readReg (mulWireB k) v0 = readReg (mulWireB k) v := by
        unfold readReg
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ih_in (mulWireB k i) (by rw [mulWireB_val]; omega)]
      simpa only [ha, hb] using h
    have hacc0_eq : readReg (mulWireAcc k ⟨n, by omega⟩) v1 = readReg (mulWireAcc k ⟨n, by omega⟩) v0 := by
      unfold readReg
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpp_out (mulWireAcc k ⟨n, by omega⟩ i) (fun l h => by
        have hv := congrArg Fin.val h
        have hlt : (mulWireAcc k ⟨n, by omega⟩ i).val < 3 * k + n * (3 * k + 1) :=
          mulWireAcc_lt_block k j i
        rw [mulWirePP_val] at hv; dsimp [j] at hv; omega)]
    -- Now apply `mapBoolSLP (mulAdderEmbed k j) (rippleAdderSLP k)` on `v1`.
    have hpull_zero : ∀ w : Fin (4 * k + 1), 2 * k ≤ w.val →
        (pullBits (mulAdderEmbed k j) v1).getLsbD w.val = false := by
      intro w hw
      rw [getLsbD_pullBits, hpp_out _ (mulWirePP_ne_mulAdderEmbed_ge k j w hw)]
      exact ih_z _ (mulAdderEmbed_ge_block_start k j w hw)
    obtain ⟨hadd_out, hadd_pull⟩ :=
      evalBoolSLP_mapBoolSLP (mulAdderEmbed k j) (mulAdderEmbed_injective k j) (rippleAdderSLP k) v1
    obtain ⟨-, hadd_mod⟩ :=
      evalBoolSLP_rippleAdderSLP_mod k (pullBits (mulAdderEmbed k j) v1) hpull_zero
    have hstep_eq : evalBoolSLP (mulMod2pKPrefix k (n + 1) hn) v =
        evalBoolSLP (mapBoolSLP (mulAdderEmbed k j) (mulAdderEmbed_injective k j) (rippleAdderSLP k)) v1 := by
      change evalBoolSLP (mulMod2pKPrefix k n (by omega) ++
        (pp ++ mapBoolSLP (mulAdderEmbed k j) (mulAdderEmbed_injective k j) (rippleAdderSLP k))) v = _
      rw [evalBoolSLP_append, evalBoolSLP_append]
    dsimp only
    rw [hstep_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rw [hadd_out w (fun u h => by
        have hv := congrArg Fin.val h
        have hge := mulAdderEmbed_ge_2k k j u
        omega)]
      rw [hpp_out w (fun l h => by
        have hv := congrArg Fin.val h; rw [mulWirePP_val] at hv; omega)]
      exact ih_in w hw
    · intro w hw
      rw [hadd_out w (fun u h => by
        have hv := congrArg Fin.val h
        have hlt : (mulAdderEmbed k j u).val < 3 * k + (n + 1) * (3 * k + 1) :=
          mulAdderEmbed_ge_block k j u
        omega)]
      rw [hpp_out w (fun l h => by
        have hv := congrArg Fin.val h
        have hl := l.isLt
        rw [mulWirePP_val] at hv; dsimp [j] at hv
        nlinarith)]
      exact ih_z w (by nlinarith)
    · -- Combine `readReg` on `acc_{n+1}` via `hadd_pull` and `hadd_mod`.
      have hS : readReg (mulWireAcc k ⟨n + 1, by omega⟩)
          (evalBoolSLP (mapBoolSLP (mulAdderEmbed k j) (mulAdderEmbed_injective k j) (rippleAdderSLP k)) v1) =
          readReg (adderWireS k) (evalBoolSLP (rippleAdderSLP k) (pullBits (mulAdderEmbed k j) v1)) := by
        unfold readReg
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hadd_pull, getLsbD_pullBits]
        have hem : mulAdderEmbed k j (adderWireS k i) = mulWireAcc k ⟨n + 1, by omega⟩ i := by
          unfold mulAdderEmbed adderWireS
          have h1 : ¬(2 * k + i.val < k) := by omega
          have h2 : ¬(2 * k + i.val < 2 * k) := by omega
          have h3 : 2 * k + i.val < 3 * k := by omega
          simp only [h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left, j]
        rw [hem]
      have hA : readReg (adderWireA k) (pullBits (mulAdderEmbed k j) v1) =
          readReg (mulWireAcc k ⟨n, by omega⟩) v1 := by
        unfold readReg
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [getLsbD_pullBits]
        have hem : mulAdderEmbed k j (adderWireA k i) = mulWireAcc k ⟨n, by omega⟩ i := by
          unfold mulAdderEmbed adderWireA
          simp only [i.isLt, ↓reduceDIte, j]
        rw [hem]
      have hB : readReg (adderWireB k) (pullBits (mulAdderEmbed k j) v1) =
          readReg (mulWirePP k j) v1 := by
        unfold readReg
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [getLsbD_pullBits]
        have hem : mulAdderEmbed k j (adderWireB k i) = mulWirePP k j i := by
          unfold mulAdderEmbed adderWireB
          have h1 : ¬(k + i.val < k) := by omega
          have h2 : k + i.val < 2 * k := by omega
          simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
        rw [hem]
      rw [hS, hadd_mod, hA, hB, hacc0_eq, ih_acc, hpp_val, Nat.mod_add_mod, Nat.add_mod_mod]
      rw [Fin.sum_univ_castSucc, add_mul]
      simp only [Fin.val_castSucc, Fin.val_last]
      congr 1; congr 1
      cases v.getLsbD (mulWireA k j).val
      · simp
      · simp; ring

/-- **Exact Modular Multiplication Theorem for `mulMod2pKSLP k`** (`≤ 6 * k^2` `BoolGate`s):
When all ancilla wires `≥ 2 * k` start at `0`, `mulMod2pKSLP k` preserves all `2 * k` input bits
and writes `(readReg a v * readReg b v) % 2^k` into `mulWireAcc k (Fin.last k)`! -/
theorem evalBoolSLP_mulMod2pKSLP_mod (k : ℕ) (v : BitVec (mulNumWires k))
    (hzero : ∀ w : Fin (mulNumWires k), 2 * k ≤ w.val → v.getLsbD w.val = false) :
    let v' := evalBoolSLP (mulMod2pKSLP k) v
    (∀ w : Fin (mulNumWires k), w.val < 2 * k → v'.getLsbD w.val = v.getLsbD w.val) ∧
    readReg (mulWireAcc k ⟨k, Nat.lt_succ_self k⟩) v' =
      (readReg (mulWireA k) v * readReg (mulWireB k) v) % 2 ^ k := by
  obtain ⟨hpres, -, hacc⟩ := evalBoolSLP_mulMod2pKPrefix k v hzero k le_rfl
  refine ⟨hpres, ?_⟩
  simp only [Fin.eta] at hacc
  exact hacc

/-- Concrete gate-count certificate for `ℤ/2^15ℤ` (`MLKEMUnitaryGroup u 256 15`) and `12`-bit
reversible multiplication: `≤ 1,350` (`< 2^11`) and `≤ 864` (`< 2^10`) `BoolGate`s! -/
theorem mulMod2p15_and_12_gate_bounds :
    (mulMod2pKSLP 15).length ≤ 1350 ∧ (mulMod2pKSLP 12).length ≤ 864 :=
  ⟨by simpa using mulMod2pKSLP_length_le 15, by simpa using mulMod2pKSLP_length_le 12⟩

end QL.MLKEMn256
