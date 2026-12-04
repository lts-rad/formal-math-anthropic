/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectReversibleMod3329

/-!
# Verified Reversible `ℤ/3329ℤ` Modular Addition & `ℤ/2^kℤ` Multiply-Accumulate (`BoolSLP`)

Composes our verified `rippleAdderSLP`, `mulMod2pKSLP`, and `reduceMod3329OnceSLP` circuits via
`mapBoolSLP` into real, executable, garbage-preserving `BoolSLP`s (compiling 1-to-1 into native
`Crypto.Gate`s `{X, CNOT, CCX}` at exact `1` cycle/gate via `boolSLPToPlaced`):

1. **`addMod3329SLP`** (`≤ 171` `BoolGate`s on `106` wires):
   exact modular addition `(a + b) % 3329` for all `a, b < 3329`, preserving all `26` input bits
   (`evalBoolSLP_addMod3329SLP`).
2. **`macMod2pKSLP k`** (`≤ 6 * k^2 + 5 * k` `BoolGate`s, `≤ 1,425` gates at `k = 15`):
   exact multiply-accumulate `(acc + a * b) % 2^k`, preserving all `3 * k` input bits
   (`evalBoolSLP_macMod2pKSLP`).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum Matrix
open scoped Classical

/-! ## 1. Exact `ℤ/3329ℤ` Modular Addition `BoolSLP` (`≤ 171` `BoolGate`s) -/

/-- Total wires for `addMod3329SLP` (`106` wires):
- `[0 .. 13)`: input `a` (`< 3329`)
- `[13 .. 26)`: input `b` (`< 3329`)
- `[26 .. 39)`: raw sum `s = (a + b) % 2^13 = a + b` (`< 2 * 3329`)
- `[39 .. 53)`: adder carries (`14` wires)
- `[53 .. 106)`: `reduceMod3329OnceSLP` ancillas + output (mapped onto `[26 .. 39)` as input and
  `[53 .. 106)` as the `53` ancilla+output wires, so output `(a + b) % 3329` sits at `[93 .. 106)`!). -/
abbrev add3329Wires : ℕ := 106

abbrev add3329WireA (i : Fin 13) : Fin 106 := ⟨i.val, by omega⟩
abbrev add3329WireB (i : Fin 13) : Fin 106 := ⟨13 + i.val, by omega⟩
abbrev add3329WireSum (i : Fin 13) : Fin 106 := ⟨26 + i.val, by omega⟩
abbrev add3329WireOut (i : Fin 13) : Fin 106 := ⟨93 + i.val, by omega⟩

abbrev add3329AdderEmbed (w : Fin (4 * 13 + 1)) : Fin 106 := ⟨w.val, by omega⟩

lemma add3329AdderEmbed_injective : Function.Injective add3329AdderEmbed := fun _ _ h =>
  Fin.ext (by simpa [add3329AdderEmbed] using congrArg Fin.val h)

/-- Embed `reduceMod3329OnceSLP` (`66` wires):
- `[0 .. 13)` → `[26 .. 39)` (the raw sum `a + b`)
- `[13 .. 66)` → `[53 .. 106)` (constant `4863`, `s_minus_q`, carries, and output at `[93 .. 106)`). -/
@[expose] def add3329RedEmbed (w : Fin 66) : Fin 106 :=
  if h : w.val < 13 then ⟨26 + w.val, by omega⟩ else ⟨40 + w.val, by omega⟩

lemma add3329RedEmbed_injective : Function.Injective add3329RedEmbed := by
  intro w₁ w₂ h
  have hv := congrArg Fin.val h
  unfold add3329RedEmbed at hv
  by_cases h1 : w₁.val < 13 <;> by_cases h2 : w₂.val < 13
  · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext (by omega)
  · simp only [h1, h2, ↓reduceDIte] at hv; omega
  · simp only [h1, h2, ↓reduceDIte] at hv; omega
  · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext (by omega)

/-- Exact `ℤ/3329ℤ` reversible modular addition `BoolSLP` (`≤ 171` `BoolGate`s):
computes `(a + b) % 3329` into `add3329WireOut` (`[93 .. 106)`) while preserving `a` and `b`. -/
@[expose] def addMod3329SLP : List (BoolGate 106) :=
  mapBoolSLP add3329AdderEmbed add3329AdderEmbed_injective (rippleAdderSLP 13) ++
  mapBoolSLP add3329RedEmbed add3329RedEmbed_injective reduceMod3329OnceSLP

theorem addMod3329SLP_length_le : addMod3329SLP.length ≤ 171 := by
  unfold addMod3329SLP
  rw [List.length_append, mapBoolSLP_length, rippleAdderSLP_length, mapBoolSLP_length]
  have hr := reduceMod3329OnceSLP_length_le
  omega

/-- **Exact `ℤ/3329ℤ` Modular Addition Theorem** (`≤ 171` `BoolGate`s):
For all `a, b < 3329` with all ancillas (`≥ 26`) initialized to `0`, `addMod3329SLP` preserves
all `26` input bits and writes `(a + b) % 3329` into `add3329WireOut`! -/
theorem evalBoolSLP_addMod3329SLP (v : BitVec 106)
    (hzero : ∀ w : Fin 106, 26 ≤ w.val → v.getLsbD w.val = false)
    (ha : readReg add3329WireA v < 3329) (hb : readReg add3329WireB v < 3329) :
    let v' := evalBoolSLP addMod3329SLP v
    (∀ w : Fin 106, w.val < 26 → v'.getLsbD w.val = v.getLsbD w.val) ∧
    readReg add3329WireOut v' = (readReg add3329WireA v + readReg add3329WireB v) % 3329 := by
  let p1 := mapBoolSLP add3329AdderEmbed add3329AdderEmbed_injective (rippleAdderSLP 13)
  let p2 := mapBoolSLP add3329RedEmbed add3329RedEmbed_injective reduceMod3329OnceSLP
  let v1 := evalBoolSLP p1 v
  have hpull1_zero : ∀ w : Fin (4 * 13 + 1), 2 * 13 ≤ w.val →
      (pullBits add3329AdderEmbed v).getLsbD w.val = false := fun w hw => by
    rw [getLsbD_pullBits]; exact hzero _ (by dsimp [add3329AdderEmbed]; omega)
  obtain ⟨h1_out, h1_pull⟩ := evalBoolSLP_mapBoolSLP add3329AdderEmbed add3329AdderEmbed_injective (rippleAdderSLP 13) v
  obtain ⟨h1_in, h1_mod⟩ := evalBoolSLP_rippleAdderSLP_mod 13 (pullBits add3329AdderEmbed v) hpull1_zero
  have hsum_v1 : readReg add3329WireSum v1 = readReg add3329WireA v + readReg add3329WireB v := by
    have hS : readReg add3329WireSum v1 =
        readReg (adderWireS 13) (evalBoolSLP (rippleAdderSLP 13) (pullBits add3329AdderEmbed v)) := by
      unfold readReg
      refine Finset.sum_congr rfl fun i _ => ?_
      have hem : add3329AdderEmbed (adderWireS 13 i) = add3329WireSum i := Fin.ext rfl
      rw [← hem, ← getLsbD_pullBits add3329AdderEmbed v1, h1_pull]
    have hA : readReg (adderWireA 13) (pullBits add3329AdderEmbed v) = readReg add3329WireA v := by
      unfold readReg; refine Finset.sum_congr rfl fun i _ => ?_; rw [getLsbD_pullBits]; rfl
    have hB : readReg (adderWireB 13) (pullBits add3329AdderEmbed v) = readReg add3329WireB v := by
      unfold readReg; refine Finset.sum_congr rfl fun i _ => ?_; rw [getLsbD_pullBits]; rfl
    rw [hS, h1_mod, hA, hB]
    exact Nat.mod_eq_of_lt (by omega)
  have hpull2_zero : ∀ w : Fin 66, 13 ≤ w.val →
      (pullBits add3329RedEmbed v1).getLsbD w.val = false := by
    intro w hw
    rw [getLsbD_pullBits]
    have hge : 53 ≤ (add3329RedEmbed w).val := by
      unfold add3329RedEmbed; rw [dite_eq_right (by omega)]; dsimp; omega
    rw [h1_out _ (fun u h => by
      have hv := congrArg Fin.val h; dsimp [add3329AdderEmbed] at hv; omega)]
    exact hzero _ (by omega)
  have hpull2_X : readReg redWireX (pullBits add3329RedEmbed v1) = readReg add3329WireSum v1 := by
    unfold readReg
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [getLsbD_pullBits]
    have hem : add3329RedEmbed (redWireX i) = add3329WireSum i := by
      unfold add3329RedEmbed; rw [dite_eq_left i.isLt]
    rw [hem]
  obtain ⟨h2_out, h2_pull⟩ := evalBoolSLP_mapBoolSLP add3329RedEmbed add3329RedEmbed_injective reduceMod3329OnceSLP v1
  obtain ⟨-, h2_mod⟩ := evalBoolSLP_reduceMod3329OnceSLP (pullBits add3329RedEmbed v1) hpull2_zero
    (by rw [hpull2_X, hsum_v1]; omega)
  have hstep : evalBoolSLP addMod3329SLP v = evalBoolSLP p2 v1 := by
    change evalBoolSLP (p1 ++ p2) v = _; rw [evalBoolSLP_append]
  dsimp only
  rw [hstep]
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [h2_out w (fun u h => by
      have hv := congrArg Fin.val h; unfold add3329RedEmbed at hv
      by_cases hu : u.val < 13 <;> simp only [hu, ↓reduceDIte] at hv <;> omega)]
    let u : Fin (4 * 13 + 1) := ⟨w.val, by omega⟩
    have hem : add3329AdderEmbed u = w := Fin.ext rfl
    rw [← hem, ← getLsbD_pullBits add3329AdderEmbed v1 u, h1_pull, h1_in u (by dsimp [u]; omega),
      getLsbD_pullBits]
  · have hOut : readReg add3329WireOut (evalBoolSLP p2 v1) =
        readReg redWireOut (evalBoolSLP reduceMod3329OnceSLP (pullBits add3329RedEmbed v1)) := by
      unfold readReg
      refine Finset.sum_congr rfl fun i _ => ?_
      have hem : add3329RedEmbed (redWireOut i) = add3329WireOut i := by
        unfold add3329RedEmbed; rw [dite_eq_right (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)
      rw [← hem, ← getLsbD_pullBits add3329RedEmbed (evalBoolSLP p2 v1), h2_pull]
    rw [hOut, h2_mod, hpull2_X, hsum_v1]

/-! ## 2. Exact `ℤ/2^kℤ` Multiply-Accumulate `BoolSLP` (`≤ 6 * k^2 + 5 * k` `BoolGate`s) -/

/-- Total wires for `macMod2pKSLP k`:
- `[0 .. k)`: input `a`
- `[k .. 2k)`: input `b`
- `[2k .. 3k)`: input `acc`
- `[3k .. 3k + mulNumWires k - 2k)`: `mulMod2pKSLP k` internal wires (product sits at
  `mulWireAcc k ⟨k, _⟩` shifted by `+k`)
- Next `2 * k + 1` wires: final `rippleAdderSLP k` output `(acc + a * b) % 2^k` and carries! -/
abbrev macNumWires (k : ℕ) : ℕ := mulNumWires k + 3 * k + 1

@[expose] def macWireA (k : ℕ) (i : Fin k) : Fin (macNumWires k) :=
  ⟨i.val, by dsimp [macNumWires, mulNumWires]; omega⟩
@[expose] def macWireB (k : ℕ) (i : Fin k) : Fin (macNumWires k) :=
  ⟨k + i.val, by dsimp [macNumWires, mulNumWires]; omega⟩
@[expose] def macWireAcc (k : ℕ) (i : Fin k) : Fin (macNumWires k) :=
  ⟨mulNumWires k + i.val, by dsimp [macNumWires, mulNumWires]; omega⟩
@[expose] def macWireOut (k : ℕ) (i : Fin k) : Fin (macNumWires k) :=
  ⟨mulNumWires k + k + i.val, by dsimp [macNumWires, mulNumWires]; omega⟩
@[expose] def macWireCarry (k : ℕ) (i : Fin (k + 1)) : Fin (macNumWires k) :=
  ⟨mulNumWires k + 2 * k + i.val, by dsimp [macNumWires, mulNumWires]; omega⟩

@[expose] def macMulEmbed (k : ℕ) (w : Fin (mulNumWires k)) : Fin (macNumWires k) :=
  ⟨w.val, by dsimp [macNumWires]; omega⟩

lemma macMulEmbed_injective (k : ℕ) : Function.Injective (macMulEmbed k) := fun _ _ h =>
  Fin.ext (by simpa [macMulEmbed] using congrArg Fin.val h)

@[expose] def macAddEmbed (k : ℕ) (w : Fin (4 * k + 1)) : Fin (macNumWires k) :=
  if h1 : w.val < k then macWireAcc k ⟨w.val, h1⟩
  else if h2 : w.val < 2 * k then macMulEmbed k (mulWireAcc k ⟨k, by omega⟩ ⟨w.val - k, by omega⟩)
  else if h3 : w.val < 3 * k then macWireOut k ⟨w.val - 2 * k, by omega⟩
  else macWireCarry k ⟨w.val - 3 * k, by omega⟩

lemma macAddEmbed_injective (k : ℕ) : Function.Injective (macAddEmbed k) := by
  intro w₁ w₂ h
  have hv := congrArg Fin.val h
  unfold macAddEmbed at hv
  by_cases h1 : w₁.val < k <;> by_cases h1' : w₂.val < k
  · simp only [h1, h1', ↓reduceDIte, macWireAcc] at hv; exact Fin.ext (by omega)
  · simp only [h1, h1', ↓reduceDIte, macWireAcc] at hv
    by_cases h2' : w₂.val < 2 * k
    · simp only [h2', ↓reduceDIte, macMulEmbed] at hv
      have hlt := (mulWireAcc k ⟨k, by omega⟩ ⟨w₂.val - k, by omega⟩).isLt
      omega
    · by_cases h3' : w₂.val < 3 * k
      · simp only [h2', h3', ↓reduceDIte, macWireOut] at hv; omega
      · simp only [h2', h3', ↓reduceDIte, macWireCarry] at hv; omega
  · simp only [h1, h1', ↓reduceDIte, macWireAcc] at hv
    by_cases h2 : w₁.val < 2 * k
    · simp only [h2, ↓reduceDIte, macMulEmbed] at hv
      have hlt := (mulWireAcc k ⟨k, by omega⟩ ⟨w₁.val - k, by omega⟩).isLt
      omega
    · by_cases h3 : w₁.val < 3 * k
      · simp only [h2, h3, ↓reduceDIte, macWireOut] at hv; omega
      · simp only [h2, h3, ↓reduceDIte, macWireCarry] at hv; omega
  · simp only [h1, h1', ↓reduceDIte] at hv
    by_cases h2 : w₁.val < 2 * k <;> by_cases h2' : w₂.val < 2 * k
    · simp only [h2, h2', ↓reduceDIte, macMulEmbed] at hv
      have hm := (mulWireAcc k ⟨k, by omega⟩ ⟨w₁.val - k, by omega⟩).val
      unfold mulWireAcc at hv
      by_cases hk0 : k = 0
      · omega
      · simp only [hk0, ↓reduceDIte] at hv; exact Fin.ext (by omega)
    · simp only [h2, h2', ↓reduceDIte, macMulEmbed] at hv
      have hlt := (mulWireAcc k ⟨k, by omega⟩ ⟨w₁.val - k, by omega⟩).isLt
      by_cases h3' : w₂.val < 3 * k
      · simp only [h3', ↓reduceDIte, macWireOut] at hv; omega
      · simp only [h3', ↓reduceDIte, macWireCarry] at hv; omega
    · simp only [h2, h2', ↓reduceDIte, macMulEmbed] at hv
      have hlt := (mulWireAcc k ⟨k, by omega⟩ ⟨w₂.val - k, by omega⟩).isLt
      by_cases h3 : w₁.val < 3 * k
      · simp only [h3, ↓reduceDIte, macWireOut] at hv; omega
      · simp only [h3, ↓reduceDIte, macWireCarry] at hv; omega
    · simp only [h2, h2', ↓reduceDIte] at hv
      by_cases h3 : w₁.val < 3 * k <;> by_cases h3' : w₂.val < 3 * k
      · simp only [h3, h3', ↓reduceDIte, macWireOut] at hv; exact Fin.ext (by omega)
      · simp only [h3, h3', ↓reduceDIte, macWireOut, macWireCarry] at hv; omega
      · simp only [h3, h3', ↓reduceDIte, macWireOut, macWireCarry] at hv; omega
      · simp only [h3, h3', ↓reduceDIte, macWireCarry] at hv; exact Fin.ext (by omega)

/-- Exact `k`-bit reversible multiply-accumulate `BoolSLP` (`≤ 6 * k^2 + 5 * k` `BoolGate`s):
computes `(acc + a * b) % 2^k` into `macWireOut k`, preserving `a`, `b`, and `acc`. -/
@[expose] def macMod2pKSLP (k : ℕ) : List (BoolGate (macNumWires k)) :=
  mapBoolSLP (macMulEmbed k) (macMulEmbed_injective k) (mulMod2pKSLP k) ++
  mapBoolSLP (macAddEmbed k) (macAddEmbed_injective k) (rippleAdderSLP k)

theorem macMod2pKSLP_length_le (k : ℕ) : (macMod2pKSLP k).length ≤ 6 * k ^ 2 + 5 * k := by
  unfold macMod2pKSLP
  rw [List.length_append, mapBoolSLP_length, mapBoolSLP_length, rippleAdderSLP_length]
  have hm := mulMod2pKSLP_length_le k
  omega

/-- **Exact `ℤ/2^kℤ` Multiply-Accumulate Theorem**:
When all ancillas outside `a, b, acc` start at `0`, `macMod2pKSLP k` preserves `a`, `b`, and `acc`
and writes `(acc + a * b) % 2^k` into `macWireOut k` (`≤ 1,425` gates at `k = 15`)! -/
theorem evalBoolSLP_macMod2pKSLP (k : ℕ) (v : BitVec (macNumWires k))
    (hzero1 : ∀ w : Fin (macNumWires k), 2 * k ≤ w.val → w.val < mulNumWires k → v.getLsbD w.val = false)
    (hzero2 : ∀ w : Fin (macNumWires k), mulNumWires k + k ≤ w.val → v.getLsbD w.val = false) :
    let v' := evalBoolSLP (macMod2pKSLP k) v
    (∀ i : Fin k, v'.getLsbD (macWireA k i).val = v.getLsbD (macWireA k i).val) ∧
    (∀ i : Fin k, v'.getLsbD (macWireB k i).val = v.getLsbD (macWireB k i).val) ∧
    (∀ i : Fin k, v'.getLsbD (macWireAcc k i).val = v.getLsbD (macWireAcc k i).val) ∧
    readReg (macWireOut k) v' =
      (readReg (macWireAcc k) v + readReg (macWireA k) v * readReg (macWireB k) v) % 2 ^ k := by
  let p1 := mapBoolSLP (macMulEmbed k) (macMulEmbed_injective k) (mulMod2pKSLP k)
  let p2 := mapBoolSLP (macAddEmbed k) (macAddEmbed_injective k) (rippleAdderSLP k)
  let v1 := evalBoolSLP p1 v
  have hpull1_zero : ∀ w : Fin (mulNumWires k), 2 * k ≤ w.val →
      (pullBits (macMulEmbed k) v).getLsbD w.val = false := fun w hw => by
    rw [getLsbD_pullBits]; exact hzero1 _ (by dsimp [macMulEmbed]; omega) (by dsimp [macMulEmbed]; exact w.isLt)
  obtain ⟨h1_out, h1_pull⟩ := evalBoolSLP_mapBoolSLP (macMulEmbed k) (macMulEmbed_injective k) (mulMod2pKSLP k) v
  obtain ⟨h1_in, h1_mod⟩ := evalBoolSLP_mulMod2pKSLP_mod k (pullBits (macMulEmbed k) v) hpull1_zero
  have hpull2_zero : ∀ w : Fin (4 * k + 1), 2 * k ≤ w.val →
      (pullBits (macAddEmbed k) v1).getLsbD w.val = false := by
    intro w hw
    rw [getLsbD_pullBits]
    have hge : mulNumWires k + k ≤ (macAddEmbed k w).val := by
      unfold macAddEmbed
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      by_cases h3 : w.val < 3 * k
      · simp only [h3, ↓reduceDIte, macWireOut]; omega
      · simp only [h3, ↓reduceDIte, macWireCarry]; omega
    rw [h1_out _ (fun u h => by
      have hv := congrArg Fin.val h; dsimp [macMulEmbed] at hv; have := u.isLt; omega)]
    exact hzero2 _ hge
  obtain ⟨h2_out, h2_pull⟩ := evalBoolSLP_mapBoolSLP (macAddEmbed k) (macAddEmbed_injective k) (rippleAdderSLP k) v1
  obtain ⟨h2_in, h2_mod⟩ := evalBoolSLP_rippleAdderSLP_mod k (pullBits (macAddEmbed k) v1) hpull2_zero
  have hstep : evalBoolSLP (macMod2pKSLP k) v = evalBoolSLP p2 v1 := by
    change evalBoolSLP (p1 ++ p2) v = _; rw [evalBoolSLP_append]
  dsimp only
  rw [hstep]
  have hnot_add_AB : ∀ (w : Fin (macNumWires k)), w.val < 2 * k →
      ∀ u : Fin (4 * k + 1), macAddEmbed k u ≠ w := by
    intro w hw u h
    have hv := congrArg Fin.val h
    unfold macAddEmbed at hv
    by_cases h1 : u.val < k
    · simp only [h1, ↓reduceDIte, macWireAcc] at hv; dsimp [mulNumWires] at hv; omega
    · by_cases h2 : u.val < 2 * k
      · simp only [h1, h2, ↓reduceDIte, macMulEmbed] at hv
        unfold mulWireAcc at hv
        by_cases hk0 : k = 0
        · omega
        · simp only [hk0, ↓reduceDIte] at hv; omega
      · by_cases h3 : u.val < 3 * k
        · simp only [h1, h2, h3, ↓reduceDIte, macWireOut] at hv; dsimp [mulNumWires] at hv; omega
        · simp only [h1, h2, h3, ↓reduceDIte, macWireCarry] at hv; dsimp [mulNumWires] at hv; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [h2_out _ (hnot_add_AB _ (by dsimp [macWireA]; omega))]
    have hem : macMulEmbed k (mulWireA k i) = macWireA k i := Fin.ext rfl
    rw [← hem, ← getLsbD_pullBits (macMulEmbed k) v1, h1_pull, h1_in _ (by dsimp [mulWireA]; omega),
      getLsbD_pullBits]
  · intro i
    rw [h2_out _ (hnot_add_AB _ (by dsimp [macWireB]; omega))]
    have hem : macMulEmbed k (mulWireB k i) = macWireB k i := Fin.ext rfl
    rw [← hem, ← getLsbD_pullBits (macMulEmbed k) v1, h1_pull, h1_in _ (by dsimp [mulWireB]; omega),
      getLsbD_pullBits]
  · intro i
    have hem : macAddEmbed k (adderWireA k i) = macWireAcc k i := by
      unfold macAddEmbed; rw [dite_eq_left (by dsimp [adderWireA]; exact i.isLt)]; rfl
    rw [← hem, ← getLsbD_pullBits (macAddEmbed k) (evalBoolSLP p2 v1), h2_pull,
      h2_in _ (by dsimp [adderWireA]; omega), getLsbD_pullBits, hem]
    exact h1_out _ (fun u h => by
      have hv := congrArg Fin.val h; dsimp [macMulEmbed, macWireAcc] at hv; have := u.isLt; omega)
  · have hOut : readReg (macWireOut k) (evalBoolSLP p2 v1) =
        readReg (adderWireS k) (evalBoolSLP (rippleAdderSLP k) (pullBits (macAddEmbed k) v1)) := by
      unfold readReg
      refine Finset.sum_congr rfl fun i _ => ?_
      have hem : macAddEmbed k (adderWireS k i) = macWireOut k i := by
        unfold macAddEmbed
        rw [dite_eq_right (by dsimp [adderWireS]; omega), dite_eq_right (by dsimp [adderWireS]; omega),
          dite_eq_left (by dsimp [adderWireS]; omega)]
        exact Fin.ext (by dsimp [macWireOut, adderWireS]; omega)
      rw [← hem, ← getLsbD_pullBits (macAddEmbed k) (evalBoolSLP p2 v1), h2_pull]
    have hAcc : readReg (adderWireA k) (pullBits (macAddEmbed k) v1) = readReg (macWireAcc k) v := by
      unfold readReg
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [getLsbD_pullBits]
      have hem : macAddEmbed k (adderWireA k i) = macWireAcc k i := by
        unfold macAddEmbed; rw [dite_eq_left (by dsimp [adderWireA]; exact i.isLt)]; rfl
      rw [hem, h1_out _ (fun u h => by
        have hv := congrArg Fin.val h; dsimp [macMulEmbed, macWireAcc] at hv; have := u.isLt; omega)]
    have hProd : readReg (adderWireB k) (pullBits (macAddEmbed k) v1) =
        (readReg (macWireA k) v * readReg (macWireB k) v) % 2 ^ k := by
      have hB : readReg (adderWireB k) (pullBits (macAddEmbed k) v1) =
          readReg (mulWireAcc k ⟨k, by omega⟩) (evalBoolSLP (mulMod2pKSLP k) (pullBits (macMulEmbed k) v)) := by
        unfold readReg
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [getLsbD_pullBits]
        have hem : macAddEmbed k (adderWireB k i) = macMulEmbed k (mulWireAcc k ⟨k, by omega⟩ i) := by
          unfold macAddEmbed
          rw [dite_eq_right (by dsimp [adderWireB]; omega), dite_eq_left (by dsimp [adderWireB]; omega)]
          congr 2; exact Fin.ext (by dsimp [adderWireB]; omega)
        rw [hem, ← getLsbD_pullBits (macMulEmbed k) v1, h1_pull]
      have hA : readReg (mulWireA k) (pullBits (macMulEmbed k) v) = readReg (macWireA k) v := by
        unfold readReg; refine Finset.sum_congr rfl fun i _ => ?_; rw [getLsbD_pullBits]; rfl
      have hB' : readReg (mulWireB k) (pullBits (macMulEmbed k) v) = readReg (macWireB k) v := by
        unfold readReg; refine Finset.sum_congr rfl fun i _ => ?_; rw [getLsbD_pullBits]; rfl
      rw [hB, h1_mod, hA, hB']
    rw [hOut, h2_mod, hAcc, hProd, Nat.add_mod_mod]

end QL.MLKEMn256
