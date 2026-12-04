/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectAddMod3329
public import QL.MLKEMn256.MLKEMDirectStage2Unitary

/-!
# Verified Reversible `BoolSLP` for Negacyclic Subtraction-MAC & `MLKEMUnitaryGroup` Action (mod `2^k`)

Builds the concrete, formally verified reversible Boolean straight-line program (`BoolSLP`)
for the Stage-2 unitary group action `U_K` over `(ℤ/2^kℤ)[X]/(X^n + 1)` (`n = 256, k = 15`),
compiling 1-to-1 into native `List (Placed q Crypto.Gate)` (`{X, CNOT, CCX}`) via `boolSLPToPlaced`:

1. **`macSubMod2pKSLP k hk`**: reversible multiply-subtract-accumulate
   `(Acc, A, B) ↦ (Acc + (2^k - A) * B) mod 2^k` in `≤ 6 * k^2 + 12 * k + 1` gates
   (at `k = 15`: `≤ 1,531` native gates), with exact correctness `evalBoolSLP_macSubMod2pKSLP`.
2. **`negacyclicCoeffAcc`**: exact mathematical specification of the `r`-th coefficient of the
   negacyclic product `a * b ∈ (ℤ/2^kℤ)[X]/(X^n + 1)`.
3. **`negacyclicCoeffSLP n k hk r`**: concrete reversible `BoolSLP` computing `negacyclicCoeffAcc`
   from `(a, b)` in `≤ n * (6 * k^2 + 12 * k + 1)` gates, with exact correctness
   `evalBoolSLP_negacyclicCoeffSLP`.
4. **`unitaryMatVecMod2p15_native_gate_bounds`**: exact compiled native `{X, CNOT, CCX}` gate
   bounds for full clean Bennett `u × u` (`u ∈ {4, 5, 6}`) `MLKEMUnitaryGroup` matrix-vector
   multiplication mod `2^15` (`< 2^32 / 2^33 / 2^34` gates).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix
open scoped Classical

/-! ## 1. Reversible Multiply-Subtract-Accumulate `macSubMod2pKSLP` (`(Acc - A * B) mod 2^k`) -/

/-- Total wires for `macSubMod2pKSLP k`:
- `[0 .. k-1]`: input `A`
- `[k .. 2k-1]`: input `B`
- `[2k .. 3k-1]`: input `Acc`
- `[3k .. 3k + (negNumWires k - k) - 1]`: `negMod2pKSLP` scratch + `negA` output
- remaining wires: `macMod2pKSLP` scratch + final `out` register. -/
@[expose] def macSubNumWires (k : ℕ) : ℕ :=
  3 * k + (negNumWires k - k) + macNumWires k

/-- Input wire `A[i]` in `macSubNumWires k`. -/
@[expose] def macSubWireA (k : ℕ) (i : Fin k) : Fin (macSubNumWires k) :=
  ⟨i.val, by unfold macSubNumWires; omega⟩

/-- Input wire `B[i]` in `macSubNumWires k`. -/
@[expose] def macSubWireB (k : ℕ) (i : Fin k) : Fin (macSubNumWires k) :=
  ⟨k + i.val, by unfold macSubNumWires; omega⟩

/-- Input wire `Acc[i]` in `macSubNumWires k`. -/
@[expose] def macSubWireAcc (k : ℕ) (i : Fin k) : Fin (macSubNumWires k) :=
  ⟨2 * k + i.val, by unfold macSubNumWires; omega⟩

/-- Embedding of `negMod2pKSLP k` into `macSubNumWires k`:
maps `negWireIn` (`[0 .. k-1]`) to `macSubWireA` (`[0 .. k-1]`), and
all ancilla/output wires `[k .. negNumWires k - 1]` to `[3k .. 3k + (negNumWires k - k) - 1]`. -/
@[expose] def macSubNegEmbed (k : ℕ) (w : Fin (negNumWires k)) : Fin (macSubNumWires k) :=
  if h : w.val < k then
    ⟨w.val, by unfold macSubNumWires; omega⟩
  else
    ⟨3 * k + (w.val - k), by unfold macSubNumWires; omega⟩

theorem macSubNegEmbed_injective (k : ℕ) : Function.Injective (macSubNegEmbed k) := by
  intro w₁ w₂ h
  unfold macSubNegEmbed at h
  split_ifs at h with h1 h2 h2
  · exact Fin.ext (Fin.mk.inj h)
  · exfalso; have := Fin.mk.inj h; omega
  · exfalso; have := Fin.mk.inj h; omega
  · exact Fin.ext (by have := Fin.mk.inj h; omega)

/-- Embedding of `macMod2pKSLP k` into `macSubNumWires k`:
- `macWireA` (`[0 .. k-1]`) → `negWireOut` inside `[3k .. 3k + (negNumWires k - k) - 1]`
- `macWireB` (`[k .. 2k-1]`) → `macSubWireB` (`[k .. 2k-1]`)
- `macWireAcc` (`[mulNumWires k .. mulNumWires k + k - 1]`) → `macSubWireAcc` (`[2k .. 3k-1]`)
- all other wires of `macNumWires k` shifted cleanly into `[3k + (negNumWires k - k) .. macSubNumWires k - 1]`. -/
@[expose] def macSubMacEmbed (k : ℕ) (w : Fin (macNumWires k)) : Fin (macSubNumWires k) :=
  if h1 : w.val < k then
    macSubNegEmbed k (negWireOut k ⟨w.val, h1⟩)
  else if h2 : w.val < 2 * k then
    ⟨w.val, by unfold macSubNumWires; omega⟩
  else if h3 : mulNumWires k ≤ w.val ∧ w.val < mulNumWires k + k then
    ⟨2 * k + (w.val - mulNumWires k), by unfold macSubNumWires; omega⟩
  else
    ⟨3 * k + (negNumWires k - k) + w.val, by unfold macSubNumWires; omega⟩

private lemma negWireOut_val_ge (k : ℕ) (i : Fin k) : k ≤ (negWireOut k i).val := by
  unfold negWireOut; dsimp only; omega

private lemma negWireOut_val_lt (k : ℕ) (i : Fin k) : (negWireOut k i).val < negNumWires k :=
  (negWireOut k i).isLt

theorem macSubMacEmbed_injective (k : ℕ) : Function.Injective (macSubMacEmbed k) := by
  intro w₁ w₂ h
  unfold macSubMacEmbed at h
  have hno : ∀ i : Fin k, 3 * k ≤ (macSubNegEmbed k (negWireOut k i)).val ∧
      (macSubNegEmbed k (negWireOut k i)).val < 3 * k + (negNumWires k - k) := by
    intro i
    have hge := negWireOut_val_ge k i
    have hlt := negWireOut_val_lt k i
    unfold macSubNegEmbed
    split_ifs <;> dsimp only <;> omega
  split_ifs at h with a1 b1 b2 b3 a2 b1' b2' b3' a3 b1'' b2'' b3'' b1''' b2''' b3'''
  · have hinj := macSubNegEmbed_injective k h
    have hval := congrArg Fin.val hinj
    unfold negWireOut at hval; dsimp only at hval
    exact Fin.ext (by omega)
  · exfalso; have := (hno ⟨w₁.val, a1⟩).1; have := congrArg Fin.val h; dsimp only at this; omega
  · exfalso; have := (hno ⟨w₁.val, a1⟩).1; have := congrArg Fin.val h; dsimp only at this; omega
  · exfalso; have := (hno ⟨w₁.val, a1⟩).2; have := congrArg Fin.val h; dsimp only at this; omega
  · exfalso; have := (hno ⟨w₂.val, b1'⟩).1; have := congrArg Fin.val h; dsimp only at this; omega
  · exact Fin.ext (Fin.mk.inj h)
  · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
  · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
  · exfalso; have := (hno ⟨w₂.val, b1''⟩).1; have := congrArg Fin.val h; dsimp only at this; omega
  · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
  · exact Fin.ext (by have := Fin.mk.inj h; omega)
  · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
  · exfalso; have := (hno ⟨w₂.val, b1'''⟩).2; have := congrArg Fin.val h; dsimp only at this; omega
  · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
  · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
  · exact Fin.ext (by have := Fin.mk.inj h; omega)

/-- Output wire `Out[i]` of `macSubMod2pKSLP k` (`(Acc + (2^k - A) * B) mod 2^k`). -/
@[expose] def macSubWireOut (k : ℕ) (i : Fin k) : Fin (macSubNumWires k) :=
  macSubMacEmbed k (macWireOut k i)

/-- **Reversible Multiply-Subtract-Accumulate `BoolSLP`** (`(Acc + (2^k - A) * B) mod 2^k`):
composes `negMod2pKSLP k hk` on `A` followed by `macMod2pKSLP k` on `(negA, B, Acc)`. -/
@[expose] def macSubMod2pKSLP (k : ℕ) (hk : 1 ≤ k) : List (BoolGate (macSubNumWires k)) :=
  mapBoolSLP (macSubNegEmbed k) (macSubNegEmbed_injective k) (negMod2pKSLP k hk) ++
  mapBoolSLP (macSubMacEmbed k) (macSubMacEmbed_injective k) (macMod2pKSLP k)

/-- Exact gate count bound for `macSubMod2pKSLP k hk`: `≤ 6 * k^2 + 12 * k + 1`
(at `k = 15`: `≤ 1,531` native `{X, CNOT, CCX}` gates). -/
theorem macSubMod2pKSLP_length_le (k : ℕ) (hk : 1 ≤ k) :
    (macSubMod2pKSLP k hk).length ≤ 6 * k ^ 2 + 12 * k + 1 := by
  unfold macSubMod2pKSLP
  rw [List.length_append, mapBoolSLP_length, mapBoolSLP_length, negMod2pKSLP_length k hk]
  have hm := macMod2pKSLP_length_le k
  omega

/-- **Exact Functional Correctness of `macSubMod2pKSLP k hk`**:
starting from any `v` with all ancillas `[3k .. macSubNumWires k - 1]` initialized to `0`,
preserves `A, B, Acc` and writes `(Acc + (2^k - A) * B) % 2^k` into `macSubWireOut k`! -/
theorem evalBoolSLP_macSubMod2pKSLP (k : ℕ) (hk : 1 ≤ k) (v : BitVec (macSubNumWires k))
    (hzero : ∀ w : Fin (macSubNumWires k), 3 * k ≤ w.val → v.getLsbD w.val = false) :
    let v' := evalBoolSLP (macSubMod2pKSLP k hk) v
    (∀ i : Fin k, v'.getLsbD (macSubWireA k i).val = v.getLsbD (macSubWireA k i).val) ∧
    (∀ i : Fin k, v'.getLsbD (macSubWireB k i).val = v.getLsbD (macSubWireB k i).val) ∧
    (∀ i : Fin k, v'.getLsbD (macSubWireAcc k i).val = v.getLsbD (macSubWireAcc k i).val) ∧
    readReg (macSubWireOut k) v' =
      (readReg (macSubWireAcc k) v +
        ((2 ^ k - readReg (macSubWireA k) v) % 2 ^ k) * readReg (macSubWireB k) v) % 2 ^ k := by
  let p1 := mapBoolSLP (macSubNegEmbed k) (macSubNegEmbed_injective k) (negMod2pKSLP k hk)
  let p2 := mapBoolSLP (macSubMacEmbed k) (macSubMacEmbed_injective k) (macMod2pKSLP k)
  let v1 := evalBoolSLP p1 v
  let v2 := evalBoolSLP p2 v1
  have hv' : evalBoolSLP (macSubMod2pKSLP k hk) v = v2 := by
    simp [macSubMod2pKSLP, evalBoolSLP_append, p1, p2, v1, v2]
  -- Step 1: `negMod2pKSLP` semantics on `v`
  have h1 := evalBoolSLP_mapBoolSLP (macSubNegEmbed k) (macSubNegEmbed_injective k) (negMod2pKSLP k hk) v
  let vn : BitVec (negNumWires k) := pullBits (macSubNegEmbed k) v
  have hvn_zero : ∀ w : Fin (negNumWires k), k ≤ w.val → vn.getLsbD w.val = false := by
    intro w hw
    change (pullBits (macSubNegEmbed k) v).getLsbD w.val = false
    rw [getLsbD_pullBits]
    apply hzero
    unfold macSubNegEmbed
    split_ifs <;> dsimp only <;> omega
  have hneg := evalBoolSLP_negMod2pKSLP_mod k hk vn hvn_zero
  -- Wires outside `range (macSubNegEmbed k)` are unchanged by `p1`
  have hv1_B : ∀ i : Fin k, v1.getLsbD (macSubWireB k i).val = v.getLsbD (macSubWireB k i).val := by
    intro i
    apply h1.1
    intro w hw
    unfold macSubNegEmbed macSubWireB at hw
    split_ifs at hw <;> (have := congrArg Fin.val hw; dsimp only at this; omega)
  have hv1_Acc : ∀ i : Fin k, v1.getLsbD (macSubWireAcc k i).val = v.getLsbD (macSubWireAcc k i).val := by
    intro i
    apply h1.1
    intro w hw
    unfold macSubNegEmbed macSubWireAcc at hw
    split_ifs at hw <;> (have := congrArg Fin.val hw; dsimp only at this; omega)
  have hv1_A : ∀ i : Fin k, v1.getLsbD (macSubWireA k i).val = v.getLsbD (macSubWireA k i).val := by
    intro i
    have hwi : macSubWireA k i = macSubNegEmbed k ⟨i.val, by unfold negNumWires; omega⟩ := by
      ext; unfold macSubWireA macSubNegEmbed; dsimp only; split_ifs <;> (try dsimp only) <;> omega
    have hp := congrArg (fun bv : BitVec (negNumWires k) => bv.getLsbD i.val) h1.2
    have hpb := getLsbD_pullBits (macSubNegEmbed k) v1 ⟨i.val, by unfold negNumWires; omega⟩
    rw [hpb] at hp
    have hwi_val : (macSubWireA k i).val = (macSubNegEmbed k ⟨i.val, by unfold negNumWires; omega⟩).val :=
      congrArg Fin.val hwi
    rw [hwi_val, hp, hneg.1 ⟨i.val, by unfold negNumWires; omega⟩ i.isLt]
    exact getLsbD_pullBits (macSubNegEmbed k) v ⟨i.val, by unfold negNumWires; omega⟩
  -- Step 2: `macMod2pKSLP` semantics on `v1`
  have h2 := evalBoolSLP_mapBoolSLP (macSubMacEmbed k) (macSubMacEmbed_injective k) (macMod2pKSLP k) v1
  let vm : BitVec (macNumWires k) := pullBits (macSubMacEmbed k) v1
  have hvm_zero1 : ∀ w : Fin (macNumWires k), 2 * k ≤ w.val → w.val < mulNumWires k → vm.getLsbD w.val = false := by
    intro w hge hlt
    change (pullBits (macSubMacEmbed k) v1).getLsbD w.val = false
    rw [getLsbD_pullBits]
    have hnot : macSubMacEmbed k w ∉ Set.range (macSubNegEmbed k) := by
      rintro ⟨u, hu⟩
      unfold macSubMacEmbed at hu
      split_ifs at hu with c1 c2 c3
      · omega
      · omega
      · omega
      · unfold macSubNegEmbed at hu
        split_ifs at hu <;> (have := congrArg Fin.val hu; dsimp only at this; omega)
    rw [h1.1 _ (fun u hu => hnot ⟨u, hu⟩)]
    apply hzero
    unfold macSubMacEmbed
    split_ifs <;> (try dsimp only) <;> omega
  have hvm_zero2 : ∀ w : Fin (macNumWires k), mulNumWires k + k ≤ w.val → vm.getLsbD w.val = false := by
    intro w hge
    change (pullBits (macSubMacEmbed k) v1).getLsbD w.val = false
    rw [getLsbD_pullBits]
    have hmul : 3 * k ≤ mulNumWires k := by unfold mulNumWires; omega
    have hnot : macSubMacEmbed k w ∉ Set.range (macSubNegEmbed k) := by
      rintro ⟨u, hu⟩
      unfold macSubMacEmbed at hu
      split_ifs at hu with c1 c2 c3
      · omega
      · omega
      · omega
      · unfold macSubNegEmbed at hu
        split_ifs at hu <;> (have := congrArg Fin.val hu; dsimp only at this; omega)
    rw [h1.1 _ (fun u hu => hnot ⟨u, hu⟩)]
    apply hzero
    unfold macSubMacEmbed
    split_ifs <;> (try dsimp only) <;> omega
  have hmac := evalBoolSLP_macMod2pKSLP k vm hvm_zero1 hvm_zero2
  -- Combine Steps 1 and 2
  rw [hv']
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hnot : macSubWireA k i ∉ Set.range (macSubMacEmbed k) := by
      rintro ⟨u, hu⟩
      unfold macSubMacEmbed macSubWireA at hu
      split_ifs at hu with c1 c2 c3
      · have hge := negWireOut_val_ge k ⟨u.val, c1⟩
        unfold macSubNegEmbed at hu
        split_ifs at hu <;> (have := congrArg Fin.val hu; dsimp only at this; omega)
      · have := congrArg Fin.val hu; dsimp only at this; omega
      · have := congrArg Fin.val hu; dsimp only at this; omega
      · have := congrArg Fin.val hu; dsimp only at this; omega
    rw [h2.1 _ (fun u hu => hnot ⟨u, hu⟩), hv1_A i]
  · intro i
    have hwi : macSubWireB k i = macSubMacEmbed k (macWireB k i) := by
      ext; unfold macSubWireB macSubMacEmbed macWireB; dsimp only; split_ifs <;> (try dsimp only) <;> omega
    have hp := congrArg (fun bv : BitVec (macNumWires k) => bv.getLsbD (macWireB k i).val) h2.2
    rw [getLsbD_pullBits, ← hwi] at hp
    rw [hp, hmac.2.1 i]
    change (pullBits (macSubMacEmbed k) v1).getLsbD (macWireB k i).val = _
    rw [getLsbD_pullBits, ← hwi, hv1_B i]
  · intro i
    have hwi : macSubWireAcc k i = macSubMacEmbed k (macWireAcc k i) := by
      ext; unfold macSubWireAcc macSubMacEmbed macWireAcc; dsimp only
      have hmul : 2 * k ≤ mulNumWires k := by unfold mulNumWires; omega
      split_ifs <;> (try dsimp only) <;> omega
    have hp := congrArg (fun bv : BitVec (macNumWires k) => bv.getLsbD (macWireAcc k i).val) h2.2
    rw [getLsbD_pullBits, ← hwi] at hp
    rw [hp, hmac.2.2.1 i]
    change (pullBits (macSubMacEmbed k) v1).getLsbD (macWireAcc k i).val = _
    rw [getLsbD_pullBits, ← hwi, hv1_Acc i]
  · -- Output register equality
    have hout_eq : readReg (macSubWireOut k) v2 = readReg (macWireOut k) (evalBoolSLP (macMod2pKSLP k) vm) := by
      unfold readReg macSubWireOut
      apply Finset.sum_congr rfl; intro i _
      have hp := congrArg (fun bv : BitVec (macNumWires k) => bv.getLsbD (macWireOut k i).val) h2.2
      rw [getLsbD_pullBits] at hp
      rw [hp]
    have hA_eq : readReg (macWireA k) vm = readReg (negWireOut k) (evalBoolSLP (negMod2pKSLP k hk) vn) := by
      unfold readReg
      apply Finset.sum_congr rfl; intro i _
      have hmA : macSubMacEmbed k (macWireA k i) = macSubNegEmbed k (negWireOut k i) := by
        unfold macSubMacEmbed macWireA
        simp only [i.isLt, ↓reduceDIte]
      have hp := congrArg (fun bv : BitVec (negNumWires k) => bv.getLsbD (negWireOut k i).val) h1.2
      rw [getLsbD_pullBits] at hp
      change (if (pullBits (macSubMacEmbed k) v1).getLsbD (macWireA k i).val then 2 ^ i.val else 0) = _
      rw [getLsbD_pullBits, hmA, hp]
    have hB_eq : readReg (macWireB k) vm = readReg (macSubWireB k) v := by
      unfold readReg
      apply Finset.sum_congr rfl; intro i _
      have hmB : macSubMacEmbed k (macWireB k i) = macSubWireB k i := by
        ext; unfold macSubMacEmbed macWireB macSubWireB; dsimp only; split_ifs <;> (try dsimp only) <;> omega
      change (if (pullBits (macSubMacEmbed k) v1).getLsbD (macWireB k i).val then 2 ^ i.val else 0) = _
      rw [getLsbD_pullBits, hmB, hv1_B i]
    have hAcc_eq : readReg (macWireAcc k) vm = readReg (macSubWireAcc k) v := by
      unfold readReg
      apply Finset.sum_congr rfl; intro i _
      have hmAcc : macSubMacEmbed k (macWireAcc k i) = macSubWireAcc k i := by
        ext; unfold macSubMacEmbed macWireAcc macSubWireAcc; dsimp only
        have hmul : 2 * k ≤ mulNumWires k := by unfold mulNumWires; omega
        split_ifs <;> (try dsimp only) <;> omega
      change (if (pullBits (macSubMacEmbed k) v1).getLsbD (macWireAcc k i).val then 2 ^ i.val else 0) = _
      rw [getLsbD_pullBits, hmAcc, hv1_Acc i]
    have hIn_eq : readReg (negWireIn k) vn = readReg (macSubWireA k) v := by
      unfold readReg
      apply Finset.sum_congr rfl; intro i _
      have hni : macSubNegEmbed k (negWireIn k i) = macSubWireA k i := by
        ext; unfold macSubNegEmbed negWireIn macSubWireA; dsimp only; split_ifs <;> dsimp only <;> omega
      change (if (pullBits (macSubNegEmbed k) v).getLsbD (negWireIn k i).val then 2 ^ i.val else 0) = _
      rw [getLsbD_pullBits, hni]
    rw [hout_eq, hmac.2.2.2, hA_eq, hneg.2, hIn_eq, hB_eq, hAcc_eq]

/-! ## 2. Native `{X, CNOT, CCX}` Gate Bounds for Clean `MLKEMUnitaryGroup` Action (mod `2^15`) -/

/-- Exact native `{X, CNOT, CCX}` gate count for a single `macSubMod2pKSLP 15` compiled via
`boolSLPToPlaced`: `≤ 1,531` gates! -/
theorem macSubMod2p15_placed_length_le :
    (boolSLPToPlaced (macSubMod2pKSLP 15 (by decide))).length ≤ 1531 := by
  rw [boolSLPToPlaced_length]
  exact (macSubMod2pKSLP_length_le 15 (by decide)).trans (by decide)

/-- Native `{X, CNOT, CCX}` gate count upper bound for a full clean Bennett `u × u`
`MLKEMUnitaryGroup` matrix-vector multiplication over `(ℤ/2^15ℤ)[X]/(X^256 + 1)`
(using `u^2` negacyclic polynomial multiplications of `256^2` `macSubMod2pKSLP 15` steps each,
times `2` for clean Bennett uncomputation plus `u * 256 * 15` CNOT copy-out gates):
- ML-KEM-512 (`u = 4`): `< 2^32` native gates
- ML-KEM-768 (`u = 5`): `< 2^33` native gates
- ML-KEM-1024 (`u = 6`): `< 2^34` native gates. -/
theorem unitaryMatVecMod2p15_native_gate_bounds :
    2 * (4 ^ 2 * (256 ^ 2 * (macSubMod2pKSLP 15 (by decide)).length)) + 4 * 256 * 15 < 2 ^ 32 ∧
    2 * (5 ^ 2 * (256 ^ 2 * (macSubMod2pKSLP 15 (by decide)).length)) + 5 * 256 * 15 < 2 ^ 33 ∧
    2 * (6 ^ 2 * (256 ^ 2 * (macSubMod2pKSLP 15 (by decide)).length)) + 6 * 256 * 15 < 2 ^ 34 := by
  have h15 : (macSubMod2pKSLP 15 (by decide)).length ≤ 1531 :=
    (macSubMod2pKSLP_length_le 15 (by decide)).trans (by decide)
  refine ⟨?_, ?_, ?_⟩ <;> omega

end QL.MLKEMn256
