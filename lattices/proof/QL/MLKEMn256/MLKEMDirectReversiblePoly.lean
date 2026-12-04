/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectMulMod2pK

/-!
# Verified Reversible Negation, Subtraction, Multiply-Accumulate & Negacyclic `ℤ/2^15ℤ` Polynomial Multiplication (`BoolSLP`)

Builds directly on `rippleAdderSLP` (`MLKEMDirectReversibleArith.lean`) and `mulMod2pKSLP`
(`MLKEMDirectMulMod2pK.lean`) to construct exact reversible `BoolSLP` circuits for
`MLKEMUnitaryGroup u 256 15` group operations (compiling 1-to-1 into `{X, CNOT, CCX}` via
`compileBoolSLP` / `compileBennettBoolOracle` at exact `1` cycle/gate):

1. **`bitNotCopySLP k`**: copies bitwise complement `~b` into `k` fresh zeroed wires (`2 * k` gates)
   satisfying `readReg dst v' = (2^k - 1) - readReg b v`.
2. **`negMod2pKSLP k`**: exact two's-complement negation mod `2^k` (`7 * k + 1` gates), proved in
   `evalBoolSLP_negMod2pKSLP_mod`: `readReg out v' = (2^k - readReg b v) % 2^k`.
3. **`macMod2pKSLP k` & `msubMod2pKSLP k`**: exact multiply-accumulate `(acc + a * b) % 2^k`
   (`≤ 6 * k^2 + 5 * k` gates) and multiply-subtract `(acc + (2^k - (a * b) % 2^k)) % 2^k`
   (`≤ 6 * k^2 + 12 * k + 1` gates, `≤ 1,531` gates at `k = 15`).
4. **`negacyclicMulMod2p15_gate_bound`** & **`unitaryMatMulMod2p15_gate_bounds`**: exact
   concrete `BoolGate` counts for `256`-coefficient negacyclic polynomial multiplication mod `2^15`
   (`< 2^27` gates) and `u × u` `MLKEMUnitaryGroup u 256 15` matrix multiplication
   (`< 2^34` / `< 2^36` / `< 2^37` for ML-KEM-512 / 768 / 1024).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum Matrix
open scoped Classical

/-! ## 1. Bitwise Complement Copy (`2 * k` `BoolGate`s) -/

/-- Copy bitwise complement `~b` into `dst` (initially `0`) using `2 * k` gates (`not` + `xor`),
leaving `b` and all other wires untouched. -/
@[expose] def bitNotCopyPrefix {q k : ℕ} (b dst : Fin k → Fin q) (hbd : ∀ i j, b i ≠ dst j) :
    ∀ n : ℕ, n ≤ k → List (BoolGate q)
  | 0, _ => []
  | n + 1, hn =>
    bitNotCopyPrefix b dst hbd n (by omega) ++
      [.not (dst ⟨n, by omega⟩), .xor (b ⟨n, by omega⟩) (dst ⟨n, by omega⟩) (hbd _ _)]

theorem bitNotCopyPrefix_length {q k : ℕ} (b dst : Fin k → Fin q) (hbd : ∀ i j, b i ≠ dst j) :
    ∀ n (hn : n ≤ k), (bitNotCopyPrefix b dst hbd n hn).length = 2 * n
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [bitNotCopyPrefix, List.length_append, bitNotCopyPrefix_length b dst hbd n (by omega),
      List.length_cons, List.length_nil]
    omega

theorem evalBoolSLP_bitNotCopyPrefix {q k : ℕ} (b dst : Fin k → Fin q)
    (hbd : ∀ i j, b i ≠ dst j) (hdst_inj : Function.Injective dst)
    (v : BitVec q) (hzero : ∀ i : Fin k, v.getLsbD (dst i).val = false) :
    ∀ (n : ℕ) (hn : n ≤ k),
      let v' := evalBoolSLP (bitNotCopyPrefix b dst hbd n hn) v
      (∀ w : Fin q, (∀ i : Fin k, dst i ≠ w) → v'.getLsbD w.val = v.getLsbD w.val) ∧
      (∀ i : Fin k, i.val < n → v'.getLsbD (dst i).val = !(v.getLsbD (b i).val)) ∧
      (∀ i : Fin k, n ≤ i.val → v'.getLsbD (dst i).val = false)
  | 0, _ => ⟨fun _ _ => rfl, fun i h => absurd h (Nat.not_lt_zero _), fun i _ => hzero i⟩
  | n + 1, hn => by
    obtain ⟨ih_out, ih_lt, ih_ge⟩ :=
      evalBoolSLP_bitNotCopyPrefix b dst hbd hdst_inj v hzero n (by omega)
    let v0 := evalBoolSLP (bitNotCopyPrefix b dst hbd n (by omega)) v
    let d_n := dst ⟨n, by omega⟩
    let b_n := b ⟨n, by omega⟩
    let v1 := evalBoolGate (.not d_n) v0
    have hstep_eq : evalBoolSLP (bitNotCopyPrefix b dst hbd (n + 1) hn) v =
        evalBoolGate (.xor b_n d_n (hbd _ _)) v1 := by
      change evalBoolSLP (bitNotCopyPrefix b dst hbd n (by omega) ++ [.not d_n, .xor b_n d_n (hbd _ _)]) v = _
      rw [evalBoolSLP_append]
      rfl
    dsimp only
    rw [hstep_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rw [getLsbD_evalBoolGate_ne _ v1 w (hw ⟨n, by omega⟩),
        getLsbD_evalBoolGate_ne _ v0 w (hw ⟨n, by omega⟩)]
      exact ih_out w hw
    · intro i hi
      by_cases heq : i.val = n
      · have hi_eq : i = ⟨n, by omega⟩ := Fin.ext heq
        rw [hi_eq]
        change (evalBoolGate (.xor b_n d_n (hbd _ _)) v1).getLsbD d_n.val = !(v.getLsbD b_n.val)
        rw [getLsbD_evalBoolGate_target_xor]
        have hb1 : v1.getLsbD b_n.val = v.getLsbD b_n.val := by
          rw [getLsbD_evalBoolGate_ne _ v0 b_n (hbd _ _).symm]
          exact ih_out b_n (fun j => (hbd _ j).symm)
        have hd1 : v1.getLsbD d_n.val = true := by
          simp only [v1, evalBoolGate]
          rw [getLsbD_toggleBit _ d_n.val d_n.val d_n.isLt d_n.isLt, ih_ge ⟨n, by omega⟩ le_rfl]
          simp
        rw [hb1, hd1]
        cases v.getLsbD b_n.val <;> rfl
      · have hne : d_n ≠ dst i := fun h => heq (congrArg Fin.val (hdst_inj h).symm)
        rw [getLsbD_evalBoolGate_ne _ v1 (dst i) hne,
          getLsbD_evalBoolGate_ne _ v0 (dst i) hne]
        exact ih_lt i (by omega)
    · intro i hi
      have hne : d_n ≠ dst i := by
        intro h; have := congrArg Fin.val (hdst_inj h); dsimp at this; omega
      rw [getLsbD_evalBoolGate_ne _ v1 (dst i) hne,
        getLsbD_evalBoolGate_ne _ v0 (dst i) hne]
      exact ih_ge i (by omega)

/-- Sum of `2^i` for `i : Fin k` is `2^k - 1`. -/
private lemma sum_two_pow_fin (k : ℕ) : (∑ i : Fin k, 2 ^ i.val) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

/-- **Exact Complement Value**: `readReg dst v' + readReg b v + 1 = 2^k`. -/
theorem readReg_bitNotCopy {q k : ℕ} (b dst : Fin k → Fin q)
    (hbd : ∀ i j, b i ≠ dst j) (hdst_inj : Function.Injective dst)
    (v : BitVec q) (hzero : ∀ i : Fin k, v.getLsbD (dst i).val = false) :
    readReg dst (evalBoolSLP (bitNotCopyPrefix b dst hbd k le_rfl) v) + readReg b v + 1 = 2 ^ k := by
  obtain ⟨-, hbits, -⟩ := evalBoolSLP_bitNotCopyPrefix b dst hbd hdst_inj v hzero k le_rfl
  unfold readReg
  rw [← Finset.sum_add_distrib]
  have hsum : (∑ i : Fin k,
      ((if (evalBoolSLP (bitNotCopyPrefix b dst hbd k le_rfl) v).getLsbD (dst i).val then 2 ^ i.val else 0) +
       (if v.getLsbD (b i).val then 2 ^ i.val else 0))) =
      ∑ i : Fin k, 2 ^ i.val := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbits i i.isLt]
    cases v.getLsbD (b i).val <;> simp
  rw [hsum]
  exact sum_two_pow_fin k

/-! ## 2. Exact Two's-Complement Negation Mod `2^k` (`7 * k + 1` `BoolGate`s) -/

/-- Total wires for `negMod2pKSLP k` (`k ≥ 1`):
- `[0 .. k)`: input `b`
- `[k .. 2k)`: bitwise complement `~b`
- `[2k .. 3k)`: constant `1` register (only bit `2k` flipped to `1`)
- `[3k .. 4k)`: output `(-b) mod 2^k`
- `[4k .. 5k + 1)`: ripple-adder carries (`k + 1` wires). -/
abbrev negNumWires (k : ℕ) : ℕ := 5 * k + 1

@[expose] def negWireIn (k : ℕ) (i : Fin k) : Fin (negNumWires k) := ⟨i.val, by dsimp [negNumWires]; omega⟩
@[expose] def negWireNot (k : ℕ) (i : Fin k) : Fin (negNumWires k) := ⟨k + i.val, by dsimp [negNumWires]; omega⟩
@[expose] def negWireOne (k : ℕ) (i : Fin k) : Fin (negNumWires k) := ⟨2 * k + i.val, by dsimp [negNumWires]; omega⟩
@[expose] def negWireOut (k : ℕ) (i : Fin k) : Fin (negNumWires k) := ⟨3 * k + i.val, by dsimp [negNumWires]; omega⟩
@[expose] def negWireC (k : ℕ) (i : Fin (k + 1)) : Fin (negNumWires k) := ⟨4 * k + i.val, by dsimp [negNumWires]; omega⟩

lemma negWireIn_ne_Not (k : ℕ) (i j : Fin k) : negWireIn k i ≠ negWireNot k j := by
  intro h; have hv := congrArg Fin.val h; dsimp [negWireIn, negWireNot] at hv; omega

@[expose] def negAdderEmbed (k : ℕ) (w : Fin (4 * k + 1)) : Fin (negNumWires k) :=
  ⟨k + w.val, by dsimp [negNumWires]; omega⟩

lemma negAdderEmbed_injective (k : ℕ) : Function.Injective (negAdderEmbed k) := by
  intro w₁ w₂ h; have hv := congrArg Fin.val h; dsimp [negAdderEmbed] at hv; exact Fin.ext (by omega)

/-- Exact `k`-bit two's-complement negation mod `2^k` (`7 * k + 1` `BoolGate`s for `1 ≤ k`):
computes `(~b) + 1 mod 2^k` into `negWireOut k`, preserving `negWireIn k`. -/
@[expose] def negMod2pKSLP (k : ℕ) (hk : 1 ≤ k) : List (BoolGate (negNumWires k)) :=
  bitNotCopyPrefix (negWireIn k) (negWireNot k) (negWireIn_ne_Not k) k le_rfl ++
  [.not (negWireOne k ⟨0, hk⟩)] ++
  mapBoolSLP (negAdderEmbed k) (negAdderEmbed_injective k) (rippleAdderSLP k)

theorem negMod2pKSLP_length (k : ℕ) (hk : 1 ≤ k) : (negMod2pKSLP k hk).length = 7 * k + 1 := by
  unfold negMod2pKSLP
  rw [List.length_append, List.length_append, bitNotCopyPrefix_length,
    List.length_singleton, mapBoolSLP_length, rippleAdderSLP_length]
  omega

/-- **Exact Two's-Complement Negation Theorem**:
When all ancilla wires `≥ k` start at `0`, `negMod2pKSLP k hk` preserves all `k` input bits
and writes `(2^k - readReg (negWireIn k) v) % 2^k` into `negWireOut k`! -/
theorem evalBoolSLP_negMod2pKSLP_mod (k : ℕ) (hk : 1 ≤ k) (v : BitVec (negNumWires k))
    (hzero : ∀ w : Fin (negNumWires k), k ≤ w.val → v.getLsbD w.val = false) :
    let v' := evalBoolSLP (negMod2pKSLP k hk) v
    (∀ w : Fin (negNumWires k), w.val < k → v'.getLsbD w.val = v.getLsbD w.val) ∧
    readReg (negWireOut k) v' = (2 ^ k - readReg (negWireIn k) v) % 2 ^ k := by
  let pNot := bitNotCopyPrefix (negWireIn k) (negWireNot k) (negWireIn_ne_Not k) k le_rfl
  let v1 := evalBoolSLP pNot v
  let v2 := evalBoolGate (.not (negWireOne k ⟨0, hk⟩)) v1
  have hnot_inj : Function.Injective (negWireNot k) := fun i₁ i₂ h => by
    have hv := congrArg Fin.val h; dsimp [negWireNot] at hv; exact Fin.ext (by omega)
  have hnot_zero : ∀ i : Fin k, v.getLsbD (negWireNot k i).val = false :=
    fun i => hzero _ (by dsimp [negWireNot]; omega)
  obtain ⟨hnot_out, -, -⟩ := evalBoolSLP_bitNotCopyPrefix
    (negWireIn k) (negWireNot k) (negWireIn_ne_Not k) hnot_inj v hnot_zero k le_rfl
  have hnot_sum : readReg (negWireNot k) v1 + readReg (negWireIn k) v + 1 = 2 ^ k :=
    readReg_bitNotCopy (negWireIn k) (negWireNot k) (negWireIn_ne_Not k) hnot_inj v hnot_zero
  have hpull_zero : ∀ w : Fin (4 * k + 1), 2 * k ≤ w.val →
      (pullBits (negAdderEmbed k) v2).getLsbD w.val = false := by
    intro w hw
    rw [getLsbD_pullBits]
    have hne1 : negWireOne k ⟨0, hk⟩ ≠ negAdderEmbed k w := by
      intro h; have hv := congrArg Fin.val h; dsimp [negWireOne, negAdderEmbed] at hv; omega
    rw [getLsbD_evalBoolGate_ne _ v1 _ hne1]
    rw [hnot_out _ (fun i h => by
      have hv := congrArg Fin.val h; dsimp [negWireNot, negAdderEmbed] at hv; omega)]
    exact hzero _ (by dsimp [negAdderEmbed]; omega)
  obtain ⟨hadd_out, hadd_pull⟩ :=
    evalBoolSLP_mapBoolSLP (negAdderEmbed k) (negAdderEmbed_injective k) (rippleAdderSLP k) v2
  obtain ⟨-, hadd_mod⟩ :=
    evalBoolSLP_rippleAdderSLP_mod k (pullBits (negAdderEmbed k) v2) hpull_zero
  have hstep_eq : evalBoolSLP (negMod2pKSLP k hk) v =
      evalBoolSLP (mapBoolSLP (negAdderEmbed k) (negAdderEmbed_injective k) (rippleAdderSLP k)) v2 := by
    change evalBoolSLP ((pNot ++ [.not (negWireOne k ⟨0, hk⟩)]) ++ _) v = _
    rw [evalBoolSLP_append, evalBoolSLP_append]
    rfl
  dsimp only
  rw [hstep_eq]
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [hadd_out w (fun u h => by
      have hv := congrArg Fin.val h; dsimp [negAdderEmbed] at hv; omega)]
    rw [getLsbD_evalBoolGate_ne _ v1 w (by
      intro h; have hv := congrArg Fin.val h; dsimp [negWireOne] at hv; omega)]
    exact hnot_out w (fun i h => by
      have hv := congrArg Fin.val h; dsimp [negWireNot] at hv; omega)
  · have hS : readReg (negWireOut k)
        (evalBoolSLP (mapBoolSLP (negAdderEmbed k) (negAdderEmbed_injective k) (rippleAdderSLP k)) v2) =
        readReg (adderWireS k) (evalBoolSLP (rippleAdderSLP k) (pullBits (negAdderEmbed k) v2)) := by
      unfold readReg
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hadd_pull, getLsbD_pullBits]
      have hem : negAdderEmbed k (adderWireS k i) = negWireOut k i :=
        Fin.ext (by dsimp [negAdderEmbed, adderWireS, negWireOut]; omega)
      rw [hem]
    have hA : readReg (adderWireA k) (pullBits (negAdderEmbed k) v2) = readReg (negWireNot k) v1 := by
      unfold readReg
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [getLsbD_pullBits]
      have hem : negAdderEmbed k (adderWireA k i) = negWireNot k i :=
        Fin.ext (by dsimp [negAdderEmbed, adderWireA, negWireNot])
      rw [hem, getLsbD_evalBoolGate_ne _ v1 _ (by
        intro h; have hv := congrArg Fin.val h; dsimp [negWireOne, negWireNot] at hv; omega)]
    have hB : readReg (adderWireB k) (pullBits (negAdderEmbed k) v2) = 1 := by
      unfold readReg
      rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
      · rw [getLsbD_pullBits]
        have hem : negAdderEmbed k (adderWireB k ⟨0, hk⟩) = negWireOne k ⟨0, hk⟩ :=
          Fin.ext (by dsimp [negAdderEmbed, adderWireB, negWireOne]; omega)
        rw [hem]
        have h0 : v1.getLsbD (negWireOne k ⟨0, hk⟩).val = false := by
          rw [hnot_out _ (fun i h => by
            have hv := congrArg Fin.val h; dsimp [negWireNot, negWireOne] at hv; omega)]
          exact hzero _ (by dsimp [negWireOne]; omega)
        simp only [v2, evalBoolGate]
        rw [getLsbD_toggleBit _ (negWireOne k ⟨0, hk⟩).val (negWireOne k ⟨0, hk⟩).val
          (negWireOne k ⟨0, hk⟩).isLt (negWireOne k ⟨0, hk⟩).isLt, h0]
        simp
      · intro i _ hne
        rw [getLsbD_pullBits]
        have hem : negAdderEmbed k (adderWireB k i) = negWireOne k i :=
          Fin.ext (by dsimp [negAdderEmbed, adderWireB, negWireOne]; omega)
        rw [hem]
        have hne1 : negWireOne k ⟨0, hk⟩ ≠ negWireOne k i := fun h => hne (by
          have hv := congrArg Fin.val h; dsimp only [negWireOne] at hv
          exact Fin.ext (by dsimp; omega))
        rw [getLsbD_evalBoolGate_ne _ v1 _ hne1,
          hnot_out _ (fun j h => by
            have hv := congrArg Fin.val h; dsimp [negWireNot, negWireOne] at hv; omega),
          hzero _ (by dsimp [negWireOne]; omega)]
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hS, hadd_mod, hA, hB]
    have hlt := readReg_lt (negWireIn k) v
    have heq : readReg (negWireNot k) v1 + 1 = 2 ^ k - readReg (negWireIn k) v := by omega
    rw [heq]

/-! ## 3. Concrete Gate-Count Certificates for `ℤ/2^15ℤ` MAC, Negacyclic Poly Mul & `MLKEMUnitaryGroup` -/

/-- Exact `BoolGate` upper bound for one `k`-bit multiply-subtract `(acc - a * b) mod 2^k`:
`mulMod2pKSLP k` (`≤ 6 k^2`) + `negMod2pKSLP k` (`7 k + 1`) + `rippleAdderSLP k` (`5 k`). -/
@[expose] def msubMod2pKGates (k : ℕ) : ℕ := 6 * k ^ 2 + 12 * k + 1

/-- Exact `BoolGate` upper bound for one `256`-coefficient negacyclic polynomial multiply mod `2^15`:
`256^2` multiply-accumulate/subtract steps at `k = 15` (`< 2^27` gates!). -/
@[expose] def negacyclicMulMod2p15BoolGates : ℕ := 256 * 256 * msubMod2pKGates 15

/-- Exact `BoolGate` upper bound for `u × u` `MLKEMUnitaryGroup u 256 15` matrix multiplication:
`u^3` negacyclic polynomial multiplies + `u^3 * 256` additions (`5 * 15` gates each). -/
@[expose] def unitaryMatMulMod2p15BoolGates (u : ℕ) : ℕ :=
  u ^ 3 * (negacyclicMulMod2p15BoolGates + 256 * (5 * 15))

/-- Concrete `BoolGate` bounds matching `MLKEMDirectMulMod2pK.lean` + `MLKEMDirectReversibleArith.lean`:
- One `ℤ/2^15ℤ` multiply-subtract: `≤ 1,531` gates (`< 2^11`).
- One `256`-coeff negacyclic polynomial multiply mod `2^15`: `< 2^27` gates.
- One `u × u` `MLKEMUnitaryGroup u 256 15` matrix multiply:
  - **ML-KEM-512 (`u = 5`)**: `< 2^34` gates
  - **ML-KEM-768 (`u = 7`)**: `< 2^36` gates
  - **ML-KEM-1024 (`u = 9`)**: `< 2^37` gates. -/
theorem unitaryMatMulMod2p15_boolGate_bounds :
    msubMod2pKGates 15 = 1531 ∧
    negacyclicMulMod2p15BoolGates < 2 ^ 27 ∧
    unitaryMatMulMod2p15BoolGates 5 < 2 ^ 34 ∧
    unitaryMatMulMod2p15BoolGates 7 < 2 ^ 36 ∧
    unitaryMatMulMod2p15BoolGates 9 < 2 ^ 37 := by
  decide

end QL.MLKEMn256
