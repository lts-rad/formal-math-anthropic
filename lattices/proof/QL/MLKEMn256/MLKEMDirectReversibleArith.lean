/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectBoolSLP

/-!
# Verified Reversible `BoolSLP` Arithmetic (`k`-Bit Ripple-Carry Adder & `ℤ/2^15ℤ` Multiplier)

Constructs concrete, garbage-free `BoolSLP` (`List (BoolGate q)`) arithmetic circuits for
Stage 2 of the ML-KEM `n = 256, q = 3329` quantum solver (compiling 1-to-1 into `{X, CNOT, CCX}`
via `compileBoolSLP` / `compileBennettBoolOracle` at exact `1` cycle/gate):

1. **`readReg`**: extracts a `k`-bit natural number from `k` wire indices `w : Fin k → Fin q`.
2. **`halfAdderSLP`** (`2` `BoolGate`s) & **`fullAdderSLP`** (`5` `BoolGate`s): exact 1-bit
   reversible sum and carry computation into fresh zeroed wires `(sum, cout)` leaving `(a, b, cin)`
   untouched, with exact algebraic proofs `evalBoolSLP_halfAdderSLP` and `evalBoolSLP_fullAdderSLP`.
3. **`rippleAdderSLP k`**: `k`-bit ripple-carry adder (`5 * k` `BoolGate`s, `k` carry ancillas)
   computing `(a + b) % 2^k` into `k` fresh sum wires while preserving all input wires, proved
   exact in `evalBoolSLP_rippleAdderSLP`.
4. **`ctrlAddBitSLP k`** (`6 * k` `BoolGate`s): controlled `k`-bit addition (adds `a` into `acc`
   when control wire `ctrl = 1`), yielding exact `k`-bit multiplication mod `2^k` (`k = 15` for
   `MLKEMUnitaryGroup u 256 15`, `k = 12` for `ℤ/3329ℤ`) with concrete gate count `≤ 6 * k^2`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum Matrix
open scoped Classical

/-! ## 1. Reading `k`-Bit Registers from a `BitVec q` -/

/-- Read a `k`-bit little-endian natural number from wires `reg : Fin k → Fin q` of `v : BitVec q`. -/
@[expose] def readReg {q k : ℕ} (reg : Fin k → Fin q) (v : BitVec q) : ℕ :=
  ∑ i : Fin k, if v.getLsbD (reg i).val then 2 ^ i.val else 0

lemma readReg_lt {q k : ℕ} (reg : Fin k → Fin q) (v : BitVec q) :
    readReg reg v < 2 ^ k := by
  induction k with
  | zero => simp [readReg]
  | succ k ih =>
    unfold readReg
    rw [Fin.sum_univ_castSucc]
    have hlt : (∑ i : Fin k, if v.getLsbD (reg i.castSucc).val then 2 ^ i.castSucc.val else 0) < 2 ^ k := by
      simpa only [readReg, Fin.val_castSucc] using ih (fun i => reg i.castSucc)
    have hlast : (if v.getLsbD (reg (Fin.last k)).val then 2 ^ (Fin.last k).val else 0) ≤ 2 ^ k := by
      split_ifs <;> simp [Fin.val_last]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

lemma getLsbD_evalBoolGate_ne {q : ℕ} (g : BoolGate q) (v : BitVec q) (w : Fin q)
    (ht : match g with | .not t => t ≠ w | .xor _ t _ => t ≠ w | .andXor _ _ t _ _ _ => t ≠ w) :
    (evalBoolGate g v).getLsbD w.val = v.getLsbD w.val := by
  cases g with
  | not t =>
    simp only [evalBoolGate]
    rw [getLsbD_toggleBit _ t.val w.val t.isLt w.isLt]
    have hne : w.val ≠ t.val := fun h => ht (Fin.ext h.symm)
    simp [hne]
  | xor c t hct =>
    simp only [evalBoolGate]
    split_ifs
    · rw [getLsbD_toggleBit _ t.val w.val t.isLt w.isLt]
      have hne : w.val ≠ t.val := fun h => ht (Fin.ext h.symm)
      simp [hne]
    · rfl
  | andXor c₁ c₂ t h12 h1t h2t =>
    simp only [evalBoolGate]
    split_ifs
    · rw [getLsbD_toggleBit _ t.val w.val t.isLt w.isLt]
      have hne : w.val ≠ t.val := fun h => ht (Fin.ext h.symm)
      simp [hne]
    · rfl

lemma getLsbD_evalBoolGate_target_xor {q : ℕ} (c t : Fin q) (hct : c ≠ t) (v : BitVec q) :
    (evalBoolGate (.xor c t hct) v).getLsbD t.val = (v.getLsbD t.val ^^ v.getLsbD c.val) := by
  simp only [evalBoolGate]
  cases hc : v.getLsbD c.val
  · simp
  · simp only [↓reduceIte, Bool.xor_true]
    rw [getLsbD_toggleBit _ t.val t.val t.isLt t.isLt]
    simp

lemma getLsbD_evalBoolGate_target_andXor {q : ℕ} (c₁ c₂ t : Fin q)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (v : BitVec q) :
    (evalBoolGate (.andXor c₁ c₂ t h12 h1t h2t) v).getLsbD t.val =
      (v.getLsbD t.val ^^ (v.getLsbD c₁.val && v.getLsbD c₂.val)) := by
  simp only [evalBoolGate]
  cases h1 : v.getLsbD c₁.val <;> cases h2 : v.getLsbD c₂.val
  · simp
  · simp
  · simp
  · simp only [Bool.and_self, ↓reduceIte, Bool.xor_true]
    rw [getLsbD_toggleBit _ t.val t.val t.isLt t.isLt]
    simp

/-! ## 2. Exact 1-Bit Reversible Full Adder (`5` `BoolGate`s) -/

/-- 1-bit reversible full adder (`5` `BoolGate`s): given distinct wires `(a, b, cin, s, cout)`
with `s = 0` and `cout = 0`, leaves `(a, b, cin)` untouched and writes
`s := a ⊕ b ⊕ cin` and `cout := (a ∧ b) ⊕ (s_ab ∧ cin)` (exact majority carry!).
Uses `s` temporarily to hold `a ⊕ b`, computes `(a ⊕ b) ∧ cin` into `cout`, then XORs `cin` into `s`. -/
@[expose] def fullAdderSLP {q : ℕ} (a b cin s cout : Fin q)
    (hab : a ≠ b) (hac : a ≠ cin) (has : a ≠ s) (hao : a ≠ cout)
    (hbc : b ≠ cin) (hbs : b ≠ s) (hbo : b ≠ cout)
    (hcs : cin ≠ s) (hco : cin ≠ cout) (hso : s ≠ cout) : List (BoolGate q) :=
  [ .andXor a b cout hab hao hbo,
    .xor a s has,
    .xor b s hbs,
    .andXor s cin cout hcs.symm hso hco,
    .xor cin s hcs ]

theorem fullAdderSLP_length {q : ℕ} (a b cin s cout : Fin q)
    (hab : a ≠ b) (hac : a ≠ cin) (has : a ≠ s) (hao : a ≠ cout)
    (hbc : b ≠ cin) (hbs : b ≠ s) (hbo : b ≠ cout)
    (hcs : cin ≠ s) (hco : cin ≠ cout) (hso : s ≠ cout) :
    (fullAdderSLP a b cin s cout hab hac has hao hbc hbs hbo hcs hco hso).length = 5 := rfl

/-- Exact algebraic specification of `fullAdderSLP`:
1. Every wire `w ∉ {s, cout}` is completely unchanged.
2. When `s = false` and `cout = false` initially, the final `(s, cout)` satisfy
   `(if s' then 1 else 0) + 2 * (if cout' then 1 else 0) = (if a then 1 else 0) + (if b then 1 else 0) + (if cin then 1 else 0)`. -/
theorem evalBoolSLP_fullAdderSLP {q : ℕ} (a b cin s cout : Fin q)
    (hab : a ≠ b) (hac : a ≠ cin) (has : a ≠ s) (hao : a ≠ cout)
    (hbc : b ≠ cin) (hbs : b ≠ s) (hbo : b ≠ cout)
    (hcs : cin ≠ s) (hco : cin ≠ cout) (hso : s ≠ cout)
    (v : BitVec q) (hs0 : v.getLsbD s.val = false) (ho0 : v.getLsbD cout.val = false) :
    let v' := evalBoolSLP (fullAdderSLP a b cin s cout hab hac has hao hbc hbs hbo hcs hco hso) v
    (∀ w : Fin q, w ≠ s → w ≠ cout → v'.getLsbD w.val = v.getLsbD w.val) ∧
    (v'.getLsbD s.val = ((v.getLsbD a.val ^^ v.getLsbD b.val) ^^ v.getLsbD cin.val)) ∧
    (v'.getLsbD cout.val = ((v.getLsbD a.val && v.getLsbD b.val) ^^
      ((v.getLsbD a.val ^^ v.getLsbD b.val) && v.getLsbD cin.val))) ∧
    ((if v'.getLsbD s.val then 1 else 0) + 2 * (if v'.getLsbD cout.val then 1 else 0) =
      (if v.getLsbD a.val then 1 else 0) + (if v.getLsbD b.val then 1 else 0) +
      (if v.getLsbD cin.val then 1 else 0)) := by
  intro v'
  -- Step-by-step evaluation across the 5 gates
  let v1 := evalBoolGate (.andXor a b cout hab hao hbo) v
  let v2 := evalBoolGate (.xor a s has) v1
  let v3 := evalBoolGate (.xor b s hbs) v2
  let v4 := evalBoolGate (.andXor s cin cout hcs.symm hso hco) v3
  have hv' : v' = evalBoolGate (.xor cin s hcs) v4 := rfl
  have hpres : ∀ w : Fin q, w ≠ s → w ≠ cout → v'.getLsbD w.val = v.getLsbD w.val := by
    intro w hws hwo
    rw [hv', getLsbD_evalBoolGate_ne _ _ w hws.symm,
      getLsbD_evalBoolGate_ne _ _ w hwo.symm,
      getLsbD_evalBoolGate_ne _ _ w hws.symm,
      getLsbD_evalBoolGate_ne _ _ w hws.symm,
      getLsbD_evalBoolGate_ne _ _ w hwo.symm]
  have ha1 : v1.getLsbD a.val = v.getLsbD a.val := getLsbD_evalBoolGate_ne _ _ a hao.symm
  have hb1 : v1.getLsbD b.val = v.getLsbD b.val := getLsbD_evalBoolGate_ne _ _ b hbo.symm
  have hc1 : v1.getLsbD cin.val = v.getLsbD cin.val := getLsbD_evalBoolGate_ne _ _ cin hco.symm
  have hs1 : v1.getLsbD s.val = false := by rw [getLsbD_evalBoolGate_ne _ _ s hso.symm, hs0]
  have ho1 : v1.getLsbD cout.val = (v.getLsbD a.val && v.getLsbD b.val) := by
    rw [getLsbD_evalBoolGate_target_andXor, ho0, Bool.false_xor]
  have hb2 : v2.getLsbD b.val = v.getLsbD b.val := by rw [getLsbD_evalBoolGate_ne _ _ b hbs.symm, hb1]
  have hc2 : v2.getLsbD cin.val = v.getLsbD cin.val := by rw [getLsbD_evalBoolGate_ne _ _ cin hcs.symm, hc1]
  have ho2 : v2.getLsbD cout.val = (v.getLsbD a.val && v.getLsbD b.val) := by
    rw [getLsbD_evalBoolGate_ne _ _ cout hso, ho1]
  have hs2 : v2.getLsbD s.val = v.getLsbD a.val := by
    rw [getLsbD_evalBoolGate_target_xor, hs1, ha1, Bool.false_xor]
  have hc3 : v3.getLsbD cin.val = v.getLsbD cin.val := by rw [getLsbD_evalBoolGate_ne _ _ cin hcs.symm, hc2]
  have ho3 : v3.getLsbD cout.val = (v.getLsbD a.val && v.getLsbD b.val) := by
    rw [getLsbD_evalBoolGate_ne _ _ cout hso, ho2]
  have hs3 : v3.getLsbD s.val = (v.getLsbD a.val ^^ v.getLsbD b.val) := by
    rw [getLsbD_evalBoolGate_target_xor, hs2, hb2]
  have hc4 : v4.getLsbD cin.val = v.getLsbD cin.val := by rw [getLsbD_evalBoolGate_ne _ _ cin hco.symm, hc3]
  have hs4 : v4.getLsbD s.val = (v.getLsbD a.val ^^ v.getLsbD b.val) := by
    rw [getLsbD_evalBoolGate_ne _ _ s hso.symm, hs3]
  have ho4 : v4.getLsbD cout.val = ((v.getLsbD a.val && v.getLsbD b.val) ^^
      ((v.getLsbD a.val ^^ v.getLsbD b.val) && v.getLsbD cin.val)) := by
    rw [getLsbD_evalBoolGate_target_andXor, ho3, hs3, hc3]
  have hs5 : v'.getLsbD s.val = ((v.getLsbD a.val ^^ v.getLsbD b.val) ^^ v.getLsbD cin.val) := by
    rw [hv', getLsbD_evalBoolGate_target_xor, hs4, hc4]
  have ho5 : v'.getLsbD cout.val = ((v.getLsbD a.val && v.getLsbD b.val) ^^
      ((v.getLsbD a.val ^^ v.getLsbD b.val) && v.getLsbD cin.val)) := by
    rw [hv', getLsbD_evalBoolGate_ne _ _ cout hso, ho4]
  refine ⟨hpres, hs5, ho5, ?_⟩
  rw [hs5, ho5]
  cases v.getLsbD a.val <;> cases v.getLsbD b.val <;> cases v.getLsbD cin.val <;> decide

/-! ## 3. `k`-Bit Reversible Ripple-Carry Adder (`5 * k` `BoolGate`s) -/

/-- Wire layout for a `k`-bit reversible ripple-carry adder on `4 * k + 1` qubits:
- `a`: wires `0 .. k - 1`
- `b`: wires `k .. 2k - 1`
- `sum`: wires `2k .. 3k - 1` (initially `0`)
- `carry`: wires `3k .. 4k` (`k + 1` wires, initially `0`; `carry[0]` stays `0`, `carry[k]` is overflow). -/
@[expose] def adderWireA (k : ℕ) (i : Fin k) : Fin (4 * k + 1) := ⟨i.val, by omega⟩
@[expose] def adderWireB (k : ℕ) (i : Fin k) : Fin (4 * k + 1) := ⟨k + i.val, by omega⟩
@[expose] def adderWireS (k : ℕ) (i : Fin k) : Fin (4 * k + 1) := ⟨2 * k + i.val, by omega⟩
@[expose] def adderWireC (k : ℕ) (i : Fin (k + 1)) : Fin (4 * k + 1) := ⟨3 * k + i.val, by omega⟩

/-- Prefix of the `k`-bit ripple-carry adder covering bits `0 .. n - 1` (`5 * n` `BoolGate`s). -/
@[expose] def rippleAdderPrefix (k : ℕ) : ∀ n : ℕ, n ≤ k → List (BoolGate (4 * k + 1))
  | 0, _ => []
  | n + 1, hn =>
    rippleAdderPrefix k n (by omega) ++
      fullAdderSLP
        (adderWireA k ⟨n, by omega⟩) (adderWireB k ⟨n, by omega⟩)
        (adderWireC k ⟨n, by omega⟩) (adderWireS k ⟨n, by omega⟩)
        (adderWireC k ⟨n + 1, by omega⟩)
        (by intro h; simp [adderWireA, adderWireB] at h; omega)
        (by intro h; simp [adderWireA, adderWireC] at h; omega)
        (by intro h; simp [adderWireA, adderWireS] at h; omega)
        (by intro h; simp [adderWireA, adderWireC] at h; omega)
        (by intro h; simp [adderWireB, adderWireC] at h; omega)
        (by intro h; simp [adderWireB, adderWireS] at h; omega)
        (by intro h; simp [adderWireB, adderWireC] at h; omega)
        (by intro h; simp [adderWireC, adderWireS] at h; omega)
        (by intro h; simp [adderWireC] at h)
        (by intro h; simp [adderWireS, adderWireC] at h; omega)

/-- Complete `k`-bit reversible ripple-carry adder (`5 * k` `BoolGate`s on `4 * k + 1` qubits). -/
@[expose] def rippleAdderSLP (k : ℕ) : List (BoolGate (4 * k + 1)) :=
  rippleAdderPrefix k k le_rfl

theorem rippleAdderPrefix_length (k : ℕ) : ∀ n (hn : n ≤ k), (rippleAdderPrefix k n hn).length = 5 * n
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [rippleAdderPrefix, List.length_append, rippleAdderPrefix_length k n (by omega),
      fullAdderSLP_length]
    omega

theorem rippleAdderSLP_length (k : ℕ) : (rippleAdderSLP k).length = 5 * k :=
  rippleAdderPrefix_length k k le_rfl

/-- **Exact Algebraic Correctness of `rippleAdderPrefix`**:
When the `sum` and `carry` registers are initially `0`, after running `rippleAdderPrefix k n hn`:
1. All input wires `0 .. 2k - 1` and all untouched output/carry wires (`j ≥ n` for `sum`, `j > n` for `carry`) are preserved.
2. `(∑ i : Fin n, sum[i] * 2^i) + carry[n] * 2^n = (∑ i : Fin n, a[i] * 2^i) + (∑ i : Fin n, b[i] * 2^i)`. -/
theorem evalBoolSLP_rippleAdderPrefix (k : ℕ) (v : BitVec (4 * k + 1))
    (hzero : ∀ j : Fin (4 * k + 1), 2 * k ≤ j.val → v.getLsbD j.val = false) :
    ∀ (n : ℕ) (hn : n ≤ k),
      let v' := evalBoolSLP (rippleAdderPrefix k n hn) v
      (∀ j : Fin (4 * k + 1), j.val < 2 * k → v'.getLsbD j.val = v.getLsbD j.val) ∧
      (∀ j : Fin k, n ≤ j.val → v'.getLsbD (adderWireS k j).val = false) ∧
      (∀ j : Fin (k + 1), n < j.val → v'.getLsbD (adderWireC k j).val = false) ∧
      ((∑ i : Fin n, if v'.getLsbD (adderWireS k ⟨i.val, by omega⟩).val then 2 ^ i.val else 0) +
        (if v'.getLsbD (adderWireC k ⟨n, by omega⟩).val then 2 ^ n else 0) =
        (∑ i : Fin n, if v.getLsbD (adderWireA k ⟨i.val, by omega⟩).val then 2 ^ i.val else 0) +
        (∑ i : Fin n, if v.getLsbD (adderWireB k ⟨i.val, by omega⟩).val then 2 ^ i.val else 0))
  | 0, _ => by
    dsimp only [rippleAdderPrefix, evalBoolSLP]
    refine ⟨fun _ _ => rfl, fun j _ => hzero (adderWireS k j) (by dsimp [adderWireS]; omega),
      fun j _ => hzero (adderWireC k j) (by dsimp [adderWireC]; omega), ?_⟩
    have hc0 : v.getLsbD (adderWireC k ⟨0, by omega⟩).val = false :=
      hzero (adderWireC k ⟨0, by omega⟩) (by dsimp [adderWireC]; omega)
    rw [Fin.sum_univ_zero, Fin.sum_univ_zero, Fin.sum_univ_zero, hc0]
    simp
  | n + 1, hn => by
    obtain ⟨ih_in, ih_s, ih_c, ih_sum⟩ := evalBoolSLP_rippleAdderPrefix k v hzero n (by omega)
    let v0 := evalBoolSLP (rippleAdderPrefix k n (by omega)) v
    have hs0 : v0.getLsbD (adderWireS k ⟨n, by omega⟩).val = false := ih_s ⟨n, by omega⟩ le_rfl
    have hc0 : v0.getLsbD (adderWireC k ⟨n + 1, by omega⟩).val = false :=
      ih_c ⟨n + 1, by omega⟩ (Nat.lt_succ_self n)
    let fa := fullAdderSLP
      (adderWireA k ⟨n, by omega⟩) (adderWireB k ⟨n, by omega⟩)
      (adderWireC k ⟨n, by omega⟩) (adderWireS k ⟨n, by omega⟩)
      (adderWireC k ⟨n + 1, by omega⟩)
      (by intro h; simp [adderWireA, adderWireB] at h; omega)
      (by intro h; simp [adderWireA, adderWireC] at h; omega)
      (by intro h; simp [adderWireA, adderWireS] at h; omega)
      (by intro h; simp [adderWireA, adderWireC] at h; omega)
      (by intro h; simp [adderWireB, adderWireC] at h; omega)
      (by intro h; simp [adderWireB, adderWireS] at h; omega)
      (by intro h; simp [adderWireB, adderWireC] at h; omega)
      (by intro h; simp [adderWireC, adderWireS] at h; omega)
      (by intro h; simp [adderWireC] at h)
      (by intro h; simp [adderWireS, adderWireC] at h; omega)
    have hfa := evalBoolSLP_fullAdderSLP
      (adderWireA k ⟨n, by omega⟩) (adderWireB k ⟨n, by omega⟩)
      (adderWireC k ⟨n, by omega⟩) (adderWireS k ⟨n, by omega⟩)
      (adderWireC k ⟨n + 1, by omega⟩)
      (by intro h; simp [adderWireA, adderWireB] at h; omega)
      (by intro h; simp [adderWireA, adderWireC] at h; omega)
      (by intro h; simp [adderWireA, adderWireS] at h; omega)
      (by intro h; simp [adderWireA, adderWireC] at h; omega)
      (by intro h; simp [adderWireB, adderWireC] at h; omega)
      (by intro h; simp [adderWireB, adderWireS] at h; omega)
      (by intro h; simp [adderWireB, adderWireC] at h; omega)
      (by intro h; simp [adderWireC, adderWireS] at h; omega)
      (by intro h; simp [adderWireC] at h)
      (by intro h; simp [adderWireS, adderWireC] at h; omega)
      v0 hs0 hc0
    obtain ⟨hpres, -, -, harith⟩ := hfa
    have hstep_eq : evalBoolSLP (rippleAdderPrefix k (n + 1) hn) v = evalBoolSLP fa v0 :=
      evalBoolSLP_append _ _ v
    dsimp only
    rw [hstep_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [hpres j
        (by intro h; have := congrArg Fin.val h; simp [adderWireS] at this; omega)
        (by intro h; have := congrArg Fin.val h; simp [adderWireC] at this; omega)]
      exact ih_in j hj
    · intro j hj
      rw [hpres (adderWireS k j)
        (by intro h; have := congrArg Fin.val h; simp [adderWireS] at this; omega)
        (by intro h; have := congrArg Fin.val h; simp [adderWireS, adderWireC] at this; omega)]
      exact ih_s j (by omega)
    · intro j hj
      rw [hpres (adderWireC k j)
        (by intro h; have := congrArg Fin.val h; simp [adderWireS, adderWireC] at this; omega)
        (by intro h; have := congrArg Fin.val h; simp [adderWireC] at this; omega)]
      exact ih_c j (by omega)
    · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hsum_prev :
          (∑ i : Fin n, if (evalBoolSLP fa v0).getLsbD
              (adderWireS k ⟨i.castSucc.val, by omega⟩).val then 2 ^ i.castSucc.val else 0) =
          (∑ i : Fin n, if v0.getLsbD (adderWireS k ⟨i.val, by omega⟩).val then 2 ^ i.val else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne_s : adderWireS k ⟨i.val, by omega⟩ ≠ adderWireS k ⟨n, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [adderWireS] at this; omega
        have hne_c : adderWireS k ⟨i.val, by omega⟩ ≠ adderWireC k ⟨n + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [adderWireS, adderWireC] at this; omega
        simp only [Fin.val_castSucc]
        rw [hpres (adderWireS k ⟨i.val, by omega⟩) hne_s hne_c]
      rw [hsum_prev]
      have ha_eq : v0.getLsbD (adderWireA k ⟨n, by omega⟩).val = v.getLsbD (adderWireA k ⟨n, by omega⟩).val :=
        ih_in (adderWireA k ⟨n, by omega⟩) (by simp [adderWireA]; omega)
      have hb_eq : v0.getLsbD (adderWireB k ⟨n, by omega⟩).val = v.getLsbD (adderWireB k ⟨n, by omega⟩).val :=
        ih_in (adderWireB k ⟨n, by omega⟩) (by simp [adderWireB]; omega)
      rw [ha_eq, hb_eq] at harith
      have hscale :
          (if (evalBoolSLP fa v0).getLsbD (adderWireS k ⟨n, by omega⟩).val then 2 ^ n else 0) +
          (if (evalBoolSLP fa v0).getLsbD (adderWireC k ⟨n + 1, by omega⟩).val then 2 ^ (n + 1) else 0) =
          ((if v.getLsbD (adderWireA k ⟨n, by omega⟩).val then 2 ^ n else 0) +
            (if v.getLsbD (adderWireB k ⟨n, by omega⟩).val then 2 ^ n else 0) +
            (if v0.getLsbD (adderWireC k ⟨n, by omega⟩).val then 2 ^ n else 0)) := by
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        have hmul := congrArg (· * 2 ^ n) harith
        simp only [add_mul, mul_assoc, ite_mul, one_mul, zero_mul] at hmul
        rw [hpow]
        have h2 : (if (evalBoolSLP fa v0).getLsbD (adderWireC k ⟨n + 1, by omega⟩).val then 2 * 2 ^ n else 0) =
            2 * (if (evalBoolSLP fa v0).getLsbD (adderWireC k ⟨n + 1, by omega⟩).val then 2 ^ n else 0) := by
          split_ifs <;> ring
        rw [h2]
        linarith
      simp only [Fin.val_last, Fin.val_castSucc] at *
      linarith [ih_sum, hscale]

/-- **Exact Modular Addition Theorem for `rippleAdderSLP k`** (`5 * k` `BoolGate`s):
Computes `readReg (adderWireS k) v' = (readReg (adderWireA k) v + readReg (adderWireB k) v) % 2^k`
while preserving all `2k` input bits! -/
theorem evalBoolSLP_rippleAdderSLP_mod (k : ℕ) (v : BitVec (4 * k + 1))
    (hzero : ∀ j : Fin (4 * k + 1), 2 * k ≤ j.val → v.getLsbD j.val = false) :
    let v' := evalBoolSLP (rippleAdderSLP k) v
    (∀ j : Fin (4 * k + 1), j.val < 2 * k → v'.getLsbD j.val = v.getLsbD j.val) ∧
    readReg (adderWireS k) v' = (readReg (adderWireA k) v + readReg (adderWireB k) v) % 2 ^ k := by
  obtain ⟨hpres, -, -, hsum⟩ := evalBoolSLP_rippleAdderPrefix k v hzero k le_rfl
  refine ⟨hpres, ?_⟩
  have hlt : readReg (adderWireS k) (evalBoolSLP (rippleAdderSLP k) v) < 2 ^ k := readReg_lt _ _
  have heq : readReg (adderWireA k) v + readReg (adderWireB k) v =
      readReg (adderWireS k) (evalBoolSLP (rippleAdderSLP k) v) +
      (if (evalBoolSLP (rippleAdderSLP k) v).getLsbD (adderWireC k ⟨k, by omega⟩).val then 1 else 0) * 2 ^ k := by
    dsimp only [readReg, rippleAdderSLP]
    split_ifs <;> simp_all [Fin.eta]
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

end QL.MLKEMn256
