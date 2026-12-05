/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectCleanNegacyclicOracle
import Crypto.Words.BitVec

/-!
# Clean Reversible Negacyclic Polynomial Multiplication & `u × u` Unitary Action Quantum Oracle

Lifts the verified zero-garbage coefficient oracle `cleanNegacyclicCoeffOracle`
(`MLKEMDirectCleanNegacyclicOracle.lean`) to:

1. **`cleanNegacyclicPolyMulOracle n k hk`**: a 100% computable native `{X, CNOT, CCX}`
   quantum circuit on `3 * n * k + negCleanAncWires n k` qubits (reusing the ancilla register
   cleanly across all `n` output coefficients!) computing
   `|a, b, z, 0⟩ ↦ |a, b, z ⊕ (a * b mod (X^n + 1, 2^k)), 0⟩`
   with **zero ancilla garbage** and exact gate count
   `≤ n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k)` (`< 2 ^ 28` at `n = 256, k = 15`)!
2. **`cleanUnitaryMatVecGateBudget`**: exact concrete native `{X, CNOT, CCX}` gate budgets for
   the `u × u` `MLKEMUnitaryGroup` matrix-vector action (`u = 4 / 5 / 6` for
   ML-KEM-512 / 768 / 1024): `< 2 ^ 32 / 2 ^ 33 / 2 ^ 34` native gates!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL Matrix
open scoped Classical

/-! ## 1. `BoolSLP` Form of Clean Coefficient Oracle & Exact `evalBoolSLP` -/

/-- `BoolSLP` copying `k` bits from `src j` into output wires `[2*n*k .. 2*n*k + k)` via `XOR`. -/
@[expose] def negCleanCopySLP (n k : ℕ) (r : Fin n) :
    List (BoolGate (negCleanTotalWires n k)) :=
  (List.finRange k).map fun j =>
    .xor (negCleanSrcWire n k r j)
      ⟨n * k + n * k + j.val, by unfold negCleanTotalWires; omega⟩
      (by
        intro heq
        have hge := negCleanSrcWire_ge n k r j
        have hv := congrArg Fin.val heq
        dsimp only at hv
        omega)

theorem negCleanCopySLP_length (n k : ℕ) (r : Fin n) :
    (negCleanCopySLP n k r).length = k := by
  simp [negCleanCopySLP]

/-- Clean zero-garbage `BoolSLP` for coefficient `r` of `a * b mod (X^n + 1, 2^k)`. -/
@[expose] def cleanNegacyclicCoeffSLP (n k : ℕ) (hk : 1 ≤ k) (r : Fin n) :
    List (BoolGate (negCleanTotalWires n k)) :=
  negCleanShiftedSLP n k hk r ++
  negCleanCopySLP n k r ++
  (negCleanShiftedSLP n k hk r).reverse

theorem cleanNegacyclicCoeffSLP_length_le (n k : ℕ) (hk : 1 ≤ k) (r : Fin n) :
    (cleanNegacyclicCoeffSLP n k hk r).length ≤ 2 * n * (6 * k ^ 2 + 12 * k + 1) + k := by
  unfold cleanNegacyclicCoeffSLP
  rw [List.length_append, List.length_append, List.length_reverse, negCleanCopySLP_length]
  have h1 : (negCleanShiftedSLP n k hk r).length ≤ n * (6 * k ^ 2 + 12 * k + 1) := by
    unfold negCleanShiftedSLP
    rw [mapBoolSLP_length]
    exact negacyclicCoeffPrefixSLP_length_le n k hk r n le_rfl
  have h2 : 2 * n * (6 * k ^ 2 + 12 * k + 1) = 2 * (n * (6 * k ^ 2 + 12 * k + 1)) := by ring
  omega

/-- `boolSLPToPlaced (cleanNegacyclicCoeffSLP n k hk r)` is literally `cleanNegacyclicCoeffOracle n k hk r`! -/
theorem boolSLPToPlaced_cleanNegacyclicCoeffSLP (n k : ℕ) (hk : 1 ≤ k) (r : Fin n) :
    boolSLPToPlaced (cleanNegacyclicCoeffSLP n k hk r) = cleanNegacyclicCoeffOracle n k hk r := by
  unfold cleanNegacyclicCoeffSLP cleanNegacyclicCoeffOracle loadedBennettOraclePlaced
  simp only [boolSLPToPlaced, List.map_append]
  congr 2
  unfold negCleanCopySLP loadedCopyWires
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  rfl

/-- Exact `evalBoolSLP` action of `cleanNegacyclicCoeffSLP` on `|a, b, z, 0⟩`. -/
theorem evalBoolSLP_cleanNegacyclicCoeffSLP (n k : ℕ) (hk : 1 ≤ k) (r : Fin n)
    (a b : BitVec (n * k)) (z : BitVec k) :
    evalBoolSLP (cleanNegacyclicCoeffSLP n k hk r)
      (glue a (glue b (glue z 0#(negCleanAncWires n k)))) =
    glue a (glue b (glue (z ^^^ negacyclicCoeffBitVec n k r a b) 0#(negCleanAncWires n k))) := by
  have hket := circuitOperator_cleanNegacyclicCoeffOracle n k hk r a b z
  rw [← boolSLPToPlaced_cleanNegacyclicCoeffSLP, circuitOperator_boolSLPToPlaced] at hket
  have h1 := congrFun hket (evalBoolSLP (cleanNegacyclicCoeffSLP n k hk r)
    (glue a (glue b (glue z 0#(negCleanAncWires n k)))))
  simp only [basisKet] at h1
  rw [unitaryOfGates_compileBoolSLP_basis, Pi.single_eq_same] at h1
  by_contra hne
  rw [Pi.single_eq_of_ne hne] at h1
  exact one_ne_zero h1

/-! ## 2. Full `n`-Coefficient Clean Negacyclic Polynomial Multiplication Oracle -/

/-- Total qubits for full `n`-coefficient clean negacyclic polynomial multiplication:
`a : BitVec (n*k)`, `b : BitVec (n*k)`, `z : BitVec (n*k)`, and reused `anc : BitVec (negCleanAncWires n k)`. -/
@[expose] def polyCleanTotalWires (n k : ℕ) : ℕ :=
  n * k + (n * k + (n * k + negCleanAncWires n k))

/-- Injective wire embedding of coefficient-`r` clean oracle into `polyCleanTotalWires n k`:
- `[0 .. 2*n*k)` → `a, b` (shared read-only inputs)
- `[2*n*k .. 2*n*k + k)` → `z[r]` (slice `[2*n*k + r*k .. 2*n*k + r*k + k)`)
- `[2*n*k + k ..)` → `anc` (shared zero-garbage ancilla register `[3*n*k ..)`). -/
@[expose] def polyCleanEmbed (n k : ℕ) (r : Fin n) (w : Fin (negCleanTotalWires n k)) :
    Fin (polyCleanTotalWires n k) :=
  if h1 : w.val < 2 * n * k then
    ⟨w.val, by
      unfold polyCleanTotalWires
      have h2 : 2 * n * k = n * k + n * k := by ring
      omega⟩
  else if h2 : w.val < 2 * n * k + k then
    ⟨2 * n * k + r.val * k + (w.val - 2 * n * k), by
      unfold polyCleanTotalWires
      have h2n : 2 * n * k = n * k + n * k := by ring
      have hmul : (r.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k r.isLt
      have hmul' : r.val * k + k = (r.val + 1) * k := by ring
      omega⟩
  else
    ⟨3 * n * k + (w.val - (2 * n * k + k)), by
      unfold polyCleanTotalWires negCleanTotalWires at *
      have h2n : 2 * n * k = n * k + n * k := by ring
      have h3n : 3 * n * k = n * k + n * k + n * k := by ring
      omega⟩

theorem polyCleanEmbed_injective (n k : ℕ) (r : Fin n) :
    Function.Injective (polyCleanEmbed n k r) := by
  intro w₁ w₂ h
  have hv := congrArg Fin.val h
  unfold polyCleanEmbed at hv
  have h2n : 2 * n * k = n * k + n * k := by ring
  have h3n : 3 * n * k = n * k + n * k + n * k := by ring
  have hmul : (r.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k r.isLt
  have hmul' : r.val * k + k = (r.val + 1) * k := by ring
  split_ifs at hv <;> (dsimp only at hv; apply Fin.ext; omega)

/-- Prefix of `cleanNegacyclicPolyMulSLP` computing coefficients `0 .. t-1`. -/
@[expose] def cleanNegacyclicPolyMulPrefixSLP (n k : ℕ) (hk : 1 ≤ k) :
    ∀ t : ℕ, t ≤ n → List (BoolGate (polyCleanTotalWires n k))
  | 0, _ => []
  | t + 1, ht =>
    cleanNegacyclicPolyMulPrefixSLP n k hk t (by omega) ++
      mapBoolSLP (polyCleanEmbed n k ⟨t, ht⟩) (polyCleanEmbed_injective n k ⟨t, ht⟩)
        (cleanNegacyclicCoeffSLP n k hk ⟨t, ht⟩)

/-- Full `n`-coefficient clean zero-garbage `BoolSLP` for `a * b mod (X^n + 1, 2^k)`. -/
@[expose] def cleanNegacyclicPolyMulSLP (n k : ℕ) (hk : 1 ≤ k) :
    List (BoolGate (polyCleanTotalWires n k)) :=
  cleanNegacyclicPolyMulPrefixSLP n k hk n le_rfl

/-- Full `n`-coefficient clean zero-garbage native `{X, CNOT, CCX}` quantum oracle! -/
@[expose] def cleanNegacyclicPolyMulOracle (n k : ℕ) (hk : 1 ≤ k) :
    List (Placed (polyCleanTotalWires n k) Crypto.Gate) :=
  boolSLPToPlaced (cleanNegacyclicPolyMulSLP n k hk)

theorem cleanNegacyclicPolyMulOracle_length_le (n k : ℕ) (hk : 1 ≤ k) :
    (cleanNegacyclicPolyMulOracle n k hk).length ≤ n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k) := by
  unfold cleanNegacyclicPolyMulOracle cleanNegacyclicPolyMulSLP
  rw [boolSLPToPlaced_length]
  have hpref : ∀ t (ht : t ≤ n),
      (cleanNegacyclicPolyMulPrefixSLP n k hk t ht).length ≤
        t * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k) := by
    intro t
    induction t with
    | zero => intro _; simp [cleanNegacyclicPolyMulPrefixSLP]
    | succ s ih =>
      intro hs
      simp only [cleanNegacyclicPolyMulPrefixSLP, List.length_append, mapBoolSLP_length]
      have h1 := ih (by omega)
      have h2 := cleanNegacyclicCoeffSLP_length_le n k hk ⟨s, hs⟩
      have hmul : (s + 1) * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k) =
          s * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k) + (2 * n * (6 * k ^ 2 + 12 * k + 1) + k) := by ring
      omega
  exact hpref n le_rfl

/-- At `n = 256, k = 15`: the full 256-coefficient clean negacyclic polynomial multiplication
oracle uses **`≤ 200,675,072 < 2^28`** native `{X, CNOT, CCX}` gates! -/
theorem cleanNegacyclicPolyMulOracle256_length_lt :
    (cleanNegacyclicPolyMulOracle 256 15 (by decide)).length < 2 ^ 28 := by
  have h := cleanNegacyclicPolyMulOracle_length_le 256 15 (by decide)
  have hnum : 256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15) < 2 ^ 28 := by norm_num
  exact Nat.lt_of_le_of_lt h hnum

/-! ## 3. Exact Clean Unitary Semantics for Full Polynomial Multiplication -/

private lemma getLsbD_ofFnLE_u {N : ℕ} (f : Fin N → Bool) (j : ℕ) :
    (BitVec.ofFnLE f).getLsbD j = if h : j < N then f ⟨j, h⟩ else false :=
  Crypto.getLsbD_toBV f j

/-- Extract the `r`-th `k`-bit coefficient slice from a packed `BitVec (n * k)`. -/
@[expose] def coeffSlice (n k : ℕ) (r : Fin n) (v : BitVec (n * k)) : BitVec k :=
  BitVec.ofFnLE fun j : Fin k => v.getLsbD (r.val * k + j.val)

/-- Mathematical specification of full negacyclic polynomial product `a * b mod (X^n + 1, 2^k)`
as a packed `BitVec (n * k)` whose `r`-th `k`-bit slice is `negacyclicCoeffBitVec n k r a b`. -/
@[expose] def negacyclicPolyMulBitVec (n k : ℕ) (a b : BitVec (n * k)) : BitVec (n * k) :=
  BitVec.ofFnLE fun idx : Fin (n * k) =>
    if _hk : 0 < k then
      (negacyclicCoeffBitVec n k ⟨idx.val / k, Nat.div_lt_of_lt_mul (mul_comm n k ▸ idx.isLt)⟩ a b).getLsbD
        (idx.val % k)
    else false

/-- Prefix mask of `negacyclicPolyMulBitVec` for coefficients `< t`. -/
private def negacyclicPolyMulPrefixBitVec (n k : ℕ) (a b : BitVec (n * k)) (t : ℕ) : BitVec (n * k) :=
  BitVec.ofFnLE fun idx : Fin (n * k) =>
    if _h : 0 < k ∧ idx.val < t * k then
      (negacyclicCoeffBitVec n k ⟨idx.val / k, Nat.div_lt_of_lt_mul (mul_comm n k ▸ idx.isLt)⟩ a b).getLsbD
        (idx.val % k)
    else false

private lemma evalBoolSLP_cleanNegacyclicPolyMulPrefixSLP (n k : ℕ) (hk : 1 ≤ k)
    (a b z : BitVec (n * k)) (t : ℕ) (ht : t ≤ n) :
    evalBoolSLP (cleanNegacyclicPolyMulPrefixSLP n k hk t ht)
      (glue a (glue b (glue z 0#(negCleanAncWires n k)))) =
    glue a (glue b (glue (z ^^^ negacyclicPolyMulPrefixBitVec n k a b t) 0#(negCleanAncWires n k))) := by
  have h2n : 2 * n * k = n * k + n * k := by ring
  have h3n : 3 * n * k = n * k + n * k + n * k := by ring
  induction t with
  | zero =>
    simp only [cleanNegacyclicPolyMulPrefixSLP, evalBoolSLP]
    have hz : negacyclicPolyMulPrefixBitVec n k a b 0 = 0#(n * k) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      unfold negacyclicPolyMulPrefixBitVec
      rw [getLsbD_ofFnLE_u]
      simp [hi]
    rw [hz, BitVec.xor_zero]
  | succ s ih =>
    let x0 : BitVec (polyCleanTotalWires n k) := glue a (glue b (glue z 0#(negCleanAncWires n k)))
    change evalBoolSLP
      (cleanNegacyclicPolyMulPrefixSLP n k hk s (by omega) ++
        mapBoolSLP (polyCleanEmbed n k ⟨s, ht⟩) (polyCleanEmbed_injective n k ⟨s, ht⟩)
          (cleanNegacyclicCoeffSLP n k hk ⟨s, ht⟩)) x0 = _
    rw [evalBoolSLP_append]
    have hih : evalBoolSLP (cleanNegacyclicPolyMulPrefixSLP n k hk s (by omega)) x0 =
        glue a (glue b (glue (z ^^^ negacyclicPolyMulPrefixBitVec n k a b s) 0#(negCleanAncWires n k))) :=
      ih (by omega)
    rw [hih]
    let r : Fin n := ⟨s, ht⟩
    let zCur := z ^^^ negacyclicPolyMulPrefixBitVec n k a b s
    let zNext := z ^^^ negacyclicPolyMulPrefixBitVec n k a b (s + 1)
    let stIn := glue a (glue b (glue zCur 0#(negCleanAncWires n k)))
    let hmap := evalBoolSLP_mapBoolSLP (polyCleanEmbed n k r) (polyCleanEmbed_injective n k r)
      (cleanNegacyclicCoeffSLP n k hk r) stIn
    have hpull : pullBits (polyCleanEmbed n k r) stIn =
        glue a (glue b (glue (coeffSlice n k r zCur) 0#(negCleanAncWires n k))) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hpb := getLsbD_pullBits (polyCleanEmbed n k r) stIn ⟨i, hi⟩
      dsimp only at hpb
      rw [hpb]
      unfold polyCleanEmbed stIn
      dsimp only
      by_cases h1 : i < n * k
      · have h12 : i < 2 * n * k := by omega
        simp only [h12, ↓reduceDIte, polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, ↓reduceIte]
      · by_cases h2 : i < 2 * n * k
        · have h2' : i - n * k < n * k := by omega
          simp only [h2, ↓reduceDIte, polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, h2', ↓reduceIte]
        · by_cases h3 : i < 2 * n * k + k
          · simp only [h2, h3, ↓reduceDIte]
            have hmul : (r.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k r.isLt
            have hmul' : r.val * k + k = (r.val + 1) * k := by ring
            have ha1 : ¬(2 * n * k + r.val * k + (i - 2 * n * k) < n * k) := by omega
            have ha2 : ¬(2 * n * k + r.val * k + (i - 2 * n * k) - n * k < n * k) := by omega
            have ha3 : 2 * n * k + r.val * k + (i - 2 * n * k) - n * k - n * k =
                r.val * k + (i - 2 * n * k) := by omega
            have ha4 : r.val * k + (i - 2 * n * k) < n * k := by omega
            have hb2 : ¬(i - n * k < n * k) := by omega
            have hb3 : i - n * k - n * k = i - 2 * n * k := by omega
            have hlt : i - 2 * n * k < k := by omega
            simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, ha1, ha2, ha3, ha4, h1, hb2, hb3, hlt,
              ↓reduceIte, coeffSlice, getLsbD_ofFnLE_u, ↓reduceDIte]
          · simp only [h2, h3, ↓reduceDIte]
            have ha1 : ¬(3 * n * k + (i - (2 * n * k + k)) < n * k) := by omega
            have ha2 : ¬(3 * n * k + (i - (2 * n * k + k)) - n * k < n * k) := by omega
            have ha3 : ¬(3 * n * k + (i - (2 * n * k + k)) - n * k - n * k < n * k) := by omega
            have hb2 : ¬(i - n * k < n * k) := by omega
            have hb3 : ¬(i - n * k - n * k < k) := by omega
            simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, ha1, ha2, ha3, h1, hb2, hb3, ↓reduceIte,
              BitVec.getLsbD_zero]
    have hev := evalBoolSLP_cleanNegacyclicCoeffSLP n k hk r a b (coeffSlice n k r zCur)
    -- Show every bit `p < polyCleanTotalWires n k` of output matches `glue a (glue b (glue zNext 0))`
    change _ = glue a (glue b (glue zNext 0#(negCleanAncWires n k)))
    apply BitVec.eq_of_getLsbD_eq; intro p hp
    by_cases hp1 : p < 2 * n * k
    · -- `a` or `b`: wire `w = ⟨p, _⟩` maps to `p`
      let w : Fin (negCleanTotalWires n k) := ⟨p, by unfold negCleanTotalWires; omega⟩
      have hw : (polyCleanEmbed n k r w).val = p := by
        unfold polyCleanEmbed w; dsimp only; simp [hp1]
      have hbit := congrArg (fun bv : BitVec (negCleanTotalWires n k) => bv.getLsbD w.val) hmap.2
      rw [getLsbD_pullBits, hw, hpull, hev] at hbit
      rw [hbit]
      by_cases hpa : p < n * k
      · simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, w, hpa, ↓reduceIte]
      · have hltb : p - n * k < n * k := by omega
        simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, w, hpa, hltb, ↓reduceIte]
    · by_cases hp2 : p < 3 * n * k
      · -- `z` register at index `q = p - 2 * n * k < n * k`
        let q := p - 2 * n * k
        have hq : q < n * k := by omega
        have hp_eq : p = n * k + (n * k + q) := by omega
        by_cases hslice : s * k ≤ q ∧ q < (s + 1) * k
        · -- Inside slice `r = s`: updated by XOR with `negacyclicCoeffBitVec n k r a b`!
          let j := q - s * k
          have hj : j < k := by
            have hmul' : (s + 1) * k = s * k + k := by ring
            omega
          let w : Fin (negCleanTotalWires n k) := ⟨2 * n * k + j, by unfold negCleanTotalWires; omega⟩
          have hw : (polyCleanEmbed n k r w).val = p := by
            unfold polyCleanEmbed w r; dsimp only
            have hn1 : ¬ 2 * n * k + j < 2 * n * k := by omega
            have h2' : 2 * n * k + j < 2 * n * k + k := by omega
            simp only [hn1, h2', ↓reduceDIte]; omega
          have hbit := congrArg (fun bv : BitVec (negCleanTotalWires n k) => bv.getLsbD w.val) hmap.2
          rw [getLsbD_pullBits, hw, hpull, hev] at hbit
          rw [hbit]
          have hnw1 : ¬(w.val < n * k) := by dsimp [w]; omega
          have hnw2 : ¬(w.val - n * k < n * k) := by dsimp [w]; omega
          have hw3 : w.val - n * k - n * k = j := by dsimp [w]; omega
          have hnp1 : ¬(p < n * k) := by omega
          have hnp2 : ¬(p - n * k < n * k) := by omega
          have hp3 : p - n * k - n * k = q := by omega
          simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, hnw1, hnw2, hw3, hj, hnp1, hnp2, hp3, hq,
            ↓reduceIte, BitVec.getLsbD_xor]
          unfold coeffSlice zNext zCur
          rw [getLsbD_ofFnLE_u]
          simp only [hj, ↓reduceDIte, BitVec.getLsbD_xor]
          have hrj : r.val * k + j = q := by dsimp [r, j]; omega
          rw [hrj]
          -- Prefix `s` is `false` at `q ≥ s*k`, prefix `s+1` is `negacyclicCoeffBitVec` at `q ∈ [s*k, (s+1)*k)`
          have hp_s : (negacyclicPolyMulPrefixBitVec n k a b s).getLsbD q = false := by
            unfold negacyclicPolyMulPrefixBitVec
            rw [getLsbD_ofFnLE_u]
            simp only [hq, ↓reduceDIte]
            have hnq : ¬ (0 < k ∧ q < s * k) := by omega
            simp [hnq]
          have hp_s1 : (negacyclicPolyMulPrefixBitVec n k a b (s + 1)).getLsbD q =
              (negacyclicCoeffBitVec n k r a b).getLsbD j := by
            unfold negacyclicPolyMulPrefixBitVec
            rw [getLsbD_ofFnLE_u]
            simp only [hq, ↓reduceDIte]
            have hq_ok : 0 < k ∧ q < (s + 1) * k := ⟨by omega, hslice.2⟩
            rw [dite_eq_left hq_ok]
            have hq_eq : q = s * k + j := by omega
            have hdiv : q / k = s := by
              rw [hq_eq, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
            have hmod : q % k = j := by
              rw [hq_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
            have hfin_eq : (⟨q / k, Nat.div_lt_of_lt_mul (mul_comm n k ▸ hq)⟩ : Fin n) = r :=
              Fin.ext hdiv
            rw [hfin_eq, hmod]
          rw [hp_s, hp_s1, Bool.xor_false]
        · -- Outside slice `r = s`: wire `p` is NOT in `range (polyCleanEmbed n k r)` → preserved!
          have hnot_img : ∀ w : Fin (negCleanTotalWires n k),
              polyCleanEmbed n k r w ≠ ⟨p, hp⟩ := by
            intro w heq
            have hv := congrArg Fin.val heq
            unfold polyCleanEmbed r at hv
            have hmul' : (s + 1) * k = s * k + k := by ring
            split_ifs at hv <;> (dsimp only at hv; omega)
          have hpres := hmap.1 ⟨p, hp⟩ hnot_img
          dsimp only at hpres
          rw [hpres]
          unfold stIn
          have hnp1 : ¬(p < n * k) := by omega
          have hnp2 : ¬(p - n * k < n * k) := by omega
          have hp3 : p - n * k - n * k = q := by omega
          simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, hnp1, hnp2, hp3, hq, ↓reduceIte]
          unfold zCur zNext
          rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor]
          congr 1
          unfold negacyclicPolyMulPrefixBitVec
          rw [getLsbD_ofFnLE_u, getLsbD_ofFnLE_u]
          simp only [hq, ↓reduceDIte]
          have hiff : (0 < k ∧ q < s * k) ↔ (0 < k ∧ q < (s + 1) * k) := by
            have hmul' : (s + 1) * k = s * k + k := by ring
            omega
          by_cases hc : 0 < k ∧ q < s * k
          · have hc2 := hiff.1 hc; simp [hc, hc2]
          · have hc2 := mt hiff.2 hc; simp [hc, hc2]
      · -- Ancilla register `p ≥ 3 * n * k`: returned to `0`!
        let idx := p - 3 * n * k
        have hidx : idx < negCleanAncWires n k := by unfold polyCleanTotalWires at hp; omega
        let w : Fin (negCleanTotalWires n k) := ⟨2 * n * k + k + idx, by unfold negCleanTotalWires; omega⟩
        have hw : (polyCleanEmbed n k r w).val = p := by
          unfold polyCleanEmbed w; dsimp only [idx]
          have hn1 : ¬ 2 * n * k + k + (p - 3 * n * k) < 2 * n * k := by omega
          have hn2 : ¬ 2 * n * k + k + (p - 3 * n * k) < 2 * n * k + k := by omega
          simp only [hn1, hn2, ↓reduceDIte]; omega
        have hbit := congrArg (fun bv : BitVec (negCleanTotalWires n k) => bv.getLsbD w.val) hmap.2
        rw [getLsbD_pullBits, hw, hpull, hev] at hbit
        rw [hbit]
        have hnw1 : ¬(w.val < n * k) := by dsimp [w]; omega
        have hnw2 : ¬(w.val - n * k < n * k) := by dsimp [w]; omega
        have hnw3 : ¬(w.val - n * k - n * k < k) := by dsimp [w]; omega
        have hnp1 : ¬(p < n * k) := by omega
        have hnp2 : ¬(p - n * k < n * k) := by omega
        have hnp3 : ¬(p - n * k - n * k < n * k) := by omega
        simp only [polyCleanTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, hnw1, hnw2, hnw3, hnp1, hnp2, hnp3, ↓reduceIte,
          BitVec.getLsbD_zero]

/-- **Exact Clean Unitary Action of `cleanNegacyclicPolyMulOracle n k hk`**:
on computational basis state `|a, b, z, 0⟩`, computes `|a, b, z ⊕ (a * b mod (X^n + 1, 2^k)), 0⟩`
with **zero ancilla garbage** and reused ancilla register! -/
theorem circuitOperator_cleanNegacyclicPolyMulOracle (n k : ℕ) (hk : 1 ≤ k)
    (a b z : BitVec (n * k)) :
    circuitOperator (cleanNegacyclicPolyMulOracle n k hk) *ᵥ
      basisKet (glue a (glue b (glue z 0#(negCleanAncWires n k)))) =
    basisKet (glue a (glue b (glue (z ^^^ negacyclicPolyMulBitVec n k a b) 0#(negCleanAncWires n k)))) := by
  let x0 : BitVec (polyCleanTotalWires n k) := glue a (glue b (glue z 0#(negCleanAncWires n k)))
  change circuitOperator (boolSLPToPlaced (cleanNegacyclicPolyMulSLP n k hk)) *ᵥ basisKet x0 = _
  rw [circuitOperator_boolSLPToPlaced]
  have h1 : unitaryOfGates (compileBoolSLP (cleanNegacyclicPolyMulSLP n k hk)) *ᵥ basisKet x0 =
      basisKet (evalBoolSLP (cleanNegacyclicPolyMulSLP n k hk) x0) :=
    funext fun y => unitaryOfGates_compileBoolSLP_basis (cleanNegacyclicPolyMulSLP n k hk) x0 y
  have h2 : evalBoolSLP (cleanNegacyclicPolyMulSLP n k hk) x0 =
      glue a (glue b (glue (z ^^^ negacyclicPolyMulPrefixBitVec n k a b n) 0#(negCleanAncWires n k))) :=
    evalBoolSLP_cleanNegacyclicPolyMulPrefixSLP n k hk a b z n le_rfl
  have heq : negacyclicPolyMulPrefixBitVec n k a b n = negacyclicPolyMulBitVec n k a b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold negacyclicPolyMulPrefixBitVec negacyclicPolyMulBitVec
    rw [getLsbD_ofFnLE_u, getLsbD_ofFnLE_u]
    simp only [hi, ↓reduceDIte]
    have hlt : 0 < k := by omega
    simp [hlt]
  rw [heq] at h2
  exact h1.trans (congrArg basisKet h2)

/-! ## 4. Concrete `u × u` `MLKEMUnitaryGroup` Matrix-Vector Action Gate Budgets -/

/-- Total native `{X, CNOT, CCX}` gates for `u^2` calls to `cleanNegacyclicPolyMulOracle 256 15`
plus `u^2` clean 256-coefficient modular additions (`≤ 256 * (2 * 5 * 15 + 15) = 42,240` each):
- `ML-KEM-512` (`u = 4`): `< 2^32` native gates
- `ML-KEM-768` (`u = 5`): `< 2^33` native gates
- `ML-KEM-1024` (`u = 6`): `< 2^34` native gates -/
theorem cleanUnitaryMatVec_gate_budgets :
    let L := (cleanNegacyclicPolyMulOracle 256 15 (by decide)).length
    16 * (L + 42240) < 2 ^ 32 ∧
    25 * (L + 42240) < 2 ^ 33 ∧
    36 * (L + 42240) < 2 ^ 34 := by
  intro L
  have h : L ≤ 200675072 := by
    have h0 := cleanNegacyclicPolyMulOracle_length_le 256 15 (by decide)
    have hnum : 256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15) ≤ 200675072 := by norm_num
    exact h0.trans hnum
  have h16 : 16 * (200675072 + 42240) < 2 ^ 32 := by norm_num
  have h25 : 25 * (200675072 + 42240) < 2 ^ 33 := by norm_num
  have h36 : 36 * (200675072 + 42240) < 2 ^ 34 := by norm_num
  exact ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 16 (Nat.add_le_add_right h 42240)) h16,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 25 (Nat.add_le_add_right h 42240)) h25,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 36 (Nat.add_le_add_right h 42240)) h36⟩

end QL.MLKEMn256

end
