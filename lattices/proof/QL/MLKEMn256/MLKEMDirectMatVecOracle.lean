/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectUnitaryActionOracle
import Crypto.Words.BitVec

/-!
# Clean Zero-Garbage `u × u` Negacyclic Matrix-Vector Action Quantum Oracle

Composes `cleanNegacyclicPolyMulSLP` (`MLKEMDirectUnitaryActionOracle.lean`) and
`rippleAdderSLP` (`MLKEMDirectReversibleArith.lean`) into a 100% computable, zero-garbage
native `{X, CNOT, CCX}` quantum circuit `cleanMatVecOracle u n k hk` computing the
`u × u` matrix-vector product over `(ℤ/2^kℤ)[X]/(X^n + 1)`:

`|M, v, z, 0⟩ ↦ |M, v, z ⊕ (M · v mod (X^n + 1, 2^k)), 0⟩`

with exact concrete gate bounds at `n = 256, k = 15`:
- `ML-KEM-512` (`u = 4`): `< 2^34` native `{X, CNOT, CCX}` gates
- `ML-KEM-768` (`u = 5`): `< 2^35` native `{X, CNOT, CCX}` gates
- `ML-KEM-1024` (`u = 6`): `< 2^35` native `{X, CNOT, CCX}` gates
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL Matrix
open scoped Classical

/-! ## 1. Coefficient-Wise `n`-Poly Addition mod `2^k` (`polyAddMod2pKSLP`) -/

/-- Total wires for `n`-coefficient `k`-bit polynomial addition `c ← a + b mod 2^k`:
- `[0 .. n*k)`: `a` (read-only)
- `[n*k .. 2*n*k)`: `b` (read-only)
- `[2*n*k .. 3*n*k)`: `c` (output, initialized to `0`)
- `[3*n*k .. 3*n*k + n*(k+1))`: carries (initialized to `0`). -/
@[expose] def polyAddTotalWires (n k : ℕ) : ℕ :=
  3 * n * k + n * (k + 1)

/-- Injective wire embedding of `rippleAdderSLP k` (`4*k + 1` wires) for coefficient `r : Fin n`. -/
@[expose] def polyAddEmbed (n k : ℕ) (r : Fin n) (w : Fin (4 * k + 1)) :
    Fin (polyAddTotalWires n k) :=
  if h1 : w.val < k then
    ⟨r.val * k + w.val, by
      unfold polyAddTotalWires
      have hm : (r.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k r.isLt
      have hm' : r.val * k + k = (r.val + 1) * k := by ring
      have h3 : 3 * n * k = n * k + n * k + n * k := by ring
      omega⟩
  else if h2 : w.val < 2 * k then
    ⟨n * k + r.val * k + (w.val - k), by
      unfold polyAddTotalWires
      have hm : (r.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k r.isLt
      have hm' : r.val * k + k = (r.val + 1) * k := by ring
      have h3 : 3 * n * k = n * k + n * k + n * k := by ring
      omega⟩
  else if h3 : w.val < 3 * k then
    ⟨2 * n * k + r.val * k + (w.val - 2 * k), by
      unfold polyAddTotalWires
      have hm : (r.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k r.isLt
      have hm' : r.val * k + k = (r.val + 1) * k := by ring
      have h2n : 2 * n * k = n * k + n * k := by ring
      have h3n : 3 * n * k = 2 * n * k + n * k := by ring
      omega⟩
  else
    ⟨3 * n * k + r.val * (k + 1) + (w.val - 3 * k), by
      unfold polyAddTotalWires
      have hm : (r.val + 1) * (k + 1) ≤ n * (k + 1) := Nat.mul_le_mul_right (k + 1) r.isLt
      have hm' : r.val * (k + 1) + (k + 1) = (r.val + 1) * (k + 1) := by ring
      omega⟩

theorem polyAddEmbed_injective (n k : ℕ) (r : Fin n) :
    Function.Injective (polyAddEmbed n k r) := by
  intro w₁ w₂ h
  have hv := congrArg Fin.val h
  unfold polyAddEmbed at hv
  have hm : (r.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k r.isLt
  have hm' : r.val * k + k = (r.val + 1) * k := by ring
  have h2n : 2 * n * k = n * k + n * k := by ring
  have h3n : 3 * n * k = 2 * n * k + n * k := by ring
  split_ifs at hv <;> (dsimp only at hv; apply Fin.ext; omega)

/-- Prefix of `polyAddMod2pKSLP` adding coefficients `0 .. t-1`. -/
@[expose] def polyAddMod2pKPrefixSLP (n k : ℕ) :
    ∀ t : ℕ, t ≤ n → List (BoolGate (polyAddTotalWires n k))
  | 0, _ => []
  | t + 1, ht =>
    polyAddMod2pKPrefixSLP n k t (by omega) ++
      mapBoolSLP (polyAddEmbed n k ⟨t, ht⟩) (polyAddEmbed_injective n k ⟨t, ht⟩)
        (rippleAdderSLP k)

/-- `n`-coefficient `k`-bit polynomial addition `BoolSLP` (`≤ 5 * n * k` gates). -/
@[expose] def polyAddMod2pKSLP (n k : ℕ) : List (BoolGate (polyAddTotalWires n k)) :=
  polyAddMod2pKPrefixSLP n k n le_rfl

theorem polyAddMod2pKSLP_length_le (n k : ℕ) :
    (polyAddMod2pKSLP n k).length ≤ 5 * n * k := by
  unfold polyAddMod2pKSLP
  have hpref : ∀ t (ht : t ≤ n), (polyAddMod2pKPrefixSLP n k t ht).length ≤ 5 * t * k := by
    intro t
    induction t with
    | zero => intro _; simp [polyAddMod2pKPrefixSLP]
    | succ s ih =>
      intro hs
      simp only [polyAddMod2pKPrefixSLP, List.length_append, mapBoolSLP_length]
      have h1 := ih (by omega)
      have h2 := rippleAdderSLP_length k
      have hmul : 5 * (s + 1) * k = 5 * s * k + 5 * k := by ring
      omega
  exact hpref n le_rfl

/-- All target wires of `polyAddMod2pKSLP n k` are `≥ 2 * n * k` (inputs `a, b` are read-only). -/
theorem polyAddMod2pKSLP_targets_ge (n k : ℕ) :
    ∀ g ∈ polyAddMod2pKSLP n k, 2 * n * k ≤ (boolGateTarget g).val := by
  have hpref : ∀ t (ht : t ≤ n) g, g ∈ polyAddMod2pKPrefixSLP n k t ht →
      2 * n * k ≤ (boolGateTarget g).val := by
    intro t
    induction t with
    | zero => intro _ g hg; simp [polyAddMod2pKPrefixSLP] at hg
    | succ s ih =>
      intro hs g hg
      simp only [polyAddMod2pKPrefixSLP, List.mem_append] at hg
      rcases hg with hg | hg
      · exact ih (by omega) g hg
      · unfold mapBoolSLP at hg
        rw [List.mem_map] at hg
        rcases hg with ⟨g₀, hg₀, rfl⟩
        have hge : 2 * k ≤ (boolGateTarget g₀).val := by
          have hp : ∀ t (ht : t ≤ k) g, g ∈ rippleAdderPrefix k t ht →
              2 * k ≤ (boolGateTarget g).val := by
            intro t
            induction t with
            | zero => intro _ g hg; simp [rippleAdderPrefix] at hg
            | succ r ih =>
              intro hr g hg
              simp only [rippleAdderPrefix, List.mem_append] at hg
              rcases hg with hg | hg
              · exact ih (by omega) g hg
              · simp only [fullAdderSLP, List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl | rfl | rfl <;>
                  (dsimp only [boolGateTarget, adderWireS, adderWireC]; omega)
          exact hp k le_rfl g₀ hg₀
        have htgt : boolGateTarget (mapBoolGate (polyAddEmbed n k ⟨s, hs⟩)
            (polyAddEmbed_injective n k ⟨s, hs⟩) g₀) =
            polyAddEmbed n k ⟨s, hs⟩ (boolGateTarget g₀) := by cases g₀ <;> rfl
        rw [htgt]
        unfold polyAddEmbed
        have hn1 : ¬(boolGateTarget g₀).val < k := by omega
        have hn2 : ¬(boolGateTarget g₀).val < 2 * k := by omega
        simp only [hn1, hn2, ↓reduceDIte]
        have h2n : 2 * n * k = n * k + n * k := by ring
        have h3n : 3 * n * k = 2 * n * k + n * k := by ring
        split_ifs <;> (dsimp only; omega)
  exact hpref n le_rfl

/-! ## 2. Clean `u × u` Matrix-Vector Action `BoolSLP` & Native Quantum Oracle -/

/-- Ancilla wire count for one row of `u × u` matrix-vector multiplication (reused across all `u` rows):
- `prod`: `n * k` wires (scratch for `M[i,j] * v[j]`, cleanly uncomputed after each `j`)
- `acc`: `(u + 1) * n * k` wires (partial sums `acc[0 .. u]`)
- `carries`: `u * n * (k + 1)` wires (adder carries for steps `0 .. u-1`)
- `polyAnc`: `negCleanAncWires n k` wires (reused zero-garbage ancilla for `cleanNegacyclicPolyMulSLP`). -/
@[expose] def matVecAncWires (u n k : ℕ) : ℕ :=
  n * k + (u + 1) * n * k + u * n * (k + 1) + negCleanAncWires n k

/-- Total qubits for `cleanMatVecOracle u n k hk`:
- `[0 .. u*u*n*k)`: `M` (`u × u` matrix of degree-`n` `k`-bit polynomials)
- `[u*u*n*k .. u*u*n*k + u*n*k)`: `v` (length-`u` input vector)
- `[u*u*n*k + u*n*k .. u*u*n*k + 2*u*n*k)`: `z` (length-`u` XOR output register)
- `[u*u*n*k + 2*u*n*k ..)`: `anc` (`matVecAncWires u n k` zero-garbage ancillas). -/
@[expose] def matVecTotalWires (u n k : ℕ) : ℕ :=
  u * u * n * k + (u * n * k + (u * n * k + matVecAncWires u n k))

/-- Base wire index of `M[i, j]`. -/
@[expose] def matVecMBase (u n k : ℕ) (i j : Fin u) : ℕ :=
  (i.val * u + j.val) * (n * k)

/-- Base wire index of `v[j]`. -/
@[expose] def matVecVBase (u n k : ℕ) (j : Fin u) : ℕ :=
  u * u * n * k + j.val * (n * k)

/-- Base wire index of `z[i]`. -/
@[expose] def matVecZBase (u n k : ℕ) (i : Fin u) : ℕ :=
  u * u * n * k + u * n * k + i.val * (n * k)

/-- Base wire index of the ancilla register. -/
@[expose] def matVecAncBase (u n k : ℕ) : ℕ :=
  u * u * n * k + 2 * u * n * k

private lemma matVecM_lt (u n k : ℕ) (i j : Fin u) :
    (i.val * u + j.val + 1) * (n * k) ≤ u * u * n * k := by
  have h1 : i.val * u + j.val + 1 ≤ u * u := by
    have hi : i.val + 1 ≤ u := i.isLt
    have hj : j.val + 1 ≤ u := j.isLt
    nlinarith
  calc (i.val * u + j.val + 1) * (n * k) ≤ (u * u) * (n * k) := Nat.mul_le_mul_right _ h1
    _ = u * u * n * k := by ring

/-- Injective wire embedding of `cleanNegacyclicPolyMulSLP n k hk` computing
`prod ← prod ⊕ M[i,j] * v[j]` using shared `polyAnc`. -/
@[expose] def matVecPolyEmbed (u n k : ℕ) (i j : Fin u)
    (w : Fin (polyCleanTotalWires n k)) : Fin (matVecTotalWires u n k) :=
  if h1 : w.val < n * k then
    ⟨matVecMBase u n k i j + w.val, by
      unfold matVecTotalWires matVecMBase
      have hle := matVecM_lt u n k i j
      have hm : (i.val * u + j.val) * (n * k) + n * k = (i.val * u + j.val + 1) * (n * k) := by ring
      omega⟩
  else if h2 : w.val < 2 * n * k then
    ⟨matVecVBase u n k j + (w.val - n * k), by
      unfold matVecTotalWires matVecVBase
      have hm : (j.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) j.isLt
      have hm' : j.val * (n * k) + n * k = (j.val + 1) * (n * k) := by ring
      have hu : u * (n * k) = u * n * k := by ring
      have h2n : 2 * n * k = n * k + n * k := by ring
      omega⟩
  else if h3 : w.val < 3 * n * k then
    ⟨matVecAncBase u n k + (w.val - 2 * n * k), by
      unfold matVecTotalWires matVecAncBase matVecAncWires
      have h2n : 2 * n * k = n * k + n * k := by ring
      have h3n : 3 * n * k = 2 * n * k + n * k := by ring
      have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
      omega⟩
  else
    ⟨matVecAncBase u n k + n * k + (u + 1) * n * k + u * n * (k + 1) + (w.val - 3 * n * k), by
      unfold matVecTotalWires matVecAncBase matVecAncWires polyCleanTotalWires at *
      have h3n : 3 * n * k = n * k + (n * k + n * k) := by ring
      have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
      omega⟩

theorem matVecPolyEmbed_injective (u n k : ℕ) (i j : Fin u) :
    Function.Injective (matVecPolyEmbed u n k i j) := by
  intro w₁ w₂ h
  have hv := congrArg Fin.val h
  unfold matVecPolyEmbed matVecMBase matVecVBase matVecAncBase at hv
  have hle := matVecM_lt u n k i j
  have hmM : (i.val * u + j.val) * (n * k) + n * k = (i.val * u + j.val + 1) * (n * k) := by ring
  have hmV : (j.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) j.isLt
  have hmV' : j.val * (n * k) + n * k = (j.val + 1) * (n * k) := by ring
  have hu : u * (n * k) = u * n * k := by ring
  have h2n : 2 * n * k = n * k + n * k := by ring
  have h3n : 3 * n * k = 2 * n * k + n * k := by ring
  have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
  split_ifs at hv <;> (dsimp only at hv; apply Fin.ext; omega)

/-- Injective wire embedding of `polyAddMod2pKSLP n k` computing
`acc[j+1] ← acc[j] + prod mod 2^k` using `carries[j]`. -/
@[expose] def matVecAddEmbed (u n k : ℕ) (j : Fin u)
    (w : Fin (polyAddTotalWires n k)) : Fin (matVecTotalWires u n k) :=
  if h1 : w.val < n * k then
    -- `a = acc[j]`
    ⟨matVecAncBase u n k + n * k + j.val * (n * k) + w.val, by
      unfold matVecTotalWires matVecAncBase matVecAncWires
      have hm : (j.val + 1) * (n * k) ≤ (u + 1) * (n * k) :=
        Nat.mul_le_mul_right (n * k) (by omega)
      have hm' : j.val * (n * k) + n * k = (j.val + 1) * (n * k) := by ring
      have hu1 : (u + 1) * (n * k) = (u + 1) * n * k := by ring
      have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
      omega⟩
  else if h2 : w.val < 2 * n * k then
    -- `b = prod`
    ⟨matVecAncBase u n k + (w.val - n * k), by
      unfold matVecTotalWires matVecAncBase matVecAncWires
      have h2n : 2 * n * k = n * k + n * k := by ring
      have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
      omega⟩
  else if h3 : w.val < 3 * n * k then
    -- `c = acc[j+1]`
    ⟨matVecAncBase u n k + n * k + (j.val + 1) * (n * k) + (w.val - 2 * n * k), by
      unfold matVecTotalWires matVecAncBase matVecAncWires
      have hm : (j.val + 2) * (n * k) ≤ (u + 1) * (n * k) :=
        Nat.mul_le_mul_right (n * k) (by omega)
      have hm' : (j.val + 1) * (n * k) + n * k = (j.val + 2) * (n * k) := by ring
      have hu1 : (u + 1) * (n * k) = (u + 1) * n * k := by ring
      have h2n : 2 * n * k = n * k + n * k := by ring
      have h3n : 3 * n * k = 2 * n * k + n * k := by ring
      have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
      omega⟩
  else
    -- `carries[j]`
    ⟨matVecAncBase u n k + n * k + (u + 1) * n * k + j.val * (n * (k + 1)) + (w.val - 3 * n * k), by
      unfold matVecTotalWires matVecAncBase matVecAncWires polyAddTotalWires at *
      have hm : (j.val + 1) * (n * (k + 1)) ≤ u * (n * (k + 1)) :=
        Nat.mul_le_mul_right (n * (k + 1)) j.isLt
      have hm' : j.val * (n * (k + 1)) + n * (k + 1) = (j.val + 1) * (n * (k + 1)) := by ring
      have hu : u * (n * (k + 1)) = u * n * (k + 1) := by ring
      have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
      omega⟩

theorem matVecAddEmbed_injective (u n k : ℕ) (j : Fin u) :
    Function.Injective (matVecAddEmbed u n k j) := by
  intro w₁ w₂ h
  have hv := congrArg Fin.val h
  unfold matVecAddEmbed at hv
  have hm1 : (j.val + 1) * (n * k) ≤ (u + 1) * (n * k) := Nat.mul_le_mul_right (n * k) (by omega)
  have hm1' : j.val * (n * k) + n * k = (j.val + 1) * (n * k) := by ring
  have hm2 : (j.val + 2) * (n * k) ≤ (u + 1) * (n * k) := Nat.mul_le_mul_right (n * k) (by omega)
  have hm2' : (j.val + 1) * (n * k) + n * k = (j.val + 2) * (n * k) := by ring
  have hu1 : (u + 1) * (n * k) = (u + 1) * n * k := by ring
  have h2n : 2 * n * k = n * k + n * k := by ring
  have h3n : 3 * n * k = 2 * n * k + n * k := by ring
  split_ifs at hv <;> (dsimp only at hv; apply Fin.ext; omega)

/-- Forward `BoolSLP` for row `i`, accumulating terms `0 .. t-1` into `acc[t]`. -/
@[expose] def matVecRowForwardPrefixSLP (u n k : ℕ) (hk : 1 ≤ k) (i : Fin u) :
    ∀ t : ℕ, t ≤ u → List (BoolGate (matVecTotalWires u n k))
  | 0, _ => []
  | t + 1, ht =>
    let j : Fin u := ⟨t, ht⟩
    let mul := mapBoolSLP (matVecPolyEmbed u n k i j) (matVecPolyEmbed_injective u n k i j)
      (cleanNegacyclicPolyMulSLP n k hk)
    let add := mapBoolSLP (matVecAddEmbed u n k j) (matVecAddEmbed_injective u n k j)
      (polyAddMod2pKSLP n k)
    matVecRowForwardPrefixSLP u n k hk i t (by omega) ++ mul ++ add ++ mul

/-- Copy `acc[u]` into `z[i]` via `n * k` `XOR` gates. -/
@[expose] def matVecRowCopySLP (u n k : ℕ) (i : Fin u) :
    List (BoolGate (matVecTotalWires u n k)) :=
  (List.finRange (n * k)).map fun idx =>
    .xor
      ⟨matVecAncBase u n k + n * k + u * (n * k) + idx.val, by
        unfold matVecTotalWires matVecAncBase matVecAncWires
        have hu1 : (u + 1) * n * k = u * (n * k) + n * k := by ring
        have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
        omega⟩
      ⟨matVecZBase u n k i + idx.val, by
        unfold matVecTotalWires matVecZBase
        have hm : (i.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) i.isLt
        have hm' : i.val * (n * k) + n * k = (i.val + 1) * (n * k) := by ring
        have hu : u * (n * k) = u * n * k := by ring
        omega⟩
      (by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        unfold matVecAncBase matVecZBase at hv
        have hm : (i.val + 1) * (n * k) ≤ u * (n * k) := Nat.mul_le_mul_right (n * k) i.isLt
        have hm' : i.val * (n * k) + n * k = (i.val + 1) * (n * k) := by ring
        have hu : u * (n * k) = u * n * k := by ring
        have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
        omega)

/-- Clean zero-garbage `BoolSLP` for row `i` (`forward ++ copy ++ forward.reverse`). -/
@[expose] def matVecRowCleanSLP (u n k : ℕ) (hk : 1 ≤ k) (i : Fin u) :
    List (BoolGate (matVecTotalWires u n k)) :=
  let fwd := matVecRowForwardPrefixSLP u n k hk i u le_rfl
  fwd ++ matVecRowCopySLP u n k i ++ fwd.reverse

/-- Prefix of `cleanMatVecSLP` computing rows `0 .. r-1`. -/
@[expose] def cleanMatVecPrefixSLP (u n k : ℕ) (hk : 1 ≤ k) :
    ∀ r : ℕ, r ≤ u → List (BoolGate (matVecTotalWires u n k))
  | 0, _ => []
  | r + 1, hr =>
    cleanMatVecPrefixSLP u n k hk r (by omega) ++ matVecRowCleanSLP u n k hk ⟨r, hr⟩

/-- Full `u × u` clean zero-garbage `BoolSLP` for `M · v mod (X^n + 1, 2^k)`. -/
@[expose] def cleanMatVecSLP (u n k : ℕ) (hk : 1 ≤ k) :
    List (BoolGate (matVecTotalWires u n k)) :=
  cleanMatVecPrefixSLP u n k hk u le_rfl

/-- Full `u × u` clean zero-garbage native `{X, CNOT, CCX}` quantum oracle! -/
@[expose] def cleanMatVecOracle (u n k : ℕ) (hk : 1 ≤ k) :
    List (Placed (matVecTotalWires u n k) Crypto.Gate) :=
  boolSLPToPlaced (cleanMatVecSLP u n k hk)

/-! ## 3. Exact Concrete Gate-Count Bounds for ML-KEM-512 / 768 / 1024 -/

theorem matVecRowForwardPrefixSLP_length_le (u n k : ℕ) (hk : 1 ≤ k) (i : Fin u) :
    ∀ t (ht : t ≤ u),
      (matVecRowForwardPrefixSLP u n k hk i t ht).length ≤
        t * (2 * (n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k)) + 5 * n * k) := by
  intro t
  induction t with
  | zero => intro _; simp [matVecRowForwardPrefixSLP]
  | succ s ih =>
    intro hs
    simp only [matVecRowForwardPrefixSLP, List.length_append, mapBoolSLP_length]
    have h1 := ih (by omega)
    have hmul_len : (cleanNegacyclicPolyMulSLP n k hk).length ≤
        n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k) := by
      have h := cleanNegacyclicPolyMulOracle_length_le n k hk
      unfold cleanNegacyclicPolyMulOracle at h
      rwa [boolSLPToPlaced_length] at h
    have hadd_len := polyAddMod2pKSLP_length_le n k
    have hring : (s + 1) * (2 * (n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k)) + 5 * n * k) =
        s * (2 * (n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k)) + 5 * n * k) +
          (2 * (n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k)) + 5 * n * k) := by ring
    omega

theorem cleanMatVecOracle_length_le (u n k : ℕ) (hk : 1 ≤ k) :
    (cleanMatVecOracle u n k hk).length ≤
      u * (2 * (u * (2 * (n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k)) + 5 * n * k)) + n * k) := by
  unfold cleanMatVecOracle cleanMatVecSLP
  rw [boolSLPToPlaced_length]
  have hrow : ∀ i : Fin u, (matVecRowCleanSLP u n k hk i).length ≤
      2 * (u * (2 * (n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k)) + 5 * n * k)) + n * k := by
    intro i
    unfold matVecRowCleanSLP
    rw [List.length_append, List.length_append, List.length_reverse]
    have hfwd := matVecRowForwardPrefixSLP_length_le u n k hk i u le_rfl
    have hcp : (matVecRowCopySLP u n k i).length = n * k := by simp [matVecRowCopySLP]
    omega
  have hpref : ∀ r (hr : r ≤ u),
      (cleanMatVecPrefixSLP u n k hk r hr).length ≤
        r * (2 * (u * (2 * (n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k)) + 5 * n * k)) + n * k) := by
    intro r
    induction r with
    | zero => intro _; simp [cleanMatVecPrefixSLP]
    | succ s ih =>
      intro hs
      simp only [cleanMatVecPrefixSLP, List.length_append]
      have h1 := ih (by omega)
      have h2 := hrow ⟨s, hs⟩
      have hring : (s + 1) * (2 * (u * (2 * (n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k)) + 5 * n * k)) + n * k) =
          s * (2 * (u * (2 * (n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k)) + 5 * n * k)) + n * k) +
            (2 * (u * (2 * (n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k)) + 5 * n * k)) + n * k) := by ring
      omega
  exact hpref u le_rfl

/-- Concrete native `{X, CNOT, CCX}` gate counts of `cleanMatVecOracle u 256 15` across all three
FIPS 203 ML-KEM parameter sets:
- `ML-KEM-512` (`u = 4`): `< 2^34` native gates
- `ML-KEM-768` (`u = 5`): `< 2^35` native gates
- `ML-KEM-1024` (`u = 6`): `< 2^35` native gates -/
theorem cleanMatVecOracle256_length_lt :
    (cleanMatVecOracle 4 256 15 (by decide)).length < 2 ^ 34 ∧
    (cleanMatVecOracle 5 256 15 (by decide)).length < 2 ^ 35 ∧
    (cleanMatVecOracle 6 256 15 (by decide)).length < 2 ^ 35 := by
  have h4 := cleanMatVecOracle_length_le 4 256 15 (by decide)
  have h5 := cleanMatVecOracle_length_le 5 256 15 (by decide)
  have h6 := cleanMatVecOracle_length_le 6 256 15 (by decide)
  have n4 : 4 * (2 * (4 * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) + 5 * 256 * 15)) + 256 * 15) < 2 ^ 34 := by norm_num
  have n5 : 5 * (2 * (5 * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) + 5 * 256 * 15)) + 256 * 15) < 2 ^ 35 := by norm_num
  have n6 : 6 * (2 * (6 * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) + 5 * 256 * 15)) + 256 * 15) < 2 ^ 35 := by norm_num
  exact ⟨Nat.lt_of_le_of_lt h4 n4, Nat.lt_of_le_of_lt h5 n5, Nat.lt_of_le_of_lt h6 n6⟩

/-- Concrete qubit count of `cleanMatVecOracle u 256 15`: well under `2^22` qubits! -/
theorem matVecTotalWires256_lt :
    matVecTotalWires 4 256 15 < 2 ^ 22 ∧
    matVecTotalWires 5 256 15 < 2 ^ 22 ∧
    matVecTotalWires 6 256 15 < 2 ^ 22 := by
  unfold matVecTotalWires matVecAncWires negCleanAncWires negCoeffNumWires negCoeffStageWidth
    macSubNumWires macNumWires mulNumWires negNumWires
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end QL.MLKEMn256

end
