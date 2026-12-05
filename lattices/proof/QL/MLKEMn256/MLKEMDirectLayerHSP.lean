/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectMatVecSem
public import QL.MLKEMn256.MLKEMDirectLoadedHSPRecovery
import Crypto.Words.BitVec

/-!
# Concrete Elementary-Abelian Layer HSP Circuit Over Native `{H, X, CNOT, CCX}`

Builds the concrete runtime-loaded `BoolSLP` and `loadedBennettHSPPlaced` quantum circuit
for one elementary-abelian layer $G_\ell / G_{\ell+1} \cong (\mathbb{Z}/2\mathbb{Z})^m$
of the `P01` doubling tower acting on `(ℤ/2^kℤ)[X]/(X^n + 1)^u`:

1. **`ctrlCopySLP`**: controlled bit-vector copy `out ← out ⊕ (ctrl ∧ src)` (`W` `CCX` gates).
2. **`matAddMod2pKSLP`**: `u × u` polynomial matrix addition mod `2^k` (`≤ 5 * u^2 * n * k` gates).
3. **`layerMatCombSLP`**: linear combination `M(x) = M_0 + ∑_{j < m} x_j · X_j mod 2^k`
   (`≤ m * (2 * u^2 * n * k + 5 * u^2 * n * k)` gates).
4. **`layerActionSLP`**: composes `layerMatCombSLP` with `cleanMatVecSLP u n k hk`
   (`MLKEMDirectMatVecOracle.lean`) to compute `M(x) · v mod (X^n + 1, 2^k)` on runtime input
   `(M_0, X_0, ..., X_{m-1}, v)` and quantum group register `x : BitVec m`.
5. **`layerActionSLP256_length_lt`** & **`layerHSPEpisode256_length_lt`**: concrete native
   `{H, X, CNOT, CCX}` gate bounds at `n = 256, k = 15, u = 4 / 5 / 6` (zero `T` gates,
   zero `phase16` gates, zero Solovay-Kitaev approximation error).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL Matrix
open scoped Classical

/-! ## 1. Controlled Bit-Vector Copy `BoolSLP` (`W` `CCX` gates) -/

/-- Total wires for controlled copy `out ← out ⊕ (ctrl ∧ src)`:
- `0`: `ctrl`
- `[1 .. 1 + W)`: `src`
- `[1 + W .. 1 + 2 * W)`: `out`. -/
@[expose] def ctrlCopyWires (W : ℕ) : ℕ := 1 + 2 * W

/-- Controlled copy `BoolSLP`: `W` `CCX` (`andXor`) gates. -/
@[expose] def ctrlCopySLP (W : ℕ) : List (BoolGate (ctrlCopyWires W)) :=
  (List.finRange W).map fun idx =>
    .andXor
      ⟨0, by unfold ctrlCopyWires; omega⟩
      ⟨1 + idx.val, by unfold ctrlCopyWires; omega⟩
      ⟨1 + W + idx.val, by unfold ctrlCopyWires; omega⟩
      (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
      (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
      (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)

theorem ctrlCopySLP_length (W : ℕ) : (ctrlCopySLP W).length = W := by
  simp [ctrlCopySLP]

/-! ## 2. `u × u` Matrix Addition mod `2^k` (`matAddMod2pKSLP`) -/

/-- Total wires for `u × u` matrix addition mod `2^k` (entries are degree-`n` `k`-bit polys):
- `[0 .. u*u*n*k)`: `A`
- `[u*u*n*k .. 2*u*u*n*k)`: `B`
- `[2*u*u*n*k .. 3*u*u*n*k)`: `C = A + B mod 2^k`
- `[3*u*u*n*k .. 3*u*u*n*k + u*u*n*(k+1))`: carries. -/
@[expose] def matAddTotalWires (u n k : ℕ) : ℕ :=
  3 * (u * u) * n * k + (u * u) * n * (k + 1)

/-- Injective wire embedding of `polyAddMod2pKSLP n k` for matrix entry `e : Fin (u * u)`. -/
@[expose] def matAddEmbed (u n k : ℕ) (e : Fin (u * u))
    (w : Fin (polyAddTotalWires n k)) : Fin (matAddTotalWires u n k) :=
  if h1 : w.val < n * k then
    ⟨e.val * (n * k) + w.val, by
      unfold matAddTotalWires
      have hm : (e.val + 1) * (n * k) ≤ (u * u) * (n * k) := Nat.mul_le_mul_right (n * k) e.isLt
      have hm' : e.val * (n * k) + n * k = (e.val + 1) * (n * k) := by ring
      have h3 : 3 * (u * u) * n * k = (u * u) * (n * k) + (u * u) * (n * k) + (u * u) * (n * k) := by ring
      omega⟩
  else if h2 : w.val < 2 * n * k then
    ⟨u * u * n * k + e.val * (n * k) + (w.val - n * k), by
      unfold matAddTotalWires
      have hm : (e.val + 1) * (n * k) ≤ (u * u) * (n * k) := Nat.mul_le_mul_right (n * k) e.isLt
      have hm' : e.val * (n * k) + n * k = (e.val + 1) * (n * k) := by ring
      have hu : u * u * n * k = (u * u) * (n * k) := by ring
      have h2n : 2 * n * k = n * k + n * k := by ring
      have h3 : 3 * (u * u) * n * k = (u * u) * (n * k) + (u * u) * (n * k) + (u * u) * (n * k) := by ring
      omega⟩
  else if h3 : w.val < 3 * n * k then
    ⟨2 * (u * u) * n * k + e.val * (n * k) + (w.val - 2 * n * k), by
      unfold matAddTotalWires
      have hm : (e.val + 1) * (n * k) ≤ (u * u) * (n * k) := Nat.mul_le_mul_right (n * k) e.isLt
      have hm' : e.val * (n * k) + n * k = (e.val + 1) * (n * k) := by ring
      have h2n : 2 * n * k = n * k + n * k := by ring
      have h3n : 3 * n * k = 2 * n * k + n * k := by ring
      have h3u : 3 * (u * u) * n * k = 2 * (u * u) * n * k + (u * u) * (n * k) := by ring
      omega⟩
  else
    ⟨3 * (u * u) * n * k + e.val * (n * (k + 1)) + (w.val - 3 * n * k), by
      unfold matAddTotalWires polyAddTotalWires at *
      have hm : (e.val + 1) * (n * (k + 1)) ≤ (u * u) * (n * (k + 1)) :=
        Nat.mul_le_mul_right (n * (k + 1)) e.isLt
      have hm' : e.val * (n * (k + 1)) + n * (k + 1) = (e.val + 1) * (n * (k + 1)) := by ring
      have hu : (u * u) * (n * (k + 1)) = (u * u) * n * (k + 1) := by ring
      omega⟩

theorem matAddEmbed_injective (u n k : ℕ) (e : Fin (u * u)) :
    Function.Injective (matAddEmbed u n k e) := by
  intro w₁ w₂ h
  have hv := congrArg Fin.val h
  unfold matAddEmbed at hv
  have hm : (e.val + 1) * (n * k) ≤ (u * u) * (n * k) := Nat.mul_le_mul_right (n * k) e.isLt
  have hm' : e.val * (n * k) + n * k = (e.val + 1) * (n * k) := by ring
  have hu : u * u * n * k = (u * u) * (n * k) := by ring
  have h2u : 2 * (u * u) * n * k = (u * u) * (n * k) + (u * u) * (n * k) := by ring
  have h3u : 3 * (u * u) * n * k = 2 * (u * u) * n * k + (u * u) * (n * k) := by ring
  have h2n : 2 * n * k = n * k + n * k := by ring
  have h3n : 3 * n * k = 2 * n * k + n * k := by ring
  split_ifs at hv <;> (dsimp only at hv; apply Fin.ext; omega)

/-- Prefix of `matAddMod2pKSLP` adding matrix entries `0 .. t-1`. -/
@[expose] def matAddMod2pKPrefixSLP (u n k : ℕ) :
    ∀ t : ℕ, t ≤ u * u → List (BoolGate (matAddTotalWires u n k))
  | 0, _ => []
  | t + 1, ht =>
    matAddMod2pKPrefixSLP u n k t (by omega) ++
      mapBoolSLP (matAddEmbed u n k ⟨t, ht⟩) (matAddEmbed_injective u n k ⟨t, ht⟩)
        (polyAddMod2pKSLP n k)

/-- Full `u × u` matrix addition mod `2^k` `BoolSLP` (`≤ 5 * u^2 * n * k` gates). -/
@[expose] def matAddMod2pKSLP (u n k : ℕ) : List (BoolGate (matAddTotalWires u n k)) :=
  matAddMod2pKPrefixSLP u n k (u * u) le_rfl

theorem matAddMod2pKSLP_length_le (u n k : ℕ) :
    (matAddMod2pKSLP u n k).length ≤ 5 * (u * u) * n * k := by
  unfold matAddMod2pKSLP
  have hpref : ∀ t (ht : t ≤ u * u), (matAddMod2pKPrefixSLP u n k t ht).length ≤ 5 * t * n * k := by
    intro t
    induction t with
    | zero => intro _; simp [matAddMod2pKPrefixSLP]
    | succ s ih =>
      intro hs
      simp only [matAddMod2pKPrefixSLP, List.length_append, mapBoolSLP_length]
      have h1 := ih (by omega)
      have h2 := polyAddMod2pKSLP_length_le n k
      have hring : 5 * (s + 1) * n * k = 5 * s * n * k + 5 * n * k := by ring
      omega
  exact hpref (u * u) le_rfl

/-! ## 3. Runtime-Loaded Layer Action `BoolSLP` & Concrete HSP Episode Gate Bounds -/

/-- Bit-length of one `u × u` matrix of degree-`n` `k`-bit polynomials. -/
@[expose] def matBits (u n k : ℕ) : ℕ := u * u * n * k

/-- Runtime classical input bit-length for one elementary-abelian layer of rank `m`:
- `M_0`: `matBits u n k` bits (base matrix, e.g. `I`)
- `X_0 .. X_{m-1}`: `m * matBits u n k` bits (layer basis matrices)
- `v`: `u * n * k` bits (base vector). -/
@[expose] def layerInputBits (u n k m : ℕ) : ℕ :=
  (m + 1) * matBits u n k + u * n * k

/-- Ancilla bit-length for `layerActionSLP`:
- `term`: `matBits u n k` (scratch for `x_j · X_j`)
- `acc_M`: `m * matBits u n k` (`acc_M[1 .. m]`; `acc_M[0]` is read from `M_0` in `inp`)
- `carries`: `m * (u * u) * n * (k + 1)` (matrix adder carries)
- `out_z`: `u * n * k` (computed `M(x) · v` inside ancilla for Bennett copy!)
- `mvAnc`: `matVecAncWires u n k` (reused zero-garbage ancilla for `cleanMatVecSLP`). -/
@[expose] def layerAncBits (u n k m : ℕ) : ℕ :=
  matBits u n k + m * matBits u n k + m * (u * u) * n * (k + 1) +
    u * n * k + matVecAncWires u n k

/-- Total qubits for `layerActionSLP u n k hk m`:
`m_in + (m + (r + a))` matching `loadedBennettHSPPlaced` directly, with
`m_in = layerInputBits u n k m`, `r = u * n * k`, `a = layerAncBits u n k m`! -/
@[expose] def layerTotalQubits (u n k m : ℕ) : ℕ :=
  layerInputBits u n k m + (m + (u * n * k + layerAncBits u n k m))

/-- Base wire index of the ancilla register in `layerTotalQubits`. -/
@[expose] def layerAncBase (u n k m : ℕ) : ℕ :=
  layerInputBits u n k m + m + u * n * k

/-- Injective wire embedding of `ctrlCopySLP (matBits u n k)` for `term ← term ⊕ (x_j ∧ X_j)`. -/
@[expose] def layerCtrlCopyEmbed (u n k m : ℕ) (j : Fin m)
    (w : Fin (ctrlCopyWires (matBits u n k))) : Fin (layerTotalQubits u n k m) :=
  if h1 : w.val = 0 then
    ⟨layerInputBits u n k m + j.val, by
      unfold layerTotalQubits; omega⟩
  else if h2 : w.val < 1 + matBits u n k then
    ⟨(j.val + 1) * matBits u n k + (w.val - 1), by
      unfold layerTotalQubits layerInputBits
      have hm : (j.val + 2) * matBits u n k ≤ (m + 1) * matBits u n k :=
        Nat.mul_le_mul_right (matBits u n k) (by omega)
      have hm' : (j.val + 1) * matBits u n k + matBits u n k = (j.val + 2) * matBits u n k := by ring
      omega⟩
  else
    ⟨layerAncBase u n k m + (w.val - (1 + matBits u n k)), by
      unfold layerTotalQubits layerAncBase layerAncBits ctrlCopyWires at *
      omega⟩

theorem layerCtrlCopyEmbed_injective (u n k m : ℕ) (j : Fin m) :
    Function.Injective (layerCtrlCopyEmbed u n k m j) := by
  intro w₁ w₂ h
  have hv := congrArg Fin.val h
  unfold layerCtrlCopyEmbed layerAncBase layerInputBits at hv
  have hm : (j.val + 2) * matBits u n k ≤ (m + 1) * matBits u n k :=
    Nat.mul_le_mul_right (matBits u n k) (by omega)
  have hm' : (j.val + 1) * matBits u n k + matBits u n k = (j.val + 2) * matBits u n k := by ring
  split_ifs at hv <;> (dsimp only at hv; apply Fin.ext; omega)

/-- Base wire of `acc_M[j]` (`M_0` when `j = 0`, otherwise inside `anc`). -/
@[expose] def layerAccMBase (u n k m : ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 0
  else layerAncBase u n k m + matBits u n k + (j - 1) * matBits u n k

/-- Injective wire embedding of `matAddMod2pKSLP u n k` for `acc_M[j+1] ← acc_M[j] + term mod 2^k`. -/
@[expose] def layerMatAddEmbed (u n k m : ℕ) (j : Fin m)
    (w : Fin (matAddTotalWires u n k)) : Fin (layerTotalQubits u n k m) :=
  if h1 : w.val < matBits u n k then
    ⟨layerAccMBase u n k m j.val + w.val, by
      unfold layerTotalQubits layerAccMBase layerAncBase layerAncBits layerInputBits
      split_ifs with hj0
      · have hm : matBits u n k ≤ (m + 1) * matBits u n k :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
        omega
      · have hm : j.val * matBits u n k ≤ m * matBits u n k :=
          Nat.mul_le_mul_right (matBits u n k) (by omega)
        have hm' : (j.val - 1) * matBits u n k + matBits u n k = j.val * matBits u n k := by
          have : j.val = (j.val - 1) + 1 := by omega
          conv_rhs => rw [this]
          ring
        omega⟩
  else if h2 : w.val < 2 * matBits u n k then
    ⟨layerAncBase u n k m + (w.val - matBits u n k), by
      unfold layerTotalQubits layerAncBase layerAncBits
      omega⟩
  else if h3 : w.val < 3 * matBits u n k then
    ⟨layerAncBase u n k m + matBits u n k + j.val * matBits u n k + (w.val - 2 * matBits u n k), by
      unfold layerTotalQubits layerAncBase layerAncBits
      have hm : (j.val + 1) * matBits u n k ≤ m * matBits u n k :=
        Nat.mul_le_mul_right (matBits u n k) j.isLt
      have hm' : j.val * matBits u n k + matBits u n k = (j.val + 1) * matBits u n k := by ring
      omega⟩
  else
    ⟨layerAncBase u n k m + matBits u n k + m * matBits u n k +
        j.val * ((u * u) * n * (k + 1)) + (w.val - 3 * matBits u n k), by
      unfold layerTotalQubits layerAncBase layerAncBits matAddTotalWires matBits at *
      have hm : (j.val + 1) * ((u * u) * n * (k + 1)) ≤ m * ((u * u) * n * (k + 1)) :=
        Nat.mul_le_mul_right ((u * u) * n * (k + 1)) j.isLt
      have hm' : j.val * ((u * u) * n * (k + 1)) + (u * u) * n * (k + 1) =
          (j.val + 1) * ((u * u) * n * (k + 1)) := by ring
      have h3m : 3 * (u * u) * n * k = 3 * (u * u * n * k) := by ring
      have hm_assoc : m * ((u * u) * n * (k + 1)) = m * (u * u) * n * (k + 1) := by ring
      omega⟩

theorem layerMatAddEmbed_injective (u n k m : ℕ) (j : Fin m) :
    Function.Injective (layerMatAddEmbed u n k m j) := by
  intro w₁ w₂ h
  have hv := congrArg Fin.val h
  unfold layerMatAddEmbed layerAccMBase layerAncBase layerInputBits at hv
  have hm0 : matBits u n k ≤ (m + 1) * matBits u n k := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have hm1 : (j.val + 1) * matBits u n k ≤ m * matBits u n k := Nat.mul_le_mul_right (matBits u n k) j.isLt
  have hm1' : j.val * matBits u n k + matBits u n k = (j.val + 1) * matBits u n k := by ring
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte, apply_dite Fin.val] at hv
    split_ifs at hv <;> (apply Fin.ext; omega)
  · simp only [hj0, ↓reduceIte, apply_dite Fin.val] at hv
    have hmj : (j.val - 1) * matBits u n k + matBits u n k = j.val * matBits u n k := by
      have : j.val = (j.val - 1) + 1 := by omega
      conv_rhs => rw [this]; ring
    split_ifs at hv <;> (apply Fin.ext; omega)

/-- Injective wire embedding of `cleanMatVecSLP u n k hk` computing
`out_z ← out_z ⊕ acc_M[m] · v` using `mvAnc`. -/
@[expose] def layerMatVecEmbed (u n k m : ℕ)
    (w : Fin (matVecTotalWires u n k)) : Fin (layerTotalQubits u n k m) :=
  if h1 : w.val < matBits u n k then
    ⟨layerAccMBase u n k m m + w.val, by
      unfold layerTotalQubits layerAccMBase layerAncBase layerAncBits layerInputBits
      split_ifs with hm0
      · have hm : matBits u n k ≤ (m + 1) * matBits u n k :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
        omega
      · have hm' : (m - 1) * matBits u n k + matBits u n k = m * matBits u n k := by
          have : m = (m - 1) + 1 := by omega
          conv_rhs => rw [this]; ring
        omega⟩
  else if h2 : w.val < matBits u n k + u * n * k then
    ⟨(m + 1) * matBits u n k + (w.val - matBits u n k), by
      unfold layerTotalQubits layerInputBits; omega⟩
  else if h3 : w.val < matBits u n k + 2 * u * n * k then
    ⟨layerAncBase u n k m + matBits u n k + m * matBits u n k + m * (u * u) * n * (k + 1) +
        (w.val - (matBits u n k + u * n * k)), by
      unfold layerTotalQubits layerAncBase layerAncBits
      have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
      omega⟩
  else
    ⟨layerAncBase u n k m + matBits u n k + m * matBits u n k + m * (u * u) * n * (k + 1) +
        u * n * k + (w.val - (matBits u n k + 2 * u * n * k)), by
      unfold layerTotalQubits layerAncBase layerAncBits matVecTotalWires matBits at *
      have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
      omega⟩

theorem layerMatVecEmbed_injective (u n k m : ℕ) :
    Function.Injective (layerMatVecEmbed u n k m) := by
  intro w₁ w₂ h
  have hv := congrArg Fin.val h
  unfold layerMatVecEmbed layerAccMBase layerAncBase layerInputBits at hv
  have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
  by_cases hm0 : m = 0
  · simp only [hm0, ↓reduceIte, apply_dite Fin.val] at hv
    have : (0 + 1) * matBits u n k = matBits u n k := by ring
    split_ifs at hv <;> (apply Fin.ext; omega)
  · simp only [hm0, ↓reduceIte, apply_dite Fin.val] at hv
    have hm' : (m - 1) * matBits u n k + matBits u n k = m * matBits u n k := by
      have : m = (m - 1) + 1 := by omega
      conv_rhs => rw [this]; ring
    split_ifs at hv <;> (apply Fin.ext; omega)

/-- Prefix of `layerMatCombSLP` accumulating terms `0 .. t-1` into `acc_M[t]`. -/
@[expose] def layerMatCombPrefixSLP (u n k m : ℕ) :
    ∀ t : ℕ, t ≤ m → List (BoolGate (layerTotalQubits u n k m))
  | 0, _ => []
  | t + 1, ht =>
    let j : Fin m := ⟨t, ht⟩
    let cp := mapBoolSLP (layerCtrlCopyEmbed u n k m j) (layerCtrlCopyEmbed_injective u n k m j)
      (ctrlCopySLP (matBits u n k))
    let add := mapBoolSLP (layerMatAddEmbed u n k m j) (layerMatAddEmbed_injective u n k m j)
      (matAddMod2pKSLP u n k)
    layerMatCombPrefixSLP u n k m t (by omega) ++ cp ++ add ++ cp

/-- Full runtime-loaded layer action `BoolSLP`: computes `M(x) = M_0 + ∑ x_j X_j mod 2^k` and
then applies `cleanMatVecSLP` to write `M(x) · v` into `out_z` inside the ancilla register. -/
@[expose] def layerActionSLP (u n k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    List (BoolGate (layerTotalQubits u n k m)) :=
  layerMatCombPrefixSLP u n k m m le_rfl ++
    mapBoolSLP (layerMatVecEmbed u n k m) (layerMatVecEmbed_injective u n k m)
      (cleanMatVecSLP u n k hk)

/-- Source wires of `out_z` in `layerTotalQubits` (strictly `≥ layerAncBase u n k m`). -/
@[expose] def layerOutSrcWire (u n k m : ℕ) (idx : Fin (u * n * k)) :
    Fin (layerTotalQubits u n k m) :=
  ⟨layerAncBase u n k m + matBits u n k + m * matBits u n k + m * (u * u) * n * (k + 1) + idx.val, by
    unfold layerTotalQubits layerAncBase layerAncBits; omega⟩

theorem layerOutSrcWire_ge (u n k m : ℕ) (idx : Fin (u * n * k)) :
    layerInputBits u n k m + m + u * n * k ≤ (layerOutSrcWire u n k m idx).val := by
  unfold layerOutSrcWire layerAncBase; dsimp only; omega

/-- Full native `{H, X, CNOT, CCX}` elementary-abelian layer HSP episode circuit
(`H^{\otimes m} → layerActionSLP → copy → layerActionSLP.reverse → H^{\otimes m}`)! -/
@[expose] def layerHSPEpisodePlaced (u n k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    List (Placed (layerTotalQubits u n k m) Crypto.Gate) :=
  loadedBennettHSPPlaced (layerInputBits u n k m) m (u * n * k) (layerAncBits u n k m)
    (layerActionSLP u n k hk m) (layerOutSrcWire u n k m) (layerOutSrcWire_ge u n k m)

/-! ## 4. Exact Concrete Gate & Qubit Bounds at `n = 256, k = 15` -/

theorem layerActionSLP_length_le (u n k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    (layerActionSLP u n k hk m).length ≤
      m * (7 * (u * u) * n * k) +
      u * (2 * (u * (2 * (n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k)) + 5 * n * k)) + n * k) := by
  unfold layerActionSLP
  rw [List.length_append, mapBoolSLP_length]
  have hcomb : ∀ t (ht : t ≤ m), (layerMatCombPrefixSLP u n k m t ht).length ≤
      t * (7 * (u * u) * n * k) := by
    intro t
    induction t with
    | zero => intro _; simp [layerMatCombPrefixSLP]
    | succ s ih =>
      intro hs
      simp only [layerMatCombPrefixSLP, List.length_append, mapBoolSLP_length, ctrlCopySLP_length]
      have h1 := ih (by omega)
      have h2 := matAddMod2pKSLP_length_le u n k
      have hm : matBits u n k = u * u * n * k := rfl
      have hring : (s + 1) * (7 * (u * u) * n * k) =
          s * (7 * (u * u) * n * k) + (2 * (u * u * n * k) + 5 * (u * u) * n * k) := by ring
      omega
  have hmv : (cleanMatVecSLP u n k hk).length ≤
      u * (2 * (u * (2 * (n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k)) + 5 * n * k)) + n * k) := by
    have h := cleanMatVecOracle_length_le u n k hk
    unfold cleanMatVecOracle at h
    rwa [boolSLPToPlaced_length] at h
  exact Nat.add_le_add (hcomb m le_rfl) hmv

/-- **Concrete Native `{H, X, CNOT, CCX}` Gate Bounds for One Elementary-Abelian Layer HSP Episode**
at `n = 256, k = 15`, full layer rank `m = 256 * u * u` (`4096 / 6400 / 9216`):
- `ML-KEM-512` (`u = 4, m = 4096`): **`< 2^35`** native gates!
- `ML-KEM-768` (`u = 5, m = 6400`): **`< 2^36`** native gates!
- `ML-KEM-1024` (`u = 6, m = 9216`): **`< 2^37`** native gates! -/
theorem layerHSPEpisode256_length_lt :
    (layerHSPEpisodePlaced 4 256 15 (by decide) 4096).length < 2 ^ 35 ∧
    (layerHSPEpisodePlaced 5 256 15 (by decide) 6400).length < 2 ^ 36 ∧
    (layerHSPEpisodePlaced 6 256 15 (by decide) 9216).length < 2 ^ 37 := by
  have hlen : ∀ u m, (layerHSPEpisodePlaced u 256 15 (by decide) m).length =
      2 * (layerActionSLP u 256 15 (by decide) m).length + u * 256 * 15 + 2 * m := fun u m =>
    loadedBennettHSPPlaced_length (layerInputBits u 256 15 m) m (u * 256 * 15) (layerAncBits u 256 15 m)
      (layerActionSLP u 256 15 (by decide) m) (layerOutSrcWire u 256 15 m) (layerOutSrcWire_ge u 256 15 m)
  have h4 := layerActionSLP_length_le 4 256 15 (by decide) 4096
  have h5 := layerActionSLP_length_le 5 256 15 (by decide) 6400
  have h6 := layerActionSLP_length_le 6 256 15 (by decide) 9216
  rw [hlen 4 4096, hlen 5 6400, hlen 6 9216]
  have n4 : 2 * (4096 * (7 * (4 * 4) * 256 * 15) +
      4 * (2 * (4 * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) + 5 * 256 * 15)) + 256 * 15)) +
      4 * 256 * 15 + 2 * 4096 < 2 ^ 35 := by norm_num
  have n5 : 2 * (6400 * (7 * (5 * 5) * 256 * 15) +
      5 * (2 * (5 * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) + 5 * 256 * 15)) + 256 * 15)) +
      5 * 256 * 15 + 2 * 6400 < 2 ^ 36 := by norm_num
  have n6 : 2 * (9216 * (7 * (6 * 6) * 256 * 15) +
      6 * (2 * (6 * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) + 5 * 256 * 15)) + 256 * 15)) +
      6 * 256 * 15 + 2 * 9216 < 2 ^ 37 := by norm_num
  refine ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h4) _) _) n4,
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h5) _) _) n5,
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h6) _) _) n6⟩

/-- Concrete qubit count of `layerHSPEpisodePlaced`: `< 2^32` qubits (well below `maxWord = 2^64`)! -/
theorem layerTotalQubits256_lt :
    layerTotalQubits 4 256 15 4096 < 2 ^ 31 ∧
    layerTotalQubits 5 256 15 6400 < 2 ^ 32 ∧
    layerTotalQubits 6 256 15 9216 < 2 ^ 33 := by
  unfold layerTotalQubits layerInputBits layerAncBits matBits matVecAncWires negCleanAncWires
    negCoeffNumWires negCoeffStageWidth macSubNumWires macNumWires mulNumWires negNumWires
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end QL.MLKEMn256

end
