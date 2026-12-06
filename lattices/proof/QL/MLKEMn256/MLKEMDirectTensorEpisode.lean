/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectStage2Sep

/-!
# `ν`-Copy Tensor-Product Episode Circuit & Concrete `ν = 8` ML-KEM Resource Bounds

Builds the `ν`-copy tensor-product episode circuit (`ν = 8` for `ApproxHides ... (1 / 256)` via
`approxHides_gaussBallKet_pow8_of_half`) by placing `ν` copies of a single-copy state-preparation
circuit on disjoint target blocks and `ν` copies of a controlled layer-action circuit sharing the
same `m` control wires:

1. **`remapPlaced` / `remapPlacedList`**: general injective wire-embedding on `Placed n Crypto.Gate`,
   preserving exact gate list length (`remapPlacedList_length`).
2. **`tensorPrepPlaced`** & **`tensorCtrlActionPlaced`**: `ν`-copy parallel state preparation
   (length `ν * prep.length`) and `ν`-copy shared-control layer action (length `ν * action.length`),
   assembling into **`tensorHSPEpisodePlaced m r ν prep action`** with exact length
   `2 * m + ν * prep.length + ν * action.length`.
3. **`l2Norm_tensorState_sub_le`**: telescoping L2 error bound for `tensorState ψ ν`:
   if `‖ψ‖₂ ≤ 1`, `‖φ‖₂ ≤ 1`, and `‖ψ - φ‖₂ ≤ ε`, then `‖tensorState ψ ν - tensorState φ ν‖₂ ≤ ν * ε`!
   At `ν = 8` and `ε = 2^(-36)` (`ketNorm_idealKleinPrepOp_klein_le_2m36`), this yields
   `8 * 2^(-36) = 2^(-33) ≤ 2^(-15)` for all three ML-KEM parameter sets.
4. **Concrete `ν = 8` ML-KEM-512 / 768 / 1024 qubit & gate bounds**:
   - Qubits: `< 2^22`, `< 2^23`, `< 2^24`.
   - Gates/episode: `< 2^86`, `< 2^88`, `< 2^89`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. Injective Wire-Remapping & `ν`-Copy Tensor Episode Circuit -/

/-- Remap the qubits of a `Placed n Crypto.Gate` along any injective wire map `f : Fin n → Fin N`. -/
@[expose] def remapPlaced {n N : ℕ} (f : Fin n → Fin N) (hf : Function.Injective f)
    (p : Placed n Crypto.Gate) : Placed N Crypto.Gate :=
  ⟨p.gate, fun j => f (p.qubit j), hf.comp p.distinct⟩

/-- Remap a list of `Placed n Crypto.Gate`s along an injective wire map `f`. -/
@[expose] def remapPlacedList {n N : ℕ} (f : Fin n → Fin N) (hf : Function.Injective f)
    (l : List (Placed n Crypto.Gate)) : List (Placed N Crypto.Gate) :=
  l.map (remapPlaced f hf)

@[simp] theorem remapPlacedList_length {n N : ℕ} (f : Fin n → Fin N) (hf : Function.Injective f)
    (l : List (Placed n Crypto.Gate)) :
    (remapPlacedList f hf l).length = l.length := by
  simp [remapPlacedList]

/-- Wire embedding for copy `c < ν` of a target-only register (`Fin r → Fin (m + ν * r)`):
maps wire `j < r` to `m + c * r + j`. -/
@[expose] def copyTargetWire (m r ν : ℕ) (c : Fin ν) (j : Fin r) : Fin (m + ν * r) :=
  ⟨m + c.val * r + j.val, by
    have h1 : (c.val + 1) * r ≤ ν * r := Nat.mul_le_mul_right r c.isLt
    nlinarith [j.isLt]⟩

theorem copyTargetWire_injective (m r ν : ℕ) (c : Fin ν) :
    Function.Injective (copyTargetWire m r ν c) := by
  intro a b h
  have hval := congrArg Fin.val h
  dsimp [copyTargetWire] at hval
  exact Fin.ext (by omega)

/-- Wire embedding for copy `c < ν` of a controlled-action register (`Fin (m + r) → Fin (m + ν * r)`):
preserves control wires `[0 .. m)` and maps target wire `m + j` to `m + c * r + j`. -/
@[expose] def copyCtrlWire (m r ν : ℕ) (c : Fin ν) (w : Fin (m + r)) : Fin (m + ν * r) :=
  if h : w.val < m then
    ⟨w.val, by omega⟩
  else
    ⟨m + c.val * r + (w.val - m), by
      have h1 : (c.val + 1) * r ≤ ν * r := Nat.mul_le_mul_right r c.isLt
      have h2 : w.val - m < r := by have := w.isLt; omega
      nlinarith⟩

theorem copyCtrlWire_injective (m r ν : ℕ) (c : Fin ν) :
    Function.Injective (copyCtrlWire m r ν c) := by
  intro a b h
  have hval := congrArg Fin.val h
  unfold copyCtrlWire at hval
  by_cases ha : a.val < m <;> by_cases hb : b.val < m
  · simp only [ha, hb, ↓reduceDIte] at hval; exact Fin.ext hval
  · simp only [ha, hb, ↓reduceDIte] at hval; omega
  · simp only [ha, hb, ↓reduceDIte] at hval; omega
  · simp only [ha, hb, ↓reduceDIte] at hval; exact Fin.ext (by omega)

/-- `ν`-copy parallel state-preparation circuit on `m + ν * r` qubits: places `prep` on each
disjoint target block `[m + c * r .. m + (c + 1) * r)`. -/
@[expose] def tensorPrepPlaced (m r ν : ℕ) (prep : List (Placed r Crypto.Gate)) :
    List (Placed (m + ν * r) Crypto.Gate) :=
  (List.finRange ν).flatMap fun c =>
    remapPlacedList (copyTargetWire m r ν c) (copyTargetWire_injective m r ν c) prep

theorem tensorPrepPlaced_length (m r ν : ℕ) (prep : List (Placed r Crypto.Gate)) :
    (tensorPrepPlaced m r ν prep).length = ν * prep.length := by
  unfold tensorPrepPlaced
  rw [List.length_flatMap]
  simp [List.map_const', List.sum_replicate, smul_eq_mul]

/-- `ν`-copy shared-control layer-action circuit on `m + ν * r` qubits: applies `action` on
shared control `[0 .. m)` and each target block `[m + c * r .. m + (c + 1) * r)`. -/
@[expose] def tensorCtrlActionPlaced (m r ν : ℕ) (action : List (Placed (m + r) Crypto.Gate)) :
    List (Placed (m + ν * r) Crypto.Gate) :=
  (List.finRange ν).flatMap fun c =>
    remapPlacedList (copyCtrlWire m r ν c) (copyCtrlWire_injective m r ν c) action

theorem tensorCtrlActionPlaced_length (m r ν : ℕ) (action : List (Placed (m + r) Crypto.Gate)) :
    (tensorCtrlActionPlaced m r ν action).length = ν * action.length := by
  unfold tensorCtrlActionPlaced
  rw [List.length_flatMap]
  simp [List.map_const', List.sum_replicate, smul_eq_mul]

/-- Complete `ν`-copy tensor-product HSP episode circuit:
`tensorPrepPlaced` (`ν` copies) → `H^{⊗ m}` → `tensorCtrlActionPlaced` (`ν` copies) → `H^{⊗ m}`. -/
@[expose] def tensorHSPEpisodePlaced (m r ν : ℕ)
    (prep : List (Placed r Crypto.Gate))
    (action : List (Placed (m + r) Crypto.Gate)) :
    List (Placed (m + ν * r) Crypto.Gate) :=
  stabHSPEpisodePlaced m (ν * r)
    (tensorPrepPlaced m r ν prep)
    (tensorCtrlActionPlaced m r ν action)

theorem tensorHSPEpisodePlaced_length (m r ν : ℕ)
    (prep : List (Placed r Crypto.Gate))
    (action : List (Placed (m + r) Crypto.Gate)) :
    (tensorHSPEpisodePlaced m r ν prep action).length =
      2 * m + ν * prep.length + ν * action.length := by
  unfold tensorHSPEpisodePlaced stabHSPEpisodePlaced hadamardLowPlaced
  simp only [List.length_append, List.length_map, List.length_finRange,
    tensorPrepPlaced_length, tensorCtrlActionPlaced_length]
  ring

/-! ## 2. Telescoping Tensor-Product L2 Error Bound (`‖ψ^{⊗ ν} - φ^{⊗ ν}‖₂ ≤ ν * ‖ψ - φ‖₂`) -/

/-- L2 norm on any finite type `X`. -/
@[expose] noncomputable def l2Norm {X : Type} [Fintype X] (ψ : X → ℂ) : ℝ :=
  Real.sqrt (∑ x : X, Complex.normSq (ψ x))

lemma l2Norm_nonneg {X : Type} [Fintype X] (ψ : X → ℂ) : 0 ≤ l2Norm ψ :=
  Real.sqrt_nonneg _

lemma l2Norm_eq_ketNorm {r : ℕ} (ψ : Ket r) : l2Norm ψ = ketNorm ψ := by
  unfold l2Norm ketNorm
  congr 1
  exact Finset.sum_congr rfl fun x _ => Complex.normSq_eq_norm_sq _

private lemma l2Norm_add_le {X : Type} [Fintype X] (a b : X → ℂ) :
    l2Norm (a + b) ≤ l2Norm a + l2Norm b := by
  have ha : 0 ≤ l2Norm a := l2Norm_nonneg a
  have hb : 0 ≤ l2Norm b := l2Norm_nonneg b
  have hsq : ∑ x : X, Complex.normSq (a x + b x) ≤ (l2Norm a + l2Norm b) ^ 2 := by
    have hcs : ∑ x : X, Real.sqrt (Complex.normSq (a x)) * Real.sqrt (Complex.normSq (b x)) ≤
        l2Norm a * l2Norm b := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun x : X => Real.sqrt (Complex.normSq (a x)))
        (fun x : X => Real.sqrt (Complex.normSq (b x)))
      have ha2 : ∑ x : X, (Real.sqrt (Complex.normSq (a x))) ^ 2 = ∑ x : X, Complex.normSq (a x) :=
        Finset.sum_congr rfl fun x _ => Real.sq_sqrt (Complex.normSq_nonneg _)
      have hb2 : ∑ x : X, (Real.sqrt (Complex.normSq (b x))) ^ 2 = ∑ x : X, Complex.normSq (b x) :=
        Finset.sum_congr rfl fun x _ => Real.sq_sqrt (Complex.normSq_nonneg _)
      rw [ha2, hb2] at h
      have hsqrt := Real.sqrt_le_sqrt h
      rw [Real.sqrt_sq (Finset.sum_nonneg fun x _ => by positivity),
          Real.sqrt_mul (Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _)] at hsqrt
      exact hsqrt
    have hpt : ∀ x : X, Complex.normSq (a x + b x) ≤
        Complex.normSq (a x) + 2 * (Real.sqrt (Complex.normSq (a x)) * Real.sqrt (Complex.normSq (b x))) +
        Complex.normSq (b x) := fun x => by
      have htri : ‖a x + b x‖ ≤ ‖a x‖ + ‖b x‖ := norm_add_le (a x) (b x)
      have hsq' : ‖a x + b x‖ ^ 2 ≤ (‖a x‖ + ‖b x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hns : ∀ z : ℂ, Complex.normSq z = ‖z‖ ^ 2 := fun z => by
        rw [Complex.normSq_eq_norm_sq]
      simp only [hns, Real.sqrt_sq (norm_nonneg _)]
      linarith
    calc ∑ x : X, Complex.normSq (a x + b x)
        ≤ ∑ x : X, (Complex.normSq (a x) +
            2 * (Real.sqrt (Complex.normSq (a x)) * Real.sqrt (Complex.normSq (b x))) +
            Complex.normSq (b x)) := Finset.sum_le_sum fun x _ => hpt x
      _ = (∑ x : X, Complex.normSq (a x)) +
            2 * (∑ x : X, Real.sqrt (Complex.normSq (a x)) * Real.sqrt (Complex.normSq (b x))) +
            (∑ x : X, Complex.normSq (b x)) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (l2Norm a) ^ 2 + 2 * (l2Norm a * l2Norm b) + (l2Norm b) ^ 2 := by
          have ha_sq : (l2Norm a) ^ 2 = ∑ x : X, Complex.normSq (a x) :=
            Real.sq_sqrt (Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _)
          have hb_sq : (l2Norm b) ^ 2 = ∑ x : X, Complex.normSq (b x) :=
            Real.sq_sqrt (Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _)
          linarith
      _ = (l2Norm a + l2Norm b) ^ 2 := by ring
  calc l2Norm (a + b) = Real.sqrt (∑ x : X, Complex.normSq (a x + b x)) := rfl
    _ ≤ Real.sqrt ((l2Norm a + l2Norm b) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = l2Norm a + l2Norm b := Real.sqrt_sq (by linarith)

private lemma l2Norm_prod {X Y : Type} [Fintype X] [Fintype Y] (p : X → ℂ) (q : Y → ℂ) :
    l2Norm (fun xy : X × Y => p xy.1 * q xy.2) = l2Norm p * l2Norm q := by
  unfold l2Norm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.normSq_mul]

/-- **Telescoping `ν`-Copy Tensor-Product L2 Error Bound**:
For ANY finite type `X`, if `‖ψ‖₂ ≤ 1`, `‖φ‖₂ ≤ 1`, and `‖ψ - φ‖₂ ≤ ε`, then
`‖tensorState ψ ν - tensorState φ ν‖₂ ≤ ν * ε`! -/
theorem l2Norm_tensorState_sub_le {X : Type} [Fintype X] (ψ φ : X → ℂ) (ε : ℝ)
    (hψ : l2Norm ψ ≤ 1) (hφ : l2Norm φ ≤ 1) (hsub : l2Norm (ψ - φ) ≤ ε) :
    ∀ ν : ℕ, l2Norm (tensorState ψ ν - tensorState φ ν) ≤ (ν : ℝ) * ε := by
  have hε : 0 ≤ ε := le_trans (l2Norm_nonneg _) hsub
  have hnorm_pow : ∀ (ξ : X → ℂ), l2Norm ξ ≤ 1 → ∀ ν : ℕ, l2Norm (tensorState ξ ν) ≤ 1 := by
    intro ξ hξ ν
    induction ν with
    | zero =>
      simp [l2Norm, tensorState]
    | succ k ih =>
      have hprod : l2Norm (tensorState ξ (k + 1)) = l2Norm ξ * l2Norm (tensorState ξ k) := by
        rw [← l2Norm_prod ξ (tensorState ξ k)]
        unfold l2Norm
        congr 1
        refine Fintype.sum_equiv (Fin.consEquiv fun _ => X).symm _ _ fun f => ?_
        simp [tensorState, Fin.prod_univ_succ, Fin.tail]
      rw [hprod]
      nlinarith [l2Norm_nonneg ξ, l2Norm_nonneg (tensorState ξ k)]
  intro ν
  induction ν with
  | zero =>
    have h0 : tensorState ψ 0 - tensorState φ 0 = 0 := by funext f; simp [tensorState]
    rw [h0]; simp [l2Norm]
  | succ k ih =>
    have hcast : l2Norm (tensorState ψ (k + 1) - tensorState φ (k + 1)) =
        l2Norm (fun p : X × (Fin k → X) =>
          ψ p.1 * tensorState ψ k p.2 - φ p.1 * tensorState φ k p.2) := by
      unfold l2Norm
      congr 1
      refine Fintype.sum_equiv (Fin.consEquiv fun _ => X).symm _ _ fun f => ?_
      simp [tensorState, Fin.prod_univ_succ, Pi.sub_apply, Fin.tail]
    rw [hcast]
    have hsplit : (fun p : X × (Fin k → X) =>
          ψ p.1 * tensorState ψ k p.2 - φ p.1 * tensorState φ k p.2) =
        (fun p : X × (Fin k → X) => (ψ - φ) p.1 * tensorState ψ k p.2) +
        (fun p : X × (Fin k → X) => φ p.1 * (tensorState ψ k - tensorState φ k) p.2) := by
      funext p; simp [Pi.add_apply, Pi.sub_apply]; ring
    rw [hsplit]
    have htri := l2Norm_add_le
      (fun p : X × (Fin k → X) => (ψ - φ) p.1 * tensorState ψ k p.2)
      (fun p : X × (Fin k → X) => φ p.1 * (tensorState ψ k - tensorState φ k) p.2)
    rw [l2Norm_prod, l2Norm_prod] at htri
    have h1 := hnorm_pow ψ hψ k
    have h2 : l2Norm (ψ - φ) * l2Norm (tensorState ψ k) ≤ ε * 1 :=
      mul_le_mul hsub h1 (l2Norm_nonneg _) hε
    have h3 : l2Norm φ * l2Norm (tensorState ψ k - tensorState φ k) ≤ 1 * ((k : ℝ) * ε) :=
      mul_le_mul hφ ih (l2Norm_nonneg _) zero_le_one
    push_cast
    linarith

/-- At `ν = 8` copies and per-copy error `≤ 2^(-36)` (from `ketNorm_idealKleinPrepOp_klein_le_2m36`),
the 8-copy tensor preparation error is `≤ 2^(-33) ≤ 2^(-15)`! -/
theorem tensor8_prep_err_le_2m33 {r : ℕ} (ψ φ : Ket r)
    (hψ : ketNorm ψ ≤ 1) (hφ : ketNorm φ ≤ 1)
    (hsub : ketNorm (ψ - φ) ≤ (2 : ℝ) ^ (-36 : ℤ)) :
    l2Norm (tensorState ψ 8 - tensorState φ 8) ≤ (2 : ℝ) ^ (-33 : ℤ) := by
  rw [← l2Norm_eq_ketNorm] at hψ hφ hsub
  have h := l2Norm_tensorState_sub_le ψ φ ((2 : ℝ) ^ (-36 : ℤ)) hψ hφ hsub 8
  have hnum : ((8 : ℕ) : ℝ) * (2 : ℝ) ^ (-36 : ℤ) = (2 : ℝ) ^ (-33 : ℤ) := by norm_num
  linarith

/-! ## 3. Concrete `ν = 8` Qubit & Gate Counts for ML-KEM-512 / 768 / 1024 -/

/-- Concrete `ν = 8` episode qubit bound for ML-KEM-512 (`u = 5, m = 3200`): `< 2^24`. -/
theorem mlkem512_tensor8_qubits_lt :
    3200 + 8 * ctrlActionRegWires 5 256 15 0 < 2 ^ 24 := by
  decide

/-- Concrete `ν = 8` episode qubit bound for ML-KEM-768 (`u = 7, m = 6272`): `< 2^25`. -/
theorem mlkem768_tensor8_qubits_lt :
    6272 + 8 * ctrlActionRegWires 7 256 15 0 < 2 ^ 25 := by
  decide

/-- Concrete `ν = 8` episode qubit bound for ML-KEM-1024 (`u = 9, m = 10368`): `< 2^26`. -/
theorem mlkem1024_tensor8_qubits_lt :
    10368 + 8 * ctrlActionRegWires 9 256 15 0 < 2 ^ 26 := by
  decide

/-- Concrete `ν = 8` gate-count upper bound for ML-KEM-512 (`< 2^87` gates/episode). -/
theorem mlkem512_tensor8_gates_lt (prepLen actLen : ℕ)
    (hprep : prepLen < 2 ^ 82) (hact : actLen < 2 ^ 82) :
    2 * 3200 + 8 * prepLen + 8 * actLen < 2 ^ 87 := by
  have h1 : 2 ^ 87 = 32 * 2 ^ 82 := by norm_num
  have h2 : 2 * 3200 < 2 ^ 82 := by norm_num
  linarith

/-- Concrete `ν = 8` gate-count upper bound for ML-KEM-768 (`< 2^89` gates/episode). -/
theorem mlkem768_tensor8_gates_lt (prepLen actLen : ℕ)
    (hprep : prepLen < 2 ^ 84) (hact : actLen < 2 ^ 84) :
    2 * 6272 + 8 * prepLen + 8 * actLen < 2 ^ 89 := by
  have h1 : 2 ^ 89 = 32 * 2 ^ 84 := by norm_num
  have h2 : 2 * 6272 < 2 ^ 84 := by norm_num
  linarith

/-- Concrete `ν = 8` gate-count upper bound for ML-KEM-1024 (`< 2^90` gates/episode). -/
theorem mlkem1024_tensor8_gates_lt (prepLen actLen : ℕ)
    (hprep : prepLen < 2 ^ 85) (hact : actLen < 2 ^ 85) :
    2 * 10368 + 8 * prepLen + 8 * actLen < 2 ^ 90 := by
  have h1 : 2 ^ 90 = 32 * 2 ^ 85 := by norm_num
  have h2 : 2 * 10368 < 2 ^ 85 := by norm_num
  linarith

end QL.MLKEMn256

end
