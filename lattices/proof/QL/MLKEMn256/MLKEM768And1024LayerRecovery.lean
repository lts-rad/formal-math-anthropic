/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEM512LayerRecovery

/-!
# ML-KEM-768 & ML-KEM-1024 Single-Layer Full-Span Recovery (`≥ 1 - 1 / 1024`, `< 2^84` Gates/Episode)

Extends `MLKEM512LayerRecovery.lean` from ML-KEM-512 (`u = 5, r = 1280`) to both
**ML-KEM-768** (`d = 3, u = 7, r = 1792, b = 15, j_angle = 56, prec = 52`) and
**ML-KEM-1024** (`d = 4, u = 9, r = 2304, b = 15, j_angle = 56, prec = 52`):

1. **ML-KEM-768**:
   - `mlkem768EpisodeQubits = 726,671`
   - `mlkem768HighPrecEpisodePlaced_length_lt`: **`< 2^84`** native `{H, T, X, CNOT, CCX}` gates/episode
   - `val_mlkem768Layer_full_span_ge`: exact full-span recovery across `6272 × 29 = 181,888`
     persistent sample-bank slots with Born-rule probability **`≥ 1 - 1 / 1024`**!
2. **ML-KEM-1024**:
   - `mlkem1024EpisodeQubits = 1,007,759`
   - `mlkem1024HighPrecEpisodePlaced_length_lt`: **`< 2^84`** native `{H, T, X, CNOT, CCX}` gates/episode
   - `val_mlkem1024Layer_full_span_ge`: exact full-span recovery across `10368 × 30 = 311,040`
     persistent sample-bank slots with Born-rule probability **`≥ 1 - 1 / 1024`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. ML-KEM-768 (`u = 7, r = 1792, b = 15, j_angle = 56, prec = 52`) -/

/-- Exact episode skeleton qubit count for ML-KEM-768 (`u = 7, n = 256, k = 15`): `726,671`. -/
@[expose] abbrev mlkem768EpisodeQubits : ℕ :=
  7 * 7 * 128 + ctrlActionRegWires 7 256 15 0

theorem mlkem768EpisodeQubits_eq : mlkem768EpisodeQubits = 726671 := by decide

/-- High-precision unified ML-KEM-768 Cayley-layer HSP episode at `(j_angle = 56, prec = 52)`. -/
@[expose] noncomputable def mlkem768HighPrecEpisodePlaced (j : ℕ) (hj : 1 ≤ j)
    (angleSLPs : Fin (1792 * 15) → List (BoolGate mlkem768EpisodeQubits))
    (angleWires : Fin 56 → Fin mlkem768EpisodeQubits)
    (targs : Fin (1792 * 15) → Fin mlkem768EpisodeQubits)
    (hdisj : ∀ round : Fin (1792 * 15), ∀ bit : Fin 56, angleWires bit ≠ targs round) :
    List (Placed mlkem768EpisodeQubits Crypto.Gate) :=
  mlkemCayleyLayerEpisodePlaced 7 j 1792 15 56 52 hj angleSLPs angleWires targs hdisj

/-- Native `{H, T, X, CNOT, CCX}` gate count of `mlkem768HighPrecEpisodePlaced`: **`< 2^84`**! -/
theorem mlkem768HighPrecEpisodePlaced_length_lt (j : ℕ) (hj : 1 ≤ j)
    (angleSLPs : Fin (1792 * 15) → List (BoolGate mlkem768EpisodeQubits))
    (hL_ang : ∀ round, (angleSLPs round).length ≤ 2 ^ 30)
    (angleWires : Fin 56 → Fin mlkem768EpisodeQubits)
    (targs : Fin (1792 * 15) → Fin mlkem768EpisodeQubits)
    (hdisj : ∀ round : Fin (1792 * 15), ∀ bit : Fin 56, angleWires bit ≠ targs round) :
    (mlkem768HighPrecEpisodePlaced j hj angleSLPs angleWires targs hdisj).length < 2 ^ 84 := by
  unfold mlkem768HighPrecEpisodePlaced mlkemCayleyLayerEpisodePlaced mlkemProdLayerEpisodePlaced
  rw [stabHSPEpisodePlaced_length]
  have hprep := kleinPrepPlaced_length_le angleSLPs hL_ang angleWires targs hdisj 52
  have hsharp : ByBits.sharp 52 56 ≤ 70 := by decide
  have hpow6 : (ByBits.sharp 52 56 + 1) ^ 6 ≤ 71 ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have hk15 : 1 ≤ 15 := by decide
  have hact := mlkemProductLayerActionPlaced_length_le 7 256 15 (7 * 7 * 128) hk15
    (encodeMat 7 256 15 1) (mlkemLayerGenMs 7 j hj) (mlkemLayerGenMadjs 7 j hj)
  have hor := inPlaceUnitaryActionOracle_length_le 7 256 15 hk15
  have hprep_num : (1792 * 15) * (2 * 2 ^ 30 + 56 * (126 * 71 ^ 6 * 193546 + 2)) < 2 ^ 83 := by
    norm_num
  have hprep_le : (kleinPrepPlaced angleSLPs angleWires targs hdisj 52).length ≤
      (1792 * 15) * (2 * 2 ^ 30 + 56 * (126 * 71 ^ 6 * 193546 + 2)) := by
    calc (kleinPrepPlaced angleSLPs angleWires targs hdisj 52).length
        ≤ (1792 * 15) * (2 * 2 ^ 30 + 56 * (126 * (ByBits.sharp 52 56 + 1) ^ 6 * 193546 + 2)) := hprep
      _ ≤ (1792 * 15) * (2 * 2 ^ 30 + 56 * (126 * 71 ^ 6 * 193546 + 2)) := by
          gcongr
  have hact_le : (mlkemProductLayerActionPlaced 7 256 15 (7 * 7 * 128) hk15
      (encodeMat 7 256 15 1) (mlkemLayerGenMs 7 j hj) (mlkemLayerGenMadjs 7 j hj)).length < 2 ^ 70 := by
    have h1 := le_trans hact (Nat.mul_le_mul_left (7 * 7 * 128) (Nat.add_le_add_left hor (8 * (7 * 7 * 256 * 15))))
    omega
  omega

/-- **Full-Span Persistent Sample-Bank Recovery for ML-KEM-768 (`≥ 1 - 1 / 1024`)**:
`m = 6272, s = 29, K = 181,888` persistent slots! -/
theorem val_mlkem768Layer_full_span_ge (m_in : ℕ)
    (j : ℕ) (hj : 1 ≤ j)
    (K_full : Subgroup (MLKEMUnitaryGroup 7 (2 * 128) 15))
    (hser : unitarySeries (MLKEMUnitaryRing 7 (2 * 128) 15) (j + 1) ≤ K_full)
    (ψ_core : Ket (7 * 256 * 15))
    (happrox : ApproxHides (mlkemBitVecRep 7 256 15 (by decide)) K_full 0
      (embedStateZeroAnc 7 256 15 0 ψ_core))
    (angleSLPs : Fin (1792 * 15) → List (BoolGate mlkem768EpisodeQubits))
    (angleWires : Fin 56 → Fin mlkem768EpisodeQubits)
    (targs : Fin (1792 * 15) → Fin mlkem768EpisodeQubits)
    (hdisj : ∀ round : Fin (1792 * 15), ∀ bit : Fin 56, angleWires bit ≠ targs round)
    (hnear : ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ
        Ket.zero mlkem768EpisodeQubits -
        (fun w : BitVec mlkem768EpisodeQubits =>
          if lowBits (7 * 7 * 128) (ctrlActionRegWires 7 256 15 0) w = 0#(7 * 7 * 128) then
            embedStateZeroAnc 7 256 15 0 ψ_core
              (highBits (7 * 7 * 128) (ctrlActionRegWires 7 256 15 0) w)
          else 0)) ≤ (2 : ℝ) ^ (-36 : ℤ))
    (bits : Fin m_in → Crypto.Word)
    (ep0 : Fin mlkem768EpisodeQubits → Crypto.Word)
    (bank0 : Fin (((7 * 7 * 128) * 29) * (7 * 7 * 128)) → Crypto.Word) :
    (1 : ℝ) - 1 / 1024 ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((sampleBankBlocksStmt m_in ((7 * 7 * 128) * 29) (7 * 7 * 128) mlkem768EpisodeQubits 29
          (by unfold mlkem768EpisodeQubits; omega)
          (compilePlacedEpisode (R := [.data (.vec m_in .one)]) mlkem768EpisodeQubits
            (by unfold mlkem768EpisodeQubits; omega)
            (mlkem768HighPrecEpisodePlaced j hj angleSLPs angleWires targs hdisj))
          0 (7 * 7 * 128) (by rw [Nat.zero_add])).den (bits, ()) (ep0, bank0, ())) []).map
        fun res =>
          if xorSpan (bankRows res.1.2.1 ((7 * 7 * 128) * 29) le_rfl) =
            xorOrth (Finset.univ.filter fun x : BitVec (7 * 7 * 128) =>
              mlkemLayerProdElem 7 j hj x ∈ K_full)
          then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  let H_j : Finset (BitVec (7 * 7 * 128)) :=
    Finset.univ.filter fun x => mlkemLayerProdElem 7 j hj x ∈ K_full
  have hH_orth : IsXorSubgroup (xorOrth H_j) := xorOrth_isXorSubgroup H_j
  let ep := compilePlacedEpisode (R := [.data (.vec m_in .one)]) mlkem768EpisodeQubits
    (by unfold mlkem768EpisodeQubits; omega)
    (mlkem768HighPrecEpisodePlaced j hj angleSLPs angleWires targs hdisj)
  have hmem_ge : ∀ ep',
      (1 : ℝ) - 2 * ((2 : ℝ) ^ (-36 : ℤ) + ((1792 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52) ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (ep.den (bits, ()) (ep', ())) []).map
          fun res => if epHeadBV (by unfold mlkem768EpisodeQubits; omega) res.1.1 ∈ xorOrth H_j
            then (1 : ℝ) else 0) (Ket.zero 0) := fun ep' =>
    val_mlkemCayleyLayerEpisode_mem_ge (R := [.data (.vec m_in .one)])
      7 j 1792 15 56 52 (by norm_num) hj K_full hser ψ_core 0 happrox
      angleSLPs angleWires targs hdisj ((2 : ℝ) ^ (-36 : ℤ)) hnear (bits, ()) ep'
  have hfresh_p : ∀ ep' (K_cur : Finset (BitVec (7 * 7 * 128))),
      IsXorSubgroup K_cur → K_cur ⊆ xorOrth H_j → K_cur ≠ xorOrth H_j →
      (49 : ℝ) / 100 ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (ep.den (bits, ()) (ep', ())) []).map
          fun res => if epHeadBV (by unfold mlkem768EpisodeQubits; omega) res.1.1 ∈ xorOrth H_j \ K_cur
            then (1 : ℝ) else 0) (Ket.zero 0) := by
    intro ep' K_cur hK_cur hK_sub hK_ne
    have hval := val_mlkemCayleyLayerEpisode_approx_ge (R := [.data (.vec m_in .one)])
      7 j 1792 15 56 52 (by norm_num) hj K_full hser ψ_core 0 (le_refl 0) happrox
      K_cur hK_cur hK_sub hK_ne angleSLPs angleWires targs hdisj ((2 : ℝ) ^ (-36 : ℤ)) hnear
      (bits, ()) ep'
    have hnum : (49 : ℝ) / 100 ≤
        (1 : ℝ) / 2 - 0 - 2 * ((2 : ℝ) ^ (-36 : ℤ) + ((1792 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52) := by
      norm_num
    exact hnum.trans hval
  have hfull := val_sampleBankFull_eq_xorOrth_approx m_in (7 * 7 * 128) mlkem768EpisodeQubits 29
    (by unfold mlkem768EpisodeQubits; omega) ep bits hH_orth
    ((49 : ℝ) / 100) (2 * ((2 : ℝ) ^ (-36 : ℤ) + ((1792 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52))
    (by norm_num) (by norm_num) (by positivity)
    hmem_ge hfresh_p ep0 bank0
  have hprob : (1 : ℝ) - 1 / 1024 ≤
      (1 : ℝ) - ((7 * 7 * 128 : ℕ) : ℝ) * ((29 : ℝ) * (2 * ((2 : ℝ) ^ (-36 : ℤ) + ((1792 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52)) +
        ((1 : ℝ) - 49 / 100) ^ 29) := by
    norm_num
  dsimp only [ep, H_j] at hfull
  convert hprob.trans hfull
  norm_num

/-! ## 2. ML-KEM-1024 (`u = 9, r = 2304, b = 15, j_angle = 56, prec = 52`) -/

/-- Exact episode skeleton qubit count for ML-KEM-1024 (`u = 9, n = 256, k = 15`): `1,007,759`. -/
@[expose] abbrev mlkem1024EpisodeQubits : ℕ :=
  9 * 9 * 128 + ctrlActionRegWires 9 256 15 0

theorem mlkem1024EpisodeQubits_eq : mlkem1024EpisodeQubits = 1007759 := by decide

/-- High-precision unified ML-KEM-1024 Cayley-layer HSP episode at `(j_angle = 56, prec = 52)`. -/
@[expose] noncomputable def mlkem1024HighPrecEpisodePlaced (j : ℕ) (hj : 1 ≤ j)
    (angleSLPs : Fin (2304 * 15) → List (BoolGate mlkem1024EpisodeQubits))
    (angleWires : Fin 56 → Fin mlkem1024EpisodeQubits)
    (targs : Fin (2304 * 15) → Fin mlkem1024EpisodeQubits)
    (hdisj : ∀ round : Fin (2304 * 15), ∀ bit : Fin 56, angleWires bit ≠ targs round) :
    List (Placed mlkem1024EpisodeQubits Crypto.Gate) :=
  mlkemCayleyLayerEpisodePlaced 9 j 2304 15 56 52 hj angleSLPs angleWires targs hdisj

/-- Native `{H, T, X, CNOT, CCX}` gate count of `mlkem1024HighPrecEpisodePlaced`: **`< 2^84`**! -/
theorem mlkem1024HighPrecEpisodePlaced_length_lt (j : ℕ) (hj : 1 ≤ j)
    (angleSLPs : Fin (2304 * 15) → List (BoolGate mlkem1024EpisodeQubits))
    (hL_ang : ∀ round, (angleSLPs round).length ≤ 2 ^ 30)
    (angleWires : Fin 56 → Fin mlkem1024EpisodeQubits)
    (targs : Fin (2304 * 15) → Fin mlkem1024EpisodeQubits)
    (hdisj : ∀ round : Fin (2304 * 15), ∀ bit : Fin 56, angleWires bit ≠ targs round) :
    (mlkem1024HighPrecEpisodePlaced j hj angleSLPs angleWires targs hdisj).length < 2 ^ 84 := by
  unfold mlkem1024HighPrecEpisodePlaced mlkemCayleyLayerEpisodePlaced mlkemProdLayerEpisodePlaced
  rw [stabHSPEpisodePlaced_length]
  have hprep := kleinPrepPlaced_length_le angleSLPs hL_ang angleWires targs hdisj 52
  have hsharp : ByBits.sharp 52 56 ≤ 70 := by decide
  have hpow6 : (ByBits.sharp 52 56 + 1) ^ 6 ≤ 71 ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have hk15 : 1 ≤ 15 := by decide
  have hact := mlkemProductLayerActionPlaced_length_le 9 256 15 (9 * 9 * 128) hk15
    (encodeMat 9 256 15 1) (mlkemLayerGenMs 9 j hj) (mlkemLayerGenMadjs 9 j hj)
  have hor := inPlaceUnitaryActionOracle_length_le 9 256 15 hk15
  have hprep_num : (2304 * 15) * (2 * 2 ^ 30 + 56 * (126 * 71 ^ 6 * 193546 + 2)) < 2 ^ 83 := by
    norm_num
  have hprep_le : (kleinPrepPlaced angleSLPs angleWires targs hdisj 52).length ≤
      (2304 * 15) * (2 * 2 ^ 30 + 56 * (126 * 71 ^ 6 * 193546 + 2)) := by
    calc (kleinPrepPlaced angleSLPs angleWires targs hdisj 52).length
        ≤ (2304 * 15) * (2 * 2 ^ 30 + 56 * (126 * (ByBits.sharp 52 56 + 1) ^ 6 * 193546 + 2)) := hprep
      _ ≤ (2304 * 15) * (2 * 2 ^ 30 + 56 * (126 * 71 ^ 6 * 193546 + 2)) := by
          gcongr
  have hact_le : (mlkemProductLayerActionPlaced 9 256 15 (9 * 9 * 128) hk15
      (encodeMat 9 256 15 1) (mlkemLayerGenMs 9 j hj) (mlkemLayerGenMadjs 9 j hj)).length < 2 ^ 71 := by
    have h1 := le_trans hact (Nat.mul_le_mul_left (9 * 9 * 128) (Nat.add_le_add_left hor (8 * (9 * 9 * 256 * 15))))
    omega
  omega

/-- **Full-Span Persistent Sample-Bank Recovery for ML-KEM-1024 (`≥ 1 - 1 / 1024`)**:
`m = 10368, s = 30, K = 311,040` persistent slots! -/
theorem val_mlkem1024Layer_full_span_ge (m_in : ℕ)
    (j : ℕ) (hj : 1 ≤ j)
    (K_full : Subgroup (MLKEMUnitaryGroup 9 (2 * 128) 15))
    (hser : unitarySeries (MLKEMUnitaryRing 9 (2 * 128) 15) (j + 1) ≤ K_full)
    (ψ_core : Ket (9 * 256 * 15))
    (happrox : ApproxHides (mlkemBitVecRep 9 256 15 (by decide)) K_full 0
      (embedStateZeroAnc 9 256 15 0 ψ_core))
    (angleSLPs : Fin (2304 * 15) → List (BoolGate mlkem1024EpisodeQubits))
    (angleWires : Fin 56 → Fin mlkem1024EpisodeQubits)
    (targs : Fin (2304 * 15) → Fin mlkem1024EpisodeQubits)
    (hdisj : ∀ round : Fin (2304 * 15), ∀ bit : Fin 56, angleWires bit ≠ targs round)
    (hnear : ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ
        Ket.zero mlkem1024EpisodeQubits -
        (fun w : BitVec mlkem1024EpisodeQubits =>
          if lowBits (9 * 9 * 128) (ctrlActionRegWires 9 256 15 0) w = 0#(9 * 9 * 128) then
            embedStateZeroAnc 9 256 15 0 ψ_core
              (highBits (9 * 9 * 128) (ctrlActionRegWires 9 256 15 0) w)
          else 0)) ≤ (2 : ℝ) ^ (-36 : ℤ))
    (bits : Fin m_in → Crypto.Word)
    (ep0 : Fin mlkem1024EpisodeQubits → Crypto.Word)
    (bank0 : Fin (((9 * 9 * 128) * 30) * (9 * 9 * 128)) → Crypto.Word) :
    (1 : ℝ) - 1 / 1024 ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((sampleBankBlocksStmt m_in ((9 * 9 * 128) * 30) (9 * 9 * 128) mlkem1024EpisodeQubits 30
          (by unfold mlkem1024EpisodeQubits; omega)
          (compilePlacedEpisode (R := [.data (.vec m_in .one)]) mlkem1024EpisodeQubits
            (by unfold mlkem1024EpisodeQubits; omega)
            (mlkem1024HighPrecEpisodePlaced j hj angleSLPs angleWires targs hdisj))
          0 (9 * 9 * 128) (by rw [Nat.zero_add])).den (bits, ()) (ep0, bank0, ())) []).map
        fun res =>
          if xorSpan (bankRows res.1.2.1 ((9 * 9 * 128) * 30) le_rfl) =
            xorOrth (Finset.univ.filter fun x : BitVec (9 * 9 * 128) =>
              mlkemLayerProdElem 9 j hj x ∈ K_full)
          then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  let H_j : Finset (BitVec (9 * 9 * 128)) :=
    Finset.univ.filter fun x => mlkemLayerProdElem 9 j hj x ∈ K_full
  have hH_orth : IsXorSubgroup (xorOrth H_j) := xorOrth_isXorSubgroup H_j
  let ep := compilePlacedEpisode (R := [.data (.vec m_in .one)]) mlkem1024EpisodeQubits
    (by unfold mlkem1024EpisodeQubits; omega)
    (mlkem1024HighPrecEpisodePlaced j hj angleSLPs angleWires targs hdisj)
  have hmem_ge : ∀ ep',
      (1 : ℝ) - 2 * ((2 : ℝ) ^ (-36 : ℤ) + ((2304 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52) ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (ep.den (bits, ()) (ep', ())) []).map
          fun res => if epHeadBV (by unfold mlkem1024EpisodeQubits; omega) res.1.1 ∈ xorOrth H_j
            then (1 : ℝ) else 0) (Ket.zero 0) := fun ep' =>
    val_mlkemCayleyLayerEpisode_mem_ge (R := [.data (.vec m_in .one)])
      9 j 2304 15 56 52 (by norm_num) hj K_full hser ψ_core 0 happrox
      angleSLPs angleWires targs hdisj ((2 : ℝ) ^ (-36 : ℤ)) hnear (bits, ()) ep'
  have hfresh_p : ∀ ep' (K_cur : Finset (BitVec (9 * 9 * 128))),
      IsXorSubgroup K_cur → K_cur ⊆ xorOrth H_j → K_cur ≠ xorOrth H_j →
      (49 : ℝ) / 100 ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (ep.den (bits, ()) (ep', ())) []).map
          fun res => if epHeadBV (by unfold mlkem1024EpisodeQubits; omega) res.1.1 ∈ xorOrth H_j \ K_cur
            then (1 : ℝ) else 0) (Ket.zero 0) := by
    intro ep' K_cur hK_cur hK_sub hK_ne
    have hval := val_mlkemCayleyLayerEpisode_approx_ge (R := [.data (.vec m_in .one)])
      9 j 2304 15 56 52 (by norm_num) hj K_full hser ψ_core 0 (le_refl 0) happrox
      K_cur hK_cur hK_sub hK_ne angleSLPs angleWires targs hdisj ((2 : ℝ) ^ (-36 : ℤ)) hnear
      (bits, ()) ep'
    have hnum : (49 : ℝ) / 100 ≤
        (1 : ℝ) / 2 - 0 - 2 * ((2 : ℝ) ^ (-36 : ℤ) + ((2304 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52) := by
      norm_num
    exact hnum.trans hval
  have hfull := val_sampleBankFull_eq_xorOrth_approx m_in (9 * 9 * 128) mlkem1024EpisodeQubits 30
    (by unfold mlkem1024EpisodeQubits; omega) ep bits hH_orth
    ((49 : ℝ) / 100) (2 * ((2 : ℝ) ^ (-36 : ℤ) + ((2304 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52))
    (by norm_num) (by norm_num) (by positivity)
    hmem_ge hfresh_p ep0 bank0
  have hprob : (1 : ℝ) - 1 / 1024 ≤
      (1 : ℝ) - ((9 * 9 * 128 : ℕ) : ℝ) * ((30 : ℝ) * (2 * ((2 : ℝ) ^ (-36 : ℤ) + ((2304 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52)) +
        ((1 : ℝ) - 49 / 100) ^ 30) := by
    norm_num
  dsimp only [ep, H_j] at hfull
  convert hprob.trans hfull
  norm_num

end QL.MLKEMn256

end
