/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectStage2Prep
public import QL.MLKEMn256.MLKEM768And1024LayerRecovery

/-!
# Stage 2a End-to-End Composition, `ν = 8` `ApproxHides ≤ 1/256`, and Approximate-Hiding Layer Recovery

Completes the Stage 2a composition and upgrades the ML-KEM-512 / 768 / 1024 single-layer
full-span recovery theorems (`≥ 1 - 1 / 1024`) from exact orthogonality (`ε_orth = 0`) to
any approximate hiding overlap **`ε_orth ≤ 1 / 256`**:

1. **`approxHides_gaussBallKet_pow8`**: `ν = 8` independent copies of any `1 / 2`-hiding
   `gaussBallKet` satisfy `ApproxHides (tensorRep (mlkemBitVecRep u n k hk) 8) H (1 / 256)`.
2. **`ketNorm_kannanLoadedPushforward_sub_le`**: composing `loadedPushforwardPlaced` with any
   coordinate state-prep state `ψ_approx` within `ε` of `ψ_coord_embedded` produces a lattice
   state within **`ε`** (zero L2 error blowup!) of the exact unentangled Kannan lattice
   superposition `∑ v, ψ_coord v |0, 0, B_K · v mod 2^15, 0, 0⟩`. In particular, with `j = 56`
   `idealKleinPrepOp` (`ketNorm_idealKleinPrepOp_klein_le_2m36`), the composed L2 error is
   **`≤ 2^(-36)`**!
3. **`loadedPushforwardPlaced_length_lt_512` / `_768` / `_1024`**: exact native `{X, CNOT, CCX}`
   gate-count bounds for the loaded Kannan pushforward (`< 2^36` / `< 2^37` / `< 2^38`).
4. **`val_mlkem512Layer_full_span_approx_ge`**, **`val_mlkem768Layer_full_span_approx_ge`**,
   **`val_mlkem1024Layer_full_span_approx_ge`**: generalizes all three `≥ 1 - 1 / 1024`
   single-layer full-span recovery theorems to any **`ε_orth ≤ 1 / 256`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. `ν = 8` Amplification of `1/2`-Hiding `gaussBallKet` to `ε_orth = 1 / 256` -/

/-- `ν = 8` tensor copies of a `1/2`-hiding `gaussBallKet` satisfy
`ApproxHides (tensorRep (mlkemBitVecRep u n k hk) 8) H (1 / 256)`. -/
theorem approxHides_gaussBallKet_pow8 (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (H : Subgroup (MLKEMUnitaryGroup u n k))
    (S : Finset (Fin u → Negacyclic ℤ n)) (w : (Fin u → Negacyclic ℤ n) → ℝ)
    (hw_nonneg : ∀ v ∈ S, 0 ≤ w v)
    (hZ : 0 < ∑ y : BitVec (ctrlActionRegWires u n k 0), gaussBallRaw u n k S w y ^ 2)
    (hlift : ∀ h ∈ H, ∃ φ : Equiv.Perm (Fin u → Negacyclic ℤ n),
      (∀ v, φ v ∈ S ↔ v ∈ S) ∧ (∀ v ∈ S, w (φ v) = w v) ∧
      (∀ v, modVec2pK u n k (φ v) = h.1.1 *ᵥ modVec2pK u n k v))
    (hsep : ∀ g : MLKEMUnitaryGroup u n k, g ∉ H →
      (1 : ℝ) ≤ ∑ z : BitVec (ctrlActionRegWires u n k 0),
        (gaussBallAmp u n k S w z -
          gaussBallAmp u n k S w (mlkemRegEquiv u n k hk g⁻¹ z)) ^ 2) :
    ApproxHides (tensorRep (mlkemBitVecRep u n k hk) 8) H (1 / 256 : ℝ)
      (tensorState (gaussBallKet u n k S w) 8) := by
  have h1 := approxHides_gaussBallKet u n k hk H S w (1 / 2 : ℝ) hw_nonneg hZ hlift
    (fun g hg => by have := hsep g hg; linarith)
  have hpow := approxHides_pow (mlkemBitVecRep u n k hk) H (1 - 1 / 2 : ℝ)
    (gaussBallKet u n k S w) h1 8
  have hnum : ((1 : ℝ) - 1 / 2) ^ 8 = (1 / 256 : ℝ) := by norm_num
  rwa [hnum] at hpow

/-! ## 2. Composed Stage 2a Pushforward Error Preservation (`≤ ε`, hence `≤ 2^(-36)` at `j = 56`) -/

/-- Applying `loadedPushforwardPlaced` (for Kannan `B_K, B_K⁻¹` mod `2^15`) to any approximate
coordinate state `ψ_approx` within `ε` of `∑ v, ψ_coord v • |0, 0, v, 0, 0⟩` yields a state
within **`ε`** of the exact unentangled lattice superposition
`∑ v, ψ_coord v • |0, 0, B_K · v mod 2^15, 0, 0⟩`! -/
theorem ketNorm_kannanLoadedPushforward_sub_le (d : ℕ)
    (A : Matrix (Fin d) (Fin d) (Negacyclic (ZMod (2 ^ 15)) 256))
    (t : Fin d → Negacyclic (ZMod (2 ^ 15)) 256)
    (ψ_coord : BitVec ((2 * d + 1) * 256 * 15) → ℂ)
    (ψ_approx : BitVec (inPlaceTotalWires (2 * d + 1) 256 15) → ℂ)
    (ε : ℝ)
    (hnear :
      let zero_aux : BitVec ((2 * d + 1) * 256 * 15 + matVecAncWires (2 * d + 1) 256 15) :=
        glue 0#((2 * d + 1) * 256 * 15) 0#(matVecAncWires (2 * d + 1) 256 15)
      let ψ_in : BitVec (inPlaceTotalWires (2 * d + 1) 256 15) → ℂ :=
        ∑ v : BitVec ((2 * d + 1) * 256 * 15), ψ_coord v •
          basisKet (glue 0#((2 * d + 1) * (2 * d + 1) * 256 * 15)
            (glue 0#((2 * d + 1) * (2 * d + 1) * 256 * 15) (glue v zero_aux)))
      ketNorm (ψ_approx - ψ_in) ≤ ε) :
    let M := encodeMat (2 * d + 1) 256 15 (kannanMatMod2pK d 256 15 3329 A t)
    let M_inv := encodeMat (2 * d + 1) 256 15 (kannanMatInvMod2pK d 256 15 qInv2p15 A t)
    let zero_aux : BitVec ((2 * d + 1) * 256 * 15 + matVecAncWires (2 * d + 1) 256 15) :=
      glue 0#((2 * d + 1) * 256 * 15) 0#(matVecAncWires (2 * d + 1) 256 15)
    let ψ_out : BitVec (inPlaceTotalWires (2 * d + 1) 256 15) → ℂ :=
      ∑ v : BitVec ((2 * d + 1) * 256 * 15), ψ_coord v •
        basisKet (glue 0#((2 * d + 1) * (2 * d + 1) * 256 * 15)
          (glue 0#((2 * d + 1) * (2 * d + 1) * 256 * 15)
            (glue (matVecBitVec (2 * d + 1) 256 15 M v) zero_aux)))
    ketNorm (circuitOperator (loadedPushforwardPlaced (2 * d + 1) 256 15 (by omega) M M_inv) *ᵥ
        ψ_approx - ψ_out) ≤ ε := by
  intro M M_inv zero_aux ψ_out
  let ψ_in : BitVec (inPlaceTotalWires (2 * d + 1) 256 15) → ℂ :=
    ∑ v : BitVec ((2 * d + 1) * 256 * 15), ψ_coord v •
      basisKet (glue 0#((2 * d + 1) * (2 * d + 1) * 256 * 15)
        (glue 0#((2 * d + 1) * (2 * d + 1) * 256 * 15) (glue v zero_aux)))
  have hpush : circuitOperator (loadedPushforwardPlaced (2 * d + 1) 256 15 (by omega) M M_inv) *ᵥ
      ψ_in = ψ_out :=
    circuitOperator_kannanLoadedPushforward_2p15 d A t ψ_coord
  rw [← hpush, ketNorm_unitary_mulVec_sub _
    (circuitOperator_loadedPushforwardPlaced_unitary (2 * d + 1) 256 15 (by omega) M M_inv)]
  exact hnear

/-! ## 3. Native Gate-Count Bounds for Loaded Kannan Pushforward (ML-KEM-512 / 768 / 1024) -/

private lemma loadedPushforwardPlaced_length_le (u n k : ℕ) (hk : 1 ≤ k)
    (M M_inv : BitVec (u * u * n * k)) :
    (loadedPushforwardPlaced u n k hk M M_inv).length ≤
      (inPlaceUnitaryActionSLP u n k hk).length + 4 * (u * u * n * k) := by
  unfold loadedPushforwardPlaced
  have h1 : (boolSLPToPlaced (loadedPushforwardSLP u n k hk M M_inv)).length =
      (loadedPushforwardSLP u n k hk M M_inv).length := by
    simp [boolSLPToPlaced]
  rw [h1]
  exact loadedPushforwardSLP_length_le u n k hk M M_inv

/-- ML-KEM-512 (`u = 5`) loaded Kannan pushforward gate count: **`< 2^36`** native gates. -/
theorem loadedPushforwardPlaced_length_lt_512
    (M M_inv : BitVec (5 * 5 * 256 * 15)) :
    (loadedPushforwardPlaced 5 256 15 (by omega) M M_inv).length < 2 ^ 36 := by
  have h1 := loadedPushforwardPlaced_length_le 5 256 15 (by omega) M M_inv
  have h2 := inPlaceUnitaryActionOracle_length_le 5 256 15 (by omega)
  have h3 : (inPlaceUnitaryActionOracle 5 256 15 (by omega)).length =
      (inPlaceUnitaryActionSLP 5 256 15 (by omega)).length := by
    simp [inPlaceUnitaryActionOracle, boolSLPToPlaced]
  rw [h3] at h2
  have hnum : (2 * (5 * (2 * (5 * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) +
      5 * 256 * 15)) + 256 * 15)) + 3 * (5 * 256 * 15)) + 4 * (5 * 5 * 256 * 15) < 2 ^ 36 := by
    norm_num
  omega

/-- ML-KEM-768 (`u = 7`) loaded Kannan pushforward gate count: **`< 2^37`** native gates. -/
theorem loadedPushforwardPlaced_length_lt_768
    (M M_inv : BitVec (7 * 7 * 256 * 15)) :
    (loadedPushforwardPlaced 7 256 15 (by omega) M M_inv).length < 2 ^ 37 := by
  have h1 := loadedPushforwardPlaced_length_le 7 256 15 (by omega) M M_inv
  have h2 := inPlaceUnitaryActionOracle_length_le 7 256 15 (by omega)
  have h3 : (inPlaceUnitaryActionOracle 7 256 15 (by omega)).length =
      (inPlaceUnitaryActionSLP 7 256 15 (by omega)).length := by
    simp [inPlaceUnitaryActionOracle, boolSLPToPlaced]
  rw [h3] at h2
  have hnum : (2 * (7 * (2 * (7 * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) +
      7 * 256 * 15)) + 256 * 15)) + 3 * (7 * 256 * 15)) + 4 * (7 * 7 * 256 * 15) < 2 ^ 37 := by
    norm_num
  omega

/-- ML-KEM-1024 (`u = 9`) loaded Kannan pushforward gate count: **`< 2^38`** native gates. -/
theorem loadedPushforwardPlaced_length_lt_1024
    (M M_inv : BitVec (9 * 9 * 256 * 15)) :
    (loadedPushforwardPlaced 9 256 15 (by omega) M M_inv).length < 2 ^ 38 := by
  have h1 := loadedPushforwardPlaced_length_le 9 256 15 (by omega) M M_inv
  have h2 := inPlaceUnitaryActionOracle_length_le 9 256 15 (by omega)
  have h3 : (inPlaceUnitaryActionOracle 9 256 15 (by omega)).length =
      (inPlaceUnitaryActionSLP 9 256 15 (by omega)).length := by
    simp [inPlaceUnitaryActionOracle, boolSLPToPlaced]
  rw [h3] at h2
  have hnum : (2 * (9 * (2 * (9 * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) +
      9 * 256 * 15)) + 256 * 15)) + 3 * (9 * 256 * 15)) + 4 * (9 * 9 * 256 * 15) < 2 ^ 38 := by
    norm_num
  omega

/-! ## 4. Approximate-Hiding (`ε_orth ≤ 1 / 256`) Full-Span Recovery for ML-KEM-512 / 768 / 1024 -/

/-- **ML-KEM-512 Approximate-Hiding Single-Layer Full-Span Recovery (`≥ 1 - 1 / 1024`)**:
generalizes `val_mlkem512Layer_full_span_ge` from `ε_orth = 0` to any `0 ≤ ε_orth ≤ 1 / 256`! -/
theorem val_mlkem512Layer_full_span_approx_ge (m_in : ℕ)
    (j : ℕ) (hj : 1 ≤ j)
    (K_full : Subgroup (MLKEMUnitaryGroup 5 (2 * 128) 15))
    (hser : unitarySeries (MLKEMUnitaryRing 5 (2 * 128) 15) (j + 1) ≤ K_full)
    (ψ_core : Ket (5 * 256 * 15))
    (ε_orth : ℝ) (hε0 : 0 ≤ ε_orth) (hε : ε_orth ≤ 1 / 256)
    (happrox : ApproxHides (mlkemBitVecRep 5 256 15 (by decide)) K_full ε_orth
      (embedStateZeroAnc 5 256 15 0 ψ_core))
    (angleSLPs : Fin (1280 * 15) → List (BoolGate mlkem512EpisodeQubits))
    (angleWires : Fin 56 → Fin mlkem512EpisodeQubits)
    (targs : Fin (1280 * 15) → Fin mlkem512EpisodeQubits)
    (hdisj : ∀ round : Fin (1280 * 15), ∀ bit : Fin 56, angleWires bit ≠ targs round)
    (hnear : ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ
        Ket.zero mlkem512EpisodeQubits -
        (fun w : BitVec mlkem512EpisodeQubits =>
          if lowBits (5 * 5 * 128) (ctrlActionRegWires 5 256 15 0) w = 0#(5 * 5 * 128) then
            embedStateZeroAnc 5 256 15 0 ψ_core
              (highBits (5 * 5 * 128) (ctrlActionRegWires 5 256 15 0) w)
          else 0)) ≤ (2 : ℝ) ^ (-36 : ℤ))
    (bits : Fin m_in → Crypto.Word)
    (ep0 : Fin mlkem512EpisodeQubits → Crypto.Word)
    (bank0 : Fin (((5 * 5 * 128) * 28) * (5 * 5 * 128)) → Crypto.Word) :
    (1 : ℝ) - 1 / 1024 ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((sampleBankBlocksStmt m_in ((5 * 5 * 128) * 28) (5 * 5 * 128) mlkem512EpisodeQubits 28
          (by unfold mlkem512EpisodeQubits; omega)
          (compilePlacedEpisode (R := [.data (.vec m_in .one)]) mlkem512EpisodeQubits
            (by unfold mlkem512EpisodeQubits; omega)
            (mlkem512HighPrecEpisodePlaced j hj angleSLPs angleWires targs hdisj))
          0 (5 * 5 * 128) (by rw [Nat.zero_add])).den (bits, ()) (ep0, bank0, ())) []).map
        fun res =>
          if xorSpan (bankRows res.1.2.1 ((5 * 5 * 128) * 28) le_rfl) =
            xorOrth (Finset.univ.filter fun x : BitVec (5 * 5 * 128) =>
              mlkemLayerProdElem 5 j hj x ∈ K_full)
          then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  let H_j : Finset (BitVec (5 * 5 * 128)) :=
    Finset.univ.filter fun x => mlkemLayerProdElem 5 j hj x ∈ K_full
  have hH_orth : IsXorSubgroup (xorOrth H_j) := xorOrth_isXorSubgroup H_j
  let ep := compilePlacedEpisode (R := [.data (.vec m_in .one)]) mlkem512EpisodeQubits
    (by unfold mlkem512EpisodeQubits; omega)
    (mlkem512HighPrecEpisodePlaced j hj angleSLPs angleWires targs hdisj)
  have hmem_ge : ∀ ep',
      (1 : ℝ) - 2 * ((2 : ℝ) ^ (-36 : ℤ) + ((1280 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52) ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (ep.den (bits, ()) (ep', ())) []).map
          fun res => if epHeadBV (by unfold mlkem512EpisodeQubits; omega) res.1.1 ∈ xorOrth H_j
            then (1 : ℝ) else 0) (Ket.zero 0) := fun ep' =>
    val_mlkemCayleyLayerEpisode_mem_ge (R := [.data (.vec m_in .one)])
      5 j 1280 15 56 52 (by norm_num) hj K_full hser ψ_core ε_orth happrox
      angleSLPs angleWires targs hdisj ((2 : ℝ) ^ (-36 : ℤ)) hnear (bits, ()) ep'
  have hfresh_p : ∀ ep' (K_cur : Finset (BitVec 3200)),
      IsXorSubgroup K_cur → K_cur ⊆ xorOrth H_j → K_cur ≠ xorOrth H_j →
      (49 : ℝ) / 100 ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (ep.den (bits, ()) (ep', ())) []).map
          fun res => if epHeadBV (by unfold mlkem512EpisodeQubits; omega) res.1.1 ∈ xorOrth H_j \ K_cur
            then (1 : ℝ) else 0) (Ket.zero 0) := by
    intro ep' K_cur hK_cur hK_sub hK_ne
    have hval := val_mlkemCayleyLayerEpisode_approx_ge (R := [.data (.vec m_in .one)])
      5 j 1280 15 56 52 (by norm_num) hj K_full hser ψ_core ε_orth hε0 happrox
      K_cur hK_cur hK_sub hK_ne angleSLPs angleWires targs hdisj ((2 : ℝ) ^ (-36 : ℤ)) hnear
      (bits, ()) ep'
    have hnum : (49 : ℝ) / 100 ≤
        (1 : ℝ) / 2 - ε_orth - 2 * ((2 : ℝ) ^ (-36 : ℤ) + ((1280 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52) := by
      have h1 : (49 : ℝ) / 100 ≤
          (1 : ℝ) / 2 - (1 / 256 : ℝ) - 2 * ((2 : ℝ) ^ (-36 : ℤ) + ((1280 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52) := by
        norm_num
      linarith
    exact hnum.trans hval
  have hfull := val_sampleBankFull_eq_xorOrth_approx m_in (5 * 5 * 128) mlkem512EpisodeQubits 28
    (by unfold mlkem512EpisodeQubits; omega) ep bits hH_orth
    ((49 : ℝ) / 100) (2 * ((2 : ℝ) ^ (-36 : ℤ) + ((1280 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52))
    (by norm_num) (by norm_num) (by positivity)
    hmem_ge hfresh_p ep0 bank0
  have hprob : (1 : ℝ) - 1 / 1024 ≤
      (1 : ℝ) - ((5 * 5 * 128 : ℕ) : ℝ) * ((28 : ℝ) * (2 * ((2 : ℝ) ^ (-36 : ℤ) + ((1280 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52)) +
        ((1 : ℝ) - 49 / 100) ^ 28) := by
    norm_num
  dsimp only [ep, H_j] at hfull
  convert hprob.trans hfull
  norm_num

/-- **ML-KEM-768 Approximate-Hiding Single-Layer Full-Span Recovery (`≥ 1 - 1 / 1024`)**:
generalizes `val_mlkem768Layer_full_span_ge` from `ε_orth = 0` to any `0 ≤ ε_orth ≤ 1 / 256`! -/
theorem val_mlkem768Layer_full_span_approx_ge (m_in : ℕ)
    (j : ℕ) (hj : 1 ≤ j)
    (K_full : Subgroup (MLKEMUnitaryGroup 7 (2 * 128) 15))
    (hser : unitarySeries (MLKEMUnitaryRing 7 (2 * 128) 15) (j + 1) ≤ K_full)
    (ψ_core : Ket (7 * 256 * 15))
    (ε_orth : ℝ) (hε0 : 0 ≤ ε_orth) (hε : ε_orth ≤ 1 / 256)
    (happrox : ApproxHides (mlkemBitVecRep 7 256 15 (by decide)) K_full ε_orth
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
      7 j 1792 15 56 52 (by norm_num) hj K_full hser ψ_core ε_orth happrox
      angleSLPs angleWires targs hdisj ((2 : ℝ) ^ (-36 : ℤ)) hnear (bits, ()) ep'
  have hfresh_p : ∀ ep' (K_cur : Finset (BitVec 6272)),
      IsXorSubgroup K_cur → K_cur ⊆ xorOrth H_j → K_cur ≠ xorOrth H_j →
      (49 : ℝ) / 100 ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (ep.den (bits, ()) (ep', ())) []).map
          fun res => if epHeadBV (by unfold mlkem768EpisodeQubits; omega) res.1.1 ∈ xorOrth H_j \ K_cur
            then (1 : ℝ) else 0) (Ket.zero 0) := by
    intro ep' K_cur hK_cur hK_sub hK_ne
    have hval := val_mlkemCayleyLayerEpisode_approx_ge (R := [.data (.vec m_in .one)])
      7 j 1792 15 56 52 (by norm_num) hj K_full hser ψ_core ε_orth hε0 happrox
      K_cur hK_cur hK_sub hK_ne angleSLPs angleWires targs hdisj ((2 : ℝ) ^ (-36 : ℤ)) hnear
      (bits, ()) ep'
    have hnum : (49 : ℝ) / 100 ≤
        (1 : ℝ) / 2 - ε_orth - 2 * ((2 : ℝ) ^ (-36 : ℤ) + ((1792 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52) := by
      have h1 : (49 : ℝ) / 100 ≤
          (1 : ℝ) / 2 - (1 / 256 : ℝ) - 2 * ((2 : ℝ) ^ (-36 : ℤ) + ((1792 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52) := by
        norm_num
      linarith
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

/-- **ML-KEM-1024 Approximate-Hiding Single-Layer Full-Span Recovery (`≥ 1 - 1 / 1024`)**:
generalizes `val_mlkem1024Layer_full_span_ge` from `ε_orth = 0` to any `0 ≤ ε_orth ≤ 1 / 256`! -/
theorem val_mlkem1024Layer_full_span_approx_ge (m_in : ℕ)
    (j : ℕ) (hj : 1 ≤ j)
    (K_full : Subgroup (MLKEMUnitaryGroup 9 (2 * 128) 15))
    (hser : unitarySeries (MLKEMUnitaryRing 9 (2 * 128) 15) (j + 1) ≤ K_full)
    (ψ_core : Ket (9 * 256 * 15))
    (ε_orth : ℝ) (hε0 : 0 ≤ ε_orth) (hε : ε_orth ≤ 1 / 256)
    (happrox : ApproxHides (mlkemBitVecRep 9 256 15 (by decide)) K_full ε_orth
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
      9 j 2304 15 56 52 (by norm_num) hj K_full hser ψ_core ε_orth happrox
      angleSLPs angleWires targs hdisj ((2 : ℝ) ^ (-36 : ℤ)) hnear (bits, ()) ep'
  have hfresh_p : ∀ ep' (K_cur : Finset (BitVec 10368)),
      IsXorSubgroup K_cur → K_cur ⊆ xorOrth H_j → K_cur ≠ xorOrth H_j →
      (49 : ℝ) / 100 ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (ep.den (bits, ()) (ep', ())) []).map
          fun res => if epHeadBV (by unfold mlkem1024EpisodeQubits; omega) res.1.1 ∈ xorOrth H_j \ K_cur
            then (1 : ℝ) else 0) (Ket.zero 0) := by
    intro ep' K_cur hK_cur hK_sub hK_ne
    have hval := val_mlkemCayleyLayerEpisode_approx_ge (R := [.data (.vec m_in .one)])
      9 j 2304 15 56 52 (by norm_num) hj K_full hser ψ_core ε_orth hε0 happrox
      K_cur hK_cur hK_sub hK_ne angleSLPs angleWires targs hdisj ((2 : ℝ) ^ (-36 : ℤ)) hnear
      (bits, ()) ep'
    have hnum : (49 : ℝ) / 100 ≤
        (1 : ℝ) / 2 - ε_orth - 2 * ((2 : ℝ) ^ (-36 : ℤ) + ((2304 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52) := by
      have h1 : (49 : ℝ) / 100 ≤
          (1 : ℝ) / 2 - (1 / 256 : ℝ) - 2 * ((2 : ℝ) ^ (-36 : ℤ) + ((2304 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52) := by
        norm_num
      linarith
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
