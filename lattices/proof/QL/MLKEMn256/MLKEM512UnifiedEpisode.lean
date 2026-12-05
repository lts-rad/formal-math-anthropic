/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectApproxLayerEpisode
public import QL.MLKEMn256.MLKEMDirectClassHides
public import QL.MLKEMn256.MLKEMDirectKleinWired

/-!
# Unified ML-KEM-512 Doubling-Tower HSP Episode (`u = 5, r = 1280, b = 15, j = 28, prec = 24`)

Resolves the parameter mismatch between the hiding construction (`u = 2d + 1 = 5`), the
Grover-Rudolph / Klein state-preparation error bound (`r = 1280 ≤ 2304, b = 15, j = 28`),
and the Cayley-layer HSP episode circuit (`mlkemCayleyLayerEpisodePlaced`) into **one
consistent ML-KEM-512 parameter tuple**:

- `d = 2`, `u = 2 * d + 1 = 5`, `n = 256`, `κ = 15`, `m_layer = u^2 * 128 = 3200`
- `r = 5 * 256 = 1280`, `b = 15`, `j_angle = 28`, `prec = 24`
- Total qubits per episode: `N_512 = 3200 + ctrlActionRegWires 5 256 15 0`

Proves:
1. **`mlkem512UnifiedEpisodePlaced_length_lt`**: native `{H, T, X, CNOT, CCX}` gate count
   **`< 2^77`** at the exact unified `(u = 5, r = 1280, b = 15, j = 28, prec = 24)` parameters.
2. **`val_mlkem512UnifiedEpisode_ge`**: combines `ketNorm_idealKleinPrepOp_klein_le_2m10`
   (`δ = 2^(-10)`) with `val_mlkemCayleyLayerEpisode_approx_ge` (`ε_orth = 0` from exact
   `Sieve.Hides`) to prove per-episode Born-rule success probability **`≥ 49 / 100`**
   (with ZERO uninstantiated `δ` or `ε_orth` hypotheses)!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-- Total qubit count for one unified ML-KEM-512 (`u = 5, n = 256, κ = 15`) Cayley-layer episode. -/
abbrev mlkem512EpisodeQubits : ℕ :=
  5 * 5 * 128 + ctrlActionRegWires 5 256 15 0

/-- Unified ML-KEM-512 Cayley-layer HSP episode circuit at `(u = 5, r = 1280, b = 15, j = 28, prec = 24)`. -/
@[expose] noncomputable def mlkem512UnifiedEpisodePlaced (j : ℕ) (hj : 1 ≤ j)
    (angleSLPs : Fin (1280 * 15) → List (BoolGate mlkem512EpisodeQubits))
    (angleWires : Fin 28 → Fin mlkem512EpisodeQubits)
    (targs : Fin (1280 * 15) → Fin mlkem512EpisodeQubits)
    (hdisj : ∀ round : Fin (1280 * 15), ∀ bit : Fin 28, angleWires bit ≠ targs round) :
    List (Placed mlkem512EpisodeQubits Crypto.Gate) :=
  mlkemCayleyLayerEpisodePlaced 5 j 1280 15 28 24 hj angleSLPs angleWires targs hdisj

/-- Native `{H, T, X, CNOT, CCX}` gate count of `mlkem512UnifiedEpisodePlaced`: **`< 2^77`**
at the exact unified `(u = 5, r = 1280, b = 15, j = 28, prec = 24)` parameters! -/
theorem mlkem512UnifiedEpisodePlaced_length_lt (j : ℕ) (hj : 1 ≤ j)
    (angleSLPs : Fin (1280 * 15) → List (BoolGate mlkem512EpisodeQubits))
    (hL_ang : ∀ round, (angleSLPs round).length ≤ 2 ^ 30)
    (angleWires : Fin 28 → Fin mlkem512EpisodeQubits)
    (targs : Fin (1280 * 15) → Fin mlkem512EpisodeQubits)
    (hdisj : ∀ round : Fin (1280 * 15), ∀ bit : Fin 28, angleWires bit ≠ targs round) :
    (mlkem512UnifiedEpisodePlaced j hj angleSLPs angleWires targs hdisj).length < 2 ^ 77 := by
  unfold mlkem512UnifiedEpisodePlaced mlkemCayleyLayerEpisodePlaced mlkemProdLayerEpisodePlaced
  rw [stabHSPEpisodePlaced_length]
  have hprep := kleinPrepPlaced_length_le angleSLPs hL_ang angleWires targs hdisj 24
  have hsharp : ByBits.sharp 24 28 ≤ 35 := by decide
  have hpow6 : (ByBits.sharp 24 28 + 1) ^ 6 ≤ 36 ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have hact := mlkemProductLayerActionPlaced_length_le 5 256 15 (5 * 5 * 128)
    mlkemProdLayerEpisodePlaced._proof_1
    (encodeMat 5 256 15 1) (mlkemLayerGenMs 5 j hj) (mlkemLayerGenMadjs 5 j hj)
  have hor := inPlaceUnitaryActionOracle_length_le 5 256 15 mlkemProdLayerEpisodePlaced._proof_1
  have hprep_num : (1280 * 15) * (2 * 2 ^ 30 + 28 * (126 * 36 ^ 6 * 193546 + 2)) < 2 ^ 76 := by
    norm_num
  have hact_num : (5 * 5 * 128) * (8 * (5 * 5 * 256 * 15) +
      (2 * (5 * (2 * (5 * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) + 5 * 256 * 15)) + 256 * 15)) +
        3 * (5 * 256 * 15))) + 2 * (5 * 5 * 128) < 2 ^ 76 := by
    norm_num
  have hp2 : (kleinPrepPlaced angleSLPs angleWires targs hdisj 24).length < 2 ^ 76 := by nlinarith
  have ha2 : (mlkemProductLayerActionPlaced 5 256 15 (5 * 5 * 128)
      mlkemProdLayerEpisodePlaced._proof_1
      (encodeMat 5 256 15 1) (mlkemLayerGenMs 5 j hj) (mlkemLayerGenMadjs 5 j hj)).length +
      2 * (5 * 5 * 128) < 2 ^ 76 := by omega
  have h277 : 2 ^ 76 + 2 ^ 76 = 2 ^ 77 := by norm_num
  omega

/-- **Unified ML-KEM-512 Per-Episode Born-Rule Theorem (`≥ 49/100`, `< 2^77` Native Gates)**:
Discharges both `hnear ≤ 2^(-10)` (via `ketNorm_idealKleinPrepOp_klein_le_2m10` at `r = 1280,
b = 15, j = 28`) and `ε_orth = 0` (from exact `ApproxHides ... 0`), yielding Born-rule probability
**`≥ 49 / 100`** of sampling a fresh vector in `xorOrth H_j \ K_cur`! -/
theorem val_mlkem512UnifiedEpisode_ge {R : Lang.Ctx}
    (j : ℕ) (hj : 1 ≤ j)
    (K_full : Subgroup (MLKEMUnitaryGroup 5 (2 * 128) 15))
    (hser : unitarySeries (MLKEMUnitaryRing 5 (2 * 128) 15) (j + 1) ≤ K_full)
    (ψ_core : Ket (5 * 256 * 15))
    (happrox : ApproxHides (mlkemBitVecRep 5 256 15 (by decide)) K_full 0
      (embedStateZeroAnc 5 256 15 0 ψ_core))
    (K_cur : Finset (BitVec (5 * 5 * 128))) (hK_cur : IsXorSubgroup K_cur)
    (hK_sub : K_cur ⊆ xorOrth (Finset.univ.filter fun x => mlkemLayerProdElem 5 j hj x ∈ K_full))
    (hK_ne : K_cur ≠ xorOrth (Finset.univ.filter fun x => mlkemLayerProdElem 5 j hj x ∈ K_full))
    (isAnc : Fin mlkem512EpisodeQubits → Prop)
    (angleSLPs : Fin (1280 * 15) → List (BoolGate mlkem512EpisodeQubits))
    (angleWires : Fin 28 → Fin mlkem512EpisodeQubits)
    (targs : Fin (1280 * 15) → Fin mlkem512EpisodeQubits)
    (htargs_inj : Function.Injective targs)
    (hdisj : ∀ round : Fin (1280 * 15), ∀ bit : Fin 28, angleWires bit ≠ targs round)
    (htarg_not_anc : ∀ round : Fin (1280 * 15), ¬isAnc (targs round))
    (p : BitVec (1280 * 15) → ℝ) (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y : BitVec (1280 * 15), p y = 1)
    (hspec : ∀ round : Fin (1280 * 15),
      AngleSLPSpecOnAnc isAnc (angleSLPs round) angleWires (targs round)
        (fun w => quantAngleNat 28 p round.val (readTargs targs w)))
    (htarget_eq : groverTargetKet targs p =
      fun w => if lowBits (5 * 5 * 128) (ctrlActionRegWires 5 256 15 0) w = 0#(5 * 5 * 128) then
        embedStateZeroAnc 5 256 15 0 ψ_core
          (highBits (5 * 5 * 128) (ctrlActionRegWires 5 256 15 0) w) else 0)
    (rc : R.Val) (w0 : Fin mlkem512EpisodeQubits → Crypto.Word) :
    (49 / 100 : ℝ) ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) mlkem512EpisodeQubits (by unfold mlkem512EpisodeQubits; omega)
          (mlkem512UnifiedEpisodePlaced j hj angleSLPs angleWires targs hdisj)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec (5 * 5 * 128) := BitVec.ofFnLE fun i : Fin (5 * 5 * 128) =>
            decide (res.1.1 ⟨i.val, by unfold mlkem512EpisodeQubits; omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth (Finset.univ.filter fun x => mlkemLayerProdElem 5 j hj x ∈ K_full) \ K_cur
            then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  have hnear : ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ
      Ket.zero mlkem512EpisodeQubits -
      (fun w => if lowBits (5 * 5 * 128) (ctrlActionRegWires 5 256 15 0) w = 0#(5 * 5 * 128) then
        embedStateZeroAnc 5 256 15 0 ψ_core
          (highBits (5 * 5 * 128) (ctrlActionRegWires 5 256 15 0) w) else 0)) ≤
      (1 : ℝ) / (2 : ℝ) ^ 10 := by
    rw [← htarget_eq]
    exact ketNorm_idealKleinPrepOp_klein_le_2m10 (by decide : 1280 ≤ 2304)
      isAnc angleSLPs angleWires targs htargs_inj hdisj htarg_not_anc p hp hsum hspec
  have hval := val_mlkemCayleyLayerEpisode_approx_ge (R := R) 5 j 1280 15 28 24 (by decide) hj
    K_full hser ψ_core 0 le_rfl happrox K_cur hK_cur hK_sub hK_ne
    angleSLPs angleWires targs hdisj ((1 : ℝ) / (2 : ℝ) ^ 10) hnear rc w0
  have h49 := mlkem_approx_layer_prob_ge_49_100 1280 (by decide) 0 ((1 : ℝ) / (2 : ℝ) ^ 10)
    (by norm_num) (by norm_num)
  exact h49.trans hval

end QL.MLKEMn256

end
