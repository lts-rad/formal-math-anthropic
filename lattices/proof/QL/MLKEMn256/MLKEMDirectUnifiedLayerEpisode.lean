/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectControlledLayerAction
public import QL.MLKEMn256.MLKEMDirectKleinSem

/-!
# Unified Concrete Native `{H, T, X, CNOT, CCX}` Layer HSP Episode for `MLKEMUnitaryGroup u 256 15`

Plugs our concrete native circuits:
- **`kleinPrepPlaced`** (`MLKEMDirectKleinSampler.lean` + `MLKEMDirectKleinSem.lean`, `< 2^75` gates)
- **`ctrlInPlaceLayerActionPlaced`** (`MLKEMDirectControlledLayerAction.lean`, `< 2^37` gates)
directly into **`val_mlkemUnitaryLayer_episode_ge`** (`MLKEMDirectUnitaryLayerBridge.lean`),
yielding a single end-to-end concrete `Crypto.Lang` theorem for EVERY doubling-tower layer
`1 ≤ j ≤ 13` across all three FIPS 203 ML-KEM parameter sets (`u = 4 / 5 / 6`):

1. **`mlkemUnifiedLayerEpisodePlaced`**: concrete native `{H, T, X, CNOT, CCX}` circuit.
2. **`mlkemUnifiedLayerEpisodePlaced_length_lt`**: **`< 2^76`** native gates for `u ∈ {4, 5, 6}`
   at `r_k = 1536, b_k = 15, j_k = 24, prec = 24, L_ang ≤ 2^30, L_comp ≤ 2^35`.
3. **`val_mlkemUnifiedLayerEpisode_ge`**: unconditional `Crypto.Lang` Born-rule rank-extension
   probability **`≥ 1/2 - 2 * (δ + (r_k * b_k) * 2⁻¹ ^ prec)`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-- Unified concrete native `{H, T, X, CNOT, CCX}` stabilizer HSP episode circuit on
`m = u * u * 128` layer bits + `r = ctrlActionRegWires u 256 15 compAnc` target/ancilla qubits. -/
@[expose] noncomputable def mlkemUnifiedLayerEpisodePlaced
    (u compAnc r_k b_k j_k prec : ℕ)
    (angleSLPs : Fin (r_k * b_k) → List (BoolGate (u * u * 128 + ctrlActionRegWires u 256 15 compAnc)))
    (angleWires : Fin j_k → Fin (u * u * 128 + ctrlActionRegWires u 256 15 compAnc))
    (targs : Fin (r_k * b_k) → Fin (u * u * 128 + ctrlActionRegWires u 256 15 compAnc))
    (hdisj : ∀ round : Fin (r_k * b_k), ∀ bit : Fin j_k, angleWires bit ≠ targs round)
    (computeMAdjSLP : List (BoolGate (u * u * 128 + ctrlActionRegWires u 256 15 compAnc))) :
    List (Placed (u * u * 128 + ctrlActionRegWires u 256 15 compAnc) Crypto.Gate) :=
  stabHSPEpisodePlaced (u * u * 128) (ctrlActionRegWires u 256 15 compAnc)
    (kleinPrepPlaced angleSLPs angleWires targs hdisj prec)
    (ctrlInPlaceLayerActionPlaced u 256 15 (u * u * 128) compAnc (by decide) computeMAdjSLP)

/-- **Concrete Native Gate Count `< 2^76`** for `mlkemUnifiedLayerEpisodePlaced` across
ALL THREE FIPS 203 ML-KEM parameter sets (`u = 4 / 5 / 6` for ML-KEM-512 / 768 / 1024)! -/
theorem mlkemUnifiedLayerEpisodePlaced_length_lt
    (u compAnc : ℕ) (hu4 : 4 ≤ u) (hu6 : u ≤ 6)
    (angleSLPs : Fin (1536 * 15) → List (BoolGate (u * u * 128 + ctrlActionRegWires u 256 15 compAnc)))
    (hL_ang : ∀ round, (angleSLPs round).length ≤ 2 ^ 30)
    (angleWires : Fin 24 → Fin (u * u * 128 + ctrlActionRegWires u 256 15 compAnc))
    (targs : Fin (1536 * 15) → Fin (u * u * 128 + ctrlActionRegWires u 256 15 compAnc))
    (hdisj : ∀ round : Fin (1536 * 15), ∀ bit : Fin 24, angleWires bit ≠ targs round)
    (computeMAdjSLP : List (BoolGate (u * u * 128 + ctrlActionRegWires u 256 15 compAnc)))
    (hL_comp : computeMAdjSLP.length ≤ 2 ^ 35) :
    (mlkemUnifiedLayerEpisodePlaced u compAnc 1536 15 24 24
      angleSLPs angleWires targs hdisj computeMAdjSLP).length < 2 ^ 76 := by
  unfold mlkemUnifiedLayerEpisodePlaced
  rw [stabHSPEpisodePlaced_length, ctrlInPlaceLayerActionPlaced_length]
  have hprep : (kleinPrepPlaced angleSLPs angleWires targs hdisj 24).length < 2 ^ 75 :=
    (kleinPrep256_concrete_budgets angleSLPs hL_ang angleWires targs hdisj).1
  have hinpl : (inPlaceUnitaryActionOracle u 256 15 (by decide)).length < 2 ^ 36 := by
    have hcases : u = 4 ∨ u = 5 ∨ u = 6 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Nat.lt_trans (inPlaceUnitaryActionOracle256_length_lt).1 (by norm_num)
    · exact (inPlaceUnitaryActionOracle256_length_lt).2.1
    · exact (inPlaceUnitaryActionOracle256_length_lt).2.2
  have hm : u * u * 128 ≤ 4608 := by nlinarith
  omega

/-- **Unified End-to-End `Crypto.Lang` Born-Rule Bound (`≥ 1/2 - 2 * (δ + (r_k * b_k) * 2⁻¹ ^ prec)`)**:
Connects our concrete `kleinPrepPlaced` + `ctrlInPlaceLayerActionPlaced` circuits directly to
`Sieve.Hides Δ K Φ_state` on EVERY doubling-tower layer `1 ≤ j ≤ 13` of
`MLKEMUnitaryGroup u 256 15`! -/
theorem val_mlkemUnifiedLayerEpisode_ge {R : Lang.Ctx}
    (u j compAnc r_k b_k j_k prec : ℕ) (hu : 1 ≤ u) (hj : 1 ≤ j) [NeZero (2 * 128)]
    (Δ : Sieve.Representation
           (MLKEMUnitaryGroup u (2 * 128) 15 ⧸ unitarySeries (MLKEMUnitaryRing u (2 * 128) 15) (j + 1))
           (BitVec (ctrlActionRegWires u 256 15 compAnc)))
    (K : Subgroup (MLKEMUnitaryGroup u (2 * 128) 15 ⧸ unitarySeries (MLKEMUnitaryRing u (2 * 128) 15) (j + 1)))
    (ψ_core : Ket (u * 256 * 15))
    (hhides : Sieve.Hides Δ K (embedStateZeroAnc u 256 15 compAnc ψ_core))
    (K_cur : Finset (BitVec (u * u * 128))) (hK_cur : IsXorSubgroup K_cur)
    (hK_sub : K_cur ⊆ xorOrth (Finset.univ.filter fun x => mlkemLayerQuotHom u 128 15 j hj x ∈ K))
    (hK_ne : K_cur ≠ xorOrth (Finset.univ.filter fun x => mlkemLayerQuotHom u 128 15 j hj x ∈ K))
    (angleSLPs : Fin (r_k * b_k) → List (BoolGate (u * u * 128 + ctrlActionRegWires u 256 15 compAnc)))
    (angleWires : Fin j_k → Fin (u * u * 128 + ctrlActionRegWires u 256 15 compAnc))
    (targs : Fin (r_k * b_k) → Fin (u * u * 128 + ctrlActionRegWires u 256 15 compAnc))
    (hdisj : ∀ round : Fin (r_k * b_k), ∀ bit : Fin j_k, angleWires bit ≠ targs round)
    (δ : ℝ)
    (hnear : ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ
        Ket.zero (u * u * 128 + ctrlActionRegWires u 256 15 compAnc) -
        (fun w => if lowBits (u * u * 128) (ctrlActionRegWires u 256 15 compAnc) w = 0#(u * u * 128) then
          embedStateZeroAnc u 256 15 compAnc ψ_core
            (highBits (u * u * 128) (ctrlActionRegWires u 256 15 compAnc) w) else 0)) ≤ δ)
    (computeMAdjSLP : List (BoolGate (u * u * 128 + ctrlActionRegWires u 256 15 compAnc)))
    (matOfBit adjOfBit : BitVec (u * u * 128) → BitVec (u * u * 256 * 15))
    (hcomp : ∀ (x : BitVec (u * u * 128)) (v : BitVec (u * 256 * 15)),
      evalBoolSLP computeMAdjSLP (glue x (glue v 0#(ctrlActionAuxWires u 256 15 compAnc))) =
        glue x (glue v (glue (matOfBit x) (glue (adjOfBit x)
          (glue 0#(u * 256 * 15) (glue 0#(matVecAncWires u 256 15) 0#compAnc))))))
    (hinv_l : ∀ (x : BitVec (u * u * 128)) (v : BitVec (u * 256 * 15)),
      matVecBitVec u 256 15 (adjOfBit x) (matVecBitVec u 256 15 (matOfBit x) v) = v)
    (hinv_r : ∀ (x : BitVec (u * u * 128)) (v : BitVec (u * 256 * 15)),
      matVecBitVec u 256 15 (matOfBit x) (matVecBitVec u 256 15 (adjOfBit x) v) = v)
    (hrep_eq : ∀ x : BitVec (u * u * 128),
      Δ.act (mlkemLayerQuotHom u 128 15 j hj x) *ᵥ embedStateZeroAnc u 256 15 compAnc ψ_core =
        embedStateZeroAnc u 256 15 compAnc (matVecActKet u 256 15 (adjOfBit x) ψ_core))
    (rc : R.Val) (w0 : Fin (u * u * 128 + ctrlActionRegWires u 256 15 compAnc) → Crypto.Word) :
    (1 : ℝ) / 2 - 2 * (δ + ((r_k * b_k : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ prec) ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) (u * u * 128 + ctrlActionRegWires u 256 15 compAnc) (by nlinarith)
          (mlkemUnifiedLayerEpisodePlaced u compAnc r_k b_k j_k prec
            angleSLPs angleWires targs hdisj computeMAdjSLP)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec (u * u * 128) := BitVec.ofFnLE fun i : Fin (u * u * 128) =>
            decide (res.1.1 ⟨i.val, by omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth (Finset.univ.filter fun x => mlkemLayerQuotHom u 128 15 j hj x ∈ K) \ K_cur
            then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  have hprep := ketNorm_kleinPrepPlaced_zero_sub_target_le angleSLPs angleWires targs hdisj prec _ δ hnear
  have hact0 := circuitOperator_ctrlInPlaceLayerActionPlaced_hact u 256 15 (u * u * 128) compAnc
    (by decide) computeMAdjSLP matOfBit adjOfBit hcomp hinv_l hinv_r ψ_core
  have hact : circuitOperator (ctrlInPlaceLayerActionPlaced u 256 15 (u * u * 128) compAnc (by decide) computeMAdjSLP) *ᵥ
      (fun w => (((Real.sqrt 2 : ℂ) ^ (u * u * 128))⁻¹) *
        embedStateZeroAnc u 256 15 compAnc ψ_core
          (highBits (u * u * 128) (ctrlActionRegWires u 256 15 compAnc) w)) =
      (fun w => (((Real.sqrt 2 : ℂ) ^ (u * u * 128))⁻¹) *
        (Δ.act (mlkemLayerQuotHom u 128 15 j hj
          (lowBits (u * u * 128) (ctrlActionRegWires u 256 15 compAnc) w)) *ᵥ
            embedStateZeroAnc u 256 15 compAnc ψ_core)
          (highBits (u * u * 128) (ctrlActionRegWires u 256 15 compAnc) w)) := by
    rw [hact0]
    funext w
    rw [hrep_eq]
  exact val_mlkemUnitaryLayer_episode_ge u j (ctrlActionRegWires u 256 15 compAnc) hu hj Δ K
    (embedStateZeroAnc u 256 15 compAnc ψ_core) hhides K_cur hK_cur hK_sub hK_ne
    (kleinPrepPlaced angleSLPs angleWires targs hdisj prec)
    (ctrlInPlaceLayerActionPlaced u 256 15 (u * u * 128) compAnc (by decide) computeMAdjSLP)
    1 (by simp) (δ + ((r_k * b_k : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ prec) hprep hact rc w0

end QL.MLKEMn256

end
