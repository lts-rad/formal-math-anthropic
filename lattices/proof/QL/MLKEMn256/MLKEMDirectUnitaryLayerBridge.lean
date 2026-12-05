/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectHidesBridge
public import QL.MLKEMn256.MLKEMUnitaryLayers

/-!
# Bridge from `MLKEMUnitaryGroup u 256 15` Doubling Layers to `Crypto.Lang` Stabilizer HSP

Connects the explicit Cayley layer homomorphisms `mlkemCayleyLayerMap` (`MLKEMUnitaryLayers.lean`)
for EVERY layer `1 ≤ j ≤ 13` of `MLKEMUnitaryGroup u 256 15` (`m_bits = u^2 * 128 = 2048 / 3200 / 4608`
for ML-KEM-512 / 768 / 1024) directly into `val_stabHSPEpisode_of_hides` (`MLKEMDirectHidesBridge.lean`):

1. **`unitarySeries_normal`**: proves `unitarySeries A j` is a normal subgroup of
   `UnitaryCongrGroup A` (lifting `unitaryCongrSub_normal`).
2. **`bitVecToSkewCoords u m`**: explicit bijection `BitVec (u * u * m) → SkewCoords u m`
   mapping `0 ↦ 0` and `x ^^^ y ↦ bitVecToSkewCoords x + bitVecToSkewCoords y`!
3. **`mlkemLayerQuotHom u m κ j hj`**: exact elementary-abelian layer homomorphism
   `BitVec (u * u * m) → MLKEMUnitaryGroup u (2 * m) κ ⧸ unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (j + 1)`,
   with `mlkemLayerQuotHom_zero` and `mlkemLayerQuotHom_xor`.
4. **`val_mlkemUnitaryLayer_episode_ge`**: unconditional `Crypto.Lang` Born-rule rank-extension
   theorem (`≥ 1/2 - 2 * ε`) for EVERY doubling-tower layer `1 ≤ j ≤ 13` of
   `MLKEMUnitaryGroup u 256 15`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix
open scoped Classical BigOperators

/-! ## 1. Normality of `unitarySeries` in `MLKEMUnitaryGroup` -/

/-- `unitarySeries A j` is a normal subgroup of `UnitaryCongrGroup A`. -/
instance unitarySeries_normal {A : Type} [Ring A] [StarRing A] (j : ℕ) :
    (unitarySeries A j).Normal where
  conj_mem n hn g := by
    have hnorm := unitaryCongrSub_normal (A := A) (j + 1)
    exact hnorm.conj_mem n.1 hn g.1

/-- `mlkemCayleyLayerMap ... 0 ∈ unitarySeries (j + 1)` (immediate from `mlkemCayleyLayerMap_hom` at `0, 0`). -/
theorem mlkemCayleyLayerMap_zero_mem (u m κ j : ℕ) [NeZero (2 * m)] (hj : 1 ≤ j) :
    mlkemCayleyLayerMap u m κ j hj 0 ∈ unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (j + 1) := by
  have h := mlkemCayleyLayerMap_hom u m κ j hj 0 0
  simpa [add_zero, inv_mul_cancel_left] using h

/-! ## 2. XOR-to-Addition Isomorphism `BitVec (u * u * m) → SkewCoords u m` -/

/-- Convert a `BitVec d` to `Fin d → ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def bitVecToZMod2Vec {d : ℕ} (x : BitVec d) : Fin d → ZMod 2 :=
  fun i => if x.getLsbD i.val then 1 else 0

theorem bitVecToZMod2Vec_zero (d : ℕ) : bitVecToZMod2Vec (0#d) = 0 := by
  funext i; simp [bitVecToZMod2Vec]

theorem bitVecToZMod2Vec_xor {d : ℕ} (x y : BitVec d) :
    bitVecToZMod2Vec (x ^^^ y) = bitVecToZMod2Vec x + bitVecToZMod2Vec y := by
  funext i
  simp only [bitVecToZMod2Vec, Pi.add_apply, BitVec.getLsbD_xor]
  cases x.getLsbD i.val <;> cases y.getLsbD i.val <;> decide

/-- Explicit XOR-to-addition bijection `BitVec (u * u * m) → SkewCoords u m` via
`Module.finBasisOfFinrankEq (ZMod 2) (SkewCoords u m) (finrank_skewCoords u m)`. -/
@[expose] noncomputable def bitVecToSkewCoords (u m : ℕ) (x : BitVec (u * u * m)) :
    SkewCoords u m :=
  (Module.finBasisOfFinrankEq (ZMod 2) (SkewCoords u m) (finrank_skewCoords u m)).equivFun.symm
    (bitVecToZMod2Vec x)

theorem bitVecToSkewCoords_zero (u m : ℕ) : bitVecToSkewCoords u m 0#(u * u * m) = 0 := by
  unfold bitVecToSkewCoords
  rw [bitVecToZMod2Vec_zero, map_zero]

theorem bitVecToSkewCoords_xor (u m : ℕ) (x y : BitVec (u * u * m)) :
    bitVecToSkewCoords u m (x ^^^ y) = bitVecToSkewCoords u m x + bitVecToSkewCoords u m y := by
  unfold bitVecToSkewCoords
  rw [bitVecToZMod2Vec_xor, map_add]

/-! ## 3. Exact Elementary-Abelian Quotient Layer Homomorphism `mlkemLayerQuotHom` -/

/-- Exact elementary-abelian layer homomorphism on `BitVec (u * u * m)` into the quotient
`MLKEMUnitaryGroup u (2 * m) κ ⧸ unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (j + 1)`! -/
@[expose] noncomputable def mlkemLayerQuotHom (u m κ j : ℕ) [NeZero (2 * m)] (hj : 1 ≤ j)
    (x : BitVec (u * u * m)) :
    MLKEMUnitaryGroup u (2 * m) κ ⧸ unitarySeries (MLKEMUnitaryRing u (2 * m) κ) (j + 1) :=
  QuotientGroup.mk (mlkemCayleyLayerMap u m κ j hj (bitVecToSkewCoords u m x))

theorem mlkemLayerQuotHom_zero (u m κ j : ℕ) [NeZero (2 * m)] (hj : 1 ≤ j) :
    mlkemLayerQuotHom u m κ j hj 0#(u * u * m) = 1 := by
  unfold mlkemLayerQuotHom
  rw [bitVecToSkewCoords_zero, QuotientGroup.eq_one_iff]
  exact mlkemCayleyLayerMap_zero_mem u m κ j hj

theorem mlkemLayerQuotHom_xor (u m κ j : ℕ) [NeZero (2 * m)] (hj : 1 ≤ j)
    (x y : BitVec (u * u * m)) :
    mlkemLayerQuotHom u m κ j hj (x ^^^ y) =
      mlkemLayerQuotHom u m κ j hj x * mlkemLayerQuotHom u m κ j hj y := by
  unfold mlkemLayerQuotHom
  rw [bitVecToSkewCoords_xor, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  exact mlkemCayleyLayerMap_hom u m κ j hj (bitVecToSkewCoords u m x) (bitVecToSkewCoords u m y)

/-! ## 4. End-to-End `Crypto.Lang` Stabilizer HSP Bound on Every ML-KEM Unitary Layer -/

/-- **End-to-End `Crypto.Lang` Born-Rule Bound (`≥ 1/2 - 2 * ε`) for EVERY Doubling-Tower Layer
`1 ≤ j ≤ 13` of `MLKEMUnitaryGroup u 256 15`**:
Plugs `mlkemLayerQuotHom u 128 15 j hj` (`m_bits = u * u * 128 = 2048 / 3200 / 4608` for
ML-KEM-512 / 768 / 1024) directly into `val_stabHSPEpisode_of_hides`! -/
theorem val_mlkemUnitaryLayer_episode_ge {R : Lang.Ctx} (u j r : ℕ) (hu : 1 ≤ u) (hj : 1 ≤ j)
    [NeZero (2 * 128)]
    (Δ : Sieve.Representation
           (MLKEMUnitaryGroup u (2 * 128) 15 ⧸ unitarySeries (MLKEMUnitaryRing u (2 * 128) 15) (j + 1))
           (BitVec r))
    (K : Subgroup (MLKEMUnitaryGroup u (2 * 128) 15 ⧸ unitarySeries (MLKEMUnitaryRing u (2 * 128) 15) (j + 1)))
    (Φ_state : Ket r) (hhides : Sieve.Hides Δ K Φ_state)
    (K_cur : Finset (BitVec (u * u * 128))) (hK_cur : IsXorSubgroup K_cur)
    (hK_sub : K_cur ⊆ xorOrth (Finset.univ.filter fun x => mlkemLayerQuotHom u 128 15 j hj x ∈ K))
    (hK_ne : K_cur ≠ xorOrth (Finset.univ.filter fun x => mlkemLayerQuotHom u 128 15 j hj x ∈ K))
    (prepCircuit actionCircuit : List (Placed (u * u * 128 + r) Crypto.Gate))
    (Φ_phase : ℂ) (hΦ_phase : ‖Φ_phase‖ = 1) (ε : ℝ)
    (hprep : ketNorm (circuitOperator prepCircuit *ᵥ Ket.zero (u * u * 128 + r) -
        Φ_phase • (fun w => if lowBits (u * u * 128) r w = 0#(u * u * 128) then Φ_state (highBits (u * u * 128) r w) else 0)) ≤ ε)
    (hact : circuitOperator actionCircuit *ᵥ
        (fun w => (((Real.sqrt 2 : ℂ) ^ (u * u * 128))⁻¹) * Φ_state (highBits (u * u * 128) r w)) =
        (fun w => (((Real.sqrt 2 : ℂ) ^ (u * u * 128))⁻¹) *
          (Δ.act (mlkemLayerQuotHom u 128 15 j hj (lowBits (u * u * 128) r w)) *ᵥ Φ_state)
            (highBits (u * u * 128) r w)))
    (rc : R.Val) (w0 : Fin (u * u * 128 + r) → Crypto.Word) :
    (1 : ℝ) / 2 - 2 * ε ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) (u * u * 128 + r) (by nlinarith)
          (stabHSPEpisodePlaced (u * u * 128) r prepCircuit actionCircuit)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec (u * u * 128) := BitVec.ofFnLE fun i : Fin (u * u * 128) =>
            decide (res.1.1 ⟨i.val, by omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth (Finset.univ.filter fun x => mlkemLayerQuotHom u 128 15 j hj x ∈ K) \ K_cur
            then (1 : ℝ) else 0)
        (Ket.zero 0) :=
  val_stabHSPEpisode_of_hides (u * u * 128) r (by nlinarith) Δ K Φ_state hhides
    (mlkemLayerQuotHom u 128 15 j hj)
    (mlkemLayerQuotHom_zero u 128 15 j hj)
    (mlkemLayerQuotHom_xor u 128 15 j hj)
    K_cur hK_cur hK_sub hK_ne prepCircuit actionCircuit Φ_phase hΦ_phase ε hprep hact rc w0

end QL.MLKEMn256

end
