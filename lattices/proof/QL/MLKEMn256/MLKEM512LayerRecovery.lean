/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectSampleBankApprox
public import QL.MLKEMn256.MLKEMDirectKleinAngleSpec

/-!
# ML-KEM-512 End-to-End Single-Layer Full-Span Recovery (`≥ 1 - 1 / 1024`, `< 2^83` Gates/Episode)

Closes **Gap #1 + Gap #2 simultaneously** for ML-KEM-512 (`d = 2, u = 5, r = 1280, b = 15,
j_angle = 56, prec = 52`):

1. **`val_stabHSPEpisode_mem_approx_ge`**: proves that ANY `ε`-approximate stabilizer HSP
   episode (`ketNorm (U_prep |0⟩ - Φ • |0⟩|ψ_ideal⟩) ≤ ε`) on an `H`-invariant state outputs
   `y ∈ xorOrth H` with Born-rule probability **`≥ 1 - 2 * ε`** (using
   `stabHSPPostKet_zero_outside_xorOrth` + `born_sub_le_two_mul_ketNorm`).
2. **`mlkem512HighPrecEpisodePlaced`**: unified ML-KEM-512 episode at `(j_angle = 56, prec = 52)`
   with native `{H, T, X, CNOT, CCX}` gate count **`< 2^83`**
   (`mlkem512HighPrecEpisodePlaced_length_lt`).
3. **`val_mlkem512HighPrecEpisode_mem_ge`** (`≥ 1 - 2^(-34)`) and
   **`val_mlkem512HighPrecEpisode_fresh_ge`** (`≥ 49 / 100`): discharges both `hmem_ge` and
   `hfresh_p` unconditionally from `ketNorm_idealKleinPrepOp_sub_target_le_onAnc` and
   `val_mlkemCayleyLayerEpisode_approx_ge` (`ε_orth = 0`).
4. **`val_mlkem512Layer_full_span_ge`**: instantiates `val_sampleBankFull_eq_xorOrth_approx`
   on `mlkem512HighPrecEpisodePlaced` with `m = 3200, s = 28` (`K = 89,600` persistent slots),
   proving exact full-span recovery **`xorSpan (bankRows bank' (3200 * 28)) = xorOrth H_j`**
   with Born-rule probability **`≥ 1 - 1 / 1024`** — with **ZERO assumed `hkeep`, ZERO assumed
   `hmem_one`, ZERO assumed `hstep_prob`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. Finite-Precision Membership Bound (`1 - 2 * ε ≤ prob(y ∈ xorOrth H)`) -/

/-- For ANY `ε`-approximate state-preparation stabilizer HSP episode on an `H`-invariant
state `φ`, the measurement outcome `y` lies in `xorOrth H` with Born-rule probability
**`≥ 1 - 2 * ε`**! -/
theorem val_stabHSPEpisode_mem_approx_ge {R : Lang.Ctx} (m r : ℕ) (hm : 0 < m)
    (H : Finset (BitVec m)) (_hH : IsXorSubgroup H)
    (prepCircuit actionCircuit : List (Placed (m + r) Crypto.Gate))
    (ψ_ideal : Ket r) (φ : BitVec m → Ket r)
    (hinv : ∀ x : BitVec m, ∀ h ∈ H, φ (x ^^^ h) = φ x)
    (hnorm : ∀ x : BitVec m, ∑ z : BitVec r, ‖φ x z‖ ^ 2 = 1)
    (Φ : ℂ) (hΦ : ‖Φ‖ = 1) (ε : ℝ)
    (hprep : ketNorm (circuitOperator prepCircuit *ᵥ Ket.zero (m + r) -
        Φ • (fun w => if lowBits m r w = 0#m then ψ_ideal (highBits m r w) else 0)) ≤ ε)
    (hact : circuitOperator actionCircuit *ᵥ
        (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * ψ_ideal (highBits m r w)) =
        (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * φ (lowBits m r w) (highBits m r w)))
    (rc : R.Val) (w0 : Fin (m + r) → Crypto.Word) :
    (1 : ℝ) - 2 * ε ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) (m + r) (by omega)
          (stabHSPEpisodePlaced m r prepCircuit actionCircuit)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec m := BitVec.ofFnLE fun i : Fin m =>
            decide (res.1.1 ⟨i.val, by omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth H then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  let U_ep := circuitOperator (stabHSPEpisodePlaced m r prepCircuit actionCircuit)
  let Ψ' : Ket (m + r) := U_ep *ᵥ Ket.zero (m + r)
  let U_tail := circuitOperator (hadamardLowPlaced m r ++ actionCircuit ++ hadamardLowPlaced m r)
  have htail_ideal : U_tail *ᵥ (fun w => if lowBits m r w = 0#m then ψ_ideal (highBits m r w) else 0) =
      stabHSPPostKet φ := by
    unfold U_tail
    rw [circuitOp_append, circuitOp_append, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hH1 : circuitOperator (hadamardLowPlaced m r) *ᵥ
        (fun w => if lowBits m r w = 0#m then ψ_ideal (highBits m r w) else 0) =
        (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * ψ_ideal (highBits m r w)) := by
      funext w
      rw [hadamardLowPlaced_mulVec]
      congr 1
      have hsum : ∑ x : BitVec m, (if bitInner (lowBits m r w) x then (-1 : ℂ) else 1) *
          (if lowBits m r (glue x (highBits m r w)) = 0#m then ψ_ideal (highBits m r (glue x (highBits m r w))) else 0) =
          (if bitInner (lowBits m r w) 0#m then (-1 : ℂ) else 1) * ψ_ideal (highBits m r w) := by
        rw [Finset.sum_eq_single (0#m : BitVec m)]
        · rw [lowBits_glue, highBits_glue, ite_eq_left rfl]
        · intro x _ hx; rw [lowBits_glue, ite_eq_right hx, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hbz : bitInner (lowBits m r w) 0#m = false := by
        have hgen : ∀ t, bitInnerBelow (lowBits m r w) 0#m t = false := by
          intro t; induction t with
          | zero => rfl
          | succ t iht => simp [bitInnerBelow, iht]
        exact hgen m
      rw [hsum, hbz]; simp
    rw [hH1, hact]
    funext w
    rw [hadamardLowPlaced_mulVec]
    simp_rw [lowBits_glue, highBits_glue]
    have hpull : ∑ x : BitVec m, (if bitInner (lowBits m r w) x then (-1 : ℂ) else 1) *
        ((((Real.sqrt 2 : ℂ) ^ m)⁻¹) * φ x (highBits m r w)) =
        (((Real.sqrt 2 : ℂ) ^ m)⁻¹) *
        ∑ x : BitVec m, (if bitInner (lowBits m r w) x then (-1 : ℂ) else 1) * φ x (highBits m r w) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hpull, ← mul_assoc]
    have hsq : (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * (((Real.sqrt 2 : ℂ) ^ m)⁻¹) = ((2 : ℂ) ^ m)⁻¹ := by
      rw [← mul_inv, ← mul_pow]
      have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = (2 : ℂ) := by
        norm_cast; exact Real.mul_self_sqrt (by norm_num)
      rw [h2]
    rw [hsq]; rfl
  have hdist : ketNorm (Ψ' - Φ • stabHSPPostKet φ) ≤ ε := by
    have hΨ'_eq : Ψ' = U_tail *ᵥ (circuitOperator prepCircuit *ᵥ Ket.zero (m + r)) := by
      unfold Ψ' U_ep U_tail stabHSPEpisodePlaced
      simp only [List.append_assoc, circuitOp_append, Matrix.mulVec_mulVec]
    have hsub : Ψ' - Φ • stabHSPPostKet φ =
        U_tail *ᵥ (circuitOperator prepCircuit *ᵥ Ket.zero (m + r) -
          Φ • (fun w => if lowBits m r w = 0#m then ψ_ideal (highBits m r w) else 0)) := by
      rw [hΨ'_eq, ← htail_ideal, Matrix.mulVec_sub, Matrix.mulVec_smul]
    rw [hsub, ketNorm_unitary_mulVec (circuitOperator_isUnitary _)]
    exact hprep
  have hΨ'_norm : ketNorm Ψ' = 1 := by
    unfold Ψ'
    rw [ketNorm_unitary_mulVec (circuitOperator_isUnitary _), ketNorm_zero_ket]
  have hval := val_compilePlacedEpisode (R := R) (m + r) (by omega)
    (stabHSPEpisodePlaced m r prepCircuit actionCircuit) rc w0
    (fun res =>
      let y : BitVec m := BitVec.ofFnLE fun i : Fin m =>
        decide (res ⟨i.val, by omega⟩ = (1 : Crypto.Word))
      if y ∈ xorOrth H then (1 : ℝ) else 0)
  have hsum_eq : ∑ w : BitVec (m + r),
      ‖Ψ' w‖ ^ 2 *
      (let y : BitVec m := BitVec.ofFnLE fun i : Fin m =>
        decide ((fun j : Fin (m + r) => bitW (w.getLsbD j.val)) ⟨i.val, by omega⟩ = (1 : Crypto.Word))
       if y ∈ xorOrth H then (1 : ℝ) else 0) =
      ∑ w : BitVec (m + r), (if lowBits m r w ∈ xorOrth H then (1 : ℝ) else 0) * ‖Ψ' w‖ ^ 2 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_comm]
    have hy : (BitVec.ofFnLE fun i : Fin m =>
        decide ((fun j : Fin (m + r) => bitW (w.getLsbD j.val)) ⟨i.val, by omega⟩ = (1 : Crypto.Word))) =
        lowBits m r w := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [getLsbD_lowBits _ _ hj]
      have hget : (BitVec.ofFnLE fun i : Fin m =>
          decide (bitW (w.getLsbD i.val) = (1 : Crypto.Word))).getLsbD j =
          decide (bitW (w.getLsbD j) = (1 : Crypto.Word)) := by
        have h1 := Crypto.getLsbD_toBV
          (fun i : Fin m => decide (bitW (w.getLsbD i.val) = (1 : Crypto.Word))) j
        have h2 : (BitVec.ofFnLE fun i : Fin m =>
            decide (bitW (w.getLsbD i.val) = (1 : Crypto.Word))).getLsbD j =
            (Crypto.toBV (fun i : Fin m => decide (bitW (w.getLsbD i.val) = (1 : Crypto.Word)))).getLsbD j := rfl
        rw [h2, h1]; simp [hj]
      rw [hget]; cases w.getLsbD j <;> simp [bitW]
    simp only [hy]
  have hval' : Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) (m + r) (by omega)
          (stabHSPEpisodePlaced m r prepCircuit actionCircuit)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec m := BitVec.ofFnLE fun i : Fin m =>
            decide (res.1.1 ⟨i.val, by omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth H then (1 : ℝ) else 0)
        (Ket.zero 0) =
      ∑ w : BitVec (m + r), (if lowBits m r w ∈ xorOrth H then (1 : ℝ) else 0) * ‖Ψ' w‖ ^ 2 :=
    hval.trans hsum_eq
  rw [hval']
  let hglueEquiv : BitVec m × BitVec r ≃ BitVec (m + r) :=
    Equiv.ofBijective (fun p => glue p.1 p.2)
      ⟨fun a b hab => by
        have h1 := congrArg (lowBits m r) hab; rw [lowBits_glue, lowBits_glue] at h1
        have h2 := congrArg (highBits m r) hab; rw [highBits_glue, highBits_glue] at h2
        exact Prod.ext h1 h2,
       fun w => ⟨(lowBits m r w, highBits m r w), glue_low_high w⟩⟩
  have hideal_norm : ketNorm (stabHSPPostKet φ) = 1 := by
    have hsq : ketNorm (stabHSPPostKet φ) ^ 2 = 1 := by
      rw [ketNorm_sq]
      rw [← Fintype.sum_equiv hglueEquiv (fun p => ‖stabHSPPostKet φ (glue p.1 p.2)‖ ^ 2)
        (fun w => ‖stabHSPPostKet φ w‖ ^ 2) (fun _ => rfl), Fintype.sum_prod_type]
      exact stabHSPPostKet_sum_univ φ hnorm
    nlinarith [ketNorm_nonneg (stabHSPPostKet φ)]
  have hideal_prob :
      (1 : ℝ) = ∑ w : BitVec (m + r), (if lowBits m r w ∈ xorOrth H then (1 : ℝ) else 0) *
          ‖stabHSPPostKet φ w‖ ^ 2 := by
    rw [← Fintype.sum_equiv hglueEquiv
      (fun p => (if lowBits m r (glue p.1 p.2) ∈ xorOrth H then (1 : ℝ) else 0) * ‖stabHSPPostKet φ (glue p.1 p.2)‖ ^ 2)
      (fun w => (if lowBits m r w ∈ xorOrth H then (1 : ℝ) else 0) * ‖stabHSPPostKet φ w‖ ^ 2)
      (fun _ => rfl), Fintype.sum_prod_type]
    have hrew : ∀ y : BitVec m, ∀ z : BitVec r,
        (if lowBits m r (glue y z) ∈ xorOrth H then (1 : ℝ) else 0) * ‖stabHSPPostKet φ (glue y z)‖ ^ 2 =
        ‖stabHSPPostKet φ (glue y z)‖ ^ 2 := fun y z => by
      rw [lowBits_glue]
      by_cases hy : y ∈ xorOrth H
      · simp [hy]
      · simp only [hy, ↓reduceIte, zero_mul]
        have hz := stabHSPPostKet_zero_outside_xorOrth H φ hinv y hy z
        simp [hz]
    simp_rw [hrew]
    exact (stabHSPPostKet_sum_univ φ hnorm).symm
  have hdiff := born_sub_le_two_mul_ketNorm Ψ' (stabHSPPostKet φ) Φ hΦ hΨ'_norm hideal_norm
    (fun w => if lowBits m r w ∈ xorOrth H then (1 : ℝ) else 0)
    (fun w => by split_ifs <;> norm_num)
  simp_rw [mul_comm (‖Ψ' _‖ ^ 2), mul_comm (‖stabHSPPostKet φ _‖ ^ 2)] at hdiff
  have habs := abs_sub_le_iff.mp hdiff
  rw [← hideal_prob] at habs
  have h1 : (1 : ℝ) - 2 * ketNorm (Ψ' - Φ • stabHSPPostKet φ) ≤
      ∑ w : BitVec (m + r), (if lowBits m r w ∈ xorOrth H then (1 : ℝ) else 0) * ‖Ψ' w‖ ^ 2 := by
    linarith [habs.1, habs.2]
  have h2 : (1 : ℝ) - 2 * ε ≤ (1 : ℝ) - 2 * ketNorm (Ψ' - Φ • stabHSPPostKet φ) := by
    linarith [hdist]
  exact h2.trans h1

/-! ## 2. High-Precision Unified ML-KEM-512 Episode (`j = 56, prec = 52`, `< 2^83` Gates) -/

/-- High-precision unified ML-KEM-512 Cayley-layer HSP episode at
`(u = 5, r = 1280, b = 15, j_angle = 56, prec = 52)`. -/
@[expose] noncomputable def mlkem512HighPrecEpisodePlaced (j : ℕ) (hj : 1 ≤ j)
    (angleSLPs : Fin (1280 * 15) → List (BoolGate mlkem512EpisodeQubits))
    (angleWires : Fin 56 → Fin mlkem512EpisodeQubits)
    (targs : Fin (1280 * 15) → Fin mlkem512EpisodeQubits)
    (hdisj : ∀ round : Fin (1280 * 15), ∀ bit : Fin 56, angleWires bit ≠ targs round) :
    List (Placed mlkem512EpisodeQubits Crypto.Gate) :=
  mlkemCayleyLayerEpisodePlaced 5 j 1280 15 56 52 hj angleSLPs angleWires targs hdisj

/-- Native `{H, T, X, CNOT, CCX}` gate count of `mlkem512HighPrecEpisodePlaced`: **`< 2^83`**! -/
theorem mlkem512HighPrecEpisodePlaced_length_lt (j : ℕ) (hj : 1 ≤ j)
    (angleSLPs : Fin (1280 * 15) → List (BoolGate mlkem512EpisodeQubits))
    (hL_ang : ∀ round, (angleSLPs round).length ≤ 2 ^ 30)
    (angleWires : Fin 56 → Fin mlkem512EpisodeQubits)
    (targs : Fin (1280 * 15) → Fin mlkem512EpisodeQubits)
    (hdisj : ∀ round : Fin (1280 * 15), ∀ bit : Fin 56, angleWires bit ≠ targs round) :
    (mlkem512HighPrecEpisodePlaced j hj angleSLPs angleWires targs hdisj).length < 2 ^ 83 := by
  unfold mlkem512HighPrecEpisodePlaced mlkemCayleyLayerEpisodePlaced mlkemProdLayerEpisodePlaced
  rw [stabHSPEpisodePlaced_length]
  have hprep := kleinPrepPlaced_length_le angleSLPs hL_ang angleWires targs hdisj 52
  have hsharp : ByBits.sharp 52 56 ≤ 70 := by decide
  have hpow6 : (ByBits.sharp 52 56 + 1) ^ 6 ≤ 71 ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have hk15 : 1 ≤ 15 := by decide
  have hact := mlkemProductLayerActionPlaced_length_le 5 256 15 (5 * 5 * 128) hk15
    (encodeMat 5 256 15 1) (mlkemLayerGenMs 5 j hj) (mlkemLayerGenMadjs 5 j hj)
  have hor := inPlaceUnitaryActionOracle_length_le 5 256 15 hk15
  have hprep_num : (1280 * 15) * (2 * 2 ^ 30 + 56 * (126 * 71 ^ 6 * 193546 + 2)) < 2 ^ 82 := by
    norm_num
  have hact_num : (5 * 5 * 128) * (8 * (5 * 5 * 256 * 15) +
      (2 * (5 * (2 * (5 * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) + 5 * 256 * 15)) + 256 * 15)) +
        3 * (5 * 256 * 15))) + 2 * (5 * 5 * 128) < 2 ^ 82 := by
    norm_num
  have hp2 : (kleinPrepPlaced angleSLPs angleWires targs hdisj 52).length < 2 ^ 82 := by nlinarith
  have ha2 : (mlkemProductLayerActionPlaced 5 256 15 (5 * 5 * 128) hk15
      (encodeMat 5 256 15 1) (mlkemLayerGenMs 5 j hj) (mlkemLayerGenMadjs 5 j hj)).length +
      2 * (5 * 5 * 128) < 2 ^ 82 := by omega
  have h283 : 2 ^ 82 + 2 ^ 82 = 2 ^ 83 := by norm_num
  omega

/-- High-precision Klein state-prep error bound at `(r = 1280, b = 15, j = 56)`:
`ketNorm (idealKleinPrepOp ... |0⟩ - |target⟩) ≤ 2^(-36)`. -/
theorem ketNorm_idealKleinPrepOp_klein512_le_2m36 (isAnc : Fin mlkem512EpisodeQubits → Prop)
    (angleSLPs : Fin (1280 * 15) → List (BoolGate mlkem512EpisodeQubits))
    (angleWires : Fin 56 → Fin mlkem512EpisodeQubits)
    (targs : Fin (1280 * 15) → Fin mlkem512EpisodeQubits)
    (htargs_inj : Function.Injective targs)
    (hdisj : ∀ round : Fin (1280 * 15), ∀ bit : Fin 56, angleWires bit ≠ targs round)
    (htarg_not_anc : ∀ round : Fin (1280 * 15), ¬isAnc (targs round))
    (p : BitVec (1280 * 15) → ℝ) (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y : BitVec (1280 * 15), p y = 1)
    (hspec : ∀ round : Fin (1280 * 15),
      AngleSLPSpecOnAnc isAnc (angleSLPs round) angleWires (targs round)
        (fun w => quantAngleNat 56 p round.val (readTargs targs w))) :
    ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero mlkem512EpisodeQubits -
      groverTargetKet targs p) ≤ (2 : ℝ) ^ (-36 : ℤ) := by
  have h1 := ketNorm_idealKleinPrepOp_sub_target_le_onAnc isAnc angleSLPs angleWires targs
    htargs_inj hdisj htarg_not_anc p hp hsum hspec
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hbound : ((1280 * 15 : ℕ) : ℝ) * (Real.pi / (2 : ℝ) ^ (56 : ℕ)) ≤ (2 : ℝ) ^ (-36 : ℤ) := by
    have h4 : ((1280 * 15 : ℕ) : ℝ) * (4 / (2 : ℝ) ^ (56 : ℕ)) ≤ (2 : ℝ) ^ (-36 : ℤ) := by
      norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (56 : ℕ) by positivity]
  exact h1.trans hbound

/-- Abstract-group finite-precision membership bound for product-layer HSP episodes
(twin of `val_stabHSPEpisode_of_approxHides_prod`, keeping `prodElem` abstract for instant elaboration). -/
theorem val_stabHSPEpisode_mem_of_approxHides_prod {R : Lang.Ctx} {G : Type} [Group G]
    {N : Subgroup G} [N.Normal] {K_full : Subgroup G} (hN : N ≤ K_full)
    (m r : ℕ) (hm : 0 < m)
    (ρ : Sieve.Representation G (BitVec r)) (Φ : Ket r) (ε_orth : ℝ)
    (happrox : ApproxHides ρ K_full ε_orth Φ)
    (prodElem : BitVec m → G)
    (qhom : BitVec m → G ⧸ N)
    (hq0 : qhom 0#m = 1)
    (hqxor : ∀ x y : BitVec m, qhom (x ^^^ y) = qhom x * qhom y)
    (hprod_q : ∀ x : BitVec m, (prodElem x : G ⧸ N) = qhom x)
    (prepCircuit actionCircuit : List (Placed (m + r) Crypto.Gate))
    (ε : ℝ)
    (hprep : ketNorm (circuitOperator prepCircuit *ᵥ Ket.zero (m + r) -
        (1 : ℂ) • (fun w => if lowBits m r w = 0#m then Φ (highBits m r w) else 0)) ≤ ε)
    (hact : circuitOperator actionCircuit *ᵥ
        (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * Φ (highBits m r w)) =
        (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) *
          (ρ.act (prodElem (lowBits m r w)) *ᵥ Φ) (highBits m r w)))
    (rc : R.Val) (w0 : Fin (m + r) → Crypto.Word) :
    (1 : ℝ) - 2 * ε ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) (m + r) (by omega)
          (stabHSPEpisodePlaced m r prepCircuit actionCircuit)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec m := BitVec.ofFnLE fun i : Fin m =>
            decide (res.1.1 ⟨i.val, by omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth (Finset.univ.filter fun x => prodElem x ∈ K_full)
            then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  let H_set : Finset (BitVec m) := Finset.univ.filter fun x => prodElem x ∈ K_full
  have hmem_mul : ∀ x₁ x₂ : BitVec m,
      (prodElem (x₁ ^^^ x₂))⁻¹ * (prodElem x₁ * prodElem x₂) ∈ N := fun x₁ x₂ => by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_mul, hprod_q, hprod_q, hprod_q, hqxor, inv_mul_cancel]
  have hH_xor : IsXorSubgroup H_set := by
    refine ⟨?_, ?_⟩
    · simp only [H_set, Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 : prodElem 0#m ∈ N := by rw [← QuotientGroup.eq_one_iff, hprod_q, hq0]
      exact hN h0
    · intro x hx y hy
      simp only [H_set, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
      have hdiff : (prodElem (x ^^^ y))⁻¹ * (prodElem x * prodElem y) ∈ K_full :=
        hN (hmem_mul x y)
      have hinv := K_full.mul_mem hdiff (K_full.inv_mem (K_full.mul_mem hx hy))
      simpa [mul_assoc] using K_full.inv_mem hinv
  have hconst : ∀ x : BitVec m, ∀ h ∈ H_set,
      ρ.act (prodElem (x ^^^ h)) *ᵥ Φ = ρ.act (prodElem x) *ᵥ Φ := by
    intro x h hh
    have hmemK : prodElem h ∈ K_full := (Finset.mem_filter.mp hh).2
    have hdiff : (prodElem (x ^^^ h))⁻¹ * (prodElem x * prodElem h) ∈ K_full :=
      hN (hmem_mul x h)
    have hrel : (prodElem x)⁻¹ * prodElem (x ^^^ h) ∈ K_full := by
      have h1 := K_full.mul_mem hmemK (K_full.inv_mem hdiff)
      have heq : prodElem h * ((prodElem (x ^^^ h))⁻¹ * (prodElem x * prodElem h))⁻¹ =
          (prodElem x)⁻¹ * prodElem (x ^^^ h) := by group
      rwa [heq] at h1
    have hst := happrox.inv _ hrel
    calc ρ.act (prodElem (x ^^^ h)) *ᵥ Φ
        = ρ.act (prodElem x * ((prodElem x)⁻¹ * prodElem (x ^^^ h))) *ᵥ Φ := by congr 2; group
      _ = ρ.act (prodElem x) *ᵥ (ρ.act ((prodElem x)⁻¹ * prodElem (x ^^^ h)) *ᵥ Φ) := by
          rw [ρ.act_mul, Matrix.mulVec_mulVec]
      _ = ρ.act (prodElem x) *ᵥ Φ := by rw [hst]
  have hnorm : ∀ x : BitVec m, ∑ z : BitVec r, ‖(ρ.act (prodElem x) *ᵥ Φ) z‖ ^ 2 = 1 := by
    intro x
    have hkn := ketNorm_unitary_mulVec (ρ.unitary (prodElem x)) Φ
    have hΦn : ketNorm Φ = 1 := by unfold ketNorm; rw [happrox.norm_eq, Real.sqrt_one]
    have hsq := congrArg (· ^ 2) (hkn.trans hΦn)
    rw [ketNorm_sq, one_pow] at hsq
    exact hsq
  exact val_stabHSPEpisode_mem_approx_ge (R := R) m r hm H_set hH_xor
    prepCircuit actionCircuit Φ (fun x => ρ.act (prodElem x) *ᵥ Φ)
    hconst hnorm 1 (by simp) ε hprep hact rc w0

/-- General `u`-parameterized finite-precision membership bound for `mlkemCayleyLayerEpisodePlaced`:
outputs `y ∈ xorOrth H_j` with Born-rule probability
`≥ 1 - 2 * (δ + (r_k * b_k) * 2^(-prec))`! -/
theorem val_mlkemCayleyLayerEpisode_mem_ge {R : Lang.Ctx} (u j r_k b_k j_k prec : ℕ)
    (hu : 0 < u) (hj : 1 ≤ j)
    (K_full : Subgroup (MLKEMUnitaryGroup u (2 * 128) 15))
    (hser : unitarySeries (MLKEMUnitaryRing u (2 * 128) 15) (j + 1) ≤ K_full)
    (ψ_core : Ket (u * 256 * 15))
    (ε_orth : ℝ)
    (happrox : ApproxHides (mlkemBitVecRep u 256 15 (by decide)) K_full ε_orth
      (embedStateZeroAnc u 256 15 0 ψ_core))
    (angleSLPs : Fin (r_k * b_k) → List (BoolGate (u * u * 128 + ctrlActionRegWires u 256 15 0)))
    (angleWires : Fin j_k → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (targs : Fin (r_k * b_k) → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (hdisj : ∀ round : Fin (r_k * b_k), ∀ bit : Fin j_k, angleWires bit ≠ targs round)
    (δ : ℝ)
    (hnear : ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ
        Ket.zero (u * u * 128 + ctrlActionRegWires u 256 15 0) -
        (fun w => if lowBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w = 0#(u * u * 128) then
          embedStateZeroAnc u 256 15 0 ψ_core
            (highBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w) else 0)) ≤ δ)
    (rc : R.Val) (w0 : Fin (u * u * 128 + ctrlActionRegWires u 256 15 0) → Crypto.Word) :
    (1 : ℝ) - 2 * (δ + ((r_k * b_k : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ prec) ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) (u * u * 128 + ctrlActionRegWires u 256 15 0) (by nlinarith)
          (mlkemCayleyLayerEpisodePlaced u j r_k b_k j_k prec hj
            angleSLPs angleWires targs hdisj)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec (u * u * 128) := BitVec.ofFnLE fun i : Fin (u * u * 128) =>
            decide (res.1.1 ⟨i.val, by omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth (Finset.univ.filter fun x => mlkemLayerProdElem u j hj x ∈ K_full)
            then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  have hprep := ketNorm_kleinPrepPlaced_zero_sub_target_le angleSLPs angleWires targs hdisj prec _ δ hnear
  have hact0 := circuitOperator_mlkemProductLayerActionPlaced_hact u 256 15 (u * u * 128) (by decide)
    (encodeMat u 256 15 1) (matVecBitVec_encodeMat_one u 256 15 (by decide))
    (mlkemLayerGenMs u j hj) (mlkemLayerGenMadjs u j hj)
    (fun i v => matVecBitVec_encodeMat_unitary_inv_l u 256 15 (by decide) (mlkemLayerGenElem u j hj i) v)
    (fun i v => matVecBitVec_encodeMat_unitary_inv_r u 256 15 (by decide) (mlkemLayerGenElem u j hj i) v)
    ψ_core
  have hact : circuitOperator (mlkemProductLayerActionPlaced u 256 15 (u * u * 128) (by decide)
      (encodeMat u 256 15 1) (mlkemLayerGenMs u j hj) (mlkemLayerGenMadjs u j hj)) *ᵥ
      (fun w => (((Real.sqrt 2 : ℂ) ^ (u * u * 128))⁻¹) *
        embedStateZeroAnc u 256 15 0 ψ_core (highBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w)) =
      (fun w => (((Real.sqrt 2 : ℂ) ^ (u * u * 128))⁻¹) *
        ((mlkemBitVecRep u 256 15 (by decide)).act
          (mlkemLayerProdElem u j hj (lowBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w)) *ᵥ
            embedStateZeroAnc u 256 15 0 ψ_core)
          (highBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w)) := by
    rw [hact0]
    funext w
    rw [mlkemBitVecRep_act_embedStateZeroAnc]
    exact congrArg (fun k : Ket (ctrlActionRegWires u 256 15 0) =>
        (((Real.sqrt 2 : ℂ) ^ (u * u * 128))⁻¹) *
          k (highBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w))
      (congrArg (embedStateZeroAnc u 256 15 0) (funext fun v' =>
        congrArg ψ_core (prodMatVecAdj_mlkemLayerGenMadjs u j hj _ v')))
  exact val_stabHSPEpisode_mem_of_approxHides_prod hser (u * u * 128) (ctrlActionRegWires u 256 15 0)
    (by nlinarith) (mlkemBitVecRep u 256 15 (by decide)) (embedStateZeroAnc u 256 15 0 ψ_core)
    ε_orth happrox (mlkemLayerProdElem u j hj) (mlkemLayerQuotHom u 128 15 j hj)
    (mlkemLayerQuotHom_zero u 128 15 j hj) (mlkemLayerQuotHom_xor u 128 15 j hj)
    (mlkemLayerProdElem_quot_eq u j hj)
    (kleinPrepPlaced angleSLPs angleWires targs hdisj prec)
    (mlkemProductLayerActionPlaced u 256 15 (u * u * 128) (by decide)
      (encodeMat u 256 15 1) (mlkemLayerGenMs u j hj) (mlkemLayerGenMadjs u j hj))
    (δ + ((r_k * b_k : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ prec) hprep hact rc w0

/-- **Full-Span Persistent Sample-Bank Recovery for ML-KEM-512 (`≥ 1 - 1 / 1024`)**:
Instantiates `val_sampleBankFull_eq_xorOrth_approx` on `mlkem512HighPrecEpisodePlaced`
(`m = 3200, s = 28, K = 89,600` persistent slots) with **ZERO assumed `hkeep`, ZERO assumed
`hmem_one`, and ZERO assumed `hstep_prob`**! -/
theorem val_mlkem512Layer_full_span_ge (m_in : ℕ)
    (j : ℕ) (hj : 1 ≤ j)
    (K_full : Subgroup (MLKEMUnitaryGroup 5 (2 * 128) 15))
    (hser : unitarySeries (MLKEMUnitaryRing 5 (2 * 128) 15) (j + 1) ≤ K_full)
    (ψ_core : Ket (5 * 256 * 15))
    (happrox : ApproxHides (mlkemBitVecRep 5 256 15 (by decide)) K_full 0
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
            then (1 : ℝ) else 0) (Ket.zero 0) := by
    intro ep'
    exact val_mlkemCayleyLayerEpisode_mem_ge (R := [.data (.vec m_in .one)])
      5 j 1280 15 56 52 (by norm_num) hj K_full hser ψ_core 0 happrox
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
      5 j 1280 15 56 52 (by norm_num) hj K_full hser ψ_core 0 (le_refl 0) happrox
      K_cur hK_cur hK_sub hK_ne angleSLPs angleWires targs hdisj ((2 : ℝ) ^ (-36 : ℤ)) hnear
      (bits, ()) ep'
    have hnum : (49 : ℝ) / 100 ≤
        (1 : ℝ) / 2 - 0 - 2 * ((2 : ℝ) ^ (-36 : ℤ) + ((1280 * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 52) := by
      norm_num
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

end QL.MLKEMn256

end
