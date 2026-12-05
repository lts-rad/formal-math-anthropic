/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectInPlaceLayerHSP
public import QL.MLKEMn256.MLKEMDirectPlacedBridge
public import QL.MLKEMn256.MLKEMDirectKleinSampler
import Crypto.Quantum.Bank.OnQubits

/-!
# End-to-End `Crypto.Lang` Stabilizer HSP Episode for Arbitrary Quantum States

Assembles a complete `Crypto.Lang` quantum stabilizer HSP episode
`stabHSPEpisodePlaced m r prepCircuit actionCircuit := prepCircuit ++ hadamardLowPlaced m r ++ actionCircuit ++ hadamardLowPlaced m r`
from ANY approximate state-preparation circuit `prepCircuit` (such as `kleinPrepPlaced`,
`MLKEMDirectKleinSampler.lean`) and ANY in-place unitary group action circuit `actionCircuit`
(such as `inPlaceUnitaryActionOracle`, `MLKEMDirectInPlaceUnitary.lean`):

1. **`hadamardLowPlaced m r`**: `H^{⊗m} ⊗ I_r` on the low `m` wires of `m + r` qubits, proved
   equal to `unitaryOfGates (hadamardLayer (m + r) m _)` via `unitaryOfGates_ofPlacedList`,
   giving `hadamardLowPlaced_mulVec` directly from `hadamardLayer_mulVec` (`MLKEMDirectHadamard.lean`).
2. **`val_stabHSPEpisode_outside_ge`**: end-to-end `Crypto.Lang` Born-rule theorem — if
   `prepCircuit` prepares `|0^m⟩ ⊗ |ψ_ideal⟩` within ket-norm error `ε` (up to global phase `Φ`),
   `actionCircuit` maps `2^(-m/2) ∑_x |x⟩ ⊗ |ψ_ideal⟩ ↦ 2^(-m/2) ∑_x |x⟩ ⊗ |φ x⟩`, and `φ`
   hides subgroup `H ≤ (BitVec m, ⊕)`, then `compilePlacedEpisode` yields `y ∈ xorOrth H \ K`
   with Born-rule probability **`≥ 1/2 - 2 * ε`** (`≥ 1/4` whenever `ε ≤ 1/8`!).
3. **`stabHSPEpisodePlaced_length`**: exact gate count `prepCircuit.length + actionCircuit.length + 2 * m`,
   combining with `kleinPrep256_concrete_budgets` (`< 2^75`) and `inPlaceUnitaryActionOracle256_length_lt`
   (`< 2^36`) to **`< 2^76`** native `{H, T, X, CNOT, CCX}` gates per full stabilizer HSP episode!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. Hadamard Layer `H^{⊗m} ⊗ I_r` on the Low `m` Qubits -/

/-- Hadamard layer `H^{⊗m} ⊗ I_r` on the first `m` qubits of `m + r` qubits. -/
@[expose] def hadamardLowPlaced (m r : ℕ) : List (Placed (m + r) Crypto.Gate) :=
  (List.finRange m).map fun j =>
    ⟨.h, ![⟨j.val, by omega⟩], singleWire_injective ⟨j.val, by omega⟩⟩

theorem hadamardLowPlaced_length (m r : ℕ) : (hadamardLowPlaced m r).length = m := by
  simp [hadamardLowPlaced]

/-- Helper: `circuitOperator l` is unitary for every `l : List (Placed n Crypto.Gate)`. -/
theorem circuitOperator_isUnitary {n : ℕ} (l : List (Placed n Crypto.Gate)) :
    (circuitOperator l)ᴴ * circuitOperator l = 1 :=
  circuitOp_isUnitary l

/-- `ofPlacedList (hadamardLowPlaced m r)` equals `hadamardLayer (m + r) m (Nat.le_add_right m r)`! -/
private lemma ofPlacedList_hadamardLowPlaced (m r : ℕ) :
    ofPlacedList (hadamardLowPlaced m r) = hadamardLayer (m + r) m (Nat.le_add_right m r) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ m),
      ofPlacedList ((List.finRange k).map fun j : Fin k =>
        (⟨.h, ![⟨j.val, by omega⟩], singleWire_injective ⟨j.val, by omega⟩⟩ : Placed (m + r) Crypto.Gate)) =
      hadamardLayer (m + r) k (by omega) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hfin : List.finRange (k + 1) =
          (List.finRange k).map (Fin.castLE (Nat.le_succ k)) ++ [⟨k, Nat.lt_succ_self k⟩] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange,
            List.getElem_map, List.getElem_singleton]
          split_ifs with hi
          · exact Fin.ext rfl
          · have hik : i = k := by simp at h1; omega
            subst hik; exact Fin.ext rfl
      rw [hfin, List.map_append, List.map_map, List.map_singleton]
      unfold ofPlacedList
      rw [List.map_append, List.map_singleton]
      have hpre : ((List.finRange k).map ((fun j : Fin (k + 1) =>
            (⟨.h, ![⟨j.val, by omega⟩], singleWire_injective ⟨j.val, by omega⟩⟩ : Placed (m + r) Crypto.Gate)) ∘
            Fin.castLE (Nat.le_succ k))).map ofPlaced =
          ofPlacedList ((List.finRange k).map fun j : Fin k =>
            (⟨.h, ![⟨j.val, by omega⟩], singleWire_injective ⟨j.val, by omega⟩⟩ : Placed (m + r) Crypto.Gate)) := rfl
      rw [hpre, ih (by omega)]
      simp only [hadamardLayer, ofPlaced, directH]
      congr 2
      have hw : (![⟨k, by omega⟩] : Fin 1 → Fin (m + r)) = fun _ => ⟨k, by omega⟩ := by
        funext i; fin_cases i; rfl
      simp [hw]
  exact hgen m le_rfl

/-- Exact action of `hadamardLowPlaced m r` on ANY ket `ψ : Ket (m + r)`:
`((circuitOperator (hadamardLowPlaced m r)) *ᵥ ψ) w = (√2)^(-m) * ∑ x : BitVec m, (-1)^(bitInner (lowBits m r w) x) * ψ (glue x (highBits m r w))`! -/
theorem hadamardLowPlaced_mulVec (m r : ℕ) (ψ : Ket (m + r)) (w : BitVec (m + r)) :
    (circuitOperator (hadamardLowPlaced m r) *ᵥ ψ) w =
      (((Real.sqrt 2 : ℂ) ^ m)⁻¹) *
        ∑ x : BitVec m,
          (if bitInner (lowBits m r w) x then (-1 : ℂ) else 1) *
            ψ (glue x (highBits m r w)) := by
  rw [← unitaryOfGates_ofPlacedList, ofPlacedList_hadamardLowPlaced,
    hadamardLayer_mulVec m (Nat.le_add_right m r) ψ w]
  rw [inv_pow]
  congr 1
  -- Bijection between `{v : BitVec (m + r) | ∀ j ≥ m, v[j] = w[j]}` and `x : BitVec m` via `x ↦ glue x (highBits m r w)`
  have hbij := Fintype.sum_equiv (Equiv.ofBijective (fun p : BitVec m × BitVec r => glue p.1 p.2)
    ⟨fun a b hab => by
      have h1 := congrArg (lowBits m r) hab
      have h2 := congrArg (highBits m r) hab
      rw [lowBits_glue, lowBits_glue] at h1
      rw [highBits_glue, highBits_glue] at h2
      exact Prod.ext h1 h2,
     fun v => ⟨(lowBits m r v, highBits m r v), glue_low_high v⟩⟩)
    (fun p : BitVec m × BitVec r =>
      if (∀ j, m ≤ j → (glue p.1 p.2).getLsbD j = w.getLsbD j) then
        phaseSign (bitInnerBelow w (glue p.1 p.2) m) * ψ (glue p.1 p.2)
      else 0)
    (fun v : BitVec (m + r) =>
      if (∀ j, m ≤ j → v.getLsbD j = w.getLsbD j) then
        phaseSign (bitInnerBelow w v m) * ψ v
      else 0)
    (fun _ => rfl)
  rw [← hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcond : ∀ z : BitVec r,
      (∀ j, m ≤ j → (glue x z).getLsbD j = w.getLsbD j) ↔ z = highBits m r w := by
    intro z
    constructor
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [getLsbD_highBits _ _ hj]
      have hm := h (m + j) (Nat.le_add_right m j)
      have hn : ¬(m + j < m) := by omega
      have hsub : m + j - m = j := by omega
      simpa only [glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, hn, hsub, ↓reduceIte] using hm
    · rintro rfl j hj
      by_cases hlt : j < m + r
      · have hn : ¬(j < m) := by omega
        have hjr : j - m < r := by omega
        simp only [glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, hn, ↓reduceIte,
          getLsbD_highBits _ _ hjr]
        congr 1; omega
      · have hge : m + r ≤ j := Nat.le_of_not_lt hlt
        rw [BitVec.getLsbD_of_ge (glue x (highBits m r w)) j hge, BitVec.getLsbD_of_ge w j hge]
  simp_rw [hcond]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hbi : bitInnerBelow w (glue x (highBits m r w)) m = bitInner (lowBits m r w) x := by
    have hgen : ∀ t ≤ m, bitInnerBelow w (glue x (highBits m r w)) t = bitInnerBelow (lowBits m r w) x t := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t iht =>
        intro ht
        have hlt : t < m := by omega
        rw [bitInnerBelow, bitInnerBelow, iht (by omega), getLsbD_lowBits _ _ hlt]
        simp only [glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, hlt, ↓reduceIte]
    exact hgen m le_rfl
  rw [hbi]
  cases bitInner (lowBits m r w) x <;> simp [phaseSign]

/-! ## 2. Complete Stabilizer HSP Episode & End-to-End `Crypto.Lang` Born-Rule Theorem -/

/-- Complete `Crypto.Lang` stabilizer HSP circuit on `m + r` qubits:
`prepCircuit` → `H^{⊗m} ⊗ I_r` → `actionCircuit` → `H^{⊗m} ⊗ I_r`. -/
@[expose] def stabHSPEpisodePlaced (m r : ℕ)
    (prepCircuit actionCircuit : List (Placed (m + r) Crypto.Gate)) :
    List (Placed (m + r) Crypto.Gate) :=
  prepCircuit ++ hadamardLowPlaced m r ++ actionCircuit ++ hadamardLowPlaced m r

theorem stabHSPEpisodePlaced_length (m r : ℕ)
    (prepCircuit actionCircuit : List (Placed (m + r) Crypto.Gate)) :
    (stabHSPEpisodePlaced m r prepCircuit actionCircuit).length =
      prepCircuit.length + actionCircuit.length + 2 * m := by
  unfold stabHSPEpisodePlaced
  rw [List.length_append, List.length_append, List.length_append, hadamardLowPlaced_length]
  omega

/-- **End-to-End `Crypto.Lang` Stabilizer HSP Born-Rule Theorem**:
If:
1. `prepCircuit` prepares `|0#m⟩ ⊗ |ψ_ideal⟩` within ket-norm error `ε` (up to global phase `Φ`),
2. `actionCircuit` maps `2^(-m/2) ∑_x |x⟩ ⊗ |ψ_ideal⟩ ↦ 2^(-m/2) ∑_x |x⟩ ⊗ |φ x⟩`, and
3. `φ : BitVec m → Ket r` hides subgroup `H ≤ (BitVec m, ⊕)`,
then running `compilePlacedEpisode` on `stabHSPEpisodePlaced m r prepCircuit actionCircuit`
in `Crypto.Lang` yields a measurement whose low `m` bits lie in `xorOrth H \ K` with
Born-rule probability **`≥ 1/2 - 2 * ε`**! -/
theorem val_stabHSPEpisode_outside_ge {R : Lang.Ctx} (m r : ℕ) (hm : 0 < m)
    (H K : Finset (BitVec m))
    (hH : IsXorSubgroup H) (hK : IsXorSubgroup K)
    (hK_sub : K ⊆ xorOrth H) (hK_ne : K ≠ xorOrth H)
    (prepCircuit actionCircuit : List (Placed (m + r) Crypto.Gate))
    (ψ_ideal : Ket r) (φ : BitVec m → Ket r)
    (hinv : ∀ x : BitVec m, ∀ h ∈ H, φ (x ^^^ h) = φ x)
    (horth : ∀ x₁ x₂ : BitVec m, (x₁ ^^^ x₂) ∉ H → ∑ z : BitVec r, star (φ x₁ z) * φ x₂ z = 0)
    (hnorm : ∀ x : BitVec m, ∑ z : BitVec r, ‖φ x z‖ ^ 2 = 1)
    (Φ : ℂ) (hΦ : ‖Φ‖ = 1) (ε : ℝ)
    (hprep : ketNorm (circuitOperator prepCircuit *ᵥ Ket.zero (m + r) -
        Φ • (fun w => if lowBits m r w = 0#m then ψ_ideal (highBits m r w) else 0)) ≤ ε)
    (hact : circuitOperator actionCircuit *ᵥ
        (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * ψ_ideal (highBits m r w)) =
        (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * φ (lowBits m r w) (highBits m r w)))
    (rc : R.Val) (w0 : Fin (m + r) → Crypto.Word) :
    (1 : ℝ) / 2 - 2 * ε ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) (m + r) (by omega)
          (stabHSPEpisodePlaced m r prepCircuit actionCircuit)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec m := BitVec.ofFnLE fun i : Fin m =>
            decide (res.1.1 ⟨i.val, by omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth H \ K then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  let U_ep := circuitOperator (stabHSPEpisodePlaced m r prepCircuit actionCircuit)
  let Ψ' : Ket (m + r) := U_ep *ᵥ Ket.zero (m + r)
  let U_tail := circuitOperator (hadamardLowPlaced m r ++ actionCircuit ++ hadamardLowPlaced m r)
  -- Step 1: `U_tail` maps `|0#m⟩ ⊗ ψ_ideal` EXACTLY to `stabHSPPostKet φ`!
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
      rw [hsum]
      have hbi0 : bitInner (lowBits m r w) 0#m = false := by
        suffices ∀ t, bitInnerBelow (lowBits m r w) 0#m t = false from this m
        intro t; induction t with
        | zero => rfl
        | succ t iht => simp [bitInnerBelow, iht]
      simp [hbi0]
    rw [hH1, hact]
    funext w
    rw [hadamardLowPlaced_mulVec]
    unfold stabHSPPostKet
    have hsqrt2 : ((Real.sqrt 2 : ℂ) ^ m)⁻¹ * ((Real.sqrt 2 : ℂ) ^ m)⁻¹ = ((2 : ℂ) ^ m)⁻¹ := by
      rw [← mul_inv, ← mul_pow]
      have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
      rw [hs]
    have hpull : ∀ x : BitVec m,
        (if bitInner (lowBits m r w) x then (-1 : ℂ) else 1) *
          (((Real.sqrt 2 : ℂ) ^ m)⁻¹ * φ (lowBits m r (glue x (highBits m r w))) (highBits m r (glue x (highBits m r w)))) =
        (((Real.sqrt 2 : ℂ) ^ m)⁻¹) *
          ((if bitInner (lowBits m r w) x then (-1 : ℂ) else 1) * φ x (highBits m r w)) := by
      intro x; rw [lowBits_glue, highBits_glue]; ring
    simp_rw [hpull, ← Finset.mul_sum, ← mul_assoc, hsqrt2]
  -- Step 2: By unitarity of `U_tail`, `ketNorm (Ψ' - Φ • stabHSPPostKet φ) ≤ ε`!
  have hclose : ketNorm (Ψ' - Φ • stabHSPPostKet φ) ≤ ε := by
    have hU_eq : Ψ' = U_tail *ᵥ (circuitOperator prepCircuit *ᵥ Ket.zero (m + r)) := by
      unfold Ψ' U_ep stabHSPEpisodePlaced U_tail
      rw [List.append_assoc, List.append_assoc, circuitOp_append, ← Matrix.mulVec_mulVec,
        ← List.append_assoc]
    have hsub : Ψ' - Φ • stabHSPPostKet φ =
        U_tail *ᵥ (circuitOperator prepCircuit *ᵥ Ket.zero (m + r) -
          Φ • (fun w => if lowBits m r w = 0#m then ψ_ideal (highBits m r w) else 0)) := by
      rw [hU_eq, ← htail_ideal, Matrix.mulVec_sub, Matrix.mulVec_smul]
    rw [hsub, ketNorm_unitary_mulVec (circuitOperator_isUnitary _)]
    exact hprep
  -- Step 3: `ketNorm Ψ' = 1` by unitarity of `U_ep`!
  have hΨ'_norm : ketNorm Ψ' = 1 := by
    unfold Ψ'
    rw [ketNorm_unitary_mulVec (circuitOperator_isUnitary _), ketNorm_zero_ket]
  -- Step 4: Connect `Comp.val` via `val_compilePlacedEpisode` and apply `stabHSPPostKet_born_outside_approx_ge`!
  have hval := val_compilePlacedEpisode (R := R) (m + r) (by omega)
    (stabHSPEpisodePlaced m r prepCircuit actionCircuit) rc w0
    (fun res =>
      let y : BitVec m := BitVec.ofFnLE fun i : Fin m => decide (res ⟨i.val, by omega⟩ = (1 : Crypto.Word))
      if y ∈ xorOrth H \ K then (1 : ℝ) else 0)
  have hborn := stabHSPPostKet_born_outside_approx_ge hm H K hH hK hK_sub hK_ne
    φ hinv horth hnorm Ψ' hΨ'_norm Φ hΦ ε hclose
  refine (hborn.trans (le_of_eq ?_)).trans_eq hval.symm
  refine Finset.sum_congr rfl fun x _ => ?_
  have hlow : (BitVec.ofFnLE fun i : Fin m => decide (bitW (x.getLsbD i.val) = (1 : Crypto.Word))) = lowBits m r x := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have h1 := Crypto.getLsbD_toBV (fun i : Fin m => decide (bitW (x.getLsbD i.val) = (1 : Crypto.Word))) j
    rw [show (BitVec.ofFnLE _).getLsbD j = _ from h1, dite_eq_left hj, getLsbD_lowBits _ _ hj]
    cases x.getLsbD j <;> decide
  dsimp only
  rw [hlow, mul_comm]

end QL.MLKEMn256

end
