/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectKannanPrep
public import QL.MLKEMn256.MLKEMDirectKleinWired

/-!
# Stage 2a Unentangled Kannan Pushforward Circuit & `hnear ≤ 2^(-36)` State Prep

Completes the unitary pushforward and classically-controlled `X` public-key loading layer
of Stage 2a (`MLKEMDirectStage2Prep`):

1. **`loadPrefixSLP` (`List (BoolGate N)`)**:
   Applies `.not ⟨i, _⟩` for every bit `i < W` where `bits.getLsbD i = true` (`length ≤ W`).
   Proves `evalBoolSLP_loadPrefixSLP` (exact XOR into the `[0 .. W)` prefix, hence exact
   involution `0#W ↦ bits` and `bits ↦ 0#W`).

2. **`kannanPushforwardSLP` & `kannanPushforwardPlaced`**:
   Composes `loadPrefixSLP (glue M M_inv) ++ inPlaceUnitaryActionSLP ++ loadPrefixSLP (glue M M_inv)`
   for the Kannan basis `M = encodeMat (kannanMatMod2pK d 256 15 3329 A t)` and its exact
   closed-form mod-`2^15` inverse `M_inv = encodeMat (kannanMatInvMod2pK d 256 15 29441 A t)`.
   Proves:
   - **`circuitOperator_kannanPushforwardPlaced_superposition`**:
     maps `∑ v, ψ_coord v • |0, 0, v, 0, 0⟩` to `∑ v, ψ_coord v • |0, 0, B_K · v mod 2^15, 0, 0⟩`
     with **zero** matrix-register leftovers, **zero** ancilla entanglement, and **zero** error.
   - **`circuitOperator_kannanPushforwardPlaced_unitary`**: `Uᴴ * U = 1` (hence exact L2 error
     preservation via `ketNorm_unitary_mulVec_sub`).
   - **`kannanPushforwardSLP_length_le`**: exact native gate-count overhead `≤ 4 * u^2 * n * k`.

3. **`ketNorm_idealKleinPrepOp_klein_le_2m36`**:
   Upgrades `ketNorm_idealKleinPrepOp_kleinAngleSLP_le_2m10` from `j = 28` (`≤ 2^(-10)`) to
   **`j = 56`** (`≤ 2^(-36)` for `r ≤ 2304, b = 15`), matching the exact `hnear ≤ 2^(-36)` budget
   of `MLKEM512LayerRecovery.lean` and `MLKEM768And1024LayerRecovery.lean`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL QL.ByBits Matrix Real
open scoped Classical BigOperators

/-! ## 1. Prefix `X`-Load `BoolSLP` (Exact Involution on `[0 .. W)`) -/

/-- `BoolSLP` loading a classical `W`-bit string `bits` into the `[0 .. W)` prefix of an
`N`-qubit register (`W ≤ N`) via `.not` (`X`) gates on the `1`-bits of `bits`. -/
@[expose] def loadPrefixSLP (N W : ℕ) (hW : W ≤ N) (bits : BitVec W) : List (BoolGate N) :=
  (List.finRange W).filterMap fun i =>
    if bits.getLsbD i.val then some (.not ⟨i.val, Nat.lt_of_lt_of_le i.isLt hW⟩) else none

theorem loadPrefixSLP_length_le (N W : ℕ) (hW : W ≤ N) (bits : BitVec W) :
    (loadPrefixSLP N W hW bits).length ≤ W := by
  unfold loadPrefixSLP
  calc ((List.finRange W).filterMap _).length ≤ (List.finRange W).length := List.length_filterMap_le _ _
    _ = W := List.length_finRange

/-- Exact bit-level semantics of `loadPrefixSLP`: flips bit `p` iff `p < W` and `bits.getLsbD p = true`. -/
theorem evalBoolSLP_loadPrefixSLP_getLsbD (N W : ℕ) (hW : W ≤ N) (bits : BitVec W)
    (v : BitVec N) (p : ℕ) (hp : p < N) :
    (evalBoolSLP (loadPrefixSLP N W hW bits) v).getLsbD p =
      if p < W then (v.getLsbD p ^^ bits.getLsbD p) else v.getLsbD p := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ W),
      let L := ((List.finRange W).take k).filterMap fun i =>
        if bits.getLsbD i.val then some (BoolGate.not ⟨i.val, Nat.lt_of_lt_of_le i.isLt hW⟩) else none
      (evalBoolSLP L v).getLsbD p =
        if p < k then (v.getLsbD p ^^ bits.getLsbD p) else v.getLsbD p := by
    intro k; induction k with
    | zero => intro _; simp [evalBoolSLP]
    | succ s ih =>
      intro hs
      have hlen : s < (List.finRange W).length := by rw [List.length_finRange]; omega
      have htake : (List.finRange W).take (s + 1) = (List.finRange W).take s ++ [⟨s, hs⟩] := by
        rw [List.take_succ_eq_append_getElem hlen]; simp
      dsimp only
      rw [htake, List.filterMap_append, evalBoolSLP_append]
      have hih := ih (by omega)
      dsimp only at hih
      by_cases hbs : bits.getLsbD s = true
      · simp only [List.filterMap_cons, List.filterMap_nil, hbs, ↓reduceIte, evalBoolSLP,
          List.foldl_cons, List.foldl_nil, evalBoolGate]
        have htog : ∀ (u : BitVec N), (toggleBit u s).getLsbD p =
            if p = s then !u.getLsbD p else u.getLsbD p := fun u => by
          simp only [toggleBit, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
            BitVec.getLsbD_ofNat, hp, decide_true, Bool.true_and]
          by_cases hps : p = s
          · subst hps; simp [Nat.pos_of_ne_zero (by omega : N ≠ 0)]
          · by_cases hlt : p < s
            · simp [hps, hlt]
            · have hne : p - s ≠ 0 := by omega
              have htb : Nat.testBit 1 (p - s) = false := by
                cases h : Nat.testBit 1 (p - s) with
                | false => rfl
                | true => exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h) hne
              simp [hps, hlt, htb]
        rw [htog, hih]
        by_cases hps : p = s
        · subst hps
          simp [hbs]
        · by_cases hlt : p < s
          · have hlt' : p < s + 1 := by omega
            simp [hps, hlt, hlt']
          · have hnlt' : ¬p < s + 1 := by omega
            simp [hps, hlt, hnlt']
      · simp only [Bool.not_eq_true] at hbs
        simp only [List.filterMap_cons, List.filterMap_nil, hbs, Bool.false_eq_true, ↓reduceIte,
          evalBoolSLP]
        rw [hih]
        by_cases hps : p = s
        · subst hps; simp [hbs]
        · by_cases hlt : p < s
          · have hlt' : p < s + 1 := by omega
            simp [hlt, hlt']
          · have hnlt' : ¬p < s + 1 := by omega
            simp [hlt, hnlt']
  have hW' := hgen W le_rfl
  dsimp only at hW'
  have htakeW : (List.finRange W).take W = List.finRange W := by
    rw [List.take_of_length_le]; rw [List.length_finRange]
  rw [htakeW] at hW'
  exact hW'

/-- Loading `bits` onto `glue 0#W rest` produces `glue bits rest`. -/
theorem evalBoolSLP_loadPrefixSLP_zero {W R : ℕ} (bits : BitVec W) (rest : BitVec R) :
    evalBoolSLP (loadPrefixSLP (W + R) W (Nat.le_add_right W R) bits) (glue 0#W rest) =
      glue bits rest := by
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  rw [evalBoolSLP_loadPrefixSLP_getLsbD (W + R) W (Nat.le_add_right W R) bits (glue 0#W rest) p hp]
  by_cases h1 : p < W
  · simp [glue, BitVec.getLsbD_append, h1]
  · simp [glue, BitVec.getLsbD_append, h1]

/-- Uncomputing `bits` from `glue bits rest` restores `glue 0#W rest`. -/
theorem evalBoolSLP_loadPrefixSLP_self {W R : ℕ} (bits : BitVec W) (rest : BitVec R) :
    evalBoolSLP (loadPrefixSLP (W + R) W (Nat.le_add_right W R) bits) (glue bits rest) =
      glue 0#W rest := by
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  rw [evalBoolSLP_loadPrefixSLP_getLsbD (W + R) W (Nat.le_add_right W R) bits (glue bits rest) p hp]
  by_cases h1 : p < W
  · simp [glue, BitVec.getLsbD_append, h1]
  · simp [glue, BitVec.getLsbD_append, h1]

/-! ## 2. Self-Contained Unentangled Kannan Pushforward Circuit (`load ++ action ++ uncompute`) -/

lemma inPlaceMatPrefix_le (u n k : ℕ) :
    u * u * n * k + u * u * n * k ≤ inPlaceTotalWires u n k := by
  unfold inPlaceTotalWires; omega

/-- Full self-contained `BoolSLP` for the mod-`2^k` invertible basis pushforward:
loads `(M, M_inv)` into the matrix prefix via `X` gates, applies `inPlaceUnitaryActionSLP`,
and uncomputes `(M, M_inv)` back to `0` via the same `X` gates. -/
@[expose] def loadedPushforwardSLP (u n k : ℕ) (hk : 1 ≤ k)
    (M M_inv : BitVec (u * u * n * k)) : List (BoolGate (inPlaceTotalWires u n k)) :=
  let load := loadPrefixSLP (inPlaceTotalWires u n k) (u * u * n * k + u * u * n * k)
    (inPlaceMatPrefix_le u n k) (glue M M_inv)
  load ++ inPlaceUnitaryActionSLP u n k hk ++ load

/-- Native `{X, CNOT, CCX}` `Placed` circuit for `loadedPushforwardSLP`. -/
@[expose] def loadedPushforwardPlaced (u n k : ℕ) (hk : 1 ≤ k)
    (M M_inv : BitVec (u * u * n * k)) : List (Placed (inPlaceTotalWires u n k) Crypto.Gate) :=
  boolSLPToPlaced (loadedPushforwardSLP u n k hk M M_inv)

theorem loadedPushforwardSLP_length_le (u n k : ℕ) (hk : 1 ≤ k)
    (M M_inv : BitVec (u * u * n * k)) :
    (loadedPushforwardSLP u n k hk M M_inv).length ≤
      (inPlaceUnitaryActionSLP u n k hk).length + 4 * (u * u * n * k) := by
  unfold loadedPushforwardSLP
  simp only [List.length_append]
  have hl := loadPrefixSLP_length_le (inPlaceTotalWires u n k) (u * u * n * k + u * u * n * k)
    (inPlaceMatPrefix_le u n k) (glue M M_inv)
  omega

/-- Exact basis-ket action of `loadedPushforwardPlaced`:
`|0, 0, v, 0, 0⟩ ↦ |0, 0, M · v, 0, 0⟩` with zero matrix leftovers and zero ancilla garbage! -/
theorem circuitOperator_loadedPushforwardPlaced_basis (u n k : ℕ) (hk : 1 ≤ k)
    (M M_inv : BitVec (u * u * n * k)) (v : BitVec (u * n * k))
    (hinv : matVecBitVec u n k M_inv (matVecBitVec u n k M v) = v) :
    let zero_aux : BitVec (u * n * k + matVecAncWires u n k) :=
      glue 0#(u * n * k) 0#(matVecAncWires u n k)
    circuitOperator (loadedPushforwardPlaced u n k hk M M_inv) *ᵥ
      basisKet (glue 0#(u * u * n * k) (glue 0#(u * u * n * k) (glue v zero_aux))) =
      basisKet (glue 0#(u * u * n * k) (glue 0#(u * u * n * k) (glue (matVecBitVec u n k M v) zero_aux))) := by
  intro zero_aux
  unfold loadedPushforwardPlaced
  rw [circuitOperator_boolSLPToPlaced]
  have h1 : unitaryOfGates (compileBoolSLP (loadedPushforwardSLP u n k hk M M_inv)) *ᵥ
      basisKet (glue 0#(u * u * n * k) (glue 0#(u * u * n * k) (glue v zero_aux))) =
      basisKet (evalBoolSLP (loadedPushforwardSLP u n k hk M M_inv)
        (glue 0#(u * u * n * k) (glue 0#(u * u * n * k) (glue v zero_aux)))) :=
    funext fun y => unitaryOfGates_compileBoolSLP_basis _ _ y
  rw [h1]; congr 1
  set s_in : BitVec (inPlaceTotalWires u n k) :=
    glue 0#(u * u * n * k) (glue 0#(u * u * n * k) (glue v zero_aux))
  set s_mid : BitVec (inPlaceTotalWires u n k) :=
    glue M (glue M_inv (glue v zero_aux))
  set s_act : BitVec (inPlaceTotalWires u n k) :=
    glue M (glue M_inv (glue (matVecBitVec u n k M v) zero_aux))
  set s_out : BitVec (inPlaceTotalWires u n k) :=
    glue 0#(u * u * n * k) (glue 0#(u * u * n * k) (glue (matVecBitVec u n k M v) zero_aux))
  unfold loadedPushforwardSLP
  dsimp only
  rw [evalBoolSLP_append, evalBoolSLP_append]
  have hload : evalBoolSLP (loadPrefixSLP (inPlaceTotalWires u n k) (u * u * n * k + u * u * n * k)
      (inPlaceMatPrefix_le u n k) (glue M M_inv)) s_in = s_mid := by
    apply BitVec.eq_of_getLsbD_eq; intro p hp
    rw [evalBoolSLP_loadPrefixSLP_getLsbD _ _ _ _ _ p hp]
    by_cases h1 : p < u * u * n * k
    · have h12 : p < u * u * n * k + u * u * n * k := by omega
      simp only [s_in, s_mid, inPlaceTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
        h1, h12, ↓reduceIte, BitVec.getLsbD_zero, Bool.false_xor]
    · by_cases h2 : p < u * u * n * k + u * u * n * k
      · have h2' : p - u * u * n * k < u * u * n * k := by omega
        simp only [s_in, s_mid, inPlaceTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          h1, h2, h2', ↓reduceIte, BitVec.getLsbD_zero, Bool.false_xor]
      · have h2' : ¬(p - u * u * n * k < u * u * n * k) := by omega
        simp only [s_in, s_mid, inPlaceTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          h1, h2, h2', ↓reduceIte]
  have hact : evalBoolSLP (inPlaceUnitaryActionSLP u n k hk) s_mid = s_act := by
    have hco := circuitOperator_inPlaceUnitaryActionOracle u n k hk M M_inv v hinv
    change circuitOperator (boolSLPToPlaced (inPlaceUnitaryActionSLP u n k hk)) *ᵥ basisKet s_mid =
      basisKet s_act at hco
    rw [circuitOperator_boolSLPToPlaced] at hco
    have hb := funext fun y => unitaryOfGates_compileBoolSLP_basis (inPlaceUnitaryActionSLP u n k hk) s_mid y
    have heq : basisKet (evalBoolSLP (inPlaceUnitaryActionSLP u n k hk) s_mid) = basisKet s_act :=
      hb.symm.trans hco
    by_contra hne
    have hval := congrArg (fun f : BitVec (inPlaceTotalWires u n k) → ℂ => f s_act) heq
    simp [basisKet, hne] at hval
  have hunload : evalBoolSLP (loadPrefixSLP (inPlaceTotalWires u n k) (u * u * n * k + u * u * n * k)
      (inPlaceMatPrefix_le u n k) (glue M M_inv)) s_act = s_out := by
    apply BitVec.eq_of_getLsbD_eq; intro p hp
    rw [evalBoolSLP_loadPrefixSLP_getLsbD _ _ _ _ _ p hp]
    by_cases h1 : p < u * u * n * k
    · have h12 : p < u * u * n * k + u * u * n * k := by omega
      simp only [s_act, s_out, inPlaceTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
        h1, h12, ↓reduceIte, BitVec.getLsbD_zero, Bool.xor_self]
    · by_cases h2 : p < u * u * n * k + u * u * n * k
      · have h2' : p - u * u * n * k < u * u * n * k := by omega
        simp only [s_act, s_out, inPlaceTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          h1, h2, h2', ↓reduceIte, BitVec.getLsbD_zero, Bool.xor_self]
      · have h2' : ¬(p - u * u * n * k < u * u * n * k) := by omega
        simp only [s_act, s_out, inPlaceTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          h1, h2, h2', ↓reduceIte]
  rw [hload, hact, hunload]

/-- General superposition theorem for `loadedPushforwardPlaced`:
maps `∑ v, ψ_coord v • |0, 0, v, 0, 0⟩` to `∑ v, ψ_coord v • |0, 0, M · v, 0, 0⟩`
with all matrix and ancilla wires returned cleanly to `|0⟩`! -/
theorem circuitOperator_loadedPushforwardPlaced_superposition (u n k : ℕ) (hk : 1 ≤ k)
    (M M_inv : BitVec (u * u * n * k))
    (hinv : ∀ v : BitVec (u * n * k), matVecBitVec u n k M_inv (matVecBitVec u n k M v) = v)
    (ψ_coord : BitVec (u * n * k) → ℂ) :
    let zero_aux : BitVec (u * n * k + matVecAncWires u n k) :=
      glue 0#(u * n * k) 0#(matVecAncWires u n k)
    let ψ_in : BitVec (inPlaceTotalWires u n k) → ℂ :=
      ∑ v : BitVec (u * n * k), ψ_coord v •
        basisKet (glue 0#(u * u * n * k) (glue 0#(u * u * n * k) (glue v zero_aux)))
    let ψ_out : BitVec (inPlaceTotalWires u n k) → ℂ :=
      ∑ v : BitVec (u * n * k), ψ_coord v •
        basisKet (glue 0#(u * u * n * k) (glue 0#(u * u * n * k)
          (glue (matVecBitVec u n k M v) zero_aux)))
    circuitOperator (loadedPushforwardPlaced u n k hk M M_inv) *ᵥ ψ_in = ψ_out := by
  intro zero_aux ψ_in ψ_out
  change circuitOperator (loadedPushforwardPlaced u n k hk M M_inv) *ᵥ
      (∑ v : BitVec (u * n * k), ψ_coord v •
        (basisKet (glue 0#(u * u * n * k) (glue 0#(u * u * n * k) (glue v zero_aux))) :
          BitVec (inPlaceTotalWires u n k) → ℂ)) =
      ∑ v : BitVec (u * n * k), ψ_coord v •
        (basisKet (glue 0#(u * u * n * k) (glue 0#(u * u * n * k)
          (glue (matVecBitVec u n k M v) zero_aux))) :
          BitVec (inPlaceTotalWires u n k) → ℂ)
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mulVec_smul]
  congr 1
  exact circuitOperator_loadedPushforwardPlaced_basis u n k hk M M_inv v (hinv v)

/-- **Unentangled Self-Contained Kannan Pushforward Superposition Theorem**:
For ANY ML-KEM public key `(A, t)` at `q = 3329`, `loadedPushforwardPlaced` with
`B_K` and `B_K⁻¹` maps ANY coordinate superposition `ψ_coord` on `|0, 0, ψ_coord, 0, 0⟩`
to the exact unentangled lattice superposition `∑ v, ψ_coord v |0, 0, B_K · v mod 2^15, 0, 0⟩`
with all matrix and ancilla wires returned cleanly to `|0⟩`! -/
theorem circuitOperator_kannanLoadedPushforward_2p15 (d : ℕ)
    (A : Matrix (Fin d) (Fin d) (Negacyclic (ZMod (2 ^ 15)) 256))
    (t : Fin d → Negacyclic (ZMod (2 ^ 15)) 256)
    (ψ_coord : BitVec ((2 * d + 1) * 256 * 15) → ℂ) :
    let M := encodeMat (2 * d + 1) 256 15 (kannanMatMod2pK d 256 15 3329 A t)
    let M_inv := encodeMat (2 * d + 1) 256 15 (kannanMatInvMod2pK d 256 15 qInv2p15 A t)
    let zero_aux : BitVec ((2 * d + 1) * 256 * 15 + matVecAncWires (2 * d + 1) 256 15) :=
      glue 0#((2 * d + 1) * 256 * 15) 0#(matVecAncWires (2 * d + 1) 256 15)
    let ψ_in : BitVec (inPlaceTotalWires (2 * d + 1) 256 15) → ℂ :=
      ∑ v : BitVec ((2 * d + 1) * 256 * 15), ψ_coord v •
        basisKet (glue 0#((2 * d + 1) * (2 * d + 1) * 256 * 15)
          (glue 0#((2 * d + 1) * (2 * d + 1) * 256 * 15) (glue v zero_aux)))
    let ψ_out : BitVec (inPlaceTotalWires (2 * d + 1) 256 15) → ℂ :=
      ∑ v : BitVec ((2 * d + 1) * 256 * 15), ψ_coord v •
        basisKet (glue 0#((2 * d + 1) * (2 * d + 1) * 256 * 15)
          (glue 0#((2 * d + 1) * (2 * d + 1) * 256 * 15)
            (glue (matVecBitVec (2 * d + 1) 256 15 M v) zero_aux)))
    circuitOperator (loadedPushforwardPlaced (2 * d + 1) 256 15 (by omega) M M_inv) *ᵥ ψ_in = ψ_out :=
  circuitOperator_loadedPushforwardPlaced_superposition (2 * d + 1) 256 15 (by omega)
    (encodeMat (2 * d + 1) 256 15 (kannanMatMod2pK d 256 15 3329 A t))
    (encodeMat (2 * d + 1) 256 15 (kannanMatInvMod2pK d 256 15 qInv2p15 A t))
    (matVecBitVec_kannanInv_kannan d 256 15 (by omega) 3329 qInv2p15 qInv2p15_mul A t)
    ψ_coord

private lemma evalBoolGate_invol {q : ℕ} (g : BoolGate q) (v : BitVec q) :
    evalBoolGate g (evalBoolGate g v) = v := by
  have hbit : ∀ (x : Fin q) (u : BitVec q), toggleBit (toggleBit u x.val) x.val = u := fun x u => by
    apply BitVec.eq_of_getLsbD_eq; intro p hp
    simp only [toggleBit, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      hp, decide_true, Bool.true_and, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hother : ∀ (x y : Fin q) (hne : x ≠ y) (u : BitVec q),
      (toggleBit u y.val).getLsbD x.val = u.getLsbD x.val := fun x y hne u => by
    simp only [toggleBit, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      x.isLt, decide_true, Bool.true_and]
    by_cases hlt : x.val < y.val
    · simp [hlt]
    · have hgt : x.val - y.val ≠ 0 := by intro h; exact hne (Fin.ext (by omega))
      have htb : Nat.testBit 1 (x.val - y.val) = false := by
        cases h : Nat.testBit 1 (x.val - y.val) with
        | false => rfl
        | true => exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h) hgt
      simp [htb]
  cases g with
  | not x => exact hbit x v
  | xor c x hcx =>
    simp only [evalBoolGate]
    by_cases hc : v.getLsbD c.val = true
    · simp only [hc, ↓reduceIte, hother c x hcx v, hbit x v]
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
  | andXor a b x hab hax hbx =>
    simp only [evalBoolGate]
    by_cases hab' : (v.getLsbD a.val && v.getLsbD b.val) = true
    · simp only [hab', ↓reduceIte, hother a x hax v, hother b x hbx v, hbit x v]
    · simp only [Bool.not_eq_true] at hab'
      simp only [hab', Bool.false_eq_true, ↓reduceIte]

private lemma evalBoolSLP_injective {q : ℕ} (prog : List (BoolGate q)) :
    Function.Injective (evalBoolSLP prog) := by
  induction prog with
  | nil => intro x y h; exact h
  | cons g gs ih =>
    intro x y h
    simp only [evalBoolSLP] at h
    have h1 := ih h
    have h2 := congrArg (evalBoolGate g) h1
    rwa [evalBoolGate_invol, evalBoolGate_invol] at h2

/-- Any compiled `BoolSLP` circuit operator is unitary (`Uᴴ * U = 1`). -/
theorem circuitOperator_boolSLPToPlaced_unitary {q : ℕ} (prog : List (BoolGate q)) :
    (circuitOperator (boolSLPToPlaced prog))ᴴ * circuitOperator (boolSLPToPlaced prog) = 1 := by
  rw [circuitOperator_boolSLPToPlaced]
  set U := unitaryOfGates (compileBoolSLP prog)
  have hU : ∀ x y : BitVec q, U x y = if x = evalBoolSLP prog y then 1 else 0 := fun x y => by
    have h := unitaryOfGates_compileBoolSLP_basis prog y x
    have hlhs : (U *ᵥ basisKet y) x = U x y := by
      simp only [Matrix.mulVec, dotProduct, basisKet]
      rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hby; simp [hby]
      · intro h; exact absurd (Finset.mem_univ y) h
    rw [← hlhs]
    change (unitaryOfGates (compileBoolSLP prog) *ᵥ Pi.single y 1) x = _
    rw [h]; simp [Pi.single_apply]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hU]
  rw [Finset.sum_eq_single (evalBoolSLP prog x)]
  · by_cases hxy : x = y
    · subst hxy; simp
    · have hne : evalBoolSLP prog x ≠ evalBoolSLP prog y := fun h => hxy (evalBoolSLP_injective prog h)
      simp [hxy, hne]
  · intro z _ hzx; simp [hzx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `circuitOperator (loadedPushforwardPlaced ...)` is unitary (`Uᴴ * U = 1`), hence
preserves L2 state-preparation error `ketNorm (ψ₁ - ψ₂)` identically! -/
theorem circuitOperator_loadedPushforwardPlaced_unitary (u n k : ℕ) (hk : 1 ≤ k)
    (M M_inv : BitVec (u * u * n * k)) :
    (circuitOperator (loadedPushforwardPlaced u n k hk M M_inv))ᴴ *
      circuitOperator (loadedPushforwardPlaced u n k hk M M_inv) = 1 :=
  circuitOperator_boolSLPToPlaced_unitary (loadedPushforwardSLP u n k hk M M_inv)

/-! ## 3. Concrete `hnear ≤ 2^(-36)` Coordinate State Prep at `j = 56` -/

/-- At `r ≤ 2304` (covering ML-KEM-512/768/1024 Kannan lattices `(2d+1)*256 ≤ 2304`),
`b = 15`, and angle precision `j = 56`, the Grover-Rudolph / Klein coordinate state-prep
L2 error to `groverTargetKet targs p` satisfies **`≤ 2^(-36)`**, meeting the exact
`hnear ≤ 2^(-36)` budget of `MLKEM512LayerRecovery.lean` and `MLKEM768And1024LayerRecovery.lean`! -/
theorem ketNorm_idealKleinPrepOp_klein_le_2m36 {n r : ℕ}
    (hr : r ≤ 2304)
    (isAnc : Fin n → Prop)
    (angleWires : Fin 56 → Fin n)
    (targs : Fin (r * 15) → Fin n)
    (htargs_inj : Function.Injective targs)
    (hdisj : ∀ round : Fin (r * 15), ∀ bit : Fin 56, angleWires bit ≠ targs round)
    (htarg_not_anc : ∀ round : Fin (r * 15), ¬isAnc (targs round))
    (p : BitVec (r * 15) → ℝ) (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y : BitVec (r * 15), p y = 1)
    (angleSLPs : Fin (r * 15) → List (BoolGate n))
    (hspec : ∀ round : Fin (r * 15),
      AngleSLPSpecOnAnc isAnc (angleSLPs round) angleWires (targs round)
        (fun w => quantAngleNat 56 p round.val (readTargs targs w))) :
    ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n -
        groverTargetKet targs p) ≤ (2 : ℝ) ^ (-36 : ℤ) := by
  have hbase := ketNorm_idealKleinPrepOp_sub_target_le_onAnc isAnc angleSLPs angleWires targs
    htargs_inj hdisj htarg_not_anc p hp hsum hspec
  refine hbase.trans ?_
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hrb : ((r * 15 : ℕ) : ℝ) ≤ (34560 : ℝ) := by
    have : r * 15 ≤ 34560 := by omega
    exact_mod_cast this
  have hbound : (34560 : ℝ) * ((4 : ℝ) / (2 : ℝ) ^ (56 : ℕ)) ≤ (2 : ℝ) ^ (-36 : ℤ) := by
    norm_num
  calc ((r * 15 : ℕ) : ℝ) * (Real.pi / (2 : ℝ) ^ (56 : ℕ))
      ≤ (34560 : ℝ) * ((4 : ℝ) / (2 : ℝ) ^ (56 : ℕ)) := by
        apply mul_le_mul hrb (div_le_div_of_nonneg_right hpi.le (by positivity))
          (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ (-36 : ℤ) := hbound

end QL.MLKEMn256

end
