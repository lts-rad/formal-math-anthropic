/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectStage2Prep
public import QL.MLKEMn256.MLKEMDirectLatticeAndPack

/-!
# Stage 2 `j = 56` `kleinAngleSLP` Bound (`< 2^30`) & Key-Uniform Runtime Kannan Pushforward

Closes the two remaining Stage 2 engineering pieces:

1. **`j = 56` `kleinAngleSLP` Length Bound (`< 2^30`) & Wired `hnear ≤ 2^(-36)` Theorem**:
   - **`kleinAngleSLP_j56_length_lt_2p30`**: at `p = 7`, `m ≤ 14`, `terms.length ≤ 2304 * 7`, `j = 56`,
     proves `(kleinAngleSLP ...).length < 2 ^ 30` (`≤ 938,366,464 < 1,073,741,824`).
   - **`ketNorm_idealKleinPrepOp_kleinAngleSLP_le_2m36`**: composes `kleinAngleSLP_angleSLPSpecOnAnc`
     with `ketNorm_idealKleinPrepOp_klein_le_2m36` and `kleinAngleSLP_j56_length_lt_2p30`, establishing
     both L2 error `≤ 2^(-36)` and `< 2^30` gates/round for `r ≤ 2304, b = 15`.

2. **Key-Uniform Runtime Public-Key Kannan Pushforward Circuit**:
   - **`runtimeKannanPushforwardSLP d`** & **`runtimeKannanPushforwardPlaced d`**:
     a single key-uniform `BoolSLP` / native `{X, CNOT, CCX}` `Placed` circuit (independent of `(A, t)`)
     on wire layout `[pkBits : BitVec (mlkemPubKeyBitLen d), v : BitVec ((2*d+1)*256*15), ancillas : 0]`:
     1. Reversibly expands the runtime 12-bit public-key bits `pkBits` into the Kannan matrix
        `M = encodeMat (kannanMatMod2pK d 256 15 3329 A t)` and its exact closed-form mod-`2^15` inverse
        `M_inv = encodeMat (kannanMatInvMod2pK d 256 15 qInv2p15 A t)` inside clean ancilla registers
        using constant `X` gates, 12-bit `CNOT` copies, and 12-to-15-bit `truthTableSLP` multipliers
        for `-qInv2p15 = 3327 (mod 2^15)` (reusing only 12 shared clean ancilla qubits!).
     2. Applies `inPlaceUnitaryActionSLP (2*d+1) 256 15` lifted onto `(M, M_inv, v, aux)` via `mapBoolSLP`.
     3. Reversibly uncomputes `(M, M_inv)` back to `0` by running Step 1 in `.reverse`.
   - **`circuitOperator_runtimeKannanPushforwardPlaced_basis`**,
     **`circuitOperator_runtimeKannanPushforwardPlaced_superposition`**,
     **`circuitOperator_runtimeKannanPushforwardPlaced_of_At`**: exact unentangled pushforward
     `|pkBits, ψ_coord, 0⟩ ↦ |pkBits, B_K(A, t) · ψ_coord mod 2^15, 0⟩` with zero entanglement and zero error.
   - **`circuitOperator_runtimeKannanPushforwardPlaced_unitary`**: exact unitarity `Uᴴ * U = 1`.
   - **`runtimeKannanPushforwardSLP_length_le`** & **`runtimeKannanPushforwardPlaced_length_lt`**:
     explicit polynomial gate-count bound (`< 2^36` for ML-KEM-512, `< 2^37` for ML-KEM-768,
     `< 2^38` for ML-KEM-1024).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL QL.ByBits Matrix Real
open scoped Classical BigOperators

/-! ## Part 1. `j = 56` `kleinAngleSLP` Length Bound (`< 2^30`) & Wired `hnear ≤ 2^(-36)` -/

/-- Concrete numeric gate-count certification at `j = 56`:
at `p = 7` fractional center bits, `≤ 2304 * 7` linear terms, `m ≤ 14` prefix bits, and `j = 56`
angle precision bits, `(kleinAngleSLP ...).length < 2 ^ 30`
(`≤ 2^21 * 140 + 2 * 16128 * 19989 = 938,366,464 < 1,073,741,824 = 2^30`)! -/
theorem kleinAngleSLP_j56_length_lt_2p30 {n m : ℕ} (hm : m ≤ 14)
    (ctrW tmpW : Fin 7 → Fin n) (ancCtr : Fin 8 → Fin n)
    (prefixW : Fin m → Fin n) (ancTbl : Fin (7 + m) → Fin n) (angleWires : Fin 56 → Fin n)
    (hctr_anc : ∀ i : Fin 7, ∀ k : Fin 8, ctrW i ≠ ancCtr k)
    (hancCtr_inj : Function.Injective ancCtr)
    (hancCtr_tmp : ∀ i : Fin 8, ∀ b : Fin 7, ancCtr i ≠ tmpW b)
    (hctr_tmp : ∀ i k : Fin 7, ctrW i ≠ tmpW k)
    (hctr_ancTbl : ∀ i : Fin 7, ∀ k : Fin (7 + m), ctrW i ≠ ancTbl k)
    (hpref_ancTbl : ∀ i : Fin m, ∀ k : Fin (7 + m), prefixW i ≠ ancTbl k)
    (hancTbl_inj : Function.Injective ancTbl)
    (hancTbl_ang : ∀ i : Fin (7 + m), ∀ b : Fin 56, ancTbl i ≠ angleWires b)
    (terms : List { t : Fin n × BitVec 7 // ∀ k : Fin 8, t.1 ≠ ancCtr k })
    (hterms : terms.length ≤ 2304 * 7)
    (angleTable : BitVec (7 + m) → BitVec 56) :
    (kleinAngleSLP (by omega) ctrW tmpW ancCtr prefixW ancTbl angleWires
      hctr_anc hancCtr_inj hancCtr_tmp hctr_tmp hctr_ancTbl hpref_ancTbl hancTbl_inj hancTbl_ang
      terms angleTable).length < 2 ^ 30 := by
  unfold kleinAngleSLP
  dsimp only
  simp only [List.length_append, List.length_reverse]
  have h1 := linearCenterSLP_length_le ctrW tmpW ancCtr hctr_anc hancCtr_inj hancCtr_tmp hctr_tmp terms
  have h2 := truthTableSLP_length_le (by omega)
    (fun i : Fin (7 + m) => if h : i.val < 7 then ctrW ⟨i.val, h⟩ else prefixW ⟨i.val - 7, by omega⟩)
    ancTbl angleWires (fun i k => by split_ifs; exact hctr_ancTbl _ k; exact hpref_ancTbl _ k)
    hancTbl_inj hancTbl_ang angleTable
  have hpow : 2 ^ (7 + m) ≤ 2 ^ 21 := Nat.pow_le_pow_right (by omega) (by omega)
  have hlin : 4 * (7 + m) + 56 ≤ 140 := by omega
  have h2' : 2 ^ (7 + m) * (4 * (7 + m) + 56) ≤ 2 ^ 21 * 140 := Nat.mul_le_mul hpow hlin
  have h1' : terms.length * (2 * (2 ^ 8 * (5 * 7 + 4)) + 3 * 7) ≤
      (2304 * 7) * (2 * (2 ^ 8 * (5 * 7 + 4)) + 3 * 7) := Nat.mul_le_mul_right _ hterms
  omega

/-- **Wired `hnear ≤ 2^(-36)` & `< 2^30` Gates/Round Theorem for `kleinAngleSLP` (`j = 56`)**:
Composes `kleinAngleSLP_angleSLPSpecOnAnc`, `ketNorm_idealKleinPrepOp_klein_le_2m36`, and
`kleinAngleSLP_j56_length_lt_2p30` for `r ≤ 2304, b = 15, p = 7, m_round ≤ 14, j = 56`. -/
theorem ketNorm_idealKleinPrepOp_kleinAngleSLP_le_2m36 {n r : ℕ}
    (hr : r ≤ 2304)
    (isAnc : Fin n → Prop)
    (ctrW tmpW : Fin 7 → Fin n) (ancCtr : Fin 8 → Fin n)
    (angleWires : Fin 56 → Fin n)
    (targs : Fin (r * 15) → Fin n)
    (m : Fin (r * 15) → ℕ)
    (hm : ∀ round : Fin (r * 15), m round ≤ 14)
    (prefixW : (round : Fin (r * 15)) → Fin (m round) → Fin n)
    (ancTbl : (round : Fin (r * 15)) → Fin (7 + m round) → Fin n)
    (hctr_anc_pred : ∀ i : Fin 7, isAnc (ctrW i))
    (htmp_anc_pred : ∀ i : Fin 7, isAnc (tmpW i))
    (hancCtr_anc_pred : ∀ k : Fin 8, isAnc (ancCtr k))
    (hancTbl_anc_pred : ∀ round : Fin (r * 15), ∀ k : Fin (7 + m round), isAnc (ancTbl round k))
    (htargs_inj : Function.Injective targs)
    (hdisj : ∀ round : Fin (r * 15), ∀ bit : Fin 56, angleWires bit ≠ targs round)
    (htarg_not_anc : ∀ round : Fin (r * 15), ¬isAnc (targs round))
    (hctr_inj : Function.Injective ctrW)
    (htmp_inj : Function.Injective tmpW)
    (hancCtr_inj : Function.Injective ancCtr)
    (hpref_inj : ∀ round : Fin (r * 15), Function.Injective (prefixW round))
    (hancTbl_inj : ∀ round : Fin (r * 15), Function.Injective (ancTbl round))
    (hang_inj : Function.Injective angleWires)
    (hctr_anc : ∀ i : Fin 7, ∀ k : Fin 8, ctrW i ≠ ancCtr k)
    (hancCtr_tmp : ∀ i : Fin 8, ∀ b : Fin 7, ancCtr i ≠ tmpW b)
    (hctr_tmp : ∀ i k : Fin 7, ctrW i ≠ tmpW k)
    (hctr_pref : ∀ round : Fin (r * 15), ∀ i : Fin 7, ∀ k : Fin (m round), ctrW i ≠ prefixW round k)
    (htmp_pref : ∀ round : Fin (r * 15), ∀ i : Fin 7, ∀ k : Fin (m round), tmpW i ≠ prefixW round k)
    (hctr_ancTbl : ∀ round : Fin (r * 15), ∀ i : Fin 7, ∀ k : Fin (7 + m round), ctrW i ≠ ancTbl round k)
    (htmp_ancTbl : ∀ round : Fin (r * 15), ∀ i : Fin 7, ∀ k : Fin (7 + m round), tmpW i ≠ ancTbl round k)
    (hpref_ancTbl : ∀ round : Fin (r * 15), ∀ i : Fin (m round), ∀ k : Fin (7 + m round),
      prefixW round i ≠ ancTbl round k)
    (hctr_ang : ∀ i : Fin 7, ∀ b : Fin 56, ctrW i ≠ angleWires b)
    (hpref_ang : ∀ round : Fin (r * 15), ∀ i : Fin (m round), ∀ b : Fin 56, prefixW round i ≠ angleWires b)
    (hancTbl_ang : ∀ round : Fin (r * 15), ∀ i : Fin (7 + m round), ∀ b : Fin 56, ancTbl round i ≠ angleWires b)
    (terms : Fin (r * 15) → List { t : Fin n × BitVec 7 // ∀ k : Fin 8, t.1 ≠ ancCtr k })
    (hterms_len : ∀ round : Fin (r * 15), (terms round).length ≤ 2304 * 7)
    (hterms_ctr : ∀ round : Fin (r * 15), ∀ t ∈ terms round, ∀ i : Fin 7, t.1.1 ≠ ctrW i)
    (hterms_tmp : ∀ round : Fin (r * 15), ∀ t ∈ terms round, ∀ i : Fin 7, t.1.1 ≠ tmpW i)
    (hterms_targ : ∀ round : Fin (r * 15), ∀ t ∈ terms round, t.1.1 ≠ targs round)
    (hpref_targ : ∀ round : Fin (r * 15), ∀ i : Fin (m round), prefixW round i ≠ targs round)
    (hctrProg_not_ang : ∀ round : Fin (r * 15), ∀ b : Fin 56,
      ∀ g ∈ (linearCenterSLP ctrW tmpW ancCtr hctr_anc hancCtr_inj hancCtr_tmp hctr_tmp (terms round)).reverse,
        match g with
        | .not x => x ≠ angleWires b
        | .xor c x _ => c ≠ angleWires b ∧ x ≠ angleWires b
        | .andXor c₁ c₂ x _ _ _ => c₁ ≠ angleWires b ∧ c₂ ≠ angleWires b ∧ x ≠ angleWires b)
    (p : BitVec (r * 15) → ℝ) (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y : BitVec (r * 15), p y = 1)
    (angleTable : (round : Fin (r * 15)) → BitVec (7 + m round) → BitVec 56)
    (htable_eq : ∀ round : Fin (r * 15), ∀ w : BitVec n,
      (angleTable round (concatCenterPrefix
        (linearCenterVal ((terms round).map Subtype.val) w) (readInWires (prefixW round) w))).toNat =
        quantAngleNat 56 p round.val (readTargs targs w))
    (hslp_not_targ : ∀ round : Fin (r * 15),
      ∀ g ∈ kleinAngleSLP (by omega) ctrW tmpW ancCtr (prefixW round) (ancTbl round) angleWires
          hctr_anc hancCtr_inj hancCtr_tmp hctr_tmp (hctr_ancTbl round) (hpref_ancTbl round)
          (hancTbl_inj round) (hancTbl_ang round) (terms round) (angleTable round),
        match g with
        | .not x => x ≠ targs round
        | .xor c x _ => c ≠ targs round ∧ x ≠ targs round
        | .andXor c₁ c₂ x _ _ _ => c₁ ≠ targs round ∧ c₂ ≠ targs round ∧ x ≠ targs round) :
    let angleSLPs : Fin (r * 15) → List (BoolGate n) := fun round =>
      kleinAngleSLP (by omega) ctrW tmpW ancCtr (prefixW round) (ancTbl round) angleWires
        hctr_anc hancCtr_inj hancCtr_tmp hctr_tmp (hctr_ancTbl round) (hpref_ancTbl round)
        (hancTbl_inj round) (hancTbl_ang round) (terms round) (angleTable round)
    ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n -
        groverTargetKet targs p) ≤ (2 : ℝ) ^ (-36 : ℤ) ∧
    ∀ round : Fin (r * 15), (angleSLPs round).length < 2 ^ 30 := by
  intro angleSLPs
  constructor
  · refine ketNorm_idealKleinPrepOp_klein_le_2m36 hr isAnc angleWires targs htargs_inj hdisj
      htarg_not_anc p hp hsum angleSLPs (fun round => ?_)
    have hsp := kleinAngleSLP_angleSLPSpecOnAnc (by omega) isAnc ctrW tmpW ancCtr
      (prefixW round) (ancTbl round) angleWires (targs round)
      hctr_anc_pred htmp_anc_pred hancCtr_anc_pred (hancTbl_anc_pred round)
      hctr_inj htmp_inj hancCtr_inj (hpref_inj round) (hancTbl_inj round) hang_inj
      hctr_anc hancCtr_tmp hctr_tmp (hctr_pref round) (htmp_pref round)
      (hctr_ancTbl round) (htmp_ancTbl round) (hpref_ancTbl round)
      hctr_ang (hpref_ang round) (hancTbl_ang round)
      (terms round) (hterms_ctr round) (hterms_tmp round) (hterms_targ round)
      (hpref_targ round) (hctrProg_not_ang round) (angleTable round) (hslp_not_targ round)
    have hfun : (fun w : BitVec n => (angleTable round (concatCenterPrefix
        (linearCenterVal ((terms round).map Subtype.val) w) (readInWires (prefixW round) w))).toNat) =
        (fun w => quantAngleNat 56 p round.val (readTargs targs w)) :=
      funext (htable_eq round)
    simpa only [hfun] using hsp
  · intro round
    exact kleinAngleSLP_j56_length_lt_2p30 (hm round) ctrW tmpW ancCtr (prefixW round)
      (ancTbl round) angleWires hctr_anc hancCtr_inj hancCtr_tmp hctr_tmp
      (hctr_ancTbl round) (hpref_ancTbl round) (hancTbl_inj round) (hancTbl_ang round)
      (terms round) (hterms_len round) (angleTable round)

/-! ## Part 2. Key-Uniform Runtime Public-Key Kannan Pushforward Circuit -/

/-! ### 2.1 Wire Layout & Public-Key Bit-Array Decoding (`pkBits ↔ (A, t)`) -/

/-- Kannan block matrix dimension `u = 2 * d + 1`. -/
abbrev kannanDim (d : ℕ) : ℕ := 2 * d + 1

/-- Bit-length of one packed Kannan matrix `M : BitVec ((2*d+1)^2 * 256 * 15)`. -/
abbrev kannanMatBitLen (d : ℕ) : ℕ :=
  (kannanDim d) * (kannanDim d) * 256 * 15

/-- Bit-length of the Kannan coordinate / lattice vector register `v : BitVec ((2*d+1) * 256 * 15)`. -/
abbrev kannanVecBitLen (d : ℕ) : ℕ :=
  (kannanDim d) * 256 * 15

/-- Clean ancilla register width for `runtimeKannanPushforwardSLP d`:
`(M, M_inv, z, matVecAnc, ttAnc)` where `ttAnc` is 12 shared reusable ancilla qubits for
the 12-to-15-bit `-qInv2p15` constant-multiplication lookup table. -/
abbrev runtimeKannanAncWires (d : ℕ) : ℕ :=
  kannanMatBitLen d + (kannanMatBitLen d +
    (kannanVecBitLen d + (matVecAncWires (kannanDim d) 256 15 + 12)))

/-- Total qubits for `runtimeKannanPushforwardSLP d`:
- `[0 .. mlkemPubKeyBitLen d)`: runtime public-key bit array `pkBits`
- `[mlkemPubKeyBitLen d .. mlkemPubKeyBitLen d + kannanVecBitLen d)`: coordinate/lattice vector `v`
- `[mlkemPubKeyBitLen d + kannanVecBitLen d ..)`: clean ancillas (restored to `0`). -/
abbrev runtimeKannanTotalWires (d : ℕ) : ℕ :=
  mlkemPubKeyBitLen d + (kannanVecBitLen d + runtimeKannanAncWires d)

private lemma getLsbD_ofFnLE_rk {N : ℕ} (f : Fin N → Bool) (j : ℕ) :
    (BitVec.ofFnLE f).getLsbD j = if h : j < N then f ⟨j, h⟩ else false :=
  Crypto.getLsbD_toBV f j

/-- Extract the 12-bit coefficient of `A i j` at degree `r` from `pkBits`. -/
@[expose] def pkBitsCoeffA (d : ℕ) (pkBits : BitVec (mlkemPubKeyBitLen d))
    (i j : Fin d) (r : Fin 256) : BitVec 12 :=
  BitVec.ofFnLE fun b : Fin 12 =>
    pkBits.getLsbD ((i.val * (d * 256) + j.val * 256 + r.val) * 12 + b.val)

/-- Extract the 12-bit coefficient of `t i` at degree `r` from `pkBits`. -/
@[expose] def pkBitsCoeffT (d : ℕ) (pkBits : BitVec (mlkemPubKeyBitLen d))
    (i : Fin d) (r : Fin 256) : BitVec 12 :=
  BitVec.ofFnLE fun b : Fin 12 =>
    pkBits.getLsbD ((d * (d * 256) + i.val * 256 + r.val) * 12 + b.val)

/-- Decode the runtime public-key bit array `pkBits` into `A ∈ R_{2^15}^{d × d}`. -/
@[expose] noncomputable def pkBitsToA (d : ℕ) (pkBits : BitVec (mlkemPubKeyBitLen d)) :
    Matrix (Fin d) (Fin d) (Negacyclic (ZMod (2 ^ 15)) 256) :=
  fun i j => Negacyclic.ofCoefficients fun r => ((pkBitsCoeffA d pkBits i j r).toNat : ZMod (2 ^ 15))

/-- Decode the runtime public-key bit array `pkBits` into `t ∈ R_{2^15}^d`. -/
@[expose] noncomputable def pkBitsToT (d : ℕ) (pkBits : BitVec (mlkemPubKeyBitLen d)) :
    Fin d → Negacyclic (ZMod (2 ^ 15)) 256 :=
  fun i => Negacyclic.ofCoefficients fun r => ((pkBitsCoeffT d pkBits i r).toNat : ZMod (2 ^ 15))

/-- Pack `(A, t)` (with 12-bit coefficients) into `BitVec (mlkemPubKeyBitLen d)`,
matching the exact coefficient-major bit order of `packPubKeyBits64` (`MLKEMDirectLatticeAndPack.lean`). -/
@[expose] noncomputable def encodePubKeyBits (d : ℕ)
    (A : Matrix (Fin d) (Fin d) (Negacyclic (ZMod (2 ^ 15)) 256))
    (t : Fin d → Negacyclic (ZMod (2 ^ 15)) 256) : BitVec (mlkemPubKeyBitLen d) :=
  BitVec.ofFnLE fun idx : Fin (mlkemPubKeyBitLen d) =>
    let coeffIdx := idx.val / 12
    let bitIdx := idx.val % 12
    if h : coeffIdx < d * (d * 256) then
      have hd : 0 < d := by
        by_contra h0; push Not at h0; have : d = 0 := by omega
        subst this; simp at h
      let i : Fin d := ⟨coeffIdx / (d * 256), Nat.div_lt_of_lt_mul (mul_comm d (d * 256) ▸ h)⟩
      let rem := coeffIdx % (d * 256)
      have hrem : rem < d * 256 := Nat.mod_lt coeffIdx (by positivity)
      let j : Fin d := ⟨rem / 256, Nat.div_lt_of_lt_mul (mul_comm d 256 ▸ hrem)⟩
      let r : Fin 256 := ⟨rem % 256, Nat.mod_lt rem (by decide)⟩
      (BitVec.ofNat 12 (Negacyclic.coefficients (A i j) r).val).getLsbD bitIdx
    else
      have hlt : coeffIdx - d * (d * 256) < d * 256 := by
        have hidx := idx.isLt
        dsimp only [mlkemPubKeyBitLen] at hidx
        omega
      let tIdx := coeffIdx - d * (d * 256)
      let i : Fin d := ⟨tIdx / 256, Nat.div_lt_of_lt_mul (mul_comm d 256 ▸ hlt)⟩
      let r : Fin 256 := ⟨tIdx % 256, Nat.mod_lt tIdx (by decide)⟩
      (BitVec.ofNat 12 (Negacyclic.coefficients (t i) r).val).getLsbD bitIdx

lemma coeffIdxA_lt (d : ℕ) (i j : Fin d) (r : Fin 256) :
    i.val * (d * 256) + j.val * 256 + r.val < d * (d * 256) := by
  have hi := i.isLt; have hj := j.isLt; have hr := r.isLt
  have h1 : j.val * 256 + r.val < d * 256 := by nlinarith
  have h2 : (i.val + 1) * (d * 256) ≤ d * (d * 256) := Nat.mul_le_mul_right _ hi
  nlinarith

lemma coeffIdxT_lt (d : ℕ) (i : Fin d) (r : Fin 256) :
    i.val * 256 + r.val < d * 256 := by
  have hi := i.isLt; have hr := r.isLt
  nlinarith

theorem pkBitsToA_encodePubKeyBits (d : ℕ)
    (A : Matrix (Fin d) (Fin d) (Negacyclic (ZMod (2 ^ 15)) 256))
    (t : Fin d → Negacyclic (ZMod (2 ^ 15)) 256)
    (hA : ∀ i j r, (Negacyclic.coefficients (A i j) r).val < 2 ^ 12) :
    pkBitsToA d (encodePubKeyBits d A t) = A := by
  funext i j
  apply Negacyclic.coefficients_injective
  funext r
  unfold pkBitsToA
  rw [Negacyclic.coefficients_ofCoefficients]
  have hbv : pkBitsCoeffA d (encodePubKeyBits d A t) i j r =
      BitVec.ofNat 12 (Negacyclic.coefficients (A i j) r).val := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    unfold pkBitsCoeffA encodePubKeyBits
    rw [getLsbD_ofFnLE_rk, dite_eq_left hb]
    have hcoeff_lt := coeffIdxA_lt d i j r
    have hidx_lt : (i.val * (d * 256) + j.val * 256 + r.val) * 12 + b < mlkemPubKeyBitLen d := by
      dsimp only [mlkemPubKeyBitLen]; omega
    rw [getLsbD_ofFnLE_rk, dite_eq_left hidx_lt]
    dsimp only
    have hdiv12 : ((i.val * (d * 256) + j.val * 256 + r.val) * 12 + b) / 12 =
        i.val * (d * 256) + j.val * 256 + r.val := by omega
    have hmod12 : ((i.val * (d * 256) + j.val * 256 + r.val) * 12 + b) % 12 = b := by omega
    simp only [hdiv12, hmod12, hcoeff_lt, ↓reduceDIte]
    have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hjr : j.val * 256 + r.val < d * 256 := by nlinarith [j.isLt, r.isLt]
    have hdiv_i : (i.val * (d * 256) + j.val * 256 + r.val) / (d * 256) = i.val := by
      have heq : i.val * (d * 256) + j.val * 256 + r.val = (d * 256) * i.val + (j.val * 256 + r.val) := by ring
      rw [heq, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hjr, Nat.add_zero]
    have hmod_i : (i.val * (d * 256) + j.val * 256 + r.val) % (d * 256) = j.val * 256 + r.val := by
      have heq : i.val * (d * 256) + j.val * 256 + r.val = (d * 256) * i.val + (j.val * 256 + r.val) := by ring
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hjr]
    have hdiv_j : (j.val * 256 + r.val) / 256 = j.val := by omega
    have hmod_r : (j.val * 256 + r.val) % 256 = r.val := by omega
    apply congrArg (fun x => (BitVec.ofNat 12 x).getLsbD b)
    apply congrArg ZMod.val
    have hA_eq : A ⟨(i.val * (d * 256) + j.val * 256 + r.val) / (d * 256),
          Nat.div_lt_of_lt_mul (mul_comm d (d * 256) ▸ hcoeff_lt)⟩
        ⟨(i.val * (d * 256) + j.val * 256 + r.val) % (d * 256) / 256,
          Nat.div_lt_of_lt_mul (mul_comm d 256 ▸ Nat.mod_lt _ (by positivity))⟩ = A i j := by
      congr 1
      · exact Fin.ext hdiv_i
      · exact Fin.ext (by dsimp only; rw [hmod_i, hdiv_j])
    have hr_eq : (⟨(i.val * (d * 256) + j.val * 256 + r.val) % (d * 256) % 256,
          Nat.mod_lt _ (by decide)⟩ : Fin 256) = r :=
      Fin.ext (by dsimp only; rw [hmod_i, hmod_r])
    exact congr (congrArg Negacyclic.coefficients hA_eq) hr_eq
  rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hA i j r), ZMod.natCast_zmod_val]

theorem pkBitsToT_encodePubKeyBits (d : ℕ)
    (A : Matrix (Fin d) (Fin d) (Negacyclic (ZMod (2 ^ 15)) 256))
    (t : Fin d → Negacyclic (ZMod (2 ^ 15)) 256)
    (ht : ∀ i r, (Negacyclic.coefficients (t i) r).val < 2 ^ 12) :
    pkBitsToT d (encodePubKeyBits d A t) = t := by
  funext i
  apply Negacyclic.coefficients_injective
  funext r
  unfold pkBitsToT
  rw [Negacyclic.coefficients_ofCoefficients]
  have hbv : pkBitsCoeffT d (encodePubKeyBits d A t) i r =
      BitVec.ofNat 12 (Negacyclic.coefficients (t i) r).val := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    unfold pkBitsCoeffT encodePubKeyBits
    rw [getLsbD_ofFnLE_rk, dite_eq_left hb]
    have hcoeff_lt := coeffIdxT_lt d i r
    have hidx_lt : (d * (d * 256) + i.val * 256 + r.val) * 12 + b < mlkemPubKeyBitLen d := by
      dsimp only [mlkemPubKeyBitLen]; omega
    rw [getLsbD_ofFnLE_rk, dite_eq_left hidx_lt]
    dsimp only
    have hdiv12 : ((d * (d * 256) + i.val * 256 + r.val) * 12 + b) / 12 =
        d * (d * 256) + i.val * 256 + r.val := by omega
    have hmod12 : ((d * (d * 256) + i.val * 256 + r.val) * 12 + b) % 12 = b := by omega
    have hge : ¬(d * (d * 256) + i.val * 256 + r.val < d * (d * 256)) := by omega
    simp only [hdiv12, hmod12, hge, ↓reduceDIte]
    have hsub : d * (d * 256) + i.val * 256 + r.val - d * (d * 256) = i.val * 256 + r.val := by omega
    have hsub_lt : d * (d * 256) + i.val * 256 + r.val - d * (d * 256) < d * 256 := by omega
    apply congrArg (fun x => (BitVec.ofNat 12 x).getLsbD b)
    apply congrArg ZMod.val
    have ht_eq : t ⟨(d * (d * 256) + i.val * 256 + r.val - d * (d * 256)) / 256,
        Nat.div_lt_of_lt_mul (mul_comm d 256 ▸ hsub_lt)⟩ = t i :=
      congrArg t (Fin.ext (by dsimp only; rw [hsub]; omega))
    have hr_eq : (⟨(d * (d * 256) + i.val * 256 + r.val - d * (d * 256)) % 256,
        Nat.mod_lt _ (by decide)⟩ : Fin 256) = r :=
      Fin.ext (by dsimp only; rw [hsub]; omega)
    exact congr (congrArg Negacyclic.coefficients ht_eq) hr_eq
  rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ht i r), ZMod.natCast_zmod_val]

/-- Bridge from `packPubKeyBits64 d A_mat t_vec` (`MLKEMDirectLatticeAndPack.lean`) to `BitVec`:
when `A_mat` and `t_vec` store the `< 2^12` coefficients of `(A, t)`, the bitvector loaded by
`compileLoadedPlacedEpisode` onto `[0 .. mlkemPubKeyBitLen d)` equals `encodePubKeyBits d A t`! -/
theorem packPubKeyBits64_eq_encodePubKeyBits (d : ℕ)
    (A : Matrix (Fin d) (Fin d) (Negacyclic (ZMod (2 ^ 15)) 256))
    (t : Fin d → Negacyclic (ZMod (2 ^ 15)) 256)
    (A_mat : Fin (d * (d * 256)) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word)
    (hA_eq : ∀ (i j : Fin d) (r : Fin 256),
      (A_mat ⟨i.val * (d * 256) + j.val * 256 + r.val, coeffIdxA_lt d i j r⟩).toNat =
        (Negacyclic.coefficients (A i j) r).val)
    (ht_eq : ∀ (i : Fin d) (r : Fin 256),
      (t_vec ⟨i.val * 256 + r.val, coeffIdxT_lt d i r⟩).toNat =
        (Negacyclic.coefficients (t i) r).val) :
    BitVec.ofFnLE (fun idx : Fin (mlkemPubKeyBitLen d) =>
      decide (packPubKeyBits64 d A_mat t_vec idx ≠ (0 : Crypto.Word))) =
      encodePubKeyBits d A t := by
  have hbit : ∀ (w : Crypto.Word) (m : ℕ) (b : ℕ), b < 12 → w.toNat = m →
      decide (((w >>> b) &&& (1 : Crypto.Word)) ≠ 0) = (BitVec.ofNat 12 m).getLsbD b := by
    intro w m b hb hw
    have htest : (((w >>> b) &&& (1 : Crypto.Word)) ≠ 0) ↔ w.getLsbD b = true := by
      constructor
      · intro hne
        by_contra hf
        have hbf : w.getLsbD b = false := Bool.eq_false_iff.mpr hf
        apply hne
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
        by_cases hk0 : k = 0
        · subst hk0; simp [hbf]
        · simp [hk0]
      · intro ht heq
        have h0 := congrArg (fun x : Crypto.Word => x.getLsbD 0) heq
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.add_zero] at h0
        simp [ht] at h0
    rw [decide_eq_decide.mpr htest]
    simp only [BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]
    change decide (w.toNat.testBit b = true) = m.testBit b
    rw [hw]; cases m.testBit b <;> rfl
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  unfold encodePubKeyBits
  rw [getLsbD_ofFnLE_rk, dite_eq_left hp, getLsbD_ofFnLE_rk, dite_eq_left hp]
  unfold packPubKeyBits64
  dsimp only
  split_ifs with hlt
  · have hd : 0 < d := by
      by_contra h0; push Not at h0; have : d = 0 := by omega
      subst this; simp at hlt
    let i : Fin d := ⟨p / 12 / (d * 256), Nat.div_lt_of_lt_mul (mul_comm d (d * 256) ▸ hlt)⟩
    let rem := p / 12 % (d * 256)
    have hrem : rem < d * 256 := Nat.mod_lt (p / 12) (by positivity)
    let j : Fin d := ⟨rem / 256, Nat.div_lt_of_lt_mul (mul_comm d 256 ▸ hrem)⟩
    let r : Fin 256 := ⟨rem % 256, Nat.mod_lt rem (by decide)⟩
    have hidx : (⟨p / 12, hlt⟩ : Fin (d * (d * 256))) =
        ⟨i.val * (d * 256) + j.val * 256 + r.val, coeffIdxA_lt d i j r⟩ := by
      apply Fin.ext; dsimp only [i, j, r, rem]
      have h1 := Nat.div_add_mod (p / 12) (d * 256)
      have h2 := Nat.div_add_mod (p / 12 % (d * 256)) 256
      nlinarith
    rw [hidx]
    exact hbit _ _ (p % 12) (Nat.mod_lt p (by decide)) (hA_eq i j r)
  · have htlt : p / 12 - d * (d * 256) < d * 256 := by
      dsimp only [mlkemPubKeyBitLen] at hp; omega
    let tIdx := p / 12 - d * (d * 256)
    let i : Fin d := ⟨tIdx / 256, Nat.div_lt_of_lt_mul (mul_comm d 256 ▸ htlt)⟩
    let r : Fin 256 := ⟨tIdx % 256, Nat.mod_lt tIdx (by decide)⟩
    have hidx : (⟨p / 12 - d * (d * 256), by
        dsimp only [mlkemPubKeyBitLen] at hp; omega⟩ : Fin (d * 256)) =
        ⟨i.val * 256 + r.val, coeffIdxT_lt d i r⟩ := by
      apply Fin.ext; dsimp only [i, r, tIdx]
      have h1 := Nat.div_add_mod (p / 12 - d * (d * 256)) 256
      omega
    rw [hidx]
    exact hbit _ _ (p % 12) (Nat.mod_lt p (by decide)) (ht_eq i r)

/-! ### 2.2 Reversible 15-Bit Slot Writers (`writeConst15SLP`, `copy12To15SLP`, `mulNegQInv12To15SLP`) -/

private lemma getLsbD_toggleBit_rk {n : ℕ} (v : BitVec n) (k : Fin n) (i : ℕ) (hi : i < n) :
    (toggleBit v k.val).getLsbD i = if i = k.val then !v.getLsbD i else v.getLsbD i := by
  rw [getLsbD_toggleBit v k.val i k.isLt hi]
  by_cases h : i = k.val
  · simp [h]
  · simp [h]

private lemma getLsbD_xorOutWires_at_rk {n j : ℕ} (outW : Fin j → Fin n)
    (hout_inj : Function.Injective outW) (val : BitVec j) (v : BitVec n) (b : Fin j) :
    (xorOutWires outW val v).getLsbD (outW b).val = (v.getLsbD (outW b).val ^^ val.getLsbD b.val) := by
  unfold xorOutWires
  have hgen : ∀ (l : List (Fin j)) (hl : l.Nodup) (acc : BitVec n),
      (l.foldl (fun a c => if val.getLsbD c.val then toggleBit a (outW c).val else a) acc).getLsbD (outW b).val =
      if b ∈ l ∧ val.getLsbD b.val = true then !acc.getLsbD (outW b).val else acc.getLsbD (outW b).val := by
    intro l; induction l with
    | nil => intro _ acc; simp
    | cons c rest ih =>
      intro hl acc
      rw [List.nodup_cons] at hl
      simp only [List.foldl_cons]
      rw [ih hl.2]
      by_cases hcb : c = b
      · subst hcb
        rw [ite_eq_right (fun h => hl.1 h.1)]
        by_cases hvb : val.getLsbD c.val = true
        · rw [ite_eq_left hvb, ite_eq_left ⟨List.mem_cons_self, hvb⟩,
            getLsbD_toggleBit_rk acc (outW c) (outW c).val (outW c).isLt, ite_eq_left rfl]
        · rw [ite_eq_right hvb, ite_eq_right (fun h => hvb h.2)]
      · have hne : (outW b).val ≠ (outW c).val := fun h => hcb (hout_inj (Fin.ext h.symm))
        have hbit : (if val.getLsbD c.val = true then toggleBit acc (outW c).val else acc).getLsbD (outW b).val =
            acc.getLsbD (outW b).val := by
          split_ifs
          · rw [getLsbD_toggleBit_rk acc (outW c) (outW b).val (outW b).isLt, ite_eq_right hne]
          · rfl
        rw [hbit]
        have hiff : (b ∈ rest ∧ val.getLsbD b.val = true) ↔ (b ∈ c :: rest ∧ val.getLsbD b.val = true) := by
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
          · rintro ⟨h1, h2⟩
            rcases List.mem_cons.mp h1 with rfl | h1
            · exact absurd rfl hcb
            · exact ⟨h1, h2⟩
        by_cases hex : b ∈ rest ∧ val.getLsbD b.val = true
        · rw [ite_eq_left hex, ite_eq_left (hiff.mp hex)]
        · rw [ite_eq_right hex, ite_eq_right (fun h => hex (hiff.mpr h))]
  rw [hgen (List.finRange j) (List.nodup_finRange j) v]
  cases val.getLsbD b.val <;> simp [List.mem_finRange]

/-- Write a constant 15-bit value `c` into `outW` via `.not` (`X`) gates (`≤ 15` gates). -/
@[expose] def writeConst15SLP {N : ℕ} (outW : Fin 15 → Fin N) (c : BitVec 15) : List (BoolGate N) :=
  (List.finRange 15).filterMap fun b =>
    if c.getLsbD b.val then some (.not (outW b)) else none

theorem writeConst15SLP_length_le {N : ℕ} (outW : Fin 15 → Fin N) (c : BitVec 15) :
    (writeConst15SLP outW c).length ≤ 15 := by
  unfold writeConst15SLP
  calc ((List.finRange 15).filterMap _).length ≤ (List.finRange 15).length := List.length_filterMap_le _ _
    _ = 15 := List.length_finRange

theorem evalBoolSLP_writeConst15SLP {N : ℕ} (outW : Fin 15 → Fin N) (c : BitVec 15) (v : BitVec N) :
    evalBoolSLP (writeConst15SLP outW c) v = xorOutWires outW c v := by
  unfold writeConst15SLP xorOutWires
  have hgen : ∀ (l : List (Fin 15)) (acc : BitVec N),
      evalBoolSLP (l.filterMap fun b => if c.getLsbD b.val then some (.not (outW b)) else none) acc =
        l.foldl (fun a b => if c.getLsbD b.val then toggleBit a (outW b).val else a) acc := by
    intro l; induction l with
    | nil => intro acc; simp [evalBoolSLP]
    | cons b rest ih =>
      intro acc
      simp only [List.filterMap_cons, List.foldl_cons]
      by_cases hb : c.getLsbD b.val = true
      · simp only [hb, ↓reduceIte, evalBoolSLP, evalBoolGate]
        exact ih (toggleBit acc (outW b).val)
      · simp only [hb]
        exact ih acc
  exact hgen (List.finRange 15) v

/-- Copy a 12-bit input register `inW` into the low 12 bits of a 15-bit register `outW`
using 12 `CNOT` (`BoolGate.xor`) gates. -/
@[expose] def copy12To15SLP {N : ℕ} (inW : Fin 12 → Fin N) (outW : Fin 15 → Fin N)
    (hdisj : ∀ (b : Fin 12), inW b ≠ outW ⟨b.val, by omega⟩) : List (BoolGate N) :=
  (List.finRange 12).map fun b =>
    BoolGate.xor (inW b) (outW ⟨b.val, by omega⟩) (hdisj b)

theorem copy12To15SLP_length {N : ℕ} (inW : Fin 12 → Fin N) (outW : Fin 15 → Fin N)
    (hdisj : ∀ (b : Fin 12), inW b ≠ outW ⟨b.val, by omega⟩) :
    (copy12To15SLP inW outW hdisj).length = 12 := by
  unfold copy12To15SLP; simp [List.length_finRange]

theorem evalBoolSLP_copy12To15SLP {N : ℕ} (inW : Fin 12 → Fin N) (outW : Fin 15 → Fin N)
    (hdisj_all : ∀ (i : Fin 12) (j : Fin 15), inW i ≠ outW j) (v : BitVec N) :
    evalBoolSLP (copy12To15SLP inW outW (fun b => hdisj_all b ⟨b.val, by omega⟩)) v =
      xorOutWires outW (BitVec.ofNat 15 (readInWires inW v).toNat) v := by
  set val : BitVec 15 := BitVec.ofNat 15 (readInWires inW v).toNat
  have hval_lt : ∀ b : Fin 12, val.getLsbD b.val = v.getLsbD (inW b).val := fun b => by
    dsimp only [val]
    have hb15 : b.val < 15 := by omega
    rw [BitVec.getLsbD_ofNat, decide_eq_true hb15, Bool.true_and]
    change (readInWires inW v).getLsbD b.val = v.getLsbD (inW b).val
    rw [getLsbD_readInWires inW v b.val b.isLt]
  have hval_ge : ∀ b : Fin 15, 12 ≤ b.val → val.getLsbD b.val = false := fun b hb => by
    dsimp only [val]
    rw [BitVec.getLsbD_ofNat, decide_eq_true b.isLt, Bool.true_and]
    have hlt : (readInWires inW v).toNat < 2 ^ b.val :=
      lt_of_lt_of_le (readInWires inW v).isLt (Nat.pow_le_pow_right (by omega) hb)
    exact Nat.testBit_lt_two_pow hlt
  unfold copy12To15SLP xorOutWires
  have hgen : ∀ (l : List (Fin 12)) (acc : BitVec N),
      (∀ i : Fin 12, acc.getLsbD (inW i).val = v.getLsbD (inW i).val) →
      evalBoolSLP (l.map fun b => BoolGate.xor (inW b) (outW ⟨b.val, by omega⟩) (hdisj_all b _)) acc =
        l.foldl (fun a b => if val.getLsbD b.val then toggleBit a (outW ⟨b.val, by omega⟩).val else a) acc := by
    intro l; induction l with
    | nil => intro acc _; simp [evalBoolSLP]
    | cons b rest ih =>
      intro acc hacc
      simp only [List.map_cons, evalBoolSLP, evalBoolGate, List.foldl_cons]
      rw [hacc b, hval_lt b]
      by_cases hb : v.getLsbD (inW b).val = true
      · simp only [hb, ↓reduceIte]
        apply ih
        intro i
        rw [getLsbD_toggleBit_rk acc (outW ⟨b.val, by omega⟩) (inW i).val (inW i).isLt,
          ite_eq_right (fun h => hdisj_all i ⟨b.val, by omega⟩ (Fin.ext h)), hacc i]
      · simp only [hb]
        exact ih acc hacc
  rw [hgen (List.finRange 12) v (fun _ => rfl)]
  have htail : ∀ (l : List (Fin 15)) (acc : BitVec N),
      (∀ b ∈ l, 12 ≤ b.val) →
      l.foldl (fun a b => if val.getLsbD b.val then toggleBit a (outW b).val else a) acc = acc := by
    intro l; induction l with
    | nil => intro acc _; rfl
    | cons b rest ih =>
      intro acc hl
      simp only [List.foldl_cons, hval_ge b (hl b List.mem_cons_self), Bool.false_eq_true, ↓reduceIte]
      exact ih acc (fun b' hb' => hl b' (List.mem_cons_of_mem _ hb'))
  have hsplit : List.finRange 15 =
      (List.finRange 12).map (fun b => (⟨b.val, by omega⟩ : Fin 15)) ++
      [⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩] := by decide
  rw [hsplit, List.foldl_append, List.foldl_map]
  symm
  exact htail _ _ (by intro b hb; simp at hb; rcases hb with rfl | rfl | rfl <;> decide)

/-- Constant `-qInv2p15 = 3327 (mod 2^15)` used in `kannanMatInvMod2pK`. -/
@[expose] def negQInv2p15Nat : ℕ := 3327

theorem neg_qInv2p15_eq_3327 : -(qInv2p15 : ZMod (2 ^ 15)) = (negQInv2p15Nat : ZMod (2 ^ 15)) := by
  decide

/-- 12-bit-to-15-bit constant multiplier `x ↦ (3327 * x) mod 2^15` via `truthTableSLP`
(`≤ 2^12 * (4*12 + 15) = 258,048` gates, 12 reusable clean ancillas). -/
@[expose] def mulNegQInv12To15SLP {N : ℕ}
    (inW anc : Fin 12 → Fin N) (outW : Fin 15 → Fin N)
    (hdisj : ∀ i k : Fin 12, inW i ≠ anc k)
    (hanc_inj : Function.Injective anc)
    (hanc_out : ∀ i : Fin 12, ∀ b : Fin 15, anc i ≠ outW b) : List (BoolGate N) :=
  truthTableSLP (by decide : 0 < 12) inW anc outW hdisj hanc_inj hanc_out
    (fun x : BitVec 12 => BitVec.ofNat 15 (negQInv2p15Nat * x.toNat))

theorem mulNegQInv12To15SLP_length_le {N : ℕ}
    (inW anc : Fin 12 → Fin N) (outW : Fin 15 → Fin N)
    (hdisj : ∀ i k : Fin 12, inW i ≠ anc k)
    (hanc_inj : Function.Injective anc)
    (hanc_out : ∀ i : Fin 12, ∀ b : Fin 15, anc i ≠ outW b) :
    (mulNegQInv12To15SLP inW anc outW hdisj hanc_inj hanc_out).length ≤ 258048 := by
  unfold mulNegQInv12To15SLP
  have h := truthTableSLP_length_le (by decide : 0 < 12) inW anc outW hdisj hanc_inj hanc_out
    (fun x : BitVec 12 => BitVec.ofNat 15 (negQInv2p15Nat * x.toNat))
  omega

theorem evalBoolSLP_mulNegQInv12To15SLP {N : ℕ}
    (inW anc : Fin 12 → Fin N) (outW : Fin 15 → Fin N)
    (hin_inj : Function.Injective inW)
    (hdisj : ∀ i k : Fin 12, inW i ≠ anc k)
    (hanc_inj : Function.Injective anc)
    (hin_out : ∀ i : Fin 12, ∀ b : Fin 15, inW i ≠ outW b)
    (hanc_out : ∀ i : Fin 12, ∀ b : Fin 15, anc i ≠ outW b)
    (v : BitVec N) (hanc0 : ∀ i : Fin 12, v.getLsbD (anc i).val = false) :
    evalBoolSLP (mulNegQInv12To15SLP inW anc outW hdisj hanc_inj hanc_out) v =
      xorOutWires outW (BitVec.ofNat 15 (negQInv2p15Nat * (readInWires inW v).toNat)) v :=
  evalBoolSLP_truthTableSLP (by decide : 0 < 12) inW anc outW hin_inj hdisj hanc_inj
    hin_out hanc_out _ v hanc0

/-! ### 2.3 Reversible Kannan Matrix Expander `expandKannanMatsSLP d` -/

/-- Total number of 15-bit coefficient slots across `(M, M_inv)`. -/
abbrev kannanTwoMatSlots (d : ℕ) : ℕ :=
  2 * ((kannanDim d) * (kannanDim d) * 256)

/-- Wire map for the 12-bit coefficient `(i, j, r)` of `A` in `pkBits`. -/
@[expose] def rtPkAWire (d : ℕ) (i j : Fin d) (r : Fin 256) (b : Fin 12) :
    Fin (runtimeKannanTotalWires d) :=
  ⟨(i.val * (d * 256) + j.val * 256 + r.val) * 12 + b.val, by
    have h1 := coeffIdxA_lt d i j r
    have hb := b.isLt
    dsimp only [runtimeKannanTotalWires, mlkemPubKeyBitLen]
    omega⟩

/-- Wire map for the 12-bit coefficient `(i, r)` of `t` in `pkBits`. -/
@[expose] def rtPkTWire (d : ℕ) (i : Fin d) (r : Fin 256) (b : Fin 12) :
    Fin (runtimeKannanTotalWires d) :=
  ⟨(d * (d * 256) + i.val * 256 + r.val) * 12 + b.val, by
    have h1 := coeffIdxT_lt d i r
    have hb := b.isLt
    dsimp only [runtimeKannanTotalWires, mlkemPubKeyBitLen]
    omega⟩

/-- Wire map for the 15-bit output slot `slot` inside `(M, M_inv)`. -/
@[expose] def rtSlotWire (d : ℕ) (slot : Fin (kannanTwoMatSlots d)) (b : Fin 15) :
    Fin (runtimeKannanTotalWires d) :=
  ⟨mlkemPubKeyBitLen d + kannanVecBitLen d + slot.val * 15 + b.val, by
    have hs := slot.isLt
    have hb := b.isLt
    dsimp only [runtimeKannanTotalWires, runtimeKannanAncWires, kannanMatBitLen,
      kannanTwoMatSlots] at *
    omega⟩

/-- Wire map for the 12 shared reusable clean ancilla qubits `ttAnc` at the end of the circuit. -/
@[expose] def rtTTAncWire (d : ℕ) (b : Fin 12) : Fin (runtimeKannanTotalWires d) :=
  ⟨mlkemPubKeyBitLen d + kannanVecBitLen d + kannanMatBitLen d + kannanMatBitLen d +
      kannanVecBitLen d + matVecAncWires (kannanDim d) 256 15 + b.val, by
    have hb := b.isLt
    dsimp only [runtimeKannanTotalWires, runtimeKannanAncWires]
    omega⟩

lemma rtPkAWire_lt (d : ℕ) (i j : Fin d) (r : Fin 256) (b : Fin 12) :
    (rtPkAWire d i j r b).val < mlkemPubKeyBitLen d := by
  have h1 := coeffIdxA_lt d i j r; have hb := b.isLt
  dsimp only [rtPkAWire, mlkemPubKeyBitLen]; omega

lemma rtPkTWire_lt (d : ℕ) (i : Fin d) (r : Fin 256) (b : Fin 12) :
    (rtPkTWire d i r b).val < mlkemPubKeyBitLen d := by
  have h1 := coeffIdxT_lt d i r; have hb := b.isLt
  dsimp only [rtPkTWire, mlkemPubKeyBitLen]; omega

lemma rtPkAWire_inj (d : ℕ) (i j : Fin d) (r : Fin 256) :
    Function.Injective (rtPkAWire d i j r) := by
  intro b₁ b₂ h; have hv := congrArg Fin.val h; dsimp only [rtPkAWire] at hv; exact Fin.ext (by omega)

lemma rtPkTWire_inj (d : ℕ) (i : Fin d) (r : Fin 256) :
    Function.Injective (rtPkTWire d i r) := by
  intro b₁ b₂ h; have hv := congrArg Fin.val h; dsimp only [rtPkTWire] at hv; exact Fin.ext (by omega)

lemma rtSlotWire_inj (d : ℕ) (slot : Fin (kannanTwoMatSlots d)) :
    Function.Injective (rtSlotWire d slot) := by
  intro b₁ b₂ h; have hv := congrArg Fin.val h; dsimp only [rtSlotWire] at hv; exact Fin.ext (by omega)

lemma rtTTAncWire_inj (d : ℕ) : Function.Injective (rtTTAncWire d) := by
  intro b₁ b₂ h; have hv := congrArg Fin.val h; dsimp only [rtTTAncWire] at hv; exact Fin.ext (by omega)

lemma rtSlotWire_disj (d : ℕ) (s₁ s₂ : Fin (kannanTwoMatSlots d)) (hne : s₁ ≠ s₂)
    (b₁ b₂ : Fin 15) : rtSlotWire d s₁ b₁ ≠ rtSlotWire d s₂ b₂ := by
  intro h
  have hv := congrArg Fin.val h; dsimp only [rtSlotWire] at hv
  have hs : s₁.val = s₂.val := by omega
  exact hne (Fin.ext hs)

lemma rtPkAWire_ne_slot (d : ℕ) (i j : Fin d) (r : Fin 256)
    (slot : Fin (kannanTwoMatSlots d)) (b₁ : Fin 12) (b₂ : Fin 15) :
    rtPkAWire d i j r b₁ ≠ rtSlotWire d slot b₂ := by
  intro h; have hv := congrArg Fin.val h; have hlt := rtPkAWire_lt d i j r b₁
  dsimp only [rtSlotWire] at hv; omega

lemma rtPkTWire_ne_slot (d : ℕ) (i : Fin d) (r : Fin 256)
    (slot : Fin (kannanTwoMatSlots d)) (b₁ : Fin 12) (b₂ : Fin 15) :
    rtPkTWire d i r b₁ ≠ rtSlotWire d slot b₂ := by
  intro h; have hv := congrArg Fin.val h; have hlt := rtPkTWire_lt d i r b₁
  dsimp only [rtSlotWire] at hv; omega

lemma rtPkAWire_ne_anc (d : ℕ) (i j : Fin d) (r : Fin 256) (b₁ b₂ : Fin 12) :
    rtPkAWire d i j r b₁ ≠ rtTTAncWire d b₂ := by
  intro h; have hv := congrArg Fin.val h; have hlt := rtPkAWire_lt d i j r b₁
  dsimp only [rtTTAncWire] at hv; omega

lemma rtPkTWire_ne_anc (d : ℕ) (i : Fin d) (r : Fin 256) (b₁ b₂ : Fin 12) :
    rtPkTWire d i r b₁ ≠ rtTTAncWire d b₂ := by
  intro h; have hv := congrArg Fin.val h; have hlt := rtPkTWire_lt d i r b₁
  dsimp only [rtTTAncWire] at hv; omega

lemma rtTTAncWire_ne_slot (d : ℕ) (slot : Fin (kannanTwoMatSlots d))
    (b₁ : Fin 12) (b₂ : Fin 15) : rtTTAncWire d b₁ ≠ rtSlotWire d slot b₂ := by
  intro h; have hv := congrArg Fin.val h
  have hs := slot.isLt; have hb2 := b₂.isLt
  dsimp only [rtTTAncWire, rtSlotWire, kannanMatBitLen, kannanTwoMatSlots] at hv hs
  omega

/-- Target 15-bit value of entry `(isInv, row, col, r)` in `(M, M_inv)` for public-key bits `pkBits`. -/
@[expose] def kannanEntryVal (d : ℕ) (pkBits : BitVec (mlkemPubKeyBitLen d))
    (isInv : Bool) (row col : Fin (kannanDim d)) (r : Fin 256) : BitVec 15 :=
  if h1 : row.val < d then
    if row.val = col.val ∧ r.val = 0 then BitVec.ofNat 15 1 else 0#15
  else if h2 : row.val < 2 * d then
    if hc1 : col.val < d then
      let x := pkBitsCoeffA d pkBits ⟨row.val - d, by omega⟩ ⟨col.val, hc1⟩ r
      if isInv then BitVec.ofNat 15 (negQInv2p15Nat * x.toNat) else BitVec.ofNat 15 x.toNat
    else if hc2 : col.val < 2 * d then
      if row.val = col.val ∧ r.val = 0 then
        if isInv then BitVec.ofNat 15 29441 else BitVec.ofNat 15 3329
      else 0#15
    else
      let x := pkBitsCoeffT d pkBits ⟨row.val - d, by omega⟩ r
      if isInv then BitVec.ofNat 15 (negQInv2p15Nat * x.toNat) else BitVec.ofNat 15 x.toNat
  else
    if row.val = col.val ∧ r.val = 0 then BitVec.ofNat 15 1 else 0#15

/-- Key-uniform `BoolSLP` populating entry `(isInv, row, col, r)` into `rtSlotWire d slot`. -/
@[expose] def expandKannanEntrySLP (d : ℕ) (slot : Fin (kannanTwoMatSlots d))
    (isInv : Bool) (row col : Fin (kannanDim d)) (r : Fin 256) :
    List (BoolGate (runtimeKannanTotalWires d)) :=
  let outW := rtSlotWire d slot
  if h1 : row.val < d then
    if row.val = col.val ∧ r.val = 0 then writeConst15SLP outW (BitVec.ofNat 15 1) else []
  else if h2 : row.val < 2 * d then
    if hc1 : col.val < d then
      let i : Fin d := ⟨row.val - d, by omega⟩
      let j : Fin d := ⟨col.val, hc1⟩
      if isInv then
        mulNegQInv12To15SLP (rtPkAWire d i j r) (rtTTAncWire d) outW
          (rtPkAWire_ne_anc d i j r) (rtTTAncWire_inj d) (rtTTAncWire_ne_slot d slot)
      else
        copy12To15SLP (rtPkAWire d i j r) outW
          (fun b => rtPkAWire_ne_slot d i j r slot b ⟨b.val, by omega⟩)
    else if hc2 : col.val < 2 * d then
      if row.val = col.val ∧ r.val = 0 then
        if isInv then writeConst15SLP outW (BitVec.ofNat 15 29441)
        else writeConst15SLP outW (BitVec.ofNat 15 3329)
      else []
    else
      let i : Fin d := ⟨row.val - d, by omega⟩
      if isInv then
        mulNegQInv12To15SLP (rtPkTWire d i r) (rtTTAncWire d) outW
          (rtPkTWire_ne_anc d i r) (rtTTAncWire_inj d) (rtTTAncWire_ne_slot d slot)
      else
        copy12To15SLP (rtPkTWire d i r) outW
          (fun b => rtPkTWire_ne_slot d i r slot b ⟨b.val, by omega⟩)
  else
    if row.val = col.val ∧ r.val = 0 then writeConst15SLP outW (BitVec.ofNat 15 1) else []

/-- Decompose a flat matrix-pair slot index into `(isInv, row, col, r)`. -/
@[expose] def slotIsInv (d : ℕ) (slot : Fin (kannanTwoMatSlots d)) : Bool :=
  decide ((kannanDim d) * (kannanDim d) * 256 ≤ slot.val)

@[expose] def slotLocalIdx (d : ℕ) (slot : Fin (kannanTwoMatSlots d)) : ℕ :=
  if (kannanDim d) * (kannanDim d) * 256 ≤ slot.val then
    slot.val - (kannanDim d) * (kannanDim d) * 256
  else slot.val

lemma slotLocalIdx_lt (d : ℕ) (slot : Fin (kannanTwoMatSlots d)) :
    slotLocalIdx d slot < (kannanDim d) * (kannanDim d) * 256 := by
  have hs := slot.isLt
  dsimp only [kannanTwoMatSlots, kannanDim] at hs
  unfold slotLocalIdx; dsimp only [kannanDim]; split_ifs <;> omega

@[expose] def slotRow (d : ℕ) (slot : Fin (kannanTwoMatSlots d)) : Fin (kannanDim d) :=
  ⟨slotLocalIdx d slot / 256 / kannanDim d,
    Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (mul_comm ((kannanDim d) * (kannanDim d)) 256 ▸ slotLocalIdx_lt d slot))⟩

@[expose] def slotCol (d : ℕ) (slot : Fin (kannanTwoMatSlots d)) : Fin (kannanDim d) :=
  ⟨slotLocalIdx d slot / 256 % kannanDim d,
    Nat.mod_lt _ (by dsimp only [kannanDim]; omega)⟩

@[expose] def slotDeg (d : ℕ) (slot : Fin (kannanTwoMatSlots d)) : Fin 256 :=
  ⟨slotLocalIdx d slot % 256, Nat.mod_lt _ (by decide)⟩

/-- Target 15-bit value of slot `slot` in `(M, M_inv)` for public-key bits `pkBits`. -/
@[expose] def kannanSlotVal (d : ℕ) (pkBits : BitVec (mlkemPubKeyBitLen d))
    (slot : Fin (kannanTwoMatSlots d)) : BitVec 15 :=
  kannanEntryVal d pkBits (slotIsInv d slot) (slotRow d slot) (slotCol d slot) (slotDeg d slot)

/-- Key-uniform `BoolSLP` populating a single 15-bit slot `slot` of `(M, M_inv)` from `pkBits`. -/
@[expose] def expandKannanSlotSLP (d : ℕ) (slot : Fin (kannanTwoMatSlots d)) :
    List (BoolGate (runtimeKannanTotalWires d)) :=
  expandKannanEntrySLP d slot (slotIsInv d slot) (slotRow d slot) (slotCol d slot) (slotDeg d slot)

private lemma expandKannanEntrySLP_length_le (d : ℕ) (slot : Fin (kannanTwoMatSlots d))
    (isInv : Bool) (row col : Fin (kannanDim d)) (r : Fin 256) :
    (expandKannanEntrySLP d slot isInv row col r).length ≤ if isInv then 258048 else 15 := by
  unfold expandKannanEntrySLP
  dsimp only
  by_cases h1 : row.val < d
  · rw [dite_eq_left h1]
    by_cases hrc : row.val = col.val ∧ r.val = 0
    · rw [ite_eq_left hrc]; cases isInv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact le_trans (writeConst15SLP_length_le _ _) (by omega)
    · rw [ite_eq_right hrc]; simp
  · rw [dite_eq_right h1]
    by_cases h2 : row.val < 2 * d
    · rw [dite_eq_left h2]
      by_cases hc1 : col.val < d
      · rw [dite_eq_left hc1]
        cases isInv
        · simp only [Bool.false_eq_true, ↓reduceIte, copy12To15SLP_length]; omega
        · simp only [↓reduceIte]; exact mulNegQInv12To15SLP_length_le _ _ _ _ _ _
      · rw [dite_eq_right hc1]
        by_cases hc2 : col.val < 2 * d
        · rw [dite_eq_left hc2]
          by_cases hrc : row.val = col.val ∧ r.val = 0
          · rw [ite_eq_left hrc]
            cases isInv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
              exact le_trans (writeConst15SLP_length_le _ _) (by omega)
          · rw [ite_eq_right hrc]; simp
        · rw [dite_eq_right hc2]
          cases isInv
          · simp only [Bool.false_eq_true, ↓reduceIte, copy12To15SLP_length]; omega
          · simp only [↓reduceIte]; exact mulNegQInv12To15SLP_length_le _ _ _ _ _ _
    · rw [dite_eq_right h2]
      by_cases hrc : row.val = col.val ∧ r.val = 0
      · rw [ite_eq_left hrc]; cases isInv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact le_trans (writeConst15SLP_length_le _ _) (by omega)
      · rw [ite_eq_right hrc]; simp

theorem expandKannanSlotSLP_length_le (d : ℕ) (slot : Fin (kannanTwoMatSlots d)) :
    (expandKannanSlotSLP d slot).length ≤
      if (kannanDim d) * (kannanDim d) * 256 ≤ slot.val then 258048 else 15 := by
  unfold expandKannanSlotSLP
  have h := expandKannanEntrySLP_length_le d slot (slotIsInv d slot) (slotRow d slot)
    (slotCol d slot) (slotDeg d slot)
  have his : (slotIsInv d slot = true) ↔ (kannanDim d) * (kannanDim d) * 256 ≤ slot.val := by
    unfold slotIsInv; exact decide_eq_true_iff
  simpa only [his] using h

private lemma xorOutWires_zero_rk {N j : ℕ} (outW : Fin j → Fin N) (v : BitVec N) :
    xorOutWires outW 0#j v = v := by
  unfold xorOutWires
  have hgen : ∀ (l : List (Fin j)) (acc : BitVec N),
      l.foldl (fun a b => if (0#j).getLsbD b.val then toggleBit a (outW b).val else a) acc = acc := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons b rest ih =>
      intro acc
      rw [List.foldl_cons]
      have h0 : (0#j).getLsbD b.val = false := BitVec.getLsbD_zero
      rw [h0]
      exact ih acc
  exact hgen (List.finRange j) v

private lemma evalBoolSLP_expandKannanSlotSLP (d : ℕ)
    (pkBits : BitVec (mlkemPubKeyBitLen d))
    (slot : Fin (kannanTwoMatSlots d)) (s : BitVec (runtimeKannanTotalWires d))
    (hpk : ∀ p : Fin (mlkemPubKeyBitLen d), s.getLsbD p.val = pkBits.getLsbD p.val)
    (hanc : ∀ b : Fin 12, s.getLsbD (rtTTAncWire d b).val = false) :
    evalBoolSLP (expandKannanSlotSLP d slot) s =
      xorOutWires (rtSlotWire d slot) (kannanSlotVal d pkBits slot) s := by
  have hreadA : ∀ (i j : Fin d) (r : Fin 256),
      readInWires (rtPkAWire d i j r) s = pkBitsCoeffA d pkBits i j r := by
    intro i j r
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [getLsbD_readInWires _ _ b hb]
    unfold pkBitsCoeffA; rw [getLsbD_ofFnLE_rk, dite_eq_left hb]
    have hlt := rtPkAWire_lt d i j r ⟨b, hb⟩
    exact hpk ⟨(rtPkAWire d i j r ⟨b, hb⟩).val, hlt⟩
  have hreadT : ∀ (i : Fin d) (r : Fin 256),
      readInWires (rtPkTWire d i r) s = pkBitsCoeffT d pkBits i r := by
    intro i r
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [getLsbD_readInWires _ _ b hb]
    unfold pkBitsCoeffT; rw [getLsbD_ofFnLE_rk, dite_eq_left hb]
    have hlt := rtPkTWire_lt d i r ⟨b, hb⟩
    exact hpk ⟨(rtPkTWire d i r ⟨b, hb⟩).val, hlt⟩
  unfold expandKannanSlotSLP kannanSlotVal
  generalize slotIsInv d slot = isInv
  generalize slotRow d slot = row
  generalize slotCol d slot = col
  generalize slotDeg d slot = r
  unfold expandKannanEntrySLP kannanEntryVal
  dsimp only
  by_cases h1 : row.val < d
  · rw [dite_eq_left h1, dite_eq_left h1]
    by_cases hrc : row.val = col.val ∧ r.val = 0
    · rw [ite_eq_left hrc, ite_eq_left hrc]; exact evalBoolSLP_writeConst15SLP _ _ s
    · rw [ite_eq_right hrc, ite_eq_right hrc]; simp only [evalBoolSLP, xorOutWires_zero_rk]
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : row.val < 2 * d
    · rw [dite_eq_left h2, dite_eq_left h2]
      by_cases hc1 : col.val < d
      · rw [dite_eq_left hc1, dite_eq_left hc1]
        cases isInv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [evalBoolSLP_copy12To15SLP _ _ (rtPkAWire_ne_slot d _ _ _ slot) s, hreadA]
        · simp only [↓reduceIte]
          rw [evalBoolSLP_mulNegQInv12To15SLP _ _ _ (rtPkAWire_inj d _ _ _) _ _ (rtPkAWire_ne_slot d _ _ _ slot) _ s hanc, hreadA]
      · rw [dite_eq_right hc1, dite_eq_right hc1]
        by_cases hc2 : col.val < 2 * d
        · rw [dite_eq_left hc2, dite_eq_left hc2]
          by_cases hrc : row.val = col.val ∧ r.val = 0
          · rw [ite_eq_left hrc, ite_eq_left hrc]
            cases isInv
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact evalBoolSLP_writeConst15SLP _ _ s
            · simp only [↓reduceIte]; exact evalBoolSLP_writeConst15SLP _ _ s
          · rw [ite_eq_right hrc, ite_eq_right hrc]; simp only [evalBoolSLP, xorOutWires_zero_rk]
        · rw [dite_eq_right hc2, dite_eq_right hc2]
          cases isInv
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [evalBoolSLP_copy12To15SLP _ _ (rtPkTWire_ne_slot d _ _ slot) s, hreadT]
          · simp only [↓reduceIte]
            rw [evalBoolSLP_mulNegQInv12To15SLP _ _ _ (rtPkTWire_inj d _ _) _ _ (rtPkTWire_ne_slot d _ _ slot) _ s hanc, hreadT]
    · rw [dite_eq_right h2, dite_eq_right h2]
      by_cases hrc : row.val = col.val ∧ r.val = 0
      · rw [ite_eq_left hrc, ite_eq_left hrc]; exact evalBoolSLP_writeConst15SLP _ _ s
      · rw [ite_eq_right hrc, ite_eq_right hrc]; simp only [evalBoolSLP, xorOutWires_zero_rk]

/-- Full key-uniform `BoolSLP` expanding `pkBits` into `(M, M_inv)` inside the clean ancilla
matrix registers (restoring all 12 `ttAnc` wires cleanly to `0`). -/
@[expose] def expandKannanMatsSLP (d : ℕ) : List (BoolGate (runtimeKannanTotalWires d)) :=
  ((List.finRange (kannanTwoMatSlots d)).map (expandKannanSlotSLP d)).flatten

theorem expandKannanMatsSLP_length_le (d : ℕ) :
    (expandKannanMatsSLP d).length ≤
      (kannanDim d) * (kannanDim d) * 256 * 258063 := by
  unfold expandKannanMatsSLP
  rw [List.length_flatten, List.map_map]
  set M := (kannanDim d) * (kannanDim d) * 256
  have hsum : ∀ (l : List (Fin (kannanTwoMatSlots d))),
      (l.map fun slot => (expandKannanSlotSLP d slot).length).sum ≤
        (l.map fun slot => if M ≤ slot.val then (258048 : ℕ) else 15).sum := by
    intro l; induction l with
    | nil => simp
    | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (expandKannanSlotSLP_length_le d x) ih
  have hcount : ∀ (k : ℕ) (hk : k ≤ 2 * M),
      (((List.finRange (2 * M)).take k).map fun slot => if M ≤ slot.val then (258048 : ℕ) else 15).sum =
        (if k ≤ M then k * 15 else M * 15 + (k - M) * 258048) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hlen : k < (List.finRange (2 * M)).length := by rw [List.length_finRange]; omega
      rw [List.take_succ_eq_append_getElem hlen, List.map_append, List.sum_append, ih (by omega)]
      simp only [List.getElem_finRange, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, Fin.val_cast]
      split_ifs <;> omega
  have h1 := hsum (List.finRange (kannanTwoMatSlots d))
  have htake : (List.finRange (2 * M)).take (2 * M) = List.finRange (2 * M) := by
    rw [List.take_of_length_le]; rw [List.length_finRange]
  have h2 := hcount (2 * M) le_rfl
  rw [htake] at h2
  have h2' : ((List.finRange (2 * M)).map fun slot : Fin (2 * M) =>
      if M ≤ slot.val then (258048 : ℕ) else 15).sum = M * 258063 := by
    rw [h2]; split_ifs with hM
    · have : M = 0 := by omega
      simp [this]
    · have : 2 * M - M = M := by omega
      rw [this]; ring
  exact h1.trans (le_of_eq h2')

/-- Algebraic match: `kannanSlotVal d pkBits slot` equals the exact 15-bit coefficient slice
of `encodeMat (kannanMatMod2pK ...)` (for `slot < u^2 * 256`) or
`encodeMat (kannanMatInvMod2pK ...)` (for `slot ≥ u^2 * 256`). -/
private lemma kannanSlotVal_eq_encodeMat (d : ℕ) (pkBits : BitVec (mlkemPubKeyBitLen d))
    (slot : Fin (kannanTwoMatSlots d)) (b : Fin 15) :
    let u := kannanDim d
    let matSlots := u * u * 256
    let A := pkBitsToA d pkBits
    let t := pkBitsToT d pkBits
    let M := encodeMat u 256 15 (kannanMatMod2pK d 256 15 3329 A t)
    let M_inv := encodeMat u 256 15 (kannanMatInvMod2pK d 256 15 qInv2p15 A t)
    (kannanSlotVal d pkBits slot).getLsbD b.val =
      if _h : slot.val < matSlots then
        M.getLsbD (slot.val * 15 + b.val)
      else
        M_inv.getLsbD ((slot.val - matSlots) * 15 + b.val) := by
  intro u matSlots A t M M_inv
  have hscalar : ∀ (c : ZMod (2 ^ 15)) (r : Fin 256),
      Negacyclic.coefficients (negacyclicScalar 256 15 c) r = if r.val = 0 then c else 0 := by
    intro c r
    unfold negacyclicScalar
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Negacyclic.coefficients_one,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hr : r.val = 0
    · have : r = 0 := Fin.ext hr
      simp [this]
    · have : r ≠ 0 := fun h => hr (congrArg Fin.val h)
      simp [hr, this]
  have hnegmul : ∀ (a : Negacyclic (ZMod (2 ^ 15)) 256) (r : Fin 256),
      Negacyclic.coefficients (-(negacyclicScalar 256 15 qInv2p15 * a)) r =
        (negQInv2p15Nat : ZMod (2 ^ 15)) * Negacyclic.coefficients a r := by
    intro a r
    unfold negacyclicScalar
    rw [← Algebra.smul_def, map_neg, Pi.neg_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      ← neg_mul, neg_qInv2p15_eq_3327]
  have hmat_bit : ∀ (K : MLKEMUnitaryRing u 256 15) (loc : ℕ) (hloc : loc < matSlots),
      let flat := loc / 256
      have hflat : flat < u * u := Nat.div_lt_of_lt_mul (mul_comm (u * u) 256 ▸ hloc)
      have hu : 0 < u := by dsimp only [u, kannanDim]; omega
      let row : Fin u := ⟨flat / u, Nat.div_lt_of_lt_mul hflat⟩
      let col : Fin u := ⟨flat % u, Nat.mod_lt flat hu⟩
      let r : Fin 256 := ⟨loc % 256, Nat.mod_lt loc (by decide)⟩
      (encodeMat u 256 15 K).getLsbD (loc * 15 + b.val) =
        (BitVec.ofNat 15 (Negacyclic.coefficients (K row col) r).val).getLsbD b.val := by
    intro K loc hloc flat hflat hu row col r
    have hp : loc * 15 + b.val < u * u * 256 * 15 := by
      have hb := b.isLt; dsimp only [matSlots] at hloc; omega
    unfold encodeMat
    rw [getLsbD_ofFnLE_rk, dite_eq_left hp]
    have h256_15 : 0 < 256 * 15 := by decide
    simp only [h256_15, ↓reduceDIte]
    have hdiv_nk : (loc * 15 + b.val) / (256 * 15) = flat := by
      have hb := b.isLt; dsimp only [flat]; omega
    have hmod_nk : (loc * 15 + b.val) % (256 * 15) = (loc % 256) * 15 + b.val := by
      have hb := b.isLt; omega
    have hK_eq : K ⟨(loc * 15 + b.val) / (256 * 15) / u,
        Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by
          have hmul : u * u * 256 * 15 = 256 * 15 * (u * u) := by ring
          rw [← hmul]; exact hp))⟩
        ⟨(loc * 15 + b.val) / (256 * 15) % u, Nat.mod_lt _ hu⟩ = K row col := by
      congr 1
      · exact Fin.ext (by dsimp [row]; rw [hdiv_nk])
      · exact Fin.ext (by dsimp [col]; rw [hdiv_nk])
    rw [hK_eq, hmod_nk]
    unfold encodePoly
    have hrm_lt : (loc % 256) * 15 + b.val < 256 * 15 := by
      have h1 : loc % 256 < 256 := Nat.mod_lt loc (by decide)
      have hb := b.isLt; omega
    rw [getLsbD_ofFnLE_rk, dite_eq_left hrm_lt]
    have h15 : 0 < 15 := by decide
    simp only [h15, ↓reduceDIte]
    have hr_eq : (⟨((loc % 256) * 15 + b.val) / 15,
        Nat.div_lt_of_lt_mul (mul_comm 256 15 ▸ hrm_lt)⟩ : Fin 256) = r := by
      apply Fin.ext; dsimp only [r]; have hb := b.isLt; omega
    have hb_eq : ((loc % 256) * 15 + b.val) % 15 = b.val := by have hb := b.isLt; omega
    rw [hr_eq, hb_eq]
  have h1_coeff : ∀ (r : Fin 256),
      Negacyclic.coefficients (1 : Negacyclic (ZMod (2 ^ 15)) 256) r = if r.val = 0 then 1 else 0 := by
    intro r
    rw [Negacyclic.coefficients_one, Pi.single_apply]
    by_cases hr : r.val = 0
    · have : r = 0 := Fin.ext hr; simp [this]
    · have : r ≠ 0 := fun h => hr (congrArg Fin.val h); simp [hr, this]
  have hval_lt15 : ∀ (x : BitVec 12), ((x.toNat : ZMod (2 ^ 15)).val) = x.toNat := fun x => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_trans x.isLt (by decide))]
  have hval_mul : ∀ (x : BitVec 12),
      BitVec.ofNat 15 (((negQInv2p15Nat : ZMod (2 ^ 15)) * (x.toNat : ZMod (2 ^ 15))).val) =
        BitVec.ofNat 15 (negQInv2p15Nat * x.toNat) := fun x => by
    rw [← Nat.cast_mul, ZMod.val_natCast]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  have hentry_M : ∀ (row col : Fin u) (r : Fin 256),
      kannanEntryVal d pkBits false row col r =
        BitVec.ofNat 15 (Negacyclic.coefficients (kannanMatMod2pK d 256 15 3329 A t row col) r).val := by
    intro row col r
    unfold kannanEntryVal kannanMatMod2pK
    dsimp only
    by_cases h1 : row.val < d
    · rw [dite_eq_left h1, dite_eq_left h1]
      by_cases hrc : row.val = col.val
      · rw [ite_eq_left hrc, h1_coeff]
        by_cases hr0 : r.val = 0
        · simp [hrc, hr0]; decide
        · simp [hrc, hr0]
      · simp [hrc]
    · rw [dite_eq_right h1, dite_eq_right h1]
      by_cases h2 : row.val < 2 * d
      · rw [dite_eq_left h2, dite_eq_left h2]
        by_cases hc1 : col.val < d
        · rw [dite_eq_left hc1, dite_eq_left hc1]
          simp only [Bool.false_eq_true, ↓reduceIte, A, pkBitsToA,
            Negacyclic.coefficients_ofCoefficients, hval_lt15]
        · rw [dite_eq_right hc1, dite_eq_right hc1]
          by_cases hc2 : col.val < 2 * d
          · rw [dite_eq_left hc2, dite_eq_left hc2]
            by_cases hrc : row.val = col.val
            · rw [ite_eq_left hrc, hscalar]
              by_cases hr0 : r.val = 0
              · simp [hrc, hr0]; rfl
              · simp [hrc, hr0]
            · simp [hrc]
          · rw [dite_eq_right hc2, dite_eq_right hc2]
            simp only [Bool.false_eq_true, ↓reduceIte, t, pkBitsToT,
              Negacyclic.coefficients_ofCoefficients, hval_lt15]
      · rw [dite_eq_right h2, dite_eq_right h2]
        by_cases hrc : row.val = col.val
        · rw [ite_eq_left hrc, h1_coeff]
          by_cases hr0 : r.val = 0
          · simp [hrc, hr0]; decide
          · simp [hrc, hr0]
        · simp [hrc]
  have hentry_Minv : ∀ (row col : Fin u) (r : Fin 256),
      kannanEntryVal d pkBits true row col r =
        BitVec.ofNat 15 (Negacyclic.coefficients (kannanMatInvMod2pK d 256 15 qInv2p15 A t row col) r).val := by
    intro row col r
    unfold kannanEntryVal kannanMatInvMod2pK
    dsimp only
    by_cases h1 : row.val < d
    · rw [dite_eq_left h1, dite_eq_left h1]
      by_cases hrc : row.val = col.val
      · rw [ite_eq_left hrc, h1_coeff]
        by_cases hr0 : r.val = 0
        · simp [hrc, hr0]; decide
        · simp [hrc, hr0]
      · simp [hrc]
    · rw [dite_eq_right h1, dite_eq_right h1]
      by_cases h2 : row.val < 2 * d
      · rw [dite_eq_left h2, dite_eq_left h2]
        by_cases hc1 : col.val < d
        · rw [dite_eq_left hc1, dite_eq_left hc1, hnegmul]
          simp only [↓reduceIte, A, pkBitsToA, Negacyclic.coefficients_ofCoefficients, hval_mul]
        · rw [dite_eq_right hc1, dite_eq_right hc1]
          by_cases hc2 : col.val < 2 * d
          · rw [dite_eq_left hc2, dite_eq_left hc2]
            by_cases hrc : row.val = col.val
            · rw [ite_eq_left hrc, hscalar]
              by_cases hr0 : r.val = 0
              · simp [hrc, hr0]; rfl
              · simp [hrc, hr0]
            · simp [hrc]
          · rw [dite_eq_right hc2, dite_eq_right hc2, hnegmul]
            simp only [↓reduceIte, t, pkBitsToT, Negacyclic.coefficients_ofCoefficients, hval_mul]
      · rw [dite_eq_right h2, dite_eq_right h2]
        by_cases hrc : row.val = col.val
        · rw [ite_eq_left hrc, h1_coeff]
          by_cases hr0 : r.val = 0
          · simp [hrc, hr0]; decide
          · simp [hrc, hr0]
        · simp [hrc]
  by_cases hlt : slot.val < matSlots
  · have hnle : ¬(kannanDim d * kannanDim d * 256 ≤ slot.val) := by dsimp [matSlots, u] at hlt; omega
    have hisInv : slotIsInv d slot = false := by unfold slotIsInv; exact decide_eq_false hnle
    have hloc_eq : slotLocalIdx d slot = slot.val := by unfold slotLocalIdx; exact ite_eq_right hnle
    rw [dite_eq_left hlt, hmat_bit (kannanMatMod2pK d 256 15 3329 A t) slot.val hlt]
    unfold kannanSlotVal
    rw [hisInv, hentry_M]
    have hrow : slotRow d slot = ⟨slot.val / 256 / u,
        Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (mul_comm (u * u) 256 ▸ hlt))⟩ :=
      Fin.ext (by change slotLocalIdx d slot / 256 / kannanDim d = slot.val / 256 / u; rw [hloc_eq])
    have hcol : slotCol d slot = ⟨slot.val / 256 % u, Nat.mod_lt _ (by dsimp [u, kannanDim]; omega)⟩ :=
      Fin.ext (by change slotLocalIdx d slot / 256 % kannanDim d = slot.val / 256 % u; rw [hloc_eq])
    have hdeg : slotDeg d slot = ⟨slot.val % 256, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext (by change slotLocalIdx d slot % 256 = slot.val % 256; rw [hloc_eq])
    rw [hrow, hcol, hdeg]
  · have hle : kannanDim d * kannanDim d * 256 ≤ slot.val := by dsimp [matSlots, u] at hlt; omega
    have hloc_lt : slot.val - matSlots < matSlots := by
      have hs := slot.isLt; dsimp only [kannanTwoMatSlots, matSlots, u] at *; omega
    have hisInv : slotIsInv d slot = true := by unfold slotIsInv; exact decide_eq_true hle
    have hloc_eq : slotLocalIdx d slot = slot.val - matSlots := by
      unfold slotLocalIdx; exact ite_eq_left hle
    rw [dite_eq_right hlt, hmat_bit (kannanMatInvMod2pK d 256 15 qInv2p15 A t) (slot.val - matSlots) hloc_lt]
    unfold kannanSlotVal
    rw [hisInv, hentry_Minv]
    have hrow : slotRow d slot = ⟨(slot.val - matSlots) / 256 / u,
        Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (mul_comm (u * u) 256 ▸ hloc_lt))⟩ :=
      Fin.ext (by change slotLocalIdx d slot / 256 / kannanDim d = (slot.val - matSlots) / 256 / u; rw [hloc_eq])
    have hcol : slotCol d slot = ⟨(slot.val - matSlots) / 256 % u, Nat.mod_lt _ (by dsimp [u, kannanDim]; omega)⟩ :=
      Fin.ext (by change slotLocalIdx d slot / 256 % kannanDim d = (slot.val - matSlots) / 256 % u; rw [hloc_eq])
    have hdeg : slotDeg d slot = ⟨(slot.val - matSlots) % 256, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext (by change slotLocalIdx d slot % 256 = (slot.val - matSlots) % 256; rw [hloc_eq])
    rw [hrow, hcol, hdeg]

/-- **Exact Forward Semantics of `expandKannanMatsSLP d`**:
For EVERY `pkBits : BitVec (mlkemPubKeyBitLen d)` and EVERY `v : BitVec (kannanVecBitLen d)`,
`expandKannanMatsSLP d` populates the clean ancilla matrix registers with
`(M, M_inv) = (encodeMat B_K, encodeMat B_K⁻¹)`, preserving `pkBits` and `v` identically and
leaving `z`, `matVecAnc`, and `ttAnc` at `0`! -/
theorem evalBoolSLP_expandKannanMatsSLP (d : ℕ)
    (pkBits : BitVec (mlkemPubKeyBitLen d)) (v : BitVec (kannanVecBitLen d)) :
    let u := kannanDim d
    let A := pkBitsToA d pkBits
    let t := pkBitsToT d pkBits
    let M := encodeMat u 256 15 (kannanMatMod2pK d 256 15 3329 A t)
    let M_inv := encodeMat u 256 15 (kannanMatInvMod2pK d 256 15 qInv2p15 A t)
    let zero_tail : BitVec (kannanVecBitLen d + (matVecAncWires u 256 15 + 12)) :=
      glue 0#(kannanVecBitLen d) (glue 0#(matVecAncWires u 256 15) 0#12)
    evalBoolSLP (expandKannanMatsSLP d)
      (glue pkBits (glue v 0#(runtimeKannanAncWires d))) =
    glue pkBits (glue v (glue M (glue M_inv zero_tail))) := by
  intro u A t M M_inv zero_tail
  set s0 : BitVec (runtimeKannanTotalWires d) := glue pkBits (glue v 0#(runtimeKannanAncWires d))
  have hs0_pk : ∀ p : Fin (mlkemPubKeyBitLen d), s0.getLsbD p.val = pkBits.getLsbD p.val := fun p => by
    simp only [s0, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, p.isLt, ↓reduceIte]
  have hs0_anc : ∀ b : Fin 12, s0.getLsbD (rtTTAncWire d b).val = false := fun b => by
    have h1 : ¬((rtTTAncWire d b).val < mlkemPubKeyBitLen d) := by
      dsimp only [rtTTAncWire]; omega
    have h2 : ¬((rtTTAncWire d b).val - mlkemPubKeyBitLen d < kannanVecBitLen d) := by
      dsimp only [rtTTAncWire]; omega
    simp only [s0, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, h2, ↓reduceIte,
      BitVec.getLsbD_zero]
  have hs0_slot : ∀ (slot : Fin (kannanTwoMatSlots d)) (b : Fin 15),
      s0.getLsbD (rtSlotWire d slot b).val = false := fun slot b => by
    have h1 : ¬((rtSlotWire d slot b).val < mlkemPubKeyBitLen d) := by
      dsimp only [rtSlotWire]; omega
    have h2 : ¬((rtSlotWire d slot b).val - mlkemPubKeyBitLen d < kannanVecBitLen d) := by
      dsimp only [rtSlotWire]; omega
    simp only [s0, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, h2, ↓reduceIte,
      BitVec.getLsbD_zero]
  have hgen : ∀ (l : List (Fin (kannanTwoMatSlots d))) (hl : l.Nodup)
      (acc : BitVec (runtimeKannanTotalWires d)),
      (∀ p : Fin (mlkemPubKeyBitLen d), acc.getLsbD p.val = pkBits.getLsbD p.val) →
      (∀ b : Fin 12, acc.getLsbD (rtTTAncWire d b).val = false) →
      let res := evalBoolSLP ((l.map (expandKannanSlotSLP d)).flatten) acc
      (∀ (slot : Fin (kannanTwoMatSlots d)) (b : Fin 15),
        res.getLsbD (rtSlotWire d slot b).val =
          if slot ∈ l then (acc.getLsbD (rtSlotWire d slot b).val ^^ (kannanSlotVal d pkBits slot).getLsbD b.val)
          else acc.getLsbD (rtSlotWire d slot b).val) ∧
      (∀ w : Fin (runtimeKannanTotalWires d),
        (∀ (slot : Fin (kannanTwoMatSlots d)) (b : Fin 15), rtSlotWire d slot b ≠ w) →
        res.getLsbD w.val = acc.getLsbD w.val) := by
    intro l; induction l with
    | nil => intro _ acc _ _; simp [evalBoolSLP]
    | cons s rest ih =>
      intro hl acc hpk hanc
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.flatten_cons, evalBoolSLP_append]
      rw [evalBoolSLP_expandKannanSlotSLP d pkBits s acc hpk hanc]
      set acc1 := xorOutWires (rtSlotWire d s) (kannanSlotVal d pkBits s) acc
      have hpk1 : ∀ p : Fin (mlkemPubKeyBitLen d), acc1.getLsbD p.val = pkBits.getLsbD p.val := fun p => by
        rw [getLsbD_xorOutWires_outside (rtSlotWire d s) _ acc ⟨p.val, by dsimp [runtimeKannanTotalWires]; omega⟩
          (fun b => by intro h; have hv := congrArg Fin.val h; dsimp [rtSlotWire] at hv; omega)]
        exact hpk p
      have hanc1 : ∀ b : Fin 12, acc1.getLsbD (rtTTAncWire d b).val = false := fun b => by
        rw [getLsbD_xorOutWires_outside (rtSlotWire d s) _ acc (rtTTAncWire d b)
          (fun b' => (rtTTAncWire_ne_slot d s b b').symm)]
        exact hanc b
      obtain ⟨ih_slot, ih_out⟩ := ih hl.2 acc1 hpk1 hanc1
      refine ⟨fun slot b => ?_, fun w hw => ?_⟩
      · rw [ih_slot slot b]
        by_cases hss : slot = s
        · subst hss
          rw [ite_eq_right hl.1, ite_eq_left List.mem_cons_self]
          exact getLsbD_xorOutWires_at_rk (rtSlotWire d slot) (rtSlotWire_inj d slot) _ acc b
        · have hne : ∀ b' : Fin 15, rtSlotWire d s b' ≠ rtSlotWire d slot b :=
            fun b' => rtSlotWire_disj d s slot (Ne.symm hss) b' b
          rw [getLsbD_xorOutWires_outside (rtSlotWire d s) _ acc (rtSlotWire d slot b) hne]
          have hiff : slot ∈ rest ↔ slot ∈ s :: rest := by simp [hss]
          by_cases hr : slot ∈ rest
          · rw [ite_eq_left hr, ite_eq_left (hiff.mp hr)]
          · rw [ite_eq_right hr, ite_eq_right (mt hiff.mpr hr)]
      · rw [ih_out w hw, getLsbD_xorOutWires_outside (rtSlotWire d s) _ acc w (fun b => hw s b)]
  obtain ⟨hslots, hout⟩ := hgen (List.finRange (kannanTwoMatSlots d)) (List.nodup_finRange _) s0 hs0_pk hs0_anc
  unfold expandKannanMatsSLP
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  set base := mlkemPubKeyBitLen d + kannanVecBitLen d
  set twoMat := kannanMatBitLen d + kannanMatBitLen d
  by_cases hlt1 : p < mlkemPubKeyBitLen d
  · have hno : ∀ (slot : Fin (kannanTwoMatSlots d)) (b : Fin 15), rtSlotWire d slot b ≠ ⟨p, hp⟩ := by
      intro slot b h; have hv := congrArg Fin.val h; dsimp [rtSlotWire] at hv; omega
    rw [hout ⟨p, hp⟩ hno]
    simp only [s0, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, hlt1, ↓reduceIte]
  · by_cases hlt2 : p < base
    · have hno : ∀ (slot : Fin (kannanTwoMatSlots d)) (b : Fin 15), rtSlotWire d slot b ≠ ⟨p, hp⟩ := by
        intro slot b h; have hv := congrArg Fin.val h; dsimp [rtSlotWire] at hv; omega
      rw [hout ⟨p, hp⟩ hno]
      have hv_lt : p - mlkemPubKeyBitLen d < kannanVecBitLen d := by dsimp [base] at hlt2; omega
      simp only [s0, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, hlt1, hv_lt, ↓reduceIte]
    · by_cases hlt3 : p < base + twoMat
      · have hslot_lt : (p - base) / 15 < kannanTwoMatSlots d := by
          dsimp only [twoMat, kannanMatBitLen, kannanTwoMatSlots, kannanDim] at *; omega
        let slot : Fin (kannanTwoMatSlots d) := ⟨(p - base) / 15, hslot_lt⟩
        let b : Fin 15 := ⟨(p - base) % 15, Nat.mod_lt _ (by decide)⟩
        have hpeq : (rtSlotWire d slot b).val = p := by
          dsimp only [rtSlotWire, slot, b, base]; omega
        conv_lhs => rw [← hpeq]
        rw [hslots slot b, ite_eq_left (List.mem_finRange _), hs0_slot slot b, Bool.false_xor,
          kannanSlotVal_eq_encodeMat d pkBits slot b]
        have hnv : ¬(p - mlkemPubKeyBitLen d < kannanVecBitLen d) := by dsimp [base] at hlt2; omega
        by_cases hm1 : slot.val < u * u * 256
        · rw [dite_eq_left hm1]
          have hm1_bit : p - mlkemPubKeyBitLen d - kannanVecBitLen d < u * u * 256 * 15 := by
            dsimp only [slot, base, kannanMatBitLen, u] at *; omega
          have hidx_eq : slot.val * 15 + b.val = p - mlkemPubKeyBitLen d - kannanVecBitLen d := by
            dsimp only [slot, b, base]; omega
          simp only [M, A, t, u, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, hlt1, hnv,
            hm1_bit, ↓reduceIte, hidx_eq]
        · rw [dite_eq_right hm1]
          have hnm1_bit : ¬(p - mlkemPubKeyBitLen d - kannanVecBitLen d < u * u * 256 * 15) := by
            dsimp only [slot, base, kannanMatBitLen, u] at *; omega
          have hm2_bit : p - mlkemPubKeyBitLen d - kannanVecBitLen d - u * u * 256 * 15 < u * u * 256 * 15 := by
            dsimp only [twoMat, base, kannanMatBitLen, u] at *; omega
          have hidx_eq : (slot.val - u * u * 256) * 15 + b.val =
              p - mlkemPubKeyBitLen d - kannanVecBitLen d - u * u * 256 * 15 := by
            have hge : u * u * 256 ≤ slot.val := by omega
            dsimp only [slot, b, base, kannanMatBitLen, u] at *; omega
          simp only [M_inv, A, t, u, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, hlt1, hnv,
            hnm1_bit, hm2_bit, ↓reduceIte, hidx_eq]
      · have hno : ∀ (slot : Fin (kannanTwoMatSlots d)) (b : Fin 15), rtSlotWire d slot b ≠ ⟨p, hp⟩ := by
          intro slot b h; have hv := congrArg Fin.val h
          have hs := slot.isLt; have hb := b.isLt
          dsimp only [rtSlotWire, base, twoMat, kannanMatBitLen, kannanTwoMatSlots] at hv hs hlt3
          omega
        rw [hout ⟨p, hp⟩ hno]
        have hnv : ¬(p - mlkemPubKeyBitLen d < kannanVecBitLen d) := by dsimp [base] at hlt2; omega
        have hnm1 : ¬(p - mlkemPubKeyBitLen d - kannanVecBitLen d < u * u * 256 * 15) := by
          dsimp only [base, twoMat, kannanMatBitLen, u] at hlt3 ⊢; omega
        have hnm2 : ¬(p - mlkemPubKeyBitLen d - kannanVecBitLen d - u * u * 256 * 15 < u * u * 256 * 15) := by
          dsimp only [base, twoMat, kannanMatBitLen, u] at hlt3 ⊢; omega
        have htail_zero : zero_tail.getLsbD (p - mlkemPubKeyBitLen d - kannanVecBitLen d -
            u * u * 256 * 15 - u * u * 256 * 15) = false := by
          simp only [zero_tail, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
            BitVec.getLsbD_zero, ite_self]
        simp only [s0, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, hlt1, hnv, hnm1, hnm2,
          ↓reduceIte, BitVec.getLsbD_zero, htail_zero]

/-! ### 2.4 Key-Uniform `runtimeKannanPushforwardSLP` & `runtimeKannanPushforwardPlaced` -/

/-- Injective wire embedding lifting `inPlaceUnitaryActionSLP (2*d+1) 256 15` onto the
`(M, M_inv, v, z, matVecAnc)` slice of `runtimeKannanTotalWires d` (leaving `pkBits` and `ttAnc`
completely untouched). -/
@[expose] def runtimeInPlaceEmbed (d : ℕ)
    (w : Fin (inPlaceTotalWires (kannanDim d) 256 15)) :
    Fin (runtimeKannanTotalWires d) :=
  let matLen := kannanMatBitLen d
  let vecLen := kannanVecBitLen d
  let pkLen := mlkemPubKeyBitLen d
  if h1 : w.val < matLen + matLen then
    -- `(M, M_inv)` in `[pkLen + vecLen .. pkLen + vecLen + 2*matLen)`
    ⟨pkLen + vecLen + w.val, by
      dsimp only [runtimeKannanTotalWires, runtimeKannanAncWires, matLen, vecLen, pkLen]; omega⟩
  else if h2 : w.val < matLen + matLen + vecLen then
    -- `v` in `[pkLen .. pkLen + vecLen)`
    ⟨pkLen + (w.val - (matLen + matLen)), by
      dsimp only [runtimeKannanTotalWires, runtimeKannanAncWires, matLen, vecLen, pkLen]; omega⟩
  else
    -- `(z, matVecAnc)` in `[pkLen + vecLen + 2*matLen .. pkLen + vecLen + 2*matLen + vecLen + mvAnc)`
    ⟨pkLen + vecLen + matLen + matLen + (w.val - (matLen + matLen + vecLen)), by
      have hw := w.isLt
      dsimp only [inPlaceTotalWires] at hw
      dsimp only [runtimeKannanTotalWires, runtimeKannanAncWires, matLen, vecLen, pkLen,
        kannanMatBitLen, kannanVecBitLen] at *
      omega⟩

theorem runtimeInPlaceEmbed_injective (d : ℕ) : Function.Injective (runtimeInPlaceEmbed d) := by
  intro w₁ w₂ h
  have hv := congrArg Fin.val h
  unfold runtimeInPlaceEmbed at hv
  dsimp only at hv
  split_ifs at hv <;> (dsimp only at hv; apply Fin.ext; omega)

/-- **Key-Uniform Runtime Public-Key Kannan Pushforward `BoolSLP`** (completely independent of `(A, t)`!):
1. Reversibly expands runtime `pkBits` into `(M, M_inv)` inside clean ancilla registers,
2. Applies `inPlaceUnitaryActionSLP (2*d+1) 256 15` on `(M, M_inv, v, z, matVecAnc)`,
3. Reversibly uncomputes `(M, M_inv)` back to `0` via `(expandKannanMatsSLP d).reverse`. -/
@[expose] def runtimeKannanPushforwardSLP (d : ℕ) :
    List (BoolGate (runtimeKannanTotalWires d)) :=
  expandKannanMatsSLP d ++
  mapBoolSLP (runtimeInPlaceEmbed d) (runtimeInPlaceEmbed_injective d)
    (inPlaceUnitaryActionSLP (kannanDim d) 256 15 (by decide)) ++
  (expandKannanMatsSLP d).reverse

/-- Native `{X, CNOT, CCX}` `Placed` circuit for `runtimeKannanPushforwardSLP d`. -/
@[expose] def runtimeKannanPushforwardPlaced (d : ℕ) :
    List (Placed (runtimeKannanTotalWires d) Crypto.Gate) :=
  boolSLPToPlaced (runtimeKannanPushforwardSLP d)

/-! ### 2.5 Exact Polynomial & Concrete Gate-Count Bounds -/

/-- Explicit polynomial native gate-count bound for `runtimeKannanPushforwardSLP d` for all `d`. -/
theorem runtimeKannanPushforwardSLP_length_le (d : ℕ) :
    (runtimeKannanPushforwardSLP d).length ≤
      2 * ((2 * d + 1) * (2 * ((2 * d + 1) * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) +
        5 * 256 * 15)) + 256 * 15)) + 3 * ((2 * d + 1) * 256 * 15) +
      2 * ((2 * d + 1) * (2 * d + 1) * 256 * 258063) := by
  unfold runtimeKannanPushforwardSLP
  rw [List.length_append, List.length_append, List.length_reverse, mapBoolSLP_length]
  have hexp := expandKannanMatsSLP_length_le d
  have hip : (inPlaceUnitaryActionSLP (kannanDim d) 256 15 (by decide)).length ≤
      2 * ((kannanDim d) * (2 * ((kannanDim d) * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) +
        5 * 256 * 15)) + 256 * 15)) + 3 * ((kannanDim d) * 256 * 15) := by
    have h := inPlaceUnitaryActionOracle_length_le (kannanDim d) 256 15 (by decide)
    unfold inPlaceUnitaryActionOracle at h
    rwa [boolSLPToPlaced_length] at h
  dsimp only [kannanDim] at hexp hip ⊢
  omega

/-- Concrete native `{X, CNOT, CCX}` gate counts of `runtimeKannanPushforwardPlaced`:
- ML-KEM-512 (`d = 2`, `u = 5`): **`< 2^36`** native gates
- ML-KEM-768 (`d = 3`, `u = 7`): **`< 2^37`** native gates
- ML-KEM-1024 (`d = 4`, `u = 9`): **`< 2^38`** native gates. -/
theorem runtimeKannanPushforwardPlaced_length_lt :
    (runtimeKannanPushforwardPlaced 2).length < 2 ^ 36 ∧
    (runtimeKannanPushforwardPlaced 3).length < 2 ^ 37 ∧
    (runtimeKannanPushforwardPlaced 4).length < 2 ^ 38 := by
  have h2 := runtimeKannanPushforwardSLP_length_le 2
  have h3 := runtimeKannanPushforwardSLP_length_le 3
  have h4 := runtimeKannanPushforwardSLP_length_le 4
  unfold runtimeKannanPushforwardPlaced
  rw [boolSLPToPlaced_length, boolSLPToPlaced_length, boolSLPToPlaced_length]
  exact ⟨lt_of_le_of_lt h2 (by norm_num),
         lt_of_le_of_lt h3 (by norm_num),
         lt_of_le_of_lt h4 (by norm_num)⟩

/-! ### 2.6 Exact Semantics, Superposition Pushforward & Unitarity -/

private lemma evalBoolSLP_inPlaceAction_exact (d : ℕ)
    (M M_inv : BitVec (kannanMatBitLen d)) (v : BitVec (kannanVecBitLen d))
    (hinv : matVecBitVec (kannanDim d) 256 15 M_inv (matVecBitVec (kannanDim d) 256 15 M v) = v) :
    let zero_aux : BitVec (kannanVecBitLen d + matVecAncWires (kannanDim d) 256 15) :=
      glue 0#(kannanVecBitLen d) 0#(matVecAncWires (kannanDim d) 256 15)
    evalBoolSLP (inPlaceUnitaryActionSLP (kannanDim d) 256 15 (by decide))
      (glue M (glue M_inv (glue v zero_aux))) =
      glue M (glue M_inv (glue (matVecBitVec (kannanDim d) 256 15 M v) zero_aux)) := by
  intro zero_aux
  have hco := circuitOperator_inPlaceUnitaryActionOracle (kannanDim d) 256 15 (by decide) M M_inv v hinv
  change circuitOperator (boolSLPToPlaced (inPlaceUnitaryActionSLP (kannanDim d) 256 15 (by decide))) *ᵥ
    basisKet (glue M (glue M_inv (glue v zero_aux))) =
    basisKet (glue M (glue M_inv (glue (matVecBitVec (kannanDim d) 256 15 M v) zero_aux))) at hco
  rw [circuitOperator_boolSLPToPlaced] at hco
  have hb := funext fun y => unitaryOfGates_compileBoolSLP_basis
    (inPlaceUnitaryActionSLP (kannanDim d) 256 15 (by decide))
    (glue M (glue M_inv (glue v zero_aux))) y
  have heq : basisKet (evalBoolSLP (inPlaceUnitaryActionSLP (kannanDim d) 256 15 (by decide))
      (glue M (glue M_inv (glue v zero_aux)))) =
      basisKet (glue M (glue M_inv (glue (matVecBitVec (kannanDim d) 256 15 M v) zero_aux))) :=
    hb.symm.trans hco
  by_contra hne
  have hval := congrArg (fun f : BitVec (inPlaceTotalWires (kannanDim d) 256 15) → ℂ =>
    f (glue M (glue M_inv (glue (matVecBitVec (kannanDim d) 256 15 M v) zero_aux)))) heq
  simp only [basisKet, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at hval
  exact zero_ne_one hval

private lemma getLsbD_glue_rk {a b : ℕ} (x : BitVec a) (y : BitVec b) (p : ℕ) :
    (glue x y).getLsbD p = if p < a then x.getLsbD p else y.getLsbD (p - a) := by
  simp only [glue, BitVec.getLsbD_cast, BitVec.getLsbD_append]

/-- **Exact Bitvector Action of `runtimeKannanPushforwardSLP d`**:
For EVERY runtime `pkBits : BitVec (mlkemPubKeyBitLen d)` and EVERY `v : BitVec ((2*d+1)*256*15)`,
maps `(pkBits, v, 0) ↦ (pkBits, B_K(pkBits) · v mod 2^15, 0)` with zero ancilla garbage! -/
theorem evalBoolSLP_runtimeKannanPushforwardSLP (d : ℕ)
    (pkBits : BitVec (mlkemPubKeyBitLen d)) (v : BitVec (kannanVecBitLen d)) :
    let M := encodeMat (kannanDim d) 256 15
      (kannanMatMod2pK d 256 15 3329 (pkBitsToA d pkBits) (pkBitsToT d pkBits))
    evalBoolSLP (runtimeKannanPushforwardSLP d)
      (glue pkBits (glue v 0#(runtimeKannanAncWires d))) =
    glue pkBits (glue (matVecBitVec (kannanDim d) 256 15 M v) 0#(runtimeKannanAncWires d)) := by
  intro M
  let A := pkBitsToA d pkBits
  let t := pkBitsToT d pkBits
  let M_inv : BitVec (kannanMatBitLen d) :=
    encodeMat (kannanDim d) 256 15 (kannanMatInvMod2pK d 256 15 qInv2p15 A t)
  let mv : BitVec (kannanVecBitLen d) := matVecBitVec (kannanDim d) 256 15 M v
  let zero_aux : BitVec (kannanVecBitLen d + matVecAncWires (kannanDim d) 256 15) :=
    glue 0#(kannanVecBitLen d) 0#(matVecAncWires (kannanDim d) 256 15)
  let zero_tail : BitVec (kannanVecBitLen d + (matVecAncWires (kannanDim d) 256 15 + 12)) :=
    glue 0#(kannanVecBitLen d) (glue 0#(matVecAncWires (kannanDim d) 256 15) 0#12)
  let s0 : BitVec (runtimeKannanTotalWires d) := glue pkBits (glue v 0#(runtimeKannanAncWires d))
  let s1 : BitVec (runtimeKannanTotalWires d) := glue pkBits (glue v (glue M (glue M_inv zero_tail)))
  let s2 : BitVec (runtimeKannanTotalWires d) := glue pkBits (glue mv (glue M (glue M_inv zero_tail)))
  let s3 : BitVec (runtimeKannanTotalWires d) := glue pkBits (glue mv 0#(runtimeKannanAncWires d))
  unfold runtimeKannanPushforwardSLP
  rw [evalBoolSLP_append, evalBoolSLP_append]
  -- Step 1: expand `pkBits ↦ (M, M_inv)`
  have hstep1 : evalBoolSLP (expandKannanMatsSLP d) s0 = s1 :=
    evalBoolSLP_expandKannanMatsSLP d pkBits v
  -- Step 2: apply `inPlaceUnitaryActionSLP` on `(M, M_inv, v, z, matVecAnc)`
  have hinv : matVecBitVec (kannanDim d) 256 15 M_inv (matVecBitVec (kannanDim d) 256 15 M v) = v :=
    matVecBitVec_kannanInv_kannan d 256 15 (by decide) 3329 qInv2p15 qInv2p15_mul A t v
  have hstep2 : evalBoolSLP (mapBoolSLP (runtimeInPlaceEmbed d) (runtimeInPlaceEmbed_injective d)
      (inPlaceUnitaryActionSLP (kannanDim d) 256 15 (by decide))) s1 = s2 := by
    obtain ⟨hpres, hpull⟩ := evalBoolSLP_mapBoolSLP (runtimeInPlaceEmbed d)
      (runtimeInPlaceEmbed_injective d) (inPlaceUnitaryActionSLP (kannanDim d) 256 15 (by decide)) s1
    have hpull_s1 : pullBits (runtimeInPlaceEmbed d) s1 = glue M (glue M_inv (glue v zero_aux)) := by
      apply BitVec.eq_of_getLsbD_eq; intro p hp
      have hpb := getLsbD_pullBits (runtimeInPlaceEmbed d) s1 ⟨p, hp⟩
      dsimp only at hpb; rw [hpb]
      unfold runtimeInPlaceEmbed; dsimp only
      by_cases h1 : p < kannanMatBitLen d + kannanMatBitLen d
      · rw [dite_eq_left h1]
        have hnpk : ¬(mlkemPubKeyBitLen d + kannanVecBitLen d + p < mlkemPubKeyBitLen d) := by omega
        have hnv : ¬(mlkemPubKeyBitLen d + kannanVecBitLen d + p - mlkemPubKeyBitLen d < kannanVecBitLen d) := by omega
        have hsub : mlkemPubKeyBitLen d + kannanVecBitLen d + p - mlkemPubKeyBitLen d - kannanVecBitLen d = p := by omega
        simp only [s1, inPlaceTotalWires, getLsbD_glue_rk, hnpk, hnv, hsub, ↓reduceIte]
        by_cases hm : p < kannanDim d * kannanDim d * 256 * 15
        · simp only [hm, ↓reduceIte]
        · have hm2 : p - kannanDim d * kannanDim d * 256 * 15 < kannanMatBitLen d := by
            dsimp only [kannanMatBitLen] at *; omega
          simp only [hm, hm2, ↓reduceIte]
      · rw [dite_eq_right h1]
        by_cases h2 : p < kannanMatBitLen d + kannanMatBitLen d + kannanVecBitLen d
        · rw [dite_eq_left h2]
          have hnpk : ¬(mlkemPubKeyBitLen d + (p - (kannanMatBitLen d + kannanMatBitLen d)) < mlkemPubKeyBitLen d) := by omega
          have hv_lt : mlkemPubKeyBitLen d + (p - (kannanMatBitLen d + kannanMatBitLen d)) - mlkemPubKeyBitLen d < kannanVecBitLen d := by omega
          have hsub : mlkemPubKeyBitLen d + (p - (kannanMatBitLen d + kannanMatBitLen d)) - mlkemPubKeyBitLen d =
              p - kannanDim d * kannanDim d * 256 * 15 - kannanMatBitLen d := by
            dsimp only [kannanMatBitLen] at *; omega
          have hnm1 : ¬(p < kannanDim d * kannanDim d * 256 * 15) := by
            dsimp only [kannanMatBitLen] at *; omega
          have hnm2 : ¬(p - kannanDim d * kannanDim d * 256 * 15 < kannanMatBitLen d) := by
            dsimp only [kannanMatBitLen] at *; omega
          have hv2 : p - kannanDim d * kannanDim d * 256 * 15 - kannanMatBitLen d < kannanVecBitLen d := by
            dsimp only [kannanMatBitLen] at *; omega
          simp only [s1, inPlaceTotalWires, getLsbD_glue_rk, hnpk, hsub, hnm1, hnm2, hv2, ↓reduceIte]
        · rw [dite_eq_right h2]
          have hnpk : ¬(mlkemPubKeyBitLen d + kannanVecBitLen d + kannanMatBitLen d + kannanMatBitLen d +
              (p - (kannanMatBitLen d + kannanMatBitLen d + kannanVecBitLen d)) < mlkemPubKeyBitLen d) := by omega
          have hnv : ¬(mlkemPubKeyBitLen d + kannanVecBitLen d + kannanMatBitLen d + kannanMatBitLen d +
              (p - (kannanMatBitLen d + kannanMatBitLen d + kannanVecBitLen d)) - mlkemPubKeyBitLen d < kannanVecBitLen d) := by omega
          have hnm1 : ¬(p < kannanDim d * kannanDim d * 256 * 15) := by
            dsimp only [kannanMatBitLen] at *; omega
          have hnm2 : ¬(p - kannanDim d * kannanDim d * 256 * 15 < kannanMatBitLen d) := by
            dsimp only [kannanMatBitLen] at *; omega
          have hnv2 : ¬(p - kannanDim d * kannanDim d * 256 * 15 - kannanMatBitLen d < kannanVecBitLen d) := by
            dsimp only [kannanMatBitLen] at *; omega
          have hnm1' : ¬(mlkemPubKeyBitLen d + kannanVecBitLen d + kannanMatBitLen d + kannanMatBitLen d +
              (p - (kannanMatBitLen d + kannanMatBitLen d + kannanVecBitLen d)) - mlkemPubKeyBitLen d - kannanVecBitLen d <
              kannanDim d * kannanDim d * 256 * 15) := by
            dsimp only [kannanMatBitLen] at *; omega
          have hnm2' : ¬(mlkemPubKeyBitLen d + kannanVecBitLen d + kannanMatBitLen d + kannanMatBitLen d +
              (p - (kannanMatBitLen d + kannanMatBitLen d + kannanVecBitLen d)) - mlkemPubKeyBitLen d - kannanVecBitLen d -
              kannanDim d * kannanDim d * 256 * 15 < kannanMatBitLen d) := by
            dsimp only [kannanMatBitLen] at *; omega
          simp only [s1, zero_tail, zero_aux, inPlaceTotalWires, getLsbD_glue_rk, hnpk, hnv, hnm1,
            hnm2, hnv2, hnm1', hnm2', ↓reduceIte, BitVec.getLsbD_zero, ite_self]
    have hact := evalBoolSLP_inPlaceAction_exact d M M_inv v hinv
    have hpull' : pullBits (runtimeInPlaceEmbed d)
        (evalBoolSLP (mapBoolSLP (runtimeInPlaceEmbed d) (runtimeInPlaceEmbed_injective d)
          (inPlaceUnitaryActionSLP (kannanDim d) 256 15 (by decide))) s1) =
        glue M (glue M_inv (glue mv zero_aux)) := by
      rw [hpull, hpull_s1]; exact hact
    have hm_eq : kannanMatBitLen d = kannanDim d * kannanDim d * 256 * 15 := rfl
    have hv_eq : kannanVecBitLen d = kannanDim d * 256 * 15 := rfl
    apply BitVec.eq_of_getLsbD_eq; intro p hp
    by_cases hpk_lt : p < mlkemPubKeyBitLen d
    · have hout : ∀ i : Fin (inPlaceTotalWires (kannanDim d) 256 15), runtimeInPlaceEmbed d i ≠ ⟨p, hp⟩ := by
        intro i h; have hv := congrArg Fin.val h; unfold runtimeInPlaceEmbed at hv; dsimp only at hv
        split_ifs at hv <;> (dsimp only at hv; omega)
      rw [hpres ⟨p, hp⟩ hout]
      simp only [s1, s2, getLsbD_glue_rk, hpk_lt, ↓reduceIte]
    · by_cases hv_lt : p < mlkemPubKeyBitLen d + kannanVecBitLen d
      · let i : Fin (inPlaceTotalWires (kannanDim d) 256 15) :=
          ⟨kannanMatBitLen d + kannanMatBitLen d + (p - mlkemPubKeyBitLen d), by
            dsimp only [inPlaceTotalWires, kannanMatBitLen, kannanVecBitLen] at hv_lt ⊢; omega⟩
        have hem : runtimeInPlaceEmbed d i = ⟨p, hp⟩ := by
          apply Fin.ext; unfold runtimeInPlaceEmbed; dsimp only [i]
          have h1 : ¬(kannanMatBitLen d + kannanMatBitLen d + (p - mlkemPubKeyBitLen d) <
              kannanMatBitLen d + kannanMatBitLen d) := by omega
          have h2 : kannanMatBitLen d + kannanMatBitLen d + (p - mlkemPubKeyBitLen d) <
              kannanMatBitLen d + kannanMatBitLen d + kannanVecBitLen d := by omega
          rw [dite_eq_right h1, dite_eq_left h2]; dsimp only; omega
        have hbit := congrArg (fun bv : BitVec (inPlaceTotalWires (kannanDim d) 256 15) => bv.getLsbD i.val) hpull'
        rw [getLsbD_pullBits, hem] at hbit
        dsimp only at hbit; rw [hbit]
        have hv1 : p - mlkemPubKeyBitLen d < kannanVecBitLen d := by omega
        have hnm1 : ¬(i.val < kannanDim d * kannanDim d * 256 * 15) := by
          dsimp only [i, kannanMatBitLen]; omega
        have hnm2 : ¬(i.val - kannanDim d * kannanDim d * 256 * 15 < kannanMatBitLen d) := by
          dsimp only [i, kannanMatBitLen]; omega
        have hv2 : i.val - kannanDim d * kannanDim d * 256 * 15 - kannanMatBitLen d < kannanVecBitLen d := by
          dsimp only [i, kannanMatBitLen]; omega
        have hsub : i.val - kannanDim d * kannanDim d * 256 * 15 - kannanMatBitLen d =
            p - mlkemPubKeyBitLen d := by
          dsimp only [i, kannanMatBitLen]; omega
        simp only [s2, inPlaceTotalWires, getLsbD_glue_rk, hpk_lt, hv1, hnm1, hnm2, hsub, ↓reduceIte]
      · by_cases hm_lt : p < mlkemPubKeyBitLen d + kannanVecBitLen d + kannanMatBitLen d + kannanMatBitLen d
        · let i : Fin (inPlaceTotalWires (kannanDim d) 256 15) :=
            ⟨p - (mlkemPubKeyBitLen d + kannanVecBitLen d), by
              dsimp only [inPlaceTotalWires, kannanMatBitLen, kannanVecBitLen] at hm_lt ⊢; omega⟩
          have hem : runtimeInPlaceEmbed d i = ⟨p, hp⟩ := by
            apply Fin.ext; unfold runtimeInPlaceEmbed; dsimp only [i]
            have h1 : p - (mlkemPubKeyBitLen d + kannanVecBitLen d) <
                kannanMatBitLen d + kannanMatBitLen d := by omega
            rw [dite_eq_left h1]; dsimp only; omega
          have hbit := congrArg (fun bv : BitVec (inPlaceTotalWires (kannanDim d) 256 15) => bv.getLsbD i.val) hpull'
          rw [getLsbD_pullBits, hem] at hbit
          dsimp only at hbit; rw [hbit]
          have hnv : ¬(p - mlkemPubKeyBitLen d < kannanVecBitLen d) := by omega
          have hsub : p - mlkemPubKeyBitLen d - kannanVecBitLen d = i.val := by dsimp [i]; omega
          simp only [s2, inPlaceTotalWires, getLsbD_glue_rk, hpk_lt, hnv, hsub, ↓reduceIte]
          by_cases hm1 : i.val < kannanDim d * kannanDim d * 256 * 15
          · simp only [hm1, ↓reduceIte]
          · have hm2 : i.val - kannanDim d * kannanDim d * 256 * 15 < kannanMatBitLen d := by
              dsimp only [i] at hm1 ⊢; omega
            simp only [hm1, hm2, ↓reduceIte]
        · by_cases haux_lt : p < mlkemPubKeyBitLen d + kannanVecBitLen d + kannanMatBitLen d +
              kannanMatBitLen d + kannanVecBitLen d + matVecAncWires (kannanDim d) 256 15
          · let i : Fin (inPlaceTotalWires (kannanDim d) 256 15) :=
              ⟨kannanMatBitLen d + kannanMatBitLen d + kannanVecBitLen d +
                (p - (mlkemPubKeyBitLen d + kannanVecBitLen d + kannanMatBitLen d + kannanMatBitLen d)), by
                  dsimp only [inPlaceTotalWires, kannanMatBitLen, kannanVecBitLen] at *; omega⟩
            have hem : runtimeInPlaceEmbed d i = ⟨p, hp⟩ := by
              apply Fin.ext; unfold runtimeInPlaceEmbed; dsimp only [i]
              have h1 : ¬(kannanMatBitLen d + kannanMatBitLen d + kannanVecBitLen d +
                  (p - (mlkemPubKeyBitLen d + kannanVecBitLen d + kannanMatBitLen d + kannanMatBitLen d)) <
                  kannanMatBitLen d + kannanMatBitLen d) := by omega
              have h2 : ¬(kannanMatBitLen d + kannanMatBitLen d + kannanVecBitLen d +
                  (p - (mlkemPubKeyBitLen d + kannanVecBitLen d + kannanMatBitLen d + kannanMatBitLen d)) <
                  kannanMatBitLen d + kannanMatBitLen d + kannanVecBitLen d) := by omega
              rw [dite_eq_right h1, dite_eq_right h2]; dsimp only; omega
            have hbit := congrArg (fun bv : BitVec (inPlaceTotalWires (kannanDim d) 256 15) => bv.getLsbD i.val) hpull'
            rw [getLsbD_pullBits, hem] at hbit
            dsimp only at hbit; rw [hbit]
            have hnv : ¬(p - mlkemPubKeyBitLen d < kannanVecBitLen d) := by omega
            have hnm1 : ¬(p - mlkemPubKeyBitLen d - kannanVecBitLen d <
                kannanDim d * kannanDim d * 256 * 15) := by omega
            have hnm2 : ¬(p - mlkemPubKeyBitLen d - kannanVecBitLen d -
                kannanDim d * kannanDim d * 256 * 15 < kannanMatBitLen d) := by omega
            have hi1 : ¬(i.val < kannanDim d * kannanDim d * 256 * 15) := by
              dsimp only [i, kannanMatBitLen]; omega
            have hi2 : ¬(i.val - kannanDim d * kannanDim d * 256 * 15 < kannanMatBitLen d) := by
              dsimp only [i, kannanMatBitLen]; omega
            have hi3 : ¬(i.val - kannanDim d * kannanDim d * 256 * 15 - kannanMatBitLen d <
                kannanVecBitLen d) := by
              dsimp only [i, kannanMatBitLen]; omega
            simp only [s2, zero_tail, zero_aux, inPlaceTotalWires, getLsbD_glue_rk, hpk_lt, hnv,
              hnm1, hnm2, hi1, hi2, hi3, ↓reduceIte, BitVec.getLsbD_zero, ite_self]
          · -- `ttAnc` wires: outside `Set.range (runtimeInPlaceEmbed d)`
            have hout : ∀ i : Fin (inPlaceTotalWires (kannanDim d) 256 15), runtimeInPlaceEmbed d i ≠ ⟨p, hp⟩ := by
              intro i h; have hv := congrArg Fin.val h; have hi := i.isLt
              dsimp only [inPlaceTotalWires] at hi
              unfold runtimeInPlaceEmbed at hv; dsimp only at hv
              split_ifs at hv <;> (dsimp only at hv; omega)
            rw [hpres ⟨p, hp⟩ hout]
            have hnv : ¬(p - mlkemPubKeyBitLen d < kannanVecBitLen d) := by omega
            have hnm1 : ¬(p - mlkemPubKeyBitLen d - kannanVecBitLen d <
                kannanDim d * kannanDim d * 256 * 15) := by omega
            have hnm2 : ¬(p - mlkemPubKeyBitLen d - kannanVecBitLen d -
                kannanDim d * kannanDim d * 256 * 15 < kannanMatBitLen d) := by omega
            simp only [s1, s2, zero_tail, getLsbD_glue_rk, hpk_lt, hnv, hnm1, hnm2, ↓reduceIte,
              BitVec.getLsbD_zero, ite_self]
  -- Step 3: uncompute `(M, M_inv)` back to `0` by `evalBoolSLP_reverse_self`!
  have hstep3 : evalBoolSLP (expandKannanMatsSLP d).reverse s2 = s3 := by
    have hexp_mv : evalBoolSLP (expandKannanMatsSLP d) s3 = s2 :=
      evalBoolSLP_expandKannanMatsSLP d pkBits mv
    rw [← hexp_mv, evalBoolSLP_reverse_self]
  rw [hstep1, hstep2, hstep3]

/-- **Exact Basis-Ket Action of `runtimeKannanPushforwardPlaced d`** (key-uniform!):
Maps `|pkBits, v, 0⟩ ↦ |pkBits, B_K(pkBits) · v mod 2^15, 0⟩` with zero entanglement and zero error. -/
theorem circuitOperator_runtimeKannanPushforwardPlaced_basis (d : ℕ)
    (pkBits : BitVec (mlkemPubKeyBitLen d)) (v : BitVec (kannanVecBitLen d)) :
    let M := encodeMat (kannanDim d) 256 15
      (kannanMatMod2pK d 256 15 3329 (pkBitsToA d pkBits) (pkBitsToT d pkBits))
    circuitOperator (runtimeKannanPushforwardPlaced d) *ᵥ
      basisKet (glue pkBits (glue v 0#(runtimeKannanAncWires d))) =
    basisKet (glue pkBits (glue (matVecBitVec (kannanDim d) 256 15 M v) 0#(runtimeKannanAncWires d))) := by
  intro M
  unfold runtimeKannanPushforwardPlaced
  rw [circuitOperator_boolSLPToPlaced]
  have h1 : unitaryOfGates (compileBoolSLP (runtimeKannanPushforwardSLP d)) *ᵥ
      basisKet (glue pkBits (glue v 0#(runtimeKannanAncWires d))) =
      basisKet (evalBoolSLP (runtimeKannanPushforwardSLP d)
        (glue pkBits (glue v 0#(runtimeKannanAncWires d)))) :=
    funext fun y => unitaryOfGates_compileBoolSLP_basis _ _ y
  rw [h1, evalBoolSLP_runtimeKannanPushforwardSLP d pkBits v]

/-- **Key-Uniform Superposition Pushforward Theorem for `runtimeKannanPushforwardPlaced d`**:
For EVERY runtime `pkBits : BitVec (mlkemPubKeyBitLen d)` and ANY coordinate superposition `ψ_coord`,
the SINGLE key-uniform circuit `runtimeKannanPushforwardPlaced d` maps
`∑ v, ψ_coord v • |pkBits, v, 0⟩` to `∑ v, ψ_coord v • |pkBits, B_K(pkBits) · v mod 2^15, 0⟩`
with zero matrix leftovers, zero ancilla entanglement, and zero error! -/
theorem circuitOperator_runtimeKannanPushforwardPlaced_superposition (d : ℕ)
    (pkBits : BitVec (mlkemPubKeyBitLen d))
    (ψ_coord : BitVec (kannanVecBitLen d) → ℂ) :
    let M := encodeMat (kannanDim d) 256 15
      (kannanMatMod2pK d 256 15 3329 (pkBitsToA d pkBits) (pkBitsToT d pkBits))
    let ψ_in : BitVec (runtimeKannanTotalWires d) → ℂ :=
      ∑ v : BitVec (kannanVecBitLen d), ψ_coord v •
        basisKet (glue pkBits (glue v 0#(runtimeKannanAncWires d)))
    let ψ_out : BitVec (runtimeKannanTotalWires d) → ℂ :=
      ∑ v : BitVec (kannanVecBitLen d), ψ_coord v •
        basisKet (glue pkBits (glue (matVecBitVec (kannanDim d) 256 15 M v) 0#(runtimeKannanAncWires d)))
    circuitOperator (runtimeKannanPushforwardPlaced d) *ᵥ ψ_in = ψ_out := by
  intro M ψ_in ψ_out
  change circuitOperator (runtimeKannanPushforwardPlaced d) *ᵥ
      (∑ v : BitVec (kannanVecBitLen d), ψ_coord v •
        (basisKet (glue pkBits (glue v 0#(runtimeKannanAncWires d))) :
          BitVec (runtimeKannanTotalWires d) → ℂ)) =
      ∑ v : BitVec (kannanVecBitLen d), ψ_coord v •
        (basisKet (glue pkBits (glue (matVecBitVec (kannanDim d) 256 15 M v) 0#(runtimeKannanAncWires d))) :
          BitVec (runtimeKannanTotalWires d) → ℂ)
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mulVec_smul, circuitOperator_runtimeKannanPushforwardPlaced_basis d pkBits v]

/-- **Key-Uniform ML-KEM `(A, t)` Superposition Pushforward Theorem**:
For EVERY ML-KEM public key `(A, t)` whose coefficients satisfy `.val < 2^12` (covering all mod-3329
public keys), with `pkBits := encodePubKeyBits d A t` loaded into `[0 .. mlkemPubKeyBitLen d)`,
`runtimeKannanPushforwardPlaced d` maps `|pkBits, ψ_coord, 0⟩` to
`|pkBits, B_K(A, t) · ψ_coord mod 2^15, 0⟩` with ZERO entanglement and ZERO error! -/
theorem circuitOperator_runtimeKannanPushforwardPlaced_of_At (d : ℕ)
    (A : Matrix (Fin d) (Fin d) (Negacyclic (ZMod (2 ^ 15)) 256))
    (t : Fin d → Negacyclic (ZMod (2 ^ 15)) 256)
    (hA : ∀ i j r, (Negacyclic.coefficients (A i j) r).val < 2 ^ 12)
    (ht : ∀ i r, (Negacyclic.coefficients (t i) r).val < 2 ^ 12)
    (ψ_coord : BitVec (kannanVecBitLen d) → ℂ) :
    let pkBits := encodePubKeyBits d A t
    let M := encodeMat (kannanDim d) 256 15 (kannanMatMod2pK d 256 15 3329 A t)
    let ψ_in : BitVec (runtimeKannanTotalWires d) → ℂ :=
      ∑ v : BitVec (kannanVecBitLen d), ψ_coord v •
        basisKet (glue pkBits (glue v 0#(runtimeKannanAncWires d)))
    let ψ_out : BitVec (runtimeKannanTotalWires d) → ℂ :=
      ∑ v : BitVec (kannanVecBitLen d), ψ_coord v •
        basisKet (glue pkBits (glue (matVecBitVec (kannanDim d) 256 15 M v) 0#(runtimeKannanAncWires d)))
    circuitOperator (runtimeKannanPushforwardPlaced d) *ᵥ ψ_in = ψ_out := by
  intro pkBits M ψ_in ψ_out
  have h := circuitOperator_runtimeKannanPushforwardPlaced_superposition d pkBits ψ_coord
  rw [pkBitsToA_encodePubKeyBits d A t hA, pkBitsToT_encodePubKeyBits d A t ht] at h
  exact h

/-- **Exact Unitarity of `runtimeKannanPushforwardPlaced d`**:
`Uᴴ * U = 1`, hence exact L2 state-preparation error preservation via `ketNorm_unitary_mulVec_sub`. -/
theorem circuitOperator_runtimeKannanPushforwardPlaced_unitary (d : ℕ) :
    (circuitOperator (runtimeKannanPushforwardPlaced d))ᴴ *
      circuitOperator (runtimeKannanPushforwardPlaced d) = 1 :=
  circuitOperator_boolSLPToPlaced_unitary (runtimeKannanPushforwardSLP d)

end QL.MLKEMn256

end
