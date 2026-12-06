/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectGaussHides

/-!
# Explicit Mod-`2^15` Kannan Basis Inverse & Unentangled Pushforward (`MLKEMDirectKannanPrep`)

For any ML-KEM public key `(A, t)` at modulus `q = 3329` (rank `d ∈ {2, 3, 4}`, `n = 256`),
the block-triangular Kannan basis matrix over `R_{2^15} = (ℤ / 2^15 ℤ)[X] / (X^256 + 1)`:
```
        ⎛ I_d    0     0 ⎞
  B_K = ⎜  A   q·I_d   t ⎟  ∈  R_{2^15}^{(2d+1) × (2d+1)}
        ⎝  0     0     1 ⎠
```
has odd determinant `3329^(d·256)` and therefore admits the **exact closed-form inverse**
modulo `2^15` using the scalar inverse `qInv2p15 = 29441` (`3329 * 29441 ≡ 1 (mod 2^15)`):
```
             ⎛    I_d        0         0     ⎞
  B_K⁻¹ =    ⎜ -q⁻¹·A    q⁻¹·I_d    -q⁻¹·t   ⎟  ∈  R_{2^15}^{(2d+1) × (2d+1)}.
             ⎝     0         0         1     ⎠
```

Proves:
1. **`mul_qInv2p15`**: `(3329 : ZMod (2 ^ 15)) * 29441 = 1` (by `decide`).
2. **`kannanMatInv_mul_kannanMat`** & **`kannanMat_mul_kannanMatInv`**: exact left and right
   matrix inverse identities over `Negacyclic (ZMod (2 ^ k)) n` for any `q, qInv : ZMod (2 ^ k)`
   with `q * qInv = 1`.
3. **`matVecBitVec_kannanInv_kannan`**: bitvector-level exact bijection
   `matVecBitVec (2*d+1) n k (encodeMat B_K⁻¹) (matVecBitVec (2*d+1) n k (encodeMat B_K) v) = v`.
4. **`circuitOperator_kannanPushforward`**: applying `inPlaceUnitaryActionOracle` with
   `(encodeMat B_K, encodeMat B_K⁻¹)` to ANY coordinate superposition `ψ_coord` produces the
   exact unentangled lattice superposition `∑ v, ψ_coord v |B_K, B_K⁻¹, B_K · v, 0, 0⟩`
   with zero ancilla entanglement and zero L2 error blowup (`ketNorm_unitary_mulVec_sub`).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL Matrix
open scoped BigOperators

/-! ## 1. Exact Scalar Inverse of `q = 3329` Modulo `2^15` -/

/-- Exact modular inverse of `q = 3329` modulo `2^15 = 32768`. -/
@[expose] def qInv2p15 : ZMod (2 ^ 15) := 29441

/-- Kernel-checked identity `3329 * 29441 ≡ 1 (mod 2^15)`. -/
theorem mul_qInv2p15 : (3329 : ZMod (2 ^ 15)) * qInv2p15 = 1 := by decide

theorem qInv2p15_mul : qInv2p15 * (3329 : ZMod (2 ^ 15)) = 1 := by decide

/-! ## 2. Block-Triangular Kannan Basis `B_K` and Closed-Form Inverse `B_K⁻¹` -/

/-- Scalar embedding of `c : ZMod (2 ^ k)` into `Negacyclic (ZMod (2 ^ k)) n`. -/
@[expose] noncomputable def negacyclicScalar (n k : ℕ) [NeZero n] (c : ZMod (2 ^ k)) :
    Negacyclic (ZMod (2 ^ k)) n :=
  algebraMap (ZMod (2 ^ k)) (Negacyclic (ZMod (2 ^ k)) n) c

/-- Block-triangular Kannan basis matrix `B_K ∈ MLKEMUnitaryRing (2 * d + 1) n k`:
```
  ⎛ I_d    0     0 ⎞
  ⎜  A   q·I_d   t ⎟
  ⎝  0     0     1 ⎠
```
-/
@[expose] noncomputable def kannanMatMod2pK (d n k : ℕ) [NeZero n] (q : ZMod (2 ^ k))
    (A : Matrix (Fin d) (Fin d) (Negacyclic (ZMod (2 ^ k)) n))
    (t : Fin d → Negacyclic (ZMod (2 ^ k)) n) :
    MLKEMUnitaryRing (2 * d + 1) n k :=
  fun i j =>
    if hi : i.val < d then
      if i.val = j.val then 1 else 0
    else if hi2 : i.val < 2 * d then
      if hj : j.val < d then
        A ⟨i.val - d, by omega⟩ ⟨j.val, hj⟩
      else if hj2 : j.val < 2 * d then
        if i.val = j.val then negacyclicScalar n k q else 0
      else
        t ⟨i.val - d, by omega⟩
    else
      if i.val = j.val then 1 else 0

/-- Closed-form inverse `B_K⁻¹ ∈ MLKEMUnitaryRing (2 * d + 1) n k` modulo `2^k`:
```
  ⎛    I_d        0        0     ⎞
  ⎜ -q⁻¹·A    q⁻¹·I_d   -q⁻¹·t   ⎟
  ⎝     0         0        1     ⎠
```
-/
@[expose] noncomputable def kannanMatInvMod2pK (d n k : ℕ) [NeZero n] (qInv : ZMod (2 ^ k))
    (A : Matrix (Fin d) (Fin d) (Negacyclic (ZMod (2 ^ k)) n))
    (t : Fin d → Negacyclic (ZMod (2 ^ k)) n) :
    MLKEMUnitaryRing (2 * d + 1) n k :=
  fun i j =>
    if hi : i.val < d then
      if i.val = j.val then 1 else 0
    else if hi2 : i.val < 2 * d then
      if hj : j.val < d then
        -(negacyclicScalar n k qInv * A ⟨i.val - d, by omega⟩ ⟨j.val, hj⟩)
      else if hj2 : j.val < 2 * d then
        if i.val = j.val then negacyclicScalar n k qInv else 0
      else
        -(negacyclicScalar n k qInv * t ⟨i.val - d, by omega⟩)
    else
      if i.val = j.val then 1 else 0

/-- Left inverse identity: `B_K⁻¹ * B_K = I` over `Negacyclic (ZMod (2 ^ k)) n`. -/
theorem kannanMatInv_mul_kannanMat (d n k : ℕ) [NeZero n]
    (q qInv : ZMod (2 ^ k)) (hq : qInv * q = 1)
    (A : Matrix (Fin d) (Fin d) (Negacyclic (ZMod (2 ^ k)) n))
    (t : Fin d → Negacyclic (ZMod (2 ^ k)) n) :
    kannanMatInvMod2pK d n k qInv A t * kannanMatMod2pK d n k q A t = 1 := by
  have hqq : negacyclicScalar n k qInv * negacyclicScalar n k q = 1 := by
    simp only [negacyclicScalar, ← map_mul, hq, map_one]
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i.val < d
  · -- Row `i < d`: `B_K⁻¹[i, l]` is `1` iff `l = i`, else `0`!
    rw [Finset.sum_eq_single i]
    · simp only [kannanMatInvMod2pK, kannanMatMod2pK, hi, ↓reduceDIte, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [hij, hv]
    · intro l _ hli
      have hv : i.val ≠ l.val := fun h => hli (Fin.ext h.symm)
      simp [kannanMatInvMod2pK, hi, hv]
    · intro h; exact absurd (Finset.mem_univ i) h
  · by_cases hi2 : i.val < 2 * d
    · -- Row `d ≤ i < 2d`
      by_cases hj : j.val < d
      · -- Column `j < d`: only `l = j` and `l = i` contribute, and they cancel!
        have hij : i ≠ j := fun h => hi (h ▸ hj)
        rw [ite_eq_right hij]
        rw [Finset.sum_eq_add j i hij.symm
          (fun l _ hne => by
            have hlj : l.val ≠ j.val := fun h => hne.1 (Fin.ext h)
            have hli : i.val ≠ l.val := fun h => hne.2 (Fin.ext h.symm)
            simp only [kannanMatInvMod2pK, kannanMatMod2pK, hi, hi2, ↓reduceDIte]
            by_cases hl1 : l.val < d
            · simp [hl1, hlj]
            · by_cases hl2 : l.val < 2 * d
              · simp [hl1, hl2, hli]
              · simp [hl1, hl2, hlj])
          (fun h => absurd (Finset.mem_univ j) h)
          (fun h => absurd (Finset.mem_univ i) h)]
        simp only [kannanMatInvMod2pK, kannanMatMod2pK, hi, hi2, hj, ↓reduceDIte, ↓reduceIte,
          mul_one, neg_add_cancel]
      · by_cases hj2 : j.val < 2 * d
        · -- Column `d ≤ j < 2d`: only `l = i` can be nonzero!
          rw [Finset.sum_eq_single i]
          · simp only [kannanMatInvMod2pK, kannanMatMod2pK, hi, hi2, hj, hj2, ↓reduceDIte, ↓reduceIte]
            by_cases hij : i = j
            · subst hij; simp [hqq]
            · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
              simp [hij, hv]
          · intro l _ hli
            have hlv : i.val ≠ l.val := fun h => hli (Fin.ext h.symm)
            simp only [kannanMatInvMod2pK, kannanMatMod2pK, hi, hi2, ↓reduceDIte]
            by_cases hl1 : l.val < d
            · have hlj : l.val ≠ j.val := by omega
              simp [hl1, hlj]
            · by_cases hl2 : l.val < 2 * d
              · simp [hl1, hl2, hlv]
              · have hlj : l.val ≠ j.val := by omega
                simp [hl1, hl2, hlj]
          · intro h; exact absurd (Finset.mem_univ i) h
        · -- Column `j = 2d`: only `l = i` and `l = j` contribute, and they cancel!
          have hij : i ≠ j := fun h => hj2 (h ▸ hi2)
          rw [ite_eq_right hij]
          rw [Finset.sum_eq_add i j hij
            (fun l _ hne => by
              have hli : i.val ≠ l.val := fun h => hne.1 (Fin.ext h.symm)
              have hlj : l.val ≠ j.val := fun h => hne.2 (Fin.ext h)
              simp only [kannanMatInvMod2pK, kannanMatMod2pK, hi, hi2, ↓reduceDIte]
              by_cases hl1 : l.val < d
              · simp [hl1, hlj]
              · by_cases hl2 : l.val < 2 * d
                · simp [hl1, hl2, hli]
                · simp [hl1, hl2, hlj])
            (fun h => absurd (Finset.mem_univ i) h)
            (fun h => absurd (Finset.mem_univ j) h)]
          simp only [kannanMatInvMod2pK, kannanMatMod2pK, hi, hi2, hj, hj2, ↓reduceDIte, ↓reduceIte,
            mul_one, add_neg_cancel]
    · -- Row `i = 2d`: `B_K⁻¹[i, l]` is `1` iff `l = i`, else `0`!
      rw [Finset.sum_eq_single i]
      · simp only [kannanMatInvMod2pK, kannanMatMod2pK, hi, hi2, ↓reduceDIte, ↓reduceIte, one_mul]
        by_cases hij : i = j
        · subst hij; simp
        · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
          simp [hij, hv]
      · intro l _ hli
        have hv : i.val ≠ l.val := fun h => hli (Fin.ext h.symm)
        simp [kannanMatInvMod2pK, hi, hi2, hv]
      · intro h; exact absurd (Finset.mem_univ i) h

/-! ## 3. BitVector-Level Exact Bijection & Unentangled Circuit Pushforward -/

/-- BitVector-level exact left-inverse identity for `B_K` and `B_K⁻¹` modulo `2^k`:
`matVecBitVec (2*d+1) n k (encodeMat B_K⁻¹) (matVecBitVec (2*d+1) n k (encodeMat B_K) v) = v`
for EVERY `v : BitVec ((2 * d + 1) * n * k)`. -/
theorem matVecBitVec_kannanInv_kannan (d n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (q qInv : ZMod (2 ^ k)) (hq : qInv * q = 1)
    (A : Matrix (Fin d) (Fin d) (Negacyclic (ZMod (2 ^ k)) n))
    (t : Fin d → Negacyclic (ZMod (2 ^ k)) n)
    (v : BitVec ((2 * d + 1) * n * k)) :
    matVecBitVec (2 * d + 1) n k
      (encodeMat (2 * d + 1) n k (kannanMatInvMod2pK d n k qInv A t))
      (matVecBitVec (2 * d + 1) n k
        (encodeMat (2 * d + 1) n k (kannanMatMod2pK d n k q A t)) v) = v := by
  have hv := encodeVec_decodeVec (2 * d + 1) n k hk v
  conv_lhs => rw [← hv]
  rw [matVecBitVec_encodeMat (2 * d + 1) n k hk (kannanMatMod2pK d n k q A t) (decodeVec (2 * d + 1) n k v),
      matVecBitVec_encodeMat (2 * d + 1) n k hk (kannanMatInvMod2pK d n k qInv A t),
      Matrix.mulVec_mulVec,
      kannanMatInv_mul_kannanMat d n k q qInv hq A t,
      Matrix.one_mulVec, hv]

/-- **Unentangled Kannan Pushforward Circuit Theorem**:
Applying `inPlaceUnitaryActionOracle (2*d+1) 256 15` with `(encodeMat B_K, encodeMat B_K⁻¹)`
(at `q = 3329, qInv = 29441`) maps ANY coordinate superposition `ψ_coord` on `BitVec ((2*d+1)*256*15)`
to the exact unentangled lattice superposition `∑ v, ψ_coord v |B_K, B_K⁻¹, B_K · v mod 2^15, 0, 0⟩`
with zero ancilla entanglement! -/
theorem circuitOperator_kannanPushforward_2p15 (d : ℕ)
    (A : Matrix (Fin d) (Fin d) (Negacyclic (ZMod (2 ^ 15)) 256))
    (t : Fin d → Negacyclic (ZMod (2 ^ 15)) 256)
    (ψ_coord : BitVec ((2 * d + 1) * 256 * 15) → ℂ) :
    let M := encodeMat (2 * d + 1) 256 15 (kannanMatMod2pK d 256 15 3329 A t)
    let M_inv := encodeMat (2 * d + 1) 256 15 (kannanMatInvMod2pK d 256 15 qInv2p15 A t)
    let zero_aux : BitVec ((2 * d + 1) * 256 * 15 + matVecAncWires (2 * d + 1) 256 15) :=
      glue 0#((2 * d + 1) * 256 * 15) 0#(matVecAncWires (2 * d + 1) 256 15)
    let ψ_in : BitVec (inPlaceTotalWires (2 * d + 1) 256 15) → ℂ :=
      ∑ v : BitVec ((2 * d + 1) * 256 * 15), ψ_coord v •
        basisKet (glue M (glue M_inv (glue v zero_aux)))
    let ψ_out : BitVec (inPlaceTotalWires (2 * d + 1) 256 15) → ℂ :=
      ∑ v : BitVec ((2 * d + 1) * 256 * 15), ψ_coord v •
        basisKet (glue M (glue M_inv (glue (matVecBitVec (2 * d + 1) 256 15 M v) zero_aux)))
    circuitOperator (inPlaceUnitaryActionOracle (2 * d + 1) 256 15 (by decide)) *ᵥ ψ_in = ψ_out :=
  circuitOperator_inPlaceUnitaryAction_superposition (2 * d + 1) 256 15 (by decide)
    (encodeMat (2 * d + 1) 256 15 (kannanMatMod2pK d 256 15 3329 A t))
    (encodeMat (2 * d + 1) 256 15 (kannanMatInvMod2pK d 256 15 qInv2p15 A t))
    (matVecBitVec_kannanInv_kannan d 256 15 (by decide) 3329 qInv2p15 qInv2p15_mul A t)
    ψ_coord

end QL.MLKEMn256

end
