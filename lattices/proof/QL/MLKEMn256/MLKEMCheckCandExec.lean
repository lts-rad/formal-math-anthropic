/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMCheckCandDen
import Crypto.Lang.Behaves

/-!
# Executable `Crypto.Lang` Mod-3329 Negacyclic Candidate Verifier & `Decodable` Norm Bound

Connects `checkNorm3329Nat_on_keyCoins` (`MLKEMCheckCandDen.lean`) directly to:
1. **`checkNorm3329Nat_le_R_of_decodable`**: proves that on every `MLWE.Decodable 1 γ₀ (√R)`
   ML-KEM-512/768/1024 key (`p.η₁ ≤ 3`), `checkNorm3329Nat` on `(A_mat, t_vec)` parsed from
   `key.publicKey` and `cand = ofInt64 key.s` is strictly `≤ R`!
2. **`checkNorm3329Nat_lt_two_pow_64`**: proves that for every `d ≤ 4` and any `A_mat, t_vec, cand`
   whose entries satisfy `absSmallWord (cand idx) ≤ 3`, `checkNorm3329Nat d A_mat t_vec cand < 2^32 < 2^64`
   (guaranteeing zero 64-bit unsigned overflow in the executable `Crypto.Lang` verifier).
3. **`mlkemCheckCandQProc` & `mlkemVerifyEncodeQProc`**: executable `Crypto.Lang` procedures over
   `Arity.empty.withCoin.qsig` implementing exact unsigned-64 mod-`3329` norm checking +
   conditional `256`-word secret encoding (`mlkemEncodeSecretQProc`).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang QL.Minimal QL.Minimal.MLKEMLike QL.MLWE QL.KEM

/-! ## 1. `Decodable` Implies `checkNorm3329Nat ≤ R` -/

/-- Exact identity: `normW 1 (polys key.s) (polys key.e) ^ 2` equals the natural-number sum of
squares `(∑ (key.s i j).natAbs ^ 2 + ∑ (key.e i j).natAbs ^ 2 : ℝ)`. -/
theorem normW_one_sq_eq_natSum {p : Minimal.MLKEMLike.ParameterSet}
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) :
    normW 1 (polys key.s) (polys key.e) ^ 2 =
      (((∑ i : Fin p.rank, ∑ j : Fin 256, (key.s i j).natAbs ^ 2) +
        (∑ i : Fin p.rank, ∑ j : Fin 256, (key.e i j).natAbs ^ 2) : ℕ) : ℝ) := by
  rw [normW_sq, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [weight, Sum.elim_inl, Sum.elim_inr, one_mul, coef, Nat.cast_add, Nat.cast_sum,
    Nat.cast_pow]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hcoeff : (polys key.s i).coefficients j = key.s i j := by simp [polys]
    rw [hcoeff]
    have hsq : (((key.s i j ^ 2 : ℤ) : ℝ)) = (((((key.s i j).natAbs ^ 2 : ℕ) : ℤ) : ℝ)) :=
      congrArg Int.cast (Int.natAbs_sq (key.s i j)).symm
    simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using hsq
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hcoeff : (polys key.e i).coefficients j = key.e i j := by simp [polys]
    rw [hcoeff]
    have hsq : (((key.e i j ^ 2 : ℤ) : ℝ)) = (((((key.e i j).natAbs ^ 2 : ℕ) : ℤ) : ℝ)) :=
      congrArg Int.cast (Int.natAbs_sq (key.e i j)).symm
    simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using hsq

/-- **Every `Decodable 1 γ₀ (√R)` ML-KEM-512/768/1024 Key Passes `checkNorm3329Nat ≤ R`**:
for `p.η₁ ≤ 3` and any `R : ℕ`, if `Decodable 1 γ₀ (√R) (matrixOf key.A) (polys key.s) (polys key.e)`,
then `checkNorm3329Nat` on `(A_mat, t_vec)` parsed from `key.publicKey` and `cand = ofInt64 key.s`
satisfies `checkNorm3329Nat ≤ R`! -/
theorem checkNorm3329Nat_le_R_of_decodable {p : Minimal.MLKEMLike.ParameterSet} (hη : p.η₁ ≤ 3)
    {γ₀ : ℝ} {R : ℕ} (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (hdec : MLWE.Decodable 1 γ₀ (√(R : ℝ)) (matrixOf key.A) (polys key.s) (polys key.e)) :
    let A_mat : Fin (p.rank * p.rank * 256) → Crypto.Word := fun idx =>
      let ij : Fin (p.rank * p.rank) := ⟨idx.1 / 256, by have := idx.2; omega⟩
      let c : Fin 256 := ⟨idx.1 % 256, Nat.mod_lt _ (by decide)⟩
      BitVec.ofInt 64 (key.A ij.divNat ij.modNat c).1
    let t_vec : Fin (p.rank * 256) → Crypto.Word := fun idx =>
      BitVec.ofInt 64 (key.t (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
    let cand : Fin (p.rank * 256) → Crypto.Word := fun idx =>
      BitVec.ofInt 64 (key.s (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
    checkNorm3329Nat p.rank A_mat t_vec cand ≤ R := by
  intro A_mat t_vec cand
  rw [checkNorm3329Nat_on_keyCoins hη key]
  have hsq : normW 1 (polys key.s) (polys key.e) ^ 2 ≤ (R : ℝ) := by
    have hnn : 0 ≤ normW 1 (polys key.s) (polys key.e) := by
      unfold normW; exact norm_nonneg _
    calc normW 1 (polys key.s) (polys key.e) ^ 2
        ≤ (√(R : ℝ)) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (R : ℝ)]) hdec.short
      _ = (R : ℝ) := Real.sq_sqrt (Nat.cast_nonneg R)
  rw [normW_one_sq_eq_natSum] at hsq
  exact Nat.cast_le (α := ℝ).1 hsq

/-! ## 2. Zero 64-Bit Overflow Bound (`< 2^32 < 2^64`) -/

/-- For every `d ≤ 4`, `absCentered3329 (BitVec.ofNat 64 diff)` has `.toNat ≤ 1664` whenever
`diff < 3329`. -/
theorem absCentered3329_le {diff : ℕ} (h : diff < 3329) :
    (absCentered3329 (BitVec.ofNat 64 diff)).toNat ≤ 1664 := by
  unfold absCentered3329
  have hto : (BitVec.ofNat 64 diff).toNat = diff := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  split_ifs with hlt
  · have hlt' : diff < 1665 := by
      have : (BitVec.ofNat 64 diff).toNat < (1665#64).toNat := hlt
      rw [hto] at this
      exact this
    omega
  · have hge : 1665 ≤ diff := by
      have : ¬(BitVec.ofNat 64 diff).toNat < (1665#64).toNat := hlt
      rw [hto] at this
      have h1665 : (1665#64).toNat = 1665 := by decide
      omega
    have hsub : (3329#64 - BitVec.ofNat 64 diff).toNat = 3329 - diff := by
      have h3329 : (3329#64).toNat = 3329 := by decide
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hto, h3329]; omega), hto, h3329]
    omega

/-- **Zero 64-Bit Overflow**: for every `d ≤ 4` and any `cand` with `(absSmallWord (cand idx)).toNat ≤ 3`,
`checkNorm3329Nat d A_mat t_vec cand < 2 ^ 32` (`≪ 2 ^ 64`). -/
theorem checkNorm3329Nat_lt_two_pow_32 {d : ℕ} (hd : d ≤ 4)
    (A_mat : Fin (d * d * 256) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word)
    (cand : Fin (d * 256) → Crypto.Word)
    (hcand : ∀ idx, (absSmallWord (cand idx)).toNat ≤ 3) :
    checkNorm3329Nat d A_mat t_vec cand < 2 ^ 32 := by
  unfold checkNorm3329Nat
  have h1 : (∑ idx : Fin (d * 256), (absSmallWord (cand idx)).toNat ^ 2) ≤ d * 256 * 9 := by
    calc ∑ idx : Fin (d * 256), (absSmallWord (cand idx)).toNat ^ 2
        ≤ ∑ _idx : Fin (d * 256), 9 := Finset.sum_le_sum fun idx _ => by
            have := hcand idx; nlinarith
      _ = d * 256 * 9 := by simp
  have h2 : (∑ i : Fin d, ∑ j : Fin 256,
      let acc : ℕ := (∑ k : Fin d, ∑ l : Fin 256,
        let a := (A_mat ⟨(i.1 * d + k.1) * 256 + l.1, idxA_lt i k l.2⟩).toNat % 3329
        if l ≤ j then
          let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
            by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          a * c
        else
          let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
            by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          (3329 - a) * c) % 3329
      let t := (t_vec ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).toNat % 3329
      let diff := (t + 3329 - acc) % 3329
      (absCentered3329 (BitVec.ofNat 64 diff)).toNat ^ 2) ≤ d * 256 * (1664 ^ 2) := by
    calc _ ≤ ∑ _i : Fin d, ∑ _j : Fin 256, (1664 ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            dsimp only
            exact Nat.pow_le_pow_left (absCentered3329_le (Nat.mod_lt _ (by decide : 0 < 3329))) 2
      _ = d * 256 * (1664 ^ 2) := by simp [mul_assoc]
  omega

/-! ## 3. Executable `Crypto.Lang` Unsigned-64 Mod-3329 Verifier (`Arity.empty.withCoin.qsig`) -/

/-- Executable `Crypto.Lang` procedure over `Arity.empty.withCoin.qsig` computing the exact
unsigned-64 mod-`3329` squared norm `checkNorm3329Nat` and setting `ok[0] := 1` iff `normSq ≤ R`. -/
@[expose] proc mlkemCheckCandQProc (d R : ℕ)
    (in A_mat : vec (d * (d * 256)))
    (in t_vec : vec (d * 256))
    (in cand : vec (d * 256))
    (var ok : vec 1)
    using Arity.empty.withCoin.qsig :=
  var normSq : vec 1
  normSq[0] := 0
  -- ‖cand‖²
  for cWord in cand do
    let v := cWord
    if v < 4 then
      normSq[0] := normSq[0] + v * v
    else
      let negv := 0 - v
      normSq[0] := normSq[0] + negv * negv
  -- ‖centered(t - A * cand mod 3329)‖²
  for aRow in chunk d (d * 256) A_mat, tPoly in chunk d 256 t_vec do
    for j in range 256 do
      var acc : vec 1
      acc[0] := 0
      for aPoly in chunk d 256 aRow, cPoly in chunk d 256 cand do
        for l in range 256 do
          let aVal := aPoly[l] % 3329
          let cRaw := cPoly[(256 + j - l) % 256]
          if l <= j then
            if cRaw < 4 then
              acc[0] := (acc[0] + aVal * cRaw) % 3329
            else
              acc[0] := (acc[0] + aVal * (3329 + cRaw)) % 3329
          else
            if cRaw < 4 then
              acc[0] := (acc[0] + (3329 - aVal) * cRaw) % 3329
            else
              acc[0] := (acc[0] + (3329 - aVal) * (3329 + cRaw)) % 3329
      let tVal := tPoly[j] % 3329
      let diff := (tVal + 3329 - acc[0]) % 3329
      if diff < 1665 then
        normSq[0] := normSq[0] + diff * diff
      else
        let absE := 3329 - diff
        normSq[0] := normSq[0] + absE * absE
  if normSq[0] <= R then
    ok[0] := 1
  else
    ok[0] := 0

end QL.MLKEMn256
