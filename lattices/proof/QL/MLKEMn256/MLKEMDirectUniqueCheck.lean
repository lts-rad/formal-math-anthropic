/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectGoodKeys
public import QL.MLKEMn256.MLKEMCheckCandDen
public import QL.MLKEMn256.MLKEMDirectStage34Bridge

/-!
# Unconditional `Decodable ∧ UniqueAt` → `checkNorm3329Nat` & Secret Uniqueness Bridge

Connects `MLKEMDirectGoodKeys.lean` (`MLWE.Decodable ∧ UniqueAtBall512` / `UniqueAt 2 2`) directly
to the word-level `checkNorm3329Nat` and `keySecretWords` interface used by Stage 3/4:

1. **`smallWordToInt`**: recovers the signed integer `x ∈ [-3, 3]` from any word `w` with
   `(absSmallWord w).toNat ≤ 3`, with `BitVec.ofInt 64 (smallWordToInt w) = w`.
2. **`checkNorm3329Nat_le_of_decodable`**: for ANY `key` satisfying
   `MLWE.Decodable 1 γ₀ (√R) (matrixOf key.A) (polys key.s) (polys key.e)` (`R : ℕ`, `p.η₁ ≤ 3`),
   `checkNorm3329Nat p.rank A_mat t_vec (keySecretWords key) ≤ R`!
3. **`checkResidualInt`**: exact centered mod-`3329` residual `e'(i, j) ∈ [-1664, 1664]` for any
   candidate `cand : Fin (d * 256) → Crypto.Word`.
4. **`eq_keySecretWords_of_uniqueAt`**: from `UniqueAt η₁ η₁ (matrixOf key.A) (polys key.s) (polys key.e)`
   (`η₁ ≤ 3`), any `cand` with `|s'| ≤ η₁` and `|e'| ≤ η₁` equals `keySecretWords key`!
5. **`eq_keySecretWords_of_uniqueAtBall512`**: from `UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e)`,
   any `cand` with `|s'| ≤ 3`, `|e'| ≤ 3`, and `checkNorm3329Nat 2 A_mat t_vec cand ≤ 1785`
   equals `keySecretWords key`!
-/

public section

namespace QL.MLKEMn256

open Crypto QL QL.Minimal QL.Minimal.MLKEMLike QL.MLWE QL.KEM Matrix
open scoped BigOperators

/-! ## 1. Signed Decoding of Small Words `|x| ≤ 3` & Centered Mod-3329 Residual -/

/-- Decode a signed 64-bit word `w` with `(absSmallWord w).toNat ≤ 3` to `ℤ` in `[-3, 3]`. -/
@[expose] def smallWordToInt (w : Crypto.Word) : ℤ :=
  if w < 4#64 then (w.toNat : ℤ) else -((0#64 - w).toNat : ℤ)

lemma smallWordToInt_bounds {w : Crypto.Word} (h : (absSmallWord w).toNat ≤ 3) :
    |smallWordToInt w| ≤ 3 ∧ BitVec.ofInt 64 (smallWordToInt w) = w := by
  unfold absSmallWord at h
  unfold smallWordToInt
  by_cases hlt : w < 4#64
  · simp only [hlt, ↓reduceIte] at h ⊢
    refine ⟨by rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt]
    have hnat : w.toNat < 2 ^ 64 := w.isLt
    rw [show ((2 ^ 64 : ℕ) : ℤ) = (2 : ℤ) ^ 64 by norm_num,
      Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · simp only [hlt, ↓reduceIte] at h ⊢
    refine ⟨by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    have hneg : (0#64 - w).toNat ≤ 3 := h
    have hw_lt : w.toNat < 2 ^ 64 := w.isLt
    have hsub : (0#64 - w).toNat = (2 ^ 64 - w.toNat) % 2 ^ 64 := by
      simp
    have hw_pos : 0 < w.toNat := by
      by_contra h0
      have hw0 : w.toNat = 0 := by omega
      apply hlt
      rw [BitVec.lt_def, hw0]; decide
    have hneg_eq : (0#64 - w).toNat = 2 ^ 64 - w.toNat := by
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_ofInt, show ((2 ^ 64 : ℕ) : ℤ) = (2 : ℤ) ^ 64 by norm_num]
    have hmod : (-((0#64 - w).toNat : ℤ)) % (2 : ℤ) ^ 64 = (w.toNat : ℤ) := by
      have h1 : (-((0#64 - w).toNat : ℤ)) + (2 : ℤ) ^ 64 = (w.toNat : ℤ) := by omega
      rw [← Int.add_emod_right (-((0#64 - w).toNat : ℤ)) ((2 : ℤ) ^ 64),
        h1, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod, Int.toNat_natCast]

lemma absSmallWord_eq_natAbs {w : Crypto.Word} (_h : (absSmallWord w).toNat ≤ 3) :
    (absSmallWord w).toNat = (smallWordToInt w).natAbs := by
  unfold absSmallWord smallWordToInt
  by_cases hlt : w < 4#64
  · simp [hlt]
  · simp only [hlt, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]

/-- Exact centered mod-`3329` residual `e'(i, j) ∈ [-1664, 1664]` for `cand` against `(A_mat, t_vec)`. -/
@[expose] def checkResidualInt (d : ℕ)
    (A_mat : Fin (d * d * 256) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word)
    (cand : Fin (d * 256) → Crypto.Word)
    (i : Fin d) (j : Fin 256) : ℤ :=
  let acc : ℕ := ∑ k : Fin d, ∑ l : Fin 256,
    let a := (A_mat ⟨(i.1 * d + k.1) * 256 + l.1, idxA_lt i k l.2⟩).toNat % 3329
    if l ≤ j then
      let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
        by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
      a * c
    else
      let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
        by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
      (3329 - a) * c
  let tMod := (t_vec ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).toNat % 3329
  let diff := (tMod + 3329 - acc % 3329) % 3329
  if diff ≤ 1664 then (diff : ℤ) else (diff : ℤ) - 3329

lemma absCentered3329_eq_natAbs_residual (d : ℕ)
    (A_mat : Fin (d * d * 256) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word)
    (cand : Fin (d * 256) → Crypto.Word)
    (i : Fin d) (j : Fin 256) :
    let acc : ℕ := ∑ k : Fin d, ∑ l : Fin 256,
      let a := (A_mat ⟨(i.1 * d + k.1) * 256 + l.1, idxA_lt i k l.2⟩).toNat % 3329
      if l ≤ j then
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
          by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        a * c
      else
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
          by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        (3329 - a) * c
    let tMod := (t_vec ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).toNat % 3329
    let diff := (tMod + 3329 - acc % 3329) % 3329
    (absCentered3329 (BitVec.ofNat 64 diff)).toNat =
      (checkResidualInt d A_mat t_vec cand i j).natAbs := by
  dsimp only [checkResidualInt, absCentered3329]
  set diff := ((t_vec ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).toNat % 3329 +
    3329 - (∑ k : Fin d, ∑ l : Fin 256,
      let a := (A_mat ⟨(i.1 * d + k.1) * 256 + l.1, idxA_lt i k l.2⟩).toNat % 3329
      if l ≤ j then
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
          by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        a * c
      else
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
          by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        (3329 - a) * c) % 3329) % 3329
  have hdiff_lt : diff < 3329 := Nat.mod_lt _ (by decide)
  have hdiff_lt64 : diff < 2 ^ 64 := lt_trans hdiff_lt (by decide)
  have hle_iff : (BitVec.ofNat 64 diff < 1665#64) ↔ diff ≤ 1664 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiff_lt64]
    change diff < 1665 ↔ diff ≤ 1664; omega
  by_cases hle : diff ≤ 1664
  · rw [ite_eq_left (hle_iff.mpr hle), ite_eq_left hle, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hdiff_lt64, Int.natAbs_natCast]
  · rw [ite_eq_right (fun h => hle (hle_iff.mp h)), ite_eq_right hle]
    have hsub : (3329#64 - BitVec.ofNat 64 diff).toNat = 3329 - diff := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiff_lt64]
      change (2 ^ 64 - diff + 3329) % 2 ^ 64 = 3329 - diff
      omega
    rw [hsub]
    omega

/-! ## 2. `MLWE.Decodable` → `checkNorm3329Nat ≤ R` -/

/-- Canonical `A_mat` and `t_vec` arrays for a `KeyCoins p 256 3329`. -/
@[expose] def keyAMat {p : Minimal.MLKEMLike.ParameterSet}
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) :
    Fin (p.rank * p.rank * 256) → Crypto.Word := fun idx =>
  let ij : Fin (p.rank * p.rank) := ⟨idx.1 / 256, by have := idx.2; omega⟩
  let c : Fin 256 := ⟨idx.1 % 256, Nat.mod_lt _ (by decide)⟩
  BitVec.ofInt 64 (key.A ij.divNat ij.modNat c).1

@[expose] def keyTVec {p : Minimal.MLKEMLike.ParameterSet}
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) :
    Fin (p.rank * 256) → Crypto.Word := fun idx =>
  BitVec.ofInt 64 (key.t (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)

/-- **Unconditional `MLWE.Decodable` → `checkNorm3329Nat ≤ R` Bridge**:
For ANY ML-KEM key (`p.η₁ ≤ 3`) satisfying `MLWE.Decodable 1 γ₀ (√R) (matrixOf key.A) (polys key.s) (polys key.e)`,
the true secret `keySecretWords key` satisfies `checkNorm3329Nat p.rank (keyAMat key) (keyTVec key) (keySecretWords key) ≤ R`! -/
theorem checkNorm3329Nat_le_of_decodable {p : Minimal.MLKEMLike.ParameterSet}
    (hη : p.η₁ ≤ 3) {γ₀ : ℝ} {R : ℕ}
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (hdec : MLWE.Decodable 1 γ₀ (√(R : ℝ)) (matrixOf key.A) (polys key.s) (polys key.e)) :
    checkNorm3329Nat p.rank (keyAMat key) (keyTVec key) (keySecretWords key) ≤ R := by
  have heq := checkNorm3329Nat_on_keyCoins hη key
  change checkNorm3329Nat p.rank (keyAMat key) (keyTVec key) (keySecretWords key) =
    (∑ i : Fin p.rank, ∑ j : Fin 256, (key.s i j).natAbs ^ 2) +
    (∑ i : Fin p.rank, ∑ j : Fin 256, (key.e i j).natAbs ^ 2) at heq
  rw [heq]
  have hshort : normW 1 (polys key.s) (polys key.e) ^ 2 ≤ (R : ℝ) := by
    have h1 := hdec.short
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg R)] at hsq
  have hnorm_eq : normW 1 (polys key.s) (polys key.e) ^ 2 =
      (((∑ i : Fin p.rank, ∑ j : Fin 256, (key.s i j).natAbs ^ 2) +
        (∑ i : Fin p.rank, ∑ j : Fin 256, (key.e i j).natAbs ^ 2) : ℕ) : ℝ) := by
    rw [normW_sq, Fintype.sum_prod_type, Fintype.sum_sum_type]
    push_cast
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [weight, one_mul, coef, Sum.elim_inl, polys, Negacyclic.coefficients_ofCoefficients]
      rw [← Int.cast_pow, ← Int.natAbs_sq]; norm_cast
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [weight, one_mul, coef, Sum.elim_inr, polys, Negacyclic.coefficients_ofCoefficients]
      rw [← Int.cast_pow, ← Int.natAbs_sq]; norm_cast
  rw [hnorm_eq] at hshort
  exact_mod_cast hshort

/-! ## 3. Unconditional `UniqueAt` / `UniqueAtBall512` → `cand = keySecretWords key` -/

private lemma isSolution_of_checkResidual {p : Minimal.MLKEMLike.ParameterSet}
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (cand : Fin (p.rank * 256) → Crypto.Word)
    (hsmall : ∀ idx, (absSmallWord (cand idx)).toNat ≤ 3) :
    let s' : Fin p.rank → Fin 256 → ℤ := fun i j => smallWordToInt (cand (finProdFinEquiv (i, j)))
    let e' : Fin p.rank → Fin 256 → ℤ := fun i j => checkResidualInt p.rank (keyAMat key) (keyTVec key) cand i j
    MLWE.IsSolution (matrixOf key.A) (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e))
      (polys s') (polys e') := by
  intro s' e'
  unfold MLWE.IsSolution MLWE.sample
  funext i
  apply Negacyclic.coefficients_injective
  funext j
  have hsol_key : ∀ i j,
      ((Minimal.negacyclicMulVec key.A key.s i j + key.e i j) % 3329 : ℤ) = key.t i j := fun i j => rfl
  -- Compare both sides in `ZMod 3329` via `ZMod.intCast_eq_intCast_iff`
  have h1 : ∀ (k : Fin p.rank) (l : Fin 256),
      ((let a := (keyAMat key ⟨(i.1 * p.rank + k.1) * 256 + l.1, idxA_lt i k l.2⟩).toNat % 3329
        if l ≤ j then
          let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
            by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          a * c
        else
          let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
            by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          (3329 - a) * c : ℕ) : ℤ) % 3329 =
      ((if l ≤ j then ((key.A i k l).1 : ℤ) * s' k (j - l)
        else -(((key.A i k l).1 : ℤ) * s' k (j - l))) % 3329) := by
    intro k l
    have hidx : (⟨k.1 * 256 + (j - l).1, by have := k.2; have := (j - l).2; nlinarith⟩ : Fin (p.rank * 256)) =
        finProdFinEquiv (k, j - l) := by
      apply Fin.ext; simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    have hb := smallWordToInt_bounds (hsmall (finProdFinEquiv (k, j - l)))
    have hs_lo : -3 ≤ s' k (j - l) := (abs_le.mp hb.1).1
    have hs_hi : s' k (j - l) ≤ 3 := (abs_le.mp hb.1).2
    have hcand : cand ⟨k.1 * 256 + (j - l).1, by have := k.2; have := (j - l).2; nlinarith⟩ =
        BitVec.ofInt 64 (s' k (j - l)) := by
      rw [hidx]; exact hb.2.symm
    have hA : (keyAMat key ⟨(i.1 * p.rank + k.1) * 256 + l.1, idxA_lt i k l.2⟩).toNat % 3329 =
        (key.A i k l).1 := by
      have hdiv : ((i.1 * p.rank + k.1) * 256 + l.1) / 256 = i.1 * p.rank + k.1 := by
        have := l.2; omega
      have hmod : ((i.1 * p.rank + k.1) * 256 + l.1) % 256 = l.1 := by
        have := l.2; omega
      have hij_div : (i.1 * p.rank + k.1) / p.rank = i.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := k.2; omega),
          Nat.div_eq_of_lt k.2, zero_add]
      have hij_mod : (i.1 * p.rank + k.1) % p.rank = k.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
      have hval : keyAMat key ⟨(i.1 * p.rank + k.1) * 256 + l.1, idxA_lt i k l.2⟩ =
          BitVec.ofInt 64 (key.A i k l).1 := by
        simp only [keyAMat, Fin.divNat, Fin.modNat, hdiv, hmod, hij_div, hij_mod]
      rw [hval, BitVec.toNat_ofInt]
      have ha_lt : (key.A i k l).1 < 3329 := (key.A i k l).2
      have : (((key.A i k l).1 : ℤ) % (2 : ℤ) ^ 64).toNat = (key.A i k l).1 := by
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast _
      rw [show ((2 ^ 64 : ℕ) : ℤ) = (2 : ℤ) ^ 64 by norm_num, this, Nat.mod_eq_of_lt ha_lt]
    by_cases hlj : l ≤ j
    · simp only [hlj, ↓reduceIte, hcand, hA]
      exact (negacyclicTerm_mod3329 (key.A i k l) (s' k (j - l)) hs_lo hs_hi).1
    · simp only [hlj, ↓reduceIte, hcand, hA]
      have h2 := (negacyclicTerm_mod3329 (key.A i k l) (s' k (j - l)) hs_lo hs_hi).2
      simpa only [neg_mul] using h2
  have hmod_sum : ((∑ k : Fin p.rank, ∑ l : Fin 256,
      let a := (keyAMat key ⟨(i.1 * p.rank + k.1) * 256 + l.1, idxA_lt i k l.2⟩).toNat % 3329
      if l ≤ j then
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
          by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        a * c
      else
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
          by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        (3329 - a) * c : ℕ) : ℤ) % 3329 =
      (Minimal.negacyclicMulVec key.A s' i j) % 3329 := by
    simp only [Minimal.negacyclicMulVec, Minimal.negacyclic, Nat.cast_sum]
    have hsum_mod : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → ℤ),
        (∀ x ∈ s, f x % 3329 = g x % 3329) → (∑ x ∈ s, f x) % 3329 = (∑ x ∈ s, g x) % 3329 := by
      intro ι _ s f g hfg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.add_emod,
          hfg a (Finset.mem_insert_self _ _), ih (fun x hx => hfg x (Finset.mem_insert_of_mem hx)),
          ← Int.add_emod]
    exact hsum_mod _ _ _ fun k _ => hsum_mod _ _ _ fun l _ => h1 k l
  have ht_ij : (keyTVec key ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).toNat % 3329 =
      (key.t i j).toNat := by
    have hidx_ij : finProdFinEquiv.symm ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩ = (i, j) := by
      apply finProdFinEquiv.injective; rw [finProdFinEquiv.apply_symm_apply]
      apply Fin.ext; simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    simp only [keyTVec, hidx_ij, BitVec.toNat_ofInt]
    have ht_nn : 0 ≤ key.t i j := Int.emod_nonneg _ (by decide)
    have ht_lt : key.t i j < 3329 := Int.emod_lt_of_pos _ (by decide)
    rw [show ((2 ^ 64 : ℕ) : ℤ) = (2 : ℤ) ^ 64 by norm_num,
      Int.emod_eq_of_lt ht_nn (by omega), Nat.mod_eq_of_lt (by omega)]
  have hres_mod : (Minimal.negacyclicMulVec key.A s' i j + e' i j) % 3329 = key.t i j := by
    have ht_nn : 0 ≤ key.t i j := Int.emod_nonneg _ (by decide)
    have ht_lt : key.t i j < 3329 := Int.emod_lt_of_pos _ (by decide)
    dsimp only [e', checkResidualInt]
    rw [ht_ij]
    set acc : ℕ := ∑ k : Fin p.rank, ∑ l : Fin 256,
      let a := (keyAMat key ⟨(i.1 * p.rank + k.1) * 256 + l.1, idxA_lt i k l.2⟩).toNat % 3329
      if l ≤ j then
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
          by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        a * c
      else
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
          by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        (3329 - a) * c
    have hacc_mod : (acc : ℤ) % 3329 = Minimal.negacyclicMulVec key.A s' i j % 3329 := hmod_sum
    have hdiff_mod : (if ((key.t i j).toNat + 3329 - acc % 3329) % 3329 ≤ 1664 then
        ((((key.t i j).toNat + 3329 - acc % 3329) % 3329 : ℕ) : ℤ)
      else ((((key.t i j).toNat + 3329 - acc % 3329) % 3329 : ℕ) : ℤ) - 3329) % 3329 =
      (((key.t i j).toNat + 3329 - acc % 3329) % 3329 : ℤ) := by
      split_ifs <;> omega
    rw [Int.add_emod, hdiff_mod, ← hacc_mod]
    have hacc_lt : acc % 3329 < 3329 := Nat.mod_lt _ (by decide)
    have ht_eq : ((key.t i j).toNat : ℤ) = key.t i j := Int.toNat_of_nonneg ht_nn
    omega
  have hmat_eq : ∀ (x : Fin p.rank → Fin 256 → ℤ),
      ((matrixOf key.A *ᵥ reduceVector 3329 (polys x)) i).coefficients j =
        ((Minimal.negacyclicMulVec key.A x i j : ℤ) : ZMod 3329) := by
    intro x
    let M : Fin p.rank → Fin p.rank → NegacyclicMod 256 3329 := matrixOf key.A
    have hA_coeff : ∀ k l, (M i k).coefficients l = ((key.A i k l).1 : ZMod 3329) := by
      intro k l
      simp [M, matrixOf, matOfRows, Minimal.rows]
    change (∑ k : Fin p.rank, M i k * reduceVector 3329 (polys x) k).coefficients j = _
    rw [map_sum, Finset.sum_apply]
    simp only [Minimal.negacyclicMulVec, Minimal.negacyclic, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Negacyclic.coefficients_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hA_coeff k l, reduceVector, polys, Negacyclic.coefficients_reduce,
      Negacyclic.coefficients_ofCoefficients]
    split_ifs <;> simp
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, Pi.add_apply, Pi.add_apply,
    hmat_eq s', hmat_eq key.s]
  simp only [reduceVector, polys, Negacyclic.coefficients_reduce, Negacyclic.coefficients_ofCoefficients]
  rw [← Int.cast_add, ← Int.cast_add, ZMod.intCast_eq_intCast_iff]
  rw [Int.ModEq]; push_cast; rw [hres_mod, hsol_key i j]

private lemma abs_le_of_natAbs_le_nat {x : ℤ} {B : ℕ} (h : x.natAbs ≤ B) : |x| ≤ (B : ℤ) := by
  have := Int.natAbs_eq x
  rcases this with hx | hx <;> rw [abs_le] <;> omega

/-- **Unconditional `UniqueAt η₁ η₁` → `cand = keySecretWords key`** (for ML-KEM-768 and ML-KEM-1024)! -/
theorem eq_keySecretWords_of_uniqueAt {p : Minimal.MLKEMLike.ParameterSet}
    (hη : p.η₁ ≤ 3) (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (huniq : UniqueAt p.η₁ p.η₁ (matrixOf key.A) (polys key.s) (polys key.e))
    (cand : Fin (p.rank * 256) → Crypto.Word)
    (hs_box : ∀ idx, (absSmallWord (cand idx)).toNat ≤ p.η₁)
    (he_box : ∀ i j, (checkResidualInt p.rank (keyAMat key) (keyTVec key) cand i j).natAbs ≤ p.η₁) :
    cand = keySecretWords key := by
  have hsmall : ∀ idx, (absSmallWord (cand idx)).toNat ≤ 3 := fun idx => (hs_box idx).trans hη
  let s' : Fin p.rank → Fin 256 → ℤ := fun i j => smallWordToInt (cand (finProdFinEquiv (i, j)))
  let e' : Fin p.rank → Fin 256 → ℤ := fun i j => checkResidualInt p.rank (keyAMat key) (keyTVec key) cand i j
  have hsol := isSolution_of_checkResidual key cand hsmall
  have hs_le : KEM.CoefLe p.η₁ (KEM.rows (polys s')) := by
    rw [KEM.rows_polys]; intro i j
    have h1 := absSmallWord_eq_natAbs (hsmall (finProdFinEquiv (i, j)))
    have h2 := hs_box (finProdFinEquiv (i, j))
    exact abs_le_of_natAbs_le_nat (by dsimp [s']; omega)
  have he_le : KEM.CoefLe p.η₁ (KEM.rows (polys e')) := by
    rw [KEM.rows_polys]; intro i j
    exact abs_le_of_natAbs_le_nat (he_box i j)
  have hs_eq := (huniq (polys s') (polys e') hsol hs_le he_le).1
  funext idx
  have hcoeff := congrArg (fun f : Fin p.rank → Negacyclic ℤ 256 =>
    (f (finProdFinEquiv.symm idx).1).coefficients (finProdFinEquiv.symm idx).2) hs_eq
  simp only [polys, Negacyclic.coefficients_ofCoefficients] at hcoeff
  have hback := (smallWordToInt_bounds (hsmall idx)).2
  unfold keySecretWords
  rw [← hcoeff]
  change cand idx = BitVec.ofInt 64 (s' (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
  dsimp only [s']
  rw [finProdFinEquiv.apply_symm_apply]
  exact hback.symm

/-- **Unconditional `UniqueAtBall512` → `cand = keySecretWords key`** (for ML-KEM-512, `R = 1785`)! -/
theorem eq_keySecretWords_of_uniqueAtBall512
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (huniq : UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e))
    (cand : Fin (2 * 256) → Crypto.Word)
    (hs_box : ∀ idx, (absSmallWord (cand idx)).toNat ≤ 3)
    (he_box : ∀ i j, (checkResidualInt 2 (keyAMat (p := ⟨2, 3, 2, 10, 4⟩) key)
      (keyTVec (p := ⟨2, 3, 2, 10, 4⟩) key) cand i j).natAbs ≤ 3)
    (hnorm : checkNorm3329Nat 2 (keyAMat (p := ⟨2, 3, 2, 10, 4⟩) key)
      (keyTVec (p := ⟨2, 3, 2, 10, 4⟩) key) cand ≤ 1785) :
    cand = keySecretWords (p := ⟨2, 3, 2, 10, 4⟩) key := by
  let s' : Fin 2 → Fin 256 → ℤ := fun i j => smallWordToInt (cand (finProdFinEquiv (i, j)))
  let e' : Fin 2 → Fin 256 → ℤ := fun i j =>
    checkResidualInt 2 (keyAMat (p := ⟨2, 3, 2, 10, 4⟩) key) (keyTVec (p := ⟨2, 3, 2, 10, 4⟩) key) cand i j
  have hsol := @isSolution_of_checkResidual ⟨2, 3, 2, 10, 4⟩ key cand hs_box
  have hball : ballOk512 256 (polys s', polys e') := by
    refine ⟨?_, ?_, ?_⟩
    · rw [KEM.rows_polys]; intro i j
      have h1 := absSmallWord_eq_natAbs (hs_box (finProdFinEquiv (i, j)))
      have h2 := hs_box (finProdFinEquiv (i, j))
      exact abs_le_of_natAbs_le_nat (by dsimp [s']; omega)
    · rw [KEM.rows_polys]; intro i j
      exact abs_le_of_natAbs_le_nat (he_box i j)
    · have hsq_eq : ballSq512 (polys s', polys e') =
          (checkNorm3329Nat 2 (keyAMat (p := ⟨2, 3, 2, 10, 4⟩) key)
            (keyTVec (p := ⟨2, 3, 2, 10, 4⟩) key) cand : ℤ) := by
        unfold ballSq512 checkNorm3329Nat
        rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [← Fintype.sum_prod_type']
          refine (Fintype.sum_equiv finProdFinEquiv.symm _ _ fun idx => ?_).symm
          dsimp only
          rw [KEM.rows_polys, absSmallWord_eq_natAbs (hs_box idx), Nat.cast_pow]
          dsimp [s']; simp only [finProdFinEquiv.apply_symm_apply]
          exact Int.natAbs_sq _
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only
          rw [KEM.rows_polys, absCentered3329_eq_natAbs_residual 2
            (keyAMat (p := ⟨2, 3, 2, 10, 4⟩) key) (keyTVec (p := ⟨2, 3, 2, 10, 4⟩) key) cand i j,
            Nat.cast_pow]
          exact (Int.natAbs_sq _).symm
      rw [hsq_eq]
      omega
  have hs_eq := (huniq (polys s') (polys e') hsol hball).1
  funext idx
  have hcoeff := congrArg (fun f : Fin 2 → Negacyclic ℤ 256 =>
    (f (finProdFinEquiv.symm idx).1).coefficients (finProdFinEquiv.symm idx).2) hs_eq
  simp only [polys, Negacyclic.coefficients_ofCoefficients] at hcoeff
  have hback := (smallWordToInt_bounds (hs_box idx)).2
  unfold keySecretWords
  rw [← hcoeff]
  change cand idx = BitVec.ofInt 64 (s' (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
  dsimp only [s']
  rw [finProdFinEquiv.apply_symm_apply]
  exact hback.symm

end QL.MLKEMn256

end
