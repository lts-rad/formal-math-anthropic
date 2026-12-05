/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectFullSolverMain

/-!
# Classical Post-Processing Bridge to `Stage34DecodableTuple`

Constructs the canonical `g = 1` Stage 3/4 input tuple `mkStage34Tuple` from any recovered
candidate secret `s_cand : Fin (d * 256) → Crypto.Word` (e.g., extracted from `MLWE.solutions`
at `J = 5 / 5 / 11` after the 9-query × 14-layer doubling tower) and proves:

1. **`matMul64_idMat64`**: `matMul64 m (idMat64 m) (idMat64 m) = idMat64 m`.
2. **`matMulRect64_idMat64`**: `matMulRect64 1 m B0 (idMat64 m) = B0`.
3. **`babaiRoundSpec_rank1_self`**: for any `s_cand : Fin (d * 256) → Crypto.Word` with
   `d ≤ 4` and `∀ idx, (absSmallWord (s_cand idx)).toNat ≤ 3`, running
   `gramSchmidtSpec 1 (d * 256) B0 0 0` followed by `babaiRoundSpec 1 (d * 256) B0 gs.1 gs.2 s_cand`
   recovers **`base' = s_cand`** identically (both for `s_cand = 0` and `s_cand ≠ 0`)!
4. **`stage34DecodableTuple_of_keySecret`**: for EVERY `key : Minimal.MLKEMLike.KeyCoins p 256 3329`
   whose secret/error norm satisfies `checkNorm3329Nat p.rank A_flat t' (keySecretWords key) ≤ R`,
   `mkStage34Tuple p.rank R_gf2 W_gf2 K M_gf2 (keySecretWords key)` unconditionally satisfies
   **`Stage34DecodableTuple 1 K R R_gf2 W_gf2 key`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix
open scoped Classical BigOperators

/-! ## 1. Identity Matrix & Rank-1 Tuple Constructor -/

/-- `m × m` identity matrix in packed row-major `Crypto.Word` form. -/
@[expose] def idMat64 (m : ℕ) : Fin (m * m) → Crypto.Word :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    if p.1 = p.2 then (1 : Crypto.Word) else (0 : Crypto.Word)

/-- Pack a candidate secret `s_cand : Fin (d * 256) → Crypto.Word` into a `g = 1`
Stage 3/4 tuple `(M_gf2, I, I, B0 := s_cand, target := s_cand, vecs := 0)`. -/
@[expose] def mkStage34Tuple (d R_gf2 W_gf2 K : ℕ)
    (M_gf2 : Fin (R_gf2 * W_gf2) → Crypto.Word)
    (s_cand : Fin (d * 256) → Crypto.Word) :
    (Fin (R_gf2 * W_gf2) → Crypto.Word) ×
    (Fin ((d * 256) * (d * 256)) → Crypto.Word) ×
    (Fin ((d * 256) * (d * 256)) → Crypto.Word) ×
    (Fin (1 * (d * 256)) → Crypto.Word) ×
    (Fin (d * 256) → Crypto.Word) ×
    (Fin (K * (d * 256)) → Crypto.Word) :=
  (M_gf2, idMat64 (d * 256), idMat64 (d * 256),
   fun idx => s_cand ⟨idx.val, by omega⟩, s_cand, fun _ => (0 : Crypto.Word))

private lemma foldl_add_single_word (m : ℕ) (f : Fin m → Crypto.Word) (k : Fin m)
    (hzero : ∀ j : Fin m, j ≠ k → f j = 0) :
    Fin.foldl m (fun acc j => acc + f j) (0 : Crypto.Word) = f k := by
  have hgen : ∀ (t : ℕ) (ht : t ≤ m) (acc : Crypto.Word),
      Fin.foldl t (fun a j => a + f ⟨j.val, by omega⟩) acc =
        if k.val < t then acc + f k else acc := by
    intro t; induction t with
    | zero => intro _ acc; simp
    | succ t ih =>
      intro ht acc
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      by_cases hlt : k.val < t
      · have hlt' : k.val < t + 1 := by omega
        have hne : (⟨t, ht⟩ : Fin m) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_left hlt, ite_eq_left hlt', hzero _ hne]; simp
      · by_cases heq : k.val = t
        · have hlt' : k.val < t + 1 := by omega
          have hfeq : (⟨t, ht⟩ : Fin m) = k := Fin.ext heq.symm
          rw [ite_eq_right hlt, ite_eq_left hlt', hfeq]
        · have hnlt' : ¬k.val < t + 1 := by omega
          have hne : (⟨t, ht⟩ : Fin m) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          rw [ite_eq_right hlt, ite_eq_right hnlt', hzero _ hne]; simp
  have h0 := hgen m le_rfl (0 : Crypto.Word)
  simp only [Fin.eta] at h0
  rw [h0, ite_eq_left k.isLt]
  simp

theorem matMul64_idMat64 (m : ℕ) :
    matMul64 m (idMat64 m) (idMat64 m) = idMat64 m := by
  funext idx
  unfold matMul64 idMat64
  let p := finProdFinEquiv.symm idx
  change Fin.foldl m (fun acc k =>
    acc + (if (finProdFinEquiv.symm (finProdFinEquiv (p.1, k))).1 =
              (finProdFinEquiv.symm (finProdFinEquiv (p.1, k))).2 then (1 : Crypto.Word) else 0) *
          (if (finProdFinEquiv.symm (finProdFinEquiv (k, p.2))).1 =
              (finProdFinEquiv.symm (finProdFinEquiv (k, p.2))).2 then (1 : Crypto.Word) else 0)) 0 =
    if p.1 = p.2 then 1 else 0
  simp only [Equiv.symm_apply_apply]
  rw [foldl_add_single_word m _ p.1 (fun k hk => by rw [ite_eq_right hk.symm]; simp)]
  simp

theorem matMulRect64_idMat64 (g m : ℕ) (B0 : Fin (g * m) → Crypto.Word) :
    matMulRect64 g m B0 (idMat64 m) = B0 := by
  funext idx
  unfold matMulRect64 idMat64
  let p := finProdFinEquiv.symm idx
  change Fin.foldl m (fun acc k =>
    acc + B0 (finProdFinEquiv (p.1, k)) *
      (if (finProdFinEquiv.symm (finProdFinEquiv (k, p.2))).1 =
          (finProdFinEquiv.symm (finProdFinEquiv (k, p.2))).2 then (1 : Crypto.Word) else 0)) 0 = B0 idx
  simp only [Equiv.symm_apply_apply]
  rw [foldl_add_single_word m _ p.2 (fun k hk => by rw [ite_eq_right hk]; simp)]
  simp only [↓reduceIte]
  simpa [p] using congrArg B0 (Equiv.apply_symm_apply finProdFinEquiv idx)

/-! ## 2. Exact Rank-1 Gram-Schmidt + Babai Self-Recovery (`base' = s_cand`) -/

private lemma small_word_sq_eq (w : Crypto.Word) :
    w * w = BitVec.ofNat wordBits ((absSmallWord w).toNat ^ 2) := by
  have hsq : w * w = absSmallWord w * absSmallWord w := by
    unfold absSmallWord
    split_ifs
    · rfl
    · simp
  rw [hsq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp only [Crypto.wordBits]
  rw [sq]

/-- Exact self-recovery of `babaiRoundSpec` on rank-1 basis `B0[0] = s_cand` with `target = s_cand`! -/
theorem babaiRoundSpec_rank1_self (d : ℕ) (hd4 : d ≤ 4)
    (s_cand : Fin (d * 256) → Crypto.Word)
    (hsmall : ∀ idx : Fin (d * 256), (absSmallWord (s_cand idx)).toNat ≤ 3) :
    let B : Fin (1 * (d * 256)) → Crypto.Word := fun idx => s_cand ⟨idx.val, by omega⟩
    let gs := gramSchmidtSpec 1 (d * 256) B (fun _ => 0) (fun _ => 0)
    (babaiRoundSpec 1 (d * 256) B gs.1 gs.2 s_cand).1 = s_cand := by
  intro B gs
  have hB0 : ∀ j : Fin (d * 256), B (finProdFinEquiv ((0 : Fin 1), j)) = s_cand j := by
    intro j
    change s_cand ⟨(finProdFinEquiv ((0 : Fin 1), j)).val, _⟩ = s_cand j
    congr 1
  let norm2 : Crypto.Word :=
    Fin.foldl (d * 256) (fun acc j => acc + s_cand j * s_cand j) (0 : Crypto.Word)
  have hgs : gs.1 = B ∧ gs.2 0 = (if norm2 = (0 : Crypto.Word) then (1 : Crypto.Word) else norm2) := by
    dsimp only [gs]
    unfold gramSchmidtSpec gsRowStepSpec
    simp only [Fin.foldl_succ_last, Fin.foldl_zero, Fin.val_last]
    have hfin0 : (Fin.last 0 : Fin 1) = (0 : Fin 1) := by decide
    constructor
    · funext idx
      have h0 : (finProdFinEquiv.symm idx).1 = (0 : Fin 1) := Subsingleton.elim _ _
      have hidx : finProdFinEquiv ((0 : Fin 1), (finProdFinEquiv.symm idx).2) = idx := by
        rw [← h0]; exact Equiv.apply_symm_apply finProdFinEquiv idx
      simp only [h0, hfin0, ↓reduceIte]
      exact congrArg B hidx
    · simp only [hfin0, Function.update_self, hB0, norm2]
  let D : ℕ := ∑ j : Fin (d * 256), (absSmallWord (s_cand j)).toNat ^ 2
  have hD_le : D ≤ 9216 := by
    calc D ≤ ∑ _j : Fin (d * 256), 9 :=
          Finset.sum_le_sum fun j _ => by have := hsmall j; nlinarith
      _ = d * 256 * 9 := by simp
      _ ≤ 4 * 256 * 9 := by nlinarith
      _ = 9216 := by norm_num
  have hfold_sq : Fin.foldl (d * 256) (fun acc j => acc + s_cand j * s_cand j) (0 : Crypto.Word) =
      BitVec.ofNat wordBits D := by
    have hgen : ∀ (t : ℕ) (ht : t ≤ d * 256),
        Fin.foldl t (fun acc j => acc + s_cand ⟨j.val, by omega⟩ * s_cand ⟨j.val, by omega⟩) (0 : Crypto.Word) =
        BitVec.ofNat wordBits (∑ j : Fin t, (absSmallWord (s_cand ⟨j.val, by omega⟩)).toNat ^ 2) := by
      intro t; induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega), small_word_sq_eq (s_cand ⟨t, ht⟩)]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        simp only [Crypto.wordBits, Nat.mod_add_mod, Nat.add_mod_mod]
    have h0 := hgen (d * 256) le_rfl
    simp only [Fin.eta] at h0
    exact h0
  unfold babaiRoundSpec babaiStepSpec
  simp only [Fin.foldl_succ_last, Fin.foldl_zero]
  have h0idx : (⟨1 - 1 - (Fin.last 0).val, by omega⟩ : Fin 1) = 0 := Subsingleton.elim _ _
  rw [h0idx, hgs.1, hgs.2]
  simp only [hB0]
  rw [hfold_sq]
  by_cases hD0 : D = 0
  · have hs0 : ∀ j : Fin (d * 256), s_cand j = 0 := by
      intro j
      have hj0 : (absSmallWord (s_cand j)).toNat ^ 2 = 0 := by
        have hle : (absSmallWord (s_cand j)).toNat ^ 2 ≤ D :=
          Finset.single_le_sum (f := fun i => (absSmallWord (s_cand i)).toNat ^ 2)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      have ha0 : (absSmallWord (s_cand j)).toNat = 0 := by nlinarith
      have hbw0 : absSmallWord (s_cand j) = 0 := BitVec.eq_of_toNat_eq (by simpa using ha0)
      unfold absSmallWord at hbw0
      split_ifs at hbw0 with h
      · exact hbw0
      · have h1 : (0 : Crypto.Word) - s_cand j = 0 := hbw0
        have h2 := congrArg (· + s_cand j) h1
        simpa using h2.symm
    funext j
    simp [hs0 j]
  · have hD_pos : 0 < D := Nat.pos_of_ne_zero hD0
    have hD_ne0 : BitVec.ofNat wordBits D ≠ (0 : Crypto.Word) := by
      intro h
      have htn := congrArg BitVec.toNat h
      have h0n : (0 : Crypto.Word).toNat = 0 := by decide
      rw [BitVec.toNat_ofNat, h0n] at htn
      simp only [Crypto.wordBits] at htn
      rw [Nat.mod_eq_of_lt (by omega)] at htn
      omega
    have hnorm2_eq : norm2 = BitVec.ofNat wordBits D := hfold_sq
    rw [hnorm2_eq, ite_eq_right hD_ne0]
    have hq1 : roundDiv64 (BitVec.ofNat wordBits D) (BitVec.ofNat wordBits D) = (1 : Crypto.Word) := by
      have h1 := roundDiv64_spec (D : ℤ) D hD_pos (by omega) (by omega)
      have hofInt : BitVec.ofInt wordBits (D : ℤ) = BitVec.ofNat wordBits D := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
        simp only [Crypto.wordBits]
        have : ((D : ℤ) % (2 ^ 64 : ℕ)).toNat = D % 2 ^ 64 := by omega
        exact this
      rw [hofInt] at h1
      rw [h1]
      have hdiv : (D + D / 2) / D = 1 := by
        have hlt : D + D / 2 < 2 * D := by omega
        have hge : D ≤ D + D / 2 := by omega
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hD_pos).mpr (by omega)))
          ((Nat.le_div_iff_mul_le hD_pos).mpr (by omega))
      unfold roundDivInt
      simp only [Int.natCast_nonneg, ↓reduceIte, Int.natAbs_natCast, hdiv]
      decide
    rw [hq1]
    funext j
    simp

/-! ## 3. Unconditional `Stage34DecodableTuple` Discharge for Every ML-KEM Key -/

/-- **Unconditional `Stage34DecodableTuple` Bridge**:
For ANY ML-KEM parameter set `p` (`1 ≤ p.rank ≤ 4`, `p.η₁ ≤ 3`), ANY `key`, ANY `K R R_gf2 W_gf2`
with `checkNorm3329Nat p.rank A_flat t' (keySecretWords key) ≤ R`, and ANY `M_gf2`,
`mkStage34Tuple p.rank R_gf2 W_gf2 K M_gf2 (keySecretWords key)` unconditionally satisfies
**`Stage34DecodableTuple 1 K R R_gf2 W_gf2 key`**! -/
theorem stage34DecodableTuple_of_keySecret {p : Minimal.MLKEMLike.ParameterSet}
    (hd4 : p.rank ≤ 4) (hη : p.η₁ ≤ 3)
    (K R R_gf2 W_gf2 : ℕ)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (hnorm :
      let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A_flat : Fin (p.rank * p.rank * 256) → Crypto.Word := fun idx =>
        pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
      let t' : Fin (p.rank * 256) → Crypto.Word := fun idx =>
        pk ⟨256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1, by
          have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
      checkNorm3329Nat p.rank A_flat t' (keySecretWords key) ≤ R)
    (M_gf2 : Fin (R_gf2 * W_gf2) → Crypto.Word) :
    Stage34DecodableTuple 1 K R R_gf2 W_gf2 key
      (mkStage34Tuple p.rank R_gf2 W_gf2 K M_gf2 (keySecretWords key)) := by
  have hsmall : ∀ idx : Fin (p.rank * 256), (absSmallWord (keySecretWords key idx)).toNat ≤ 3 := by
    intro idx
    unfold keySecretWords
    obtain ⟨⟨hlo, hhi⟩, -⟩ := mlkem_keyCoins_s_e_bounds hη key
      (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
    rw [absSmallWord_ofInt hlo hhi]
    omega
  have hcomb0 : ∀ (c : Fin (3 ^ K)) (idx : Fin (p.rank * 256)),
      ternaryComb (keySecretWords key) (fun _ => (0 : Crypto.Word)) c idx = keySecretWords key idx := by
    intro c idx
    unfold ternaryComb
    have hgen : ∀ (t : ℕ) (acc : Crypto.Word),
        Fin.foldl t (fun a r => ternaryStepWord (ternaryDigit c.1 r.1) a (0 : Crypto.Word)) acc = acc := by
      intro t; induction t with
      | zero => intro acc; rfl
      | succ t ih =>
        intro acc
        rw [Fin.foldl_succ_last]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        unfold ternaryStepWord
        split_ifs <;> simp
    exact hgen K (keySecretWords key idx)
  unfold Stage34DecodableTuple mkStage34Tuple
  dsimp only
  rw [matMul64_idMat64, matMulRect64_idMat64, babaiRoundSpec_rank1_self p.rank hd4 (keySecretWords key) hsmall]
  refine ⟨fun c idx => ?_, fun _ => (0 : Fin 3), ?_, hnorm, fun c hc => ?_⟩
  · rw [hcomb0 c idx]; exact hsmall idx
  · funext idx; exact hcomb0 _ idx
  · have hcode0 : (ternaryCode (fun _ : Fin K => (0 : Fin 3))).1 = 0 := by
      simp [ternaryCode]
    omega

end QL.MLKEMn256

end
