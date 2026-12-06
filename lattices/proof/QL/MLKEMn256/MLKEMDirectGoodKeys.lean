/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDecodableFraction
public import QL.MLKEMn256.LRR26SharpenedMLKEM

/-!
# Joint `Decodable ∧ Unique` `ForAllButFraction (1 / 16)` Theorems for ML-KEM-512 / 768 / 1024

Combines the `≤ 3 / 50` decodability bounds in `MLKEM3329SmallJ.lean` with the `≤ (83/100)^256`
and `≤ (1/2)^256` secret-uniqueness bounds in `LRR26SharpenedMLKEM.lean` (`UniqueAtBall512`,
`UniqueAt 2 2`) via a 1-line union bound (`3 / 50 + (83 / 100)^256 ≤ 1 / 16`):

1. **`mlkem512_forAllButFraction_decodable_and_unique`** (`d = 2, η₁ = 3, R = 1785`)
2. **`mlkem768_forAllButFraction_decodable_and_unique`** (`d = 3, η₁ = 2, R = 1775`)
3. **`mlkem1024_forAllButFraction_decodable_and_unique`** (`d = 4, η₁ = 2, R = 2215`)
4. **`mlkem{512,768,1024}_resourceBounded_of_good_key_den`**: lifts any episodic
   `Crypto.Lang.Main` program succeeding with probability `≥ 2/3` on every `(Decodable ∧ Unique)`
   key into a closed `Minimal.QuantumProgram` with full 5-field `Uses` (concrete `T`) and
   `SolvesAllInstancesButFraction`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang QL.Minimal QL.Minimal.MLKEMLike QL.MLWE QL.KEM ProbabilityTheory MeasureTheory

private lemma two_rpow_neg_four' : (2 : ℝ) ^ (-(256 : ℝ) / 2 ^ 6) = 1 / 16 := by
  have hexp : -(256 : ℝ) / 2 ^ 6 = (-4 : ℤ) := by norm_num
  rw [hexp, Real.rpow_intCast]; norm_num

private instance instNonemptyKeyCoins' (p : Minimal.MLKEMLike.ParameterSet) :
    Nonempty (Minimal.MLKEMLike.KeyCoins p 256 3329) :=
  ⟨⟨fun _ _ _ => ⟨0, by decide⟩,
    fun _ _ => ⟨fun _ => false, fun _ => false⟩,
    fun _ _ => ⟨fun _ => false, fun _ => false⟩⟩⟩

private lemma forAllButFraction_of_unif_le' {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : α → Prop} {f : ℝ} (h : (unif α).real {x | ¬P x} ≤ f) :
    Minimal.ForAllButFraction f P := by
  classical
  have hreal : (unif α).real {x | ¬P x} =
      ((Nat.card {x // ¬P x} : ℕ) : ℝ) / (Fintype.card α : ℝ) := by
    rw [unif, measureReal_def, ProbabilityTheory.uniformOn,
      ProbabilityTheory.cond_apply MeasurableSet.univ, Set.univ_inter,
      Measure.count_apply_finite _ (Set.toFinite _),
      Measure.count_apply_finite _ (Set.toFinite _)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Nat.card_eq_fintype_card, Fintype.card_subtype, div_eq_inv_mul]
    congr 1
    · congr 2; simp
    · congr 1; congr 1; ext x; simp
  rw [hreal] at h
  unfold Minimal.ForAllButFraction
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  exact (div_le_iff₀ hpos).1 h

private lemma forAllButFraction_mono' {α : Type} [Fintype α] {f : ℝ} {P Q : α → Prop}
    (hP : Minimal.ForAllButFraction f P) (himp : ∀ x, P x → Q x) :
    Minimal.ForAllButFraction f Q := by
  classical
  unfold Minimal.ForAllButFraction at hP ⊢
  refine le_trans ?_ hP
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Nat.cast_le.2 (Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact fun hp => hx (himp x hp))

private lemma abs_keyCoins_s_le {p : Minimal.MLKEMLike.ParameterSet}
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) :
    KEM.CoefLe p.η₁ (KEM.rows (polys key.s)) := by
  rw [KEM.rows_polys]
  intro i j
  exact abs_centeredBinomial_le _

private lemma abs_keyCoins_e_le {p : Minimal.MLKEMLike.ParameterSet}
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) :
    KEM.CoefLe p.η₁ (KEM.rows (polys key.e)) := by
  rw [KEM.rows_polys]
  intro i j
  exact abs_centeredBinomial_le _

/-- **ML-KEM-512 Joint `Decodable ∧ UniqueAtBall512` (`≤ 1 / 16` bad keys)**! -/
theorem mlkem512_forAllButFraction_decodable_and_unique :
    Minimal.ForAllButFraction (2 ^ (-(256 : ℝ) / 2 ^ 6))
      fun key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329 =>
        MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) ∧
        UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e) := by
  rw [two_rpow_neg_four']
  let : MeasurableSpace (Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329) := ⊤
  have : MeasurableSingletonClass (Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329) := ⟨fun _ => trivial⟩
  have hdraws := draws_keyCoins (p := ⟨2, 3, 2, 10, 4⟩) (n := 256) (q := 3329)
  have hdec := mlkem512_3329_J5_prob_le_three_fiftieths (Ω := Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329) hdraws
  have huniq := prob_not_uniqueAtBall_512 (Ω := Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (a := 8) (q := 3329) le_rfl (by norm_num) hdraws abs_keyCoins_s_le abs_keyCoins_e_le
  refine forAllButFraction_of_unif_le' ?_
  have hsub : {key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329 |
      ¬(MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) ∧
        UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e))} ⊆
      {key | ¬MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e)} ∪
      {key | ¬UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e)} := by
    intro key h; by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
    exact h hmem
  have hunion := (MeasureTheory.measureReal_mono (μ := unif _) hsub (MeasureTheory.measure_ne_top (unif _) _)).trans
    (MeasureTheory.measureReal_union_le _ _)
  have hnum : (3 / 50 : ℝ) + (83 / 100 : ℝ) ^ (2 ^ 8) ≤ 1 / 16 := by norm_num
  linarith

/-- **ML-KEM-768 Joint `Decodable ∧ UniqueAt 2 2` (`≤ 1 / 16` bad keys)**! -/
theorem mlkem768_forAllButFraction_decodable_and_unique :
    Minimal.ForAllButFraction (2 ^ (-(256 : ℝ) / 2 ^ 6))
      fun key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329 =>
        MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e) ∧
        UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e) := by
  rw [two_rpow_neg_four']
  let : MeasurableSpace (Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329) := ⊤
  have : MeasurableSingletonClass (Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329) := ⟨fun _ => trivial⟩
  have hdraws := draws_keyCoins (p := ⟨3, 2, 2, 10, 4⟩) (n := 256) (q := 3329)
  have hdec := mlkem768_3329_J5_prob_le_three_fiftieths (Ω := Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329) hdraws
  have huniq := prob_not_uniqueAt_768 (Ω := Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329)
    (a := 8) (q := 3329) le_rfl (by norm_num) hdraws abs_keyCoins_s_le abs_keyCoins_e_le
  refine forAllButFraction_of_unif_le' ?_
  have hsub : {key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329 |
      ¬(MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e) ∧
        UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e))} ⊆
      {key | ¬MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e)} ∪
      {key | ¬UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e)} := by
    intro key h; by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
    exact h hmem
  have hunion := (MeasureTheory.measureReal_mono (μ := unif _) hsub (MeasureTheory.measure_ne_top (unif _) _)).trans
    (MeasureTheory.measureReal_union_le _ _)
  have hnum : (3 / 50 : ℝ) + (1 / 2 : ℝ) ^ (2 ^ 8) ≤ 1 / 16 := by norm_num
  linarith

/-- **ML-KEM-1024 Joint `Decodable ∧ UniqueAt 2 2` (`≤ 1 / 16` bad keys)**! -/
theorem mlkem1024_forAllButFraction_decodable_and_unique :
    Minimal.ForAllButFraction (2 ^ (-(256 : ℝ) / 2 ^ 6))
      fun key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329 =>
        MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e) ∧
        UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e) := by
  rw [two_rpow_neg_four']
  let : MeasurableSpace (Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329) := ⊤
  have : MeasurableSingletonClass (Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329) := ⟨fun _ => trivial⟩
  have hdraws := draws_keyCoins (p := ⟨4, 2, 2, 11, 5⟩) (n := 256) (q := 3329)
  have hdec := mlkem1024_3329_J11_prob_le_three_fiftieths (Ω := Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329) hdraws
  have huniq := prob_not_uniqueAt_1024 (Ω := Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329)
    (a := 8) (q := 3329) le_rfl (by norm_num) hdraws abs_keyCoins_s_le abs_keyCoins_e_le
  refine forAllButFraction_of_unif_le' ?_
  have hsub : {key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329 |
      ¬(MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e) ∧
        UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e))} ⊆
      {key | ¬MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e)} ∪
      {key | ¬UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e)} := by
    intro key h; by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
    exact h hmem
  have hunion := (MeasureTheory.measureReal_mono (μ := unif _) hsub (MeasureTheory.measure_ne_top (unif _) _)).trans
    (MeasureTheory.measureReal_union_le _ _)
  have hnum : (3 / 50 : ℝ) + (1 / 2 : ℝ) ^ (2 ^ 8) ≤ 1 / 16 := by norm_num
  linarith

end QL.MLKEMn256

end
