/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMMainToSuccessProb
public import QL.Minimal.MLKEMLike
public import QL.P01.KEM.Key

/-!
# Exact `Minimal.ForAllButFraction (2^(-256/64))` Bridge for `J = 5 / 5 / 11` Decodable ML-KEM Keys

Connects the unconditional small-`J` decodability theorems in `MLKEM3329SmallJ.lean` directly to
`Minimal.ForAllButFraction (2 ^ (-(256 : ℝ) / 2 ^ 6))` on `Minimal.MLKEMLike.KeyCoins p 256 3329`
and to `mlkem_resourceBounded_of_main_den` (`MLKEMMainToSuccessProb.lean`):

1. **`draws_keyCoins`**: proves `MLWE.Draws (unif (KeyCoins p n q)) (binomial p.η₁) (binomial p.η₁)`
   for `(matrixOf key.A, polys key.s, polys key.e)`.
2. **`mlkem512_forAllButFraction_J5_decodable`**, **`mlkem768_forAllButFraction_J5_decodable`**,
   **`mlkem1024_forAllButFraction_J11_decodable`**: proves `Minimal.ForAllButFraction (2 ^ (-(256 : ℝ) / 2 ^ 6))`
   of keys are `MLWE.Decodable` at `J = 5 / 5 / 11` (`R = 1785 / 1775 / 2215`, `L ≤ 81 / 81 / 59,049`).
3. **`mlkem512_resourceBounded_of_decodable_den`**, **`mlkem768_resourceBounded_of_decodable_den`**,
   **`mlkem1024_resourceBounded_of_decodable_den`**: lifts ANY episodic `Crypto.Lang.Main` quantum
   program `M` achieving `Problem.prob ≥ 2/3` on every `J = 5 / 5 / 11`-decodable key directly
   into a closed `Minimal.QuantumProgram` proving both full 5-field `Crypto.Prog.Uses` (with
   concrete literal `T`) and `SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery p 256 3329)`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang QL.Minimal QL.Minimal.MLKEMLike QL.MLWE QL.KEM ProbabilityTheory MeasureTheory

private lemma two_rpow_neg_four : (2 : ℝ) ^ (-(256 : ℝ) / 2 ^ 6) = 1 / 16 := by
  have hexp : -(256 : ℝ) / 2 ^ 6 = (-4 : ℤ) := by norm_num
  rw [hexp, Real.rpow_intCast]
  norm_num

/-- Uniform `Minimal.MLKEMLike.KeyCoins p n q` satisfies `MLWE.Draws` with `binomial p.η₁`. -/
theorem draws_keyCoins {p : Minimal.MLKEMLike.ParameterSet} {n q : ℕ} [NeZero n] [NeZero q] :
    Draws (unif (Minimal.MLKEMLike.KeyCoins p n q)) (binomial p.η₁) (binomial p.η₁)
      (fun key => matrixOf key.A) (fun key => polys key.s) (fun key => polys key.e) := by
  let parts : Minimal.MLKEMLike.KeyCoins p n q ≃ _ × _ × _ :=
    ⟨fun key => (key.A, key.secretBits, key.errorBits), fun x => ⟨x.1, x.2.1, x.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have : IsProbabilityMeasure (unif (Minimal.MLKEMLike.KeyCoins p n q)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  exact draws_centeredBinomial (hasLaw_unif_equiv parts)

private lemma forAllButFraction_of_unif_le {α : Type} [Fintype α] [Nonempty α]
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

private instance instNonemptyKeyCoins (p : Minimal.MLKEMLike.ParameterSet) :
    Nonempty (Minimal.MLKEMLike.KeyCoins p 256 3329) :=
  ⟨⟨fun _ _ _ => ⟨0, by decide⟩,
    fun _ _ => ⟨fun _ => false, fun _ => false⟩,
    fun _ _ => ⟨fun _ => false, fun _ => false⟩⟩⟩

/-- **ML-KEM-512 (`d = 2, J = 5, R = 1785`)**: all but at most `2^(-256/64) = 1/16` of keys are
`Decodable 1 (1311/1000) (√1785)`. -/
theorem mlkem512_forAllButFraction_J5_decodable :
    Minimal.ForAllButFraction (2 ^ (-(256 : ℝ) / 2 ^ 6))
      fun key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329 =>
        MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) := by
  rw [two_rpow_neg_four]
  let : MeasurableSpace (Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329) := ⊤
  have : MeasurableSingletonClass (Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329) := ⟨fun _ => trivial⟩
  have h := mlkem512_3329_J5_decodable (Ω := Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (draws_keyCoins (p := ⟨2, 3, 2, 10, 4⟩) (n := 256) (q := 3329))
  exact forAllButFraction_of_unif_le h.1

/-- **ML-KEM-768 (`d = 3, J = 5, R = 1775`)**: all but at most `2^(-256/64) = 1/16` of keys are
`Decodable 1 (1311/1000) (√1775)`. -/
theorem mlkem768_forAllButFraction_J5_decodable :
    Minimal.ForAllButFraction (2 ^ (-(256 : ℝ) / 2 ^ 6))
      fun key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329 =>
        MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e) := by
  rw [two_rpow_neg_four]
  let : MeasurableSpace (Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329) := ⊤
  have : MeasurableSingletonClass (Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329) := ⟨fun _ => trivial⟩
  have h := mlkem768_3329_J5_decodable (Ω := Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329)
    (draws_keyCoins (p := ⟨3, 2, 2, 10, 4⟩) (n := 256) (q := 3329))
  exact forAllButFraction_of_unif_le h.1

/-- **ML-KEM-1024 (`d = 4, J = 11, R = 2215`)**: all but at most `2^(-256/64) = 1/16` of keys are
`Decodable 1 (1170/1000) (√2215)`. -/
theorem mlkem1024_forAllButFraction_J11_decodable :
    Minimal.ForAllButFraction (2 ^ (-(256 : ℝ) / 2 ^ 6))
      fun key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329 =>
        MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e) := by
  rw [two_rpow_neg_four]
  let : MeasurableSpace (Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329) := ⊤
  have : MeasurableSingletonClass (Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329) := ⟨fun _ => trivial⟩
  have h := mlkem1024_3329_J11_decodable (Ω := Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329)
    (draws_keyCoins (p := ⟨4, 2, 2, 11, 5⟩) (n := 256) (q := 3329))
  exact forAllButFraction_of_unif_le h.1

private lemma forAllButFraction_mono {α : Type} [Fintype α] {f : ℝ} {P Q : α → Prop}
    (hP : Minimal.ForAllButFraction f P) (himp : ∀ x, P x → Q x) :
    Minimal.ForAllButFraction f Q := by
  classical
  unfold Minimal.ForAllButFraction at hP ⊢
  refine le_trans ?_ hP
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Nat.cast_le.2 (Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact fun hp => hx (himp x hp))

/-- **ML-KEM-512 Direct Concrete Resource-Bounded Constructor from `Decodable` Denotational Semantics**. -/
theorem mlkem512_resourceBounded_of_decodable_den (D T : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 2))
    (hepisodic : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace D es)
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt 2) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hden : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) →
      2 / 3 ≤ Problem.prob (A := Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329) key 0
        ((M.den (memOf key.publicKey)).map
          (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).outLen))) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329)
        (told := [256, 2]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem_resourceBounded_of_main_den ⟨2, 3, 2, 10, 4⟩ D T M hepisodic hT
    (forAllButFraction_mono mlkem512_forAllButFraction_J5_decodable hden)

/-- **ML-KEM-768 Direct Concrete Resource-Bounded Constructor from `Decodable` Denotational Semantics**. -/
theorem mlkem768_resourceBounded_of_decodable_den (D T : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 3))
    (hepisodic : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace D es)
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt 3) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hden : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e) →
      2 / 3 ≤ Problem.prob (A := Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329) key 0
        ((M.den (memOf key.publicKey)).map
          (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329).outLen))) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 3]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329)
        (told := [256, 3]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem_resourceBounded_of_main_den ⟨3, 2, 2, 10, 4⟩ D T M hepisodic hT
    (forAllButFraction_mono mlkem768_forAllButFraction_J5_decodable hden)

/-- **ML-KEM-1024 Direct Concrete Resource-Bounded Constructor from `Decodable` Denotational Semantics**. -/
theorem mlkem1024_resourceBounded_of_decodable_den (D T : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 4))
    (hepisodic : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace D es)
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt 4) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hden : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329,
      MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e) →
      2 / 3 ≤ Problem.prob (A := Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329) key 0
        ((M.den (memOf key.publicKey)).map
          (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329).outLen))) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329).ar.withCoin [256, 4]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329)
        (told := [256, 4]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem_resourceBounded_of_main_den ⟨4, 2, 2, 11, 5⟩ D T M hepisodic hT
    (forAllButFraction_mono mlkem1024_forAllButFraction_J11_decodable hden)

end QL.MLKEMn256
