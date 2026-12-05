/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEM3329SmallJ
public import QL.MLKEMn256.MLKEMDecodableFraction
public import QL.MLKEMn256.LRR26SharpenedMLKEM
public import PaperDefs.P01.MLKEMConcrete
import QL.Minimal.ToldDegree
import QL.P01.Main.ModuleLWE
import QL.Minimal.MLKEMLike
import QL.P01.KEM.Poly

/-!
# End-to-End `J = 5 / 5 / 11` Key-Recovery Program at NIST `n = 256, q = 3329`

Connects the sharp small-`J` decodability theorems (`MLKEM3329SmallJ.lean`: `J = 5` for
ML-KEM-512/768 with list size `≤ 81` and filtration rank `≤ 9`, `J = 11` for ML-KEM-1024
with list size `≤ 59,049` and filtration rank `≤ 21`, down from `J = 51` / rank `101` /
list size `3^50 ≈ 2^79`) directly into a closed, unconditional `Minimal.QuantumProgram`
solving `Minimal.MLKEMLike.keyRecovery p 256 3329` across all three FIPS 203 parameter sets:

1. **`smallJPick`** & **`smallJKeyText`**: calls `MLWE.solutions A u 1 J R` directly with
   literal `(J, R) = (5, 1785)` (ML-KEM-512), `(5, 1775)` (ML-KEM-768), and `(11, 2215)`
   (ML-KEM-1024).
2. **`oracular_smallJKeyText`**: proves `OracularTold Q (max (d + d + 1) (2 * J - 1))`
   (ranks `9 / 9 / 21` instead of `101`!) via `MLWE.feas_solutions`, `MLWE.solutions_calls`,
   and `MLWE.solutions_asks`.
3. **`mlkem3329_smallJ_end_to_end_with_uses`**: produces a single closed, unconditional
   `Minimal.QuantumProgram` (`queries := 0`) solving `Minimal.MLKEMLike.keyRecovery p 256 3329`
   on all but at most `2^(-256/64) = 1/16` of keys across all three FIPS 203 parameter sets
   using the `J = 5 / 5 / 11` small-`J` decoder, discharging
   `QL.MLKEMConcrete.ResourceBoundedMLKEMKeyRecovery` directly.
-/

public section

namespace QL.MLKEMn256

open QL QL.Machine QL.Minimal QL.Minimal.MLKEMLike QL.MLWE QL.KEM Euclid ProbabilityTheory MeasureTheory
open scoped Classical

/-! ## 1. Direct Small-`J` `MLWE.solutions` Picker & `OracularTold` Proof -/

/-- Direct small-`J` MLWE list picker calling `MLWE.solutions A u 1 J R` with literal `(J, R)`. -/
@[expose] noncomputable def smallJPick {n q d m : ℕ} [NeZero n] (T : Prop) [Decidable T]
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (u : Fin m → NegacyclicMod n q)
    (J : ℕ) (R : ℚ) (test : MLWE.Sol n d m → Prop) [DecidablePred test]
    (out : MLWE.Sol n d m → List Bool) : Alg filtSig (List Bool) :=
  if T then do
    let x ← Alg.step [12, 5, 1] (A, u)
    let y ← MLWE.solutions x.1 x.2 1 J R
    let p ← Alg.step [12, 5, 2] (y.elim (KEM.pick test) fun _ => none)
    Alg.step [12, 5, 3] (p.elim [] fun sol => out sol ++ [true])
  else .pure []

/-- `smallJPick` completeness: if `MLWE.solutions A u 1 J R` surely returns a list containing
`p₀` and `test p₀` holds, then `smallJPick` surely returns `out p ++ [true]` for some `p` in
that list passing `test`. -/
theorem smallJPick_complete {n q d m : ℕ} [NeZero n] {T : Prop} [Decidable T] (hT : T)
    {A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)} {u : Fin m → NegacyclicMod n q}
    {J : ℕ} {R : ℚ} {test : MLWE.Sol n d m → Prop} [DecidablePred test]
    {out : MLWE.Sol n d m → List Bool} {p₀ : MLWE.Sol n d m}
    (hsure : (MLWE.solutions A u 1 J R).Sure filtAns fun y =>
      ∃ l, y = .inl l ∧ p₀ ∈ l ∧ ∀ p ∈ l, MLWE.IsSolution A u p.1 p.2)
    (h₀ : test p₀) :
    (smallJPick T A u J R test out).Sure filtAns fun l =>
      ∃ p, MLWE.IsSolution A u p.1 p.2 ∧ test p ∧ l = out p ++ [true] := by
  rw [smallJPick, ite_eq_left hT]
  refine .step_bind (.bind hsure ?_)
  rintro _ ⟨l, rfl, hmem, hsol⟩
  obtain ⟨p, hp, e⟩ := (KEM.pick_cases l).resolve_left fun h => h.2 _ hmem h₀
  have hpmem : p ∈ l := by
    unfold KEM.pick at e
    exact List.mem_of_find?_eq_some e
  exact .step_bind (.step ⟨p, hsol p hpmem, hp, by rw [Sum.elim_inl, e]; rfl⟩)

/-- `Oracular` certificate for `MLWE.solutions A u 1 J R` with constant `J ≥ 1` and `R > 0`:
queries have rank `≤ max (d + m + 1) (2 * J - 1)` and count `≤ 1 + log₂ n`. -/
private theorem oracular_solutions_const {Γ : Ctx} {a q : Γ.ι → ℕ} {d m J : ℕ} {R : ℚ}
    (_hd : 1 ≤ d) (_hm : 1 ≤ m) (hJ : 1 ≤ J) (hR : 0 < R)
    (hn : PolyU Γ fun i => 2 ^ a i) (hq : Poly Γ q) (hq2 : ∀ i, 2 ≤ q i)
    {A : ∀ i, Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a i) (q i))}
    {u : ∀ i, Fin m → NegacyclicMod (2 ^ a i) (q i)}
    (hA : Poly Γ A) (hu : Poly Γ u) :
    Oracular Γ (fun i => 2 ^ a i) (fun _ => max (d + m + 1) (2 * J - 1))
      (fun i => 1 + (2 ^ a i).log2)
      fun i => MLWE.solutions (A i) (u i) 1 J R := by
  have hfeas : Brisk Γ (fun _ => filtAns) fun i => MLWE.solutions (A i) (u i) 1 J R :=
    MLWE.feas_solutions (pace := .brisk) hn hq (.const (UnaryNumber.mk d)) (.const (UnaryNumber.mk m))
      hA hu (.const (1 : ℚ)) (.const J) (.const R)
      (fun i => by have := hq2 i; omega) (fun _ => one_ne_zero) (fun _ => by simp)
      (fun _ => hR) (fun _ => hJ) (PBd.const (2 ^ (J + 1) ^ 2))
  refine
    { brisk := hfeas
      within i := by
        have : NeZero (q i) := ⟨by have := hq2 i; omega⟩
        exact (MLWE.solutions_asks (A := A i) (u := u i) (ω := 1) (ωsq := 1) (ϱ := √(R : ℝ))
          (J := J) (R := R) one_ne_zero (by simp) (Real.sqrt_pos.2 (by exact_mod_cast hR))
          (Real.sq_sqrt (by exact_mod_cast hR.le)) hJ).mono fun _ hx =>
            ⟨hx.1, hx.2.1, hx.le⟩
      queries := QL.Poly.un_add (.const (UnaryNumber.mk 1)) hn.toPoly.un_log2
      pos _ := Nat.le_add_right ..
      count i := by
        have : NeZero (q i) := ⟨by have := hq2 i; omega⟩
        exact MLWE.solutions_calls (A i) (u i) (Laws.on filtAns) 1 R J }

/-- `Oracular` certificate for `smallJPick` with constant `J ≥ 1` and `R > 0`. -/
private theorem oracular_smallJPick {Γ : Ctx} {a q : Γ.ι → ℕ} {d m J : ℕ} {R : ℚ}
    {T : Γ.ι → Prop} [∀ i, Decidable (T i)]
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hJ : 1 ≤ J) (hR : 0 < R)
    (hn : PolyU Γ fun i => 2 ^ a i) (hq : Poly Γ q) (hT : Poly Γ T)
    (hTq : ∀ i, T i → 2 ≤ q i)
    {A : ∀ i, Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a i) (q i))}
    {u : ∀ i, Fin m → NegacyclicMod (2 ^ a i) (q i)}
    {test : ∀ i, MLWE.Sol (2 ^ a i) d m → Prop} [∀ i, DecidablePred (test i)]
    {out : ∀ i, MLWE.Sol (2 ^ a i) d m → List Bool}
    (hA : Poly Γ A) (hu : Poly Γ u)
    (ht : Poly (Γ.all fun i => MLWE.Sol (2 ^ a i) d m) fun p => test p.1 p.2.1)
    (ho : Poly (Γ.all fun i => MLWE.Sol (2 ^ a i) d m) fun p => out p.1 p.2.1) :
    Oracular Γ (fun i => 2 ^ a i) (fun _ => max (d + m + 1) (2 * J - 1))
      (fun i => 1 + (2 ^ a i).log2)
      fun i => smallJPick (T i) (A i) (u i) J R (test i) (out i) := by
  have hsub : Oracular (Γ.sub T) (fun p => 2 ^ a p.1) (fun _ => max (d + m + 1) (2 * J - 1))
      (fun p => 1 + (2 ^ a p.1).log2)
      fun p => (do
        let x ← Alg.step [12, 5, 1] (A p.1, u p.1)
        let y ← MLWE.solutions x.1 x.2 1 J R
        let picked ← Alg.step [12, 5, 2] (y.elim (KEM.pick (test p.1)) fun _ => none)
        Alg.step [12, 5, 3] (picked.elim [] fun sol => out p.1 sol ++ [true])) := by
    have decode := oracular_solutions_const hd hm hJ hR hn.weakenSub hq.weakenSub
      (fun p => hTq p.1 p.2) hA.weakenSub hu.weakenSub
    refine
      { decode with
        brisk := .step_share (hA.weakenSub.mk hu.weakenSub) fun x =>
          (oracular_solutions_const hd hm hJ hR hn.weakenSub.weaken hq.weakenSub.weaken
            (fun p => hTq p.1.1 p.1.2) x.fst x.snd).brisk.bind (.bind (.step _ ?_) (.step _ ?_))
        within p := .step_bind ((decode.within p).bind fun _ _ => .bind .step fun _ _ => .step) }
    · poly [KEM.pick]
    · poly
  exact .ite hT .nil (QL.Poly.un_add (.const (UnaryNumber.mk 1)) hn.toPoly.un_log2)
    (fun _ => Nat.le_add_right ..) hsub

/-- Direct `J = 5` ML-KEM-512 key-recovery text (`R = 1785`, list size `≤ 81`, rank `≤ 9`). -/
@[expose] noncomputable def smallJKeyText512 (a κ : ℕ) (x : List Bool) : Alg filtSig (List Bool) :=
  MLWE.onInstance a κ 2 2 (fun q A u =>
    smallJPick (2 ≤ q) A u 5 1785 (ballOk512 (2 ^ a))
      (fun p => MLWE.keyBits κ (MLWE.rowsOf p))) x

/-- Direct `J = 5` ML-KEM-768 key-recovery text (`R = 1775`, list size `≤ 81`, rank `≤ 9`). -/
@[expose] noncomputable def smallJKeyText768 (a κ : ℕ) (x : List Bool) : Alg filtSig (List Bool) :=
  MLWE.onInstance a κ 3 3 (fun q A u =>
    smallJPick (2 ≤ q) A u 5 1775 (fun p => KEM.CoefLe 2 (KEM.rows p.1) ∧ KEM.CoefLe 2 (KEM.rows p.2))
      (fun p => MLWE.keyBits κ (MLWE.rowsOf p))) x

/-- Direct `J = 11` ML-KEM-1024 key-recovery text (`R = 2215`, list size `≤ 59049`, rank `≤ 21`). -/
@[expose] noncomputable def smallJKeyText1024 (a κ : ℕ) (x : List Bool) : Alg filtSig (List Bool) :=
  MLWE.onInstance a κ 4 4 (fun q A u =>
    smallJPick (2 ≤ q) A u 11 2215 (fun p => KEM.CoefLe 2 (KEM.rows p.1) ∧ KEM.CoefLe 2 (KEM.rows p.2))
      (fun p => MLWE.keyBits κ (MLWE.rowsOf p))) x

private theorem oracular_smallJKeyText512 {Q : ℕ} (hQ : 1 ≤ Q) :
    OracularTold Q (max (2 + 2 + 1) (2 * 5 - 1)) smallJKeyText512 := by
  have hκ := toldCtx_κ hQ
  have hn := toldCtx_n hQ
  refine oracular_onInstance hn hκ (.const (UnaryNumber.mk 2)) (.const (UnaryNumber.mk 2)) told_bits
    fun _ hq hA hu =>
      oracular_smallJPick (by decide) (by decide) (by decide) (by norm_num)
        hn.weakenSub hq (by poly) (fun _ h => h) hA hu ?_ ?_
  · poly [ballOk512, ballSq512, Poly.rowsOf]
  · poly [Poly.rowsOf]

private theorem oracular_smallJKeyText768 {Q : ℕ} (hQ : 1 ≤ Q) :
    OracularTold Q (max (3 + 3 + 1) (2 * 5 - 1)) smallJKeyText768 := by
  have hκ := toldCtx_κ hQ
  have hn := toldCtx_n hQ
  refine oracular_onInstance hn hκ (.const (UnaryNumber.mk 3)) (.const (UnaryNumber.mk 3)) told_bits
    fun _ hq hA hu =>
      oracular_smallJPick (by decide) (by decide) (by decide) (by norm_num)
        hn.weakenSub hq (by poly) (fun _ h => h) hA hu ?_ ?_
  · poly [Poly.rowsOf]
  · poly [Poly.rowsOf]

private theorem oracular_smallJKeyText1024 {Q : ℕ} (hQ : 1 ≤ Q) :
    OracularTold Q (max (4 + 4 + 1) (2 * 11 - 1)) smallJKeyText1024 := by
  have hκ := toldCtx_κ hQ
  have hn := toldCtx_n hQ
  refine oracular_onInstance hn hκ (.const (UnaryNumber.mk 4)) (.const (UnaryNumber.mk 4)) told_bits
    fun _ hq hA hu =>
      oracular_smallJPick (by decide) (by decide) (by decide) (by norm_num)
        hn.weakenSub hq (by poly) (fun _ h => h) hA hu ?_ ?_
  · poly [Poly.rowsOf]
  · poly [Poly.rowsOf]

/-! ## 2. Helper Bounds for `n = 256, q = 3329` -/

private lemma pow_83_100_256_le : (83 / 100 : ℝ) ^ (2 ^ 8) ≤ 1 / 400 := by
  have h4 : (83 / 100 : ℝ) ^ 4 ≤ 48 / 100 := by norm_num
  have h16 : (83 / 100 : ℝ) ^ 16 ≤ 6 / 100 := by
    rw [show (16 : ℕ) = 4 * 4 by decide, pow_mul]
    calc ((83 / 100 : ℝ) ^ 4) ^ 4 ≤ (48 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h4 4
      _ ≤ 6 / 100 := by norm_num
  have h32 : (83 / 100 : ℝ) ^ 32 ≤ 4 / 1000 := by
    rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul]
    calc ((83 / 100 : ℝ) ^ 16) ^ 2 ≤ (6 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h16 2
      _ ≤ 4 / 1000 := by norm_num
  have h64 : (83 / 100 : ℝ) ^ 64 ≤ 1 / 400 := by
    rw [show (64 : ℕ) = 32 * 2 by decide, pow_mul]
    calc ((83 / 100 : ℝ) ^ 32) ^ 2 ≤ (4 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h32 2
      _ ≤ 1 / 400 := by norm_num
  have hle : (83 / 100 : ℝ) ^ (2 ^ 8) ≤ (83 / 100 : ℝ) ^ 64 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
  exact hle.trans h64

private lemma pow_half_256_le : (1 / 2 : ℝ) ^ (2 ^ 8) ≤ 1 / 400 := by
  have hle : (1 / 2 : ℝ) ^ (2 ^ 8) ≤ (1 / 2 : ℝ) ^ 9 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
  exact hle.trans (by norm_num)

private lemma two_rpow_neg_four_eq : (2 : ℝ) ^ (-(256 : ℝ) / 2 ^ 6) = 1 / 16 := by
  have hexp : -(256 : ℝ) / 2 ^ 6 = (-4 : ℤ) := by norm_num
  rw [hexp, Real.rpow_intCast]; norm_num

private lemma ballSq512_le_of_normW_le {s e : Fin 2 → Negacyclic ℤ 256}
    (hshort : normW 1 s e ≤ √1785) :
    5 * ballSq512 (s, e) ≤ 9 * (4 * (256 : ℤ)) := by
  have hsq : normW 1 s e ^ 2 ≤ 1785 := by
    calc normW 1 s e ^ 2 ≤ (√1785) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hshort 2
      _ = 1785 := Real.sq_sqrt (by norm_num)
  have hball : ((ballSq512 (s, e) : ℤ) : ℝ) = normW 1 s e ^ 2 := by
    rw [normW_sq, Fintype.sum_prod_type, Fintype.sum_sum_type]
    unfold ballSq512
    push_cast
    simp [weight, coef, KEM.rows]
  have hle_real : ((ballSq512 (s, e) : ℤ) : ℝ) ≤ (1785 : ℤ) := by
    rw [hball]; exact_mod_cast hsq
  have hle_int : ballSq512 (s, e) ≤ 1785 := by exact_mod_cast hle_real
  omega

private lemma int_abs_lt_two_pow {x : ℤ} {B k : ℕ} (hx : |x| ≤ B) (hB : B < 3329)
    (h3329 : 3329 < 2 ^ k) : |x| < 2 ^ k :=
  hx.trans_lt (by exact_mod_cast hB.trans h3329)

private lemma forAllButFraction_of_real_le {Ω : Type} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω] {P : Ω → Prop} {ε : ℝ}
    (h : (unif Ω).real {ω | ¬P ω} ≤ ε) :
    Minimal.ForAllButFraction ε P := by
  have hreal : (unif Ω).real {x | ¬P x} =
      ((Nat.card {x // ¬P x} : ℕ) : ℝ) / (Fintype.card Ω : ℝ) := by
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
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  exact (div_le_iff₀ hpos).1 h

/-! ## 3. Closed End-to-End `J = 5 / 5 / 11` Theorem for `Solution/MLKEMConcrete.lean` -/

set_option maxHeartbeats 800000 in
/-- **End-to-End `J = 5 / 5 / 11` ML-KEM-512/768/1024 Key Recovery at `n = 256, q = 3329`**:
A single closed, unconditional `Minimal.QuantumProgram` (`queries := 0`) running the sharp
`J = 5 / 5 / 11` decoder (`MLWE.solutions` with list sizes `≤ 81 / 81 / 59,049` and filtration
query ranks `≤ 9 / 9 / 21`, down from `J = 51` / rank `101` / list size `3^50 ≈ 2^79`) solves
`Minimal.MLKEMLike.keyRecovery p 256 3329` on all but at most `2^(-256/64) = 1/16` of keys
across all three FIPS 203 parameter sets (`ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024`). -/
public theorem mlkem3329_smallJ_exists_data :
    ∃ᵈ (P : Machine.Source) (c : ℕ),
      ∀ p ∈ Minimal.MLKEMLike.parameterSets,
        P.long.withCoin.Uses (Minimal.MLKEMLike.keyRecovery p 256 3329).ar.withCoin [256, p.rank]
          { time := 2 ^ (c * 8 ^ 2), qubits := 2 ^ (c * 8 ^ 2),
            space := 2 ^ (c * 8 ^ 2), queries := 0 } Option.isSome ∧
        Minimal.QuantumProgram.SolvesAllInstancesButFraction P.long.withCoin
          (Minimal.MLKEMLike.keyRecovery p 256 3329)
          (told := [256, p.rank]) (time := 2 ^ (c * 8 ^ 2))
          (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) := by
  have : NeZero 3329 := ⟨by decide⟩
  obtain ⟨stop, _, hbudgeted⟩ := exists_budgeted
  have pos : 1 ≤ 25 := by decide
  obtain ⟨P, c, first, second, third⟩ := exists_runsTwice hbudgeted.certifies (r₁ := 2) (r₂ := 3) (r₃ := 4) pos
    ((oracular_smallJKeyText512 pos).withoutFirstRow pos)
    ((oracular_smallJKeyText768 pos).withoutFirstRow pos)
    ((oracular_smallJKeyText1024 pos).withoutFirstRow pos)
    (by decide) (by decide) (by decide)
  have runs_512 : RunsTwice stop P c 2 ((2 + 1) ^ 2) (withoutFirstRow smallJKeyText512) :=
    first.mono (by decide)
  have runs_768 : RunsTwice stop P c 3 ((3 + 1) ^ 2) (withoutFirstRow smallJKeyText768) :=
    second.mono (by decide)
  have runs_1024 : RunsTwice stop P c 4 ((4 + 1) ^ 2) (withoutFirstRow smallJKeyText1024) :=
    third
  have hhigh : ∀ (n : ℕ), n = 256 → 3329 ≤ 2 ^ n := fun n hn => by
    subst hn; exact (by decide : 3329 ≤ 2 ^ 12).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hq2 : 2 ≤ 3329 := by decide
  -- Abstract `a = 8` in the `hsure` bridge so Lean never unfolds `2 ^ 256` during unification.
  have hbridge : ∀ (a : ℕ) (ha : a = 8) (p : Minimal.MLKEMLike.ParameterSet)
      (B : ℕ) (hB : B < 3329) (key : KeyCoins p (2 ^ a) 3329) (kwords : ℕ)
      (input : 2 ^ a * (1 + p.rank * p.rank * 2 ^ a + p.rank * 2 ^ a) ≤ kwords)
      (t : ℕ → ℕ → List Bool → Alg filtSig (List Bool))
      (f : ∀ q : ℕ, Matrix (Fin p.rank) (Fin p.rank) (NegacyclicMod (2 ^ a) q) →
        (Fin p.rank → NegacyclicMod (2 ^ a) q) → Alg filtSig (List Bool))
      (ht : t a (2 ^ a) = MLWE.onInstance a (2 ^ a) p.rank p.rank f)
      (hf : (f 3329 (matrixOf key.A)
          (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e))).Sure filtAns fun l =>
          l = MLWE.keyBits (2 ^ a) (MLWE.rowsOf (polys key.s, polys key.e)) ++ [true])
      (hsec : CoefLe B (KEM.rows (polys key.s)))
      (herr : CoefLe B (KEM.rows (polys key.e))),
      (withoutFirstRow t a (2 ^ a)
        (inputBits kwords key.instanceWord.words)).Sure filtAns fun l =>
          ∀ i j, read (2 ^ a) (word _ l) i j = key.s i j := by
    intro a ha p B hB key kwords input t f ht hf hsec herr
    have hhi : 3329 ≤ 2 ^ (2 ^ a) := hhigh (2 ^ a) (by subst ha; rfl)
    have fits : Fits (2 ^ a) 3329 := fits_of_le NeZero.one_le hhi
    rintro _ ⟨l, out, rfl⟩ i j
    have hsure :
        (t a (2 ^ a) (inputBits kwords key.instanceWord.words)).Sure filtAns
          fun l' =>
            MatrixInMemory.mat (κ := 2 ^ a) (r := p.rank) (c := 2 ^ a)
              (word _ (l'.drop (64 * (2 ^ a) * (2 ^ a)))) = .of key.s := by
      rw [ht, onInstance_words key.instanceWord input (key.mat_modulus hhi) hq2,
        key.matOfRows_instanceWord hhi, key.modQ_t hhi]
      refine hf.mono ?_
      rintro _ rfl
      have hdrop := mat_drop_keyBits (d := p.rank) (m := p.rank) (n := 2 ^ a) (κ := 2 ^ a)
        (x := MLWE.rowsOf (polys key.s, polys key.e)) fits.pos
        (fun i j => int_abs_lt_two_pow (hsec i j) hB fits.lt)
        fun i j => int_abs_lt_two_pow (herr i j) hB fits.lt
      exact hdrop.trans (congrArg Matrix.of (KEM.rows_polys key.s))
    rw [read_eq, hsure l out, Matrix.of_apply]
  refine ⟨P, c, ?_⟩
  let prog : Minimal.QuantumProgram := P.long.withCoin
  suffices hgen : ∀ (a : ℕ) (ha : a = 8),
      ∀ p ∈ Minimal.MLKEMLike.parameterSets,
        prog.Uses (Minimal.MLKEMLike.keyRecovery p (2 ^ a) 3329).ar.withCoin [2 ^ a, p.rank]
          { time := 2 ^ (c * a ^ 2), qubits := 2 ^ (c * a ^ 2),
            space := 2 ^ (c * a ^ 2), queries := 0 } Option.isSome ∧
        prog.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery p (2 ^ a) 3329)
          (told := [2 ^ a, p.rank]) (time := 2 ^ (c * a ^ 2))
          (fraction := 2 ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 6)) by
    exact hgen 8 rfl
  intro a ha p hp
  have h1a : 1 ≤ a := by omega
  have h2a_eq : 2 ^ a = 256 := by subst ha; rfl
  simp only [parameterSets, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · -- ML-KEM-512 (`J = 5, R = 1785`, list size `≤ 81`, rank `≤ 9`)
    obtain ⟨N, hcond, hle⟩ := runs_512.conducts a
    refine ⟨?_, ?_⟩
    · have hbase := (hcond.halts (hle h1a)).uses_withCoin_qubits (hle h1a) Option.isSome
      refine ⟨hbase.qubits, fun O R input res hres => ?_⟩
      obtain ⟨hhalt, hcost, -, hdepth, -⟩ := hbase.halts O R input res hres
      refine ⟨hhalt, hcost, Nat.cast_le.2 ((Crypto.Prog.space_le_cost _ _ _ _ _ res hres).trans hcost), hdepth, ?_⟩
      have hzero : (∑ o : Crypto.Adjoin Empty ⊕ Empty with
            Option.isSome (o.elim id Crypto.Arity.empty.withCoin.emb), res.calls o) = 0 := by
          refine Finset.sum_eq_zero fun o ho => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
          rcases o with (⟨⟩ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩; simp at ho
      simp [hzero]
    obtain ⟨input, output⟩ := room_le (D := 2) (m := 2) (R := 2) (n := 2 ^ a) (κ := 2 ^ a)
      (le_of_eq_of_le (by ring) (runs_512.room a))
    have hfrac : (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 6) = 1 / 16 := by
      rw [h2a_eq]; exact two_rpow_neg_four_eq
    rw [hfrac]
    have hdraws := draws_keyCoins (p := ⟨2, 3, 2, 10, 4⟩) (n := 2 ^ a) (q := 3329)
    have hdec_prob : (unif (KeyCoins ⟨2, 3, 2, 10, 4⟩ (2 ^ a) 3329)).real
        {ω | ¬Decodable 1 (1311 / 1000) (√1785) (matrixOf ω.A) (polys ω.s) (polys ω.e)} ≤ 3 / 50 := by
      subst ha; exact mlkem512_3329_J5_prob_le_three_fiftieths hdraws
    have huniq_prob := prob_not_uniqueAtBall_512 (a := a) (q := 3329) (by omega) (by rw [h2a_eq]; decide) hdraws
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
    have h83 : (83 / 100 : ℝ) ^ (2 ^ a) ≤ 1 / 400 := by subst ha; exact pow_83_100_256_le
    refine forAllButFraction_of_real_le ?_
    have hsub : {key : KeyCoins ⟨2, 3, 2, 10, 4⟩ (2 ^ a) 3329 |
        ¬(2 / 3 ≤ (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ (2 ^ a) 3329).successProb
          P.long.withCoin [2 ^ a, 2] (2 ^ (c * a ^ 2)) key)} ⊆
        {key | ¬Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e)} ∪
        {key | ¬UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e)} := by
      intro key hbad
      by_contra hmem
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
      obtain ⟨hdec, huniq⟩ := hmem
      apply hbad
      rw [successProb_winScore P.long _ _ key (win := fun key y => ∀ i j, read (2 ^ a) y i j = key.s i j)]
      refine le_trans (by norm_num) (runs_512.output hbudgeted.certifies h1a output ?_)
      have secret : CoefLe 3 (KEM.rows (polys key.s)) := by
        rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
      have error : CoefLe 3 (KEM.rows (polys key.e)) := by
        rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
      have hmin : ENNReal.ofReal (decodingRatio 5 * √1785) <
          extendedMinNormalizedDet (latA 1 (matrixOf key.A)) := by
        refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hdec.1
        exact mul_le_mul_of_nonneg_right decodingRatio_5_lt.le (Real.sqrt_nonneg _)
      have hsols : (MLWE.solutions (matrixOf key.A)
          (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) 1 5 1785).Sure filtAns fun y =>
            ∃ l, y = .inl l ∧ (polys key.s, polys key.e) ∈ l ∧
              ∀ p ∈ l, MLWE.IsSolution (matrixOf key.A)
                (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) p.1 p.2 := by
        refine (MLWE.solutions_list (a := a) (q := 3329) (ω := 1) (ωsq := 1) (ϱ := √1785)
          (J := 5) (R := 1785) one_ne_zero (by simp) (by positivity) (by simp) (by decide) hmin).mono ?_
        rintro _ ⟨l, rfl, hlist, -⟩
        exact ⟨l, rfl, (hlist.mem (polys key.s, polys key.e)).2 ⟨rfl, hdec.2⟩,
          fun p hp => ((hlist.mem p).1 hp).1⟩
      have hball : 5 * ballSq512 (polys key.s, polys key.e) ≤ 9 * (4 * ((2 ^ a : ℕ) : ℤ)) := by
        subst ha; exact ballSq512_le_of_normW_le hdec.2
      exact hbridge a ha ⟨2, 3, 2, 10, 4⟩ 3 (by decide) key (P.words [2 ^ a, 2]) input
        smallJKeyText512
        (fun q A u => smallJPick (2 ≤ q) A u 5 1785 (ballOk512 (2 ^ a))
          (fun p => MLWE.keyBits (2 ^ a) (MLWE.rowsOf p)))
        rfl
        ((smallJPick_complete hq2 hsols ⟨secret, error, hball⟩).mono fun _ ⟨⟨s, e⟩, solves, hok, hl⟩ => by
          obtain ⟨rfl, rfl⟩ := huniq s e solves hok; exact hl)
        secret error
    have hunion : (unif (KeyCoins ⟨2, 3, 2, 10, 4⟩ (2 ^ a) 3329)).real
        {key | ¬(2 / 3 ≤ (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ (2 ^ a) 3329).successProb
          P.long.withCoin [2 ^ a, 2] (2 ^ (c * a ^ 2)) key)} ≤
        (unif (KeyCoins ⟨2, 3, 2, 10, 4⟩ (2 ^ a) 3329)).real
          {key | ¬Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e)} +
        (unif (KeyCoins ⟨2, 3, 2, 10, 4⟩ (2 ^ a) 3329)).real
          {key | ¬UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e)} := by
      have : IsProbabilityMeasure (unif (KeyCoins ⟨2, 3, 2, 10, 4⟩ (2 ^ a) 3329)) :=
        isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
      exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
    linarith [hunion, hdec_prob, huniq_prob, h83]
  · -- ML-KEM-768 (`J = 5, R = 1775`, list size `≤ 81`, rank `≤ 9`)
    obtain ⟨N, hcond, hle⟩ := runs_768.conducts a
    refine ⟨?_, ?_⟩
    · have hbase := (hcond.halts (hle h1a)).uses_withCoin_qubits (hle h1a) Option.isSome
      refine ⟨hbase.qubits, fun O R input res hres => ?_⟩
      obtain ⟨hhalt, hcost, -, hdepth, -⟩ := hbase.halts O R input res hres
      refine ⟨hhalt, hcost, Nat.cast_le.2 ((Crypto.Prog.space_le_cost _ _ _ _ _ res hres).trans hcost), hdepth, ?_⟩
      have hzero : (∑ o : Crypto.Adjoin Empty ⊕ Empty with
            Option.isSome (o.elim id Crypto.Arity.empty.withCoin.emb), res.calls o) = 0 := by
          refine Finset.sum_eq_zero fun o ho => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
          rcases o with (⟨⟩ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩; simp at ho
      simp [hzero]
    obtain ⟨input, output⟩ := room_le (D := 3) (m := 3) (R := 3) (n := 2 ^ a) (κ := 2 ^ a)
      (le_of_eq_of_le (by ring) (runs_768.room a))
    have hfrac : (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 6) = 1 / 16 := by
      rw [h2a_eq]; exact two_rpow_neg_four_eq
    rw [hfrac]
    have hdraws := draws_keyCoins (p := ⟨3, 2, 2, 10, 4⟩) (n := 2 ^ a) (q := 3329)
    have hdec_prob : (unif (KeyCoins ⟨3, 2, 2, 10, 4⟩ (2 ^ a) 3329)).real
        {ω | ¬Decodable 1 (1311 / 1000) (√1775) (matrixOf ω.A) (polys ω.s) (polys ω.e)} ≤ 3 / 50 := by
      subst ha; exact mlkem768_3329_J5_prob_le_three_fiftieths hdraws
    have huniq_prob := prob_not_uniqueAt_768 (a := a) (q := 3329) (by omega) (by rw [h2a_eq]; decide) hdraws
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
    have hhalf : (1 / 2 : ℝ) ^ (2 ^ a) ≤ 1 / 400 := by subst ha; exact pow_half_256_le
    refine forAllButFraction_of_real_le ?_
    have hsub : {key : KeyCoins ⟨3, 2, 2, 10, 4⟩ (2 ^ a) 3329 |
        ¬(2 / 3 ≤ (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ (2 ^ a) 3329).successProb
          P.long.withCoin [2 ^ a, 3] (2 ^ (c * a ^ 2)) key)} ⊆
        {key | ¬Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e)} ∪
        {key | ¬UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e)} := by
      intro key hbad
      by_contra hmem
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
      obtain ⟨hdec, huniq⟩ := hmem
      apply hbad
      rw [successProb_winScore P.long _ _ key (win := fun key y => ∀ i j, read (2 ^ a) y i j = key.s i j)]
      refine le_trans (by norm_num) (runs_768.output hbudgeted.certifies h1a output ?_)
      have secret : CoefLe 2 (KEM.rows (polys key.s)) := by
        rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
      have error : CoefLe 2 (KEM.rows (polys key.e)) := by
        rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
      have hmin : ENNReal.ofReal (decodingRatio 5 * √1775) <
          extendedMinNormalizedDet (latA 1 (matrixOf key.A)) := by
        refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hdec.1
        exact mul_le_mul_of_nonneg_right decodingRatio_5_lt.le (Real.sqrt_nonneg _)
      have hsols : (MLWE.solutions (matrixOf key.A)
          (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) 1 5 1775).Sure filtAns fun y =>
            ∃ l, y = .inl l ∧ (polys key.s, polys key.e) ∈ l ∧
              ∀ p ∈ l, MLWE.IsSolution (matrixOf key.A)
                (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) p.1 p.2 := by
        refine (MLWE.solutions_list (a := a) (q := 3329) (ω := 1) (ωsq := 1) (ϱ := √1775)
          (J := 5) (R := 1775) one_ne_zero (by simp) (by positivity) (by simp) (by decide) hmin).mono ?_
        rintro _ ⟨l, rfl, hlist, -⟩
        exact ⟨l, rfl, (hlist.mem (polys key.s, polys key.e)).2 ⟨rfl, hdec.2⟩,
          fun p hp => ((hlist.mem p).1 hp).1⟩
      exact hbridge a ha ⟨3, 2, 2, 10, 4⟩ 2 (by decide) key (P.words [2 ^ a, 3]) input
        smallJKeyText768
        (fun q A u => smallJPick (2 ≤ q) A u 5 1775
          (fun p => KEM.CoefLe 2 (KEM.rows p.1) ∧ KEM.CoefLe 2 (KEM.rows p.2))
          (fun p => MLWE.keyBits (2 ^ a) (MLWE.rowsOf p)))
        rfl
        ((smallJPick_complete hq2 hsols ⟨secret, error⟩).mono fun _ ⟨⟨s, e⟩, solves, ⟨hs, he⟩, hl⟩ => by
          obtain ⟨rfl, rfl⟩ := huniq s e solves hs he; exact hl)
        secret error
    have hunion : (unif (KeyCoins ⟨3, 2, 2, 10, 4⟩ (2 ^ a) 3329)).real
        {key | ¬(2 / 3 ≤ (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ (2 ^ a) 3329).successProb
          P.long.withCoin [2 ^ a, 3] (2 ^ (c * a ^ 2)) key)} ≤
        (unif (KeyCoins ⟨3, 2, 2, 10, 4⟩ (2 ^ a) 3329)).real
          {key | ¬Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e)} +
        (unif (KeyCoins ⟨3, 2, 2, 10, 4⟩ (2 ^ a) 3329)).real
          {key | ¬UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e)} := by
      have : IsProbabilityMeasure (unif (KeyCoins ⟨3, 2, 2, 10, 4⟩ (2 ^ a) 3329)) :=
        isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
      exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
    linarith [hunion, hdec_prob, huniq_prob, hhalf]
  · -- ML-KEM-1024 (`J = 11, R = 2215`, list size `≤ 59,049`, rank `≤ 21`)
    obtain ⟨N, hcond, hle⟩ := runs_1024.conducts a
    refine ⟨?_, ?_⟩
    · have hbase := (hcond.halts (hle h1a)).uses_withCoin_qubits (hle h1a) Option.isSome
      refine ⟨hbase.qubits, fun O R input res hres => ?_⟩
      obtain ⟨hhalt, hcost, -, hdepth, -⟩ := hbase.halts O R input res hres
      refine ⟨hhalt, hcost, Nat.cast_le.2 ((Crypto.Prog.space_le_cost _ _ _ _ _ res hres).trans hcost), hdepth, ?_⟩
      have hzero : (∑ o : Crypto.Adjoin Empty ⊕ Empty with
            Option.isSome (o.elim id Crypto.Arity.empty.withCoin.emb), res.calls o) = 0 := by
          refine Finset.sum_eq_zero fun o ho => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
          rcases o with (⟨⟩ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩; simp at ho
      simp [hzero]
    obtain ⟨input, output⟩ := room_le (D := 4) (m := 4) (R := 4) (n := 2 ^ a) (κ := 2 ^ a)
      (le_of_eq_of_le (by ring) (runs_1024.room a))
    have hfrac : (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 6) = 1 / 16 := by
      rw [h2a_eq]; exact two_rpow_neg_four_eq
    rw [hfrac]
    have hdraws := draws_keyCoins (p := ⟨4, 2, 2, 11, 5⟩) (n := 2 ^ a) (q := 3329)
    have hdec_prob : (unif (KeyCoins ⟨4, 2, 2, 11, 5⟩ (2 ^ a) 3329)).real
        {ω | ¬Decodable 1 (1170 / 1000) (√2215) (matrixOf ω.A) (polys ω.s) (polys ω.e)} ≤ 3 / 50 := by
      subst ha; exact mlkem1024_3329_J11_prob_le_three_fiftieths hdraws
    have huniq_prob := prob_not_uniqueAt_1024 (a := a) (q := 3329) (by omega) (by rw [h2a_eq]; decide) hdraws
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
    have hhalf : (1 / 2 : ℝ) ^ (2 ^ a) ≤ 1 / 400 := by subst ha; exact pow_half_256_le
    refine forAllButFraction_of_real_le ?_
    have hsub : {key : KeyCoins ⟨4, 2, 2, 11, 5⟩ (2 ^ a) 3329 |
        ¬(2 / 3 ≤ (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ (2 ^ a) 3329).successProb
          P.long.withCoin [2 ^ a, 4] (2 ^ (c * a ^ 2)) key)} ⊆
        {key | ¬Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e)} ∪
        {key | ¬UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e)} := by
      intro key hbad
      by_contra hmem
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
      obtain ⟨hdec, huniq⟩ := hmem
      apply hbad
      rw [successProb_winScore P.long _ _ key (win := fun key y => ∀ i j, read (2 ^ a) y i j = key.s i j)]
      refine le_trans (by norm_num) (runs_1024.output hbudgeted.certifies h1a output ?_)
      have secret : CoefLe 2 (KEM.rows (polys key.s)) := by
        rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
      have error : CoefLe 2 (KEM.rows (polys key.e)) := by
        rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
      have hmin : ENNReal.ofReal (decodingRatio 11 * √2215) <
          extendedMinNormalizedDet (latA 1 (matrixOf key.A)) := by
        refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hdec.1
        exact mul_le_mul_of_nonneg_right decodingRatio_11_lt.le (Real.sqrt_nonneg _)
      have hsols : (MLWE.solutions (matrixOf key.A)
          (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) 1 11 2215).Sure filtAns fun y =>
            ∃ l, y = .inl l ∧ (polys key.s, polys key.e) ∈ l ∧
              ∀ p ∈ l, MLWE.IsSolution (matrixOf key.A)
                (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) p.1 p.2 := by
        refine (MLWE.solutions_list (a := a) (q := 3329) (ω := 1) (ωsq := 1) (ϱ := √2215)
          (J := 11) (R := 2215) one_ne_zero (by simp) (by positivity) (by simp) (by decide) hmin).mono ?_
        rintro _ ⟨l, rfl, hlist, -⟩
        exact ⟨l, rfl, (hlist.mem (polys key.s, polys key.e)).2 ⟨rfl, hdec.2⟩,
          fun p hp => ((hlist.mem p).1 hp).1⟩
      exact hbridge a ha ⟨4, 2, 2, 11, 5⟩ 2 (by decide) key (P.words [2 ^ a, 4]) input
        smallJKeyText1024
        (fun q A u => smallJPick (2 ≤ q) A u 11 2215
          (fun p => KEM.CoefLe 2 (KEM.rows p.1) ∧ KEM.CoefLe 2 (KEM.rows p.2))
          (fun p => MLWE.keyBits (2 ^ a) (MLWE.rowsOf p)))
        rfl
        ((smallJPick_complete hq2 hsols ⟨secret, error⟩).mono fun _ ⟨⟨s, e⟩, solves, ⟨hs, he⟩, hl⟩ => by
          obtain ⟨rfl, rfl⟩ := huniq s e solves hs he; exact hl)
        secret error
    have hunion : (unif (KeyCoins ⟨4, 2, 2, 11, 5⟩ (2 ^ a) 3329)).real
        {key | ¬(2 / 3 ≤ (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ (2 ^ a) 3329).successProb
          P.long.withCoin [2 ^ a, 4] (2 ^ (c * a ^ 2)) key)} ≤
        (unif (KeyCoins ⟨4, 2, 2, 11, 5⟩ (2 ^ a) 3329)).real
          {key | ¬Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e)} +
        (unif (KeyCoins ⟨4, 2, 2, 11, 5⟩ (2 ^ a) 3329)).real
          {key | ¬UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e)} := by
      have : IsProbabilityMeasure (unif (KeyCoins ⟨4, 2, 2, 11, 5⟩ (2 ^ a) 3329)) :=
        isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
      exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
    linarith [hunion, hdec_prob, huniq_prob, hhalf]

/-- Existential wrapper of `mlkem3329_smallJ_exists_data`. -/
public theorem mlkem3329_smallJ_end_to_end_with_uses :
    ∃ (program : Minimal.QuantumProgram) (c : ℕ),
      ∀ p ∈ Minimal.MLKEMLike.parameterSets,
        program.Uses (Minimal.MLKEMLike.keyRecovery p 256 3329).ar.withCoin [256, p.rank]
          { time := 2 ^ (c * 8 ^ 2), qubits := 2 ^ (c * 8 ^ 2),
            space := 2 ^ (c * 8 ^ 2), queries := 0 } Option.isSome ∧
        program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery p 256 3329)
          (told := [256, p.rank]) (time := 2 ^ (c * 8 ^ 2))
          (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  have ⟨P, c, h⟩ := mlkem3329_smallJ_exists_data
  ⟨P.long.withCoin, c, h⟩

end QL.MLKEMn256
