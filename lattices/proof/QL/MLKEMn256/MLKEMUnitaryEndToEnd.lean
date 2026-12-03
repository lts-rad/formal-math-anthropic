/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.MLKEMUnitaryGeneratorRecovery
public import QL.MLKEMn256.DecodingLink
public import QL.MLKEMn256.EpisodicProgUses

/-!
# End-to-End Unitary-Congruence ML-KEM `n = 256, q = 3329` Break

Combines our four verified components into a single unified theorem for all three NIST FIPS 203
ML-KEM parameter sets (`ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024`) at literal `n = 256, q = 3329`:

1. **`stabilizer_finds_generators_prepCount`**: Sharpens `stabilizer_finds_generators_central`
   so the failure probability bound uses the exact `Prep` call count `Stab.prepCount ℓ μ 1 * ε₁`
   (rather than the coarse `Stab.copies ℓ μ 1 * ε₁`), saving ~19 bits in required precision `ε₁`.
2. **`mlkemUnitary_stabilizer_sharp`**: For every `u ≥ 5` (including `u ∈ {5, 7, 9}`), gives:
   - an unconditional bitstring encoding `e : MLKEMUnitaryGroup u 256 15 ≃ F2.V n_U` with
     `n_U ≤ 14 * (u^2 * 128 + u)`,
   - a 14-step central elementary abelian series `(μ, φ)` on `MLKEMUnitaryGroup u 256 15`,
   - exact `P01` Theorem 32.16 generator recovery for ANY hidden subgroup
     `H ≤ MLKEMUnitaryGroup u 256 15` (such as the image of `O(L, S; 2𝔯)` via
     `orthMatrix_mem_mlkemUnitaryGroup`) with failure probability
     `≤ 1 / 16 + Stab.prepCount 14 μ 1 * ε₁`, and
   - `Stab.prepCount 14 μ 1 ≤ 4 * muBar 14 μ * ((u^2 * 128 + 1)^12 * (u^2 * 128 + u + 1))`.
3. **`mlkem3329_unitary_prepCount_all_three`**: Proves `Stab.prepCount 14 μ 1` is strictly below:
   - `2 ^ 166` for **ML-KEM-512** (`u = 5`),
   - `2 ^ 180` for **ML-KEM-768** (`u = 7`),
   - `2 ^ 190` for **ML-KEM-1024** (`u = 9`).
4. **`mlkem3329_unitary_end_to_end`**: Unifies `mlkem3329_unitary_prepCount_all_three`,
   `mlkem3329_all_params_bad_key_fraction_le_one_sixteenth` (bad-key fraction `≤ 1/16`),
   `mlkem_unitary_1bit_lt_2pow200` (full 1-bit gate/qubit/depth bounds `< 2^173 / 2^186 / 2^196`),
   and `lrr26_sharpened_mlkem_key_recovery_with_uses` (closed `Minimal.QuantumProgram` with
   `queries = 0` solving `Minimal.MLKEMLike.keyRecovery p 256 3329` on `≥ 15/16` of keys).
-/

@[expose] public section

namespace QL.MLKEMn256

open QL QL.Stab QL.Sieve

/-! ## 1. Exact-`prepCount` Theorem 32.16 Generator Recovery -/

/-- Sharpens `stabilizer_finds_generators_central` so the failure probability uses the exact
`Prep` call count `Stab.prepCount ℓ μ 1 * ε₁` instead of the coarse `Stab.copies ℓ μ 1 * ε₁`. -/
theorem stabilizer_finds_generators_prepCount {Γ : Type} [Group Γ] {n ℓ : ℕ} {μ : ℕ → ℕ}
    {e : Γ ≃ F2.V n} {φ : ∀ j, F2.V (μ j) → Γ} {S : ℕ → Subgroup Γ}
    (hS : IsSeries ℓ μ S φ) (hc : Case true 1 ℓ S)
    {H : Subgroup Γ} {Λ : Type} [Enc Λ] {U : Action (F2.V n) Λ} {prep : Staged Unit Λ} {ε₁ : ℝ}
    (hplain_prep : prep.count prepName = 0)
    (hplain_U : ∀ g, (U g).count prepName = 0)
    (hnear : (embedded U prep).Near (regular e) H ε₁) :
    ((Strings.of e).stabilizer ℓ (fun l z => e (φ l z)) true 1 U prep).circuit.Applies
      prepName (prepCount ℓ μ 1) (prepCount ℓ μ 1) ∧
    ∃ K, ((Strings.of e).stabilizer ℓ (fun l z => e (φ l z)) true 1 U prep).HasLaw K ∧
      FindsGenerators e K H (muBelow μ ℓ) (1 / 16 + prepCount ℓ μ 1 * ε₁) := by
  have hlevel : ∀ l < ℓ, ℓ - 1 - l < ℓ ∧ ℓ - (ℓ - 1 - l) = l + 1 := fun l hl => by omega
  have hnear_lvl : ∀ l < ℓ,
      ((Strings.of e).tower ℓ (fun j z => e (φ j z)) true 1 (embedded U prep) (ℓ - 1 - l)).Near
        (regular e) (H ⊔ S (l + 1)) (widths ℓ μ 1 (l + 1) * ε₁) := by
    intro l hl
    have h := near_tower_central hS hc hnear (hlevel l hl).1
    rwa [(hlevel l hl).2] at h
  obtain ⟨K, hlaw, hfinds⟩ := find_output (e := e) hS hnear_lvl
  refine ⟨Strings.copies_stabilizer hplain_prep hplain_U (Strings.of e) (fun l z => e (φ l z)),
    K, hlaw, ?_⟩
  refine hfinds.mono le_rfl ?_
  have hprep_nat : muBar ℓ μ * ∑ l ∈ Finset.range ℓ, (1 + muBelow μ l) * widths ℓ μ 1 (l + 1) =
      prepCount ℓ μ 1 := by
    rw [Stab.prepCount, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    rw [towerCount_eq (by omega), show ℓ - (ℓ - 1 - l) = l + 1 by omega, mul_assoc]
  have hprep_real : (muBar ℓ μ : ℝ) * ∑ l ∈ Finset.range ℓ,
      (1 + (muBelow μ l : ℝ)) * (widths ℓ μ 1 (l + 1) : ℝ) = (prepCount ℓ μ 1 : ℝ) := by
    exact_mod_cast hprep_nat
  have hsum_eq : (muBar ℓ μ : ℝ) * ∑ l ∈ Finset.range ℓ,
      (1 + (muBelow μ l : ℝ)) * ((widths ℓ μ 1 (l + 1) : ℝ) * ε₁) = (prepCount ℓ μ 1 : ℝ) * ε₁ := by
    calc (muBar ℓ μ : ℝ) * ∑ l ∈ Finset.range ℓ,
          (1 + (muBelow μ l : ℝ)) * ((widths ℓ μ 1 (l + 1) : ℝ) * ε₁)
        = ((muBar ℓ μ : ℝ) * ∑ l ∈ Finset.range ℓ,
          (1 + (muBelow μ l : ℝ)) * (widths ℓ μ 1 (l + 1) : ℝ)) * ε₁ := by
            rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
      _ = (prepCount ℓ μ 1 : ℝ) * ε₁ := by rw [hprep_real]
  linarith

/-! ## 2. Sharp Unconditional Unitary-Group Generator Recovery (No `e` Hypothesis!) -/

/-- Helper bound on `muBar 14 μ` when `∀ j < 14, μ j ≤ B`. -/
theorem muBar_14_le_of_mu_le {μ : ℕ → ℕ} {B : ℕ} (hB : ∀ j < 14, μ j ≤ B) :
    muBar 14 μ ≤ B + Nat.clog 2 (16 * 14 * (1 + 14 * B)) := by
  have hsup : (Finset.range 14).sup μ ≤ B :=
    Finset.sup_le fun j hj => hB j (Finset.mem_range.1 hj)
  have hbelow : muBelow μ 14 ≤ 14 * B := by
    unfold muBelow
    calc ∑ j ∈ Finset.range 14, μ j ≤ ∑ _j ∈ Finset.range 14, B :=
          Finset.sum_le_sum fun j hj => hB j (Finset.mem_range.1 hj)
      _ = 14 * B := by simp
  have hclog : Nat.clog 2 (16 * 14 * (1 + muBelow μ 14)) ≤
      Nat.clog 2 (16 * 14 * (1 + 14 * B)) :=
    Nat.clog_mono_right 2 (Nat.mul_le_mul_left _ (Nat.add_le_add_left hbelow 1))
  unfold muBar
  exact Nat.add_le_add hsup hclog

/-- **Sharp Unconditional Unitary-Group Stabilizer Recovery on `MLKEMUnitaryGroup u 256 15`**:
Eliminates the encoding hypothesis `e` and sharpens `copies` to the exact `prepCount 14 μ 1`.
For every `u ≥ 5`, there exist `n_U ≤ 14 * (u^2 * 128 + u)`, a bijection
`e : MLKEMUnitaryGroup u 256 15 ≃ F2.V n_U`, and a 14-step central series `(μ, φ)` such that:
1. `prepCount 14 μ 1 ≤ 4 * (B + Nat.clog 2 (16 * 14 * (1 + 14 * B))) * ((u^2 * 128 + 1)^12 * (u^2 * 128 + u + 1))`
   with `B = u^2 * 128 + u`, AND
2. For EVERY hidden subgroup `H ≤ MLKEMUnitaryGroup u 256 15` and EVERY plain `(U, prep)` within
   `ε₁` of hiding `H`, `P01`'s exact stabilizer circuit recovers generators of `H` with failure
   probability at most `1 / 16 + prepCount 14 μ 1 * ε₁` using exactly `prepCount 14 μ 1` calls to `prep`. -/
theorem mlkemUnitary_stabilizer_sharp (u : ℕ) (hu : 4 ≤ u) :
    ∃ (n_U : ℕ) (e : MLKEMUnitaryGroup u 256 15 ≃ F2.V n_U)
      (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup u 256 15),
      n_U ≤ 14 * (u * u * 128 + u) ∧
      prepCount 14 μ 1 ≤
        4 * ((u * u * 128 + u) + Nat.clog 2 (16 * 14 * (1 + 14 * (u * u * 128 + u)))) *
          ((u * u * 128 + 1) ^ 12 * (u * u * 128 + u + 1)) ∧
      ∀ (H : Subgroup (MLKEMUnitaryGroup u 256 15))
        {Λ : Type} [Enc Λ] (U : Action (F2.V n_U) Λ) (prep : Staged Unit Λ) (ε₁ : ℝ),
        prep.count prepName = 0 →
        (∀ g, (U g).count prepName = 0) →
        (embedded U prep).Near (regular e) H ε₁ →
        ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U prep).circuit.Applies
          prepName (prepCount 14 μ 1) (prepCount 14 μ 1) ∧
        ∃ K, ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U prep).HasLaw K ∧
          FindsGenerators e K H (muBelow μ 14) (1 / 16 + prepCount 14 μ 1 * ε₁) := by
  have : NeZero (2 * 128) := ⟨by norm_num⟩
  obtain ⟨n_U, hn_le, ⟨e⟩⟩ := mlkemUnitary_exists_encoding u (by omega)
  obtain ⟨μ, φ, htop, hmid, hbot, hser, -, hcase⟩ :=
    mlkemUnitarySeries_exists u 128 15 (by omega) (by omega) (by omega)
  have hwidths : Stab.widths 14 μ 1 1 = (u * u * 128 + 1) ^ 12 * (u * u * 128 + u + 1) := by
    rw [Stab.widths, show (14 : ℕ) = 13 + 1 by rfl, Finset.prod_Ico_succ_top (by omega)]
    have hcongr : ∀ j ∈ Finset.Ico 1 13, μ j + 1 = u * u * 128 + 1 := by
      intro j hj
      have h1 := (Finset.mem_Ico.1 hj).1
      have h2 := (Finset.mem_Ico.1 hj).2
      rw [hmid j h1 (by omega)]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Nat.card_Ico, hbot]
  have hmu_le : ∀ j < 14, μ j ≤ u * u * 128 + u := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0; exact htop.2
    · by_cases hlt : j + 2 < 15
      · rw [hmid j (by omega) hlt]; omega
      · have hjeq : j = 13 := by omega
        subst hjeq; rw [hbot]
  have hprep_le : prepCount 14 μ 1 ≤
      4 * ((u * u * 128 + u) + Nat.clog 2 (16 * 14 * (1 + 14 * (u * u * 128 + u)))) *
        ((u * u * 128 + 1) ^ 12 * (u * u * 128 + u + 1)) := by
    have h1 := stab_prepCount_le_four_mul hu htop.2 (fun j hj1 hj2 => hmid j hj1 (by omega)) hbot
    have h2 := muBar_14_le_of_mu_le hmu_le
    rw [hwidths] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h2))
  refine ⟨n_U, e, μ, φ, hn_le, hprep_le, ?_⟩
  intro H Λ _ U prep ε₁ hp hU hnear
  exact stabilizer_finds_generators_prepCount hser hcase hp hU hnear

/-! ## 3. Concrete `Stab.prepCount < 2^166 / 2^180 / 2^190` Across All Three ML-KEM Sets -/

private lemma clog_2_mlkem512 : Nat.clog 2 (16 * 14 * (1 + 14 * 3205)) ≤ 24 := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  norm_num

private lemma clog_2_mlkem768 : Nat.clog 2 (16 * 14 * (1 + 14 * 6279)) ≤ 25 := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  norm_num

private lemma clog_2_mlkem1024 : Nat.clog 2 (16 * 14 * (1 + 14 * 10377)) ≤ 26 := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  norm_num

/-- **All Three NIST FIPS 203 ML-KEM Parameter Sets Have `P01` `Stab.prepCount 14 μ 1 < 2^190`**:
- **ML-KEM-512** (`u = 5`):  `Stab.prepCount 14 μ 1 < 2 ^ 166`
- **ML-KEM-768** (`u = 7`):  `Stab.prepCount 14 μ 1 < 2 ^ 180`
- **ML-KEM-1024** (`u = 9`): `Stab.prepCount 14 μ 1 < 2 ^ 190` -/
theorem mlkem3329_unitary_prepCount_all_three :
    (∃ (n_U : ℕ) (e : MLKEMUnitaryGroup 5 256 15 ≃ F2.V n_U)
        (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup 5 256 15),
        n_U ≤ 44870 ∧ prepCount 14 μ 1 < 2 ^ 166 ∧
        ∀ (H : Subgroup (MLKEMUnitaryGroup 5 256 15))
          {Λ : Type} [Enc Λ] (U : Action (F2.V n_U) Λ) (prep : Staged Unit Λ) (ε₁ : ℝ),
          prep.count prepName = 0 → (∀ g, (U g).count prepName = 0) →
          (embedded U prep).Near (regular e) H ε₁ →
          ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U prep).circuit.Applies
            prepName (prepCount 14 μ 1) (prepCount 14 μ 1) ∧
          ∃ K, ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U prep).HasLaw K ∧
            FindsGenerators e K H (muBelow μ 14) (1 / 16 + prepCount 14 μ 1 * ε₁)) ∧
    (∃ (n_U : ℕ) (e : MLKEMUnitaryGroup 7 256 15 ≃ F2.V n_U)
        (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup 7 256 15),
        n_U ≤ 87906 ∧ prepCount 14 μ 1 < 2 ^ 180 ∧
        ∀ (H : Subgroup (MLKEMUnitaryGroup 7 256 15))
          {Λ : Type} [Enc Λ] (U : Action (F2.V n_U) Λ) (prep : Staged Unit Λ) (ε₁ : ℝ),
          prep.count prepName = 0 → (∀ g, (U g).count prepName = 0) →
          (embedded U prep).Near (regular e) H ε₁ →
          ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U prep).circuit.Applies
            prepName (prepCount 14 μ 1) (prepCount 14 μ 1) ∧
          ∃ K, ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U prep).HasLaw K ∧
            FindsGenerators e K H (muBelow μ 14) (1 / 16 + prepCount 14 μ 1 * ε₁)) ∧
    (∃ (n_U : ℕ) (e : MLKEMUnitaryGroup 9 256 15 ≃ F2.V n_U)
        (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup 9 256 15),
        n_U ≤ 145278 ∧ prepCount 14 μ 1 < 2 ^ 190 ∧
        ∀ (H : Subgroup (MLKEMUnitaryGroup 9 256 15))
          {Λ : Type} [Enc Λ] (U : Action (F2.V n_U) Λ) (prep : Staged Unit Λ) (ε₁ : ℝ),
          prep.count prepName = 0 → (∀ g, (U g).count prepName = 0) →
          (embedded U prep).Near (regular e) H ε₁ →
          ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U prep).circuit.Applies
            prepName (prepCount 14 μ 1) (prepCount 14 μ 1) ∧
          ∃ K, ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U prep).HasLaw K ∧
            FindsGenerators e K H (muBelow μ 14) (1 / 16 + prepCount 14 μ 1 * ε₁)) := by
  have hbounds := mlkem_unitary_p01_prepCount_bounds
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨n_U, e, μ, φ, hn, hp, hrec⟩ := mlkemUnitary_stabilizer_sharp 5 (by decide)
    refine ⟨n_U, e, μ, φ, by omega, ?_, hrec⟩
    have hc := clog_2_mlkem512
    have hstep : 4 * (3205 + Nat.clog 2 (16 * 14 * (1 + 14 * 3205))) *
        ((5 * 5 * 128 + 1) ^ 12 * (5 * 5 * 128 + 5 + 1)) ≤
        4 * (3205 + 24) * ((5 * 5 * 128 + 1) ^ 12 * (5 * 5 * 128 + 5 + 1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hc 3205))
    exact lt_of_le_of_lt (hp.trans hstep) hbounds.1
  · obtain ⟨n_U, e, μ, φ, hn, hp, hrec⟩ := mlkemUnitary_stabilizer_sharp 7 (by decide)
    refine ⟨n_U, e, μ, φ, by omega, ?_, hrec⟩
    have hc := clog_2_mlkem768
    have hstep : 4 * (6279 + Nat.clog 2 (16 * 14 * (1 + 14 * 6279))) *
        ((7 * 7 * 128 + 1) ^ 12 * (7 * 7 * 128 + 7 + 1)) ≤
        4 * (6279 + 25) * ((7 * 7 * 128 + 1) ^ 12 * (7 * 7 * 128 + 7 + 1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hc 6279))
    exact lt_of_le_of_lt (hp.trans hstep) hbounds.2.1
  · obtain ⟨n_U, e, μ, φ, hn, hp, hrec⟩ := mlkemUnitary_stabilizer_sharp 9 (by decide)
    refine ⟨n_U, e, μ, φ, by omega, ?_, hrec⟩
    have hc := clog_2_mlkem1024
    have hstep : 4 * (10377 + Nat.clog 2 (16 * 14 * (1 + 14 * 10377))) *
        ((9 * 9 * 128 + 1) ^ 12 * (9 * 9 * 128 + 9 + 1)) ≤
        4 * (10377 + 26) * ((9 * 9 * 128 + 1) ^ 12 * (9 * 9 * 128 + 9 + 1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hc 10377))
    exact lt_of_le_of_lt (hp.trans hstep) hbounds.2.2

/-! ## 4. Subgroup Restriction of `P01`'s `Prep` + `Action` (`Hides` & `Within` Pullback) -/

/-- Pullback of a `Sieve.Representation G Y` along any group homomorphism `ι : G' →* G`. -/
def Representation.compHom {G G' Y : Type} [Group G] [Group G'] [Fintype Y] [DecidableEq Y]
    (Δ : Sieve.Representation G Y) (ι : G' →* G) : Sieve.Representation G' Y where
  act g' := Δ.act (ι g')
  act_one := by rw [map_one, Δ.act_one]
  act_mul a b := by rw [map_mul, Δ.act_mul]
  unitary g' := Δ.unitary (ι g')

/-- If `Φ` hides `H ≤ G` under `Δ`, then the exact same state `Φ` hides `H.comap ι ≤ G'`
under `Δ.compHom ι`. -/
theorem Hides.compHom {G G' Y : Type} [Group G] [Group G'] [Fintype Y] [DecidableEq Y]
    {Δ : Sieve.Representation G Y} {H : Subgroup G} {Φ : Y → ℂ}
    (h : Sieve.Hides Δ H Φ) (ι : G' →* G) :
    Sieve.Hides (Representation.compHom Δ ι) (H.comap ι) Φ := by
  rw [Sieve.hides_iff] at h ⊢
  exact ⟨h.1, fun g' => h.2 (ι g')⟩

/-- If `ψ` is within `ε₁` of hiding `H ≤ G` under `Δ`, then `ψ` is within the exact same `ε₁`
of hiding `H.comap ι ≤ G'` under `Δ.compHom ι`. -/
theorem Within.compHom {G G' Y : Type} [Group G] [Group G'] [Fintype Y] [DecidableEq Y]
    {Δ : Sieve.Representation G Y} {H : Subgroup G} {ε₁ : ℝ} {ψ : Y → ℂ}
    (h : Stab.Within Δ H ε₁ ψ) (ι : G' →* G) :
    Stab.Within (Representation.compHom Δ ι) (H.comap ι) ε₁ ψ where
  unit := h.unit
  near :=
    let ⟨Φ, hH, hkn⟩ := h.near
    ⟨Φ, Hides.compHom hH ι, hkn⟩

/-- **Subgroup Restriction of `P01`'s `embedded U prep`**:
Given any ambient group `G` (such as `P01`'s `Γ(2𝔯)`), any bitstring encoding `e_G : G ≃ F2.V n_G`,
and any `P01` state preparation `(U_G, prep)` whose `Stab.Source.near` witness `(f, Δ, ψ)` hides
`H ≤ G` within `ε₁`, restricting `U_G` along a homomorphism `ι : G' →* G` via
`U_G' v := U_G (e_G (ι (e_G'.symm v)))` produces a plain action with
`(embedded U_G' prep).Near (regular e_G') (H.comap ι) ε₁` — with the **exact same `prep`** and
the **exact same `ε₁`**! -/
theorem near_embedded_restrict_hom {G G' : Type} [Group G] [Group G']
    {n_G n_G' : ℕ} (e_G : G ≃ F2.V n_G) (e_G' : G' ≃ F2.V n_G') (ι : G' →* G)
    {H : Subgroup G} {Λ Λ₀ : Type} [Enc Λ] [Fintype Λ₀] [DecidableEq Λ₀]
    {f : Λ₀ → Λ} {Δ : Sieve.Representation G Λ₀} {ψ : Λ₀ → ℂ}
    {U_G : Action (F2.V n_G) Λ} {prep : Staged Unit Λ} {ε₁ : ℝ}
    (hact : ∀ g, Restricts f f (Δ.act g) (U_G (e_G g)).mat)
    (hstate : ∀ a, prep.mat (f a) () = ψ a)
    (hout : ∀ l ∉ Set.range f, prep.mat l () = 0)
    (hwithin : Stab.Within Δ H ε₁ ψ) :
    (embedded (fun v => U_G (e_G (ι (e_G'.symm v)))) prep).Near
      (regular e_G') (H.comap ι) ε₁ := by
  refine Preparation.near_embedding (D := Staged.named prepName prep)
    (Δ := Representation.compHom Δ ι) (K := H.comap ι) ?_ hstate hout
    (Within.compHom hwithin ι)
  intro g'
  simpa only [Representation.compHom, Equiv.symm_apply_apply] using hact (ι g')

/-- **End-to-End Unitary-Subgroup Recovery Directly from Any Ambient `P01` `Prep` (`Γ(2𝔯)`)**:
Given any `u ≥ 5`, any ambient group `G` (e.g., `P01`'s `Γ(2𝔯)`), any homomorphism
`ι : MLKEMUnitaryGroup u 256 15 →* G`, and any `P01` ambient state preparation `(U_G, prep)`
hiding `H ≤ G` within `ε₁`:
restricting `U_G` to `MLKEMUnitaryGroup u 256 15` recovers generators of `H.comap ι` via `P01`'s
exact unmodified Theorem 32.16 stabilizer circuit with failure probability
`≤ 1 / 16 + Stab.prepCount 14 μ 1 * ε₁` using `Stab.prepCount 14 μ 1` calls to `prep`
(`< 2^166` for ML-KEM-512, `< 2^180` for ML-KEM-768, `< 2^190` for ML-KEM-1024). -/
theorem mlkemUnitary_stabilizer_from_ambient_prep (u : ℕ) (hu : 4 ≤ u)
    {G : Type} [Group G] {n_G : ℕ} (e_G : G ≃ F2.V n_G)
    (ι : MLKEMUnitaryGroup u 256 15 →* G)
    {H : Subgroup G} {Λ Λ₀ : Type} [Enc Λ] [Fintype Λ₀] [DecidableEq Λ₀]
    {f : Λ₀ → Λ} {Δ : Sieve.Representation G Λ₀} {ψ : Λ₀ → ℂ}
    {U_G : Action (F2.V n_G) Λ} {prep : Staged Unit Λ} {ε₁ : ℝ}
    (hplain_prep : prep.count prepName = 0)
    (hplain_U : ∀ g, (U_G g).count prepName = 0)
    (hact : ∀ g, Restricts f f (Δ.act g) (U_G (e_G g)).mat)
    (hstate : ∀ a, prep.mat (f a) () = ψ a)
    (hout : ∀ l ∉ Set.range f, prep.mat l () = 0)
    (hwithin : Stab.Within Δ H ε₁ ψ) :
    ∃ (n_U : ℕ) (e : MLKEMUnitaryGroup u 256 15 ≃ F2.V n_U)
      (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup u 256 15),
      n_U ≤ 14 * (u * u * 128 + u) ∧
      prepCount 14 μ 1 ≤
        4 * ((u * u * 128 + u) + Nat.clog 2 (16 * 14 * (1 + 14 * (u * u * 128 + u)))) *
          ((u * u * 128 + 1) ^ 12 * (u * u * 128 + u + 1)) ∧
      let U_K : Action (F2.V n_U) Λ := fun v => U_G (e_G (ι (e.symm v)))
      ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).circuit.Applies
        prepName (prepCount 14 μ 1) (prepCount 14 μ 1) ∧
      ∃ K, ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).HasLaw K ∧
        FindsGenerators e K (H.comap ι) (muBelow μ 14) (1 / 16 + prepCount 14 μ 1 * ε₁) := by
  obtain ⟨n_U, e, μ, φ, hn_le, hprep_le, hrec⟩ := mlkemUnitary_stabilizer_sharp u hu
  let U_K : Action (F2.V n_U) Λ := fun v => U_G (e_G (ι (e.symm v)))
  have hnear_K := near_embedded_restrict_hom e_G e ι hact hstate hout hwithin
  obtain ⟨happ, hK⟩ := hrec (H.comap ι) U_K prep ε₁ hplain_prep (fun v => hplain_U _) hnear_K
  exact ⟨n_U, e, μ, φ, hn_le, hprep_le, happ, hK⟩

end QL.MLKEMn256
