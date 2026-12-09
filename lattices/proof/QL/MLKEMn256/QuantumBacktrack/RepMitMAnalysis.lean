/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.QuantumBacktrack.RepMitMSpec

/-!
# Probabilistic Key-Fraction & Single-Trial Success Analysis (`GoodKey512`)

Proves the two central probabilistic theorems for our unconditional `< 2^500` ML-KEM-512 solver:

1. **`forAllButFraction_goodKey512`**:
   `Minimal.ForAllButFraction (2 ^ (-(256 : ℝ) / 2 ^ 6)) GoodKey512`
   (bad-key fraction `< 0.0616 < 1 / 16`).
2. **`prob_oneOuterTrialWords_goodKey512`**:
   For every `key` satisfying `GoodKey512 key`, drawing `18648` independent 64-bit coin words
   `w : Fin outerCoinCount → Crypto.Word` and running `oneOuterTrialWords` recovers
   `some (keySecretWords key)` with probability `≥ 1 / 48000`.
3. **`one_sub_pow_65536_le_third_48k`**: `(1 - 1 / 48000 : ℝ) ^ 65536 ≤ 1 / 3`.
-/

public section

namespace QL.MLKEMn256.QuantumBacktrack

open scoped BigOperators Classical QL.P01.ModuleLWE
open MeasureTheory ProbabilityTheory Crypto QL.Minimal QL.Minimal.MLKEMLike QL.P01 QL.MLWE QL.KEM Matrix

/-! ### Part 1: Finite Uniform Averages, Fubini over `KeyCoins`, and Numeric Constants -/

abbrev Key512 := Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ (2 ^ 8) 3329
abbrev MatA := Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)
abbrev R1Space := Fin 2 → Fin 18 → ZMod 3329
abbrev R2Space := Fin 2 → Fin 16 → ZMod 3329
abbrev RootSpace := Fin 2 → Fin 34 → ZMod 3329
abbrev DeltaSpace := Fin 2 → Fin 74 → ZMod 3329

noncomputable instance : Fintype MatA := inferInstance
local instance : MeasurableSpace DeltaSpace := ⊤
local instance : DiscreteMeasurableSpace DeltaSpace := ⟨fun _ => trivial⟩

/-- Uniform finite-set average of a real-valued function on a nonempty `Fintype`. -/
@[expose] noncomputable def avgFin {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x : α, f x) / (Fintype.card α : ℝ)

lemma avgFin_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ avgFin f :=
  div_nonneg (Finset.sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

lemma avgFin_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    avgFin (fun _ : α => c) = c := by
  unfold avgFin
  have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]

lemma avgFin_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    avgFin (fun x => f x + g x) = avgFin f + avgFin g := by
  unfold avgFin; rw [Finset.sum_add_distrib, add_div]

lemma avgFin_mul_const {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    avgFin (fun x => c * f x) = c * avgFin f := by
  unfold avgFin; rw [← Finset.mul_sum, mul_div_assoc]

lemma avgFin_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    avgFin f ≤ avgFin g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

lemma avgFin_sum {α β : Type*} [Fintype α] (S : Finset β) (f : β → α → ℝ) :
    avgFin (fun x => ∑ y ∈ S, f y x) = ∑ y ∈ S, avgFin (f y) := by
  unfold avgFin; rw [Finset.sum_comm, Finset.sum_div]

lemma avgFin_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avgFin (fun a => avgFin (fun b => f a b)) = avgFin (fun b => avgFin (fun a => f a b)) := by
  unfold avgFin
  rw [← Finset.sum_div, Finset.sum_comm, ← Finset.sum_div, div_right_comm]

lemma avgFin_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    avgFin (fun a => f (e a)) = avgFin f := by
  unfold avgFin
  rw [Fintype.card_congr e, Fintype.sum_equiv e _ _ fun _ => rfl]

lemma avgFin_prod_if {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) [DecidablePred P] (f : α → β → ℝ) :
    avgFin (fun p : α × β => if P p.1 then f p.1 p.2 else 0) =
    avgFin (fun a : α => if P a then avgFin (fun b : β => f a b) else 0) := by
  unfold avgFin
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← div_div, div_right_comm, Finset.sum_div]
  refine congrArg (· / (Fintype.card α : ℝ)) ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : P a <;> simp [h]

lemma avgFin_prod_mul {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : β → ℝ) :
    avgFin (fun p : α × β => f p.1 * g p.2) = avgFin f * avgFin g := by
  unfold avgFin
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]
  congr 1
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

lemma avgFin_prod_ind {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q] :
    avgFin (fun p : α × β => if P p.1 ∧ Q p.2 then (1 : ℝ) else 0) =
    avgFin (fun a => if P a then (1 : ℝ) else 0) * avgFin (fun b => if Q b then (1 : ℝ) else 0) := by
  rw [← avgFin_prod_mul]
  congr 1; funext p
  by_cases h1 : P p.1 <;> by_cases h2 : Q p.2 <;> simp [h1, h2]

lemma avgFin_pi_forall_not {m : ℕ} {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop) :
    avgFin (fun f : Fin m → α => if ∀ i, ¬P (f i) then (1 : ℝ) else 0) =
    (1 - avgFin (fun a => if P a then (1 : ℝ) else 0)) ^ m := by
  have h1 : ∀ f : Fin m → α,
      (if ∀ i, ¬P (f i) then (1 : ℝ) else 0) = ∏ i : Fin m, (if ¬P (f i) then (1 : ℝ) else 0) := by
    intro f
    by_cases h : ∀ i, ¬P (f i)
    · simp [h]
    · simp only [h, ↓reduceIte]
      push Not at h
      obtain ⟨i0, hi0⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])).symm
  have h2 : avgFin (fun a : α => if ¬P a then (1 : ℝ) else 0) =
      1 - avgFin (fun a : α => if P a then (1 : ℝ) else 0) := by
    have hsum : avgFin (fun a : α => if P a then (1 : ℝ) else 0) +
        avgFin (fun a : α => if ¬P a then (1 : ℝ) else 0) = 1 := by
      rw [← avgFin_add]
      have hpt : ∀ a : α, (if P a then (1 : ℝ) else 0) + (if ¬P a then (1 : ℝ) else 0) = 1 := by
        intro a; by_cases h : P a <;> simp [h]
      simp_rw [hpt]; exact avgFin_const 1
    linarith
  rw [← h2]
  unfold avgFin
  simp_rw [h1]
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow]
  congr 1
  rw [← Fintype.prod_sum (fun (_ : Fin m) (a : α) => if ¬P a then (1 : ℝ) else 0)]
  simp

/-- Polymorphic Paley-Zygmund lower bound for the image size of a finite map `f : α → β`:
`G.card^2 ≤ |{b : β | ∃ a ∈ G, f a = b}| * (G.card + |{(a₁, a₂) ∈ G × G | a₁ ≠ a₂ ∧ f a₁ = f a₂}|)`. -/
private lemma paley_zygmund_map {α β : Type*} [Fintype β] (G : Finset α) (f : α → β) :
    (G.card : ℝ) ^ 2 ≤
      ((Finset.univ.filter fun b : β => ∃ a ∈ G, f a = b).card : ℝ) *
      ((G.card : ℝ) + (((G ×ˢ G).filter fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2).card : ℝ)) := by
  let N (b : β) : ℝ := ((G.filter fun a => f a = b).card : ℝ)
  have hsum : ∑ b : β, N b = (G.card : ℝ) := by
    have hnat : ∑ b : β, (G.filter fun a => f a = b).card = G.card := by
      rw [← Finset.card_biUnion]
      · apply congrArg Finset.card; ext a
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, hm, _⟩ => hm, fun hm => ⟨_, hm, rfl⟩⟩
      · intro b _ b' _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro a h1 h2; exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [← Nat.cast_sum]; exact_mod_cast hnat
  have hsq : ∑ b : β, (N b) ^ 2 ≤
      (G.card : ℝ) + (((G ×ˢ G).filter fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2).card : ℝ) := by
    have hnat : ∑ b : β, ((G.filter fun a => f a = b).card) ^ 2 ≤
        G.card + ((G ×ˢ G).filter fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2).card := by
      have h1 : ∀ b : β, ((G.filter fun a => f a = b).card) ^ 2 =
          ((G ×ˢ G).filter fun p => f p.1 = b ∧ f p.2 = b).card := by
        intro b; rw [sq, ← Finset.card_product]
        apply congrArg Finset.card; ext p; simp [Finset.mem_product, Finset.mem_filter]; tauto
      rw [Finset.sum_congr rfl fun b _ => h1 b, ← Finset.card_biUnion]
      · have hsub : (Finset.univ.biUnion fun b : β => (G ×ˢ G).filter fun p => f p.1 = b ∧ f p.2 = b) ⊆
            (G.image fun a => (a, a)) ∪ ((G ×ˢ G).filter fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2) := by
          intro p hp
          obtain ⟨b, _, hpf⟩ := Finset.mem_biUnion.1 hp
          obtain ⟨hpG, he1, he2⟩ := Finset.mem_filter.1 hpf
          by_cases hpeq : p.1 = p.2
          · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨p.1, (Finset.mem_product.1 hpG).1, Prod.ext rfl hpeq⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hpG, hpeq, he1.trans he2.symm⟩)
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add Finset.card_image_le le_rfl))
      · intro b _ b' _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro p h1 h2; exact hne ((Finset.mem_filter.1 h1).2.1.symm.trans (Finset.mem_filter.1 h2).2.1)
    have hcast : ∑ b : β, ((G.filter fun a => f a = b).card : ℝ) ^ 2 =
        ((∑ b : β, ((G.filter fun a => f a = b).card) ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    rw [show (∑ b : β, (N b) ^ 2) = _ from hcast]
    exact_mod_cast hnat
  have hpz := paley_zygmund_finset (Finset.univ : Finset β) N (fun _ _ => Nat.cast_nonneg _)
  have hfilt : (Finset.univ.filter fun b : β => 0 < N b) =
      Finset.univ.filter fun b : β => ∃ a ∈ G, f a = b := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, N, Nat.cast_pos, Finset.card_pos]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2⟩,
           fun ⟨a, h1, h2⟩ => ⟨a, Finset.mem_filter.2 ⟨h1, h2⟩⟩⟩
  rw [hsum, hfilt] at hpz
  exact hpz.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))

/-- Exact identity between `(unif α).real S` and `avgFin` of the indicator of `S`. -/
lemma unif_real_eq_avgFin {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : α → Prop) [DecidablePred P] :
    (unif α).real {x | P x} = avgFin (fun x : α => if P x then (1 : ℝ) else 0) := by
  rw [unif, measureReal_def, ProbabilityTheory.uniformOn,
    ProbabilityTheory.cond_apply MeasurableSet.univ, Set.univ_inter,
    Measure.count_apply_finite _ (Set.toFinite _),
    Measure.count_apply_finite _ (Set.toFinite _)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_inv_mul, avgFin, Finset.sum_boole]
  congr 1
  · congr 2; exact congrArg Finset.card (by ext x; simp)
  · congr 1; exact congrArg Finset.card (by ext x; simp)

/-- Finite-set Markov inequality phrased directly in terms of `avgFin`! -/
lemma avgFin_markov_gt {α : Type} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 < c) :
    avgFin (fun x => if c < f x then (1 : ℝ) else 0) ≤ avgFin f / c := by
  unfold avgFin
  rw [div_div, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (mul_pos (Nat.cast_pos.2 Fintype.card_pos) hc)]
  have h1 : ∑ x : α, (if c < f x then (1 : ℝ) else 0) = ((Finset.univ.filter fun x => c < f x).card : ℝ) := by
    simp
  rw [h1]
  have hm := markov_finset_strict (Finset.univ : Finset α) f (fun x _ => hf x) hc.le
  have hpos : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hm hpos
  have hring : ((Finset.univ.filter fun x => c < f x).card : ℝ) * ((Fintype.card α : ℝ) * c) =
      c * ((Finset.univ.filter fun x => c < f x).card : ℝ) * (Fintype.card α : ℝ) := by ring
  rw [hring]; exact hmul

lemma avgFin_markov_ge {α : Type} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 < c) :
    avgFin (fun x => if c ≤ f x then (1 : ℝ) else 0) ≤ avgFin f / c := by
  unfold avgFin
  rw [div_div, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (mul_pos (Nat.cast_pos.2 Fintype.card_pos) hc)]
  have h1 : ∑ x : α, (if c ≤ f x then (1 : ℝ) else 0) = ((Finset.univ.filter fun x => c ≤ f x).card : ℝ) := by
    simp
  rw [h1]
  have hm := markov_finset (Finset.univ : Finset α) f (fun x _ => hf x) (c := c)
  have hpos : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hm hpos
  have hring : ((Finset.univ.filter fun x => c ≤ f x).card : ℝ) * ((Fintype.card α : ℝ) * c) =
      c * ((Finset.univ.filter fun x => c ≤ f x).card : ℝ) * (Fintype.card α : ℝ) := by ring
  rw [hring]; exact hmul

/-- **KeyCoins Fubini Reduction**: if for EVERY `(s, e)` satisfying `TypicalKeySE s e`,
`Pr_{A}[Q A s e] ≤ c`, then over uniform `KeyCoins`, `Pr_{key}[TypicalKeySE ∧ Q] ≤ c`! -/
lemma prob_keyCoins_of_fixed_se
    (Q : MatA → (Fin 2 → Negacyclic ℤ (2 ^ 8)) → (Fin 2 → Negacyclic ℤ (2 ^ 8)) → Prop)
    (c : ℝ) (hc : 0 ≤ c)
    (hQ : ∀ s e, TypicalKeySE s e → (unif MatA).real {A | Q A s e} ≤ c) :
    (unif Key512).real
      {key | TypicalKeySE (polys key.s) (polys key.e) ∧
             Q (matrixOf key.A) (polys key.s) (polys key.e)} ≤ c := by
  let β := (Fin 2 → Fin (2 ^ 8) → SamplerBits 3) × (Fin 2 → Fin (2 ^ 8) → SamplerBits 3)
  have : Nonempty β := ⟨(fun _ _ => ⟨fun _ => false, fun _ => false⟩, fun _ _ => ⟨fun _ => false, fun _ => false⟩)⟩
  let eA : (Fin 2 → Fin 2 → Fin (2 ^ 8) → Fin 3329) ≃ MatA :=
    Equiv.ofBijective (matrixOf (n := 2 ^ 8) (q := 3329) (m := 2) (d := 2))
      (MLWE.bijective_matOfRows.comp
        ⟨fun A B h => funext fun i => funext fun j => by
            fin_cases i <;> fin_cases j
            · exact congrFun h 0
            · exact congrFun h 1
            · exact congrFun h 2
            · exact congrFun h 3,
         fun B => ⟨fun i j => B (finProdFinEquiv (i, j)), funext fun row => by
            fin_cases row <;> rfl⟩⟩)
  let e : Key512 ≃ MatA × β :=
    ⟨fun k => (eA k.A, (k.secretBits, k.errorBits)),
     fun x => ⟨eA.symm x.1, x.2.1, x.2.2⟩,
     fun k => by cases k; simp,
     fun x => by rcases x with ⟨a, b1, b2⟩; simp⟩
  let sOf (b : β) : Fin 2 → Negacyclic ℤ (2 ^ 8) :=
    polys fun i j => centeredBinomial (b.1 i j)
  let eOf (b : β) : Fin 2 → Negacyclic ℤ (2 ^ 8) :=
    polys fun i j => centeredBinomial (b.2 i j)
  rw [unif_real_eq_avgFin]
  unfold avgFin
  have hcard_e : Fintype.card Key512 = Fintype.card (MatA × β) := Fintype.card_congr e
  have hsum_e : (∑ k : Key512, if TypicalKeySE (polys k.s) (polys k.e) ∧
      Q (matrixOf k.A) (polys k.s) (polys k.e) then (1 : ℝ) else 0) =
      ∑ x : MatA × β, if TypicalKeySE (sOf x.2) (eOf x.2) ∧ Q x.1 (sOf x.2) (eOf x.2) then (1 : ℝ) else 0 :=
    Fintype.sum_equiv e _ _ fun k => by
      have h1 : (e k).1 = matrixOf k.A := Equiv.ofBijective_apply _ _ k.A
      have h2 : sOf (e k).2 = polys k.s := rfl
      have h3 : eOf (e k).2 = polys k.e := rfl
      rw [h1, h2, h3]
  rw [hcard_e, hsum_e, Fintype.sum_prod_type_right, Fintype.card_prod, Nat.cast_mul, ← div_div, Finset.sum_div]
  have hper : ∀ b : β,
      (∑ A : MatA, if TypicalKeySE (sOf b) (eOf b) ∧ Q A (sOf b) (eOf b) then (1 : ℝ) else 0) /
        (Fintype.card MatA : ℝ) ≤ c := by
    intro b
    by_cases htyp : TypicalKeySE (sOf b) (eOf b)
    · have h1 := hQ (sOf b) (eOf b) htyp
      rw [unif_real_eq_avgFin] at h1
      simpa [avgFin, htyp] using h1
    · simp [htyp, hc]
  calc (∑ b : β, (∑ A : MatA, if TypicalKeySE (sOf b) (eOf b) ∧ Q A (sOf b) (eOf b) then (1 : ℝ) else 0) /
          (Fintype.card MatA : ℝ)) / (Fintype.card β : ℝ)
      ≤ (∑ _b : β, c) / (Fintype.card β : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ => hper b) (Nat.cast_nonneg _)
    _ = c := avgFin_const c

/-! #### Power-of-2 Symbolic Constants (Zero Big-Integer Evaluation!) -/

lemma pow_3329_4_ge : (893 : ℝ) * (2 : ℝ) ^ 37 ≤ (3329 : ℝ) ^ 4 := by norm_num

lemma pow_3329_36_ge : ((893 : ℝ) * (2 : ℝ) ^ 37) ^ 9 ≤ (3329 : ℝ) ^ 36 := by
  calc ((893 : ℝ) * (2 : ℝ) ^ 37) ^ 9 ≤ ((3329 : ℝ) ^ 4) ^ 9 :=
        pow_le_pow_left₀ (by positivity) pow_3329_4_ge 9
    _ = (3329 : ℝ) ^ 36 := by rw [← pow_mul]

lemma pow_3329_68_ge : ((893 : ℝ) * (2 : ℝ) ^ 37) ^ 17 ≤ (3329 : ℝ) ^ 68 := by
  calc ((893 : ℝ) * (2 : ℝ) ^ 37) ^ 17 ≤ ((3329 : ℝ) ^ 4) ^ 17 :=
        pow_le_pow_left₀ (by positivity) pow_3329_4_ge 17
    _ = (3329 : ℝ) ^ 68 := by rw [← pow_mul]

lemma pow_3329_104_ge : ((893 : ℝ) * (2 : ℝ) ^ 37) ^ 26 ≤ (3329 : ℝ) ^ 104 := by
  calc ((893 : ℝ) * (2 : ℝ) ^ 37) ^ 26 ≤ ((3329 : ℝ) ^ 4) ^ 26 :=
        pow_le_pow_left₀ (by positivity) pow_3329_4_ge 26
    _ = (3329 : ℝ) ^ 104 := by rw [← pow_mul]

lemma card_eLeaf32_le_real : (eLeaf32.card : ℝ) ≤ 1186 * (2 : ℝ) ^ 30 := by
  rw [card_eLeaf32_eq]; norm_num

lemma card_leaf274_le_real : (leaf274.card : ℝ) ≤ 5 * (2 : ℝ) ^ 389 := by
  exact_mod_cast card_leaf274_le_tight

/-- Bernoulli bound: `(417 / 3329) ^ 148 ≤ (3 / 2) / 2 ^ 444` (3-line proof!). -/
lemma ratio_417_3329_pow_148_le : ((417 : ℝ) / 3329) ^ 148 ≤ (3 / 2 : ℝ) / (2 : ℝ) ^ 444 := by
  have h1 : (417 : ℝ) / 3329 = (1 + (7 : ℝ) / 3329) / (2 : ℝ) ^ 3 := by norm_num
  rw [h1, div_pow, ← pow_mul, show 3 * 148 = 444 by decide]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hprod : (1 + (7 : ℝ) / 3329) ^ 148 * (1 - (7 : ℝ) / 3329) ^ 148 ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hbern : (2 / 3 : ℝ) ≤ (1 - (7 : ℝ) / 3329) ^ 148 := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(7 : ℝ) / 3329 by norm_num) 148
    have heq : (1 : ℝ) + -(7 : ℝ) / 3329 = 1 - (7 : ℝ) / 3329 := by ring
    rw [heq] at hb
    exact (by norm_num : (2 / 3 : ℝ) ≤ 1 + 148 * (-(7 : ℝ) / 3329)).trans hb
  have hmul : (1 + (7 : ℝ) / 3329) ^ 148 * (2 / 3 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hbern (by positivity)).trans hprod
  linarith

/-- Explicit symbolic upper bound on `E_{A, r1_a}[|allL2Tuples|]` under `NoLowRankCollisions`. -/
@[expose] noncomputable def eL2Bound : ℝ :=
  ((5 * (2 : ℝ) ^ 389) ^ 2 * (1186 * (2 : ℝ) ^ 30)) / ((893 * (2 : ℝ) ^ 37) ^ 9) +
  ((5 * (2 : ℝ) ^ 389) ^ 4 * (1186 * (2 : ℝ) ^ 30) ^ 2) / ((893 * (2 : ℝ) ^ 37) ^ 26)

lemma eL2Bound_pos : 0 < eL2Bound := by unfold eL2Bound; positivity

/-- Numeric Lemma 1: `leaf274 / 3329^36 ≤ 1 / 10^8`. -/
lemma num_tbl1_bad_le : (leaf274.card : ℝ) / (3329 : ℝ) ^ 36 ≤ (1 : ℝ) / 100000000 := by
  have h1 : (leaf274.card : ℝ) / (3329 : ℝ) ^ 36 ≤ (5 * (2 : ℝ) ^ 389) / ((893 * (2 : ℝ) ^ 37) ^ 9) :=
    div_le_div₀ (by positivity) card_leaf274_le_real (by positivity) pow_3329_36_ge
  refine h1.trans ?_
  rw [mul_pow, ← pow_mul, show 37 * 9 = 333 by decide,
    show (2 : ℝ) ^ 389 = (2 : ℝ) ^ 56 * (2 : ℝ) ^ 333 by rw [← pow_add, show 56 + 333 = 389 by decide]]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsmall : (5 * (2 : ℝ) ^ 56) * 100000000 ≤ (893 : ℝ) ^ 9 := by norm_num
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 333 := by positivity
  nlinarith

/-- Numeric Lemma 2: `2 * leaf274^2 / (3329^36 * Cap1) ≤ 66 / 100000`. -/
lemma num_L1_over_le :
    2 * ((leaf274.card : ℝ) ^ 2 / ((3329 : ℝ) ^ 36 * (paramCap1 : ℝ))) ≤ (66 : ℝ) / 100000 := by
  have h1 : 2 * ((leaf274.card : ℝ) ^ 2 / ((3329 : ℝ) ^ 36 * (paramCap1 : ℝ))) ≤
      2 * ((5 * (2 : ℝ) ^ 389) ^ 2 / (((893 * (2 : ℝ) ^ 37) ^ 9) * (2 : ℝ) ^ 373)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine div_le_div₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) card_leaf274_le_real 2)
      (by positivity) ?_
    rw [paramCap1]; push_cast
    exact mul_le_mul_of_nonneg_right pow_3329_36_ge (by positivity)
  refine h1.trans ?_
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 389 * 2 = 778 by decide, show 37 * 9 = 333 by decide]
  rw [show (2 : ℝ) ^ 778 = (2 : ℝ) ^ 72 * (2 : ℝ) ^ 706 by rw [← pow_add, show 72 + 706 = 778 by decide],
    show (893 : ℝ) ^ 9 * (2 : ℝ) ^ 333 * (2 : ℝ) ^ 373 = (893 : ℝ) ^ 9 * (2 : ℝ) ^ 706 by
      rw [mul_assoc, ← pow_add, show 333 + 373 = 706 by decide]]
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have hsmall : 2 * (5 ^ 2 * (2 : ℝ) ^ 72) * 100000 ≤ 66 * (893 : ℝ) ^ 9 := by norm_num
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 706 := by positivity
  nlinarith

/-- Numeric Lemma 3: `(1 + leaf274^2 * eLeaf32 / 3329^68) / K2 ≤ 1 / 1000000`. -/
lemma num_B2_over_le :
    (1 + (leaf274.card : ℝ) ^ 2 * (eLeaf32.card : ℝ) / (3329 : ℝ) ^ 68) / (paramK2 : ℝ) ≤
      (1 : ℝ) / 1000000 := by
  have h1 : (leaf274.card : ℝ) ^ 2 * (eLeaf32.card : ℝ) / (3329 : ℝ) ^ 68 ≤
      (5 * (2 : ℝ) ^ 389) ^ 2 * (1186 * (2 : ℝ) ^ 30) / ((893 * (2 : ℝ) ^ 37) ^ 17) :=
    div_le_div₀ (by positivity)
      (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) card_leaf274_le_real 2)
        card_eLeaf32_le_real (Nat.cast_nonneg _) (by positivity))
      (by positivity) pow_3329_68_ge
  have h2 : (5 * (2 : ℝ) ^ 389) ^ 2 * (1186 * (2 : ℝ) ^ 30) / ((893 * (2 : ℝ) ^ 37) ^ 17) ≤
      (2 : ℝ) ^ 28 := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 389 * 2 = 778 by decide, show 37 * 17 = 629 by decide]
    rw [div_le_iff₀ (by positivity)]
    have hpow : (2 : ℝ) ^ 778 * (2 : ℝ) ^ 30 = (2 : ℝ) ^ 179 * (2 : ℝ) ^ 629 := by
      rw [← pow_add, ← pow_add, show 778 + 30 = 179 + 629 by decide]
    have hsmall : (5 : ℝ) ^ 2 * 1186 * (2 : ℝ) ^ 179 ≤ (2 : ℝ) ^ 28 * (893 : ℝ) ^ 17 := by norm_num
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 629 := by positivity
    calc (5 : ℝ) ^ 2 * (2 : ℝ) ^ 778 * (1186 * (2 : ℝ) ^ 30)
        = (5 : ℝ) ^ 2 * 1186 * ((2 : ℝ) ^ 778 * (2 : ℝ) ^ 30) := by ring
      _ = ((5 : ℝ) ^ 2 * 1186 * (2 : ℝ) ^ 179) * (2 : ℝ) ^ 629 := by rw [hpow]; ring
      _ ≤ ((2 : ℝ) ^ 28 * (893 : ℝ) ^ 17) * (2 : ℝ) ^ 629 := mul_le_mul_of_nonneg_right hsmall hpos
      _ = (2 : ℝ) ^ 28 * ((893 : ℝ) ^ 17 * (2 : ℝ) ^ 629) := by ring
  have hnum : (1 + (leaf274.card : ℝ) ^ 2 * (eLeaf32.card : ℝ) / (3329 : ℝ) ^ 68) ≤ 1 + (2 : ℝ) ^ 28 := by
    linarith
  have hk2_pos : (0 : ℝ) < (paramK2 : ℝ) := by rw [paramK2]; push_cast; positivity
  calc (1 + (leaf274.card : ℝ) ^ 2 * (eLeaf32.card : ℝ) / (3329 : ℝ) ^ 68) / (paramK2 : ℝ)
      ≤ (1 + (2 : ℝ) ^ 28) / (paramK2 : ℝ) := div_le_div_of_nonneg_right hnum hk2_pos.le
    _ = (1 + (2 : ℝ) ^ 28) / ((2 : ℝ) ^ 48) := by rw [paramK2]; push_cast; norm_num
    _ ≤ 1 / 1000000 := by norm_num

/-- Numeric Lemma 4: `320 * eL2Bound / (Cap2 - Cap1 * eLeaf32.card) ≤ 110 / 100000`. -/
lemma num_L2_over_le :
    320 * eL2Bound / ((paramCap2 - paramCap1 * eLeaf32.card : ℕ) : ℝ) ≤ (110 : ℝ) / 100000 := by
  have hsmall : paramCap1 * eLeaf32.card ≤ paramCap2 := by
    calc paramCap1 * eLeaf32.card
        = 2 ^ 373 * 1272699698817 := by rw [paramCap1, card_eLeaf32_eq]
      _ ≤ 2 ^ 373 * 2 ^ 74 := Nat.mul_le_mul_left _ (by norm_num)
      _ = paramCap2 := by rw [paramCap2, ← pow_add, show 373 + 74 = 447 by decide]
  have hden_ge : (2 : ℝ) ^ 446 ≤ ((paramCap2 - paramCap1 * eLeaf32.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsmall, Nat.cast_mul, paramCap2, paramCap1]; push_cast
    have h1 : (2 : ℝ) ^ 373 * (eLeaf32.card : ℝ) ≤ (2 : ℝ) ^ 446 := by
      calc (2 : ℝ) ^ 373 * (eLeaf32.card : ℝ)
          ≤ (2 : ℝ) ^ 373 * (1186 * (2 : ℝ) ^ 30) := mul_le_mul_of_nonneg_left card_eLeaf32_le_real (by positivity)
        _ = 1186 * ((2 : ℝ) ^ 373 * (2 : ℝ) ^ 30) := by ring
        _ = 1186 * (2 : ℝ) ^ 403 := by rw [← pow_add, show 373 + 30 = 403 by decide]
        _ ≤ (2 : ℝ) ^ 43 * (2 : ℝ) ^ 403 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ 446 := by rw [← pow_add, show 43 + 403 = 446 by decide]
    have h2 : (2 : ℝ) ^ 447 = 2 * (2 : ℝ) ^ 446 := by rw [pow_succ']
    linarith
  -- Actually `Cap2 - Cap1 * eLeaf32 ≥ (999/1000) * 2^447`! Let's use `(999/1000) * 2^447` so `320 * E_L2 / den ≤ 110/100000`!
  have hden_tight : (999 / 1000 : ℝ) * (2 : ℝ) ^ 447 ≤ ((paramCap2 - paramCap1 * eLeaf32.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsmall, Nat.cast_mul, paramCap2, paramCap1]; push_cast
    have h1 : (2 : ℝ) ^ 373 * (eLeaf32.card : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 447 := by
      calc (2 : ℝ) ^ 373 * (eLeaf32.card : ℝ)
          ≤ (2 : ℝ) ^ 373 * (1186 * (2 : ℝ) ^ 30) := mul_le_mul_of_nonneg_left card_eLeaf32_le_real (by positivity)
        _ = 1186 * (2 : ℝ) ^ 403 := by rw [mul_left_comm, ← pow_add, show 373 + 30 = 403 by decide]
        _ ≤ ((1 / 1000 : ℝ) * (2 : ℝ) ^ 44) * (2 : ℝ) ^ 403 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (1 / 1000 : ℝ) * (2 : ℝ) ^ 447 := by rw [mul_assoc, ← pow_add, show 44 + 403 = 447 by decide]
    linarith
  have hterm1 : ((5 * (2 : ℝ) ^ 389) ^ 2 * (1186 * (2 : ℝ) ^ 30)) / ((893 * (2 : ℝ) ^ 37) ^ 9) /
      ((2 : ℝ) ^ 447) ≤ (1 : ℝ) / 1000000000 := by
    rw [div_div, mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 389 * 2 = 778 by decide, show 37 * 9 = 333 by decide]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hL : (5 : ℝ) ^ 2 * (2 : ℝ) ^ 778 * (1186 * (2 : ℝ) ^ 30) = (5 : ℝ) ^ 2 * 1186 * ((2 : ℝ) ^ 28 * (2 : ℝ) ^ 780) := by
      have : (2 : ℝ) ^ 778 * (2 : ℝ) ^ 30 = (2 : ℝ) ^ 28 * (2 : ℝ) ^ 780 := by
        rw [← pow_add, ← pow_add, show 778 + 30 = 28 + 780 by decide]
      calc (5 : ℝ) ^ 2 * (2 : ℝ) ^ 778 * (1186 * (2 : ℝ) ^ 30)
          = (5 : ℝ) ^ 2 * 1186 * ((2 : ℝ) ^ 778 * (2 : ℝ) ^ 30) := by ring
        _ = _ := by rw [this]
    have hR : (893 : ℝ) ^ 9 * (2 : ℝ) ^ 333 * (2 : ℝ) ^ 447 = (893 : ℝ) ^ 9 * (2 : ℝ) ^ 780 := by
      rw [mul_assoc, ← pow_add, show 333 + 447 = 780 by decide]
    rw [hL, hR]
    have hsm : (5 : ℝ) ^ 2 * 1186 * (2 : ℝ) ^ 28 * 1000000000 ≤ (893 : ℝ) ^ 9 := by norm_num
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 780 := by positivity
    nlinarith
  have hterm2 : ((5 * (2 : ℝ) ^ 389) ^ 4 * (1186 * (2 : ℝ) ^ 30) ^ 2) / ((893 * (2 : ℝ) ^ 37) ^ 26) /
      ((2 : ℝ) ^ 447) ≤ (343 : ℝ) / 100000000 := by
    rw [div_div, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      show 389 * 4 = 1556 by decide, show 30 * 2 = 60 by decide, show 37 * 26 = 962 by decide]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hL : (5 : ℝ) ^ 4 * (2 : ℝ) ^ 1556 * (1186 ^ 2 * (2 : ℝ) ^ 60) =
        (5 : ℝ) ^ 4 * 1186 ^ 2 * ((2 : ℝ) ^ 207 * (2 : ℝ) ^ 1409) := by
      have : (2 : ℝ) ^ 1556 * (2 : ℝ) ^ 60 = (2 : ℝ) ^ 207 * (2 : ℝ) ^ 1409 := by
        rw [← pow_add, ← pow_add, show 1556 + 60 = 207 + 1409 by decide]
      calc (5 : ℝ) ^ 4 * (2 : ℝ) ^ 1556 * (1186 ^ 2 * (2 : ℝ) ^ 60)
          = (5 : ℝ) ^ 4 * 1186 ^ 2 * ((2 : ℝ) ^ 1556 * (2 : ℝ) ^ 60) := by ring
        _ = _ := by rw [this]
    have hR : (893 : ℝ) ^ 26 * (2 : ℝ) ^ 962 * (2 : ℝ) ^ 447 = (893 : ℝ) ^ 26 * (2 : ℝ) ^ 1409 := by
      rw [mul_assoc, ← pow_add, show 962 + 447 = 1409 by decide]
    rw [hL, hR]
    have hsm : (5 : ℝ) ^ 4 * 1186 ^ 2 * (2 : ℝ) ^ 207 * 100000000 ≤ 343 * (893 : ℝ) ^ 26 := by norm_num
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 1409 := by positivity
    nlinarith
  have hsum : eL2Bound / (2 : ℝ) ^ 447 ≤ (3431 : ℝ) / 1000000000 := by
    unfold eL2Bound; rw [add_div]; linarith
  calc 320 * eL2Bound / ((paramCap2 - paramCap1 * eLeaf32.card : ℕ) : ℝ)
      ≤ 320 * eL2Bound / ((999 / 1000 : ℝ) * (2 : ℝ) ^ 447) :=
        div_le_div_of_nonneg_left (by have := eL2Bound_pos; linarith) (by positivity) hden_tight
    _ = (320 / (999 / 1000 : ℝ)) * (eL2Bound / (2 : ℝ) ^ 447) := by ring
    _ ≤ (320 / (999 / 1000 : ℝ)) * ((3431 : ℝ) / 1000000000) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 110 / 100000 := by norm_num

/-- Numeric Lemma 5: `tbl3` foreign-collision Markov term `≤ 88 / 10000`. -/
lemma num_tbl3_over_le :
    ((paramT1 : ℝ) * ((leaf274.card : ℝ) ^ 4 * (eLeaf32.card : ℝ) ^ 2 / (3329 : ℝ) ^ 104) *
      ((417 : ℝ) / 3329) ^ 148) / (paramK3 : ℝ) / ((3 : ℝ) / 20) ≤ (88 : ℝ) / 10000 := by
  have h1 : ((leaf274.card : ℝ) ^ 4 * (eLeaf32.card : ℝ) ^ 2 / (3329 : ℝ) ^ 104) ≤
      (5 * (2 : ℝ) ^ 389) ^ 4 * (1186 * (2 : ℝ) ^ 30) ^ 2 / ((893 * (2 : ℝ) ^ 37) ^ 26) :=
    div_le_div₀ (by positivity)
      (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) card_leaf274_le_real 4)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) card_eLeaf32_le_real 2) (by positivity) (by positivity))
      (by positivity) pow_3329_104_ge
  have h2 : (5 * (2 : ℝ) ^ 389) ^ 4 * (1186 * (2 : ℝ) ^ 30) ^ 2 / ((893 * (2 : ℝ) ^ 37) ^ 26) *
      ((3 / 2 : ℝ) / (2 : ℝ) ^ 444) ≤ (412 : ℝ) / 10000000 := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      show 389 * 4 = 1556 by decide, show 30 * 2 = 60 by decide, show 37 * 26 = 962 by decide]
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have hL : (5 : ℝ) ^ 4 * (2 : ℝ) ^ 1556 * (1186 ^ 2 * (2 : ℝ) ^ 60) * (3 / 2 : ℝ) =
        (5 : ℝ) ^ 4 * 1186 ^ 2 * (3 / 2 : ℝ) * ((2 : ℝ) ^ 210 * (2 : ℝ) ^ 1406) := by
      have : (2 : ℝ) ^ 1556 * (2 : ℝ) ^ 60 = (2 : ℝ) ^ 210 * (2 : ℝ) ^ 1406 := by
        rw [← pow_add, ← pow_add, show 1556 + 60 = 210 + 1406 by decide]
      calc (5 : ℝ) ^ 4 * (2 : ℝ) ^ 1556 * (1186 ^ 2 * (2 : ℝ) ^ 60) * (3 / 2 : ℝ)
          = (5 : ℝ) ^ 4 * 1186 ^ 2 * (3 / 2 : ℝ) * ((2 : ℝ) ^ 1556 * (2 : ℝ) ^ 60) := by ring
        _ = _ := by rw [this]
    have hR : (893 : ℝ) ^ 26 * (2 : ℝ) ^ 962 * (2 : ℝ) ^ 444 = (893 : ℝ) ^ 26 * (2 : ℝ) ^ 1406 := by
      rw [mul_assoc, ← pow_add, show 962 + 444 = 1406 by decide]
    rw [hL, hR]
    have hsm : (5 : ℝ) ^ 4 * 1186 ^ 2 * (3 / 2 : ℝ) * (2 : ℝ) ^ 210 * 10000000 ≤
        412 * (893 : ℝ) ^ 26 := by norm_num
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 1406 := by positivity
    nlinarith
  have hprod : ((leaf274.card : ℝ) ^ 4 * (eLeaf32.card : ℝ) ^ 2 / (3329 : ℝ) ^ 104) *
      ((417 : ℝ) / 3329) ^ 148 ≤ (412 : ℝ) / 10000000 :=
    (mul_le_mul h1 ratio_417_3329_pow_148_le (by positivity) (by positivity)).trans h2
  rw [paramT1, paramK3]; push_cast
  calc ((256 : ℝ) * ((leaf274.card : ℝ) ^ 4 * (eLeaf32.card : ℝ) ^ 2 / (3329 : ℝ) ^ 104) *
        ((417 : ℝ) / 3329) ^ 148) / 8 / (3 / 20 : ℝ)
      = (256 / 8 / (3 / 20 : ℝ)) * (((leaf274.card : ℝ) ^ 4 * (eLeaf32.card : ℝ) ^ 2 / (3329 : ℝ) ^ 104) *
        ((417 : ℝ) / 3329) ^ 148) := by ring
    _ ≤ (256 / 8 / (3 / 20 : ℝ)) * ((412 : ℝ) / 10000000) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ 88 / 10000 := by norm_num

/-! ### Part 2: `GoodKey512` & `forAllButFraction_goodKey512` -/

/-- Mid-rank (`17 ≤ r ≤ 53`) `tbl3` collision event at `(A, δ)`. -/
@[expose] def MidRankBad (A : MatA) (δ : DeltaSpace) : Prop :=
  ∃ (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin 34 → ℤ),
    (∀ i j, |(Δs i).coefficients j| ≤ 4) ∧ (∀ i j, |Δe i j| ≤ 4) ∧
    17 ≤ secretIdealRank Δs ∧ secretIdealRank Δs ≤ 53 ∧
    projH A Δs Δe = 0 ∧
    ∀ i j, bucket8 (projRoot A Δs i j + δ i j) = bucket8 (δ i j)

/-- Combined root representation set `RootSet s e = rootReps274(H0) × rootReps274(H1) × rootRepsEMid32(EM)`. -/
@[expose] noncomputable def RootSet (s e : Fin 2 → Negacyclic ℤ (2 ^ 8)) :
    Finset (((Fin 274 → ℤ) × (Fin 274 → ℤ)) × ((Fin 274 → ℤ) × (Fin 274 → ℤ)) ×
            ((Fin 32 → ℤ) × (Fin 32 → ℤ))) :=
  rootReps274 (vecHalf 0 s e) ×ˢ rootReps274 (vecHalf 1 s e) ×ˢ rootRepsEMid32 (vecEMid s e)

abbrev RootRep :=
  ((Fin 274 → ℤ) × (Fin 274 → ℤ)) × ((Fin 274 → ℤ) × (Fin 274 → ℤ)) × ((Fin 32 → ℤ) × (Fin 32 → ℤ))

/-- Deterministic `eLeaf32 × eLeaf32` split of `em : Fin 32 → ℤ` (independent of `A`!). -/
@[expose] noncomputable def detESplit (em : Fin 32 → ℤ) : (Fin 32 → ℤ) × (Fin 32 → ℤ) :=
  letI := Classical.dec
  if h : ∃ e1 ∈ eLeaf32, ∃ e2 ∈ eLeaf32, e1 + e2 = em then
    let e1 := Classical.choose h
    let e2 := Classical.choose (Classical.choose_spec h).2
    (e1, e2)
  else (fun _ => 0, fun _ => 0)

lemma detESplit_spec {em : Fin 32 → ℤ} (h2 : ∀ i, (em i).natAbs ≤ 2) (hL1 : l1Norm em ≤ 24) :
    (detESplit em).1 ∈ eLeaf32 ∧ (detESplit em).2 ∈ eLeaf32 ∧ (detESplit em).1 + (detESplit em).2 = em := by
  have hex : ∃ e1 ∈ eLeaf32, ∃ e2 ∈ eLeaf32, e1 + e2 = em := exists_eLeaf32_split h2 hL1
  unfold detESplit
  rw [dif_pos hex]
  exact ⟨(Classical.choose_spec hex).1, (Classical.choose_spec (Classical.choose_spec hex).2).1,
    (Classical.choose_spec (Classical.choose_spec hex).2).2⟩

/-- Left/right mid-rep sets for a root representation `ρ`. -/
@[expose] noncomputable def MidL (ρ : RootRep) :
    Finset (((Fin 274 → ℤ) × (Fin 274 → ℤ)) × ((Fin 274 → ℤ) × (Fin 274 → ℤ))) :=
  midReps274 ρ.1.1 ×ˢ midReps274 ρ.2.1.1

@[expose] noncomputable def MidR (ρ : RootRep) :
    Finset (((Fin 274 → ℤ) × (Fin 274 → ℤ)) × ((Fin 274 → ℤ) × (Fin 274 → ℤ))) :=
  midReps274 ρ.1.2 ×ˢ midReps274 ρ.2.1.2

/-- Clean mid-reps (both `tbl1Unique` AND `tbl2` bucket `≤ paramK2`) for a fixed `(A, w0, w1, em)`. -/
@[expose] noncomputable def GoodMid (A : MatA) (w0 w1 : Fin 274 → ℤ) (em : Fin 32 → ℤ) :
    Finset (((Fin 274 → ℤ) × (Fin 274 → ℤ)) × ((Fin 274 → ℤ) × (Fin 274 → ℤ))) :=
  (midReps274 w0 ×ˢ midReps274 w1).filter fun π =>
    tbl1Unique A π.1.1 ∧ tbl1Unique A π.1.2 ∧
    (allTbl2Bucket A (h1L A π.1.1 + h1R A π.2.1) (h2Val A π.1.1 π.2.1 (detESplit em).1)).card ≤ paramK2

/-- Off-diagonal second-moment excess of `h1` on `midReps274 w0 × midReps274 w1`. -/
@[expose] noncomputable def Mid2Excess (A : MatA) (w0 w1 : Fin 274 → ℤ) : ℕ :=
  ((midReps274 w0 ×ˢ midReps274 w1) ×ˢ (midReps274 w0 ×ˢ midReps274 w1)).filter (fun p =>
    p.1 ≠ p.2 ∧ h1L A p.1.1.1 + h1R A p.1.2.1 = h1L A p.2.1.1 + h1R A p.2.2.1) |>.card

/-- Off-diagonal second-moment excess of `hFull` on `RootSet s e`. -/
@[expose] noncomputable def RootExcess (A : MatA) (s e : Fin 2 → Negacyclic ℤ (2 ^ 8)) : ℕ :=
  ((RootSet s e ×ˢ RootSet s e).filter fun p =>
    p.1 ≠ p.2 ∧
    hFull A p.1.1.1 p.1.2.1.1 p.1.2.2.1 = hFull A p.2.1.1 p.2.2.1.1 p.2.2.2.1).card

/-- Good-side condition on `(w0, w1, em)` under `A`. -/
@[expose] def GoodSideRep (A : MatA) (w0 w1 : Fin 274 → ℤ) (em : Fin 32 → ℤ) : Prop :=
  ((Mid2Excess A w0 w1 : ℝ) ≤ 128 * (((midReps274 w0 ×ˢ midReps274 w1).card : ℝ) ^ 2 / (3329 : ℝ) ^ 36)) ∧
  (32 * ((midReps274 w0 ×ˢ midReps274 w1).card - (GoodMid A w0 w1 em).card) ≤
    (midReps274 w0 ×ˢ midReps274 w1).card) ∧
  (avgFin (fun r1 : R1Space => ((allL2Tuples A (hFull A w0 w1 em) r1).card : ℝ)) ≤ 320 * eL2Bound)

/-- The `tbl3` high-rank foreign-collision probability over `(δ, r1L)` for a root left-side `(w0, w1, em)`. -/
@[expose] noncomputable def tbl3BadProb (A : MatA) (w0 w1 : Fin 274 → ℤ) (em : Fin 32 → ℤ) : ℝ :=
  avgFin (fun p : DeltaSpace × (Fin paramT1 → R1Space) =>
    if ¬MidRankBad A (projRoot A (sOfPair w0 w1) + p.1) ∧
       paramK3 ≤ tbl3ForeignCount A (hFull A w0 w1 em) p.1 p.2 (sOfPair w0 w1)
    then (1 : ℝ) else 0)

/-- Good root representation `ρ` under `A`: both sides satisfy `GoodSideRep`, AND the `tbl3`
high-rank foreign-collision probability across `T1 = 256` left inner trials is `≤ 3 / 20`. -/
@[expose] def GoodRootRep (A : MatA) (ρ : RootRep) : Prop :=
  GoodSideRep A ρ.1.1 ρ.2.1.1 ρ.2.2.1 ∧
  GoodSideRep A ρ.1.2 ρ.2.1.2 ρ.2.2.2 ∧
  tbl3BadProb A ρ.1.1 ρ.2.1.1 ρ.2.2.1 ≤ (3 : ℝ) / 20

/-- **The Master `GoodKey512` Event** on ML-KEM-512 `KeyCoins`:
holds for all but `< 1 / 16` of keys, and guarantees `≥ 1 / 48000` single-outer-trial recovery! -/
@[expose] def GoodKey512 (key : Key512) : Prop :=
  let A : MatA := matrixOf key.A
  let s : Fin 2 → Negacyclic ℤ (2 ^ 8) := polys key.s
  let e : Fin 2 → Negacyclic ℤ (2 ^ 8) := polys key.e
  UniqueAtBall512 A s e ∧
  TypicalKeySE s e ∧
  NoLowRankCollisions A ∧
  avgFin (fun δ : DeltaSpace => if MidRankBad A δ then (1 : ℝ) else 0) ≤ (1 : ℝ) / 16 ∧
  (RootExcess A s e : ℝ) ≤ 200 * ((RootSet s e).card : ℝ) ^ 2 / (3329 : ℝ) ^ 68 ∧
  (RootSet s e).card ≤ 5 * ((RootSet s e).filter (GoodRootRep A)).card

/-! #### Single-Event `A`-Collision Averages Under `NoLowRankCollisions` -/

private lemma avgA_h1L_eq_le {u u' : Fin 274 → ℤ}
    (hu : u ∈ leaf274) (hu' : u' ∈ leaf274) (hne : u ≠ u') :
    avgFin (fun A : MatA =>
      if NoLowRankCollisions A ∧ h1L A u = h1L A u' then (1 : ℝ) else 0) ≤
      ((3329 : ℝ) ^ 36)⁻¹ := by
  classical
  have ha := (mem_leafSet_abs.1 hu).1
  have hb := (mem_leafSet_abs.1 hu').1
  let Δs := sHalfL (u - u')
  let Δe := eHalfL18 (u - u')
  have hsub_s : ∀ i j, |(Δs i).coefficients j| ≤ 2 := by
    intro i j; unfold Δs sHalfL
    split_ifs
    · simp only [Negacyclic.coefficients_ofCoefficients, Pi.sub_apply]
      have h1 := ha ⟨j.1, by omega⟩; have h2 := hb ⟨j.1, by omega⟩
      rw [Int.abs_eq_natAbs]; omega
    · simp
  have hsub_e : ∀ i j, |Δe i j| ≤ 2 := by
    intro i j; unfold Δe eHalfL18
    split_ifs
    · simp only [Pi.sub_apply]
      have h1 := ha ⟨256 + j.1, by omega⟩; have h2 := hb ⟨256 + j.1, by omega⟩
      rw [Int.abs_eq_natAbs]; omega
    · simp
  by_cases hr : 9 ≤ secretIdealRank Δs
  · have hprob := prob_projH1_eq_zero_of_ge Δs Δe hr
    rw [unif_real_eq_avgFin] at hprob
    rw [← hprob]
    refine avgFin_mono fun A => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      have h0 : h1L A u - h1L A u' = 0 := sub_eq_zero.2 h1.2
      unfold h1L at h0
      rw [← projH1_sub, ← sHalfL_sub, show eHalfL18 u - eHalfL18 u' = eHalfL18 (u - u') by
        funext i j; unfold eHalfL18; dsimp only [Pi.sub_apply]; split_ifs <;> simp] at h0
      exact h0
    · norm_num
    · exact le_rfl
  · -- Impossible under NoLowRankCollisions!
    have hzero : ∀ A : MatA, ¬(NoLowRankCollisions A ∧ h1L A u = h1L A u') := by
      intro A ⟨hnlr, heq⟩
      have hpos := secretIdealRank_pos_of_h1L_eq ha hb hne heq
      have h0 : projH1 A Δs Δe = 0 := by
        have h0' : h1L A u - h1L A u' = 0 := sub_eq_zero.2 heq
        unfold h1L at h0'
        rw [← projH1_sub, ← sHalfL_sub, show eHalfL18 u - eHalfL18 u' = eHalfL18 (u - u') by
          funext i j; unfold eHalfL18; dsimp only [Pi.sub_apply]; split_ifs <;> simp] at h0'
        exact h0'
      exact hnlr.2 Δs Δe hsub_s hsub_e hpos (by omega) h0
    calc avgFin (fun A : MatA => if NoLowRankCollisions A ∧ h1L A u = h1L A u' then (1 : ℝ) else 0)
        = avgFin (fun _ : MatA => (0 : ℝ)) := by congr 1; funext A; simp [hzero A]
      _ = 0 := avgFin_const 0
      _ ≤ _ := by positivity

private lemma avgA_h1_pair_eq_le {u0 u1 u0' u1' : Fin 274 → ℤ}
    (hu0 : u0 ∈ leaf274) (hu1 : u1 ∈ leaf274) (hu0' : u0' ∈ leaf274) (hu1' : u1' ∈ leaf274)
    (hne : (u0, u1) ≠ (u0', u1')) :
    avgFin (fun A : MatA =>
      if NoLowRankCollisions A ∧ h1L A u0 + h1R A u1 = h1L A u0' + h1R A u1' then (1 : ℝ) else 0) ≤
      ((3329 : ℝ) ^ 36)⁻¹ := by
  classical
  have ha0 := (mem_leafSet_abs.1 hu0).1; have ha1 := (mem_leafSet_abs.1 hu1).1
  have hb0 := (mem_leafSet_abs.1 hu0').1; have hb1 := (mem_leafSet_abs.1 hu1').1
  let Δs := sOfPair (u0 - u0') (u1 - u1')
  let Δe := eHalfL18 (u0 - u0') + eHalfR18 (u1 - u1')
  have hsub_s : ∀ i j, |(Δs i).coefficients j| ≤ 2 := by
    intro i j; unfold Δs sOfPair sHalfL sHalfR
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp only [Pi.add_apply, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, add_zero,
        Negacyclic.coefficients_ofCoefficients, Pi.sub_apply]
      have h1 := ha0 ⟨j.1, by omega⟩; have h2 := hb0 ⟨j.1, by omega⟩
      rw [Int.abs_eq_natAbs]; omega
    · have hi1 : i'.succ = 1 := Fin.ext (by have := i'.2; dsimp; omega)
      rw [hi1]
      simp only [Pi.add_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, zero_add,
        Negacyclic.coefficients_ofCoefficients, Pi.sub_apply]
      have h1 := ha1 ⟨j.1, by omega⟩; have h2 := hb1 ⟨j.1, by omega⟩
      rw [Int.abs_eq_natAbs]; omega
  have hsub_e : ∀ i j, |Δe i j| ≤ 2 := by
    intro i j; unfold Δe eHalfL18 eHalfR18
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp only [Pi.add_apply, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, add_zero, Pi.sub_apply]
      have h1 := ha0 ⟨256 + j.1, by omega⟩; have h2 := hb0 ⟨256 + j.1, by omega⟩
      rw [Int.abs_eq_natAbs]; omega
    · have hi1 : i'.succ = 1 := Fin.ext (by have := i'.2; dsimp; omega)
      rw [hi1]
      simp only [Pi.add_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, zero_add, Pi.sub_apply]
      have h1 := ha1 ⟨256 + j.1, by omega⟩; have h2 := hb1 ⟨256 + j.1, by omega⟩
      rw [Int.abs_eq_natAbs]; omega
  have heq_iff : ∀ A : MatA, h1L A u0 + h1R A u1 = h1L A u0' + h1R A u1' → projH1 A Δs Δe = 0 := by
    intro A heq
    have hsub : (h1L A u0 + h1R A u1) - (h1L A u0' + h1R A u1') = 0 := sub_eq_zero.2 heq
    rw [h1L_add_h1R, h1L_add_h1R, ← projH1_sub, ← sOfPair_sub,
      show (eHalfL18 u0 + eHalfR18 u1) - (eHalfL18 u0' + eHalfR18 u1') = Δe by
        funext i j; unfold Δe eHalfL18 eHalfR18; fin_cases i <;> simp] at hsub
    exact hsub
  by_cases hr : 9 ≤ secretIdealRank Δs
  · have hprob := prob_projH1_eq_zero_of_ge Δs Δe hr
    rw [unif_real_eq_avgFin] at hprob
    rw [← hprob]
    refine avgFin_mono fun A => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (heq_iff A h1.2) h2
    · norm_num
    · exact le_rfl
  · have hzero : ∀ A : MatA, ¬(NoLowRankCollisions A ∧ h1L A u0 + h1R A u1 = h1L A u0' + h1R A u1') := by
      intro A ⟨hnlr, heq⟩
      have hpos := secretIdealRank_pos_of_h1_pair_eq (fun i => ⟨by have := ha0 i; have := hb0 i; omega,
        by have := ha1 i; have := hb1 i; omega⟩) hne heq
      exact hnlr.2 Δs Δe hsub_s hsub_e hpos (by omega) (heq_iff A heq)
    calc avgFin (fun A : MatA => if NoLowRankCollisions A ∧ h1L A u0 + h1R A u1 = h1L A u0' + h1R A u1' then (1 : ℝ) else 0)
        = avgFin (fun _ : MatA => (0 : ℝ)) := by congr 1; funext A; simp [hzero A]
      _ = 0 := avgFin_const 0
      _ ≤ _ := by positivity

private lemma avgA_hFull_eq_le {u0 u1 u0' u1' : Fin 274 → ℤ} {em em' : Fin 32 → ℤ}
    (hb : (∀ i, (u0 i - u0' i).natAbs ≤ 4 ∧ (u1 i - u1' i).natAbs ≤ 4) ∧
          (∀ j, (em j - em' j).natAbs ≤ 4))
    (hne : (u0, u1, em) ≠ (u0', u1', em')) :
    avgFin (fun A : MatA =>
      if NoLowRankCollisions A ∧ hFull A u0 u1 em = hFull A u0' u1' em' then (1 : ℝ) else 0) ≤
      ((3329 : ℝ) ^ 68)⁻¹ := by
  classical
  let Δs := sOfPair (u0 - u0') (u1 - u1')
  let Δe := e34OfTriple (u0 - u0') (u1 - u1') (em - em')
  have hsub_s : ∀ i j, |(Δs i).coefficients j| ≤ 4 := by
    intro i j; unfold Δs sOfPair sHalfL sHalfR
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp only [Pi.add_apply, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, add_zero,
        Negacyclic.coefficients_ofCoefficients, Pi.sub_apply]
      have h1 := (hb.1 ⟨j.1, by omega⟩).1; rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.2 h1
    · have hi1 : i'.succ = 1 := Fin.ext (by have := i'.2; dsimp; omega)
      rw [hi1]
      simp only [Pi.add_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, zero_add,
        Negacyclic.coefficients_ofCoefficients, Pi.sub_apply]
      have h1 := (hb.1 ⟨j.1, by omega⟩).2; rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.2 h1
  have hsub_e : ∀ i j, |Δe i j| ≤ 4 := by
    intro i j; unfold Δe e34OfTriple
    by_cases hj : j.1 < 18
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · simp only [hj, ↓reduceDIte, ↓reduceIte, Pi.sub_apply]
        have h1 := (hb.1 ⟨256 + j.1, by omega⟩).1; rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.2 h1
      · have hi1 : i'.succ = 1 := Fin.ext (by have := i'.2; dsimp; omega)
        rw [hi1]
        simp only [hj, ↓reduceDIte, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Pi.sub_apply]
        have h1 := (hb.1 ⟨256 + j.1, by omega⟩).2; rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.2 h1
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · simp only [hj, ↓reduceDIte, ↓reduceIte, Pi.sub_apply]
        have h1 := hb.2 ⟨j.1 - 18, by omega⟩; rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.2 h1
      · have hi1 : i'.succ = 1 := Fin.ext (by have := i'.2; dsimp; omega)
        rw [hi1]
        simp only [hj, ↓reduceDIte, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Pi.sub_apply]
        have h1 := hb.2 ⟨16 + (j.1 - 18), by omega⟩; rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.2 h1
  have heq_iff : ∀ A : MatA, hFull A u0 u1 em = hFull A u0' u1' em' → projH A Δs Δe = 0 := by
    intro A heq
    have hsub : hFull A u0 u1 em - hFull A u0' u1' em' = 0 := sub_eq_zero.2 heq
    rwa [← hFull_sub] at hsub
  by_cases hr : 17 ≤ secretIdealRank Δs
  · have hprob := prob_projH_eq_zero_of_ge Δs Δe hr
    rw [unif_real_eq_avgFin] at hprob
    rw [← hprob]
    refine avgFin_mono fun A => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (heq_iff A h1.2) h2
    · norm_num
    · exact le_rfl
  · have hzero : ∀ A : MatA, ¬(NoLowRankCollisions A ∧ hFull A u0 u1 em = hFull A u0' u1' em') := by
      intro A ⟨hnlr, heq⟩
      have hpos := secretIdealRank_pos_of_hFull_eq hb hne heq
      exact hnlr.1 Δs Δe hsub_s hsub_e hpos (by omega) (heq_iff A heq)
    calc avgFin (fun A : MatA => if NoLowRankCollisions A ∧ hFull A u0 u1 em = hFull A u0' u1' em' then (1 : ℝ) else 0)
        = avgFin (fun _ : MatA => (0 : ℝ)) := by congr 1; funext A; simp [hzero A]
      _ = 0 := avgFin_const 0
      _ ≤ _ := by positivity

private lemma avgA_hFull_and_bucket8_le {u0 u1 u0' u1' : Fin 274 → ℤ} {em em' : Fin 32 → ℤ}
    (hb : (∀ i, (u0 i - u0' i).natAbs ≤ 4 ∧ (u1 i - u1' i).natAbs ≤ 4) ∧
          (∀ j, (em j - em' j).natAbs ≤ 4))
    (hsne : sOfPair u0 u1 ≠ sOfPair u0' u1') (δ' : DeltaSpace) :
    avgFin (fun A : MatA =>
      if NoLowRankCollisions A ∧ ¬MidRankBad A δ' ∧
         hFull A u0 u1 em = hFull A u0' u1' em' ∧
         bucket8Vec (projRoot A (sOfPair (u0 - u0') (u1 - u1')) + δ') = bucket8Vec δ'
      then (1 : ℝ) else 0) ≤
      ((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ 148 := by
  classical
  let Δs := sOfPair (u0 - u0') (u1 - u1')
  let Δe := e34OfTriple (u0 - u0') (u1 - u1') (em - em')
  have hsub_s : ∀ i j, |(Δs i).coefficients j| ≤ 4 := by
    intro i j; unfold Δs sOfPair sHalfL sHalfR
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp only [Pi.add_apply, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, add_zero,
        Negacyclic.coefficients_ofCoefficients, Pi.sub_apply]
      have h1 := (hb.1 ⟨j.1, by omega⟩).1; rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.2 h1
    · have hi1 : i'.succ = 1 := Fin.ext (by have := i'.2; dsimp; omega)
      rw [hi1]
      simp only [Pi.add_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, zero_add,
        Negacyclic.coefficients_ofCoefficients, Pi.sub_apply]
      have h1 := (hb.1 ⟨j.1, by omega⟩).2; rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.2 h1
  have hsub_e : ∀ i j, |Δe i j| ≤ 4 := by
    intro i j; unfold Δe e34OfTriple
    by_cases hj : j.1 < 18
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · simp only [hj, ↓reduceDIte, ↓reduceIte, Pi.sub_apply]
        have h1 := (hb.1 ⟨256 + j.1, by omega⟩).1; rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.2 h1
      · have hi1 : i'.succ = 1 := Fin.ext (by have := i'.2; dsimp; omega)
        rw [hi1]
        simp only [hj, ↓reduceDIte, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Pi.sub_apply]
        have h1 := (hb.1 ⟨256 + j.1, by omega⟩).2; rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.2 h1
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · simp only [hj, ↓reduceDIte, ↓reduceIte, Pi.sub_apply]
        have h1 := hb.2 ⟨j.1 - 18, by omega⟩; rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.2 h1
      · have hi1 : i'.succ = 1 := Fin.ext (by have := i'.2; dsimp; omega)
        rw [hi1]
        simp only [hj, ↓reduceDIte, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Pi.sub_apply]
        have h1 := hb.2 ⟨16 + (j.1 - 18), by omega⟩; rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.2 h1
  have hr_pos : 1 ≤ secretIdealRank Δs := by
    by_contra h0
    have hr0 : secretIdealRank Δs = 0 := by omega
    have hred0 := secretIdealRank_eq_zero_iff.1 hr0
    apply hsne
    rw [← sub_eq_zero, ← sOfPair_sub]
    funext i; apply Negacyclic.ext; intro j
    have hc := congrArg (fun f : Fin 2 → NegacyclicMod (2 ^ 8) 3329 => (f i).coefficients j) hred0
    simp only [reduceVector, Pi.zero_apply, map_zero, Negacyclic.coefficients_reduce] at hc
    have hdvd : (3329 : ℤ) ∣ (Δs i).coefficients j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc
    have hle := hsub_s i j
    rw [Int.abs_eq_natAbs] at hle
    change (Δs i).coefficients j = (0 : Negacyclic ℤ (2 ^ 8)).coefficients j
    rw [map_zero]; simp only [Pi.zero_apply]
    omega
  have heq_iff : ∀ A : MatA, hFull A u0 u1 em = hFull A u0' u1' em' → projH A Δs Δe = 0 := by
    intro A heq
    have hsub : hFull A u0 u1 em - hFull A u0' u1' em' = 0 := sub_eq_zero.2 heq
    rwa [← hFull_sub] at hsub
  by_cases hr54 : 54 ≤ secretIdealRank Δs
  · have hprob := prob_projH_and_bucket8_le_of_ge Δs Δe δ' hr54
    rw [unif_real_eq_avgFin] at hprob
    refine le_trans ?_ hprob
    refine avgFin_mono fun A => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      refine ⟨heq_iff A h1.2.2.1, fun i j => ?_⟩
      exact congrFun (congrFun h1.2.2.2 i) j
    · norm_num
    · exact le_rfl
  · have hzero : ∀ A : MatA, ¬(NoLowRankCollisions A ∧ ¬MidRankBad A δ' ∧
        hFull A u0 u1 em = hFull A u0' u1' em' ∧
        bucket8Vec (projRoot A Δs + δ') = bucket8Vec δ') := by
      intro A ⟨hnlr, hnmr, hH, hB⟩
      by_cases hr17 : secretIdealRank Δs < 17
      · exact hnlr.1 Δs Δe hsub_s hsub_e hr_pos hr17 (heq_iff A hH)
      · exact hnmr ⟨Δs, Δe, hsub_s, hsub_e, by omega, by omega, heq_iff A hH,
          fun i j => congrFun (congrFun hB i) j⟩
    calc avgFin (fun A : MatA => if NoLowRankCollisions A ∧ ¬MidRankBad A δ' ∧
            hFull A u0 u1 em = hFull A u0' u1' em' ∧
            bucket8Vec (projRoot A Δs + δ') = bucket8Vec δ' then (1 : ℝ) else 0)
        = avgFin (fun _ : MatA => (0 : ℝ)) := by congr 1; funext A; simp [hzero A]
      _ = 0 := avgFin_const 0
      _ ≤ _ := by positivity

/-! #### The 5 Expectation Bounds Over Uniform `A` (Fixed Typical `(s, e)`) -/

/-- (1) `Pr_A[avg_δ MidRankBad A δ > 1 / 16] ≤ 16 / 10000`. -/
private lemma prob_A_midRankBad_gt :
    (unif MatA).real {A | (1 : ℝ) / 16 < avgFin (fun δ : DeltaSpace =>
      if MidRankBad A δ then (1 : ℝ) else 0)} ≤ (16 : ℝ) / 10000 := by
  classical
  rw [unif_real_eq_avgFin]
  have hmk := avgFin_markov_gt
    (fun A : MatA => avgFin (fun δ : DeltaSpace => if MidRankBad A δ then (1 : ℝ) else 0))
    (fun A => avgFin_nonneg fun δ => by split_ifs <;> norm_num) (show (0 : ℝ) < 1 / 16 by norm_num)
  refine hmk.trans ?_
  have hswap : avgFin (fun A : MatA => avgFin (fun δ : DeltaSpace => if MidRankBad A δ then (1 : ℝ) else 0)) =
      avgFin (fun δ : DeltaSpace => avgFin (fun A : MatA => if MidRankBad A δ then (1 : ℝ) else 0)) := by
    unfold avgFin
    rw [← Finset.sum_div, Finset.sum_comm, ← Finset.sum_div, div_right_comm]
  rw [hswap]
  have hper : ∀ δ : DeltaSpace,
      avgFin (fun A : MatA => if MidRankBad A δ then (1 : ℝ) else 0) ≤ (1 : ℝ) / 10000 := by
    intro δ
    rw [← unif_real_eq_avgFin]
    exact prob_exists_midRank_tbl3_collision_le δ
  have havg : avgFin (fun δ : DeltaSpace => avgFin (fun A : MatA => if MidRankBad A δ then (1 : ℝ) else 0)) ≤
      (1 : ℝ) / 10000 :=
    (avgFin_mono hper).trans_eq (avgFin_const _)
  linarith

/-- (2) `Pr_A[NoLowRankCollisions A ∧ RootExcess > 200 * |RootSet|^2 / 3329^68] ≤ 1 / 200`. -/
private lemma prob_A_rootExcess_gt {s e : Fin 2 → Negacyclic ℤ (2 ^ 8)} (htyp : TypicalKeySE s e) :
    (unif MatA).real {A | NoLowRankCollisions A ∧
      200 * ((RootSet s e).card : ℝ) ^ 2 / (3329 : ℝ) ^ 68 < (RootExcess A s e : ℝ)} ≤
      (1 : ℝ) / 200 := by
  classical
  have hR_pos : 0 < (RootSet s e).card := by
    have hge := card_combined_rootReps_ge htyp
    have hcard : (RootSet s e).card =
        (rootReps274 (vecHalf 0 s e)).card * (rootReps274 (vecHalf 1 s e)).card *
        (rootRepsEMid32 (vecEMid s e)).card := by
      unfold RootSet; rw [Finset.card_product, Finset.card_product, mul_assoc]
    have h3329 : 0 < 3329 ^ 68 := by positivity
    omega
  rw [unif_real_eq_avgFin]
  let f : MatA → ℝ := fun A => if NoLowRankCollisions A then (RootExcess A s e : ℝ) else 0
  have hle_ind : ∀ A : MatA,
      (if NoLowRankCollisions A ∧ 200 * ((RootSet s e).card : ℝ) ^ 2 / (3329 : ℝ) ^ 68 < (RootExcess A s e : ℝ)
        then (1 : ℝ) else 0) ≤
      (if 200 * ((RootSet s e).card : ℝ) ^ 2 / (3329 : ℝ) ^ 68 < f A then (1 : ℝ) else 0) := by
    intro A; unfold f
    by_cases hnlr : NoLowRankCollisions A
    · simp only [hnlr, ↓reduceIte, true_and]; exact le_rfl
    · simp only [hnlr, false_and, ↓reduceIte]; split_ifs <;> norm_num
  refine (avgFin_mono hle_ind).trans ?_
  have hc_pos : 0 < 200 * ((RootSet s e).card : ℝ) ^ 2 / (3329 : ℝ) ^ 68 := by positivity
  refine (avgFin_markov_gt f (fun A => by unfold f; split_ifs <;> positivity) hc_pos).trans ?_
  -- Bound avgFin f ≤ |RootSet|^2 / 3329^68!
  have havg_f : avgFin f ≤ ((RootSet s e).card : ℝ) ^ 2 / (3329 : ℝ) ^ 68 := by
    have hsum_eq : ∀ A : MatA, f A =
        ∑ p ∈ (RootSet s e ×ˢ RootSet s e).filter (fun p => p.1 ≠ p.2),
          if NoLowRankCollisions A ∧
            hFull A p.1.1.1 p.1.2.1.1 p.1.2.2.1 = hFull A p.2.1.1 p.2.2.1.1 p.2.2.2.1
          then (1 : ℝ) else 0 := by
      intro A; unfold f RootExcess
      by_cases hnlr : NoLowRankCollisions A
      · simp only [hnlr, ↓reduceIte, true_and]
        rw [Finset.sum_boole, Finset.filter_filter]
        congr 2; ext p; simp
      · simp only [hnlr, false_and, ↓reduceIte, Finset.sum_const_zero]
    change avgFin (fun A => f A) ≤ _
    simp_rw [hsum_eq]
    rw [avgFin_sum]
    have hper : ∀ p ∈ (RootSet s e ×ˢ RootSet s e).filter (fun p => p.1 ≠ p.2),
        avgFin (fun A : MatA => if NoLowRankCollisions A ∧
          hFull A p.1.1.1 p.1.2.1.1 p.1.2.2.1 = hFull A p.2.1.1 p.2.2.1.1 p.2.2.2.1
          then (1 : ℝ) else 0) ≤ ((3329 : ℝ) ^ 68)⁻¹ := by
      intro p hp
      obtain ⟨hprod, hne⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hprod
      have hspec10 := mem_rootReps274_spec htyp.1 (Finset.mem_product.1 hp1).1
      have hspec11 := mem_rootReps274_spec htyp.2.1 (Finset.mem_product.1 (Finset.mem_product.1 hp1).2).1
      have hspec1E := mem_rootRepsEMid32_spec htyp.2.2.1 (Finset.mem_product.1 (Finset.mem_product.1 hp1).2).2
      have hspec20 := mem_rootReps274_spec htyp.1 (Finset.mem_product.1 hp2).1
      have hspec21 := mem_rootReps274_spec htyp.2.1 (Finset.mem_product.1 (Finset.mem_product.1 hp2).2).1
      have hspec2E := mem_rootRepsEMid32_spec htyp.2.2.1 (Finset.mem_product.1 (Finset.mem_product.1 hp2).2).2
      have hne_L : (p.1.1.1, p.1.2.1.1, p.1.2.2.1) ≠ (p.2.1.1, p.2.2.1.1, p.2.2.2.1) := by
        intro heq; apply hne
        have h0L : p.1.1.1 = p.2.1.1 := (Prod.mk.inj heq).1
        have h1L : p.1.2.1.1 = p.2.2.1.1 := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hEL : p.1.2.2.1 = p.2.2.2.1 := (Prod.mk.inj (Prod.mk.inj heq).2).2
        have h0R : p.1.1.2 = p.2.1.2 := by
          have := hspec10.1.trans hspec20.1.symm; rw [h0L] at this; exact add_left_cancel this
        have h1R : p.1.2.1.2 = p.2.2.1.2 := by
          have := hspec11.1.trans hspec21.1.symm; rw [h1L] at this; exact add_left_cancel this
        have hER : p.1.2.2.2 = p.2.2.2.2 := by
          have := hspec1E.1.trans hspec2E.1.symm; rw [hEL] at this; exact add_left_cancel this
        exact Prod.ext (Prod.ext h0L h0R) (Prod.ext (Prod.ext h1L h1R) (Prod.ext hEL hER))
      have hb : (∀ i, (p.1.1.1 i - p.2.1.1 i).natAbs ≤ 4 ∧ (p.1.2.1.1 i - p.2.2.1.1 i).natAbs ≤ 4) ∧
          (∀ j, (p.1.2.2.1 j - p.2.2.2.1 j).natAbs ≤ 4) :=
        ⟨fun i => ⟨(Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hspec10.2.1.1 i) (hspec20.2.1.1 i)),
                   (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hspec11.2.1.1 i) (hspec21.2.1.1 i))⟩,
         fun j => (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hspec1E.2.1 j) (hspec2E.2.1 j))⟩
      exact avgA_hFull_eq_le hb hne_L
    calc ∑ p ∈ (RootSet s e ×ˢ RootSet s e).filter (fun p => p.1 ≠ p.2), _
        ≤ ∑ _p ∈ (RootSet s e ×ˢ RootSet s e).filter (fun p => p.1 ≠ p.2), ((3329 : ℝ) ^ 68)⁻¹ :=
          Finset.sum_le_sum hper
      _ = (((RootSet s e ×ˢ RootSet s e).filter (fun p => p.1 ≠ p.2)).card : ℝ) * ((3329 : ℝ) ^ 68)⁻¹ := by
          simp
      _ ≤ ((RootSet s e ×ˢ RootSet s e).card : ℝ) * ((3329 : ℝ) ^ 68)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = ((RootSet s e).card : ℝ) ^ 2 / (3329 : ℝ) ^ 68 := by
          rw [Finset.card_product, Nat.cast_mul, sq, div_eq_mul_inv]
  rw [div_le_iff₀ hc_pos]
  calc avgFin f ≤ ((RootSet s e).card : ℝ) ^ 2 / (3329 : ℝ) ^ 68 := havg_f
    _ = (1 / 200 : ℝ) * (200 * ((RootSet s e).card : ℝ) ^ 2 / (3329 : ℝ) ^ 68) := by ring

/-- (3) Single-side bad-rep probability over uniform `A` (under `NoLowRankCollisions`) for a fixed
balanced `(w0, w1, em)`:
`Pr_A[NoLowRankCollisions A ∧ ¬GoodSideRep A w0 w1 em] ≤ 1 / 128 + 1 / 320 + 32 * (2 / 10^8 + 1 / 10^6)`. -/
private lemma prob_A_not_goodSideRep_le
    {w0 w1 : Fin 274 → ℤ} {em : Fin 32 → ℤ}
    (hw0 : (∀ i, (w0 i).natAbs ≤ 2) ∧ 136 ≤ countAbs w0 1 ∧ 100 ≤ countAbs w0 0 ∧
           countAbs w0 2 + (countAbs w0 1 + 1) / 2 + 17 ≤ 123)
    (hw1 : (∀ i, (w1 i).natAbs ≤ 2) ∧ 136 ≤ countAbs w1 1 ∧ 100 ≤ countAbs w1 0 ∧
           countAbs w1 2 + (countAbs w1 1 + 1) / 2 + 17 ≤ 123)
    (hem : (∀ i, (em i).natAbs ≤ 2) ∧ l1Norm em ≤ 24) :
    avgFin (fun A : MatA => if NoLowRankCollisions A ∧ ¬GoodSideRep A w0 w1 em then (1 : ℝ) else 0) ≤
      (1 : ℝ) / 128 + (1 : ℝ) / 320 + 32 * (2 / 100000000 + 1 / 1000000) := by
  classical
  set M := midReps274 w0 ×ˢ midReps274 w1
  have hM_ge : 3329 ^ 36 ≤ M.card := by
    have h0 := card_midReps274_ge hw0.1 hw0.2.1 hw0.2.2.1
    have h1 := card_midReps274_ge hw1.1 hw1.2.1 hw1.2.2.1
    rw [Finset.card_product, show (3329 : ℕ) ^ 36 = 3329 ^ 18 * 3329 ^ 18 by rw [← pow_add]]
    exact Nat.mul_le_mul h0 h1
  have hM_pos : 0 < M.card := lt_of_lt_of_le (by positivity) hM_ge
  have hM_spec : ∀ π ∈ M,
      (π.1.1 + π.1.2 = w0 ∧ π.1.1 ∈ leaf274 ∧ π.1.2 ∈ leaf274) ∧
      (π.2.1 + π.2.2 = w1 ∧ π.2.1 ∈ leaf274 ∧ π.2.2 ∈ leaf274) := fun π hπ =>
    ⟨mem_midReps274_spec hw0.1 hw0.2.2.2 (Finset.mem_product.1 hπ).1,
     mem_midReps274_spec hw1.1 hw1.2.2.2 (Finset.mem_product.1 hπ).2⟩
  -- Union bound over the 3 conjuncts of `GoodSideRep`:
  have hunion : ∀ A : MatA,
      (if NoLowRankCollisions A ∧ ¬GoodSideRep A w0 w1 em then (1 : ℝ) else 0) ≤
      (if NoLowRankCollisions A ∧ 128 * ((M.card : ℝ) ^ 2 / (3329 : ℝ) ^ 36) < (Mid2Excess A w0 w1 : ℝ)
        then (1 : ℝ) else 0) +
      (if NoLowRankCollisions A ∧ (M.card : ℝ) / 32 < ((M.card - (GoodMid A w0 w1 em).card : ℕ) : ℝ)
        then (1 : ℝ) else 0) +
      (if NoLowRankCollisions A ∧ 320 * eL2Bound <
          avgFin (fun r1 : R1Space => ((allL2Tuples A (hFull A w0 w1 em) r1).card : ℝ))
        then (1 : ℝ) else 0) := by
    intro A
    have hnn : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun _ _ => by split_ifs <;> norm_num
    by_cases hnlr : NoLowRankCollisions A
    · by_cases hgood : GoodSideRep A w0 w1 em
      · simp only [hnlr, hgood, not_true_eq_false, and_false, ↓reduceIte]
        exact add_nonneg (add_nonneg (hnn _) (hnn _)) (hnn _)
      · simp only [hnlr, hgood, not_false_eq_true, and_self, ↓reduceIte, true_and]
        unfold GoodSideRep at hgood
        push Not at hgood
        by_cases h1 : 128 * ((M.card : ℝ) ^ 2 / (3329 : ℝ) ^ 36) < (Mid2Excess A w0 w1 : ℝ)
        · simp only [h1, ↓reduceIte]
          have := hnn ((M.card : ℝ) / 32 < ((M.card - (GoodMid A w0 w1 em).card : ℕ) : ℝ))
          have := hnn (320 * eL2Bound < avgFin (fun r1 : R1Space => ((allL2Tuples A (hFull A w0 w1 em) r1).card : ℝ)))
          linarith
        · by_cases h2 : M.card < 32 * (M.card - (GoodMid A w0 w1 em).card)
          · have h2R : (M.card : ℝ) / 32 < ((M.card - (GoodMid A w0 w1 em).card : ℕ) : ℝ) := by
              have : (M.card : ℝ) < 32 * ((M.card - (GoodMid A w0 w1 em).card : ℕ) : ℝ) := by exact_mod_cast h2
              linarith
            simp only [h1, h2R, ↓reduceIte]
            have := hnn (320 * eL2Bound < avgFin (fun r1 : R1Space => ((allL2Tuples A (hFull A w0 w1 em) r1).card : ℝ)))
            linarith
          · have h3 : 320 * eL2Bound <
                avgFin (fun r1 : R1Space => ((allL2Tuples A (hFull A w0 w1 em) r1).card : ℝ)) :=
              hgood (not_lt.1 h1) (not_lt.1 h2)
            simp only [h1, h3, ↓reduceIte]
            have := hnn ((M.card : ℝ) / 32 < ((M.card - (GoodMid A w0 w1 em).card : ℕ) : ℝ))
            linarith
    · simp [hnlr]
  -- Term 3a: Mid2Excess Markov ≤ 1 / 128
  have htermA : avgFin (fun A : MatA =>
      if NoLowRankCollisions A ∧ 128 * ((M.card : ℝ) ^ 2 / (3329 : ℝ) ^ 36) < (Mid2Excess A w0 w1 : ℝ)
      then (1 : ℝ) else 0) ≤ (1 : ℝ) / 128 := by
    let f : MatA → ℝ := fun A => if NoLowRankCollisions A then (Mid2Excess A w0 w1 : ℝ) else 0
    have hc : 0 < 128 * ((M.card : ℝ) ^ 2 / (3329 : ℝ) ^ 36) := by positivity
    have hle : ∀ A, (if NoLowRankCollisions A ∧ 128 * ((M.card : ℝ) ^ 2 / (3329 : ℝ) ^ 36) < (Mid2Excess A w0 w1 : ℝ)
        then (1 : ℝ) else 0) ≤ (if 128 * ((M.card : ℝ) ^ 2 / (3329 : ℝ) ^ 36) < f A then (1 : ℝ) else 0) := by
      intro A; unfold f
      by_cases hnlr : NoLowRankCollisions A
      · simp only [hnlr, ↓reduceIte, true_and]; exact le_rfl
      · simp only [hnlr, false_and, ↓reduceIte]; split_ifs <;> norm_num
    refine (avgFin_mono hle).trans ((avgFin_markov_gt f (fun A => by unfold f; split_ifs <;> positivity) hc).trans ?_)
    have havg : avgFin f ≤ (M.card : ℝ) ^ 2 / (3329 : ℝ) ^ 36 := by
      have hsum : ∀ A, f A = ∑ p ∈ (M ×ˢ M).filter (fun p => p.1 ≠ p.2),
          if NoLowRankCollisions A ∧ h1L A p.1.1.1 + h1R A p.1.2.1 = h1L A p.2.1.1 + h1R A p.2.2.1
          then (1 : ℝ) else 0 := by
        intro A; unfold f Mid2Excess
        by_cases hnlr : NoLowRankCollisions A
        · simp only [hnlr, ↓reduceIte, true_and]; rw [Finset.sum_boole, Finset.filter_filter]
        · simp only [hnlr, false_and, ↓reduceIte, Finset.sum_const_zero]
      change avgFin (fun A => f A) ≤ _
      simp_rw [hsum]; rw [avgFin_sum]
      have hper : ∀ p ∈ (M ×ˢ M).filter (fun p => p.1 ≠ p.2),
          avgFin (fun A : MatA => if NoLowRankCollisions A ∧
            h1L A p.1.1.1 + h1R A p.1.2.1 = h1L A p.2.1.1 + h1R A p.2.2.1 then (1 : ℝ) else 0) ≤
            ((3329 : ℝ) ^ 36)⁻¹ := by
        intro p hp
        obtain ⟨hpr, hne⟩ := Finset.mem_filter.1 hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hpr
        have hs1 := hM_spec p.1 hp1; have hs2 := hM_spec p.2 hp2
        have hne1 : (p.1.1.1, p.1.2.1) ≠ (p.2.1.1, p.2.2.1) := by
          intro heq; apply hne
          have ha : p.1.1.1 = p.2.1.1 := (Prod.mk.inj heq).1
          have hb : p.1.2.1 = p.2.2.1 := (Prod.mk.inj heq).2
          have ha2 : p.1.1.2 = p.2.1.2 := by
            have := hs1.1.1.trans hs2.1.1.symm; rw [ha] at this; exact add_left_cancel this
          have hb2 : p.1.2.2 = p.2.2.2 := by
            have := hs1.2.1.trans hs2.2.1.symm; rw [hb] at this; exact add_left_cancel this
          exact Prod.ext (Prod.ext ha ha2) (Prod.ext hb hb2)
        exact avgA_h1_pair_eq_le hs1.1.2.1 hs1.2.2.1 hs2.1.2.1 hs2.2.2.1 hne1
      calc ∑ p ∈ (M ×ˢ M).filter (fun p => p.1 ≠ p.2), _
          ≤ (((M ×ˢ M).filter (fun p => p.1 ≠ p.2)).card : ℝ) * ((3329 : ℝ) ^ 36)⁻¹ := by
            simpa using Finset.sum_le_sum hper
        _ ≤ ((M ×ˢ M).card : ℝ) * ((3329 : ℝ) ^ 36)⁻¹ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
        _ = (M.card : ℝ) ^ 2 / (3329 : ℝ) ^ 36 := by rw [Finset.card_product, Nat.cast_mul, sq, div_eq_mul_inv]
    rw [div_le_iff₀ hc]
    calc avgFin f ≤ (M.card : ℝ) ^ 2 / (3329 : ℝ) ^ 36 := havg
      _ = (1 / 128 : ℝ) * (128 * ((M.card : ℝ) ^ 2 / (3329 : ℝ) ^ 36)) := by ring
  -- Term 3b: GoodMid bad-fraction Markov ≤ 32 * (2 / 10^8 + 1 / 10^6)
  have htermB : avgFin (fun A : MatA =>
      if NoLowRankCollisions A ∧ (M.card : ℝ) / 32 < ((M.card - (GoodMid A w0 w1 em).card : ℕ) : ℝ)
      then (1 : ℝ) else 0) ≤ 32 * (2 / 100000000 + 1 / 1000000) := by
    let f : MatA → ℝ := fun A => if NoLowRankCollisions A then ((M.card - (GoodMid A w0 w1 em).card : ℕ) : ℝ) else 0
    have hc : 0 < (M.card : ℝ) / 32 := by positivity
    have hle : ∀ A, (if NoLowRankCollisions A ∧ (M.card : ℝ) / 32 < ((M.card - (GoodMid A w0 w1 em).card : ℕ) : ℝ)
        then (1 : ℝ) else 0) ≤ (if (M.card : ℝ) / 32 < f A then (1 : ℝ) else 0) := by
      intro A; unfold f
      by_cases hnlr : NoLowRankCollisions A
      · simp only [hnlr, ↓reduceIte, true_and]; exact le_rfl
      · simp only [hnlr, false_and, ↓reduceIte]; split_ifs <;> norm_num
    refine (avgFin_mono hle).trans ((avgFin_markov_gt f (fun A => by unfold f; split_ifs <;> positivity) hc).trans ?_)
    have hsub_card : ∀ A, ((M.card - (GoodMid A w0 w1 em).card : ℕ) : ℝ) =
        ∑ π ∈ M, if ¬(tbl1Unique A π.1.1 ∧ tbl1Unique A π.1.2 ∧
          (allTbl2Bucket A (h1L A π.1.1 + h1R A π.2.1) (h2Val A π.1.1 π.2.1 (detESplit em).1)).card ≤ paramK2)
          then (1 : ℝ) else 0 := by
      intro A
      have hpart := Finset.card_filter_add_card_filter_not (s := M)
        (p := fun π => tbl1Unique A π.1.1 ∧ tbl1Unique A π.1.2 ∧
          (allTbl2Bucket A (h1L A π.1.1 + h1R A π.2.1) (h2Val A π.1.1 π.2.1 (detESplit em).1)).card ≤ paramK2)
      have hdiff : M.card - (GoodMid A w0 w1 em).card =
          (M.filter fun π => ¬(tbl1Unique A π.1.1 ∧ tbl1Unique A π.1.2 ∧
            (allTbl2Bucket A (h1L A π.1.1 + h1R A π.2.1) (h2Val A π.1.1 π.2.1 (detESplit em).1)).card ≤ paramK2)).card := by
        have hgm : (GoodMid A w0 w1 em).card =
            (M.filter fun π => tbl1Unique A π.1.1 ∧ tbl1Unique A π.1.2 ∧
              (allTbl2Bucket A (h1L A π.1.1 + h1R A π.2.1) (h2Val A π.1.1 π.2.1 (detESplit em).1)).card ≤ paramK2).card := by
          unfold GoodMid; rfl
        rw [hgm]; omega
      rw [hdiff, Finset.sum_boole]
    have havg : avgFin f ≤ (M.card : ℝ) * (2 / 100000000 + 1 / 1000000) := by
      have hf_eq : ∀ A, f A = ∑ π ∈ M,
          if NoLowRankCollisions A ∧ ¬(tbl1Unique A π.1.1 ∧ tbl1Unique A π.1.2 ∧
            (allTbl2Bucket A (h1L A π.1.1 + h1R A π.2.1) (h2Val A π.1.1 π.2.1 (detESplit em).1)).card ≤ paramK2)
          then (1 : ℝ) else 0 := by
        intro A; unfold f
        by_cases hnlr : NoLowRankCollisions A
        · simp only [hnlr, ↓reduceIte, true_and, hsub_card A]
        · simp only [hnlr, false_and, ↓reduceIte, Finset.sum_const_zero]
      change avgFin (fun A => f A) ≤ _
      simp_rw [hf_eq]; rw [avgFin_sum]
      have hper : ∀ π ∈ M, avgFin (fun A : MatA =>
          if NoLowRankCollisions A ∧ ¬(tbl1Unique A π.1.1 ∧ tbl1Unique A π.1.2 ∧
            (allTbl2Bucket A (h1L A π.1.1 + h1R A π.2.1) (h2Val A π.1.1 π.2.1 (detESplit em).1)).card ≤ paramK2)
          then (1 : ℝ) else 0) ≤ (2 : ℝ) / 100000000 + 1 / 1000000 := by
        intro π hπ
        have hs := hM_spec π hπ
        have hesp := detESplit_spec hem.1 hem.2
        -- Union bound over ¬tbl1Unique π.1.1, ¬tbl1Unique π.1.2, and allTbl2Bucket > K2
        have hpt : ∀ A : MatA,
            (if NoLowRankCollisions A ∧ ¬(tbl1Unique A π.1.1 ∧ tbl1Unique A π.1.2 ∧
              (allTbl2Bucket A (h1L A π.1.1 + h1R A π.2.1) (h2Val A π.1.1 π.2.1 (detESplit em).1)).card ≤ paramK2)
              then (1 : ℝ) else 0) ≤
            (∑ u' ∈ leaf274.filter (· ≠ π.1.1), if NoLowRankCollisions A ∧ h1L A u' = h1L A π.1.1 then (1 : ℝ) else 0) +
            (∑ u' ∈ leaf274.filter (· ≠ π.1.2), if NoLowRankCollisions A ∧ h1L A u' = h1L A π.1.2 then (1 : ℝ) else 0) +
            (if NoLowRankCollisions A ∧
                paramK2 < (allTbl2Bucket A (h1L A π.1.1 + h1R A π.2.1) (h2Val A π.1.1 π.2.1 (detESplit em).1)).card
              then (1 : ℝ) else 0) := by
          intro A
          have hs1_nn : 0 ≤ ∑ u' ∈ leaf274.filter (· ≠ π.1.1),
              if NoLowRankCollisions A ∧ h1L A u' = h1L A π.1.1 then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have hs2_nn : 0 ≤ ∑ u' ∈ leaf274.filter (· ≠ π.1.2),
              if NoLowRankCollisions A ∧ h1L A u' = h1L A π.1.2 then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have hs3_nn : (0 : ℝ) ≤ if NoLowRankCollisions A ∧
              paramK2 < (allTbl2Bucket A (h1L A π.1.1 + h1R A π.2.1) (h2Val A π.1.1 π.2.1 (detESplit em).1)).card
              then 1 else 0 := by split_ifs <;> norm_num
          split_ifs with hbad hgt
          · linarith
          · rcases hbad with ⟨hnlr, hnot⟩
            by_cases hu1 : tbl1Unique A π.1.1
            · by_cases hu2 : tbl1Unique A π.1.2
              · exfalso; apply hgt; exact ⟨hnlr, not_le.1 fun hle => hnot ⟨hu1, hu2, hle⟩⟩
              · unfold tbl1Unique at hu2; push Not at hu2
                obtain ⟨u', hu'm, hu'eq, hu'ne⟩ := hu2
                have h1 : (1 : ℝ) ≤ ∑ u ∈ leaf274.filter (· ≠ π.1.2),
                    if NoLowRankCollisions A ∧ h1L A u = h1L A π.1.2 then (1 : ℝ) else 0 := by
                  have := Finset.single_le_sum (s := leaf274.filter (· ≠ π.1.2))
                    (f := fun u => if NoLowRankCollisions A ∧ h1L A u = h1L A π.1.2 then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_filter.2 ⟨hu'm, hu'ne⟩)
                  simpa [hnlr, hu'eq] using this
                linarith
            · unfold tbl1Unique at hu1; push Not at hu1
              obtain ⟨u', hu'm, hu'eq, hu'ne⟩ := hu1
              have h1 : (1 : ℝ) ≤ ∑ u ∈ leaf274.filter (· ≠ π.1.1),
                  if NoLowRankCollisions A ∧ h1L A u = h1L A π.1.1 then (1 : ℝ) else 0 := by
                have := Finset.single_le_sum (s := leaf274.filter (· ≠ π.1.1))
                  (f := fun u => if NoLowRankCollisions A ∧ h1L A u = h1L A π.1.1 then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_filter.2 ⟨hu'm, hu'ne⟩)
                simpa [hnlr, hu'eq] using this
              linarith
          · linarith
          · linarith
        refine (avgFin_mono hpt).trans ?_
        rw [avgFin_add, avgFin_add, avgFin_sum, avgFin_sum]
        have hu1_le : ∑ u' ∈ leaf274.filter (· ≠ π.1.1),
            avgFin (fun A : MatA => if NoLowRankCollisions A ∧ h1L A u' = h1L A π.1.1 then (1 : ℝ) else 0) ≤
            (1 : ℝ) / 100000000 := by
          have h1 := Finset.sum_le_sum fun u' hu' =>
            avgA_h1L_eq_le (Finset.mem_filter.1 hu').1 hs.1.2.1 (Finset.mem_filter.1 hu').2
          refine h1.trans ?_
          rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
          exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
            (by positivity)).trans num_tbl1_bad_le
        have hu2_le : ∑ u' ∈ leaf274.filter (· ≠ π.1.2),
            avgFin (fun A : MatA => if NoLowRankCollisions A ∧ h1L A u' = h1L A π.1.2 then (1 : ℝ) else 0) ≤
            (1 : ℝ) / 100000000 := by
          have h1 := Finset.sum_le_sum fun u' hu' =>
            avgA_h1L_eq_le (Finset.mem_filter.1 hu').1 hs.1.2.2 (Finset.mem_filter.1 hu').2
          refine h1.trans ?_
          rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
          exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
            (by positivity)).trans num_tbl1_bad_le
        -- tbl2 bucket overflow: Markov over A!
        have hb2_le : avgFin (fun A : MatA =>
            if NoLowRankCollisions A ∧
               paramK2 < (allTbl2Bucket A (h1L A π.1.1 + h1R A π.2.1) (h2Val A π.1.1 π.2.1 (detESplit em).1)).card
            then (1 : ℝ) else 0) ≤ (1 : ℝ) / 1000000 := by
          let g : MatA → ℝ := fun A => if NoLowRankCollisions A then
            ((allTbl2Bucket A (h1L A π.1.1 + h1R A π.2.1) (h2Val A π.1.1 π.2.1 (detESplit em).1)).card : ℝ) else 0
          have hgle : ∀ A, (if NoLowRankCollisions A ∧
              paramK2 < (allTbl2Bucket A (h1L A π.1.1 + h1R A π.2.1) (h2Val A π.1.1 π.2.1 (detESplit em).1)).card
              then (1 : ℝ) else 0) ≤ (if (paramK2 : ℝ) < g A then (1 : ℝ) else 0) := by
            intro A; unfold g
            by_cases hnlr : NoLowRankCollisions A
            · simp only [hnlr, ↓reduceIte, true_and, Nat.cast_lt]; exact le_rfl
            · simp only [hnlr, false_and, ↓reduceIte]; split_ifs <;> norm_num
          have hk2p : (0 : ℝ) < (paramK2 : ℝ) := by rw [paramK2]; push_cast; positivity
          refine (avgFin_mono hgle).trans
            ((avgFin_markov_gt g (fun A => by unfold g; split_ifs <;> positivity) hk2p).trans ?_)
          -- Any x ∈ allTbl2Bucket satisfies hFull A x.1.1 x.1.2 x.2 = hFull A π.1.1 π.2.1 (detESplit em).1!
          have hg_le : ∀ A, g A ≤ 1 + ∑ x ∈ ((leaf274 ×ˢ leaf274) ×ˢ eLeaf32).filter
              (· ≠ ((π.1.1, π.2.1), (detESplit em).1)),
              if NoLowRankCollisions A ∧
                hFull A x.1.1 x.1.2 x.2 = hFull A π.1.1 π.2.1 (detESplit em).1
              then (1 : ℝ) else 0 := by
            intro A; unfold g
            by_cases hnlr : NoLowRankCollisions A
            · simp only [hnlr, ↓reduceIte, true_and]
              have hsub : allTbl2Bucket A (h1L A π.1.1 + h1R A π.2.1) (h2Val A π.1.1 π.2.1 (detESplit em).1) ⊆
                  insert ((π.1.1, π.2.1), (detESplit em).1)
                    ((((leaf274 ×ˢ leaf274) ×ˢ eLeaf32).filter (· ≠ ((π.1.1, π.2.1), (detESplit em).1))).filter
                      fun x => hFull A x.1.1 x.1.2 x.2 = hFull A π.1.1 π.2.1 (detESplit em).1) := by
                intro x hx
                obtain ⟨hxp, hxh2⟩ := Finset.mem_filter.1 hx
                obtain ⟨hxl1, hxe⟩ := Finset.mem_product.1 hxp
                obtain ⟨hxuu, hxh1⟩ := Finset.mem_filter.1 hxl1
                by_cases hxeqn : x = ((π.1.1, π.2.1), (detESplit em).1)
                · exact Finset.mem_insert.2 (Or.inl hxeqn)
                · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_filter.2
                    ⟨Finset.mem_product.2 ⟨hxuu, hxe⟩, hxeqn⟩, ?_⟩)
                  rw [hFull_eq_iff]
                  have h0 := (hFull_eq_iff A π.1.1 π.2.1 (detESplit em).1
                    (hFull A π.1.1 π.2.1 (detESplit em).1)).1 rfl
                  exact ⟨hxh1.trans h0.1, hxh2.trans h0.2⟩
              have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
              rw [Finset.sum_boole]
              have hcR : ((allTbl2Bucket A (h1L A π.1.1 + h1R A π.2.1)
                  (h2Val A π.1.1 π.2.1 (detESplit em).1)).card : ℝ) ≤
                  (((((leaf274 ×ˢ leaf274) ×ˢ eLeaf32).filter (· ≠ ((π.1.1, π.2.1), (detESplit em).1))).filter
                    fun x => hFull A x.1.1 x.1.2 x.2 = hFull A π.1.1 π.2.1 (detESplit em).1).card : ℝ) + 1 := by
                exact_mod_cast hc
              linarith
            · simp only [hnlr, ↓reduceIte, false_and]
              linarith [Finset.sum_nonneg (s := ((leaf274 ×ˢ leaf274) ×ˢ eLeaf32).filter
                (· ≠ ((π.1.1, π.2.1), (detESplit em).1))) (fun _ _ => le_refl (0 : ℝ))]
          have havg_g : avgFin g ≤ 1 + (leaf274.card : ℝ) ^ 2 * (eLeaf32.card : ℝ) / (3329 : ℝ) ^ 68 := by
            refine (avgFin_mono hg_le).trans ?_
            rw [avgFin_add, avgFin_const, avgFin_sum]
            refine add_le_add le_rfl ?_
            have hper_x : ∀ x ∈ ((leaf274 ×ˢ leaf274) ×ˢ eLeaf32).filter (· ≠ ((π.1.1, π.2.1), (detESplit em).1)),
                avgFin (fun A : MatA => if NoLowRankCollisions A ∧
                  hFull A x.1.1 x.1.2 x.2 = hFull A π.1.1 π.2.1 (detESplit em).1 then (1 : ℝ) else 0) ≤
                  ((3329 : ℝ) ^ 68)⁻¹ := by
              intro x hx
              obtain ⟨hxp, hxne⟩ := Finset.mem_filter.1 hx
              obtain ⟨hxuu, hxe⟩ := Finset.mem_product.1 hxp
              obtain ⟨hxu0, hxu1⟩ := Finset.mem_product.1 hxuu
              have hne3 : (x.1.1, x.1.2, x.2) ≠ (π.1.1, π.2.1, (detESplit em).1) := fun h =>
                hxne (Prod.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
                  (Prod.mk.inj (Prod.mk.inj h).2).2)
              have hb : (∀ i, (x.1.1 i - π.1.1 i).natAbs ≤ 4 ∧ (x.1.2 i - π.2.1 i).natAbs ≤ 4) ∧
                  (∀ j, (x.2 j - (detESplit em).1 j).natAbs ≤ 4) :=
                ⟨fun i => ⟨(Int.natAbs_sub_le _ _).trans (by have := (mem_leafSet_abs.1 hxu0).1 i; have := (mem_leafSet_abs.1 hs.1.2.1).1 i; omega),
                           (Int.natAbs_sub_le _ _).trans (by have := (mem_leafSet_abs.1 hxu1).1 i; have := (mem_leafSet_abs.1 hs.2.2.1).1 i; omega)⟩,
                 fun j => (Int.natAbs_sub_le _ _).trans (by have := (mem_leafSet_abs.1 hxe).1 j; have := (mem_leafSet_abs.1 hesp.1).1 j; omega)⟩
              exact avgA_hFull_eq_le hb hne3
            calc ∑ x ∈ ((leaf274 ×ˢ leaf274) ×ˢ eLeaf32).filter _, _
                ≤ ((((leaf274 ×ˢ leaf274) ×ˢ eLeaf32).filter _).card : ℝ) * ((3329 : ℝ) ^ 68)⁻¹ := by
                  simpa using Finset.sum_le_sum hper_x
              _ ≤ (((leaf274 ×ˢ leaf274) ×ˢ eLeaf32).card : ℝ) * ((3329 : ℝ) ^ 68)⁻¹ :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
              _ = (leaf274.card : ℝ) ^ 2 * (eLeaf32.card : ℝ) / (3329 : ℝ) ^ 68 := by
                  rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul, sq, div_eq_mul_inv]
          exact (div_le_div_of_nonneg_right havg_g hk2p.le).trans num_B2_over_le
        linarith
      calc ∑ π ∈ M, _ ≤ ∑ _π ∈ M, ((2 : ℝ) / 100000000 + 1 / 1000000) := Finset.sum_le_sum hper
        _ = (M.card : ℝ) * (2 / 100000000 + 1 / 1000000) := by simp; ring
    rw [div_le_iff₀ hc]
    calc avgFin f ≤ (M.card : ℝ) * (2 / 100000000 + 1 / 1000000) := havg
      _ = 32 * (2 / 100000000 + 1 / 1000000) * ((M.card : ℝ) / 32) := by ring
  -- Term 3c: E_{r1}[|allL2Tuples|] Markov ≤ 1 / 320
  have htermC : avgFin (fun A : MatA =>
      if NoLowRankCollisions A ∧ 320 * eL2Bound <
        avgFin (fun r1 : R1Space => ((allL2Tuples A (hFull A w0 w1 em) r1).card : ℝ))
      then (1 : ℝ) else 0) ≤ (1 : ℝ) / 320 := by
    let f : MatA → ℝ := fun A => if NoLowRankCollisions A then
      avgFin (fun r1 : R1Space => ((allL2Tuples A (hFull A w0 w1 em) r1).card : ℝ)) else 0
    have hc : 0 < 320 * eL2Bound := mul_pos (by norm_num) eL2Bound_pos
    have hle : ∀ A, (if NoLowRankCollisions A ∧ 320 * eL2Bound <
        avgFin (fun r1 : R1Space => ((allL2Tuples A (hFull A w0 w1 em) r1).card : ℝ))
        then (1 : ℝ) else 0) ≤ (if 320 * eL2Bound < f A then (1 : ℝ) else 0) := by
      intro A; unfold f
      by_cases hnlr : NoLowRankCollisions A
      · simp only [hnlr, ↓reduceIte, true_and]; exact le_rfl
      · simp only [hnlr, false_and, ↓reduceIte]; split_ifs <;> norm_num
    refine (avgFin_mono hle).trans ((avgFin_markov_gt f (fun A => by
      unfold f; split_ifs; exact avgFin_nonneg fun _ => Nat.cast_nonneg _; exact le_rfl) hc).trans ?_)
    -- Key identity: for EVERY A, ∑_{r1} |allL2Tuples A (hFull A w0 w1 em) r1|
    -- = |{6-tuples τ ∈ leaf274^4 × eLeaf32^2 : hFull A (sum τ) = hFull A w0 w1 em}|!
    have hcard_R1 : (Fintype.card R1Space : ℝ) = (3329 : ℝ) ^ 36 := by
      unfold R1Space
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
      norm_num
    let U6 := (leaf274 ×ˢ leaf274) ×ˢ (leaf274 ×ˢ leaf274) ×ˢ eLeaf32 ×ˢ eLeaf32
    have hsum_r1 : ∀ A : MatA,
        (∑ r1 : R1Space, ((allL2Tuples A (hFull A w0 w1 em) r1).card : ℝ)) =
        ∑ τ ∈ U6, if hFull A (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) (τ.2.2.1 + τ.2.2.2) = hFull A w0 w1 em
          then (1 : ℝ) else 0 := by
      intro A
      have hnat : (∑ r1 : R1Space, (allL2Tuples A (hFull A w0 w1 em) r1).card) =
          (U6.filter fun τ =>
            hFull A (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) (τ.2.2.1 + τ.2.2.2) = hFull A w0 w1 em).card := by
        rw [← Finset.card_biUnion]
        · apply congrArg Finset.card; ext τ
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, allL2Tuples, allL1, U6,
            Finset.mem_filter, Finset.mem_product]
          constructor
          · rintro ⟨r1, ⟨⟨⟨h1m, h1e⟩, ⟨h2m, h2e⟩, he1, he2⟩, hh2⟩⟩
            refine ⟨⟨h1m, h2m, he1, he2⟩, ?_⟩
            rw [hFull_eq_iff]
            refine ⟨?_, ?_⟩
            · rw [h1L_add_h1R, sOfPair_add,
                show eHalfL18 (τ.1.1 + τ.2.1.1) + eHalfR18 (τ.1.2 + τ.2.1.2) =
                  (eHalfL18 τ.1.1 + eHalfR18 τ.1.2) + (eHalfL18 τ.2.1.1 + eHalfR18 τ.2.1.2) by
                  funext i j; unfold eHalfL18 eHalfR18
                  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
                  · simp
                  · rw [show i'.succ = 1 from Fin.ext (by have := i'.2; dsimp; omega)]; simp,
                projH1_add, ← h1L_add_h1R, ← h1L_add_h1R, h1e, h2e]; abel
            · rw [h2Val_add, hh2]
          · rintro ⟨⟨h1m, h2m, he1, he2⟩, hfull⟩
            obtain ⟨hsp1, hsp2⟩ := (hFull_eq_iff A _ _ _ _).1 hfull
            refine ⟨h1L A τ.1.1 + h1R A τ.1.2, ⟨⟨⟨h1m, rfl⟩, ⟨h2m, ?_⟩, he1, he2⟩, ?_⟩⟩
            · rw [h1L_add_h1R, sOfPair_add,
                show eHalfL18 (τ.1.1 + τ.2.1.1) + eHalfR18 (τ.1.2 + τ.2.1.2) =
                  (eHalfL18 τ.1.1 + eHalfR18 τ.1.2) + (eHalfL18 τ.2.1.1 + eHalfR18 τ.2.1.2) by
                  funext i j; unfold eHalfL18 eHalfR18
                  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
                  · simp
                  · rw [show i'.succ = 1 from Fin.ext (by have := i'.2; dsimp; omega)]; simp,
                projH1_add, ← h1L_add_h1R, ← h1L_add_h1R] at hsp1
              exact eq_sub_of_add_eq' hsp1
            · rwa [h2Val_add] at hsp2
        · intro r1 _ r1' _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro τ h1 h2
          have e1 := (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 h1).1).1).2
          have e2 := (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 h2).1).1).2
          exact hne (e1.symm.trans e2)
      rw [← Nat.cast_sum, hnat, Finset.sum_boole]
    -- Split U6 into U6_same (sum = (w0, w1, em), at most |leaf274|^2 * |eLeaf32|!) and U6_diff!
    let U6_same := U6.filter fun τ =>
      (τ.1.1 + τ.2.1.1, τ.1.2 + τ.2.1.2, τ.2.2.1 + τ.2.2.2) = (w0, w1, em)
    let U6_diff := U6.filter fun τ =>
      (τ.1.1 + τ.2.1.1, τ.1.2 + τ.2.1.2, τ.2.2.1 + τ.2.2.2) ≠ (w0, w1, em)
    have hsame_card : U6_same.card ≤ leaf274.card ^ 2 * eLeaf32.card := by
      have hinj : Set.InjOn (fun τ : ((Fin 274 → ℤ) × (Fin 274 → ℤ)) × ((Fin 274 → ℤ) × (Fin 274 → ℤ)) ×
          (Fin 32 → ℤ) × (Fin 32 → ℤ) => (τ.1.1, τ.1.2, τ.2.2.1)) (U6_same : Set _) := by
        intro a ha b hb heq
        dsimp only at heq
        have hae := (Finset.mem_filter.1 ha).2; have hbe := (Finset.mem_filter.1 hb).2
        have h1 : a.1.1 = b.1.1 := (Prod.mk.inj heq).1
        have h2 : a.1.2 = b.1.2 := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have h3 : a.2.2.1 = b.2.2.1 := (Prod.mk.inj (Prod.mk.inj heq).2).2
        have ha0 : a.1.1 + a.2.1.1 = w0 := (Prod.mk.inj hae).1
        have hb0 : b.1.1 + b.2.1.1 = w0 := (Prod.mk.inj hbe).1
        have ha1 : a.1.2 + a.2.1.2 = w1 := (Prod.mk.inj (Prod.mk.inj hae).2).1
        have hb1 : b.1.2 + b.2.1.2 = w1 := (Prod.mk.inj (Prod.mk.inj hbe).2).1
        have hae' : a.2.2.1 + a.2.2.2 = em := (Prod.mk.inj (Prod.mk.inj hae).2).2
        have hbe' : b.2.2.1 + b.2.2.2 = em := (Prod.mk.inj (Prod.mk.inj hbe).2).2
        have h4 : a.2.1.1 = b.2.1.1 := by have := ha0.trans hb0.symm; rw [h1] at this; exact add_left_cancel this
        have h5 : a.2.1.2 = b.2.1.2 := by have := ha1.trans hb1.symm; rw [h2] at this; exact add_left_cancel this
        have h6 : a.2.2.2 = b.2.2.2 := by have := hae'.trans hbe'.symm; rw [h3] at this; exact add_left_cancel this
        exact Prod.ext (Prod.ext h1 h2) (Prod.ext (Prod.ext h4 h5) (Prod.ext h3 h6))
      have hsub : U6_same.image (fun τ => (τ.1.1, τ.1.2, τ.2.2.1)) ⊆ leaf274 ×ˢ leaf274 ×ˢ eLeaf32 := by
        intro z hz; obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hz
        have hU := (Finset.mem_filter.1 hτ).1
        rw [Finset.mem_product, Finset.mem_product]
        exact ⟨(Finset.mem_product.1 (Finset.mem_product.1 hU).1).1,
          (Finset.mem_product.1 (Finset.mem_product.1 hU).1).2,
          (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_product.1 hU).2).2).1⟩
      calc U6_same.card = (U6_same.image fun τ => (τ.1.1, τ.1.2, τ.2.2.1)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (leaf274 ×ˢ leaf274 ×ˢ eLeaf32).card := Finset.card_le_card hsub
        _ = leaf274.card ^ 2 * eLeaf32.card := by
            rw [Finset.card_product, Finset.card_product, sq, mul_assoc]
    have havg_f : avgFin f ≤ eL2Bound := by
      have hf_le : ∀ A : MatA, f A ≤
          ((U6_same.card : ℝ) + ∑ τ ∈ U6_diff,
            if NoLowRankCollisions A ∧
              hFull A (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) (τ.2.2.1 + τ.2.2.2) = hFull A w0 w1 em
            then (1 : ℝ) else 0) / (3329 : ℝ) ^ 36 := by
        intro A; unfold f
        by_cases hnlr : NoLowRankCollisions A
        · simp only [hnlr, ↓reduceIte, true_and, avgFin, hcard_R1, hsum_r1]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [← Finset.sum_filter_add_sum_filter_not U6
            (fun τ => (τ.1.1 + τ.2.1.1, τ.1.2 + τ.2.1.2, τ.2.2.1 + τ.2.2.2) = (w0, w1, em))]
          refine add_le_add ?_ le_rfl
          calc ∑ τ ∈ U6_same, (if hFull A _ _ _ = hFull A w0 w1 em then (1 : ℝ) else 0)
              ≤ ∑ _τ ∈ U6_same, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
            _ = (U6_same.card : ℝ) := by simp
        · simp only [hnlr, ↓reduceIte, false_and]
          refine div_nonneg (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => le_rfl)) (by positivity)
      refine (avgFin_mono hf_le).trans ?_
      have hdiv_avg : ∀ (g : MatA → ℝ), avgFin (fun A => g A / (3329 : ℝ) ^ 36) = avgFin g / (3329 : ℝ) ^ 36 := by
        intro g; simp only [div_eq_mul_inv, mul_comm _ (((3329 : ℝ) ^ 36)⁻¹)]; exact avgFin_mul_const _ _
      rw [hdiv_avg, avgFin_add, avgFin_const, avgFin_sum, add_div]
      have hdiff_le : (∑ τ ∈ U6_diff, avgFin (fun A : MatA =>
          if NoLowRankCollisions A ∧
            hFull A (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) (τ.2.2.1 + τ.2.2.2) = hFull A w0 w1 em
          then (1 : ℝ) else 0)) ≤ (leaf274.card : ℝ) ^ 4 * (eLeaf32.card : ℝ) ^ 2 / (3329 : ℝ) ^ 68 := by
        have hper : ∀ τ ∈ U6_diff, avgFin (fun A : MatA =>
            if NoLowRankCollisions A ∧
              hFull A (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) (τ.2.2.1 + τ.2.2.2) = hFull A w0 w1 em
            then (1 : ℝ) else 0) ≤ ((3329 : ℝ) ^ 68)⁻¹ := by
          intro τ hτ
          obtain ⟨hU, hne⟩ := Finset.mem_filter.1 hτ
          have hu01 := (Finset.mem_product.1 (Finset.mem_product.1 hU).1).1
          have hu11 := (Finset.mem_product.1 (Finset.mem_product.1 hU).1).2
          have hu02 := (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_product.1 hU).2).1).1
          have hu12 := (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_product.1 hU).2).1).2
          have he1 := (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_product.1 hU).2).2).1
          have he2 := (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_product.1 hU).2).2).2
          have hb : (∀ i, ((τ.1.1 + τ.2.1.1) i - w0 i).natAbs ≤ 4 ∧
                          ((τ.1.2 + τ.2.1.2) i - w1 i).natAbs ≤ 4) ∧
              (∀ j, ((τ.2.2.1 + τ.2.2.2) j - em j).natAbs ≤ 4) :=
            ⟨fun i => ⟨by have := (mem_leafSet_abs.1 hu01).1 i; have := (mem_leafSet_abs.1 hu02).1 i; have := hw0.1 i
                          simp only [Pi.add_apply]; omega,
                       by have := (mem_leafSet_abs.1 hu11).1 i; have := (mem_leafSet_abs.1 hu12).1 i; have := hw1.1 i
                          simp only [Pi.add_apply]; omega⟩,
             fun j => by have := (mem_leafSet_abs.1 he1).1 j; have := (mem_leafSet_abs.1 he2).1 j; have := hem.1 j
                         simp only [Pi.add_apply]; omega⟩
          exact avgA_hFull_eq_le hb hne
        calc ∑ τ ∈ U6_diff, _ ≤ (U6_diff.card : ℝ) * ((3329 : ℝ) ^ 68)⁻¹ := by simpa using Finset.sum_le_sum hper
          _ ≤ (U6.card : ℝ) * ((3329 : ℝ) ^ 68)⁻¹ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
          _ = (leaf274.card : ℝ) ^ 4 * (eLeaf32.card : ℝ) ^ 2 / (3329 : ℝ) ^ 68 := by
              unfold U6
              rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product]
              push_cast; rw [div_eq_mul_inv]; ring
      unfold eL2Bound
      refine add_le_add ?_ ?_
      · calc (U6_same.card : ℝ) / (3329 : ℝ) ^ 36
            ≤ ((leaf274.card : ℝ) ^ 2 * (eLeaf32.card : ℝ)) / (3329 : ℝ) ^ 36 :=
              div_le_div_of_nonneg_right (by exact_mod_cast hsame_card) (by positivity)
          _ ≤ ((5 * (2 : ℝ) ^ 389) ^ 2 * (1186 * (2 : ℝ) ^ 30)) / ((893 * (2 : ℝ) ^ 37) ^ 9) :=
              div_le_div₀ (by positivity)
                (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) card_leaf274_le_real 2)
                  card_eLeaf32_le_real (Nat.cast_nonneg _) (by positivity))
                (by positivity) pow_3329_36_ge
      · calc (∑ τ ∈ U6_diff, _) / (3329 : ℝ) ^ 36
            ≤ ((leaf274.card : ℝ) ^ 4 * (eLeaf32.card : ℝ) ^ 2 / (3329 : ℝ) ^ 68) / (3329 : ℝ) ^ 36 :=
              div_le_div_of_nonneg_right hdiff_le (by positivity)
          _ = (leaf274.card : ℝ) ^ 4 * (eLeaf32.card : ℝ) ^ 2 / (3329 : ℝ) ^ 104 := by
              rw [div_div, ← pow_add]
          _ ≤ ((5 * (2 : ℝ) ^ 389) ^ 4 * (1186 * (2 : ℝ) ^ 30) ^ 2) / ((893 * (2 : ℝ) ^ 37) ^ 26) :=
              div_le_div₀ (by positivity)
                (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) card_leaf274_le_real 4)
                  (pow_le_pow_left₀ (Nat.cast_nonneg _) card_eLeaf32_le_real 2)
                  (pow_nonneg (Nat.cast_nonneg _) 2)
                  (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) 4))
                (by positivity) pow_3329_104_ge
    rw [div_le_iff₀ hc]
    calc avgFin f ≤ eL2Bound := havg_f
      _ = (1 / 320 : ℝ) * (320 * eL2Bound) := by ring
  -- Sum the 3 terms!
  refine (avgFin_mono hunion).trans ?_
  rw [avgFin_add, avgFin_add]
  linarith

/-- (4) Single-root-rep `tbl3` foreign-overflow probability over uniform `A` (under `NoLowRankCollisions`):
`Pr_A[NoLowRankCollisions A ∧ Pr_{δ, r1L}[¬MidRankBad ∧ tbl3ForeignCount ≥ 8] > 3 / 20] ≤ 88 / 10000`. -/
private lemma prob_A_tbl3_bad_le {w0 w1 : Fin 274 → ℤ} {em : Fin 32 → ℤ}
    (hw0 : ∀ i, (w0 i).natAbs ≤ 2) (hw1 : ∀ i, (w1 i).natAbs ≤ 2) (hem : ∀ i, (em i).natAbs ≤ 2) :
    avgFin (fun A : MatA =>
      if NoLowRankCollisions A ∧ (3 : ℝ) / 20 < tbl3BadProb A w0 w1 em
      then (1 : ℝ) else 0) ≤ (88 : ℝ) / 10000 := by
  let sL := sOfPair w0 w1
  let f : MatA → ℝ := fun A => if NoLowRankCollisions A then tbl3BadProb A w0 w1 em else 0
  have hc : (0 : ℝ) < 3 / 20 := by norm_num
  have hle : ∀ A, (if NoLowRankCollisions A ∧ (3 : ℝ) / 20 < tbl3BadProb A w0 w1 em
      then (1 : ℝ) else 0) ≤ (if (3 : ℝ) / 20 < f A then (1 : ℝ) else 0) := by
    intro A; unfold f
    by_cases hnlr : NoLowRankCollisions A
    · simp only [hnlr, ↓reduceIte, true_and]; exact le_rfl
    · simp only [hnlr, false_and, ↓reduceIte]; split_ifs <;> norm_num
  have hstep1 : avgFin (fun A : MatA =>
      if NoLowRankCollisions A ∧ (3 : ℝ) / 20 < tbl3BadProb A w0 w1 em
      then (1 : ℝ) else 0) ≤ avgFin f / (3 / 20 : ℝ) :=
    (avgFin_mono hle).trans (avgFin_markov_gt f (fun A => by
      unfold f tbl3BadProb; split_ifs
      · exact avgFin_nonneg fun _ => by split_ifs <;> norm_num
      · exact le_rfl) hc)
  refine hstep1.trans ?_
  -- Pointwise over A: by inner Markov on (δ, r1L) with threshold paramK3 = 8,
  -- `f A ≤ (1 / 8) * avg_{δ, r1L} [1_{NoLowRank ∧ ¬MidRankBad(projRoot sL + δ)} * tbl3ForeignCount]`!
  -- Then reindex `δ' = projRoot A sL + δ` (bijection of `DeltaSpace`!), and average over `r1L[tL]`!
  have hcard_R1 : (Fintype.card R1Space : ℝ) = (3329 : ℝ) ^ 36 := by
    unfold R1Space
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    norm_num
  let U6 := (leaf274 ×ˢ leaf274) ×ˢ (leaf274 ×ˢ leaf274) ×ˢ eLeaf32 ×ˢ eLeaf32
  have hf_le : ∀ A : MatA, f A ≤
      ((paramT1 : ℝ) / ((paramK3 : ℝ) * (3329 : ℝ) ^ 36)) *
        avgFin (fun δ' : DeltaSpace =>
          ∑ τ ∈ U6.filter (fun τ => sOfPair (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) ≠ sL),
            if NoLowRankCollisions A ∧ ¬MidRankBad A δ' ∧
               hFull A (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) (τ.2.2.1 + τ.2.2.2) = hFull A w0 w1 em ∧
               bucket8Vec (projRoot A (sOfPair (τ.1.1 + τ.2.1.1 - w0) (τ.1.2 + τ.2.1.2 - w1)) + δ') = bucket8Vec δ'
            then (1 : ℝ) else 0) := by
    intro A
    by_cases hnlr : NoLowRankCollisions A
    · unfold f tbl3BadProb; simp only [hnlr, ↓reduceIte, true_and]
      have hinner : ∀ p : DeltaSpace × (Fin paramT1 → R1Space),
          (if ¬MidRankBad A (projRoot A (sOfPair w0 w1) + p.1) ∧
              paramK3 ≤ tbl3ForeignCount A (hFull A w0 w1 em) p.1 p.2 (sOfPair w0 w1) then (1 : ℝ) else 0) ≤
          (1 / (paramK3 : ℝ)) * (if ¬MidRankBad A (projRoot A (sOfPair w0 w1) + p.1)
            then (tbl3ForeignCount A (hFull A w0 w1 em) p.1 p.2 (sOfPair w0 w1) : ℝ) else 0) := by
        intro p
        have hk3_pos : (0 : ℝ) < (paramK3 : ℝ) := by rw [paramK3]; norm_num
        by_cases hmr : MidRankBad A (projRoot A (sOfPair w0 w1) + p.1)
        · simp only [hmr, not_true_eq_false, false_and, ↓reduceIte, mul_zero, le_rfl]
        · by_cases hk : paramK3 ≤ tbl3ForeignCount A (hFull A w0 w1 em) p.1 p.2 (sOfPair w0 w1)
          · simp only [hmr, hk, not_false_eq_true, and_self, ↓reduceIte]
            rw [one_div, inv_mul_eq_div, one_le_div hk3_pos]; exact_mod_cast hk
          · simp only [hmr, hk, not_false_eq_true, and_false, ↓reduceIte]
            exact mul_nonneg (div_nonneg zero_le_one hk3_pos.le) (Nat.cast_nonneg _)
      refine (avgFin_mono hinner).trans ?_
      rw [avgFin_mul_const]
      have hprod_avg := avgFin_prod_if
        (fun δ : DeltaSpace => ¬MidRankBad A (projRoot A (sOfPair w0 w1) + δ))
        (fun (δ : DeltaSpace) (r1L : Fin paramT1 → R1Space) =>
          (tbl3ForeignCount A (hFull A w0 w1 em) δ r1L (sOfPair w0 w1) : ℝ))
      rw [hprod_avg]
      -- For fixed δ, avg_{r1L}[tbl3ForeignCount] = paramT1 * avg_{r1}[single-trial foreign count]
      have havg_r1L : ∀ δ : DeltaSpace,
          avgFin (fun r1L : Fin paramT1 → R1Space =>
            (tbl3ForeignCount A (hFull A w0 w1 em) δ r1L (sOfPair w0 w1) : ℝ)) =
          (paramT1 : ℝ) * avgFin (fun r1 : R1Space =>
            (((allL2Tuples A (hFull A w0 w1 em) r1).filter fun x =>
              let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
              s' ≠ sL ∧ bucket8Vec (projRoot A s' + δ) = bucket8Vec (projRoot A sL + δ)).card : ℝ)) := by
        intro δ
        have hfc : ∀ r1L : Fin paramT1 → R1Space,
            (tbl3ForeignCount A (hFull A w0 w1 em) δ r1L (sOfPair w0 w1) : ℝ) =
            ∑ tL : Fin paramT1, (((allL2Tuples A (hFull A w0 w1 em) (r1L tL)).filter fun x =>
              let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
              s' ≠ sL ∧ bucket8Vec (projRoot A s' + δ) = bucket8Vec (projRoot A sL + δ)).card : ℝ) := by
          intro r1L; unfold tbl3ForeignCount; push_cast; rfl
        simp_rw [hfc]
        rw [avgFin_sum]
        have hcoord : ∀ tL : Fin paramT1,
            avgFin (fun r1L : Fin paramT1 → R1Space =>
              (((allL2Tuples A (hFull A w0 w1 em) (r1L tL)).filter fun x =>
                let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
                s' ≠ sL ∧ bucket8Vec (projRoot A s' + δ) = bucket8Vec (projRoot A sL + δ)).card : ℝ)) =
            avgFin (fun r1 : R1Space =>
              (((allL2Tuples A (hFull A w0 w1 em) r1).filter fun x =>
                let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
                s' ≠ sL ∧ bucket8Vec (projRoot A s' + δ) = bucket8Vec (projRoot A sL + δ)).card : ℝ)) := by
          intro tL
          let g (r1 : R1Space) : ℝ := (((allL2Tuples A (hFull A w0 w1 em) r1).filter fun x =>
            let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
            s' ≠ sL ∧ bucket8Vec (projRoot A s' + δ) = bucket8Vec (projRoot A sL + δ)).card : ℝ)
          change avgFin (fun r1L : Fin paramT1 → R1Space => g (r1L tL)) = avgFin g
          let eqv : (Fin paramT1 → R1Space) ≃ R1Space × ({j : Fin paramT1 // j ≠ tL} → R1Space) :=
            ⟨fun f => (f tL, fun j => f j.1),
             fun p j => if h : j = tL then p.1 else p.2 ⟨j, h⟩,
             fun f => by funext j; dsimp only; split_ifs with h <;> simp [h],
             fun p => Prod.ext (by simp) (by funext j; simp [j.2])⟩
          unfold avgFin
          rw [Fintype.card_congr eqv, Fintype.card_prod, Nat.cast_mul, ← div_div]
          have hsum_e : ∑ r1L : Fin paramT1 → R1Space, g (r1L tL) =
              ∑ p : R1Space × ({j : Fin paramT1 // j ≠ tL} → R1Space), g p.1 :=
            Fintype.sum_equiv eqv _ _ fun _ => rfl
          rw [hsum_e, Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← Finset.mul_sum, mul_div_assoc]
          have hpos : (Fintype.card ({j : Fin paramT1 // j ≠ tL} → R1Space) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.2 Fintype.card_ne_zero
          rw [mul_div_cancel_left₀ _ hpos]
        simp_rw [hcoord]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      -- And for fixed δ, avg_{r1} [single-trial foreign count] = (1/3329^36) * ∑_{τ ∈ U6_foreign} 1_{hFull ∧ bucket8}!
      have hsingle : ∀ δ : DeltaSpace,
          avgFin (fun r1 : R1Space =>
            (((allL2Tuples A (hFull A w0 w1 em) r1).filter fun x =>
              let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
              s' ≠ sL ∧ bucket8Vec (projRoot A s' + δ) = bucket8Vec (projRoot A sL + δ)).card : ℝ)) =
          (∑ τ ∈ U6.filter (fun τ => sOfPair (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) ≠ sL),
            if hFull A (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) (τ.2.2.1 + τ.2.2.2) = hFull A w0 w1 em ∧
               bucket8Vec (projRoot A (sOfPair (τ.1.1 + τ.2.1.1 - w0) (τ.1.2 + τ.2.1.2 - w1)) +
                 (projRoot A sL + δ)) = bucket8Vec (projRoot A sL + δ)
            then (1 : ℝ) else 0) / (3329 : ℝ) ^ 36 := by
        intro δ
        unfold avgFin; rw [hcard_R1]; refine congrArg (· / ((3329 : ℝ) ^ 36)) ?_
        have hnat : (∑ r1 : R1Space, ((allL2Tuples A (hFull A w0 w1 em) r1).filter fun x =>
              let s' := sOfPair (x.1.1 + x.2.1.1) (x.1.2 + x.2.1.2)
              s' ≠ sL ∧ bucket8Vec (projRoot A s' + δ) = bucket8Vec (projRoot A sL + δ)).card) =
            ((U6.filter fun τ => sOfPair (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) ≠ sL).filter fun τ =>
              hFull A (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) (τ.2.2.1 + τ.2.2.2) = hFull A w0 w1 em ∧
              bucket8Vec (projRoot A (sOfPair (τ.1.1 + τ.2.1.1 - w0) (τ.1.2 + τ.2.1.2 - w1)) +
                (projRoot A sL + δ)) = bucket8Vec (projRoot A sL + δ)).card := by
          rw [← Finset.card_biUnion]
          · apply congrArg Finset.card; ext τ
            have hshift_s : projRoot A (sOfPair (τ.1.1 + τ.2.1.1 - w0) (τ.1.2 + τ.2.1.2 - w1)) +
                (projRoot A sL + δ) = projRoot A (sOfPair (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2)) + δ := by
              rw [sOfPair_sub, projRoot_sub]; abel
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, allL2Tuples, allL1, U6,
              Finset.mem_filter, Finset.mem_product, hshift_s]
            constructor
            · rintro ⟨r1, ⟨⟨⟨⟨h1m, h1e⟩, ⟨h2m, h2e⟩, he1, he2⟩, hh2⟩, hsne, hb8⟩⟩
              refine ⟨⟨⟨h1m, h2m, he1, he2⟩, hsne⟩, ?_, hb8⟩
              rw [hFull_eq_iff]
              refine ⟨?_, by rw [h2Val_add, hh2]⟩
              rw [h1L_add_h1R, sOfPair_add,
                show eHalfL18 (τ.1.1 + τ.2.1.1) + eHalfR18 (τ.1.2 + τ.2.1.2) =
                  (eHalfL18 τ.1.1 + eHalfR18 τ.1.2) + (eHalfL18 τ.2.1.1 + eHalfR18 τ.2.1.2) by
                  funext i j; unfold eHalfL18 eHalfR18
                  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
                  · simp
                  · rw [show i'.succ = 1 from Fin.ext (by have := i'.2; dsimp; omega)]; simp,
                projH1_add, ← h1L_add_h1R, ← h1L_add_h1R, h1e, h2e]; abel
            · rintro ⟨⟨⟨h1m, h2m, he1, he2⟩, hsne⟩, hfull, hb8⟩
              obtain ⟨hsp1, hsp2⟩ := (hFull_eq_iff A _ _ _ _).1 hfull
              refine ⟨h1L A τ.1.1 + h1R A τ.1.2, ⟨⟨⟨⟨h1m, rfl⟩, ⟨h2m, ?_⟩, he1, he2⟩, ?_⟩, hsne, hb8⟩⟩
              · rw [h1L_add_h1R, sOfPair_add,
                  show eHalfL18 (τ.1.1 + τ.2.1.1) + eHalfR18 (τ.1.2 + τ.2.1.2) =
                    (eHalfL18 τ.1.1 + eHalfR18 τ.1.2) + (eHalfL18 τ.2.1.1 + eHalfR18 τ.2.1.2) by
                    funext i j; unfold eHalfL18 eHalfR18
                    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
                    · simp
                    · rw [show i'.succ = 1 from Fin.ext (by have := i'.2; dsimp; omega)]; simp,
                  projH1_add, ← h1L_add_h1R, ← h1L_add_h1R] at hsp1
                exact eq_sub_of_add_eq' hsp1
              · rwa [h2Val_add] at hsp2
          · intro r1 _ r1' _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro τ h1 h2
            have e1 := (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).1).1).2
            have e2 := (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).1).1).2
            exact hne (e1.symm.trans e2)
        rw [← Nat.cast_sum, hnat, Finset.sum_boole]
      simp_rw [havg_r1L, hsingle]
      -- Reindex δ ↦ δ' = projRoot A sL + δ!
      let bij : DeltaSpace ≃ DeltaSpace := Equiv.addLeft (projRoot A sL)
      have hreidx : avgFin (fun δ : DeltaSpace =>
          if ¬MidRankBad A (projRoot A sL + δ) then
            (paramT1 : ℝ) * ((∑ τ ∈ U6.filter (fun τ => sOfPair (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) ≠ sL),
              if hFull A (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) (τ.2.2.1 + τ.2.2.2) = hFull A w0 w1 em ∧
                 bucket8Vec (projRoot A (sOfPair (τ.1.1 + τ.2.1.1 - w0) (τ.1.2 + τ.2.1.2 - w1)) +
                   (projRoot A sL + δ)) = bucket8Vec (projRoot A sL + δ)
              then (1 : ℝ) else 0) / (3329 : ℝ) ^ 36)
          else 0) =
          ((paramT1 : ℝ) / (3329 : ℝ) ^ 36) * avgFin (fun δ' : DeltaSpace =>
            ∑ τ ∈ U6.filter (fun τ => sOfPair (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) ≠ sL),
              if ¬MidRankBad A δ' ∧
                 hFull A (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) (τ.2.2.1 + τ.2.2.2) = hFull A w0 w1 em ∧
                 bucket8Vec (projRoot A (sOfPair (τ.1.1 + τ.2.1.1 - w0) (τ.1.2 + τ.2.1.2 - w1)) + δ') = bucket8Vec δ'
              then (1 : ℝ) else 0) := by
        rw [← avgFin_mul_const]
        unfold avgFin; refine congrArg (· / (Fintype.card DeltaSpace : ℝ)) ?_
        refine Fintype.sum_equiv bij _ _ fun δ => ?_
        change (if ¬MidRankBad A (bij δ) then _ else 0) = _
        by_cases hmr : MidRankBad A (bij δ)
        · simp only [hmr, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
        · simp only [hmr, not_false_eq_true, true_and, ↓reduceIte]
          change (paramT1 : ℝ) * (_ / (3329 : ℝ) ^ 36) = ((paramT1 : ℝ) / (3329 : ℝ) ^ 36) * _
          rw [← mul_div_assoc, div_mul_eq_mul_div]; rfl
      rw [hreidx]
      have hcoef : (1 / (paramK3 : ℝ)) * ((paramT1 : ℝ) / (3329 : ℝ) ^ 36) =
          (paramT1 : ℝ) / ((paramK3 : ℝ) * (3329 : ℝ) ^ 36) := by ring
      rw [← mul_assoc, hcoef]
    · unfold f; simp only [hnlr, ↓reduceIte, false_and]
      have hcoef_nn : (0 : ℝ) ≤ (paramT1 : ℝ) / ((paramK3 : ℝ) * (3329 : ℝ) ^ 36) :=
        div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
      exact mul_nonneg hcoef_nn (avgFin_nonneg fun _ => Finset.sum_nonneg fun _ _ => le_rfl)
  -- Average hf_le over A, swap sums with δ' and τ, apply avgA_hFull_and_bucket8_le!
  have havg_f : avgFin f ≤
      ((paramT1 : ℝ) * ((leaf274.card : ℝ) ^ 4 * (eLeaf32.card : ℝ) ^ 2 / (3329 : ℝ) ^ 104) *
        ((417 : ℝ) / 3329) ^ 148) / (paramK3 : ℝ) := by
    refine (avgFin_mono hf_le).trans ?_
    rw [avgFin_mul_const]
    have hswap : avgFin (fun A : MatA => avgFin (fun δ' : DeltaSpace =>
        ∑ τ ∈ U6.filter (fun τ => sOfPair (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) ≠ sL),
          if NoLowRankCollisions A ∧ ¬MidRankBad A δ' ∧
             hFull A (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) (τ.2.2.1 + τ.2.2.2) = hFull A w0 w1 em ∧
             bucket8Vec (projRoot A (sOfPair (τ.1.1 + τ.2.1.1 - w0) (τ.1.2 + τ.2.1.2 - w1)) + δ') = bucket8Vec δ'
          then (1 : ℝ) else 0)) =
        avgFin (fun δ' : DeltaSpace =>
          ∑ τ ∈ U6.filter (fun τ => sOfPair (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) ≠ sL),
            avgFin (fun A : MatA =>
              if NoLowRankCollisions A ∧ ¬MidRankBad A δ' ∧
                 hFull A (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) (τ.2.2.1 + τ.2.2.2) = hFull A w0 w1 em ∧
                 bucket8Vec (projRoot A (sOfPair (τ.1.1 + τ.2.1.1 - w0) (τ.1.2 + τ.2.1.2 - w1)) + δ') = bucket8Vec δ'
              then (1 : ℝ) else 0)) := by
      rw [avgFin_swap]
      refine congrArg avgFin (funext fun δ' => avgFin_sum _ _)
    rw [hswap]
    have hper_d : ∀ δ' : DeltaSpace,
        (∑ τ ∈ U6.filter (fun τ => sOfPair (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) ≠ sL),
          avgFin (fun A : MatA =>
            if NoLowRankCollisions A ∧ ¬MidRankBad A δ' ∧
               hFull A (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) (τ.2.2.1 + τ.2.2.2) = hFull A w0 w1 em ∧
               bucket8Vec (projRoot A (sOfPair (τ.1.1 + τ.2.1.1 - w0) (τ.1.2 + τ.2.1.2 - w1)) + δ') = bucket8Vec δ'
            then (1 : ℝ) else 0)) ≤
        (leaf274.card : ℝ) ^ 4 * (eLeaf32.card : ℝ) ^ 2 * (((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ 148) := by
      intro δ'
      have hper_t : ∀ τ ∈ U6.filter (fun τ => sOfPair (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) ≠ sL),
          avgFin (fun A : MatA =>
            if NoLowRankCollisions A ∧ ¬MidRankBad A δ' ∧
               hFull A (τ.1.1 + τ.2.1.1) (τ.1.2 + τ.2.1.2) (τ.2.2.1 + τ.2.2.2) = hFull A w0 w1 em ∧
               bucket8Vec (projRoot A (sOfPair (τ.1.1 + τ.2.1.1 - w0) (τ.1.2 + τ.2.1.2 - w1)) + δ') = bucket8Vec δ'
            then (1 : ℝ) else 0) ≤ ((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ 148 := by
        intro τ hτ
        obtain ⟨hU, hsne⟩ := Finset.mem_filter.1 hτ
        have hu01 := (Finset.mem_product.1 (Finset.mem_product.1 hU).1).1
        have hu11 := (Finset.mem_product.1 (Finset.mem_product.1 hU).1).2
        have hu02 := (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_product.1 hU).2).1).1
        have hu12 := (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_product.1 hU).2).1).2
        have he1 := (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_product.1 hU).2).2).1
        have he2 := (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_product.1 hU).2).2).2
        have hb : (∀ i, ((τ.1.1 + τ.2.1.1) i - w0 i).natAbs ≤ 4 ∧
                        ((τ.1.2 + τ.2.1.2) i - w1 i).natAbs ≤ 4) ∧
            (∀ j, ((τ.2.2.1 + τ.2.2.2) j - em j).natAbs ≤ 4) :=
          ⟨fun i => ⟨by have := (mem_leafSet_abs.1 hu01).1 i; have := (mem_leafSet_abs.1 hu02).1 i; have := hw0 i
                        simp only [Pi.add_apply]; omega,
                     by have := (mem_leafSet_abs.1 hu11).1 i; have := (mem_leafSet_abs.1 hu12).1 i; have := hw1 i
                        simp only [Pi.add_apply]; omega⟩,
           fun j => by have := (mem_leafSet_abs.1 he1).1 j; have := (mem_leafSet_abs.1 he2).1 j; have := hem j
                       simp only [Pi.add_apply]; omega⟩
        exact avgA_hFull_and_bucket8_le hb hsne δ'
      calc ∑ τ ∈ U6.filter _, _
          ≤ ((U6.filter _).card : ℝ) * (((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ 148) := by
            simpa using Finset.sum_le_sum hper_t
        _ ≤ (U6.card : ℝ) * (((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ 148) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
        _ = (leaf274.card : ℝ) ^ 4 * (eLeaf32.card : ℝ) ^ 2 * (((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ 148) := by
            unfold U6
            rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product]
            push_cast; ring
    have havg_d := (avgFin_mono hper_d).trans_eq (avgFin_const _)
    have hcoef_nn : (0 : ℝ) ≤ (paramT1 : ℝ) / ((paramK3 : ℝ) * (3329 : ℝ) ^ 36) :=
      div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
    calc (paramT1 : ℝ) / ((paramK3 : ℝ) * (3329 : ℝ) ^ 36) * avgFin _
        ≤ (paramT1 : ℝ) / ((paramK3 : ℝ) * (3329 : ℝ) ^ 36) *
            ((leaf274.card : ℝ) ^ 4 * (eLeaf32.card : ℝ) ^ 2 * (((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ 148)) :=
          mul_le_mul_of_nonneg_left havg_d hcoef_nn
      _ = ((paramT1 : ℝ) * ((leaf274.card : ℝ) ^ 4 * (eLeaf32.card : ℝ) ^ 2 / (3329 : ℝ) ^ 104) *
            ((417 : ℝ) / 3329) ^ 148) / (paramK3 : ℝ) := by
          rw [show (3329 : ℝ) ^ 104 = (3329 : ℝ) ^ 36 * (3329 : ℝ) ^ 68 by rw [← pow_add]]
          field_simp
  exact (div_le_div_of_nonneg_right havg_f (by norm_num)).trans num_tbl3_over_le

/-- (5) `Pr_A[NoLowRankCollisions A ∧ 5 * |GoodRoot| < |RootSet|] ≤ 385 / 10000` (fixed typical `(s, e)`). -/
private lemma prob_A_badRootFrac_gt {s e : Fin 2 → Negacyclic ℤ (2 ^ 8)} (htyp : TypicalKeySE s e) :
    (unif MatA).real {A | NoLowRankCollisions A ∧
      5 * ((RootSet s e).filter (GoodRootRep A)).card < (RootSet s e).card} ≤
      (385 : ℝ) / 10000 := by
  have hR_pos : 0 < (RootSet s e).card := by
    have hge := card_combined_rootReps_ge htyp
    have hcard : (RootSet s e).card =
        (rootReps274 (vecHalf 0 s e)).card * (rootReps274 (vecHalf 1 s e)).card *
        (rootRepsEMid32 (vecEMid s e)).card := by
      unfold RootSet; rw [Finset.card_product, Finset.card_product, mul_assoc]
    have h3329 : 0 < 3329 ^ 68 := by positivity
    omega
  rw [unif_real_eq_avgFin]
  let f : MatA → ℝ := fun A => if NoLowRankCollisions A then
    (((RootSet s e).card - ((RootSet s e).filter (GoodRootRep A)).card : ℕ) : ℝ) else 0
  have hc : 0 < (4 / 5 : ℝ) * ((RootSet s e).card : ℝ) := by positivity
  have hle : ∀ A : MatA,
      (if NoLowRankCollisions A ∧ 5 * ((RootSet s e).filter (GoodRootRep A)).card < (RootSet s e).card
        then (1 : ℝ) else 0) ≤
      (if (4 / 5 : ℝ) * ((RootSet s e).card : ℝ) < f A then (1 : ℝ) else 0) := by
    intro A; unfold f
    by_cases hnlr : NoLowRankCollisions A
    · simp only [hnlr, ↓reduceIte, true_and]
      have hsub : ((RootSet s e).filter (GoodRootRep A)).card ≤ (RootSet s e).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        rw [Nat.cast_sub hsub]
        have h1R : 5 * (((RootSet s e).filter (GoodRootRep A)).card : ℝ) < ((RootSet s e).card : ℝ) := by
          exact_mod_cast h1
        linarith
      · norm_num
      · exact le_rfl
    · simp only [hnlr, false_and, ↓reduceIte]; split_ifs <;> norm_num
  refine (avgFin_mono hle).trans ((avgFin_markov_gt f (fun A => by unfold f; split_ifs <;> positivity) hc).trans ?_)
  -- Bound avgFin f ≤ |RootSet| * (2 * (1/128 + 1/320 + 32*(2/10^8 + 1/10^6)) + 88/10000)!
  have havg_f : avgFin f ≤ ((RootSet s e).card : ℝ) * (308 / 10000 : ℝ) := by
    have hf_eq : ∀ A : MatA, f A = ∑ ρ ∈ RootSet s e,
        if NoLowRankCollisions A ∧ ¬GoodRootRep A ρ then (1 : ℝ) else 0 := by
      intro A; unfold f
      by_cases hnlr : NoLowRankCollisions A
      · simp only [hnlr, ↓reduceIte, true_and]
        have hpart := Finset.card_filter_add_card_filter_not (s := RootSet s e) (p := GoodRootRep A)
        have hdiff : (RootSet s e).card - ((RootSet s e).filter (GoodRootRep A)).card =
            ((RootSet s e).filter fun ρ => ¬GoodRootRep A ρ).card := by
          rw [← hpart]; exact Nat.add_sub_cancel_left _ _
        rw [hdiff, Finset.sum_boole]
      · simp only [hnlr, false_and, ↓reduceIte, Finset.sum_const_zero]
    change avgFin (fun A => f A) ≤ _
    simp_rw [hf_eq]; rw [avgFin_sum]
    have hper : ∀ ρ ∈ RootSet s e,
        avgFin (fun A : MatA => if NoLowRankCollisions A ∧ ¬GoodRootRep A ρ then (1 : ℝ) else 0) ≤
          (308 : ℝ) / 10000 := by
      intro ρ hρ
      have h0 := mem_rootReps274_spec htyp.1 (Finset.mem_product.1 hρ).1
      have h1 := mem_rootReps274_spec htyp.2.1 (Finset.mem_product.1 (Finset.mem_product.1 hρ).2).1
      have hE := mem_rootRepsEMid32_spec htyp.2.2.1 (Finset.mem_product.1 (Finset.mem_product.1 hρ).2).2
      have hu : ∀ A : MatA,
          (if NoLowRankCollisions A ∧ ¬GoodRootRep A ρ then (1 : ℝ) else 0) ≤
          (if NoLowRankCollisions A ∧ ¬GoodSideRep A ρ.1.1 ρ.2.1.1 ρ.2.2.1 then (1 : ℝ) else 0) +
          (if NoLowRankCollisions A ∧ ¬GoodSideRep A ρ.1.2 ρ.2.1.2 ρ.2.2.2 then (1 : ℝ) else 0) +
          (if NoLowRankCollisions A ∧ (3 : ℝ) / 20 < tbl3BadProb A ρ.1.1 ρ.2.1.1 ρ.2.2.1
            then (1 : ℝ) else 0) := by
        intro A
        by_cases hnlr : NoLowRankCollisions A
        · by_cases hg : GoodRootRep A ρ
          · simp only [hnlr, hg, not_true_eq_false, and_false, ↓reduceIte]; positivity
          · simp only [hnlr, hg, not_false_eq_true, and_self, ↓reduceIte, true_and]
            unfold GoodRootRep at hg; push Not at hg
            by_cases hL : GoodSideRep A ρ.1.1 ρ.2.1.1 ρ.2.2.1
            · by_cases hR : GoodSideRep A ρ.1.2 ρ.2.1.2 ρ.2.2.2
              · have hT := hg hL hR
                simp only [hL, hR, hT, not_true_eq_false, ↓reduceIte]; norm_num
              · simp only [hL, hR, not_true_eq_false, not_false_eq_true, ↓reduceIte]
                have h0T : (0 : ℝ) ≤ if (3 : ℝ) / 20 < tbl3BadProb A ρ.1.1 ρ.2.1.1 ρ.2.2.1
                    then (1 : ℝ) else 0 := by split_ifs <;> norm_num
                linarith
            · simp only [hL, not_false_eq_true, ↓reduceIte]
              have h0R : (0 : ℝ) ≤ if ¬GoodSideRep A ρ.1.2 ρ.2.1.2 ρ.2.2.2 then (1 : ℝ) else 0 := by
                split_ifs <;> norm_num
              have h0T : (0 : ℝ) ≤ if (3 : ℝ) / 20 < tbl3BadProb A ρ.1.1 ρ.2.1.1 ρ.2.2.1
                  then (1 : ℝ) else 0 := by split_ifs <;> norm_num
              linarith
        · simp [hnlr]
      refine (avgFin_mono hu).trans ?_
      rw [avgFin_add, avgFin_add]
      have hL := prob_A_not_goodSideRep_le h0.2.1 h1.2.1 ⟨hE.2.1, hE.2.2.1⟩
      have hR := prob_A_not_goodSideRep_le h0.2.2 h1.2.2 ⟨hE.2.2.2.1, hE.2.2.2.2⟩
      have hT := prob_A_tbl3_bad_le h0.2.1.1 h1.2.1.1 hE.2.1
      refine (add_le_add (add_le_add hL hR) hT).trans ?_
      norm_num
    calc ∑ ρ ∈ RootSet s e, _ ≤ ∑ _ρ ∈ RootSet s e, ((308 : ℝ) / 10000) := Finset.sum_le_sum hper
      _ = ((RootSet s e).card : ℝ) * (308 / 10000 : ℝ) := by simp
  rw [div_le_iff₀ hc]
  calc avgFin f ≤ ((RootSet s e).card : ℝ) * (308 / 10000 : ℝ) := havg_f
    _ = (385 / 10000 : ℝ) * ((4 / 5 : ℝ) * ((RootSet s e).card : ℝ)) := by ring

/-- **Theorem 1 (`forAllButFraction_goodKey512`)**:
All but strictly `< 1 / 16` (`= 2 ^ (-256 / 2^6)`) of ML-KEM-512 `KeyCoins` satisfy `GoodKey512`! -/
theorem forAllButFraction_goodKey512 :
    Minimal.ForAllButFraction (2 ^ (-(256 : ℝ) / 2 ^ 6)) GoodKey512 := by
  classical
  have hexp : (2 : ℝ) ^ (-(256 : ℝ) / 2 ^ 6) = 1 / 16 := by
    have h1 : -(256 : ℝ) / 2 ^ 6 = (-4 : ℤ) := by norm_num
    rw [h1, Real.rpow_intCast]; norm_num
  rw [hexp]
  let Ω := Key512
  have hdraws := draws_keyCoins (p := ⟨2, 3, 2, 10, 4⟩) (n := 2 ^ 8) (q := 3329)
  have hs_le : ∀ k : Ω, KEM.CoefLe 3 (KEM.rows (polys k.s)) := fun k => by
    rw [KEM.rows_polys]; intro i j; exact abs_centeredBinomial_le _
  have he_le : ∀ k : Ω, KEM.CoefLe 3 (KEM.rows (polys k.e)) := fun k => by
    rw [KEM.rows_polys]; intro i j; exact abs_centeredBinomial_le _
  -- Individual event probability bounds:
  have h1 := prob_not_uniqueAtBall_512 (Ω := Ω) (a := 8) (q := 3329) le_rfl (by norm_num) hdraws hs_le he_le
  have h2 := prob_not_typicalKeySE_le (Ω := Ω) hdraws hs_le he_le
  have h3 : (unif Ω).real {k | TypicalKeySE (polys k.s) (polys k.e) ∧ ¬NoLowRankCollisions (matrixOf k.A)} ≤
      (1 : ℝ) / 1000 :=
    prob_keyCoins_of_fixed_se (fun A _ _ => ¬NoLowRankCollisions A) (1 / 1000) (by norm_num)
      (fun _ _ _ => prob_not_noLowRankCollisions_le)
  have h4 : (unif Ω).real {k | TypicalKeySE (polys k.s) (polys k.e) ∧
      (1 : ℝ) / 16 < avgFin (fun δ : DeltaSpace => if MidRankBad (matrixOf k.A) δ then (1 : ℝ) else 0)} ≤
      (16 : ℝ) / 10000 :=
    prob_keyCoins_of_fixed_se
      (fun A _ _ => (1 : ℝ) / 16 < avgFin (fun δ : DeltaSpace => if MidRankBad A δ then (1 : ℝ) else 0))
      (16 / 10000) (by norm_num) (fun _ _ _ => prob_A_midRankBad_gt)
  have h5 : (unif Ω).real {k | TypicalKeySE (polys k.s) (polys k.e) ∧
      NoLowRankCollisions (matrixOf k.A) ∧
      200 * ((RootSet (polys k.s) (polys k.e)).card : ℝ) ^ 2 / (3329 : ℝ) ^ 68 <
        (RootExcess (matrixOf k.A) (polys k.s) (polys k.e) : ℝ)} ≤ (1 : ℝ) / 200 :=
    prob_keyCoins_of_fixed_se
      (fun A s e => NoLowRankCollisions A ∧ 200 * ((RootSet s e).card : ℝ) ^ 2 / (3329 : ℝ) ^ 68 < (RootExcess A s e : ℝ))
      (1 / 200) (by norm_num) (fun _ _ htyp => prob_A_rootExcess_gt htyp)
  have h6 : (unif Ω).real {k | TypicalKeySE (polys k.s) (polys k.e) ∧
      NoLowRankCollisions (matrixOf k.A) ∧
      5 * ((RootSet (polys k.s) (polys k.e)).filter (GoodRootRep (matrixOf k.A))).card <
        (RootSet (polys k.s) (polys k.e)).card} ≤ (385 : ℝ) / 10000 :=
    prob_keyCoins_of_fixed_se
      (fun A s e => NoLowRankCollisions A ∧ 5 * ((RootSet s e).filter (GoodRootRep A)).card < (RootSet s e).card)
      (385 / 10000) (by norm_num) (fun _ _ htyp => prob_A_badRootFrac_gt htyp)
  -- Union bound over all 6 failure events
  have htot : (unif Ω).real {k | ¬GoodKey512 k} ≤ (1 : ℝ) / 16 := by
    let S1 : Set Ω := {k | ¬UniqueAtBall512 (matrixOf k.A) (polys k.s) (polys k.e)}
    let S2 : Set Ω := {k | ¬TypicalKeySE (polys k.s) (polys k.e)}
    let S3 : Set Ω := {k | TypicalKeySE (polys k.s) (polys k.e) ∧ ¬NoLowRankCollisions (matrixOf k.A)}
    let S4 : Set Ω := {k | TypicalKeySE (polys k.s) (polys k.e) ∧
      (1 : ℝ) / 16 < avgFin (fun δ : DeltaSpace => if MidRankBad (matrixOf k.A) δ then (1 : ℝ) else 0)}
    let S5 : Set Ω := {k | TypicalKeySE (polys k.s) (polys k.e) ∧ NoLowRankCollisions (matrixOf k.A) ∧
      200 * ((RootSet (polys k.s) (polys k.e)).card : ℝ) ^ 2 / (3329 : ℝ) ^ 68 <
        (RootExcess (matrixOf k.A) (polys k.s) (polys k.e) : ℝ)}
    let S6 : Set Ω := {k | TypicalKeySE (polys k.s) (polys k.e) ∧ NoLowRankCollisions (matrixOf k.A) ∧
      5 * ((RootSet (polys k.s) (polys k.e)).filter (GoodRootRep (matrixOf k.A))).card <
        (RootSet (polys k.s) (polys k.e)).card}
    have hsub : {k : Ω | ¬GoodKey512 k} ⊆ S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ S6)))) := by
      intro k hk
      by_contra hnot
      simp only [S1, S2, S3, S4, S5, S6, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_and, not_lt] at hnot
      obtain ⟨hu, ht, hnlr, hmr, hre, hgf⟩ := hnot
      exact hk ⟨hu, ht, hnlr ht, hmr ht, hre ht (hnlr ht), hgf ht (hnlr ht)⟩
    have hu1 := (MeasureTheory.measureReal_mono (μ := unif Ω) hsub (measure_ne_top _ _)).trans
      (MeasureTheory.measureReal_union_le S1 (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ S6)))))
    have hu2 := MeasureTheory.measureReal_union_le (μ := unif Ω) S2 (S3 ∪ (S4 ∪ (S5 ∪ S6)))
    have hu3 := MeasureTheory.measureReal_union_le (μ := unif Ω) S3 (S4 ∪ (S5 ∪ S6))
    have hu4 := MeasureTheory.measureReal_union_le (μ := unif Ω) S4 (S5 ∪ S6)
    have hu5 := MeasureTheory.measureReal_union_le (μ := unif Ω) S5 S6
    have hpow83 : ((83 : ℝ) / 100) ^ (2 ^ 8) ≤ (1 : ℝ) / 100000 := by
      have h8 : ((83 : ℝ) / 100) ^ 8 ≤ (1 : ℝ) / 4 := by norm_num
      calc ((83 : ℝ) / 100) ^ (2 ^ 8) = (((83 : ℝ) / 100) ^ 8) ^ 32 := by ring
        _ ≤ ((1 : ℝ) / 4) ^ 32 := pow_le_pow_left₀ (by positivity) h8 32
        _ ≤ (1 : ℝ) / 100000 := by norm_num
    change (unif Ω).real S1 ≤ _ at h1
    change (unif Ω).real S2 ≤ _ at h2
    change (unif Ω).real S3 ≤ _ at h3
    change (unif Ω).real S4 ≤ _ at h4
    change (unif Ω).real S5 ≤ _ at h5
    change (unif Ω).real S6 ≤ _ at h6
    linarith
  rw [unif_real_eq_avgFin] at htot
  unfold avgFin at htot
  unfold Minimal.ForAllButFraction
  have hcard : (Nat.card {k : Ω // ¬GoodKey512 k} : ℝ) =
      ∑ k : Ω, if ¬GoodKey512 k then (1 : ℝ) else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  rw [hcard]
  exact (div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)).1 htot

/-! ### Part 3: Good-Key Single-Outer-Trial Lower Bound (`≥ 1 / 48000`) & 65536-Trial Amplification -/

/-- Single inner-trial witness predicate on `r1 : R1Space` for a side `(w0, w1, em)` with target `r_root`. -/
@[expose] def SideInnerOK (A : MatA) (r_root : RootSpace)
    (w0 w1 : Fin 274 → ℤ) (em : Fin 32 → ℤ) (r1 : R1Space) : Prop :=
  ∃ (u01 u02 u11 u12 : Fin 274 → ℤ) (e1 e2 : Fin 32 → ℤ),
    (u01 ∈ leaf274 ∧ u02 ∈ leaf274 ∧ u11 ∈ leaf274 ∧ u12 ∈ leaf274 ∧ e1 ∈ eLeaf32 ∧ e2 ∈ eLeaf32) ∧
    (u01 + u02 = w0 ∧ u11 + u12 = w1 ∧ e1 + e2 = em) ∧
    h1L A u01 + h1R A u11 = r1 ∧
    (tbl1Unique A u01 ∧ tbl1Unique A u02) ∧
    ((allL1 A r1).card ≤ paramCap1 ∧ (allL1 A (splitR1 r_root - r1)).card ≤ paramCap1) ∧
    (allTbl2Bucket A r1 (h2Val A u01 u11 e1)).card ≤ paramK2 ∧
    (allL2Tuples A r_root r1).card ≤ paramCap2 - paramCap1 * eLeaf32.card

/-- **Lemma 3.1 (`prob_sideInnerOK_ge`)**:
For any balanced side `(w0, w1, em)` satisfying `GoodSideRep A w0 w1 em`, a uniform `r1 : R1Space`
satisfies `SideInnerOK A (hFull A w0 w1 em) w0 w1 em r1` with probability `≥ 550 / 100000`! -/
private lemma prob_sideInnerOK_ge {A : MatA} {w0 w1 : Fin 274 → ℤ} {em : Fin 32 → ℤ}
    (hw0 : (∀ i, (w0 i).natAbs ≤ 2) ∧ 136 ≤ countAbs w0 1 ∧ 100 ≤ countAbs w0 0 ∧
           countAbs w0 2 + (countAbs w0 1 + 1) / 2 + 17 ≤ 123)
    (hw1 : (∀ i, (w1 i).natAbs ≤ 2) ∧ 136 ≤ countAbs w1 1 ∧ 100 ≤ countAbs w1 0 ∧
           countAbs w1 2 + (countAbs w1 1 + 1) / 2 + 17 ≤ 123)
    (hem : (∀ i, (em i).natAbs ≤ 2) ∧ l1Norm em ≤ 24)
    (hgood : GoodSideRep A w0 w1 em) :
    (550 : ℝ) / 100000 ≤
      avgFin (fun r1 : R1Space => if SideInnerOK A (hFull A w0 w1 em) w0 w1 em r1 then (1 : ℝ) else 0) := by
  let r_root := hFull A w0 w1 em
  let M := midReps274 w0 ×ˢ midReps274 w1
  let G := GoodMid A w0 w1 em
  have hM_ge : 3329 ^ 36 ≤ M.card := by
    have h0 := card_midReps274_ge hw0.1 hw0.2.1 hw0.2.2.1
    have h1 := card_midReps274_ge hw1.1 hw1.2.1 hw1.2.2.1
    have hmul : 3329 ^ 18 * 3329 ^ 18 ≤ (midReps274 w0).card * (midReps274 w1).card :=
      Nat.mul_le_mul h0 h1
    rw [← pow_add] at hmul
    simpa [M, Finset.card_product] using hmul
  have hM_pos : (0 : ℝ) < (M.card : ℝ) := by
    have : 0 < 3329 ^ 36 := by positivity
    exact_mod_cast (this.trans_le hM_ge)
  have hG_sub : G ⊆ M := Finset.filter_subset _ _
  have hG_le : G.card ≤ M.card := Finset.card_le_card hG_sub
  have hG_ge : (31 : ℝ) / 32 * (M.card : ℝ) ≤ (G.card : ℝ) := by
    have h2 : 32 * (M.card - G.card) ≤ M.card := hgood.2.1
    have h2R : 32 * ((M.card : ℝ) - (G.card : ℝ)) ≤ (M.card : ℝ) := by
      have hcast : ((M.card - G.card : ℕ) : ℝ) = (M.card : ℝ) - (G.card : ℝ) := Nat.cast_sub hG_le
      have h2' : (32 * (M.card - G.card) : ℕ) ≤ M.card := h2
      have h2'' : (32 : ℝ) * ((M.card - G.card : ℕ) : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast h2'
      rwa [hcast] at h2''
    linarith
  have hcard_R1 : (Fintype.card R1Space : ℝ) = (3329 : ℝ) ^ 36 := by
    unfold R1Space
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    norm_num
  -- Step A: Paley-Zygmund on `π ∈ G ↦ h1L A π.1.1 + h1R A π.2.1 : R1Space`!
  let hitG (r1 : R1Space) : Prop := ∃ π ∈ G, h1L A π.1.1 + h1R A π.2.1 = r1
  have hPZ : (727 : ℝ) / 100000 ≤ avgFin (fun r1 : R1Space => if hitG r1 then (1 : ℝ) else 0) := by
    let f1 := fun π : ((Fin 274 → ℤ) × (Fin 274 → ℤ)) × ((Fin 274 → ℤ) × (Fin 274 → ℤ)) =>
      h1L A π.1.1 + h1R A π.2.1
    have hpz0 := paley_zygmund_map G f1
    let D : ℝ := (G.card : ℝ) + (((G ×ˢ G).filter fun p => p.1 ≠ p.2 ∧ f1 p.1 = f1 p.2).card : ℝ)
    have hpz : (G.card : ℝ) ^ 2 ≤ ((Finset.univ.filter hitG).card : ℝ) * D := by
      refine hpz0.trans_eq (congrArg₂ (· * ·) ?_ ?_)
      · exact_mod_cast congrArg Finset.card (Finset.ext fun b => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
      · exact congrArg ((G.card : ℝ) + ·) (by
          exact_mod_cast congrArg Finset.card (Finset.ext fun p => by
            simp only [Finset.mem_filter]))
    have hex_le : (((G ×ˢ G).filter fun p => p.1 ≠ p.2 ∧ f1 p.1 = f1 p.2).card : ℝ) ≤
        (Mid2Excess A w0 w1 : ℝ) := by
      have hsub : ((G ×ˢ G).filter fun p => p.1 ≠ p.2 ∧ f1 p.1 = f1 p.2) ⊆
          (M ×ˢ M).filter fun p => p.1 ≠ p.2 ∧ h1L A p.1.1.1 + h1R A p.1.2.1 = h1L A p.2.1.1 + h1R A p.2.2.1 := by
        intro p hp
        obtain ⟨hpG, hne, heq⟩ := Finset.mem_filter.1 hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.1 hpG
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hG_sub h1, hG_sub h2⟩, hne, heq⟩
      exact_mod_cast Finset.card_le_card hsub
    have hden_le : (3329 : ℝ) ^ 36 * D ≤ 129 * (M.card : ℝ) ^ 2 := by
      have h3329_le : (3329 : ℝ) ^ 36 ≤ (M.card : ℝ) := by exact_mod_cast hM_ge
      have hG_leR : (G.card : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast hG_le
      have hMid : (Mid2Excess A w0 w1 : ℝ) ≤ 128 * ((M.card : ℝ) ^ 2 / (3329 : ℝ) ^ 36) := hgood.1
      have h3329_pos : (0 : ℝ) < (3329 : ℝ) ^ 36 := by positivity
      calc (3329 : ℝ) ^ 36 * D
          ≤ (3329 : ℝ) ^ 36 * ((M.card : ℝ) + 128 * ((M.card : ℝ) ^ 2 / (3329 : ℝ) ^ 36)) :=
            mul_le_mul_of_nonneg_left (add_le_add hG_leR (hex_le.trans hMid)) h3329_pos.le
        _ = (3329 : ℝ) ^ 36 * (M.card : ℝ) + 128 * (M.card : ℝ) ^ 2 := by field_simp
        _ ≤ (M.card : ℝ) * (M.card : ℝ) + 128 * (M.card : ℝ) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right h3329_le hM_pos.le) le_rfl
        _ = 129 * (M.card : ℝ) ^ 2 := by ring
    have hG_sq : ((31 : ℝ) / 32) ^ 2 * (M.card : ℝ) ^ 2 ≤ (G.card : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (mul_nonneg (by norm_num) hM_pos.le) hG_ge 2; rwa [mul_pow] at h1
    have hcard_eq : avgFin (fun r1 : R1Space => if hitG r1 then (1 : ℝ) else 0) =
        ((Finset.univ.filter hitG).card : ℝ) / (3329 : ℝ) ^ 36 := by
      unfold avgFin; rw [hcard_R1, Finset.sum_boole]
    rw [hcard_eq]
    have hD_pos : (0 : ℝ) < D := by
      have : (0 : ℝ) < (G.card : ℝ) := by linarith
      dsimp only [D]
      linarith [Nat.cast_nonneg (α := ℝ) ((G ×ˢ G).filter fun p => p.1 ≠ p.2 ∧ f1 p.1 = f1 p.2).card]
    have h3329_pos : (0 : ℝ) < (3329 : ℝ) ^ 36 := by positivity
    have hbound : ((31 : ℝ) / 32) ^ 2 / 129 ≤ ((Finset.univ.filter hitG).card : ℝ) / (3329 : ℝ) ^ 36 := by
      rw [div_le_div_iff₀ (by norm_num) h3329_pos]
      have hmul : ((31 : ℝ) / 32) ^ 2 * ((3329 : ℝ) ^ 36 * D) ≤
          129 * (((Finset.univ.filter hitG).card : ℝ) * D) := by
        calc ((31 : ℝ) / 32) ^ 2 * ((3329 : ℝ) ^ 36 * D)
            ≤ ((31 : ℝ) / 32) ^ 2 * (129 * (M.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hden_le (by positivity)
          _ = 129 * (((31 : ℝ) / 32) ^ 2 * (M.card : ℝ) ^ 2) := by ring
          _ ≤ 129 * (G.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hG_sq (by norm_num)
          _ ≤ 129 * (((Finset.univ.filter hitG).card : ℝ) * D) :=
              mul_le_mul_of_nonneg_left hpz (by norm_num)
      have hfac : (((31 : ℝ) / 32) ^ 2 * (3329 : ℝ) ^ 36) * D ≤
          (((Finset.univ.filter hitG).card : ℝ) * 129) * D := by linarith
      exact le_of_mul_le_mul_right hfac hD_pos
    exact (show (727 : ℝ) / 100000 ≤ ((31 : ℝ) / 32) ^ 2 / 129 by norm_num).trans hbound
  -- Step B: Deterministic Markov on |allL1 A r1| > paramCap1 (≤ 33 / 100000) and |allL1 A (splitR1 - r1)| > paramCap1
  have hL1_avg : avgFin (fun r1 : R1Space => ((allL1 A r1).card : ℝ)) =
      (leaf274.card : ℝ) ^ 2 / (3329 : ℝ) ^ 36 := by
    unfold avgFin; rw [hcard_R1]
    refine congrArg (· / ((3329 : ℝ) ^ 36)) ?_
    have hnat : ∑ r1 : R1Space, (allL1 A r1).card = leaf274.card ^ 2 := by
      rw [← Finset.card_biUnion]
      · rw [sq, ← Finset.card_product]
        apply congrArg Finset.card; ext p
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, allL1, Finset.mem_filter]
        exact ⟨fun ⟨_, hm, _⟩ => hm, fun hm => ⟨_, hm, rfl⟩⟩
      · intro r1 _ r1' _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro p h1 h2; exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [← Nat.cast_sum]; exact_mod_cast hnat
  have hCap1_pos : (0 : ℝ) < (paramCap1 : ℝ) := by rw [paramCap1]; positivity
  have hL1_bad : avgFin (fun r1 : R1Space => if paramCap1 < (allL1 A r1).card then (1 : ℝ) else 0) ≤
      (33 : ℝ) / 100000 := by
    have h1 := avgFin_markov_gt (fun r1 : R1Space => ((allL1 A r1).card : ℝ))
      (fun _ => Nat.cast_nonneg _) hCap1_pos
    have hsame : avgFin (fun r1 : R1Space => if paramCap1 < (allL1 A r1).card then (1 : ℝ) else 0) =
        avgFin (fun r1 : R1Space => if (paramCap1 : ℝ) < ((allL1 A r1).card : ℝ) then (1 : ℝ) else 0) :=
      congrArg avgFin (funext fun r1 => by simp only [Nat.cast_lt])
    rw [hsame]; refine h1.trans ?_
    rw [hL1_avg, div_div]
    linarith [num_L1_over_le]
  have hL1_bad2 : avgFin (fun r1 : R1Space =>
      if paramCap1 < (allL1 A (splitR1 r_root - r1)).card then (1 : ℝ) else 0) ≤ (33 : ℝ) / 100000 := by
    let bij : R1Space ≃ R1Space :=
      ⟨fun r => splitR1 r_root - r, fun r => splitR1 r_root - r,
       fun r => sub_sub_cancel _ _, fun r => sub_sub_cancel _ _⟩
    have heq := avgFin_equiv bij (fun r1 : R1Space => if paramCap1 < (allL1 A r1).card then (1 : ℝ) else 0)
    exact (le_of_eq heq).trans hL1_bad
  -- Step C: GoodSideRep Markov on |allL2Tuples A r_root r1| > Cap2 - Cap1 * |eLeaf32| (≤ 110 / 100000)
  have hCap2_pos : (0 : ℝ) < ((paramCap2 - paramCap1 * eLeaf32.card : ℕ) : ℝ) := by
    have hle : paramCap1 * eLeaf32.card + 1 ≤ paramCap2 := by
      have h1 : eLeaf32.card ≤ 1186 * 2 ^ 30 := by rw [card_eLeaf32_eq]; norm_num
      have h2 : 1186 * 2 ^ 30 + 1 ≤ 2 ^ 74 := by norm_num
      calc paramCap1 * eLeaf32.card + 1
          ≤ 2 ^ 373 * (1186 * 2 ^ 30) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) 1
        _ ≤ 2 ^ 373 * (1186 * 2 ^ 30) + 2 ^ 373 := Nat.add_le_add_left (Nat.one_le_pow _ _ (by norm_num)) _
        _ = 2 ^ 373 * (1186 * 2 ^ 30 + 1) := by ring
        _ ≤ 2 ^ 373 * 2 ^ 74 := Nat.mul_le_mul_left _ h2
        _ = 2 ^ 447 := by rw [← pow_add]
        _ = paramCap2 := rfl
    exact_mod_cast (show 0 < paramCap2 - paramCap1 * eLeaf32.card by omega)
  have hL2_bad : avgFin (fun r1 : R1Space =>
      if paramCap2 - paramCap1 * eLeaf32.card < (allL2Tuples A r_root r1).card then (1 : ℝ) else 0) ≤
      (110 : ℝ) / 100000 := by
    have h1 := avgFin_markov_gt (fun r1 : R1Space => ((allL2Tuples A r_root r1).card : ℝ))
      (fun _ => Nat.cast_nonneg _) hCap2_pos
    have hsame : avgFin (fun r1 : R1Space =>
          if paramCap2 - paramCap1 * eLeaf32.card < (allL2Tuples A r_root r1).card then (1 : ℝ) else 0) =
        avgFin (fun r1 : R1Space =>
          if ((paramCap2 - paramCap1 * eLeaf32.card : ℕ) : ℝ) < ((allL2Tuples A r_root r1).card : ℝ)
          then (1 : ℝ) else 0) :=
      congrArg avgFin (funext fun r1 => by simp only [Nat.cast_lt])
    rw [hsame]
    exact h1.trans ((div_le_div_of_nonneg_right hgood.2.2 hCap2_pos.le).trans num_L2_over_le)
  -- Step D: Pointwise union bound!
  have hpt : ∀ r1 : R1Space,
      (if hitG r1 then (1 : ℝ) else 0) ≤
      (if SideInnerOK A r_root w0 w1 em r1 then (1 : ℝ) else 0) +
      (if paramCap1 < (allL1 A r1).card then (1 : ℝ) else 0) +
      (if paramCap1 < (allL1 A (splitR1 r_root - r1)).card then (1 : ℝ) else 0) +
      (if paramCap2 - paramCap1 * eLeaf32.card < (allL2Tuples A r_root r1).card then (1 : ℝ) else 0) := by
    intro r1
    by_cases hN : hitG r1
    · by_cases h1 : paramCap1 < (allL1 A r1).card
      · simp only [hN, h1, ↓reduceIte]
        have a : (0 : ℝ) ≤ if SideInnerOK A r_root w0 w1 em r1 then 1 else 0 := by split_ifs <;> norm_num
        have b : (0 : ℝ) ≤ if paramCap1 < (allL1 A (splitR1 r_root - r1)).card then 1 else 0 := by split_ifs <;> norm_num
        have c : (0 : ℝ) ≤ if paramCap2 - paramCap1 * eLeaf32.card < (allL2Tuples A r_root r1).card then 1 else 0 := by split_ifs <;> norm_num
        linarith
      · by_cases h2 : paramCap1 < (allL1 A (splitR1 r_root - r1)).card
        · simp only [hN, h1, h2, ↓reduceIte]
          have a : (0 : ℝ) ≤ if SideInnerOK A r_root w0 w1 em r1 then 1 else 0 := by split_ifs <;> norm_num
          have c : (0 : ℝ) ≤ if paramCap2 - paramCap1 * eLeaf32.card < (allL2Tuples A r_root r1).card then 1 else 0 := by split_ifs <;> norm_num
          linarith
        · by_cases h3 : paramCap2 - paramCap1 * eLeaf32.card < (allL2Tuples A r_root r1).card
          · simp only [hN, h1, h2, h3, ↓reduceIte]
            have a : (0 : ℝ) ≤ if SideInnerOK A r_root w0 w1 em r1 then 1 else 0 := by split_ifs <;> norm_num
            linarith
          · have hok : SideInnerOK A r_root w0 w1 em r1 := by
              obtain ⟨π, hπG, hπhit⟩ := hN
              obtain ⟨hπM, hu1, hu2, hb2⟩ := Finset.mem_filter.1 hπG
              have h0 := mem_midReps274_spec hw0.1 hw0.2.2.2 (Finset.mem_product.1 hπM).1
              have h1' := mem_midReps274_spec hw1.1 hw1.2.2.2 (Finset.mem_product.1 hπM).2
              have hesp := detESplit_spec hem.1 hem.2
              refine ⟨π.1.1, π.1.2, π.2.1, π.2.2, (detESplit em).1, (detESplit em).2,
                ⟨h0.2.1, h0.2.2, h1'.2.1, h1'.2.2, hesp.1, hesp.2.1⟩,
                ⟨h0.1, h1'.1, hesp.2.2⟩, hπhit, ⟨hu1, hu2⟩,
                ⟨not_lt.1 h1, not_lt.1 h2⟩, ?_, not_lt.1 h3⟩
              rwa [hπhit] at hb2
            simp only [hN, hok, h1, h2, h3, ↓reduceIte]; norm_num
    · simp only [hN, ↓reduceIte]
      have a : (0 : ℝ) ≤ if SideInnerOK A r_root w0 w1 em r1 then 1 else 0 := by split_ifs <;> norm_num
      have b : (0 : ℝ) ≤ if paramCap1 < (allL1 A r1).card then 1 else 0 := by split_ifs <;> norm_num
      have c : (0 : ℝ) ≤ if paramCap1 < (allL1 A (splitR1 r_root - r1)).card then 1 else 0 := by split_ifs <;> norm_num
      have d : (0 : ℝ) ≤ if paramCap2 - paramCap1 * eLeaf32.card < (allL2Tuples A r_root r1).card then 1 else 0 := by split_ifs <;> norm_num
      linarith
  have havg := avgFin_mono hpt
  rw [avgFin_add, avgFin_add, avgFin_add] at havg
  linarith

/-- **Lemma 3.2 (`prob_exists_256_ge`)**:
If `P : R1Space → Prop` holds with probability `≥ 550 / 100000`, then across `paramT1 = 256`
independent draws, `∃ t, P (r1s t)` holds with probability `≥ 740 / 1000`! -/
private lemma prob_exists_256_ge (P : R1Space → Prop)
    (hp : (550 : ℝ) / 100000 ≤ avgFin (fun r1 : R1Space => if P r1 then (1 : ℝ) else 0)) :
    (740 : ℝ) / 1000 ≤
      avgFin (fun r1s : Fin paramT1 → R1Space => if ∃ t, P (r1s t) then (1 : ℝ) else 0) := by
  have hcompl : avgFin (fun r1s : Fin paramT1 → R1Space => if ∃ t, P (r1s t) then (1 : ℝ) else 0) +
      avgFin (fun r1s : Fin paramT1 → R1Space => if ∀ t, ¬P (r1s t) then (1 : ℝ) else 0) = 1 := by
    rw [← avgFin_add]
    have hpt : ∀ r1s : Fin paramT1 → R1Space,
        (if ∃ t, P (r1s t) then (1 : ℝ) else 0) + (if ∀ t, ¬P (r1s t) then (1 : ℝ) else 0) = 1 := by
      intro r1s
      by_cases h : ∃ t, P (r1s t)
      · have hnot : ¬∀ t, ¬P (r1s t) := by push Not; exact h
        simp [h, hnot]
      · have hall : ∀ t, ¬P (r1s t) := by push Not at h; exact h
        simp [h, hall]
    simp_rw [hpt]; exact avgFin_const 1
  have hpow_eq := avgFin_pi_forall_not (m := paramT1) P
  have hle1 : 1 - avgFin (fun r1 : R1Space => if P r1 then (1 : ℝ) else 0) ≤ (1989 : ℝ) / 2000 := by
    linarith
  have hnn : 0 ≤ 1 - avgFin (fun r1 : R1Space => if P r1 then (1 : ℝ) else 0) := by
    have hle_one : avgFin (fun r1 : R1Space => if P r1 then (1 : ℝ) else 0) ≤ 1 :=
      (avgFin_mono fun r1 => by split_ifs <;> norm_num).trans_eq (avgFin_const 1)
    linarith
  have hpow_le : ((1989 : ℝ) / 2000) ^ paramT1 ≤ (260 : ℝ) / 1000 := by
    have h16 : ((1989 : ℝ) / 2000) ^ 16 ≤ (916 : ℝ) / 1000 := by norm_num
    have h64 : ((916 : ℝ) / 1000) ^ 4 ≤ (705 : ℝ) / 1000 := by norm_num
    have h256 : ((705 : ℝ) / 1000) ^ 4 ≤ (260 : ℝ) / 1000 := by norm_num
    calc ((1989 : ℝ) / 2000) ^ paramT1
        = ((((1989 : ℝ) / 2000) ^ 16) ^ 4) ^ 4 := by unfold paramT1; ring
      _ ≤ (((916 : ℝ) / 1000) ^ 4) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h16 4) 4
      _ ≤ ((705 : ℝ) / 1000) ^ 4 := pow_le_pow_left₀ (by positivity) h64 4
      _ ≤ (260 : ℝ) / 1000 := h256
  have hmiss : avgFin (fun r1s : Fin paramT1 → R1Space => if ∀ t, ¬P (r1s t) then (1 : ℝ) else 0) ≤
      (260 : ℝ) / 1000 := by
    rw [hpow_eq]
    exact (pow_le_pow_left₀ hnn hle1 paramT1).trans hpow_le
  linarith

/-- Single-coordinate `bucket8` crossing count: `|{x : ZMod 3329 | bucket8 (v + x + d) ≠ bucket8 (v + x)}| ≤ 8 * |d|`. -/
private lemma bucket8_crossing_card_le (v : ZMod 3329) (d : ℤ) :
    ((Finset.univ : Finset (ZMod 3329)).filter fun x =>
      bucket8 (v + x + (d : ZMod 3329)) ≠ bucket8 (v + x)).card ≤ 8 * d.natAbs := by
  -- Step 1: single-step `+1` crosses bucket boundaries at most 8 times!
  have hstep1 : ((Finset.univ : Finset (ZMod 3329)).filter fun y =>
      bucket8 (y + 1) ≠ bucket8 y).card ≤ 8 := by
    let B : Finset ℕ := {416, 833, 1250, 1667, 2084, 2501, 2918, 3328}
    have hB : B.card ≤ 8 := by decide
    have hinj : Set.InjOn (fun y : ZMod 3329 => y.val)
        (((Finset.univ : Finset (ZMod 3329)).filter fun y => bucket8 (y + 1) ≠ bucket8 y) : Set _) :=
      fun a _ b _ h => ZMod.val_injective 3329 h
    have hsub : ((Finset.univ : Finset (ZMod 3329)).filter fun y => bucket8 (y + 1) ≠ bucket8 y).image
        (fun y : ZMod 3329 => y.val) ⊆ B := by
      intro m hm
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hm
      have hne := (Finset.mem_filter.1 hy).2
      have hne' : (y + 1).val / 417 ≠ y.val / 417 := fun h => hne (Fin.ext h)
      have hval : (y + 1).val = (y.val + 1) % 3329 := ZMod.val_add y 1
      have hlt : y.val < 3329 := y.val_lt
      simp only [B, Finset.mem_insert, Finset.mem_singleton]
      omega
    calc ((Finset.univ : Finset (ZMod 3329)).filter fun y => bucket8 (y + 1) ≠ bucket8 y).card
        = (((Finset.univ : Finset (ZMod 3329)).filter fun y => bucket8 (y + 1) ≠ bucket8 y).image
            (fun y : ZMod 3329 => y.val)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ B.card := Finset.card_le_card hsub
      _ ≤ 8 := hB
  -- Step 2: natural shift `k : ℕ` crosses at most `8 * k` times by induction!
  have hnat : ∀ k : ℕ, ((Finset.univ : Finset (ZMod 3329)).filter fun y =>
      bucket8 (y + (k : ZMod 3329)) ≠ bucket8 y).card ≤ 8 * k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hsub : ((Finset.univ : Finset (ZMod 3329)).filter fun y =>
            bucket8 (y + ((k + 1 : ℕ) : ZMod 3329)) ≠ bucket8 y) ⊆
          ((Finset.univ : Finset (ZMod 3329)).filter fun y =>
            bucket8 (y + (k : ZMod 3329)) ≠ bucket8 y) ∪
          ((Finset.univ : Finset (ZMod 3329)).filter fun y =>
            bucket8 ((y + (k : ZMod 3329)) + 1) ≠ bucket8 (y + (k : ZMod 3329))) := by
        intro y hy
        have hne := (Finset.mem_filter.1 hy).2
        push_cast at hne
        rw [← add_assoc] at hne
        by_cases h1 : bucket8 (y + (k : ZMod 3329)) ≠ bucket8 y
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
        · push Not at h1
          exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h2 => hne (h2.trans h1)⟩)
      have hshift : ((Finset.univ : Finset (ZMod 3329)).filter fun y =>
            bucket8 ((y + (k : ZMod 3329)) + 1) ≠ bucket8 (y + (k : ZMod 3329))).card =
          ((Finset.univ : Finset (ZMod 3329)).filter fun y => bucket8 (y + 1) ≠ bucket8 y).card := by
        refine Finset.card_bij (fun y _ => y + (k : ZMod 3329))
          (fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2⟩)
          (fun a _ b _ h => add_right_cancel h)
          (fun y hy => ⟨y - (k : ZMod 3329), Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            rw [sub_add_cancel]; exact (Finset.mem_filter.1 hy).2⟩, sub_add_cancel _ _⟩)
      calc _ ≤ _ + _ := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        _ ≤ 8 * k + 8 := Nat.add_le_add ih (by rw [hshift]; exact hstep1)
        _ = 8 * (k + 1) := by ring
  -- Step 3: reindex `y = v + x` and handle sign of `d : ℤ`!
  have hreidx : ((Finset.univ : Finset (ZMod 3329)).filter fun x =>
        bucket8 (v + x + (d : ZMod 3329)) ≠ bucket8 (v + x)).card =
      ((Finset.univ : Finset (ZMod 3329)).filter fun y =>
        bucket8 (y + (d : ZMod 3329)) ≠ bucket8 y).card :=
    Finset.card_bij (fun x _ => v + x)
      (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩)
      (fun a _ b _ h => add_left_cancel h)
      (fun y hy => ⟨y - v, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [add_sub_cancel]; exact (Finset.mem_filter.1 hy).2⟩, add_sub_cancel _ _⟩)
  rw [hreidx]
  rcases Int.natAbs_eq d with hd | hd
  · have hcast : (d : ZMod 3329) = (d.natAbs : ZMod 3329) := by
      conv_lhs => rw [hd]
      exact Int.cast_natCast _
    rw [hcast]; exact hnat d.natAbs
  · have hcast : (d : ZMod 3329) = -((d.natAbs : ZMod 3329)) := by
      conv_lhs => rw [hd]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [hcast]
    have hneg : ((Finset.univ : Finset (ZMod 3329)).filter fun y =>
          bucket8 (y + -(d.natAbs : ZMod 3329)) ≠ bucket8 y).card =
        ((Finset.univ : Finset (ZMod 3329)).filter fun y =>
          bucket8 (y + (d.natAbs : ZMod 3329)) ≠ bucket8 y).card :=
      Finset.card_bij (fun y _ => y + -(d.natAbs : ZMod 3329))
        (fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          have h := (Finset.mem_filter.1 hy).2
          rw [neg_add_cancel_right]; exact h.symm⟩)
        (fun a _ b _ h => add_right_cancel h)
        (fun y hy => ⟨y + (d.natAbs : ZMod 3329), Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [add_neg_cancel_right]; exact (Finset.mem_filter.1 hy).2.symm⟩, add_neg_cancel_right _ _⟩)
    rw [hneg]; exact hnat d.natAbs

/-- **Lemma 3.3 (`prob_no_crossing_ge`)**:
For any `TypicalKeySE s e` and root split `(w0L, w0R, w1L, w1R)` of `(vecHalf 0 s e, vecHalf 1 s e)`,
a uniform `δ : DeltaSpace` avoids ALL 148 `bucket8` boundary crossings with probability `≥ 1841 / 3329`! -/
private lemma prob_no_crossing_ge {A : MatA} {s e : Fin 2 → Negacyclic ℤ (2 ^ 8)}
    (htyp : TypicalKeySE s e)
    {w0L w0R w1L w1R : Fin 274 → ℤ}
    (h0 : w0L + w0R = vecHalf 0 s e) (h1 : w1L + w1R = vecHalf 1 s e) :
    (1841 : ℝ) / 3329 ≤
      avgFin (fun δ : DeltaSpace =>
        if bucket8Vec (tRoot (MLWE.sample A s e) - projRoot A (sOfPair w0R w1R) + δ) =
           bucket8Vec (projRoot A (sOfPair w0L w1L) + δ)
        then (1 : ℝ) else 0) := by
  let sL := sOfPair w0L w1L
  let sR := sOfPair w0R w1R
  have hs_sum : sL + sR = s := by
    dsimp only [sL, sR]; rw [← sOfPair_add, h0, h1, sOfPair_vecHalf]
  -- Exact coordinate identity: (tRoot t - projRoot A sR) i j = projRoot A sL i j + (e i).coefficients (34 + j)
  have hcoord_eq : ∀ i j,
      (tRoot (MLWE.sample A s e) - projRoot A sR) i j =
      projRoot A sL i j + ((e i).coefficients ⟨34 + j.1, by omega⟩ : ZMod 3329) := by
    intro i j
    simp only [Pi.sub_apply, tRoot, projRoot, matBlock, blockProj, MLWE.sample, Pi.add_apply,
      map_add, Negacyclic.coefficients_reduce]
    have hmul : (A *ᵥ reduceVector 3329 s) i =
        (A *ᵥ reduceVector 3329 sL) i + (A *ᵥ reduceVector 3329 sR) i := by
      have : reduceVector 3329 s = reduceVector 3329 sL + reduceVector 3329 sR := by
        rw [← hs_sum]; funext k; exact map_add _ _ _
      rw [this, Matrix.mulVec_add]; rfl
    rw [hmul, map_add, Pi.add_apply]
    ring
  -- Complement bound: Pr_δ[∃ (i, j), bucket8 differs] ≤ ∑_{i, j} Pr_{δ_{i,j}}[differs] ≤ 8 * l1Norm(vecERoot) / 3329!
  have hmiss : avgFin (fun δ : DeltaSpace =>
      if bucket8Vec (tRoot (MLWE.sample A s e) - projRoot A sR + δ) ≠
         bucket8Vec (projRoot A sL + δ) then (1 : ℝ) else 0) ≤ (1488 : ℝ) / 3329 := by
    have hpt : ∀ δ : DeltaSpace,
        (if bucket8Vec (tRoot (MLWE.sample A s e) - projRoot A sR + δ) ≠
            bucket8Vec (projRoot A sL + δ) then (1 : ℝ) else 0) ≤
        ∑ p : Fin 2 × Fin 74,
          if bucket8 (projRoot A sL p.1 p.2 + δ p.1 p.2 +
              ((e p.1).coefficients ⟨34 + p.2.1, by omega⟩ : ZMod 3329)) ≠
             bucket8 (projRoot A sL p.1 p.2 + δ p.1 p.2)
          then (1 : ℝ) else 0 := by
      intro δ
      by_cases heq : bucket8Vec (tRoot (MLWE.sample A s e) - projRoot A sR + δ) =
          bucket8Vec (projRoot A sL + δ)
      · simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte]
        have hex : ∃ p : Fin 2 × Fin 74,
            bucket8 (projRoot A sL p.1 p.2 + δ p.1 p.2 +
              ((e p.1).coefficients ⟨34 + p.2.1, by omega⟩ : ZMod 3329)) ≠
            bucket8 (projRoot A sL p.1 p.2 + δ p.1 p.2) := by
          by_contra hall; push Not at hall; apply heq
          funext i j; unfold bucket8Vec
          have h := hall (i, j)
          simp only [Pi.add_apply]
          rw [hcoord_eq i j]
          have hcomm : projRoot A sL i j + ((e i).coefficients ⟨34 + j.1, by omega⟩ : ZMod 3329) + δ i j =
              projRoot A sL i j + δ i j + ((e i).coefficients ⟨34 + j.1, by omega⟩ : ZMod 3329) := by ring
          rw [hcomm]; exact h
        obtain ⟨p0, hp0⟩ := hex
        have hle := Finset.single_le_sum
          (f := fun p : Fin 2 × Fin 74 =>
            if bucket8 (projRoot A sL p.1 p.2 + δ p.1 p.2 +
                ((e p.1).coefficients ⟨34 + p.2.1, by omega⟩ : ZMod 3329)) ≠
               bucket8 (projRoot A sL p.1 p.2 + δ p.1 p.2) then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ p0)
        simpa only [hp0, ne_eq, not_false_eq_true, ↓reduceIte] using hle
    refine (avgFin_mono hpt).trans ?_
    rw [avgFin_sum]
    -- Each coordinate marginal equals (card crossing) / 3329 ≤ 8 * |e_coord| / 3329!
    have hcoord_avg : ∀ p : Fin 2 × Fin 74,
        avgFin (fun δ : DeltaSpace =>
          if bucket8 (projRoot A sL p.1 p.2 + δ p.1 p.2 +
              ((e p.1).coefficients ⟨34 + p.2.1, by omega⟩ : ZMod 3329)) ≠
             bucket8 (projRoot A sL p.1 p.2 + δ p.1 p.2)
          then (1 : ℝ) else 0) ≤
        (8 * (((e p.1).coefficients ⟨34 + p.2.1, by omega⟩).natAbs : ℝ)) / 3329 := by
      intro p
      let g (x : ZMod 3329) : ℝ :=
        if bucket8 (projRoot A sL p.1 p.2 + x +
            ((e p.1).coefficients ⟨34 + p.2.1, by omega⟩ : ZMod 3329)) ≠
           bucket8 (projRoot A sL p.1 p.2 + x) then (1 : ℝ) else 0
      let eqv : DeltaSpace ≃ ZMod 3329 × ({q : Fin 2 × Fin 74 // q ≠ p} → ZMod 3329) :=
        ⟨fun δ => (δ p.1 p.2, fun q => δ q.1.1 q.1.2),
         fun z i j => if h : (i, j) = p then z.1 else z.2 ⟨(i, j), h⟩,
         fun δ => by
           funext i j; dsimp only
           by_cases h : (i, j) = p
           · simp only [h, ↓reduceDIte]; cases h; rfl
           · simp only [h, ↓reduceDIte],
         fun z => Prod.ext (by simp) (by funext q; simp [q.2])⟩
      have hmarg : avgFin (fun δ : DeltaSpace => g (δ p.1 p.2)) = avgFin g := by
        have h1 := avgFin_equiv eqv.symm (fun δ : DeltaSpace => g (δ p.1 p.2))
        rw [← h1]
        have h2 : avgFin (fun z : ZMod 3329 × ({q : Fin 2 × Fin 74 // q ≠ p} → ZMod 3329) =>
            g (eqv.symm z p.1 p.2)) =
            avgFin (fun z : ZMod 3329 × ({q : Fin 2 × Fin 74 // q ≠ p} → ZMod 3329) => g z.1 * (1 : ℝ)) := by
          congr 1; funext z; simp [eqv]
        rw [h2, avgFin_prod_mul g (fun _ => (1 : ℝ)), avgFin_const 1, mul_one]
      change avgFin (fun δ : DeltaSpace => g (δ p.1 p.2)) ≤ _
      rw [hmarg]; unfold avgFin g
      rw [ZMod.card, Finset.sum_boole]
      have hbc := bucket8_crossing_card_le (projRoot A sL p.1 p.2) ((e p.1).coefficients ⟨34 + p.2.1, by omega⟩)
      have hbcR : (((Finset.univ : Finset (ZMod 3329)).filter fun x =>
          bucket8 (projRoot A sL p.1 p.2 + x + ((e p.1).coefficients ⟨34 + p.2.1, by omega⟩ : ZMod 3329)) ≠
          bucket8 (projRoot A sL p.1 p.2 + x)).card : ℝ) ≤
          8 * (((e p.1).coefficients ⟨34 + p.2.1, by omega⟩).natAbs : ℝ) := by exact_mod_cast hbc
      exact div_le_div_of_nonneg_right hbcR (by norm_num)
    refine (Finset.sum_le_sum fun p _ => hcoord_avg p).trans ?_
    rw [← Finset.sum_div, ← Finset.mul_sum]
    have hl1_eq : (∑ p : Fin 2 × Fin 74, (((e p.1).coefficients ⟨34 + p.2.1, by omega⟩).natAbs : ℝ)) =
        (l1Norm (vecERoot s e) : ℝ) := by
      let eqv148 : Fin 2 × Fin 74 ≃ Fin 148 :=
        ⟨fun p => ⟨p.1.1 * 74 + p.2.1, by omega⟩,
         fun k => (⟨k.1 / 74, by omega⟩, ⟨k.1 % 74, by omega⟩),
         fun p => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)),
         fun k => Fin.ext (by dsimp; omega)⟩
      unfold l1Norm; rw [Nat.cast_sum]
      refine Fintype.sum_equiv eqv148 _ _ fun p => ?_
      congr 1
      unfold vecERoot eRootIdx MLWE.coef
      rcases Fin.eq_zero_or_eq_succ p.1 with hp0 | ⟨p', hp1⟩
      · have hlt : (eqv148 p).1 < 74 := by dsimp [eqv148]; rw [hp0]; omega
        simp only [Function.Embedding.coeFn_mk, hlt, ↓reduceDIte, Sum.elim_inr]
        rw [hp0]
        apply congrArg (fun x => (Negacyclic.coefficients (e 0) x).natAbs)
        apply Fin.ext; dsimp [eqv148]; rw [hp0]; omega
      · have hp1' : p.1 = 1 := by rw [hp1]; exact Fin.ext (by have := p'.2; dsimp; omega)
        have hge : ¬((eqv148 p).1 < 74) := by dsimp [eqv148]; rw [hp1']; omega
        simp only [Function.Embedding.coeFn_mk, hge, ↓reduceDIte, Sum.elim_inr]
        rw [hp1']
        apply congrArg (fun x => (Negacyclic.coefficients (e 1) x).natAbs)
        apply Fin.ext; dsimp [eqv148]; rw [hp1']; omega
    rw [hl1_eq]
    have hl1_le : (l1Norm (vecERoot s e) : ℝ) ≤ 186 := by exact_mod_cast htyp.2.2.2.1
    linarith
  have hsum_one : avgFin (fun δ : DeltaSpace =>
      if bucket8Vec (tRoot (MLWE.sample A s e) - projRoot A sR + δ) =
         bucket8Vec (projRoot A sL + δ) then (1 : ℝ) else 0) +
      avgFin (fun δ : DeltaSpace =>
      if bucket8Vec (tRoot (MLWE.sample A s e) - projRoot A sR + δ) ≠
         bucket8Vec (projRoot A sL + δ) then (1 : ℝ) else 0) = 1 := by
    rw [← avgFin_add]
    have hpt : ∀ δ : DeltaSpace,
        (if bucket8Vec (tRoot (MLWE.sample A s e) - projRoot A sR + δ) =
            bucket8Vec (projRoot A sL + δ) then (1 : ℝ) else 0) +
        (if bucket8Vec (tRoot (MLWE.sample A s e) - projRoot A sR + δ) ≠
            bucket8Vec (projRoot A sL + δ) then (1 : ℝ) else 0) = 1 := by
      intro δ; by_cases h : bucket8Vec (tRoot (MLWE.sample A s e) - projRoot A sR + δ) =
          bucket8Vec (projRoot A sL + δ) <;> simp [h]
    simp_rw [hpt]; exact avgFin_const 1
  linarith

/-- **Lemma 3.4 (`prob_good_rRoot_ge`)**:
On any `GoodKey512 key`, a uniform `r_root : RootSpace` is hit by at least one `ρ ∈ (RootSet s e).filter (GoodRootRep A)`
with probability `≥ 1 / 5640`! -/
private lemma prob_good_rRoot_ge {key : Key512} (hgood : GoodKey512 key) :
    (1 : ℝ) / 5640 ≤
      avgFin (fun r : RootSpace =>
        if ∃ ρ ∈ (RootSet (polys key.s) (polys key.e)).filter (GoodRootRep (matrixOf key.A)),
           hFull (matrixOf key.A) ρ.1.1 ρ.2.1.1 ρ.2.2.1 = r
        then (1 : ℝ) else 0) := by
  let A : MatA := matrixOf key.A
  let s := polys key.s
  let e := polys key.e
  let R := RootSet s e
  let G := R.filter (GoodRootRep A)
  have htyp : TypicalKeySE s e := hgood.2.1
  have hR_ge : 3329 ^ 68 ≤ 128 * R.card := by
    have h := card_combined_rootReps_ge htyp
    have hcard : R.card = (rootReps274 (vecHalf 0 s e)).card * (rootReps274 (vecHalf 1 s e)).card *
        (rootRepsEMid32 (vecEMid s e)).card := by
      unfold R RootSet; rw [Finset.card_product, Finset.card_product, mul_assoc]
    omega
  have hG_ge : R.card ≤ 5 * G.card := hgood.2.2.2.2.2
  have hG_pos : (0 : ℝ) < (G.card : ℝ) := by
    have h3329 : 0 < 3329 ^ 68 := by positivity
    have hG_nat : 0 < G.card := by omega
    exact_mod_cast hG_nat
  have hcard_Root : (Fintype.card RootSpace : ℝ) = (3329 : ℝ) ^ 68 := by
    unfold RootSpace
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    norm_num
  let hitG (r : RootSpace) : Prop := ∃ ρ ∈ G, hFull A ρ.1.1 ρ.2.1.1 ρ.2.2.1 = r
  let fR := fun ρ : RootRep => hFull A ρ.1.1 ρ.2.1.1 ρ.2.2.1
  have hpz0 := paley_zygmund_map G fR
  let D : ℝ := (G.card : ℝ) + (((G ×ˢ G).filter fun p => p.1 ≠ p.2 ∧ fR p.1 = fR p.2).card : ℝ)
  have hpz : (G.card : ℝ) ^ 2 ≤ ((Finset.univ.filter hitG).card : ℝ) * D := by
    refine hpz0.trans_eq (congrArg₂ (· * ·) ?_ ?_)
    · exact_mod_cast congrArg Finset.card (Finset.ext fun b => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
    · exact congrArg ((G.card : ℝ) + ·) (by
        exact_mod_cast congrArg Finset.card (Finset.ext fun p => by
          simp only [Finset.mem_filter]))
  have hG_sub : G ⊆ R := Finset.filter_subset _ _
  have hex_le : (((G ×ˢ G).filter fun p => p.1 ≠ p.2 ∧ fR p.1 = fR p.2).card : ℝ) ≤
      (RootExcess A s e : ℝ) := by
    have hsub : ((G ×ˢ G).filter fun p => p.1 ≠ p.2 ∧ fR p.1 = fR p.2) ⊆
        (R ×ˢ R).filter fun p => p.1 ≠ p.2 ∧
          hFull A p.1.1.1 p.1.2.1.1 p.1.2.2.1 = hFull A p.2.1.1 p.2.2.1.1 p.2.2.2.1 := by
      intro p hp
      obtain ⟨hpG, hne, heq⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hpG
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hG_sub h1, hG_sub h2⟩, hne, heq⟩
    exact_mod_cast Finset.card_le_card hsub
  have hden_le : (3329 : ℝ) ^ 68 * D ≤ 5640 * (G.card : ℝ) ^ 2 := by
    have h3329_pos : (0 : ℝ) < (3329 : ℝ) ^ 68 := by positivity
    have hR_le : (R.card : ℝ) ≤ 5 * (G.card : ℝ) := by exact_mod_cast hG_ge
    have h3329_le : (3329 : ℝ) ^ 68 ≤ 128 * (R.card : ℝ) := by exact_mod_cast hR_ge
    have hRE : (RootExcess A s e : ℝ) ≤ 200 * (R.card : ℝ) ^ 2 / (3329 : ℝ) ^ 68 := hgood.2.2.2.2.1
    calc (3329 : ℝ) ^ 68 * D
        ≤ (3329 : ℝ) ^ 68 * ((G.card : ℝ) + 200 * (R.card : ℝ) ^ 2 / (3329 : ℝ) ^ 68) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (hex_le.trans hRE)) h3329_pos.le
      _ = (3329 : ℝ) ^ 68 * (G.card : ℝ) + 200 * (R.card : ℝ) ^ 2 := by field_simp
      _ ≤ (128 * (R.card : ℝ)) * (G.card : ℝ) + 200 * (R.card : ℝ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right h3329_le hG_pos.le) le_rfl
      _ ≤ (128 * (5 * (G.card : ℝ))) * (G.card : ℝ) + 200 * (5 * (G.card : ℝ)) ^ 2 := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2) (by norm_num))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le (by norm_num)) hG_pos.le
      _ = 5640 * (G.card : ℝ) ^ 2 := by ring
  have havg_eq : avgFin (fun r : RootSpace => if hitG r then (1 : ℝ) else 0) =
      ((Finset.univ.filter hitG).card : ℝ) / (3329 : ℝ) ^ 68 := by
    unfold avgFin; rw [hcard_Root, Finset.sum_boole]
  change (1 : ℝ) / 5640 ≤ avgFin (fun r : RootSpace => if hitG r then (1 : ℝ) else 0)
  rw [havg_eq]
  have h3329_pos : (0 : ℝ) < (3329 : ℝ) ^ 68 := by positivity
  have hD_pos : (0 : ℝ) < D := by
    dsimp only [D]
    linarith [Nat.cast_nonneg (α := ℝ) ((G ×ˢ G).filter fun p => p.1 ≠ p.2 ∧ fR p.1 = fR p.2).card]
  rw [div_le_div_iff₀ (by norm_num) h3329_pos]
  have hmul : (3329 : ℝ) ^ 68 * D ≤ 5640 * (((Finset.univ.filter hitG).card : ℝ) * D) :=
    hden_le.trans (mul_le_mul_of_nonneg_left hpz (by norm_num))
  have hfac : ((1 : ℝ) * (3329 : ℝ) ^ 68) * D ≤ (((Finset.univ.filter hitG).card : ℝ) * 5640) * D := by
    rw [one_mul, mul_comm ((Finset.univ.filter hitG).card : ℝ) 5640, mul_assoc]
    exact hmul
  exact le_of_mul_le_mul_right hfac hD_pos

noncomputable instance : Fintype OuterCoins := Fintype.ofEquiv _ outerCoinsEquiv

/-- **Theorem 2 (`prob_oneOuterTrial_goodKey512`)**:
For EVERY `key : Key512` satisfying `GoodKey512 key`, a single outer trial over uniform `OuterCoins`
recovers `some (secretWordsOf (polys key.s))` with probability `≥ 118 / 5640000`! -/
theorem prob_oneOuterTrial_goodKey512 {key : Key512} (hgood : GoodKey512 key) :
    (118 : ℝ) / 5640000 ≤
      avgFin (fun coins : OuterCoins =>
        if oneOuterTrial (matrixOf key.A) (buildTbl1 (matrixOf key.A))
            (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) coins =
           some (secretWordsOf (polys key.s))
        then (1 : ℝ) else 0) := by
  let A : MatA := matrixOf key.A
  let s := polys key.s
  let e := polys key.e
  let t := MLWE.sample A s e
  let G := (RootSet s e).filter (GoodRootRep A)
  have huniq : UniqueAtBall512 A s e := hgood.1
  have htyp : TypicalKeySE s e := hgood.2.1
  have hs3 : ∀ i j, |(s i).coefficients j| ≤ 3 := fun i j => by
    have h1 : (s i).coefficients j = centeredBinomial (key.secretBits i j) := by
      simp [s, KEM.polys, Minimal.MLKEMLike.KeyCoins.s, Negacyclic.coefficients_ofCoefficients]
    rw [h1]; exact abs_centeredBinomial_le (key.secretBits i j)
  have he3 : ∀ i j, |(e i).coefficients j| ≤ 3 := fun i j => by
    have h1 : (e i).coefficients j = centeredBinomial (key.errorBits i j) := by
      simp [e, KEM.polys, Minimal.MLKEMLike.KeyCoins.e, Negacyclic.coefficients_ofCoefficients]
    rw [h1]; exact abs_centeredBinomial_le (key.errorBits i j)
  -- Split OuterCoins ≃ RootSpace × (DeltaSpace × (Fin paramT1 → R1Space) × (Fin paramT1 → R1Space))
  let Rest := DeltaSpace × (Fin paramT1 → R1Space) × (Fin paramT1 → R1Space)
  let eqvC : OuterCoins ≃ RootSpace × Rest :=
    ⟨fun c => (c.r_root, (c.δ, (c.r1_L, c.r1_R))),
     fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩,
     fun c => by cases c; rfl,
     fun x => by rcases x with ⟨a, b, c, d⟩; rfl⟩
  rw [← avgFin_equiv eqvC.symm]
  have hsplit : avgFin (fun x : RootSpace × Rest =>
      if oneOuterTrial A (buildTbl1 A) t (eqvC.symm x) = some (secretWordsOf s) then (1 : ℝ) else 0) =
      avgFin (fun r : RootSpace => avgFin (fun rest : Rest =>
        if oneOuterTrial A (buildTbl1 A) t ⟨r, rest.1, rest.2.1, rest.2.2⟩ = some (secretWordsOf s)
        then (1 : ℝ) else 0)) := by
    have h := avgFin_prod_if (α := RootSpace) (β := Rest) (fun _ => True)
      (fun r rest => if oneOuterTrial A (buildTbl1 A) t ⟨r, rest.1, rest.2.1, rest.2.2⟩ = some (secretWordsOf s)
        then (1 : ℝ) else 0)
    simpa [eqvC] using h
  rw [hsplit]
  -- For EVERY r hit by some ρ ∈ G, the inner average over Rest is ≥ 118 / 1000!
  have hper_r : ∀ r : RootSpace,
      (if ∃ ρ ∈ G, hFull A ρ.1.1 ρ.2.1.1 ρ.2.2.1 = r then (118 : ℝ) / 1000 else 0) ≤
      avgFin (fun rest : Rest =>
        if oneOuterTrial A (buildTbl1 A) t ⟨r, rest.1, rest.2.1, rest.2.2⟩ = some (secretWordsOf s)
        then (1 : ℝ) else 0) := by
    intro r
    by_cases hhit : ∃ ρ ∈ G, hFull A ρ.1.1 ρ.2.1.1 ρ.2.2.1 = r
    · simp only [hhit, ↓reduceIte]
      obtain ⟨ρ, hρG, hρr⟩ := hhit
      obtain ⟨hρR, hρgood⟩ := Finset.mem_filter.1 hρG
      have h0 := mem_rootReps274_spec htyp.1 (Finset.mem_product.1 hρR).1
      have h1 := mem_rootReps274_spec htyp.2.1 (Finset.mem_product.1 (Finset.mem_product.1 hρR).2).1
      have hE := mem_rootRepsEMid32_spec htyp.2.2.1 (Finset.mem_product.1 (Finset.mem_product.1 hρR).2).2
      have hrR : t34 t - r = hFull A ρ.1.2 ρ.2.1.2 ρ.2.2.2 := by
        rw [← hρr]
        have hsum : hFull A ρ.1.1 ρ.2.1.1 ρ.2.2.1 + hFull A ρ.1.2 ρ.2.1.2 ρ.2.2.2 = t34 t := by
          rw [← hFull_add, h0.1, h1.1, hE.1, t34_sample]
        funext i j
        have hij : hFull A ρ.1.1 ρ.2.1.1 ρ.2.2.1 i j + hFull A ρ.1.2 ρ.2.1.2 ρ.2.2.2 i j = t34 t i j := by
          simpa only [Pi.add_apply] using congrFun (congrFun hsum i) j
        exact (eq_sub_of_add_eq' hij).symm
      let E_δ (δ : DeltaSpace) : Prop :=
        ¬MidRankBad A (projRoot A (sOfPair ρ.1.1 ρ.2.1.1) + δ) ∧
        bucket8Vec (tRoot t - projRoot A (sOfPair ρ.1.2 ρ.2.1.2) + δ) =
          bucket8Vec (projRoot A (sOfPair ρ.1.1 ρ.2.1.1) + δ)
      let E_L (r1L : Fin paramT1 → R1Space) : Prop :=
        ∃ tL, SideInnerOK A r ρ.1.1 ρ.2.1.1 ρ.2.2.1 (r1L tL)
      let E_R (r1R : Fin paramT1 → R1Space) : Prop :=
        ∃ tR, SideInnerOK A (t34 t - r) ρ.1.2 ρ.2.1.2 ρ.2.2.2 (r1R tR)
      let E_bad (δ : DeltaSpace) (r1L : Fin paramT1 → R1Space) : Prop :=
        ¬MidRankBad A (projRoot A (sOfPair ρ.1.1 ρ.2.1.1) + δ) ∧
        paramK3 ≤ tbl3ForeignCount A r δ r1L (sOfPair ρ.1.1 ρ.2.1.1)
      -- Pointwise witness completeness: E_δ ∧ E_L ∧ E_R ∧ ¬E_bad → oneOuterTrial succeeds!
      have hpt : ∀ rest : Rest,
          (if E_δ rest.1 ∧ (E_L rest.2.1 ∧ E_R rest.2.2) then (1 : ℝ) else 0) -
          (if E_bad rest.1 rest.2.1 then (1 : ℝ) else 0) ≤
          (if oneOuterTrial A (buildTbl1 A) t ⟨r, rest.1, rest.2.1, rest.2.2⟩ = some (secretWordsOf s)
           then (1 : ℝ) else 0) := by
        intro rest
        by_cases hok : E_δ rest.1 ∧ (E_L rest.2.1 ∧ E_R rest.2.2)
        · by_cases hbad : E_bad rest.1 rest.2.1
          · simp only [hok, hbad, ↓reduceIte, sub_self]; split_ifs <;> norm_num
          · have ⟨⟨hnmr, hbuck⟩, ⟨tL, u0L1, u0L2, u1L1, u1L2, eL1, eL2, huLm, huLs, hLh, hLu, hLc1, hLk2, hLc2⟩,
              ⟨tR, u0R1, u0R2, u1R1, u1R2, eR1, eR2, huRm, huRs, hRh, hRu, hRc1, hRk2, hRc2⟩⟩ := hok
            have hlt : tbl3ForeignCount A r rest.1 rest.2.1 (sOfPair ρ.1.1 ρ.2.1.1) < paramK3 :=
              not_le.1 fun hge => hbad ⟨hnmr, hge⟩
            have hhit_trial := oneOuterTrial_hits_of_witness A s e huniq htyp hs3 he3
              ⟨r, rest.1, rest.2.1, rest.2.2⟩
              ρ.1.1 ρ.1.2 ρ.2.1.1 ρ.2.1.2 ρ.2.2.1 ρ.2.2.2 h0.1 h1.1 hE.1 hρr
              tL u0L1 u0L2 u1L1 u1L2 eL1 eL2 huLm huLs hLh hLu hLc1 hLk2 hLc2
              tR u0R1 u0R2 u1R1 u1R2 eR1 eR2 huRm huRs hRh hRu hRc1 hRk2 hRc2
              hbuck hlt
            rw [hhit_trial]
            simp [hok, hbad]
        · simp only [hok, ↓reduceIte]
          have h1 : (0 : ℝ) ≤ if E_bad rest.1 rest.2.1 then 1 else 0 := by split_ifs <;> norm_num
          have h2 : (0 : ℝ) ≤ if oneOuterTrial A (buildTbl1 A) t ⟨r, rest.1, rest.2.1, rest.2.2⟩ =
              some (secretWordsOf s) then 1 else 0 := by split_ifs <;> norm_num
          linarith
      -- Lower bound on P(E_δ), P(E_L), P(E_R) and upper bound on P(E_bad)!
      have hPδ : (1841 : ℝ) / 3329 - 1 / 16 ≤ avgFin (fun δ : DeltaSpace => if E_δ δ then (1 : ℝ) else 0) := by
        have hnc := prob_no_crossing_ge (A := A) htyp h0.1 h1.1
        have hmr_shift : avgFin (fun δ : DeltaSpace =>
            if MidRankBad A (projRoot A (sOfPair ρ.1.1 ρ.2.1.1) + δ) then (1 : ℝ) else 0) ≤ (1 : ℝ) / 16 :=
          (avgFin_equiv (Equiv.addLeft (projRoot A (sOfPair ρ.1.1 ρ.2.1.1)))
            (fun δ => if MidRankBad A δ then (1 : ℝ) else 0)).trans_le hgood.2.2.2.1
        have hpt_δ : ∀ δ : DeltaSpace,
            (if bucket8Vec (tRoot t - projRoot A (sOfPair ρ.1.2 ρ.2.1.2) + δ) =
                bucket8Vec (projRoot A (sOfPair ρ.1.1 ρ.2.1.1) + δ) then (1 : ℝ) else 0) ≤
            (if E_δ δ then (1 : ℝ) else 0) +
            (if MidRankBad A (projRoot A (sOfPair ρ.1.1 ρ.2.1.1) + δ) then (1 : ℝ) else 0) := by
          intro δ; dsimp only [E_δ]
          by_cases hm : MidRankBad A (projRoot A (sOfPair ρ.1.1 ρ.2.1.1) + δ)
          · simp only [hm, not_true_eq_false, false_and, ↓reduceIte, zero_add]
            split_ifs <;> norm_num
          · simp only [hm, not_false_eq_true, true_and, ↓reduceIte, add_zero, le_rfl]
        have havg_δ := avgFin_mono hpt_δ
        rw [avgFin_add] at havg_δ
        linarith
      have hPL : (740 : ℝ) / 1000 ≤ avgFin (fun r1L => if E_L r1L then (1 : ℝ) else 0) := by
        refine prob_exists_256_ge _ ?_
        rw [← hρr]
        exact prob_sideInnerOK_ge h0.2.1 h1.2.1 ⟨hE.2.1, hE.2.2.1⟩ hρgood.1
      have hPR : (740 : ℝ) / 1000 ≤ avgFin (fun r1R => if E_R r1R then (1 : ℝ) else 0) := by
        refine prob_exists_256_ge _ ?_
        rw [hrR]
        exact prob_sideInnerOK_ge h0.2.2 h1.2.2 ⟨hE.2.2.2.1, hE.2.2.2.2⟩ hρgood.2.1
      have hPbad : avgFin (fun rest : Rest => if E_bad rest.1 rest.2.1 then (1 : ℝ) else 0) ≤ (3 : ℝ) / 20 := by
        let eqvB : Rest ≃ (DeltaSpace × (Fin paramT1 → R1Space)) × (Fin paramT1 → R1Space) :=
          ⟨fun z => ((z.1, z.2.1), z.2.2), fun z => (z.1.1, (z.1.2, z.2)),
           fun z => by rcases z with ⟨a, b, c⟩; rfl,
           fun z => by rcases z with ⟨⟨a, b⟩, c⟩; rfl⟩
        rw [← avgFin_equiv eqvB.symm]
        have h1 : avgFin (fun z : (DeltaSpace × (Fin paramT1 → R1Space)) × (Fin paramT1 → R1Space) =>
            if E_bad (eqvB.symm z).1 (eqvB.symm z).2.1 then (1 : ℝ) else 0) =
            avgFin (fun z : (DeltaSpace × (Fin paramT1 → R1Space)) × (Fin paramT1 → R1Space) =>
              (if E_bad z.1.1 z.1.2 then (1 : ℝ) else 0) * (1 : ℝ)) := by
          congr 1; funext z; simp [eqvB]
        rw [h1, avgFin_prod_mul (fun p : DeltaSpace × (Fin paramT1 → R1Space) =>
            if E_bad p.1 p.2 then (1 : ℝ) else 0) (fun _ : Fin paramT1 → R1Space => (1 : ℝ)), avgFin_const 1, mul_one]
        have heq_bad : avgFin (fun p : DeltaSpace × (Fin paramT1 → R1Space) =>
            if E_bad p.1 p.2 then (1 : ℝ) else 0) = tbl3BadProb A ρ.1.1 ρ.2.1.1 ρ.2.2.1 := by
          unfold tbl3BadProb; dsimp only [E_bad]; rw [← hρr]
        rw [heq_bad]
        exact hρgood.2.2
      have hprod_ge : ((1841 : ℝ) / 3329 - 1 / 16) * ((740 : ℝ) / 1000 * (740 / 1000)) ≤
          avgFin (fun rest : Rest => if E_δ rest.1 ∧ (E_L rest.2.1 ∧ E_R rest.2.2) then (1 : ℝ) else 0) := by
        have hfac1 := avgFin_prod_ind (α := DeltaSpace)
          (β := (Fin paramT1 → R1Space) × (Fin paramT1 → R1Space))
          E_δ (fun p => E_L p.1 ∧ E_R p.2)
        have hfac2 := avgFin_prod_ind (α := Fin paramT1 → R1Space) (β := Fin paramT1 → R1Space) E_L E_R
        have hmul_le : ((1841 : ℝ) / 3329 - 1 / 16) * ((740 : ℝ) / 1000 * (740 / 1000)) ≤
            avgFin (fun a => if E_δ a then (1 : ℝ) else 0) *
            (avgFin (fun a => if E_L a then (1 : ℝ) else 0) * avgFin (fun b => if E_R b then (1 : ℝ) else 0)) :=
          mul_le_mul hPδ (mul_le_mul hPL hPR (by norm_num) (avgFin_nonneg fun _ => by split_ifs <;> norm_num))
            (by norm_num) (by linarith)
        have hEq : avgFin (fun rest : Rest => if E_δ rest.1 ∧ (E_L rest.2.1 ∧ E_R rest.2.2) then (1 : ℝ) else 0) =
            avgFin (fun a => if E_δ a then (1 : ℝ) else 0) *
            (avgFin (fun a => if E_L a then (1 : ℝ) else 0) * avgFin (fun b => if E_R b then (1 : ℝ) else 0)) :=
          hfac1.trans (congrArg (avgFin (fun a => if E_δ a then (1 : ℝ) else 0) * ·) hfac2)
        exact hmul_le.trans_eq hEq.symm
      have havg_pt := avgFin_mono hpt
      have hsub_avg : avgFin (fun rest : Rest =>
          (if E_δ rest.1 ∧ (E_L rest.2.1 ∧ E_R rest.2.2) then (1 : ℝ) else 0) -
          (if E_bad rest.1 rest.2.1 then (1 : ℝ) else 0)) =
          avgFin (fun rest : Rest => if E_δ rest.1 ∧ (E_L rest.2.1 ∧ E_R rest.2.2) then (1 : ℝ) else 0) -
          avgFin (fun rest : Rest => if E_bad rest.1 rest.2.1 then (1 : ℝ) else 0) := by
        simp_rw [sub_eq_add_neg]; rw [avgFin_add]
        have : avgFin (fun rest : Rest => -(if E_bad rest.1 rest.2.1 then (1 : ℝ) else 0)) =
            (-1 : ℝ) * avgFin (fun rest : Rest => if E_bad rest.1 rest.2.1 then (1 : ℝ) else 0) := by
          rw [← avgFin_mul_const]; congr 1; funext _; ring
        rw [this]; ring
      rw [hsub_avg] at havg_pt
      linarith
    · simp only [hhit, ↓reduceIte]
      exact avgFin_nonneg fun _ => by split_ifs <;> norm_num
  have havg_r := avgFin_mono hper_r
  have hfactor : avgFin (fun r : RootSpace => if ∃ ρ ∈ G, hFull A ρ.1.1 ρ.2.1.1 ρ.2.2.1 = r then (118 : ℝ) / 1000 else 0) =
      ((118 : ℝ) / 1000) * avgFin (fun r : RootSpace => if ∃ ρ ∈ G, hFull A ρ.1.1 ρ.2.1.1 ρ.2.2.1 = r then (1 : ℝ) else 0) := by
    rw [← avgFin_mul_const]; congr 1; funext r; split_ifs <;> ring
  rw [hfactor] at havg_r
  have hroot := prob_good_rRoot_ge hgood
  have hmul : ((118 : ℝ) / 1000) * ((1 : ℝ) / 5640) ≤
      ((118 : ℝ) / 1000) * avgFin (fun r : RootSpace => if ∃ ρ ∈ G, hFull A ρ.1.1 ρ.2.1.1 ρ.2.2.1 = r then (1 : ℝ) else 0) :=
    mul_le_mul_of_nonneg_left hroot (by norm_num)
  linarith

/-- **Theorem 3 (`prob_oneOuterTrialWords_goodKey512`)**:
For EVERY `key : Key512` satisfying `GoodKey512 key`, drawing `18648` uniform 64-bit `Crypto.Word`s
and running `oneOuterTrialWords` recovers `some (keySecretWords key)` with probability `≥ 1 / 48000`! -/
theorem prob_oneOuterTrialWords_goodKey512 {key : Key512} (hgood : GoodKey512 key) :
    (1 : ℝ) / 48000 ≤
      avgFin (fun w : Fin outerCoinCount → Crypto.Word =>
        if oneOuterTrialWords (matrixOf key.A) (buildTbl1 (matrixOf key.A))
            (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) w =
           some (keySecretWords (p := ⟨2, 3, 2, 10, 4⟩) key)
        then (1 : ℝ) else 0) := by
  let A : MatA := matrixOf key.A
  let s := polys key.s
  let e := polys key.e
  let t := MLWE.sample A s e
  let P (v : Fin outerCoinCount → ZMod 3329) : Prop :=
    oneOuterTrial A (buildTbl1 A) t (outerCoinsOfVec v) = some (secretWordsOf s)
  have h1 := prob_oneOuterTrial_goodKey512 hgood
  have h2 : avgFin (fun v : Fin outerCoinCount → ZMod 3329 => if P v then (1 : ℝ) else 0) =
      avgFin (fun c : OuterCoins =>
        if oneOuterTrial A (buildTbl1 A) t c = some (secretWordsOf s) then (1 : ℝ) else 0) :=
    avgFin_equiv outerCoinsEquiv (fun c : OuterCoins =>
      if oneOuterTrial A (buildTbl1 A) t c = some (secretWordsOf s) then (1 : ℝ) else 0)
  have hP_ge : (118 : ℝ) / 5640000 ≤
      ((Finset.univ.filter P).card : ℝ) / ((3329 : ℝ) ^ outerCoinCount) := by
    have hcard_Z : (Fintype.card (Fin outerCoinCount → ZMod 3329) : ℝ) = (3329 : ℝ) ^ outerCoinCount := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl
    have heq : avgFin (fun v : Fin outerCoinCount → ZMod 3329 => if P v then (1 : ℝ) else 0) =
        ((Finset.univ.filter P).card : ℝ) / ((3329 : ℝ) ^ outerCoinCount) := by
      unfold avgFin; rw [hcard_Z, Finset.sum_boole]
    exact h1.trans (le_of_eq (h2.symm.trans heq))
  have hw := prob_wordMod3329_ge (m := outerCoinCount) (by unfold outerCoinCount; norm_num) P
  have hcard_W : (Fintype.card (Fin outerCoinCount → Crypto.Word) : ℝ) = (2 ^ 64 : ℝ) ^ outerCoinCount := by
    have hc : Fintype.card Crypto.Word = 2 ^ 64 := by
      rw [Fintype.card_congr ⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩, Fintype.card_fin]
    rw [Fintype.card_fun, Fintype.card_fin, hc, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hsec : secretWordsOf s = keySecretWords (p := ⟨2, 3, 2, 10, 4⟩) key := by
    funext idx
    unfold secretWordsOf keySecretWords
    simp only [s, KEM.polys, Minimal.MLKEMLike.KeyCoins.s, Negacyclic.coefficients_ofCoefficients]
  have havg_W : avgFin (fun w : Fin outerCoinCount → Crypto.Word =>
      if oneOuterTrialWords A (buildTbl1 A) t w = some (keySecretWords (p := ⟨2, 3, 2, 10, 4⟩) key)
      then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun w : Fin outerCoinCount → Crypto.Word =>
          P (fun i => ((w i).toNat : ZMod 3329))).card : ℝ) / ((2 ^ 64 : ℝ) ^ outerCoinCount) := by
    unfold avgFin oneOuterTrialWords P
    rw [hcard_W, ← hsec, Finset.sum_boole]
  change (1 : ℝ) / 48000 ≤ avgFin (fun w : Fin outerCoinCount → Crypto.Word =>
    if oneOuterTrialWords A (buildTbl1 A) t w = some (keySecretWords (p := ⟨2, 3, 2, 10, 4⟩) key)
    then (1 : ℝ) else 0)
  rw [havg_W]
  have hnum : (1 : ℝ) / 48000 ≤ (999999 / 1000000 : ℝ) * ((118 : ℝ) / 5640000) := by norm_num
  exact hnum.trans ((mul_le_mul_of_nonneg_left hP_ge (by norm_num)).trans hw)

/-- **Theorem 4 (`one_sub_pow_65536_le_third_48k`)**:
Repeating `T2 = 65536` independent outer trials with single-trial success probability `≥ 1 / 48000`
has failure probability `≤ 1 / 3` (hence success probability `≥ 2 / 3`)! -/
theorem one_sub_pow_65536_le_third_48k : (1 - (1 : ℝ) / 48000) ^ 65536 ≤ (1 : ℝ) / 3 := by
  have hsum : (3 : ℝ) ≤ (1 + (1 : ℝ) / 48000) ^ 65536 := by
    rw [add_comm, add_pow]
    have h0 : (0 : ℕ) ∈ Finset.range 65537 := Finset.mem_range.2 (by omega)
    have h1 : (1 : ℕ) ∈ Finset.range 65537 := Finset.mem_range.2 (by omega)
    have h2 : (2 : ℕ) ∈ Finset.range 65537 := Finset.mem_range.2 (by omega)
    have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range 65537 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun i =>
      ((1 : ℝ) / 48000) ^ i * (1 : ℝ) ^ (65536 - i) * (Nat.choose 65536 i : ℝ))
      fun i _ _ => mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg zero_le_one _)) (Nat.cast_nonneg _)
    simp only [Finset.sum_insert (show (0 : ℕ) ∉ ({1, 2} : Finset ℕ) by decide),
      Finset.sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide),
      Finset.sum_singleton, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.choose_two_right] at hle
    norm_num at hle
    simp only [one_pow, mul_one]
    linarith
  have hprod : ((1 - (1 : ℝ) / 48000) * (1 + (1 : ℝ) / 48000)) ^ 65536 ≤ 1 := by
    have hlt1 : (1 - (1 : ℝ) / 48000) * (1 + (1 : ℝ) / 48000) ≤ 1 := by norm_num
    have hnn : 0 ≤ (1 - (1 : ℝ) / 48000) * (1 + (1 : ℝ) / 48000) := by norm_num
    exact (pow_le_pow_left₀ hnn hlt1 65536).trans_eq (one_pow 65536)
  rw [mul_pow] at hprod
  have hpos : (0 : ℝ) < (1 + (1 : ℝ) / 48000) ^ 65536 := by positivity
  have hle1 : (1 - (1 : ℝ) / 48000) ^ 65536 ≤ 1 / (1 + (1 : ℝ) / 48000) ^ 65536 :=
    (le_div_iff₀ hpos).2 hprod
  have hle2 : 1 / (1 + (1 : ℝ) / 48000) ^ 65536 ≤ (1 : ℝ) / 3 :=
    one_div_le_one_div_of_le (by norm_num) hsum
  exact hle1.trans hle2

end QL.MLKEMn256.QuantumBacktrack
