/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.P01.MLWE.Uniform
public import QL.NumberField.Cyclo.Divisors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Exact Negacyclic Prefix Rank & Low-Rank Collision Bounds for ML-KEM-512 (`n = 256, q = 3329`)

Builds directly on `QL.MLWE.eq_zero_of_consecutive`, `QL.MLWE.hasLaw_mulVec`, and
`QL.primesOf_odd` to prove the exact algebraic collision theorems needed for our
unconditional `< 2^500` ML-KEM-512 key-recovery proof:

1. **`prime_3329`** & **`orderOf_3329_zmod512`**: `3329` is prime and has multiplicative order `2`
   modulo `512`, so `span {3329}` in `Negacyclic ℤ (2 ^ 8)` factors into `128` distinct prime ideals
   each of norm `3329^2`.
2. **`card_idealDivisors_with_rank_le`**: every `𝔞 ∈ idealDivisors (2 ^ 8) 3329` has
   `Nat.card (𝔞.map (reduceCoefficients 3329)) = 3329 ^ (2 * r)` for a unique `r ≤ 128`, and the
   number of ideals of dimension `2 * r` is at most `Nat.choose 128 r`.
3. **`hasLaw_blockProj_of_le`**: for any ideal `I` of `NegacyclicMod (2 ^ 8) 3329` with
   `Nat.card I = 3329 ^ κ`, any contiguous block `[i, i + m)` (`i + m ≤ 256`) with `m ≤ κ` has
   exact uniform distribution under `uniformOn I`.
4. **`card_box_inter_blockProj_le`**: for `κ ≤ m`, at most `(2 * B + 1) ^ κ` vectors in `[-B, B]^m`
   lie in the block projection of `I` (hence at most `(2 * B + 1) ^ κ` elements of `[-B, B]^{256}`
   lie in `I`).
5. **`prob_not_noLowRankCollisions_le`**: over uniform `A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)`,
   the probability of ANY low-rank collision at `H` (`m2 = 68`, `B = 4`, `1 ≤ r ≤ 16`) or `H1`
   (`m1 = 36`, `B = 2`, `1 ≤ r ≤ 8`) is `≤ 1 / 1000`.
6. **Full-rank exact uniformity** for `projH`, `projH1`, and **`bucket8`** collision probability
   for `(projH, projRoot)` (`m3 = 148`, `8` buckets of width `417`).
-/

public section

namespace QL.MLKEMn256.QuantumBacktrack

open QL QL.MLWE QL.Negacyclic Matrix Ideal Polynomial MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Classical QL.P01.ModuleLWE

/-- Abbreviation for `2 ^ 8 = 256` matching `QL.P01.MLWE` and `LRR26SharpenedMLKEM`. -/
abbrev N256 : ℕ := 2 ^ 8

/-! ## 1. Arithmetic of `q = 3329` and Prime Factorization in `Negacyclic ℤ (2 ^ 8)` -/

theorem prime_3329 : Nat.Prime 3329 := by norm_num

instance instFactPrime3329 : Fact (Nat.Prime 3329) := ⟨prime_3329⟩

theorem orderOf_3329_zmod512 : orderOf (3329 : ZMod (2 * 2 ^ 8)) = 2 := by
  have h1 : (3329 : ZMod (2 * 2 ^ 8)) ≠ 1 := by decide
  have h2 : (3329 : ZMod (2 * 2 ^ 8)) ^ 2 = 1 := by decide
  exact orderOf_eq_prime h2 h1

/-- The `128` prime ideals of `Negacyclic ℤ (2 ^ 8)` dividing `3329`. -/
noncomputable abbrev primes3329 : Finset (Ideal (Negacyclic ℤ (2 ^ 8))) :=
  primesOf (Negacyclic ℤ (2 ^ 8)) 3329

theorem card_primes3329 : primes3329.card = 128 := by
  have h := (primesOf_odd (a := 8) prime_3329 (by decide)).2
  have hord : orderOf ((3329 : ℕ) : ZMod (2 * 2 ^ 8)) = 2 := by simpa using orderOf_3329_zmod512
  rw [hord] at h
  simpa [primes3329] using h

theorem prod_primes3329 :
    ∏ 𝔭 ∈ primes3329, 𝔭 = Ideal.span {((3329 : ℕ) : Negacyclic ℤ (2 ^ 8))} :=
  (primesOf_odd (a := 8) prime_3329 (by decide)).1

theorem absNorm_prime_3329 {𝔭 : Ideal (Negacyclic ℤ (2 ^ 8))} (h𝔭 : 𝔭 ∈ primes3329) :
    Ideal.absNorm 𝔭 = 3329 ^ 2 := by
  have h := absNorm_eq_pow_orderOf (a := 8) prime_3329 (by decide) h𝔭
  have hord : orderOf ((3329 : ℕ) : ZMod (2 * 2 ^ 8)) = 2 := by simpa using orderOf_3329_zmod512
  rw [hord] at h
  exact h

/-- Every divisor `𝔞 ∈ idealDivisors (2 ^ 8) 3329` equals the product of the primes in `primes3329`
that divide it. -/
theorem eq_prod_primes_of_mem_idealDivisors {𝔞 : Ideal (Negacyclic ℤ (2 ^ 8))}
    (h𝔞 : 𝔞 ∈ idealDivisors (2 ^ 8) 3329) :
    ∃ S : Finset (Ideal (Negacyclic ℤ (2 ^ 8))),
      S ⊆ primes3329 ∧ 𝔞 = ∏ 𝔭 ∈ S, 𝔭 := by
  have hne_q : Ideal.span {((3329 : ℕ) : Negacyclic ℤ (2 ^ 8))} ≠ ⊥ :=
    span_natCast_ne_bot (by decide)
  have hdvd : 𝔞 ∣ Ideal.span {((3329 : ℕ) : Negacyclic ℤ (2 ^ 8))} :=
    (mem_idealDivisors (by decide)).1 h𝔞
  have hne_a : 𝔞 ≠ ⊥ := ne_zero_of_dvd_ne_zero hne_q hdvd
  have hsub : UniqueFactorizationMonoid.normalizedFactors 𝔞 ≤
      UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((3329 : ℕ) : Negacyclic ℤ (2 ^ 8))}) :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hne_a hne_q).1 hdvd
  have hnodup_q : (UniqueFactorizationMonoid.normalizedFactors
      (Ideal.span {((3329 : ℕ) : Negacyclic ℤ (2 ^ 8))})).Nodup :=
    nodup_normalizedFactors_odd (a := 8) prime_3329 (by decide)
  have hnodup_a : (UniqueFactorizationMonoid.normalizedFactors 𝔞).Nodup :=
    Multiset.nodup_of_le hsub hnodup_q
  refine ⟨(UniqueFactorizationMonoid.normalizedFactors 𝔞).toFinset, ?_, ?_⟩
  · intro 𝔭 h𝔭
    exact Multiset.mem_toFinset.2 (Multiset.subset_of_le hsub (Multiset.mem_toFinset.1 h𝔭))
  · rw [Finset.prod, Multiset.map_id', Multiset.toFinset_val, hnodup_a.dedup]
    exact (Ideal.prod_normalizedFactors_eq_self hne_a).symm

/-- If `S ⊆ primes3329` and `𝔞 = ∏ 𝔭 ∈ S, 𝔭`, then `absNorm 𝔞 = 3329 ^ (2 * S.card)` and
`Nat.card (𝔞 / 3329 R) = 3329 ^ (2 * (128 - S.card))`. -/
theorem absNorm_and_card_of_prod_primes {𝔞 : Ideal (Negacyclic ℤ (2 ^ 8))}
    {S : Finset (Ideal (Negacyclic ℤ (2 ^ 8)))} (hS : S ⊆ primes3329)
    (hprod : 𝔞 = ∏ 𝔭 ∈ S, 𝔭) :
    Ideal.absNorm 𝔞 = 3329 ^ (2 * S.card) ∧
    S.card ≤ 128 ∧
    Nat.card (𝔞.map (Negacyclic.reduceCoefficients 3329)) = 3329 ^ (2 * (128 - S.card)) := by
  have hS_le : S.card ≤ 128 := by
    have h1 := Finset.card_le_card hS
    rwa [card_primes3329] at h1
  have hnorm : Ideal.absNorm 𝔞 = 3329 ^ (2 * S.card) := by
    rw [hprod, map_prod, Finset.prod_congr rfl fun 𝔭 h𝔭 => absNorm_prime_3329 (hS h𝔭),
      Finset.prod_const, ← pow_mul]
  have hdvd : 𝔞 ∣ Ideal.span {((3329 : ℕ) : Negacyclic ℤ (2 ^ 8))} := by
    rw [hprod, ← prod_primes3329]
    exact Finset.prod_dvd_prod_of_subset S primes3329 id hS
  have hle : Ideal.span {((3329 : ℕ) : Negacyclic ℤ (2 ^ 8))} ≤ 𝔞 := dvd_iff_le.1 hdvd
  have hcm := card_map_mul_absNorm hle
  rw [hnorm] at hcm
  have hcard : Nat.card (𝔞.map (Negacyclic.reduceCoefficients 3329)) = 3329 ^ (2 * (128 - S.card)) := by
    refine Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 3329) (2 * S.card)) ?_
    rw [hcm, ← pow_add]
    congr 1
    omega
  exact ⟨hnorm, hS_le, hcard⟩

/-- Exact cardinality bound on ideals of dimension `2 * r`: at most `Nat.choose 128 r`. -/
theorem card_idealDivisors_with_rank_le (r : ℕ) :
    ((idealDivisors (2 ^ 8) 3329).filter fun 𝔞 =>
      Nat.card (𝔞.map (Negacyclic.reduceCoefficients 3329)) = 3329 ^ (2 * r)).card ≤
      Nat.choose 128 r := by
  let F := (idealDivisors (2 ^ 8) 3329).filter fun 𝔞 =>
    Nat.card (𝔞.map (Negacyclic.reduceCoefficients 3329)) = 3329 ^ (2 * r)
  let G := primes3329.powersetCard (128 - r)
  have hG : G.card = Nat.choose 128 (128 - r) := by
    dsimp [G]; rw [Finset.card_powersetCard, card_primes3329]
  by_cases hr : r ≤ 128
  · have hsub : F ⊆ G.image (fun S => ∏ 𝔭 ∈ S, 𝔭) := by
      intro 𝔞 h𝔞
      obtain ⟨hmem, hcard⟩ := Finset.mem_filter.1 h𝔞
      obtain ⟨S, hS, hprod⟩ := eq_prod_primes_of_mem_idealDivisors hmem
      obtain ⟨_, hSle, hcard'⟩ := absNorm_and_card_of_prod_primes hS hprod
      rw [hcard'] at hcard
      have heq : 2 * (128 - S.card) = 2 * r :=
        Nat.pow_right_injective (by decide : 2 ≤ 3329) hcard
      have hSc : S.card = 128 - r := by omega
      exact Finset.mem_image.2 ⟨S, Finset.mem_powersetCard.2 ⟨hS, hSc⟩, hprod.symm⟩
    calc F.card ≤ (G.image (fun S => ∏ 𝔭 ∈ S, 𝔭)).card := Finset.card_le_card hsub
      _ ≤ G.card := Finset.card_image_le
      _ = Nat.choose 128 (128 - r) := hG
      _ = Nat.choose 128 r := Nat.choose_symm hr
  · have hempty : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro 𝔞 h𝔞
      obtain ⟨hmem, hcard⟩ := Finset.mem_filter.1 h𝔞
      obtain ⟨S, hS, hprod⟩ := eq_prod_primes_of_mem_idealDivisors hmem
      obtain ⟨_, hSle, hcard'⟩ := absNorm_and_card_of_prod_primes hS hprod
      rw [hcard'] at hcard
      have heq : 2 * (128 - S.card) = 2 * r :=
        Nat.pow_right_injective (by decide : 2 ≤ 3329) hcard
      omega
    exact (hempty ▸ Finset.card_empty).symm ▸ Nat.zero_le _

/-- Every `𝔞 ∈ idealDivisors (2 ^ 8) 3329` has `Nat.card (𝔞 / 3329 R) = 3329 ^ (2 * r)` for some `r ≤ 128`. -/
theorem exists_rank_of_mem_idealDivisors {𝔞 : Ideal (Negacyclic ℤ (2 ^ 8))}
    (h𝔞 : 𝔞 ∈ idealDivisors (2 ^ 8) 3329) :
    ∃ r ≤ 128, Nat.card (𝔞.map (Negacyclic.reduceCoefficients 3329)) = 3329 ^ (2 * r) := by
  obtain ⟨S, hS, hprod⟩ := eq_prod_primes_of_mem_idealDivisors h𝔞
  obtain ⟨_, hSle, hcard⟩ := absNorm_and_card_of_prod_primes hS hprod
  exact ⟨128 - S.card, by omega, hcard⟩

/-- The rank `r ∈ [0, 128]` associated to an integer secret vector `Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)`. -/
noncomputable def secretIdealRank (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) : ℕ :=
  (exists_rank_of_mem_idealDivisors (idealOf_mem_idealDivisors (by decide) Δs)).choose

theorem secretIdealRank_spec (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) :
    secretIdealRank Δs ≤ 128 ∧
    Nat.card ((idealOf 3329 Δs).map (Negacyclic.reduceCoefficients 3329)) =
      3329 ^ (2 * secretIdealRank Δs) :=
  (exists_rank_of_mem_idealDivisors (idealOf_mem_idealDivisors (by decide) Δs)).choose_spec

theorem secretIdealRank_eq_zero_iff {Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)} :
    secretIdealRank Δs = 0 ↔ reduceVector 3329 Δs = 0 := by
  have hspec := secretIdealRank_spec Δs
  have hmap : (idealOf 3329 Δs).map (Negacyclic.reduceCoefficients 3329) =
      Ideal.span (Set.range (reduceVector 3329 Δs)) := by
    rw [idealOf, Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).2 Negacyclic.ker_reduce.ge,
      sup_bot_eq, Ideal.map_span, ← Set.range_comp]; rfl
  constructor
  · intro hr
    rw [hr, mul_zero, pow_zero] at hspec
    have hsub : Subsingleton ((idealOf 3329 Δs).map (Negacyclic.reduceCoefficients 3329)) :=
      (Nat.card_eq_one_iff_unique.1 hspec.2).1
    funext i
    have hi : reduceVector 3329 Δs i ∈ (idealOf 3329 Δs).map (Negacyclic.reduceCoefficients 3329) := by
      rw [hmap]; exact Ideal.subset_span ⟨i, rfl⟩
    exact congrArg Subtype.val (hsub.elim ⟨_, hi⟩ ⟨0, zero_mem _⟩)
  · intro h0
    have hbot : (idealOf 3329 Δs).map (Negacyclic.reduceCoefficients 3329) = ⊥ := by
      rw [hmap, h0, Ideal.span_eq_bot]
      rintro _ ⟨i, rfl⟩; rfl
    have h1 : Nat.card ((idealOf 3329 Δs).map (Negacyclic.reduceCoefficients 3329)) = 1 := by
      rw [hbot]; exact Nat.card_unique
    rw [h1] at hspec
    have hpow : 3329 ^ (2 * secretIdealRank Δs) = 3329 ^ 0 := hspec.2.symm
    have h2r : 2 * secretIdealRank Δs = 0 := Nat.pow_right_injective (by decide : 2 ≤ 3329) hpow
    omega

/-! ## 2. Contiguous Block Projection: Exact Uniformity (`m ≤ κ`) & Box Counting (`κ ≤ m`) -/

/-- Extract `m` consecutive coefficients starting at index `i` (`i + m ≤ 2 ^ 8`). -/
@[expose] noncomputable def blockProj (i m : ℕ) (him : i + m ≤ 2 ^ 8)
    (w : NegacyclicMod (2 ^ 8) 3329) : Fin m → ZMod 3329 :=
  fun t => w.coefficients ⟨i + t.1, by omega⟩

/-- If `Nat.card I = 3329 ^ κ` and `i + κ ≤ 2 ^ 8`, then `blockProj i κ` is bijective on `I`,
so its pushforward of `uniformOn I` is exact `unif (Fin κ → ZMod 3329)`. -/
theorem hasLaw_blockProj_eq {I : Ideal (NegacyclicMod (2 ^ 8) 3329)} {κ i : ℕ}
    (hI : Nat.card I = 3329 ^ κ) (hi : i + κ ≤ 2 ^ 8) :
    HasLaw (blockProj i κ hi) (unif (Fin κ → ZMod 3329))
      (uniformOn (I : Set (NegacyclicMod (2 ^ 8) 3329))) := by
  let f : I →+ (Fin κ → ZMod 3329) :=
    AddMonoidHom.mk' (fun w => blockProj i κ hi w.1) fun _ _ => by ext t; simp [blockProj]
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun w hw => by
    apply Subtype.ext
    refine eq_zero_of_consecutive (n := 2 ^ 8) (q := 3329) hI hi w.2 fun j hj1 hj2 => ?_
    have ht := congrFun hw ⟨j.1 - i, by omega⟩
    simpa [f, blockProj, Nat.add_sub_cancel' hj1] using ht
  have hbij : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).2
    ⟨hinj, by rw [hI, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]⟩
  refine ⟨.of_discrete, uniformOn_map_bijOn
    ⟨Set.mapsTo_univ .., ?_, ?_⟩⟩
  · intro x hx y hy hxy
    exact congrArg Subtype.val (hbij.1 (show f ⟨x, hx⟩ = f ⟨y, hy⟩ from hxy))
  · intro y _
    obtain ⟨⟨x, hx⟩, hfx⟩ := hbij.2 y
    exact ⟨x, hx, hfx⟩

/-- **Exact Contiguous-Block Uniformity (`m ≤ κ`)**: if `Nat.card I = 3329 ^ κ` and `m ≤ κ`
with `i + m ≤ 2 ^ 8`, then `blockProj i m` pushes `uniformOn I` forward to the exact uniform
distribution on `Fin m → ZMod 3329`! -/
theorem hasLaw_blockProj_of_le {I : Ideal (NegacyclicMod (2 ^ 8) 3329)} {κ i m : ℕ}
    (hI : Nat.card I = 3329 ^ κ) (hm : m ≤ κ) (him : i + m ≤ 2 ^ 8) :
    HasLaw (blockProj i m him) (unif (Fin m → ZMod 3329))
      (uniformOn (I : Set (NegacyclicMod (2 ^ 8) 3329))) := by
  have hκ256 : κ ≤ 2 ^ 8 := by
    have hle : Nat.card I ≤ Nat.card (NegacyclicMod (2 ^ 8) 3329) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [hI, Negacyclic.card_mod] at hle
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3329)).1 hle
  let i₀ : ℕ := min i (2 ^ 8 - κ)
  have hi₀_le : i₀ + κ ≤ 2 ^ 8 := by omega
  have hi₀_in : ∀ t : Fin m, i₀ ≤ i + t.1 ∧ i + t.1 < i₀ + κ := fun t => by
    have ht := t.2; omega
  let restr : (Fin κ → ZMod 3329) →+ (Fin m → ZMod 3329) :=
    AddMonoidHom.mk' (fun v t => v ⟨i + t.1 - i₀, by have := hi₀_in t; omega⟩) fun _ _ => rfl
  have hsurj : Function.Surjective restr := fun y => by
    refine ⟨fun u => if h : i ≤ i₀ + u.1 ∧ i₀ + u.1 < i + m then y ⟨i₀ + u.1 - i, by omega⟩ else 0, ?_⟩
    funext t
    have h1 : i₀ + (i + t.1 - i₀) = i + t.1 := by have := hi₀_in t; omega
    simp only [restr, AddMonoidHom.mk'_apply, h1]
    rw [dite_eq_left ⟨Nat.le_add_right i t.1, by have := t.2; omega⟩]
    exact congrArg y (Fin.ext (by dsimp; omega))
  have hcomp : (restr : (Fin κ → ZMod 3329) → (Fin m → ZMod 3329)) ∘ blockProj i₀ κ hi₀_le =
      blockProj i m him := by
    funext w t
    simp only [Function.comp_apply, restr, AddMonoidHom.mk'_apply, blockProj]
    exact congrArg w.coefficients (Fin.ext (by have := hi₀_in t; dsimp; omega))
  rw [← hcomp]
  exact (hasLaw_unif_of_surjective restr hsurj).comp (hasLaw_blockProj_eq hI hi₀_le)

/-- **Exact Box-in-Ideal Counting Bound (`κ ≤ m`)**: if `Nat.card I = 3329 ^ κ` and `κ ≤ m`
with `i + m ≤ 2 ^ 8`, and `2 * B + 1 ≤ 3329`, then the number of vectors `v : Fin m → ℤ` with
`∀ j, |v j| ≤ B` whose mod-3329 reduction lies in `blockProj i m '' I` is at most `(2 * B + 1) ^ κ`. -/
theorem card_box_inter_blockProj_le {I : Ideal (NegacyclicMod (2 ^ 8) 3329)} {κ i m B : ℕ}
    (hI : Nat.card I = 3329 ^ κ) (hκm : κ ≤ m) (him : i + m ≤ 2 ^ 8) (hB : 2 * B + 1 ≤ 3329) :
    ((Fintype.piFinset fun _ : Fin m => Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun v =>
      ∃ w ∈ I, blockProj i m him w = fun t => (v t : ZMod 3329)).card ≤ (2 * B + 1) ^ κ := by
  let S := (Fintype.piFinset fun _ : Fin m => Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun v =>
    ∃ w ∈ I, blockProj i m him w = fun t => (v t : ZMod 3329)
  let T := Fintype.piFinset fun _ : Fin κ => Finset.Icc (-(B : ℤ)) (B : ℤ)
  let proj : (Fin m → ℤ) → (Fin κ → ℤ) := fun v t => v ⟨t.1, by omega⟩
  have hT_card : T.card = (2 * B + 1) ^ κ := by
    simp only [T, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Int.card_Icc]
    omega
  have hmaps : Set.MapsTo proj (S : Set (Fin m → ℤ)) (T : Set (Fin κ → ℤ)) := by
    intro v hv
    simp only [Finset.mem_coe, S, Finset.mem_filter, T, Fintype.mem_piFinset] at hv ⊢
    intro t
    exact hv.1 ⟨t.1, by omega⟩
  have hinj : Set.InjOn proj (S : Set (Fin m → ℤ)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨hv₁_box, w₁, hw₁, hbw₁⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv₁)
    obtain ⟨hv₂_box, w₂, hw₂, hbw₂⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv₂)
    have hdiff_zero : w₁ - w₂ = 0 := by
      refine eq_zero_of_consecutive (n := 2 ^ 8) (q := 3329) hI (by omega : i + κ ≤ 2 ^ 8)
        (I.sub_mem hw₁ hw₂) fun j hj1 hj2 => ?_
      rw [map_sub, Pi.sub_apply]
      have ht₁ := congrFun hbw₁ ⟨j.1 - i, by omega⟩
      have ht₂ := congrFun hbw₂ ⟨j.1 - i, by omega⟩
      have hidx : (⟨i + (j.1 - i), by omega⟩ : Fin (2 ^ 8)) = j := by apply Fin.ext; dsimp; omega
      simp only [blockProj, hidx] at ht₁ ht₂
      rw [ht₁, ht₂]
      have hp := congrFun heq ⟨j.1 - i, by omega⟩
      simp only [proj] at hp
      rw [hp, sub_self]
    have hw_eq : w₁ = w₂ := sub_eq_zero.1 hdiff_zero
    funext t
    have hmod : (v₁ t : ZMod 3329) = (v₂ t : ZMod 3329) := by
      have h1 := congrFun hbw₁ t
      have h2 := congrFun hbw₂ t
      rw [hw_eq] at h1
      exact h1.symm.trans h2
    have hb₁ := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hv₁_box t)
    have hb₂ := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hv₂_box t)
    have hsmall : |v₁ t - v₂ t| < (3329 : ℤ) := by rw [abs_lt]; omega
    have hmod_sub : ((v₁ t - v₂ t : ℤ) : ZMod 3329) = 0 := by
      rw [Int.cast_sub, sub_eq_zero]; exact hmod
    have hdvd : (3329 : ℤ) ∣ v₁ t - v₂ t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hmod_sub
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hdvd hsmall)
  calc S.card ≤ T.card := Finset.card_le_card_of_injOn proj hmaps hinj
    _ = (2 * B + 1) ^ κ := hT_card

/-- Specialization to `m = 2 ^ 8, i = 0`: at most `(2 * B + 1) ^ κ` polynomials `x : Negacyclic ℤ (2 ^ 8)`
with coefficients in `[-B, B]` reduce into an ideal `I` of size `3329 ^ κ`. -/
theorem card_box_polys_in_ideal_le {I : Ideal (NegacyclicMod (2 ^ 8) 3329)} {κ B : ℕ}
    (hI : Nat.card I = 3329 ^ κ) (hB : 2 * B + 1 ≤ 3329) :
    ((Fintype.piFinset fun _ : Fin (2 ^ 8) => Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun v =>
      Negacyclic.reduceCoefficients 3329 (Negacyclic.ofCoefficients v) ∈ I).card ≤
      (2 * B + 1) ^ κ := by
  have hκ256 : κ ≤ 2 ^ 8 := by
    have hle : Nat.card I ≤ Nat.card (NegacyclicMod (2 ^ 8) 3329) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [hI, Negacyclic.card_mod] at hle
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3329)).1 hle
  refine (Finset.card_le_card ?_).trans (card_box_inter_blockProj_le (i := 0) (m := 2 ^ 8) hI hκ256 (by omega) hB)
  intro v hv
  obtain ⟨hbox, hmem⟩ := Finset.mem_filter.1 hv
  refine Finset.mem_filter.2 ⟨hbox, Negacyclic.reduceCoefficients 3329 (Negacyclic.ofCoefficients v), hmem, ?_⟩
  funext t
  simp [blockProj, Negacyclic.coefficients_ofCoefficients]

/-! ## 3. Exact Linear Projections `projH`, `projH1`, `projRoot` & `bucket8` -/

/-- Matrix-vector product followed by contiguous block extraction `[i₀, i₀ + m)` on both rows. -/
@[expose] noncomputable def matBlock (i₀ m : ℕ) (him : i₀ + m ≤ 2 ^ 8)
    (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) : Fin 2 → Fin m → ZMod 3329 :=
  fun r => blockProj i₀ m him ((A *ᵥ reduceVector 3329 Δs) r)

/-- Level-2 exact mod-3329 map `H` on `68` coords (`34` from row 0 + `34` from row 1). -/
@[expose] noncomputable def projH (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin 34 → ℤ) : Fin 2 → Fin 34 → ZMod 3329 :=
  fun r j => matBlock 0 34 (by omega) A Δs r j + (Δe r j : ZMod 3329)

/-- Level-1 exact mod-3329 map `H1` on `36` coords (`18` from row 0 + `18` from row 1). -/
@[expose] noncomputable def projH1 (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin 18 → ℤ) : Fin 2 → Fin 18 → ZMod 3329 :=
  fun r j => matBlock 0 18 (by omega) A Δs r j + (Δe r j : ZMod 3329)

/-- Level-3 (root) mod-3329 projection on `148` disjoint coords (`[34..107]` from each row). -/
@[expose] noncomputable def projRoot (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))
    (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) : Fin 2 → Fin 74 → ZMod 3329 :=
  matBlock 34 74 (by omega) A Δs

/-- 8-bucket partition of `ZMod 3329` (`x ↦ x.val / 417 ∈ Fin 8`).
Buckets `0..6` have width `417`, bucket `7` has width `410` (`7 * 417 + 410 = 3329`). -/
@[expose] def bucket8 (x : ZMod 3329) : Fin 8 :=
  ⟨x.val / 417, by have := x.val_lt; omega⟩

/-- Exact cardinality of each bucket `b ∈ Fin 8` is at most `417`. -/
theorem card_bucket8_le (b : Fin 8) :
    (Finset.univ.filter fun x : ZMod 3329 => bucket8 x = b).card ≤ 417 := by
  have hsub : (Finset.univ.filter fun x : ZMod 3329 => bucket8 x = b) ⊆
      (Finset.Ico (b.1 * 417) ((b.1 + 1) * 417)).image (fun n : ℕ => (n : ZMod 3329)) := by
    intro x hx
    have hb : x.val / 417 = b.1 := congrArg Fin.val (Finset.mem_filter.1 hx).2
    refine Finset.mem_image.2 ⟨x.val, Finset.mem_Ico.2 ⟨?_, ?_⟩, ZMod.natCast_zmod_val x⟩ <;> omega
  calc (Finset.univ.filter fun x : ZMod 3329 => bucket8 x = b).card
      ≤ ((Finset.Ico (b.1 * 417) ((b.1 + 1) * 417)).image (fun n : ℕ => (n : ZMod 3329))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Ico (b.1 * 417) ((b.1 + 1) * 417)).card := Finset.card_image_le
    _ = 417 := by simp [Nat.card_Ico]; omega

/-- Single-step boundary crossing count for `bucket8`: adding `1` crosses a bucket boundary
at most `8` times across `ZMod 3329`. -/
private theorem card_bucket8_step_one_le :
    (Finset.univ.filter fun u : ZMod 3329 => bucket8 u ≠ bucket8 (u + 1)).card ≤ 8 := by
  let bpts : Finset (ZMod 3329) :=
    {(416 : ZMod 3329), 833, 1250, 1667, 2084, 2501, 2918, 3328}
  have hsub : (Finset.univ.filter fun u : ZMod 3329 => bucket8 u ≠ bucket8 (u + 1)) ⊆ bpts := by
    intro u hu
    have hne : bucket8 u ≠ bucket8 (u + 1) := (Finset.mem_filter.1 hu).2
    have hult : u.val < 3329 := u.val_lt
    by_cases hlast : u.val = 3328
    · have hu_eq : u = (3328 : ZMod 3329) := by rw [← ZMod.natCast_zmod_val u, hlast]; rfl
      rw [hu_eq]; simp [bpts]
    · have hsucc : (u + 1).val = u.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one]
        exact Nat.mod_eq_of_lt (by omega)
      have hdiv_ne : u.val / 417 ≠ (u.val + 1) / 417 := by
        intro h; apply hne; apply Fin.ext; simp [bucket8, hsucc, h]
      have hcases : u.val = 416 ∨ u.val = 833 ∨ u.val = 1250 ∨ u.val = 1667 ∨
          u.val = 2084 ∨ u.val = 2501 ∨ u.val = 2918 := by omega
      rcases hcases with h | h | h | h | h | h | h <;>
        · have hu_eq : u = ((u.val : ℕ) : ZMod 3329) := (ZMod.natCast_zmod_val u).symm
          rw [hu_eq, h]; simp [bpts]
  calc (Finset.univ.filter fun u : ZMod 3329 => bucket8 u ≠ bucket8 (u + 1)).card
      ≤ bpts.card := Finset.card_le_card hsub
    _ ≤ 8 := by decide

/-- For any fixed `y : ZMod 3329` and integer `e`, the number of `δ ∈ ZMod 3329`
where `bucket8 (y + δ) ≠ bucket8 (y + e + δ)` is at most `8 * e.natAbs`! -/
theorem card_bucket8_crossings_le (y : ZMod 3329) (e : ℤ) :
    (Finset.univ.filter fun δ : ZMod 3329 => bucket8 (y + δ) ≠ bucket8 (y + (e : ZMod 3329) + δ)).card ≤
      8 * e.natAbs := by
  have hstep_pos : ∀ z : ZMod 3329,
      (Finset.univ.filter fun δ : ZMod 3329 => bucket8 (z + δ) ≠ bucket8 (z + 1 + δ)).card ≤ 8 := by
    intro z
    have hbij : (Finset.univ.filter fun δ : ZMod 3329 => bucket8 (z + δ) ≠ bucket8 (z + 1 + δ)).card =
        (Finset.univ.filter fun u : ZMod 3329 => bucket8 u ≠ bucket8 (u + 1)).card := by
      refine Finset.card_bij (fun δ _ => z + δ) ?_ ?_ ?_
      · intro δ hδ
        have h := (Finset.mem_filter.1 hδ).2
        have h1 : z + 1 + δ = z + δ + 1 := by ring
        rw [h1] at h
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
      · intro δ₁ _ δ₂ _ h; exact add_left_cancel h
      · intro u hu
        refine ⟨u - z, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by ring⟩
        have h := (Finset.mem_filter.1 hu).2
        have h1 : z + (u - z) = u := by ring
        have h2 : z + 1 + (u - z) = u + 1 := by ring
        rwa [h1, h2]
    rw [hbij]
    exact card_bucket8_step_one_le
  have hnat : ∀ (k : ℕ) (z : ZMod 3329),
      (Finset.univ.filter fun δ : ZMod 3329 => bucket8 (z + δ) ≠ bucket8 (z + (k : ZMod 3329) + δ)).card ≤ 8 * k := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      have hsub : (Finset.univ.filter fun δ : ZMod 3329 =>
            bucket8 (z + δ) ≠ bucket8 (z + ((k + 1 : ℕ) : ZMod 3329) + δ)) ⊆
          (Finset.univ.filter fun δ : ZMod 3329 =>
            bucket8 (z + δ) ≠ bucket8 (z + (k : ZMod 3329) + δ)) ∪
          (Finset.univ.filter fun δ : ZMod 3329 =>
            bucket8 (z + (k : ZMod 3329) + δ) ≠ bucket8 (z + (k : ZMod 3329) + 1 + δ)) := by
        intro δ hδ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hδ ⊢
        by_contra h
        push Not at h
        apply hδ
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
        exact h.1.trans h.2
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ 8 * k + 8 := Nat.add_le_add (ih z) (hstep_pos (z + (k : ZMod 3329)))
        _ = 8 * (k + 1) := by ring
  cases e with
  | ofNat k => simpa using hnat k y
  | negSucc k =>
    have hbij : (Finset.univ.filter fun δ : ZMod 3329 =>
          bucket8 (y + δ) ≠ bucket8 (y + (Int.negSucc k : ZMod 3329) + δ)).card =
        (Finset.univ.filter fun δ : ZMod 3329 =>
          bucket8 ((y - ((k + 1 : ℕ) : ZMod 3329)) + δ) ≠
            bucket8 ((y - ((k + 1 : ℕ) : ZMod 3329)) + ((k + 1 : ℕ) : ZMod 3329) + δ)).card := by
      refine congrArg Finset.card (Finset.filter_congr fun δ _ => ?_)
      have hcast : (Int.negSucc k : ZMod 3329) = -((k + 1 : ℕ) : ZMod 3329) := by
        simp [Int.cast_negSucc]
      have h1 : y + -((k + 1 : ℕ) : ZMod 3329) + δ = y - ((k + 1 : ℕ) : ZMod 3329) + δ := by
        rw [sub_eq_add_neg]
      have h2 : y - ((k + 1 : ℕ) : ZMod 3329) + ((k + 1 : ℕ) : ZMod 3329) + δ = y + δ := by
        rw [sub_add_cancel]
      rw [hcast, h1, h2, ne_comm]
    rw [hbij]
    simpa [Int.natAbs_negSucc] using hnat (k + 1) (y - ((k + 1 : ℕ) : ZMod 3329))

/-! ## 4. Exact Pushforward Law of `matBlock` over Uniform `A` -/

/-- For any `Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)` with `secretIdealRank Δs = r`:
if `m ≤ 2 * r` and `i₀ + m ≤ 2 ^ 8`, then `matBlock i₀ m him A Δs` has the **exact uniform
distribution** on `Fin 2 → Fin m → ZMod 3329` over uniform `A`! -/
theorem hasLaw_matBlock_of_le (i₀ m : ℕ) (him : i₀ + m ≤ 2 ^ 8)
    (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (hm : m ≤ 2 * secretIdealRank Δs) :
    HasLaw (fun A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329) => matBlock i₀ m him A Δs)
      (unif (Fin 2 → Fin m → ZMod 3329)) (unif _) := by
  have hI_card : Nat.card ((idealOf 3329 Δs).map (Negacyclic.reduceCoefficients 3329)) =
      3329 ^ (2 * secretIdealRank Δs) := (secretIdealRank_spec Δs).2
  have hrow := hasLaw_blockProj_of_le hI_card hm him
  have hpi := Measure.pi_map_pi (ι := Fin 2) fun _ => hrow.aemeasurable
  simp only [hrow.map_eq, ← uniformOn_pi, Set.pi_univ] at hpi
  have hstep : HasLaw (fun y : Fin 2 → NegacyclicMod (2 ^ 8) 3329 => fun r => blockProj i₀ m him (y r))
      (unif (Fin 2 → Fin m → ZMod 3329))
      (uniformOn {y : Fin 2 → NegacyclicMod (2 ^ 8) 3329 |
        ∀ r, y r ∈ (idealOf 3329 Δs).map (Negacyclic.reduceCoefficients 3329)}) := by
    refine ⟨Measurable.aemeasurable .of_discrete, ?_⟩
    have hset : {y : Fin 2 → NegacyclicMod (2 ^ 8) 3329 |
        ∀ r, y r ∈ (idealOf 3329 Δs).map (Negacyclic.reduceCoefficients 3329)} =
        Set.univ.pi fun _ : Fin 2 =>
          ((idealOf 3329 Δs).map (Negacyclic.reduceCoefficients 3329) : Set (NegacyclicMod (2 ^ 8) 3329)) := by
      ext y; simp
    rw [hset]
    exact hpi
  exact hstep.comp (hasLaw_mulVec (m := 2) (d := 2) (q := 3329) Δs)

/-- Exact collision probability for `matBlock` when `m ≤ 2 * secretIdealRank Δs`:
for ANY target `y : Fin 2 → Fin m → ZMod 3329`,
`Pr_A[matBlock i₀ m him A Δs = y] = (3329 ^ (2 * m))⁻¹`. -/
theorem prob_matBlock_eq_of_le (i₀ m : ℕ) (him : i₀ + m ≤ 2 ^ 8)
    (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (hm : m ≤ 2 * secretIdealRank Δs)
    (y : Fin 2 → Fin m → ZMod 3329) :
    (unif (Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))).real
      {A | matBlock i₀ m him A Δs = y} = ((3329 : ℝ) ^ (2 * m))⁻¹ := by
  have hl := (hasLaw_matBlock_of_le i₀ m him Δs hm).measureReal_eq (p := (· = y)) .of_discrete
  rw [hl, unif_real, Set.ofPred_eq_eq_singleton, Nat.card_unique]
  have hcard : Nat.card (Fin 2 → Fin m → ZMod 3329) = 3329 ^ (2 * m) := by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [hcard, Nat.cast_one, one_div]
  norm_cast

/-- Exact collision probability for `projH` when `secretIdealRank Δs ≥ 17` (`2 * r ≥ 34`):
`Pr_A[projH A Δs Δe = 0] = (3329 ^ 68)⁻¹`. -/
theorem prob_projH_eq_zero_of_ge (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin 34 → ℤ)
    (hr : 17 ≤ secretIdealRank Δs) :
    (unif (Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))).real
      {A | projH A Δs Δe = 0} = ((3329 : ℝ) ^ 68)⁻¹ := by
  have hset : {A | projH A Δs Δe = 0} =
      {A | matBlock 0 34 (by omega) A Δs = fun r j => -(Δe r j : ZMod 3329)} := by
    ext A; simp only [Set.mem_ofPred_eq, projH, funext_iff, Pi.zero_apply, add_eq_zero_iff_eq_neg]
  rw [hset]
  exact prob_matBlock_eq_of_le 0 34 (by omega) Δs (by omega) _

/-- Exact collision probability for `projH1` when `secretIdealRank Δs ≥ 9` (`2 * r ≥ 18`):
`Pr_A[projH1 A Δs Δe = 0] = (3329 ^ 36)⁻¹`. -/
theorem prob_projH1_eq_zero_of_ge (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin 18 → ℤ)
    (hr : 9 ≤ secretIdealRank Δs) :
    (unif (Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))).real
      {A | projH1 A Δs Δe = 0} = ((3329 : ℝ) ^ 36)⁻¹ := by
  have hset : {A | projH1 A Δs Δe = 0} =
      {A | matBlock 0 18 (by omega) A Δs = fun r j => -(Δe r j : ZMod 3329)} := by
    ext A; simp only [Set.mem_ofPred_eq, projH1, funext_iff, Pi.zero_apply, add_eq_zero_iff_eq_neg]
  rw [hset]
  exact prob_matBlock_eq_of_le 0 18 (by omega) Δs (by omega) _

/-- Low-rank collision probability for `matBlock 0 m` when `2 * r ≤ m`:
at most `(3329 ^ (4 * r))⁻¹`. -/
theorem prob_matBlock_eq_le_low (m : ℕ) (hm256 : m ≤ 2 ^ 8)
    (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (hrm : 2 * secretIdealRank Δs ≤ m)
    (y : Fin 2 → Fin m → ZMod 3329) :
    (unif (Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))).real
      {A | matBlock 0 m (by omega) A Δs = y} ≤
      ((3329 : ℝ) ^ (4 * secretIdealRank Δs))⁻¹ := by
  let κ := 2 * secretIdealRank Δs
  have hsub : {A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329) |
        matBlock 0 m (by omega) A Δs = y} ⊆
      {A | matBlock 0 κ (by omega) A Δs = fun r j => y r ⟨j.1, by omega⟩} := by
    intro A hA
    funext r j
    have := congrFun (congrFun hA r) ⟨j.1, by omega⟩
    simpa [matBlock, blockProj] using this
  calc (unif _).real {A | matBlock 0 m (by omega) A Δs = y}
      ≤ (unif _).real {A | matBlock 0 κ (by omega) A Δs = fun r j => y r ⟨j.1, by omega⟩} :=
        MeasureTheory.measureReal_mono hsub (measure_ne_top _ _)
    _ = ((3329 : ℝ) ^ (2 * κ))⁻¹ := prob_matBlock_eq_of_le 0 κ (by omega) Δs le_rfl _
    _ = ((3329 : ℝ) ^ (4 * secretIdealRank Δs))⁻¹ := by
        congr 2; dsimp [κ]; ring

/-! ## 5. Low-Rank Collision Union Bounds for `H` (`m2 = 68`) and `H1` (`m1 = 36`) -/

/-- Helper: box of `Fin 2 → Fin k → ℤ` vectors with coordinates in `[-B, B]`. -/
private noncomputable def intBox2 (k B : ℕ) : Finset (Fin 2 → Fin k → ℤ) :=
  Fintype.piFinset fun _ : Fin 2 =>
    Fintype.piFinset fun _ : Fin k => Finset.Icc (-(B : ℤ)) (B : ℤ)

private theorem mem_intBox2 {k B : ℕ} {v : Fin 2 → Fin k → ℤ} :
    v ∈ intBox2 k B ↔ ∀ i j, |v i j| ≤ B := by
  simp only [intBox2, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

private noncomputable def polyOfBox (v : Fin 2 → Fin (2 ^ 8) → ℤ) : Fin 2 → Negacyclic ℤ (2 ^ 8) :=
  fun i => Negacyclic.ofCoefficients (v i)

private noncomputable def idealsOfRank (r : ℕ) : Finset (Ideal (Negacyclic ℤ (2 ^ 8))) :=
  (idealDivisors (2 ^ 8) 3329).filter fun 𝔞 =>
    Nat.card (𝔞.map (Negacyclic.reduceCoefficients 3329)) = 3329 ^ (2 * r)

private theorem card_intBox2_ideal_le (B r : ℕ) (hB : 2 * B + 1 ≤ 3329)
    {𝔞 : Ideal (Negacyclic ℤ (2 ^ 8))} (h𝔞 : 𝔞 ∈ idealsOfRank r) :
    ((intBox2 (2 ^ 8) B).filter fun v => idealOf 3329 (polyOfBox v) = 𝔞).card ≤
      (2 * B + 1) ^ (4 * r) := by
  have hI_card : Nat.card (𝔞.map (Negacyclic.reduceCoefficients 3329)) = 3329 ^ (2 * r) :=
    (Finset.mem_filter.1 h𝔞).2
  let I := 𝔞.map (Negacyclic.reduceCoefficients 3329)
  let singleS := (Fintype.piFinset fun _ : Fin (2 ^ 8) => Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
    fun u => Negacyclic.reduceCoefficients 3329 (Negacyclic.ofCoefficients u) ∈ I
  have hsubS : (intBox2 (2 ^ 8) B).filter (fun v => idealOf 3329 (polyOfBox v) = 𝔞) ⊆
      Fintype.piFinset fun _ : Fin 2 => singleS := by
    intro v hv
    obtain ⟨hbox, hideal⟩ := Finset.mem_filter.1 hv
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2 ⟨Fintype.mem_piFinset.1 hbox i, ?_⟩
    change Negacyclic.reduceCoefficients 3329 (polyOfBox v i) ∈ 𝔞.map (Negacyclic.reduceCoefficients 3329)
    rw [← hideal]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
  calc ((intBox2 (2 ^ 8) B).filter _).card ≤ (Fintype.piFinset fun _ : Fin 2 => singleS).card :=
        Finset.card_le_card hsubS
    _ = singleS.card ^ 2 := by simp [Fintype.card_piFinset]
    _ ≤ ((2 * B + 1) ^ (2 * r)) ^ 2 :=
        Nat.pow_le_pow_left (card_box_polys_in_ideal_le hI_card hB) 2
    _ = (2 * B + 1) ^ (4 * r) := by rw [← pow_mul]; congr 1; ring

private theorem card_intBox2_block_le (m B r : ℕ) (hm256 : m ≤ 2 ^ 8) (hB : 2 * B + 1 ≤ 3329)
    (hrm : 2 * r ≤ m) {𝔞 : Ideal (Negacyclic ℤ (2 ^ 8))} (h𝔞 : 𝔞 ∈ idealsOfRank r) :
    ((intBox2 m B).filter fun e => ∀ i, ∃ w ∈ 𝔞.map (Negacyclic.reduceCoefficients 3329),
      blockProj 0 m (by omega) w = fun j => -(e i j : ZMod 3329)).card ≤
      (2 * B + 1) ^ (4 * r) := by
  have hI_card : Nat.card (𝔞.map (Negacyclic.reduceCoefficients 3329)) = 3329 ^ (2 * r) :=
    (Finset.mem_filter.1 h𝔞).2
  let I := 𝔞.map (Negacyclic.reduceCoefficients 3329)
  let singleE := (Fintype.piFinset fun _ : Fin m => Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
    fun u => ∃ w ∈ I, blockProj 0 m (by omega) w = fun j => (u j : ZMod 3329)
  have hsubE : (intBox2 m B).filter (fun e => ∀ i, ∃ w ∈ I,
      blockProj 0 m (by omega) w = fun j => -(e i j : ZMod 3329)) ⊆
      Fintype.piFinset fun _ : Fin 2 => singleE := by
    intro e he
    obtain ⟨hbox, hmem⟩ := Finset.mem_filter.1 he
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2 ⟨Fintype.mem_piFinset.1 hbox i, ?_⟩
    obtain ⟨w, hw, hbw⟩ := hmem i
    refine ⟨-w, I.neg_mem hw, ?_⟩
    funext j
    have := congrFun hbw j
    simp only [blockProj, map_neg, Pi.neg_apply] at this ⊢
    rw [this, neg_neg]
  calc ((intBox2 m B).filter _).card ≤ (Fintype.piFinset fun _ : Fin 2 => singleE).card :=
        Finset.card_le_card hsubE
    _ = singleE.card ^ 2 := by simp [Fintype.card_piFinset]
    _ ≤ ((2 * B + 1) ^ (2 * r)) ^ 2 :=
        Nat.pow_le_pow_left (card_box_inter_blockProj_le hI_card hrm (by omega) hB) 2
    _ = (2 * B + 1) ^ (4 * r) := by rw [← pow_mul]; congr 1; ring

/-- Helper: 1-step union bound over a finset with uniform per-element bound. -/
private theorem measureReal_biUnion_finset_const_le {α ι : Type} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (S : Finset ι) (f : ι → Set α) (c : ℝ)
    (h : ∀ x ∈ S, μ.real (f x) ≤ c) :
    μ.real (⋃ x ∈ S, f x) ≤ (S.card : ℝ) * c := by
  calc μ.real (⋃ x ∈ S, f x)
      ≤ ∑ x ∈ S, μ.real (f x) := MeasureTheory.measureReal_biUnion_finset_le S f
    _ ≤ ∑ _x ∈ S, c := Finset.sum_le_sum h
    _ = (S.card : ℝ) * c := by simp only [Finset.sum_const, nsmul_eq_mul]

/-- Helper: single-rank (`2 * r < m`) low-rank collision probability bound. -/
private theorem prob_lowRank_fixed_r_le (m B r : ℕ) (hm256 : m ≤ 2 ^ 8) (hB : 2 * B + 1 ≤ 3329)
    (hrm : 2 * r < m) :
    (unif (Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))).real
      {A | ∃ (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin m → ℤ),
        (∀ i j, |(Δs i).coefficients j| ≤ B) ∧
        (∀ i j, |Δe i j| ≤ B) ∧
        secretIdealRank Δs = r ∧
        (fun i j => matBlock 0 m (by omega) A Δs i j + (Δe i j : ZMod 3329)) = 0} ≤
      (Nat.choose 128 r : ℝ) * (((2 * B + 1 : ℝ) ^ 8 / (3329 : ℝ) ^ 4) ^ r) := by
  let S_of (𝔞 : Ideal (Negacyclic ℤ (2 ^ 8))) :=
    (intBox2 (2 ^ 8) B).filter fun v => idealOf 3329 (polyOfBox v) = 𝔞
  let E_of (𝔞 : Ideal (Negacyclic ℤ (2 ^ 8))) :=
    (intBox2 m B).filter fun e => ∀ i, ∃ w ∈ 𝔞.map (Negacyclic.reduceCoefficients 3329),
      blockProj 0 m (by omega) w = fun j => -(e i j : ZMod 3329)
  let ev (v : Fin 2 → Fin (2 ^ 8) → ℤ) (e : Fin 2 → Fin m → ℤ) :
      Set (Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)) :=
    {A | matBlock 0 m (by omega) A (polyOfBox v) = fun i j => -(e i j : ZMod 3329)}
  have hcover :
      {A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329) |
        ∃ (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin m → ℤ),
          (∀ i j, |(Δs i).coefficients j| ≤ B) ∧ (∀ i j, |Δe i j| ≤ B) ∧
          secretIdealRank Δs = r ∧
          (fun i j => matBlock 0 m (by omega) A Δs i j + (Δe i j : ZMod 3329)) = 0} ⊆
      ⋃ 𝔞 ∈ idealsOfRank r, ⋃ v ∈ S_of 𝔞, ⋃ e ∈ E_of 𝔞, ev v e := by
    intro A ⟨Δs, Δe, hBs, hBe, hr_eq, hzero⟩
    let 𝔞 := idealOf 3329 Δs
    have h𝔞_mem : 𝔞 ∈ idealsOfRank r := Finset.mem_filter.2
      ⟨idealOf_mem_idealDivisors (by decide) Δs, hr_eq ▸ (secretIdealRank_spec Δs).2⟩
    let v : Fin 2 → Fin (2 ^ 8) → ℤ := fun i => (Δs i).coefficients
    have hv_poly : polyOfBox v = Δs := by
      funext i; exact Negacyclic.ofCoefficients_coefficients (Δs i)
    have hA_eq : A ∈ ev v Δe := by
      change matBlock 0 m (by omega) A (polyOfBox v) = fun i j => -(Δe i j : ZMod 3329)
      rw [hv_poly]; funext i j
      exact eq_neg_of_add_eq_zero_left (congrFun (congrFun hzero i) j)
    refine Set.mem_biUnion h𝔞_mem <|
      Set.mem_biUnion (Finset.mem_filter.2 ⟨mem_intBox2.2 hBs, by rw [hv_poly]⟩) <|
      Set.mem_biUnion (Finset.mem_filter.2 ⟨mem_intBox2.2 hBe, fun i => ?_⟩) hA_eq
    refine ⟨(A *ᵥ reduceVector 3329 Δs) i, ?_, ?_⟩
    · have hmap : 𝔞.map (Negacyclic.reduceCoefficients 3329) =
          Ideal.span (Set.range (reduceVector 3329 Δs)) := by
        dsimp [𝔞]; unfold idealOf
        rw [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).2 Negacyclic.ker_reduce.ge,
          sup_bot_eq, Ideal.map_span, ← Set.range_comp]; rfl
      rw [hmap, Ideal.mem_span_range_iff_exists_fun]
      exact ⟨fun k => A i k, rfl⟩
    · funext j
      simpa [hv_poly, matBlock] using congrFun (congrFun hA_eq i) j
  have hper_a : ∀ 𝔞 ∈ idealsOfRank r,
      (unif _).real (⋃ v ∈ S_of 𝔞, ⋃ e ∈ E_of 𝔞, ev v e) ≤
        ((2 * B + 1 : ℝ) ^ 8 / (3329 : ℝ) ^ 4) ^ r := by
    intro 𝔞 h𝔞
    have hI_card : Nat.card (𝔞.map (Negacyclic.reduceCoefficients 3329)) = 3329 ^ (2 * r) :=
      (Finset.mem_filter.1 h𝔞).2
    have hv_card : (S_of 𝔞).card ≤ (2 * B + 1) ^ (4 * r) := card_intBox2_ideal_le B r hB h𝔞
    have he_card : (E_of 𝔞).card ≤ (2 * B + 1) ^ (4 * r) := card_intBox2_block_le m B r hm256 hB (by omega) h𝔞
    have hper_v : ∀ v ∈ S_of 𝔞,
        (unif _).real (⋃ e ∈ E_of 𝔞, ev v e) ≤ ((E_of 𝔞).card : ℝ) * ((3329 : ℝ) ^ (4 * r))⁻¹ := by
      intro v hv
      refine measureReal_biUnion_finset_const_le (E_of 𝔞) (ev v) _ fun e _ => ?_
      have hv_eq : idealOf 3329 (polyOfBox v) = 𝔞 := (Finset.mem_filter.1 hv).2
      have hr_eq : secretIdealRank (polyOfBox v) = r := by
        have hs := (secretIdealRank_spec (polyOfBox v)).2
        rw [hv_eq, hI_card] at hs
        have h2 := Nat.pow_right_injective (by decide : 2 ≤ 3329) hs; omega
      simpa [ev, hr_eq] using prob_matBlock_eq_le_low m hm256 (polyOfBox v) (by omega)
        (fun i j => -(e i j : ZMod 3329))
    calc (unif _).real (⋃ v ∈ S_of 𝔞, ⋃ e ∈ E_of 𝔞, ev v e)
        ≤ ((S_of 𝔞).card : ℝ) * (((E_of 𝔞).card : ℝ) * ((3329 : ℝ) ^ (4 * r))⁻¹) :=
          measureReal_biUnion_finset_const_le (S_of 𝔞) _ _ hper_v
      _ ≤ ((2 * B + 1 : ℝ) ^ (4 * r)) * (((2 * B + 1 : ℝ) ^ (4 * r)) * ((3329 : ℝ) ^ (4 * r))⁻¹) := by
          refine mul_le_mul (by exact_mod_cast hv_card)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast he_card) (by positivity))
            (by positivity) (by positivity)
      _ = ((2 * B + 1 : ℝ) ^ 8 / (3329 : ℝ) ^ 4) ^ r := by
          rw [← mul_assoc, div_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv, ← pow_add]
          congr 1; ring_nf
  calc (unif _).real _
      ≤ (unif _).real (⋃ 𝔞 ∈ idealsOfRank r, ⋃ v ∈ S_of 𝔞, ⋃ e ∈ E_of 𝔞, ev v e) :=
        MeasureTheory.measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ((idealsOfRank r).card : ℝ) * (((2 * B + 1 : ℝ) ^ 8 / (3329 : ℝ) ^ 4) ^ r) :=
        measureReal_biUnion_finset_const_le (idealsOfRank r) _ _ hper_a
    _ ≤ (Nat.choose 128 r : ℝ) * (((2 * B + 1 : ℝ) ^ 8 / (3329 : ℝ) ^ 4) ^ r) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_idealDivisors_with_rank_le r

/-- General low-rank collision union bound for any `m ≤ 2 ^ 8` and box bound `B` (`2*B+1 ≤ 3329`). -/
theorem prob_exists_lowRank_collision_le (m B : ℕ) (hm256 : m ≤ 2 ^ 8) (hB : 2 * B + 1 ≤ 3329) :
    (unif (Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))).real
      {A | ∃ (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin m → ℤ),
        (∀ i j, |(Δs i).coefficients j| ≤ B) ∧
        (∀ i j, |Δe i j| ≤ B) ∧
        1 ≤ secretIdealRank Δs ∧ 2 * secretIdealRank Δs < m ∧
        (fun i j => matBlock 0 m (by omega) A Δs i j + (Δe i j : ZMod 3329)) = 0} ≤
      ∑ r ∈ Finset.Icc 1 ((m - 1) / 2),
        (Nat.choose 128 r : ℝ) * (((2 * B + 1 : ℝ) ^ 8 / (3329 : ℝ) ^ 4) ^ r) := by
  have hcover :
      {A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329) |
        ∃ (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin m → ℤ),
          (∀ i j, |(Δs i).coefficients j| ≤ B) ∧ (∀ i j, |Δe i j| ≤ B) ∧
          1 ≤ secretIdealRank Δs ∧ 2 * secretIdealRank Δs < m ∧
          (fun i j => matBlock 0 m (by omega) A Δs i j + (Δe i j : ZMod 3329)) = 0} ⊆
      ⋃ r ∈ Finset.Icc 1 ((m - 1) / 2),
        {A | ∃ (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin m → ℤ),
          (∀ i j, |(Δs i).coefficients j| ≤ B) ∧ (∀ i j, |Δe i j| ≤ B) ∧
          secretIdealRank Δs = r ∧
          (fun i j => matBlock 0 m (by omega) A Δs i j + (Δe i j : ZMod 3329)) = 0} := by
    intro A ⟨Δs, Δe, hs, he, hr1, hrm, hz⟩
    exact Set.mem_biUnion (Finset.mem_Icc.2 ⟨hr1, by omega⟩) ⟨Δs, Δe, hs, he, rfl, hz⟩
  calc (unif _).real _
      ≤ (unif _).real (⋃ r ∈ Finset.Icc 1 ((m - 1) / 2), _) :=
        MeasureTheory.measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ∑ r ∈ Finset.Icc 1 ((m - 1) / 2), (unif _).real _ :=
        MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 ((m - 1) / 2),
          (Nat.choose 128 r : ℝ) * (((2 * B + 1 : ℝ) ^ 8 / (3329 : ℝ) ^ 4) ^ r) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 := (Finset.mem_Icc.1 hr).1
        have hr2 := (Finset.mem_Icc.1 hr).2
        exact prob_lowRank_fixed_r_le m B r hm256 hB (by omega)

/-- Numerical helper: for `c ≤ 1 / 256`, `∑_{r=1}^k C(128, r) * c^r ≤ 256 * c`. -/
theorem sum_choose128_mul_pow_le {k : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc : 256 * c ≤ 1) :
    ∑ r ∈ Finset.Icc 1 k, (Nat.choose 128 r : ℝ) * c ^ r ≤ 256 * c := by
  have hterm : ∀ r ∈ Finset.Icc 1 k, (Nat.choose 128 r : ℝ) * c ^ r ≤ (128 * c) ^ r := by
    intro r _
    have hch : Nat.choose 128 r ≤ 128 ^ r := Nat.choose_le_pow 128 r
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (pow_nonneg hc0 r)
  have h128 : 128 * c ≤ 1 / 2 := by linarith
  have h128_nonneg : 0 ≤ 128 * c := by positivity
  calc ∑ r ∈ Finset.Icc 1 k, (Nat.choose 128 r : ℝ) * c ^ r
      ≤ ∑ r ∈ Finset.Icc 1 k, (128 * c) ^ r := Finset.sum_le_sum hterm
    _ ≤ ∑ r ∈ Finset.Icc 1 k, (128 * c) * (1 / 2 : ℝ) ^ (r - 1) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
        have hpow : (128 * c) ^ r = (128 * c) * (128 * c) ^ (r - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ, mul_comm]
        rw [hpow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h128_nonneg h128 _) h128_nonneg
    _ = (128 * c) * ∑ r ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ (r - 1) := by rw [Finset.mul_sum]
    _ ≤ (128 * c) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ h128_nonneg
        have hgeom : ∀ m : ℕ, ∑ r ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ (r - 1) ≤ 2 - (1 / 2 : ℝ) ^ (m - 1) := by
          intro m
          induction m with
          | zero => norm_num
          | succ m ih =>
            rcases m with _ | m
            · norm_num
            · rw [Finset.sum_Icc_succ_top (by omega)]
              have h1 : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ (m + 1) := by
                rw [pow_succ]; ring
              simp only [Nat.add_sub_cancel] at ih ⊢
              linarith
        have := hgeom k
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k - 1) := by positivity
        linarith
    _ = 256 * c := by ring

/-- **No-Low-Rank-Collisions event** on `A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)`. -/
@[expose] def NoLowRankCollisions (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)) : Prop :=
  (∀ (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin 34 → ℤ),
    (∀ i j, |(Δs i).coefficients j| ≤ 4) → (∀ i j, |Δe i j| ≤ 4) →
    1 ≤ secretIdealRank Δs → secretIdealRank Δs < 17 →
    projH A Δs Δe ≠ 0) ∧
  (∀ (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin 18 → ℤ),
    (∀ i j, |(Δs i).coefficients j| ≤ 2) → (∀ i j, |Δe i j| ≤ 2) →
    1 ≤ secretIdealRank Δs → secretIdealRank Δs < 9 →
    projH1 A Δs Δe ≠ 0)

/-- **Unconditional Low-Rank Collision Probability Bound**:
`Pr_A[¬NoLowRankCollisions A] ≤ 1 / 1000`. -/
theorem prob_not_noLowRankCollisions_le :
    (unif (Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))).real {A | ¬NoLowRankCollisions A} ≤
      (1 : ℝ) / 1000 := by
  let E_H := {A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329) |
    ∃ (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin 34 → ℤ),
      (∀ i j, |(Δs i).coefficients j| ≤ 4) ∧ (∀ i j, |Δe i j| ≤ 4) ∧
      1 ≤ secretIdealRank Δs ∧ 2 * secretIdealRank Δs < 34 ∧
      (fun i j => matBlock 0 34 (by omega) A Δs i j + (Δe i j : ZMod 3329)) = 0}
  let E_H1 := {A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329) |
    ∃ (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin 18 → ℤ),
      (∀ i j, |(Δs i).coefficients j| ≤ 2) ∧ (∀ i j, |Δe i j| ≤ 2) ∧
      1 ≤ secretIdealRank Δs ∧ 2 * secretIdealRank Δs < 18 ∧
      (fun i j => matBlock 0 18 (by omega) A Δs i j + (Δe i j : ZMod 3329)) = 0}
  have hsub : {A | ¬NoLowRankCollisions A} ⊆ E_H ∪ E_H1 := by
    intro A hA
    simp only [Set.mem_ofPred_eq, NoLowRankCollisions, not_and_or] at hA
    rcases hA with h1 | h2
    · left; push Not at h1
      obtain ⟨Δs, Δe, hs, he, hr1, hr2, hz⟩ := h1
      exact ⟨Δs, Δe, hs, he, hr1, by omega, hz⟩
    · right; push Not at h2
      obtain ⟨Δs, Δe, hs, he, hr1, hr2, hz⟩ := h2
      exact ⟨Δs, Δe, hs, he, hr1, by omega, hz⟩
  have hE_H : (unif _).real E_H ≤ 256 * ((9 : ℝ) ^ 8 / (3329 : ℝ) ^ 4) := by
    have h1 := prob_exists_lowRank_collision_le 34 4 (by omega) (by omega)
    have h2 : (2 * (4 : ℕ) + 1 : ℝ) = 9 := by norm_num
    rw [h2] at h1
    exact h1.trans (sum_choose128_mul_pow_le (by positivity) (by norm_num))
  have hE_H1 : (unif _).real E_H1 ≤ 256 * ((5 : ℝ) ^ 8 / (3329 : ℝ) ^ 4) := by
    have h1 := prob_exists_lowRank_collision_le 18 2 (by omega) (by omega)
    have h2 : (2 * (2 : ℕ) + 1 : ℝ) = 5 := by norm_num
    rw [h2] at h1
    exact h1.trans (sum_choose128_mul_pow_le (by positivity) (by norm_num))
  calc (unif _).real {A | ¬NoLowRankCollisions A}
      ≤ (unif _).real (E_H ∪ E_H1) := MeasureTheory.measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (unif _).real E_H + (unif _).real E_H1 := MeasureTheory.measureReal_union_le _ _
    _ ≤ 256 * ((9 : ℝ) ^ 8 / (3329 : ℝ) ^ 4) + 256 * ((5 : ℝ) ^ 8 / (3329 : ℝ) ^ 4) :=
        add_le_add hE_H hE_H1
    _ ≤ 1 / 1000 := by norm_num

/-! ## 6. Exact `(H, H_root)` Bucket-8 Collision Bound for `tbl3` -/

/-- Exact joint collision bound for `tbl3`: for ANY fixed `δ : Fin 2 → Fin 74 → ZMod 3329`,
and ANY fixed `Δs` with `secretIdealRank Δs ≥ 54` (`2 * r ≥ 108 = 34 + 74`),
the probability over uniform `A` that `projH A Δs Δe = 0` AND
`∀ i j, bucket8 (projRoot A Δs i j + δ i j) = bucket8 (δ i j)` is at most
`(3329 ^ 68)⁻¹ * (417 / 3329) ^ 148`. -/
theorem prob_projH_and_bucket8_le_of_ge (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin 34 → ℤ)
    (δ : Fin 2 → Fin 74 → ZMod 3329) (hr : 54 ≤ secretIdealRank Δs) :
    (unif (Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))).real
      {A | projH A Δs Δe = 0 ∧ ∀ i j, bucket8 (projRoot A Δs i j + δ i j) = bucket8 (δ i j)} ≤
      ((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ 148 := by
  let S : Set (Fin 2 → Fin 108 → ZMod 3329) :=
    {v | (∀ i (j : Fin 34), v i ⟨j.1, by omega⟩ = -(Δe i j : ZMod 3329)) ∧
         (∀ i (j : Fin 74), bucket8 (v i ⟨34 + j.1, by omega⟩ + δ i j) = bucket8 (δ i j))}
  have hpre : {A | projH A Δs Δe = 0 ∧ ∀ i j, bucket8 (projRoot A Δs i j + δ i j) = bucket8 (δ i j)} =
      (fun A => matBlock 0 108 (by omega) A Δs) ⁻¹' S := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, projH, projRoot, matBlock, blockProj,
      funext_iff, Pi.zero_apply, add_eq_zero_iff_eq_neg, Nat.zero_add]
  rw [hpre]
  have hl := (hasLaw_matBlock_of_le 0 108 (by omega) Δs (by omega)).measureReal_eq (p := (· ∈ S)) .of_discrete
  change (unif _).real {A | matBlock 0 108 (by omega) A Δs ∈ S} ≤ _
  rw [hl, unif_real]
  change (Nat.card S : ℝ) / (Nat.card (Fin 2 → Fin 108 → ZMod 3329) : ℝ) ≤ _
  let F : Finset (Fin 2 → Fin 108 → ZMod 3329) :=
    Fintype.piFinset fun i => Fintype.piFinset fun k : Fin 108 =>
      if hk : k.1 < 34 then {-(Δe i ⟨k.1, hk⟩ : ZMod 3329)}
      else Finset.univ.filter fun x : ZMod 3329 =>
        bucket8 (x + δ i ⟨k.1 - 34, by omega⟩) = bucket8 (δ i ⟨k.1 - 34, by omega⟩)
  have hS_sub : (S : Set _) ⊆ (F : Set _) := by
    intro v hv
    simp only [Finset.mem_coe, F, Fintype.mem_piFinset]
    intro i k
    split_ifs with hk
    · simp only [Finset.mem_singleton]; exact hv.1 i ⟨k.1, hk⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hidx : (⟨34 + (k.1 - 34), by omega⟩ : Fin 108) = k := by apply Fin.ext; dsimp; omega
      have h2 := hv.2 i ⟨k.1 - 34, by omega⟩
      rwa [hidx] at h2
  have hF_card : F.card ≤ 417 ^ 148 := by
    simp only [F, Fintype.card_piFinset]
    have hrow : ∀ i : Fin 2,
        ∏ k : Fin 108, (if hk : k.1 < 34 then ({-(Δe i ⟨k.1, hk⟩ : ZMod 3329)} : Finset (ZMod 3329))
          else Finset.univ.filter fun x : ZMod 3329 =>
            bucket8 (x + δ i ⟨k.1 - 34, by omega⟩) = bucket8 (δ i ⟨k.1 - 34, by omega⟩)).card ≤
          417 ^ 74 := by
      intro i
      have hsplit : ∏ k : Fin 108,
          (if hk : k.1 < 34 then ({-(Δe i ⟨k.1, hk⟩ : ZMod 3329)} : Finset (ZMod 3329))
            else Finset.univ.filter fun x : ZMod 3329 =>
              bucket8 (x + δ i ⟨k.1 - 34, by omega⟩) = bucket8 (δ i ⟨k.1 - 34, by omega⟩)).card ≤
          ∏ k : Fin 108, (if k.1 < 34 then 1 else 417) := by
        refine Finset.prod_le_prod fun k _ => ?_
        split_ifs with hk
        · simp
        · let b := bucket8 (δ i ⟨k.1 - 34, by omega⟩)
          have hshift : (Finset.univ.filter fun x : ZMod 3329 =>
                bucket8 (x + δ i ⟨k.1 - 34, by omega⟩) = b).card =
              (Finset.univ.filter fun y : ZMod 3329 => bucket8 y = b).card := by
            refine Finset.card_bij (fun x _ => x + δ i ⟨k.1 - 34, by omega⟩) ?_ ?_ ?_
            · intro x hx; simpa using hx
            · intro x₁ _ x₂ _ h; exact add_right_cancel h
            · intro y hy; exact ⟨y - δ i ⟨k.1 - 34, by omega⟩, by simpa using hy, by ring⟩
          rw [hshift]
          exact card_bucket8_le b
      refine hsplit.trans_eq ?_
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      have hcnt : (Finset.univ.filter fun k : Fin 108 => ¬k.1 < 34).card = 74 := by decide
      rw [hcnt]
    calc ∏ i : Fin 2, _ ≤ ∏ _i : Fin 2, 417 ^ 74 := Finset.prod_le_prod fun i _ => hrow i
      _ = 417 ^ 148 := by simp
  have hcard_S : Nat.card S ≤ 417 ^ 148 := by
    have h1 : Nat.card S ≤ Nat.card (F : Set (Fin 2 → Fin 108 → ZMod 3329)) :=
      Nat.card_mono (Set.toFinite _) hS_sub
    have hF : Nat.card (F : Set (Fin 2 → Fin 108 → ZMod 3329)) = F.card := by
      simp
    exact (h1.trans_eq hF).trans hF_card
  have hcard_tot : Nat.card (Fin 2 → Fin 108 → ZMod 3329) = 3329 ^ 216 := by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  rw [hcard_tot]
  calc (Nat.card S : ℝ) / ((3329 ^ 216 : ℕ) : ℝ)
      ≤ ((417 ^ 148 : ℕ) : ℝ) / ((3329 ^ 216 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_S) (by positivity)
    _ = ((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ 148 := by
        rw [Nat.cast_pow, Nat.cast_pow, div_pow, div_eq_mul_inv, div_eq_mul_inv,
          mul_left_comm, ← mul_inv, ← pow_add]
        norm_num

/-- Helper: fixed-rank (`17 ≤ r ≤ 53`) joint collision probability for `tbl3` at a single `(v, e)`. -/
private theorem prob_midRank_single_le (r : ℕ) (hr1 : 17 ≤ r) (hr2 : r ≤ 53)
    (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (hr_eq : secretIdealRank Δs = r)
    (Δe : Fin 2 → Fin 34 → ℤ) (δ : Fin 2 → Fin 74 → ZMod 3329) :
    (unif (Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))).real
      {A | projH A Δs Δe = 0 ∧ ∀ i j, bucket8 (projRoot A Δs i j + δ i j) = bucket8 (δ i j)} ≤
      ((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ (4 * r - 68) := by
  let S : Set (Fin 2 → Fin (2 * r) → ZMod 3329) :=
    {u | (∀ i (j : Fin 34), u i ⟨j.1, by omega⟩ = -(Δe i j : ZMod 3329)) ∧
         (∀ i (j : Fin (2 * r - 34)),
           bucket8 (u i ⟨34 + j.1, by omega⟩ + δ i ⟨j.1, by omega⟩) = bucket8 (δ i ⟨j.1, by omega⟩))}
  have hsub : {A | projH A Δs Δe = 0 ∧ ∀ i j, bucket8 (projRoot A Δs i j + δ i j) = bucket8 (δ i j)} ⊆
      (fun A => matBlock 0 (2 * r) (by omega) A Δs) ⁻¹' S := by
    intro A ⟨hH, hR⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · have := congrFun (congrFun hH i) j
      simpa [projH, matBlock, blockProj, add_eq_zero_iff_eq_neg] using this
    · have := hR i ⟨j.1, by omega⟩
      simpa [projRoot, matBlock, blockProj] using this
  have hl := (hasLaw_matBlock_of_le 0 (2 * r) (by omega) Δs (by omega)).measureReal_eq
    (p := (· ∈ S)) .of_discrete
  refine (MeasureTheory.measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  change (unif _).real {A | matBlock 0 (2 * r) (by omega) A Δs ∈ S} ≤ _
  rw [hl, unif_real]
  change (Nat.card S : ℝ) / (Nat.card (Fin 2 → Fin (2 * r) → ZMod 3329) : ℝ) ≤ _
  let F : Finset (Fin 2 → Fin (2 * r) → ZMod 3329) :=
    Fintype.piFinset fun i => Fintype.piFinset fun k : Fin (2 * r) =>
      if hk : k.1 < 34 then {-(Δe i ⟨k.1, hk⟩ : ZMod 3329)}
      else Finset.univ.filter fun x : ZMod 3329 =>
        bucket8 (x + δ i ⟨k.1 - 34, by omega⟩) = bucket8 (δ i ⟨k.1 - 34, by omega⟩)
  have hS_sub : (S : Set _) ⊆ (F : Set _) := by
    intro u hu
    simp only [Finset.mem_coe, F, Fintype.mem_piFinset]
    intro i k; split_ifs with hk
    · simp only [Finset.mem_singleton]; exact hu.1 i ⟨k.1, hk⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hidx : (⟨34 + (k.1 - 34), by omega⟩ : Fin (2 * r)) = k := by apply Fin.ext; dsimp; omega
      have h2 := hu.2 i ⟨k.1 - 34, by omega⟩
      rwa [hidx] at h2
  have hF_card : F.card ≤ 417 ^ (4 * r - 68) := by
    simp only [F, Fintype.card_piFinset]
    have hrow : ∀ i : Fin 2,
        ∏ k : Fin (2 * r), (if hk : k.1 < 34 then ({-(Δe i ⟨k.1, hk⟩ : ZMod 3329)} : Finset (ZMod 3329))
          else Finset.univ.filter fun x : ZMod 3329 =>
            bucket8 (x + δ i ⟨k.1 - 34, by omega⟩) = bucket8 (δ i ⟨k.1 - 34, by omega⟩)).card ≤
          417 ^ (2 * r - 34) := by
      intro i
      calc ∏ k : Fin (2 * r), (if hk : k.1 < 34 then ({-(Δe i ⟨k.1, hk⟩ : ZMod 3329)} : Finset (ZMod 3329))
            else Finset.univ.filter fun x : ZMod 3329 =>
              bucket8 (x + δ i ⟨k.1 - 34, by omega⟩) = bucket8 (δ i ⟨k.1 - 34, by omega⟩)).card
          ≤ ∏ k : Fin (2 * r), (if k.1 < 34 then 1 else 417) := by
            refine Finset.prod_le_prod fun k _ => ?_
            split_ifs with hk
            · simp
            · let b := bucket8 (δ i ⟨k.1 - 34, by omega⟩)
              have hshift : (Finset.univ.filter fun x : ZMod 3329 =>
                    bucket8 (x + δ i ⟨k.1 - 34, by omega⟩) = b).card =
                  (Finset.univ.filter fun y : ZMod 3329 => bucket8 y = b).card := by
                refine Finset.card_bij (fun x _ => x + δ i ⟨k.1 - 34, by omega⟩)
                  (fun x hx => by simpa using hx) (fun _ _ _ _ h => add_right_cancel h)
                  (fun y hy => ⟨y - δ i ⟨k.1 - 34, by omega⟩, by simpa using hy, by ring⟩)
              rw [hshift]; exact card_bucket8_le b
        _ = 417 ^ (2 * r - 34) := by
            rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
            congr 1
            have hlt : (Finset.univ.filter fun k : Fin (2 * r) => k.1 < 34).card = 34 := by
              rw [Fin.card_filter_val_lt]; omega
            have htot := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin (2 * r)))) (p := fun k : Fin (2 * r) => k.1 < 34)
            simp only [Finset.card_univ, Fintype.card_fin, hlt] at htot
            omega
    calc ∏ i : Fin 2, _ ≤ ∏ _i : Fin 2, 417 ^ (2 * r - 34) :=
          Finset.prod_le_prod fun i _ => hrow i
      _ = 417 ^ (4 * r - 68) := by simp [← pow_mul]; omega
  have hcard_S : Nat.card S ≤ 417 ^ (4 * r - 68) := by
    have h1 : Nat.card S ≤ Nat.card (F : Set (Fin 2 → Fin (2 * r) → ZMod 3329)) :=
      Nat.card_mono (Set.toFinite _) hS_sub
    have hF : Nat.card (F : Set (Fin 2 → Fin (2 * r) → ZMod 3329)) = F.card := by
      simp
    exact (h1.trans_eq hF).trans hF_card
  have hcard_tot : Nat.card (Fin 2 → Fin (2 * r) → ZMod 3329) = 3329 ^ (4 * r) := by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, ← pow_mul]; congr 1; ring
  rw [hcard_tot]
  calc (Nat.card S : ℝ) / ((3329 ^ (4 * r) : ℕ) : ℝ)
      ≤ ((417 ^ (4 * r - 68) : ℕ) : ℝ) / ((3329 ^ (4 * r) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_S) (by positivity)
    _ = ((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ (4 * r - 68) := by
        rw [Nat.cast_pow, Nat.cast_pow, div_pow, div_eq_mul_inv, div_eq_mul_inv,
          mul_left_comm, ← mul_inv, ← pow_add, Nat.add_sub_cancel' (by omega : 68 ≤ 4 * r)]
        norm_cast

/-- Helper: fixed-rank (`17 ≤ r ≤ 53`) mid-rank `tbl3` union bound (parameterized by `B` to keep `intBox2` symbolic). -/
private theorem prob_midRank_fixed_r_le_aux (δ : Fin 2 → Fin 74 → ZMod 3329)
    (r B : ℕ) (hB4 : B = 4) (hr1 : 17 ≤ r) (hr2 : r ≤ 53) :
    (unif (Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))).real
      {A | ∃ (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin 34 → ℤ),
        (∀ i j, |(Δs i).coefficients j| ≤ B) ∧ (∀ i j, |Δe i j| ≤ B) ∧
        secretIdealRank Δs = r ∧
        projH A Δs Δe = 0 ∧
        ∀ i j, bucket8 (projRoot A Δs i j + δ i j) = bucket8 (δ i j)} ≤
      (1 : ℝ) / 1000000 := by
  let S_of (𝔞 : Ideal (Negacyclic ℤ (2 ^ 8))) :=
    (intBox2 (2 ^ 8) B).filter fun v => idealOf 3329 (polyOfBox v) = 𝔞
  let ev (v : Fin 2 → Fin (2 ^ 8) → ℤ) (e : Fin 2 → Fin 34 → ℤ) :
      Set (Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329)) :=
    {A | projH A (polyOfBox v) e = 0 ∧
         ∀ i j, bucket8 (projRoot A (polyOfBox v) i j + δ i j) = bucket8 (δ i j)}
  have hE_card : (intBox2 34 B).card = 9 ^ 68 := by
    have hIcc : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 9 := by rw [Int.card_Icc]; omega
    have hrow : (Fintype.piFinset fun _ : Fin 34 => Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 9 ^ 34 := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hIcc]
    have hsq : (intBox2 34 B).card =
        (Fintype.piFinset fun _ : Fin 34 => Finset.Icc (-(B : ℤ)) (B : ℤ)).card ^ 2 := by
      simp [intBox2, Fintype.card_piFinset]
    rw [hsq, hrow, ← pow_mul]
  have hcover :
      {A | ∃ (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin 34 → ℤ),
        (∀ i j, |(Δs i).coefficients j| ≤ B) ∧ (∀ i j, |Δe i j| ≤ B) ∧
        secretIdealRank Δs = r ∧
        projH A Δs Δe = 0 ∧
        ∀ i j, bucket8 (projRoot A Δs i j + δ i j) = bucket8 (δ i j)} ⊆
      ⋃ 𝔞 ∈ idealsOfRank r, ⋃ v ∈ S_of 𝔞, ⋃ e ∈ intBox2 34 B, ev v e := by
    intro A ⟨Δs, Δe, hBs, hBe, hr_eq, hH, hR⟩
    let 𝔞 := idealOf 3329 Δs
    let v : Fin 2 → Fin (2 ^ 8) → ℤ := fun i => (Δs i).coefficients
    have hv_poly : polyOfBox v = Δs := by
      funext i; exact Negacyclic.ofCoefficients_coefficients (Δs i)
    have hv_mem : v ∈ S_of 𝔞 := Finset.mem_filter.2 ⟨mem_intBox2.2 hBs, by rw [hv_poly]⟩
    have he_mem : Δe ∈ intBox2 34 B := mem_intBox2.2 hBe
    have hA_mem : A ∈ ev v Δe := by change _ ∧ _; rw [hv_poly]; exact ⟨hH, hR⟩
    exact Set.mem_biUnion
      (Finset.mem_filter.2 ⟨idealOf_mem_idealDivisors (by decide) Δs, hr_eq ▸ (secretIdealRank_spec Δs).2⟩)
      (Set.mem_biUnion hv_mem (Set.mem_biUnion he_mem hA_mem))
  have hper_a : ∀ 𝔞 ∈ idealsOfRank r,
      (unif _).real (⋃ v ∈ S_of 𝔞, ⋃ e ∈ intBox2 34 B, ev v e) ≤
        (9 : ℝ) ^ (4 * r) * (9 : ℝ) ^ 68 * (((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ (4 * r - 68)) := by
    intro 𝔞 h𝔞
    have hI_card : Nat.card (𝔞.map (Negacyclic.reduceCoefficients 3329)) = 3329 ^ (2 * r) :=
      (Finset.mem_filter.1 h𝔞).2
    have hv_card : (S_of 𝔞).card ≤ 9 ^ (4 * r) := by
      have h1 := card_intBox2_ideal_le B r (by omega) h𝔞
      rwa [show 2 * B + 1 = 9 by omega] at h1
    have hper_v : ∀ v ∈ S_of 𝔞,
        (unif _).real (⋃ e ∈ intBox2 34 B, ev v e) ≤
          ((intBox2 34 B).card : ℝ) * (((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ (4 * r - 68)) := by
      intro v hv
      refine measureReal_biUnion_finset_const_le (intBox2 34 B) (ev v) _ fun e _ => ?_
      have hv_eq : idealOf 3329 (polyOfBox v) = 𝔞 := (Finset.mem_filter.1 hv).2
      have hr_eq : secretIdealRank (polyOfBox v) = r := by
        have hs := (secretIdealRank_spec (polyOfBox v)).2
        rw [hv_eq, hI_card] at hs
        have h2 := Nat.pow_right_injective (by decide : 2 ≤ 3329) hs; omega
      exact prob_midRank_single_le r hr1 hr2 (polyOfBox v) hr_eq e δ
    have hE_cast : ((intBox2 34 B).card : ℝ) = (9 : ℝ) ^ 68 := by rw [hE_card]; norm_cast
    calc (unif _).real (⋃ v ∈ S_of 𝔞, ⋃ e ∈ intBox2 34 B, ev v e)
        ≤ ((S_of 𝔞).card : ℝ) * (((intBox2 34 B).card : ℝ) *
            (((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ (4 * r - 68))) :=
          measureReal_biUnion_finset_const_le (S_of 𝔞) (fun v => ⋃ e ∈ intBox2 34 B, ev v e) _ hper_v
      _ = ((S_of 𝔞).card : ℝ) * (9 : ℝ) ^ 68 *
            (((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ (4 * r - 68)) := by rw [hE_cast, mul_assoc]
      _ ≤ (9 : ℝ) ^ (4 * r) * (9 : ℝ) ^ 68 *
            (((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ (4 * r - 68)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hv_card) (by positivity)) (by positivity)
  calc (unif _).real _
      ≤ (unif _).real (⋃ 𝔞 ∈ idealsOfRank r, ⋃ v ∈ S_of 𝔞, ⋃ e ∈ intBox2 34 B, ev v e) :=
        MeasureTheory.measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ((idealsOfRank r).card : ℝ) *
          ((9 : ℝ) ^ (4 * r) * (9 : ℝ) ^ 68 * (((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ (4 * r - 68))) :=
        measureReal_biUnion_finset_const_le (idealsOfRank r) _ _ hper_a
    _ ≤ (2 : ℝ) ^ 128 *
          ((9 : ℝ) ^ (4 * r) * (9 : ℝ) ^ 68 * (((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ (4 * r - 68))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hch : Nat.choose 128 r ≤ 2 ^ 128 := by
          have := Nat.sum_range_choose 128
          calc Nat.choose 128 r ≤ ∑ k ∈ Finset.range 129, Nat.choose 128 k :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
            _ = 2 ^ 128 := this
        exact_mod_cast (card_idealDivisors_with_rank_le r).trans hch
    _ = (2 : ℝ) ^ 128 * (9 : ℝ) ^ 136 / (3329 : ℝ) ^ 68 * ((9 * 417 : ℝ) / 3329) ^ (4 * r - 68) := by
        have hpow9 : (9 : ℝ) ^ (4 * r) = (9 : ℝ) ^ 68 * (9 : ℝ) ^ (4 * r - 68) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega : 68 ≤ 4 * r)]
        have h9136 : (9 : ℝ) ^ 68 * (9 : ℝ) ^ 68 = (9 : ℝ) ^ 136 := by rw [← pow_add]
        have hmul : (9 : ℝ) ^ (4 * r - 68) * ((417 : ℝ) / 3329) ^ (4 * r - 68) =
            ((9 * 417 : ℝ) / 3329) ^ (4 * r - 68) := by
          rw [← mul_pow, mul_div_assoc]
        rw [hpow9]
        calc (2 : ℝ) ^ 128 * ((9 : ℝ) ^ 68 * (9 : ℝ) ^ (4 * r - 68) * (9 : ℝ) ^ 68 *
                (((3329 : ℝ) ^ 68)⁻¹ * ((417 : ℝ) / 3329) ^ (4 * r - 68)))
            = (2 : ℝ) ^ 128 * ((9 : ℝ) ^ 68 * (9 : ℝ) ^ 68) * ((3329 : ℝ) ^ 68)⁻¹ *
                ((9 : ℝ) ^ (4 * r - 68) * ((417 : ℝ) / 3329) ^ (4 * r - 68)) := by ring
          _ = (2 : ℝ) ^ 128 * (9 : ℝ) ^ 136 / (3329 : ℝ) ^ 68 * ((9 * 417 : ℝ) / 3329) ^ (4 * r - 68) := by
              rw [h9136, hmul, ← div_eq_mul_inv]
    _ ≤ (2 : ℝ) ^ 128 * (9 : ℝ) ^ 136 / (3329 : ℝ) ^ 68 * ((9 * 417 : ℝ) / 3329) ^ 144 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ (9 * 417 : ℝ) / 3329) (by omega : 4 * r - 68 ≤ 144)
    _ ≤ (1 : ℝ) / 1000000 := by
        have h9 : (9 : ℝ) ^ 136 ≤ (2 : ℝ) ^ 442 := by
          have h1 : (9 : ℝ) ^ 4 ≤ (2 : ℝ) ^ 13 := by norm_num
          calc (9 : ℝ) ^ 136 = ((9 : ℝ) ^ 4) ^ 34 := by ring
            _ ≤ ((2 : ℝ) ^ 13) ^ 34 := pow_le_pow_left₀ (by positivity) h1 34
            _ = (2 : ℝ) ^ 442 := by ring
        have hfrac : ((9 * 417 : ℝ) / 3329) ^ 144 ≤ (2 : ℝ) ^ 72 := by
          have h1 : ((9 * 417 : ℝ) / 3329) ^ 2 ≤ 2 := by norm_num
          calc ((9 * 417 : ℝ) / 3329) ^ 144 = (((9 * 417 : ℝ) / 3329) ^ 2) ^ 72 := by ring
            _ ≤ (2 : ℝ) ^ 72 := pow_le_pow_left₀ (by positivity) h1 72
        have h3329 : (2 : ℝ) ^ 782 ≤ (3329 : ℝ) ^ 68 := by
          have h1 : (2 : ℝ) ^ 23 ≤ (3329 : ℝ) ^ 2 := by norm_num
          calc (2 : ℝ) ^ 782 = ((2 : ℝ) ^ 23) ^ 34 := by ring
            _ ≤ ((3329 : ℝ) ^ 2) ^ 34 := pow_le_pow_left₀ (by positivity) h1 34
            _ = (3329 : ℝ) ^ 68 := by ring
        have hnum : (2 : ℝ) ^ 128 * (9 : ℝ) ^ 136 * ((9 * 417 : ℝ) / 3329) ^ 144 ≤ (2 : ℝ) ^ 642 := by
          calc (2 : ℝ) ^ 128 * (9 : ℝ) ^ 136 * ((9 * 417 : ℝ) / 3329) ^ 144
              ≤ (2 : ℝ) ^ 128 * (2 : ℝ) ^ 442 * (2 : ℝ) ^ 72 := by gcongr
            _ = (2 : ℝ) ^ 642 := by ring
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        calc (2 : ℝ) ^ 128 * (9 : ℝ) ^ 136 * ((9 * 417 : ℝ) / 3329) ^ 144
            ≤ (2 : ℝ) ^ 642 := hnum
          _ = (1 / (2 : ℝ) ^ 140) * (2 : ℝ) ^ 782 := by
              rw [one_div, inv_mul_eq_div, eq_div_iff (by positivity)]; ring
          _ ≤ (1 / 1000000 : ℝ) * (3329 : ℝ) ^ 68 := by
              refine mul_le_mul ?_ h3329 (by positivity) (by positivity)
              rw [one_div_le_one_div (by positivity) (by positivity)]
              have h20 : (1000000 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
              exact h20.trans (pow_le_pow_right₀ (by norm_num) (by omega : 20 ≤ 140))

/-- Mid-rank (`17 ≤ r ≤ 53`) joint collision bound for `tbl3`: over uniform `A` and fixed `δ`,
the probability that there EXISTS any `Δs ∈ [-4, 4]^{512}` with `17 ≤ r(Δs) ≤ 53` and
`Δe ∈ [-4, 4]^{68}` with `projH A Δs Δe = 0` AND `bucket8 (projRoot A Δs + δ) = bucket8 δ`
is at most `1 / 10000`! -/
theorem prob_exists_midRank_tbl3_collision_le (δ : Fin 2 → Fin 74 → ZMod 3329) :
    (unif (Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ 8) 3329))).real
      {A | ∃ (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin 34 → ℤ),
        (∀ i j, |(Δs i).coefficients j| ≤ 4) ∧ (∀ i j, |Δe i j| ≤ 4) ∧
        17 ≤ secretIdealRank Δs ∧ secretIdealRank Δs ≤ 53 ∧
        projH A Δs Δe = 0 ∧
        ∀ i j, bucket8 (projRoot A Δs i j + δ i j) = bucket8 (δ i j)} ≤
      (1 : ℝ) / 10000 := by
  have hcover :
      {A | ∃ (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin 34 → ℤ),
        (∀ i j, |(Δs i).coefficients j| ≤ 4) ∧ (∀ i j, |Δe i j| ≤ 4) ∧
        17 ≤ secretIdealRank Δs ∧ secretIdealRank Δs ≤ 53 ∧
        projH A Δs Δe = 0 ∧
        ∀ i j, bucket8 (projRoot A Δs i j + δ i j) = bucket8 (δ i j)} ⊆
      ⋃ r ∈ Finset.Icc 17 53,
        {A | ∃ (Δs : Fin 2 → Negacyclic ℤ (2 ^ 8)) (Δe : Fin 2 → Fin 34 → ℤ),
          (∀ i j, |(Δs i).coefficients j| ≤ 4) ∧ (∀ i j, |Δe i j| ≤ 4) ∧
          secretIdealRank Δs = r ∧
          projH A Δs Δe = 0 ∧
          ∀ i j, bucket8 (projRoot A Δs i j + δ i j) = bucket8 (δ i j)} := by
    intro A ⟨Δs, Δe, hBs, hBe, hr1, hr2, hH, hR⟩
    exact Set.mem_biUnion (Finset.mem_Icc.2 ⟨hr1, hr2⟩) ⟨Δs, Δe, hBs, hBe, rfl, hH, hR⟩
  calc (unif _).real _
      ≤ (unif _).real (⋃ r ∈ Finset.Icc 17 53, _) := MeasureTheory.measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ∑ r ∈ Finset.Icc 17 53, (unif _).real _ := MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _r ∈ Finset.Icc 17 53, ((1 : ℝ) / 1000000) := Finset.sum_le_sum fun r hr =>
        prob_midRank_fixed_r_le_aux δ r 4 rfl (Finset.mem_Icc.1 hr).1 (Finset.mem_Icc.1 hr).2
    _ = ((Finset.Icc 17 53).card : ℝ) * ((1 : ℝ) / 1000000) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 : ℝ) / 10000 := by
        have hRc : (Finset.Icc 17 53).card = 37 := by decide
        rw [hRc]; norm_num

end QL.MLKEMn256.QuantumBacktrack
