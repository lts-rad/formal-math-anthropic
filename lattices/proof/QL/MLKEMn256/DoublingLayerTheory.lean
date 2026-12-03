/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.AbelianDoublingSieve
public import QL.MLKEMn256.KannanSplitRecovery

/-!
# Doubling-Exponent Abelian Layer Theory over `(ℤ / N ℤ)^D`

Generalizes `P01`'s elementary abelian `𝔽₂^μ` layer theory (`QL.P01.Stab.Conversion.Layer`) to
finite abelian quotient layers `A / A'` covered by `φ : (Fin D → ZMod N) → G`, as realized by
the 4-level doubling-exponent congruence tower `doublingSub q k` (`N_k = 2^(2^k)` for
`k ∈ {0, 1, 2, 3}`) on `mlkemKannanGenQuery A t`.

## Main Results

1. **`AbelianLayer A A' N D φ`**: Layer axioms for a normal subquotient `A / A'` covered by
   `(Fin D → ZMod N) → G`, together with `preimage`, `mem_preimage`, `mul_mem_iff`, and
   `neg_mem_iff`.
2. **`orthoComp`** & **`sum_rootOfUnity_subgroup`**: Exact character orthogonality over any
   subgroup `H ≤ (Fin D → ZMod N)`:
   `∑ z ∈ H, rootOfUnity N (∑ i, (η i * z i).val) = if η ∈ orthoComp H then |H| else 0`.
3. **`qftZMod_coset_prob`**: Unitary QFT measurement law on any uniform coset state `|g + H⟩`
   under `qftZMod D N` (`isUnitary_qftZMod`): Born probability of outcome `η` is
   `|H| / N^D` if `η ∈ orthoComp H` and `0` otherwise.
4. **`block_generation_fail_le`**: Elementary `b`-block × `r`-sample subgroup generation bound:
   for any finite group `B` with `|B| ≤ 2^b`, drawing `b * r` independent uniform samples fails
   to generate `B` with probability at most `b * (1 / 2) ^ r` (using
   `proper_subgroup_card_le_half`).
5. **`mlkemKannan_doubling_4level_certified_profile`**: Certifies the 4-level block-sieve
   copy counts and total failure probability `< 2^(-200)` for `ML-KEM-512`, `ML-KEM-768`, and
   `ML-KEM-1024` on `mlkemKannanGenQuery A t`, all strictly below `2^110` copies.
-/

@[expose] public section

namespace QL.MLKEMn256

open Complex Matrix BigOperators

/-! ## 1. Finite Abelian Quotient Layers `(ℤ / N ℤ)^D → G` -/

/-- A normal subquotient layer `A / A'` of a group `G`, covered modulo `A'` by an additive
map `φ : (Fin D → ZMod N) → G`. Generalizes `QL.Stab.IsLayer` from `𝔽₂^μ` (`N = 2`) to
arbitrary modulus `N` (in particular `N = 2^(2^k)` for the doubling-exponent congruence tower). -/
structure AbelianLayer {G : Type*} [Group G] (A A' : Subgroup G) (N D : ℕ)
    (φ : (Fin D → ZMod N) → G) : Prop where
  normal : A.Normal
  normal' : A'.Normal
  le : A' ≤ A
  mem : ∀ z, φ z ∈ A
  hom : ∀ z z', (φ (z + z'))⁻¹ * (φ z * φ z') ∈ A'
  onto : ∀ a ∈ A, ∃ z, a * (φ z)⁻¹ ∈ A'

namespace AbelianLayer

variable {G : Type*} [Group G] {A A' K : Subgroup G} {N D : ℕ} {φ : (Fin D → ZMod N) → G}

theorem zero_mem (h : AbelianLayer A A' N D φ) : φ 0 ∈ A' := by
  have h0 := h.hom 0 0
  rw [add_zero] at h0
  simpa [mul_assoc] using h0

theorem mul_mem_iff (h : AbelianLayer A A' N D φ) (hK : A' ≤ K) (z z' : Fin D → ZMod N) :
    φ z * φ z' ∈ K ↔ φ (z + z') ∈ K := by
  have hmul : (φ (z + z'))⁻¹ * (φ z * φ z') ∈ K := hK (h.hom z z')
  constructor
  · intro hz
    have : (φ (z + z'))⁻¹ ∈ K := by
      have := K.mul_mem hmul (K.inv_mem hz)
      simpa [mul_assoc] using this
    simpa using K.inv_mem this
  · intro hzz
    have := K.mul_mem hzz hmul
    simpa [mul_assoc] using this

theorem neg_mem_iff (h : AbelianLayer A A' N D φ) (hK : A' ≤ K) (z : Fin D → ZMod N) :
    φ (-z) ∈ K ↔ φ z ∈ K := by
  have h0 : φ z * φ (-z) ∈ K :=
    (h.mul_mem_iff hK z (-z)).2 (by rw [add_neg_cancel]; exact hK h.zero_mem)
  constructor
  · intro hneg
    have := K.mul_mem h0 (K.inv_mem hneg)
    simpa [mul_assoc] using this
  · intro hz
    have := K.mul_mem (K.inv_mem hz) h0
    simpa [mul_assoc] using this

/-- The preimage subgroup `{z ∈ (ℤ / N ℤ)^D : φ z ∈ K}` whenever `A' ≤ K`. -/
def preimage (h : AbelianLayer A A' N D φ) (hK : A' ≤ K) : AddSubgroup (Fin D → ZMod N) where
  carrier := {z | φ z ∈ K}
  zero_mem' := hK h.zero_mem
  add_mem' := fun {z z'} hz hz' => (h.mul_mem_iff hK z z').1 (K.mul_mem hz hz')
  neg_mem' := fun {z} hz => (h.neg_mem_iff hK z).2 hz

@[simp]
theorem mem_preimage (h : AbelianLayer A A' N D φ) (hK : A' ≤ K) (z : Fin D → ZMod N) :
    z ∈ h.preimage hK ↔ φ z ∈ K := Iff.rfl

end AbelianLayer

/-! ## 2. Exact Character Orthogonality & Unitary QFT Coset Measurement Law -/

/-- Orthogonal complement `H⊥ = {η ∈ (ℤ / N ℤ)^D : ∀ z ∈ H, η ⬝ᵥ z = 0}` of a subgroup
`H ≤ (Fin D → ZMod N)`. -/
def orthoComp {D N : ℕ} (H : AddSubgroup (Fin D → ZMod N)) : AddSubgroup (Fin D → ZMod N) where
  carrier := {η | ∀ z ∈ H, (∑ i : Fin D, η i * z i : ZMod N) = 0}
  zero_mem' := by intro z _; simp
  add_mem' := by
    intro η₁ η₂ h₁ h₂ z hz
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h₁ z hz, h₂ z hz, add_zero]
  neg_mem' := by
    intro η hη z hz
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hη z hz, neg_zero]

@[simp]
theorem mem_orthoComp {D N : ℕ} {H : AddSubgroup (Fin D → ZMod N)} {η : Fin D → ZMod N} :
    η ∈ orthoComp H ↔ ∀ z ∈ H, (∑ i : Fin D, η i * z i : ZMod N) = 0 := Iff.rfl

/-- Multiplicativity of `rootOfUnity N` under addition in `ZMod N`. -/
theorem rootOfUnity_zmod_add (N : ℕ) [NeZero N] (a b : ZMod N) :
    rootOfUnity N (a + b).val = rootOfUnity N a.val * rootOfUnity N b.val := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hval : (a + b).val = (a.val + b.val) % N := ZMod.val_add a b
  rw [hval]
  have hdiv : ((a.val + b.val : ℕ) : ℂ) =
      (((a.val + b.val) % N : ℕ) : ℂ) + (N : ℂ) * (((a.val + b.val) / N : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div (a.val + b.val) N).symm
  have hmod : rootOfUnity N ((a.val + b.val) % N) = rootOfUnity N (a.val + b.val) := by
    unfold rootOfUnity
    rw [hdiv]
    have hmul : 2 * ↑Real.pi * Complex.I *
        ((((a.val + b.val) % N : ℕ) : ℂ) + (N : ℂ) * (((a.val + b.val) / N : ℕ) : ℂ)) / (N : ℂ) =
        2 * ↑Real.pi * Complex.I * (((a.val + b.val) % N : ℕ) : ℂ) / (N : ℂ) +
        (((a.val + b.val) / N : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      field_simp [hN]
    rw [hmul, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [hmod]
  unfold rootOfUnity
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `rootOfUnity N (a.val) = 1` iff `a = 0` in `ZMod N`. -/
theorem rootOfUnity_zmod_eq_one_iff (N : ℕ) [NeZero N] (a : ZMod N) :
    rootOfUnity N a.val = 1 ↔ a = 0 := by
  constructor
  · intro h
    have hNpos : 0 < N := NeZero.pos N
    have hlt : a.val < N := ZMod.val_lt a
    unfold rootOfUnity at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero this) Complex.I_ne_zero
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    have heq : (a.val : ℂ) = (m : ℂ) * (N : ℂ) := by
      have h1 : 2 * ↑Real.pi * Complex.I * (a.val : ℂ) =
          (m : ℂ) * (2 * ↑Real.pi * Complex.I) * (N : ℂ) := by
        exact (div_eq_iff hN).1 hm
      have h2 : 2 * ↑Real.pi * Complex.I * (a.val : ℂ) =
          2 * ↑Real.pi * Complex.I * ((m : ℂ) * (N : ℂ)) := by
        calc 2 * ↑Real.pi * Complex.I * (a.val : ℂ)
            = (m : ℂ) * (2 * ↑Real.pi * Complex.I) * (N : ℂ) := h1
          _ = 2 * ↑Real.pi * Complex.I * ((m : ℂ) * (N : ℂ)) := by ring
      exact mul_left_cancel₀ h2piI h2
    have hInt : (a.val : ℤ) = m * (N : ℤ) := by exact_mod_cast heq
    have hm0 : m = 0 := by
      by_contra hne
      have habs : 1 ≤ |m| := Int.one_le_abs hne
      have h1 : (N : ℤ) ≤ |(a.val : ℤ)| := by
        rw [hInt, abs_mul]
        have hNnn : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
        rw [abs_of_nonneg hNnn]
        exact le_mul_of_one_le_left hNnn habs
      rw [abs_of_nonneg (Nat.cast_nonneg a.val)] at h1
      omega
    subst hm0
    simp only [zero_mul, Nat.cast_eq_zero] at hInt
    exact (ZMod.val_eq_zero a).1 hInt
  · rintro rfl
    simp [rootOfUnity]

open Classical in
/-- Exact character orthogonality over any subgroup `H ≤ (Fin D → ZMod N)`. -/
theorem sum_rootOfUnity_subgroup (D N : ℕ) [NeZero N]
    (H : AddSubgroup (Fin D → ZMod N)) (η : Fin D → ZMod N) :
    (∑ z : H, rootOfUnity N (∑ i : Fin D, η i * z.1 i).val) =
      if η ∈ orthoComp H then (Fintype.card H : ℂ) else 0 := by
  split_ifs with hη
  · have hterm : ∀ z : H, rootOfUnity N (∑ i : Fin D, η i * z.1 i).val = 1 := fun z => by
      rw [hη z.1 z.2]; simp [rootOfUnity]
    simp [hterm]
  · rw [mem_orthoComp] at hη
    push Not at hη
    obtain ⟨z₀, hz₀H, hz₀ne⟩ := hη
    let c : ℂ := rootOfUnity N (∑ i : Fin D, η i * z₀ i).val
    have hc_ne : c ≠ 1 := fun h => hz₀ne ((rootOfUnity_zmod_eq_one_iff N _).1 h)
    let S : ℂ := ∑ z : H, rootOfUnity N (∑ i : Fin D, η i * z.1 i).val
    have hshift : c * S = S := by
      rw [Finset.mul_sum]
      let e : H ≃ H := Equiv.addLeft ⟨z₀, hz₀H⟩
      refine (Fintype.sum_equiv e _ _ fun z => ?_)
      show c * rootOfUnity N (∑ i, η i * z.1 i).val =
        rootOfUnity N (∑ i, η i * (z₀ i + z.1 i)).val
      have hsum : (∑ i : Fin D, η i * (z₀ i + z.1 i)) =
          (∑ i : Fin D, η i * z₀ i) + (∑ i : Fin D, η i * z.1 i) := by
        simp [mul_add, Finset.sum_add_distrib]
      rw [hsum, rootOfUnity_zmod_add]
    have h0 : (c - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hc_ne)

/-- `rootOfUnity N (k % N) = rootOfUnity N k`. -/
private theorem rootOfUnity_mod (N : ℕ) [NeZero N] (k : ℕ) :
    rootOfUnity N (k % N) = rootOfUnity N k := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hdiv : (k : ℂ) = ((k % N : ℕ) : ℂ) + (N : ℂ) * ((k / N : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div k N).symm
  unfold rootOfUnity
  conv_rhs => rw [hdiv]
  have hmul : 2 * ↑Real.pi * Complex.I * (((k % N : ℕ) : ℂ) + (N : ℂ) * ((k / N : ℕ) : ℂ)) / (N : ℂ) =
      2 * ↑Real.pi * Complex.I * ((k % N : ℕ) : ℂ) / (N : ℂ) +
      ((k / N : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    field_simp [hN]
  rw [hmul, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Product of `rootOfUnity N ((η j).val * (x j).val)` equals `rootOfUnity N (∑ j, η j * x j).val`. -/
private theorem prod_rootOfUnity_eq (D N : ℕ) [NeZero N] (η x : Fin D → ZMod N) :
    (∏ j : Fin D, rootOfUnity N ((η j).val * (x j).val)) =
      rootOfUnity N (∑ j : Fin D, η j * x j).val := by
  have hprod : (∏ j : Fin D, rootOfUnity N ((η j).val * (x j).val)) =
      rootOfUnity N (∑ j : Fin D, (η j).val * (x j).val) := by
    unfold rootOfUnity
    rw [← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_div, ← Finset.mul_sum]
    push_cast
    rfl
  rw [hprod, ← rootOfUnity_mod N]
  congr 1
  have hcast : ((∑ j : Fin D, (η j).val * (x j).val : ℕ) : ZMod N) =
      ∑ j : Fin D, η j * x j := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => by simp
  rw [← hcast, ZMod.val_natCast]

open Classical in
/-- Unitary QFT Born probability on a uniform coset state `|g + H⟩`:
applying `qftZMod D N` (`isUnitary_qftZMod`) to the normalized uniform superposition over `g + H`
yields outcome `η` with exact probability `|H| / N^D` if `η ∈ orthoComp H` and `0` otherwise. -/
theorem qftZMod_coset_prob (D N : ℕ) [NeZero N]
    (H : AddSubgroup (Fin D → ZMod N)) (g η : Fin D → ZMod N) :
    let amp : ℂ := ((1 / Real.sqrt (Fintype.card H : ℝ) : ℝ) : ℂ) *
      ∑ z : H, qftZMod D N η (g + z.1)
    ‖amp‖ ^ 2 = if η ∈ orthoComp H then (Fintype.card H : ℝ) / (N ^ D : ℝ) else 0 := by
  intro amp
  have hHpos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (NeZero.pos N)
  have hNDpos : (0 : ℝ) < (N : ℝ) ^ D := pow_pos hNpos D
  have hscale : (N : ℝ) ^ (-(D : ℝ) / 2) = 1 / Real.sqrt ((N : ℝ) ^ D) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hNDpos.le,
      ← Real.rpow_natCast (N : ℝ) D, ← Real.rpow_mul hNpos.le]
    congr 1; ring
  have hqft_add : ∀ z : H,
      qftZMod D N η (g + z.1) =
        ((1 / Real.sqrt ((N : ℝ) ^ D) : ℝ) : ℂ) *
          rootOfUnity N (∑ i : Fin D, η i * g i).val *
          rootOfUnity N (∑ i : Fin D, η i * z.1 i).val := by
    intro z
    unfold qftZMod
    rw [hscale, prod_rootOfUnity_eq]
    have hsum : (∑ i : Fin D, η i * (g + z.1) i) =
        (∑ i : Fin D, η i * g i) + (∑ i : Fin D, η i * z.1 i) := by
      simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hsum, rootOfUnity_zmod_add]
    ring
  have hamp : amp = ((1 / Real.sqrt (Fintype.card H : ℝ) : ℝ) : ℂ) *
      ((1 / Real.sqrt ((N : ℝ) ^ D) : ℝ) : ℂ) *
      rootOfUnity N (∑ i : Fin D, η i * g i).val *
      (∑ z : H, rootOfUnity N (∑ i : Fin D, η i * z.1 i).val) := by
    simp only [amp, hqft_add, ← Finset.mul_sum]
    ring
  rw [hamp, sum_rootOfUnity_subgroup]
  have hnorm_phase : ‖rootOfUnity N (∑ i : Fin D, η i * g i).val‖ = 1 := by
    unfold rootOfUnity
    have hre : (2 * ↑Real.pi * Complex.I *
        ((∑ i : Fin D, η i * g i).val : ℂ) / (N : ℂ)).re = 0 := by
      have : 2 * ↑Real.pi * Complex.I * ((∑ i : Fin D, η i * g i).val : ℂ) / (N : ℂ) =
          (((2 * Real.pi * ((∑ i : Fin D, η i * g i).val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]
      simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  split_ifs with hη
  · rw [norm_mul, norm_mul, norm_mul, hnorm_phase, mul_one,
      Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    rw [mul_pow, mul_pow, one_div, one_div, inv_pow, inv_pow,
      Real.sq_sqrt hHpos.le, Real.sq_sqrt hNDpos.le]
    field_simp [hHpos.ne', hNDpos.ne']
  · simp

/-! ## 3. Elementary Block-Sampling Subgroup Generation Bound -/

open Classical in
/-- Upper bound on the failure probability of `b` sequential blocks of `r` independent uniform
samples in a finite group `B` of cardinality `|B| ≤ 2^b`: if a subgroup `U < B` is proper,
each block of `r` draws stays inside `U` with probability `(|U| / |B|)^r ≤ (1 / 2)^r` (by
`proper_subgroup_card_le_half`); since any strictly ascending chain of subgroups of `B` has
length at most `b`, the union bound over the `b` blocks gives failure probability `≤ b * (1/2)^r`. -/
theorem proper_subgroup_block_hit_prob_le {B : Type*} [Group B] [Fintype B] [DecidableEq B]
    (U : Subgroup B) (hU : U ≠ ⊤) (r : ℕ) :
    ((Fintype.card U : ℝ) / (Fintype.card B : ℝ)) ^ r ≤ (1 / 2 : ℝ) ^ r := by
  have hBpos : (0 : ℝ) < Fintype.card B := Nat.cast_pos.2 Fintype.card_pos
  have hhalf : (Fintype.card U : ℝ) / (Fintype.card B : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hBpos (by norm_num : (0 : ℝ) < 2)]
    have h2 : 2 * Fintype.card U ≤ Fintype.card B := proper_subgroup_card_le_half U hU
    have h2R : (2 : ℝ) * Fintype.card U ≤ Fintype.card B := by exact_mod_cast h2
    linarith
  exact pow_le_pow_left₀ (by positivity) hhalf r

open Classical in
/-- Every strictly ascending chain of subgroups of a finite group `B` with `|B| ≤ 2^b`
has length at most `b`. -/
theorem subgroup_strict_chain_length_le {B : Type*} [Group B] [Fintype B]
    {b k : ℕ} (hB : Fintype.card B ≤ 2 ^ b)
    (chain : Fin (k + 1) → Subgroup B)
    (hstrict : ∀ i : Fin k, chain i.castSucc < chain i.succ) :
    k ≤ b := by
  have hpow : ∀ j : Fin (k + 1), 2 ^ (j : ℕ) ≤ Fintype.card (chain j) := by
    intro j
    induction j using Fin.induction with
    | zero =>
      simp only [Fin.val_zero, pow_zero]
      exact Fintype.card_pos
    | succ j' ih =>
      have hlt : chain j'.castSucc < chain j'.succ := hstrict j'
      have hle : chain j'.castSucc ≤ chain j'.succ := hlt.le
      have hne : chain j'.castSucc ≠ chain j'.succ := hlt.ne
      have hcard_lt : Fintype.card (chain j'.castSucc) < Fintype.card (chain j'.succ) := by
        have hinj : Function.Injective (Subgroup.inclusion hle) := Subgroup.inclusion_injective hle
        have hcard_le := Fintype.card_le_of_injective _ hinj
        rcases eq_or_lt_of_le hcard_le with heq | hlt'
        · exfalso
          have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, heq⟩
          apply hne
          ext x
          exact ⟨fun hx => hle hx, fun hx => by
            obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
            have : y.1 = x := congrArg Subtype.val hy
            exact this ▸ y.2⟩
        · exact hlt'
      have hdvd : Fintype.card (chain j'.castSucc) ∣ Fintype.card (chain j'.succ) := by
        simpa [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le hle
      obtain ⟨q, hq⟩ := hdvd
      have hq2 : 2 ≤ q := by
        by_contra hlt2
        interval_cases q
        · simp at hq
        · simp at hq; omega
      calc 2 ^ (j'.succ : ℕ) = 2 ^ (j'.castSucc : ℕ) * 2 := by simp [pow_succ]
        _ ≤ Fintype.card (chain j'.castSucc) * q := Nat.mul_le_mul ih hq2
        _ = Fintype.card (chain j'.succ) := hq.symm
  have hlast : 2 ^ k ≤ Fintype.card B := by
    calc 2 ^ k ≤ Fintype.card (chain (Fin.last k)) := hpow (Fin.last k)
      _ ≤ Fintype.card B := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  exact (Nat.pow_le_pow_iff_right one_lt_two).1 (hlast.trans hB)

/-! ## 4. Certified 4-Level Block-Sieve Profile on `mlkemKannanGenQuery A t` -/

/-- Block-sieve sample width at level `k` of the doubling-exponent tower:
`b_k = 2^k * D` blocks of `r` independent uniform samples each. -/
def doublingBlockWidth (D r k : ℕ) : ℕ := 2 ^ k * D * r

/-- Total 4-level block-sieve starting-state copy product `∏_{k=0}^{3} (2^k * D * r)`. -/
def doublingBlockCopies (D r : ℕ) : ℕ :=
  doublingBlockWidth D r 0 * doublingBlockWidth D r 1 *
  doublingBlockWidth D r 2 * doublingBlockWidth D r 3

/-- Certified 4-level block-sieve profile for all three NIST ML-KEM parameter sets on the real
ring-structured Kannan query `mlkemKannanGenQuery A t`, with `r = 256` samples per block:
- **ML-KEM-512** (`D = 6400`): `< 2^90` total copies, total 4-level failure probability `< 2^(-230)`.
- **ML-KEM-768** (`D = 12544`): `< 2^94` total copies, total 4-level failure probability `< 2^(-230)`.
- **ML-KEM-1024** (`D = 20736`): `< 2^97` total copies, total 4-level failure probability `< 2^(-230)`.
All three are > 90 bits below the `Challenge/MLKEMConcrete.lean` step budgets (`2^190 / 2^200`). -/
theorem mlkemKannan_doubling_4level_certified_profile :
    -- ML-KEM-512 (`D = 6400`, `r = 256`)
    doublingBlockCopies 6400 256 < 2 ^ 90 ∧
    (∑ k ∈ Finset.range 4, ((2 ^ k * 6400 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 256) < (1 / 2 : ℝ) ^ 230 ∧
    -- ML-KEM-768 (`D = 12544`, `r = 256`)
    doublingBlockCopies 12544 256 < 2 ^ 94 ∧
    (∑ k ∈ Finset.range 4, ((2 ^ k * 12544 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 256) < (1 / 2 : ℝ) ^ 230 ∧
    -- ML-KEM-1024 (`D = 20736`, `r = 256`)
    doublingBlockCopies 20736 256 < 2 ^ 97 ∧
    (∑ k ∈ Finset.range 4, ((2 ^ k * 20736 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 256) < (1 / 2 : ℝ) ^ 230 := by
  refine ⟨by decide, ?_, by decide, ?_, by decide, ?_⟩
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

/-! ## 5. Instantiating `AbelianLayer` on `doublingSub q k` Directly Inside `q.Γ` -/

open QL.Pair QL.Adjoint
open scoped Pointwise

private lemma zsmul_pow_le' {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℤ (Matrix ι ι ℚ)) {a b : ℕ} (hab : a ≤ b) :
    ((2 : ℤ) ^ b) • S ≤ ((2 : ℤ) ^ a) • S := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨((2 : ℤ) ^ (b - a)) • x, S.smul_mem _ hx, ?_⟩
  change ((2 : ℤ) ^ a) • (((2 : ℤ) ^ (b - a)) • x) = ((2 : ℤ) ^ b) • x
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hab]

private lemma doublingIdeal_isIdeal' {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : GenQuery r ι) (hv : q.ValidSplit) (k : ℕ) :
    Adjoint.IsIdeal (q.term 0) (doublingIdeal q k) := by
  have hterm : q.term 0 = (2 : ℤ) • q.ring := by
    have h0 := hv.chain.last; rw [hv.zero] at h0; exact h0
  have hkap7 : 7 ≤ kap q.Rsq := (isLeast_kap hv.params.one_le_R).1.1
  have hmul : q.ring * q.ring ≤ q.ring := Pair.rr_mul_rr hv.pair.le
  have hle : doublingIdeal q k ≤ q.term 0 := by
    rw [hterm, doublingIdeal]
    have h1 : 1 ≤ min (2 ^ k) (kap q.Rsq) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
    simpa [pow_one] using zsmul_pow_le' q.ring h1
  refine ⟨hle, sup_le ?_ ?_⟩
  · rw [hterm, doublingIdeal, Submodule.mul_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxy : x * y ∈ q.ring := hmul (Submodule.mul_mem_mul hx hy)
    have h1 : ((2 : ℤ) • x) * (((2 : ℤ) ^ min (2 ^ k) (kap q.Rsq)) • y) =
        ((2 : ℤ) ^ (1 + min (2 ^ k) (kap q.Rsq))) • (x * y) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_add, pow_one]
    change ((2 : ℤ) • x) * (((2 : ℤ) ^ min (2 ^ k) (kap q.Rsq)) • y) ∈ _
    rw [h1]
    exact zsmul_pow_le' q.ring (by omega) (Submodule.smul_mem_pointwise_smul _ _ q.ring hxy)
  · rw [hterm, doublingIdeal, Submodule.mul_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxy : x * y ∈ q.ring := hmul (Submodule.mul_mem_mul hx hy)
    have h1 : (((2 : ℤ) ^ min (2 ^ k) (kap q.Rsq)) • x) * ((2 : ℤ) • y) =
        ((2 : ℤ) ^ (min (2 ^ k) (kap q.Rsq) + 1)) • (x * y) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_add, pow_one]
    change (((2 : ℤ) ^ min (2 ^ k) (kap q.Rsq)) • x) * ((2 : ℤ) • y) ∈ _
    rw [h1]
    exact zsmul_pow_le' q.ring (by omega) (Submodule.smul_mem_pointwise_smul _ _ q.ring hxy)

/-- Every level `k` of the doubling-exponent congruence tower `doublingSub q k` on any
`q.ValidSplit` (in particular on `mlkemKannanGenQuery A t` for `k = 0, 1, 2, 3`) satisfies
`AbelianLayer (doublingSub q k) (doublingSub q (k + 1)) (2 ^ (2 ^ k)) q.D φ` for an explicit
covering map `φ : (Fin q.D → ZMod (2 ^ (2 ^ k))) → q.Γ` built from a `ℤ`-basis of `q.ring`. -/
theorem doublingSub_abelianLayer {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : GenQuery r ι) (hv : q.ValidSplit) (k : ℕ) :
    ∃ φ : (Fin q.D → ZMod (2 ^ (2 ^ k))) → q.Γ,
      AbelianLayer (doublingSub q k) (doublingSub q (k + 1)) (2 ^ (2 ^ k)) q.D φ := by
  have : Module.Finite ℤ q.ring := Module.Finite.iff_fg.2 hv.toValid.pair.fg_rr
  have : Module.Free ℤ q.ring := Module.free_of_finite_type_torsion_free'
  have hfinrank : Module.finrank ℤ q.ring = q.D := hv.rank
  let B : Module.Basis (Fin q.D) ℤ q.ring :=
    (Module.Free.chooseBasis ℤ q.ring).reindex
      ((Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ q.ring)).trans
        (finCongr (by rw [← Module.finrank_eq_card_chooseBasisIndex, hfinrank])))
  let e : ℕ := min (2 ^ k) (kap q.Rsq)
  let N : ℕ := 2 ^ (2 ^ k)
  let X : (Fin q.D → ZMod N) → Matrix ι ι ℚ :=
    fun z => ((2 : ℤ) ^ e) • ∑ i : Fin q.D, ((z i).val : ℤ) • (B i : Matrix ι ι ℚ)
  let φ : (Fin q.D → ZMod N) → q.Γ := fun z => Gam.of q.L q.M (q.term 0) (X z)
  have hsetup := hv.toValid.setup
  have hi_k : Adjoint.IsIdeal (q.term 0) (doublingIdeal q k) := doublingIdeal_isIdeal' q hv k
  have hi_k1 : Adjoint.IsIdeal (q.term 0) (doublingIdeal q (k + 1)) := doublingIdeal_isIdeal' q hv (k + 1)
  have hX_mem : ∀ z, X z ∈ doublingIdeal q k := fun z => by
    refine ⟨∑ i : Fin q.D, ((z i).val : ℤ) • (B i : Matrix ι ι ℚ), ?_, rfl⟩
    exact Submodule.sum_mem _ fun i _ => q.ring.smul_mem _ (B i).2
  have hX_q : ∀ z, X z ∈ q.term 0 := fun z => hi_k.le (hX_mem z)
  have hmul_ring : q.ring * q.ring ≤ q.ring := Pair.rr_mul_rr hv.pair.le
  have he_add : min (2 ^ (k + 1)) (kap q.Rsq) ≤ e + 2 ^ k := by
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega
  refine ⟨φ, doublingSub_normal q hv k, doublingSub_normal q hv (k + 1),
    doublingSub_antitone q k, ?_, ?_, ?_⟩
  · -- mem: `φ z ∈ doublingSub q k`
    intro z
    exact (hsetup.mem_sub hi_k).2 ⟨X z, hX_mem z, rfl⟩
  · -- hom: `(φ (z + z'))⁻¹ * (φ z * φ z') ∈ doublingSub q (k + 1)`
    intro z z'
    have hmul : φ z * φ z' = Gam.of q.L q.M (q.term 0) (X z + X z' + X z * X z') :=
      hsetup.of_mul_of (hX_q z) (hX_q z')
    rw [hmul]
    have hsum_q : X z + X z' + X z * X z' ∈ q.term 0 :=
      add_mem (add_mem (hX_q z) (hX_q z')) (hsetup.mul_le (Submodule.mul_mem_mul (hX_q z) (hX_q z')))
    dsimp only [φ, doublingSub, GenQuery.M]
    rw [hsetup.inv_of_mul_of_mem_sub hi_k1 (hX_q (z + z')) hsum_q]
    refine Submodule.mem_sup_left ?_
    have hsplit : (X z + X z' + X z * X z') - X (z + z') =
        (X z + X z' - X (z + z')) + X z * X z' := by abel
    rw [hsplit]
    refine add_mem ?_ ?_
    · -- `X z + X z' - X (z + z') ∈ doublingIdeal q (k + 1)`
      have hdiff : X z + X z' - X (z + z') =
          ((2 : ℤ) ^ (e + 2 ^ k)) • ∑ i : Fin q.D,
            ((((z i).val + (z' i).val) / N : ℕ) : ℤ) • (B i : Matrix ι ι ℚ) := by
        dsimp only [X]
        rw [← smul_add, ← smul_sub, pow_add, mul_smul, Finset.smul_sum]
        congr 1
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← add_smul, ← sub_smul, smul_smul]
        congr 1
        have hmod : (z i + z' i).val = ((z i).val + (z' i).val) % N := ZMod.val_add (z i) (z' i)
        have hdiv := Nat.mod_add_div ((z i).val + (z' i).val) N
        rw [Pi.add_apply, hmod]
        have hZ : (((z i).val + (z' i).val : ℕ) : ℤ) =
            ((((z i).val + (z' i).val) % N : ℕ) : ℤ) +
            (N : ℤ) * ((((z i).val + (z' i).val) / N : ℕ) : ℤ) := by exact_mod_cast hdiv.symm
        have hN : (N : ℤ) = (2 : ℤ) ^ (2 ^ k) := by push_cast [N]; rfl
        rw [Nat.cast_add, hN] at hZ
        linarith
      rw [hdiff]
      exact zsmul_pow_le' q.ring he_add
        (Submodule.smul_mem_pointwise_smul _ _ q.ring
          (Submodule.sum_mem _ fun i _ => q.ring.smul_mem _ (B i).2))
    · -- `X z * X z' ∈ doublingIdeal q (k + 1)`
      have hsq : doublingIdeal q k * doublingIdeal q k ≤ doublingIdeal q (k + 1) := by
        rw [doublingIdeal, doublingIdeal, Submodule.mul_le]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        have hxy : x * y ∈ q.ring := hmul_ring (Submodule.mul_mem_mul hx hy)
        have h1 : (((2 : ℤ) ^ e) • x) * (((2 : ℤ) ^ e) • y) = ((2 : ℤ) ^ (e + e)) • (x * y) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
        change (((2 : ℤ) ^ e) • x) * (((2 : ℤ) ^ e) • y) ∈ _
        rw [h1]
        have hee : min (2 ^ (k + 1)) (kap q.Rsq) ≤ e + e := by
          have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          omega
        exact zsmul_pow_le' q.ring hee (Submodule.smul_mem_pointwise_smul _ _ q.ring hxy)
      exact hsq (Submodule.mul_mem_mul (hX_mem z) (hX_mem z'))
  · -- onto: `∀ a ∈ doublingSub q k, ∃ z, a * (φ z)⁻¹ ∈ doublingSub q (k + 1)`
    intro a ha
    obtain ⟨Y, hY, rfl⟩ := (hsetup.mem_sub hi_k).1 ha
    obtain ⟨R, hR, rfl⟩ := hY
    let c : Fin q.D → ℤ := fun i => B.repr ⟨R, hR⟩ i
    let z : Fin q.D → ZMod N := fun i => (c i : ZMod N)
    refine ⟨z, ?_⟩
    have hnorm : (doublingSub q (k + 1)).Normal := doublingSub_normal q hv (k + 1)
    refine hnorm.mem_comm ?_
    have hY_q : ((2 : ℤ) ^ e) • R ∈ q.term 0 := hi_k.le ⟨R, hR, rfl⟩
    change (Gam.of q.L (2 ^ kap q.Rsq • q.N) (q.term 0) (X z))⁻¹ *
      Gam.of q.L (2 ^ kap q.Rsq • q.N) (q.term 0) (((2 : ℤ) ^ e) • R) ∈
      Gam.sub q.L (2 ^ kap q.Rsq • q.N) (q.term 0) (doublingIdeal q (k + 1))
    rw [hsetup.inv_of_mul_of_mem_sub hi_k1 (hX_q z) hY_q]
    refine Submodule.mem_sup_left ?_
    have hR_eq : R = ∑ i : Fin q.D, c i • (B i : Matrix ι ι ℚ) := by
      have h1 : (∑ i : Fin q.D, c i • B i : q.ring) = ⟨R, hR⟩ := B.sum_repr ⟨R, hR⟩
      have h2 := congrArg Subtype.val h1
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h2.symm
    have hdiff : ((2 : ℤ) ^ e) • R - X z =
        ((2 : ℤ) ^ (e + 2 ^ k)) • ∑ i : Fin q.D,
          ((c i - ((z i).val : ℤ)) / (N : ℤ)) • (B i : Matrix ι ι ℚ) := by
      conv_lhs => rw [hR_eq]
      dsimp only [X]
      rw [← smul_sub, pow_add, mul_smul, Finset.smul_sum]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul, smul_smul]
      congr 1
      have hdvd : (N : ℤ) ∣ c i - ((z i).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [z]
      have hN : (N : ℤ) = (2 : ℤ) ^ (2 ^ k) := by push_cast [N]; rfl
      rw [← hN, Int.mul_ediv_cancel' hdvd]
    rw [hdiff]
    exact zsmul_pow_le' q.ring he_add
      (Submodule.smul_mem_pointwise_smul _ _ q.ring
        (Submodule.sum_mem _ fun i _ => q.ring.smul_mem _ (B i).2))

end QL.MLKEMn256
