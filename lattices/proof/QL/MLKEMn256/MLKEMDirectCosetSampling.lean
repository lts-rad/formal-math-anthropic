/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectHadamard
import Crypto.Words.BitVec

/-!
# Exact Coset-State Fourier Distribution & Born-Rule Subgroup Sampling in `Crypto.Lang`

Builds directly on `MLKEMDirectHadamard.lean` (`hadamardLayer_full_mulVec`,
`hadamard_coset_invariant_vanishes`, `val_compileEpisode`) to prove:

1. **`IsXorSubgroup H`**: `0 ∈ H` and `∀ a ∈ H, ∀ b ∈ H, a ^^^ b ∈ H` (finite subgroup of `(BitVec m, ^^^)`).
2. **`cosetKet H c`**: normalized uniform coset superposition `|H + c⟩` (`|H|^{-1/2}` on `H ⊕ c`, `0` off).
3. **`hadamard_coset_norm_sq`**: **Exact Born-rule probability** after `hadamardLayer m m le_rfl`:
   `‖(U(H^⊗m) |H + c⟩) y‖^2 = if (∀ h ∈ H, bitInner y h = false) then (H.card : ℝ) / 2^m else 0`.
4. **`val_compileEpisode_coset`**: **Exact `Crypto.Lang.Stmt` Born-rule expectation** for
   `compileEpisode m hm (prep ++ hadamardLayer m m le_rfl)` whenever `U(prep) |0^m⟩ = |H + c⟩`,
   with `EpisodicTrace (prep.length + m)` and `ancillas = m`.
5. **`card_orth_mul_card_eq`**: `|H^⊥| * |H| = 2^m` (exact Fourier-duality cardinality identity
   derived directly from Parseval / unitarity of `H^⊗m`!).
6. **`val_compileEpisode_coset_outside`**: for any proper subset `K ⊆ H^⊥` with `2 * K.card ≤ H^⊥.card`
   (in particular any proper `𝔽₂`-subspace of `H^⊥`), a single `compileEpisode` sample lands in
   `H^⊥ \ K` with Born-rule probability **`≥ 1 / 2`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum Matrix
open scoped Classical

/-! ## 1. Finite `𝔽₂`-Subgroups & Normalized Coset States -/

/-- A nonempty finite subgroup `H ⊆ BitVec m` under bitwise XOR (`^^^`). -/
structure IsXorSubgroup {m : ℕ} (H : Finset (BitVec m)) : Prop where
  zero_mem : (0#m : BitVec m) ∈ H
  xor_mem : ∀ a ∈ H, ∀ b ∈ H, a ^^^ b ∈ H

theorem IsXorSubgroup.card_pos {m : ℕ} {H : Finset (BitVec m)} (hH : IsXorSubgroup H) :
    0 < H.card :=
  Finset.card_pos.2 ⟨0#m, hH.zero_mem⟩

/-- The orthogonal complement `H^⊥ = { y : BitVec m | ∀ h ∈ H, ⟨y, h⟩ = 0 }`. -/
@[expose] noncomputable def xorOrth {m : ℕ} (H : Finset (BitVec m)) : Finset (BitVec m) :=
  Finset.univ.filter fun y => ∀ h ∈ H, bitInner y h = false

/-- Normalized uniform coset state `|H + c⟩` on `m` qubits. -/
@[expose] noncomputable def cosetKet {m : ℕ} (H : Finset (BitVec m)) (c : BitVec m) : Ket m :=
  fun x => if x ^^^ c ∈ H then ((√(H.card : ℝ) : ℂ)⁻¹) else 0

theorem cosetKet_invariant {m : ℕ} {H : Finset (BitVec m)} (hH : IsXorSubgroup H)
    (c : BitVec m) {h : BitVec m} (hh : h ∈ H) (x : BitVec m) :
    cosetKet H c (x ^^^ h) = cosetKet H c x := by
  unfold cosetKet
  have hiff : (x ^^^ h) ^^^ c ∈ H ↔ x ^^^ c ∈ H := by
    have heq : (x ^^^ h) ^^^ c = (x ^^^ c) ^^^ h := by
      rw [BitVec.xor_assoc, BitVec.xor_comm h c, ← BitVec.xor_assoc]
    rw [heq]
    constructor
    · intro hxh
      have := hH.xor_mem ((x ^^^ c) ^^^ h) hxh h hh
      simpa [BitVec.xor_assoc] using this
    · intro hx
      exact hH.xor_mem (x ^^^ c) hx h hh
  simp [hiff]

theorem cosetKet_nsq {m : ℕ} {H : Finset (BitVec m)} (hH : IsXorSubgroup H) (c : BitVec m) :
    nsq (cosetKet H c) = 1 := by
  have hpos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.2 hH.card_pos
  rw [nsq]
  have hsum : (∑ x : BitVec m, ‖cosetKet H c x‖ ^ 2) =
      ∑ x : BitVec m, if x ^^^ c ∈ H then (H.card : ℝ)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold cosetKet
    split_ifs with hx
    · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hpos.le]
    · simp
  rw [hsum, ← Finset.sum_filter]
  have hcard : (Finset.univ.filter fun x : BitVec m => x ^^^ c ∈ H).card = H.card := by
    refine Finset.card_bij (fun x _ => x ^^^ c) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.1 hx).2
    · intro a _ b _ hab
      have := congrArg (· ^^^ c) hab
      simpa [BitVec.xor_assoc] using this
    · intro h hh
      exact ⟨h ^^^ c, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [BitVec.xor_assoc] using hh⟩,
        by simp [BitVec.xor_assoc]⟩
  rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']

/-! ## 2. Exact Born-Rule Probability After `hadamardLayer m m le_rfl` -/

/-- **Exact Coset-State Fourier Born-Rule Probability**:
For any XOR subgroup `H ⊆ BitVec m` and any coset shift `c : BitVec m`,
`‖(H^⊗m |H + c⟩) y‖^2 = if y ∈ H^⊥ then |H| / 2^m else 0`. -/
theorem hadamard_coset_norm_sq {m : ℕ} {H : Finset (BitVec m)} (hH : IsXorSubgroup H)
    (c y : BitVec m) :
    ‖(unitaryOfGates (hadamardLayer m m le_rfl) *ᵥ cosetKet H c) y‖ ^ 2 =
      if y ∈ xorOrth H then (H.card : ℝ) / (2 : ℝ) ^ m else 0 := by
  have hpos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.2 hH.card_pos
  by_cases hy : y ∈ xorOrth H
  · rw [if_pos hy]
    have horth : ∀ h ∈ H, bitInner y h = false := (Finset.mem_filter.1 hy).2
    rw [hadamardLayer_full_mulVec]
    have hsum : (∑ x : BitVec m, phaseSign (bitInner y x) * cosetKet H c x) =
        phaseSign (bitInner y c) * ((H.card : ℝ) : ℂ) * ((√(H.card : ℝ) : ℂ)⁻¹) := by
      have hrew : (∑ x : BitVec m, phaseSign (bitInner y x) * cosetKet H c x) =
          ∑ x : BitVec m,
            if x ^^^ c ∈ H then phaseSign (bitInner y c) * ((√(H.card : ℝ) : ℂ)⁻¹) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold cosetKet
        split_ifs with hx
        · have hbit : bitInner y x = bitInner y c := by
            have hx' : x = (x ^^^ c) ^^^ c := by simp [BitVec.xor_assoc]
            conv_lhs => rw [hx']
            rw [bitInner_xor_right, horth (x ^^^ c) hx, Bool.false_xor]
          rw [hbit]
        · simp
      rw [hrew, ← Finset.sum_filter, Finset.sum_const]
      have hcard : (Finset.univ.filter fun x : BitVec m => x ^^^ c ∈ H).card = H.card := by
        refine Finset.card_bij (fun x _ => x ^^^ c) ?_ ?_ ?_
        · intro x hx; exact (Finset.mem_filter.1 hx).2
        · intro a _ b _ hab
          have := congrArg (· ^^^ c) hab
          simpa [BitVec.xor_assoc] using this
        · intro h hh
          exact ⟨h ^^^ c, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [BitVec.xor_assoc] using hh⟩,
            by simp [BitVec.xor_assoc]⟩
      rw [hcard, nsmul_eq_mul]; push_cast; ring
    rw [hsum]
    have hph : ‖phaseSign (bitInner y c)‖ = 1 := by
      cases bitInner y c <;> simp [phaseSign]
    have h2 : ‖((√2 : ℂ)⁻¹) ^ m‖ ^ 2 = ((2 : ℝ) ^ m)⁻¹ := by
      rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 2), ← pow_mul, mul_comm m 2, pow_mul,
        inv_pow, Real.sq_sqrt (by norm_num), inv_pow]
    have hHc : ‖((H.card : ℝ) : ℂ) * ((√(H.card : ℝ) : ℂ)⁻¹)‖ ^ 2 = (H.card : ℝ) := by
      rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hpos.le, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, inv_pow, Real.sq_sqrt hpos.le]
      field_simp [hpos.ne']
    rw [mul_assoc (phaseSign _), norm_mul, norm_mul, hph, one_mul, mul_pow, h2, hHc,
      div_eq_inv_mul]
  · rw [if_neg hy]
    have hnot : ¬(∀ h ∈ H, bitInner y h = false) := fun h =>
      hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    push_neg at hnot
    obtain ⟨h, hh, htrue⟩ := hnot
    have htb : bitInner y h = true := by cases hb : bitInner y h <;> simp_all
    rw [hadamard_coset_invariant_vanishes (cosetKet H c) (cosetKet_invariant hH c hh) htb]
    simp

/-! ## 3. Exact `compileEpisode` Coset-Fourier Theorem & Duality Identity -/

/-- **Exact `Crypto.Lang.Stmt` Coset-Fourier Sampling Theorem**:
If `prep : List (DirectGate m)` prepares `|H + c⟩`, then `compileEpisode m hm (prep ++ H^⊗m)`
evaluates `f` with exact Born-rule expectation `∑ y ∈ H^⊥, (|H| / 2^m) * f (bits y)`! -/
theorem val_compileEpisode_coset {R : Lang.Ctx} (m : ℕ) (hm : 0 < m)
    {H : Finset (BitVec m)} (hH : IsXorSubgroup H) (c : BitVec m)
    (prep : List (DirectGate m))
    (hprep : unitaryOfGates prep *ᵥ Ket.zero m = cosetKet H c)
    (r : R.Val) (w : Fin m → Crypto.Word) (f : (Fin m → Crypto.Word) → ℝ) :
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((compileEpisode (R := R) m hm (prep ++ hadamardLayer m m le_rfl)).den r (w, ())) []).map
      fun res => f res.1.1) (Ket.zero 0) =
    ∑ y ∈ xorOrth H, ((H.card : ℝ) / (2 : ℝ) ^ m) * f (fun i => bitW (y.getLsbD i.val)) := by
  refine (val_compileEpisode (R := R) m hm (prep ++ hadamardLayer m m le_rfl) r w f).trans ?_
  rw [unitaryOfGates_append, ← Matrix.mulVec_mulVec, hprep]
  have hsum : (∑ x : BitVec m,
      ‖(unitaryOfGates (hadamardLayer m m le_rfl) *ᵥ cosetKet H c) x‖ ^ 2 *
        f (fun i => bitW (x.getLsbD i.val))) =
      ∑ x : BitVec m,
        if x ∈ xorOrth H then ((H.card : ℝ) / (2 : ℝ) ^ m) * f (fun i => bitW (x.getLsbD i.val))
        else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hadamard_coset_norm_sq hH c x]
    split_ifs <;> simp
  rw [hsum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x; simp

/-- **Exact `𝔽₂`-Duality Cardinality Identity (`|H^⊥| * |H| = 2^m`)** via `compileEpisode`
unitarity (total Born probability `= 1`)! -/
theorem card_orth_mul_card_eq {m : ℕ} (hm : 0 < m) {H : Finset (BitVec m)} (hH : IsXorSubgroup H) :
    ((xorOrth H).card : ℝ) * ((H.card : ℝ) / (2 : ℝ) ^ m) = 1 := by
  have hsum : (∑ y : BitVec m, ‖(unitaryOfGates (hadamardLayer m m le_rfl) *ᵥ cosetKet H (0#m)) y‖ ^ 2) =
      ((xorOrth H).card : ℝ) * ((H.card : ℝ) / (2 : ℝ) ^ m) := by
    have hrew : (∑ y : BitVec m, ‖(unitaryOfGates (hadamardLayer m m le_rfl) *ᵥ cosetKet H (0#m)) y‖ ^ 2) =
        ∑ y : BitVec m, if y ∈ xorOrth H then (H.card : ℝ) / (2 : ℝ) ^ m else 0 :=
      Finset.sum_congr rfl fun y _ => hadamard_coset_norm_sq hH (0#m) y
    rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter fun y : BitVec m => y ∈ xorOrth H) = xorOrth H := by
      ext y; simp
    rw [hfilt]
  rw [← hsum]
  have hnsq : ∀ (k : ℕ) (hk : k ≤ m) (ψ : Ket m),
      nsq (unitaryOfGates (hadamardLayer m k hk) *ᵥ ψ) = nsq ψ := by
    intro k hk ψ
    induction k with
    | zero => simp [hadamardLayer, unitaryOfGates]
    | succ k ih =>
      simp only [hadamardLayer, unitaryOfGates_append, unitaryOfGates_cons, unitaryOfGates_nil,
        Matrix.one_mul]
      rw [← Matrix.mulVec_mulVec]
      have hH_unit : ∀ (i : Fin m) (φ : Ket m), nsq ((directH i).mat *ᵥ φ) = nsq φ := by
        intro i φ
        rw [nsq, nsq]
        have hpair : ∀ y : BitVec m,
            ‖((directH i).mat *ᵥ φ) y‖ ^ 2 =
              (1 / 2 : ℝ) * (‖φ (setBit y i.val false)‖ ^ 2 + ‖φ (setBit y i.val true)‖ ^ 2 +
                (if y.getLsbD i.val then -1 else 1) *
                  2 * (φ (setBit y i.val false) * star (φ (setBit y i.val true))).re) := by
          intro y
          rw [directH_mulVec i φ y, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg 2), mul_pow, inv_pow, Real.sq_sqrt (by norm_num),
            one_div]
          congr 1
          cases hy : y.getLsbD i.val
          · simp only [phaseSign_false, one_mul, Bool.false_eq_true, ↓reduceIte]
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
              ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
            simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.star_def]
          · simp only [phaseSign_true, neg_mul, one_mul, ↓reduceIte]
            rw [← sub_eq_add_neg, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
              ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
            simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.star_def]
            ring
        have hbi_f : ∀ y : BitVec m, setBit (y ^^^ (1#m <<< i.val)) i.val false = setBit y i.val false := by
          intro y; apply BitVec.eq_of_getLsbD_eq; intro j hj
          rw [getLsbD_setBit _ i.val j i.isLt hj, getLsbD_setBit _ i.val j i.isLt hj]
          by_cases hji : j = i.val
          · simp [hji]
          · simp only [hji, ↓reduceIte, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
              BitVec.getLsbD_one]
            by_cases hlt : j < i.val
            · simp [hlt]
            · have hne : j - i.val ≠ 0 := by omega
              simp [hlt, hne]
        have hbi_t : ∀ y : BitVec m, setBit (y ^^^ (1#m <<< i.val)) i.val true = setBit y i.val true := by
          intro y; apply BitVec.eq_of_getLsbD_eq; intro j hj
          rw [getLsbD_setBit _ i.val j i.isLt hj, getLsbD_setBit _ i.val j i.isLt hj]
          by_cases hji : j = i.val
          · simp [hji]
          · simp only [hji, ↓reduceIte, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
              BitVec.getLsbD_one]
            by_cases hlt : j < i.val
            · simp [hlt]
            · have hne : j - i.val ≠ 0 := by omega
              simp [hlt, hne]
        have hbi_flip : ∀ y : BitVec m, (y ^^^ (1#m <<< i.val)).getLsbD i.val = !(y.getLsbD i.val) := by
          intro y
          simp [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, i.isLt]
        have hcancel : (∑ y : BitVec m,
            (if y.getLsbD i.val then (-1 : ℝ) else 1) * 2 *
              (φ (setBit y i.val false) * star (φ (setBit y i.val true))).re) = 0 := by
          let T := ∑ y : BitVec m,
            (if y.getLsbD i.val then (-1 : ℝ) else 1) * 2 *
              (φ (setBit y i.val false) * star (φ (setBit y i.val true))).re
          have hT : T = -T := by
            calc
              T = ∑ y : BitVec m,
                    (if (y ^^^ (1#m <<< i.val)).getLsbD i.val then (-1 : ℝ) else 1) * 2 *
                      (φ (setBit (y ^^^ (1#m <<< i.val)) i.val false) *
                        star (φ (setBit (y ^^^ (1#m <<< i.val)) i.val true))).re := by
                refine (Equiv.sum_comp (Equiv.ofBijective (fun y : BitVec m => y ^^^ (1#m <<< i.val))
                  ⟨fun a b hab => by
                    have := congrArg (· ^^^ (1#m <<< i.val)) hab
                    simpa [BitVec.xor_assoc] using this,
                   fun b => ⟨b ^^^ (1#m <<< i.val), by simp [BitVec.xor_assoc]⟩⟩) _).symm
              _ = ∑ y : BitVec m,
                    -(((if y.getLsbD i.val then (-1 : ℝ) else 1) * 2 *
                      (φ (setBit y i.val false) * star (φ (setBit y i.val true))).re)) := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [hbi_f y, hbi_t y, hbi_flip y]
                cases y.getLsbD i.val <;> simp <;> ring
              _ = -T := by rw [Finset.sum_neg_distrib]
          linarith
        have hsum_ft : (∑ y : BitVec m, (‖φ (setBit y i.val false)‖ ^ 2 + ‖φ (setBit y i.val true)‖ ^ 2)) =
            2 * ∑ y : BitVec m, ‖φ y‖ ^ 2 := by
          have hpair2 : ∀ y : BitVec m,
              ‖φ (setBit y i.val false)‖ ^ 2 + ‖φ (setBit y i.val true)‖ ^ 2 =
              ‖φ y‖ ^ 2 + ‖φ (y ^^^ (1#m <<< i.val))‖ ^ 2 := by
            intro y
            have heq_self : ∀ b : Bool, y.getLsbD i.val = b → setBit y i.val b = y := by
              intro b hb; apply BitVec.eq_of_getLsbD_eq; intro j hj
              rw [getLsbD_setBit y i.val j i.isLt hj]
              split_ifs with hji
              · subst hji; exact hb.symm
              · rfl
            have heq_flip : ∀ b : Bool, y.getLsbD i.val = !b → setBit y i.val b = y ^^^ (1#m <<< i.val) := by
              intro b hb; apply BitVec.eq_of_getLsbD_eq; intro j hj
              rw [getLsbD_setBit y i.val j i.isLt hj]
              by_cases hji : j = i.val
              · subst hji; rw [if_pos rfl, hbi_flip, hb, Bool.not_not]
              · rw [if_neg hji]
                simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
                by_cases hlt : j < i.val
                · simp [hlt]
                · have hne : j - i.val ≠ 0 := by omega
                  simp [hlt, hne]
            cases hy : y.getLsbD i.val
            · rw [heq_self false hy, heq_flip true (by simpa using hy)]
            · rw [heq_self true hy, heq_flip false (by simpa using hy), add_comm]
          simp_rw [hpair2, Finset.sum_add_distrib]
          have hbij : (∑ y : BitVec m, ‖φ (y ^^^ (1#m <<< i.val))‖ ^ 2) = ∑ y : BitVec m, ‖φ y‖ ^ 2 :=
            Equiv.sum_comp (Equiv.ofBijective (fun y : BitVec m => y ^^^ (1#m <<< i.val))
              ⟨fun a b hab => by
                have := congrArg (· ^^^ (1#m <<< i.val)) hab
                simpa [BitVec.xor_assoc] using this,
               fun b => ⟨b ^^^ (1#m <<< i.val), by simp [BitVec.xor_assoc]⟩⟩) (fun y => ‖φ y‖ ^ 2)
          rw [hbij]; ring
        simp_rw [hpair]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_ft, hcancel, add_zero]
        ring
      rw [hH_unit ⟨k, by omega⟩, ih (by omega)]
  exact (hnsq m le_rfl (cosetKet H (0#m))).trans (cosetKet_nsq hH (0#m))

/-- **Exact `≥ 1/2` Innovation Probability Outside Any Proper Subspace `K ⊆ H^⊥`**:
If `K ⊆ xorOrth H` has `2 * K.card ≤ (xorOrth H).card` (in particular, any proper `𝔽₂`-subspace
of `H^⊥`), then a single `compileEpisode m hm (prep ++ H^⊗m)` sample lands in `xorOrth H \ K`
with Born-rule probability **`≥ 1 / 2`**! -/
theorem val_compileEpisode_coset_outside {R : Lang.Ctx} (m : ℕ) (hm : 0 < m)
    {H K : Finset (BitVec m)} (hH : IsXorSubgroup H)
    (hKsub : K ⊆ xorOrth H) (hKhalf : 2 * K.card ≤ (xorOrth H).card)
    (c : BitVec m) (prep : List (DirectGate m))
    (hprep : unitaryOfGates prep *ᵥ Ket.zero m = cosetKet H c)
    (r : R.Val) (w : Fin m → Crypto.Word) :
    (1 / 2 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((compileEpisode (R := R) m hm (prep ++ hadamardLayer m m le_rfl)).den r (w, ())) []).map
      fun res => if (BitVec.ofFnLE fun i : Fin m => decide ((res.1.1 i : Crypto.Word) ≠ 0)) ∈ xorOrth H \ K then (1 : ℝ) else 0)
      (Ket.zero 0) := by
  rw [val_compileEpisode_coset m hm hH c prep hprep r w
    (fun out => if (BitVec.ofFnLE fun i : Fin m => decide ((out i : Crypto.Word) ≠ 0)) ∈ xorOrth H \ K then (1 : ℝ) else 0)]
  have hrec : ∀ y : BitVec m, (BitVec.ofFnLE fun i : Fin m => decide (bitW (y.getLsbD i.val) ≠ 0)) = y := by
    intro y
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    change (Crypto.toBV fun i : Fin m => decide (bitW (y.getLsbD i.val) ≠ 0)).getLsbD j = y.getLsbD j
    rw [Crypto.getLsbD_toBV, dif_pos hj]
    cases hy : y.getLsbD j <;> simp [bitW, hy]
  simp_rw [hrec]
  have hsum : (∑ y ∈ xorOrth H, ((H.card : ℝ) / (2 : ℝ) ^ m) *
      (if y ∈ xorOrth H \ K then (1 : ℝ) else 0)) =
      (((xorOrth H \ K).card : ℝ)) * ((H.card : ℝ) / (2 : ℝ) ^ m) := by
    have h1 : (∑ y ∈ xorOrth H, ((H.card : ℝ) / (2 : ℝ) ^ m) *
        (if y ∈ xorOrth H \ K then (1 : ℝ) else 0)) =
        ∑ y ∈ xorOrth H, if y ∈ xorOrth H \ K then ((H.card : ℝ) / (2 : ℝ) ^ m) else 0 :=
      Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (xorOrth H).filter (fun y => y ∈ xorOrth H \ K) = xorOrth H \ K := by
      ext y; simp [Finset.mem_sdiff]
    rw [hfilt]
  rw [hsum]
  have hcard_sdiff : (xorOrth H \ K).card = (xorOrth H).card - K.card :=
    Finset.card_sdiff_of_subset hKsub
  have hle_half : ((xorOrth H).card : ℝ) / 2 ≤ ((xorOrth H \ K).card : ℝ) := by
    rw [hcard_sdiff, Nat.cast_sub (Finset.card_le_card hKsub)]
    have h2 : (2 : ℝ) * (K.card : ℝ) ≤ ((xorOrth H).card : ℝ) := by exact_mod_cast hKhalf
    linarith
  have hnonneg : (0 : ℝ) ≤ (H.card : ℝ) / (2 : ℝ) ^ m := by positivity
  calc
    (1 / 2 : ℝ) = (((xorOrth H).card : ℝ) / 2) * ((H.card : ℝ) / (2 : ℝ) ^ m) := by
      rw [div_mul_eq_mul_div, card_orth_mul_card_eq hm hH, one_div]
    _ ≤ ((xorOrth H \ K).card : ℝ) * ((H.card : ℝ) / (2 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_right hle_half hnonneg

end QL.MLKEMn256
