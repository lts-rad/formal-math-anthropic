/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectSubgroupRecovery

/-!
# Exact Reversible-Oracle Hidden Subgroup Sampling (`H^⊗m → U_f → H^⊗m`) & Biduality in `Crypto.Lang`

Builds on `MLKEMDirectSubgroupRecovery.lean` to prove the **complete black-box Abelian HSP /
Simon / Stabilizer Born-rule sampling theorem** directly in `Crypto.Lang.Stmt`:

1. **`xorOrth_xorOrth_eq`**: for any `IsXorSubgroup H ⊆ BitVec m` (`0 < m`),
   `xorOrth (xorOrth H) = H` (exact `𝔽₂`-biduality, so recovering a spanning set of `H^⊥`
   uniquely determines `H` by classical `𝔽₂` nullspace computation!).
2. **`oracleUnitary f`**: the exact `(m + r)`-qubit unitary matrix mapping
   `|x, z⟩ ↦ |x, z ⊕ f(x)⟩` (with `x : BitVec m` on low `m` qubits and `z : BitVec r` on
   high `r` qubits).
3. **`hadamard_oracle_hadamard_prob`**: for ANY `IsXorSubgroup H ⊆ BitVec m` and ANY
   `H`-periodic function `f : BitVec m → BitVec r` (`∀ x₁ x₂, f x₁ = f x₂ ↔ x₁ ^^^ x₂ ∈ H`),
   after applying `H^⊗m` on the low `m` qubits, `oracleUnitary f`, and `H^⊗m` on the low `m`
   qubits to `|0^(m+r)⟩`, the marginal Born-rule probability of measuring `y : BitVec m` on the
   low `m` qubits (summed over all `z : BitVec r` on the high `r` qubits) is:
   `if y ∈ xorOrth H then (H.card : ℝ) / 2^m else 0`!
4. **`val_compileEpisode_oracle_hsp`**: **Exact `Crypto.Lang.Stmt` Born-rule theorem** for
   `compileEpisode (m + r) hmr (hadamardLayer (m + r) m hle ++ oracle ++ hadamardLayer (m + r) m hle)`
   whenever `unitaryOfGates oracle = oracleUnitary f`, with `EpisodicTrace (oracle.length + 2 * m)`
   and `ancillas = m + r`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum Matrix
open scoped Classical

/-! ## 1. Exact `𝔽₂`-Biduality: `xorOrth (xorOrth H) = H` -/

theorem bitInner_comm {m : ℕ} (x y : BitVec m) : bitInner x y = bitInner y x := by
  suffices ∀ k, bitInnerBelow x y k = bitInnerBelow y x k from this m
  intro k; induction k with
  | zero => rfl
  | succ k ih => simp [bitInnerBelow, ih, Bool.and_comm]

/-- **Exact `𝔽₂`-Biduality (`(H^⊥)^⊥ = H`)**:
For any XOR subgroup `H ⊆ BitVec m` (`0 < m`), `xorOrth (xorOrth H) = H`. -/
theorem xorOrth_xorOrth_eq {m : ℕ} (hm : 0 < m) {H : Finset (BitVec m)} (hH : IsXorSubgroup H) :
    xorOrth (xorOrth H) = H := by
  have hsub : H ⊆ xorOrth (xorOrth H) := by
    intro h hh
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun y hy => ?_⟩
    rw [bitInner_comm]
    exact (Finset.mem_filter.1 hy).2 h hh
  have h1 := card_orth_mul_card_eq hm hH
  have h2 := card_orth_mul_card_eq hm (xorOrth_isXorSubgroup H)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcard1 : ((xorOrth H).card : ℝ) * (H.card : ℝ) = (2 : ℝ) ^ m := by
    have := congrArg (· * (2 : ℝ) ^ m) h1
    field_simp [h2m_pos.ne'] at this
    linarith
  have hcard2 : ((xorOrth (xorOrth H)).card : ℝ) * ((xorOrth H).card : ℝ) = (2 : ℝ) ^ m := by
    have := congrArg (· * (2 : ℝ) ^ m) h2
    field_simp [h2m_pos.ne'] at this
    linarith
  have horth_pos : (0 : ℝ) < ((xorOrth H).card : ℝ) :=
    Nat.cast_pos.2 (xorOrth_isXorSubgroup H).card_pos
  have hcard_eq : (xorOrth (xorOrth H)).card = H.card := by
    have hreal : ((xorOrth (xorOrth H)).card : ℝ) = (H.card : ℝ) := by
      nlinarith
    exact_mod_cast hreal
  exact (Finset.eq_of_subset_of_card_le hsub hcard_eq.le).symm

/-! ## 2. Reversible Oracle Unitary `|x, z⟩ ↦ |x, z ⊕ f(x)⟩` on `m + r` Qubits -/

/-- Split a `BitVec (m + r)` into its low `m` bits (`x`) and high `r` bits (`z`). -/
@[expose] def lowBits (m r : ℕ) (v : BitVec (m + r)) : BitVec m :=
  v.truncate m

@[expose] def highBits (m r : ℕ) (v : BitVec (m + r)) : BitVec r :=
  (v >>> m).truncate r

theorem getLsbD_lowBits {m r : ℕ} (v : BitVec (m + r)) (j : ℕ) (hj : j < m) :
    (lowBits m r v).getLsbD j = v.getLsbD j := by
  simp [lowBits, BitVec.truncate, hj]

theorem getLsbD_highBits {m r : ℕ} (v : BitVec (m + r)) (j : ℕ) (hj : j < r) :
    (highBits m r v).getLsbD j = v.getLsbD (m + j) := by
  simp [highBits, BitVec.truncate, BitVec.getLsbD_ushiftRight, hj]

theorem getLsbD_glue_low {m r : ℕ} (x : BitVec m) (z : BitVec r) (j : ℕ) (hj : j < m) :
    (glue x z).getLsbD j = x.getLsbD j := by
  simp [glue, BitVec.getLsbD_append, hj]

theorem getLsbD_glue_high {m r : ℕ} (x : BitVec m) (z : BitVec r) (j : ℕ) (hj : j < r) :
    (glue x z).getLsbD (m + j) = z.getLsbD j := by
  have hnot : ¬(m + j < m) := by omega
  simp [glue, BitVec.getLsbD_append, hnot]

theorem glue_low_high {m r : ℕ} (v : BitVec (m + r)) :
    glue (lowBits m r v) (highBits m r v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  by_cases hjm : j < m
  · rw [getLsbD_glue_low _ _ j hjm, getLsbD_lowBits v j hjm]
  · have hsub : j = m + (j - m) := by omega
    rw [hsub, getLsbD_glue_high _ _ (j - m) (by omega), getLsbD_highBits v (j - m) (by omega)]

theorem lowBits_glue {m r : ℕ} (x : BitVec m) (z : BitVec r) :
    lowBits m r (glue x z) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [getLsbD_lowBits _ j hj, getLsbD_glue_low _ _ j hj]

theorem highBits_glue {m r : ℕ} (x : BitVec m) (z : BitVec r) :
    highBits m r (glue x z) = z := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [getLsbD_highBits _ j hj, getLsbD_glue_high _ _ j hj]

/-- The exact `(m + r)`-qubit reversible oracle unitary `U_f : |x, z⟩ ↦ |x, z ⊕ f(x)⟩`. -/
@[expose] noncomputable def oracleUnitary {m r : ℕ} (f : BitVec m → BitVec r) :
    Matrix (BitVec (m + r)) (BitVec (m + r)) ℂ :=
  funMatrix fun v => glue (lowBits m r v) (highBits m r v ^^^ f (lowBits m r v))

theorem oracleUnitary_mulVec {m r : ℕ} (f : BitVec m → BitVec r) (ψ : Ket (m + r))
    (x : BitVec m) (z : BitVec r) :
    (oracleUnitary f *ᵥ ψ) (glue x z) = ψ (glue x (z ^^^ f x)) := by
  simp only [oracleUnitary, funMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (glue x (z ^^^ f x))]
  · simp [lowBits_glue, highBits_glue, BitVec.xor_assoc]
  · intro v _ hv
    rw [if_neg]
    · simp
    · intro heq
      apply hv
      have hlow : lowBits m r v = x := by
        have := congrArg (lowBits m r) heq
        simpa [lowBits_glue] using this.symm
      have hhigh : highBits m r v ^^^ f (lowBits m r v) = z := by
        have := congrArg (highBits m r) heq
        simpa [highBits_glue] using this.symm
      rw [hlow] at hhigh
      have hz : highBits m r v = z ^^^ f x := by
        have := congrArg (· ^^^ f x) hhigh
        simpa [BitVec.xor_assoc] using this
      rw [← glue_low_high v, hlow, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## 3. Exact `H^⊗m → U_f → H^⊗m` Marginal Born-Rule Theorem -/

/-- Exact amplitude of `(H^⊗m · U_f · H^⊗m) |0^(m+r)⟩` at `|y, z⟩`:
`(1 / 2^m) * ∑_{x : f x = z} (-1)^(⟨y, x⟩)`. -/
theorem hadamard_oracle_hadamard_entry {m r : ℕ} (f : BitVec m → BitVec r)
    (y : BitVec m) (z : BitVec r) :
    ((unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)) *
      (oracleUnitary f *
        unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)))) *ᵥ
      Ket.zero (m + r)) (glue y z) =
    ((2 : ℂ) ^ m)⁻¹ * ∑ x : BitVec m, if f x = z then phaseSign (bitInner y x) else 0 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hadamardLayer_mulVec m (Nat.le_add_right m r)]
  have hstep1 : ∀ (x : BitVec m) (z' : BitVec r),
      (unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)) *ᵥ Ket.zero (m + r)) (glue x z') =
        if z' = 0#r then ((√2 : ℂ)⁻¹) ^ m else 0 := by
    intro x z'
    rw [hadamardLayer_mulVec m (Nat.le_add_right m r)]
    by_cases hz' : z' = 0#r
    · subst hz'
      rw [if_pos rfl]
      have hsum : (∑ u : BitVec (m + r),
          if (∀ j, m ≤ j → u.getLsbD j = (glue x (0#r)).getLsbD j) then
            phaseSign (bitInnerBelow (glue x (0#r)) u m) * Ket.zero (m + r) u
          else 0) = 1 := by
        rw [Finset.sum_eq_single (0#(m + r))]
        · have hag : ∀ j, m ≤ j → (0#(m + r)).getLsbD j = (glue x (0#r)).getLsbD j := by
            intro j hj
            by_cases hmr : j < m + r
            · have hsub : j = m + (j - m) := by omega
              rw [hsub, getLsbD_glue_high x (0#r) (j - m) (by omega)]
              simp
            · rw [BitVec.getLsbD_of_ge (0#(m + r)) j (by omega),
                  BitVec.getLsbD_of_ge (glue x (0#r)) j (by omega)]
          have h0 : bitInnerBelow (glue x (0#r)) (0#(m + r)) m = false := by
            suffices ∀ k, bitInnerBelow (glue x (0#r)) (0#(m + r)) k = false from this m
            intro k; induction k with
            | zero => rfl
            | succ k ih => simp [bitInnerBelow, ih]
          rw [if_pos hag, h0]
          simp [Ket.zero]
        · intro u _ hu; simp [Ket.zero, hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, mul_one]
    · rw [if_neg hz']
      have hsum : (∑ u : BitVec (m + r),
          if (∀ j, m ≤ j → u.getLsbD j = (glue x z').getLsbD j) then
            phaseSign (bitInnerBelow (glue x z') u m) * Ket.zero (m + r) u
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu : u = 0#(m + r)
        · subst hu
          rw [if_neg]
          intro hag
          apply hz'
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          have h1 := hag (m + j) (Nat.le_add_right m j)
          rw [getLsbD_glue_high x z' j hj] at h1
          simpa using h1.symm
        · simp [Ket.zero, hu]
      rw [hsum, mul_zero]
  have hsum_eq : (∑ u : BitVec (m + r),
      if (∀ j, m ≤ j → u.getLsbD j = (glue y z).getLsbD j) then
        phaseSign (bitInnerBelow (glue y z) u m) *
          (oracleUnitary f *ᵥ (unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)) *ᵥ
            Ket.zero (m + r))) u
      else 0) =
      ((√2 : ℂ)⁻¹) ^ m * ∑ x : BitVec m, if f x = z then phaseSign (bitInner y x) else 0 := by
    rw [Finset.mul_sum]
    have hbij : (∑ u : BitVec (m + r),
        if (∀ j, m ≤ j → u.getLsbD j = (glue y z).getLsbD j) then
          phaseSign (bitInnerBelow (glue y z) u m) *
            (oracleUnitary f *ᵥ (unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)) *ᵥ
              Ket.zero (m + r))) u
        else 0) =
        ∑ p : BitVec m × BitVec r,
          if (∀ j, m ≤ j → (glue p.1 p.2).getLsbD j = (glue y z).getLsbD j) then
            phaseSign (bitInnerBelow (glue y z) (glue p.1 p.2) m) *
              (oracleUnitary f *ᵥ (unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)) *ᵥ
                Ket.zero (m + r))) (glue p.1 p.2)
          else 0 := by
      refine (Equiv.sum_comp
        { toFun := fun p : BitVec m × BitVec r => glue p.1 p.2
          invFun := fun u => (lowBits m r u, highBits m r u)
          left_inv := fun p => Prod.ext (lowBits_glue p.1 p.2) (highBits_glue p.1 p.2)
          right_inv := fun u => glue_low_high u } _).symm
    rw [hbij, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single z]
    · have hag : ∀ j, m ≤ j → (glue x z).getLsbD j = (glue y z).getLsbD j := by
        intro j hj
        by_cases hmr : j < m + r
        · have hsub : j = m + (j - m) := by omega
          rw [hsub, getLsbD_glue_high x z (j - m) (by omega), getLsbD_glue_high y z (j - m) (by omega)]
        · rw [BitVec.getLsbD_of_ge (glue x z) j (by omega), BitVec.getLsbD_of_ge (glue y z) j (by omega)]
      have hbi : bitInnerBelow (glue y z) (glue x z) m = bitInner y x := by
        unfold bitInner
        suffices ∀ k ≤ m, bitInnerBelow (glue y z) (glue x z) k = bitInnerBelow y x k from this m le_rfl
        intro k hk; induction k with
        | zero => rfl
        | succ k ih =>
          simp only [bitInnerBelow, ih (by omega), getLsbD_glue_low y z k (by omega),
            getLsbD_glue_low x z k (by omega)]
      rw [if_pos hag, hbi, oracleUnitary_mulVec, hstep1 x (z ^^^ f x)]
      have hiff : z ^^^ f x = 0#r ↔ f x = z := by
        constructor
        · intro h
          have := congrArg (z ^^^ ·) h
          simpa [← BitVec.xor_assoc] using this
        · intro h; subst h; simp
      split_ifs with h1 h2 h2
      · ring
      · exact absurd (hiff.1 h1) h2
      · exact absurd (hiff.2 h2) h1
      · simp
    · intro z' _ hz'
      rw [if_neg]
      intro hag
      apply hz'
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have h1 := hag (m + j) (Nat.le_add_right m j)
      rw [getLsbD_glue_high x z' j hj, getLsbD_glue_high y z j hj] at h1
      exact h1
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_eq, ← mul_assoc, ← mul_pow]
  congr 1
  have hsq : ((√2 : ℂ)⁻¹) * ((√2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hsq, inv_pow]

/-- **Exact Marginal Born-Rule Probability for Black-Box Abelian HSP (`H^⊗m → U_f → H^⊗m`)**:
For any `IsXorSubgroup H ⊆ BitVec m` and any `H`-periodic oracle `f : BitVec m → BitVec r`
(`∀ x₁ x₂, f x₁ = f x₂ ↔ x₁ ^^^ x₂ ∈ H`), the marginal probability of measuring `y : BitVec m`
on the low `m` qubits (summed over all `z : BitVec r` on the high `r` qubits) is:
`if y ∈ xorOrth H then (H.card : ℝ) / 2^m else 0`! -/
theorem hadamard_oracle_hadamard_marginal {m r : ℕ}
    {H : Finset (BitVec m)} (hH : IsXorSubgroup H)
    (f : BitVec m → BitVec r)
    (hper : ∀ x₁ x₂ : BitVec m, f x₁ = f x₂ ↔ x₁ ^^^ x₂ ∈ H)
    (y : BitVec m) :
    (∑ z : BitVec r,
      ‖((unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)) *
        (oracleUnitary f *
          unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)))) *ᵥ
        Ket.zero (m + r)) (glue y z)‖ ^ 2) =
      if y ∈ xorOrth H then (H.card : ℝ) / (2 : ℝ) ^ m else 0 := by
  simp_rw [hadamard_oracle_hadamard_entry]
  have hnorm2m : ‖((2 : ℂ) ^ m)⁻¹‖ ^ 2 = ((2 : ℝ) ^ m)⁻¹ ^ 2 := by
    rw [norm_inv, norm_pow, Complex.norm_ofNat]
  by_cases hy : y ∈ xorOrth H
  · rw [if_pos hy]
    have horth : ∀ h ∈ H, bitInner y h = false := (Finset.mem_filter.1 hy).2
    have hfiber : ∀ z : BitVec r,
        ‖((2 : ℂ) ^ m)⁻¹ * ∑ x : BitVec m, if f x = z then phaseSign (bitInner y x) else 0‖ ^ 2 =
        ((2 : ℝ) ^ m)⁻¹ ^ 2 * ((Finset.univ.filter fun x : BitVec m => f x = z).card : ℝ) ^ 2 := by
      intro z
      rw [norm_mul, mul_pow, hnorm2m]
      congr 1
      by_cases hempty : (Finset.univ.filter fun x : BitVec m => f x = z).Nonempty
      · obtain ⟨c, hc⟩ := hempty
        have hfc : f c = z := (Finset.mem_filter.1 hc).2
        have hsum : (∑ x : BitVec m, if f x = z then phaseSign (bitInner y x) else 0) =
            ((Finset.univ.filter fun x : BitVec m => f x = z).card : ℂ) * phaseSign (bitInner y c) := by
          rw [← Finset.sum_filter]
          have hconst : ∀ x ∈ Finset.univ.filter (fun x : BitVec m => f x = z),
              phaseSign (bitInner y x) = phaseSign (bitInner y c) := by
            intro x hx
            have hfx : f x = f c := ((Finset.mem_filter.1 hx).2).trans hfc.symm
            have hmem : x ^^^ c ∈ H := (hper x c).1 hfx
            have hx' : x = (x ^^^ c) ^^^ c := by simp [BitVec.xor_assoc]
            conv_lhs => rw [hx']
            rw [bitInner_xor_right, horth (x ^^^ c) hmem, Bool.false_xor]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        rw [hsum, norm_mul, mul_pow, Complex.norm_natCast]
        have hph : ‖phaseSign (bitInner y c)‖ = 1 := by
          cases bitInner y c <;> simp [phaseSign]
        rw [hph]; ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hzero : (∑ x : BitVec m, if f x = z then phaseSign (bitInner y x) else 0) = 0 := by
          rw [← Finset.sum_filter, hempty]; simp
        rw [hzero, hempty]; simp
    simp_rw [hfiber, ← Finset.mul_sum]
    have hcard_fiber : ∀ z : BitVec r,
        ((Finset.univ.filter fun x : BitVec m => f x = z).card : ℝ) ^ 2 =
        (H.card : ℝ) * ((Finset.univ.filter fun x : BitVec m => f x = z).card : ℝ) := by
      intro z
      by_cases hempty : (Finset.univ.filter fun x : BitVec m => f x = z).Nonempty
      · obtain ⟨c, hc⟩ := hempty
        have hfc : f c = z := (Finset.mem_filter.1 hc).2
        have hcard : (Finset.univ.filter fun x : BitVec m => f x = z).card = H.card := by
          refine Finset.card_bij (fun x _ => x ^^^ c) ?_ ?_ ?_
          · intro x hx
            exact (hper x c).1 (((Finset.mem_filter.1 hx).2).trans hfc.symm)
          · intro a _ b _ hab
            have := congrArg (· ^^^ c) hab
            simpa [BitVec.xor_assoc] using this
          · intro h hh
            refine ⟨h ^^^ c, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp [BitVec.xor_assoc]⟩
            exact ((hper (h ^^^ c) c).2 (by simpa [BitVec.xor_assoc] using hh)).trans hfc
        rw [hcard]; ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty]; simp
    simp_rw [hcard_fiber, ← Finset.mul_sum]
    have htot : (∑ z : BitVec r, ((Finset.univ.filter fun x : BitVec m => f x = z).card : ℝ)) =
        (2 : ℝ) ^ m := by
      have hnat : (∑ z : BitVec r, (Finset.univ.filter fun x : BitVec m => f x = z).card) =
          Fintype.card (BitVec m) := by
        rw [← Finset.card_biUnion]
        · have huniv : Finset.univ.biUnion (fun z : BitVec r => Finset.univ.filter fun x : BitVec m => f x = z) =
              Finset.univ := by
            ext x; simp
          rw [huniv, Finset.card_univ]
        · intro z₁ _ z₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          exact hne (((Finset.mem_filter.1 hx₁).2).symm.trans (Finset.mem_filter.1 hx₂).2)
      have hcard_bv : Fintype.card (BitVec m) = 2 ^ m := by
        rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]
      rw [← Nat.cast_sum, hnat, hcard_bv]; push_cast; rfl
    rw [htot]
    have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h2m_ne]
  · rw [if_neg hy]
    have hnot : ¬(∀ h ∈ H, bitInner y h = false) := fun h =>
      hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    push_neg at hnot
    obtain ⟨h, hh, htrue⟩ := hnot
    have htb : bitInner y h = true := by cases hb : bitInner y h <;> simp_all
    refine Finset.sum_eq_zero fun z _ => ?_
    have hzero : (∑ x : BitVec m, if f x = z then phaseSign (bitInner y x) else 0) = 0 := by
      let S := ∑ x : BitVec m, if f x = z then phaseSign (bitInner y x) else 0
      have hS : S = -S := by
        calc
          S = ∑ x : BitVec m, if f (x ^^^ h) = z then phaseSign (bitInner y (x ^^^ h)) else 0 := by
            refine (Equiv.sum_comp (Equiv.ofBijective (fun x : BitVec m => x ^^^ h)
              ⟨fun a b hab => by
                have := congrArg (· ^^^ h) hab
                simpa [BitVec.xor_assoc] using this,
               fun b => ⟨b ^^^ h, by simp [BitVec.xor_assoc]⟩⟩) _).symm
          _ = ∑ x : BitVec m, -(if f x = z then phaseSign (bitInner y x) else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hf_eq : f (x ^^^ h) = f x := (hper (x ^^^ h) x).2 (by
              have : (x ^^^ h) ^^^ x = h := by
                rw [BitVec.xor_comm (x ^^^ h) x, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
              rw [this]; exact hh)
            rw [hf_eq, bitInner_xor_right, phaseSign_xor, htb, phaseSign_true]
            split_ifs <;> ring
          _ = -S := by rw [Finset.sum_neg_distrib]
      have h2 : (2 : ℂ) * S = 0 := by
        calc (2 : ℂ) * S = S + S := by ring
          _ = S + (-S) := by conv_rhs => rw [← hS]
          _ = 0 := by ring
      exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
    rw [hzero, mul_zero, norm_zero, zero_pow (by norm_num)]

/-- **Complete Black-Box Abelian-HSP `Crypto.Lang.Stmt` Born-Rule Theorem**:
For ANY `H`-periodic oracle `f : BitVec m → BitVec r` compiled as `oracle : List (DirectGate (m + r))`
with `unitaryOfGates oracle = oracleUnitary f`, the `0`-persistent-qubit episode
`compileEpisode (m + r) hmr (hadamardLayer (m + r) m ++ oracle ++ hadamardLayer (m + r) m)`
samples `y ∈ xorOrth H` on the low `m` qubits with exact Born-rule distribution `|H| / 2^m`
(and `0` outside `xorOrth H`), with `EpisodicTrace (oracle.length + 2 * m)` and `ancillas = m + r`! -/
theorem val_compileEpisode_oracle_hsp {R : Lang.Ctx} (m r : ℕ) (hmr : 0 < m + r)
    {H : Finset (BitVec m)} (hH : IsXorSubgroup H)
    (f : BitVec m → BitVec r)
    (hper : ∀ x₁ x₂ : BitVec m, f x₁ = f x₂ ↔ x₁ ^^^ x₂ ∈ H)
    (oracle : List (DirectGate (m + r)))
    (horacle : unitaryOfGates oracle = oracleUnitary f)
    (rc : R.Val) (w : Fin (m + r) → Crypto.Word) (g : BitVec m → ℝ) :
    let gs := hadamardLayer (m + r) m (Nat.le_add_right m r) ++ oracle ++
      hadamardLayer (m + r) m (Nat.le_add_right m r)
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((compileEpisode (R := R) (m + r) hmr gs).den rc (w, ())) []).map
      fun res => g (BitVec.ofFnLE fun i : Fin m => decide ((res.1.1 ⟨i.val, by omega⟩ : Crypto.Word) ≠ 0)))
      (Ket.zero 0) =
    ∑ y ∈ xorOrth H, ((H.card : ℝ) / (2 : ℝ) ^ m) * g y := by
  intro gs
  refine (val_compileEpisode (R := R) (m + r) hmr gs rc w
    (fun out => g (BitVec.ofFnLE fun i : Fin m => decide ((out ⟨i.val, by omega⟩ : Crypto.Word) ≠ 0)))).trans ?_
  have hunit : unitaryOfGates gs =
      unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)) *
      (oracleUnitary f *
        unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r))) := by
    simp only [gs, unitaryOfGates_append, horacle, Matrix.mul_assoc]
  rw [hunit]
  have hbij :
      (∑ x : BitVec (m + r),
        ‖((unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)) *
          (oracleUnitary f *
            unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)))) *ᵥ
          Ket.zero (m + r)) x‖ ^ 2 *
          g (BitVec.ofFnLE fun i : Fin m => decide (bitW (x.getLsbD i.val) ≠ 0))) =
      ∑ p : BitVec m × BitVec r,
        ‖((unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)) *
          (oracleUnitary f *
            unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)))) *ᵥ
          Ket.zero (m + r)) (glue p.1 p.2)‖ ^ 2 * g p.1 := by
    refine (Equiv.sum_comp
      { toFun := fun p : BitVec m × BitVec r => glue p.1 p.2
        invFun := fun u => (lowBits m r u, highBits m r u)
        left_inv := fun p => Prod.ext (lowBits_glue p.1 p.2) (highBits_glue p.1 p.2)
        right_inv := fun u => glue_low_high u } _).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 2
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    change (Crypto.toBV fun i : Fin m => decide (bitW ((glue p.1 p.2).getLsbD i.val) ≠ 0)).getLsbD j =
      p.1.getLsbD j
    rw [Crypto.getLsbD_toBV, dif_pos hj, getLsbD_glue_low p.1 p.2 j hj]
    cases p.1.getLsbD j <;> simp [bitW]
  rw [hbij, Fintype.sum_prod_type]
  have hfactor : ∀ y : BitVec m,
      (∑ z : BitVec r,
        ‖((unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)) *
          (oracleUnitary f *
            unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)))) *ᵥ
          Ket.zero (m + r)) (glue y z)‖ ^ 2 * g y) =
      if y ∈ xorOrth H then ((H.card : ℝ) / (2 : ℝ) ^ m) * g y else 0 := by
    intro y
    rw [← Finset.sum_mul, hadamard_oracle_hadamard_marginal hH f hper y]
    split_ifs <;> simp
  simp_rw [hfactor, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun y : BitVec m => y ∈ xorOrth H) = xorOrth H := by
    ext y; simp
  rw [hfilt]

end QL.MLKEMn256
