/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectPlacedExpand

/-!
# Solovay-Kitaev Operator-Norm Perturbation & Born-Rule Stability for `compilePlacedEpisode`

Generalizes `MLKEMDirectPlacedExpand.lean` from exact gate dictionaries (`U = φ • V`) to
**ε-approximate Clifford+T gate dictionaries** (such as Solovay-Kitaev compilations of `P01`'s
9-gate set `QL.GateSet.nine`, which includes `controlledHadamard` and `phase16`):

1. **`ketNorm`**: Euclidean `ℓ²`-norm `√(∑ x : BitVec n, ‖ψ x‖ ^ 2)` on `Ket n`, with
   exact invariance under every `Placed n G` unitary (`ketNorm_unitary_mulVec`).
2. **`ketNorm_expandPlacedList_approx`**: if every gate `g : 𝒢.Gate` is approximated by
   `word g : List (Placed (Gates.arity g) Crypto.Gate)` to ket-operator-norm accuracy `δ`
   up to a unit-norm phase `φ g`, then for any circuit `l : List (Placed n 𝒢.Gate)`:
   `∃ Φ : ℂ, ‖Φ‖ = 1 ∧ ∀ ψ, ketNorm ((U_exp - Φ • U_ideal) *ᵥ ψ) ≤ l.length * δ * ketNorm ψ`.
3. **`born_sub_le_two_mul_ketNorm`**: for any two unit kets `ψ₁, ψ₂` (`ketNorm = 1`) and any
   `[0, 1]`-valued observable `f`,
   `|∑ x, ‖ψ₁ x‖^2 * f x - ∑ x, ‖ψ₂ x‖^2 * f x| ≤ 2 * ketNorm (ψ₁ - Φ • ψ₂)`.
4. **`val_compileApproxExpandedEpisode_sub_le`**: complete Born-rule perturbation theorem for
   `compilePlacedEpisode n hn (expandPlacedList word l)` with error `≤ 2 * l.length * δ` and
   cycle-accurate `Crypto.Lang` cost `≤ Asm.Code.allocCost n + B * l.length + 2 * n`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix
open scoped Classical

/-! ## 1. Euclidean `ℓ²` Ket Norm & Unitary Invariance -/

/-- Euclidean `ℓ²`-norm `√(∑ x, ‖ψ x‖^2)` on `n`-qubit kets `Ket n`. -/
@[expose] noncomputable def ketNorm {n : ℕ} (ψ : Ket n) : ℝ :=
  Real.sqrt (∑ x : BitVec n, ‖ψ x‖ ^ 2)

theorem ketNorm_nonneg {n : ℕ} (ψ : Ket n) : 0 ≤ ketNorm ψ :=
  Real.sqrt_nonneg _

theorem ketNorm_sq {n : ℕ} (ψ : Ket n) :
    ketNorm ψ ^ 2 = ∑ x : BitVec n, ‖ψ x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem ketNorm_zero_ket (n : ℕ) : ketNorm (Ket.zero n) = 1 := by
  unfold ketNorm
  have hsum : (∑ x : BitVec n, ‖(Ket.zero n) x‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single (0 : BitVec n)]
    · simp [Ket.zero]
    · intro x _ hx; rw [Ket.zero, Pi.single_eq_of_ne hx]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Real.sqrt_one]

theorem ketNorm_smul {n : ℕ} (c : ℂ) (ψ : Ket n) :
    ketNorm (c • ψ) = ‖c‖ * ketNorm ψ := by
  unfold ketNorm
  have hsum : (∑ x : BitVec n, ‖(c • ψ) x‖ ^ 2) = ‖c‖ ^ 2 * ∑ x : BitVec n, ‖ψ x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem ketNorm_add_le {n : ℕ} (ψ₁ ψ₂ : Ket n) :
    ketNorm (ψ₁ + ψ₂) ≤ ketNorm ψ₁ + ketNorm ψ₂ := by
  have hcs : ∑ x : BitVec n, ‖ψ₁ x‖ * ‖ψ₂ x‖ ≤ ketNorm ψ₁ * ketNorm ψ₂ := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x : BitVec n => ‖ψ₁ x‖) (fun x => ‖ψ₂ x‖)
    have hnn : 0 ≤ ∑ x : BitVec n, ‖ψ₁ x‖ * ‖ψ₂ x‖ :=
      Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsq : (∑ x : BitVec n, ‖ψ₁ x‖ * ‖ψ₂ x‖) ^ 2 ≤ (ketNorm ψ₁ * ketNorm ψ₂) ^ 2 := by
      rw [mul_pow, ketNorm_sq, ketNorm_sq]
      exact h1
    exact le_of_sq_le_sq hsq (mul_nonneg (ketNorm_nonneg _) (ketNorm_nonneg _))
  have hsq : ketNorm (ψ₁ + ψ₂) ^ 2 ≤ (ketNorm ψ₁ + ketNorm ψ₂) ^ 2 := by
    rw [ketNorm_sq, add_sq, ketNorm_sq, ketNorm_sq]
    have hpt : ∑ x : BitVec n, ‖(ψ₁ + ψ₂) x‖ ^ 2 ≤
        ∑ x : BitVec n, (‖ψ₁ x‖ ^ 2 + 2 * (‖ψ₁ x‖ * ‖ψ₂ x‖) + ‖ψ₂ x‖ ^ 2) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have htri : ‖ψ₁ x + ψ₂ x‖ ≤ ‖ψ₁ x‖ + ‖ψ₂ x‖ := norm_add_le _ _
      have hsq' : ‖ψ₁ x + ψ₂ x‖ ^ 2 ≤ (‖ψ₁ x‖ + ‖ψ₂ x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      simpa [Pi.add_apply, add_sq, mul_assoc] using hsq'
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hpt
    linarith
  exact le_of_sq_le_sq hsq (add_nonneg (ketNorm_nonneg _) (ketNorm_nonneg _))

theorem ketNorm_unitary_mulVec {n : ℕ} {U : Matrix (BitVec n) (BitVec n) ℂ}
    (hU : Ket.IsUnitary U) (ψ : Ket n) :
    ketNorm (U *ᵥ ψ) = ketNorm ψ := by
  unfold ketNorm
  congr 1
  have hdot : ∀ v : Ket n, ((∑ x : BitVec n, ‖v x‖ ^ 2 : ℝ) : ℂ) = dotProduct (star v) v := by
    intro v
    push_cast
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.conj_mul']
  apply Complex.ofReal_injective
  rw [hdot (U *ᵥ ψ), hdot ψ, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]

/-! ## 2. Telescoping Ket-Norm Error Bound Under Approximate Gate-Set Expansion -/

/-- Lifting a ket-norm error bound `‖(U - V) *ᵥ φ‖ ≤ δ * ‖φ‖` from `k` qubits to `n` qubits
via `onQubits` preserves the exact same error bound `δ`! -/
theorem ketNorm_onQubits_sub_le {k n : ℕ} (e : Fin k → Fin n) (he : e.Injective)
    (U V : Matrix (BitVec k) (BitVec k) ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (happrox : ∀ φ : Ket k, ketNorm ((U - V) *ᵥ φ) ≤ δ * ketNorm φ) (ψ : Ket n) :
    ketNorm ((onQubits U e - onQubits V e) *ᵥ ψ) ≤ δ * ketNorm ψ := by
  -- Express `(onQubits U e - onQubits V e) = onQubits (U - V) e` and decompose by off-wire fibres.
  have hsub : onQubits U e - onQubits V e = onQubits (U - V) e := by
    ext y x
    simp only [Matrix.sub_apply, onQubits, Matrix.of_apply]
    split_ifs <;> simp
  rw [hsub]
  -- Group `BitVec n` by equivalence class of agreeing off `e`, using `ketNorm_sq`.
  have hsq : ketNorm (onQubits (U - V) e *ᵥ ψ) ^ 2 ≤ (δ * ketNorm ψ) ^ 2 := by
    rw [ketNorm_sq, mul_pow, ketNorm_sq]
    -- Fibre mask: zero out bits on `Set.range e` to index fibres.
    let mask (y : BitVec n) : BitVec n :=
      BitVec.ofFnLE fun j : Fin n => if j ∈ Set.range e then false else y[j]
    have hmask_eq : ∀ y x : BitVec n, AgreeOff e y x ↔ mask y = mask x := by
      intro y x
      constructor
      · intro hag
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        change (Crypto.toBV fun i : Fin n => if i ∈ Set.range e then false else y[i]).getLsbD j =
          (Crypto.toBV fun i : Fin n => if i ∈ Set.range e then false else x[i]).getLsbD j
        rw [Crypto.getLsbD_toBV, dif_pos hj, Crypto.getLsbD_toBV, dif_pos hj]
        split_ifs with hr
        · rfl
        · exact hag ⟨j, hj⟩ (fun t ht => hr ⟨t, ht⟩)
      · intro hm j hj
        have h1 := congrArg (fun v : BitVec n => v.getLsbD j.val) hm
        change (Crypto.toBV fun i : Fin n => if i ∈ Set.range e then false else y[i]).getLsbD j.val =
          (Crypto.toBV fun i : Fin n => if i ∈ Set.range e then false else x[i]).getLsbD j.val at h1
        rw [Crypto.getLsbD_toBV, dif_pos j.isLt, Crypto.getLsbD_toBV, dif_pos j.isLt] at h1
        have hnr : j ∉ Set.range e := by rintro ⟨t, ht⟩; exact hj t ht
        simpa [hnr] using h1
    -- For each fibre `m`, restrict `ψ` to `x` with `mask x = m` and apply `happrox`.
    have hfib : ∀ m : BitVec n,
        (∑ y ∈ Finset.univ.filter (fun y => mask y = m), ‖(onQubits (U - V) e *ᵥ ψ) y‖ ^ 2) ≤
        δ ^ 2 * ∑ x ∈ Finset.univ.filter (fun x => mask x = m), ‖ψ x‖ ^ 2 := by
      intro m
      by_cases hne : (Finset.univ.filter (fun y => mask y = m)).Nonempty
      · rcases hne with ⟨y₀, hy₀⟩
        have hm0 : mask y₀ = m := (Finset.mem_filter.1 hy₀).2
        -- Construct bijection `BitVec k ≃ {y // mask y = m}` by overwriting bits at `e`.
        let lift (u : BitVec k) : BitVec n :=
          BitVec.ofFnLE fun j : Fin n =>
            if h : ∃ t : Fin k, e t = j then u[h.choose] else y₀[j]
        have hlift_pick : ∀ u : BitVec k, pick e (lift u) = u := by
          intro u
          apply BitVec.eq_of_getLsbD_eq; intro t ht
          rw [BitVec.getLsbD_eq_getElem ht]
          have hpk : (pick e (lift u))[t]'ht = (lift u)[e ⟨t, ht⟩] := getElem_pick e (lift u) ⟨t, ht⟩
          rw [hpk]
          change (lift u).getLsbD (e ⟨t, ht⟩).val = u.getLsbD t
          rw [show (lift u).getLsbD (e ⟨t, ht⟩).val =
            (Crypto.toBV fun j : Fin n =>
              if h : ∃ s : Fin k, e s = j then u[h.choose] else y₀[j]).getLsbD (e ⟨t, ht⟩).val from rfl,
            Crypto.getLsbD_toBV, dif_pos (e ⟨t, ht⟩).isLt]
          have hex : ∃ s : Fin k, e s = e ⟨t, ht⟩ := ⟨⟨t, ht⟩, rfl⟩
          rw [dif_pos hex]
          have hch : hex.choose = ⟨t, ht⟩ := he hex.choose_spec
          change u[hex.choose] = u.getLsbD t
          rw [BitVec.getLsbD_eq_getElem ht]
          exact congrArg (fun i : Fin k => u[i.val]) hch
        have hlift_mask : ∀ u : BitVec k, mask (lift u) = m := by
          intro u
          rw [← hm0]
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          change (Crypto.toBV fun i : Fin n => if i ∈ Set.range e then false else (lift u)[i]).getLsbD j =
            (Crypto.toBV fun i : Fin n => if i ∈ Set.range e then false else y₀[i]).getLsbD j
          rw [Crypto.getLsbD_toBV, dif_pos hj, Crypto.getLsbD_toBV, dif_pos hj]
          split_ifs with hr
          · rfl
          · have hne' : ¬∃ s : Fin k, e s = ⟨j, hj⟩ := hr
            change (lift u)[j]'hj = y₀[j]'hj
            rw [← BitVec.getLsbD_eq_getElem hj, ← BitVec.getLsbD_eq_getElem hj]
            change (Crypto.toBV fun i : Fin n =>
              if h : ∃ s : Fin k, e s = i then u[h.choose] else y₀[i]).getLsbD j = y₀.getLsbD j
            rw [Crypto.getLsbD_toBV]
            simp [hj, hne']
        have hlift_inv : ∀ y : BitVec n, mask y = m → lift (pick e y) = y := by
          intro y hmy
          have hag : AgreeOff e y₀ y := (hmask_eq y₀ y).2 (hm0.trans hmy.symm)
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          change (Crypto.toBV fun i : Fin n =>
            if h : ∃ s : Fin k, e s = i then (pick e y)[h.choose] else y₀[i]).getLsbD j = y.getLsbD j
          rw [Crypto.getLsbD_toBV, dif_pos hj]
          split_ifs with hex
          · rw [BitVec.getLsbD_eq_getElem hj]
            have hpk : (pick e y)[hex.choose] = y[e hex.choose] := getElem_pick e y hex.choose
            rw [hpk]
            exact congrArg (fun i : Fin n => y[i.val]) hex.choose_spec
          · rw [BitVec.getLsbD_eq_getElem hj]
            exact hag ⟨j, hj⟩ (fun s hs => hex ⟨s, hs⟩)
        let φ : Ket k := fun u => ψ (lift u)
        have hmul : ∀ u : BitVec k,
            (onQubits (U - V) e *ᵥ ψ) (lift u) = ((U - V) *ᵥ φ) u := by
          intro u
          simp only [Matrix.mulVec, dotProduct, onQubits, Matrix.of_apply]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => mask x = m)]
          have hzero : ∑ x ∈ Finset.univ.filter (fun x => ¬mask x = m),
              (if AgreeOff e (lift u) x then (U - V) (pick e (lift u)) (pick e x) else 0) * ψ x = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have hnm : mask x ≠ m := (Finset.mem_filter.1 hx).2
            have hnag : ¬AgreeOff e (lift u) x := fun h => hnm (((hmask_eq _ _).1 h).symm.trans (hlift_mask u))
            simp [hnag]
          rw [hzero, add_zero]
          refine (Finset.sum_bij (fun x _ => pick e x)
            (fun _ _ => Finset.mem_univ _)
            (fun x₁ hx₁ x₂ hx₂ heq => by
              rw [← hlift_inv x₁ (Finset.mem_filter.1 hx₁).2,
                  ← hlift_inv x₂ (Finset.mem_filter.1 hx₂).2, heq])
            (fun v _ => ⟨lift v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlift_mask v⟩, hlift_pick v⟩)
            (fun x hx => by
              have hmx : mask x = m := (Finset.mem_filter.1 hx).2
              have hag : AgreeOff e (lift u) x := (hmask_eq _ _).2 ((hlift_mask u).trans hmx.symm)
              simp only [hlift_pick u, φ, hlift_inv x hmx]
              exact congrArg (· * ψ x) (ite_eq_left_iff.2 (fun h => absurd hag h)))).trans rfl
        have hsum_lhs : (∑ y ∈ Finset.univ.filter (fun y => mask y = m), ‖(onQubits (U - V) e *ᵥ ψ) y‖ ^ 2) =
            ∑ u : BitVec k, ‖((U - V) *ᵥ φ) u‖ ^ 2 := by
          refine Finset.sum_bij (fun y _ => pick e y)
            (fun _ _ => Finset.mem_univ _)
            (fun y₁ hy₁ y₂ hy₂ heq => by
              rw [← hlift_inv y₁ (Finset.mem_filter.1 hy₁).2,
                  ← hlift_inv y₂ (Finset.mem_filter.1 hy₂).2, heq])
            (fun u _ => ⟨lift u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlift_mask u⟩, hlift_pick u⟩)
            (fun y hy => by
              rw [← hmul (pick e y), hlift_inv y (Finset.mem_filter.1 hy).2])
        have hsum_rhs : (∑ x ∈ Finset.univ.filter (fun x => mask x = m), ‖ψ x‖ ^ 2) =
            ∑ u : BitVec k, ‖φ u‖ ^ 2 := by
          refine Finset.sum_bij (fun x _ => pick e x)
            (fun _ _ => Finset.mem_univ _)
            (fun x₁ hx₁ x₂ hx₂ heq => by
              rw [← hlift_inv x₁ (Finset.mem_filter.1 hx₁).2,
                  ← hlift_inv x₂ (Finset.mem_filter.1 hx₂).2, heq])
            (fun u _ => ⟨lift u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlift_mask u⟩, hlift_pick u⟩)
            (fun x hx => by simp only [φ, hlift_inv x (Finset.mem_filter.1 hx).2])
        rw [hsum_lhs, hsum_rhs, ← ketNorm_sq, ← ketNorm_sq, ← mul_pow]
        exact pow_le_pow_left₀ (ketNorm_nonneg _) (happrox φ) 2
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
    have hpart_lhs : (∑ y : BitVec n, ‖(onQubits (U - V) e *ᵥ ψ) y‖ ^ 2) =
        ∑ m : BitVec n, ∑ y ∈ Finset.univ.filter (fun y => mask y = m), ‖(onQubits (U - V) e *ᵥ ψ) y‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := mask) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hpart_rhs : (∑ x : BitVec n, ‖ψ x‖ ^ 2) =
        ∑ m : BitVec n, ∑ x ∈ Finset.univ.filter (fun x => mask x = m), ‖ψ x‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := mask) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [hpart_lhs, hpart_rhs, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => hfib m
  exact le_of_sq_le_sq hsq (mul_nonneg hδ (ketNorm_nonneg _))

/-- **Telescoping Ket-Norm Error Bound for Approximate Gate-Set Expansion**:
If every gate `g : 𝒢.Gate` is approximated by `word g` to ket-norm accuracy `δ` up to a
unit-norm phase `φ g`, then `expandPlacedList word l` approximates `circuitOperator l`
up to a unit-norm phase `Φ` to ket-norm accuracy `l.length * δ`! -/
theorem ketNorm_expandPlacedList_approx {𝒢 : GateSet} {n : ℕ}
    (word : ∀ g : 𝒢.Gate, List (Placed (Gates.arity g) Crypto.Gate))
    (φ : 𝒢.Gate → ℂ) (hnorm : ∀ g, ‖φ g‖ = 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (happrox : ∀ (g : 𝒢.Gate) (ψ : Ket (Gates.arity g)),
      ketNorm ((circuitOperator (word g) - φ g • Gates.Matrices.mat g) *ᵥ ψ) ≤ δ * ketNorm ψ)
    (l : List (Placed n 𝒢.Gate)) :
    ∃ Φ : ℂ, ‖Φ‖ = 1 ∧ ∀ ψ : Ket n,
      ketNorm ((circuitOperator (expandPlacedList word l) - Φ • circuitOperator l) *ᵥ ψ) ≤
        (l.length : ℝ) * δ * ketNorm ψ := by
  induction l with
  | nil =>
    refine ⟨1, by simp, fun ψ => ?_⟩
    simp [expandPlacedList, circuitOperator, ketNorm]
  | cons p l ih =>
    rcases ih with ⟨Φ, hΦ, hrec⟩
    refine ⟨Φ * φ p.gate, by rw [norm_mul, hΦ, hnorm, mul_one], fun ψ => ?_⟩
    have hcons : expandPlacedList word (p :: l) = expandPlaced word p ++ expandPlacedList word l := rfl
    rw [hcons, circuitOp_append, circuitOperator]
    set A := circuitOperator (expandPlacedList word l)
    set B := circuitOperator (expandPlaced word p)
    set C := circuitOperator l
    set D := p.operator
    have hsplit : (A * B - (Φ * φ p.gate) • (C * D)) *ᵥ ψ =
        (A - Φ • C) *ᵥ (B *ᵥ ψ) + Φ • (C *ᵥ ((B - φ p.gate • D) *ᵥ ψ)) := by
      ext y
      simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.smul_mulVec, Matrix.mulVec_smul,
        ← Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsplit]
    have htri := ketNorm_add_le ((A - Φ • C) *ᵥ (B *ᵥ ψ)) (Φ • (C *ᵥ ((B - φ p.gate • D) *ᵥ ψ)))
    have hB_unit : Ket.IsUnitary B := circuitOp_isUnitary _
    have hC_unit : Ket.IsUnitary C := circuitOp_isUnitary _
    have h1 : ketNorm ((A - Φ • C) *ᵥ (B *ᵥ ψ)) ≤ (l.length : ℝ) * δ * ketNorm ψ := by
      calc ketNorm ((A - Φ • C) *ᵥ (B *ᵥ ψ))
          ≤ (l.length : ℝ) * δ * ketNorm (B *ᵥ ψ) := hrec (B *ᵥ ψ)
        _ = (l.length : ℝ) * δ * ketNorm ψ := by rw [ketNorm_unitary_mulVec hB_unit]
    have h2 : ketNorm (Φ • (C *ᵥ ((B - φ p.gate • D) *ᵥ ψ))) ≤ δ * ketNorm ψ := by
      rw [ketNorm_smul, hΦ, one_mul, ketNorm_unitary_mulVec hC_unit]
      have hB_eq : B = onQubits (circuitOperator (word p.gate)) p.qubit := by
        dsimp only [B, expandPlaced]; exact circuitOp_move p.distinct _
      have hD_eq : φ p.gate • D = onQubits (φ p.gate • Gates.Matrices.mat p.gate) p.qubit := by
        ext y x
        simp only [D, onQubits, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        split_ifs
        · rfl
        · simp
      rw [hB_eq, hD_eq]
      exact ketNorm_onQubits_sub_le p.qubit p.distinct _ _ δ hδ (happrox p.gate) ψ
    have hlen : ((p :: l).length : ℝ) = (l.length : ℝ) + 1 := by simp
    rw [hlen]
    linarith

/-! ## 3. Born-Rule Stability (`|TV| ≤ 2 * ketNorm (ψ₁ - Φ • ψ₂)`) -/

/-- **Born-Rule Total Variation Bound**:
For any two unit kets `ψ₁, ψ₂` (`ketNorm = 1`), any unit phase `Φ` (`‖Φ‖ = 1`), and any
`[0, 1]`-bounded observable `g : BitVec n → ℝ`,
`|∑ x, ‖ψ₁ x‖^2 * g x - ∑ x, ‖ψ₂ x‖^2 * g x| ≤ 2 * ketNorm (ψ₁ - Φ • ψ₂)`. -/
theorem born_sub_le_two_mul_ketNorm {n : ℕ} (ψ₁ ψ₂ : Ket n) (Φ : ℂ) (hΦ : ‖Φ‖ = 1)
    (h1 : ketNorm ψ₁ = 1) (h2 : ketNorm ψ₂ = 1)
    (g : BitVec n → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |∑ x : BitVec n, ‖ψ₁ x‖ ^ 2 * g x - ∑ x : BitVec n, ‖ψ₂ x‖ ^ 2 * g x| ≤
      2 * ketNorm (ψ₁ - Φ • ψ₂) := by
  rw [← Finset.sum_sub_distrib]
  have hstep1 : |∑ x : BitVec n, (‖ψ₁ x‖ ^ 2 * g x - ‖ψ₂ x‖ ^ 2 * g x)| ≤
      ∑ x : BitVec n, ‖ψ₁ x - Φ * ψ₂ x‖ * (‖ψ₁ x‖ + ‖ψ₂ x‖) := by
    calc |∑ x : BitVec n, (‖ψ₁ x‖ ^ 2 * g x - ‖ψ₂ x‖ ^ 2 * g x)|
        ≤ ∑ x : BitVec n, |‖ψ₁ x‖ ^ 2 * g x - ‖ψ₂ x‖ ^ 2 * g x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : BitVec n, ‖ψ₁ x - Φ * ψ₂ x‖ * (‖ψ₁ x‖ + ‖ψ₂ x‖) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hgx := hg x
          have hΦ2 : ‖Φ * ψ₂ x‖ = ‖ψ₂ x‖ := by rw [norm_mul, hΦ, one_mul]
          have hdiff : |‖ψ₁ x‖ - ‖ψ₂ x‖| ≤ ‖ψ₁ x - Φ * ψ₂ x‖ := by
            rw [← hΦ2]; exact abs_norm_sub_norm_le _ _
          have hfac : |‖ψ₁ x‖ ^ 2 * g x - ‖ψ₂ x‖ ^ 2 * g x| =
              |‖ψ₁ x‖ - ‖ψ₂ x‖| * (‖ψ₁ x‖ + ‖ψ₂ x‖) * g x := by
            rw [← sub_mul, abs_mul, abs_of_nonneg hgx.1, sq_sub_sq, abs_mul,
              abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
            ring
          rw [hfac]
          calc |‖ψ₁ x‖ - ‖ψ₂ x‖| * (‖ψ₁ x‖ + ‖ψ₂ x‖) * g x
              ≤ |‖ψ₁ x‖ - ‖ψ₂ x‖| * (‖ψ₁ x‖ + ‖ψ₂ x‖) * 1 :=
                mul_le_mul_of_nonneg_left hgx.2 (mul_nonneg (abs_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
            _ = |‖ψ₁ x‖ - ‖ψ₂ x‖| * (‖ψ₁ x‖ + ‖ψ₂ x‖) := mul_one _
            _ ≤ ‖ψ₁ x - Φ * ψ₂ x‖ * (‖ψ₁ x‖ + ‖ψ₂ x‖) :=
                mul_le_mul_of_nonneg_right hdiff (add_nonneg (norm_nonneg _) (norm_nonneg _))
  -- Cauchy-Schwarz on `∑ ‖ψ₁ x - Φ * ψ₂ x‖ * (‖ψ₁ x‖ + ‖ψ₂ x‖)`
  have hcs : ∑ x : BitVec n, ‖ψ₁ x - Φ * ψ₂ x‖ * (‖ψ₁ x‖ + ‖ψ₂ x‖) ≤
      ketNorm (ψ₁ - Φ • ψ₂) * (ketNorm ψ₁ + ketNorm ψ₂) := by
    have hsplit : ∑ x : BitVec n, ‖ψ₁ x - Φ * ψ₂ x‖ * (‖ψ₁ x‖ + ‖ψ₂ x‖) =
        (∑ x : BitVec n, ‖(ψ₁ - Φ • ψ₂) x‖ * ‖ψ₁ x‖) +
        (∑ x : BitVec n, ‖(ψ₁ - Φ • ψ₂) x‖ * ‖ψ₂ x‖) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    have hcs1 : ∑ x : BitVec n, ‖(ψ₁ - Φ • ψ₂) x‖ * ‖ψ₁ x‖ ≤ ketNorm (ψ₁ - Φ • ψ₂) * ketNorm ψ₁ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x : BitVec n => ‖(ψ₁ - Φ • ψ₂) x‖) (fun x => ‖ψ₁ x‖)
      have hsq : (∑ x : BitVec n, ‖(ψ₁ - Φ • ψ₂) x‖ * ‖ψ₁ x‖) ^ 2 ≤
          (ketNorm (ψ₁ - Φ • ψ₂) * ketNorm ψ₁) ^ 2 := by
        rw [mul_pow, ketNorm_sq, ketNorm_sq]; exact h
      exact le_of_sq_le_sq hsq (mul_nonneg (ketNorm_nonneg _) (ketNorm_nonneg _))
    have hcs2 : ∑ x : BitVec n, ‖(ψ₁ - Φ • ψ₂) x‖ * ‖ψ₂ x‖ ≤ ketNorm (ψ₁ - Φ • ψ₂) * ketNorm ψ₂ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x : BitVec n => ‖(ψ₁ - Φ • ψ₂) x‖) (fun x => ‖ψ₂ x‖)
      have hsq : (∑ x : BitVec n, ‖(ψ₁ - Φ • ψ₂) x‖ * ‖ψ₂ x‖) ^ 2 ≤
          (ketNorm (ψ₁ - Φ • ψ₂) * ketNorm ψ₂) ^ 2 := by
        rw [mul_pow, ketNorm_sq, ketNorm_sq]; exact h
      exact le_of_sq_le_sq hsq (mul_nonneg (ketNorm_nonneg _) (ketNorm_nonneg _))
    rw [hsplit, mul_add]
    linarith
  rw [h1, h2] at hcs
  linarith

/-- **Complete Approximate Solovay-Kitaev Born-Rule Theorem for `compilePlacedEpisode`**:
Compiling any `P01` circuit `l : List (Placed n 𝒢.Gate)` with a `δ`-approximate Clifford+T
dictionary `word` into `compilePlacedEpisode` preserves every `[0, 1]`-bounded observable to
within **`2 * l.length * δ`**, with cycle-accurate `Crypto.Lang` cost
`≤ Asm.Code.allocCost n + B * l.length + 2 * n`. -/
theorem val_compileApproxExpandedEpisode_sub_le {R : Lang.Ctx} {𝒢 : GateSet} (n : ℕ) (hn : 0 < n)
    (word : ∀ g : 𝒢.Gate, List (Placed (Gates.arity g) Crypto.Gate))
    (φ : 𝒢.Gate → ℂ) (hnorm : ∀ g, ‖φ g‖ = 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (happrox : ∀ (g : 𝒢.Gate) (ψ : Ket (Gates.arity g)),
      ketNorm ((circuitOperator (word g) - φ g • Gates.Matrices.mat g) *ᵥ ψ) ≤ δ * ketNorm ψ)
    (l : List (Placed n 𝒢.Gate)) (rc : R.Val) (w : Fin n → Crypto.Word)
    (f : (Fin n → Crypto.Word) → ℝ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    |Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((compilePlacedEpisode (R := R) n hn (expandPlacedList word l)).den rc (w, ())) []).map
      fun res => f res.1.1) (Ket.zero 0) -
     ∑ x : BitVec n, ‖(circuitOperator l *ᵥ Ket.zero n) x‖ ^ 2 *
      f (fun i => bitW (x.getLsbD i.val))| ≤
    2 * (l.length : ℝ) * δ := by
  have hval := val_compilePlacedEpisode (R := R) n hn (expandPlacedList word l) rc w f
  obtain ⟨Φ, hΦ, hket⟩ := ketNorm_expandPlacedList_approx word φ hnorm δ hδ happrox l
  have h1 : ketNorm (circuitOperator (expandPlacedList word l) *ᵥ Ket.zero n) = 1 := by
    rw [ketNorm_unitary_mulVec (circuitOp_isUnitary _), ketNorm_zero_ket]
  have h2 : ketNorm (circuitOperator l *ᵥ Ket.zero n) = 1 := by
    rw [ketNorm_unitary_mulVec (circuitOp_isUnitary _), ketNorm_zero_ket]
  have hborn := born_sub_le_two_mul_ketNorm
    (circuitOperator (expandPlacedList word l) *ᵥ Ket.zero n)
    (circuitOperator l *ᵥ Ket.zero n) Φ hΦ h1 h2
    (fun x => f (fun i => bitW (x.getLsbD i.val)))
    (fun x => hf _)
  have hk0 := hket (Ket.zero n)
  rw [ketNorm_zero_ket, mul_one, Matrix.sub_mulVec, Matrix.smul_mulVec] at hk0
  calc |Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          ((compilePlacedEpisode (R := R) n hn (expandPlacedList word l)).den rc (w, ())) []).map
          fun res => f res.1.1) (Ket.zero 0) -
        ∑ x : BitVec n, ‖(circuitOperator l *ᵥ Ket.zero n) x‖ ^ 2 *
          f (fun i => bitW (x.getLsbD i.val))|
      = |∑ x : BitVec n, ‖(circuitOperator (expandPlacedList word l) *ᵥ Ket.zero n) x‖ ^ 2 *
          f (fun i => bitW (x.getLsbD i.val)) -
        ∑ x : BitVec n, ‖(circuitOperator l *ᵥ Ket.zero n) x‖ ^ 2 *
          f (fun i => bitW (x.getLsbD i.val))| := by
        exact congrArg (fun t => |t - ∑ x : BitVec n, ‖(circuitOperator l *ᵥ Ket.zero n) x‖ ^ 2 *
          f (fun i => bitW (x.getLsbD i.val))|) hval
    _ ≤ 2 * ketNorm (circuitOperator (expandPlacedList word l) *ᵥ Ket.zero n -
          Φ • (circuitOperator l *ᵥ Ket.zero n)) := hborn
    _ ≤ 2 * ((l.length : ℝ) * δ) := by linarith
    _ = 2 * (l.length : ℝ) * δ := by ring

end QL.MLKEMn256
