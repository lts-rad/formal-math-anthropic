/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectTensorOp

/-!
# Complete `ν = 8` Tensor-Amplified HSP Episode Membership Theorem

Transports `tensorState` and `tensorRep` across `blockEquiv r ν : BitVec (ν * r) ≃ (Fin ν → BitVec r)`
and plugs `circuitOperator_tensorPrepPlaced_zero`, `circuitOperator_tensorCtrlActionPlaced_mulVec`,
and `l2Norm_tensorState_sub_le` directly into `val_stabHSPEpisode_mem_of_approxHides_prod`
(`MLKEM512LayerRecovery.lean`):

1. **`blockEquiv r ν`**: exact bijection `BitVec (ν * r) ≃ (Fin ν → BitVec r)` (`blockSlice` /
   `packBlocks`) for `0 < r`.
2. **`packedTensorState`** & **`packedTensorRep`**: `BitVec (ν * r)`-level tensor ket &
   representation, with **`approxHides_packedTensor`** transporting `ApproxHides ρ H c Φ` to
   `ApproxHides (packedTensorRep ρ ν) H (c ^ ν) (packedTensorState Φ ν)`.
3. **`val_tensorHSPEpisode_mem_ge`**: for ANY `c`-hiding single-copy state `Φ` prepared to L2
   error `≤ ε` by `prep` and any control-diagonal single-copy action `action`, the `ν`-copy
   episode `tensorHSPEpisodePlaced m r ν prep action` outputs `y ∈ xorOrth H` with probability
   **`≥ 1 - 2 * (ν * ε)`** (in particular `≥ 1 - 2^(-32)` at `ν = 8, ε = 2^(-36)`)!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. `blockEquiv r ν : BitVec (ν * r) ≃ (Fin ν → BitVec r)` -/

private lemma getLsbD_ofFnLE_eq {n : ℕ} (f : Fin n → Bool) (j : ℕ) :
    (BitVec.ofFnLE f).getLsbD j = if h : j < n then f ⟨j, h⟩ else false :=
  Crypto.getLsbD_toBV f j

lemma packBlocks_blockSlice (r ν : ℕ) (hr : 0 < r) (z : BitVec (ν * r)) :
    packBlocks r ν (blockSlice r ν z) = z := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  unfold packBlocks
  rw [getLsbD_ofFnLE_eq, dite_eq_left hk, dite_eq_left hr]
  unfold blockSlice
  rw [getLsbD_ofFnLE_eq, dite_eq_left (Nat.mod_lt k hr)]
  have heq : (k / r) * r + k % r = k := by
    have := Nat.div_add_mod k r; rw [mul_comm] at this; exact this
  rw [heq]

lemma blockSlice_packBlocks (r ν : ℕ) (hr : 0 < r) (bs : Fin ν → BitVec r) :
    blockSlice r ν (packBlocks r ν bs) = bs := by
  funext c
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  unfold blockSlice
  rw [getLsbD_ofFnLE_eq, dite_eq_left hj]
  have hlt : c.val * r + j < ν * r := by
    have h1 : (c.val + 1) * r ≤ ν * r := Nat.mul_le_mul_right r c.isLt
    nlinarith
  unfold packBlocks
  rw [getLsbD_ofFnLE_eq, dite_eq_left hlt, dite_eq_left hr]
  have hdiv : (c.val * r + j) / r = c.val := by
    rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (c.val * r + j) % r = j := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [hdiv, hmod, Fin.eta]

/-- Exact bijection `BitVec (ν * r) ≃ (Fin ν → BitVec r)` for `0 < r`. -/
@[expose] def blockEquiv (r ν : ℕ) (hr : 0 < r) : BitVec (ν * r) ≃ (Fin ν → BitVec r) where
  toFun := blockSlice r ν
  invFun := packBlocks r ν
  left_inv := packBlocks_blockSlice r ν hr
  right_inv := blockSlice_packBlocks r ν hr

/-! ## 2. Packed `BitVec (ν * r)` Tensor State, Representation & `ApproxHides` Transport -/

/-- `ν`-copy tensor state on `BitVec (ν * r)`. -/
@[expose] noncomputable def packedTensorState {r : ℕ} (Φ : Ket r) (ν : ℕ) : Ket (ν * r) :=
  fun z => ∏ c : Fin ν, Φ (blockSlice r ν z c)

/-- `ν`-copy diagonal tensor representation on `BitVec (ν * r)`. -/
@[expose] noncomputable def packedTensorRep {G : Type} [Group G] {r : ℕ} (hr : 0 < r)
    (ρ : Sieve.Representation G (BitVec r)) (ν : ℕ) :
    Sieve.Representation G (BitVec (ν * r)) where
  act g := Matrix.of fun z₁ z₂ =>
    (tensorRep ρ ν).act g (blockSlice r ν z₁) (blockSlice r ν z₂)
  act_one := by
    ext z₁ z₂
    simp only [Matrix.of_apply, (tensorRep ρ ν).act_one, Matrix.one_apply]
    have hiff : blockSlice r ν z₁ = blockSlice r ν z₂ ↔ z₁ = z₂ :=
      (blockEquiv r ν hr).injective.eq_iff
    simp [hiff]
  act_mul g h := by
    ext z₁ z₂
    simp only [Matrix.of_apply, (tensorRep ρ ν).act_mul, Matrix.mul_apply]
    exact (Fintype.sum_equiv (blockEquiv r ν hr) _ _ fun _ => rfl).symm
  unitary g := by
    ext z₁ z₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have hu := congrFun (congrFun ((tensorRep ρ ν).unitary g) (blockSlice r ν z₁)) (blockSlice r ν z₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hu
    have hsum : ∑ x : BitVec (ν * r),
        star ((tensorRep ρ ν).act g (blockSlice r ν x) (blockSlice r ν z₁)) *
          (tensorRep ρ ν).act g (blockSlice r ν x) (blockSlice r ν z₂) =
        ∑ bs : Fin ν → BitVec r,
          star ((tensorRep ρ ν).act g bs (blockSlice r ν z₁)) *
            (tensorRep ρ ν).act g bs (blockSlice r ν z₂) :=
      Fintype.sum_equiv (blockEquiv r ν hr) _ _ fun _ => rfl
    rw [hsum, hu]
    have hiff : blockSlice r ν z₁ = blockSlice r ν z₂ ↔ z₁ = z₂ :=
      (blockEquiv r ν hr).injective.eq_iff
    simp [hiff]

lemma packedTensorRep_mulVec_packedTensorState {G : Type} [Group G] {r : ℕ} (hr : 0 < r)
    (ρ : Sieve.Representation G (BitVec r)) (ν : ℕ) (g : G) (Φ : Ket r) (z : BitVec (ν * r)) :
    ((packedTensorRep hr ρ ν).act g *ᵥ packedTensorState Φ ν) z =
      ∏ c : Fin ν, (ρ.act g *ᵥ Φ) (blockSlice r ν z c) := by
  simp only [Matrix.mulVec, dotProduct, packedTensorRep, Matrix.of_apply, packedTensorState]
  have hsum : ∑ x : BitVec (ν * r),
      (tensorRep ρ ν).act g (blockSlice r ν z) (blockSlice r ν x) * ∏ c : Fin ν, Φ (blockSlice r ν x c) =
      ∑ bs : Fin ν → BitVec r,
        (tensorRep ρ ν).act g (blockSlice r ν z) bs * tensorState Φ ν bs :=
    Fintype.sum_equiv (blockEquiv r ν hr) _ _ fun _ => rfl
  rw [hsum]
  simp only [tensorRep, tensorState, Matrix.of_apply]
  have hmul : ∀ ys : Fin ν → BitVec r,
      (∏ i : Fin ν, ρ.act g (blockSlice r ν z i) (ys i)) * (∏ i : Fin ν, Φ (ys i)) =
      ∏ i : Fin ν, ρ.act g (blockSlice r ν z i) (ys i) * Φ (ys i) := fun ys =>
    (Finset.prod_mul_distrib).symm
  simp_rw [hmul]
  exact (Fintype.prod_sum fun i y => ρ.act g (blockSlice r ν z i) y * Φ y).symm

/-- Transport `ApproxHides ρ H c Φ` to `BitVec (ν * r)`:
`ApproxHides (packedTensorRep hr ρ ν) H (c ^ ν) (packedTensorState Φ ν)`! -/
theorem approxHides_packedTensor {G : Type} [Group G] {r : ℕ} (hr : 0 < r)
    (ρ : Sieve.Representation G (BitVec r)) (H : Subgroup G) (c : ℝ) (Φ : Ket r)
    (h : ApproxHides ρ H c Φ) (ν : ℕ) :
    ApproxHides (packedTensorRep hr ρ ν) H (c ^ ν) (packedTensorState Φ ν) := by
  have ht := approxHides_pow ρ H c Φ h ν
  refine ⟨?_, ?_, ?_⟩
  · have h1 := ht.norm_eq
    rw [← h1]
    exact Fintype.sum_equiv (blockEquiv r ν hr) _ _ fun _ => rfl
  · intro g hg
    funext z
    rw [packedTensorRep_mulVec_packedTensorState hr ρ ν g Φ z]
    have hinv := congrFun (ht.inv g hg) (blockSlice r ν z)
    have hact : ((tensorRep ρ ν).act g *ᵥ tensorState Φ ν) (blockSlice r ν z) =
        ∏ c : Fin ν, (ρ.act g *ᵥ Φ) (blockSlice r ν z c) := by
      simp only [Matrix.mulVec, dotProduct, tensorRep, tensorState, Matrix.of_apply]
      have hmul : ∀ ys : Fin ν → BitVec r,
          (∏ i : Fin ν, ρ.act g (blockSlice r ν z i) (ys i)) * (∏ i : Fin ν, Φ (ys i)) =
          ∏ i : Fin ν, ρ.act g (blockSlice r ν z i) (ys i) * Φ (ys i) := fun ys =>
        (Finset.prod_mul_distrib).symm
      simp_rw [hmul]
      exact (Fintype.prod_sum fun i y => ρ.act g (blockSlice r ν z i) y * Φ y).symm
    rw [← hact, hinv]
    rfl
  · intro g hg
    have hsep := ht.overlap g hg
    have heq : (∑ z : BitVec (ν * r), star (packedTensorState Φ ν z) *
        ((packedTensorRep hr ρ ν).act g *ᵥ packedTensorState Φ ν) z) =
        ∑ bs : Fin ν → BitVec r, star (tensorState Φ ν bs) *
          ((tensorRep ρ ν).act g *ᵥ tensorState Φ ν) bs := by
      refine Fintype.sum_equiv (blockEquiv r ν hr) _ _ fun z => ?_
      rw [packedTensorRep_mulVec_packedTensorState hr ρ ν g Φ z]
      have hact : ((tensorRep ρ ν).act g *ᵥ tensorState Φ ν) (blockSlice r ν z) =
          ∏ c : Fin ν, (ρ.act g *ᵥ Φ) (blockSlice r ν z c) := by
        simp only [Matrix.mulVec, dotProduct, tensorRep, tensorState, Matrix.of_apply]
        have hmul : ∀ ys : Fin ν → BitVec r,
            (∏ i : Fin ν, ρ.act g (blockSlice r ν z i) (ys i)) * (∏ i : Fin ν, Φ (ys i)) =
            ∏ i : Fin ν, ρ.act g (blockSlice r ν z i) (ys i) * Φ (ys i) := fun ys =>
          (Finset.prod_mul_distrib).symm
        simp_rw [hmul]
        exact (Fintype.prod_sum fun i y => ρ.act g (blockSlice r ν z i) y * Φ y).symm
      rw [← hact]; rfl
    rw [heq]; exact hsep

/-! ## 3. Complete `ν`-Copy Tensor HSP Episode Membership Theorem -/

/-- **Complete `ν`-Copy Tensor-Amplified HSP Episode Membership Theorem (Fixed-`Φ` `hact`)**:
Same as `val_tensorHSPEpisode_mem_ge`, requiring `hact` only at the FIXED single-copy state `Φ`
(so zero-ancilla circuits like `mlkemProductLayerActionPlaced` plug in directly!). -/
theorem val_tensorHSPEpisode_mem_ge_at {R : Lang.Ctx} {G : Type} [Group G]
    {N : Subgroup G} [N.Normal] {K_full : Subgroup G} (hN : N ≤ K_full)
    (m r ν : ℕ) (hm : 0 < m) (hr : 0 < r)
    (ρ : Sieve.Representation G (BitVec r)) (Φ : Ket r) (c : ℝ)
    (happrox : ApproxHides ρ K_full c Φ)
    (prodElem : BitVec m → G) (qhom : BitVec m → G ⧸ N)
    (hq0 : qhom 0#m = 1)
    (hqxor : ∀ x y : BitVec m, qhom (x ^^^ y) = qhom x * qhom y)
    (hprod_q : ∀ x : BitVec m, (prodElem x : G ⧸ N) = qhom x)
    (prep : List (Placed r Crypto.Gate))
    (action : List (Placed (m + r) Crypto.Gate))
    (ε : ℝ)
    (hprep_norm : ketNorm (circuitOperator prep *ᵥ Ket.zero r) ≤ 1)
    (hPhi_norm : ketNorm Φ ≤ 1)
    (hprep_err : ketNorm (circuitOperator prep *ᵥ Ket.zero r - Φ) ≤ ε)
    (hact : ∀ (α : BitVec m → ℂ) (u : BitVec (m + r)),
      (circuitOperator action *ᵥ (fun v => α (lowBits m r v) * Φ (highBits m r v))) u =
        α (lowBits m r u) * (ρ.act (prodElem (lowBits m r u)) *ᵥ Φ) (highBits m r u))
    (rc : R.Val) (w0 : Fin (m + ν * r) → Crypto.Word) :
    (1 : ℝ) - 2 * ((ν : ℝ) * ε) ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) (m + ν * r) (by omega)
          (tensorHSPEpisodePlaced m r ν prep action)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec m := BitVec.ofFnLE fun i : Fin m =>
            decide (res.1.1 ⟨i.val, by omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth (Finset.univ.filter fun x => prodElem x ∈ K_full)
            then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  have happrox_ν := approxHides_packedTensor hr ρ K_full c Φ happrox ν
  have hprep_ν : ketNorm (circuitOperator (tensorPrepPlaced m r ν prep) *ᵥ Ket.zero (m + ν * r) -
      (1 : ℂ) • (fun w : BitVec (m + ν * r) =>
        if lowBits m (ν * r) w = 0#m then packedTensorState Φ ν (highBits m (ν * r) w) else 0)) ≤
      (ν : ℝ) * ε := by
    have hsub_eq : ketNorm (circuitOperator (tensorPrepPlaced m r ν prep) *ᵥ Ket.zero (m + ν * r) -
        (1 : ℂ) • (fun w : BitVec (m + ν * r) =>
          if lowBits m (ν * r) w = 0#m then packedTensorState Φ ν (highBits m (ν * r) w) else 0)) =
        l2Norm (tensorState (circuitOperator prep *ᵥ Ket.zero r) ν - tensorState Φ ν) := by
      unfold ketNorm l2Norm
      congr 1
      have hterm : ∀ w : BitVec (m + ν * r),
          ‖(circuitOperator (tensorPrepPlaced m r ν prep) *ᵥ Ket.zero (m + ν * r) -
              (1 : ℂ) • (fun w : BitVec (m + ν * r) =>
                if lowBits m (ν * r) w = 0#m then packedTensorState Φ ν (highBits m (ν * r) w) else 0)) w‖ ^ 2 =
          if lowBits m (ν * r) w = 0#m then
            Complex.normSq ((tensorState (circuitOperator prep *ᵥ Ket.zero r) ν - tensorState Φ ν)
              (blockSlice r ν (highBits m (ν * r) w)))
          else 0 := fun w => by
        simp only [Pi.sub_apply, one_smul]
        rw [circuitOperator_tensorPrepPlaced_zero m r ν prep w]
        by_cases hlo : lowBits m (ν * r) w = 0#m
        · simp only [hlo, ↓reduceIte, ← Complex.normSq_eq_norm_sq, packedTensorState, tensorState]
        · simp [hlo]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij'
        (fun w _ => blockSlice r ν (highBits m (ν * r) w))
        (fun bs _ => glue 0#m (packBlocks r ν bs))
        (fun _ _ => Finset.mem_univ _)
        (fun bs _ => by simp [lowBits_glue])
        (fun w hw => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          rw [packBlocks_blockSlice r ν hr, ← hw, glue_low_high])
        (fun bs _ => by rw [highBits_glue, blockSlice_packBlocks r ν hr])
        (fun _ _ => rfl)
    rw [hsub_eq]
    rw [← l2Norm_eq_ketNorm] at hprep_norm hPhi_norm hprep_err
    exact l2Norm_tensorState_sub_le (circuitOperator prep *ᵥ Ket.zero r) Φ ε
      hprep_norm hPhi_norm hprep_err ν
  have hact_ν : circuitOperator (tensorCtrlActionPlaced m r ν action) *ᵥ
      (fun w : BitVec (m + ν * r) => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * packedTensorState Φ ν (highBits m (ν * r) w)) =
      (fun w : BitVec (m + ν * r) => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) *
        ((packedTensorRep hr ρ ν).act (prodElem (lowBits m (ν * r) w)) *ᵥ packedTensorState Φ ν)
          (highBits m (ν * r) w)) := by
    funext w
    have h1 := circuitOperator_tensorCtrlActionPlaced_mulVec_at m r ν action
      (fun x => ρ.act (prodElem x)) Φ hact (fun _ => ((Real.sqrt 2 : ℂ) ^ m)⁻¹) w
    rw [packedTensorRep_mulVec_packedTensorState hr ρ ν]
    exact h1
  exact val_stabHSPEpisode_mem_of_approxHides_prod hN m (ν * r) hm
    (packedTensorRep hr ρ ν) (packedTensorState Φ ν) (c ^ ν) happrox_ν
    prodElem qhom hq0 hqxor hprod_q
    (tensorPrepPlaced m r ν prep) (tensorCtrlActionPlaced m r ν action)
    ((ν : ℝ) * ε) hprep_ν hact_ν rc w0

/-- **Complete `ν`-Copy Tensor-Amplified HSP Episode Membership Theorem**:
Given:
- a `c`-hiding single-copy state `Φ : Ket r` (`0 < r`, `‖Φ‖ ≤ 1`),
- a single-copy prep circuit `prep` with `‖U_prep |0⟩ - Φ‖ ≤ ε` and `‖U_prep |0⟩‖ ≤ 1`,
- a control-diagonal single-copy action `action` implementing `ρ.act (prodElem x)`,

the `ν`-copy tensor episode `tensorHSPEpisodePlaced m r ν prep action` outputs a sample
`y ∈ xorOrth H` with probability **`≥ 1 - 2 * (ν * ε)`** (and hides `K_full` with overlap
parameter **`c ^ ν`**, e.g. `1 / 256` at `c = 1 / 2, ν = 8`)! -/
theorem val_tensorHSPEpisode_mem_ge {R : Lang.Ctx} {G : Type} [Group G]
    {N : Subgroup G} [N.Normal] {K_full : Subgroup G} (hN : N ≤ K_full)
    (m r ν : ℕ) (hm : 0 < m) (hr : 0 < r)
    (ρ : Sieve.Representation G (BitVec r)) (Φ : Ket r) (c : ℝ)
    (happrox : ApproxHides ρ K_full c Φ)
    (prodElem : BitVec m → G) (qhom : BitVec m → G ⧸ N)
    (hq0 : qhom 0#m = 1)
    (hqxor : ∀ x y : BitVec m, qhom (x ^^^ y) = qhom x * qhom y)
    (hprod_q : ∀ x : BitVec m, (prodElem x : G ⧸ N) = qhom x)
    (prep : List (Placed r Crypto.Gate))
    (action : List (Placed (m + r) Crypto.Gate))
    (ε : ℝ)
    (hprep_norm : ketNorm (circuitOperator prep *ᵥ Ket.zero r) ≤ 1)
    (hPhi_norm : ketNorm Φ ≤ 1)
    (hprep_err : ketNorm (circuitOperator prep *ᵥ Ket.zero r - Φ) ≤ ε)
    (hact : ∀ (α : BitVec m → ℂ) (φ : BitVec r → ℂ) (u : BitVec (m + r)),
      (circuitOperator action *ᵥ (fun v => α (lowBits m r v) * φ (highBits m r v))) u =
        α (lowBits m r u) * (ρ.act (prodElem (lowBits m r u)) *ᵥ φ) (highBits m r u))
    (rc : R.Val) (w0 : Fin (m + ν * r) → Crypto.Word) :
    (1 : ℝ) - 2 * ((ν : ℝ) * ε) ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) (m + ν * r) (by omega)
          (tensorHSPEpisodePlaced m r ν prep action)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec m := BitVec.ofFnLE fun i : Fin m =>
            decide (res.1.1 ⟨i.val, by omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth (Finset.univ.filter fun x => prodElem x ∈ K_full)
            then (1 : ℝ) else 0)
        (Ket.zero 0) :=
  val_tensorHSPEpisode_mem_ge_at hN m r ν hm hr ρ Φ c happrox prodElem qhom hq0 hqxor hprod_q
    prep action ε hprep_norm hPhi_norm hprep_err (fun α u => hact α Φ u) rc w0

/-- **Complete `ν = 8` Tensor-Amplified Full-Span Recovery Theorem (Fixed-`Φ` `hact`, `≥ 1 - 1 / 1024`)**:
Same as `val_tensor8HSPEpisode_full_span_ge`, requiring `hact` only at the FIXED target state `Φ`
(so zero-ancilla action circuits like `mlkemProductLayerActionPlaced` plug in directly!). -/
theorem val_tensor8HSPEpisode_full_span_ge_at {G : Type} [Group G]
    {N : Subgroup G} [N.Normal] {K_full : Subgroup G} (hN : N ≤ K_full)
    (m_in m r : ℕ) (hm : 0 < m) (hm_le : m ≤ 16384) (hr : 0 < r)
    (ρ : Sieve.Representation G (BitVec r)) (Φ : Ket r)
    (happrox : ApproxHides ρ K_full (1 / 2 : ℝ) Φ)
    (prodElem : BitVec m → G) (qhom : BitVec m → G ⧸ N)
    (hq0 : qhom 0#m = 1)
    (hqxor : ∀ x y : BitVec m, qhom (x ^^^ y) = qhom x * qhom y)
    (hprod_q : ∀ x : BitVec m, (prodElem x : G ⧸ N) = qhom x)
    (prep : List (Placed r Crypto.Gate))
    (action : List (Placed (m + r) Crypto.Gate))
    (hprep_norm : ketNorm (circuitOperator prep *ᵥ Ket.zero r) ≤ 1)
    (hPhi_norm : ketNorm Φ ≤ 1)
    (hprep_err : ketNorm (circuitOperator prep *ᵥ Ket.zero r - Φ) ≤ (2 : ℝ) ^ (-36 : ℤ))
    (hact : ∀ (α : BitVec m → ℂ) (u : BitVec (m + r)),
      (circuitOperator action *ᵥ (fun v => α (lowBits m r v) * Φ (highBits m r v))) u =
        α (lowBits m r u) * (ρ.act (prodElem (lowBits m r u)) *ᵥ Φ) (highBits m r u))
    (bits : Fin m_in → Crypto.Word)
    (ep0 : Fin (m + 8 * r) → Crypto.Word)
    (bank0 : Fin ((m * 28) * m) → Crypto.Word) :
    (1 : ℝ) - 1 / 1024 ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((sampleBankBlocksStmt m_in (m * 28) m (m + 8 * r) 28 (by omega)
          (compilePlacedEpisode (R := [.data (.vec m_in .one)]) (m + 8 * r) (by omega)
            (tensorHSPEpisodePlaced m r 8 prep action))
          0 m (by rw [Nat.zero_add])).den (bits, ()) (ep0, bank0, ())) []).map
        fun res =>
          if xorSpan (bankRows res.1.2.1 (m * 28) le_rfl) =
            xorOrth (Finset.univ.filter fun x : BitVec m => prodElem x ∈ K_full)
          then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  let H_j : Finset (BitVec m) := Finset.univ.filter fun x : BitVec m => prodElem x ∈ K_full
  have happrox_8 : ApproxHides (packedTensorRep hr ρ 8) K_full (1 / 256 : ℝ) (packedTensorState Φ 8) := by
    have h := approxHides_packedTensor hr ρ K_full (1 / 2 : ℝ) Φ happrox 8
    have hnum : ((1 : ℝ) / 2) ^ 8 = 1 / 256 := by norm_num
    rwa [hnum] at h
  have hprep_8 : ketNorm (circuitOperator (tensorPrepPlaced m r 8 prep) *ᵥ Ket.zero (m + 8 * r) -
      (1 : ℂ) • (fun w : BitVec (m + 8 * r) =>
        if lowBits m (8 * r) w = 0#m then packedTensorState Φ 8 (highBits m (8 * r) w) else 0)) ≤
      (2 : ℝ) ^ (-33 : ℤ) := by
    have hsub_eq : ketNorm (circuitOperator (tensorPrepPlaced m r 8 prep) *ᵥ Ket.zero (m + 8 * r) -
        (1 : ℂ) • (fun w : BitVec (m + 8 * r) =>
          if lowBits m (8 * r) w = 0#m then packedTensorState Φ 8 (highBits m (8 * r) w) else 0)) =
        l2Norm (tensorState (circuitOperator prep *ᵥ Ket.zero r) 8 - tensorState Φ 8) := by
      unfold ketNorm l2Norm
      congr 1
      have hterm : ∀ w : BitVec (m + 8 * r),
          ‖(circuitOperator (tensorPrepPlaced m r 8 prep) *ᵥ Ket.zero (m + 8 * r) -
              (1 : ℂ) • (fun w : BitVec (m + 8 * r) =>
                if lowBits m (8 * r) w = 0#m then packedTensorState Φ 8 (highBits m (8 * r) w) else 0)) w‖ ^ 2 =
          if lowBits m (8 * r) w = 0#m then
            Complex.normSq ((tensorState (circuitOperator prep *ᵥ Ket.zero r) 8 - tensorState Φ 8)
              (blockSlice r 8 (highBits m (8 * r) w)))
          else 0 := fun w => by
        simp only [Pi.sub_apply, one_smul]
        rw [circuitOperator_tensorPrepPlaced_zero m r 8 prep w]
        by_cases hlo : lowBits m (8 * r) w = 0#m
        · simp only [hlo, ↓reduceIte, ← Complex.normSq_eq_norm_sq, packedTensorState, tensorState]
        · simp [hlo]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij'
        (fun w _ => blockSlice r 8 (highBits m (8 * r) w))
        (fun bs _ => glue 0#m (packBlocks r 8 bs))
        (fun _ _ => Finset.mem_univ _)
        (fun bs _ => by simp [lowBits_glue])
        (fun w hw => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          rw [packBlocks_blockSlice r 8 hr, ← hw, glue_low_high])
        (fun bs _ => by rw [highBits_glue, blockSlice_packBlocks r 8 hr])
        (fun _ _ => rfl)
    rw [hsub_eq]
    exact tensor8_prep_err_le_2m33 (circuitOperator prep *ᵥ Ket.zero r) Φ hprep_norm hPhi_norm hprep_err
  have hact_8 : circuitOperator (tensorCtrlActionPlaced m r 8 action) *ᵥ
      (fun w : BitVec (m + 8 * r) => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * packedTensorState Φ 8 (highBits m (8 * r) w)) =
      (fun w : BitVec (m + 8 * r) => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) *
        ((packedTensorRep hr ρ 8).act (prodElem (lowBits m (8 * r) w)) *ᵥ packedTensorState Φ 8)
          (highBits m (8 * r) w)) := by
    funext w
    have h1 := circuitOperator_tensorCtrlActionPlaced_mulVec_at m r 8 action
      (fun x => ρ.act (prodElem x)) Φ hact (fun _ => ((Real.sqrt 2 : ℂ) ^ m)⁻¹) w
    rw [packedTensorRep_mulVec_packedTensorState hr ρ 8]
    exact h1
  have hH_orth : IsXorSubgroup (xorOrth H_j) := xorOrth_isXorSubgroup H_j
  let ep := compilePlacedEpisode (R := [.data (.vec m_in .one)]) (m + 8 * r) (by omega)
    (tensorHSPEpisodePlaced m r 8 prep action)
  have hmem_ge : ∀ w0 : Fin (m + 8 * r) → Crypto.Word,
      (1 : ℝ) - 2 * (2 : ℝ) ^ (-33 : ℤ) ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (ep.den (bits, ()) (w0, ())) []).map
          fun res => if epHeadBV (by omega) res.1.1 ∈ xorOrth H_j
            then (1 : ℝ) else 0) (Ket.zero 0) := fun w0 =>
    val_stabHSPEpisode_mem_of_approxHides_prod (R := [.data (.vec m_in .one)]) hN m (8 * r) hm
      (packedTensorRep hr ρ 8) (packedTensorState Φ 8) (1 / 256 : ℝ) happrox_8
      prodElem qhom hq0 hqxor hprod_q
      (tensorPrepPlaced m r 8 prep) (tensorCtrlActionPlaced m r 8 action)
      ((2 : ℝ) ^ (-33 : ℤ)) hprep_8 hact_8 (bits, ()) w0
  have hfresh_p : ∀ w0 (K_cur : Finset (BitVec m)),
      IsXorSubgroup K_cur → K_cur ⊆ xorOrth H_j → K_cur ≠ xorOrth H_j →
      (49 : ℝ) / 100 ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (ep.den (bits, ()) (w0, ())) []).map
          fun res => if epHeadBV (by omega) res.1.1 ∈ xorOrth H_j \ K_cur
            then (1 : ℝ) else 0) (Ket.zero 0) := by
    intro w0 K_cur hK_cur hK_sub hK_ne
    have hval := val_stabHSPEpisode_of_approxHides_prod (R := [.data (.vec m_in .one)]) hN m (8 * r) hm
      (packedTensorRep hr ρ 8) (packedTensorState Φ 8) (1 / 256 : ℝ) (by norm_num) happrox_8
      prodElem qhom hq0 hqxor hprod_q K_cur hK_cur hK_sub hK_ne
      (tensorPrepPlaced m r 8 prep) (tensorCtrlActionPlaced m r 8 action)
      ((2 : ℝ) ^ (-33 : ℤ)) hprep_8 hact_8 (bits, ()) w0
    have hnum : (49 : ℝ) / 100 ≤ (1 : ℝ) / 2 - (1 / 256 : ℝ) - 2 * (2 : ℝ) ^ (-33 : ℤ) := by
      norm_num
    exact hnum.trans hval
  have hfull := val_sampleBankFull_eq_xorOrth_approx m_in m (m + 8 * r) 28 (by omega) ep bits
    hH_orth ((49 : ℝ) / 100) (2 * (2 : ℝ) ^ (-33 : ℤ))
    (by norm_num) (by norm_num) (by positivity)
    hmem_ge hfresh_p ep0 bank0
  have hnum : (1 : ℝ) - 1 / 1024 ≤
      (1 : ℝ) - (m : ℝ) * ((28 : ℝ) * (2 * (2 : ℝ) ^ (-33 : ℤ)) + (1 - (49 : ℝ) / 100) ^ 28) := by
    have hmR : (m : ℝ) ≤ 16384 := by exact_mod_cast hm_le
    have hpow : (28 : ℝ) * (2 * (2 : ℝ) ^ (-33 : ℤ)) + (1 - (49 : ℝ) / 100) ^ 28 ≤
        1 / (16384 * 1024 : ℝ) := by norm_num
    nlinarith
  dsimp only [ep, H_j] at hfull
  convert hnum.trans hfull
  norm_num

/-- **Complete `ν = 8` Tensor-Amplified Full-Span Recovery Theorem (`≥ 1 - 1 / 1024`)**:
For ANY `1 / 2`-hiding single-copy state `Φ : Ket r` prepared to L2 accuracy `≤ 2^(-36)` by `prep`,
and ANY control-diagonal single-copy action `action` implementing `ρ.act (prodElem x)`,
`m * 28` independent runs of the `ν = 8` tensor episode `tensorHSPEpisodePlaced m r 8 prep action`
recover the EXACT full orthogonal complement `xorOrth H` with probability **`≥ 1 - 1 / 1024`**
(for any `m ≤ 16384`, covering ML-KEM-512 `m = 3200`, ML-KEM-768 `m = 6272`, and
ML-KEM-1024 `m = 10368`!)! -/
theorem val_tensor8HSPEpisode_full_span_ge {G : Type} [Group G]
    {N : Subgroup G} [N.Normal] {K_full : Subgroup G} (hN : N ≤ K_full)
    (m_in m r : ℕ) (hm : 0 < m) (hm_le : m ≤ 16384) (hr : 0 < r)
    (ρ : Sieve.Representation G (BitVec r)) (Φ : Ket r)
    (happrox : ApproxHides ρ K_full (1 / 2 : ℝ) Φ)
    (prodElem : BitVec m → G) (qhom : BitVec m → G ⧸ N)
    (hq0 : qhom 0#m = 1)
    (hqxor : ∀ x y : BitVec m, qhom (x ^^^ y) = qhom x * qhom y)
    (hprod_q : ∀ x : BitVec m, (prodElem x : G ⧸ N) = qhom x)
    (prep : List (Placed r Crypto.Gate))
    (action : List (Placed (m + r) Crypto.Gate))
    (hprep_norm : ketNorm (circuitOperator prep *ᵥ Ket.zero r) ≤ 1)
    (hPhi_norm : ketNorm Φ ≤ 1)
    (hprep_err : ketNorm (circuitOperator prep *ᵥ Ket.zero r - Φ) ≤ (2 : ℝ) ^ (-36 : ℤ))
    (hact : ∀ (α : BitVec m → ℂ) (φ : BitVec r → ℂ) (u : BitVec (m + r)),
      (circuitOperator action *ᵥ (fun v => α (lowBits m r v) * φ (highBits m r v))) u =
        α (lowBits m r u) * (ρ.act (prodElem (lowBits m r u)) *ᵥ φ) (highBits m r u))
    (bits : Fin m_in → Crypto.Word)
    (ep0 : Fin (m + 8 * r) → Crypto.Word)
    (bank0 : Fin ((m * 28) * m) → Crypto.Word) :
    (1 : ℝ) - 1 / 1024 ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((sampleBankBlocksStmt m_in (m * 28) m (m + 8 * r) 28 (by omega)
          (compilePlacedEpisode (R := [.data (.vec m_in .one)]) (m + 8 * r) (by omega)
            (tensorHSPEpisodePlaced m r 8 prep action))
          0 m (by rw [Nat.zero_add])).den (bits, ()) (ep0, bank0, ())) []).map
        fun res =>
          if xorSpan (bankRows res.1.2.1 (m * 28) le_rfl) =
            xorOrth (Finset.univ.filter fun x : BitVec m => prodElem x ∈ K_full)
          then (1 : ℝ) else 0)
        (Ket.zero 0) :=
  val_tensor8HSPEpisode_full_span_ge_at hN m_in m r hm hm_le hr ρ Φ happrox prodElem qhom hq0 hqxor
    hprod_q prep action hprep_norm hPhi_norm hprep_err (fun α u => hact α Φ u) bits ep0 bank0

end QL.MLKEMn256

end
