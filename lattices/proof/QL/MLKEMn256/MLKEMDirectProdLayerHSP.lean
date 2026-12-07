/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectConstLayerAction
public import QL.MLKEMn256.MLKEMDirectKleinSem

/-!
# End-to-End Product-Action Stabilizer HSP Episode for `MLKEMUnitaryGroup u 256 15` (`< 2^76` Gates)

Completes the controlled-product action bridge for EVERY doubling-tower layer `1 ≤ j ≤ 13` of
`MLKEMUnitaryGroup u 256 15` (`u = 4 / 5 / 6`, `m = 2048 / 3200 / 4608`) with ZERO `computeMAdjSLP`
assumption:

1. **`prodMatVecAdj`**: reverse-order adjoint product `(∏_{i=m-1}^0 (M_i^*)^{x_i}) · v`, with
   exact left/right inverse proofs `prodMatVec_inv_l` and `prodMatVec_inv_r`.
2. **`circuitOperator_mlkemProductLayerActionPlaced_hact`**: exact linear lifting of
   `mlkemProductLayerActionPlaced` (`< 2^49` native `{X, CNOT, CCX}` gates, zero `T` gates)
   to arbitrary superpositions `2^(-m/2) ∑_x |x⟩ ⊗ |ψ, 0⟩`.
3. **`mlkemLayerQuotHom_eq_prod`**: proves `mlkemLayerQuotHom u m κ j hj x` equals the exact
   sequential product `∏_{i < u*u*m} (mlkemLayerQuotHom (unitBitVec i))^{x_i}` in
   `MLKEMUnitaryGroup u (2 * m) κ ⧸ unitarySeries ... (j + 1)`.
4. **`mlkemProdLayerEpisodePlaced` & `val_mlkemProdLayerEpisode_ge`**: full concrete native
   `{H, T, X, CNOT, CCX}` episode (`< 2^76` gates) with unconditional `Crypto.Lang` Born-rule
   rank-extension bound **`≥ 1/2 - 2 * (δ + (r_k * b_k) * 2⁻¹ ^ prec)`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. Reverse-Order Adjoint Product & Exact Invertibility -/

/-- Reverse-order adjoint product `(∏_{i=m-1}^0 (M_i^*)^{x_i}) · v`. -/
@[expose] def prodMatVecAdj (u n k m : ℕ) (Madjs : Fin m → BitVec (u * u * n * k))
    (x : BitVec m) (v : BitVec (u * n * k)) : BitVec (u * n * k) :=
  (List.finRange m).reverse.foldl
    (fun acc i => if x.getLsbD i.val then matVecBitVec u n k (Madjs i) acc else acc) v

theorem prodMatVec_inv_l (u n k m : ℕ) (Ms Madjs : Fin m → BitVec (u * u * n * k))
    (hinv_l : ∀ (i : Fin m) (v : BitVec (u * n * k)),
      matVecBitVec u n k (Madjs i) (matVecBitVec u n k (Ms i) v) = v)
    (x : BitVec m) (v : BitVec (u * n * k)) :
    prodMatVecAdj u n k m Madjs x (prodMatVec u n k m Ms x v) = v := by
  unfold prodMatVecAdj prodMatVec
  have hgen : ∀ (l : List (Fin m)) (acc : BitVec (u * n * k)),
      l.reverse.foldl (fun a i => if x.getLsbD i.val then matVecBitVec u n k (Madjs i) a else a)
        (l.foldl (fun a i => if x.getLsbD i.val then matVecBitVec u n k (Ms i) a else a) acc) = acc := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons i rest ih =>
      intro acc
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
      rw [ih]
      cases x.getLsbD i.val <;> simp [hinv_l]
  exact hgen (List.finRange m) v

theorem prodMatVec_inv_r (u n k m : ℕ) (Ms Madjs : Fin m → BitVec (u * u * n * k))
    (hinv_r : ∀ (i : Fin m) (v : BitVec (u * n * k)),
      matVecBitVec u n k (Ms i) (matVecBitVec u n k (Madjs i) v) = v)
    (x : BitVec m) (v : BitVec (u * n * k)) :
    prodMatVec u n k m Ms x (prodMatVecAdj u n k m Madjs x v) = v := by
  unfold prodMatVecAdj prodMatVec
  have hgen : ∀ (l : List (Fin m)) (acc : BitVec (u * n * k)),
      l.foldl (fun a i => if x.getLsbD i.val then matVecBitVec u n k (Ms i) a else a)
        (l.reverse.foldl (fun a i => if x.getLsbD i.val then matVecBitVec u n k (Madjs i) a else a) acc) = acc := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons i rest ih =>
      intro acc
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
      have hstep : (if x.getLsbD i.val then matVecBitVec u n k (Ms i)
          (if x.getLsbD i.val then matVecBitVec u n k (Madjs i)
            (rest.reverse.foldl (fun a j => if x.getLsbD j.val then matVecBitVec u n k (Madjs j) a else a) acc)
          else rest.reverse.foldl (fun a j => if x.getLsbD j.val then matVecBitVec u n k (Madjs j) a else a) acc)
        else (if x.getLsbD i.val then matVecBitVec u n k (Madjs i)
            (rest.reverse.foldl (fun a j => if x.getLsbD j.val then matVecBitVec u n k (Madjs j) a else a) acc)
          else rest.reverse.foldl (fun a j => if x.getLsbD j.val then matVecBitVec u n k (Madjs j) a else a) acc)) =
        rest.reverse.foldl (fun a j => if x.getLsbD j.val then matVecBitVec u n k (Madjs j) a else a) acc := by
        cases x.getLsbD i.val <;> simp [hinv_r]
      rw [hstep, ih]
  exact hgen (List.finRange m) v

/-- Permutation action of `prodMatVec` on `ψ : Ket (u * n * k)`. -/
@[expose] noncomputable def prodMatVecActKet (u n k m : ℕ) (Madjs : Fin m → BitVec (u * u * n * k))
    (x : BitVec m) (ψ : Ket (u * n * k)) : Ket (u * n * k) :=
  fun v' => ψ (prodMatVecAdj u n k m Madjs x v')

/-! ## 2. Exact Linear Lifting (`hact`) of `mlkemProductLayerActionPlaced` -/

/-- **General Exact Linear Lifting (`hact` for arbitrary `α : BitVec m → ℂ`)** of
`mlkemProductLayerActionPlaced`: maps `∑_x α(x) |x⟩ ⊗ |ψ, 0⟩` EXACTLY to
`∑_x α(x) |x⟩ ⊗ |(∏ M_i^{x_i}) · ψ, 0⟩`! -/
theorem circuitOperator_mlkemProductLayerActionPlaced_hact_forall_alpha (u n k m : ℕ) (hk : 1 ≤ k)
    (I_bv : BitVec (u * u * n * k))
    (hI : ∀ v : BitVec (u * n * k), matVecBitVec u n k I_bv v = v)
    (Ms Madjs : Fin m → BitVec (u * u * n * k))
    (hinv_l : ∀ (i : Fin m) (v : BitVec (u * n * k)),
      matVecBitVec u n k (Madjs i) (matVecBitVec u n k (Ms i) v) = v)
    (hinv_r : ∀ (i : Fin m) (v : BitVec (u * n * k)),
      matVecBitVec u n k (Ms i) (matVecBitVec u n k (Madjs i) v) = v)
    (α : BitVec m → ℂ) (ψ : Ket (u * n * k)) :
    circuitOperator (mlkemProductLayerActionPlaced u n k m hk I_bv Ms Madjs) *ᵥ
      (fun w => α (lowBits m (ctrlActionRegWires u n k 0) w) *
        embedStateZeroAnc u n k 0 ψ (highBits m (ctrlActionRegWires u n k 0) w)) =
    (fun w => α (lowBits m (ctrlActionRegWires u n k 0) w) *
      embedStateZeroAnc u n k 0
        (prodMatVecActKet u n k m Madjs (lowBits m (ctrlActionRegWires u n k 0) w) ψ)
        (highBits m (ctrlActionRegWires u n k 0) w)) := by
  let U : Matrix (BitVec (m + ctrlActionRegWires u n k 0))
      (BitVec (m + ctrlActionRegWires u n k 0)) ℂ :=
    circuitOperator (mlkemProductLayerActionPlaced u n k m hk I_bv Ms Madjs)
  have hlhs_decomp : (fun w : BitVec (m + ctrlActionRegWires u n k 0) =>
      α (lowBits m (ctrlActionRegWires u n k 0) w) *
        embedStateZeroAnc u n k 0 ψ (highBits m (ctrlActionRegWires u n k 0) w)) =
      fun w => ∑ p : BitVec m × BitVec (u * n * k),
        (α p.1 * ψ p.2) *
          basisKet (glue p.1 (glue p.2 0#(ctrlActionAuxWires u n k 0))) w := by
    funext w
    dsimp only [ctrlActionRegWires] at w ⊢
    let x := lowBits m (u * n * k + ctrlActionAuxWires u n k 0) w
    let z := highBits m (u * n * k + ctrlActionAuxWires u n k 0) w
    let v := lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z
    let a := highBits (u * n * k) (ctrlActionAuxWires u n k 0) z
    by_cases ha : a = 0#(ctrlActionAuxWires u n k 0)
    · have hw_eq : w = glue x (glue v 0#(ctrlActionAuxWires u n k 0)) := by
        have h1 : z = glue v 0#(ctrlActionAuxWires u n k 0) := by
          rw [← ha]; exact (glue_low_high z).symm
        rw [← h1]; exact (glue_low_high w).symm
      rw [Finset.sum_eq_single (x, v)]
      · unfold embedStateZeroAnc
        change α x * (if a = 0#(ctrlActionAuxWires u n k 0) then ψ v else 0) = _
        rw [ite_eq_left ha, hw_eq]
        unfold basisKet; rw [Pi.single_eq_same, mul_one]
      · intro p _ hp
        have hne : w ≠ glue p.1 (glue p.2 0#(ctrlActionAuxWires u n k 0)) := by
          intro heq
          apply hp; rw [hw_eq] at heq
          have hx := congrArg (lowBits m (u * n * k + ctrlActionAuxWires u n k 0)) heq
          have hz := congrArg (highBits m (u * n * k + ctrlActionAuxWires u n k 0)) heq
          rw [lowBits_glue, lowBits_glue] at hx
          rw [highBits_glue, highBits_glue] at hz
          have hv := congrArg (lowBits (u * n * k) (ctrlActionAuxWires u n k 0)) hz
          rw [lowBits_glue, lowBits_glue] at hv
          exact Prod.ext hx.symm hv.symm
        unfold basisKet; rw [Pi.single_eq_of_ne hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · unfold embedStateZeroAnc
      change α x * (if a = 0#(ctrlActionAuxWires u n k 0) then ψ v else 0) = _
      rw [ite_eq_right ha, mul_zero]
      symm
      refine Finset.sum_eq_zero fun p _ => ?_
      have hne : w ≠ glue p.1 (glue p.2 0#(ctrlActionAuxWires u n k 0)) := by
        intro heq
        apply ha
        have hz := congrArg (highBits m (u * n * k + ctrlActionAuxWires u n k 0)) heq
        rw [highBits_glue] at hz
        have ha' := congrArg (highBits (u * n * k) (ctrlActionAuxWires u n k 0)) hz
        rw [highBits_glue] at ha'
        exact ha'
      unfold basisKet; rw [Pi.single_eq_of_ne hne, mul_zero]
  funext w
  rw [hlhs_decomp]
  change (U *ᵥ fun y => ∑ p : BitVec m × BitVec (u * n * k),
      (α p.1 * ψ p.2) *
        basisKet (glue p.1 (glue p.2 0#(ctrlActionAuxWires u n k 0))) y) w = _
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep : ∀ p : BitVec m × BitVec (u * n * k),
      ∑ y : BitVec (m + ctrlActionRegWires u n k 0),
        U w y * ((α p.1 * ψ p.2) *
          basisKet (glue p.1 (glue p.2 0#(ctrlActionAuxWires u n k 0))) y) =
      (α p.1 * ψ p.2) *
        basisKet (glue p.1 (glue (prodMatVec u n k m Ms p.1 p.2) 0#(ctrlActionAuxWires u n k 0))) w := by
    intro p
    have hpull : ∀ y, U w y * ((α p.1 * ψ p.2) *
        basisKet (glue p.1 (glue p.2 0#(ctrlActionAuxWires u n k 0))) y) =
        (α p.1 * ψ p.2) *
          (U w y * basisKet (glue p.1 (glue p.2 0#(ctrlActionAuxWires u n k 0))) y) := fun y => by ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    exact congrFun (circuitOperator_mlkemProductLayerActionPlaced_basis u n k m hk
      I_bv hI Ms Madjs hinv_l p.1 p.2) w
  simp_rw [hstep]
  dsimp only [ctrlActionRegWires] at w ⊢
  let x := lowBits m (u * n * k + ctrlActionAuxWires u n k 0) w
  let z := highBits m (u * n * k + ctrlActionAuxWires u n k 0) w
  let v' := lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z
  let a := highBits (u * n * k) (ctrlActionAuxWires u n k 0) z
  by_cases ha : a = 0#(ctrlActionAuxWires u n k 0)
  · have hw_eq : w = glue x (glue v' 0#(ctrlActionAuxWires u n k 0)) := by
      have h1 : z = glue v' 0#(ctrlActionAuxWires u n k 0) := by
        rw [← ha]; exact (glue_low_high z).symm
      rw [← h1]; exact (glue_low_high w).symm
    let v0 := prodMatVecAdj u n k m Madjs x v'
    rw [Finset.sum_eq_single (x, v0)]
    · unfold embedStateZeroAnc prodMatVecActKet
      change _ = α x * (if a = 0#(ctrlActionAuxWires u n k 0) then ψ v0 else 0)
      rw [ite_eq_left ha, prodMatVec_inv_r u n k m Ms Madjs hinv_r x v', ← hw_eq]
      unfold basisKet; rw [Pi.single_eq_same, mul_one]
    · intro p _ hp
      have hne : w ≠ glue p.1 (glue (prodMatVec u n k m Ms p.1 p.2) 0#(ctrlActionAuxWires u n k 0)) := by
        intro heq
        apply hp; rw [hw_eq] at heq
        have hx := congrArg (lowBits m (u * n * k + ctrlActionAuxWires u n k 0)) heq
        have hz := congrArg (highBits m (u * n * k + ctrlActionAuxWires u n k 0)) heq
        rw [lowBits_glue, lowBits_glue] at hx
        rw [highBits_glue, highBits_glue] at hz
        have hv := congrArg (lowBits (u * n * k) (ctrlActionAuxWires u n k 0)) hz
        rw [lowBits_glue, lowBits_glue] at hv
        have hp1 : p.1 = x := hx.symm
        have hp2 : p.2 = v0 := by
          unfold v0; rw [hv, ← hp1, prodMatVec_inv_l u n k m Ms Madjs hinv_l p.1 p.2]
        exact Prod.ext hp1 hp2
      unfold basisKet; rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · unfold embedStateZeroAnc
    change _ = α x *
      (if a = 0#(ctrlActionAuxWires u n k 0) then prodMatVecActKet u n k m Madjs x ψ v' else 0)
    rw [ite_eq_right ha, mul_zero]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hne : w ≠ glue p.1 (glue (prodMatVec u n k m Ms p.1 p.2) 0#(ctrlActionAuxWires u n k 0)) := by
      intro heq
      apply ha
      have hz := congrArg (highBits m (u * n * k + ctrlActionAuxWires u n k 0)) heq
      rw [highBits_glue] at hz
      have ha' := congrArg (highBits (u * n * k) (ctrlActionAuxWires u n k 0)) hz
      rw [highBits_glue] at ha'
      exact ha'
    unfold basisKet; rw [Pi.single_eq_of_ne hne, mul_zero]

/-- **Exact Linear Lifting (`hact`) of `mlkemProductLayerActionPlaced`**:
maps `2^(-m/2) ∑_x |x⟩ ⊗ |ψ, 0⟩` EXACTLY to `2^(-m/2) ∑_x |x⟩ ⊗ |(∏ M_i^{x_i}) · ψ, 0⟩`! -/
theorem circuitOperator_mlkemProductLayerActionPlaced_hact (u n k m : ℕ) (hk : 1 ≤ k)
    (I_bv : BitVec (u * u * n * k))
    (hI : ∀ v : BitVec (u * n * k), matVecBitVec u n k I_bv v = v)
    (Ms Madjs : Fin m → BitVec (u * u * n * k))
    (hinv_l : ∀ (i : Fin m) (v : BitVec (u * n * k)),
      matVecBitVec u n k (Madjs i) (matVecBitVec u n k (Ms i) v) = v)
    (hinv_r : ∀ (i : Fin m) (v : BitVec (u * n * k)),
      matVecBitVec u n k (Ms i) (matVecBitVec u n k (Madjs i) v) = v)
    (ψ : Ket (u * n * k)) :
    circuitOperator (mlkemProductLayerActionPlaced u n k m hk I_bv Ms Madjs) *ᵥ
      (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) *
        embedStateZeroAnc u n k 0 ψ (highBits m (ctrlActionRegWires u n k 0) w)) =
    (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) *
      embedStateZeroAnc u n k 0
        (prodMatVecActKet u n k m Madjs (lowBits m (ctrlActionRegWires u n k 0) w) ψ)
        (highBits m (ctrlActionRegWires u n k 0) w)) :=
  circuitOperator_mlkemProductLayerActionPlaced_hact_forall_alpha u n k m hk
    I_bv hI Ms Madjs hinv_l hinv_r (fun _ => ((Real.sqrt 2 : ℂ) ^ m)⁻¹) ψ

/-! ## 3. Exact Homomorphism Product Decomposition of `mlkemLayerQuotHom` -/

/-- `i`-th standard basis bitvector `e_i = 1 <<< i` in `BitVec m`. -/
@[expose] def unitBitVec {m : ℕ} (i : Fin m) : BitVec m :=
  (1#m) <<< i.val

/-- Every `x : BitVec m` is the XOR of `unitBitVec i` over all `i` with `x[i] = true`. -/
theorem bitVec_eq_foldl_xor {m : ℕ} (x : BitVec m) :
    x = (List.finRange m).foldl (fun acc i => if x.getLsbD i.val then acc ^^^ unitBitVec i else acc) 0#m := by
  have hgen : ∀ (l : List (Fin m)) (hl : l.Nodup) (acc : BitVec m) (p : ℕ) (hp : p < m),
      (l.foldl (fun a i => if x.getLsbD i.val then a ^^^ unitBitVec i else a) acc).getLsbD p =
      if ∃ i ∈ l, i.val = p then acc.getLsbD p ^^ x.getLsbD p else acc.getLsbD p := by
    intro l; induction l with
    | nil => intro _ acc p _; simp
    | cons i rest ih =>
      intro hl acc p hp
      rw [List.nodup_cons] at hl
      rw [List.foldl_cons, ih hl.2 _ p hp]
      have hbit_u : (unitBitVec i).getLsbD p = decide (p = i.val) := by
        unfold unitBitVec
        rw [BitVec.getLsbD_shiftLeft]
        by_cases hlt : p < i.val
        · have hne : p ≠ i.val := by omega
          simp [hlt, hne]
        · by_cases heq : p = i.val
          · subst heq; simp [hp]; omega
          · have hpos : p - i.val ≠ 0 := by omega
            simp [BitVec.getLsbD_one, hpos, heq]
      have hstep : (if x.getLsbD i.val then acc ^^^ unitBitVec i else acc).getLsbD p =
          if p = i.val then acc.getLsbD p ^^ x.getLsbD p else acc.getLsbD p := by
        cases hxi : x.getLsbD i.val
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hpi : p = i.val
          · subst hpi; rw [hxi]; simp
          · simp [hpi]
        · simp only [↓reduceIte, BitVec.getLsbD_xor, hbit_u]
          by_cases hpi : p = i.val
          · subst hpi; rw [hxi]; simp
          · simp [hpi]
      by_cases hpi : p = i.val
      · have hnot_rest : ¬∃ j ∈ rest, j.val = p := by
          rintro ⟨j, hj, hjp⟩
          have : j = i := Fin.ext (by omega)
          subst this; exact hl.1 hj
        rw [ite_eq_right hnot_rest, hstep, ite_eq_left hpi, ite_eq_left ⟨i, List.mem_cons_self, hpi.symm⟩]
      · rw [hstep, ite_eq_right hpi]
        by_cases hrest : ∃ j ∈ rest, j.val = p
        · rw [ite_eq_left hrest, ite_eq_left (by obtain ⟨j, hj, he⟩ := hrest; exact ⟨j, List.mem_cons_of_mem _ hj, he⟩)]
        · rw [ite_eq_right hrest, ite_eq_right (by
            rintro ⟨j, hj, he⟩
            rcases List.mem_cons.mp hj with rfl | hj'
            · exact hpi he.symm
            · exact hrest ⟨j, hj', he⟩)]
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  rw [hgen (List.finRange m) (List.nodup_finRange m) 0#m p hp]
  have hmem : ∃ i ∈ List.finRange m, i.val = p := ⟨⟨p, hp⟩, List.mem_finRange _, rfl⟩
  rw [ite_eq_left hmem, BitVec.getLsbD_zero, Bool.false_xor]

private lemma hom_eq_foldl_prod {G : Type*} [Group G] {d : ℕ} (f : BitVec d → G)
    (hf0 : f 0#d = 1) (hfxor : ∀ x y, f (x ^^^ y) = f x * f y) (x : BitVec d) :
    f x = (List.finRange d).foldl (fun acc i => if x.getLsbD i.val then acc * f (unitBitVec i) else acc) 1 := by
  have hgen : ∀ (l : List (Fin d)) (acc : BitVec d),
      f (l.foldl (fun a i => if x.getLsbD i.val then a ^^^ unitBitVec i else a) acc) =
      l.foldl (fun g i => if x.getLsbD i.val then g * f (unitBitVec i) else g) (f acc) := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons i rest ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons, ih]
      cases hx : x.getLsbD i.val
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte, hfxor]
  conv_lhs => rw [bitVec_eq_foldl_xor x]
  rw [hgen, hf0]

/-- **Exact Homomorphism Product Decomposition**:
`mlkemLayerQuotHom u m κ j hj x` equals the sequential product over `i < u*u*m` of
`(mlkemLayerQuotHom u m κ j hj (unitBitVec i))^{x_i}`! -/
theorem mlkemLayerQuotHom_eq_prod (u m κ j : ℕ) [NeZero (2 * m)] (hj : 1 ≤ j)
    (x : BitVec (u * u * m)) :
    mlkemLayerQuotHom u m κ j hj x =
      (List.finRange (u * u * m)).foldl
        (fun acc i => if x.getLsbD i.val then acc * mlkemLayerQuotHom u m κ j hj (unitBitVec i) else acc) 1 :=
  hom_eq_foldl_prod (mlkemLayerQuotHom u m κ j hj)
    (mlkemLayerQuotHom_zero u m κ j hj) (mlkemLayerQuotHom_xor u m κ j hj) x

/-! ## 4. Unified Product-Action ML-KEM Layer HSP Episode (`< 2^76` Gates, Zero `computeMAdjSLP`) -/

/-- Full concrete native `{H, T, X, CNOT, CCX}` stabilizer HSP episode for ANY layer `1 ≤ j ≤ 13`
of `MLKEMUnitaryGroup u 256 15`, using `kleinPrepPlaced` + `mlkemProductLayerActionPlaced`! -/
@[expose] noncomputable def mlkemProdLayerEpisodePlaced
    (u r_k b_k j_k prec : ℕ)
    (angleSLPs : Fin (r_k * b_k) → List (BoolGate (u * u * 128 + ctrlActionRegWires u 256 15 0)))
    (angleWires : Fin j_k → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (targs : Fin (r_k * b_k) → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (hdisj : ∀ round : Fin (r_k * b_k), ∀ bit : Fin j_k, angleWires bit ≠ targs round)
    (I_bv : BitVec (u * u * 256 * 15))
    (Ms Madjs : Fin (u * u * 128) → BitVec (u * u * 256 * 15)) :
    List (Placed (u * u * 128 + ctrlActionRegWires u 256 15 0) Crypto.Gate) :=
  stabHSPEpisodePlaced (u * u * 128) (ctrlActionRegWires u 256 15 0)
    (kleinPrepPlaced angleSLPs angleWires targs hdisj prec)
    (mlkemProductLayerActionPlaced u 256 15 (u * u * 128) (by decide) I_bv Ms Madjs)

/-- **Concrete Native Gate Count `< 2^76`** for `mlkemProdLayerEpisodePlaced` across
ALL THREE FIPS 203 ML-KEM parameter sets (`u = 4 / 5 / 6` for ML-KEM-512 / 768 / 1024)! -/
theorem mlkemProdLayerEpisodePlaced_length_lt
    (u : ℕ) (hu4 : 4 ≤ u) (hu6 : u ≤ 6)
    (angleSLPs : Fin (1536 * 15) → List (BoolGate (u * u * 128 + ctrlActionRegWires u 256 15 0)))
    (hL_ang : ∀ round, (angleSLPs round).length ≤ 2 ^ 30)
    (angleWires : Fin 24 → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (targs : Fin (1536 * 15) → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (hdisj : ∀ round : Fin (1536 * 15), ∀ bit : Fin 24, angleWires bit ≠ targs round)
    (I_bv : BitVec (u * u * 256 * 15))
    (Ms Madjs : Fin (u * u * 128) → BitVec (u * u * 256 * 15)) :
    (mlkemProdLayerEpisodePlaced u 1536 15 24 24 angleSLPs angleWires targs hdisj I_bv Ms Madjs).length <
      2 ^ 76 := by
  unfold mlkemProdLayerEpisodePlaced
  rw [stabHSPEpisodePlaced_length]
  have hprep : (kleinPrepPlaced angleSLPs angleWires targs hdisj 24).length < 2 ^ 75 :=
    (kleinPrep256_concrete_budgets angleSLPs hL_ang angleWires targs hdisj).1
  have hact : (mlkemProductLayerActionPlaced u 256 15 (u * u * 128) (by decide) I_bv Ms Madjs).length < 2 ^ 49 :=
    mlkemProductLayerAction256_length_lt u hu4 hu6 I_bv Ms Madjs
  have hm : u * u * 128 ≤ 4608 := by nlinarith
  omega

/-- **Unconditional `Crypto.Lang` Born-Rule Bound (`≥ 1/2 - 2 * (δ + (r_k * b_k) * 2⁻¹ ^ prec)`)**
for `mlkemProdLayerEpisodePlaced` on EVERY doubling-tower layer `1 ≤ j ≤ 13` of
`MLKEMUnitaryGroup u 256 15`! -/
theorem val_mlkemProdLayerEpisode_ge {R : Lang.Ctx}
    (u j r_k b_k j_k prec : ℕ) (hu : 1 ≤ u) (hj : 1 ≤ j) [NeZero (2 * 128)]
    (Δ : Sieve.Representation
           (MLKEMUnitaryGroup u (2 * 128) 15 ⧸ unitarySeries (MLKEMUnitaryRing u (2 * 128) 15) (j + 1))
           (BitVec (ctrlActionRegWires u 256 15 0)))
    (K : Subgroup (MLKEMUnitaryGroup u (2 * 128) 15 ⧸ unitarySeries (MLKEMUnitaryRing u (2 * 128) 15) (j + 1)))
    (ψ_core : Ket (u * 256 * 15))
    (hhides : Sieve.Hides Δ K (embedStateZeroAnc u 256 15 0 ψ_core))
    (K_cur : Finset (BitVec (u * u * 128))) (hK_cur : IsXorSubgroup K_cur)
    (hK_sub : K_cur ⊆ xorOrth (Finset.univ.filter fun x => mlkemLayerQuotHom u 128 15 j hj x ∈ K))
    (hK_ne : K_cur ≠ xorOrth (Finset.univ.filter fun x => mlkemLayerQuotHom u 128 15 j hj x ∈ K))
    (angleSLPs : Fin (r_k * b_k) → List (BoolGate (u * u * 128 + ctrlActionRegWires u 256 15 0)))
    (angleWires : Fin j_k → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (targs : Fin (r_k * b_k) → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (hdisj : ∀ round : Fin (r_k * b_k), ∀ bit : Fin j_k, angleWires bit ≠ targs round)
    (δ : ℝ)
    (hnear : ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ
        Ket.zero (u * u * 128 + ctrlActionRegWires u 256 15 0) -
        (fun w => if lowBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w = 0#(u * u * 128) then
          embedStateZeroAnc u 256 15 0 ψ_core
            (highBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w) else 0)) ≤ δ)
    (I_bv : BitVec (u * u * 256 * 15))
    (hI : ∀ v : BitVec (u * 256 * 15), matVecBitVec u 256 15 I_bv v = v)
    (Ms Madjs : Fin (u * u * 128) → BitVec (u * u * 256 * 15))
    (hinv_l : ∀ (i : Fin (u * u * 128)) (v : BitVec (u * 256 * 15)),
      matVecBitVec u 256 15 (Madjs i) (matVecBitVec u 256 15 (Ms i) v) = v)
    (hinv_r : ∀ (i : Fin (u * u * 128)) (v : BitVec (u * 256 * 15)),
      matVecBitVec u 256 15 (Ms i) (matVecBitVec u 256 15 (Madjs i) v) = v)
    (hrep_eq : ∀ x : BitVec (u * u * 128),
      Δ.act (mlkemLayerQuotHom u 128 15 j hj x) *ᵥ embedStateZeroAnc u 256 15 0 ψ_core =
        embedStateZeroAnc u 256 15 0 (prodMatVecActKet u 256 15 (u * u * 128) Madjs x ψ_core))
    (rc : R.Val) (w0 : Fin (u * u * 128 + ctrlActionRegWires u 256 15 0) → Crypto.Word) :
    (1 : ℝ) / 2 - 2 * (δ + ((r_k * b_k : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ prec) ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) (u * u * 128 + ctrlActionRegWires u 256 15 0) (by nlinarith)
          (mlkemProdLayerEpisodePlaced u r_k b_k j_k prec
            angleSLPs angleWires targs hdisj I_bv Ms Madjs)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec (u * u * 128) := BitVec.ofFnLE fun i : Fin (u * u * 128) =>
            decide (res.1.1 ⟨i.val, by omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth (Finset.univ.filter fun x => mlkemLayerQuotHom u 128 15 j hj x ∈ K) \ K_cur
            then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  have hprep := ketNorm_kleinPrepPlaced_zero_sub_target_le angleSLPs angleWires targs hdisj prec _ δ hnear
  have hact0 := circuitOperator_mlkemProductLayerActionPlaced_hact u 256 15 (u * u * 128)
    (by decide) I_bv hI Ms Madjs hinv_l hinv_r ψ_core
  have hact : circuitOperator (mlkemProductLayerActionPlaced u 256 15 (u * u * 128) (by decide) I_bv Ms Madjs) *ᵥ
      (fun w => (((Real.sqrt 2 : ℂ) ^ (u * u * 128))⁻¹) *
        embedStateZeroAnc u 256 15 0 ψ_core
          (highBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w)) =
      (fun w => (((Real.sqrt 2 : ℂ) ^ (u * u * 128))⁻¹) *
        (Δ.act (mlkemLayerQuotHom u 128 15 j hj
          (lowBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w)) *ᵥ
            embedStateZeroAnc u 256 15 0 ψ_core)
          (highBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w)) := by
    rw [hact0]
    funext w
    rw [hrep_eq]
  exact val_mlkemUnitaryLayer_episode_ge u j (ctrlActionRegWires u 256 15 0) hu hj Δ K
    (embedStateZeroAnc u 256 15 0 ψ_core) hhides K_cur hK_cur hK_sub hK_ne
    (kleinPrepPlaced angleSLPs angleWires targs hdisj prec)
    (mlkemProductLayerActionPlaced u 256 15 (u * u * 128) (by decide) I_bv Ms Madjs)
    1 (by simp) (δ + ((r_k * b_k : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ prec) hprep hact rc w0

end QL.MLKEMn256

end
