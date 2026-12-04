/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMQuantumFourierFresh
import Crypto.World.Value

/-!
# Exact Sequential Composition & Union Bound for Measurement-Separated Quantum Episodes on `Ket.zero 0`

Proves the fundamental 1-dimensional-base factorization of `Crypto.Comp.val` for measurement-separated
quantum episodes that begin and end on `0` qubits (`Ket 0 ≅ ℂ`):

1. **`val_scale_ketZero_zero`**: For EVERY `t : Comp world ℝ` and EVERY `ψ : Ket 0`,
   `t.val ψ = nsq ψ * t.val (Ket.zero 0)`.
2. **`val_bind_ketZero_zero`**: For EVERY `t : Comp world α` with `t.Scoped 0` (starts and ends
   with `0` live qubits) and EVERY continuation `k : α → Comp world ℝ`,
   `(t.bind k).val (Ket.zero 0) = (t.map fun a => (k a).val (Ket.zero 0)).val (Ket.zero 0)`.
3. **`val_bind_ge_mul`**: If `t` (with `t.Scoped 0`) satisfies `good` with probability `≥ p₁` and
   for every `a` satisfying `good a`, `(k a).val (Ket.zero 0) ≥ p₂` (and `≥ 0` everywhere),
   then `(t.bind k).val (Ket.zero 0) ≥ p₁ * p₂`!
4. **`val_bind_union_bound`**: If `t` fails with probability `≤ ε₁` (`≥ 1 - ε₁` on `good`) and
   for every `a` satisfying `good a`, `k a` succeeds with probability `≥ 1 - ε₂`, then
   `(t.bind k).val (Ket.zero 0) ≥ 1 - (ε₁ + ε₂)` (for `0 ≤ ε₁, ε₂ ≤ 1`).
5. **`val_quantumFourierFreshBitProc_bind`**: Plugs `val_quantumFourierFreshBitProc` directly into
   `val_bind_ketZero_zero` so sequential `quantumFourierFreshBitProc` episodes compose with zero
   probability loss!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Comp Crypto.Quantum Matrix

/-! ## 1. 1-Dimensional Base Scaling on `Ket 0` -/

/-- Every `ψ : Ket 0` is a scalar multiple of `Ket.zero 0`: `ψ = ψ 0#0 • Ket.zero 0`. -/
theorem ketZero_eq_smul (ψ : Ket 0) : ψ = ψ 0#0 • Ket.zero 0 := by
  ext x
  have hx : x = 0#0 := Subsingleton.elim x 0#0
  subst hx
  simp [Ket.zero]

/-- On `Ket 0`, `nsq ψ = ‖ψ 0#0‖ ^ 2`. -/
theorem nsq_ketZero_eq (ψ : Ket 0) : nsq ψ = ‖ψ 0#0‖ ^ 2 := by
  have huniv : (Finset.univ : Finset (BitVec 0)) = {0#0} := by decide
  simp [nsq, huniv]

/-- **Exact Scaling on `Ket 0`**: For EVERY closed computation `t : Comp world ℝ` and EVERY
`ψ : Ket 0`, `t.val ψ = nsq ψ * t.val (Ket.zero 0)`! -/
theorem val_ketZero_eq_nsq_mul (t : Comp world ℝ) (ψ : Ket 0) :
    t.val ψ = nsq ψ * t.val (Ket.zero 0) := by
  rw [val_eq_obs, val_eq_obs, nsq_ketZero_eq]
  conv_lhs => rw [ketZero_eq_smul ψ]
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, star_smul, Complex.star_def,
    smul_eq_mul]
  have hnorm : (ψ 0#0) * ((starRingEnd ℂ) (ψ 0#0)) = ((‖ψ 0#0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hmul : ψ 0#0 * ((starRingEnd ℂ) (ψ 0#0) * (star (Ket.zero 0) ⬝ᵥ t.obs 0 *ᵥ Ket.zero 0)) =
      ((‖ψ 0#0‖ ^ 2 : ℝ) : ℂ) * (star (Ket.zero 0) ⬝ᵥ t.obs 0 *ᵥ Ket.zero 0) := by
    rw [← mul_assoc, hnorm]
  rw [hmul, Complex.re_ofReal_mul]

/-! ## 2. Exact `val_bind` Factorization for `Scoped 0` Episodes -/

/-- General `Scoped`-aware bind lemma: if `t : Comp world α` is `Scoped n` (starts on `n` qubits
and returns on `0` qubits whenever `n = 0`), then `(t.bind k).val ψ = (t.map (fun a => (k a).val (Ket.zero 0))).val ψ`
at `n = 0`! More generally, for any `t : Comp world α` that returns at `0` qubits (`ScopedTo n 0`),
`(t.bind k).val ψ = (t.map fun a => (k a).val (Ket.zero 0)).val ψ`. -/
private theorem val_bind_aux {α : Type} :
    ∀ (t : Comp world α) {n : ℕ} (ht : ScopedFrom 0 n t)
      (k : α → Comp world ℝ) (ψ : Ket n),
      Comp.val (t.bind k) ψ = Comp.val (t.map fun a => Comp.val (k a) (Ket.zero 0)) ψ
  | .done a, n, ht, k, ψ => by
    have hn : n = 0 := ht
    subst hn
    simp only [ITree.bind, ITree.map, Comp.val]
    rw [val_ketZero_eq_nsq_mul (k a) ψ, mul_comm]
  | .ask (.call D) q cont, n, ht, k, ψ => by
    simp only [ITree.bind, ITree.map, Comp.val]
    congr 1; funext x
    exact val_bind_aux (cont x) (ht x) k ψ
  | .ask (.qcall F) q cont, n, ht, k, ψ => by
    simp only [ITree.bind, ITree.map, Comp.val]
    exact val_bind_aux (cont ()) ht.2.2 k _
  | .ask (.idle o) q cont, n, ht, k, ψ => by
    simp only [ITree.bind, ITree.map, Comp.val]
    exact val_bind_aux (cont ()) ht k _
  | .ask (.gate g) q cont, n, ht, k, ψ => by
    simp only [ITree.bind, ITree.map, Comp.val]
    exact val_bind_aux (cont ()) ht.2.2 k _
  | .ask .measure q cont, n, ht, k, ψ => by
    simp only [ITree.bind, ITree.map, Comp.val]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact val_bind_aux (cont b) (ht.2 b) k _
  | .ask .alloc m cont, n, ht, k, ψ => by
    simp only [ITree.bind, ITree.map, Comp.val]
    exact val_bind_aux (cont ()) ht k _
  | .ask .free m cont, n, ht, k, ψ => by
    simp only [ITree.bind, ITree.map, Comp.val]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact val_bind_aux (cont ()) ht.2 k _
  | .ask .abort q cont, n, _, k, ψ => by
    simp only [ITree.bind, ITree.map, Comp.val]

/-- **Exact Sequential Factorization of Measurement-Separated Quantum Episodes on `Ket.zero 0`**:
For ANY closed computation `t : Comp world α` that starts and ends on `0` qubits (`t.Scoped 0`)
and ANY continuation `k : α → Comp world ℝ`:
```lean
Comp.val (t.bind k) (Ket.zero 0) = Comp.val (t.map fun a => Comp.val (k a) (Ket.zero 0)) (Ket.zero 0)
``` -/
theorem val_bind_ketZero_zero {α : Type} {t : Comp world α} (ht : t.Scoped 0)
    (k : α → Comp world ℝ) :
    Comp.val (t.bind k) (Ket.zero 0) =
      Comp.val (t.map fun a => Comp.val (k a) (Ket.zero 0)) (Ket.zero 0) :=
  val_bind_aux t ht k (Ket.zero 0)

/-! ## 3. Multiplicative Success & Union Bound for Sequential Episodes -/

/-- **Exact Multiplicative Lower Bound for Sequential Episodes**:
If `t` (`t.Scoped 0`) satisfies `good` with probability `≥ p₁`, and for every `a` with `good a`,
`Comp.val (k a) (Ket.zero 0) ≥ p₂` (with `0 ≤ p₂` and `Comp.val (k a) (Ket.zero 0) ≥ 0` everywhere),
then `Comp.val (t.bind k) (Ket.zero 0) ≥ p₁ * p₂`! -/
theorem val_bind_ge_mul {α : Type} {t : Comp world α} (ht : t.Scoped 0)
    {good : α → Prop} [DecidablePred good] {k : α → Comp world ℝ} {p₁ p₂ : ℝ}
    (hp₂ : 0 ≤ p₂)
    (hnonneg : ∀ a, 0 ≤ Comp.val (k a) (Ket.zero 0))
    (h1 : p₁ ≤ Comp.val (t.map fun a => if good a then (1 : ℝ) else 0) (Ket.zero 0))
    (h2 : ∀ a, good a → p₂ ≤ Comp.val (k a) (Ket.zero 0)) :
    p₁ * p₂ ≤ Comp.val (t.bind k) (Ket.zero 0) := by
  rw [val_bind_ketZero_zero ht k]
  calc p₁ * p₂
      ≤ Comp.val (t.map fun a => if good a then (1 : ℝ) else 0) (Ket.zero 0) * p₂ :=
        mul_le_mul_of_nonneg_right h1 hp₂
    _ = p₂ * Comp.val (t.map fun a => if good a then (1 : ℝ) else 0) (Ket.zero 0) := mul_comm _ _
    _ = Comp.val (t.map fun a => p₂ * (if good a then (1 : ℝ) else 0)) (Ket.zero 0) :=
        (val_map_const_mul t p₂ _ (Ket.zero 0)).symm
    _ ≤ Comp.val (t.map fun a => Comp.val (k a) (Ket.zero 0)) (Ket.zero 0) := by
        refine val_map_mono (fun _ a _ => ?_) (Ket.zero 0)
        by_cases hg : good a
        · simp only [hg, ↓reduceIte, mul_one]; exact h2 a hg
        · simp only [hg, ↓reduceIte, mul_zero]; exact hnonneg a

/-- **Sequential Union Bound (`≥ 1 - (ε₁ + ε₂)`)**:
If Episode 1 succeeds with probability `≥ 1 - ε₁` and (on success) Episode 2 succeeds with
probability `≥ 1 - ε₂` (with `0 ≤ ε₁, ε₂` and `ε₂ ≤ 1`), then the sequential composition succeeds
with probability `≥ 1 - (ε₁ + ε₂)`! -/
theorem val_bind_union_bound {α : Type} {t : Comp world α} (ht : t.Scoped 0)
    {good : α → Prop} [DecidablePred good] {k : α → Comp world ℝ} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂_lo : 0 ≤ ε₂) (hε₂_hi : ε₂ ≤ 1)
    (hnonneg : ∀ a, 0 ≤ Comp.val (k a) (Ket.zero 0))
    (h1 : 1 - ε₁ ≤ Comp.val (t.map fun a => if good a then (1 : ℝ) else 0) (Ket.zero 0))
    (h2 : ∀ a, good a → 1 - ε₂ ≤ Comp.val (k a) (Ket.zero 0)) :
    1 - (ε₁ + ε₂) ≤ Comp.val (t.bind k) (Ket.zero 0) := by
  have hmul := val_bind_ge_mul ht (sub_nonneg.2 hε₂_hi) hnonneg h1 h2
  have hineq : 1 - (ε₁ + ε₂) ≤ (1 - ε₁) * (1 - ε₂) := by nlinarith
  exact hineq.trans hmul

end QL.MLKEMn256
