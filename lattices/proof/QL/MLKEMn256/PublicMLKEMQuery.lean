/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.CMModuleSieve
public import QL.P01.MLWE.Uniform
public import QL.P01.MLWE.Decode
public import QL.P01.MLWE.Decode

/-!
# `q`-ary Basis Gram-Schmidt Bounds, `Negacyclic ℤ n` Module Invariance, and `Rsq = 3329^2` `sz` Bounds

For any integer block matrix `M : Matrix (Fin m × Fin n) (Fin d × Fin n) ℤ` and modulus `1 ≤ q`:

1. **`qaryBasis`** & **`qaryDualBasis`**: Explicit `q`-ary primal and dual bases on
   `ModCoord d m n = (Fin d ⊕ Fin m) × Fin n`.
2. **`qaryBasis_gsNormSq_le`**, **`qaryDualBasis_gsNormSq_le`**, & **`qary_Rsq_le_sq`**: Proves
   `gsNormSq 1 (qaryBasis q M) ≤ q ^ 2`, `gsNormSq 1 (qaryDualBasis q M) ≤ 1`, and their product
   `≤ q ^ 2` deterministically for every `M` and `1 ≤ q`.
3. **`mlkemPublicModLattice`**: Constructs the `Negacyclic ℤ n`-submodule
   `{(x, y) ∈ R^d × R^m : y ≡ A x (mod q)}` for any `A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)`.
4. **`mlkemQary_deterministic_sz_bounds`**: Proves `kap (3329 ^ 2) = 15` and `QL.Adjoint.sz`
   starting-state counts at `D = u ^ 2 * 256` and `Rsq = 3329 ^ 2` for `u ∈ {4, 6, 8}`.
-/

@[expose] public section

namespace QL.MLKEMn256

open Matrix QL.Pair QL.Adjoint QL.Eight

/-! ## 1. Public `q`-ary Basis & Dual Basis for Any Integer Block Matrix `M` -/

section Qary

variable {d m n : ℕ} (q : ℕ) (M : Matrix (Fin m × Fin n) (Fin d × Fin n) ℤ)

/-- Coordinate type `(Fin d ⊕ Fin m) × Fin n` for a `(d + m)`-module lattice over a rank-`n` ring. -/
abbrev ModCoord (d m n : ℕ) : Type := (Fin d ⊕ Fin m) × Fin n

/-- Explicit `q`-ary primal basis of `Λ_M = { (x, y) ∈ ℤ^{dn} × ℤ^{mn} : y ≡ M x (mod q) }`,
ordered with the `m * n` orthogonal `(0, q • e_j)` vectors first, followed by the `d * n`
`(e_i, M e_i)` vectors. -/
def qaryBasis : Fin (m * n + d * n) → ModCoord d m n → ℚ := fun idx =>
  if h : idx.1 < m * n then
    let j : Fin m × Fin n := finProdFinEquiv.symm ⟨idx.1, h⟩
    fun c => match c.1 with
      | Sum.inl _ => 0
      | Sum.inr a => if (a, c.2) = j then (q : ℚ) else 0
  else
    let i : Fin d × Fin n := finProdFinEquiv.symm ⟨idx.1 - m * n, by omega⟩
    fun c => match c.1 with
      | Sum.inl a => if (a, c.2) = i then 1 else 0
      | Sum.inr a => (M (a, c.2) i : ℚ)

/-- Explicit `q`-ary dual basis of `Λ_M^♯`, ordered with the `d * n` orthogonal `(e_i, 0)` vectors
first, followed by the `m * n` `(-(1/q) Mᵀ e_j, (1/q) e_j)` vectors. -/
def qaryDualBasis : Fin (d * n + m * n) → ModCoord d m n → ℚ := fun idx =>
  if h : idx.1 < d * n then
    let i : Fin d × Fin n := finProdFinEquiv.symm ⟨idx.1, h⟩
    fun c => match c.1 with
      | Sum.inl a => if (a, c.2) = i then 1 else 0
      | Sum.inr _ => 0
  else
    let j : Fin m × Fin n := finProdFinEquiv.symm ⟨idx.1 - d * n, by omega⟩
    fun c => match c.1 with
      | Sum.inl a => -(M j (a, c.2) : ℚ) / (q : ℚ)
      | Sum.inr a => if (a, c.2) = j then (1 : ℚ) / (q : ℚ) else 0

/-- Helper: `quad 1 v = ∑ c, (v c)^2`. -/
private lemma quad_one_eq {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℚ) :
    quad (1 : Matrix ι ι ℚ) v = ∑ c, (v c) ^ 2 := by
  simp [quad, Matrix.bilin_apply, Matrix.one_mulVec, dotProduct, sq]

/-- Deterministic Gram-Schmidt norm bound for the `q`-ary primal basis:
`gsNormSq 1 (qaryBasis q M) ≤ q ^ 2` for EVERY integer matrix `M` and EVERY `1 ≤ q`. -/
theorem qaryBasis_gsNormSq_le (hq : 1 ≤ q) :
    gsNormSq (1 : Matrix (ModCoord d m n) (ModCoord d m n) ℚ) (qaryBasis q M) ≤ (q : ℚ) ^ 2 := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [gsNormSq_le_iff]
  refine ⟨by positivity, fun idx => ?_⟩
  by_cases h : idx.1 < m * n
  · -- First m*n vectors have norm^2 = q^2
    have hle := quad_gs_le (Matrix.PosDef.one (n := ModCoord d m n)) (qaryBasis q M) idx
    have hnorm : quad (1 : Matrix (ModCoord d m n) (ModCoord d m n) ℚ) (qaryBasis q M idx) = (q : ℚ) ^ 2 := by
      rw [quad_one_eq]
      set j : Fin m × Fin n := finProdFinEquiv.symm ⟨idx.1, h⟩
      have hsingle : ∀ c : ModCoord d m n, (qaryBasis q M idx c) ^ 2 =
          if c = (Sum.inr j.1, j.2) then (q : ℚ) ^ 2 else 0 := by
        intro c
        simp only [qaryBasis, h, ↓reduceDIte]
        cases c with
        | mk s t =>
          cases s with
          | inl a => simp
          | inr a =>
            change (if (a, t) = j then (q : ℚ) else 0) ^ 2 =
              if ((Sum.inr a, t) : ModCoord d m n) = (Sum.inr j.1, j.2) then (q : ℚ) ^ 2 else 0
            by_cases heq : (a, t) = j
            · have hc : ((Sum.inr a, t) : ModCoord d m n) = (Sum.inr j.1, j.2) := by
                rcases j with ⟨j1, j2⟩; cases heq; rfl
              simp [heq, hc]
            · have hc : ((Sum.inr a, t) : ModCoord d m n) ≠ (Sum.inr j.1, j.2) := by
                intro h'; apply heq; rcases j with ⟨j1, j2⟩; simp_all
              simp [heq, hc]
      simp [hsingle]
    exact hle.trans_eq hnorm
  · -- Remaining d*n vectors: subtract the m-component, which lies in span of earlier m*n vectors
    let i : Fin d × Fin n := finProdFinEquiv.symm ⟨idx.1 - m * n, by omega⟩
    let u : ModCoord d m n → ℚ :=
      ∑ j : Fin m × Fin n, ((M j i : ℚ) / (q : ℚ)) •
        qaryBasis q M ⟨(finProdFinEquiv j).1, by have := (finProdFinEquiv j).2; omega⟩
    have hu_mem : u ∈ Submodule.span ℚ (qaryBasis q M '' Set.Iio idx) := by
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨⟨(finProdFinEquiv j).1, by have := (finProdFinEquiv j).2; omega⟩, ?_, rfl⟩
      change (finProdFinEquiv j).1 < idx.1
      have := (finProdFinEquiv j).2
      omega
    have hgs := (LinearMap.BilinForm.isGramSchmidt_gramSchmidt
      (Matrix.PosDef.one (n := ModCoord d m n)).isInner.isAnisotropic (qaryBasis q M) idx).le
      (Matrix.PosDef.one (n := ModCoord d m n)).isInner hu_mem
    have hsub : quad (1 : Matrix (ModCoord d m n) (ModCoord d m n) ℚ) (qaryBasis q M idx - u) = 1 := by
      rw [quad_one_eq]
      have hval : ∀ c : ModCoord d m n, (qaryBasis q M idx - u) c =
          if c = (Sum.inl i.1, i.2) then 1 else 0 := by
        intro c
        simp only [Pi.sub_apply, u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        cases c with
        | mk s t =>
          cases s with
          | inl a =>
            have hsum0 : ∑ j : Fin m × Fin n, (M j i : ℚ) / (q : ℚ) *
                qaryBasis q M ⟨(finProdFinEquiv j).1, by have := (finProdFinEquiv j).2; omega⟩
                  (Sum.inl a, t) = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              have hj : (finProdFinEquiv j).1 < m * n := (finProdFinEquiv j).2
              simp only [qaryBasis, hj, ↓reduceDIte, mul_zero]
            rw [hsum0, sub_zero]
            simp only [qaryBasis, h, ↓reduceDIte]
            by_cases heq : (a, t) = i
            · have hc : ((Sum.inl a, t) : ModCoord d m n) = (Sum.inl i.1, i.2) := by
                rcases i with ⟨i1, i2⟩; cases heq; rfl
              simp [heq, hc, i]
            · have hc : ((Sum.inl a, t) : ModCoord d m n) ≠ (Sum.inl i.1, i.2) := by
                intro h'; apply heq; rcases i with ⟨i1, i2⟩; simp_all
              simp [heq, hc, i]
          | inr a =>
            have hsum : ∑ j : Fin m × Fin n, (M j i : ℚ) / (q : ℚ) *
                qaryBasis q M ⟨(finProdFinEquiv j).1, by have := (finProdFinEquiv j).2; omega⟩
                  (Sum.inr a, t) = (M (a, t) i : ℚ) := by
              have hterm : ∀ j : Fin m × Fin n,
                  (M j i : ℚ) / (q : ℚ) *
                    qaryBasis q M ⟨(finProdFinEquiv j).1, by have := (finProdFinEquiv j).2; omega⟩
                      (Sum.inr a, t) = if j = (a, t) then (M (a, t) i : ℚ) else 0 := by
                intro j
                have hj : (finProdFinEquiv j).1 < m * n := (finProdFinEquiv j).2
                have hsymm : finProdFinEquiv.symm ⟨(finProdFinEquiv j).1, hj⟩ = j :=
                  finProdFinEquiv.symm_apply_apply j
                simp only [qaryBasis, hj, ↓reduceDIte, hsymm]
                by_cases heq : j = (a, t)
                · subst heq; simp [div_mul_cancel₀ _ hq0]
                · have hne : (a, t) ≠ j := Ne.symm heq
                  simp [heq, hne]
              simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hsum]
            simp only [qaryBasis, h, ↓reduceDIte]
            change (M (a, t) i : ℚ) - (M (a, t) i : ℚ) = _
            simp
      have hsq : ∀ c : ModCoord d m n, ((qaryBasis q M idx - u) c) ^ 2 =
          if c = (Sum.inl i.1, i.2) then 1 else 0 := by
        intro c; rw [hval c]; split <;> norm_num
      simp only [hsq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h1le : (1 : ℚ) ≤ (q : ℚ) ^ 2 := by
      have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      nlinarith
    exact hgs.trans (hsub.trans_le h1le)

/-- Deterministic Gram-Schmidt norm bound for the `q`-ary dual basis:
`gsNormSq 1 (qaryDualBasis q M) ≤ 1` for EVERY integer matrix `M` and EVERY `1 ≤ q`. -/
theorem qaryDualBasis_gsNormSq_le (hq : 1 ≤ q) :
    gsNormSq (1 : Matrix (ModCoord d m n) (ModCoord d m n) ℚ) (qaryDualBasis q M) ≤ 1 := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [gsNormSq_le_iff]
  refine ⟨by positivity, fun idx => ?_⟩
  by_cases h : idx.1 < d * n
  · -- First d*n vectors have norm^2 = 1
    have hle := quad_gs_le (Matrix.PosDef.one (n := ModCoord d m n)) (qaryDualBasis q M) idx
    have hnorm : quad (1 : Matrix (ModCoord d m n) (ModCoord d m n) ℚ) (qaryDualBasis q M idx) = 1 := by
      rw [quad_one_eq]
      set i : Fin d × Fin n := finProdFinEquiv.symm ⟨idx.1, h⟩
      have hsingle : ∀ c : ModCoord d m n, (qaryDualBasis q M idx c) ^ 2 =
          if c = (Sum.inl i.1, i.2) then 1 else 0 := by
        intro c
        simp only [qaryDualBasis, h, ↓reduceDIte]
        cases c with
        | mk s t =>
          cases s with
          | inr a => simp
          | inl a =>
            change (if (a, t) = i then (1 : ℚ) else 0) ^ 2 =
              if ((Sum.inl a, t) : ModCoord d m n) = (Sum.inl i.1, i.2) then 1 else 0
            by_cases heq : (a, t) = i
            · have hc : ((Sum.inl a, t) : ModCoord d m n) = (Sum.inl i.1, i.2) := by
                rcases i with ⟨i1, i2⟩; cases heq; rfl
              simp [heq, hc]
            · have hc : ((Sum.inl a, t) : ModCoord d m n) ≠ (Sum.inl i.1, i.2) := by
                intro h'; apply heq; rcases i with ⟨i1, i2⟩; simp_all
              simp [heq, hc]
      simp [hsingle]
    exact hle.trans_eq hnorm
  · -- Remaining m*n vectors: subtract the d-component, which lies in span of earlier d*n vectors
    let j : Fin m × Fin n := finProdFinEquiv.symm ⟨idx.1 - d * n, by omega⟩
    let u : ModCoord d m n → ℚ :=
      ∑ i : Fin d × Fin n, (-(M j i : ℚ) / (q : ℚ)) •
        qaryDualBasis q M ⟨(finProdFinEquiv i).1, by have := (finProdFinEquiv i).2; omega⟩
    have hu_mem : u ∈ Submodule.span ℚ (qaryDualBasis q M '' Set.Iio idx) := by
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨⟨(finProdFinEquiv i).1, by have := (finProdFinEquiv i).2; omega⟩, ?_, rfl⟩
      change (finProdFinEquiv i).1 < idx.1
      have := (finProdFinEquiv i).2
      omega
    have hgs := (LinearMap.BilinForm.isGramSchmidt_gramSchmidt
      (Matrix.PosDef.one (n := ModCoord d m n)).isInner.isAnisotropic (qaryDualBasis q M) idx).le
      (Matrix.PosDef.one (n := ModCoord d m n)).isInner hu_mem
    have hsub : quad (1 : Matrix (ModCoord d m n) (ModCoord d m n) ℚ) (qaryDualBasis q M idx - u) =
        ((1 : ℚ) / (q : ℚ)) ^ 2 := by
      rw [quad_one_eq]
      have hval : ∀ c : ModCoord d m n, (qaryDualBasis q M idx - u) c =
          if c = (Sum.inr j.1, j.2) then (1 : ℚ) / (q : ℚ) else 0 := by
        intro c
        simp only [Pi.sub_apply, u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        cases c with
        | mk s t =>
          cases s with
          | inr a =>
            have hsum0 : ∑ i : Fin d × Fin n, -(M j i : ℚ) / (q : ℚ) *
                qaryDualBasis q M ⟨(finProdFinEquiv i).1, by have := (finProdFinEquiv i).2; omega⟩
                  (Sum.inr a, t) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              have hi : (finProdFinEquiv i).1 < d * n := (finProdFinEquiv i).2
              simp only [qaryDualBasis, hi, ↓reduceDIte, mul_zero]
            rw [hsum0, sub_zero]
            simp only [qaryDualBasis, h, ↓reduceDIte]
            by_cases heq : (a, t) = j
            · have hc : ((Sum.inr a, t) : ModCoord d m n) = (Sum.inr j.1, j.2) := by
                rcases j with ⟨j1, j2⟩; cases heq; rfl
              simp [heq, hc, j]
            · have hc : ((Sum.inr a, t) : ModCoord d m n) ≠ (Sum.inr j.1, j.2) := by
                intro h'; apply heq; rcases j with ⟨j1, j2⟩; simp_all
              simp [heq, hc, j]
          | inl a =>
            have hsum : ∑ i : Fin d × Fin n, -(M j i : ℚ) / (q : ℚ) *
                qaryDualBasis q M ⟨(finProdFinEquiv i).1, by have := (finProdFinEquiv i).2; omega⟩
                  (Sum.inl a, t) = -(M j (a, t) : ℚ) / (q : ℚ) := by
              have hterm : ∀ i : Fin d × Fin n,
                  -(M j i : ℚ) / (q : ℚ) *
                    qaryDualBasis q M ⟨(finProdFinEquiv i).1, by have := (finProdFinEquiv i).2; omega⟩
                      (Sum.inl a, t) = if i = (a, t) then -(M j (a, t) : ℚ) / (q : ℚ) else 0 := by
                intro i
                have hi : (finProdFinEquiv i).1 < d * n := (finProdFinEquiv i).2
                have hsymm : finProdFinEquiv.symm ⟨(finProdFinEquiv i).1, hi⟩ = i :=
                  finProdFinEquiv.symm_apply_apply i
                simp only [qaryDualBasis, hi, ↓reduceDIte, hsymm]
                by_cases heq : i = (a, t)
                · subst heq; simp
                · have hne : (a, t) ≠ i := Ne.symm heq
                  simp [heq, hne]
              simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hsum]
            simp only [qaryDualBasis, h, ↓reduceDIte]
            change -(M j (a, t) : ℚ) / (q : ℚ) - -(M j (a, t) : ℚ) / (q : ℚ) = _
            simp
      have hsq : ∀ c : ModCoord d m n, ((qaryDualBasis q M idx - u) c) ^ 2 =
          if c = (Sum.inr j.1, j.2) then ((1 : ℚ) / (q : ℚ)) ^ 2 else 0 := by
        intro c; rw [hval c]; split <;> norm_num
      simp only [hsq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hle1 : ((1 : ℚ) / (q : ℚ)) ^ 2 ≤ 1 := by
      have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      have hdiv : (1 : ℚ) / (q : ℚ) ≤ 1 := (div_le_one (by linarith)).2 hq1
      have hnn : 0 ≤ (1 : ℚ) / (q : ℚ) := by positivity
      nlinarith
    exact hgs.trans (hsub.trans_le hle1)

/-- Deterministic product bound for EVERY `q`-ary lattice `Λ_M` (`1 ≤ q`):
`gsNormSq 1 (qaryBasis q M) * gsNormSq 1 (qaryDualBasis q M) ≤ q ^ 2`. -/
theorem qary_Rsq_le_sq (hq : 1 ≤ q) :
    gsNormSq (1 : Matrix (ModCoord d m n) (ModCoord d m n) ℚ) (qaryBasis q M) *
      gsNormSq (1 : Matrix (ModCoord d m n) (ModCoord d m n) ℚ) (qaryDualBasis q M) ≤ (q : ℚ) ^ 2 := by
  have h1 := qaryBasis_gsNormSq_le q M hq
  have h2 := qaryDualBasis_gsNormSq_le q M hq
  have hnn1 : 0 ≤ gsNormSq (1 : Matrix (ModCoord d m n) (ModCoord d m n) ℚ) (qaryBasis q M) :=
    gsNormSq_nonneg
  have hnn2 : 0 ≤ gsNormSq (1 : Matrix (ModCoord d m n) (ModCoord d m n) ℚ) (qaryDualBasis q M) :=
    gsNormSq_nonneg
  calc _ ≤ (q : ℚ) ^ 2 * 1 := mul_le_mul h1 h2 hnn2 (by positivity)
    _ = (q : ℚ) ^ 2 := mul_one _

end Qary

/-! ## 2. Public ML-KEM `q`-ary Lattice `Λ_A` Is Invariant Under `Negacyclic ℤ 256` -/

/-- The public `q`-ary module lattice `Λ_A` over `Negacyclic ℤ n`: pairs `(x, y) ∈ R^d × R^m`
whose reduction mod `q` satisfies `y ≡ A x (mod q)`. -/
def mlkemPublicModLattice {d m n q : ℕ}
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) :
    Submodule (Negacyclic ℤ n) ((Fin d → Negacyclic ℤ n) × (Fin m → Negacyclic ℤ n)) where
  carrier := {p | ∀ j : Fin m,
    Negacyclic.map (Int.castRingHom (ZMod q)) (p.2 j) =
      ∑ i : Fin d, A j i * Negacyclic.map (Int.castRingHom (ZMod q)) (p.1 i)}
  zero_mem' := by intro j; simp
  add_mem' := by
    intro p₁ p₂ h₁ h₂ j
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
    rw [h₁ j, h₂ j]
  smul_mem' := by
    intro a p hp j
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [hp j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-! ## 3. Deterministic `kap (3329^2) = 15` & `QL.Adjoint.sz` Bounds for ML-KEM-512 / 768 / 1024 -/

private lemma kap_3329_sq : kap ((3329 : ℚ) ^ 2) = 15 := by
  have hleast := isLeast_kap (Rsq := (3329 : ℚ) ^ 2) (by norm_num)
  have hsqrt : √(((3329 : ℚ) ^ 2 : ℚ) : ℝ) = 3329 := by
    push_cast; exact Real.sqrt_sq (by norm_num)
  have hle : kap ((3329 : ℚ) ^ 2) ≤ 15 := hleast.2 ⟨by omega, by rw [hsqrt]; norm_num⟩
  have hge : 15 ≤ kap ((3329 : ℚ) ^ 2) := by
    by_contra hlt
    have hk14 : kap ((3329 : ℚ) ^ 2) ≤ 14 := by omega
    have hbound : 8 * √(((3329 : ℚ) ^ 2 : ℚ) : ℝ) ≤ (2 : ℝ) ^ (kap ((3329 : ℚ) ^ 2)) := hleast.1.2
    have hpow : (2 : ℝ) ^ (kap ((3329 : ℚ) ^ 2)) ≤ (2 : ℝ) ^ (14 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) hk14
    rw [hsqrt] at hbound
    have h14 : (2 : ℝ) ^ (14 : ℕ) = 16384 := by norm_num
    linarith
  omega

/-- Deterministic `P01` `QL.Adjoint.sz` bounds at `Rsq = 3329 ^ 2` (`kap = 15`, proved above for
the trivial public `q`-ary basis of EVERY public ML-KEM matrix `A` with zero LLL and zero failure
probability) and `End_R` rank `D = u ^ 2 * 256`:
- `ML-KEM-512` (`u = 4, D = 4096`): `< 2^188` unamortized (`< 2^175` amortized) — **under `2^200`**.
- `ML-KEM-768` (`u = 6, D = 9216`): `< 2^206` unamortized (`< 2^193` amortized).
- `ML-KEM-1024` (`u = 8, D = 16384`): `< 2^218` unamortized (`< 2^205` amortized). -/
theorem mlkemQary_deterministic_sz_bounds :
    kap ((3329 : ℚ) ^ 2) = 15 ∧
    -- ML-KEM-512 (u = 4, D = 4096)
    (sz 1024 (4 ^ 2 * 256) [] ((3329 : ℚ) ^ 2) < 2 ^ 188 ∧
      Adjoint.muBar (4 ^ 2 * 256) [] ((3329 : ℚ) ^ 2) * Adjoint.len [] ((3329 : ℚ) ^ 2) *
        (1 + muSum (4 ^ 2 * 256) [] ((3329 : ℚ) ^ 2)) * 2050 ^ (kap ((3329 : ℚ) ^ 2) - 2) < 2 ^ 175) ∧
    -- ML-KEM-768 (u = 6, D = 9216)
    (sz 1536 (6 ^ 2 * 256) [] ((3329 : ℚ) ^ 2) < 2 ^ 206 ∧
      Adjoint.muBar (6 ^ 2 * 256) [] ((3329 : ℚ) ^ 2) * Adjoint.len [] ((3329 : ℚ) ^ 2) *
        (1 + muSum (6 ^ 2 * 256) [] ((3329 : ℚ) ^ 2)) * 4610 ^ (kap ((3329 : ℚ) ^ 2) - 2) < 2 ^ 193) ∧
    -- ML-KEM-1024 (u = 8, D = 16384)
    (sz 2048 (8 ^ 2 * 256) [] ((3329 : ℚ) ^ 2) < 2 ^ 218 ∧
      Adjoint.muBar (8 ^ 2 * 256) [] ((3329 : ℚ) ^ 2) * Adjoint.len [] ((3329 : ℚ) ^ 2) *
        (1 + muSum (8 ^ 2 * 256) [] ((3329 : ℚ) ^ 2)) * 8194 ^ (kap ((3329 : ℚ) ^ 2) - 2) < 2 ^ 205) := by
  have hk := kap_3329_sq
  refine ⟨hk, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [sz, Adjoint.len, ww, ww', Adjoint.muBar, muSum, gens, hk]; decide
  · simp only [Adjoint.len, Adjoint.muBar, muSum, gens, hk]; decide
  · simp only [sz, Adjoint.len, ww, ww', Adjoint.muBar, muSum, gens, hk]; decide
  · simp only [Adjoint.len, Adjoint.muBar, muSum, gens, hk]; decide
  · simp only [sz, Adjoint.len, ww, ww', Adjoint.muBar, muSum, gens, hk]; decide
  · simp only [Adjoint.len, Adjoint.muBar, muSum, gens, hk]; decide

/-! ## 4. Direct Connection: `qaryBasis` Spans `P01`'s `QL.MLWE.qary A`, Plus Target `t` BDD -/

section P01Connection

open Matrix Negacyclic

variable {d m n q : ℕ} [NeZero n]

/-- Exact equality between `mlkemPublicModLattice A` (written on `R^d × R^m`) and `P01`'s
`QL.MLWE.qary A` (written on `Fin d ⊕ Fin m → R`). -/
theorem mem_mlkemPublicModLattice_iff_mem_p01_qary
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))
    (x : Fin d → Negacyclic ℤ n) (y : Fin m → Negacyclic ℤ n) :
    (x, y) ∈ mlkemPublicModLattice A ↔ Sum.elim x y ∈ QL.MLWE.qary A := by
  rw [QL.MLWE.mem_qary]
  constructor
  · intro h
    funext j
    have hj := h j
    simpa [Negacyclic.reduceVector, Matrix.mulVec, dotProduct] using hj
  · intro h j
    have hj := congr_fun h j
    simpa [Negacyclic.reduceVector, Matrix.mulVec, dotProduct] using hj

/-- The explicit integer block matrix `M_A : Matrix (Fin m × Fin n) (Fin d × Fin n) ℤ`
representing multiplication by `Negacyclic.lift (A j i)` in the `Negacyclic.coefficients` basis. -/
noncomputable def mlkemBlockMatrix (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) :
    Matrix (Fin m × Fin n) (Fin d × Fin n) ℤ :=
  fun (j, t) (i, s) =>
    Negacyclic.coefficients
      (Negacyclic.lift (A j i) * Negacyclic.ofCoefficients (Pi.single s (1 : ℤ))) t

/-- Coordinate map from `Fin d ⊕ Fin m → Negacyclic ℤ n` into `ModCoord d m n → ℚ`. -/
noncomputable def p01CoordVec (z : Fin d ⊕ Fin m → Negacyclic ℤ n) : ModCoord d m n → ℚ :=
  fun p => ((Negacyclic.coefficients (z p.1) p.2 : ℤ) : ℚ)

private lemma negacyclic_eq_sum_single (a : Negacyclic ℤ n) :
    a = ∑ s : Fin n, Negacyclic.coefficients a s • Negacyclic.ofCoefficients (Pi.single s (1 : ℤ)) := by
  apply Negacyclic.ext
  intro t
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Negacyclic.coefficients_ofCoefficients]
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hs; simp [Pi.single_eq_of_ne (Ne.symm hs)]
  · intro ht; exact absurd (Finset.mem_univ t) ht

private lemma mlkemBlockMatrix_mul_eq (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))
    (x : Fin d → Negacyclic ℤ n) (j : Fin m) (t : Fin n) :
    ∑ i : Fin d, ∑ s : Fin n,
        Negacyclic.coefficients (x i) s * mlkemBlockMatrix A (j, t) (i, s) =
      Negacyclic.coefficients (∑ i : Fin d, Negacyclic.lift (A j i) * x i) t := by
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [negacyclic_eq_sum_single (x i)]
  rw [Finset.mul_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_smul_comm, map_smul, Pi.smul_apply, smul_eq_mul]
  rfl

/-- Every basis vector of `qaryBasis q (mlkemBlockMatrix A)` is the coordinate image of an
explicit element of `P01`'s `QL.MLWE.qary A`. -/
theorem qaryBasis_mem_p01_qary (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))
    (idx : Fin (m * n + d * n)) :
    ∃ z ∈ QL.MLWE.qary A, p01CoordVec z = qaryBasis q (mlkemBlockMatrix A) idx := by
  by_cases h : idx.1 < m * n
  · let jt : Fin m × Fin n := finProdFinEquiv.symm ⟨idx.1, h⟩
    let z : Fin d ⊕ Fin m → Negacyclic ℤ n :=
      Sum.elim 0 (Pi.single jt.1 ((q : ℤ) • Negacyclic.ofCoefficients (Pi.single jt.2 (1 : ℤ))))
    refine ⟨z, ?_, ?_⟩
    · rw [QL.MLWE.mem_qary]
      have h0 : Negacyclic.reduceVector q (z ∘ Sum.inl) = 0 := by
        funext i; simp [z, Negacyclic.reduceVector]
      rw [h0, Matrix.mulVec_zero]
      funext j
      simp only [z, Sum.elim_comp_inr, Negacyclic.reduceVector, Pi.zero_apply]
      by_cases hj : j = jt.1
      · subst hj
        simp only [Pi.single_eq_same, zsmul_eq_mul, Int.cast_natCast, map_mul, map_natCast,
          Negacyclic.natCast_self, zero_mul]
      · simp [Pi.single_eq_of_ne hj]
    · funext c
      rcases c with ⟨s, t⟩
      simp only [p01CoordVec, qaryBasis, h, ↓reduceDIte, z]
      cases s with
      | inl a => simp
      | inr a =>
        change ((Negacyclic.coefficients (Pi.single (M := fun _ => Negacyclic ℤ n) jt.1
            ((q : ℤ) • Negacyclic.ofCoefficients (Pi.single jt.2 (1 : ℤ))) a) t : ℤ) : ℚ) =
          if (a, t) = jt then (q : ℚ) else 0
        by_cases ha : a = jt.1
        · subst ha
          simp only [Pi.single_eq_same, map_zsmul, Pi.smul_apply, smul_eq_mul,
            Negacyclic.coefficients_ofCoefficients]
          by_cases ht : t = jt.2
          · subst ht; simp [jt]
          · have hne : (jt.1, t) ≠ jt := by intro h'; exact ht (congr_arg Prod.snd h')
            simp [Pi.single_eq_of_ne ht, hne]
        · have hne : (a, t) ≠ jt := by intro h'; exact ha (congr_arg Prod.fst h')
          simp [Pi.single_eq_of_ne ha, hne]
  · let is_ : Fin d × Fin n := finProdFinEquiv.symm ⟨idx.1 - m * n, by omega⟩
    let z : Fin d ⊕ Fin m → Negacyclic ℤ n :=
      Sum.elim
        (Pi.single is_.1 (Negacyclic.ofCoefficients (Pi.single is_.2 (1 : ℤ))))
        (fun j => Negacyclic.lift (A j is_.1) * Negacyclic.ofCoefficients (Pi.single is_.2 (1 : ℤ)))
    refine ⟨z, ?_, ?_⟩
    · rw [QL.MLWE.mem_qary]
      funext j
      simp only [z, Sum.elim_comp_inr, Sum.elim_comp_inl, Negacyclic.reduceVector,
        Matrix.mulVec, dotProduct, map_mul, Negacyclic.reduce_lift]
      rw [Finset.sum_eq_single is_.1]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro hi; exact absurd (Finset.mem_univ is_.1) hi
    · funext c
      rcases c with ⟨s, t⟩
      simp only [p01CoordVec, qaryBasis, h, ↓reduceDIte, z]
      cases s with
      | inl a =>
        change ((Negacyclic.coefficients (Pi.single (M := fun _ => Negacyclic ℤ n) is_.1
            (Negacyclic.ofCoefficients (Pi.single is_.2 (1 : ℤ))) a) t : ℤ) : ℚ) =
          if (a, t) = is_ then 1 else 0
        by_cases ha : a = is_.1
        · subst ha
          simp only [Pi.single_eq_same, Negacyclic.coefficients_ofCoefficients]
          by_cases ht : t = is_.2
          · subst ht; simp [is_]
          · have hne : (is_.1, t) ≠ is_ := by intro h'; exact ht (congr_arg Prod.snd h')
            simp [Pi.single_eq_of_ne ht, hne]
        · have hne : (a, t) ≠ is_ := by intro h'; exact ha (congr_arg Prod.fst h')
          simp [Pi.single_eq_of_ne ha, hne]
      | inr a =>
        rfl

/-- Every element `z ∈ QL.MLWE.qary A` lies in the `ℤ`-span of `qaryBasis q (mlkemBlockMatrix A)`
(in `Negacyclic.coefficients` coordinates). Together with `qaryBasis_mem_p01_qary` and
`qary_Rsq_le_sq`, this proves `qaryBasis q (mlkemBlockMatrix A)` is literally a `ℤ`-basis of
`P01`'s `QL.MLWE.qary A` with deterministic `Rsq ≤ q ^ 2`. -/
theorem p01_qary_mem_span_qaryBasis (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))
    {z : Fin d ⊕ Fin m → Negacyclic ℤ n} (hz : z ∈ QL.MLWE.qary A) :
    p01CoordVec z ∈ Submodule.span ℤ (Set.range (qaryBasis q (mlkemBlockMatrix A))) := by
  -- For each j : Fin m, z(inr j) - ∑ i, lift(A j i) * z(inl i) reduces to 0 mod q,
  -- so every coefficient is divisible by q.
  have hdvd : ∀ j : Fin m, ∀ t : Fin n,
      (q : ℤ) ∣ Negacyclic.coefficients (z (Sum.inr j) - ∑ i : Fin d, Negacyclic.lift (A j i) * z (Sum.inl i)) t := by
    intro j
    rw [← Negacyclic.reduce_eq_zero_iff, map_sub, map_sum, sub_eq_zero]
    rw [QL.MLWE.mem_qary] at hz
    have hj := congr_fun hz j
    simp only [Negacyclic.reduceVector, Matrix.mulVec, dotProduct, Function.comp_apply] at hj
    rw [hj]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [map_mul, Negacyclic.reduce_lift]
  choose k hk using hdvd
  -- Express p01CoordVec z as an explicit ℤ-linear combination of qaryBasis vectors.
  have hcomb :
      p01CoordVec z =
        ∑ p : Fin m × Fin n,
          k p.1 p.2 • qaryBasis q (mlkemBlockMatrix A)
            ⟨(finProdFinEquiv p).1, by have := (finProdFinEquiv p).2; omega⟩ +
        ∑ p : Fin d × Fin n,
          Negacyclic.coefficients (z (Sum.inl p.1)) p.2 • qaryBasis q (mlkemBlockMatrix A)
            ⟨m * n + (finProdFinEquiv p).1, by have := (finProdFinEquiv p).2; omega⟩ := by
    funext c
    rcases c with ⟨s, t⟩
    simp only [p01CoordVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul]
    cases s with
    | inl a =>
      have h1 : ∑ p : Fin m × Fin n,
          (k p.1 p.2 : ℚ) * qaryBasis q (mlkemBlockMatrix A)
            ⟨(finProdFinEquiv p).1, by have := (finProdFinEquiv p).2; omega⟩ (Sum.inl a, t) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        have hp : (finProdFinEquiv p).1 < m * n := (finProdFinEquiv p).2
        simp only [qaryBasis, hp, ↓reduceDIte, mul_zero]
      have h2 : ∑ p : Fin d × Fin n,
          ((Negacyclic.coefficients (z (Sum.inl p.1)) p.2 : ℤ) : ℚ) * qaryBasis q (mlkemBlockMatrix A)
            ⟨m * n + (finProdFinEquiv p).1, by have := (finProdFinEquiv p).2; omega⟩ (Sum.inl a, t) =
          ((Negacyclic.coefficients (z (Sum.inl a)) t : ℤ) : ℚ) := by
        rw [Finset.sum_eq_single (a, t)]
        · have hp : ¬(m * n + (finProdFinEquiv (a, t)).1 < m * n) := by omega
          have hsub : m * n + (finProdFinEquiv (a, t)).1 - m * n = (finProdFinEquiv (a, t)).1 := by omega
          simp only [qaryBasis, hp, ↓reduceDIte]
          have hsymm : finProdFinEquiv.symm ⟨m * n + (finProdFinEquiv (a, t)).1 - m * n, by
              have := (finProdFinEquiv (a, t)).2; omega⟩ = (a, t) := by
            convert finProdFinEquiv.symm_apply_apply (a, t) using 2
            exact Fin.ext hsub
          rw [hsymm]; simp
        · intro p _ hne
          have hp : ¬(m * n + (finProdFinEquiv p).1 < m * n) := by omega
          have hsub : m * n + (finProdFinEquiv p).1 - m * n = (finProdFinEquiv p).1 := by omega
          simp only [qaryBasis, hp, ↓reduceDIte]
          have hsymm : finProdFinEquiv.symm ⟨m * n + (finProdFinEquiv p).1 - m * n, by
              have := (finProdFinEquiv p).2; omega⟩ = p := by
            convert finProdFinEquiv.symm_apply_apply p using 2
            exact Fin.ext hsub
          rw [hsymm]
          have hne' : (a, t) ≠ p := Ne.symm hne
          simp [hne']
        · intro hmem; exact absurd (Finset.mem_univ (a, t)) hmem
      rw [h1, zero_add, h2]
    | inr a =>
      have h1 : ∑ p : Fin m × Fin n,
          (k p.1 p.2 : ℚ) * qaryBasis q (mlkemBlockMatrix A)
            ⟨(finProdFinEquiv p).1, by have := (finProdFinEquiv p).2; omega⟩ (Sum.inr a, t) =
          (k a t : ℚ) * (q : ℚ) := by
        rw [Finset.sum_eq_single (a, t)]
        · have hp : (finProdFinEquiv (a, t)).1 < m * n := (finProdFinEquiv (a, t)).2
          simp only [qaryBasis, hp, ↓reduceDIte]
          have hsymm : finProdFinEquiv.symm ⟨(finProdFinEquiv (a, t)).1, hp⟩ = (a, t) :=
            finProdFinEquiv.symm_apply_apply (a, t)
          rw [hsymm]; simp
        · intro p _ hne
          have hp : (finProdFinEquiv p).1 < m * n := (finProdFinEquiv p).2
          simp only [qaryBasis, hp, ↓reduceDIte]
          have hsymm : finProdFinEquiv.symm ⟨(finProdFinEquiv p).1, hp⟩ = p :=
            finProdFinEquiv.symm_apply_apply p
          rw [hsymm]
          have hne' : (a, t) ≠ p := Ne.symm hne
          simp [hne']
        · intro hmem; exact absurd (Finset.mem_univ (a, t)) hmem
      have h2 : ∑ p : Fin d × Fin n,
          ((Negacyclic.coefficients (z (Sum.inl p.1)) p.2 : ℤ) : ℚ) * qaryBasis q (mlkemBlockMatrix A)
            ⟨m * n + (finProdFinEquiv p).1, by have := (finProdFinEquiv p).2; omega⟩ (Sum.inr a, t) =
          ((Negacyclic.coefficients (∑ i : Fin d, Negacyclic.lift (A a i) * z (Sum.inl i)) t : ℤ) : ℚ) := by
        have hterm : ∀ p : Fin d × Fin n,
            ((Negacyclic.coefficients (z (Sum.inl p.1)) p.2 : ℤ) : ℚ) * qaryBasis q (mlkemBlockMatrix A)
              ⟨m * n + (finProdFinEquiv p).1, by have := (finProdFinEquiv p).2; omega⟩ (Sum.inr a, t) =
            ((Negacyclic.coefficients (z (Sum.inl p.1)) p.2 * mlkemBlockMatrix A (a, t) p : ℤ) : ℚ) := by
          intro p
          have hp : ¬(m * n + (finProdFinEquiv p).1 < m * n) := by omega
          have hsub : m * n + (finProdFinEquiv p).1 - m * n = (finProdFinEquiv p).1 := by omega
          simp only [qaryBasis, hp, ↓reduceDIte]
          have hsymm : finProdFinEquiv.symm ⟨m * n + (finProdFinEquiv p).1 - m * n, by
              have := (finProdFinEquiv p).2; omega⟩ = p := by
            convert finProdFinEquiv.symm_apply_apply p using 2
            exact Fin.ext hsub
          rw [hsymm]; push_cast; rfl
        simp only [hterm, ← Int.cast_sum]
        rw [Fintype.sum_prod_type]
        exact_mod_cast mlkemBlockMatrix_mul_eq A (fun i => z (Sum.inl i)) a t
      rw [h1, h2]
      have hdiff := hk a t
      rw [map_sub, Pi.sub_apply] at hdiff
      have heq : Negacyclic.coefficients (z (Sum.inr a)) t =
          (q : ℤ) * k a t + Negacyclic.coefficients (∑ i : Fin d, Negacyclic.lift (A a i) * z (Sum.inl i)) t := by
        linarith
      rw [heq]; push_cast; ring
  rw [hcomb]
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Direct connection of the ML-KEM public key `(A, t)` (including the target `t`) to `QL.MLWE.qary A`
and its explicit basis `qaryBasis q (mlkemBlockMatrix A)`:
for any ML-KEM solution `(s, e)` with `t = A s + e (mod q)`, letting `t_hat := fun j => lift (t j)`:
1. the lattice point `v := Sum.elim s (t_hat - e)` belongs to `QL.MLWE.qary A`;
2. `p01CoordVec v` lies in the `ℤ`-span of `qaryBasis q (mlkemBlockMatrix A)`; and
3. the public target `u_target := Sum.elim 0 t_hat` has exact BDD offset `u_target - v = Sum.elim (-s) e`
   (recovering the secret `s` from the closest lattice point `v ∈ QL.MLWE.qary A`). -/
theorem mlkem_target_t_bdd_in_p01_qary
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))
    (t : Fin m → NegacyclicMod n q)
    (s : Fin d → Negacyclic ℤ n) (e : Fin m → Negacyclic ℤ n)
    (hsol : QL.MLWE.IsSolution A t s e) :
    let t_hat : Fin m → Negacyclic ℤ n := fun j => Negacyclic.lift (t j)
    let v : Fin d ⊕ Fin m → Negacyclic ℤ n := Sum.elim s (t_hat - e)
    v ∈ QL.MLWE.qary A ∧
    p01CoordVec v ∈ Submodule.span ℤ (Set.range (qaryBasis q (mlkemBlockMatrix A))) ∧
    Sum.elim (0 : Fin d → Negacyclic ℤ n) t_hat - v = Sum.elim (-s) e := by
  intro t_hat v
  have hv : v ∈ QL.MLWE.qary A := by
    have hbij := QL.MLWE.bijOn_solutions A t_hat
    have hmem : (s, e) ∈ {p : (Fin d → Negacyclic ℤ n) × (Fin m → Negacyclic ℤ n) |
        Negacyclic.reduceVector q t_hat = A *ᵥ Negacyclic.reduceVector q p.1 + Negacyclic.reduceVector q p.2} := by
      have hred : Negacyclic.reduceVector q t_hat = t := by
        ext j; simp [t_hat, Negacyclic.reduceVector]
      simpa [hred, QL.MLWE.IsSolution, QL.MLWE.sample] using hsol
    exact hbij.mapsTo hmem
  refine ⟨hv, p01_qary_mem_span_qaryBasis A hv, ?_⟩
  funext x
  cases x with
  | inl i => simp [v]
  | inr j => simp [v]

end P01Connection

end QL.MLKEMn256
