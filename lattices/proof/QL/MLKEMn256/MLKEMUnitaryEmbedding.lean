/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.MLKEMUnitaryEndToEnd

/-!
# Explicit Injective Group Homomorphism `MLKEMUnitaryGroup u 256 15 →* (mlkemKannanGenQuery A t).Γ`

Constructs the concrete, unconditional group homomorphism
`mlkemUnitaryToGam A : MLKEMUnitaryGroup (d + m) 256 15 →* (mlkemPublicGenQuery A).Γ`
for EVERY public matrix `A : Matrix (Fin m) (Fin d) (NegacyclicMod 256 3329)` (`1 ≤ d`, `1 ≤ m`),
and specializes it to the Kannan embedding query `mlkemKannanGenQuery A t` (`u = 2 * d + 1` =
`5 / 7 / 9` for ML-KEM-512 / 768 / 1024):

1. **`negacyclicBlockMatrixHom d m`**: Ring homomorphism
   `Matrix (Fin (d + m)) (Fin (d + m)) (Negacyclic ℤ 256) →+* Matrix (ModCoord d m 256) (ModCoord d m 256) ℚ`
   mapping every negacyclic matrix into `Rstd = rr (integerVectors (ModCoord d m 256)) ...`,
   so `(3329 : ℤ) • negacyclicBlockMatrixHom d m Z ∈ (mlkemPublicGenQuery A).ring`.
2. **`mlkemUnitaryToGam A`**: Explicit group homomorphism
   `MLKEMUnitaryGroup (d + m) 256 15 →* (mlkemPublicGenQuery A).Γ` defined via the
   2-adic inverse `inv3329Mod2p15 = 29441 : ZMod (2^15)` (`3329 * 29441 = 2991 * 2^15 + 1`).
3. **`mlkemKannan_unitary_embedding_and_recovery`**: Directly plugs `mlkemUnitaryToGam`
   into `mlkemUnitary_stabilizer_from_ambient_prep`, certifying for EVERY ML-KEM-512 / 768 / 1024
   public key `(A, t)` at `n = 256, q = 3329` that restricting `P01`'s ambient `(mlkemKannanGenQuery A t).Γ`
   state preparation to `MLKEMUnitaryGroup u 256 15` recovers generators of `H.comap ι` via `P01`'s
   exact unmodified Theorem 32.16 circuit using `< 2^166 / 2^180 / 2^190` calls to `Prep`.
-/

@[expose] public section

namespace QL.MLKEMn256

open QL QL.Pair QL.Adjoint QL.Stab QL.Eight Matrix
open scoped Pointwise

/-! ## 1. Block Negacyclic Ring Homomorphism into `Matrix (ModCoord d m 256) (ModCoord d m 256) ℚ` -/

/-- Ring homomorphism sending a `u × u` matrix over `Negacyclic ℤ 256` to its
`ℚ`-linear block matrix on `Fin u × Fin 256`. -/
noncomputable def negacyclicProdMatrixHom (u : ℕ) :
    Matrix (Fin u) (Fin u) (Negacyclic ℤ 256) →+* Matrix (Fin u × Fin 256) (Fin u × Fin 256) ℚ where
  toFun M := Matrix.of fun p q => Eight.regular (Negacyclic.basis ℤ 256) (M p.1 q.1) p.2 q.2
  map_one' := by
    ext ⟨i, r⟩ ⟨j, c⟩
    simp only [Matrix.of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, map_one, Matrix.one_apply, Prod.mk.injEq, true_and]
    · simp only [hij, ↓reduceIte, map_zero, Matrix.zero_apply, Prod.mk.injEq, false_and]
  map_mul' M N := by
    ext ⟨i, r⟩ ⟨j, c⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
      Fintype.sum_prod_type]
  map_zero' := by
    ext ⟨i, r⟩ ⟨j, c⟩
    simp
  map_add' M N := by
    ext ⟨i, r⟩ ⟨j, c⟩
    simp

/-- Ring homomorphism sending `Matrix (Fin (d + m)) (Fin (d + m)) (Negacyclic ℤ 256)` into
`Matrix (ModCoord d m 256) (ModCoord d m 256) ℚ` via `mlkemCoordEquiv d m`. -/
noncomputable def negacyclicBlockMatrixHom (d m : ℕ) :
    Matrix (Fin (d + m)) (Fin (d + m)) (Negacyclic ℤ 256) →+*
      Matrix (ModCoord d m 256) (ModCoord d m 256) ℚ :=
  (Matrix.reindexRingEquiv ℚ (mlkemCoordEquiv d m).symm).toRingHom.comp
    (negacyclicProdMatrixHom (d + m))

private lemma regular_mem_int (a : Negacyclic ℤ 256) (r c : Fin 256) :
    ∃ z : ℤ, Eight.regular (Negacyclic.basis ℤ 256) a r c = (z : ℚ) :=
  ⟨Algebra.leftMulMatrix (Negacyclic.basis ℤ 256) a r c, rfl⟩

/-- Every `negacyclicBlockMatrixHom d m M` lies in `Rstd = rr (integerVectors (ModCoord d m 256)) ...`. -/
theorem negacyclicBlockMatrixHom_mem_std (d m : ℕ)
    (M : Matrix (Fin (d + m)) (Fin (d + m)) (Negacyclic ℤ 256)) :
    negacyclicBlockMatrixHom d m M ∈
      Pair.rr (integerVectors (ModCoord d m 256)) (integerVectors (ModCoord d m 256))
        (Eight.mulStr (Negacyclic.basis ℤ 256) (mlkemBlockRep d m)) := by
  let e := mlkemCoordEquiv d m
  let ρ₀ := (Eight.copies (d + m) (Fin 256)).comp (Eight.regular (Negacyclic.basis ℤ 256))
  let re := Matrix.reindexRingEquiv ℚ e.symm
  rw [Eight.mem_rr_mulStr]
  refine ⟨?_, ?_⟩
  · intro y hy c
    have hmul : (negacyclicBlockMatrixHom d m M *ᵥ y) c =
        ∑ p : Fin (d + m) × Fin 256,
          Eight.regular (Negacyclic.basis ℤ 256) (M (e c).1 p.1) (e c).2 p.2 * y (e.symm p) := by
      change (re (negacyclicProdMatrixHom (d + m) M) *ᵥ y) c = _
      simp [re, negacyclicProdMatrixHom, Matrix.mulVec, dotProduct, ← Equiv.sum_comp e.symm]
    rw [hmul]
    have hterm : ∀ p : Fin (d + m) × Fin 256,
        ∃ z : ℤ, Eight.regular (Negacyclic.basis ℤ 256) (M (e c).1 p.1) (e c).2 p.2 *
          y (e.symm p) = (z : ℚ) := by
      intro p
      obtain ⟨z₁, hz₁⟩ := regular_mem_int (M (e c).1 p.1) (e c).2 p.2
      obtain ⟨z₂, hz₂⟩ := hy (e.symm p)
      exact ⟨z₁ * z₂, by rw [hz₁, hz₂, Int.cast_mul]⟩
    choose z hz using hterm
    exact ⟨∑ p, z p, by simp [hz]⟩
  · intro a
    change re (negacyclicProdMatrixHom (d + m) M) * re (ρ₀ a) =
      re (ρ₀ a) * re (negacyclicProdMatrixHom (d + m) M)
    rw [← map_mul, ← map_mul]
    congr 1
    ext ⟨i, r⟩ ⟨j, c⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hcopies : ∀ (u v : Fin (d + m)) (s t : Fin 256),
        ρ₀ a (u, s) (v, t) = if u = v then Eight.regular (Negacyclic.basis ℤ 256) a s t else 0 := by
      intro u v s t
      change (1 : Matrix (Fin (d + m)) (Fin (d + m)) ℚ) u v *
        Eight.regular (Negacyclic.basis ℤ 256) a s t = _
      rw [Matrix.one_apply]
      split_ifs <;> simp
    have hL : ∀ x : Fin (d + m), ∑ y : Fin 256,
        negacyclicProdMatrixHom (d + m) M (i, r) (x, y) * ρ₀ a (x, y) (j, c) =
        if x = j then (Eight.regular (Negacyclic.basis ℤ 256) (M i j) *
          Eight.regular (Negacyclic.basis ℤ 256) a) r c else 0 := by
      intro x
      split_ifs with hxj
      · subst hxj
        simp only [hcopies, ↓reduceIte, negacyclicProdMatrixHom, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, Matrix.of_apply, Matrix.mul_apply]
      · refine Finset.sum_eq_zero fun y _ => by simp [hcopies, hxj]
    have hR : ∀ x : Fin (d + m), ∑ y : Fin 256,
        ρ₀ a (i, r) (x, y) * negacyclicProdMatrixHom (d + m) M (x, y) (j, c) =
        if i = x then (Eight.regular (Negacyclic.basis ℤ 256) a *
          Eight.regular (Negacyclic.basis ℤ 256) (M i j)) r c else 0 := by
      intro x
      split_ifs with hix
      · subst hix
        simp only [hcopies, ↓reduceIte, negacyclicProdMatrixHom, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, Matrix.of_apply, Matrix.mul_apply]
      · refine Finset.sum_eq_zero fun y _ => by simp [hcopies, hix]
    simp only [hL, hR, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← map_mul, ← map_mul, mul_comm]

set_option maxRecDepth 2000 in
/-- Consequently, `(3329 : ℤ) • negacyclicBlockMatrixHom d m M` lies in `(mlkemPublicGenQuery A).ring`. -/
theorem smul_3329_negacyclicBlockMatrixHom_mem_ring {d m : ℕ}
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod 256 3329))
    (M : Matrix (Fin (d + m)) (Fin (d + m)) (Negacyclic ℤ 256)) :
    (3329 : ℤ) • negacyclicBlockMatrixHom d m M ∈ (mlkemPublicGenQuery A).ring :=
  smul_3329_mem_mlkemQary_rr A (negacyclicBlockMatrixHom_mem_std d m M)

/-! ## 2. Explicit 2-Adic Lifting and Homomorphism `MLKEMUnitaryGroup (d + m) 256 15 →* q.Γ` -/

/-- The explicit modular inverse of `3329` in `ZMod (2 ^ 15)`: `3329 * 29441 = 2991 * 2^15 + 1`. -/
def inv3329Mod2p15 : ZMod (2 ^ 15) := (29441 : ZMod (2 ^ 15))

private lemma mul_inv3329Mod2p15 : (3329 : ZMod (2 ^ 15)) * inv3329Mod2p15 = 1 := by
  unfold inv3329Mod2p15
  decide

/-- Reduction mod `2 ^ 15` on `Negacyclic ℤ N →+* Negacyclic (ZMod (2 ^ 15)) N`. -/
noncomputable def negacyclicMod2p15 (N : ℕ) [NeZero N] :
    Negacyclic ℤ N →+* Negacyclic (ZMod (2 ^ 15)) N :=
  Negacyclic.map (Int.castRingHom (ZMod (2 ^ 15)))

/-- Matrix reduction mod `2 ^ 15` on `Matrix (Fin u) (Fin u) (Negacyclic ℤ N)`. -/
noncomputable def matMod2p15 (u N : ℕ) [NeZero N] :
    Matrix (Fin u) (Fin u) (Negacyclic ℤ N) →+* MLKEMUnitaryRing u N 15 :=
  (negacyclicMod2p15 N).mapMatrix

/-- Entrywise integer lift of `a : Negacyclic (ZMod (2 ^ 15)) N` using `ZMod.val`. -/
noncomputable def liftNegacyclic2p15 {N : ℕ} [NeZero N] (a : Negacyclic (ZMod (2 ^ 15)) N) :
    Negacyclic ℤ N :=
  Negacyclic.ofCoefficients (fun k => ((Negacyclic.coefficients a k).val : ℤ))

private lemma coeff_negacyclicMod2p15 {N : ℕ} [NeZero N] (a : Negacyclic ℤ N) (k : Fin N) :
    Negacyclic.coefficients (negacyclicMod2p15 N a) k =
      ((Negacyclic.coefficients a k : ℤ) : ZMod (2 ^ 15)) :=
  Negacyclic.coefficients_map _ a k

private lemma coeff_liftNegacyclic2p15 {N : ℕ} [NeZero N] (a : Negacyclic (ZMod (2 ^ 15)) N)
    (k : Fin N) :
    Negacyclic.coefficients (liftNegacyclic2p15 a) k =
      ((Negacyclic.coefficients a k).val : ℤ) :=
  congr_fun (Negacyclic.coefficients_ofCoefficients _) k

private lemma negacyclicMod2p15_lift {N : ℕ} [NeZero N] (a : Negacyclic (ZMod (2 ^ 15)) N) :
    negacyclicMod2p15 N (liftNegacyclic2p15 a) = a := by
  ext k
  rw [coeff_negacyclicMod2p15, coeff_liftNegacyclic2p15, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma negacyclicMod2p15_eq_zero_iff {N : ℕ} [NeZero N] (a : Negacyclic ℤ N) :
    negacyclicMod2p15 N a = 0 ↔ ∃ b : Negacyclic ℤ N, a = (2 ^ 15 : ℤ) • b := by
  constructor
  · intro h
    have hdvd : ∀ k : Fin N, ((2 ^ 15 : ℕ) : ℤ) ∣ Negacyclic.coefficients a k := by
      intro k
      have hk : ((Negacyclic.coefficients a k : ℤ) : ZMod (2 ^ 15)) = 0 := by
        rw [← coeff_negacyclicMod2p15, h, map_zero]; rfl
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hk
    choose c hc using hdvd
    refine ⟨Negacyclic.ofCoefficients c, ?_⟩
    ext k
    rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, congr_fun (Negacyclic.coefficients_ofCoefficients c) k]
    exact hc k
  · rintro ⟨b, rfl⟩
    ext k
    rw [coeff_negacyclicMod2p15, map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul]
    have h0 : ((((2 ^ 15 : ℕ) : ℤ) : ZMod (2 ^ 15))) = 0 := by decide
    change ((((2 ^ 15 : ℕ) : ℤ) : ZMod (2 ^ 15))) * _ = _
    rw [h0, zero_mul, map_zero]; rfl

/-- Entrywise integer lift of `M : MLKEMUnitaryRing u N 15` multiplied by `inv3329Mod2p15`,
so that `3329 * liftScaled M ≡ M (mod 2^15)` and `2 ∣ M → ∃ Z, liftScaled M = 2 • Z`. -/
noncomputable def liftScaled2p15 {u N : ℕ} [NeZero N] (M : MLKEMUnitaryRing u N 15) :
    Matrix (Fin u) (Fin u) (Negacyclic ℤ N) :=
  Matrix.of fun i j => liftNegacyclic2p15 (inv3329Mod2p15 • M i j)

private lemma matMod2p15_smul_3329_liftScaled {u N : ℕ} [NeZero N] (M : MLKEMUnitaryRing u N 15) :
    matMod2p15 u N ((3329 : ℤ) • liftScaled2p15 M) = M := by
  refine Matrix.ext fun i j => ?_
  ext k
  change Negacyclic.coefficients (negacyclicMod2p15 N ((3329 : ℤ) • liftNegacyclic2p15 (inv3329Mod2p15 • M i j))) k =
    Negacyclic.coefficients (M i j) k
  rw [map_zsmul, negacyclicMod2p15_lift, map_zsmul, Pi.smul_apply, map_smul, Pi.smul_apply,
    zsmul_eq_mul, smul_eq_mul, Int.cast_ofNat, ← mul_assoc, mul_inv3329Mod2p15, one_mul]

private lemma zmod_val_even_of_two_mul (x : ZMod (2 ^ 15)) : 2 ∣ (2 * x).val := by
  have h2 : 2 ∣ 2 ^ 15 := ⟨2 ^ 14, by norm_num⟩
  have hval : (2 * x).val = (2 * x.val) % 2 ^ 15 := by
    rw [ZMod.val_mul, show (2 : ZMod (2 ^ 15)).val = 2 by decide]
  rw [hval]
  exact (Nat.dvd_mod_iff h2).2 (dvd_mul_right 2 x.val)

private lemma liftScaled2p15_even_of_two_mul {u N : ℕ} [NeZero N] {M Y : MLKEMUnitaryRing u N 15}
    (hsub : M = (2 : MLKEMUnitaryRing u N 15) * Y) :
    ∃ H : Matrix (Fin u) (Fin u) (Negacyclic ℤ N), liftScaled2p15 M = (2 : ℤ) • H := by
  have hent : ∀ i j, ∃ h : Negacyclic ℤ N, liftScaled2p15 M i j = (2 : ℤ) • h := by
    intro i j
    have hcoef : ∀ k : Fin N,
        ∃ z : ℤ, ((Negacyclic.coefficients (inv3329Mod2p15 • M i j) k).val : ℤ) = 2 * z := by
      intro k
      have h2mul : Negacyclic.coefficients (inv3329Mod2p15 • M i j) k =
          2 * (inv3329Mod2p15 * Negacyclic.coefficients (Y i j) k) := by
        rw [hsub]
        have h2Y : ((2 : MLKEMUnitaryRing u N 15) * Y) i j = (2 : ZMod (2 ^ 15)) • Y i j := by
          rw [show (2 : MLKEMUnitaryRing u N 15) =
            (2 : ZMod (2 ^ 15)) • (1 : MLKEMUnitaryRing u N 15) by
            rw [two_smul, one_add_one_eq_two]]
          rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply]
        rw [h2Y, map_smul, Pi.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring
      rw [h2mul]
      obtain ⟨t, ht⟩ := zmod_val_even_of_two_mul (inv3329Mod2p15 * Negacyclic.coefficients (Y i j) k)
      exact ⟨(t : ℤ), by exact_mod_cast ht⟩
    choose z hz using hcoef
    refine ⟨Negacyclic.ofCoefficients z, ?_⟩
    ext k
    change Negacyclic.coefficients (liftNegacyclic2p15 (inv3329Mod2p15 • M i j)) k = _
    rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, coeff_liftNegacyclic2p15,
      congr_fun (Negacyclic.coefficients_ofCoefficients z) k, hz k]
    norm_cast
  choose H hH using hent
  exact ⟨Matrix.of H, Matrix.ext fun i j => hH i j⟩

private lemma liftScaled2p15_zero {u N : ℕ} [NeZero N] :
    liftScaled2p15 (0 : MLKEMUnitaryRing u N 15) = 0 := by
  refine Matrix.ext fun i j => ?_
  ext k
  change Negacyclic.coefficients (liftNegacyclic2p15 (inv3329Mod2p15 • (0 : Negacyclic (ZMod (2 ^ 15)) N))) k =
    Negacyclic.coefficients (0 : Negacyclic ℤ N) k
  rw [coeff_liftNegacyclic2p15, smul_zero, map_zero, map_zero]
  simp

private lemma liftScaled2p15_mul_diff {u N : ℕ} [NeZero N] (U V : MLKEMUnitaryGroup u N 15) :
    ∃ B' : Matrix (Fin u) (Fin u) (Negacyclic ℤ N),
      (3329 : ℤ) • liftScaled2p15 ((U * V).1.1 - 1) -
        ((3329 : ℤ) • liftScaled2p15 (U.1.1 - 1) + (3329 : ℤ) • liftScaled2p15 (V.1.1 - 1) +
          ((3329 : ℤ) • liftScaled2p15 (U.1.1 - 1)) * ((3329 : ℤ) • liftScaled2p15 (V.1.1 - 1))) =
      (2 ^ 15 : ℤ) • ((3329 : ℤ) • B') := by
  set MX := (3329 : ℤ) • liftScaled2p15 (U.1.1 - 1)
  set MY := (3329 : ℤ) • liftScaled2p15 (V.1.1 - 1)
  set MW := (3329 : ℤ) • liftScaled2p15 ((U * V).1.1 - 1)
  have hdiff_mod : matMod2p15 u N (MW - (MX + MY + MX * MY)) = 0 := by
    rw [map_sub, map_add, map_add, map_mul,
      matMod2p15_smul_3329_liftScaled, matMod2p15_smul_3329_liftScaled,
      matMod2p15_smul_3329_liftScaled]
    change (U.1.1 * V.1.1 - 1) - ((U.1.1 - 1) + (V.1.1 - 1) + (U.1.1 - 1) * (V.1.1 - 1)) = 0
    noncomm_ring
  have hB : ∃ B : Matrix (Fin u) (Fin u) (Negacyclic ℤ N),
      MW - (MX + MY + MX * MY) = (2 ^ 15 : ℤ) • B := by
    have hent : ∀ i j, ∃ b : Negacyclic ℤ N,
        (MW - (MX + MY + MX * MY)) i j = (2 ^ 15 : ℤ) • b := by
      intro i j
      have h0 : negacyclicMod2p15 N ((MW - (MX + MY + MX * MY)) i j) = 0 :=
        congr_fun₂ hdiff_mod i j
      exact (negacyclicMod2p15_eq_zero_iff _).1 h0
    choose B hB using hent
    exact ⟨Matrix.of B, Matrix.ext fun i j => hB i j⟩
  obtain ⟨B, hB⟩ := hB
  set C := liftScaled2p15 ((U * V).1.1 - 1) -
    (liftScaled2p15 (U.1.1 - 1) + liftScaled2p15 (V.1.1 - 1) +
      (3329 : ℤ) • (liftScaled2p15 (U.1.1 - 1) * liftScaled2p15 (V.1.1 - 1)))
  have hC : MW - (MX + MY + MX * MY) = (3329 : ℤ) • C := by
    simp only [MW, MX, MY, C, smul_sub, smul_add, smul_mul_assoc, mul_smul_comm]
  have heq : (2 ^ 15 : ℤ) • B = (3329 : ℤ) • C := hB.symm.trans hC
  have hcop : IsCoprime (3329 : ℤ) (2 ^ 15 : ℤ) := ⟨29441, -2991, by norm_num⟩
  have hent : ∀ i j, ∃ b' : Negacyclic ℤ N, B i j = (3329 : ℤ) • b' := by
    intro i j
    have hcoef : ∀ k : Fin N, (3329 : ℤ) ∣ Negacyclic.coefficients (B i j) k := by
      intro k
      have hk : (2 ^ 15 : ℤ) * Negacyclic.coefficients (B i j) k =
          (3329 : ℤ) * Negacyclic.coefficients (C i j) k := by
        have h1 : Negacyclic.coefficients (((2 ^ 15 : ℤ) • B) i j) k =
            Negacyclic.coefficients (((3329 : ℤ) • C) i j) k :=
          congr_arg (fun M => Negacyclic.coefficients (M i j) k) heq
        rw [Matrix.smul_apply, Matrix.smul_apply, map_zsmul, map_zsmul, Pi.smul_apply,
          Pi.smul_apply, zsmul_eq_mul, zsmul_eq_mul] at h1
        exact_mod_cast h1
      exact hcop.dvd_of_dvd_mul_left ⟨Negacyclic.coefficients (C i j) k, hk⟩
    choose z hz using hcoef
    refine ⟨Negacyclic.ofCoefficients z, ?_⟩
    ext k
    rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, congr_fun (Negacyclic.coefficients_ofCoefficients z) k,
      hz k]
    norm_cast
  choose B' hB' using hent
  exact ⟨Matrix.of B', hB.trans (congr_arg ((2 ^ 15 : ℤ) • ·) (Matrix.ext fun i j => hB' i j))⟩

/-- For any `U ∈ MLKEMUnitaryGroup (d + m) 256 15`, `(3329 : ℤ) • negacyclicBlockMatrixHom d m (liftScaled2p15 (U.1.1 - 1))`
lies in `(mlkemPublicGenQuery A).term 0 = (2 : ℤ) • (mlkemPublicGenQuery A).ring`. -/
theorem unitary_lift_mem_term0 {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod 256 3329))
    (U : MLKEMUnitaryGroup (d + m) 256 15) :
    (3329 : ℤ) • negacyclicBlockMatrixHom d m (liftScaled2p15 (U.1.1 - 1)) ∈
      (mlkemPublicGenQuery A).term 0 := by
  obtain ⟨Y, hY⟩ := U.2
  have hsub : U.1.1 - 1 = (2 : MLKEMUnitaryRing (d + m) 256 15) * Y := by
    simpa only [pow_one] using hY
  obtain ⟨H, hH⟩ := liftScaled2p15_even_of_two_mul hsub
  have hv := mlkemPublicGenQuery_validSplit hd hm A
  have hlen : (mlkemPublicGenQuery A).μ.length = 0 := by rw [hv.zero]; rfl
  have hterm : (mlkemPublicGenQuery A).term 0 = (2 : ℤ) • (mlkemPublicGenQuery A).ring :=
    (Pair.isChain_zero_iff (Pair.rr_mul_rr hv.pair.le)).1 (hlen ▸ hv.chain)
  rw [hterm, hH, map_zsmul, smul_comm]
  exact Submodule.smul_mem_pointwise_smul _ 2 _ (smul_3329_negacyclicBlockMatrixHom_mem_ring A H)

/-- **Explicit Group Homomorphism `MLKEMUnitaryGroup (d + m) 256 15 →* (mlkemPublicGenQuery A).Γ`**:
Maps each unitary congruence matrix `U ∈ MLKEMUnitaryGroup (d + m) 256 15` to
`Gam.of q.L q.M (q.term 0) ((3329 : ℤ) • negacyclicBlockMatrixHom d m (liftScaled2p15 (U.1.1 - 1)))`. -/
noncomputable def mlkemUnitaryToGam {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod 256 3329)) :
    MLKEMUnitaryGroup (d + m) 256 15 →* (mlkemPublicGenQuery A).Γ where
  toFun U :=
    let q := mlkemPublicGenQuery A
    Gam.of q.L q.M (q.term 0)
      ((3329 : ℤ) • negacyclicBlockMatrixHom d m (liftScaled2p15 (U.1.1 - 1)))
  map_one' := by
    let q := mlkemPublicGenQuery A
    have hval : liftScaled2p15 (((1 : MLKEMUnitaryGroup (d + m) 256 15).1.1) - 1) = 0 := by
      rw [show ((1 : MLKEMUnitaryGroup (d + m) 256 15).1.1) - 1 = 0 from sub_self _]
      exact liftScaled2p15_zero
    have hv := mlkemPublicGenQuery_validSplit hd hm A
    have hkap7 : 7 ≤ kap q.Rsq := (isLeast_kap hv.params.one_le_R).1.1
    have hnil : Pair.Setup q.S q.L q.N (Pair.endStr q.Ω) (q.term 0) (kap q.Rsq) :=
      ⟨hv.pair, ⟨_, hv.chain.isNil⟩, by omega⟩
    apply Subtype.ext; apply Units.ext
    rw [hnil.val_of (unitary_lift_mem_term0 hd hm A 1), hval, map_zero, smul_zero, induce_zero, add_zero]
    rfl
  map_mul' U V := by
    let q := mlkemPublicGenQuery A
    have hv := mlkemPublicGenQuery_validSplit hd hm A
    have hkap7 : 7 ≤ kap q.Rsq := (isLeast_kap hv.params.one_le_R).1.1
    have hnil : Pair.Setup q.S q.L q.N (Pair.endStr q.Ω) (q.term 0) (kap q.Rsq) :=
      ⟨hv.pair, ⟨_, hv.chain.isNil⟩, by omega⟩
    have hk15 : kap q.Rsq = 15 := mlkemQary_deterministic_sz_bounds.1
    set X := (3329 : ℤ) • negacyclicBlockMatrixHom d m (liftScaled2p15 (U.1.1 - 1))
    set Y := (3329 : ℤ) • negacyclicBlockMatrixHom d m (liftScaled2p15 (V.1.1 - 1))
    set W := (3329 : ℤ) • negacyclicBlockMatrixHom d m (liftScaled2p15 ((U * V).1.1 - 1))
    have hX : X ∈ q.term 0 := unitary_lift_mem_term0 hd hm A U
    have hY : Y ∈ q.term 0 := unitary_lift_mem_term0 hd hm A V
    have hW : W ∈ q.term 0 := unitary_lift_mem_term0 hd hm A (U * V)
    rw [hnil.of_mul_of hX hY]
    obtain ⟨B', hB'⟩ := liftScaled2p15_mul_diff U V
    have hmem : W - (X + Y + X * Y) ∈ (2 : ℤ) ^ kap q.Rsq • q.ring := by
      have heq : W - (X + Y + X * Y) =
          (2 : ℤ) ^ 15 • ((3329 : ℤ) • negacyclicBlockMatrixHom d m B') := by
        have hmap := congr_arg (negacyclicBlockMatrixHom d m) hB'
        simp only [map_sub, map_add, map_mul, map_zsmul] at hmap
        simpa only [X, Y, W] using hmap
      rw [hk15, heq]
      exact Submodule.smul_mem_pointwise_smul _ _ _ (smul_3329_negacyclicBlockMatrixHom_mem_ring A B')
    have hXY : X + Y + X * Y ∈ q.term 0 := by
      refine add_mem (add_mem hX hY) ?_
      have hlen : q.μ.length = 0 := by rw [hv.zero]; rfl
      have hterm : q.term 0 = (2 : ℤ) • q.ring :=
        (Pair.isChain_zero_iff (Pair.rr_mul_rr hv.pair.le)).1 (hlen ▸ hv.chain)
      rw [hterm] at hX hY ⊢
      obtain ⟨X', hX', hXeq⟩ := hX
      obtain ⟨Y', hY', hYeq⟩ := hY
      change (2 : ℤ) • X' = X at hXeq
      change (2 : ℤ) • Y' = Y at hYeq
      rw [← hXeq, ← hYeq, smul_mul_assoc, mul_smul_comm]
      exact Submodule.smul_mem_pointwise_smul _ 2 _
        (Submodule.smul_mem q.ring 2 (Pair.rr_mul_rr hv.pair.le (Submodule.mul_mem_mul hX' hY')))
    have hbot_ideal : IsIdeal (q.term 0) (⊥ : Submodule ℤ (Matrix (ModCoord d m 256) (ModCoord d m 256) ℚ)) :=
      ⟨bot_le, by simp⟩
    have hbot : (Gam.of q.L q.M (q.term 0) (X + Y + X * Y))⁻¹ * Gam.of q.L q.M (q.term 0) W ∈
        Gam.sub q.L q.M (q.term 0) ⊥ := by
      rw [hnil.inv_of_mul_of_mem_sub hbot_ideal hXY hW]
      simpa using hmem
    have hsub_bot : Gam.sub q.L q.M (q.term 0) ⊥ = ⊥ := by
      ext g
      rw [hnil.mem_sub hbot_ideal]
      simp only [Submodule.mem_bot, exists_eq_left, Subgroup.mem_bot]
      constructor
      · rintro rfl
        apply Subtype.ext; apply Units.ext
        rw [hnil.val_of (zero_mem _), induce_zero, add_zero]; rfl
      · rintro rfl
        apply Subtype.ext; apply Units.ext
        rw [hnil.val_of (zero_mem _), induce_zero, add_zero]; rfl
    rw [hsub_bot, Subgroup.mem_bot, inv_mul_eq_one] at hbot
    exact hbot.symm

/-! ## 3. Injectivity of `mlkemUnitaryToGam` and Containment of Orthogonal Symmetries -/

set_option maxRecDepth 2000 in
private lemma smul_3329_ring_mem_int {d m : ℕ}
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod 256 3329))
    {Z : Matrix (ModCoord d m 256) (ModCoord d m 256) ℚ}
    (hZ : Z ∈ (mlkemPublicGenQuery A).ring) (r c : ModCoord d m 256) :
    ∃ z : ℤ, ((3329 : ℤ) • Z) r c = (z : ℚ) := by
  have hstd := smul_3329_mlkemQary_rr_le_std A hZ
  obtain ⟨hnn, -⟩ := (Eight.mem_rr_mulStr).1 hstd
  have hec : Pi.single c (1 : ℚ) ∈ integerVectors (ModCoord d m 256) := by
    intro x
    by_cases hx : x = c
    · subst hx; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hx]⟩
  obtain ⟨z, hz⟩ := hnn (Pi.single c (1 : ℚ)) hec r
  refine ⟨z, ?_⟩
  have hmv : (((3329 : ℤ) • Z) *ᵥ Pi.single c (1 : ℚ)) r = ((3329 : ℤ) • Z) r c := by
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
  rw [← hmv, hz]

private lemma regular_col_zero_gen {N : ℕ} [NeZero N] (a : Negacyclic ℤ N) (r : Fin N) :
    Eight.regular (Negacyclic.basis ℤ N) a r 0 =
      ((Negacyclic.coefficients a r : ℤ) : ℚ) := by
  change ((Algebra.leftMulMatrix (Negacyclic.basis ℤ N) a r 0 : ℤ) : ℚ) = _
  congr 1
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  have hb0 : Negacyclic.basis ℤ N 0 = 1 := by
    ext k
    unfold Negacyclic.basis
    simp only [Module.Basis.coe_ofEquivFun]
    change Negacyclic.coefficients (Negacyclic.ofCoefficients (Pi.single (0 : Fin N) (1 : ℤ))) k = _
    rw [congr_fun (Negacyclic.coefficients_ofCoefficients _) k]
    by_cases hk : k = 0
    · subst hk; simp [Negacyclic.coefficients_one]
    · simp [hk, Negacyclic.coefficients_one]
  rw [hb0]
  change (Negacyclic.basis ℤ N).repr (a * 1) r = Negacyclic.coefficients a r
  rw [mul_one]
  rfl

private lemma unitary_eq_one_of_lift_dvd {u N : ℕ} [NeZero N] (U : MLKEMUnitaryGroup u N 15)
    (hdvd : ∀ i j : Fin u, ∀ r : Fin N,
      ((2 ^ 15 : ℕ) : ℤ) ∣ (3329 : ℤ) * (3329 : ℤ) *
        Negacyclic.coefficients (liftScaled2p15 (U.1.1 - 1) i j) r) :
    U = 1 := by
  have hU1 : U.1.1 - 1 = 0 := by
    have h3329 : (3329 : ZMod (2 ^ 15)) • (U.1.1 - 1) = 0 := by
      rw [← matMod2p15_smul_3329_liftScaled (U.1.1 - 1)]
      refine Matrix.ext fun i j => ?_
      ext r
      rw [Matrix.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.zero_apply, map_zero]
      change (3329 : ZMod (2 ^ 15)) * Negacyclic.coefficients (negacyclicMod2p15 N
        ((3329 : ℤ) • liftScaled2p15 (U.1.1 - 1) i j)) r = 0
      rw [map_zsmul, map_zsmul, Pi.smul_apply, zsmul_eq_mul, coeff_negacyclicMod2p15]
      have h0 : (((3329 : ℤ) * (3329 : ℤ) *
          Negacyclic.coefficients (liftScaled2p15 (U.1.1 - 1) i j) r : ℤ) : ZMod (2 ^ 15)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hdvd i j r)
      simpa only [Int.cast_mul, Int.cast_ofNat, mul_assoc] using h0
    calc U.1.1 - 1 = (1 : ZMod (2 ^ 15)) • (U.1.1 - 1) := (one_smul _ _).symm
      _ = (inv3329Mod2p15 * (3329 : ZMod (2 ^ 15))) • (U.1.1 - 1) := by
            rw [mul_comm, mul_inv3329Mod2p15]
      _ = inv3329Mod2p15 • ((3329 : ZMod (2 ^ 15)) • (U.1.1 - 1)) := mul_smul _ _ _
      _ = 0 := by rw [h3329, smul_zero]
  exact Subtype.ext (Subtype.ext (sub_eq_zero.1 hU1))

private lemma negacyclicBlockMatrixHom_apply_symm (d m : ℕ)
    (M : Matrix (Fin (d + m)) (Fin (d + m)) (Negacyclic ℤ 256))
    (i j : Fin (d + m)) (r : Fin 256) :
    negacyclicBlockMatrixHom d m M ((mlkemCoordEquiv d m).symm (i, r))
      ((mlkemCoordEquiv d m).symm (j, 0)) =
      Eight.regular (Negacyclic.basis ℤ 256) (M i j) r 0 := by
  change negacyclicProdMatrixHom (d + m) M
    ((mlkemCoordEquiv d m) ((mlkemCoordEquiv d m).symm (i, r)))
    ((mlkemCoordEquiv d m) ((mlkemCoordEquiv d m).symm (j, 0))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- `mlkemUnitaryToGam` is injective:
`MLKEMUnitaryGroup (d + m) 256 15` embeds faithfully as a subgroup of `(mlkemPublicGenQuery A).Γ`. -/
theorem mlkemUnitaryToGam_injective {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod 256 3329)) :
    Function.Injective (mlkemUnitaryToGam hd hm A) := by
  rw [injective_iff_map_eq_one]
  intro U hU
  let q := mlkemPublicGenQuery A
  have hv := mlkemPublicGenQuery_validSplit hd hm A
  have hkap7 : 7 ≤ kap q.Rsq := (isLeast_kap hv.params.one_le_R).1.1
  have hnil : Pair.Setup q.S q.L q.N (Pair.endStr q.Ω) (q.term 0) (kap q.Rsq) :=
    ⟨hv.pair, ⟨_, hv.chain.isNil⟩, by omega⟩
  have hk15 : kap q.Rsq = 15 := mlkemQary_deterministic_sz_bounds.1
  set X := (3329 : ℤ) • negacyclicBlockMatrixHom d m (liftScaled2p15 (U.1.1 - 1))
  have hX : X ∈ q.term 0 := unitary_lift_mem_term0 hd hm A U
  have hbot_ideal : IsIdeal (q.term 0) (⊥ : Submodule ℤ (Matrix (ModCoord d m 256) (ModCoord d m 256) ℚ)) :=
    ⟨bot_le, by simp⟩
  have hmem_bot : (Gam.of q.L q.M (q.term 0) 0)⁻¹ * Gam.of q.L q.M (q.term 0) X ∈
      Gam.sub q.L q.M (q.term 0) ⊥ := by
    have h0 : Gam.of q.L q.M (q.term 0) 0 = 1 := by
      apply Subtype.ext; apply Units.ext
      rw [hnil.val_of (zero_mem _), induce_zero, add_zero]; rfl
    rw [h0, inv_one, one_mul]
    dsimp only [mlkemUnitaryToGam, MonoidHom.coe_mk, OneHom.coe_mk] at hU
    rw [hU]; exact Subgroup.one_mem _
  rw [hnil.inv_of_mul_of_mem_sub hbot_ideal (zero_mem _) hX, sub_zero, bot_sup_eq, hk15] at hmem_bot
  obtain ⟨Z, hZ, hZX⟩ := hmem_bot
  change (2 : ℤ) ^ 15 • Z = X at hZX
  apply unitary_eq_one_of_lift_dvd U
  intro i j r
  let e := mlkemCoordEquiv d m
  obtain ⟨z, hz⟩ := smul_3329_ring_mem_int A hZ (e.symm (i, r)) (e.symm (j, 0))
  have h1 : ((3329 : ℤ) • X) (e.symm (i, r)) (e.symm (j, 0)) =
      ((2 : ℤ) ^ 15 : ℚ) * (z : ℚ) := by
    rw [← hZX, smul_comm]
    change ((2 : ℤ) ^ 15 : ℚ) * ((3329 : ℤ) • Z) (e.symm (i, r)) (e.symm (j, 0)) = _
    rw [hz]
  have h2 : ((3329 : ℤ) • X) (e.symm (i, r)) (e.symm (j, 0)) =
      (((3329 : ℤ) * (3329 : ℤ) *
        Negacyclic.coefficients (liftScaled2p15 (U.1.1 - 1) i j) r : ℤ) : ℚ) := by
    change (3329 : ℚ) * ((3329 : ℚ) *
      negacyclicBlockMatrixHom d m (liftScaled2p15 (U.1.1 - 1))
        (e.symm (i, r)) (e.symm (j, 0))) = _
    have hblk := negacyclicBlockMatrixHom_apply_symm d m (liftScaled2p15 (U.1.1 - 1)) i j r
    rw [hblk, regular_col_zero_gen]
    push_cast; ring
  have hint : (3329 : ℤ) * (3329 : ℤ) *
      Negacyclic.coefficients (liftScaled2p15 (U.1.1 - 1) i j) r = (2 : ℤ) ^ 15 * z := by
    exact_mod_cast h2.symm.trans h1
  exact ⟨z, by exact_mod_cast hint⟩

private lemma orth_lift_diff_gen {u N : ℕ} [NeZero N]
    {W : Matrix (Fin u) (Fin u) (Negacyclic ℤ N)}
    {g : MLKEMUnitaryGroup u N 15} (hg : g.1.1 = matMod2p15 u N W) :
    ∃ B : Matrix (Fin u) (Fin u) (Negacyclic ℤ N),
      (3329 : ℤ) • liftScaled2p15 (g.1.1 - 1) - (W - 1) = (2 : ℤ) ^ 15 • B := by
  set D : Matrix (Fin u) (Fin u) (Negacyclic ℤ N) := (3329 : ℤ) • liftScaled2p15 (g.1.1 - 1) - (W - 1)
  have hdiff_mod : matMod2p15 u N D = 0 := by
    rw [show D = (3329 : ℤ) • liftScaled2p15 (g.1.1 - 1) - (W - 1) from rfl,
      map_sub, matMod2p15_smul_3329_liftScaled, map_sub, map_one, hg, sub_self]
  have hent : ∀ i j, ∃ b : Negacyclic ℤ N, D i j = (2 : ℤ) ^ 15 • b := by
    intro i j
    have h0 : negacyclicMod2p15 N (D i j) = 0 := congr_fun₂ hdiff_mod i j
    exact (negacyclicMod2p15_eq_zero_iff _).1 h0
  choose B hB using hent
  exact ⟨Matrix.of B, Matrix.ext fun i j => hB i j⟩

set_option maxRecDepth 2000 in
/-- **Every Orthogonal Symmetry `W ∈ O(q.L, 1; 2 q.ring)` Lands in `(mlkemUnitaryToGam hd hm A).range`**:
Given any `W : Matrix (Fin (d + m)) (Fin (d + m)) (Negacyclic ℤ 256)` with `star W * W = 1`,
`W * star W = 1`, `W - 1 = 2 * Y`, and `negacyclicBlockMatrixHom d m (W - 1) ∈ q.term 0`,
there exists `g : MLKEMUnitaryGroup (d + m) 256 15` such that
`mlkemUnitaryToGam hd hm A g = Gam.of q.L q.M (q.term 0) (negacyclicBlockMatrixHom d m (W - 1))`. -/
theorem orth_mem_mlkemUnitaryToGam_range {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod 256 3329))
    {W Y : Matrix (Fin (d + m)) (Fin (d + m)) (Negacyclic ℤ 256)}
    (hunit_l : star W * W = 1) (hunit_r : W * star W = 1) (hcongr : W - 1 = 2 * Y)
    (hmem_term : negacyclicBlockMatrixHom d m (W - 1) ∈ (mlkemPublicGenQuery A).term 0) :
    ∃ g : MLKEMUnitaryGroup (d + m) 256 15,
      mlkemUnitaryToGam hd hm A g =
        Gam.of (mlkemPublicGenQuery A).L (mlkemPublicGenQuery A).M ((mlkemPublicGenQuery A).term 0)
          (negacyclicBlockMatrixHom d m (W - 1)) := by
  obtain ⟨g, hg⟩ := orthMatrix_mem_mlkemUnitaryGroup (κ := 15) hunit_l hunit_r hcongr
  refine ⟨g, ?_⟩
  let q := mlkemPublicGenQuery A
  have hv := mlkemPublicGenQuery_validSplit hd hm A
  have hkap7 : 7 ≤ kap q.Rsq := (isLeast_kap hv.params.one_le_R).1.1
  have hnil : Pair.Setup q.S q.L q.N (Pair.endStr q.Ω) (q.term 0) (kap q.Rsq) :=
    ⟨hv.pair, ⟨_, hv.chain.isNil⟩, by omega⟩
  have hk15 : kap q.Rsq = 15 := mlkemQary_deterministic_sz_bounds.1
  have hX : (3329 : ℤ) • negacyclicBlockMatrixHom d m (liftScaled2p15 (g.1.1 - 1)) ∈ q.term 0 :=
    unitary_lift_mem_term0 hd hm A g
  obtain ⟨B, hB⟩ := orth_lift_diff_gen (g := g) hg
  generalize hM : liftScaled2p15 (g.1.1 - 1) = M at hX hB
  set X := (3329 : ℤ) • negacyclicBlockMatrixHom d m M
  set XW := negacyclicBlockMatrixHom d m (W - 1)
  have hmap : X - XW = (2 : ℤ) ^ 15 • negacyclicBlockMatrixHom d m B := by
    have h := congr_arg (negacyclicBlockMatrixHom d m) hB
    rw [map_sub, map_zsmul, map_zsmul] at h
    exact h
  -- By Bezout (`29441 * 3329 - 2991 * 2^15 = 1`), `negacyclicBlockMatrixHom d m B ∈ q.ring`
  have hB_ring : negacyclicBlockMatrixHom d m B ∈ q.ring := by
    have h1 : (3329 : ℤ) • negacyclicBlockMatrixHom d m B ∈ q.ring :=
      smul_3329_negacyclicBlockMatrixHom_mem_ring A B
    have h2 : (2 : ℤ) ^ 15 • negacyclicBlockMatrixHom d m B ∈ q.ring := by
      rw [← hmap]
      have hlen : q.μ.length = 0 := by rw [hv.zero]; rfl
      have hterm : q.term 0 = (2 : ℤ) • q.ring :=
        (Pair.isChain_zero_iff (Pair.rr_mul_rr hv.pair.le)).1 (hlen ▸ hv.chain)
      have hterm_le : q.term 0 ≤ q.ring := by
        rw [hterm]
        rintro _ ⟨Z, hZ, rfl⟩
        exact Submodule.smul_mem q.ring 2 hZ
      exact sub_mem (hterm_le hX) (hterm_le hmem_term)
    have hbez : negacyclicBlockMatrixHom d m B =
        (29441 : ℤ) • ((3329 : ℤ) • negacyclicBlockMatrixHom d m B) -
        (2991 : ℤ) • ((2 : ℤ) ^ 15 • negacyclicBlockMatrixHom d m B) := by
      rw [smul_smul, smul_smul, ← sub_smul]
      norm_num
    rw [hbez]
    exact sub_mem (Submodule.smul_mem q.ring 29441 h1) (Submodule.smul_mem q.ring 2991 h2)
  have hmem : X - XW ∈ (2 : ℤ) ^ kap q.Rsq • q.ring := by
    rw [hk15, hmap]
    exact Submodule.smul_mem_pointwise_smul _ _ _ hB_ring
  have hbot_ideal : IsIdeal (q.term 0) (⊥ : Submodule ℤ (Matrix (ModCoord d m 256) (ModCoord d m 256) ℚ)) :=
    ⟨bot_le, by simp⟩
  have hbot : (Gam.of q.L q.M (q.term 0) XW)⁻¹ * Gam.of q.L q.M (q.term 0) X ∈
      Gam.sub q.L q.M (q.term 0) ⊥ := by
    rw [hnil.inv_of_mul_of_mem_sub hbot_ideal hmem_term hX, bot_sup_eq]
    exact hmem
  have hsub_bot : Gam.sub q.L q.M (q.term 0) ⊥ = ⊥ := by
    ext x
    rw [hnil.mem_sub hbot_ideal]
    simp only [Submodule.mem_bot, exists_eq_left, Subgroup.mem_bot]
    constructor
    · rintro rfl
      apply Subtype.ext; apply Units.ext
      rw [hnil.val_of (zero_mem _), induce_zero, add_zero]; rfl
    · rintro rfl
      apply Subtype.ext; apply Units.ext
      rw [hnil.val_of (zero_mem _), induce_zero, add_zero]; rfl
  rw [hsub_bot, Subgroup.mem_bot, inv_mul_eq_one] at hbot
  dsimp only [mlkemUnitaryToGam, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [hM]
  exact hbot.symm

/-! ### Full Containment of `hv.setup.barHom.range` inside `(mlkemUnitaryToGam hd hm A).range` -/

private lemma regular_conjugate_eq_transpose {N : ℕ} [NeZero N] (a : Negacyclic ℤ N) :
    Eight.regular (Negacyclic.basis ℤ N) (Negacyclic.conjugate a) =
      (Eight.regular (Negacyclic.basis ℤ N) a)ᵀ := by
  ext r s
  rw [Matrix.transpose_apply]
  simp only [Eight.regular, RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.leftMulMatrix_eq_repr_mul, Int.coe_castRingHom]
  change (((Negacyclic.conjugate a * Negacyclic.basis ℤ N s).coefficients r : ℤ) : ℚ) =
    (((a * Negacyclic.basis ℤ N r).coefficients s : ℤ) : ℚ)
  congr 1
  have hcb : ∀ k l : Fin N, (Negacyclic.basis ℤ N k).coefficients l = if k = l then 1 else 0 := by
    intro k l
    change (Negacyclic.basis ℤ N).repr (Negacyclic.basis ℤ N k) l = _
    rw [Module.Basis.repr_self, Finsupp.single_apply]
  have h1 : ∀ z : Negacyclic ℤ N, ∀ k : Fin N,
      z.coefficients k = (z * Negacyclic.conjugate (Negacyclic.basis ℤ N k)).coefficients 0 := by
    intro z k
    rw [Negacyclic.coefficients_mul_conjugate_zero]
    rw [Finset.sum_eq_single k]
    · simp [hcb]
    · intro l _ hlk; simp [hcb, Ne.symm hlk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [h1 _ r, h1 _ s]
  have hconj0 : ∀ w : Negacyclic ℤ N, (Negacyclic.conjugate w).coefficients 0 = w.coefficients 0 := by
    intro w; rw [Negacyclic.coefficients_conjugate]; simp
  rw [← hconj0 (a * Negacyclic.basis ℤ N r * Negacyclic.conjugate (Negacyclic.basis ℤ N s))]
  refine congrArg (fun x => Negacyclic.coefficients x 0) ?_
  rw [map_mul, map_mul, Negacyclic.conjugate_conjugate]
  ring

private lemma negacyclicBlockMatrixHom_star (d m : ℕ)
    (M : Matrix (Fin (d + m)) (Fin (d + m)) (Negacyclic ℤ 256)) :
    negacyclicBlockMatrixHom d m (star M) = (negacyclicBlockMatrixHom d m M)ᵀ := by
  let e := mlkemCoordEquiv d m
  ext p q
  obtain ⟨⟨i, r⟩, rfl⟩ := e.symm.surjective p
  obtain ⟨⟨j, s⟩, rfl⟩ := e.symm.surjective q
  change negacyclicProdMatrixHom (d + m) (star M) (e (e.symm (i, r))) (e (e.symm (j, s))) =
    negacyclicProdMatrixHom (d + m) M (e (e.symm (j, s))) (e (e.symm (i, r)))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change Eight.regular (Negacyclic.basis ℤ 256) (Negacyclic.conjugate (M j i)) r s =
    Eight.regular (Negacyclic.basis ℤ 256) (M j i) s r
  rw [regular_conjugate_eq_transpose]; rfl

private lemma negacyclicBlockMatrixHom_injective (d m : ℕ) :
    Function.Injective (negacyclicBlockMatrixHom d m) := by
  rw [injective_iff_map_eq_zero]
  intro M hM
  refine Matrix.ext fun i j => Negacyclic.ext fun r => ?_
  have h0 := congr_fun₂ hM ((mlkemCoordEquiv d m).symm (i, r)) ((mlkemCoordEquiv d m).symm (j, 0))
  rw [negacyclicBlockMatrixHom_apply_symm, regular_col_zero_gen, Matrix.zero_apply] at h0
  rw [Matrix.zero_apply, map_zero]
  exact_mod_cast h0

private lemma regular_basis_col_zero {N : ℕ} [NeZero N] (s u : Fin N) :
    Eight.regular (Negacyclic.basis ℤ N) (Negacyclic.basis ℤ N s) u 0 = if u = s then 1 else 0 := by
  rw [regular_col_zero_gen]
  have hcb : (Negacyclic.basis ℤ N s).coefficients u = if s = u then 1 else 0 := by
    change (Negacyclic.basis ℤ N).repr (Negacyclic.basis ℤ N s) u = _
    rw [Module.Basis.repr_self, Finsupp.single_apply]
  rw [hcb]
  by_cases h : u = s
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma regular_basis_comm {N : ℕ} [NeZero N] (s t r : Fin N) :
    Eight.regular (Negacyclic.basis ℤ N) (Negacyclic.basis ℤ N s) r t =
      Eight.regular (Negacyclic.basis ℤ N) (Negacyclic.basis ℤ N t) r s := by
  simp only [Eight.regular, RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.leftMulMatrix_eq_repr_mul, Int.coe_castRingHom]
  congr 1
  rw [mul_comm]

private lemma regular_linear_comb {N : ℕ} [NeZero N] (c : Fin N → ℤ) (r s : Fin N) :
    Eight.regular (Negacyclic.basis ℤ N) (∑ t : Fin N, c t • Negacyclic.basis ℤ N t) r s =
      ∑ t : Fin N, Eight.regular (Negacyclic.basis ℤ N) (Negacyclic.basis ℤ N s) r t * (c t : ℚ) := by
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_zsmul, Matrix.smul_apply, zsmul_eq_mul, mul_comm, regular_basis_comm]

private lemma negacyclicBlockMatrixHom_surj_rr_int (d m : ℕ)
    {Z : Matrix (ModCoord d m 256) (ModCoord d m 256) ℚ}
    (hZ : Z ∈ Pair.rr (integerVectors (ModCoord d m 256)) (integerVectors (ModCoord d m 256))
      (Eight.mulStr (Negacyclic.basis ℤ 256) (mlkemBlockRep d m))) :
    ∃ Y : Matrix (Fin (d + m)) (Fin (d + m)) (Negacyclic ℤ 256),
      negacyclicBlockMatrixHom d m Y = Z := by
  obtain ⟨hnn, hcomm⟩ := Eight.mem_rr_mulStr.1 hZ
  let e := mlkemCoordEquiv d m
  have hent : ∀ p q, ∃ z : ℤ, Z p q = (z : ℚ) := by
    intro p q
    have hq : Pi.single q (1 : ℚ) ∈ integerVectors (ModCoord d m 256) := by
      intro c
      by_cases hcq : c = q
      · subst hcq; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Pi.single_eq_of_ne hcq]⟩
    obtain ⟨z, hz⟩ := hnn (Pi.single q 1) hq p
    refine ⟨z, ?_⟩
    have hmv : (Z *ᵥ Pi.single q (1 : ℚ)) p = Z p q := by
      rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
    rw [← hmv]; exact hz
  choose zMat hzMat using hent
  let Y : Matrix (Fin (d + m)) (Fin (d + m)) (Negacyclic ℤ 256) :=
    Matrix.of fun i j => ∑ t : Fin 256, zMat (e.symm (i, t)) (e.symm (j, 0)) • Negacyclic.basis ℤ 256 t
  refine ⟨Y, ?_⟩
  ext p q
  obtain ⟨⟨i, r⟩, rfl⟩ := e.symm.surjective p
  obtain ⟨⟨j, s⟩, rfl⟩ := e.symm.surjective q
  have hc := congr_fun₂ (hcomm (Negacyclic.basis ℤ 256 s)) (e.symm (i, r)) (e.symm (j, 0))
  have hrep_apply : ∀ (a : Negacyclic ℤ 256) (k l : Fin (d + m)) (u v : Fin 256),
      mlkemBlockRep d m a (e.symm (k, u)) (e.symm (l, v)) =
        if k = l then Eight.regular (Negacyclic.basis ℤ 256) a u v else 0 := by
    intro a k l u v
    change Eight.copies (d + m) (Fin 256) (Eight.regular (Negacyclic.basis ℤ 256) a)
      (e (e.symm (k, u))) (e (e.symm (l, v))) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp [Eight.copies, Matrix.one_apply]
  have hlhs : (Z * mlkemBlockRep d m (Negacyclic.basis ℤ 256 s)) (e.symm (i, r)) (e.symm (j, 0)) =
      Z (e.symm (i, r)) (e.symm (j, s)) := by
    rw [Matrix.mul_apply, ← e.symm.sum_comp]
    rw [Finset.sum_eq_single (j, s)]
    · rw [hrep_apply]; simp only [↓reduceIte, regular_basis_col_zero, mul_one]
    · rintro ⟨k, u⟩ _ hne
      rw [hrep_apply]
      by_cases hkj : k = j
      · subst hkj
        have hus : u ≠ s := fun h => hne (by subst h; rfl)
        simp only [↓reduceIte, regular_basis_col_zero, hus, mul_zero]
      · simp only [hkj, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrhs : (mlkemBlockRep d m (Negacyclic.basis ℤ 256 s) * Z) (e.symm (i, r)) (e.symm (j, 0)) =
      Eight.regular (Negacyclic.basis ℤ 256) (Y i j) r s := by
    rw [Matrix.mul_apply, ← e.symm.sum_comp]
    have hsum : ∑ x : Fin (d + m) × Fin 256,
        mlkemBlockRep d m (Negacyclic.basis ℤ 256 s) (e.symm (i, r)) (e.symm x) *
          Z (e.symm x) (e.symm (j, 0)) =
        ∑ t : Fin 256,
          Eight.regular (Negacyclic.basis ℤ 256) (Negacyclic.basis ℤ 256 s) r t *
            (zMat (e.symm (i, t)) (e.symm (j, 0)) : ℚ) := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [hrep_apply]; simp only [↓reduceIte, hzMat]
      · intro k _ hki
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [hrep_apply]; simp only [Ne.symm hki, ↓reduceIte, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum]
    have hYij : Y i j = ∑ t : Fin 256, zMat (e.symm (i, t)) (e.symm (j, 0)) • Negacyclic.basis ℤ 256 t :=
      Matrix.of_apply _ i j
    rw [hYij]
    exact (regular_linear_comb (fun t => zMat (e.symm (i, t)) (e.symm (j, 0))) r s).symm
  rw [hlhs, hrhs] at hc
  have hblk : ∀ M : Matrix (Fin (d + m)) (Fin (d + m)) (Negacyclic ℤ 256),
      negacyclicBlockMatrixHom d m M (e.symm (i, r)) (e.symm (j, s)) =
        Eight.regular (Negacyclic.basis ℤ 256) (M i j) r s := by
    intro M
    change negacyclicProdMatrixHom (d + m) M (e (e.symm (i, r))) (e (e.symm (j, s))) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  rw [hblk Y]
  exact hc.symm

private lemma matMod2p15_star {u N : ℕ} [NeZero N] (M : Matrix (Fin u) (Fin u) (Negacyclic ℤ N)) :
    matMod2p15 u N (star M) = star (matMod2p15 u N M) := by
  refine Matrix.ext fun i j => Negacyclic.ext fun r => ?_
  change (negacyclicMod2p15 N (Negacyclic.conjugate (M j i))).coefficients r =
    (Negacyclic.conjugate (negacyclicMod2p15 N (M j i))).coefficients r
  simp only [Negacyclic.coefficients_conjugate, coeff_negacyclicMod2p15]
  split_ifs <;> simp

/-- **Full Containment of `OrthQ` inside `mlkemUnitaryToGam.range`**:
Every element of `H = hv.setup.barHom.range` (the image of the full orthogonal symmetry group
`OrthQ q.S q.L (Pair.endStr q.Ω) (q.term 0)` inside `(mlkemPublicGenQuery A).Γ`) lies in the
range of `mlkemUnitaryToGam hd hm A`. -/
theorem barHom_range_le_mlkemUnitaryToGam_range {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod 256 3329)) :
    (mlkemPublicGenQuery_validSplit hd hm A).toValid.setup.barHom.range ≤
      (mlkemUnitaryToGam hd hm A).range := by
  let q := mlkemPublicGenQuery A
  have hvSplit := mlkemPublicGenQuery_validSplit hd hm A
  have hv := hvSplit.toValid
  have hnil := hv.setup
  have hk15 : kap q.Rsq = 15 := mlkemQary_deterministic_sz_bounds.1
  rintro _ ⟨g_orth, rfl⟩
  let U : Matrix (ModCoord d m 256) (ModCoord d m 256) ℚ := g_orth.1.1
  have hU_term : U - 1 ∈ q.term 0 := g_orth.2.2
  have hU_t_mul : Uᵀ * U = 1 := by
    have h := g_orth.2.1.1.1
    change Uᵀ * 1 * U = 1 at h
    simpa using h
  have hU_mul_t : U * Uᵀ = 1 := mul_eq_one_comm.1 hU_t_mul
  have hterm : q.term 0 = (2 : ℤ) • q.ring := hvSplit.term_zero
  obtain ⟨Z, hZ, hZU⟩ := (hterm ▸ hU_term)
  change (2 : ℤ) • Z = U - 1 at hZU
  -- `3329 • Z` lies in `Rstd`, so `3329 • Z = negacyclicBlockMatrixHom d m Y'` for integral `Y'`
  have h3329Z : (3329 : ℤ) • Z ∈ Pair.rr (integerVectors (ModCoord d m 256))
      (integerVectors (ModCoord d m 256)) (Eight.mulStr (Negacyclic.basis ℤ 256) (mlkemBlockRep d m)) := by
    dsimp only [q, GenQuery.ring, mlkemPublicGenQuery] at hZ
    exact smul_3329_mlkemQary_rr_le_std A hZ
  obtain ⟨Y', hY'⟩ := negacyclicBlockMatrixHom_surj_rr_int d m h3329Z
  let M_int : Matrix (Fin (d + m)) (Fin (d + m)) (Negacyclic ℤ 256) := (3329 : ℤ) • 1 + (2 : ℤ) • Y'
  have hM_map : negacyclicBlockMatrixHom d m M_int = (3329 : ℤ) • U := by
    simp only [M_int, map_add, map_zsmul, map_one, hY']
    have hU_eq : U = 1 + (2 : ℤ) • Z := by rw [hZU]; abel
    rw [hU_eq, smul_add, smul_comm (3329 : ℤ) (2 : ℤ) Z]
  have hM_star_l : star M_int * M_int = (3329 ^ 2 : ℤ) • 1 := by
    apply negacyclicBlockMatrixHom_injective d m
    rw [map_mul, negacyclicBlockMatrixHom_star, hM_map, map_zsmul, map_one,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hU_t_mul, smul_smul]
    norm_num
  have hM_star_r : M_int * star M_int = (3329 ^ 2 : ℤ) • 1 := by
    apply negacyclicBlockMatrixHom_injective d m
    rw [map_mul, negacyclicBlockMatrixHom_star, hM_map, map_zsmul, map_one,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hU_mul_t, smul_smul]
    norm_num
  -- Reduce `M_int` mod `2^15` and scale by `inv3329Mod2p15 = 29441`
  let Wbar : MLKEMUnitaryRing (d + m) 256 15 :=
    (inv3329Mod2p15 : ZMod (2 ^ 15)) • matMod2p15 (d + m) 256 M_int
  have hinv_mul : (inv3329Mod2p15 : ZMod (2 ^ 15)) * (3329 : ZMod (2 ^ 15)) = 1 := by decide
  have hstar_scalar : ∀ (c : ZMod (2 ^ 15)) (X : MLKEMUnitaryRing (d + m) 256 15),
      star (c • X) = c • star X := by
    intro c X
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.star_apply, Matrix.smul_apply]
    exact map_smul Negacyclic.conjugate c (X j i)
  have hzsmul : ∀ (k : ℤ) (A : MLKEMUnitaryRing (d + m) 256 15),
      k • A = (k : ZMod (2 ^ 15)) • A := fun k A => by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.smul_apply, Int.cast_smul_eq_zsmul]
  have hW_star_l : star Wbar * Wbar = 1 := by
    dsimp only [Wbar]
    rw [hstar_scalar, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← matMod2p15_star, ← map_mul, hM_star_l, map_zsmul, map_one, hzsmul, smul_smul]
    have h1 : inv3329Mod2p15 * inv3329Mod2p15 * ((3329 ^ 2 : ℤ) : ZMod (2 ^ 15)) = 1 := by decide
    rw [h1, one_smul]
  have hW_star_r : Wbar * star Wbar = 1 := by
    dsimp only [Wbar]
    rw [hstar_scalar, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← matMod2p15_star, ← map_mul, hM_star_r, map_zsmul, map_one, hzsmul, smul_smul]
    have h1 : inv3329Mod2p15 * inv3329Mod2p15 * ((3329 ^ 2 : ℤ) : ZMod (2 ^ 15)) = 1 := by decide
    rw [h1, one_smul]
  have hW_congr : Wbar - 1 = 2 ^ 1 * ((inv3329Mod2p15 : ZMod (2 ^ 15)) • matMod2p15 (d + m) 256 Y') := by
    dsimp only [Wbar, M_int]
    rw [map_add, map_zsmul, map_zsmul, map_one, smul_add, pow_one, hzsmul, smul_smul]
    have h1 : inv3329Mod2p15 * ((3329 : ℤ) : ZMod (2 ^ 15)) = 1 := by decide
    rw [h1, one_smul, add_sub_cancel_left]
    refine Matrix.ext fun i j => ?_
    simp [two_mul, two_smul, smul_add]
  let g : MLKEMUnitaryGroup (d + m) 256 15 :=
    ⟨⟨Wbar, hW_star_l, hW_star_r⟩, ⟨(inv3329Mod2p15 : ZMod (2 ^ 15)) • matMod2p15 (d + m) 256 Y', hW_congr⟩⟩
  refine ⟨g, ?_⟩
  -- Show `mlkemUnitaryToGam hd hm A g = hv.setup.barHom g_orth`
  have hX : (3329 : ℤ) • negacyclicBlockMatrixHom d m (liftScaled2p15 (g.1.1 - 1)) ∈ q.term 0 :=
    unitary_lift_mem_term0 hd hm A g
  set D : Matrix (Fin (d + m)) (Fin (d + m)) (Negacyclic ℤ 256) :=
    (3329 : ℤ) • ((3329 : ℤ) • liftScaled2p15 (g.1.1 - 1)) - (2 : ℤ) • Y'
  have hdiff_mod : matMod2p15 (d + m) 256 D = 0 := by
    dsimp only [D]
    rw [map_sub, map_zsmul, matMod2p15_smul_3329_liftScaled]
    change (3329 : ℤ) • (Wbar - 1) - matMod2p15 (d + m) 256 ((2 : ℤ) • Y') = 0
    rw [hW_congr, pow_one, map_zsmul, hzsmul, two_mul, smul_add, smul_smul]
    have h3329 : ((3329 : ℤ) : ZMod (2 ^ 15)) * inv3329Mod2p15 = 1 := by decide
    rw [h3329, one_smul, two_smul, sub_self]
  have hent_B : ∀ i j, ∃ b : Negacyclic ℤ 256, D i j = (2 : ℤ) ^ 15 • b := by
    intro i j
    have hij : negacyclicMod2p15 256 (D i j) = 0 := by
      have h := congr_fun₂ hdiff_mod i j
      simpa [matMod2p15, RingHom.mapMatrix_apply] using h
    exact (negacyclicMod2p15_eq_zero_iff (D i j)).1 hij
  choose B hB using hent_B
  have hB_eq : D = (2 : ℤ) ^ 15 • Matrix.of B := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.smul_apply, Matrix.of_apply]
    exact hB i j
  dsimp only [D] at hB_eq
  generalize hM : liftScaled2p15 (g.1.1 - 1) = M at hX hB_eq
  set X := (3329 : ℤ) • negacyclicBlockMatrixHom d m M
  set XU := U - 1
  have hmap : (3329 : ℤ) • (X - XU) = (2 : ℤ) ^ 15 • negacyclicBlockMatrixHom d m (Matrix.of B) := by
    have h := congr_arg (negacyclicBlockMatrixHom d m) hB_eq
    rw [map_sub, map_zsmul, map_zsmul, map_zsmul, map_zsmul, hY'] at h
    rw [smul_sub, ← hZU, smul_comm (3329 : ℤ) (2 : ℤ) Z]
    exact h
  have hterm_le : q.term 0 ≤ q.ring := by
    rw [hterm]
    rintro _ ⟨W, hW, rfl⟩
    exact Submodule.smul_mem q.ring 2 hW
  have h1 : (3329 ^ 2 : ℤ) • (X - XU) ∈ (2 : ℤ) ^ 15 • q.ring := by
    have hsq : (3329 ^ 2 : ℤ) • (X - XU) = (2 : ℤ) ^ 15 • ((3329 : ℤ) • negacyclicBlockMatrixHom d m (Matrix.of B)) := by
      calc (3329 ^ 2 : ℤ) • (X - XU)
          = (3329 : ℤ) • ((3329 : ℤ) • (X - XU)) := by rw [smul_smul]; norm_num
        _ = (3329 : ℤ) • ((2 : ℤ) ^ 15 • negacyclicBlockMatrixHom d m (Matrix.of B)) := by rw [hmap]
        _ = (2 : ℤ) ^ 15 • ((3329 : ℤ) • negacyclicBlockMatrixHom d m (Matrix.of B)) := smul_comm _ _ _
    rw [hsq]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (smul_3329_negacyclicBlockMatrixHom_mem_ring A (Matrix.of B))
  have h2 : (2 : ℤ) ^ 15 • (X - XU) ∈ (2 : ℤ) ^ 15 • q.ring :=
    Submodule.smul_mem_pointwise_smul _ _ _ (sub_mem (hterm_le hX) (hterm_le hU_term))
  -- Bezout: `26113 * 3329^2 - 8831499 * 2^15 = 1`
  have hbez : X - XU = (26113 : ℤ) • ((3329 ^ 2 : ℤ) • (X - XU)) -
      (8831499 : ℤ) • ((2 : ℤ) ^ 15 • (X - XU)) := by
    rw [smul_smul, smul_smul, ← sub_smul]
    norm_num
  have hmem : X - XU ∈ (2 : ℤ) ^ kap q.Rsq • q.ring := by
    rw [hk15, hbez]
    exact sub_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  have hbot_ideal : IsIdeal (q.term 0) (⊥ : Submodule ℤ (Matrix (ModCoord d m 256) (ModCoord d m 256) ℚ)) :=
    ⟨bot_le, by simp⟩
  have hbot : (Gam.of q.L q.M (q.term 0) XU)⁻¹ * Gam.of q.L q.M (q.term 0) X ∈
      Gam.sub q.L q.M (q.term 0) ⊥ := by
    rw [hnil.inv_of_mul_of_mem_sub hbot_ideal hU_term hX, bot_sup_eq]
    exact hmem
  have hsub_bot : Gam.sub q.L q.M (q.term 0) ⊥ = ⊥ := by
    ext x
    rw [hnil.mem_sub hbot_ideal]
    simp only [Submodule.mem_bot, exists_eq_left, Subgroup.mem_bot]
    constructor
    · rintro rfl
      apply Subtype.ext; apply Units.ext
      rw [hnil.val_of (zero_mem _), induce_zero, add_zero]; rfl
    · rintro rfl
      apply Subtype.ext; apply Units.ext
      rw [hnil.val_of (zero_mem _), induce_zero, add_zero]; rfl
  rw [hsub_bot, Subgroup.mem_bot, inv_mul_eq_one] at hbot
  dsimp only [mlkemUnitaryToGam, MonoidHom.coe_mk, OneHom.coe_mk, Setup.barHom_apply]
  rw [hM]
  exact hbot.symm

/-- **Pushforward of Subgroup Generators**:
If `H ≤ ι.range` and `S` generates `H.comap ι`, then `ι '' S` generates `H`. -/
theorem comap_generators_pushforward {G K : Type*} [Group G] [Group K]
    (ι : K →* G) {H : Subgroup G} (hH : H ≤ ι.range) {S : Set K}
    (hS : Subgroup.closure S = H.comap ι) :
    Subgroup.closure (ι '' S) = H := by
  rw [← MonoidHom.map_closure, hS, Subgroup.map_comap_eq, inf_eq_right.2 hH]

/-! ## 4. Plugging `mlkemUnitaryToGam` Directly into `P01`'s Theorem 32.16 on `mlkemKannanGenQuery A t` -/

/-- **Concrete Unitary-Subgroup Recovery Directly on `(mlkemKannanGenQuery A t).Γ`**:
For EVERY ML-KEM-512 / 768 / 1024 public key `(A, t)` at `n = 256, q = 3329` (`d ∈ {2, 3, 4}`,
`u = 2 * d + 1 ∈ {5, 7, 9}`), restricting any `P01` ambient `(mlkemKannanGenQuery A t).Γ`
state preparation `(U_G, prep)` hiding `H ≤ (mlkemKannanGenQuery A t).Γ` along the explicit
homomorphism `ι := mlkemUnitaryToGam (mlkemAugMatrix A t)` recovers generators of `H.comap ι`
via `P01`'s exact unmodified Theorem 32.16 circuit using `Stab.prepCount 14 μ 1` calls to `prep`
(`< 2^166` for ML-KEM-512, `< 2^180` for ML-KEM-768, `< 2^190` for ML-KEM-1024). -/
theorem mlkemKannan_unitary_embedding_and_recovery {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329)
    {n_G : ℕ} (e_G : (mlkemKannanGenQuery A t).Γ ≃ F2.V n_G)
    {H : Subgroup (mlkemKannanGenQuery A t).Γ}
    {Λ Λ₀ : Type} [Enc Λ] [Fintype Λ₀] [DecidableEq Λ₀]
    {f : Λ₀ → Λ} {Δ : Sieve.Representation (mlkemKannanGenQuery A t).Γ Λ₀} {ψ : Λ₀ → ℂ}
    {U_G : Action (F2.V n_G) Λ} {prep : Staged Unit Λ} {ε₁ : ℝ}
    (hplain_prep : prep.count prepName = 0)
    (hplain_U : ∀ g, (U_G g).count prepName = 0)
    (hact : ∀ g, Restricts f f (Δ.act g) (U_G (e_G g)).mat)
    (hstate : ∀ a, prep.mat (f a) () = ψ a)
    (hout : ∀ l ∉ Set.range f, prep.mat l () = 0)
    (hwithin : Stab.Within Δ H ε₁ ψ) :
    let ι : MLKEMUnitaryGroup (d + 1 + d) 256 15 →* (mlkemKannanGenQuery A t).Γ :=
      mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix A t)
    ∃ (n_U : ℕ) (e : MLKEMUnitaryGroup (d + 1 + d) 256 15 ≃ F2.V n_U)
      (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup (d + 1 + d) 256 15),
      n_U ≤ 14 * ((d + 1 + d) * (d + 1 + d) * 128 + (d + 1 + d)) ∧
      prepCount 14 μ 1 ≤
        4 * (((d + 1 + d) * (d + 1 + d) * 128 + (d + 1 + d)) +
          Nat.clog 2 (16 * 14 * (1 + 14 * ((d + 1 + d) * (d + 1 + d) * 128 + (d + 1 + d))))) *
          (((d + 1 + d) * (d + 1 + d) * 128 + 1) ^ 12 *
            ((d + 1 + d) * (d + 1 + d) * 128 + (d + 1 + d) + 1)) ∧
      let U_K : Action (F2.V n_U) Λ := fun v => U_G (e_G (ι (e.symm v)))
      ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).circuit.Applies
        prepName (prepCount 14 μ 1) (prepCount 14 μ 1) ∧
      ∃ K, ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).HasLaw K ∧
        FindsGenerators e K (H.comap ι) (muBelow μ 14) (1 / 16 + prepCount 14 μ 1 * ε₁) :=
  mlkemUnitary_stabilizer_from_ambient_prep (d + 1 + d) (by omega) e_G
    (mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix A t))
    hplain_prep hplain_U hact hstate hout hwithin

/-- General `(d, m)` version of `mlkemKannan_unitary_embedding_and_recovery` for any `1 ≤ d`,
`1 ≤ m`, `4 ≤ d + 1 + m` (including subsampled `m = 1` row where `u = d + 2 ∈ {4, 5, 6}`). -/
theorem mlkemKannan_unitary_embedding_and_recovery_dm {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hu : 4 ≤ d + 1 + m)
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin m → NegacyclicMod 256 3329)
    {n_G : ℕ} (e_G : (mlkemKannanGenQuery A t).Γ ≃ F2.V n_G)
    {H : Subgroup (mlkemKannanGenQuery A t).Γ}
    {Λ Λ₀ : Type} [Enc Λ] [Fintype Λ₀] [DecidableEq Λ₀]
    {f : Λ₀ → Λ} {Δ : Sieve.Representation (mlkemKannanGenQuery A t).Γ Λ₀} {ψ : Λ₀ → ℂ}
    {U_G : Action (F2.V n_G) Λ} {prep : Staged Unit Λ} {ε₁ : ℝ}
    (hplain_prep : prep.count prepName = 0)
    (hplain_U : ∀ g, (U_G g).count prepName = 0)
    (hact : ∀ g, Restricts f f (Δ.act g) (U_G (e_G g)).mat)
    (hstate : ∀ a, prep.mat (f a) () = ψ a)
    (hout : ∀ l ∉ Set.range f, prep.mat l () = 0)
    (hwithin : Stab.Within Δ H ε₁ ψ) :
    let ι : MLKEMUnitaryGroup (d + 1 + m) 256 15 →* (mlkemKannanGenQuery A t).Γ :=
      mlkemUnitaryToGam (by omega) hm (mlkemAugMatrix A t)
    ∃ (n_U : ℕ) (e : MLKEMUnitaryGroup (d + 1 + m) 256 15 ≃ F2.V n_U)
      (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup (d + 1 + m) 256 15),
      n_U ≤ 14 * ((d + 1 + m) * (d + 1 + m) * 128 + (d + 1 + m)) ∧
      prepCount 14 μ 1 ≤
        4 * (((d + 1 + m) * (d + 1 + m) * 128 + (d + 1 + m)) +
          Nat.clog 2 (16 * 14 * (1 + 14 * ((d + 1 + m) * (d + 1 + m) * 128 + (d + 1 + m))))) *
          (((d + 1 + m) * (d + 1 + m) * 128 + 1) ^ 12 *
            ((d + 1 + m) * (d + 1 + m) * 128 + (d + 1 + m) + 1)) ∧
      let U_K : Action (F2.V n_U) Λ := fun v => U_G (e_G (ι (e.symm v)))
      ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).circuit.Applies
        prepName (prepCount 14 μ 1) (prepCount 14 μ 1) ∧
      ∃ K, ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).HasLaw K ∧
        FindsGenerators e K (H.comap ι) (muBelow μ 14) (1 / 16 + prepCount 14 μ 1 * ε₁) :=
  mlkemUnitary_stabilizer_from_ambient_prep (d + 1 + m) hu e_G
    (mlkemUnitaryToGam (by omega) hm (mlkemAugMatrix A t))
    hplain_prep hplain_U hact hstate hout hwithin

end QL.MLKEMn256
