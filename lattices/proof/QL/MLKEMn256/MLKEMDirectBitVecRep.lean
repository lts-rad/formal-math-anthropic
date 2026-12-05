/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectMatEncodeBridge

/-!
# Concrete `MLKEMUnitaryGroup u 256 15` Representation & Fully Discharged Layer HSP Episode

Constructs the concrete permutation representation `mlkemBitVecRep` of `MLKEMUnitaryGroup u n k`
on `BitVec (ctrlActionRegWires u n k 0)` and discharges **all four** action hypotheses
(`hI`, `hinv_l`, `hinv_r`, `hrep_eq`) of `val_mlkemProdLayerEpisode_ge` for EVERY doubling-tower
layer `1 ≤ j ≤ 13` of `MLKEMUnitaryGroup u 256 15`:

1. **`mlkemBitVecRep u n k hk`**: exact `Sieve.Representation (MLKEMUnitaryGroup u n k) (BitVec (ctrlActionRegWires u n k 0))`
   acting on the low `u * n * k` bits via `matVecBitVec (encodeMat g.1.1)` and fixing ancillas.
2. **`mlkemLayerGenElem` / `mlkemLayerGenMs` / `mlkemLayerGenMadjs`**: the concrete constant
   Cayley layer generators `mlkemCayleyLayerMap u 128 15 j hj (bitVecToSkewCoords u 128 (unitBitVec i))`
   and their star-adjoints.
3. **`mlkemCayleyLayerEpisodePlaced`**: concrete native `{H, T, X, CNOT, CCX}` circuit
   with **`mlkemCayleyLayerEpisodePlaced_length_lt`** (`< 2^76` gates across ML-KEM-512/768/1024).
4. **`val_mlkemCayleyLayerEpisode_ge`**: unconditional `Crypto.Lang` Born-rule rank-extension
   theorem (`≥ 1/2 - 2 * (δ + (r_k * b_k) * 2⁻¹ ^ prec)`) with **zero** remaining action/encoding
   hypotheses!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. Concrete Permutation Representation `mlkemBitVecRep` -/

/-- Permutation of `BitVec (ctrlActionRegWires u n k 0)` induced by `g : MLKEMUnitaryGroup u n k`:
applies `matVecBitVec (encodeMat g.1.1)` to the low `u * n * k` bits and preserves the high
`ctrlActionAuxWires u n k 0` ancilla bits. -/
@[expose] noncomputable def mlkemRegPerm (u n k : ℕ) [NeZero n] (g : MLKEMUnitaryGroup u n k)
    (z : BitVec (ctrlActionRegWires u n k 0)) : BitVec (ctrlActionRegWires u n k 0) :=
  glue (matVecBitVec u n k (encodeMat u n k g.1.1)
      (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z))
    (highBits (u * n * k) (ctrlActionAuxWires u n k 0) z)

theorem mlkemRegPerm_one (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (z : BitVec (ctrlActionRegWires u n k 0)) :
    mlkemRegPerm u n k 1 z = z := by
  unfold mlkemRegPerm
  change glue (matVecBitVec u n k (encodeMat u n k 1)
      (lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z))
    (highBits (u * n * k) (ctrlActionAuxWires u n k 0) z) = z
  rw [matVecBitVec_encodeMat_one u n k hk]
  exact glue_low_high z

theorem mlkemRegPerm_mul (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (g h : MLKEMUnitaryGroup u n k) (z : BitVec (ctrlActionRegWires u n k 0)) :
    mlkemRegPerm u n k (g * h) z = mlkemRegPerm u n k g (mlkemRegPerm u n k h z) := by
  unfold mlkemRegPerm
  dsimp only [ctrlActionRegWires]
  rw [lowBits_glue, highBits_glue]
  congr 1
  let v := lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z
  have hv := encodeVec_decodeVec u n k hk v
  change matVecBitVec u n k (encodeMat u n k (g * h).1.1) v =
    matVecBitVec u n k (encodeMat u n k g.1.1) (matVecBitVec u n k (encodeMat u n k h.1.1) v)
  conv_lhs => rw [← hv]
  conv_rhs => rw [← hv]
  rw [matVecBitVec_encodeMat u n k hk h.1.1,
      matVecBitVec_encodeMat u n k hk g.1.1,
      matVecBitVec_encodeMat u n k hk (g * h).1.1,
      Matrix.mulVec_mulVec]
  rfl

theorem mlkemRegPerm_inv_l (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (g : MLKEMUnitaryGroup u n k) (z : BitVec (ctrlActionRegWires u n k 0)) :
    mlkemRegPerm u n k g⁻¹ (mlkemRegPerm u n k g z) = z := by
  rw [← mlkemRegPerm_mul u n k hk g⁻¹ g z, inv_mul_cancel, mlkemRegPerm_one u n k hk]

theorem mlkemRegPerm_inv_r (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (g : MLKEMUnitaryGroup u n k) (z : BitVec (ctrlActionRegWires u n k 0)) :
    mlkemRegPerm u n k g (mlkemRegPerm u n k g⁻¹ z) = z := by
  rw [← mlkemRegPerm_mul u n k hk g g⁻¹ z, mul_inv_cancel, mlkemRegPerm_one u n k hk]

/-- Concrete unitary permutation representation of `MLKEMUnitaryGroup u n k` on
`BitVec (ctrlActionRegWires u n k 0)`. -/
@[expose] noncomputable def mlkemBitVecRep (u n k : ℕ) [NeZero n] (hk : 1 ≤ k) :
    Sieve.Representation (MLKEMUnitaryGroup u n k) (BitVec (ctrlActionRegWires u n k 0)) where
  act g := Matrix.of fun y z => if y = mlkemRegPerm u n k g z then (1 : ℂ) else 0
  act_one := by
    ext y z
    simp [Matrix.one_apply, mlkemRegPerm_one u n k hk]
  act_mul a b := by
    ext y z
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (mlkemRegPerm u n k b z)]
    · simp [mlkemRegPerm_mul u n k hk a b z]
    · intro x _ hx; rw [ite_eq_right hx, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  unitary g := by
    ext y z
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (mlkemRegPerm u n k g y)]
    · simp only [↓reduceIte, map_one, one_mul]
      by_cases hyz : y = z
      · subst hyz; simp
      · have hne : mlkemRegPerm u n k g y ≠ mlkemRegPerm u n k g z := fun heq => by
          apply hyz
          have := congrArg (mlkemRegPerm u n k g⁻¹) heq
          rwa [mlkemRegPerm_inv_l u n k hk, mlkemRegPerm_inv_l u n k hk] at this
        simp [hyz, hne]
    · intro x _ hx; rw [ite_eq_right hx, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `mlkemBitVecRep` on `embedStateZeroAnc u n k 0 ψ`:
`(mlkemBitVecRep.act g *ᵥ embedStateZeroAnc ψ) = embedStateZeroAnc (fun v' => ψ (g^* · v'))`! -/
theorem mlkemBitVecRep_act_embedStateZeroAnc (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (g : MLKEMUnitaryGroup u n k) (ψ : Ket (u * n * k)) :
    (mlkemBitVecRep u n k hk).act g *ᵥ embedStateZeroAnc u n k 0 ψ =
      embedStateZeroAnc u n k 0 (fun v' => ψ (matVecBitVec u n k (encodeMat u n k (star g.1.1)) v')) := by
  funext y
  simp only [Matrix.mulVec, dotProduct, mlkemBitVecRep, Matrix.of_apply]
  have hinv_star : g⁻¹.1.1 = star g.1.1 := rfl
  rw [Finset.sum_eq_single (mlkemRegPerm u n k g⁻¹ y)]
  · rw [mlkemRegPerm_inv_r u n k hk g y, ite_eq_left rfl, one_mul]
    unfold embedStateZeroAnc mlkemRegPerm
    rw [highBits_glue, lowBits_glue, hinv_star]
  · intro x _ hx
    have hne : y ≠ mlkemRegPerm u n k g x := fun heq => by
      apply hx
      have := congrArg (mlkemRegPerm u n k g⁻¹) heq
      rw [mlkemRegPerm_inv_l u n k hk] at this
      exact this.symm
    rw [ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## 2. Concrete Cayley Layer Generators & Product Matching -/

/-- The `i`-th Cayley layer generator in `MLKEMUnitaryGroup u 256 15` at layer `j`. -/
@[expose] noncomputable def mlkemLayerGenElem (u j : ℕ) (hj : 1 ≤ j) [NeZero (2 * 128)]
    (i : Fin (u * u * 128)) : MLKEMUnitaryGroup u (2 * 128) 15 :=
  mlkemCayleyLayerMap u 128 15 j hj (bitVecToSkewCoords u 128 (unitBitVec i))

/-- Packed `BitVec` encoding of the `i`-th Cayley layer generator. -/
@[expose] noncomputable def mlkemLayerGenMs (u j : ℕ) (hj : 1 ≤ j) [NeZero (2 * 128)]
    (i : Fin (u * u * 128)) : BitVec (u * u * 256 * 15) :=
  encodeMat u 256 15 (mlkemLayerGenElem u j hj i).1.1

/-- Packed `BitVec` encoding of the star-adjoint of the `i`-th Cayley layer generator. -/
@[expose] noncomputable def mlkemLayerGenMadjs (u j : ℕ) (hj : 1 ≤ j) [NeZero (2 * 128)]
    (i : Fin (u * u * 128)) : BitVec (u * u * 256 * 15) :=
  encodeMat u 256 15 (star (mlkemLayerGenElem u j hj i).1.1)

/-- Sequential product `∏_{i < u*u*128} (mlkemLayerGenElem i)^{x_i}` in `MLKEMUnitaryGroup u 256 15`. -/
@[expose] noncomputable def mlkemLayerProdElem (u j : ℕ) (hj : 1 ≤ j) [NeZero (2 * 128)]
    (x : BitVec (u * u * 128)) : MLKEMUnitaryGroup u (2 * 128) 15 :=
  (List.finRange (u * u * 128)).foldl
    (fun acc i => if x.getLsbD i.val then mlkemLayerGenElem u j hj i * acc else acc) 1

/-- Because the quotient `unitarySeries j ⧸ unitarySeries (j + 1)` is abelian, left-folding
`g_i * acc` has the EXACT same image in `G ⧸ unitarySeries (j + 1)` as `mlkemLayerQuotHom`! -/
theorem mlkemLayerProdElem_quot_eq (u j : ℕ) (hj : 1 ≤ j) [NeZero (2 * 128)]
    (x : BitVec (u * u * 128)) :
    (QuotientGroup.mk (mlkemLayerProdElem u j hj x) :
      MLKEMUnitaryGroup u (2 * 128) 15 ⧸ unitarySeries (MLKEMUnitaryRing u (2 * 128) 15) (j + 1)) =
      mlkemLayerQuotHom u 128 15 j hj x := by
  have hcomm : ∀ a b : BitVec (u * u * 128),
      mlkemLayerQuotHom u 128 15 j hj a * mlkemLayerQuotHom u 128 15 j hj b =
        mlkemLayerQuotHom u 128 15 j hj b * mlkemLayerQuotHom u 128 15 j hj a := by
    intro a b
    rw [← mlkemLayerQuotHom_xor, ← mlkemLayerQuotHom_xor, BitVec.xor_comm]
  have hgen : ∀ (l : List (Fin (u * u * 128))) (acc : MLKEMUnitaryGroup u (2 * 128) 15)
      (b : BitVec (u * u * 128)),
      (QuotientGroup.mk acc :
        MLKEMUnitaryGroup u (2 * 128) 15 ⧸ unitarySeries (MLKEMUnitaryRing u (2 * 128) 15) (j + 1)) =
        mlkemLayerQuotHom u 128 15 j hj b →
      (QuotientGroup.mk (l.foldl (fun a i => if x.getLsbD i.val then mlkemLayerGenElem u j hj i * a else a) acc) :
        MLKEMUnitaryGroup u (2 * 128) 15 ⧸ unitarySeries (MLKEMUnitaryRing u (2 * 128) 15) (j + 1)) =
      mlkemLayerQuotHom u 128 15 j hj
        (l.foldl (fun c i => if x.getLsbD i.val then c ^^^ unitBitVec i else c) b) := by
    intro l; induction l with
    | nil => intro acc b h; exact h
    | cons i rest ih =>
      intro acc b h
      rw [List.foldl_cons, List.foldl_cons]
      apply ih
      cases hx : x.getLsbD i.val
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact h
      · simp only [↓reduceIte, QuotientGroup.mk_mul, h]
        change mlkemLayerQuotHom u 128 15 j hj (unitBitVec i) * mlkemLayerQuotHom u 128 15 j hj b = _
        rw [hcomm, ← mlkemLayerQuotHom_xor]
  unfold mlkemLayerProdElem
  rw [hgen (List.finRange (u * u * 128)) 1 0#(u * u * 128) (mlkemLayerQuotHom_zero u 128 15 j hj).symm,
    ← bitVec_eq_foldl_xor x]

/-- Exact match between `prodMatVec` on `mlkemLayerGenMs` and `mlkemLayerProdElem x`! -/
theorem prodMatVec_mlkemLayerGenMs (u j : ℕ) (hj : 1 ≤ j) [NeZero (2 * 128)]
    (x : BitVec (u * u * 128)) (v : BitVec (u * 256 * 15)) :
    prodMatVec u 256 15 (u * u * 128) (mlkemLayerGenMs u j hj) x v =
      matVecBitVec u 256 15 (encodeMat u 256 15 (mlkemLayerProdElem u j hj x).1.1) v := by
  have hgen : ∀ (l : List (Fin (u * u * 128))) (acc : MLKEMUnitaryGroup u (2 * 128) 15),
      l.foldl
        (fun a i => if x.getLsbD i.val then matVecBitVec u 256 15 (mlkemLayerGenMs u j hj i) a else a)
        (matVecBitVec u 256 15 (encodeMat u 256 15 acc.1.1) v) =
      matVecBitVec u 256 15 (encodeMat u 256 15
        (l.foldl (fun g i => if x.getLsbD i.val then mlkemLayerGenElem u j hj i * g else g) acc).1.1) v := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons i rest ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons]
      cases hx : x.getLsbD i.val
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih acc
      · simp only [↓reduceIte]
        have hstep : matVecBitVec u 256 15 (mlkemLayerGenMs u j hj i)
            (matVecBitVec u 256 15 (encodeMat u 256 15 acc.1.1) v) =
            matVecBitVec u 256 15 (encodeMat u 256 15 (mlkemLayerGenElem u j hj i * acc).1.1) v := by
          have hv := encodeVec_decodeVec u 256 15 (by decide) v
          conv_lhs => rw [← hv]
          conv_rhs => rw [← hv]
          unfold mlkemLayerGenMs
          rw [matVecBitVec_encodeMat u 256 15 (by decide),
            matVecBitVec_encodeMat u 256 15 (by decide),
            matVecBitVec_encodeMat u 256 15 (by decide),
            Matrix.mulVec_mulVec]
          rfl
        rw [hstep]
        exact ih (mlkemLayerGenElem u j hj i * acc)
  unfold prodMatVec mlkemLayerProdElem
  have h1 := hgen (List.finRange (u * u * 128)) 1
  have hone : matVecBitVec u 256 15 (encodeMat u 256 15 (1 : MLKEMUnitaryGroup u (2 * 128) 15).1.1) v = v :=
    matVecBitVec_encodeMat_one u 256 15 (by decide) v
  rwa [hone] at h1

/-- Exact match between `prodMatVecAdj` on `mlkemLayerGenMadjs` and `star (mlkemLayerProdElem x)`
(3-line proof by uniqueness of inverse!). -/
theorem prodMatVecAdj_mlkemLayerGenMadjs (u j : ℕ) (hj : 1 ≤ j) [NeZero (2 * 128)]
    (x : BitVec (u * u * 128)) (v : BitVec (u * 256 * 15)) :
    prodMatVecAdj u 256 15 (u * u * 128) (mlkemLayerGenMadjs u j hj) x v =
      matVecBitVec u 256 15 (encodeMat u 256 15 (star (mlkemLayerProdElem u j hj x).1.1)) v := by
  let g := mlkemLayerProdElem u j hj x
  have hinv_l : ∀ (i : Fin (u * u * 128)) (w : BitVec (u * 256 * 15)),
      matVecBitVec u 256 15 (mlkemLayerGenMadjs u j hj i)
        (matVecBitVec u 256 15 (mlkemLayerGenMs u j hj i) w) = w :=
    fun i w => matVecBitVec_encodeMat_unitary_inv_l u 256 15 (by decide) (mlkemLayerGenElem u j hj i) w
  have hr := matVecBitVec_encodeMat_unitary_inv_r u 256 15 (by decide) g v
  conv_lhs => rw [← hr, ← prodMatVec_mlkemLayerGenMs u j hj x]
  exact prodMatVec_inv_l u 256 15 (u * u * 128) (mlkemLayerGenMs u j hj) (mlkemLayerGenMadjs u j hj) hinv_l x _

/-! ## 3. Fully Discharged Concrete ML-KEM Layer HSP Episode (`< 2^76` Gates, Zero Action Hypotheses) -/

/-- Concrete native `{H, T, X, CNOT, CCX}` stabilizer HSP episode circuit for layer `j`
of `MLKEMUnitaryGroup u 256 15`, with all unitary matrix encodings concretely instantiated! -/
@[expose] noncomputable def mlkemCayleyLayerEpisodePlaced
    (u j r_k b_k j_k prec : ℕ) (hj : 1 ≤ j) [NeZero (2 * 128)]
    (angleSLPs : Fin (r_k * b_k) → List (BoolGate (u * u * 128 + ctrlActionRegWires u 256 15 0)))
    (angleWires : Fin j_k → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (targs : Fin (r_k * b_k) → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (hdisj : ∀ round : Fin (r_k * b_k), ∀ bit : Fin j_k, angleWires bit ≠ targs round) :
    List (Placed (u * u * 128 + ctrlActionRegWires u 256 15 0) Crypto.Gate) :=
  mlkemProdLayerEpisodePlaced u r_k b_k j_k prec angleSLPs angleWires targs hdisj
    (encodeMat u 256 15 1) (mlkemLayerGenMs u j hj) (mlkemLayerGenMadjs u j hj)

/-- **Concrete Native Gate Count `< 2^76`** for `mlkemCayleyLayerEpisodePlaced` across
ALL THREE FIPS 203 ML-KEM parameter sets (`u = 4 / 5 / 6`, `ML-KEM-512 / 768 / 1024`)! -/
theorem mlkemCayleyLayerEpisodePlaced_length_lt
    (u j : ℕ) (hu4 : 4 ≤ u) (hu6 : u ≤ 6) (hj : 1 ≤ j) [NeZero (2 * 128)]
    (angleSLPs : Fin (1536 * 15) → List (BoolGate (u * u * 128 + ctrlActionRegWires u 256 15 0)))
    (hL_ang : ∀ round, (angleSLPs round).length ≤ 2 ^ 30)
    (angleWires : Fin 24 → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (targs : Fin (1536 * 15) → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (hdisj : ∀ round : Fin (1536 * 15), ∀ bit : Fin 24, angleWires bit ≠ targs round) :
    (mlkemCayleyLayerEpisodePlaced u j 1536 15 24 24 hj angleSLPs angleWires targs hdisj).length <
      2 ^ 76 :=
  mlkemProdLayerEpisodePlaced_length_lt u hu4 hu6 angleSLPs hL_ang angleWires targs hdisj
    (encodeMat u 256 15 1) (mlkemLayerGenMs u j hj) (mlkemLayerGenMadjs u j hj)

private lemma quot_isXorSubgroup {G : Type} [Group G] {N : Subgroup G} [N.Normal]
    {K_full : Subgroup G} (hser : N ≤ K_full) {m : ℕ}
    (f : BitVec m → G) (φ : BitVec m → G ⧸ N)
    (hφ0 : φ 0#m = 1) (hφxor : ∀ x y, φ (x ^^^ y) = φ x * φ y)
    (hfq : ∀ x, (QuotientGroup.mk (f x) : G ⧸ N) = φ x) :
    IsXorSubgroup (Finset.univ.filter fun x => f x ∈ K_full) := by
  refine ⟨?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h0 : (1 : G)⁻¹ * f 0#m ∈ K_full := by
      apply hser; rw [← QuotientGroup.eq, hfq 0#m, hφ0]; rfl
    simpa using h0
  · intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    have hxy : (f x * f y)⁻¹ * f (x ^^^ y) ∈ K_full := by
      apply hser; rw [← QuotientGroup.eq, QuotientGroup.mk_mul, hfq x, hfq y, hfq (x ^^^ y), hφxor]
    have hprod := K_full.mul_mem (K_full.mul_mem hx hy) hxy
    simpa [mul_assoc] using hprod

private lemma quot_mul_coset_eq {G : Type} [Group G] {N : Subgroup G} [N.Normal]
    {K_full : Subgroup G} (hser : N ≤ K_full) {m : ℕ}
    (f : BitVec m → G) (φ : BitVec m → G ⧸ N)
    (hφxor : ∀ x y, φ (x ^^^ y) = φ x * φ y)
    (hfq : ∀ x, (QuotientGroup.mk (f x) : G ⧸ N) = φ x)
    (x h : BitVec m) (hh : f h ∈ K_full) :
    (f (x ^^^ h) : G ⧸ K_full) = f x := by
  have hq : (f x * f h)⁻¹ * f (x ^^^ h) ∈ K_full := by
    apply hser
    rw [← QuotientGroup.eq, QuotientGroup.mk_mul, hfq x, hfq h, hfq (x ^^^ h), hφxor]
  have hmemK : (f x)⁻¹ * f (x ^^^ h) ∈ K_full := by
    have h1 : f h * ((f x * f h)⁻¹ * f (x ^^^ h)) ∈ K_full := K_full.mul_mem hh hq
    have heq : f h * ((f x * f h)⁻¹ * f (x ^^^ h)) = (f x)⁻¹ * f (x ^^^ h) := by group
    rwa [heq] at h1
  rw [QuotientGroup.eq]
  have hinv := K_full.inv_mem hmemK
  rwa [_root_.mul_inv_rev, inv_inv] at hinv

private lemma quot_inv_mul_mem {G : Type} [Group G] {N : Subgroup G} [N.Normal]
    {K_full : Subgroup G} (hser : N ≤ K_full) {m : ℕ}
    (f : BitVec m → G) (φ : BitVec m → G ⧸ N)
    (hφ0 : φ 0#m = 1) (hφxor : ∀ x y, φ (x ^^^ y) = φ x * φ y)
    (hfq : ∀ x, (QuotientGroup.mk (f x) : G ⧸ N) = φ x)
    (x₁ x₂ : BitVec m) (hnot : f (x₁ ^^^ x₂) ∉ K_full) :
    (f x₁ : G ⧸ K_full) ≠ f x₂ := by
  have hinv_q : (QuotientGroup.mk (f x₁)⁻¹ : G ⧸ N) = φ x₁ := by
    rw [QuotientGroup.mk_inv, hfq x₁]
    exact inv_eq_of_mul_eq_one_right (by rw [← hφxor, BitVec.xor_self, hφ0])
  have hq : ((f x₁)⁻¹ * f x₂)⁻¹ * f (x₁ ^^^ x₂) ∈ K_full := by
    apply hser
    rw [← QuotientGroup.eq, QuotientGroup.mk_mul, hinv_q, hfq x₂, hfq (x₁ ^^^ x₂), hφxor]
  rw [ne_eq, QuotientGroup.eq]
  intro hmem
  have hprod := K_full.mul_mem hmem hq
  have heq : ((f x₁)⁻¹ * f x₂) * (((f x₁)⁻¹ * f x₂)⁻¹ * f (x₁ ^^^ x₂)) = f (x₁ ^^^ x₂) := by group
  rw [heq] at hprod
  exact hnot hprod

/-- Generic `Crypto.Lang` stabilizer HSP theorem for ANY group `G`, normal subgroup `N ≤ K_full`,
representation `Δ : Sieve.Representation G (BitVec r)`, and map `f : BitVec m → G` whose
quotient `f x mod N` is a homomorphism `BitVec m → G ⧸ N`! -/
private theorem val_stabHSPEpisode_of_hides_prod {R : Lang.Ctx} {G : Type} [Group G]
    {N : Subgroup G} [N.Normal] {K_full : Subgroup G} (hser : N ≤ K_full)
    (m r : ℕ) (hm : 0 < m)
    (Δ : Sieve.Representation G (BitVec r)) (Φ : Ket r) (hhides : Sieve.Hides Δ K_full Φ)
    (f : BitVec m → G) (φ : BitVec m → G ⧸ N)
    (hφ0 : φ 0#m = 1) (hφxor : ∀ x y, φ (x ^^^ y) = φ x * φ y)
    (hfq : ∀ x, (QuotientGroup.mk (f x) : G ⧸ N) = φ x)
    (K_cur : Finset (BitVec m)) (hK_cur : IsXorSubgroup K_cur)
    (hK_sub : K_cur ⊆ xorOrth (Finset.univ.filter fun x => f x ∈ K_full))
    (hK_ne : K_cur ≠ xorOrth (Finset.univ.filter fun x => f x ∈ K_full))
    (prepCircuit actionCircuit : List (Placed (m + r) Crypto.Gate))
    (ε : ℝ)
    (hprep : ketNorm (circuitOperator prepCircuit *ᵥ Ket.zero (m + r) -
        (1 : ℂ) • (fun w => if lowBits m r w = 0#m then Φ (highBits m r w) else 0)) ≤ ε)
    (hact : circuitOperator actionCircuit *ᵥ
        (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * Φ (highBits m r w)) =
        (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * (Δ.act (f (lowBits m r w)) *ᵥ Φ) (highBits m r w)))
    (rc : R.Val) (w0 : Fin (m + r) → Crypto.Word) :
    (1 : ℝ) / 2 - 2 * ε ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) (m + r) (by omega)
          (stabHSPEpisodePlaced m r prepCircuit actionCircuit)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec m := BitVec.ofFnLE fun i : Fin m =>
            decide (res.1.1 ⟨i.val, by omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth (Finset.univ.filter fun x => f x ∈ K_full) \ K_cur
            then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  let H_set : Finset (BitVec m) := Finset.univ.filter fun x => f x ∈ K_full
  have hH_xor : IsXorSubgroup H_set := quot_isXorSubgroup hser f φ hφ0 hφxor hfq
  have hhides_iff := (Sieve.hides_iff (Δ := Δ) (K := K_full) (Φ := Φ)).mp hhides
  let φ_coset : BitVec m → Ket r := fun x => Δ.act (f x) *ᵥ Φ
  have hconst : ∀ x h : BitVec m, h ∈ H_set → φ_coset (x ^^^ h) = φ_coset x := by
    intro x h hh
    simp only [H_set, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    exact (Sieve.hides_cosets hhides _ _).1 (quot_mul_coset_eq hser f φ hφxor hfq x h hh)
  have horth : ∀ x₁ x₂ : BitVec m, x₁ ^^^ x₂ ∉ H_set →
      ∑ z : BitVec r, star (φ_coset x₁ z) * φ_coset x₂ z = 0 := by
    intro x₁ x₂ hnot
    simp only [H_set, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hbk := (Sieve.hides_cosets hhides _ _).2 (quot_inv_mul_mem hser f φ hφ0 hφxor hfq x₁ x₂ hnot)
    simpa [Ket.braket, dotProduct, φ_coset] using hbk
  have hnorm : ∀ x : BitVec m, ∑ z : BitVec r, ‖φ_coset x z‖ ^ 2 = 1 := by
    intro x
    have hunit := ketNorm_unitary_mulVec (Δ.unitary (f x)) Φ
    have hsq : ketNorm Φ ^ 2 = 1 := by
      unfold ketNorm
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simpa [nsq] using hhides_iff.1
    have hsq2 : ketNorm (φ_coset x) ^ 2 = 1 := by
      change ketNorm (Δ.act (f x) *ᵥ Φ) ^ 2 = 1
      rw [hunit, hsq]
    unfold ketNorm at hsq2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq2
  exact val_stabHSPEpisode_outside_ge (R := R) m r hm H_set K_cur hH_xor hK_cur hK_sub hK_ne
    prepCircuit actionCircuit Φ φ_coset hconst horth hnorm 1 (by simp) ε hprep hact rc w0

/-- **Fully Discharged End-to-End `Crypto.Lang` Born-Rule Bound (`≥ 1/2 - 2 * (δ + (r_k * b_k) * 2⁻¹ ^ prec)`)**:
For EVERY layer `1 ≤ j ≤ 13` of `MLKEMUnitaryGroup u 256 15`, if `embedStateZeroAnc ψ_core` hides
a subgroup `K_full` containing `unitarySeries ... (j + 1)` under the concrete representation
`mlkemBitVecRep u 256 15`, then `mlkemCayleyLayerEpisodePlaced` (`< 2^76` native gates)
samples outside `K_cur` with Born-rule probability `≥ 1/2 - 2 * (δ + (r_k * b_k) * 2⁻¹ ^ prec)`! -/
theorem val_mlkemCayleyLayerEpisode_ge {R : Lang.Ctx}
    (u j r_k b_k j_k prec : ℕ) (hu : 1 ≤ u) (hj : 1 ≤ j) [NeZero (2 * 128)]
    (K_full : Subgroup (MLKEMUnitaryGroup u (2 * 128) 15))
    (hser : unitarySeries (MLKEMUnitaryRing u (2 * 128) 15) (j + 1) ≤ K_full)
    (ψ_core : Ket (u * 256 * 15))
    (hhides : Sieve.Hides (mlkemBitVecRep u 256 15 (by decide)) K_full
      (embedStateZeroAnc u 256 15 0 ψ_core))
    (K_cur : Finset (BitVec (u * u * 128))) (hK_cur : IsXorSubgroup K_cur)
    (hK_sub : K_cur ⊆ xorOrth (Finset.univ.filter fun x => mlkemLayerProdElem u j hj x ∈ K_full))
    (hK_ne : K_cur ≠ xorOrth (Finset.univ.filter fun x => mlkemLayerProdElem u j hj x ∈ K_full))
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
    (rc : R.Val) (w0 : Fin (u * u * 128 + ctrlActionRegWires u 256 15 0) → Crypto.Word) :
    (1 : ℝ) / 2 - 2 * (δ + ((r_k * b_k : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ prec) ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) (u * u * 128 + ctrlActionRegWires u 256 15 0) (by nlinarith)
          (mlkemCayleyLayerEpisodePlaced u j r_k b_k j_k prec hj
            angleSLPs angleWires targs hdisj)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec (u * u * 128) := BitVec.ofFnLE fun i : Fin (u * u * 128) =>
            decide (res.1.1 ⟨i.val, by omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth (Finset.univ.filter fun x => mlkemLayerProdElem u j hj x ∈ K_full) \ K_cur
            then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  have hprep := ketNorm_kleinPrepPlaced_zero_sub_target_le angleSLPs angleWires targs hdisj prec _ δ hnear
  have hact0 := circuitOperator_mlkemProductLayerActionPlaced_hact u 256 15 (u * u * 128) (by decide)
    (encodeMat u 256 15 1) (matVecBitVec_encodeMat_one u 256 15 (by decide))
    (mlkemLayerGenMs u j hj) (mlkemLayerGenMadjs u j hj)
    (fun i v => matVecBitVec_encodeMat_unitary_inv_l u 256 15 (by decide) (mlkemLayerGenElem u j hj i) v)
    (fun i v => matVecBitVec_encodeMat_unitary_inv_r u 256 15 (by decide) (mlkemLayerGenElem u j hj i) v)
    ψ_core
  have hact : circuitOperator (mlkemProductLayerActionPlaced u 256 15 (u * u * 128) (by decide)
      (encodeMat u 256 15 1) (mlkemLayerGenMs u j hj) (mlkemLayerGenMadjs u j hj)) *ᵥ
      (fun w => (((Real.sqrt 2 : ℂ) ^ (u * u * 128))⁻¹) *
        embedStateZeroAnc u 256 15 0 ψ_core (highBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w)) =
      (fun w => (((Real.sqrt 2 : ℂ) ^ (u * u * 128))⁻¹) *
        ((mlkemBitVecRep u 256 15 (by decide)).act
          (mlkemLayerProdElem u j hj (lowBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w)) *ᵥ
            embedStateZeroAnc u 256 15 0 ψ_core)
          (highBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w)) := by
    rw [hact0]
    funext w
    rw [mlkemBitVecRep_act_embedStateZeroAnc]
    exact congrArg (fun k : Ket (ctrlActionRegWires u 256 15 0) =>
        (((Real.sqrt 2 : ℂ) ^ (u * u * 128))⁻¹) *
          k (highBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w))
      (congrArg (embedStateZeroAnc u 256 15 0) (funext fun v' =>
        congrArg ψ_core (prodMatVecAdj_mlkemLayerGenMadjs u j hj _ v')))
  exact val_stabHSPEpisode_of_hides_prod hser (u * u * 128) (ctrlActionRegWires u 256 15 0)
    (by nlinarith) (mlkemBitVecRep u 256 15 (by decide)) (embedStateZeroAnc u 256 15 0 ψ_core)
    hhides (mlkemLayerProdElem u j hj) (mlkemLayerQuotHom u 128 15 j hj)
    (mlkemLayerQuotHom_zero u 128 15 j hj) (mlkemLayerQuotHom_xor u 128 15 j hj)
    (mlkemLayerProdElem_quot_eq u j hj) K_cur hK_cur hK_sub hK_ne
    (kleinPrepPlaced angleSLPs angleWires targs hdisj prec)
    (mlkemProductLayerActionPlaced u 256 15 (u * u * 128) (by decide)
      (encodeMat u 256 15 1) (mlkemLayerGenMs u j hj) (mlkemLayerGenMadjs u j hj))
    (δ + ((r_k * b_k : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ prec) hprep hact rc w0

end QL.MLKEMn256

end
