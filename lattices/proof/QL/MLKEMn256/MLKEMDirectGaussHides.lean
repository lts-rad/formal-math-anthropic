/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectApproxHides
public import QL.MLKEMn256.MLKEMDirectBitVecRep
public import QL.MLKEMn256.MLKEMDirectInPlaceUnitary

/-!
# Unentangled Lattice Gaussian State Preparation & `ApproxHides` on `BitVec`

Establishes the two core ingredients connecting coordinate-level state preparation
(`kleinPrepPlaced`) and our verified in-place unitary action (`inPlaceUnitaryActionSLP`)
to `ApproxHides` on `mlkemBitVecRep u n k hk`:

1. **General Non-Negative Permutation-State `ApproxHides` (`approxHides_of_permRep_nonneg`)**:
   For any permutation representation `ρ` and any real non-negative unit state `ψ z = (f z : ℂ)`,
   exact algebra gives
   `‖∑ z, star (ψ z) * (ρ.act g *ᵥ ψ) z‖ = 1 - (1 / 2) * ∑ z, (f z - f (π g⁻¹ z)) ^ 2`.
   Hence any uniform L2 separation `2 * δ ≤ ∑ z, (f z - f (π g⁻¹ z)) ^ 2` for `g ∉ H`
   (in particular, disjoint-support mass `≥ 2 * δ`) yields `ApproxHides ρ H (1 - δ) ψ`,
   and `approxHides_pow` amplifies `ν` tensor copies to `(1 - δ) ^ ν`.

2. **Concrete Finite-Ball Radial Lattice State (`gaussBallKet`)**:
   Defined on `BitVec (ctrlActionRegWires u n k 0)` supported on `highBits = 0`, summing
   any radial weight `w : (Fin u → Negacyclic ℤ n) → ℝ≥0` over a finite `H`-invariant set
   `S` (such as a Euclidean ball `{v ∈ L | ‖v‖² ≤ R_cut}`) grouped by `v mod 2^k`.
   Proves exact `H`-invariance (`mlkemBitVecRep_act_gaussBallKet_eq`) for every `g` lifting
   to a weight-preserving bijection of `S` (zero truncation error on Euclidean balls),
   and `approxHides_gaussBallKet`.

3. **Unitary Pushforward / Unentangled Basis Map (`ketNorm_unitary_mulVec_sub`)**:
   Applying `inPlaceUnitaryActionSLP` with `(B mod 2^k, B⁻¹ mod 2^k)` (invertible for the
   Kannan `q`-ary basis since `gcd(3329, 2^15) = 1`) maps any coordinate superposition
   `∑ x, c x |x⟩ |0⟩` to the exact unentangled lattice state `∑ x, c x |B · x mod 2^k⟩ |0⟩`
   while preserving L2 approximation error (`hnear`) identically.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. Permutation-Representation Identity & `ApproxHides` for Real Non-Negative States -/

/-- Exact L2-difference overlap identity for any real-valued unit state `f : X → ℝ`
and any bijection `π : X → X`:
`∑ z, f z * f (π z) = 1 - (1 / 2) * ∑ z, (f z - f (π z)) ^ 2`. -/
theorem sum_mul_perm_eq_one_sub_half_sq {X : Type} [Fintype X]
    (f : X → ℝ) (hnorm : ∑ z : X, f z ^ 2 = 1) (perm : Equiv.Perm X) :
    ∑ z : X, f z * f (perm z) = 1 - (1 / 2 : ℝ) * ∑ z : X, (f z - f (perm z)) ^ 2 := by
  have hperm : ∑ z : X, f (perm z) ^ 2 = 1 := by
    rw [Equiv.sum_comp perm (fun x => f x ^ 2), hnorm]
  have hexp : ∑ z : X, (f z - f (perm z)) ^ 2 =
      (∑ z : X, f z ^ 2) + (∑ z : X, f (perm z) ^ 2) - 2 * ∑ z : X, f z * f (perm z) := by
    have hpt : ∀ z : X, (f z - f (perm z)) ^ 2 = f z ^ 2 + f (perm z) ^ 2 - 2 * (f z * f (perm z)) := by
      intro z; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hnorm, hperm] at hexp
  linarith

/-- Disjoint-support mass lower-bounds the L2 squared difference:
if `∀ z ∈ S, f (perm z) = 0`, then `∑ z ∈ S, f z ^ 2 ≤ ∑ z, (f z - f (perm z)) ^ 2`. -/
theorem sum_sq_sub_perm_ge_of_disjoint {X : Type} [Fintype X] [DecidableEq X]
    (f : X → ℝ) (perm : Equiv.Perm X) (S : Finset X)
    (hzero : ∀ z ∈ S, f (perm z) = 0) :
    ∑ z ∈ S, f z ^ 2 ≤ ∑ z : X, (f z - f (perm z)) ^ 2 := by
  calc ∑ z ∈ S, f z ^ 2
      = ∑ z ∈ S, (f z - f (perm z)) ^ 2 := by
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [hzero z hz, sub_zero]
    _ ≤ ∑ z : X, (f z - f (perm z)) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun z => sq_nonneg _

/-- General `ApproxHides` theorem for any permutation representation `ρ`
(`(ρ.act g *ᵥ ψ) z = ψ (perm g⁻¹ z)`) and any real non-negative unit state `ψ z = (f z : ℂ)`. -/
theorem approxHides_of_permRep_nonneg {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (ρ : Sieve.Representation G X) (perm : G → Equiv.Perm X)
    (hact : ∀ (g : G) (ψ : X → ℂ) (z : X), (ρ.act g *ᵥ ψ) z = ψ (perm g⁻¹ z))
    (H : Subgroup G) (f : X → ℝ) (δ : ℝ)
    (hnonneg : ∀ z, 0 ≤ f z)
    (hnorm : ∑ z : X, f z ^ 2 = 1)
    (hinv : ∀ h ∈ H, ∀ z, f (perm h⁻¹ z) = f z)
    (hsep : ∀ g : G, g ∉ H → 2 * δ ≤ ∑ z : X, (f z - f (perm g⁻¹ z)) ^ 2) :
    ApproxHides ρ H (1 - δ) (fun z => (f z : ℂ)) where
  norm_eq := by
    have hpt : ∀ z : X, ‖(f z : ℂ)‖ ^ 2 = f z ^ 2 := fun z => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hnonneg z)]
    simp_rw [hpt]
    exact hnorm
  inv h hh := by
    ext z
    rw [hact h (fun w => (f w : ℂ)) z, hinv h hh z]
  overlap g hg := by
    have hsum : ∑ z : X, star (f z : ℂ) * (ρ.act g *ᵥ (fun w => (f w : ℂ))) z =
        ((∑ z : X, f z * f (perm g⁻¹ z) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hact g (fun w => (f w : ℂ)) z, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [hsum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun z _ => mul_nonneg (hnonneg z) (hnonneg _))]
    rw [sum_mul_perm_eq_one_sub_half_sq f hnorm (perm g⁻¹)]
    have hge := hsep g hg
    linarith

/-- Corollary: if for every `g ∉ H`, a subset `S_g` of mass `≥ 2 * δ` is mapped off the support
of `f` (`∀ z ∈ S_g, f (perm g⁻¹ z) = 0`), then `ApproxHides ρ H (1 - δ) (fun z => (f z : ℂ))`. -/
theorem approxHides_of_permRep_disjoint {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (ρ : Sieve.Representation G X) (perm : G → Equiv.Perm X)
    (hact : ∀ (g : G) (ψ : X → ℂ) (z : X), (ρ.act g *ᵥ ψ) z = ψ (perm g⁻¹ z))
    (H : Subgroup G) (f : X → ℝ) (δ : ℝ)
    (hnonneg : ∀ z, 0 ≤ f z)
    (hnorm : ∑ z : X, f z ^ 2 = 1)
    (hinv : ∀ h ∈ H, ∀ z, f (perm h⁻¹ z) = f z)
    (hdisj : ∀ g : G, g ∉ H → ∃ S : Finset X,
      (∀ z ∈ S, f (perm g⁻¹ z) = 0) ∧ 2 * δ ≤ ∑ z ∈ S, f z ^ 2) :
    ApproxHides ρ H (1 - δ) (fun z => (f z : ℂ)) :=
  approxHides_of_permRep_nonneg ρ perm hact H f δ hnonneg hnorm hinv fun g hg => by
    obtain ⟨S, hzero, hmass⟩ := hdisj g hg
    exact hmass.trans (sum_sq_sub_perm_ge_of_disjoint f (perm g⁻¹) S hzero)

/-! ## 2. `mlkemBitVecRep` Action Formula as an `Equiv.Perm` -/

/-- `mlkemRegPerm u n k g` packaged as an `Equiv.Perm (BitVec (ctrlActionRegWires u n k 0))`. -/
@[expose] noncomputable def mlkemRegEquiv (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (g : MLKEMUnitaryGroup u n k) : Equiv.Perm (BitVec (ctrlActionRegWires u n k 0)) where
  toFun := mlkemRegPerm u n k g
  invFun := mlkemRegPerm u n k g⁻¹
  left_inv := mlkemRegPerm_inv_l u n k hk g
  right_inv := mlkemRegPerm_inv_r u n k hk g

theorem mlkemBitVecRep_act_mulVec (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (g : MLKEMUnitaryGroup u n k) (ψ : BitVec (ctrlActionRegWires u n k 0) → ℂ)
    (z : BitVec (ctrlActionRegWires u n k 0)) :
    ((mlkemBitVecRep u n k hk).act g *ᵥ ψ) z = ψ (mlkemRegEquiv u n k hk g⁻¹ z) := by
  simp only [mlkemBitVecRep, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (mlkemRegPerm u n k g⁻¹ z)]
  · have h : z = mlkemRegPerm u n k g (mlkemRegPerm u n k g⁻¹ z) :=
      (mlkemRegPerm_inv_r u n k hk g z).symm
    rw [ite_eq_left h, one_mul]; rfl
  · intro y _ hy
    have hne : z ≠ mlkemRegPerm u n k g y := by
      intro heq
      apply hy
      have := congrArg (mlkemRegPerm u n k g⁻¹) heq.symm
      rwa [mlkemRegPerm_inv_l u n k hk g y] at this
    rw [ite_eq_right hne, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-! ## 3. Concrete Finite-Ball Radial Lattice State `gaussBallKet` on `BitVec` -/

/-- Reduce an integer negacyclic vector `v : Fin u → Negacyclic ℤ n` modulo `2 ^ k`. -/
@[expose] noncomputable def modVec2pK (u n k : ℕ) [NeZero n]
    (v : Fin u → Negacyclic ℤ n) : Fin u → NegacyclicMod n (2 ^ k) :=
  fun i => Negacyclic.map (Int.castRingHom (ZMod (2 ^ k))) (v i)

/-- Unnormalized periodized amplitude on `BitVec (ctrlActionRegWires u n k 0)` obtained by
summing a non-negative weight `w : (Fin u → Negacyclic ℤ n) → ℝ` over a finite set `S`
(e.g., a Euclidean ball `{v ∈ L | ‖v‖² ≤ R_cut}`) grouped by `encodeVec (modVec2pK v)`,
supported on `highBits = 0`. -/
@[expose] noncomputable def gaussBallRaw (u n k : ℕ) [NeZero n]
    (S : Finset (Fin u → Negacyclic ℤ n)) (w : (Fin u → Negacyclic ℤ n) → ℝ)
    (z : BitVec (ctrlActionRegWires u n k 0)) : ℝ :=
  if highBits (u * n * k) (ctrlActionAuxWires u n k 0) z = 0#(ctrlActionAuxWires u n k 0) then
    ∑ v ∈ S.filter (fun v => encodeVec u n k (modVec2pK u n k v) =
        lowBits (u * n * k) (ctrlActionAuxWires u n k 0) z), w v
  else 0

theorem gaussBallRaw_nonneg (u n k : ℕ) [NeZero n]
    (S : Finset (Fin u → Negacyclic ℤ n)) (w : (Fin u → Negacyclic ℤ n) → ℝ)
    (hw : ∀ v ∈ S, 0 ≤ w v) (z : BitVec (ctrlActionRegWires u n k 0)) :
    0 ≤ gaussBallRaw u n k S w z := by
  unfold gaussBallRaw
  split_ifs
  · exact Finset.sum_nonneg fun v hv => hw v (Finset.mem_filter.1 hv).1
  · exact le_rfl

/-- Normalized real amplitude of `gaussBallRaw`. -/
@[expose] noncomputable def gaussBallAmp (u n k : ℕ) [NeZero n]
    (S : Finset (Fin u → Negacyclic ℤ n)) (w : (Fin u → Negacyclic ℤ n) → ℝ)
    (z : BitVec (ctrlActionRegWires u n k 0)) : ℝ :=
  gaussBallRaw u n k S w z / Real.sqrt (∑ y : BitVec (ctrlActionRegWires u n k 0),
    gaussBallRaw u n k S w y ^ 2)

/-- Normalized complex quantum state `gaussBallKet` on `BitVec (ctrlActionRegWires u n k 0)`. -/
@[expose] noncomputable def gaussBallKet (u n k : ℕ) [NeZero n]
    (S : Finset (Fin u → Negacyclic ℤ n)) (w : (Fin u → Negacyclic ℤ n) → ℝ) :
    BitVec (ctrlActionRegWires u n k 0) → ℂ :=
  fun z => (gaussBallAmp u n k S w z : ℂ)

theorem gaussBallAmp_nonneg (u n k : ℕ) [NeZero n]
    (S : Finset (Fin u → Negacyclic ℤ n)) (w : (Fin u → Negacyclic ℤ n) → ℝ)
    (hw : ∀ v ∈ S, 0 ≤ w v) (z : BitVec (ctrlActionRegWires u n k 0)) :
    0 ≤ gaussBallAmp u n k S w z :=
  div_nonneg (gaussBallRaw_nonneg u n k S w hw z) (Real.sqrt_nonneg _)

theorem gaussBallAmp_norm_sq (u n k : ℕ) [NeZero n]
    (S : Finset (Fin u → Negacyclic ℤ n)) (w : (Fin u → Negacyclic ℤ n) → ℝ)
    (hZ : 0 < ∑ y : BitVec (ctrlActionRegWires u n k 0), gaussBallRaw u n k S w y ^ 2) :
    ∑ z : BitVec (ctrlActionRegWires u n k 0), gaussBallAmp u n k S w z ^ 2 = 1 := by
  set Z := ∑ y : BitVec (ctrlActionRegWires u n k 0), gaussBallRaw u n k S w y ^ 2
  have hpt : ∀ z, gaussBallAmp u n k S w z ^ 2 = gaussBallRaw u n k S w z ^ 2 / Z := fun z => by
    unfold gaussBallAmp
    rw [div_pow, Real.sq_sqrt hZ.le]
  simp_rw [hpt, ← Finset.sum_div]
  exact div_self hZ.ne'

/-- Exact invariance of `gaussBallRaw` under any `g : MLKEMUnitaryGroup u n k` that lifts
to a weight-preserving bijection `φ : (Fin u → Negacyclic ℤ n) → (Fin u → Negacyclic ℤ n)`
of `S` compatible with `g.1.1 *ᵥ ·` mod `2^k`. -/
theorem gaussBallRaw_mlkemRegPerm_eq (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (S : Finset (Fin u → Negacyclic ℤ n)) (w : (Fin u → Negacyclic ℤ n) → ℝ)
    (g : MLKEMUnitaryGroup u n k)
    (φ : Equiv.Perm (Fin u → Negacyclic ℤ n))
    (hS : ∀ v, φ v ∈ S ↔ v ∈ S)
    (hw : ∀ v ∈ S, w (φ v) = w v)
    (hmod : ∀ v, modVec2pK u n k (φ v) = g.1.1 *ᵥ modVec2pK u n k v)
    (z : BitVec (ctrlActionRegWires u n k 0)) :
    gaussBallRaw u n k S w (mlkemRegPerm u n k g⁻¹ z) = gaussBallRaw u n k S w z := by
  unfold gaussBallRaw mlkemRegPerm
  rw [highBits_glue, lowBits_glue]
  split_ifs with hh
  · refine Finset.sum_bij (fun v _ => φ v) ?_ ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨(hS v).2 hv.1, ?_⟩
      rw [hmod v]
      have hmv := matVecBitVec_encodeMat u n k hk g.1.1 (modVec2pK u n k v)
      rw [← hmv, hv.2]
      have hinv := mlkemRegPerm_inv_r u n k hk g z
      have hlow := congrArg (lowBits (u * n * k) (ctrlActionAuxWires u n k 0)) hinv
      unfold mlkemRegPerm at hlow
      rw [lowBits_glue, lowBits_glue] at hlow
      exact hlow
    · intro v₁ _ v₂ _ h; exact φ.injective h
    · intro v' hv'
      rw [Finset.mem_filter] at hv'
      refine ⟨φ.symm v', ?_, φ.apply_symm_apply v'⟩
      rw [Finset.mem_filter]
      refine ⟨(hS (φ.symm v')).1 (by simpa using hv'.1), ?_⟩
      have h1 : g.1.1 *ᵥ modVec2pK u n k (φ.symm v') = modVec2pK u n k v' := by
        rw [← hmod (φ.symm v'), φ.apply_symm_apply]
      have h2 : g⁻¹.1.1 *ᵥ modVec2pK u n k v' = modVec2pK u n k (φ.symm v') := by
        rw [← h1, Matrix.mulVec_mulVec]
        have hmul : g⁻¹.1.1 * g.1.1 = 1 := congrArg (fun x => x.1.1) (inv_mul_cancel g)
        rw [hmul, Matrix.one_mulVec]
      rw [← h2, ← matVecBitVec_encodeMat u n k hk g⁻¹.1.1 (modVec2pK u n k v'), hv'.2]
    · intro v hv; exact (hw v (Finset.mem_filter.1 hv).1).symm
  · rfl

/-- Exact `H`-invariance and `ApproxHides` for `gaussBallKet` under `mlkemBitVecRep u n k hk`. -/
theorem approxHides_gaussBallKet (u n k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (H : Subgroup (MLKEMUnitaryGroup u n k))
    (S : Finset (Fin u → Negacyclic ℤ n)) (w : (Fin u → Negacyclic ℤ n) → ℝ)
    (δ : ℝ)
    (hw_nonneg : ∀ v ∈ S, 0 ≤ w v)
    (hZ : 0 < ∑ y : BitVec (ctrlActionRegWires u n k 0), gaussBallRaw u n k S w y ^ 2)
    (hlift : ∀ h ∈ H, ∃ φ : Equiv.Perm (Fin u → Negacyclic ℤ n),
      (∀ v, φ v ∈ S ↔ v ∈ S) ∧ (∀ v ∈ S, w (φ v) = w v) ∧
      (∀ v, modVec2pK u n k (φ v) = h.1.1 *ᵥ modVec2pK u n k v))
    (hsep : ∀ g : MLKEMUnitaryGroup u n k, g ∉ H →
      2 * δ ≤ ∑ z : BitVec (ctrlActionRegWires u n k 0),
        (gaussBallAmp u n k S w z -
          gaussBallAmp u n k S w (mlkemRegEquiv u n k hk g⁻¹ z)) ^ 2) :
    ApproxHides (mlkemBitVecRep u n k hk) H (1 - δ) (gaussBallKet u n k S w) :=
  approxHides_of_permRep_nonneg
    (mlkemBitVecRep u n k hk) (mlkemRegEquiv u n k hk)
    (mlkemBitVecRep_act_mulVec u n k hk)
    H (gaussBallAmp u n k S w) δ
    (gaussBallAmp_nonneg u n k S w hw_nonneg)
    (gaussBallAmp_norm_sq u n k S w hZ)
    (fun h hh z => by
      obtain ⟨φ, hS, hw, hmod⟩ := hlift h hh
      unfold gaussBallAmp
      change gaussBallRaw u n k S w (mlkemRegPerm u n k h⁻¹ z) / _ = _
      rw [gaussBallRaw_mlkemRegPerm_eq u n k hk S w h φ hS hw hmod z])
    hsep

/-! ## 4. Unitary Pushforward Error Preservation for Unentangled Basis Mapping -/

/-- Any unitary operator `U` preserves `ketNorm` on differences:
`ketNorm (U *ᵥ ψ₁ - U *ᵥ ψ₂) = ketNorm (ψ₁ - ψ₂)`.
Used to compose `kleinPrepPlaced` (coordinate state prep) with `inPlaceUnitaryActionSLP`
(exact zero-garbage basis map `|x⟩ |0⟩ ↦ |B · x mod 2^k⟩ |0⟩`) with zero L2 error blowup. -/
theorem ketNorm_unitary_mulVec_sub {W : ℕ}
    (U : Matrix (BitVec W) (BitVec W) ℂ) (hU : Uᴴ * U = 1)
    (ψ₁ ψ₂ : BitVec W → ℂ) :
    ketNorm (U *ᵥ ψ₁ - U *ᵥ ψ₂) = ketNorm (ψ₁ - ψ₂) := by
  rw [← Matrix.mulVec_sub]
  set δ := ψ₁ - ψ₂
  unfold ketNorm
  congr 1
  have hsum : ∀ φ : BitVec W → ℂ,
      ((∑ x : BitVec W, ‖φ x‖ ^ 2 : ℝ) : ℂ) = star φ ⬝ᵥ φ := fun φ => by
    rw [Complex.ofReal_sum]
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hC : ((∑ x : BitVec W, ‖(U *ᵥ δ) x‖ ^ 2 : ℝ) : ℂ) =
      ((∑ x : BitVec W, ‖δ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hsum (U *ᵥ δ), hsum δ]
    calc star (U *ᵥ δ) ⬝ᵥ (U *ᵥ δ)
        = (star δ ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ δ) := by rw [Matrix.star_mulVec]
      _ = star δ ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ δ)) := by rw [← Matrix.dotProduct_mulVec]
      _ = star δ ⬝ᵥ ((Uᴴ * U) *ᵥ δ) := by rw [Matrix.mulVec_mulVec]
      _ = star δ ⬝ᵥ δ := by rw [hU, Matrix.one_mulVec]
  exact Complex.ofReal_injective hC

/-- Explicit unentangled pushforward state obtained by applying an invertible matrix `M`
(with inverse `M_inv`) via `inPlaceUnitaryActionOracle u n k hk` to a coordinate state `ψ_coord`
on `BitVec (u * n * k)`:
`circuitOperator (inPlaceUnitaryActionOracle u n k hk)` maps
`∑ x, ψ_coord x |M, M_inv, x, 0, 0⟩` to `∑ x, ψ_coord x |M, M_inv, M · x, 0, 0⟩`
with zero ancilla entanglement. -/
theorem circuitOperator_inPlaceUnitaryAction_superposition (u n k : ℕ) (hk : 1 ≤ k)
    (M M_inv : BitVec (u * u * n * k))
    (hinv : ∀ v : BitVec (u * n * k),
      matVecBitVec u n k M_inv (matVecBitVec u n k M v) = v)
    (ψ_coord : BitVec (u * n * k) → ℂ) :
    let zero_aux : BitVec (u * n * k + matVecAncWires u n k) :=
      glue 0#(u * n * k) 0#(matVecAncWires u n k)
    let ψ_in : BitVec (inPlaceTotalWires u n k) → ℂ :=
      ∑ v : BitVec (u * n * k), ψ_coord v •
        basisKet (glue M (glue M_inv (glue v zero_aux)))
    let ψ_out : BitVec (inPlaceTotalWires u n k) → ℂ :=
      ∑ v : BitVec (u * n * k), ψ_coord v •
        basisKet (glue M (glue M_inv (glue (matVecBitVec u n k M v) zero_aux)))
    circuitOperator (inPlaceUnitaryActionOracle u n k hk) *ᵥ ψ_in = ψ_out := by
  intro zero_aux ψ_in ψ_out
  change circuitOperator (inPlaceUnitaryActionOracle u n k hk) *ᵥ
      (∑ v : BitVec (u * n * k), ψ_coord v •
        (basisKet (glue M (glue M_inv (glue v zero_aux))) : BitVec (inPlaceTotalWires u n k) → ℂ)) =
      ∑ v : BitVec (u * n * k), ψ_coord v •
        (basisKet (glue M (glue M_inv (glue (matVecBitVec u n k M v) zero_aux))) :
          BitVec (inPlaceTotalWires u n k) → ℂ)
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mulVec_smul]
  congr 1
  exact circuitOperator_inPlaceUnitaryActionOracle u n k hk M M_inv v (hinv v)

end QL.MLKEMn256
