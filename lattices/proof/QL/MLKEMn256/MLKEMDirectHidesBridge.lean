/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectStabEpisode
public import PaperDetails.Common.Hiding

/-!
# Bridge from `P01`'s `Sieve.Hides Δ K Φ` to `Crypto.Lang` Stabilizer HSP (`val_stabHSPEpisode_outside_ge`)

Connects `PaperDetails.Common.Hiding`'s `Sieve.Hides Δ K Φ` (used by `Pair.CopyInput` and
`MLKEMUnitaryGeneratorRecovery.lean` for the ML-KEM Kannan lattice class state `|ψ_L⟩`)
directly to our native `Crypto.Lang` Born-rule rank-extension theorem
`val_stabHSPEpisode_outside_ge` (`MLKEMDirectStabEpisode.lean`):

1. **`hides_to_stabHSP_hypotheses`**: given any unitary representation
   `Δ : Sieve.Representation Γ (BitVec r)`, subgroup `K ≤ Γ`, hiding state `Φ : Ket r`
   (`Sieve.Hides Δ K Φ`), and elementary-abelian layer homomorphism `hom : BitVec m → Γ`
   (`hom 0#m = 1`, `hom (x ^^^ y) = hom x * hom y`), proves that
   `H_bits := Finset.univ.filter (fun x => hom x ∈ K)` and `φ x := Δ.act (hom x) *ᵥ Φ`
   satisfy `IsXorSubgroup H_bits`, `hinv`, `horth`, and `hnorm`.
2. **`val_stabHSPEpisode_of_hides`**: immediate end-to-end `Crypto.Lang` Born-rule bound
   **`≥ 1/2 - 2 * ε`** for `stabHSPEpisodePlaced` directly from `Sieve.Hides Δ K Φ`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL QL.Ket Matrix
open scoped Classical BigOperators

/-! ## 1. Unit-Vector Equality from `⟨Φ, U Φ⟩ = 1` -/

/-- If `‖u‖² = 1`, `‖v‖² = 1`, and `⟨u, v⟩ = 1`, then `u = v` (since `‖u - v‖² = 0`). -/
private lemma eq_of_norm_sq_one_of_braket_one {r : ℕ} (u v : Ket r)
    (hu : ∑ z : BitVec r, ‖u z‖ ^ 2 = 1)
    (hv : ∑ z : BitVec r, ‖v z‖ ^ 2 = 1)
    (huv : Ket.braket u v = 1) : u = v := by
  have hzero : ∑ z : BitVec r, ‖u z - v z‖ ^ 2 = 0 := by
    have hre : ∀ z : BitVec r,
        ‖u z - v z‖ ^ 2 =
          ‖u z‖ ^ 2 + ‖v z‖ ^ 2 - 2 * (star (u z) * v z).re := fun z => by
      have h1 : ((‖u z - v z‖ ^ 2 : ℝ) : ℂ) = star (u z - v z) * (u z - v z) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : star (u z - v z) * (u z - v z) =
          star (u z) * u z + star (v z) * v z - (star (u z) * v z + star (star (u z) * v z)) := by
        simp only [star_sub, star_mul', star_star]
        ring
      have h3 := congrArg Complex.re (h1.trans h2)
      simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at h3
      have hu' : (star (u z) * u z).re = ‖u z‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hv' : (star (v z) * v z).re = ‖v z‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hconj : (star (star (u z) * v z)).re = (star (u z) * v z).re := Complex.conj_re _
      rw [hu', hv', hconj] at h3
      linarith
    simp_rw [hre, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Complex.re_sum, hu, hv]
    have hbr : ∑ z : BitVec r, star (u z) * v z = 1 := huv
    rw [hbr, Complex.one_re]
    ring
  funext z
  have hle : ‖u z - v z‖ ^ 2 ≤ ∑ x : BitVec r, ‖u x - v x‖ ^ 2 :=
    Finset.single_le_sum (f := fun x : BitVec r => ‖u x - v x‖ ^ 2)
      (fun x _ => sq_nonneg _) (Finset.mem_univ z)
  have hsq0 : ‖u z - v z‖ ^ 2 = 0 := le_antisymm (hzero ▸ hle) (sq_nonneg _)
  have hn0 : ‖u z - v z‖ = 0 := sq_eq_zero_iff.mp hsq0
  exact sub_eq_zero.mp (norm_eq_zero.mp hn0)

/-! ## 2. Bridge from `Sieve.Hides Δ K Φ` to `val_stabHSPEpisode_outside_ge` -/

/-- **Bridge from `Sieve.Hides Δ K Φ` to the Stabilizer HSP Hypotheses**:
For any unitary representation `Δ : Sieve.Representation Γ (BitVec r)`, subgroup `K ≤ Γ`,
hiding state `Φ : Ket r` (`Sieve.Hides Δ K Φ`), and elementary-abelian layer homomorphism
`hom : BitVec m → Γ` (`hom 0#m = 1`, `hom (x ^^^ y) = hom x * hom y`):
- `H_bits := Finset.univ.filter (fun x => hom x ∈ K)` is an XOR-subgroup of `BitVec m`,
- `φ x := Δ.act (hom x) *ᵥ Φ` is invariant under `H_bits`,
- `φ x₁` and `φ x₂` are orthogonal whenever `x₁ ^^^ x₂ ∉ H_bits`, and
- `φ x` is normalized (`∑ z, ‖φ x z‖^2 = 1`) for every `x`. -/
theorem hides_to_stabHSP_hypotheses {Γ : Type} [Group Γ] {m r : ℕ}
    (Δ : Sieve.Representation Γ (BitVec r)) (K : Subgroup Γ) (Φ : Ket r)
    (hhides : Sieve.Hides Δ K Φ)
    (hom : BitVec m → Γ) (hhom_zero : hom 0#m = 1)
    (hhom_xor : ∀ x y : BitVec m, hom (x ^^^ y) = hom x * hom y) :
    let H_bits : Finset (BitVec m) := Finset.univ.filter fun x => hom x ∈ K
    let φ : BitVec m → Ket r := fun x => Δ.act (hom x) *ᵥ Φ
    IsXorSubgroup H_bits ∧
    (∀ x : BitVec m, ∀ h ∈ H_bits, φ (x ^^^ h) = φ x) ∧
    (∀ x₁ x₂ : BitVec m, (x₁ ^^^ x₂) ∉ H_bits → ∑ z : BitVec r, star (φ x₁ z) * φ x₂ z = 0) ∧
    (∀ x : BitVec m, ∑ z : BitVec r, ‖φ x z‖ ^ 2 = 1) := by
  intro H_bits φ
  have hΦ_norm : ∑ z : BitVec r, ‖Φ z‖ ^ 2 = 1 := by
    have h1 := hhides.one 1 K.one_mem
    rw [Δ.act_one, Matrix.one_mulVec] at h1
    have hre := congrArg Complex.re h1
    rw [Complex.one_re] at hre
    have hsum : (Ket.braket Φ Φ).re = ∑ z : BitVec r, ‖Φ z‖ ^ 2 := by
      unfold Ket.braket dotProduct
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact hsum.symm.trans hre
  have hnorm_act : ∀ g : Γ, ∑ z : BitVec r, ‖(Δ.act g *ᵥ Φ) z‖ ^ 2 = 1 := fun g => by
    have hkn := ketNorm_unitary_mulVec (Δ.unitary g) Φ
    have hsq := congrArg (· ^ 2) hkn
    rw [ketNorm_sq, ketNorm_sq, hΦ_norm] at hsq
    exact hsq
  have hsub : IsXorSubgroup H_bits :=
    { zero_mem := Finset.mem_filter.2 ⟨Finset.mem_univ _, hhom_zero ▸ K.one_mem⟩
      xor_mem := fun a ha b hb =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [hhom_xor]
          exact K.mul_mem (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2⟩ }
  have hinv_hom : ∀ x : BitVec m, (hom x)⁻¹ = hom x := fun x => by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← hhom_xor, BitVec.xor_self, hhom_zero]
  have hinv : ∀ x : BitVec m, ∀ h ∈ H_bits, φ (x ^^^ h) = φ x := by
    intro x h hh
    have hhK : hom h ∈ K := (Finset.mem_filter.1 hh).2
    have hfix : Δ.act (hom h) *ᵥ Φ = Φ :=
      (eq_of_norm_sq_one_of_braket_one Φ (Δ.act (hom h) *ᵥ Φ)
        hΦ_norm (hnorm_act (hom h)) (hhides.one (hom h) hhK)).symm
    change Δ.act (hom (x ^^^ h)) *ᵥ Φ = Δ.act (hom x) *ᵥ Φ
    rw [hhom_xor, Δ.act_mul, ← Matrix.mulVec_mulVec, hfix]
  have horth : ∀ x₁ x₂ : BitVec m, (x₁ ^^^ x₂) ∉ H_bits →
      ∑ z : BitVec r, star (φ x₁ z) * φ x₂ z = 0 := by
    intro x₁ x₂ hne
    have hnotK : hom (x₁ ^^^ x₂) ∉ K := fun hK =>
      hne (Finset.mem_filter.2 ⟨Finset.mem_univ _, hK⟩)
    change Ket.braket (Δ.act (hom x₁) *ᵥ Φ) (Δ.act (hom x₂) *ᵥ Φ) = 0
    have hadj : Ket.braket (Δ.act (hom x₁) *ᵥ Φ) (Δ.act (hom x₂) *ᵥ Φ) =
        Ket.braket Φ ((Δ.act (hom x₁))ᴴ *ᵥ (Δ.act (hom x₂) *ᵥ Φ)) := by
      unfold Ket.braket
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    have hact_inv : (Δ.act (hom x₁))ᴴ = Δ.act (hom x₁)⁻¹ := by
      have h1 : Δ.act (hom x₁)⁻¹ * Δ.act (hom x₁) = 1 := by
        rw [← Δ.act_mul, inv_mul_cancel, Δ.act_one]
      have h2 := Δ.unitary (hom x₁)
      calc (Δ.act (hom x₁))ᴴ = (Δ.act (hom x₁))ᴴ * 1 := (Matrix.mul_one _).symm
        _ = (Δ.act (hom x₁))ᴴ * (Δ.act (hom x₁) * Δ.act (hom x₁)⁻¹) := by
            rw [← Δ.act_mul, mul_inv_cancel, Δ.act_one]
        _ = ((Δ.act (hom x₁))ᴴ * Δ.act (hom x₁)) * Δ.act (hom x₁)⁻¹ := (Matrix.mul_assoc ..).symm
        _ = Δ.act (hom x₁)⁻¹ := by rw [h2, Matrix.one_mul]
    rw [hadj, hact_inv, Matrix.mulVec_mulVec, ← Δ.act_mul, hinv_hom x₁, ← hhom_xor]
    exact hhides.zero _ hnotK
  exact ⟨hsub, hinv, horth, fun x => hnorm_act (hom x)⟩

/-- **End-to-End `Crypto.Lang` Stabilizer HSP Bound Directly from `Sieve.Hides Δ K Φ`**:
Combines `hides_to_stabHSP_hypotheses` with `val_stabHSPEpisode_outside_ge`
(`MLKEMDirectStabEpisode.lean`): any `ε`-approximate state-preparation circuit `prepCircuit`
for `Φ` (`Sieve.Hides Δ K Φ`) and any action circuit `actionCircuit` realizing `x ↦ Δ.act (hom x)`
yields `y ∈ xorOrth H_bits \ K_cur` in `Crypto.Lang` with Born-rule probability
**`≥ 1/2 - 2 * ε`**! -/
theorem val_stabHSPEpisode_of_hides {R : Lang.Ctx} {Γ : Type} [Group Γ] (m r : ℕ) (hm : 0 < m)
    (Δ : Sieve.Representation Γ (BitVec r)) (K : Subgroup Γ) (Φ_state : Ket r)
    (hhides : Sieve.Hides Δ K Φ_state)
    (hom : BitVec m → Γ) (hhom_zero : hom 0#m = 1)
    (hhom_xor : ∀ x y : BitVec m, hom (x ^^^ y) = hom x * hom y)
    (K_cur : Finset (BitVec m)) (hK_cur : IsXorSubgroup K_cur)
    (hK_sub : K_cur ⊆ xorOrth (Finset.univ.filter fun x => hom x ∈ K))
    (hK_ne : K_cur ≠ xorOrth (Finset.univ.filter fun x => hom x ∈ K))
    (prepCircuit actionCircuit : List (Placed (m + r) Crypto.Gate))
    (Φ_phase : ℂ) (hΦ_phase : ‖Φ_phase‖ = 1) (ε : ℝ)
    (hprep : ketNorm (circuitOperator prepCircuit *ᵥ Ket.zero (m + r) -
        Φ_phase • (fun w => if lowBits m r w = 0#m then Φ_state (highBits m r w) else 0)) ≤ ε)
    (hact : circuitOperator actionCircuit *ᵥ
        (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * Φ_state (highBits m r w)) =
        (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * (Δ.act (hom (lowBits m r w)) *ᵥ Φ_state) (highBits m r w)))
    (rc : R.Val) (w0 : Fin (m + r) → Crypto.Word) :
    (1 : ℝ) / 2 - 2 * ε ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) (m + r) (by omega)
          (stabHSPEpisodePlaced m r prepCircuit actionCircuit)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec m := BitVec.ofFnLE fun i : Fin m =>
            decide (res.1.1 ⟨i.val, by omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth (Finset.univ.filter fun x => hom x ∈ K) \ K_cur then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  obtain ⟨hH, hinv, horth, hnorm⟩ :=
    hides_to_stabHSP_hypotheses Δ K Φ_state hhides hom hhom_zero hhom_xor
  exact val_stabHSPEpisode_outside_ge m r hm
    (Finset.univ.filter fun x => hom x ∈ K) K_cur hH hK_cur hK_sub hK_ne
    prepCircuit actionCircuit Φ_state (fun x => Δ.act (hom x) *ᵥ Φ_state)
    hinv horth hnorm Φ_phase hΦ_phase ε hprep hact rc w0

end QL.MLKEMn256

end
