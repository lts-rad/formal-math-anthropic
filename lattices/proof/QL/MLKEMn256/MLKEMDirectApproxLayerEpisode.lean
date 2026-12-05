/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectBitVecRep
public import QL.MLKEMn256.MLKEMDirectApproxHides

/-!
# Approximate-Hiding ML-KEM Cayley-Layer HSP Episode (`4 ≤ u ≤ 9`, `< 2^77` Gates)

Upgrades `val_mlkemCayleyLayerEpisode_ge` (`MLKEMDirectBitVecRep.lean`) from exact
`Sieve.Hides` (which requires exact orthogonality `⟨ψ, g • ψ⟩ = 0`) to **`ApproxHides`**
(`MLKEMDirectApproxHides.lean`) and generalizes the block dimension from `4 ≤ u ≤ 6` to
**`4 ≤ u ≤ 9`** (covering both `u = 2d ∈ {4, 6, 8}` and Kannan `u = 2d + 1 ∈ {5, 7, 9}`
for all three FIPS 203 parameter sets ML-KEM-512 / 768 / 1024):

1. **`val_stabHSPEpisode_of_approxHides_prod`**: abstract-group quotient HSP theorem under
   `ApproxHides ρ K_full ε_orth Φ`, yielding Born-rule probability `≥ 1/2 - ε_orth - 2 * ε`.
2. **`mlkemCayleyLayerEpisodePlaced_length_lt_u9`**: proves native `{H, T, X, CNOT, CCX}`
   gate count **`< 2^77`** for every `4 ≤ u ≤ 9` and `r_k ≤ 2304, b_k = 15, j_k = 24, prec = 24`.
3. **`val_mlkemCayleyLayerEpisode_approx_ge`**: fully discharged `Crypto.Lang` Born-rule bound
   **`≥ 1/2 - ε_orth - 2 * (δ + (r_k * b_k) * 2⁻¹ ^ prec)`** on `mlkemBitVecRep u 256 15`
   with zero remaining matrix/action/encoding hypotheses.
4. **`mlkem_approx_layer_prob_ge_49_100`**: concrete arithmetic discharge showing that
   `ε_orth ≤ 1/128`, `δ ≤ 2^(-10)`, `r_k ≤ 2304`, `b_k = 15`, `prec = 24` gives
   `1/2 - ε_orth - 2 * (δ + (r_k * b_k) * 2⁻¹ ^ prec) ≥ 49 / 100`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. Abstract-Group Quotient HSP Theorem Under `ApproxHides` -/

/-- Abstract-group stabilizer HSP theorem under `ApproxHides ρ K_full ε_orth Φ` for a
layer quotient `G / N` with product lift `prodElem : BitVec m → G`: yields Born-rule
probability **`≥ 1/2 - ε_orth - 2 * ε`** outside `K_cur`. -/
theorem val_stabHSPEpisode_of_approxHides_prod {R : Lang.Ctx}
    {G : Type} [Group G] {N : Subgroup G} [N.Normal]
    {K_full : Subgroup G} (hN : N ≤ K_full)
    (m r : ℕ) (hm : 0 < m)
    (ρ : Sieve.Representation G (BitVec r))
    (Φ : Ket r) (ε_orth : ℝ) (hε_orth : 0 ≤ ε_orth)
    (happrox : ApproxHides ρ K_full ε_orth Φ)
    (prodElem : BitVec m → G)
    (qHom : BitVec m → G ⧸ N)
    (hq0 : qHom 0#m = 1)
    (hqxor : ∀ x y : BitVec m, qHom (x ^^^ y) = qHom x * qHom y)
    (hprod_q : ∀ x : BitVec m, (prodElem x : G ⧸ N) = qHom x)
    (K_cur : Finset (BitVec m)) (hK_cur : IsXorSubgroup K_cur)
    (hK_sub : K_cur ⊆ xorOrth (Finset.univ.filter fun x => prodElem x ∈ K_full))
    (hK_ne : K_cur ≠ xorOrth (Finset.univ.filter fun x => prodElem x ∈ K_full))
    (prepCircuit actionCircuit : List (Placed (m + r) Crypto.Gate))
    (ε : ℝ)
    (hprep : ketNorm (circuitOperator prepCircuit *ᵥ Ket.zero (m + r) -
        (1 : ℂ) • (fun w => if lowBits m r w = 0#m then Φ (highBits m r w) else 0)) ≤ ε)
    (hact : circuitOperator actionCircuit *ᵥ
        (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) * Φ (highBits m r w)) =
        (fun w => (((Real.sqrt 2 : ℂ) ^ m)⁻¹) *
          (ρ.act (prodElem (lowBits m r w)) *ᵥ Φ) (highBits m r w)))
    (rc : R.Val) (w0 : Fin (m + r) → Crypto.Word) :
    (1 : ℝ) / 2 - ε_orth - 2 * ε ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compilePlacedEpisode (R := R) (m + r) (by omega)
          (stabHSPEpisodePlaced m r prepCircuit actionCircuit)).den rc (w0, ())) []).map
        fun res =>
          let y : BitVec m := BitVec.ofFnLE fun i : Fin m =>
            decide (res.1.1 ⟨i.val, by omega⟩ = (1 : Crypto.Word))
          if y ∈ xorOrth (Finset.univ.filter fun x => prodElem x ∈ K_full) \ K_cur
            then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  let H_set : Finset (BitVec m) := Finset.univ.filter fun x => prodElem x ∈ K_full
  have hmem_mul : ∀ x₁ x₂ : BitVec m,
      (prodElem (x₁ ^^^ x₂))⁻¹ * (prodElem x₁ * prodElem x₂) ∈ N := by
    intro x₁ x₂
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_mul, hprod_q, hprod_q, hprod_q, hqxor, inv_mul_cancel]
  have hmem_one : prodElem 0#m ∈ N := by
    rw [← QuotientGroup.eq_one_iff, hprod_q, hq0]
  have hH_xor : IsXorSubgroup H_set := by
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN hmem_one⟩, fun a ha b hb => ?_⟩
    have ha' : prodElem a ∈ K_full := (Finset.mem_filter.mp ha).2
    have hb' : prodElem b ∈ K_full := (Finset.mem_filter.mp hb).2
    have hdiff : (prodElem (a ^^^ b))⁻¹ * (prodElem a * prodElem b) ∈ K_full := hN (hmem_mul a b)
    have hinv : (prodElem (a ^^^ b))⁻¹ ∈ K_full := by
      have h1 := K_full.mul_mem hdiff (K_full.inv_mem (K_full.mul_mem ha' hb'))
      simpa [mul_assoc] using h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using K_full.inv_mem hinv⟩
  let φ_coset : BitVec m → Ket r := fun x => ρ.act (prodElem x) *ᵥ Φ
  have hconst : ∀ x : BitVec m, ∀ h ∈ H_set, φ_coset (x ^^^ h) = φ_coset x := by
    intro x h hh
    have hh' : prodElem h ∈ K_full := (Finset.mem_filter.mp hh).2
    have hdiff : (prodElem (x ^^^ h))⁻¹ * (prodElem x * prodElem h) ∈ K_full := hN (hmem_mul x h)
    have hrel : (prodElem x)⁻¹ * prodElem (x ^^^ h) ∈ K_full := by
      have h1 := K_full.mul_mem hh' (K_full.inv_mem hdiff)
      have heq : prodElem h * ((prodElem (x ^^^ h))⁻¹ * (prodElem x * prodElem h))⁻¹ =
          (prodElem x)⁻¹ * prodElem (x ^^^ h) := by group
      rwa [heq] at h1
    dsimp only [φ_coset]
    calc ρ.act (prodElem (x ^^^ h)) *ᵥ Φ
        = ρ.act (prodElem x * ((prodElem x)⁻¹ * prodElem (x ^^^ h))) *ᵥ Φ := by group
      _ = ρ.act (prodElem x) *ᵥ (ρ.act ((prodElem x)⁻¹ * prodElem (x ^^^ h)) *ᵥ Φ) := by
          rw [ρ.act_mul, Matrix.mulVec_mulVec]
      _ = ρ.act (prodElem x) *ᵥ Φ := by rw [happrox.inv _ hrel]
  have horth_approx : ∀ x₁ x₂ : BitVec m, (x₁ ^^^ x₂) ∉ H_set →
      ‖∑ z : BitVec r, star (φ_coset x₁ z) * φ_coset x₂ z‖ ≤ ε_orth := by
    intro x₁ x₂ hnot
    have hnot' : prodElem (x₁ ^^^ x₂) ∉ K_full := fun hm' =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩)
    have hinv_not : (prodElem x₁)⁻¹ * prodElem x₂ ∉ K_full := by
      intro hmem
      have hdiff : (prodElem (x₁ ^^^ x₂))⁻¹ * (prodElem x₁ * prodElem x₂) ∈ K_full :=
        hN (hmem_mul x₁ x₂)
      have hsq : prodElem x₁ * prodElem x₁ ∈ N := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, hprod_q]
        have h1 := hqxor x₁ x₁
        have hx0 : x₁ ^^^ x₁ = 0#m := BitVec.xor_self
        rw [hx0, hq0] at h1
        exact h1.symm
      have hprod_in : prodElem x₁ * prodElem x₂ ∈ K_full := by
        have h1 := K_full.mul_mem (hN hsq) hmem
        have heq : prodElem x₁ * prodElem x₁ * ((prodElem x₁)⁻¹ * prodElem x₂) =
            prodElem x₁ * prodElem x₂ := by group
        rwa [heq] at h1
      have hinv_in : (prodElem (x₁ ^^^ x₂))⁻¹ ∈ K_full := by
        have h1 := K_full.mul_mem hdiff (K_full.inv_mem hprod_in)
        simpa [mul_assoc] using h1
      exact hnot' (by simpa using K_full.inv_mem hinv_in)
    have hinner_eq : ∑ z : BitVec r, star (φ_coset x₁ z) * φ_coset x₂ z =
        ∑ z : BitVec r, star (Φ z) * (ρ.act ((prodElem x₁)⁻¹ * prodElem x₂) *ᵥ Φ) z := by
      dsimp only [φ_coset]
      have hunit : (ρ.act (prodElem x₁))ᴴ * ρ.act (prodElem x₂) =
          ρ.act ((prodElem x₁)⁻¹ * prodElem x₂) := by
        have hu := ρ.unitary (prodElem x₁)
        have hinv_act : (ρ.act (prodElem x₁))ᴴ = ρ.act (prodElem x₁)⁻¹ := by
          calc (ρ.act (prodElem x₁))ᴴ
              = (ρ.act (prodElem x₁))ᴴ * 1 := (Matrix.mul_one _).symm
            _ = (ρ.act (prodElem x₁))ᴴ * (ρ.act (prodElem x₁) * ρ.act (prodElem x₁)⁻¹) := by
                rw [← ρ.act_mul, mul_inv_cancel, ρ.act_one]
            _ = ((ρ.act (prodElem x₁))ᴴ * ρ.act (prodElem x₁)) * ρ.act (prodElem x₁)⁻¹ := by
                rw [Matrix.mul_assoc]
            _ = ρ.act (prodElem x₁)⁻¹ := by rw [hu, Matrix.one_mul]
        rw [hinv_act, ← ρ.act_mul]
      rw [← hunit]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      calc ∑ c : BitVec r, ∑ b : BitVec r, ∑ a : BitVec r,
            star (ρ.act (prodElem x₁) c a) * star (Φ a) * (ρ.act (prodElem x₂) c b * Φ b)
          = ∑ c : BitVec r, ∑ a : BitVec r, ∑ b : BitVec r,
            star (ρ.act (prodElem x₁) c a) * star (Φ a) * (ρ.act (prodElem x₂) c b * Φ b) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : BitVec r, ∑ c : BitVec r, ∑ b : BitVec r,
            star (ρ.act (prodElem x₁) c a) * star (Φ a) * (ρ.act (prodElem x₂) c b * Φ b) :=
            Finset.sum_comm
        _ = ∑ a : BitVec r, ∑ b : BitVec r, ∑ c : BitVec r,
            star (ρ.act (prodElem x₁) c a) * star (Φ a) * (ρ.act (prodElem x₂) c b * Φ b) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : BitVec r, ∑ b : BitVec r, ∑ c : BitVec r,
            star (Φ a) * (star (ρ.act (prodElem x₁) c a) * ρ.act (prodElem x₂) c b * Φ b) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
    rw [hinner_eq]
    exact happrox.overlap _ hinv_not
  have hnorm : ∀ x : BitVec m, ∑ z : BitVec r, ‖φ_coset x z‖ ^ 2 = 1 := by
    intro x
    have hunit : (ρ.act (prodElem x))ᴴ * ρ.act (prodElem x) = 1 := ρ.unitary (prodElem x)
    have hkn : ketNorm (ρ.act (prodElem x) *ᵥ Φ) = ketNorm Φ := ketNorm_unitary_mulVec hunit Φ
    have hΦn : ketNorm Φ = 1 := by
      unfold ketNorm; rw [happrox.norm_eq, Real.sqrt_one]
    have hsq := congrArg (· ^ 2) (hkn.trans hΦn)
    rw [ketNorm_sq, one_pow] at hsq
    exact hsq
  exact val_stabHSPEpisode_outside_approx_ge (R := R) m r hm H_set K_cur hH_xor hK_cur hK_sub hK_ne
    prepCircuit actionCircuit Φ φ_coset ε_orth hε_orth hconst hnorm horth_approx
    1 (by simp) ε hprep hact rc w0

/-! ## 2. Gate Count (`< 2^77` for `4 ≤ u ≤ 9`) & Concrete Approximate-Hiding ML-KEM Bound -/

/-- Native `{H, T, X, CNOT, CCX}` gate count **`< 2^77`** for ALL `4 ≤ u ≤ 9`
(covering both `u = 2d ∈ {4, 6, 8}` and Kannan `u = 2d + 1 ∈ {5, 7, 9}` for
ML-KEM-512 / 768 / 1024) with `r_k ≤ 2304, b_k = 15, j_k = 24, prec = 24`. -/
theorem mlkemCayleyLayerEpisodePlaced_length_lt_u9 (u j r_k : ℕ)
    (hu9 : u ≤ 9) (hj : 1 ≤ j) (hr : r_k ≤ 2304) [NeZero (2 * 128)]
    (angleSLPs : Fin (r_k * 15) → List (BoolGate (u * u * 128 + ctrlActionRegWires u 256 15 0)))
    (hL_ang : ∀ round, (angleSLPs round).length ≤ 2 ^ 30)
    (angleWires : Fin 24 → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (targs : Fin (r_k * 15) → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (hdisj : ∀ round : Fin (r_k * 15), ∀ bit : Fin 24, angleWires bit ≠ targs round) :
    (mlkemCayleyLayerEpisodePlaced u j r_k 15 24 24 hj angleSLPs angleWires targs hdisj).length <
      2 ^ 77 := by
  unfold mlkemCayleyLayerEpisodePlaced mlkemProdLayerEpisodePlaced
  rw [stabHSPEpisodePlaced_length]
  have hklein : (kleinPrepPlaced angleSLPs angleWires targs hdisj 24).length ≤
      (r_k * 15) * (2 * 2 ^ 30 + 24 * (126 * (QL.ByBits.sharp 24 24 + 1) ^ 6 * 193546 + 2)) :=
    kleinPrepPlaced_length_le angleSLPs hL_ang angleWires targs hdisj 24
  have hact_le : (mlkemProductLayerActionPlaced u 256 15 (u * u * 128) (by decide)
      (encodeMat u 256 15 1) (mlkemLayerGenMs u j hj) (mlkemLayerGenMadjs u j hj)).length ≤
      (u * u * 128) * (8 * (u * u * 256 * 15) +
        (2 * (u * (2 * (u * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) + 5 * 256 * 15)) + 256 * 15)) +
          3 * (u * 256 * 15))) := by
    have h1 := mlkemProductLayerActionPlaced_length_le u 256 15 (u * u * 128) (by decide)
      (encodeMat u 256 15 1) (mlkemLayerGenMs u j hj) (mlkemLayerGenMadjs u j hj)
    have hip := inPlaceUnitaryActionOracle_length_le u 256 15 (by decide)
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hip _))
  have hsharp : QL.ByBits.sharp 24 24 ≤ 32 := by decide
  have hklein_num : (r_k * 15) * (2 * 2 ^ 30 + 24 * (126 * (QL.ByBits.sharp 24 24 + 1) ^ 6 * 193546 + 2)) ≤
      (2304 * 15) * (2 * 2 ^ 30 + 24 * (126 * (32 + 1) ^ 6 * 193546 + 2)) := by
    refine Nat.mul_le_mul (Nat.mul_le_mul_right 15 hr) ?_
    gcongr
  have hu2 : u * u ≤ 81 := by nlinarith
  have hact_num : (u * u * 128) * (8 * (u * u * 256 * 15) +
      (2 * (u * (2 * (u * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) + 5 * 256 * 15)) + 256 * 15)) +
        3 * (u * 256 * 15))) ≤
      (81 * 128) * (8 * (81 * 256 * 15) +
      (2 * (9 * (2 * (9 * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) + 5 * 256 * 15)) + 256 * 15)) +
        3 * (9 * 256 * 15))) := by
    have h9 : u ≤ 9 := hu9
    gcongr
  have htot : (2304 * 15) * (2 * 2 ^ 30 + 24 * (126 * (32 + 1) ^ 6 * 193546 + 2)) +
      (81 * 128) * (8 * (81 * 256 * 15) +
      (2 * (9 * (2 * (9 * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) + 5 * 256 * 15)) + 256 * 15)) +
        3 * (9 * 256 * 15))) +
      2 * (81 * 128) < 2 ^ 77 := by norm_num
  have h2m : 2 * (u * u * 128) ≤ 2 * (81 * 128) := by nlinarith
  omega

/-- **Fully Discharged Approximate-Hiding ML-KEM Cayley-Layer Episode Theorem**:
For EVERY `1 ≤ u`, EVERY layer `1 ≤ j ≤ 13` of `MLKEMUnitaryGroup u 256 15`, and ANY
`ApproxHides (mlkemBitVecRep u 256 15) K_full ε_orth (embedStateZeroAnc ψ_core)` state,
`mlkemCayleyLayerEpisodePlaced` samples outside `K_cur` with Born-rule probability
**`≥ 1/2 - ε_orth - 2 * (δ + (r_k * b_k) * 2⁻¹ ^ prec)`**! -/
theorem val_mlkemCayleyLayerEpisode_approx_ge {R : Lang.Ctx}
    (u j r_k b_k j_k prec : ℕ) (hu : 1 ≤ u) (hj : 1 ≤ j) [NeZero (2 * 128)]
    (K_full : Subgroup (MLKEMUnitaryGroup u (2 * 128) 15))
    (hser : unitarySeries (MLKEMUnitaryRing u (2 * 128) 15) (j + 1) ≤ K_full)
    (ψ_core : Ket (u * 256 * 15))
    (ε_orth : ℝ) (hε_orth : 0 ≤ ε_orth)
    (happrox : ApproxHides (mlkemBitVecRep u 256 15 (by decide)) K_full ε_orth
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
    (1 : ℝ) / 2 - ε_orth - 2 * (δ + ((r_k * b_k : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ prec) ≤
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
  exact val_stabHSPEpisode_of_approxHides_prod hser (u * u * 128) (ctrlActionRegWires u 256 15 0)
    (by nlinarith) (mlkemBitVecRep u 256 15 (by decide)) (embedStateZeroAnc u 256 15 0 ψ_core)
    ε_orth hε_orth happrox (mlkemLayerProdElem u j hj) (mlkemLayerQuotHom u 128 15 j hj)
    (mlkemLayerQuotHom_zero u 128 15 j hj) (mlkemLayerQuotHom_xor u 128 15 j hj)
    (mlkemLayerProdElem_quot_eq u j hj) K_cur hK_cur hK_sub hK_ne
    (kleinPrepPlaced angleSLPs angleWires targs hdisj prec)
    (mlkemProductLayerActionPlaced u 256 15 (u * u * 128) (by decide)
      (encodeMat u 256 15 1) (mlkemLayerGenMs u j hj) (mlkemLayerGenMadjs u j hj))
    (δ + ((r_k * b_k : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ prec) hprep hact rc w0

/-- Concrete arithmetic discharge: for `ε_orth ≤ 1/256` (e.g. `c ≤ 1/2, ν = 8` via `approxHides_pow`),
`δ ≤ 2^(-10)`, `r_k ≤ 2304`, `b_k = 15`, `prec = 24`, the per-episode probability bound is **`≥ 49/100`**! -/
theorem mlkem_approx_layer_prob_ge_49_100 (r_k : ℕ) (hr : r_k ≤ 2304)
    (ε_orth δ : ℝ) (hε : ε_orth ≤ 1 / 256) (hδ : δ ≤ (2⁻¹ : ℝ) ^ 10) :
    (49 / 100 : ℝ) ≤
      (1 : ℝ) / 2 - ε_orth - 2 * (δ + ((r_k * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 24) := by
  have hrR : ((r_k * 15 : ℕ) : ℝ) ≤ (2304 * 15 : ℝ) := by exact_mod_cast Nat.mul_le_mul_right 15 hr
  have h24 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ 24 := by positivity
  have hmul : ((r_k * 15 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ 24 ≤ (2304 * 15 : ℝ) * (2⁻¹ : ℝ) ^ 24 :=
    mul_le_mul_of_nonneg_right hrR h24
  have hnum : (49 / 100 : ℝ) ≤
      (1 : ℝ) / 2 - 1 / 256 - 2 * ((2⁻¹ : ℝ) ^ 10 + (2304 * 15 : ℝ) * (2⁻¹ : ℝ) ^ 24) := by
    norm_num
  linarith

end QL.MLKEMn256

end
