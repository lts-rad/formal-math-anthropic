/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMUnitaryKeyRecovery
public import QL.P01.Adjoint.Decomposition.Staged
public import QL.P01.Stab.Sieve
import QL.Quantum.Staged.Long.CTrial

/-!
# Real Stage-2 Unitary Stabilizer Sieve (`CTrial`) and `hprob` Link

Connects `MLKEMUnitaryKeyRecovery.mlkemKannan_subsampled_m1_unitary_splits` directly into
`P01`'s uniform `CTrial` / `Stab.sieve_circuit` / `Pair.splitting_circuit` pipeline:

1. `acting_pullback`: Pulls back any `Stab.Acting` circuit along a `Poly`-computable map
   between bit-string group encodings.
2. `source_pullback`: Pulls back any `Stab.Source` (`Pair.Prepare` + group action `U_G`) along
   a `Poly`-computable group homomorphism `ι : K j →* G j` to obtain a `Stab.Source` for
   the restricted action `U_K` on `H.comap ι` with the exact same `prep` circuit and error `ε₁`.
3. `mlkem_unitary_sieve_ctrial`: Applies `Stab.sieve_circuit` to `MLKEMUnitaryGroup u 256 15`
   (`ℓ = 14, c = true, d_stab = 1`) on any `Stab.Source` + `Stab.Computable`, producing the
   real Stage-2 `CTrial` with `copies 14 μ 1` tied directly to `mlkemUnitaryDim u 256` and
   exact `HasLaw K` + `FindsGenerators ... (1 / 8)`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum Matrix QL QL.Stab QL.Pair QL.Adjoint QL.Sieve
open scoped Pointwise

/-- Pulls back a uniform group-action circuit `Stab.Acting` along a `Poly`-computable map
`f : ∀ j, F2.V (n_K (Q.π j)) → F2.V (n_G (Q.π j))` between bit-string encodings. -/
theorem acting_pullback [Extra] {Q : QCtx} {rev : Prop} {n_G n_K : Q.par.ι → ℕ}
    {Λ : Q.all.ι → Type} [∀ j, Enc (Λ j)] {O : ∀ j, Λ j → Prop}
    {U_G : ∀ j, Action (F2.V (n_G (Q.π j))) (Λ j)}
    (h : Stab.Acting Q rev O U_G)
    (hn_K : PolyU Q.par n_K)
    (f : ∀ j, F2.V (n_K (Q.π j)) → F2.V (n_G (Q.π j)))
    (hf : Poly (Q.on fun j => F2.V (n_K (Q.π j))) fun p => f p.1 p.2.1) :
    Stab.Acting Q rev O (fun j => fun k => U_G j (f j k)) := by
  have hK : Q.Reg fun j => F2.V (n_K (Q.π j)) := .bits (h.ok.pbd hn_K.bd)
  have hQ_K : (Q.reg fun j => F2.V (n_K (Q.π j))).Ok := h.ok.ext hK
  have hhom : (Q.reg fun j => F2.V (n_K (Q.π j))).Hom (Q.reg fun j => F2.V (n_G (Q.π j)))
      id (fun p => ⟨p.1, f p.1 p.2.1, trivial⟩) :=
    ⟨fun _ => rfl, .refl, Ctx.Le.refl.ext.cut hf (fun _ => trivial)⟩
  exact ⟨h.ok, hK, h.occ, h.stg.via hQ_K hhom⟩

/-- **Pullback of `Stab.Source` along a `Poly`-computable group homomorphism `ι : K j →* G j`**:
Given `Stab.Source Q e_G U_G prep H ε₁` (e.g. from `P01`'s `GenFamily.source` with `Pair.Prepare`)
and a `Poly`-computable group homomorphism `ι : ∀ j, K j →* G j`, produces a `Stab.Source` for
`K j` with the **same** `prep` circuit, the restricted action `U_K j k := U_G j (e_G j (ι j ((e_K j).symm k)))`,
the pulled-back hidden subgroup `(H j).comap (ι j)`, and the **same** error `ε₁ j`. -/
theorem source_pullback [Extra] {Q : QCtx} {n_G n_K : Q.par.ι → ℕ}
    {G K : Q.all.ι → Type} [∀ j, Group (G j)] [∀ j, Group (K j)]
    {e_G : ∀ j, G j ≃ F2.V (n_G (Q.π j))} {e_K : ∀ j, K j ≃ F2.V (n_K (Q.π j))}
    {Λ : Q.all.ι → Type} [∀ j, Enc (Λ j)]
    {U_G : ∀ j, Action (F2.V (n_G (Q.π j))) (Λ j)}
    {prep : ∀ j, Staged Unit (Λ j)}
    {H : ∀ j, Subgroup (G j)} {ε₁ : Q.all.ι → ℝ}
    (src : Stab.Source Q e_G U_G prep H ε₁)
    (ι : ∀ j, K j →* G j)
    (hn_K : PolyU Q.par n_K)
    (hι : Poly (Q.on fun j => F2.V (n_K (Q.π j))) fun p => e_G p.1 (ι p.1 ((e_K p.1).symm p.2.1))) :
    Stab.Source Q e_K
      (fun j k => U_G j (e_G j (ι j ((e_K j).symm k))))
      prep (fun j => (H j).comap (ι j)) ε₁ where
  uniform := by
    obtain ⟨O, hact, hprep⟩ := src.uniform
    exact ⟨O, acting_pullback hact hn_K (fun j k => e_G j (ι j ((e_K j).symm k))) hι, hprep⟩
  near := fun j => by
    obtain ⟨Λ₀, hFin, hDec, f, Δ, ψ, hact, hstate, hout, hwithin⟩ := src.near j
    refine ⟨Λ₀, hFin, hDec, f, Representation.compHom Δ (ι j), ψ, ?_, hstate, hout,
      Within.compHom hwithin (ι j)⟩
    intro k
    simpa [Representation.compHom, Equiv.symm_apply_apply] using hact (ι j k)
  plain := fun j => ⟨(src.plain j).1, fun k => (src.plain j).2 _⟩

/-- Concrete upper bound on `Stab.copies 14 μ 1` for the subsampled (`m = 1, u = d + 2`)
ML-KEM unitary series:
- **ML-KEM-512 (`d = 2, u = 4`)**: `Stab.copies 14 μ 1 < 2 ^ 174`
- **ML-KEM-768 (`d = 3, u = 5`)**: `Stab.copies 14 μ 1 < 2 ^ 184`
- **ML-KEM-1024 (`d = 4, u = 6`)**: `Stab.copies 14 μ 1 < 2 ^ 191` -/
theorem mlkem_unitary_m1_copies_lt {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    {μ : ℕ → ℕ}
    (hmu_le : ∀ l < 14, μ l ≤ (d + 1 + 1) * (d + 1 + 1) * 128 + (if l = 0 ∨ l = 13 then d + 1 + 1 else 0)) :
    Stab.copies 14 μ 1 < (if d = 2 then 2 ^ 174 else if d = 3 then 2 ^ 184 else 2 ^ 191) := by
  let u := d + 1 + 1
  have hbelow : Stab.muBelow μ 14 ≤ 14 * (u * u * 128 + u) := by
    unfold Stab.muBelow
    calc ∑ l ∈ Finset.range 14, μ l
        ≤ ∑ _l ∈ Finset.range 14, (u * u * 128 + u) :=
          Finset.sum_le_sum fun l hl => by
            have h := hmu_le l (Finset.mem_range.1 hl)
            by_cases h0 : l = 0 ∨ l = 13
            · simpa [u, h0] using h
            · simp only [h0, ↓reduceIte, add_zero] at h
              exact h.trans (Nat.le_add_right _ _)
      _ = 14 * (u * u * 128 + u) := by simp
  have hmax : (Finset.range 14).sup μ ≤ u * u * 128 + u :=
    Finset.sup_le fun l hl => by
      have h := hmu_le l (Finset.mem_range.1 hl)
      by_cases h0 : l = 0 ∨ l = 13
      · simpa [u, h0] using h
      · simp only [h0, ↓reduceIte, add_zero] at h
        exact h.trans (Nat.le_add_right _ _)
  have hbar : Stab.muBar 14 μ ≤ (u * u * 128 + u) + Nat.clog 2 (16 * 14 * (1 + 14 * (u * u * 128 + u))) := by
    unfold Stab.muBar
    have hlog : Nat.clog 2 (16 * 14 * (1 + Stab.muBelow μ 14)) ≤
        Nat.clog 2 (16 * 14 * (1 + 14 * (u * u * 128 + u))) :=
      Nat.clog_mono_right 2 (by omega)
    omega
  have hwid : Stab.widths 14 μ 1 1 ≤ (u * u * 128 + 1) ^ 12 * (u * u * 128 + u + 1) := by
    unfold Stab.widths
    have hsplit : Finset.Ico 1 14 = insert 13 (Finset.Ico 1 13) := by decide
    rw [hsplit, Finset.prod_insert (by decide : (13 : ℕ) ∉ Finset.Ico 1 13), mul_comm]
    have h12 : ∏ l ∈ Finset.Ico 1 13, (μ l + 1) ≤ (u * u * 128 + 1) ^ 12 := by
      calc ∏ l ∈ Finset.Ico 1 13, (μ l + 1)
          ≤ ∏ _l ∈ Finset.Ico 1 13, (u * u * 128 + 1) :=
            Finset.prod_le_prod fun l hl => by
              have hl1 : 1 ≤ l := (Finset.mem_Ico.1 hl).1
              have hl13 : l < 13 := (Finset.mem_Ico.1 hl).2
              have hne : ¬ (l = 0 ∨ l = 13) := by omega
              have := hmu_le l (by omega)
              simp only [hne, ↓reduceIte, add_zero] at this
              exact Nat.add_le_add_right this 1
        _ = (u * u * 128 + 1) ^ 12 := by simp
    have h13 : μ 13 + 1 ≤ u * u * 128 + u + 1 := by
      have := hmu_le 13 (by omega)
      simp only [or_true, ↓reduceIte] at this
      exact Nat.add_le_add_right this 1
    exact Nat.mul_le_mul h12 h13
  have hcop : Stab.copies 14 μ 1 ≤
      ((u * u * 128 + u) + Nat.clog 2 (16 * 14 * (1 + 14 * (u * u * 128 + u)))) * 14 *
        (1 + 14 * (u * u * 128 + u)) * ((u * u * 128 + 1) ^ 12 * (u * u * 128 + u + 1)) := by
    unfold Stab.copies
    gcongr
  have hd_cases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · simp only [↓reduceIte]
    have hclog : Nat.clog 2 (16 * 14 * (1 + 14 * (4 * 4 * 128 + 4))) ≤ 24 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
    have h1 : ((4 * 4 * 128 + 4) + Nat.clog 2 (16 * 14 * (1 + 14 * (4 * 4 * 128 + 4)))) * 14 *
        (1 + 14 * (4 * 4 * 128 + 4)) < 2 ^ 30 := by
      have : ((4 * 4 * 128 + 4) + Nat.clog 2 (16 * 14 * (1 + 14 * (4 * 4 * 128 + 4)))) ≤ 2076 := by omega
      nlinarith
    have h2 : (4 * 4 * 128 + 1) ^ 12 * (4 * 4 * 128 + 4 + 1) ≤ 2 ^ 144 := by norm_num
    calc Stab.copies 14 μ 1
        ≤ _ := hcop
      _ < 2 ^ 30 * 2 ^ 144 := Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)
      _ = 2 ^ 174 := by norm_num
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    have hclog : Nat.clog 2 (16 * 14 * (1 + 14 * (5 * 5 * 128 + 5))) ≤ 24 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
    have h1 : ((5 * 5 * 128 + 5) + Nat.clog 2 (16 * 14 * (1 + 14 * (5 * 5 * 128 + 5)))) * 14 *
        (1 + 14 * (5 * 5 * 128 + 5)) < 2 ^ 31 := by
      have : ((5 * 5 * 128 + 5) + Nat.clog 2 (16 * 14 * (1 + 14 * (5 * 5 * 128 + 5)))) ≤ 3229 := by omega
      nlinarith
    have h2 : (5 * 5 * 128 + 1) ^ 12 * (5 * 5 * 128 + 5 + 1) ≤ 2 ^ 153 := by norm_num
    calc Stab.copies 14 μ 1
        ≤ _ := hcop
      _ < 2 ^ 31 * 2 ^ 153 := Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)
      _ = 2 ^ 184 := by norm_num
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    have hclog : Nat.clog 2 (16 * 14 * (1 + 14 * (6 * 6 * 128 + 6))) ≤ 25 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
    have h1 : ((6 * 6 * 128 + 6) + Nat.clog 2 (16 * 14 * (1 + 14 * (6 * 6 * 128 + 6)))) * 14 *
        (1 + 14 * (6 * 6 * 128 + 6)) < 2 ^ 32 := by
      have : ((6 * 6 * 128 + 6) + Nat.clog 2 (16 * 14 * (1 + 14 * (6 * 6 * 128 + 6)))) ≤ 4639 := by omega
      nlinarith
    have h2 : (6 * 6 * 128 + 1) ^ 12 * (6 * 6 * 128 + 6 + 1) ≤ 2 ^ 159 := by norm_num
    calc Stab.copies 14 μ 1
        ≤ _ := hcop
      _ < 2 ^ 32 * 2 ^ 159 := Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)
      _ = 2 ^ 191 := by norm_num

/-- Lift map from `MLKEMUnitaryGroup (d + 1 + 1) 256 15` to `ModCoord (d + 1) 1 256` matrices,
used identically across `mlkem_unitary_partTwo_hyps`, `hpost_poly`, and
`mlkem_unitary_stage2_splitting_ctrial` so `isDefEq` never unfolds `Negacyclic.coefficients`. -/
noncomputable def unitaryLiftM1 (d : ℕ) (g : MLKEMUnitaryGroup (d + 1 + 1) 256 15) :
    Matrix (ModCoord (d + 1) 1 256) (ModCoord (d + 1) 1 256) ℚ :=
  (3329 : ℤ) • negacyclicBlockMatrixHom (d + 1) 1 (liftScaled2p15 (g.1.1 - 1))

set_option maxRecDepth 4096 in
/-- Pure probability/algebraic bridge (`hprob`) from `Stab.FindsGenerators` on
`MLKEMUnitaryGroup (d + 1 + 1) 256 15` to the `Pair.splitting_circuit` hypotheses
(`AllIn`, `Generates` with prob `≥ 3/4`, and length `≤ muBelow μ 14`). -/
private theorem mlkem_unitary_partTwo_hyps
    {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (A₁ : Matrix (Fin 1) (Fin d) (NegacyclicMod 256 3329))
    (t₁ : Fin 1 → NegacyclicMod 256 3329)
    {n_U : ℕ} (e_U : MLKEMUnitaryGroup (d + 1 + 1) 256 15 ≃ F2.V n_U)
    {μ : ℕ → ℕ} (hcopies_lt : Stab.copies 14 μ 1 < (if d = 2 then 2 ^ 174 else if d = 3 then 2 ^ 184 else 2 ^ 191))
    {K_stab : PMF (List (F2.V n_U))}
    (hfind : FindsGenerators e_U K_stab
      (((mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A₁ t₁)).toValid).setup.barHom.range.comap
        (mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix A₁ t₁)))
      (muBelow μ 14)
      (1 / 16 + Stab.copies 14 μ 1 * (eps₁ (1 * 256 + (d + 1) * 256) (mlkemKannanGenQuery A₁ t₁).Rsq + Stab.stepError true 1))) :
    let q₁ := mlkemKannanGenQuery A₁ t₁
    let K := K_stab.map fun L => q₁.partTwo (L.map fun b => unitaryLiftM1 d (e_U.symm b))
    (∀ l ∈ K.support, Pair.AllIn l (Pair.OrthQ q₁.S q₁.L (Pair.endStr q₁.Ω)
      ((2 : ℤ) • Pair.rr q₁.L q₁.N (Pair.endStr q₁.Ω)))) ∧
    3 / 4 ≤ K.prob {l | Pair.Generates l (Pair.OrthQ q₁.S q₁.L (Pair.endStr q₁.Ω)
      ((2 : ℤ) • Pair.rr q₁.L q₁.N (Pair.endStr q₁.Ω)))} ∧
    ∀ l ∈ K.support, l.length ≤ muBelow μ 14 := by
  intro q₁ K
  have hvSplit : q₁.ValidSplit :=
    mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A₁ t₁)
  have hv : q₁.Valid := hvSplit.toValid
  let ι : MLKEMUnitaryGroup (d + 1 + 1) 256 15 →* q₁.Γ :=
    mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix A₁ t₁)
  have hle : hv.setup.barHom.range ≤ ι.range :=
    barHom_range_le_mlkemUnitaryToGam_range (by omega) (by omega) (mlkemAugMatrix A₁ t₁)
  have hΩ_single : (Pair.endStr q₁.Ω).Single := by
    change (Pair.endStr (mlkemEndStrList (d + 1) 1)).Single
    rw [endStr_mlkemEndStrList (d + 1) 1]
    intro s hs
    simp only [Eight.mulStr, List.mem_ofFn] at hs
    obtain ⟨k, rfl⟩ := hs
    exact Finset.card_singleton _
  have herr : (1 / 16 : ℝ) + (Stab.copies 14 μ 1 : ℝ) *
      (eps₁ (1 * 256 + (d + 1) * 256) q₁.Rsq + Stab.stepError true 1) ≤ 3 / 16 := by
    have hstep0 : Stab.stepError true 1 = 0 := by simp [Stab.stepError]
    rw [hstep0, add_zero]
    have hhalf_le : Stab.copies 14 μ 1 / 2 + 1 ≤ 2 ^ 190 := by
      have hlt1 : Stab.copies 14 μ 1 < 2 * 2 ^ 190 := by
        have hlt2 : (if d = 2 then 2 ^ 174 else if d = 3 then 2 ^ 184 else 2 ^ 191) ≤ 2 * 2 ^ 190 := by
          split_ifs <;> norm_num
        exact lt_of_lt_of_le hcopies_lt hlt2
      exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul two_pos).2 (by simpa [mul_comm] using hlt1))
    have hmul := prepCount_mul_eps1_le_one_sixteenth (r := 1 * 256 + (d + 1) * 256)
      (by omega) hv.params.one_le_R hhalf_le
    have heps_nonneg : (0 : ℝ) ≤ eps₁ (1 * 256 + (d + 1) * 256) q₁.Rsq := by
      have hpos : (0 : ℚ) ≤ eps₁ (1 * 256 + (d + 1) * 256) q₁.Rsq := by
        unfold eps₁; positivity
      exact_mod_cast hpos
    have h2x : (Stab.copies 14 μ 1 : ℝ) * (eps₁ (1 * 256 + (d + 1) * 256) q₁.Rsq : ℝ) ≤
        2 * (((Stab.copies 14 μ 1 / 2 + 1 : ℕ) : ℝ) *
          (eps₁ (1 * 256 + (d + 1) * 256) q₁.Rsq : ℝ)) := by
      have hnat : (Stab.copies 14 μ 1 : ℝ) ≤ 2 * ((Stab.copies 14 μ 1 / 2 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : Stab.copies 14 μ 1 ≤ 2 * (Stab.copies 14 μ 1 / 2 + 1))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hnat heps_nonneg
    linarith
  have hfind8 : FindsGenerators e_U K_stab (hv.setup.barHom.range.comap ι) (muBelow μ 14) (3 / 16 : ℝ) :=
    hfind.mono le_rfl herr
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨L, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hl
    exact hv.allIn_partTwo _
  · rw [PMF.pr_map]
    refine (show (3 / 4 : ℝ) ≤ 1 - 3 / 16 by norm_num).trans (hfind8.2.trans (PMF.pr_mono _ fun L hL => ?_))
    have hX_mem : ∀ X ∈ L.map (fun b => unitaryLiftM1 d (e_U.symm b)), X ∈ q₁.term 0 := by
      intro X hX
      rw [List.mem_map] at hX
      rcases hX with ⟨b, -, rfl⟩
      exact unitary_lift_mem_term0 (by omega) (by omega) (mlkemAugMatrix A₁ t₁) (e_U.symm b)
    have hgen_map : Subgroup.closure {g | g ∈ L.map e_U.symm} = hv.setup.barHom.range.comap ι := by
      convert hL.2 using 2
      ext g
      simp only [Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨b, hb, rfl⟩; simpa using hb
      · intro hg; exact ⟨e_U g, hg, e_U.symm_apply_apply g⟩
    have hpush : Subgroup.closure {γ | γ ∈ (L.map fun b => unitaryLiftM1 d (e_U.symm b)).map
        (Gam.of q₁.L q₁.M (q₁.term 0))} = hv.setup.barHom.range := by
      have hset : {γ | γ ∈ (L.map fun b => unitaryLiftM1 d (e_U.symm b)).map
          (Gam.of q₁.L q₁.M (q₁.term 0))} =
          ι '' {g | g ∈ L.map e_U.symm} := by
        ext γ
        change γ ∈ (L.map fun b => unitaryLiftM1 d (e_U.symm b)).map (Gam.of q₁.L q₁.M (q₁.term 0)) ↔
          γ ∈ ι '' {g | g ∈ L.map e_U.symm}
        rw [List.mem_map]
        constructor
        · rintro ⟨X, hX, rfl⟩
          rw [List.mem_map] at hX
          rcases hX with ⟨b, hb, rfl⟩
          exact ⟨e_U.symm b, List.mem_map.2 ⟨b, hb, rfl⟩, rfl⟩
        · rintro ⟨g, hg, rfl⟩
          change g ∈ L.map e_U.symm at hg
          rw [List.mem_map] at hg
          rcases hg with ⟨b, hb, rfl⟩
          exact ⟨unitaryLiftM1 d (e_U.symm b), List.mem_map.2 ⟨b, hb, rfl⟩, rfl⟩
      rw [hset]
      exact comap_generators_pushforward ι hle hgen_map
    exact (genQuery_partTwo_splitAll hvSplit hΩ_single hX_mem hpush).2.1
  · intro l hl
    obtain ⟨L, hL, rfl⟩ := (PMF.mem_support_map_iff ..).1 hl
    have hlenL := hfind8.1 L hL
    have hlen_part : (q₁.partTwo (L.map fun b => unitaryLiftM1 d (e_U.symm b))).length ≤ L.length := by
      simp only [GenQuery.partTwo, Pair.isometries, Pair.candidates]
      exact (List.length_filter_le _ _).trans (by simp)
    exact hlen_part.trans hlenL

attribute [local irreducible] unitaryLiftM1 mlkemPublicGenQuery in
set_option maxRecDepth 4096 in
/-- **Real Stage-2 Unitary Stabilizer Sieve + Stage-3 Splitting `CTrial` & `hprob` Link**:
Given:
- Any `QCtx` `Q` parameterizing subsampled single-row ML-KEM-512/768/1024 public keys `(A₁ j, t₁ j)`
  (`2 ≤ d ≤ 4`, `u = d + 2 ∈ {4, 5, 6}`, `n = 256, q = 3329`),
- `P01`'s ambient `Stab.Source` (`Pair.Prepare` + `U_G`) on `q₁ j := mlkemKannanGenQuery (A₁ j) (t₁ j)`,
- A `Stab.Computable` encoding `e_U : MLKEMUnitaryGroup (d + 1 + 1) 256 15 ≃ F2.V n_U` of the
  central unitary subgroup series `Γ` (`Stab.IsSeries 14 μ Γ φ`, `Stab.Case true 1 14 Γ`),
- `Poly`-computability of the embedding `ι` (`mlkemUnitaryToGam`) and the post-processing
  `partTwo ∘ map (lift ∘ e_U.symm)`,

composes `source_pullback` → `Stab.sieve_circuit` (`ℓ = 14, c = true, d_stab = 1`, with
`Stab.copies 14 μ 1 < 2^174 / 2^184 / 2^190`) → `CTrial.map` (`lift` + `q₁.partTwo`) →
`Pair.splitting_circuit` into a **single uniform `P01` `CTrial`** with:
1. Exact `prepName` call count `≤ Stab.copies 14 μ 1 < 2^174 / 2^184 / 2^190`,
2. Exact quantum output law `(R_split j).HasLaw K'`,
3. Unconditional `Pair.Splits (q₁ j).S (q₁ j).L (q₁ j).N (Pair.endStr (q₁ j).Ω) (K'.map spans)`
   (success probability `≥ 7 / 8 > 2 / 3`, discharging the `hprob` link to
   `mlkemKannan_subsampled_m1_unitary_splits`). -/
theorem mlkem_unitary_stage2_splitting_ctrial [Extra.Had]
    {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    {Q : QCtx} (hQ : Q.Fine)
    (A₁ : Q.all.ι → Matrix (Fin 1) (Fin d) (NegacyclicMod 256 3329))
    (t₁ : Q.all.ι → Fin 1 → NegacyclicMod 256 3329)
    {n_G : Q.par.ι → ℕ}
    {e_G : ∀ j, (mlkemKannanGenQuery (A₁ j) (t₁ j)).Γ ≃ F2.V (n_G (Q.π j))}
    {Λ : Q.all.ι → Type} [∀ j, Enc (Λ j)] [∀ j, Enc.Injective (Λ j)]
    {U_G : ∀ j, Action (F2.V (n_G (Q.π j))) (Λ j)}
    {prep : ∀ j, Staged Unit (Λ j)}
    (src_G : Stab.Source Q e_G U_G prep
      (fun j => ((mlkemPublicGenQuery_validSplit (by omega) (by omega)
        (mlkemAugMatrix (A₁ j) (t₁ j))).toValid).setup.barHom.range)
      (fun j => eps₁ (1 * 256 + (d + 1) * 256) (mlkemKannanGenQuery (A₁ j) (t₁ j)).Rsq))
    {n_U : ℕ} (e_U : MLKEMUnitaryGroup (d + 1 + 1) 256 15 ≃ F2.V n_U)
    {μ : ℕ → ℕ} {Γ : ℕ → Subgroup (MLKEMUnitaryGroup (d + 1 + 1) 256 15)}
    {φ : ∀ l, F2.V (μ l) → MLKEMUnitaryGroup (d + 1 + 1) 256 15}
    (hser : Stab.IsSeries 14 μ Γ φ)
    (hcase : Stab.Case true 1 14 Γ)
    (hmu_pos : ∀ l < 14, 1 ≤ μ l)
    (hmu_le : ∀ l < 14, μ l ≤ (d + 1 + 1) * (d + 1 + 1) * 128 + (if l = 0 ∨ l = 13 then d + 1 + 1 else 0))
    (hcomp : Stab.Computable Q (n := fun _ => n_U) (G := fun _ => MLKEMUnitaryGroup (d + 1 + 1) 256 15)
      (fun _ => e_U) (fun _ => 14) (μ := fun _ => μ) (fun _ => φ))
    (hι_poly : Poly (Q.on fun _ => F2.V n_U) fun p =>
      e_G p.1 (mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix (A₁ p.1) (t₁ p.1)) (e_U.symm p.2.1)))
    (hS_poly : Poly Q.all fun j => (mlkemKannanGenQuery (A₁ j) (t₁ j)).S)
    (hL_bd : PBd Q.all fun j => leafCount (mlkemKannanGenQuery (A₁ j) (t₁ j)).L)
    (hb_poly : Poly Q.all fun j => (mlkemKannanGenQuery (A₁ j) (t₁ j)).b)
    (hpost_poly : Poly (Q.on fun _ => List (F2.V n_U))
      fun p => (mlkemKannanGenQuery (A₁ p.1) (t₁ p.1)).partTwo
        (p.2.1.map fun b => unitaryLiftM1 d (e_U.symm b))) :
    let q₁ j := mlkemKannanGenQuery (A₁ j) (t₁ j)
    let ι j : MLKEMUnitaryGroup (d + 1 + 1) 256 15 →* (q₁ j).Γ :=
      mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix (A₁ j) (t₁ j))
    let U_K j : Action (F2.V n_U) (Λ j) := fun k => U_G j (e_G j (ι j (e_U.symm k)))
    let R_stab : Q.all.ι → Trial (List (F2.V n_U)) :=
      fun j => (Stab.Strings.of e_U).stabilizer 14 (fun l z => e_U (φ l z)) true 1 (U_K j) (prep j)
    let R_part j := ((R_stab j).map fun L => (q₁ j).partTwo (L.map fun b => unitaryLiftM1 d (e_U.symm b))).keeping
    let R_split j := Pair.splittingTrial (muBelow μ 14) (q₁ j).L (R_part j)
    Stab.copies 14 μ 1 < (if d = 2 then 2 ^ 174 else if d = 3 then 2 ^ 184 else 2 ^ 191) ∧
    (∀ j, (R_stab j).circuit.count prepName ≤ Stab.copies 14 μ 1) ∧
    CTrial Q (fun _ => Stab.copies 14 μ 1) (fun _ => 0) R_split ∧
    ∀ j, ∃ K', (R_split j).HasLaw K' ∧
      Pair.Splits (q₁ j).S (q₁ j).L (q₁ j).N (Pair.endStr (q₁ j).Ω) (K'.map spans) := by
  intro q₁ ι U_K R_stab R_part R_split
  -- Step 1: Bound `Stab.copies 14 μ 1` using `mlkem_unitary_m1_copies_lt`
  have hcopies_lt : Stab.copies 14 μ 1 < (if d = 2 then 2 ^ 174 else if d = 3 then 2 ^ 184 else 2 ^ 191) :=
    mlkem_unitary_m1_copies_lt hd2 hd4 hmu_le
  -- Step 2: Pull back `src_G` along `ι` and run `Stab.sieve_circuit` (REAL Stage 2!)
  have src_K := source_pullback (n_K := fun _ => n_U)
    (K := fun _ => MLKEMUnitaryGroup (d + 1 + 1) 256 15)
    (e_K := fun _ => e_U) src_G ι hcomp.coded.len hι_poly
  obtain ⟨hcount, hctrial_stab, hout_stab⟩ :=
    Stab.sieve_circuit (c := fun _ => true) (d := fun _ => 1) hQ hcomp
      (Poly.const true) (Poly.const (UnaryNumber.mk 1)) (fun _ => le_rfl) (fun _ => hmu_pos)
      src_K (fun _ => hser) (fun _ => hcase)
  -- Step 3: Map `R_stab` through `lift` and `q₁.partTwo` (`CTrial.map`)
  have hctrial_part : CTrial Q (fun _ => Stab.copies 14 μ 1) (fun _ => 0) R_part :=
    CTrial.map (f := fun j L => (q₁ j).partTwo (L.map fun b => unitaryLiftM1 d (e_U.symm b)))
      hctrial_stab (hpost_poly.le (Ctx.Le.refl.ext.cut Poly.var fun _ => trivial))
  -- Step 4: Run `Pair.splitting_circuit` (REAL Stage 3!) and discharge `Pair.Splits` (`hprob`)
  have hΩ_single : ∀ j, (Pair.endStr (q₁ j).Ω).Single := fun j => by
    unfold q₁ mlkemKannanGenQuery mlkemPublicGenQuery
    change (Pair.endStr (mlkemEndStrList (d + 1) 1)).Single
    rw [endStr_mlkemEndStrList (d + 1) 1]
    intro s hs
    simp only [Eight.mulStr, List.mem_ofFn] at hs
    obtain ⟨k, rfl⟩ := hs
    exact Finset.card_singleton _
  have hout_part : ∀ j, ∃ K, (R_part j).HasLaw K ∧
      (∀ l ∈ K.support, Pair.AllIn l (Pair.OrthQ (q₁ j).S (q₁ j).L (Pair.endStr (q₁ j).Ω)
        ((2 : ℤ) • Pair.rr (q₁ j).L (q₁ j).N (Pair.endStr (q₁ j).Ω)))) ∧
      3 / 4 ≤ K.prob {l | Pair.Generates l (Pair.OrthQ (q₁ j).S (q₁ j).L (Pair.endStr (q₁ j).Ω)
        ((2 : ℤ) • Pair.rr (q₁ j).L (q₁ j).N (Pair.endStr (q₁ j).Ω)))} ∧
      ∀ l ∈ K.support, l.length ≤ muBelow μ 14 := fun j => by
    obtain ⟨K_stab, hlaw_stab, hfind⟩ := hout_stab j
    exact ⟨_, (hlaw_stab.map _).keeping,
      mlkem_unitary_partTwo_hyps hd2 hd4 (A₁ j) (t₁ j) e_U hcopies_lt hfind⟩
  obtain ⟨hctrial_split, hout_split⟩ :=
    Pair.splitting_circuit (r := fun _ => 1 * 256 + (d + 1) * 256)
      (b := fun j => (q₁ j).b)
      hctrial_part (Poly.const (UnaryNumber.mk (muBelow μ 14))) hS_poly hL_bd hb_poly
      (fun j => ((mlkemPublicGenQuery_validSplit (by omega) (by omega)
        (mlkemAugMatrix (A₁ j) (t₁ j))).toValid).basis)
      (fun j => ((mlkemPublicGenQuery_validSplit (by omega) (by omega)
        (mlkemAugMatrix (A₁ j) (t₁ j))).toValid).pair)
      hΩ_single hout_part
  exact ⟨hcopies_lt, hcount, hctrial_split, hout_split⟩

end QL.MLKEMn256
