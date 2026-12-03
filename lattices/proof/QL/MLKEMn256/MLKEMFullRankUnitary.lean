/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMUnitaryClosedCTrial
public import QL.MLKEMn256.DecodingLink
public import QL.Quantum.Staged.Long.CTrial

/-!
# Full-Rank (`m = d`, `u = 2d + 1`) Closed Unitary `CTrial` + Bad-Key Fraction (`≤ 1/16`) + `Splits → s`

Resolves the subsampling margin issue for ML-KEM-1024 (`m = 1` fails `MLWE.SmallRate` at `q = 3329`)
by running the 14-layer 1-bit unitary stabilizer + Stage-3 splitting `CTrial` on the **full** `d × d`
ML-KEM public key `(A, t)` (`m = d`, `u = 2 * d + 1 ∈ {5, 7, 9}`), where:

1. **Item 2 (Bad-Key Fraction `≤ 1/16`)**: Already proved unconditionally for ALL THREE FIPS 203
   parameter sets (`ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024`) at literal `n = 256, q = 3329` via
   `mlkem3329_bad_key_fraction_512 / 768 / 1024` (zero thin margin for ML-KEM-1024).
2. **Item 3 (`Splits → s` Composed with the Real Unitary `CTrial`)**:
   - `mlkem_fullrank_copies_lt`: `Stab.copies 14 μ 1 < 2^184` (`d = 2`), `< 2^199` (`d = 3`),
     `< 2^212` (`d = 4`) — all strictly `< 2^256`.
   - `mlkem_fullrank_unitary_closed_ctrial`: Zero-hypothesis closed Stage-2 unitary stabilizer +
     Stage-3 splitting `CTrial` on the full `d × d` public key `(A, t)`, with
     `(R_stab j).circuit.count prepName ≤ Stab.copies 14 μ 1 < 2^184 / 2^199 / 2^212` and
     unconditional `Pair.Splits` on every full public key `(A, t)`.
   - `mlkem_fullrank_unitary_recovers_secret_all_three`: Composes the closed full-rank unitary
     `CTrial` with `mlkem3329_bad_key_fraction_512 / 768 / 1024` and
     `mlkemKannan_secret_mem_and_recovers` across all three FIPS 203 ML-KEM parameter sets.
-/

public section

namespace QL.MLKEMn256

open QL QL.Pair QL.Adjoint QL.Stab QL.Four QL.MLWE QL.Minimal QL.Minimal.MLKEMLike QL.KEM
open scoped Pointwise

/-! ## 1. Sharp `P * eps₁ ≤ 1/16` Bound for `P ≤ 2^256` and Full-Rank `Stab.copies` Bounds -/

/-- For `r ≥ 1024` and `1 ≤ Rsq`, `szMax r Rsq ≥ (2^40)^20 = 2^800`, so any `P ≤ 2^256`
satisfies `P * eps₁ r Rsq ≤ 1/16`. -/
theorem prepCount_mul_eps1_le_one_sixteenth_256 {r P : ℕ} {Rsq : ℚ}
    (hr : 1024 ≤ r) (hR : 1 ≤ Rsq) (hP : P ≤ 2 ^ 256) :
    (P : ℝ) * (eps₁ r Rsq : ℝ) ≤ 1 / 16 := by
  have hr1 : 1 ≤ r := by omega
  have hsz_pos : (0 : ℝ) < (szMax r Rsq : ℝ) := by exact_mod_cast szMax_pos hr1 hR
  have hdd : 9 ≤ dd r Rsq := nine_le_dd hr1 hR
  have hbase : (2 ^ 40 : ℕ) ≤ 24 * dd r Rsq * r ^ 4 := by
    have h1 : (2 ^ 10 : ℕ) ≤ r := by omega
    have h2 : (2 ^ 40 : ℕ) ≤ r ^ 4 := by
      calc (2 ^ 40 : ℕ) = (2 ^ 10) ^ 4 := by norm_num
        _ ≤ r ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : 1 ≤ 24 * dd r Rsq := by omega
    nlinarith
  have hexp : 20 ≤ kap Rsq + 2 * lam r Rsq + 20 := by omega
  have hsz_ge : 2 ^ 256 ≤ szMax r Rsq := by
    unfold szMax
    have hpow : 2 ^ 256 ≤ (2 ^ 40) ^ 20 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    calc (2 ^ 256 : ℕ) ≤ (2 ^ 40) ^ 20 := hpow
      _ ≤ (24 * dd r Rsq * r ^ 4) ^ 20 := Nat.pow_le_pow_left hbase 20
      _ ≤ (24 * dd r Rsq * r ^ 4) ^ (kap Rsq + 2 * lam r Rsq + 20) :=
        Nat.pow_le_pow_right (by omega) hexp
  have hP_le : (P : ℝ) ≤ (szMax r Rsq : ℝ) := by exact_mod_cast hP.trans hsz_ge
  have heps : (eps₁ r Rsq : ℝ) = 1 / (16 * (szMax r Rsq : ℝ)) := by
    simp [eps₁, div_eq_mul_inv]
  rw [heps]
  have h16 : (0 : ℝ) < 16 * (szMax r Rsq : ℝ) := by positivity
  rw [mul_one_div, div_le_div_iff₀ h16 (by norm_num : (0 : ℝ) < 16)]
  linarith

/-- Sharp upper bound on `Stab.copies 14 μ 1` for full-rank (`m = d`, `u = 2*d + 1 ∈ {5, 7, 9}`)
ML-KEM-512 / 768 / 1024:
- `d = 2` (`u = 5`, `D_U = 3205`): `Stab.copies 14 μ 1 < 2^184`
- `d = 3` (`u = 7`, `D_U = 6279`): `Stab.copies 14 μ 1 < 2^199`
- `d = 4` (`u = 9`, `D_U = 10377`): `Stab.copies 14 μ 1 < 2^212` -/
theorem mlkem_fullrank_copies_lt {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4) {μ : ℕ → ℕ}
    (hmu_le : ∀ l < 14, μ l ≤ (2 * d + 1) * (2 * d + 1) * 128 +
      (if l = 0 ∨ l = 13 then 2 * d + 1 else 0)) :
    Stab.copies 14 μ 1 < (if d = 2 then 2 ^ 184 else if d = 3 then 2 ^ 199 else 2 ^ 212) := by
  let u := 2 * d + 1
  let B := u * u * 128 + u
  let M := u * u * 128
  have hB_le : ∀ l < 14, μ l ≤ B := fun l hl => by
    have h := hmu_le l hl
    dsimp only [B, u]
    split_ifs at h <;> omega
  have hmax : Finset.sup (Finset.range 14) μ ≤ B :=
    Finset.sup_le fun l hl => hB_le l (Finset.mem_range.1 hl)
  have hmu_sum : ∑ l ∈ Finset.range 14, μ l ≤ 14 * B := by
    calc ∑ l ∈ Finset.range 14, μ l
        ≤ ∑ _ ∈ Finset.range 14, B := Finset.sum_le_sum fun l hl => hB_le l (Finset.mem_range.1 hl)
      _ = 14 * B := by simp
  have hprod : ∏ l ∈ Finset.Ico 1 14, (μ l + 1) ≤ (M + 1) ^ 12 * (B + 1) := by
    have hsplit : Finset.Ico 1 14 = insert 13 (Finset.Ico 1 13) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp)]
    have h13 : μ 13 + 1 ≤ B + 1 := Nat.add_le_add_right (hB_le 13 (by omega)) 1
    have hmid : ∏ l ∈ Finset.Ico 1 13, (μ l + 1) ≤ (M + 1) ^ 12 := by
      calc ∏ l ∈ Finset.Ico 1 13, (μ l + 1)
          ≤ ∏ _ ∈ Finset.Ico 1 13, (M + 1) := Finset.prod_le_prod' fun l hl => by
            simp only [Finset.mem_Ico] at hl
            have h := hmu_le l (by omega)
            have h0 : l ≠ 0 := by omega
            have h13' : l ≠ 13 := by omega
            simp only [h0, h13', or_self, ↓reduceIte, add_zero] at h
            exact Nat.add_le_add_right h 1
        _ = (M + 1) ^ 12 := by simp
    calc (μ 13 + 1) * ∏ l ∈ Finset.Ico 1 13, (μ l + 1)
        ≤ (B + 1) * (M + 1) ^ 12 := Nat.mul_le_mul h13 hmid
      _ = (M + 1) ^ 12 * (B + 1) := mul_comm _ _
  have hcop : Stab.copies 14 μ 1 ≤
      (B + Nat.clog 2 (16 * 14 * (1 + 14 * B))) * 14 * (1 + 14 * B) * ((M + 1) ^ 12 * (B + 1)) := by
    unfold Stab.copies Stab.widths Stab.muBelow
    have hclog : Nat.clog 2 (16 * 14 * (1 + ∑ l ∈ Finset.range 14, μ l)) ≤
        Nat.clog 2 (16 * 14 * (1 + 14 * B)) :=
      Nat.clog_mono_right 2 (Nat.mul_le_mul_left _ (Nat.add_le_add_left hmu_sum 1))
    have h1 : (Finset.sup (Finset.range 14) μ +
        Nat.clog 2 (16 * 14 * (1 + ∑ l ∈ Finset.range 14, μ l))) * 14 *
        (1 + ∑ l ∈ Finset.range 14, μ l) ≤
        (B + Nat.clog 2 (16 * 14 * (1 + 14 * B))) * 14 * (1 + 14 * B) :=
      Nat.mul_le_mul
        (Nat.mul_le_mul_right 14 (Nat.add_le_add hmax hclog))
        (Nat.add_le_add_left hmu_sum 1)
    exact Nat.mul_le_mul h1 hprod
  have hd_cases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · simp only [↓reduceIte]
    have hclog : Nat.clog 2 (16 * 14 * (1 + 14 * (5 * 5 * 128 + 5))) ≤ 24 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
    have h1 : ((5 * 5 * 128 + 5) + Nat.clog 2 (16 * 14 * (1 + 14 * (5 * 5 * 128 + 5)))) * 14 *
        (1 + 14 * (5 * 5 * 128 + 5)) < 2 ^ 31 := by
      have : (5 * 5 * 128 + 5) + Nat.clog 2 (16 * 14 * (1 + 14 * (5 * 5 * 128 + 5))) ≤ 3229 := by omega
      nlinarith
    have h2 : (5 * 5 * 128 + 1) ^ 12 * (5 * 5 * 128 + 5 + 1) ≤ 2 ^ 153 := by norm_num
    exact (hcop.trans_lt (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))).trans_eq
      ((pow_add 2 31 153).symm.trans (congrArg (2 ^ ·) (by decide)))
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    have hclog : Nat.clog 2 (16 * 14 * (1 + 14 * (7 * 7 * 128 + 7))) ≤ 25 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
    have h1 : ((7 * 7 * 128 + 7) + Nat.clog 2 (16 * 14 * (1 + 14 * (7 * 7 * 128 + 7)))) * 14 *
        (1 + 14 * (7 * 7 * 128 + 7)) < 2 ^ 33 := by
      have : (7 * 7 * 128 + 7) + Nat.clog 2 (16 * 14 * (1 + 14 * (7 * 7 * 128 + 7))) ≤ 6304 := by omega
      nlinarith
    have h2 : (7 * 7 * 128 + 1) ^ 12 * (7 * 7 * 128 + 7 + 1) ≤ 2 ^ 166 := by norm_num
    exact (hcop.trans_lt (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))).trans_eq
      ((pow_add 2 33 166).symm.trans (congrArg (2 ^ ·) (by decide)))
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    have hclog : Nat.clog 2 (16 * 14 * (1 + 14 * (9 * 9 * 128 + 9))) ≤ 26 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
    have h1 : ((9 * 9 * 128 + 9) + Nat.clog 2 (16 * 14 * (1 + 14 * (9 * 9 * 128 + 9)))) * 14 *
        (1 + 14 * (9 * 9 * 128 + 9)) < 2 ^ 35 := by
      have : (9 * 9 * 128 + 9) + Nat.clog 2 (16 * 14 * (1 + 14 * (9 * 9 * 128 + 9))) ≤ 10403 := by omega
      nlinarith
    have h2 : (9 * 9 * 128 + 1) ^ 12 * (9 * 9 * 128 + 9 + 1) ≤ 2 ^ 177 := by norm_num
    exact (hcop.trans_lt (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))).trans_eq
      ((pow_add 2 35 177).symm.trans (congrArg (2 ^ ·) (by decide)))

/-! ## 2. Full-Rank (`m = d`) Public-Key Context & Closed Unitary `CTrial` -/

/-- Full `d × d` ML-KEM public key `(A, t)` at `n = 256, q = 3329`. -/
abbrev MLKEMFullKey (d : ℕ) : Type :=
  Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329) × (Fin d → NegacyclicMod 256 3329)

/-- Parameterized `QCtx` for full `d × d` ML-KEM keys `(A, t)` at fixed rank `d`. -/
@[expose, reducible] noncomputable def mlkemFullQCtx (d β : ℕ) : QCtx :=
  (QCtx.of (mlkemParCtx β)).reg (fun _ => MLKEMFullKey d)

/-- Uniform upper bound on `leafCount (mlkemKannanGenQuery k.1 k.2)` over all `k : MLKEMFullKey d`. -/
noncomputable def mlkemFullMaxBits (d : ℕ) : ℕ :=
  Finset.univ.sup (fun k : MLKEMFullKey d => leafCount (mlkemKannanGenQuery k.1 k.2)) + 1

/-- `mlkemFullQCtx d (mlkemFullMaxBits d)` is `QCtx.Fine`. -/
theorem mlkemFullQCtx_fine (d : ℕ) : (mlkemFullQCtx d (mlkemFullMaxBits d)).Fine := by
  have hbound : PolyU (mlkemParCtx (mlkemFullMaxBits d)) (fun _ => mlkemFullMaxBits d) :=
    polyU_const _
  have hpar_fine : (QCtx.of (mlkemParCtx (mlkemFullMaxBits d))).Fine :=
    QCtx.Fine.of hbound ((PBd.const 1).of_le fun _ => by simp [BinaryTree.size])
  have hsmall : Small (mlkemParCtx (mlkemFullMaxBits d)) (fun _ => MLKEMFullKey d) (fun _ _ => True) := by
    refine ⟨fun _ => Finset.univ.sup (fun k : MLKEMFullKey d => leafCount k) + 1,
      PBd.const _, fun _ k _ => ?_⟩
    exact (Finset.le_sup (f := fun k : MLKEMFullKey d => leafCount k) (Finset.mem_univ k)).trans
      (Nat.le_succ _)
  exact hpar_fine.ext hsmall

/-- The `GenPar` of `mlkemKannanGenQuery A t` depends only on `d` (constant across all full keys). -/
noncomputable def mlkemFullGenPar (d : ℕ) : GenPar :=
  (mlkemKannanGenQuery (0 : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (0 : Fin d → NegacyclicMod 256 3329)).par

theorem mlkemKannanGenQuery_full_par_eq (d : ℕ)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329) :
    (mlkemKannanGenQuery A t).par = mlkemFullGenPar d := by
  unfold mlkemFullGenPar mlkemKannanGenQuery Pair.GenQuery.par mlkemPublicGenQuery
  rfl

/-- Lift map from `MLKEMUnitaryGroup (2 * d + 1) 256 15` to `ModCoord (d + 1) d 256` matrices. -/
noncomputable def unitaryLiftFull (d : ℕ) (g : MLKEMUnitaryGroup (d + 1 + d) 256 15) :
    Matrix (ModCoord (d + 1) d 256) (ModCoord (d + 1) d 256) ℚ :=
  (3329 : ℤ) • negacyclicBlockMatrixHom (d + 1) d (liftScaled2p15 (g.1.1 - 1))

theorem mlkemKannanGenQuery_Ω_eq {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329) :
    (mlkemKannanGenQuery A t).Ω = mlkemEndStrList (d + 1) d := by
  simp only [mlkemKannanGenQuery, mlkemPublicGenQuery]

theorem mlkemKannanGenQuery_term0_eq {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329) :
    (mlkemKannanGenQuery A t).term 0 =
      (2 : ℤ) • Pair.rr (mlkemKannanGenQuery A t).L (mlkemKannanGenQuery A t).N
        (Pair.endStr (mlkemKannanGenQuery A t).Ω) := by
  simp only [mlkemKannanGenQuery, mlkemPublicGenQuery, Pair.GenQuery.term]
  rfl

attribute [local irreducible] mlkemPublicGenQuery

set_option synthInstance.maxHeartbeats 80000 in
set_option maxRecDepth 4096 in
/-- `Pair.GenFamily` for the full `d × d` ML-KEM public keys `(A, t)` at `n = 256, q = 3329`. -/
theorem mlkem_full_genFamily {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4) :
    GenFamily (Q := mlkemFullQCtx d (mlkemFullMaxBits d))
      (r := fun _ => d * 256 + (d + 1) * 256)
      (fun _ => mlkemFullMaxBits d)
      (fun _ => mlkemFullGenPar d)
      (fun j => mlkemKannanGenQuery j.2.1.1 j.2.1.2) := by
  have hvar : Poly (mlkemFullQCtx d (mlkemFullMaxBits d)).all (fun j => j.2.1) := Poly.var
  refine ⟨mlkemFullQCtx_fine d, polyU_const _, polyU_const _, Poly.const _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact ((mlkemPublicGenQuery_validSplit (by omega) (by omega)
      (mlkemAugMatrix (0 : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
        (0 : Fin d → NegacyclicMod 256 3329))).toValid).params
  · have hS := poly_of_fintype hvar fun k => (mlkemKannanGenQuery k.1 k.2).S
    have hb := poly_of_fintype hvar fun k => (mlkemKannanGenQuery k.1 k.2).b
    have hb' := poly_of_fintype hvar fun k => (mlkemKannanGenQuery k.1 k.2).b'
    have hΩ := poly_of_fintype hvar fun k => (mlkemKannanGenQuery k.1 k.2).Ω
    have hv := poly_of_fintype hvar fun k => (mlkemKannanGenQuery k.1 k.2).v
    have hv' := poly_of_fintype hvar fun k => (mlkemKannanGenQuery k.1 k.2).v'
    have h5 := hv.mk hv'
    have h4 := @Poly.mk _ _ _ (fun _ => inferInstance) (fun _ => instEncProd) _ _ hΩ h5
    have h3 := @Poly.mk _ _ _ (fun _ => inferInstance) (fun _ => @instEncProd _ _ inferInstance instEncProd) _ _ hb' h4
    have h2 := @Poly.mk _ _ _ (fun _ => inferInstance)
      (fun _ => @instEncProd _ _ inferInstance (@instEncProd _ _ inferInstance instEncProd)) _ _ hb h3
    exact @Poly.mk _ _ _ (fun _ => inferInstance)
      (fun _ => @instEncProd _ _ inferInstance
        (@instEncProd _ _ inferInstance (@instEncProd _ _ inferInstance instEncProd))) _ _ hS h2
  · exact poly_of_fintype hvar fun k => (mlkemKannanGenQuery k.1 k.2).L
  · exact poly_of_fintype hvar fun k => (mlkemKannanGenQuery k.1 k.2).N
  · exact poly_of_fintype hvar fun k => (mlkemKannanGenQuery k.1 k.2).chain
  · intro j
    have hon : (mlkemFullGenPar d).on (mlkemKannanGenQuery j.2.1.1 j.2.1.2) =
        mlkemKannanGenQuery j.2.1.1 j.2.1.2 := by
      rw [← mlkemKannanGenQuery_full_par_eq d j.2.1.1 j.2.1.2]
    rw [hon]
    exact (mlkemPublicGenQuery_validSplit (by omega) (by omega)
      (mlkemAugMatrix j.2.1.1 j.2.1.2)).toValid
  · intro j
    have hon : (mlkemFullGenPar d).on (mlkemKannanGenQuery j.2.1.1 j.2.1.2) =
        mlkemKannanGenQuery j.2.1.1 j.2.1.2 := by
      rw [← mlkemKannanGenQuery_full_par_eq d j.2.1.1 j.2.1.2]
    rw [hon]
    have hbits := (mlkemKannanGenQuery j.2.1.1 j.2.1.2).bits_leafCount
    have hle : leafCount (mlkemKannanGenQuery j.2.1.1 j.2.1.2) ≤ mlkemFullMaxBits d :=
      (Finset.le_sup (f := fun k : MLKEMFullKey d => leafCount (mlkemKannanGenQuery k.1 k.2))
        (Finset.mem_univ j.2.1)).trans (Nat.le_succ _)
    exact ⟨hbits.r_le.trans hle, hbits.R₁sq.trans hle, hbits.Rsq.trans hle, hbits.data.trans hle⟩

set_option maxRecDepth 4096 in
/-- Pure probability/algebraic bridge (`hprob`) at full rank `m = d` (`u = 2 * d + 1`) from
`Stab.FindsGenerators` to `Pair.splitting_circuit`'s hypotheses. -/
private theorem mlkem_full_partTwo_hyps
    {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329)
    {n_U : ℕ} (e_U : MLKEMUnitaryGroup (d + 1 + d) 256 15 ≃ F2.V n_U)
    {μ : ℕ → ℕ} (hcopies_lt : Stab.copies 14 μ 1 < (if d = 2 then 2 ^ 184 else if d = 3 then 2 ^ 199 else 2 ^ 212))
    {K_stab : PMF (List (F2.V n_U))}
    (hfind : FindsGenerators e_U K_stab
      (((mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A t)).toValid).setup.barHom.range.comap
        (mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix A t)))
      (muBelow μ 14)
      (1 / 16 + Stab.copies 14 μ 1 * (eps₁ (d * 256 + (d + 1) * 256) (mlkemKannanGenQuery A t).Rsq + Stab.stepError true 1))) :
    let q := mlkemKannanGenQuery A t
    let K := K_stab.map fun L => q.partTwo (L.map fun b => unitaryLiftFull d (e_U.symm b))
    (∀ l ∈ K.support, Pair.AllIn l (Pair.OrthQ q.S q.L (Pair.endStr q.Ω) (q.term 0))) ∧
    3 / 4 ≤ K.prob {l | Pair.Generates l (Pair.OrthQ q.S q.L (Pair.endStr q.Ω) (q.term 0))} ∧
    ∀ l ∈ K.support, l.length ≤ muBelow μ 14 := by
  intro q K
  have hvSplit : q.ValidSplit :=
    mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A t)
  have hv : q.Valid := hvSplit.toValid
  let ι : MLKEMUnitaryGroup (d + 1 + d) 256 15 →* q.Γ :=
    mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix A t)
  have hle : hv.setup.barHom.range ≤ ι.range :=
    barHom_range_le_mlkemUnitaryToGam_range (by omega) (by omega) (mlkemAugMatrix A t)
  have hΩ_single : (Pair.endStr q.Ω).Single := by
    rw [mlkemKannanGenQuery_Ω_eq A t, endStr_mlkemEndStrList (d + 1) d]
    intro s hs
    simp only [Eight.mulStr, List.mem_ofFn] at hs
    obtain ⟨k, rfl⟩ := hs
    exact Finset.card_singleton _
  have herr : (1 / 16 : ℝ) + (Stab.copies 14 μ 1 : ℝ) *
      (eps₁ (d * 256 + (d + 1) * 256) q.Rsq + Stab.stepError true 1) ≤ 3 / 16 := by
    have hstep0 : Stab.stepError true 1 = 0 := by simp [Stab.stepError]
    rw [hstep0, add_zero]
    have hP_le : Stab.copies 14 μ 1 ≤ 2 ^ 256 := by
      have hlt2 : (if d = 2 then 2 ^ 184 else if d = 3 then 2 ^ 199 else 2 ^ 212) ≤ 2 ^ 256 := by
        split_ifs <;> exact Nat.pow_le_pow_right (by omega) (by omega)
      exact (le_of_lt hcopies_lt).trans hlt2
    have hmul := prepCount_mul_eps1_le_one_sixteenth_256 (r := d * 256 + (d + 1) * 256)
      (by omega) hv.params.one_le_R hP_le
    linarith
  have hfind8 : FindsGenerators e_U K_stab (hv.setup.barHom.range.comap ι) (muBelow μ 14) (3 / 16 : ℝ) :=
    hfind.mono le_rfl herr
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨L, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hl
    exact hv.allIn_partTwo _
  · rw [PMF.pr_map]
    refine (show (3 / 4 : ℝ) ≤ 1 - 3 / 16 by norm_num).trans (hfind8.2.trans (PMF.pr_mono _ fun L hL => ?_))
    have hX_mem : ∀ X ∈ L.map (fun b => unitaryLiftFull d (e_U.symm b)), X ∈ q.term 0 := by
      intro X hX
      rw [List.mem_map] at hX
      rcases hX with ⟨b, -, rfl⟩
      exact unitary_lift_mem_term0 (by omega) (by omega) (mlkemAugMatrix A t) (e_U.symm b)
    have hgen_map : Subgroup.closure {g | g ∈ L.map e_U.symm} = hv.setup.barHom.range.comap ι := by
      convert hL.2 using 2
      ext g
      simp only [Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨b, hb, rfl⟩; simpa using hb
      · intro hg; exact ⟨e_U g, hg, e_U.symm_apply_apply g⟩
    have hpush : Subgroup.closure {γ | γ ∈ (L.map fun b => unitaryLiftFull d (e_U.symm b)).map
        (Gam.of q.L q.M (q.term 0))} = hv.setup.barHom.range := by
      have hset : {γ | γ ∈ (L.map fun b => unitaryLiftFull d (e_U.symm b)).map
          (Gam.of q.L q.M (q.term 0))} =
          ι '' {g | g ∈ L.map e_U.symm} := by
        ext γ
        change γ ∈ (L.map fun b => unitaryLiftFull d (e_U.symm b)).map (Gam.of q.L q.M (q.term 0)) ↔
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
          exact ⟨unitaryLiftFull d (e_U.symm b), List.mem_map.2 ⟨b, hb, rfl⟩, rfl⟩
      rw [hset]
      exact comap_generators_pushforward ι hle hgen_map
    exact (genQuery_partTwo_splitAll hvSplit hΩ_single hX_mem hpush).2.1
  · intro l hl
    obtain ⟨L, hL, rfl⟩ := (PMF.mem_support_map_iff ..).1 hl
    have hlenL := hfind8.1 L hL
    have hlen_part : (q.partTwo (L.map fun b => unitaryLiftFull d (e_U.symm b))).length ≤ L.length := by
      simp only [GenQuery.partTwo, Pair.isometries, Pair.candidates]
      exact (List.length_filter_le _ _).trans (by simp)
    exact hlen_part.trans hlenL

attribute [local irreducible] unitaryLiftFull in
set_option maxRecDepth 4096 in
private theorem mlkem_full_stage2_splitting_ctrial [Extra.Had]
    {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    {Q : QCtx} (hQ : Q.Fine)
    (A : Q.all.ι → Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Q.all.ι → Fin d → NegacyclicMod 256 3329)
    {n_G n_U : Q.par.ι → ℕ}
    {e_G : ∀ j, (mlkemKannanGenQuery (A j) (t j)).Γ ≃ F2.V (n_G (Q.π j))}
    {e_U : ∀ j, MLKEMUnitaryGroup (d + 1 + d) 256 15 ≃ F2.V (n_U (Q.π j))}
    {Λ : Q.all.ι → Type} [∀ j, Enc (Λ j)] [∀ j, Enc.Injective (Λ j)]
    {U_G : ∀ j, Action (F2.V (n_G (Q.π j))) (Λ j)}
    {prep : ∀ j, Staged Unit (Λ j)}
    (src_G : Stab.Source Q e_G U_G prep
      (fun j => ((mlkemPublicGenQuery_validSplit (by omega) (by omega)
        (mlkemAugMatrix (A j) (t j))).toValid).setup.barHom.range)
      (fun j => eps₁ (d * 256 + (d + 1) * 256) (mlkemKannanGenQuery (A j) (t j)).Rsq))
    {μ : ℕ → ℕ}
    {φ : ∀ j l, F2.V (μ l) → MLKEMUnitaryGroup (d + 1 + d) 256 15}
    {Γ : ∀ j, ℕ → Subgroup (MLKEMUnitaryGroup (d + 1 + d) 256 15)}
    (hcomp : Stab.Computable Q e_U (fun _ => 14) (μ := fun _ => μ) φ)
    (hmu_pos : ∀ l < 14, 1 ≤ μ l)
    (hmu_le : ∀ l < 14, μ l ≤ (2 * d + 1) * (2 * d + 1) * 128 +
      (if l = 0 ∨ l = 13 then 2 * d + 1 else 0))
    (hser : ∀ j, Stab.IsSeries 14 μ (Γ j) (φ j))
    (hcase : ∀ j, Stab.Case true 1 14 (Γ j))
    (hι_poly : Poly (Q.on fun j => F2.V (n_U (Q.π j))) fun p =>
      e_G p.1 (mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix (A p.1) (t p.1))
        ((e_U p.1).symm p.2.1)))
    (hS_poly : Poly Q.all fun j => (mlkemKannanGenQuery (A j) (t j)).S)
    (hL_bd : PBd Q.all fun j => leafCount (mlkemKannanGenQuery (A j) (t j)).L)
    (hb_poly : Poly Q.all fun j => (mlkemKannanGenQuery (A j) (t j)).b)
    (hpost_poly : Poly (Q.on fun j => List (F2.V (n_U (Q.π j)))) fun p =>
      (mlkemKannanGenQuery (A p.1) (t p.1)).partTwo
        (p.2.1.map fun b => unitaryLiftFull d ((e_U p.1).symm b))) :
    let q (j : Q.all.ι) := mlkemKannanGenQuery (A j) (t j)
    let U_K (j : Q.all.ι) : Action (F2.V (n_U (Q.π j))) (Λ j) :=
      fun k => U_G j (e_G j (mlkemUnitaryToGam (by omega) (by omega)
        (mlkemAugMatrix (A j) (t j)) ((e_U j).symm k)))
    let R_stab (j : Q.all.ι) : Trial (List (F2.V (n_U (Q.π j)))) :=
      (Stab.Strings.of (e_U j)).stabilizer 14 (fun l z => e_U j (φ j l z)) true 1 (U_K j) (prep j)
    let R_part (j : Q.all.ι) :=
      ((R_stab j).map fun L => (q j).partTwo (L.map fun b => unitaryLiftFull d ((e_U j).symm b))).keeping
    let R_split (j : Q.all.ι) := Pair.splittingTrial (muBelow μ 14) (q j).L (R_part j)
    Stab.copies 14 μ 1 < (if d = 2 then 2 ^ 184 else if d = 3 then 2 ^ 199 else 2 ^ 212) ∧
    (∀ j, (R_stab j).circuit.count prepName ≤ Stab.copies 14 μ 1) ∧
    CTrial Q (fun _ => Stab.copies 14 μ 1) (fun _ => 0) R_split ∧
    ∀ j, ∃ K', (R_split j).HasLaw K' ∧
      Pair.Splits (q j).S (q j).L (q j).N (Pair.endStr (q j).Ω) (K'.map spans) := by
  intro q U_K R_stab R_part R_split
  have hcopies_lt : Stab.copies 14 μ 1 <
      (if d = 2 then 2 ^ 184 else if d = 3 then 2 ^ 199 else 2 ^ 212) :=
    mlkem_fullrank_copies_lt hd2 hd4 hmu_le
  have hsrc_U := source_pullback (e_K := e_U) src_G
    (fun j => mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix (A j) (t j)))
    hcomp.coded.len hι_poly
  obtain ⟨hcount, hct_stab, hlaw_stab⟩ :=
    Stab.sieve_circuit (c := fun _ => true) (d := fun _ => 1) hQ hcomp
      (Poly.const true) (Poly.const (UnaryNumber.mk 1)) (fun _ => le_rfl) (fun _ => hmu_pos)
      hsrc_U hser hcase
  have hct_part : CTrial Q (fun _ => Stab.copies 14 μ 1) (fun _ => 0) R_part :=
    CTrial.map (f := fun j L => (q j).partTwo (L.map fun b => unitaryLiftFull d ((e_U j).symm b)))
      hct_stab (hpost_poly.le (Ctx.Le.refl.ext.cut Poly.var fun _ => trivial))
  have hΩ_single : ∀ j, (Pair.endStr (q j).Ω).Single := fun j => by
    rw [mlkemKannanGenQuery_Ω_eq (A j) (t j), endStr_mlkemEndStrList (d + 1) d]
    intro s hs
    simp only [Eight.mulStr, List.mem_ofFn] at hs
    obtain ⟨k, rfl⟩ := hs
    exact Finset.card_singleton _
  have hout_part : ∀ j, ∃ K, (R_part j).HasLaw K ∧
      (∀ l ∈ K.support, Pair.AllIn l (Pair.OrthQ (q j).S (q j).L (Pair.endStr (q j).Ω)
        ((2 : ℤ) • Pair.rr (q j).L (q j).N (Pair.endStr (q j).Ω)))) ∧
      3 / 4 ≤ K.prob {l | Pair.Generates l (Pair.OrthQ (q j).S (q j).L (Pair.endStr (q j).Ω)
        ((2 : ℤ) • Pair.rr (q j).L (q j).N (Pair.endStr (q j).Ω)))} ∧
      ∀ l ∈ K.support, l.length ≤ muBelow μ 14 := fun j => by
    obtain ⟨K_stab, hlaw_stab, hfind⟩ := hlaw_stab j
    have hhyps := mlkem_full_partTwo_hyps hd2 hd4 (A j) (t j) (e_U j) hcopies_lt hfind
    exact ⟨_, (hlaw_stab.map _).keeping, by simpa [mlkemKannanGenQuery_term0_eq (A j) (t j)] using hhyps⟩
  obtain ⟨hct_split, hout_split⟩ :=
    Pair.splitting_circuit (r := fun _ => d * 256 + (d + 1) * 256)
      (b := fun j => (q j).b)
      hct_part (Poly.const (UnaryNumber.mk (muBelow μ 14))) hS_poly hL_bd hb_poly
      (fun j => ((mlkemPublicGenQuery_validSplit (by omega) (by omega)
        (mlkemAugMatrix (A j) (t j))).toValid).basis)
      (fun j => ((mlkemPublicGenQuery_validSplit (by omega) (by omega)
        (mlkemAugMatrix (A j) (t j))).toValid).pair)
      hΩ_single hout_part
  exact ⟨hcopies_lt, hcount, hct_split, hout_split⟩

attribute [local irreducible] unitaryLiftFull in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- **Full-Rank (`m = d`, `u = 2 * d + 1`) Closed Stage-2 Unitary Stabilizer + Stage-3 Splitting `CTrial`**:
Zero-hypothesis closed `CTrial` on the full `d × d` ML-KEM public key `(A, t)` for all three
FIPS 203 ranks `d ∈ {2, 3, 4}` (`n = 256, q = 3329`):
- `Stab.copies 14 μ 1 < 2^184 / 2^199 / 2^212` (all `< 2^256`),
- `(R_stab j).circuit.count prepName ≤ Stab.copies 14 μ 1`,
- `CTrial Q (fun _ => Stab.copies 14 μ 1) (fun _ => 0) R_split`,
- Exact quantum output law `(R_split j).HasLaw K'` with unconditional `Pair.Splits` on every `(A, t)`. -/
theorem mlkem_fullrank_unitary_closed_ctrial [Extra.Had]
    {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4) :
    let Q := mlkemFullQCtx d (mlkemFullMaxBits d)
    let q (j : Q.all.ι) := mlkemKannanGenQuery j.2.1.1 j.2.1.2
    ∃ (n_U : ℕ) (e_U : MLKEMUnitaryGroup (d + 1 + d) 256 15 ≃ F2.V n_U)
      (μ : ℕ → ℕ) (φ : ∀ l, F2.V (μ l) → MLKEMUnitaryGroup (d + 1 + d) 256 15)
      (Λ : Q.all.ι → Type) (_ : ∀ j, Enc (Λ j))
      (U_K : ∀ j, Action (F2.V n_U) (Λ j)) (prep : ∀ j, Staged Unit (Λ j)),
      let R_stab (j : Q.all.ι) : Trial (List (F2.V n_U)) :=
        (Stab.Strings.of e_U).stabilizer 14 (fun l z => e_U (φ l z)) true 1 (U_K j) (prep j)
      let R_part (j : Q.all.ι) :=
        ((R_stab j).map fun L => (q j).partTwo (L.map fun b => unitaryLiftFull d (e_U.symm b))).keeping
      let R_split (j : Q.all.ι) := Pair.splittingTrial (muBelow μ 14) (q j).L (R_part j)
      Stab.copies 14 μ 1 < (if d = 2 then 2 ^ 184 else if d = 3 then 2 ^ 199 else 2 ^ 212) ∧
      (∀ j, (R_stab j).circuit.count prepName ≤ Stab.copies 14 μ 1) ∧
      CTrial Q (fun _ => Stab.copies 14 μ 1) (fun _ => 0) R_split ∧
      ∀ j, ∃ K', (R_split j).HasLaw K' ∧
        Pair.Splits (q j).S (q j).L (q j).N (Pair.endStr (q j).Ω) (K'.map spans) := by
  intro Q q
  have hu : d + 1 + d = 2 * d + 1 := by ring
  have hfam := mlkem_full_genFamily hd2 hd4
  have hvar_all : Poly Q.all (fun j => j.2.1) := Poly.var
  let nG : ℕ := kap (mlkemFullGenPar d).Rsq * (mlkemFullGenPar d).D - (mlkemFullGenPar d).D₂
  have hx : Poly Q.all (fun j => ((mlkemFullGenPar d).on (q j)).x) :=
    poly_of_fintype (β := Fin (mlkemFullGenPar d).D → Matrix (ModCoord (d + 1) d 256) (ModCoord (d + 1) d 256) ℚ)
      hvar_all fun k => ((mlkemFullGenPar d).on (mlkemKannanGenQuery k.1 k.2)).x
  have hε : Poly Q.all (fun j => ((mlkemFullGenPar d).on (q j)).ε) :=
    poly_of_fintype (β := Fin (mlkemFullGenPar d).D → ℕ)
      hvar_all fun k => ((mlkemFullGenPar d).on (mlkemKannanGenQuery k.1 k.2)).ε
  have hlow := GenQuery.low_x hfam.query hfam.valid
  have hcoded_G : Stab.Coded Q (n := fun _ => nG)
      (fun j => (hfam.valid j).setup.code (hfam.valid j).adapted (hfam.valid j).n_eq) := by
    refine Stab.Coded.of hfam.fine.ok (polyU_const nG) ?_ ?_
    · have hpair : Poly (Q.on fun _ => F2.V nG × F2.V nG) (fun p => (p.1.2.1, p.2.1)) :=
        hvar_all.weaken.mk Poly.var
      exact poly_of_fintype (β := F2.V nG) hpair fun kab : MLKEMFullKey d × (F2.V nG × F2.V nG) =>
        let v := hfam.valid ⟨(), kab.1, trivial⟩
        let e : ((mlkemFullGenPar d).on (mlkemKannanGenQuery kab.1.1 kab.1.2)).Γ ≃ F2.V nG :=
          v.setup.code v.adapted v.n_eq
        e (e.symm kab.2.1 * e.symm kab.2.2)
    · have hpair : Poly (Q.on fun _ => F2.V nG) (fun p => (p.1.2.1, p.2.1)) :=
        hvar_all.weaken.mk Poly.var
      exact poly_of_fintype (β := F2.V nG) hpair fun ka : MLKEMFullKey d × F2.V nG =>
        let v := hfam.valid ⟨(), ka.1, trivial⟩
        let e : ((mlkemFullGenPar d).on (mlkemKannanGenQuery ka.1.1 ka.1.2)).Γ ≃ F2.V nG :=
          v.setup.code v.adapted v.n_eq
        e (e.symm ka.2)⁻¹
  have hsrc_G := hfam.source hfam.bases
    (D := fun _ => (mlkemFullGenPar d).D)
    (n := fun _ => nG)
    (x := fun j => ((mlkemFullGenPar d).on (q j)).x)
    (ε := fun j => ((mlkemFullGenPar d).on (q j)).ε)
    (fun j => (hfam.valid j).setup) (fun j => (hfam.valid j).adapted) (fun j => (hfam.valid j).n_eq)
    (GenPar.polyU_D hfam.par).bd hx hε hlow hcoded_G
  -- Unitary series for `u = d + 1 + d = 2 * d + 1`
  have : NeZero (2 * 128) := ⟨by norm_num⟩
  obtain ⟨μ, φ, ⟨hμ0_pos, hμ0_le⟩, hμ_mid, hμ13, hser, _, hcase⟩ :=
    mlkemUnitarySeries_exists (d + 1 + d) 128 15 (by omega) (by omega) (by omega)
  have hmu_pos : ∀ l < 14, 1 ≤ μ l := fun l hl => by
    by_cases h0 : l = 0
    · simpa [h0] using hμ0_pos
    · by_cases h13 : l = 13
      · rw [h13, hμ13]; omega
      · rw [hμ_mid l (by omega) (by omega)]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hmu_le : ∀ l < 14, μ l ≤ (2 * d + 1) * (2 * d + 1) * 128 +
      (if l = 0 ∨ l = 13 then 2 * d + 1 else 0) := fun l hl => by
    by_cases h0 : l = 0
    · simpa [h0, hu] using hμ0_le
    · by_cases h13 : l = 13
      · simp [h13, hμ13, hu]
      · simp [h0, h13, hμ_mid l (by omega) (by omega), hu]
  have hcopies_lt := mlkem_fullrank_copies_lt hd2 hd4 hmu_le
  obtain ⟨n_U, _, ⟨e_U⟩⟩ := mlkemUnitary_exists_encoding (d + 1 + d) (by omega)
  have hcomp : Stab.Computable Q (n := fun _ => n_U) (G := fun _ => MLKEMUnitaryGroup (d + 1 + d) 256 15)
      (fun _ => e_U) (fun _ => 14) (μ := fun _ => μ)
      (fun _ => (φ : ∀ l, F2.V (μ l) → MLKEMUnitaryGroup (d + 1 + d) 256 15)) := by
    have hcoded : Stab.Coded Q (n := fun _ => n_U) (fun _ => e_U) := by
      refine Stab.Coded.of hfam.fine.ok (polyU_const n_U) ?_ ?_
      · exact poly_of_fintype Poly.var fun ab : F2.V n_U × F2.V n_U =>
          e_U (e_U.symm ab.1 * e_U.symm ab.2)
      · exact poly_of_fintype Poly.var fun a : F2.V n_U => e_U (e_U.symm a)⁻¹
    have hmu : PolyU (Q.round (fun _ => 14)).par fun p => μ p.2.1.n := by
      let vals : List UnaryNumber := List.ofFn fun l : Fin 14 => UnaryNumber.mk (μ l.1)
      refine ((Poly.const vals).list_getD (PolyU.toPoly Poly.var) (Poly.const (UnaryNumber.mk 0))).congr fun p => ?_
      rcases p with ⟨_, ⟨⟨l⟩, hl⟩⟩
      dsimp only at hl ⊢
      interval_cases l <;> rfl
    have hphi : Poly ((Q.round (fun _ => 14)).on fun p => F2.V (μ p.2.1.n))
        fun p => e_U (φ p.1.2.1.n p.2.1) := by
      let Γ₀ := (Q.round (fun _ => 14)).on fun p => F2.V (μ p.2.1.n)
      have hlayer : ∀ (k : ℕ), k ≤ 14 →
          Poly Γ₀ (fun p : Γ₀.ι => if p.1.2.1.n < k then e_U (φ p.1.2.1.n p.2.1) else (0 : F2.V n_U)) := by
        intro k hk
        induction k with
        | zero => refine (Poly.const (0 : F2.V n_U)).congr fun p => by simp
        | succ k ih =>
          have ih' := ih (by omega)
          have hEq : Poly Γ₀ (fun p : Γ₀.ι => p.1.2.1.n = k) :=
            (PolyU.toPoly (Poly.var (Γ := Q.all) (α := fun _ => UnaryNumber) (P := fun _ l => l.n < 14)).weaken).eq
              (Poly.const k)
          have hstep : Poly (Γ₀.sub fun p : Γ₀.ι => p.1.2.1.n = k)
              (fun p => e_U (φ k (cast (by dsimp only; rw [p.2]) p.1.2.1))) := by
            have hvar_k : Poly (Γ₀.sub fun p : Γ₀.ι => p.1.2.1.n = k)
                (fun p => (cast (by dsimp only; rw [p.2]) p.1.2.1 : F2.V (μ k))) := by
              have hv0 : Poly Γ₀ (fun p : Γ₀.ι => p.2.1) := Poly.var
              refine (hv0.le Ctx.Le.refl.sub).of_enc ?_
              intro ⟨⟨⟨_, ⟨⟨l⟩, _⟩⟩, v, _⟩, hl⟩
              dsimp only at hl
              subst hl
              rfl
            exact poly_of_fintype hvar_k fun z => e_U (φ k z)
          have hite := Poly.dite
            (f := fun (p : Γ₀.ι) hp => e_U (φ k (cast (by dsimp only; rw [hp]) p.2.1)))
            (g := fun (p : Γ₀.ι) _ => if p.1.2.1.n < k then e_U (φ p.1.2.1.n p.2.1) else (0 : F2.V n_U))
            hEq hstep (ih'.le (Ctx.Le.refl.sub (R := fun p : Γ₀.ι => ¬ p.1.2.1.n = k)))
          refine hite.congr fun p => ?_
          by_cases hpk : p.1.2.1.n = k
          · simp only [hpk, ↓reduceDIte]
            cases hpk
            simp
          · have hiff : p.1.2.1.n < k + 1 ↔ p.1.2.1.n < k := by omega
            simp [hpk, hiff]
      refine (hlayer 14 le_rfl).congr fun p => ?_
      have hl : p.1.2.1.n < 14 := p.1.2.2
      simp [hl]
    exact ⟨hcoded, polyU_const 14, hmu, hphi⟩
  have hon_eq : ∀ j : Q.all.ι, (mlkemFullGenPar d).on (q j) = q j := fun j => by
    rw [← mlkemKannanGenQuery_full_par_eq d j.2.1.1 j.2.1.2]
  let e_G (j : Q.all.ι) : (q j).Γ ≃ F2.V nG :=
    (Equiv.cast (congrArg GenQuery.Γ (hon_eq j).symm)).trans
      ((hfam.valid j).setup.code (hfam.valid j).adapted (hfam.valid j).n_eq)
  have hsrc_G' : Stab.Source Q (n := fun _ => nG) e_G
      (fun j => ((mlkemFullGenPar d).on (q j)).action (mlkemFullMaxBits d)
        ((mlkemFullGenPar d).on (q j)).bases ((mlkemFullGenPar d).on (q j)).x
        ((mlkemFullGenPar d).on (q j)).ε nG)
      (fun j => ((mlkemFullGenPar d).on (q j)).prep (mlkemFullMaxBits d)
        ((mlkemFullGenPar d).on (q j)).toInput)
      (fun j => ((mlkemPublicGenQuery_validSplit (by omega) (by omega)
        (mlkemAugMatrix j.2.1.1 j.2.1.2)).toValid).setup.barHom.range)
      (fun j => eps₁ (d * 256 + (d + 1) * 256) (q j).Rsq) :=
    { uniform := hsrc_G.uniform
      plain := hsrc_G.plain
      near := fun j => by
        have heq : (mlkemFullGenPar d).on (q j) = q j := hon_eq j
        have hRsq : (mlkemFullGenPar d).Rsq = (q j).Rsq :=
          (congrArg GenPar.Rsq (mlkemKannanGenQuery_full_par_eq d j.2.1.1 j.2.1.2)).symm
        obtain ⟨Λ₀, hFin, hDec, f, Δ, ψ, hact, hstate, hout, hwithin⟩ := hsrc_G.near j
        have hwithin' := hwithin.mono (le_of_eq (congrArg (fun x => (eps₁ (d * 256 + (d + 1) * 256) x : ℝ)) hRsq))
        have hcast : ∀ (q' : GenQuery (d * 256 + (d + 1) * 256) (ModCoord (d + 1) d 256))
            (hq : q' = q j) (v' : q'.Valid) (Δ' : Sieve.Representation q'.Γ Λ₀)
            (e' : q'.Γ ≃ F2.V nG),
            (∀ g, Restricts f f (Δ'.act g)
              (((mlkemFullGenPar d).on (q j)).action (mlkemFullMaxBits d)
                ((mlkemFullGenPar d).on (q j)).bases ((mlkemFullGenPar d).on (q j)).x
                ((mlkemFullGenPar d).on (q j)).ε nG (e' g)).mat) →
            Stab.Within Δ' v'.setup.barHom.range (eps₁ (d * 256 + (d + 1) * 256) (q j).Rsq) ψ →
            ∃ Δ₀ : Sieve.Representation (q j).Γ Λ₀,
              (∀ g, Restricts f f (Δ₀.act g)
                (((mlkemFullGenPar d).on (q j)).action (mlkemFullMaxBits d)
                  ((mlkemFullGenPar d).on (q j)).bases ((mlkemFullGenPar d).on (q j)).x
                  ((mlkemFullGenPar d).on (q j)).ε nG ((Equiv.cast (congrArg GenQuery.Γ hq.symm)).trans e' g)).mat) ∧
              Stab.Within Δ₀
                ((mlkemPublicGenQuery_validSplit (by omega) (by omega)
                  (mlkemAugMatrix j.2.1.1 j.2.1.2)).toValid).setup.barHom.range
                (eps₁ (d * 256 + (d + 1) * 256) (q j).Rsq) ψ := by
          rintro q' rfl v' Δ' e' hact' hw'
          exact ⟨Δ', fun g => by simpa using hact' g, hw'⟩
        obtain ⟨Δ₀, hact₀, hw₀⟩ := hcast _ heq (hfam.valid j) Δ
          ((hfam.valid j).setup.code (hfam.valid j).adapted (hfam.valid j).n_eq) hact hwithin'
        exact ⟨Λ₀, hFin, hDec, f, Δ₀, ψ, hact₀, hstate, hout, hw₀⟩ }
  let ι (j : Q.all.ι) : MLKEMUnitaryGroup (d + 1 + d) 256 15 →* (q j).Γ :=
    mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix j.2.1.1 j.2.1.2)
  have hι_poly : Poly (Q.on fun _ => F2.V n_U) (fun p => e_G p.1 (ι p.1 (e_U.symm p.2.1))) := by
    have hpair : Poly (Q.on fun _ => F2.V n_U) (fun p => (p.1.2.1, p.2.1)) :=
      hvar_all.weaken.mk Poly.var
    exact poly_of_fintype (β := F2.V nG) hpair fun ka : MLKEMFullKey d × F2.V n_U =>
      e_G ⟨(), ka.1, trivial⟩ (ι ⟨(), ka.1, trivial⟩ (e_U.symm ka.2))
  have hpost_poly : Poly (Q.on fun _ => List (F2.V n_U))
      (fun p => (q p.1).partTwo (p.2.1.map fun b => unitaryLiftFull d (e_U.symm b))) := by
    have hsingle : Poly ((Q.on fun _ => List (F2.V n_U)).ext (fun _ => F2.V n_U) fun i x => x ∈ i.2.1)
        fun p => (q p.1.1).partTwo [unitaryLiftFull d (e_U.symm p.2.1)] := by
      have hpair : Poly ((Q.on fun _ => List (F2.V n_U)).ext (fun _ => F2.V n_U) fun i x => x ∈ i.2.1)
          (fun p => (p.1.1.2.1, p.2.1)) :=
        hvar_all.weaken.weaken.mk Poly.var
      exact poly_of_fintype hpair fun kb : MLKEMFullKey d × F2.V n_U =>
        (mlkemKannanGenQuery kb.1.1 kb.1.2).partTwo [unitaryLiftFull d (e_U.symm kb.2)]
    have hflat : Poly (Q.on fun _ => List (F2.V n_U))
        (fun p => (p.2.1.map fun b => (q p.1).partTwo [unitaryLiftFull d (e_U.symm b)]).flatten) :=
      (Poly.list_map Poly.var hsingle).list_flatten
    exact hflat.congr fun p =>
      (partTwo_map_eq_flatten (q p.1) (fun b => unitaryLiftFull d (e_U.symm b)) p.2.1).symm
  have hS_poly : Poly Q.all (fun j => (q j).S) :=
    poly_of_fintype hvar_all fun k => (mlkemKannanGenQuery k.1 k.2).S
  have hL_poly : Poly Q.all (fun j => (q j).L) :=
    poly_of_fintype hvar_all fun k => (mlkemKannanGenQuery k.1 k.2).L
  have hb_poly : Poly Q.all (fun j => (q j).b) :=
    poly_of_fintype hvar_all fun k => (mlkemKannanGenQuery k.1 k.2).b
  obtain ⟨hcop, hcount, hct_split, hlaw⟩ :=
    mlkem_full_stage2_splitting_ctrial hd2 hd4 hfam.fine
      (fun j => j.2.1.1) (fun j => j.2.1.2) hsrc_G' hcomp
      hmu_pos hmu_le
      (fun _ => hser) (fun _ => hcase) hι_poly hS_poly hL_poly.leafCount hb_poly hpost_poly
  exact ⟨n_U, e_U, μ, φ, _, _, _, _, hcop, hcount, hct_split, hlaw⟩

/-! ## 3. End-to-End Composition with Bad-Key Fraction (`≤ 1/16`) & `MLWE.listDecode` (`Items 2 & 3`) -/

private theorem forAllButFraction_mono {f : ℝ} {α : Type} [Fintype α] {P Q : α → Prop}
    (h : ForAllButFraction f P) (imp : ∀ x, P x → Q x) : ForAllButFraction f Q := by
  refine le_trans ?_ h
  exact_mod_cast Nat.card_le_card_of_injective
    (fun x : {x // ¬Q x} => (⟨x.1, fun hp => x.2 (imp x.1 hp)⟩ : {x // ¬P x}))
    (fun _ _ e => Subtype.ext (Subtype.mk.inj e))

/-- **End-to-End Full-Rank Unitary Recovery Composition (Items 2 & 3 Closed Across All Three FIPS 203 ML-KEM Sets)**:
For every `p ∈ {ML-KEM-512, ML-KEM-768, ML-KEM-1024}` at literal `n = 256, q = 3329`:
1. There is a closed Stage-2 unitary stabilizer + Stage-3 splitting `CTrial` `R_split` on the full
   `p.rank × p.rank` public key `(A, t)` whose actual circuit `Pair.Prepare` call count is
   `(R_stab j).circuit.count prepName ≤ Stab.copies 14 μ 1 < 2^184 / 2^199 / 2^212 < 2^256`.
2. On all but at most `1/16` of `key : KeyCoins p 256 3329` (zero thin margin for ML-KEM-1024!):
   - `MLWE.listDecode` deterministically (`Sure filtAns`) returns a short list containing `(s, e)`,
   - `mlkemKannanSecretVec s e ∈ (mlkemKannanGenQuery A t).L` and recovers `s`, AND
   - `(R_split ⟨(), (A, t), trivial⟩)` outputs a law `K'` unconditionally satisfying
     `Pair.Splits (q.S) (q.L) (q.N) (Pair.endStr q.Ω) (K'.map spans)`. -/
theorem mlkem_fullrank_unitary_recovers_secret [Extra.Had]
    (p : Minimal.MLKEMLike.ParameterSet) (hp : p ∈ Minimal.MLKEMLike.parameterSets) :
    haveI : NeZero 3329 := ⟨by decide⟩
    let Q := mlkemFullQCtx p.rank (mlkemFullMaxBits p.rank)
    let q (j : Q.all.ι) := mlkemKannanGenQuery j.2.1.1 j.2.1.2
    ∃ (n_U : ℕ) (e_U : MLKEMUnitaryGroup (p.rank + 1 + p.rank) 256 15 ≃ F2.V n_U)
      (μ : ℕ → ℕ) (φ : ∀ l, F2.V (μ l) → MLKEMUnitaryGroup (p.rank + 1 + p.rank) 256 15)
      (Λ : Q.all.ι → Type) (_ : ∀ j, Enc (Λ j))
      (U_K : ∀ j, Action (F2.V n_U) (Λ j)) (prep : ∀ j, Staged Unit (Λ j))
      (ε : ℚ),
      let R_stab (j : Q.all.ι) : Trial (List (F2.V n_U)) :=
        (Stab.Strings.of e_U).stabilizer 14 (fun l z => e_U (φ l z)) true 1 (U_K j) (prep j)
      let R_part (j : Q.all.ι) :=
        ((R_stab j).map fun L => (q j).partTwo (L.map fun b => unitaryLiftFull p.rank (e_U.symm b))).keeping
      let R_split (j : Q.all.ι) := Pair.splittingTrial (muBelow μ 14) (q j).L (R_part j)
      Stab.copies 14 μ 1 < (if p.rank = 2 then 2 ^ 184 else if p.rank = 3 then 2 ^ 199 else 2 ^ 212) ∧
      (∀ j, (R_stab j).circuit.count prepName ≤ Stab.copies 14 μ 1) ∧
      CTrial Q (fun _ => Stab.copies 14 μ 1) (fun _ => 0) R_split ∧
      ForAllButFraction (1 / 16 : ℝ) fun key : KeyCoins p 256 3329 =>
        let A := matrixOf key.A
        let s := polys key.s
        let e := polys key.e
        let t := MLWE.sample A s e
        let j : Q.all.ι := ⟨(), (A, t), trivial⟩
        (MLWE.listDecode A t 1 (105 / 100) ε).Sure filtAns (MLWE.Contains (105 / 100 : ℚ) (s, e)) ∧
        (p01CoordVec (mlkemKannanSecretVec s e) ∈ (q j).L ∧
          ∀ i : Fin p.rank, -(mlkemKannanSecretVec s e) (Sum.inl i.castSucc) = s i) ∧
        ∃ K', (R_split j).HasLaw K' ∧
          Pair.Splits (q j).S (q j).L (q j).N (Pair.endStr (q j).Ω) (K'.map spans) := by
  have : NeZero 3329 := ⟨by decide⟩
  simp only [Minimal.MLKEMLike.parameterSets, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · obtain ⟨n_U, e_U, μ, φ, Λ, hEnc, U_K, prep, hcop, hcnt, hct, hlaw⟩ :=
      mlkem_fullrank_unitary_closed_ctrial (d := 2) (by decide) (by decide)
    refine ⟨n_U, e_U, μ, φ, Λ, hEnc, U_K, prep, 12 / 25, hcop, hcnt, hct, ?_⟩
    exact forAllButFraction_mono mlkem3329_bad_key_fraction_512 fun key hdec => by
      have hsec := mlkemKannan_secret_mem_and_recovers (matrixOf key.A)
        (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) (polys key.s) (polys key.e) rfl
      exact ⟨hdec, ⟨hsec.2.1, hsec.2.2.1⟩,
        hlaw ⟨(), (matrixOf key.A, MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)), trivial⟩⟩
  · obtain ⟨n_U, e_U, μ, φ, Λ, hEnc, U_K, prep, hcop, hcnt, hct, hlaw⟩ :=
      mlkem_fullrank_unitary_closed_ctrial (d := 3) (by decide) (by decide)
    refine ⟨n_U, e_U, μ, φ, Λ, hEnc, U_K, prep, 3 / 10, hcop, hcnt, hct, ?_⟩
    exact forAllButFraction_mono mlkem3329_bad_key_fraction_768 fun key hdec => by
      have hsec := mlkemKannan_secret_mem_and_recovers (matrixOf key.A)
        (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) (polys key.s) (polys key.e) rfl
      exact ⟨hdec, ⟨hsec.2.1, hsec.2.2.1⟩,
        hlaw ⟨(), (matrixOf key.A, MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)), trivial⟩⟩
  · obtain ⟨n_U, e_U, μ, φ, Λ, hEnc, U_K, prep, hcop, hcnt, hct, hlaw⟩ :=
      mlkem_fullrank_unitary_closed_ctrial (d := 4) (by decide) (by decide)
    refine ⟨n_U, e_U, μ, φ, Λ, hEnc, U_K, prep, 11 / 40, hcop, hcnt, hct, ?_⟩
    exact forAllButFraction_mono mlkem3329_bad_key_fraction_1024 fun key hdec => by
      have hsec := mlkemKannan_secret_mem_and_recovers (matrixOf key.A)
        (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) (polys key.s) (polys key.e) rfl
      exact ⟨hdec, ⟨hsec.2.1, hsec.2.2.1⟩,
        hlaw ⟨(), (matrixOf key.A, MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)), trivial⟩⟩

end QL.MLKEMn256
