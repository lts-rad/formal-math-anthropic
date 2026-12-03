/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.MLKEMUnitaryEmbedding
public import QL.MLKEMn256.KannanSplitRecovery
public import QL.MLKEMn256.DecodingLink
public import QL.P01.Adjoint.Decomposition.Circuit
public import QL.P01.Adjoint.Decomposition.Long
public import QL.P01.Adjoint.Decomposition.Split
public import QL.P01.Adjoint.Decomposition.Staged
import QL.P01.Pair.Prepare.Plain
import QL.Quantum.Built.Prepare.FineOp

/-!
# Closed Unconditional Unitary-Subgroup Key-Recovery Circuit on `mlkemKannanGenQuery A t`

Instantiates `P01`'s concrete `Pair.Prepare` (`CopyInput` + `fineSuperposition` + `Input.move`)
directly on `q := mlkemKannanGenQuery A t` for every ML-KEM-512 / 768 / 1024 public key `(A, t)`
at literal NIST parameters `n = 256, q = 3329`, with ZERO abstract `Prep` / `U_G` hypotheses:

1. **`mlkemKannan_unitary_concrete_recovery`**:
   - Uses `P01`'s actual `Pair.Prepare` circuit (`prep`) and group-action circuit (`U_G`),
     pulled back along the injective homomorphism
     `ι := mlkemUnitaryToGam (mlkemAugMatrix A t) : MLKEMUnitaryGroup (2*d+1) 256 15 →* q.Γ`
     (`mlkemUnitaryToGam_injective`).
   - Recovers generators of `H.comap ι` (where `H = hv.setup.barHom.range` is the exact
     orthogonal-symmetry subgroup of `q.L` in `q.Γ`) via `P01`'s unmodified Theorem 32.16
     circuit `Stab.circuit`, using `Stab.prepCount 14 μ 1` calls to `prep`:
     - **ML-KEM-512 (`d = 2, u = 5`)**: `< 2^166` calls
     - **ML-KEM-768 (`d = 3, u = 7`)**: `< 2^180` calls
     - **ML-KEM-1024 (`d = 4, u = 9`)**: `< 2^190` calls
   - Proves `Stab.prepCount 14 μ 1 * eps₁ r q.Rsq ≤ 1 / 16`, so the total failure probability
     is **at most `1 / 8`** (success probability **`≥ 7 / 8 > 2 / 3`**).
   - Certifies via `orth_mem_mlkemUnitaryToGam_range` that every orthogonal symmetry `W`
     satisfying `star W * W = 1`, `W * star W = 1`, `W - 1 = 2 * Y`, and
     `negacyclicBlockMatrixHom (W - 1) ∈ q.term 0` lies in `ι.range` (so `H.comap ι`
     captures all orthogonal symmetries in `O(q.L, 1; 2 q.ring)`).
2. **`mlkem3329_unitary_recovery_all_three`**:
   Instantiates `mlkemKannan_unitary_concrete_recovery` across all three NIST FIPS 203
   parameter sets (`ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024`).
-/

@[expose] public section

namespace QL.MLKEMn256

open QL QL.Pair QL.Adjoint QL.Stab QL.Sieve
open scoped Pointwise

/-- For `r ≥ 1280` (`d ≥ 2`, `u = 2*d + 1 ≥ 5`, `r = 256 * u`) and `1 ≤ Rsq`, `P01`'s
`szMax r Rsq` exceeds `2^190`, so any `P ≤ 2^190` satisfies `P * eps₁ r Rsq ≤ 1/16`. -/
theorem prepCount_mul_eps1_le_one_sixteenth {r P : ℕ} {Rsq : ℚ}
    (hr : 1024 ≤ r) (hR : 1 ≤ Rsq) (hP : P ≤ 2 ^ 190) :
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
  have hsz_ge : 2 ^ 190 ≤ szMax r Rsq := by
    unfold szMax
    calc (2 ^ 190 : ℕ) ≤ (2 ^ 40) ^ 20 := by norm_num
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

private lemma copyInput_near [Extra.Had] {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι]
    {r : ℕ} {D : Input ι r} {RM : ℝ} {β d ν : ℕ} {aSq R₁Sq ε : ℚ}
    (ci : CopyInput D RM β d ν aSq R₁Sq ε) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      Crypto.Quantum.knorm (ci.state - c • ci.ideal) ≤
        √(8 * r * ν * Real.exp (-d)) + ε := by
  let Γ : Ctx := ⟨Unit, fun _ => enc (), fun _ => 1⟩
  have hQ : (QCtx.of Γ).Ok := .of (.const (UnaryNumber.mk 1)) (.const (enc ()).size)
  have hsup := (superposition_fine (Q := QCtx.of Γ) (rev := False) hQ
    (m := fun _ => r) (aSq := fun _ => aSq) (ε := fun _ => ε / ν)
    (G := fun _ => gramOn D.S.bilin D.e) (sSq := fun _ => aSq * R₁Sq)
    (β := fun _ => copyBits β) (w := fun _ => copyWidth r β ν aSq ε)
    (.const (UnaryNumber.mk r)) (.const aSq) (.const ⌈aSq⌉₊) (.const (ε / ν))
    (.const _) (.const _) (fun _ => ci.kleinData)
    (.const (UnaryNumber.mk (copyBits β))) (.const (UnaryNumber.mk (copyWidth r β ν aSq ε)))
    (fun _ => ci.bits_data) (fun _ => le_max_left ..)).2 ()
  obtain ⟨-, c, hc, hgap⟩ := hsup
  rw [mat_fineSuperposition] at hgap
  exact ci.exists_knorm_sub_le_of_gap hc hgap

private lemma genQuery_prep_witness [Extra.Had]
    {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι]
    (q : GenQuery r ι) (hv : q.Valid) :
    ∃ (n_G : ℕ) (e_G : q.Γ ≃ F2.V n_G)
      (Λ : Type) (_ : Enc Λ) (Λ₀ : Type) (_ : Fintype Λ₀) (_ : DecidableEq Λ₀)
      (f : Λ₀ → Λ) (Δ : Sieve.Representation q.Γ Λ₀) (ψ : Λ₀ → ℂ)
      (U_G : Action (F2.V n_G) Λ) (prep : Staged Unit Λ),
      prep.count prepName = 0 ∧
      (∀ v, (U_G v).count prepName = 0) ∧
      (∀ g, Restricts f f (Δ.act g) (U_G (e_G g)).mat) ∧
      (∀ a, prep.mat (f a) () = ψ a) ∧
      (∀ l ∉ Set.range f, prep.mat l () = 0) ∧
      Stab.Within Δ hv.setup.barHom.range (eps₁ r q.Rsq) ψ := by
  let β := leafCount q
  have hβ : q.Bits β := q.bits_leafCount
  have ci := hv.copyInput hβ
  let e_G : q.Γ ≃ F2.V q.n := hv.setup.code hv.adapted hv.n_eq
  let prep := q.toInput.prep (prepBits β q.Rsq) (dd r q.Rsq) (nu r q.Rsq)
    (aSq r q.Rsq) q.R₁sq (eps₁ r q.Rsq / 2)
  let U_G : Action (F2.V q.n) (CopyReg r (prepBits β q.Rsq) (nu r q.Rsq) (aSq r q.Rsq) (eps₁ r q.Rsq / 2)) :=
    fun v => q.toInput.move q.toInput.held (1 + ofBits (kap q.Rsq) q.x q.ε v)
  have hnear := copyInput_near ci
  have hwithin : Stab.Within (hv.rep hβ (q.term 0)) hv.setup.barHom.range (eps₁ r q.Rsq) ci.state :=
    hv.within hβ hv.setup hnear
  have hprep_rest := ci.restricts_prep
  have hact : ∀ g : q.Γ, Restricts ci.toReg ci.toReg ((hv.rep hβ (q.term 0)).act g) (U_G (e_G g)).mat := by
    intro g
    have hind := hv.setup.induces_ofBits hv.adapted hv.n_eq (e_G.symm_apply_apply g)
    exact ci.restricts_move hind.1 hind.2
  have hplain_prep : prep.count prepName = 0 := Input.count_prep ..
  have hplain_U : ∀ v, (U_G v).count prepName = 0 := fun _ => q.toInput.count_move ..
  have hstate : ∀ a, prep.mat (ci.toReg a) () = ci.state a := fun a => hprep_rest.eq a ()
  have hout : ∀ l ∉ Set.range ci.toReg, prep.mat l () = 0 := fun l hl => hprep_rest.out l () hl
  refine ⟨q.n, e_G, _, inferInstance, _, _, _,
    ci.toReg, hv.rep hβ (q.term 0), ci.state, U_G, prep,
    hplain_prep, hplain_U, hact, ?_, ?_, hwithin⟩
  · exact hstate
  · exact hout

private lemma unitary_prepCount_lt {d P : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (hprep_le : P ≤
      4 * (((d + 1 + d) * (d + 1 + d) * 128 + (d + 1 + d)) +
        Nat.clog 2 (16 * 14 * (1 + 14 * ((d + 1 + d) * (d + 1 + d) * 128 + (d + 1 + d))))) *
        (((d + 1 + d) * (d + 1 + d) * 128 + 1) ^ 12 *
          ((d + 1 + d) * (d + 1 + d) * 128 + (d + 1 + d) + 1))) :
    P < (if d = 2 then 2 ^ 166 else if d = 3 then 2 ^ 180 else 2 ^ 190) := by
  have hcases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp only [↓reduceIte]
    have hclog : Nat.clog 2 (16 * 14 * (1 + 14 * ((2 + 1 + 2) * (2 + 1 + 2) * 128 + (2 + 1 + 2)))) ≤ 24 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
    calc P
        ≤ 4 * (((2 + 1 + 2) * (2 + 1 + 2) * 128 + (2 + 1 + 2)) + 24) *
            (((2 + 1 + 2) * (2 + 1 + 2) * 128 + 1) ^ 12 *
              ((2 + 1 + 2) * (2 + 1 + 2) * 128 + (2 + 1 + 2) + 1)) :=
          hprep_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hclog _)))
      _ < 2 ^ 166 := by norm_num
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    have hclog : Nat.clog 2 (16 * 14 * (1 + 14 * ((3 + 1 + 3) * (3 + 1 + 3) * 128 + (3 + 1 + 3)))) ≤ 25 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
    calc P
        ≤ 4 * (((3 + 1 + 3) * (3 + 1 + 3) * 128 + (3 + 1 + 3)) + 25) *
            (((3 + 1 + 3) * (3 + 1 + 3) * 128 + 1) ^ 12 *
              ((3 + 1 + 3) * (3 + 1 + 3) * 128 + (3 + 1 + 3) + 1)) :=
          hprep_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hclog _)))
      _ < 2 ^ 180 := by norm_num
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    have hclog : Nat.clog 2 (16 * 14 * (1 + 14 * ((4 + 1 + 4) * (4 + 1 + 4) * 128 + (4 + 1 + 4)))) ≤ 26 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
    calc P
        ≤ 4 * (((4 + 1 + 4) * (4 + 1 + 4) * 128 + (4 + 1 + 4)) + 26) *
            (((4 + 1 + 4) * (4 + 1 + 4) * 128 + 1) ^ 12 *
              ((4 + 1 + 4) * (4 + 1 + 4) * 128 + (4 + 1 + 4) + 1)) :=
          hprep_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hclog _)))
      _ < 2 ^ 190 := by norm_num

/-- **Closed Unconditional Unitary-Subgroup Recovery with `P01`'s Concrete `Pair.Prepare` Circuit**:
For every ML-KEM-512 / 768 / 1024 public key `(A, t)` (`d ∈ {2, 3, 4}`, `u = 2 * d + 1`) at
literal `n = 256, q = 3329`:
- Instantiates `P01`'s actual `Pair.Prepare` circuit (`prep`) and group-action circuit (`U_G`)
  on `q := mlkemKannanGenQuery A t`, with ZERO abstract `Prep` / `U_G` hypotheses;
- Pulls back along the injective embedding `ι := mlkemUnitaryToGam (mlkemAugMatrix A t)`;
- Recovers generators of `H.comap ι` (where `H = hv.setup.barHom.range`) via `P01`'s exact
  unmodified Theorem 32.16 stabilizer circuit using `Stab.prepCount 14 μ 1` calls to `prep`
  (`< 2^166` for ML-KEM-512, `< 2^180` for ML-KEM-768, `< 2^190` for ML-KEM-1024);
- Certifies total failure probability `≤ 1 / 8` (success probability `≥ 7 / 8 > 2 / 3`);
- Certifies injectivity of `ι` and containment of every orthogonal symmetry `W` with
  `star W * W = 1`, `W * star W = 1`, `W - 1 = 2 * Y`, `negacyclicBlockMatrixHom (W - 1) ∈ q.term 0`. -/
theorem mlkemKannan_unitary_concrete_recovery
    [Extra.Had]
    {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329) :
    let q := mlkemKannanGenQuery A t
    let hv : q.Valid := (mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A t)).toValid
    let ι : MLKEMUnitaryGroup (d + 1 + d) 256 15 →* q.Γ :=
      mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix A t)
    let H : Subgroup q.Γ := hv.setup.barHom.range
    Function.Injective ι ∧
    (∀ (W Y : Matrix (Fin (d + 1 + d)) (Fin (d + 1 + d)) (Negacyclic ℤ 256)),
      star W * W = 1 → W * star W = 1 → W - 1 = 2 * Y →
      negacyclicBlockMatrixHom (d + 1) d (W - 1) ∈ q.term 0 →
      ∃ g : MLKEMUnitaryGroup (d + 1 + d) 256 15,
        ι g = Gam.of q.L q.M (q.term 0) (negacyclicBlockMatrixHom (d + 1) d (W - 1))) ∧
    ∃ (n_U : ℕ) (e : MLKEMUnitaryGroup (d + 1 + d) 256 15 ≃ F2.V n_U)
      (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup (d + 1 + d) 256 15)
      (Λ : Type) (_ : Enc Λ) (U_K : Action (F2.V n_U) Λ) (prep : Staged Unit Λ),
      prepCount 14 μ 1 < (if d = 2 then 2 ^ 166 else if d = 3 then 2 ^ 180 else 2 ^ 190) ∧
      ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).circuit.Applies
        prepName (prepCount 14 μ 1) (prepCount 14 μ 1) ∧
      ∃ K, ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).HasLaw K ∧
        FindsGenerators e K (H.comap ι) (muBelow μ 14) (1 / 8 : ℝ) := by
  intro q hv ι H
  refine ⟨mlkemUnitaryToGam_injective (by omega) (by omega) (mlkemAugMatrix A t),
    fun W Y h1 h2 h3 h4 => orth_mem_mlkemUnitaryToGam_range (by omega) (by omega)
      (mlkemAugMatrix A t) h1 h2 h3 h4, ?_⟩
  obtain ⟨n_G, e_G, Λ, hEnc, Λ₀, hFin, hDec, f, Δ, ψ, U_G, prep,
    hplain_prep, hplain_U, hact, hstate, hout, hwithin⟩ := genQuery_prep_witness q hv
  obtain ⟨n_U, e, μ, φ, _, hprep_le, happ, K, hlaw, hfind⟩ :=
    mlkemKannan_unitary_embedding_and_recovery hd2 A t e_G
      hplain_prep hplain_U hact hstate hout hwithin
  have hbound := unitary_prepCount_lt hd2 hd4 hprep_le
  have hP_le : prepCount 14 μ 1 ≤ 2 ^ 190 := by
    have hlt : (if d = 2 then 2 ^ 166 else if d = 3 then 2 ^ 180 else 2 ^ 190) ≤ 2 ^ 190 := by
      split_ifs <;> norm_num
    omega
  have herr : (1 / 16 : ℝ) + (prepCount 14 μ 1 : ℝ) * (eps₁ (d * 256 + (d + 1) * 256) q.Rsq : ℝ) ≤ 1 / 8 := by
    have hr1024 : 1024 ≤ d * 256 + (d + 1) * 256 := by omega
    have hmul := prepCount_mul_eps1_le_one_sixteenth hr1024 hv.params.one_le_R hP_le
    linarith
  have hfind_eighth : FindsGenerators e K (H.comap ι) (muBelow μ 14) (1 / 8 : ℝ) :=
    ⟨hfind.1, le_trans (by linarith) hfind.2⟩
  exact ⟨n_U, e, μ, φ, Λ, hEnc, _, prep, hbound, happ, K, hlaw, hfind_eighth⟩

/-- **All Three NIST FIPS 203 ML-KEM Parameter Sets (`ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024`)**:
Instantiates `mlkemKannan_unitary_concrete_recovery` across all three FIPS 203 parameter sets
with concrete `Pair.Prepare` + Theorem 32.16 unitary-subgroup stabilizer recovery
(`prepCount < 2^166 / 2^180 / 2^190`, failure `≤ 1/8`). -/
theorem mlkem3329_unitary_recovery_all_three
    [Extra.Had] :
    (∀ (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod 256 3329)) (t : Fin 2 → NegacyclicMod 256 3329),
      let q := mlkemKannanGenQuery A t
      let hv : q.Valid := (mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A t)).toValid
      let ι : MLKEMUnitaryGroup 5 256 15 →* q.Γ :=
        mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix A t)
      Function.Injective ι ∧
      ∃ (n_U : ℕ) (e : MLKEMUnitaryGroup 5 256 15 ≃ F2.V n_U)
        (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup 5 256 15)
        (Λ : Type) (_ : Enc Λ) (U_K : Action (F2.V n_U) Λ) (prep : Staged Unit Λ),
        prepCount 14 μ 1 < 2 ^ 166 ∧
        ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).circuit.Applies
          prepName (prepCount 14 μ 1) (prepCount 14 μ 1) ∧
        ∃ K, ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).HasLaw K ∧
          FindsGenerators e K (hv.setup.barHom.range.comap ι) (muBelow μ 14) (1 / 8 : ℝ)) ∧
    (∀ (A : Matrix (Fin 3) (Fin 3) (NegacyclicMod 256 3329)) (t : Fin 3 → NegacyclicMod 256 3329),
      let q := mlkemKannanGenQuery A t
      let hv : q.Valid := (mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A t)).toValid
      let ι : MLKEMUnitaryGroup 7 256 15 →* q.Γ :=
        mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix A t)
      Function.Injective ι ∧
      ∃ (n_U : ℕ) (e : MLKEMUnitaryGroup 7 256 15 ≃ F2.V n_U)
        (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup 7 256 15)
        (Λ : Type) (_ : Enc Λ) (U_K : Action (F2.V n_U) Λ) (prep : Staged Unit Λ),
        prepCount 14 μ 1 < 2 ^ 180 ∧
        ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).circuit.Applies
          prepName (prepCount 14 μ 1) (prepCount 14 μ 1) ∧
        ∃ K, ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).HasLaw K ∧
          FindsGenerators e K (hv.setup.barHom.range.comap ι) (muBelow μ 14) (1 / 8 : ℝ)) ∧
    (∀ (A : Matrix (Fin 4) (Fin 4) (NegacyclicMod 256 3329)) (t : Fin 4 → NegacyclicMod 256 3329),
      let q := mlkemKannanGenQuery A t
      let hv : q.Valid := (mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A t)).toValid
      let ι : MLKEMUnitaryGroup 9 256 15 →* q.Γ :=
        mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix A t)
      Function.Injective ι ∧
      ∃ (n_U : ℕ) (e : MLKEMUnitaryGroup 9 256 15 ≃ F2.V n_U)
        (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup 9 256 15)
        (Λ : Type) (_ : Enc Λ) (U_K : Action (F2.V n_U) Λ) (prep : Staged Unit Λ),
        prepCount 14 μ 1 < 2 ^ 190 ∧
        ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).circuit.Applies
          prepName (prepCount 14 μ 1) (prepCount 14 μ 1) ∧
        ∃ K, ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).HasLaw K ∧
          FindsGenerators e K (hv.setup.barHom.range.comap ι) (muBelow μ 14) (1 / 8 : ℝ)) := by
  refine ⟨fun A t => ?_, fun A t => ?_, fun A t => ?_⟩
  · obtain ⟨hinj, _, rest⟩ := mlkemKannan_unitary_concrete_recovery (d := 2) (by omega) (by omega) A t
    exact ⟨hinj, rest⟩
  · obtain ⟨hinj, _, rest⟩ := mlkemKannan_unitary_concrete_recovery (d := 3) (by omega) (by omega) A t
    exact ⟨hinj, rest⟩
  · obtain ⟨hinj, _, rest⟩ := mlkemKannan_unitary_concrete_recovery (d := 4) (by omega) (by omega) A t
    exact ⟨hinj, rest⟩

/-! ## 5. Prep Error Budget & Full `OrthQ` Generator Pushforward to `SplitAll` -/

/-- **Unitary Prep Error Budget**:
- For ML-KEM-512 (`M < 2^166`) with `δ₀ ≤ 2^(-180 : ℤ)`, `M * δ₀ ≤ 1 / 16`.
- Uniformly for all three NIST parameter sets (`M < 2^190`) with `δ₀ ≤ 2^(-194 : ℤ)`,
  `M * δ₀ ≤ 1 / 16`. -/
theorem mlkem_unitary_prep_error_budget :
    (∀ {M : ℕ}, M < 2 ^ 166 → ∀ {δ₀ : ℝ}, 0 ≤ δ₀ → δ₀ ≤ (2 : ℝ) ^ (-180 : ℤ) →
      (M : ℝ) * δ₀ ≤ 1 / 16) ∧
    (∀ {M : ℕ}, M < 2 ^ 190 → ∀ {δ₀ : ℝ}, 0 ≤ δ₀ → δ₀ ≤ (2 : ℝ) ^ (-194 : ℤ) →
      (M : ℝ) * δ₀ ≤ 1 / 16) := by
  constructor
  · intro M hM δ₀ hδ0 hδ
    have hM' : (M : ℝ) ≤ (2 : ℝ) ^ (166 : ℕ) := by exact_mod_cast hM.le
    calc (M : ℝ) * δ₀
        ≤ (2 : ℝ) ^ (166 : ℕ) * (2 : ℝ) ^ (-180 : ℤ) :=
          mul_le_mul hM' hδ hδ0 (by positivity)
      _ = (2 : ℝ) ^ ((166 : ℤ) + (-180 : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      _ = (2 : ℝ) ^ (-14 : ℤ) := by norm_num
      _ ≤ 1 / 16 := by rw [zpow_neg]; norm_num
  · intro M hM δ₀ hδ0 hδ
    have hM' : (M : ℝ) ≤ (2 : ℝ) ^ (190 : ℕ) := by exact_mod_cast hM.le
    calc (M : ℝ) * δ₀
        ≤ (2 : ℝ) ^ (190 : ℕ) * (2 : ℝ) ^ (-194 : ℤ) :=
          mul_le_mul hM' hδ hδ0 (by positivity)
      _ = (2 : ℝ) ^ ((190 : ℤ) + (-194 : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      _ = (2 : ℝ) ^ (-4 : ℤ) := by norm_num
      _ ≤ 1 / 16 := by rw [zpow_neg]; norm_num

/-- Generic helper: for any `q : GenQuery r ι` with `hvSplit : q.ValidSplit` and
`(Pair.endStr q.Ω).Single`, any list `X_list` in `q.term 0` whose `Gam.of` images generate
`hvSplit.toValid.setup.barHom.range` lifts via `q.partTwo` and `Pair.splitOut q.L` to
`AllIn`, `Generates`, and `SplitAll`. -/
theorem genQuery_partTwo_splitAll
    {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι]
    {q : GenQuery r ι} (hvSplit : q.ValidSplit) (hΩ_single : (Pair.endStr q.Ω).Single)
    {X_list : List (Matrix ι ι ℚ)} (hX_mem : ∀ X ∈ X_list, X ∈ q.term 0)
    (hpush : Subgroup.closure {γ | γ ∈ X_list.map (Gam.of q.L q.M (q.term 0))} =
      hvSplit.toValid.setup.barHom.range) :
    Pair.AllIn (q.partTwo X_list) (Pair.OrthQ q.S q.L (Pair.endStr q.Ω) (q.term 0)) ∧
    Pair.Generates (q.partTwo X_list) (Pair.OrthQ q.S q.L (Pair.endStr q.Ω) (q.term 0)) ∧
    Pair.SplitAll q.S q.L q.N (Pair.endStr q.Ω) (Pair.splitOut q.L (q.partTwo X_list)) := by
  have hv : q.Valid := hvSplit.toValid
  have hall : Pair.AllIn (q.partTwo X_list) (Pair.OrthQ q.S q.L (Pair.endStr q.Ω) (q.term 0)) :=
    hv.allIn_partTwo X_list
  have hshort : ∀ i j, quad q.S (q.S.bilin.gramSchmidt q.toInput.e i) *
      quad q.S (q.S.bilin.gramSchmidt q.toInput.e' j) < 1 / 4 := by
    intro i j
    have := hv.ok.latM
    have short := hv.ok.isShortBasis_e.frame.short i
    have short' := hv.ok.isShortBasis_e'.frame.short j
    have nonneg : (0 : ℝ) ≤ q.R₁sq := mod_cast hv.params.R₁_pos.le
    have product_le := mul_le_mul short short'
      (mod_cast Matrix.PosSemidef.quad_nonneg hv.ok.posDef.posSemidef _) nonneg
    have hR1_pos : (0 : ℝ) < (q.R₁sq : ℝ) := by exact_mod_cast hv.params.R₁_pos
    have lt_half : √(q.R₁sq : ℝ) * (√((q.Rsq : ℝ) / (q.R₁sq : ℝ)) / 2 ^ kap q.Rsq) < 1 / 2 :=
      calc _ = √(q.R₁sq : ℝ) * √((q.Rsq : ℝ) / (q.R₁sq : ℝ)) / 2 ^ kap q.Rsq := by rw [← mul_div_assoc]
        _ = √(q.Rsq : ℝ) / 2 ^ kap q.Rsq := by
          rw [← Real.sqrt_mul hR1_pos.le, mul_div_cancel₀ _ hR1_pos.ne']
        _ < 2 ^ (kap q.Rsq - 1) / 2 ^ kap q.Rsq := by gcongr; exact hv.params.valid.lt_two_pow
        _ = 1 / 2 := by
          have hk7 : 7 ≤ kap q.Rsq := seven_le_kap (Rsq := q.Rsq)
          have hpow : (2 : ℝ) ^ kap q.Rsq = (2 : ℝ) ^ (kap q.Rsq - 1) * 2 := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hpow, div_mul_eq_div_div, div_self (by positivity)]
    have sq_lt := pow_lt_pow_left₀ lt_half (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt nonneg] at sq_lt
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    exact product_le.trans_lt (by linarith)
  have hgen_orth : Pair.Generates (q.partTwo X_list) (Pair.OrthQ q.S q.L (Pair.endStr q.Ω) (q.term 0)) :=
    hv.setup.generates_isometries hv.ok.isBasis_e hv.ok.isBasis_e' hshort hX_mem hpush
  have hterm_eq : q.term 0 = (2 : ℤ) • Pair.rr q.L q.N (Pair.endStr q.Ω) := by
    have hch := hvSplit.chain
    rw [hvSplit.zero] at hch
    exact (Pair.isChain_zero_iff (Pair.rr_mul_rr hv.pair.le)).1 hch
  have hsplit : Pair.SplitAll q.S q.L q.N (Pair.endStr q.Ω) (Pair.splitOut q.L (q.partTwo X_list)) := by
    have := hv.pair.latL
    exact Pair.splitAll_splitOut hv.pair hΩ_single (hterm_eq ▸ hall) (hterm_eq ▸ hgen_orth)
  exact ⟨hall, hgen_orth, hsplit⟩

/-- Explicit classical lift from `MLKEMUnitaryGroup (d + 1 + d) 256 15` to `Matrix (ModCoord (d + 1) d 256) _ ℚ`
matching `mlkemUnitaryToGam`. -/
noncomputable def unitaryLiftMatrix (d : ℕ) (g : MLKEMUnitaryGroup (d + 1 + d) 256 15) :
    Matrix (ModCoord (d + 1) d 256) (ModCoord (d + 1) d 256) ℚ :=
  (3329 : ℤ) • negacyclicBlockMatrixHom (d + 1) d (liftScaled2p15 (g.1.1 - 1))

set_option maxRecDepth 2048 in
private lemma mlkemKannan_endStr_single (d : ℕ)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329) :
    (Pair.endStr (mlkemKannanGenQuery A t).Ω).Single := by
  change (Pair.endStr (mlkemEndStrList (d + 1) d)).Single
  rw [endStr_mlkemEndStrList (d + 1) d]
  intro s hs
  simp only [Eight.mulStr, List.mem_ofFn] at hs
  obtain ⟨k, rfl⟩ := hs
  exact Finset.card_singleton _

set_option maxRecDepth 4096 in
/-- **Full Containment & Unitary-to-`SplitAll` Classical Post-Processing**:
1. For every ML-KEM public key `(A, t)` (`1 ≤ d`), the ENTIRE image `H = hv.setup.barHom.range`
   of `OrthQ` in `(mlkemKannanGenQuery A t).Γ` is contained in `ι.range`
   (`barHom_range_le_mlkemUnitaryToGam_range`).
2. Consequently, given any list `L` of elements of `MLKEMUnitaryGroup (d + 1 + d) 256 15`
   generating `H.comap ι`, lifting `L` via `unitaryLiftMatrix d` and applying `P01`'s classical
   readout `q.partTwo` (`isometries`) and splitting `Pair.splitOut q.L` produces:
   - `Pair.AllIn (q.partTwo (L.map (unitaryLiftMatrix d))) (Pair.OrthQ q.S q.L (Pair.endStr q.Ω) (q.term 0))`,
   - `Pair.Generates (q.partTwo (L.map (unitaryLiftMatrix d))) (Pair.OrthQ q.S q.L (Pair.endStr q.Ω) (q.term 0))`,
   - `Pair.SplitAll q.S q.L q.N (Pair.endStr q.Ω) (Pair.splitOut q.L (q.partTwo (L.map (unitaryLiftMatrix d))))`. -/
theorem mlkemKannan_unitary_generators_to_splitAll
    {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329) :
    let q := mlkemKannanGenQuery A t
    let hvSplit : q.ValidSplit := mlkemPublicGenQuery_validSplit (by omega) hd (mlkemAugMatrix A t)
    let hv : q.Valid := hvSplit.toValid
    let ι : MLKEMUnitaryGroup (d + 1 + d) 256 15 →* q.Γ :=
      mlkemUnitaryToGam (by omega) hd (mlkemAugMatrix A t)
    hv.setup.barHom.range ≤ ι.range ∧
    ∀ (L : List (MLKEMUnitaryGroup (d + 1 + d) 256 15)),
      Subgroup.closure {g | g ∈ L} = hv.setup.barHom.range.comap ι →
      let X_list := L.map (unitaryLiftMatrix d)
      let U_list := q.partTwo X_list
      Pair.AllIn U_list (Pair.OrthQ q.S q.L (Pair.endStr q.Ω) (q.term 0)) ∧
      Pair.Generates U_list (Pair.OrthQ q.S q.L (Pair.endStr q.Ω) (q.term 0)) ∧
      Pair.SplitAll q.S q.L q.N (Pair.endStr q.Ω) (Pair.splitOut q.L U_list) := by
  intro q hvSplit hv ι
  have hle : hv.setup.barHom.range ≤ ι.range :=
    barHom_range_le_mlkemUnitaryToGam_range (by omega) hd (mlkemAugMatrix A t)
  refine ⟨hle, fun L hgen => ?_⟩
  intro X_list U_list
  have hX_mem : ∀ X ∈ X_list, X ∈ q.term 0 := by
    intro X hX
    rw [List.mem_map] at hX
    rcases hX with ⟨g, -, rfl⟩
    exact unitary_lift_mem_term0 (by omega) hd (mlkemAugMatrix A t) g
  have hpush : Subgroup.closure {γ | γ ∈ X_list.map (Gam.of q.L q.M (q.term 0))} =
      hv.setup.barHom.range := by
    have hset : {γ | γ ∈ X_list.map (Gam.of q.L q.M (q.term 0))} = ι '' {g | g ∈ L} := by
      ext γ
      change γ ∈ X_list.map (Gam.of q.L q.M (q.term 0)) ↔ γ ∈ ι '' {g | g ∈ L}
      rw [List.mem_map]
      constructor
      · rintro ⟨X, hX, rfl⟩
        rw [List.mem_map] at hX
        rcases hX with ⟨g, hg, rfl⟩
        exact ⟨g, hg, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨unitaryLiftMatrix d g, List.mem_map.2 ⟨g, hg, rfl⟩, rfl⟩
    rw [hset]
    exact comap_generators_pushforward ι hle hgen
  exact genQuery_partTwo_splitAll hvSplit (mlkemKannan_endStr_single d A t) hX_mem hpush

set_option maxRecDepth 2048 in
/-- **Complete End-to-End Quantum Unitary-Subgroup `Splits` Theorem on `mlkemKannanGenQuery A t`**:
Combines `mlkemKannan_unitary_concrete_recovery` and `mlkemKannan_unitary_generators_to_splitAll`:
the concrete Theorem 32.16 unitary stabilizer circuit (`prepCount < 2^166` for ML-KEM-512,
`< 2^180` for ML-KEM-768, `< 2^190` for ML-KEM-1024), followed by the deterministic classical
post-processing `L ↦ Pair.splitOut q.L (q.partTwo (L.map (unitaryLiftMatrix d ∘ e.symm)))`,
produces a law `K_split` achieving `Pair.SplitAll q.S q.L q.N (Pair.endStr q.Ω)` with probability
`≥ 7 / 8` (hence `Pair.Splits q.S q.L q.N (Pair.endStr q.Ω) K_split`). -/
theorem mlkemKannan_unitary_concrete_splits
    [Extra.Had]
    {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329) :
    let q := mlkemKannanGenQuery A t
    ∃ (n_U : ℕ) (e : MLKEMUnitaryGroup (d + 1 + d) 256 15 ≃ F2.V n_U)
      (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup (d + 1 + d) 256 15)
      (Λ : Type) (_ : Enc Λ) (U_K : Action (F2.V n_U) Λ) (prep : Staged Unit Λ),
      prepCount 14 μ 1 < (if d = 2 then 2 ^ 166 else if d = 3 then 2 ^ 180 else 2 ^ 190) ∧
      ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).circuit.Applies
        prepName (prepCount 14 μ 1) (prepCount 14 μ 1) ∧
      ∃ K, ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).HasLaw K ∧
        let K_split := K.map fun L =>
          Pair.splitOut q.L (q.partTwo (L.map (fun b => unitaryLiftMatrix d (e.symm b))))
        (7 / 8 : ℝ) ≤ K_split.prob {S | Pair.SplitAll q.S q.L q.N (Pair.endStr q.Ω) S} ∧
        Pair.Splits q.S q.L q.N (Pair.endStr q.Ω) K_split := by
  intro q
  obtain ⟨_, _, n_U, e, μ, φ, Λ, hEnc, U_K, prep, hbound, happ, K, hlaw, hfind⟩ :=
    mlkemKannan_unitary_concrete_recovery hd2 hd4 A t
  have ⟨_, htoSplit⟩ := mlkemKannan_unitary_generators_to_splitAll (by omega) A t
  have hgen_of : ∀ L : List (F2.V n_U),
      Subgroup.closure {g | e g ∈ L} =
        (mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A t)).toValid.setup.barHom.range.comap
          (mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix A t)) →
      Subgroup.closure {g | g ∈ L.map e.symm} =
        (mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A t)).toValid.setup.barHom.range.comap
          (mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix A t)) := by
    intro L hL
    convert hL using 2
    ext g
    simp only [Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩; simpa using hb
    · intro hg; exact ⟨e g, hg, e.symm_apply_apply g⟩
  refine ⟨n_U, e, μ, φ, Λ, hEnc, U_K, prep, hbound, happ, K, hlaw, ?_, ?_⟩
  · rw [PMF.pr_map]
    refine (show (7 / 8 : ℝ) ≤ 1 - 1 / 8 by norm_num).trans
      (hfind.2.trans (PMF.pr_mono _ fun L hL => ?_))
    simpa [List.map_map, Function.comp_def] using (htoSplit (L.map e.symm) (hgen_of L hL.2)).2.2
  · have hvSplit := mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A t)
    have hv := hvSplit.toValid
    let f : List (F2.V n_U) → List (Matrix (ModCoord (d + 1) d 256) (ModCoord (d + 1) d 256) ℚ) :=
      fun L => q.partTwo (L.map (fun b => unitaryLiftMatrix d (e.symm b)))
    have hcomp : K.map (fun L => Pair.splitOut q.L (f L)) = Pair.splitting q.L (K.map f) := by
      simp only [Pair.splitting, PMF.map_comp, Function.comp_def]
    rw [hcomp]
    refine Pair.splitting_spec hv.pair (mlkemKannan_endStr_single d A t) (fun l hl => ?_) ?_
    · obtain ⟨L, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hl
      exact hv.allIn_partTwo _
    · rw [PMF.pr_map]
      refine (show (3 / 4 : ℝ) ≤ 1 - 1 / 8 by norm_num).trans
        (hfind.2.trans (PMF.pr_mono _ fun L hL => ?_))
      have h1 := (htoSplit (L.map e.symm) (hgen_of L hL.2)).2.1
      have hterm0 : q.term 0 = (2 : ℤ) • Pair.rr q.L q.N (Pair.endStr q.Ω) := rfl
      rw [hterm0] at h1
      simpa [f, List.map_map, Function.comp_def, q, mlkemKannanGenQuery] using h1

/-! ## 6. Subsampled Single-Row (`m = 1`, `u = d + 2 ∈ {4, 5, 6}`) Unitary `Splits` (< 2^157 / 2^166 / 2^173) -/

/-- Numeric `Stab.prepCount 14 μ 1` upper bound for subsampled single-row `m = 1` (`u = d + 2 ∈ {4, 5, 6}`). -/
private lemma unitary_prepCount_m1_lt {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4) {μ : ℕ → ℕ}
    (hprep_le : prepCount 14 μ 1 ≤
      4 * (((d + 1 + 1) * (d + 1 + 1) * 128 + (d + 1 + 1)) +
        Nat.clog 2 (16 * 14 * (1 + 14 * ((d + 1 + 1) * (d + 1 + 1) * 128 + (d + 1 + 1))))) *
        (((d + 1 + 1) * (d + 1 + 1) * 128 + 1) ^ 12 *
          ((d + 1 + 1) * (d + 1 + 1) * 128 + (d + 1 + 1) + 1))) :
    prepCount 14 μ 1 < (if d = 2 then 2 ^ 157 else if d = 3 then 2 ^ 166 else 2 ^ 173) := by
  have hbounds := mlkem_unitary_p01_prepCount_bounds_m1
  have hcases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · have hclog : Nat.clog 2 (16 * 14 * (1 + 14 * ((2 + 1 + 1) * (2 + 1 + 1) * 128 + (2 + 1 + 1)))) ≤ 23 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num)
    have hmul : 4 * (((2 + 1 + 1) * (2 + 1 + 1) * 128 + (2 + 1 + 1)) +
        Nat.clog 2 (16 * 14 * (1 + 14 * ((2 + 1 + 1) * (2 + 1 + 1) * 128 + (2 + 1 + 1))))) *
        (((2 + 1 + 1) * (2 + 1 + 1) * 128 + 1) ^ 12 *
          ((2 + 1 + 1) * (2 + 1 + 1) * 128 + (2 + 1 + 1) + 1)) ≤
        4 * (2052 + 23) * ((4 * 4 * 128 + 1) ^ 12 * (4 * 4 * 128 + 4 + 1)) := by
      gcongr
    simpa using (hprep_le.trans hmul).trans_lt hbounds.1
  · have hclog : Nat.clog 2 (16 * 14 * (1 + 14 * ((3 + 1 + 1) * (3 + 1 + 1) * 128 + (3 + 1 + 1)))) ≤ 24 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num)
    have hmul : 4 * (((3 + 1 + 1) * (3 + 1 + 1) * 128 + (3 + 1 + 1)) +
        Nat.clog 2 (16 * 14 * (1 + 14 * ((3 + 1 + 1) * (3 + 1 + 1) * 128 + (3 + 1 + 1))))) *
        (((3 + 1 + 1) * (3 + 1 + 1) * 128 + 1) ^ 12 *
          ((3 + 1 + 1) * (3 + 1 + 1) * 128 + (3 + 1 + 1) + 1)) ≤
        4 * (3205 + 24) * ((5 * 5 * 128 + 1) ^ 12 * (5 * 5 * 128 + 5 + 1)) := by
      gcongr
    simpa using (hprep_le.trans hmul).trans_lt hbounds.2.1
  · have hclog : Nat.clog 2 (16 * 14 * (1 + 14 * ((4 + 1 + 1) * (4 + 1 + 1) * 128 + (4 + 1 + 1)))) ≤ 24 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num)
    have hmul : 4 * (((4 + 1 + 1) * (4 + 1 + 1) * 128 + (4 + 1 + 1)) +
        Nat.clog 2 (16 * 14 * (1 + 14 * ((4 + 1 + 1) * (4 + 1 + 1) * 128 + (4 + 1 + 1))))) *
        (((4 + 1 + 1) * (4 + 1 + 1) * 128 + 1) ^ 12 *
          ((4 + 1 + 1) * (4 + 1 + 1) * 128 + (4 + 1 + 1) + 1)) ≤
        4 * (4614 + 24) * ((6 * 6 * 128 + 1) ^ 12 * (6 * 6 * 128 + 6 + 1)) := by
      gcongr
    simpa using (hprep_le.trans hmul).trans_lt hbounds.2.2

set_option maxRecDepth 4096 in
/-- **Subsampled Single-Row (`m = 1`, `u = d + 2`) Unitary-Subgroup `Splits` Theorem**:
Projecting any ML-KEM-512 / 768 / 1024 public key `(A, t)` to its first row `(A₁, t₁)` (`m = 1`)
yields a concrete `Pair.Prepare` + Theorem 32.16 unitary stabilizer circuit on
`q₁ := mlkemKannanGenQuery A₁ t₁` with **27–34+ bits of gate-cost headroom** below `2^190 / 2^200`:
- **ML-KEM-512 (`d = 2, u = 4`)**: `Stab.prepCount 14 μ 1 < 2^157`
- **ML-KEM-768 (`d = 3, u = 5`)**: `Stab.prepCount 14 μ 1 < 2^166`
- **ML-KEM-1024 (`d = 4, u = 6`)**: `Stab.prepCount 14 μ 1 < 2^173`
achieving `Pair.SplitAll` with probability `≥ 7 / 8` (and `Pair.Splits`) with zero abstract
`Prep` / `U_G` hypotheses. -/
theorem mlkemKannan_subsampled_m1_unitary_splits
    [Extra.Had]
    {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329) :
    let A₁ : Matrix (Fin 1) (Fin d) (NegacyclicMod 256 3329) := fun _ j => A ⟨0, by omega⟩ j
    let t₁ : Fin 1 → NegacyclicMod 256 3329 := fun _ => t ⟨0, by omega⟩
    let q₁ := mlkemKannanGenQuery A₁ t₁
    ∃ (n_U : ℕ) (e : MLKEMUnitaryGroup (d + 1 + 1) 256 15 ≃ F2.V n_U)
      (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup (d + 1 + 1) 256 15)
      (Λ : Type) (_ : Enc Λ) (U_K : Action (F2.V n_U) Λ) (prep : Staged Unit Λ),
      prepCount 14 μ 1 < (if d = 2 then 2 ^ 157 else if d = 3 then 2 ^ 166 else 2 ^ 173) ∧
      ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).circuit.Applies
        prepName (prepCount 14 μ 1) (prepCount 14 μ 1) ∧
      ∃ K, ((Strings.of e).stabilizer 14 (fun l z => e (φ l z)) true 1 U_K prep).HasLaw K ∧
        let lift : MLKEMUnitaryGroup (d + 1 + 1) 256 15 →
            Matrix (ModCoord (d + 1) 1 256) (ModCoord (d + 1) 1 256) ℚ :=
          fun g => (3329 : ℤ) • negacyclicBlockMatrixHom (d + 1) 1 (liftScaled2p15 (g.1.1 - 1))
        let K_split := K.map fun L =>
          Pair.splitOut q₁.L (q₁.partTwo (L.map (fun b => lift (e.symm b))))
        (7 / 8 : ℝ) ≤ K_split.prob {S | Pair.SplitAll q₁.S q₁.L q₁.N (Pair.endStr q₁.Ω) S} ∧
        Pair.Splits q₁.S q₁.L q₁.N (Pair.endStr q₁.Ω) K_split := by
  intro A₁ t₁ q₁
  have hvSplit : q₁.ValidSplit :=
    mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A₁ t₁)
  have hv : q₁.Valid := hvSplit.toValid
  let ι : MLKEMUnitaryGroup (d + 1 + 1) 256 15 →* q₁.Γ :=
    mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix A₁ t₁)
  have hle : hv.setup.barHom.range ≤ ι.range :=
    barHom_range_le_mlkemUnitaryToGam_range (by omega) (by omega) (mlkemAugMatrix A₁ t₁)
  obtain ⟨n_G, e_G, Λ, hEnc, Λ₀, hFin, hDec, f, Δ, ψ, U_G, prep,
    hplain_prep, hplain_U, hact, hstate, hout, hwithin⟩ := genQuery_prep_witness q₁ hv
  obtain ⟨n_U, e, μ, φ, _, hprep_le, happ, K, hlaw, hfind⟩ :=
    mlkemKannan_unitary_embedding_and_recovery_dm (by omega) (by omega) (by omega) A₁ t₁ e_G
      hplain_prep hplain_U hact hstate hout hwithin
  have hbound := unitary_prepCount_m1_lt hd2 hd4 hprep_le
  have hP_le : prepCount 14 μ 1 ≤ 2 ^ 190 := by
    have hlt : (if d = 2 then 2 ^ 157 else if d = 3 then 2 ^ 166 else 2 ^ 173) ≤ 2 ^ 190 := by
      split_ifs <;> norm_num
    omega
  have herr : (1 / 16 : ℝ) + (prepCount 14 μ 1 : ℝ) * (eps₁ (1 * 256 + (d + 1) * 256) q₁.Rsq : ℝ) ≤ 1 / 8 := by
    have hr1024 : 1024 ≤ 1 * 256 + (d + 1) * 256 := by omega
    have hmul := prepCount_mul_eps1_le_one_sixteenth hr1024 hv.params.one_le_R hP_le
    linarith
  have hfind8 : FindsGenerators e K (hv.setup.barHom.range.comap ι) (muBelow μ 14) (1 / 8 : ℝ) :=
    ⟨hfind.1, le_trans (by linarith) hfind.2⟩
  let lift : MLKEMUnitaryGroup (d + 1 + 1) 256 15 →
      Matrix (ModCoord (d + 1) 1 256) (ModCoord (d + 1) 1 256) ℚ :=
    fun g => (3329 : ℤ) • negacyclicBlockMatrixHom (d + 1) 1 (liftScaled2p15 (g.1.1 - 1))
  have hΩ_single : (Pair.endStr q₁.Ω).Single := by
    change (Pair.endStr (mlkemEndStrList (d + 1) 1)).Single
    rw [endStr_mlkemEndStrList (d + 1) 1]
    intro s hs
    simp only [Eight.mulStr, List.mem_ofFn] at hs
    obtain ⟨k, rfl⟩ := hs
    exact Finset.card_singleton _
  have htoSplit : ∀ L : List (F2.V n_U),
      Subgroup.closure {g | e g ∈ L} = hv.setup.barHom.range.comap ι →
      Pair.Generates (q₁.partTwo (L.map (fun b => lift (e.symm b))))
        (Pair.OrthQ q₁.S q₁.L (Pair.endStr q₁.Ω) (q₁.term 0)) ∧
      Pair.SplitAll q₁.S q₁.L q₁.N (Pair.endStr q₁.Ω)
        (Pair.splitOut q₁.L (q₁.partTwo (L.map (fun b => lift (e.symm b))))) := by
    intro L hL
    have hX_mem : ∀ X ∈ L.map (fun b => lift (e.symm b)), X ∈ q₁.term 0 := by
      intro X hX
      rw [List.mem_map] at hX
      rcases hX with ⟨b, -, rfl⟩
      exact unitary_lift_mem_term0 (by omega) (by omega) (mlkemAugMatrix A₁ t₁) (e.symm b)
    have hgen_map : Subgroup.closure {g | g ∈ L.map e.symm} = hv.setup.barHom.range.comap ι := by
      convert hL using 2
      ext g
      simp only [Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨b, hb, rfl⟩; simpa using hb
      · intro hg; exact ⟨e g, hg, e.symm_apply_apply g⟩
    have hpush : Subgroup.closure {γ | γ ∈ (L.map (fun b => lift (e.symm b))).map (Gam.of q₁.L q₁.M (q₁.term 0))} =
        hv.setup.barHom.range := by
      have hset : {γ | γ ∈ (L.map (fun b => lift (e.symm b))).map (Gam.of q₁.L q₁.M (q₁.term 0))} =
          ι '' {g | g ∈ L.map e.symm} := by
        ext γ
        change γ ∈ (L.map (fun b => lift (e.symm b))).map (Gam.of q₁.L q₁.M (q₁.term 0)) ↔
          γ ∈ ι '' {g | g ∈ L.map e.symm}
        rw [List.mem_map]
        constructor
        · rintro ⟨X, hX, rfl⟩
          rw [List.mem_map] at hX
          rcases hX with ⟨b, hb, rfl⟩
          exact ⟨e.symm b, List.mem_map.2 ⟨b, hb, rfl⟩, rfl⟩
        · rintro ⟨g, hg, rfl⟩
          change g ∈ L.map e.symm at hg
          rw [List.mem_map] at hg
          rcases hg with ⟨b, hb, rfl⟩
          exact ⟨lift (e.symm b), List.mem_map.2 ⟨b, hb, rfl⟩, rfl⟩
      rw [hset]
      exact comap_generators_pushforward ι hle hgen_map
    have hres := genQuery_partTwo_splitAll hvSplit hΩ_single hX_mem hpush
    exact ⟨hres.2.1, hres.2.2⟩
  refine ⟨n_U, e, μ, φ, Λ, hEnc, _, prep, hbound, happ, K, hlaw, ?_, ?_⟩
  · rw [PMF.pr_map]
    refine (show (7 / 8 : ℝ) ≤ 1 - 1 / 8 by norm_num).trans
      (hfind8.2.trans (PMF.pr_mono _ fun L hL => (htoSplit L hL.2).2))
  · let f_part : List (F2.V n_U) →
        List (Matrix (ModCoord (d + 1) 1 256) (ModCoord (d + 1) 1 256) ℚ) :=
      fun L => q₁.partTwo (L.map (fun b => lift (e.symm b)))
    have hcomp : K.map (fun L => Pair.splitOut q₁.L (f_part L)) =
        Pair.splitting q₁.L (K.map f_part) := by
      simp only [Pair.splitting, PMF.map_comp, Function.comp_def]
    rw [hcomp]
    refine Pair.splitting_spec hv.pair hΩ_single (fun l hl => ?_) ?_
    · obtain ⟨L, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hl
      exact hv.allIn_partTwo _
    · rw [PMF.pr_map]
      refine (show (3 / 4 : ℝ) ≤ 1 - 1 / 8 by norm_num).trans
        (hfind8.2.trans (PMF.pr_mono _ fun L hL => ?_))
      have h1 := (htoSplit L hL.2).1
      have hterm0 : q₁.term 0 = (2 : ℤ) • Pair.rr q₁.L q₁.N (Pair.endStr q₁.Ω) := rfl
      rw [hterm0] at h1
      simpa [f_part, q₁, mlkemKannanGenQuery] using h1

end QL.MLKEMn256
