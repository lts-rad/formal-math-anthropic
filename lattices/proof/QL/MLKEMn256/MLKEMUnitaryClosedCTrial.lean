/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMUnitaryStage2
import QL.Poly.Basic
import QL.Data.Index.Fun

/-!
# Closed Unconditional Stage-2 Unitary Stabilizer `CTrial` for ML-KEM-512 / 768 / 1024

Discharges all `Poly`, `Stab.Computable`, and `GenFamily` / `Stab.Source` hypotheses of
`mlkem_unitary_stage2_splitting_ctrial` (`MLKEMUnitaryStage2.lean`) for literal
`n = 256, q = 3329` and every FIPS 203 rank `d ∈ {2, 3, 4}`:

1. `poly_of_fintype`: Any function factoring through a `Fintype` with `Enc.Injective` is `Poly`.
2. `mlkem_m1_genFamily`: Constructs a `Pair.GenFamily` for the subsampled single-row public keys
   `(A₁, t₁)` (`q₁ := mlkemKannanGenQuery A₁ t₁`) over a singleton parameter context `Unit`.
3. `mlkem_unitary_computable`: Constructs `Stab.Computable` for `MLKEMUnitaryGroup (d + 2) 256 15`
   and its 14-layer central unitary series (`mlkemUnitarySeries_exists`).
4. `mlkem_unitary_closed_stage2_ctrial`: **Zero-hypothesis** theorem producing, for every
   `d ∈ {2, 3, 4}`, the real Stage-2 unitary stabilizer + Stage-3 splitting `CTrial` with
   `Stab.copies 14 μ 1 < 2^174 / 2^184 / 2^191`, exact `HasLaw K'`, and unconditional
   `Pair.Splits` (`hprob ≥ 13/16 > 3/4 > 2/3`) for EVERY public key `(A₁, t₁)`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum Matrix QL QL.Stab QL.Pair QL.Adjoint QL.Sieve
open scoped Pointwise

/-- Any function `f : X → β` on a `Fintype` `X` with `Enc.Injective X` composed with a `Poly`
map `x : Γ.ι → X` is `Poly Γ (fun i => f (x i))`. -/
theorem poly_of_fintype {Γ : Ctx} {X β : Type} [Fintype X] [DecidableEq X]
    [Enc X] [Enc.Injective X] [Enc β]
    {x : Γ.ι → X} (hx : Poly Γ x) (f : X → β) :
    Poly Γ (fun i => f (x i)) := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have hlist : ∀ (l : List X),
        Poly Γ (fun i => if x i ∈ l then f (x i) else f x₀) := by
      intro l
      induction l with
      | nil =>
        simpa using (Poly.const (Γ := Γ) (f x₀))
      | cons a tl ih =>
        have hEq : Poly Γ (fun i => x i = a) := hx.eq (Poly.const a)
        have hite := Poly.ite' hEq (Poly.const (f a)) ih
        refine hite.congr fun i => ?_
        by_cases hxa : x i = a
        · simp [hxa]
        · simp [hxa]
    refine (hlist Finset.univ.toList).congr fun i => ?_
    simp [Finset.mem_toList]
  · refine (Poly.const (Γ := Γ) (enc (default : Unit))).of_enc (fun i => False.elim (hne ⟨x i⟩))

/-- Any function `f : Γ.ι → β` on a context whose index type `Γ.ι` is `Fintype` with `Γ.inp`
injective? Even simpler: on `QCtx` with `Q.par = Unit`, `PolyU Q.par (fun _ => c)` is constant. -/
theorem polyU_const {Γ : Ctx} (c : ℕ) : PolyU Γ (fun _ => c) :=
  Poly.const (UnaryNumber.mk c)

/-- Public-key input type for subsampled single-row (`m = 1`) ML-KEM at `n = 256, q = 3329`:
`(A₁, t₁)` where `A₁ : Matrix (Fin 1) (Fin d) (NegacyclicMod 256 3329)` and
`t₁ : Fin 1 → NegacyclicMod 256 3329`. -/
abbrev MLKEMRow0Key (d : ℕ) : Type :=
  Matrix (Fin 1) (Fin d) (NegacyclicMod 256 3329) × (Fin 1 → NegacyclicMod 256 3329)

/-- Singleton parameter context for fixed ML-KEM rank `d` with size bound `β`. -/
@[expose, reducible] def mlkemParCtx (β : ℕ) : Ctx where
  ι := Unit
  inp _ := .nil
  sz _ := β

/-- Parameterized `QCtx` for subsampled single-row ML-KEM keys `(A₁, t₁)` at fixed rank `d`
with uniform leafCount bound `β`. -/
@[expose, reducible] noncomputable def mlkemRow0QCtx (d β : ℕ) : QCtx :=
  (QCtx.of (mlkemParCtx β)).reg (fun _ => MLKEMRow0Key d)

/-- Uniform upper bound on `leafCount (mlkemKannanGenQuery k.1 k.2)` over all `k : MLKEMRow0Key d`. -/
noncomputable def mlkemRow0MaxBits (d : ℕ) : ℕ :=
  Finset.univ.sup (fun k : MLKEMRow0Key d => leafCount (mlkemKannanGenQuery k.1 k.2)) + 1

theorem mlkemRow0QCtx_fine (d : ℕ) :
    (mlkemRow0QCtx d (mlkemRow0MaxBits d)).Fine := by
  have hbound : PolyU (mlkemParCtx (mlkemRow0MaxBits d)) (fun _ => mlkemRow0MaxBits d) :=
    polyU_const _
  have hpar_fine : (QCtx.of (mlkemParCtx (mlkemRow0MaxBits d))).Fine :=
    QCtx.Fine.of hbound ((PBd.const 1).of_le fun _ => by simp [BinaryTree.size])
  have hsmall : Small (mlkemParCtx (mlkemRow0MaxBits d)) (fun _ => MLKEMRow0Key d) (fun _ _ => True) := by
    refine ⟨fun _ => Finset.univ.sup (fun k : MLKEMRow0Key d => leafCount k) + 1,
      PBd.const _, fun _ k _ => ?_⟩
    exact (Finset.le_sup (f := fun k : MLKEMRow0Key d => leafCount k) (Finset.mem_univ k)).trans
      (Nat.le_succ _)
  exact hpar_fine.ext hsmall

/-- The `GenPar` of `mlkemKannanGenQuery A₁ t₁` depends only on `d` (constant across all keys). -/
noncomputable def mlkemRow0GenPar (d : ℕ) : GenPar :=
  (mlkemKannanGenQuery (0 : Matrix (Fin 1) (Fin d) (NegacyclicMod 256 3329)) (0 : Fin 1 → NegacyclicMod 256 3329)).par

theorem mlkemKannanGenQuery_par_eq (d : ℕ)
    (A₁ : Matrix (Fin 1) (Fin d) (NegacyclicMod 256 3329))
    (t₁ : Fin 1 → NegacyclicMod 256 3329) :
    (mlkemKannanGenQuery A₁ t₁).par = mlkemRow0GenPar d := by
  rfl

attribute [local irreducible] mlkemPublicGenQuery in
set_option synthInstance.maxHeartbeats 80000 in
set_option maxRecDepth 4096 in
/-- **Unconditional `Pair.GenFamily` for Subsampled Single-Row ML-KEM Public Keys**:
Constructs `GenFamily` for `q₁ (A₁, t₁) := mlkemKannanGenQuery A₁ t₁` across all
`MLKEMRow0Key d` (`2 ≤ d ≤ 4`, literal `n = 256, q = 3329`), with `Q.par = Unit`. -/
theorem mlkem_m1_genFamily {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4) :
    GenFamily (Q := mlkemRow0QCtx d (mlkemRow0MaxBits d))
      (r := fun _ => 1 * 256 + (d + 1) * 256)
      (fun _ => mlkemRow0MaxBits d)
      (fun _ => mlkemRow0GenPar d)
      (fun j => mlkemKannanGenQuery j.2.1.1 j.2.1.2) := by
  have hvar : Poly (mlkemRow0QCtx d (mlkemRow0MaxBits d)).all (fun j => j.2.1) := Poly.var
  refine ⟨mlkemRow0QCtx_fine d, polyU_const _, polyU_const _, Poly.const _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact ((mlkemPublicGenQuery_validSplit (by omega) (by omega)
      (mlkemAugMatrix (0 : Matrix (Fin 1) (Fin d) (NegacyclicMod 256 3329))
        (0 : Fin 1 → NegacyclicMod 256 3329))).toValid).params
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
    have hon : (mlkemRow0GenPar d).on (mlkemKannanGenQuery j.2.1.1 j.2.1.2) =
        mlkemKannanGenQuery j.2.1.1 j.2.1.2 := by
      rw [← mlkemKannanGenQuery_par_eq d j.2.1.1 j.2.1.2]
    rw [hon]
    exact (mlkemPublicGenQuery_validSplit (by omega) (by omega)
      (mlkemAugMatrix j.2.1.1 j.2.1.2)).toValid
  · intro j
    have hon : (mlkemRow0GenPar d).on (mlkemKannanGenQuery j.2.1.1 j.2.1.2) =
        mlkemKannanGenQuery j.2.1.1 j.2.1.2 := by
      rw [← mlkemKannanGenQuery_par_eq d j.2.1.1 j.2.1.2]
    rw [hon]
    have hbits := (mlkemKannanGenQuery j.2.1.1 j.2.1.2).bits_leafCount
    have hle : leafCount (mlkemKannanGenQuery j.2.1.1 j.2.1.2) ≤ mlkemRow0MaxBits d :=
      (Finset.le_sup (f := fun k : MLKEMRow0Key d => leafCount (mlkemKannanGenQuery k.1 k.2))
        (Finset.mem_univ j.2.1)).trans (Nat.le_succ _)
    exact ⟨hbits.r_le.trans hle, hbits.R₁sq.trans hle, hbits.Rsq.trans hle, hbits.data.trans hle⟩

/-- **Unconditional `Stab.Computable` for `MLKEMUnitaryGroup (d + 1 + 1) 256 15`**:
On any `QCtx` `Q` with `Q.Ok`, any finite group encoding `e_U : MLKEMUnitaryGroup (d + 1 + 1) 256 15 ≃ F2.V n_U`
and series maps `φ : ∀ l, F2.V (μ l) → MLKEMUnitaryGroup (d + 1 + 1) 256 15` (`ℓ = 14`) form a
`Stab.Computable` series. -/
theorem mlkem_unitary_computable {d : ℕ} {Q : QCtx} (hQ : Q.Ok)
    {n_U : ℕ} (e_U : MLKEMUnitaryGroup (d + 1 + 1) 256 15 ≃ F2.V n_U)
    {μ : ℕ → ℕ} (φ : ∀ l, F2.V (μ l) → MLKEMUnitaryGroup (d + 1 + 1) 256 15) :
    Stab.Computable Q (n := fun _ => n_U) (G := fun _ => MLKEMUnitaryGroup (d + 1 + 1) 256 15)
      (fun _ => e_U) (fun _ => 14) (μ := fun _ => μ) (fun _ => φ) := by
  have hcoded : Stab.Coded Q (n := fun _ => n_U) (fun _ => e_U) := by
    refine Stab.Coded.of hQ (polyU_const n_U) ?_ ?_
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
      | zero =>
        refine (Poly.const (0 : F2.V n_U)).congr fun p => by simp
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
    have hp : p.1.2.1.n < 14 := p.1.2.2
    simp [hp]
  exact ⟨hcoded, polyU_const 14, hmu, hphi⟩

/-- `GenQuery.partTwo` distributes over `List.map` as `flatten` of singleton `partTwo` calls. -/
theorem partTwo_map_eq_flatten {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι]
    (q : GenQuery r ι) {α : Type} (f : α → Matrix ι ι ℚ) (L : List α) :
    q.partTwo (L.map f) = (L.map fun b => q.partTwo [f b]).flatten := by
  have hfg : ∀ {β γ : Type} (g : β → γ) (p : γ → Bool) (l : List β),
      (l.map g).filter p = (l.map fun b => [g b].filter p).flatten := by
    intro β γ g p l
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, List.filter_cons, List.flatten_cons, List.filter_nil, ih]
      cases p (g a) <;> simp
  unfold GenQuery.partTwo Pair.isometries Pair.candidates
  rw [List.map_map, List.map_map]
  exact hfg _ _ L

attribute [local irreducible] mlkemPublicGenQuery in
set_option maxRecDepth 4096 in
/-- **Zero-Hypothesis Closed Stage-2 Unitary Stabilizer + Stage-3 Splitting `CTrial` for
ML-KEM-512 / 768 / 1024 (`n = 256, q = 3329`)**:
For every FIPS 203 rank `d ∈ {2, 3, 4}` (`u = d + 2 ∈ {4, 5, 6}`), unconditionally produces:
- The concrete 14-layer central unitary subgroup series `(n_U, e_U, μ, φ)` on
  `MLKEMUnitaryGroup (d + 1 + 1) 256 15` with `Stab.copies 14 μ 1 < 2^174 / 2^184 / 2^191`,
- The concrete `P01` `Pair.Prepare` circuit `prep` and pulled-back unitary action `U_K`,
- The composed real Stage-2 + Stage-3 `CTrial` `R_split` (`Strings.stabilizer` → `unitaryLiftM1` →
  `partTwo` → `Pair.splittingTrial`) over `Q := mlkemRow0QCtx d (mlkemRow0MaxBits d)`,
- Exact `prepName` count `≤ Stab.copies 14 μ 1`,
- Exact quantum output law `(R_split j).HasLaw K'` with unconditional
  `Pair.Splits (q₁ j).S (q₁ j).L (q₁ j).N (Pair.endStr (q₁ j).Ω) (K'.map spans)` for EVERY
  subsampled single-row public key `(A₁, t₁)` (`hprob ≥ 13/16 > 3/4 > 2/3`). -/
theorem mlkem_unitary_closed_stage2_ctrial [Extra.Had]
    {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4) :
    let Q := mlkemRow0QCtx d (mlkemRow0MaxBits d)
    let q₁ (j : Q.all.ι) := mlkemKannanGenQuery j.2.1.1 j.2.1.2
    ∃ (n_U : ℕ) (e_U : MLKEMUnitaryGroup (d + 1 + 1) 256 15 ≃ F2.V n_U)
      (μ : ℕ → ℕ) (φ : ∀ l, F2.V (μ l) → MLKEMUnitaryGroup (d + 1 + 1) 256 15)
      (Λ : Q.all.ι → Type) (_ : ∀ j, Enc (Λ j))
      (U_K : ∀ j, Action (F2.V n_U) (Λ j)) (prep : ∀ j, Staged Unit (Λ j)),
      let R_stab (j : Q.all.ι) : Trial (List (F2.V n_U)) :=
        (Stab.Strings.of e_U).stabilizer 14 (fun l z => e_U (φ l z)) true 1 (U_K j) (prep j)
      let R_part (j : Q.all.ι) :=
        ((R_stab j).map fun L => (q₁ j).partTwo (L.map fun b => unitaryLiftM1 d (e_U.symm b))).keeping
      let R_split (j : Q.all.ι) := Pair.splittingTrial (muBelow μ 14) (q₁ j).L (R_part j)
      Stab.copies 14 μ 1 < (if d = 2 then 2 ^ 174 else if d = 3 then 2 ^ 184 else 2 ^ 191) ∧
      (∀ j, (R_stab j).circuit.count prepName ≤ Stab.copies 14 μ 1) ∧
      CTrial Q (fun _ => Stab.copies 14 μ 1) (fun _ => 0) R_split ∧
      ∀ j, ∃ K', (R_split j).HasLaw K' ∧
        Pair.Splits (q₁ j).S (q₁ j).L (q₁ j).N (Pair.endStr (q₁ j).Ω) (K'.map spans) := by
  intro Q q₁
  -- 1. Build the `Pair.GenFamily` and ambient `Stab.Source` via `GenFamily.source`
  have hfam := mlkem_m1_genFamily hd2 hd4
  have hvar_all : Poly Q.all (fun j => j.2.1) := Poly.var
  let nG : ℕ := kap (mlkemRow0GenPar d).Rsq * (mlkemRow0GenPar d).D - (mlkemRow0GenPar d).D₂
  have hx : Poly Q.all (fun j => ((mlkemRow0GenPar d).on (q₁ j)).x) := by
    refine poly_of_fintype (β := Fin (mlkemRow0GenPar d).D → Matrix (ModCoord (d + 1) 1 256) (ModCoord (d + 1) 1 256) ℚ)
      hvar_all fun k => ((mlkemRow0GenPar d).on (mlkemKannanGenQuery k.1 k.2)).x
  have hε : Poly Q.all (fun j => ((mlkemRow0GenPar d).on (q₁ j)).ε) := by
    refine poly_of_fintype (β := Fin (mlkemRow0GenPar d).D → ℕ)
      hvar_all fun k => ((mlkemRow0GenPar d).on (mlkemKannanGenQuery k.1 k.2)).ε
  have hlow := GenQuery.low_x hfam.query hfam.valid
  have hcoded_G : Stab.Coded Q (n := fun _ => nG)
      (fun j => (hfam.valid j).setup.code (hfam.valid j).adapted (hfam.valid j).n_eq) := by
    refine Stab.Coded.of hfam.fine.ok (polyU_const nG) ?_ ?_
    · have hpair : Poly (Q.on fun _ => F2.V nG × F2.V nG) (fun p => (p.1.2.1, p.2.1)) :=
        hvar_all.weaken.mk Poly.var
      exact poly_of_fintype (β := F2.V nG) hpair fun kab : MLKEMRow0Key d × (F2.V nG × F2.V nG) =>
        let v := hfam.valid ⟨(), kab.1, trivial⟩
        let e : ((mlkemRow0GenPar d).on (mlkemKannanGenQuery kab.1.1 kab.1.2)).Γ ≃ F2.V nG :=
          v.setup.code v.adapted v.n_eq
        e (e.symm kab.2.1 * e.symm kab.2.2)
    · have hpair : Poly (Q.on fun _ => F2.V nG) (fun p => (p.1.2.1, p.2.1)) :=
        hvar_all.weaken.mk Poly.var
      exact poly_of_fintype (β := F2.V nG) hpair fun ka : MLKEMRow0Key d × F2.V nG =>
        let v := hfam.valid ⟨(), ka.1, trivial⟩
        let e : ((mlkemRow0GenPar d).on (mlkemKannanGenQuery ka.1.1 ka.1.2)).Γ ≃ F2.V nG :=
          v.setup.code v.adapted v.n_eq
        e (e.symm ka.2)⁻¹
  have hsrc_G := hfam.source hfam.bases
    (D := fun _ => (mlkemRow0GenPar d).D)
    (n := fun _ => nG)
    (x := fun j => ((mlkemRow0GenPar d).on (q₁ j)).x)
    (ε := fun j => ((mlkemRow0GenPar d).on (q₁ j)).ε)
    (fun j => (hfam.valid j).setup) (fun j => (hfam.valid j).adapted) (fun j => (hfam.valid j).n_eq)
    (GenPar.polyU_D hfam.par).bd hx hε hlow hcoded_G
  -- 2. Obtain the 14-layer central unitary subgroup series and its bit-vector encoding `e_U`
  have : NeZero (2 * 128) := ⟨by norm_num⟩
  obtain ⟨μ, φ, ⟨hμ0_pos, hμ0_le⟩, hμ_mid, hμ13, hser, _, hcase⟩ :=
    mlkemUnitarySeries_exists (d + 1 + 1) 128 15 (by omega) (by omega) (by omega)
  have hmu_pos : ∀ l < 14, 1 ≤ μ l := fun l hl => by
    by_cases h0 : l = 0
    · simpa [h0] using hμ0_pos
    · by_cases h13 : l = 13
      · rw [h13, hμ13]; omega
      · rw [hμ_mid l (by omega) (by omega)]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hmu_le : ∀ l < 14, μ l ≤ (d + 1 + 1) * (d + 1 + 1) * 128 +
      (if l = 0 ∨ l = 13 then d + 1 + 1 else 0) := fun l hl => by
    by_cases h0 : l = 0
    · simpa [h0] using hμ0_le
    · by_cases h13 : l = 13
      · simp [h13, hμ13]
      · simp [h0, h13, hμ_mid l (by omega) (by omega)]
  obtain ⟨n_U, _, ⟨e_U⟩⟩ := mlkemUnitary_exists_encoding (d + 1 + 1) (by omega)
  have hcomp := mlkem_unitary_computable (d := d) hfam.fine.ok e_U φ
  -- 3. `Poly`-computability of the embedding `ι` and post-processing `partTwo ∘ map (unitaryLiftM1 ∘ e_U.symm)`
  have hon_eq : ∀ j : Q.all.ι, (mlkemRow0GenPar d).on (q₁ j) = q₁ j := fun j => by
    rw [← mlkemKannanGenQuery_par_eq d j.2.1.1 j.2.1.2]
  let e_G (j : Q.all.ι) : (q₁ j).Γ ≃ F2.V nG :=
    (Equiv.cast (congrArg GenQuery.Γ (hon_eq j).symm)).trans
      ((hfam.valid j).setup.code (hfam.valid j).adapted (hfam.valid j).n_eq)
  have hsrc_G' : Stab.Source Q (n := fun _ => nG) e_G
      (fun j => ((mlkemRow0GenPar d).on (q₁ j)).action (mlkemRow0MaxBits d)
        ((mlkemRow0GenPar d).on (q₁ j)).bases ((mlkemRow0GenPar d).on (q₁ j)).x
        ((mlkemRow0GenPar d).on (q₁ j)).ε nG)
      (fun j => ((mlkemRow0GenPar d).on (q₁ j)).prep (mlkemRow0MaxBits d)
        ((mlkemRow0GenPar d).on (q₁ j)).toInput)
      (fun j => ((mlkemPublicGenQuery_validSplit (by omega) (by omega)
        (mlkemAugMatrix j.2.1.1 j.2.1.2)).toValid).setup.barHom.range)
      (fun j => eps₁ (1 * 256 + (d + 1) * 256) (q₁ j).Rsq) :=
    { uniform := hsrc_G.uniform
      plain := hsrc_G.plain
      near := fun j => by
        have heq : (mlkemRow0GenPar d).on (q₁ j) = q₁ j := hon_eq j
        have hRsq : (mlkemRow0GenPar d).Rsq = (q₁ j).Rsq :=
          (congrArg GenPar.Rsq (mlkemKannanGenQuery_par_eq d j.2.1.1 j.2.1.2)).symm
        obtain ⟨Λ₀, hFin, hDec, f, Δ, ψ, hact, hstate, hout, hwithin⟩ := hsrc_G.near j
        have hwithin' := hwithin.mono (le_of_eq (congrArg (fun x => (eps₁ (1 * 256 + (d + 1) * 256) x : ℝ)) hRsq))
        have hcast : ∀ (q' : GenQuery (1 * 256 + (d + 1) * 256) (ModCoord (d + 1) 1 256))
            (hq : q' = q₁ j) (v' : q'.Valid) (Δ' : Sieve.Representation q'.Γ Λ₀)
            (e' : q'.Γ ≃ F2.V nG),
            (∀ g, Restricts f f (Δ'.act g)
              (((mlkemRow0GenPar d).on (q₁ j)).action (mlkemRow0MaxBits d)
                ((mlkemRow0GenPar d).on (q₁ j)).bases ((mlkemRow0GenPar d).on (q₁ j)).x
                ((mlkemRow0GenPar d).on (q₁ j)).ε nG (e' g)).mat) →
            Stab.Within Δ' v'.setup.barHom.range (eps₁ (1 * 256 + (d + 1) * 256) (q₁ j).Rsq) ψ →
            ∃ Δ₀ : Sieve.Representation (q₁ j).Γ Λ₀,
              (∀ g, Restricts f f (Δ₀.act g)
                (((mlkemRow0GenPar d).on (q₁ j)).action (mlkemRow0MaxBits d)
                  ((mlkemRow0GenPar d).on (q₁ j)).bases ((mlkemRow0GenPar d).on (q₁ j)).x
                  ((mlkemRow0GenPar d).on (q₁ j)).ε nG ((Equiv.cast (congrArg GenQuery.Γ hq.symm)).trans e' g)).mat) ∧
              Stab.Within Δ₀
                ((mlkemPublicGenQuery_validSplit (by omega) (by omega)
                  (mlkemAugMatrix j.2.1.1 j.2.1.2)).toValid).setup.barHom.range
                (eps₁ (1 * 256 + (d + 1) * 256) (q₁ j).Rsq) ψ := by
          rintro q' rfl v' Δ' e' hact' hw'
          exact ⟨Δ', fun g => by simpa using hact' g, hw'⟩
        obtain ⟨Δ₀, hact₀, hw₀⟩ := hcast _ heq (hfam.valid j) Δ
          ((hfam.valid j).setup.code (hfam.valid j).adapted (hfam.valid j).n_eq) hact hwithin'
        exact ⟨Λ₀, hFin, hDec, f, Δ₀, ψ, hact₀, hstate, hout, hw₀⟩ }
  have hι_poly : Poly (Q.on fun _ => F2.V n_U) fun p =>
      e_G p.1 (mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix p.1.2.1.1 p.1.2.1.2) (e_U.symm p.2.1)) := by
    have hpair : Poly (Q.on fun _ => F2.V n_U) (fun p => (p.1.2.1, p.2.1)) :=
      hvar_all.weaken.mk Poly.var
    exact poly_of_fintype (β := F2.V nG) hpair fun kb : MLKEMRow0Key d × F2.V n_U =>
      e_G ⟨(), kb.1, trivial⟩ (mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix kb.1.1 kb.1.2) (e_U.symm kb.2))
  have hpost_poly : Poly (Q.on fun _ => List (F2.V n_U))
      fun p => (q₁ p.1).partTwo (p.2.1.map fun b => unitaryLiftM1 d (e_U.symm b)) := by
    have hsingle : Poly ((Q.on fun _ => List (F2.V n_U)).ext (fun _ => F2.V n_U) fun i x => x ∈ i.2.1)
        fun p => (q₁ p.1.1).partTwo [unitaryLiftM1 d (e_U.symm p.2.1)] := by
      have hpair : Poly ((Q.on fun _ => List (F2.V n_U)).ext (fun _ => F2.V n_U) fun i x => x ∈ i.2.1)
          (fun p => (p.1.1.2.1, p.2.1)) :=
        hvar_all.weaken.weaken.mk Poly.var
      exact poly_of_fintype hpair fun kb : MLKEMRow0Key d × F2.V n_U =>
        (mlkemKannanGenQuery kb.1.1 kb.1.2).partTwo [unitaryLiftM1 d (e_U.symm kb.2)]
    have hmap : Poly (Q.on fun _ => List (F2.V n_U))
        fun p => p.2.1.map fun b => (q₁ p.1).partTwo [unitaryLiftM1 d (e_U.symm b)] :=
      Poly.var.list_map hsingle
    exact hmap.list_flatten.congr fun p => (partTwo_map_eq_flatten (q₁ p.1) (fun b => unitaryLiftM1 d (e_U.symm b)) p.2.1).symm
  -- 4. Invoke `mlkem_unitary_stage2_splitting_ctrial`
  obtain ⟨hcopies_lt, hcount, hctrial, hout⟩ :=
    mlkem_unitary_stage2_splitting_ctrial hd2 hd4 hfam.fine
      (fun j => j.2.1.1) (fun j => j.2.1.2)
      hsrc_G' e_U hser hcase hmu_pos hmu_le hcomp hι_poly
      hfam.form hfam.L.leafCount hfam.basis hpost_poly
  exact ⟨n_U, e_U, μ, φ, _, inferInstance, _, _, hcopies_lt, hcount, hctrial, hout⟩

end QL.MLKEMn256
