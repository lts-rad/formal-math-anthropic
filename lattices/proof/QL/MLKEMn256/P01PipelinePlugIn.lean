/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.InstanceEndToEnd
public import QL.P01.Adjoint.Decomposition.Staged
import Mathlib.Tactic

/-!
# Direct Plug-In of `centralTower` and `amortizedTower` Into `P01`'s Public-Only `Adjoint` Pipeline

Direct composition into `P01`'s own public-only hidden-subgroup reduction (`QL.Pair.GenFamily.readOut`
and `QL.Pair.splitting_law` in `proof/QL/P01/Adjoint/Decomposition/Staged.lean`):

1. **`centralTower_into_p01_readOut`**: Plugs `centralTower_finds_generators` directly into
   `P01`'s `GenFamily.readOut` on the genuine public automorphism subgroup `(setup j).barHom.range`
   (zero `s` or `e` anywhere in the definition), returning `ReturnsFew K`.
2. **`amortizedTower_into_p01_readOut`**: Plugs `amortizedTower_finds_generators` directly into
   `P01`'s `GenFamily.readOut` on `(setup j).barHom.range`, returning `ReturnsFew K`.
3. **`generators_into_p01_splitting`**: Composes `ReturnsFew` output directly with `P01`'s
   `QL.Pair.splitting_law`, producing `Splits S L N Ω (K'.map spans)` (the canonical filtration
   that feeds into `QL.MLWE.prob_listDecode`).
-/

@[expose] public section

namespace QL.MLKEMn256

open QL QL.Stab QL.Pair QL.Adjoint QL.F2 Finset
open scoped Pointwise

/-! ## 1. Direct Plug-In of `centralTower` Into `P01`'s `GenFamily.readOut` -/

/-- **Plugging `centralTower` Directly Into `P01`'s `GenFamily.readOut`**:
For any public `GenFamily β P q` whose series is central and whose base preparation `start j`
satisfies `start.Near (regular code) (setup j).barHom.range (δ₀ j)` with total error `< 1 / 4`,
running `centralTower` inside `Strings.find` and passing its output to `P01`'s `GenFamily.readOut`
yields `ReturnsFew K` on the genuine public automorphism subgroup `OrthQ S L Ω (2 • rr L N Ω)`. -/
theorem centralTower_into_p01_readOut [Extra]
    {Q : QCtx} {r β : Q.par.ι → ℕ} {P : Q.par.ι → GenPar}
    {ι : Q.all.ι → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Enumeration (ι j)]
    [∀ j, Enc (ι j)] [∀ j, Enc.Injective (ι j)] {q : ∀ j, GenQuery (r (Q.π j)) (ι j)}
    (h : GenFamily β P q)
    (bases : Poly Q.all fun j => ((P (Q.π j)).on (q j)).bases)
    {𝔮 : ∀ j, Submodule ℤ (Matrix (ι j) (ι j) ℚ)}
    (first : ∀ j, 𝔮 j = ((P (Q.π j)).on (q j)).term 0)
    (setup : ∀ j, Setup (q j).S (q j).L (q j).N (endStr (q j).Ω) (𝔮 j) (kap (P (Q.π j)).Rsq))
    {D n N : Q.par.ι → ℕ}
    {x : ∀ j, Fin (D (Q.π j)) → Matrix (ι j) (ι j) ℚ} {ε : ∀ j, Fin (D (Q.π j)) → ℕ}
    (adapted : ∀ j, Adapted (rr (q j).L (q j).N (endStr (q j).Ω)) (𝔮 j) (x j) (ε j))
    (len : ∀ j, n (Q.π j) = kap (P (Q.π j)).Rsq * D (Q.π j) -
      dimTwo (rr (q j).L (q j).N (endStr (q j).Ω)) (𝔮 j))
    (hD : PBd Q.par D) (hx : Poly Q.all x) (hε : Poly Q.all ε)
    (low : Low Q.all fun j => flat (x j))
    {ℓ : Q.all.ι → ℕ} {μ : Q.all.ι → ℕ → ℕ}
    {S : ∀ j, ℕ → Subgroup ↥(Gam (q j).L (((2 : ℤ) ^ kap (P (Q.π j)).Rsq) • (q j).N) (𝔮 j))}
    {φ : ∀ j l, V (μ j l) → ↥(Gam (q j).L (((2 : ℤ) ^ kap (P (Q.π j)).Rsq) • (q j).N) (𝔮 j))}
    (hS : ∀ j, IsSeries (ℓ j) (μ j) (S j) (φ j))
    (hC : ∀ j, ∀ l < ℓ j, Central (S j l) (S j (l + 1)))
    {start : ∀ j, Preparation (V (n (Q.π j)))} {δ₀ : Q.all.ι → ℝ}
    (hstart : ∀ j, (start j).Near (regular ((setup j).code (adapted j) (len j)))
      (setup j).barHom.range (δ₀ j))
    (partOne : CTrial Q N (fun _ => 0) fun j =>
      let e := (setup j).code (adapted j) (len j)
      (Strings.of e).find (ℓ j) (fun l z => e (φ j l z)) (centralTower e (ℓ j) (φ j) (start j)))
    (small : ∀ j, 1 / 16 + muBar (ℓ j) (μ j) * ∑ l ∈ Finset.range (ℓ j),
      (1 + muBelow (μ j) l) * ((towerWidth (μ j) (ℓ j) (ℓ j - 1 - l) : ℕ) * δ₀ j) < 1 / 4)
    (few : ∀ j, muBelow (μ j) (ℓ j) ≤ muSum (P (Q.π j)).D (P (Q.π j)).μ (P (Q.π j)).Rsq) :
    let R j :=
      let e := (setup j).code (adapted j) (len j)
      (Strings.of e).find (ℓ j) (fun l z => e (φ j l z)) (centralTower e (ℓ j) (φ j) (start j))
    let whole j := (R j).bind (((P (Q.π j)).on (q j)).readOut ((P (Q.π j)).on (q j)).bases.2 (x j) (ε j))
    CTrial Q N (fun _ => 0) whole ∧ ∀ j, ∃ K, (whole j).HasLaw K ∧ ((P (Q.π j)).on (q j)).ReturnsFew K :=
  h.readOut bases first setup adapted len hD hx hε low partOne
    (fun j => centralTower_finds_generators ((setup j).code (adapted j) (len j)) (hS j) (hC j) (hstart j))
    small few

/-! ## 2. Direct Plug-In of `amortizedTower` Into `P01`'s `GenFamily.readOut` -/

/-- **Plugging `amortizedTower` Directly Into `P01`'s `GenFamily.readOut`**:
Same public-only `P01` `GenFamily.readOut` socket, driven by `amortizedTower` with per-level
amortized width `w j l` (e.g. `w = 346` instead of `689`). -/
theorem amortizedTower_into_p01_readOut [Extra]
    {Q : QCtx} {r β : Q.par.ι → ℕ} {P : Q.par.ι → GenPar}
    {ι : Q.all.ι → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Enumeration (ι j)]
    [∀ j, Enc (ι j)] [∀ j, Enc.Injective (ι j)] {q : ∀ j, GenQuery (r (Q.π j)) (ι j)}
    (h : GenFamily β P q)
    (bases : Poly Q.all fun j => ((P (Q.π j)).on (q j)).bases)
    {𝔮 : ∀ j, Submodule ℤ (Matrix (ι j) (ι j) ℚ)}
    (first : ∀ j, 𝔮 j = ((P (Q.π j)).on (q j)).term 0)
    (setup : ∀ j, Setup (q j).S (q j).L (q j).N (endStr (q j).Ω) (𝔮 j) (kap (P (Q.π j)).Rsq))
    {D n N : Q.par.ι → ℕ}
    {x : ∀ j, Fin (D (Q.π j)) → Matrix (ι j) (ι j) ℚ} {ε : ∀ j, Fin (D (Q.π j)) → ℕ}
    (adapted : ∀ j, Adapted (rr (q j).L (q j).N (endStr (q j).Ω)) (𝔮 j) (x j) (ε j))
    (len : ∀ j, n (Q.π j) = kap (P (Q.π j)).Rsq * D (Q.π j) -
      dimTwo (rr (q j).L (q j).N (endStr (q j).Ω)) (𝔮 j))
    (hD : PBd Q.par D) (hx : Poly Q.all x) (hε : Poly Q.all ε)
    (low : Low Q.all fun j => flat (x j))
    {ℓ : Q.all.ι → ℕ} {μ : Q.all.ι → ℕ → ℕ}
    {S : ∀ j, ℕ → Subgroup ↥(Gam (q j).L (((2 : ℤ) ^ kap (P (Q.π j)).Rsq) • (q j).N) (𝔮 j))}
    {φ : ∀ j l, V (μ j l) → ↥(Gam (q j).L (((2 : ℤ) ^ kap (P (Q.π j)).Rsq) • (q j).N) (𝔮 j))}
    (hS : ∀ j, IsSeries (ℓ j) (μ j) (S j) (φ j))
    {step : ∀ j, ℕ → Preparation (V (n (Q.π j))) → Preparation (V (n (Q.π j)))}
    {w : Q.all.ι → ℕ → ℕ}
    {start : ∀ j, Preparation (V (n (Q.π j)))} {δ₀ : Q.all.ι → ℝ}
    (hstart : ∀ j, (start j).Near (regular ((setup j).code (adapted j) (len j)))
      (setup j).barHom.range (δ₀ j))
    (hnear : ∀ j, ∀ l < ℓ j, ∀ P δ,
      P.Near (regular ((setup j).code (adapted j) (len j))) ((setup j).barHom.range ⊔ S j (l + 1)) δ →
      (step j l P).Near (regular ((setup j).code (adapted j) (len j)))
        ((setup j).barHom.range ⊔ S j l) ((w j l : ℕ) * δ))
    (partOne : CTrial Q N (fun _ => 0) fun j =>
      let e := (setup j).code (adapted j) (len j)
      (Strings.of e).find (ℓ j) (fun l z => e (φ j l z)) (amortizedTower (step j) (ℓ j) (start j)))
    (small : ∀ j, 1 / 16 + muBar (ℓ j) (μ j) * ∑ l ∈ Finset.range (ℓ j),
      (1 + muBelow (μ j) l) * ((amortizedWidth (w j) (ℓ j) (ℓ j - 1 - l) : ℕ) * δ₀ j) < 1 / 4)
    (few : ∀ j, muBelow (μ j) (ℓ j) ≤ muSum (P (Q.π j)).D (P (Q.π j)).μ (P (Q.π j)).Rsq) :
    let R j :=
      let e := (setup j).code (adapted j) (len j)
      (Strings.of e).find (ℓ j) (fun l z => e (φ j l z)) (amortizedTower (step j) (ℓ j) (start j))
    let whole j := (R j).bind (((P (Q.π j)).on (q j)).readOut ((P (Q.π j)).on (q j)).bases.2 (x j) (ε j))
    CTrial Q N (fun _ => 0) whole ∧ ∀ j, ∃ K, (whole j).HasLaw K ∧ ((P (Q.π j)).on (q j)).ReturnsFew K :=
  h.readOut bases first setup adapted len hD hx hε low partOne
    (fun j => amortizedTower_finds_generators ((setup j).code (adapted j) (len j))
      (hS j) (hstart j) (hnear j))
    small few

/-! ## 3. Composing `ReturnsFew` Directly With `P01`'s `splitting_law` -/

/-- **From `ReturnsFew` to `Splits` (Canonical Filtration)**:
Directly connects any `𝒢` satisfying `HasLaw K` + `ok` + `gen` + `few` (as produced by
`GenFamily.readOut`) into `P01`'s `QL.Pair.splitting_law`. -/
theorem generators_into_p01_splitting {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι]
    {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)} {Ω : EndStr ι}
    {𝒢 : Trial (List (Matrix ι ι ℚ))} {K} {n : ℕ}
    (hP : IsPair S N L) (hΩ : Ω.Single) (law : 𝒢.HasLaw K)
    (ok : ∀ l ∈ K.support, AllIn l (OrthQ S L Ω ((2 : ℤ) • rr L N Ω)))
    (gen : 3 / 4 ≤ K.prob {l | Generates l (OrthQ S L Ω ((2 : ℤ) • rr L N Ω))})
    (few : ∀ l ∈ K.support, l.length ≤ n) :
    ∃ K', (splittingTrial n L 𝒢).HasLaw K' ∧ Splits S L N Ω (K'.map spans) :=
  QL.Pair.splitting_law hP hΩ law ok gen few

/-! ## 4. Exact `P01` `QL.Adjoint` Parameters (`kap`, `len`, `ww`, `sz`) & Central `IsSeries` for All Three NIST ML-KEM Sets -/

private lemma kap_eq_of_bounds {Rsq : ℚ} {k : ℕ} (hR : 1 ≤ Rsq) (hk7 : 7 ≤ k)
    (hlo : ((2 ^ (k - 1) : ℕ) : ℝ) < 8 * √(Rsq : ℝ))
    (hhi : 8 * √(Rsq : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)) : kap Rsq = k := by
  have hleast := isLeast_kap (Rsq := Rsq) hR
  have hle : kap Rsq ≤ k := hleast.2 ⟨hk7, by simpa using hhi⟩
  have hge : k ≤ kap Rsq := by
    by_contra hlt
    have hkm : kap Rsq ≤ k - 1 := by omega
    have hbound : 8 * √(Rsq : ℝ) ≤ (2 : ℝ) ^ (kap Rsq) := hleast.1.2
    have hpow : (2 : ℝ) ^ (kap Rsq) ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) hkm
    have hcast : ((2 ^ (k - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k - 1) := by push_cast; rfl
    linarith
  omega

/-- Exact `P01` `kap`, `len`, `ww`, and `sz` (unamortized `centralTower` and amortized basis-pool)
for subsampled `ML-KEM-512` (`D = 688, Rsq = 15136`), `ML-KEM-768` (`D = 968, Rsq = 16134`),
and `ML-KEM-1024` (`D = 1264, Rsq = 25280`) in the central case `μ = []`. -/
theorem p01_nist_subsampled_exact_sz :
    -- ML-KEM-512 (subsampled D = 688, Rsq = 15136)
    (kap 15136 = 10 ∧ Adjoint.len [] 15136 = 9 ∧ ww 688 688 [] 15136 = 689 ∧
      sz 688 688 [] 15136 < 2 ^ 101 ∧
      Adjoint.muBar 688 [] 15136 * Adjoint.len [] 15136 * (1 + muSum 688 [] 15136) * 346 ^ (kap 15136 - 2) < 2 ^ 93) ∧
    -- ML-KEM-768 (subsampled D = 968, Rsq = 16134)
    (kap 16134 = 10 ∧ Adjoint.len [] 16134 = 9 ∧ ww 968 968 [] 16134 = 969 ∧
      sz 968 968 [] 16134 < 2 ^ 106 ∧
      Adjoint.muBar 968 [] 16134 * Adjoint.len [] 16134 * (1 + muSum 968 [] 16134) * 486 ^ (kap 16134 - 2) < 2 ^ 98) ∧
    -- ML-KEM-1024 (subsampled D = 1264, Rsq = 25280)
    (kap 25280 = 11 ∧ Adjoint.len [] 25280 = 10 ∧ ww 1264 1264 [] 25280 = 1265 ∧
      sz 1264 1264 [] 25280 < 2 ^ 121 ∧
      Adjoint.muBar 1264 [] 25280 * Adjoint.len [] 25280 * (1 + muSum 1264 [] 25280) * 634 ^ (kap 25280 - 2) < 2 ^ 112) := by
  have hk512 : kap 15136 = 10 := p01_kap_mlkem512_eq_10
  have hk768 : kap 16134 = 10 := kap_eq_of_bounds (by norm_num) (by omega)
    (by have h : (64 : ℝ) < √((16134 : ℚ) : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
    (by have h : √((16134 : ℚ) : ℝ) ≤ 128 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
  have hk1024 : kap 25280 = 11 := kap_eq_of_bounds (by norm_num) (by omega)
    (by have h : (128 : ℝ) < √((25280 : ℚ) : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
    (by have h : √((25280 : ℚ) : ℝ) ≤ 256 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
  refine ⟨⟨hk512, ?_, ?_, ?_, ?_⟩, ⟨hk768, ?_, ?_, ?_, ?_⟩, ⟨hk1024, ?_, ?_, ?_, ?_⟩⟩
  · simp [Adjoint.len, hk512]
  · simp [ww]
  · simp only [sz, Adjoint.len, ww, ww', Adjoint.muBar, muSum, gens, hk512]; decide
  · simp only [Adjoint.len, Adjoint.muBar, muSum, gens, hk512]; decide
  · simp [Adjoint.len, hk768]
  · simp [ww]
  · simp only [sz, Adjoint.len, ww, ww', Adjoint.muBar, muSum, gens, hk768]; decide
  · simp only [Adjoint.len, Adjoint.muBar, muSum, gens, hk768]; decide
  · simp [Adjoint.len, hk1024]
  · simp [ww]
  · simp only [sz, Adjoint.len, ww, ww', Adjoint.muBar, muSum, gens, hk1024]; decide
  · simp only [Adjoint.len, Adjoint.muBar, muSum, gens, hk1024]; decide

/-- Exact `P01` `kap`, `len`, `ww`, and `sz` for full-rank (`D = 2 * k * n`)
`ML-KEM-512` (`D = 1024, Rsq = 30720`), `ML-KEM-768` (`D = 1536, Rsq = 30720`),
and `ML-KEM-1024` (`D = 2048, Rsq = 40960`) in the central case `μ = []`. -/
theorem p01_nist_full_exact_sz :
    (kap 30720 = 11 ∧ sz 1024 1024 [] 30720 < 2 ^ 117 ∧
      Adjoint.muBar 1024 [] 30720 * Adjoint.len [] 30720 * (1 + muSum 1024 [] 30720) * 514 ^ (kap 30720 - 2) < 2 ^ 108) ∧
    (sz 1536 1536 [] 30720 < 2 ^ 124 ∧
      Adjoint.muBar 1536 [] 30720 * Adjoint.len [] 30720 * (1 + muSum 1536 [] 30720) * 770 ^ (kap 30720 - 2) < 2 ^ 115) ∧
    (kap 40960 = 11 ∧ sz 2048 2048 [] 40960 < 2 ^ 128 ∧
      Adjoint.muBar 2048 [] 40960 * Adjoint.len [] 40960 * (1 + muSum 2048 [] 40960) * 1026 ^ (kap 40960 - 2) < 2 ^ 119) := by
  have hk30 : kap 30720 = 11 := kap_eq_of_bounds (by norm_num) (by omega)
    (by have h : (128 : ℝ) < √((30720 : ℚ) : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
    (by have h : √((30720 : ℚ) : ℝ) ≤ 256 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
  have hk40 : kap 40960 = 11 := kap_eq_of_bounds (by norm_num) (by omega)
    (by have h : (128 : ℝ) < √((40960 : ℚ) : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
    (by have h : √((40960 : ℚ) : ℝ) ≤ 256 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        push_cast at h ⊢; linarith)
  refine ⟨⟨hk30, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨hk40, ?_, ?_⟩⟩
  · simp only [sz, Adjoint.len, ww, ww', Adjoint.muBar, muSum, gens, hk30]; decide
  · simp only [Adjoint.len, Adjoint.muBar, muSum, gens, hk30]; decide
  · simp only [sz, Adjoint.len, ww, ww', Adjoint.muBar, muSum, gens, hk30]; decide
  · simp only [Adjoint.len, Adjoint.muBar, muSum, gens, hk30]; decide
  · simp only [sz, Adjoint.len, ww, ww', Adjoint.muBar, muSum, gens, hk40]; decide
  · simp only [Adjoint.len, Adjoint.muBar, muSum, gens, hk40]; decide

/-- Central `IsSeries` for all three NIST ML-KEM parameter sets at their exact `P01` lengths
`ell = len [] Rsq`: `ML-KEM-512` (`ℓ = 9, D = 688`), `ML-KEM-768` (`ℓ = 9, D = 968`), and
`ML-KEM-1024` (`ℓ = 10, D = 1264`). -/
theorem mlkem_all_three_isSeries_central :
    (IsSeries 9 (fun _ => 688) (mlkemSubgroup 688 9) (mlkemLayerMap 688 9) ∧
      ∀ j < 9, Central (mlkemSubgroup 688 9 j) (mlkemSubgroup 688 9 (j + 1))) ∧
    (IsSeries 9 (fun _ => 968) (mlkemSubgroup 968 9) (mlkemLayerMap 968 9) ∧
      ∀ j < 9, Central (mlkemSubgroup 968 9 j) (mlkemSubgroup 968 9 (j + 1))) ∧
    (IsSeries 10 (fun _ => 1264) (mlkemSubgroup 1264 10) (mlkemLayerMap 1264 10) ∧
      ∀ j < 10, Central (mlkemSubgroup 1264 10 j) (mlkemSubgroup 1264 10 (j + 1))) :=
  ⟨mlkemIsSeries (by omega) (by omega),
   mlkemIsSeries (by omega) (by omega),
   mlkemIsSeries (by omega) (by omega)⟩

end QL.MLKEMn256
