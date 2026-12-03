/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.P01PipelinePlugIn
public import QL.MLKEMn256.LRR26SharpenedMLKEM
public import QL.MLKEMn256.ConcreteCryptoCircuit
public import QL.P01.Four.Groups.Steps
public import QL.P01.Adjoint.Decomposition.Groups

/-!
# Real `P01` `Gam` Group, `IsSeries`/`CentralSeries`, `centralTower`, and Exact NIST `sz` Bounds

This module works directly on `P01`'s actual `FrameQuery`, `GroupQuery`, and `GenQuery`
constructions (with group `q.toGen.Γ = Gam q.L (2^κ • q.N) (q.toGen.term 0)` and
`D = Module.finrank ℤ q.toGen.ring = q.r ^ 2`), rather than a stand-in `(ZMod (2^κ))^D` group:

1. **`frameQuery_real_series_and_central`**: Extracts `q.toGen.D = q.r ^ 2`, `q.toGen.μ = []`,
   `Adjoint.len q.toGen.μ q.toGen.Rsq = kap q.RSq - 1`, `Stab.IsSeries`, and `Stab.CentralSeries`
   directly on `q.toGen.Γ` from `FrameQuery.Valid.toGen` and `GenQuery.Valid.series`.
2. **`groupQuery_real_series`**: Extracts `Stab.IsSeries` on `q.toGen.Γ` for `GroupQuery.Valid`
   (with `μ = List.replicate q.steps (Module.finrank ℤ q.ring)`).
3. **`frameQuery_centralTower_finds_generators`**: Instantiates `centralTower` directly on
   `q.toGen.Γ` for any valid `FrameQuery` (discharging `hS` and `hC` unconditionally from
   `h.toGen.toValid.series`), yielding `FindsGenerators` for `h.toGen.toValid.H` and the exact
   `Strings.copies_find` copy count.
4. **`p01_real_nist_mlkem_sz_bounds`**: Proves exact `QL.Adjoint.sz` bounds at the real `P01`
   dimensions (`D = r_lat ^ 2`, `Rsq = (12 * r_lat) ^ 2` for `FrameQuery` and `GroupQuery`, and
   `r_call = 8 * r_lat`, `D = r_call ^ 2`, `Rsq = (96 * r_lat) ^ 4` for `split2Task`) for all three
   NIST ML-KEM parameter sets (`ML-KEM-512`: `r_lat = 1024`, `ML-KEM-768`: `r_lat = 1536`,
   `ML-KEM-1024`: `r_lat = 2048`).
5. **`nist_mlkem_all_three_keyRecovery_at_256_3329`**: Specializes
   `lrr26_sharpened_mlkem_key_recovery` to literal `ML-KEM-512`, `ML-KEM-768`, and `ML-KEM-1024`
   at `n = 256, q = 3329`.
-/

public section

namespace QL.MLKEMn256

open QL.Pair QL.Adjoint QL.Stab QL.F2

/-! ## 1. Real `P01` `IsSeries` & `CentralSeries` on `q.toGen.Γ = Gam q.L (2^κ • q.N) (q.toGen.term 0)` -/

/-- For any valid `P01` `FrameQuery`, `q.toGen` has `D = q.r ^ 2`, `μ = []`,
`Adjoint.len q.toGen.μ q.toGen.Rsq = kap q.RSq - 1`, and satisfies both `Stab.IsSeries` and
`Stab.CentralSeries` directly on `P01`'s actual group `q.toGen.Γ`. -/
theorem frameQuery_real_series_and_central {q : FrameQuery} (h : q.Valid) :
    q.toGen.D = q.r ^ 2 ∧
    q.toGen.μ = [] ∧
    Adjoint.len q.toGen.μ q.toGen.Rsq = kap q.RSq - 1 ∧
    Stab.IsSeries (Adjoint.len q.toGen.μ q.toGen.Rsq) (gens q.toGen.D q.toGen.μ)
      (chainLayer q.toGen.L q.toGen.N (Pair.endStr q.toGen.Ω) (kap q.toGen.Rsq)
        q.toGen.term q.toGen.μ.length) q.toGen.φ ∧
    Stab.CentralSeries (Adjoint.len q.toGen.μ q.toGen.Rsq)
      (chainLayer q.toGen.L q.toGen.N (Pair.endStr q.toGen.Ω) (kap q.toGen.Rsq)
        q.toGen.term q.toGen.μ.length) := by
  have hv : q.toGen.Valid := h.toGen.toValid
  have hμ : q.toGen.μ = [] := rfl
  have hD : q.toGen.D = q.r ^ 2 := rfl
  have hR : q.toGen.Rsq = q.RSq := rfl
  have hser := hv.series
  refine ⟨hD, hμ, ?_, hser.1, hser.2 (by simp [hμ])⟩
  simp [Adjoint.len, hμ, hR]

/-- For any valid `P01` `GroupQuery` (as emitted by `Twostep.twGens`), `q.toGen` has
`μ = List.replicate q.steps (Module.finrank ℤ q.ring)` and satisfies `Stab.IsSeries` directly
on `P01`'s actual group `q.toGen.Γ`. -/
theorem groupQuery_real_series {q : GroupQuery} (h : q.Valid) :
    q.toGen.μ = List.replicate q.steps (Module.finrank ℤ q.ring) ∧
    Stab.IsSeries (Adjoint.len q.toGen.μ q.toGen.Rsq) (gens q.toGen.D q.toGen.μ)
      (chainLayer q.toGen.L q.toGen.N (Pair.endStr q.toGen.Ω) (kap q.toGen.Rsq)
        q.toGen.term q.toGen.μ.length) q.toGen.φ :=
  ⟨rfl, h.toGen.series.1⟩

/-! ## 2. Real `centralTower` Directly on `P01`'s `FrameQuery.toGen.Γ` -/

/-- For any valid `P01` `FrameQuery`, `centralTower` runs directly on `P01`'s actual group
`q.toGen.Γ` (with `hS` and `hC` discharged unconditionally by `frameQuery_real_series_and_central`),
yielding `FindsGenerators` for `h.toGen.toValid.H = h.toGen.toValid.setup.barHom.range` and the
exact `Strings.copies_find` copy bound. -/
theorem frameQuery_centralTower_finds_generators {q : FrameQuery} (h : q.Valid)
    {start : Preparation (F2.V q.toGen.n)} {δ₀ : ℝ} {a : ℕ}
    (hstart : start.Near (regular h.toGen.toValid.code) h.toGen.toValid.H δ₀)
    (once : start.circuit.Applies a 1 1) :
    let ℓ := Adjoint.len q.toGen.μ q.toGen.Rsq
    let μ := gens q.toGen.D q.toGen.μ
    let e := h.toGen.toValid.code
    let copies : ℕ := ∑ l ∈ Finset.range ℓ, Stab.muBar ℓ μ * (1 + muBelow μ l) * towerWidth μ ℓ (ℓ - 1 - l)
    ((Strings.of e).find ℓ (fun j z => e (q.toGen.φ j z))
        (centralTower e ℓ q.toGen.φ start)).circuit.Applies a copies copies ∧
    ∃ K, ((Strings.of e).find ℓ (fun j z => e (q.toGen.φ j z))
        (centralTower e ℓ q.toGen.φ start)).HasLaw K ∧
      FindsGenerators e K h.toGen.toValid.H (muBelow μ ℓ)
        (1 / 16 +
          ((Stab.muBar ℓ μ : ℕ) : ℝ) *
            ∑ l ∈ Finset.range ℓ,
              (1 + (muBelow μ l : ℝ)) *
                ((towerWidth μ ℓ (ℓ - 1 - l) : ℕ) * δ₀)) := by
  have hser := frameQuery_real_series_and_central h
  obtain ⟨_, _, _, hS, hC⟩ := hser
  have hcent : ∀ j < Adjoint.len q.toGen.μ q.toGen.Rsq,
      Central (chainLayer q.toGen.L q.toGen.N (Pair.endStr q.toGen.Ω) (kap q.toGen.Rsq)
        q.toGen.term q.toGen.μ.length j)
        (chainLayer q.toGen.L q.toGen.N (Pair.endStr q.toGen.Ω) (kap q.toGen.Rsq)
          q.toGen.term q.toGen.μ.length (j + 1)) := fun j hj => hC j hj
  exact ⟨centralTower_find_copies h.toGen.toValid.code (Adjoint.len q.toGen.μ q.toGen.Rsq)
      q.toGen.φ once,
    centralTower_finds_generators h.toGen.toValid.code hS hcent hstart⟩

/-! ## 3. Exact `P01` `QL.Adjoint.sz` Bounds at Real `P01` Dimensions (`D = r^2`, `Rsq = (12r)^2` / `(96r)^4`) -/

private lemma kap_eq_of_bounds' {Rsq : ℚ} {k : ℕ} (hR : 1 ≤ Rsq) (hk7 : 7 ≤ k)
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

/-- Helper: elementary upper bound `sz r D [] Rsq < 2 ^ (c + b * (k - 2))`. -/
private lemma sz_nil_lt_pow {r D k b c : ℕ} {Rsq : ℚ}
    (hk : kap Rsq = k) (hD : D + 1 ≤ 2 ^ b)
    (hpref : Adjoint.muBar D [] Rsq * (k - 1) * (1 + (k - 1) * D) < 2 ^ c) :
    sz r D [] Rsq < 2 ^ (c + b * (k - 2)) := by
  have hlen : Adjoint.len [] Rsq = k - 1 := by simp [Adjoint.len, hk]
  have hsum : muSum D [] Rsq = (k - 1) * D := by simp [muSum, hlen, gens]
  have hww : ww r D [] Rsq = D + 1 := by simp [ww]
  have hww' : ww' r D [] Rsq = 1 := by simp [ww']
  rw [sz, hlen, hsum, hww, hww', hk, mul_one, pow_add, pow_mul]
  have hpow : (D + 1) ^ (k - 2) ≤ (2 ^ b) ^ (k - 2) := Nat.pow_le_pow_left hD _
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpref (Nat.pow_pos (by omega)))
    (Nat.mul_le_mul_left _ hpow)

/-- Helper: elementary upper bound `sz r D (List.replicate s D) Rsq < 2 ^ (c + b * (s + k - 2))`. -/
private lemma sz_rep_lt_pow {r D s k b c : ℕ} {Rsq : ℚ}
    (hs : 1 ≤ s) (hk2 : 2 ≤ k) (hDpos : 0 < D) (hk : kap Rsq = k) (hW : D + dd r Rsq ≤ 2 ^ b)
    (hpref : Adjoint.muBar D (List.replicate s D) Rsq * (s + k - 1) * (1 + (s + k - 1) * D) < 2 ^ c) :
    sz r D (List.replicate s D) Rsq < 2 ^ (c + b * (s + k - 2)) := by
  have hne : (List.replicate s D).length ≠ 0 := by simp; omega
  have hlen : Adjoint.len (List.replicate s D) Rsq = s + k - 1 := by
    simp [Adjoint.len, hk]
  have hsum : muSum D (List.replicate s D) Rsq = (s + k - 1) * D := by
    simp [muSum, hlen, gens]
  have hww : ww r D (List.replicate s D) Rsq = D + dd r Rsq := by
    simp only [ww, hne, ↓reduceIte]
  have hww' : ww' r D (List.replicate s D) Rsq = (D + dd r Rsq) ^ s := by
    simp only [ww', hne, ↓reduceIte, hww, List.tail_replicate, List.map_replicate, List.prod_replicate]
    rw [← pow_succ']
    congr 1; omega
  have hpos : 0 < (D + dd r Rsq) ^ (s + k - 2) := Nat.pow_pos (by omega)
  have hsz : sz r D (List.replicate s D) Rsq =
      Adjoint.muBar D (List.replicate s D) Rsq * (s + k - 1) * (1 + (s + k - 1) * D) *
        (D + dd r Rsq) ^ (s + k - 2) := by
    rw [sz, hlen, hsum, hww, hww', hk, mul_assoc, ← pow_add]
    congr 2; omega
  rw [hsz, pow_add, pow_mul]
  have hpow : (D + dd r Rsq) ^ (s + k - 2) ≤ (2 ^ b) ^ (s + k - 2) := Nat.pow_le_pow_left hW _
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpref hpos)
    (Nat.mul_le_mul_left _ hpow)

private lemma gens_replicate (D s j : ℕ) : gens D (List.replicate s D) j = D := by
  simp only [gens]
  by_cases hj : j < s
  · simp [hj]
  · simp [hj]

private lemma muBar_le_of_gens_eq {D : ℕ} {μ : List ℕ} {Rsq : ℚ} {L C : ℕ}
    (hlen : Adjoint.len μ Rsq = L) (hgens : ∀ j, gens D μ j = D)
    (hclog : 16 * L * (1 + L * D) ≤ 2 ^ C) :
    Adjoint.muBar D μ Rsq ≤ D + C := by
  have hsup : (Finset.range L).sup (gens D μ) ≤ D := Finset.sup_le fun j _ => (hgens j).le
  have hsum : muSum D μ Rsq = L * D := by simp [muSum, hlen, hgens]
  have hc : Nat.clog 2 (16 * L * (1 + L * D)) ≤ C := (Nat.clog_le_iff_le_pow (by omega)).2 hclog
  rw [Adjoint.muBar, hlen, hsum]
  omega

/-- Exact `P01` `kap` and `sz` upper bounds at the real `P01` dimensions (`D = r_lat ^ 2`,
`Rsq = (12 * r_lat) ^ 2` for `FrameQuery` and `GroupQuery`, and `r_call = 8 * r_lat`,
`D = r_call ^ 2`, `Rsq = (96 * r_lat) ^ 4` for `split2Task`) for all three NIST ML-KEM
parameter sets (`r_lat = (k + k) * 256 = 1024, 1536, 2048`). -/
theorem p01_real_nist_mlkem_sz_bounds :
    -- ML-KEM-512 (r_lat = 1024)
    (kap (((12 * 1024 : ℕ) : ℚ) ^ 2) = 17 ∧
      sz 1024 (1024 ^ 2) [] (((12 * 1024 : ℕ) : ℚ) ^ 2) < 2 ^ 364 ∧
      sz 1024 (1024 ^ 2) (List.replicate 11 (1024 ^ 2)) (((12 * 1024 : ℕ) : ℚ) ^ 2) < 2 ^ 596 ∧
      kap (((96 * 1024 : ℕ) : ℚ) ^ 4) = 37 ∧
      sz (8 * 1024) ((8 * 1024) ^ 2) [] (((96 * 1024 : ℕ) : ℚ) ^ 4) < 2 ^ 1008) ∧
    -- ML-KEM-768 (r_lat = 1536)
    (kap (((12 * 1536 : ℕ) : ℚ) ^ 2) = 18 ∧
      sz 1536 (1536 ^ 2) [] (((12 * 1536 : ℕ) : ℚ) ^ 2) < 2 ^ 404 ∧
      sz 1536 (1536 ^ 2) (List.replicate 11 (1536 ^ 2)) (((12 * 1536 : ℕ) : ℚ) ^ 2) < 2 ^ 648 ∧
      kap (((96 * 1536 : ℕ) : ℚ) ^ 4) = 38 ∧
      sz (8 * 1536) ((8 * 1536) ^ 2) [] (((96 * 1536 : ℕ) : ℚ) ^ 4) < 2 ^ 1074) ∧
    -- ML-KEM-1024 (r_lat = 2048)
    (kap (((12 * 2048 : ℕ) : ℚ) ^ 2) = 18 ∧
      sz 2048 (2048 ^ 2) [] (((12 * 2048 : ℕ) : ℚ) ^ 2) < 2 ^ 421 ∧
      sz 2048 (2048 ^ 2) (List.replicate 12 (2048 ^ 2)) (((12 * 2048 : ℕ) : ℚ) ^ 2) < 2 ^ 699 ∧
      kap (((96 * 2048 : ℕ) : ℚ) ^ 4) = 39 ∧
      sz (8 * 2048) ((8 * 2048) ^ 2) [] (((96 * 2048 : ℕ) : ℚ) ^ 4) < 2 ^ 1141) := by
  have hsqrt_sq : ∀ (m : ℕ), √(((m : ℚ) ^ 2 : ℚ) : ℝ) = (m : ℝ) := fun m => by
    push_cast; exact Real.sqrt_sq (Nat.cast_nonneg m)
  have hsqrt_p4 : ∀ (m : ℕ), √(((m : ℚ) ^ 4 : ℚ) : ℝ) = (m : ℝ) ^ 2 := fun m => by
    have h : (((m : ℚ) ^ 4 : ℚ) : ℝ) = ((m : ℝ) ^ 2) ^ 2 := by push_cast; ring
    rw [h, Real.sqrt_sq (by positivity)]
  have hk512 : kap (((12 * 1024 : ℕ) : ℚ) ^ 2) = 17 := kap_eq_of_bounds' (by norm_num) (by omega)
    (by rw [hsqrt_sq]; norm_num) (by rw [hsqrt_sq]; norm_num)
  have hk512s : kap (((96 * 1024 : ℕ) : ℚ) ^ 4) = 37 := kap_eq_of_bounds' (by norm_num) (by omega)
    (by rw [hsqrt_p4]; norm_num) (by rw [hsqrt_p4]; norm_num)
  have hk768 : kap (((12 * 1536 : ℕ) : ℚ) ^ 2) = 18 := kap_eq_of_bounds' (by norm_num) (by omega)
    (by rw [hsqrt_sq]; norm_num) (by rw [hsqrt_sq]; norm_num)
  have hk768s : kap (((96 * 1536 : ℕ) : ℚ) ^ 4) = 38 := kap_eq_of_bounds' (by norm_num) (by omega)
    (by rw [hsqrt_p4]; norm_num) (by rw [hsqrt_p4]; norm_num)
  have hk1024 : kap (((12 * 2048 : ℕ) : ℚ) ^ 2) = 18 := kap_eq_of_bounds' (by norm_num) (by omega)
    (by rw [hsqrt_sq]; norm_num) (by rw [hsqrt_sq]; norm_num)
  have hk1024s : kap (((96 * 2048 : ℕ) : ℚ) ^ 4) = 39 := kap_eq_of_bounds' (by norm_num) (by omega)
    (by rw [hsqrt_p4]; norm_num) (by rw [hsqrt_p4]; norm_num)
  refine ⟨⟨hk512, ?_, ?_, hk512s, ?_⟩, ⟨hk768, ?_, ?_, hk768s, ?_⟩, ⟨hk1024, ?_, ?_, hk1024s, ?_⟩⟩
  · -- ML-KEM-512 FrameQuery
    have hmb : Adjoint.muBar (1024 ^ 2) [] (((12 * 1024 : ℕ) : ℚ) ^ 2) ≤ 1024 ^ 2 + 64 :=
      muBar_le_of_gens_eq (L := 16) (by rw [Adjoint.len, hk512]; rfl) (fun _ => rfl) (by norm_num)
    exact (sz_nil_lt_pow (b := 21) (c := 49) hk512 (by norm_num)
      (calc _ ≤ (1024 ^ 2 + 64) * (17 - 1) * (1 + (17 - 1) * 1024 ^ 2) := by gcongr
        _ < 2 ^ 49 := by norm_num)).trans_le (Nat.pow_le_pow_right (by omega) (by norm_num))
  · -- ML-KEM-512 GroupQuery
    have hmb : Adjoint.muBar (1024 ^ 2) (List.replicate 11 (1024 ^ 2)) (((12 * 1024 : ℕ) : ℚ) ^ 2) ≤ 1024 ^ 2 + 64 :=
      muBar_le_of_gens_eq (L := 27) (by rw [Adjoint.len, hk512]; rfl) (gens_replicate _ _) (by norm_num)
    have hlam : lam 1024 (((12 * 1024 : ℕ) : ℚ) ^ 2) ≤ 26 :=
      (Nat.clog_le_iff_le_pow (by omega)).2 (by norm_num)
    exact (sz_rep_lt_pow (b := 21) (c := 50) (by omega) (by omega) (by norm_num) hk512
      (calc 1024 ^ 2 + dd 1024 (((12 * 1024 : ℕ) : ℚ) ^ 2)
          ≤ 1024 ^ 2 + 512 * 26 ^ 2 := by simp only [dd]; gcongr; norm_num
        _ ≤ 2 ^ 21 := by norm_num)
      (calc _ ≤ (1024 ^ 2 + 64) * (11 + 17 - 1) * (1 + (11 + 17 - 1) * 1024 ^ 2) := by gcongr
        _ < 2 ^ 50 := by norm_num)).trans_le (Nat.pow_le_pow_right (by omega) (by norm_num))
  · -- ML-KEM-512 split2Task-scale
    have hmb : Adjoint.muBar ((8 * 1024) ^ 2) [] (((96 * 1024 : ℕ) : ℚ) ^ 4) ≤ (8 * 1024) ^ 2 + 64 :=
      muBar_le_of_gens_eq (L := 36) (by rw [Adjoint.len, hk512s]; rfl) (fun _ => rfl) (by norm_num)
    exact (sz_nil_lt_pow (b := 27) (c := 63) hk512s (by norm_num)
      (calc _ ≤ ((8 * 1024) ^ 2 + 64) * (37 - 1) * (1 + (37 - 1) * (8 * 1024) ^ 2) := by gcongr
        _ < 2 ^ 63 := by norm_num)).trans_le (Nat.pow_le_pow_right (by omega) (by norm_num))
  · -- ML-KEM-768 FrameQuery
    have hmb : Adjoint.muBar (1536 ^ 2) [] (((12 * 1536 : ℕ) : ℚ) ^ 2) ≤ 1536 ^ 2 + 64 :=
      muBar_le_of_gens_eq (L := 17) (by rw [Adjoint.len, hk768]; rfl) (fun _ => rfl) (by norm_num)
    exact (sz_nil_lt_pow (b := 22) (c := 52) hk768 (by norm_num)
      (calc _ ≤ (1536 ^ 2 + 64) * (18 - 1) * (1 + (18 - 1) * 1536 ^ 2) := by gcongr
        _ < 2 ^ 52 := by norm_num)).trans_le (Nat.pow_le_pow_right (by omega) (by norm_num))
  · -- ML-KEM-768 GroupQuery
    have hmb : Adjoint.muBar (1536 ^ 2) (List.replicate 11 (1536 ^ 2)) (((12 * 1536 : ℕ) : ℚ) ^ 2) ≤ 1536 ^ 2 + 64 :=
      muBar_le_of_gens_eq (L := 28) (by rw [Adjoint.len, hk768]; rfl) (gens_replicate _ _) (by norm_num)
    have hlam : lam 1536 (((12 * 1536 : ℕ) : ℚ) ^ 2) ≤ 28 :=
      (Nat.clog_le_iff_le_pow (by omega)).2 (by norm_num)
    exact (sz_rep_lt_pow (b := 22) (c := 54) (by omega) (by omega) (by norm_num) hk768
      (calc 1536 ^ 2 + dd 1536 (((12 * 1536 : ℕ) : ℚ) ^ 2)
          ≤ 1536 ^ 2 + 512 * 28 ^ 2 := by simp only [dd]; gcongr; norm_num
        _ ≤ 2 ^ 22 := by norm_num)
      (calc _ ≤ (1536 ^ 2 + 64) * (11 + 18 - 1) * (1 + (11 + 18 - 1) * 1536 ^ 2) := by gcongr
        _ < 2 ^ 54 := by norm_num)).trans_le (Nat.pow_le_pow_right (by omega) (by norm_num))
  · -- ML-KEM-768 split2Task-scale
    have hmb : Adjoint.muBar ((8 * 1536) ^ 2) [] (((96 * 1536 : ℕ) : ℚ) ^ 4) ≤ (8 * 1536) ^ 2 + 64 :=
      muBar_le_of_gens_eq (L := 37) (by rw [Adjoint.len, hk768s]; rfl) (fun _ => rfl) (by norm_num)
    exact (sz_nil_lt_pow (b := 28) (c := 66) hk768s (by norm_num)
      (calc _ ≤ ((8 * 1536) ^ 2 + 64) * (38 - 1) * (1 + (38 - 1) * (8 * 1536) ^ 2) := by gcongr
        _ < 2 ^ 66 := by norm_num)).trans_le (Nat.pow_le_pow_right (by omega) (by norm_num))
  · -- ML-KEM-1024 FrameQuery
    have hmb : Adjoint.muBar (2048 ^ 2) [] (((12 * 2048 : ℕ) : ℚ) ^ 2) ≤ 2048 ^ 2 + 64 :=
      muBar_le_of_gens_eq (L := 17) (by rw [Adjoint.len, hk1024]; rfl) (fun _ => rfl) (by norm_num)
    exact (sz_nil_lt_pow (b := 23) (c := 53) hk1024 (by norm_num)
      (calc _ ≤ (2048 ^ 2 + 64) * (18 - 1) * (1 + (18 - 1) * 2048 ^ 2) := by gcongr
        _ < 2 ^ 53 := by norm_num)).trans_le (Nat.pow_le_pow_right (by omega) (by norm_num))
  · -- ML-KEM-1024 GroupQuery
    have hmb : Adjoint.muBar (2048 ^ 2) (List.replicate 12 (2048 ^ 2)) (((12 * 2048 : ℕ) : ℚ) ^ 2) ≤ 2048 ^ 2 + 64 :=
      muBar_le_of_gens_eq (L := 29) (by rw [Adjoint.len, hk1024]; rfl) (gens_replicate _ _) (by norm_num)
    have hlam : lam 2048 (((12 * 2048 : ℕ) : ℚ) ^ 2) ≤ 28 :=
      (Nat.clog_le_iff_le_pow (by omega)).2 (by norm_num)
    exact (sz_rep_lt_pow (b := 23) (c := 55) (by omega) (by omega) (by norm_num) hk1024
      (calc 2048 ^ 2 + dd 2048 (((12 * 2048 : ℕ) : ℚ) ^ 2)
          ≤ 2048 ^ 2 + 512 * 28 ^ 2 := by simp only [dd]; gcongr; norm_num
        _ ≤ 2 ^ 23 := by norm_num)
      (calc _ ≤ (2048 ^ 2 + 64) * (12 + 18 - 1) * (1 + (12 + 18 - 1) * 2048 ^ 2) := by gcongr
        _ < 2 ^ 55 := by norm_num)).trans_le (Nat.pow_le_pow_right (by omega) (by norm_num))
  · -- ML-KEM-1024 split2Task-scale
    have hmb : Adjoint.muBar ((8 * 2048) ^ 2) [] (((96 * 2048 : ℕ) : ℚ) ^ 4) ≤ (8 * 2048) ^ 2 + 64 :=
      muBar_le_of_gens_eq (L := 38) (by rw [Adjoint.len, hk1024s]; rfl) (fun _ => rfl) (by norm_num)
    exact (sz_nil_lt_pow (b := 29) (c := 68) hk1024s (by norm_num)
      (calc _ ≤ ((8 * 2048) ^ 2 + 64) * (39 - 1) * (1 + (39 - 1) * (8 * 2048) ^ 2) := by gcongr
        _ < 2 ^ 68 := by norm_num)).trans_le (Nat.pow_le_pow_right (by omega) (by norm_num))

/-! ## 4. Confirmation That `P01`'s Route Ends at `Minimal.MLKEMLike.keyRecovery` for All Three NIST Sets -/

/-- Specializes `lrr26_sharpened_mlkem_key_recovery` to literal NIST `ML-KEM-512` (`k = 2`),
`ML-KEM-768` (`k = 3`), and `ML-KEM-1024` (`k = 4`) at `n = 256` and `q = 3329`, confirming that
`P01`'s filtration / `GenFamily` / `split2Task` / `groupsTask` pipeline ends at
`Minimal.MLKEMLike.keyRecovery` with bad-key fraction `≤ 2^(-256 / 2^6) = 1 / 16` (`≥ 93.75%`). -/
theorem nist_mlkem_all_three_keyRecovery_at_256_3329 :
    ∃ (P : Minimal.QuantumProgram) (C : ℕ),
      (∀ p ∈ Minimal.MLKEMLike.parameterSets,
        P.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery p 256 3329)
          [256, p.rank] (2 ^ (C * (256 : ℕ).log2 ^ 2)) (2 ^ (-(256 : ℝ) / 2 ^ 6))) := by
  obtain ⟨P, C, hP⟩ := lrr26_sharpened_mlkem_key_recovery
  exact ⟨P, C, fun p hp =>
    hP p hp 256 (by norm_num) (by decide) 3329 ⟨by norm_num, by norm_num⟩ prime_3329⟩

end QL.MLKEMn256
