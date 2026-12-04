/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperDefs.P01.MLKEMn256
public import QL.P01.MLWE.Lattice
public import QL.P01.MLWE.Oracle
public import QL.P01.MLWE.Uniform
public import QLStatement.P01.Text.Two.Keys
public import QL.Minimal.MLKEMLike
import Mathlib.Tactic.NormNum.Prime
import CryptoConsistency.Theorems.Resources
import QL.MLKEMn256.HermiteApprox
import QL.Lattice.ReverseMinkowski.RS24
import QL.Lattice.ReverseMinkowski.Count
import QL.Lattice.Euclid.Volume.Covolume
import QL.P01.MLWE.EndNumbers
import QL.P01.KEM.Key
import QL.P01.KEM.Table
import QL.P01.KEM.Poly
import QL.P01.Main.ModuleLWE
import QL.Lattice.Module.Ideals
import QL.NumberField.Cyclo.Divisors
import Mathlib.Probability.Independence.Integration
import all Init.Data.Nat.Power2.Basic

/-! # `[LRR26]` + Hermite–Mehler–Hubbard–Stratonovich Sharpening of Offline ML-KEM Key Recovery for `n ≥ 2^8 = 256`

Using `QL.MLKEMn256.card_le_choose_38` (degree constant `38` via `HermiteApprox.lean`), fixed-secret
uniqueness (`UniqueAt`), `orderOf (q : ZMod 512) ≥ 2` (`thetaQ ≤ √2`), and `ℓ₂`-ball Chernoff filtering
for `ML-KEM-512` (`5 ‖(s,e)‖² ≤ 9 · 4n`), constructs a `Minimal.QuantumProgram` (using `P01`'s unmodified
machine type and `Minimal.MLKEMLike.keyRecovery` problem definition, with `keyText512Ball` for
`ML-KEM-512`) solving offline key recovery (`oracle := nofun`) across all three FIPS 203 parameter sets
(`ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024`) for every power-of-two `n ≥ 2^8 = 256` and every prime
`q ∈ [13 * n, 2 ^ n]` with uniform bad-key fraction `2^(-n / 2^6)` (`≥ 93.75%` recovery at `n = 256`)
and runtime bound `2 ^ (c * n.log2 ^ 2)` for an existentially quantified `c : ℕ` from `exists_runsTwice`. -/

namespace QL.MLKEMn256

open scoped QL.P01.ModuleLWE
open Crypto Machine _root_.QL.Minimal _root_.QL.Minimal.MLKEMLike MLWE KEM MeasureTheory ProbabilityTheory Real

/-- Sharpened `[LRR26]` symmetric-monomial reverse-Minkowski width `t₀ = √(36 * log (2.72 * (n / 100 + 1)))`,
obtained from `Count.card_le_choose` (`Nat.choose (n + d) d ≤ (2.72 * (n / 100 + 1))^d` for `d ≥ 100`) and shell
ratio `r = 26 / 25` (`100 * (26/25)^2 = 108.16`, `(108.16 + 3) / π < 36` when `n ≥ 2^12`). -/
private noncomputable def tLRR26 (n : ℕ) : ℝ := √(36 * Real.log ((272 / 100 : ℝ) * ((n : ℝ) / 100 + 1)))

private theorem log_sym_base_le {a : ℕ} (ha : 12 ≤ a) :
    Real.log ((272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 100 + 1)) ≤ (6932 / 10000 : ℝ) * ((a - 5 : ℕ) : ℝ) := by
  have h1 : (272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 100 + 1) ≤ (2 : ℝ) ^ (a - 5) := by
    have hpow : (2 ^ 12 : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast Nat.pow_le_pow_right two_pos ha
    have hsplit : (2 : ℝ) ^ a = 32 * (2 : ℝ) ^ (a - 5) := by
      have h5 : 5 + (a - 5) = a := by omega
      calc
        (2 : ℝ) ^ a = (2 : ℝ) ^ (5 + (a - 5)) := by rw [h5]
        _ = (2 : ℝ) ^ 5 * (2 : ℝ) ^ (a - 5) := pow_add 2 5 (a - 5)
        _ = 32 * (2 : ℝ) ^ (a - 5) := by norm_num
    push_cast
    linarith
  have hlog : Real.log ((272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 100 + 1)) ≤ Real.log ((2 : ℝ) ^ (a - 5)) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ 6932 / 10000 := by linarith [Real.log_two_lt_d9]
  nlinarith

private theorem one_le_tLRR26 (a : ℕ) : (1 : ℝ) ≤ tLRR26 (2 ^ a) := by
  unfold tLRR26
  have hge2 : (2 : ℝ) ≤ (272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 100 + 1) := by
    have : (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by positivity
    linarith
  have hlog : Real.log 2 ≤ Real.log ((272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 100 + 1)) :=
    Real.log_le_log (by norm_num) hge2
  have hprod : (1 : ℝ) ≤ 36 * Real.log ((272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 100 + 1)) := by
    linarith [Real.log_two_gt_d9]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (36 * Real.log ((272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 100 + 1))) := Real.sqrt_le_sqrt hprod

private theorem tLRR26_sq_le {a : ℕ} (ha : 12 ≤ a) :
    tLRR26 (2 ^ a) ^ 2 ≤ (25 : ℝ) * ((a - 5 : ℕ) : ℝ) := by
  unfold tLRR26
  have hnonneg : 0 ≤ 36 * Real.log ((272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 100 + 1)) := by
    have h1 : (1 : ℝ) ≤ (272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 100 + 1) := by
      have : (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by positivity
      linarith
    exact mul_nonneg (by norm_num) (Real.log_nonneg h1)
  rw [Real.sq_sqrt hnonneg]
  have ha_nn : (0 : ℝ) ≤ ((a - 5 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith [log_sym_base_le ha]

/-- Elementary binomial upper bound: `(n + d).choose d ≤ (2.72 * (n / 100 + 1)) ^ d` for all `d ≥ 100`. -/
private theorem choose_add_le_pow {n d : ℕ} (hd : 100 ≤ d) :
    (Nat.choose (n + d) d : ℝ) ≤ ((272 / 100 : ℝ) * ((n : ℝ) / 100 + 1)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hdesc : (Nat.choose (n + d) d : ℝ) * (Nat.factorial d : ℝ) ≤ ((n : ℝ) + d) ^ d := by
    have h1 : (n + d).descFactorial d = Nat.factorial d * Nat.choose (n + d) d :=
      Nat.descFactorial_eq_factorial_mul_choose (n + d) d
    have h2 : (n + d).descFactorial d ≤ (n + d) ^ d := Nat.descFactorial_le_pow (n + d) d
    have h3 : Nat.choose (n + d) d * Nat.factorial d ≤ (n + d) ^ d := by
      rw [Nat.mul_comm, ← h1]; exact h2
    exact_mod_cast h3
  have hexp : ((d : ℝ) ^ d) / (Nat.factorial d : ℝ) ≤ (272 / 100 : ℝ) ^ d := by
    have h1 : (d : ℝ) ^ d / (Nat.factorial d : ℝ) ≤ Real.exp (d : ℝ) :=
      Real.pow_div_factorial_le_exp (d : ℝ) hd_pos.le d
    have h2 : Real.exp (d : ℝ) ≤ (272 / 100 : ℝ) ^ d := by
      have he : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
      calc
        Real.exp (d : ℝ) = Real.exp ((d : ℕ) * 1) := by simp
        _ = Real.exp 1 ^ d := Real.exp_nat_mul 1 d
        _ ≤ (272 / 100 : ℝ) ^ d := pow_le_pow_left₀ (Real.exp_pos 1).le he d
    exact h1.trans h2
  have hdiv : (Nat.choose (n + d) d : ℝ) ≤ ((272 / 100 : ℝ) * (((n : ℝ) + d) / d)) ^ d := by
    rw [mul_pow, div_pow ((n : ℝ) + d), ← mul_div_assoc, le_div_iff₀ (pow_pos hd_pos d)]
    have hmul : (Nat.choose (n + d) d : ℝ) * (d : ℝ) ^ d =
        ((Nat.choose (n + d) d : ℝ) * (Nat.factorial d : ℝ)) * ((d : ℝ) ^ d / (Nat.factorial d : ℝ)) := by
      field_simp
    rw [hmul]
    calc
      ((Nat.choose (n + d) d : ℝ) * (Nat.factorial d : ℝ)) * ((d : ℝ) ^ d / (Nat.factorial d : ℝ))
          ≤ ((n : ℝ) + d) ^ d * (272 / 100 : ℝ) ^ d := mul_le_mul hdesc hexp (by positivity) (by positivity)
      _ = (272 / 100 : ℝ) ^ d * ((n : ℝ) + d) ^ d := mul_comm _ _
  refine hdiv.trans (pow_le_pow_left₀ (by positivity) ?_ d)
  have h100 : (100 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hfrac : ((n : ℝ) + d) / d ≤ (n : ℝ) / 100 + 1 := by
    rw [add_div, div_self hd_pos.ne']
    have : (n : ℝ) / (d : ℝ) ≤ (n : ℝ) / 100 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) h100
    linarith
  linarith

/-- Shell-ratio `r = 26/25` (`r² = 676/625`) bound for `n ≥ 2^12` (`B ≥ 64 = 2^6`). -/
private theorem count_mul_weight_le_36 {n : ℕ} {t : ℝ} (hn : 2 ^ 12 ≤ n)
    (wide : 36 * Real.log ((272 / 100 : ℝ) * ((n : ℝ) / 100 + 1)) ≤ t ^ 2) (i : ℕ) :
    let d := ⌊100 * (((26 / 25 : ℝ) ^ (i + 1)) ^ 2)⌋₊
    2 * (Nat.choose (n + d) d : ℝ) *
      Real.exp (-Real.pi * (t ^ 2 * (676 / 625 : ℝ) ^ i)) ≤ 1 / 4 * (1 / 2 : ℝ) ^ i := by
  intro d
  set B : ℝ := (272 / 100 : ℝ) * ((n : ℝ) / 100 + 1)
  have hn_real : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hB_ge64 : (64 : ℝ) ≤ B := by dsimp only [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hq_pos : (0 : ℝ) < (676 / 625 : ℝ) ^ i := by positivity
  have hd_ge100 : 100 ≤ d := by
    apply Nat.le_floor
    have hge1 : (1 : ℝ) ≤ (26 / 25 : ℝ) ^ (i + 1) := one_le_pow₀ (by norm_num)
    have hsq1 : (1 : ℝ) ≤ ((26 / 25 : ℝ) ^ (i + 1)) ^ 2 := one_le_pow₀ hge1
    linarith
  have hfloor : (d : ℝ) ≤ (2704 / 25 : ℝ) * (676 / 625 : ℝ) ^ i := by
    have hle := Nat.floor_le (show 0 ≤ 100 * (((26 / 25 : ℝ) ^ (i + 1)) ^ 2) by positivity)
    have heq : 100 * (((26 / 25 : ℝ) ^ (i + 1)) ^ 2) = (2704 / 25 : ℝ) * (676 / 625 : ℝ) ^ i := by
      have h1 : ((26 / 25 : ℝ) ^ (i + 1)) ^ 2 = (676 / 625 : ℝ) * (676 / 625 : ℝ) ^ i := by
        rw [pow_succ (26 / 25 : ℝ) i, mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
        norm_num
        ring
      rw [h1]; ring
    linarith
  set m : ℕ := (i + 3) / 6 + 1
  have hm_le : (m : ℝ) ≤ 3 * (676 / 625 : ℝ) ^ i := by
    have hdiv : (m : ℝ) ≤ (i : ℝ) / 6 + 3 / 2 := by
      have hnat : 6 * ((i + 3) / 6) ≤ i + 3 := Nat.mul_div_le (i + 3) 6
      have hreal : (6 : ℝ) * (((i + 3) / 6 : ℕ) : ℝ) ≤ (i : ℝ) + 3 := by exact_mod_cast hnat
      have hm_cast : (m : ℝ) = (((i + 3) / 6 : ℕ) : ℝ) + 1 := by simp [m]
      linarith
    have h1 : 1 + (i : ℝ) * (51 / 625 : ℝ) ≤ (1 + (51 / 625 : ℝ)) ^ i :=
      one_add_mul_le_pow (by norm_num) i
    have h2 : (1 + (51 / 625 : ℝ)) = (676 / 625 : ℝ) := by norm_num
    rw [h2] at h1
    linarith
  have hpi : (2779 / 25 : ℝ) * Real.log B ≤ Real.pi * t ^ 2 := by
    nlinarith [Real.pi_gt_d2]
  have hexp :
      ((d : ℝ) + (m : ℝ)) * Real.log B ≤ Real.pi * (t ^ 2 * (676 / 625 : ℝ) ^ i) := by
    have hsum : (d : ℝ) + (m : ℝ) ≤ (2779 / 25 : ℝ) * (676 / 625 : ℝ) ^ i := by linarith
    calc
      ((d : ℝ) + (m : ℝ)) * Real.log B
          ≤ ((2779 / 25 : ℝ) * (676 / 625 : ℝ) ^ i) * Real.log B := mul_le_mul_of_nonneg_right hsum hlogB_nn
      _ = ((2779 / 25 : ℝ) * Real.log B) * (676 / 625 : ℝ) ^ i := by ring
      _ ≤ (Real.pi * t ^ 2) * (676 / 625 : ℝ) ^ i := mul_le_mul_of_nonneg_right hpi hq_pos.le
      _ = Real.pi * (t ^ 2 * (676 / 625 : ℝ) ^ i) := by ring
  have hweight : Real.exp (-Real.pi * (t ^ 2 * (676 / 625 : ℝ) ^ i)) ≤ 1 / (B ^ d * B ^ m) := by
    rw [one_div, ← Real.exp_log hB_pos, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_neg, Real.exp_le_exp]
    linarith
  have hgain : (2 : ℝ) ^ (i + 3) ≤ B ^ m := by
    have hm6 : i + 3 ≤ 6 * m := by omega
    calc
      (2 : ℝ) ^ (i + 3) ≤ (2 : ℝ) ^ (6 * m) := pow_le_pow_right₀ (by norm_num) hm6
      _ = (64 : ℝ) ^ m := by rw [pow_mul]; norm_num
      _ ≤ B ^ m := pow_le_pow_left₀ (by norm_num) hB_ge64 m
  have hBd_pos : 0 < B ^ d := pow_pos hB_pos d
  calc
    2 * (Nat.choose (n + d) d : ℝ) * Real.exp (-Real.pi * (t ^ 2 * (676 / 625 : ℝ) ^ i))
        ≤ 2 * B ^ d * (1 / (B ^ d * B ^ m)) := by
            gcongr
            exact choose_add_le_pow hd_ge100
    _ = 2 / B ^ m := by field_simp
    _ ≤ 2 / (2 : ℝ) ^ (i + 3) := by gcongr
    _ = 1 / 4 * (1 / 2 : ℝ) ^ i := by
          rw [pow_add, one_div_pow]
          norm_num
          ring

/-- Sharpened `[LRR26]` symmetric-monomial Reverse Minkowski theorem with **`t² ≥ 36 * log (2.72 * (n / 100 + 1))`**
for `n ≥ 2^12` (using `Count.card_le_choose` and shell ratio `r = 26/25`). -/
private theorem gaussianMass_le_36 {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} {t : ℝ} (h : Euclid.IsDiscreteLattice L) (hrk : 2 ^ 12 ≤ latticeRank L)
    (stable : ∀ W ≤ L, 1 ≤ Euclid.covolume W) (ht : 0 < t)
    (wide : 36 * Real.log ((272 / 100 : ℝ) * ((latticeRank L : ℝ) / 100 + 1)) ≤ t ^ 2) :
    gaussianMass (1 / t) (L : Set V) ≤ 3 / 2 := by
  classical
  rcases eq_or_ne L ⊥ with rfl | h0
  · rw [gaussianMass, Submodule.bot_coe, tsum_singleton, gaussianWeight_zero]
    norm_num
  refine Real.tsum_le_of_sum_le (fun _ => (gaussianWeight_pos ..).le) fun (S : Finset L) => ?_
  have long (w : L) (hw : w ≠ 0) : 1 ≤ ‖(w : V)‖ :=
    Euclid.covol_span_singleton (x := (w : V)) (by simpa using hw) ▸
      stable _ ((Submodule.span_singleton_le_iff_mem ..).2 w.2)
  have hr1 : (1 : ℝ) < 26 / 25 := by norm_num
  choose! shell lower upper using fun w hw => exists_nat_pow_near (long w hw) hr1
  obtain ⟨N, hN⟩ : ∃ N, ∀ w ∈ S.erase 0, shell w ∈ Finset.range N :=
    ⟨S.sup shell + 1, fun w hw => Finset.mem_range_succ_iff.2 (Finset.le_sup (Finset.mem_of_mem_erase hw))⟩
  have shells (i : ℕ) :
      ∑ w ∈ S.erase 0 with shell w = i, gaussianWeight (1 / t) (w : V) ≤ 1 / 4 * (1 / 2 : ℝ) ^ i := by
    set T := S.erase 0 |>.filter (fun w => shell w = i)
    have hmem : ∀ w ∈ T, (26 / 25 : ℝ) ^ i ≤ ‖(w : V)‖ ∧ ‖(w : V)‖ ≤ (26 / 25 : ℝ) ^ (i + 1) := by
      intro w hw
      obtain ⟨hm, rfl⟩ := Finset.mem_filter.1 hw
      exact ⟨lower w (Finset.ne_of_mem_erase hm), (upper w (Finset.ne_of_mem_erase hm)).le⟩
    have hcount := ReverseMinkowski.card_le_choose h stable (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 26 / 25)) T
      fun w hw => (hmem w hw).2
    have hweight (w) (hw : w ∈ T) :
        gaussianWeight (1 / t) (w : V) ≤ Real.exp (-Real.pi * (t ^ 2 * (676 / 625 : ℝ) ^ i)) := by
      have hsq : (676 / 625 : ℝ) ^ i ≤ ‖(w : V)‖ ^ 2 := by
        have h1 : ((26 / 25 : ℝ) ^ i) ^ 2 ≤ ‖(w : V)‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hmem w hw).1 2
        have h2 : ((26 / 25 : ℝ) ^ i) ^ 2 = (676 / 625 : ℝ) ^ i := by
          rw [← pow_mul, mul_comm i 2, pow_mul]; norm_num
        linarith
      rw [gaussianWeight]
      have hdiv : ‖(w : V)‖ ^ 2 / (1 / t) ^ 2 = t ^ 2 * ‖(w : V)‖ ^ 2 := by field_simp
      rw [hdiv, neg_mul, neg_mul]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (sq_nonneg t)) Real.pi_pos.le))
    calc
      ∑ w ∈ T, gaussianWeight (1 / t) (w : V)
          ≤ (T.card : ℝ) * Real.exp (-Real.pi * (t ^ 2 * (676 / 625 : ℝ) ^ i)) :=
            (Finset.sum_le_card_nsmul _ _ _ hweight).trans_eq (nsmul_eq_mul ..)
      _ ≤ 2 * (Nat.choose (latticeRank L + ⌊100 * (((26 / 25 : ℝ) ^ (i + 1)) ^ 2)⌋₊)
            ⌊100 * (((26 / 25 : ℝ) ^ (i + 1)) ^ 2)⌋₊ : ℝ) *
            Real.exp (-Real.pi * (t ^ 2 * (676 / 625 : ℝ) ^ i)) := by
              gcongr
              exact_mod_cast hcount
      _ ≤ 1 / 4 * (1 / 2 : ℝ) ^ i := count_mul_weight_le_36 hrk wide i
  calc
    ∑ w ∈ S, gaussianWeight (1 / t) (w : V)
        ≤ ∑ w ∈ insert 0 (S.erase 0), gaussianWeight (1 / t) (w : V) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert_iff.2 Finset.Subset.rfl)
            fun _ _ _ => (gaussianWeight_pos ..).le
    _ = 1 + ∑ i ∈ Finset.range N, ∑ w ∈ S.erase 0 with shell w = i, gaussianWeight (1 / t) (w : V) := by
          rw [Finset.sum_insert (Finset.notMem_erase 0 S), Finset.sum_fiberwise_of_maps_to hN,
            Submodule.coe_zero, gaussianWeight_zero]
    _ ≤ 1 + 1 / 4 * ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i := by
          rw [Finset.mul_sum]
          gcongr with i
          exact shells i
    _ ≤ 3 / 2 := by
          have hgeom : ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le N
          linarith

/-- Scaled version of `gaussianMass_le_36` for `l⁻¹ X`. -/
private theorem rhoSet_div_le_36 {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {X : Submodule ℤ F} (h : Euclid.IsDiscreteLattice X) (h0 : X ≠ ⊥) (hrk_ge : 2 ^ 12 ≤ latticeRank X)
    {l t : ℝ} (hl : 0 < l) (ht : 0 < t)
    (hX : ENNReal.ofReal l ≤ Euclid.extendedMinNormalizedDet X)
    (wide : 36 * Real.log ((272 / 100 : ℝ) * ((latticeRank X : ℝ) / 100 + 1)) ≤ t ^ 2) :
    gaussianMass (l / t) (X : Set F) ≤ 3 / 2 := by
  have scale (x : F) (_ : x ∈ linearSpan X) : ‖LinearMap.lsmul ℝ F l⁻¹ x‖ = l⁻¹ * ‖x‖ := by
    simp [norm_smul, hl.le]
  have similar := h.similar_linearImage (inv_pos.2 hl) scale
  have hL := similar.isLat
  have hrk := similar.rk_eq
  have one_le : 1 ≤ Euclid.minNormalizedDet (linearImage (LinearMap.lsmul ℝ F l⁻¹) X) := by
    rwa [similar.minNormalizedDet_eq, one_le_inv_mul₀ hl, ← ENNReal.ofReal_le_ofReal_iff
      (Euclid.minNormalizedDet_nonneg X), Euclid.ofReal_minNormalizedDet h0]
  have key := gaussianMass_le_36 hL (by rwa [hrk])
    (fun W hW => (one_le_pow₀ one_le).trans (hL.minNormalizedDet_pow_le hW)) ht (by rwa [hrk])
  have hi := smul_right_injective F (inv_pos.2 hl).ne'
  refine le_of_eq_of_le ?_ key
  refine .trans (tsum_congr fun y => ?_) (tsum_image (gaussianWeight (1 / t)) hi.injOn).symm
  rw [gaussianWeight, gaussianWeight, norm_smul, norm_inv, norm_of_nonneg hl.le]
  congr 1
  field_simp

/-- `IsT0 a q (tLRR26 (2 ^ a))` proved directly from `rhoSet_div_le_36` for `a ≥ 12`. -/
private theorem isT0_lrr26 {a q : ℕ} (ha : 12 ≤ a) (hq : q ≠ 0) : MLWE.IsT0 a q (tLRR26 (2 ^ a)) := by
  have ht_pos : 0 < tLRR26 (2 ^ a) := lt_of_lt_of_le one_pos (one_le_tLRR26 a)
  have hnonneg : 0 ≤ 36 * Real.log ((272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 100 + 1)) := by
    have h1 : (1 : ℝ) ≤ (272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 100 + 1) := by
      have : (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by positivity
      linarith
    exact mul_nonneg (by norm_num) (Real.log_nonneg h1)
  have hrk12 : 2 ^ 12 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha
  have mass {X : Submodule ℤ (EuclideanSpace ℝ (Fin (2 ^ a)))} (h : Euclid.IsDiscreteLattice X)
      (rank : latticeRank X = 2 ^ a) (semistable : Euclid.Semistable X) :
      gaussianMass (Euclid.normalizedDet X / tLRR26 (2 ^ a)) (SetLike.coe X) ≤ 3 / 2 := by
    refine rhoSet_div_le_36 h semistable.1 (rank.symm ▸ hrk12) h.nd_pos ht_pos semistable.ndMin_eq.ge ?_
    rw [rank, tLRR26, Real.sq_sqrt hnonneg]
  have hne_bot : ∀ 𝔞 ∈ idealDivisors (2 ^ a) q, 𝔞 ≠ ⊥ := by
    intro 𝔞 h𝔞 hbot
    subst hbot
    exact hq (by simpa using (mem_idealDivisors_iff_mem hq).1 h𝔞)
  refine ⟨one_le_tLRR26 a, fun 𝔞 h𝔞 => ?_, fun 𝔞 h𝔞 => ?_⟩ <;>
    obtain ⟨⟨rank, semistable, nd_eq⟩, rank', semistable', nd_eq'⟩ :=
      ideal_and_dual (hne_bot 𝔞 h𝔞)
  · exact nd_eq ▸ mass (isLat_idealLat 𝔞) rank semistable
  · rw [← div_div, ← nd_eq']
    exact mass (isLat_idealLat 𝔞).isLat_dual rank' semistable'

/-- Induction helper: `4 * (25 * (a - 5)) ^ (2 * r) ≤ (13 * 2 ^ a) ^ r` for `r = 2, 13 ≤ a` and `r ∈ {3, 4}, 12 ≤ a`! -/
private theorem lrr26_large_ind {r a : ℕ}
    (hr : (r = 2 ∧ 13 ≤ a) ∨ ((r = 3 ∨ r = 4) ∧ 12 ≤ a)) :
    (4 : ℝ) * (25 * ((a - 5 : ℕ) : ℝ)) ^ (2 * r) ≤ (13 * (2 : ℝ) ^ a) ^ r := by
  have step : ∀ {a₀ a' : ℕ}, 12 ≤ a₀ → a₀ ≤ a' →
      (4 : ℝ) * (25 * ((a₀ - 5 : ℕ) : ℝ)) ^ (2 * r) ≤ (13 * (2 : ℝ) ^ a₀) ^ r →
      (4 : ℝ) * (25 * ((a' - 5 : ℕ) : ℝ)) ^ (2 * r) ≤ (13 * (2 : ℝ) ^ a') ^ r := by
    intro a₀ a' ha₀ hle hbase
    induction a', hle using Nat.le_induction with
    | base => exact hbase
    | succ a ha ih =>
      have ha7 : (7 : ℝ) ≤ ((a - 5 : ℕ) : ℝ) := by exact_mod_cast (show 7 ≤ a - 5 by omega)
      have hsucc : ((a + 1 - 5 : ℕ) : ℝ) = ((a - 5 : ℕ) : ℝ) + 1 := by
        have : a + 1 - 5 = (a - 5) + 1 := by omega
        rw [this]; push_cast; ring
      have hstep : ((a + 1 - 5 : ℕ) : ℝ) ^ 2 ≤ 2 * ((a - 5 : ℕ) : ℝ) ^ 2 := by
        rw [hsucc]; nlinarith
      have hpow : (25 * ((a + 1 - 5 : ℕ) : ℝ)) ^ (2 * r) ≤
          2 ^ r * (25 * ((a - 5 : ℕ) : ℝ)) ^ (2 * r) := by
        have hsq : (25 * ((a + 1 - 5 : ℕ) : ℝ)) ^ 2 ≤ 2 * (25 * ((a - 5 : ℕ) : ℝ)) ^ 2 := by
          nlinarith
        calc
          (25 * ((a + 1 - 5 : ℕ) : ℝ)) ^ (2 * r)
              = ((25 * ((a + 1 - 5 : ℕ) : ℝ)) ^ 2) ^ r := by rw [pow_mul]
          _ ≤ (2 * (25 * ((a - 5 : ℕ) : ℝ)) ^ 2) ^ r := pow_le_pow_left₀ (by positivity) hsq r
          _ = 2 ^ r * (25 * ((a - 5 : ℕ) : ℝ)) ^ (2 * r) := by rw [mul_pow, ← pow_mul]
      calc
        (4 : ℝ) * (25 * ((a + 1 - 5 : ℕ) : ℝ)) ^ (2 * r)
            ≤ 2 ^ r * ((4 : ℝ) * (25 * ((a - 5 : ℕ) : ℝ)) ^ (2 * r)) := by
                nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) r]
        _ ≤ 2 ^ r * (13 * (2 : ℝ) ^ a) ^ r := by gcongr
        _ = (13 * (2 : ℝ) ^ (a + 1)) ^ r := by
              rw [← mul_pow, pow_succ']
              ring_nf
  rcases hr with ⟨rfl, ha13⟩ | ⟨rfl | rfl, ha12⟩
  · exact step (by omega) ha13 (by norm_num)
  · exact step le_rfl ha12 (by norm_num)
  · exact step le_rfl ha12 (by norm_num)

/-- `(Large modulus)` holds for `t₀ = tLRR26 (2 ^ a)` starting at **`a ≥ 12`** for `r ∈ {3, 4}` and **`a ≥ 13`**
for `r = 2`. -/
private theorem largeModulus_lrr26 {r a q : ℕ}
    (hr : (r = 2 ∧ 13 ≤ a) ∨ ((r = 3 ∨ r = 4) ∧ 12 ≤ a))
    (hq : q.Prime) (h13 : 13 * 2 ^ a ≤ q) :
    MLWE.LargeModulus (2 ^ a) q r r 1 (tLRR26 (2 ^ a)) := by
  have hr_pos : 0 < r := by rcases hr with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> omega
  have ha12 : 12 ≤ a := by rcases hr with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have ht_pos : 0 < tLRR26 (2 ^ a) := lt_of_lt_of_le one_pos (one_le_tLRR26 a)
  have hθ_nonneg : 0 ≤ thetaQ (2 ^ a) q := rpow_nonneg (by positivity) _
  have hq_ge : (13 * (2 : ℝ) ^ a) ≤ (q : ℝ) := by exact_mod_cast h13
  have hexp : (r : ℝ) * (r : ℝ) / ((r : ℝ) + (r : ℝ)) = (r : ℝ) / 2 := by
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    field_simp
    ring
  rw [MLWE.LargeModulus, div_one, hexp]
  have hsq : (thetaQ (2 ^ a) q * tLRR26 (2 ^ a) ^ (r + r)) ^ 2 ≤ ((q : ℝ) ^ ((r : ℝ) / 2)) ^ 2 := by
    have hrhs : ((q : ℝ) ^ ((r : ℝ) / 2)) ^ 2 = (q : ℝ) ^ r := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ ((r : ℝ) / 2)) 2, ← Real.rpow_mul (by positivity)]
      have hmul : (r : ℝ) / 2 * (2 : ℝ) = (r : ℝ) := by ring
      simp [hmul]
    rw [hrhs, mul_pow, ← pow_mul]
    have hpow2 : tLRR26 (2 ^ a) ^ ((r + r) * 2) = (tLRR26 (2 ^ a) ^ 2) ^ (2 * r) := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hpow2]
    calc
      thetaQ (2 ^ a) q ^ 2 * (tLRR26 (2 ^ a) ^ 2) ^ (2 * r)
          ≤ 2 ^ 2 * (25 * ((a - 5 : ℕ) : ℝ)) ^ (2 * r) := by
              gcongr
              · exact thetaQ_le_two hq
              · exact tLRR26_sq_le ha12
      _ = 4 * (25 * ((a - 5 : ℕ) : ℝ)) ^ (2 * r) := by norm_num
      _ ≤ (13 * (2 : ℝ) ^ a) ^ r := lrr26_large_ind hr
      _ ≤ (q : ℝ) ^ r := by gcongr
  exact le_of_sq_le_sq hsq (by positivity)

private theorem exp_ge_eight_of_le {u : ℝ} (hu : 3 ≤ u) : (8 : ℝ) ≤ Real.exp u := by
  have h3 : (8 : ℝ) ≤ (u / 3 + 1) ^ 3 := by
    calc
      (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (u / 3 + 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hstep : u / 3 + 1 ≤ Real.exp (u / 3) := Real.add_one_le_exp (u / 3)
  calc
    (8 : ℝ) ≤ (u / 3 + 1) ^ 3 := h3
    _ ≤ Real.exp (u / 3) ^ 3 := pow_le_pow_left₀ (by linarith) hstep 3
    _ = Real.exp (3 * (u / 3)) := by rw [← Real.exp_nat_mul]; norm_num
    _ = Real.exp u := by congr 1; ring

private theorem exp_ge_eight_thirds_of_le {u : ℝ} (hu : (6 / 5 : ℝ) ≤ u) : (8 / 3 : ℝ) ≤ Real.exp u := by
  have h4 : (8 / 3 : ℝ) ≤ (u / 4 + 1) ^ 4 := by
    have hbase : (13 / 10 : ℝ) ≤ u / 4 + 1 := by linarith
    calc
      (8 / 3 : ℝ) ≤ (13 / 10 : ℝ) ^ 4 := by norm_num
      _ ≤ (u / 4 + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hbase 4
  have hstep : u / 4 + 1 ≤ Real.exp (u / 4) := Real.add_one_le_exp (u / 4)
  calc
    (8 / 3 : ℝ) ≤ (u / 4 + 1) ^ 4 := h4
    _ ≤ Real.exp (u / 4) ^ 4 := pow_le_pow_left₀ (by linarith) hstep 4
    _ = Real.exp (4 * (u / 4)) := by rw [← Real.exp_nat_mul]; norm_num
    _ = Real.exp u := by congr 1; ring

private theorem mul_exp_le_frac {C r c δ n α : ℝ} (hn : 0 ≤ n) (hα : 0 < α) (hr : c + δ ≤ r)
    (hC : C / α ≤ Real.exp (δ * n)) :
    C * Real.exp (-r * n) ≤ α * Real.exp (-c * n) := by
  have h1 : Real.exp (δ * n) * Real.exp (-r * n) ≤ Real.exp (-c * n) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h2 : (C / α) * Real.exp (-r * n) ≤ Real.exp (δ * n) * Real.exp (-r * n) :=
    mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
  have h3 : (C / α) * Real.exp (-r * n) ≤ Real.exp (-c * n) := h2.trans h1
  have h4 := mul_le_mul_of_nonneg_left h3 hα.le
  have hcancel : α * ((C / α) * Real.exp (-r * n)) = C * Real.exp (-r * n) := by field_simp
  linarith

private theorem exp_neg_point_seven_le_two_rpow {k' : ℕ} (hk' : 2 ≤ k') {n : ℝ} (hn : 0 ≤ n) :
    Real.exp (-(7 / 10 : ℝ) / (k' : ℝ) * n) ≤ (2 : ℝ) ^ (-n / (k' : ℝ)) := by
  rw [Real.rpow_def_of_pos two_pos]
  apply Real.exp_le_exp.mpr
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (by omega : 0 < k')
  have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have h1 : Real.log 2 * (-n / (k' : ℝ)) = -(Real.log 2 / (k' : ℝ)) * n := by ring
  rw [h1]
  have h2 : Real.log 2 / (k' : ℝ) ≤ (7 / 10 : ℝ) / (k' : ℝ) :=
    div_le_div_of_nonneg_right hlog2 hk'_pos.le
  have h3 : -(7 / 10 : ℝ) / (k' : ℝ) * n ≤ -(Real.log 2 / (k' : ℝ)) * n := by
    have : -(7 / 10 : ℝ) / (k' : ℝ) = -((7 / 10 : ℝ) / (k' : ℝ)) := by ring
    rw [this]
    nlinarith
  exact h3

private theorem log_two_mul_le_n_add_two {a q : ℕ} (hq : 2 ≤ q) (hlog : q.log2 ≤ 2 ^ a) :
    Real.log (2 * (q : ℝ)) ≤ ((2 ^ a : ℕ) : ℝ) + 2 := by
  have hq_lt : q < 2 ^ (q.log2 + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have h2q : (2 : ℝ) * (q : ℝ) ≤ (2 : ℝ) ^ (2 ^ a + 2) := by
    have h1 : 2 * q ≤ 2 ^ (2 ^ a + 2) := by
      have hpow : 2 ^ (q.log2 + 1) ≤ 2 ^ (2 ^ a + 1) :=
        Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hlog 1)
      have : 2 * q ≤ 2 * 2 ^ (2 ^ a + 1) := Nat.mul_le_mul_left 2 (hq_lt.le.trans hpow)
      simpa [pow_succ'] using this
    exact_mod_cast h1
  have hlog_le := Real.log_le_log (by positivity) h2q
  rw [Real.log_pow] at hlog_le
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hcast : ((2 ^ a + 2 : ℕ) : ℝ) = ((2 ^ a : ℕ) : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hlog_le
  nlinarith [show (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) + 2 by positivity]

/-- Exact uniqueness bound for `ML-KEM-768` (`B_s = B_e = 2, m = 3, ratio = 13`) starting at **`a ≥ 10`**
(`n ≥ 2^10 = 1,024`), bypassing `xi_le_half`'s blanket `16 ≤ a` floor via `ξ³ ≤ (324 / 416)³ ≤ 1/2`. -/
private theorem prob_not_oneSmall_768 {a q : ℕ} [NeZero q] (ha : 10 ≤ a)
    (mem : (KEM.kemKey 3 2).Member a (0 : ZMod q → ℤ)) :
    (unif (Matrix (Fin 3) (Fin 3) (NegacyclicMod (2 ^ a) q))).real
      {A | ¬KEM.OneSmall 2 2 A} ≤ (1 / 2 : ℝ) ^ (2 ^ a) := by
  have hmem : KEM.kemKey 3 2 ∈ KEM.families := by simp [KEM.families]
  have h1 := (KEM.prob_not_oneSmall (KEM.two_mul_lt hmem mem)).trans (KEM.bound_le_xi_pow hmem (2 ^ a) q)
  refine h1.trans ?_
  have hsqrt : (32 : ℝ) ≤ Real.sqrt ((2 ^ a : ℕ) : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hpow : (2 ^ 10 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right two_pos ha
    norm_num at hpow ⊢
    linarith
  have hq13 : (13 : ℝ) * ((2 ^ a : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast mem.ratio
  have hxi : (KEM.kemKey 3 2).xi (2 ^ a) q ≤ 324 / 416 := by
    unfold KEM.Family.xi
    simp only [KEM.kemKey]
    have hpos : (0 : ℝ) < Real.sqrt ((2 ^ a : ℕ) : ℝ) := by linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hsq : Real.sqrt ((2 ^ a : ℕ) : ℝ) * Real.sqrt ((2 ^ a : ℕ) : ℝ) = ((2 ^ a : ℕ) : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    rw [div_le_div_iff₀ hq_pos (by norm_num)]
    have hnum : (2 : ℝ) * (2 : ℕ) * (4 * (2 : ℕ) + 1) * (4 * (2 : ℕ) + 1) = 324 := by norm_num
    nlinarith
  have hxi_nn : 0 ≤ (KEM.kemKey 3 2).xi (2 ^ a) q := by unfold KEM.Family.xi; positivity
  have hcube : (KEM.kemKey 3 2).xi (2 ^ a) q ^ 3 ≤ 1 / 2 := by
    calc
      (KEM.kemKey 3 2).xi (2 ^ a) q ^ 3 ≤ (324 / 416 : ℝ) ^ 3 := pow_le_pow_left₀ hxi_nn hxi 3
      _ ≤ 1 / 2 := by norm_num
  change (KEM.kemKey 3 2).xi (2 ^ a) q ^ (3 * 2 ^ a) ≤ (1 / 2 : ℝ) ^ (2 ^ a)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) hcube (2 ^ a)

/-- Sharp tail bound for `a ≥ 13` with explicit exponent margin `δN * 2^a ≥ 6/5` and `4000 * (n + 2) ≤ exp(δL * n)`
(using `1/8 + 3/4 + 1/8 = 1` weight split). -/
private theorem sharp_tail_le {r k' a q : ℕ} {x η δL δN : ℝ}
    (hr : r ≤ 4) (hk' : 2 ≤ k') (ha : 12 ≤ a) (hq : 2 ≤ q) (hlog : q.log2 ≤ 2 ^ a)
    (hL : (7 / 10 : ℝ) / k' + δL ≤ η / 5)
    (hLatExp : 4000 * (((2 ^ a : ℕ) : ℝ) + 2) ≤ Real.exp (δL * ((2 ^ a : ℕ) : ℝ)))
    (hN : (7 / 10 : ℝ) / k' + δN ≤ η ^ 2 * ((r + r : ℕ) : ℝ) / x)
    (hδN : (6 / 5 : ℝ) ≤ δN * ((2 ^ a : ℕ) : ℝ)) :
    12 * (3 / 2 : ℝ) ^ (r + r) * Real.log (2 * (q : ℝ)) * Real.exp (-(η / 5) * ((2 ^ a : ℕ) : ℝ)) +
      2 * Real.exp (-η ^ 2 * (((r + r : ℕ) : ℝ) * ((2 ^ a : ℕ) : ℝ)) / x) +
      2 * (1 / 2 : ℝ) ^ (2 ^ a) ≤ (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / (k' : ℝ)) := by
  have hn_ge : (2 ^ 12 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right two_pos ha
  have hlog_le : Real.log (2 * (q : ℝ)) ≤ ((2 ^ a : ℕ) : ℝ) + 2 := log_two_mul_le_n_add_two hq hlog
  have hhalf : (1 / 2 : ℝ) ^ (2 ^ a) = Real.exp (-Real.log 2 * ((2 ^ a : ℕ) : ℝ)) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [hhalf]
  set n : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hn_nonneg : 0 ≤ n := by positivity
  -- Term 1 (`≤ 1/8 * exp(-c*n)`)
  have hLatC : (12 * (3 / 2 : ℝ) ^ (r + r) * Real.log (2 * (q : ℝ))) / (1 / 8 : ℝ) ≤ Real.exp (δL * n) := by
    have hpow : (3 / 2 : ℝ) ^ (r + r) ≤ (3 / 2 : ℝ) ^ 8 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith)
    have h1 : (12 * (3 / 2 : ℝ) ^ (r + r) * Real.log (2 * (q : ℝ))) / (1 / 8 : ℝ) ≤ 4000 * (n + 2) := by
      have h38 : (3 / 2 : ℝ) ^ 8 ≤ 26 := by norm_num
      have h12 : 8 * (12 * (3 / 2 : ℝ) ^ (r + r)) ≤ 4000 := by nlinarith
      have hdiv8 : (12 * (3 / 2 : ℝ) ^ (r + r) * Real.log (2 * (q : ℝ))) / (1 / 8 : ℝ) =
          8 * (12 * (3 / 2 : ℝ) ^ (r + r)) * Real.log (2 * (q : ℝ)) := by ring
      rw [hdiv8]
      nlinarith
    exact h1.trans hLatExp
  have hT1 : 12 * (3 / 2 : ℝ) ^ (r + r) * Real.log (2 * (q : ℝ)) * Real.exp (-(η / 5) * n) ≤
      (1 / 8 : ℝ) * Real.exp (-((7 / 10 : ℝ) / k') * n) :=
    mul_exp_le_frac hn_nonneg (by norm_num) hL hLatC
  -- Term 2 (`≤ 3/4 * exp(-c*n)`): `2 / (3/4) = 8/3 ≤ exp (6/5) ≤ exp (δN * n)`
  have hT2 : 2 * Real.exp (-η ^ 2 * (((r + r : ℕ) : ℝ) * n) / x) ≤
      (3 / 4 : ℝ) * Real.exp (-((7 / 10 : ℝ) / k') * n) := by
    have heq : -η ^ 2 * (((r + r : ℕ) : ℝ) * n) / x = -(η ^ 2 * ((r + r : ℕ) : ℝ) / x) * n := by ring
    rw [heq]
    refine mul_exp_le_frac hn_nonneg (by norm_num) hN ?_
    have h83 := exp_ge_eight_thirds_of_le hδN
    linarith
  -- Term 3 (`≤ 1/8 * exp(-c*n)`): `2 / (1/8) = 16 ≤ exp (n / 4)`
  have hT3 : 2 * Real.exp (-Real.log 2 * n) ≤ (1 / 8 : ℝ) * Real.exp (-((7 / 10 : ℝ) / k') * n) := by
    have hk'_real : (2 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'
    have hdiv : (7 / 10 : ℝ) / (k' : ℝ) ≤ 7 / 20 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hmargin : (7 / 10 : ℝ) / (k' : ℝ) + 1 / 4 ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    refine mul_exp_le_frac hn_nonneg (by norm_num) hmargin ?_
    have h16 : (16 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * n) := by
      linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * n)]
    linarith
  have hsum :
      12 * (3 / 2 : ℝ) ^ (r + r) * Real.log (2 * (q : ℝ)) * Real.exp (-(η / 5) * n) +
        2 * Real.exp (-η ^ 2 * (((r + r : ℕ) : ℝ) * n) / x) +
        2 * Real.exp (-Real.log 2 * n) ≤ Real.exp (-((7 / 10 : ℝ) / k') * n) := by
    linarith [Real.exp_pos (-((7 / 10 : ℝ) / k') * n)]
  have hexp_eq : -((7 / 10 : ℝ) / (k' : ℝ)) * n = -(7 / 10 : ℝ) / (k' : ℝ) * n := by ring
  rw [hexp_eq] at hsum
  exact hsum.trans (exp_neg_point_seven_le_two_rpow hk' hn_nonneg)

private theorem draws_key' {p : ParameterSet} {n q : ℕ} [NeZero n] [NeZero q] :
    Draws (unif (KeyCoins p n q)) (binomial p.η₁) (binomial p.η₁)
      (fun key => matrixOf key.A) (fun key => polys key.s) (fun key => polys key.e) := by
  let parts : KeyCoins p n q ≃ _ × _ × _ :=
    ⟨fun key => (key.A, key.secretBits, key.errorBits), fun x => ⟨x.1, x.2.1, x.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have : IsProbabilityMeasure (unif (KeyCoins p n q)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  exact draws_centeredBinomial (hasLaw_unif_equiv parts)

private theorem latExp_of_ge16 {n : ℝ} (hn : (2 ^ 16 : ℝ) ≤ n) :
    4000 * (n + 2) ≤ Real.exp ((1 / 2048 : ℝ) * n) := by
  have hm : (7 / 3 : ℝ) ≤ n / 49152 + 1 := by linarith
  have h23 : (7 / 3 : ℝ) ^ 23 ≤ (n / 49152 + 1) ^ 23 := pow_le_pow_left₀ (by norm_num) hm 23
  have h24 : (7 / 3 : ℝ) ^ 23 * (n / 49152 + 1) ≤ (n / 49152 + 1) ^ 24 := by
    have : (7 / 3 : ℝ) ^ 23 * (n / 49152 + 1) ≤ (n / 49152 + 1) ^ 23 * (n / 49152 + 1) :=
      mul_le_mul_of_nonneg_right h23 (by linarith)
    simpa [pow_succ] using this
  have hcoeff : 4000 * (n + 2) ≤ (7 / 3 : ℝ) ^ 23 * (n / 49152 + 1) := by linarith
  have hstep : n / 49152 + 1 ≤ Real.exp (n / 49152) := Real.add_one_le_exp (n / 49152)
  calc
    4000 * (n + 2) ≤ (n / 49152 + 1) ^ 24 := by linarith
    _ ≤ Real.exp (n / 49152) ^ 24 := pow_le_pow_left₀ (by linarith) hstep 24
    _ = Real.exp (24 * (n / 49152)) := by rw [← Real.exp_nat_mul]; norm_num
    _ = Real.exp ((1 / 2048 : ℝ) * n) := by congr 1; ring

private theorem latExp_of_ge12 {n : ℝ} (hn : (2 ^ 12 : ℝ) ≤ n) :
    4000 * (n + 2) ≤ Real.exp ((1 / 64 : ℝ) * n) := by
  have hm : (8 : ℝ) ≤ n / 512 := by linarith
  have h7 : (8 : ℝ) ^ 7 ≤ (n / 512) ^ 7 := pow_le_pow_left₀ (by norm_num) hm 7
  have h8 : (8 : ℝ) ^ 7 * (n / 512) ≤ (n / 512 + 1) ^ 8 := by
    have h1 : (8 : ℝ) ^ 7 * (n / 512) ≤ (n / 512) ^ 7 * (n / 512) :=
      mul_le_mul_of_nonneg_right h7 (by linarith)
    have h2 : (n / 512) ^ 8 ≤ (n / 512 + 1) ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
    have hpow : (n / 512) ^ 7 * (n / 512) = (n / 512) ^ 8 := by ring
    linarith
  have hcoeff : 4000 * (n + 2) ≤ (8 : ℝ) ^ 7 * (n / 512) := by linarith
  have hstep : n / 512 + 1 ≤ Real.exp (n / 512) := Real.add_one_le_exp (n / 512)
  calc
    4000 * (n + 2) ≤ (n / 512 + 1) ^ 8 := by linarith
    _ ≤ Real.exp (n / 512) ^ 8 := pow_le_pow_left₀ (by linarith) hstep 8
    _ = Real.exp (8 * (n / 512)) := by rw [← Real.exp_nat_mul]; norm_num
    _ = Real.exp ((1 / 64 : ℝ) * n) := by congr 1; ring

/-! ## Hermite-Sharpened (`C = 38`) Reverse Minkowski & Fixed-Secret Uniqueness for Literal NIST `ML-KEM-768` (`n ≥ 2^8 = 256`) -/

/-- Hermite-sharpened Reverse Minkowski width `t₀ = √(14.2 * log (2.72 * (n / 38 + 1)))` from
`HermiteApprox.card_le_choose_38` and shell ratio `r = 26 / 25`. -/
public noncomputable def tHermite (n : ℕ) : ℝ :=
  √((142 / 10 : ℝ) * Real.log ((272 / 100 : ℝ) * ((n : ℝ) / 38 + 1)))

private theorem one_le_tHermite (a : ℕ) : (1 : ℝ) ≤ tHermite (2 ^ a) := by
  unfold tHermite
  have hge2 : (2 : ℝ) ≤ (272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 38 + 1) := by
    have : (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by positivity
    linarith
  have hlog : Real.log 2 ≤ Real.log ((272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 38 + 1)) :=
    Real.log_le_log (by norm_num) hge2
  have hprod : (1 : ℝ) ≤ (142 / 10 : ℝ) * Real.log ((272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 38 + 1)) := by
    linarith [Real.log_two_gt_d9]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt ((142 / 10 : ℝ) * Real.log ((272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 38 + 1))) :=
        Real.sqrt_le_sqrt hprod

private theorem tHermite_sq_le {a : ℕ} (ha : 8 ≤ a) :
    tHermite (2 ^ a) ^ 2 ≤ (434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ) := by
  unfold tHermite
  have h1 : (1 : ℝ) ≤ (272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 38 + 1) := by
    have : (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by positivity
    linarith
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg h1))]
  have hsplit : ((2 ^ a : ℕ) : ℝ) = 256 * (2 : ℝ) ^ (a - 8) := by
    have h8 : 8 + (a - 8) = a := by omega
    calc ((2 ^ a : ℕ) : ℝ) = (2 : ℝ) ^ (8 + (a - 8)) := by push_cast; rw [h8]
      _ = (2 : ℝ) ^ 8 * (2 : ℝ) ^ (a - 8) := pow_add 2 8 (a - 8)
      _ = 256 * (2 : ℝ) ^ (a - 8) := by norm_num
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (a - 8) := one_le_pow₀ (by norm_num)
  have hbase : (272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 38 + 1) ≤ (211 / 10 : ℝ) * (2 : ℝ) ^ (a - 8) := by
    rw [hsplit]; linarith
  have hlog_le : Real.log ((272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 38 + 1)) ≤
      Real.log (211 / 10 : ℝ) + ((a - 8 : ℕ) : ℝ) * Real.log 2 := by
    have h := Real.log_le_log (by positivity) hbase
    have hrhs : Real.log ((211 / 10 : ℝ) * (2 : ℝ) ^ (a - 8)) =
        Real.log (211 / 10 : ℝ) + ((a - 8 : ℕ) : ℝ) * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    linarith
  -- `log (21.1) ≤ 3.05`: since `21.1 ≤ (2.718)^(3.05)` i.e. `21.1^20 ≤ exp(61) = (exp 1)^61`!
  have hlog211 : Real.log (211 / 10 : ℝ) ≤ 305 / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h20 : (211 / 10 : ℝ) ^ 20 ≤ Real.exp (305 / 100) ^ 20 := by
      rw [← Real.exp_nat_mul]
      have h61 : (20 : ℕ) * (305 / 100 : ℝ) = (61 : ℕ) * (1 : ℝ) := by norm_num
      rw [h61, Real.exp_nat_mul]
      have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (211 / 10 : ℝ) ^ 20 ≤ (2718 / 1000 : ℝ) ^ 61 := by norm_num
        _ ≤ Real.exp 1 ^ 61 := pow_le_pow_left₀ (by norm_num) he 61
    exact le_of_pow_le_pow_left₀ (by norm_num : 20 ≠ 0) (Real.exp_pos _).le h20
  have hlog2 : Real.log 2 ≤ 6932 / 10000 := by linarith [Real.log_two_lt_d9]
  have ha_nn : (0 : ℝ) ≤ ((a - 8 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Elementary binomial upper bound for `d ≥ 38`: `(n + d).choose d ≤ (2.72 * (n / 38 + 1)) ^ d`. -/
private theorem choose_add_le_pow_38 {n d : ℕ} (hd : 38 ≤ d) :
    (Nat.choose (n + d) d : ℝ) ≤ ((272 / 100 : ℝ) * ((n : ℝ) / 38 + 1)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdesc : (Nat.choose (n + d) d : ℝ) * (Nat.factorial d : ℝ) ≤ ((n : ℝ) + d) ^ d := by
    have h1 : (n + d).descFactorial d = Nat.factorial d * Nat.choose (n + d) d :=
      Nat.descFactorial_eq_factorial_mul_choose (n + d) d
    have h2 : (n + d).descFactorial d ≤ (n + d) ^ d := Nat.descFactorial_le_pow (n + d) d
    have h3 : Nat.choose (n + d) d * Nat.factorial d ≤ (n + d) ^ d := by
      rw [Nat.mul_comm, ← h1]; exact h2
    exact_mod_cast h3
  have hexp : ((d : ℝ) ^ d) / (Nat.factorial d : ℝ) ≤ (272 / 100 : ℝ) ^ d := by
    have h1 : (d : ℝ) ^ d / (Nat.factorial d : ℝ) ≤ Real.exp (d : ℝ) :=
      Real.pow_div_factorial_le_exp (d : ℝ) hd_pos.le d
    have h2 : Real.exp (d : ℝ) ≤ (272 / 100 : ℝ) ^ d := by
      have he : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp (d : ℝ) = Real.exp ((d : ℕ) * 1) := by simp
        _ = Real.exp 1 ^ d := Real.exp_nat_mul 1 d
        _ ≤ (272 / 100 : ℝ) ^ d := pow_le_pow_left₀ (Real.exp_pos 1).le he d
    exact h1.trans h2
  have hdiv : (Nat.choose (n + d) d : ℝ) ≤ ((272 / 100 : ℝ) * (((n : ℝ) + d) / d)) ^ d := by
    rw [mul_pow, div_pow ((n : ℝ) + d), ← mul_div_assoc, le_div_iff₀ (pow_pos hd_pos d)]
    have hmul : (Nat.choose (n + d) d : ℝ) * (d : ℝ) ^ d =
        ((Nat.choose (n + d) d : ℝ) * (Nat.factorial d : ℝ)) * ((d : ℝ) ^ d / (Nat.factorial d : ℝ)) := by
      field_simp
    rw [hmul]
    calc ((Nat.choose (n + d) d : ℝ) * (Nat.factorial d : ℝ)) * ((d : ℝ) ^ d / (Nat.factorial d : ℝ))
        ≤ ((n : ℝ) + d) ^ d * (272 / 100 : ℝ) ^ d := mul_le_mul hdesc hexp (by positivity) (by positivity)
      _ = (272 / 100 : ℝ) ^ d * ((n : ℝ) + d) ^ d := mul_comm _ _
  refine hdiv.trans (pow_le_pow_left₀ (by positivity) ?_ d)
  have h38 : (38 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hfrac : ((n : ℝ) + d) / d ≤ (n : ℝ) / 38 + 1 := by
    rw [add_div, div_self hd_pos.ne']
    have : (n : ℝ) / (d : ℝ) ≤ (n : ℝ) / 38 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) h38
    linarith
  linarith

private theorem count_mul_weight_le_142 {n : ℕ} {t : ℝ} (hn : 2 ^ 8 ≤ n)
    (wide : (142 / 10 : ℝ) * Real.log ((272 / 100 : ℝ) * ((n : ℝ) / 38 + 1)) ≤ t ^ 2) (i : ℕ) :
    let d := ⌊38 * (((26 / 25 : ℝ) ^ (i + 1)) ^ 2)⌋₊
    2 * (Nat.choose (n + d) d : ℝ) *
      Real.exp (-Real.pi * (t ^ 2 * (676 / 625 : ℝ) ^ i)) ≤ 1 / 4 * (1 / 2 : ℝ) ^ i := by
  intro d
  set B : ℝ := (272 / 100 : ℝ) * ((n : ℝ) / 38 + 1)
  have hn_real : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hB_ge16 : (16 : ℝ) ≤ B := by dsimp only [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hq_pos : (0 : ℝ) < (676 / 625 : ℝ) ^ i := by positivity
  have hd_ge38 : 38 ≤ d := by
    apply Nat.le_floor
    have hge1 : (1 : ℝ) ≤ (26 / 25 : ℝ) ^ (i + 1) := one_le_pow₀ (by norm_num)
    have hsq1 : (1 : ℝ) ≤ ((26 / 25 : ℝ) ^ (i + 1)) ^ 2 := one_le_pow₀ hge1
    linarith
  have hfloor : (d : ℝ) ≤ (25688 / 625 : ℝ) * (676 / 625 : ℝ) ^ i := by
    have hle := Nat.floor_le (show 0 ≤ 38 * (((26 / 25 : ℝ) ^ (i + 1)) ^ 2) by positivity)
    have heq : 38 * (((26 / 25 : ℝ) ^ (i + 1)) ^ 2) = (25688 / 625 : ℝ) * (676 / 625 : ℝ) ^ i := by
      have h1 : ((26 / 25 : ℝ) ^ (i + 1)) ^ 2 = (676 / 625 : ℝ) * (676 / 625 : ℝ) ^ i := by
        rw [pow_succ (26 / 25 : ℝ) i, mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
        norm_num
        ring
      rw [h1]; ring
    linarith
  set m : ℕ := (i + 3) / 4 + 1
  have hm_le : (m : ℝ) ≤ (33 / 10 : ℝ) * (676 / 625 : ℝ) ^ i := by
    have hdiv : (m : ℝ) ≤ (i : ℝ) / 4 + 7 / 4 := by
      have hnat : 4 * ((i + 3) / 4) ≤ i + 3 := Nat.mul_div_le (i + 3) 4
      have hreal : (4 : ℝ) * (((i + 3) / 4 : ℕ) : ℝ) ≤ (i : ℝ) + 3 := by exact_mod_cast hnat
      have hm_cast : (m : ℝ) = (((i + 3) / 4 : ℕ) : ℝ) + 1 := by simp [m]
      linarith
    have h1 : 1 + (i : ℝ) * (51 / 625 : ℝ) ≤ (1 + (51 / 625 : ℝ)) ^ i :=
      one_add_mul_le_pow (by norm_num) i
    have h2 : (1 + (51 / 625 : ℝ)) = (676 / 625 : ℝ) := by norm_num
    rw [h2] at h1
    linarith
  have hpi : (27751 / 625 : ℝ) * Real.log B ≤ Real.pi * t ^ 2 := by
    nlinarith [Real.pi_gt_d2]
  have hexp : ((d : ℝ) + (m : ℝ)) * Real.log B ≤ Real.pi * (t ^ 2 * (676 / 625 : ℝ) ^ i) := by
    have hsum : (d : ℝ) + (m : ℝ) ≤ (27751 / 625 : ℝ) * (676 / 625 : ℝ) ^ i := by linarith
    calc ((d : ℝ) + (m : ℝ)) * Real.log B
        ≤ ((27751 / 625 : ℝ) * (676 / 625 : ℝ) ^ i) * Real.log B := mul_le_mul_of_nonneg_right hsum hlogB_nn
      _ = ((27751 / 625 : ℝ) * Real.log B) * (676 / 625 : ℝ) ^ i := by ring
      _ ≤ (Real.pi * t ^ 2) * (676 / 625 : ℝ) ^ i := mul_le_mul_of_nonneg_right hpi hq_pos.le
      _ = Real.pi * (t ^ 2 * (676 / 625 : ℝ) ^ i) := by ring
  have hweight : Real.exp (-Real.pi * (t ^ 2 * (676 / 625 : ℝ) ^ i)) ≤ 1 / (B ^ d * B ^ m) := by
    rw [one_div, ← Real.exp_log hB_pos, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_neg, Real.exp_le_exp]
    linarith
  have hgain : (2 : ℝ) ^ (i + 3) ≤ B ^ m := by
    have hm4 : i + 3 ≤ 4 * m := by omega
    calc (2 : ℝ) ^ (i + 3) ≤ (2 : ℝ) ^ (4 * m) := pow_le_pow_right₀ (by norm_num) hm4
      _ = (16 : ℝ) ^ m := by rw [pow_mul]; norm_num
      _ ≤ B ^ m := pow_le_pow_left₀ (by norm_num) hB_ge16 m
  have hBd_pos : 0 < B ^ d := pow_pos hB_pos d
  calc 2 * (Nat.choose (n + d) d : ℝ) * Real.exp (-Real.pi * (t ^ 2 * (676 / 625 : ℝ) ^ i))
      ≤ 2 * B ^ d * (1 / (B ^ d * B ^ m)) := by gcongr; exact choose_add_le_pow_38 hd_ge38
    _ = 2 / B ^ m := by field_simp
    _ ≤ 2 / (2 : ℝ) ^ (i + 3) := by gcongr
    _ = 1 / 4 * (1 / 2 : ℝ) ^ i := by rw [pow_add, one_div_pow]; norm_num; ring

private theorem gaussianMass_le_142 {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} {t : ℝ} (h : Euclid.IsDiscreteLattice L) (hrk : 2 ^ 8 ≤ latticeRank L)
    (stable : ∀ W ≤ L, 1 ≤ Euclid.covolume W) (ht : 0 < t)
    (wide : (142 / 10 : ℝ) * Real.log ((272 / 100 : ℝ) * ((latticeRank L : ℝ) / 38 + 1)) ≤ t ^ 2) :
    gaussianMass (1 / t) (L : Set V) ≤ 3 / 2 := by
  classical
  rcases eq_or_ne L ⊥ with rfl | h0
  · rw [gaussianMass, Submodule.bot_coe, tsum_singleton, gaussianWeight_zero]; norm_num
  refine Real.tsum_le_of_sum_le (fun _ => (gaussianWeight_pos ..).le) fun (S : Finset L) => ?_
  have long (w : L) (hw : w ≠ 0) : 1 ≤ ‖(w : V)‖ :=
    Euclid.covol_span_singleton (x := (w : V)) (by simpa using hw) ▸
      stable _ ((Submodule.span_singleton_le_iff_mem ..).2 w.2)
  have hr1 : (1 : ℝ) < 26 / 25 := by norm_num
  choose! shell lower upper using fun w hw => exists_nat_pow_near (long w hw) hr1
  obtain ⟨N, hN⟩ : ∃ N, ∀ w ∈ S.erase 0, shell w ∈ Finset.range N :=
    ⟨S.sup shell + 1, fun w hw => Finset.mem_range_succ_iff.2 (Finset.le_sup (Finset.mem_of_mem_erase hw))⟩
  have shells (i : ℕ) :
      ∑ w ∈ S.erase 0 with shell w = i, gaussianWeight (1 / t) (w : V) ≤ 1 / 4 * (1 / 2 : ℝ) ^ i := by
    set T := S.erase 0 |>.filter (fun w => shell w = i)
    have hmem : ∀ w ∈ T, (26 / 25 : ℝ) ^ i ≤ ‖(w : V)‖ ∧ ‖(w : V)‖ ≤ (26 / 25 : ℝ) ^ (i + 1) := by
      intro w hw; obtain ⟨hm, rfl⟩ := Finset.mem_filter.1 hw
      exact ⟨lower w (Finset.ne_of_mem_erase hm), (upper w (Finset.ne_of_mem_erase hm)).le⟩
    have hcount := card_le_choose_38 h stable (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 26 / 25)) T
      fun w hw => (hmem w hw).2
    have hweight (w) (hw : w ∈ T) :
        gaussianWeight (1 / t) (w : V) ≤ Real.exp (-Real.pi * (t ^ 2 * (676 / 625 : ℝ) ^ i)) := by
      have hsq : (676 / 625 : ℝ) ^ i ≤ ‖(w : V)‖ ^ 2 := by
        have h1 : ((26 / 25 : ℝ) ^ i) ^ 2 ≤ ‖(w : V)‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hmem w hw).1 2
        have h2 : ((26 / 25 : ℝ) ^ i) ^ 2 = (676 / 625 : ℝ) ^ i := by
          rw [← pow_mul, mul_comm i 2, pow_mul]; norm_num
        linarith
      rw [gaussianWeight]
      have hdiv : ‖(w : V)‖ ^ 2 / (1 / t) ^ 2 = t ^ 2 * ‖(w : V)‖ ^ 2 := by field_simp
      rw [hdiv, neg_mul, neg_mul]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (sq_nonneg t)) Real.pi_pos.le))
    calc ∑ w ∈ T, gaussianWeight (1 / t) (w : V)
        ≤ (T.card : ℝ) * Real.exp (-Real.pi * (t ^ 2 * (676 / 625 : ℝ) ^ i)) :=
          (Finset.sum_le_card_nsmul _ _ _ hweight).trans_eq (nsmul_eq_mul ..)
      _ ≤ 2 * (Nat.choose (latticeRank L + ⌊38 * (((26 / 25 : ℝ) ^ (i + 1)) ^ 2)⌋₊)
            ⌊38 * (((26 / 25 : ℝ) ^ (i + 1)) ^ 2)⌋₊ : ℝ) *
            Real.exp (-Real.pi * (t ^ 2 * (676 / 625 : ℝ) ^ i)) := by gcongr; exact_mod_cast hcount
      _ ≤ 1 / 4 * (1 / 2 : ℝ) ^ i := count_mul_weight_le_142 hrk wide i
  calc ∑ w ∈ S, gaussianWeight (1 / t) (w : V)
      ≤ ∑ w ∈ insert 0 (S.erase 0), gaussianWeight (1 / t) (w : V) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert_iff.2 Finset.Subset.rfl)
          fun _ _ _ => (gaussianWeight_pos ..).le
    _ = 1 + ∑ i ∈ Finset.range N, ∑ w ∈ S.erase 0 with shell w = i, gaussianWeight (1 / t) (w : V) := by
        rw [Finset.sum_insert (Finset.notMem_erase 0 S), Finset.sum_fiberwise_of_maps_to hN,
          Submodule.coe_zero, gaussianWeight_zero]
    _ ≤ 1 + 1 / 4 * ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i := by
        rw [Finset.mul_sum]; gcongr with i; exact shells i
    _ ≤ 3 / 2 := by have hgeom : ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le N; linarith

private theorem rhoSet_div_le_142 {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {X : Submodule ℤ F} (h : Euclid.IsDiscreteLattice X) (h0 : X ≠ ⊥) (hrk_ge : 2 ^ 8 ≤ latticeRank X)
    {l t : ℝ} (hl : 0 < l) (ht : 0 < t)
    (hX : ENNReal.ofReal l ≤ Euclid.extendedMinNormalizedDet X)
    (wide : (142 / 10 : ℝ) * Real.log ((272 / 100 : ℝ) * ((latticeRank X : ℝ) / 38 + 1)) ≤ t ^ 2) :
    gaussianMass (l / t) (X : Set F) ≤ 3 / 2 := by
  have scale (x : F) (_ : x ∈ linearSpan X) : ‖LinearMap.lsmul ℝ F l⁻¹ x‖ = l⁻¹ * ‖x‖ := by
    simp [norm_smul, hl.le]
  have similar := h.similar_linearImage (inv_pos.2 hl) scale
  have hL := similar.isLat
  have hrk := similar.rk_eq
  have one_le : 1 ≤ Euclid.minNormalizedDet (linearImage (LinearMap.lsmul ℝ F l⁻¹) X) := by
    rwa [similar.minNormalizedDet_eq, one_le_inv_mul₀ hl, ← ENNReal.ofReal_le_ofReal_iff
      (Euclid.minNormalizedDet_nonneg X), Euclid.ofReal_minNormalizedDet h0]
  have key := gaussianMass_le_142 hL (by rwa [hrk])
    (fun W hW => (one_le_pow₀ one_le).trans (hL.minNormalizedDet_pow_le hW)) ht (by rwa [hrk])
  have hi := smul_right_injective F (inv_pos.2 hl).ne'
  refine le_of_eq_of_le ?_ key
  refine .trans (tsum_congr fun y => ?_) (tsum_image (gaussianWeight (1 / t)) hi.injOn).symm
  rw [gaussianWeight, gaussianWeight, norm_smul, norm_inv, norm_of_nonneg hl.le]
  congr 1; field_simp

public theorem isT0_hermite {a q : ℕ} (ha : 8 ≤ a) (hq : q ≠ 0) : MLWE.IsT0 a q (tHermite (2 ^ a)) := by
  have ht_pos : 0 < tHermite (2 ^ a) := lt_of_lt_of_le one_pos (one_le_tHermite a)
  have hnonneg : 0 ≤ (142 / 10 : ℝ) * Real.log ((272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 38 + 1)) := by
    have h1 : (1 : ℝ) ≤ (272 / 100 : ℝ) * (((2 ^ a : ℕ) : ℝ) / 38 + 1) := by
      have : (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by positivity
      linarith
    exact mul_nonneg (by norm_num) (Real.log_nonneg h1)
  have hrk8 : 2 ^ 8 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha
  have mass {X : Submodule ℤ (EuclideanSpace ℝ (Fin (2 ^ a)))} (h : Euclid.IsDiscreteLattice X)
      (rank : latticeRank X = 2 ^ a) (semistable : Euclid.Semistable X) :
      gaussianMass (Euclid.normalizedDet X / tHermite (2 ^ a)) (SetLike.coe X) ≤ 3 / 2 := by
    refine rhoSet_div_le_142 h semistable.1 (rank.symm ▸ hrk8) h.nd_pos ht_pos semistable.ndMin_eq.ge ?_
    rw [rank, tHermite, Real.sq_sqrt hnonneg]
  have hne_bot : ∀ 𝔞 ∈ idealDivisors (2 ^ a) q, 𝔞 ≠ ⊥ := by
    intro 𝔞 h𝔞 hbot; subst hbot; exact hq (by simpa using (mem_idealDivisors_iff_mem hq).1 h𝔞)
  refine ⟨one_le_tHermite a, fun 𝔞 h𝔞 => ?_, fun 𝔞 h𝔞 => ?_⟩ <;>
    obtain ⟨⟨rank, semistable, nd_eq⟩, rank', semistable', nd_eq'⟩ := ideal_and_dual (hne_bot 𝔞 h𝔞)
  · exact nd_eq ▸ mass (isLat_idealLat 𝔞) rank semistable
  · rw [← div_div, ← nd_eq']; exact mass (isLat_idealLat 𝔞).isLat_dual rank' semistable'

/-- `(Large modulus)` for `ML-KEM-768` (`r = 3`) with `t₀ = tHermite (2 ^ a)` starting at **`a ≥ 8`** (`n ≥ 256`)! -/
public theorem largeModulus_hermite_768 {a q : ℕ} (ha : 8 ≤ a) (hq : q.Prime) (h13 : 13 * 2 ^ a ≤ q) :
    MLWE.LargeModulus (2 ^ a) q 3 3 1 (tHermite (2 ^ a)) := by
  have hq_ge : (13 * (2 : ℝ) ^ a) ≤ (q : ℝ) := by exact_mod_cast h13
  have hind : ∀ a' : ℕ, 8 ≤ a' → (4 : ℝ) * ((434 / 10 : ℝ) + 10 * ((a' - 8 : ℕ) : ℝ)) ^ 6 ≤ (13 * (2 : ℝ) ^ a') ^ 3 := by
    intro a' ha'
    induction a', ha' using Nat.le_induction with
    | base => norm_num
    | succ a ha ih =>
      have hsucc : ((a + 1 - 8 : ℕ) : ℝ) = ((a - 8 : ℕ) : ℝ) + 1 := by
        have : a + 1 - 8 = (a - 8) + 1 := by omega
        rw [this]; push_cast; ring
      have ha_nn : (0 : ℝ) ≤ ((a - 8 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hstep : ((434 / 10 : ℝ) + 10 * ((a + 1 - 8 : ℕ) : ℝ)) ^ 2 ≤
          2 * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 2 := by
        rw [hsucc]; nlinarith
      have hpow6 : ((434 / 10 : ℝ) + 10 * ((a + 1 - 8 : ℕ) : ℝ)) ^ 6 ≤
          8 * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 6 := by
        calc ((434 / 10 : ℝ) + 10 * ((a + 1 - 8 : ℕ) : ℝ)) ^ 6
            = (((434 / 10 : ℝ) + 10 * ((a + 1 - 8 : ℕ) : ℝ)) ^ 2) ^ 3 := by ring
          _ ≤ (2 * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hstep 3
          _ = 8 * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 6 := by ring
      calc (4 : ℝ) * ((434 / 10 : ℝ) + 10 * ((a + 1 - 8 : ℕ) : ℝ)) ^ 6
          ≤ 8 * ((4 : ℝ) * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 6) := by linarith
        _ ≤ 8 * (13 * (2 : ℝ) ^ a) ^ 3 := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (13 * (2 : ℝ) ^ (a + 1)) ^ 3 := by rw [pow_succ']; ring
  rw [MLWE.LargeModulus, div_one]
  have hexp : ((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) = 3 / 2 := by norm_num
  rw [hexp]
  have hθ_nn : 0 ≤ thetaQ (2 ^ a) q := rpow_nonneg (by positivity) _
  have ht_pos : 0 < tHermite (2 ^ a) := lt_of_lt_of_le one_pos (one_le_tHermite a)
  have hsq : (thetaQ (2 ^ a) q * tHermite (2 ^ a) ^ (3 + 3)) ^ 2 ≤ ((q : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have hrhs : ((q : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (q : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hq_nn]
      have h32 : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h32, Real.rpow_natCast]
    rw [hrhs, mul_pow, ← pow_mul]
    have hpow : tHermite (2 ^ a) ^ ((3 + 3) * 2) = (tHermite (2 ^ a) ^ 2) ^ 6 := by ring
    rw [hpow]
    calc thetaQ (2 ^ a) q ^ 2 * (tHermite (2 ^ a) ^ 2) ^ 6
        ≤ 2 ^ 2 * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 6 := by
            gcongr
            · exact thetaQ_le_two hq
            · exact tHermite_sq_le ha
      _ = 4 * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 6 := by norm_num
      _ ≤ (13 * (2 : ℝ) ^ a) ^ 3 := hind a ha
      _ ≤ (q : ℝ) ^ 3 := by gcongr
  exact le_of_sq_le_sq hsq (by positivity)

/-- Fixed-secret uniqueness: no other `(s', e')` in `[-B, B]^d × [-B', B']^m` solves `A s' + e' = A s + e (mod q)`. -/
@[expose] public def UniqueAt {n q d m : ℕ} [NeZero n] (B B' : ℕ) (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))
    (s : Fin d → Negacyclic ℤ n) (e : Fin m → Negacyclic ℤ n) : Prop :=
  ∀ s' e', MLWE.IsSolution A (MLWE.sample A s e) s' e' →
    KEM.CoefLe B (KEM.rows s') → KEM.CoefLe B' (KEM.rows e') → s' = s ∧ e' = e

/-- Fixed-secret uniqueness probability for `ML-KEM-768` (`B = B' = 2, d = m = 3, q ≥ 13 * 2^a`) starting at
**`a ≥ 8` (`n ≥ 256`)**: union-bounding over `(s', e') ∈ [-2, 2]^{6n}` (`5^{6n}` instead of `9^{6n}`) gives
`(25 * 4 * √(2^a) / q)^(3 * 2^a) ≤ (100 / 208)^(3 * 2^a) ≤ (1 / 2)^(2^a)`. -/
private theorem prob_not_uniqueAt_768_fixed {a q : ℕ} [NeZero q] (ha : 8 ≤ a) (h13 : 13 * 2 ^ a ≤ q)
    (s₀ : Fin 3 → Negacyclic ℤ (2 ^ a)) (e₀ : Fin 3 → Negacyclic ℤ (2 ^ a))
    (hs₀ : KEM.CoefLe 2 (KEM.rows s₀)) (he₀ : KEM.CoefLe 2 (KEM.rows e₀)) :
    (unif (Matrix (Fin 3) (Fin 3) (NegacyclicMod (2 ^ a) q))).real {A | ¬UniqueAt 2 2 A s₀ e₀} ≤
      (1 / 2 : ℝ) ^ (2 ^ a) := by
  let box5 : Finset (Fin 3 ⊕ Fin 3 → Fin (2 ^ a) → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-2 : ℤ) 2
  let z (v : Fin 3 ⊕ Fin 3 → Fin (2 ^ a) → ℤ) (i : Fin 3 ⊕ Fin 3) : Negacyclic ℤ (2 ^ a) :=
    Negacyclic.ofCoefficients (v i)
  let diff (v : Fin 3 ⊕ Fin 3 → Fin (2 ^ a) → ℤ) : Fin 3 ⊕ Fin 3 → Negacyclic ℤ (2 ^ a) :=
    Sum.elim (fun i => s₀ i - z v (.inl i)) (fun i => z v (.inr i) - e₀ i)
  have mem_box5 {v} : v ∈ box5 ↔ ∀ i j, |v i j| ≤ (2 : ℤ) := by
    simp only [box5, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
  have card_box5 : (box5.card : ℝ) = ((25 : ℝ) ^ 3) ^ (2 ^ a) := by
    have hlen : ((2 : ℤ) + 1 - (-2 : ℤ)).toNat = 5 := by decide
    simp only [box5, Fintype.card_piFinset, Int.card_Icc, hlen, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_sum, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, ← pow_mul]
    have h25 : (25 : ℝ) = (5 : ℝ) ^ 2 := by norm_num
    rw [h25, ← pow_mul]
    congr 1; ring
  have hq4 : 4 < q := by
    have : 256 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha
    omega
  have cover : {A : Matrix (Fin 3) (Fin 3) (NegacyclicMod (2 ^ a) q) | ¬UniqueAt 2 2 A s₀ e₀} ⊆
      ⋃ v ∈ box5.filter (fun v => diff v ∘ Sum.inl ≠ 0), {A | diff v ∈ MLWE.qary (q := q) A} := by
    intro A hA
    simp only [Set.mem_ofPred_eq, UniqueAt] at hA
    push Not at hA
    obtain ⟨s', e', hsol, hs', he', hne⟩ := hA
    let v : Fin 3 ⊕ Fin 3 → Fin (2 ^ a) → ℤ :=
      Sum.elim (fun i => (s' i).coefficients) (fun i => (e' i).coefficients)
    have hv_box : v ∈ box5 := mem_box5.2 fun i j => by
      cases i with
      | inl i => simpa [v, KEM.rows] using hs' i j
      | inr i => simpa [v, KEM.rows] using he' i j
    have hdiff_inl : diff v ∘ Sum.inl = fun i => s₀ i - s' i := by
      ext i; simp [diff, z, v, Negacyclic.ofCoefficients_coefficients]
    have hdiff_inr : diff v ∘ Sum.inr = fun i => e' i - e₀ i := by
      ext i; simp [diff, z, v, Negacyclic.ofCoefficients_coefficients]
    have hmem_qary : diff v ∈ MLWE.qary (q := q) A := by
      simp only [MLWE.IsSolution, MLWE.sample] at hsol
      rw [MLWE.mem_qary]
      have h1 : reduceVector q (diff v ∘ Sum.inl) = reduceVector q s₀ - reduceVector q s' := by
        rw [hdiff_inl]; ext i; simp [reduceVector]
      have h2 : reduceVector q (diff v ∘ Sum.inr) = reduceVector q e' - reduceVector q e₀ := by
        rw [hdiff_inr]; ext i; simp [reduceVector]
      rw [h1, h2, Matrix.mulVec_sub]
      rw [sub_eq_sub_iff_add_eq_add, add_comm (reduceVector q e'), add_comm (A.mulVec (reduceVector q s₀))]
      rw [add_comm (reduceVector q e₀)]
      exact hsol.symm
    have hne_s : diff v ∘ Sum.inl ≠ 0 := by
      intro hzero
      have hs_eq : s' = s₀ := by
        funext i
        have hi : s₀ i - s' i = 0 := by
          have := congrFun hzero i
          simpa [diff, z, v, Negacyclic.ofCoefficients_coefficients] using this
        exact (sub_eq_zero.1 hi).symm
      apply hne hs_eq
      subst hs_eq
      simp only [MLWE.IsSolution, MLWE.sample, add_right_inj] at hsol
      ext i j
      have hmod : ((e' i).coefficients j : ZMod q) = ((e₀ i).coefficients j : ZMod q) := by
        have hi := congrFun hsol i
        have := congrArg (fun p => p.coefficients j) hi
        simpa [reduceVector] using this.symm
      have hsub : ((e' i).coefficients j - (e₀ i).coefficients j : ℤ) = 0 := by
        have hdvd : (q : ℤ) ∣ (e' i).coefficients j - (e₀ i).coefficients j := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.2 hmod
        have habs : |(e' i).coefficients j - (e₀ i).coefficients j| ≤ 4 := by
          have h1 := he' i j; have h2 := he₀ i j
          simp only [KEM.rows] at h1 h2
          rw [abs_le] at h1 h2 ⊢; omega
        exact Int.eq_zero_of_abs_lt_dvd hdvd (by omega)
      exact sub_eq_zero.1 hsub
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hv_box, hne_s⟩)) hmem_qary
  have hsum : (unif (Matrix (Fin 3) (Fin 3) (NegacyclicMod (2 ^ a) q))).real {A | ¬UniqueAt 2 2 A s₀ e₀} ≤
      (box5.card : ℝ) * (((4 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ)) ^ 3) ^ (2 ^ a) := by
    calc _ ≤ (unif _).real (⋃ v ∈ box5.filter (fun v => diff v ∘ Sum.inl ≠ 0), {A | diff v ∈ MLWE.qary (q := q) A}) :=
          measureReal_mono cover (measure_ne_top _ _)
      _ ≤ ∑ v ∈ box5.filter (fun v => diff v ∘ Sum.inl ≠ 0), (unif _).real {A | diff v ∈ MLWE.qary (q := q) A} :=
          measureReal_biUnion_finset_le ..
      _ ≤ ∑ _v ∈ box5.filter (fun v => diff v ∘ Sum.inl ≠ 0),
            (((4 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ)) ^ 3) ^ (2 ^ a) := by
          gcongr with v hv
          obtain ⟨hv_box, hne_s⟩ := Finset.mem_filter.1 hv
          have hsmall : ∀ i j, |(diff v (.inl i)).coefficients j| ≤ (4 : ℤ) := by
            intro i j
            have h1 := mem_box5.1 hv_box (.inl i) j
            have h2 := hs₀ i j
            simp only [KEM.rows] at h2
            simp only [diff, Sum.elim_inl, z, map_sub, Pi.sub_apply, Negacyclic.coefficients_ofCoefficients]
            rw [abs_le] at h1 h2 ⊢; omega
          simpa using KEM.prob_mem_qary_le (b := 4) hne_s hsmall
      _ ≤ (box5.card : ℝ) * (((4 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ)) ^ 3) ^ (2 ^ a) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact Finset.filter_subset ..
  refine hsum.trans ?_
  rw [card_box5, ← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ (2 ^ a)
  have hsqrt : (16 : ℝ) ≤ √((2 ^ a : ℕ) : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (256 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right two_pos ha
    linarith
  have hq13 : (13 : ℝ) * ((2 ^ a : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h13
  have hratio : (25 : ℝ) * ((4 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ)) ≤ 1 / 2 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hq_pos]
    have hsq : √((2 ^ a : ℕ) : ℝ) ^ 2 = ((2 ^ a : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have h1 : (16 : ℝ) * √((2 ^ a : ℕ) : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by
      nlinarith [Real.sqrt_nonneg ((2 ^ a : ℕ) : ℝ)]
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4]
    linarith
  calc (25 * ((4 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ))) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hratio 3
    _ ≤ 1 / 2 := by norm_num

public theorem prob_not_uniqueAt_768 {Ω : Type} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
    {a q : ℕ} [NeZero q] (ha : 8 ≤ a) (h13 : 13 * 2 ^ a ≤ q)
    {A : Ω → Matrix (Fin 3) (Fin 3) (NegacyclicMod (2 ^ a) q)}
    {s : Ω → Fin 3 → Negacyclic ℤ (2 ^ a)} {e : Ω → Fin 3 → Negacyclic ℤ (2 ^ a)}
    (draws : Draws (unif Ω) (binomial 2) (binomial 2) A s e)
    (hs_le : ∀ ω, KEM.CoefLe 2 (KEM.rows (s ω))) (he_le : ∀ ω, KEM.CoefLe 2 (KEM.rows (e ω))) :
    (unif Ω).real {ω | ¬UniqueAt 2 2 (A ω) (s ω) (e ω)} ≤ (1 / 2 : ℝ) ^ (2 ^ a) := by
  let box5 : Finset (Fin 3 ⊕ Fin 3 → Fin (2 ^ a) → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-2 : ℤ) 2
  let c (ω : Ω) : (Fin 3 ⊕ Fin 3) × Fin (2 ^ a) → ℤ := fun p => MLWE.coef (s ω) (e ω) p
  let toPair (v : Fin 3 ⊕ Fin 3 → Fin (2 ^ a) → ℤ) : (Fin 3 ⊕ Fin 3) × Fin (2 ^ a) → ℤ := fun p => v p.1 p.2
  let sOf (v : Fin 3 ⊕ Fin 3 → Fin (2 ^ a) → ℤ) : Fin 3 → Negacyclic ℤ (2 ^ a) :=
    fun i => Negacyclic.ofCoefficients (v (.inl i))
  let eOf (v : Fin 3 ⊕ Fin 3 → Fin (2 ^ a) → ℤ) : Fin 3 → Negacyclic ℤ (2 ^ a) :=
    fun i => Negacyclic.ofCoefficients (v (.inr i))
  have hcover : {ω : Ω | ¬UniqueAt 2 2 (A ω) (s ω) (e ω)} ⊆
      ⋃ v ∈ box5, {ω : Ω | ¬UniqueAt 2 2 (A ω) (sOf v) (eOf v)} ∩ {ω : Ω | c ω = toPair v} := by
    intro ω hω
    let v : Fin 3 ⊕ Fin 3 → Fin (2 ^ a) → ℤ :=
      Sum.elim (fun i => (s ω i).coefficients) (fun i => (e ω i).coefficients)
    have hv : v ∈ box5 := by
      simp only [box5, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
      intro i j; cases i with
      | inl i => simpa [v, KEM.rows] using hs_le ω i j
      | inr i => simpa [v, KEM.rows] using he_le ω i j
    have hs_eq : sOf v = s ω := by ext i; simp [sOf, v, Negacyclic.ofCoefficients_coefficients]
    have he_eq : eOf v = e ω := by ext i; simp [eOf, v, Negacyclic.ofCoefficients_coefficients]
    have hc_eq : c ω = toPair v := by
      ext ⟨i, j⟩; cases i <;> simp [c, toPair, v, MLWE.coef]
    exact Set.mem_biUnion (Finset.mem_coe.2 hv) ⟨by rwa [hs_eq, he_eq], hc_eq⟩
  have hterm : ∀ v ∈ box5,
      (unif Ω).real ({ω : Ω | ¬UniqueAt 2 2 (A ω) (sOf v) (eOf v)} ∩ {ω : Ω | c ω = toPair v}) ≤
      (1 / 2 : ℝ) ^ (2 ^ a) * (unif Ω).real {ω : Ω | c ω = toPair v} := by
    intro v hv
    have hs_v : KEM.CoefLe 2 (KEM.rows (sOf v)) := by
      intro i j
      simp only [KEM.rows, sOf, Negacyclic.coefficients_ofCoefficients]
      exact abs_le.2 (Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 ((Fintype.mem_piFinset.1 hv) (.inl i))) j))
    have he_v : KEM.CoefLe 2 (KEM.rows (eOf v)) := by
      intro i j
      simp only [KEM.rows, eOf, Negacyclic.coefficients_ofCoefficients]
      exact abs_le.2 (Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 ((Fintype.mem_piFinset.1 hv) (.inr i))) j))
    have hind_m := ProbabilityTheory.IndepFun.measure_inter_preimage_eq_mul draws.indepA
      {A | ¬UniqueAt 2 2 A (sOf v) (eOf v)} {toPair v} .of_discrete .of_discrete
    have hind : (unif Ω).real (A ⁻¹' {A | ¬UniqueAt 2 2 A (sOf v) (eOf v)} ∩
        (fun x p => MLWE.coef (s x) (e x) p) ⁻¹' {toPair v}) =
        (unif Ω).real (A ⁻¹' {A | ¬UniqueAt 2 2 A (sOf v) (eOf v)}) *
        (unif Ω).real ((fun x p => MLWE.coef (s x) (e x) p) ⁻¹' {toPair v}) := by
      simp only [Measure.real, hind_m, ENNReal.toReal_mul]
    have hpre : A ⁻¹' {A | ¬UniqueAt 2 2 A (sOf v) (eOf v)} ∩ (fun x p => MLWE.coef (s x) (e x) p) ⁻¹' {toPair v} =
        {ω : Ω | ¬UniqueAt 2 2 (A ω) (sOf v) (eOf v)} ∩ {ω : Ω | c ω = toPair v} := rfl
    rw [hpre] at hind
    rw [hind]
    have hA_eq : (unif Ω).real (A ⁻¹' {A | ¬UniqueAt 2 2 A (sOf v) (eOf v)}) =
        (unif _).real {A | ¬UniqueAt 2 2 A (sOf v) (eOf v)} :=
      draws.uniform.measureReal_eq .of_discrete
    rw [hA_eq]
    exact mul_le_mul_of_nonneg_right (prob_not_uniqueAt_768_fixed ha h13 (sOf v) (eOf v) hs_v he_v)
      measureReal_nonneg
  have hdisj : Set.PairwiseDisjoint (box5 : Set _) (fun v => {ω : Ω | c ω = toPair v}) := by
    intro v₁ _ v₂ _ hne
    change Disjoint {ω : Ω | c ω = toPair v₁} {ω : Ω | c ω = toPair v₂}
    rw [Set.disjoint_left]
    intro ω h1 h2
    apply hne
    ext i j
    have := congrFun (h1.symm.trans h2) (i, j)
    simpa [toPair] using this
  have hsum_prob : ∑ v ∈ box5, (unif Ω).real {ω : Ω | c ω = toPair v} ≤ 1 := by
    rw [← MeasureTheory.measureReal_biUnion_finset hdisj (fun _ _ => .of_discrete)]
    have : IsProbabilityMeasure (unif Ω) :=
      isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
    exact (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
  calc (unif Ω).real {ω | ¬UniqueAt 2 2 (A ω) (s ω) (e ω)}
      ≤ (unif Ω).real (⋃ v ∈ box5, {ω : Ω | ¬UniqueAt 2 2 (A ω) (sOf v) (eOf v)} ∩ {ω : Ω | c ω = toPair v}) :=
        measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ∑ v ∈ box5, (unif Ω).real ({ω : Ω | ¬UniqueAt 2 2 (A ω) (sOf v) (eOf v)} ∩ {ω : Ω | c ω = toPair v}) :=
        measureReal_biUnion_finset_le ..
    _ ≤ ∑ v ∈ box5, ((1 / 2 : ℝ) ^ (2 ^ a) * (unif Ω).real {ω : Ω | c ω = toPair v}) :=
        Finset.sum_le_sum hterm
    _ = (1 / 2 : ℝ) ^ (2 ^ a) * ∑ v ∈ box5, (unif Ω).real {ω : Ω | c ω = toPair v} :=
        (Finset.mul_sum ..).symm
    _ ≤ (1 / 2 : ℝ) ^ (2 ^ a) * 1 := mul_le_mul_of_nonneg_left hsum_prob (by positivity)
    _ = (1 / 2 : ℝ) ^ (2 ^ a) := mul_one _

private theorem numbers_768_256 {q : ℕ} (hq : 2 ≤ q) :
    MLWE.Numbers 3 3 q √(1 : ℚ) 1 (105 / 100) (3 / 10) := by
  refine ⟨by decide, by decide, hq, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem smallRate_768_256 {a q : ℕ} (h13 : 13 * 2 ^ a ≤ q) :
    MLWE.SmallRate (2 ^ a) q 3 3 KEM.errKey768 (105 / 100) (3 / 10) := by
  have hq_pos : 0 < q := by
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow; omega
  rw [MLWE.smallRate_iff_mul_le (by decide) (by positivity) hq_pos.ne' (by norm_num)]
  have hσ : KEM.errKey768.σ 3 3 = 1 := by
    simp [KEM.errKey768, KEM.errOf, MLWE.ErrParams.σ]
  rw [hσ, one_mul]
  have h2pow : ((2 : ℝ) ^ (3 / 10 : ℝ)) ^ 2 ≤ 8 / 5 := by
    have h1 : ((2 : ℝ) ^ (3 / 10 : ℝ)) ^ 2 = (2 : ℝ) ^ (3 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
    rw [h1]
    have h5 : ((2 : ℝ) ^ (3 / 5 : ℝ)) ^ 5 ≤ (8 / 5 : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by norm_num) h5
  have hsq : ((2 : ℝ) ^ (3 / 10 : ℝ) * (105 / 100 : ℝ) * √(((3 : ℝ) + (3 : ℝ)) * (2 ^ a : ℕ))) ^ 2 ≤
      ((q : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) + (3 : ℝ)))) ^ 2 := by
    have hrhs : ((q : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) + (3 : ℝ)))) ^ 2 = (q : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hrhs, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hq13 : (13 : ℝ) * ((2 ^ a : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h13
    have hn_nn : (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by positivity
    have hprod : ((2 : ℝ) ^ (3 / 10 : ℝ)) ^ 2 * (105 / 100 : ℝ) ^ 2 * ((3 : ℝ) + (3 : ℝ)) ≤ 13 := by
      nlinarith
    calc ((2 : ℝ) ^ (3 / 10 : ℝ)) ^ 2 * (105 / 100 : ℝ) ^ 2 * (((3 : ℝ) + (3 : ℝ)) * ((2 ^ a : ℕ) : ℝ))
        = (((2 : ℝ) ^ (3 / 10 : ℝ)) ^ 2 * (105 / 100 : ℝ) ^ 2 * ((3 : ℝ) + (3 : ℝ))) * ((2 ^ a : ℕ) : ℝ) := by ring
      _ ≤ 13 * ((2 ^ a : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hprod hn_nn
      _ ≤ (q : ℝ) := hq13
  exact le_of_sq_le_sq hsq (by positivity)

private theorem latExp_of_ge8_768 {n : ℝ} (hn : (2 ^ 8 : ℝ) ≤ n) :
    450 * (n + 2) ≤ Real.exp ((48 / 1000 : ℝ) * n) := by
  -- `(48/1000) * n = 12 * (n / 250)`; for `n ≥ 256`, `n / 250 + 1 ≥ 2.024`, `(2.024)^12 ≥ 4708 > 450 * 258 / 1`?
  -- Wait: `2.024^11 * (n/250 + 1) ≥ 2326 * (n/250 + 1) = 9.3 * n` — too small! Use `k = 10` (`n/250` → `n/208.33`):
  -- At `k = 8`: `48/1000 = 8 * (6/1000)`, `1 + 0.006 * 256 = 2.536`, `2.536^8 = 1690` — too small!
  -- Because `(1 + x/k)^k → e^x`: at `x = 12.288`, `e^{12.288} = 217,075`, while `450 * 258 = 116,100`!
  -- Using `exp(1) ≥ 2.718`: `exp(48/1000 * n) ≥ (2.718)^(12) * exp(48/1000 * (n - 256)) ≥ 162,754 * (1 + 0.048 * (n - 256))`!
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h12 : (160000 : ℝ) ≤ Real.exp 12 := by
    calc (160000 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 12 := by norm_num
      _ ≤ Real.exp 1 ^ 12 := pow_le_pow_left₀ (by norm_num) he 12
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
  have hsplit : (48 / 1000 : ℝ) * n = 12 + ((48 / 1000 : ℝ) * n - 12) := by ring
  rw [hsplit, Real.exp_add]
  have hlin : 1 + ((48 / 1000 : ℝ) * n - 12) ≤ Real.exp ((48 / 1000 : ℝ) * n - 12) := by
    linarith [Real.add_one_le_exp ((48 / 1000 : ℝ) * n - 12)]
  nlinarith

/-- Sharp count bound for literal NIST `ML-KEM-768` (`n ≥ 2^8 = 256`, `γ₀ = 105 / 100`, `η = 3 / 10`, `k' = 64`),
giving failure probability `≤ 2 ^ (-n / 64)` (`≥ 93.75%` full key recovery at `n = 256`, and `→ 1` exponentially). -/
private theorem count_le_768_256 {Ω : Type} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
    {a q : ℕ} (ha : 8 ≤ a) (hq : q.Prime) (h13 : 13 * 2 ^ a ≤ q) (hlog : q.log2 ≤ 2 ^ a)
    {A : Ω → Matrix (Fin 3) (Fin 3) (NegacyclicMod (2 ^ a) q)}
    {s : Ω → Fin 3 → Negacyclic ℤ (2 ^ a)} {e : Ω → Fin 3 → Negacyclic ℤ (2 ^ a)}
    (draws : Draws (unif Ω) (binomial 2) (binomial 2) A s e)
    (hs_le : ∀ ω, KEM.CoefLe 2 (KEM.rows (s ω))) (he_le : ∀ ω, KEM.CoefLe 2 (KEM.rows (e ω)))
    {good : Ω → Prop}
    (hgood : ∀ ω : Ω,
      (listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 (105 / 100) (3 / 10)).Sure filtAns
        (Contains (105 / 100 : ℚ) (s ω, e ω)) →
      UniqueAt 2 2 (A ω) (s ω) (e ω) → good ω) :
    2 ^ (2 ^ a) * Nat.card {ω : Ω // ¬good ω} ^ 64 ≤ Nat.card Ω ^ 64 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have num := numbers_768_256 hq.two_le
  have hω1 : KEM.errKey768.ω = 1 := by simp [KEM.errKey768, KEM.errOf, MLWE.ErrParams.ω]
  have num' : MLWE.Numbers 3 3 q KEM.errKey768.ω 1 (105 / 100) (3 / 10) := by
    rw [hω1]; simpa using num
  have mem := KEM.member_kemKey 3 2 (by omega) hq h13
  obtain ⟨-, independent, bounded⟩ := KEM.keyNumbers768.meets.rounded mem draws
  have hlarge : MLWE.LargeModulus (2 ^ a) q 3 3 KEM.errKey768.ω (tHermite (2 ^ a)) := by
    rw [hω1]; exact largeModulus_hermite_768 ha hq h13
  have bound := prob_listDecode (isT0_hermite ha hq.ne_zero) num' draws.uniform independent hlarge
    (by simpa using smallRate_768_256 h13)
  have hbounded : pZero (unif Ω) KEM.errKey768 s e = 0 := bounded
  rw [hbounded, add_zero] at bound
  have huniq := prob_not_uniqueAt_768 ha h13 draws hs_le he_le
  have hsub : {ω : Ω | ¬good ω} ⊆
      {ω | ¬(listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 (105 / 100) (3 / 10)).Sure filtAns
        (Contains (105 / 100 : ℚ) (s ω, e ω))} ∪
      {ω | ¬UniqueAt 2 2 (A ω) (s ω) (e ω)} := by
    intro ω hng; by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
    exact hng (hgood ω hmem.1 hmem.2)
  refine MLWE.count_le_of_prob (by norm_num : 1 ≤ 64) ?_
  have hunion : (unif Ω).real {ω | ¬good ω} ≤
      (unif Ω).real
        {ω | ¬(listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 (105 / 100) (3 / 10)).Sure filtAns
          (Contains (105 / 100 : ℚ) (s ω, e ω))} +
      (unif Ω).real {ω | ¬UniqueAt 2 2 (A ω) (s ω) (e ω)} :=
    (MeasureTheory.measureReal_mono hsub).trans (MeasureTheory.measureReal_union_le _ _)
  set n : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hn256 : (2 ^ 8 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast Nat.pow_le_pow_right two_pos ha
  have hn_nn : 0 ≤ n := by positivity
  have hlog_le : Real.log (2 * (q : ℝ)) ≤ n + 2 := log_two_mul_le_n_add_two hq.two_le hlog
  -- Split `1 = 1/3 + 1/3 + 1/3` for the 3 tail terms against `exp(-(7/10)/64 * n) ≤ 2^(-n/64)`!
  have hT1 : 12 * (3 / 2 : ℝ) ^ (3 + 3) * Real.log (2 * (q : ℝ)) * Real.exp (-(((3 / 10 : ℚ) : ℝ) / 5) * n) ≤
      (1 / 3 : ℝ) * Real.exp (-((7 / 10 : ℝ) / (64 : ℕ)) * n) := by
    refine mul_exp_le_frac (δ := 48 / 1000) hn_nn (by norm_num) (by push_cast; norm_num) ?_
    have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
      linarith)
    have h1 : (12 * (3 / 2 : ℝ) ^ (3 + 3) * Real.log (2 * (q : ℝ))) / (1 / 3 : ℝ) ≤ 450 * (n + 2) := by
      have : (12 * (3 / 2 : ℝ) ^ (3 + 3)) / (1 / 3 : ℝ) ≤ 450 := by norm_num
      nlinarith
    exact h1.trans (latExp_of_ge8_768 hn256)
  have hT2 : Real.exp (-((3 / 10 : ℚ) : ℝ) ^ 2 * (((3 + 3 : ℕ) : ℝ) * n) / KEM.errKey768.B₀ ^ 4) ≤
      (1 / 3 : ℝ) * Real.exp (-((7 / 10 : ℝ) / (64 : ℕ)) * n) := by
    have hB0 : KEM.errKey768.B₀ = 2 := by simp [KEM.errKey768, KEM.errOf]
    rw [hB0]
    have heq : -((3 / 10 : ℚ) : ℝ) ^ 2 * (((3 + 3 : ℕ) : ℝ) * n) / (2 : ℝ) ^ 4 = -(27 / 800 : ℝ) * n := by
      push_cast; ring
    rw [heq]
    have h1 := mul_exp_le_frac (C := 1) (α := 1 / 3) (c := (7 / 10 : ℝ) / (64 : ℕ)) (r := 27 / 800) (δ := 2 / 100)
      hn_nn (by norm_num) (by norm_num) (by
        have : (1 : ℝ) / (1 / 3 : ℝ) = 3 := by norm_num
        rw [this]
        linarith [Real.add_one_le_exp ((2 / 100 : ℝ) * n)])
    simpa using h1
  have hT3 : (1 / 2 : ℝ) ^ (2 ^ a) ≤ (1 / 3 : ℝ) * Real.exp (-((7 / 10 : ℝ) / (64 : ℕ)) * n) := by
    have hhalf : (1 / 2 : ℝ) ^ (2 ^ a) = Real.exp (-Real.log 2 * n) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos, one_div]
    rw [hhalf]
    have h1 := mul_exp_le_frac (C := 1) (α := 1 / 3) (c := (7 / 10 : ℝ) / (64 : ℕ)) (r := Real.log 2) (δ := 1 / 4)
      hn_nn (by norm_num) (by linarith [Real.log_two_gt_d9]) (by
        have : (1 : ℝ) / (1 / 3 : ℝ) = 3 := by norm_num
        rw [this]
        linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * n)])
    simpa using h1
  have hcomb : (unif Ω).real {ω | ¬good ω} ≤ Real.exp (-(7 / 10 : ℝ) / (64 : ℕ) * n) := by
    have hcast : ((3 : ℝ) + (3 : ℝ)) = ((3 + 3 : ℕ) : ℝ) := by norm_num
    have hbound' : (unif Ω).real
        {ω | ¬(listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 (105 / 100) (3 / 10)).Sure filtAns
          (Contains (105 / 100 : ℚ) (s ω, e ω))} ≤
        12 * (3 / 2 : ℝ) ^ (3 + 3) * Real.log (2 * (q : ℝ)) * Real.exp (-((3 / 10 : ℚ) / 5 : ℝ) * n) +
          Real.exp (-((3 / 10 : ℚ) : ℝ) ^ 2 * (((3 + 3 : ℕ) : ℝ) * n) / KEM.errKey768.B₀ ^ 4) := by
      simpa [hcast, n] using bound
    have hexp_eq : -((7 / 10 : ℝ) / (64 : ℕ)) * n = -(7 / 10 : ℝ) / (64 : ℕ) * n := by ring
    linarith [hunion, hbound', huniq, hT1, hT2, hT3, hexp_eq]
  exact hcomb.trans (exp_neg_point_seven_le_two_rpow (by norm_num) hn_nn)

/-! ## `ML-KEM-1024` (`rank = 4`, `η₁ = 2`) at Literal NIST `n ≥ 2 ^ 8 = 256` -/

public lemma largeModulus_hermite_1024 {a q : ℕ} (ha : 8 ≤ a) (hq : Nat.Prime q) (h13 : 13 * 2 ^ a ≤ q) :
    MLWE.LargeModulus (2 ^ a) q 4 4 1 (tHermite (2 ^ a)) := by
  have hq_ge : (13 : ℝ) * (2 : ℝ) ^ a ≤ (q : ℝ) := by exact_mod_cast h13
  have hind : ∀ a' : ℕ, 8 ≤ a' →
      (2 : ℝ) * ((434 / 10 : ℝ) + 10 * ((a' - 8 : ℕ) : ℝ)) ^ 4 ≤ (13 * (2 : ℝ) ^ a') ^ 2 := by
    intro a' ha'
    induction a', ha' using Nat.le_induction with
    | base => norm_num
    | succ a ha ih =>
      have hsucc : ((a + 1 - 8 : ℕ) : ℝ) = ((a - 8 : ℕ) : ℝ) + 1 := by
        have : a + 1 - 8 = (a - 8) + 1 := by omega
        rw [this]; push_cast; ring
      have ha_nn : (0 : ℝ) ≤ ((a - 8 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hstep : ((434 / 10 : ℝ) + 10 * ((a + 1 - 8 : ℕ) : ℝ)) ^ 2 ≤
          2 * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 2 := by
        rw [hsucc]; nlinarith
      have hpow4 : ((434 / 10 : ℝ) + 10 * ((a + 1 - 8 : ℕ) : ℝ)) ^ 4 ≤
          4 * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 4 := by
        calc ((434 / 10 : ℝ) + 10 * ((a + 1 - 8 : ℕ) : ℝ)) ^ 4
            = (((434 / 10 : ℝ) + 10 * ((a + 1 - 8 : ℕ) : ℝ)) ^ 2) ^ 2 := by ring
          _ ≤ (2 * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hstep 2
          _ = 4 * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 4 := by ring
      calc (2 : ℝ) * ((434 / 10 : ℝ) + 10 * ((a + 1 - 8 : ℕ) : ℝ)) ^ 4
          ≤ 4 * ((2 : ℝ) * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 4) := by linarith
        _ ≤ 4 * (13 * (2 : ℝ) ^ a) ^ 2 := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (13 * (2 : ℝ) ^ (a + 1)) ^ 2 := by rw [pow_succ']; ring
  rw [MLWE.LargeModulus, div_one]
  have hexp : ((4 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) + ((4 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]
  have hpow8 : tHermite (2 ^ a) ^ (4 + 4) = (tHermite (2 ^ a) ^ 2) ^ 4 := by ring
  rw [hpow8]
  calc thetaQ (2 ^ a) q * (tHermite (2 ^ a) ^ 2) ^ 4
      ≤ 2 * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 4 := by
          gcongr
          · exact thetaQ_le_two hq
          · exact tHermite_sq_le ha
    _ ≤ (13 * (2 : ℝ) ^ a) ^ 2 := hind a ha
    _ ≤ (q : ℝ) ^ 2 := by gcongr

private lemma prob_not_uniqueAt_1024_fixed {a q : ℕ} [NeZero q] (ha : 8 ≤ a) (h13 : 13 * 2 ^ a ≤ q)
    (s₀ e₀ : Fin 4 → Negacyclic ℤ (2 ^ a))
    (hs₀ : KEM.CoefLe 2 (KEM.rows s₀)) (he₀ : KEM.CoefLe 2 (KEM.rows e₀)) :
    (unif (Matrix (Fin 4) (Fin 4) (NegacyclicMod (2 ^ a) q))).real
      {A | ¬UniqueAt 2 2 A s₀ e₀} ≤ (1 / 2 : ℝ) ^ (2 ^ a) := by
  let box5 : Finset (Fin 4 ⊕ Fin 4 → Fin (2 ^ a) → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-2) 2
  have mem_box5 {v} : v ∈ box5 ↔ ∀ i j, |v i j| ≤ 2 := by
    simp [box5, abs_le]
  have card_box5 : (box5.card : ℝ) = ((25 : ℝ) ^ 4) ^ (2 ^ a) := by
    have hlen : ((2 : ℤ) + 1 - (-2 : ℤ)).toNat = 5 := by decide
    simp only [box5, Fintype.card_piFinset, Int.card_Icc, hlen, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_sum, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, ← pow_mul]
    have h25 : (25 : ℝ) = (5 : ℝ) ^ 2 := by norm_num
    rw [h25, ← pow_mul]
    congr 1; ring
  let z (v : Fin 4 ⊕ Fin 4 → Fin (2 ^ a) → ℤ) (i : Fin 4 ⊕ Fin 4) : Negacyclic ℤ (2 ^ a) :=
    Negacyclic.ofCoefficients (v i)
  let diff (v : Fin 4 ⊕ Fin 4 → Fin (2 ^ a) → ℤ) : Fin 4 ⊕ Fin 4 → Negacyclic ℤ (2 ^ a) :=
    Sum.elim (fun i => s₀ i - z v (.inl i)) (fun i => z v (.inr i) - e₀ i)
  have hsub : {A : Matrix (Fin 4) (Fin 4) (NegacyclicMod (2 ^ a) q) | ¬UniqueAt 2 2 A s₀ e₀} ⊆
      ⋃ v ∈ box5.filter (fun v => diff v ∘ Sum.inl ≠ 0), {A | diff v ∈ MLWE.qary A} := by
    intro A hA
    simp only [Set.mem_ofPred_eq, UniqueAt] at hA
    push Not at hA
    obtain ⟨s', e', hsol, hs', he', hne⟩ := hA
    let v : Fin 4 ⊕ Fin 4 → Fin (2 ^ a) → ℤ :=
      Sum.elim (fun i => (s' i).coefficients) (fun i => (e' i).coefficients)
    have hv_box : v ∈ box5 := mem_box5.2 fun i j => by
      cases i with
      | inl i => simpa [v, KEM.rows] using hs' i j
      | inr i => simpa [v, KEM.rows] using he' i j
    have hdiff_inl : diff v ∘ Sum.inl = fun i => s₀ i - s' i := by
      ext i; simp [diff, z, v, Negacyclic.ofCoefficients_coefficients]
    have hdiff_inr : diff v ∘ Sum.inr = fun i => e' i - e₀ i := by
      ext i; simp [diff, z, v, Negacyclic.ofCoefficients_coefficients]
    have hmem_qary : diff v ∈ MLWE.qary (q := q) A := by
      simp only [MLWE.IsSolution, MLWE.sample] at hsol
      rw [MLWE.mem_qary]
      have h1 : reduceVector q (diff v ∘ Sum.inl) = reduceVector q s₀ - reduceVector q s' := by
        rw [hdiff_inl]; ext i; simp [reduceVector]
      have h2 : reduceVector q (diff v ∘ Sum.inr) = reduceVector q e' - reduceVector q e₀ := by
        rw [hdiff_inr]; ext i; simp [reduceVector]
      rw [h1, h2, Matrix.mulVec_sub]
      rw [sub_eq_sub_iff_add_eq_add, add_comm (reduceVector q e'), add_comm (A.mulVec (reduceVector q s₀))]
      rw [add_comm (reduceVector q e₀)]
      exact hsol.symm
    have hne_s : diff v ∘ Sum.inl ≠ 0 := by
      intro hzero
      have hs_eq : s' = s₀ := by
        funext i
        have hi : s₀ i - s' i = 0 := by
          have := congrFun hzero i
          simpa [diff, z, v, Negacyclic.ofCoefficients_coefficients] using this
        exact (sub_eq_zero.1 hi).symm
      apply hne hs_eq
      subst hs_eq
      simp only [MLWE.IsSolution, MLWE.sample, add_right_inj] at hsol
      have hq_gt4 : (4 : ℤ) < q := by
        have : 256 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha
        omega
      ext i j
      have heq_mod : ((e' i).coefficients j : ZMod q) = ((e₀ i).coefficients j : ZMod q) := by
        have hi := congrFun hsol i
        have := congrArg (fun p => p.coefficients j) hi
        simpa [reduceVector] using this.symm
      have h1 := he' i j; have h2 := he₀ i j
      simp only [KEM.rows] at h1 h2
      have hdiff_small : |(e' i).coefficients j - (e₀ i).coefficients j| < q := by
        rw [abs_le] at h1 h2; rw [abs_lt]; omega
      have hdvd : (q : ℤ) ∣ (e' i).coefficients j - (e₀ i).coefficients j := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; exact heq_mod
      exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hdvd hdiff_small)
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hv_box, hne_s⟩)) hmem_qary
  have hunion : (unif (Matrix (Fin 4) (Fin 4) (NegacyclicMod (2 ^ a) q))).real
      {A | ¬UniqueAt 2 2 A s₀ e₀} ≤
      (box5.card : ℝ) * (((4 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ)) ^ 4) ^ (2 ^ a) := by
    calc (unif _).real {A | ¬UniqueAt 2 2 A s₀ e₀}
        ≤ (unif _).real (⋃ v ∈ box5.filter (fun v => diff v ∘ Sum.inl ≠ 0), {A | diff v ∈ MLWE.qary A}) :=
          MeasureTheory.measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ v ∈ box5.filter (fun v => diff v ∘ Sum.inl ≠ 0), (unif _).real {A | diff v ∈ MLWE.qary A} :=
          MeasureTheory.measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ box5.filter (fun v => diff v ∘ Sum.inl ≠ 0),
            (((4 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ)) ^ 4) ^ (2 ^ a) := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hv_box, hne_s⟩ := Finset.mem_filter.1 hv
          have hsmall : ∀ i j, |(diff v (.inl i)).coefficients j| ≤ (4 : ℤ) := by
            intro i j
            have h1 := mem_box5.1 hv_box (.inl i) j
            have h2 := hs₀ i j
            simp only [KEM.rows] at h2
            simp only [diff, Sum.elim_inl, z, map_sub, Pi.sub_apply, Negacyclic.coefficients_ofCoefficients]
            rw [abs_le] at h1 h2 ⊢; omega
          simpa using KEM.prob_mem_qary_le (b := 4) hne_s hsmall
      _ = ((box5.filter (fun v => diff v ∘ Sum.inl ≠ 0)).card : ℝ) *
            (((4 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ)) ^ 4) ^ (2 ^ a) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (box5.card : ℝ) * (((4 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ)) ^ 4) ^ (2 ^ a) := by
          gcongr; exact Finset.filter_subset ..
  have hn256 : (256 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right two_pos ha
  have hq13 : (13 : ℝ) * ((2 ^ a : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h13
  have hratio : (25 : ℝ) * ((4 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ)) ≤ 1 / 2 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hq_pos]
    have hsq : √((2 ^ a : ℕ) : ℝ) ^ 2 = ((2 ^ a : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have h1 : (16 : ℝ) * √((2 ^ a : ℕ) : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by
      nlinarith [Real.sqrt_nonneg ((2 ^ a : ℕ) : ℝ)]
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4]; linarith
  calc (unif _).real {A | ¬UniqueAt 2 2 A s₀ e₀}
      ≤ ((25 : ℝ) ^ 4) ^ (2 ^ a) * (((4 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ)) ^ 4) ^ (2 ^ a) := by
        rw [← card_box5]; exact hunion
    _ = (((25 : ℝ) * ((4 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ))) ^ 4) ^ (2 ^ a) := by
        rw [← mul_pow, ← mul_pow]
    _ ≤ ((1 / 2 : ℝ) ^ 4) ^ (2 ^ a) := by gcongr
    _ ≤ (1 / 2 : ℝ) ^ (2 ^ a) := by gcongr; norm_num

public lemma prob_not_uniqueAt_1024 {Ω : Type} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
    {a q : ℕ} [NeZero q] (ha : 8 ≤ a) (h13 : 13 * 2 ^ a ≤ q)
    {A : Ω → Matrix (Fin 4) (Fin 4) (NegacyclicMod (2 ^ a) q)}
    {s e : Ω → Fin 4 → Negacyclic ℤ (2 ^ a)}
    (draws : KEM.Draws (unif Ω) (KEM.binomial 2) (KEM.binomial 2) A s e)
    (hs_le : ∀ ω, KEM.CoefLe 2 (KEM.rows (s ω))) (he_le : ∀ ω, KEM.CoefLe 2 (KEM.rows (e ω))) :
    (unif Ω).real {ω | ¬UniqueAt 2 2 (A ω) (s ω) (e ω)} ≤ (1 / 2 : ℝ) ^ (2 ^ a) := by
  let box5 : Finset (Fin 4 ⊕ Fin 4 → Fin (2 ^ a) → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-2) 2
  let sOf (v : Fin 4 ⊕ Fin 4 → Fin (2 ^ a) → ℤ) : Fin 4 → Negacyclic ℤ (2 ^ a) :=
    fun i => Negacyclic.ofCoefficients (v (.inl i))
  let eOf (v : Fin 4 ⊕ Fin 4 → Fin (2 ^ a) → ℤ) : Fin 4 → Negacyclic ℤ (2 ^ a) :=
    fun i => Negacyclic.ofCoefficients (v (.inr i))
  let c (ω : Ω) : (Fin 4 ⊕ Fin 4) × Fin (2 ^ a) → ℤ := fun p => MLWE.coef (s ω) (e ω) p
  let toPair (v : Fin 4 ⊕ Fin 4 → Fin (2 ^ a) → ℤ) : (Fin 4 ⊕ Fin 4) × Fin (2 ^ a) → ℤ :=
    fun p => v p.1 p.2
  have hcover : {ω : Ω | ¬UniqueAt 2 2 (A ω) (s ω) (e ω)} ⊆
      ⋃ v ∈ box5, ({ω : Ω | ¬UniqueAt 2 2 (A ω) (sOf v) (eOf v)} ∩ {ω : Ω | c ω = toPair v}) := by
    intro ω hω
    let v : Fin 4 ⊕ Fin 4 → Fin (2 ^ a) → ℤ :=
      Sum.elim (fun i => (s ω i).coefficients) (fun i => (e ω i).coefficients)
    have hv : v ∈ box5 := by
      simp only [box5, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
      intro i j; cases i with
      | inl i => simpa [v, KEM.rows] using hs_le ω i j
      | inr i => simpa [v, KEM.rows] using he_le ω i j
    have hs_eq : sOf v = s ω := by ext i; simp [sOf, v, Negacyclic.ofCoefficients_coefficients]
    have he_eq : eOf v = e ω := by ext i; simp [eOf, v, Negacyclic.ofCoefficients_coefficients]
    have hc_eq : c ω = toPair v := by
      ext ⟨i, j⟩; cases i <;> simp [c, toPair, v, MLWE.coef]
    exact Set.mem_biUnion (Finset.mem_coe.2 hv) ⟨by rwa [hs_eq, he_eq], hc_eq⟩
  have hterm : ∀ v ∈ box5,
      (unif Ω).real ({ω : Ω | ¬UniqueAt 2 2 (A ω) (sOf v) (eOf v)} ∩ {ω : Ω | c ω = toPair v}) ≤
      (1 / 2 : ℝ) ^ (2 ^ a) * (unif Ω).real {ω : Ω | c ω = toPair v} := by
    intro v hv
    have hs_v : KEM.CoefLe 2 (KEM.rows (sOf v)) := by
      intro i j
      simp only [KEM.rows, sOf, Negacyclic.coefficients_ofCoefficients]
      exact abs_le.2 (Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 ((Fintype.mem_piFinset.1 hv) (.inl i))) j))
    have he_v : KEM.CoefLe 2 (KEM.rows (eOf v)) := by
      intro i j
      simp only [KEM.rows, eOf, Negacyclic.coefficients_ofCoefficients]
      exact abs_le.2 (Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 ((Fintype.mem_piFinset.1 hv) (.inr i))) j))
    have hind_m := ProbabilityTheory.IndepFun.measure_inter_preimage_eq_mul draws.indepA
      {A | ¬UniqueAt 2 2 A (sOf v) (eOf v)} {toPair v} .of_discrete .of_discrete
    have hind : (unif Ω).real (A ⁻¹' {A | ¬UniqueAt 2 2 A (sOf v) (eOf v)} ∩
        (fun x p => MLWE.coef (s x) (e x) p) ⁻¹' {toPair v}) =
        (unif Ω).real (A ⁻¹' {A | ¬UniqueAt 2 2 A (sOf v) (eOf v)}) *
        (unif Ω).real ((fun x p => MLWE.coef (s x) (e x) p) ⁻¹' {toPair v}) := by
      simp only [Measure.real, hind_m, ENNReal.toReal_mul]
    have hpre : A ⁻¹' {A | ¬UniqueAt 2 2 A (sOf v) (eOf v)} ∩ (fun x p => MLWE.coef (s x) (e x) p) ⁻¹' {toPair v} =
        {ω : Ω | ¬UniqueAt 2 2 (A ω) (sOf v) (eOf v)} ∩ {ω : Ω | c ω = toPair v} := rfl
    rw [hpre] at hind
    rw [hind]
    have hA_eq : (unif Ω).real (A ⁻¹' {A | ¬UniqueAt 2 2 A (sOf v) (eOf v)}) =
        (unif _).real {A | ¬UniqueAt 2 2 A (sOf v) (eOf v)} :=
      draws.uniform.measureReal_eq .of_discrete
    rw [hA_eq]
    exact mul_le_mul_of_nonneg_right (prob_not_uniqueAt_1024_fixed ha h13 (sOf v) (eOf v) hs_v he_v)
      MeasureTheory.measureReal_nonneg
  have hdisj : Set.PairwiseDisjoint (box5 : Set _) (fun v => {ω : Ω | c ω = toPair v}) := by
    intro v₁ _ v₂ _ hne
    change Disjoint {ω : Ω | c ω = toPair v₁} {ω : Ω | c ω = toPair v₂}
    rw [Set.disjoint_left]
    intro ω h1 h2
    apply hne; ext i j
    have := congrFun (h1.symm.trans h2) (i, j)
    simpa [toPair] using this
  have hsum_le_one : ∑ v ∈ box5, (unif Ω).real {ω : Ω | c ω = toPair v} ≤ 1 := by
    rw [← MeasureTheory.measureReal_biUnion_finset hdisj (fun _ _ => .of_discrete)]
    calc (unif Ω).real (⋃ v ∈ box5, {ω : Ω | c ω = toPair v})
        ≤ (unif Ω).real Set.univ := MeasureTheory.measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
      _ = 1 := MeasureTheory.probReal_univ
  calc (unif Ω).real {ω : Ω | ¬UniqueAt 2 2 (A ω) (s ω) (e ω)}
      ≤ (unif Ω).real (⋃ v ∈ box5, ({ω : Ω | ¬UniqueAt 2 2 (A ω) (sOf v) (eOf v)} ∩ {ω : Ω | c ω = toPair v})) :=
        MeasureTheory.measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ∑ v ∈ box5, (unif Ω).real ({ω : Ω | ¬UniqueAt 2 2 (A ω) (sOf v) (eOf v)} ∩ {ω : Ω | c ω = toPair v}) :=
        MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ v ∈ box5, (1 / 2 : ℝ) ^ (2 ^ a) * (unif Ω).real {ω : Ω | c ω = toPair v} :=
        Finset.sum_le_sum hterm
    _ = (1 / 2 : ℝ) ^ (2 ^ a) * ∑ v ∈ box5, (unif Ω).real {ω : Ω | c ω = toPair v} := by
        rw [Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) ^ (2 ^ a) * 1 := mul_le_mul_of_nonneg_left hsum_le_one (by positivity)
    _ = (1 / 2 : ℝ) ^ (2 ^ a) := mul_one _

private lemma numbers_1024_256 {q : ℕ} (hq : 2 ≤ q) :
    MLWE.Numbers 4 4 q √(1 : ℚ) 1 (105 / 100) (11 / 40) :=
  ⟨by decide, by decide, hq, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma smallRate_1024_256 {a q : ℕ} (h13 : 13 * 2 ^ a ≤ q) :
    MLWE.SmallRate (2 ^ a) q 4 4 KEM.errKey768 (105 / 100) (11 / 40) := by
  have hq_pos : 0 < q := by
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow; omega
  rw [MLWE.smallRate_iff_mul_le (by decide) (by positivity) hq_pos.ne' (by norm_num)]
  have hσ : KEM.errKey768.σ 4 4 = 1 := by
    simp [KEM.errKey768, KEM.errOf, MLWE.ErrParams.σ]
  rw [hσ, one_mul]
  have hpow2 : ((2 : ℝ) ^ (11 / 40 : ℝ)) ^ 2 ≤ 147 / 100 := by
    have h2 : ((2 : ℝ) ^ (11 / 40 : ℝ)) ^ 2 = (2 : ℝ) ^ (11 / 20 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h2]
    have h20 : ((2 : ℝ) ^ (11 / 20 : ℝ)) ^ (20 : ℕ) ≤ (147 / 100 : ℝ) ^ (20 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have h11 : (11 / 20 : ℝ) * ((20 : ℕ) : ℝ) = ((11 : ℕ) : ℝ) := by norm_num
      rw [h11, Real.rpow_natCast]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 20 ≠ 0) (by positivity) h20
  have hsq : ((2 : ℝ) ^ (11 / 40 : ℝ) * (105 / 100 : ℝ) * √(((4 : ℝ) + (4 : ℝ)) * (2 ^ a : ℕ))) ^ 2 ≤
      ((q : ℝ) ^ ((4 : ℝ) / ((4 : ℝ) + (4 : ℝ)))) ^ 2 := by
    have hrhs : ((q : ℝ) ^ ((4 : ℝ) / ((4 : ℝ) + (4 : ℝ)))) ^ 2 = (q : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hrhs, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hq13 : (13 : ℝ) * ((2 ^ a : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h13
    have hn_nn : (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by positivity
    have hprod : ((2 : ℝ) ^ (11 / 40 : ℝ)) ^ 2 * (105 / 100 : ℝ) ^ 2 * ((4 : ℝ) + (4 : ℝ)) ≤ 13 := by
      nlinarith
    calc ((2 : ℝ) ^ (11 / 40 : ℝ)) ^ 2 * (105 / 100 : ℝ) ^ 2 * (((4 : ℝ) + (4 : ℝ)) * ((2 ^ a : ℕ) : ℝ))
        = (((2 : ℝ) ^ (11 / 40 : ℝ)) ^ 2 * (105 / 100 : ℝ) ^ 2 * ((4 : ℝ) + (4 : ℝ))) * ((2 ^ a : ℕ) : ℝ) := by ring
      _ ≤ 13 * ((2 ^ a : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hprod hn_nn
      _ ≤ (q : ℝ) := hq13
  exact le_of_sq_le_sq hsq (by positivity)

private lemma log_two_mul_le_tight {q n : ℕ} (hq : 2 ≤ q) (hlog : q.log2 ≤ n) :
    Real.log (2 * (q : ℝ)) ≤ (7 / 10 : ℝ) * (n : ℝ) + 2 := by
  have hq_le : (q : ℝ) < (2 : ℝ) ^ (n + 1) := by
    have h1 : q < 2 ^ (q.log2 + 1) := by
      rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self one_lt_two q
    have hpow : 2 ^ (q.log2 + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right two_pos (by omega)
    exact_mod_cast h1.trans_le hpow
  have h2q : 2 * (q : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
    calc 2 * (q : ℝ) ≤ 2 * (2 : ℝ) ^ (n + 1) := by linarith
      _ = (2 : ℝ) ^ (n + 2) := by rw [pow_succ']; ring
  calc Real.log (2 * (q : ℝ))
      ≤ Real.log ((2 : ℝ) ^ (n + 2)) := Real.log_le_log (by positivity) h2q
    _ = ((n + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (n + 2)
    _ ≤ ((n : ℝ) + 2) * (7 / 10 : ℝ) := by
        push_cast; nlinarith [Real.log_two_lt_d9]
    _ ≤ (7 / 10 : ℝ) * (n : ℝ) + 2 := by linarith

private lemma latExp_of_ge8_1024 {n : ℝ} (hn : 2 ^ 8 ≤ n) :
    245 * n + 700 ≤ Real.exp ((44 / 1000 : ℝ) * n) := by
  -- At `n = 256`, `x = 0.044 * 256 = 11.264`, `e^x = 77964 > 63420 = 245 * 256 + 700`!
  -- Using `e^x = (e^(x/4))^4` with degree-4 Taylor on `y = x / 4 = 0.011 * n ≥ 2.816`:
  -- `1 + y + y^2/2 + y^3/6 + y^4/24 ≥ 1 + 2.816 + 3.965 + 3.722 + 2.620 = 14.123`,
  -- `(14.123)^4 = 39785` — use degree-5 on `y = x / 4`: `+ 1.475 = 15.598`, `15.598^4 = 59194`,
  -- even cleaner: `y = x / 8 = 0.0055 * n ≥ 1.408`, degree-4: `1 + y + y^2/2 + y^3/6 + y^4/24 ≥ 4.0279`,
  -- `4.0279^8 = 69,482 > 63,420`!!
  have hy_ge : (1408 / 1000 : ℝ) ≤ (55 / 10000 : ℝ) * n := by linarith
  have hy_nn : 0 ≤ (55 / 10000 : ℝ) * n := by linarith
  have ht := Real.sum_le_exp_of_nonneg hy_nn 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_ofNat] at ht
  set y : ℝ := (55 / 10000 : ℝ) * n
  have hbase : (402 / 100 : ℝ) * (y / (1408 / 1000 : ℝ)) ≤ Real.exp y := by
    have h1 : (402 / 100 : ℝ) * (y / (1408 / 1000 : ℝ)) ≤
        1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 := by
      have hy2 : (1408 / 1000 : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
      have hy3 : (1408 / 1000 : ℝ) ^ 3 ≤ y ^ 3 := by nlinarith
      have hy4 : (1408 / 1000 : ℝ) ^ 4 ≤ y ^ 4 := by nlinarith
      nlinarith
    linarith
  have hexp8 : Real.exp ((44 / 1000 : ℝ) * n) = (Real.exp y) ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp only [y]; push_cast; ring
  rw [hexp8]
  have hpow8 : ((402 / 100 : ℝ) * (y / (1408 / 1000 : ℝ))) ^ 8 ≤ (Real.exp y) ^ 8 :=
    pow_le_pow_left₀ (by positivity) hbase 8
  have hratio_ge : (1 : ℝ) ≤ y / (1408 / 1000 : ℝ) := by
    rw [one_le_div (by norm_num)]; exact hy_ge
  have hlin : 245 * n + 700 ≤ ((402 / 100 : ℝ) ^ 8) * (y / (1408 / 1000 : ℝ)) := by
    have h402 : (68000 : ℝ) ≤ (402 / 100 : ℝ) ^ 8 := by norm_num
    have hyn : y / (1408 / 1000 : ℝ) = n / 256 := by dsimp only [y]; ring
    rw [hyn]
    have : 68000 * (n / 256) ≤ (402 / 100 : ℝ) ^ 8 * (n / 256) :=
      mul_le_mul_of_nonneg_right h402 (by positivity)
    linarith
  have hge1 : (y / (1408 / 1000 : ℝ)) ≤ (y / (1408 / 1000 : ℝ)) ^ 8 := by
    calc (y / (1408 / 1000 : ℝ)) = (y / (1408 / 1000 : ℝ)) ^ 1 := (pow_one _).symm
      _ ≤ (y / (1408 / 1000 : ℝ)) ^ 8 := pow_le_pow_right₀ hratio_ge (by decide)
  have hmul : ((402 / 100 : ℝ) ^ 8) * (y / (1408 / 1000 : ℝ)) ≤
      ((402 / 100 : ℝ) * (y / (1408 / 1000 : ℝ))) ^ 8 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hge1 (by positivity)
  linarith

private lemma count_le_1024_256 {Ω : Type} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
    {a q : ℕ} [NeZero q] (ha : 8 ≤ a) (hq : Nat.Prime q) (h13 : 13 * 2 ^ a ≤ q) (hlog : q.log2 ≤ 2 ^ a)
    {A : Ω → Matrix (Fin 4) (Fin 4) (NegacyclicMod (2 ^ a) q)}
    {s e : Ω → Fin 4 → Negacyclic ℤ (2 ^ a)}
    (draws : KEM.Draws (unif Ω) (KEM.binomial 2) (KEM.binomial 2) A s e)
    (hs_le : ∀ ω, KEM.CoefLe 2 (KEM.rows (s ω))) (he_le : ∀ ω, KEM.CoefLe 2 (KEM.rows (e ω)))
    {good : Ω → Prop} [DecidablePred good]
    (hgood : ∀ ω,
      (listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 (105 / 100) (11 / 40)).Sure filtAns
        (Contains (105 / 100 : ℚ) (s ω, e ω)) →
      UniqueAt 2 2 (A ω) (s ω) (e ω) → good ω) :
    2 ^ (2 ^ a) * Nat.card {ω // ¬good ω} ^ 64 ≤ Nat.card Ω ^ 64 := by
  have mem := KEM.member_kemKey 4 2 (by omega) hq h13
  obtain ⟨-, independent, bounded⟩ := KEM.keyNumbers1024.meets.rounded mem draws
  have hω : KEM.errKey768.ω = 1 := by simp [KEM.errKey768, KEM.errOf, MLWE.ErrParams.ω]
  have num' : MLWE.Numbers 4 4 q KEM.errKey768.ω 1 (105 / 100) (11 / 40) := by
    rw [hω]; simpa using numbers_1024_256 hq.two_le
  have hlarge : MLWE.LargeModulus (2 ^ a) q 4 4 KEM.errKey768.ω (tHermite (2 ^ a)) := by
    rw [hω]; exact largeModulus_hermite_1024 ha hq h13
  have bound := prob_listDecode (isT0_hermite ha hq.ne_zero) num' draws.uniform independent hlarge
    (by simpa using smallRate_1024_256 h13)
  have hbounded : pZero (unif Ω) KEM.errKey768 s e = 0 := bounded
  rw [hbounded, add_zero] at bound
  have huniq := prob_not_uniqueAt_1024 ha h13 draws hs_le he_le
  have hsub : {ω : Ω | ¬good ω} ⊆
      {ω | ¬(listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 (105 / 100) (11 / 40)).Sure filtAns
        (Contains (105 / 100 : ℚ) (s ω, e ω))} ∪
      {ω | ¬UniqueAt 2 2 (A ω) (s ω) (e ω)} := by
    intro ω hng; by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
    exact hng (hgood ω hmem.1 hmem.2)
  refine MLWE.count_le_of_prob (by norm_num : 1 ≤ 64) ?_
  have hunion : (unif Ω).real {ω | ¬good ω} ≤
      (unif Ω).real
        {ω | ¬(listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 (105 / 100) (11 / 40)).Sure filtAns
          (Contains (105 / 100 : ℚ) (s ω, e ω))} +
      (unif Ω).real {ω | ¬UniqueAt 2 2 (A ω) (s ω) (e ω)} :=
    (MeasureTheory.measureReal_mono hsub (measure_ne_top _ _)).trans (MeasureTheory.measureReal_union_le _ _)
  set n : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hn256 : (2 ^ 8 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast Nat.pow_le_pow_right two_pos ha
  have hn_nn : 0 ≤ n := by positivity
  have hlog_le : Real.log (2 * (q : ℝ)) ≤ (7 / 10 : ℝ) * n + 2 := log_two_mul_le_tight hq.two_le hlog
  have hT1 : 12 * (3 / 2 : ℝ) ^ (4 + 4) * Real.log (2 * (q : ℝ)) * Real.exp (-(((11 / 40 : ℚ) : ℝ) / 5) * n) ≤
      (9 / 10 : ℝ) * Real.exp (-((7 / 10 : ℝ) / (64 : ℕ)) * n) := by
    refine mul_exp_le_frac (δ := 44 / 1000) hn_nn (by norm_num) (by push_cast; norm_num) ?_
    have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
      linarith)
    have h1 : (12 * (3 / 2 : ℝ) ^ (4 + 4) * Real.log (2 * (q : ℝ))) / (9 / 10 : ℝ) ≤ 245 * n + 700 := by
      have : (12 * (3 / 2 : ℝ) ^ (4 + 4)) / (9 / 10 : ℝ) ≤ 350 := by norm_num
      have hmul : (12 * (3 / 2 : ℝ) ^ (4 + 4)) / (9 / 10 : ℝ) * Real.log (2 * (q : ℝ)) ≤
          350 * ((7 / 10 : ℝ) * n + 2) :=
        mul_le_mul this hlog_le hlog_nn (by norm_num)
      linarith
    exact h1.trans (latExp_of_ge8_1024 hn256)
  have hT2 : Real.exp (-(((11 / 40 : ℚ) : ℝ) ^ 2) * (((4 + 4 : ℕ) : ℝ) * n) / KEM.errKey768.B₀ ^ 4) ≤
      (1 / 20 : ℝ) * Real.exp (-((7 / 10 : ℝ) / (64 : ℕ)) * n) := by
    have hB : KEM.errKey768.B₀ = 2 := by simp [KEM.errKey768, KEM.errOf]
    rw [hB]
    have hrewrite : -(((11 / 40 : ℚ) : ℝ) ^ 2) * (((4 + 4 : ℕ) : ℝ) * n) / (2 : ℝ) ^ 4 =
        -(121 / 3200 : ℝ) * n := by push_cast; ring
    rw [hrewrite]
    have h1 : (1 : ℝ) * Real.exp (-(121 / 3200 : ℝ) * n) ≤
        (1 / 20 : ℝ) * Real.exp (-((7 / 10 : ℝ) / (64 : ℕ)) * n) := by
      refine mul_exp_le_frac (δ := 26 / 1000) hn_nn (by norm_num) (by norm_num) ?_
      have h2 := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ (26 / 1000 : ℝ) * n) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_ofNat] at h2
      nlinarith
    linarith
  have hT3 : (1 / 2 : ℝ) ^ (2 ^ a) ≤ (1 / 20 : ℝ) * Real.exp (-((7 / 10 : ℝ) / (64 : ℕ)) * n) := by
    have hhalf : (1 / 2 : ℝ) ^ (2 ^ a) = Real.exp (-Real.log 2 * n) := by
      rw [neg_mul, Real.exp_neg, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast, inv_eq_one_div,
        one_div_pow]
    rw [hhalf]
    have h1 := mul_exp_le_frac (C := 1) (α := 1 / 20) (c := (7 / 10 : ℝ) / (64 : ℕ)) (r := Real.log 2) (δ := 1 / 4)
      hn_nn (by norm_num) (by linarith [Real.log_two_gt_d9]) (by
        have : (1 : ℝ) / (1 / 20 : ℝ) = 20 := by norm_num
        rw [this]
        linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * n)])
    simpa using h1
  have hcomb : (unif Ω).real {ω | ¬good ω} ≤ Real.exp (-(7 / 10 : ℝ) / (64 : ℕ) * n) := by
    have hcast : ((4 : ℝ) + (4 : ℝ)) = ((4 + 4 : ℕ) : ℝ) := by norm_num
    have hbound' : (unif Ω).real
        {ω | ¬(listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 (105 / 100) (11 / 40)).Sure filtAns
          (Contains (105 / 100 : ℚ) (s ω, e ω))} ≤
        12 * (3 / 2 : ℝ) ^ (4 + 4) * Real.log (2 * (q : ℝ)) * Real.exp (-(((11 / 40 : ℚ) : ℝ) / 5) * n) +
          Real.exp (-(((11 / 40 : ℚ) : ℝ) ^ 2) * (((4 + 4 : ℕ) : ℝ) * n) / KEM.errKey768.B₀ ^ 4) := by
      simpa [hcast, n] using bound
    have hexp_eq : -((7 / 10 : ℝ) / (64 : ℕ)) * n = -(7 / 10 : ℝ) / (64 : ℕ) * n := by ring
    linarith [hunion, hbound', huniq, hT1, hT2, hT3, hexp_eq]
  exact hcomb.trans (exp_neg_point_seven_le_two_rpow (by norm_num) hn_nn)

/-! ## `ML-KEM-512` (`rank = 2`, `η₁ = 3`) at Literal NIST `n ≥ 2 ^ 8 = 256` via `ℓ₂`-Ball Filtering -/

/-- Squared Euclidean norm of `(s, e)` in coefficient form for `ML-KEM-512` (`d = m = 2`). -/
@[expose] public noncomputable def ballSq512 {n : ℕ} [NeZero n] (p : MLWE.Sol n 2 2) : ℤ :=
  ∑ i : Fin 2, ∑ j : Fin n, (KEM.rows p.1 i j) ^ 2 +
  ∑ i : Fin 2, ∑ j : Fin n, (KEM.rows p.2 i j) ^ 2

/-- `ℓ₂`-ball + `ℓ_∞` filter for `ML-KEM-512`: `|s_ij|, |e_ij| ≤ 3` and `5 * ‖(s, e)‖² ≤ 9 * (4 * n)`. -/
@[expose] public def ballOk512 (n : ℕ) [NeZero n] (p : MLWE.Sol n 2 2) : Prop :=
  KEM.CoefLe 3 (KEM.rows p.1) ∧ KEM.CoefLe 3 (KEM.rows p.2) ∧ 5 * ballSq512 p ≤ 9 * (4 * (n : ℤ))

/-- Uniqueness of `(s₀, e₀)` among `ML-KEM-512` solutions passing `ballOk512`. -/
@[expose] public def UniqueAtBall512 {n q : ℕ} [NeZero n] (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod n q))
    (s₀ e₀ : Fin 2 → Negacyclic ℤ n) : Prop :=
  ∀ s' e', MLWE.IsSolution A (MLWE.sample A s₀ e₀) s' e' → ballOk512 n (s', e') → s' = s₀ ∧ e' = e₀

private noncomputable def keyText512Ball (a κ : ℕ) (x : List Bool) : Alg filtSig (List Bool) :=
  MLWE.onInstance a κ 2 2 (fun q A u =>
    KEM.listPick (2 ≤ q) A u 1 (105 / 100) (12 / 25) (ballOk512 (2 ^ a))
      (fun p => MLWE.keyBits κ (MLWE.rowsOf p))) x

private lemma numbers_512_256 {q : ℕ} (hq : 2 ≤ q) :
    MLWE.Numbers 2 2 q √(1 : ℚ) 1 (105 / 100) (12 / 25) :=
  ⟨by decide, by decide, hq, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem oracular_keyText512Ball {Q : ℕ} (hQ : 1 ≤ Q) :
    OracularTold Q (findK (2 + 2) (105 / 100)) keyText512Ball := by
  have hκ := toldCtx_κ hQ
  have hn := toldCtx_n hQ
  refine oracular_onInstance hn hκ (.const (UnaryNumber.mk 2)) (.const (UnaryNumber.mk 2)) told_bits fun _ hq hA hu =>
    KEM.oracular_listPick hn.weakenSub (by poly) (KEM.oracular_picking hn.weakenSub.weakenSub
      (numbers_512_256 le_rfl).one_lt (fun p => numbers_512_256 p.2)
      hq.weakenSub hA.weakenSub hu.weakenSub ?_ ?_)
  · poly [ballOk512, ballSq512, Poly.rowsOf]
  · poly [Poly.rowsOf]

public lemma largeModulus_hermite_512 {a q : ℕ} (ha : 8 ≤ a) (hq : Nat.Prime q) (h13 : 13 * 2 ^ a ≤ q) :
    MLWE.LargeModulus (2 ^ a) q 2 2 1 (tHermite (2 ^ a)) := by
  have hq_ge : (13 : ℝ) * (2 : ℝ) ^ a ≤ (q : ℝ) := by exact_mod_cast h13
  have hind : ∀ a' : ℕ, 10 ≤ a' →
      (6 : ℝ) * ((434 / 10 : ℝ) + 10 * ((a' - 8 : ℕ) : ℝ)) ^ 4 ≤ (13 * (2 : ℝ) ^ a') ^ 2 := by
    intro a' ha'
    induction a', ha' using Nat.le_induction with
    | base => norm_num
    | succ a ha ih =>
      have hsucc : ((a + 1 - 8 : ℕ) : ℝ) = ((a - 8 : ℕ) : ℝ) + 1 := by
        have : a + 1 - 8 = (a - 8) + 1 := by omega
        rw [this]; push_cast; ring
      have ha_nn : (0 : ℝ) ≤ ((a - 8 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hstep : ((434 / 10 : ℝ) + 10 * ((a + 1 - 8 : ℕ) : ℝ)) ^ 2 ≤
          2 * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 2 := by
        rw [hsucc]; nlinarith
      have hpow4 : ((434 / 10 : ℝ) + 10 * ((a + 1 - 8 : ℕ) : ℝ)) ^ 4 ≤
          4 * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 4 := by
        calc ((434 / 10 : ℝ) + 10 * ((a + 1 - 8 : ℕ) : ℝ)) ^ 4
            = (((434 / 10 : ℝ) + 10 * ((a + 1 - 8 : ℕ) : ℝ)) ^ 2) ^ 2 := by ring
          _ ≤ (2 * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hstep 2
          _ = 4 * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 4 := by ring
      calc (6 : ℝ) * ((434 / 10 : ℝ) + 10 * ((a + 1 - 8 : ℕ) : ℝ)) ^ 4
          ≤ 4 * ((6 : ℝ) * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 4) := by linarith
        _ ≤ 4 * (13 * (2 : ℝ) ^ a) ^ 2 := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (13 * (2 : ℝ) ^ (a + 1)) ^ 2 := by rw [pow_succ']; ring
  have hθ_sqrt2 : ∀ (k : ℕ), 1 ≤ k → q % (2 * 2 ^ k) ≠ 1 → thetaQ (2 ^ k) q ≤ √2 := by
    intro k hk hmod
    have hq2 : q ≠ 2 := by
      intro h2; subst h2; have : 2 ^ 8 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha; omega
    have hord : 2 ≤ orderOf (q : ZMod (2 * 2 ^ k)) := by
      have hne0 : orderOf (q : ZMod (2 * 2 ^ k)) ≠ 0 := by
        have hcop : Nat.Coprime q (2 * 2 ^ k) := by
          refine Nat.Coprime.mul_right (hq.coprime_iff_not_dvd.2 ?_) (Nat.Coprime.pow_right _ (hq.coprime_iff_not_dvd.2 ?_))
          · intro hdvd; exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hdvd)
          · intro hdvd; exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hdvd)
        haveI : NeZero (2 * 2 ^ k) := ⟨by positivity⟩
        exact (isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.totient (2 * 2 ^ k), Nat.totient_pos.2 (by positivity), by
          rw [← ZMod.coe_unitOfCoprime q hcop, ← Units.val_pow_eq_pow_val, ZMod.pow_totient]; rfl⟩).orderOf_pos.ne'
      have hne1 : orderOf (q : ZMod (2 * 2 ^ k)) ≠ 1 := by
        intro h1
        have hq1 : (q : ZMod (2 * 2 ^ k)) = 1 := orderOf_eq_one_iff.1 h1
        have hcast : ((q : ZMod (2 * 2 ^ k)).val) = (1 : ZMod (2 * 2 ^ k)).val := congrArg ZMod.val hq1
        have hgt1 : 1 < 2 * 2 ^ k := by have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2; omega
        haveI : NeZero (2 * 2 ^ k) := ⟨by omega⟩
        haveI : Fact (1 < 2 * 2 ^ k) := ⟨hgt1⟩
        rw [ZMod.val_natCast, ZMod.val_one] at hcast
        exact hmod hcast
      omega
    have hcard : (idealDivisors (2 ^ k) q).card ≤ 2 ^ (2 ^ k / 2) := by
      have hc := card_idealDivisors_odd_pow k 1 hq hq2
      rw [pow_one] at hc
      exact hc.trans_le (Nat.pow_le_pow_right two_pos (Nat.div_le_div_left hord two_pos))
    have hcardR : ((idealDivisors (2 ^ k) q).card : ℝ) ≤ (√2) ^ (2 ^ k) := by
      have heven : 2 * (2 ^ k / 2) = 2 ^ k := by
        have : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        exact Nat.mul_div_cancel' this
      calc ((idealDivisors (2 ^ k) q).card : ℝ)
          ≤ (2 : ℝ) ^ (2 ^ k / 2) := by exact_mod_cast hcard
        _ = ((√2) ^ 2) ^ (2 ^ k / 2) := by rw [Real.sq_sqrt two_pos.le]
        _ = (√2) ^ (2 * (2 ^ k / 2)) := by rw [← pow_mul]
        _ = (√2) ^ (2 ^ k) := by rw [heven]
    rw [thetaQ]
    calc ((idealDivisors (2 ^ k) q).card : ℝ) ^ (((2 ^ k : ℕ) : ℝ)⁻¹)
        ≤ ((√2) ^ (2 ^ k)) ^ (((2 ^ k : ℕ) : ℝ)⁻¹) := by gcongr
      _ = √2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _),
            mul_inv_cancel₀ (by positivity), Real.rpow_one]
  rw [MLWE.LargeModulus, div_one]
  have hexp : ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) = ((1 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast, pow_one]
  have hsq : (thetaQ (2 ^ a) q * tHermite (2 ^ a) ^ (2 + 2)) ^ 2 ≤ (q : ℝ) ^ 2 := by
    rw [mul_pow]
    have hpow8 : (tHermite (2 ^ a) ^ (2 + 2)) ^ 2 = (tHermite (2 ^ a) ^ 2) ^ 4 := by ring
    rw [hpow8]
    have hθ_nn : 0 ≤ thetaQ (2 ^ a) q := rpow_nonneg (by positivity) _
    by_cases ha10 : 10 ≤ a
    · calc thetaQ (2 ^ a) q ^ 2 * (tHermite (2 ^ a) ^ 2) ^ 4
          ≤ 2 ^ 2 * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 4 := by
              gcongr
              · exact thetaQ_le_two hq
              · exact tHermite_sq_le ha
        _ ≤ (6 : ℝ) * ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 4 := by
              have : (0 : ℝ) ≤ ((434 / 10 : ℝ) + 10 * ((a - 8 : ℕ) : ℝ)) ^ 4 := by positivity
              nlinarith
        _ ≤ (13 * (2 : ℝ) ^ a) ^ 2 := hind a ha10
        _ ≤ (q : ℝ) ^ 2 := by gcongr
    · have ha89 : a = 8 ∨ a = 9 := by omega
      rcases ha89 with rfl | rfl
      · by_cases hq_big : 4614 ≤ q
        · have hqR : (4614 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_big
          have ht8 : tHermite (2 ^ 8) ^ 2 ≤ 434 / 10 := by simpa using tHermite_sq_le (a := 8) le_rfl
          calc thetaQ (2 ^ 8) q ^ 2 * (tHermite (2 ^ 8) ^ 2) ^ 4
              ≤ 2 ^ 2 * (434 / 10 : ℝ) ^ 4 := by gcongr; exact thetaQ_le_two hq
            _ ≤ (4614 : ℝ) ^ 2 := by norm_num
            _ ≤ (q : ℝ) ^ 2 := by gcongr
        · have hmod : q % (2 * 2 ^ 8) ≠ 1 := by
            intro hm
            have hcases : q = 3585 ∨ q = 4097 ∨ q = 4609 := by omega
            rcases hcases with rfl | rfl | rfl
            · exact absurd hq (show ¬Nat.Prime (5 * 717) from Nat.not_prime_mul (by decide) (by decide))
            · exact absurd hq (show ¬Nat.Prime (17 * 241) from Nat.not_prime_mul (by decide) (by decide))
            · exact absurd hq (show ¬Nat.Prime (11 * 419) from Nat.not_prime_mul (by decide) (by decide))
          have hθ := hθ_sqrt2 8 (by decide) hmod
          have ht8 : tHermite (2 ^ 8) ^ 2 ≤ 434 / 10 := by simpa using tHermite_sq_le (a := 8) le_rfl
          have hqR : (3328 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3328 ≤ q by omega)
          calc thetaQ (2 ^ 8) q ^ 2 * (tHermite (2 ^ 8) ^ 2) ^ 4
              ≤ (√2) ^ 2 * (434 / 10 : ℝ) ^ 4 := by gcongr
            _ = 2 * (434 / 10 : ℝ) ^ 4 := by rw [Real.sq_sqrt two_pos.le]
            _ ≤ (3328 : ℝ) ^ 2 := by norm_num
            _ ≤ (q : ℝ) ^ 2 := by gcongr
      · by_cases hq_big : 7000 ≤ q
        · have hqR : (7000 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_big
          have ht9 : tHermite (2 ^ 9) ^ 2 ≤ 534 / 10 := by
            have := tHermite_sq_le (a := 9) (by decide)
            norm_num at this ⊢; exact this
          calc thetaQ (2 ^ 9) q ^ 2 * (tHermite (2 ^ 9) ^ 2) ^ 4
              ≤ 2 ^ 2 * (534 / 10 : ℝ) ^ 4 := by gcongr; exact thetaQ_le_two hq
            _ ≤ (7000 : ℝ) ^ 2 := by norm_num
            _ ≤ (q : ℝ) ^ 2 := by gcongr
        · have hmod : q % (2 * 2 ^ 9) ≠ 1 := by omega
          have hθ := hθ_sqrt2 9 (by decide) hmod
          have ht9 : tHermite (2 ^ 9) ^ 2 ≤ 534 / 10 := by
            have := tHermite_sq_le (a := 9) (by decide)
            norm_num at this ⊢; exact this
          have hqR : (6656 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 6656 ≤ q by omega)
          calc thetaQ (2 ^ 9) q ^ 2 * (tHermite (2 ^ 9) ^ 2) ^ 4
              ≤ (√2) ^ 2 * (534 / 10 : ℝ) ^ 4 := by gcongr
            _ = 2 * (534 / 10 : ℝ) ^ 4 := by rw [Real.sq_sqrt two_pos.le]
            _ ≤ (6656 : ℝ) ^ 2 := by norm_num
            _ ≤ (q : ℝ) ^ 2 := by gcongr
  exact le_of_sq_le_sq hsq (by positivity)

private lemma smallRate_512_256 {a q : ℕ} (h13 : 13 * 2 ^ a ≤ q) :
    MLWE.SmallRate (2 ^ a) q 2 2 KEM.errKey512 (105 / 100) (12 / 25) := by
  have hq_pos : 0 < q := by
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow; omega
  rw [MLWE.smallRate_iff_mul_le (by decide) (by positivity) hq_pos.ne' (by norm_num)]
  have hσ : KEM.errKey512.σ 2 2 = √(3 / 2 : ℝ) := by
    simp only [KEM.errKey512, KEM.errOf, MLWE.ErrParams.σ]
    have hsq : (√(3 / 2 : ℝ) ^ ((2 : ℝ) / ((2 : ℝ) + (2 : ℝ))) *
        √(3 / 2 : ℝ) ^ ((2 : ℝ) / ((2 : ℝ) + (2 : ℝ)))) = √(3 / 2 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    simpa using hsq
  rw [hσ]
  have hpow2 : ((2 : ℝ) ^ (12 / 25 : ℝ)) ^ 2 ≤ 195 / 100 := by
    have h2 : ((2 : ℝ) ^ (12 / 25 : ℝ)) ^ 2 = (2 : ℝ) ^ (24 / 25 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h2]
    have h25 : ((2 : ℝ) ^ (24 / 25 : ℝ)) ^ (25 : ℕ) ≤ (195 / 100 : ℝ) ^ (25 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have h24 : (24 / 25 : ℝ) * ((25 : ℕ) : ℝ) = ((24 : ℕ) : ℝ) := by norm_num
      rw [h24, Real.rpow_natCast]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 25 ≠ 0) (by positivity) h25
  have hsq : (√(3 / 2 : ℝ) * ((2 : ℝ) ^ (12 / 25 : ℝ) * (105 / 100 : ℝ) *
      √(((2 : ℝ) + (2 : ℝ)) * (2 ^ a : ℕ)))) ^ 2 ≤
      ((q : ℝ) ^ ((2 : ℝ) / ((2 : ℝ) + (2 : ℝ)))) ^ 2 := by
    have hrhs : ((q : ℝ) ^ ((2 : ℝ) / ((2 : ℝ) + (2 : ℝ)))) ^ 2 = (q : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hrhs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    have hq13 : (13 : ℝ) * ((2 ^ a : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h13
    have hn_nn : (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by positivity
    have hprod : (3 / 2 : ℝ) * (((2 : ℝ) ^ (12 / 25 : ℝ)) ^ 2 * (105 / 100 : ℝ) ^ 2 * ((2 : ℝ) + (2 : ℝ))) ≤ 13 := by
      nlinarith
    calc (3 / 2 : ℝ) * (((2 : ℝ) ^ (12 / 25 : ℝ)) ^ 2 * (105 / 100 : ℝ) ^ 2 * (((2 : ℝ) + (2 : ℝ)) * ((2 ^ a : ℕ) : ℝ)))
        = ((3 / 2 : ℝ) * (((2 : ℝ) ^ (12 / 25 : ℝ)) ^ 2 * (105 / 100 : ℝ) ^ 2 * ((2 : ℝ) + (2 : ℝ)))) * ((2 ^ a : ℕ) : ℝ) := by ring
      _ ≤ 13 * ((2 ^ a : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hprod hn_nn
      _ ≤ (q : ℝ) := hq13
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hre : √(3 / 2 : ℝ) * ((2 : ℝ) ^ (12 / 25 : ℝ) * (105 / 100 : ℝ) * √(((2 : ℝ) + (2 : ℝ)) * (2 ^ a : ℕ))) =
      (2 : ℝ) ^ (12 / 25 : ℝ) * (105 / 100 : ℝ) * (√(3 / 2 : ℝ) * √((((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * (2 ^ a : ℕ))) := by
    rw [h2]; ring
  rw [← hre]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Chernoff cardinality bound on the `ML-KEM-512` `ℓ₂`-ball `{v ∈ [-3, 3]^{4n} | 5 ‖v‖² ≤ 9 · 4n}`:
`card ≤ (55 / 10) ^ (4 * 2^a)`. -/
private lemma card_ball3_le (a : ℕ) :
    ((Fintype.piFinset (fun _ : Fin 2 ⊕ Fin 2 => Fintype.piFinset (fun _ : Fin (2 ^ a) => Finset.Icc (-3 : ℤ) 3))).filter
      (fun v => 5 * ∑ i : Fin 2 ⊕ Fin 2, ∑ j : Fin (2 ^ a), (v i j) ^ 2 ≤ 9 * (4 * (2 ^ a : ℤ)))).card ≤
      (56 / 10 : ℝ) ^ (4 * 2 ^ a) := by
  set box7 : Finset (Fin 2 ⊕ Fin 2 → Fin (2 ^ a) → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-3 : ℤ) 3
  set ball3 := box7.filter (fun v => 5 * ∑ i, ∑ j, (v i j) ^ 2 ≤ 9 * (4 * (2 ^ a : ℤ)))
  have hexp_ge : ∀ v ∈ ball3, (1 : ℝ) ≤
      Real.exp ((9 / 20 : ℝ) * ((4 * 2 ^ a : ℕ) : ℝ) -
        (1 / 4 : ℝ) * ∑ i : Fin 2 ⊕ Fin 2, ∑ j : Fin (2 ^ a), ((v i j : ℝ) ^ 2)) := by
    intro v hv
    have hle := (Finset.mem_filter.1 hv).2
    have hleR : (5 : ℝ) * ∑ i : Fin 2 ⊕ Fin 2, ∑ j : Fin (2 ^ a), ((v i j : ℝ) ^ 2) ≤
        (9 : ℝ) * ((4 * 2 ^ a : ℕ) : ℝ) := by
      have hcast : ((5 * ∑ i : Fin 2 ⊕ Fin 2, ∑ j : Fin (2 ^ a), (v i j) ^ 2 : ℤ) : ℝ) ≤
          ((9 * (4 * (2 ^ a : ℤ)) : ℤ) : ℝ) := by exact_mod_cast hle
      simpa [Nat.cast_mul, Nat.cast_pow] using hcast
    exact Real.one_le_exp (by linarith)
  have hsum_card : (ball3.card : ℝ) ≤
      Real.exp ((9 / 20 : ℝ) * ((4 * 2 ^ a : ℕ) : ℝ)) *
      ∑ v ∈ box7, ∏ i : Fin 2 ⊕ Fin 2, ∏ j : Fin (2 ^ a), Real.exp (-(1 / 4 : ℝ) * (v i j : ℝ) ^ 2) := by
    calc (ball3.card : ℝ) = ∑ _v ∈ ball3, (1 : ℝ) := by simp
      _ ≤ ∑ v ∈ ball3, Real.exp ((9 / 20 : ℝ) * ((4 * 2 ^ a : ℕ) : ℝ) -
            (1 / 4 : ℝ) * ∑ i : Fin 2 ⊕ Fin 2, ∑ j : Fin (2 ^ a), ((v i j : ℝ) ^ 2)) :=
          Finset.sum_le_sum hexp_ge
      _ ≤ ∑ v ∈ box7, Real.exp ((9 / 20 : ℝ) * ((4 * 2 ^ a : ℕ) : ℝ) -
            (1 / 4 : ℝ) * ∑ i : Fin 2 ⊕ Fin 2, ∑ j : Fin (2 ^ a), ((v i j : ℝ) ^ 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => (Real.exp_pos _).le)
      _ = Real.exp ((9 / 20 : ℝ) * ((4 * 2 ^ a : ℕ) : ℝ)) *
            ∑ v ∈ box7, ∏ i : Fin 2 ⊕ Fin 2, ∏ j : Fin (2 ^ a), Real.exp (-(1 / 4 : ℝ) * (v i j : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [sub_eq_add_neg, Real.exp_add, ← neg_mul, Finset.mul_sum, Real.exp_sum]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Real.exp_sum]
  have hfactor : ∑ v ∈ box7, ∏ i : Fin 2 ⊕ Fin 2, ∏ j : Fin (2 ^ a), Real.exp (-(1 / 4 : ℝ) * (v i j : ℝ) ^ 2) =
      (∑ k ∈ Finset.Icc (-3 : ℤ) 3, Real.exp (-(1 / 4 : ℝ) * (k : ℝ) ^ 2)) ^ (4 * 2 ^ a) := by
    have houter :
        ∑ v ∈ box7, ∏ i : Fin 2 ⊕ Fin 2, ∏ j : Fin (2 ^ a), Real.exp (-(1 / 4 : ℝ) * (v i j : ℝ) ^ 2) =
        ∏ i : Fin 2 ⊕ Fin 2, ∑ w ∈ Fintype.piFinset (fun _ : Fin (2 ^ a) => Finset.Icc (-3 : ℤ) 3),
          ∏ j : Fin (2 ^ a), Real.exp (-(1 / 4 : ℝ) * (w j : ℝ) ^ 2) :=
      (Finset.prod_univ_sum (t := fun _ : Fin 2 ⊕ Fin 2 =>
          Fintype.piFinset (fun _ : Fin (2 ^ a) => Finset.Icc (-3 : ℤ) 3))
        (f := fun _ w => ∏ j : Fin (2 ^ a), Real.exp (-(1 / 4 : ℝ) * (w j : ℝ) ^ 2))).symm
    have hinner :
        ∑ w ∈ Fintype.piFinset (fun _ : Fin (2 ^ a) => Finset.Icc (-3 : ℤ) 3),
          ∏ j : Fin (2 ^ a), Real.exp (-(1 / 4 : ℝ) * (w j : ℝ) ^ 2) =
        ∏ _j : Fin (2 ^ a), ∑ k ∈ Finset.Icc (-3 : ℤ) 3, Real.exp (-(1 / 4 : ℝ) * (k : ℝ) ^ 2) :=
      (Finset.prod_univ_sum (t := fun _ : Fin (2 ^ a) => Finset.Icc (-3 : ℤ) 3)
        (f := fun _ k => Real.exp (-(1 / 4 : ℝ) * (k : ℝ) ^ 2))).symm
    rw [houter]
    simp_rw [hinner]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_sum]
    rw [← pow_mul]; congr 1; ring
  have hper : Real.exp (9 / 20 : ℝ) * ∑ k ∈ Finset.Icc (-3 : ℤ) 3, Real.exp (-(1 / 4 : ℝ) * (k : ℝ) ^ 2) ≤ 56 / 10 := by
    have hIcc : Finset.Icc (-3 : ℤ) 3 = {-3, -2, -1, 0, 1, 2, 3} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Int.reduceNeg, OfNat.ofNat_ne_zero, Int.reduceEq, or_self, not_false_eq_true]
    have he1 : Real.exp (9 / 20 : ℝ) ≤ 157 / 100 := by
      have h := Real.exp_bound (x := 9 / 20) (n := 5) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_ofNat] at h
      rw [abs_le] at h; linarith
    have hem14 : Real.exp (-(1 / 4 : ℝ)) ≤ 78 / 100 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_ofNat] at h
      rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hem1 : Real.exp (-1 : ℝ) ≤ 37 / 100 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_ofNat] at h
      rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hem94 : Real.exp (-(9 / 4 : ℝ)) ≤ 11 / 100 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) 6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_ofNat] at h
      rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hsum_le : Real.exp (-(1 / 4 : ℝ) * ((-3 : ℤ) : ℝ) ^ 2) +
        (Real.exp (-(1 / 4 : ℝ) * ((-2 : ℤ) : ℝ) ^ 2) +
        (Real.exp (-(1 / 4 : ℝ) * ((-1 : ℤ) : ℝ) ^ 2) +
        (Real.exp (-(1 / 4 : ℝ) * ((0 : ℤ) : ℝ) ^ 2) +
        (Real.exp (-(1 / 4 : ℝ) * ((1 : ℤ) : ℝ) ^ 2) +
        (Real.exp (-(1 / 4 : ℝ) * ((2 : ℤ) : ℝ) ^ 2) +
        Real.exp (-(1 / 4 : ℝ) * ((3 : ℤ) : ℝ) ^ 2)))))) ≤ 352 / 100 := by
      have h0 : Real.exp (-(1 / 4 : ℝ) * ((0 : ℤ) : ℝ) ^ 2) = 1 := by norm_num
      have h1 : Real.exp (-(1 / 4 : ℝ) * ((1 : ℤ) : ℝ) ^ 2) = Real.exp (-(1 / 4 : ℝ)) := by norm_num
      have hm1 : Real.exp (-(1 / 4 : ℝ) * ((-1 : ℤ) : ℝ) ^ 2) = Real.exp (-(1 / 4 : ℝ)) := by norm_num
      have h2 : Real.exp (-(1 / 4 : ℝ) * ((2 : ℤ) : ℝ) ^ 2) = Real.exp (-1 : ℝ) := by norm_num
      have hm2 : Real.exp (-(1 / 4 : ℝ) * ((-2 : ℤ) : ℝ) ^ 2) = Real.exp (-1 : ℝ) := by norm_num
      have h3 : Real.exp (-(1 / 4 : ℝ) * ((3 : ℤ) : ℝ) ^ 2) = Real.exp (-(9 / 4 : ℝ)) := by norm_num
      have hm3 : Real.exp (-(1 / 4 : ℝ) * ((-3 : ℤ) : ℝ) ^ 2) = Real.exp (-(9 / 4 : ℝ)) := by norm_num
      rw [h0, h1, hm1, h2, hm2, h3, hm3]; linarith
    have hsum_nn : 0 ≤ Real.exp (-(1 / 4 : ℝ) * ((-3 : ℤ) : ℝ) ^ 2) +
        (Real.exp (-(1 / 4 : ℝ) * ((-2 : ℤ) : ℝ) ^ 2) +
        (Real.exp (-(1 / 4 : ℝ) * ((-1 : ℤ) : ℝ) ^ 2) +
        (Real.exp (-(1 / 4 : ℝ) * ((0 : ℤ) : ℝ) ^ 2) +
        (Real.exp (-(1 / 4 : ℝ) * ((1 : ℤ) : ℝ) ^ 2) +
        (Real.exp (-(1 / 4 : ℝ) * ((2 : ℤ) : ℝ) ^ 2) +
        Real.exp (-(1 / 4 : ℝ) * ((3 : ℤ) : ℝ) ^ 2)))))) := by positivity
    nlinarith [Real.exp_pos (9 / 20 : ℝ)]
  calc (ball3.card : ℝ)
      ≤ Real.exp ((9 / 20 : ℝ) * ((4 * 2 ^ a : ℕ) : ℝ)) *
          (∑ k ∈ Finset.Icc (-3 : ℤ) 3, Real.exp (-(1 / 4 : ℝ) * (k : ℝ) ^ 2)) ^ (4 * 2 ^ a) := by
        rw [← hfactor]; exact hsum_card
    _ = (Real.exp (9 / 20 : ℝ) * ∑ k ∈ Finset.Icc (-3 : ℤ) 3, Real.exp (-(1 / 4 : ℝ) * (k : ℝ) ^ 2)) ^ (4 * 2 ^ a) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 1; congr 1; ring
    _ ≤ (56 / 10 : ℝ) ^ (4 * 2 ^ a) := pow_le_pow_left₀ (by positivity) hper _

private lemma prob_not_uniqueAtBall_512_fixed {a q : ℕ} [NeZero q] (ha : 8 ≤ a) (h13 : 13 * 2 ^ a ≤ q)
    (s₀ e₀ : Fin 2 → Negacyclic ℤ (2 ^ a))
    (hs₀ : KEM.CoefLe 3 (KEM.rows s₀)) (he₀ : KEM.CoefLe 3 (KEM.rows e₀)) :
    (unif (Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ a) q))).real
      {A | ¬UniqueAtBall512 A s₀ e₀} ≤ (83 / 100 : ℝ) ^ (2 ^ a) := by
  let box7 : Finset (Fin 2 ⊕ Fin 2 → Fin (2 ^ a) → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-3 : ℤ) 3
  let ball3 : Finset (Fin 2 ⊕ Fin 2 → Fin (2 ^ a) → ℤ) :=
    box7.filter (fun v => 5 * ∑ i, ∑ j, (v i j) ^ 2 ≤ 9 * (4 * (2 ^ a : ℤ)))
  have mem_box7 {v} : v ∈ box7 ↔ ∀ i j, |v i j| ≤ 3 := by simp [box7, abs_le]
  let z (v : Fin 2 ⊕ Fin 2 → Fin (2 ^ a) → ℤ) (i : Fin 2 ⊕ Fin 2) : Negacyclic ℤ (2 ^ a) :=
    Negacyclic.ofCoefficients (v i)
  let diff (v : Fin 2 ⊕ Fin 2 → Fin (2 ^ a) → ℤ) : Fin 2 ⊕ Fin 2 → Negacyclic ℤ (2 ^ a) :=
    Sum.elim (fun i => s₀ i - z v (.inl i)) (fun i => z v (.inr i) - e₀ i)
  have hsub : {A : Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ a) q) | ¬UniqueAtBall512 A s₀ e₀} ⊆
      ⋃ v ∈ ball3.filter (fun v => diff v ∘ Sum.inl ≠ 0), {A | diff v ∈ MLWE.qary A} := by
    intro A hA
    simp only [Set.mem_ofPred_eq, UniqueAtBall512] at hA
    push Not at hA
    obtain ⟨s', e', hsol, hok, hne⟩ := hA
    obtain ⟨hs', he', hball'⟩ := hok
    let v : Fin 2 ⊕ Fin 2 → Fin (2 ^ a) → ℤ :=
      Sum.elim (fun i => (s' i).coefficients) (fun i => (e' i).coefficients)
    have hv_box : v ∈ box7 := mem_box7.2 fun i j => by
      cases i with
      | inl i => simpa [v, KEM.rows] using hs' i j
      | inr i => simpa [v, KEM.rows] using he' i j
    have hv_ball : v ∈ ball3 := Finset.mem_filter.2 ⟨hv_box, by
      simpa [v, ballSq512, KEM.rows, Fintype.sum_sum_type] using hball'⟩
    have hdiff_inl : diff v ∘ Sum.inl = fun i => s₀ i - s' i := by
      ext i; simp [diff, z, v, Negacyclic.ofCoefficients_coefficients]
    have hdiff_inr : diff v ∘ Sum.inr = fun i => e' i - e₀ i := by
      ext i; simp [diff, z, v, Negacyclic.ofCoefficients_coefficients]
    have hmem_qary : diff v ∈ MLWE.qary (q := q) A := by
      simp only [MLWE.IsSolution, MLWE.sample] at hsol
      rw [MLWE.mem_qary]
      have h1 : reduceVector q (diff v ∘ Sum.inl) = reduceVector q s₀ - reduceVector q s' := by
        rw [hdiff_inl]; ext i; simp [reduceVector]
      have h2 : reduceVector q (diff v ∘ Sum.inr) = reduceVector q e' - reduceVector q e₀ := by
        rw [hdiff_inr]; ext i; simp [reduceVector]
      rw [h1, h2, Matrix.mulVec_sub]
      rw [sub_eq_sub_iff_add_eq_add, add_comm (reduceVector q e'), add_comm (A.mulVec (reduceVector q s₀))]
      rw [add_comm (reduceVector q e₀)]
      exact hsol.symm
    have hne_s : diff v ∘ Sum.inl ≠ 0 := by
      intro hzero
      have hs_eq : s' = s₀ := by
        funext i
        have hi : s₀ i - s' i = 0 := by
          have := congrFun hzero i
          simpa [diff, z, v, Negacyclic.ofCoefficients_coefficients] using this
        exact (sub_eq_zero.1 hi).symm
      apply hne hs_eq
      subst hs_eq
      simp only [MLWE.IsSolution, MLWE.sample, add_right_inj] at hsol
      have hq_gt6 : (6 : ℤ) < q := by
        have : 256 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha
        omega
      ext i j
      have heq_mod : ((e' i).coefficients j : ZMod q) = ((e₀ i).coefficients j : ZMod q) := by
        have hi := congrFun hsol i
        have := congrArg (fun p => p.coefficients j) hi
        simpa [reduceVector] using this.symm
      have h1 := he' i j; have h2 := he₀ i j
      simp only [KEM.rows] at h1 h2
      have hdiff_small : |(e' i).coefficients j - (e₀ i).coefficients j| < q := by
        rw [abs_le] at h1 h2; rw [abs_lt]; omega
      have hdvd : (q : ℤ) ∣ (e' i).coefficients j - (e₀ i).coefficients j := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; exact heq_mod
      exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hdvd hdiff_small)
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hv_ball, hne_s⟩)) hmem_qary
  have hunion : (unif (Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ a) q))).real
      {A | ¬UniqueAtBall512 A s₀ e₀} ≤
      (ball3.card : ℝ) * (((6 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ)) ^ 2) ^ (2 ^ a) := by
    calc (unif _).real {A | ¬UniqueAtBall512 A s₀ e₀}
        ≤ (unif _).real (⋃ v ∈ ball3.filter (fun v => diff v ∘ Sum.inl ≠ 0), {A | diff v ∈ MLWE.qary A}) :=
          MeasureTheory.measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ v ∈ ball3.filter (fun v => diff v ∘ Sum.inl ≠ 0), (unif _).real {A | diff v ∈ MLWE.qary A} :=
          MeasureTheory.measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ ball3.filter (fun v => diff v ∘ Sum.inl ≠ 0),
            (((6 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ)) ^ 2) ^ (2 ^ a) := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hv_ball, hne_s⟩ := Finset.mem_filter.1 hv
          have hv_box := (Finset.mem_filter.1 hv_ball).1
          have hsmall : ∀ i j, |(diff v (.inl i)).coefficients j| ≤ (6 : ℤ) := by
            intro i j
            have h1 := mem_box7.1 hv_box (.inl i) j
            have h2 := hs₀ i j
            simp only [KEM.rows] at h2
            simp only [diff, Sum.elim_inl, z, map_sub, Pi.sub_apply, Negacyclic.coefficients_ofCoefficients]
            rw [abs_le] at h1 h2 ⊢; omega
          simpa using KEM.prob_mem_qary_le (b := 6) hne_s hsmall
      _ = ((ball3.filter (fun v => diff v ∘ Sum.inl ≠ 0)).card : ℝ) *
            (((6 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ)) ^ 2) ^ (2 ^ a) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ball3.card : ℝ) * (((6 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ)) ^ 2) ^ (2 ^ a) := by
          gcongr; exact Finset.filter_subset ..
  have hn256 : (256 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right two_pos ha
  have hq13 : (13 : ℝ) * ((2 ^ a : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h13
  have hratio : (56 / 10 : ℝ) ^ 2 * ((6 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ)) ≤ 91 / 100 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hq_pos]
    have hsq : √((2 ^ a : ℕ) : ℝ) ^ 2 = ((2 ^ a : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have h1 : (16 : ℝ) * √((2 ^ a : ℕ) : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by
      nlinarith [Real.sqrt_nonneg ((2 ^ a : ℕ) : ℝ)]
    have h6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
    rw [h6]; linarith
  have hcard := card_ball3_le a
  have hcard' : (ball3.card : ℝ) ≤ (((56 / 10 : ℝ) ^ 2) ^ 2) ^ (2 ^ a) := by
    refine hcard.trans_eq ?_
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  calc (unif _).real {A | ¬UniqueAtBall512 A s₀ e₀}
      ≤ (((56 / 10 : ℝ) ^ 2) ^ 2) ^ (2 ^ a) * (((6 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ)) ^ 2) ^ (2 ^ a) :=
        hunion.trans (mul_le_mul_of_nonneg_right hcard' (by positivity))
    _ = (((56 / 10 : ℝ) ^ 2 * ((6 : ℕ) * √((2 ^ a : ℕ) : ℝ) / (q : ℝ))) ^ 2) ^ (2 ^ a) := by
        rw [← mul_pow, ← mul_pow]
    _ ≤ ((91 / 100 : ℝ) ^ 2) ^ (2 ^ a) := by gcongr
    _ ≤ (83 / 100 : ℝ) ^ (2 ^ a) := by gcongr; norm_num

public lemma prob_not_uniqueAtBall_512 {Ω : Type} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
    {a q : ℕ} [NeZero q] (ha : 8 ≤ a) (h13 : 13 * 2 ^ a ≤ q)
    {A : Ω → Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ a) q)}
    {s e : Ω → Fin 2 → Negacyclic ℤ (2 ^ a)}
    (draws : KEM.Draws (unif Ω) (KEM.binomial 3) (KEM.binomial 3) A s e)
    (hs_le : ∀ ω, KEM.CoefLe 3 (KEM.rows (s ω))) (he_le : ∀ ω, KEM.CoefLe 3 (KEM.rows (e ω))) :
    (unif Ω).real {ω | ¬UniqueAtBall512 (A ω) (s ω) (e ω)} ≤ (83 / 100 : ℝ) ^ (2 ^ a) := by
  let box7 : Finset (Fin 2 ⊕ Fin 2 → Fin (2 ^ a) → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-3 : ℤ) 3
  let sOf (v : Fin 2 ⊕ Fin 2 → Fin (2 ^ a) → ℤ) : Fin 2 → Negacyclic ℤ (2 ^ a) :=
    fun i => Negacyclic.ofCoefficients (v (.inl i))
  let eOf (v : Fin 2 ⊕ Fin 2 → Fin (2 ^ a) → ℤ) : Fin 2 → Negacyclic ℤ (2 ^ a) :=
    fun i => Negacyclic.ofCoefficients (v (.inr i))
  let c (ω : Ω) : (Fin 2 ⊕ Fin 2) × Fin (2 ^ a) → ℤ := fun p => MLWE.coef (s ω) (e ω) p
  let toPair (v : Fin 2 ⊕ Fin 2 → Fin (2 ^ a) → ℤ) : (Fin 2 ⊕ Fin 2) × Fin (2 ^ a) → ℤ :=
    fun p => v p.1 p.2
  have hcover : {ω : Ω | ¬UniqueAtBall512 (A ω) (s ω) (e ω)} ⊆
      ⋃ v ∈ box7, ({ω : Ω | ¬UniqueAtBall512 (A ω) (sOf v) (eOf v)} ∩ {ω : Ω | c ω = toPair v}) := by
    intro ω hω
    let v : Fin 2 ⊕ Fin 2 → Fin (2 ^ a) → ℤ :=
      Sum.elim (fun i => (s ω i).coefficients) (fun i => (e ω i).coefficients)
    have hv : v ∈ box7 := by
      simp only [box7, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
      intro i j; cases i with
      | inl i => simpa [v, KEM.rows] using hs_le ω i j
      | inr i => simpa [v, KEM.rows] using he_le ω i j
    have hs_eq : sOf v = s ω := by ext i; simp [sOf, v, Negacyclic.ofCoefficients_coefficients]
    have he_eq : eOf v = e ω := by ext i; simp [eOf, v, Negacyclic.ofCoefficients_coefficients]
    have hc_eq : c ω = toPair v := by
      ext ⟨i, j⟩; cases i <;> simp [c, toPair, v, MLWE.coef]
    exact Set.mem_biUnion (Finset.mem_coe.2 hv) ⟨by rwa [hs_eq, he_eq], hc_eq⟩
  have hterm : ∀ v ∈ box7,
      (unif Ω).real ({ω : Ω | ¬UniqueAtBall512 (A ω) (sOf v) (eOf v)} ∩ {ω : Ω | c ω = toPair v}) ≤
      (83 / 100 : ℝ) ^ (2 ^ a) * (unif Ω).real {ω : Ω | c ω = toPair v} := by
    intro v hv
    have hs_v : KEM.CoefLe 3 (KEM.rows (sOf v)) := by
      intro i j
      simp only [KEM.rows, sOf, Negacyclic.coefficients_ofCoefficients]
      exact abs_le.2 (Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 ((Fintype.mem_piFinset.1 hv) (.inl i))) j))
    have he_v : KEM.CoefLe 3 (KEM.rows (eOf v)) := by
      intro i j
      simp only [KEM.rows, eOf, Negacyclic.coefficients_ofCoefficients]
      exact abs_le.2 (Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 ((Fintype.mem_piFinset.1 hv) (.inr i))) j))
    have hind_m := ProbabilityTheory.IndepFun.measure_inter_preimage_eq_mul draws.indepA
      {A | ¬UniqueAtBall512 A (sOf v) (eOf v)} {toPair v} .of_discrete .of_discrete
    have hind : (unif Ω).real (A ⁻¹' {A | ¬UniqueAtBall512 A (sOf v) (eOf v)} ∩
        (fun x p => MLWE.coef (s x) (e x) p) ⁻¹' {toPair v}) =
        (unif Ω).real (A ⁻¹' {A | ¬UniqueAtBall512 A (sOf v) (eOf v)}) *
        (unif Ω).real ((fun x p => MLWE.coef (s x) (e x) p) ⁻¹' {toPair v}) := by
      simp only [Measure.real, hind_m, ENNReal.toReal_mul]
    have hpre : A ⁻¹' {A | ¬UniqueAtBall512 A (sOf v) (eOf v)} ∩ (fun x p => MLWE.coef (s x) (e x) p) ⁻¹' {toPair v} =
        {ω : Ω | ¬UniqueAtBall512 (A ω) (sOf v) (eOf v)} ∩ {ω : Ω | c ω = toPair v} := rfl
    rw [hpre] at hind
    rw [hind]
    have hA_eq : (unif Ω).real (A ⁻¹' {A | ¬UniqueAtBall512 A (sOf v) (eOf v)}) =
        (unif _).real {A | ¬UniqueAtBall512 A (sOf v) (eOf v)} :=
      draws.uniform.measureReal_eq .of_discrete
    rw [hA_eq]
    exact mul_le_mul_of_nonneg_right (prob_not_uniqueAtBall_512_fixed ha h13 (sOf v) (eOf v) hs_v he_v)
      MeasureTheory.measureReal_nonneg
  have hdisj : Set.PairwiseDisjoint (box7 : Set _) (fun v => {ω : Ω | c ω = toPair v}) := by
    intro v₁ _ v₂ _ hne
    change Disjoint {ω : Ω | c ω = toPair v₁} {ω : Ω | c ω = toPair v₂}
    rw [Set.disjoint_left]
    intro ω h1 h2
    apply hne; ext i j
    have := congrFun (h1.symm.trans h2) (i, j)
    simpa [toPair] using this
  have hsum_le_one : ∑ v ∈ box7, (unif Ω).real {ω : Ω | c ω = toPair v} ≤ 1 := by
    rw [← MeasureTheory.measureReal_biUnion_finset hdisj (fun _ _ => .of_discrete)]
    calc (unif Ω).real (⋃ v ∈ box7, {ω : Ω | c ω = toPair v})
        ≤ (unif Ω).real Set.univ := MeasureTheory.measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
      _ = 1 := MeasureTheory.probReal_univ
  calc (unif Ω).real {ω : Ω | ¬UniqueAtBall512 (A ω) (s ω) (e ω)}
      ≤ (unif Ω).real (⋃ v ∈ box7, ({ω : Ω | ¬UniqueAtBall512 (A ω) (sOf v) (eOf v)} ∩ {ω : Ω | c ω = toPair v})) :=
        MeasureTheory.measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ∑ v ∈ box7, (unif Ω).real ({ω : Ω | ¬UniqueAtBall512 (A ω) (sOf v) (eOf v)} ∩ {ω : Ω | c ω = toPair v}) :=
        MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ v ∈ box7, (83 / 100 : ℝ) ^ (2 ^ a) * (unif Ω).real {ω : Ω | c ω = toPair v} :=
        Finset.sum_le_sum hterm
    _ = (83 / 100 : ℝ) ^ (2 ^ a) * ∑ v ∈ box7, (unif Ω).real {ω : Ω | c ω = toPair v} := by
        rw [Finset.mul_sum]
    _ ≤ (83 / 100 : ℝ) ^ (2 ^ a) * 1 := mul_le_mul_of_nonneg_left hsum_le_one (by positivity)
    _ = (83 / 100 : ℝ) ^ (2 ^ a) := mul_one _

/-- Exact `CBD(3)` Chernoff bound (`t = 1/20`) on `Pr[5 * ‖(s, e)‖² > 9 * 4n] ≤ (965 / 1000)^n`
for i.i.d. `binomial 3` coordinates via `draws.indep` (`iIndepFun`). -/
private lemma prob_not_in_ball_512 {Ω : Type} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
    {a q : ℕ} [NeZero q]
    {A : Ω → Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ a) q)}
    {s e : Ω → Fin 2 → Negacyclic ℤ (2 ^ a)}
    (draws : KEM.Draws (unif Ω) (KEM.binomial 3) (KEM.binomial 3) A s e) :
    (unif Ω).real {ω | ¬(5 * ballSq512 (s ω, e ω) ≤ 9 * (4 * ((2 ^ a : ℕ) : ℤ)))} ≤
      (965 / 1000 : ℝ) ^ (2 ^ a) := by
  let idx := (Fin 2 ⊕ Fin 2) × Fin (2 ^ a)
  let X (p : idx) (ω : Ω) : ℝ := Real.exp ((1 / 20 : ℝ) * (MLWE.coef (s ω) (e ω) p : ℝ) ^ 2)
  have hX_nn : ∀ p ω, 0 ≤ X p ω := fun _ _ => (Real.exp_pos _).le
  have hmarkov : (unif Ω).real {ω | ¬(5 * ballSq512 (s ω, e ω) ≤ 9 * (4 * ((2 ^ a : ℕ) : ℤ)))} ≤
      Real.exp (-(9 / 100 : ℝ) * ((4 * 2 ^ a : ℕ) : ℝ)) *
        ∫ ω, ∏ p : idx, X p ω ∂(unif Ω) := by
    have hmeas : ∀ ω ∈ {ω | ¬(5 * ballSq512 (s ω, e ω) ≤ 9 * (4 * ((2 ^ a : ℕ) : ℤ)))},
        (1 : ℝ) ≤ Real.exp (-(9 / 100 : ℝ) * ((4 * 2 ^ a : ℕ) : ℝ)) * ∏ p : idx, X p ω := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_le] at hω
      have hgt : (9 : ℝ) * ((4 * 2 ^ a : ℕ) : ℝ) < (5 : ℝ) * (ballSq512 (s ω, e ω) : ℝ) := by
        have hcast : ((9 * (4 * ((2 ^ a : ℕ) : ℤ)) : ℤ) : ℝ) < ((5 * ballSq512 (s ω, e ω) : ℤ) : ℝ) := by
          exact_mod_cast hω
        simpa [Nat.cast_mul, Nat.cast_pow] using hcast
      have hprod : ∏ p : idx, X p ω = Real.exp ((1 / 20 : ℝ) * (ballSq512 (s ω, e ω) : ℝ)) := by
        simp only [X, ← Real.exp_sum, ← Finset.mul_sum, ballSq512, KEM.rows, MLWE.coef]
        congr 2
        rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
        push_cast; rfl
      rw [hprod, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have hint : Integrable (fun ω => Real.exp (-(9 / 100 : ℝ) * ((4 * 2 ^ a : ℕ) : ℝ)) * ∏ p : idx, X p ω) (unif Ω) :=
      .of_finite
    calc (unif Ω).real {ω | ¬(5 * ballSq512 (s ω, e ω) ≤ 9 * (4 * ((2 ^ a : ℕ) : ℤ)))}
        = ∫ ω in {ω | ¬(5 * ballSq512 (s ω, e ω) ≤ 9 * (4 * ((2 ^ a : ℕ) : ℤ)))}, (1 : ℝ) ∂(unif Ω) := by
          simp [Measure.real]
      _ ≤ ∫ ω in {ω | ¬(5 * ballSq512 (s ω, e ω) ≤ 9 * (4 * ((2 ^ a : ℕ) : ℤ)))},
            (Real.exp (-(9 / 100 : ℝ) * ((4 * 2 ^ a : ℕ) : ℝ)) * ∏ p : idx, X p ω) ∂(unif Ω) := by
          refine setIntegral_mono_on integrableOn_const hint.integrableOn .of_discrete hmeas
      _ ≤ ∫ ω, (Real.exp (-(9 / 100 : ℝ) * ((4 * 2 ^ a : ℕ) : ℝ)) * ∏ p : idx, X p ω) ∂(unif Ω) :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall fun ω => by positivity)
      _ = Real.exp (-(9 / 100 : ℝ) * ((4 * 2 ^ a : ℕ) : ℝ)) * ∫ ω, ∏ p : idx, X p ω ∂(unif Ω) :=
          integral_const_mul _ _
  have hindX_enn : ProbabilityTheory.iIndepFun (fun p ω => ENNReal.ofReal (X p ω)) (unif Ω) :=
    draws.indep.comp (fun _ z => ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * (z : ℝ) ^ 2))) (fun _ => .of_discrete)
  have hfac : ∫ ω, ∏ p : idx, X p ω ∂(unif Ω) = ∏ p : idx, ∫ ω, X p ω ∂(unif Ω) := by
    have h1 := ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun
      Finset.univ (fun p ω => ENNReal.ofReal (X p ω)) hindX_enn (fun _ => .of_discrete)
    have hprod_ofReal : ∀ ω, ENNReal.ofReal (∏ p : idx, X p ω) = ∏ p : idx, ENNReal.ofReal (X p ω) := fun ω =>
      ENNReal.ofReal_prod_of_nonneg (fun p _ => hX_nn p ω)
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun p _ => hX_nn p ω)
      (.of_discrete)]
    simp_rw [hprod_ofReal, h1, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => hX_nn p ω) (.of_discrete)]
  have hsingle : ∀ p : idx, ∫ ω, X p ω ∂(unif Ω) ≤ 1084 / 1000 := by
    intro p
    have hlaw : ProbabilityTheory.HasLaw (fun ω => MLWE.coef (s ω) (e ω) p) (KEM.binomial 3) (unif Ω) := by
      rcases p with ⟨i | i, j⟩
      · simpa [MLWE.coef] using draws.lawS i j
      · simpa [MLWE.coef] using draws.lawE i j
    have hmap : ∫ ω, X p ω ∂(unif Ω) = ∫ z : ℤ, Real.exp ((1 / 20 : ℝ) * (z : ℝ) ^ 2) ∂(KEM.binomial 3) :=
      hlaw.integral_comp (f := fun z : ℤ => Real.exp ((1 / 20 : ℝ) * (z : ℝ) ^ 2)) .of_discrete
    rw [hmap]
    have hbin : ∫ z : ℤ, Real.exp ((1 / 20 : ℝ) * (z : ℝ) ^ 2) ∂(KEM.binomial 3) =
        ((20 : ℝ) + 30 * Real.exp (1 / 20 : ℝ) + 12 * Real.exp (1 / 5 : ℝ) + 2 * Real.exp (9 / 20 : ℝ)) / 64 := by
      rw [KEM.binomial, integral_map .of_discrete .of_discrete]
      have hunif_int : ∀ g : (Fin 3 → Bool) × (Fin 3 → Bool) → ℝ,
          ∫ x, g x ∂(ProbabilityTheory.uniformOn Set.univ) = (∑ x, g x) / 64 := by
        intro g
        rw [MeasureTheory.integral_fintype (Integrable.of_finite)]
        have hpmf : ∀ x : (Fin 3 → Bool) × (Fin 3 → Bool),
            (ProbabilityTheory.uniformOn (Set.univ : Set ((Fin 3 → Bool) × (Fin 3 → Bool)))).real {x} =
              (1 / 64 : ℝ) := by
          intro x
          simp [ProbabilityTheory.uniformOn, Measure.real, ProbabilityTheory.cond_apply,
            Measure.count_apply_finite, Set.finite_univ]
        simp_rw [hpmf, smul_eq_mul, ← Finset.mul_sum]
        ring
      rw [hunif_int]
      congr 1
      let onesSub (x : (Fin 3 → Bool) × (Fin 3 → Bool)) : ℤ :=
        ∑ j : Fin 3, (x.1 j).toInt - ∑ j : Fin 3, (x.2 j).toInt
      let f (x : (Fin 3 → Bool) × (Fin 3 → Bool)) : ℕ := (onesSub x).natAbs
      have hf_le : ∀ x : (Fin 3 → Bool) × (Fin 3 → Bool), f x ≤ 3 := by decide
      have hval : ∀ x, Real.exp ((1 / 20 : ℝ) * ((onesSub x : ℤ) : ℝ) ^ 2) =
          if f x = 0 then 1 else if f x = 1 then Real.exp (1 / 20 : ℝ) else
          if f x = 2 then Real.exp (1 / 5 : ℝ) else Real.exp (9 / 20 : ℝ) := by
        intro x
        have hle : f x ≤ 3 := hf_le x
        have hsq : ((onesSub x : ℤ) : ℝ) ^ 2 = ((f x : ℕ) : ℝ) ^ 2 := by
          have h1 : ((onesSub x : ℤ) : ℝ) ^ 2 = |(onesSub x : ℝ)| ^ 2 := (sq_abs _).symm
          rw [h1, ← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        rw [hsq]
        interval_cases h : f x <;> norm_num
      change ∑ x : (Fin 3 → Bool) × (Fin 3 → Bool),
        Real.exp ((1 / 20 : ℝ) * ((onesSub x : ℤ) : ℝ) ^ 2) = _
      simp_rw [hval]
      have hc0 : (Finset.univ.filter (fun x : (Fin 3 → Bool) × (Fin 3 → Bool) => f x = 0)).card = 20 := by decide
      have hc1 : (Finset.univ.filter (fun x : (Fin 3 → Bool) × (Fin 3 → Bool) => f x = 1)).card = 30 := by decide
      have hc2 : (Finset.univ.filter (fun x : (Fin 3 → Bool) × (Fin 3 → Bool) => f x = 2)).card = 12 := by decide
      have hc3 : (Finset.univ.filter (fun x : (Fin 3 → Bool) × (Fin 3 → Bool) => f x = 3)).card = 2 := by decide
      have hpart : ∀ g : ℕ → ℝ,
          ∑ x : (Fin 3 → Bool) × (Fin 3 → Bool),
            (if f x = 0 then g 0 else if f x = 1 then g 1 else if f x = 2 then g 2 else g 3) =
          20 * g 0 + 30 * g 1 + 12 * g 2 + 2 * g 3 := by
        intro g
        have h1 : ∀ x : (Fin 3 → Bool) × (Fin 3 → Bool),
            (if f x = 0 then g 0 else if f x = 1 then g 1 else if f x = 2 then g 2 else g 3) =
            (if f x = 0 then g 0 else 0) + (if f x = 1 then g 1 else 0) +
            (if f x = 2 then g 2 else 0) + (if f x = 3 then g 3 else 0) := by
          intro x
          have hle : f x ≤ 3 := hf_le x
          interval_cases f x <;> simp
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, hc0, hc1, hc2, hc3]
        norm_num
      simpa using hpart (fun k => if k = 0 then 1 else if k = 1 then Real.exp (1 / 20 : ℝ) else
        if k = 2 then Real.exp (1 / 5 : ℝ) else Real.exp (9 / 20 : ℝ))
    rw [hbin]
    have he1 : Real.exp (1 / 20 : ℝ) ≤ 1052 / 1000 := by
      have h := Real.exp_bound (x := 1 / 20) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_ofNat] at h
      rw [abs_le] at h; linarith
    have he2 : Real.exp (1 / 5 : ℝ) ≤ 1222 / 1000 := by
      have h := Real.exp_bound (x := 1 / 5) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_ofNat] at h
      rw [abs_le] at h; linarith
    have he3 : Real.exp (9 / 20 : ℝ) ≤ 157 / 100 := by
      have h := Real.exp_bound (x := 9 / 20) (n := 5) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_ofNat] at h
      rw [abs_le] at h; linarith
    linarith
  have hem9100 : Real.exp (-(9 / 100 : ℝ)) ≤ 914 / 1000 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 100) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_ofNat] at h
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hprod_le : ∏ p : idx, ∫ ω, X p ω ∂(unif Ω) ≤ (1084 / 1000 : ℝ) ^ (4 * 2 ^ a) := by
    have h1 : ∏ p : idx, ∫ ω, X p ω ∂(unif Ω) ≤ ∏ _p : idx, (1084 / 1000 : ℝ) := by
      gcongr with p _
      · exact hsingle p
    refine h1.trans_eq ?_
    simp only [Finset.prod_const, Finset.card_univ, idx, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  calc (unif Ω).real {ω | ¬(5 * ballSq512 (s ω, e ω) ≤ 9 * (4 * ((2 ^ a : ℕ) : ℤ)))}
      ≤ Real.exp (-(9 / 100 : ℝ) * ((4 * 2 ^ a : ℕ) : ℝ)) * (1084 / 1000 : ℝ) ^ (4 * 2 ^ a) := by
        rw [hfac] at hmarkov
        exact hmarkov.trans (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le)
    _ = (Real.exp (-(9 / 100 : ℝ)) * (1084 / 1000 : ℝ)) ^ (4 * 2 ^ a) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 1; congr 1; ring
    _ ≤ ((914 / 1000 : ℝ) * (1084 / 1000 : ℝ)) ^ (4 * 2 ^ a) := by gcongr
    _ = (((914 / 1000 : ℝ) * (1084 / 1000 : ℝ)) ^ 4) ^ (2 ^ a) := by rw [← pow_mul]
    _ ≤ (965 / 1000 : ℝ) ^ (2 ^ a) := by gcongr; norm_num

private lemma latExp_of_ge8_512 {n : ℝ} (hn : 2 ^ 8 ≤ n) :
    300 * (n + 2) ≤ Real.exp ((85 / 1000 : ℝ) * n) := by
  have h1 : (85 / 1000 : ℝ) * n ≥ 0 := by linarith
  have h2 := Real.sum_le_exp_of_nonneg h1 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_ofNat] at h2
  have hx : (2176 / 100 : ℝ) ≤ (85 / 1000 : ℝ) * n := by linarith
  have hx5 : (2176 / 100 : ℝ) ^ 5 ≤ ((85 / 1000 : ℝ) * n) ^ 5 := pow_le_pow_left₀ (by norm_num) hx 5
  have h6 : 300 * (n + 2) ≤ ((85 / 1000 : ℝ) * n) ^ 6 / 720 := by
    have hpow : (2176 / 100 : ℝ) ^ 5 * ((85 / 1000 : ℝ) * n) ≤ ((85 / 1000 : ℝ) * n) ^ 6 := by
      calc (2176 / 100 : ℝ) ^ 5 * ((85 / 1000 : ℝ) * n)
          ≤ ((85 / 1000 : ℝ) * n) ^ 5 * ((85 / 1000 : ℝ) * n) := mul_le_mul_of_nonneg_right hx5 (by linarith)
        _ = ((85 / 1000 : ℝ) * n) ^ 6 := by ring
    have hval : (4870000 : ℝ) ≤ (2176 / 100 : ℝ) ^ 5 := by norm_num
    have hmul : (4870000 : ℝ) * ((85 / 1000 : ℝ) * n) ≤ ((85 / 1000 : ℝ) * n) ^ 6 := by
      calc (4870000 : ℝ) * ((85 / 1000 : ℝ) * n)
          ≤ (2176 / 100 : ℝ) ^ 5 * ((85 / 1000 : ℝ) * n) := mul_le_mul_of_nonneg_right hval (by linarith)
        _ ≤ ((85 / 1000 : ℝ) * n) ^ 6 := hpow
    linarith
  have h05 : 0 ≤ 1 + (85 / 1000 : ℝ) * n + ((85 / 1000 : ℝ) * n) ^ 2 / 2 +
      ((85 / 1000 : ℝ) * n) ^ 3 / 6 + ((85 / 1000 : ℝ) * n) ^ 4 / 24 +
      ((85 / 1000 : ℝ) * n) ^ 5 / 120 := by positivity
  linarith

private lemma count_le_512_256 {Ω : Type} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
    {a q : ℕ} [NeZero q] (ha : 8 ≤ a) (hq : Nat.Prime q) (h13 : 13 * 2 ^ a ≤ q) (hlog : q.log2 ≤ 2 ^ a)
    {A : Ω → Matrix (Fin 2) (Fin 2) (NegacyclicMod (2 ^ a) q)}
    {s e : Ω → Fin 2 → Negacyclic ℤ (2 ^ a)}
    (draws : KEM.Draws (unif Ω) (KEM.binomial 3) (KEM.binomial 3) A s e)
    (hs_le : ∀ ω, KEM.CoefLe 3 (KEM.rows (s ω))) (he_le : ∀ ω, KEM.CoefLe 3 (KEM.rows (e ω)))
    {good : Ω → Prop} [DecidablePred good]
    (hgood : ∀ ω,
      (listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 (105 / 100) (12 / 25)).Sure filtAns
        (Contains (105 / 100 : ℚ) (s ω, e ω)) →
      UniqueAtBall512 (A ω) (s ω) (e ω) →
      5 * ballSq512 (s ω, e ω) ≤ 9 * (4 * ((2 ^ a : ℕ) : ℤ)) → good ω) :
    2 ^ (2 ^ a) * Nat.card {ω // ¬good ω} ^ 64 ≤ Nat.card Ω ^ 64 := by
  have mem := KEM.member_kemKey 2 3 (by omega) hq h13
  obtain ⟨-, independent, bounded⟩ := KEM.keyNumbers512.meets.rounded mem draws
  have hω : KEM.errKey512.ω = 1 := by simp [KEM.errKey512, KEM.errOf, MLWE.ErrParams.ω]
  have num' : MLWE.Numbers 2 2 q KEM.errKey512.ω 1 (105 / 100) (12 / 25) := by
    rw [hω]; simpa using numbers_512_256 hq.two_le
  have hlarge : MLWE.LargeModulus (2 ^ a) q 2 2 KEM.errKey512.ω (tHermite (2 ^ a)) := by
    rw [hω]; exact largeModulus_hermite_512 ha hq h13
  have bound := prob_listDecode (isT0_hermite ha hq.ne_zero) num' draws.uniform independent hlarge
    (by simpa using smallRate_512_256 h13)
  have hbounded : pZero (unif Ω) KEM.errKey512 s e = 0 := bounded
  rw [hbounded, add_zero] at bound
  have huniq := prob_not_uniqueAtBall_512 ha h13 draws hs_le he_le
  have hball := prob_not_in_ball_512 draws
  have hsub : {ω : Ω | ¬good ω} ⊆
      ({ω | ¬(listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 (105 / 100) (12 / 25)).Sure filtAns
        (Contains (105 / 100 : ℚ) (s ω, e ω))} ∪
       {ω | ¬UniqueAtBall512 (A ω) (s ω) (e ω)}) ∪
      {ω | ¬(5 * ballSq512 (s ω, e ω) ≤ 9 * (4 * ((2 ^ a : ℕ) : ℤ)))} := by
    intro ω hng; by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
    exact hng (hgood ω hmem.1.1 hmem.1.2 hmem.2)
  refine MLWE.count_le_of_prob (by norm_num : 1 ≤ 64) ?_
  have hunion : (unif Ω).real {ω | ¬good ω} ≤
      (unif Ω).real
        {ω | ¬(listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 (105 / 100) (12 / 25)).Sure filtAns
          (Contains (105 / 100 : ℚ) (s ω, e ω))} +
      (unif Ω).real {ω | ¬UniqueAtBall512 (A ω) (s ω) (e ω)} +
      (unif Ω).real {ω | ¬(5 * ballSq512 (s ω, e ω) ≤ 9 * (4 * ((2 ^ a : ℕ) : ℤ)))} := by
    calc (unif Ω).real {ω | ¬good ω}
        ≤ (unif Ω).real (({ω | ¬(listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 (105 / 100) (12 / 25)).Sure filtAns
            (Contains (105 / 100 : ℚ) (s ω, e ω))} ∪
           {ω | ¬UniqueAtBall512 (A ω) (s ω) (e ω)}) ∪
          {ω | ¬(5 * ballSq512 (s ω, e ω) ≤ 9 * (4 * ((2 ^ a : ℕ) : ℤ)))}) :=
          MeasureTheory.measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (unif Ω).real ({ω | ¬(listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 (105 / 100) (12 / 25)).Sure filtAns
            (Contains (105 / 100 : ℚ) (s ω, e ω))} ∪
           {ω | ¬UniqueAtBall512 (A ω) (s ω) (e ω)}) +
          (unif Ω).real {ω | ¬(5 * ballSq512 (s ω, e ω) ≤ 9 * (4 * ((2 ^ a : ℕ) : ℤ)))} :=
          MeasureTheory.measureReal_union_le _ _
      _ ≤ _ := add_le_add (MeasureTheory.measureReal_union_le _ _) le_rfl
  set n : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hn256 : (2 ^ 8 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast Nat.pow_le_pow_right two_pos ha
  have hn_nn : 0 ≤ n := by positivity
  have hlog_le : Real.log (2 * (q : ℝ)) ≤ n + 2 := log_two_mul_le_n_add_two hq.two_le hlog
  have hT1 : 12 * (3 / 2 : ℝ) ^ (2 + 2) * Real.log (2 * (q : ℝ)) * Real.exp (-(((12 / 25 : ℚ) : ℝ) / 5) * n) ≤
      (1 / 4 : ℝ) * Real.exp (-((7 / 10 : ℝ) / (64 : ℕ)) * n) := by
    refine mul_exp_le_frac (δ := 85 / 1000) hn_nn (by norm_num) (by push_cast; norm_num) ?_
    have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
      linarith)
    have h1 : (12 * (3 / 2 : ℝ) ^ (2 + 2) * Real.log (2 * (q : ℝ))) / (1 / 4 : ℝ) ≤ 300 * (n + 2) := by
      have : (12 * (3 / 2 : ℝ) ^ (2 + 2)) / (1 / 4 : ℝ) ≤ 300 := by norm_num
      have hmul : (12 * (3 / 2 : ℝ) ^ (2 + 2)) / (1 / 4 : ℝ) * Real.log (2 * (q : ℝ)) ≤ 300 * (n + 2) :=
        mul_le_mul this hlog_le hlog_nn (by norm_num)
      linarith
    exact h1.trans (latExp_of_ge8_512 hn256)
  have hT2 : Real.exp (-(((12 / 25 : ℚ) : ℝ) ^ 2) * (((2 + 2 : ℕ) : ℝ) * n) / KEM.errKey512.B₀ ^ 4) ≤
      (1 / 4 : ℝ) * Real.exp (-((7 / 10 : ℝ) / (64 : ℕ)) * n) := by
    have hB : KEM.errKey512.B₀ = 5 / 2 := by simp [KEM.errKey512, KEM.errOf]
    rw [hB]
    have hrewrite : -(((12 / 25 : ℚ) : ℝ) ^ 2) * (((2 + 2 : ℕ) : ℝ) * n) / (5 / 2 : ℝ) ^ 4 =
        -(9216 / 390625 : ℝ) * n := by push_cast; ring
    rw [hrewrite]
    have h1 : (1 : ℝ) * Real.exp (-(9216 / 390625 : ℝ) * n) ≤
        (1 / 4 : ℝ) * Real.exp (-((7 / 10 : ℝ) / (64 : ℕ)) * n) := by
      refine mul_exp_le_frac (δ := 12 / 1000) hn_nn (by norm_num) (by norm_num) ?_
      have h2 := Real.add_one_le_exp ((12 / 1000 : ℝ) * n)
      linarith
    linarith
  have hT3 : (83 / 100 : ℝ) ^ (2 ^ a) ≤ (1 / 4 : ℝ) * Real.exp (-((7 / 10 : ℝ) / (64 : ℕ)) * n) := by
    have hle : (83 / 100 : ℝ) ^ (2 ^ a) ≤ Real.exp (-(18 / 100 : ℝ) * n) := by
      have hbase : (83 / 100 : ℝ) ≤ Real.exp (-(18 / 100 : ℝ)) := by
        have h := Real.exp_bound (x := 18 / 100) (n := 4) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_ofNat] at h
        rw [abs_le] at h
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        linarith
      calc (83 / 100 : ℝ) ^ (2 ^ a)
          ≤ Real.exp (-(18 / 100 : ℝ)) ^ (2 ^ a) := pow_le_pow_left₀ (by norm_num) hbase _
        _ = Real.exp (-(18 / 100 : ℝ) * n) := by rw [← Real.exp_nat_mul]; congr 1; ring
    refine hle.trans ?_
    have h1 : (1 : ℝ) * Real.exp (-(18 / 100 : ℝ) * n) ≤
        (1 / 4 : ℝ) * Real.exp (-((7 / 10 : ℝ) / (64 : ℕ)) * n) := by
      refine mul_exp_le_frac (δ := 1 / 10) hn_nn (by norm_num) (by norm_num) ?_
      have h2 := Real.add_one_le_exp ((1 / 10 : ℝ) * n)
      linarith
    linarith
  have hT4 : (965 / 1000 : ℝ) ^ (2 ^ a) ≤ (1 / 4 : ℝ) * Real.exp (-((7 / 10 : ℝ) / (64 : ℕ)) * n) := by
    have hle : (965 / 1000 : ℝ) ^ (2 ^ a) ≤ Real.exp (-(35 / 1000 : ℝ) * n) := by
      have hbase : (965 / 1000 : ℝ) ≤ Real.exp (-(35 / 1000 : ℝ)) := by
        have h := Real.exp_bound (x := 35 / 1000) (n := 4) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_ofNat] at h
        rw [abs_le] at h
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        linarith
      calc (965 / 1000 : ℝ) ^ (2 ^ a)
          ≤ Real.exp (-(35 / 1000 : ℝ)) ^ (2 ^ a) := pow_le_pow_left₀ (by norm_num) hbase _
        _ = Real.exp (-(35 / 1000 : ℝ) * n) := by rw [← Real.exp_nat_mul]; congr 1; ring
    refine hle.trans ?_
    have h1 : (1 : ℝ) * Real.exp (-(35 / 1000 : ℝ) * n) ≤
        (1 / 4 : ℝ) * Real.exp (-((7 / 10 : ℝ) / (64 : ℕ)) * n) := by
      refine mul_exp_le_frac (δ := 24 / 1000) hn_nn (by norm_num) (by norm_num) ?_
      have h2 := Real.add_one_le_exp ((24 / 1000 : ℝ) * n)
      linarith
    linarith
  have hcomb : (unif Ω).real {ω | ¬good ω} ≤ Real.exp (-(7 / 10 : ℝ) / (64 : ℕ) * n) := by
    have hcast : ((2 : ℝ) + (2 : ℝ)) = ((2 + 2 : ℕ) : ℝ) := by norm_num
    have hbound' : (unif Ω).real
        {ω | ¬(listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 (105 / 100) (12 / 25)).Sure filtAns
          (Contains (105 / 100 : ℚ) (s ω, e ω))} ≤
        12 * (3 / 2 : ℝ) ^ (2 + 2) * Real.log (2 * (q : ℝ)) * Real.exp (-(((12 / 25 : ℚ) : ℝ) / 5) * n) +
          Real.exp (-(((12 / 25 : ℚ) : ℝ) ^ 2) * (((2 + 2 : ℕ) : ℝ) * n) / KEM.errKey512.B₀ ^ 4) := by
      simpa [hcast, n] using bound
    have hexp_eq : -((7 / 10 : ℝ) / (64 : ℕ)) * n = -(7 / 10 : ℝ) / (64 : ℕ) * n := by ring
    linarith [hunion, hbound', huniq, hball, hT1, hT2, hT3, hT4, hexp_eq]
  exact hcomb.trans (exp_neg_point_seven_le_two_rpow (by norm_num) hn_nn)

/-- Generic count-bound wrapper replacing `Family.Meets.count_le` for `a ≥ 13`, parameterized over `F : Family` and
`Ω : Type` so the kernel never unfolds `KEM.kemKey` or `KeyCoins` during `whnf`. -/
private theorem count_le_sharp {Ω : Type} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
    {F : Family} {a q k' : ℕ} {E : ErrParams} {γ₀ η : ℚ} {c₀ : ℝ} {a₀ k₀ : ℕ}
    (hm : F.Meets E c₀ 1 γ₀ η a₀ k₀)
    (hFd : F.d = F.m) (hr : F.d = 2 ∨ F.d = 3 ∨ F.d = 4)
    (ha : 12 ≤ a) (hq : q.Prime) (h13 : 13 * 2 ^ a ≤ q) (hlog : q.log2 ≤ 2 ^ a)
    (mem : F.Member a (0 : ZMod q → ℤ))
    (hk' : 2 ≤ k') {δL δN : ℝ}
    (hL : (7 / 10 : ℝ) / k' + δL ≤ (η : ℝ) / 5)
    (hLatExp : 4000 * (((2 ^ a : ℕ) : ℝ) + 2) ≤ Real.exp (δL * ((2 ^ a : ℕ) : ℝ)))
    (hN : (7 / 10 : ℝ) / k' + δN ≤ (η : ℝ) ^ 2 * ((F.d + F.d : ℕ) : ℝ) / (E.B₀ ^ 4))
    (hδN : (6 / 5 : ℝ) ≤ δN * ((2 ^ a : ℕ) : ℝ))
    {A : Ω → Matrix (Fin F.m) (Fin F.d) (NegacyclicMod (2 ^ a) q)}
    {s : Ω → Fin F.d → Negacyclic ℤ (2 ^ a)}
    {e : Ω → Fin F.m → Negacyclic ℤ (2 ^ a)}
    (draws : Draws (unif Ω) F.lawS F.lawE A s e)
    (huniqCase : 16 ≤ a ∨ (F = KEM.kemKey 3 2 ∧ 10 ≤ a))
    {good : Ω → Prop}
    (hgood : ∀ ω : Ω,
      (listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 γ₀ η).Sure filtAns (Contains γ₀ (s ω, e ω)) →
      KEM.OneSmall F.Bs F.Be (A ω) → good ω) :
    2 ^ (2 ^ a) * Nat.card {ω : Ω // ¬good ω} ^ k' ≤ Nat.card Ω ^ k' := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have num := hm.numbers hq.two_le
  obtain ⟨-, independent, bounded⟩ := hm.rounded mem draws
  have hω1 : E.ω = 1 := by
    have hsq : E.ω ^ 2 = 1 := by simpa using hm.ω
    have hpos : 0 ≤ E.ω := by linarith [num.one_le]
    nlinarith
  have hlarge : MLWE.LargeModulus (2 ^ a) q F.d F.m E.ω (tLRR26 (2 ^ a)) := by
    rw [hω1, ← hFd]
    have hr' : (F.d = 2 ∧ 13 ≤ a) ∨ ((F.d = 3 ∨ F.d = 4) ∧ 12 ≤ a) := by
      rcases hr with h2 | h3 | h4
      · rcases huniqCase with ha16 | ⟨hF768, _⟩
        · exact Or.inl ⟨h2, by omega⟩
        · exfalso; rw [hF768] at h2; simp [KEM.kemKey] at h2
      · exact Or.inr ⟨Or.inl h3, ha⟩
      · exact Or.inr ⟨Or.inr h4, ha⟩
    exact largeModulus_lrr26 hr' hq h13
  have bound := prob_listDecode (isT0_lrr26 ha hq.ne_zero) num draws.uniform independent hlarge
    (hm.smallRate mem)
  rw [bounded, add_zero] at bound
  have hbound' :
      (unif Ω).real
        {ω | ¬(listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 γ₀ η).Sure filtAns (Contains γ₀ (s ω, e ω))} ≤
      12 * (3 / 2 : ℝ) ^ (F.d + F.d) * Real.log (2 * (q : ℝ)) *
          Real.exp (-((η : ℝ) / 5) * ((2 ^ a : ℕ) : ℝ)) +
        Real.exp (-(η : ℝ) ^ 2 * (((F.d : ℝ) + (F.d : ℝ)) * ((2 ^ a : ℕ) : ℝ)) / (E.B₀ ^ 4)) := by
    refine bound.trans_eq ?_
    rw [← hFd]
  have huniq_in : (unif Ω).real {ω | ¬KEM.OneSmall F.Bs F.Be (A ω)} ≤ (1 / 2 : ℝ) ^ (2 ^ a) := by
    rcases huniqCase with ha16 | ⟨rfl, ha10⟩
    · exact (draws.uniform.measureReal_eq .of_discrete).trans_le (KEM.prob_not_oneSmall_le hm.listed mem ha16)
    · exact (draws.uniform.measureReal_eq .of_discrete).trans_le (prob_not_oneSmall_768 ha10 mem)
  have hsub : {ω : Ω | ¬good ω} ⊆
      {ω | ¬(listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 γ₀ η).Sure filtAns (Contains γ₀ (s ω, e ω))} ∪
      {ω | ¬KEM.OneSmall F.Bs F.Be (A ω)} := by
    intro ω hng
    by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
    exact hng (hgood ω hmem.1 hmem.2)
  refine MLWE.count_le_of_prob (one_le_two.trans hk') ?_
  have hunion : (unif Ω).real {ω | ¬good ω} ≤
      (unif Ω).real
        {ω | ¬(listDecode (A ω) (MLWE.sample (A ω) (s ω) (e ω)) 1 γ₀ η).Sure filtAns (Contains γ₀ (s ω, e ω))} +
      (unif Ω).real {ω | ¬KEM.OneSmall F.Bs F.Be (A ω)} :=
    (MeasureTheory.measureReal_mono hsub).trans (MeasureTheory.measureReal_union_le _ _)
  have htail := sharp_tail_le (r := F.d) (k' := k') (a := a) (q := q)
    (x := E.B₀ ^ 4) (η := (η : ℝ)) (δL := δL) (δN := δN)
    (by rcases hr with h | h | h <;> omega) hk' ha hq.two_le hlog hL hLatExp hN hδN
  have hcast : ((F.d + F.d : ℕ) : ℝ) = (F.d : ℝ) + (F.d : ℝ) := by push_cast; ring
  rw [hcast] at htail
  have hexp_pos : 0 < Real.exp (-(η : ℝ) ^ 2 * (((F.d : ℝ) + (F.d : ℝ)) * ((2 ^ a : ℕ) : ℝ)) / (E.B₀ ^ 4)) :=
    Real.exp_pos _
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 ^ a) := by positivity
  linarith

private theorem oracular_keyText' {k η₁ Q : ℕ} {γ₀ ε : ℚ} (num : ∀ q, 2 ≤ q → Numbers k k q √(1 : ℚ) 1 γ₀ ε)
    (hQ : 1 ≤ Q) : OracularTold Q (findK (k + k) γ₀) (keyText k η₁ γ₀ ε) := by
  have hκ := toldCtx_κ hQ
  have hn := toldCtx_n hQ
  refine oracular_onInstance hn hκ (.const (UnaryNumber.mk k)) (.const (UnaryNumber.mk k)) told_bits fun _ hq hA hu =>
    KEM.oracular_listPick hn.weakenSub (by poly) (KEM.oracular_picking hn.weakenSub.weakenSub (num 2 le_rfl).one_lt
      (fun p => num _ p.2) hq.weakenSub hA.weakenSub hu.weakenSub (by poly) ?_)
  poly [Poly.rowsOf]

set_option maxHeartbeats 800000 in
/-- Sharpened offline ML-KEM key recovery for all power-of-two `n ≥ 2^8 = 256` and every prime
`q ∈ [13 * n, 2 ^ n]` across all three `Minimal.MLKEMLike.parameterSets` (`ML-KEM-512`, `ML-KEM-768`,
`ML-KEM-1024`), with uniform bad-key fraction `2^(-n / 2^6)` (`≥ 93.75%` recovery at `n = 256`) and
runtime bound `2 ^ (c * n.log2 ^ 2)` for an existentially quantified `c : ℕ` from `exists_runsTwice`. -/
public theorem lrr26_sharpened_mlkem_key_recovery : LRR26SharpenedMLKEMKeyRecovery := by
  obtain ⟨stop, _, budgeted⟩ := exists_budgeted
  have pos : 1 ≤ 25 := by decide
  obtain ⟨P, c, first, second, third⟩ := exists_runsTwice budgeted.certifies (r₁ := 2) (r₂ := 3) (r₃ := 4) pos
    ((oracular_keyText512Ball pos).withoutFirstRow pos)
    ((oracular_keyText' (k := 3) (η₁ := 2) (γ₀ := 105 / 100) (ε := 3 / 10) (fun _ hq => numbers_768_256 hq) pos).withoutFirstRow pos)
    ((oracular_keyText' (k := 4) (η₁ := 2) (γ₀ := 105 / 100) (ε := 11 / 40) (fun _ hq => numbers_1024_256 hq) pos).withoutFirstRow pos)
    (by decide) (by decide) (by decide)
  have runs_512 : RunsTwice stop P c 2 ((2 + 1) ^ 2) (withoutFirstRow keyText512Ball) :=
    first.mono (by decide)
  have runs_768 : RunsTwice stop P c 3 ((3 + 1) ^ 2)
      (withoutFirstRow (keyText 3 2 (105 / 100) (3 / 10))) :=
    second.mono (by decide)
  have runs_1024 : RunsTwice stop P c 4 ((4 + 1) ^ 2)
      (withoutFirstRow (keyText 4 2 (105 / 100) (11 / 40))) :=
    third
  refine ⟨P.long.withCoin, c, ?_⟩
  intro p hp n hn hpow q hq prime
  unfold Nat.isPowerOfTwo at hpow
  obtain ⟨a, rfl⟩ := hpow
  have ha : 8 ≤ a := (Nat.pow_le_pow_iff_right one_lt_two).1 hn
  obtain ⟨low, high⟩ := hq
  have : NeZero q := ⟨prime.ne_zero⟩
  have hlog2_eq : (2 ^ a).log2 = a := Nat.log2_two_pow
  rw [hlog2_eq]
  have h64 : ((2 ^ 6 : ℕ) : ℝ) = (64 : ℝ) := by norm_num
  simp only [parameterSets, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · -- Case 1: LITERAL NIST `ML-KEM-512` (`rank = 2`, `η₁ = 3`) at `a ≥ 8` (`n ≥ 256`)!
    obtain ⟨input, output⟩ := room_le (D := 2) (m := 2) (R := 2) (n := 2 ^ a) (κ := 2 ^ a)
      (le_of_eq_of_le (by ring) (runs_512.room a))
    have num := numbers_512_256 prime.two_le
    have lt : 3 < q := by
      have : 256 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha; omega
    have hpow64 : (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 6) = (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / (64 : ℕ)) := by
      norm_num
    rw [hpow64]
    refine forAllButFraction_of_pow_le (le_refl (64 : ℝ))
      (count_le_512_256 ha prime low (log2_le high)
        (draws_key' (p := ⟨2, 3, 2, 10, 4⟩) (n := 2 ^ a) (q := q))
        (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
        (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
        fun key contains uniq hball => ?_)
    rw [successProb_winScore P.long _ _ key (win := fun key y => ∀ i j, read (2 ^ a) y i j = key.s i j)]
    refine le_trans (by norm_num) (runs_512.output budgeted.certifies (by omega) output ?_)
    rintro _ ⟨l, out, rfl⟩ i j
    have fits : Fits (2 ^ a) q := fits_of_le NeZero.one_le high
    have secret : CoefLe 3 (KEM.rows (polys key.s)) := by
      rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
    have error : CoefLe 3 (KEM.rows (polys key.e)) := by
      rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
    have hsure :
        (keyText512Ball a (2 ^ a)
          (inputBits (P.words [2 ^ a, 2]) key.instanceWord.words)).Sure filtAns fun l' =>
          MatrixInMemory.mat (κ := 2 ^ a) (r := 2) (c := 2 ^ a) (word _ (l'.drop (64 * 2 ^ a * 2 ^ a))) =
            .of key.s := by
      rw [keyText512Ball, onInstance_words key.instanceWord input (key.mat_modulus high) num.two_le,
        key.matOfRows_instanceWord high, key.modQ_t high]
      refine (listPick_solution num num.two_le contains ⟨secret, error, hball⟩).mono ?_
      rintro _ ⟨⟨s, e⟩, solves, hok, rfl⟩
      obtain ⟨rfl, rfl⟩ := uniq s e solves hok
      have short {x : ℤ} (hx : |x| ≤ 3) : |x| < 2 ^ (64 * 2 ^ a - 1) :=
        hx.trans_lt (by exact_mod_cast lt.trans fits.lt)
      have hdrop := mat_drop_keyBits (d := 2) (m := 2) (n := 2 ^ a) (κ := 2 ^ a)
        (x := MLWE.rowsOf (polys key.s, polys key.e)) fits.pos
        (fun i j => short (secret i j)) fun i j => short (error i j)
      exact hdrop.trans (congrArg Matrix.of (KEM.rows_polys key.s))
    rw [read_eq, hsure l out, Matrix.of_apply]
  · -- Case 2: LITERAL NIST `ML-KEM-768` (`rank = 3`, `η₁ = 2`) at `a ≥ 8` (`n ≥ 256`)!
    obtain ⟨input, output⟩ := room_le (D := 3) (m := 3) (R := 3) (n := 2 ^ a) (κ := 2 ^ a)
      (le_of_eq_of_le (by ring) (runs_768.room a))
    have num := numbers_768_256 prime.two_le
    have lt : 2 < q := by
      have : 256 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha; omega
    have hpow64 : (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 6) = (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / (64 : ℕ)) := by
      norm_num
    rw [hpow64]
    refine forAllButFraction_of_pow_le (le_refl (64 : ℝ))
      (count_le_768_256 ha prime low (log2_le high)
        (draws_key' (p := ⟨3, 2, 2, 10, 4⟩) (n := 2 ^ a) (q := q))
        (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
        (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
        fun key contains uniq => ?_)
    rw [successProb_winScore P.long _ _ key (win := fun key y => ∀ i j, read (2 ^ a) y i j = key.s i j)]
    refine le_trans (by norm_num) (runs_768.output budgeted.certifies (by omega) output ?_)
    rintro _ ⟨l, out, rfl⟩ i j
    have fits : Fits (2 ^ a) q := fits_of_le NeZero.one_le high
    have secret : CoefLe 2 (KEM.rows (polys key.s)) := by
      rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
    have error : CoefLe 2 (KEM.rows (polys key.e)) := by
      rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
    have hsure :
        (keyText 3 2 (105 / 100) (3 / 10) a (2 ^ a)
          (inputBits (P.words [2 ^ a, 3]) key.instanceWord.words)).Sure filtAns fun l' =>
          MatrixInMemory.mat (κ := 2 ^ a) (r := 3) (c := 2 ^ a) (word _ (l'.drop (64 * 2 ^ a * 2 ^ a))) =
            .of key.s := by
      rw [MLKEMLike.keyText, onInstance_words key.instanceWord input (key.mat_modulus high) num.two_le,
        key.matOfRows_instanceWord high, key.modQ_t high]
      refine (listPick_solution num num.two_le contains ⟨secret, error⟩).mono ?_
      rintro _ ⟨⟨s, e⟩, solves, ⟨hs, he⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := uniq s e solves hs he
      have short {x : ℤ} (hx : |x| ≤ 2) : |x| < 2 ^ (64 * 2 ^ a - 1) :=
        hx.trans_lt (by exact_mod_cast lt.trans fits.lt)
      have hdrop := mat_drop_keyBits (d := 3) (m := 3) (n := 2 ^ a) (κ := 2 ^ a)
        (x := MLWE.rowsOf (polys key.s, polys key.e)) fits.pos
        (fun i j => short (secret i j)) fun i j => short (error i j)
      exact hdrop.trans (congrArg Matrix.of (KEM.rows_polys key.s))
    rw [read_eq, hsure l out, Matrix.of_apply]
  · -- Case 3: LITERAL NIST `ML-KEM-1024` (`rank = 4`, `η₁ = 2`) at `a ≥ 8` (`n ≥ 256`)!
    obtain ⟨input, output⟩ := room_le (D := 4) (m := 4) (R := 4) (n := 2 ^ a) (κ := 2 ^ a)
      (le_of_eq_of_le (by ring) (runs_1024.room a))
    have num := numbers_1024_256 prime.two_le
    have lt : 2 < q := by
      have : 256 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha; omega
    have hpow64 : (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 6) = (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / (64 : ℕ)) := by
      norm_num
    rw [hpow64]
    refine forAllButFraction_of_pow_le (le_refl (64 : ℝ))
      (count_le_1024_256 ha prime low (log2_le high)
        (draws_key' (p := ⟨4, 2, 2, 11, 5⟩) (n := 2 ^ a) (q := q))
        (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
        (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
        fun key contains uniq => ?_)
    rw [successProb_winScore P.long _ _ key (win := fun key y => ∀ i j, read (2 ^ a) y i j = key.s i j)]
    refine le_trans (by norm_num) (runs_1024.output budgeted.certifies (by omega) output ?_)
    rintro _ ⟨l, out, rfl⟩ i j
    have fits : Fits (2 ^ a) q := fits_of_le NeZero.one_le high
    have secret : CoefLe 2 (KEM.rows (polys key.s)) := by
      rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
    have error : CoefLe 2 (KEM.rows (polys key.e)) := by
      rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
    have hsure :
        (keyText 4 2 (105 / 100) (11 / 40) a (2 ^ a)
          (inputBits (P.words [2 ^ a, 4]) key.instanceWord.words)).Sure filtAns fun l' =>
          MatrixInMemory.mat (κ := 2 ^ a) (r := 4) (c := 2 ^ a) (word _ (l'.drop (64 * 2 ^ a * 2 ^ a))) =
            .of key.s := by
      rw [MLKEMLike.keyText, onInstance_words key.instanceWord input (key.mat_modulus high) num.two_le,
        key.matOfRows_instanceWord high, key.modQ_t high]
      refine (listPick_solution num num.two_le contains ⟨secret, error⟩).mono ?_
      rintro _ ⟨⟨s, e⟩, solves, ⟨hs, he⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := uniq s e solves hs he
      have short {x : ℤ} (hx : |x| ≤ 2) : |x| < 2 ^ (64 * 2 ^ a - 1) :=
        hx.trans_lt (by exact_mod_cast lt.trans fits.lt)
      have hdrop := mat_drop_keyBits (d := 4) (m := 4) (n := 2 ^ a) (κ := 2 ^ a)
        (x := MLWE.rowsOf (polys key.s, polys key.e)) fits.pos
        (fun i j => short (secret i j)) fun i j => short (error i j)
      exact hdrop.trans (congrArg Matrix.of (KEM.rows_polys key.s))
    rw [read_eq, hsure l out, Matrix.of_apply]

set_option maxHeartbeats 800000 in
/-- Strengthened version of `lrr26_sharpened_mlkem_key_recovery` that additionally exposes the
proved finite `Crypto.Prog.Uses` certificate (`time`, `qubits`, `space`, `queries := 0`) for the
same closed, unconditional `Minimal.QuantumProgram`. -/
public theorem lrr26_sharpened_mlkem_key_recovery_with_uses :
    ∃ (program : Minimal.QuantumProgram) (c : ℕ),
      ∀ p ∈ Minimal.MLKEMLike.parameterSets,
        ∀ n ≥ 2 ^ 8, n.isPowerOfTwo →
          ∀ q ∈ Set.Icc (13 * n) (2 ^ n), q.Prime →
            program.Uses (Minimal.MLKEMLike.keyRecovery p n q).ar.withCoin [n, p.rank]
              { time := 2 ^ (c * n.log2 ^ 2), qubits := 2 ^ (c * n.log2 ^ 2),
                space := 2 ^ (c * n.log2 ^ 2), queries := 0 } Option.isSome ∧
            program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery p n q)
              (told := [n, p.rank]) (time := 2 ^ (c * n.log2 ^ 2))
              (fraction := 2 ^ (-(n : ℝ) / 2 ^ 6)) := by
  obtain ⟨stop, _, hbudgeted⟩ := exists_budgeted
  have pos : 1 ≤ 25 := by decide
  obtain ⟨P, c, first, second, third⟩ := exists_runsTwice hbudgeted.certifies (r₁ := 2) (r₂ := 3) (r₃ := 4) pos
    ((oracular_keyText512Ball pos).withoutFirstRow pos)
    ((oracular_keyText' (k := 3) (η₁ := 2) (γ₀ := 105 / 100) (ε := 3 / 10)
      (fun _ hq => numbers_768_256 hq) pos).withoutFirstRow pos)
    ((oracular_keyText' (k := 4) (η₁ := 2) (γ₀ := 105 / 100) (ε := 11 / 40)
      (fun _ hq => numbers_1024_256 hq) pos).withoutFirstRow pos)
    (by decide) (by decide) (by decide)
  have runs_512 : RunsTwice stop P c 2 ((2 + 1) ^ 2) (withoutFirstRow keyText512Ball) :=
    first.mono (by decide)
  have runs_768 : RunsTwice stop P c 3 ((3 + 1) ^ 2)
      (withoutFirstRow (keyText 3 2 (105 / 100) (3 / 10))) :=
    second.mono (by decide)
  have runs_1024 : RunsTwice stop P c 4 ((4 + 1) ^ 2)
      (withoutFirstRow (keyText 4 2 (105 / 100) (11 / 40))) :=
    third
  have uses_of_conducts : ∀ {r a : ℕ} {t : List Bool → Alg runSig (List Bool)} {N : ℕ},
      1 ≤ a → Conducts P [2 ^ a, r] N t → N ≤ 2 ^ (c * a ^ 2) →
      P.long.withCoin.Uses Crypto.Arity.empty.withCoin [2 ^ a, r]
        { time := 2 ^ (c * a ^ 2), qubits := 2 ^ (c * a ^ 2),
          space := 2 ^ (c * a ^ 2), queries := 0 } Option.isSome := by
    intro r a t N _ hcond hNT
    have hbase := (hcond.halts hNT).uses_withCoin_qubits hNT Option.isSome
    refine ⟨hbase.qubits, fun O R input res hres => ?_⟩
    obtain ⟨hhalt, hcost, -, hdepth, -⟩ := hbase.halts O R input res hres
    refine ⟨hhalt, hcost, ?_, hdepth, ?_⟩
    · exact Nat.cast_le.2 ((Crypto.Prog.space_le_cost _ _ _ _ _ res hres).trans hcost)
    · have hzero : (∑ o : Crypto.Adjoin Empty ⊕ Empty with
          Option.isSome (o.elim id Crypto.Arity.empty.withCoin.emb), res.calls o) = 0 := by
        refine Finset.sum_eq_zero fun o ho => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
        rcases o with (⟨⟩ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩
        simp at ho
      simp [hzero]
  refine ⟨P.long.withCoin, c, ?_⟩
  intro p hp n hn hpow q hq prime
  unfold Nat.isPowerOfTwo at hpow
  obtain ⟨a, rfl⟩ := hpow
  have ha : 8 ≤ a := (Nat.pow_le_pow_iff_right one_lt_two).1 hn
  obtain ⟨low, high⟩ := hq
  have : NeZero q := ⟨prime.ne_zero⟩
  have hlog2_eq : (2 ^ a).log2 = a := Nat.log2_two_pow
  rw [hlog2_eq]
  simp only [parameterSets, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · obtain ⟨N, hcond, hle⟩ := runs_512.conducts a
    refine ⟨uses_of_conducts (by omega) hcond (hle (by omega)), ?_⟩
    obtain ⟨input, output⟩ := room_le (D := 2) (m := 2) (R := 2) (n := 2 ^ a) (κ := 2 ^ a)
      (le_of_eq_of_le (by ring) (runs_512.room a))
    have num := numbers_512_256 prime.two_le
    have lt : 3 < q := by
      have : 256 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha; omega
    have hpow64 : (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 6) = (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / (64 : ℕ)) := by
      norm_num
    rw [hpow64]
    refine forAllButFraction_of_pow_le (le_refl (64 : ℝ))
      (count_le_512_256 ha prime low (log2_le high)
        (draws_key' (p := ⟨2, 3, 2, 10, 4⟩) (n := 2 ^ a) (q := q))
        (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
        (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
        fun key contains uniq hball => ?_)
    rw [successProb_winScore P.long _ _ key (win := fun key y => ∀ i j, read (2 ^ a) y i j = key.s i j)]
    refine le_trans (by norm_num) (runs_512.output hbudgeted.certifies (by omega) output ?_)
    rintro _ ⟨l, out, rfl⟩ i j
    have fits : Fits (2 ^ a) q := fits_of_le NeZero.one_le high
    have secret : CoefLe 3 (KEM.rows (polys key.s)) := by
      rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
    have error : CoefLe 3 (KEM.rows (polys key.e)) := by
      rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
    have hsure :
        (keyText512Ball a (2 ^ a)
          (inputBits (P.words [2 ^ a, 2]) key.instanceWord.words)).Sure filtAns fun l' =>
          MatrixInMemory.mat (κ := 2 ^ a) (r := 2) (c := 2 ^ a) (word _ (l'.drop (64 * 2 ^ a * 2 ^ a))) =
            .of key.s := by
      rw [keyText512Ball, onInstance_words key.instanceWord input (key.mat_modulus high) num.two_le,
        key.matOfRows_instanceWord high, key.modQ_t high]
      refine (listPick_solution num num.two_le contains ⟨secret, error, hball⟩).mono ?_
      rintro _ ⟨⟨s, e⟩, solves, hok, rfl⟩
      obtain ⟨rfl, rfl⟩ := uniq s e solves hok
      have short {x : ℤ} (hx : |x| ≤ 3) : |x| < 2 ^ (64 * 2 ^ a - 1) :=
        hx.trans_lt (by exact_mod_cast lt.trans fits.lt)
      have hdrop := mat_drop_keyBits (d := 2) (m := 2) (n := 2 ^ a) (κ := 2 ^ a)
        (x := MLWE.rowsOf (polys key.s, polys key.e)) fits.pos
        (fun i j => short (secret i j)) fun i j => short (error i j)
      exact hdrop.trans (congrArg Matrix.of (KEM.rows_polys key.s))
    rw [read_eq, hsure l out, Matrix.of_apply]
  · obtain ⟨N, hcond, hle⟩ := runs_768.conducts a
    refine ⟨uses_of_conducts (by omega) hcond (hle (by omega)), ?_⟩
    obtain ⟨input, output⟩ := room_le (D := 3) (m := 3) (R := 3) (n := 2 ^ a) (κ := 2 ^ a)
      (le_of_eq_of_le (by ring) (runs_768.room a))
    have num := numbers_768_256 prime.two_le
    have lt : 2 < q := by
      have : 256 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha; omega
    have hpow64 : (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 6) = (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / (64 : ℕ)) := by
      norm_num
    rw [hpow64]
    refine forAllButFraction_of_pow_le (le_refl (64 : ℝ))
      (count_le_768_256 ha prime low (log2_le high)
        (draws_key' (p := ⟨3, 2, 2, 10, 4⟩) (n := 2 ^ a) (q := q))
        (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
        (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
        fun key contains uniq => ?_)
    rw [successProb_winScore P.long _ _ key (win := fun key y => ∀ i j, read (2 ^ a) y i j = key.s i j)]
    refine le_trans (by norm_num) (runs_768.output hbudgeted.certifies (by omega) output ?_)
    rintro _ ⟨l, out, rfl⟩ i j
    have fits : Fits (2 ^ a) q := fits_of_le NeZero.one_le high
    have secret : CoefLe 2 (KEM.rows (polys key.s)) := by
      rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
    have error : CoefLe 2 (KEM.rows (polys key.e)) := by
      rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
    have hsure :
        (keyText 3 2 (105 / 100) (3 / 10) a (2 ^ a)
          (inputBits (P.words [2 ^ a, 3]) key.instanceWord.words)).Sure filtAns fun l' =>
          MatrixInMemory.mat (κ := 2 ^ a) (r := 3) (c := 2 ^ a) (word _ (l'.drop (64 * 2 ^ a * 2 ^ a))) =
            .of key.s := by
      rw [MLKEMLike.keyText, onInstance_words key.instanceWord input (key.mat_modulus high) num.two_le,
        key.matOfRows_instanceWord high, key.modQ_t high]
      refine (listPick_solution num num.two_le contains ⟨secret, error⟩).mono ?_
      rintro _ ⟨⟨s, e⟩, solves, ⟨hs, he⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := uniq s e solves hs he
      have short {x : ℤ} (hx : |x| ≤ 2) : |x| < 2 ^ (64 * 2 ^ a - 1) :=
        hx.trans_lt (by exact_mod_cast lt.trans fits.lt)
      have hdrop := mat_drop_keyBits (d := 3) (m := 3) (n := 2 ^ a) (κ := 2 ^ a)
        (x := MLWE.rowsOf (polys key.s, polys key.e)) fits.pos
        (fun i j => short (secret i j)) fun i j => short (error i j)
      exact hdrop.trans (congrArg Matrix.of (KEM.rows_polys key.s))
    rw [read_eq, hsure l out, Matrix.of_apply]
  · obtain ⟨N, hcond, hle⟩ := runs_1024.conducts a
    refine ⟨uses_of_conducts (by omega) hcond (hle (by omega)), ?_⟩
    obtain ⟨input, output⟩ := room_le (D := 4) (m := 4) (R := 4) (n := 2 ^ a) (κ := 2 ^ a)
      (le_of_eq_of_le (by ring) (runs_1024.room a))
    have num := numbers_1024_256 prime.two_le
    have lt : 2 < q := by
      have : 256 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha; omega
    have hpow64 : (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 6) = (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / (64 : ℕ)) := by
      norm_num
    rw [hpow64]
    refine forAllButFraction_of_pow_le (le_refl (64 : ℝ))
      (count_le_1024_256 ha prime low (log2_le high)
        (draws_key' (p := ⟨4, 2, 2, 11, 5⟩) (n := 2 ^ a) (q := q))
        (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
        (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
        fun key contains uniq => ?_)
    rw [successProb_winScore P.long _ _ key (win := fun key y => ∀ i j, read (2 ^ a) y i j = key.s i j)]
    refine le_trans (by norm_num) (runs_1024.output hbudgeted.certifies (by omega) output ?_)
    rintro _ ⟨l, out, rfl⟩ i j
    have fits : Fits (2 ^ a) q := fits_of_le NeZero.one_le high
    have secret : CoefLe 2 (KEM.rows (polys key.s)) := by
      rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
    have error : CoefLe 2 (KEM.rows (polys key.e)) := by
      rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
    have hsure :
        (keyText 4 2 (105 / 100) (11 / 40) a (2 ^ a)
          (inputBits (P.words [2 ^ a, 4]) key.instanceWord.words)).Sure filtAns fun l' =>
          MatrixInMemory.mat (κ := 2 ^ a) (r := 4) (c := 2 ^ a) (word _ (l'.drop (64 * 2 ^ a * 2 ^ a))) =
            .of key.s := by
      rw [MLKEMLike.keyText, onInstance_words key.instanceWord input (key.mat_modulus high) num.two_le,
        key.matOfRows_instanceWord high, key.modQ_t high]
      refine (listPick_solution num num.two_le contains ⟨secret, error⟩).mono ?_
      rintro _ ⟨⟨s, e⟩, solves, ⟨hs, he⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := uniq s e solves hs he
      have short {x : ℤ} (hx : |x| ≤ 2) : |x| < 2 ^ (64 * 2 ^ a - 1) :=
        hx.trans_lt (by exact_mod_cast lt.trans fits.lt)
      have hdrop := mat_drop_keyBits (d := 4) (m := 4) (n := 2 ^ a) (κ := 2 ^ a)
        (x := MLWE.rowsOf (polys key.s, polys key.e)) fits.pos
        (fun i j => short (secret i j)) fun i j => short (error i j)
      exact hdrop.trans (congrArg Matrix.of (KEM.rows_polys key.s))
    rw [read_eq, hsure l out, Matrix.of_apply]

/-- Bad-key fraction bound (`≤ 1/16`) at literal NIST `ML-KEM-512`, `n = 256, q = 3329`:
on all but at most `1/16` of `key : KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329`, `MLWE.listDecode`
deterministically (`Sure filtAns`) returns a list containing `(polys key.s, polys key.e)`. -/
public theorem mlkem3329_bad_key_fraction_512 :
    haveI : NeZero 3329 := ⟨by decide⟩
    ForAllButFraction (1 / 16 : ℝ) fun key : KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329 =>
      let A := matrixOf key.A
      let s := polys key.s
      let e := polys key.e
      (MLWE.listDecode A (MLWE.sample A s e) 1 (105 / 100) (12 / 25)).Sure filtAns
        (MLWE.Contains (105 / 100 : ℚ) (s, e)) := by
  classical
  have prime : Nat.Prime 3329 := by norm_num
  have : NeZero 3329 := ⟨prime.ne_zero⟩
  have low : 13 * 2 ^ 8 ≤ 3329 := by norm_num
  have high : 3329 ≤ 2 ^ (2 ^ 8) := by
    calc (3329 : ℕ) ≤ 2 ^ 12 := by norm_num
      _ ≤ 2 ^ (2 ^ 8) := Nat.pow_le_pow_right two_pos (by norm_num)
  have h16 : (1 / 16 : ℝ) = (2 : ℝ) ^ (-((2 ^ 8 : ℕ) : ℝ) / (64 : ℕ)) := by norm_num
  rw [h16]
  refine forAllButFraction_of_pow_le (le_refl (64 : ℝ))
    (count_le_512_256 (a := 8) (q := 3329) le_rfl prime low (log2_le high)
      (draws_key' (p := ⟨2, 3, 2, 10, 4⟩) (n := 2 ^ 8) (q := 3329))
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
      fun _ contains _ _ => contains)

/-- Bad-key fraction bound (`≤ 1/16`) at literal NIST `ML-KEM-768`, `n = 256, q = 3329`:
on all but at most `1/16` of `key : KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329`, `MLWE.listDecode`
deterministically (`Sure filtAns`) returns a list containing `(polys key.s, polys key.e)`. -/
public theorem mlkem3329_bad_key_fraction_768 :
    haveI : NeZero 3329 := ⟨by decide⟩
    ForAllButFraction (1 / 16 : ℝ) fun key : KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329 =>
      let A := matrixOf key.A
      let s := polys key.s
      let e := polys key.e
      (MLWE.listDecode A (MLWE.sample A s e) 1 (105 / 100) (3 / 10)).Sure filtAns
        (MLWE.Contains (105 / 100 : ℚ) (s, e)) := by
  classical
  have prime : Nat.Prime 3329 := by norm_num
  have : NeZero 3329 := ⟨prime.ne_zero⟩
  have low : 13 * 2 ^ 8 ≤ 3329 := by norm_num
  have high : 3329 ≤ 2 ^ (2 ^ 8) := by
    calc (3329 : ℕ) ≤ 2 ^ 12 := by norm_num
      _ ≤ 2 ^ (2 ^ 8) := Nat.pow_le_pow_right two_pos (by norm_num)
  have h16 : (1 / 16 : ℝ) = (2 : ℝ) ^ (-((2 ^ 8 : ℕ) : ℝ) / (64 : ℕ)) := by norm_num
  rw [h16]
  refine forAllButFraction_of_pow_le (le_refl (64 : ℝ))
    (count_le_768_256 (a := 8) (q := 3329) le_rfl prime low (log2_le high)
      (draws_key' (p := ⟨3, 2, 2, 10, 4⟩) (n := 2 ^ 8) (q := 3329))
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
      fun _ contains _ => contains)

/-- Bad-key fraction bound (`≤ 1/16`) at literal NIST `ML-KEM-1024`, `n = 256, q = 3329`:
on all but at most `1/16` of `key : KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329`, `MLWE.listDecode`
deterministically (`Sure filtAns`) returns a list containing `(polys key.s, polys key.e)`. -/
public theorem mlkem3329_bad_key_fraction_1024 :
    haveI : NeZero 3329 := ⟨by decide⟩
    ForAllButFraction (1 / 16 : ℝ) fun key : KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329 =>
      let A := matrixOf key.A
      let s := polys key.s
      let e := polys key.e
      (MLWE.listDecode A (MLWE.sample A s e) 1 (105 / 100) (11 / 40)).Sure filtAns
        (MLWE.Contains (105 / 100 : ℚ) (s, e)) := by
  classical
  have prime : Nat.Prime 3329 := by norm_num
  have : NeZero 3329 := ⟨prime.ne_zero⟩
  have low : 13 * 2 ^ 8 ≤ 3329 := by norm_num
  have high : 3329 ≤ 2 ^ (2 ^ 8) := by
    calc (3329 : ℕ) ≤ 2 ^ 12 := by norm_num
      _ ≤ 2 ^ (2 ^ 8) := Nat.pow_le_pow_right two_pos (by norm_num)
  have h16 : (1 / 16 : ℝ) = (2 : ℝ) ^ (-((2 ^ 8 : ℕ) : ℝ) / (64 : ℕ)) := by norm_num
  rw [h16]
  refine forAllButFraction_of_pow_le (le_refl (64 : ℝ))
    (count_le_1024_256 (a := 8) (q := 3329) le_rfl prime low (log2_le high)
      (draws_key' (p := ⟨4, 2, 2, 11, 5⟩) (n := 2 ^ 8) (q := 3329))
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
      fun _ contains _ => contains)

end QL.MLKEMn256
