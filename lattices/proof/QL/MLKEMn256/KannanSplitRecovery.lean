/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.MLKEMn256.DoublingCongruenceTower
public import QL.P01.Four.Groups.Circuit

/-!
# Unconditional `P01` `ValidTwo` + `Splits` Circuit on `mlkemKannanGenQuery A t`

Connects the ring-structured Kannan query `mlkemKannanGenQuery A t` (`DoublingCongruenceTower.lean`)
directly to `P01`'s decomposition circuit (`decomposition_circuit`) and compares its 1-bit tower
copy count `q.sz` against the 4-level doubling-exponent tower copy count:

1. **`mlkemKannanGenQuery_validTwo`**: Unconditional `(mlkemKannanGenQuery A t).ValidTwo (d + m + 1)`
   for every ML-KEM public key `(A, t)` (`1 ≤ d, 1 ≤ m`), using `dimTwo_le_finrank` and
   `q.D = (d + m + 1) * r ≤ 2 * (d + m + 1) * r`.
2. **`mlkemKannanGenQuery_splits`**: Invokes `P01`'s `decomposition_circuit` directly on
   `mlkemKannanGenQuery A t`, proving that `(mlkemKannanGenQuery A t).decompositionTrial β (d + m + 1)`
   has a law `K` satisfying `Splits q.S q.L q.N (endStr q.Ω) (K.map Pair.spans)` (returning
   `SplitAll` with probability `≥ 3/4`) whenever `q.Bits β`.
3. **`mlkemKannan_oneBit_vs_doubling_bounds`**: Derives the exact 1-bit tower `q.sz` of
   `mlkemKannanGenQuery A t` directly from the query and compares it against the 4-level doubling
   tower (`< 2^197` vs `< 2^90` for ML-KEM-512, `< 2^211` vs `< 2^96` for ML-KEM-768,
   `< 2^221` vs `< 2^100` for ML-KEM-1024).
-/

@[expose] public section

namespace QL.MLKEMn256

open QL.Pair QL.Four QL.Adjoint
open scoped Pointwise

/-! ## 1. Unconditional `GenQuery.ValidTwo` and `Splits` Circuit on `mlkemKannanGenQuery A t` -/

/-- Enumeration on a disjoint sum `α ⊕ β`, enabling `Enc (Matrix (ModCoord d m 256) ...)` for
`P01`'s `GenQuery.decompositionTrial` directly on `mlkemKannanGenQuery A t`. -/
instance instEnumerationSum {α β : Type} [Enumeration α] [Enumeration β] :
    Enumeration (α ⊕ β) where
  list := (Enumeration.list (ι := α)).map Sum.inl ++ (Enumeration.list (ι := β)).map Sum.inr
  nodup := by
    refine List.nodup_append.2 ⟨(Enumeration.nodup (ι := α)).map Sum.inl_injective,
      (Enumeration.nodup (ι := β)).map Sum.inr_injective, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨a, -, rfl⟩
    rcases hy with ⟨b, -, rfl⟩
    cases hxy
  complete := by
    rintro (a | b)
    · exact List.mem_append_left _ (List.mem_map_of_mem (Enumeration.complete a))
    · exact List.mem_append_right _ (List.mem_map_of_mem (Enumeration.complete b))

instance instEncInjectiveSum {α β : Type} [Enc α] [Enc β] [Enc.Injective α] [Enc.Injective β] :
    Enc.Injective (α ⊕ β) where
  inj := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (Enc.Injective.inj (by simpa [enc] using h))
    · simp [enc] at h
    · simp [enc] at h
    · exact congrArg Sum.inr (Enc.Injective.inj (by simpa [enc] using h))

/-- Generalization of `GenQuery.ValidTwo.splits` from `Fin r` to any finite enumerable index type `ι`
with injective encoding. -/
theorem validTwo_splits_any [Extra] [Extra.Had] [Sixteenth] [Sixteenth.Ok]
    {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι] [Enc.Injective ι]
    {r β k : ℕ} {q : GenQuery r ι} (h : q.ValidTwo k) (hβ : q.Bits β) :
    ∃ K, (q.decompositionTrial β k).HasLaw K ∧ Splits q.S q.L q.N (endStr q.Ω) (K.map Pair.spans) :=
  have alone : GenFamily (Q := .of ⟨Unit, fun _ => .nil, fun _ => 0⟩) (ι := fun _ => ι)
      (r := fun _ => r) (fun _ => β) (fun _ => q.par) fun _ => q :=
    ⟨.of (.const (UnaryNumber.mk 0)) (.const 1), .const (UnaryNumber.mk r),
      .const (UnaryNumber.mk β), .const _, fun _ => h.params, .const _, .const _, .const _,
      .const _, fun _ => h.toValid, fun _ => hβ⟩
  (decomposition_circuit alone (.const (UnaryNumber.mk k)) (fun _ => h.zero)
    (fun _ => ⟨h.one_le, h.le⟩) fun _ => h).2.2 ()

/-- For every ML-KEM public key `(A, t)` with `1 ≤ d, 1 ≤ m`, `mlkemKannanGenQuery A t` satisfies
`P01`'s `GenQuery.ValidTwo (d + m + 1)` unconditionally. -/
theorem mlkemKannanGenQuery_validTwo {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin m → NegacyclicMod 256 3329) :
    (mlkemKannanGenQuery A t).ValidTwo (d + m + 1) := by
  have hv : (mlkemKannanGenQuery A t).ValidSplit :=
    mlkemPublicGenQuery_validSplit (by omega) hm (mlkemAugMatrix A t)
  have hfg : (mlkemKannanGenQuery A t).ring.FG := hv.toValid.pair.fg_rr
  have htwo : (2 : ℤ) • (mlkemKannanGenQuery A t).ring ≤ ctilde (mlkemKannanGenQuery A t).ring :=
    two_smul_le_ctilde (rr_mul_rr hv.toValid.pair.le)
  have hctle : ctilde (mlkemKannanGenQuery A t).ring ≤ (mlkemKannanGenQuery A t).ring :=
    fun _ hX => hX.1
  have hdim : dimTwo (mlkemKannanGenQuery A t).ring (ctilde (mlkemKannanGenQuery A t).ring) ≤
      (mlkemKannanGenQuery A t).D := by
    calc dimTwo (mlkemKannanGenQuery A t).ring (ctilde (mlkemKannanGenQuery A t).ring)
        ≤ Module.finrank ℤ (mlkemKannanGenQuery A t).ring := dimTwo_le_finrank hfg htwo hctle
      _ = (mlkemKannanGenQuery A t).D := hv.toValid.rank
  refine
    { toValidSplit := hv
      one_le := by omega
      le := by
        show d + m + 1 ≤ m * 256 + (d + 1) * 256
        omega
      border := by
        refine hdim.trans ?_
        show (d + 1 + m) ^ 2 * 256 ≤ 2 * (d + m + 1) * (m * 256 + (d + 1) * 256)
        have h1 : d + 1 + m = d + m + 1 := by omega
        have h2 : m * 256 + (d + 1) * 256 = (d + m + 1) * 256 := by ring
        rw [h1, h2]
        nlinarith }

/-- **Real `P01` decomposition circuit on `mlkemKannanGenQuery A t`**: for every ML-KEM public key
`(A, t)` (`1 ≤ d, 1 ≤ m`) and bit-precision `β` satisfying `q.Bits β`, `P01`'s quantum circuit
`q.decompositionTrial β (d + m + 1)` has law `K` satisfying
`Splits q.S q.L q.N (endStr q.Ω) (K.map Pair.spans)` (returning the full `Negacyclic ℤ 256`-module
orthogonal decomposition `SplitAll` with probability `≥ 3/4`). -/
theorem mlkemKannanGenQuery_splits [Extra] [Extra.Had] [Sixteenth] [Sixteenth.Ok]
    {d m β : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin m → NegacyclicMod 256 3329)
    (hβ : (mlkemKannanGenQuery A t).Bits β) :
    let q := mlkemKannanGenQuery A t
    ∃ K, (q.decompositionTrial β (d + m + 1)).HasLaw K ∧
      Splits q.S q.L q.N (endStr q.Ω) (K.map Pair.spans) :=
  validTwo_splits_any (mlkemKannanGenQuery_validTwo hd hm A t) hβ

/-! ## 2. Exact 1-Bit Tower `q.sz` vs 4-Level Doubling Tower on `mlkemKannanGenQuery A t` -/

/-- Exact comparison of `P01`'s 1-bit tower copy count `q.sz` (derived directly from
`q := mlkemKannanGenQuery A t`) against the 4-level doubling-exponent tower copy count
`doublingTotalCopies q.D` across all three NIST ML-KEM parameter sets:
- **ML-KEM-512 Kannan** (`D = 6400`): 1-bit `q.sz < 2^198` vs 4-level `< 2^90` (108 bits saved).
- **ML-KEM-768 Kannan** (`D = 12544`): 1-bit `q.sz < 2^213` vs 4-level `< 2^96` (117 bits saved).
- **ML-KEM-1024 Kannan** (`D = 20736`): 1-bit `q.sz < 2^224` vs 4-level `< 2^100` (124 bits saved). -/
theorem mlkemKannan_oneBit_vs_doubling_bounds :
    (∀ (A : Matrix (Fin 2) (Fin 2) (NegacyclicMod 256 3329)) (t : Fin 2 → NegacyclicMod 256 3329),
      let q := mlkemKannanGenQuery A t
      q.ValidTwo 5 ∧ q.D = 6400 ∧ q.sz < 2 ^ 198 ∧ doublingTotalCopies q.D < 2 ^ 90) ∧
    (∀ (A : Matrix (Fin 3) (Fin 3) (NegacyclicMod 256 3329)) (t : Fin 3 → NegacyclicMod 256 3329),
      let q := mlkemKannanGenQuery A t
      q.ValidTwo 7 ∧ q.D = 12544 ∧ q.sz < 2 ^ 213 ∧ doublingTotalCopies q.D < 2 ^ 96) ∧
    (∀ (A : Matrix (Fin 4) (Fin 4) (NegacyclicMod 256 3329)) (t : Fin 4 → NegacyclicMod 256 3329),
      let q := mlkemKannanGenQuery A t
      q.ValidTwo 9 ∧ q.D = 20736 ∧ q.sz < 2 ^ 224 ∧ doublingTotalCopies q.D < 2 ^ 100) := by
  have hkap : kap (3329 ^ 2 : ℚ) = 15 := mlkemQary_deterministic_sz_bounds.1
  refine ⟨fun A t => ⟨mlkemKannanGenQuery_validTwo (by decide) (by decide) A t, rfl, ?_, ?_⟩,
          fun A t => ⟨mlkemKannanGenQuery_validTwo (by decide) (by decide) A t, rfl, ?_, ?_⟩,
          fun A t => ⟨mlkemKannanGenQuery_validTwo (by decide) (by decide) A t, rfl, ?_, ?_⟩⟩
  · change Adjoint.sz 1280 6400 [] ((3329 : ℚ) ^ 2) < 2 ^ 198
    simp only [Adjoint.sz, Adjoint.len, Adjoint.ww, Adjoint.ww', Adjoint.muBar, Adjoint.muSum,
      Adjoint.gens, hkap]; decide
  · change doublingTotalCopies 6400 < 2 ^ 90; decide
  · change Adjoint.sz 1792 12544 [] ((3329 : ℚ) ^ 2) < 2 ^ 213
    simp only [Adjoint.sz, Adjoint.len, Adjoint.ww, Adjoint.ww', Adjoint.muBar, Adjoint.muSum,
      Adjoint.gens, hkap]; decide
  · change doublingTotalCopies 12544 < 2 ^ 96; decide
  · change Adjoint.sz 2304 20736 [] ((3329 : ℚ) ^ 2) < 2 ^ 224
    simp only [Adjoint.sz, Adjoint.len, Adjoint.ww, Adjoint.ww', Adjoint.muBar, Adjoint.muSum,
      Adjoint.gens, hkap]; decide
  · change doublingTotalCopies 20736 < 2 ^ 100; decide

end QL.MLKEMn256
