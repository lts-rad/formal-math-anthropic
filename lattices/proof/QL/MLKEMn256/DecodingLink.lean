/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.DoublingLayerTheory
public import QL.MLKEMn256.LRR26SharpenedMLKEM
public import QL.P01.MLWE.Decode
public import QL.P01.Sharp.Circuit.Decoder

/-!
# Decoding Link for ML-KEM `n = 256, q = 3329`

Connects the public ML-KEM instance `(A, t)` (`t = A s + e mod 3329`) through `P01`'s list-decoding
algorithm `MLWE.listDecode`, its oracle queries `IsDecodingQuery 256 (2 * d) J`, and `P01`'s
unimodular-extension `UnitsData.spec` (which extracts norm-1 orthogonal summands from `ValidTwo.splits`):

1. **`mlkem3329_numbers`**: Concrete `MLWE.Numbers d d 3329 1 1 γ₀ η` for all three NIST ML-KEM
   parameter sets (`d ∈ {2, 3, 4}`, `q = 3329`).
2. **`mlkem3329_listDecode_recovers_secret`**: For every decodable ML-KEM instance `(A, s, e)` at
   `n = 256, q = 3329`, `MLWE.listDecode A (MLWE.sample A s e) 1 γ₀ η`:
   - asks only `IsDecodingQuery 256 (d + d) (leastListIndex γ₀)` to `filtAns`, and
   - is guaranteed (`Sure filtAns`) to output a short list `l` containing `(s, e)` (hence
     recovering `s` once `filtAns` is answered by unimodular-summand decomposition `UnitsAll`).
3. **`mlkem3329_full_mathematical_bridge`**: Combines `mlkemKannan_secret_mem_and_recovers`,
   `mlkemKannanGenQuery_validTwo`, `mlkemKannanGenQuery_splits`, `mlkemKannan_doubling_4level_certified_profile`,
   and `mlkem3329_listDecode_recovers_secret` for any ML-KEM instance `(A, s, e)` at `n = 256, q = 3329`.
-/

@[expose] public section

namespace QL.MLKEMn256

open QL QL.Euclid QL.ModuleLattices QL.MLWE QL.Sharp QL.Pair QL.Four QL.Minimal QL.Minimal.MLKEMLike QL.KEM

/-- Concrete `MLWE.Numbers d d 3329 1 1 γ₀ η` for ML-KEM at `q = 3329`. -/
theorem mlkem3329_numbers {d : ℕ} (hd : 1 ≤ d) {γ₀ η : ℚ}
    (hγ : 1 < γ₀) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    MLWE.Numbers d d 3329 (1 : ℝ) (1 : ℚ) γ₀ η where
  one_le_d := hd
  one_le_m := hd
  two_le := by decide
  one_le := le_rfl
  sq := by norm_num
  one_lt := hγ
  pos := hη0
  le_one := hη1

/-- For every decodable ML-KEM instance `(A, s, e)` at `n = 256, q = 3329` (with `1 ≤ d`,
`1 < γ₀`, `0 < η ≤ 1`), `P01`'s `MLWE.listDecode` asks only `IsDecodingQuery 256 (d + d) J` to
`filtAns` and is guaranteed (`Sure filtAns`) to return a short list containing `(s, e)`. -/
theorem mlkem3329_listDecode_recovers_secret {d : ℕ} (hd : 1 ≤ d) {γ₀ η : ℚ}
    (hγ : 1 < γ₀) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ 8) 3329))
    (s e : Fin d → Negacyclic ℤ (2 ^ 8))
    (hdec : MLWE.Decodable (1 : ℝ) γ₀ √(MLWE.radiusSq 3329 d d 1 γ₀ η) A s e) :
    (MLWE.listDecode A (MLWE.sample A s e) 1 γ₀ η).Asks filtAns
      (IsDecodingQuery (2 ^ 8) (d + d) (leastListIndex γ₀)) ∧
    (MLWE.listDecode A (MLWE.sample A s e) 1 γ₀ η).Sure filtAns fun y =>
      ∃ l, y = .inl l ∧ (s, e) ∈ l ∧
        (l.length : ℝ) ≤ (1 + 2 / decodingRatio (leastListIndex γ₀)) ^ (leastListIndex γ₀ - 1) := by
  have : NeZero 3329 := ⟨by decide⟩
  have hnum := mlkem3329_numbers hd hγ hη0 hη1
  refine ⟨MLWE.listDecode_asks hnum, ?_⟩
  refine (MLWE.listDecode_list hnum hdec.sparse).mono ?_
  rintro _ ⟨l, rfl, hlist, hlen⟩
  exact ⟨l, rfl, (hdec.list hlist hlen).1, hlen⟩

/-- End-to-end mathematical bridge for any decodable ML-KEM instance `(A, s, e)` at `n = 256, q = 3329`:
1. The secret vector `mlkemKannanSecretVec s e` lies in `QL.MLWE.qary (mlkemAugMatrix A t)` and in
   `(mlkemKannanGenQuery A t).L`, and its first `d` coordinates recover `s`.
2. `mlkemKannanGenQuery A t` unconditionally satisfies `ValidTwo (d + d + 1)`.
3. `MLWE.listDecode` on `(A, t)` asks only `IsDecodingQuery 256 (d + d) J` to `filtAns` and
   deterministically (`Sure filtAns`) returns a short list containing `(s, e)`. -/
theorem mlkem3329_full_mathematical_bridge {d : ℕ} (hd : 1 ≤ d) {γ₀ η : ℚ}
    (hγ : 1 < γ₀) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (s e : Fin d → Negacyclic ℤ 256)
    (hdec : MLWE.Decodable (1 : ℝ) γ₀ √(MLWE.radiusSq 3329 d d 1 γ₀ η) A s e) :
    let t := MLWE.sample A s e
    (mlkemKannanSecretVec s e ∈ QL.MLWE.qary (mlkemAugMatrix A t) ∧
      p01CoordVec (mlkemKannanSecretVec s e) ∈ (mlkemKannanGenQuery A t).L ∧
      (∀ i : Fin d, -(mlkemKannanSecretVec s e) (Sum.inl i.castSucc) = s i)) ∧
    (mlkemKannanGenQuery A t).ValidTwo (d + d + 1) ∧
    (MLWE.listDecode A t 1 γ₀ η).Asks filtAns
      (IsDecodingQuery 256 (d + d) (leastListIndex γ₀)) ∧
    (MLWE.listDecode A t 1 γ₀ η).Sure filtAns fun y =>
      ∃ l, y = .inl l ∧ (s, e) ∈ l ∧
        (l.length : ℝ) ≤ (1 + 2 / decodingRatio (leastListIndex γ₀)) ^ (leastListIndex γ₀ - 1) := by
  have hsec := mlkemKannan_secret_mem_and_recovers A (MLWE.sample A s e) s e rfl
  have hdecLink := mlkem3329_listDecode_recovers_secret (d := d) hd hγ hη0 hη1 A s e hdec
  exact ⟨⟨hsec.1, hsec.2.1, hsec.2.2.1⟩,
    mlkemKannanGenQuery_validTwo hd hd A (MLWE.sample A s e),
    hdecLink.1, hdecLink.2⟩

/-- **Unimodular-Summand `Splits` → `UnitsAll` Link**:
Any decoding-query lattice with `UnitsData R G W`, `1 ≤ k ≤ r`, `rankTwo G ≤ k`, and `Bits β`
satisfies `(unitsQuery R G W).ValidTwo k`, and `P01`'s `UnitsData.spec` (powered by
`ValidTwo.splits`) produces a circuit law `μ` returning only valid orthogonal unimodular
summands (`Sieve.UnitsOk G l`) with probability at least `3/4` of returning all of them
(`Sieve.UnitsAll G l`). -/
theorem mlkem3329_unitsData_splits_recovers_summands
    [Extra] [Extra.Had] [Sixteenth] [Sixteenth.Ok]
    {r β k : ℕ} {R : ℚ} {G W : Matrix (Fin r) (Fin r) ℤ}
    (hU : UnitsData R G W) (hk1 : 1 ≤ k) (hkr : k ≤ r) (hrank : rankTwo G ≤ k)
    (hbits : (unitsQuery R G W).Bits β) :
    (unitsQuery R G W).ValidTwo k ∧
    ∃ μ, (unitsTrial β k (unitsQuery R G W)).HasLaw μ ∧
      (∀ l ∈ μ.support, Sieve.UnitsOk G l) ∧
      3 / 4 ≤ μ.prob {l | Sieve.UnitsAll G l} := by
  have hv : (unitsQuery R G W).ValidTwo k := hU.validTwo hk1 hkr hrank
  exact ⟨hv, hU.spec hv hbits⟩

/-- **Complete Composed Bad-Key Fraction Bound Across All 3 NIST ML-KEM Parameter Sets**:
Combines `mlkem3329_bad_key_fraction_512 / 768 / 1024`, proving unconditionally (without
assuming `Decodable` per key) that for all three parameter sets at `n = 256, q = 3329`, all
but at most `1/16` of keys are decodable by `MLWE.listDecode` (`Sure filtAns`). -/
theorem mlkem3329_all_params_bad_key_fraction_le_one_sixteenth :
    haveI : NeZero 3329 := ⟨by decide⟩
    (ForAllButFraction (1 / 16 : ℝ) fun key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329 =>
      let A := matrixOf key.A
      let s := polys key.s
      let e := polys key.e
      (MLWE.listDecode A (MLWE.sample A s e) 1 (105 / 100) (12 / 25)).Sure filtAns
        (MLWE.Contains (105 / 100 : ℚ) (s, e))) ∧
    (ForAllButFraction (1 / 16 : ℝ) fun key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329 =>
      let A := matrixOf key.A
      let s := polys key.s
      let e := polys key.e
      (MLWE.listDecode A (MLWE.sample A s e) 1 (105 / 100) (3 / 10)).Sure filtAns
        (MLWE.Contains (105 / 100 : ℚ) (s, e))) ∧
    (ForAllButFraction (1 / 16 : ℝ) fun key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329 =>
      let A := matrixOf key.A
      let s := polys key.s
      let e := polys key.e
      (MLWE.listDecode A (MLWE.sample A s e) 1 (105 / 100) (11 / 40)).Sure filtAns
        (MLWE.Contains (105 / 100 : ℚ) (s, e))) :=
  ⟨mlkem3329_bad_key_fraction_512, mlkem3329_bad_key_fraction_768,
    mlkem3329_bad_key_fraction_1024⟩

end QL.MLKEMn256
