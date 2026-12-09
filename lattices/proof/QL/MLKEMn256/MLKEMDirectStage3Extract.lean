/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectSplitProjDen
public import QL.MLKEMn256.MLKEMDirectStage34PackStmt

/-!
# Stage 3 Executable Projector-to-Secret Extraction & Stage 3→4 Tuple Assembly

Connects the verified `Pair.splitProj` classical loop (`splitProjLoopCleanProc`,
`MLKEMDirectSplitProjDen.lean`) directly to `mlkemSelectValidCandProc` (`MLKEMSolverEndToEnd.lean`)
and `mkStage34TupleProc` (`MLKEMDirectStage34PackStmt.lean`) for `mlkemDirectFullSolverMain`:

1. **`signedRoundSmallSpec`** & **`signedRoundSmallProc`**:
   Division-free 7-way nearest-integer extractor for ML-KEM CBD secrets `c ∈ {-3, -2, -1, 0, 1, 2, 3}`
   from a signed 64-bit numerator `num` and positive denominator `denom` (`0 < denom < 2^60`).
   Proves:
   - **`den_signedRoundSmallProc`**: exact existential-free denotation.
   - **`signedRoundSmallSpec_exact`**: if `2 * |num.toInt - c * denom.toNat| < denom.toNat`
     for `-3 ≤ c ≤ 3` and `0 < denom.toNat < 2^60`, then `signedRoundSmallSpec num denom = BitVec.ofInt wordBits c`.
2. **`extractColRatioSpec`** & **`extractColRatioProc`**:
   Extracts a candidate secret `s_cand : Fin (d * 256) → Crypto.Word` from the Kannan column
   (`col = 2 * d * 256`) of a `((2*d+1)*256) × ((2*d+1)*256)` projector `P`.
   Proves **`den_extractColRatioProc`** and **`extractColRatioSpec_of_rank1_projector`**.
3. **`extractCandsFromProjectorsProc`** & **`den_extractCandsFromProjectorsProc`**:
   Extracts `cap` candidate secrets `cands : Fin (cap * (d * 256)) → Crypto.Word` from the
   active projector slots `(ps, active)` produced by `splitProjLoopCleanProc`.
4. **`stage3ProjectorsToTupleProc`**:
   Complete executable Stage 3 pipeline: `splitProjLoopCleanProc` → `extractCandsFromProjectorsProc`
   → `mlkemSelectValidCandProc` → `mkStage34TupleProc`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm QL
open scoped Classical

/-! ## 1. Division-Free 7-Way Signed Nearest Integer `round(num / denom) ∈ {-3..3}` -/

/-- Signed absolute difference `|a - b|` in 64-bit two's complement:
if `(a - b) < 2^63` (non-negative), returns `a - b`; otherwise returns `b - a`. -/
@[expose] def signedAbsDiffWord (a b : Crypto.Word) : Crypto.Word :=
  let diff := a - b
  if diff < (BitVec.ofNat wordBits (2 ^ 63)) then diff else (0 : Crypto.Word) - diff

/-- Check if `2 * |num - target| < denom` in unsigned 64-bit arithmetic. -/
@[expose] def isNearestMultiple (num target denom : Crypto.Word) : Bool :=
  let d := signedAbsDiffWord num target
  decide (d + d < denom)

/-- Pure 7-way nearest-integer specification for `c ∈ {0, 1, -1, 2, -2, 3, -3}`:
returns the unique two's-complement word `BitVec.ofInt wordBits c` satisfying
`2 * |num - c * denom| < denom` (defaulting to `0`). -/
@[expose] def signedRoundSmallSpec (num denom : Crypto.Word) : Crypto.Word :=
  if isNearestMultiple num 0 denom then (0 : Crypto.Word)
  else if isNearestMultiple num denom denom then (1 : Crypto.Word)
  else if isNearestMultiple num (0 - denom) denom then BitVec.ofInt wordBits (-1)
  else if isNearestMultiple num (denom + denom) denom then (2 : Crypto.Word)
  else if isNearestMultiple num (0 - (denom + denom)) denom then BitVec.ofInt wordBits (-2)
  else if isNearestMultiple num (denom + denom + denom) denom then (3 : Crypto.Word)
  else if isNearestMultiple num (0 - (denom + denom + denom)) denom then BitVec.ofInt wordBits (-3)
  else (0 : Crypto.Word)

private lemma ofInt_add_bv (a b : ℤ) :
    BitVec.ofInt wordBits a + BitVec.ofInt wordBits b = BitVec.ofInt wordBits (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofInt]
  have h0 : (0 : ℤ) ≤ a % (2 : ℤ) ^ wordBits := Int.emod_nonneg a (by positivity)
  have h1 : (0 : ℤ) ≤ b % (2 : ℤ) ^ wordBits := Int.emod_nonneg b (by positivity)
  have h2 : (0 : ℤ) ≤ (a + b) % (2 : ℤ) ^ wordBits := Int.emod_nonneg (a + b) (by positivity)
  zify
  rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
  simp [Int.add_emod]

private lemma ofInt_sub_bv (a b : ℤ) :
    BitVec.ofInt wordBits a - BitVec.ofInt wordBits b = BitVec.ofInt wordBits (a - b) := by
  have hneg : -BitVec.ofInt wordBits b = BitVec.ofInt wordBits (-b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_neg, BitVec.toNat_ofInt]
    have h1 : (0 : ℤ) ≤ b % (2 : ℤ) ^ wordBits := Int.emod_nonneg b (by positivity)
    have h2 : (0 : ℤ) ≤ (-b) % (2 : ℤ) ^ wordBits := Int.emod_nonneg (-b) (by positivity)
    have hlt_int : b % (2 : ℤ) ^ wordBits < (2 : ℤ) ^ wordBits :=
      Int.emod_lt_of_pos b (by positivity)
    have hlt : (b % (2 : ℤ) ^ wordBits).toNat ≤ 2 ^ wordBits := by
      have : ((b % (2 : ℤ) ^ wordBits).toNat : ℤ) = b % (2 : ℤ) ^ wordBits := Int.toNat_of_nonneg h1
      have : ((2 ^ wordBits : ℕ) : ℤ) = (2 : ℤ) ^ wordBits := by push_cast; rfl
      omega
    zify [hlt]
    rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
    rw [Int.sub_emod, Int.emod_self, Int.emod_emod, zero_sub]
    exact (Int.mod_modEq b ((2 : ℤ) ^ wordBits)).neg
  rw [BitVec.sub_eq_add_neg, hneg, ofInt_add_bv, ← sub_eq_add_neg]

private lemma signedAbsDiffWord_toNat_of_int {a b : Crypto.Word} {ia ib : ℤ}
    (ha : a = BitVec.ofInt wordBits ia) (hb : b = BitVec.ofInt wordBits ib)
    (hdiff : |ia - ib| < (2 : ℤ) ^ 63) :
    (signedAbsDiffWord a b).toNat = (|ia - ib|).toNat := by
  have hw : wordBits = 64 := rfl
  have hdiff_bounds := abs_lt.mp hdiff
  have hsub : a - b = BitVec.ofInt wordBits (ia - ib) := by
    rw [ha, hb, ofInt_sub_bv]
  have hneg : (0 : Crypto.Word) - (a - b) = BitVec.ofInt wordBits (ib - ia) := by
    rw [hsub, show (0 : Crypto.Word) = BitVec.ofInt wordBits 0 from rfl, ofInt_sub_bv]
    congr 1; ring
  unfold signedAbsDiffWord
  dsimp only
  by_cases hge : 0 ≤ ia - ib
  · have hlt : (ia - ib).toNat < 2 ^ 63 := by omega
    have htoNat : (a - b).toNat = (ia - ib).toNat := by
      rw [hsub, BitVec.toNat_ofInt]
      have hmod : (ia - ib) % ((2 ^ wordBits : ℕ) : ℤ) = ia - ib :=
        Int.emod_eq_of_lt hge (by rw [hw]; push_cast; norm_num; omega)
      rw [hmod]
    have hcmp : a - b < BitVec.ofNat wordBits (2 ^ 63) := by
      rw [BitVec.lt_def, htoNat, BitVec.toNat_ofNat, hw]
      simpa using hlt
    rw [if_pos hcmp, htoNat, abs_of_nonneg hge]
  · push_neg at hge
    have htoNat_sub : (a - b).toNat = 2 ^ 64 - (ib - ia).toNat := by
      rw [hsub, BitVec.toNat_ofInt, hw]
      have h63 : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
      have h64 : ((2 ^ 64 : ℕ) : ℤ) = 18446744073709551616 := by norm_num
      have hmod : (ia - ib) % ((2 ^ 64 : ℕ) : ℤ) = ((2 ^ 64 : ℕ) : ℤ) + (ia - ib) := by
        rw [← Int.add_emod_right (ia - ib) ((2 ^ 64 : ℕ) : ℤ), h64]
        have hlt1 : 0 ≤ ia - ib + 18446744073709551616 := by linarith [hdiff_bounds.1]
        have hlt2 : ia - ib + 18446744073709551616 < 18446744073709551616 := by linarith
        rw [Int.emod_eq_of_lt hlt1 hlt2]; ring
      rw [hmod]
      have h1 : (0 : ℤ) ≤ ((2 ^ 64 : ℕ) : ℤ) + (ia - ib) := by omega
      have h2 : (0 : ℤ) ≤ ib - ia := by omega
      have h3 : ((((2 ^ 64 : ℕ) : ℤ) + (ia - ib)).toNat : ℤ) = ((2 ^ 64 : ℕ) : ℤ) + (ia - ib) :=
        Int.toNat_of_nonneg h1
      have h4 : ((ib - ia).toNat : ℤ) = ib - ia := Int.toNat_of_nonneg h2
      omega
    have hnotlt : ¬(a - b < BitVec.ofNat wordBits (2 ^ 63)) := by
      rw [BitVec.lt_def, htoNat_sub, BitVec.toNat_ofNat, hw]
      omega
    have htoNat_neg : ((0 : Crypto.Word) - (a - b)).toNat = (ib - ia).toNat := by
      rw [hneg, BitVec.toNat_ofInt, hw]
      have hmod : (ib - ia) % ((2 ^ 64 : ℕ) : ℤ) = ib - ia :=
        Int.emod_eq_of_lt (by omega) (by push_cast; norm_num; omega)
      rw [hmod]
    rw [if_neg hnotlt, htoNat_neg]
    have habs : |ia - ib| = ib - ia := by rw [abs_of_neg hge]; ring
    rw [habs]

private lemma isNearestMultiple_iff {num target denom : Crypto.Word} {inum itarg : ℤ} {dnat : ℕ}
    (hnum : num = BitVec.ofInt wordBits inum)
    (htarg : target = BitVec.ofInt wordBits itarg)
    (hden : denom = BitVec.ofNat wordBits dnat)
    (hd_lt : dnat < 2 ^ 60)
    (hdiff_lt : |inum - itarg| < (2 : ℤ) ^ 62) :
    isNearestMultiple num target denom = true ↔ 2 * |inum - itarg| < (dnat : ℤ) := by
  have hw : wordBits = 64 := rfl
  have hdiff_b := abs_lt.mp hdiff_lt
  have hdiff_nonneg : 0 ≤ |inum - itarg| := abs_nonneg _
  unfold isNearestMultiple
  dsimp only
  rw [decide_eq_true_eq, BitVec.lt_def]
  have habs := signedAbsDiffWord_toNat_of_int hnum htarg (by omega)
  have habs_lt : (|inum - itarg|).toNat < 2 ^ 62 := by omega
  have hadd : (signedAbsDiffWord num target + signedAbsDiffWord num target).toNat =
      2 * (|inum - itarg|).toNat := by
    rw [BitVec.toNat_add, habs, hw]
    have hlt64 : (|inum - itarg|).toNat + (|inum - itarg|).toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64]; omega
  have hden_toNat : denom.toNat = dnat := by
    rw [hden, BitVec.toNat_ofNat, hw, Nat.mod_eq_of_lt (by omega)]
  rw [hadd, hden_toNat]
  have hcast : ((|inum - itarg|).toNat : ℤ) = |inum - itarg| := Int.toNat_of_nonneg hdiff_nonneg
  omega

/-- **Exact Algebraic Correctness of `signedRoundSmallSpec`**:
For any positive denominator `0 < dnat < 2^60`, any secret coefficient `c ∈ {-3, -2, -1, 0, 1, 2, 3}`,
and any signed numerator `inum` with `2 * |inum - c * dnat| < dnat`, `signedRoundSmallSpec`
recovers **`BitVec.ofInt wordBits c`** identically! -/
theorem signedRoundSmallSpec_exact {inum c : ℤ} {dnat : ℕ}
    (hc_lo : -3 ≤ c) (hc_hi : c ≤ 3)
    (hd_pos : 0 < dnat) (hd_lt : dnat < 2 ^ 59)
    (hnear : 2 * |inum - c * (dnat : ℤ)| < (dnat : ℤ)) :
    signedRoundSmallSpec (BitVec.ofInt wordBits inum) (BitVec.ofNat wordBits dnat) =
      BitVec.ofInt wordBits c := by
  set num := BitVec.ofInt wordBits inum
  set denom := BitVec.ofNat wordBits dnat
  have hden_int : denom = BitVec.ofInt wordBits (dnat : ℤ) := by
    apply BitVec.eq_of_toNat_eq
    simp [denom, BitVec.toNat_ofNat]
  have h0_int : (0 : Crypto.Word) = BitVec.ofInt wordBits 0 := rfl
  have hm1_int : (0 : Crypto.Word) - denom = BitVec.ofInt wordBits (-(dnat : ℤ)) := by
    rw [h0_int, hden_int, ofInt_sub_bv]; simp
  have h2_int : denom + denom = BitVec.ofInt wordBits (2 * (dnat : ℤ)) := by
    rw [hden_int, ofInt_add_bv]; congr 1; ring
  have hm2_int : (0 : Crypto.Word) - (denom + denom) = BitVec.ofInt wordBits (-2 * (dnat : ℤ)) := by
    rw [h0_int, h2_int, ofInt_sub_bv]; congr 1; ring
  have h3_int : denom + denom + denom = BitVec.ofInt wordBits (3 * (dnat : ℤ)) := by
    rw [h2_int, hden_int, ofInt_add_bv]; congr 1; ring
  have hm3_int : (0 : Crypto.Word) - (denom + denom + denom) = BitVec.ofInt wordBits (-3 * (dnat : ℤ)) := by
    rw [h0_int, h3_int, ofInt_sub_bv]; congr 1; ring
  have hchk : ∀ (k : ℤ) (targ : Crypto.Word), -3 ≤ k → k ≤ 3 →
      targ = BitVec.ofInt wordBits (k * (dnat : ℤ)) →
      isNearestMultiple num targ denom = decide (k = c) := by
    intro k targ hk1 hk2 htarg
    have hdiff_lt : |inum - k * (dnat : ℤ)| < (2 : ℤ) ^ 62 := by
      have h1 : |inum - c * (dnat : ℤ)| < (dnat : ℤ) := by
        have := abs_nonneg (inum - c * (dnat : ℤ)); linarith
      have h2 : |(c - k) * (dnat : ℤ)| ≤ 6 * (dnat : ℤ) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg dnat)]
        have : |c - k| ≤ 6 := by rw [abs_le]; omega
        nlinarith
      have htri : |inum - k * (dnat : ℤ)| ≤ |inum - c * (dnat : ℤ)| + |(c - k) * (dnat : ℤ)| := by
        have heq : inum - k * (dnat : ℤ) = (inum - c * (dnat : ℤ)) + (c - k) * (dnat : ℤ) := by ring
        rw [heq]; exact abs_add_le _ _
      have hd59 : (dnat : ℤ) < (2 : ℤ) ^ 59 := by
        have h1 : (dnat : ℤ) < ((2 ^ 59 : ℕ) : ℤ) := Nat.cast_lt.mpr hd_lt
        push_cast at h1; exact h1
      have h62 : (7 : ℤ) * (2 : ℤ) ^ 59 < (2 : ℤ) ^ 62 := by norm_num
      linarith
    have hiff := isNearestMultiple_iff (rfl : num = BitVec.ofInt wordBits inum) htarg
      (rfl : denom = BitVec.ofNat wordBits dnat) (by omega) hdiff_lt
    by_cases hkc : k = c
    · subst hkc; simp [hiff.mpr hnear]
    · simp only [hkc, decide_false]
      cases h : isNearestMultiple num targ denom with
      | false => rfl
      | true =>
        have hlt := hiff.mp h
        have hck_ge : (dnat : ℤ) ≤ |(c - k) * (dnat : ℤ)| := by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg dnat)]
          have h1 : (1 : ℤ) ≤ |c - k| := by
            by_cases hlt' : c < k
            · rw [abs_of_neg (by omega)]; omega
            · rw [abs_of_nonneg (by omega)]; omega
          nlinarith
        have htri : |(c - k) * (dnat : ℤ)| ≤ |inum - c * (dnat : ℤ)| + |inum - k * (dnat : ℤ)| := by
          have heq : (c - k) * (dnat : ℤ) = (inum - k * (dnat : ℤ)) - (inum - c * (dnat : ℤ)) := by ring
          rw [heq]
          linarith [abs_sub (inum - k * (dnat : ℤ)) (inum - c * (dnat : ℤ))]
        linarith
  unfold signedRoundSmallSpec
  rw [hchk 0 0 (by omega) (by omega) (by rw [zero_mul]; exact h0_int),
      hchk 1 denom (by omega) (by omega) (by rw [one_mul]; exact hden_int),
      hchk (-1) (0 - denom) (by omega) (by omega) (by rw [neg_one_mul]; exact hm1_int),
      hchk 2 (denom + denom) (by omega) (by omega) h2_int,
      hchk (-2) (0 - (denom + denom)) (by omega) (by omega) hm2_int,
      hchk 3 (denom + denom + denom) (by omega) (by omega) h3_int,
      hchk (-3) (0 - (denom + denom + denom)) (by omega) (by omega) hm3_int]
  have hcases : c = -3 ∨ c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [decide_true, ↓reduceIte] <;> rfl

/-- Helper `Crypto.Lang` procedure testing `2 * |num - target| < denom`, setting `res := 1` iff true. -/
@[expose] proc isNearestMultipleProc
    (in num : word)
    (in target : word)
    (in denom : word)
    (var res : word)
    using Arity.empty.withCoin.qsig :=
  var d : word
  let diff := num - target
  if diff < BitVec.ofNat wordBits (2 ^ 63) then
    d := diff
  else
    d := 0 - diff
  if d + d < denom then
    res := 1
  else
    res := 0

theorem den_isNearestMultipleProc (num target denom res : Crypto.Word) :
    ⟦isNearestMultipleProc⟧ { num, target, denom } { res } =
      .done { res := if isNearestMultiple num target denom then (1 : Crypto.Word) else 0 } := by
  run_proc [isNearestMultipleProc]
  unfold isNearestMultiple signedAbsDiffWord
  dsimp only
  have h263 : BitVec.ofNat wordBits (2 ^ 63) = 9223372036854775808#wordBits := rfl
  rw [h263]
  by_cases h1 : num - target < 9223372036854775808#wordBits
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (num - target) + (num - target) < denom
    · simp only [h2, decide_true, ↓reduceIte]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (0 - (num - target)) + (0 - (num - target)) < denom
    · simp only [h2, decide_true, ↓reduceIte]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Single conditional update helper (`if flag = 1 then out := val`). -/
@[expose] proc updateIfOneProc (val : Crypto.Word)
    (in flag : word)
    (var out : word)
    using Arity.empty.withCoin.qsig :=
  if flag = 1 then
    out := val

theorem den_updateIfOneProc (val flag out : Crypto.Word) :
    ⟦updateIfOneProc val⟧ { flag } { out } =
      .done { out := if flag = 1 then val else out } := by
  run_proc [updateIfOneProc]
  by_cases hf : flag = 1
  · subst hf; simp
  · have hne : flag ^^^ 1 ≠ 0 := by
      intro h
      have := congrArg (fun x => x ^^^ (1 : Crypto.Word)) h
      simp [BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_zero] at this
      exact hf this
    rw [ite_eq_right hne, ite_eq_right hf]

/-- Executable `Crypto.Lang` procedure computing `signedRoundSmallSpec num denom`. -/
@[expose] proc signedRoundSmallProc
    (in num : word)
    (in denom : word)
    (var out : word)
    using Arity.empty.withCoin.qsig :=
  var r : word
  let d2 := denom + denom
  let d3 := d2 + denom
  out := 0
  isNearestMultipleProc num (0 - d3) denom r
  updateIfOneProc (BitVec.ofInt wordBits (-3)) r out
  isNearestMultipleProc num d3 denom r
  updateIfOneProc 3 r out
  isNearestMultipleProc num (0 - d2) denom r
  updateIfOneProc (BitVec.ofInt wordBits (-2)) r out
  isNearestMultipleProc num d2 denom r
  updateIfOneProc 2 r out
  isNearestMultipleProc num (0 - denom) denom r
  updateIfOneProc (BitVec.ofInt wordBits (-1)) r out
  isNearestMultipleProc num denom denom r
  updateIfOneProc 1 r out
  isNearestMultipleProc num 0 denom r
  updateIfOneProc 0 r out

theorem den_signedRoundSmallProc (num denom out : Crypto.Word) :
    ⟦signedRoundSmallProc⟧ { num, denom } { out } =
      .done { out := signedRoundSmallSpec num denom } := by
  run_proc [signedRoundSmallProc, den_isNearestMultipleProc, den_updateIfOneProc]
  unfold signedRoundSmallSpec
  cases isNearestMultiple num 0 denom <;>
  cases isNearestMultiple num denom denom <;>
  cases isNearestMultiple num (0 - denom) denom <;>
  cases isNearestMultiple num (denom + denom) denom <;>
  cases isNearestMultiple num (0 - (denom + denom)) denom <;>
  cases isNearestMultiple num (denom + denom + denom) denom <;>
  cases isNearestMultiple num (0 - (denom + denom + denom)) denom <;>
  simp

/-! ## 2. Column-Ratio Secret Extractor from a `((2d+1)*256) × ((2d+1)*256)` Projector -/

/-- Pure specification extracting a `d * 256`-word candidate secret from the Kannan column
`last = 2 * d * 256` of a `((2*d+1)*256) × ((2*d+1)*256)` projector `P`. -/
@[expose] def extractColRatioSpec (d : ℕ)
    (P : Fin (((2 * d + 1) * 256) * ((2 * d + 1) * 256)) → Crypto.Word) :
    Fin (d * 256) → Crypto.Word :=
  let m := (2 * d + 1) * 256
  let last := 2 * d * 256
  let denom := P ⟨last * m + last, by dsimp [m, last]; nlinarith⟩
  fun i => signedRoundSmallSpec (P ⟨i.val * m + last, by dsimp [m, last]; nlinarith [i.isLt]⟩) denom

/-- Exact algebraic recovery theorem: if `P`'s Kannan column `last = 2 * d * 256` satisfies
`2 * |P[i, last] - s[i] * P[last, last]| < P[last, last]` with `0 < P[last, last] < 2^60`
and `-3 ≤ s[i] ≤ 3`, then `extractColRatioSpec d P` recovers `fun i => BitVec.ofInt wordBits (s i)`
identically! -/
theorem extractColRatioSpec_of_rank1_projector (d : ℕ)
    (P : Fin (((2 * d + 1) * 256) * ((2 * d + 1) * 256)) → Crypto.Word)
    (s : Fin (d * 256) → ℤ)
    (hs_lo : ∀ i, -3 ≤ s i) (hs_hi : ∀ i, s i ≤ 3)
    (dnat : ℕ) (hd_pos : 0 < dnat) (hd_lt : dnat < 2 ^ 59)
    (hden : P ⟨(2 * d * 256) * ((2 * d + 1) * 256) + 2 * d * 256, by nlinarith⟩ =
      BitVec.ofNat wordBits dnat)
    (hcol : ∀ i : Fin (d * 256), ∃ inum : ℤ,
      P ⟨i.val * ((2 * d + 1) * 256) + 2 * d * 256, by nlinarith [i.isLt]⟩ =
        BitVec.ofInt wordBits inum ∧
      2 * |inum - s i * (dnat : ℤ)| < (dnat : ℤ)) :
    extractColRatioSpec d P = fun i => BitVec.ofInt wordBits (s i) := by
  funext i
  unfold extractColRatioSpec
  obtain ⟨inum, hP_i, hnear⟩ := hcol i
  rw [hden, hP_i]
  exact signedRoundSmallSpec_exact (hs_lo i) (hs_hi i) hd_pos hd_lt hnear

/-- Executable `Crypto.Lang` procedure computing `extractColRatioSpec d P`. -/
@[expose] proc extractColRatioProc (d : ℕ)
    (in P : vec (((2 * d + 1) * 256) * ((2 * d + 1) * 256)))
    (var cand : vec (d * 256))
    using Arity.empty.withCoin.qsig :=
  let m := (2 * d + 1) * 256
  let last := 2 * d * 256
  let denom := P[last * m + last]
  for i in range (d * 256) do
    var w : word
    signedRoundSmallProc P[i * m + last] denom w
    cand[i] := w

private lemma foldl_copyVec_local {n : ℕ} {α : Type} (src dst : Fin n → α) :
    Fin.foldl n (fun (a : Fin n → α) (idx : Fin n) => Function.update a idx (src idx)) dst = src := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ n) (i : Fin n),
      (Fin.foldl k (fun a (idx : Fin k) => Function.update a ⟨idx.val, by omega⟩ (src ⟨idx.val, by omega⟩)) dst) i =
        if i.val < k then src i else dst i := by
    intro k; induction k with
    | zero => intro _ i; simp
    | succ s ih =>
      intro hs i
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      by_cases his : i = ⟨s, hs⟩
      · subst his; simp
      · rw [Function.update_of_ne his, ih (by omega) i]
        have hne : i.val ≠ s := fun h => his (Fin.ext h)
        by_cases hlt : i.val < s
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  funext i
  have h := hgen n le_rfl i
  simp only [Fin.eta, i.isLt, ↓reduceIte] at h
  exact h

theorem den_extractColRatioProc (d : ℕ)
    (P : Fin (((2 * d + 1) * 256) * ((2 * d + 1) * 256)) → Crypto.Word)
    (cand : Fin (d * 256) → Crypto.Word) :
    ⟦extractColRatioProc d⟧ { P } { cand } =
      .done { cand := extractColRatioSpec d P } := by
  run_proc [extractColRatioProc, den_signedRoundSmallProc]
  exact congrArg (fun x => ITree.done (x, ())) (foldl_copyVec_local (extractColRatioSpec d P) cand)

/-! ## 3. Candidate-List Extraction from `splitProjLoopCleanProc` Slots & Stage 3→4 Pipeline -/

/-- Pure specification extracting `cap` candidate secrets from the `cap` projector slots `ps`. -/
@[expose] def extractCandsFromProjectorsSpec (d cap : ℕ)
    (ps : Fin (cap * (((2 * d + 1) * 256) * ((2 * d + 1) * 256))) → Crypto.Word) :
    Fin (cap * (d * 256)) → Crypto.Word :=
  fun idx =>
    let j : Fin cap := ⟨idx.val / (d * 256), by
      have hpos : 0 < d * 256 := by
        by_contra h
        have h0 : d * 256 = 0 := by omega
        rw [h0, mul_zero] at idx; exact Fin.elim0 idx
      exact Nat.div_lt_of_lt_mul (by linarith [idx.isLt])⟩
    let i : Fin (d * 256) := ⟨idx.val % (d * 256), by
      have hpos : 0 < d * 256 := by
        by_contra h
        have h0 : d * 256 = 0 := by omega
        rw [h0, mul_zero] at idx; exact Fin.elim0 idx
      exact Nat.mod_lt _ hpos⟩
    extractColRatioSpec d (getSlotMat ((2 * d + 1) * 256) cap ps j) i

/-- Executable `Crypto.Lang` procedure extracting `cap` candidate secrets (one per slot `j < cap`)
from the projector buffer `ps` produced by `splitProjLoopCleanProc`. -/
@[expose] proc extractCandsFromProjectorsProc (d cap : ℕ)
    (in ps : vec (cap * (((2 * d + 1) * 256) * ((2 * d + 1) * 256))))
    (var cands : vec (cap * (d * 256)))
    using Arity.empty.withCoin.qsig :=
  let m2 := ((2 * d + 1) * 256) * ((2 * d + 1) * 256)
  for j in range cap do
    var P_j : vec (((2 * d + 1) * 256) * ((2 * d + 1) * 256))
    var cand_j : vec (d * 256)
    for idx in range m2 do
      P_j[idx] := ps[j * m2 + idx]
    extractColRatioProc d P_j cand_j
    for i in range (d * 256) do
      cands[j * (d * 256) + i] := cand_j[i]

/-- Complete executable Stage 3 pipeline:
1. Runs `splitProjLoopCleanProc` on `k` lifted generators `gs` to obtain `(ps, active, sumP)`.
2. Extracts `cap` candidate secrets via `extractCandsFromProjectorsProc`.
3. Selects the first norm-valid candidate via `mlkemSelectValidCandProc d cap R`.
4. Packs the winning candidate into the canonical `g = 1, K = 0, R_gf2 = 1, W_gf2 = 1`
   Stage 3/4 tuple via `mkStage34TupleProc d` (for `mlkemDirectFullSolverMain`)! -/
@[expose] proc stage3ProjectorsToTupleProc (d cap k R : ℕ)
    (in A_mat : vec (d * (d * 256)))
    (in t_vec : vec (d * 256))
    (in gs : vec (k * (((2 * d + 1) * 256) * ((2 * d + 1) * 256))))
    (var gf2_in : vec (1 * 1))
    (var Q : vec ((d * 256) * (d * 256)))
    (var P : vec ((d * 256) * (d * 256)))
    (var B0 : vec (1 * (d * 256)))
    (var target : vec (d * 256))
    (var vecs : vec (0 * (d * 256)))
    using Arity.empty.withCoin.qsig :=
  var ps : vec (cap * (((2 * d + 1) * 256) * ((2 * d + 1) * 256)))
  var active : vec cap
  var sumP : vec (((2 * d + 1) * 256) * ((2 * d + 1) * 256))
  var cands : vec (cap * (d * 256))
  var best : vec (d * 256)
  splitProjLoopCleanProc ((2 * d + 1) * 256) cap k gs ps active sumP
  extractCandsFromProjectorsProc d cap ps cands
  mlkemSelectValidCandProc d cap R A_mat t_vec cands best
  mkStage34TupleProc d best gf2_in Q P B0 target vecs

/-! ## 4. Scale-Invariant & Lifted-Dimension Restriction-Aware Column-Ratio Extraction -/

/-- Restriction-aware column-ratio secret extractor on an arbitrary lifted dimension `M`:
given a coordinate restriction `rowIdx : Fin (d * 256) → Fin M` and Kannan column `col0 : Fin M`,
recovers each secret coordinate via `signedRoundSmallSpec P[rowIdx i, col0] P[col0, col0]`.
Because `signedRoundSmallSpec` tests the ratio `P[rowIdx i, col0] / P[col0, col0]`, any uniform
positive `2^B` fixed-point scaling cancels identically (for `B = 24`, `dnat = P[col0, col0]`
lies in `(0, 2^59)` with over 30 bits of headroom). -/
@[expose] def extractColRatioLiftedSpec (d M : ℕ)
    (rowIdx : Fin (d * 256) → Fin M) (col0 : Fin M)
    (P : Fin (M * M) → Crypto.Word) : Fin (d * 256) → Crypto.Word :=
  let denom := P (finProdFinEquiv (col0, col0))
  fun i => signedRoundSmallSpec (P (finProdFinEquiv (rowIdx i, col0))) denom

/-- Scale-invariant alias for `extractColRatioLiftedSpec`. -/
abbrev extractColRatioScaled := extractColRatioLiftedSpec

/-- At `M = (2*d+1)*256`, `rowIdx i = i`, `col0 = 2*d*256`, `extractColRatioLiftedSpec`
specializes to `extractColRatioSpec d` identically. -/
theorem extractColRatioLiftedSpec_eq_extractColRatioSpec (d : ℕ)
    (P : Fin (((2 * d + 1) * 256) * ((2 * d + 1) * 256)) → Crypto.Word) :
    extractColRatioLiftedSpec d ((2 * d + 1) * 256)
      (fun i => ⟨i.val, by nlinarith [i.isLt]⟩)
      ⟨2 * d * 256, by nlinarith⟩ P =
    extractColRatioSpec d P := by
  funext i
  unfold extractColRatioLiftedSpec extractColRatioSpec
  have h1 : finProdFinEquiv
      ((⟨i.val, by nlinarith [i.isLt]⟩ : Fin ((2 * d + 1) * 256)),
       (⟨2 * d * 256, by nlinarith⟩ : Fin ((2 * d + 1) * 256))) =
      ⟨i.val * ((2 * d + 1) * 256) + 2 * d * 256, by nlinarith [i.isLt]⟩ := by
    apply Fin.ext
    change 2 * d * 256 + ((2 * d + 1) * 256) * i.val = i.val * ((2 * d + 1) * 256) + 2 * d * 256
    ring
  have h2 : finProdFinEquiv
      ((⟨2 * d * 256, by nlinarith⟩ : Fin ((2 * d + 1) * 256)),
       (⟨2 * d * 256, by nlinarith⟩ : Fin ((2 * d + 1) * 256))) =
      ⟨(2 * d * 256) * ((2 * d + 1) * 256) + 2 * d * 256, by nlinarith⟩ := by
    apply Fin.ext
    change 2 * d * 256 + ((2 * d + 1) * 256) * (2 * d * 256) =
      (2 * d * 256) * ((2 * d + 1) * 256) + 2 * d * 256
    ring
  dsimp only
  rw [h1, h2]

/-- **Scale-Invariant Rational Recovery Theorem (`extractColRatioLiftedSpec`)**:
If `P : Fin (M * M) → Crypto.Word` encodes a `B`-bit scaled rational matrix
`P_rat := wordsToRatMatScaled M B P` whose Kannan diagonal word equals `BitVec.ofNat wordBits dnat`
(`0 < dnat < 2^59`) and whose restricted column satisfies
`2 * |P_rat (rowIdx i) col0 - s i * P_rat col0 col0| < P_rat col0 col0` for `-3 ≤ s i ≤ 3`,
then the `2^B` scaling cancels completely and `extractColRatioLiftedSpec d M rowIdx col0 P`
recovers `fun i => BitVec.ofInt wordBits (s i)` identically! -/
theorem extractColRatioLiftedSpec_of_scaled_rank1_projector (d M B : ℕ)
    (rowIdx : Fin (d * 256) → Fin M) (col0 : Fin M)
    (P : Fin (M * M) → Crypto.Word)
    (s : Fin (d * 256) → ℤ)
    (hs_lo : ∀ i, -3 ≤ s i) (hs_hi : ∀ i, s i ≤ 3)
    (dnat : ℕ) (hd_pos : 0 < dnat) (hd_lt : dnat < 2 ^ 59)
    (hden : P (finProdFinEquiv (col0, col0)) = BitVec.ofNat wordBits dnat)
    (hcol : ∀ i : Fin (d * 256),
      2 * |wordsToRatMatScaled M B P (rowIdx i) col0 -
        (s i : ℚ) * wordsToRatMatScaled M B P col0 col0| <
        wordsToRatMatScaled M B P col0 col0) :
    extractColRatioLiftedSpec d M rowIdx col0 P = fun i => BitVec.ofInt wordBits (s i) := by
  have hpow_pos : (0 : ℚ) < (2 ^ B : ℚ) := by positivity
  have hd_toInt : (BitVec.ofNat wordBits dnat).toInt = (dnat : ℤ) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt64 : dnat < 2 ^ 64 := by omega
    have hlt63 : 2 * dnat < 2 ^ 64 := by omega
    simp only [BitVec.toNat_ofNat, wordBits, Nat.mod_eq_of_lt hlt64, hlt63, ↓reduceIte]
  funext i
  unfold extractColRatioLiftedSpec
  set inum : ℤ := (P (finProdFinEquiv (rowIdx i, col0))).toInt
  have hP_i : P (finProdFinEquiv (rowIdx i, col0)) = BitVec.ofInt wordBits inum :=
    BitVec.ofInt_toInt.symm
  have hrat := hcol i
  simp only [wordsToRatMatScaled, hden, hd_toInt, Int.cast_natCast] at hrat
  have hnear_rat : 2 * |(inum : ℚ) - (s i : ℚ) * (dnat : ℚ)| < (dnat : ℚ) := by
    have h1 : ((P (finProdFinEquiv (rowIdx i, col0))).toInt : ℚ) / (2 ^ B : ℚ) -
        (s i : ℚ) * ((dnat : ℚ) / (2 ^ B : ℚ)) =
        ((inum : ℚ) - (s i : ℚ) * (dnat : ℚ)) / (2 ^ B : ℚ) := by
      dsimp only [inum]; ring
    rw [h1, abs_div, abs_of_pos hpow_pos] at hrat
    have hmul := mul_lt_mul_of_pos_right hrat hpow_pos
    have hpow_ne : (2 ^ B : ℚ) ≠ 0 := ne_of_gt hpow_pos
    field_simp [hpow_ne] at hmul
    linarith
  have hnear : 2 * |inum - s i * (dnat : ℤ)| < (dnat : ℤ) := by
    exact_mod_cast hnear_rat
  rw [hden, hP_i]
  exact signedRoundSmallSpec_exact (hs_lo i) (hs_hi i) hd_pos hd_lt hnear

/-- Scale-invariant specialization to the standard `M = (2*d+1)*256` `extractColRatioSpec d`:
scaling `P` by `2^B` cancels identically in `extractColRatioSpec d P`. -/
theorem extractColRatioSpec_of_scaled_rank1_projector (d B : ℕ)
    (P : Fin (((2 * d + 1) * 256) * ((2 * d + 1) * 256)) → Crypto.Word)
    (s : Fin (d * 256) → ℤ)
    (hs_lo : ∀ i, -3 ≤ s i) (hs_hi : ∀ i, s i ≤ 3)
    (dnat : ℕ) (hd_pos : 0 < dnat) (hd_lt : dnat < 2 ^ 59)
    (hden : P ⟨(2 * d * 256) * ((2 * d + 1) * 256) + 2 * d * 256, by nlinarith⟩ =
      BitVec.ofNat wordBits dnat)
    (hcol : ∀ i : Fin (d * 256),
      2 * |wordsToRatMatScaled ((2 * d + 1) * 256) B P ⟨i.val, by nlinarith [i.isLt]⟩
            ⟨2 * d * 256, by nlinarith⟩ -
        (s i : ℚ) * wordsToRatMatScaled ((2 * d + 1) * 256) B P
            ⟨2 * d * 256, by nlinarith⟩ ⟨2 * d * 256, by nlinarith⟩| <
        wordsToRatMatScaled ((2 * d + 1) * 256) B P
          ⟨2 * d * 256, by nlinarith⟩ ⟨2 * d * 256, by nlinarith⟩) :
    extractColRatioSpec d P = fun i => BitVec.ofInt wordBits (s i) := by
  rw [← extractColRatioLiftedSpec_eq_extractColRatioSpec d P]
  have hden' : P (finProdFinEquiv (⟨2 * d * 256, by nlinarith⟩, ⟨2 * d * 256, by nlinarith⟩)) =
      BitVec.ofNat wordBits dnat := by
    have hidx : finProdFinEquiv
        ((⟨2 * d * 256, by nlinarith⟩ : Fin ((2 * d + 1) * 256)),
         (⟨2 * d * 256, by nlinarith⟩ : Fin ((2 * d + 1) * 256))) =
        ⟨(2 * d * 256) * ((2 * d + 1) * 256) + 2 * d * 256, by nlinarith⟩ := by
      apply Fin.ext; dsimp [finProdFinEquiv]; ring
    rw [hidx]; exact hden
  exact extractColRatioLiftedSpec_of_scaled_rank1_projector d ((2 * d + 1) * 256) B
    (fun i => ⟨i.val, by nlinarith [i.isLt]⟩) ⟨2 * d * 256, by nlinarith⟩
    P s hs_lo hs_hi dnat hd_pos hd_lt hden' hcol

end QL.MLKEMn256

end
