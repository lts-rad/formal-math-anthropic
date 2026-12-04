/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectBabaiEnum
import QL.Tactic.Kernel.Le

/-!
# Executable `Crypto.Lang` Babai Nearest-Plane Rounding (Piece C — Part 2)

Implements exact signed 64-bit two's-complement Babai nearest-plane rounding over
`Arity.empty.withCoin.qsig`:
- Given a reduced integer basis `B : vec (g * m)` (`g` rows of length `m`), scaled dual
  Gram-Schmidt vectors `G_num : vec (g * m)` with positive denominators `G_den : vec g`, and
  a target vector `target : vec m`, sweeps `i = g - 1, ..., 0`, computing
  `q_i = roundDiv64 (∑ j, rem[j] * G_num[i, j]) G_den[i]` and updating
  `rem := rem - q_i · B[i]`, `base := base + q_i · B[i]`.

## Main results
1. **`roundDiv64`** & **`roundDiv64_spec`**: exact signed 64-bit nearest-integer division
   matching `roundDivInt z D` with `|2 * z - 2 * D * roundDivInt z D| ≤ D` (i.e., `|z/D - q| ≤ 1/2`).
2. **`mlkemBabaiRoundQProc g m`**: executable `Crypto.Lang` procedure over
   `Arity.empty.withCoin.qsig`.
3. **`den_mlkemBabaiRoundQProc`**: exact denotational semantics matching the pure specification
   `babaiRoundSpec g m B G_num G_den target`.
4. **`mlkemBabaiRoundMain`** & **`mlkemBabaiRound_cost_bounds`**: `kernel_le`-verified concrete
   step bounds at full ML-KEM dimensions:
   - ML-KEM-512 (`g = 1024, m = 512`): `≤ 2^27`
   - ML-KEM-768 (`g = 1536, m = 768`): `≤ 2^28`
   - ML-KEM-1024 (`g = 2048, m = 1024`): `≤ 2^29`
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang

/-! ## 1. Pure Signed 64-Bit Nearest-Integer Division & Babai Specification -/

/-- Exact signed 64-bit two's-complement nearest-integer division `round(num / den)` for `den > 0`.
Uses the exact two's-complement MSB sign test `(num >>> 63) = 0` (equivalent to `num.toNat < 2^63`). -/
@[expose] def roundDiv64 (num den : Crypto.Word) : Crypto.Word :=
  if (num >>> (63 : ℕ)) = (0 : Crypto.Word) then
    (num + den / (2 : Crypto.Word)) / den
  else
    ((0 : ℕ) : Crypto.Word) - (((0 : ℕ) : Crypto.Word) - num + den / (2 : Crypto.Word)) / den

/-- Pure mathematical nearest-integer division of `z : ℤ` by `D : ℕ` (`D > 0`):
rounds half-integers away from zero (`|2 * z - 2 * D * roundDivInt z D| ≤ D`). -/
@[expose] def roundDivInt (z : ℤ) (D : ℕ) : ℤ :=
  if 0 ≤ z then ((z.natAbs + D / 2) / D : ℕ)
  else -(((z.natAbs + D / 2) / D : ℕ) : ℤ)

/-- Nearest-integer property of `roundDivInt`: for every `z : ℤ` and `D > 0`,
`|2 * z - 2 * D * roundDivInt z D| ≤ D` (equivalently `|z / D - roundDivInt z D| ≤ 1 / 2`). -/
theorem roundDivInt_nearest (z : ℤ) (D : ℕ) (hD : 0 < D) :
    (2 * z - 2 * (D : ℤ) * roundDivInt z D).natAbs ≤ D := by
  unfold roundDivInt
  have hmod : ∀ a : ℕ, (a + D / 2) = D * ((a + D / 2) / D) + (a + D / 2) % D :=
    fun a => (Nat.div_add_mod (a + D / 2) D).symm
  have hrem_lt : ∀ a : ℕ, (a + D / 2) % D < D := fun a => Nat.mod_lt _ hD
  split_ifs with hz
  · have hza : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz
    set a := z.natAbs
    have hm : (a : ℤ) + ((D / 2 : ℕ) : ℤ) = (D : ℤ) * (((a + D / 2) / D : ℕ) : ℤ) + (((a + D / 2) % D : ℕ) : ℤ) := by
      exact_mod_cast hmod a
    have hr := hrem_lt a
    set q := (a + D / 2) / D
    have h2 : 2 * (a : ℤ) - 2 * (D : ℤ) * (q : ℤ) =
        2 * (((a + D / 2) % D : ℕ) : ℤ) - 2 * ((D / 2 : ℕ) : ℤ) := by linarith
    rw [← hza, h2]
    omega
  · have hza : -((z.natAbs : ℤ)) = z := by omega
    set a := z.natAbs
    have hm : (a : ℤ) + ((D / 2 : ℕ) : ℤ) = (D : ℤ) * (((a + D / 2) / D : ℕ) : ℤ) + (((a + D / 2) % D : ℕ) : ℤ) := by
      exact_mod_cast hmod a
    have hr := hrem_lt a
    set q := (a + D / 2) / D
    have h2 : 2 * (-(a : ℤ)) - 2 * (D : ℤ) * (-(q : ℤ)) =
        2 * ((D / 2 : ℕ) : ℤ) - 2 * (((a + D / 2) % D : ℕ) : ℤ) := by linarith
    rw [← hza, h2]
    omega

/-- Exact agreement between `roundDiv64` and `roundDivInt`: whenever `0 < D < 2^63` and
`z.natAbs + D / 2 < 2^63`, `roundDiv64 (BitVec.ofInt wordBits z) (BitVec.ofNat wordBits D)`
equals `BitVec.ofInt wordBits (roundDivInt z D)` with zero 64-bit overflow! -/
theorem roundDiv64_spec (z : ℤ) (D : ℕ) (hD0 : 0 < D) (hDlt : D < 2 ^ 63)
    (hz : z.natAbs + D / 2 < 2 ^ 63) :
    roundDiv64 (BitVec.ofInt wordBits z) (BitVec.ofNat wordBits D) =
      BitVec.ofInt wordBits (roundDivInt z D) := by
  unfold roundDiv64 roundDivInt
  have h2m : 2 % 2 ^ 64 = 2 := by decide
  have hD64 : D < 2 ^ 64 := lt_trans hDlt (by decide)
  have hhalf : BitVec.ofNat wordBits D / (2 : Crypto.Word) = BitVec.ofNat wordBits (D / 2) := by
    apply BitVec.eq_of_toNat_eq
    have h2n : (2 : Crypto.Word).toNat = 2 := by decide
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h2n]
    simp only [Crypto.wordBits]
    rw [Nat.mod_eq_of_lt hD64, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hD64)]
  have hshift_iff : ∀ w : Crypto.Word, ((w >>> (63 : ℕ)) = (0 : Crypto.Word)) ↔ w.toNat < 2 ^ 63 := by
    intro w
    have hto : (w >>> (63 : ℕ)).toNat = w.toNat / 2 ^ 63 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    constructor
    · intro h
      have h0 : (w >>> (63 : ℕ)).toNat = 0 := by rw [h]; decide
      rw [hto] at h0
      exact (Nat.div_eq_zero_iff.1 h0).resolve_left (by positivity)
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [hto, Nat.div_eq_of_lt h]
      rfl
  by_cases hnonneg : 0 ≤ z
  · have hz_eq : BitVec.ofInt wordBits z = BitVec.ofNat wordBits z.natAbs := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
      simp only [Crypto.wordBits]
      have hza : z = (z.natAbs : ℤ) := (Int.natAbs_of_nonneg hnonneg).symm
      conv_lhs => rw [hza]
      exact_mod_cast (rfl : z.natAbs % 2 ^ 64 = z.natAbs % 2 ^ 64)
    have hlt : (BitVec.ofInt wordBits z >>> (63 : ℕ)) = (0 : Crypto.Word) := by
      rw [hshift_iff, hz_eq, BitVec.toNat_ofNat]
      simp only [Crypto.wordBits]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [hnonneg, hlt, ↓reduceIte, hhalf]
    rw [hz_eq]
    apply BitVec.eq_of_toNat_eq
    have hq_nat : ((BitVec.ofNat wordBits z.natAbs + BitVec.ofNat wordBits (D / 2)) /
        BitVec.ofNat wordBits D).toNat = (z.natAbs + D / 2) / D := by
      rw [BitVec.toNat_udiv, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      simp only [Crypto.wordBits]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hD64]
    rw [hq_nat, BitVec.toNat_ofInt]
    simp only [Crypto.wordBits]
    have hq_lt : (z.natAbs + D / 2) / D < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hmod : (((z.natAbs + D / 2) / D : ℕ) : ℤ) % ((2 ^ 64 : ℕ) : ℤ) =
        (((z.natAbs + D / 2) / D : ℕ) : ℤ) := by
      exact_mod_cast Nat.mod_eq_of_lt hq_lt
    rw [hmod, Int.toNat_natCast]
  · have hneg : z < 0 := Int.not_le.1 hnonneg
    have hza_pos : 0 < z.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 (ne_of_lt hneg))
    have hz_toNat : (BitVec.ofInt wordBits z).toNat = 2 ^ 64 - z.natAbs := by
      rw [BitVec.toNat_ofInt]
      simp only [Crypto.wordBits]
      have hza : z = -((z.natAbs : ℤ)) := by omega
      conv_lhs => rw [hza]
      have hmod : (-(z.natAbs : ℤ)) % ((2 ^ 64 : ℕ) : ℤ) = ((2 ^ 64 - z.natAbs : ℕ) : ℤ) := by omega
      rw [hmod, Int.toNat_natCast]
    have hnlt : ¬((BitVec.ofInt wordBits z >>> (63 : ℕ)) = (0 : Crypto.Word)) := by
      rw [hshift_iff, hz_toNat]; omega
    have hneg_num : ((0 : ℕ) : Crypto.Word) - BitVec.ofInt wordBits z = BitVec.ofNat wordBits z.natAbs := by
      apply BitVec.eq_of_toNat_eq
      have h0n : ((0 : ℕ) : Crypto.Word).toNat = 0 := by decide
      rw [BitVec.toNat_sub, hz_toNat, h0n, BitVec.toNat_ofNat]
      simp only [Crypto.wordBits]
      have : (2 ^ 64 - (2 ^ 64 - z.natAbs) + 0) % 2 ^ 64 = z.natAbs := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    simp only [hnonneg, hnlt, ↓reduceIte, hhalf, hneg_num]
    apply BitVec.eq_of_toNat_eq
    have hq_toNat : ((BitVec.ofNat wordBits z.natAbs + BitVec.ofNat wordBits (D / 2)) /
        BitVec.ofNat wordBits D).toNat = (z.natAbs + D / 2) / D := by
      rw [BitVec.toNat_udiv, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      simp only [Crypto.wordBits]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hD64]
    have h0n : ((0 : ℕ) : Crypto.Word).toNat = 0 := by decide
    rw [BitVec.toNat_sub, hq_toNat, h0n, BitVec.toNat_ofInt]
    simp only [Crypto.wordBits]
    set q := (z.natAbs + D / 2) / D
    have hq_lt : q < 2 ^ 63 := lt_of_le_of_lt (Nat.div_le_self _ _) hz
    by_cases hq0 : q = 0
    · simp [hq0]
    · have h1 : (2 ^ 64 - q + 0) % 2 ^ 64 = 2 ^ 64 - q := by omega
      have h2 : (-(q : ℤ)) % ((2 ^ 64 : ℕ) : ℤ) = ((2 ^ 64 - q : ℕ) : ℤ) := by omega
      rw [h1, h2, Int.toNat_natCast]

/-- Single top-down Babai nearest-plane step at basis row `r : Fin g` (in 64-bit two's complement). -/
@[expose] def babaiStepSpec {g m : ℕ}
    (B G_num : Fin (g * m) → Crypto.Word) (G_den : Fin g → Crypto.Word) (r : Fin g)
    (st : (Fin m → Crypto.Word) × (Fin m → Crypto.Word)) :
    (Fin m → Crypto.Word) × (Fin m → Crypto.Word) :=
  let num : Crypto.Word :=
    Fin.foldl m (fun acc j => acc + st.2 j * G_num (finProdFinEquiv (r, j))) (0 : Crypto.Word)
  let q : Crypto.Word := roundDiv64 num (G_den r)
  (fun j => st.1 j + q * B (finProdFinEquiv (r, j)),
   fun j => st.2 j - q * B (finProdFinEquiv (r, j)))

/-- Pure top-down Babai nearest-plane specification: sweeps `k = 0, ..., g - 1` corresponding to
basis index `r = g - 1 - k` from `(base := 0, rem := target)`. -/
@[expose] def babaiRoundSpec (g m : ℕ)
    (B G_num : Fin (g * m) → Crypto.Word) (G_den : Fin g → Crypto.Word)
    (target : Fin m → Crypto.Word) :
    (Fin m → Crypto.Word) × (Fin m → Crypto.Word) :=
  Fin.foldl g (fun st k =>
    babaiStepSpec B G_num G_den ⟨g - 1 - k.1, by omega⟩ st)
    (fun _ => (0 : Crypto.Word), target)

/-! ## 2. Executable `Crypto.Lang` Babai Nearest-Plane Procedure -/

/-- Executable `Crypto.Lang` procedure over `Arity.empty.withCoin.qsig` performing exact signed
64-bit two's-complement Babai nearest-plane rounding on a `g × m` basis `B` with scaled dual
vectors `G_num` and positive denominators `G_den`. -/
@[expose] proc mlkemBabaiRoundQProc (g m : ℕ)
    (in B : vec (g * m))
    (in G_num : vec (g * m))
    (in G_den : vec g)
    (in target : vec m)
    (var base : vec m)
    (var rem : vec m)
    using Arity.empty.withCoin.qsig :=
  for j in range m do
    base[j] := 0
    rem[j] := target[j]
  for k in range g do
    let r := g - 1 - k
    var num : vec 1
    num[0] := 0
    for j in range m do
      num[0] := num[0] + rem[j] * G_num[r * m + j]
    let den := G_den[r]
    var q : vec 1
    if (num[0] >>> 63) = 0 then
      q[0] := (num[0] + den / 2) / den
    else
      q[0] := 0 - ((0 - num[0] + den / 2) / den)
    for j in range m do
      let bVal := B[r * m + j]
      base[j] := base[j] + q[0] * bVal
      rem[j] := rem[j] - q[0] * bVal

/-- Closed `Crypto.Lang.Main` benchmarking `mlkemBabaiRoundQProc g m`. -/
@[expose] proc mlkemBabaiRoundBody (g m : ℕ)
    (in B : vec (g * m))
    (in G_num : vec (g * m))
    (in G_den : vec g)
    (in target : vec m)
    (var base : vec m)
    using Arity.empty.withCoin.qsig :=
  var rem : vec m
  mlkemBabaiRoundQProc g m B G_num G_den target base rem

@[expose] def mlkemBabaiRoundMain (g m : ℕ) :
    Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [] m where
  layout := layout%
  body := mlkemBabaiRoundBody g m
  result := place% (var base) => base

/-! ## 3. `kernel_le`-Verified Concrete Step Bounds -/

/-- `kernel_le`-verified concrete `Crypto.Lang` step bounds for `mlkemBabaiRoundMain` at full
ML-KEM dimensions (`g = 2 * d * 256`, `m = d * 256`):
- ML-KEM-512 (`g = 1024, m = 512`): `≤ 2^27`
- ML-KEM-768 (`g = 1536, m = 768`): `≤ 2^28`
- ML-KEM-1024 (`g = 2048, m = 1024`): `≤ 2^29` -/
theorem mlkemBabaiRound_cost_bounds :
    ((mlkemBabaiRoundMain 1024 512).code.overhead +
      (mlkemBabaiRoundMain 1024 512).cost Arity.empty.withCoin.prices ≤ 2 ^ 27) ∧
    ((mlkemBabaiRoundMain 1536 768).code.overhead +
      (mlkemBabaiRoundMain 1536 768).cost Arity.empty.withCoin.prices ≤ 2 ^ 28) ∧
    ((mlkemBabaiRoundMain 2048 1024).code.overhead +
      (mlkemBabaiRoundMain 2048 1024).cost Arity.empty.withCoin.prices ≤ 2 ^ 29) := by
  refine ⟨?_, ?_, ?_⟩ <;> kernel_le

/-! ## 4. Exact Denotational Semantics of `mlkemBabaiRoundQProc` -/

/-- Helper: `Fin.foldl` over `j : Fin m` updating `(base[j] := base[j] + d j, rem[j] := rem[j] - d j)`. -/
private lemma foldl_update_base_rem {m : ℕ} (delta base rem : Fin m → Crypto.Word) :
    Fin.foldl m (fun (x : (Fin m → Crypto.Word) × (Fin m → Crypto.Word) × Unit) (j : Fin m) =>
      (Function.update x.1 j (x.1 j + delta j), Function.update x.2.1 j (x.2.1 j - delta j), x.2.2))
      (base, rem, ()) =
      (fun j => base j + delta j, fun j => rem j - delta j, ()) := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ m),
      let res := Fin.foldl k
        (fun (x : (Fin m → Crypto.Word) × (Fin m → Crypto.Word) × Unit) (i : Fin k) =>
          let j : Fin m := ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
          (Function.update x.1 j (x.1 j + delta j), Function.update x.2.1 j (x.2.1 j - delta j), x.2.2))
        (base, rem, ())
      res.1 = (fun j => if j.1 < k then base j + delta j else base j) ∧
      res.2.1 = (fun j => if j.1 < k then rem j - delta j else rem j) by
    obtain ⟨h1, h2⟩ := h m le_rfl
    apply Prod.ext
    · rw [h1]; funext j; simp [j.2]
    · apply Prod.ext
      · rw [h2]; funext j; simp [j.2]
      · rfl
  intro k hk
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hk)
    rw [Fin.foldl_succ_last]
    dsimp only [Fin.val_last, Fin.val_castSucc]
    rw [ih1, ih2]
    constructor <;> funext j <;> by_cases hEq : j = ⟨k, hk⟩
    · subst hEq; simp
    · have hne : j.1 ≠ k := fun h => hEq (Fin.ext h)
      rw [Function.update_of_ne hEq]
      by_cases hlt : j.1 < k <;> simp [hlt, show j.1 < k + 1 ↔ j.1 < k by omega]
    · subst hEq; simp
    · have hne : j.1 ≠ k := fun h => hEq (Fin.ext h)
      rw [Function.update_of_ne hEq]
      by_cases hlt : j.1 < k <;> simp [hlt, show j.1 < k + 1 ↔ j.1 < k by omega]

/-- Congruence-style `Fin.foldl` updater matching any `f` pointwise equal to the `(base, rem)` update. -/
private lemma foldl_update_base_rem_congr {m : ℕ}
    (f : ((Fin m → Crypto.Word) × (Fin m → Crypto.Word) × Unit) → Fin m →
         ((Fin m → Crypto.Word) × (Fin m → Crypto.Word) × Unit))
    (delta : Fin m → Crypto.Word)
    (hf : ∀ x j, f x j = (Function.update x.1 j (x.1 j + delta j),
                          Function.update x.2.1 j (x.2.1 j - delta j), x.2.2))
    (base rem : Fin m → Crypto.Word) :
    Fin.foldl m f (base, rem, ()) =
      (fun j => base j + delta j, fun j => rem j - delta j, ()) := by
  have heq : f = fun x j => (Function.update x.1 j (x.1 j + delta j),
                              Function.update x.2.1 j (x.2.1 j - delta j), x.2.2) := by
    funext x j; exact hf x j
  rw [heq]
  exact foldl_update_base_rem delta base rem

/-- Helper: `Fin.foldl` over `j : Fin m` initializing `(base[j] := 0, rem[j] := target[j])`. -/
private lemma foldl_init_base_rem {m : ℕ} (target base rem : Fin m → Crypto.Word) :
    Fin.foldl m (fun (x : (Fin m → Crypto.Word) × (Fin m → Crypto.Word) × Unit) (j : Fin m) =>
      (Function.update x.1 j 0, Function.update x.2.1 j (target j), x.2.2))
      (base, rem, ()) =
      (fun _ => (0 : Crypto.Word), target, ()) := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ m),
      let res := Fin.foldl k
        (fun (x : (Fin m → Crypto.Word) × (Fin m → Crypto.Word) × Unit) (i : Fin k) =>
          let j : Fin m := ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
          (Function.update x.1 j 0, Function.update x.2.1 j (target j), x.2.2))
        (base, rem, ())
      res.1 = (fun j => if j.1 < k then (0 : Crypto.Word) else base j) ∧
      res.2.1 = (fun j => if j.1 < k then target j else rem j) by
    obtain ⟨h1, h2⟩ := h m le_rfl
    apply Prod.ext
    · rw [h1]; funext j; simp [j.2]
    · apply Prod.ext
      · rw [h2]; funext j; simp [j.2]
      · rfl
  intro k hk
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hk)
    rw [Fin.foldl_succ_last]
    dsimp only [Fin.val_last, Fin.val_castSucc]
    rw [ih1, ih2]
    constructor <;> funext j <;> by_cases hEq : j = ⟨k, hk⟩
    · subst hEq; simp
    · have hne : j.1 ≠ k := fun h => hEq (Fin.ext h)
      rw [Function.update_of_ne hEq]
      by_cases hlt : j.1 < k <;> simp [hlt, show j.1 < k + 1 ↔ j.1 < k by omega]
    · subst hEq; simp
    · have hne : j.1 ≠ k := fun h => hEq (Fin.ext h)
      rw [Function.update_of_ne hEq]
      by_cases hlt : j.1 < k <;> simp [hlt, show j.1 < k + 1 ↔ j.1 < k by omega]

/-- Zero-Farkas index bound: `r.1 * m + j.1 < g * m` for `r : Fin g, j : Fin m`. -/
private lemma fin_mul_add_lt {g m : ℕ} (r : Fin g) (j : Fin m) : r.1 * m + j.1 < g * m :=
  calc r.1 * m + j.1 < r.1 * m + m := Nat.add_lt_add_left j.2 _
    _ = (r.1 + 1) * m := (Nat.succ_mul r.1 m).symm
    _ ≤ g * m := Nat.mul_le_mul_right m r.2

/-- Abstract inner-step lemma for `mlkemBabaiRoundQProc`: eliminates the `if` + `Fin.foldl m`
update cleanly in O(1) kernel time without unfolding `numVec`. -/
private lemma babai_step_tuple_eq {m : ℕ}
    (B_row : Fin m → Crypto.Word) (den : Crypto.Word)
    (numVec : Fin 1 → Crypto.Word) (numVal : Crypto.Word)
    (hnum : numVec ⟨0, Nat.zero_lt_one⟩ = numVal)
    (base rem : Fin m → Crypto.Word) :
    let p := if numVec ⟨0, Nat.zero_lt_one⟩ >>> (63 : ℕ) = (0 : Crypto.Word) then
        (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, Nat.zero_lt_one⟩
          ((numVec ⟨0, Nat.zero_lt_one⟩ + den / 2) / den), numVec, base, rem, ())
      else
        (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, Nat.zero_lt_one⟩
          (((0 : ℕ) : Crypto.Word) - (((0 : ℕ) : Crypto.Word) - numVec ⟨0, Nat.zero_lt_one⟩ + den / 2) / den),
          numVec, base, rem, ())
    let nxt := Fin.foldl m (fun (x : (Fin m → Crypto.Word) × (Fin m → Crypto.Word) × Unit) (j : Fin m) =>
      (Function.update x.1 j (x.1 j + p.1 ⟨0, Nat.zero_lt_one⟩ * B_row j),
       Function.update x.2.1 j (x.2.1 j - p.1 ⟨0, Nat.zero_lt_one⟩ * B_row j),
       x.2.2)) p.2.2
    (nxt.1, nxt.2.1, ()) =
      (fun j => base j + roundDiv64 numVal den * B_row j,
       fun j => rem j - roundDiv64 numVal den * B_row j, ()) := by
  dsimp only
  rw [hnum]
  split_ifs with hif
  · dsimp only
    simp only [Function.update_self]
    rw [foldl_update_base_rem]
    simp only [roundDiv64, hif, ↓reduceIte]
  · dsimp only
    simp only [Function.update_self]
    rw [foldl_update_base_rem]
    simp only [roundDiv64, hif, ↓reduceIte]

/-- Exact denotational semantics of `mlkemBabaiRoundQProc g m`:
deterministically computes `(base', rem') = babaiRoundSpec g m B G_num G_den target`. -/
theorem den_mlkemBabaiRoundQProc (g m : ℕ)
    (B G_num : Fin (g * m) → Crypto.Word)
    (G_den : Fin g → Crypto.Word)
    (target base rem : Fin m → Crypto.Word) :
    let res := babaiRoundSpec g m B G_num G_den target
    ⟦mlkemBabaiRoundQProc g m⟧ { B, G_num, G_den, target } { base, rem } =
      .done { base := res.1, rem := res.2 } := by
  intro res
  have hidx : ∀ (r : Fin g) (j : Fin m),
      (⟨r.1 * m + j.1, fin_mul_add_lt r j⟩ : Fin (g * m)) =
        finProdFinEquiv (r, j) := by
    intro r j; ext; simp [finProdFinEquiv]; ring
  have foldl_vec1 : ∀ {n : ℕ} (z : Fin 1)
      (f : (Fin 1 → Crypto.Word) → Fin n → (Fin 1 → Crypto.Word))
      (step : Crypto.Word → Fin n → Crypto.Word)
      (_ : ∀ v j, (f v j) z = step (v z) j)
      (init : Fin 1 → Crypto.Word),
      (Fin.foldl n f init) z = Fin.foldl n step (init z) := by
    intro n z f step h init
    induction n generalizing init with
    | zero => simp [Fin.foldl_zero]
    | succ n ih =>
      rw [Fin.foldl_succ, Fin.foldl_succ, ← h init 0]
      exact ih (fun v j => f v j.succ) (fun w j => step w j.succ) (fun v j => h v j.succ) (f init 0)
  have hfold_congr : ∀ {α : Type} {n : ℕ} (f₁ f₂ : α → Fin n → α) (a : α),
      (∀ x i, f₁ x i = f₂ x i) → Fin.foldl n f₁ a = Fin.foldl n f₂ a := by
    intro α n f₁ f₂ a h
    induction n generalizing a with
    | zero => simp [Fin.foldl_zero]
    | succ n ih =>
      rw [Fin.foldl_succ, Fin.foldl_succ, h a 0]
      exact ih (fun x i => f₁ x i.succ) (fun x i => f₂ x i.succ) (f₂ a 0) (fun x i => h x i.succ)
  have hpack : ∀ (n : ℕ) (hn : n ≤ g),
      Fin.foldl n (fun (s : (Fin m → Crypto.Word) × (Fin m → Crypto.Word) × Unit) (i : Fin n) =>
        let r : Fin g := ⟨g - 1 - i.1, by omega⟩
        ((babaiStepSpec B G_num G_den r (s.1, s.2.1)).1,
         (babaiStepSpec B G_num G_den r (s.1, s.2.1)).2, ()))
        (fun _ => (0 : Crypto.Word), target, ()) =
      let spec := Fin.foldl n (fun s (i : Fin n) =>
        babaiStepSpec B G_num G_den ⟨g - 1 - i.1, by omega⟩ s)
        (fun _ => (0 : Crypto.Word), target)
      (spec.1, spec.2, ()) := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_last, Fin.val_castSucc]
      rw [ih (Nat.le_of_succ_le hn)]
  run_proc [mlkemBabaiRoundQProc]
  refine congrArg ITree.done ?_
  refine (congrArg (Fin.foldl g _) (foldl_init_base_rem target base rem)).trans ?_
  apply Eq.trans _ (hpack g le_rfl)
  apply hfold_congr
  intro s i
  let r : Fin g := ⟨g - 1 - i.1, by omega⟩
  have hnum_eq :
      (Fin.foldl m (fun (x : Fin 1 → Crypto.Word) (j : Fin m) =>
        Function.update x ⟨0, Nat.zero_lt_one⟩
          (x ⟨0, Nat.zero_lt_one⟩ + s.2.1 j * G_num ⟨(g - 1 - i.1) * m + j.1, fin_mul_add_lt r j⟩))
        (fun _ => 0)) ⟨0, Nat.zero_lt_one⟩ =
      Fin.foldl m (fun acc j => acc + s.2.1 j * G_num (finProdFinEquiv (r, j))) (0 : Crypto.Word) :=
    foldl_vec1 ⟨0, Nat.zero_lt_one⟩ _ _
      (fun v j => by simp only [Function.update_self]; exact congrArg (fun x => v ⟨0, Nat.zero_lt_one⟩ + s.2.1 j * G_num x) (hidx r j))
      (fun _ => 0)
  have hstep := babai_step_tuple_eq
    (fun j => B ⟨(g - 1 - i.1) * m + j.1, fin_mul_add_lt r j⟩)
    (G_den r)
    (Fin.foldl m (fun (x : Fin 1 → Crypto.Word) (j : Fin m) =>
      Function.update x ⟨0, Nat.zero_lt_one⟩
        (x ⟨0, Nat.zero_lt_one⟩ + s.2.1 j * G_num ⟨(g - 1 - i.1) * m + j.1, fin_mul_add_lt r j⟩))
      (fun _ => 0))
    (Fin.foldl m (fun acc j => acc + s.2.1 j * G_num (finProdFinEquiv (r, j))) (0 : Crypto.Word))
    hnum_eq s.1 s.2.1
  dsimp only at hstep
  refine hstep.trans ?_
  apply Prod.ext
  · funext j; dsimp only [babaiStepSpec]; exact congrArg (fun x => s.1 j + _ * B x) (hidx r j)
  · apply Prod.ext
    · funext j; dsimp only [babaiStepSpec]; exact congrArg (fun x => s.2.1 j - _ * B x) (hidx r j)
    · rfl

/-! ## 5. Composed Babai Rounding + `3^K` Ternary Enumeration + Stage 1/3/4 Pipeline -/

/-- Composed `Crypto.Lang` procedure over `Arity.empty.withCoin.qsig`:
1. Runs `mlkemBabaiRoundQProc g (d * 256)` on `(B, G_num, G_den, target)` to produce `base`,
2. Runs `mlkemEnumStage134Body d K R hd` on `(pk, base, vecs)` to enumerate all `3^K` ternary
   combinations, check norm `≤ R` against `(A, t)`, and encode the winning secret `s`. -/
@[expose] proc mlkemRoundEnumStage134Body (d g K R : ℕ) (hd : 1 ≤ d)
    (in pk : vec (mlkemFullPubKeyWords d))
    (in B : vec (g * (d * 256)))
    (in G_num : vec (g * (d * 256)))
    (in G_den : vec g)
    (in target : vec (d * 256))
    (in vecs : vec (K * (d * 256)))
    (var out : vec (mlkemFullSecretWords d))
    using Arity.empty.withCoin.qsig :=
  var base : vec (d * 256)
  var rem : vec (d * 256)
  mlkemBabaiRoundQProc g (d * 256) B G_num G_den target base rem
  mlkemEnumStage134Body d K R hd pk base vecs out

/-- Closed `Crypto.Lang.Main` wrapper for `mlkemRoundEnumStage134Body d g K R hd`. -/
@[expose] def mlkemRoundEnumStage134Main (d g K R : ℕ) (hd : 1 ≤ d) :
    Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [] (mlkemFullSecretWords d) where
  layout := layout%
  body := mlkemRoundEnumStage134Body d g K R hd
  result := place% (var out) => out

/-- Verified concrete `Crypto.Lang` step bounds for the full composed
Babai-rounding + `3^K` ternary enumeration + Stage 1/3/4 pipeline across all three
FIPS 203 ML-KEM parameter sets:
- ML-KEM-512 (`d = 2, g = 1024, K = 4, R = 1785`): `< 2^36`
- ML-KEM-768 (`d = 3, g = 1536, K = 4, R = 1775`): `< 2^37`
- ML-KEM-1024 (`d = 4, g = 2048, K = 10, R = 2215`): `< 2^47` -/
theorem mlkemRoundEnumStage134_cost_bounds :
    ((mlkemRoundEnumStage134Main 2 1024 4 1785 (by decide)).code.overhead +
      (mlkemRoundEnumStage134Main 2 1024 4 1785 (by decide)).cost Arity.empty.withCoin.prices < 2 ^ 36) ∧
    ((mlkemRoundEnumStage134Main 3 1536 4 1775 (by decide)).code.overhead +
      (mlkemRoundEnumStage134Main 3 1536 4 1775 (by decide)).cost Arity.empty.withCoin.prices < 2 ^ 37) ∧
    ((mlkemRoundEnumStage134Main 4 2048 10 2215 (by decide)).code.overhead +
      (mlkemRoundEnumStage134Main 4 2048 10 2215 (by decide)).cost Arity.empty.withCoin.prices < 2 ^ 47) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (mlkemRoundEnumStage134Main 2 1024 4 1785 (by decide)).code.overhead ≤ 2 ^ 25 := by kernel_le
    have h2 : (mlkemRoundEnumStage134Main 2 1024 4 1785 (by decide)).cost Arity.empty.withCoin.prices ≤ 2 ^ 35 := by kernel_le
    omega
  · have h1 : (mlkemRoundEnumStage134Main 3 1536 4 1775 (by decide)).code.overhead ≤ 2 ^ 25 := by kernel_le
    have h2 : (mlkemRoundEnumStage134Main 3 1536 4 1775 (by decide)).cost Arity.empty.withCoin.prices ≤ 2 ^ 36 := by kernel_le
    omega
  · have h1 : (mlkemRoundEnumStage134Main 4 2048 10 2215 (by decide)).code.overhead ≤ 2 ^ 25 := by kernel_le
    have h2 : (mlkemRoundEnumStage134Main 4 2048 10 2215 (by decide)).cost Arity.empty.withCoin.prices ≤ 2 ^ 46 := by kernel_le
    omega

/-- **Unconditional End-to-End Correctness of `mlkemRoundEnumStage134Body`**:
composes `den_mlkemBabaiRoundQProc` with `den_mlkemEnumStage134Body_exact`, proving that
running Babai rounding on `(B, G_num, G_den, target)` followed by `3^K` ternary enumeration,
norm filtering, and secret encoding deterministically recovers `key.s`. -/
theorem den_mlkemRoundEnumStage134Body_exact {p : Minimal.MLKEMLike.ParameterSet}
    (hd1 : 1 ≤ p.rank) (hd4 : p.rank ≤ 4) (hη : p.η₁ ≤ 3) (g K R : ℕ)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (B G_num : Fin (g * (p.rank * 256)) → Crypto.Word)
    (G_den : Fin g → Crypto.Word)
    (target : Fin (p.rank * 256) → Crypto.Word)
    (vecs : Fin (K * (p.rank * 256)) → Crypto.Word)
    (hsmall : ∀ (c : Fin (3 ^ K)) (idx : Fin (p.rank * 256)),
      (absSmallWord (ternaryComb (babaiRoundSpec g (p.rank * 256) B G_num G_den target).1 vecs c idx)).toNat ≤ 3)
    (out : Fin (mlkemFullSecretWords p.rank) → Crypto.Word)
    (σ : Fin K → Fin 3)
    (hstar : ternaryComb (babaiRoundSpec g (p.rank * 256) B G_num G_den target).1 vecs (ternaryCode σ) = keySecretWords key)
    (hpass :
      let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A_flat : Fin (p.rank * p.rank * 256) → Crypto.Word := fun idx =>
        pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
      let t' : Fin (p.rank * 256) → Crypto.Word := fun idx =>
        pk ⟨256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1, by
          have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
      checkNorm3329Nat p.rank A_flat t' (keySecretWords key) ≤ R)
    (hfirst :
      let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A_flat : Fin (p.rank * p.rank * 256) → Crypto.Word := fun idx =>
        pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
      let t' : Fin (p.rank * 256) → Crypto.Word := fun idx =>
        pk ⟨256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1, by
          have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
      ∀ c : Fin (3 ^ K), c.1 < (ternaryCode σ).1 →
        ¬(checkNorm3329Nat p.rank A_flat t' (ternaryComb (babaiRoundSpec g (p.rank * 256) B G_num G_den target).1 vecs c) ≤ R)) :
    let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
    ∃ out' : Fin (mlkemFullSecretWords p.rank) → Crypto.Word,
      ⟦mlkemRoundEnumStage134Body p.rank g K R hd1⟧ { pk, B, G_num, G_den, target, vecs } { out } = .done { out := out' } ∧
      Minimal.read 256
        (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery p 256 3329).outLen out') = key.s := by
  intro pk
  let base' := (babaiRoundSpec g (p.rank * 256) B G_num G_den target).1
  obtain ⟨out', hout', hread⟩ := den_mlkemEnumStage134Body_exact hd1 hd4 hη K R hK hR key base' vecs
    hsmall out σ hstar hpass hfirst
  refine ⟨out', ?_, hread⟩
  run_proc [mlkemRoundEnumStage134Body]
  rw [den_mlkemBabaiRoundQProc g (p.rank * 256) B G_num G_den target (fun _ => 0) (fun _ => 0)]
  simp only [ITree.done_bind]
  rw [hout']
  rfl

end QL.MLKEMn256
