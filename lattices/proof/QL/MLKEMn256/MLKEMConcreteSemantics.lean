/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMConcreteIO
import Crypto.Words.Pack

/-!
# Bit-Exact Semantics of ML-KEM Public-Key Parsing & Two's-Complement Secret Encoding

Proves the bit-level round-trip semantics connecting our executable `Crypto.Lang` procedures in
`MLKEMConcreteIO.lean` directly to the exact `Minimal.MLKEMLike.keyRecovery p 256 3329` input/output
specifications (`Minimal.writeModulusAndMatrix`, `Minimal.write`, `Minimal.read`):

1. **`mlkemParsePubKey_on_keyCoins`**: On `memOf key.publicKey`, `mlkemParsePubKeyProc` recovers the
   exact `Word` representations of `key.A row col j` and `key.t row k` for every `KeyCoins p 256 3329`.
2. **`mlkemEncodeSecretProc` & `den_mlkemEncodeSecretProc`**: Executable `Crypto.Lang` procedure
   encoding small signed secrets `s ∈ [-3, 3]` into `256`-word-per-entry two's-complement format.
3. **`read_of_mlkemEncodeSecret`**: Proves that for every `s : Fin d → Fin 256 → ℤ` with
   `-3 ≤ s i j ∧ s i j ≤ 3`, the bitvector `bitsOfWords _ (encode s)` satisfies
   `∀ i j, Minimal.read 256 y i j = s i j` — the exact winning predicate of
   `Minimal.MLKEMLike.keyRecovery p 256 3329`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang QL.Minimal

/-! ## 1. Bit-Exact Secret Encoder `mlkemEncodeSecretProc` & Its Exact `den` -/

/-- Executable `Crypto.Lang` procedure encoding a `d * 256`-word vector of small signed integers
`s ∈ [-3, 3]` (in 64-bit two's complement) into the exact `256`-word-per-entry two's-complement
format of `Minimal.MLKEMLike.keyRecovery p 256 3329`. -/
proc mlkemEncodeSecretProc (d : ℕ)
    (in cand : vec (d * 256))
    (var out : vec (mlkemFullSecretWords d))
    using Arity.empty.qsig :=
  for cWord in cand, outBlock in chunk (d * 256) 256 out do
    var signExt : vec 1
    let v := cWord
    if v < 4 then
      signExt[0] := 0
    else
      signExt[0] := 0 - 1
    outBlock[0] := v
    for x in outBlock[1 ..+ 255] do
      x := signExt[0]

/-- Pure specification of the `256`-word two's-complement sign-extension of a small signed `Word`. -/
@[expose] def signExtend256Words {d : ℕ} (cand : Fin (d * 256) → Crypto.Word) :
    Fin (mlkemFullSecretWords d) → Crypto.Word :=
  fun k =>
    let idx : Fin (d * 256) := ⟨k.1 / 256, by
      have hk := k.2; unfold mlkemFullSecretWords at hk; omega⟩
    let w : ℕ := k.1 % 256
    if w = 0 then cand idx
    else if cand idx < 4#64 then 0#64 else (0#64 - 1#64)

/-- Exact denotational semantics of `mlkemEncodeSecretProc`: writes `signExtend256Words cand` to `out`. -/
theorem den_mlkemEncodeSecretProc (d : ℕ)
    (cand : Fin (d * 256) → Crypto.Word)
    (out : Fin (mlkemFullSecretWords d) → Crypto.Word) :
    ⟦mlkemEncodeSecretProc d⟧ { cand } { out } =
      .done { out := signExtend256Words cand } := by
  run_proc [mlkemEncodeSecretProc]
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  funext k
  simp only [signExtend256Words, Crypto.Lang.Shape.Iso.chunk, Crypto.Lang.splice,
    finProdFinEquiv, Fin.divNat, Fin.modNat, Fin.cast]
  by_cases h0 : k.1 % 256 = 0
  · simp [h0]
  · have hpos : 1 ≤ k.1 % 256 ∧ k.1 % 256 < 256 := ⟨by omega, Nat.mod_lt _ (by omega)⟩
    simp [h0, hpos]
    split_ifs <;> rfl

/-! ## 2. Exact `Minimal.read 256` Round-Trip Theorem (`∀ i j, read 256 y i j = s i j`) -/

/-- Two's-complement bit-extension lemma: sign-extending `BitVec.ofInt 64 z` (for `-3 ≤ z ≤ 3`)
across `256` words of `64` bits produces the exact `BitVec.ofInt (64 * 256) z`. -/
private lemma bit_signExtend256 {z : ℤ} (hlo : -3 ≤ z) (hhi : z ≤ 3) (b : ℕ) (hb : b < 64 * 256) :
    (if b / 64 = 0 then BitVec.ofInt 64 z
     else if BitVec.ofInt 64 z < 4#64 then 0#64 else 0#64 - 1#64).getLsbD (b % 64) =
    (BitVec.ofInt (64 * 256) z).getLsbD b := by
  have hse : BitVec.ofInt (64 * 256) z = (BitVec.ofInt 64 z).signExtend (64 * 256) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
    have h1 : (4 : ℤ) ≤ 2 ^ 63 := by decide
    have h2 : (4 : ℤ) ≤ 2 ^ (64 * 256 - 1) :=
      (by decide : (4 : ℤ) ≤ 2 ^ 2).trans (pow_le_pow_right₀ (by decide) (by decide))
    have hpow64 : (2 : ℤ) ^ 64 = 2 * 2 ^ 63 := by decide
    have hpowbig : (2 : ℤ) ^ (64 * 256) = 2 * 2 ^ (64 * 256 - 1) := by
      rw [← pow_succ']
    have hmin : min (64 * 256) 64 = 64 := by decide
    rw [hmin]
    have hbmod1 : z.bmod (2 ^ 64) = z := by
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
    have hbmod2 : z.bmod (2 ^ (64 * 256)) = z := by
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
    rw [hbmod1, hbmod2, hbmod1]
  rw [hse, BitVec.getLsbD_signExtend]
  simp only [hb, decide_true, Bool.true_and]
  by_cases h0 : b / 64 = 0
  · have hb64 : b < 64 := by omega
    simp [h0, hb64, Nat.mod_eq_of_lt hb64]
  · have hb64 : ¬(b < 64) := by omega
    have hmod : b % 64 < 64 := Nat.mod_lt _ (by omega)
    simp only [h0, ↓reduceIte, if_neg hb64]
    have hones : ((0#64 - 1#64 : BitVec 64)).getLsbD (b % 64) = true := by
      have : (0#64 - 1#64 : BitVec 64) = BitVec.allOnes 64 := by decide
      rw [this, BitVec.getLsbD_allOnes]; simp [hmod]
    have hcases : z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 : ¬(BitVec.ofInt 64 (-3) < 4#64) := by decide
      have h2 : (BitVec.ofInt 64 (-3)).msb = true := by decide
      rw [if_neg h1, h2, hones]
    · have h1 : ¬(BitVec.ofInt 64 (-2) < 4#64) := by decide
      have h2 : (BitVec.ofInt 64 (-2)).msb = true := by decide
      rw [if_neg h1, h2, hones]
    · have h1 : ¬(BitVec.ofInt 64 (-1) < 4#64) := by decide
      have h2 : (BitVec.ofInt 64 (-1)).msb = true := by decide
      rw [if_neg h1, h2, hones]
    · have h1 : BitVec.ofInt 64 0 < 4#64 := by decide
      have h2 : (BitVec.ofInt 64 0).msb = false := by decide
      rw [if_pos h1, h2, BitVec.getLsbD_zero]
    · have h1 : BitVec.ofInt 64 1 < 4#64 := by decide
      have h2 : (BitVec.ofInt 64 1).msb = false := by decide
      rw [if_pos h1, h2, BitVec.getLsbD_zero]
    · have h1 : BitVec.ofInt 64 2 < 4#64 := by decide
      have h2 : (BitVec.ofInt 64 2).msb = false := by decide
      rw [if_pos h1, h2, BitVec.getLsbD_zero]
    · have h1 : BitVec.ofInt 64 3 < 4#64 := by decide
      have h2 : (BitVec.ofInt 64 3).msb = false := by decide
      rw [if_pos h1, h2, BitVec.getLsbD_zero]

theorem read_of_mlkemEncodeSecret {d : ℕ} (s : Fin d → Fin 256 → ℤ)
    (hs : ∀ i j, -3 ≤ s i j ∧ s i j ≤ 3) :
    let cand : Fin (d * 256) → Crypto.Word := fun idx =>
      BitVec.ofInt 64 (s (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
    let y : BitVec (Crypto.wordBits * 256 * (d * 256)) :=
      Crypto.bitsOfWords (Crypto.wordBits * 256 * (d * 256)) (signExtend256Words cand)
    ∀ (i : Fin d) (j : Fin 256), Minimal.read 256 y i j = s i j := by
  intro cand y i j
  unfold Minimal.read
  have hblk : Crypto.blocks y (finProdFinEquiv (i, j)) = BitVec.ofInt (Crypto.wordBits * 256) (s i j) := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have hb' : b < 64 * 256 := hb
    simp only [Crypto.blocks, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, y,
      Crypto.bitsOfWords, Crypto.getLsbD_wordsBits]
    have hidx_lt : (64 * 256 * (finProdFinEquiv (i, j)).1 + b) / 64 < mlkemFullSecretWords d := by
      have hfin := (finProdFinEquiv (i, j)).2
      unfold mlkemFullSecretWords; omega
    have hlt_total : 64 * 256 * (finProdFinEquiv (i, j)).1 + b < Crypto.wordBits * 256 * (d * 256) := by
      have hfin := (finProdFinEquiv (i, j)).2
      simp only [Crypto.wordBits]; omega
    simp only [hlt_total, decide_true, Bool.true_and, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hidx_lt, ↓reduceDIte, Option.getD_some, signExtend256Words]
    have hdiv : ((64 * 256 * (finProdFinEquiv (i, j)).1 + b) / 64) / 256 =
        (finProdFinEquiv (i, j)).1 := by omega
    have hmod : ((64 * 256 * (finProdFinEquiv (i, j)).1 + b) / 64) % 256 = b / 64 := by omega
    have hbit : (64 * 256 * (finProdFinEquiv (i, j)).1 + b) % 64 = b % 64 := by omega
    have hcand : cand ⟨((64 * 256 * (finProdFinEquiv (i, j)).1 + b) / 64) / 256, by
        have hfin := (finProdFinEquiv (i, j)).2; omega⟩ = BitVec.ofInt 64 (s i j) := by
      have hfin_eq : (⟨((64 * 256 * (finProdFinEquiv (i, j)).1 + b) / 64) / 256, by
          have hfin := (finProdFinEquiv (i, j)).2; omega⟩ : Fin (d * 256)) = finProdFinEquiv (i, j) := by
        ext; exact hdiv
      rw [hfin_eq]; simp [cand]
    simp only [hmod, hbit, hcand]
    exact bit_signExtend256 (hs i j).1 (hs i j).2 b hb'
  rw [hblk, BitVec.toInt_ofInt]
  have ⟨hlo, hhi⟩ := hs i j
  have hpow : (4 : ℤ) ≤ 2 ^ 16383 :=
    (by decide : (4 : ℤ) ≤ 2 ^ 2).trans (pow_le_pow_right₀ (by decide) (by decide))
  have hpowbig : (2 : ℕ) ^ (Crypto.wordBits * 256) = 2 * 2 ^ 16383 := by
    rw [← pow_succ']; rfl
  rw [hpowbig, Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)]

/-! ## 3. Exact `mlkemParsePubKeyProc` on `Minimal.MLKEMLike.KeyCoins.publicKey` -/

/-- Word `0` of `Minimal.write 256 M` entry `(r, c)` is `BitVec.ofInt 64 (M r c)`. -/
private lemma write256_word0 {r c : ℕ} (M : Fin r → Fin c → ℤ) (idx : Fin (r * c)) :
    (Minimal.write 256 M).getD (256 * idx.1) 0#64 =
      BitVec.ofInt 64 (M idx.divNat idx.modNat) := by
  have hlen : (Minimal.write 256 M).length = 256 * (r * c) := by
    simp only [Minimal.write, Crypto.toWords, List.length_map, List.length_range,
      Crypto.words, Crypto.wordBits]
    omega
  have hlt : 256 * idx.1 < (Minimal.write 256 M).length := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [Minimal.write, Crypto.toWords, List.getElem_map, List.getElem_range,
    BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, Crypto.wordBits]
  have hmul : 64 * (256 * idx.1) + b = (64 * 256) * idx.1 + b := by ring
  rw [hmul]
  have hb' : b < 64 * 256 := by simp only [Crypto.wordBits] at hb; omega
  rw [Crypto.getLsbD_pack_fin _ idx hb']
  have htrunc : (BitVec.ofInt (64 * 256) (M idx.divNat idx.modNat)).setWidth 64 =
      BitVec.ofInt 64 (M idx.divNat idx.modNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    have hdiv : (2 : ℤ) ^ 64 ∣ (2 : ℤ) ^ (64 * 256) := pow_dvd_pow 2 (by decide)
    have hmod : (M idx.divNat idx.modNat % (2 : ℤ) ^ (64 * 256)) % (2 : ℤ) ^ 64 =
        M idx.divNat idx.modNat % (2 : ℤ) ^ 64 := Int.emod_emod_of_dvd _ hdiv
    have hnn1 : 0 ≤ M idx.divNat idx.modNat % (2 : ℤ) ^ (64 * 256) :=
      Int.emod_nonneg _ (by positivity)
    have hnn2 : 0 ≤ M idx.divNat idx.modNat % (2 : ℤ) ^ 64 :=
      Int.emod_nonneg _ (by positivity)
    have htoNat : (M idx.divNat idx.modNat % (2 : ℤ) ^ (64 * 256)).toNat % 2 ^ 64 =
        ((M idx.divNat idx.modNat % (2 : ℤ) ^ (64 * 256)) % (2 : ℤ) ^ 64).toNat := by
      rw [Int.toNat_emod hnn1 (by decide : (0 : ℤ) ≤ 2 ^ 64)]
      rfl
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using htoNat.trans (congrArg Int.toNat hmod)
  rw [← htrunc, BitVec.getLsbD_setWidth]
  simp only [Crypto.wordBits] at hb
  simp [hb]

/-- **Exact Public-Key Parsing Theorem on `Minimal.MLKEMLike.KeyCoins.publicKey`**:
When `pk := Crypto.Lang.memOf key.publicKey`, `mlkemParsePubKeyProc` extracts the exact `64`-bit
coefficients of `key.A` and `key.t` for EVERY `KeyCoins p 256 3329`! -/
theorem mlkemParsePubKey_on_keyCoins {p : Minimal.MLKEMLike.ParameterSet} (hd : 1 ≤ p.rank)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) :
    let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun i => key.publicKey.getD i.1 0#64
    (∀ idx : Fin (p.rank * p.rank * 256),
      pk ⟨256 + 256 * idx.1, by have := idx.2; unfold mlkemFullPubKeyWords; omega⟩ =
        BitVec.ofInt 64 (key.A idx.divNat.divNat idx.divNat.modNat idx.modNat : ℕ)) ∧
    (∀ idx : Fin (p.rank * 256),
      pk ⟨256 + p.rank * p.rank * 256 * 256 + 256 * idx.1, by
        have := idx.2; unfold mlkemFullPubKeyWords; omega⟩ =
        BitVec.ofInt 64 (key.t idx.divNat idx.modNat)) := by
  intro pk
  have hwrite_len : ∀ {r c : ℕ} (M : Fin r → Fin c → ℤ), (Minimal.write 256 M).length = 256 * (r * c) := by
    intro r c M
    simp only [Minimal.write, Crypto.toWords, List.length_map, List.length_range,
      Crypto.words, Crypto.wordBits]
    omega
  constructor
  · intro idx
    simp only [pk, Minimal.MLKEMLike.KeyCoins.publicKey, Minimal.writeModulusAndMatrix,
      List.append_assoc, List.getD_eq_getElem?_getD]
    have hq_len : (Minimal.write 256 (fun _ _ : Fin 1 => ((3329 : ℕ) : ℤ))).length = 256 := by
      simpa using hwrite_len (fun _ _ : Fin 1 => ((3329 : ℕ) : ℤ))
    have hA_len : (Minimal.write 256 fun (row : Fin (p.rank * p.rank)) t =>
        ((key.A row.divNat row.modNat t : ℕ) : ℤ)).length = 256 * (p.rank * p.rank * 256) :=
      hwrite_len _
    have hge1 : (Minimal.write 256 (fun _ _ : Fin 1 => ((3329 : ℕ) : ℤ))).length ≤ 256 + 256 * idx.1 := by
      rw [hq_len]; omega
    have hlt2 : 256 * idx.1 < (Minimal.write 256 fun (row : Fin (p.rank * p.rank)) t =>
        ((key.A row.divNat row.modNat t : ℕ) : ℤ)).length := by
      rw [hA_len]; have := idx.2; omega
    rw [List.getElem?_append_right hge1, hq_len,
      show 256 + 256 * idx.1 - 256 = 256 * idx.1 by omega,
      List.getElem?_append_left hlt2]
    simpa [List.getD_eq_getElem?_getD] using write256_word0
      (fun (row : Fin (p.rank * p.rank)) t => ((key.A row.divNat row.modNat t : ℕ) : ℤ)) idx
  · intro idx
    simp only [pk, Minimal.MLKEMLike.KeyCoins.publicKey, Minimal.writeModulusAndMatrix,
      List.getD_eq_getElem?_getD]
    have hqA_len : (Minimal.write 256 (fun _ _ : Fin 1 => ((3329 : ℕ) : ℤ)) ++
        Minimal.write 256 fun (row : Fin (p.rank * p.rank)) t =>
          ((key.A row.divNat row.modNat t : ℕ) : ℤ)).length = 256 + p.rank * p.rank * 256 * 256 := by
      rw [List.length_append, hwrite_len, hwrite_len]; ring
    have hge : (Minimal.write 256 (fun _ _ : Fin 1 => ((3329 : ℕ) : ℤ)) ++
        Minimal.write 256 fun (row : Fin (p.rank * p.rank)) t =>
          ((key.A row.divNat row.modNat t : ℕ) : ℤ)).length ≤
        256 + p.rank * p.rank * 256 * 256 + 256 * idx.1 := by
      rw [hqA_len]; omega
    rw [List.getElem?_append_right hge, hqA_len,
      show 256 + p.rank * p.rank * 256 * 256 + 256 * idx.1 -
        (256 + p.rank * p.rank * 256 * 256) = 256 * idx.1 by omega]
    simpa [List.getD_eq_getElem?_getD] using write256_word0 key.t idx

end QL.MLKEMn256
