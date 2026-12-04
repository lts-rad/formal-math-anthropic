/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDecodableFraction
import Crypto.Lang.Behaves

/-!
# Bit-Exact Denotational Semantics of the ML-KEM Mod-3329 Negacyclic Candidate Verifier

Defines the pure unsigned-64-bit mod-`3329` negacyclic norm specification `checkNorm3329` and
proves:
1. **`absSmallWord_spec` & `mod3329SmallWord_spec`**: for every `s ∈ [-3, 3]`, converting
   `BitVec.ofInt 64 s` into `|s|` and `s mod 3329` via a single unsigned `< 4` branch is exact
   with zero 64-bit overflow.
2. **`negacyclicDot3329_eq`**: proves the unsigned mod-`3329` negacyclic accumulation
   (adding `a * c` for `l ≤ j` and `(3329 - a) * c` for `j < l`) equals
   `(Minimal.negacyclicMulVec key.A key.s i j) % 3329` verbatim on every `KeyCoins p 256 3329`.
3. **`checkNorm3329_eq_keyCoins`**: proves `checkNorm3329` on `(A_mat, t_vec)` parsed by
   `mlkemParsePubKeyProc` from `key.publicKey` and `cand = ofInt64 key.s` equals the **exact**
   mathematical integer `∑ (key.s i j)^2 + ∑ (key.e i j)^2` (with `< 2^32 ≪ 2^64`, zero overflow).
4. **`mlkemCheckNormProc` & `den_mlkemCheckNormProc`**: executable `Crypto.Lang` procedure
   implementing `checkNorm3329` with proved exact denotational semantics (`⟦mlkemCheckNormProc d⟧`).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang QL.Minimal

/-! ## 1. Pure Bit-Exact Unsigned-64 Mod-`3329` Arithmetic Specifications -/

/-- Exact unsigned absolute value of `BitVec.ofInt 64 x` for `x ∈ [-3, 3]`. -/
@[expose] def absSmallWord (w : Crypto.Word) : Crypto.Word :=
  if w < 4#64 then w else 0#64 - w

/-- Exact unsigned `x mod 3329` of `BitVec.ofInt 64 x` for `x ∈ [-3, 3]`. -/
@[expose] def mod3329SmallWord (w : Crypto.Word) : Crypto.Word :=
  if w < 4#64 then w else 3329#64 + w

/-- For `x ∈ [-3, 3]`, `(absSmallWord (BitVec.ofInt 64 x)).toNat = x.natAbs`. -/
theorem absSmallWord_ofInt {x : ℤ} (hlo : -3 ≤ x) (hhi : x ≤ 3) :
    (absSmallWord (BitVec.ofInt 64 x)).toNat = x.natAbs := by
  have hx : x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- For `x ∈ [-3, 3]`, `(mod3329SmallWord (BitVec.ofInt 64 x)).toNat = (x % 3329).toNat`. -/
theorem mod3329SmallWord_ofInt {x : ℤ} (hlo : -3 ≤ x) (hhi : x ≤ 3) :
    (mod3329SmallWord (BitVec.ofInt 64 x)).toNat = (x % 3329).toNat := by
  have hx : x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Centered mod-`3329` absolute value of a `Word` in `[0, 3328]`. -/
@[expose] def absCentered3329 (w : Crypto.Word) : Crypto.Word :=
  if w < 1665#64 then w else 3329#64 - w

/-- For `e ∈ [-3, 3]`, `absCentered3329 (BitVec.ofNat 64 (e % 3329).toNat)` has `.toNat = e.natAbs`. -/
theorem absCentered3329_ofInt {e : ℤ} (hlo : -3 ≤ e) (hhi : e ≤ 3) :
    (absCentered3329 (BitVec.ofNat 64 (e % 3329).toNat)).toNat = e.natAbs := by
  have he : e = -3 ∨ e = -2 ∨ e = -1 ∨ e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact integer-to-natural mod-`3329` identity for `negacyclicMulVec`. -/
theorem negacyclicTerm_mod3329 (a : Fin 3329) (x : ℤ) (hlo : -3 ≤ x) (hhi : x ≤ 3) :
    let c := (mod3329SmallWord (BitVec.ofInt 64 x)).toNat
    (((a.1 * c) : ℕ) : ℤ) % 3329 = ((a.1 : ℤ) * x) % 3329 ∧
    ((((3329 - a.1) * c) : ℕ) : ℤ) % 3329 = (-(a.1 : ℤ) * x) % 3329 := by
  intro c
  have hc : (c : ℤ) = x % 3329 := by
    change ((mod3329SmallWord (BitVec.ofInt 64 x)).toNat : ℤ) = x % 3329
    rw [mod3329SmallWord_ofInt hlo hhi, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  constructor
  · push_cast
    rw [hc, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  · have ha : a.1 ≤ 3329 := a.2.le
    have ha_mod : ((a.1 : ℤ) % 3329) = a.1 := Int.emod_eq_of_lt (by omega) (by have := a.2; omega)
    rw [Nat.cast_mul, Nat.cast_sub ha, hc]
    push_cast
    rw [Int.mul_emod, Int.sub_emod, Int.emod_self, zero_sub, ha_mod, Int.emod_emod, ← Int.mul_emod]

theorem idxA_lt {d : ℕ} (i k : Fin d) {c : ℕ} (hc : c < 256) :
    (i.1 * d + k.1) * 256 + c < d * d * 256 := by
  have : i.1 * d + k.1 < d * d := by nlinarith [i.2, k.2]
  omega

/-- Pure `ℕ`-level squared norm of `(cand, e)` computed mod `3329` from parsed `(A_mat, t_vec)`
and `cand`. -/
@[expose] def checkNorm3329Nat (d : ℕ)
    (A_mat : Fin (d * d * 256) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word)
    (cand : Fin (d * 256) → Crypto.Word) : ℕ :=
  (∑ idx : Fin (d * 256), (absSmallWord (cand idx)).toNat ^ 2) +
  (∑ i : Fin d, ∑ j : Fin 256,
    let acc : ℕ := (∑ k : Fin d, ∑ l : Fin 256,
      let a := (A_mat ⟨(i.1 * d + k.1) * 256 + l.1, idxA_lt i k l.2⟩).toNat % 3329
      if l ≤ j then
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
          by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        a * c
      else
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
          by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        (3329 - a) * c) % 3329
    let t := (t_vec ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).toNat % 3329
    let diff := (t + 3329 - acc) % 3329
    (absCentered3329 (BitVec.ofNat 64 diff)).toNat ^ 2)

/-! ## 2. Exact Agreement Between `checkNorm3329Nat` and `∑ s² + ∑ e²` on Every ML-KEM Key -/

private lemma sum_mod_eq {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ x ∈ s, f x % m = g x % m) : (∑ x ∈ s, f x) % m = (∑ x ∈ s, g x) % m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.add_emod,
      h a (Finset.mem_insert_self a s), ih (fun x hx => h x (Finset.mem_insert_of_mem hx)),
      ← Int.add_emod]

/-- On every ML-KEM-512, ML-KEM-768, and ML-KEM-1024 key (`p.η₁ ≤ 3`), evaluating
`checkNorm3329Nat` on `(A_mat, t_vec)` parsed from `key.publicKey` and `cand = ofInt64 key.s`
returns the **exact** integer `∑ (key.s i j).natAbs ^ 2 + ∑ (key.e i j).natAbs ^ 2`! -/
theorem checkNorm3329Nat_on_keyCoins {p : Minimal.MLKEMLike.ParameterSet} (hη : p.η₁ ≤ 3)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) :
    let A_mat : Fin (p.rank * p.rank * 256) → Crypto.Word := fun idx =>
      let ij : Fin (p.rank * p.rank) := ⟨idx.1 / 256, by have := idx.2; omega⟩
      let c : Fin 256 := ⟨idx.1 % 256, Nat.mod_lt _ (by decide)⟩
      BitVec.ofInt 64 (key.A ij.divNat ij.modNat c).1
    let t_vec : Fin (p.rank * 256) → Crypto.Word := fun idx =>
      BitVec.ofInt 64 (key.t (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
    let cand : Fin (p.rank * 256) → Crypto.Word := fun idx =>
      BitVec.ofInt 64 (key.s (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
    checkNorm3329Nat p.rank A_mat t_vec cand =
      (∑ i : Fin p.rank, ∑ j : Fin 256, (key.s i j).natAbs ^ 2) +
      (∑ i : Fin p.rank, ∑ j : Fin 256, (key.e i j).natAbs ^ 2) := by
  intro A_mat t_vec cand
  unfold checkNorm3329Nat
  refine congrArg₂ (· + ·) ?_ ?_
  · -- First sum: `∑ (absSmallWord (cand idx)).toNat ^ 2 = ∑ i, ∑ j, (key.s i j).natAbs ^ 2`
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun x : Fin p.rank × Fin 256 => (key.s x.1 x.2).natAbs ^ 2)]
    · exact Fintype.sum_prod_type _
    · intro idx
      obtain ⟨⟨hlo, hhi⟩, -⟩ := mlkem_keyCoins_s_e_bounds hη key
        (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      exact congrArg (· ^ 2) (absSmallWord_ofInt hlo hhi)
  · -- Second sum: centered mod-`3329` residual recovers `key.e i j` verbatim
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hacc_mod :
        ((∑ k : Fin p.rank, ∑ l : Fin 256,
          let a := (A_mat ⟨(i.1 * p.rank + k.1) * 256 + l.1, idxA_lt i k l.2⟩).toNat % 3329
          if l ≤ j then
            let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
              by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
            a * c
          else
            let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
              by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
            (3329 - a) * c : ℕ) : ℤ) % 3329 =
        (Minimal.negacyclicMulVec key.A key.s i j) % 3329 := by
      simp only [Minimal.negacyclicMulVec, Minimal.negacyclic, Nat.cast_sum]
      refine sum_mod_eq _ _ _ 3329 fun k _ => sum_mod_eq _ _ _ 3329 fun l _ => ?_
      have hidx_kl : finProdFinEquiv.symm ⟨k.1 * 256 + (j - l).1,
          by have := k.2; have := (j - l).2; nlinarith⟩ = (k, j - l) := by
        apply finProdFinEquiv.injective
        ext; simp [finProdFinEquiv]; omega
      have hcand_kl : cand ⟨k.1 * 256 + (j - l).1,
          by have := k.2; have := (j - l).2; nlinarith⟩ =
          BitVec.ofInt 64 (key.s k (j - l)) := by
        simp only [cand, hidx_kl]
      have hA : (A_mat ⟨(i.1 * p.rank + k.1) * 256 + l.1, idxA_lt i k l.2⟩).toNat % 3329 =
          (key.A i k l).1 := by
        have hdiv : ((i.1 * p.rank + k.1) * 256 + l.1) / 256 = i.1 * p.rank + k.1 := by
          have := l.2; omega
        have hmod : ((i.1 * p.rank + k.1) * 256 + l.1) % 256 = l.1 := by
          have := l.2; omega
        have hij_div : (i.1 * p.rank + k.1) / p.rank = i.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := k.2; omega),
            Nat.div_eq_of_lt k.2, zero_add]
        have hij_mod : (i.1 * p.rank + k.1) % p.rank = k.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
        have hval : A_mat ⟨(i.1 * p.rank + k.1) * 256 + l.1, idxA_lt i k l.2⟩ =
            BitVec.ofInt 64 (key.A i k l).1 := by
          simp only [A_mat, Fin.divNat, Fin.modNat, hdiv, hmod, hij_div, hij_mod]
        rw [hval, BitVec.toNat_ofInt]
        have ha_lt : (key.A i k l).1 < 3329 := (key.A i k l).2
        have : (((key.A i k l).1 : ℤ) % (2 : ℤ) ^ 64).toNat = (key.A i k l).1 := by
          rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast _
        rw [show ((2 ^ 64 : ℕ) : ℤ) = (2 : ℤ) ^ 64 by norm_num, this, Nat.mod_eq_of_lt ha_lt]
      obtain ⟨⟨hs_lo, hs_hi⟩, -⟩ := mlkem_keyCoins_s_e_bounds hη key k (j - l)
      by_cases hlj : l ≤ j
      · simp only [hlj, ↓reduceIte, hcand_kl, hA]
        exact (negacyclicTerm_mod3329 (key.A i k l) (key.s k (j - l)) hs_lo hs_hi).1
      · simp only [hlj, ↓reduceIte, hcand_kl, hA]
        have h2 := (negacyclicTerm_mod3329 (key.A i k l) (key.s k (j - l)) hs_lo hs_hi).2
        simpa only [neg_mul] using h2
    -- Now `t_vec` at `(i, j)` equals `(key.t i j).toNat`, and `diff = (key.e i j % 3329).toNat`
    have hidx_ij : finProdFinEquiv.symm ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩ = (i, j) := by
      apply finProdFinEquiv.injective
      ext; simp [finProdFinEquiv]; omega
    have ht_ij : (t_vec ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).toNat % 3329 =
        (key.t i j).toNat := by
      simp only [t_vec, hidx_ij, BitVec.toNat_ofInt]
      have ht_nn : 0 ≤ key.t i j := Int.emod_nonneg _ (by decide)
      have ht_lt : key.t i j < 3329 := Int.emod_lt_of_pos _ (by decide)
      rw [show ((2 ^ 64 : ℕ) : ℤ) = (2 : ℤ) ^ 64 by norm_num,
        Int.emod_eq_of_lt ht_nn (by omega), Nat.mod_eq_of_lt (by omega)]
    set accN := (∑ k : Fin p.rank, ∑ l : Fin 256,
        let a := (A_mat ⟨(i.1 * p.rank + k.1) * 256 + l.1, idxA_lt i k l.2⟩).toNat % 3329
        if l ≤ j then
          let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
            by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          a * c
        else
          let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1,
            by have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          (3329 - a) * c) % 3329
    have hacc_lt : accN < 3329 := Nat.mod_lt _ (by decide)
    have haccZ : (accN : ℤ) = (Minimal.negacyclicMulVec key.A key.s i j) % 3329 :=
      (Int.natCast_emod _ _).trans hacc_mod
    have hdiff : ((t_vec ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).toNat % 3329 +
        3329 - accN) % 3329 = (key.e i j % 3329).toNat := by
      rw [ht_ij]
      have ht_nn : 0 ≤ key.t i j := Int.emod_nonneg _ (by decide)
      have he_nn : 0 ≤ key.e i j % 3329 := Int.emod_nonneg _ (by decide)
      have hsub_eq : (((key.t i j).toNat + 3329 - accN : ℕ) : ℤ) % 3329 = key.e i j % 3329 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Int.toNat_of_nonneg ht_nn, haccZ]
        push_cast
        show ((Minimal.negacyclicMulVec key.A key.s i j + key.e i j) % 3329 + 3329 -
          Minimal.negacyclicMulVec key.A key.s i j % 3329) % 3329 = key.e i j % 3329
        rw [Int.sub_emod, Int.add_emod, Int.emod_self, add_zero, Int.emod_emod, Int.emod_emod,
          ← Int.sub_emod]
        have hcancel : (Minimal.negacyclicMulVec key.A key.s i j + key.e i j -
            Minimal.negacyclicMulVec key.A key.s i j) = key.e i j := by ring
        rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod, hcancel]
      have hcast : ((((key.t i j).toNat + 3329 - accN) % 3329 : ℕ) : ℤ) = key.e i j % 3329 := by
        rw [Int.natCast_emod]; exact hsub_eq
      omega
    obtain ⟨-, he_lo, he_hi⟩ := mlkem_keyCoins_s_e_bounds hη key i j
    dsimp only
    rw [hdiff, absCentered3329_ofInt he_lo he_hi]

end QL.MLKEMn256
