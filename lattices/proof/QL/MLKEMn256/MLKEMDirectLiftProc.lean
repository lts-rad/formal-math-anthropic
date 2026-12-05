/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectStage34PackStmt

/-!
# Executable Classical Doubling-Tower Negacyclic Ring Operations (`mod 2^15`)

Implements executable `Crypto.Lang` procedures for classical post-processing over the
doubling-tower ring `R_{15} = (ℤ / 2^15 ℤ)[X] / (X^256 + 1)`:

1. **`negacyclicMul2p15Spec`** & **`negacyclicMul2p15Proc`**: exact negacyclic polynomial
   multiplication in `(ℤ / 2^15 ℤ)[X] / (X^256 + 1)` using fixed `256 × 256` loops
   (`((k + 256 - i) >>> 8) = 0` tests `i > k`, with `diff = (k + 256 - i) &&& 255`).
2. **`den_negacyclicMul2p15Proc`**: exact denotational proof matching `negacyclicMul2p15Spec`.
3. **`negacyclicAdd2p15Proc`** & **`den_negacyclicAdd2p15Proc`**: coefficientwise addition
   `mod 2^15` with exact denotational proof.
4. **`cayleyLift2p15Proc`** & **`den_cayleyLift2p15Proc`**: lifts a `256`-coefficient
   skew polynomial `x` at doubling layer `j` (`1 ≤ j ≤ 14`) into `I + 2^j * x mod 2^15`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm QL
open scoped Classical

/-! ## 1. Pure Specifications (`mod 2^15 = 32768`) -/

/-- One term of the negacyclic convolution at output coefficient `k` and index `i`. -/
@[expose] def negacyclicMul2p15Step (a b : Fin 256 → Crypto.Word) (k i : Fin 256)
    (acc : Crypto.Word) : Crypto.Word :=
  let d := (k.val + 256 - i.val) % 256
  let prod := (a i * b ⟨d, Nat.mod_lt _ (by decide)⟩) &&& (32767 : Crypto.Word)
  if i.val ≤ k.val then
    (acc + prod) &&& (32767 : Crypto.Word)
  else
    (acc + (32768 : Crypto.Word) - prod) &&& (32767 : Crypto.Word)

/-- Exact negacyclic product of two 256-coefficient polynomials `mod 2^15`. -/
@[expose] def negacyclicMul2p15Spec (a b : Fin 256 → Crypto.Word) : Fin 256 → Crypto.Word :=
  fun k => Fin.foldl 256 (fun acc i => negacyclicMul2p15Step a b k i acc) (0 : Crypto.Word)

/-- Exact coefficientwise addition `mod 2^15`. -/
@[expose] def negacyclicAdd2p15Spec (a b : Fin 256 → Crypto.Word) : Fin 256 → Crypto.Word :=
  fun k => (a k + b k) &&& (32767 : Crypto.Word)

/-- Exact Cayley layer lift `diag_flag * 1 + (x <<< j) mod 2^15` for a 256-coeff polynomial. -/
@[expose] def cayleyLift2p15Spec (j : ℕ) (isDiag : Crypto.Word) (x : Fin 256 → Crypto.Word) :
    Fin 256 → Crypto.Word :=
  fun k =>
    let base := (x k <<< j) &&& (32767 : Crypto.Word)
    if k.val = 0 then (base + isDiag) &&& (32767 : Crypto.Word) else base

/-! ## 2. Executable `Crypto.Lang` Procedures -/

/-- Executable coefficientwise addition `mod 2^15`. -/
@[expose] proc negacyclicAdd2p15Proc
    (in a : vec 256)
    (in b : vec 256)
    (var out : vec 256)
    using Arity.empty.withCoin.qsig :=
  for k in range 256 do
    out[k] := (a[k] + b[k]) &&& 32767

/-- Executable Cayley layer lift `diag_flag * 1 + (x <<< j) mod 2^15`. -/
@[expose] proc cayleyLift2p15Proc (j : ℕ) (hj : j < 64)
    (in isDiag : vec 1)
    (in x : vec 256)
    (var out : vec 256)
    using Arity.empty.withCoin.qsig :=
  for k in range 256 do
    out[k] := (x[k] <<< j) &&& 32767
  out[0] := (out[0] + isDiag[0]) &&& 32767

/-- Executable negacyclic polynomial multiplication in `(ℤ / 2^15 ℤ)[X] / (X^256 + 1)`. -/
@[expose] proc negacyclicMul2p15Proc
    (in a : vec 256)
    (in b : vec 256)
    (var out : vec 256)
    using Arity.empty.withCoin.qsig :=
  for k in range 256 do
    out[k] := 0
    for i in range 256 do
      let idx := (k + 256 - i) % 256
      let prod := (a[i] * b[idx]) &&& 32767
      if ((k + 256 - i) / 256 : Crypto.Word) = 0 then
        out[k] := (out[k] + 32768 - prod) &&& 32767
      else
        out[k] := (out[k] + prod) &&& 32767

/-! ## 3. Exact Denotational Proofs -/

theorem den_negacyclicAdd2p15Proc (a b out : Fin 256 → Crypto.Word) :
    ⟦negacyclicAdd2p15Proc⟧ { a, b } { out } =
      .done { out := negacyclicAdd2p15Spec a b } := by
  run_proc [negacyclicAdd2p15Proc, negacyclicAdd2p15Spec]
  refine congrArg (fun f => ITree.done (f, ())) ?_
  funext k; rfl

theorem den_cayleyLift2p15Proc (j : ℕ) (hj : j < 64) (isDiag : Fin 1 → Crypto.Word)
    (x out : Fin 256 → Crypto.Word) :
    ⟦cayleyLift2p15Proc j hj⟧ { isDiag, x } { out } =
      .done { out := cayleyLift2p15Spec j (isDiag 0) x } := by
  run_proc [cayleyLift2p15Proc, cayleyLift2p15Spec]
  refine congrArg (fun f => ITree.done (f, ())) ?_
  funext k
  by_cases hk : k = 0
  · subst hk; simp [cayleyLift2p15Spec, Function.update_self]
  · have hne : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp [cayleyLift2p15Spec, Function.update_of_ne hk, hne]

theorem den_negacyclicMul2p15Proc (a b out : Fin 256 → Crypto.Word) :
    ⟦negacyclicMul2p15Proc⟧ { a, b } { out } =
      .done { out := negacyclicMul2p15Spec a b } := by
  run_proc [negacyclicMul2p15Proc]
  simp only [apply_ite Prod.fst]
  have hcond : ∀ (k i : Fin 256),
      BitVec.ofNat wordBits ((k.val + 256 - i.val) / 256) = 0#wordBits ↔ ¬(i.val ≤ k.val) := by
    intro k i
    have hlt : (k.val + 256 - i.val) / 256 < 2 := by omega
    have h2 : 2 < 2 ^ wordBits := by decide
    have hmod : ((k.val + 256 - i.val) / 256) % (2 ^ wordBits) = (k.val + 256 - i.val) / 256 :=
      Nat.mod_eq_of_lt (by omega)
    constructor
    · intro h
      have hz : (k.val + 256 - i.val) / 256 = 0 := by
        have hnat := congrArg BitVec.toNat h
        simpa [BitVec.toNat_ofNat, hmod] using hnat
      omega
    · intro h
      have hz : (k.val + 256 - i.val) / 256 = 0 := by omega
      rw [hz]
  have hinner : ∀ (k : Fin 256) (st : Fin 256 → Crypto.Word) (m : ℕ) (hm : m ≤ 256),
      Fin.foldl m (fun acc (i : Fin m) =>
        let idx : Fin 256 := ⟨(k.val + 256 - i.val) % 256, Nat.mod_lt _ (by decide)⟩
        let prod := (a ⟨i.val, by omega⟩ * b idx) &&& 32767#wordBits
        if BitVec.ofNat wordBits ((k.val + 256 - i.val) / 256) = 0#wordBits then
          Function.update acc k ((acc k + 32768#wordBits - prod) &&& 32767#wordBits)
        else
          Function.update acc k ((acc k + prod) &&& 32767#wordBits)) st =
      Function.update st k
        (Fin.foldl m (fun acc (i : Fin m) =>
          negacyclicMul2p15Step a b k ⟨i.val, by omega⟩ acc) (st k)) := by
    intro k st m; induction m with
    | zero => intro _; simp [Function.update_eq_self]
    | succ t ih =>
      intro ht
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      by_cases hle : t ≤ k.val
      · have hne : ¬(BitVec.ofNat wordBits ((k.val + 256 - t) / 256) = 0#wordBits) := by
          rw [hcond k ⟨t, by omega⟩]; exact not_not.mpr hle
        simp only [negacyclicMul2p15Step, hne, ↓reduceIte, hle, Function.update_idem, Function.update_self]
        rfl
      · have heq : BitVec.ofNat wordBits ((k.val + 256 - t) / 256) = 0#wordBits :=
          (hcond k ⟨t, by omega⟩).mpr hle
        simp only [negacyclicMul2p15Step, heq, ↓reduceIte, hle, Function.update_idem, Function.update_self]
        rfl
  have houter : ∀ (r : ℕ) (hr : r ≤ 256),
      Fin.foldl r (fun acc (k : Fin r) =>
        let k' : Fin 256 := ⟨k.val, by omega⟩
        Fin.foldl 256 (fun a1 (i : Fin 256) =>
          let idx : Fin 256 := ⟨(k.val + 256 - i.val) % 256, Nat.mod_lt _ (by decide)⟩
          let prod := (a i * b idx) &&& 32767#wordBits
          if BitVec.ofNat wordBits ((k.val + 256 - i.val) / 256) = 0#wordBits then
            Function.update a1 k' ((a1 k' + 32768#wordBits - prod) &&& 32767#wordBits)
          else
            Function.update a1 k' ((a1 k' + prod) &&& 32767#wordBits))
          (Function.update acc k' 0#wordBits)) out =
      fun j : Fin 256 => if j.val < r then negacyclicMul2p15Spec a b j else out j := by
    intro r; induction r with
    | zero => intro _; funext j; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      set prev : Fin 256 → Crypto.Word := fun j => if j.val < s then negacyclicMul2p15Spec a b j else out j
      have hi := hinner ⟨s, hs⟩ (Function.update prev ⟨s, hs⟩ 0#wordBits) 256 le_rfl
      rw [hi, Function.update_idem, Function.update_self]
      funext j
      by_cases hjs : j = ⟨s, hs⟩
      · subst hjs; simp [negacyclicMul2p15Spec]
      · rw [Function.update_of_ne hjs]
        have hne : j.val ≠ s := fun h => hjs (Fin.ext h)
        by_cases hlt : j.val < s
        · simp [prev, hlt, Nat.lt_succ_of_lt hlt]
        · have hge : ¬(j.val < s + 1) := by omega
          simp [prev, hlt, hge]
  have hfull : Fin.foldl 256 (fun acc (k : Fin 256) =>
      Fin.foldl 256 (fun a1 (i : Fin 256) =>
        let idx : Fin 256 := ⟨(k.val + 256 - i.val) % 256, Nat.mod_lt _ (by decide)⟩
        let prod := (a i * b idx) &&& 32767#wordBits
        if BitVec.ofNat wordBits ((k.val + 256 - i.val) / 256) = 0#wordBits then
          Function.update a1 k ((a1 k + 32768#wordBits - prod) &&& 32767#wordBits)
        else
          Function.update a1 k ((a1 k + prod) &&& 32767#wordBits))
        (Function.update acc k 0#wordBits)) out = negacyclicMul2p15Spec a b := by
    funext j; have := congrFun (houter 256 le_rfl) j; simpa [j.isLt] using this
  refine (congrArg (fun f => ITree.done (Fin.foldl 256 f out, ())) ?_).trans
    (congrArg (fun f => ITree.done (f, ())) hfull)
  funext acc k
  refine congrArg (fun g => Fin.foldl 256 g (Function.update acc k 0#wordBits)) ?_
  funext a1 i
  have hdiv_bv : (BitVec.ofNat wordBits k.val + (256 : Crypto.Word) - BitVec.ofNat wordBits i.val) / (256 : Crypto.Word) =
      BitVec.ofNat wordBits ((k.val + 256 - i.val) / 256) := by
    apply BitVec.eq_of_toNat_eq
    have hbig : 1024 < 2 ^ wordBits := by decide
    have hk := k.isLt; have hi := i.isLt
    simp only [BitVec.toNat_udiv, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h256 : ((256 : Crypto.Word).toNat) = 256 := by decide
    rw [h256]
    have h1 : k.val % 2 ^ wordBits = k.val := Nat.mod_eq_of_lt (by omega)
    have h3 : i.val % 2 ^ wordBits = i.val := Nat.mod_eq_of_lt (by omega)
    have h4 : (k.val + 256) % 2 ^ wordBits = k.val + 256 := Nat.mod_eq_of_lt (by omega)
    have h5 : (2 ^ wordBits - i.val + (k.val + 256)) % 2 ^ wordBits = k.val + 256 - i.val := by
      have : 2 ^ wordBits - i.val + (k.val + 256) = 2 ^ wordBits + (k.val + 256 - i.val) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have h6 : (k.val + 256 - i.val) / 256 % 2 ^ wordBits = (k.val + 256 - i.val) / 256 :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1, h3, h4, h5, h6]
  rw [hdiv_bv]
  by_cases h : BitVec.ofNat wordBits ((k.val + 256 - i.val) / 256) = 0#wordBits
  · simp [h]
  · simp [h]

end QL.MLKEMn256

end
