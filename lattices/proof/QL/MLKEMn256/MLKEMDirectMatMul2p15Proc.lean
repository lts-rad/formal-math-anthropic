/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectLiftProc

/-!
# Executable `u × u` Matrix Multiplication over `(ℤ / 2^15 ℤ)[X] / (X^256 + 1)`

Lifts `negacyclicMul2p15Proc` and `negacyclicAdd2p15Proc` (`MLKEMDirectLiftProc.lean`) to
executable `u × u` matrix multiplication over the doubling-tower ring
`R_{15} = (ℤ / 2^15 ℤ)[X] / (X^256 + 1)`:

1. **`getPolyBlock2p15`**, **`matMul2p15Block`**, **`matMul2p15Spec`**: pure specification of
   `u × u` matrix multiplication in packed `u * u * 256` layout.
2. **`readPolyBlock2p15Proc`** & **`writePolyBlock2p15Proc`**: executable `256`-word block
   transfer procedures with exact denotations (`den_readPolyBlock2p15Proc`, `den_writePolyBlock2p15Proc`).
3. **`matMul2p15Proc`** & **`den_matMul2p15Proc`**: executable `u × u` matrix multiplication
   with exact denotational proof matching `matMul2p15Spec`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm QL
open scoped Classical

/-! ## 1. Pure Specification -/

/-- Extract the `(r, c)` polynomial block (`256` words) from a packed `u × u × 256` matrix. -/
@[expose] def getPolyBlock2p15 {u : ℕ} (M : Fin (u * u * 256) → Crypto.Word) (r c : Fin u) :
    Fin 256 → Crypto.Word :=
  fun k => M ⟨(r.val * u + c.val) * 256 + k.val, by
    have h1 : r.val * u + c.val < u * u := by nlinarith [r.isLt, c.isLt]
    omega⟩

/-- Write a `256`-word polynomial block `val` into slot `(r, c)` of a packed `u × u × 256` matrix. -/
@[expose] def setPolyBlock2p15 {u : ℕ} (r c : Fin u)
    (val : Fin 256 → Crypto.Word) (st : Fin (u * u * 256) → Crypto.Word) :
    Fin (u * u * 256) → Crypto.Word :=
  fun idx =>
    if idx.val / 256 = r.val * u + c.val then val ⟨idx.val % 256, Nat.mod_lt _ (by decide)⟩
    else st idx

/-- Pure `(r, c)` output polynomial block of `A * B` over `(ℤ / 2^15 ℤ)[X] / (X^256 + 1)`. -/
@[expose] def matMul2p15Block {u : ℕ} (A B : Fin (u * u * 256) → Crypto.Word) (r c : Fin u) :
    Fin 256 → Crypto.Word :=
  Fin.foldl u
    (fun acc (t : Fin u) =>
      negacyclicAdd2p15Spec acc
        (negacyclicMul2p15Spec (getPolyBlock2p15 A r t) (getPolyBlock2p15 B t c)))
    (fun _ => (0 : Crypto.Word))

/-- Pure `u × u` matrix product `A * B` over `(ℤ / 2^15 ℤ)[X] / (X^256 + 1)` in packed layout. -/
@[expose] def matMul2p15Spec (u : ℕ) (A B : Fin (u * u * 256) → Crypto.Word) :
    Fin (u * u * 256) → Crypto.Word :=
  fun idx =>
    have hblk : idx.val / 256 < u * u := by omega
    let rc := finProdFinEquiv.symm ⟨idx.val / 256, hblk⟩
    matMul2p15Block A B rc.1 rc.2 ⟨idx.val % 256, Nat.mod_lt _ (by decide)⟩

/-! ## 2. Executable Block-Transfer & Matrix-Multiply Procedures -/

/-- Read polynomial block `(r, c)` of `M` into `blk : vec 256`. -/
@[expose] proc readPolyBlock2p15Proc (u : ℕ)
    (in M : vec (u * u * 256))
    (in r : idx u)
    (in c : idx u)
    (var blk : vec 256)
    using Arity.empty.withCoin.qsig :=
  for k in range 256 do
    blk[k] := M[(r * u + c) * 256 + k]

/-- Write `blk : vec 256` into polynomial block `(r, c)` of `out`. -/
@[expose] proc writePolyBlock2p15Proc (u : ℕ)
    (in blk : vec 256)
    (in r : idx u)
    (in c : idx u)
    (var out : vec (u * u * 256))
    using Arity.empty.withCoin.qsig :=
  for k in range 256 do
    out[(r * u + c) * 256 + k] := blk[k]

/-- Executable `u × u` matrix multiplication over `(ℤ / 2^15 ℤ)[X] / (X^256 + 1)`. -/
@[expose] proc matMul2p15Proc (u : ℕ)
    (in A : vec (u * u * 256))
    (in B : vec (u * u * 256))
    (var out : vec (u * u * 256))
    (var blkA : vec 256)
    (var blkB : vec 256)
    (var prod : vec 256)
    (var acc : vec 256)
    (var tmp : vec 256)
    using Arity.empty.withCoin.qsig :=
  for r in range u do
    for c in range u do
      zeroVecProc 256 acc
      for t in range u do
        readPolyBlock2p15Proc u A r t blkA
        readPolyBlock2p15Proc u B t c blkB
        negacyclicMul2p15Proc blkA blkB prod
        negacyclicAdd2p15Proc acc prod tmp
        copyVecProc 256 tmp acc
      writePolyBlock2p15Proc u acc r c out

/-! ## 3. Exact Denotational Proofs -/

theorem den_readPolyBlock2p15Proc (u : ℕ) (M : Fin (u * u * 256) → Crypto.Word)
    (r c : Fin u) (blk : Fin 256 → Crypto.Word) :
    ⟦readPolyBlock2p15Proc u⟧ { M, r, c } { blk } =
      .done { blk := getPolyBlock2p15 M r c } := by
  run_proc [readPolyBlock2p15Proc]
  have h : ∀ (m : ℕ) (hm : m ≤ 256),
      Fin.foldl m (fun (x : Fin 256 → Crypto.Word) (k : Fin m) =>
        Function.update x ⟨k.val, by omega⟩ (M ⟨(r.val * u + c.val) * 256 + k.val, by
          have : r.val * u + c.val < u * u := by nlinarith [r.isLt, c.isLt]
          omega⟩)) blk =
      fun j : Fin 256 => if j.val < m then getPolyBlock2p15 M r c j else blk j := by
    intro m; induction m with
    | zero => intro _; funext j; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      funext j
      by_cases hjs : j = ⟨s, hs⟩
      · subst hjs; simp [getPolyBlock2p15]
      · rw [Function.update_of_ne hjs]
        have hne : j.val ≠ s := fun h => hjs (Fin.ext h)
        by_cases hlt : j.val < s
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have hge : ¬(j.val < s + 1) := by omega
          simp [hlt, hge]
  refine congrArg (fun f => ITree.done (f, ())) ?_
  funext j
  have := congrFun (h 256 le_rfl) j
  change Fin.foldl 256 (fun (x : Fin 256 → Crypto.Word) (k : Fin 256) =>
      Function.update x k (M ⟨(r.val * u + c.val) * 256 + k.val, by
        have : r.val * u + c.val < u * u := by nlinarith [r.isLt, c.isLt]
        omega⟩)) blk j = getPolyBlock2p15 M r c j
  simpa [j.isLt] using this

theorem den_writePolyBlock2p15Proc (u : ℕ) (blk : Fin 256 → Crypto.Word)
    (r c : Fin u) (out : Fin (u * u * 256) → Crypto.Word) :
    ⟦writePolyBlock2p15Proc u⟧ { blk, r, c } { out } =
      .done { out := setPolyBlock2p15 r c blk out } := by
  run_proc [writePolyBlock2p15Proc]
  have h : ∀ (m : ℕ) (hm : m ≤ 256),
      Fin.foldl m (fun (x : Fin (u * u * 256) → Crypto.Word) (k : Fin m) =>
        Function.update x ⟨(r.val * u + c.val) * 256 + k.val, by
          have : r.val * u + c.val < u * u := by nlinarith [r.isLt, c.isLt]
          omega⟩ (blk ⟨k.val, by omega⟩)) out =
      fun idx : Fin (u * u * 256) =>
        if idx.val / 256 = r.val * u + c.val ∧ idx.val % 256 < m then
          blk ⟨idx.val % 256, Nat.mod_lt _ (by decide)⟩
        else out idx := by
    intro m; induction m with
    | zero => intro _; funext idx; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      funext idx
      have hrc : r.val * u + c.val < u * u := by nlinarith [r.isLt, c.isLt]
      have hidx_lt : (r.val * u + c.val) * 256 + s < u * u * 256 := by omega
      by_cases hEq : idx = ⟨(r.val * u + c.val) * 256 + s, hidx_lt⟩
      · subst hEq
        rw [Function.update_self]
        have hdiv : ((r.val * u + c.val) * 256 + s) / 256 = r.val * u + c.val := by
          rw [mul_comm _ 256, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmod : ((r.val * u + c.val) * 256 + s) % 256 = s := by
          rw [mul_comm _ 256, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left ⟨hdiv, by rw [hmod]; omega⟩]
        congr 1; apply Fin.ext; exact hmod.symm
      · rw [Function.update_of_ne hEq]
        have hne_pair : ¬(idx.val / 256 = r.val * u + c.val ∧ idx.val % 256 = s) := by
          rintro ⟨hd, hm⟩; apply hEq; apply Fin.ext; dsimp only; omega
        by_cases hc : idx.val / 256 = r.val * u + c.val ∧ idx.val % 256 < s
        · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, Nat.lt_succ_of_lt hc.2⟩]
        · have hc' : ¬(idx.val / 256 = r.val * u + c.val ∧ idx.val % 256 < s + 1) := by
            rintro ⟨h1, h2⟩; apply hc; refine ⟨h1, ?_⟩
            by_cases hms : idx.val % 256 = s
            · exact absurd ⟨h1, hms⟩ hne_pair
            · omega
          rw [ite_eq_right hc, ite_eq_right hc']
  refine congrArg (fun f => ITree.done (f, ())) ?_
  funext idx
  have := congrFun (h 256 le_rfl) idx
  have hmod_lt : idx.val % 256 < 256 := Nat.mod_lt _ (by decide)
  change Fin.foldl 256 (fun (x : Fin (u * u * 256) → Crypto.Word) (k : Fin 256) =>
      Function.update x ⟨(r.val * u + c.val) * 256 + k.val, by
        have : r.val * u + c.val < u * u := by nlinarith [r.isLt, c.isLt]
        omega⟩ (blk k)) out idx = setPolyBlock2p15 r c blk out idx
  simpa [setPolyBlock2p15, hmod_lt] using this

theorem den_matMul2p15Proc (u : ℕ) (A B out : Fin (u * u * 256) → Crypto.Word)
    (blkA blkB prod acc tmp : Fin 256 → Crypto.Word) :
    ∃ blkA' blkB' prod' acc' tmp',
      ⟦matMul2p15Proc u⟧ { A, B } { out, blkA, blkB, prod, acc, tmp } =
        .done { out := matMul2p15Spec u A B, blkA := blkA', blkB := blkB',
                prod := prod', acc := acc', tmp := tmp' } := by
  have htloop : ∀ (r c : Fin u)
      (s0 : (Fin 256 → Crypto.Word) × (Fin 256 → Crypto.Word) × (Fin 256 → Crypto.Word) ×
            (Fin 256 → Crypto.Word) × (Fin 256 → Crypto.Word) × Unit)
      (m : ℕ) (hm : m ≤ u),
      (Fin.foldl m (fun x (t : Fin m) =>
        let pA := getPolyBlock2p15 A r ⟨t.val, by omega⟩
        let pB := getPolyBlock2p15 B ⟨t.val, by omega⟩ c
        let pr := negacyclicMul2p15Spec pA pB
        let ad := negacyclicAdd2p15Spec x.2.2.2.1 pr
        (pA, pB, pr, ad, ad, x.2.2.2.2.2)) s0).2.2.2.1 =
      Fin.foldl m (fun acc (t : Fin m) =>
        negacyclicAdd2p15Spec acc
          (negacyclicMul2p15Spec (getPolyBlock2p15 A r ⟨t.val, by omega⟩)
                                 (getPolyBlock2p15 B ⟨t.val, by omega⟩ c))) s0.2.2.2.1 := by
    intro r c s0 m; induction m with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (by omega)]
  have hcol : ∀ (r : Fin u) (m : ℕ) (hm : m ≤ u)
      (st0 : (Fin (u * u * 256) → Crypto.Word) ×
             (Fin 256 → Crypto.Word) × (Fin 256 → Crypto.Word) × (Fin 256 → Crypto.Word) ×
             (Fin 256 → Crypto.Word) × (Fin 256 → Crypto.Word) × Unit),
      (Fin.foldl m (fun s (c : Fin m) =>
        let inner := Fin.foldl u (fun x (t : Fin u) =>
          let pA := getPolyBlock2p15 A r t
          let pB := getPolyBlock2p15 B t ⟨c.val, by omega⟩
          let pr := negacyclicMul2p15Spec pA pB
          let ad := negacyclicAdd2p15Spec x.2.2.2.1 pr
          (pA, pB, pr, ad, ad, x.2.2.2.2.2))
          (s.2.1, s.2.2.1, s.2.2.2.1, fun _ => (0 : Crypto.Word), s.2.2.2.2.2.1, ())
        (setPolyBlock2p15 r ⟨c.val, by omega⟩ inner.2.2.2.1 s.1, inner)) st0).1 =
      fun idx : Fin (u * u * 256) =>
        if idx.val / 256 / u = r.val ∧ idx.val / 256 % u < m then matMul2p15Spec u A B idx
        else st0.1 idx := by
    intro r m; induction m with
    | zero => intro _ st0; funext idx; simp
    | succ c ih =>
      intro hc st0
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      set prev := Fin.foldl c (fun s (c' : Fin c) =>
        let inner := Fin.foldl u (fun x (t : Fin u) =>
          let pA := getPolyBlock2p15 A r t
          let pB := getPolyBlock2p15 B t ⟨c'.val, by omega⟩
          let pr := negacyclicMul2p15Spec pA pB
          let ad := negacyclicAdd2p15Spec x.2.2.2.1 pr
          (pA, pB, pr, ad, ad, x.2.2.2.2.2))
          (s.2.1, s.2.2.1, s.2.2.2.1, fun _ => (0 : Crypto.Word), s.2.2.2.2.2.1, ())
        (setPolyBlock2p15 r ⟨c'.val, by omega⟩ inner.2.2.2.1 s.1, inner)) st0
      have hacc := htloop r ⟨c, hc⟩
        (prev.2.1, prev.2.2.1, prev.2.2.2.1, fun _ => (0 : Crypto.Word), prev.2.2.2.2.2.1, ()) u le_rfl
      rw [hacc, ih (by omega) st0]
      funext idx
      dsimp only [setPolyBlock2p15]
      have hu0 : 0 < u := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
      by_cases hblk : idx.val / 256 = r.val * u + c
      · have hdiv : idx.val / 256 / u = r.val := by
          rw [hblk, mul_comm r.val u, Nat.mul_add_div hu0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmod : idx.val / 256 % u = c := by
          rw [hblk, mul_comm r.val u, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left hblk, ite_eq_left ⟨hdiv, by rw [hmod]; omega⟩]
        dsimp only [matMul2p15Spec, matMul2p15Block]
        have hsymm : finProdFinEquiv.symm ⟨idx.val / 256, by omega⟩ = (r, ⟨c, hc⟩) := by
          apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]
          apply Fin.ext; dsimp [finProdFinEquiv]; rw [hblk]; ring
        rw [hsymm]
      · rw [ite_eq_right hblk]
        have hne : ¬(idx.val / 256 / u = r.val ∧ idx.val / 256 % u = c) := by
          rintro ⟨hd, hm⟩; apply hblk
          have := Nat.div_add_mod (idx.val / 256) u
          rw [hd, hm] at this; nlinarith
        by_cases hprev : idx.val / 256 / u = r.val ∧ idx.val / 256 % u < c
        · rw [ite_eq_left hprev, ite_eq_left ⟨hprev.1, Nat.lt_succ_of_lt hprev.2⟩]
        · have hprev' : ¬(idx.val / 256 / u = r.val ∧ idx.val / 256 % u < c + 1) := by
            rintro ⟨h1, h2⟩; apply hprev; refine ⟨h1, ?_⟩
            by_cases hmc : idx.val / 256 % u = c
            · exact absurd ⟨h1, hmc⟩ hne
            · omega
          rw [ite_eq_right hprev, ite_eq_right hprev']
  have hrow : ∀ (m : ℕ) (hm : m ≤ u)
      (st0 : (Fin (u * u * 256) → Crypto.Word) ×
             (Fin 256 → Crypto.Word) × (Fin 256 → Crypto.Word) × (Fin 256 → Crypto.Word) ×
             (Fin 256 → Crypto.Word) × (Fin 256 → Crypto.Word) × Unit),
      (Fin.foldl m (fun s (r : Fin m) =>
        Fin.foldl u (fun s1 (c : Fin u) =>
          let inner := Fin.foldl u (fun x (t : Fin u) =>
            let pA := getPolyBlock2p15 A ⟨r.val, by omega⟩ t
            let pB := getPolyBlock2p15 B t c
            let pr := negacyclicMul2p15Spec pA pB
            let ad := negacyclicAdd2p15Spec x.2.2.2.1 pr
            (pA, pB, pr, ad, ad, x.2.2.2.2.2))
            (s1.2.1, s1.2.2.1, s1.2.2.2.1, fun _ => (0 : Crypto.Word), s1.2.2.2.2.2.1, ())
          (setPolyBlock2p15 ⟨r.val, by omega⟩ c inner.2.2.2.1 s1.1, inner)) s) st0).1 =
      fun idx : Fin (u * u * 256) =>
        if idx.val / 256 / u < m then matMul2p15Spec u A B idx else st0.1 idx := by
    intro m; induction m with
    | zero => intro _ st0; funext idx; simp
    | succ r ih =>
      intro hr st0
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [hcol ⟨r, hr⟩ u le_rfl, ih (by omega) st0]
      funext idx
      have hu0 : 0 < u := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
      have hmod_lt : idx.val / 256 % u < u := Nat.mod_lt _ hu0
      by_cases hdr : idx.val / 256 / u = r
      · simp [hdr, hmod_lt]
      · by_cases hlt : idx.val / 256 / u < r
        · simp [hdr, hlt, Nat.lt_succ_of_lt hlt]
        · have hge : ¬(idx.val / 256 / u < r + 1) := by omega
          simp [hdr, hlt, hge]
  set F := Fin.foldl u (fun s (r : Fin u) =>
      Fin.foldl u (fun s1 (c : Fin u) =>
        let inner := Fin.foldl u (fun x (t : Fin u) =>
          let pA := getPolyBlock2p15 A r t
          let pB := getPolyBlock2p15 B t c
          let pr := negacyclicMul2p15Spec pA pB
          let ad := negacyclicAdd2p15Spec x.2.2.2.1 pr
          (pA, pB, pr, ad, ad, x.2.2.2.2.2))
          (s1.2.1, s1.2.2.1, s1.2.2.2.1, fun _ => (0 : Crypto.Word), s1.2.2.2.2.2.1, ())
        (setPolyBlock2p15 r c inner.2.2.2.1 s1.1, inner)) s) (out, blkA, blkB, prod, acc, tmp, ())
  have hfull : F.1 = matMul2p15Spec u A B := by
    funext idx
    have := congrFun (hrow u le_rfl (out, blkA, blkB, prod, acc, tmp, ())) idx
    have hblk : idx.val / 256 < u * u := by omega
    have hdiv : idx.val / 256 / u < u := Nat.div_lt_of_lt_mul hblk
    simpa [F, hdiv] using this
  refine ⟨F.2.1, F.2.2.1, F.2.2.2.1, F.2.2.2.2.1, F.2.2.2.2.2.1, ?_⟩
  run_proc [matMul2p15Proc, den_zeroVecProc, den_readPolyBlock2p15Proc,
    den_writePolyBlock2p15Proc, den_negacyclicMul2p15Proc,
    den_negacyclicAdd2p15Proc, den_copyVecProc]
  rw [← hfull]
  rfl

end QL.MLKEMn256

end
