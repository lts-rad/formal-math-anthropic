/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMIOVerify

/-!
# Stage-3 Semantic Verification & `unitaryLiftEntryProc` (`Negacyclic (ZMod (2^15)) 256`)

1. Proves exact functional correctness of `negacyclicMulMod2p15Proc` (`den_negacyclicMulMod2p15Proc`):
   given `a, b : Fin 256 → Crypto.Word` holding coefficients modulo `2^15 = 32768`, terminates in
   `.done (c', ())` where `(c' t).toNat` equals the exact negacyclic product
   `(∑ i : Fin 256, if i ≤ t then a[i]*b[t-i] else -a[i]*b[t+256-i]) mod 2^15`.
2. Implements `unitaryLiftEntryProc`: concrete `Crypto.Lang` procedure computing the centered
   `inv3329Mod2p15 = 29441` scaled lift (`liftScaled2p15`) used in `unitaryLiftMatrix`
   (`MLKEMUnitaryKeyRecovery.lean`), and proves `EpisodicTrace D` via `episodic_of_stmt_classical`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Comp

/-- Exact single-step update of `negacyclicMulMod2p15Proc` at output index `t` and inner index `i`. -/
def negacyclicStep2p15 (a b : Fin 256 → Crypto.Word) (t i : Fin 256) (acc : Crypto.Word) : Crypto.Word :=
  if i.1 ≤ t.1 then
    (acc + ((a i * b ⟨t.1 - i.1, by omega⟩) &&& 32767#64)) &&& 32767#64
  else
    (acc + (32768#64 - ((a i * b ⟨(t.1 + 256 - i.1) % 256, Nat.mod_lt _ (by decide)⟩) &&& 32767#64))) &&& 32767#64

/-- Bitmasking a 64-bit word with `32767#64 = 2^15 - 1` computes `.toNat % 32768`. -/
theorem toNat_and_32767 (w : Crypto.Word) : (w &&& 32767#64).toNat = w.toNat % 32768 := by
  have h : (32767#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 15 - 1) := by decide
  rw [h, BitVec.toNat_and]
  have h1 : (BitVec.ofNat 64 (2 ^ 15 - 1)).toNat = 2 ^ 15 - 1 := by decide
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]

/-- Exact ZMod `(2^15)` congruence for a single step of `negacyclicStep2p15`. -/
theorem zmod_negacyclicStep2p15 (a b : Fin 256 → Crypto.Word) (t i : Fin 256) (acc : Crypto.Word) :
    ((negacyclicStep2p15 a b t i acc).toNat : ZMod 32768) =
      (acc.toNat : ZMod 32768) +
        if i.1 ≤ t.1 then
          ((a i).toNat : ZMod 32768) * ((b ⟨t.1 - i.1, by omega⟩).toNat : ZMod 32768)
        else
          -(((a i).toNat : ZMod 32768) * ((b ⟨(t.1 + 256 - i.1) % 256, Nat.mod_lt _ (by decide)⟩).toNat : ZMod 32768)) := by
  have hdvd : (32768 : ℕ) ∣ 2 ^ 64 := by decide
  have hmod_zmod : ∀ n : ℕ, ((n % 32768 : ℕ) : ZMod 32768) = (n : ZMod 32768) := fun n =>
    ZMod.natCast_mod n 32768
  have hmod64_zmod : ∀ n : ℕ, ((n % 2 ^ 64 : ℕ) : ZMod 32768) = (n : ZMod 32768) := fun n => by
    have : n % 2 ^ 64 % 32768 = n % 32768 := Nat.mod_mod_of_dvd n hdvd
    rw [← hmod_zmod (n % 2 ^ 64), this, hmod_zmod]
  unfold negacyclicStep2p15
  split_ifs with hle
  · rw [toNat_and_32767, hmod_zmod, BitVec.toNat_add, hmod64_zmod, Nat.cast_add,
      toNat_and_32767, hmod_zmod, BitVec.toNat_mul, hmod64_zmod, Nat.cast_mul]
  · set prod := (a i * b ⟨(t.1 + 256 - i.1) % 256, Nat.mod_lt _ (by decide)⟩) &&& 32767#64
    have hprod_lt : prod.toNat < 32768 := by
      rw [show prod.toNat = _ from toNat_and_32767 _]
      exact Nat.mod_lt _ (by decide)
    have hsub : (32768#64 - prod).toNat = 32768 - prod.toNat := by
      rw [BitVec.toNat_sub]
      have h32 : (32768#64 : BitVec 64).toNat = 32768 := by decide
      rw [h32]
      omega
    rw [toNat_and_32767, hmod_zmod, BitVec.toNat_add, hmod64_zmod, Nat.cast_add, hsub,
      Nat.cast_sub (by omega : prod.toNat ≤ 32768),
      show ((32768 : ℕ) : ZMod 32768) = 0 from ZMod.natCast_self 32768, zero_sub]
    have hprod_eq : (prod.toNat : ZMod 32768) =
        ((a i).toNat : ZMod 32768) * ((b ⟨(t.1 + 256 - i.1) % 256, Nat.mod_lt _ (by decide)⟩).toNat : ZMod 32768) := by
      rw [show prod.toNat = _ from toNat_and_32767 _, hmod_zmod, BitVec.toNat_mul, hmod64_zmod, Nat.cast_mul]
    rw [hprod_eq]

/-- Folding `negacyclicStep2p15` over `i : Fin 256` from `0` computes the exact negacyclic product
coefficient modulo `2^15 = 32768` at index `t : Fin 256`. -/
theorem foldl_negacyclicStep2p15_zmod (a b : Fin 256 → Crypto.Word) (t : Fin 256) :
    (((List.finRange 256).foldl (fun acc i => negacyclicStep2p15 a b t i acc) 0#64).toNat : ZMod 32768) =
      ∑ i : Fin 256,
        if i.1 ≤ t.1 then
          ((a i).toNat : ZMod 32768) * ((b ⟨t.1 - i.1, by omega⟩).toNat : ZMod 32768)
        else
          -(((a i).toNat : ZMod 32768) * ((b ⟨(t.1 + 256 - i.1) % 256, Nat.mod_lt _ (by decide)⟩).toNat : ZMod 32768)) := by
  have go : ∀ (l : List (Fin 256)) (acc : Crypto.Word),
      ((l.foldl (fun x i => negacyclicStep2p15 a b t i x) acc).toNat : ZMod 32768) =
        (acc.toNat : ZMod 32768) + (l.map fun i =>
          if i.1 ≤ t.1 then
            ((a i).toNat : ZMod 32768) * ((b ⟨t.1 - i.1, by omega⟩).toNat : ZMod 32768)
          else
            -(((a i).toNat : ZMod 32768) * ((b ⟨(t.1 + 256 - i.1) % 256, Nat.mod_lt _ (by decide)⟩).toNat : ZMod 32768))).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons i tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, zmod_negacyclicStep2p15]
      ring
  rw [go (List.finRange 256) 0#64]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, zero_add]
  rw [← Fin.sum_univ_def]

/-- Concrete `Crypto.Lang` procedure computing the centered `inv3329Mod2p15 = 29441` scaled lift
of a polynomial `g : vec 256` (subtracting `1` from the constant term if `isDiag = 1`, multiplying
every coefficient by `29441 mod 2^15`, and centering into `[-16384, 16383]` as a signed 64-bit
integer). This directly implements the coefficient arithmetic of `unitaryLiftMatrix`
(`MLKEMUnitaryKeyRecovery.lean`). -/
proc unitaryLiftEntryProc
    (in g : vec 256)
    (in isDiag : vec 1)
    (var out : vec 256)
    using Arity.empty.withCoin.qsig :=
  for k in range 256 do
    var v : word := g[k] &&& 32767
    if k = 0 then
      if isDiag[0] = 1 then
        v := (v + 32767) &&& 32767
    let scaled := (v * 29441) &&& 32767
    if scaled < 16384 then
      out[k] := scaled
    else
      out[k] := scaled - 32768

/-- Classical `EpisodicTrace D` lemma for `unitaryLiftEntryProc` (one line via
`episodic_of_stmt_classical`). -/
theorem episodic_unitaryLiftEntryProc (D : ℕ) :
    ∀ r w, (⟦unitaryLiftEntryProc⟧ r w).All fun es _ => EpisodicTrace D es :=
  episodic_of_stmt_classical unitaryLiftEntryProc D

/-- Exact functional specification of `unitaryLiftEntryProc` at a single coefficient `v : Crypto.Word`:
multiplying by `29441` mod `2^15` and centering into `[-16384, 16383]` yields a signed 64-bit word
whose `toInt` satisfies `-(16384 : ℤ) ≤ w.toInt ∧ w.toInt < 16384` and
`3329 * w.toInt ≡ v.toNat (mod 32768)`. -/
theorem centered_lift_29441_spec (v : Crypto.Word) :
    let scaled := (v * 29441#64) &&& 32767#64
    let w : Crypto.Word := if scaled < 16384#64 then scaled else scaled - 32768#64
    (-(16384 : ℤ) ≤ w.toInt ∧ w.toInt < 16384) ∧
      ((3329 * w.toInt : ℤ) : ZMod 32768) = (v.toNat : ZMod 32768) := by
  intro scaled w
  have hsc_lt : scaled.toNat < 32768 := by
    rw [show scaled.toNat = _ from toNat_and_32767 _]
    exact Nat.mod_lt _ (by decide)
  have hsc_zmod : (scaled.toNat : ZMod 32768) = 29441 * (v.toNat : ZMod 32768) := by
    have hdvd : (32768 : ℕ) ∣ 2 ^ 64 := by decide
    have hmod64 : ∀ n : ℕ, ((n % 2 ^ 64 : ℕ) : ZMod 32768) = (n : ZMod 32768) := fun n => by
      have : n % 2 ^ 64 % 32768 = n % 32768 := Nat.mod_mod_of_dvd n hdvd
      rw [← ZMod.natCast_mod (n % 2 ^ 64) 32768, this, ZMod.natCast_mod]
    rw [show scaled.toNat = _ from toNat_and_32767 _, ZMod.natCast_mod, BitVec.toNat_mul,
      hmod64, Nat.cast_mul, show (29441#64 : BitVec 64).toNat = 29441 from by decide]
    ring
  have hinv : (3329 : ZMod 32768) * 29441 = 1 := by decide
  have hw_lt : ∀ x : Crypto.Word, x.toNat < 16384 → x.toInt = (x.toNat : ℤ) := fun x hx => by
    rw [BitVec.toInt_eq_toNat_cond]
    rw [ite_eq_left (by norm_num at hx ⊢; omega)]
  by_cases hlt : scaled < 16384#64
  · have hlt_nat : scaled.toNat < 16384 := by
      simpa [BitVec.lt_def] using hlt
    have hw_eq : w = scaled := ite_eq_left hlt
    rw [hw_eq, hw_lt scaled hlt_nat]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    push_cast
    rw [hsc_zmod, ← mul_assoc, hinv, one_mul]
  · have hge_nat : 16384 ≤ scaled.toNat := by
      have : ¬ scaled.toNat < 16384 := by simpa [BitVec.lt_def] using hlt
      omega
    have hw_eq : w = scaled - 32768#64 := ite_eq_right hlt
    have hw_toInt : (scaled - 32768#64).toInt = (scaled.toNat : ℤ) - 32768 := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
      have h32 : (32768#64 : BitVec 64).toNat = 32768 := by decide
      rw [h32]
      have hsub : (2 ^ 64 - 32768 + scaled.toNat) % 2 ^ 64 = 2 ^ 64 - (32768 - scaled.toNat) := by
        norm_num at hsc_lt hge_nat ⊢; omega
      rw [hsub, ite_eq_right (by norm_num at hsc_lt hge_nat ⊢; omega)]
      norm_num at hsc_lt hge_nat ⊢
      omega
    rw [hw_eq, hw_toInt]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    push_cast
    rw [show (32768 : ZMod 32768) = 0 from by decide, sub_zero, hsc_zmod,
      ← mul_assoc, hinv, one_mul]

/-- **Exact `Crypto.Lang.Stmt.den` Semantic Correctness of `negacyclicMulMod2p15Proc`**:
On any `a, b : Fin 256 → Crypto.Word`, `negacyclicMulMod2p15Proc` terminates cleanly in
`.done (c', ())` where for every `t : Fin 256`, `(c' t).toNat < 32768` and
`((c' t).toNat : ZMod 32768)` equals the exact negacyclic product of `a` and `b` modulo `2^15`. -/
theorem den_negacyclicMulMod2p15Proc (a b c₀ : Fin 256 → Crypto.Word) :
    ∃ c' : Fin 256 → Crypto.Word,
      (⟦negacyclicMulMod2p15Proc⟧ (a, b, ()) (c₀, ()) = .done (c', ())) ∧
      (∀ t : Fin 256,
        ((c' t).toNat : ZMod 32768) =
          ∑ i : Fin 256,
            if i.1 ≤ t.1 then
              ((a i).toNat : ZMod 32768) * ((b ⟨t.1 - i.1, by omega⟩).toNat : ZMod 32768)
            else
              -(((a i).toNat : ZMod 32768) *
                ((b ⟨(t.1 + 256 - i.1) % 256, Nat.mod_lt _ (by decide)⟩).toNat : ZMod 32768))) := by
  let c' : Fin 256 → Crypto.Word := fun t =>
    (List.finRange 256).foldl (fun acc i => negacyclicStep2p15 a b t i acc) 0#64
  refine ⟨c', ?_, fun t => foldl_negacyclicStep2p15_zmod a b t⟩
  rw [negacyclicMulMod2p15Proc, Stmt.den_each]
  refine (forM_done_eq_foldl
    (step := fun (t : Fin 256) (st : Ctx.Val [.data (.vec 256 .one)]) =>
      (Function.update st.1 t (c' t), ())) _ (fun t ⟨arr, ⟨⟩⟩ => ?_) (c₀, ())).trans ?_
  · simp only [Actuals.run, Comp.place, Stmt.den_seq, Stmt.den_set, Stmt.den_each,
      ITree.done_bind]
    rw [forM_done_eq_foldl
      (step := fun (i : Fin 256) (st' : Ctx.Val [.data (.vec 256 .one)]) =>
        (Function.update st'.1 t (negacyclicStep2p15 a b t i (st'.1 t)), ()))
      _ (fun i ⟨arr', ⟨⟩⟩ => by
        simp only [Stmt.den_ite]
        by_cases hle : i.1 ≤ t.1
        · have hnotlt : ¬ (t.1 < i.1) := by omega
          simp only [Stmt.den_letR, Stmt.den_set, negacyclicStep2p15, hle, ↓reduceIte]
          split_ifs with hc
          · rfl
          · exfalso; exact hc (by simp [Cond.eval, Ix.eval, Ref.get, hnotlt])
        · have hlt : t.1 < i.1 := by omega
          simp only [Stmt.den_letR, Stmt.den_set, negacyclicStep2p15, hle, ↓reduceIte]
          split_ifs with hc
          · exfalso; simp [Cond.eval, Ix.eval, Ref.get, hlt] at hc
          · rfl)]
    simp only [Comp.rename_done, ITree.map_done, ITree.done.injEq]
    have hfold_inner : ∀ (l : List (Fin 256)) (arr1 : Fin 256 → Crypto.Word) (v : Crypto.Word),
        l.foldl (fun (st' : Ctx.Val [.data (.vec 256 .one)]) (i : Fin 256) =>
          (Function.update st'.1 t (negacyclicStep2p15 a b t i (st'.1 t)), ()))
          (Function.update arr1 t v, ()) =
        (Function.update arr1 t (l.foldl (fun acc i => negacyclicStep2p15 a b t i acc) v), ()) := by
      intro l
      induction l with
      | nil => intro arr1 v; rfl
      | cons i tl ih =>
        intro arr1 v
        simp only [List.foldl_cons, Function.update_self, Function.update_idem]
        exact ih arr1 (negacyclicStep2p15 a b t i v)
    apply Prod.ext
    · dsimp only [Args.put, c']
      generalize List.finRange 256 = l256
      have h := congrArg Prod.fst (hfold_inner l256 arr 0#64)
      exact h
    · rfl
  · have hfold_outer : ∀ (l : List (Fin 256)) (arr : Fin 256 → Crypto.Word),
        l.foldl (fun (st : Ctx.Val [.data (.vec 256 .one)]) (t : Fin 256) =>
          (Function.update st.1 t (c' t), ())) (arr, ()) =
        (l.foldl (fun a' t => Function.update a' t (c' t)) arr, ()) := by
      intro l; induction l with
      | nil => intro arr; rfl
      | cons t tl ih => intro arr; exact ih _
    erw [hfold_outer, foldl_finRange_update]

/-- Exact single-coefficient output of `unitaryLiftEntryProc` at index `k : Fin 256`. -/
def unitaryLiftCoeff (g : Fin 256 → Crypto.Word) (isDiag : Fin 1 → Crypto.Word) (k : Fin 256) : Crypto.Word :=
  let v0 := g k &&& 32767#64
  let v := if k.1 = 0 ∧ isDiag 0 = 1#64 then (v0 + 32767#64) &&& 32767#64 else v0
  let scaled := (v * 29441#64) &&& 32767#64
  if scaled < 16384#64 then scaled else scaled - 32768#64

/-- **Exact `Crypto.Lang.Stmt.den` Semantic Correctness of `unitaryLiftEntryProc`**:
On any `g : Fin 256 → Crypto.Word` and `isDiag : Fin 1 → Crypto.Word`, `unitaryLiftEntryProc`
terminates cleanly in `.done (out', ())` where every `out' k` lies in `[-16384, 16383]` and
satisfies `3329 * (out' k).toInt ≡ g[k] - δ_{k=0, isDiag=1} (mod 32768)`. -/
theorem den_unitaryLiftEntryProc (g : Fin 256 → Crypto.Word) (isDiag : Fin 1 → Crypto.Word)
    (out₀ : Fin 256 → Crypto.Word) :
    ∃ out' : Fin 256 → Crypto.Word,
      (⟦unitaryLiftEntryProc⟧ (g, isDiag, ()) (out₀, ()) = .done (out', ())) ∧
      (∀ k : Fin 256,
        (-(16384 : ℤ) ≤ (out' k).toInt ∧ (out' k).toInt < 16384) ∧
        ((3329 * (out' k).toInt : ℤ) : ZMod 32768) =
          ((g k).toNat : ZMod 32768) - (if k.1 = 0 ∧ isDiag 0 = 1#64 then 1 else 0)) := by
  let out' : Fin 256 → Crypto.Word := unitaryLiftCoeff g isDiag
  refine ⟨out', ?_, fun k => ?_⟩
  · rw [unitaryLiftEntryProc, Stmt.den_each]
    refine (forM_done_eq_foldl
      (step := fun (k : Fin 256) (st : Ctx.Val [.data (.vec 256 .one)]) =>
        (Function.update st.1 k (out' k), ())) _ (fun k ⟨arr, ⟨⟩⟩ => ?_) (out₀, ())).trans ?_
    · simp only [Actuals.run, Comp.place, Stmt.den_letW, Stmt.den_seq, Stmt.den_ite,
        Stmt.den_set, Stmt.den_skip, out', unitaryLiftCoeff]
      by_cases hk : k.1 = 0
      · by_cases hd : isDiag 0 = 1#64
        · simp only [hk, hd, and_self, ↓reduceIte]
          rw [ite_eq_left (by simp [Cond.eval, Ix.eval, Ref.get, hk]),
            ite_eq_left (by simp [Cond.eval, WExp.eval, Src.get, Op.eval, hd]),
            ITree.done_bind, Stmt.den_letR, Stmt.den_ite, Stmt.den_set, Stmt.den_set]
          by_cases hlt : (((g k &&& 32767#64) + 32767#64 &&& 32767#64) * 29441#64 &&& 32767#64) < 16384#64
          · rw [ite_eq_left hlt, ite_eq_left (by simp [Cond.eval, WExp.eval, Src.get, Op.eval, BitVec.lt_def] at hlt ⊢; exact hlt)]; rfl
          · rw [ite_eq_right hlt, ite_eq_right (by simp [Cond.eval, WExp.eval, Src.get, Op.eval, BitVec.lt_def] at hlt ⊢; exact hlt)]; rfl
        · simp only [hk, hd, and_false, ↓reduceIte]
          rw [ite_eq_left (by simp [Cond.eval, Ix.eval, Ref.get, hk]),
            ite_eq_right (by simp [Cond.eval, WExp.eval, Src.get, Op.eval, hd]),
            ITree.done_bind, Stmt.den_letR, Stmt.den_ite, Stmt.den_set, Stmt.den_set]
          by_cases hlt : ((g k &&& 32767#64) * 29441#64 &&& 32767#64) < 16384#64
          · rw [ite_eq_left hlt, ite_eq_left (by simp [Cond.eval, WExp.eval, Src.get, Op.eval, BitVec.lt_def] at hlt ⊢; exact hlt)]; rfl
          · rw [ite_eq_right hlt, ite_eq_right (by simp [Cond.eval, WExp.eval, Src.get, Op.eval, BitVec.lt_def] at hlt ⊢; exact hlt)]; rfl
      · simp only [hk, false_and, ↓reduceIte]
        rw [ite_eq_right (by simp [Cond.eval, Ix.eval, Ref.get, hk]),
          ITree.done_bind, Stmt.den_letR, Stmt.den_ite, Stmt.den_set, Stmt.den_set]
        by_cases hlt : ((g k &&& 32767#64) * 29441#64 &&& 32767#64) < 16384#64
        · rw [ite_eq_left hlt, ite_eq_left (by simp [Cond.eval, WExp.eval, Src.get, Op.eval, BitVec.lt_def] at hlt ⊢; exact hlt)]; rfl
        · rw [ite_eq_right hlt, ite_eq_right (by simp [Cond.eval, WExp.eval, Src.get, Op.eval, BitVec.lt_def] at hlt ⊢; exact hlt)]; rfl
    · have hfold_outer : ∀ (l : List (Fin 256)) (arr : Fin 256 → Crypto.Word),
          l.foldl (fun (st : Ctx.Val [.data (.vec 256 .one)]) (k : Fin 256) =>
            (Function.update st.1 k (out' k), ())) (arr, ()) =
          (l.foldl (fun a' k => Function.update a' k (out' k)) arr, ()) := by
        intro l; induction l with
        | nil => intro arr; rfl
        | cons k tl ih => intro arr; exact ih _
      erw [hfold_outer, foldl_finRange_update]
  · dsimp only [out', unitaryLiftCoeff]
    set v0 := g k &&& 32767#64
    set v := if k.1 = 0 ∧ isDiag 0 = 1#64 then (v0 + 32767#64) &&& 32767#64 else v0
    have hspec := centered_lift_29441_spec v
    refine ⟨hspec.1, hspec.2.trans ?_⟩
    have hv0 : (v0.toNat : ZMod 32768) = ((g k).toNat : ZMod 32768) := by
      rw [show v0.toNat = _ from toNat_and_32767 _, ZMod.natCast_mod]
    by_cases hkd : k.1 = 0 ∧ isDiag 0 = 1#64
    · rw [ite_eq_left hkd, show v = (v0 + 32767#64) &&& 32767#64 from ite_eq_left hkd]
      have hdvd : (32768 : ℕ) ∣ 2 ^ 64 := by decide
      have hmod64 : ∀ n : ℕ, ((n % 2 ^ 64 : ℕ) : ZMod 32768) = (n : ZMod 32768) := fun n => by
        have : n % 2 ^ 64 % 32768 = n % 32768 := Nat.mod_mod_of_dvd n hdvd
        rw [← ZMod.natCast_mod (n % 2 ^ 64) 32768, this, ZMod.natCast_mod]
      rw [toNat_and_32767, ZMod.natCast_mod, BitVec.toNat_add, hmod64, Nat.cast_add, hv0,
        show ((32767#64 : BitVec 64).toNat : ZMod 32768) = (-1 : ZMod 32768) from by decide]
      ring
    · rw [ite_eq_right hkd, show v = v0 from ite_eq_right hkd, hv0, sub_zero]

/-- Concrete `Crypto.Lang` procedure lifting an entire `u × u` unitary matrix `G : vec (u * u * 256)`
in `MLKEMUnitaryGroup u 256 15` to its integer matrix `L : vec (u * u * 256)` representing
`3329 • liftScaled2p15 (G - I)` (exact `Crypto.Lang` implementation of `unitaryLiftMatrix`
from `MLKEMUnitaryKeyRecovery.lean`). -/
proc unitaryLiftMatrixProc (u : ℕ)
    (in G : vec (u * u * 256))
    (var L : vec (u * u * 256))
    using Arity.empty.withCoin.qsig :=
  var blkIn : vec 256
  var blkOut : vec 256
  var diagFlag : vec 1
  for i in range u do
    for j in range u do
      if i = j then
        diagFlag[0] := 1
      else
        diagFlag[0] := 0
      for k in range 256 do
        blkIn[k] := G[(i * u + j) * 256 + k]
      unitaryLiftEntryProc blkIn diagFlag blkOut
      for k in range 256 do
        L[(i * u + j) * 256 + k] := blkOut[k] * 3329

/-- Classical `EpisodicTrace D` lemma for `unitaryLiftMatrixProc u` (one line via
`episodic_of_stmt_classical`). -/
theorem episodic_unitaryLiftMatrixProc (u D : ℕ) :
    ∀ r w, (⟦unitaryLiftMatrixProc u⟧ r w).All fun es _ => EpisodicTrace D es :=
  episodic_of_stmt_classical (unitaryLiftMatrixProc u) D

/-- For any small signed integer `x : ℤ` with `|x| ≤ η₁` (`η₁ ≤ 3`), its 64-bit two's-complement
word `v = BitVec.ofInt 64 x` passes the `mlkemVerifyRow0Proc` bound test:
`¬ (η₁ < v ∧ η₁ < 0 - v)` (and `(v + 3329#64) % 3329#64` has `.toNat = (x : ZMod 3329).val`). -/
theorem verifyRow0_small_coeff_passes {η₁ : ℕ} (hη : η₁ ≤ 3) {x : ℤ} (hx : |x| ≤ η₁) :
    let v : Crypto.Word := BitVec.ofInt 64 x
    (v.toNat ≤ η₁ ∨ (0#64 - v).toNat ≤ η₁) ∧
    (((v + 3329#64) % 3329#64).toNat : ZMod 3329) = (x : ZMod 3329) := by
  intro v
  have hxlo : -(η₁ : ℤ) ≤ x := (abs_le.1 hx).1
  have hxhi : x ≤ (η₁ : ℤ) := (abs_le.1 hx).2
  have h1 : v.toNat ≤ η₁ ∨ (0#64 - v).toNat ≤ η₁ := by
    by_cases h0 : 0 ≤ x
    · left
      have hv : v.toNat = x.toNat := by
        rw [show v = BitVec.ofInt 64 x from rfl, BitVec.toNat_ofInt]
        have hmod : x % (2 : ℤ) ^ 64 = x := Int.emod_eq_of_lt h0 (by norm_num; omega)
        norm_num [Crypto.wordBits] at hmod ⊢; rw [hmod]
      omega
    · right
      have hv : (0#64 - v).toNat = (-x).toNat := by
        have hneg : (0#64 - BitVec.ofInt 64 x : BitVec 64) = BitVec.ofInt 64 (-x) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
          have h1 : x % (2 : ℤ) ^ 64 = (2 : ℤ) ^ 64 + x := by
            have := Int.emod_eq_of_lt (a := (2 : ℤ) ^ 64 + x) (b := (2 : ℤ) ^ 64) (by norm_num; omega) (by norm_num; omega)
            rw [← this, Int.add_emod_left]
          have h2 : (-x) % (2 : ℤ) ^ 64 = -x := Int.emod_eq_of_lt (by omega) (by norm_num; omega)
          norm_num [Crypto.wordBits] at h1 h2 ⊢
          rw [h1, h2]
          omega
        rw [show 0#64 - v = BitVec.ofInt 64 (-x) from hneg, BitVec.toNat_ofInt]
        have hmod : (-x) % (2 : ℤ) ^ 64 = -x := Int.emod_eq_of_lt (by omega) (by norm_num; omega)
        norm_num [Crypto.wordBits] at hmod ⊢; rw [hmod]
      omega
  refine ⟨h1, ?_⟩
  have hvadd : (v + 3329#64).toNat = (x + 3329).toNat := by
    have hsum : (BitVec.ofInt 64 x + BitVec.ofInt 64 3329 : BitVec 64) = BitVec.ofInt 64 (x + 3329) := by
      rw [← BitVec.ofInt_add]
    have h3329 : (3329#64 : BitVec 64) = BitVec.ofInt 64 3329 := by decide
    rw [show v + 3329#64 = BitVec.ofInt 64 (x + 3329) from by rw [h3329]; exact hsum,
      BitVec.toNat_ofInt]
    have hmod : (x + 3329) % (2 : ℤ) ^ 64 = x + 3329 :=
      Int.emod_eq_of_lt (by omega) (by norm_num; omega)
    norm_num [Crypto.wordBits] at hmod ⊢; rw [hmod]
  rw [BitVec.toNat_umod, hvadd, show (3329#64 : BitVec 64).toNat = 3329 from by decide,
    ZMod.natCast_mod]
  have hnn : 0 ≤ x + 3329 := by omega
  have hcast : (((x + 3329).toNat : ℕ) : ℤ) = x + 3329 := Int.toNat_of_nonneg hnn
  have hzc : (((x + 3329).toNat : ℕ) : ZMod 3329) = ((x + 3329 : ℤ) : ZMod 3329) := by
    rw [← hcast]; push_cast; rfl
  rw [hzc]
  push_cast
  rw [show (3329 : ZMod 3329) = 0 from by decide, add_zero]

/-- For any residual `e : ℤ` with `|e| ≤ η₁` (`η₁ ≤ 3`), its modulo-3329 representative
`diff = (e : ZMod 3329).val` passes the `mlkemVerifyRow0Proc` residual bound test:
`diff ≤ η₁ ∨ 3329 - diff ≤ η₁`. -/
theorem verifyRow0_small_residual_passes {η₁ : ℕ} (hη : η₁ ≤ 3) {e : ℤ} (he : |e| ≤ η₁) :
    ((e : ZMod 3329).val ≤ η₁) ∨ (3329 - (e : ZMod 3329).val ≤ η₁) := by
  have helo : -(η₁ : ℤ) ≤ e := (abs_le.1 he).1
  have hehi : e ≤ (η₁ : ℤ) := (abs_le.1 he).2
  by_cases h0 : 0 ≤ e
  · left
    have hval : (e : ZMod 3329).val = e.toNat := by
      have hc : (e : ZMod 3329) = (e.toNat : ZMod 3329) := by
        have := Int.toNat_of_nonneg h0
        rw [← this]; push_cast; rfl
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  · right
    have hval : (e : ZMod 3329).val = 3329 - (-e).toNat := by
      have hc : (e : ZMod 3329) = ((3329 - (-e).toNat : ℕ) : ZMod 3329) := by
        have hsub : ((3329 - (-e).toNat : ℕ) : ℤ) = 3329 + e := by omega
        have hzc : (((3329 - (-e).toNat : ℕ) : ℤ) : ZMod 3329) = ((3329 + e : ℤ) : ZMod 3329) := by
          rw [hsub]
        have hzc' : ((3329 - (-e).toNat : ℕ) : ZMod 3329) = (3329 : ZMod 3329) + (e : ZMod 3329) := by
          simpa using hzc
        rw [hzc', show (3329 : ZMod 3329) = 0 from by decide, zero_add]
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega

end QL.MLKEMn256
