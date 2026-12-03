/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMEpisodicMain

/-!
# End-to-End Semantic Verification of Stages 1 and 4 (`extractRow0Proc` and `encodeSecretProc`)

Proves the exact `Crypto.Lang.Stmt.den` functional specifications for:
1. `extractRow0Proc` (Stage 1): given `pk` holding `key.publicKey`, terminates cleanly in `.done`
   with `aRow` containing every low word of row `0` of `key.A` and `tRow` containing every low word
   of row `0` of `key.t`.
2. `encodeSecretProc` (Stage 4): given `sRow` holding `BitVec.ofInt 64 (s i j)` for any secret
   `s : Fin d → Fin 256 → ℤ` with `-(2^63) ≤ s i j < 2^63`, terminates cleanly in `.done out'`
   satisfying `Minimal.read 256 (Crypto.bitsOfWords _ out') i j = s i j` for all `i, j`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Comp

/-- Helper: if `body i a = .done (step i a)` for every `i : Fin n`, then `ITree.forM body init`
equals `.done ((List.finRange n).foldl (fun a i => step i a) init)`. -/
theorem forM_done_eq_foldl {S : ITree.Sig} {α : Type} {n : ℕ}
    (step : Fin n → α → α) (body : Fin n → α → ITree S α)
    (hstep : ∀ i a, body i a = .done (step i a)) (init : α) :
    Crypto.forM body init = .done ((List.finRange n).foldl (fun a i => step i a) init) := by
  have go : ∀ (l : List (Fin n)) (a : α),
      l.foldr (fun i k s => (body i s).bind k) .done a =
        .done (l.foldl (fun x i => step i x) a) := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons i tl ih =>
      intro a
      simp only [List.foldr_cons, List.foldl_cons, hstep i a, ITree.done_bind]
      exact ih (step i a)
  exact go (List.finRange n) init

/-- Updating an array `arr : Fin m → α` at every index `i : Fin m` in order `0, 1, ..., m - 1`
with value `val i` yields `val`. -/
theorem foldl_finRange_update {m : ℕ} {α : Type} (val : Fin m → α) (init : Fin m → α) :
    (List.finRange m).foldl (fun arr (i : Fin m) => Function.update arr i (val i)) init = val := by
  have go : ∀ (l : List (Fin m)) (arr : Fin m → α),
      (∀ i, i ∉ l → arr i = val i) →
      l.foldl (fun a i => Function.update a i (val i)) arr = val := by
    intro l
    induction l with
    | nil =>
      intro arr h
      funext i
      exact h i (by simp)
    | cons j tl ih =>
      intro arr h
      simp only [List.foldl_cons]
      refine ih (Function.update arr j (val j)) fun i hi => ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp only [Function.update_of_ne hij]
        exact h i (by simp [hij, hi])
  exact go (List.finRange m) init (fun i hi => absurd (List.mem_finRange i) hi)

/-- Updating an array `arr : Fin M → α` at distinct indices `idx : Fin m → Fin M` (injective)
with values `val : Fin m → α` sets every `idx i` to `val i` and leaves all other positions unchanged. -/
theorem foldl_finRange_update_inj {m M : ℕ} {α : Type} (idx : Fin m → Fin M)
    (hinj : Function.Injective idx) (val : Fin m → α) (init : Fin M → α) :
    let res := (List.finRange m).foldl (fun arr (i : Fin m) => Function.update arr (idx i) (val i)) init
    (∀ i : Fin m, res (idx i) = val i) ∧ (∀ k : Fin M, (∀ i, idx i ≠ k) → res k = init k) := by
  have go : ∀ (l : List (Fin m)) (arr : Fin M → α),
      (∀ i, i ∉ l → arr (idx i) = val i) →
      (∀ k, (∀ i, idx i ≠ k) → arr k = init k) →
      let res := l.foldl (fun a i => Function.update a (idx i) (val i)) arr
      (∀ i : Fin m, res (idx i) = val i) ∧ (∀ k : Fin M, (∀ i, idx i ≠ k) → res k = init k) := by
    intro l
    induction l with
    | nil =>
      intro arr h1 h2
      exact ⟨fun i => h1 i (by simp), h2⟩
    | cons j tl ih =>
      intro arr h1 h2
      simp only [List.foldl_cons]
      refine ih (Function.update arr (idx j) (val j)) (fun i hi => ?_) (fun k hk => ?_)
      · by_cases hij : i = j
        · subst hij; simp
        · have hne : idx i ≠ idx j := fun h => hij (hinj h)
          simp only [Function.update_of_ne hne]
          exact h1 i (by simp [hij, hi])
      · simp only [Function.update_of_ne (Ne.symm (hk j))]
        exact h2 k hk
  exact go (List.finRange m) init (fun i hi => absurd (List.mem_finRange i) hi) (fun _ _ => rfl)

/-- **Exact Semantic Correctness of `encodeSecretProc` (Stage 4)**:
Given any `s : Fin d → Fin 256 → ℤ` with `-(2^63) ≤ s i j < 2^63` stored in `sRow` as
`sRow ⟨i * 256 + j, _⟩ = BitVec.ofInt 64 (s i j)`, `encodeSecretProc d` terminates cleanly
in `.done (out', ())` where `Minimal.read 256 (Crypto.bitsOfWords _ out') i j = s i j` for all
`i : Fin d`, `j : Fin 256`. -/
theorem den_encodeSecretProc_read {d : ℕ} (s : Fin d → Fin 256 → ℤ)
    (hbound : ∀ i j, -(2 ^ 63 : ℤ) ≤ s i j ∧ s i j < 2 ^ 63)
    (sRow : Fin (d * 256) → Crypto.Word)
    (hsRow : ∀ (i : Fin d) (j : Fin 256),
      sRow ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩ = BitVec.ofInt 64 (s i j))
    (out₀ : Fin (mlkemSecretWords d) → Crypto.Word) :
    ∃ out' : Fin (mlkemSecretWords d) → Crypto.Word,
      (⟦encodeSecretProc d⟧ (sRow, ()) (out₀, ()) = .done (out', ())) ∧
      (∀ (i : Fin d) (j : Fin 256),
        Minimal.read 256
          (Crypto.bitsOfWords (Crypto.wordBits * 256 * (d * 256))
            (fun (idx : Fin (Crypto.words (Crypto.wordBits * 256 * (d * 256)))) =>
              out' ⟨idx.1, by
                have h : idx.1 < Crypto.words (Crypto.wordBits * 256 * (d * 256)) := idx.2
                simp only [Crypto.words, Crypto.wordBits, mlkemSecretWords] at h ⊢; omega⟩))
          i j = s i j) := by
  let writeBlock (k : Fin (d * 256)) (arr : Fin (mlkemSecretWords d) → Crypto.Word) :
      Fin (mlkemSecretWords d) → Crypto.Word :=
    let v := sRow k
    let ext := 0 - (v >>> 63)
    let arr1 := Function.update arr ⟨256 * k.1, by
      have hk := k.2; simp only [mlkemSecretWords]; omega⟩ v
    (List.finRange 255).foldl
      (fun a (w : Fin 255) =>
        Function.update a ⟨256 * k.1 + (w.1 + 1), by
          have hk := k.2; have hw := w.2; simp only [mlkemSecretWords]; omega⟩ ext)
      arr1
  let out' := (List.finRange (d * 256)).foldl (fun a k => writeBlock k a) out₀
  have hden : ⟦encodeSecretProc d⟧ (sRow, ()) (out₀, ()) = .done (out', ()) := by
    rw [encodeSecretProc, Stmt.den_each]
    refine (forM_done_eq_foldl (step := fun k st => (writeBlock k st.1, ())) _ (fun k ⟨arr, ⟨⟩⟩ => ?_) (out₀, ())).trans ?_
    · simp only [Actuals.run, Comp.place, Stmt.den_letR, Stmt.den_seq, Stmt.den_set, Stmt.den_each,
        ITree.done_bind, Comp.rename_done, ITree.map_done]
      rw [forM_done_eq_foldl
        (step := fun (w : Fin 255) (st' : (Fin (mlkemSecretWords d) → Crypto.Word) × Unit) =>
          (Function.update st'.1 ⟨256 * k.1 + (w.1 + 1), by
            have hk := k.2; have hw := w.2; simp only [mlkemSecretWords]; omega⟩
            (0 - (sRow k >>> 63)), ()))
        (hstep := fun w ⟨arr', ⟨⟩⟩ => rfl)]
      simp only [Comp.rename_done, ITree.map_done, ITree.done.injEq]
      have hfold_fst : ∀ (l : List (Fin 255)) (a : Fin (mlkemSecretWords d) → Crypto.Word),
          (l.foldl (fun (st' : (Fin (mlkemSecretWords d) → Crypto.Word) × Unit) (w : Fin 255) =>
            (Function.update st'.1 ⟨256 * k.1 + (w.1 + 1), by
              have hk := k.2; have hw := w.2; simp only [mlkemSecretWords]; omega⟩
              (0 - (sRow k >>> 63)), ())) (a, ())).1 =
          l.foldl (fun a' (w : Fin 255) =>
            Function.update a' ⟨256 * k.1 + (w.1 + 1), by
              have hk := k.2; have hw := w.2; simp only [mlkemSecretWords]; omega⟩
              (0 - (sRow k >>> 63))) a := by
        intro l
        induction l with
        | nil => intro a; rfl
        | cons w tl ih => intro a; exact ih _
      apply Prod.ext
      · dsimp only [Args.put, writeBlock]
        generalize List.finRange 255 = l255
        exact hfold_fst l255 _
      · rfl
    · congr 1
      have hfold_outer : ∀ (l : List (Fin (d * 256))) (a : Fin (mlkemSecretWords d) → Crypto.Word),
          l.foldl (fun (st : (Fin (mlkemSecretWords d) → Crypto.Word) × Unit) (k : Fin (d * 256)) =>
            (writeBlock k st.1, ())) (a, ()) =
          (l.foldl (fun a' k => writeBlock k a') a, ()) := by
        intro l
        induction l with
        | nil => intro a; rfl
        | cons k tl ih => intro a; exact ih _
      exact hfold_outer (List.finRange (d * 256)) out₀
  refine ⟨out', hden, ?_⟩
  -- Apply `read_signExt_words` to `out'`
  have hblocks : ∀ (k : Fin (d * 256)),
      out' ⟨256 * k.1, by have := k.2; simp only [mlkemSecretWords]; omega⟩ = sRow k ∧
      ∀ (w : Fin 255),
        out' ⟨256 * k.1 + (w.1 + 1), by have := k.2; have := w.2; simp only [mlkemSecretWords]; omega⟩ =
          0 - (sRow k >>> 63) := by
    have hwb : ∀ (k : Fin (d * 256)) (arr : Fin (mlkemSecretWords d) → Crypto.Word),
        (writeBlock k arr ⟨256 * k.1, by have := k.2; simp only [mlkemSecretWords]; omega⟩ = sRow k) ∧
        (∀ w : Fin 255,
          writeBlock k arr ⟨256 * k.1 + (w.1 + 1), by have := k.2; have := w.2; simp only [mlkemSecretWords]; omega⟩ =
            0 - (sRow k >>> 63)) ∧
        (∀ idx : Fin (mlkemSecretWords d), idx.1 / 256 ≠ k.1 → writeBlock k arr idx = arr idx) := by
      intro k arr
      let fIdx : Fin 255 → Fin (mlkemSecretWords d) := fun w =>
        ⟨256 * k.1 + (w.1 + 1), by have := k.2; have := w.2; simp only [mlkemSecretWords]; omega⟩
      have hfInj : Function.Injective fIdx := by
        intro w₁ w₂ h
        have hv : 256 * k.1 + (w₁.1 + 1) = 256 * k.1 + (w₂.1 + 1) := congrArg Fin.val h
        exact Fin.ext (by omega)
      have hfold := foldl_finRange_update_inj fIdx hfInj (fun _ => 0 - (sRow k >>> 63))
        (Function.update arr ⟨256 * k.1, by have := k.2; simp only [mlkemSecretWords]; omega⟩ (sRow k))
      refine ⟨?_, fun w => hfold.1 w, fun idx hidx => ?_⟩
      · have hne : ∀ w : Fin 255, fIdx w ≠ ⟨256 * k.1, by have := k.2; simp only [mlkemSecretWords]; omega⟩ := by
          intro w h; have := congrArg Fin.val h; dsimp [fIdx] at this; omega
        rw [show writeBlock k arr ⟨256 * k.1, _⟩ = _ from hfold.2 _ hne]
        simp
      · have hne1 : ∀ w : Fin 255, fIdx w ≠ idx := by
          intro w h; have hv := congrArg Fin.val h; dsimp [fIdx] at hv; have hw := w.2; omega
        have hne0 : idx ≠ ⟨256 * k.1, by have := k.2; simp only [mlkemSecretWords]; omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        rw [show writeBlock k arr idx = _ from hfold.2 idx hne1]
        simp [Function.update_of_ne hne0]
    have go : ∀ (l : List (Fin (d * 256))) (arr : Fin (mlkemSecretWords d) → Crypto.Word),
        (∀ k, k ∉ l →
          arr ⟨256 * k.1, by have := k.2; simp only [mlkemSecretWords]; omega⟩ = sRow k ∧
          ∀ w : Fin 255,
            arr ⟨256 * k.1 + (w.1 + 1), by have := k.2; have := w.2; simp only [mlkemSecretWords]; omega⟩ =
              0 - (sRow k >>> 63)) →
        ∀ k : Fin (d * 256),
          (l.foldl (fun a j => writeBlock j a) arr) ⟨256 * k.1, by have := k.2; simp only [mlkemSecretWords]; omega⟩ = sRow k ∧
          ∀ w : Fin 255,
            (l.foldl (fun a j => writeBlock j a) arr) ⟨256 * k.1 + (w.1 + 1), by have := k.2; have := w.2; simp only [mlkemSecretWords]; omega⟩ =
              0 - (sRow k >>> 63) := by
      intro l
      induction l with
      | nil => intro arr h k; exact h k (by simp)
      | cons j tl ih =>
        intro arr h
        simp only [List.foldl_cons]
        refine ih (writeBlock j arr) fun k hk => ?_
        by_cases hkj : k = j
        · subst hkj; exact ⟨(hwb k arr).1, (hwb k arr).2.1⟩
        · have hne0 : (256 * k.1) / 256 ≠ j.1 := by omega
          have hne1 : ∀ w : Fin 255, (256 * k.1 + (w.1 + 1)) / 256 ≠ j.1 := by
            intro w; have hw := w.2; omega
          have hprev := h k (by simp [hkj, hk])
          exact ⟨((hwb j arr).2.2 _ hne0).trans hprev.1,
            fun w => ((hwb j arr).2.2 _ (hne1 w)).trans (hprev.2 w)⟩
    exact go (List.finRange (d * 256)) out₀ (fun k hk => absurd (List.mem_finRange k) hk)
  refine read_signExt_words s hbound out' (fun i j => ?_) (fun i j w => ?_)
  · have h := (hblocks ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).1
    rw [hsRow i j] at h
    exact h
  · have h := (hblocks ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).2 w
    rw [hsRow i j] at h
    exact h

/-- **Exact Semantic Correctness of `extractRow0Proc` (Stage 1)**:
Given `key : Minimal.MLKEMLike.KeyCoins p 256 3329` (`1 ≤ p.rank`) loaded into `pk` as
`pk idx = key.publicKey.getD idx.1 0`, `extractRow0Proc` terminates cleanly in
`.done (aRow', tRow', ())` where:
- `aRow' ⟨j * 256 + k, _⟩ = BitVec.ofInt 64 (key.A 0 j k : ℕ)` for all `j : Fin p.rank, k : Fin 256`,
- `tRow' k = BitVec.ofInt 64 (key.t 0 k)` for all `k : Fin 256`. -/
theorem den_extractRow0Proc {p : Minimal.MLKEMLike.ParameterSet}
    (hd : 1 ≤ p.rank) (hdd : p.rank * 256 ≤ p.rank * p.rank * 256)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (pk : Fin (mlkemPubKeyWords p.rank) → Crypto.Word)
    (hpk : ∀ idx : Fin (mlkemPubKeyWords p.rank), pk idx = key.publicKey.getD idx.1 0)
    (aRow₀ : Fin (p.rank * 256) → Crypto.Word)
    (tRow₀ : Fin 256 → Crypto.Word) :
    ∃ (aRow' : Fin (p.rank * 256) → Crypto.Word) (tRow' : Fin 256 → Crypto.Word),
      (⟦extractRow0Proc hd hdd⟧ (pk, ()) (aRow₀, tRow₀, ()) = .done (aRow', tRow', ())) ∧
      (∀ (j : Fin p.rank) (k : Fin 256),
        aRow' ⟨j.1 * 256 + k.1, by have := j.2; have := k.2; nlinarith⟩ =
          BitVec.ofInt 64 (key.A ⟨0, hd⟩ j k : ℕ)) ∧
      (∀ (k : Fin 256), tRow' k = BitVec.ofInt 64 (key.t ⟨0, hd⟩ k)) := by
  let aRow' : Fin (p.rank * 256) → Crypto.Word := fun i =>
    pk ⟨256 + 256 * i.1, by have := i.2; simp only [mlkemPubKeyWords]; nlinarith⟩
  let tRow' : Fin 256 → Crypto.Word := fun j =>
    pk ⟨256 + 256 * (p.rank * p.rank * 256) + 256 * j.1, by
      have := j.2; simp only [mlkemPubKeyWords]; nlinarith⟩
  have hden : ⟦extractRow0Proc hd hdd⟧ (pk, ()) (aRow₀, tRow₀, ()) = .done (aRow', tRow', ()) := by
    rw [extractRow0Proc, Stmt.den_seq, Stmt.den_each]
    have hfold1 : ∀ (l : List (Fin (p.rank * 256))) (a : Fin (p.rank * 256) → Crypto.Word),
        l.foldl (fun (st : Ctx.Val [.data (.vec (p.rank * 256) .one), .data (.vec 256 .one)]) i =>
          (Function.update st.1 i (aRow' i), st.2.1, ())) (a, tRow₀, ()) =
        (l.foldl (fun a' i => Function.update a' i (aRow' i)) a, tRow₀, ()) := by
      intro l; induction l with
      | nil => intro a; rfl
      | cons i tl ih => intro a; exact ih _
    have hfold2 : ∀ (l : List (Fin 256)) (t : Fin 256 → Crypto.Word),
        l.foldl (fun (st : Ctx.Val [.data (.vec (p.rank * 256) .one), .data (.vec 256 .one)]) j =>
          (st.1, Function.update st.2.1 j (tRow' j), ())) (aRow', t, ()) =
        (aRow', l.foldl (fun t' j => Function.update t' j (tRow' j)) t, ()) := by
      intro l; induction l with
      | nil => intro t; rfl
      | cons j tl ih => intro t; exact ih _
    rw [forM_done_eq_foldl (step := fun i st => (Function.update st.1 i (aRow' i), st.2.1, ()))
      _ (fun _ ⟨_, _, ⟨⟩⟩ => rfl)]
    rw [ITree.done_bind, Stmt.den_each]
    erw [hfold1, foldl_finRange_update]
    rw [forM_done_eq_foldl (step := fun j st => (st.1, Function.update st.2.1 j (tRow' j), ()))
      _ (fun _ ⟨_, _, ⟨⟩⟩ => rfl)]
    erw [hfold2, foldl_finRange_update]
  refine ⟨aRow', tRow', hden, fun j k => ?_, fun k => ?_⟩
  · dsimp only [aRow']
    rw [hpk, List.getD_eq_getElem?_getD, mlkemPublicKey_row0_A_lowWord key hd j k]
    rfl
  · dsimp only [tRow']
    rw [hpk, List.getD_eq_getElem?_getD, mlkemPublicKey_row0_t_lowWord key hd k]
    rfl

end QL.MLKEMn256
