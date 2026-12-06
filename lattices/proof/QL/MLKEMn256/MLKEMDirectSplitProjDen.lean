/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectSplitProjBridge

/-!
# Exact Existential-Free Denotational Semantics of the `Pair.splitProj` Loop

Using local `var` scratch buffers in `Crypto.Lang`, defines clean 2- and 3-`var` executable
procedures with **zero scratch variables in their signatures** and **exact, existential-free**
denotational proofs:

1. **`insertFirstFreeCleanProc`** & **`den_insertFirstFreeCleanProc`**: exact `insertFirstFree`
   with local `var insFlag : word`.
2. **`refineSlotCleanProc`** & **`den_refineSlotCleanProc`**: exact `refineSlotSpec` on
   `(var ps, var active)` with local scratch buffers.
3. **`splitByStepCleanProc`** & **`den_splitByStepCleanProc`**: exact `splitByStepSpec` on
   `(var ps, var active, var sumP)`.
4. **`splitProjLoopCleanProc`** & **`den_splitProjLoopCleanProc`**: exact `splitProjLoopSpec`
   on `(var ps, var active, var sumP)` over all `k` lifted generators `gs`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang QL Matrix

/-! ## 1. Helper Lemmas on `Fin.foldl` & `insertFirstFree` -/

private lemma foldl_setSlotMat' {m cap : ℕ} (ps : Fin (cap * (m * m)) → Crypto.Word)
    (j : Fin cap) (src : Fin (m * m) → Crypto.Word) :
    Fin.foldl (m * m) (fun (a : Fin (cap * (m * m)) → Crypto.Word) (idx : Fin (m * m)) =>
      Function.update a ⟨j.val * (m * m) + idx.val, by nlinarith [j.isLt, idx.isLt]⟩ (src idx)) ps =
      setSlotMat m cap ps j src := by
  by_cases hm0 : m * m = 0
  · funext k; rw [hm0, Nat.mul_zero] at k; exact Fin.elim0 k
  · have hm2 : 0 < m * m := Nat.pos_of_ne_zero hm0
    have hgen : ∀ (n : ℕ) (hn : n ≤ m * m),
        Fin.foldl n (fun (a : Fin (cap * (m * m)) → Crypto.Word) (idx : Fin n) =>
          Function.update a ⟨j.val * (m * m) + idx.val, by nlinarith [j.isLt, idx.isLt]⟩
            (src ⟨idx.val, by omega⟩)) ps =
        fun k =>
          if h : k.val / (m * m) = j.val ∧ k.val % (m * m) < n then
            src ⟨k.val % (m * m), Nat.mod_lt _ hm2⟩
          else ps k := by
      intro n; induction n with
      | zero => intro _; funext k; simp
      | succ s ih =>
        intro hs
        rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        funext k
        have hdiv : (j.val * (m * m) + s) / (m * m) = j.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hm2, Nat.div_eq_of_lt hs, Nat.add_zero]
        have hmod : (j.val * (m * m) + s) % (m * m) = s := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
        by_cases hk : k = ⟨j.val * (m * m) + s, by nlinarith [j.isLt, hs]⟩
        · subst hk
          simp only [Function.update_self, hdiv, hmod, Nat.lt_succ_self, and_self, ↓reduceDIte]
        · rw [Function.update_of_ne hk]
          have hne_pair : ¬(k.val / (m * m) = j.val ∧ k.val % (m * m) = s) := by
            intro ⟨hd, hm'⟩
            apply hk; apply Fin.ext
            have := Nat.div_add_mod k.val (m * m)
            rw [hd, hm', Nat.mul_comm] at this; exact this.symm
          by_cases hc1 : k.val / (m * m) = j.val ∧ k.val % (m * m) < s
          · have hc2 : k.val / (m * m) = j.val ∧ k.val % (m * m) < s + 1 := ⟨hc1.1, by omega⟩
            rw [dite_eq_left hc1, dite_eq_left hc2]
          · have hc2 : ¬(k.val / (m * m) = j.val ∧ k.val % (m * m) < s + 1) := by
              intro ⟨hd, hlt⟩
              by_cases hls : k.val % (m * m) < s
              · exact hc1 ⟨hd, hls⟩
              · exact hne_pair ⟨hd, by omega⟩
            rw [dite_eq_right hc1, dite_eq_right hc2]
    have h := hgen (m * m) le_rfl
    funext k
    have hk := congrFun h k
    have hmod : k.val % (m * m) < m * m := Nat.mod_lt _ hm2
    simp only [Fin.eta] at hk
    refine hk.trans ?_
    unfold setSlotMat
    by_cases hd : k.val / (m * m) = j.val
    · rw [dite_eq_left ⟨hd, hmod⟩, dite_eq_left hd]
    · rw [dite_eq_right (fun h => hd h.1), dite_eq_right hd]

private lemma foldl_copyVec {N : ℕ} (src dst : Fin N → Crypto.Word) :
    Fin.foldl N (fun (a : Fin N → Crypto.Word) (i : Fin N) => Function.update a i (src i)) dst =
      src := by
  have hgen : ∀ (n : ℕ) (hn : n ≤ N),
      Fin.foldl n (fun (a : Fin N → Crypto.Word) (i : Fin n) =>
        Function.update a ⟨i.val, by omega⟩ (src ⟨i.val, by omega⟩)) dst =
      fun k => if k.val < n then src k else dst k := by
    intro n; induction n with
    | zero => intro _; funext k; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      funext k
      by_cases hk : k = ⟨s, hs⟩
      · subst hk; simp
      · rw [Function.update_of_ne hk]
        by_cases hlt : k.val < s
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have hge : ¬k.val < s + 1 :=
            fun h => hk (Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hlt) h))
          simp [hlt, hge]
  funext k
  have h := congrFun (hgen N le_rfl) k
  simpa only [Fin.eta, k.isLt, ↓reduceIte] using h

private lemma insertFirstFree_preserves_one {m cap : ℕ}
    (ps : Fin (cap * (m * m)) → Crypto.Word) (active : Fin cap → Crypto.Word)
    (src : Fin (m * m) → Crypto.Word) (k : Fin cap) (hk : active k = 1) :
    (insertFirstFree m cap ps active src).2 k = 1 := by
  have h10 : (1 : Crypto.Word) ≠ 0 := by decide
  by_cases hfree : ∃ j : Fin cap, active j = 0
  · rcases insertFirstFree_spec ps active src hfree with ⟨j0, hj0, hins⟩
    rw [hins]; dsimp only
    have hne : k ≠ j0 := fun h => h10 (hk.symm.trans (h ▸ hj0))
    rw [Function.update_of_ne hne]; exact hk
  · push Not at hfree
    have hgen : ∀ (n : ℕ) (hn : n ≤ cap),
        Fin.foldl n (fun (st : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × Crypto.Word) (j : Fin n) =>
          if st.2.2 = 0 ∧ st.2.1 ⟨j.val, by omega⟩ = 0 then
            (setSlotMat m cap st.1 ⟨j.val, by omega⟩ src, Function.update st.2.1 ⟨j.val, by omega⟩ 1, 1)
          else st) (ps, active, 0) = (ps, active, 0) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega), ite_eq_right (fun h => hfree ⟨s, hs⟩ h.2)]
    have hcap := hgen cap le_rfl
    simp only [Fin.eta] at hcap
    unfold insertFirstFree; rw [hcap]; exact hk

private lemma refineSlotSpec_preserves_ne_one {m cap : ℕ}
    (ps : Fin (cap * (m * m)) → Crypto.Word) (active : Fin cap → Crypto.Word)
    (j k : Fin cap) (q : Fin (m * m) → Crypto.Word) (hne : k ≠ j) (hk : active k = 1) :
    (refineSlotSpec m cap ps active j q).2 k = 1 := by
  unfold refineSlotSpec
  by_cases ha : active j = 1
  · rw [ite_eq_left ha]; dsimp only [splitByPairSpec]
    by_cases hz1 : isZeroMatSpec m (matMul64 m (getSlotMat m cap ps j) q) = 0
    · by_cases hz2 : isZeroMatSpec m (matSub64Spec m (getSlotMat m cap ps j) (matMul64 m (getSlotMat m cap ps j) q)) = 0
      · rw [ite_eq_left ⟨hz1, hz2⟩]
        exact insertFirstFree_preserves_one _ active _ k hk
      · rw [ite_eq_right (fun h => hz2 h.2), ite_eq_left hz1]; exact hk
    · rw [ite_eq_right (fun h => hz1 h.1), ite_eq_right hz1]
      by_cases hz2 : isZeroMatSpec m (matSub64Spec m (getSlotMat m cap ps j) (matMul64 m (getSlotMat m cap ps j) q)) = 0
      · rw [ite_eq_left hz2]; exact hk
      · rw [ite_eq_right hz2]; dsimp only; rw [Function.update_of_ne hne]; exact hk
  · rw [ite_eq_right ha]; exact hk

private lemma foldl_refineSlot_preserves_ge_one {m cap : ℕ}
    (ps : Fin (cap * (m * m)) → Crypto.Word) (active : Fin cap → Crypto.Word)
    (q : Fin (m * m) → Crypto.Word) :
    ∀ (n : ℕ) (hn : n ≤ cap) (k : Fin cap), n ≤ k.val → active k = 1 →
      (Fin.foldl n (fun st (j : Fin n) =>
        if active ⟨j.val, by omega⟩ = 1 then refineSlotSpec m cap st.1 st.2 ⟨j.val, by omega⟩ q else st)
        (ps, active)).2 k = 1 := by
  intro n; induction n with
  | zero => intro _ k _ hk; exact hk
  | succ s ih =>
    intro hs k hkge hk1
    rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
    have hprev := ih (by omega) k (by omega) hk1
    by_cases ha : active ⟨s, hs⟩ = 1
    · rw [ite_eq_left ha]
      have hne : k ≠ ⟨s, hs⟩ := fun h => by subst h; exact Nat.not_lt_of_ge hkge (Nat.lt_succ_self s)
      exact refineSlotSpec_preserves_ne_one _ _ ⟨s, hs⟩ k q hne hprev
    · rw [ite_eq_right ha]; exact hprev

/-! ## 2. Clean Local-Scratch Procedures & Existential-Free Denotational Proofs -/

/-- Clean 2-`var` `insertFirstFreeCleanProc` with local `var insFlag : word`. -/
@[expose] proc insertFirstFreeCleanProc (m cap : ℕ)
    (in src : vec (m * m))
    (var ps : vec (cap * (m * m)))
    (var active : vec cap)
    using Arity.empty.withCoin.qsig :=
  var insFlag : word
  insertFirstFreeProc m cap src ps active insFlag

theorem den_insertFirstFreeCleanProc (m cap : ℕ)
    (src : Fin (m * m) → Crypto.Word)
    (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word) :
    ⟦insertFirstFreeCleanProc m cap⟧ { src } { ps, active } =
      .done { ps := (insertFirstFree m cap ps active src).1,
              active := (insertFirstFree m cap ps active src).2 } := by
  have ⟨flag', hden⟩ := den_insertFirstFreeProc m cap src ps active 0
  run_proc [insertFirstFreeCleanProc, hden]

/-- Read `active[j0]` into `out`. -/
@[expose] proc readActiveProc (cap : ℕ)
    (in j_idx : word)
    (in active : vec cap)
    (var out : word)
    using Arity.empty.withCoin.qsig :=
  out := 0
  for j in range cap do
    if j_idx = (j : Crypto.Word) then
      out := active[j]

/-- Read slot `j0` of `ps` into `out` (dynamic word index). -/
@[expose] proc readSlotDynProc (m cap : ℕ)
    (in j_idx : word)
    (in ps : vec (cap * (m * m)))
    (var out : vec (m * m))
    using Arity.empty.withCoin.qsig :=
  for j in range cap do
    if j_idx = (j : Crypto.Word) then
      for idx in range (m * m) do
        out[idx] := ps[j * (m * m) + idx]

/-- Write `mat` into slot `j0` of `ps` (dynamic word index). -/
@[expose] proc writeSlotDynProc (m cap : ℕ)
    (in j_idx : word)
    (in mat : vec (m * m))
    (var ps : vec (cap * (m * m)))
    using Arity.empty.withCoin.qsig :=
  for j in range cap do
    if j_idx = (j : Crypto.Word) then
      for idx in range (m * m) do
        ps[j * (m * m) + idx] := mat[idx]

/-- Clear `active[j0] := 0`. -/
@[expose] proc clearActiveProc (cap : ℕ)
    (in j_idx : word)
    (var active : vec cap)
    using Arity.empty.withCoin.qsig :=
  for j in range cap do
    if j_idx = (j : Crypto.Word) then
      active[j] := 0

private lemma bitVec_xor_eq_zero_iff (a b : Crypto.Word) : (a ^^^ b = 0) ↔ a = b := by
  have h0 : (0 : Crypto.Word) = 0#wordBits := rfl
  rw [h0, BitVec.xor_eq_zero_iff]

private lemma bitVec_ofNat_xor_eq_zero_iff {cap : ℕ} (hcap : cap < 2 ^ wordBits) (j0 j : Fin cap) :
    (BitVec.ofNat wordBits j0.val ^^^ BitVec.ofNat wordBits j.val = 0) ↔ j = j0 := by
  rw [bitVec_xor_eq_zero_iff]
  constructor
  · intro h
    have hv := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans j0.isLt hcap),
      Nat.mod_eq_of_lt (lt_trans j.isLt hcap)] at hv
    exact Fin.ext hv.symm
  · intro h; subst h; rfl

theorem den_readActiveProc (cap : ℕ) (hcap : cap < 2 ^ wordBits)
    (j0 : Fin cap) (active : Fin cap → Crypto.Word) (out : Crypto.Word) :
    ⟦readActiveProc cap⟧ { j_idx := BitVec.ofNat wordBits j0.val, active } { out } =
      .done { out := active j0 } := by
  run_proc [readActiveProc]
  have hgen : ∀ (n : ℕ) (hn : n ≤ cap),
      Fin.foldl n (fun (s : Crypto.Word) (j : Fin n) =>
        (if BitVec.ofNat wordBits j0.val ^^^ BitVec.ofNat wordBits j.val = 0 then
          (active ⟨j.val, by omega⟩, ())
        else (s, ())).1) 0 =
      if j0.val < n then active j0 else 0 := by
    intro n; induction n with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      by_cases hjs : (⟨s, hs⟩ : Fin cap) = j0
      · have hj0s : j0.val = s := (congrArg Fin.val hjs).symm
        rw [ite_eq_right (by omega : ¬j0.val < s),
            ite_eq_left ((bitVec_ofNat_xor_eq_zero_iff hcap j0 ⟨s, hs⟩).mpr hjs),
            ite_eq_left (by omega : j0.val < s + 1), hjs]
      · rw [ite_eq_right (fun h => hjs ((bitVec_ofNat_xor_eq_zero_iff hcap j0 ⟨s, hs⟩).mp h))]
        by_cases hlt : j0.val < s
        · rw [ite_eq_left hlt, ite_eq_left (by omega : j0.val < s + 1)]
        · have hne : j0.val ≠ s := fun h => hjs (Fin.ext h.symm)
          rw [ite_eq_right hlt, ite_eq_right (by omega : ¬j0.val < s + 1)]
  have hcap_res := hgen cap le_rfl
  rw [ite_eq_left j0.isLt] at hcap_res
  simp only [Fin.eta] at hcap_res
  exact congrArg (fun x => ITree.done (x, ())) hcap_res

theorem den_readSlotDynProc (m cap : ℕ) (hcap : cap < 2 ^ wordBits)
    (j0 : Fin cap) (ps : Fin (cap * (m * m)) → Crypto.Word) (out : Fin (m * m) → Crypto.Word) :
    ⟦readSlotDynProc m cap⟧ { j_idx := BitVec.ofNat wordBits j0.val, ps } { out } =
      .done { out := getSlotMat m cap ps j0 } := by
  run_proc [readSlotDynProc]
  have hgen : ∀ (n : ℕ) (hn : n ≤ cap),
      Fin.foldl n (fun (s : Fin (m * m) → Crypto.Word) (j : Fin n) =>
        (if BitVec.ofNat wordBits j0.val ^^^ BitVec.ofNat wordBits j.val = 0 then
          (Fin.foldl (m * m) (fun a idx => Function.update a idx
            (ps ⟨j.val * (m * m) + idx.val, by nlinarith [show j.val < cap by omega, idx.isLt]⟩)) s, ())
        else (s, ())).1) out =
      if j0.val < n then getSlotMat m cap ps j0 else out := by
    intro n; induction n with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      by_cases hjs : (⟨s, hs⟩ : Fin cap) = j0
      · have hj0s : j0.val = s := (congrArg Fin.val hjs).symm
        rw [ite_eq_right (by omega : ¬j0.val < s),
            ite_eq_left ((bitVec_ofNat_xor_eq_zero_iff hcap j0 ⟨s, hs⟩).mpr hjs),
            ite_eq_left (by omega : j0.val < s + 1)]
        have hcp : Fin.foldl (m * m) (fun a idx => Function.update a idx
            (ps ⟨s * (m * m) + idx.val, by nlinarith [hs, idx.isLt]⟩)) out =
            getSlotMat m cap ps ⟨s, hs⟩ := foldl_copyVec (getSlotMat m cap ps ⟨s, hs⟩) out
        rw [hcp, hjs]
      · rw [ite_eq_right (fun h => hjs ((bitVec_ofNat_xor_eq_zero_iff hcap j0 ⟨s, hs⟩).mp h))]
        by_cases hlt : j0.val < s
        · rw [ite_eq_left hlt, ite_eq_left (by omega : j0.val < s + 1)]
        · have hne : j0.val ≠ s := fun h => hjs (Fin.ext h.symm)
          rw [ite_eq_right hlt, ite_eq_right (by omega : ¬j0.val < s + 1)]
  have hcap_res := hgen cap le_rfl
  rw [ite_eq_left j0.isLt] at hcap_res
  exact congrArg (fun x => ITree.done (x, ())) hcap_res

theorem den_writeSlotDynProc (m cap : ℕ) (hcap : cap < 2 ^ wordBits)
    (j0 : Fin cap) (mat : Fin (m * m) → Crypto.Word) (ps : Fin (cap * (m * m)) → Crypto.Word) :
    ⟦writeSlotDynProc m cap⟧ { j_idx := BitVec.ofNat wordBits j0.val, mat } { ps } =
      .done { ps := setSlotMat m cap ps j0 mat } := by
  run_proc [writeSlotDynProc]
  have hgen : ∀ (n : ℕ) (hn : n ≤ cap),
      Fin.foldl n (fun (s : Fin (cap * (m * m)) → Crypto.Word) (j : Fin n) =>
        (if BitVec.ofNat wordBits j0.val ^^^ BitVec.ofNat wordBits j.val = 0 then
          (Fin.foldl (m * m) (fun a idx => Function.update a
            ⟨j.val * (m * m) + idx.val, by nlinarith [show j.val < cap by omega, idx.isLt]⟩ (mat idx)) s, ())
        else (s, ())).1) ps =
      if j0.val < n then setSlotMat m cap ps j0 mat else ps := by
    intro n; induction n with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      by_cases hjs : (⟨s, hs⟩ : Fin cap) = j0
      · have hj0s : j0.val = s := (congrArg Fin.val hjs).symm
        rw [ite_eq_right (by omega : ¬j0.val < s),
            ite_eq_left ((bitVec_ofNat_xor_eq_zero_iff hcap j0 ⟨s, hs⟩).mpr hjs),
            ite_eq_left (by omega : j0.val < s + 1)]
        have hst : Fin.foldl (m * m) (fun a idx => Function.update a
            ⟨s * (m * m) + idx.val, by nlinarith [hs, idx.isLt]⟩ (mat idx)) ps =
            setSlotMat m cap ps ⟨s, hs⟩ mat := foldl_setSlotMat' ps ⟨s, hs⟩ mat
        rw [hst, hjs]
      · rw [ite_eq_right (fun h => hjs ((bitVec_ofNat_xor_eq_zero_iff hcap j0 ⟨s, hs⟩).mp h))]
        by_cases hlt : j0.val < s
        · rw [ite_eq_left hlt, ite_eq_left (by omega : j0.val < s + 1)]
        · have hne : j0.val ≠ s := fun h => hjs (Fin.ext h.symm)
          rw [ite_eq_right hlt, ite_eq_right (by omega : ¬j0.val < s + 1)]
  have hcap_res := hgen cap le_rfl
  rw [ite_eq_left j0.isLt] at hcap_res
  exact congrArg (fun x => ITree.done (x, ())) hcap_res

theorem den_clearActiveProc (cap : ℕ) (hcap : cap < 2 ^ wordBits)
    (j0 : Fin cap) (active : Fin cap → Crypto.Word) :
    ⟦clearActiveProc cap⟧ { j_idx := BitVec.ofNat wordBits j0.val } { active } =
      .done { active := Function.update active j0 0 } := by
  run_proc [clearActiveProc]
  have hgen : ∀ (n : ℕ) (hn : n ≤ cap),
      Fin.foldl n (fun (s : Fin cap → Crypto.Word) (j : Fin n) =>
        (if BitVec.ofNat wordBits j0.val ^^^ BitVec.ofNat wordBits j.val = 0 then
          (Function.update s ⟨j.val, by omega⟩ 0, ())
        else (s, ())).1) active =
      if j0.val < n then Function.update active j0 0 else active := by
    intro n; induction n with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      by_cases hjs : (⟨s, hs⟩ : Fin cap) = j0
      · have hj0s : j0.val = s := (congrArg Fin.val hjs).symm
        rw [ite_eq_right (by omega : ¬j0.val < s),
            ite_eq_left ((bitVec_ofNat_xor_eq_zero_iff hcap j0 ⟨s, hs⟩).mpr hjs),
            ite_eq_left (by omega : j0.val < s + 1), hjs]
      · rw [ite_eq_right (fun h => hjs ((bitVec_ofNat_xor_eq_zero_iff hcap j0 ⟨s, hs⟩).mp h))]
        by_cases hlt : j0.val < s
        · rw [ite_eq_left hlt, ite_eq_left (by omega : j0.val < s + 1)]
        · have hne : j0.val ≠ s := fun h => hjs (Fin.ext h.symm)
          rw [ite_eq_right hlt, ite_eq_right (by omega : ¬j0.val < s + 1)]
  have hcap_res := hgen cap le_rfl
  rw [ite_eq_left j0.isLt] at hcap_res
  simp only [Fin.eta] at hcap_res
  exact congrArg (fun x => ITree.done (x, ())) hcap_res

/-- Clean loop-free 2-`var` single-slot refinement procedure with local scratch buffers. -/
@[expose] proc refineSlotCleanProc (m cap : ℕ)
    (in q : vec (m * m))
    (in j_idx : word)
    (var ps : vec (cap * (m * m)))
    (var active : vec cap)
    using Arity.empty.withCoin.qsig :=
  var act : word
  readActiveProc cap j_idx active act
  if act = 1 then
    var cur : vec (m * m)
    var p₁ : vec (m * m)
    var p₂ : vec (m * m)
    var z₁ : word
    var z₂ : word
    readSlotDynProc m cap j_idx ps cur
    splitByPairProc m cur q p₁ p₂
    isZeroMatProc m p₁ z₁
    isZeroMatProc m p₂ z₂
    if z₁ = 0 then
      if z₂ = 0 then
        writeSlotDynProc m cap j_idx p₁ ps
        insertFirstFreeCleanProc m cap p₂ ps active
      else
        writeSlotDynProc m cap j_idx p₁ ps
    else
      if z₂ = 0 then
        writeSlotDynProc m cap j_idx p₂ ps
      else
        clearActiveProc cap j_idx active

/-- Clean 3-`var` `Pair.splitBy` refinement step with local scratch buffers. -/
@[expose] proc splitByStepCleanProc (m cap : ℕ)
    (in q : vec (m * m))
    (var ps : vec (cap * (m * m)))
    (var active : vec cap)
    (var sumP : vec (m * m))
    using Arity.empty.withCoin.qsig :=
  var oldAct : vec cap
  var q_mul : vec (m * m)
  var q_rem : vec (m * m)
  var sum_tmp : vec (m * m)
  var z_rem : word
  for j in range cap do
    oldAct[j] := active[j]
  mlkemMatMulRectQProc m m q sumP q_mul
  matSub64Proc m q q_mul q_rem
  for j in range cap do
    if oldAct[j] = 1 then
      refineSlotCleanProc m cap q (j : Crypto.Word) ps active
  isZeroMatProc m q_rem z_rem
  if z_rem = 0 then
    insertFirstFreeCleanProc m cap q_rem ps active
    matAdd64Proc m sumP q_rem sum_tmp
    for idx in range (m * m) do
      sumP[idx] := sum_tmp[idx]

/-- Clean 3-`var` full `Pair.splitProj` loop over `k` lifted generators `gs`. -/
@[expose] proc splitProjLoopCleanProc (m cap k : ℕ)
    (in gs : vec (k * (m * m)))
    (var ps : vec (cap * (m * m)))
    (var active : vec cap)
    (var sumP : vec (m * m))
    using Arity.empty.withCoin.qsig :=
  var g_cur : vec (m * m)
  var q_cur : vec (m * m)
  for idx in range (cap * (m * m)) do
    ps[idx] := 0
  for j in range cap do
    active[j] := 0
  for idx in range (m * m) do
    sumP[idx] := 0
  for t in range k do
    for idx in range (m * m) do
      g_cur[idx] := gs[t * (m * m) + idx]
    halfOneSubProc m g_cur q_cur
    splitByStepCleanProc m cap q_cur ps active sumP

/-- Exact existential-free denotational semantics of `refineSlotCleanProc`! -/
theorem den_refineSlotCleanProc (m cap : ℕ) (hcap : cap < 2 ^ wordBits)
    (q : Fin (m * m) → Crypto.Word) (j0 : Fin cap)
    (ps : Fin (cap * (m * m)) → Crypto.Word) (active : Fin cap → Crypto.Word) :
    ⟦refineSlotCleanProc m cap⟧ { q, j_idx := BitVec.ofNat wordBits j0.val } { ps, active } =
      .done { ps := (refineSlotSpec m cap ps active j0 q).1,
              active := (refineSlotSpec m cap ps active j0 q).2 } := by
  run_proc [refineSlotCleanProc, den_readActiveProc cap hcap j0,
    den_readSlotDynProc m cap hcap j0, den_splitByPairProc, den_isZeroMatProc,
    den_writeSlotDynProc m cap hcap j0, den_insertFirstFreeCleanProc,
    den_clearActiveProc cap hcap j0]
  unfold refineSlotSpec splitByPairSpec
  by_cases ha : active j0 = 1
  · rw [ite_eq_left ((bitVec_xor_eq_zero_iff _ _).mpr ha), ite_eq_left ha]
    dsimp only
    by_cases hz1 : isZeroMatSpec m (matMul64 m (getSlotMat m cap ps j0) q) = 0
    · by_cases hz2 : isZeroMatSpec m (matSub64Spec m (getSlotMat m cap ps j0)
          (matMul64 m (getSlotMat m cap ps j0) q)) = 0
      · simp only [hz1, hz2, and_self, ↓reduceIte]
      · simp only [hz1, hz2, and_false, ↓reduceIte]
    · by_cases hz2 : isZeroMatSpec m (matSub64Spec m (getSlotMat m cap ps j0)
          (matMul64 m (getSlotMat m cap ps j0) q)) = 0
      · simp only [hz1, hz2, false_and, ↓reduceIte]
      · simp only [hz1, hz2, false_and, ↓reduceIte]
  · rw [ite_eq_right (fun h => ha ((bitVec_xor_eq_zero_iff _ _).mp h)), ite_eq_right ha]

/-- Exact existential-free denotational semantics of `splitByStepCleanProc`! -/
theorem den_splitByStepCleanProc (m cap : ℕ) (hcap : cap < 2 ^ wordBits)
    (q : Fin (m * m) → Crypto.Word)
    (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word)
    (sumP : Fin (m * m) → Crypto.Word) :
    ⟦splitByStepCleanProc m cap⟧ { q } { ps, active, sumP } =
      .done { ps := (splitByStepSpec m cap ps active sumP q).1,
              active := (splitByStepSpec m cap ps active sumP q).2.1,
              sumP := (splitByStepSpec m cap ps active sumP q).2.2 } := by
  have hxor1 : ∀ w : Crypto.Word, (w ^^^ 1 = 0) ↔ w = 1 := by
    intro w
    have h0 : (0 : Crypto.Word) = 0#wordBits := rfl
    rw [h0, BitVec.xor_eq_zero_iff]
  run_proc [splitByStepCleanProc, den_mlkemMatMulRectQProc, den_matSub64Proc,
    den_refineSlotCleanProc m cap hcap, den_isZeroMatProc,
    den_insertFirstFreeCleanProc, den_matAdd64Proc]
  -- Now the `for j in range cap` loop matches `splitByStepSpec`'s `Fin.foldl cap` directly!
  have hloop : ∀ (n : ℕ) (hn : n ≤ cap),
      Fin.foldl n (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) ×
          (Fin (m * m) → Crypto.Word) × Unit) (j : Fin n) =>
        let j' : Fin cap := ⟨j.val, by omega⟩
        let t :=
          if active j' ^^^ 1 = 0 then
            ((refineSlotSpec m cap s.1 s.2.1 j' q).1, (refineSlotSpec m cap s.1 s.2.1 j' q).2, ())
          else (s.1, s.2.1, ())
        (t.1, t.2.1, s.2.2)) (ps, active, sumP, ()) =
      let res := Fin.foldl n (fun st (j : Fin n) =>
        if active ⟨j.val, by omega⟩ = 1 then refineSlotSpec m cap st.1 st.2 ⟨j.val, by omega⟩ q else st)
        (ps, active)
      (res.1, res.2, sumP, ()) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      generalize Fin.foldl s (fun st (j : Fin s) =>
        if active ⟨j.val, by omega⟩ = 1 then refineSlotSpec m cap st.1 st.2 ⟨j.val, by omega⟩ q else st)
        (ps, active) = res
      rcases res with ⟨ps', act'⟩
      dsimp only
      by_cases ha : active ⟨s, hs⟩ = 1
      · rw [ite_eq_left ((hxor1 _).mpr ha), ite_eq_left ha]
      · rw [ite_eq_right (fun h => ha ((hxor1 _).mp h)), ite_eq_right ha]
  have hcap_loop := hloop cap le_rfl
  dsimp only at hcap_loop
  simp only [Fin.eta] at hcap_loop
  have hmul_eq : matMulRect64 m m q sumP = matMul64 m q sumP := rfl
  by_cases hz : isZeroMatSpec m (matSub64Spec m q (matMulRect64 m m q sumP)) = 0
  · simp only [hz, ↓reduceIte]
    have h1 :
        ((insertFirstFree m cap
            (Fin.foldl cap (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) ×
              (Fin (m * m) → Crypto.Word) × Unit) (j : Fin cap) =>
              let t :=
                if active j ^^^ 1 = 0 then
                  ((refineSlotSpec m cap s.1 s.2.1 j q).1, (refineSlotSpec m cap s.1 s.2.1 j q).2, ())
                else (s.1, s.2.1, ())
              (t.1, t.2.1, s.2.2)) (ps, active, sumP, ())).1
            (Fin.foldl cap (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) ×
              (Fin (m * m) → Crypto.Word) × Unit) (j : Fin cap) =>
              let t :=
                if active j ^^^ 1 = 0 then
                  ((refineSlotSpec m cap s.1 s.2.1 j q).1, (refineSlotSpec m cap s.1 s.2.1 j q).2, ())
                else (s.1, s.2.1, ())
              (t.1, t.2.1, s.2.2)) (ps, active, sumP, ())).2.1
            (matSub64Spec m q (matMulRect64 m m q sumP))).1,
          (insertFirstFree m cap
            (Fin.foldl cap (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) ×
              (Fin (m * m) → Crypto.Word) × Unit) (j : Fin cap) =>
              let t :=
                if active j ^^^ 1 = 0 then
                  ((refineSlotSpec m cap s.1 s.2.1 j q).1, (refineSlotSpec m cap s.1 s.2.1 j q).2, ())
                else (s.1, s.2.1, ())
              (t.1, t.2.1, s.2.2)) (ps, active, sumP, ())).1
            (Fin.foldl cap (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) ×
              (Fin (m * m) → Crypto.Word) × Unit) (j : Fin cap) =>
              let t :=
                if active j ^^^ 1 = 0 then
                  ((refineSlotSpec m cap s.1 s.2.1 j q).1, (refineSlotSpec m cap s.1 s.2.1 j q).2, ())
                else (s.1, s.2.1, ())
              (t.1, t.2.1, s.2.2)) (ps, active, sumP, ())).2.1
            (matSub64Spec m q (matMulRect64 m m q sumP))).2,
          fun idx => matAdd64Spec m
            (Fin.foldl cap (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) ×
              (Fin (m * m) → Crypto.Word) × Unit) (j : Fin cap) =>
              let t :=
                if active j ^^^ 1 = 0 then
                  ((refineSlotSpec m cap s.1 s.2.1 j q).1, (refineSlotSpec m cap s.1 s.2.1 j q).2, ())
                else (s.1, s.2.1, ())
              (t.1, t.2.1, s.2.2)) (ps, active, sumP, ())).2.2.1
            (matSub64Spec m q (matMulRect64 m m q sumP)) idx,
          (Fin.foldl cap (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) ×
            (Fin (m * m) → Crypto.Word) × Unit) (j : Fin cap) =>
            let t :=
              if active j ^^^ 1 = 0 then
                ((refineSlotSpec m cap s.1 s.2.1 j q).1, (refineSlotSpec m cap s.1 s.2.1 j q).2, ())
              else (s.1, s.2.1, ())
            (t.1, t.2.1, s.2.2)) (ps, active, sumP, ())).2.2.2) =
        ((splitByStepSpec m cap ps active sumP q).1,
         (splitByStepSpec m cap ps active sumP q).2.1,
         (splitByStepSpec m cap ps active sumP q).2.2, ()) := by
      rw [hcap_loop, hmul_eq]
      unfold splitByStepSpec
      dsimp only
      rw [hmul_eq] at hz
      simp only [hz, ↓reduceIte]
    exact congrArg ITree.done h1
  · simp only [hz, ↓reduceIte]
    have h2 :
        Fin.foldl cap (fun (s : (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) ×
          (Fin (m * m) → Crypto.Word) × Unit) (j : Fin cap) =>
          let t :=
            if active j ^^^ 1 = 0 then
              ((refineSlotSpec m cap s.1 s.2.1 j q).1, (refineSlotSpec m cap s.1 s.2.1 j q).2, ())
            else (s.1, s.2.1, ())
          (t.1, t.2.1, s.2.2)) (ps, active, sumP, ()) =
        ((splitByStepSpec m cap ps active sumP q).1,
         (splitByStepSpec m cap ps active sumP q).2.1,
         (splitByStepSpec m cap ps active sumP q).2.2, ()) := by
      rw [hcap_loop]
      unfold splitByStepSpec
      dsimp only
      rw [hmul_eq] at hz
      simp only [hz, ↓reduceIte]
    exact congrArg ITree.done h2

/-- Exact existential-free denotational semantics of `splitProjLoopCleanProc`:
computes `splitProjLoopSpec` identically over all `k` lifted generators! -/
theorem den_splitProjLoopCleanProc (m cap k : ℕ) (hcap : cap < 2 ^ wordBits)
    (gs : Fin (k * (m * m)) → Crypto.Word)
    (ps : Fin (cap * (m * m)) → Crypto.Word)
    (active : Fin cap → Crypto.Word)
    (sumP : Fin (m * m) → Crypto.Word) :
    ⟦splitProjLoopCleanProc m cap k⟧ { gs } { ps, active, sumP } =
      .done
        { ps := (splitProjLoopSpec m cap k (getSlotMat m k gs)).1,
          active := (splitProjLoopSpec m cap k (getSlotMat m k gs)).2.1,
          sumP := (splitProjLoopSpec m cap k (getSlotMat m k gs)).2.2 } := by
  run_proc [splitProjLoopCleanProc, den_halfOneSubProc, den_splitByStepCleanProc m cap hcap]
  let g_step : ((Fin (m * m) → Crypto.Word) × (Fin (m * m) → Crypto.Word) ×
      (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × (Fin (m * m) → Crypto.Word) × Unit) →
      Fin k →
      ((Fin (m * m) → Crypto.Word) × (Fin (m * m) → Crypto.Word) ×
      (Fin (cap * (m * m)) → Crypto.Word) × (Fin cap → Crypto.Word) × (Fin (m * m) → Crypto.Word) × Unit) :=
    fun s t' =>
      let g_t := Fin.foldl (m * m) (fun a idx =>
        Function.update a idx (gs ⟨t'.val * (m * m) + idx.val, by nlinarith [t'.isLt, idx.isLt]⟩)) s.2.1
      let q_t := halfOneSubSpec m g_t
      let sp := splitByStepSpec m cap s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 q_t
      (q_t, g_t, sp.1, sp.2.1, sp.2.2, s.2.2.2.2.2)
  have hgen : ∀ (n : ℕ) (hn : n ≤ k),
      let r := Fin.foldl n (fun s (t : Fin n) => g_step s ⟨t.val, by omega⟩)
        (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ())
      r.2.2 =
        let res := Fin.foldl n (fun st (t : Fin n) =>
          splitByStepSpec m cap st.1 st.2.1 st.2.2 (halfOneSubSpec m (getSlotMat m k gs ⟨t.val, by omega⟩)))
          (fun _ => 0, fun _ => 0, fun _ => 0)
        (res.1, res.2.1, res.2.2, ()) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hih := ih (by omega)
      generalize Fin.foldl s (fun s' (t : Fin s) => g_step s' ⟨t.val, by omega⟩)
        (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ()) = prev at hih ⊢
      rcases prev with ⟨q', g', ps', act', sum', u'⟩
      dsimp only [g_step] at hih ⊢
      injection hih with hps' hrest
      injection hrest with hact' hrest2
      injection hrest2 with hsum' _
      rw [hps', hact', hsum']
      have hg : Fin.foldl (m * m) (fun a idx =>
          Function.update a idx (gs ⟨s * (m * m) + idx.val, by nlinarith [hs, idx.isLt]⟩)) g' =
          getSlotMat m k gs ⟨s, hs⟩ := foldl_copyVec (getSlotMat m k gs ⟨s, hs⟩) g'
      rw [hg]
  have hk := hgen k le_rfl
  dsimp only [g_step] at hk
  simp only [Fin.eta, splitProjLoopSpec] at hk ⊢
  exact congrArg ITree.done hk

end QL.MLKEMn256

end
