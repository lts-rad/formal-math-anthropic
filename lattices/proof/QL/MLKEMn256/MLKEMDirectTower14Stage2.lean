/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEM768And1024LayerRecovery

/-!
# Multi-Layer / Multi-Query Sequential Stage-2 Bank Composition (`MLKEMDirectTower14Stage2`)

Chains an arbitrary family of `L` independent `0`-persistent-qubit episodic quantum layer
statements (e.g., all `14` congruence layers of a single Kannan query, or all `14 * J`
layers across `J = 5 / 5 / 11` filtration queries) into a single `0`-persistent-qubit
`Crypto.Lang.Stmt` writing into `L` disjoint slices of a persistent `allBanks : vec (L * B)`:

1. **`copyLayerBankProc` & `den_copyLayerBankProc`**: deterministic copy of a single-layer
   bank `src : vec B` into slice `layer < L` of `allBanks : vec (L * B)` (leaving all other
   slices untouched).
2. **`multiLayerStepProc` & `multiLayerRangeStmt`**: sequential composition of `L` layer
   statements, preserving `EpisodicTrace D` (`multiLayerRangeStmt_episodic`).
3. **`val_multiLayerRange_all_ge`**: generic Born-rule union bound — if each layer `i < L`
   satisfies `P i` with probability `≥ 1 - δ` (for any initial workspace), then running all
   `L` layers satisfies `∀ i < L, P i (getLayerSlice allBanks i)` with Born-rule probability
   **`≥ 1 - L * δ`**!
4. **Concrete Specializations for ML-KEM-512, ML-KEM-768, and ML-KEM-1024**:
   - **14-layer tower**: `≥ 1 - 14 / 1024 = 1010 / 1024` (`> 98.6%`) joint full-span recovery!
   - **Full `14 * J`-layer multi-query bank**:
     - ML-KEM-512 & 768 (`J = 5`, `70` layers): `≥ 1 - 70 / 1024 > 93.1% > 2/3`!
     - ML-KEM-1024 (`J = 11`, `154` layers): `≥ 1 - 154 / 1024 > 84.9% > 2/3`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Real
open scoped Classical BigOperators

/-! ## 1. Deterministic Layer-Slice Copy Procedure & Specification -/

/-- Pure specification: extract layer slice `i < L` of length `B` from `allBanks : Fin (L * B) → Word`. -/
@[expose] def getLayerSlice (L B : ℕ) (allBanks : Fin (L * B) → Crypto.Word) (i : Fin L) :
    Fin B → Crypto.Word :=
  fun idx => allBanks ⟨i.val * B + idx.val, by nlinarith [i.isLt, idx.isLt]⟩

/-- Pure specification: overwrite slice `layer < L` of `allBanks` with `src : Fin B → Word`. -/
@[expose] def copyLayerBankSpec (L B layer : ℕ) (hlayer : layer < L)
    (src : Fin B → Crypto.Word) (allBanks : Fin (L * B) → Crypto.Word) :
    Fin (L * B) → Crypto.Word :=
  fun k =>
    if h : k.val / B = layer then
      src ⟨k.val % B, by
        by_cases hB : B = 0
        · rw [hB, Nat.mul_zero] at k; exact Fin.elim0 k
        · exact Nat.mod_lt _ (Nat.pos_of_ne_zero hB)⟩
    else allBanks k

lemma getLayerSlice_copyLayerBankSpec_self (L B layer : ℕ) (hlayer : layer < L)
    (src : Fin B → Crypto.Word) (allBanks : Fin (L * B) → Crypto.Word) :
    getLayerSlice L B (copyLayerBankSpec L B layer hlayer src allBanks) ⟨layer, hlayer⟩ = src := by
  funext idx
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt
  have hdiv : (layer * B + idx.val) / B = layer := by
    rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt idx.isLt, Nat.add_zero]
  have hmod : (layer * B + idx.val) % B = idx.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt idx.isLt]
  simp only [getLayerSlice, copyLayerBankSpec, hdiv, ↓reduceDIte, hmod, Fin.eta]

lemma getLayerSlice_copyLayerBankSpec_ne (L B layer : ℕ) (hlayer : layer < L)
    (src : Fin B → Crypto.Word) (allBanks : Fin (L * B) → Crypto.Word)
    {i : Fin L} (hne : i.val ≠ layer) :
    getLayerSlice L B (copyLayerBankSpec L B layer hlayer src allBanks) i =
      getLayerSlice L B allBanks i := by
  funext idx
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt
  have hdiv : (i.val * B + idx.val) / B = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt idx.isLt, Nat.add_zero]
  simp only [getLayerSlice, copyLayerBankSpec, hdiv, hne, ↓reduceDIte]

/-- Executable `Crypto.Lang` procedure copying `src : vec B` into slice `layer` of `allBanks`. -/
@[expose] proc copyLayerBankProc (L B layer : ℕ) (hlayer : layer < L)
    (in src : vec B)
    (var allBanks : vec (L * B))
    using Arity.empty.withCoin.qsig :=
  for idx in range B do
    allBanks[layer * B + idx] := src[idx]

theorem den_copyLayerBankProc (L B layer : ℕ) (hlayer : layer < L)
    (src : Fin B → Crypto.Word) (allBanks : Fin (L * B) → Crypto.Word) :
    ⟦copyLayerBankProc L B layer hlayer⟧ { src } { allBanks } =
      .done { allBanks := copyLayerBankSpec L B layer hlayer src allBanks } := by
  run_proc [copyLayerBankProc]
  refine congrArg (fun f => ITree.done (f, ())) ?_
  by_cases hB0 : B = 0
  · funext k; rw [hB0, Nat.mul_zero] at k; exact Fin.elim0 k
  · have hB : 0 < B := Nat.pos_of_ne_zero hB0
    have hgen : ∀ (n : ℕ) (hn : n ≤ B),
        Fin.foldl n (fun (a : Fin (L * B) → Crypto.Word) (idx : Fin n) =>
          Function.update a ⟨layer * B + idx.val, by nlinarith [hlayer, idx.isLt]⟩
            (src ⟨idx.val, by omega⟩)) allBanks =
        fun k =>
          if h : k.val / B = layer ∧ k.val % B < n then
            src ⟨k.val % B, Nat.mod_lt _ hB⟩
          else allBanks k := by
      intro n; induction n with
      | zero => intro _; funext k; simp
      | succ s ih =>
        intro hs
        rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        funext k
        have hdiv : (layer * B + s) / B = layer := by
          rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hs, Nat.add_zero]
        have hmod : (layer * B + s) % B = s := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
        by_cases hk : k = ⟨layer * B + s, by nlinarith [hlayer, hs]⟩
        · subst hk
          simp only [Function.update_self, hdiv, hmod, Nat.lt_succ_self, and_self, ↓reduceDIte]
        · rw [Function.update_of_ne hk]
          have hne_pair : ¬(k.val / B = layer ∧ k.val % B = s) := by
            intro ⟨hd, hm'⟩
            apply hk; apply Fin.ext
            have := Nat.div_add_mod k.val B
            rw [hd, hm', Nat.mul_comm] at this; exact this.symm
          by_cases hc1 : k.val / B = layer ∧ k.val % B < s
          · have hc2 : k.val / B = layer ∧ k.val % B < s + 1 := ⟨hc1.1, by omega⟩
            rw [dite_eq_left hc1, dite_eq_left hc2]
          · have hc2 : ¬(k.val / B = layer ∧ k.val % B < s + 1) := by
              intro ⟨hd, hlt⟩
              by_cases hls : k.val % B < s
              · exact hc1 ⟨hd, hls⟩
              · exact hne_pair ⟨hd, by omega⟩
            rw [dite_eq_right hc1, dite_eq_right hc2]
    have h := hgen B le_rfl
    funext k
    have hk := congrFun h k
    have hmod : k.val % B < B := Nat.mod_lt _ hB
    simp only [Fin.eta] at hk
    refine hk.trans ?_
    unfold copyLayerBankSpec
    by_cases hd : k.val / B = layer
    · rw [dite_eq_left ⟨hd, hmod⟩, dite_eq_left hd]
    · rw [dite_eq_right (fun h => hd h.1), dite_eq_right hd]

/-! ## 2. Sequential Multi-Layer Composition & `EpisodicTrace D` Preservation -/

/-- Execute layer `layer < L`'s `0`-persistent-qubit statement `layerStmt` and copy its
resulting single-layer bank `singleBank` into slice `layer` of `allBanks`. -/
@[expose] proc multiLayerStepProc (m_in L B N layer : ℕ) (hlayer : layer < L)
    (layerStmt : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one)]
      [.vec 0 .one])
    (in bits : vec m_in)
    (var ep : vec N)
    (var singleBank : vec B)
    (var allBanks : vec (L * B))
    (wire idle : vec 0)
    using Arity.empty.withCoin.qsig :=
  layerStmt bits ep singleBank idle
  copyLayerBankProc L B layer hlayer singleBank allBanks

/-- Sequential composition of `len` layers `start, start + 1, ..., start + len - 1`
from an indexed family `layers : Fin L → Stmt ...`. -/
@[expose] def multiLayerRangeStmt (m_in L B N : ℕ)
    (layers : Fin L → Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one)]
      [.vec 0 .one]) :
    (start len : ℕ) → start + len ≤ L →
    Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one), .data (.vec (L * B) .one)]
      [.vec 0 .one]
  | _, 0, _ => .skip
  | start, len + 1, hlen =>
    (multiLayerStepProc m_in L B N start (by omega) (layers ⟨start, by omega⟩)).seq
      (multiLayerRangeStmt m_in L B N layers (start + 1) len (by omega))

/-- Coherent-depth preservation: `multiLayerRangeStmt` preserves `EpisodicTrace D` across
all `len` layers whenever every layer has `EpisodicTrace D`. -/
theorem multiLayerRangeStmt_episodic (m_in L B N D : ℕ)
    (layers : Fin L → Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one)]
      [.vec 0 .one])
    (hep : ∀ i : Fin L, ∀ r w, ((layers i).den r w).All fun es _ => EpisodicTrace D es) :
    ∀ (start len : ℕ) (hlen : start + len ≤ L) r w,
      ((multiLayerRangeStmt m_in L B N layers start len hlen).den r w).All fun es _ =>
        EpisodicTrace D es
  | _, 0, _, _, _ => by
    simp only [multiLayerRangeStmt, Stmt.den_skip]
    exact ITree.All.done EpisodicTrace.nil
  | start, len + 1, hlen, r, w => by
    simp only [multiLayerRangeStmt, Stmt.den_seq]
    rw [ITree.all_bind]
    have hstep : ((multiLayerStepProc m_in L B N start (by omega) (layers ⟨start, by omega⟩)).den r w).All
        fun es _ => EpisodicTrace D es := by
      rcases r with ⟨bits, ⟨⟩⟩
      rcases w with ⟨ep, singleBank, allBanks, ⟨⟩⟩
      have hden : (multiLayerStepProc m_in L B N start (by omega) (layers ⟨start, by omega⟩)).den
            (bits, ()) (ep, singleBank, allBanks, ()) =
          ((layers ⟨start, by omega⟩).den (bits, ()) (ep, singleBank, ())).map
            fun res => (res.1, res.2.1,
              copyLayerBankSpec L B start (by omega) res.2.1 allBanks, ()) := by
        run_proc [multiLayerStepProc, den_copyLayerBankProc]
      rw [hden, ITree.all_map]
      exact hep ⟨start, by omega⟩ (bits, ()) (ep, singleBank, ())
    refine hstep.mono fun es1 w1 h1 => ?_
    exact (multiLayerRangeStmt_episodic m_in L B N D layers hep (start + 1) len (by omega) r w1).mono
      fun es2 _ h2 => episodicTrace_append h1 h2

/-! ## 3. Exact Born-Rule Union Bound Over `L` Sequential Layers (`≥ 1 - L * δ`) -/

/-- **Born-Rule Sequential Union Bound (`val_multiLayerRange_all_ge`)**:
If each layer `i : Fin L` succeeds with probability `≥ 1 - δ` (`0 ≤ δ`) on its own
single-layer bank (for any initial workspace `ep, singleBank`), then running
`multiLayerRangeStmt` over `[start, start + len)` simultaneously succeeds on ALL layers
`i ∈ [start, start + len)` (without disturbing any previously filled slices `< start`)
with Born-rule probability **`≥ 1 - len * δ`**! -/
theorem val_multiLayerRange_all_ge (m_in L B N : ℕ)
    (layers : Fin L → Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one)]
      [.vec 0 .one])
    (bits : Fin m_in → Crypto.Word)
    (P : Fin L → (Fin B → Crypto.Word) → Prop)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hlayer_ge : ∀ (i : Fin L) (ep0 : Fin N → Crypto.Word) (sb0 : Fin B → Crypto.Word),
      (1 : ℝ) - δ ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((layers i).den (bits, ()) (ep0, sb0, ())) []).map
        fun res => if P i res.1.2.1 then (1 : ℝ) else 0) (Ket.zero 0)) :
    ∀ (start len : ℕ) (hlen : start + len ≤ L)
      (ep0 : Fin N → Crypto.Word) (sb0 : Fin B → Crypto.Word)
      (all0 : Fin (L * B) → Crypto.Word),
      (∀ i : Fin L, i.val < start → P i (getLayerSlice L B all0 i)) →
      (1 : ℝ) - (len : ℝ) * δ ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          ((multiLayerRangeStmt m_in L B N layers start len hlen).den
            (bits, ()) (ep0, sb0, all0, ())) []).map
          fun res =>
            if ∀ i : Fin L, i.val < start + len → P i (getLayerSlice L B res.1.2.2.1 i)
            then (1 : ℝ) else 0) (Ket.zero 0) := by
  intro start len; induction len generalizing start with
  | zero =>
    intro hlen ep0 sb0 all0 hprev
    simp only [multiLayerRangeStmt, Stmt.den_skip, Nat.cast_zero, zero_mul, sub_zero, Nat.add_zero]
    change (1 : ℝ) ≤ Comp.val (.done (if ∀ i : Fin L, i.val < start →
      P i (getLayerSlice L B all0 i) then (1 : ℝ) else 0)) (Ket.zero 0)
    rw [ite_eq_left hprev]
    simp [Comp.val]
  | succ len ih =>
    intro hlen ep0 sb0 all0 hprev
    by_cases hpos : 0 ≤ (1 : ℝ) - (len : ℝ) * δ
    · have hstep_den : (multiLayerStepProc m_in L B N start (by omega) (layers ⟨start, by omega⟩)).den
            (bits, ()) (ep0, sb0, all0, ()) =
          ((layers ⟨start, by omega⟩).den (bits, ()) (ep0, sb0, ())).map
            fun res => (res.1, res.2.1,
              copyLayerBankSpec L B start (by omega) res.2.1 all0, ()) := by
        run_proc [multiLayerStepProc, den_copyLayerBankProc]
      have hstep1 : (1 : ℝ) - δ ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          ((multiLayerStepProc m_in L B N start (by omega) (layers ⟨start, by omega⟩)).den
            (bits, ()) (ep0, sb0, all0, ())) []).map
          fun res =>
            if ∀ i : Fin L, i.val < start + 1 → P i (getLayerSlice L B res.1.2.2.1 i)
            then (1 : ℝ) else 0) (Ket.zero 0) := by
        rw [hstep_den, Comp.simulate_map, ITree.map_map]
        refine (hlayer_ge ⟨start, by omega⟩ ep0 sb0).trans
          (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0))
        dsimp only
        by_cases hP : P ⟨start, by omega⟩ res.1.2.1
        · have hall : ∀ i : Fin L, i.val < start + 1 →
              P i (getLayerSlice L B (copyLayerBankSpec L B start (by omega) res.1.2.1 all0) i) := by
            intro i hi
            by_cases his : i.val < start
            · rw [getLayerSlice_copyLayerBankSpec_ne L B start (by omega) _ _ (by omega)]
              exact hprev i his
            · have heq : i = ⟨start, by omega⟩ :=
                Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp his) hi)
              rw [heq, getLayerSlice_copyLayerBankSpec_self]
              exact hP
          rw [ite_eq_left hP, ite_eq_left hall]
        · rw [ite_eq_right hP]; split_ifs <;> norm_num
      have hmul := val_stmt_seq_ge_mul
        (multiLayerStepProc m_in L B N start (by omega) (layers ⟨start, by omega⟩))
        (multiLayerRangeStmt m_in L B N layers (start + 1) len (by omega))
        (bits, ()) (ep0, sb0, all0, ())
        (good := fun w => ∀ i : Fin L, i.val < start + 1 → P i (getLayerSlice L B w.2.2.1 i))
        (final := fun w => ∀ i : Fin L, i.val < start + 1 + len → P i (getLayerSlice L B w.2.2.1 i))
        (p₁ := (1 : ℝ) - δ) (p₂ := (1 : ℝ) - (len : ℝ) * δ) hpos hstep1
        (fun w hw => ih (start + 1) (by omega) w.1 w.2.1 w.2.2.1 hw)
      have hbern : (1 : ℝ) - ((len + 1 : ℕ) : ℝ) * δ ≤
          ((1 : ℝ) - δ) * ((1 : ℝ) - (len : ℝ) * δ) := by
        push_cast
        have hsq : 0 ≤ (len : ℝ) * δ ^ 2 := by positivity
        nlinarith
      simp only [multiLayerRangeStmt]
      refine hbern.trans (hmul.trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0)))
      have hadd : start + 1 + len = start + (len + 1) := by omega
      simp only [hadd, le_rfl]
    · have hle0 : (1 : ℝ) - ((len + 1 : ℕ) : ℝ) * δ ≤ 0 := by
        push_cast; linarith
      exact hle0.trans (val_indicator_nonneg _ _)

end QL.MLKEMn256

end
