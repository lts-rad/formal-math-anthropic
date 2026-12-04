/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectFullSolverBridge
public import QL.MLKEMn256.MLKEMDirectAmplification

/-!
# Heterogeneous Multi-Episode Adaptive Quantum-Classical Loop in `Crypto.Lang`

Extends `MLKEMDirectFullSolverBridge.lean` and `MLKEMDirectAmplification.lean` from a single
quantum episode to an arbitrary **heterogeneous sequence** `ss : List (Stmt ... [.vec 0 .one])`
of adaptive quantum-classical episodes (such as the `9` filtration queries of `MLWE.solutions`
at `J = 5 / 5 / 11` or the `14` central-series layers of `MLKEMUnitaryGroup`):

1. **`seqList ss`**: sequentially composes a heterogeneous list of `0`-persistent-qubit
   `Crypto.Lang.Stmt`s.
2. **`seqList_episodic`**: if every `s ∈ ss` satisfies `EpisodicTrace D`, then `seqList ss`
   satisfies `EpisodicTrace D` (coherent depth `D` is **invariant** in `ss.length`).
3. **`seqList_cost_eq`**: `(seqList ss).cost p E A = (ss.map fun s => s.cost p E A).sum`
   (exact linear cost with zero loop overhead).
4. **`seqList_ancillas_le`** & **`seqList_stack_le`**: ancilla count and stack depth are
   **invariant** in `ss.length` (`0` persistent qubits between episodes).
5. **`val_seqList_markov`**: exact heterogeneous Markov-chain / union bound — if step `t`
   transitions `Good t` to `Good (t + 1)` with Born-rule probability `≥ 1 - δ t` (`0 ≤ δ t`),
   then `seqList ss` transitions `Good 0` to `Good ss.length` with Born-rule probability
   **`≥ 1 - ∑ t : Fin ss.length, δ t.val`**.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum
open scoped Classical

/-! ## 1. Heterogeneous Sequential Composition `seqList` -/

/-- Sequentially compose a heterogeneous list of `0`-persistent-qubit `Crypto.Lang.Stmt`s. -/
@[expose] def seqList {R W : Lang.Ctx} :
    List (Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]) →
    Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]
  | [] => .skip
  | s :: ss => s.seq (seqList ss)

/-! ## 2. Invariant Coherent Depth, Exact Linear Cost, Invariant Ancillas & Stack -/

/-- If every episode `s ∈ ss` satisfies `EpisodicTrace D`, then `seqList ss` satisfies
`EpisodicTrace D` (coherent depth `D` is invariant in `ss.length`). -/
theorem seqList_episodic {R W : Lang.Ctx} (D : ℕ)
    (ss : List (Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]))
    (hss : ∀ s ∈ ss, ∀ r w, (s.den r w).All fun es _ => EpisodicTrace D es) :
    ∀ r w, ((seqList ss).den r w).All fun es _ => EpisodicTrace D es := by
  induction ss with
  | nil =>
    intro r w
    simp only [seqList, Stmt.den_skip]
    exact ITree.All.done EpisodicTrace.nil
  | cons s ss ih =>
    intro r w
    simp only [seqList, Stmt.den_seq]
    rw [ITree.all_bind]
    refine (hss s (List.mem_cons_self ..) r w).mono fun es₁ w₁ hep₁ => ?_
    refine (ih (fun s' hs' => hss s' (List.mem_cons_of_mem _ hs')) r w₁).mono fun es₂ _ hep₂ => ?_
    exact episodicTrace_append hep₁ hep₂

/-- Exact linear `Stmt.cost` of `seqList ss`. -/
theorem seqList_cost_eq {R W : Lang.Ctx}
    (ss : List (Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]))
    (p : Prices (Adjoin Empty) Empty) (E : Env) (A : Bounds) :
    (seqList ss).cost p E A = (ss.map fun s => s.cost p E A).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [seqList, Stmt.cost, List.map_cons, List.sum_cons, ih]

/-- Ancilla count of `seqList ss` is bounded by any uniform bound `Q` on its episodes. -/
theorem seqList_ancillas_le {R W : Lang.Ctx} (Q : ℕ)
    (ss : List (Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]))
    (hss : ∀ s ∈ ss, s.ancillas ≤ Q) :
    (seqList ss).ancillas ≤ Q := by
  induction ss with
  | nil => simp [seqList, Stmt.ancillas]
  | cons s ss ih =>
    simp only [seqList, Stmt.ancillas, max_le_iff]
    exact ⟨hss s (List.mem_cons_self ..), ih fun s' hs' => hss s' (List.mem_cons_of_mem _ hs')⟩

/-- Stack depth of `seqList ss` is bounded by any uniform bound `S` on its episodes. -/
theorem seqList_stack_le {R W : Lang.Ctx} (S : ℕ)
    (ss : List (Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]))
    (hss : ∀ s ∈ ss, s.stack ≤ S) :
    (seqList ss).stack ≤ S := by
  induction ss with
  | nil => simp [seqList, Stmt.stack]
  | cons s ss ih =>
    simp only [seqList, Stmt.stack, max_le_iff]
    exact ⟨hss s (List.mem_cons_self ..), ih fun s' hs' => hss s' (List.mem_cons_of_mem _ hs')⟩

/-! ## 3. Heterogeneous Markov-Chain / Union Bound for `seqList` -/

private lemma val_map_mono_local {α : Type} {t : Comp world α} {f g : α → ℝ}
    (hfg : ∀ a, f a ≤ g a) :
    ∀ {n : ℕ} (ψ : Ket n), Comp.val (t.map f) ψ ≤ Comp.val (t.map g) ψ := by
  induction t with
  | done a =>
    intro n ψ
    simp only [ITree.map, Comp.val]
    exact mul_le_mul_of_nonneg_right (hfg a) (nsq_nonneg ψ)
  | ask e q k ih =>
    intro n ψ
    cases e with
    | call D =>
      simp only [ITree.map, Comp.val, Ex]
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (ih x ψ) (Rat.cast_nonneg.2 (D.μ.mass_nonneg x))
    | qcall F => exact ih () _
    | idle _ => exact ih () _
    | gate g => exact ih () _
    | measure => exact Finset.sum_le_sum fun b _ => ih b _
    | alloc => exact ih () _
    | free => exact Finset.sum_le_sum fun z _ => ih () _
    | abort => simp [ITree.map, Comp.val]

private lemma val_map_const_mul_local {α : Type} {t : Comp world α} (c : ℝ) (f : α → ℝ) :
    ∀ {n : ℕ} (ψ : Ket n),
      Comp.val (t.map fun a => c * f a) ψ = c * Comp.val (t.map f) ψ := by
  induction t with
  | done a =>
    intro n ψ
    simp only [ITree.map, Comp.val]; ring
  | ask e q k ih =>
    intro n ψ
    cases e with
    | call D =>
      simp only [ITree.map, Comp.val, Ex, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [ih x ψ]; ring
    | qcall F => exact ih () _
    | idle _ => exact ih () _
    | gate g => exact ih () _
    | measure =>
      simp only [ITree.map, Comp.val, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => ih b _
    | alloc => exact ih () _
    | free =>
      simp only [ITree.map, Comp.val, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => ih () _
    | abort => simp [ITree.map, Comp.val]

private lemma val_map_nonneg_local {α : Type} {t : Comp world α} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) :
    ∀ {n : ℕ} (ψ : Ket n), 0 ≤ Comp.val (t.map f) ψ := by
  induction t with
  | done a =>
    intro n ψ
    simp only [ITree.map, Comp.val]
    exact mul_nonneg (hf a) (nsq_nonneg ψ)
  | ask e q k ih =>
    intro n ψ
    cases e with
    | call D =>
      simp only [ITree.map, Comp.val, Ex]
      exact Finset.sum_nonneg fun x _ =>
        mul_nonneg (Rat.cast_nonneg.2 (D.μ.mass_nonneg x)) (ih x ψ)
    | qcall F => exact ih () _
    | idle _ => exact ih () _
    | gate g => exact ih () _
    | measure => exact Finset.sum_nonneg fun b _ => ih b _
    | alloc => exact ih () _
    | free => exact Finset.sum_nonneg fun z _ => ih () _
    | abort => simp [ITree.map, Comp.val]

private lemma transcript_empty_eq_nil (cs : Transcript Arity.empty) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons h _ => exact nomatch h.1

/-- **Heterogeneous Markov-Chain / Union Bound for `seqList`**:
Given any sequence `ss` of `0`-persistent-qubit `Crypto.Lang.Stmt`s, invariants `Good : ℕ → W.Val → Prop`,
and per-step failure budgets `δ : ℕ → ℝ` (`0 ≤ δ t`), if every step `t < ss.length` maps
`Good t` into `Good (t + 1)` with Born-rule probability `≥ 1 - δ t`, then `seqList ss` maps
`Good 0` into `Good ss.length` with Born-rule probability `≥ 1 - ∑ t : Fin ss.length, δ t.val`. -/
theorem val_seqList_markov {R W : Lang.Ctx} (r : R.Val) :
    ∀ (ss : List (Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]))
      (Good : ℕ → W.Val → Prop) (δ : ℕ → ℝ),
      (∀ t : Fin ss.length, 0 ≤ δ t.val) →
      (∀ (t : Fin ss.length) (w : W.Val), Good t.val w →
        (1 : ℝ) - δ t.val ≤ Comp.val
          ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
            ((ss[t.val]'t.isLt).den r w) []).map
            fun res => if Good (t.val + 1) res.1 then (1 : ℝ) else 0)
          (Ket.zero 0)) →
      ∀ (w₀ : W.Val), Good 0 w₀ →
        (1 : ℝ) - (∑ t : Fin ss.length, δ t.val) ≤ Comp.val
          ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
            ((seqList ss).den r w₀) []).map
            fun res => if Good ss.length res.1 then (1 : ℝ) else 0)
          (Ket.zero 0)
  | [], Good, δ, _, _, w₀, h0 => by
    simp only [seqList, Stmt.den_skip, Comp.simulate, ITree.map, Comp.val, List.length_nil,
      Finset.univ_eq_empty, Finset.sum_empty, sub_zero, h0, ↓reduceIte, one_mul]
    have h : nsq (Ket.zero 0) = 1 := by
      change ∑ x : BitVec 0, ‖(Ket.zero 0) x‖ ^ 2 = 1
      rw [← ketNorm_sq, ketNorm_zero_ket]; norm_num
    linarith
  | s :: ss, Good, δ, hδ_nn, hstep, w₀, h0 => by
    have hsc : (s.den r w₀).Scoped 0 := by
      have hq : Crypto.Lang.numQubits ([.vec 0 .one] : List Crypto.Lang.Shape) = 0 := by
        simp [Crypto.Lang.numQubits]
      simpa only [hq] using s.isScoped r w₀
    have hsc_sim : (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (s.den r w₀) []).Scoped 0 :=
      hsc.simulate scoped_handler_empty []
    simp only [seqList, Stmt.den_seq, List.length_cons]
    rw [Comp.simulate_bind hsc, ITree.map_bind]
    have hvb := val_bind_ketZero_zero hsc_sim
      (fun a => (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((seqList ss).den r a.1) a.2).map
        fun res => if Good (ss.length + 1) res.1 then (1 : ℝ) else 0)
    -- Inductive hypothesis on the tail `ss` with shifted invariant `fun k => Good (k + 1)`
    have htail : ∀ w₁ : W.Val, Good 1 w₁ →
        (1 : ℝ) - (∑ t : Fin ss.length, δ (t.val + 1)) ≤ Comp.val
          ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
            ((seqList ss).den r w₁) []).map
            fun res => if Good (ss.length + 1) res.1 then (1 : ℝ) else 0)
          (Ket.zero 0) := by
      intro w₁ hw₁
      have h := val_seqList_markov r ss (fun k => Good (k + 1)) (fun k => δ (k + 1))
        (fun t => hδ_nn ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)
        (fun t w hw => by
          simpa [Nat.add_assoc] using hstep ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ w hw)
        w₁ hw₁
      simpa [Nat.add_comm] using h
    -- Split the sum `∑ t : Fin (ss.length + 1), δ t.val = δ 0 + ∑ t : Fin ss.length, δ (t.val + 1)`
    have hsum_split : (∑ t : Fin (ss.length + 1), δ t.val) =
        δ 0 + ∑ t : Fin ss.length, δ (t.val + 1) := by
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsum_split]
    let p_tail : ℝ := max 0 (1 - ∑ t : Fin ss.length, δ (t.val + 1))
    have hp_tail_nn : 0 ≤ p_tail := le_max_left _ _
    have hpointwise : ∀ a : W.Val × Transcript Arity.empty,
        p_tail * (if Good 1 a.1 then (1 : ℝ) else 0) ≤
        Comp.val
          ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
            ((seqList ss).den r a.1) a.2).map
            fun res => if Good (ss.length + 1) res.1 then (1 : ℝ) else 0)
          (Ket.zero 0) := by
      intro a
      rw [transcript_empty_eq_nil a.2]
      by_cases hg : Good 1 a.1
      · simp only [hg, ↓reduceIte, mul_one]
        have hnn : (0 : ℝ) ≤ Comp.val
            ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
              ((seqList ss).den r a.1) []).map
              fun res => if Good (ss.length + 1) res.1 then (1 : ℝ) else 0)
            (Ket.zero 0) :=
          val_map_nonneg_local (fun _ => by split_ifs <;> norm_num) _
        exact max_le hnn (htail a.1 hg)
      · simp only [hg, ↓reduceIte, mul_zero]
        exact val_map_nonneg_local (fun _ => by split_ifs <;> norm_num) _
    have hmono := val_map_mono_local
      (t := Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0 (s.den r w₀) [])
      hpointwise (Ket.zero 0)
    rw [val_map_const_mul_local] at hmono
    have hfirst : (1 : ℝ) - δ 0 ≤ Comp.val
        ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0 (s.den r w₀) []).map
          fun res => if Good 1 res.1 then (1 : ℝ) else 0)
        (Ket.zero 0) := by
      simpa using hstep ⟨0, Nat.zero_lt_succ _⟩ w₀ h0
    have hδ0_nn : 0 ≤ δ 0 := hδ_nn ⟨0, Nat.zero_lt_succ _⟩
    have htail_nn : 0 ≤ ∑ t : Fin ss.length, δ (t.val + 1) :=
      Finset.sum_nonneg fun t _ => hδ_nn ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩
    have hprod : (1 : ℝ) - (δ 0 + ∑ t : Fin ss.length, δ (t.val + 1)) ≤ p_tail * ((1 : ℝ) - δ 0) := by
      by_cases hle1 : ∑ t : Fin ss.length, δ (t.val + 1) ≤ 1
      · have hpt : p_tail = 1 - ∑ t : Fin ss.length, δ (t.val + 1) :=
          max_eq_right (by linarith)
        rw [hpt]
        nlinarith
      · have hpt : p_tail = 0 := max_eq_left (by linarith)
        rw [hpt, zero_mul]
        linarith
    have hfin := hprod.trans ((mul_le_mul_of_nonneg_left hfirst hp_tail_nn).trans hmono)
    exact hfin.trans_eq hvb.symm

end QL.MLKEMn256
