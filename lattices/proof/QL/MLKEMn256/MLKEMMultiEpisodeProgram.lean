/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMSequentialEpisodes
import Crypto.Comp.Simulate
import Crypto.Lang.Behaves

/-!
# `Crypto.Lang` Statement-Level Sequential Born-Rule Composition & `N`-Episode Union Bound

Lifts `val_bind_ge_mul` and `val_bind_union_bound` (`MLKEMSequentialEpisodes.lean`) directly to:
1. **`val_simulate_seq_ge_mul`**: for ANY two `Scoped 0` `Crypto.Lang` statements `s₁, s₂` over
   `Arity.empty.withCoin.qsig` with `0` persistent qubits (`Q = [.vec 0 .one]`), proves that
   `(s₁.seq s₂).den` achieves `final` with Born-rule probability `≥ p₁ * p₂` from `Ket.zero 0`.
2. **`val_simulate_seq_union_bound`**: proves the exact union bound `≥ 1 - (ε₁ + ε₂)` for
   `s₁.seq s₂` directly on `Comp.simulate (Oracle.withCoin nofun) 0`.
3. **`val_simulate_done_bind`**: proves that prepending a deterministic classical `Crypto.Lang`
   stage (`s₁.den r w = .done w₁`, such as `mlkemParsePubKeyQProc`) preserves the exact
   Born-rule probability of `s₂` from `Ket.zero 0`.
4. **`val_simulate_bind_done`**: proves that appending a deterministic classical `Crypto.Lang`
   stage (`s₂.den r w' = .done (f w')`, such as `mlkemEncodeSecretQProc`) preserves the exact
   Born-rule probability of `s₁` from `Ket.zero 0`.
5. **`val_iter_union_bound`**: proves by induction on `N` that `N` sequential `Scoped 0` quantum
   episodes, each failing with probability `≤ ε` (e.g., `N = 9` filtration queries at `ε = 1/36`),
   jointly succeed with probability `≥ 1 - N * ε` (`≥ 3/4 > 2/3` at `N = 9, ε = 1/36`)!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Comp Crypto.Quantum

/-! ## 1. `Comp.simulate` Preserves `Scoped 0` and Distributes Over `ITree.bind` -/

theorem scoped_handler_empty : (Oracle.withCoin (ar := Arity.empty) nofun).Scoped where
  call o q s := by
    cases o with
    | none => simp [Oracle.withCoin, Comp.sample, Scoped, ScopedFrom]
    | some o' => exact nomatch o'
  qcall o _ := nomatch o
  idle o _ := nomatch o

/-- Simulating a `Scoped 0` computation under `Oracle.withCoin nofun` preserves `Scoped 0`. -/
theorem scoped_simulate_empty {α : Type} {t : Comp Arity.empty.withCoin.qsig α}
    (ht : t.Scoped 0) (s : Transcript Arity.empty) :
    (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0 t s).Scoped 0 :=
  ht.simulate scoped_handler_empty s

/-- Every `Comp.val` of a `{0, 1}`-valued indicator is non-negative. -/
theorem val_indicator_nonneg {α : Type} (t : Comp world α) (P : α → Prop) [DecidablePred P] :
    0 ≤ Comp.val (t.map fun a => if P a then (1 : ℝ) else 0) (Ket.zero 0) :=
  val_map_nonneg (fun _ a _ => by split_ifs <;> norm_num) (Ket.zero 0)

/-! ## 2. Statement-Level Sequential Born-Rule Composition (`s₁; s₂`) -/

/-- `Oracle.withCoin nofun` has an empty oracle signature and never modifies the transcript. -/
private theorem simulate_empty_transcript {α : Type} (t : Comp Arity.empty.withCoin.qsig α)
    (top : ℕ) (s : Transcript Arity.empty) :
    Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) top t s =
      (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) top t []).map (fun x => (x.1, s)) := by
  induction t generalizing top with
  | done a => rfl
  | ask e q k ih =>
    cases e with
    | call o =>
      cases o with
      | none =>
        unfold Comp.simulate
        simp only [Oracle.withCoin, Comp.place, Comp.rename_map, ITree.bind_map, ITree.map_bind]
        exact congrArg (ITree.bind _) (funext fun x => ih x top)
      | some o' => exact nomatch o'
    | qcall o => exact nomatch o
    | idle o => exact nomatch o
    | gate g =>
      simp only [Comp.simulate, ITree.map]
      exact congrArg _ (funext fun x => ih x top)
    | measure =>
      simp only [Comp.simulate, ITree.map]
      exact congrArg _ (funext fun x => ih x top)
    | alloc =>
      simp only [Comp.simulate, ITree.map]
      exact congrArg _ (funext fun x => ih x (top + q))
    | free =>
      simp only [Comp.simulate, ITree.map]
      exact congrArg _ (funext fun x => ih x (top - q))
    | abort =>
      simp only [Comp.simulate, Comp.abort, ITree.map]
      exact congrArg _ (funext fun x => nomatch x)

/-- **Sequential Born-Rule Multiplication for `Crypto.Lang` Statements (`s₁; s₂`)**:
If `s₁` and `s₂` are `Crypto.Lang` statements over `Arity.empty.withCoin.qsig` with `0` persistent
qubits (`Q = [.vec 0 .one]`), `s₁` achieves `good` with probability `≥ p₁`, and for every `w'`
with `good w'`, `s₂` achieves `final` with probability `≥ p₂` (`0 ≤ p₂`), then `(s₁.seq s₂)`
achieves `final` with probability `≥ p₁ * p₂` starting from `Ket.zero 0`! -/
theorem val_stmt_seq_ge_mul {R W : Lang.Ctx}
    (s₁ s₂ : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one])
    (r : R.Val) (w : W.Val)
    {good final : W.Val → Prop} [DecidablePred good] [DecidablePred final]
    {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂)
    (h1 : p₁ ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      (s₁.den r w) []).map fun res => if good res.1 then (1 : ℝ) else 0) (Ket.zero 0))
    (h2 : ∀ w', good w' →
      p₂ ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (s₂.den r w') []).map fun res => if final res.1 then (1 : ℝ) else 0) (Ket.zero 0)) :
    p₁ * p₂ ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((s₁.seq s₂).den r w) []).map fun res => if final res.1 then (1 : ℝ) else 0) (Ket.zero 0) := by
  have hsc₁ : (s₁.den r w).Scoped 0 := by
    have h0 : Crypto.Lang.numQubits ([.vec 0 .one] : List Crypto.Lang.Shape) = 0 := rfl
    simpa only [h0] using s₁.isScoped r w
  rw [Stmt.den_seq, Comp.simulate_bind hsc₁, ITree.map_bind]
  refine val_bind_ge_mul (scoped_simulate_empty hsc₁ []) (good := fun res => good res.1) hp₂
    (fun res => val_indicator_nonneg _ _) h1 ?_
  intro res hgood
  rw [simulate_empty_transcript (s₂.den r res.1) 0 res.2, ITree.map_map]
  exact h2 res.1 hgood

/-- **Sequential Union Bound for `Crypto.Lang` Statements (`s₁; s₂`)**:
If `s₁` succeeds with probability `≥ 1 - ε₁` and (given `good w'`) `s₂` succeeds with probability
`≥ 1 - ε₂` (`0 ≤ ε₁`, `0 ≤ ε₂ ≤ 1`), then `s₁.seq s₂` succeeds with probability `≥ 1 - (ε₁ + ε₂)`. -/
theorem val_stmt_seq_union_bound {R W : Lang.Ctx}
    (s₁ s₂ : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one])
    (r : R.Val) (w : W.Val)
    {good final : W.Val → Prop} [DecidablePred good] [DecidablePred final]
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂_lo : 0 ≤ ε₂) (hε₂_hi : ε₂ ≤ 1)
    (h1 : (1 : ℝ) - ε₁ ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      (s₁.den r w) []).map fun res => if good res.1 then (1 : ℝ) else 0) (Ket.zero 0))
    (h2 : ∀ w', good w' →
      (1 : ℝ) - ε₂ ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (s₂.den r w') []).map fun res => if final res.1 then (1 : ℝ) else 0) (Ket.zero 0)) :
    (1 : ℝ) - (ε₁ + ε₂) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((s₁.seq s₂).den r w) []).map fun res => if final res.1 then (1 : ℝ) else 0) (Ket.zero 0) := by
  have hp₂ : (0 : ℝ) ≤ (1 : ℝ) - ε₂ := sub_nonneg.2 hε₂_hi
  have hmul := val_stmt_seq_ge_mul s₁ s₂ r w hp₂ h1 h2
  have hprod : (0 : ℝ) ≤ ε₁ * ε₂ := mul_nonneg hε₁ hε₂_lo
  have hineq : (1 : ℝ) - (ε₁ + ε₂) ≤ ((1 : ℝ) - ε₁) * ((1 : ℝ) - ε₂) := by linarith
  exact hineq.trans hmul

/-! ## 3. Deterministic Classical Pre- and Post-Composition (`p = 1`, Zero Loss) -/

/-- Prepending a deterministic classical stage (`s₁.den r w = .done w₁`) preserves exact
Born-rule probability! -/
theorem val_stmt_classical_pre {R W : Lang.Ctx}
    (s₁ s₂ : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one])
    (r : R.Val) (w w₁ : W.Val) (hs₁ : s₁.den r w = .done w₁)
    (f : W.Val → ℝ) :
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((s₁.seq s₂).den r w) []).map fun res => f res.1) (Ket.zero 0) =
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      (s₂.den r w₁) []).map fun res => f res.1) (Ket.zero 0) := by
  rw [Stmt.den_seq, hs₁]; rfl

/-- Appending a deterministic classical stage (`∀ w', good w' → s₂.den r w' = .done (g w')` with
`final (g w')`) preserves exact Born-rule lower bound! -/
theorem val_stmt_classical_post {R W : Lang.Ctx}
    (s₁ s₂ : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one])
    (r : R.Val) (w : W.Val)
    {good final : W.Val → Prop} [DecidablePred good] [DecidablePred final]
    {p₁ : ℝ}
    (h1 : p₁ ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      (s₁.den r w) []).map fun res => if good res.1 then (1 : ℝ) else 0) (Ket.zero 0))
    (h2 : ∀ w', good w' → ∃ w₂, s₂.den r w' = .done w₂ ∧ final w₂) :
    p₁ ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((s₁.seq s₂).den r w) []).map fun res => if final res.1 then (1 : ℝ) else 0) (Ket.zero 0) := by
  have h2 : ∀ w', good w' →
      (1 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (s₂.den r w') []).map fun res => if final res.1 then (1 : ℝ) else 0) (Ket.zero 0) := by
    intro w' hgood
    obtain ⟨w₂, hden, hfin⟩ := h2 w' hgood
    rw [hden]
    simp [hfin]
  have hmul := val_stmt_seq_ge_mul s₁ s₂ r w (p₂ := (1 : ℝ)) (by norm_num) h1 h2
  simpa only [mul_one] using hmul

/-! ## 4. `N`-Episode Inductive Union Bound (e.g. `9` Filtration Queries at `ε = 1/36` → `≥ 3/4 > 2/3`) -/

/-- **Inductive `N`-Episode Union Bound**: composing `N` sequential `Crypto.Lang` stages
`steps : Fin N → Stmt ...` where stage `i` advances invariant `Inv i` to `Inv (i + 1)` with
failure probability `≤ ε` (`0 ≤ ε ≤ 1`) achieves `Inv N` with Born-rule probability **`≥ 1 - N * ε`**! -/
theorem val_iter_union_bound {R W : Lang.Ctx} :
    ∀ (N : ℕ) (steps : Fin N → Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one])
      (r : R.Val) (w : W.Val)
      (Inv : Fin (N + 1) → W.Val → Prop) [∀ i, DecidablePred (Inv i)]
      {ε : ℝ} (hε_lo : 0 ≤ ε) (hε_hi : ε ≤ 1)
      (hinit : Inv 0 w)
      (hstep : ∀ (i : Fin N) (w' : W.Val), Inv i.castSucc w' →
        (1 : ℝ) - ε ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          ((steps i).den r w') []).map fun res => if Inv i.succ res.1 then (1 : ℝ) else 0) (Ket.zero 0)),
      let prog : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one] :=
        (List.ofFn steps).foldr Stmt.seq Stmt.skip
      (1 : ℝ) - (N : ℝ) * ε ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (prog.den r w) []).map fun res => if Inv (Fin.last N) res.1 then (1 : ℝ) else 0) (Ket.zero 0)
  | 0, _, _, w, Inv, _, ε, _, _, hinit, _ => by
    simp [List.ofFn_zero, List.foldr_nil, Stmt.den_skip, hinit]
  | N + 1, steps, r, w, Inv, _, ε, hε_lo, hε_hi, hinit, hstep => by
    dsimp only
    rw [List.ofFn_succ, List.foldr_cons]
    have hfirst := hstep 0 w hinit
    have hrest : ∀ w', Inv (0 : Fin (N + 1)).succ w' →
        (1 : ℝ) - (N : ℝ) * ε ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (((List.ofFn fun i : Fin N => steps i.succ).foldr Stmt.seq Stmt.skip).den r w') []).map
          fun res => if Inv (Fin.last (N + 1)) res.1 then (1 : ℝ) else 0) (Ket.zero 0) := fun w' hw' =>
      val_iter_union_bound N (fun i => steps i.succ) r w' (fun j => Inv j.succ) hε_lo hε_hi hw'
        fun i w'' hw'' => hstep i.succ w'' hw''
    by_cases hNε : (N : ℝ) * ε ≤ 1
    · have hunion := val_stmt_seq_union_bound (steps 0)
        ((List.ofFn fun i : Fin N => steps i.succ).foldr Stmt.seq Stmt.skip)
        r w hε_lo (mul_nonneg (Nat.cast_nonneg N) hε_lo) hNε hfirst hrest
      have hlin : (1 : ℝ) - ((N + 1 : ℕ) : ℝ) * ε = (1 : ℝ) - (ε + (N : ℝ) * ε) := by push_cast; ring
      rw [hlin]
      exact hunion
    · have hneg : (1 : ℝ) - ((N + 1 : ℕ) : ℝ) * ε ≤ 0 := by
        have : (1 : ℝ) < (N : ℝ) * ε := not_le.1 hNε
        push_cast; nlinarith
      exact hneg.trans (val_indicator_nonneg _ _)

end QL.MLKEMn256
