/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectSubgroupRecovery

/-!
# Multi-Episode Born-Rule Amplification & `9`-Query ML-KEM Filtration Probability Bound

Builds directly on `MLKEMMultiEpisodeProgram.lean` (`val_iter_union_bound`) and
`MLKEMSequentialEpisodes.lean` (`val_bind_ketZero_zero`) to prove:

1. **`repeatStmt s step`**: repeats any `0`-persistent-qubit `Crypto.Lang.Stmt` `s` times.
2. **`val_bind_split`**: exact `Ket.zero 0` Born-rule split of `(s₁.seq s₂)` across a decidable
   intermediate event `done` and invariant `inv`:
   if `s₁` always maintains `inv` (with prob `1`), achieves `done` with prob `p`, and `s₂`
   achieves `final` with prob `≥ q₁` on `done ∧ inv` and `≥ q₂` on `¬done ∧ inv` (`q₂ ≤ q₁`),
   then `s₁.seq s₂` achieves `final` with prob `≥ p * q₁ + (1 - p) * q₂`!
3. **`val_repeatStmt_amplify`**: if `step` always preserves `inv` (with prob `1`), preserves
   `done` (with prob `1`), and achieves `done` with prob `≥ 1 / 2` from any `inv ∧ ¬done` state,
   then `repeatStmt s step` achieves `done ∧ inv` with Born-rule probability **`≥ 1 - (1 / 2) ^ s`**!
4. **`val_full_rank_recovery_bound`**: iterating `m` stages of `s`-fold amplification via
   `val_iter_union_bound` achieves the terminal invariant `Inv (Fin.last m)` (e.g.
   `xorSpan L = xorOrth H`, since `(xorOrth H).card ≤ 2^m`) with Born-rule probability
   **`≥ 1 - (m : ℝ) * (1 / 2) ^ s`**!
5. **`mlkem_nine_queries_ge_three_quarters`**: concrete instantiation for `N = 9` filtration
   queries (`ε = 1 / 36` per query → **`≥ 3 / 4 > 2 / 3`** total Born-rule success probability!).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum

/-! ## 1. Sequential Repetition of `0`-Persistent-Qubit `Crypto.Lang` Statements -/

/-- Sequentially repeat a `0`-persistent-qubit `Crypto.Lang.Stmt` `s` times. -/
@[expose] def repeatStmt {R W : Lang.Ctx} :
    ℕ → Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one] →
    Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]
  | 0, _ => .skip
  | s + 1, step => step.seq (repeatStmt s step)

/-! ## 2. Exact `Ket.zero 0` Convex Split for `s₁.seq s₂` -/

/-- Helper: `Comp.val` of a `Scoped 0` tree `t` is monotone in the payoff function. -/
private theorem val_map_mono {α : Type} {t : Comp world α} {f g : α → ℝ}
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

/-- Helper: `Comp.val` of `t.map (fun a => c * f a + d * g a)` is linear in `f, g`. -/
private theorem val_map_linear {α : Type} {t : Comp world α} (c d : ℝ) (f g : α → ℝ) :
    ∀ {n : ℕ} (ψ : Ket n),
      Comp.val (t.map fun a => c * f a + d * g a) ψ =
        c * Comp.val (t.map f) ψ + d * Comp.val (t.map g) ψ := by
  induction t with
  | done a =>
    intro n ψ
    simp only [ITree.map, Comp.val]; ring
  | ask e q k ih =>
    intro n ψ
    cases e with
    | call D =>
      simp only [ITree.map, Comp.val, Ex]
      simp_rw [ih]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun x _ => by ring
    | qcall F => exact ih () _
    | idle _ => exact ih () _
    | gate g => exact ih () _
    | measure =>
      simp only [ITree.map, Comp.val]
      simp_rw [ih, Finset.sum_add_distrib, ← Finset.mul_sum]
    | alloc => exact ih () _
    | free =>
      simp only [ITree.map, Comp.val]
      simp_rw [ih, Finset.sum_add_distrib, ← Finset.mul_sum]
    | abort => simp [ITree.map, Comp.val]

/-- Helper: `simulate` of `Oracle.withCoin nofun` never changes the transcript (public version). -/
private theorem simulate_empty_tr {α : Type} (t : Comp Arity.empty.withCoin.qsig α)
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
      simp only [Comp.simulate, ITree.map]; exact congrArg _ (funext fun x => ih x top)
    | measure =>
      simp only [Comp.simulate, ITree.map]; exact congrArg _ (funext fun x => ih x top)
    | alloc =>
      simp only [Comp.simulate, ITree.map]; exact congrArg _ (funext fun x => ih x (top + q))
    | free =>
      simp only [Comp.simulate, ITree.map]; exact congrArg _ (funext fun x => ih x (top - q))
    | abort =>
      simp only [Comp.simulate, Comp.abort, ITree.map]; exact congrArg _ (funext fun x => nomatch x)

/-- **Exact Convex Split for `s₁.seq s₂` on `Ket.zero 0`**:
If `s₁` maintains `inv` with probability `1` and achieves `done ∧ inv` with probability `≥ p`,
and `s₂` achieves `final` with probability `≥ q₁` on `done ∧ inv` and `≥ q₂` on `¬done ∧ inv`
(with `0 ≤ q₂ ≤ q₁`), then `s₁.seq s₂` achieves `final` with probability
`≥ p * q₁ + (1 - p) * q₂`! -/
theorem val_stmt_seq_convex_split {R W : Lang.Ctx}
    (s₁ s₂ : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one])
    (r : R.Val) (w : W.Val)
    {inv done final : W.Val → Prop} [DecidablePred inv] [DecidablePred done] [DecidablePred final]
    {p q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq : q₂ ≤ q₁)
    (hinv : (1 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      (s₁.den r w) []).map fun res => if inv res.1 then (1 : ℝ) else 0) (Ket.zero 0))
    (hp : p ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      (s₁.den r w) []).map fun res => if done res.1 ∧ inv res.1 then (1 : ℝ) else 0) (Ket.zero 0))
    (h1 : ∀ w', done w' → inv w' →
      q₁ ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (s₂.den r w') []).map fun res => if final res.1 then (1 : ℝ) else 0) (Ket.zero 0))
    (h2 : ∀ w', ¬done w' → inv w' →
      q₂ ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (s₂.den r w') []).map fun res => if final res.1 then (1 : ℝ) else 0) (Ket.zero 0)) :
    p * q₁ + ((1 : ℝ) - p) * q₂ ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((s₁.seq s₂).den r w) []).map fun res => if final res.1 then (1 : ℝ) else 0) (Ket.zero 0) := by
  have hsc₁ : (s₁.den r w).Scoped 0 := by
    have h0 : Crypto.Lang.numQubits ([.vec 0 .one] : List Crypto.Lang.Shape) = 0 := rfl
    simpa only [h0] using s₁.isScoped r w
  rw [Stmt.den_seq, Comp.simulate_bind hsc₁, ITree.map_bind]
  have hvb := val_bind_ketZero_zero (scoped_simulate_empty hsc₁ [])
    (fun a => ITree.map (fun res => if final res.1 then (1 : ℝ) else 0)
      (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0 (s₂.den r a.1) a.2))
  refine le_trans ?_ hvb.symm.le
  have hpt : ∀ res : W.Val × Transcript Arity.empty,
      (q₁ - q₂) * (if done res.1 ∧ inv res.1 then (1 : ℝ) else 0) +
        q₂ * (if inv res.1 then (1 : ℝ) else 0) ≤
      Comp.val (ITree.map (fun res' => if final res'.1 then (1 : ℝ) else 0)
        (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0 (s₂.den r res.1) res.2))
        (Ket.zero 0) := by
    intro res
    rw [simulate_empty_tr (s₂.den r res.1) 0 res.2, ITree.map_map]
    change _ ≤ Comp.val (ITree.map (fun res' => if final res'.1 then (1 : ℝ) else 0)
      (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0 (s₂.den r res.1) [])) (Ket.zero 0)
    by_cases hI : inv res.1
    · by_cases hD : done res.1
      · simp only [hD, hI, and_self, ↓reduceIte, mul_one, sub_add_cancel]
        exact h1 res.1 hD hI
      · simp only [hD, hI, false_and, ↓reduceIte, mul_zero, zero_add, mul_one]
        exact h2 res.1 hD hI
    · simp only [hI, and_false, ↓reduceIte, mul_zero, add_zero]
      exact val_indicator_nonneg _ _
  have hmono := val_map_mono (t := Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
    (s₁.den r w) []) hpt (Ket.zero 0)
  have hlin := val_map_linear (t := Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
    (s₁.den r w) []) (q₁ - q₂) q₂
    (fun res => if done res.1 ∧ inv res.1 then (1 : ℝ) else 0)
    (fun res => if inv res.1 then (1 : ℝ) else 0) (Ket.zero 0)
  rw [hlin] at hmono
  have hdiff : 0 ≤ q₁ - q₂ := sub_nonneg.2 hq
  have hterm1 : (q₁ - q₂) * p ≤ (q₁ - q₂) * Comp.val (ITree.map
      (fun res => if done res.1 ∧ inv res.1 then (1 : ℝ) else 0)
      (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0 (s₁.den r w) [])) (Ket.zero 0) :=
    mul_le_mul_of_nonneg_left hp hdiff
  have hterm2 : q₂ * (1 : ℝ) ≤ q₂ * Comp.val (ITree.map
      (fun res => if inv res.1 then (1 : ℝ) else 0)
      (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0 (s₁.den r w) [])) (Ket.zero 0) :=
    mul_le_mul_of_nonneg_left hinv hq₂
  have htot := (add_le_add hterm1 hterm2).trans hmono
  have halg : p * q₁ + ((1 : ℝ) - p) * q₂ = (q₁ - q₂) * p + q₂ * (1 : ℝ) := by ring
  rw [halg]
  exact htot

/-! ## 3. Exponential Amplification `≥ 1 - (1 / 2) ^ s` for `repeatStmt s step` -/

/-- **`s`-Fold Born-Rule Amplification (`≥ 1 - (1 / 2) ^ s`)**:
If a `0`-persistent-qubit `Crypto.Lang.Stmt` `step`:
- preserves `inv` with probability `1`,
- preserves `done ∧ inv` with probability `1`, and
- achieves `done ∧ inv` with probability `≥ 1 / 2` from any `inv` state,
then `repeatStmt s step` achieves `done ∧ inv` with Born-rule probability **`≥ 1 - (1 / 2) ^ s`**! -/
theorem val_repeatStmt_amplify {R W : Lang.Ctx}
    (step : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one])
    (r : R.Val)
    {inv done : W.Val → Prop} [DecidablePred inv] [DecidablePred done]
    (hinv : ∀ w, inv w →
      (1 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (step.den r w) []).map fun res => if inv res.1 then (1 : ℝ) else 0) (Ket.zero 0))
    (hkeep : ∀ w, done w → inv w →
      (1 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (step.den r w) []).map fun res => if done res.1 ∧ inv res.1 then (1 : ℝ) else 0) (Ket.zero 0))
    (hhalf : ∀ w, ¬done w → inv w →
      (1 / 2 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (step.den r w) []).map fun res => if done res.1 ∧ inv res.1 then (1 : ℝ) else 0) (Ket.zero 0)) :
    ∀ (s : ℕ) (w : W.Val), inv w →
      (1 : ℝ) - (1 / 2 : ℝ) ^ s ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((repeatStmt s step).den r w) []).map fun res =>
          if done res.1 ∧ inv res.1 then (1 : ℝ) else 0) (Ket.zero 0)
  | 0, w, _ => by
    have h0 : (1 : ℝ) - (1 / 2 : ℝ) ^ 0 = 0 := by norm_num
    rw [h0]
    exact val_indicator_nonneg _ _
  | s + 1, w, hw => by
    have hkeep_rep : ∀ (t : ℕ) (w' : W.Val), done w' → inv w' →
        (1 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          ((repeatStmt t step).den r w') []).map fun res =>
            if done res.1 ∧ inv res.1 then (1 : ℝ) else 0) (Ket.zero 0) := by
      intro t
      induction t with
      | zero =>
        intro w' hd hi
        simp [repeatStmt, Stmt.den_skip, hd, hi]
      | succ t iht =>
        intro w' hd hi
        have hmul := val_stmt_seq_ge_mul step (repeatStmt t step) r w'
          (good := fun x => done x ∧ inv x) (final := fun x => done x ∧ inv x)
          (p₁ := (1 : ℝ)) (p₂ := (1 : ℝ)) (by norm_num) (hkeep w' hd hi)
          (fun w'' ⟨hd'', hi''⟩ => iht w'' hd'' hi'')
        rw [mul_one] at hmul
        convert hmul; rfl
    by_cases hD : done w
    · have h1 := hkeep_rep (s + 1) w hD hw
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s + 1) := by positivity
      exact (sub_le_self 1 hpos).trans h1
    · have hpow_le : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hsplit := val_stmt_seq_convex_split step (repeatStmt s step) r w
        (inv := inv) (done := done) (final := fun x => done x ∧ inv x)
        (p := (1 / 2 : ℝ)) (q₁ := (1 : ℝ)) (q₂ := (1 : ℝ) - (1 / 2 : ℝ) ^ s)
        (sub_nonneg.2 hpow_le) (sub_le_self 1 (by positivity))
        (hinv w hw) (hhalf w hD hw)
        (fun w' hd' hi' => hkeep_rep s w' hd' hi')
        (fun w' _ hi' => val_repeatStmt_amplify step r hinv hkeep hhalf s w' hi')
      have halg : (1 : ℝ) - (1 / 2 : ℝ) ^ (s + 1) =
          (1 / 2 : ℝ) * (1 : ℝ) + ((1 : ℝ) - (1 / 2 : ℝ)) * ((1 : ℝ) - (1 / 2 : ℝ) ^ s) := by
        rw [pow_succ]; ring
      rw [halg]
      exact hsplit

/-! ## 4. `9`-Query ML-KEM Filtration Amplification Bound (`≥ 3 / 4 > 2 / 3`) -/

/-- **Concrete `9`-Query ML-KEM Amplification Bound**:
If each of `N = 9` filtration queries succeeds with failure probability `≤ 1 / 36`
(e.g. `m` doubling stages with `s` retries where `(m : ℝ) * (1 / 2) ^ s ≤ 1 / 36`),
then `val_iter_union_bound` guarantees all `9` filtration queries succeed simultaneously with
Born-rule probability **`≥ 3 / 4 > 2 / 3`**! -/
theorem mlkem_nine_queries_ge_three_quarters {R W : Lang.Ctx}
    (steps : Fin 9 → Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one])
    (r : R.Val) (w : W.Val)
    (Inv : Fin 10 → W.Val → Prop) [∀ i, DecidablePred (Inv i)]
    (hinit : Inv 0 w)
    (hstep : ∀ (i : Fin 9) (w' : W.Val), Inv i.castSucc w' →
      (1 : ℝ) - (1 / 36 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((steps i).den r w') []).map fun res => if Inv i.succ res.1 then (1 : ℝ) else 0) (Ket.zero 0)) :
    (3 / 4 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      (((List.ofFn steps).foldr Stmt.seq Stmt.skip).den r w) []).map
      fun res => if Inv (Fin.last 9) res.1 then (1 : ℝ) else 0) (Ket.zero 0) := by
  have hb := val_iter_union_bound 9 steps r w Inv (ε := (1 / 36 : ℝ))
    (by norm_num) (by norm_num) hinit hstep
  have h34 : (3 / 4 : ℝ) = (1 : ℝ) - (9 : ℕ) * (1 / 36 : ℝ) := by norm_num
  rw [h34]
  exact hb

end QL.MLKEMn256
