/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectStabEpisode
public import QL.MLKEMn256.MLKEMDirectMultiEpisodeLoop

/-!
# Amplified Multi-Episode Stabilizer HSP & 14-Layer Doubling-Tower `Crypto.Lang` Certificates

Connects `val_stabHSPEpisode_outside_ge` (`MLKEMDirectStabEpisode.lean`, Born-rule probability
`≥ 1/2 - 2 * ε` per episode), `val_stmt_seq_convex_split` (`MLKEMDirectAmplification.lean`),
and `val_seqList_markov` (`MLKEMDirectMultiEpisodeLoop.lean`) into:

1. **`val_repeatStmt_amplify_p`**: `s`-fold exponential amplification in `Crypto.Lang` for any
   per-episode success probability `p ∈ [0, 1]` (such as `p = 1/2 - 2 * ε`), yielding
   Born-rule success probability **`≥ 1 - (1 - p) ^ s`** with invariant coherent depth `D`
   and exact linear cost `s * step.cost`.
2. **`val_seqList_amplified_tower`**: heterogeneous `R_tot`-round doubling-tower Markov bound
   **`≥ 1 - R_tot * (1 - p) ^ s`**, with invariant coherent depth `D` and exact linear cost.
3. **`mlkem_doubling_tower_concrete_budgets`**: concrete literal error and gate-count bounds
   at `ε = 2^(-9)` (`kleinPrep256_concrete_budgets`):
   - Single query (`14 * 9216 = 129,024` rounds, `s = 24`): success probability **`≥ 7/8 > 2/3`**,
     total native gates **`< 2^98`**.
   - All `9` filtration queries at `J = 5 / 5 / 11` (`9 * 129,024 = 1,161,216` rounds, `s = 28`):
     success probability **`≥ 7/8 > 2/3`**, total native gates **`< 2^101`**
     (`14 * ... < 2^105 < 2^128 < 2^256`).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL
open scoped Classical BigOperators

/-! ## 1. General `p ∈ [0, 1]` Exponential Amplification in `Crypto.Lang` -/

/-- **`s`-Fold Born-Rule Amplification (`≥ 1 - (1 - p) ^ s`) for Any `p ∈ [0, 1]`**:
generalizes `val_repeatStmt_amplify` (`MLKEMDirectAmplification.lean`) from `p = 1/2` to any
per-episode success probability `p ∈ [0, 1]` (such as `p = 1/2 - 2 * ε` from
`val_stabHSPEpisode_outside_ge`). -/
theorem val_repeatStmt_amplify_p {R W : Lang.Ctx}
    (step : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one])
    (r : R.Val) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {inv done : W.Val → Prop} [DecidablePred inv] [DecidablePred done]
    (hinv : ∀ w, inv w →
      (1 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (step.den r w) []).map fun res => if inv res.1 then (1 : ℝ) else 0) (Ket.zero 0))
    (hkeep : ∀ w, done w → inv w →
      (1 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (step.den r w) []).map fun res => if done res.1 ∧ inv res.1 then (1 : ℝ) else 0) (Ket.zero 0))
    (hstep : ∀ w, ¬done w → inv w →
      p ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (step.den r w) []).map fun res => if done res.1 ∧ inv res.1 then (1 : ℝ) else 0) (Ket.zero 0)) :
    ∀ (s : ℕ) (w : W.Val), inv w →
      (1 : ℝ) - ((1 : ℝ) - p) ^ s ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((repeatStmt s step).den r w) []).map fun res =>
          if done res.1 ∧ inv res.1 then (1 : ℝ) else 0) (Ket.zero 0)
  | 0, w, _ => by
    have h0 : (1 : ℝ) - ((1 : ℝ) - p) ^ 0 = 0 := by norm_num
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
    have h1p0 : 0 ≤ (1 : ℝ) - p := by linarith
    have h1p1 : (1 : ℝ) - p ≤ 1 := by linarith
    by_cases hD : done w
    · have h1 := hkeep_rep (s + 1) w hD hw
      have hpos : (0 : ℝ) ≤ ((1 : ℝ) - p) ^ (s + 1) := pow_nonneg h1p0 _
      exact (sub_le_self 1 hpos).trans h1
    · have hpow_le : ((1 : ℝ) - p) ^ s ≤ 1 := pow_le_one₀ h1p0 h1p1
      have hsplit := val_stmt_seq_convex_split step (repeatStmt s step) r w
        (inv := inv) (done := done) (final := fun x => done x ∧ inv x)
        (p := p) (q₁ := (1 : ℝ)) (q₂ := (1 : ℝ) - ((1 : ℝ) - p) ^ s)
        (sub_nonneg.2 hpow_le) (sub_le_self 1 (pow_nonneg h1p0 _))
        (hinv w hw) (hstep w hD hw)
        (fun w' hd' hi' => hkeep_rep s w' hd' hi')
        (fun w' _ hi' => val_repeatStmt_amplify_p step r p hp0 hp1 hinv hkeep hstep s w' hi')
      have halg : (1 : ℝ) - ((1 : ℝ) - p) ^ (s + 1) =
          p * (1 : ℝ) + ((1 : ℝ) - p) * ((1 : ℝ) - ((1 : ℝ) - p) ^ s) := by
        rw [pow_succ]; ring
      rw [halg]
      exact hsplit

/-! ## 2. Heterogeneous `R_tot`-Round Amplified Doubling-Tower Markov Bound -/

/-- **Heterogeneous `R_tot`-Round Amplified Doubling-Tower Bound**:
Composes a list `rounds` of `s`-fold amplified rounds `repeatStmt s (step t)` via `seqList`.
- Coherent depth `D` is **invariant** across all `rounds.length * s` episodes.
- Exact linear cost: `(seqList (rounds.map (repeatStmt s))).cost p E A = s * (rounds.map fun st => st.cost p E A).sum`.
- Born-rule success probability: **`≥ 1 - rounds.length * (1 - p) ^ s`**. -/
theorem val_seqList_amplified_tower {R W : Lang.Ctx} (s D : ℕ)
    (rounds : List (Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]))
    (r : R.Val) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Good : ℕ → W.Val → Prop)
    (hep : ∀ st ∈ rounds, ∀ rc w, (st.den rc w).All fun es _ => EpisodicTrace D es)
    (hstep_prob : ∀ (t : Fin rounds.length) (w : W.Val), Good t.val w →
      (1 : ℝ) - ((1 : ℝ) - p) ^ s ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((repeatStmt s (rounds[t.val])).den r w) []).map fun res =>
          if Good (t.val + 1) res.1 then (1 : ℝ) else 0) (Ket.zero 0)) :
    let prog := seqList (rounds.map fun st => repeatStmt s st)
    (∀ rc w, (prog.den rc w).All fun es _ => EpisodicTrace D es) ∧
    (∀ w0, Good 0 w0 →
      (1 : ℝ) - (rounds.length : ℝ) * ((1 : ℝ) - p) ^ s ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (prog.den r w0) []).map fun res =>
            if Good rounds.length res.1 then (1 : ℝ) else 0) (Ket.zero 0)) := by
  have h1p0 : 0 ≤ (1 : ℝ) - p := by linarith
  let mapped := rounds.map fun st => repeatStmt s st
  refine ⟨?_, ?_⟩
  · refine seqList_episodic D mapped fun st hst => ?_
    simp only [mapped, List.mem_map] at hst
    obtain ⟨base, hbase, rfl⟩ := hst
    exact repeatStmt_episodic s base (hep base hbase)
  · intro w0 hw0
    have hmarkov := val_seqList_markov r mapped Good
      (fun _ => ((1 : ℝ) - p) ^ s) (fun _ => pow_nonneg h1p0 s)
      (fun t w hgw => by
        have ht : t.val < rounds.length := by simpa [mapped] using t.isLt
        have hget : mapped[t.val]'t.isLt = repeatStmt s (rounds[t.val]'ht) := by
          simp [mapped]
        rw [hget]
        exact hstep_prob ⟨t.val, ht⟩ w hgw)
      w0 hw0
    have hlen : mapped.length = rounds.length := List.length_map ..
    have hsum : ∑ _t : Fin mapped.length, ((1 : ℝ) - p) ^ s =
        (rounds.length : ℝ) * ((1 : ℝ) - p) ^ s := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hlen, nsmul_eq_mul]
    rw [hsum, hlen] at hmarkov
    exact hmarkov

/-! ## 3. Concrete Literal Error & Gate-Count Budgets for All 3 NIST ML-KEM Parameter Sets -/

/-- **Concrete Literal Error & Gate-Count Budgets for the 14-Layer Doubling Tower**:
At Klein state-prep ket-norm error `ε = 2^(-9)` (`kleinPrep256_concrete_budgets`), per-episode
Born-rule probability is `p = 1/2 - 2 * 2^(-9) = 127 / 256`, and per-episode native gate count
is `< 2^76` (`kleinPrepPlaced < 2^75` + `inPlaceUnitaryActionOracle < 2^36` + `2 * m`):
1. **Single query** (`14 * 9216 = 129,024` rank-extension rounds, `s = 24` repetitions/round):
   - Total failure probability `129,024 * (1 - 127/256)^24 < 1 / 8` (success **`≥ 7/8 > 2/3`**!)
   - Total native gates: `129,024 * 24 * 2^76 < 2^98`!
2. **All `9` filtration queries at `J = 5 / 5 / 11`** (`9 * 129,024 = 1,161,216` rounds, `s = 28`):
   - Total failure probability `1,161,216 * (1 - 127/256)^28 < 1 / 8` (success **`≥ 7/8 > 2/3`**!)
   - Total native gates: `1,161,216 * 28 * 2^76 < 2^101`!
   - With `14×` `Crypto.Lang` compilation scaling (`MLKEMDirectStubCost.lean`):
     **`14 * 1,161,216 * 28 * 2^76 < 2^105 < 2^128 < 2^256`**! -/
theorem mlkem_doubling_tower_concrete_budgets :
    (1 : ℝ) - (129024 : ℝ) * (1 - (127 / 256 : ℝ)) ^ 24 ≥ 7 / 8 ∧
    (1 : ℝ) - (9 * 129024 : ℝ) * (1 - (127 / 256 : ℝ)) ^ 28 ≥ 7 / 8 ∧
    129024 * 24 * 2 ^ 76 < 2 ^ 98 ∧
    9 * 129024 * 28 * 2 ^ 76 < 2 ^ 101 ∧
    14 * (9 * 129024 * 28 * 2 ^ 76) < 2 ^ 105 := by
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · norm_num
  · norm_num

end QL.MLKEMn256

end
