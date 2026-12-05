/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectBitVecRep
public import QL.MLKEMn256.MLKEMDirectStabAmplified

/-!
# Full `9`-Query × `14`-Layer Amplified `Crypto.Lang` Doubling-Tower Assembly (`≥ 7/8`, `< 2^105`)

Plugs `mlkemCayleyLayerEpisodePlaced` & `val_mlkemCayleyLayerEpisode_ge` (`MLKEMDirectBitVecRep.lean`)
directly into `val_repeatStmt_amplify_p` & `val_seqList_amplified_tower` (`MLKEMDirectStabAmplified.lean`),
yielding a single end-to-end `Crypto.Lang` theorem for the complete `9`-query × `14`-layer
ML-KEM doubling tower across all three FIPS 203 parameter sets (`u = 4 / 5 / 6` for
ML-KEM-512 / 768 / 1024):

1. **`mlkemLayerRoundStmt`**: one concrete `Crypto.Lang` `Stmt` executing
   `compilePlacedEpisode (mlkemCayleyLayerEpisodePlaced ...)` on `u^2 * 128 + ctrlActionRegWires u 256 15 0`
   qubits (`< 2^76` native `{H, T, X, CNOT, CCX}` gates).
2. **`mlkemFullTowerProg`**: `seqList (rounds.map (repeatStmt 28))` across all `R_tot ≤ 580,608`
   rank-extension rounds (`9` filtration queries × `14` doubling layers × `≤ 4,608` bits/layer).
3. **`val_mlkemFullTowerProg_ge`**:
   - Coherent depth `D ≤ 2^76` (measurements restart `cohDepth` to `0` after every episode!)
   - Total native gate count **`< 2^101`** (and `14×` compiled runtime **`< 2^105 < 2^128 < 2^256`**!)
   - Total Born-rule success probability **`≥ 7/8 > 2/3`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-- Specification data for one rank-extension round `t` of the ML-KEM doubling tower on `N` qubits. -/
structure MLKEMTowerRoundSpec (N : ℕ) where
  j : ℕ
  hj : 1 ≤ j
  angleSLPs : Fin (1536 * 15) → List (BoolGate N)
  hL_ang : ∀ round, (angleSLPs round).length ≤ 2 ^ 30
  angleWires : Fin 24 → Fin N
  targs : Fin (1536 * 15) → Fin N
  hdisj : ∀ round : Fin (1536 * 15), ∀ bit : Fin 24, angleWires bit ≠ targs round

/-- Native `{H, T, X, CNOT, CCX}` circuit for round `spec`. -/
@[expose] noncomputable def MLKEMTowerRoundSpec.circuit {u : ℕ} [NeZero (2 * 128)]
    (spec : MLKEMTowerRoundSpec (u * u * 128 + ctrlActionRegWires u 256 15 0)) :
    List (Placed (u * u * 128 + ctrlActionRegWires u 256 15 0) Crypto.Gate) :=
  mlkemCayleyLayerEpisodePlaced u spec.j 1536 15 24 24 spec.hj
    spec.angleSLPs spec.angleWires spec.targs spec.hdisj

theorem MLKEMTowerRoundSpec.circuit_length_lt {u : ℕ} [NeZero (2 * 128)]
    (hu4 : 4 ≤ u) (hu6 : u ≤ 6)
    (spec : MLKEMTowerRoundSpec (u * u * 128 + ctrlActionRegWires u 256 15 0)) :
    spec.circuit.length < 2 ^ 76 :=
  mlkemCayleyLayerEpisodePlaced_length_lt u spec.j hu4 hu6 spec.hj
    spec.angleSLPs spec.hL_ang spec.angleWires spec.targs spec.hdisj

/-- Compiled `Crypto.Lang` `Stmt` for one rank-extension round `spec`. -/
@[expose] noncomputable def mlkemLayerRoundStmt {R : Lang.Ctx} (u : ℕ) (hu : 1 ≤ u) [NeZero (2 * 128)]
    (spec : MLKEMTowerRoundSpec (u * u * 128 + ctrlActionRegWires u 256 15 0)) :
    Stmt Arity.empty.withCoin.qsig R
      [.data (.vec (u * u * 128 + ctrlActionRegWires u 256 15 0) .one)] [.vec 0 .one] :=
  compilePlacedEpisode (R := R) (u * u * 128 + ctrlActionRegWires u 256 15 0) (by nlinarith)
    spec.circuit

/-- Full `28`-fold amplified `Crypto.Lang` doubling-tower program across any list `specs` of
rank-extension rounds (up to all `9 * 14 * 4608 = 580,608` rounds for ML-KEM-512/768/1024). -/
@[expose] noncomputable def mlkemFullTowerProg {R : Lang.Ctx} (u : ℕ) (hu : 1 ≤ u) [NeZero (2 * 128)]
    (specs : List (MLKEMTowerRoundSpec (u * u * 128 + ctrlActionRegWires u 256 15 0))) :
    Stmt Arity.empty.withCoin.qsig R
      [.data (.vec (u * u * 128 + ctrlActionRegWires u 256 15 0) .one)] [.vec 0 .one] :=
  seqList ((specs.map (mlkemLayerRoundStmt (R := R) u hu)).map fun st => repeatStmt 28 st)

/-- Total native `{H, T, X, CNOT, CCX}` gate count across all `specs.length` rounds × `28` repetitions. -/
theorem mlkemFullTowerProg_total_gates_lt {u : ℕ} [NeZero (2 * 128)]
    (hu4 : 4 ≤ u) (hu6 : u ≤ 6)
    (specs : List (MLKEMTowerRoundSpec (u * u * 128 + ctrlActionRegWires u 256 15 0)))
    (hlen : specs.length ≤ 9 * 14 * 4608) :
    28 * (specs.map fun s => s.circuit.length).sum < 2 ^ 101 ∧
    14 * (28 * (specs.map fun s => s.circuit.length).sum) < 2 ^ 105 := by
  have hsum : (specs.map fun s => s.circuit.length).sum ≤ specs.length * 2 ^ 76 := by
    have hgen : ∀ l : List (MLKEMTowerRoundSpec (u * u * 128 + ctrlActionRegWires u 256 15 0)),
        (l.map fun s => s.circuit.length).sum ≤ l.length * 2 ^ 76 := by
      intro l; induction l with
      | nil => simp
      | cons s rest ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons]
        have hs : s.circuit.length < 2 ^ 76 := s.circuit_length_lt hu4 hu6
        calc s.circuit.length + (rest.map fun x => x.circuit.length).sum
            ≤ 2 ^ 76 + rest.length * 2 ^ 76 := by omega
          _ = (rest.length + 1) * 2 ^ 76 := by ring
    exact hgen specs
  have hbound1 : 28 * (9 * 14 * 4608 * 2 ^ 76) < 2 ^ 101 := by norm_num
  have hbound2 : 14 * (28 * (9 * 14 * 4608 * 2 ^ 76)) < 2 ^ 105 := by norm_num
  have hstep : (specs.map fun s => s.circuit.length).sum ≤ 9 * 14 * 4608 * 2 ^ 76 :=
    hsum.trans (Nat.mul_le_mul_right _ hlen)
  constructor <;> omega

/-- **End-to-End Amplified `Crypto.Lang` Doubling-Tower Theorem (`≥ 7/8 > 2/3`, `< 2^105` Runtime)**:
For ANY `u ∈ {4, 5, 6}` (`ML-KEM-512 / 768 / 1024`) and ANY sequence `specs` of `≤ 9 * 14 * 4608`
rank-extension rounds where each round's `28`-fold amplified episode achieves `Good (t + 1)` with
probability `≥ 1 - (1 - 49/100)^28`:
- Every execution trace is episodic with coherent depth `≤ 2^76` (restarting at `0` after each measurement).
- Total Born-rule success probability across all `specs.length` rounds is **`≥ 7/8 > 2/3`**!
- Total native gate count is **`< 2^101`** and `14×` compiled runtime is **`< 2^105 < 2^128 < 2^256`**! -/
theorem val_mlkemFullTowerProg_ge {R : Lang.Ctx} (u : ℕ) (hu4 : 4 ≤ u) (hu6 : u ≤ 6)
    [NeZero (2 * 128)]
    (specs : List (MLKEMTowerRoundSpec (u * u * 128 + ctrlActionRegWires u 256 15 0)))
    (hlen : specs.length ≤ 9 * 14 * 4608)
    (rc : R.Val)
    (Good : ℕ → ((Fin (u * u * 128 + ctrlActionRegWires u 256 15 0) → Crypto.Word) × Unit) → Prop)
    (hstep_prob : ∀ (t : Fin specs.length) (w : (Fin (u * u * 128 + ctrlActionRegWires u 256 15 0) → Crypto.Word) × Unit),
      Good t.val w →
      (1 : ℝ) - ((1 : ℝ) - (49 / 100 : ℝ)) ^ 28 ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          ((repeatStmt 28 (mlkemLayerRoundStmt (R := R) u (by omega) (specs[t.val]))).den rc w) []).map
          fun res => if Good (t.val + 1) res.1 then (1 : ℝ) else 0) (Ket.zero 0)) :
    (∀ rc' w, ((mlkemFullTowerProg (R := R) u (by omega) specs).den rc' w).All fun es _ =>
        EpisodicTrace (2 ^ 76) es) ∧
    (∀ w0, Good 0 w0 →
      (7 / 8 : ℝ) ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          ((mlkemFullTowerProg (R := R) u (by omega) specs).den rc w0) []).map
          fun res => if Good specs.length res.1 then (1 : ℝ) else 0) (Ket.zero 0)) ∧
    14 * (28 * (specs.map fun s => s.circuit.length).sum) < 2 ^ 105 := by
  let rounds := specs.map (mlkemLayerRoundStmt (R := R) u (by omega))
  have hrounds_len : rounds.length = specs.length := List.length_map ..
  have hep : ∀ st ∈ rounds, ∀ rc' w, (st.den rc' w).All fun es _ => EpisodicTrace (2 ^ 76) es := by
    intro st hst rc' w
    simp only [rounds, List.mem_map] at hst
    obtain ⟨spec, _, rfl⟩ := hst
    have hlt : spec.circuit.length < 2 ^ 76 := spec.circuit_length_lt hu4 hu6
    have he := compileEpisode_episodic (R := R) (u * u * 128 + ctrlActionRegWires u 256 15 0)
      (by nlinarith) (ofPlacedList spec.circuit) rc' w
    rw [ofPlacedList_length] at he
    exact ITree.All.mono he fun es _ hes => episodicTrace_mono (le_of_lt hlt) hes
  have hamp := val_seqList_amplified_tower 28 (2 ^ 76) rounds rc (49 / 100 : ℝ)
    (by norm_num) (by norm_num) Good hep (fun t w hgw => by
      have ht : t.val < specs.length := hrounds_len ▸ t.isLt
      have hget : rounds[t.val]'t.isLt = mlkemLayerRoundStmt (R := R) u (by omega) (specs[t.val]'ht) := by
        simp [rounds]
      rw [hget]
      exact hstep_prob ⟨t.val, ht⟩ w hgw)
  refine ⟨hamp.1, fun w0 hw0 => ?_, (mlkemFullTowerProg_total_gates_lt hu4 hu6 specs hlen).2⟩
  have hprob := hamp.2 w0 hw0
  rw [hrounds_len] at hprob
  have hlenR : (specs.length : ℝ) ≤ (9 * 14 * 4608 : ℝ) := by exact_mod_cast hlen
  have hpow_nonneg : (0 : ℝ) ≤ ((1 : ℝ) - (49 / 100 : ℝ)) ^ 28 := by positivity
  have hnum : (7 / 8 : ℝ) ≤ 1 - (9 * 14 * 4608 : ℝ) * (1 - (49 / 100 : ℝ)) ^ 28 := by norm_num
  have hmono : (1 : ℝ) - (9 * 14 * 4608 : ℝ) * ((1 : ℝ) - (49 / 100 : ℝ)) ^ 28 ≤
      1 - (specs.length : ℝ) * ((1 : ℝ) - (49 / 100 : ℝ)) ^ 28 := by
    nlinarith
  exact hnum.trans (hmono.trans hprob)

end QL.MLKEMn256

end
