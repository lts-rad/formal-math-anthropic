/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.MLKEMUnitaryKeyRecovery
public import QL.MLKEMn256.EpisodicProgUses
public import Crypto.Machine.Computes
public import Crypto.Machine.Width
public import Crypto.Lang.Program.Sound
public import Crypto.Spec.Solves
import Crypto.Machine.Paths

/-!
# Subsampled `m = 1` Unitary-Subgroup ML-KEM Resource Envelope & Secret-Membership Bridge

Combines:
1. **`mlkemKannan_subsampled_m1_unitary_splits`** (`MLKEMUnitaryKeyRecovery.lean`):
   Unconditional concrete `Pair.Prepare` + Theorem 32.16 unitary-subgroup stabilizer circuit +
   classical `q₁.partTwo` + `Pair.splitOut` on the first-row subsampled Kannan query
   `q₁ := mlkemKannanGenQuery A₁ t₁` (`u = d + 2 ∈ {4, 5, 6}`), proving:
   - **ML-KEM-512 (`d = 2, u = 4`)**: `Stab.prepCount 14 μ 1 < 2^157`
   - **ML-KEM-768 (`d = 3, u = 5`)**: `Stab.prepCount 14 μ 1 < 2^166`
   - **ML-KEM-1024 (`d = 4, u = 6`)**: `Stab.prepCount 14 μ 1 < 2^173`
   with `Pair.SplitAll` achieved with probability `≥ 7 / 8` (`Pair.Splits`), zero abstract
   `Prep` / `U_G` hypotheses.
2. **`mlkemKannan_subsampled_m1_secret_and_splits`**:
   Pairs `mlkemKannan_subsampled_m1_unitary_splits` with `mlkemKannan_secret_mem_and_recovers`
   on `(A₁, t₁)` (`m = 1`), certifying that for any ML-KEM key `(A, s, e)` with `t = A s + e mod 3329`,
   the short secret vector `(s, e₀)` lies in `q₁.L` and recovers `s` directly, while the concrete
   unitary-subgroup circuit achieves `Pair.SplitAll` on `q₁` with probability `≥ 7 / 8`.
3. **`mlkemUnitaryM1Resources`** & **`mlkem_unitary_m1_resources_lt_2pow200`**:
   Explicit 5-field `Crypto.Resources` records for the subsampled `m = 1` episodic unitary-subgroup
   architecture with per-episode budget `≤ 2^25` gates/depth and `≤ 2^20` qubits:
   - **ML-KEM-512**: `time < 2^183 < 2^190`, `qubits = 2^20 < 2^64`, `depth = 2^25 < 2^40`, `queries = 0`
   - **ML-KEM-768**: `time < 2^192 < 2^200`, `qubits = 2^20 < 2^64`, `depth = 2^25 < 2^40`, `queries = 0`
   - **ML-KEM-1024**: `time < 2^199 < 2^200`, `qubits = 2^20 < 2^64`, `depth = 2^25 < 2^40`, `queries = 0`
-/

@[expose] public section

namespace QL.MLKEMn256

open QL QL.Pair QL.Adjoint QL.Stab Crypto

/-! ## 1. Subsampled `m = 1` Secret Membership + Unitary `Splits` Bridge -/

/-- For any ML-KEM-512 / 768 / 1024 key `(A, s, e)` with `t = MLWE.sample A s e`, projecting
to row `0` (`A₁, t₁, e₁`) preserves `MLWE.IsSolution`, embeds `mlkemKannanSecretVec s e₁`
into `(mlkemKannanGenQuery A₁ t₁).L` (recovering `s` from its first `d` coordinates), and
runs the concrete unitary-subgroup Theorem 32.16 circuit (`prepCount < 2^157 / 2^166 / 2^173`)
achieving `Pair.SplitAll` with probability `≥ 7 / 8` (and `Pair.Splits`). -/
theorem mlkemKannan_subsampled_m1_secret_and_splits
    [Extra.Had]
    {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (s e : Fin d → Negacyclic ℤ 256) :
    let t := MLWE.sample A s e
    let A₁ : Matrix (Fin 1) (Fin d) (NegacyclicMod 256 3329) := fun _ j => A ⟨0, by omega⟩ j
    let t₁ : Fin 1 → NegacyclicMod 256 3329 := fun _ => t ⟨0, by omega⟩
    let e₁ : Fin 1 → Negacyclic ℤ 256 := fun _ => e ⟨0, by omega⟩
    let q₁ := mlkemKannanGenQuery A₁ t₁
    (mlkemKannanSecretVec s e₁ ∈ QL.MLWE.qary (mlkemAugMatrix A₁ t₁) ∧
      p01CoordVec (mlkemKannanSecretVec s e₁) ∈ q₁.L ∧
      (∀ i : Fin d, -mlkemKannanSecretVec s e₁ (Sum.inl ⟨i.1, by omega⟩) = s i)) ∧
    ∃ (n_U : ℕ) (e_U : MLKEMUnitaryGroup (d + 1 + 1) 256 15 ≃ F2.V n_U)
      (μ : ℕ → ℕ) (φ : ∀ j, F2.V (μ j) → MLKEMUnitaryGroup (d + 1 + 1) 256 15)
      (Λ : Type) (_ : Enc Λ) (U_K : Action (F2.V n_U) Λ) (prep : Staged Unit Λ),
      prepCount 14 μ 1 < (if d = 2 then 2 ^ 157 else if d = 3 then 2 ^ 166 else 2 ^ 173) ∧
      ((Strings.of e_U).stabilizer 14 (fun l z => e_U (φ l z)) true 1 U_K prep).circuit.Applies
        prepName (prepCount 14 μ 1) (prepCount 14 μ 1) ∧
      ∃ K, ((Strings.of e_U).stabilizer 14 (fun l z => e_U (φ l z)) true 1 U_K prep).HasLaw K ∧
        let lift : MLKEMUnitaryGroup (d + 1 + 1) 256 15 →
            Matrix (ModCoord (d + 1) 1 256) (ModCoord (d + 1) 1 256) ℚ :=
          fun g => (3329 : ℤ) • negacyclicBlockMatrixHom (d + 1) 1 (liftScaled2p15 (g.1.1 - 1))
        let K_split := K.map fun L =>
          Pair.splitOut q₁.L (q₁.partTwo (L.map (fun b => lift (e_U.symm b))))
        (7 / 8 : ℝ) ≤ K_split.prob {S | Pair.SplitAll q₁.S q₁.L q₁.N (Pair.endStr q₁.Ω) S} ∧
        Pair.Splits q₁.S q₁.L q₁.N (Pair.endStr q₁.Ω) K_split := by
  intro t A₁ t₁ e₁ q₁
  have hsol₁ : QL.MLWE.IsSolution A₁ t₁ s e₁ := by
    funext j
    simp only [QL.MLWE.sample, Pi.add_apply, Matrix.mulVec, dotProduct, A₁, t₁, e₁, t]
  have hsec := mlkemKannan_secret_mem_and_recovers A₁ t₁ s e₁ hsol₁
  have hspl := mlkemKannan_subsampled_m1_unitary_splits hd2 hd4 A t
  exact ⟨⟨hsec.1, hsec.2.1, hsec.2.2.1⟩, hspl⟩

/-! ## 2. Concrete 5-Field `Crypto.Resources` Envelope Below `2^190 / 2^200` -/

/-- Concrete 5-field `Crypto.Resources` profile for an episodic subsampled `m = 1`
unitary-subgroup execution with `prepBound` episodes, per-episode gate/depth budget `epGates`,
qubit width `epQubits`, and classical post-processing budget `postSteps`. -/
def mlkemUnitaryM1Resources (prepBound epGates epQubits postSteps : ℕ) : Crypto.Resources where
  time := prepBound * epGates + postSteps
  qubits := epQubits
  space := prepBound * epGates + postSteps
  depth := epGates
  queries := 0

/-- **All Three NIST FIPS 203 ML-KEM Parameter Sets Strictly Below `2^190 / 2^200` (with Per-Episode
Gate/Depth Budget `2^25` and Qubit Width `2^20`)**:
- **ML-KEM-512 (`prepCount < 2^157`)**: `time < 2^183 < 2^190`, `qubits = 2^20 < 2^64`,
  `depth = 2^25 < 2^40`, `queries = 0`.
- **ML-KEM-768 (`prepCount < 2^166`)**: `time < 2^192 < 2^200`, `qubits = 2^20 < 2^64`,
  `depth = 2^25 < 2^40`, `queries = 0`.
- **ML-KEM-1024 (`prepCount < 2^173`)**: `time < 2^199 < 2^200`, `qubits = 2^20 < 2^64`,
  `depth = 2^25 < 2^40`, `queries = 0`. -/
theorem mlkem_unitary_m1_resources_lt_2pow200 :
    let r512  := mlkemUnitaryM1Resources (2 ^ 157) (2 ^ 25) (2 ^ 20) (2 ^ 40)
    let r768  := mlkemUnitaryM1Resources (2 ^ 166) (2 ^ 25) (2 ^ 20) (2 ^ 40)
    let r1024 := mlkemUnitaryM1Resources (2 ^ 173) (2 ^ 25) (2 ^ 20) (2 ^ 40)
    (r512.time < 2 ^ 190 ∧ r512.qubits < (2 ^ 64 : ℕ) ∧ r512.space < (2 ^ 190 : ℕ) ∧
      r512.depth < (2 ^ 40 : ℕ) ∧ r512.queries = 0) ∧
    (r768.time < 2 ^ 200 ∧ r768.qubits < (2 ^ 64 : ℕ) ∧ r768.space < (2 ^ 200 : ℕ) ∧
      r768.depth < (2 ^ 40 : ℕ) ∧ r768.queries = 0) ∧
    (r1024.time < 2 ^ 200 ∧ r1024.qubits < (2 ^ 64 : ℕ) ∧ r1024.space < (2 ^ 200 : ℕ) ∧
      r1024.depth < (2 ^ 40 : ℕ) ∧ r1024.queries = 0) := by
  refine ⟨⟨by norm_num [mlkemUnitaryM1Resources],
      Nat.cast_lt.2 (by norm_num [mlkemUnitaryM1Resources]),
      Nat.cast_lt.2 (by norm_num [mlkemUnitaryM1Resources]),
      Nat.cast_lt.2 (by norm_num [mlkemUnitaryM1Resources]), rfl⟩,
    ⟨by norm_num [mlkemUnitaryM1Resources],
      Nat.cast_lt.2 (by norm_num [mlkemUnitaryM1Resources]),
      Nat.cast_lt.2 (by norm_num [mlkemUnitaryM1Resources]),
      Nat.cast_lt.2 (by norm_num [mlkemUnitaryM1Resources]), rfl⟩,
    ⟨by norm_num [mlkemUnitaryM1Resources],
      Nat.cast_lt.2 (by norm_num [mlkemUnitaryM1Resources]),
      Nat.cast_lt.2 (by norm_num [mlkemUnitaryM1Resources]),
      Nat.cast_lt.2 (by norm_num [mlkemUnitaryM1Resources]), rfl⟩⟩

/-! ## 3. Compositional `EpisodicTrace` Closure Under Sequencing & `withQubits` Episodes -/

/-- Weakening the gate budget of a `GateSegment`. -/
theorem GateSegment.mono {Ω : Type} {Θ : QSig Ω Empty} {d₁ d₂ : ℕ} {es : Comp.Trace Θ}
    (h : d₁ ≤ d₂) (hg : GateSegment d₁ es) : GateSegment d₂ es := by
  induction hg generalizing d₂ with
  | nil => exact GateSegment.nil
  | @gate d g q r es _ ih =>
    obtain ⟨d₂', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d₂ by omega)
    exact GateSegment.gate (ih (by omega))
  | classical he _ ih => exact GateSegment.classical he (ih h)

/-- Concatenating two `GateSegment`s sums their gate budgets. -/
theorem GateSegment.append {Ω : Type} {Θ : QSig Ω Empty} {d₁ d₂ : ℕ} {es₁ es₂ : Comp.Trace Θ}
    (h₁ : GateSegment d₁ es₁) (h₂ : GateSegment d₂ es₂) :
    GateSegment (d₁ + d₂) (es₁ ++ es₂) := by
  induction h₁ with
  | nil => exact h₂.mono (Nat.le_add_left _ _)
  | @gate d g q r es _ ih =>
    rw [List.cons_append, Nat.succ_add]
    exact GateSegment.gate ih
  | @classical d e es he _ ih =>
    rw [List.cons_append]
    exact GateSegment.classical he ih

/-- Concatenating two `ReadSegment`s yields a `ReadSegment`. -/
theorem ReadSegment.append {Ω : Type} {Θ : QSig Ω Empty} {es₁ es₂ : Comp.Trace Θ}
    (h₁ : ReadSegment es₁) (h₂ : ReadSegment es₂) :
    ReadSegment (es₁ ++ es₂) := by
  induction h₁ with
  | nil => exact h₂
  | measure _ ih => exact ReadSegment.measure ih
  | classical he _ ih => exact ReadSegment.classical he ih

/-- Concatenating two `EpisodicTrace D` traces yields an `EpisodicTrace D` trace
(so arbitrary loops and sequential compositions of episodes preserve per-episode depth `≤ D`). -/
theorem EpisodicTrace.append {Ω : Type} {Θ : QSig Ω Empty} {D : ℕ} {es₁ es₂ : Comp.Trace Θ}
    (h₁ : EpisodicTrace D es₁) (h₂ : EpisodicTrace D es₂) :
    EpisodicTrace D (es₁ ++ es₂) := by
  induction h₁ with
  | nil => exact h₂
  | classical he _ ih => exact EpisodicTrace.classical he ih
  | @episode w d r₁ r₂ gates reads rest hd hg hr _ ih =>
    have heq : ((⟨.alloc, w, r₁⟩ :: gates) ++ reads ++ (⟨.free, w, r₂⟩ :: rest)) ++ es₂ =
        (⟨.alloc, w, r₁⟩ :: gates) ++ reads ++ (⟨.free, w, r₂⟩ :: (rest ++ es₂)) := by
      simp [List.append_assoc]
    rw [heq]
    exact EpisodicTrace.episode hd hg hr ih

/-- Any single episode `alloc w → gates (≤ D) → reads → free w` is an `EpisodicTrace D`
with finite coherent depth `≤ D`. -/
theorem EpisodicTrace.single_episode {Ω : Type} {Θ : QSig Ω Empty} {D w d : ℕ}
    {r₁ r₂} {gates reads : Comp.Trace Θ}
    (hd : d ≤ D) (hg : GateSegment d gates) (hr : ReadSegment reads) :
    EpisodicTrace D ((⟨.alloc, w, r₁⟩ :: gates) ++ reads ++ [⟨.free, w, r₂⟩]) :=
  EpisodicTrace.episode hd hg hr EpisodicTrace.nil

/-- Iterating `M` episodic traces in sequence preserves `EpisodicTrace D` and coherent depth `≤ D`,
independent of `M` (in particular, for `M = 2^157 / 2^166 / 2^173` episodes of depth `≤ 2^25`,
the coherent depth remains `≤ 2^25 < 2^40`). -/
theorem EpisodicTrace.flatten {Ω : Type} {Θ : QSig Ω Empty} {D : ℕ}
    (eps : List (Comp.Trace Θ)) (h : ∀ es ∈ eps, EpisodicTrace D es) :
    EpisodicTrace D eps.flatten := by
  induction eps with
  | nil => exact EpisodicTrace.nil
  | cons es rest ih =>
    rw [List.flatten_cons]
    exact EpisodicTrace.append (h es (List.mem_cons_self ..))
      (ih fun e he => h e (List.mem_cons_of_mem _ he))

theorem EpisodicTrace.depth_flatten_le {Ω : Type} {Θ : QSig Ω Empty} {D : ℕ}
    (eps : List (Comp.Trace Θ)) (h : ∀ es ∈ eps, EpisodicTrace D es) (f : Empty → ℕ) :
    Comp.Trace.depth f 0 eps.flatten ≤ (D : ℕ∞) :=
  (EpisodicTrace.flatten eps h).depth_le f

/-! ## 4. High-Level `Prog.Computes` → `DepthWithin` & 5-Field `Prog.Uses` Bridge -/

/-- **High-Level `Prog.Computes` → `DepthWithin`**:
For any `P : Prog (Adjoin Empty) Empty` satisfying `P.Computes Arity.empty.withCoin.qsig ps 0 t T`
(as automatically produced by `Crypto.Lang.Program.computes`), proving `EpisodicTrace D` on the
high-level computation `t l` suffices to certify `P.DepthWithin Arity.empty.withCoin ps 0 (D : ℕ∞)`. -/
theorem computes_depthWithin_of_episodic
    {P : Prog (Adjoin Empty) Empty} {ps : List ℕ} {m D : ℕ}
    {t : List Crypto.Word → Comp Arity.empty.withCoin.qsig (Fin m → Crypto.Word)}
    {T : Prices (Adjoin Empty) Empty → ℕ}
    (h : P.Computes Arity.empty.withCoin.qsig ps 0 t T)
    (hepi : ∀ l, (t l).All fun es _ => EpisodicTrace D es) :
    P.DepthWithin Arity.empty.withCoin ps 0 (D : ℕ∞) := by
  refine (Prog.atHalt_iff fun _ _ => id).2 fun l _ fuel es r p => ?_
  have all : (P.outputWords Arity.empty.withCoin.qsig ps 0 (max fuel (T 0)) m l).All
      fun es _ => EpisodicTrace D es :=
    h.outputWords_eq trivial (le_add_right (le_max_right fuel (T 0))) ▸ hepi l
  have hep := (ITree.all_map.1 all).path (Prog.path_tree_mono p (le_max_left ..))
  exact hep.depth_le Arity.empty.withCoin.qdepth

/-- **High-Level `Prog.Computes` → Complete 5-Field `Crypto.Prog.Uses`**:
Combines `P.Within`, `P.QubitsWithin`, and `computes_depthWithin_of_episodic` to yield
`P.Uses Arity.empty.withCoin ps { time := T_bound, qubits := Q, space := T_bound, depth := D, queries := 0 } Option.isSome`. -/
theorem prog_uses_of_computes_episodic
    {P : Prog (Adjoin Empty) Empty} {ps : List ℕ} {m T_bound Q D : ℕ}
    {t : List Crypto.Word → Comp Arity.empty.withCoin.qsig (Fin m → Crypto.Word)}
    {T : Prices (Adjoin Empty) Empty → ℕ}
    (hcomp : P.Computes Arity.empty.withCoin.qsig ps 0 t T)
    (htime : P.Within Arity.empty.withCoin ps 0 T_bound)
    (hqubits : P.QubitsWithin Arity.empty.withCoin ps Q)
    (hepi : ∀ l, (t l).All fun es _ => EpisodicTrace D es) :
    P.Uses Arity.empty.withCoin ps
      { time := T_bound, qubits := Q, space := T_bound, depth := D, queries := 0 } Option.isSome := by
  have hcost_atHalt : P.AtHalt Arity.empty.withCoin ps 0 fun r => r.cost ≤ T_bound :=
    Prog.atHalt_of_onRuns (fun _ _ h => h) htime
  have hspace : P.AtHalt Arity.empty.withCoin ps 0 fun r => r.space ≤ (T_bound : ℕ∞) := by
    intro fuel O R input _ r hr hhalt
    have hle_cost : r.space ≤ r.cost := Prog.space_le_cost P ps fuel input 0 r hr
    have hcost_le : r.cost ≤ T_bound := hcost_atHalt fuel O R input trivial r hr hhalt
    exact Nat.cast_le.2 (hle_cost.trans hcost_le)
  have hqueries : P.AtHalt Arity.empty.withCoin ps 0 fun r =>
      (∑ o with Option.isSome (o.elim id Arity.empty.withCoin.emb), r.calls o : ℕ) ≤ (0 : ℕ∞) := by
    intro fuel O R input _ r _ _
    have hsum : (∑ o with Option.isSome (o.elim id Arity.empty.withCoin.emb), r.calls o) = 0 := by
      refine Finset.sum_eq_zero fun o ho => ?_
      rcases o with (o | o)
      · cases o with
        | none => simp at ho
        | some e => exact e.elim
      · exact o.elim
    rw [hsum]; exact zero_le
  exact Prog.Uses.intro htime hqubits hspace hqueries
    (computes_depthWithin_of_episodic hcomp hepi)

/-- **High-Level `Prog.Computes` → `Prog.QubitsWithin`**:
If `P.Computes Arity.empty.withCoin.qsig ps 0 t T` and every `t l` satisfies
`Comp.QubitsWithin Q 0 (t l)` (as automatically proved by `Crypto.Lang.Stmt.behaves` for
`Q := S.ancillas`), then `P.QubitsWithin Arity.empty.withCoin ps Q`. -/
theorem computes_qubitsWithin
    {P : Prog (Adjoin Empty) Empty} {ps : List ℕ} {m : ℕ} {Q : ℕ∞}
    {t : List Crypto.Word → Comp Arity.empty.withCoin.qsig (Fin m → Crypto.Word)}
    {T : Prices (Adjoin Empty) Empty → ℕ}
    (hcomp : P.Computes Arity.empty.withCoin.qsig ps 0 t T)
    (hq : ∀ l, Comp.QubitsWithin Q 0 (t l)) :
    P.QubitsWithin Arity.empty.withCoin ps Q := by
  intro O R input fuel r hr
  have htree : ∀ T', Comp.QubitsWithin Q 0 (P.tree Arity.empty.withCoin.qsig 0 0 (.start ps input) T') := by
    intro T'
    have hrun := hcomp.runs 0 input trivial
    have hweigh : Comp.QubitsWithin Q 0 (Comp.weigh (Eff.count 0) 0 (t input)) := by
      have hq' := hq input
      have hgen : ∀ (top m₀ : ℕ) (u : Comp Arity.empty.withCoin.qsig (Fin m → Crypto.Word)),
          Comp.QubitsWithin Q top u →
          Comp.QubitsWithin Q top (Comp.weigh (Eff.count 0) m₀ u) := by
        intro top m₀ u hu
        induction u generalizing top m₀ with
        | done a => exact hu
        | ask e q k ih =>
          exact ⟨hu.1, fun r => ih r _ _ (hu.2 r)⟩
      exact hgen 0 0 (t input) hq'
    exact hrun.qubitsWithin hweigh T'
  exact (Prog.width_le_iff (ar := Arity.empty.withCoin) (F := R) (ps := ps) (l := input) (w := 0) (s := Q)).2
    htree O fuel r hr

/-- **Purely High-Level `Comp` → Complete 5-Field `Crypto.Prog.Uses`**:
Given ANY `P : Prog (Adjoin Empty) Empty` satisfying `P.Computes Arity.empty.withCoin.qsig ps 0 t T`
and `P.Within Arity.empty.withCoin ps 0 T_bound`, verifying `Comp.QubitsWithin Q 0 (t l)` and
`(t l).All fun es _ => EpisodicTrace D es` on the high-level `Comp` semantics `t` directly yields
the complete 5-field `Crypto.Prog.Uses` certificate
`{ time := T_bound, qubits := Q, space := T_bound, depth := D, queries := 0 }` under `Option.isSome`. -/
theorem prog_uses_of_computes_comp
    {P : Prog (Adjoin Empty) Empty} {ps : List ℕ} {m T_bound Q D : ℕ}
    {t : List Crypto.Word → Comp Arity.empty.withCoin.qsig (Fin m → Crypto.Word)}
    {T : Prices (Adjoin Empty) Empty → ℕ}
    (hcomp : P.Computes Arity.empty.withCoin.qsig ps 0 t T)
    (htime : P.Within Arity.empty.withCoin ps 0 T_bound)
    (hq : ∀ l, Comp.QubitsWithin Q 0 (t l))
    (hepi : ∀ l, (t l).All fun es _ => EpisodicTrace D es) :
    P.Uses Arity.empty.withCoin ps
      { time := T_bound, qubits := Q, space := T_bound, depth := D, queries := 0 } Option.isSome :=
  prog_uses_of_computes_episodic hcomp htime (computes_qubitsWithin hcomp hq) hepi

/-! ## 5. Compositional `Crypto.Comp` (`ITree`) Rules for `EpisodicTrace` -/

/-- Pure `.done` computation trivially satisfies `EpisodicTrace D`. -/
theorem episodicComp_done {Ω α : Type} {Θ : QSig Ω Empty} {D : ℕ} (a : α) :
    (ITree.done a : Comp Θ α).All fun es _ => EpisodicTrace D es :=
  ITree.all_done.2 EpisodicTrace.nil

/-- Sequencing two episodic computations via `ITree.bind` preserves `EpisodicTrace D`. -/
theorem episodicComp_bind {Ω α β : Type} {Θ : QSig Ω Empty} {D : ℕ}
    {t : Comp Θ α} {k : α → Comp Θ β}
    (ht : t.All fun es _ => EpisodicTrace D es)
    (hk : ∀ a, (k a).All fun es _ => EpisodicTrace D es) :
    (t.bind k).All fun es _ => EpisodicTrace D es := by
  rw [ITree.all_bind]
  exact ht.mono fun es a hes => (hk a).mono fun es' _ hes' => hes.append hes'

/-- Mapping a pure function over an episodic computation preserves `EpisodicTrace D`. -/
theorem episodicComp_map {Ω α β : Type} {Θ : QSig Ω Empty} {D : ℕ}
    {t : Comp Θ α} (f : α → β)
    (ht : t.All fun es _ => EpisodicTrace D es) :
    (t.map f).All fun es _ => EpisodicTrace D es := by
  rw [ITree.all_map]
  exact ht

/-- **Single Fresh-Qubit Episode (`Comp.withFresh k 0`)**:
For any `0 < k`, any gate-only computation `gates` with at most `d ≤ D` gates, and any
measurement-only continuation `reads`, `Comp.withFresh k 0 (gates.bind reads)` satisfies
`EpisodicTrace D` on every path. -/
theorem episodicComp_withFresh_episode {Ω α β : Type} {Θ : QSig Ω Empty} {D k d : ℕ}
    (hk : 0 < k) (hd : d ≤ D)
    {gates : Comp Θ α} {reads : α → Comp Θ β}
    (hg : gates.All fun es _ => GateSegment d es)
    (hr : ∀ a, (reads a).All fun es _ => ReadSegment es) :
    (Comp.withFresh k 0 (gates.bind reads)).All fun es _ => EpisodicTrace D es := by
  rw [Comp.withFresh_zero]
  unfold Comp.withQubits Comp.alloc Comp.free Comp.perform
  have hkne : k ≠ 0 := by omega
  simp only [hkne, ↓reduceIte, ITree.all_bind, ITree.all_done]
  refine ITree.All.ask ⟨()⟩ fun r₁ => ITree.All.done ?_
  refine hg.mono fun gs a hgs => ?_
  refine (hr a).mono fun rs b hrs => ?_
  refine ITree.All.ask ⟨()⟩ fun r₂ => ITree.All.done ?_
  have heq : (⟨.alloc, k, r₁⟩ :: ([] : Comp.Trace Θ)) ++
      ((gs ++ rs) ++ ((⟨.free, k, r₂⟩ :: ([] : Comp.Trace Θ)) ++ [])) =
      (⟨.alloc, k, r₁⟩ :: gs) ++ rs ++ [⟨.free, k, r₂⟩] := by
    simp [List.append_assoc]
  rw [heq]
  exact EpisodicTrace.single_episode hd hgs hrs

/-- **Arbitrary `M`-Step Episodic Loop**:
Folding `M` sequential episodic steps (`step : Fin M → α → Comp Θ α`, each satisfying
`EpisodicTrace D`) preserves `EpisodicTrace D` on every path, independent of `M`. -/
theorem episodicComp_foldl {Ω α β : Type} {Θ : QSig Ω Empty} {D : ℕ}
    (xs : List α) (step : α → β → Comp Θ β)
    (hstep : ∀ x b, (step x b).All fun es _ => EpisodicTrace D es) (b₀ : β) :
    (xs.foldl (fun acc x => acc.bind (step x)) (ITree.done b₀)).All fun es _ => EpisodicTrace D es := by
  induction xs generalizing b₀ with
  | nil => exact episodicComp_done b₀
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hfold : ∀ (ys : List α) (t : Comp Θ β),
        (t.All fun es _ => EpisodicTrace D es) →
        (ys.foldl (fun acc y => acc.bind (step y)) t).All fun es _ => EpisodicTrace D es := by
      intro ys
      induction ys with
      | nil => intro t ht; exact ht
      | cons y ys' ihy =>
        intro t ht
        exact ihy (t.bind (step y)) (episodicComp_bind ht (hstep y))
    exact hfold rest _ (episodicComp_bind (episodicComp_done b₀) (hstep x))

/-- `Comp.rename` preserves `GateSegment d` on all paths. -/
theorem gateComp_rename {Ω α : Type} {Θ : QSig Ω Empty} {d : ℕ} (ρ : ℕ → ℕ)
    {t : Comp Θ α} (h : t.All fun es _ => GateSegment d es) :
    (Comp.rename ρ t).All fun es _ => GateSegment d es := by
  induction t generalizing d with
  | done a =>
    rw [Comp.rename_done, ITree.all_done]
    exact GateSegment.nil
  | ask e q k ih =>
    rw [Comp.rename_ask]
    cases h with
    | ask hne hk =>
      cases e with
      | call o =>
        exact ITree.All.ask hne fun r =>
          (ih r ((hk r).mono fun _ _ h' => by cases h' with | classical _ h'' => exact h'')).mono
            fun es _ hes => GateSegment.classical trivial hes
      | idle o =>
        exact ITree.All.ask hne fun r =>
          (ih r ((hk r).mono fun _ _ h' => by cases h' with | classical _ h'' => exact h'')).mono
            fun es _ hes => GateSegment.classical trivial hes
      | abort =>
        exact ITree.All.ask hne fun r =>
          (ih r ((hk r).mono fun _ _ h' => by cases h' with | classical _ h'' => exact h'')).mono
            fun es _ hes => GateSegment.classical trivial hes
      | gate g =>
        refine ITree.All.ask hne fun r => ?_
        have hstep := hk r
        have hpred : (k r).All fun es _ => ∃ d', d = d' + 1 ∧ GateSegment d' es :=
          hstep.mono fun es _ hes => by
            cases hes with
            | gate h' => exact ⟨_, rfl, h'⟩
            | classical hc _ => exact hc.elim
        cases d with
        | zero =>
          obtain ⟨_, _, hp⟩ := hpred.exists_path
          obtain ⟨_, h0, _⟩ := hpred.path hp
          omega
        | succ d' =>
          have hsub : (k r).All fun es _ => GateSegment d' es :=
            hpred.mono fun _ _ ⟨_, heq, h'⟩ => by cases heq; exact h'
          exact (ih r hsub).mono fun es _ hes => GateSegment.gate hes
      | measure | alloc | free =>
        obtain ⟨r⟩ := hne
        obtain ⟨es, a, hp⟩ := (hk r).exists_path
        have hbad := (hk r).path hp
        cases hbad with
        | classical hc _ => exact hc.elim
      | qcall o => exact o.elim

/-- `Comp.rename` preserves `ReadSegment` on all paths. -/
theorem readComp_rename {Ω α : Type} {Θ : QSig Ω Empty} (ρ : ℕ → ℕ)
    {t : Comp Θ α} (h : t.All fun es _ => ReadSegment es) :
    (Comp.rename ρ t).All fun es _ => ReadSegment es := by
  induction t with
  | done a =>
    rw [Comp.rename_done, ITree.all_done]
    exact ReadSegment.nil
  | ask e q k ih =>
    rw [Comp.rename_ask]
    cases h with
    | ask hne hk =>
      cases e with
      | call o =>
        exact ITree.All.ask hne fun r =>
          (ih r ((hk r).mono fun _ _ h' => by cases h' with | classical _ h'' => exact h'')).mono
            fun _ _ h'' => ReadSegment.classical trivial h''
      | idle o =>
        exact ITree.All.ask hne fun r =>
          (ih r ((hk r).mono fun _ _ h' => by cases h' with | classical _ h'' => exact h'')).mono
            fun _ _ h'' => ReadSegment.classical trivial h''
      | abort =>
        exact ITree.All.ask hne fun r =>
          (ih r ((hk r).mono fun _ _ h' => by cases h' with | classical _ h'' => exact h'')).mono
            fun _ _ h'' => ReadSegment.classical trivial h''
      | measure =>
        exact ITree.All.ask hne fun r =>
          (ih r ((hk r).mono fun _ _ h' => by
            cases h' with
            | measure h'' => exact h''
            | classical hc _ => exact hc.elim)).mono
            fun _ _ h'' => ReadSegment.measure h''
      | gate _ | alloc | free =>
        obtain ⟨r⟩ := hne
        obtain ⟨es, a, hp⟩ := (hk r).exists_path
        have hbad := (hk r).path hp
        cases hbad with
        | classical hc _ => exact hc.elim
      | qcall o => exact o.elim

/-- `Crypto.forM` (the loop combinator used by `Crypto.Lang.Stmt.each`) preserves `EpisodicTrace D`. -/
theorem episodicComp_forM {Ω α : Type} {Θ : QSig Ω Empty} {D n : ℕ}
    {f : Fin n → α → Comp Θ α}
    (hf : ∀ i a, (f i a).All fun es _ => EpisodicTrace D es) (a₀ : α) :
    (Crypto.forM f a₀).All fun es _ => EpisodicTrace D es := by
  induction n generalizing a₀ with
  | zero => exact episodicComp_done a₀
  | succ n ih =>
    rw [Crypto.forM_succ]
    exact episodicComp_bind (hf 0 a₀) fun a => ih (fun i => hf i.succ) a

/-- `Crypto.forUntil` (the early-exit loop combinator of `Crypto.Lang.Stmt.each`) preserves
`EpisodicTrace D`. -/
theorem episodicComp_forUntil {Ω α : Type} {Θ : QSig Ω Empty} {D n : ℕ}
    {stop : Fin n → α → Prop} [∀ i a, Decidable (stop i a)]
    {f : Fin n → α → Comp Θ α}
    (hf : ∀ i a, (f i a).All fun es _ => EpisodicTrace D es) (a₀ : α) :
    (Crypto.forUntil stop f a₀).All fun es _ => EpisodicTrace D es := by
  induction n generalizing a₀ with
  | zero => exact episodicComp_done a₀
  | succ n ih =>
    rw [Crypto.forUntil_succ]
    split
    · exact episodicComp_done a₀
    · exact episodicComp_bind (hf 0 a₀) fun a => ih (fun i => hf i.succ) a

/-- Helper: `EpisodicTrace.rename` — renaming qubit indices in a `Comp.Trace` preserves
`GateSegment`, `ReadSegment`, and `EpisodicTrace`. -/
private def renameEvent {Ω : Type} {Θ : QSig Ω Empty} (ρ : ℕ → ℕ)
    (e : ITree.Event Θ.effects) : ITree.Event Θ.effects :=
  ⟨e.name, Comp.renameQuery ρ e.name e.query, e.answer⟩

private lemma gateSegment_map_rename {Ω : Type} {Θ : QSig Ω Empty} (ρ : ℕ → ℕ)
    {d : ℕ} {es : Comp.Trace Θ} (h : GateSegment d es) :
    GateSegment d (es.map (renameEvent ρ)) := by
  induction h with
  | nil => exact GateSegment.nil
  | gate _ ih => exact GateSegment.gate ih
  | @classical d e es he _ ih =>
    rcases e with ⟨ev, q, r⟩
    cases ev with
    | call _ | idle _ | abort => exact GateSegment.classical trivial ih
    | gate _ | measure | alloc | free => exact he.elim
    | qcall o => exact o.elim

private lemma readSegment_map_rename {Ω : Type} {Θ : QSig Ω Empty} (ρ : ℕ → ℕ)
    {es : Comp.Trace Θ} (h : ReadSegment es) :
    ReadSegment (es.map (renameEvent ρ)) := by
  induction h with
  | nil => exact ReadSegment.nil
  | measure _ ih => exact ReadSegment.measure ih
  | @classical e es he _ ih =>
    rcases e with ⟨ev, q, r⟩
    cases ev with
    | call _ | idle _ | abort => exact ReadSegment.classical trivial ih
    | gate _ | measure | alloc | free => exact he.elim
    | qcall o => exact o.elim

private lemma episodicTrace_map_rename {Ω : Type} {Θ : QSig Ω Empty} (ρ : ℕ → ℕ)
    {D : ℕ} {es : Comp.Trace Θ} (h : EpisodicTrace D es) :
    EpisodicTrace D (es.map (renameEvent ρ)) := by
  induction h with
  | nil => exact EpisodicTrace.nil
  | @classical e es he _ ih =>
    rcases e with ⟨ev, q, r⟩
    cases ev with
    | call _ | idle _ | abort => exact EpisodicTrace.classical trivial ih
    | gate _ | measure | alloc | free => exact he.elim
    | qcall o => exact o.elim
  | @episode w d r₁ r₂ gates reads rest hd hg hr _ ih =>
    simp only [List.map_append, List.map_cons]
    exact EpisodicTrace.episode hd (gateSegment_map_rename ρ hg)
      (readSegment_map_rename ρ hr) ih

/-- `Comp.rename` preserves `EpisodicTrace D` on all paths (covering `Actuals.run` / `Stmt.invoke`). -/
theorem episodicComp_rename {Ω α : Type} {Θ : QSig Ω Empty} {D : ℕ} (ρ : ℕ → ℕ)
    {t : Comp Θ α} (h : t.All fun es _ => EpisodicTrace D es) :
    (Comp.rename ρ t).All fun es _ => EpisodicTrace D es := by
  have hgen : ∀ (P : Comp.Trace Θ → Prop), (t.All fun es _ => P es) →
      (Comp.rename ρ t).All fun es _ => ∃ es₀, P es₀ ∧ es = es₀.map (renameEvent ρ) := by
    clear h
    intro P ht
    induction t generalizing P with
    | done a =>
      rw [Comp.rename_done, ITree.all_done]
      exact ⟨[], ITree.all_done.1 ht, rfl⟩
    | ask e q k ih =>
      rw [Comp.rename_ask]
      cases ht with
      | ask hne hk =>
        refine ITree.All.ask hne fun r => ?_
        have hsub := ih r (fun es => P (⟨e, q, r⟩ :: es)) (hk r)
        exact hsub.mono fun es _ ⟨es₀, hp, heq⟩ => ⟨⟨e, q, r⟩ :: es₀, hp, by simp [renameEvent, heq]⟩
  exact (hgen (EpisodicTrace D) h).mono fun _ _ ⟨es₀, h0, heq⟩ =>
    heq ▸ episodicTrace_map_rename ρ h0

/-! ## 6. Direct `Crypto.Lang.Program` → Complete 5-Field `Crypto.Prog.Uses` Theorem -/

/-- **Direct `Crypto.Lang.Program` → 5-Field `Crypto.Prog.Uses`**:
For ANY `Crypto.Lang.Program` running under `Arity.empty.withCoin` with an empty idle wire
register (`Q := fun _ => [.vec 0 .one]`, so `numQubits (Q n) = 0` while `fresh q : vec W do ...`
is available inside `body`), proving `EpisodicTrace D` on `(P.main n).body` immediately yields
the complete 5-field `Crypto.Prog.Uses` certificate:
- `time := P.time n Arity.empty.withCoin.prices`
- `qubits := (P.main n).body.ancillas`
- `space := P.time n Arity.empty.withCoin.prices`
- `depth := D`
- `queries := 0` -/
theorem lang_program_uses_of_episodic
    {m : ℕ → ℕ}
    (P : Crypto.Lang.Program (fun _ => Arity.empty.withCoin.qsig) (fun _ => [.vec 0 .one]) m)
    (n D : ℕ)
    (hepi : ∀ r w, ((P.main n).body.den r w).All fun es _ => EpisodicTrace D es) :
    P.prog.Uses Arity.empty.withCoin [n]
      { time := P.time n Arity.empty.withCoin.prices,
        qubits := (P.main n).body.ancillas,
        space := P.time n Arity.empty.withCoin.prices,
        depth := D,
        queries := 0 } Option.isSome := by
  have hnum0 : Crypto.Lang.numQubits ([.vec 0 .one] : List Crypto.Lang.Shape) = 0 := rfl
  have hcomp : P.prog.Computes Arity.empty.withCoin.qsig [n] 0
      (fun l => (P.main n).den (Prog.memOf l)) (P.time n) := by
    simpa [hnum0] using P.computes n
  have htime : P.prog.Within Arity.empty.withCoin [n] 0 (P.time n Arity.empty.withCoin.prices) := by
    simpa [hnum0] using P.within (ar := fun _ => Arity.empty.withCoin) n
  have hq : ∀ l, Comp.QubitsWithin ((P.main n).body.ancillas : ℕ∞) 0
      ((P.main n).den (Prog.memOf l)) := by
    intro l
    rw [Crypto.Lang.Main.den, Comp.qubitsWithin_map]
    have hb := ((P.main n).body.behaves ((P.main n).layout.readR (Prog.memOf l))
      ((P.main n).layout.readW (Prog.memOf l))).qubitsWithin
    simpa [hnum0] using hb
  have hepi' : ∀ l, ((P.main n).den (Prog.memOf l)).All fun es _ => EpisodicTrace D es := by
    intro l
    rw [Crypto.Lang.Main.den]
    exact episodicComp_map _ (hepi _ _)
  exact prog_uses_of_computes_comp hcomp htime hq hepi'

/-- **Direct Single-Level `Crypto.Lang.Main` → 5-Field `Crypto.Prog.Uses` on `ps = [256, d]`**:
For ANY single `M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] m` at literal
ML-KEM degree `n = 256`, `M.code.assemble : Crypto.Prog (Adjoin Empty) Empty` runs on
`told = [256, d]` and directly satisfies the complete 5-field `Crypto.Prog.Uses` certificate:
- `time := M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost Arity.empty.withCoin.prices`
- `qubits := M.body.ancillas`
- `space := time`
- `depth := D`
- `queries := 0`
under `Option.isSome`, purely from proving `EpisodicTrace D` on `M.body.den`. -/
theorem main_uses_of_episodic_mlkem
    {m : ℕ} (d D : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] m)
    (hepi : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace D es) :
    let T_total := M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost Arity.empty.withCoin.prices
    M.code.assemble.Uses Arity.empty.withCoin [256, d]
      { time := T_total,
        qubits := M.body.ancillas,
        space := T_total,
        depth := D,
        queries := 0 } Option.isSome := by
  intro T_total
  have hnum0 : Crypto.Lang.numQubits ([.vec 0 .one] : List Crypto.Lang.Shape) = 0 := rfl
  have hsum : ([256, d].map Prog.wt).sum = Prog.wt 256 + Prog.wt d := by simp
  have hruns : ∀ (p : Prices (Adjoin Empty) Empty) (input : List Crypto.Word),
      M.code.Runs Arity.empty.withCoin.qsig p
        (Crypto.Asm.inMemory (.Ico M.readOnly M.memory) M.body.hosted) 0
        (.start [256, d] input) (M.den (Prog.memOf input))
        fun x D_st k => x = D_st.words m ∧ k ≤ M.cost p := by
    intro p input
    have hn : (Prog.Store.start [256, d] input).aregs 1 = 256 := rfl
    simpa only [Comp.place, Comp.placement_id, Comp.rename_id, hnum0, Prog.mem_start] using
      (M.runs (C := .start [256, d] input) hn (by simp) le_rfl p).mono fun _ _ _ h => h.1
  have hcomp : M.code.assemble.Computes Arity.empty.withCoin.qsig [256, d] 0
      (fun l => M.den (Prog.memOf l))
      (fun p => M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost p) := by
    refine Prog.Computes.count <|
      Crypto.Asm.Code.computes_assemble (by simp)
        (fun _ => Nat.zero_le _)
        fun p l _ => (hruns p l).mono fun _ _ _ h => ⟨h.1, ?_⟩
    rw [hsum]; omega
  have htime : M.code.assemble.Within Arity.empty.withCoin [256, d] 0 T_total := by
    have hw := Crypto.Asm.Code.within_assemble (ar := Arity.empty.withCoin) (ps := [256, d]) (w := 0)
      (Inp := fun _ => True) (by simp) fun l _ =>
        (hruns Arity.empty.withCoin.prices l).mono fun _ _ _ h => h.2
    simpa only [T_total, hsum, Nat.add_zero] using hw
  have hq : ∀ l, Comp.QubitsWithin (M.body.ancillas : ℕ∞) 0 (M.den (Prog.memOf l)) := by
    intro l
    rw [Crypto.Lang.Main.den, Comp.qubitsWithin_map]
    have hb := (M.body.behaves (M.layout.readR (Prog.memOf l))
      (M.layout.readW (Prog.memOf l))).qubitsWithin
    simpa [hnum0] using hb
  have hepi' : ∀ l, (M.den (Prog.memOf l)).All fun es _ => EpisodicTrace D es := by
    intro l
    rw [Crypto.Lang.Main.den]
    exact episodicComp_map _ (hepi _ _)
  exact prog_uses_of_computes_comp hcomp htime hq hepi'

/-- **Complete `Crypto.Lang.Main` → Concrete 5-Field `Uses` + `SolvesAllInstancesButFraction` Bridge**:
Given any single-level `M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (256 * (p.rank * 256))`
with:
1. episodic trace bound `hepi` (`EpisodicTrace D` on `M.body.den`),
2. concrete resource bounds `hT : T_total ≤ T_bound`, `hQ : M.body.ancillas ≤ Q_bound`, `hD : D ≤ D_bound`,
3. high-level success probability `≥ 2/3` on all but at most `1/16` of `KeyCoins p 256 3329`,
then `M.code.assemble : Minimal.QuantumProgram` satisfies BOTH:
- 5-field `Crypto.Prog.Uses` with `{ time := T_bound, qubits := Q_bound, space := T_bound, depth := D_bound, queries := 0 }`, AND
- `SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery p 256 3329) (told := [256, p.rank]) (time := T_bound) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6))`. -/
theorem main_solves_and_uses_mlkem
    (p : Minimal.MLKEMLike.ParameterSet)
    {D T_bound Q_bound D_bound : ℕ}
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (256 * (p.rank * 256)))
    (hepi : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace D es)
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt p.rank) + M.cost Arity.empty.withCoin.prices ≤ T_bound)
    (hQ : M.body.ancillas ≤ Q_bound)
    (hD : D ≤ D_bound)
    (hprob : Minimal.ForAllButFraction (1 / 16 : ℝ) fun key : Minimal.MLKEMLike.KeyCoins p 256 3329 =>
      (2 / 3 : ℝ) ≤ (Minimal.MLKEMLike.keyRecovery p 256 3329).prob key 0
        ((M.den (Prog.memOf key.publicKey)).map (bitsOfWords (wordBits * 256 * (p.rank * 256))))) :
    M.code.assemble.Uses (Minimal.MLKEMLike.keyRecovery p 256 3329).ar.withCoin [256, p.rank]
      { time := T_bound, qubits := Q_bound, space := T_bound, depth := D_bound, queries := 0 }
      Option.isSome ∧
    Minimal.QuantumProgram.SolvesAllInstancesButFraction M.code.assemble
      (Minimal.MLKEMLike.keyRecovery p 256 3329)
      (told := [256, p.rank]) (time := T_bound) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) := by
  have huses0 := main_uses_of_episodic_mlkem p.rank D M hepi
  have hnum0 : Crypto.Lang.numQubits ([.vec 0 .one] : List Crypto.Lang.Shape) = 0 := rfl
  have hsum : ([256, p.rank].map Prog.wt).sum = Prog.wt 256 + Prog.wt p.rank := by simp
  have hruns : ∀ (pr : Prices (Adjoin Empty) Empty) (input : List Crypto.Word),
      M.code.Runs Arity.empty.withCoin.qsig pr
        (Crypto.Asm.inMemory (.Ico M.readOnly M.memory) M.body.hosted) 0
        (.start [256, p.rank] input) (M.den (Prog.memOf input))
        fun x D_st k => x = D_st.words (256 * (p.rank * 256)) ∧ k ≤ M.cost pr := by
    intro pr input
    have hn : (Prog.Store.start [256, p.rank] input).aregs 1 = 256 := rfl
    simpa only [Comp.place, Comp.placement_id, Comp.rename_id, hnum0, Prog.mem_start] using
      (M.runs (C := .start [256, p.rank] input) hn (by simp) le_rfl pr).mono fun _ _ _ h => h.1
  have hcomp : M.code.assemble.Computes Arity.empty.withCoin.qsig [256, p.rank] 0
      (fun l => M.den (Prog.memOf l))
      (fun pr => M.code.overhead + (Prog.wt 256 + Prog.wt p.rank) + M.cost pr) := by
    refine Prog.Computes.count <|
      Crypto.Asm.Code.computes_assemble (by simp)
        (fun _ => Nat.zero_le _)
        fun pr l _ => (hruns pr l).mono fun _ _ _ h => ⟨h.1, ?_⟩
    rw [hsum]; omega
  have htime : M.code.assemble.Within Arity.empty.withCoin [256, p.rank] 0 T_bound :=
    huses0.time.mono hT
  have hq : M.code.assemble.QubitsWithin Arity.empty.withCoin [256, p.rank] (Q_bound : ℕ∞) :=
    fun O R inp fuel r hr => (huses0.qubits O R inp fuel r hr).trans (Nat.cast_le.2 hQ)
  have hdepth : M.code.assemble.DepthWithin Arity.empty.withCoin [256, p.rank] 0 (D_bound : ℕ∞) :=
    huses0.depth.imp fun _ hd => hd.trans (Nat.cast_le.2 hD)
  have hspace : M.code.assemble.AtHalt Arity.empty.withCoin [256, p.rank] 0 fun r => r.space ≤ (T_bound : ℕ∞) :=
    huses0.space.imp fun _ hs => hs.trans (Nat.cast_le.2 hT)
  have huses : M.code.assemble.Uses Arity.empty.withCoin [256, p.rank]
      { time := T_bound, qubits := Q_bound, space := T_bound, depth := D_bound, queries := 0 }
      Option.isSome :=
    Prog.Uses.intro htime hq hspace huses0.queries hdepth
  refine ⟨huses, ?_⟩
  have hfrac : (2 : ℝ) ^ (-(256 : ℝ) / 2 ^ 6) = (1 / 16 : ℝ) := by norm_num
  unfold Minimal.QuantumProgram.SolvesAllInstancesButFraction
  rw [hfrac]
  have hwords : Crypto.words (wordBits * 256 * (p.rank * 256)) ≤ 256 * (p.rank * 256) := by
    simp only [Crypto.words, Crypto.wordBits]; omega
  have heq : ∀ key : Minimal.MLKEMLike.KeyCoins p 256 3329,
      (Minimal.MLKEMLike.keyRecovery p 256 3329).successProb M.code.assemble [256, p.rank] T_bound key =
      (Minimal.MLKEMLike.keyRecovery p 256 3329).prob key 0
        ((M.den (Prog.memOf key.publicKey)).map (bitsOfWords (wordBits * 256 * (p.rank * 256)))) := by
    intro key
    rw [Problem.successProb_eq]
    congr 1
    exact hcomp.timed_eq htime trivial hT hwords
  simpa only [heq] using hprob

end QL.MLKEMn256
