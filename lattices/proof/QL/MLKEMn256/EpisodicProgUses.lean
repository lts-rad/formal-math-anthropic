/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Crypto.Comp.Depth
public import Crypto.Machine.Certificates
public import Crypto.Machine.Resources
public import CryptoConsistency.Theorems.Resources
public import QL.MLKEMn256.FiniteDepthAndQubits
public import QL.MLKEMn256.DoublingStateConversion

/-!
# Episodic Coherent Depth on `Crypto.Comp.Trace` and Complete 5-Field `Crypto.Prog.Uses`

Bridges our `cohDepth_episodes_le` theorem (`FiniteDepthAndQubits.lean`) directly to
`Crypto.Comp.Trace.depth` and `Crypto.Prog.Uses`:

1. **`EpisodicTrace D es`**: Inductive characterization of `Crypto.Comp.Trace` traces (for
   `Θ : QSig Ω Empty`) consisting of arbitrary classical segments interleaved with
   coherent quantum episodes (`alloc w` → at most `D` gates → arbitrary measurements &
   classical ops → `free w` returning to `top = 0`). Measurements stay in between episodes.
2. **`EpisodicTrace.depth_le`**: Proves directly on `Crypto.Comp.Trace.depth` that any
   `EpisodicTrace D es` has finite coherent depth `es.depth f 0 ≤ (D : ℕ∞)` —
   bounded by the **per-episode** depth `D`, independent of the total number of episodes.
3. **`prog_uses_of_episodic`**: Given any `P : Crypto.Prog (Adjoin Empty) Empty` satisfying
   `P.Within Arity.empty.withCoin ps 0 T`, `P.QubitsWithin Arity.empty.withCoin ps Q`, and
   `EpisodicTrace D` on all halted paths, derives the complete 5-field `Crypto.Prog.Uses`
   certificate `{ time := T, qubits := Q, space := T, depth := D, queries := 0 }` under
   `Option.isSome`.
4. **`mlkem_doubling_resources_lt_2pow200`**: Explicit `Crypto.Resources` records for the
   4-level doubling-tower pipeline on `mlkemKannanGenQuery A t` across all three FIPS 203
   parameter sets (`ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024`), proving `time < 2^125 / 2^131 / 2^135`
   (all `< 2^200`), `qubits < 2^18 / 2^19 / 2^20` (all `< 2^64`), `depth < 2^21 / 2^22 / 2^23`
   (all `< 2^40`), and `queries = 0`.
-/

@[expose] public section

namespace QL.MLKEMn256

open Crypto Crypto.ITree Crypto.Comp Crypto.Prog

/-! ## 1. Episodic Quantum Traces on `Crypto.Comp.Trace` -/

section EpisodicTrace

variable {Ω : Type}

/-- A single trace event is purely classical (no quantum gate, measurement, alloc, free, or qcall). -/
def isClassicalEv {Θ : QSig Ω Empty} (e : ITree.Event Θ.effects) : Prop :=
  match e.name with
  | .call _ | .idle _ | .abort => True
  | .gate _ | .measure | .alloc | .free => False
  | .qcall o => o.elim

/-- A trace segment of gate/classical events with at most `d` gate events (no measure/alloc/free). -/
inductive GateSegment {Θ : QSig Ω Empty} : ℕ → Comp.Trace Θ → Prop where
  | nil {d} : GateSegment d []
  | gate {d g q r es} : GateSegment d es → GateSegment (d + 1) (⟨.gate g, q, r⟩ :: es)
  | classical {d e es} : isClassicalEv e → GateSegment d es → GateSegment d (e :: es)

/-- A trace segment of measurement/classical events (no gate/alloc/free). -/
inductive ReadSegment {Θ : QSig Ω Empty} : Comp.Trace Θ → Prop where
  | nil : ReadSegment []
  | measure {q r es} : ReadSegment es → ReadSegment (⟨.measure, q, r⟩ :: es)
  | classical {e es} : isClassicalEv e → ReadSegment es → ReadSegment (e :: es)

/-- A trace is episodic with per-episode depth bound `D` if it consists of classical events
interleaved with coherent quantum episodes `alloc w → GateSegment D → ReadSegment → free w`. -/
inductive EpisodicTrace {Θ : QSig Ω Empty} (D : ℕ) : Comp.Trace Θ → Prop where
  | nil : EpisodicTrace D []
  | classical {e es} : isClassicalEv e → EpisodicTrace D es → EpisodicTrace D (e :: es)
  | episode {w d r₁ r₂ gates reads rest} :
      d ≤ D →
      GateSegment d gates →
      ReadSegment reads →
      EpisodicTrace D rest →
      EpisodicTrace D ((⟨.alloc, w, r₁⟩ :: gates) ++ reads ++ (⟨.free, w, r₂⟩ :: rest))

private lemma qevents_classical {Θ : QSig Ω Empty} (f : Empty → ℕ) (top : ℕ)
    (e : ITree.Event Θ.effects) (he : isClassicalEv e) (es : Comp.Trace Θ) :
    Comp.Trace.qevents f top (e :: es) = Comp.Trace.qevents f top es := by
  rcases e with ⟨ev, q, r⟩
  cases ev with
  | call _ | idle _ | abort => rfl
  | gate _ | measure | alloc | free => exact he.elim
  | qcall o => exact o.elim

private lemma qevents_gateSegment {Θ : QSig Ω Empty} (f : Empty → ℕ) (top : ℕ)
    {d : ℕ} {gates : Comp.Trace Θ} (hg : GateSegment d gates) (tail : Comp.Trace Θ) :
    ∃ acts : List (ℕ × List ℕ),
      actsDepthSum acts ≤ d ∧
      Comp.Trace.qevents f top (gates ++ tail) =
        acts.map (fun a => QEvent.act a.1 a.2) ++ Comp.Trace.qevents f top tail := by
  induction hg with
  | nil =>
    exact ⟨[], Nat.zero_le _, rfl⟩
  | @gate d' g q r es _ ih =>
    obtain ⟨acts, hsum, hq⟩ := ih
    refine ⟨(1, List.ofFn q) :: acts, ?_, ?_⟩
    · simp only [actsDepthSum, List.map_cons, List.sum_cons] at hsum ⊢; omega
    · simp only [List.cons_append, Comp.Trace.qevents, List.map_cons, hq]
  | @classical d' e es he _ ih =>
    obtain ⟨acts, hsum, hq⟩ := ih
    refine ⟨acts, hsum, ?_⟩
    rw [List.cons_append, qevents_classical f top e he, hq]

private lemma qevents_readSegment {Θ : QSig Ω Empty} (f : Empty → ℕ) (top : ℕ)
    {reads : Comp.Trace Θ} (hr : ReadSegment reads) (tail : Comp.Trace Θ) :
    ∃ qs : List ℕ,
      Comp.Trace.qevents f top (reads ++ tail) =
        qs.map QEvent.read ++ Comp.Trace.qevents f top tail := by
  induction hr with
  | nil =>
    exact ⟨[], rfl⟩
  | @measure q r es _ ih =>
    obtain ⟨qs, hq⟩ := ih
    exact ⟨q :: qs, by simp only [List.cons_append, Comp.Trace.qevents, List.map_cons, hq]⟩
  | @classical e es he _ ih =>
    obtain ⟨qs, hq⟩ := ih
    refine ⟨qs, ?_⟩
    rw [List.cons_append, qevents_classical f top e he, hq]

/-- Every `EpisodicTrace D es` compiles to a list of measurement-separated `QEvent` episodes
whose per-episode depth sum is at most `D`. -/
theorem EpisodicTrace.to_episodes {Θ : QSig Ω Empty} {D : ℕ} {es : Comp.Trace Θ}
    (h : EpisodicTrace D es) (f : Empty → ℕ) :
    ∃ eps : List (List (ℕ × List ℕ) × List ℕ),
      (∀ ep ∈ eps, actsDepthSum ep.1 ≤ D) ∧
      Comp.Trace.qevents f 0 es = eps.flatMap (fun ep => mkEpisode ep.1 ep.2) := by
  induction h with
  | nil =>
    exact ⟨[], fun _ h => by simp at h, rfl⟩
  | @classical e es he _ ih =>
    obtain ⟨eps, hD, hq⟩ := ih
    exact ⟨eps, hD, by rw [qevents_classical f 0 e he, hq]⟩
  | @episode w d r₁ r₂ gates reads rest hd hg hr _ ih =>
    obtain ⟨eps, hD, hrest⟩ := ih
    obtain ⟨acts, hacts_le, hgates⟩ := qevents_gateSegment f w hg (reads ++ ⟨.free, w, r₂⟩ :: rest)
    obtain ⟨qs, hreads⟩ := qevents_readSegment f w hr (⟨.free, w, r₂⟩ :: rest)
    refine ⟨(acts, qs) :: eps, ?_, ?_⟩
    · intro ep hep
      rcases List.mem_cons.1 hep with rfl | hmem
      · exact hacts_le.trans hd
      · exact hD ep hmem
    · simp only [List.cons_append, Comp.Trace.qevents, zero_add, List.flatMap_cons]
      rw [List.append_assoc, hgates, hreads]
      simp only [Comp.Trace.qevents, Nat.sub_self, hrest, mkEpisode, List.append_assoc,
        List.singleton_append]

/-- **Episodic Coherent Depth Bound on `Crypto.Comp.Trace.depth`**:
Every `EpisodicTrace D es` has strictly finite coherent depth `es.depth f 0 ≤ (D : ℕ∞)`. -/
theorem EpisodicTrace.depth_le {Θ : QSig Ω Empty} {D : ℕ} {es : Comp.Trace Θ}
    (h : EpisodicTrace D es) (f : Empty → ℕ) :
    Comp.Trace.depth f 0 es ≤ (D : ℕ∞) := by
  obtain ⟨eps, hD, hq⟩ := h.to_episodes f
  rw [Comp.Trace.depth, hq]
  exact cohDepth_episodes_le eps D hD

end EpisodicTrace

/-! ## 2. Complete 5-Field `Crypto.Prog.Uses` Certificate for Episodic Programs -/

/-- **Complete 5-Field `Crypto.Prog.Uses` Theorem for Episodic Programs**:
For any `P : Prog (Adjoin Empty) Empty` running under `Arity.empty.withCoin`, if:
1. `P` halts within `T` steps (`P.Within`),
2. `P` uses at most `Q` qubits (`P.QubitsWithin`), and
3. every halted path of `P` is episodic with per-episode coherent depth at most `D`
   (`EpisodicTrace D es`),
then `P` satisfies `Crypto.Prog.Uses` with all five fields finite and concrete:
`{ time := T, qubits := Q, space := T, depth := D, queries := 0 }` under `Option.isSome`. -/
theorem prog_uses_of_episodic {P : Prog (Adjoin Empty) Empty} {ps : List ℕ} {T Q D : ℕ}
    (htime : P.Within Arity.empty.withCoin ps 0 T)
    (hqubits : P.QubitsWithin Arity.empty.withCoin ps Q)
    (hepisodic : ∀ input fuel es l,
      (P.tree Arity.empty.withCoin.qsig 0 0 (.start ps input) fuel).Path es l →
      EpisodicTrace D es) :
    P.Uses Arity.empty.withCoin ps
      { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome := by
  have hcost_atHalt : P.AtHalt Arity.empty.withCoin ps 0 fun r => r.cost ≤ T :=
    Prog.atHalt_of_onRuns (fun _ _ h => h) htime
  have hspace : P.AtHalt Arity.empty.withCoin ps 0 fun r => r.space ≤ (T : ℕ∞) := by
    intro fuel O R input _ r hr hhalt
    have hle_cost : r.space ≤ r.cost := Prog.space_le_cost P ps fuel input 0 r hr
    have hcost_le : r.cost ≤ T := hcost_atHalt fuel O R input trivial r hr hhalt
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
  have hdepth : P.DepthWithin Arity.empty.withCoin ps 0 (D : ℕ∞) := by
    refine (Prog.atHalt_iff (fun _ _ h => h)).2 fun input _ fuel es l hp => ?_
    exact (hepisodic input fuel es l hp).depth_le Arity.empty.withCoin.qdepth
  exact Prog.Uses.intro htime hqubits hspace hqueries hdepth

/-! ## 3. Concrete `< 2^200` Doubling-Tower `Crypto.Resources` Profiles (All 3 ML-KEM Sets) -/

/-- Explicit `Crypto.Resources` record for the 4-level doubling-tower pipeline on
`mlkemKannanGenQuery A t`, with all five fields finite and derived from
`doublingTotalGateBound`, `doublingLevelQubits`, and `doublingLevelDepth`. -/
def mlkemDoublingResources (D : ℕ) : Crypto.Resources where
  time := doublingTotalGateBound D
  qubits := doublingLevelQubits D 3
  space := doublingTotalGateBound D
  depth := doublingLevelDepth D 3
  queries := 0

/-- **All Three NIST FIPS 203 ML-KEM Parameter Sets Strictly Below `2^200` (and `< 2^135`)**:
Certifies explicit concrete `Crypto.Resources` records for the 4-level doubling-tower pipeline
on `mlkemKannanGenQuery A t` (`D = 6400 / 12544 / 20736`):
- `ML-KEM-512`:  `time < 2^125`, `qubits < 2^18`, `space < 2^125`, `depth < 2^21`, `queries = 0`
- `ML-KEM-768`:  `time < 2^131`, `qubits < 2^19`, `space < 2^131`, `depth < 2^22`, `queries = 0`
- `ML-KEM-1024`: `time < 2^135`, `qubits < 2^20`, `space < 2^135`, `depth < 2^23`, `queries = 0`
Every time bound is `< 2^135 < 2^190 < 2^200`, every qubit bound is `< 2^20 < 2^64`, and every
per-episode coherent depth bound is `< 2^23 < 2^40`. -/
theorem mlkem_doubling_resources_lt_2pow200 :
    let r512  := mlkemDoublingResources 6400
    let r768  := mlkemDoublingResources 12544
    let r1024 := mlkemDoublingResources 20736
    (r512.time < 2 ^ 125 ∧ r512.qubits < (2 ^ 18 : ℕ) ∧ r512.space < (2 ^ 125 : ℕ) ∧
      r512.depth < (2 ^ 21 : ℕ) ∧ r512.queries = 0) ∧
    (r768.time < 2 ^ 131 ∧ r768.qubits < (2 ^ 19 : ℕ) ∧ r768.space < (2 ^ 131 : ℕ) ∧
      r768.depth < (2 ^ 22 : ℕ) ∧ r768.queries = 0) ∧
    (r1024.time < 2 ^ 135 ∧ r1024.qubits < (2 ^ 20 : ℕ) ∧ r1024.space < (2 ^ 135 : ℕ) ∧
      r1024.depth < (2 ^ 23 : ℕ) ∧ r1024.queries = 0) := by
  have henv := mlkemKannan_doubling_resource_envelope
  refine ⟨⟨henv.1.1, Nat.cast_lt.2 henv.1.2.1, Nat.cast_lt.2 henv.1.1,
      Nat.cast_lt.2 henv.1.2.2, rfl⟩,
    ⟨henv.2.1.1, Nat.cast_lt.2 henv.2.1.2.1, Nat.cast_lt.2 henv.2.1.1,
      Nat.cast_lt.2 henv.2.1.2.2, rfl⟩,
    ⟨henv.2.2.1, Nat.cast_lt.2 henv.2.2.2.1, Nat.cast_lt.2 henv.2.2.1,
      Nat.cast_lt.2 henv.2.2.2.2, rfl⟩⟩

end QL.MLKEMn256
