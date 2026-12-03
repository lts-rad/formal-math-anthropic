/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.Quantum.Play.Host
public import QL.MLKEMn256.MLKEMEpisodicMain

/-!
# Finite Coherent Depth (`EpisodicTrace`) for `QL.Play.Host`

Proves that every quantum circuit execution `QL.Play.trial l out` satisfies `EpisodicTrace l.length`,
and that simulating `QL.Play.serve D` on any classical computation satisfies
`EpisodicTrace (max (D.N * D.S) 64)`, thereby establishing finite `cohDepth` for every program
produced by `QL.Play.Host.exists_run`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Comp Crypto.Lang Crypto.Prog QL.Play QL.Machine Tape

/-- Measuring a list of qubits `out : List (Fin n)` produces a `ReadSegment` trace. -/
theorem readSegment_reading {Ω : Type} {Θ : QSig Ω Empty} {n : ℕ} (out : List (Fin n)) :
    (QL.Play.reading (Θ := Θ) out).All fun es _ => ReadSegment es := by
  induction out with
  | nil => exact ITree.All.done ReadSegment.nil
  | cons i l ih =>
    simp only [QL.Play.reading]
    refine ITree.All.ask ⟨false⟩ fun b => ?_
    rw [ITree.all_map]
    exact ih.mono fun es _ h => ReadSegment.measure h

/-- Applying `l : List (Placed n)` followed by `reading out` splits into `GateSegment l.length`
followed by `ReadSegment`. -/
theorem applying_reading_gate_read {Ω : Type} {Θ : QSig Ω Empty} {n : ℕ}
    (l : List (Placed n)) (out : List (Fin n)) :
    (QL.Play.applying (Θ := Θ) (QL.Play.reading out) l).All fun es _ =>
      ∃ es₁ es₂, es = es₁ ++ es₂ ∧ GateSegment l.length es₁ ∧ ReadSegment es₂ := by
  induction l with
  | nil =>
    exact (readSegment_reading out).mono fun es _ h => ⟨[], es, rfl, GateSegment.nil, h⟩
  | cons g l ih =>
    simp only [QL.Play.applying, List.length_cons]
    refine ITree.All.ask ⟨()⟩ fun r => ?_
    refine ih.mono fun es _ ⟨es₁, es₂, hes, h₁, h₂⟩ => ?_
    refine ⟨⟨.gate g.gate, fun j => (g.qubit j).1, r⟩ :: es₁, es₂, by simp [hes], ?_, h₂⟩
    exact GateSegment.gate h₁

/-- **Episodic Depth Theorem for `QL.Play.trial`**:
For any `0 < n`, `l : List (Placed n)`, and `out : List (Fin n)`, every path of `trial l out`
satisfies `EpisodicTrace l.length`. -/
theorem episodic_trial {Ω : Type} {Θ : QSig Ω Empty} {n D : ℕ} (hn : 0 < n)
    (l : List (Placed n)) (out : List (Fin n)) (hD : l.length ≤ D) :
    (QL.Play.trial (Θ := Θ) l out).All fun es _ => EpisodicTrace D es := by
  unfold QL.Play.trial Comp.withQubits Comp.alloc Comp.free Comp.perform
  simp only [hn.ne', ↓reduceIte, ITree.all_bind, ITree.all_done]
  refine ITree.All.ask (⟨()⟩ : Nonempty (Θ.effects.Out Eff.alloc)) fun r₁ => ITree.All.done ?_
  refine (applying_reading_gate_read (Θ := Θ) l out).mono fun es _ ⟨es₁, es₂, hes, h₁, h₂⟩ => ?_
  refine ITree.All.ask (⟨()⟩ : Nonempty (Θ.effects.Out Eff.free)) fun r₂ => ITree.All.done ?_
  subst hes
  have heq : (⟨.alloc, n, r₁⟩ :: ([] : Comp.Trace Θ)) ++
      ((es₁ ++ es₂) ++ ((⟨.free, n, r₂⟩ :: ([] : Comp.Trace Θ)) ++ [])) =
      (⟨.alloc, n, r₁⟩ :: es₁) ++ es₂ ++ [⟨.free, n, r₂⟩] := by
    simp [List.append_assoc]
  rw [heq]
  exact EpisodicTrace.single_episode le_rfl (h₁.mono hD) h₂

/-- **Episodic Depth Theorem for `Comp.simulate`**:
If a handler `h` with `h.own = 0` maps every classical oracle call `(o, q, s)` and idle step
to an `EpisodicTrace D` computation (preserving an invariant `Inv`), then simulating `h` on any
total classical computation `t` produces an `EpisodicTrace D` trace on every path. -/
theorem episodic_simulate_classical {Ω Ω' : Type} {Θ : QSig Ω Empty} {Θ' : QSig Ω' Empty}
    {σ α : Type} {D : ℕ}
    (h : Comp.Handler Θ Θ' σ) (Inv : σ → Prop)
    (hown : h.own = 0)
    (hcall : ∀ o q s, Inv s →
      (h.call o q s).All fun es p => EpisodicTrace D es ∧ Inv p.2)
    (hidle : ∀ c s, Inv s →
      (h.idle c s).All fun es s' => EpisodicTrace D es ∧ Inv s')
    {t : Comp Θ α} (hcl : t.Classical) (htot : t.Total) {s : σ} (hs : Inv s) :
    (Comp.simulate h 0 t s).All fun es p => EpisodicTrace D es ∧ Inv p.2 := by
  have hplace_id : ∀ {β : Type} (u : Comp Θ' β), Comp.place id h.own (0 + h.own) u = u := by
    intro β u
    rw [hown]
    change Comp.rename (fun j => if j < 0 then id j else j - 0 + 0) u = u
    have hfn : (fun j : ℕ => if j < 0 then id j else j - 0 + 0) = id := by funext j; simp
    rw [hfn, Comp.rename_id]
  induction t generalizing s with
  | done a => exact ITree.All.done ⟨EpisodicTrace.nil, hs⟩
  | ask e q k ih =>
    cases htot with
    | ask hne hrest =>
      cases e with
      | call o =>
        simp only [Comp.simulate]
        rw [hplace_id, ITree.all_bind]
        refine (hcall o q s hs).mono fun es₁ ⟨r, s'⟩ ⟨he₁, hs'⟩ => ?_
        refine (ih r (hcl r) (hrest r) hs').mono fun es₂ p ⟨he₂, hp⟩ => ?_
        exact ⟨he₁.append he₂, hp⟩
      | idle c =>
        simp only [Comp.simulate]
        rw [hplace_id, ITree.all_bind]
        refine (hidle c s hs).mono fun es₁ s' ⟨he₁, hs'⟩ => ?_
        refine (ih () hcl (hrest ()) hs').mono fun es₂ p ⟨he₂, hp⟩ => ?_
        exact ⟨he₁.append he₂, hp⟩
      | abort => exact Empty.elim hne.some
      | alloc | free | gate _ | measure => exact False.elim hcl
      | qcall o => exact Empty.elim o

/-- **Episodic Depth Theorem for `QL.Play.serve D`**:
Simulating `QL.Play.serve D` on any total classical computation `t` produces an
`EpisodicTrace (max D_max 64)` trace on every path whenever every query circuit has length
`≤ D_max` (each coin toss has depth `≤ 64` and each circuit query has depth `≤ D_max`). -/
theorem episodic_simulate_serve {D : QL.Play.Dims} {tab : List (List ℕ)} {D_max : ℕ}
    (codes : ∀ row ∈ tab, row.getD 2 0 ≤ 6)
    (hD : ∀ q, (D.gates tab q).length ≤ D_max)
    (r : QL.Play.Input.Val D) {α : Type} {t : Comp _ α}
    (hcl : t.Classical) (htot : t.Total) {s : QL.Play.State.Val D}
    (held : s.table = QL.Expand.rows (n := D.S) (5 + 1) D.ω tab) :
    (Comp.simulate ((QL.Play.serve D).handler r) 0 t s).All fun es _ =>
      EpisodicTrace (max D_max 64) es := by
  let Inv : QL.Play.State.Val D → Prop := fun st => st.table = QL.Expand.rows (n := D.S) (5 + 1) D.ω tab
  have hsim := episodic_simulate_classical (D := max D_max 64)
    ((QL.Play.serve D).handler r) Inv rfl (fun o q st hst => ?_)
    (fun c st hst => ITree.All.done ⟨EpisodicTrace.nil, hst⟩) hcl htot held
  · exact hsim.mono fun _ _ h => h.1
  · rcases o with _ | _ | _ | o
    · -- `none` : forwarded note call (classical)
      have hfwd := (QL.Play.serve D).call_forward (o := none) (hb := rfl) rfl rfl r q st
      rw [hfwd]
      refine ITree.All.ask ⟨0#0⟩ fun _ => ITree.All.done ⟨EpisodicTrace.classical trivial EpisodicTrace.nil, ?_⟩
      exact hst
    · -- `some none` : coin toss (`runCoin D` + `land D` = `trial (hadamards 64) (List.finRange 64)`)
      obtain ⟨s', hs', hrun⟩ := QL.Play.den_runCoin r ((QL.Play.serve D).receive q st)
      have hcall_eq : ((QL.Play.serve D).handler r).call (some none) q st =
          ((QL.Play.trial (QL.Play.hadamards 64) (List.finRange 64)).map s').map
            fun w => (bitsOfWords 64 w.toss, w) := by
        exact congrArg (ITree.map fun w : QL.Play.State.Val D => (bitsOfWords 64 w.toss, w)) hrun
      rw [hcall_eq, ITree.all_map, ITree.all_map]
      refine (episodic_trial (D := max D_max 64) (by decide : 0 < 64)
        (QL.Play.hadamards 64) (List.finRange 64)
        (by simp [QL.Play.hadamards])).mono fun es y he => ?_
      exact ⟨he, (hs' y).1.trans hst⟩
    · -- `some (some none)` : quantum circuit query (`runQuery D` + `reply D` = `trial (D.gates tab q) (D.reads q)`)
      obtain ⟨s', hs', hrun⟩ := QL.Play.den_runQuery codes r st hst q
      have hcall_eq : ((QL.Play.serve D).handler r).call (some (some none)) q st =
          ((QL.Play.trial (D.gates tab q) (D.reads q)).map s').map
            fun w => (bitsOfWords (64 * D.total) w.ans, w) := by
        exact congrArg (ITree.map fun w : QL.Play.State.Val D => (bitsOfWords (64 * D.total) w.ans, w)) hrun
      rw [hcall_eq, ITree.all_map, ITree.all_map]
      refine (episodic_trial (D := max D_max 64) D.pos.2.2 (D.gates tab q) (D.reads q)
        ((hD q).trans (le_max_left _ _))).mono fun es y he => ?_
      exact ⟨he, (hs' y).1.trans hst⟩
    · exact o.elim

/-- `Comp.Trace.depth` is preserved under `QL.Machine.mute` (which erases only classical
recorder calls `.call none` and preserves all quantum events identically). -/
theorem depth_mute {Ω : Type} {ar : Arity Ω Empty} {α : Type} {D : ℕ∞}
    {t : Comp (recording ar).qsig α}
    (h : t.All fun es _ => Comp.Trace.depth nofun 0 es ≤ D) :
    (QL.Machine.mute t).All fun es _ => Comp.Trace.depth nofun 0 es ≤ D := by
  have go : ∀ {t : Comp (recording ar).qsig α} (top : ℕ) (acc : List QEvent),
      t.All (fun es _ => cohDepth (acc ++ Comp.Trace.qevents nofun top es) [] [] ≤ D) →
      (QL.Machine.mute t).All (fun es _ => cohDepth (acc ++ Comp.Trace.qevents nofun top es) [] [] ≤ D) := by
    intro t top acc ht
    fun_induction QL.Machine.mute t generalizing top acc with
    | case1 a =>
      cases ht with | done hd => exact ITree.All.done hd
    | case2 q k ih =>
      cases ht with | ask _ hk =>
        exact ih top acc (hk (0 : BitVec 0))
    | case3 o q k ih =>
      cases ht with | ask hne hk =>
        exact ITree.All.ask hne fun r => ih r top acc (hk r)
    | case4 o q k ih => exact Empty.elim o
    | case5 c q k ih =>
      cases ht with | ask hne hk =>
        exact ITree.All.ask hne fun r => ih r top acc (hk r)
    | case6 g q k ih =>
      cases ht with | ask hne hk =>
        refine ITree.All.ask hne fun r => ?_
        have hstep := ih r top (acc ++ [QEvent.act 1 (List.ofFn q)]) (by
          refine (hk r).mono fun es _ hle => ?_
          simpa [Comp.Trace.qevents, List.append_assoc] using hle)
        exact hstep.mono fun es _ hle => by
          simpa [Comp.Trace.qevents, List.append_assoc] using hle
    | case7 q k ih =>
      cases ht with | ask hne hk =>
        refine ITree.All.ask hne fun r => ?_
        have hstep := ih r top (acc ++ [QEvent.read q]) (by
          refine (hk r).mono fun es _ hle => ?_
          simpa [Comp.Trace.qevents, List.append_assoc] using hle)
        exact hstep.mono fun es _ hle => by
          simpa [Comp.Trace.qevents, List.append_assoc] using hle
    | case8 q k ih =>
      cases ht with | ask hne hk =>
        refine ITree.All.ask hne fun r => ?_
        have hstep := ih r (top + q) acc (by
          refine (hk r).mono fun es _ hle => ?_
          simpa [Comp.Trace.qevents] using hle)
        exact hstep.mono fun es _ hle => by
          simpa [Comp.Trace.qevents] using hle
    | case9 q k ih =>
      cases ht with | ask hne hk =>
        refine ITree.All.ask hne fun r => ?_
        have hstep := ih r (top - q) (acc ++ [QEvent.gone (top - q)]) (by
          refine (hk r).mono fun es _ hle => ?_
          simpa [Comp.Trace.qevents, List.append_assoc] using hle)
        exact hstep.mono fun es _ hle => by
          simpa [Comp.Trace.qevents, List.append_assoc] using hle
    | case10 q k =>
      cases ht with | ask hne _ => exact Empty.elim hne.some
  exact go 0 [] h

/-- `ITree.Rel` preserves any trace-only `ITree.All` property (in particular `depth ≤ D`). -/
theorem all_trace_of_rel {S : ITree.Sig} {α β : Type} {R : α → β → Prop}
    {P : List (ITree.Event S) → Prop} {t : ITree S α} {u : ITree S β}
    (hrel : ITree.Rel R t u) (hu : u.All fun es _ => P es) :
    t.All fun es _ => P es := by
  induction hrel generalizing P with
  | done _ =>
    cases hu with | done hp => exact ITree.All.done hp
  | ask _ ih =>
    cases hu with | ask hne hk =>
      exact ITree.All.ask hne fun r => ih r (hk r)

/-- **Combined Finite-Depth Theorem for `QL.Play.serve D` after `QL.Machine.mute`**:
Every path of `QL.Machine.mute (Comp.simulate ((QL.Play.serve D).handler r) 0 t s)` has
`Comp.Trace.depth nofun 0 es ≤ max D_max 64`. -/
theorem depth_mute_simulate_serve {D : QL.Play.Dims} {tab : List (List ℕ)} {D_max : ℕ}
    (codes : ∀ row ∈ tab, row.getD 2 0 ≤ 6)
    (hD : ∀ q, (D.gates tab q).length ≤ D_max)
    (r : QL.Play.Input.Val D) {α : Type} {t : Comp _ α}
    (hcl : t.Classical) (htot : t.Total) {s : QL.Play.State.Val D}
    (held : s.table = QL.Expand.rows (n := D.S) (5 + 1) D.ω tab) :
    (QL.Machine.mute (Comp.simulate ((QL.Play.serve D).handler r) 0 t s)).All fun es _ =>
      Comp.Trace.depth nofun 0 es ≤ (max D_max 64 : ℕ) :=
  depth_mute ((episodic_simulate_serve codes hD r hcl htot held).mono fun _ _ h => h.depth_le nofun)

end QL.MLKEMn256
