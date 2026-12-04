/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMFilterVerify
public import PaperDefs.P01.MLKEMConcrete
import Crypto.Spec.Solves
import Crypto.Asm.Sound

/-!
# Direct `Crypto.Lang.Main` → `Minimal.MLKEMLike.keyRecovery` & `ResourceBoundedMLKEMKeyRecovery` Bridge

Connects ANY executable `Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords p.rank)`
program `M` directly to the exact `Minimal.MLKEMLike.keyRecovery p 256 3329` success probability
and `QL.MLKEMConcrete.ResourceBoundedMLKEMKeyRecovery p`:

1. **`mlkem_main_computes`**: proves `M.code.assemble.Computes` on `[256, p.rank]` with `w = 0`,
   computation `fun l => M.den (memOf l)`, and exact time `M.code.overhead + (wt 256 + wt p.rank) + M.cost p`.
2. **`mlkem_successProb_eq_main_den`**: proves that for EVERY `key : KeyCoins p 256 3329` and
   `T ≥ M.code.overhead + (wt 256 + wt p.rank) + M.cost Arity.empty.withCoin.prices`,
   ```lean
   (Minimal.MLKEMLike.keyRecovery p 256 3329).successProb M.code.assemble [256, p.rank] T key =
     Problem.prob (A := Minimal.MLKEMLike.keyRecovery p 256 3329) key 0
       ((M.den (memOf key.publicKey)).map (Crypto.bitsOfWords _))
   ```
3. **`mlkem_resourceBounded_of_main_den`**: lifts ANY `M` with episodic coherent depth `D` and
   `M.den` success probability `≥ 2/3` on all but `1/16` of keys directly into a full
   `QL.MLKEMConcrete.ResourceBoundedMLKEMKeyRecovery p` proof with **concrete literal `T`**
   (no `exists_runsTwice`, no existential `c`, no `Long.Prompt`)!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm QL.Minimal

/-- Exact `Prog.Computes` certificate for ANY `Crypto.Lang.Main` program `M` on `[256, d]`
with `0` initial qubits and `mlkemFullSecretWords d` output words. -/
theorem mlkem_main_computes (d : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords d)) :
    M.code.assemble.Computes Arity.empty.withCoin.qsig [256, d] 0
      (fun l => M.den (memOf l))
      (fun price => M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost price) := by
  refine .count <| Code.computes_assemble
    (M := inMemory (.Ico M.readOnly M.memory) M.body.hosted)
    (show [256, d].length ≤ 4 by simp)
    (fun _ => Nat.zero_le _)
    fun price l _ => ?_
  have hrun := M.runs (C := .start [256, d] l) rfl (by simp) le_rfl price
  have hrun' := hrun.mono fun _ D k h =>
    show _ = D.words (mlkemFullSecretWords d) ∧
        M.code.overhead + 0 + ([256, d].map Prog.wt).sum + k ≤
        M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost price by
      refine ⟨h.1.1, ?_⟩
      simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
      have := h.1.2; omega
  have hq : Crypto.Lang.numQubits ([.vec 0 .one] : List Crypto.Lang.Shape) = 0 := rfl
  rw [hq] at hrun'
  simpa only [Comp.place, Comp.placement_id, Comp.rename_id, Prog.mem_start] using hrun'

/-- Exact `Prog.Within` certificate for ANY `Crypto.Lang.Main` program `M` on `[256, d]`
at any `T ≥ M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost Arity.empty.withCoin.prices`. -/
theorem mlkem_main_within (d T : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords d))
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost Arity.empty.withCoin.prices ≤ T) :
    M.code.assemble.Within Arity.empty.withCoin [256, d] 0 T := by
  have hw : M.code.assemble.Within Arity.empty.withCoin [256, d] 0
      (M.code.overhead + 0 + ([256, d].map Prog.wt).sum + M.cost Arity.empty.withCoin.prices) := by
    refine Code.within_assemble (ar := Arity.empty.withCoin)
      (M := inMemory (.Ico M.readOnly M.memory) M.body.hosted)
      (t := fun l => M.den (memOf l))
      (show [256, d].length ≤ 4 by simp) fun l _ => ?_
    have hrun := M.runs (C := .start [256, d] l) rfl (by simp) le_rfl Arity.empty.withCoin.prices
    have hq : Crypto.Lang.numQubits ([.vec 0 .one] : List Crypto.Lang.Shape) = 0 := rfl
    rw [hq] at hrun
    simpa only [Comp.place, Comp.placement_id, Comp.rename_id, Prog.mem_start] using
      hrun.mono fun _ _ _ h => h.1.2
  refine hw.mono ?_
  simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
  omega

/-- The exact number of words in `(Minimal.MLKEMLike.keyRecovery p 256 3329).outLen` equals
`mlkemFullSecretWords p.rank`. -/
theorem mlkem_words_outLen (p : Minimal.MLKEMLike.ParameterSet) :
    Crypto.words (Minimal.MLKEMLike.keyRecovery p 256 3329).outLen = mlkemFullSecretWords p.rank := by
  simp only [Crypto.words, Crypto.wordBits, mlkemFullSecretWords]
  omega

/-- **Exact `Minimal.MLKEMLike.keyRecovery.successProb` = `M.den` Bridge**:
For EVERY `key : KeyCoins p 256 3329` and EVERY `M : Crypto.Lang.Main` with
`T ≥ M.code.overhead + (Prog.wt 256 + Prog.wt p.rank) + M.cost Arity.empty.withCoin.prices`,
the machine-level `successProb` of `M.code.assemble` equals the denotational `Problem.prob`
of `(M.den (memOf key.publicKey)).map (Crypto.bitsOfWords _)`. -/
theorem mlkem_successProb_eq_main_den (p : Minimal.MLKEMLike.ParameterSet) (T : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords p.rank))
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt p.rank) + M.cost Arity.empty.withCoin.prices ≤ T)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) :
    (Minimal.MLKEMLike.keyRecovery p 256 3329).successProb M.code.assemble [256, p.rank] T key =
      Problem.prob (A := Minimal.MLKEMLike.keyRecovery p 256 3329) key 0
        ((M.den (memOf key.publicKey)).map
          (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery p 256 3329).outLen)) := by
  rw [Problem.successProb_eq]
  have hcomp := mlkem_main_computes p.rank M
  have hwith := mlkem_main_within p.rank T M hT
  have hwords : Crypto.words (Minimal.MLKEMLike.keyRecovery p 256 3329).outLen ≤
      mlkemFullSecretWords p.rank := (mlkem_words_outLen p).le
  have htimed := hcomp.timed_eq (ar := Arity.empty.withCoin) hwith (input := key.publicKey)
    trivial (p := Arity.empty.withCoin.prices) hT hwords
  exact congrArg (Problem.prob (A := Minimal.MLKEMLike.keyRecovery p 256 3329) key 0) htimed

/-- **Direct End-to-End `ResourceBoundedMLKEMKeyRecovery` Constructor**:
Any `Crypto.Lang.Main` quantum program `M` with finite episodic coherent depth `D` and
`M.den` winning probability `≥ 2/3` on all but `1/16` of keys yields a complete, closed
`QL.MLKEMConcrete.ResourceBoundedMLKEMKeyRecovery p` with **concrete literal time `T`**
(zero `exists_runsTwice`, zero existential `c`). -/
theorem mlkem_resourceBounded_of_main_den (p : Minimal.MLKEMLike.ParameterSet) (D T : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords p.rank))
    (hepisodic : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace D es)
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt p.rank) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hden : Minimal.ForAllButFraction (2 ^ (-(256 : ℝ) / 2 ^ 6)) fun key : Minimal.MLKEMLike.KeyCoins p 256 3329 =>
      2 / 3 ≤ Problem.prob (A := Minimal.MLKEMLike.keyRecovery p 256 3329) key 0
        ((M.den (memOf key.publicKey)).map
          (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery p 256 3329).outLen))) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery p 256 3329).ar.withCoin [256, p.rank]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery p 256 3329)
        (told := [256, p.rank]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) := by
  refine ⟨M.code.assemble, M.body.ancillas, ?_, ?_⟩
  · have huses := main_uses_of_episodic_mlkem p.rank D M hepisodic
    exact Prog.Uses.intro (mlkem_main_within p.rank T M hT)
      huses.qubits
      (huses.space.imp fun _ hs => hs.trans (Nat.cast_le.2 hT))
      huses.queries
      huses.depth
  · show Minimal.ForAllButFraction (2 ^ (-(256 : ℝ) / 2 ^ 6)) fun key =>
      2 / 3 ≤ (Minimal.MLKEMLike.keyRecovery p 256 3329).successProb M.code.assemble [256, p.rank] T key
    simpa only [mlkem_successProb_eq_main_den p T M hT] using hden

end QL.MLKEMn256
