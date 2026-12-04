/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectAmplification
public import QL.MLKEMn256.MLKEMDecodableFraction

/-!
# Direct `M.body.den` → `Minimal.MLKEMLike.keyRecovery` `Problem.prob` Bridge

Connects `Comp.val` on `M.body.den` (from `MLKEMMultiEpisodeProgram.lean`,
`MLKEMDirectCircuitCompiler.lean`, and `MLKEMDirectAmplification.lean`) directly to
`Problem.prob` in `mlkem{512,768,1024}_resourceBounded_of_decodable_den`
(`MLKEMDecodableFraction.lean`):

1. **`mlkem_problem_prob_eq_body_val`**: exact equality between
   `Problem.prob (A := Minimal.MLKEMLike.keyRecovery p 256 3329) key 0 ((M.den (memOf key.publicKey)).map (Crypto.bitsOfWords _))`
   and `Comp.val ((Comp.simulate (Oracle.withCoin nofun) 0 (M.body.den r₀ w₀) []).map fun res => if wins res.1 then 1 else 0) (Ket.zero 0)`,
   where `wins w' ↔ ∀ i j, Minimal.read 256 (Crypto.bitsOfWords _ (M.result.get r₀ w' w')) i j = key.s i j`.
2. **`mlkem_problem_prob_ge_two_thirds_of_body_val`**: if `Comp.val` on `M.body.den` achieves
   `wins` with Born-rule probability `≥ 2 / 3` (e.g. `≥ 3 / 4` from `mlkem_nine_queries_ge_three_quarters`),
   then `2 / 3 ≤ Problem.prob key 0 ((M.den (memOf key.publicKey)).map (Crypto.bitsOfWords _))`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum

/-- Helper: `Comp.simulate` commutes with `ITree.map` on `Oracle.withCoin nofun`. -/
private theorem simulate_map_empty {α β : Type} (f : α → β)
    (t : Comp Arity.empty.withCoin.qsig α) (top : ℕ) (s : Transcript Arity.empty) :
    Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) top (t.map f) s =
      (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) top t s).map
        (fun x => (f x.1, x.2)) := by
  induction t generalizing top with
  | done a => rfl
  | ask e q k ih =>
    cases e with
    | call o =>
      cases o with
      | none =>
        unfold Comp.simulate
        simp only [ITree.map, Oracle.withCoin, Comp.place, Comp.rename_map, ITree.bind_map,
          ITree.map_bind]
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

/-- **Exact `Problem.prob` = `M.body.den` `Comp.val` Identity** for `Minimal.MLKEMLike.keyRecovery`:
For any `p : ParameterSet`, any `M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one]
(mlkemFullSecretWords p.rank)`, and any `key : KeyCoins p 256 3329`,
`Problem.prob` equals `Comp.val` on `M.body.den` with the exact secret-recovery indicator
`Minimal.read 256 (Crypto.bitsOfWords _ (M.result.get r₀ w' w')) = key.s`! -/
theorem mlkem_problem_prob_eq_body_val (p : Minimal.MLKEMLike.ParameterSet)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords p.rank))
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) :
    let r₀ := M.layout.readR (memOf key.publicKey)
    let w₀ := M.layout.readW (memOf key.publicKey)
    Problem.prob (A := Minimal.MLKEMLike.keyRecovery p 256 3329) key 0
      ((M.den (memOf key.publicKey)).map
        (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery p 256 3329).outLen)) =
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      (M.body.den r₀ w₀) []).map fun res =>
        if Minimal.read 256 (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery p 256 3329).outLen
            (M.result.get r₀ res.1 res.1)) = key.s
        then (1 : ℝ) else 0) (Ket.zero 0) := by
  intro r₀ w₀
  unfold Problem.prob Crypto.Lang.Main.den
  have hor : ((Minimal.MLKEMLike.keyRecovery p 256 3329).oracle key).withCoin =
      Oracle.withCoin (ar := Arity.empty) nofun :=
    congrArg Oracle.withCoin (funext fun o => nomatch o)
  rw [hor, ITree.map_map, simulate_map_empty, ITree.map_map]
  congr 1
  refine congrArg (fun g => ITree.map g _) (funext fun res => ?_)
  dsimp only [Function.comp_apply, Minimal.MLKEMLike.keyRecovery]
  by_cases heq : Minimal.read 256 (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery p 256 3329).outLen
      (M.result.get r₀ res.1 res.1)) = key.s
  · have hfa : ∀ (i : Fin p.rank) (j : Fin 256),
        Minimal.read 256 (Crypto.bitsOfWords (wordBits * 256 * (p.rank * 256))
          (M.result.get (M.layout.readR (memOf key.publicKey)) res.1 res.1)) i j = key.s i j := fun i j =>
      congrFun (congrFun heq i) j
    simp [heq, hfa, winScore]
  · have hne : ¬∀ (i : Fin p.rank) (j : Fin 256),
        Minimal.read 256 (Crypto.bitsOfWords (wordBits * 256 * (p.rank * 256))
          (M.result.get (M.layout.readR (memOf key.publicKey)) res.1 res.1)) i j = key.s i j := fun h =>
      heq (funext fun i => funext fun j => h i j)
    simp [heq, hne, winScore]

/-- **Direct `2 / 3 ≤ Problem.prob` from `M.body.den` `Comp.val`**:
Plug directly into `mlkem{512,768,1024}_resourceBounded_of_decodable_den`! -/
theorem mlkem_problem_prob_ge_two_thirds_of_body_val (p : Minimal.MLKEMLike.ParameterSet)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords p.rank))
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (hval : (2 / 3 : ℝ) ≤
      let r₀ := M.layout.readR (memOf key.publicKey)
      let w₀ := M.layout.readW (memOf key.publicKey)
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (M.body.den r₀ w₀) []).map fun res =>
          if Minimal.read 256 (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery p 256 3329).outLen
              (M.result.get r₀ res.1 res.1)) = key.s
          then (1 : ℝ) else 0) (Ket.zero 0)) :
    (2 / 3 : ℝ) ≤ Problem.prob (A := Minimal.MLKEMLike.keyRecovery p 256 3329) key 0
      ((M.den (memOf key.publicKey)).map
        (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery p 256 3329).outLen)) := by
  rw [mlkem_problem_prob_eq_body_val]
  exact hval

end QL.MLKEMn256
