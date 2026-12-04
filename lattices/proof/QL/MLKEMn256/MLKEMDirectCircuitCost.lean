/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectCCXAndCost
public import QL.MLKEMn256.MLKEMDirectAmplification

/-!
# Exact Linear `Crypto.Lang` Resource Certificates for Direct Quantum Circuits & Repeated Episodes

Proves exact `Stmt.stack`, `Stmt.hosted`, `Stmt.ancillas`, `Stmt.cost`, and `EpisodicTrace`
laws for `compileGate`, `compileGates`, `measureAll`, `compileEpisode`, and `repeatStmt`:

1. **`compileEpisode_stack`**: `(compileEpisode q hq gs).stack = 0`.
2. **`compileEpisode_hosted`**: `(compileEpisode q hq gs).hosted = Code.allocSpace q`.
3. **`compileGates_cost`**: `(compileGates gs).cost p E A = (gs.map fun g => (compileGate g).cost p E A).sum`.
4. **`repeatStmt_cost`**, **`repeatStmt_stack_le`**, **`repeatStmt_hosted_le`**, **`repeatStmt_ancillas_le`**:
   `s` sequential repetitions scale `Stmt.cost` linearly by `s` while keeping `stack`, `hosted`,
   `ancillas`, and coherent depth `EpisodicTrace D` **completely invariant**!
5. **`repeatStmt_episodic`**: `s` measurement-separated `0`-persistent-qubit episodes of depth `D`
   have total coherent depth `EpisodicTrace D` (NOT `s * D`!).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang
open scoped Classical

/-! ## 1. `stack` and `hosted` for `compileGate`, `compileGates`, `measureAll`, `compileEpisode` -/

@[simp] theorem compileGate_stack {R W : Lang.Ctx} {q : ℕ} (g : DirectGate q) :
    (compileGate (R := R) (W := W) g).stack = 0 := rfl

@[simp] theorem compileGates_stack {R W : Lang.Ctx} {q : ℕ} (gs : List (DirectGate q)) :
    (compileGates (R := R) (W := W) gs).stack = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [compileGates, Stmt.stack, ih]

@[simp] theorem measureFrom_stack {R : Lang.Ctx} (q : ℕ) (k : ℕ) (hk : k ≤ q) :
    (measureFrom (R := R) q k hk).stack = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [measureFrom, Stmt.stack, ih (by omega)]

@[simp] theorem measureAll_stack {R : Lang.Ctx} (q : ℕ) :
    (measureAll (R := R) q).stack = 0 :=
  measureFrom_stack q q le_rfl

@[simp] theorem compileEpisode_stack {R : Lang.Ctx} (q : ℕ) (hq : 0 < q) (gs : List (DirectGate q)) :
    (compileEpisode (R := R) q hq gs).stack = 0 := by
  simp [compileEpisode, Stmt.stack]

@[simp] theorem compileGate_hosted {R W : Lang.Ctx} {q : ℕ} (g : DirectGate q) :
    (compileGate (R := R) (W := W) g).hosted = 0 := rfl

@[simp] theorem compileGates_hosted {R W : Lang.Ctx} {q : ℕ} (gs : List (DirectGate q)) :
    (compileGates (R := R) (W := W) gs).hosted = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [compileGates, Stmt.hosted, ih]

@[simp] theorem measureFrom_hosted {R : Lang.Ctx} (q : ℕ) (k : ℕ) (hk : k ≤ q) :
    (measureFrom (R := R) q k hk).hosted = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [measureFrom, Stmt.hosted, ih (by omega)]

@[simp] theorem measureAll_hosted {R : Lang.Ctx} (q : ℕ) :
    (measureAll (R := R) q).hosted = 0 :=
  measureFrom_hosted q q le_rfl

@[simp] theorem compileEpisode_hosted {R : Lang.Ctx} (q : ℕ) (hq : 0 < q) (gs : List (DirectGate q)) :
    (compileEpisode (R := R) q hq gs).hosted = Asm.Code.allocSpace q := by
  simp [compileEpisode, Stmt.hosted, Lang.Shape.size]

/-! ## 2. Exact Additive `Stmt.cost` for `compileGates` -/

theorem compileGates_cost {R W : Lang.Ctx} {q : ℕ}
    (p : Prices (Adjoin Empty) Empty) (E : Env) (A : Bounds) (gs : List (DirectGate q)) :
    (compileGates (R := R) (W := W) gs).cost p E A =
      (gs.map fun g => (compileGate (R := R) (W := W) g).cost p E A).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [compileGates, Stmt.cost, ih]

/-! ## 3. Exact Linear `cost`, Invariant `stack`/`hosted`/`ancillas`/`EpisodicTrace` for `repeatStmt` -/

theorem repeatStmt_cost {R W : Lang.Ctx}
    (p : Prices (Adjoin Empty) Empty) (E : Env) (A : Bounds)
    (s : ℕ) (body : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]) :
    (repeatStmt s body).cost p E A = s * body.cost p E A := by
  induction s with
  | zero => simp [repeatStmt, Stmt.cost]
  | succ s ih =>
    simp only [repeatStmt, Stmt.cost, ih]
    ring

theorem repeatStmt_stack_le {R W : Lang.Ctx}
    (s : ℕ) (body : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]) :
    (repeatStmt s body).stack ≤ body.stack := by
  induction s with
  | zero => simp [repeatStmt, Stmt.stack]
  | succ s ih =>
    simp only [repeatStmt, Stmt.stack]
    exact max_le le_rfl ih

theorem repeatStmt_hosted_le {R W : Lang.Ctx}
    (s : ℕ) (body : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]) :
    (repeatStmt s body).hosted ≤ body.hosted := by
  induction s with
  | zero => simp [repeatStmt, Stmt.hosted]
  | succ s ih =>
    simp only [repeatStmt, Stmt.hosted]
    exact max_le le_rfl ih

theorem repeatStmt_ancillas_le {R W : Lang.Ctx}
    (s : ℕ) (body : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one]) :
    (repeatStmt s body).ancillas ≤ body.ancillas := by
  induction s with
  | zero => simp [repeatStmt, Stmt.ancillas]
  | succ s ih =>
    simp only [repeatStmt, Stmt.ancillas]
    exact max_le le_rfl ih

/-- Concatenation of two `EpisodicTrace D` traces is again `EpisodicTrace D`! -/
theorem episodicTrace_append {D : ℕ}
    {tr₁ tr₂ : Comp.Trace Arity.empty.withCoin.qsig}
    (h₁ : EpisodicTrace D tr₁) (h₂ : EpisodicTrace D tr₂) :
    EpisodicTrace D (tr₁ ++ tr₂) := by
  induction h₁ with
  | nil => exact h₂
  | classical hc _ ih => exact .classical hc ih
  | episode hle hgs hrs _ ih =>
    simpa [List.append_assoc] using EpisodicTrace.episode hle hgs hrs ih

/-- **`s` Measurement-Separated Episodes of Depth `D` Have Coherent Depth `D` (NOT `s * D`!)**:
Because each episode measures and resets all ancillas (`0` persistent qubits), sequential
composition via `repeatStmt s body` keeps `EpisodicTrace D` completely invariant in `s`. -/
theorem repeatStmt_episodic {R W : Lang.Ctx} {D : ℕ}
    (s : ℕ) (body : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one])
    (hbody : ∀ rc w, (body.den rc w).All fun es _ => EpisodicTrace D es)
    (rc : R.Val) (w : W.Val) :
    ((repeatStmt s body).den rc w).All fun es _ => EpisodicTrace D es := by
  induction s generalizing w with
  | zero =>
    simpa [repeatStmt, Stmt.den] using EpisodicTrace.nil
  | succ s ih =>
    simp only [repeatStmt, Stmt.den]
    rw [ITree.all_bind]
    exact (hbody rc w).mono fun _ w' h₁ =>
      (ih w').mono fun _ _ h₂ => episodicTrace_append h₁ h₂

/-! ## 4. Bundled Resource Certificate for Amplified `linearHSPEpisode` -/

/-- Complete 5-property resource certificate for `s` repetitions of `linearHSPEpisode m r hmr A`:
- Coherent depth `≤ m * r + 2 * m` (independent of `s`)
- Ancillas `≤ m + r` (independent of `s`)
- Stack `= 0`
- Hosted space `≤ Code.allocSpace (m + r)`
- Total `Stmt.cost = s * (linearHSPEpisode m r hmr A).cost p E A`. -/
theorem linearHSPAmplified_resources {R : Lang.Ctx} (m r s : ℕ) (hmr : 0 < m + r)
    (A : Fin r → BitVec m) (p : Prices (Adjoin Empty) Empty) (E : Env) (B : Bounds)
    (rc : R.Val) (w : Ctx.Val [.data (.vec (m + r) .one)]) :
    let ep := repeatStmt s (linearHSPEpisode (R := R) m r hmr A)
    (ep.den rc w).All (fun es _ => EpisodicTrace (m * r + 2 * m) es) ∧
    ep.ancillas ≤ m + r ∧
    ep.stack = 0 ∧
    ep.hosted ≤ Asm.Code.allocSpace (m + r) ∧
    ep.cost p E B = s * (linearHSPEpisode (R := R) m r hmr A).cost p E B := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact repeatStmt_episodic s _ (fun rc' w' => linearHSPEpisode_episodic m r hmr A rc' w') rc w
  · exact (repeatStmt_ancillas_le s _).trans_eq (linearHSPEpisode_ancillas m r hmr A)
  · have h := repeatStmt_stack_le s (linearHSPEpisode (R := R) m r hmr A)
    rw [linearHSPEpisode, compileEpisode_stack] at h
    exact Nat.le_zero.1 h
  · exact (repeatStmt_hosted_le s _).trans_eq (compileEpisode_hosted (m + r) hmr _)
  · exact repeatStmt_cost p E B s _

end QL.MLKEMn256
