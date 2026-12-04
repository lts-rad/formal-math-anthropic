/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectUncompute

/-!
# Universal Reversible Boolean Straight-Line Program (`BoolSLP`) → `DirectGate` Compiler

Compiles arbitrary classical reversible boolean straight-line programs (`{NOT, XOR, AND-XOR}`,
i.e., Toffoli-universal classical logic) 1-to-1 into `DirectGate q` circuits with:

1. **`compileBoolGate`** & **`compileBoolSLP`**: 1-to-1 compilation into `{X, CNOT, CCX}` with
   exact length `(compileBoolSLP prog).length = prog.length` and `IsSelfInverseGates`.
2. **`compileBoolGate_mulVec`** & **`unitaryOfGates_compileBoolSLP_mulVec`**:
   exact permutation semantics `(unitaryOfGates (compileBoolSLP prog) *ᵥ ψ) y = ψ (evalBoolSLP prog.reverse y)`.
3. **`evalBoolSLP_reverse_self`**: exact classical uncomputation `evalBoolSLP prog.reverse (evalBoolSLP prog v) = v`.
4. **`compileBennettBoolOracle`**: Bennett's trick (`compute ++ copy ++ compute.reverse`) turns
   any classical `BoolSLP` computing `f(x)` into ancillas (leaving `x` and `z` untouched) into a
   clean, garbage-free unitary oracle `|x, z, 0⟩ ↦ |x, z ⊕ f(x), 0⟩` of exact length
   `2 * prog.length + r` and exact `Crypto.Lang` cost `Asm.Code.allocCost q + (2 * prog.length + r) + 2 * q`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum Matrix
open scoped Classical

/-! ## 1. Universal Reversible Boolean Straight-Line Programs (`BoolGate` / `BoolSLP`) -/

/-- A single reversible classical boolean gate on `q` bits (`NOT`, `CNOT`, `Toffoli`). -/
inductive BoolGate (q : ℕ) where
  | not (t : Fin q) : BoolGate q
  | xor (c t : Fin q) (hne : c ≠ t) : BoolGate q
  | andXor (c₁ c₂ t : Fin q) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) : BoolGate q

/-- Exact classical bit-vector action of a `BoolGate q`. -/
@[expose] def evalBoolGate {q : ℕ} : BoolGate q → BitVec q → BitVec q
  | .not t, v => toggleBit v t.val
  | .xor c t _, v => if v.getLsbD c.val then toggleBit v t.val else v
  | .andXor c₁ c₂ t _ _ _, v =>
      if v.getLsbD c₁.val && v.getLsbD c₂.val then toggleBit v t.val else v

/-- Exact classical evaluation of a straight-line program (left-to-right). -/
@[expose] def evalBoolSLP {q : ℕ} : List (BoolGate q) → BitVec q → BitVec q
  | [], v => v
  | g :: gs, v => evalBoolSLP gs (evalBoolGate g v)

/-- 1-to-1 compilation of a `BoolGate q` into a `DirectGate q` (`X`, `CNOT`, `CCX`). -/
@[expose] def compileBoolGate {q : ℕ} : BoolGate q → DirectGate q
  | .not t => directX t
  | .xor c t hne => directCNOT c t hne
  | .andXor c₁ c₂ t h12 h1t h2t => directCCX c₁ c₂ t h12 h1t h2t

/-- 1-to-1 compilation of a `BoolSLP` into a `List (DirectGate q)`. -/
@[expose] def compileBoolSLP {q : ℕ} (prog : List (BoolGate q)) : List (DirectGate q) :=
  prog.map compileBoolGate

@[simp] theorem compileBoolSLP_length {q : ℕ} (prog : List (BoolGate q)) :
    (compileBoolSLP prog).length = prog.length :=
  List.length_map _

theorem compileBoolGate_sq {q : ℕ} (g : BoolGate q) :
    (compileBoolGate g).mat * (compileBoolGate g).mat = 1 := by
  cases g with
  | not t => exact directX_sq t
  | xor c t hne => exact directCNOT_sq c t hne
  | andXor c₁ c₂ t h12 h1t h2t => exact directCCX_sq c₁ c₂ t h12 h1t h2t

theorem compileBoolSLP_isSelfInverse {q : ℕ} (prog : List (BoolGate q)) :
    IsSelfInverseGates (compileBoolSLP prog) := by
  intro dg hdg
  rcases List.mem_map.1 hdg with ⟨g, _, rfl⟩
  exact compileBoolGate_sq g

/-! ## 2. Exact Classical & Unitary Permutation Semantics -/

theorem evalBoolGate_involutive {q : ℕ} (g : BoolGate q) (v : BitVec q) :
    evalBoolGate g (evalBoolGate g v) = v := by
  cases g with
  | not t => exact toggleBit_toggleBit v t.val
  | xor c t hne =>
    dsimp only [evalBoolGate]
    cases hvc : v.getLsbD c.val
    · simp only [Bool.false_eq_true, ↓reduceIte, hvc]
    · simp only [↓reduceIte]
      have hc : (toggleBit v t.val).getLsbD c.val = true := by
        rw [getLsbD_toggleBit v t.val c.val t.isLt c.isLt,
          ite_eq_right (fun h => absurd (Fin.ext h) hne), hvc]
      rw [hc]; simp only [↓reduceIte, toggleBit_toggleBit]
  | andXor c₁ c₂ t h12 h1t h2t =>
    dsimp only [evalBoolGate]
    cases hvc : (v.getLsbD c₁.val && v.getLsbD c₂.val)
    · simp only [Bool.false_eq_true, ↓reduceIte, hvc]
    · simp only [↓reduceIte]
      have hc1 : (toggleBit v t.val).getLsbD c₁.val = v.getLsbD c₁.val := by
        rw [getLsbD_toggleBit v t.val c₁.val t.isLt c₁.isLt,
          ite_eq_right (fun h => absurd (Fin.ext h) h1t)]
      have hc2 : (toggleBit v t.val).getLsbD c₂.val = v.getLsbD c₂.val := by
        rw [getLsbD_toggleBit v t.val c₂.val t.isLt c₂.isLt,
          ite_eq_right (fun h => absurd (Fin.ext h) h2t)]
      rw [hc1, hc2, hvc]; simp only [↓reduceIte, toggleBit_toggleBit]

theorem evalBoolSLP_append {q : ℕ} (p₁ p₂ : List (BoolGate q)) (v : BitVec q) :
    evalBoolSLP (p₁ ++ p₂) v = evalBoolSLP p₂ (evalBoolSLP p₁ v) := by
  induction p₁ generalizing v with
  | nil => rfl
  | cons g gs ih => exact ih (evalBoolGate g v)

theorem evalBoolSLP_reverse_self {q : ℕ} (prog : List (BoolGate q)) (v : BitVec q) :
    evalBoolSLP prog.reverse (evalBoolSLP prog v) = v := by
  induction prog generalizing v with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalBoolSLP, List.reverse_cons, evalBoolSLP_append]
    rw [ih, evalBoolGate_involutive]

theorem compileBoolGate_mulVec {q : ℕ} (g : BoolGate q) (ψ : Ket q) (y : BitVec q) :
    ((compileBoolGate g).mat *ᵥ ψ) y = ψ (evalBoolGate g y) := by
  cases g with
  | not t => exact directX_mulVec t ψ y
  | xor c t hne => exact directCNOT_mulVec c t hne ψ y
  | andXor c₁ c₂ t h12 h1t h2t => exact directCCX_mulVec c₁ c₂ t h12 h1t h2t ψ y

/-- **Exact Unitary Action of `compileBoolSLP prog`**:
`(unitaryOfGates (compileBoolSLP prog) *ᵥ ψ) y = ψ (evalBoolSLP prog.reverse y)`.
In particular, on a basis state `|v⟩`, `U |v⟩ = |evalBoolSLP prog v⟩`! -/
theorem unitaryOfGates_compileBoolSLP_mulVec {q : ℕ} (prog : List (BoolGate q))
    (ψ : Ket q) (y : BitVec q) :
    (unitaryOfGates (compileBoolSLP prog) *ᵥ ψ) y = ψ (evalBoolSLP prog.reverse y) := by
  induction prog generalizing ψ y with
  | nil => simp [compileBoolSLP, evalBoolSLP]
  | cons g gs ih =>
    change (unitaryOfGates (compileBoolGate g :: compileBoolSLP gs) *ᵥ ψ) y = _
    rw [unitaryOfGates_cons, ← Matrix.mulVec_mulVec, ih, compileBoolGate_mulVec,
      List.reverse_cons, evalBoolSLP_append]
    rfl

/-- Basis-ket action: `unitaryOfGates (compileBoolSLP prog)` maps `|v⟩` to `|evalBoolSLP prog v⟩`. -/
theorem unitaryOfGates_compileBoolSLP_basis {q : ℕ} (prog : List (BoolGate q))
    (v y : BitVec q) :
    (unitaryOfGates (compileBoolSLP prog) *ᵥ (Pi.single v (1 : ℂ) : Ket q)) y =
      (Pi.single (evalBoolSLP prog v) (1 : ℂ) : Ket q) y := by
  rw [unitaryOfGates_compileBoolSLP_mulVec]
  simp only [Pi.single_apply]
  congr 1
  exact propext ⟨fun h => by
      have h1 := congrArg (evalBoolSLP prog) h
      have h2 : evalBoolSLP prog (evalBoolSLP prog.reverse y) = y := by
        simpa using evalBoolSLP_reverse_self prog.reverse y
      rw [h2] at h1
      exact h1,
    fun h => by rw [h, evalBoolSLP_reverse_self]⟩

/-! ## 3. Exact Bennett Oracle Construction for Arbitrary `BoolSLP`s -/

/-- Copy `r` bits from wire positions `src j` into `dst j` via `r` `CNOT` gates. -/
@[expose] def compileCopyWires {q r : ℕ} (src dst : Fin r → Fin q)
    (hdisj : ∀ j, src j ≠ dst j) : List (DirectGate q) :=
  (List.finRange r).map fun j => directCNOT (src j) (dst j) (hdisj j)

@[simp] theorem compileCopyWires_length {q r : ℕ} (src dst : Fin r → Fin q)
    (hdisj : ∀ j, src j ≠ dst j) :
    (compileCopyWires src dst hdisj).length = r := by
  simp [compileCopyWires]

/-- **Bennett Reversible Oracle for any `BoolSLP`**:
`compute ++ copy ++ compute.reverse`, with exact length `2 * prog.length + r`. -/
@[expose] def compileBennettBoolOracle {q r : ℕ} (prog : List (BoolGate q))
    (src dst : Fin r → Fin q) (hdisj : ∀ j, src j ≠ dst j) : List (DirectGate q) :=
  bennettOracle (compileBoolSLP prog) (compileCopyWires src dst hdisj)

@[simp] theorem compileBennettBoolOracle_length {q r : ℕ} (prog : List (BoolGate q))
    (src dst : Fin r → Fin q) (hdisj : ∀ j, src j ≠ dst j) :
    (compileBennettBoolOracle prog src dst hdisj).length = 2 * prog.length + r := by
  simp [compileBennettBoolOracle, bennettOracle_length]

/-- **Exact Closed-Form `Crypto.Lang` Cost of a Bennett-Compiled `BoolSLP` Episode**:
`Asm.Code.allocCost q + (2 * prog.length + r) + 2 * q` (cycle-accurate!). -/
theorem compileBennettBoolOracle_episode_cost {R : Lang.Ctx} {b : ℕ} {q r : ℕ} (hq : 0 < q)
    (prog : List (BoolGate q)) (src dst : Fin r → Fin q) (hdisj : ∀ j, src j ≠ dst j)
    (p : Prices (Adjoin Empty) Empty) (E : Env) (A : Bounds)
    {wrest : List Loc} (hQ : E.Q = [.mem (.lit 0)]) (hW : E.W = .mem (.lit b) :: wrest) :
    (compileEpisode (R := R) q hq (compileBennettBoolOracle prog src dst hdisj)).cost p E A =
      Asm.Code.allocCost q + (2 * prog.length + r) + 2 * q := by
  rw [compileEpisode_cost_closed_form q hq _ p E A hQ hW, compileBennettBoolOracle_length]

end QL.MLKEMn256
