/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectPlacedBridge

/-!
# Gate-Set Expansion (`Placed n 𝒢.Gate` → `Placed n Crypto.Gate` → `compileEpisode`)

Compiles any circuit `l : List (Placed n 𝒢.Gate)` over an arbitrary `GateSet` `𝒢` (such as
`P01`'s 9-gate set `QL.GateSet.nine`) into native machine gates `List (Placed n Crypto.Gate)`
and executes it directly inside `compilePlacedEpisode` (`MLKEMDirectPlacedBridge.lean`) at
`1` machine step per native gate:

1. **`expandPlaced`** & **`expandPlacedList`**: lifts a gate dictionary
   `word : ∀ g : 𝒢.Gate, List (Placed (𝒢.arity g) Crypto.Gate)` along each gate's wire embedding
   `p.qubit : Fin (𝒢.arity p.gate) → Fin n`.
2. **`expandPlacedList_length_le`**: if `∀ g, (word g).length ≤ B`, then
   `(expandPlacedList word l).length ≤ B * l.length`.
3. **`circuitOperator_expandPlacedList_phase`**: if each `word g` implements `𝒢.mat g` up to a
   unit-norm global phase `φ g` (`‖φ g‖ = 1`), then `expandPlacedList word l` implements
   `circuitOperator l` up to a single unit-norm global phase `Φ` (`‖Φ‖ = 1`), preserving **every**
   computational-basis Born-rule probability `‖(U *ᵥ Ket.zero n) x‖ ^ 2` identically!
4. **`val_compileExpandedEpisode`** & **`compileExpandedEpisode_resources`**:
   exact Born-rule semantics and cycle-accurate `Crypto.Lang` cost
   `≤ Asm.Code.allocCost n + B * l.length + 2 * n`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix
open scoped Classical

/-! ## 1. Gate-Dictionary Expansion `Placed n 𝒢.Gate → List (Placed n Crypto.Gate)` -/

/-- Expand a single `p : Placed n 𝒢.Gate` into native `Crypto.Gate`s using `word p.gate`
lifted along `p.qubit : Fin (𝒢.arity p.gate) → Fin n`. -/
@[expose] noncomputable def expandPlaced {𝒢 : GateSet} {n : ℕ}
    (word : ∀ g : 𝒢.Gate, List (Placed (Gates.arity g) Crypto.Gate))
    (p : Placed n 𝒢.Gate) : List (Placed n Crypto.Gate) :=
  (word p.gate).map (·.move p.distinct)

/-- Expand an entire `P01` circuit `l : List (Placed n 𝒢.Gate)` into native `Crypto.Gate`s. -/
@[expose] noncomputable def expandPlacedList {𝒢 : GateSet} {n : ℕ}
    (word : ∀ g : 𝒢.Gate, List (Placed (Gates.arity g) Crypto.Gate))
    (l : List (Placed n 𝒢.Gate)) : List (Placed n Crypto.Gate) :=
  l.flatMap (expandPlaced word)

theorem expandPlaced_length {𝒢 : GateSet} {n : ℕ}
    (word : ∀ g : 𝒢.Gate, List (Placed (Gates.arity g) Crypto.Gate))
    (p : Placed n 𝒢.Gate) :
    (expandPlaced word p).length = (word p.gate).length :=
  List.length_map _

theorem expandPlacedList_length_le {𝒢 : GateSet} {n B : ℕ}
    (word : ∀ g : 𝒢.Gate, List (Placed (Gates.arity g) Crypto.Gate))
    (hB : ∀ g, (word g).length ≤ B)
    (l : List (Placed n 𝒢.Gate)) :
    (expandPlacedList word l).length ≤ B * l.length := by
  induction l with
  | nil => simp [expandPlacedList]
  | cons p l ih =>
    have hcons : expandPlacedList word (p :: l) = expandPlaced word p ++ expandPlacedList word l := rfl
    rw [hcons, List.length_append, expandPlaced_length, List.length_cons]
    have h1 := hB p.gate
    have h2 : B * (l.length + 1) = B * l.length + B := by ring
    omega

/-! ## 2. Exact Circuit-Operator Identity Up to Global Phase (`‖Φ‖ = 1`) -/

theorem circuitOperator_expandPlaced {𝒢 : GateSet} {n : ℕ}
    (word : ∀ g : 𝒢.Gate, List (Placed (Gates.arity g) Crypto.Gate))
    (φ : 𝒢.Gate → ℂ)
    (hword : ∀ g, circuitOperator (word g) = φ g • Gates.Matrices.mat g)
    (p : Placed n 𝒢.Gate) :
    circuitOperator (expandPlaced word p) = φ p.gate • p.operator := by
  rw [expandPlaced, circuitOp_move p.distinct, hword p.gate]
  ext y x
  simp only [Placed.operator, onQubits, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs
  · rfl
  · simp

theorem circuitOperator_expandPlacedList_phase {𝒢 : GateSet} {n : ℕ}
    (word : ∀ g : 𝒢.Gate, List (Placed (Gates.arity g) Crypto.Gate))
    (φ : 𝒢.Gate → ℂ)
    (hnorm : ∀ g, ‖φ g‖ = 1)
    (hword : ∀ g, circuitOperator (word g) = φ g • Gates.Matrices.mat g)
    (l : List (Placed n 𝒢.Gate)) :
    ∃ Φ : ℂ, ‖Φ‖ = 1 ∧ circuitOperator (expandPlacedList word l) = Φ • circuitOperator l := by
  induction l with
  | nil =>
    exact ⟨1, by simp, by simp [expandPlacedList, circuitOperator]⟩
  | cons p l ih =>
    rcases ih with ⟨Φ, hΦ, hop⟩
    refine ⟨Φ * φ p.gate, by rw [norm_mul, hΦ, hnorm, mul_one], ?_⟩
    have hcons : expandPlacedList word (p :: l) = expandPlaced word p ++ expandPlacedList word l := rfl
    rw [hcons, circuitOp_append, hop, circuitOperator_expandPlaced word φ hword p, circuitOperator,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-! ## 3. Exact Born-Rule & Cycle-Accurate `Crypto.Lang` Resources for Expanded Circuits -/

/-- **Exact Born-Rule Invariance Under Gate-Set Expansion**:
Executing `expandPlacedList word l` inside `compilePlacedEpisode` produces the **exact same**
computational-basis Born-rule distribution as `circuitOperator l *ᵥ Ket.zero n` (global phase
cancels identically inside `‖·‖ ^ 2`). -/
theorem val_compileExpandedEpisode {R : Lang.Ctx} {𝒢 : GateSet} (n : ℕ) (hn : 0 < n)
    (word : ∀ g : 𝒢.Gate, List (Placed (Gates.arity g) Crypto.Gate))
    (φ : 𝒢.Gate → ℂ) (hnorm : ∀ g, ‖φ g‖ = 1)
    (hword : ∀ g, circuitOperator (word g) = φ g • Gates.Matrices.mat g)
    (l : List (Placed n 𝒢.Gate)) (rc : R.Val) (w : Fin n → Crypto.Word)
    (f : (Fin n → Crypto.Word) → ℝ) :
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((compilePlacedEpisode (R := R) n hn (expandPlacedList word l)).den rc (w, ())) []).map
      fun res => f res.1.1) (Ket.zero 0) =
    ∑ x : BitVec n, ‖(circuitOperator l *ᵥ Ket.zero n) x‖ ^ 2 *
      f (fun i => bitW (x.getLsbD i.val)) := by
  refine (val_compilePlacedEpisode (R := R) n hn (expandPlacedList word l) rc w f).trans ?_
  obtain ⟨Φ, hΦ, hop⟩ := circuitOperator_expandPlacedList_phase word φ hnorm hword l
  rw [hop]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, hΦ, one_mul]

/-- **Cycle-Accurate `Crypto.Lang` Cost & Depth Certificate for Any Expanded `P01` Circuit**:
If every gate in `𝒢` expands to at most `B` native `Crypto.Gate`s, then `compilePlacedEpisode`
executes `l : List (Placed n 𝒢.Gate)` with:
- Coherent depth: `EpisodicTrace (B * l.length)`
- Ancillas: `= n`
- Stack: `= 0`, Hosted space: `= Asm.Code.allocSpace n`
- Exact `Stmt.cost ≤ Asm.Code.allocCost n + B * l.length + 2 * n`. -/
theorem compileExpandedEpisode_resources {R : Lang.Ctx} {𝒢 : GateSet} {b B : ℕ}
    (n : ℕ) (hn : 0 < n)
    (word : ∀ g : 𝒢.Gate, List (Placed (Gates.arity g) Crypto.Gate))
    (hB : ∀ g, (word g).length ≤ B)
    (l : List (Placed n 𝒢.Gate)) (p : Prices (Adjoin Empty) Empty) (E : Env) (A : Bounds)
    {wrest : List Loc} (hQ : E.Q = [.mem (.lit 0)]) (hW : E.W = .mem (.lit b) :: wrest)
    (rc : R.Val) (w : Ctx.Val [.data (.vec n .one)]) :
    let ep := compilePlacedEpisode (R := R) n hn (expandPlacedList word l)
    (ep.den rc w).All (fun es _ => EpisodicTrace (B * l.length) es) ∧
    ep.ancillas = n ∧
    ep.stack = 0 ∧
    ep.hosted = Asm.Code.allocSpace n ∧
    ep.cost p E A ≤ Asm.Code.allocCost n + B * l.length + 2 * n := by
  have hlen := expandPlacedList_length_le word hB l
  obtain ⟨hepi, hanc, hst, hho, hcost⟩ :=
    compilePlacedEpisode_resources (R := R) n hn (expandPlacedList word l) p E A hQ hW rc w
  refine ⟨hepi.mono fun _ _ h => episodicTrace_mono hlen h, hanc, hst, hho, ?_⟩
  omega

end QL.MLKEMn256
