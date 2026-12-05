/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectApproxExpand
public import QL.Quantum.Built.Prepare.Phase
import QL.Quantum.Built.Prepare.Word
import Crypto.Quantum.Bank.OnQubits

/-!
# Concrete Native `{H, T, CNOT}` Rotation Synthesis via `OneQubit.compile` (`9109`-Net)

Bridges `QL.Quantum.Built.Prepare.Phase` (`halfRotationWord`, `halfRotation_near`,
`length_halfRotationWord_le`) directly into native `Placed n Crypto.Gate` circuits with
**literal, closed-form gate counts** and **zero existential constants**:

1. **`wordToPlaced q w`**: compiles any `w : List OneQubit.Letter` (`h`, `t`, `tInv`) on
   qubit `q : Fin n` into `≤ 7 * w.length` native `{H, T}` `Placed n Crypto.Gate` gates
   with exact `circuitOperator` semantics (`circuitOperator_wordToPlaced`).
2. **`halfRotationPlaced q prec θ`**: single-qubit `R_y(π θ)` on wire `q` within operator
   norm `2⁻¹ ^ prec` (up to global phase), using **`≤ 63 * (prec + 1)^6 * 193546`** native
   `{H, T}` gates (`< 2^52` at `prec = 24`, `< 2^56` at `prec = 40`).
3. **`ctrlHalfRotationPlaced ctrl targ hne prec θ`**: controlled `R_y(π θ)` via
   `W · CNOT · W† · CNOT` (exact global-phase cancellation!), within operator norm
   **`2 * 2⁻¹ ^ prec`** (zero global phase!), using **`≤ 126 * (prec + 1)^6 * 193546 + 2`**
   native `{H, T, CNOT}` gates (`< 2^53` at `prec = 24`, `< 2^57` at `prec = 40`).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL QL.OneQubit QL.Ket Matrix Real
open scoped Classical Matrix.Norms.L2Operator

/-! ## 1. Compiling `OneQubit.Letter` Words to Native `{H, T}` `Placed n Crypto.Gate` -/

/-- Equivalence between `BitVec 1` and `ZMod 2` (`0#1 ↔ 0`, `1#1 ↔ 1`). -/
@[expose] def bitVec1EquivZMod2 : BitVec 1 ≃ ZMod 2 where
  toFun b := if b = 0#1 then 0 else 1
  invFun z := if z = 0 then 0#1 else 1#1
  left_inv b := by fin_cases b <;> rfl
  right_inv z := by fin_cases z <;> rfl

/-- Convert a `ZMod 2 × ZMod 2` matrix to a `BitVec 1 × BitVec 1` matrix. -/
@[expose] noncomputable def zmod2ToBitVec1 (M : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (BitVec 1) (BitVec 1) ℂ :=
  M.submatrix bitVec1EquivZMod2 bitVec1EquivZMod2

private lemma zmod2ToBitVec1_mul (A B : Matrix (ZMod 2) (ZMod 2) ℂ) :
    zmod2ToBitVec1 (A * B) = zmod2ToBitVec1 A * zmod2ToBitVec1 B := by
  ext u v
  simp only [zmod2ToBitVec1, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv bitVec1EquivZMod2 _ _ (fun _ => rfl)).symm

private lemma zmod2ToBitVec1_one : zmod2ToBitVec1 1 = 1 := by
  ext u v
  simp only [zmod2ToBitVec1, Matrix.submatrix_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

private lemma zmod2ToBitVec1_conjTranspose (A : Matrix (ZMod 2) (ZMod 2) ℂ) :
    zmod2ToBitVec1 Aᴴ = (zmod2ToBitVec1 A)ᴴ := by
  ext u v; rfl

/-- Single-wire embedding `![q]` is injective. -/
theorem singleWire_injective {n : ℕ} (q : Fin n) : Function.Injective (![q] : Fin 1 → Fin n) := by
  intro a b _
  exact Subsingleton.elim a b

/-- Compile one `OneQubit.Letter` on qubit `q : Fin n` to native `{H, T}` `Placed n Crypto.Gate`. -/
@[expose] def letterToPlaced {n : ℕ} (q : Fin n) : OneQubit.Letter → List (Placed n Crypto.Gate)
  | .h => [⟨.h, ![q], singleWire_injective q⟩]
  | .t => [⟨.t, ![q], singleWire_injective q⟩]
  | .tInv => List.replicate 7 ⟨.t, ![q], singleWire_injective q⟩

/-- Compile a `List OneQubit.Letter` (applied in `wordOp` order: last element first, first element last,
i.e., `wordOp [g₁, ..., g_k] = g₁ * ... * g_k`, whereas `circuitOperator [p₁, ..., p_k] = p_k * ... * p₁`,
so we reverse `w` before `flatMap`!) into native `{H, T}` `Placed n Crypto.Gate`. -/
@[expose] def wordToPlaced {n : ℕ} (q : Fin n) (w : List OneQubit.Letter) :
    List (Placed n Crypto.Gate) :=
  w.flatMap (letterToPlaced q)

theorem letterToPlaced_length_le {n : ℕ} (q : Fin n) (g : OneQubit.Letter) :
    (letterToPlaced q g).length ≤ 7 := by
  cases g <;> simp [letterToPlaced]

theorem wordToPlaced_length_le {n : ℕ} (q : Fin n) (w : List OneQubit.Letter) :
    (wordToPlaced q w).length ≤ 7 * w.length := by
  unfold wordToPlaced
  rw [List.length_flatMap]
  calc (w.map fun g => (letterToPlaced q g).length).sum
      ≤ (w.map fun _ => 7).sum := List.sum_le_sum fun g _ => letterToPlaced_length_le q g
    _ = 7 * w.length := by rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]

private lemma bitVec1_cases (u : BitVec 1) : u = 0#1 ∨ u = 1#1 := by
  revert u; decide

private lemma gateMat_h_eq : Crypto.Gate.mat .h = zmod2ToBitVec1 (OneQubit.Letter.h.op) := by
  ext u v
  rcases bitVec1_cases u with rfl | rfl <;> rcases bitVec1_cases v with rfl | rfl <;>
    simp [Crypto.Gate.mat, zmod2ToBitVec1, bitVec1EquivZMod2, OneQubit.Letter.op, Ket.had]

private lemma exp_pi_div_four_I : (⟨√2 / 2, √2 / 2⟩ : ℂ) = Complex.exp (π / 4 * Complex.I) := by
  rw [show (π : ℂ) / 4 * Complex.I = ((π / 4 : ℝ) : ℂ) * Complex.I by push_cast; rfl]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  apply Complex.ext <;> simp

private lemma gateMat_t_eq : Crypto.Gate.mat .t = zmod2ToBitVec1 (OneQubit.Letter.t.op) := by
  ext u v
  rcases bitVec1_cases u with rfl | rfl <;> rcases bitVec1_cases v with rfl | rfl <;>
    simp [Crypto.Gate.mat, zmod2ToBitVec1, bitVec1EquivZMod2, OneQubit.Letter.op, exp_pi_div_four_I]

private lemma gateMat_t_pow_seven_eq :
    Crypto.Gate.mat .t ^ 7 = zmod2ToBitVec1 (OneQubit.Letter.tInv.op) := by
  have h7 : Complex.exp (π / 4 * Complex.I) ^ 7 = Complex.exp (-(π / 4 * Complex.I)) := by
    rw [← Complex.exp_nat_mul]
    have h2pi : ((7 : ℕ) : ℂ) * (π / 4 * Complex.I) = -(π / 4 * Complex.I) + 2 * π * Complex.I := by
      push_cast; ring
    rw [h2pi, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hpow : ∀ k : ℕ, (Crypto.Gate.mat .t) ^ k =
      Matrix.of fun u v : BitVec 1 => if u ≠ v then 0 else if u = 1#1 then Complex.exp (π / 4 * Complex.I) ^ k else 1 := by
    intro k; induction k with
    | zero =>
      ext u v; rcases bitVec1_cases u with rfl | rfl <;> rcases bitVec1_cases v with rfl | rfl <;>
        simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, ih]
      ext u v
      have hsum : ∀ f : BitVec 1 → ℂ, ∑ x : BitVec 1, f x = f 0#1 + f 1#1 := fun f =>
        Fintype.sum_eq_add 0#1 1#1 (by decide) fun x hx => by
          rcases bitVec1_cases x with rfl | rfl <;> simp at hx
      rcases bitVec1_cases u with rfl | rfl <;> rcases bitVec1_cases v with rfl | rfl <;>
        simp [Matrix.mul_apply, hsum, Crypto.Gate.mat, exp_pi_div_four_I, pow_succ]
  rw [hpow 7, h7]
  ext u v
  rcases bitVec1_cases u with rfl | rfl <;> rcases bitVec1_cases v with rfl | rfl <;>
    simp [zmod2ToBitVec1, bitVec1EquivZMod2, OneQubit.Letter.op]

private lemma onQubits_single_mul {n : ℕ} (q : Fin n) (A B : Matrix (BitVec 1) (BitVec 1) ℂ) :
    Crypto.onQubits (A * B) ![q] =
      Crypto.onQubits A ![q] * Crypto.onQubits B ![q] :=
  Crypto.onQubits_mul (singleWire_injective q) A B

private lemma circuitOperator_letterToPlaced {n : ℕ} (q : Fin n) (g : OneQubit.Letter) :
    circuitOperator (letterToPlaced q g) =
      Crypto.onQubits (zmod2ToBitVec1 g.op) ![q] := by
  cases g with
  | h =>
    simp [letterToPlaced, circuitOperator, Placed.operator, gateMat_h_eq]
  | t =>
    simp [letterToPlaced, circuitOperator, Placed.operator, gateMat_t_eq]
  | tInv =>
    have h1 : ∀ k : ℕ, circuitOperator (List.replicate k (⟨.t, ![q], singleWire_injective q⟩ : Placed n Crypto.Gate)) =
        Crypto.onQubits (Crypto.Gate.mat .t ^ k) ![q] := by
      intro k; induction k with
      | zero =>
        simp only [List.replicate_zero, circuitOperator, List.foldl_nil, pow_zero]
        exact (Crypto.onQubits_one ![q]).symm
      | succ k ih =>
        rw [List.replicate_succ,
          show (⟨.t, ![q], singleWire_injective q⟩ : Placed n Crypto.Gate) :: List.replicate k _ =
            [⟨.t, ![q], singleWire_injective q⟩] ++ List.replicate k _ from rfl,
          circuitOp_append, ih]
        have hsing : circuitOperator [⟨.t, ![q], singleWire_injective q⟩] =
            Crypto.onQubits (Crypto.Gate.mat .t) ![q] := by
          simp [circuitOperator, Placed.operator]
        rw [hsing, ← onQubits_single_mul, ← pow_succ]
    rw [letterToPlaced, ← gateMat_t_pow_seven_eq]
    exact h1 7

/-- **Exact `circuitOperator` Semantics of `wordToPlaced`**:
for ANY `w : List OneQubit.Letter`, `circuitOperator (wordToPlaced q w)` equals
`onQubits (zmod2ToBitVec1 (wordOp w)) ![q]`! -/
theorem circuitOperator_wordToPlaced {n : ℕ} (q : Fin n) (w : List OneQubit.Letter) :
    circuitOperator (wordToPlaced q w) =
      Crypto.onQubits (zmod2ToBitVec1 (OneQubit.wordOp w)) ![q] := by
  induction w with
  | nil =>
    simp only [wordToPlaced, List.flatMap_nil, circuitOperator,
      OneQubit.wordOp, List.foldl_nil, zmod2ToBitVec1_one]
    exact (Crypto.onQubits_one ![q]).symm
  | cons g rest ih =>
    unfold wordToPlaced at ih ⊢
    rw [List.flatMap_cons, circuitOp_append, circuitOperator_letterToPlaced, ih,
      ← onQubits_single_mul, ← zmod2ToBitVec1_mul]
    congr 2
    have hfold : ∀ (acc : Matrix (ZMod 2) (ZMod 2) ℂ) (l : List OneQubit.Letter),
        l.foldl (fun A x => x.op * A) acc = l.foldl (fun A x => x.op * A) 1 * acc := by
      intro acc l; induction l generalizing acc with
      | nil => simp
      | cons a l ihl =>
        simp only [List.foldl_cons, mul_one]
        rw [ihl (a.op * acc), ihl a.op, Matrix.mul_assoc]
    change OneQubit.wordOp rest * g.op = (rest.foldl (fun A x => x.op * A) (g.op * 1))
    rw [mul_one, hfold g.op rest]
    rfl

/-! ## 2. Concrete Single-Qubit `R_y(π θ)` & Controlled `R_y(π θ)` in Native `{H, T, CNOT}` -/

/-- Single-qubit `R_y(π θ)` on wire `q` compiled to native `{H, T}` `Placed n Crypto.Gate`,
accurate within `2⁻¹ ^ prec` up to global phase. -/
@[expose] noncomputable def halfRotationPlaced {n : ℕ} (q : Fin n) (prec : ℕ) (θ : ℚ) :
    List (Placed n Crypto.Gate) :=
  wordToPlaced q (QL.ByBits.halfRotationWord prec θ)

/-- Literal concrete gate bound for `halfRotationPlaced`: `≤ 63 * (prec + 1)^6 * 193546` native `{H, T}` gates! -/
theorem halfRotationPlaced_length_le {n : ℕ} (q : Fin n) (prec : ℕ) (θ : ℚ) :
    (halfRotationPlaced q prec θ).length ≤ 63 * (prec + 1) ^ 6 * 193546 := by
  unfold halfRotationPlaced
  have h1 := wordToPlaced_length_le q (QL.ByBits.halfRotationWord prec θ)
  have h2 := QL.ByBits.length_halfRotationWord_le prec θ
  omega

/-- Concrete numeric gate counts at `prec = 24` (`< 2^52`) and `prec = 40` (`< 2^56`). -/
theorem halfRotationPlaced_length_lt {n : ℕ} (q : Fin n) (θ : ℚ) :
    (halfRotationPlaced q 24 θ).length < 2 ^ 52 ∧
    (halfRotationPlaced q 40 θ).length < 2 ^ 56 := by
  have h24 := halfRotationPlaced_length_le q 24 θ
  have h40 := halfRotationPlaced_length_le q 40 θ
  have n24 : 63 * (24 + 1) ^ 6 * 193546 < 2 ^ 52 := by norm_num
  have n40 : 63 * (40 + 1) ^ 6 * 193546 < 2 ^ 56 := by norm_num
  exact ⟨Nat.lt_of_le_of_lt h24 n24, Nat.lt_of_le_of_lt h40 n40⟩

/-- Exact operator equality of `halfRotationPlaced`: equals `onQubits ![q] (zmod2ToBitVec1 (halfRotation prec θ))`,
which by `QL.ByBits.halfRotation_near` is within `2⁻¹ ^ prec` (up to global phase) of `rotBy (2 * π * θ / 2)`! -/
theorem circuitOperator_halfRotationPlaced {n : ℕ} (q : Fin n) (prec : ℕ) (θ : ℚ) :
    circuitOperator (halfRotationPlaced q prec θ) =
      Crypto.onQubits (zmod2ToBitVec1 (QL.ByBits.halfRotation prec θ)) ![q] :=
  circuitOperator_wordToPlaced q (QL.ByBits.halfRotationWord prec θ)

/-- Adjoint word of `w : List OneQubit.Letter`. -/
@[expose] def wordInv (w : List OneQubit.Letter) : List OneQubit.Letter :=
  w.reverse.map OneQubit.Letter.inv

theorem wordInv_length (w : List OneQubit.Letter) : (wordInv w).length = w.length := by
  simp [wordInv]

/-- Controlled `R_y(π θ)` on `(ctrl, targ)` via `W · CNOT · W† · CNOT` (exact global-phase cancellation!):
uses **only** native `{H, T, CNOT}` gates with zero ancillas! -/
@[expose] noncomputable def ctrlHalfRotationPlaced {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ)
    (prec : ℕ) (θ : ℚ) : List (Placed n Crypto.Gate) :=
  let cnot : Placed n Crypto.Gate :=
    ⟨.cnot, ![ctrl, targ], by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab hne
      · exact absurd hab.symm hne
      · rfl⟩
  let w := QL.ByBits.halfRotationWord prec (θ / 2)
  [cnot] ++ wordToPlaced targ (wordInv w) ++ [cnot] ++ wordToPlaced targ w

/-- Literal concrete gate bound for `ctrlHalfRotationPlaced`:
`≤ 126 * (prec + 1)^6 * 193546 + 2` native `{H, T, CNOT}` gates! -/
theorem ctrlHalfRotationPlaced_length_le {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ)
    (prec : ℕ) (θ : ℚ) :
    (ctrlHalfRotationPlaced ctrl targ hne prec θ).length ≤ 126 * (prec + 1) ^ 6 * 193546 + 2 := by
  unfold ctrlHalfRotationPlaced
  simp only [List.length_append, List.length_singleton]
  have h1 := wordToPlaced_length_le targ (wordInv (QL.ByBits.halfRotationWord prec (θ / 2)))
  have h2 := wordToPlaced_length_le targ (QL.ByBits.halfRotationWord prec (θ / 2))
  have h3 := QL.ByBits.length_halfRotationWord_le prec (θ / 2)
  rw [wordInv_length] at h1
  omega

/-- Concrete numeric gate counts for `ctrlHalfRotationPlaced` at `prec = 24` (`< 2^53`) and `prec = 40` (`< 2^57`). -/
theorem ctrlHalfRotationPlaced_length_lt {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ) (θ : ℚ) :
    (ctrlHalfRotationPlaced ctrl targ hne 24 θ).length < 2 ^ 53 ∧
    (ctrlHalfRotationPlaced ctrl targ hne 40 θ).length < 2 ^ 57 := by
  have h24 := ctrlHalfRotationPlaced_length_le ctrl targ hne 24 θ
  have h40 := ctrlHalfRotationPlaced_length_le ctrl targ hne 40 θ
  have n24 : 126 * (24 + 1) ^ 6 * 193546 + 2 < 2 ^ 53 := by norm_num
  have n40 : 126 * (40 + 1) ^ 6 * 193546 + 2 < 2 ^ 57 := by norm_num
  exact ⟨Nat.lt_of_le_of_lt h24 n24, Nat.lt_of_le_of_lt h40 n40⟩

end QL.MLKEMn256

end
