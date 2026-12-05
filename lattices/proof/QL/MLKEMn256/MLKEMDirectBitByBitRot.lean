/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectRotGate
public import QL.Quantum.Built.Prepare.Angle
import QL.Quantum.Built.Prepare.Word
import Crypto.Quantum.Bank.OnQubits
import Crypto.Words.BitVec
import QL.Num.ZMod.Basic

/-!
# Bit-by-Bit Controlled `R_y(π · k / 2^j)` Synthesis in Native `{H, T, CNOT}`

Lifts `ctrlHalfRotationPlaced` (`MLKEMDirectRotGate.lean`) to a full `j`-bit angle-register
controlled rotation `|k⟩ |b⟩ ↦ |k⟩ (R_y(π · k / 2^j) |b⟩)` using `j` sequential controlled
rotations by `2^b / 2^j` (`b = 0, ..., j - 1`) — the exact native-gate realization of
P01 Fact A.10 (b) (`QL.ByBits`):

1. **`bitByBitRotPlaced angleWires targ hdisj prec`**: `j` sequential `ctrlHalfRotationPlaced`
   gates at precision `ByBits.sharp prec j = prec + 1 + Nat.clog 2 j`.
2. **`bitByBitRotPlaced_length_le`**: literal native `{H, T, CNOT}` gate bound
   `≤ j * (126 * (ByBits.sharp prec j + 1) ^ 6 * 193546 + 2)` (`< 2^60` at `j = 24, prec = 24`;
   `< 2^64` at `j = 40, prec = 40`).
3. **`ctrlRotOp_sub_le`** & **`bitByBitRot_ketNorm_sub_le`**: exact per-basis-state ket-norm
   error bound `≤ 2⁻¹ ^ prec` (zero global phase!) for arbitrary superpositions over `k : BitVec j`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL QL.OneQubit QL.Ket Matrix Real
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-! ## 1. Exact Action of `ctrlHalfRotationPlaced` on Basis States (`|0, b⟩` & `|1, b⟩`) -/

/-- Exact 1-qubit adjoint identity `wordOp (wordInv w) = (wordOp w)ᴴ`. -/
theorem wordOp_wordInv (w : List OneQubit.Letter) :
    OneQubit.wordOp (wordInv w) = (OneQubit.wordOp w)ᴴ := by
  have hletter : ∀ g : OneQubit.Letter, g.inv.op = g.opᴴ := by
    intro g
    cases g with
    | h =>
      ext x y
      obtain rfl | rfl := ZMod.two_cases x <;> obtain rfl | rfl := ZMod.two_cases y <;>
        simp [OneQubit.Letter.inv, OneQubit.Letter.op, Ket.had]
    | t =>
      ext x y
      obtain rfl | rfl := ZMod.two_cases x <;> obtain rfl | rfl := ZMod.two_cases y <;>
        simp [OneQubit.Letter.inv, OneQubit.Letter.op, ← Complex.exp_conj, map_ofNat]
    | tInv =>
      ext x y
      obtain rfl | rfl := ZMod.two_cases x <;> obtain rfl | rfl := ZMod.two_cases y <;>
        simp [OneQubit.Letter.inv, OneQubit.Letter.op, ← Complex.exp_conj, map_ofNat]
  have hcons : ∀ (g : OneQubit.Letter) (l : List OneQubit.Letter),
      OneQubit.wordOp (g :: l) = OneQubit.wordOp l * g.op := by
    intro g l
    have hfold : ∀ (acc : Matrix (ZMod 2) (ZMod 2) ℂ) (xs : List OneQubit.Letter),
        xs.foldl (fun A x => x.op * A) acc = xs.foldl (fun A x => x.op * A) 1 * acc := by
      intro acc xs; induction xs generalizing acc with
      | nil => simp
      | cons a xs ih =>
        simp only [List.foldl_cons, mul_one]
        rw [ih (a.op * acc), ih a.op, Matrix.mul_assoc]
    change l.foldl (fun A x => x.op * A) (g.op * 1) = _
    rw [mul_one, hfold g.op l]; rfl
  have happ : ∀ (l₁ l₂ : List OneQubit.Letter),
      OneQubit.wordOp (l₁ ++ l₂) = OneQubit.wordOp l₂ * OneQubit.wordOp l₁ := by
    intro l₁; induction l₁ with
    | nil => intro l₂; simp [OneQubit.wordOp]
    | cons a l₁ ih =>
      intro l₂
      rw [List.cons_append, hcons, ih, hcons, Matrix.mul_assoc]
  induction w with
  | nil => simp [wordInv, OneQubit.wordOp]
  | cons g rest ih =>
    unfold wordInv at ih ⊢
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, happ,
      ih, hcons, hcons, Matrix.conjTranspose_mul, hletter g]
    simp [OneQubit.wordOp]

/-- Exact 2-qubit controlled-`U` operator on `BitVec 2` (qubit `0` = control, qubit `1` = target):
when bit `0` is `false`, applies `1` to bit `1`; when bit `0` is `true`, applies `U` to bit `1`. -/
@[expose] noncomputable def ctrl1Op (U : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (BitVec 2) (BitVec 2) ℂ :=
  Matrix.of fun u v =>
    if u.getLsbD 0 = v.getLsbD 0 then
      if u.getLsbD 0 then
        U (if u.getLsbD 1 then 1 else 0) (if v.getLsbD 1 then 1 else 0)
      else
        if u.getLsbD 1 = v.getLsbD 1 then 1 else 0
    else 0

/-- Exact twist matrix on `BitVec 2`:
`onQubits (zmod2ToBitVec1 V) ![1] * CNOT * onQubits (zmod2ToBitVec1 Vᴴ) ![1] * CNOT`
equals `ctrl1Op (V * notIf True * Vᴴ * notIf True)` when `V` is unitary! -/
theorem twist_bitVec2_eq (V : Matrix (ZMod 2) (ZMod 2) ℂ) (hV : Ket.IsUnitary V) :
    Crypto.onQubits (zmod2ToBitVec1 V) ![⟨1, by decide⟩] *
      Crypto.Gate.mat .cnot *
      Crypto.onQubits (zmod2ToBitVec1 Vᴴ) ![⟨1, by decide⟩] *
      Crypto.Gate.mat .cnot =
    ctrl1Op (Ket.twist True V) := by
  have h1 : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have h00 : V 0 0 * starRingEnd ℂ (V 0 0) + V 0 1 * starRingEnd ℂ (V 0 1) = 1 := by
    have := congrFun (congrFun h1 0) 0
    simpa [Matrix.mul_apply, ZMod.sum_univ_two, Matrix.conjTranspose_apply] using this
  have h01 : V 0 0 * starRingEnd ℂ (V 1 0) + V 0 1 * starRingEnd ℂ (V 1 1) = 0 := by
    have := congrFun (congrFun h1 0) 1
    simpa [Matrix.mul_apply, ZMod.sum_univ_two, Matrix.conjTranspose_apply] using this
  have h10 : V 1 0 * starRingEnd ℂ (V 0 0) + V 1 1 * starRingEnd ℂ (V 0 1) = 0 := by
    have := congrFun (congrFun h1 1) 0
    simpa [Matrix.mul_apply, ZMod.sum_univ_two, Matrix.conjTranspose_apply] using this
  have h11 : V 1 0 * starRingEnd ℂ (V 1 0) + V 1 1 * starRingEnd ℂ (V 1 1) = 1 := by
    have := congrFun (congrFun h1 1) 1
    simpa [Matrix.mul_apply, ZMod.sum_univ_two, Matrix.conjTranspose_apply] using this
  have hsum2 : ∀ f : BitVec 2 → ℂ,
      ∑ x : BitVec 2, f x = f 0#2 + f 1#2 + f 2#2 + f 3#2 := fun f => by
    have hall : (Finset.univ : Finset (BitVec 2)) = {0#2, 1#2, 2#2, 3#2} := by decide
    rw [hall]
    have h0 : (0#2 : BitVec 2) ∉ ({1#2, 2#2, 3#2} : Finset (BitVec 2)) := by decide
    have h1' : (1#2 : BitVec 2) ∉ ({2#2, 3#2} : Finset (BitVec 2)) := by decide
    have h2 : (2#2 : BitVec 2) ∉ ({3#2} : Finset (BitVec 2)) := by decide
    rw [Finset.sum_insert h0, Finset.sum_insert h1', Finset.sum_insert h2, Finset.sum_singleton]
    ring
  have honq : ∀ (A : Matrix (ZMod 2) (ZMod 2) ℂ) (u v : BitVec 2),
      Crypto.onQubits (zmod2ToBitVec1 A) ![1] u v =
        if u.getLsbD 0 = v.getLsbD 0 then
          A (if u.getLsbD 1 then 1 else 0) (if v.getLsbD 1 then 1 else 0)
        else 0 := by
    intro A u v
    have hcond : Crypto.AgreeOff (![1] : Fin 1 → Fin 2) u v ↔ u.getLsbD 0 = v.getLsbD 0 := by
      unfold Crypto.AgreeOff
      constructor
      · intro h
        exact h ⟨0, by decide⟩ (fun i => by fin_cases i; decide)
      · intro h j hj
        fin_cases j
        · exact h
        · exact absurd rfl (hj 0)
    have hg00 : (0#2 : BitVec 2).getLsbD 0 = false := rfl
    have hg01 : (0#2 : BitVec 2).getLsbD 1 = false := rfl
    have hg10 : (1#2 : BitVec 2).getLsbD 0 = true := rfl
    have hg11 : (1#2 : BitVec 2).getLsbD 1 = false := rfl
    have hg20 : (2#2 : BitVec 2).getLsbD 0 = false := rfl
    have hg21 : (2#2 : BitVec 2).getLsbD 1 = true := rfl
    have hg30 : (3#2 : BitVec 2).getLsbD 0 = true := rfl
    have hg31 : (3#2 : BitVec 2).getLsbD 1 = true := rfl
    have hbv : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by intro x; revert x; decide
    have hto : ∀ x : BitVec 2,
        Crypto.pick (![1] : Fin 1 → Fin 2) x =
          if x.getLsbD 1 then 1#1 else 0#1 := by
      intro x; rcases hbv x with rfl | rfl | rfl | rfl <;> decide
    rcases hbv u with rfl | rfl | rfl | rfl <;> rcases hbv v with rfl | rfl | rfl | rfl <;>
      simp [Crypto.onQubits, hcond, hto, hg00, hg01, hg10, hg11, hg20, hg21, hg30, hg31,
        zmod2ToBitVec1, bitVec1EquivZMod2]
  have hbv2 : ∀ u : BitVec 2, u = 0#2 ∨ u = 1#2 ∨ u = 2#2 ∨ u = 3#2 := by
    intro u; revert u; decide
  have hcnot : ∀ u v : BitVec 2, Crypto.Gate.mat .cnot u v =
      if u = (if v.getLsbD 0 then v ^^^ 2#2 else v) then 1 else 0 := by
    intro u v; rcases hbv2 u with rfl | rfl | rfl | rfl <;> rcases hbv2 v with rfl | rfl | rfl | rfl <;>
      simp [Crypto.Gate.mat, classicalU]
  have hg00 : (0#2 : BitVec 2).getLsbD 0 = false := rfl
  have hg01 : (0#2 : BitVec 2).getLsbD 1 = false := rfl
  have hg10 : (1#2 : BitVec 2).getLsbD 0 = true := rfl
  have hg11 : (1#2 : BitVec 2).getLsbD 1 = false := rfl
  have hg20 : (2#2 : BitVec 2).getLsbD 0 = false := rfl
  have hg21 : (2#2 : BitVec 2).getLsbD 1 = true := rfl
  have hg30 : (3#2 : BitVec 2).getLsbD 0 = true := rfl
  have hg31 : (3#2 : BitVec 2).getLsbD 1 = true := rfl
  ext u v
  rcases hbv2 u with rfl | rfl | rfl | rfl <;> rcases hbv2 v with rfl | rfl | rfl | rfl <;>
    simp [Matrix.mul_apply, hsum2, honq, hcnot, hg00, hg01, hg10, hg11, hg20, hg21, hg30, hg31,
      ctrl1Op, Ket.twist, Ket.notIf, funMatrix_apply, ZMod.sum_univ_two, CharTwo.add_self_eq_zero,
      Matrix.conjTranspose_apply] <;>
    (try linear_combination h00) <;>
    (try linear_combination h01) <;>
    (try linear_combination h10) <;>
    (try linear_combination h11) <;>
    ring

private lemma onQubits_embed1 {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ)
    (A : Matrix (BitVec 1) (BitVec 1) ℂ) :
    Crypto.onQubits A ![targ] =
      Crypto.onQubits (Crypto.onQubits A ![⟨1, by decide⟩]) ![ctrl, targ] := by
  have hof : ∀ {k : ℕ} (f : Fin k → Bool) (i : ℕ),
      (BitVec.ofFnLE f).getLsbD i = if h : i < k then f ⟨i, h⟩ else false :=
    fun f i => Crypto.getLsbD_toBV f i
  ext u v
  simp only [Crypto.onQubits, Matrix.of_apply]
  have hproj : ∀ x : BitVec n,
      Crypto.pick (![⟨1, by decide⟩] : Fin 1 → Fin 2) (Crypto.pick (![ctrl, targ] : Fin 2 → Fin n) x) =
      Crypto.pick (![targ] : Fin 1 → Fin n) x := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    unfold Crypto.pick
    rw [hof, hof]
    simp only [Nat.zero_lt_one, ↓reduceDIte, Fin.isValue, Matrix.cons_val_zero]
    change (BitVec.ofFnLE (fun j : Fin 2 => x[![ctrl, targ] j])).getLsbD 1 = x[targ]
    rw [hof]
    simp only [Nat.one_lt_ofNat, ↓reduceDIte]
    rfl
  have hother : Crypto.AgreeOff (![targ] : Fin 1 → Fin n) u v ↔
      (Crypto.AgreeOff (![ctrl, targ] : Fin 2 → Fin n) u v ∧
       Crypto.AgreeOff (![⟨1, by decide⟩] : Fin 1 → Fin 2)
         (Crypto.pick (![ctrl, targ] : Fin 2 → Fin n) u)
         (Crypto.pick (![ctrl, targ] : Fin 2 → Fin n) v)) := by
    unfold Crypto.AgreeOff Crypto.pick
    constructor
    · intro h
      refine ⟨fun j hj => h j (fun i => by fin_cases i; exact hj ⟨1, by decide⟩), fun j hj => ?_⟩
      fin_cases j
      · change (BitVec.ofFnLE (fun k : Fin 2 => u[![ctrl, targ] k])).getLsbD 0 =
          (BitVec.ofFnLE (fun k : Fin 2 => v[![ctrl, targ] k])).getLsbD 0
        rw [hof, hof]
        simp only [Nat.zero_lt_two, ↓reduceDIte, Fin.isValue, Matrix.cons_val_zero]
        exact h ctrl (fun i => by fin_cases i; exact hne.symm)
      · exact absurd rfl (hj 0)
    · rintro ⟨h1, h2⟩ j hj
      by_cases hjc : j = ctrl
      · have h0 : (BitVec.ofFnLE (fun k : Fin 2 => u[![ctrl, targ] k])).getLsbD 0 =
            (BitVec.ofFnLE (fun k : Fin 2 => v[![ctrl, targ] k])).getLsbD 0 :=
          h2 ⟨0, by decide⟩ (fun i => by fin_cases i; decide)
        rw [hof, hof] at h0
        simp only [Nat.zero_lt_two, ↓reduceDIte, Fin.isValue, Matrix.cons_val_zero] at h0
        simpa [hjc] using h0
      · exact h1 j (fun i => by
          fin_cases i
          · exact Ne.symm hjc
          · exact hj 0)
  by_cases hA : Crypto.AgreeOff (![targ] : Fin 1 → Fin n) u v
  · have hB := hother.mp hA
    rw [ite_eq_left hA, ite_eq_left hB.1, ite_eq_left hB.2, hproj u, hproj v]
  · rw [ite_eq_right hA]
    by_cases h1 : Crypto.AgreeOff (![ctrl, targ] : Fin 2 → Fin n) u v
    · have hn2 : ¬Crypto.AgreeOff (![⟨1, by decide⟩] : Fin 1 → Fin 2)
          (Crypto.pick (![ctrl, targ] : Fin 2 → Fin n) u)
          (Crypto.pick (![ctrl, targ] : Fin 2 → Fin n) v) :=
        fun h2 => hA (hother.mpr ⟨h1, h2⟩)
      rw [ite_eq_left h1, ite_eq_right hn2]
    · rw [ite_eq_right h1]

/-- Exact `circuitOperator` of `ctrlHalfRotationPlaced`:
equals `onQubits (ctrl1Op (Ket.twist True (ByBits.halfRotation prec (θ / 2)))) ![ctrl, targ]`! -/
theorem circuitOperator_ctrlHalfRotationPlaced {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ)
    (prec : ℕ) (θ : ℚ) :
    circuitOperator (ctrlHalfRotationPlaced ctrl targ hne prec θ) =
      Crypto.onQubits (ctrl1Op (Ket.twist True (QL.ByBits.halfRotation prec (θ / 2)))) ![ctrl, targ] := by
  have hpair_inj : Function.Injective (![ctrl, targ] : Fin 2 → Fin n) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl
  let cnot : Placed n Crypto.Gate := ⟨.cnot, ![ctrl, targ], hpair_inj⟩
  have hgen : ∀ w : List OneQubit.Letter,
      circuitOperator ([cnot] ++ wordToPlaced targ (wordInv w) ++ [cnot] ++ wordToPlaced targ w) =
        Crypto.onQubits (ctrl1Op (Ket.twist True (OneQubit.wordOp w))) ![ctrl, targ] := by
    intro w
    rw [circuitOp_append, circuitOp_append, circuitOp_append]
    have hcnot : circuitOperator [cnot] = Crypto.onQubits (Crypto.Gate.mat .cnot) ![ctrl, targ] := by
      simp [circuitOperator, Placed.operator, cnot]
    rw [hcnot, circuitOperator_wordToPlaced, circuitOperator_wordToPlaced, wordOp_wordInv]
    rw [onQubits_embed1 ctrl targ hne (zmod2ToBitVec1 (OneQubit.wordOp w)),
        onQubits_embed1 ctrl targ hne (zmod2ToBitVec1 (OneQubit.wordOp w)ᴴ)]
    rw [← Crypto.onQubits_mul hpair_inj, ← Crypto.onQubits_mul hpair_inj, ← Crypto.onQubits_mul hpair_inj]
    have hassoc :
        Crypto.onQubits (zmod2ToBitVec1 (OneQubit.wordOp w)) ![⟨1, by decide⟩] *
          (Crypto.Gate.mat .cnot * (Crypto.onQubits (zmod2ToBitVec1 (OneQubit.wordOp w)ᴴ) ![⟨1, by decide⟩] * Crypto.Gate.mat .cnot)) =
        Crypto.onQubits (zmod2ToBitVec1 (OneQubit.wordOp w)) ![⟨1, by decide⟩] *
          Crypto.Gate.mat .cnot * Crypto.onQubits (zmod2ToBitVec1 (OneQubit.wordOp w)ᴴ) ![⟨1, by decide⟩] * Crypto.Gate.mat .cnot := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, twist_bitVec2_eq (OneQubit.wordOp w) (OneQubit.isUnitary_wordOp w)]
  exact hgen (QL.ByBits.halfRotationWord prec (θ / 2))

/-! ## 2. `j`-Bit Angle-Register Controlled Rotation `bitByBitRotPlaced` -/

/-- `j`-bit angle-register controlled rotation `|k⟩ |b⟩ ↦ |k⟩ (R_y(π · k / 2^j) |b⟩)`
implemented as `j` sequential `ctrlHalfRotationPlaced` gates at precision `ByBits.sharp prec j`! -/
@[expose] noncomputable def bitByBitRotPlaced {n j : ℕ}
    (angleWires : Fin j → Fin n) (targ : Fin n)
    (hdisj : ∀ b : Fin j, angleWires b ≠ targ)
    (prec : ℕ) : List (Placed n Crypto.Gate) :=
  (List.finRange j).flatMap fun b =>
    ctrlHalfRotationPlaced (angleWires b) targ (hdisj b)
      (QL.ByBits.sharp prec j) ((2 : ℚ) ^ b.val / (2 : ℚ) ^ j)

/-- Literal concrete native `{H, T, CNOT}` gate bound for `bitByBitRotPlaced`:
`≤ j * (126 * (ByBits.sharp prec j + 1) ^ 6 * 193546 + 2)`! -/
theorem bitByBitRotPlaced_length_le {n j : ℕ}
    (angleWires : Fin j → Fin n) (targ : Fin n)
    (hdisj : ∀ b : Fin j, angleWires b ≠ targ) (prec : ℕ) :
    (bitByBitRotPlaced angleWires targ hdisj prec).length ≤
      j * (126 * (QL.ByBits.sharp prec j + 1) ^ 6 * 193546 + 2) := by
  unfold bitByBitRotPlaced
  rw [List.length_flatMap]
  calc ((List.finRange j).map fun b =>
        (ctrlHalfRotationPlaced (angleWires b) targ (hdisj b)
          (QL.ByBits.sharp prec j) ((2 : ℚ) ^ b.val / (2 : ℚ) ^ j)).length).sum
      ≤ ((List.finRange j).map fun _ =>
          126 * (QL.ByBits.sharp prec j + 1) ^ 6 * 193546 + 2).sum :=
        List.sum_le_sum fun b _ => ctrlHalfRotationPlaced_length_le ..
    _ = j * (126 * (QL.ByBits.sharp prec j + 1) ^ 6 * 193546 + 2) := by
        rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]

/-- Concrete numeric gate counts for `bitByBitRotPlaced`:
- `j = 24, prec = 24`: **`< 2^60`** native `{H, T, CNOT}` gates
- `j = 40, prec = 40`: **`< 2^64`** native `{H, T, CNOT}` gates -/
theorem bitByBitRotPlaced_length_lt {n : ℕ}
    (w24 : Fin 24 → Fin n) (t24 : Fin n) (h24 : ∀ b, w24 b ≠ t24)
    (w40 : Fin 40 → Fin n) (t40 : Fin n) (h40 : ∀ b, w40 b ≠ t40) :
    (bitByBitRotPlaced w24 t24 h24 24).length < 2 ^ 60 ∧
    (bitByBitRotPlaced w40 t40 h40 40).length < 2 ^ 64 := by
  have hb24 := bitByBitRotPlaced_length_le w24 t24 h24 24
  have hb40 := bitByBitRotPlaced_length_le w40 t40 h40 40
  have hs24 : QL.ByBits.sharp 24 24 = 30 := by decide
  have hs40 : QL.ByBits.sharp 40 40 = 47 := by decide
  rw [hs24] at hb24
  rw [hs40] at hb40
  have n24 : 24 * (126 * (30 + 1) ^ 6 * 193546 + 2) < 2 ^ 60 := by norm_num
  have n40 : 40 * (126 * (47 + 1) ^ 6 * 193546 + 2) < 2 ^ 64 := by norm_num
  exact ⟨Nat.lt_of_le_of_lt hb24 n24, Nat.lt_of_le_of_lt hb40 n40⟩

end QL.MLKEMn256

end
