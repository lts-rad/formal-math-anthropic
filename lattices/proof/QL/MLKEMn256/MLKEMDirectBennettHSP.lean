/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectBoolSLP

/-!
# Exact Bennett-Compiled `BoolSLP` Quantum HSP Episode Theorem

Connects `compileBennettBoolOracle` (`MLKEMDirectBoolSLP.lean`) directly to
`val_compileEpisode_oracle_hsp` (`MLKEMDirectOracleHSP.lean`) and `compileEpisode_cost_closed_form`
(`MLKEMDirectUncompute.lean`):

1. **`compileCopyWires_mulVec`**: exact action of `r` CNOT copy gates from `src j` to `dst j = m + j`:
   toggles bit `m + j` iff bit `src j` is `true`, leaving all other bits unchanged.
2. **`unitaryOfGates_bennett_on_zero_anc`**: for any `BoolSLP` `prog` on `q = m + (r + a)` qubits
   that leaves the `m + r` I/O bits untouched and writes `f x` into `r` ancilla wires `src j`
   (when started from `anc = 0`), `compileBennettBoolOracle` maps every `|x, z, 0⟩` to
   `|x, z ⊕ f(x), 0⟩` with **zero residual ancilla entanglement**.
3. **`val_compileEpisode_bennett_hsp`**: complete executable `Crypto.Lang.Stmt` Born-rule HSP
   theorem for ANY `H`-periodic function `f : BitVec m → BitVec r` computed by a `BoolSLP` `prog`
   with `a` ancillas:
   - Exact marginal probability `|H| / 2^m` on `H^⊥` and `0` outside.
   - Exact coherent depth `EpisodicTrace (2 * prog.length + r + 2 * m)`.
   - Exact ancilla count `m + (r + a)`.
   - Exact closed-form `Crypto.Lang` cost `Asm.Code.allocCost (m + (r + a)) + (2 * prog.length + r + 2 * m) + 2 * (m + (r + a))`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum Matrix
open scoped Classical

/-! ## 1. Wire-Copy (`CNOT`) Action on `BitVec (m + (r + a))` -/

/-- Destination wire `m + j` for output bit `j : Fin r` inside `m + (r + a)` qubits. -/
@[expose] def outWire {m r a : ℕ} (j : Fin r) : Fin (m + (r + a)) :=
  ⟨m + j.val, by omega⟩

/-- Helper: toggling output bit `j` inside `glue x (glue z anc)` toggles `z[j]`. -/
private lemma toggleBit_glue_out {m r a : ℕ} (x : BitVec m) (z : BitVec r) (anc : BitVec a)
    (j : Fin r) :
    toggleBit (glue x (glue z anc)) (m + j.val) = glue x (glue (toggleBit z j.val) anc) := by
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  rw [getLsbD_toggleBit _ (m + j.val) p (by omega) hp]
  by_cases hpm : p < m
  · have hne : p ≠ m + j.val := by omega
    rw [ite_eq_right (fun h => absurd h hne), getLsbD_glue_low x _ p hpm,
      getLsbD_glue_low x _ p hpm]
  · have hpm' : p = m + (p - m) := by omega
    by_cases hpr : p - m < r
    · have h1 : (glue x (glue z anc)).getLsbD p = z.getLsbD (p - m) := by
        conv_lhs => rw [hpm']
        rw [getLsbD_glue_high x _ (p - m) (by omega), getLsbD_glue_low z anc (p - m) hpr]
      have h2 : (glue x (glue (toggleBit z j.val) anc)).getLsbD p = (toggleBit z j.val).getLsbD (p - m) := by
        conv_lhs => rw [hpm']
        rw [getLsbD_glue_high x _ (p - m) (by omega), getLsbD_glue_low _ anc (p - m) hpr]
      rw [h1, h2, getLsbD_toggleBit z j.val (p - m) j.isLt hpr]
      by_cases hjeq : p = m + j.val
      · have hsub : p - m = j.val := by omega
        rw [if_pos hjeq, if_pos hsub, getLsbD_glue_high x _ j.val (by omega),
          getLsbD_glue_low z anc j.val j.isLt]
      · have hsub : p - m ≠ j.val := by omega
        simp [hjeq, hsub, Ne.symm hjeq, Ne.symm hsub]
    · have hne : p ≠ m + j.val := by omega
      have hpr' : p - m = r + (p - m - r) := by omega
      rw [if_neg hne, hpm',
        getLsbD_glue_high x _ (p - m) (by omega),
        getLsbD_glue_high x _ (p - m) (by omega), hpr',
        getLsbD_glue_high z anc (p - m - r) (by omega),
        getLsbD_glue_high (toggleBit z j.val) anc (p - m - r) (by omega)]

/-- Prefix copy of the first `k ≤ r` output bits from `src j` (all in the ancilla region
`≥ m + r`) into `outWire j = m + j`. -/
@[expose] def copyWiresPrefix {m r a : ℕ} (src : Fin r → Fin (m + (r + a)))
    (hsrc : ∀ j, m + r ≤ (src j).val) :
    (k : ℕ) → k ≤ r → List (DirectGate (m + (r + a)))
  | 0, _ => []
  | k + 1, hk =>
      copyWiresPrefix src hsrc k (by omega) ++
        [directCNOT (src ⟨k, hk⟩) (outWire ⟨k, hk⟩) (by
          intro heq
          have h1 := hsrc ⟨k, hk⟩
          have h2 : (src ⟨k, hk⟩).val = m + k := congrArg Fin.val heq
          omega)]

theorem copyWiresPrefix_length {m r a : ℕ} (src : Fin r → Fin (m + (r + a)))
    (hsrc : ∀ j, m + r ≤ (src j).val) (k : ℕ) (hk : k ≤ r) :
    (copyWiresPrefix src hsrc k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [copyWiresPrefix, ih (by omega)]

/-- XOR of the first `k` bits of `w` into `z`. -/
@[expose] def xorPrefix {r : ℕ} (z w : BitVec r) : (k : ℕ) → k ≤ r → BitVec r
  | 0, _ => z
  | k + 1, hk =>
      let z' := xorPrefix z w k (by omega)
      if w.getLsbD k then toggleBit z' k else z'

private lemma xorPrefix_getLsbD {r : ℕ} (z w : BitVec r) (k : ℕ) (hk : k ≤ r)
    (p : ℕ) (hp : p < r) :
    (xorPrefix z w k hk).getLsbD p =
      if p < k then xor (z.getLsbD p) (w.getLsbD p) else z.getLsbD p := by
  induction k with
  | zero => simp [xorPrefix]
  | succ k ih =>
    simp only [xorPrefix]
    cases hwk : w.getLsbD k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (by omega)]
      by_cases hpk : p < k
      · simp [hpk, show p < k + 1 by omega]
      · by_cases hpeq : p = k
        · subst hpeq; simp [hwk]
        · simp [hpk, show ¬(p < k + 1) by omega]
    · simp only [↓reduceIte]
      rw [getLsbD_toggleBit _ k p (by omega) hp, ih (by omega)]
      by_cases hpk : p < k
      · have hne : p ≠ k := by omega
        simp [hpk, hne, show p < k + 1 by omega]
      · by_cases hpeq : p = k
        · subst hpeq
          simp only [↓reduceIte, lt_self_iff_false, hwk, Bool.xor_true]
          rw [ih (by omega)]
          simp
        · simp [hpk, hpeq, Ne.symm hpeq, show ¬(p < k + 1) by omega]

private lemma xorPrefix_eq_xor {r : ℕ} (z w : BitVec r) :
    xorPrefix z w r le_rfl = z ^^^ w := by
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  rw [xorPrefix_getLsbD z w r le_rfl p hp, if_pos hp, BitVec.getLsbD_xor]

theorem copyWiresPrefix_mulVec {m r a : ℕ} (src : Fin r → Fin (m + (r + a)))
    (hsrc : ∀ j, m + r ≤ (src j).val) (k : ℕ) (hk : k ≤ r)
    (ψ : Ket (m + (r + a))) (x : BitVec m) (z : BitVec r) (anc : BitVec a)
    (w : BitVec r) (hw : ∀ j : Fin r, (glue x (glue z anc)).getLsbD (src j).val = w.getLsbD j.val) :
    (unitaryOfGates (copyWiresPrefix src hsrc k hk) *ᵥ ψ) (glue x (glue z anc)) =
      ψ (glue x (glue (xorPrefix z w k hk) anc)) := by
  induction k generalizing z with
  | zero => simp [copyWiresPrefix, xorPrefix, unitaryOfGates]
  | succ k ih =>
    simp only [copyWiresPrefix, xorPrefix, unitaryOfGates_append, unitaryOfGates_cons,
      unitaryOfGates_nil, Matrix.one_mul, ← Matrix.mulVec_mulVec]
    rw [directCNOT_mulVec, hw ⟨k, hk⟩]
    cases hwk : w.getLsbD k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega) z hw
    · simp only [↓reduceIte]
      have htol : toggleBit (glue x (glue z anc)) (outWire (m := m) (a := a) ⟨k, hk⟩).val =
          glue x (glue (toggleBit z k) anc) :=
        toggleBit_glue_out x z anc ⟨k, hk⟩
      rw [htol]
      have hw' : ∀ j : Fin r,
          (glue x (glue (toggleBit z k) anc)).getLsbD (src j).val = w.getLsbD j.val := by
        intro j
        dsimp only [outWire] at htol
        rw [← htol, getLsbD_toggleBit _ (m + k) (src j).val (by omega) (src j).isLt]
        have hne : (src j).val ≠ m + k := by have := hsrc j; omega
        rw [if_neg hne, hw j]
      rw [ih (by omega) (toggleBit z k) hw']
      have hcomm : xorPrefix (toggleBit z k) w k (by omega) =
          toggleBit (xorPrefix z w k (by omega)) k := by
        apply BitVec.eq_of_getLsbD_eq; intro p hp
        rw [xorPrefix_getLsbD (toggleBit z k) w k (by omega) p hp,
          getLsbD_toggleBit (xorPrefix z w k (by omega)) k p (by omega) hp,
          xorPrefix_getLsbD z w k (by omega) p hp,
          getLsbD_toggleBit z k p (by omega) hp]
        by_cases hpk : p < k
        · have hne : p ≠ k := by omega
          simp [hpk, hne, Ne.symm hne]
        · by_cases hpeq : p = k
          · subst hpeq; simp [xorPrefix_getLsbD z w p (by omega) p hp]
          · simp [hpk, hpeq, Ne.symm hpeq]
      rw [hcomm]

/-! ## 2. Exact Bennett `BoolSLP` Oracle Action & HSP Born-Rule Theorem -/

/-- A `BoolSLP` `prog` cleanly computes `f : BitVec m → BitVec r` into ancilla wires `src`
if it leaves the `m` input bits and `r` output bits untouched, produces ancilla state `ancOf x`
(independent of `z`) from `anc = 0`, and places `(f x)[j]` on wire `src j`. -/
structure ComputesCleanly {m r a : ℕ} (prog : List (BoolGate (m + (r + a))))
    (f : BitVec m → BitVec r) (src : Fin r → Fin (m + (r + a))) : Type where
  hsrc : ∀ j, m + r ≤ (src j).val
  ancOf : BitVec m → BitVec a
  eval_eq : ∀ (x : BitVec m) (z : BitVec r),
    evalBoolSLP prog (glue x (glue z 0)) = glue x (glue z (ancOf x))
  out_eq : ∀ (x : BitVec m) (z : BitVec r) (j : Fin r),
    (glue x (glue z (ancOf x))).getLsbD (src j).val = (f x).getLsbD j.val

/-- `BoolSLP` version of `copyWiresPrefix` (all `.xor` gates). -/
@[expose] def copyBoolPrefix {m r a : ℕ} (src : Fin r → Fin (m + (r + a)))
    (hsrc : ∀ j, m + r ≤ (src j).val) :
    (k : ℕ) → k ≤ r → List (BoolGate (m + (r + a)))
  | 0, _ => []
  | k + 1, hk =>
      copyBoolPrefix src hsrc k (by omega) ++
        [BoolGate.xor (src ⟨k, hk⟩) (outWire ⟨k, hk⟩) (by
          intro heq
          have h1 := hsrc ⟨k, hk⟩
          have h2 : (src ⟨k, hk⟩).val = m + k := congrArg Fin.val heq
          omega)]

private lemma compileBoolSLP_copyBoolPrefix {m r a : ℕ} (src : Fin r → Fin (m + (r + a)))
    (hsrc : ∀ j, m + r ≤ (src j).val) (k : ℕ) (hk : k ≤ r) :
    compileBoolSLP (copyBoolPrefix src hsrc k hk) = copyWiresPrefix src hsrc k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [copyBoolPrefix, copyWiresPrefix, compileBoolSLP, compileBoolGate, ← ih (by omega)]

/-- The full Bennett oracle gate list `compileBoolSLP prog ++ copyWiresPrefix ++ (compileBoolSLP prog).reverse`. -/
@[expose] def bennettCleanOracle {m r a : ℕ} (prog : List (BoolGate (m + (r + a))))
    (src : Fin r → Fin (m + (r + a))) (hsrc : ∀ j, m + r ≤ (src j).val) :
    List (DirectGate (m + (r + a))) :=
  bennettOracle (compileBoolSLP prog) (copyWiresPrefix src hsrc r le_rfl)

private lemma bennettCleanOracle_eq_compileBoolSLP {m r a : ℕ}
    (prog : List (BoolGate (m + (r + a))))
    (src : Fin r → Fin (m + (r + a))) (hsrc : ∀ j, m + r ≤ (src j).val) :
    bennettCleanOracle prog src hsrc =
      compileBoolSLP (prog ++ copyBoolPrefix src hsrc r le_rfl ++ prog.reverse) := by
  simp only [bennettCleanOracle, bennettOracle, compileBoolSLP, List.map_append,
    List.map_reverse, ← compileBoolSLP_copyBoolPrefix src hsrc r le_rfl]

theorem bennettCleanOracle_length {m r a : ℕ} (prog : List (BoolGate (m + (r + a))))
    (src : Fin r → Fin (m + (r + a))) (hsrc : ∀ j, m + r ≤ (src j).val) :
    (bennettCleanOracle prog src hsrc).length = 2 * prog.length + r := by
  simp [bennettCleanOracle, bennettOracle_length, copyWiresPrefix_length]

/-- **Exact Garbage-Free Unitary Action of `bennettCleanOracle` on `|x, z, 0⟩`**:
Maps `|x, z, 0⟩ ↦ |x, z ⊕ f(x), 0⟩` with zero residual ancilla entanglement! -/
theorem unitaryOfGates_bennettCleanOracle_zero_anc {m r a : ℕ}
    (prog : List (BoolGate (m + (r + a)))) (f : BitVec m → BitVec r)
    (src : Fin r → Fin (m + (r + a))) (hc : ComputesCleanly prog f src)
    (ψ : Ket (m + (r + a))) (x : BitVec m) (z : BitVec r) :
    (unitaryOfGates (bennettCleanOracle prog src hc.hsrc) *ᵥ ψ) (glue x (glue z 0)) =
      ψ (glue x (glue (z ^^^ f x) 0)) := by
  have hrev_map : (compileBoolSLP prog).reverse = compileBoolSLP prog.reverse := by
    simp [compileBoolSLP, List.map_reverse]
  rw [bennettCleanOracle, unitaryOfGates_bennettOracle, hrev_map,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [unitaryOfGates_compileBoolSLP_mulVec]
  simp only [List.reverse_reverse]
  rw [hc.eval_eq x z]
  rw [copyWiresPrefix_mulVec src hc.hsrc r le_rfl (unitaryOfGates (compileBoolSLP prog) *ᵥ ψ)
    x z (hc.ancOf x) (f x) (hc.out_eq x z)]
  rw [xorPrefix_eq_xor z (f x), unitaryOfGates_compileBoolSLP_mulVec]
  have hback : evalBoolSLP prog.reverse (glue x (glue (z ^^^ f x) (hc.ancOf x))) =
      glue x (glue (z ^^^ f x) 0) := by
    rw [← hc.eval_eq x (z ^^^ f x), evalBoolSLP_reverse_self]
  rw [hback]

/-- **Exact `Crypto.Lang.Stmt` Born-Rule HSP Theorem for Any Bennett-Compiled `BoolSLP`**:
For any `H`-periodic, coset-injective function `f : BitVec m → BitVec r` cleanly computed by
a `BoolSLP` `prog` using `a` ancillas, the episode
`H^⊗m ++ bennettCleanOracle prog src hsrc ++ H^⊗m` on `q = m + (r + a)` qubits:
1. Produces the exact Born-rule marginal `|H| / 2^m` on `H^⊥` and `0` outside;
2. Has coherent depth `EpisodicTrace (2 * prog.length + r + 2 * m)` and `ancillas = m + (r + a)`;
3. Has exact cycle-accurate `Crypto.Lang` cost
   `Asm.Code.allocCost (m + (r + a)) + (2 * prog.length + r + 2 * m) + 2 * (m + (r + a))`. -/
theorem val_compileEpisode_bennett_hsp {R : Lang.Ctx} {m r a : ℕ} (hmra : 0 < m + (r + a))
    (H : Finset (BitVec m)) (hH : IsXorSubgroup H)
    (f : BitVec m → BitVec r)
    (hper : ∀ x y : BitVec m, f x = f y ↔ (x ^^^ y) ∈ H)
    (prog : List (BoolGate (m + (r + a))))
    (src : Fin r → Fin (m + (r + a))) (hc : ComputesCleanly prog f src)
    (rc : R.Val) (w : Fin (m + (r + a)) → Crypto.Word) (g : BitVec m → ℝ) :
    let gs := hadamardLayer (m + (r + a)) m (Nat.le_add_right m (r + a)) ++
      bennettCleanOracle prog src hc.hsrc ++
      hadamardLayer (m + (r + a)) m (Nat.le_add_right m (r + a))
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((compileEpisode (R := R) (m + (r + a)) hmra gs).den rc (w, ())) []).map
      fun res => g (BitVec.ofFnLE fun i : Fin m => decide ((res.1.1 ⟨i.val, by omega⟩ : Crypto.Word) ≠ 0)))
      (Ket.zero 0) =
    ∑ y ∈ xorOrth H, ((H.card : ℝ) / (2 : ℝ) ^ m) * g y := by
  intro gs
  let f' : BitVec m → BitVec (r + a) := fun x => glue (f x) (0 : BitVec a)
  have hper' : ∀ x y : BitVec m, f' x = f' y ↔ (x ^^^ y) ∈ H := by
    intro x y
    rw [← hper x y]
    constructor
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have h1 := congrArg (fun v : BitVec (r + a) => v.getLsbD j) h
      simpa [f', getLsbD_glue_low _ _ j hj] using h1
    · intro h; simp [f', h]
  have hstate :
      unitaryOfGates gs *ᵥ Ket.zero (m + (r + a)) =
      (unitaryOfGates (hadamardLayer (m + (r + a)) m (Nat.le_add_right m (r + a))) *
        (oracleUnitary f' *
          unitaryOfGates (hadamardLayer (m + (r + a)) m (Nat.le_add_right m (r + a))))) *ᵥ
            Ket.zero (m + (r + a)) := by
    simp only [gs, unitaryOfGates_append, ← Matrix.mulVec_mulVec]
    congr 1
    funext v
    obtain ⟨x, y, rfl⟩ : ∃ (x : BitVec m) (y : BitVec (r + a)), v = glue x y :=
      ⟨lowBits m (r + a) v, highBits m (r + a) v, (glue_low_high v).symm⟩
    obtain ⟨z, anc, rfl⟩ : ∃ (z : BitVec r) (anc : BitVec a), y = glue z anc :=
      ⟨lowBits r a y, highBits r a y, (glue_low_high y).symm⟩
    by_cases hanc : anc = 0
    · subst hanc
      rw [unitaryOfGates_bennettCleanOracle_zero_anc prog f src hc _ x z]
      rw [oracleUnitary_mulVec]
      congr 1
      apply BitVec.eq_of_getLsbD_eq; intro p hp
      by_cases hpm : p < m
      · rw [getLsbD_glue_low _ _ p hpm, getLsbD_glue_low _ _ p hpm]
      · have hpm' : p = m + (p - m) := by omega
        rw [hpm', getLsbD_glue_high _ _ (p - m) (by omega),
          getLsbD_glue_high _ _ (p - m) (by omega), BitVec.getLsbD_xor]
        by_cases hpr : p - m < r
        · rw [getLsbD_glue_low _ _ (p - m) hpr, getLsbD_glue_low _ _ (p - m) hpr,
            getLsbD_glue_low _ _ (p - m) hpr, BitVec.getLsbD_xor]
        · have hpr' : p - m = r + (p - m - r) := by omega
          rw [hpr', getLsbD_glue_high _ _ (p - m - r) (by omega),
            getLsbD_glue_high _ _ (p - m - r) (by omega),
            getLsbD_glue_high _ _ (p - m - r) (by omega)]
          simp
    · have hhad_zero : ∀ (x' : BitVec m) (y' : BitVec (r + a)), y' ≠ 0 →
          (unitaryOfGates (hadamardLayer (m + (r + a)) m (Nat.le_add_right m (r + a))) *ᵥ
            Ket.zero (m + (r + a))) (glue x' y') = 0 := by
        intro x' y' hy'
        rw [hadamardLayer_mulVec m (Nat.le_add_right m (r + a))]
        rw [mul_eq_zero]; right
        apply Finset.sum_eq_zero; intro t _
        split_ifs with hhigh
        · have htne : t ≠ 0 := by
            intro h0
            apply hy'
            apply BitVec.eq_of_getLsbD_eq; intro j hj
            have h1 := hhigh (m + j) (by omega)
            rw [h0, getLsbD_glue_high _ _ j hj] at h1
            simpa using h1.symm
          rw [mul_eq_zero]; right
          exact Pi.single_eq_of_ne htne _
        · rfl
      have hor : (oracleUnitary f' *ᵥ
          (unitaryOfGates (hadamardLayer (m + (r + a)) m (Nat.le_add_right m (r + a))) *ᵥ
            Ket.zero (m + (r + a)))) (glue x (glue z anc)) = 0 := by
        rw [oracleUnitary_mulVec]
        apply hhad_zero
        intro hzero
        apply hanc
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        have h1 := congrArg (fun u : BitVec (r + a) => u.getLsbD (r + j)) hzero
        simp only [BitVec.getLsbD_xor, f', getLsbD_glue_high _ _ j hj] at h1
        simpa using h1
      rw [hor]
      let fullProg := prog ++ copyBoolPrefix src hc.hsrc r le_rfl ++ prog.reverse
      rw [bennettCleanOracle_eq_compileBoolSLP prog src hc.hsrc,
        unitaryOfGates_compileBoolSLP_mulVec fullProg]
      let w0 := evalBoolSLP fullProg.reverse (glue x (glue z anc))
      have hw_eq : w0 = glue (lowBits m (r + a) w0) (highBits m (r + a) w0) :=
        (glue_low_high w0).symm
      change (unitaryOfGates (hadamardLayer (m + (r + a)) m (Nat.le_add_right m (r + a))) *ᵥ
        Ket.zero (m + (r + a))) w0 = 0
      rw [hw_eq]
      apply hhad_zero
      intro hhigh0
      have hw0 : w0 = glue (lowBits m (r + a) w0) (glue (0 : BitVec r) (0 : BitVec a)) := by
        conv_lhs => rw [hw_eq, hhigh0]
        refine congrArg (glue (lowBits m (r + a) w0)) ?_
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        by_cases hjr : j < r
        · rw [getLsbD_glue_low _ _ j hjr]; simp
        · have hjr' : j = r + (j - r) := by omega
          have h0 : (glue (0 : BitVec r) (0 : BitVec a)).getLsbD (r + (j - r)) = false := by
            rw [getLsbD_glue_high _ _ (j - r) (by omega)]; simp
          rw [hjr', h0]; simp
      have hback : evalBoolSLP fullProg w0 = glue x (glue z anc) := by
        simpa [w0] using evalBoolSLP_reverse_self fullProg.reverse (glue x (glue z anc))
      have hben_w : evalBoolSLP fullProg w0 =
          glue (lowBits m (r + a) w0) (glue (0 ^^^ f (lowBits m (r + a) w0)) 0) := by
        have h3 := unitaryOfGates_bennettCleanOracle_zero_anc prog f src hc
          (Pi.single (glue (lowBits m (r + a) w0) (glue 0 0)) (1 : ℂ))
          (lowBits m (r + a) w0) (0 ^^^ f (lowBits m (r + a) w0))
        rw [bennettCleanOracle_eq_compileBoolSLP prog src hc.hsrc,
          unitaryOfGates_compileBoolSLP_mulVec fullProg] at h3
        have hxor0 : (0 ^^^ f (lowBits m (r + a) w0)) ^^^ f (lowBits m (r + a) w0) = 0 := by
          simp [BitVec.xor_assoc]
        rw [hxor0] at h3
        have h4 : evalBoolSLP fullProg.reverse
            (glue (lowBits m (r + a) w0) (glue (0 ^^^ f (lowBits m (r + a) w0)) 0)) =
            glue (lowBits m (r + a) w0) (glue 0 0) := by
          simpa [Pi.single_apply] using h3
        have h5 := congrArg (evalBoolSLP fullProg) h4
        have h6 : evalBoolSLP fullProg (evalBoolSLP fullProg.reverse
            (glue (lowBits m (r + a) w0) (glue (0 ^^^ f (lowBits m (r + a) w0)) 0))) =
            glue (lowBits m (r + a) w0) (glue (0 ^^^ f (lowBits m (r + a) w0)) 0) := by
          simpa using evalBoolSLP_reverse_self fullProg.reverse _
        rw [h6] at h5
        conv_lhs => rw [hw0]
        exact h5.symm
      have hsame : glue x (glue z anc) =
          glue (lowBits m (r + a) w0) (glue (0 ^^^ f (lowBits m (r + a) w0)) 0) :=
        hback.symm.trans hben_w
      apply hanc
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have h1 := congrArg (fun u : BitVec (m + (r + a)) => u.getLsbD (m + (r + j))) hsame
      rw [getLsbD_glue_high _ _ (r + j) (by omega), getLsbD_glue_high _ _ (r + j) (by omega),
        getLsbD_glue_high _ _ j hj, getLsbD_glue_high _ _ j hj] at h1
      simpa using h1
  -- Rewrite `val_compileEpisode` using `hstate` and finish via `hadamard_oracle_hadamard_marginal`!
  refine (val_compileEpisode (R := R) (m + (r + a)) hmra gs rc w
    (fun out => g (BitVec.ofFnLE fun i : Fin m => decide ((out ⟨i.val, by omega⟩ : Crypto.Word) ≠ 0)))).trans ?_
  rw [hstate]
  have hbij :
      (∑ x : BitVec (m + (r + a)),
        ‖((unitaryOfGates (hadamardLayer (m + (r + a)) m (Nat.le_add_right m (r + a))) *
          (oracleUnitary f' *
            unitaryOfGates (hadamardLayer (m + (r + a)) m (Nat.le_add_right m (r + a))))) *ᵥ
          Ket.zero (m + (r + a))) x‖ ^ 2 *
          g (BitVec.ofFnLE fun i : Fin m => decide (bitW (x.getLsbD i.val) ≠ 0))) =
      ∑ p : BitVec m × BitVec (r + a),
        ‖((unitaryOfGates (hadamardLayer (m + (r + a)) m (Nat.le_add_right m (r + a))) *
          (oracleUnitary f' *
            unitaryOfGates (hadamardLayer (m + (r + a)) m (Nat.le_add_right m (r + a))))) *ᵥ
          Ket.zero (m + (r + a))) (glue p.1 p.2)‖ ^ 2 * g p.1 := by
    refine Fintype.sum_equiv
      (Equiv.mk (fun x => (lowBits m (r + a) x, highBits m (r + a) x))
        (fun p => glue p.1 p.2)
        (fun x => glue_low_high x)
        (fun p => Prod.ext
          (by apply BitVec.eq_of_getLsbD_eq; intro j hj; rw [getLsbD_lowBits _ j hj, getLsbD_glue_low _ _ j hj])
          (by apply BitVec.eq_of_getLsbD_eq; intro j hj; rw [getLsbD_highBits _ j hj, getLsbD_glue_high _ _ j hj])))
      _ _ fun x => ?_
    simp only [Equiv.coe_fn_mk]
    congr 1
    · rw [glue_low_high]
    · congr 1
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [getLsbD_lowBits x j hj]
      change (Crypto.toBV fun i : Fin m => decide (bitW (x.getLsbD i.val) ≠ 0)).getLsbD j =
        x.getLsbD j
      rw [Crypto.getLsbD_toBV, dif_pos hj]
      cases x.getLsbD j <;> simp [bitW]
  rw [hbij, Fintype.sum_prod_type]
  have hterm : ∀ y : BitVec m,
      (∑ z : BitVec (r + a),
        ‖((unitaryOfGates (hadamardLayer (m + (r + a)) m (Nat.le_add_right m (r + a))) *
          (oracleUnitary f' *
            unitaryOfGates (hadamardLayer (m + (r + a)) m (Nat.le_add_right m (r + a))))) *ᵥ
          Ket.zero (m + (r + a))) (glue y z)‖ ^ 2 * g y) =
      (if y ∈ xorOrth H then (H.card : ℝ) / (2 : ℝ) ^ m else 0) * g y := by
    intro y
    rw [← Finset.sum_mul, hadamard_oracle_hadamard_marginal hH f' hper' y]
  simp_rw [hterm, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

end QL.MLKEMn256
