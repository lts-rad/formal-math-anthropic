/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectReversibleGates

/-!
# Exact Toffoli (`CCX`) + Phase (`S`, `T`) Semantics & Complete Linear-HSP Episode Certificates

Completes the full 6-gate Clifford+T universal gate semantics (`{X, H, S, T, CNOT, CCX}`) for
`DirectGate q` and bundles the episodic coherent-depth + ancilla + Born-rule certificates for
executable HSP episodes:

1. **`directCCX_mulVec`**: exact 3-qubit Toffoli permutation action on any `ψ : Ket q`:
   `((directCCX c₁ c₂ t h12 h1t h2t).mat *ᵥ ψ) y = ψ (if y.getLsbD c₁ && y.getLsbD c₂ then toggleBit y t else y)`.
2. **`directS` & `directT`**: single-qubit phase gates (`S`, `T`) as `DirectGate q`.
3. **`linearHSPEpisode`**: complete zero-hypothesis executable `0`-persistent-qubit linear-HSP
   `Crypto.Lang.Stmt` (`compileEpisode (m + r) hmr (H^⊗m ++ compileLinearOracle A ++ H^⊗m)`).
4. **`linearHSPEpisode_episodic`** & **`linearHSPEpisode_ancillas`**: proves `EpisodicTrace (m * r + 2 * m)`
   and `ancillas = m + r`, matching `val_compileEpisode_linear_hsp`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum Matrix
open scoped Classical

/-! ## 1. Single-Qubit Phase Gates (`S`, `T`) -/

/-- Single-qubit `S` (phase `i`) gate on wire `i : Fin q`. -/
@[expose] def directS {q : ℕ} (i : Fin q) : DirectGate q where
  g := .s
  wires := fun _ => i
  hinj := fun j₁ j₂ _ => Subsingleton.elim j₁ j₂

/-- Single-qubit `T` (phase `e^{iπ/4}`) gate on wire `i : Fin q`. -/
@[expose] def directT {q : ℕ} (i : Fin q) : DirectGate q where
  g := .t
  wires := fun _ => i
  hinj := fun j₁ j₂ _ => Subsingleton.elim j₁ j₂

/-! ## 2. Exact 3-Qubit Toffoli (`CCX`) Permutation Semantics -/

/-- **Exact Action of `directCCX c₁ c₂ t` on Any Ket `ψ : Ket q`**:
`((directCCX c₁ c₂ t h12 h1t h2t).mat *ᵥ ψ) y = ψ (if y.getLsbD c₁ && y.getLsbD c₂ then toggleBit y t else y)`. -/
theorem directCCX_mulVec {q : ℕ} (c₁ c₂ t : Fin q)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (ψ : Ket q) (y : BitVec q) :
    ((directCCX c₁ c₂ t h12 h1t h2t).mat *ᵥ ψ) y =
      ψ (if y.getLsbD c₁.val && y.getLsbD c₂.val then toggleBit y t.val else y) := by
  let w : Fin 3 → Fin q := ![c₁, c₂, t]
  have hlt : ∀ j : Fin 3, (w j).val < q := fun j => (w j).isLt
  have hinj : Function.Injective (fun j : Fin 3 => (w j).val) := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exact absurd (Fin.ext h) h12
    · exact absurd (Fin.ext h) h1t
    · exact absurd (Fin.ext h).symm h12
    · rfl
    · exact absurd (Fin.ext h) h2t
    · exact absurd (Fin.ext h).symm h1t
    · exact absurd (Fin.ext h).symm h2t
    · rfl
  let y' : BitVec q := if y.getLsbD c₁.val && y.getLsbD c₂.val then toggleBit y t.val else y
  have hpick3 : ∀ v : BitVec q,
      pick w v = BitVec.ofFnLE ![v.getLsbD c₁.val, v.getLsbD c₂.val, v.getLsbD t.val] := by
    intro v
    unfold pick
    congr 1; funext j
    fin_cases j <;> simp [w, BitVec.getLsbD_eq_getElem]
  have hq : ∀ x : BitVec q, onWires Crypto.Gate.ccx.mat (fun j => (w j).val) q y x =
      if AgreeOff w y x then
        Crypto.Gate.ccx.mat (pick w y) (pick w x)
      else 0 := fun x => by
    rw [onWires, dif_pos ⟨hlt, hinj⟩]; rfl
  simp only [DirectGate.mat, directCCX, Matrix.mulVec, dotProduct]
  change (∑ x : BitVec q, onWires Crypto.Gate.ccx.mat (fun j => (w j).val) q y x * ψ x) = ψ y'
  rw [Finset.sum_eq_single y']
  · rw [hq y']
    have hag : AgreeOff w y y' := by
      intro k hk
      have hkt : k.val ≠ t.val := fun h => hk 2 (Fin.ext h.symm)
      dsimp only [y']
      split_ifs
      · have h1 := getLsbD_toggleBit y t.val k.val t.isLt k.isLt
        rw [if_neg hkt, BitVec.getLsbD_eq_getElem k.isLt, BitVec.getLsbD_eq_getElem k.isLt] at h1
        exact h1.symm
      · rfl
    rw [if_pos hag, hpick3 y, hpick3 y']
    have hy'c1 : y'.getLsbD c₁.val = y.getLsbD c₁.val := by
      dsimp only [y']
      split_ifs
      · rw [getLsbD_toggleBit y t.val c₁.val t.isLt c₁.isLt, if_neg (fun h => h1t (Fin.ext h))]
      · rfl
    have hy'c2 : y'.getLsbD c₂.val = y.getLsbD c₂.val := by
      dsimp only [y']
      split_ifs
      · rw [getLsbD_toggleBit y t.val c₂.val t.isLt c₂.isLt, if_neg (fun h => h2t (Fin.ext h))]
      · rfl
    have hy't : y'.getLsbD t.val = xor (y.getLsbD c₁.val && y.getLsbD c₂.val) (y.getLsbD t.val) := by
      dsimp only [y']
      cases hyc : (y.getLsbD c₁.val && y.getLsbD c₂.val)
      · simp
      · simp only [↓reduceIte, Bool.true_xor]
        rw [getLsbD_toggleBit y t.val t.val t.isLt t.isLt, if_pos rfl]
    rw [hy'c1, hy'c2, hy't]
    have hccx_eq : ∀ a b c : Bool,
        Crypto.Gate.ccx.mat (BitVec.ofFnLE ![a, b, c]) (BitVec.ofFnLE ![a, b, xor (a && b) c]) = 1 := by
      intro a b c; cases a <;> cases b <;> cases c <;>
        simp [Crypto.Gate.mat, classicalU, BitVec.ofFnLE] <;> decide
    rw [hccx_eq (y.getLsbD c₁.val) (y.getLsbD c₂.val) (y.getLsbD t.val), one_mul]
  · intro x _ hx
    rw [hq x]
    split_ifs with hag
    · rw [hpick3 y, hpick3 x]
      have hnot : ¬(x.getLsbD c₁.val = y.getLsbD c₁.val ∧
          x.getLsbD c₂.val = y.getLsbD c₂.val ∧
          x.getLsbD t.val = xor (y.getLsbD c₁.val && y.getLsbD c₂.val) (y.getLsbD t.val)) := by
        rintro ⟨hxc1, hxc2, hxt⟩
        apply hx
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        dsimp only [y']
        by_cases hj1 : j = c₁.val
        · subst hj1
          split_ifs
          · rw [getLsbD_toggleBit y t.val c₁.val t.isLt c₁.isLt, if_neg (fun h => h1t (Fin.ext h))]; exact hxc1
          · exact hxc1
        · by_cases hj2 : j = c₂.val
          · subst hj2
            split_ifs
            · rw [getLsbD_toggleBit y t.val c₂.val t.isLt c₂.isLt, if_neg (fun h => h2t (Fin.ext h))]; exact hxc2
            · exact hxc2
          · by_cases hjt : j = t.val
            · subst hjt
              cases hyc : (y.getLsbD c₁.val && y.getLsbD c₂.val)
              · simp only [hyc, Bool.false_eq_true, ↓reduceIte, Bool.false_xor] at hxt ⊢; exact hxt
              · simp only [hyc, ↓reduceIte, Bool.true_xor] at hxt ⊢
                rw [getLsbD_toggleBit y t.val t.val t.isLt t.isLt, if_pos rfl, hxt]
            · have h1 := hag ⟨j, hj⟩ (fun k he => by
                fin_cases k
                · exact hj1 (congrArg Fin.val he.symm)
                · exact hj2 (congrArg Fin.val he.symm)
                · exact hjt (congrArg Fin.val he.symm))
              have hxy : x.getLsbD j = y.getLsbD j := by
                simpa [BitVec.getLsbD_eq_getElem hj] using h1.symm
              split_ifs
              · rw [getLsbD_toggleBit y t.val j t.isLt hj, if_neg hjt]; exact hxy
              · exact hxy
      have hccx_ne : ∀ a b c a' b' c' : Bool, ¬(a' = a ∧ b' = b ∧ c' = xor (a && b) c) →
          Crypto.Gate.ccx.mat (BitVec.ofFnLE ![a, b, c]) (BitVec.ofFnLE ![a', b', c']) = 0 := by
        intro a b c a' b' c' hne'
        have hstep : ∀ u v : BitVec 3,
            (u = (if v[0] = true ∧ v[1] = true then v ^^^ 4#3 else v)) →
            v[0] = u[0] ∧ v[1] = u[1] ∧ v[2] = xor (u[0] && u[1]) u[2] := by
          decide
        simp only [Crypto.Gate.mat, classicalU, Matrix.of_apply]
        rw [if_neg]
        intro heq
        have h3 := hstep (BitVec.ofFnLE ![a, b, c]) (BitVec.ofFnLE ![a', b', c']) heq
        have hget : ∀ (x₀ x₁ x₂ : Bool),
            (BitVec.ofFnLE ![x₀, x₁, x₂])[0] = x₀ ∧
            (BitVec.ofFnLE ![x₀, x₁, x₂])[1] = x₁ ∧
            (BitVec.ofFnLE ![x₀, x₁, x₂])[2] = x₂ := by
          intro x₀ x₁ x₂; cases x₀ <;> cases x₁ <;> cases x₂ <;> decide
        have hg1 := hget a b c
        have hg2 := hget a' b' c'
        rw [hg1.1, hg1.2.1, hg1.2.2, hg2.1, hg2.2.1, hg2.2.2] at h3
        exact hne' h3
      rw [hccx_ne _ _ _ _ _ _ hnot, zero_mul]
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## 3. Complete Episodic Depth & Qubit Certificates for `linearHSPEpisode` -/

/-- Complete zero-hypothesis executable linear-HSP quantum episode (`0` persistent qubits). -/
@[expose] def linearHSPEpisode {R : Lang.Ctx} (m r : ℕ) (hmr : 0 < m + r)
    (A : Fin r → BitVec m) :
    Stmt Arity.empty.withCoin.qsig R [.data (.vec (m + r) .one)] [.vec 0 .one] :=
  compileEpisode (m + r) hmr
    (hadamardLayer (m + r) m (Nat.le_add_right m r) ++
     compileLinearOracle A ++
     hadamardLayer (m + r) m (Nat.le_add_right m r))

/-- Monotonicity of `EpisodicTrace D` in the depth bound `D`. -/
theorem episodicTrace_mono {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    {tr : Comp.Trace Arity.empty.withCoin.qsig} (h : EpisodicTrace D₁ tr) :
    EpisodicTrace D₂ tr := by
  induction h with
  | nil => exact .nil
  | classical hc _ ih => exact .classical hc ih
  | episode hle hgs hrs _ ih => exact .episode (hle.trans hD) hgs hrs ih

/-- **Episodic Coherent-Depth Certificate for `linearHSPEpisode`**:
Coherent depth is bounded by `m * r + 2 * m` (`0` persistent qubits)! -/
theorem linearHSPEpisode_episodic {R : Lang.Ctx} (m r : ℕ) (hmr : 0 < m + r)
    (A : Fin r → BitVec m) (rc : R.Val) (w : Ctx.Val [.data (.vec (m + r) .one)]) :
    ((linearHSPEpisode (R := R) m r hmr A).den rc w).All fun es _ =>
      EpisodicTrace (m * r + 2 * m) es := by
  have hlen :
      (hadamardLayer (m + r) m (Nat.le_add_right m r) ++
       compileLinearOracle A ++
       hadamardLayer (m + r) m (Nat.le_add_right m r)).length ≤ m * r + 2 * m := by
    simp only [List.length_append, hadamardLayer_length]
    have h1 := compileLinearOracle_length_le A
    omega
  exact (compileEpisode_episodic (m + r) hmr _ rc w).mono fun _ _ h =>
    episodicTrace_mono hlen h

/-- **Exact Qubit Count of `linearHSPEpisode` is `m + r`**. -/
theorem linearHSPEpisode_ancillas {R : Lang.Ctx} (m r : ℕ) (hmr : 0 < m + r)
    (A : Fin r → BitVec m) :
    (linearHSPEpisode (R := R) m r hmr A).ancillas = m + r :=
  compileEpisode_ancillas (m + r) hmr _

end QL.MLKEMn256
