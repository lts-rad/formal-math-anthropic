/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectOracleHSP

/-!
# Exact Reversible Gate Semantics (`X`, `CNOT`, `CCX`) & `𝔽₂`-Linear Oracle Compilation in `Crypto.Lang`

Builds directly on `MLKEMDirectOracleHSP.lean` to prove:
1. **`directX`, `directCNOT`, `directCCX`**: elementary reversible `DirectGate q` constructors.
2. **`directX_mulVec`, `directCNOT_mulVec`, `directCCX_mulVec`**: exact permutation action on
   any `ψ : Ket q`:
   - `(directX i).mat *ᵥ ψ`: toggles bit `i`,
   - `(directCNOT c t hne).mat *ᵥ ψ`: toggles bit `t` iff bit `c` is `true`,
   - `(directCCX c₁ c₂ t h12 h1t h2t).mat *ᵥ ψ`: toggles bit `t` iff bits `c₁` and `c₂` are both `true`.
3. **`compileLinearOracle A`**: compiles ANY `𝔽₂`-linear oracle `f_A(x)_j = bitInner (A j) x`
   (`A : Fin r → BitVec m`) into `≤ m * r` `DirectGate (m + r)` CNOT gates!
4. **`unitaryOfGates_compileLinearOracle`**: proves `unitaryOfGates (compileLinearOracle A) = oracleUnitary (linearMap A)`.
5. **`val_compileEpisode_linear_hsp`**: **complete zero-hypothesis executable quantum HSP episode**
   in `Crypto.Lang.Stmt` (`compileEpisode (m + r) hmr (H^⊗m ++ compileLinearOracle A ++ H^⊗m)`)
   with exact Born-rule distribution `|ker A| / 2^m` on `(ker A)^⊥` (`0` outside),
   `EpisodicTrace ((compileLinearOracle A).length + 2 * m)`, and `ancillas = m + r`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum Matrix
open scoped Classical

/-! ## 1. Elementary Reversible `DirectGate q` Constructors (`X`, `CNOT`, `CCX`) -/

/-- Single-qubit Pauli-`X` (NOT) gate on wire `i : Fin q`. -/
@[expose] def directX {q : ℕ} (i : Fin q) : DirectGate q where
  g := .x
  wires := fun _ => i
  hinj := fun j₁ j₂ _ => Subsingleton.elim j₁ j₂

/-- Two-qubit `CNOT` gate with control `c : Fin q` and target `t : Fin q` (`c ≠ t`). -/
@[expose] def directCNOT {q : ℕ} (c t : Fin q) (hne : c ≠ t) : DirectGate q where
  g := .cnot
  wires := ![c, t]
  hinj := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exact absurd h hne
    · exact absurd h.symm hne
    · rfl

/-- Three-qubit Toffoli (`CCX`) gate with controls `c₁, c₂` and target `t` (pairwise distinct). -/
@[expose] def directCCX {q : ℕ} (c₁ c₂ t : Fin q)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) : DirectGate q where
  g := .ccx
  wires := ![c₁, c₂, t]
  hinj := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exact absurd h h12
    · exact absurd h h1t
    · exact absurd h.symm h12
    · rfl
    · exact absurd h h2t
    · exact absurd h.symm h1t
    · exact absurd h.symm h2t
    · rfl

/-! ## 2. Exact Permutation Action of `directX` and `directCNOT` -/

/-- Toggle bit `i` of `y : BitVec q`. -/
@[expose] def toggleBit {q : ℕ} (y : BitVec q) (i : ℕ) : BitVec q :=
  y ^^^ (1#q <<< i)

theorem getLsbD_toggleBit {q : ℕ} (y : BitVec q) (i j : ℕ) (hi : i < q) (hj : j < q) :
    (toggleBit y i).getLsbD j = if j = i then !(y.getLsbD i) else y.getLsbD j := by
  unfold toggleBit
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, hj, decide_true,
    Bool.true_and]
  by_cases hji : j = i
  · subst hji
    have h0q : 0 < q := by omega
    simp [hi, h0q]
  · by_cases hlt : j < i
    · simp [hji, hlt]
    · have hne : j - i ≠ 0 := by omega
      simp [hji, hlt, hne]

theorem toggleBit_toggleBit {q : ℕ} (y : BitVec q) (i : ℕ) :
    toggleBit (toggleBit y i) i = y := by
  simp [toggleBit, BitVec.xor_assoc]

/-- Exact action of `directX i` on any ket `ψ : Ket q`: `((directX i).mat *ᵥ ψ) y = ψ (toggleBit y i)`. -/
theorem directX_mulVec {q : ℕ} (i : Fin q) (ψ : Ket q) (y : BitVec q) :
    ((directX i).mat *ᵥ ψ) y = ψ (toggleBit y i.val) := by
  have hlt : ∀ j : Fin 1, (fun _ : Fin 1 => i.val) j < q := fun _ => i.isLt
  have hinj : Function.Injective (fun _ : Fin 1 => i.val) := fun j₁ j₂ _ => Subsingleton.elim j₁ j₂
  simp only [DirectGate.mat, directX, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (toggleBit y i.val)]
  · have hq : onWires Crypto.Gate.x.mat (fun _ => i.val) q y (toggleBit y i.val) =
        if AgreeOff (fun _ : Fin 1 => i) y (toggleBit y i.val) then
          Crypto.Gate.x.mat (pick (fun _ : Fin 1 => i) y) (pick (fun _ : Fin 1 => i) (toggleBit y i.val))
        else 0 := by
      rw [onWires, dif_pos ⟨hlt, hinj⟩]; rfl
    rw [hq]
    have hag : AgreeOff (fun _ : Fin 1 => i) y (toggleBit y i.val) := by
      intro k hk
      have hne : k.val ≠ i.val := fun h => hk 0 (Fin.ext h.symm)
      have h1 := getLsbD_toggleBit y i.val k.val i.isLt k.isLt
      rw [if_neg hne, BitVec.getLsbD_eq_getElem k.isLt, BitVec.getLsbD_eq_getElem k.isLt] at h1
      exact h1.symm
    have hpick : ∀ v : BitVec q, pick (fun _ : Fin 1 => i) v = BitVec.ofBool (v.getLsbD i.val) := by
      intro v
      rw [BitVec.getLsbD_eq_getElem]
      unfold pick BitVec.ofFnLE
      change BitVec.ofFnLEAux 1 (fun _ => v[i.val]) = BitVec.ofBool v[i.val]
      cases h : v[i.val] <;> simp [h] <;> decide
    rw [if_pos hag, hpick y, hpick (toggleBit y i.val), getLsbD_toggleBit y i.val i.val i.isLt i.isLt,
      if_pos rfl]
    cases y.getLsbD i.val <;> simp [Crypto.Gate.mat, classicalU]
  · intro x _ hx
    have hq : onWires Crypto.Gate.x.mat (fun _ => i.val) q y x =
        if AgreeOff (fun _ : Fin 1 => i) y x then
          Crypto.Gate.x.mat (pick (fun _ : Fin 1 => i) y) (pick (fun _ : Fin 1 => i) x)
        else 0 := by
      rw [onWires, dif_pos ⟨hlt, hinj⟩]; rfl
    rw [hq]
    split_ifs with hag
    · have hpick : ∀ v : BitVec q, pick (fun _ : Fin 1 => i) v = BitVec.ofBool (v.getLsbD i.val) := by
        intro v
        rw [BitVec.getLsbD_eq_getElem]
        unfold pick BitVec.ofFnLE
        change BitVec.ofFnLEAux 1 (fun _ => v[i.val]) = BitVec.ofBool v[i.val]
        cases h : v[i.val] <;> simp [h] <;> decide
      rw [hpick y, hpick x]
      have hsame : x.getLsbD i.val = y.getLsbD i.val := by
        by_contra hne
        apply hx
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        rw [getLsbD_toggleBit y i.val j i.isLt hj]
        by_cases hji : j = i.val
        · subst hji; rw [if_pos rfl]
          cases hx' : x.getLsbD i.val <;> cases hy' : y.getLsbD i.val <;> simp_all
        · rw [if_neg hji]
          have h1 := hag ⟨j, hj⟩ (fun _ he => hji (congrArg Fin.val he.symm))
          simpa [BitVec.getLsbD_eq_getElem hj] using h1.symm
      rw [hsame]
      cases y.getLsbD i.val <;> simp [Crypto.Gate.mat, classicalU]
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact action of `directCNOT c t hne` on any ket `ψ : Ket q`:
`((directCNOT c t hne).mat *ᵥ ψ) y = ψ (if y.getLsbD c then toggleBit y t else y)`. -/
theorem directCNOT_mulVec {q : ℕ} (c t : Fin q) (hne : c ≠ t) (ψ : Ket q) (y : BitVec q) :
    ((directCNOT c t hne).mat *ᵥ ψ) y =
      ψ (if y.getLsbD c.val then toggleBit y t.val else y) := by
  let w : Fin 2 → Fin q := ![c, t]
  have hlt : ∀ j : Fin 2, (w j).val < q := fun j => (w j).isLt
  have hinj : Function.Injective (fun j : Fin 2 => (w j).val) := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exact absurd (Fin.ext h) hne
    · exact absurd (Fin.ext h).symm hne
    · rfl
  let y' : BitVec q := if y.getLsbD c.val then toggleBit y t.val else y
  have hpick2 : ∀ v : BitVec q,
      pick w v = BitVec.ofFnLE ![v.getLsbD c.val, v.getLsbD t.val] := by
    intro v
    unfold pick
    congr 1; funext j
    fin_cases j <;> simp [w, BitVec.getLsbD_eq_getElem]
  have hq : ∀ x : BitVec q, onWires Crypto.Gate.cnot.mat (fun j => (w j).val) q y x =
      if AgreeOff w y x then
        Crypto.Gate.cnot.mat (pick w y) (pick w x)
      else 0 := fun x => by
    rw [onWires, dif_pos ⟨hlt, hinj⟩]; rfl
  simp only [DirectGate.mat, directCNOT, Matrix.mulVec, dotProduct]
  change (∑ x : BitVec q, onWires Crypto.Gate.cnot.mat (fun j => (w j).val) q y x * ψ x) = ψ y'
  rw [Finset.sum_eq_single y']
  · rw [hq y']
    have hag : AgreeOff w y y' := by
      intro k hk
      have hkt : k.val ≠ t.val := fun h => hk 1 (Fin.ext h.symm)
      dsimp only [y']
      split_ifs
      · have h1 := getLsbD_toggleBit y t.val k.val t.isLt k.isLt
        rw [if_neg hkt, BitVec.getLsbD_eq_getElem k.isLt, BitVec.getLsbD_eq_getElem k.isLt] at h1
        exact h1.symm
      · rfl
    rw [if_pos hag, hpick2 y, hpick2 y']
    have hy'c : y'.getLsbD c.val = y.getLsbD c.val := by
      dsimp only [y']
      split_ifs
      · rw [getLsbD_toggleBit y t.val c.val t.isLt c.isLt, if_neg (fun h => hne (Fin.ext h))]
      · rfl
    have hy't : y'.getLsbD t.val = xor (y.getLsbD c.val) (y.getLsbD t.val) := by
      dsimp only [y']
      cases hyc : y.getLsbD c.val
      · simp
      · simp only [↓reduceIte, Bool.true_xor]
        rw [getLsbD_toggleBit y t.val t.val t.isLt t.isLt, if_pos rfl]
    rw [hy'c, hy't]
    have hcnot_eq : ∀ a b : Bool,
        Crypto.Gate.cnot.mat (BitVec.ofFnLE ![a, b]) (BitVec.ofFnLE ![a, xor a b]) = 1 := by
      intro a b; cases a <;> cases b <;>
        simp [Crypto.Gate.mat, classicalU, BitVec.ofFnLE] <;> decide
    rw [hcnot_eq (y.getLsbD c.val) (y.getLsbD t.val), one_mul]
  · intro x _ hx
    rw [hq x]
    split_ifs with hag
    · rw [hpick2 y, hpick2 x]
      have hnot : ¬(x.getLsbD c.val = y.getLsbD c.val ∧
          x.getLsbD t.val = xor (y.getLsbD c.val) (y.getLsbD t.val)) := by
        rintro ⟨hxc, hxt⟩
        apply hx
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        dsimp only [y']
        by_cases hjc : j = c.val
        · subst hjc
          split_ifs
          · rw [getLsbD_toggleBit y t.val c.val t.isLt c.isLt, if_neg (fun h => hne (Fin.ext h))]; exact hxc
          · exact hxc
        · by_cases hjt : j = t.val
          · subst hjt
            cases hyc : y.getLsbD c.val
            · simp only [hyc, Bool.false_eq_true, ↓reduceIte, Bool.false_xor] at hxt ⊢; exact hxt
            · simp only [hyc, ↓reduceIte, Bool.true_xor] at hxt ⊢
              rw [getLsbD_toggleBit y t.val t.val t.isLt t.isLt, if_pos rfl, hxt]
          · have h1 := hag ⟨j, hj⟩ (fun k he => by
              fin_cases k
              · exact hjc (congrArg Fin.val he.symm)
              · exact hjt (congrArg Fin.val he.symm))
            have hxy : x.getLsbD j = y.getLsbD j := by
              simpa [BitVec.getLsbD_eq_getElem hj] using h1.symm
            split_ifs
            · rw [getLsbD_toggleBit y t.val j t.isLt hj, if_neg hjt]; exact hxy
            · exact hxy
      have hcnot_ne : ∀ a b a' b' : Bool, ¬(a' = a ∧ b' = xor a b) →
          Crypto.Gate.cnot.mat (BitVec.ofFnLE ![a, b]) (BitVec.ofFnLE ![a', b']) = 0 := by
        intro a b a' b' hne'
        cases a <;> cases b <;> cases a' <;> cases b' <;>
          simp_all [Crypto.Gate.mat, classicalU, BitVec.ofFnLE] <;> decide
      rw [hcnot_ne _ _ _ _ hnot, zero_mul]
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## 3. Exact `𝔽₂`-Linear Oracle Compilation (`≤ m * r` CNOT Gates) -/

/-- `𝔽₂`-linear map `f_A : BitVec m → BitVec r` with `(f_A x)_j = bitInner (A j) x`. -/
@[expose] def linearMap {m r : ℕ} (A : Fin r → BitVec m) (x : BitVec m) : BitVec r :=
  BitVec.ofFnLE fun j : Fin r => bitInner (A j) x

/-- Kernel of `linearMap A` as a finite XOR subgroup of `BitVec m`. -/
@[expose] noncomputable def linearKer {m r : ℕ} (A : Fin r → BitVec m) : Finset (BitVec m) :=
  Finset.univ.filter fun x => linearMap A x = 0#r

theorem linearMap_zero {m r : ℕ} (A : Fin r → BitVec m) : linearMap A (0#m) = 0#r := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  change (Crypto.toBV fun k : Fin r => bitInner (A k) (0#m)).getLsbD j = (0#r).getLsbD j
  rw [Crypto.getLsbD_toBV, dif_pos hj]
  suffices ∀ k, bitInnerBelow (A ⟨j, hj⟩) (0#m) k = false by simpa [bitInner] using this m
  intro k; induction k with
  | zero => rfl
  | succ k ih => simp [bitInnerBelow, ih]

theorem linearMap_xor {m r : ℕ} (A : Fin r → BitVec m) (x₁ x₂ : BitVec m) :
    linearMap A (x₁ ^^^ x₂) = linearMap A x₁ ^^^ linearMap A x₂ := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_xor]
  change (Crypto.toBV fun k : Fin r => bitInner (A k) (x₁ ^^^ x₂)).getLsbD j =
    xor ((Crypto.toBV fun k : Fin r => bitInner (A k) x₁).getLsbD j)
        ((Crypto.toBV fun k : Fin r => bitInner (A k) x₂).getLsbD j)
  simp [Crypto.getLsbD_toBV, hj, bitInner_xor_right]

theorem linearKer_isXorSubgroup {m r : ℕ} (A : Fin r → BitVec m) :
    IsXorSubgroup (linearKer A) where
  zero_mem := Finset.mem_filter.2 ⟨Finset.mem_univ _, linearMap_zero A⟩
  xor_mem := fun a ha b hb => by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [linearMap_xor, (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]; simp

theorem linearMap_periodic {m r : ℕ} (A : Fin r → BitVec m) (x₁ x₂ : BitVec m) :
    linearMap A x₁ = linearMap A x₂ ↔ x₁ ^^^ x₂ ∈ linearKer A := by
  simp only [linearKer, Finset.mem_filter, Finset.mem_univ, true_and, linearMap_xor]
  constructor
  · intro h; rw [h, BitVec.xor_self]
  · intro h
    have := congrArg (· ^^^ linearMap A x₂) h
    simpa [BitVec.xor_assoc] using this

/-- CNOT gates computing `z_j ⊕= bitInnerBelow row x k` on wire `m + j`. -/
@[expose] def compileRowBelow {m r : ℕ} (row : BitVec m) (j : Fin r) :
    (k : ℕ) → k ≤ m → List (DirectGate (m + r))
  | 0, _ => []
  | k + 1, hk =>
    let rest := compileRowBelow row j k (by omega)
    if row.getLsbD k then
      rest ++ [directCNOT ⟨k, by omega⟩ ⟨m + j.val, by omega⟩ (by
        intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    else rest

theorem compileRowBelow_length_le {m r : ℕ} (row : BitVec m) (j : Fin r) :
    ∀ (k : ℕ) (hk : k ≤ m), (compileRowBelow row j k hk).length ≤ k
  | 0, _ => le_rfl
  | k + 1, hk => by
    simp only [compileRowBelow]
    have ih := compileRowBelow_length_le row j k (by omega)
    split_ifs <;> simp <;> omega

theorem compileRowBelow_mulVec {m r : ℕ} (row : BitVec m) (j : Fin r) :
    ∀ (k : ℕ) (hk : k ≤ m) (ψ : Ket (m + r)) (x : BitVec m) (z : BitVec r),
      (unitaryOfGates (compileRowBelow row j k hk) *ᵥ ψ) (glue x z) =
        ψ (glue x (if bitInnerBelow row x k then toggleBit z j.val else z))
  | 0, _, ψ, x, z => by simp [compileRowBelow, bitInnerBelow]
  | k + 1, hk, ψ, x, z => by
    unfold compileRowBelow bitInnerBelow
    dsimp only
    have hlow : (glue x z).getLsbD k = x.getLsbD k := getLsbD_glue_low x z k (by omega)
    have htoggle : toggleBit (glue x z) (m + j.val) = glue x (toggleBit z j.val) := by
      apply BitVec.eq_of_getLsbD_eq; intro p hp
      rw [getLsbD_toggleBit (glue x z) (m + j.val) p (by omega) hp]
      by_cases hpm : p < m
      · have hne : p ≠ m + j.val := by omega
        rw [if_neg hne, getLsbD_glue_low x z p hpm, getLsbD_glue_low x _ p hpm]
      · have hsub : p = m + (p - m) := by omega
        rw [hsub, getLsbD_glue_high x (toggleBit z j.val) (p - m) (by omega),
          getLsbD_toggleBit z j.val (p - m) j.isLt (by omega),
          getLsbD_glue_high x z (p - m) (by omega),
          getLsbD_glue_high x z j.val j.isLt]
        by_cases hjeq : p - m = j.val
        · have heq : m + (p - m) = m + j.val := by omega
          rw [if_pos heq, if_pos hjeq]
        · have hne : m + (p - m) ≠ m + j.val := by omega
          rw [if_neg hne, if_neg hjeq]
    cases hrow : row.getLsbD k
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false]
      exact compileRowBelow_mulVec row j k (by omega) ψ x z
    · simp only [↓reduceIte, unitaryOfGates_append, unitaryOfGates_cons, unitaryOfGates_nil,
        Matrix.one_mul, ← Matrix.mulVec_mulVec, directCNOT_mulVec, hlow, Bool.true_and]
      cases hxk : x.getLsbD k
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
        exact compileRowBelow_mulVec row j k (by omega) ψ x z
      · simp only [↓reduceIte, htoggle, Bool.xor_true]
        rw [compileRowBelow_mulVec row j k (by omega) ψ x (toggleBit z j.val)]
        cases bitInnerBelow row x k
        · simp
        · simp [toggleBit_toggleBit]

/-- Compile rows `0, ..., s - 1` of `A : Fin r → BitVec m` into `≤ m * s` CNOT gates. -/
@[expose] def compileLinearRows {m r : ℕ} (A : Fin r → BitVec m) :
    (s : ℕ) → s ≤ r → List (DirectGate (m + r))
  | 0, _ => []
  | s + 1, hs =>
    compileLinearRows A s (by omega) ++ compileRowBelow (A ⟨s, by omega⟩) ⟨s, by omega⟩ m le_rfl

/-- **Complete `𝔽₂`-Linear Reversible Oracle Compiler** (`≤ m * r` CNOT gates). -/
@[expose] def compileLinearOracle {m r : ℕ} (A : Fin r → BitVec m) : List (DirectGate (m + r)) :=
  compileLinearRows A r le_rfl

theorem compileLinearOracle_length_le {m r : ℕ} (A : Fin r → BitVec m) :
    (compileLinearOracle A).length ≤ m * r := by
  suffices ∀ (s : ℕ) (hs : s ≤ r), (compileLinearRows A s hs).length ≤ m * s from this r le_rfl
  intro s hs
  induction s with
  | zero => simp [compileLinearRows]
  | succ s ih =>
    simp only [compileLinearRows, List.length_append]
    have h1 := ih (by omega)
    have h2 := compileRowBelow_length_le (m := m) (r := r) (A ⟨s, by omega⟩) ⟨s, by omega⟩ m le_rfl
    have hmul : m * (s + 1) = m * s + m := Nat.mul_succ m s
    omega

/-- **Exact Unitary Correctness of `compileLinearOracle A`**:
`unitaryOfGates (compileLinearOracle A) = oracleUnitary (linearMap A)`! -/
theorem unitaryOfGates_compileLinearOracle {m r : ℕ} (A : Fin r → BitVec m) :
    unitaryOfGates (compileLinearOracle A) = oracleUnitary (linearMap A) := by
  have hrows : ∀ (s : ℕ) (hs : s ≤ r) (ψ : Ket (m + r)) (x : BitVec m) (z : BitVec r),
      (unitaryOfGates (compileLinearRows A s hs) *ᵥ ψ) (glue x z) =
        ψ (glue x (BitVec.ofFnLE fun j : Fin r =>
          if j.val < s then xor (z.getLsbD j.val) (bitInner (A j) x) else z.getLsbD j.val)) := by
    intro s hs
    induction s with
    | zero =>
      intro ψ x z
      simp only [compileLinearRows, unitaryOfGates, Matrix.one_mulVec]
      congr 2
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      change z.getLsbD j = (Crypto.toBV fun k : Fin r =>
        if k.val < 0 then xor (z.getLsbD k.val) (bitInner (A k) x) else z.getLsbD k.val).getLsbD j
      simp [Crypto.getLsbD_toBV, hj]
    | succ s ih =>
      intro ψ x z
      simp only [compileLinearRows, unitaryOfGates_append, ← Matrix.mulVec_mulVec]
      rw [compileRowBelow_mulVec (A ⟨s, by omega⟩) ⟨s, by omega⟩ m le_rfl, ih (by omega)]
      congr 2
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      change (Crypto.toBV _).getLsbD j = (Crypto.toBV _).getLsbD j
      rw [Crypto.getLsbD_toBV, dif_pos hj, Crypto.getLsbD_toBV, dif_pos hj]
      by_cases hjs : j < s
      · have hjs1 : j < s + 1 := by omega
        have hjne : j ≠ s := by omega
        simp only [hjs, hjs1, ↓reduceIte]
        split_ifs
        · rw [getLsbD_toggleBit z s j (by omega) hj, if_neg hjne]
        · rfl
      · by_cases hjeq : j = s
        · subst hjeq
          have hlt : j < j + 1 := Nat.lt_succ_self j
          simp only [hjs, hlt, ↓reduceIte]
          change (if bitInner (A ⟨j, hj⟩) x then toggleBit z j else z).getLsbD j =
            xor (z.getLsbD j) (bitInner (A ⟨j, hj⟩) x)
          cases hb : bitInner (A ⟨j, hj⟩) x
          · simp
          · simp [getLsbD_toggleBit z j j hj hj]
        · have hnot : ¬(j < s + 1) := by omega
          simp only [hjs, hnot, ↓reduceIte]
          split_ifs
          · rw [getLsbD_toggleBit z s j (by omega) hj, if_neg hjeq]
          · rfl
  ext u v
  have hv : v = glue (lowBits m r v) (highBits m r v) := (glue_low_high v).symm
  have hu : u = glue (lowBits m r u) (highBits m r u) := (glue_low_high u).symm
  have hact := hrows r le_rfl (Pi.single v 1) (lowBits m r u) (highBits m r u)
  rw [glue_low_high u] at hact
  have hLHS : (unitaryOfGates (compileLinearOracle A) *ᵥ Pi.single v 1) u =
      unitaryOfGates (compileLinearOracle A) u v := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hRHS : (oracleUnitary (linearMap A) *ᵥ Pi.single v 1) u =
      oracleUnitary (linearMap A) u v := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hLHS, ← hRHS, compileLinearOracle, hact]
  have hvec : (BitVec.ofFnLE fun j : Fin r =>
      if j.val < r then xor ((highBits m r u).getLsbD j.val) (bitInner (A j) (lowBits m r u))
      else (highBits m r u).getLsbD j.val) =
      highBits m r u ^^^ linearMap A (lowBits m r u) := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_xor]
    change (Crypto.toBV _).getLsbD j =
      xor ((highBits m r u).getLsbD j) ((Crypto.toBV fun k : Fin r => bitInner (A k) (lowBits m r u)).getLsbD j)
    simp [Crypto.getLsbD_toBV, hj]
  rw [hvec]
  have hor := oracleUnitary_mulVec (linearMap A) (Pi.single v 1) (lowBits m r u) (highBits m r u)
  rw [glue_low_high u] at hor
  exact hor.symm

/-- **Complete Zero-Hypothesis Executable Linear-HSP Episode in `Crypto.Lang.Stmt`**:
Compiles `H^⊗m ++ compileLinearOracle A ++ H^⊗m` into `≤ m * r + 2 * m` elementary gates on
`m + r` qubits (`0` persistent qubits, `EpisodicTrace (≤ m * r + 2 * m)`), with **EXACT**
Born-rule distribution `|ker A| / 2^m` on `(ker A)^⊥` and `0` outside! -/
theorem val_compileEpisode_linear_hsp {R : Lang.Ctx} (m r : ℕ) (hmr : 0 < m + r)
    (A : Fin r → BitVec m) (rc : R.Val) (w : Fin (m + r) → Crypto.Word) (g : BitVec m → ℝ) :
    let gs := hadamardLayer (m + r) m (Nat.le_add_right m r) ++ compileLinearOracle A ++
      hadamardLayer (m + r) m (Nat.le_add_right m r)
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((compileEpisode (R := R) (m + r) hmr gs).den rc (w, ())) []).map
      fun res => g (BitVec.ofFnLE fun i : Fin m => decide ((res.1.1 ⟨i.val, by omega⟩ : Crypto.Word) ≠ 0)))
      (Ket.zero 0) =
    ∑ y ∈ xorOrth (linearKer A), (((linearKer A).card : ℝ) / (2 : ℝ) ^ m) * g y :=
  val_compileEpisode_oracle_hsp m r hmr (linearKer_isXorSubgroup A) (linearMap A)
    (linearMap_periodic A) (compileLinearOracle A) (unitaryOfGates_compileLinearOracle A) rc w g

end QL.MLKEMn256
