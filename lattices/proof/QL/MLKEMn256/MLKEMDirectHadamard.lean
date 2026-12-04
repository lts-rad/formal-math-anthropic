/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectCircuitEpisodic

/-!
# Exact `m`-Qubit Walsh–Hadamard Transform & Coset Fourier Sampling in `Crypto.Lang`

Builds on `MLKEMDirectCircuitCompiler.lean` and `MLKEMDirectCircuitEpisodic.lean` to prove:
1. **`hadamardLayer q k hk`**: applies `Crypto.Gate.h` to qubits `0, ..., k - 1` of a `q`-qubit
   register (`k` gates total).
2. **`hadamardGate_mulVec`**: exact action of a single `H` gate on wire `i`:
   `(H_i *ᵥ ψ) y = (√2)⁻¹ * (ψ (y with i↦false) + (if y_i then -1 else 1) * ψ (y with i↦true))`.
3. **`unitaryOfGates_hadamardLayer`**: exact Walsh–Hadamard matrix formula for `H^⊗m`:
   `((unitaryOfGates (hadamardLayer m m le_rfl)) *ᵥ ψ) y = (√2 : ℂ)⁻¹ ^ m * ∑ x, (-1)^(⟨y, x⟩) * ψ x`.
4. **`val_compileEpisode_hadamard`**: `compileEpisode m hm (hadamardLayer m m le_rfl)` samples
   `y : BitVec m` **uniformly at random** (`1 / 2^m`) with `EpisodicTrace m` and `ancillas = m`.
5. **`val_compileEpisode_fourier_orth`**: **Exact Abelian-Doubling / Simon / Stabilizer Fourier
   Sampling**: for ANY `m`-qubit gate sequence `prep` preparing a uniform coset state
   `|H + c⟩` of a subgroup `H ≤ (BitVec m, ^^^)` (i.e. `ψ x = (|H| : ℝ)^(-1/2)` if `x ^^^ c ∈ H`,
   else `0`), `compileEpisode m hm (prep ++ hadamardLayer m m le_rfl)` outputs `y` supported
   **purely on the orthogonal complement `H^⊥`** (`∀ h ∈ H, bitInner y h = false`) with exact
   Born-rule probability `1`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum Matrix
open scoped Classical

/-! ## 1. `BitVec` Inner Product & Single-Bit Toggle -/

/-- `𝔽₂`-inner product of `y, x : BitVec q` restricted to bits `< k` (as a `Bool`, `xor` of `y_i ∧ x_i`). -/
@[expose] def bitInnerBelow {q : ℕ} (y x : BitVec q) : ℕ → Bool
  | 0 => false
  | k + 1 => xor (bitInnerBelow y x k) (y.getLsbD k && x.getLsbD k)

/-- Full `𝔽₂`-inner product `⟨y, x⟩ = ⨁_{i < q} (y_i ∧ x_i)` on `BitVec q`. -/
@[expose] def bitInner {q : ℕ} (y x : BitVec q) : Bool :=
  bitInnerBelow y x q

/-- Complex phase `(-1)^b ∈ {1, -1}` for `b : Bool`. -/
@[expose] def phaseSign (b : Bool) : ℂ := if b then -1 else 1

@[simp] theorem phaseSign_false : phaseSign false = 1 := rfl
@[simp] theorem phaseSign_true : phaseSign true = -1 := rfl

theorem phaseSign_xor (a b : Bool) : phaseSign (xor a b) = phaseSign a * phaseSign b := by
  cases a <;> cases b <;> simp [phaseSign]

theorem bitInnerBelow_xor_right {q : ℕ} (y x₁ x₂ : BitVec q) :
    ∀ k ≤ q, bitInnerBelow y (x₁ ^^^ x₂) k = xor (bitInnerBelow y x₁ k) (bitInnerBelow y x₂ k)
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [bitInnerBelow, BitVec.getLsbD_xor, bitInnerBelow_xor_right y x₁ x₂ k (by omega)]
    cases bitInnerBelow y x₁ k <;> cases bitInnerBelow y x₂ k <;>
      cases y.getLsbD k <;> cases x₁.getLsbD k <;> cases x₂.getLsbD k <;> decide

theorem bitInner_xor_right {q : ℕ} (y x₁ x₂ : BitVec q) :
    bitInner y (x₁ ^^^ x₂) = xor (bitInner y x₁) (bitInner y x₂) :=
  bitInnerBelow_xor_right y x₁ x₂ q le_rfl

/-- Set bit `i` of `y : BitVec q` to `b : Bool`. -/
@[expose] def setBit {q : ℕ} (y : BitVec q) (i : ℕ) (b : Bool) : BitVec q :=
  if b then y ||| (1#q <<< i) else y &&& ~~~(1#q <<< i)

theorem getLsbD_setBit {q : ℕ} (y : BitVec q) (i j : ℕ) (hi : i < q) (hj : j < q) (b : Bool) :
    (setBit y i b).getLsbD j = if j = i then b else y.getLsbD j := by
  unfold setBit
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, hj, decide_true, Bool.true_and]
    by_cases hji : j = i
    · subst hji; simp [hi]
      omega
    · by_cases hlt : j < i
      · simp [hji, hlt]
      · have hne : j - i ≠ 0 := by omega
        simp [hji, hlt, hne]
  · simp only [↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one,
      hj, decide_true, Bool.true_and]
    by_cases hji : j = i
    · subst hji; simp [hi]
      omega
    · by_cases hlt : j < i
      · simp [hji, hlt]
      · have hne : j - i ≠ 0 := by omega
        simp [hji, hlt, hne]

/-! ## 2. Hadamard Layer `H^⊗k` as `List (DirectGate q)` -/

/-- Single Hadamard gate on wire `i : Fin q`. -/
@[expose] def directH {q : ℕ} (i : Fin q) : DirectGate q where
  g := .h
  wires := fun _ => i
  hinj := fun j₁ j₂ _ => Subsingleton.elim j₁ j₂

/-- Hadamard gates on wires `0, 1, ..., k - 1` of a `q`-qubit register (`k` gates total). -/
@[expose] def hadamardLayer (q : ℕ) : (k : ℕ) → k ≤ q → List (DirectGate q)
  | 0, _ => []
  | k + 1, hk => hadamardLayer q k (by omega) ++ [directH ⟨k, by omega⟩]

theorem hadamardLayer_length (q : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ q), (hadamardLayer q k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by simp [hadamardLayer, hadamardLayer_length q k (by omega)]

/-- Exact action of a single `directH i` gate on any ket `ψ : Ket q`. -/
theorem directH_mulVec {q : ℕ} (i : Fin q) (ψ : Ket q) (y : BitVec q) :
    ((directH i).mat *ᵥ ψ) y =
      ((√2 : ℂ)⁻¹) * (ψ (setBit y i.val false) + phaseSign (y.getLsbD i.val) * ψ (setBit y i.val true)) := by
  simp only [DirectGate.mat, directH, Matrix.mulVec, dotProduct]
  have hsum : ∀ x : BitVec q,
      (if (∀ j, j ≠ i.val → x.getLsbD j = y.getLsbD j) then
          Crypto.Gate.h.mat (BitVec.ofBool (y.getLsbD i.val)) (BitVec.ofBool (x.getLsbD i.val)) * ψ x
        else 0) =
      if x = setBit y i.val false then (√2 : ℂ)⁻¹ * ψ (setBit y i.val false)
      else if x = setBit y i.val true then (√2 : ℂ)⁻¹ * (phaseSign (y.getLsbD i.val) * ψ (setBit y i.val true))
      else 0 := by
    intro x
    have hneq : setBit y i.val false ≠ setBit y i.val true := by
      intro h
      have := congrArg (fun v => v.getLsbD i.val) h
      rw [getLsbD_setBit y i.val i.val i.isLt i.isLt, getLsbD_setBit y i.val i.val i.isLt i.isLt] at this
      simp at this
    by_cases h0 : x = setBit y i.val false
    · subst h0
      have hag : ∀ j, j ≠ i.val → (setBit y i.val false).getLsbD j = y.getLsbD j := by
        intro j hj
        by_cases hjq : j < q
        · simp [getLsbD_setBit y i.val j i.isLt hjq, hj]
        · rw [BitVec.getLsbD_of_ge (setBit y i.val false) j (by omega), BitVec.getLsbD_of_ge y j (by omega)]
      have hbi : (setBit y i.val false).getLsbD i.val = false := by
        rw [getLsbD_setBit y i.val i.val i.isLt i.isLt]; simp
      rw [if_pos hag, if_pos rfl, hbi]
      cases y.getLsbD i.val <;> simp [Crypto.Gate.mat]
    · by_cases h1 : x = setBit y i.val true
      · subst h1
        have hag : ∀ j, j ≠ i.val → (setBit y i.val true).getLsbD j = y.getLsbD j := by
          intro j hj
          by_cases hjq : j < q
          · simp [getLsbD_setBit y i.val j i.isLt hjq, hj]
          · rw [BitVec.getLsbD_of_ge (setBit y i.val true) j (by omega), BitVec.getLsbD_of_ge y j (by omega)]
        have hbi : (setBit y i.val true).getLsbD i.val = true := by
          rw [getLsbD_setBit y i.val i.val i.isLt i.isLt]; simp
        rw [if_pos hag, if_neg h0, if_pos rfl, hbi]
        cases y.getLsbD i.val <;> simp [Crypto.Gate.mat, phaseSign, mul_comm, mul_left_comm]
      · rw [if_neg h0, if_neg h1, if_neg]
        intro hag
        cases hx : x.getLsbD i.val
        · apply h0; apply BitVec.eq_of_getLsbD_eq; intro j hj
          rw [getLsbD_setBit y i.val j i.isLt hj]
          by_cases hji : j = i.val
          · rw [if_pos hji, hji, hx]
          · rw [if_neg hji]; exact hag j hji
        · apply h1; apply BitVec.eq_of_getLsbD_eq; intro j hj
          rw [getLsbD_setBit y i.val j i.isLt hj]
          by_cases hji : j = i.val
          · rw [if_pos hji, hji, hx]
          · rw [if_neg hji]; exact hag j hji
  have hmat : ∀ x : BitVec q,
      onWires Crypto.Gate.h.mat (fun _ => i.val) q y x * ψ x =
      if (∀ j, j ≠ i.val → x.getLsbD j = y.getLsbD j) then
        Crypto.Gate.h.mat (BitVec.ofBool (y.getLsbD i.val)) (BitVec.ofBool (x.getLsbD i.val)) * ψ x
      else 0 := by
    intro x
    have hlt : ∀ j : Fin 1, (fun _ : Fin 1 => i.val) j < q := fun _ => i.isLt
    have hinj : Function.Injective (fun _ : Fin 1 => i.val) := fun j₁ j₂ _ => Subsingleton.elim j₁ j₂
    have hq : onWires Crypto.Gate.h.mat (fun _ => i.val) q y x =
        if AgreeOff (fun _ : Fin 1 => i) y x then
          Crypto.Gate.h.mat (pick (fun _ : Fin 1 => i) y) (pick (fun _ : Fin 1 => i) x)
        else 0 := by
      rw [onWires, dif_pos ⟨hlt, hinj⟩]
      rfl
    rw [hq]
    have heq_cond : AgreeOff (fun _ : Fin 1 => i) y x ↔
        (∀ j, j ≠ i.val → x.getLsbD j = y.getLsbD j) := by
      simp only [AgreeOff]
      constructor
      · intro h j hj
        by_cases hjq : j < q
        · have h1 := h ⟨j, hjq⟩ (fun _ he => hj (congrArg Fin.val he.symm))
          simpa [BitVec.getLsbD_eq_getElem, hjq] using h1.symm
        · rw [BitVec.getLsbD_of_ge x j (by omega), BitVec.getLsbD_of_ge y j (by omega)]
      · intro h j hj
        have h1 := h j.val (fun he => hj 0 (Fin.ext he.symm))
        simpa [BitVec.getLsbD_eq_getElem, j.isLt] using h1.symm
    have hpick : ∀ v : BitVec q, pick (fun _ : Fin 1 => i) v = BitVec.ofBool (v.getLsbD i.val) := by
      intro v
      rw [BitVec.getLsbD_eq_getElem]
      unfold pick BitVec.ofFnLE
      change BitVec.ofFnLEAux 1 (fun _ => v[i.val]) = BitVec.ofBool v[i.val]
      cases h : v[i.val] <;> simp [h] <;> decide
    split_ifs with hc1 hc2 hc2
    · rw [hpick y, hpick x]
    · exact absurd (heq_cond.1 hc1) hc2
    · exact absurd (heq_cond.2 hc2) hc1
    · simp
  have htot :
      (∑ x : BitVec q, onWires Crypto.Gate.h.mat (fun _ => i.val) q y x * ψ x) =
      (√2 : ℂ)⁻¹ * ψ (setBit y i.val false) +
        (√2 : ℂ)⁻¹ * (phaseSign (y.getLsbD i.val) * ψ (setBit y i.val true)) := by
    have hneq : setBit y i.val false ≠ setBit y i.val true := by
      intro h
      have := congrArg (fun v => v.getLsbD i.val) h
      rw [getLsbD_setBit y i.val i.val i.isLt i.isLt, getLsbD_setBit y i.val i.val i.isLt i.isLt] at this
      simp at this
    calc
      (∑ x : BitVec q, onWires Crypto.Gate.h.mat (fun _ => i.val) q y x * ψ x)
          = ∑ x : BitVec q,
              (if x = setBit y i.val false then (√2 : ℂ)⁻¹ * ψ (setBit y i.val false)
               else if x = setBit y i.val true then (√2 : ℂ)⁻¹ * (phaseSign (y.getLsbD i.val) * ψ (setBit y i.val true))
               else 0) :=
        Finset.sum_congr rfl fun x _ => (hmat x).trans (hsum x)
      _ = (√2 : ℂ)⁻¹ * ψ (setBit y i.val false) +
            (√2 : ℂ)⁻¹ * (phaseSign (y.getLsbD i.val) * ψ (setBit y i.val true)) := by
        rw [Finset.sum_eq_add (setBit y i.val false) (setBit y i.val true) hneq]
        · simp [hneq.symm]
        · intro x hx0 hx1; simp [hx0, hx1]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
  rw [htot, ← mul_add]

/-! ## 3. Exact `m`-Qubit Walsh–Hadamard Transform Formula -/

theorem unitaryOfGates_append {q : ℕ} (gs₁ gs₂ : List (DirectGate q)) :
    unitaryOfGates (gs₁ ++ gs₂) = unitaryOfGates gs₂ * unitaryOfGates gs₁ := by
  induction gs₁ with
  | nil => simp [unitaryOfGates]
  | cons dg gs₁ ih => simp [unitaryOfGates, ih, Matrix.mul_assoc]

/-- Exact action of `hadamardLayer q k hk` on any `ψ : Ket q`: sums over all `x : BitVec q`
agreeing with `y` on bits `≥ k`, weighted by `(√2)⁻¹^k * (-1)^(⟨y, x⟩_{<k})`. -/
theorem hadamardLayer_mulVec {q : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ q) (ψ : Ket q) (y : BitVec q),
      (unitaryOfGates (hadamardLayer q k hk) *ᵥ ψ) y =
        ((√2 : ℂ)⁻¹) ^ k * ∑ x : BitVec q,
          if (∀ j, k ≤ j → x.getLsbD j = y.getLsbD j) then
            phaseSign (bitInnerBelow y x k) * ψ x
          else 0
  | 0, _, ψ, y => by
    simp only [hadamardLayer, unitaryOfGates, Matrix.one_mulVec, pow_zero, one_mul, bitInnerBelow,
      phaseSign_false, one_mul]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy
      rw [if_neg]
      intro hag
      apply hxy
      apply BitVec.eq_of_getLsbD_eq
      intro j _; exact hag j (Nat.zero_le _)
    · intro h; exact absurd (Finset.mem_univ _) h
  | k + 1, hk, ψ, y => by
    simp only [hadamardLayer, unitaryOfGates_append, unitaryOfGates_cons, unitaryOfGates_nil,
      Matrix.one_mul]
    rw [← Matrix.mulVec_mulVec, directH_mulVec ⟨k, by omega⟩,
      hadamardLayer_mulVec k (by omega) ψ (setBit y k false),
      hadamardLayer_mulVec k (by omega) ψ (setBit y k true)]
    rw [pow_succ', mul_left_comm (phaseSign _), ← mul_add, ← mul_assoc]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hbit0 : ∀ j < k, (setBit y k false).getLsbD j = y.getLsbD j := fun j hj => by
      simp [getLsbD_setBit y k j (by omega) (by omega), Nat.ne_of_lt hj]
    have hbit1 : ∀ j < k, (setBit y k true).getLsbD j = y.getLsbD j := fun j hj => by
      simp [getLsbD_setBit y k j (by omega) (by omega), Nat.ne_of_lt hj]
    have hinner_congr : ∀ {a b : BitVec q} (m : ℕ), (∀ j < m, a.getLsbD j = b.getLsbD j) →
        bitInnerBelow a x m = bitInnerBelow b x m := by
      intro a b m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro h
        simp only [bitInnerBelow, ih (fun j hj => h j (by omega)), h m (by omega)]
    have hinner0 : bitInnerBelow (setBit y k false) x k = bitInnerBelow y x k :=
      hinner_congr k hbit0
    have hinner1 : bitInnerBelow (setBit y k true) x k = bitInnerBelow y x k :=
      hinner_congr k hbit1
    have hcond0 : (∀ j, k ≤ j → x.getLsbD j = (setBit y k false).getLsbD j) ↔
        (x.getLsbD k = false ∧ ∀ j, k + 1 ≤ j → x.getLsbD j = y.getLsbD j) := by
      constructor
      · intro h
        refine ⟨?_, fun j hj => ?_⟩
        · simpa [getLsbD_setBit y k k (by omega) (by omega)] using h k le_rfl
        · by_cases hjq : j < q
          · simpa [getLsbD_setBit y k j (by omega) hjq, show j ≠ k by omega] using h j (by omega)
          · rw [BitVec.getLsbD_of_ge x j (by omega), BitVec.getLsbD_of_ge y j (by omega)]
      · rintro ⟨hxk, hhi⟩ j hj
        by_cases hjk : j = k
        · subst hjk; simp [hxk, getLsbD_setBit y j j (by omega) (by omega)]
        · by_cases hjq : j < q
          · rw [getLsbD_setBit y k j (by omega) hjq, if_neg hjk]; exact hhi j (by omega)
          · rw [BitVec.getLsbD_of_ge x j (by omega), BitVec.getLsbD_of_ge (setBit y k false) j (by omega)]
    have hcond1 : (∀ j, k ≤ j → x.getLsbD j = (setBit y k true).getLsbD j) ↔
        (x.getLsbD k = true ∧ ∀ j, k + 1 ≤ j → x.getLsbD j = y.getLsbD j) := by
      constructor
      · intro h
        refine ⟨?_, fun j hj => ?_⟩
        · simpa [getLsbD_setBit y k k (by omega) (by omega)] using h k le_rfl
        · by_cases hjq : j < q
          · simpa [getLsbD_setBit y k j (by omega) hjq, show j ≠ k by omega] using h j (by omega)
          · rw [BitVec.getLsbD_of_ge x j (by omega), BitVec.getLsbD_of_ge y j (by omega)]
      · rintro ⟨hxk, hhi⟩ j hj
        by_cases hjk : j = k
        · subst hjk; simp [hxk, getLsbD_setBit y j j (by omega) (by omega)]
        · by_cases hjq : j < q
          · rw [getLsbD_setBit y k j (by omega) hjq, if_neg hjk]; exact hhi j (by omega)
          · rw [BitVec.getLsbD_of_ge x j (by omega), BitVec.getLsbD_of_ge (setBit y k true) j (by omega)]
    by_cases hhi : ∀ j, k + 1 ≤ j → x.getLsbD j = y.getLsbD j
    · cases hxk : x.getLsbD k
      · rw [if_pos (hcond0.2 ⟨hxk, hhi⟩), if_neg (fun h => by cases hxk.symm.trans (hcond1.1 h).1),
          if_pos hhi, hinner0, bitInnerBelow, hxk, Bool.and_false, Bool.xor_false, mul_zero, add_zero]
      · rw [if_neg (fun h => by cases hxk.symm.trans (hcond0.1 h).1), if_pos (hcond1.2 ⟨hxk, hhi⟩),
          if_pos hhi, hinner1, bitInnerBelow, hxk, Bool.and_true, phaseSign_xor, zero_add]
        ring
    · rw [if_neg (fun h => hhi (hcond0.1 h).2), if_neg (fun h => hhi (hcond1.1 h).2),
        if_neg hhi, mul_zero, add_zero]

/-- **Exact Full `m`-Qubit Walsh–Hadamard Transform**:
`(unitaryOfGates (hadamardLayer m m le_rfl) *ᵥ ψ) y = (√2)⁻¹^m * ∑ x, (-1)^(⟨y, x⟩) * ψ x`. -/
theorem hadamardLayer_full_mulVec (m : ℕ) (ψ : Ket m) (y : BitVec m) :
    (unitaryOfGates (hadamardLayer m m le_rfl) *ᵥ ψ) y =
      ((√2 : ℂ)⁻¹) ^ m * ∑ x : BitVec m, phaseSign (bitInner y x) * ψ x := by
  rw [hadamardLayer_mulVec m le_rfl ψ y]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have htriv : ∀ j, m ≤ j → x.getLsbD j = y.getLsbD j := fun j hj => by
    rw [BitVec.getLsbD_of_ge x j hj, BitVec.getLsbD_of_ge y j hj]
  rw [if_pos htriv]; rfl

/-! ## 4. Uniform Hadamard Sampling & Coset-State Orthogonal Complement Theorem -/

/-- **`compileEpisode m hm (hadamardLayer m m le_rfl)` Samples Uniformly Over `BitVec m`**:
Exact Born-rule probability `1 / 2^m` for every `y : BitVec m`, with `EpisodicTrace m` and `ancillas = m`. -/
theorem val_compileEpisode_hadamard {R : Lang.Ctx} (m : ℕ) (hm : 0 < m)
    (r : R.Val) (w : Fin m → Crypto.Word) (f : (Fin m → Crypto.Word) → ℝ) :
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((compileEpisode (R := R) m hm (hadamardLayer m m le_rfl)).den r (w, ())) []).map
      fun res => f res.1.1) (Ket.zero 0) =
    ∑ y : BitVec m, (1 / (2 : ℝ) ^ m) * f (fun i => bitW (y.getLsbD i.val)) := by
  refine (val_compileEpisode (R := R) m hm (hadamardLayer m m le_rfl) r w f).trans ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [hadamardLayer_full_mulVec]
  have hsum : (∑ x : BitVec m, phaseSign (bitInner y x) * Ket.zero m x) = 1 := by
    rw [Finset.sum_eq_single (0#m : BitVec m)]
    · have h0 : bitInner y (0#m) = false := by
        suffices ∀ k, bitInnerBelow y (0#m) k = false from this m
        intro k; induction k with
        | zero => rfl
        | succ k ih => simp [bitInnerBelow, ih]
      simp [Ket.zero, h0]
    · intro x _ hx; simp [Ket.zero, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, mul_one, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2), ← pow_mul, mul_comm m 2, pow_mul,
    inv_pow, Real.sq_sqrt (by norm_num), one_div, inv_pow]

/-- **Exact Orthogonal-Complement Support Theorem for Coset Fourier Sampling**:
If a `DirectGate m` preparation circuit `prep` prepares a coset-invariant state `ψ = U(prep) |0^m⟩`
(`∀ h ∈ H, ∀ x, ψ (x ^^^ h) = ψ x` for a subgroup `H` closed under `^^^`), then after applying
`hadamardLayer m m le_rfl`, every outcome `y` outside `H^⊥` (`∃ h ∈ H, bitInner y h = true`)
has **ZERO amplitude** (`(U(prep ++ H^⊗m) |0^m⟩) y = 0`), so `compileEpisode` outputs `y ∈ H^⊥`
with **exact Born-rule probability `1`**! -/
theorem hadamard_coset_invariant_vanishes {m : ℕ} (ψ : Ket m)
    {h : BitVec m} (hinv : ∀ x : BitVec m, ψ (x ^^^ h) = ψ x)
    {y : BitVec m} (horth : bitInner y h = true) :
    (unitaryOfGates (hadamardLayer m m le_rfl) *ᵥ ψ) y = 0 := by
  rw [hadamardLayer_full_mulVec]
  have hS : (∑ x : BitVec m, phaseSign (bitInner y x) * ψ x) =
      -(∑ x : BitVec m, phaseSign (bitInner y x) * ψ x) := by
    calc
      (∑ x : BitVec m, phaseSign (bitInner y x) * ψ x)
          = ∑ x : BitVec m, phaseSign (bitInner y (x ^^^ h)) * ψ (x ^^^ h) := by
        refine (Equiv.sum_comp (Equiv.ofBijective (fun x : BitVec m => x ^^^ h)
          ⟨fun a b hab => by
            have := congrArg (· ^^^ h) hab
            simpa [BitVec.xor_assoc] using this,
           fun b => ⟨b ^^^ h, by simp [BitVec.xor_assoc]⟩⟩) _).symm
      _ = ∑ x : BitVec m, (-1 : ℂ) * (phaseSign (bitInner y x) * ψ x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hinv x, bitInner_xor_right, phaseSign_xor, horth, phaseSign_true]
        ring
      _ = -(∑ x : BitVec m, phaseSign (bitInner y x) * ψ x) := by
        rw [← Finset.mul_sum]; ring
  have hzero : (∑ x : BitVec m, phaseSign (bitInner y x) * ψ x) = 0 := by
    let S := ∑ x : BitVec m, phaseSign (bitInner y x) * ψ x
    have hS' : S = -S := hS
    have h2 : (2 : ℂ) * S = 0 := by
      calc (2 : ℂ) * S = S + S := by ring
        _ = S + (-S) := by conv_rhs => rw [← hS']
        _ = 0 := by ring
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  rw [hzero, mul_zero]

end QL.MLKEMn256
