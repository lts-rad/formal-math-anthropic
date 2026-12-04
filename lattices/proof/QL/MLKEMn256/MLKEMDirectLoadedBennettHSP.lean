/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectStage2Unitary
public import QL.MLKEMn256.MLKEMDirectFullSubgroupRecovery

/-!
# Runtime Classical-Bit-Loaded Bennett `BoolSLP` HSP Episode in `Crypto.Lang`

Lifts `val_compileEpisode_bennett_hsp` (`MLKEMDirectBennettHSP.lean`) to **runtime classical inputs**
`inp : Fin m_in → Crypto.Word` (e.g., packed ML-KEM public-key bits `packPubKeyBits64 d A_mat t_vec`
from `MLKEMDirectLatticeAndPack.lean`) inside a **single, fixed, instance-independent**
`Crypto.Lang.Stmt` (`compileLoadedPlacedEpisode`):

1. **`shiftWire`** & **`shiftPlaced`**: lifts any `n`-qubit `Placed n Crypto.Gate` circuit onto
   the high `n` qubits `[m_in .. m_in + n)` of an `(m_in + n)`-qubit register, leaving the low
   `m_in` classical-input qubits untouched.
2. **`blockDiag_shiftPlaced`**: proves exact block-diagonality on `glue inp v`:
   `(circuitOperator (shiftPlacedList m_in l) *ᵥ ψ) (glue inp v) =
    (circuitOperator l *ᵥ (fun w => ψ (glue inp w))) v`.
3. **`loadedBennettOraclePlaced`** & **`loadedBennettHSPPlaced`**: a single fixed
   `List (Placed (m_in + (m + (r + a))) Crypto.Gate)` of exact length `2 * prog.length + r + 2 * m`
   executing `H^⊗m · U_{f(inp, ·)} · H^⊗m` on the high `m + r + a` qubits controlled by the runtime
   public-key bits `inp` on the low `m_in` qubits!
4. **`val_compileLoadedBennettHSP`**: for EVERY runtime input `inp : Fin m_in → Crypto.Word`, if
   `prog` computes an `H`-periodic function `f(inp, ·) : BitVec m → BitVec r` into `src` (leaving
   `inp`, `x`, `z` untouched), then `compileLoadedPlacedEpisode` samples `y ∈ xorOrth H` on wires
   `[m_in .. m_in + m)` with exact Born-rule probability `|H| / 2^m` (and `0` outside `xorOrth H`),
   with `EpisodicTrace (m_in + (2 * prog.length + r + 2 * m))` and exact `1`-cycle/gate `Stmt.cost`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix
open scoped Classical

/-! ## 1. Wire-Shift Combinator & Exact Block-Diagonality on `glue inp v` -/

/-- Shift wire `i : Fin n` to `m_in + i : Fin (m_in + n)`. -/
@[expose] def shiftWire (m_in n : ℕ) (i : Fin n) : Fin (m_in + n) :=
  ⟨m_in + i.val, by omega⟩

theorem shiftWire_injective (m_in n : ℕ) : Function.Injective (shiftWire m_in n) := by
  intro i j h
  have hv := congrArg Fin.val h
  dsimp [shiftWire] at hv
  exact Fin.ext (by omega)

/-- Shift a `DirectGate n` onto the high `n` qubits `[m_in .. m_in + n)`. -/
@[expose] def shiftDirectGate (m_in : ℕ) {n : ℕ} (dg : DirectGate n) : DirectGate (m_in + n) where
  g := dg.g
  wires := fun j => shiftWire m_in n (dg.wires j)
  hinj := (shiftWire_injective m_in n).comp dg.hinj

/-- Shift a `Placed n Crypto.Gate` onto the high `n` qubits `[m_in .. m_in + n)`. -/
@[expose] def shiftPlaced (m_in : ℕ) {n : ℕ} (p : Placed n Crypto.Gate) : Placed (m_in + n) Crypto.Gate :=
  ⟨p.gate, fun j => shiftWire m_in n (p.qubit j), (shiftWire_injective m_in n).comp p.distinct⟩

/-- Shift a list of `Placed n Crypto.Gate`s onto the high `n` qubits `[m_in .. m_in + n)`. -/
@[expose] def shiftPlacedList (m_in : ℕ) {n : ℕ} (l : List (Placed n Crypto.Gate)) :
    List (Placed (m_in + n) Crypto.Gate) :=
  l.map (shiftPlaced m_in)

@[simp] theorem shiftPlacedList_length (m_in : ℕ) {n : ℕ} (l : List (Placed n Crypto.Gate)) :
    (shiftPlacedList m_in l).length = l.length :=
  List.length_map _

private lemma getLsbD_ofFnLE_eq {n : ℕ} (f : Fin n → Bool) (j : ℕ) :
    (BitVec.ofFnLE f).getLsbD j = if h : j < n then f ⟨j, h⟩ else false :=
  Crypto.getLsbD_toBV f j

/-- Single-gate block-diagonality: `(shiftPlaced m_in p).operator` preserves the low `m_in` bits
and applies `p.operator` to the high `n` bits! -/
theorem shiftPlaced_operator_mulVec (m_in : ℕ) {n : ℕ} (p : Placed n Crypto.Gate)
    (ψ : BitVec (m_in + n) → ℂ) (inp : BitVec m_in) (v : BitVec n) :
    ((shiftPlaced m_in p).operator *ᵥ ψ) (glue inp v) =
      (p.operator *ᵥ (fun w => ψ (glue inp w))) v := by
  unfold shiftPlaced Placed.operator onQubits
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  let q_shift : Fin p.gate.numQubits → Fin (m_in + n) := fun j => shiftWire m_in n (p.qubit j)
  have hsum : (∑ x : BitVec (m_in + n),
      (if AgreeOff q_shift (glue inp v) x then p.gate.mat (pick q_shift (glue inp v)) (pick q_shift x) else 0) * ψ x) =
      ∑ y : BitVec m_in × BitVec n,
      (if AgreeOff q_shift (glue inp v) (glue y.1 y.2)
       then p.gate.mat (pick q_shift (glue inp v)) (pick q_shift (glue y.1 y.2))
       else 0) * ψ (glue y.1 y.2) :=
    Fintype.sum_equiv
      { toFun := fun x => (lowBits m_in n x, highBits m_in n x)
        invFun := fun y => glue y.1 y.2
        left_inv := glue_low_high
        right_inv := fun y => Prod.ext (lowBits_glue y.1 y.2) (highBits_glue y.1 y.2) }
      _ _ (fun x => by simp [glue_low_high])
  change (∑ x : BitVec (m_in + n),
      (if AgreeOff q_shift (glue inp v) x then p.gate.mat (pick q_shift (glue inp v)) (pick q_shift x) else 0) * ψ x) = _
  rw [hsum, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single inp]
  · refine Finset.sum_congr rfl fun w _ => ?_
    have hcond :
        AgreeOff q_shift (glue inp v) (glue inp w) ↔
        AgreeOff p.qubit v w := by
      unfold AgreeOff
      constructor
      · intro h k hk
        have hk' : ∀ j, q_shift j ≠ shiftWire m_in n k :=
          fun j heq => hk j (shiftWire_injective m_in n heq)
        have h1 := h (shiftWire m_in n k) hk'
        change (glue inp v).getLsbD (m_in + k.val) = (glue inp w).getLsbD (m_in + k.val) at h1
        rw [getLsbD_glue_high _ _ k.val k.isLt, getLsbD_glue_high _ _ k.val k.isLt] at h1
        exact h1
      · intro h k hk
        by_cases hkm : k.val < m_in
        · change (glue inp v).getLsbD k.val = (glue inp w).getLsbD k.val
          rw [getLsbD_glue_low _ _ k.val hkm, getLsbD_glue_low _ _ k.val hkm]
        · let k' : Fin n := ⟨k.val - m_in, by omega⟩
          have hkeq : k = shiftWire m_in n k' := Fin.ext (by dsimp [shiftWire, k']; omega)
          have hk' : ∀ j, p.qubit j ≠ k' := fun j heq => hk j (by rw [hkeq]; exact congrArg (shiftWire m_in n) heq)
          have h1 : v.getLsbD k'.val = w.getLsbD k'.val := h k' hk'
          rw [hkeq]
          change (glue inp v).getLsbD (m_in + k'.val) = (glue inp w).getLsbD (m_in + k'.val)
          rw [getLsbD_glue_high _ _ k'.val k'.isLt, getLsbD_glue_high _ _ k'.val k'.isLt]
          exact h1
    have hpick : ∀ u : BitVec n,
        pick q_shift (glue inp u) = pick p.qubit u := by
      intro u
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      unfold pick
      rw [getLsbD_ofFnLE_eq, getLsbD_ofFnLE_eq]
      simp only [hj, ↓reduceDIte]
      change (glue inp u).getLsbD (m_in + (p.qubit ⟨j, hj⟩).val) = u.getLsbD (p.qubit ⟨j, hj⟩).val
      exact getLsbD_glue_high inp u (p.qubit ⟨j, hj⟩).val (p.qubit ⟨j, hj⟩).isLt
    simp only [hcond, hpick v, hpick w]
    rfl
  · intro inp' _ hne
    refine Finset.sum_eq_zero fun w _ => ?_
    have hnot : ¬AgreeOff q_shift (glue inp v) (glue inp' w) := by
      intro hall
      apply hne
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have hnr : ∀ i, q_shift i ≠ ⟨j, by omega⟩ := by
        intro i hi; have hv := congrArg Fin.val hi; dsimp [q_shift, shiftWire] at hv; omega
      have h1 : (glue inp v).getLsbD j = (glue inp' w).getLsbD j := hall ⟨j, by omega⟩ hnr
      rw [getLsbD_glue_low _ _ j hj, getLsbD_glue_low _ _ j hj] at h1
      exact h1.symm
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Circuit-Level Block-Diagonality**:
for ANY `l : List (Placed n Crypto.Gate)`, `circuitOperator (shiftPlacedList m_in l)` acts
block-diagonally on `glue inp v` as `circuitOperator l` on `v`! -/
theorem circuitOperator_shiftPlacedList_mulVec (m_in : ℕ) {n : ℕ} (l : List (Placed n Crypto.Gate))
    (ψ : BitVec (m_in + n) → ℂ) (inp : BitVec m_in) (v : BitVec n) :
    (circuitOperator (shiftPlacedList m_in l) *ᵥ ψ) (glue inp v) =
      (circuitOperator l *ᵥ (fun w => ψ (glue inp w))) v := by
  induction l generalizing ψ with
  | nil => simp [shiftPlacedList, circuitOperator]
  | cons p tl ih =>
    have h1 : circuitOperator (shiftPlacedList m_in (p :: tl)) =
        circuitOperator (shiftPlacedList m_in tl) * (shiftPlaced m_in p).operator := by
      simp [shiftPlacedList, circuitOperator]
    have h2 : circuitOperator (p :: tl) = circuitOperator tl * p.operator := by
      simp [circuitOperator]
    rw [h1, h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih]
    congr 1
    ext w
    exact shiftPlaced_operator_mulVec m_in p ψ inp w

/-! ## 2. Runtime Bit-Loaded Bennett `BoolSLP` HSP Circuit (`loadedBennettHSPPlaced`) -/

/-- Copy `r` ancilla wires `src j` into output wires `m_in + m + j` (`r` CNOT gates). -/
@[expose] def loadedCopyWires (m_in m r a : ℕ)
    (src : Fin r → Fin (m_in + (m + (r + a))))
    (hsrc : ∀ j, m_in + m + r ≤ (src j).val) :
    List (Placed (m_in + (m + (r + a))) Crypto.Gate) :=
  (List.finRange r).map fun j =>
    directGateToPlaced (directCNOT (src j) ⟨m_in + m + j.val, by omega⟩ (by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; have := hsrc j; omega))

theorem loadedCopyWires_length (m_in m r a : ℕ)
    (src : Fin r → Fin (m_in + (m + (r + a))))
    (hsrc : ∀ j, m_in + m + r ≤ (src j).val) :
    (loadedCopyWires m_in m r a src hsrc).length = r := by
  simp [loadedCopyWires]

/-- Runtime-loaded Bennett clean oracle `prog ++ copy ++ prog.reverse` on `m_in + (m + (r + a))` qubits:
computes `|inp, x, z, 0⟩ ↦ |inp, x, z ⊕ f(inp, x), 0⟩` at exact `1` cycle/gate (`2 * prog.length + r` gates). -/
@[expose] def loadedBennettOraclePlaced (m_in m r a : ℕ)
    (prog : List (BoolGate (m_in + (m + (r + a)))))
    (src : Fin r → Fin (m_in + (m + (r + a))))
    (hsrc : ∀ j, m_in + m + r ≤ (src j).val) :
    List (Placed (m_in + (m + (r + a))) Crypto.Gate) :=
  boolSLPToPlaced prog ++
  loadedCopyWires m_in m r a src hsrc ++
  boolSLPToPlaced prog.reverse

theorem loadedBennettOraclePlaced_length (m_in m r a : ℕ)
    (prog : List (BoolGate (m_in + (m + (r + a)))))
    (src : Fin r → Fin (m_in + (m + (r + a))))
    (hsrc : ∀ j, m_in + m + r ≤ (src j).val) :
    (loadedBennettOraclePlaced m_in m r a prog src hsrc).length = 2 * prog.length + r := by
  simp only [loadedBennettOraclePlaced, List.length_append, boolSLPToPlaced_length,
    loadedCopyWires_length, List.length_reverse]
  omega

/-- Shifted Hadamard layer `H^⊗m` on wires `[m_in .. m_in + m)`. -/
@[expose] def shiftedHadamardPlaced (m_in m r a : ℕ) :
    List (Placed (m_in + (m + (r + a))) Crypto.Gate) :=
  shiftPlacedList m_in ((hadamardLayer (m + (r + a)) m (Nat.le_add_right m (r + a))).map directGateToPlaced)

theorem shiftedHadamardPlaced_length (m_in m r a : ℕ) :
    (shiftedHadamardPlaced m_in m r a).length = m := by
  simp [shiftedHadamardPlaced, hadamardLayer_length]

/-- **Complete Runtime-Input Bennett `BoolSLP` HSP Circuit** on `q = m_in + (m + (r + a))` qubits:
`H^⊗m (on [m_in .. m_in + m)) ++ loadedBennettOraclePlaced ++ H^⊗m (on [m_in .. m_in + m))`
of exact length `2 * prog.length + r + 2 * m`! -/
@[expose] def loadedBennettHSPPlaced (m_in m r a : ℕ)
    (prog : List (BoolGate (m_in + (m + (r + a)))))
    (src : Fin r → Fin (m_in + (m + (r + a))))
    (hsrc : ∀ j, m_in + m + r ≤ (src j).val) :
    List (Placed (m_in + (m + (r + a))) Crypto.Gate) :=
  shiftedHadamardPlaced m_in m r a ++
  loadedBennettOraclePlaced m_in m r a prog src hsrc ++
  shiftedHadamardPlaced m_in m r a

theorem loadedBennettHSPPlaced_length (m_in m r a : ℕ)
    (prog : List (BoolGate (m_in + (m + (r + a)))))
    (src : Fin r → Fin (m_in + (m + (r + a))))
    (hsrc : ∀ j, m_in + m + r ≤ (src j).val) :
    (loadedBennettHSPPlaced m_in m r a prog src hsrc).length = 2 * prog.length + r + 2 * m := by
  simp only [loadedBennettHSPPlaced, List.length_append, shiftedHadamardPlaced_length,
    loadedBennettOraclePlaced_length]
  omega

/-! ## 3. Exact `loadedCopyWires` & `loadedBennettOraclePlaced` Action on `|inp, x, z, 0⟩` -/

private lemma loadedCopyWires_mulVec_basisKet (m_in m r a : ℕ)
    (src : Fin r → Fin (m_in + (m + (r + a))))
    (hsrc : ∀ j, m_in + m + r ≤ (src j).val)
    (v : BitVec (m_in + (m + (r + a)))) :
    let outVec : BitVec r := BitVec.ofFnLE fun j => v.getLsbD (src j).val
    let inp := lowBits m_in (m + (r + a)) v
    let x := lowBits m (r + a) (highBits m_in (m + (r + a)) v)
    let z := lowBits r a (highBits m (r + a) (highBits m_in (m + (r + a)) v))
    let anc := highBits r a (highBits m (r + a) (highBits m_in (m + (r + a)) v))
    circuitOperator (loadedCopyWires m_in m r a src hsrc) *ᵥ basisKet v =
      basisKet (glue inp (glue x (glue (z ^^^ outVec) anc))) := by
  -- Proof by induction on `k ≤ r` via `boolSLPToPlaced` (each copy gate is a `BoolGate.xor`!)
  let copySLP : List (BoolGate (m_in + (m + (r + a)))) :=
    (List.finRange r).map fun j =>
      BoolGate.xor (src j) ⟨m_in + m + j.val, by omega⟩ (by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; have := hsrc j; omega)
  have hcopy_eq : loadedCopyWires m_in m r a src hsrc = boolSLPToPlaced copySLP := by
    unfold loadedCopyWires boolSLPToPlaced copySLP boolGateToPlaced compileBoolGate
    rw [List.map_map]
    rfl
  rw [hcopy_eq, circuitOperator_boolSLPToPlaced_mulVec_basisKet]
  congr 1
  -- Evaluate `evalBoolSLP copySLP v` bit by bit
  have hstep : ∀ (js : List (Fin r)) (hnd : js.Nodup) (u : BitVec (m_in + (m + (r + a)))),
      (∀ j ∈ js, u.getLsbD (src j).val = v.getLsbD (src j).val) →
      ∀ p : ℕ, p < m_in + (m + (r + a)) →
      (evalBoolSLP (js.map fun j =>
        BoolGate.xor (src j) ⟨m_in + m + j.val, by omega⟩ (by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; have := hsrc j; omega)) u).getLsbD p =
      if h : ∃ j ∈ js, p = m_in + m + j.val then
        xor (u.getLsbD p) (v.getLsbD (src ⟨p - (m_in + m), by
          rcases h with ⟨j, _, rfl⟩; omega⟩).val)
      else u.getLsbD p := by
    intro js
    induction js with
    | nil => intro _ u _ p _; simp [evalBoolSLP]
    | cons j₀ tl ih =>
      intro hnd u hsrc_u p hp
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, evalBoolSLP]
      let g₀ : BoolGate (m_in + (m + (r + a))) :=
        BoolGate.xor (src j₀) ⟨m_in + m + j₀.val, by omega⟩ (by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; have := hsrc j₀; omega)
      let u' := evalBoolGate g₀ u
      have hsrc_u' : ∀ j ∈ tl, u'.getLsbD (src j).val = v.getLsbD (src j).val := by
        intro j hj
        have hne : (⟨m_in + m + j₀.val, by omega⟩ : Fin (m_in + (m + (r + a)))) ≠ src j := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; have := hsrc j; omega
        rw [getLsbD_evalBoolGate_ne g₀ u (src j) hne]
        exact hsrc_u j (List.mem_cons_of_mem _ hj)
      rw [ih hnd.2 u' hsrc_u' p hp]
      by_cases hp0 : p = m_in + m + j₀.val
      · have hnot_tl : ¬∃ j ∈ tl, p = m_in + m + j.val := by
          rintro ⟨j, hj, hpj⟩
          exact hnd.1 (by have : j = j₀ := Fin.ext (by omega); subst this; exact hj)
        have hex : ∃ j ∈ j₀ :: tl, p = m_in + m + j.val := ⟨j₀, List.mem_cons_self, hp0⟩
        simp only [hnot_tl, hex, ↓reduceDIte]
        have hj_eq : (⟨p - (m_in + m), by omega⟩ : Fin r) = j₀ := Fin.ext (by dsimp; omega)
        rw [hj_eq]
        have hu' : u'.getLsbD p = xor (u.getLsbD p) (u.getLsbD (src j₀).val) := by
          subst hp0
          simpa [u', g₀] using getLsbD_evalBoolGate_target_xor (src j₀) ⟨m_in + m + j₀.val, by omega⟩
            (by intro h; have hv := congrArg Fin.val h; dsimp at hv; have := hsrc j₀; omega) u
        rw [hu', hsrc_u j₀ List.mem_cons_self]
      · have hne0 : (⟨m_in + m + j₀.val, by omega⟩ : Fin (m_in + (m + (r + a)))) ≠ ⟨p, hp⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; exact hp0 hv.symm
        have hu' : u'.getLsbD p = u.getLsbD p :=
          getLsbD_evalBoolGate_ne g₀ u ⟨p, hp⟩ hne0
        have hiff : (∃ j ∈ tl, p = m_in + m + j.val) ↔ (∃ j ∈ j₀ :: tl, p = m_in + m + j.val) := by
          simp [hp0]
        by_cases htl : ∃ j ∈ tl, p = m_in + m + j.val
        · have hex : ∃ j ∈ j₀ :: tl, p = m_in + m + j.val := hiff.1 htl
          simp only [htl, hex, ↓reduceDIte, hu']
        · have hnex : ¬∃ j ∈ j₀ :: tl, p = m_in + m + j.val := fun h => htl (hiff.2 h)
          simp only [htl, hnex, ↓reduceDIte, hu']
  apply BitVec.eq_of_getLsbD_eq
  intro p hp
  rw [hstep (List.finRange r) (List.nodup_finRange r) v (fun _ _ => rfl) p hp]
  by_cases h1 : p < m_in
  · have hnot : ¬∃ j ∈ List.finRange r, p = m_in + m + j.val := by rintro ⟨j, _, hj⟩; omega
    simp only [hnot, ↓reduceDIte, getLsbD_glue_low _ _ p h1, getLsbD_lowBits _ p h1]
  · by_cases h2 : p < m_in + m
    · have hnot : ¬∃ j ∈ List.finRange r, p = m_in + m + j.val := by rintro ⟨j, _, hj⟩; omega
      simp only [hnot, ↓reduceDIte]
      have hp_eq : p = m_in + (p - m_in) := by omega
      conv_rhs => rw [hp_eq, getLsbD_glue_high _ _ (p - m_in) (by omega),
        getLsbD_glue_low _ _ (p - m_in) (by omega), getLsbD_lowBits _ (p - m_in) (by omega),
        getLsbD_highBits _ (p - m_in) (by omega), ← hp_eq]
    · by_cases h3 : p < m_in + m + r
      · let j : Fin r := ⟨p - (m_in + m), by omega⟩
        have hex : ∃ j' ∈ List.finRange r, p = m_in + m + j'.val := ⟨j, List.mem_finRange j, by dsimp [j]; omega⟩
        simp only [hex, ↓reduceDIte]
        have hp_eq1 : p = m_in + (m + j.val) := by dsimp [j]; omega
        conv_rhs => rw [hp_eq1, getLsbD_glue_high _ _ (m + j.val) (by omega),
          getLsbD_glue_high _ _ j.val (by omega), getLsbD_glue_low _ _ j.val j.isLt,
          BitVec.getLsbD_xor, getLsbD_lowBits _ j.val j.isLt,
          getLsbD_highBits _ j.val (by omega), getLsbD_highBits _ (m + j.val) (by omega),
          getLsbD_ofFnLE_eq, ← hp_eq1]
        simp only [j.isLt, ↓reduceDIte]
        rfl
      · have hnot : ¬∃ j ∈ List.finRange r, p = m_in + m + j.val := by rintro ⟨j, _, hj⟩; omega
        simp only [hnot, ↓reduceDIte]
        have hp_eq : p = m_in + (m + (r + (p - (m_in + m + r)))) := by omega
        conv_rhs => rw [hp_eq, getLsbD_glue_high _ _ (m + (r + (p - (m_in + m + r)))) (by omega),
          getLsbD_glue_high _ _ (r + (p - (m_in + m + r))) (by omega),
          getLsbD_glue_high _ _ (p - (m_in + m + r)) (by omega),
          getLsbD_highBits _ (p - (m_in + m + r)) (by omega),
          getLsbD_highBits _ (r + (p - (m_in + m + r))) (by omega),
          getLsbD_highBits _ (m + (r + (p - (m_in + m + r)))) (by omega), ← hp_eq]

/-- **Exact Clean Runtime-Loaded Bennett Oracle Action**:
for any `BoolSLP` `prog` on `m_in + (m + (r + a))` qubits that preserves `(inp, x, z)` and writes
`f inp x` into `src` (when `anc = 0`), `loadedBennettOraclePlaced` maps every
`|inp, x, z, 0⟩` to `|inp, x, z ⊕ f(inp, x), 0⟩` with zero residual ancilla entanglement! -/
theorem circuitOperator_loadedBennettOracle_on_zero_anc (m_in m r a : ℕ)
    (prog : List (BoolGate (m_in + (m + (r + a)))))
    (src : Fin r → Fin (m_in + (m + (r + a))))
    (hsrc : ∀ j, m_in + m + r ≤ (src j).val)
    (f : BitVec m_in → BitVec m → BitVec r)
    (hpres : ∀ (inp : BitVec m_in) (x : BitVec m) (z : BitVec r) (anc : BitVec a),
      lowBits m_in (m + (r + a)) (evalBoolSLP prog (glue inp (glue x (glue z anc)))) = inp ∧
      lowBits m (r + a) (highBits m_in (m + (r + a)) (evalBoolSLP prog (glue inp (glue x (glue z anc))))) = x ∧
      lowBits r a (highBits m (r + a) (highBits m_in (m + (r + a)) (evalBoolSLP prog (glue inp (glue x (glue z anc)))))) = z)
    (hcomp : ∀ (inp : BitVec m_in) (x : BitVec m) (z : BitVec r) (j : Fin r),
      (evalBoolSLP prog (glue inp (glue x (glue z 0#a)))).getLsbD (src j).val = (f inp x).getLsbD j.val)
    (hanc_indep : ∀ (inp : BitVec m_in) (x : BitVec m) (z₁ z₂ : BitVec r),
      highBits r a (highBits m (r + a) (highBits m_in (m + (r + a)) (evalBoolSLP prog (glue inp (glue x (glue z₁ 0#a)))))) =
      highBits r a (highBits m (r + a) (highBits m_in (m + (r + a)) (evalBoolSLP prog (glue inp (glue x (glue z₂ 0#a)))))))
    (inp : BitVec m_in) (x : BitVec m) (z : BitVec r) :
    circuitOperator (loadedBennettOraclePlaced m_in m r a prog src hsrc) *ᵥ
      basisKet (glue inp (glue x (glue z 0#a))) =
    basisKet (glue inp (glue x (glue (z ^^^ f inp x) 0#a))) := by
  unfold loadedBennettOraclePlaced
  rw [circuitOp_append, circuitOp_append, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    circuitOperator_boolSLPToPlaced_mulVec_basisKet]
  let v1 := evalBoolSLP prog (glue inp (glue x (glue z 0#a)))
  rw [loadedCopyWires_mulVec_basisKet]
  obtain ⟨hp1, hp2, hp3⟩ := hpres inp x z 0#a
  have hout : (BitVec.ofFnLE fun j : Fin r => v1.getLsbD (src j).val) = f inp x := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [getLsbD_ofFnLE_eq]; simp only [hj, ↓reduceDIte]
    exact hcomp inp x z ⟨j, hj⟩
  rw [hp1, hp2, hp3, hout]
  have hv2 : glue inp (glue x (glue (z ^^^ f inp x)
      (highBits r a (highBits m (r + a) (highBits m_in (m + (r + a)) v1))))) =
      evalBoolSLP prog (glue inp (glue x (glue (z ^^^ f inp x) 0#a))) := by
    let v2 := evalBoolSLP prog (glue inp (glue x (glue (z ^^^ f inp x) 0#a)))
    obtain ⟨hq1, hq2, hq3⟩ := hpres inp x (z ^^^ f inp x) 0#a
    have hanc := hanc_indep inp x z (z ^^^ f inp x)
    calc glue inp (glue x (glue (z ^^^ f inp x)
            (highBits r a (highBits m (r + a) (highBits m_in (m + (r + a)) v1)))))
        = glue (lowBits m_in (m + (r + a)) v2)
            (glue (lowBits m (r + a) (highBits m_in (m + (r + a)) v2))
              (glue (lowBits r a (highBits m (r + a) (highBits m_in (m + (r + a)) v2)))
                (highBits r a (highBits m (r + a) (highBits m_in (m + (r + a)) v2))))) := by
            rw [hq1, hq2, hq3, hanc]
      _ = v2 := by rw [glue_low_high, glue_low_high, glue_low_high]
  rw [hv2, circuitOperator_boolSLPToPlaced_mulVec_basisKet, evalBoolSLP_reverse_self]

/-! ## 4. Exact Runtime-Loaded `Crypto.Lang` Born-Rule HSP Theorem (`val_compileLoadedBennettHSP`) -/

private lemma hadamardLayer_glue_mulVec {m k : ℕ} (ψ : Ket (m + k)) (y : BitVec m) (hi : BitVec k) :
    (unitaryOfGates (hadamardLayer (m + k) m (Nat.le_add_right m k)) *ᵥ ψ) (glue y hi) =
      ((√2 : ℂ)⁻¹) ^ m * ∑ x : BitVec m, phaseSign (bitInner y x) * ψ (glue x hi) := by
  rw [hadamardLayer_mulVec]
  congr 1
  have hequiv : (∑ x : BitVec (m + k),
      if ∀ j, m ≤ j → x.getLsbD j = (glue y hi).getLsbD j then
        phaseSign (bitInnerBelow (glue y hi) x m) * ψ x
      else 0) =
      ∑ p : BitVec m × BitVec k,
        if ∀ j, m ≤ j → (glue p.1 p.2).getLsbD j = (glue y hi).getLsbD j then
          phaseSign (bitInnerBelow (glue y hi) (glue p.1 p.2) m) * ψ (glue p.1 p.2)
        else 0 :=
    Fintype.sum_equiv
      { toFun := fun x => (lowBits m k x, highBits m k x)
        invFun := fun p => glue p.1 p.2
        left_inv := glue_low_high
        right_inv := fun p => Prod.ext (lowBits_glue p.1 p.2) (highBits_glue p.1 p.2) }
      _ _ (fun x => by simp [glue_low_high])
  rw [hequiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single hi]
  · have hbi : ∀ t ≤ m, bitInnerBelow (glue y hi) (glue x hi) t = bitInnerBelow y x t := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        simp only [bitInnerBelow, ih (by omega)]
        rw [getLsbD_glue_low _ _ t (by omega), getLsbD_glue_low _ _ t (by omega)]
    rw [ite_eq_left (fun j hj => by
      by_cases hjk : j < m + k
      · have hj_eq : j = m + (j - m) := by omega
        rw [hj_eq, getLsbD_glue_high _ _ (j - m) (by omega), getLsbD_glue_high _ _ (j - m) (by omega)]
      · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]), hbi m le_rfl]
    rfl
  · intro hi' _ hne
    rw [ite_eq_right]
    intro hall
    apply hne
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have h1 := hall (m + j) (by omega)
    simpa [getLsbD_glue_high _ _ j hj] using h1
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hadamardLayer_glue_zero {m k : ℕ} (y : BitVec m) (hi : BitVec k) :
    (unitaryOfGates (hadamardLayer (m + k) m (Nat.le_add_right m k)) *ᵥ Ket.zero (m + k)) (glue y hi) =
      if hi = 0#k then ((√2 : ℂ)⁻¹) ^ m else 0 := by
  rw [hadamardLayer_glue_mulVec]
  by_cases hhi : hi = 0#k
  · subst hhi
    simp only [↓reduceIte]
    have hsum : (∑ x : BitVec m, phaseSign (bitInner y x) * Ket.zero (m + k) (glue x (0#k))) = 1 := by
      rw [Finset.sum_eq_single (0#m)]
      · have hbi : ∀ t ≤ m, bitInnerBelow y (0#m) t = false := by
          intro t; induction t with
          | zero => intro _; rfl
          | succ t ih => intro ht; simp [bitInnerBelow, ih (by omega)]
        have h0 : glue (0#m) (0#k) = 0#(m + k) := by
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          by_cases hjm : j < m
          · simp [getLsbD_glue_low _ _ j hjm]
          · have hj_eq : j = m + (j - m) := by omega
            rw [hj_eq, getLsbD_glue_high _ _ (j - m) (by omega)]; simp
        simp [bitInner, hbi m le_rfl, Ket.zero, h0]
      · intro x _ hne
        have hne0 : glue x (0#k) ≠ 0#(m + k) := fun h => hne (by
          have := congrArg (lowBits m k) h
          rw [lowBits_glue] at this
          rw [this]; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [getLsbD_lowBits _ j hj])
        simp [Ket.zero, hne0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, mul_one]
  · simp only [hhi, ↓reduceIte]
    have hsum : (∑ x : BitVec m, phaseSign (bitInner y x) * Ket.zero (m + k) (glue x hi)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne0 : glue x hi ≠ 0#(m + k) := fun h => hhi (by
        have := congrArg (highBits m k) h
        rw [highBits_glue] at this
        rw [this]; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [getLsbD_highBits _ j hj])
      simp [Ket.zero, hne0]
    rw [hsum, mul_zero]

/-- Extract the `m`-bit HSP measurement register `[m_in .. m_in + m)` from a `q`-bit measurement array. -/
@[expose] def extractHSPBits (m_in m r a : ℕ) (meas : Fin (m_in + (m + (r + a))) → Crypto.Word) :
    BitVec m :=
  BitVec.ofFnLE fun j : Fin m => decide (meas ⟨m_in + j.val, by omega⟩ ≠ 0)

/-- **Exact Runtime-Input Bennett `BoolSLP` HSP Born-Rule Theorem in `Crypto.Lang`**:
A single, fixed, instance-independent `Crypto.Lang.Stmt`
`compileLoadedPlacedEpisode (m_in + (m + (r + a))) m_in _ _ (loadedBennettHSPPlaced m_in m r a prog src hsrc)`
loads the runtime classical input bits `inp` into qubits `[0 .. m_in)`, runs `H^⊗m · U_{f(inp,·)} · H^⊗m`
on `[m_in .. m_in + m + r + a)` at exact `1` cycle/gate, measures all qubits, and frees all qubits:
- For EVERY runtime input `inp : Fin m_in → Crypto.Word` whose function `f(inp, ·)` is `H`-periodic,
  the marginal Born-rule probability of measuring `y : BitVec m` on `[m_in .. m_in + m)` is
  **exact `|H| / 2^m` for `y ∈ xorOrth H` and `0` outside `xorOrth H`**!
- Coherent depth: `EpisodicTrace (m_in + (2 * prog.length + r + 2 * m))`.
- Exact `Crypto.Lang` `Stmt.cost`: `freshCost + loadBitsPrefix.cost + (2 * prog.length + r + 2 * m) + measureAll.cost`. -/
theorem val_compileLoadedBennettHSP (m_in m r a : ℕ) (hm : 0 < m)
    (prog : List (BoolGate (m_in + (m + (r + a)))))
    (src : Fin r → Fin (m_in + (m + (r + a))))
    (hsrc : ∀ j, m_in + m + r ≤ (src j).val)
    (f : BitVec m_in → BitVec m → BitVec r)
    (hpres : ∀ (inp : BitVec m_in) (x : BitVec m) (z : BitVec r) (anc : BitVec a),
      lowBits m_in (m + (r + a)) (evalBoolSLP prog (glue inp (glue x (glue z anc)))) = inp ∧
      lowBits m (r + a) (highBits m_in (m + (r + a)) (evalBoolSLP prog (glue inp (glue x (glue z anc))))) = x ∧
      lowBits r a (highBits m (r + a) (highBits m_in (m + (r + a)) (evalBoolSLP prog (glue inp (glue x (glue z anc)))))) = z)
    (hcomp : ∀ (inp : BitVec m_in) (x : BitVec m) (z : BitVec r) (j : Fin r),
      (evalBoolSLP prog (glue inp (glue x (glue z 0#a)))).getLsbD (src j).val = (f inp x).getLsbD j.val)
    (hanc_indep : ∀ (inp : BitVec m_in) (x : BitVec m) (z₁ z₂ : BitVec r),
      highBits r a (highBits m (r + a) (highBits m_in (m + (r + a)) (evalBoolSLP prog (glue inp (glue x (glue z₁ 0#a)))))) =
      highBits r a (highBits m (r + a) (highBits m_in (m + (r + a)) (evalBoolSLP prog (glue inp (glue x (glue z₂ 0#a)))))))
    (inp : Fin m_in → Crypto.Word) (w : Fin (m_in + (m + (r + a))) → Crypto.Word)
    {H : Finset (BitVec m)} (hH : IsXorSubgroup H)
    (hper : ∀ x₁ x₂ : BitVec m,
      f (BitVec.ofFnLE fun i : Fin m_in => decide (inp i ≠ 0)) x₁ =
      f (BitVec.ofFnLE fun i : Fin m_in => decide (inp i ≠ 0)) x₂ ↔ x₁ ^^^ x₂ ∈ H)
    (g : BitVec m → ℝ) :
    let q := m_in + (m + (r + a))
    Comp.val
      ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compileLoadedPlacedEpisode q m_in (by omega) (Nat.le_add_right _ _)
          (loadedBennettHSPPlaced m_in m r a prog src hsrc)).den (inp, ()) (w, ())) []).map
        fun res => g (extractHSPBits m_in m r a res.1.1))
      (Ket.zero 0) =
    ∑ y ∈ xorOrth H, ((H.card : ℝ) / (2 : ℝ) ^ m) * g y := by
  intro q
  let inpBV : BitVec m_in := BitVec.ofFnLE fun i : Fin m_in => decide (inp i ≠ 0)
  have hmask : bitsOfWordsMask q m_in inp = glue inpBV (0#(m + (r + a))) := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [bitsOfWordsMask, getLsbD_mkBitVec, hj, ↓reduceDIte]
    by_cases hjm : j < m_in
    · rw [getLsbD_glue_low _ _ j hjm, getLsbD_ofFnLE_eq, dite_eq_left hjm]
    · have hj_eq : j = m_in + (j - m_in) := by omega
      conv_rhs => rw [hj_eq, getLsbD_glue_high _ _ (j - m_in) (by omega)]
      simp [hjm]
  -- Evaluate `compileLoadedPlacedEpisode` via `val_compileLoadedPlacedEpisode`
  refine (val_compileLoadedPlacedEpisode q m_in (by omega) (Nat.le_add_right _ _)
    (loadedBennettHSPPlaced m_in m r a prog src hsrc) inp w
    (fun meas => g (extractHSPBits m_in m r a meas))).trans ?_
  rw [hmask]
  -- Show the final state `circuitOperator (loadedBennettHSPPlaced ...) *ᵥ basisKet (glue inpBV 0)`
  -- is supported purely on `glue inpBV v` and equals the `(m + (r + a))`-qubit HSP state on `v`!
  let hGate := hadamardLayer (m + (r + a)) m (Nat.le_add_right m (r + a))
  let hPlaced := hGate.map directGateToPlaced
  have hH_op : circuitOperator hPlaced = unitaryOfGates hGate := by
    have hof : ofPlacedList hPlaced = hGate := by
      unfold ofPlacedList hPlaced
      rw [List.map_map]
      exact List.map_id _
    rw [← hof, unitaryOfGates_ofPlacedList]
  let f_inp := f inpBV
  let U_f : Matrix (BitVec (m + r)) (BitVec (m + r)) ℂ := oracleUnitary f_inp
  let ψ_ideal : BitVec (m + (r + a)) → ℂ :=
    fun v => if highBits r a (highBits m (r + a) v) = 0#a then
      (unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)) *ᵥ
        (U_f *ᵥ (unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)) *ᵥ
          Ket.zero (m + r))))
        (glue (lowBits m (r + a) v) (lowBits r a (highBits m (r + a) v)))
    else 0
  have hstate : ∀ u : BitVec q,
      (circuitOperator (loadedBennettHSPPlaced m_in m r a prog src hsrc) *ᵥ
        basisKet (glue inpBV (0#(m + (r + a))))) u =
      if lowBits m_in (m + (r + a)) u = inpBV then
        ψ_ideal (highBits m_in (m + (r + a)) u)
      else 0 := by
    intro u
    rw [← glue_low_high u]
    set inp' := lowBits m_in (m + (r + a)) u
    set v := highBits m_in (m + (r + a)) u
    rw [lowBits_glue, highBits_glue]
    unfold loadedBennettHSPPlaced
    rw [circuitOp_append, circuitOp_append, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    -- Outer `shiftedHadamardPlaced` is block-diagonal in `inp'`
    unfold shiftedHadamardPlaced
    rw [circuitOperator_shiftPlacedList_mulVec m_in hPlaced _ inp' v, hH_op]
    -- Step 2: expand `circuitOperator (loadedBennettOraclePlaced ...) *ᵥ ψ₁`
    have hψ1_eq : (circuitOperator (shiftPlacedList m_in hPlaced) *ᵥ basisKet (glue inpBV (0#(m + (r + a))))) =
        ∑ x : BitVec m, ((√2 : ℂ)⁻¹ ^ m) • basisKet (glue inpBV (glue x (glue (0#r) (0#a)))) := by
      ext z
      rw [← glue_low_high z]
      set z_lo := lowBits m_in (m + (r + a)) z
      set z_hi := highBits m_in (m + (r + a)) z
      rw [circuitOperator_shiftPlacedList_mulVec m_in hPlaced _ z_lo z_hi, hH_op]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases heq : z_lo = inpBV
      · rw [heq]
        have hket : (fun w : BitVec (m + (r + a)) =>
            basisKet (glue inpBV (0#(m + (r + a)))) (glue inpBV w)) = Ket.zero (m + (r + a)) := by
          ext w
          have hiff : glue inpBV w = glue inpBV (0#(m + (r + a))) ↔ w = 0#(m + (r + a)) :=
            ⟨fun h => by have := congrArg (highBits m_in (m + (r + a))) h; simpa [highBits_glue] using this,
             fun h => by rw [h]⟩
          unfold basisKet Ket.zero
          by_cases hw : w = 0#(m + (r + a))
          · simp [hw]
          · have hne : glue inpBV w ≠ glue inpBV (0#(m + (r + a))) := fun h => hw (hiff.1 h)
            simp [hw, hne]
        rw [hket, ← glue_low_high z_hi, hadamardLayer_glue_zero]
        by_cases hhi : highBits m (r + a) z_hi = 0#(r + a)
        · have hz_hi : glue (lowBits m (r + a) z_hi) (highBits m (r + a) z_hi) =
              glue (lowBits m (r + a) z_hi) (glue (0#r) (0#a)) := by
            have h0 : (0#(r + a) : BitVec (r + a)) = glue (0#r) (0#a) := by
              apply BitVec.eq_of_getLsbD_eq; intro j hj
              by_cases hjr : j < r
              · simp [getLsbD_glue_low _ _ j hjr]
              · have hj_eq : j = r + (j - r) := by omega
                conv_rhs => rw [hj_eq, getLsbD_glue_high _ _ (j - r) (by omega)]
                simp
            rw [hhi, h0]
          rw [Finset.sum_eq_single (lowBits m (r + a) z_hi)]
          · simp only [hhi, ↓reduceIte]
            have h1 : glue (lowBits m (r + a) z_hi) (glue (0#r) (0#a)) = z_hi :=
              hz_hi.symm.trans (glue_low_high z_hi)
            rw [h1]; simp [basisKet, ← hhi, glue_low_high]
          · intro x _ hne
            have hne' : glue inpBV (glue (lowBits m (r + a) z_hi) (highBits m (r + a) z_hi)) ≠
                glue inpBV (glue x (glue (0#r) (0#a))) := fun h =>
              hne (by have := congrArg (fun u => lowBits m (r + a) (highBits m_in (m + (r + a)) u)) h
                      simpa [highBits_glue, lowBits_glue] using this.symm)
            simp [basisKet, hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hhi, ↓reduceIte]
          refine (Finset.sum_eq_zero fun x _ => ?_).symm
          have hne' : glue inpBV (glue (lowBits m (r + a) z_hi) (highBits m (r + a) z_hi)) ≠
              glue inpBV (glue x (glue (0#r) (0#a))) := fun h => by
            apply hhi
            have h1 := congrArg (fun u => highBits m (r + a) (highBits m_in (m + (r + a)) u)) h
            simp only [highBits_glue] at h1
            rw [h1]
            apply BitVec.eq_of_getLsbD_eq; intro j hj
            by_cases hjr : j < r
            · simp [getLsbD_glue_low _ _ j hjr]
            · have hj_eq : j = r + (j - r) := by omega
              conv_lhs => rw [hj_eq, getLsbD_glue_high _ _ (j - r) (by omega)]
              simp
          simp [basisKet, hne']
      · have hzero_fn : (fun w : BitVec (m + (r + a)) =>
            basisKet (glue inpBV (0#(m + (r + a)))) (glue z_lo w)) = 0 := by
          ext w
          have hne : glue z_lo w ≠ glue inpBV (0#(m + (r + a))) := fun h =>
            heq (by have := congrArg (lowBits m_in (m + (r + a))) h; simpa [lowBits_glue] using this)
          simp [basisKet, hne]
        rw [hzero_fn, Matrix.mulVec_zero, Pi.zero_apply]
        refine (Finset.sum_eq_zero fun x _ => ?_).symm
        have hne : glue z_lo z_hi ≠ glue inpBV (glue x (glue (0#r) (0#a))) := fun h =>
          heq (by have := congrArg (lowBits m_in (m + (r + a))) h; simpa [lowBits_glue] using this)
        simp [basisKet, hne]
    rw [hψ1_eq, Matrix.mulVec_sum]
    have h2 : (∑ x : BitVec m, circuitOperator (loadedBennettOraclePlaced m_in m r a prog src hsrc) *ᵥ
        (((√2 : ℂ)⁻¹ ^ m) • basisKet (glue inpBV (glue x (glue (0#r) (0#a)))))) =
        ∑ x : BitVec m, ((√2 : ℂ)⁻¹ ^ m) • basisKet (glue inpBV (glue x (glue (f_inp x) (0#a)))) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mulVec_smul,
        circuitOperator_loadedBennettOracle_on_zero_anc m_in m r a prog src hsrc f hpres hcomp hanc_indep inpBV x (0#r)]
      simp [f_inp]
    rw [h2]
    by_cases heq : inp' = inpBV
    · rw [heq]
      simp only [↓reduceIte]
      -- Now evaluate `unitaryOfGates hGate *ᵥ ψ_mid` on `v`!
      have hmid : (fun w : BitVec (m + (r + a)) =>
          (∑ x : BitVec m, ((√2 : ℂ)⁻¹ ^ m) • basisKet (glue inpBV (glue x (glue (f_inp x) (0#a)))))
            (glue inpBV w)) =
          fun w => if highBits r a (highBits m (r + a) w) = 0#a then
            (U_f *ᵥ (unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)) *ᵥ
              Ket.zero (m + r)))
              (glue (lowBits m (r + a) w) (lowBits r a (highBits m (r + a) w)))
          else 0 := by
        ext w
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        -- Direct evaluation of `U_f *ᵥ (H^⊗m |0^(m+r)⟩)` at `(x_w, z_w)`:
        -- equals `(√2)⁻¹ ^ m` iff `z_w = f_inp x_w`, else `0`!
        let x_w := lowBits m (r + a) w
        let z_w := lowBits r a (highBits m (r + a) w)
        let a_w := highBits r a (highBits m (r + a) w)
        have hw_eq : w = glue x_w (glue z_w a_w) := by
          dsimp only [x_w, z_w, a_w]; rw [glue_low_high, glue_low_high]
        have hUf_eval : (U_f *ᵥ (unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)) *ᵥ
            Ket.zero (m + r))) (glue x_w z_w) =
            if z_w = f_inp x_w then (√2 : ℂ)⁻¹ ^ m else 0 := by
          dsimp only [U_f]
          rw [oracleUnitary_mulVec, hadamardLayer_glue_zero x_w (z_w ^^^ f_inp x_w)]
          have hxor : z_w ^^^ f_inp x_w = 0#r ↔ z_w = f_inp x_w := by
            constructor
            · intro h; have := congrArg (· ^^^ f_inp x_w) h; simpa [BitVec.xor_assoc] using this
            · intro h; rw [h]; simp
          simp [hxor]
        rw [hUf_eval]
        by_cases ha0 : a_w = 0#a
        · rw [ite_eq_left ha0]
          rw [Finset.sum_eq_single x_w]
          · by_cases hzf : z_w = f_inp x_w
            · rw [ite_eq_left hzf]
              have hw_eq' : glue inpBV w = glue inpBV (glue x_w (glue (f_inp x_w) (0#a))) := by
                rw [hw_eq, hzf, ha0]
              rw [hw_eq']; simp [basisKet]
            · rw [ite_eq_right hzf]
              have hne : glue inpBV w ≠ glue inpBV (glue x_w (glue (f_inp x_w) (0#a))) := fun h =>
                hzf (by have := congrArg (fun u => lowBits r a (highBits m (r + a) (highBits m_in (m + (r + a)) u))) h
                        simpa [highBits_glue, lowBits_glue, z_w] using this)
              simp [basisKet, Pi.single_apply, hne]
          · intro x _ hne
            have hne' : glue inpBV w ≠ glue inpBV (glue x (glue (f_inp x) (0#a))) := fun h =>
              hne (by have := congrArg (fun u => lowBits m (r + a) (highBits m_in (m + (r + a)) u)) h
                      simpa [highBits_glue, lowBits_glue, x_w] using this.symm)
            simp [basisKet, Pi.single_apply, hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right ha0]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : glue inpBV w ≠ glue inpBV (glue x (glue (f_inp x) (0#a))) := fun h =>
            ha0 (by have := congrArg (fun u => highBits r a (highBits m (r + a) (highBits m_in (m + (r + a)) u))) h
                    simpa [highBits_glue, a_w] using this)
          simp [basisKet, Pi.single_apply, hne]
      rw [hmid]
      -- Apply `hadamardLayer_glue_mulVec` on both sides (leaves high `r + a` bits untouched!)
      rw [← glue_low_high v, hadamardLayer_glue_mulVec]
      dsimp only [ψ_ideal]
      by_cases ha0 : highBits r a (highBits m (r + a) v) = 0#a
      · rw [highBits_glue, lowBits_glue, ite_eq_left ha0, hadamardLayer_glue_mulVec]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [lowBits_glue, highBits_glue, ite_eq_left ha0]
      · rw [highBits_glue, ite_eq_right ha0]
        have hzero : (∑ x : BitVec m, phaseSign (bitInner (lowBits m (r + a) v) x) *
            (if highBits r a (highBits m (r + a) (glue x (highBits m (r + a) v))) = 0#a then
              (U_f *ᵥ (unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)) *ᵥ
                Ket.zero (m + r)))
                (glue (lowBits m (r + a) (glue x (highBits m (r + a) v)))
                  (lowBits r a (highBits m (r + a) (glue x (highBits m (r + a) v)))))
            else 0)) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [highBits_glue, ite_eq_right ha0, mul_zero]
        rw [hzero, mul_zero]
    · simp only [heq, ↓reduceIte]
      have hzero_fn : (fun w : BitVec (m + (r + a)) =>
          (∑ x : BitVec m, ((√2 : ℂ)⁻¹ ^ m) • basisKet (glue inpBV (glue x (glue (f_inp x) (0#a)))))
            (glue inp' w)) = 0 := by
        ext w
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : glue inp' w ≠ glue inpBV (glue x (glue (f_inp x) (0#a))) := fun h =>
          heq (by have := congrArg (lowBits m_in (m + (r + a))) h; simpa [lowBits_glue] using this)
        simp [basisKet, hne]
      rw [hzero_fn, Matrix.mulVec_zero, Pi.zero_apply]
  -- Sum Born-rule probabilities over all `u : BitVec q`, collapsing `lowBits = inpBV` and `anc = 0`!
  simp_rw [hstate]
  have hequiv1 : (∑ x : BitVec q,
      ‖if lowBits m_in (m + (r + a)) x = inpBV then ψ_ideal (highBits m_in (m + (r + a)) x) else 0‖ ^ 2 *
        g (extractHSPBits m_in m r a fun i => bitW (x.getLsbD i.val))) =
      ∑ p : BitVec m_in × BitVec (m + (r + a)),
        ‖if p.1 = inpBV then ψ_ideal p.2 else 0‖ ^ 2 *
          g (extractHSPBits m_in m r a fun i => bitW ((glue p.1 p.2).getLsbD i.val)) :=
    Fintype.sum_equiv
      { toFun := fun u => (lowBits m_in (m + (r + a)) u, highBits m_in (m + (r + a)) u)
        invFun := fun p => glue p.1 p.2
        left_inv := glue_low_high
        right_inv := fun p => Prod.ext (lowBits_glue p.1 p.2) (highBits_glue p.1 p.2) }
      _ _ (fun u => by
        change ‖if lowBits m_in (m + (r + a)) u = inpBV then ψ_ideal (highBits m_in (m + (r + a)) u) else 0‖ ^ 2 *
            g (extractHSPBits m_in m r a fun i => bitW (u.getLsbD i.val)) =
          ‖if lowBits m_in (m + (r + a)) u = inpBV then ψ_ideal (highBits m_in (m + (r + a)) u) else 0‖ ^ 2 *
            g (extractHSPBits m_in m r a fun i => bitW ((glue (lowBits m_in (m + (r + a)) u) (highBits m_in (m + (r + a)) u)).getLsbD i.val))
        rw [glue_low_high])
  rw [hequiv1, Fintype.sum_prod_type, Finset.sum_eq_single inpBV]
  · simp only [↓reduceIte]
    have hextr : ∀ v : BitVec (m + (r + a)),
        extractHSPBits m_in m r a (fun i => bitW ((glue inpBV v).getLsbD i.val)) =
          lowBits m (r + a) v := by
      intro v
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      unfold extractHSPBits
      rw [getLsbD_ofFnLE_eq, getLsbD_lowBits _ j hj]
      simp only [hj, ↓reduceDIte]
      change decide (bitW ((glue inpBV v).getLsbD (m_in + j)) ≠ 0) = v.getLsbD j
      rw [getLsbD_glue_high inpBV v j (by omega)]
      cases v.getLsbD j <;> simp [bitW]
    simp_rw [hextr]
    -- Collapse `v = glue y (glue z anc)` and apply `hadamard_oracle_hadamard_marginal`!
    have hequiv2 : (∑ v : BitVec (m + (r + a)), ‖ψ_ideal v‖ ^ 2 * g (lowBits m (r + a) v)) =
        ∑ p : BitVec m × (BitVec r × BitVec a), ‖ψ_ideal (glue p.1 (glue p.2.1 p.2.2))‖ ^ 2 * g p.1 :=
      Fintype.sum_equiv
        { toFun := fun v => (lowBits m (r + a) v, (lowBits r a (highBits m (r + a) v), highBits r a (highBits m (r + a) v)))
          invFun := fun p => glue p.1 (glue p.2.1 p.2.2)
          left_inv := fun v => by dsimp only; rw [glue_low_high, glue_low_high]
          right_inv := fun p => by
            dsimp only
            rw [lowBits_glue, highBits_glue, lowBits_glue, highBits_glue] }
        _ _ (fun v => by
          change ‖ψ_ideal v‖ ^ 2 * g (lowBits m (r + a) v) =
            ‖ψ_ideal (glue (lowBits m (r + a) v)
              (glue (lowBits r a (highBits m (r + a) v)) (highBits r a (highBits m (r + a) v))))‖ ^ 2 *
              g (lowBits m (r + a) v)
          rw [glue_low_high, glue_low_high])
    rw [hequiv2, Fintype.sum_prod_type]
    have hinner : ∀ y : BitVec m,
        (∑ p : BitVec r × BitVec a, ‖ψ_ideal (glue y (glue p.1 p.2))‖ ^ 2 * g y) =
        (if y ∈ xorOrth H then (H.card : ℝ) / (2 : ℝ) ^ m else 0) * g y := by
      intro y
      rw [← Finset.sum_mul]
      congr 1
      rw [Fintype.sum_prod_type]
      have hcoll : ∀ z : BitVec r,
          (∑ anc : BitVec a, ‖ψ_ideal (glue y (glue z anc))‖ ^ 2) =
          ‖((unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)) *
            (U_f * unitaryOfGates (hadamardLayer (m + r) m (Nat.le_add_right m r)))) *ᵥ
            Ket.zero (m + r)) (glue y z)‖ ^ 2 := by
        intro z
        rw [Finset.sum_eq_single (0#a)]
        · simp only [ψ_ideal, lowBits_glue, highBits_glue, ↓reduceIte]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        · intro anc _ hne
          simp [ψ_ideal, highBits_glue, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcoll]
      exact hadamard_oracle_hadamard_marginal hH f_inp hper y
    simp_rw [hinner]
    simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  · intro inp' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

end QL.MLKEMn256
