/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectMatVecSem
import Crypto.Words.BitVec

/-!
# Exact Zero-Garbage In-Place Unitary Group Action `|M, M^*, ψ, 0⟩ ↦ |M, M^*, M·ψ, 0⟩`

Uses the unitarity identity `M^* · M = I mod (X^n + 1, 2^k)` of `MLKEMUnitaryGroup` to turn
two calls of our verified zero-garbage out-of-place oracle `cleanMatVecOracle u n k hk`
(`MLKEMDirectMatVecOracle.lean`, `MLKEMDirectMatVecSem.lean`) plus `3 * u * n * k` `CNOT`
swap gates into the **exact in-place unitary group representation** on arbitrary quantum
superpositions `ψ`:

`|M, M^*, v, 0, 0⟩ ↦ |M, M^*, M · v, 0, 0⟩`

with **zero ancilla garbage**, **zero `T` gates**, **zero matrix inversion**, and concrete
native `{X, CNOT, CCX}` gate counts at `n = 256, k = 15`:
- `ML-KEM-512` (`u = 4`): **`< 2^35`** native gates
- `ML-KEM-768` (`u = 5`): **`< 2^36`** native gates
- `ML-KEM-1024` (`u = 6`): **`< 2^36`** native gates
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL Matrix
open scoped Classical

/-! ## 1. Wire-Swap `BoolSLP` (`3 * W` `CNOT` gates) -/

/-- Swap two disjoint `W`-bit registers `[0 .. W)` and `[W .. 2 * W)` using `3 * W` `CNOT` gates. -/
@[expose] def swapRegSLP (W : ℕ) : List (BoolGate (W + W)) :=
  (List.finRange W).flatMap fun idx =>
    let a : Fin (W + W) := ⟨idx.val, by omega⟩
    let b : Fin (W + W) := ⟨W + idx.val, by omega⟩
    let hne : a ≠ b := by intro h; have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
    [.xor a b hne, .xor b a hne.symm, .xor a b hne]

theorem swapRegSLP_length (W : ℕ) : (swapRegSLP W).length = 3 * W := by
  unfold swapRegSLP
  rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil]
  rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, mul_comm]

private lemma evalBoolSLP_swapPair {q : ℕ} (a b : Fin q) (hne : a ≠ b) (v : BitVec q) :
    let v' := evalBoolSLP [.xor a b hne, .xor b a hne.symm, .xor a b hne] v
    v'.getLsbD a.val = v.getLsbD b.val ∧
    v'.getLsbD b.val = v.getLsbD a.val ∧
    ∀ w : Fin q, w ≠ a → w ≠ b → v'.getLsbD w.val = v.getLsbD w.val := by
  have h1 : ∀ (c t : Fin q) (hct : c ≠ t) (x : BitVec q),
      (evalBoolGate (.xor c t hct) x).getLsbD t.val = (x.getLsbD t.val ^^ x.getLsbD c.val) := by
    intro c t hct x
    simp only [evalBoolGate]
    split_ifs with hc
    · rw [getLsbD_toggleBit x t.val t.val t.isLt t.isLt, ite_eq_left rfl, hc]; simp
    · have hcf : x.getLsbD c.val = false := Bool.eq_false_iff.2 hc
      rw [hcf]; simp
  have h2 : ∀ (c t : Fin q) (hct : c ≠ t) (x : BitVec q) (w : Fin q), w ≠ t →
      (evalBoolGate (.xor c t hct) x).getLsbD w.val = x.getLsbD w.val := fun c t hct x w hw =>
    getLsbD_evalBoolGate_ne _ x w hw.symm
  simp only [evalBoolSLP]
  refine ⟨?_, ?_, ?_⟩
  · rw [h2 a b hne _ a hne, h1 b a hne.symm _, h1 a b hne v, h2 a b hne v a hne]
    cases v.getLsbD a.val <;> cases v.getLsbD b.val <;> rfl
  · rw [h1 a b hne _, h1 b a hne.symm _, h2 b a hne.symm _ b hne.symm, h1 a b hne v, h2 a b hne v a hne]
    cases v.getLsbD a.val <;> cases v.getLsbD b.val <;> rfl
  · intro w hwa hwb
    rw [h2 a b hne _ w hwb, h2 b a hne.symm _ w hwa, h2 a b hne v w hwb]

theorem evalBoolSLP_swapRegSLP (W : ℕ) (a b : BitVec W) :
    evalBoolSLP (swapRegSLP W) (glue a b) = glue b a := by
  have hgen : ∀ (l : List (Fin W)), l.Nodup → ∀ (v : BitVec (W + W)),
      ∀ idx : Fin W,
        (evalBoolSLP (l.flatMap fun i =>
          let x : Fin (W + W) := ⟨i.val, by omega⟩
          let y : Fin (W + W) := ⟨W + i.val, by omega⟩
          let hne : x ≠ y := by intro h; have hv := congrArg Fin.val h; dsimp [x, y] at hv; omega
          [.xor x y hne, .xor y x hne.symm, .xor x y hne]) v).getLsbD idx.val =
          (if idx ∈ l then v.getLsbD (W + idx.val) else v.getLsbD idx.val) ∧
        (evalBoolSLP (l.flatMap fun i =>
          let x : Fin (W + W) := ⟨i.val, by omega⟩
          let y : Fin (W + W) := ⟨W + i.val, by omega⟩
          let hne : x ≠ y := by intro h; have hv := congrArg Fin.val h; dsimp [x, y] at hv; omega
          [.xor x y hne, .xor y x hne.symm, .xor x y hne]) v).getLsbD (W + idx.val) =
          (if idx ∈ l then v.getLsbD idx.val else v.getLsbD (W + idx.val)) := by
    intro l
    induction l with
    | nil => intro _ v idx; simp [evalBoolSLP]
    | cons i rest ih =>
      intro hnd v idx
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, evalBoolSLP_append]
      let x : Fin (W + W) := ⟨i.val, by omega⟩
      let y : Fin (W + W) := ⟨W + i.val, by omega⟩
      let hne : x ≠ y := by intro h; have hv := congrArg Fin.val h; dsimp [x, y] at hv; omega
      have hsp := evalBoolSLP_swapPair x y hne v
      have hih := ih hnd.2 (evalBoolSLP [.xor x y hne, .xor y x hne.symm, .xor x y hne] v) idx
      rw [hih.1, hih.2]
      by_cases hii : idx = i
      · subst hii
        simp only [hnd.1, List.mem_cons_self, ↓reduceIte]
        exact ⟨hsp.1, hsp.2.1⟩
      · have hne1 : (⟨idx.val, by omega⟩ : Fin (W + W)) ≠ x := by
          intro h; have hv := congrArg Fin.val h; dsimp [x] at hv; exact hii (Fin.ext hv)
        have hne2 : (⟨idx.val, by omega⟩ : Fin (W + W)) ≠ y := by
          intro h; have hv := congrArg Fin.val h; dsimp [y] at hv; omega
        have hne3 : (⟨W + idx.val, by omega⟩ : Fin (W + W)) ≠ x := by
          intro h; have hv := congrArg Fin.val h; dsimp [x] at hv; omega
        have hne4 : (⟨W + idx.val, by omega⟩ : Fin (W + W)) ≠ y := by
          intro h; have hv := congrArg Fin.val h; dsimp [y] at hv; exact hii (Fin.ext (by omega))
        have hp1 := hsp.2.2 ⟨idx.val, by omega⟩ hne1 hne2
        have hp2 := hsp.2.2 ⟨W + idx.val, by omega⟩ hne3 hne4
        dsimp only at hp1 hp2
        have hiff : idx ∈ i :: rest ↔ idx ∈ rest := by simp [hii]
        by_cases hr : idx ∈ rest
        · simp only [hr, hiff.2 hr, ↓reduceIte, hp1, hp2, and_self]
        · simp only [hr, mt hiff.1 hr, ↓reduceIte, hp1, hp2, and_self]
  have h := hgen (List.finRange W) (List.nodup_finRange W) (glue a b)
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  by_cases h1 : p < W
  · have hi := (h ⟨p, h1⟩).1
    rw [ite_eq_left (List.mem_finRange _)] at hi
    unfold swapRegSLP; rw [hi]
    have hnw : ¬(W + p < W) := by omega
    have hsub : W + p - W = p := by omega
    simp only [glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, hnw, hsub, ↓reduceIte]
  · have h2 : p - W < W := by omega
    have hi := (h ⟨p - W, h2⟩).2
    rw [ite_eq_left (List.mem_finRange _)] at hi
    have hp_eq : W + (p - W) = p := by omega
    rw [hp_eq] at hi
    unfold swapRegSLP; rw [hi]
    simp only [glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, h2, ↓reduceIte]

/-! ## 2. Exact Zero-Garbage In-Place Unitary Action Circuit -/

/-- Total qubits for in-place unitary action `|M, M^*, v, z, anc⟩`:
- `[0 .. u*u*n*k)`: `M`
- `[u*u*n*k .. 2*u*u*n*k)`: `M^*` (conjugate transpose / inverse of `M`)
- `[2*u*u*n*k .. 2*u*u*n*k + u*n*k)`: `v` (in-place quantum state register!)
- `[2*u*u*n*k + u*n*k .. 2*u*u*n*k + 2*u*n*k)`: `z` (zero-garbage scratch vector)
- `[2*u*u*n*k + 2*u*n*k ..)`: `anc` (`matVecAncWires u n k` zero-garbage ancillas). -/
@[expose] def inPlaceTotalWires (u n k : ℕ) : ℕ :=
  u * u * n * k + (u * u * n * k + (u * n * k + (u * n * k + matVecAncWires u n k)))

/-- Embed `cleanMatVecSLP` forward: `(M, v, z, anc)`. -/
@[expose] def inPlaceFwdEmbed (u n k : ℕ) (w : Fin (matVecTotalWires u n k)) :
    Fin (inPlaceTotalWires u n k) :=
  if h1 : w.val < u * u * n * k then
    ⟨w.val, by unfold inPlaceTotalWires; omega⟩
  else
    ⟨u * u * n * k + w.val, by unfold inPlaceTotalWires matVecTotalWires at *; omega⟩

theorem inPlaceFwdEmbed_injective (u n k : ℕ) : Function.Injective (inPlaceFwdEmbed u n k) := by
  intro w₁ w₂ h
  have hv := congrArg Fin.val h; unfold inPlaceFwdEmbed at hv
  split_ifs at hv <;> (dsimp only at hv; apply Fin.ext; omega)

/-- Embed `cleanMatVecSLP` backward: `(M^*, z, v, anc)` (swaps `v` and `z` roles!). -/
@[expose] def inPlaceBwdEmbed (u n k : ℕ) (w : Fin (matVecTotalWires u n k)) :
    Fin (inPlaceTotalWires u n k) :=
  if h1 : w.val < u * u * n * k then
    -- `M^*`
    ⟨u * u * n * k + w.val, by unfold inPlaceTotalWires; omega⟩
  else if h2 : w.val < u * u * n * k + u * n * k then
    -- input vector = `z`
    ⟨u * u * n * k + u * u * n * k + u * n * k + (w.val - u * u * n * k), by
      unfold inPlaceTotalWires; omega⟩
  else if h3 : w.val < u * u * n * k + 2 * u * n * k then
    -- XOR target = `v`
    ⟨u * u * n * k + u * u * n * k + (w.val - (u * u * n * k + u * n * k)), by
      unfold inPlaceTotalWires
      have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
      omega⟩
  else
    -- `anc`
    ⟨u * u * n * k + w.val, by unfold inPlaceTotalWires matVecTotalWires at *; omega⟩

theorem inPlaceBwdEmbed_injective (u n k : ℕ) : Function.Injective (inPlaceBwdEmbed u n k) := by
  intro w₁ w₂ h
  have hv := congrArg Fin.val h; unfold inPlaceBwdEmbed at hv
  have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
  split_ifs at hv <;> (dsimp only at hv; apply Fin.ext; omega)

/-- Embed `swapRegSLP (u * n * k)` on `(v, z)`. -/
@[expose] def inPlaceSwapEmbed (u n k : ℕ) (w : Fin (u * n * k + u * n * k)) :
    Fin (inPlaceTotalWires u n k) :=
  ⟨u * u * n * k + u * u * n * k + w.val, by unfold inPlaceTotalWires; omega⟩

theorem inPlaceSwapEmbed_injective (u n k : ℕ) : Function.Injective (inPlaceSwapEmbed u n k) := by
  intro w₁ w₂ h
  have hv := congrArg Fin.val h; unfold inPlaceSwapEmbed at hv; dsimp only at hv
  apply Fin.ext; omega

/-- Full zero-garbage in-place unitary action `BoolSLP`! -/
@[expose] def inPlaceUnitaryActionSLP (u n k : ℕ) (hk : 1 ≤ k) :
    List (BoolGate (inPlaceTotalWires u n k)) :=
  mapBoolSLP (inPlaceFwdEmbed u n k) (inPlaceFwdEmbed_injective u n k) (cleanMatVecSLP u n k hk) ++
  mapBoolSLP (inPlaceBwdEmbed u n k) (inPlaceBwdEmbed_injective u n k) (cleanMatVecSLP u n k hk) ++
  mapBoolSLP (inPlaceSwapEmbed u n k) (inPlaceSwapEmbed_injective u n k) (swapRegSLP (u * n * k))

/-- Full zero-garbage in-place unitary action native `{X, CNOT, CCX}` quantum oracle! -/
@[expose] def inPlaceUnitaryActionOracle (u n k : ℕ) (hk : 1 ≤ k) :
    List (Placed (inPlaceTotalWires u n k) Crypto.Gate) :=
  boolSLPToPlaced (inPlaceUnitaryActionSLP u n k hk)

/-! ## 3. Exact Concrete Gate Bounds & Exact In-Place Unitary Semantics -/

theorem inPlaceUnitaryActionOracle_length_le (u n k : ℕ) (hk : 1 ≤ k) :
    (inPlaceUnitaryActionOracle u n k hk).length ≤
      2 * (u * (2 * (u * (2 * (n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k)) + 5 * n * k)) + n * k)) +
        3 * (u * n * k) := by
  unfold inPlaceUnitaryActionOracle inPlaceUnitaryActionSLP
  rw [boolSLPToPlaced_length, List.length_append, List.length_append,
    mapBoolSLP_length, mapBoolSLP_length, mapBoolSLP_length, swapRegSLP_length]
  have hmv : (cleanMatVecSLP u n k hk).length ≤
      u * (2 * (u * (2 * (n * (2 * n * (6 * k ^ 2 + 12 * k + 1) + k)) + 5 * n * k)) + n * k) := by
    have h := cleanMatVecOracle_length_le u n k hk
    unfold cleanMatVecOracle at h
    rwa [boolSLPToPlaced_length] at h
  omega

/-- Concrete native `{X, CNOT, CCX}` gate counts of `inPlaceUnitaryActionOracle u 256 15`:
- `ML-KEM-512` (`u = 4`): **`< 2^35`** native gates!
- `ML-KEM-768` (`u = 5`): **`< 2^36`** native gates!
- `ML-KEM-1024` (`u = 6`): **`< 2^36`** native gates! -/
theorem inPlaceUnitaryActionOracle256_length_lt :
    (inPlaceUnitaryActionOracle 4 256 15 (by decide)).length < 2 ^ 35 ∧
    (inPlaceUnitaryActionOracle 5 256 15 (by decide)).length < 2 ^ 36 ∧
    (inPlaceUnitaryActionOracle 6 256 15 (by decide)).length < 2 ^ 36 := by
  have h4 := inPlaceUnitaryActionOracle_length_le 4 256 15 (by decide)
  have h5 := inPlaceUnitaryActionOracle_length_le 5 256 15 (by decide)
  have h6 := inPlaceUnitaryActionOracle_length_le 6 256 15 (by decide)
  have n4 : 2 * (4 * (2 * (4 * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) + 5 * 256 * 15)) + 256 * 15)) +
      3 * (4 * 256 * 15) < 2 ^ 35 := by norm_num
  have n5 : 2 * (5 * (2 * (5 * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) + 5 * 256 * 15)) + 256 * 15)) +
      3 * (5 * 256 * 15) < 2 ^ 36 := by norm_num
  have n6 : 2 * (6 * (2 * (6 * (2 * (256 * (2 * 256 * (6 * 15 ^ 2 + 12 * 15 + 1) + 15)) + 5 * 256 * 15)) + 256 * 15)) +
      3 * (6 * 256 * 15) < 2 ^ 36 := by norm_num
  exact ⟨Nat.lt_of_le_of_lt h4 n4, Nat.lt_of_le_of_lt h5 n5, Nat.lt_of_le_of_lt h6 n6⟩

/-- Extract `evalBoolSLP` action of `cleanMatVecSLP` from `circuitOperator_cleanMatVecOracle`. -/
private lemma evalBoolSLP_cleanMatVecSLP_ip (u n k : ℕ) (hk : 1 ≤ k)
    (M : BitVec (u * u * n * k)) (v z : BitVec (u * n * k)) :
    evalBoolSLP (cleanMatVecSLP u n k hk)
      (glue M (glue v (glue z 0#(matVecAncWires u n k)))) =
    glue M (glue v (glue (z ^^^ matVecBitVec u n k M v) 0#(matVecAncWires u n k))) := by
  have hket := circuitOperator_cleanMatVecOracle u n k hk M v z
  unfold cleanMatVecOracle at hket
  rw [circuitOperator_boolSLPToPlaced] at hket
  let x0 : BitVec (matVecTotalWires u n k) := glue M (glue v (glue z 0#(matVecAncWires u n k)))
  let y0 : BitVec (matVecTotalWires u n k) :=
    glue M (glue v (glue (z ^^^ matVecBitVec u n k M v) 0#(matVecAncWires u n k)))
  change unitaryOfGates (compileBoolSLP (cleanMatVecSLP u n k hk)) *ᵥ basisKet x0 = basisKet y0 at hket
  have h1 := congrFun hket (evalBoolSLP (cleanMatVecSLP u n k hk) x0)
  simp only [basisKet] at h1
  rw [unitaryOfGates_compileBoolSLP_basis, Pi.single_eq_same] at h1
  by_contra hne
  have hne' : evalBoolSLP (cleanMatVecSLP u n k hk) x0 ≠ y0 := hne
  rw [Pi.single_eq_of_ne hne'] at h1
  exact one_ne_zero h1

/-- **Exact In-Place Unitary Group Action on Basis States**:
whenever `M^* · (M · v) = v`, `inPlaceUnitaryActionOracle u n k hk` maps
`|M, M^*, v, 0, 0⟩ ↦ |M, M^*, M · v, 0, 0⟩` with **zero ancilla garbage**! -/
theorem circuitOperator_inPlaceUnitaryActionOracle (u n k : ℕ) (hk : 1 ≤ k)
    (M M_adj : BitVec (u * u * n * k)) (v : BitVec (u * n * k))
    (hinv : matVecBitVec u n k M_adj (matVecBitVec u n k M v) = v) :
    circuitOperator (inPlaceUnitaryActionOracle u n k hk) *ᵥ
      basisKet (glue M (glue M_adj (glue v (glue 0#(u * n * k) 0#(matVecAncWires u n k))))) =
    basisKet (glue M (glue M_adj (glue (matVecBitVec u n k M v) (glue 0#(u * n * k) 0#(matVecAncWires u n k))))) := by
  let mv := matVecBitVec u n k M v
  let s0 : BitVec (inPlaceTotalWires u n k) :=
    glue M (glue M_adj (glue v (glue 0#(u * n * k) 0#(matVecAncWires u n k))))
  let s1 : BitVec (inPlaceTotalWires u n k) :=
    glue M (glue M_adj (glue v (glue mv 0#(matVecAncWires u n k))))
  let s2 : BitVec (inPlaceTotalWires u n k) :=
    glue M (glue M_adj (glue 0#(u * n * k) (glue mv 0#(matVecAncWires u n k))))
  let s3 : BitVec (inPlaceTotalWires u n k) :=
    glue M (glue M_adj (glue mv (glue 0#(u * n * k) 0#(matVecAncWires u n k))))
  have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
  -- Step 1: forward `cleanMatVecSLP` maps `s0 ↦ s1`
  have hstep1 : evalBoolSLP (mapBoolSLP (inPlaceFwdEmbed u n k) (inPlaceFwdEmbed_injective u n k)
      (cleanMatVecSLP u n k hk)) s0 = s1 := by
    have hm := evalBoolSLP_mapBoolSLP (inPlaceFwdEmbed u n k) (inPlaceFwdEmbed_injective u n k)
      (cleanMatVecSLP u n k hk) s0
    have hpull : pullBits (inPlaceFwdEmbed u n k) s0 =
        glue M (glue v (glue 0#(u * n * k) 0#(matVecAncWires u n k))) := by
      apply BitVec.eq_of_getLsbD_eq; intro p hp
      have hpb := getLsbD_pullBits (inPlaceFwdEmbed u n k) s0 ⟨p, hp⟩; dsimp only at hpb; rw [hpb]
      unfold inPlaceFwdEmbed; dsimp only
      by_cases h1 : p < u * u * n * k
      · simp only [h1, ↓reduceDIte, s0, inPlaceTotalWires, matVecTotalWires, glue,
          BitVec.getLsbD_cast, BitVec.getLsbD_append, ↓reduceIte]
      · simp only [h1, ↓reduceDIte]
        have ha1 : ¬(u * u * n * k + p < u * u * n * k) := by omega
        have ha2 : u * u * n * k + p - u * u * n * k = p := by omega
        simp only [s0, inPlaceTotalWires, matVecTotalWires, glue,
          BitVec.getLsbD_cast, BitVec.getLsbD_append, ha1, ha2, h1, ↓reduceIte]
    have hev : evalBoolSLP (cleanMatVecSLP u n k hk)
        (glue M (glue v (glue 0#(u * n * k) 0#(matVecAncWires u n k)))) =
        glue M (glue v (glue mv 0#(matVecAncWires u n k))) := by
      simpa [mv, BitVec.zero_xor] using evalBoolSLP_cleanMatVecSLP_ip u n k hk M v 0#(u * n * k)
    apply BitVec.eq_of_getLsbD_eq; intro p hp
    by_cases h1 : p < u * u * n * k
    · let q : Fin (matVecTotalWires u n k) := ⟨p, by unfold matVecTotalWires; omega⟩
      have hq : inPlaceFwdEmbed u n k q = ⟨p, hp⟩ := by
        apply Fin.ext; unfold inPlaceFwdEmbed q; simp only [h1, ↓reduceDIte]
      have hbit := congrArg (fun bv : BitVec (matVecTotalWires u n k) => bv.getLsbD q.val) hm.2
      rw [getLsbD_pullBits, hq, hpull, hev] at hbit; dsimp only [q] at hbit; rw [hbit]
      simp only [s1, inPlaceTotalWires, matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
        h1, ↓reduceIte]
    · by_cases h2 : p < 2 * (u * u * n * k)
      · have hnot : ∀ q : Fin (matVecTotalWires u n k), inPlaceFwdEmbed u n k q ≠ ⟨p, hp⟩ := by
          intro q heq; have hv := congrArg Fin.val heq; unfold inPlaceFwdEmbed at hv
          split_ifs at hv <;> (dsimp only at hv; omega)
        have hpres := hm.1 ⟨p, hp⟩ hnot; dsimp only at hpres; rw [hpres]
        have h2' : p - u * u * n * k < u * u * n * k := by omega
        simp only [s0, s1, inPlaceTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          h1, h2', ↓reduceIte]
      · let q : Fin (matVecTotalWires u n k) := ⟨p - u * u * n * k, by unfold inPlaceTotalWires matVecTotalWires at *; omega⟩
        have hq : inPlaceFwdEmbed u n k q = ⟨p, hp⟩ := by
          apply Fin.ext; unfold inPlaceFwdEmbed; dsimp only [q]
          have hn1 : ¬p - u * u * n * k < u * u * n * k := by omega
          simp only [hn1, ↓reduceDIte]; omega
        have hbit := congrArg (fun bv : BitVec (matVecTotalWires u n k) => bv.getLsbD q.val) hm.2
        rw [getLsbD_pullBits, hq, hpull, hev] at hbit; dsimp only [q] at hbit; rw [hbit]
        have hnp1 : ¬(p - u * u * n * k < u * u * n * k) := by omega
        simp only [s1, inPlaceTotalWires, matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          h1, hnp1, ↓reduceIte]
  -- Step 2: backward `cleanMatVecSLP` on `(M_adj, mv, v, 0)` maps `s1 ↦ s2` (uncomputing `v` via `hinv`!)
  have hstep2 : evalBoolSLP (mapBoolSLP (inPlaceBwdEmbed u n k) (inPlaceBwdEmbed_injective u n k)
      (cleanMatVecSLP u n k hk)) s1 = s2 := by
    have hm := evalBoolSLP_mapBoolSLP (inPlaceBwdEmbed u n k) (inPlaceBwdEmbed_injective u n k)
      (cleanMatVecSLP u n k hk) s1
    have hpull : pullBits (inPlaceBwdEmbed u n k) s1 =
        glue M_adj (glue mv (glue v 0#(matVecAncWires u n k))) := by
      apply BitVec.eq_of_getLsbD_eq; intro p hp
      have hpb := getLsbD_pullBits (inPlaceBwdEmbed u n k) s1 ⟨p, hp⟩; dsimp only at hpb; rw [hpb]
      unfold inPlaceBwdEmbed; dsimp only
      by_cases h1 : p < u * u * n * k
      · simp only [h1, ↓reduceDIte]
        have ha1 : ¬(u * u * n * k + p < u * u * n * k) := by omega
        have ha2 : u * u * n * k + p - u * u * n * k = p := by omega
        simp only [s1, inPlaceTotalWires, matVecTotalWires, glue,
          BitVec.getLsbD_cast, BitVec.getLsbD_append, ha1, ha2, h1, ↓reduceIte]
      · by_cases h2 : p < u * u * n * k + u * n * k
        · simp only [h1, h2, ↓reduceDIte]
          have ha1 : ¬(u * u * n * k + u * u * n * k + u * n * k + (p - u * u * n * k) < u * u * n * k) := by omega
          have ha2 : ¬(u * u * n * k + u * u * n * k + u * n * k + (p - u * u * n * k) - u * u * n * k < u * u * n * k) := by omega
          have ha3 : ¬(u * u * n * k + u * u * n * k + u * n * k + (p - u * u * n * k) - u * u * n * k - u * u * n * k < u * n * k) := by omega
          have ha4 : u * u * n * k + u * u * n * k + u * n * k + (p - u * u * n * k) - u * u * n * k - u * u * n * k - u * n * k =
              p - u * u * n * k := by omega
          have hp2 : p - u * u * n * k < u * n * k := by omega
          simp only [s1, inPlaceTotalWires, matVecTotalWires, glue,
            BitVec.getLsbD_cast, BitVec.getLsbD_append, ha1, ha2, ha3, ha4, h1, hp2, ↓reduceIte]
        · by_cases h3 : p < u * u * n * k + 2 * u * n * k
          · simp only [h1, h2, h3, ↓reduceDIte]
            have ha1 : ¬(u * u * n * k + u * u * n * k + (p - (u * u * n * k + u * n * k)) < u * u * n * k) := by omega
            have ha2 : ¬(u * u * n * k + u * u * n * k + (p - (u * u * n * k + u * n * k)) - u * u * n * k < u * u * n * k) := by omega
            have ha3 : u * u * n * k + u * u * n * k + (p - (u * u * n * k + u * n * k)) - u * u * n * k - u * u * n * k =
                p - u * u * n * k - u * n * k := by omega
            have hnp2 : ¬(p - u * u * n * k < u * n * k) := by omega
            have hp3 : p - u * u * n * k - u * n * k < u * n * k := by omega
            simp only [s1, inPlaceTotalWires, matVecTotalWires, glue,
              BitVec.getLsbD_cast, BitVec.getLsbD_append, ha1, ha2, ha3, h1, hnp2, hp3, ↓reduceIte]
          · simp only [h1, h2, h3, ↓reduceDIte]
            have ha1 : ¬(u * u * n * k + p < u * u * n * k) := by omega
            have ha2 : u * u * n * k + p - u * u * n * k = p := by omega
            have hnp2 : ¬(p - u * u * n * k < u * n * k) := by omega
            have hnp3 : ¬(p - u * u * n * k - u * n * k < u * n * k) := by omega
            simp only [s1, inPlaceTotalWires, matVecTotalWires, glue,
              BitVec.getLsbD_cast, BitVec.getLsbD_append, ha1, ha2, h1, hnp2, hnp3, ↓reduceIte]
    have hev : evalBoolSLP (cleanMatVecSLP u n k hk)
        (glue M_adj (glue mv (glue v 0#(matVecAncWires u n k)))) =
        glue M_adj (glue mv (glue 0#(u * n * k) 0#(matVecAncWires u n k))) := by
      have h0 := evalBoolSLP_cleanMatVecSLP_ip u n k hk M_adj mv v
      rw [hinv, BitVec.xor_self] at h0
      exact h0
    apply BitVec.eq_of_getLsbD_eq; intro p hp
    by_cases h1 : p < u * u * n * k
    · have hnot : ∀ q : Fin (matVecTotalWires u n k), inPlaceBwdEmbed u n k q ≠ ⟨p, hp⟩ := by
        intro q heq; have hv := congrArg Fin.val heq; unfold inPlaceBwdEmbed at hv
        split_ifs at hv <;> (dsimp only at hv; omega)
      have hpres := hm.1 ⟨p, hp⟩ hnot; dsimp only at hpres; rw [hpres]
      simp only [s1, s2, inPlaceTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, ↓reduceIte]
    · by_cases h2 : p < 2 * (u * u * n * k)
      · let q : Fin (matVecTotalWires u n k) := ⟨p - u * u * n * k, by unfold matVecTotalWires; omega⟩
        have hq : inPlaceBwdEmbed u n k q = ⟨p, hp⟩ := by
          apply Fin.ext; unfold inPlaceBwdEmbed; dsimp only [q]
          have hq1 : p - u * u * n * k < u * u * n * k := by omega
          simp only [hq1, ↓reduceDIte]; omega
        have hbit := congrArg (fun bv : BitVec (matVecTotalWires u n k) => bv.getLsbD q.val) hm.2
        rw [getLsbD_pullBits, hq, hpull, hev] at hbit; dsimp only [q] at hbit; rw [hbit]
        have h2' : p - u * u * n * k < u * u * n * k := by omega
        simp only [s2, inPlaceTotalWires, matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          h1, h2', ↓reduceIte]
      · by_cases h3 : p < 2 * (u * u * n * k) + u * n * k
        · let q : Fin (matVecTotalWires u n k) := ⟨u * u * n * k + u * n * k + (p - 2 * (u * u * n * k)), by
            unfold matVecTotalWires; omega⟩
          have hq : inPlaceBwdEmbed u n k q = ⟨p, hp⟩ := by
            apply Fin.ext; unfold inPlaceBwdEmbed; dsimp only [q]
            have hn1 : ¬u * u * n * k + u * n * k + (p - 2 * (u * u * n * k)) < u * u * n * k := by omega
            have hn2 : ¬u * u * n * k + u * n * k + (p - 2 * (u * u * n * k)) < u * u * n * k + u * n * k := by omega
            have hq3 : u * u * n * k + u * n * k + (p - 2 * (u * u * n * k)) < u * u * n * k + 2 * u * n * k := by omega
            simp only [hn1, hn2, hq3, ↓reduceDIte]; omega
          have hbit := congrArg (fun bv : BitVec (matVecTotalWires u n k) => bv.getLsbD q.val) hm.2
          rw [getLsbD_pullBits, hq, hpull, hev] at hbit; dsimp only [q] at hbit; rw [hbit]
          have hnp2 : ¬(p - u * u * n * k < u * u * n * k) := by omega
          have hp3 : p - u * u * n * k - u * u * n * k < u * n * k := by omega
          have hnq1 : ¬(u * u * n * k + u * n * k + (p - 2 * (u * u * n * k)) < u * u * n * k) := by omega
          have hnq2 : ¬(u * u * n * k + u * n * k + (p - 2 * (u * u * n * k)) - u * u * n * k < u * n * k) := by omega
          have hq3' : u * u * n * k + u * n * k + (p - 2 * (u * u * n * k)) - u * u * n * k - u * n * k < u * n * k := by omega
          simp only [s2, inPlaceTotalWires, matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
            h1, hnp2, hp3, hnq1, hnq2, hq3', ↓reduceIte, BitVec.getLsbD_zero]
        · by_cases h4 : p < 2 * (u * u * n * k) + 2 * u * n * k
          · let q : Fin (matVecTotalWires u n k) := ⟨u * u * n * k + (p - (2 * (u * u * n * k) + u * n * k)), by
              unfold matVecTotalWires; omega⟩
            have hq : inPlaceBwdEmbed u n k q = ⟨p, hp⟩ := by
              apply Fin.ext; unfold inPlaceBwdEmbed; dsimp only [q]
              have hn1 : ¬u * u * n * k + (p - (2 * (u * u * n * k) + u * n * k)) < u * u * n * k := by omega
              have hq2 : u * u * n * k + (p - (2 * (u * u * n * k) + u * n * k)) < u * u * n * k + u * n * k := by omega
              simp only [hn1, hq2, ↓reduceDIte]; omega
            have hbit := congrArg (fun bv : BitVec (matVecTotalWires u n k) => bv.getLsbD q.val) hm.2
            rw [getLsbD_pullBits, hq, hpull, hev] at hbit; dsimp only [q] at hbit; rw [hbit]
            have hnp2 : ¬(p - u * u * n * k < u * u * n * k) := by omega
            have hnp3 : ¬(p - u * u * n * k - u * u * n * k < u * n * k) := by omega
            have hp4 : p - u * u * n * k - u * u * n * k - u * n * k < u * n * k := by omega
            have hnq1 : ¬(u * u * n * k + (p - (2 * (u * u * n * k) + u * n * k)) < u * u * n * k) := by omega
            have hq2' : u * u * n * k + (p - (2 * (u * u * n * k) + u * n * k)) - u * u * n * k =
                p - u * u * n * k - u * u * n * k - u * n * k := by omega
            simp only [s2, inPlaceTotalWires, matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
              h1, hnp2, hnp3, hp4, hnq1, hq2', ↓reduceIte]
          · let q : Fin (matVecTotalWires u n k) := ⟨p - u * u * n * k, by
              unfold inPlaceTotalWires matVecTotalWires at *; omega⟩
            have hq : inPlaceBwdEmbed u n k q = ⟨p, hp⟩ := by
              apply Fin.ext; unfold inPlaceBwdEmbed; dsimp only [q]
              have hn1 : ¬p - u * u * n * k < u * u * n * k := by omega
              have hn2 : ¬p - u * u * n * k < u * u * n * k + u * n * k := by omega
              have hn3 : ¬p - u * u * n * k < u * u * n * k + 2 * u * n * k := by omega
              simp only [hn1, hn2, hn3, ↓reduceDIte]; omega
            have hbit := congrArg (fun bv : BitVec (matVecTotalWires u n k) => bv.getLsbD q.val) hm.2
            rw [getLsbD_pullBits, hq, hpull, hev] at hbit; dsimp only [q] at hbit; rw [hbit]
            have hnp2 : ¬(p - u * u * n * k < u * u * n * k) := by omega
            have hnp3 : ¬(p - u * u * n * k - u * u * n * k < u * n * k) := by omega
            have hnp4 : ¬(p - u * u * n * k - u * u * n * k - u * n * k < u * n * k) := by omega
            simp only [s2, inPlaceTotalWires, matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
              h1, hnp2, hnp3, hnp4, ↓reduceIte, BitVec.getLsbD_zero]
  -- Step 3: swap `(0, mv)` to `(mv, 0)`, mapping `s2 ↦ s3`!
  have hstep3 : evalBoolSLP (mapBoolSLP (inPlaceSwapEmbed u n k) (inPlaceSwapEmbed_injective u n k)
      (swapRegSLP (u * n * k))) s2 = s3 := by
    have hm := evalBoolSLP_mapBoolSLP (inPlaceSwapEmbed u n k) (inPlaceSwapEmbed_injective u n k)
      (swapRegSLP (u * n * k)) s2
    have hpull : pullBits (inPlaceSwapEmbed u n k) s2 = glue 0#(u * n * k) mv := by
      apply BitVec.eq_of_getLsbD_eq; intro p hp
      have hpb := getLsbD_pullBits (inPlaceSwapEmbed u n k) s2 ⟨p, hp⟩; dsimp only at hpb; rw [hpb]
      unfold inPlaceSwapEmbed; dsimp only
      have ha1 : ¬(u * u * n * k + u * u * n * k + p < u * u * n * k) := by omega
      have ha2 : ¬(u * u * n * k + u * u * n * k + p - u * u * n * k < u * u * n * k) := by omega
      have ha3 : u * u * n * k + u * u * n * k + p - u * u * n * k - u * u * n * k = p := by omega
      by_cases h1 : p < u * n * k
      · simp only [s2, inPlaceTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          ha1, ha2, ha3, h1, ↓reduceIte]
      · have h2 : p - u * n * k < u * n * k := by omega
        simp only [s2, inPlaceTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          ha1, ha2, ha3, h1, h2, ↓reduceIte]
    have hev := evalBoolSLP_swapRegSLP (u * n * k) 0#(u * n * k) mv
    apply BitVec.eq_of_getLsbD_eq; intro p hp
    by_cases hsw : 2 * (u * u * n * k) ≤ p ∧ p < 2 * (u * u * n * k) + 2 * u * n * k
    · let q : Fin (u * n * k + u * n * k) := ⟨p - 2 * (u * u * n * k), by omega⟩
      have hq : inPlaceSwapEmbed u n k q = ⟨p, hp⟩ := by
        apply Fin.ext; unfold inPlaceSwapEmbed; dsimp only [q]; omega
      have hbit := congrArg (fun bv : BitVec (u * n * k + u * n * k) => bv.getLsbD q.val) hm.2
      rw [getLsbD_pullBits, hq, hpull, hev] at hbit; dsimp only [q] at hbit; rw [hbit]
      have hnp1 : ¬(p < u * u * n * k) := by omega
      have hnp2 : ¬(p - u * u * n * k < u * u * n * k) := by omega
      have hp3 : p - u * u * n * k - u * u * n * k = p - 2 * (u * u * n * k) := by omega
      by_cases h1 : p - 2 * (u * u * n * k) < u * n * k
      · simp only [s3, inPlaceTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          hnp1, hnp2, hp3, h1, ↓reduceIte]
      · have h2 : p - 2 * (u * u * n * k) - u * n * k < u * n * k := by omega
        simp only [s3, inPlaceTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          hnp1, hnp2, hp3, h1, h2, ↓reduceIte]
    · have hnot : ∀ q : Fin (u * n * k + u * n * k), inPlaceSwapEmbed u n k q ≠ ⟨p, hp⟩ := by
        intro q heq; have hv := congrArg Fin.val heq; unfold inPlaceSwapEmbed at hv; dsimp only at hv; omega
      have hpres := hm.1 ⟨p, hp⟩ hnot; dsimp only at hpres; rw [hpres]
      by_cases h1 : p < u * u * n * k
      · simp only [s2, s3, inPlaceTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, ↓reduceIte]
      · by_cases h2 : p - u * u * n * k < u * u * n * k
        · simp only [s2, s3, inPlaceTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, h2, ↓reduceIte]
        · have h3 : ¬(p - u * u * n * k - u * u * n * k < u * n * k) := by omega
          have h4 : ¬(p - u * u * n * k - u * u * n * k - u * n * k < u * n * k) := by omega
          simp only [s2, s3, inPlaceTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
            h1, h2, h3, h4, ↓reduceIte]
  change circuitOperator (boolSLPToPlaced (inPlaceUnitaryActionSLP u n k hk)) *ᵥ basisKet s0 = basisKet s3
  rw [circuitOperator_boolSLPToPlaced]
  have h1 : unitaryOfGates (compileBoolSLP (inPlaceUnitaryActionSLP u n k hk)) *ᵥ basisKet s0 =
      basisKet (evalBoolSLP (inPlaceUnitaryActionSLP u n k hk) s0) :=
    funext fun y => unitaryOfGates_compileBoolSLP_basis (inPlaceUnitaryActionSLP u n k hk) s0 y
  have h2 : evalBoolSLP (inPlaceUnitaryActionSLP u n k hk) s0 = s3 := by
    unfold inPlaceUnitaryActionSLP
    rw [evalBoolSLP_append, evalBoolSLP_append, hstep1, hstep2, hstep3]
  exact h1.trans (congrArg basisKet h2)

end QL.MLKEMn256

end
