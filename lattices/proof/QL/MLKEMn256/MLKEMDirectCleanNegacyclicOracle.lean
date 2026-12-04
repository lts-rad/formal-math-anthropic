/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectNegacyclicMulSLP
public import QL.MLKEMn256.MLKEMDirectLoadedBennettHSP
import Crypto.Words.BitVec

/-!
# Clean (Zero-Garbage) Native `{X, CNOT, CCX}` Quantum Oracle for Negacyclic Multiplication mod `2^k`

Lifts the formally verified reversible `BoolSLP` `negacyclicCoeffSLP n k hk r`
(`MLKEMDirectNegacyclicMulSLP.lean`) via `loadedBennettOraclePlaced`
(`MLKEMDirectLoadedBennettHSP.lean`) into a **100% computable, zero-garbage native quantum oracle**
`cleanNegacyclicCoeffOracle n k hk r : List (Placed _ Crypto.Gate)` computing:
`|a⟩ |b⟩ |z⟩ |0^anc⟩  ↦  |a⟩ |b⟩ |z ⊕ (a * b)[r] mod 2^k⟩ |0^anc⟩`!

## Main Results
1. **`negCleanAncWires n k`**: number of clean ancilla wires (`negCoeffNumWires n k - 2 * n * k`),
   reusable across all `n` output coefficients `r : Fin n` (saving a `256×` factor in qubits).
2. **`cleanNegacyclicCoeffOracle n k hk r`**: 100% computable native `{X, CNOT, CCX}` circuit
   of length `≤ 2 * n * (6 * k^2 + 12 * k + 1) + k` (`≤ 783,887` gates at `n = 256, k = 15`).
3. **`circuitOperator_cleanNegacyclicCoeffOracle`**: exact unitary action on computational basis
   kets `basisKet (glue a (glue b (glue z 0)))`, restoring all ancillas to `0`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix

/-! ## 1. Wire Layout & Shift Embedding Past Target Register `z` -/

/-- Number of clean scratch ancilla wires for a single negacyclic coefficient. -/
@[expose] def negCleanAncWires (n k : ℕ) : ℕ :=
  negCoeffNumWires n k - 2 * n * k

/-- Total wires of `cleanNegacyclicCoeffOracle n k`:
- `m_in = n * k` (polynomial `a`)
- `m = n * k` (polynomial `b`)
- `r = k` (XOR target register `z`)
- `a = negCleanAncWires n k` (zero-initialized clean ancillas, restored to `0`). -/
@[expose] abbrev negCleanTotalWires (n k : ℕ) : ℕ :=
  n * k + (n * k + (k + negCleanAncWires n k))

private lemma negCoeffNumWires_ge_inputs (n k : ℕ) : 2 * n * k ≤ negCoeffNumWires n k := by
  unfold negCoeffNumWires; omega

/-- Shift `negCoeffNumWires n k` wires into `negCleanTotalWires n k` by keeping inputs
`[0 .. 2*n*k - 1]` fixed and shifting ancillas `[2*n*k .. negCoeffNumWires n k - 1]` up by `k`
past the XOR target register `z` at `[2*n*k .. 2*n*k + k - 1]`. -/
@[expose] def negCleanShiftEmbed (n k : ℕ) (w : Fin (negCoeffNumWires n k)) :
    Fin (negCleanTotalWires n k) :=
  if h : w.val < 2 * n * k then
    ⟨w.val, by
      unfold negCleanTotalWires
      have h2 : 2 * n * k = n * k + n * k := by ring
      omega⟩
  else
    ⟨w.val + k, by
      unfold negCleanTotalWires negCleanAncWires
      have hge := negCoeffNumWires_ge_inputs n k
      have h2 : 2 * n * k = n * k + n * k := by ring
      omega⟩

theorem negCleanShiftEmbed_injective (n k : ℕ) : Function.Injective (negCleanShiftEmbed n k) := by
  intro w₁ w₂ h
  unfold negCleanShiftEmbed at h
  split_ifs at h with h1 h2 h2
  · exact Fin.ext (Fin.mk.inj h)
  · exfalso; have := Fin.mk.inj h; omega
  · exfalso; have := Fin.mk.inj h; omega
  · exact Fin.ext (by have := Fin.mk.inj h; omega)

/-- Source wires of the computed `k`-bit coefficient inside the clean ancilla region
(all `≥ n * k + n * k + k`). -/
@[expose] def negCleanSrcWire (n k : ℕ) (r : Fin n) (j : Fin k) :
    Fin (negCleanTotalWires n k) :=
  negCleanShiftEmbed n k (negCoeffAccWire n k r n le_rfl j)

private lemma negCoeffAccWire_ge_inputs' (n k : ℕ) (r : Fin n) (t : ℕ) (ht : t ≤ n) (bit : Fin k) :
    2 * n * k ≤ (negCoeffAccWire n k r t ht bit).val := by
  cases t with
  | zero => simp only [negCoeffAccWire]; omega
  | succ s => simp only [negCoeffAccWire, negCoeffStageBase]; split_ifs <;> dsimp only <;> omega

theorem negCleanSrcWire_ge (n k : ℕ) (r : Fin n) (j : Fin k) :
    n * k + n * k + k ≤ (negCleanSrcWire n k r j).val := by
  unfold negCleanSrcWire negCleanShiftEmbed
  have hge := negCoeffAccWire_ge_inputs' n k r n le_rfl j
  have h2 : 2 * n * k = n * k + n * k := by ring
  split_ifs <;> dsimp only <;> omega

/-- Shifted `BoolSLP` for `negacyclicCoeffSLP n k hk r` operating disjointly from target register `z`. -/
@[expose] def negCleanShiftedSLP (n k : ℕ) (hk : 1 ≤ k) (r : Fin n) :
    List (BoolGate (negCleanTotalWires n k)) :=
  mapBoolSLP (negCleanShiftEmbed n k) (negCleanShiftEmbed_injective n k)
    (negacyclicCoeffSLP n k hk r)

/-- **Clean (Zero-Garbage) Native `{X, CNOT, CCX}` Quantum Oracle for Negacyclic Multiplication**:
computes `|a, b, z, 0⟩ ↦ |a, b, z ⊕ (a * b)[r] mod 2^k, 0⟩`! -/
@[expose] def cleanNegacyclicCoeffOracle (n k : ℕ) (hk : 1 ≤ k) (r : Fin n) :
    List (Placed (negCleanTotalWires n k) Crypto.Gate) :=
  loadedBennettOraclePlaced (n * k) (n * k) k (negCleanAncWires n k)
    (negCleanShiftedSLP n k hk r)
    (negCleanSrcWire n k r)
    (negCleanSrcWire_ge n k r)

/-- Exact gate count bound: `≤ 2 * n * (6 * k^2 + 12 * k + 1) + k` native `{X, CNOT, CCX}` gates! -/
theorem cleanNegacyclicCoeffOracle_length_le (n k : ℕ) (hk : 1 ≤ k) (r : Fin n) :
    (cleanNegacyclicCoeffOracle n k hk r).length ≤ 2 * n * (6 * k ^ 2 + 12 * k + 1) + k := by
  unfold cleanNegacyclicCoeffOracle
  rw [loadedBennettOraclePlaced_length]
  unfold negCleanShiftedSLP
  rw [mapBoolSLP_length]
  have hlen := negacyclicCoeffPrefixSLP_length_le n k hk r n le_rfl
  change 2 * (negacyclicCoeffPrefixSLP n k hk r n le_rfl).length + k ≤ _
  have h2 : 2 * (n * (6 * k ^ 2 + 12 * k + 1)) = 2 * n * (6 * k ^ 2 + 12 * k + 1) := by ring
  omega

/-- At NIST ML-KEM (`n = 256, k = 15`): `≤ 783,887` native `{X, CNOT, CCX}` gates per clean
coefficient (`< 2^28` for all 256 coefficients, with `< 2^19` total qubits!). -/
theorem cleanNegacyclicCoeffOracle256_length_le (r : Fin 256) :
    (cleanNegacyclicCoeffOracle 256 15 (by decide) r).length ≤ 783887 :=
  (cleanNegacyclicCoeffOracle_length_le 256 15 (by decide) r).trans (by decide)

theorem cleanNegacyclicPolyMul256_total_gates_lt :
    256 * 783887 < 2 ^ 28 := by decide

/-! ## 2. Syntactic Target-Wire Preservation & Exact Clean Unitary Semantics -/

/-- The unique target wire modified by a `BoolGate`. -/
@[expose] def boolGateTarget {N : ℕ} : BoolGate N → Fin N
  | .not t => t
  | .xor _ t _ => t
  | .andXor _ _ t _ _ _ => t

private lemma flipWire_getLsbD_ne {N : ℕ} (v : BitVec N) (t w : Fin N) (hne : t ≠ w) :
    (v ^^^ (1#N <<< t.val)).getLsbD w.val = v.getLsbD w.val := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  have hne' : w.val ≠ t.val := fun h => hne (Fin.ext h.symm)
  by_cases hlt : w.val < t.val
  · simp [hlt]
  · have hsub : w.val - t.val ≠ 0 := by omega
    simp [Nat.not_lt.2 (Nat.le_of_not_lt hlt), BitVec.getLsbD_one, hsub]

private lemma evalBoolGate_getLsbD_of_ne_target {N : ℕ} (g : BoolGate N) (v : BitVec N)
    (w : Fin N) (hne : boolGateTarget g ≠ w) :
    (evalBoolGate g v).getLsbD w.val = v.getLsbD w.val := by
  cases g with
  | not t =>
    simp only [boolGateTarget] at hne
    exact flipWire_getLsbD_ne v t w hne
  | xor c t _ =>
    simp only [boolGateTarget] at hne
    simp only [evalBoolGate]
    split_ifs
    · exact flipWire_getLsbD_ne v t w hne
    · rfl
  | andXor c1 c2 t _ _ _ =>
    simp only [boolGateTarget] at hne
    simp only [evalBoolGate]
    split_ifs
    · exact flipWire_getLsbD_ne v t w hne
    · rfl

private lemma evalBoolSLP_getLsbD_of_ne_target {N : ℕ} (prog : List (BoolGate N)) (v : BitVec N)
    (w : Fin N) (h : ∀ g ∈ prog, boolGateTarget g ≠ w) :
    (evalBoolSLP prog v).getLsbD w.val = v.getLsbD w.val := by
  induction prog generalizing v with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalBoolSLP]
    rw [ih (evalBoolGate g v) (fun g' hg' => h g' (List.mem_cons_of_mem g hg'))]
    exact evalBoolGate_getLsbD_of_ne_target g v w (h g (List.mem_cons_self ..))

private lemma boolGateTarget_mapBoolGate {N M : ℕ} (f : Fin N → Fin M) (hf : Function.Injective f)
    (g : BoolGate N) : boolGateTarget (mapBoolGate f hf g) = f (boolGateTarget g) := by
  cases g <;> rfl

private lemma mapBoolSLP_targets {N M : ℕ} (f : Fin N → Fin M) (hf : Function.Injective f)
    (prog : List (BoolGate N)) (g : BoolGate M) (hg : g ∈ mapBoolSLP f hf prog) :
    ∃ g' ∈ prog, boolGateTarget g = f (boolGateTarget g') := by
  unfold mapBoolSLP at hg
  rw [List.mem_map] at hg
  rcases hg with ⟨g', hg', rfl⟩
  exact ⟨g', hg', boolGateTarget_mapBoolGate f hf g'⟩

private lemma rippleAdderSLP_targets_ge (k : ℕ) :
    ∀ g ∈ rippleAdderSLP k, 2 * k ≤ (boolGateTarget g).val := by
  have hprefix : ∀ (j : ℕ) (hj : j ≤ k) (g : BoolGate (4 * k + 1)),
      g ∈ rippleAdderPrefix k j hj → 2 * k ≤ (boolGateTarget g).val := by
    intro j
    induction j with
    | zero => intro _ g hg; simp [rippleAdderPrefix] at hg
    | succ m ih =>
      intro hm g hg
      simp only [rippleAdderPrefix, List.mem_append] at hg
      rcases hg with hg | hg
      · exact ih (by omega) g hg
      · unfold fullAdderSLP at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl <;>
          simp [boolGateTarget, adderWireC, adderWireS] <;> omega
  exact hprefix k le_rfl

private lemma partialProdPrefix_targets {q k : ℕ} (aBit : Fin q) (b dst : Fin k → Fin q) (shift : ℕ)
    (hab : ∀ i, aBit ≠ b i) (had : ∀ i, aBit ≠ dst i) (hbd : ∀ i j, b i ≠ dst j) :
    ∀ (m : ℕ) (hm : m ≤ k) (g : BoolGate q),
      g ∈ partialProdPrefix aBit b dst shift hab had hbd m hm →
        ∃ i : Fin k, boolGateTarget g = dst i := by
  intro m
  induction m with
  | zero => intro _ g hg; simp [partialProdPrefix] at hg
  | succ j ih =>
    intro hj g hg
    unfold partialProdPrefix at hg
    split_ifs at hg with hlt
    · rw [List.mem_append] at hg
      rcases hg with hg | hg
      · exact ih (by omega) g hg
      · simp only [List.mem_singleton] at hg; subst hg; exact ⟨⟨j, hj⟩, rfl⟩
    · exact ih (by omega) g hg

private lemma mulMod2pKSLP_targets_ge (k : ℕ) :
    ∀ g ∈ mulMod2pKSLP k, 2 * k ≤ (boolGateTarget g).val := by
  have hprefix : ∀ (i : ℕ) (hi : i ≤ k) (g : BoolGate (mulNumWires k)),
      g ∈ mulMod2pKPrefix k i hi → 2 * k ≤ (boolGateTarget g).val := by
    intro i
    induction i with
    | zero => intro _ g hg; simp [mulMod2pKPrefix] at hg
    | succ m ih =>
      intro hm g hg
      simp only [mulMod2pKPrefix, List.mem_append] at hg
      rcases hg with hg | hg
      · exact ih (by omega) g hg
      · unfold mulStepSLP at hg
        rw [List.mem_append] at hg
        rcases hg with hg | hg
        · rcases partialProdPrefix_targets _ _ _ _ _ _ _ k le_rfl g hg with ⟨idx, hidx⟩
          rw [hidx]; unfold mulWirePP; dsimp only; omega
        · rcases mapBoolSLP_targets _ _ _ g hg with ⟨g', hg', heq⟩
          rw [heq]
          have hgt := rippleAdderSLP_targets_ge k g' hg'
          unfold mulAdderEmbed
          split_ifs
          · omega
          · omega
          · unfold mulWireAcc; dsimp only; split_ifs <;> dsimp only <;> omega
          · unfold mulWireCarry; dsimp only; omega
  exact hprefix k le_rfl

private lemma macMod2pKSLP_targets_ge (k : ℕ) :
    ∀ g ∈ macMod2pKSLP k, 2 * k ≤ (boolGateTarget g).val := by
  intro g hg
  unfold macMod2pKSLP at hg
  rw [List.mem_append] at hg
  rcases hg with hg | hg
  · rcases mapBoolSLP_targets _ _ _ g hg with ⟨g', hg', heq⟩
    rw [heq]
    have hgt := mulMod2pKSLP_targets_ge k g' hg'
    unfold macMulEmbed; dsimp only; omega
  · rcases mapBoolSLP_targets _ _ _ g hg with ⟨g', hg', heq⟩
    rw [heq]
    have hgt := rippleAdderSLP_targets_ge k g' hg'
    unfold macAddEmbed
    have hmul : 2 * k ≤ mulNumWires k := by unfold mulNumWires; omega
    split_ifs
    · omega
    · omega
    · unfold macWireOut; dsimp only; omega
    · unfold macWireCarry; dsimp only; omega

private lemma bitNotCopyPrefix_targets {N k : ℕ} (src dst : Fin k → Fin N)
    (hdisj : ∀ i j, src i ≠ dst j) :
    ∀ (m : ℕ) (hm : m ≤ k) (g : BoolGate N),
      g ∈ bitNotCopyPrefix src dst hdisj m hm → ∃ i : Fin k, boolGateTarget g = dst i := by
  intro m
  induction m with
  | zero => intro _ g hg; simp [bitNotCopyPrefix] at hg
  | succ j ih =>
    intro hj g hg
    simp only [bitNotCopyPrefix, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ih (by omega) g hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> exact ⟨⟨j, hj⟩, rfl⟩

private lemma negMod2pKSLP_targets_ge (k : ℕ) (hk : 1 ≤ k) :
    ∀ g ∈ negMod2pKSLP k hk, k ≤ (boolGateTarget g).val := by
  intro g hg
  unfold negMod2pKSLP at hg
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with (hg | rfl) | hg
  · rcases bitNotCopyPrefix_targets _ _ _ k le_rfl g hg with ⟨i, hi⟩
    rw [hi]; unfold negWireNot; dsimp only; omega
  · simp [boolGateTarget, negWireOne]; omega
  · rcases mapBoolSLP_targets _ _ _ g hg with ⟨g', hg', heq⟩
    rw [heq]
    have hgt := rippleAdderSLP_targets_ge k g' hg'
    unfold negAdderEmbed
    dsimp only; omega

private lemma macSubMod2pKSLP_targets_ge (k : ℕ) (hk : 1 ≤ k) :
    ∀ g ∈ macSubMod2pKSLP k hk, 3 * k ≤ (boolGateTarget g).val := by
  intro g hg
  unfold macSubMod2pKSLP at hg
  rw [List.mem_append] at hg
  rcases hg with hg | hg
  · rcases mapBoolSLP_targets _ _ _ g hg with ⟨g', hg', heq⟩
    rw [heq]
    have hgt := negMod2pKSLP_targets_ge k hk g' hg'
    unfold macSubNegEmbed
    split_ifs <;> dsimp only <;> omega
  · rcases mapBoolSLP_targets _ _ _ g hg with ⟨g', hg', heq⟩
    rw [heq]
    have hgt := macMod2pKSLP_targets_ge k g' hg'
    unfold macSubMacEmbed
    -- Wait: `macMod2pKSLP` also never targets `macWireAcc` (`[mulNumWires k .. mulNumWires k + k - 1]`)!
    -- Let's check: `mulMod2pKSLP` targets `< mulNumWires k` and `macAddEmbed` targets `≥ mulNumWires k + k`!
    have hnot_acc : ¬ (mulNumWires k ≤ (boolGateTarget g').val ∧ (boolGateTarget g').val < mulNumWires k + k) := by
      unfold macMod2pKSLP at hg'
      rw [List.mem_append] at hg'
      rcases hg' with h1 | h2
      · rcases mapBoolSLP_targets _ _ _ g' h1 with ⟨g'', _, heq'⟩
        rw [heq']; unfold macMulEmbed; dsimp only; omega
      · rcases mapBoolSLP_targets _ _ _ g' h2 with ⟨g'', hg'', heq'⟩
        rw [heq']
        have hgt'' := rippleAdderSLP_targets_ge k g'' hg''
        unfold macAddEmbed
        split_ifs
        · omega
        · omega
        · unfold macWireOut; dsimp only; omega
        · unfold macWireCarry; dsimp only; omega
    split_ifs <;> (try dsimp only) <;> omega

private lemma negacyclicCoeffSLP_targets_ge (n k : ℕ) (hk : 1 ≤ k) (r : Fin n) :
    ∀ g ∈ negacyclicCoeffSLP n k hk r, 2 * n * k ≤ (boolGateTarget g).val := by
  have hpref : ∀ (t : ℕ) (ht : t ≤ n) (g : BoolGate (negCoeffNumWires n k)),
      g ∈ negacyclicCoeffPrefixSLP n k hk r t ht → 2 * n * k ≤ (boolGateTarget g).val := by
    intro t
    induction t with
    | zero => intro _ g hg; simp [negacyclicCoeffPrefixSLP] at hg
    | succ s ih =>
      intro hs g hg
      simp only [negacyclicCoeffPrefixSLP, List.mem_append] at hg
      rcases hg with hg | hg
      · exact ih (by omega) g hg
      · unfold negCoeffStageSLP at hg
        split_ifs at hg with hle
        · rcases mapBoolSLP_targets _ _ _ g hg with ⟨g', hg', heq⟩
          rw [heq]
          have hgt := macMod2pKSLP_targets_ge k g' hg'
          unfold negCoeffMacEmbed
          split_ifs with c1 c2 c3
          · omega
          · omega
          · exact negCoeffAccWire_ge_inputs' n k r s (by omega) _
          · unfold negCoeffStageBase; dsimp only; omega
        · rcases mapBoolSLP_targets _ _ _ g hg with ⟨g', hg', heq⟩
          rw [heq]
          have hgt := macSubMod2pKSLP_targets_ge k hk g' hg'
          unfold negCoeffMacSubEmbed
          split_ifs with c1 c2 c3
          · omega
          · omega
          · omega
          · unfold negCoeffStageBase; dsimp only; omega
  exact hpref n le_rfl

/-- Mathematical specification of coefficient `r` of `a * b mod 2^k` as a `BitVec k`
from packed `BitVec (n * k)` inputs `a, b`. -/
@[expose] def negacyclicCoeffBitVec (n k : ℕ) (r : Fin n) (a b : BitVec (n * k)) : BitVec k :=
  let v0 : BitVec (negCoeffNumWires n k) :=
    BitVec.ofFnLE fun w =>
      if w.val < n * k then a.getLsbD w.val
      else if w.val < 2 * n * k then b.getLsbD (w.val - n * k)
      else false
  BitVec.ofNat k
    (negacyclicPrefixSum n k (fun i => readReg (negCoeffWireA n k i) v0)
      (fun j => readReg (negCoeffWireB n k j) v0) r n le_rfl)

private lemma readReg_eq_ofNat_getLsbD {N k : ℕ} (w : Fin k → Fin N) (v : BitVec N)
    (j : Fin k) :
    (BitVec.ofNat k (readReg w v)).getLsbD j.val = v.getLsbD (w j).val := by
  rw [BitVec.getLsbD_ofNat]
  simp only [j.isLt, decide_true, Bool.true_and]
  unfold readReg
  have hgen : ∀ (m : ℕ) (f : Fin m → Bool) (j : Fin m),
      (∑ i : Fin m, if f i then 2 ^ i.val else 0).testBit j.val = f j := by
    intro m
    induction m with
    | zero => intro _ j; exact Fin.elim0 j
    | succ m ih =>
      intro f j
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
      have htail : (∑ x : Fin m, if f x.succ then 2 * 2 ^ x.val else 0) =
          2 * ∑ x : Fin m, if f x.succ then 2 ^ x.val else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
      rw [htail]
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, Nat.testBit_zero]
        cases f 0 <;> simp
      | succ j' =>
        simp only [Fin.val_succ, Nat.testBit_succ]
        have hdiv : ((if f 0 then 1 else 0) + 2 * ∑ x : Fin m, if f x.succ then 2 ^ x.val else 0) / 2 =
            ∑ x : Fin m, if f x.succ then 2 ^ x.val else 0 := by
          cases f 0 <;> simp
          omega
        rw [hdiv]
        exact ih (fun x => f x.succ) j'
  exact hgen k (fun i => v.getLsbD (w i).val) j

private lemma getLsbD_ofFnLE' {N : ℕ} (f : Fin N → Bool) (j : ℕ) :
    (BitVec.ofFnLE f).getLsbD j = if h : j < N then f ⟨j, h⟩ else false :=
  Crypto.getLsbD_toBV f j

/-- **Exact Clean Unitary Action of `cleanNegacyclicCoeffOracle n k hk r`**:
on computational basis state `|a, b, z, 0⟩`, produces `|a, b, z ⊕ (a * b)[r] mod 2^k, 0⟩`
with **zero ancilla garbage**! -/
theorem circuitOperator_cleanNegacyclicCoeffOracle (n k : ℕ) (hk : 1 ≤ k) (r : Fin n)
    (a b : BitVec (n * k)) (z : BitVec k) :
    circuitOperator (cleanNegacyclicCoeffOracle n k hk r) *ᵥ
      basisKet (glue a (glue b (glue z 0#(negCleanAncWires n k)))) =
    basisKet (glue a (glue b (glue (z ^^^ negacyclicCoeffBitVec n k r a b) 0#(negCleanAncWires n k)))) := by
  have h2n : 2 * n * k = n * k + n * k := by ring
  -- Every gate in `negCleanShiftedSLP n k hk r` targets wire `≥ 2*n*k + k`
  have htargets : ∀ g ∈ negCleanShiftedSLP n k hk r,
      2 * n * k + k ≤ (boolGateTarget g).val := by
    intro g hg
    rcases mapBoolSLP_targets _ _ _ g hg with ⟨g', hg', heq⟩
    rw [heq]
    have hgt := negacyclicCoeffSLP_targets_ge n k hk r g' hg'
    unfold negCleanShiftEmbed
    split_ifs <;> dsimp only <;> omega
  -- Pullback of `glue a (glue b (glue z anc))` along `negCleanShiftEmbed n k` is independent of `z`
  have hpull_eq : ∀ (a' b' : BitVec (n * k)) (z' : BitVec k) (anc : BitVec (negCleanAncWires n k)),
      pullBits (negCleanShiftEmbed n k) (glue a' (glue b' (glue z' anc))) =
        BitVec.ofFnLE fun w : Fin (negCoeffNumWires n k) =>
          if h1 : w.val < n * k then a'.getLsbD w.val
          else if h2 : w.val < 2 * n * k then b'.getLsbD (w.val - n * k)
          else anc.getLsbD (w.val - 2 * n * k) := by
    intro a' b' z' anc
    apply BitVec.eq_of_getLsbD_eq; intro idx hidx
    have hfin : (⟨idx, hidx⟩ : Fin (negCoeffNumWires n k)).val = idx := rfl
    rw [← hfin, getLsbD_pullBits, getLsbD_ofFnLE']
    simp only [hidx, ↓reduceDIte]
    unfold negCleanShiftEmbed
    dsimp only
    by_cases h1 : idx < n * k
    · have h12 : idx < 2 * n * k := by omega
      simp only [h1, h12, ↓reduceDIte]
      exact getLsbD_glue_low a' _ idx h1
    · by_cases h2 : idx < 2 * n * k
      · simp only [h1, h2, ↓reduceDIte]
        have hidx1 : idx = n * k + (idx - n * k) := by omega
        rw [hidx1, getLsbD_glue_high a' _ (idx - n * k) (by omega),
          getLsbD_glue_low b' _ (idx - n * k) (by omega)]
        congr 1; omega
      · simp only [h1, h2, ↓reduceDIte]
        have hidx1 : idx + k = n * k + (n * k + (k + (idx - 2 * n * k))) := by omega
        rw [hidx1,
          getLsbD_glue_high a' _ (n * k + (k + (idx - 2 * n * k))) (by unfold negCleanAncWires; omega),
          getLsbD_glue_high b' _ (k + (idx - 2 * n * k)) (by unfold negCleanAncWires; omega),
          getLsbD_glue_high z' anc (idx - 2 * n * k) (by unfold negCleanAncWires; omega)]
  refine circuitOperator_loadedBennettOracle_on_zero_anc (n * k) (n * k) k (negCleanAncWires n k)
    (negCleanShiftedSLP n k hk r) (negCleanSrcWire n k r) (negCleanSrcWire_ge n k r)
    (negacyclicCoeffBitVec n k r) ?_ ?_ ?_ a b z
  · -- `hpres`: all wires `< 2*n*k + k` are preserved for arbitrary `anc`!
    intro a' b' z' anc
    have hlt_pres : ∀ w : Fin (negCleanTotalWires n k), w.val < 2 * n * k + k →
        (evalBoolSLP (negCleanShiftedSLP n k hk r) (glue a' (glue b' (glue z' anc)))).getLsbD w.val =
        (glue a' (glue b' (glue z' anc))).getLsbD w.val :=
      fun w hw => evalBoolSLP_getLsbD_of_ne_target _ _ w fun g hg heq => by
        have := htargets g hg; rw [heq] at this; omega
    refine ⟨?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [getLsbD_lowBits _ _ hi, hlt_pres ⟨i, by unfold negCleanTotalWires; omega⟩ (by dsimp only; omega),
        getLsbD_glue_low a' _ i hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [getLsbD_lowBits _ _ hi, getLsbD_highBits _ _ (by omega),
        hlt_pres ⟨n * k + i, by unfold negCleanTotalWires; omega⟩ (by dsimp only; omega),
        getLsbD_glue_high a' _ i (by omega), getLsbD_glue_low b' _ i hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [getLsbD_lowBits _ _ hi, getLsbD_highBits _ _ (by omega),
        getLsbD_highBits _ _ (by omega),
        hlt_pres ⟨n * k + (n * k + i), by unfold negCleanTotalWires; omega⟩ (by dsimp only; omega),
        getLsbD_glue_high a' _ (n * k + i) (by omega),
        getLsbD_glue_high b' _ i (by omega), getLsbD_glue_low z' anc i hi]
  · -- `hcomp`: output bits on `negCleanSrcWire` match `negacyclicCoeffBitVec n k r a' b'`
    intro a' b' z' j
    have hmap := evalBoolSLP_mapBoolSLP (negCleanShiftEmbed n k) (negCleanShiftEmbed_injective n k)
      (negacyclicCoeffSLP n k hk r) (glue a' (glue b' (glue z' 0#(negCleanAncWires n k))))
    have hp := congrArg (fun bv : BitVec (negCoeffNumWires n k) =>
      bv.getLsbD (negCoeffAccWire n k r n le_rfl j).val) hmap.2
    rw [getLsbD_pullBits] at hp
    change (evalBoolSLP (mapBoolSLP (negCleanShiftEmbed n k) (negCleanShiftEmbed_injective n k)
      (negacyclicCoeffSLP n k hk r))
      (glue a' (glue b' (glue z' 0#(negCleanAncWires n k))))).getLsbD
      (negCleanShiftEmbed n k (negCoeffAccWire n k r n le_rfl j)).val = _
    rw [hp, hpull_eq]
    let v0 : BitVec (negCoeffNumWires n k) :=
      BitVec.ofFnLE fun w : Fin (negCoeffNumWires n k) =>
        if h1 : w.val < n * k then a'.getLsbD w.val
        else if h2 : w.val < 2 * n * k then b'.getLsbD (w.val - n * k)
        else (0#(negCleanAncWires n k)).getLsbD (w.val - 2 * n * k)
    have hzero : ∀ w : Fin (negCoeffNumWires n k), 2 * n * k ≤ w.val →
        v0.getLsbD w.val = false := by
      intro w hw
      have hn1 : ¬ w.val < n * k := by omega
      have hn2 : ¬ w.val < 2 * n * k := by omega
      change (BitVec.ofFnLE _).getLsbD w.val = false
      rw [getLsbD_ofFnLE']
      simp [w.isLt, hn1, hn2]
    have hev := (evalBoolSLP_negacyclicCoeffSLP n k hk r v0 hzero).2
    have hbit := readReg_eq_ofNat_getLsbD (negCoeffAccWire n k r n le_rfl)
      (evalBoolSLP (negacyclicCoeffSLP n k hk r) v0) j
    change (evalBoolSLP (negacyclicCoeffSLP n k hk r) v0).getLsbD
      (negCoeffAccWire n k r n le_rfl j).val = _
    rw [← hbit, hev]
    unfold negacyclicCoeffBitVec
    have hv0_eq : v0 =
      (BitVec.ofFnLE fun w : Fin (negCoeffNumWires n k) =>
        if w.val < n * k then a'.getLsbD w.val
        else if w.val < 2 * n * k then b'.getLsbD (w.val - n * k)
        else false) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change (BitVec.ofFnLE _).getLsbD i = (BitVec.ofFnLE _).getLsbD i
      rw [getLsbD_ofFnLE', getLsbD_ofFnLE']
      simp only [hi, ↓reduceDIte]
      split_ifs <;> simp
    rw [hv0_eq]
  · -- `hanc_indep`: ancillas after `evalBoolSLP` are independent of `z`
    intro a' b' z₁ z₂
    have hmap1 := evalBoolSLP_mapBoolSLP (negCleanShiftEmbed n k) (negCleanShiftEmbed_injective n k)
      (negacyclicCoeffSLP n k hk r) (glue a' (glue b' (glue z₁ 0#(negCleanAncWires n k))))
    have hmap2 := evalBoolSLP_mapBoolSLP (negCleanShiftEmbed n k) (negCleanShiftEmbed_injective n k)
      (negacyclicCoeffSLP n k hk r) (glue a' (glue b' (glue z₂ 0#(negCleanAncWires n k))))
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_highBits _ _ hi, getLsbD_highBits _ _ (by omega), getLsbD_highBits _ _ (by omega)]
    rw [getLsbD_highBits _ _ hi, getLsbD_highBits _ _ (by omega), getLsbD_highBits _ _ (by omega)]
    let w : Fin (negCoeffNumWires n k) := ⟨2 * n * k + i, by unfold negCleanAncWires at hi; omega⟩
    have hw_emb : (negCleanShiftEmbed n k w).val = n * k + (n * k + (k + i)) := by
      unfold negCleanShiftEmbed w; dsimp only
      have hn : ¬ 2 * n * k + i < 2 * n * k := by omega
      simp only [hn, ↓reduceDIte]; omega
    rw [← hw_emb]
    have hp1 := congrArg (fun bv : BitVec (negCoeffNumWires n k) => bv.getLsbD w.val) hmap1.2
    have hp2 := congrArg (fun bv : BitVec (negCoeffNumWires n k) => bv.getLsbD w.val) hmap2.2
    rw [getLsbD_pullBits] at hp1 hp2
    change (evalBoolSLP (mapBoolSLP (negCleanShiftEmbed n k) (negCleanShiftEmbed_injective n k)
      (negacyclicCoeffSLP n k hk r)) _).getLsbD (negCleanShiftEmbed n k w).val =
      (evalBoolSLP (mapBoolSLP (negCleanShiftEmbed n k) (negCleanShiftEmbed_injective n k)
      (negacyclicCoeffSLP n k hk r)) _).getLsbD (negCleanShiftEmbed n k w).val
    rw [hp1, hp2, hpull_eq, hpull_eq]

end QL.MLKEMn256
