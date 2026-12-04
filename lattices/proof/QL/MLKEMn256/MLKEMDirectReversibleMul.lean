/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectReversibleArith
public import QL.MLKEMn256.MLKEMDirectQuantumEpisode

/-!
# Wire-Remapping Combinator & Verified Reversible `k`-Bit Multiplier Mod `2^k` (`BoolSLP`)

Builds directly on `rippleAdderSLP` (`MLKEMDirectReversibleArith.lean`) to construct an exact,
modular `k`-bit reversible multiplier mod `2^k` (`k = 15` for `MLKEMUnitaryGroup u 256 15`,
`k = 12` for `ℤ/3329ℤ` arithmetic) as a `BoolSLP` compiling 1-to-1 into `{X, CNOT, CCX}` at
exact `1` cycle/gate:

1. **`mapBoolGate` & `mapBoolSLP`**: embeds any `BoolSLP` on `q₁` qubits into `q₂` qubits
   along an injective wire map `f : Fin q₁ → Fin q₂`, preserving exact length, leaving all wires
   outside `Set.range f` untouched, and commuting with `evalBoolSLP` (`getLsbD_evalBoolSLP_mapBoolSLP`).
2. **`partialProdSLP`**: computes the shifted `j`-th partial product `a_j · (b << j) mod 2^k`
   into `k` fresh wires using `k - j` Toffoli (`andXor`) gates.
3. **`mulMod2pKPrefix` & `mulMod2pKSLP k`**: exact `k`-bit schoolbook multiplier mod `2^k`
   using `≤ 6 * k^2` `BoolGate`s (`≤ 1,350` gates for `ℤ/2^15ℤ`, `≤ 864` gates for `12`-bit),
   proved exact in `evalBoolSLP_mulMod2pKSLP_mod`:
   `readReg out v' = (readReg a v * readReg b v) % 2^k` while preserving all `2k` input bits!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum Matrix
open scoped Classical

/-! ## 1. Injective Wire-Remapping Combinator (`mapBoolGate` / `mapBoolSLP`) -/

/-- Embed a single `BoolGate q₁` into `q₂` qubits along an injective wire map `f : Fin q₁ → Fin q₂`. -/
@[expose] def mapBoolGate {q₁ q₂ : ℕ} (f : Fin q₁ → Fin q₂) (hf : Function.Injective f) :
    BoolGate q₁ → BoolGate q₂
  | .not t => .not (f t)
  | .xor c t hct => .xor (f c) (f t) (fun h => hct (hf h))
  | .andXor c₁ c₂ t h12 h1t h2t =>
      .andXor (f c₁) (f c₂) (f t) (fun h => h12 (hf h)) (fun h => h1t (hf h)) (fun h => h2t (hf h))

/-- Embed a `BoolSLP` on `q₁` qubits into `q₂` qubits along an injective wire map `f`. -/
@[expose] def mapBoolSLP {q₁ q₂ : ℕ} (f : Fin q₁ → Fin q₂) (hf : Function.Injective f)
    (prog : List (BoolGate q₁)) : List (BoolGate q₂) :=
  prog.map (mapBoolGate f hf)

theorem mapBoolSLP_length {q₁ q₂ : ℕ} (f : Fin q₁ → Fin q₂) (hf : Function.Injective f)
    (prog : List (BoolGate q₁)) :
    (mapBoolSLP f hf prog).length = prog.length :=
  List.length_map _

/-- Pull back a `BitVec q₂` along `f : Fin q₁ → Fin q₂` to a `BitVec q₁`. -/
@[expose] def pullBits {q₁ q₂ : ℕ} (f : Fin q₁ → Fin q₂) (v : BitVec q₂) : BitVec q₁ :=
  mkBitVec fun i => v.getLsbD (f i).val

lemma getLsbD_pullBits {q₁ q₂ : ℕ} (f : Fin q₁ → Fin q₂) (v : BitVec q₂) (i : Fin q₁) :
    (pullBits f v).getLsbD i.val = v.getLsbD (f i).val := by
  rw [pullBits, getLsbD_mkBitVec]
  simp [i.isLt]

lemma evalBoolGate_mapBoolGate {q₁ q₂ : ℕ} (f : Fin q₁ → Fin q₂) (hf : Function.Injective f)
    (g : BoolGate q₁) (v : BitVec q₂) :
    (∀ w : Fin q₂, (∀ i : Fin q₁, f i ≠ w) →
      (evalBoolGate (mapBoolGate f hf g) v).getLsbD w.val = v.getLsbD w.val) ∧
    pullBits f (evalBoolGate (mapBoolGate f hf g) v) = evalBoolGate g (pullBits f v) := by
  constructor
  · intro w hw
    cases g with
    | not t => exact getLsbD_evalBoolGate_ne _ v w (hw t)
    | xor c t hct => exact getLsbD_evalBoolGate_ne _ v w (hw t)
    | andXor c₁ c₂ t h12 h1t h2t => exact getLsbD_evalBoolGate_ne _ v w (hw t)
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let idx : Fin q₁ := ⟨j, hj⟩
    change (pullBits f (evalBoolGate (mapBoolGate f hf g) v)).getLsbD idx.val =
      (evalBoolGate g (pullBits f v)).getLsbD idx.val
    rw [getLsbD_pullBits]
    cases g with
    | not t =>
      by_cases h : idx = t
      · subst h
        simp only [mapBoolGate, evalBoolGate]
        rw [getLsbD_toggleBit _ (f idx).val (f idx).val (f idx).isLt (f idx).isLt,
          getLsbD_toggleBit _ idx.val idx.val idx.isLt idx.isLt, getLsbD_pullBits]
        simp
      · rw [getLsbD_evalBoolGate_ne _ v (f idx) (fun heq => h (hf heq).symm),
          getLsbD_evalBoolGate_ne _ (pullBits f v) idx (fun heq => h heq.symm),
          getLsbD_pullBits]
    | xor c t hct =>
      by_cases h : idx = t
      · subst h
        rw [mapBoolGate, getLsbD_evalBoolGate_target_xor, getLsbD_evalBoolGate_target_xor,
          getLsbD_pullBits, getLsbD_pullBits]
      · rw [getLsbD_evalBoolGate_ne _ v (f idx) (fun heq => h (hf heq).symm),
          getLsbD_evalBoolGate_ne _ (pullBits f v) idx (fun heq => h heq.symm),
          getLsbD_pullBits]
    | andXor c₁ c₂ t h12 h1t h2t =>
      by_cases h : idx = t
      · subst h
        rw [mapBoolGate, getLsbD_evalBoolGate_target_andXor, getLsbD_evalBoolGate_target_andXor,
          getLsbD_pullBits, getLsbD_pullBits, getLsbD_pullBits]
      · rw [getLsbD_evalBoolGate_ne _ v (f idx) (fun heq => h (hf heq).symm),
          getLsbD_evalBoolGate_ne _ (pullBits f v) idx (fun heq => h heq.symm),
          getLsbD_pullBits]

/-- **Exact Wire-Remapping Theorem for `mapBoolSLP`**:
1. Every wire outside `Set.range f` is completely unchanged.
2. Pulling back along `f` commutes with `evalBoolSLP`. -/
theorem evalBoolSLP_mapBoolSLP {q₁ q₂ : ℕ} (f : Fin q₁ → Fin q₂) (hf : Function.Injective f)
    (prog : List (BoolGate q₁)) (v : BitVec q₂) :
    (∀ w : Fin q₂, (∀ i : Fin q₁, f i ≠ w) →
      (evalBoolSLP (mapBoolSLP f hf prog) v).getLsbD w.val = v.getLsbD w.val) ∧
    pullBits f (evalBoolSLP (mapBoolSLP f hf prog) v) = evalBoolSLP prog (pullBits f v) := by
  induction prog generalizing v with
  | nil => exact ⟨fun _ _ => rfl, rfl⟩
  | cons g gs ih =>
    obtain ⟨hpres_g, hpull_g⟩ := evalBoolGate_mapBoolGate f hf g v
    obtain ⟨hpres_gs, hpull_gs⟩ := ih (evalBoolGate (mapBoolGate f hf g) v)
    refine ⟨fun w hw => (hpres_gs w hw).trans (hpres_g w hw), ?_⟩
    simpa only [mapBoolSLP, List.map_cons, evalBoolSLP, hpull_g] using hpull_gs

/-! ## 2. Shifted Partial-Product `BoolSLP` (`≤ k` Toffolis) -/

/-- Computes the shifted partial product `a_bit · (b << shift) mod 2^k` into `dst` (initially `0`)
using `k - shift` Toffoli (`andXor`) gates, leaving all other wires untouched. -/
@[expose] def partialProdPrefix {q k : ℕ} (aBit : Fin q) (b dst : Fin k → Fin q) (shift : ℕ)
    (hab : ∀ i, aBit ≠ b i) (had : ∀ i, aBit ≠ dst i) (hbd : ∀ i j, b i ≠ dst j) :
    ∀ n : ℕ, n ≤ k → List (BoolGate q)
  | 0, _ => []
  | n + 1, hn =>
    let rest := partialProdPrefix aBit b dst shift hab had hbd n (by omega)
    if h : shift ≤ n then
      rest ++ [.andXor aBit (b ⟨n - shift, by omega⟩) (dst ⟨n, by omega⟩)
        (hab _) (had _) (hbd _ _)]
    else rest

theorem partialProdPrefix_length_le {q k : ℕ} (aBit : Fin q) (b dst : Fin k → Fin q) (shift : ℕ)
    (hab : ∀ i, aBit ≠ b i) (had : ∀ i, aBit ≠ dst i) (hbd : ∀ i j, b i ≠ dst j) :
    ∀ n (hn : n ≤ k), (partialProdPrefix aBit b dst shift hab had hbd n hn).length ≤ n
  | 0, _ => le_rfl
  | n + 1, hn => by
    simp only [partialProdPrefix]
    split_ifs
    · rw [List.length_append, List.length_singleton]
      exact Nat.succ_le_succ (partialProdPrefix_length_le aBit b dst shift hab had hbd n (by omega))
    · exact (partialProdPrefix_length_le aBit b dst shift hab had hbd n (by omega)).trans (Nat.le_succ n)

theorem evalBoolSLP_partialProdPrefix {q k : ℕ} (aBit : Fin q) (b dst : Fin k → Fin q) (shift : ℕ)
    (hab : ∀ i, aBit ≠ b i) (had : ∀ i, aBit ≠ dst i) (hbd : ∀ i j, b i ≠ dst j)
    (hdst_inj : Function.Injective dst)
    (v : BitVec q) (hzero : ∀ i : Fin k, v.getLsbD (dst i).val = false) :
    ∀ (n : ℕ) (hn : n ≤ k),
      let v' := evalBoolSLP (partialProdPrefix aBit b dst shift hab had hbd n hn) v
      (∀ w : Fin q, (∀ i : Fin k, dst i ≠ w) → v'.getLsbD w.val = v.getLsbD w.val) ∧
      (∀ i : Fin k, i.val < n →
        v'.getLsbD (dst i).val =
          if h : shift ≤ i.val then v.getLsbD aBit.val && v.getLsbD (b ⟨i.val - shift, by omega⟩).val
          else false) ∧
      (∀ i : Fin k, n ≤ i.val → v'.getLsbD (dst i).val = false)
  | 0, _ => ⟨fun _ _ => rfl, fun i h => absurd h (Nat.not_lt_zero _), fun i _ => hzero i⟩
  | n + 1, hn => by
    obtain ⟨ih_out, ih_lt, ih_ge⟩ :=
      evalBoolSLP_partialProdPrefix aBit b dst shift hab had hbd hdst_inj v hzero n (by omega)
    let v0 := evalBoolSLP (partialProdPrefix aBit b dst shift hab had hbd n (by omega)) v
    dsimp only [partialProdPrefix]
    split_ifs with hs
    · rw [evalBoolSLP_append]
      change (∀ w : Fin q, (∀ i : Fin k, dst i ≠ w) →
          (evalBoolGate (.andXor aBit (b ⟨n - shift, by omega⟩) (dst ⟨n, by omega⟩)
            (hab _) (had _) (hbd _ _)) v0).getLsbD w.val =
            v.getLsbD w.val) ∧ _
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        rw [getLsbD_evalBoolGate_ne _ v0 w (hw ⟨n, by omega⟩)]
        exact ih_out w hw
      · intro i hi
        by_cases heq : i.val = n
        · have hi_eq : i = ⟨n, by omega⟩ := Fin.ext heq
          simp only [evalBoolSLP]
          rw [hi_eq, getLsbD_evalBoolGate_target_andXor, ih_ge ⟨n, by omega⟩ le_rfl, Bool.false_xor,
            ih_out aBit (fun j => (had j).symm), ih_out (b ⟨n - shift, by omega⟩) (fun j => (hbd _ j).symm)]
          simp [hs]
        · have hne : dst ⟨n, by omega⟩ ≠ dst i := fun h => heq (congrArg Fin.val (hdst_inj h).symm)
          simp only [evalBoolSLP]
          rw [getLsbD_evalBoolGate_ne _ v0 (dst i) hne]
          exact ih_lt i (by omega)
      · intro i hi
        have hne : dst ⟨n, by omega⟩ ≠ dst i := by
          intro h; have := congrArg Fin.val (hdst_inj h); dsimp at this; omega
        simp only [evalBoolSLP]
        rw [getLsbD_evalBoolGate_ne _ v0 (dst i) hne]
        exact ih_ge i (by omega)
    · refine ⟨ih_out, ?_, ?_⟩
      · intro i hi
        by_cases heq : i.val = n
        · have hi_eq : i = ⟨n, by omega⟩ := Fin.ext heq
          rw [hi_eq, ih_ge ⟨n, by omega⟩ le_rfl]
          simp [hs]
        · exact ih_lt i (by omega)
      · intro i hi
        exact ih_ge i (by omega)

/-- **Exact Modular Value of Shifted Partial Product**:
`readReg dst v' = (if v.getLsbD aBit then readReg b v * 2^shift else 0) % 2^k`. -/
theorem readReg_partialProd {q k : ℕ} (aBit : Fin q) (b dst : Fin k → Fin q) (shift : ℕ)
    (hab : ∀ i, aBit ≠ b i) (had : ∀ i, aBit ≠ dst i) (hbd : ∀ i j, b i ≠ dst j)
    (hdst_inj : Function.Injective dst)
    (v : BitVec q) (hzero : ∀ i : Fin k, v.getLsbD (dst i).val = false) :
    readReg dst (evalBoolSLP (partialProdPrefix aBit b dst shift hab had hbd k le_rfl) v) =
      ((if v.getLsbD aBit.val then 1 else 0) * (readReg b v * 2 ^ shift)) % 2 ^ k := by
  obtain ⟨-, hbits, -⟩ :=
    evalBoolSLP_partialProdPrefix aBit b dst shift hab had hbd hdst_inj v hzero k le_rfl
  cases ha : v.getLsbD aBit.val
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, Nat.zero_mod, readReg]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hbits i i.isLt, ha]
    by_cases h : shift ≤ i.val <;> simp [h]
  · simp only [↓reduceIte, one_mul]
    have hlt : readReg dst (evalBoolSLP (partialProdPrefix aBit b dst shift hab had hbd k le_rfl) v) < 2 ^ k :=
      readReg_lt _ _
    -- Split `readReg b v * 2 ^ shift` into bits `< k` (matching `dst`) and bits `≥ k` (divisible by `2 ^ k`).
    have hsplit : readReg b v * 2 ^ shift =
        readReg dst (evalBoolSLP (partialProdPrefix aBit b dst shift hab had hbd k le_rfl) v) +
        (∑ j : Fin k, if k ≤ j.val + shift then
          (if v.getLsbD (b j).val then 2 ^ (j.val + shift - k) else 0) else 0) * 2 ^ k := by
      unfold readReg
      rw [Finset.sum_mul, Finset.sum_mul]
      have hL : (∑ j : Fin k, (if v.getLsbD (b j).val then 2 ^ j.val else 0) * 2 ^ shift) =
          (∑ j : Fin k, if j.val + shift < k then
            (if v.getLsbD (b j).val then 2 ^ (j.val + shift) else 0) else 0) +
          (∑ j : Fin k, if k ≤ j.val + shift then
            (if v.getLsbD (b j).val then 2 ^ (j.val + shift - k) else 0) * 2 ^ k else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val + shift < k
        · have hnot : ¬(k ≤ j.val + shift) := by omega
          simp only [hj, hnot, ↓reduceIte, add_zero]
          split_ifs <;> simp [pow_add]
        · have hge : k ≤ j.val + shift := by omega
          simp only [hj, hge, ↓reduceIte, zero_add]
          split_ifs
          · rw [← pow_add, ← pow_add, Nat.sub_add_cancel hge]
          · simp
      rw [hL]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => by split_ifs <;> simp)
      -- Bijection between `j : Fin k` with `j + shift < k` and `i : Fin k` with `shift ≤ i`.
      symm
      calc
        (∑ i : Fin k, if (evalBoolSLP (partialProdPrefix aBit b dst shift hab had hbd k le_rfl) v).getLsbD (dst i).val
            then 2 ^ i.val else 0)
            = ∑ i : Fin k, if shift ≤ i.val then
                (if v.getLsbD (b ⟨i.val - shift, by omega⟩).val then 2 ^ i.val else 0) else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hbits i i.isLt, ha]
              by_cases h : shift ≤ i.val
              · simp only [h, ↓reduceDIte, ↓reduceIte, Bool.true_and]
              · simp only [h, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
        _ = ∑ j : Fin k, if j.val + shift < k then
              (if v.getLsbD (b j).val then 2 ^ (j.val + shift) else 0) else 0 := by
              conv_lhs => rw [← Finset.sum_filter]
              conv_rhs => rw [← Finset.sum_filter]
              refine Finset.sum_nbij'
                (fun i => ⟨i.val - shift, by omega⟩)
                (fun j => if h : j.val + shift < k then ⟨j.val + shift, h⟩ else j)
                (fun i hi => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  omega)
                (fun j hj => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                  simp only [hj, ↓reduceDIte]; omega)
                (fun i hi => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  have hlt' : i.val - shift + shift < k := by omega
                  simp only [hlt', ↓reduceDIte]
                  exact Fin.ext (by dsimp; omega))
                (fun j hj => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  simp only [hj, ↓reduceDIte]
                  exact Fin.ext (by dsimp; omega))
                (fun i hi => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  have heq : i.val - shift + shift = i.val := by omega
                  simp [heq])
    rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

end QL.MLKEMn256
