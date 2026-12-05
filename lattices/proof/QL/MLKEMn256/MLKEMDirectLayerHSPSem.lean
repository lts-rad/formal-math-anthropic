/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectLayerHSP
import Crypto.Words.BitVec

/-!
# Exact Semantics & Born-Rule Rank-Extension Bound for `layerHSPEpisodePlaced`

Proves the three hypotheses (`hpres`, `hanc_indep`, `hcomp`) of `val_loadedBennettHSP_outside_ge_half`
(`MLKEMDirectLoadedHSPRecovery.lean`) for the concrete runtime-loaded elementary-abelian
layer action circuit `layerActionSLP u n k hk m` (`MLKEMDirectLayerHSP.lean`):

1. **`layerActionSLP_targets_ge_ancBase`** & **`layerActionSLP_disjoint_Z`**: every target wire
   lies in `[layerAncBase ..)` and every gate is completely disjoint from the output register `Z`.
2. **`evalBoolSLP_ctrlCopySLP`** & **`evalBoolSLP_matAddMod2pKSLP`**: exact bit-level semantics
   of controlled bit-vector copy and `u × u` matrix addition mod `2^k`.
3. **`evalBoolSLP_layerActionSLP_comp`**: writes `layerActionBitVec u n k m inp x`
   (`(M_0 + ∑ x_j · X_j) · v mod (X^n + 1, 2^k)`) into `layerOutSrcWire u n k m`.
4. **`val_layerHSPEpisode_outside_ge_half`**: plugs `layerHSPEpisodePlaced` directly into
   `val_loadedBennettHSP_outside_ge_half` for the exact **`≥ 1/2`** Born-rule rank-extension
   bound per episode (using `< 2^35 / 2^36 / 2^37` native `{H, X, CNOT, CCX}` gates!).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix
open scoped Classical

private lemma getLsbD_ofFnLE_l {N : ℕ} (f : Fin N → Bool) (j : ℕ) :
    (BitVec.ofFnLE f).getLsbD j = if h : j < N then f ⟨j, h⟩ else false :=
  Crypto.getLsbD_toBV f j

/-! ## 1. Syntactic Wire-Disjointness & Target-Preservation for `layerActionSLP` -/

private lemma boolGateTarget_map {q₁ q₂ : ℕ} (f : Fin q₁ → Fin q₂) (hf : Function.Injective f)
    (g : BoolGate q₁) : boolGateTarget (mapBoolGate f hf g) = f (boolGateTarget g) := by
  cases g <;> rfl

private lemma boolGateDisjoint_map_l {q₁ q₂ : ℕ} (f : Fin q₁ → Fin q₂) (hf : Function.Injective f)
    {P : Fin q₂ → Prop} (hP : ∀ w, ¬P (f w)) (g : BoolGate q₁) :
    boolGateDisjoint P (mapBoolGate f hf g) := by
  cases g with
  | not t => exact hP t
  | xor c t _ => exact ⟨hP c, hP t⟩
  | andXor c₁ c₂ t _ _ _ => exact ⟨hP c₁, hP c₂, hP t⟩

private lemma evalBoolSLP_preserves_lt_targets {q : ℕ} (prog : List (BoolGate q)) (B : ℕ)
    (htgt : ∀ g ∈ prog, B ≤ (boolGateTarget g).val)
    (v : BitVec q) (w : Fin q) (hw : w.val < B) :
    (evalBoolSLP prog v).getLsbD w.val = v.getLsbD w.val := by
  induction prog generalizing v with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalBoolSLP]
    rw [ih (fun g' hg' => htgt g' (by simp [hg'])) _]
    have hge := htgt g (by simp)
    cases g with
    | not t => exact getLsbD_evalBoolGate_ne _ _ _ (by intro h; dsimp [boolGateTarget] at hge; omega)
    | xor c t _ => exact getLsbD_evalBoolGate_ne _ _ _ (by intro h; dsimp [boolGateTarget] at hge; omega)
    | andXor c₁ c₂ t _ _ _ => exact getLsbD_evalBoolGate_ne _ _ _ (by intro h; dsimp [boolGateTarget] at hge; omega)

/-- Output register `Z` predicate in `layerTotalQubits`: `[layerInputBits + m .. layerAncBase)`. -/
@[expose] def layerIsZ (u n k m : ℕ) (w : Fin (layerTotalQubits u n k m)) : Prop :=
  layerInputBits u n k m + m ≤ w.val ∧ w.val < layerAncBase u n k m

private lemma layerCtrlCopyEmbed_not_Z (u n k m : ℕ) (j : Fin m)
    (w : Fin (ctrlCopyWires (matBits u n k))) :
    ¬layerIsZ u n k m (layerCtrlCopyEmbed u n k m j w) := by
  unfold layerIsZ layerCtrlCopyEmbed layerAncBase layerInputBits
  have hm : (j.val + 2) * matBits u n k ≤ (m + 1) * matBits u n k :=
    Nat.mul_le_mul_right (matBits u n k) (by omega)
  have hm' : (j.val + 1) * matBits u n k + matBits u n k = (j.val + 2) * matBits u n k := by ring
  split_ifs <;> (dsimp only; omega)

private lemma layerMatAddEmbed_not_Z (u n k m : ℕ) (j : Fin m)
    (w : Fin (matAddTotalWires u n k)) :
    ¬layerIsZ u n k m (layerMatAddEmbed u n k m j w) := by
  unfold layerIsZ layerMatAddEmbed layerAccMBase layerAncBase layerInputBits
  have hm0 : matBits u n k ≤ (m + 1) * matBits u n k := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  split_ifs <;> (dsimp only; omega)

private lemma layerMatVecEmbed_not_Z (u n k m : ℕ)
    (w : Fin (matVecTotalWires u n k)) :
    ¬layerIsZ u n k m (layerMatVecEmbed u n k m w) := by
  unfold layerIsZ layerMatVecEmbed layerAccMBase layerAncBase layerInputBits
  have hm0 : matBits u n k ≤ (m + 1) * matBits u n k := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  split_ifs <;> (dsimp only; omega)

/-- Every gate in `layerActionSLP u n k hk m` is completely disjoint from the `Z` register. -/
theorem layerActionSLP_disjoint_Z (u n k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    ∀ g ∈ layerActionSLP u n k hk m, boolGateDisjoint (layerIsZ u n k m) g := by
  have hcomb : ∀ t (ht : t ≤ m) g, g ∈ layerMatCombPrefixSLP u n k m t ht →
      boolGateDisjoint (layerIsZ u n k m) g := by
    intro t
    induction t with
    | zero => intro _ g hg; simp [layerMatCombPrefixSLP] at hg
    | succ s ih =>
      intro hs g hg
      simp only [layerMatCombPrefixSLP, List.mem_append] at hg
      rcases hg with ((hg | hg) | hg) | hg
      · exact ih (by omega) g hg
      · unfold mapBoolSLP at hg; rw [List.mem_map] at hg
        rcases hg with ⟨g₀, -, rfl⟩
        exact boolGateDisjoint_map_l _ _ (layerCtrlCopyEmbed_not_Z u n k m ⟨s, hs⟩) g₀
      · unfold mapBoolSLP at hg; rw [List.mem_map] at hg
        rcases hg with ⟨g₀, -, rfl⟩
        exact boolGateDisjoint_map_l _ _ (layerMatAddEmbed_not_Z u n k m ⟨s, hs⟩) g₀
      · unfold mapBoolSLP at hg; rw [List.mem_map] at hg
        rcases hg with ⟨g₀, -, rfl⟩
        exact boolGateDisjoint_map_l _ _ (layerCtrlCopyEmbed_not_Z u n k m ⟨s, hs⟩) g₀
  intro g hg
  unfold layerActionSLP at hg
  rw [List.mem_append] at hg
  rcases hg with hg | hg
  · exact hcomb m le_rfl g hg
  · unfold mapBoolSLP at hg; rw [List.mem_map] at hg
    rcases hg with ⟨g₀, -, rfl⟩
    exact boolGateDisjoint_map_l _ _ (layerMatVecEmbed_not_Z u n k m) g₀

/-- Every target wire of `cleanMatVecSLP u n k hk` is `≥ u * u * n * k + u * n * k` (`M, v` read-only). -/
private lemma cleanMatVecSLP_targets_ge (u n k : ℕ) (hk : 1 ≤ k) :
    ∀ g ∈ cleanMatVecSLP u n k hk, u * u * n * k + u * n * k ≤ (boolGateTarget g).val := by
  have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
  have hpoly_tgt : ∀ g ∈ cleanNegacyclicPolyMulSLP n k hk, 2 * n * k ≤ (boolGateTarget g).val := by
    have hcoeff : ∀ (r : Fin n) g, g ∈ cleanNegacyclicCoeffSLP n k hk r → 2 * n * k ≤ (boolGateTarget g).val := by
      intro r g hg
      unfold cleanNegacyclicCoeffSLP at hg
      simp only [List.mem_append, List.mem_reverse] at hg
      have hsh : ∀ g', g' ∈ negCleanShiftedSLP n k hk r → 2 * n * k ≤ (boolGateTarget g').val := by
        intro g' hg'
        unfold negCleanShiftedSLP mapBoolSLP at hg'; rw [List.mem_map] at hg'
        rcases hg' with ⟨g₀, hg₀, rfl⟩
        rw [boolGateTarget_map]
        have h0 := negacyclicCoeffSLP_targets_ge n k hk r g₀ hg₀
        unfold negCleanShiftEmbed
        have hn : ¬(boolGateTarget g₀).val < 2 * n * k := by omega
        simp only [hn, ↓reduceDIte]; omega
      rcases hg with (hg | hg) | hg
      · exact hsh g hg
      · unfold negCleanCopySLP at hg; rw [List.mem_map] at hg
        rcases hg with ⟨j, -, rfl⟩
        dsimp only [boolGateTarget]
        have h2n : 2 * n * k = n * k + n * k := by ring
        omega
      · exact hsh g hg
    have hpref : ∀ t (ht : t ≤ n) g, g ∈ cleanNegacyclicPolyMulPrefixSLP n k hk t ht →
        2 * n * k ≤ (boolGateTarget g).val := by
      intro t
      induction t with
      | zero => intro _ g hg; simp [cleanNegacyclicPolyMulPrefixSLP] at hg
      | succ s ih =>
        intro hs g hg
        simp only [cleanNegacyclicPolyMulPrefixSLP, List.mem_append] at hg
        rcases hg with hg | hg
        · exact ih (by omega) g hg
        · unfold mapBoolSLP at hg; rw [List.mem_map] at hg
          rcases hg with ⟨g₀, hg₀, rfl⟩
          rw [boolGateTarget_map]
          have h0 := hcoeff ⟨s, hs⟩ g₀ hg₀
          unfold polyCleanEmbed
          have hn : ¬(boolGateTarget g₀).val < 2 * n * k := by omega
          simp only [hn, ↓reduceDIte]
          have h3n : 3 * n * k = 2 * n * k + n * k := by ring
          split_ifs <;> (dsimp only; omega)
    exact hpref n le_rfl
  have hfwd : ∀ (i : Fin u) t (ht : t ≤ u) g, g ∈ matVecRowForwardPrefixSLP u n k hk i t ht →
      u * u * n * k + u * n * k ≤ (boolGateTarget g).val := by
    intro i t
    induction t with
    | zero => intro _ g hg; simp [matVecRowForwardPrefixSLP] at hg
    | succ s ih =>
      intro hs g hg
      simp only [matVecRowForwardPrefixSLP, List.mem_append] at hg
      rcases hg with ((hg | hg) | hg) | hg
      · exact ih (by omega) g hg
      · unfold mapBoolSLP at hg; rw [List.mem_map] at hg
        rcases hg with ⟨g₀, hg₀, rfl⟩
        rw [boolGateTarget_map]
        have h0 := hpoly_tgt g₀ hg₀
        unfold matVecPolyEmbed matVecAncBase
        have h2n : 2 * n * k = n * k + n * k := by ring
        have hn1 : ¬(boolGateTarget g₀).val < n * k := by omega
        have hn2 : ¬(boolGateTarget g₀).val < 2 * n * k := by omega
        simp only [hn1, hn2, ↓reduceDIte]
        split_ifs <;> (dsimp only; omega)
      · unfold mapBoolSLP at hg; rw [List.mem_map] at hg
        rcases hg with ⟨g₀, -, rfl⟩
        rw [boolGateTarget_map]
        unfold matVecAddEmbed matVecAncBase
        split_ifs <;> (dsimp only; omega)
      · unfold mapBoolSLP at hg; rw [List.mem_map] at hg
        rcases hg with ⟨g₀, hg₀, rfl⟩
        rw [boolGateTarget_map]
        have h0 := hpoly_tgt g₀ hg₀
        unfold matVecPolyEmbed matVecAncBase
        have h2n : 2 * n * k = n * k + n * k := by ring
        have hn1 : ¬(boolGateTarget g₀).val < n * k := by omega
        have hn2 : ¬(boolGateTarget g₀).val < 2 * n * k := by omega
        simp only [hn1, hn2, ↓reduceDIte]
        split_ifs <;> (dsimp only; omega)
  have hrow : ∀ (i : Fin u) g, g ∈ matVecRowCleanSLP u n k hk i →
      u * u * n * k + u * n * k ≤ (boolGateTarget g).val := by
    intro i g hg
    unfold matVecRowCleanSLP at hg
    simp only [List.mem_append, List.mem_reverse] at hg
    rcases hg with (hg | hg) | hg
    · exact hfwd i u le_rfl g hg
    · unfold matVecRowCopySLP at hg; rw [List.mem_map] at hg
      rcases hg with ⟨idx, -, rfl⟩
      dsimp only [boolGateTarget]; unfold matVecZBase; omega
    · exact hfwd i u le_rfl g hg
  have hpref : ∀ r (hr : r ≤ u) g, g ∈ cleanMatVecPrefixSLP u n k hk r hr →
      u * u * n * k + u * n * k ≤ (boolGateTarget g).val := by
    intro r
    induction r with
    | zero => intro _ g hg; simp [cleanMatVecPrefixSLP] at hg
    | succ s ih =>
      intro hs g hg
      simp only [cleanMatVecPrefixSLP, List.mem_append] at hg
      rcases hg with hg | hg
      · exact ih (by omega) g hg
      · exact hrow ⟨s, hs⟩ g hg
  exact hpref u le_rfl

/-- Every target wire of `layerActionSLP u n k hk m` is `≥ layerAncBase u n k m`! -/
theorem layerActionSLP_targets_ge_ancBase (u n k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    ∀ g ∈ layerActionSLP u n k hk m, layerAncBase u n k m ≤ (boolGateTarget g).val := by
  have hmatAdd_tgt : ∀ g ∈ matAddMod2pKSLP u n k, 2 * matBits u n k ≤ (boolGateTarget g).val := by
    have hpref : ∀ t (ht : t ≤ u * u) g, g ∈ matAddMod2pKPrefixSLP u n k t ht →
        2 * matBits u n k ≤ (boolGateTarget g).val := by
      intro t
      induction t with
      | zero => intro _ g hg; simp [matAddMod2pKPrefixSLP] at hg
      | succ s ih =>
        intro hs g hg
        simp only [matAddMod2pKPrefixSLP, List.mem_append] at hg
        rcases hg with hg | hg
        · exact ih (by omega) g hg
        · unfold mapBoolSLP at hg; rw [List.mem_map] at hg
          rcases hg with ⟨g₀, hg₀, rfl⟩
          rw [boolGateTarget_map]
          have h0 := polyAddMod2pKSLP_targets_ge n k g₀ hg₀
          unfold matAddEmbed matBits
          have h2n : 2 * n * k = n * k + n * k := by ring
          have hn1 : ¬(boolGateTarget g₀).val < n * k := by omega
          have hn2 : ¬(boolGateTarget g₀).val < 2 * n * k := by omega
          have h2u : 2 * (u * u * n * k) = 2 * (u * u) * n * k := by ring
          have h3u : 3 * (u * u) * n * k = 2 * (u * u) * n * k + u * u * n * k := by ring
          simp only [hn1, hn2, ↓reduceDIte]
          split_ifs <;> (dsimp only; omega)
    exact hpref (u * u) le_rfl
  have hcomb : ∀ t (ht : t ≤ m) g, g ∈ layerMatCombPrefixSLP u n k m t ht →
      layerAncBase u n k m ≤ (boolGateTarget g).val := by
    intro t
    induction t with
    | zero => intro _ g hg; simp [layerMatCombPrefixSLP] at hg
    | succ s ih =>
      intro hs g hg
      simp only [layerMatCombPrefixSLP, List.mem_append] at hg
      rcases hg with ((hg | hg) | hg) | hg
      · exact ih (by omega) g hg
      · unfold mapBoolSLP at hg; rw [List.mem_map] at hg
        rcases hg with ⟨g₀, hg₀, rfl⟩
        rw [boolGateTarget_map]
        unfold ctrlCopySLP at hg₀; rw [List.mem_map] at hg₀
        rcases hg₀ with ⟨idx, -, rfl⟩
        dsimp only [boolGateTarget]
        unfold layerCtrlCopyEmbed
        have hn1 : ¬(1 + matBits u n k + idx.val = 0) := by omega
        have hn2 : ¬(1 + matBits u n k + idx.val < 1 + matBits u n k) := by omega
        simp only [hn1, hn2, ↓reduceDIte]; omega
      · unfold mapBoolSLP at hg; rw [List.mem_map] at hg
        rcases hg with ⟨g₀, hg₀, rfl⟩
        rw [boolGateTarget_map]
        have h0 := hmatAdd_tgt g₀ hg₀
        unfold layerMatAddEmbed
        have hn1 : ¬(boolGateTarget g₀).val < matBits u n k := by omega
        have hn2 : ¬(boolGateTarget g₀).val < 2 * matBits u n k := by omega
        simp only [hn1, hn2, ↓reduceDIte]
        split_ifs <;> (dsimp only; omega)
      · unfold mapBoolSLP at hg; rw [List.mem_map] at hg
        rcases hg with ⟨g₀, hg₀, rfl⟩
        rw [boolGateTarget_map]
        unfold ctrlCopySLP at hg₀; rw [List.mem_map] at hg₀
        rcases hg₀ with ⟨idx, -, rfl⟩
        dsimp only [boolGateTarget]
        unfold layerCtrlCopyEmbed
        have hn1 : ¬(1 + matBits u n k + idx.val = 0) := by omega
        have hn2 : ¬(1 + matBits u n k + idx.val < 1 + matBits u n k) := by omega
        simp only [hn1, hn2, ↓reduceDIte]; omega
  intro g hg
  unfold layerActionSLP at hg
  rw [List.mem_append] at hg
  rcases hg with hg | hg
  · exact hcomb m le_rfl g hg
  · unfold mapBoolSLP at hg; rw [List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    rw [boolGateTarget_map]
    have h0 := cleanMatVecSLP_targets_ge u n k hk g₀ hg₀
    unfold layerMatVecEmbed matBits
    have hn1 : ¬(boolGateTarget g₀).val < u * u * n * k := by omega
    have hn2 : ¬(boolGateTarget g₀).val < u * u * n * k + u * n * k := by omega
    simp only [hn1, hn2, ↓reduceDIte]
    split_ifs <;> (dsimp only; omega)

/-! ## 2. Exact `hpres` & `hanc_indep` for `val_loadedBennettHSP_outside_ge_half` -/

/-- **`hpres` for `layerActionSLP`**: preserves `inp`, `x`, and `z` completely! -/
theorem layerActionSLP_hpres (u n k : ℕ) (hk : 1 ≤ k) (m : ℕ)
    (inp : BitVec (layerInputBits u n k m)) (x : BitVec m)
    (z : BitVec (u * n * k)) (anc : BitVec (layerAncBits u n k m)) :
    let out := evalBoolSLP (layerActionSLP u n k hk m) (glue inp (glue x (glue z anc)))
    lowBits (layerInputBits u n k m) (m + (u * n * k + layerAncBits u n k m)) out = inp ∧
    lowBits m (u * n * k + layerAncBits u n k m)
      (highBits (layerInputBits u n k m) (m + (u * n * k + layerAncBits u n k m)) out) = x ∧
    lowBits (u * n * k) (layerAncBits u n k m)
      (highBits m (u * n * k + layerAncBits u n k m)
        (highBits (layerInputBits u n k m) (m + (u * n * k + layerAncBits u n k m)) out)) = z := by
  have htgt := layerActionSLP_targets_ge_ancBase u n k hk m
  let st : BitVec (layerTotalQubits u n k m) := glue inp (glue x (glue z anc))
  let out : BitVec (layerInputBits u n k m + (m + (u * n * k + layerAncBits u n k m))) :=
    evalBoolSLP (layerActionSLP u n k hk m) st
  have hbit : ∀ (p : ℕ) (hp : p < layerAncBase u n k m), out.getLsbD p = st.getLsbD p := by
    intro p hp
    have hlt : p < layerTotalQubits u n k m := by unfold layerTotalQubits layerAncBase at *; omega
    exact evalBoolSLP_preserves_lt_targets _ (layerAncBase u n k m) htgt st ⟨p, hlt⟩ hp
  change lowBits (layerInputBits u n k m) (m + (u * n * k + layerAncBits u n k m)) out = inp ∧
    lowBits m (u * n * k + layerAncBits u n k m)
      (highBits (layerInputBits u n k m) (m + (u * n * k + layerAncBits u n k m)) out) = x ∧
    lowBits (u * n * k) (layerAncBits u n k m)
      (highBits m (u * n * k + layerAncBits u n k m)
        (highBits (layerInputBits u n k m) (m + (u * n * k + layerAncBits u n k m)) out)) = z
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro p hp
    rw [getLsbD_lowBits _ p hp, hbit p (by unfold layerAncBase; omega)]
    simp only [st, layerTotalQubits, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, hp, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro p hp
    rw [getLsbD_lowBits _ p hp,
      getLsbD_highBits (m := layerInputBits u n k m) (r := m + (u * n * k + layerAncBits u n k m)) out p (by omega),
      hbit (layerInputBits u n k m + p) (by unfold layerAncBase; omega)]
    have h1 : ¬(layerInputBits u n k m + p < layerInputBits u n k m) := by omega
    have h2 : layerInputBits u n k m + p - layerInputBits u n k m = p := by omega
    simp only [st, layerTotalQubits, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      h1, h2, hp, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro p hp
    rw [getLsbD_lowBits _ p hp,
      getLsbD_highBits (m := m) (r := u * n * k + layerAncBits u n k m) _ p (by omega),
      getLsbD_highBits (m := layerInputBits u n k m) (r := m + (u * n * k + layerAncBits u n k m)) out (m + p) (by omega)]
    have hidx : layerInputBits u n k m + (m + p) < layerAncBase u n k m := by unfold layerAncBase; omega
    rw [hbit (layerInputBits u n k m + (m + p)) hidx]
    have h1 : ¬(layerInputBits u n k m + (m + p) < layerInputBits u n k m) := by omega
    have h2 : ¬(layerInputBits u n k m + (m + p) - layerInputBits u n k m < m) := by omega
    have h3 : layerInputBits u n k m + (m + p) - layerInputBits u n k m - m = p := by omega
    simp only [st, layerTotalQubits, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      h1, h2, h3, hp, ↓reduceIte]

/-- **`hanc_indep` for `layerActionSLP`**: the final ancilla state is completely independent of `z`! -/
theorem layerActionSLP_hanc_indep (u n k : ℕ) (hk : 1 ≤ k) (m : ℕ)
    (inp : BitVec (layerInputBits u n k m)) (x : BitVec m) (z₁ z₂ : BitVec (u * n * k)) :
    highBits (u * n * k) (layerAncBits u n k m)
      (highBits m (u * n * k + layerAncBits u n k m)
        (highBits (layerInputBits u n k m) (m + (u * n * k + layerAncBits u n k m))
          (evalBoolSLP (layerActionSLP u n k hk m) (glue inp (glue x (glue z₁ 0#(layerAncBits u n k m))))))) =
    highBits (u * n * k) (layerAncBits u n k m)
      (highBits m (u * n * k + layerAncBits u n k m)
        (highBits (layerInputBits u n k m) (m + (u * n * k + layerAncBits u n k m))
          (evalBoolSLP (layerActionSLP u n k hk m) (glue inp (glue x (glue z₂ 0#(layerAncBits u n k m))))))) := by
  have hdisj := (evalBoolSLP_disjoint (layerActionSLP u n k hk m) (layerActionSLP_disjoint_Z u n k hk m)).2
  let s₁ : BitVec (layerTotalQubits u n k m) := glue inp (glue x (glue z₁ 0#(layerAncBits u n k m)))
  let s₂ : BitVec (layerTotalQubits u n k m) := glue inp (glue x (glue z₂ 0#(layerAncBits u n k m)))
  have hagree : ∀ w : Fin (layerTotalQubits u n k m), ¬layerIsZ u n k m w →
      s₁.getLsbD w.val = s₂.getLsbD w.val := by
    intro w hw
    unfold layerIsZ layerAncBase at hw
    by_cases h1 : w.val < layerInputBits u n k m
    · simp only [s₁, s₂, layerTotalQubits, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, ↓reduceIte]
    · by_cases h2 : w.val - layerInputBits u n k m < m
      · simp only [s₁, s₂, layerTotalQubits, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, h2, ↓reduceIte]
      · have h3 : ¬(w.val - layerInputBits u n k m - m < u * n * k) := by omega
        simp only [s₁, s₂, layerTotalQubits, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          h1, h2, h3, ↓reduceIte]
  let o₁ : BitVec (layerInputBits u n k m + (m + (u * n * k + layerAncBits u n k m))) :=
    evalBoolSLP (layerActionSLP u n k hk m) s₁
  let o₂ : BitVec (layerInputBits u n k m + (m + (u * n * k + layerAncBits u n k m))) :=
    evalBoolSLP (layerActionSLP u n k hk m) s₂
  change highBits (u * n * k) (layerAncBits u n k m)
      (highBits m (u * n * k + layerAncBits u n k m)
        (highBits (layerInputBits u n k m) (m + (u * n * k + layerAncBits u n k m)) o₁)) =
    highBits (u * n * k) (layerAncBits u n k m)
      (highBits m (u * n * k + layerAncBits u n k m)
        (highBits (layerInputBits u n k m) (m + (u * n * k + layerAncBits u n k m)) o₂))
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  rw [getLsbD_highBits (m := u * n * k) (r := layerAncBits u n k m) _ p hp,
    getLsbD_highBits (m := m) (r := u * n * k + layerAncBits u n k m) _ (u * n * k + p) (by omega),
    getLsbD_highBits (m := layerInputBits u n k m) (r := m + (u * n * k + layerAncBits u n k m)) o₁ (m + (u * n * k + p)) (by omega),
    getLsbD_highBits (m := u * n * k) (r := layerAncBits u n k m) _ p hp,
    getLsbD_highBits (m := m) (r := u * n * k + layerAncBits u n k m) _ (u * n * k + p) (by omega),
    getLsbD_highBits (m := layerInputBits u n k m) (r := m + (u * n * k + layerAncBits u n k m)) o₂ (m + (u * n * k + p)) (by omega)]
  have hlt : layerInputBits u n k m + (m + (u * n * k + p)) < layerTotalQubits u n k m := by
    unfold layerTotalQubits; omega
  have hnotZ : ¬layerIsZ u n k m ⟨layerInputBits u n k m + (m + (u * n * k + p)), hlt⟩ := by
    unfold layerIsZ layerAncBase; dsimp only; omega
  exact hdisj s₁ s₂ hagree ⟨_, hlt⟩ hnotZ

/-! ## 3. Exact Computation Semantics (`layerActionSLP_hcomp`) & Born-Rule Rank-Extension Bound -/

/-- Entry-wise matrix addition mod `2^k` on `BitVec (matBits u n k)`. -/
@[expose] def matAddBitVec (u n k : ℕ) (A B : BitVec (matBits u n k)) : BitVec (matBits u n k) :=
  BitVec.ofFnLE fun idx : Fin (matBits u n k) =>
    if _h : 0 < n * k then
      let e : Fin (u * u) := ⟨idx.val / (n * k), Nat.div_lt_of_lt_mul (by
        have hmul : matBits u n k = (n * k) * (u * u) := by unfold matBits; ring
        rw [← hmul]; exact idx.isLt)⟩
      let aE : BitVec (n * k) := BitVec.ofFnLE fun j : Fin (n * k) => A.getLsbD (e.val * (n * k) + j.val)
      let bE : BitVec (n * k) := BitVec.ofFnLE fun j : Fin (n * k) => B.getLsbD (e.val * (n * k) + j.val)
      (polyAddBitVec n k aE bE).getLsbD (idx.val % (n * k))
    else false

/-- Extract the `j`-th `matBits u n k`-bit matrix (`M_0` for `j = 0`, `X_{j-1}` for `j ≥ 1`) from `inp`. -/
@[expose] def layerInpMat (u n k m : ℕ) (j : Fin (m + 1)) (inp : BitVec (layerInputBits u n k m)) :
    BitVec (matBits u n k) :=
  BitVec.ofFnLE fun idx : Fin (matBits u n k) => inp.getLsbD (j.val * matBits u n k + idx.val)

/-- Extract the base vector `v : BitVec (u * n * k)` from `inp`. -/
@[expose] def layerInpVec (u n k m : ℕ) (inp : BitVec (layerInputBits u n k m)) :
    BitVec (u * n * k) :=
  BitVec.ofFnLE fun idx : Fin (u * n * k) => inp.getLsbD ((m + 1) * matBits u n k + idx.val)

/-- Prefix matrix linear combination `M_0 + ∑_{j < t} x_j · X_j mod 2^k`. -/
@[expose] def layerMatCombPrefixBitVec (u n k m : ℕ) (inp : BitVec (layerInputBits u n k m))
    (x : BitVec m) : ∀ t : ℕ, t ≤ m → BitVec (matBits u n k)
  | 0, _ => layerInpMat u n k m ⟨0, Nat.succ_pos m⟩ inp
  | t + 1, ht =>
    let term := if x.getLsbD t then layerInpMat u n k m ⟨t + 1, by omega⟩ inp else 0#(matBits u n k)
    matAddBitVec u n k (layerMatCombPrefixBitVec u n k m inp x t (by omega)) term

/-- Mathematical specification of `layerActionSLP`: `(M_0 + ∑_{j < m} x_j · X_j) · v mod (X^n + 1, 2^k)`. -/
@[expose] def layerActionBitVec (u n k m : ℕ) (inp : BitVec (layerInputBits u n k m))
    (x : BitVec m) : BitVec (u * n * k) :=
  matVecBitVec u n k (layerMatCombPrefixBitVec u n k m inp x m le_rfl) (layerInpVec u n k m inp)

/-- Exact bit-level semantics of `ctrlCopySLP W`. -/
private lemma evalBoolSLP_ctrlCopySLP (W : ℕ) (v : BitVec (ctrlCopyWires W)) :
    let v' := evalBoolSLP (ctrlCopySLP W) v
    (∀ w : Fin (ctrlCopyWires W), w.val < 1 + W → v'.getLsbD w.val = v.getLsbD w.val) ∧
    (∀ idx : Fin W, v'.getLsbD (1 + W + idx.val) =
      (v.getLsbD (1 + W + idx.val) ^^ (v.getLsbD 0 && v.getLsbD (1 + idx.val)))) := by
  have hgen : ∀ (l : List (Fin W)), l.Nodup → ∀ (v : BitVec (ctrlCopyWires W)),
      let v' := evalBoolSLP (l.map fun idx =>
        BoolGate.andXor
          ⟨0, by unfold ctrlCopyWires; omega⟩
          ⟨1 + idx.val, by unfold ctrlCopyWires; omega⟩
          ⟨1 + W + idx.val, by unfold ctrlCopyWires; omega⟩
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)) v
      (∀ w : Fin (ctrlCopyWires W), w.val < 1 + W → v'.getLsbD w.val = v.getLsbD w.val) ∧
      (∀ idx : Fin W, v'.getLsbD (1 + W + idx.val) =
        if idx ∈ l then v.getLsbD (1 + W + idx.val) ^^ (v.getLsbD 0 && v.getLsbD (1 + idx.val))
        else v.getLsbD (1 + W + idx.val)) := by
    intro l
    induction l with
    | nil => intro _ v; exact ⟨fun _ _ => rfl, fun _ => by simp [evalBoolSLP]⟩
    | cons a rest ih =>
      intro hnd v
      rw [List.nodup_cons] at hnd
      let ga : BoolGate (ctrlCopyWires W) := BoolGate.andXor
        ⟨0, by unfold ctrlCopyWires; omega⟩
        ⟨1 + a.val, by unfold ctrlCopyWires; omega⟩
        ⟨1 + W + a.val, by unfold ctrlCopyWires; omega⟩
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
      have hga_lt : ∀ w : Fin (ctrlCopyWires W), w.val < 1 + W →
          (evalBoolGate ga v).getLsbD w.val = v.getLsbD w.val := fun w hw =>
        getLsbD_evalBoolGate_ne ga v w (by intro h; have hv := congrArg Fin.val h; dsimp only [ga] at hv; omega)
      have hih := ih hnd.2 (evalBoolGate ga v)
      dsimp only
      simp only [List.map_cons, evalBoolSLP]
      refine ⟨fun w hw => (hih.1 w hw).trans (hga_lt w hw), fun idx => ?_⟩
      rw [hih.2 idx]
      have h0 : (evalBoolGate ga v).getLsbD 0 = v.getLsbD 0 :=
        hga_lt ⟨0, by unfold ctrlCopyWires; omega⟩ (by dsimp only; omega)
      have h1 : (evalBoolGate ga v).getLsbD (1 + idx.val) = v.getLsbD (1 + idx.val) :=
        hga_lt ⟨1 + idx.val, by unfold ctrlCopyWires; omega⟩ (by dsimp only; omega)
      by_cases hia : idx = a
      · subst hia
        rw [ite_eq_right hnd.1, ite_eq_left (by simp : idx ∈ idx :: rest)]
        simp only [ga, evalBoolGate]
        split_ifs with hc
        · have hlt : 1 + W + idx.val < ctrlCopyWires W := by unfold ctrlCopyWires; omega
          rw [getLsbD_toggleBit v (1 + W + idx.val) (1 + W + idx.val) hlt hlt, ite_eq_left rfl, hc]; simp
        · simp [hc]
      · have hne : (evalBoolGate ga v).getLsbD (1 + W + idx.val) = v.getLsbD (1 + W + idx.val) :=
          getLsbD_evalBoolGate_ne ga v ⟨1 + W + idx.val, by unfold ctrlCopyWires; omega⟩ (by
            intro h; have hv := congrArg Fin.val h; dsimp only [ga] at hv; exact hia (Fin.ext (by omega)))
        have hiff : idx ∈ a :: rest ↔ idx ∈ rest := by simp [hia]
        by_cases hr : idx ∈ rest
        · rw [ite_eq_left hr, ite_eq_left (hiff.2 hr), hne, h0, h1]
        · rw [ite_eq_right hr, ite_eq_right (mt hiff.1 hr), hne]
  have h := hgen (List.finRange W) (List.nodup_finRange W) v
  refine ⟨h.1, fun idx => ?_⟩
  have h2 := h.2 idx
  rw [ite_eq_left (List.mem_finRange idx)] at h2
  exact h2

/-- Exact bit-level semantics of `matAddMod2pKSLP u n k`. -/
private lemma evalBoolSLP_matAddMod2pKSLP (u n k : ℕ) (hk : 1 ≤ k)
    (v : BitVec (matAddTotalWires u n k)) (A B : BitVec (matBits u n k))
    (hA : ∀ idx : Fin (matBits u n k), v.getLsbD idx.val = A.getLsbD idx.val)
    (hB : ∀ idx : Fin (matBits u n k), v.getLsbD (matBits u n k + idx.val) = B.getLsbD idx.val)
    (hZ : ∀ w : Fin (matAddTotalWires u n k), 2 * matBits u n k ≤ w.val → v.getLsbD w.val = false) :
    let v' := evalBoolSLP (matAddMod2pKSLP u n k) v
    (∀ w : Fin (matAddTotalWires u n k), w.val < 2 * matBits u n k → v'.getLsbD w.val = v.getLsbD w.val) ∧
    (∀ idx : Fin (matBits u n k),
      v'.getLsbD (2 * matBits u n k + idx.val) = (matAddBitVec u n k A B).getLsbD idx.val) := by
  have hmb : matBits u n k = (u * u) * (n * k) := by unfold matBits; ring
  have h2u : 2 * (u * u) * n * k = 2 * matBits u n k := by unfold matBits; ring
  have h3u : 3 * (u * u) * n * k = 3 * matBits u n k := by unfold matBits; ring
  have hpref : ∀ t (ht : t ≤ u * u),
      let vt := evalBoolSLP (matAddMod2pKPrefixSLP u n k t ht) v
      (∀ w : Fin (matAddTotalWires u n k), w.val < 2 * matBits u n k → vt.getLsbD w.val = v.getLsbD w.val) ∧
      (∀ e : Fin (u * u), e.val < t → ∀ j : Fin (n * k),
        let aE : BitVec (n * k) := BitVec.ofFnLE fun i : Fin (n * k) => A.getLsbD (e.val * (n * k) + i.val)
        let bE : BitVec (n * k) := BitVec.ofFnLE fun i : Fin (n * k) => B.getLsbD (e.val * (n * k) + i.val)
        vt.getLsbD (2 * matBits u n k + e.val * (n * k) + j.val) = (polyAddBitVec n k aE bE).getLsbD j.val) ∧
      (∀ e : Fin (u * u), t ≤ e.val → ∀ j : Fin (n * k),
        vt.getLsbD (2 * matBits u n k + e.val * (n * k) + j.val) = false) ∧
      (∀ e : Fin (u * u), t ≤ e.val → ∀ j : Fin (n * (k + 1)),
        vt.getLsbD (3 * matBits u n k + e.val * (n * (k + 1)) + j.val) = false) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ _ => rfl, fun _ he => by omega, fun e _ j => ?_, fun e _ j => ?_⟩
      · have hlt : 2 * matBits u n k + e.val * (n * k) + j.val < matAddTotalWires u n k := by
          unfold matAddTotalWires
          have hm : (e.val + 1) * (n * k) ≤ (u * u) * (n * k) := Nat.mul_le_mul_right (n * k) e.isLt
          have hm' : e.val * (n * k) + n * k = (e.val + 1) * (n * k) := by ring
          omega
        exact hZ ⟨_, hlt⟩ (by dsimp only; omega)
      · have hlt : 3 * matBits u n k + e.val * (n * (k + 1)) + j.val < matAddTotalWires u n k := by
          unfold matAddTotalWires
          have hm : (e.val + 1) * (n * (k + 1)) ≤ (u * u) * (n * (k + 1)) :=
            Nat.mul_le_mul_right (n * (k + 1)) e.isLt
          have hm' : e.val * (n * (k + 1)) + n * (k + 1) = (e.val + 1) * (n * (k + 1)) := by ring
          have hu : (u * u) * (n * (k + 1)) = (u * u) * n * (k + 1) := by ring
          omega
        exact hZ ⟨_, hlt⟩ (by dsimp only; omega)
    | succ s ih =>
      intro hs
      obtain ⟨ih_in, ih_done, ih_zC, ih_zCar⟩ := ih (by omega)
      let e0 : Fin (u * u) := ⟨s, hs⟩
      let vs := evalBoolSLP (matAddMod2pKPrefixSLP u n k s (by omega)) v
      have hstep : evalBoolSLP (matAddMod2pKPrefixSLP u n k (s + 1) hs) v =
          evalBoolSLP (mapBoolSLP (matAddEmbed u n k e0) (matAddEmbed_injective u n k e0) (polyAddMod2pKSLP n k)) vs := by
        simp only [matAddMod2pKPrefixSLP, evalBoolSLP_append]; rfl
      have hmap := evalBoolSLP_mapBoolSLP (matAddEmbed u n k e0) (matAddEmbed_injective u n k e0)
        (polyAddMod2pKSLP n k) vs
      let aE0 : BitVec (n * k) := BitVec.ofFnLE fun i : Fin (n * k) => A.getLsbD (e0.val * (n * k) + i.val)
      let bE0 : BitVec (n * k) := BitVec.ofFnLE fun i : Fin (n * k) => B.getLsbD (e0.val * (n * k) + i.val)
      have h2n : 2 * n * k = n * k + n * k := by ring
      have h3n : 3 * n * k = 2 * n * k + n * k := by ring
      have hpA : ∀ idx : Fin (n * k), (pullBits (matAddEmbed u n k e0) vs).getLsbD idx.val = aE0.getLsbD idx.val := by
        intro idx
        let q : Fin (polyAddTotalWires n k) := ⟨idx.val, by unfold polyAddTotalWires; omega⟩
        have hpb := getLsbD_pullBits (matAddEmbed u n k e0) vs q; dsimp only [q] at hpb; rw [hpb]
        unfold matAddEmbed; simp only [q, idx.isLt, ↓reduceDIte]
        have hm : (e0.val + 1) * (n * k) ≤ (u * u) * (n * k) := Nat.mul_le_mul_right (n * k) e0.isLt
        have hm' : e0.val * (n * k) + n * k = (e0.val + 1) * (n * k) := by ring
        have hlt1 : e0.val * (n * k) + idx.val < matBits u n k := by omega
        have hlt2 : e0.val * (n * k) + idx.val < matAddTotalWires u n k := by unfold matAddTotalWires; omega
        have hpres := ih_in ⟨_, hlt2⟩ (by dsimp only; omega); dsimp only at hpres
        rw [hpres, hA ⟨_, hlt1⟩]
        dsimp only [aE0]; rw [getLsbD_ofFnLE_l, dite_eq_left idx.isLt]
      have hpB : ∀ idx : Fin (n * k),
          (pullBits (matAddEmbed u n k e0) vs).getLsbD (n * k + idx.val) = bE0.getLsbD idx.val := by
        intro idx
        let q : Fin (polyAddTotalWires n k) := ⟨n * k + idx.val, by unfold polyAddTotalWires; omega⟩
        have hpb := getLsbD_pullBits (matAddEmbed u n k e0) vs q; dsimp only [q] at hpb; rw [hpb]
        unfold matAddEmbed; dsimp only [q]
        have hn1 : ¬n * k + idx.val < n * k := by omega
        have h2 : n * k + idx.val < 2 * n * k := by omega
        simp only [hn1, h2, ↓reduceDIte]
        have hsub : n * k + idx.val - n * k = idx.val := by omega
        rw [hsub]
        have hm : (e0.val + 1) * (n * k) ≤ (u * u) * (n * k) := Nat.mul_le_mul_right (n * k) e0.isLt
        have hm' : e0.val * (n * k) + n * k = (e0.val + 1) * (n * k) := by ring
        have hlt1 : e0.val * (n * k) + idx.val < matBits u n k := by omega
        have hlt2 : u * u * n * k + e0.val * (n * k) + idx.val < matAddTotalWires u n k := by
          unfold matAddTotalWires matBits at *; omega
        have hpres := ih_in ⟨_, hlt2⟩ (by unfold matBits at *; dsimp only; omega); dsimp only at hpres
        have heq : u * u * n * k + e0.val * (n * k) + idx.val = matBits u n k + (e0.val * (n * k) + idx.val) := by
          unfold matBits; omega
        rw [hpres, heq, hB ⟨_, hlt1⟩]
        dsimp only [bE0]; rw [getLsbD_ofFnLE_l, dite_eq_left idx.isLt]
      have hpZ : ∀ q : Fin (polyAddTotalWires n k), 2 * n * k ≤ q.val →
          (pullBits (matAddEmbed u n k e0) vs).getLsbD q.val = false := by
        intro q hq
        rw [getLsbD_pullBits]
        unfold matAddEmbed
        have hn1 : ¬q.val < n * k := by omega
        have hn2 : ¬q.val < 2 * n * k := by omega
        simp only [hn1, hn2, ↓reduceDIte]
        by_cases h3 : q.val < 3 * n * k
        · simp only [h3, ↓reduceDIte]
          have h := ih_zC e0 le_rfl ⟨q.val - 2 * n * k, by omega⟩
          rwa [h2u]
        · simp only [h3, ↓reduceDIte]
          have h := ih_zCar e0 le_rfl ⟨q.val - 3 * n * k, by unfold polyAddTotalWires at *; omega⟩
          rwa [h3u]
      obtain ⟨hadd_in, hadd_out⟩ := evalBoolSLP_polyAddMod2pKSLP n k hk
        (pullBits (matAddEmbed u n k e0) vs) aE0 bE0 hpA hpB hpZ
      dsimp only; rw [hstep]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro w hw
        by_cases himg : ∃ q : Fin (polyAddTotalWires n k), matAddEmbed u n k e0 q = w
        · rcases himg with ⟨q, rfl⟩
          have hbit := congrArg (fun bv : BitVec (polyAddTotalWires n k) => bv.getLsbD q.val) hmap.2
          rw [getLsbD_pullBits] at hbit; rw [hbit]
          have hq : q.val < 2 * n * k := by
            by_contra hge
            unfold matAddEmbed at hw
            have hn1 : ¬q.val < n * k := by omega
            have hn2 : ¬q.val < 2 * n * k := by omega
            simp only [hn1, hn2, ↓reduceDIte] at hw
            split_ifs at hw <;> (dsimp only at hw; omega)
          rw [hadd_in q hq, getLsbD_pullBits, ih_in _ hw]
        · rw [hmap.1 w (fun q hq => himg ⟨q, hq⟩), ih_in w hw]
      · intro e he j
        by_cases hes : e.val = s
        · have he_eq : e = e0 := Fin.ext hes; subst he_eq
          let q : Fin (polyAddTotalWires n k) := ⟨2 * n * k + j.val, by unfold polyAddTotalWires; omega⟩
          have hq : (matAddEmbed u n k e0 q).val = 2 * matBits u n k + e0.val * (n * k) + j.val := by
            unfold matAddEmbed; dsimp only [q]
            have hn1 : ¬2 * n * k + j.val < n * k := by omega
            have hn2 : ¬2 * n * k + j.val < 2 * n * k := by omega
            have h3 : 2 * n * k + j.val < 3 * n * k := by omega
            simp only [hn1, hn2, h3, ↓reduceDIte]; omega
          have hbit := congrArg (fun bv : BitVec (polyAddTotalWires n k) => bv.getLsbD q.val) hmap.2
          rw [getLsbD_pullBits, hq] at hbit; rw [hbit]
          exact hadd_out j
        · have hlt : 2 * matBits u n k + e.val * (n * k) + j.val < matAddTotalWires u n k := by
            unfold matAddTotalWires
            have hm : (e.val + 1) * (n * k) ≤ (u * u) * (n * k) := Nat.mul_le_mul_right (n * k) e.isLt
            have hm' : e.val * (n * k) + n * k = (e.val + 1) * (n * k) := by ring
            omega
          have hnot : ∀ q : Fin (polyAddTotalWires n k),
              matAddEmbed u n k e0 q ≠ ⟨2 * matBits u n k + e.val * (n * k) + j.val, hlt⟩ := by
            intro q heq; have hv := congrArg Fin.val heq; unfold matAddEmbed e0 at hv
            have hm1 : (e.val + 1) * (n * k) ≤ (u * u) * (n * k) := Nat.mul_le_mul_right (n * k) e.isLt
            have hm1' : e.val * (n * k) + n * k = (e.val + 1) * (n * k) := by ring
            have hm2 : (s + 1) * (n * k) ≤ (u * u) * (n * k) := Nat.mul_le_mul_right (n * k) hs
            have hm2' : s * (n * k) + n * k = (s + 1) * (n * k) := by ring
            have hu_eq : u * u * n * k = matBits u n k := rfl
            split_ifs at hv
            · dsimp only at hv; omega
            · dsimp only at hv; omega
            · dsimp only at hv
              have heq_mul : s * (n * k) + (q.val - 2 * n * k) = e.val * (n * k) + j.val := by omega
              have hnk : 0 < n * k := by omega
              have hdiv1 := congrArg (· / (n * k)) heq_mul
              rw [Nat.add_comm (s * (n * k)), Nat.add_mul_div_right _ _ hnk, Nat.div_eq_of_lt (by omega),
                Nat.zero_add, Nat.add_comm (e.val * (n * k)), Nat.add_mul_div_right _ _ hnk,
                Nat.div_eq_of_lt j.isLt, Nat.zero_add] at hdiv1
              exact hes hdiv1.symm
            · dsimp only at hv; omega
          have hpres := hmap.1 ⟨_, hlt⟩ hnot; dsimp only at hpres; rw [hpres]
          exact ih_done e (by omega) j
      · intro e he j
        have hlt : 2 * matBits u n k + e.val * (n * k) + j.val < matAddTotalWires u n k := by
          unfold matAddTotalWires
          have hm : (e.val + 1) * (n * k) ≤ (u * u) * (n * k) := Nat.mul_le_mul_right (n * k) e.isLt
          have hm' : e.val * (n * k) + n * k = (e.val + 1) * (n * k) := by ring
          omega
        have hnot : ∀ q : Fin (polyAddTotalWires n k),
            matAddEmbed u n k e0 q ≠ ⟨2 * matBits u n k + e.val * (n * k) + j.val, hlt⟩ := by
          intro q heq; have hv := congrArg Fin.val heq; unfold matAddEmbed e0 at hv
          have hm1 : (e.val + 1) * (n * k) ≤ (u * u) * (n * k) := Nat.mul_le_mul_right (n * k) e.isLt
          have hm1' : e.val * (n * k) + n * k = (e.val + 1) * (n * k) := by ring
          have hm2 : (s + 1) * (n * k) ≤ (u * u) * (n * k) := Nat.mul_le_mul_right (n * k) hs
          have hm2' : s * (n * k) + n * k = (s + 1) * (n * k) := by ring
          have hu_eq : u * u * n * k = matBits u n k := rfl
          split_ifs at hv
          · dsimp only at hv; omega
          · dsimp only at hv; omega
          · dsimp only at hv
            have heq_mul : s * (n * k) + (q.val - 2 * n * k) = e.val * (n * k) + j.val := by omega
            have hnk : 0 < n * k := by omega
            have hdiv1 := congrArg (· / (n * k)) heq_mul
            rw [Nat.add_comm (s * (n * k)), Nat.add_mul_div_right _ _ hnk, Nat.div_eq_of_lt (by omega),
              Nat.zero_add, Nat.add_comm (e.val * (n * k)), Nat.add_mul_div_right _ _ hnk,
              Nat.div_eq_of_lt j.isLt, Nat.zero_add] at hdiv1
            omega
          · dsimp only at hv; omega
        have hpres := hmap.1 ⟨_, hlt⟩ hnot; dsimp only at hpres; rw [hpres]
        exact ih_zC e (by omega) j
      · intro e he j
        have hlt : 3 * matBits u n k + e.val * (n * (k + 1)) + j.val < matAddTotalWires u n k := by
          unfold matAddTotalWires
          have hm : (e.val + 1) * (n * (k + 1)) ≤ (u * u) * (n * (k + 1)) :=
            Nat.mul_le_mul_right (n * (k + 1)) e.isLt
          have hm' : e.val * (n * (k + 1)) + n * (k + 1) = (e.val + 1) * (n * (k + 1)) := by ring
          have hu : (u * u) * (n * (k + 1)) = (u * u) * n * (k + 1) := by ring
          omega
        have hnot : ∀ q : Fin (polyAddTotalWires n k),
            matAddEmbed u n k e0 q ≠ ⟨3 * matBits u n k + e.val * (n * (k + 1)) + j.val, hlt⟩ := by
          intro q heq; have hv := congrArg Fin.val heq; unfold matAddEmbed e0 at hv
          have hm1 : (e.val + 1) * (n * (k + 1)) ≤ (u * u) * (n * (k + 1)) :=
            Nat.mul_le_mul_right (n * (k + 1)) e.isLt
          have hm1' : e.val * (n * (k + 1)) + n * (k + 1) = (e.val + 1) * (n * (k + 1)) := by ring
          have hm2 : (s + 1) * (n * k) ≤ (u * u) * (n * k) := Nat.mul_le_mul_right (n * k) hs
          have hm2' : s * (n * k) + n * k = (s + 1) * (n * k) := by ring
          have hu_eq : u * u * n * k = matBits u n k := rfl
          split_ifs at hv
          · dsimp only at hv; omega
          · dsimp only at hv; omega
          · dsimp only at hv; omega
          · dsimp only at hv
            have heq_mul : s * (n * (k + 1)) + (q.val - 3 * n * k) = e.val * (n * (k + 1)) + j.val := by omega
            have hnk1 : 0 < n * (k + 1) := by omega
            have hdiv1 := congrArg (· / (n * (k + 1))) heq_mul
            rw [Nat.add_comm (s * (n * (k + 1))), Nat.add_mul_div_right _ _ hnk1,
              Nat.div_eq_of_lt (by unfold polyAddTotalWires at *; omega), Nat.zero_add,
              Nat.add_comm (e.val * (n * (k + 1))), Nat.add_mul_div_right _ _ hnk1,
              Nat.div_eq_of_lt j.isLt, Nat.zero_add] at hdiv1
            omega
        have hpres := hmap.1 ⟨_, hlt⟩ hnot; dsimp only at hpres; rw [hpres]
        exact ih_zCar e (by omega) j
  obtain ⟨h1, h2, -, -⟩ := hpref (u * u) le_rfl
  refine ⟨h1, fun idx => ?_⟩
  have hnk : 0 < n * k := by
    have : 0 < matBits u n k := Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt
    unfold matBits at this
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at this
    · exact Nat.mul_pos hn (by omega)
  let e : Fin (u * u) := ⟨idx.val / (n * k), Nat.div_lt_of_lt_mul (by
    have hmul : matBits u n k = (n * k) * (u * u) := by unfold matBits; ring
    rw [← hmul]; exact idx.isLt)⟩
  let j : Fin (n * k) := ⟨idx.val % (n * k), Nat.mod_lt _ hnk⟩
  have hidx : 2 * matBits u n k + idx.val = 2 * matBits u n k + e.val * (n * k) + j.val := by
    have hd := Nat.div_add_mod idx.val (n * k)
    dsimp [e, j]; rw [Nat.mul_comm] at hd; omega
  unfold matAddMod2pKSLP
  rw [hidx, h2 e e.isLt j]
  unfold matAddBitVec
  rw [getLsbD_ofFnLE_l, dite_eq_left idx.isLt, dite_eq_left hnk]

/-- Extract `evalBoolSLP` action of `cleanMatVecSLP` from `circuitOperator_cleanMatVecOracle`. -/
private lemma evalBoolSLP_cleanMatVecSLP (u n k : ℕ) (hk : 1 ≤ k)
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

/-- Exact forward pass of `layerMatCombPrefixSLP`: leaves `inp, x, z, term, out_z, mvAnc` unchanged,
writes `layerMatCombPrefixBitVec u n k m inp x t ht` into `acc_M[t]`, and keeps `acc_M[s > t]` and
`carries[s ≥ t]` at `0`. -/
private lemma evalBoolSLP_layerMatCombPrefixSLP (u n k : ℕ) (hk : 1 ≤ k) (m : ℕ)
    (inp : BitVec (layerInputBits u n k m)) (x : BitVec m) (z : BitVec (u * n * k)) :
    ∀ t (ht : t ≤ m),
      let vt := evalBoolSLP (layerMatCombPrefixSLP u n k m t ht)
        (glue inp (glue x (glue z 0#(layerAncBits u n k m))))
      (∀ w : Fin (layerTotalQubits u n k m), w.val < layerAncBase u n k m →
        vt.getLsbD w.val = (glue inp (glue x (glue z 0#(layerAncBits u n k m)))).getLsbD w.val) ∧
      (∀ idx : Fin (matBits u n k), vt.getLsbD (layerAncBase u n k m + idx.val) = false) ∧
      (∀ idx : Fin (matBits u n k),
        vt.getLsbD (layerAccMBase u n k m t + idx.val) =
          (layerMatCombPrefixBitVec u n k m inp x t ht).getLsbD idx.val) ∧
      (∀ s : ℕ, t < s → s ≤ m → ∀ idx : Fin (matBits u n k),
        vt.getLsbD (layerAccMBase u n k m s + idx.val) = false) ∧
      (∀ s : Fin m, t ≤ s.val → ∀ idx : Fin ((u * u) * n * (k + 1)),
        vt.getLsbD (layerAncBase u n k m + matBits u n k + m * matBits u n k +
          s.val * ((u * u) * n * (k + 1)) + idx.val) = false) ∧
      (∀ p : ℕ, layerAncBase u n k m + matBits u n k + m * matBits u n k + m * (u * u) * n * (k + 1) ≤ p →
        p < layerTotalQubits u n k m → vt.getLsbD p = false) := by
  let x0 : BitVec (layerTotalQubits u n k m) := glue inp (glue x (glue z 0#(layerAncBits u n k m)))
  have hx0_anc : ∀ p, layerAncBase u n k m ≤ p → x0.getLsbD p = false := by
    intro p hp
    unfold x0 layerAncBase at *
    have h1 : ¬(p < layerInputBits u n k m) := by omega
    have h2 : ¬(p - layerInputBits u n k m < m) := by omega
    have h3 : ¬(p - layerInputBits u n k m - m < u * n * k) := by omega
    simp only [layerTotalQubits, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      h1, h2, h3, ↓reduceIte, BitVec.getLsbD_zero]
  have hx0_mat : ∀ (j : Fin (m + 1)) (idx : Fin (matBits u n k)),
      x0.getLsbD (j.val * matBits u n k + idx.val) = (layerInpMat u n k m j inp).getLsbD idx.val := by
    intro j idx
    have hm : (j.val + 1) * matBits u n k ≤ (m + 1) * matBits u n k :=
      Nat.mul_le_mul_right (matBits u n k) j.isLt
    have hm' : j.val * matBits u n k + matBits u n k = (j.val + 1) * matBits u n k := by ring
    have h1 : j.val * matBits u n k + idx.val < layerInputBits u n k m := by unfold layerInputBits; omega
    unfold x0 layerInpMat
    simp only [layerTotalQubits, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, ↓reduceIte,
      getLsbD_ofFnLE_l, idx.isLt, ↓reduceDIte]
  have hx0_x : ∀ (j : Fin m), x0.getLsbD (layerInputBits u n k m + j.val) = x.getLsbD j.val := by
    intro j
    have h1 : ¬(layerInputBits u n k m + j.val < layerInputBits u n k m) := by omega
    have h2 : layerInputBits u n k m + j.val - layerInputBits u n k m = j.val := by omega
    unfold x0
    simp only [layerTotalQubits, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1, h2, j.isLt, ↓reduceIte]
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun _ _ => rfl,
      fun idx => hx0_anc _ (by omega),
      fun idx => by
        have h0 : layerAccMBase u n k m 0 = 0 := rfl
        rw [h0, Nat.zero_add]
        have hm0 := hx0_mat ⟨0, Nat.succ_pos m⟩ idx
        simp only [Nat.zero_mul, Nat.zero_add] at hm0
        exact hm0,
      fun s hs _ idx => by
        unfold layerAccMBase; rw [ite_eq_right (by omega : s ≠ 0)]
        exact hx0_anc _ (by omega),
      fun _ _ idx => hx0_anc _ (by omega),
      fun p hp _ => hx0_anc p (by omega)⟩
  | succ s ih =>
    intro hs
    obtain ⟨ih_in, ih_term, ih_acc, ih_acc0, ih_car0, ih_tail⟩ := ih (by omega)
    let j : Fin m := ⟨s, hs⟩
    let vs := evalBoolSLP (layerMatCombPrefixSLP u n k m s (by omega)) x0
    let cp := mapBoolSLP (layerCtrlCopyEmbed u n k m j) (layerCtrlCopyEmbed_injective u n k m j)
      (ctrlCopySLP (matBits u n k))
    let add := mapBoolSLP (layerMatAddEmbed u n k m j) (layerMatAddEmbed_injective u n k m j)
      (matAddMod2pKSLP u n k)
    let v1 := evalBoolSLP cp vs
    let v2 := evalBoolSLP add v1
    let v3 := evalBoolSLP cp v2
    have hv3_eq : evalBoolSLP (layerMatCombPrefixSLP u n k m (s + 1) hs) x0 = v3 := by
      change evalBoolSLP (layerMatCombPrefixSLP u n k m s (by omega) ++ cp ++ add ++ cp) x0 = v3
      rw [evalBoolSLP_append, evalBoolSLP_append, evalBoolSLP_append]
    let accS := layerMatCombPrefixBitVec u n k m inp x s (by omega)
    let termBV := if x.getLsbD s then layerInpMat u n k m ⟨s + 1, by omega⟩ inp else 0#(matBits u n k)
    -- Step 1 (`v1 = evalBoolSLP cp vs`): `term` becomes `termBV`, everything else unchanged!
    have hm1 := evalBoolSLP_mapBoolSLP (layerCtrlCopyEmbed u n k m j) (layerCtrlCopyEmbed_injective u n k m j)
      (ctrlCopySLP (matBits u n k)) vs
    have hcp1 := evalBoolSLP_ctrlCopySLP (matBits u n k) (pullBits (layerCtrlCopyEmbed u n k m j) vs)
    have hpull1_0 : (pullBits (layerCtrlCopyEmbed u n k m j) vs).getLsbD 0 = x.getLsbD s := by
      have hpb := getLsbD_pullBits (layerCtrlCopyEmbed u n k m j) vs ⟨0, by unfold ctrlCopyWires; omega⟩
      dsimp only at hpb; rw [hpb]
      unfold layerCtrlCopyEmbed; simp only [↓reduceDIte]
      have hlt : layerInputBits u n k m + s < layerTotalQubits u n k m := by unfold layerTotalQubits; omega
      have hpres := ih_in ⟨_, hlt⟩ (by unfold layerAncBase; dsimp only; omega); dsimp only at hpres
      change vs.getLsbD (layerInputBits u n k m + s) = _
      rw [hpres]; exact hx0_x j
    have hpull1_src : ∀ idx : Fin (matBits u n k),
        (pullBits (layerCtrlCopyEmbed u n k m j) vs).getLsbD (1 + idx.val) =
          (layerInpMat u n k m ⟨s + 1, by omega⟩ inp).getLsbD idx.val := by
      intro idx
      let q : Fin (ctrlCopyWires (matBits u n k)) := ⟨1 + idx.val, by unfold ctrlCopyWires; omega⟩
      have hpb := getLsbD_pullBits (layerCtrlCopyEmbed u n k m j) vs q; dsimp only [q] at hpb; rw [hpb]
      unfold layerCtrlCopyEmbed; dsimp only [q]
      have hn1 : ¬1 + idx.val = 0 := by omega
      have h2 : 1 + idx.val < 1 + matBits u n k := by omega
      simp only [hn1, h2, ↓reduceDIte]
      have hsub : 1 + idx.val - 1 = idx.val := by omega
      rw [hsub]
      have hm : (s + 2) * matBits u n k ≤ (m + 1) * matBits u n k :=
        Nat.mul_le_mul_right (matBits u n k) (by omega)
      have hm' : (s + 1) * matBits u n k + matBits u n k = (s + 2) * matBits u n k := by ring
      have hlt : (s + 1) * matBits u n k + idx.val < layerTotalQubits u n k m := by
        unfold layerTotalQubits layerInputBits; omega
      have hltA : (s + 1) * matBits u n k + idx.val < layerAncBase u n k m := by
        unfold layerAncBase layerInputBits; omega
      have hpres := ih_in ⟨_, hlt⟩ hltA; dsimp only at hpres
      change vs.getLsbD ((s + 1) * matBits u n k + idx.val) = _
      rw [hpres]; exact hx0_mat ⟨s + 1, by omega⟩ idx
    have hv1_bit : ∀ w : Fin (layerTotalQubits u n k m),
        v1.getLsbD w.val =
          if layerAncBase u n k m ≤ w.val ∧ w.val < layerAncBase u n k m + matBits u n k then
            termBV.getLsbD (w.val - layerAncBase u n k m)
          else vs.getLsbD w.val := by
      intro w
      by_cases ht : layerAncBase u n k m ≤ w.val ∧ w.val < layerAncBase u n k m + matBits u n k
      · rw [ite_eq_left ht]
        let idx : Fin (matBits u n k) := ⟨w.val - layerAncBase u n k m, by omega⟩
        let q : Fin (ctrlCopyWires (matBits u n k)) := ⟨1 + matBits u n k + idx.val, by unfold ctrlCopyWires; omega⟩
        have hq : layerCtrlCopyEmbed u n k m j q = w := by
          apply Fin.ext; unfold layerCtrlCopyEmbed; dsimp only [q, idx]
          have hn1 : ¬1 + matBits u n k + (w.val - layerAncBase u n k m) = 0 := by omega
          have hn2 : ¬1 + matBits u n k + (w.val - layerAncBase u n k m) < 1 + matBits u n k := by omega
          simp only [hn1, hn2, ↓reduceDIte]; omega
        have hbit := congrArg (fun bv : BitVec (ctrlCopyWires (matBits u n k)) => bv.getLsbD q.val) hm1.2
        rw [getLsbD_pullBits, hq] at hbit; rw [hbit]
        have h2 := hcp1.2 idx
        dsimp only [q]
        rw [h2, hpull1_0, hpull1_src idx]
        have hpb := getLsbD_pullBits (layerCtrlCopyEmbed u n k m j) vs q
        rw [hq] at hpb; dsimp only [q] at hpb; rw [hpb]
        have htz := ih_term idx
        have hw_eq : layerAncBase u n k m + idx.val = w.val := by dsimp [idx]; omega
        rw [hw_eq] at htz; rw [htz, Bool.false_xor]
        unfold termBV; cases x.getLsbD s <;> simp [idx]
      · rw [ite_eq_right ht]
        by_cases himg : ∃ q : Fin (ctrlCopyWires (matBits u n k)), layerCtrlCopyEmbed u n k m j q = w
        · rcases himg with ⟨q, hq⟩
          have hbit := congrArg (fun bv : BitVec (ctrlCopyWires (matBits u n k)) => bv.getLsbD q.val) hm1.2
          rw [getLsbD_pullBits, hq] at hbit; rw [hbit]
          have hqlt : q.val < 1 + matBits u n k := by
            by_contra hge; apply ht
            have hv := congrArg Fin.val hq; unfold layerCtrlCopyEmbed at hv
            have hn1 : ¬q.val = 0 := by omega
            have hn2 : ¬q.val < 1 + matBits u n k := by omega
            simp only [hn1, hn2, ↓reduceDIte] at hv
            have hq2 : q.val < 1 + 2 * matBits u n k := q.isLt
            omega
          rw [hcp1.1 q hqlt, getLsbD_pullBits, hq]
        · exact hm1.1 w (fun q hq => himg ⟨q, hq⟩)
    -- Step 2 (`v2 = evalBoolSLP add v1`): `acc_M[s+1]` becomes `matAddBitVec u n k accS termBV`!
    have hm2 := evalBoolSLP_mapBoolSLP (layerMatAddEmbed u n k m j) (layerMatAddEmbed_injective u n k m j)
      (matAddMod2pKSLP u n k) v1
    have hadd_A : ∀ idx : Fin (matBits u n k),
        (pullBits (layerMatAddEmbed u n k m j) v1).getLsbD idx.val = accS.getLsbD idx.val := by
      intro idx
      let q : Fin (matAddTotalWires u n k) := ⟨idx.val, by
        unfold matAddTotalWires matBits at *
        have h3 : 3 * (u * u) * n * k = u * u * n * k + u * u * n * k + u * u * n * k := by ring
        omega⟩
      have hpb := getLsbD_pullBits (layerMatAddEmbed u n k m j) v1 q; dsimp only [q] at hpb
      rw [hpb, hv1_bit]
      have hnot : ¬(layerAncBase u n k m ≤ (layerMatAddEmbed u n k m j q).val ∧
          (layerMatAddEmbed u n k m j q).val < layerAncBase u n k m + matBits u n k) := by
        unfold layerMatAddEmbed layerAccMBase layerAncBase layerInputBits; simp only [q, idx.isLt, ↓reduceDIte]
        have hm0 : matBits u n k ≤ (m + 1) * matBits u n k := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
        split_ifs <;> omega
      rw [ite_eq_right hnot]
      unfold layerMatAddEmbed; simp only [q, idx.isLt, ↓reduceDIte]
      exact ih_acc idx
    have hadd_B : ∀ idx : Fin (matBits u n k),
        (pullBits (layerMatAddEmbed u n k m j) v1).getLsbD (matBits u n k + idx.val) = termBV.getLsbD idx.val := by
      intro idx
      let q : Fin (matAddTotalWires u n k) := ⟨matBits u n k + idx.val, by
        unfold matAddTotalWires matBits at *
        have h3 : 3 * (u * u) * n * k = u * u * n * k + u * u * n * k + u * u * n * k := by ring
        omega⟩
      have hpb := getLsbD_pullBits (layerMatAddEmbed u n k m j) v1 q; dsimp only [q] at hpb
      rw [hpb, hv1_bit]
      have hval : (layerMatAddEmbed u n k m j q).val = layerAncBase u n k m + idx.val := by
        unfold layerMatAddEmbed; dsimp only [q]
        have hn1 : ¬matBits u n k + idx.val < matBits u n k := by omega
        have h2 : matBits u n k + idx.val < 2 * matBits u n k := by omega
        simp only [hn1, h2, ↓reduceDIte]; omega
      rw [hval, ite_eq_left (by omega : layerAncBase u n k m ≤ layerAncBase u n k m + idx.val ∧
        layerAncBase u n k m + idx.val < layerAncBase u n k m + matBits u n k)]
      congr 1; omega
    have hadd_Z : ∀ q : Fin (matAddTotalWires u n k), 2 * matBits u n k ≤ q.val →
        (pullBits (layerMatAddEmbed u n k m j) v1).getLsbD q.val = false := by
      intro q hq
      rw [getLsbD_pullBits, hv1_bit]
      have hn1 : ¬q.val < matBits u n k := by omega
      have hn2 : ¬q.val < 2 * matBits u n k := by omega
      have hnot : ¬(layerAncBase u n k m ≤ (layerMatAddEmbed u n k m j q).val ∧
          (layerMatAddEmbed u n k m j q).val < layerAncBase u n k m + matBits u n k) := by
        unfold layerMatAddEmbed; simp only [hn1, hn2, ↓reduceDIte]; split_ifs <;> (dsimp only; omega)
      rw [ite_eq_right hnot]
      unfold layerMatAddEmbed; simp only [hn1, hn2, ↓reduceDIte]
      by_cases h3 : q.val < 3 * matBits u n k
      · simp only [h3, ↓reduceDIte]
        have h := ih_acc0 (s + 1) (by omega) hs ⟨q.val - 2 * matBits u n k, by omega⟩
        unfold layerAccMBase at h; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h
        exact h
      · simp only [h3, ↓reduceDIte]
        have h3u : 3 * (u * u) * n * k = 3 * matBits u n k := by unfold matBits; ring
        have hqlt : q.val - 3 * matBits u n k < (u * u) * n * (k + 1) := by
          unfold matAddTotalWires at *; omega
        exact ih_car0 j le_rfl ⟨q.val - 3 * matBits u n k, hqlt⟩
    obtain ⟨hadd_in, hadd_out⟩ := evalBoolSLP_matAddMod2pKSLP u n k hk
      (pullBits (layerMatAddEmbed u n k m j) v1) accS termBV hadd_A hadd_B hadd_Z
    have hv2_outside_add : ∀ w : Fin (layerTotalQubits u n k m),
        ¬(layerAncBase u n k m + matBits u n k + s * matBits u n k ≤ w.val ∧
          w.val < layerAncBase u n k m + matBits u n k + (s + 1) * matBits u n k) →
        ¬(layerAncBase u n k m + matBits u n k + m * matBits u n k + s * ((u * u) * n * (k + 1)) ≤ w.val ∧
          w.val < layerAncBase u n k m + matBits u n k + m * matBits u n k + (s + 1) * ((u * u) * n * (k + 1))) →
        v2.getLsbD w.val = v1.getLsbD w.val := by
      intro w hna hnc
      by_cases himg : ∃ q : Fin (matAddTotalWires u n k), layerMatAddEmbed u n k m j q = w
      · rcases himg with ⟨q, hq⟩
        have hbit := congrArg (fun bv : BitVec (matAddTotalWires u n k) => bv.getLsbD q.val) hm2.2
        rw [getLsbD_pullBits, hq] at hbit; rw [hbit]
        have hq_lt : q.val < 2 * matBits u n k := by
          by_contra hge
          have hv := congrArg Fin.val hq; unfold layerMatAddEmbed j at hv
          have hn1 : ¬q.val < matBits u n k := by omega
          have hn2 : ¬q.val < 2 * matBits u n k := by omega
          simp only [hn1, hn2, ↓reduceDIte] at hv
          have hm1' : s * matBits u n k + matBits u n k = (s + 1) * matBits u n k := by ring
          have hm2' : s * ((u * u) * n * (k + 1)) + (u * u) * n * (k + 1) =
              (s + 1) * ((u * u) * n * (k + 1)) := by ring
          have h3u : 3 * (u * u) * n * k = 3 * matBits u n k := by unfold matBits; ring
          by_cases h3 : q.val < 3 * matBits u n k
          · simp only [h3, ↓reduceDIte] at hv; exact hna ⟨by omega, by omega⟩
          · simp only [h3, ↓reduceDIte] at hv
            have hqlt : q.val < 3 * matBits u n k + (u * u) * n * (k + 1) := by
              unfold matAddTotalWires at *; omega
            exact hnc ⟨by omega, by omega⟩
        rw [hadd_in q hq_lt, getLsbD_pullBits, hq]
      · exact hm2.1 w (fun q hq => himg ⟨q, hq⟩)
    -- Step 3 (`v3 = evalBoolSLP cp v2`): uncomputes `term` back to `0`!
    have hm3 := evalBoolSLP_mapBoolSLP (layerCtrlCopyEmbed u n k m j) (layerCtrlCopyEmbed_injective u n k m j)
      (ctrlCopySLP (matBits u n k)) v2
    have hcp3 := evalBoolSLP_ctrlCopySLP (matBits u n k) (pullBits (layerCtrlCopyEmbed u n k m j) v2)
    have hcp_pres_v2 : ∀ q : Fin (ctrlCopyWires (matBits u n k)),
        v2.getLsbD (layerCtrlCopyEmbed u n k m j q).val = v1.getLsbD (layerCtrlCopyEmbed u n k m j q).val := by
      intro q
      apply hv2_outside_add
      · unfold layerCtrlCopyEmbed layerAncBase layerInputBits; dsimp only [j]
        have hm : (s + 2) * matBits u n k ≤ (m + 1) * matBits u n k :=
          Nat.mul_le_mul_right (matBits u n k) (by omega)
        have hm' : (s + 1) * matBits u n k + matBits u n k = (s + 2) * matBits u n k := by ring
        have hqlt : q.val < 1 + 2 * matBits u n k := q.isLt
        have hsm : s * matBits u n k + matBits u n k = (s + 1) * matBits u n k := by ring
        split_ifs <;> (dsimp only; omega)
      · unfold layerCtrlCopyEmbed layerAncBase layerInputBits; dsimp only [j]
        have hm : (s + 2) * matBits u n k ≤ (m + 1) * matBits u n k :=
          Nat.mul_le_mul_right (matBits u n k) (by omega)
        have hm' : (s + 1) * matBits u n k + matBits u n k = (s + 2) * matBits u n k := by ring
        have hqlt : q.val < 1 + 2 * matBits u n k := q.isLt
        split_ifs <;> (dsimp only; omega)
    have hv3_bit : ∀ w : Fin (layerTotalQubits u n k m),
        v3.getLsbD w.val =
          if layerAncBase u n k m ≤ w.val ∧ w.val < layerAncBase u n k m + matBits u n k then false
          else v2.getLsbD w.val := by
      intro w
      by_cases ht : layerAncBase u n k m ≤ w.val ∧ w.val < layerAncBase u n k m + matBits u n k
      · rw [ite_eq_left ht]
        let idx : Fin (matBits u n k) := ⟨w.val - layerAncBase u n k m, by omega⟩
        let q : Fin (ctrlCopyWires (matBits u n k)) := ⟨1 + matBits u n k + idx.val, by unfold ctrlCopyWires; omega⟩
        have hq : layerCtrlCopyEmbed u n k m j q = w := by
          apply Fin.ext; unfold layerCtrlCopyEmbed; dsimp only [q, idx]
          have hn1 : ¬1 + matBits u n k + (w.val - layerAncBase u n k m) = 0 := by omega
          have hn2 : ¬1 + matBits u n k + (w.val - layerAncBase u n k m) < 1 + matBits u n k := by omega
          simp only [hn1, hn2, ↓reduceDIte]; omega
        have hbit := congrArg (fun bv : BitVec (ctrlCopyWires (matBits u n k)) => bv.getLsbD q.val) hm3.2
        rw [getLsbD_pullBits, hq] at hbit; rw [hbit]
        have h2 := hcp3.2 idx
        dsimp only [q]; rw [h2]
        have hp_eq : ∀ q' : Fin (ctrlCopyWires (matBits u n k)),
            (pullBits (layerCtrlCopyEmbed u n k m j) v2).getLsbD q'.val =
              (pullBits (layerCtrlCopyEmbed u n k m j) v1).getLsbD q'.val := by
          intro q'; rw [getLsbD_pullBits, getLsbD_pullBits, hcp_pres_v2 q']
        have h0 : (pullBits (layerCtrlCopyEmbed u n k m j) v2).getLsbD 0 = x.getLsbD s := by
          rw [hp_eq ⟨0, by unfold ctrlCopyWires; omega⟩, getLsbD_pullBits, hv1_bit]
          have hnot : ¬(layerAncBase u n k m ≤ (layerCtrlCopyEmbed u n k m j ⟨0, by unfold ctrlCopyWires; omega⟩).val ∧
              (layerCtrlCopyEmbed u n k m j ⟨0, by unfold ctrlCopyWires; omega⟩).val < layerAncBase u n k m + matBits u n k) := by
            have h0v : (layerCtrlCopyEmbed u n k m j ⟨0, by unfold ctrlCopyWires; omega⟩).val =
                layerInputBits u n k m + s := rfl
            rw [h0v]; unfold layerAncBase; omega
          rw [ite_eq_right hnot, ← getLsbD_pullBits, hpull1_0]
        have h1 : (pullBits (layerCtrlCopyEmbed u n k m j) v2).getLsbD (1 + idx.val) =
            (layerInpMat u n k m ⟨s + 1, by omega⟩ inp).getLsbD idx.val := by
          let q1 : Fin (ctrlCopyWires (matBits u n k)) := ⟨1 + idx.val, by unfold ctrlCopyWires; omega⟩
          have he := hp_eq q1; dsimp only [q1] at he; rw [he]
          have hpb1 := getLsbD_pullBits (layerCtrlCopyEmbed u n k m j) v1 q1; dsimp only [q1] at hpb1
          rw [hpb1, hv1_bit]
          have hnot : ¬(layerAncBase u n k m ≤ (layerCtrlCopyEmbed u n k m j q1).val ∧
              (layerCtrlCopyEmbed u n k m j q1).val < layerAncBase u n k m + matBits u n k) := by
            unfold layerCtrlCopyEmbed layerAncBase layerInputBits; dsimp only [q1, j]
            have hm : (s + 2) * matBits u n k ≤ (m + 1) * matBits u n k :=
              Nat.mul_le_mul_right (matBits u n k) (by omega)
            have hm' : (s + 1) * matBits u n k + matBits u n k = (s + 2) * matBits u n k := by ring
            have hn1 : ¬1 + idx.val = 0 := by omega
            have h2' : 1 + idx.val < 1 + matBits u n k := by omega
            simp only [hn1, h2', ↓reduceDIte]; omega
          rw [ite_eq_right hnot]
          have hpb2 := getLsbD_pullBits (layerCtrlCopyEmbed u n k m j) vs q1; dsimp only [q1] at hpb2
          rw [← hpb2, hpull1_src idx]
        have ht_val : (pullBits (layerCtrlCopyEmbed u n k m j) v2).getLsbD (1 + matBits u n k + idx.val) =
            termBV.getLsbD idx.val := by
          have he := hp_eq q; dsimp only [q] at he; rw [he]
          have hpb1 := getLsbD_pullBits (layerCtrlCopyEmbed u n k m j) v1 q; dsimp only [q] at hpb1
          rw [hpb1, hq, hv1_bit w, ite_eq_left ht]
        rw [h0, h1, ht_val]
        unfold termBV; cases x.getLsbD s <;> simp
      · rw [ite_eq_right ht]
        by_cases himg : ∃ q : Fin (ctrlCopyWires (matBits u n k)), layerCtrlCopyEmbed u n k m j q = w
        · rcases himg with ⟨q, hq⟩
          have hbit := congrArg (fun bv : BitVec (ctrlCopyWires (matBits u n k)) => bv.getLsbD q.val) hm3.2
          rw [getLsbD_pullBits, hq] at hbit; rw [hbit]
          have hqlt : q.val < 1 + matBits u n k := by
            by_contra hge; apply ht
            have hv := congrArg Fin.val hq; unfold layerCtrlCopyEmbed at hv
            have hn1 : ¬q.val = 0 := by omega
            have hn2 : ¬q.val < 1 + matBits u n k := by omega
            simp only [hn1, hn2, ↓reduceDIte] at hv
            have hq2 : q.val < 1 + 2 * matBits u n k := q.isLt
            omega
          rw [hcp3.1 q hqlt, getLsbD_pullBits, hq]
        · exact hm3.1 w (fun q hq => himg ⟨q, hq⟩)
    -- Assemble all 6 postconditions for `v3`!
    dsimp only; rw [hv3_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [hv3_bit w, ite_eq_right (by omega), hv2_outside_add w (by omega) (by omega),
        hv1_bit w, ite_eq_right (by omega)]
      exact ih_in w hw
    · intro idx
      have hlt : layerAncBase u n k m + idx.val < layerTotalQubits u n k m := by
        unfold layerTotalQubits layerAncBase layerAncBits; omega
      have h := hv3_bit ⟨_, hlt⟩; dsimp only at h
      rw [h, ite_eq_left (by omega)]
    · intro idx
      unfold layerAccMBase; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hlt : layerAncBase u n k m + matBits u n k + s * matBits u n k + idx.val < layerTotalQubits u n k m := by
        unfold layerTotalQubits layerAncBase layerAncBits
        have hm : (s + 1) * matBits u n k ≤ m * matBits u n k := Nat.mul_le_mul_right (matBits u n k) hs
        have hm' : s * matBits u n k + matBits u n k = (s + 1) * matBits u n k := by ring
        omega
      have h := hv3_bit ⟨_, hlt⟩; dsimp only at h
      rw [h, ite_eq_right (by omega)]
      let q : Fin (matAddTotalWires u n k) := ⟨2 * matBits u n k + idx.val, by
        unfold matAddTotalWires matBits at *
        have h3 : 3 * (u * u) * n * k = 2 * (u * u * n * k) + u * u * n * k := by ring
        omega⟩
      have hq : (layerMatAddEmbed u n k m j q).val =
          layerAncBase u n k m + matBits u n k + s * matBits u n k + idx.val := by
        unfold layerMatAddEmbed; dsimp only [q, j]
        have hn1 : ¬2 * matBits u n k + idx.val < matBits u n k := by omega
        have hn2 : ¬2 * matBits u n k + idx.val < 2 * matBits u n k := by omega
        have h3 : 2 * matBits u n k + idx.val < 3 * matBits u n k := by omega
        simp only [hn1, hn2, h3, ↓reduceDIte]; omega
      have hbit := congrArg (fun bv : BitVec (matAddTotalWires u n k) => bv.getLsbD q.val) hm2.2
      rw [getLsbD_pullBits, hq] at hbit; rw [hbit]
      exact hadd_out idx
    · intro s' hs' hsm idx
      unfold layerAccMBase; rw [ite_eq_right (by omega : s' ≠ 0)]
      have hlt : layerAncBase u n k m + matBits u n k + (s' - 1) * matBits u n k + idx.val <
          layerTotalQubits u n k m := by
        unfold layerTotalQubits layerAncBase layerAncBits
        have hm : s' * matBits u n k ≤ m * matBits u n k := Nat.mul_le_mul_right (matBits u n k) hsm
        have hm' : (s' - 1) * matBits u n k + matBits u n k = s' * matBits u n k := by
          have : s' = (s' - 1) + 1 := by omega
          conv_rhs => rw [this]; ring
        omega
      have h := hv3_bit ⟨_, hlt⟩; dsimp only at h
      rw [h, ite_eq_right (by omega), hv2_outside_add ⟨_, hlt⟩]
      · rw [hv1_bit ⟨_, hlt⟩, ite_eq_right (by dsimp; omega)]
        have hprev := ih_acc0 s' (by omega) hsm idx
        unfold layerAccMBase at hprev; rw [ite_eq_right (by omega : s' ≠ 0)] at hprev
        exact hprev
      · dsimp only
        have hm : (s + 1) * matBits u n k ≤ (s' - 1) * matBits u n k :=
          Nat.mul_le_mul_right (matBits u n k) (by omega)
        omega
      · dsimp only
        have hm : s' * matBits u n k ≤ m * matBits u n k := Nat.mul_le_mul_right (matBits u n k) hsm
        have hm' : (s' - 1) * matBits u n k + matBits u n k = s' * matBits u n k := by
          have : s' = (s' - 1) + 1 := by omega
          conv_rhs => rw [this]; ring
        omega
    · intro s' hs' idx
      have hlt : layerAncBase u n k m + matBits u n k + m * matBits u n k +
          s'.val * ((u * u) * n * (k + 1)) + idx.val < layerTotalQubits u n k m := by
        unfold layerTotalQubits layerAncBase layerAncBits
        have hm : (s'.val + 1) * ((u * u) * n * (k + 1)) ≤ m * ((u * u) * n * (k + 1)) :=
          Nat.mul_le_mul_right ((u * u) * n * (k + 1)) s'.isLt
        have hm' : s'.val * ((u * u) * n * (k + 1)) + (u * u) * n * (k + 1) =
            (s'.val + 1) * ((u * u) * n * (k + 1)) := by ring
        have hassoc : m * ((u * u) * n * (k + 1)) = m * (u * u) * n * (k + 1) := by ring
        omega
      have h := hv3_bit ⟨_, hlt⟩; dsimp only at h
      rw [h, ite_eq_right (by omega), hv2_outside_add ⟨_, hlt⟩]
      · rw [hv1_bit ⟨_, hlt⟩, ite_eq_right (by dsimp; omega)]
        exact ih_car0 s' (by omega) idx
      · dsimp only
        have hm : (s + 1) * matBits u n k ≤ m * matBits u n k := Nat.mul_le_mul_right (matBits u n k) hs
        omega
      · dsimp only
        have hm : (s + 1) * ((u * u) * n * (k + 1)) ≤ s'.val * ((u * u) * n * (k + 1)) :=
          Nat.mul_le_mul_right ((u * u) * n * (k + 1)) hs'
        omega
    · intro p hp hplt
      have h := hv3_bit ⟨p, hplt⟩; dsimp only at h
      rw [h, ite_eq_right (by omega), hv2_outside_add ⟨p, hplt⟩]
      · rw [hv1_bit ⟨p, hplt⟩, ite_eq_right (by dsimp; omega)]
        exact ih_tail p hp hplt
      · dsimp only
        have hm : (s + 1) * matBits u n k ≤ m * matBits u n k := Nat.mul_le_mul_right (matBits u n k) hs
        omega
      · dsimp only
        have hm : (s + 1) * ((u * u) * n * (k + 1)) ≤ m * ((u * u) * n * (k + 1)) :=
          Nat.mul_le_mul_right ((u * u) * n * (k + 1)) hs
        have hassoc : m * ((u * u) * n * (k + 1)) = m * (u * u) * n * (k + 1) := by ring
        omega

/-- **`hcomp` for `layerActionSLP`**: writes `layerActionBitVec u n k m inp x`
(`(M_0 + ∑ x_j · X_j) · v mod (X^n + 1, 2^k)`) into `layerOutSrcWire u n k m`! -/
theorem layerActionSLP_hcomp (u n k : ℕ) (hk : 1 ≤ k) (m : ℕ)
    (inp : BitVec (layerInputBits u n k m)) (x : BitVec m) (z : BitVec (u * n * k))
    (idx : Fin (u * n * k)) :
    (evalBoolSLP (layerActionSLP u n k hk m)
      (glue inp (glue x (glue z 0#(layerAncBits u n k m))))).getLsbD
        (layerOutSrcWire u n k m idx).val =
    (layerActionBitVec u n k m inp x).getLsbD idx.val := by
  let x0 : BitVec (layerTotalQubits u n k m) := glue inp (glue x (glue z 0#(layerAncBits u n k m)))
  let vComb := evalBoolSLP (layerMatCombPrefixSLP u n k m m le_rfl) x0
  change (evalBoolSLP (layerMatCombPrefixSLP u n k m m le_rfl ++
    mapBoolSLP (layerMatVecEmbed u n k m) (layerMatVecEmbed_injective u n k m)
      (cleanMatVecSLP u n k hk)) x0).getLsbD (layerOutSrcWire u n k m idx).val = _
  rw [evalBoolSLP_append]
  have hcomb := evalBoolSLP_layerMatCombPrefixSLP u n k hk m inp x z m le_rfl
  have hmap := evalBoolSLP_mapBoolSLP (layerMatVecEmbed u n k m) (layerMatVecEmbed_injective u n k m)
    (cleanMatVecSLP u n k hk) vComb
  let M_comb : BitVec (u * u * n * k) := layerMatCombPrefixBitVec u n k m inp x m le_rfl
  let v_inp := layerInpVec u n k m inp
  have hpull : pullBits (layerMatVecEmbed u n k m) vComb =
      glue M_comb (glue v_inp (glue 0#(u * n * k) 0#(matVecAncWires u n k))) := by
    apply BitVec.eq_of_getLsbD_eq; intro p hp
    have hpb := getLsbD_pullBits (layerMatVecEmbed u n k m) vComb ⟨p, hp⟩
    dsimp only at hpb; rw [hpb]
    unfold layerMatVecEmbed; dsimp only
    have hmb : matBits u n k = u * u * n * k := rfl
    have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
    by_cases h1 : p < matBits u n k
    · simp only [h1, ↓reduceDIte]
      have h := hcomb.2.2.1 ⟨p, h1⟩
      dsimp only at h; rw [h]
      have h1' : p < u * u * n * k := h1
      simp only [matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append, h1', ↓reduceIte]
      rfl
    · by_cases h2 : p < matBits u n k + u * n * k
      · simp only [h1, h2, ↓reduceDIte]
        have hlt : (m + 1) * matBits u n k + (p - matBits u n k) < layerTotalQubits u n k m := by
          unfold layerTotalQubits layerInputBits; omega
        have hltA : (m + 1) * matBits u n k + (p - matBits u n k) < layerAncBase u n k m := by
          unfold layerAncBase layerInputBits; omega
        have hpres := hcomb.1 ⟨_, hlt⟩ hltA; dsimp only at hpres
        change vComb.getLsbD ((m + 1) * matBits u n k + (p - matBits u n k)) = _
        rw [hpres]
        have hp_in : (m + 1) * matBits u n k + (p - matBits u n k) < layerInputBits u n k m := by
          unfold layerInputBits; omega
        have hp2 : p - matBits u n k < u * n * k := by omega
        have h1' : ¬(p < u * u * n * k) := h1
        have hp2' : p - u * u * n * k < u * n * k := hp2
        simp only [layerTotalQubits, matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          hp_in, h1', hp2', ↓reduceIte, v_inp, layerInpVec, getLsbD_ofFnLE_l, hp2, ↓reduceDIte]
        rfl
      · by_cases h3 : p < matBits u n k + 2 * u * n * k
        · simp only [h1, h2, h3, ↓reduceDIte]
          have hlt : layerAncBase u n k m + matBits u n k + m * matBits u n k +
              m * (u * u) * n * (k + 1) + (p - (matBits u n k + u * n * k)) < layerTotalQubits u n k m := by
            unfold layerTotalQubits layerAncBase layerAncBits; omega
          rw [hcomb.2.2.2.2.2 _ (by omega) hlt]
          have h1' : ¬(p < u * u * n * k) := h1
          have hnp2 : ¬(p - u * u * n * k < u * n * k) := by omega
          have hp3 : p - u * u * n * k - u * n * k < u * n * k := by omega
          simp only [matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
            h1', hnp2, hp3, ↓reduceIte, BitVec.getLsbD_zero]
        · simp only [h1, h2, h3, ↓reduceDIte]
          have hlt : layerAncBase u n k m + matBits u n k + m * matBits u n k +
              m * (u * u) * n * (k + 1) + u * n * k + (p - (matBits u n k + 2 * u * n * k)) <
              layerTotalQubits u n k m := by
            unfold layerTotalQubits layerAncBase layerAncBits matVecTotalWires at *; omega
          rw [hcomb.2.2.2.2.2 _ (by omega) hlt]
          have h1' : ¬(p < u * u * n * k) := h1
          have hnp2 : ¬(p - u * u * n * k < u * n * k) := by omega
          have hnp3 : ¬(p - u * u * n * k - u * n * k < u * n * k) := by omega
          simp only [matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
            h1', hnp2, hnp3, ↓reduceIte, BitVec.getLsbD_zero]
  have hev : evalBoolSLP (cleanMatVecSLP u n k hk)
      (glue M_comb (glue v_inp (glue 0#(u * n * k) 0#(matVecAncWires u n k)))) =
      glue M_comb (glue v_inp (glue (matVecBitVec u n k M_comb v_inp) 0#(matVecAncWires u n k))) := by
    have h0 := evalBoolSLP_cleanMatVecSLP u n k hk M_comb v_inp 0#(u * n * k)
    rw [BitVec.zero_xor] at h0
    exact h0
  let q : Fin (matVecTotalWires u n k) := ⟨matBits u n k + u * n * k + idx.val, by
    unfold matVecTotalWires matBits; omega⟩
  have hq : layerMatVecEmbed u n k m q = layerOutSrcWire u n k m idx := by
    apply Fin.ext; unfold layerMatVecEmbed layerOutSrcWire; dsimp only [q]
    have h2u : 2 * u * n * k = u * n * k + u * n * k := by ring
    have hn1 : ¬matBits u n k + u * n * k + idx.val < matBits u n k := by omega
    have hn2 : ¬matBits u n k + u * n * k + idx.val < matBits u n k + u * n * k := by omega
    have h3 : matBits u n k + u * n * k + idx.val < matBits u n k + 2 * u * n * k := by omega
    simp only [hn1, hn2, h3, ↓reduceDIte]; omega
  have hbit := congrArg (fun bv : BitVec (matVecTotalWires u n k) => bv.getLsbD q.val) hmap.2
  rw [getLsbD_pullBits, hq, hpull, hev] at hbit; rw [hbit]
  have hmb : matBits u n k = u * u * n * k := rfl
  have hn1 : ¬q.val < u * u * n * k := by dsimp [q]; omega
  have hn2 : ¬q.val - u * u * n * k < u * n * k := by dsimp [q]; omega
  have hsub : q.val - u * u * n * k - u * n * k = idx.val := by dsimp [q]; omega
  simp only [matVecTotalWires, glue, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    hn1, hn2, hsub, idx.isLt, ↓reduceIte]
  rfl

/-- **Exact Born-Rule Rank-Extension Bound (`≥ 1/2`) for `layerHSPEpisodePlaced`**:
for ANY runtime input `inp : Fin (layerInputBits u n k m) → Crypto.Word` whose
`layerActionBitVec` `(M_0 + ∑ x_j · X_j) · v mod (X^n + 1, 2^k)` is `H`-periodic on `(ℤ/2ℤ)^m`,
and ANY proper subgroup `K ⊂ xorOrth H`, a single native `{H, X, CNOT, CCX}` episode of
`layerHSPEpisodePlaced u n k hk m` samples `y ∈ xorOrth H \ K` with Born-rule probability
**`≥ 1/2`**! -/
theorem val_layerHSPEpisode_outside_ge_half (u n k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hm : 0 < m)
    (inp : Fin (layerInputBits u n k m) → Crypto.Word)
    (w : Fin (layerTotalQubits u n k m) → Crypto.Word)
    {H K : Finset (BitVec m)} (hH : IsXorSubgroup H) (hK : IsXorSubgroup K)
    (hsub : K ⊆ xorOrth H) (hne : K ≠ xorOrth H)
    (hper : ∀ x₁ x₂ : BitVec m,
      layerActionBitVec u n k m (BitVec.ofFnLE fun i => decide (inp i ≠ 0)) x₁ =
      layerActionBitVec u n k m (BitVec.ofFnLE fun i => decide (inp i ≠ 0)) x₂ ↔ x₁ ^^^ x₂ ∈ H) :
    (1 / 2 : ℝ) ≤ Comp.val
      ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((compileLoadedPlacedEpisode (layerTotalQubits u n k m) (layerInputBits u n k m)
          (by unfold layerTotalQubits; omega) (by unfold layerTotalQubits; omega)
          (layerHSPEpisodePlaced u n k hk m)).den (inp, ()) (w, ())) []).map
        fun res => if extractHSPBits (layerInputBits u n k m) m (u * n * k) (layerAncBits u n k m) res.1.1 ∈
            xorOrth H \ K then (1 : ℝ) else 0)
      (Ket.zero 0) :=
  val_loadedBennettHSP_outside_ge_half (layerInputBits u n k m) m (u * n * k) (layerAncBits u n k m)
    hm (layerActionSLP u n k hk m) (layerOutSrcWire u n k m) (layerOutSrcWire_ge u n k m)
    (layerActionBitVec u n k m)
    (layerActionSLP_hpres u n k hk m)
    (layerActionSLP_hcomp u n k hk m)
    (layerActionSLP_hanc_indep u n k hk m)
    inp w hH hK hsub hne hper

end QL.MLKEMn256

end
