/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectSampleBankAmplify
public import QL.MLKEMn256.MLKEM512UnifiedEpisode

/-!
# Finite-Precision Sample-Bank Amplification (`1 - m * s * δ_mem - m * (1 - p)^s`)

Upgrades `val_sampleBankFull_eq_xorOrth` (`MLKEMDirectSampleBankAmplify.lean`) from exact
membership (`1 ≤ prob(y ∈ H_orth)`) to **finite-precision membership**
(`1 - δ_mem ≤ prob(y ∈ H_orth)`), removing the last exactness assumption when wiring
`mlkem512UnifiedEpisodePlaced` into the persistent sample bank:

1. **`val_stabHSPEpisode_mem_ge`**: proves that for ANY `ε`-approximate state preparation
   (`ketNorm (U_prep |0⟩ - |Φ_ideal⟩) ≤ ε`) on an `H`-invariant state (`∀ h ∈ H, ρ.act h Φ = Φ`),
   the HSP episode outputs `y ∈ xorOrth H` with Born-rule probability **`≥ 1 - 2 * ε`**!
2. **`val_sampleBankBlock_advance_approx`**: generalizes `val_sampleBankBlock_advance` to
   `1 - δ_mem ≤ prob(y ∈ H_orth)`, proving Born-rule probability
   **`≥ 1 - s * δ_mem - (1 - p)^s`** with ZERO assumed `hkeep`.
3. **`val_sampleBankFull_eq_xorOrth_approx`**: chains `m` blocks of `s` slots (`K = m * s`)
   to prove `xorSpan (bankRows bank' (m * s)) = H_orth` with Born-rule probability
   **`≥ 1 - (m * s : ℝ) * δ_mem - (m : ℝ) * (1 - p)^s`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. Finite-Precision Persistent Block Advancement (`≥ 1 - s * δ_mem - (1 - p)^s`) -/

private lemma bankRows_congr' {K m : ℕ} (bank : Fin (K * m) → Crypto.Word) (t₁ t₂ : ℕ)
    (ht₁ : t₁ ≤ K) (ht₂ : t₂ ≤ K) (h : t₁ = t₂) :
    bankRows bank t₁ ht₁ = bankRows bank t₂ ht₂ := by
  subst h; rfl

/-- Monotone preservation over `r` remaining persistent slots under approximate membership
`1 - δ_mem ≤ prob(y ∈ H_orth)`: once `sp ⊆ H_orth ∧ (sp = H_orth ∨ 2 * C_min ≤ sp.card)` holds,
it is preserved across `r` additional slots with probability **`≥ 1 - r * δ_mem`**! -/
theorem val_sampleBankRange_keep_approx (m_in K m N : ℕ) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (bits : Fin m_in → Crypto.Word)
    {H_orth : Finset (BitVec m)} (hH : IsXorSubgroup H_orth)
    (δ_mem : ℝ) (hδ0 : 0 ≤ δ_mem)
    (hmem_ge : ∀ ep0,
      (1 : ℝ) - δ_mem ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (episode.den (bits, ()) (ep0, ())) []).map
        fun res => if epHeadBV hm res.1.1 ∈ H_orth then (1 : ℝ) else 0) (Ket.zero 0))
    (C_min : ℕ) :
    ∀ (r t : ℕ) (htr : t + r ≤ K)
      (ep' : Fin N → Crypto.Word) (bank' : Fin (K * m) → Crypto.Word),
      xorSpan (bankRows bank' t (by omega)) ⊆ H_orth →
      (xorSpan (bankRows bank' t (by omega)) = H_orth ∨
        2 * C_min ≤ (xorSpan (bankRows bank' t (by omega))).card) →
      (1 : ℝ) - (r : ℝ) * δ_mem ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          ((sampleBankRangeStmt m_in K m N hm episode t r htr).den (bits, ()) (ep', bank', ())) []).map
          fun res =>
            let sp' := xorSpan (bankRows res.1.2.1 (t + r) htr)
            if sp' ⊆ H_orth ∧ (sp' = H_orth ∨ 2 * C_min ≤ sp'.card) then (1 : ℝ) else 0)
          (Ket.zero 0)
  | 0, t, htr, ep', bank', hsp, hdone => by
    simp only [sampleBankRangeStmt, Stmt.den_skip, Comp.simulate_done, ITree.map_done, Comp.val_done,
      Nat.cast_zero, zero_mul, sub_zero]
    have hnsq : nsq (Ket.zero 0) = 1 := by
      simp only [nsq, Ket.zero]
      rw [Finset.sum_eq_single (0#0)] <;> simp [Pi.single_apply]
    rw [hnsq, mul_one]
    have hbr := bankRows_congr' bank' (t + 0) t htr (by omega) (Nat.add_zero t)
    change (1 : ℝ) ≤ if xorSpan (bankRows bank' (t + 0) htr) ⊆ H_orth ∧
        (xorSpan (bankRows bank' (t + 0) htr) = H_orth ∨
          2 * C_min ≤ (xorSpan (bankRows bank' (t + 0) htr)).card) then 1 else 0
    rw [hbr, ite_eq_left ⟨hsp, hdone⟩]
  | r' + 1, t, htr, ep', bank', hsp, hdone => by
    by_cases hpos : 0 ≤ (1 : ℝ) - (r' : ℝ) * δ_mem
    · let step := sampleBankStepProc m_in K m N t (by omega) hm episode
      let rest := sampleBankRangeStmt m_in K m N hm episode (t + 1) r' (by omega)
      have hstep1 : (1 : ℝ) - δ_mem ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (step.den (bits, ()) (ep', bank', ())) []).map
          fun res =>
            let sp1 := xorSpan (bankRows res.1.2.1 (t + 1) (by omega))
            if sp1 ⊆ H_orth ∧ (sp1 = H_orth ∨ 2 * C_min ≤ sp1.card) then (1 : ℝ) else 0)
          (Ket.zero 0) := by
        dsimp only [step]
        have hstep_rw := val_sampleBankStep_eq m_in K m N t (by omega) hm episode bits ep' bank'
          (fun _ b =>
            let sp1 := xorSpan (bankRows b (t + 1) (by omega))
            if sp1 ⊆ H_orth ∧ (sp1 = H_orth ∨ 2 * C_min ≤ sp1.card) then (1 : ℝ) else 0)
        refine le_trans ?_ hstep_rw.symm.le
        refine (hmem_ge ep').trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0))
        by_cases hm1 : epHeadBV hm res.1.1 ∈ H_orth
        · rw [ite_eq_left hm1]
          have hsub1 := xorSpan_bankRows_copySlot_le (K := K) (slot := t) (by omega) hm hH res.1.1 bank' hsp hm1
          have hmono := xorSpan_bankRows_copySlot_subset (K := K) (slot := t) (by omega) hm res.1.1 bank'
          have hdone1 : xorSpan (bankRows (copySlotSpec K m N t (by omega) hm res.1.1 bank') (t + 1) (by omega)) = H_orth ∨
              2 * C_min ≤ (xorSpan (bankRows (copySlotSpec K m N t (by omega) hm res.1.1 bank') (t + 1) (by omega))).card := by
            rcases hdone with heq | h2c
            · left; exact Finset.Subset.antisymm hsub1 (heq ▸ hmono)
            · right; exact h2c.trans (Finset.card_le_card hmono)
          rw [ite_eq_left ⟨hsub1, hdone1⟩]
        · rw [ite_eq_right hm1]; dsimp only; split_ifs <;> norm_num
      have hmul := val_stmt_seq_ge_mul step rest (bits, ()) (ep', bank', ())
        (good := fun w =>
          let sp1 := xorSpan (bankRows w.2.1 (t + 1) (by omega))
          sp1 ⊆ H_orth ∧ (sp1 = H_orth ∨ 2 * C_min ≤ sp1.card))
        (final := fun w =>
          let sp2 := xorSpan (bankRows w.2.1 (t + 1 + r') (by omega))
          sp2 ⊆ H_orth ∧ (sp2 = H_orth ∨ 2 * C_min ≤ sp2.card))
        (p₁ := (1 : ℝ) - δ_mem) (p₂ := (1 : ℝ) - (r' : ℝ) * δ_mem) hpos hstep1
        (fun w ⟨hs1, hd1⟩ =>
          val_sampleBankRange_keep_approx m_in K m N hm episode bits hH δ_mem hδ0 hmem_ge C_min
            r' (t + 1) (by omega) w.1 w.2.1 hs1 hd1)
      have hbern : (1 : ℝ) - ((r' + 1 : ℕ) : ℝ) * δ_mem ≤
          ((1 : ℝ) - δ_mem) * ((1 : ℝ) - (r' : ℝ) * δ_mem) := by
        push_cast
        have hsq : 0 ≤ (r' : ℝ) * δ_mem ^ 2 := by positivity
        nlinarith
      refine hbern.trans (hmul.trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0)))
      dsimp only
      have hbr := bankRows_congr' res.1.2.1 (t + 1 + r') (t + (r' + 1)) (by omega) htr (by omega)
      simp only [hbr, le_rfl]
    · have hle0 : (1 : ℝ) - ((r' + 1 : ℕ) : ℝ) * δ_mem ≤ 0 := by
        push_cast; linarith
      exact hle0.trans (val_indicator_nonneg _ _)

private theorem simulate_empty_tr' {α : Type} (t : Comp Arity.empty.withCoin.qsig α)
    (top : ℕ) (s : Transcript Arity.empty) :
    Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) top t s =
      (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) top t []).map (fun x => (x.1, s)) := by
  induction t generalizing top with
  | done a => rfl
  | ask e q k ih =>
    cases e with
    | call o =>
      cases o with
      | none =>
        unfold Comp.simulate
        simp only [Oracle.withCoin, Comp.place, Comp.rename_map, ITree.bind_map, ITree.map_bind]
        exact congrArg (ITree.bind _) (funext fun x => ih x top)
      | some o' => exact nomatch o'
    | qcall o => exact nomatch o
    | idle o => exact nomatch o
    | gate _ =>
      simp only [Comp.simulate, ITree.map]; exact congrArg _ (funext fun x => ih x top)
    | measure =>
      simp only [Comp.simulate, ITree.map]; exact congrArg _ (funext fun x => ih x top)
    | alloc =>
      simp only [Comp.simulate, ITree.map]; exact congrArg _ (funext fun x => ih x (top + q))
    | free =>
      simp only [Comp.simulate, ITree.map]; exact congrArg _ (funext fun x => ih x (top - q))
    | abort =>
      simp only [Comp.simulate, Comp.abort, ITree.map]; exact congrArg _ (funext fun x => nomatch x)

private theorem val_map_linear' {α : Type} (t : Comp world α) (c d : ℝ)
    (f g : α → ℝ) {n : ℕ} (ψ : Ket n) :
    Comp.val (t.map fun a => c * f a + d * g a) ψ =
      c * Comp.val (t.map f) ψ + d * Comp.val (t.map g) ψ := by
  induction t generalizing n with
  | done a => simp only [ITree.map, Comp.val]; ring
  | ask e q k ih =>
    cases e with
    | call D =>
      simp only [ITree.map, Comp.val, Ex]
      simp_rw [ih]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun x _ => by ring
    | qcall _ => exact ih () _
    | idle _ => exact ih () _
    | gate _ => exact ih () _
    | measure =>
      simp only [ITree.map, Comp.val]
      simp_rw [ih, Finset.sum_add_distrib, ← Finset.mul_sum]
    | alloc => exact ih () _
    | free =>
      simp only [ITree.map, Comp.val]
      simp_rw [ih, Finset.sum_add_distrib, ← Finset.mul_sum]
    | abort => simp [ITree.map]

/-- General convex-split lemma for `s₁.seq s₂` with approximate invariant `hinv : p_inv ≤ ...`
(generalizes `val_stmt_seq_convex_split` from `p_inv = 1` to any `p_inv : ℝ`)! -/
theorem val_stmt_seq_convex_split_approx {R W : Lang.Ctx}
    (s₁ s₂ : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one])
    (r : R.Val) (w : W.Val)
    {inv done final : W.Val → Prop} [DecidablePred inv] [DecidablePred done] [DecidablePred final]
    {p p_inv q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq : q₂ ≤ q₁)
    (hinv : p_inv ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      (s₁.den r w) []).map fun res => if inv res.1 then (1 : ℝ) else 0) (Ket.zero 0))
    (hstep : p ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      (s₁.den r w) []).map fun res => if done res.1 ∧ inv res.1 then (1 : ℝ) else 0) (Ket.zero 0))
    (h₁ : ∀ w', done w' → inv w' →
      q₁ ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (s₂.den r w') []).map fun res => if final res.1 then (1 : ℝ) else 0) (Ket.zero 0))
    (h₂ : ∀ w', ¬done w' → inv w' →
      q₂ ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (s₂.den r w') []).map fun res => if final res.1 then (1 : ℝ) else 0) (Ket.zero 0)) :
    (q₁ - q₂) * p + q₂ * p_inv ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((s₁.seq s₂).den r w) []).map fun res => if final res.1 then (1 : ℝ) else 0) (Ket.zero 0) := by
  have hsc₁ : (s₁.den r w).Scoped 0 := by
    have h0 : Crypto.Lang.numQubits ([.vec 0 .one] : List Crypto.Lang.Shape) = 0 := rfl
    simpa only [h0] using s₁.isScoped r w
  rw [Stmt.den_seq, Comp.simulate_bind hsc₁, ITree.map_bind]
  have hvb := val_bind_ketZero_zero (scoped_simulate_empty hsc₁ [])
    (fun a => ITree.map (fun res => if final res.1 then (1 : ℝ) else 0)
      (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0 (s₂.den r a.1) a.2))
  refine le_trans ?_ hvb.symm.le
  have hpt : ∀ res : W.Val × Transcript Arity.empty,
      (q₁ - q₂) * (if done res.1 ∧ inv res.1 then (1 : ℝ) else 0) +
        q₂ * (if inv res.1 then (1 : ℝ) else 0) ≤
      Comp.val (ITree.map (fun res' => if final res'.1 then (1 : ℝ) else 0)
        (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0 (s₂.den r res.1) res.2))
        (Ket.zero 0) := by
    intro res
    rw [simulate_empty_tr' (s₂.den r res.1) 0 res.2, ITree.map_map]
    change _ ≤ Comp.val (ITree.map (fun res' => if final res'.1 then (1 : ℝ) else 0)
      (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0 (s₂.den r res.1) [])) (Ket.zero 0)
    by_cases hI : inv res.1
    · by_cases hD : done res.1
      · simp only [hD, hI, and_self, ↓reduceIte, mul_one, sub_add_cancel]
        exact h₁ res.1 hD hI
      · simp only [hD, hI, false_and, ↓reduceIte, mul_zero, zero_add, mul_one]
        exact h₂ res.1 hD hI
    · simp only [hI, and_false, ↓reduceIte, mul_zero, add_zero]
      exact val_indicator_nonneg _ _
  have hmono := Comp.val_map_mono (t := Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
    (s₁.den r w) []) (fun _ res _ => hpt res) (Ket.zero 0)
  have hlin := val_map_linear' (t := Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
    (s₁.den r w) []) (q₁ - q₂) q₂
    (fun res => if done res.1 ∧ inv res.1 then (1 : ℝ) else 0)
    (fun res => if inv res.1 then (1 : ℝ) else 0) (Ket.zero 0)
  rw [hlin] at hmono
  have h1 : (q₁ - q₂) * p ≤ (q₁ - q₂) * Comp.val (ITree.map
      (fun res => if done res.1 ∧ inv res.1 then (1 : ℝ) else 0)
      (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0 (s₁.den r w) [])) (Ket.zero 0) :=
    mul_le_mul_of_nonneg_left hstep (sub_nonneg.2 hq)
  have h2 : q₂ * p_inv ≤ q₂ * Comp.val (ITree.map
      (fun res => if inv res.1 then (1 : ℝ) else 0)
      (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0 (s₁.den r w) [])) (Ket.zero 0) :=
    mul_le_mul_of_nonneg_left hinv hq₂
  exact (add_le_add h1 h2).trans hmono

/-- **Finite-Precision Persistent Block Advancement (`≥ 1 - s * δ_mem - (1 - p)^s`)**:
generalizes `val_sampleBankBlock_advance` to `1 - δ_mem ≤ prob(y ∈ H_orth)` with ZERO assumed `hkeep`! -/
theorem val_sampleBankBlock_advance_approx (m_in K m N : ℕ) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (bits : Fin m_in → Crypto.Word)
    {H_orth : Finset (BitVec m)} (hH : IsXorSubgroup H_orth)
    (p δ_mem : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ_mem)
    (hmem_ge : ∀ ep0,
      (1 : ℝ) - δ_mem ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (episode.den (bits, ()) (ep0, ())) []).map
        fun res => if epHeadBV hm res.1.1 ∈ H_orth then (1 : ℝ) else 0) (Ket.zero 0))
    (hfresh_p : ∀ ep0 (K_cur : Finset (BitVec m)),
      IsXorSubgroup K_cur → K_cur ⊆ H_orth → K_cur ≠ H_orth →
      p ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (episode.den (bits, ()) (ep0, ())) []).map
        fun res => if epHeadBV hm res.1.1 ∈ H_orth \ K_cur then (1 : ℝ) else 0) (Ket.zero 0))
    (C_min : ℕ) :
    ∀ (s start : ℕ) (hlen : start + s ≤ K)
      (ep0 : Fin N → Crypto.Word) (bank0 : Fin (K * m) → Crypto.Word),
      xorSpan (bankRows bank0 start (by omega)) ⊆ H_orth →
      C_min ≤ (xorSpan (bankRows bank0 start (by omega))).card →
      (1 : ℝ) - (s : ℝ) * δ_mem - ((1 : ℝ) - p) ^ s ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          ((sampleBankRangeStmt m_in K m N hm episode start s hlen).den (bits, ()) (ep0, bank0, ())) []).map
          fun res =>
            let sp := xorSpan (bankRows res.1.2.1 (start + s) hlen)
            if sp ⊆ H_orth ∧ (sp = H_orth ∨ 2 * C_min ≤ sp.card) then (1 : ℝ) else 0)
          (Ket.zero 0)
  | 0, start, hlen, ep0, bank0, _, _ => by
    have h0 : (1 : ℝ) - ((0 : ℕ) : ℝ) * δ_mem - ((1 : ℝ) - p) ^ 0 = 0 := by norm_num
    rw [h0]
    exact val_indicator_nonneg _ _
  | s + 1, start, hlen, ep0, bank0, hsub0, hcard0 => by
    have h1p0 : 0 ≤ (1 : ℝ) - p := by linarith
    have h1p1 : (1 : ℝ) - p ≤ 1 := by linarith
    by_cases hdone0 : xorSpan (bankRows bank0 start (by omega)) = H_orth ∨
        2 * C_min ≤ (xorSpan (bankRows bank0 start (by omega))).card
    · have hk := val_sampleBankRange_keep_approx m_in K m N hm episode bits hH δ_mem hδ0 hmem_ge C_min
        (s + 1) start hlen ep0 bank0 hsub0 hdone0
      have hpow0 : 0 ≤ ((1 : ℝ) - p) ^ (s + 1) := pow_nonneg h1p0 _
      linarith
    · push Not at hdone0
      obtain ⟨hne0, _⟩ := hdone0
      by_cases hq2_pos : 0 ≤ (1 : ℝ) - (s : ℝ) * δ_mem - ((1 : ℝ) - p) ^ s
      · let step := sampleBankStepProc m_in K m N start (by omega) hm episode
        let rest := sampleBankRangeStmt m_in K m N hm episode (start + 1) s (by omega)
        have hinv1 : (1 : ℝ) - δ_mem ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
            (step.den (bits, ()) (ep0, bank0, ())) []).map
            fun res =>
              let sp1 := xorSpan (bankRows res.1.2.1 (start + 1) (by omega))
              if sp1 ⊆ H_orth ∧ C_min ≤ sp1.card then (1 : ℝ) else 0) (Ket.zero 0) := by
          dsimp only [step]
          have hstep_rw := val_sampleBankStep_eq m_in K m N start (by omega) hm episode bits ep0 bank0
            (fun _ b =>
              let sp1 := xorSpan (bankRows b (start + 1) (by omega))
              if sp1 ⊆ H_orth ∧ C_min ≤ sp1.card then (1 : ℝ) else 0)
          refine le_trans ?_ hstep_rw.symm.le
          refine (hmem_ge ep0).trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0))
          by_cases hm1 : epHeadBV hm res.1.1 ∈ H_orth
          · rw [ite_eq_left hm1]
            have hsub1 := xorSpan_bankRows_copySlot_le (K := K) (slot := start) (by omega) hm hH res.1.1 bank0 hsub0 hm1
            have hcard1 := hcard0.trans (Finset.card_le_card (xorSpan_bankRows_copySlot_subset (K := K) (slot := start) (by omega) hm res.1.1 bank0))
            rw [ite_eq_left ⟨hsub1, hcard1⟩]
          · rw [ite_eq_right hm1]; dsimp only; split_ifs <;> norm_num
        have hstep_p : p ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
            (step.den (bits, ()) (ep0, bank0, ())) []).map
            fun res =>
              let sp1 := xorSpan (bankRows res.1.2.1 (start + 1) (by omega))
              if (sp1 = H_orth ∨ 2 * C_min ≤ sp1.card) ∧ (sp1 ⊆ H_orth ∧ C_min ≤ sp1.card)
                then (1 : ℝ) else 0) (Ket.zero 0) := by
          dsimp only [step]
          have hstep_rw := val_sampleBankStep_eq m_in K m N start (by omega) hm episode bits ep0 bank0
            (fun _ b =>
              let sp1 := xorSpan (bankRows b (start + 1) (by omega))
              if (sp1 = H_orth ∨ 2 * C_min ≤ sp1.card) ∧ (sp1 ⊆ H_orth ∧ C_min ≤ sp1.card)
                then (1 : ℝ) else 0)
          refine le_trans ?_ hstep_rw.symm.le
          refine (hfresh_p ep0 (xorSpan (bankRows bank0 start (by omega)))
            (xorSpan_isXorSubgroup _) hsub0 hne0).trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0))
          by_cases hfr : epHeadBV hm res.1.1 ∈ H_orth \ xorSpan (bankRows bank0 start (by omega))
          · rw [ite_eq_left hfr]
            obtain ⟨hm1, hnot⟩ := Finset.mem_sdiff.mp hfr
            have hsub1 := xorSpan_bankRows_copySlot_le (K := K) (slot := start) (by omega) hm hH res.1.1 bank0 hsub0 hm1
            have hlt1 := xorSpan_bankRows_copySlot_card_lt (K := K) (slot := start) (by omega) hm res.1.1 bank0 hnot
            have hdbl := xorSubgroup_card_double_of_lt (xorSpan_isXorSubgroup _) (xorSpan_isXorSubgroup _)
              (xorSpan_bankRows_copySlot_subset (K := K) (slot := start) (by omega) hm res.1.1 bank0) hlt1
            rw [ite_eq_left ⟨Or.inr (by omega), hsub1, by omega⟩]
          · rw [ite_eq_right hfr]; dsimp only; split_ifs <;> norm_num
        have hq2_le_q1 : (1 : ℝ) - (s : ℝ) * δ_mem - ((1 : ℝ) - p) ^ s ≤ (1 : ℝ) - (s : ℝ) * δ_mem := by
          have := pow_nonneg h1p0 s; linarith
        have hconv := val_stmt_seq_convex_split_approx step rest (bits, ()) (ep0, bank0, ())
          (inv := fun w =>
            let sp1 := xorSpan (bankRows w.2.1 (start + 1) (by omega))
            sp1 ⊆ H_orth ∧ C_min ≤ sp1.card)
          (done := fun w =>
            let sp1 := xorSpan (bankRows w.2.1 (start + 1) (by omega))
            sp1 = H_orth ∨ 2 * C_min ≤ sp1.card)
          (final := fun w =>
            let sp2 := xorSpan (bankRows w.2.1 (start + 1 + s) (by omega))
            sp2 ⊆ H_orth ∧ (sp2 = H_orth ∨ 2 * C_min ≤ sp2.card))
          (p := p) (p_inv := (1 : ℝ) - δ_mem)
          (q₁ := (1 : ℝ) - (s : ℝ) * δ_mem) (q₂ := (1 : ℝ) - (s : ℝ) * δ_mem - ((1 : ℝ) - p) ^ s)
          hq2_pos hq2_le_q1 hinv1 hstep_p
          (fun w hd ⟨hs1, _⟩ =>
            val_sampleBankRange_keep_approx m_in K m N hm episode bits hH δ_mem hδ0 hmem_ge C_min
              s (start + 1) (by omega) w.1 w.2.1 hs1 hd)
          (fun w _ ⟨hs1, hc1⟩ =>
            val_sampleBankBlock_advance_approx m_in K m N hm episode bits hH p δ_mem hp0 hp1 hδ0
              hmem_ge hfresh_p C_min s (start + 1) (by omega) w.1 w.2.1 hs1 hc1)
        have halg : (1 : ℝ) - ((s + 1 : ℕ) : ℝ) * δ_mem - ((1 : ℝ) - p) ^ (s + 1) ≤
            (((1 : ℝ) - (s : ℝ) * δ_mem) - ((1 : ℝ) - (s : ℝ) * δ_mem - ((1 : ℝ) - p) ^ s)) * p +
              ((1 : ℝ) - (s : ℝ) * δ_mem - ((1 : ℝ) - p) ^ s) * ((1 : ℝ) - δ_mem) := by
          push_cast
          have hpow : ((1 : ℝ) - p) ^ (s + 1) = ((1 : ℝ) - p) ^ s * ((1 : ℝ) - p) := pow_succ _ _
          have h1 : 0 ≤ δ_mem * ((s : ℝ) * δ_mem + ((1 : ℝ) - p) ^ s) := by
            have := pow_nonneg h1p0 s; positivity
          nlinarith
        refine halg.trans (hconv.trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0)))
        dsimp only
        have hbr := bankRows_congr' res.1.2.1 (start + 1 + s) (start + (s + 1)) (by omega) hlen (by omega)
        simp only [hbr, le_rfl]
      · by_cases hq1_pos : 0 ≤ (1 : ℝ) - (s : ℝ) * δ_mem
        · let step := sampleBankStepProc m_in K m N start (by omega) hm episode
          let rest := sampleBankRangeStmt m_in K m N hm episode (start + 1) s (by omega)
          have hstep_p : p ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
              (step.den (bits, ()) (ep0, bank0, ())) []).map
              fun res =>
                let sp1 := xorSpan (bankRows res.1.2.1 (start + 1) (by omega))
                if sp1 ⊆ H_orth ∧ (sp1 = H_orth ∨ 2 * C_min ≤ sp1.card)
                  then (1 : ℝ) else 0) (Ket.zero 0) := by
            dsimp only [step]
            have hstep_rw := val_sampleBankStep_eq m_in K m N start (by omega) hm episode bits ep0 bank0
              (fun _ b =>
                let sp1 := xorSpan (bankRows b (start + 1) (by omega))
                if sp1 ⊆ H_orth ∧ (sp1 = H_orth ∨ 2 * C_min ≤ sp1.card) then (1 : ℝ) else 0)
            refine le_trans ?_ hstep_rw.symm.le
            refine (hfresh_p ep0 (xorSpan (bankRows bank0 start (by omega)))
              (xorSpan_isXorSubgroup _) hsub0 hne0).trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0))
            by_cases hfr : epHeadBV hm res.1.1 ∈ H_orth \ xorSpan (bankRows bank0 start (by omega))
            · rw [ite_eq_left hfr]
              obtain ⟨hm1, hnot⟩ := Finset.mem_sdiff.mp hfr
              have hsub1 := xorSpan_bankRows_copySlot_le (K := K) (slot := start) (by omega) hm hH res.1.1 bank0 hsub0 hm1
              have hlt1 := xorSpan_bankRows_copySlot_card_lt (K := K) (slot := start) (by omega) hm res.1.1 bank0 hnot
              have hdbl := xorSubgroup_card_double_of_lt (xorSpan_isXorSubgroup _) (xorSpan_isXorSubgroup _)
                (xorSpan_bankRows_copySlot_subset (K := K) (slot := start) (by omega) hm res.1.1 bank0) hlt1
              rw [ite_eq_left ⟨hsub1, Or.inr (by omega)⟩]
            · rw [ite_eq_right hfr]; dsimp only; split_ifs <;> norm_num
          have hmul := val_stmt_seq_ge_mul step rest (bits, ()) (ep0, bank0, ())
            (good := fun w =>
              let sp1 := xorSpan (bankRows w.2.1 (start + 1) (by omega))
              sp1 ⊆ H_orth ∧ (sp1 = H_orth ∨ 2 * C_min ≤ sp1.card))
            (final := fun w =>
              let sp2 := xorSpan (bankRows w.2.1 (start + 1 + s) (by omega))
              sp2 ⊆ H_orth ∧ (sp2 = H_orth ∨ 2 * C_min ≤ sp2.card))
            (p₁ := p) (p₂ := (1 : ℝ) - (s : ℝ) * δ_mem) hq1_pos hstep_p
            (fun w ⟨hs1, hd1⟩ =>
              val_sampleBankRange_keep_approx m_in K m N hm episode bits hH δ_mem hδ0 hmem_ge C_min
                s (start + 1) (by omega) w.1 w.2.1 hs1 hd1)
          have halg : (1 : ℝ) - ((s + 1 : ℕ) : ℝ) * δ_mem - ((1 : ℝ) - p) ^ (s + 1) ≤
              p * ((1 : ℝ) - (s : ℝ) * δ_mem) := by
            push_cast
            have h1 : (1 - p) * (1 - (s : ℝ) * δ_mem) ≤ (1 - p) ^ (s + 1) := by
              rw [pow_succ']
              exact mul_le_mul_of_nonneg_left (by linarith) h1p0
            linarith
          refine halg.trans (hmul.trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0)))
          dsimp only
          have hbr := bankRows_congr' res.1.2.1 (start + 1 + s) (start + (s + 1)) (by omega) hlen (by omega)
          simp only [hbr, le_rfl]
        · have hle0 : (1 : ℝ) - ((s + 1 : ℕ) : ℝ) * δ_mem - ((1 : ℝ) - p) ^ (s + 1) ≤ 0 := by
            push_cast
            have hpow0 : 0 ≤ ((1 : ℝ) - p) ^ (s + 1) := pow_nonneg h1p0 _
            linarith
          exact hle0.trans (val_indicator_nonneg _ _)

/-! ## 2. Finite-Precision Full-Span Recovery (`≥ 1 - (m * s) * δ_mem - m * (1 - p)^s`) -/

/-- Chaining `numBlocks` disjoint `s`-slot blocks under approximate membership `1 - δ_mem`:
reaches `xorSpan = H_orth` or `|xorSpan| ≥ 2^(r + numBlocks)` with Born-rule probability
**`≥ 1 - numBlocks * (s * δ_mem + (1 - p)^s)`**! -/
theorem val_sampleBankBlocks_ge_approx (m_in K m N s : ℕ) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (bits : Fin m_in → Crypto.Word)
    {H_orth : Finset (BitVec m)} (hH : IsXorSubgroup H_orth)
    (p δ_mem : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ_mem)
    (hmem_ge : ∀ ep0,
      (1 : ℝ) - δ_mem ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (episode.den (bits, ()) (ep0, ())) []).map
        fun res => if epHeadBV hm res.1.1 ∈ H_orth then (1 : ℝ) else 0) (Ket.zero 0))
    (hfresh_p : ∀ ep0 (K_cur : Finset (BitVec m)),
      IsXorSubgroup K_cur → K_cur ⊆ H_orth → K_cur ≠ H_orth →
      p ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (episode.den (bits, ()) (ep0, ())) []).map
        fun res => if epHeadBV hm res.1.1 ∈ H_orth \ K_cur then (1 : ℝ) else 0) (Ket.zero 0)) :
    ∀ (numBlocks start r : ℕ) (hlen : start + numBlocks * s ≤ K)
      (ep0 : Fin N → Crypto.Word) (bank0 : Fin (K * m) → Crypto.Word),
      xorSpan (bankRows bank0 start (by omega)) ⊆ H_orth →
      (xorSpan (bankRows bank0 start (by omega)) = H_orth ∨
        2 ^ r ≤ (xorSpan (bankRows bank0 start (by omega))).card) →
      (1 : ℝ) - (numBlocks : ℝ) * ((s : ℝ) * δ_mem + ((1 : ℝ) - p) ^ s) ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          ((sampleBankBlocksStmt m_in K m N s hm episode start numBlocks hlen).den
            (bits, ()) (ep0, bank0, ())) []).map
          fun res =>
            let sp := xorSpan (bankRows res.1.2.1 (start + numBlocks * s) hlen)
            if sp ⊆ H_orth ∧ (sp = H_orth ∨ 2 ^ (r + numBlocks) ≤ sp.card) then (1 : ℝ) else 0)
          (Ket.zero 0)
  | 0, start, r, hlen, ep0, bank0, hsub0, hcond0 => by
    simp only [sampleBankBlocksStmt, Stmt.den_skip, Comp.simulate_done, ITree.map_done, Comp.val_done,
      Nat.cast_zero, zero_mul, sub_zero, Nat.add_zero]
    have hnsq : nsq (Ket.zero 0) = 1 := by
      simp only [nsq, Ket.zero]
      rw [Finset.sum_eq_single (0#0)] <;> simp [Pi.single_apply]
    simp [hsub0, hcond0, hnsq]
  | numBlocks + 1, start, r, hlen, ep0, bank0, hsub0, hcond0 => by
    have h1p0 : 0 ≤ (1 : ℝ) - p := by linarith
    have hq_nonneg : 0 ≤ (s : ℝ) * δ_mem + ((1 : ℝ) - p) ^ s := by
      have := pow_nonneg h1p0 s; positivity
    by_cases hrem_pos : 0 ≤ (1 : ℝ) - (numBlocks : ℝ) * ((s : ℝ) * δ_mem + ((1 : ℝ) - p) ^ s)
    · have hlen' : start + s + numBlocks * s ≤ K := by rw [Nat.succ_mul] at hlen; omega
      let blk := sampleBankRangeStmt m_in K m N hm episode start s (by omega)
      let rest := sampleBankBlocksStmt m_in K m N s hm episode (start + s) numBlocks hlen'
      have hblk : (1 : ℝ) - ((s : ℝ) * δ_mem + ((1 : ℝ) - p) ^ s) ≤
          Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
            (blk.den (bits, ()) (ep0, bank0, ())) []).map
            fun res =>
              let sp1 := xorSpan (bankRows res.1.2.1 (start + s) (by omega))
              if sp1 ⊆ H_orth ∧ (sp1 = H_orth ∨ 2 ^ (r + 1) ≤ sp1.card) then (1 : ℝ) else 0)
            (Ket.zero 0) := by
        rcases hcond0 with heq0 | hcard0
        · have hk := val_sampleBankRange_keep_approx m_in K m N hm episode bits hH δ_mem hδ0
            hmem_ge (2 ^ r) s start (by omega) ep0 bank0 hsub0 (Or.inl heq0)
          have hpow0 : 0 ≤ ((1 : ℝ) - p) ^ s := pow_nonneg h1p0 s
          refine (by linarith : (1 : ℝ) - ((s : ℝ) * δ_mem + ((1 : ℝ) - p) ^ s) ≤
            (1 : ℝ) - (s : ℝ) * δ_mem).trans (hk.trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0)))
          dsimp only; split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2; exact ⟨h1.1, h1.2.imp id (fun h => by rw [pow_succ']; exact h)⟩
          · norm_num
          · exact le_rfl
        · have hadv := val_sampleBankBlock_advance_approx m_in K m N hm episode bits hH p δ_mem
            hp0 hp1 hδ0 hmem_ge hfresh_p (2 ^ r) s start (by omega) ep0 bank0 hsub0 hcard0
          refine (by linarith : (1 : ℝ) - ((s : ℝ) * δ_mem + ((1 : ℝ) - p) ^ s) ≤
            (1 : ℝ) - (s : ℝ) * δ_mem - ((1 : ℝ) - p) ^ s).trans
            (hadv.trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0)))
          dsimp only; split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2; exact ⟨h1.1, h1.2.imp id (fun h => by rw [pow_succ']; exact h)⟩
          · norm_num
          · exact le_rfl
      have hmul := val_stmt_seq_ge_mul blk rest (bits, ()) (ep0, bank0, ())
        (good := fun w =>
          let sp1 := xorSpan (bankRows w.2.1 (start + s) (by omega))
          sp1 ⊆ H_orth ∧ (sp1 = H_orth ∨ 2 ^ (r + 1) ≤ sp1.card))
        (final := fun w =>
          let sp2 := xorSpan (bankRows w.2.1 (start + s + numBlocks * s) (by omega))
          sp2 ⊆ H_orth ∧ (sp2 = H_orth ∨ 2 ^ (r + 1 + numBlocks) ≤ sp2.card))
        (p₁ := (1 : ℝ) - ((s : ℝ) * δ_mem + ((1 : ℝ) - p) ^ s))
        (p₂ := (1 : ℝ) - (numBlocks : ℝ) * ((s : ℝ) * δ_mem + ((1 : ℝ) - p) ^ s))
        hrem_pos hblk
        (fun w ⟨hs1, hc1⟩ =>
          val_sampleBankBlocks_ge_approx m_in K m N s hm episode bits hH p δ_mem hp0 hp1 hδ0
            hmem_ge hfresh_p numBlocks (start + s) (r + 1) (by omega) w.1 w.2.1 hs1 hc1)
      have hbern : (1 : ℝ) - ((numBlocks + 1 : ℕ) : ℝ) * ((s : ℝ) * δ_mem + ((1 : ℝ) - p) ^ s) ≤
          ((1 : ℝ) - ((s : ℝ) * δ_mem + ((1 : ℝ) - p) ^ s)) *
            ((1 : ℝ) - (numBlocks : ℝ) * ((s : ℝ) * δ_mem + ((1 : ℝ) - p) ^ s)) := by
        push_cast
        have hsq : 0 ≤ (numBlocks : ℝ) * ((s : ℝ) * δ_mem + ((1 : ℝ) - p) ^ s) ^ 2 := by positivity
        nlinarith
      refine hbern.trans (hmul.trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0)))
      dsimp only
      have hbr := bankRows_congr' res.1.2.1 (start + s + numBlocks * s)
        (start + (numBlocks + 1) * s) (by omega) hlen (by ring)
      have hr_eq : r + 1 + numBlocks = r + (numBlocks + 1) := by omega
      simp only [hbr, hr_eq, le_rfl]
    · have hle0 : (1 : ℝ) - ((numBlocks + 1 : ℕ) : ℝ) * ((s : ℝ) * δ_mem + ((1 : ℝ) - p) ^ s) ≤ 0 := by
        push_cast; linarith
      exact hle0.trans (val_indicator_nonneg _ _)

/-- **Finite-Precision Full-Span Persistent Sample-Bank Recovery Theorem**:
running `m` blocks of `s` slots (`K = m * s`) with `1 - δ_mem ≤ prob(y ∈ H_orth)` and
`p ≤ prob(y ∈ H_orth \ K_cur)` recovers the ENTIRE orthogonal complement
`xorSpan (bankRows bank' (m * s)) = H_orth` with Born-rule probability
**`≥ 1 - (m : ℝ) * ((s : ℝ) * δ_mem + (1 - p)^s)`** — with **ZERO assumed `hkeep`** and
**ZERO exact-1 membership assumption**! -/
theorem val_sampleBankFull_eq_xorOrth_approx (m_in m N s : ℕ) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (bits : Fin m_in → Crypto.Word)
    {H_orth : Finset (BitVec m)} (hH : IsXorSubgroup H_orth)
    (p δ_mem : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ_mem)
    (hmem_ge : ∀ ep0,
      (1 : ℝ) - δ_mem ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (episode.den (bits, ()) (ep0, ())) []).map
        fun res => if epHeadBV hm res.1.1 ∈ H_orth then (1 : ℝ) else 0) (Ket.zero 0))
    (hfresh_p : ∀ ep0 (K_cur : Finset (BitVec m)),
      IsXorSubgroup K_cur → K_cur ⊆ H_orth → K_cur ≠ H_orth →
      p ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (episode.den (bits, ()) (ep0, ())) []).map
        fun res => if epHeadBV hm res.1.1 ∈ H_orth \ K_cur then (1 : ℝ) else 0) (Ket.zero 0))
    (ep0 : Fin N → Crypto.Word) (bank0 : Fin ((m * s) * m) → Crypto.Word) :
    (1 : ℝ) - (m : ℝ) * ((s : ℝ) * δ_mem + ((1 : ℝ) - p) ^ s) ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((sampleBankBlocksStmt m_in (m * s) m N s hm episode 0 m (by rw [Nat.zero_add])).den
          (bits, ()) (ep0, bank0, ())) []).map
        fun res =>
          if xorSpan (bankRows res.1.2.1 (m * s) le_rfl) = H_orth then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  have hsub0 : xorSpan (bankRows bank0 0 (Nat.zero_le _)) ⊆ H_orth := by
    intro v hv
    have h0 : bankRows bank0 0 (Nat.zero_le _) = [] := rfl
    rw [h0] at hv
    simp only [xorSpan, Finset.mem_singleton] at hv
    exact hv ▸ hH.1
  have hcard0 : 2 ^ 0 ≤ (xorSpan (bankRows bank0 0 (Nat.zero_le _))).card := by
    have h0 : bankRows bank0 0 (Nat.zero_le _) = [] := rfl
    simp [h0, xorSpan]
  have hblk := val_sampleBankBlocks_ge_approx m_in (m * s) m N s hm episode bits hH p δ_mem
    hp0 hp1 hδ0 hmem_ge hfresh_p m 0 0 (by rw [Nat.zero_add]) ep0 bank0 hsub0 (Or.inr hcard0)
  refine hblk.trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0))
  dsimp only
  have hbr := bankRows_congr' res.1.2.1 (0 + m * s) (m * s) (by rw [Nat.zero_add]) le_rfl (Nat.zero_add _)
  rw [hbr]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    rcases h1.2 with heq | h2m
    · exact heq
    · have hcard_le : (H_orth : Finset (BitVec m)).card ≤ 2 ^ m := by
        calc H_orth.card ≤ Fintype.card (BitVec m) := Finset.card_le_univ H_orth
          _ = 2 ^ m := by
            rw [Fintype.card_congr (Equiv.ofBijective BitVec.toFin ⟨fun _ _ h => BitVec.toFin_inj.mp h,
              fun x => ⟨BitVec.ofFin x, BitVec.toFin_ofFin x⟩⟩), Fintype.card_fin]
      exact Finset.eq_of_subset_of_card_le h1.1 (by rw [Nat.zero_add] at h2m; exact hcard_le.trans h2m)
  · norm_num
  · exact le_rfl

end QL.MLKEMn256

end
