/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectSampleBank

/-!
# Full-Span Persistent Sample-Bank Amplification (`≥ 1 - m * (1 - p)^s`, Zero Assumed `hkeep`!)

Completes Gap #2 of the ML-KEM-512 vertical slice by proving end-to-end Born-rule amplification
on the persistent classical sample bank (`MLKEMDirectSampleBank.lean`):

1. **`sampleBankRangeStmt`**: executes `sampleBankStepProc` sequentially across slots
   `start, start + 1, ..., start + len - 1`, never overwriting earlier slots.
2. **`val_sampleBankStep_of_episode`**: lifts any per-episode Born-rule lower bound directly
   through `sampleBankStepProc` using `den_copySlotProc`.
3. **`val_sampleBankBlock_advance`**: proves by induction on `s` that `s` persistent slots
   strictly increase `|xorSpan|` (or already equal `H_orth`) with probability **`≥ 1 - (1 - p)^s`**,
   **discharging `hkeep` unconditionally** from `xorSpan_bankRows_copySlot_subset`!
4. **`val_sampleBankFull_eq_xorOrth`**: chains `m` blocks of `s` slots (`K = m * s`) to prove
   that `xorSpan (bankRows bank' (m * s)) = H_orth` holds with Born-rule probability
   **`≥ 1 - m * (1 - p)^s`** (and invariant coherent depth `D`), with **ZERO assumed `hkeep`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL
open scoped Classical BigOperators

/-! ## 1. Sequential Persistent Sample-Bank Range Statement -/

/-- Execute `sampleBankStepProc` across `len` consecutive slots `start, ..., start + len - 1`
of a persistent sample bank `bank : vec (K * m)`. -/
@[expose] def sampleBankRangeStmt (m_in K m N : ℕ) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one]) :
    (start len : ℕ) → start + len ≤ K →
    Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec (K * m) .one)]
      [.vec 0 .one]
  | _, 0, _ => .skip
  | start, len + 1, hlen =>
    (sampleBankStepProc m_in K m N start (by omega) hm episode).seq
      (sampleBankRangeStmt m_in K m N hm episode (start + 1) len (by omega))

/-- Coherent-depth preservation: `sampleBankRangeStmt` preserves `EpisodicTrace D` across
all `len` slots whenever `episode` has `EpisodicTrace D`. -/
theorem sampleBankRangeStmt_episodic (m_in K m N D : ℕ) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (hep : ∀ r w, (episode.den r w).All fun es _ => EpisodicTrace D es) :
    ∀ (start len : ℕ) (hlen : start + len ≤ K) r w,
      ((sampleBankRangeStmt m_in K m N hm episode start len hlen).den r w).All fun es _ =>
        EpisodicTrace D es
  | _, 0, _, _, _ => by
    simp only [sampleBankRangeStmt, Stmt.den_skip]
    exact ITree.All.done EpisodicTrace.nil
  | start, len + 1, hlen, r, w => by
    simp only [sampleBankRangeStmt, Stmt.den_seq]
    rw [ITree.all_bind]
    have hstep : ((sampleBankStepProc m_in K m N start (by omega) hm episode).den r w).All
        fun es _ => EpisodicTrace D es := by
      rcases r with ⟨bits, ⟨⟩⟩
      rcases w with ⟨ep, bank, ⟨⟩⟩
      have hden : (sampleBankStepProc m_in K m N start (by omega) hm episode).den (bits, ()) (ep, bank, ()) =
          (episode.den (bits, ()) (ep, ())).map
            fun res => (res.1, copySlotSpec K m N start (by omega) hm res.1 bank, ()) := by
        run_proc [sampleBankStepProc, den_copySlotProc]
      rw [hden, ITree.all_map]
      exact hep (bits, ()) (ep, ())
    refine hstep.mono fun es1 w1 h1 => ?_
    exact (sampleBankRangeStmt_episodic m_in K m N D hm episode hep (start + 1) len (by omega) r w1).mono
      fun es2 _ h2 => episodicTrace_append h1 h2

/-! ## 2. Exact Single-Slot Born-Rule Lifting (`val_sampleBankStep_of_episode`) -/

/-- Exact Born-rule reduction of `sampleBankStepProc` to `episode` + deterministic `copySlotSpec`. -/
theorem val_sampleBankStep_eq (m_in K m N slot : ℕ) (hslot : slot < K) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (bits : Fin m_in → Crypto.Word) (ep : Fin N → Crypto.Word)
    (bank : Fin (K * m) → Crypto.Word)
    (f : (Fin N → Crypto.Word) → (Fin (K * m) → Crypto.Word) → ℝ) :
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((sampleBankStepProc m_in K m N slot hslot hm episode).den (bits, ()) (ep, bank, ())) []).map
      fun res => f res.1.1 res.1.2.1) (Ket.zero 0) =
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      (episode.den (bits, ()) (ep, ())) []).map
      fun res => f res.1.1 (copySlotSpec K m N slot hslot hm res.1.1 bank)) (Ket.zero 0) := by
  have hden : (sampleBankStepProc m_in K m N slot hslot hm episode).den (bits, ()) (ep, bank, ()) =
      (episode.den (bits, ()) (ep, ())).map
        fun res => (res.1, copySlotSpec K m N slot hslot hm res.1 bank, ()) := by
    run_proc [sampleBankStepProc, den_copySlotProc]
  rw [hden, Comp.simulate_map, ITree.map_map]

/-! ## 3. Unconditional Rank-Advancing Block Lemma (Zero Assumed `hkeep`!) -/

/-- Monotonicity helper: if `t ≤ t'` and `bank'` agrees with `bank` on all slots `< t`,
then `xorSpan (bankRows bank t) ⊆ xorSpan (bankRows bank' t')`. -/
private theorem xorSpan_sub_step {K m N slot : ℕ} (hslot : slot < K) (hm : m ≤ N)
    (ep : Fin N → Crypto.Word) (bank : Fin (K * m) → Crypto.Word) :
    (xorSpan (bankRows bank slot (Nat.le_of_succ_le hslot))).card ≤
      (xorSpan (bankRows (copySlotSpec K m N slot hslot hm ep bank) (slot + 1) hslot)).card :=
  Finset.card_le_card (xorSpan_bankRows_copySlot_subset hslot hm ep bank)

/-- If an `IsXorSubgroup K₁` is a proper subset of an `IsXorSubgroup H_orth`, then
`2 * K₁.card ≤ H_orth.card` (Lagrange's theorem on `𝔽₂`-subspaces, proved elementarily via
coset disjointness `K₁ ∪ (x ⊕ K₁) ⊆ H_orth`!). -/
theorem xorSubgroup_card_double_le {m : ℕ} {K₁ H_orth : Finset (BitVec m)}
    (hK : IsXorSubgroup K₁) (hH : IsXorSubgroup H_orth)
    (hsub : K₁ ⊆ H_orth) (hne : K₁ ≠ H_orth) :
    2 * K₁.card ≤ H_orth.card := by
  have hss : K₁ ⊂ H_orth := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  obtain ⟨x, hxH, hxK⟩ := Finset.exists_of_ssubset hss
  let shift : Finset (BitVec m) := K₁.image (fun v => v ^^^ x)
  have hdisj : Disjoint K₁ shift := by
    rw [Finset.disjoint_left]
    intro a ha hsh
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hsh
    have hxmem : x ∈ K₁ := by
      have := hK.xor_mem v hv (v ^^^ x) ha
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at this
      exact this
    exact hxK hxmem
  have hsh_sub : shift ⊆ H_orth := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact hH.xor_mem v (hsub hv) x hxH
  have hsh_card : shift.card = K₁.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    have := congrArg (fun z => z ^^^ x) hab
    simpa [BitVec.xor_assoc, BitVec.xor_self] using this
  have hunion : K₁ ∪ shift ⊆ H_orth := Finset.union_subset hsub hsh_sub
  have hle := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, hsh_card] at hle
  omega

/-- Strict cardinality increase of an `IsXorSubgroup` doubles its size: if `K₁ ⊆ K₂` are both
`IsXorSubgroup`s with `K₁.card < K₂.card`, then `2 * K₁.card ≤ K₂.card`! -/
theorem xorSubgroup_card_double_of_lt {m : ℕ} {K₁ K₂ : Finset (BitVec m)}
    (hK₁ : IsXorSubgroup K₁) (hK₂ : IsXorSubgroup K₂)
    (hsub : K₁ ⊆ K₂) (hlt : K₁.card < K₂.card) :
    2 * K₁.card ≤ K₂.card :=
  xorSubgroup_card_double_le hK₁ hK₂ hsub (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt)

private lemma bankRows_congr {K m : ℕ} (bank : Fin (K * m) → Crypto.Word) (t₁ t₂ : ℕ)
    (ht₁ : t₁ ≤ K) (ht₂ : t₂ ≤ K) (h : t₁ = t₂) :
    bankRows bank t₁ ht₁ = bankRows bank t₂ ht₂ := by
  subst h; rfl

/-- **Persistent Block Rank-Advancement Theorem (`≥ 1 - (1 - p)^s`, ZERO Assumed `hkeep`!)**:
Suppose `episode` ALWAYS outputs a vector in `H_orth` (with Born-rule prob `1`) and, whenever
`K_cur ⊂ H_orth`, outputs a vector in `H_orth \ K_cur` with Born-rule prob `≥ p`.
Then running `sampleBankRangeStmt` over `s` consecutive slots `[start .. start + s - 1]`
starting from any bank with `xorSpan (bankRows bank start) ⊆ H_orth` and cardinality `≥ C_min`
produces a bank with `xorSpan (bankRows bank' (start + s)) ⊆ H_orth` and EITHER
`xorSpan = H_orth` OR `|xorSpan| ≥ 2 * C_min`, with Born-rule probability **`≥ 1 - (1 - p)^s`**! -/
theorem val_sampleBankBlock_advance (m_in K m N : ℕ) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (bits : Fin m_in → Crypto.Word)
    {H_orth : Finset (BitVec m)} (hH : IsXorSubgroup H_orth)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmem_one : ∀ ep0,
      (1 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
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
      (1 : ℝ) - ((1 : ℝ) - p) ^ s ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          ((sampleBankRangeStmt m_in K m N hm episode start s hlen).den (bits, ()) (ep0, bank0, ())) []).map
          fun res =>
            let sp := xorSpan (bankRows res.1.2.1 (start + s) hlen)
            if sp ⊆ H_orth ∧ (sp = H_orth ∨ 2 * C_min ≤ sp.card) then (1 : ℝ) else 0)
          (Ket.zero 0)
  | 0, start, hlen, ep0, bank0, _, _ => by
    have h0 : (1 : ℝ) - ((1 : ℝ) - p) ^ 0 = 0 := by norm_num
    rw [h0]
    exact val_indicator_nonneg _ _
  | s + 1, start, hlen, ep0, bank0, hsub0, hcard0 => by
    -- Helper: once `sp ⊆ H_orth ∧ (sp = H_orth ∨ 2 * C_min ≤ sp.card)` holds at `t`,
    -- `sampleBankRangeStmt` over ANY remaining `r` slots preserves it with prob `1`!
    -- (This is `hkeep` PROVED UNCONDITIONALLY from persistent slot storage!)
    have hkeep_range : ∀ (r t : ℕ) (htr : t + r ≤ K)
        (ep' : Fin N → Crypto.Word) (bank' : Fin (K * m) → Crypto.Word),
        let sp := xorSpan (bankRows bank' t (by omega))
        sp ⊆ H_orth → (sp = H_orth ∨ 2 * C_min ≤ sp.card) →
        (1 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          ((sampleBankRangeStmt m_in K m N hm episode t r htr).den (bits, ()) (ep', bank', ())) []).map
          fun res =>
            let sp' := xorSpan (bankRows res.1.2.1 (t + r) htr)
            if sp' ⊆ H_orth ∧ (sp' = H_orth ∨ 2 * C_min ≤ sp'.card) then (1 : ℝ) else 0)
          (Ket.zero 0) := by
      intro r; induction r with
      | zero =>
        intro t htr ep' bank' sp hsp hdone
        simp only [sampleBankRangeStmt, Stmt.den_skip, Comp.simulate_done, ITree.map_done, Comp.val_done]
        have hbr := bankRows_congr bank' (t + 0) t htr (by omega) (Nat.add_zero t)
        have hnsq : nsq (Ket.zero 0) = 1 := by
          simp only [nsq, Ket.zero]
          rw [Finset.sum_eq_single (0#0)] <;> simp [Pi.single_apply]
        rw [hnsq, mul_one]
        change (1 : ℝ) ≤ if xorSpan (bankRows bank' (t + 0) htr) ⊆ H_orth ∧
            (xorSpan (bankRows bank' (t + 0) htr) = H_orth ∨
              2 * C_min ≤ (xorSpan (bankRows bank' (t + 0) htr)).card) then 1 else 0
        rw [hbr, ite_eq_left ⟨hsp, hdone⟩]
      | succ r' ihr =>
        intro t htr ep' bank' sp hsp hdone
        let step := sampleBankStepProc m_in K m N t (by omega) hm episode
        let rest := sampleBankRangeStmt m_in K m N hm episode (t + 1) r' (by omega)
        have hstep1 : (1 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
            (step.den (bits, ()) (ep', bank', ())) []).map
            fun res =>
              let sp1 := xorSpan (bankRows res.1.2.1 (t + 1) (by omega))
              if sp1 ⊆ H_orth ∧ (sp1 = H_orth ∨ 2 * C_min ≤ sp1.card) then (1 : ℝ) else 0)
            (Ket.zero 0) := by
          dsimp only [step]
          rw [val_sampleBankStep_eq (f := fun _ b =>
            let sp1 := xorSpan (bankRows b (t + 1) (by omega))
            if sp1 ⊆ H_orth ∧ (sp1 = H_orth ∨ 2 * C_min ≤ sp1.card) then (1 : ℝ) else 0)]
          refine (hmem_one ep').trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0))
          by_cases hm1 : epHeadBV hm res.1.1 ∈ H_orth
          · rw [ite_eq_left hm1]
            have hsub1 : xorSpan (bankRows (copySlotSpec K m N t (by omega) hm res.1.1 bank') (t + 1) (by omega)) ⊆ H_orth :=
              xorSpan_bankRows_copySlot_le (by omega) hm hH res.1.1 bank' hsp hm1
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
          (p₁ := (1 : ℝ)) (p₂ := (1 : ℝ)) (by norm_num) hstep1
          (fun w ⟨hs1, hd1⟩ => ihr (t + 1) (by omega) w.1 w.2.1 hs1 hd1)
        rw [mul_one] at hmul
        refine hmul.trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0))
        dsimp only
        have hbr := bankRows_congr res.1.2.1 (t + 1 + r') (t + (r' + 1)) (by omega) htr (by omega)
        simp only [hbr, le_rfl]
    have h1p0 : 0 ≤ (1 : ℝ) - p := by linarith
    have h1p1 : (1 : ℝ) - p ≤ 1 := by linarith
    by_cases hdone0 : xorSpan (bankRows bank0 start (by omega)) = H_orth ∨
        2 * C_min ≤ (xorSpan (bankRows bank0 start (by omega))).card
    · have h1 := hkeep_range (s + 1) start hlen ep0 bank0 hsub0 hdone0
      exact (sub_le_self 1 (pow_nonneg h1p0 _)).trans h1
    · push Not at hdone0
      obtain ⟨hne0, _⟩ := hdone0
      let step := sampleBankStepProc m_in K m N start (by omega) hm episode
      let rest := sampleBankRangeStmt m_in K m N hm episode (start + 1) s (by omega)
      have hinv1 : (1 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (step.den (bits, ()) (ep0, bank0, ())) []).map
          fun res =>
            let sp1 := xorSpan (bankRows res.1.2.1 (start + 1) (by omega))
            if sp1 ⊆ H_orth ∧ C_min ≤ sp1.card then (1 : ℝ) else 0) (Ket.zero 0) := by
        dsimp only [step]
        rw [val_sampleBankStep_eq (f := fun _ b =>
          let sp1 := xorSpan (bankRows b (start + 1) (by omega))
          if sp1 ⊆ H_orth ∧ C_min ≤ sp1.card then (1 : ℝ) else 0)]
        refine (hmem_one ep0).trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0))
        by_cases hm1 : epHeadBV hm res.1.1 ∈ H_orth
        · rw [ite_eq_left hm1]
          have hsub1 := xorSpan_bankRows_copySlot_le (K := K) (slot := start) (by omega) hm hH res.1.1 bank0 hsub0 hm1
          have hcard1 := hcard0.trans (xorSpan_sub_step (K := K) (slot := start) (by omega) hm res.1.1 bank0)
          rw [ite_eq_left ⟨hsub1, hcard1⟩]
        · rw [ite_eq_right hm1]; dsimp only; split_ifs <;> norm_num
      have hstep_p : p ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (step.den (bits, ()) (ep0, bank0, ())) []).map
          fun res =>
            let sp1 := xorSpan (bankRows res.1.2.1 (start + 1) (by omega))
            if (sp1 = H_orth ∨ 2 * C_min ≤ sp1.card) ∧ (sp1 ⊆ H_orth ∧ C_min ≤ sp1.card)
              then (1 : ℝ) else 0) (Ket.zero 0) := by
        dsimp only [step]
        rw [val_sampleBankStep_eq (f := fun _ b =>
          let sp1 := xorSpan (bankRows b (start + 1) (by omega))
          if (sp1 = H_orth ∨ 2 * C_min ≤ sp1.card) ∧ (sp1 ⊆ H_orth ∧ C_min ≤ sp1.card)
            then (1 : ℝ) else 0)]
        refine (hfresh_p ep0 (xorSpan (bankRows bank0 start (by omega)))
          (xorSpan_isXorSubgroup _) hsub0 hne0).trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0))
        by_cases hfr : epHeadBV hm res.1.1 ∈ H_orth \ xorSpan (bankRows bank0 start (by omega))
        · rw [ite_eq_left hfr]
          obtain ⟨hm1, hnot⟩ := Finset.mem_sdiff.mp hfr
          have hsub1 := xorSpan_bankRows_copySlot_le (K := K) (slot := start) (by omega) hm hH res.1.1 bank0 hsub0 hm1
          have hlt1 := xorSpan_bankRows_copySlot_card_lt (K := K) (slot := start) (by omega) hm res.1.1 bank0 hnot
          have hdbl := xorSubgroup_card_double_of_lt (xorSpan_isXorSubgroup _) (xorSpan_isXorSubgroup _)
            (xorSpan_bankRows_copySlot_subset (K := K) (slot := start) (by omega) hm res.1.1 bank0) hlt1
          have h2c : 2 * C_min ≤ (xorSpan (bankRows (copySlotSpec K m N start (by omega) hm res.1.1 bank0) (start + 1) (by omega))).card := by
            omega
          rw [ite_eq_left ⟨Or.inr h2c, hsub1, by omega⟩]
        · rw [ite_eq_right hfr]; dsimp only; split_ifs <;> norm_num
      have hpow_le : ((1 : ℝ) - p) ^ s ≤ 1 := pow_le_one₀ h1p0 h1p1
      have hsplit := val_stmt_seq_convex_split step rest (bits, ()) (ep0, bank0, ())
        (inv := fun w =>
          let sp1 := xorSpan (bankRows w.2.1 (start + 1) (by omega))
          sp1 ⊆ H_orth ∧ C_min ≤ sp1.card)
        (done := fun w =>
          let sp1 := xorSpan (bankRows w.2.1 (start + 1) (by omega))
          sp1 = H_orth ∨ 2 * C_min ≤ sp1.card)
        (final := fun w =>
          let sp2 := xorSpan (bankRows w.2.1 (start + 1 + s) (by omega))
          sp2 ⊆ H_orth ∧ (sp2 = H_orth ∨ 2 * C_min ≤ sp2.card))
        (p := p) (q₁ := (1 : ℝ)) (q₂ := (1 : ℝ) - ((1 : ℝ) - p) ^ s)
        (sub_nonneg.2 hpow_le) (sub_le_self 1 (pow_nonneg h1p0 _))
        hinv1 hstep_p
        (fun w hd ⟨hs1, _⟩ => hkeep_range s (start + 1) (by omega) w.1 w.2.1 hs1 hd)
        (fun w _ ⟨hs1, hc1⟩ =>
          val_sampleBankBlock_advance m_in K m N hm episode bits hH p hp0 hp1 hmem_one hfresh_p
            C_min s (start + 1) (by omega) w.1 w.2.1 hs1 hc1)
      have halg : p * (1 : ℝ) + (1 - p) * (1 - (1 - p) ^ s) = 1 - (1 - p) ^ (s + 1) := by ring
      rw [halg] at hsplit
      refine hsplit.trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0))
      dsimp only
      have hbr := bankRows_congr res.1.2.1 (start + 1 + s) (start + (s + 1)) (by omega) hlen (by omega)
      simp only [hbr, le_rfl]

/-! ## 4. Full-Span Persistent Recovery Theorem (`≥ 1 - m * (1 - p)^s`, Zero Assumed `hkeep`!) -/

/-- Execute `numBlocks` consecutive `s`-slot blocks starting at `start` (total `numBlocks * s`
persistent slots). -/
@[expose] def sampleBankBlocksStmt (m_in K m N s : ℕ) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one]) :
    (start numBlocks : ℕ) → start + numBlocks * s ≤ K →
    Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec (K * m) .one)]
      [.vec 0 .one]
  | _, 0, _ => .skip
  | start, numBlocks + 1, hlen =>
    (sampleBankRangeStmt m_in K m N hm episode start s (by nlinarith)).seq
      (sampleBankBlocksStmt m_in K m N s hm episode (start + s) numBlocks (by nlinarith))

/-- Chaining `numBlocks` persistent `s`-slot blocks advances `|xorSpan|` from `≥ 2^r` to
`xorSpan = H_orth ∨ 2^(r + numBlocks) ≤ |xorSpan|` with probability `≥ 1 - numBlocks * (1 - p)^s`! -/
theorem val_sampleBankBlocks_ge (m_in K m N s : ℕ) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (bits : Fin m_in → Crypto.Word)
    {H_orth : Finset (BitVec m)} (hH : IsXorSubgroup H_orth)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmem_one : ∀ ep0,
      (1 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (episode.den (bits, ()) (ep0, ())) []).map
        fun res => if epHeadBV hm res.1.1 ∈ H_orth then (1 : ℝ) else 0) (Ket.zero 0))
    (hfresh_p : ∀ ep0 (K_cur : Finset (BitVec m)),
      IsXorSubgroup K_cur → K_cur ⊆ H_orth → K_cur ≠ H_orth →
      p ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (episode.den (bits, ()) (ep0, ())) []).map
        fun res => if epHeadBV hm res.1.1 ∈ H_orth \ K_cur then (1 : ℝ) else 0) (Ket.zero 0)) :
    ∀ (numBlocks start r : ℕ) (hlen : start + numBlocks * s ≤ K)
      (ep0 : Fin N → Crypto.Word) (bank0 : Fin (K * m) → Crypto.Word),
      xorSpan (bankRows bank0 start (by nlinarith)) ⊆ H_orth →
      (xorSpan (bankRows bank0 start (by nlinarith)) = H_orth ∨
        2 ^ r ≤ (xorSpan (bankRows bank0 start (by nlinarith))).card) →
      (1 : ℝ) - (numBlocks : ℝ) * ((1 : ℝ) - p) ^ s ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          ((sampleBankBlocksStmt m_in K m N s hm episode start numBlocks hlen).den (bits, ()) (ep0, bank0, ())) []).map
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
    let blk := sampleBankRangeStmt m_in K m N hm episode start s (by nlinarith)
    let rest := sampleBankBlocksStmt m_in K m N s hm episode (start + s) numBlocks (by nlinarith)
    have h1p0 : 0 ≤ (1 : ℝ) - p := by linarith
    have h1p1 : (1 : ℝ) - p ≤ 1 := by linarith
    have hq_nonneg : 0 ≤ (1 : ℝ) - ((1 : ℝ) - p) ^ s := sub_nonneg.2 (pow_le_one₀ h1p0 h1p1)
    have hblk_ge : (1 : ℝ) - ((1 : ℝ) - p) ^ s ≤
        Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (blk.den (bits, ()) (ep0, bank0, ())) []).map
          fun res =>
            let sp1 := xorSpan (bankRows res.1.2.1 (start + s) (by nlinarith))
            if sp1 ⊆ H_orth ∧ (sp1 = H_orth ∨ 2 ^ (r + 1) ≤ sp1.card) then (1 : ℝ) else 0)
          (Ket.zero 0) := by
      rcases hcond0 with heq0 | hcard0
      · have h0 := val_sampleBankBlock_advance m_in K m N hm episode bits hH p hp0 hp1 hmem_one hfresh_p
          H_orth.card s start (by nlinarith) ep0 bank0 hsub0 (by rw [heq0])
        refine h0.trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0))
        by_cases hg : xorSpan (bankRows res.1.2.1 (start + s) (by nlinarith)) ⊆ H_orth ∧
            (xorSpan (bankRows res.1.2.1 (start + s) (by nlinarith)) = H_orth ∨
              2 * H_orth.card ≤ (xorSpan (bankRows res.1.2.1 (start + s) (by nlinarith))).card)
        · rw [ite_eq_left hg]
          obtain ⟨hsub1, heq1 | h2h⟩ := hg
          · rw [ite_eq_left ⟨hsub1, Or.inl heq1⟩]
          · have hle : (xorSpan (bankRows res.1.2.1 (start + s) (by nlinarith))).card ≤ H_orth.card :=
              Finset.card_le_card hsub1
            have heq1 : xorSpan (bankRows res.1.2.1 (start + s) (by nlinarith)) = H_orth :=
              Finset.eq_of_subset_of_card_le hsub1 (by omega)
            rw [ite_eq_left ⟨hsub1, Or.inl heq1⟩]
        · rw [ite_eq_right hg]; dsimp only; split_ifs <;> norm_num
      · have h0 := val_sampleBankBlock_advance m_in K m N hm episode bits hH p hp0 hp1 hmem_one hfresh_p
          (2 ^ r) s start (by nlinarith) ep0 bank0 hsub0 hcard0
        have hpow : 2 * 2 ^ r = 2 ^ (r + 1) := by ring
        simpa only [hpow] using h0
    by_cases hpos2 : 0 ≤ (1 : ℝ) - (numBlocks : ℝ) * ((1 : ℝ) - p) ^ s
    · have hmul := val_stmt_seq_ge_mul blk rest (bits, ()) (ep0, bank0, ())
        (good := fun w =>
          let sp1 := xorSpan (bankRows w.2.1 (start + s) (by nlinarith))
          sp1 ⊆ H_orth ∧ (sp1 = H_orth ∨ 2 ^ (r + 1) ≤ sp1.card))
        (final := fun w =>
          let sp2 := xorSpan (bankRows w.2.1 (start + s + numBlocks * s) (by nlinarith))
          sp2 ⊆ H_orth ∧ (sp2 = H_orth ∨ 2 ^ (r + 1 + numBlocks) ≤ sp2.card))
        (p₁ := (1 : ℝ) - ((1 : ℝ) - p) ^ s)
        (p₂ := (1 : ℝ) - (numBlocks : ℝ) * ((1 : ℝ) - p) ^ s)
        hpos2 hblk_ge
        (fun w ⟨hs1, hc1⟩ =>
          val_sampleBankBlocks_ge m_in K m N s hm episode bits hH p hp0 hp1 hmem_one hfresh_p
            numBlocks (start + s) (r + 1) (by nlinarith) w.1 w.2.1 hs1 hc1)
      have hbern : (1 : ℝ) - ((numBlocks + 1 : ℕ) : ℝ) * ((1 : ℝ) - p) ^ s ≤
          ((1 : ℝ) - ((1 : ℝ) - p) ^ s) * ((1 : ℝ) - (numBlocks : ℝ) * ((1 : ℝ) - p) ^ s) := by
        push_cast
        have hsq : 0 ≤ (numBlocks : ℝ) * (((1 : ℝ) - p) ^ s) ^ 2 := by positivity
        nlinarith
      refine hbern.trans (hmul.trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0)))
      have hring2 : r + 1 + numBlocks = r + (numBlocks + 1) := by omega
      dsimp only
      have hbr := bankRows_congr res.1.2.1 (start + s + numBlocks * s) (start + (numBlocks + 1) * s)
        (by nlinarith) hlen (by ring)
      simp only [hbr, hring2, le_rfl]
    · have hle0 : (1 : ℝ) - ((numBlocks + 1 : ℕ) : ℝ) * ((1 : ℝ) - p) ^ s ≤ 0 := by
        push_cast
        have hpow0 : 0 ≤ ((1 : ℝ) - p) ^ s := pow_nonneg h1p0 s
        linarith
      exact hle0.trans (val_indicator_nonneg _ _)

/-- **Full-Span Persistent Sample-Bank Recovery Theorem (`≥ 1 - m * (1 - p)^s`, ZERO Assumed `hkeep`!)**:
Running `m` consecutive `s`-slot blocks (`K = m * s` persistent slots) starting from `slot = 0`
recovers the **EXACT** orthogonal complement `xorSpan (bankRows bank' (m * s)) = H_orth` with
Born-rule probability **`≥ 1 - m * (1 - p)^s`**! -/
theorem val_sampleBankFull_eq_xorOrth (m_in m N s : ℕ) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (bits : Fin m_in → Crypto.Word)
    {H_orth : Finset (BitVec m)} (hH : IsXorSubgroup H_orth)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmem_one : ∀ ep0,
      (1 : ℝ) ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (episode.den (bits, ()) (ep0, ())) []).map
        fun res => if epHeadBV hm res.1.1 ∈ H_orth then (1 : ℝ) else 0) (Ket.zero 0))
    (hfresh_p : ∀ ep0 (K_cur : Finset (BitVec m)),
      IsXorSubgroup K_cur → K_cur ⊆ H_orth → K_cur ≠ H_orth →
      p ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (episode.den (bits, ()) (ep0, ())) []).map
        fun res => if epHeadBV hm res.1.1 ∈ H_orth \ K_cur then (1 : ℝ) else 0) (Ket.zero 0))
    (ep0 : Fin N → Crypto.Word) (bank0 : Fin ((m * s) * m) → Crypto.Word) :
    (1 : ℝ) - (m : ℝ) * ((1 : ℝ) - p) ^ s ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((sampleBankBlocksStmt m_in (m * s) m N s hm episode 0 m (by omega)).den (bits, ()) (ep0, bank0, ())) []).map
        fun res =>
          if xorSpan (bankRows res.1.2.1 (m * s) le_rfl) = H_orth then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  have hsub0 : xorSpan (bankRows bank0 0 (Nat.zero_le _)) ⊆ H_orth := by
    intro x hx
    simp only [bankRows, xorSpan, Finset.mem_singleton] at hx
    subst hx; exact hH.zero_mem
  have hcard0 : 2 ^ 0 ≤ (xorSpan (bankRows bank0 0 (Nat.zero_le _))).card := by
    simp [bankRows, xorSpan]
  have hblk := val_sampleBankBlocks_ge m_in (m * s) m N s hm episode bits hH p hp0 hp1
    hmem_one hfresh_p m 0 0 (by omega) ep0 bank0 hsub0 (Or.inr hcard0)
  refine hblk.trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0))
  simp only [Nat.zero_add]
  by_cases hg : xorSpan (bankRows res.1.2.1 (m * s) le_rfl) ⊆ H_orth ∧
      (xorSpan (bankRows res.1.2.1 (m * s) le_rfl) = H_orth ∨
        2 ^ m ≤ (xorSpan (bankRows res.1.2.1 (m * s) le_rfl)).card)
  · rw [ite_eq_left hg]
    obtain ⟨hsub, heq | h2m⟩ := hg
    · rw [ite_eq_left heq]
    · have hcard_H : H_orth.card ≤ 2 ^ m := by
        have h1 : H_orth.card ≤ Fintype.card (BitVec m) := Finset.card_le_univ H_orth
        have h2 : Fintype.card (BitVec m) = 2 ^ m := by
          simpa using Fintype.card_congr (Equiv.ofBijective BitVec.toFin
            ⟨fun a b h => BitVec.eq_of_toFin_eq h, fun y => ⟨BitVec.ofFin y, by simp⟩⟩)
        omega
      have heq : xorSpan (bankRows res.1.2.1 (m * s) le_rfl) = H_orth :=
        Finset.eq_of_subset_of_card_le hsub (hcard_H.trans h2m)
      rw [ite_eq_left heq]
  · rw [ite_eq_right hg]; split_ifs <;> norm_num

end QL.MLKEMn256

end
