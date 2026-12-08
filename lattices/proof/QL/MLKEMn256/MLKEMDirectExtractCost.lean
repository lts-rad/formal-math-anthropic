/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectStubCost
public import QL.MLKEMn256.MLKEMDirectExtractFull
import QL.Tactic.Kernel.Le

/-!
# Concrete `Crypto.Lang` Runtime Bounds for `M_stub` and `mlkemFullExtractStmt` (ML-KEM-512 / 768 / 1024)

Proves:
1. **`mlkemDirectFullSolverMain_stage2_replace_runtime_le`**: single-hole `stage2` replacement
   comparing `M(stage2, extract)` directly against the closed classical baseline
   `M_classical := M(.skip, extract)` while tracking ALL FOUR exact environment fields
   `E_s2.R`, `E_s2.W`, `E_s2.Q`, and `E_s2.top = .lit (mlkemStubTopBase ...)`.
2. **`kernel_le`-verified concrete runtime bounds** (`code.overhead + (Prog.wt 256 + Prog.wt d) + cost`)
   for `M_classical` (`stage2 = .skip`, `extract = mlkemFullExtractStmt`) and `M_stub`
   (`stage2 = .skip`, `extract = .skip`) across all three FIPS 203 ML-KEM parameter sets
   (ML-KEM-512, ML-KEM-768, ML-KEM-1024) at full mathematically-sufficient parameters
   (`cap = (2 * d + 1) * 256`, `k = (2 * d + 1)^2 * 128`), for both the high-precision
   layer-recovery (`s = 28 / 29 / 30`) and tensor-8 (`s = 28 / 28 / 28`) bank sizes:
   - **ML-KEM-512** (`d = 2, R_bank = 89600, cap = 1280, k = 3200, R_norm = 1785`):
     `M_classical ≤ 2 ^ 65`, `M_stub ≤ 2 ^ 35`
   - **ML-KEM-768** (`d = 3, R_bank = 181888 / 175616, cap = 1792, k = 6272, R_norm = 1775`):
     `M_classical ≤ 2 ^ 69`, `M_stub ≤ 2 ^ 37`
   - **ML-KEM-1024** (`d = 4, R_bank = 311040 / 290304, cap = 2304, k = 10368, R_norm = 2215`):
     `M_classical ≤ 2 ^ 72`, `M_stub ≤ 2 ^ 38`
3. **End-to-end `stage2` plug-in corollaries** (`mlkem{512,768,1024}_directFullSolver_runtime_le_of_stage2`
   and `tensor8` variants): directly bound the total runtime of `mlkemDirectFullSolverMain` with
   `mlkemFullExtractStmt` given any symbolic `(stage2.code E_s2).overhead + stage2.cost ≤ C_s2` bound.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm Crypto.Quantum QL
open scoped Classical

/-! ## 1. Exact `E_s2.top` Base Offset & Single-Hole `stage2` Replacement Lemma -/

/-- Memory top offset after all 10 `letW` declarations inside `mlkemDirectFullSolverMain`. -/
@[expose] def mlkemStubTopBase (d g K R_gf2 W_gf2 q_meas : ℕ) : ℕ :=
  mlkemStubMeasBase d + q_meas + R_gf2 * W_gf2 +
    (d * 256) * (d * 256) + (d * 256) * (d * 256) +
    g * (d * 256) + d * 256 + K * (d * 256)

private lemma envW_zero_vec' {R W : Lang.Ctx} (E : Env) (n t : ℕ) (ht : E.top = .lit t)
    (z : Sz R W (Shape.vec n .one).size) (hz : z.e.erase E = .lit n) :
    ((Exp.zero (R := R) (W := W) (.vec n .one) z).envW E).W = .mem (.lit t) :: E.W ∧
    ((Exp.zero (R := R) (W := W) (.vec n .one) z).envW E).top = .lit (t + n) ∧
    ((Exp.zero (R := R) (W := W) (.vec n .one) z).envW E).Q = E.Q := by
  simp only [Exp.envW, Exp.alloc, Exp.loc, ht, hz, true_and, and_true]
  cases n <;> rfl

private lemma env_top_layout_mlkem' (d g K R R_gf2 W_gf2 q : ℕ)
    (hd : 1 ≤ d) (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen d) .one)] [.data (.vec q .one)] [.vec 0 .one])
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords d) .one), .data (.vec q .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec (g * (d * 256)) .one),
       .data (.vec (d * 256) .one),
       .data (.vec (K * (d * 256)) .one)] []) :
    let E0 := (mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q hd hR_gf2 hW_gf2 stage2 extract).layout.env 0 [.vec 0 .one]
    E0.top = .lit (mlkemFullPubKeyWords d + mlkemFullSecretWords d) ∧ E0.Q = [.mem (.lit 0)] := by
  have hpk_pos : 0 < mlkemFullPubKeyWords d := by unfold mlkemFullPubKeyWords; omega
  have hsk_pos : 0 < mlkemFullSecretWords d := by unfold mlkemFullSecretWords; omega
  dsimp only [mlkemDirectFullSolverMain, Layout.env, Homes.load, Home.load]
  simp only [Home.far, LenExpr.arith, Asm.Arith.mkAdd, Arith.ofAOp, Nat.zero_add,
    List.map_cons, List.map_nil, and_true]
  rcases Nat.exists_eq_succ_of_ne_zero hpk_pos.ne' with ⟨a, ha⟩
  rcases Nat.exists_eq_succ_of_ne_zero hsk_pos.ne' with ⟨b, hb⟩
  simp [ha, hb, Crypto.Lang.operand]

private lemma slots_env_single_with_top {R W : Lang.Ctx} {Q : List Lang.Shape}
    {k1 k2 : Lang.Kind} {s3 : Lang.Shape}
    (E : Env) (r : Lang.Src R W k1) (w : Lang.Place R W W k2) (q : Lang.Wires R W Q s3)
    (a b t : ℕ)
    (hr : r.erase E = Access.mk (Loc.mem (Operand.lit a)) (.lit 0))
    (hw : w.erase E E.W = Access.mk (Loc.mem (Operand.lit b)) (.lit 0))
    (hq : q.erase E = Access.mk (Loc.mem (Operand.lit 0)) (.lit 0))
    (htop : E.top = .lit t) :
    let σ : Lang.Actuals R W Q [k1] [k2] [s3] := ⟨.cons r .nil, .cons w .nil, .cons q .nil⟩
    ((σ.slots E).env E).R = [Loc.mem (Operand.lit a)] ∧
    ((σ.slots E).env E).W = [Loc.mem (Operand.lit b)] ∧
    ((σ.slots E).env E).Q = [Loc.mem (Operand.lit 0)] ∧
    ((σ.slots E).env E).top = .lit t := by
  have hw' : w.path.erase E (w.v.loc E.W) = Access.mk (Loc.mem (Operand.lit b)) (.lit 0) := hw
  have hq' : q.path.erase E (E.pointer q.v) = Access.mk (Loc.mem (Operand.lit 0)) (.lit 0) := hq
  simp [Actuals.slots, Actuals.once, LoopArgs.slotsWith, Slots.env, Args.toList, Args.map,
    ReadArg.erase, PlaceArg.erase, WireArg.erase, Walk.erase, mapSlots, Slot.loc, hr, hw', hq',
    Access.bind, htop]

/-- Single-hole `stage2` replacement lemma for any 5-statement sequential body
`s1; s2; invoke σ2 stage2; invoke σ3 extract; s5`: keeps `extract` fixed and replaces ONLY
`stage2` by `.skip`. -/
theorem stmt_seq5_replace_stage2_le {Ω Ξ : Type} {Θ : QSig Ω Ξ}
    {R W R2 W2 R3 W3 : Lang.Ctx} {Q Q2 Q3 : List Lang.Shape}
    (s1 s2 s5 : Stmt Θ R W Q)
    (σ2 : Lang.Actuals R W Q R2 W2 Q2) (h2 : ∀ r w, σ2.Apart r w)
    (σ3 : Lang.Actuals R W Q R3 W3 Q3) (h3 : ∀ r w, σ3.Apart r w)
    (stage2 : Stmt Θ R2 W2 Q2) (extract : Stmt Θ R3 W3 Q3)
    (E : Env) (B : Bounds) (p : Prices Ω Ξ) :
    let body := s1.seq (s2.seq ((Stmt.invoke σ2 h2 stage2).seq ((Stmt.invoke σ3 h3 extract).seq s5)))
    let base := s1.seq (s2.seq ((Stmt.invoke σ2 h2 .skip).seq ((Stmt.invoke σ3 h3 extract).seq s5)))
    let E2 := (σ2.slots E).env E
    ((body.code E).length ≤ (base.code E).length + (stage2.code E2).length ∧
     (body.code E).pool ⊆ (base.code E).pool ∪ (stage2.code E2).pool) ∧
    body.cost p E B = base.cost p E B + stage2.cost p E2 B := by
  intro body base E2
  refine ⟨?_, ?_⟩
  · have hs2 := stmt_invoke_replace_le σ2 h2 stage2 .skip E
      (stage2.code E2).length (stage2.code E2).pool (code_replace_skip _)
    have h235 := code_seq_left_replace_le _ _ (((Stmt.invoke σ3 h3 extract).seq s5).code E) _ _
      hs2.1 hs2.2
    have h2' := code_seq_right_replace_le (s2.code E) _ _ _ _ h235.1 h235.2
    exact code_seq_right_replace_le (s1.code E) _ _ _ _ h2'.1 h2'.2
  · simp only [body, base, E2, Stmt.cost]
    omega

private theorem stmt_seq5_replace_stage2_single_env {Ω Ξ : Type} {Θ : QSig Ω Ξ}
    {R W R3 W3 : Lang.Ctx} {Q Q3 : List Lang.Shape}
    {k1 k2 : Lang.Kind} {s3 : Lang.Shape}
    (s1 s2 s5 : Stmt Θ R W Q)
    (r2 : Lang.Src R W k1) (w2 : Lang.Place R W W k2) (q2 : Lang.Wires R W Q s3)
    (h2 : ∀ r w, (⟨.cons r2 .nil, .cons w2 .nil, .cons q2 .nil⟩ :
      Lang.Actuals R W Q [k1] [k2] [s3]).Apart r w)
    (σ3 : Lang.Actuals R W Q R3 W3 Q3) (h3 : ∀ r w, σ3.Apart r w)
    (stage2 : Stmt Θ [k1] [k2] [s3]) (extract : Stmt Θ R3 W3 Q3)
    (E : Env) (B : Bounds) (p : Prices Ω Ξ)
    (a b t : ℕ)
    (hr : r2.erase E = Access.mk (Loc.mem (Operand.lit a)) (.lit 0))
    (hw : w2.erase E E.W = Access.mk (Loc.mem (Operand.lit b)) (.lit 0))
    (hq : q2.erase E = Access.mk (Loc.mem (Operand.lit 0)) (.lit 0))
    (htop : E.top = .lit t) :
    let σ2 : Lang.Actuals R W Q [k1] [k2] [s3] := ⟨.cons r2 .nil, .cons w2 .nil, .cons q2 .nil⟩
    ∃ (E_s2 : Env) (B_s2 : Bounds),
      E_s2.R = [.mem (.lit a)] ∧ E_s2.W = [.mem (.lit b)] ∧
      E_s2.Q = [.mem (.lit 0)] ∧ E_s2.top = .lit t ∧
      ((((s1.seq (s2.seq ((Stmt.invoke σ2 h2 stage2).seq ((Stmt.invoke σ3 h3 extract).seq s5)))).code E).length ≤
          ((s1.seq (s2.seq ((Stmt.invoke σ2 h2 .skip).seq ((Stmt.invoke σ3 h3 extract).seq s5)))).code E).length +
            (stage2.code E_s2).length ∧
        ((s1.seq (s2.seq ((Stmt.invoke σ2 h2 stage2).seq ((Stmt.invoke σ3 h3 extract).seq s5)))).code E).pool ⊆
          ((s1.seq (s2.seq ((Stmt.invoke σ2 h2 .skip).seq ((Stmt.invoke σ3 h3 extract).seq s5)))).code E).pool ∪
            (stage2.code E_s2).pool) ∧
       (s1.seq (s2.seq ((Stmt.invoke σ2 h2 stage2).seq ((Stmt.invoke σ3 h3 extract).seq s5)))).cost p E B =
         (s1.seq (s2.seq ((Stmt.invoke σ2 h2 .skip).seq ((Stmt.invoke σ3 h3 extract).seq s5)))).cost p E B +
           stage2.cost p E_s2 B_s2) := by
  let σ2 : Lang.Actuals R W Q [k1] [k2] [s3] := ⟨.cons r2 .nil, .cons w2 .nil, .cons q2 .nil⟩
  have hslots := slots_env_single_with_top E r2 w2 q2 a b t hr hw hq htop
  have h5 := stmt_seq5_replace_stage2_le s1 s2 s5 σ2 h2 σ3 h3 stage2 extract E B p
  exact ⟨(σ2.slots E).env E, B, hslots.1, hslots.2.1, hslots.2.2.1, hslots.2.2.2, h5.1, h5.2⟩

/-- **Single-Hole `stage2` Runtime Reduction for `mlkemDirectFullSolverMain`**:
For ANY `stage2` and ANY `extract`, reduces the total `Crypto.Lang.Main` runtime
`M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost p` directly to the closed classical
baseline `M_classical := mlkemDirectFullSolverMain ... .skip extract` plus
`(stage2.code E_s2).overhead + stage2.cost p E_s2 B_s2`, while tracking ALL FOUR exact
environment fields `E_s2.R`, `E_s2.W`, `E_s2.Q`, and `E_s2.top = .lit (mlkemStubTopBase ...)`. -/
theorem mlkemDirectFullSolverMain_stage2_replace_runtime_le (d g K R R_gf2 W_gf2 q_meas : ℕ)
    (hd : 1 ≤ d) (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen d) .one)] [.data (.vec q_meas .one)] [.vec 0 .one])
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords d) .one), .data (.vec q_meas .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec (g * (d * 256)) .one),
       .data (.vec (d * 256) .one),
       .data (.vec (K * (d * 256)) .one)] [])
    (p : Prices (Adjoin Empty) Empty) :
    let M := mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q_meas hd hR_gf2 hW_gf2 stage2 extract
    let M_classical := mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q_meas hd hR_gf2 hW_gf2 .skip extract
    ∃ (E_s2 : Env) (B_s2 : Bounds),
      E_s2.R = [.mem (.lit (mlkemStubBitsBase d))] ∧
      E_s2.W = [.mem (.lit (mlkemStubMeasBase d))] ∧
      E_s2.Q = [.mem (.lit 0)] ∧
      E_s2.top = .lit (mlkemStubTopBase d g K R_gf2 W_gf2 q_meas) ∧
      M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost p ≤
        M_classical.code.overhead + (Prog.wt 256 + Prog.wt d) + M_classical.cost p +
        (stage2.code E_s2).overhead + stage2.cost p E_s2 B_s2 := by
  intro M M_classical
  have peel : ∀ {R W : Lang.Ctx} {Q : List Lang.Shape} {k : Lang.Kind}
      {e : Lang.Exp R W k} {s s₀ : Stmt Arity.empty.withCoin.qsig R (k :: W) Q}
      {E : Env} {B : Bounds} {L : ℕ} {P : Pool} {C : ℕ},
      (((s.code (e.envW E)).length ≤ (s₀.code (e.envW E)).length + L ∧
        (s.code (e.envW E)).pool ⊆ (s₀.code (e.envW E)).pool ∪ P) ∧
        s.cost p (e.envW E) (B.push e.stack) = s₀.cost p (e.envW E) (B.push e.stack) + C) →
      (((Stmt.letW e s).code E).length ≤ ((Stmt.letW e s₀).code E).length + L ∧
        ((Stmt.letW e s).code E).pool ⊆ ((Stmt.letW e s₀).code E).pool ∪ P) ∧
        (Stmt.letW e s).cost p E B = (Stmt.letW e s₀).cost p E B + C := by
    intro R W Q k e s s₀ E B L P C ⟨h1, h2⟩
    refine ⟨stmt_letW_replace_le e s s₀ E L P h1, ?_⟩
    simp only [Stmt.cost]; omega
  have hcore : ∃ (E_s2 : Env) (B_s2 : Bounds),
      E_s2.R = [.mem (.lit (mlkemStubBitsBase d))] ∧
      E_s2.W = [.mem (.lit (mlkemStubMeasBase d))] ∧
      E_s2.Q = [.mem (.lit 0)] ∧
      E_s2.top = .lit (mlkemStubTopBase d g K R_gf2 W_gf2 q_meas) ∧
      (((M.body.code (M.layout.env 0 [.vec 0 .one])).length ≤
          (M_classical.body.code (M.layout.env 0 [.vec 0 .one])).length + (stage2.code E_s2).length ∧
        (M.body.code (M.layout.env 0 [.vec 0 .one])).pool ⊆
          (M_classical.body.code (M.layout.env 0 [.vec 0 .one])).pool ∪ (stage2.code E_s2).pool) ∧
       M.body.cost p (M.layout.env 0 [.vec 0 .one]) (M.layout.bounds 0 [.vec 0 .one]) =
         M_classical.body.cost p (M.layout.env 0 [.vec 0 .one]) (M.layout.bounds 0 [.vec 0 .one]) +
           stage2.cost p E_s2 B_s2) := by
    have peelE : ∀ {R W : Lang.Ctx} {Q : List Lang.Shape} {k : Lang.Kind}
        {e : Lang.Exp R W k} {s s₀ : Stmt Arity.empty.withCoin.qsig R (k :: W) Q}
        {E : Env} {B : Bounds},
        (∃ (E_s2 : Env) (B_s2 : Bounds),
          E_s2.R = [.mem (.lit (mlkemStubBitsBase d))] ∧
          E_s2.W = [.mem (.lit (mlkemStubMeasBase d))] ∧
          E_s2.Q = [.mem (.lit 0)] ∧
          E_s2.top = .lit (mlkemStubTopBase d g K R_gf2 W_gf2 q_meas) ∧
          (((s.code (e.envW E)).length ≤ (s₀.code (e.envW E)).length + (stage2.code E_s2).length ∧
            (s.code (e.envW E)).pool ⊆ (s₀.code (e.envW E)).pool ∪ (stage2.code E_s2).pool) ∧
           s.cost p (e.envW E) (B.push e.stack) = s₀.cost p (e.envW E) (B.push e.stack) +
             stage2.cost p E_s2 B_s2)) →
        ∃ (E_s2 : Env) (B_s2 : Bounds),
          E_s2.R = [.mem (.lit (mlkemStubBitsBase d))] ∧
          E_s2.W = [.mem (.lit (mlkemStubMeasBase d))] ∧
          E_s2.Q = [.mem (.lit 0)] ∧
          E_s2.top = .lit (mlkemStubTopBase d g K R_gf2 W_gf2 q_meas) ∧
          ((((Stmt.letW e s).code E).length ≤ ((Stmt.letW e s₀).code E).length + (stage2.code E_s2).length ∧
            ((Stmt.letW e s).code E).pool ⊆ ((Stmt.letW e s₀).code E).pool ∪ (stage2.code E_s2).pool) ∧
           (Stmt.letW e s).cost p E B = (Stmt.letW e s₀).cost p E B +
             stage2.cost p E_s2 B_s2) := by
      rintro R W Q k e s s₀ E B ⟨E2, B2, hR2, hW2, hQ2, ht2, h⟩
      exact ⟨E2, B2, hR2, hW2, hQ2, ht2, peel h⟩
    have hE0 := env_top_layout_mlkem' d g K R R_gf2 W_gf2 q_meas hd hR_gf2 hW_gf2 stage2 extract
    have hE0_top : (M.layout.env 0 [.vec 0 .one]).top = .lit (mlkemFullPubKeyWords d + mlkemFullSecretWords d) := hE0.1
    have hE0_Q : (M.layout.env 0 [.vec 0 .one]).Q = [.mem (.lit 0)] := hE0.2
    have hW_step : ∀ {R W : Lang.Ctx} (E : Env) (n : ℕ) (z : Sz R W (Shape.vec n .one).size),
        ((Exp.zero (R := R) (W := W) (.vec n .one) z).envW E).W = .mem E.top :: E.W := fun _ _ _ => rfl
    have htop_step : ∀ {R W : Lang.Ctx} (E : Env) (n t : ℕ) (z : Sz R W (Shape.vec n .one).size),
        E.top = .lit t → z.e.erase E = .lit n →
        ((Exp.zero (R := R) (W := W) (.vec n .one) z).envW E).top = .lit (t + n) :=
      fun E n t z ht hz => (envW_zero_vec' E n t ht z hz).2.1
    have hQ_step : ∀ {R W : Lang.Ctx} (E : Env) (n : ℕ) (z : Sz R W (Shape.vec n .one).size),
        ((Exp.zero (R := R) (W := W) (.vec n .one) z).envW E).Q = E.Q := fun _ _ _ => rfl
    change ∃ (E_s2 : Env) (B_s2 : Bounds),
      E_s2.R = [.mem (.lit (mlkemStubBitsBase d))] ∧
      E_s2.W = [.mem (.lit (mlkemStubMeasBase d))] ∧
      E_s2.Q = [.mem (.lit 0)] ∧
      E_s2.top = .lit (mlkemStubTopBase d g K R_gf2 W_gf2 q_meas) ∧
      ((((mlkemDirectFullSolverBody d g K R R_gf2 W_gf2 q_meas hd hR_gf2 hW_gf2 stage2 extract).code _).length ≤ _ ∧ _) ∧ _)
    unfold mlkemDirectFullSolverBody
    refine peelE <| peelE <| peelE <| peelE <| peelE <| peelE <| peelE <| peelE <| peelE <| peelE ?_
    refine stmt_seq5_replace_stage2_single_env _ _ _ _ _ _ _ _ _ stage2 extract _ _ p
      (mlkemStubBitsBase d) (mlkemStubMeasBase d) (mlkemStubTopBase d g K R_gf2 W_gf2 q_meas)
      ?_ ?_ ?_ ?_
    · simp only [Src.erase, Lang.Place.erase, Path.erase, Var.loc, hW_step]
      rw [htop_step _ _ _ _ (htop_step _ _ _ _ hE0_top (by simp [Ix.erase])) (by simp [Ix.erase])]
      rfl
    · simp only [Lang.Place.erase, Path.erase, Var.loc, hW_step]
      rw [htop_step _ _ _ _ (htop_step _ _ _ _ (htop_step _ _ _ _ hE0_top (by simp [Ix.erase])) (by simp [Ix.erase])) (by simp [Ix.erase])]
      rfl
    · simp only [Wires.erase, Path.erase, Var.loc, Env.pointer, hQ_step, hE0_Q]; rfl
    · unfold mlkemStubTopBase mlkemStubMeasBase mlkemStubBitsBase
      repeat (refine htop_step _ _ _ _ ?_ (by simp [Ix.erase]))
      exact hE0_top
  rcases hcore with ⟨E_s2, B_s2, hR2, hW2, hQ2, ht2, hlenpool, hcost⟩
  have hseq := code_seq_left_replace_le _ _ (M.result.ret (M.layout.env 0 [.vec 0 .one])).code _ _
    hlenpool.1 hlenpool.2
  have hwrap := block_andThen_replace_le (M.layout.block 0) _ _ _ _ hseq.1 hseq.2
  have hov_all := code_overhead_of_len_pool_le _ _ _ _ hwrap.1 hwrap.2
  have hM_ov : M.code.overhead ≤ M_classical.code.overhead + (stage2.code E_s2).overhead := by
    have hm1 : M.code = (M.layout.block 0).andThen
        ((M.body.code (M.layout.env 0 [.vec 0 .one])).seq
          (M.result.ret (M.layout.env 0 [.vec 0 .one])).code) := rfl
    have hm2 : M_classical.code = (M.layout.block 0).andThen
        ((M_classical.body.code (M.layout.env 0 [.vec 0 .one])).seq
          (M.result.ret (M.layout.env 0 [.vec 0 .one])).code) := rfl
    rw [hm1, hm2]
    simp only [Code.overhead] at hov_all ⊢
    omega
  have hM_cost : M.cost p = M_classical.cost p + stage2.cost p E_s2 B_s2 := by
    simp only [Main.cost]
    have hwrap_eq : M.layout.wrapCost 0 [.vec 0 .one] M.result =
        M_classical.layout.wrapCost 0 [.vec 0 .one] M_classical.result := rfl
    have hbody_eq : M_classical.body.cost p (M.layout.env 0 [.vec 0 .one]) (M.layout.bounds 0 [.vec 0 .one]) =
        M_classical.body.cost p (M_classical.layout.env 0 [.vec 0 .one]) (M_classical.layout.bounds 0 [.vec 0 .one]) := rfl
    omega
  exact ⟨E_s2, B_s2, hR2, hW2, hQ2, ht2, by omega⟩

/-! ## 2. Concrete FIPS 203 `M_classical` and `M_stub` Definitions -/

/-- Closed classical `Crypto.Lang.Main` baseline (`stage2 = .skip`, `extract = mlkemFullExtractStmt`). -/
abbrev mlkemDirectClassicalMain (d R_bank cap k R_norm : ℕ)
    (hd : 1 ≤ d) (hk : k ≤ (2 * d + 1) * (2 * d + 1) * 128) :
    Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords d) :=
  mlkemDirectFullSolverMain d 1 0 R_norm 1 1
    (14 * (R_bank * ((2 * d + 1) * (2 * d + 1) * 128)))
    hd (by decide) (by decide) .skip (mlkemFullExtractStmt d R_bank cap k R_norm hd hk)

/-- Closed `.skip / .skip` stub `Crypto.Lang.Main` (`stage2 = .skip`, `extract = .skip`). -/
abbrev mlkemDirectStubMain (d R_bank R_norm : ℕ) (hd : 1 ≤ d) :
    Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords d) :=
  mlkemDirectFullSolverMain d 1 0 R_norm 1 1
    (14 * (R_bank * ((2 * d + 1) * (2 * d + 1) * 128)))
    hd (by decide) (by decide) .skip .skip

/-! ## 3. `kernel_le`-Verified Concrete Runtime Bounds for `M_classical` (ML-KEM-512 / 768 / 1024) -/

/-- **ML-KEM-512 Classical Baseline (`M_classical`) Runtime Bound (`≤ 2 ^ 65`)**:
`d = 2, u = 5, R_bank = (5 * 5 * 128) * 28 = 89,600, cap = 5 * 256 = 1,280, k = 5 * 5 * 128 = 3,200, R_norm = 1,785`
(matches both `val_mlkem512Layer_full_span_ge` and `val_mlkemTensor8Layer_full_span_ge`). -/
theorem mlkem512_directClassical_runtime_le :
    let M := mlkemDirectClassicalMain 2 ((5 * 5 * 128) * 28) (5 * 256) (5 * 5 * 128) 1785
      (by decide) (by decide)
    M.code.overhead + (Prog.wt 256 + Prog.wt 2) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 65 := by
  intro M
  have h1 : M.code.overhead ≤ 2 ^ 14 := by kernel_le
  have h2 : Prog.wt 256 + Prog.wt 2 ≤ 10 := by kernel_le
  have h3 : M.cost Arity.empty.withCoin.prices ≤ 2 ^ 65 - 2 ^ 15 := by kernel_le
  omega

/-- **ML-KEM-768 Classical Baseline (`M_classical`, `s = 29` layer-recovery bank) Runtime Bound (`≤ 2 ^ 69`)**:
`d = 3, u = 7, R_bank = (7 * 7 * 128) * 29 = 181,888, cap = 7 * 256 = 1,792, k = 7 * 7 * 128 = 6,272, R_norm = 1,775`
(matches `val_mlkem768Layer_full_span_ge`). -/
theorem mlkem768_directClassical_runtime_le :
    let M := mlkemDirectClassicalMain 3 ((7 * 7 * 128) * 29) (7 * 256) (7 * 7 * 128) 1775
      (by decide) (by decide)
    M.code.overhead + (Prog.wt 256 + Prog.wt 3) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 69 := by
  intro M
  have h1 : M.code.overhead ≤ 2 ^ 14 := by kernel_le
  have h2 : Prog.wt 256 + Prog.wt 3 ≤ 10 := by kernel_le
  have h3 : M.cost Arity.empty.withCoin.prices ≤ 2 ^ 69 - 2 ^ 15 := by kernel_le
  omega

/-- **ML-KEM-768 Classical Baseline (`M_classical`, `s = 28` tensor-8 bank) Runtime Bound (`≤ 2 ^ 69`)**:
`d = 3, u = 7, R_bank = (7 * 7 * 128) * 28 = 175,616, cap = 7 * 256 = 1,792, k = 7 * 7 * 128 = 6,272, R_norm = 1,775`
(matches `val_mlkemTensor8Layer_full_span_ge`). -/
theorem mlkem768_tensor8_directClassical_runtime_le :
    let M := mlkemDirectClassicalMain 3 ((7 * 7 * 128) * 28) (7 * 256) (7 * 7 * 128) 1775
      (by decide) (by decide)
    M.code.overhead + (Prog.wt 256 + Prog.wt 3) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 69 := by
  intro M
  have h1 : M.code.overhead ≤ 2 ^ 14 := by kernel_le
  have h2 : Prog.wt 256 + Prog.wt 3 ≤ 10 := by kernel_le
  have h3 : M.cost Arity.empty.withCoin.prices ≤ 2 ^ 69 - 2 ^ 15 := by kernel_le
  omega

/-- **ML-KEM-1024 Classical Baseline (`M_classical`, `s = 30` layer-recovery bank) Runtime Bound (`≤ 2 ^ 72`)**:
`d = 4, u = 9, R_bank = (9 * 9 * 128) * 30 = 311,040, cap = 9 * 256 = 2,304, k = 9 * 9 * 128 = 10,368, R_norm = 2,215`
(matches `val_mlkem1024Layer_full_span_ge`). -/
theorem mlkem1024_directClassical_runtime_le :
    let M := mlkemDirectClassicalMain 4 ((9 * 9 * 128) * 30) (9 * 256) (9 * 9 * 128) 2215
      (by decide) (by decide)
    M.code.overhead + (Prog.wt 256 + Prog.wt 4) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 72 := by
  intro M
  have h1 : M.code.overhead ≤ 2 ^ 14 := by kernel_le
  have h2 : Prog.wt 256 + Prog.wt 4 ≤ 10 := by kernel_le
  have h3 : M.cost Arity.empty.withCoin.prices ≤ 2 ^ 72 - 2 ^ 15 := by kernel_le
  omega

/-- **ML-KEM-1024 Classical Baseline (`M_classical`, `s = 28` tensor-8 bank) Runtime Bound (`≤ 2 ^ 72`)**:
`d = 4, u = 9, R_bank = (9 * 9 * 128) * 28 = 290,304, cap = 9 * 256 = 2,304, k = 9 * 9 * 128 = 10,368, R_norm = 2,215`
(matches `val_mlkemTensor8Layer_full_span_ge`). -/
theorem mlkem1024_tensor8_directClassical_runtime_le :
    let M := mlkemDirectClassicalMain 4 ((9 * 9 * 128) * 28) (9 * 256) (9 * 9 * 128) 2215
      (by decide) (by decide)
    M.code.overhead + (Prog.wt 256 + Prog.wt 4) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 72 := by
  intro M
  have h1 : M.code.overhead ≤ 2 ^ 14 := by kernel_le
  have h2 : Prog.wt 256 + Prog.wt 4 ≤ 10 := by kernel_le
  have h3 : M.cost Arity.empty.withCoin.prices ≤ 2 ^ 72 - 2 ^ 15 := by kernel_le
  omega

/-! ## 4. `kernel_le`-Verified Concrete Runtime Bounds for `M_stub` (ML-KEM-512 / 768 / 1024) -/

/-- **ML-KEM-512 `.skip / .skip` Stub (`M_stub`) Runtime Bound (`≤ 2 ^ 35`)**. -/
theorem mlkem512_directStub_runtime_le :
    let M := mlkemDirectStubMain 2 ((5 * 5 * 128) * 28) 1785 (by decide)
    M.code.overhead + (Prog.wt 256 + Prog.wt 2) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 35 := by
  intro M
  have h1 : M.code.overhead ≤ 2 ^ 11 := by kernel_le
  have h2 : Prog.wt 256 + Prog.wt 2 ≤ 10 := by kernel_le
  have h3 : M.cost Arity.empty.withCoin.prices ≤ 2 ^ 35 - 2 ^ 12 := by kernel_le
  omega

/-- **ML-KEM-768 `.skip / .skip` Stub (`M_stub`, `s = 29`) Runtime Bound (`≤ 2 ^ 37`)**. -/
theorem mlkem768_directStub_runtime_le :
    let M := mlkemDirectStubMain 3 ((7 * 7 * 128) * 29) 1775 (by decide)
    M.code.overhead + (Prog.wt 256 + Prog.wt 3) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 37 := by
  intro M
  have h1 : M.code.overhead ≤ 2 ^ 11 := by kernel_le
  have h2 : Prog.wt 256 + Prog.wt 3 ≤ 10 := by kernel_le
  have h3 : M.cost Arity.empty.withCoin.prices ≤ 2 ^ 37 - 2 ^ 12 := by kernel_le
  omega

/-- **ML-KEM-768 `.skip / .skip` Stub (`M_stub`, `s = 28` tensor-8) Runtime Bound (`≤ 2 ^ 37`)**. -/
theorem mlkem768_tensor8_directStub_runtime_le :
    let M := mlkemDirectStubMain 3 ((7 * 7 * 128) * 28) 1775 (by decide)
    M.code.overhead + (Prog.wt 256 + Prog.wt 3) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 37 := by
  intro M
  have h1 : M.code.overhead ≤ 2 ^ 11 := by kernel_le
  have h2 : Prog.wt 256 + Prog.wt 3 ≤ 10 := by kernel_le
  have h3 : M.cost Arity.empty.withCoin.prices ≤ 2 ^ 37 - 2 ^ 12 := by kernel_le
  omega

/-- **ML-KEM-1024 `.skip / .skip` Stub (`M_stub`, `s = 30`) Runtime Bound (`≤ 2 ^ 38`)**. -/
theorem mlkem1024_directStub_runtime_le :
    let M := mlkemDirectStubMain 4 ((9 * 9 * 128) * 30) 2215 (by decide)
    M.code.overhead + (Prog.wt 256 + Prog.wt 4) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 38 := by
  intro M
  have h1 : M.code.overhead ≤ 2 ^ 11 := by kernel_le
  have h2 : Prog.wt 256 + Prog.wt 4 ≤ 10 := by kernel_le
  have h3 : M.cost Arity.empty.withCoin.prices ≤ 2 ^ 38 - 2 ^ 12 := by kernel_le
  omega

/-- **ML-KEM-1024 `.skip / .skip` Stub (`M_stub`, `s = 28` tensor-8) Runtime Bound (`≤ 2 ^ 38`)**. -/
theorem mlkem1024_tensor8_directStub_runtime_le :
    let M := mlkemDirectStubMain 4 ((9 * 9 * 128) * 28) 2215 (by decide)
    M.code.overhead + (Prog.wt 256 + Prog.wt 4) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 38 := by
  intro M
  have h1 : M.code.overhead ≤ 2 ^ 11 := by kernel_le
  have h2 : Prog.wt 256 + Prog.wt 4 ≤ 10 := by kernel_le
  have h3 : M.cost Arity.empty.withCoin.prices ≤ 2 ^ 38 - 2 ^ 12 := by kernel_le
  omega

/-! ## 5. Direct Plug-In Runtime Corollaries Combining Arbitrary `stage2` with `mlkemFullExtractStmt` -/

/-- **ML-KEM-512 Full-Solver Runtime Reduction (`≤ 2 ^ 65 + C_s2`)**:
for ANY `stage2` whose `(stage2.code E_s2).overhead + stage2.cost ... ≤ C_s2` on the exact
environment `(mlkemStubBitsBase 2, mlkemStubMeasBase 2, 0, mlkemStubTopBase ...)`, the complete
4-stage `mlkemDirectFullSolverMain` with `mlkemFullExtractStmt` has total runtime `≤ 2 ^ 65 + C_s2`. -/
theorem mlkem512_directFullSolver_runtime_le_of_stage2 (C_s2 : ℕ)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen 2) .one)]
      [.data (.vec (14 * (((5 * 5 * 128) * 28) * ((2 * 2 + 1) * (2 * 2 + 1) * 128))) .one)]
      [.vec 0 .one])
    (hstage2 : ∀ (E_s2 : Env) (B_s2 : Bounds),
      E_s2.R = [.mem (.lit (mlkemStubBitsBase 2))] →
      E_s2.W = [.mem (.lit (mlkemStubMeasBase 2))] →
      E_s2.Q = [.mem (.lit 0)] →
      E_s2.top = .lit (mlkemStubTopBase 2 1 0 1 1
        (14 * (((5 * 5 * 128) * 28) * ((2 * 2 + 1) * (2 * 2 + 1) * 128)))) →
      (stage2.code E_s2).overhead + stage2.cost Arity.empty.withCoin.prices E_s2 B_s2 ≤ C_s2) :
    let M := mlkemDirectFullSolverMain 2 1 0 1785 1 1
      (14 * (((5 * 5 * 128) * 28) * ((2 * 2 + 1) * (2 * 2 + 1) * 128)))
      (by decide) (by decide) (by decide) stage2
      (mlkemFullExtractStmt 2 ((5 * 5 * 128) * 28) (5 * 256) (5 * 5 * 128) 1785 (by decide) (by decide))
    M.code.overhead + (Prog.wt 256 + Prog.wt 2) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 65 + C_s2 := by
  intro M
  rcases mlkemDirectFullSolverMain_stage2_replace_runtime_le 2 1 0 1785 1 1
    (14 * (((5 * 5 * 128) * 28) * ((2 * 2 + 1) * (2 * 2 + 1) * 128)))
    (by decide) (by decide) (by decide) stage2
    (mlkemFullExtractStmt 2 ((5 * 5 * 128) * 28) (5 * 256) (5 * 5 * 128) 1785 (by decide) (by decide))
    Arity.empty.withCoin.prices with ⟨E_s2, B_s2, hR, hW, hQ, htop, hle⟩
  have hc := mlkem512_directClassical_runtime_le
  dsimp only [mlkemDirectClassicalMain] at hc
  have hs := hstage2 E_s2 B_s2 hR hW hQ htop
  dsimp only [M]
  omega

/-- **ML-KEM-768 Full-Solver Runtime Reduction (`s = 29`, `≤ 2 ^ 69 + C_s2`)**. -/
theorem mlkem768_directFullSolver_runtime_le_of_stage2 (C_s2 : ℕ)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen 3) .one)]
      [.data (.vec (14 * (((7 * 7 * 128) * 29) * ((2 * 3 + 1) * (2 * 3 + 1) * 128))) .one)]
      [.vec 0 .one])
    (hstage2 : ∀ (E_s2 : Env) (B_s2 : Bounds),
      E_s2.R = [.mem (.lit (mlkemStubBitsBase 3))] →
      E_s2.W = [.mem (.lit (mlkemStubMeasBase 3))] →
      E_s2.Q = [.mem (.lit 0)] →
      E_s2.top = .lit (mlkemStubTopBase 3 1 0 1 1
        (14 * (((7 * 7 * 128) * 29) * ((2 * 3 + 1) * (2 * 3 + 1) * 128)))) →
      (stage2.code E_s2).overhead + stage2.cost Arity.empty.withCoin.prices E_s2 B_s2 ≤ C_s2) :
    let M := mlkemDirectFullSolverMain 3 1 0 1775 1 1
      (14 * (((7 * 7 * 128) * 29) * ((2 * 3 + 1) * (2 * 3 + 1) * 128)))
      (by decide) (by decide) (by decide) stage2
      (mlkemFullExtractStmt 3 ((7 * 7 * 128) * 29) (7 * 256) (7 * 7 * 128) 1775 (by decide) (by decide))
    M.code.overhead + (Prog.wt 256 + Prog.wt 3) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 69 + C_s2 := by
  intro M
  rcases mlkemDirectFullSolverMain_stage2_replace_runtime_le 3 1 0 1775 1 1
    (14 * (((7 * 7 * 128) * 29) * ((2 * 3 + 1) * (2 * 3 + 1) * 128)))
    (by decide) (by decide) (by decide) stage2
    (mlkemFullExtractStmt 3 ((7 * 7 * 128) * 29) (7 * 256) (7 * 7 * 128) 1775 (by decide) (by decide))
    Arity.empty.withCoin.prices with ⟨E_s2, B_s2, hR, hW, hQ, htop, hle⟩
  have hc := mlkem768_directClassical_runtime_le
  dsimp only [mlkemDirectClassicalMain] at hc
  have hs := hstage2 E_s2 B_s2 hR hW hQ htop
  dsimp only [M]
  omega

/-- **ML-KEM-768 Full-Solver Runtime Reduction (`s = 28` tensor-8, `≤ 2 ^ 69 + C_s2`)**. -/
theorem mlkem768_tensor8_directFullSolver_runtime_le_of_stage2 (C_s2 : ℕ)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen 3) .one)]
      [.data (.vec (14 * (((7 * 7 * 128) * 28) * ((2 * 3 + 1) * (2 * 3 + 1) * 128))) .one)]
      [.vec 0 .one])
    (hstage2 : ∀ (E_s2 : Env) (B_s2 : Bounds),
      E_s2.R = [.mem (.lit (mlkemStubBitsBase 3))] →
      E_s2.W = [.mem (.lit (mlkemStubMeasBase 3))] →
      E_s2.Q = [.mem (.lit 0)] →
      E_s2.top = .lit (mlkemStubTopBase 3 1 0 1 1
        (14 * (((7 * 7 * 128) * 28) * ((2 * 3 + 1) * (2 * 3 + 1) * 128)))) →
      (stage2.code E_s2).overhead + stage2.cost Arity.empty.withCoin.prices E_s2 B_s2 ≤ C_s2) :
    let M := mlkemDirectFullSolverMain 3 1 0 1775 1 1
      (14 * (((7 * 7 * 128) * 28) * ((2 * 3 + 1) * (2 * 3 + 1) * 128)))
      (by decide) (by decide) (by decide) stage2
      (mlkemFullExtractStmt 3 ((7 * 7 * 128) * 28) (7 * 256) (7 * 7 * 128) 1775 (by decide) (by decide))
    M.code.overhead + (Prog.wt 256 + Prog.wt 3) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 69 + C_s2 := by
  intro M
  rcases mlkemDirectFullSolverMain_stage2_replace_runtime_le 3 1 0 1775 1 1
    (14 * (((7 * 7 * 128) * 28) * ((2 * 3 + 1) * (2 * 3 + 1) * 128)))
    (by decide) (by decide) (by decide) stage2
    (mlkemFullExtractStmt 3 ((7 * 7 * 128) * 28) (7 * 256) (7 * 7 * 128) 1775 (by decide) (by decide))
    Arity.empty.withCoin.prices with ⟨E_s2, B_s2, hR, hW, hQ, htop, hle⟩
  have hc := mlkem768_tensor8_directClassical_runtime_le
  dsimp only [mlkemDirectClassicalMain] at hc
  have hs := hstage2 E_s2 B_s2 hR hW hQ htop
  dsimp only [M]
  omega

/-- **ML-KEM-1024 Full-Solver Runtime Reduction (`s = 30`, `≤ 2 ^ 72 + C_s2`)**. -/
theorem mlkem1024_directFullSolver_runtime_le_of_stage2 (C_s2 : ℕ)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen 4) .one)]
      [.data (.vec (14 * (((9 * 9 * 128) * 30) * ((2 * 4 + 1) * (2 * 4 + 1) * 128))) .one)]
      [.vec 0 .one])
    (hstage2 : ∀ (E_s2 : Env) (B_s2 : Bounds),
      E_s2.R = [.mem (.lit (mlkemStubBitsBase 4))] →
      E_s2.W = [.mem (.lit (mlkemStubMeasBase 4))] →
      E_s2.Q = [.mem (.lit 0)] →
      E_s2.top = .lit (mlkemStubTopBase 4 1 0 1 1
        (14 * (((9 * 9 * 128) * 30) * ((2 * 4 + 1) * (2 * 4 + 1) * 128)))) →
      (stage2.code E_s2).overhead + stage2.cost Arity.empty.withCoin.prices E_s2 B_s2 ≤ C_s2) :
    let M := mlkemDirectFullSolverMain 4 1 0 2215 1 1
      (14 * (((9 * 9 * 128) * 30) * ((2 * 4 + 1) * (2 * 4 + 1) * 128)))
      (by decide) (by decide) (by decide) stage2
      (mlkemFullExtractStmt 4 ((9 * 9 * 128) * 30) (9 * 256) (9 * 9 * 128) 2215 (by decide) (by decide))
    M.code.overhead + (Prog.wt 256 + Prog.wt 4) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 72 + C_s2 := by
  intro M
  rcases mlkemDirectFullSolverMain_stage2_replace_runtime_le 4 1 0 2215 1 1
    (14 * (((9 * 9 * 128) * 30) * ((2 * 4 + 1) * (2 * 4 + 1) * 128)))
    (by decide) (by decide) (by decide) stage2
    (mlkemFullExtractStmt 4 ((9 * 9 * 128) * 30) (9 * 256) (9 * 9 * 128) 2215 (by decide) (by decide))
    Arity.empty.withCoin.prices with ⟨E_s2, B_s2, hR, hW, hQ, htop, hle⟩
  have hc := mlkem1024_directClassical_runtime_le
  dsimp only [mlkemDirectClassicalMain] at hc
  have hs := hstage2 E_s2 B_s2 hR hW hQ htop
  dsimp only [M]
  omega

/-- **ML-KEM-1024 Full-Solver Runtime Reduction (`s = 28` tensor-8, `≤ 2 ^ 72 + C_s2`)**. -/
theorem mlkem1024_tensor8_directFullSolver_runtime_le_of_stage2 (C_s2 : ℕ)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen 4) .one)]
      [.data (.vec (14 * (((9 * 9 * 128) * 28) * ((2 * 4 + 1) * (2 * 4 + 1) * 128))) .one)]
      [.vec 0 .one])
    (hstage2 : ∀ (E_s2 : Env) (B_s2 : Bounds),
      E_s2.R = [.mem (.lit (mlkemStubBitsBase 4))] →
      E_s2.W = [.mem (.lit (mlkemStubMeasBase 4))] →
      E_s2.Q = [.mem (.lit 0)] →
      E_s2.top = .lit (mlkemStubTopBase 4 1 0 1 1
        (14 * (((9 * 9 * 128) * 28) * ((2 * 4 + 1) * (2 * 4 + 1) * 128)))) →
      (stage2.code E_s2).overhead + stage2.cost Arity.empty.withCoin.prices E_s2 B_s2 ≤ C_s2) :
    let M := mlkemDirectFullSolverMain 4 1 0 2215 1 1
      (14 * (((9 * 9 * 128) * 28) * ((2 * 4 + 1) * (2 * 4 + 1) * 128)))
      (by decide) (by decide) (by decide) stage2
      (mlkemFullExtractStmt 4 ((9 * 9 * 128) * 28) (9 * 256) (9 * 9 * 128) 2215 (by decide) (by decide))
    M.code.overhead + (Prog.wt 256 + Prog.wt 4) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 72 + C_s2 := by
  intro M
  rcases mlkemDirectFullSolverMain_stage2_replace_runtime_le 4 1 0 2215 1 1
    (14 * (((9 * 9 * 128) * 28) * ((2 * 4 + 1) * (2 * 4 + 1) * 128)))
    (by decide) (by decide) (by decide) stage2
    (mlkemFullExtractStmt 4 ((9 * 9 * 128) * 28) (9 * 256) (9 * 9 * 128) 2215 (by decide) (by decide))
    Arity.empty.withCoin.prices with ⟨E_s2, B_s2, hR, hW, hQ, htop, hle⟩
  have hc := mlkem1024_tensor8_directClassical_runtime_le
  dsimp only [mlkemDirectClassicalMain] at hc
  have hs := hstage2 E_s2 B_s2 hR hW hQ htop
  dsimp only [M]
  omega

end QL.MLKEMn256

end
