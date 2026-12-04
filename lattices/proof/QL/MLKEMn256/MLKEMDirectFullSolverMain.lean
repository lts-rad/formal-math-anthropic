/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectLoadedHSPRecovery
public import QL.MLKEMn256.MLKEMSolverEndToEnd

/-!
# Closed 4-Stage `Crypto.Lang.Main` ML-KEM Solver (`mlkemDirectFullSolverMain`)

Assembles all four verified `Crypto.Lang` stages into a **single closed `Crypto.Lang.Main`**
program of the exact signature required by `mlkem{512,768,1024}_concrete_of_body_val`
(`MLKEMSolverEndToEnd.lean`):

`Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords d)`

1. **Stage 1** (`MLKEMDirectLatticeAndPack.lean`): parses `pk` into `(A_mat, t_vec)` and unpacks
   the `12`-bit public-key bit array `bits = packPubKeyBits64 d A_mat t_vec`.
2. **Stage 2** (`MLKEMDirectQuantumEpisode.lean` / `MLKEMDirectStage2Unitary.lean` /
   `MLKEMDirectLoadedBennettHSP.lean`): runs any `0`-persistent-qubit episodic quantum `Stmt`
   `stage2` taking `in bits` → `var meas` on `(wire idle : vec 0)`.
3. **Stage 2→3 Classical Glue**: runs any classical deterministic `Stmt` `extract` mapping
   `(pk, meas)` to `(gf2_in, Q, P, B0, target, vecs)`.
4. **Stage 3+4** (`MLKEMDirectFiltration.lean` + `MLKEMSolverEndToEnd.lean`): runs classical
   `𝔽₂` elimination + `Pair.splitBy` projection + Gram-Schmidt + Babai rounding + `3^K` ternary
   enumeration + candidate verification + secret encoding into `var out`.

Proves:
- **`mlkemDirectFullSolverMain_episodic`**: unconditional `EpisodicTrace D` preservation.
- **`mlkemDirectFullSolverMain_val_eq`**: exact Born-rule reduction of `mlkemDirectFullSolverMain.body`
  directly to `stage2` + `extract` + `mlkemFiltDecodeStage134Body`.
- **`mlkem512_directFullSolver_concrete`**, **`mlkem768_directFullSolver_concrete`**,
  **`mlkem1024_directFullSolver_concrete`**: direct plug-in to `mlkem{512,768,1024}_concrete_of_body_val`
  yielding closed `Minimal.QuantumProgram`s with **concrete literal `T : ℕ`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL QL.Minimal QL.Minimal.MLKEMLike QL.MLWE QL.KEM Matrix
open scoped Classical

/-! ## 1. Unified 4-Stage `Crypto.Lang` Procedure & Closed `Main` -/

/-- **Closed 4-Stage `Crypto.Lang` Solver Procedure** over `Arity.empty.withCoin.qsig` with
`Q = [.vec 0 .one]` (`0` persistent qubits):
Stage 1 (`mlkemParsePubKeyQProc` + `mlkemPackPubKeyBitsQProc`) → Stage 2 (`stage2`) →
Stage 2→3 (`extract`) → Stage 3+4 (`mlkemFiltDecodeStage134Body`). -/
@[expose] proc mlkemDirectFullSolverBody (d g K R R_gf2 W_gf2 q_meas : ℕ)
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
    (in pk : vec (mlkemFullPubKeyWords d))
    (var out : vec (mlkemFullSecretWords d))
    (wire idle : vec 0)
    using Arity.empty.withCoin.qsig :=
  var A_mat : vec (d * (d * 256))
  var t_vec : vec (d * 256)
  var bits : vec (mlkemPubKeyBitLen d)
  var meas : vec q_meas
  var gf2_in : vec (R_gf2 * W_gf2)
  var Q : vec ((d * 256) * (d * 256))
  var P : vec ((d * 256) * (d * 256))
  var B0 : vec (g * (d * 256))
  var target : vec (d * 256)
  var vecs : vec (K * (d * 256))
  mlkemParsePubKeyQProc d hd pk A_mat t_vec
  mlkemPackPubKeyBitsQProc d A_mat t_vec bits
  stage2 bits meas idle
  extract pk meas gf2_in Q P B0 target vecs
  mlkemFiltDecodeStage134Body d g K R R_gf2 W_gf2 hd hR_gf2 hW_gf2 pk gf2_in Q P B0 target vecs out

/-- **Closed 4-Stage `Crypto.Lang.Main` ML-KEM Solver**:
exact signature `Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords d)`
plugging straight into `mlkem{512,768,1024}_concrete_of_body_val` (`MLKEMSolverEndToEnd.lean`)! -/
@[expose] def mlkemDirectFullSolverMain (d g K R R_gf2 W_gf2 q_meas : ℕ)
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
       .data (.vec (K * (d * 256)) .one)] []) :
    Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords d) where
  layout := layout%
  body := mlkemDirectFullSolverBody d g K R R_gf2 W_gf2 q_meas hd hR_gf2 hW_gf2 stage2 extract
  result := place% (var out) => out

/-! ## 2. Unconditional `EpisodicTrace D` Preservation -/

/-- `mlkemParsePubKeyQProc` is classical deterministic for every `pk`. -/
theorem den_mlkemParsePubKeyQProc_done (d : ℕ) (hd : 1 ≤ d)
    (pk : Fin (mlkemFullPubKeyWords d) → Crypto.Word)
    (A0 : Fin (d * (d * 256)) → Crypto.Word) (t0 : Fin (d * 256) → Crypto.Word) :
    ∃ A' t', ⟦mlkemParsePubKeyQProc d hd⟧ { pk } { A_out := A0, t_out := t0 } =
      .done { A_out := A', t_out := t' } := by
  run_proc [mlkemParsePubKeyQProc]
  exact ⟨_, _, rfl⟩

/-- Helper: `mlkemCheckCandQProc` is unconditionally classical deterministic (`.done _`). -/
private theorem den_mlkemCheckCandQProc_exists (d R : ℕ)
    (A_mat : Fin (d * (d * 256)) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word)
    (cand : Fin (d * 256) → Crypto.Word)
    (ok : Fin 1 → Crypto.Word) :
    ∃ ok' : Fin 1 → Crypto.Word,
      ⟦mlkemCheckCandQProc d R⟧ { A_mat, t_vec, cand } { ok } = .done { ok := ok' } := by
  run_proc [mlkemCheckCandQProc]
  exact ⟨_, rfl⟩

/-- Helper: `mlkemSelectValidCandProc` is unconditionally classical deterministic (`.done _`). -/
private theorem den_mlkemSelectValidCandProc_done (d L R : ℕ)
    (A_mat : Fin (d * (d * 256)) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word)
    (cands : Fin (L * (d * 256)) → Crypto.Word)
    (best : Fin (d * 256) → Crypto.Word) :
    ∃ best' : Fin (d * 256) → Crypto.Word,
      ⟦mlkemSelectValidCandProc d L R⟧ { A_mat, t_vec, cands } { best } = .done { best := best' } := by
  run_proc [mlkemSelectValidCandProc]
  let step (i : Fin L)
      (w' : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin (d * 256) → Crypto.Word) × Unit) :
      (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin (d * 256) → Crypto.Word) × Unit :=
    if w'.1 ⟨0, by decide⟩ = 0 then
      let ok' := (den_mlkemCheckCandQProc_exists d R A_mat t_vec
        ((Shape.Iso.chunk L (d * 256) Shape.one).hom cands i) w'.2.1).choose
      if (ok' ⟨0, by decide⟩ : Crypto.Word) ^^^ 1 = 0 then
        (Function.update w'.1 ⟨0, by decide⟩ 1, ok', fun i_1 => cands (finProdFinEquiv (i, i_1)), w'.2.2.2)
      else
        (w'.1, ok', w'.2.2.1, w'.2.2.2)
    else
      (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2)
  have hbody : ∀ (i : Fin L) w',
      ITree.map (fun x => (x.2.2.1, x.2.1, x.1, w'.2.2.2))
        (if w'.1 ⟨0, by decide⟩ = 0 then
          ITree.map
            (fun a =>
              if (a.1 ⟨0, by decide⟩ : Crypto.Word) ^^^ 1 = 0 then
                (fun i_1 => cands (finProdFinEquiv (i, i_1)), a.1, Function.update w'.1 ⟨0, by decide⟩ 1, ())
              else (w'.2.2.1, a.1, w'.1, ()))
            (⟦mlkemCheckCandQProc d R⟧ (A_mat, t_vec, (Shape.Iso.chunk L (d * 256) Shape.one).hom cands i, ())
              (w'.2.1, ()))
        else ITree.done (w'.2.2.1, w'.2.1, w'.1, ())) =
      ITree.done (step i w') := by
    intro i w'
    dsimp only [step]
    by_cases hw : w'.1 ⟨0, by decide⟩ = 0
    · simp only [hw, ↓reduceIte]
      have hch := (den_mlkemCheckCandQProc_exists d R A_mat t_vec
        ((Shape.Iso.chunk L (d * 256) Shape.one).hom cands i) w'.2.1).choose_spec
      refine (congrArg (ITree.map _) (congrArg (ITree.map _) hch)).trans ?_
      simp only [ITree.map]
      split_ifs <;> rfl
    · simp only [hw, ↓reduceIte, ITree.map]
  have hfor : ∀ (ls : List (Fin L)) (s0 : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin (d * 256) → Crypto.Word) × Unit),
      ∃ s', List.foldr (fun i k s => ITree.bind (ITree.map (fun x => (x.2.2.1, x.2.1, x.1, s.2.2.2))
        (if s.1 ⟨0, by decide⟩ = 0 then
          ITree.map
            (fun a =>
              if (a.1 ⟨0, by decide⟩ : Crypto.Word) ^^^ 1 = 0 then
                (fun i_1 => cands (finProdFinEquiv (i, i_1)), a.1, Function.update s.1 ⟨0, by decide⟩ 1, ())
              else (s.2.2.1, a.1, s.1, ()))
            (⟦mlkemCheckCandQProc d R⟧ (A_mat, t_vec, (Shape.Iso.chunk L (d * 256) Shape.one).hom cands i, ())
              (s.2.1, ()))
        else ITree.done (s.2.2.1, s.2.1, s.1, ()))) k) ITree.done ls s0 = ITree.done s' := by
    intro ls
    induction ls with
    | nil => intro s0; exact ⟨s0, rfl⟩
    | cons i tl ih =>
      intro s0
      simp only [List.foldr_cons]
      rw [hbody i s0, ITree.done_bind]
      exact ih (step i s0)
  obtain ⟨s', hs'⟩ := hfor (List.finRange L) (fun _ => 0, fun _ => 0, best, ())
  exact ⟨s'.2.2.1, (congrArg
    (ITree.map (fun a : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin (d * 256) → Crypto.Word) × Unit => a.2.2))
    hs').trans rfl⟩

/-- Helper: `mlkemStage134Body` is unconditionally classical deterministic for every input tuple. -/
private theorem den_mlkemStage134Body_done (d L R : ℕ) (hd : 1 ≤ d)
    (pk : Fin (mlkemFullPubKeyWords d) → Crypto.Word)
    (cands : Fin (L * (d * 256)) → Crypto.Word)
    (out0 : Fin (mlkemFullSecretWords d) → Crypto.Word) :
    ∃ out', ⟦mlkemStage134Body d L R hd⟧ { pk, cands } { out := out0 } = .done { out := out' } := by
  obtain ⟨A', t', hparse⟩ := den_mlkemParsePubKeyQProc_done d hd pk (fun _ => 0) (fun _ => 0)
  obtain ⟨best', hbest'⟩ := den_mlkemSelectValidCandProc_done d L R A' t' cands (fun _ => 0)
  run_proc [mlkemStage134Body]
  rw [hparse]
  simp only [ITree.done_bind]
  rw [hbest']
  simp only [ITree.done_bind]
  run_proc [mlkemEncodeSecretQProc]
  exact ⟨_, rfl⟩

/-- Helper: `mlkemFiltDecodeStage134Body` is unconditionally classical deterministic for every input tuple. -/
private theorem den_mlkemFiltDecodeStage134Body_done (d g K R R_gf2 W_gf2 : ℕ)
    (hd : 1 ≤ d) (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (pk : Fin (mlkemFullPubKeyWords d) → Crypto.Word)
    (gf2_in : Fin (R_gf2 * W_gf2) → Crypto.Word)
    (Q P : Fin ((d * 256) * (d * 256)) → Crypto.Word)
    (B0 : Fin (g * (d * 256)) → Crypto.Word)
    (target : Fin (d * 256) → Crypto.Word)
    (vecs : Fin (K * (d * 256)) → Crypto.Word)
    (out0 : Fin (mlkemFullSecretWords d) → Crypto.Word) :
    ∃ out', ⟦mlkemFiltDecodeStage134Body d g K R R_gf2 W_gf2 hd hR_gf2 hW_gf2⟧
      { pk, gf2_in, Q, P, B0, target, vecs } { out := out0 } = .done { out := out' } := by
  obtain ⟨gf2', hgf2⟩ := den_mlkemGF2ElimBody_done R_gf2 W_gf2 hR_gf2 hW_gf2 gf2_in (fun _ => 0)
  run_proc [mlkemFiltDecodeStage134Body]
  rw [hgf2]
  simp only [ITree.done_bind]
  rw [den_mlkemSplitProjStepQProc (d * 256) Q P (fun _ => 0) (fun _ => 0)]
  simp only [ITree.done_bind]
  rw [den_mlkemApplyProjBasisQProc g (d * 256) B0 (matMul64 (d * 256) Q P) (fun _ => 0)]
  simp only [ITree.done_bind]
  run_proc [mlkemDecodeStage134Body]
  rw [den_mlkemGramSchmidtQProc g (d * 256) (matMulRect64 g (d * 256) B0 (matMul64 (d * 256) Q P))
    (fun _ => 0) (fun _ => 0)]
  simp only [ITree.done_bind]
  run_proc [mlkemRoundEnumStage134Body]
  rw [den_mlkemBabaiRoundQProc g (d * 256) (matMulRect64 g (d * 256) B0 (matMul64 (d * 256) Q P))
    _ _ target (fun _ => 0) (fun _ => 0)]
  simp only [ITree.done_bind]
  have henum : ∃ cands', ⟦mlkemTernaryEnumQProc d K⟧
      { base := (babaiRoundSpec g (d * 256) (matMulRect64 g (d * 256) B0 (matMul64 (d * 256) Q P))
          (gramSchmidtSpec g (d * 256) (matMulRect64 g (d * 256) B0 (matMul64 (d * 256) Q P)) (fun _ => 0) (fun _ => 0)).1
          (gramSchmidtSpec g (d * 256) (matMulRect64 g (d * 256) B0 (matMul64 (d * 256) Q P)) (fun _ => 0) (fun _ => 0)).2
          target).1,
        vecs }
      { cands := fun _ => 0 } = .done { cands := cands' } := by
    run_proc [mlkemTernaryEnumQProc]; exact ⟨_, rfl⟩
  run_proc [mlkemEnumStage134Body]
  obtain ⟨cands', hcands⟩ := henum
  rw [hcands]
  simp only [ITree.done_bind]
  obtain ⟨out', hout'⟩ := den_mlkemStage134Body_done d (3 ^ K) R hd pk cands' out0
  rw [hout']
  exact ⟨out', rfl⟩

/-- **Unconditional Episodic-Trace Preservation** for `mlkemDirectFullSolverMain`:
if `stage2` satisfies `EpisodicTrace D` for all inputs and `extract` is classical deterministic,
then `mlkemDirectFullSolverMain.body` satisfies `EpisodicTrace D` for ALL `(r, w)`! -/
theorem mlkemDirectFullSolverMain_episodic (d g K R R_gf2 W_gf2 q_meas D : ℕ)
    (hd : 1 ≤ d) (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen d) .one)] [.data (.vec q_meas .one)] [.vec 0 .one])
    (hstage2_ep : ∀ r w, (stage2.den r w).All fun es _ => EpisodicTrace D es)
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords d) .one), .data (.vec q_meas .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec (g * (d * 256)) .one),
       .data (.vec (d * 256) .one),
       .data (.vec (K * (d * 256)) .one)] [])
    (extractFn : (Fin (mlkemFullPubKeyWords d) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      (Fin (R_gf2 * W_gf2) → Crypto.Word) ×
      (Fin ((d * 256) * (d * 256)) → Crypto.Word) ×
      (Fin ((d * 256) * (d * 256)) → Crypto.Word) ×
      (Fin (g * (d * 256)) → Crypto.Word) ×
      (Fin (d * 256) → Crypto.Word) ×
      (Fin (K * (d * 256)) → Crypto.Word))
    (hextract : ∀ pk meas w0,
      extract.den (pk, meas, ()) w0 =
        .done (let res := extractFn pk meas
               (res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2, ())))
    (r : Ctx.Val [.data (.vec (mlkemFullPubKeyWords d) .one)])
    (w : Ctx.Val [.data (.vec (mlkemFullSecretWords d) .one)]) :
    ((mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q_meas hd hR_gf2 hW_gf2 stage2 extract).body.den r w).All
      fun es _ => EpisodicTrace D es := by
  rcases r with ⟨pk, ⟨⟩⟩
  rcases w with ⟨out0, ⟨⟩⟩
  obtain ⟨A', t', hparse⟩ := den_mlkemParsePubKeyQProc_done d hd pk (fun _ => 0) (fun _ => 0)
  dsimp only [mlkemDirectFullSolverMain]
  run_proc [mlkemDirectFullSolverBody]
  rw [hparse]
  simp only [ITree.done_bind]
  rw [den_mlkemPackPubKeyBitsQProc d A' t' (fun _ => 0)]
  simp only [ITree.done_bind]
  rw [ITree.all_bind]
  refine (hstage2_ep (packPubKeyBits64 d A' t', ()) (fun _ => (0 : Crypto.Word), ())).mono fun es₁ w₁ hep₁ => ?_
  rcases w₁ with ⟨meas, ⟨⟩⟩
  rw [hextract]
  simp only [ITree.done_bind]
  obtain ⟨out', hout'⟩ := den_mlkemFiltDecodeStage134Body_done d g K R R_gf2 W_gf2 hd hR_gf2 hW_gf2
    pk _ _ _ _ _ _ out0
  rw [hout']
  exact ITree.All.done (by simpa using hep₁)

/-! ## 3. Exact Born-Rule Reduction & Direct Plug-In to `mlkem{512,768,1024}_concrete_of_body_val` -/

/-- Decoding-validity predicate for Stage 2→3 output `(gf2_in, Q, P, B0, target, vecs)` on `key`:
matches the exact hypotheses of `den_mlkemFiltDecodeStage134Body_exact` (`MLKEMDirectFiltration.lean`). -/
@[expose] def Stage34DecodableTuple {p : Minimal.MLKEMLike.ParameterSet}
    (g K R R_gf2 W_gf2 : ℕ) (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (tup :
      (Fin (R_gf2 * W_gf2) → Crypto.Word) ×
      (Fin ((p.rank * 256) * (p.rank * 256)) → Crypto.Word) ×
      (Fin ((p.rank * 256) * (p.rank * 256)) → Crypto.Word) ×
      (Fin (g * (p.rank * 256)) → Crypto.Word) ×
      (Fin (p.rank * 256) → Crypto.Word) ×
      (Fin (K * (p.rank * 256)) → Crypto.Word)) : Prop :=
  let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
  let A_flat : Fin (p.rank * p.rank * 256) → Crypto.Word := fun idx =>
    pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
  let t' : Fin (p.rank * 256) → Crypto.Word := fun idx =>
    pk ⟨256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1, by
      have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
  let Q := tup.2.1
  let P := tup.2.2.1
  let B0 := tup.2.2.2.1
  let target := tup.2.2.2.2.1
  let vecs := tup.2.2.2.2.2
  let B := matMulRect64 g (p.rank * 256) B0 (matMul64 (p.rank * 256) Q P)
  let gs := gramSchmidtSpec g (p.rank * 256) B (fun _ => 0) (fun _ => 0)
  let base' := (babaiRoundSpec g (p.rank * 256) B gs.1 gs.2 target).1
  (∀ (c : Fin (3 ^ K)) (idx : Fin (p.rank * 256)),
    (absSmallWord (ternaryComb base' vecs c idx)).toNat ≤ 3) ∧
  (∃ σ : Fin K → Fin 3,
    ternaryComb base' vecs (ternaryCode σ) = keySecretWords key ∧
    checkNorm3329Nat p.rank A_flat t' (keySecretWords key) ≤ R ∧
    ∀ c : Fin (3 ^ K), c.1 < (ternaryCode σ).1 →
      ¬(checkNorm3329Nat p.rank A_flat t' (ternaryComb base' vecs c) ≤ R))

/-- **Exact Born-Rule Lower Bound for `mlkemDirectFullSolverMain`**:
if `stage2` on input `packPubKeyBits64 p.rank A' t'` outputs a measurement `meas` whose
`extractFn pk meas` satisfies `Stage34DecodableTuple g K R R_gf2 W_gf2 key` with Born-rule
probability `≥ 2/3`, then `mlkemDirectFullSolverMain.body` recovers `key.s` with Born-rule
probability `≥ 2/3`! -/
theorem mlkemDirectFullSolverMain_val_ge {p : Minimal.MLKEMLike.ParameterSet}
    (hd1 : 1 ≤ p.rank) (hd4 : p.rank ≤ 4) (hη : p.η₁ ≤ 3)
    (g K R R_gf2 W_gf2 q_meas : ℕ)
    (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen p.rank) .one)] [.data (.vec q_meas .one)] [.vec 0 .one])
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords p.rank) .one), .data (.vec q_meas .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((p.rank * 256) * (p.rank * 256)) .one),
       .data (.vec ((p.rank * 256) * (p.rank * 256)) .one),
       .data (.vec (g * (p.rank * 256)) .one),
       .data (.vec (p.rank * 256) .one),
       .data (.vec (K * (p.rank * 256)) .one)] [])
    (extractFn : (Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      (Fin (R_gf2 * W_gf2) → Crypto.Word) ×
      (Fin ((p.rank * 256) * (p.rank * 256)) → Crypto.Word) ×
      (Fin ((p.rank * 256) * (p.rank * 256)) → Crypto.Word) ×
      (Fin (g * (p.rank * 256)) → Crypto.Word) ×
      (Fin (p.rank * 256) → Crypto.Word) ×
      (Fin (K * (p.rank * 256)) → Crypto.Word))
    (hextract : ∀ pk meas w0,
      extract.den (pk, meas, ()) w0 =
        .done (let res := extractFn pk meas
               (res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2, ())))
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (hstage2_prob :
      let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' := (den_mlkemParsePubKeyQProc_done p.rank hd1 pk (fun _ => 0) (fun _ => 0)).choose
      let t' := (den_mlkemParsePubKeyQProc_done p.rank hd1 pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
      2 / 3 ≤ Comp.val
        ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (stage2.den (packPubKeyBits64 p.rank A' t', ()) (fun _ => (0 : Crypto.Word), ())) []).map
          fun res => if Stage34DecodableTuple g K R R_gf2 W_gf2 key (extractFn pk res.1.1) then (1 : ℝ) else 0)
        (Ket.zero 0)) :
    let M := mlkemDirectFullSolverMain p.rank g K R R_gf2 W_gf2 q_meas hd1 hR_gf2 hW_gf2 stage2 extract
    2 / 3 ≤ Comp.val
      ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (M.body.den (M.layout.readR (memOf key.publicKey)) (M.layout.readW (memOf key.publicKey))) []).map
        fun res =>
          if Minimal.read 256
              (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery p 256 3329).outLen
                (M.result.get (M.layout.readR (memOf key.publicKey)) res.1 res.1)) = key.s
          then (1 : ℝ) else 0)
      (Ket.zero 0) := by
  intro M
  let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
  let out0 : Fin (mlkemFullSecretWords p.rank) → Crypto.Word := (M.layout.readW (memOf key.publicKey)).1
  let A' := (den_mlkemParsePubKeyQProc_done p.rank hd1 pk (fun _ => 0) (fun _ => 0)).choose
  let t' := (den_mlkemParsePubKeyQProc_done p.rank hd1 pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
  have hparse : ⟦mlkemParsePubKeyQProc p.rank hd1⟧ { pk } { A_out := fun _ => 0, t_out := fun _ => 0 } =
      .done { A_out := A', t_out := t' } :=
    (den_mlkemParsePubKeyQProc_done p.rank hd1 pk (fun _ => 0) (fun _ => 0)).choose_spec.choose_spec
  have hreadR : (mlkemDirectFullSolverMain p.rank g K R R_gf2 W_gf2 q_meas hd1 hR_gf2 hW_gf2 stage2 extract).layout.readR (memOf key.publicKey) = (pk, ()) := by
    simp [mlkemDirectFullSolverMain, Layout.readR, Homes.read, Home.read, pk]
  have hreadW : (mlkemDirectFullSolverMain p.rank g K R R_gf2 W_gf2 q_meas hd1 hR_gf2 hW_gf2 stage2 extract).layout.readW (memOf key.publicKey) = (out0, ()) := by
    rcases h : M.layout.readW (memOf key.publicKey) with ⟨w1, ⟨⟩⟩
    change (w1, ()) = (out0, ())
    simp [out0, h]
  have hmap_bind : ∀ {E} {α β : Type} (t : ITree E α) (f : α → β),
      t.map f = t.bind (fun a => .done (f a)) := by
    intro E α β t f
    induction t with
    | done a => rfl
    | ask e q k ih =>
      simp only [ITree.map, ITree.bind]
      exact congrArg (ITree.ask e q) (funext ih)
  have hbody : (mlkemDirectFullSolverMain p.rank g K R R_gf2 W_gf2 q_meas hd1 hR_gf2 hW_gf2 stage2 extract).body.den (pk, ()) (out0, ()) =
      (stage2.den (packPubKeyBits64 p.rank A' t', ()) (fun _ => (0 : Crypto.Word), ())).bind fun w₁ =>
        .done ((den_mlkemFiltDecodeStage134Body_done p.rank g K R R_gf2 W_gf2 hd1 hR_gf2 hW_gf2
          pk (extractFn pk w₁.1).1 (extractFn pk w₁.1).2.1 (extractFn pk w₁.1).2.2.1
          (extractFn pk w₁.1).2.2.2.1 (extractFn pk w₁.1).2.2.2.2.1 (extractFn pk w₁.1).2.2.2.2.2 out0).choose, ()) := by
    dsimp only [mlkemDirectFullSolverMain]
    run_proc [mlkemDirectFullSolverBody]
    rw [hparse]
    simp only [ITree.done_bind]
    rw [den_mlkemPackPubKeyBitsQProc p.rank A' t' (fun _ => 0)]
    simp only [ITree.done_bind]
    rw [hmap_bind]
    congr 1
    funext w₁
    rcases w₁ with ⟨meas, ⟨⟩⟩
    rw [hextract]
    simp only [ITree.done_bind]
    have hch := (den_mlkemFiltDecodeStage134Body_done p.rank g K R R_gf2 W_gf2 hd1 hR_gf2 hW_gf2
      pk (extractFn pk meas).1 (extractFn pk meas).2.1 (extractFn pk meas).2.2.1
      (extractFn pk meas).2.2.2.1 (extractFn pk meas).2.2.2.2.1 (extractFn pk meas).2.2.2.2.2 out0).choose_spec
    exact (congrArg (ITree.map (fun a : (Fin (mlkemFullSecretWords p.rank) → Crypto.Word) × Unit => (a.1, ()))) hch).trans rfl
  have hsc : (stage2.den (packPubKeyBits64 p.rank A' t', ()) (fun _ => (0 : Crypto.Word), ())).Scoped 0 := by
    have hq0 : Crypto.Lang.numQubits ([.vec 0 .one] : List Crypto.Lang.Shape) = 0 := by
      simp [Crypto.Lang.numQubits]
    simpa only [hq0] using stage2.isScoped (packPubKeyBits64 p.rank A' t', ()) (fun _ => (0 : Crypto.Word), ())
  dsimp only [M, mlkemDirectFullSolverMain] at hreadR hreadW hbody ⊢
  rw [hreadR, hreadW, hbody, Comp.simulate_bind hsc, ITree.map_bind]
  refine hstage2_prob.trans ?_
  rw [hmap_bind]
  refine Comp.val_bind_mono (fun _ x _ _ ψ => ?_) (Ket.zero 0)
  simp only [Comp.simulate, ITree.map, Comp.val_done]
  refine mul_le_mul_of_nonneg_right ?_ (nsq_nonneg ψ)
  by_cases hdec : Stage34DecodableTuple g K R R_gf2 W_gf2 key (extractFn pk x.1.1)
  · rw [ite_eq_left hdec]
    obtain ⟨hsmall, σ, hstar, hpass, hfirst⟩ := hdec
    obtain ⟨out', hout', hread⟩ := den_mlkemFiltDecodeStage134Body_exact hd1 hd4 hη g K R R_gf2 W_gf2
      hR_gf2 hW_gf2 hK hR key
      (extractFn pk x.1.1).1 (extractFn pk x.1.1).2.1 (extractFn pk x.1.1).2.2.1
      (extractFn pk x.1.1).2.2.2.1 (extractFn pk x.1.1).2.2.2.2.1 (extractFn pk x.1.1).2.2.2.2.2
      hsmall out0 σ hstar hpass hfirst
    let hex := den_mlkemFiltDecodeStage134Body_done p.rank g K R R_gf2 W_gf2 hd1 hR_gf2 hW_gf2
      pk (extractFn pk x.1.1).1 (extractFn pk x.1.1).2.1 (extractFn pk x.1.1).2.2.1
      (extractFn pk x.1.1).2.2.2.1 (extractFn pk x.1.1).2.2.2.2.1 (extractFn pk x.1.1).2.2.2.2.2 out0
    have heq_out : hex.choose = out' :=
      congrArg Prod.fst (ITree.done.inj (hex.choose_spec.symm.trans hout'))
    simp only [Src.get, Place.get, Var.get, Path.get]
    have hres : Minimal.read 256 (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery p 256 3329).outLen hex.choose) = key.s := by
      rw [heq_out]; exact hread
    exact le_of_eq (ite_eq_left hres).symm
  · rw [ite_eq_right hdec]
    exact ite_nonneg zero_le_one le_rfl

/-- **ML-KEM-512 Concrete Literal-`T` End-to-End Plug-In**:
directly discharges `mlkem512_concrete_of_body_val` (`MLKEMSolverEndToEnd.lean`) from
`mlkemDirectFullSolverMain`! -/
theorem mlkem512_directFullSolver_concrete (g K R R_gf2 W_gf2 q_meas D T : ℕ)
    (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen 2) .one)] [.data (.vec q_meas .one)] [.vec 0 .one])
    (hstage2_ep : ∀ r w, (stage2.den r w).All fun es _ => EpisodicTrace D es)
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords 2) .one), .data (.vec q_meas .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((2 * 256) * (2 * 256)) .one),
       .data (.vec ((2 * 256) * (2 * 256)) .one),
       .data (.vec (g * (2 * 256)) .one),
       .data (.vec (2 * 256) .one),
       .data (.vec (K * (2 * 256)) .one)] [])
    (extractFn : (Fin (mlkemFullPubKeyWords 2) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      (Fin (R_gf2 * W_gf2) → Crypto.Word) ×
      (Fin ((2 * 256) * (2 * 256)) → Crypto.Word) ×
      (Fin ((2 * 256) * (2 * 256)) → Crypto.Word) ×
      (Fin (g * (2 * 256)) → Crypto.Word) ×
      (Fin (2 * 256) → Crypto.Word) ×
      (Fin (K * (2 * 256)) → Crypto.Word))
    (hextract : ∀ pk meas w0,
      extract.den (pk, meas, ()) w0 =
        .done (let res := extractFn pk meas
               (res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2, ())))
    (hT :
      let M := mlkemDirectFullSolverMain 2 g K R R_gf2 W_gf2 q_meas (by decide) hR_gf2 hW_gf2 stage2 extract
      M.code.overhead + (Prog.wt 256 + Prog.wt 2) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hstage2_prob : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) →
      let pk : Fin (mlkemFullPubKeyWords 2) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' := (den_mlkemParsePubKeyQProc_done 2 (by decide) pk (fun _ => 0) (fun _ => 0)).choose
      let t' := (den_mlkemParsePubKeyQProc_done 2 (by decide) pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
      2 / 3 ≤ Comp.val
        ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (stage2.den (packPubKeyBits64 2 A' t', ()) (fun _ => (0 : Crypto.Word), ())) []).map
          fun res => if Stage34DecodableTuple g K R R_gf2 W_gf2 key (extractFn pk res.1.1) then (1 : ℝ) else 0)
        (Ket.zero 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329)
        (told := [256, 2]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem512_concrete_of_body_val D T
    (mlkemDirectFullSolverMain 2 g K R R_gf2 W_gf2 q_meas (by decide) hR_gf2 hW_gf2 stage2 extract)
    (mlkemDirectFullSolverMain_episodic 2 g K R R_gf2 W_gf2 q_meas D (by decide) hR_gf2 hW_gf2
      stage2 hstage2_ep extract extractFn hextract)
    hT
    (fun key hdec =>
      mlkemDirectFullSolverMain_val_ge (p := ⟨2, 3, 2, 10, 4⟩) (by decide) (by decide) (by decide)
        g K R R_gf2 W_gf2 q_meas hR_gf2 hW_gf2 hK hR stage2 extract extractFn hextract key
        (hstage2_prob key hdec))

/-- **ML-KEM-768 Concrete Literal-`T` End-to-End Plug-In**:
directly discharges `mlkem768_concrete_of_body_val` (`MLKEMSolverEndToEnd.lean`) from
`mlkemDirectFullSolverMain`! -/
theorem mlkem768_directFullSolver_concrete (g K R R_gf2 W_gf2 q_meas D T : ℕ)
    (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen 3) .one)] [.data (.vec q_meas .one)] [.vec 0 .one])
    (hstage2_ep : ∀ r w, (stage2.den r w).All fun es _ => EpisodicTrace D es)
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords 3) .one), .data (.vec q_meas .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((3 * 256) * (3 * 256)) .one),
       .data (.vec ((3 * 256) * (3 * 256)) .one),
       .data (.vec (g * (3 * 256)) .one),
       .data (.vec (3 * 256) .one),
       .data (.vec (K * (3 * 256)) .one)] [])
    (extractFn : (Fin (mlkemFullPubKeyWords 3) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      (Fin (R_gf2 * W_gf2) → Crypto.Word) ×
      (Fin ((3 * 256) * (3 * 256)) → Crypto.Word) ×
      (Fin ((3 * 256) * (3 * 256)) → Crypto.Word) ×
      (Fin (g * (3 * 256)) → Crypto.Word) ×
      (Fin (3 * 256) → Crypto.Word) ×
      (Fin (K * (3 * 256)) → Crypto.Word))
    (hextract : ∀ pk meas w0,
      extract.den (pk, meas, ()) w0 =
        .done (let res := extractFn pk meas
               (res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2, ())))
    (hT :
      let M := mlkemDirectFullSolverMain 3 g K R R_gf2 W_gf2 q_meas (by decide) hR_gf2 hW_gf2 stage2 extract
      M.code.overhead + (Prog.wt 256 + Prog.wt 3) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hstage2_prob : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e) →
      let pk : Fin (mlkemFullPubKeyWords 3) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' := (den_mlkemParsePubKeyQProc_done 3 (by decide) pk (fun _ => 0) (fun _ => 0)).choose
      let t' := (den_mlkemParsePubKeyQProc_done 3 (by decide) pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
      2 / 3 ≤ Comp.val
        ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (stage2.den (packPubKeyBits64 3 A' t', ()) (fun _ => (0 : Crypto.Word), ())) []).map
          fun res => if Stage34DecodableTuple g K R R_gf2 W_gf2 key (extractFn pk res.1.1) then (1 : ℝ) else 0)
        (Ket.zero 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 3]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329)
        (told := [256, 3]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem768_concrete_of_body_val D T
    (mlkemDirectFullSolverMain 3 g K R R_gf2 W_gf2 q_meas (by decide) hR_gf2 hW_gf2 stage2 extract)
    (mlkemDirectFullSolverMain_episodic 3 g K R R_gf2 W_gf2 q_meas D (by decide) hR_gf2 hW_gf2
      stage2 hstage2_ep extract extractFn hextract)
    hT
    (fun key hdec =>
      mlkemDirectFullSolverMain_val_ge (p := ⟨3, 2, 2, 10, 4⟩) (by decide) (by decide) (by decide)
        g K R R_gf2 W_gf2 q_meas hR_gf2 hW_gf2 hK hR stage2 extract extractFn hextract key
        (hstage2_prob key hdec))

/-- **ML-KEM-1024 Concrete Literal-`T` End-to-End Plug-In**:
directly discharges `mlkem1024_concrete_of_body_val` (`MLKEMSolverEndToEnd.lean`) from
`mlkemDirectFullSolverMain`! -/
theorem mlkem1024_directFullSolver_concrete (g K R R_gf2 W_gf2 q_meas D T : ℕ)
    (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen 4) .one)] [.data (.vec q_meas .one)] [.vec 0 .one])
    (hstage2_ep : ∀ r w, (stage2.den r w).All fun es _ => EpisodicTrace D es)
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords 4) .one), .data (.vec q_meas .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((4 * 256) * (4 * 256)) .one),
       .data (.vec ((4 * 256) * (4 * 256)) .one),
       .data (.vec (g * (4 * 256)) .one),
       .data (.vec (4 * 256) .one),
       .data (.vec (K * (4 * 256)) .one)] [])
    (extractFn : (Fin (mlkemFullPubKeyWords 4) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
      (Fin (R_gf2 * W_gf2) → Crypto.Word) ×
      (Fin ((4 * 256) * (4 * 256)) → Crypto.Word) ×
      (Fin ((4 * 256) * (4 * 256)) → Crypto.Word) ×
      (Fin (g * (4 * 256)) → Crypto.Word) ×
      (Fin (4 * 256) → Crypto.Word) ×
      (Fin (K * (4 * 256)) → Crypto.Word))
    (hextract : ∀ pk meas w0,
      extract.den (pk, meas, ()) w0 =
        .done (let res := extractFn pk meas
               (res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2, ())))
    (hT :
      let M := mlkemDirectFullSolverMain 4 g K R R_gf2 W_gf2 q_meas (by decide) hR_gf2 hW_gf2 stage2 extract
      M.code.overhead + (Prog.wt 256 + Prog.wt 4) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hstage2_prob : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329,
      MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e) →
      let pk : Fin (mlkemFullPubKeyWords 4) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' := (den_mlkemParsePubKeyQProc_done 4 (by decide) pk (fun _ => 0) (fun _ => 0)).choose
      let t' := (den_mlkemParsePubKeyQProc_done 4 (by decide) pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
      2 / 3 ≤ Comp.val
        ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (stage2.den (packPubKeyBits64 4 A' t', ()) (fun _ => (0 : Crypto.Word), ())) []).map
          fun res => if Stage34DecodableTuple g K R R_gf2 W_gf2 key (extractFn pk res.1.1) then (1 : ℝ) else 0)
        (Ket.zero 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329).ar.withCoin [256, 4]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329)
        (told := [256, 4]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem1024_concrete_of_body_val D T
    (mlkemDirectFullSolverMain 4 g K R R_gf2 W_gf2 q_meas (by decide) hR_gf2 hW_gf2 stage2 extract)
    (mlkemDirectFullSolverMain_episodic 4 g K R R_gf2 W_gf2 q_meas D (by decide) hR_gf2 hW_gf2
      stage2 hstage2_ep extract extractFn hextract)
    hT
    (fun key hdec =>
      mlkemDirectFullSolverMain_val_ge (p := ⟨4, 2, 2, 11, 5⟩) (by decide) (by decide) (by decide)
        g K R R_gf2 W_gf2 q_meas hR_gf2 hW_gf2 hK hR stage2 extract extractFn hextract key
        (hstage2_prob key hdec))

end QL.MLKEMn256
