/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectTower14Stage2
public import QL.MLKEMn256.MLKEMDirectTensorRecovery
public import QL.MLKEMn256.MLKEMDirectStubCost

/-!
# Stage 2 Tensor Plug-In, 1-Output `multiLayerBankStage2Stmt` Wrapper & Symbolic Bank Cost Bounds

Closes three Stage-2 integration pieces cleanly with zero kernel traversal of gate lists:

1. **Direct ML-KEM Cayley Layer Action Plug-In (`circuitOperator_mlkemCayleyLayerAction_hact_at` &
   `val_mlkemTensor8Layer_full_span_ge`)**:
   plugs `mlkemProductLayerActionPlaced` directly into `val_tensor8HSPEpisode_full_span_ge_at`
   via `circuitOperator_mlkemProductLayerActionPlaced_hact_forall_alpha` with zero friction.
2. **`sampleBankBlocksStmt_episodic` & 1-Output `stage2` Wrapper `multiLayerBankStage2Stmt`**:
   - Proves `EpisodicTrace D` preservation for `sampleBankBlocksStmt`.
   - Wraps `multiLayerRangeStmt` by hiding `singleBank : vec B` and `ep : vec N` as local `var`s
     so `W = [.data (.vec (L * B) .one)]`, matching `mlkemDirectFullSolverMain` directly.
   - Proves `den_multiLayerBankStage2Stmt`, `multiLayerBankStage2Stmt_episodic`, and
     `val_multiLayerBankStage2_all_ge`.
3. **Symbolic `.code.overhead` & `.cost` Upper Bounds** (zero kernel traversal of gate lists,
   completely independent of `Bounds`):
   - `copySlotProc_overhead_and_cost_le`
   - `sampleBankStepProc_overhead_and_cost_le`
   - `sampleBankRangeStmt_overhead_and_cost_le`
   - `sampleBankBlocksStmt_overhead_and_cost_le`
   - `copyLayerBankProc_overhead_and_cost_le`
   - `multiLayerStepProc_overhead_and_cost_le`
   - `multiLayerRangeStmt_overhead_and_cost_le`
   - `multiLayerBankStage2Stmt_overhead_and_cost_le`
   - `multiLayerBankStage2Stmt_of_sampleBankBlocks_runtime_le`
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm Crypto.Quantum QL Matrix Real
open scoped Classical BigOperators

/-! ## 1. Direct ML-KEM Cayley Layer Action Plug-In for Fixed-`Φ` Tensor Recovery -/

/-- **Zero-Friction ML-KEM Cayley Layer Action Lifting (Arbitrary `α : BitVec (u*u*128) → ℂ`)**:
matches the exact fixed-`Φ` `hact` interface of `circuitOperator_tensorCtrlActionPlaced_mulVec_at`
and `val_tensor8HSPEpisode_full_span_ge_at` for `Φ = embedStateZeroAnc u 256 15 0 ψ_core`! -/
theorem circuitOperator_mlkemCayleyLayerAction_hact_at (u j : ℕ) (hj : 1 ≤ j)
    (ψ_core : Ket (u * 256 * 15))
    (α : BitVec (u * u * 128) → ℂ)
    (w : BitVec (u * u * 128 + ctrlActionRegWires u 256 15 0)) :
    (circuitOperator (mlkemProductLayerActionPlaced u 256 15 (u * u * 128) (by decide)
        (encodeMat u 256 15 1) (mlkemLayerGenMs u j hj) (mlkemLayerGenMadjs u j hj)) *ᵥ
      (fun v => α (lowBits (u * u * 128) (ctrlActionRegWires u 256 15 0) v) *
        embedStateZeroAnc u 256 15 0 ψ_core
          (highBits (u * u * 128) (ctrlActionRegWires u 256 15 0) v))) w =
      α (lowBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w) *
        ((mlkemBitVecRep u 256 15 (by decide)).act
          (mlkemLayerProdElem u j hj (lowBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w)) *ᵥ
            embedStateZeroAnc u 256 15 0 ψ_core)
          (highBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w) := by
  have hact0 := congrFun
    (circuitOperator_mlkemProductLayerActionPlaced_hact_forall_alpha u 256 15 (u * u * 128) (by decide)
      (encodeMat u 256 15 1) (matVecBitVec_encodeMat_one u 256 15 (by decide))
      (mlkemLayerGenMs u j hj) (mlkemLayerGenMadjs u j hj)
      (fun i v => matVecBitVec_encodeMat_unitary_inv_l u 256 15 (by decide) (mlkemLayerGenElem u j hj i) v)
      (fun i v => matVecBitVec_encodeMat_unitary_inv_r u 256 15 (by decide) (mlkemLayerGenElem u j hj i) v)
      α ψ_core) w
  rw [hact0, mlkemBitVecRep_act_embedStateZeroAnc]
  exact congrArg (fun k : Ket (ctrlActionRegWires u 256 15 0) =>
      α (lowBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w) *
        k (highBits (u * u * 128) (ctrlActionRegWires u 256 15 0) w))
    (congrArg (embedStateZeroAnc u 256 15 0) (funext fun v' =>
      congrArg ψ_core (prodMatVecAdj_mlkemLayerGenMadjs u j hj _ v')))

/-- **Direct Plug-In of `mlkemProductLayerActionPlaced` into `val_tensor8HSPEpisode_full_span_ge_at`**:
for any `1 ≤ u ≤ 11` (covering ML-KEM-512 `u = 5`, ML-KEM-768 `u = 7`, ML-KEM-1024 `u = 9`),
layer `1 ≤ j`, and `1 / 2`-hiding zero-ancilla state `embedStateZeroAnc u 256 15 0 ψ_core`
prepared to L2 error `≤ 2^(-36)` by `prep`, the `ν = 8` tensor episode using
`mlkemProductLayerActionPlaced` recovers the exact full `xorOrth H_j` with probability
`≥ 1 - 1 / 1024`! -/
theorem val_mlkemTensor8Layer_full_span_ge (u m_in j : ℕ) (hu1 : 1 ≤ u) (hu11 : u ≤ 11) (hj : 1 ≤ j)
    (K_full : Subgroup (MLKEMUnitaryGroup u (2 * 128) 15))
    (hser : unitarySeries (MLKEMUnitaryRing u (2 * 128) 15) (j + 1) ≤ K_full)
    (ψ_core : Ket (u * 256 * 15))
    (happrox : ApproxHides (mlkemBitVecRep u 256 15 (by decide)) K_full (1 / 2 : ℝ)
      (embedStateZeroAnc u 256 15 0 ψ_core))
    (prep : List (Placed (ctrlActionRegWires u 256 15 0) Crypto.Gate))
    (hprep_norm : ketNorm (circuitOperator prep *ᵥ Ket.zero (ctrlActionRegWires u 256 15 0)) ≤ 1)
    (hPhi_norm : ketNorm (embedStateZeroAnc u 256 15 0 ψ_core) ≤ 1)
    (hprep_err : ketNorm (circuitOperator prep *ᵥ Ket.zero (ctrlActionRegWires u 256 15 0) -
      embedStateZeroAnc u 256 15 0 ψ_core) ≤ (2 : ℝ) ^ (-36 : ℤ))
    (bits : Fin m_in → Crypto.Word)
    (ep0 : Fin (u * u * 128 + 8 * ctrlActionRegWires u 256 15 0) → Crypto.Word)
    (bank0 : Fin (((u * u * 128) * 28) * (u * u * 128)) → Crypto.Word) :
    (1 : ℝ) - 1 / 1024 ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((sampleBankBlocksStmt m_in ((u * u * 128) * 28) (u * u * 128)
            (u * u * 128 + 8 * ctrlActionRegWires u 256 15 0) 28 (by omega)
          (compilePlacedEpisode (R := [.data (.vec m_in .one)])
            (u * u * 128 + 8 * ctrlActionRegWires u 256 15 0) (by nlinarith)
            (tensorHSPEpisodePlaced (u * u * 128) (ctrlActionRegWires u 256 15 0) 8 prep
              (mlkemProductLayerActionPlaced u 256 15 (u * u * 128) (by decide)
                (encodeMat u 256 15 1) (mlkemLayerGenMs u j hj) (mlkemLayerGenMadjs u j hj))))
          0 (u * u * 128) (by rw [Nat.zero_add])).den (bits, ()) (ep0, bank0, ())) []).map
        fun res =>
          if xorSpan (bankRows res.1.2.1 ((u * u * 128) * 28) le_rfl) =
            xorOrth (Finset.univ.filter fun x : BitVec (u * u * 128) =>
              mlkemLayerProdElem u j hj x ∈ K_full)
          then (1 : ℝ) else 0)
        (Ket.zero 0) :=
  val_tensor8HSPEpisode_full_span_ge_at hser m_in (u * u * 128) (ctrlActionRegWires u 256 15 0)
    (by nlinarith) (by nlinarith) (by unfold ctrlActionRegWires; nlinarith)
    (mlkemBitVecRep u 256 15 (by decide)) (embedStateZeroAnc u 256 15 0 ψ_core) happrox
    (mlkemLayerProdElem u j hj) (mlkemLayerQuotHom u 128 15 j hj)
    (mlkemLayerQuotHom_zero u 128 15 j hj) (mlkemLayerQuotHom_xor u 128 15 j hj)
    (mlkemLayerProdElem_quot_eq u j hj) prep
    (mlkemProductLayerActionPlaced u 256 15 (u * u * 128) (by decide)
      (encodeMat u 256 15 1) (mlkemLayerGenMs u j hj) (mlkemLayerGenMadjs u j hj))
    hprep_norm hPhi_norm hprep_err
    (circuitOperator_mlkemCayleyLayerAction_hact_at u j hj ψ_core)
    bits ep0 bank0

/-! ## 2. `sampleBankBlocksStmt_episodic` & 1-Output `multiLayerBankStage2Stmt` Wrapper -/

/-- **Coherent-Depth Preservation for `sampleBankBlocksStmt`**:
if `episode` satisfies `EpisodicTrace D` for all inputs, then `sampleBankBlocksStmt`
satisfies `EpisodicTrace D` across all `numBlocks` blocks (`numBlocks * s` slots)! -/
theorem sampleBankBlocksStmt_episodic (m_in K m N s D : ℕ) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (hep : ∀ r w, (episode.den r w).All fun es _ => EpisodicTrace D es) :
    ∀ (start numBlocks : ℕ) (hlen : start + numBlocks * s ≤ K) r w,
      ((sampleBankBlocksStmt m_in K m N s hm episode start numBlocks hlen).den r w).All fun es _ =>
        EpisodicTrace D es
  | _, 0, _, _, _ => by
    simp only [sampleBankBlocksStmt, Stmt.den_skip]
    exact ITree.All.done EpisodicTrace.nil
  | start, numBlocks + 1, hlen, r, w => by
    simp only [sampleBankBlocksStmt, Stmt.den_seq]
    rw [ITree.all_bind]
    have hblk := sampleBankRangeStmt_episodic m_in K m N D hm episode hep start s (by nlinarith) r w
    refine hblk.mono fun es1 w1 h1 => ?_
    exact (sampleBankBlocksStmt_episodic m_in K m N s D hm episode hep (start + s) numBlocks
      (by nlinarith) r w1).mono fun es2 _ h2 => episodicTrace_append h1 h2

/-- **1-Output `stage2` Wrapper `multiLayerBankStage2Stmt`**:
hides `singleBank : vec B` and `ep : vec N` as local zero-initialized `var`s (`Stmt.letW`),
exposing ONLY `W = [.data (.vec (L * B) .one)]` — matching `mlkemDirectFullSolverMain` directly! -/
@[expose] def multiLayerBankStage2Stmt (m_in L B N : ℕ)
    (layers : Fin L → Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one)]
      [.vec 0 .one]) :
    Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec (L * B) .one)]
      [.vec 0 .one] :=
  .letW (.zero (.vec B .one) ⟨.lit B, by simp⟩)
    (.letW (.zero (.vec N .one) ⟨.lit N, by simp⟩)
      (multiLayerRangeStmt m_in L B N layers 0 L (by omega)))

/-- Exact denotation of `multiLayerBankStage2Stmt`: allocates zero-initialized `(ep, singleBank)`,
runs `multiLayerRangeStmt ... 0 L`, and projects out the persistent `allBanks` result. -/
theorem den_multiLayerBankStage2Stmt (m_in L B N : ℕ)
    (layers : Fin L → Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one)]
      [.vec 0 .one])
    (bits : Fin m_in → Crypto.Word)
    (all0 : Fin (L * B) → Crypto.Word) :
    (multiLayerBankStage2Stmt m_in L B N layers).den (bits, ()) (all0, ()) =
      ((multiLayerRangeStmt m_in L B N layers 0 L (by omega)).den
          (bits, ()) ((fun _ => (0 : Crypto.Word)), (fun _ => (0 : Crypto.Word)), all0, ())).map
        fun res => (res.2.2.1, ()) := by
  simp only [multiLayerBankStage2Stmt, Stmt.den_letW, Exp.eval, ITree.map_map]
  rfl

/-- **Coherent-Depth Preservation for `multiLayerBankStage2Stmt`**:
preserves `EpisodicTrace D` whenever every layer statement `layers i` has `EpisodicTrace D`. -/
theorem multiLayerBankStage2Stmt_episodic (m_in L B N D : ℕ)
    (layers : Fin L → Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one)]
      [.vec 0 .one])
    (hep : ∀ i : Fin L, ∀ r w, ((layers i).den r w).All fun es _ => EpisodicTrace D es)
    (r : Ctx.Val [.data (.vec m_in .one)])
    (w : Ctx.Val [.data (.vec (L * B) .one)]) :
    ((multiLayerBankStage2Stmt m_in L B N layers).den r w).All fun es _ => EpisodicTrace D es := by
  rcases r with ⟨bits, ⟨⟩⟩
  rcases w with ⟨all0, ⟨⟩⟩
  rw [den_multiLayerBankStage2Stmt, ITree.all_map]
  exact multiLayerRangeStmt_episodic m_in L B N D layers hep 0 L (by omega)
    (bits, ()) ((fun _ => (0 : Crypto.Word)), (fun _ => (0 : Crypto.Word)), all0, ())

/-- **Born-Rule Joint Preservation Theorem for `multiLayerBankStage2Stmt`**:
if each layer `i : Fin L` satisfies `P i` with probability `≥ 1 - δ` (`0 ≤ δ`) for any initial
workspace `(ep0, sb0)`, then `multiLayerBankStage2Stmt` outputs `allBanks` satisfying
`∀ i : Fin L, P i (getLayerSlice L B allBanks i)` with Born-rule probability **`≥ 1 - L * δ`**! -/
theorem val_multiLayerBankStage2_all_ge (m_in L B N : ℕ)
    (layers : Fin L → Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one)]
      [.vec 0 .one])
    (bits : Fin m_in → Crypto.Word)
    (P : Fin L → (Fin B → Crypto.Word) → Prop)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hlayer_ge : ∀ (i : Fin L) (ep0 : Fin N → Crypto.Word) (sb0 : Fin B → Crypto.Word),
      (1 : ℝ) - δ ≤ Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((layers i).den (bits, ()) (ep0, sb0, ())) []).map
        fun res => if P i res.1.2.1 then (1 : ℝ) else 0) (Ket.zero 0))
    (all0 : Fin (L * B) → Crypto.Word) :
    (1 : ℝ) - (L : ℝ) * δ ≤
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((multiLayerBankStage2Stmt m_in L B N layers).den (bits, ()) (all0, ())) []).map
        fun res =>
          if ∀ i : Fin L, P i (getLayerSlice L B res.1.1 i) then (1 : ℝ) else 0)
        (Ket.zero 0) := by
  rw [den_multiLayerBankStage2Stmt, Comp.simulate_map, ITree.map_map]
  have h := val_multiLayerRange_all_ge m_in L B N layers bits P δ hδ hlayer_ge
    0 L (by omega) (fun _ => 0) (fun _ => 0) all0 (fun i hi => absurd hi (Nat.not_lt_zero i.val))
  refine h.trans (Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0))
  dsimp only
  have hiff : (∀ i : Fin L, i.val < 0 + L → P i (getLayerSlice L B res.1.2.2.1 i)) ↔
      (∀ i : Fin L, P i (getLayerSlice L B res.1.2.2.1 i)) :=
    ⟨fun hall i => hall i (by have := i.isLt; omega), fun hall i _ => hall i⟩
  simp only [hiff, le_rfl]

/-! ## 3. Symbolic `.code.overhead` & `.cost` Helpers (Zero Kernel Traversal) -/

private lemma pool_empty_len : (∅ : Pool).length = 0 := by decide

private lemma dop_pool_length_le_one (d : DOp) : d.pool.length ≤ 1 := by
  cases d with
  | reg _ => simp [DOp.pool, pool_empty_len]
  | lit w =>
    have hsub : DOp.pool (.lit w) ⊆ ⟨.ofList [w.toNat], .ofList []⟩ := by
      refine ⟨fun v hv => ?_, (Pool.empty_subset _).2⟩
      change v ∈ ({w.toNat} : NatSet) at hv
      have hvw : v = w.toNat := by simpa using hv
      subst hvw; simp
    have hle := Pool.length_le_of_short hsub (fun v hv => by simp at hv)
    exact hle.trans (by norm_num)

private lemma aop_pool_length_le_two' (a : AOp) (h : ∀ k, a = Operand.lit k → k < maxWord) :
    a.pool.length ≤ 2 := by
  cases a with
  | reg _ => simp [AOp.pool, pool_empty_len]
  | lit k =>
    have hk : k < maxWord := h k rfl
    have hsub : AOp.pool (.lit k) ⊆ ⟨.ofList [], .ofList [k]⟩ := by
      refine ⟨(Pool.empty_subset _).1, fun v hv => ?_⟩
      change v ∈ ({k} : NatSet) at hv
      have hvk : v = k := by simpa using hv
      subst hvk; simp
    have hle := Pool.length_le_of_short hsub (fun v hv => by
      simp only [List.mem_singleton] at hv; subst hv; exact hk)
    simpa using hle

private lemma atom_code_overhead_le_three {Ω Ξ : Type} (u : Atom) (hp : u.pool.length ≤ 1) :
    (Code.atom (Ω := Ω) (Ξ := Ξ) u).overhead ≤ 3 := by
  simp only [Code.overhead, Code.length, Code.pool]
  omega

private lemma guard_ite_const_false {Ω Ξ : Type} (a b : Code Ω Ξ) :
    (Guard.const false).ite a b = b := rfl

private lemma block_atom_overhead_le {Ω Ξ : Type} (b : Block) (k : ℕ)
    (hlen : b.length ≤ k)
    (hatom : ∀ m ∈ b, ∃ u : Atom, m = .atom u ∧ u.pool.length ≤ 1) :
    (Block.code (Ω := Ω) (Ξ := Ξ) b).overhead ≤ 3 * k := by
  induction b generalizing k with
  | nil =>
    simp [Block.andThen, Code.overhead, Code.length, Code.pool, pool_empty_len]
  | cons m tl ih =>
    obtain ⟨u, rfl, hu⟩ := hatom m (List.mem_cons_self ..)
    have htl := ih (k - 1) (by simp only [List.length_cons] at hlen; omega)
      (fun m' hm' => hatom m' (List.mem_cons_of_mem _ hm'))
    have hseq := Code.overhead_seq_le (Macro.code (Ω := Ω) (Ξ := Ξ) (.atom u))
      (Block.code (Ω := Ω) (Ξ := Ξ) tl)
    have hlift : (Macro.code (Ω := Ω) (Ξ := Ξ) (.atom u)).overhead =
        (Code.atom (Ω := Ω) (Ξ := Ξ) u).overhead := by
      exact Code.overhead_mapNames _ _ (.atom u)
    have hu3 := atom_code_overhead_le_three (Ω := Ω) (Ξ := Ξ) u hu
    have hk1 : 1 ≤ k := by simp only [List.length_cons] at hlen; omega
    change (Code.seq (Macro.code (Ω := Ω) (Ξ := Ξ) (.atom u)) (Block.code (Ω := Ω) (Ξ := Ξ) tl)).overhead ≤ 3 * k
    omega

private lemma block_atom_cost_le (b : Block) (T N : ℕ)
    (hatom : ∀ m ∈ b, ∃ u : Atom, m = .atom u ∧ Macro.cost T N (.atom u) = 1) :
    b.cost T N ≤ b.length := by
  induction b with
  | nil => simp [Block.cost]
  | cons m tl ih =>
    obtain ⟨u, rfl, hu⟩ := hatom m (List.mem_cons_self ..)
    have htl := ih (fun m' hm' => hatom m' (List.mem_cons_of_mem _ hm'))
    simp only [Block.cost, List.foldr_cons, List.length_cons, hu] at htl ⊢
    omega

private lemma whileNot_overhead_le {Ω Ξ : Type} (t : Test) (c : Code Ω Ξ) :
    (Code.whileNot t c).overhead ≤ 1 + t.size + 2 * t.pool.length + c.overhead := by
  simp only [Code.overhead, Code.length, Code.pool, Test.size, Test.pool]
  have hp1 := Pool.length_union_le (t.pool ∪ c.pool) (∅ : Pool)
  have hp2 := Pool.length_union_le t.pool c.pool
  rw [pool_empty_len] at hp1
  omega

private lemma arith_addr_lit_add_reg (a d td ta : ℕ) (ha : a < 2 ^ wordBits) :
    ((Arith.lit a).mkAdd (.reg d)).addr td ta =
      if a = 0 then ([.atom (.aset ta (.reg d))], .reg ta)
      else ([.atom (.aset ta (.reg d)), .atom (.aadd ta (.lit (.ofNat _ a)))], .reg ta) := by
  cases a with
  | zero =>
    simp [Arith.mkAdd, Arith.addr, Arith.gen, Arith.Gen.ofWord, Arith.Gen.addr, Arith.wordOperand]
  | succ a' =>
    have hw : (Arith.lit (a' + 1)).isWord = true := by simp [Arith.isWord, ha]
    simp [Arith.mkAdd, Arith.addr, Arith.gen, Arith.Gen.ofWord, Arith.Gen.addr,
      Arith.wordOperand, ha, hw]

private lemma arith_addr_lit_add_lit_add_reg (b c d td ta : ℕ)
    (hb : b < 2 ^ wordBits) (hc : c < 2 ^ wordBits) :
    ((Arith.lit b).mkAdd ((Arith.lit c).mkAdd (.reg d))).addr td ta =
      if b = 0 then
        if c = 0 then ([.atom (.aset ta (.reg d))], .reg ta)
        else ([.atom (.aset ta (.reg d)), .atom (.aadd ta (.lit (.ofNat _ c)))], .reg ta)
      else
        if c = 0 then ([.atom (.aset ta (.reg d)), .atom (.aadd ta (.lit (.ofNat _ b)))], .reg ta)
        else ([.atom (.aset ta (.reg d)), .atom (.aadd ta (.lit (.ofNat _ c))),
               .atom (.aadd ta (.lit (.ofNat _ b)))], .reg ta) := by
  cases b with
  | zero =>
    cases c with
    | zero =>
      simp [Arith.mkAdd, Arith.addr, Arith.gen, Arith.Gen.ofWord, Arith.Gen.addr, Arith.wordOperand]
    | succ c' =>
      have hwc : (Arith.lit (c' + 1)).isWord = true := by simp [Arith.isWord, hc]
      simp [Arith.mkAdd, Arith.addr, Arith.gen, Arith.Gen.ofWord, Arith.Gen.addr,
        Arith.wordOperand, hc, hwc]
  | succ b' =>
    have hwb : (Arith.lit (b' + 1)).isWord = true := by simp [Arith.isWord, hb]
    cases c with
    | zero =>
      simp [Arith.mkAdd, Arith.addr, Arith.gen, Arith.Gen.ofWord, Arith.Gen.addr,
        Arith.wordOperand, hb, hwb]
    | succ c' =>
      have hwc : (Arith.lit (c' + 1)).isWord = true := by simp [Arith.isWord, hc]
      simp [Arith.mkAdd, Arith.addr, Arith.gen, Arith.Gen.ofWord, Arith.Gen.addr,
        Arith.wordOperand, hb, hc, hwb, hwc]

private lemma copyBody_store_block_bounds (a b c d td ta T N : ℕ)
    (ha : a < 2 ^ wordBits) (hb : b < 2 ^ wordBits) (hc : c < 2 ^ wordBits) :
    let srcAcc : Access := ⟨.mem (.lit a), .reg d⟩
    let dstAcc : Access := ⟨.mem (.lit b), (Arith.lit c).mkAdd (.reg d)⟩
    let blk : Block := dstAcc.store false srcAcc.load td ta
    blk.length ≤ 7 ∧
    (∀ m ∈ blk, ∃ u : Atom, m = .atom u ∧ u.pool.length ≤ 1 ∧ Macro.cost T N (.atom u) = 1) := by
  intro srcAcc dstAcc blk
  have hsrc : srcAcc.addr.addr (td + 1) ta =
      if a = 0 then ([.atom (.aset ta (.reg d))], .reg ta)
      else ([.atom (.aset ta (.reg d)), .atom (.aadd ta (.lit (.ofNat _ a)))], .reg ta) := by
    simpa [srcAcc, Access.addr, Arith.ofAOp, Loc.base] using arith_addr_lit_add_reg a d (td + 1) ta ha
  have hdst : dstAcc.addr.addr (td + 1) ta =
      if b = 0 then
        if c = 0 then ([.atom (.aset ta (.reg d))], .reg ta)
        else ([.atom (.aset ta (.reg d)), .atom (.aadd ta (.lit (.ofNat _ c)))], .reg ta)
      else
        if c = 0 then ([.atom (.aset ta (.reg d)), .atom (.aadd ta (.lit (.ofNat _ b)))], .reg ta)
        else ([.atom (.aset ta (.reg d)), .atom (.aadd ta (.lit (.ofNat _ c))),
               .atom (.aadd ta (.lit (.ofNat _ b)))], .reg ta) := by
    simpa [dstAcc, Access.addr, Arith.ofAOp, Loc.base] using
      arith_addr_lit_add_lit_add_reg b c d (td + 1) ta hb hc
  have hopnd : srcAcc.load.opnd td ta =
      ((srcAcc.addr.addr (td + 1) ta).1 ++ [.atom (.ld td (srcAcc.addr.addr (td + 1) ta).2)], .reg td) := by
    simp [srcAcc, Access.load, Arith.opnd, Arith.gen, Arith.Gen.ofWord, Arith.wordOperand, Arith.Gen.opnd]
  have hblk_eq : blk =
      (srcAcc.addr.addr (td + 1) ta).1 ++ [.atom (.ld td (srcAcc.addr.addr (td + 1) ta).2)] ++
      (dstAcc.addr.addr (td + 1) ta).1 ++ [.atom (.st (dstAcc.addr.addr (td + 1) ta).2 (.reg td))] := by
    simp only [blk, Access.store, dstAcc, hopnd, List.append_assoc]
  rw [hblk_eq, hsrc, hdst]
  split_ifs <;>
    refine ⟨by simp, ?_⟩ <;>
    simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true] <;>
    (repeat' apply And.intro) <;>
    refine ⟨_, rfl, ?_, rfl⟩ <;>
    first
    | (simp [Atom.pool, DOp.pool, AOp.pool, pool_empty_len]; done)
    | simpa only [Atom.pool] using dop_pool_length_le_one _
    | (have hu := Pool.length_union_le (AOp.pool (.reg ta)) (DOp.pool (.reg td))
       have hr : (AOp.pool (.reg ta)).length = 0 := by simp [AOp.pool, pool_empty_len]
       have hd : (DOp.pool (.reg td)).length = 0 := by simp [DOp.pool, pool_empty_len]
       change (AOp.pool (.reg ta) ∪ DOp.pool (.reg td)).length ≤ 1
       omega)

/-- **Unified Symbolic Bound for `Exp.zero (.vec n .one)` Declaration (`letW`)**:
when `E.top = .lit t` and `t + n < maxWord`, declaring a zero-initialized vector of length `n`
has **`O(1)` overhead (`≤ 15`)** and **`cost = 2 + 4 * n`** — independent of `Bounds`! -/
theorem exp_zero_declare_overhead_and_cost_le {R W : Lang.Ctx} (n t : ℕ)
    (htn : t + n < maxWord) (E : Env) (ht : E.top = .lit t) (B : Bounds) :
    let e : Exp R W (.data (.vec n .one)) := .zero (.vec n .one) ⟨.lit n, by simp⟩
    ((e.declare (Ω := Adjoin Empty) (Ξ := Empty) E true).overhead ≤ 15) ∧
    (e.declareCost E B true ≤ 2 + 4 * n) := by
  intro e
  have htw : t < 2 ^ wordBits := by
    have hmw : maxWord < 2 ^ wordBits := by decide
    omega
  have halloc_blk : (e.alloc E).1 = [] := by
    simp only [e, Exp.alloc, ht, Ix.erase]
    cases n <;> rfl
  let E' := (e.alloc E).2
  let a : Access := ⟨.mem (.lit t), .lit 0⟩
  let τ : Slots := fillSlots a (.lit n)
  have hsetup : τ.block E' Slot.setup = [.atom (.aset E'.na (.lit (.ofNat _ t)))] := by
    simp only [τ, a, fillSlots, Slots.block, Slots.all, mapSlots, Slot.setup, Access.addr,
      Arith.ofAOp, Loc.base, List.nil_append, List.append_nil, List.flatten_cons, List.flatten_nil,
      ↓reduceIte]
    have hta : (Arith.lit t).mkAdd (.lit 0) = .lit t := by cases t <;> rfl
    rw [hta]
    simp [Arith.toA, Arith.gen, Arith.Gen.ofWord, Arith.wordOperand, htw]
  have hbefore : τ.block E' Slot.before = [] := by
    simp [τ, fillSlots, Slots.block, Slots.all, mapSlots, Slot.before]
  have hafter : τ.block E' Slot.after = [.atom (.aadd E'.na (.lit 1))] := by
    simp only [τ, fillSlots, Slots.block, Slots.all, mapSlots, Slot.after, List.nil_append,
      List.append_nil, List.flatten_cons, List.flatten_nil]
    simp [Arith.addTo, Arith.gen, Arith.Gen.ofWord, Arith.wordOperand, wordBits]
  have hexit : τ.exit E' = some ([], .eq (.reg E'.na) (.lit (t + n))) := by
    simp only [τ, a, fillSlots, Slots.exit, Slots.all, mapSlots, Slot.exit, Access.shift,
      Arith.mkAdd, List.nil_append, List.append_nil, List.findSome?_cons, id_eq, ↓reduceIte]
    cases n <;> simp [Access.bind, Loc.base]
  have hdecl_code : e.declare (Ω := Adjoin Empty) (Ξ := Empty) E true =
      τ.loop E' (.atom (.st (.reg E'.na) (.lit 0))) := by
    simp [Exp.declare, halloc_blk, Block.andThen, Exp.store, Exp.plan, e, Exp.loc, ht, Ix.erase, τ, a, E']
  have hdecl_cost : e.declareCost E B true =
      τ.loopCost E' ((B.push e.stack).upTo e.demand.peak) (e.demand.addend, 1) n 1 := by
    simp [Exp.declareCost, halloc_blk, Block.cost, Exp.storeCost, Exp.plan, e, Exp.loc, ht, Ix.erase,
      τ, a, E', Kind.size]
  refine ⟨?_, ?_⟩
  · rw [hdecl_code]
    simp only [Slots.loop, Slots.loopUntil, hexit, Option.getD_some, List.append_nil,
      hsetup, hbefore, hafter, Block.andThen, List.foldr_cons, List.foldr_nil,
      guard_ite_const_false]
    have hst_ov : (Code.atom (Ω := Adjoin Empty) (Ξ := Empty) (.st (.reg E'.na) (.lit 0))).overhead ≤ 3 :=
      atom_code_overhead_le_three _ (by
        have h := dop_pool_length_le_one (.lit 0)
        have hu := Pool.length_union_le (AOp.pool (.reg E'.na)) (DOp.pool (.lit 0))
        have hr : (AOp.pool (.reg E'.na)).length = 0 := by simp [AOp.pool, pool_empty_len]
        change (AOp.pool (.reg E'.na) ∪ DOp.pool (.lit 0)).length ≤ 1
        omega)
    have hadd_ov : (Code.seq (Code.atom (Ω := Adjoin Empty) (Ξ := Empty) (.aadd E'.na (.lit 1))) .skip).overhead ≤ 3 := by
      have h1 := Code.overhead_seq_le (Code.atom (Ω := Adjoin Empty) (Ξ := Empty) (.aadd E'.na (.lit 1)))
        (Code.skip (Ω := Adjoin Empty) (Ξ := Empty))
      have h2 := atom_code_overhead_le_three (Ω := Adjoin Empty) (Ξ := Empty) (.aadd E'.na (.lit 1))
        (by simpa [Atom.pool] using dop_pool_length_le_one (.lit 1))
      have hs : (Code.skip (Ω := Adjoin Empty) (Ξ := Empty)).overhead = 0 := by
        simp [Code.overhead, Code.length, Code.pool, pool_empty_len]
      omega
    have hbody_ov : (Code.seq (Code.atom (Ω := Adjoin Empty) (Ξ := Empty) (.st (.reg E'.na) (.lit 0)))
        ((Macro.code (.atom (.aadd E'.na (.lit 1)))).seq .skip)).overhead ≤ 6 := by
      have h1 := Code.overhead_seq_le (Code.atom (Ω := Adjoin Empty) (Ξ := Empty) (.st (.reg E'.na) (.lit 0)))
        ((Macro.code (Ω := Adjoin Empty) (Ξ := Empty) (.atom (.aadd E'.na (.lit 1)))).seq .skip)
      have hl : Macro.code (Ω := Adjoin Empty) (Ξ := Empty) (.atom (.aadd E'.na (.lit 1))) =
          Code.atom (.aadd E'.na (.lit 1)) := rfl
      rw [hl] at h1 ⊢
      omega
    have hloop_ov := whileNot_overhead_le (Test.eq (.reg E'.na) (.lit (t + n)))
      (Code.seq (Code.atom (Ω := Adjoin Empty) (Ξ := Empty) (.st (.reg E'.na) (.lit 0)))
        ((Macro.code (.atom (.aadd E'.na (.lit 1)))).seq .skip))
    have htest_pool : (Test.eq (.reg E'.na) (.lit (t + n))).pool.length ≤ 2 := by
      have hu := Pool.length_union_le (AOp.pool (.reg E'.na)) (AOp.pool (.lit (t + n)))
      have hr : (AOp.pool (.reg E'.na)).length = 0 := by simp [AOp.pool, pool_empty_len]
      have hl := aop_pool_length_le_two' (.lit (t + n)) (fun k hk => by cases hk; exact htn)
      change (AOp.pool (.reg E'.na) ∪ AOp.pool (.lit (t + n))).length ≤ 2
      omega
    have hset_ov : (Macro.code (Ω := Adjoin Empty) (Ξ := Empty)
        (.atom (.aset E'.na (.lit (.ofNat _ t))))).overhead ≤ 3 := by
      have hl : Macro.code (Ω := Adjoin Empty) (Ξ := Empty) (.atom (.aset E'.na (.lit (.ofNat _ t)))) =
          Code.atom (.aset E'.na (.lit (.ofNat _ t))) := rfl
      rw [hl]
      exact atom_code_overhead_le_three _ (by simpa [Atom.pool] using dop_pool_length_le_one _)
    have hseq := Code.overhead_seq_le
      (Macro.code (Ω := Adjoin Empty) (Ξ := Empty) (.atom (.aset E'.na (.lit (.ofNat _ t)))))
      (Code.whileNot (Test.eq (.reg E'.na) (.lit (t + n)))
        (Code.seq (Code.atom (.st (.reg E'.na) (.lit 0)))
          ((Macro.code (.atom (.aadd E'.na (.lit 1)))).seq .skip)))
    have hts : (Test.eq (.reg E'.na) (.lit (t + n))).size = 1 := rfl
    omega
  · rw [hdecl_cost]
    simp only [Slots.loopCost, hexit, Option.getD_some, List.append_nil, hsetup, hbefore, hafter,
      Block.cost, List.foldr_cons, List.foldr_nil, Macro.cost, Test.size]
    omega

/-! ## 4. Symbolic `.code.overhead` & `.cost` Bounds for Sample-Bank Statements -/

/-- **Symbolic `.code.overhead` and `.cost` Upper Bounds for `copySlotProc`**:
when `E.R = [.mem (.lit a)]`, `E.W = [.mem (.lit b)]`, and `a, b, m, slot * m < 2^64`,
`copySlotProc` has **`O(1)` overhead (`≤ 35`)** and **linear cost `≤ 3 + 11 * m`**
for EVERY `B : Bounds` (zero kernel traversal of `m`!). -/
theorem copySlotProc_overhead_and_cost_le (K m N slot : ℕ) (hslot : slot < K) (hm : m ≤ N)
    (a b : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hm64 : m < 2 ^ 64) (hsm : slot * m < 2 ^ 64)
    (E : Env) (hR : E.R = [.mem (.lit a)]) (hW : E.W = [.mem (.lit b)])
    (p : Prices (Adjoin Empty) Empty) (B : Bounds) :
    ((copySlotProc K m N slot hslot hm).code E).overhead ≤ 35 ∧
    (copySlotProc K m N slot hslot hm).cost p E B ≤ 3 + 11 * m := by
  have ha' : a < 2 ^ wordBits := ha
  have hb' : b < 2 ^ wordBits := hb
  have hm' : m < 2 ^ wordBits := hm64
  have hsm' : slot * m < 2 ^ wordBits := hsm
  have hm64n : m < 18446744073709551616 := hm64
  have hmw : (Arith.lit m).isWord = true := by simp [Arith.isWord, hm']
  let τ : Slots := {
    r := [.count true (.lit m), .fixed ⟨.mem (.lit a), .lit 0⟩],
    w := [.fixed ⟨.mem (.lit b), .lit 0⟩],
    q := [],
    extra := [.count false (.lit m)] }
  have hslots : ∀ (hdec : (decide (m < 2 ^ 64)) = true → m < 2 ^ 64),
      ({ r := Args.cons (ReadArg.index true (decide (m < 2 ^ 64)) hdec)
              (Args.cons (ReadArg.fix (Src.r ⟨Var.z, Path.nil⟩)) Args.nil),
         w := Args.cons ⟨Var.z, Walk.fix Path.nil⟩ Args.nil,
         q := Args.nil } :
        LoopArgs [.data (.vec N .one)] [.data (.vec (K * m) .one)] [] m
          [.idx m, .data (.vec N .one)] [.data (.vec (K * m) .one)] []).slots E (.lit m) = τ := by
    intro hdec
    simp [τ, LoopArgs.slots, LoopArgs.slotsWith, Slots.withCounter, Slots.exit, Slots.all,
      Args.toList, ReadArg.erase, PlaceArg.erase, Walk.erase, Src.erase, Lang.Place.erase,
      Path.erase, Var.loc, Var.ix, hR, hW, Slot.index, hm64n, mapSlots, Slot.exit, hmw]
  have hsetup : τ.block E Slot.setup =
      [.atom (.mov E.nd (.lit 0)), .atom (.mov (E.nd + 3) (.lit (.ofNat _ m)))] := by
    simp [τ, Slots.block, Slots.all, mapSlots, Slot.setup, Access.bind, Arith.toD, Arith.gen,
      Arith.Gen.ofWord, hm']
  have hbefore : τ.block E Slot.before = [.atom (.op .sub (E.nd + 3) (.reg (E.nd + 3)) (.lit 1))] := by
    simp [τ, Slots.block, Slots.all, mapSlots, Slot.before]
  have hafter : τ.block E Slot.after = [.atom (.op .add E.nd (.reg E.nd) (.lit 1))] := by
    simp [τ, Slots.block, Slots.all, mapSlots, Slot.after]
  have hexit : τ.exit E = some ([], .zero (E.nd + 3)) := by
    simp [τ, Slots.exit, Slots.all, mapSlots, Slot.exit]
  let E' := τ.env E
  have hER : E'.R = [.reg E.nd, .mem (.lit a)] := by
    simp [E', τ, Slots.env, mapSlots, Slot.loc, Access.bind]
  have hEW : E'.W = [.mem (.lit b)] := by
    simp [E', τ, Slots.env, mapSlots, Slot.loc, Access.bind]
  let srcAcc : Access := ⟨.mem (.lit a), .reg E.nd⟩
  let dstAcc : Access := ⟨.mem (.lit b), (Arith.lit (slot * m)).mkAdd (.reg E.nd)⟩
  let blk : Block := dstAcc.store false srcAcc.load E'.nd E'.na
  have hdst_off : (Arith.lit 0).mkAdd (((Arith.lit (slot * m)).mkAdd (.reg E.nd)).mkMul (.lit 1)) =
      (Arith.lit (slot * m)).mkAdd (.reg E.nd) := by
    cases (slot * m) <;> rfl
  have hsrc_off : (Arith.lit 0).mkAdd ((Arith.reg E.nd).mkMul (.lit 1)) = .reg E.nd := rfl
  have hcode_eq : (copySlotProc K m N slot hslot hm).code E = τ.loop E (Block.code blk) := by
    unfold copySlotProc
    simp only [Stmt.code, Ix.erase, Option.map_none, Option.elim_none, hslots, Slots.rounds]
    congr 1
    simp only [E', Exp.store, Exp.plan, WExp.erase, Src.erase, Lang.Place.erase,
      Path.erase, Step.erase, Stride.scale, Ix.erase, Ref.loc, Var.loc, Var.ix, hER, hEW,
      Loc.load, Access.shift, Access.load, Arith.mkLow, Arith.isWord,
      blk, srcAcc, dstAcc, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte,
      hdst_off, hsrc_off]
  have hcost_le : ∃ (T : ℕ) (N' : ℕ × ℕ) (c_body : ℕ), c_body ≤ 7 ∧
      (copySlotProc K m N slot hslot hm).cost p E B = τ.loopCost E T N' m c_body := by
    unfold copySlotProc
    simp only [Stmt.cost, Ix.erase, Option.elim_none, Nat.add_zero, hslots]
    refine ⟨_, _, _, ?_, rfl⟩
    have hce : ∀ T N', blk.cost T N' ≤ 7 := fun T N' => by
      have hbnd := copyBody_store_block_bounds a b (slot * m) E.nd E'.nd E'.na T N' ha' hb' hsm'
      exact (block_atom_cost_le blk T N' (fun m hm => by
        obtain ⟨u, rfl, _, hc⟩ := hbnd.2 m hm; exact ⟨u, rfl, hc⟩)).trans hbnd.1
    simpa only [E', Stmt.cost, Exp.storeCost, Exp.plan, WExp.erase, Src.erase, Lang.Place.erase,
      Path.erase, Step.erase, Stride.scale, Ix.erase, Ref.loc, Var.loc, Var.ix, hER, hEW,
      Loc.load, Access.shift, Access.load, Arith.mkLow, Arith.isWord,
      blk, srcAcc, dstAcc, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte,
      hdst_off, hsrc_off] using hce _ _
  refine ⟨?_, ?_⟩
  · rw [hcode_eq]
    simp only [Slots.loop, Slots.loopUntil, hexit, Option.getD_some, List.append_nil,
      hsetup, hbefore, hafter, guard_ite_const_false]
    have hset_ov : (Block.code (Ω := Adjoin Empty) (Ξ := Empty)
        ([Macro.atom (.mov E.nd (.lit 0)),
          Macro.atom (.mov (E.nd + 3) (.lit (.ofNat _ m)))] : Block)).overhead ≤ 6 :=
      block_atom_overhead_le _ 2 (by simp) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨_, rfl, by simp [Atom.pool, pool_empty_len]⟩
        · exact ⟨_, rfl, by simp [Atom.pool, pool_empty_len]⟩
    have hbef_ov : (Block.code (Ω := Adjoin Empty) (Ξ := Empty)
        ([Macro.atom (.op .sub (E.nd + 3) (.reg (E.nd + 3)) (.lit 1))] : Block)).overhead ≤ 3 :=
      block_atom_overhead_le _ 1 (by simp) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
        exact ⟨_, rfl, by
          have h1 := dop_pool_length_le_one (.lit 1)
          have hu := Pool.length_union_le (DOp.pool (.reg (E.nd + 3))) (DOp.pool (.lit 1))
          have hr : (DOp.pool (.reg (E.nd + 3))).length = 0 := by simp [DOp.pool, pool_empty_len]
          change (DOp.pool (.reg (E.nd + 3)) ∪ DOp.pool (.lit 1)).length ≤ 1
          omega⟩
    have haft_ov : (Block.code (Ω := Adjoin Empty) (Ξ := Empty)
        ([Macro.atom (.op .add E.nd (.reg E.nd) (.lit 1))] : Block)).overhead ≤ 3 :=
      block_atom_overhead_le _ 1 (by simp) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
        exact ⟨_, rfl, by
          have h1 := dop_pool_length_le_one (.lit 1)
          have hu := Pool.length_union_le (DOp.pool (.reg E.nd)) (DOp.pool (.lit 1))
          have hr : (DOp.pool (.reg E.nd)).length = 0 := by simp [DOp.pool, pool_empty_len]
          change (DOp.pool (.reg E.nd) ∪ DOp.pool (.lit 1)).length ≤ 1
          omega⟩
    have hblk_bnd := copyBody_store_block_bounds a b (slot * m) E.nd E'.nd E'.na 0 0 ha' hb' hsm'
    have hblk_ov : (Block.code (Ω := Adjoin Empty) (Ξ := Empty) blk).overhead ≤ 21 :=
      block_atom_overhead_le blk 7 hblk_bnd.1 (fun x hx => by
        obtain ⟨u, rfl, hp, _⟩ := hblk_bnd.2 x hx; exact ⟨u, rfl, hp⟩)
    have h1 := block_overhead_andThen_le
      ([Macro.atom (.mov E.nd (.lit 0)), Macro.atom (.mov (E.nd + 3) (.lit (.ofNat _ m)))] : Block)
      (Code.whileNot (Test.zero (E.nd + 3))
        (Block.andThen ([Macro.atom (.op .sub (E.nd + 3) (.reg (E.nd + 3)) (.lit 1))] : Block)
          (Code.seq (Block.code (Ω := Adjoin Empty) (Ξ := Empty) blk)
            (Block.code ([Macro.atom (.op .add E.nd (.reg E.nd) (.lit 1))] : Block)))))
    have h2 := whileNot_overhead_le (Test.zero (E.nd + 3))
      (Block.andThen ([Macro.atom (.op .sub (E.nd + 3) (.reg (E.nd + 3)) (.lit 1))] : Block)
        (Code.seq (Block.code (Ω := Adjoin Empty) (Ξ := Empty) blk)
          (Block.code ([Macro.atom (.op .add E.nd (.reg E.nd) (.lit 1))] : Block))))
    have h3 := block_overhead_andThen_le
      ([Macro.atom (.op .sub (E.nd + 3) (.reg (E.nd + 3)) (.lit 1))] : Block)
      (Code.seq (Block.code (Ω := Adjoin Empty) (Ξ := Empty) blk)
        (Block.code ([Macro.atom (.op .add E.nd (.reg E.nd) (.lit 1))] : Block)))
    have h4 := Code.overhead_seq_le (Block.code (Ω := Adjoin Empty) (Ξ := Empty) blk)
      (Block.code ([Macro.atom (.op .add E.nd (.reg E.nd) (.lit 1))] : Block))
    have htz : (Test.zero (E.nd + 3)).size = 1 := rfl
    have htzp : (Test.zero (E.nd + 3)).pool.length = 0 := by simp [Test.pool, pool_empty_len]
    omega
  · obtain ⟨T, N', c_body, hc_le, hcost_eq⟩ := hcost_le
    rw [hcost_eq]
    simp only [Slots.loopCost, hexit, Option.getD_some, List.append_nil, hsetup, hbefore, hafter,
      Block.cost, List.foldr_cons, List.foldr_nil, Macro.cost, Test.size, Nat.add_zero]
    have hmul : m * (1 + c_body + 1 + 1 + 1) ≤ m * 11 :=
      Nat.mul_le_mul_left m (by omega)
    omega

/-- **Exact Environment-Tracking Symbolic Bound for `sampleBankStepProc`**:
exposes the exact inner episode environment `E_ep` (with `R/W/Q` pinned to `[a_bits]/[a_ep]/[0]`),
avoiding any double-counting when bounding `overhead + cost`! -/
theorem sampleBankStepProc_overhead_and_cost_exists_env (m_in K m N slot : ℕ) (hslot : slot < K) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (a_bits a_ep a_bank : ℕ)
    (ha_ep : a_ep < 2 ^ 64) (ha_bank : a_bank < 2 ^ 64) (hm64 : m < 2 ^ 64) (hsm : slot * m < 2 ^ 64)
    (E : Env)
    (hR : E.R = [.mem (.lit a_bits)])
    (hW : E.W = [.mem (.lit a_ep), .mem (.lit a_bank)])
    (hQ : E.Q = [.mem (.lit 0)])
    (p : Prices (Adjoin Empty) Empty) (B : Bounds) :
    ∃ E_ep : Env,
      E_ep.R = [.mem (.lit a_bits)] ∧ E_ep.W = [.mem (.lit a_ep)] ∧ E_ep.Q = [.mem (.lit 0)] ∧
      ((sampleBankStepProc m_in K m N slot hslot hm episode).code E).overhead ≤
        (episode.code E_ep).overhead + 35 ∧
      (sampleBankStepProc m_in K m N slot hslot hm episode).cost p E B ≤
        episode.cost p E_ep B + (3 + 11 * m) := by
  let σ1 : Lang.Actuals [.data (.vec m_in .one)] [.data (.vec N .one), .data (.vec (K * m) .one)] [.vec 0 .one]
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one] :=
    { r := .cons (.r ⟨.z, .nil⟩) .nil,
      w := .cons ⟨.z, .nil⟩ .nil,
      q := .cons ⟨.z, .nil⟩ .nil }
  let σ2 : Lang.Actuals [.data (.vec m_in .one)] [.data (.vec N .one), .data (.vec (K * m) .one)] [.vec 0 .one]
      [.data (.vec N .one)] [.data (.vec (K * m) .one)] [] :=
    { r := .cons (.w ⟨Var.z, .nil⟩) .nil,
      w := .cons ⟨Var.z.s, .nil⟩ .nil,
      q := .nil }
  have h1_blk : (σ1.slots E).block E Slot.setup = [] := by
    simp [σ1, Actuals.slots, Actuals.once, LoopArgs.slotsWith, Slots.block, Slots.all,
      Args.toList, Args.map, ReadArg.erase, PlaceArg.erase, WireArg.erase, Walk.erase,
      Src.erase, Lang.Place.erase, Path.erase, Var.loc, Var.ix, Env.pointer, Loc.base,
      hR, hW, hQ, mapSlots, Slot.setup, Access.bind]
  have h1_env : ((σ1.slots E).env E).R = [.mem (.lit a_bits)] ∧
      ((σ1.slots E).env E).W = [.mem (.lit a_ep)] ∧
      ((σ1.slots E).env E).Q = [.mem (.lit 0)] := by
    simp [σ1, Actuals.slots, Actuals.once, LoopArgs.slotsWith, Slots.env,
      Args.toList, Args.map, ReadArg.erase, PlaceArg.erase, WireArg.erase, Walk.erase,
      Src.erase, Lang.Place.erase, Path.erase, Var.loc, Var.ix, Env.pointer, Loc.base,
      hR, hW, hQ, mapSlots, Slot.loc, Access.bind]
  have h2_blk : (σ2.slots E).block E Slot.setup = [] := by
    simp [σ2, Actuals.slots, Actuals.once, LoopArgs.slotsWith, Slots.block, Slots.all,
      Args.toList, Args.map, ReadArg.erase, PlaceArg.erase, Walk.erase,
      Src.erase, Lang.Place.erase, Path.erase, Var.loc, Var.ix, hW, mapSlots, Slot.setup, Access.bind]
  have h2_env : ((σ2.slots E).env E).R = [.mem (.lit a_ep)] ∧
      ((σ2.slots E).env E).W = [.mem (.lit a_bank)] := by
    simp [σ2, Actuals.slots, Actuals.once, LoopArgs.slotsWith, Slots.env,
      Args.toList, Args.map, ReadArg.erase, PlaceArg.erase, Walk.erase,
      Src.erase, Lang.Place.erase, Path.erase, Var.loc, Var.ix, hW, mapSlots, Slot.loc, Access.bind]
  have hcp_bnd := copySlotProc_overhead_and_cost_le K m N slot hslot hm a_ep a_bank
    ha_ep ha_bank hm64 hsm ((σ2.slots E).env E) h2_env.1 h2_env.2 p B
  have hcode : (sampleBankStepProc m_in K m N slot hslot hm episode).code E =
      Code.seq (episode.code ((σ1.slots E).env E))
        ((copySlotProc K m N slot hslot hm).code ((σ2.slots E).env E)) := by
    change Code.seq (((σ1.slots E).block E Slot.setup).andThen (episode.code ((σ1.slots E).env E)))
      (((σ2.slots E).block E Slot.setup).andThen ((copySlotProc K m N slot hslot hm).code ((σ2.slots E).env E))) = _
    rw [h1_blk, h2_blk]; rfl
  have hcost : (sampleBankStepProc m_in K m N slot hslot hm episode).cost p E B =
      episode.cost p ((σ1.slots E).env E) B +
        (copySlotProc K m N slot hslot hm).cost p ((σ2.slots E).env E) B := by
    change (((σ1.slots E).block E Slot.setup).cost _ _ + episode.cost p ((σ1.slots E).env E) B) +
      (((σ2.slots E).block E Slot.setup).cost _ _ +
        (copySlotProc K m N slot hslot hm).cost p ((σ2.slots E).env E) B) = _
    rw [h1_blk, h2_blk]; simp [Block.cost]
  refine ⟨(σ1.slots E).env E, h1_env.1, h1_env.2.1, h1_env.2.2, ?_, ?_⟩
  · rw [hcode]
    have hs := Code.overhead_seq_le (episode.code ((σ1.slots E).env E))
      ((copySlotProc K m N slot hslot hm).code ((σ2.slots E).env E))
    omega
  · rw [hcost]; omega

/-- **Symbolic `.code.overhead` and `.cost` Upper Bounds for `sampleBankStepProc`**:
parametrized purely by per-episode `(ov_ep, cost_ep)` bounds at the matching `(R, W, Q)` layout! -/
theorem sampleBankStepProc_overhead_and_cost_le (m_in K m N slot : ℕ) (hslot : slot < K) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (a_bits a_ep a_bank : ℕ)
    (ha_ep : a_ep < 2 ^ 64) (ha_bank : a_bank < 2 ^ 64) (hm64 : m < 2 ^ 64) (hsm : slot * m < 2 ^ 64)
    (E : Env)
    (hR : E.R = [.mem (.lit a_bits)])
    (hW : E.W = [.mem (.lit a_ep), .mem (.lit a_bank)])
    (hQ : E.Q = [.mem (.lit 0)])
    (p : Prices (Adjoin Empty) Empty) (B : Bounds)
    (ov_ep cost_ep : ℕ)
    (hep : ∀ E_ep : Env,
      E_ep.R = [.mem (.lit a_bits)] → E_ep.W = [.mem (.lit a_ep)] → E_ep.Q = [.mem (.lit 0)] →
      (episode.code E_ep).overhead ≤ ov_ep ∧ episode.cost p E_ep B ≤ cost_ep) :
    ((sampleBankStepProc m_in K m N slot hslot hm episode).code E).overhead ≤ ov_ep + 35 ∧
    (sampleBankStepProc m_in K m N slot hslot hm episode).cost p E B ≤ cost_ep + (3 + 11 * m) := by
  obtain ⟨E_ep, h1, h2, h3, hov, hcost⟩ := sampleBankStepProc_overhead_and_cost_exists_env m_in K m N slot
    hslot hm episode a_bits a_ep a_bank ha_ep ha_bank hm64 hsm E hR hW hQ p B
  have h := hep E_ep h1 h2 h3
  exact ⟨by omega, by omega⟩

/-- **Combined Overhead + Cost Bound for `sampleBankRangeStmt`** parametrized by a single per-episode
`C_ep ≥ (episode.code E_ep).overhead + episode.cost p E_ep B` (zero double-counting!). -/
theorem sampleBankRangeStmt_runtime_le (m_in K m N : ℕ) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (a_bits a_ep a_bank : ℕ)
    (ha_ep : a_ep < 2 ^ 64) (ha_bank : a_bank < 2 ^ 64) (hm64 : m < 2 ^ 64) (hKm : K * m < 2 ^ 64)
    (E : Env)
    (hR : E.R = [.mem (.lit a_bits)])
    (hW : E.W = [.mem (.lit a_ep), .mem (.lit a_bank)])
    (hQ : E.Q = [.mem (.lit 0)])
    (p : Prices (Adjoin Empty) Empty) (B : Bounds)
    (C_ep : ℕ)
    (hep : ∀ E_ep : Env,
      E_ep.R = [.mem (.lit a_bits)] → E_ep.W = [.mem (.lit a_ep)] → E_ep.Q = [.mem (.lit 0)] →
      (episode.code E_ep).overhead + episode.cost p E_ep B ≤ C_ep) :
    ∀ (start len : ℕ) (hlen : start + len ≤ K),
      ((sampleBankRangeStmt m_in K m N hm episode start len hlen).code E).overhead +
        (sampleBankRangeStmt m_in K m N hm episode start len hlen).cost p E B ≤
        len * (C_ep + 38 + 11 * m)
  | _, 0, _ => by
    simp [sampleBankRangeStmt, Stmt.code, Stmt.cost, Code.overhead, Code.length, Code.pool, pool_empty_len]
  | start, len + 1, hlen => by
    have hsm : start * m < 2 ^ 64 := lt_of_le_of_lt (Nat.mul_le_mul_right m (by omega)) hKm
    obtain ⟨E_ep, h1, h2, h3, hov, hcost⟩ := sampleBankStepProc_overhead_and_cost_exists_env
      m_in K m N start (by omega) hm episode a_bits a_ep a_bank ha_ep ha_bank hm64 hsm E hR hW hQ p B
    have hc := hep E_ep h1 h2 h3
    have hrest := sampleBankRangeStmt_runtime_le m_in K m N hm episode
      a_bits a_ep a_bank ha_ep ha_bank hm64 hKm E hR hW hQ p B C_ep hep (start + 1) len (by omega)
    simp only [sampleBankRangeStmt, Stmt.code, Stmt.cost]
    have hseq := Code.overhead_seq_le
      ((sampleBankStepProc m_in K m N start (by omega) hm episode).code E)
      ((sampleBankRangeStmt m_in K m N hm episode (start + 1) len (by omega)).code E)
    calc _ ≤ (C_ep + 38 + 11 * m) + len * (C_ep + 38 + 11 * m) := by omega
      _ = (len + 1) * (C_ep + 38 + 11 * m) := by ring

/-- **Combined Overhead + Cost Bound for `sampleBankBlocksStmt`** parametrized by a single per-episode
`C_ep ≥ (episode.code E_ep).overhead + episode.cost p E_ep B` (zero double-counting!). -/
theorem sampleBankBlocksStmt_runtime_le (m_in K m N s : ℕ) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (a_bits a_ep a_bank : ℕ)
    (ha_ep : a_ep < 2 ^ 64) (ha_bank : a_bank < 2 ^ 64) (hm64 : m < 2 ^ 64) (hKm : K * m < 2 ^ 64)
    (E : Env)
    (hR : E.R = [.mem (.lit a_bits)])
    (hW : E.W = [.mem (.lit a_ep), .mem (.lit a_bank)])
    (hQ : E.Q = [.mem (.lit 0)])
    (p : Prices (Adjoin Empty) Empty) (B : Bounds)
    (C_ep : ℕ)
    (hep : ∀ E_ep : Env,
      E_ep.R = [.mem (.lit a_bits)] → E_ep.W = [.mem (.lit a_ep)] → E_ep.Q = [.mem (.lit 0)] →
      (episode.code E_ep).overhead + episode.cost p E_ep B ≤ C_ep) :
    ∀ (start numBlocks : ℕ) (hlen : start + numBlocks * s ≤ K),
      ((sampleBankBlocksStmt m_in K m N s hm episode start numBlocks hlen).code E).overhead +
        (sampleBankBlocksStmt m_in K m N s hm episode start numBlocks hlen).cost p E B ≤
        (numBlocks * s) * (C_ep + 38 + 11 * m)
  | _, 0, _ => by
    simp [sampleBankBlocksStmt, Stmt.code, Stmt.cost, Code.overhead, Code.length, Code.pool, pool_empty_len]
  | start, numBlocks + 1, hlen => by
    have hblk := sampleBankRangeStmt_runtime_le m_in K m N hm episode
      a_bits a_ep a_bank ha_ep ha_bank hm64 hKm E hR hW hQ p B C_ep hep start s (by nlinarith)
    have hrest := sampleBankBlocksStmt_runtime_le m_in K m N s hm episode
      a_bits a_ep a_bank ha_ep ha_bank hm64 hKm E hR hW hQ p B C_ep hep
      (start + s) numBlocks (by nlinarith)
    simp only [sampleBankBlocksStmt, Stmt.code, Stmt.cost]
    have hseq := Code.overhead_seq_le
      ((sampleBankRangeStmt m_in K m N hm episode start s (by nlinarith)).code E)
      ((sampleBankBlocksStmt m_in K m N s hm episode (start + s) numBlocks (by nlinarith)).code E)
    calc _ ≤ s * (C_ep + 38 + 11 * m) + (numBlocks * s) * (C_ep + 38 + 11 * m) := by omega
      _ = ((numBlocks + 1) * s) * (C_ep + 38 + 11 * m) := by ring

/-- **Symbolic `.code.overhead` and `.cost` Upper Bounds for `sampleBankRangeStmt`**:
linear in `len` with zero kernel traversal of `episode`! -/
theorem sampleBankRangeStmt_overhead_and_cost_le (m_in K m N : ℕ) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (a_bits a_ep a_bank : ℕ)
    (ha_ep : a_ep < 2 ^ 64) (ha_bank : a_bank < 2 ^ 64) (hm64 : m < 2 ^ 64) (hKm : K * m < 2 ^ 64)
    (E : Env)
    (hR : E.R = [.mem (.lit a_bits)])
    (hW : E.W = [.mem (.lit a_ep), .mem (.lit a_bank)])
    (hQ : E.Q = [.mem (.lit 0)])
    (p : Prices (Adjoin Empty) Empty) (B : Bounds)
    (ov_ep cost_ep : ℕ)
    (hep : ∀ E_ep : Env,
      E_ep.R = [.mem (.lit a_bits)] → E_ep.W = [.mem (.lit a_ep)] → E_ep.Q = [.mem (.lit 0)] →
      (episode.code E_ep).overhead ≤ ov_ep ∧ episode.cost p E_ep B ≤ cost_ep) :
    ∀ (start len : ℕ) (hlen : start + len ≤ K),
      ((sampleBankRangeStmt m_in K m N hm episode start len hlen).code E).overhead ≤ len * (ov_ep + 35) ∧
      (sampleBankRangeStmt m_in K m N hm episode start len hlen).cost p E B ≤ len * (cost_ep + (3 + 11 * m))
  | _, 0, _ => by
    refine ⟨?_, ?_⟩
    · simp [sampleBankRangeStmt, Stmt.code, Code.overhead, Code.length, Code.pool, pool_empty_len]
    · simp [sampleBankRangeStmt, Stmt.cost]
  | start, len + 1, hlen => by
    have hsm : start * m < 2 ^ 64 := lt_of_le_of_lt (Nat.mul_le_mul_right m (by omega)) hKm
    have hstep := sampleBankStepProc_overhead_and_cost_le m_in K m N start (by omega) hm episode
      a_bits a_ep a_bank ha_ep ha_bank hm64 hsm E hR hW hQ p B ov_ep cost_ep hep
    have hrest := sampleBankRangeStmt_overhead_and_cost_le m_in K m N hm episode
      a_bits a_ep a_bank ha_ep ha_bank hm64 hKm E hR hW hQ p B ov_ep cost_ep hep (start + 1) len (by omega)
    simp only [sampleBankRangeStmt, Stmt.code, Stmt.cost]
    have hseq := Code.overhead_seq_le
      ((sampleBankStepProc m_in K m N start (by omega) hm episode).code E)
      ((sampleBankRangeStmt m_in K m N hm episode (start + 1) len (by omega)).code E)
    refine ⟨?_, ?_⟩
    · calc _ ≤ (ov_ep + 35) + len * (ov_ep + 35) := by omega
        _ = (len + 1) * (ov_ep + 35) := by ring
    · calc _ ≤ (cost_ep + (3 + 11 * m)) + len * (cost_ep + (3 + 11 * m)) := by omega
        _ = (len + 1) * (cost_ep + (3 + 11 * m)) := by ring

/-- **Symbolic `.code.overhead` and `.cost` Upper Bounds for `sampleBankBlocksStmt`**:
linear in `numBlocks * s` with zero kernel traversal of `episode`! -/
theorem sampleBankBlocksStmt_overhead_and_cost_le (m_in K m N s : ℕ) (hm : m ≤ N)
    (episode : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (a_bits a_ep a_bank : ℕ)
    (ha_ep : a_ep < 2 ^ 64) (ha_bank : a_bank < 2 ^ 64) (hm64 : m < 2 ^ 64) (hKm : K * m < 2 ^ 64)
    (E : Env)
    (hR : E.R = [.mem (.lit a_bits)])
    (hW : E.W = [.mem (.lit a_ep), .mem (.lit a_bank)])
    (hQ : E.Q = [.mem (.lit 0)])
    (p : Prices (Adjoin Empty) Empty) (B : Bounds)
    (ov_ep cost_ep : ℕ)
    (hep : ∀ E_ep : Env,
      E_ep.R = [.mem (.lit a_bits)] → E_ep.W = [.mem (.lit a_ep)] → E_ep.Q = [.mem (.lit 0)] →
      (episode.code E_ep).overhead ≤ ov_ep ∧ episode.cost p E_ep B ≤ cost_ep) :
    ∀ (start numBlocks : ℕ) (hlen : start + numBlocks * s ≤ K),
      ((sampleBankBlocksStmt m_in K m N s hm episode start numBlocks hlen).code E).overhead ≤
        (numBlocks * s) * (ov_ep + 35) ∧
      (sampleBankBlocksStmt m_in K m N s hm episode start numBlocks hlen).cost p E B ≤
        (numBlocks * s) * (cost_ep + (3 + 11 * m))
  | _, 0, _ => by
    refine ⟨?_, ?_⟩
    · simp [sampleBankBlocksStmt, Stmt.code, Code.overhead, Code.length, Code.pool, pool_empty_len]
    · simp [sampleBankBlocksStmt, Stmt.cost]
  | start, numBlocks + 1, hlen => by
    have hblk := sampleBankRangeStmt_overhead_and_cost_le m_in K m N hm episode
      a_bits a_ep a_bank ha_ep ha_bank hm64 hKm E hR hW hQ p B ov_ep cost_ep hep start s (by nlinarith)
    have hrest := sampleBankBlocksStmt_overhead_and_cost_le m_in K m N s hm episode
      a_bits a_ep a_bank ha_ep ha_bank hm64 hKm E hR hW hQ p B ov_ep cost_ep hep
      (start + s) numBlocks (by nlinarith)
    simp only [sampleBankBlocksStmt, Stmt.code, Stmt.cost]
    have hseq := Code.overhead_seq_le
      ((sampleBankRangeStmt m_in K m N hm episode start s (by nlinarith)).code E)
      ((sampleBankBlocksStmt m_in K m N s hm episode (start + s) numBlocks (by nlinarith)).code E)
    refine ⟨?_, ?_⟩
    · calc _ ≤ s * (ov_ep + 35) + (numBlocks * s) * (ov_ep + 35) := by omega
        _ = ((numBlocks + 1) * s) * (ov_ep + 35) := by ring
    · calc _ ≤ s * (cost_ep + (3 + 11 * m)) + (numBlocks * s) * (cost_ep + (3 + 11 * m)) := by omega
        _ = ((numBlocks + 1) * s) * (cost_ep + (3 + 11 * m)) := by ring

/-! ## 5. Symbolic `.code.overhead` & `.cost` Bounds for Multi-Layer Stage-2 Statements -/

/-- **Symbolic `.code.overhead` and `.cost` Upper Bounds for `copyLayerBankProc`**:
`copyLayerBankProc L B layer hlayer` is definitionally identical to `copySlotProc L B B layer hlayer le_rfl`,
so it inherits the exact `≤ 35` overhead and `≤ 3 + 11 * B` cost bounds! -/
theorem copyLayerBankProc_overhead_and_cost_le (L B layer : ℕ) (hlayer : layer < L)
    (a b : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hB64 : B < 2 ^ 64) (hlB : layer * B < 2 ^ 64)
    (E : Env) (hR : E.R = [.mem (.lit a)]) (hW : E.W = [.mem (.lit b)])
    (p : Prices (Adjoin Empty) Empty) (A : Bounds) :
    ((copyLayerBankProc L B layer hlayer).code E).overhead ≤ 35 ∧
    (copyLayerBankProc L B layer hlayer).cost p E A ≤ 3 + 11 * B :=
  copySlotProc_overhead_and_cost_le L B B layer hlayer le_rfl a b ha hb hB64 hlB E hR hW p A

/-- **Exact Environment-Tracking Symbolic Bound for `multiLayerStepProc`**:
exposes the exact inner layer environment `E_l` (with `R/W/Q` pinned to `[a_bits]/[a_ep, a_sb]/[0]`),
avoiding any double-counting when bounding `overhead + cost`! -/
theorem multiLayerStepProc_overhead_and_cost_exists_env (m_in L B N layer : ℕ) (hlayer : layer < L)
    (layerStmt : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one)]
      [.vec 0 .one])
    (a_bits a_ep a_sb a_all : ℕ)
    (ha_sb : a_sb < 2 ^ 64) (ha_all : a_all < 2 ^ 64) (hB64 : B < 2 ^ 64) (hlB : layer * B < 2 ^ 64)
    (E : Env)
    (hR : E.R = [.mem (.lit a_bits)])
    (hW : E.W = [.mem (.lit a_ep), .mem (.lit a_sb), .mem (.lit a_all)])
    (hQ : E.Q = [.mem (.lit 0)])
    (p : Prices (Adjoin Empty) Empty) (A : Bounds) :
    ∃ E_l : Env,
      E_l.R = [.mem (.lit a_bits)] ∧
      E_l.W = [.mem (.lit a_ep), .mem (.lit a_sb)] ∧
      E_l.Q = [.mem (.lit 0)] ∧
      ((multiLayerStepProc m_in L B N layer hlayer layerStmt).code E).overhead ≤
        (layerStmt.code E_l).overhead + 35 ∧
      (multiLayerStepProc m_in L B N layer hlayer layerStmt).cost p E A ≤
        layerStmt.cost p E_l A + (3 + 11 * B) := by
  let σ1 : Lang.Actuals [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one), .data (.vec (L * B) .one)] [.vec 0 .one]
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one)] [.vec 0 .one] :=
    { r := .cons (.r ⟨Var.z, .nil⟩) .nil,
      w := .cons ⟨Var.z, .nil⟩ (.cons ⟨Var.z.s, .nil⟩ .nil),
      q := .cons ⟨Var.z, .nil⟩ .nil }
  let σ2 : Lang.Actuals [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one), .data (.vec (L * B) .one)] [.vec 0 .one]
      [.data (.vec B .one)] [.data (.vec (L * B) .one)] [] :=
    { r := .cons (.w ⟨Var.z.s, .nil⟩) .nil,
      w := .cons ⟨Var.z.s.s, .nil⟩ .nil,
      q := .nil }
  have h1_blk : (σ1.slots E).block E Slot.setup = [] := by
    simp [σ1, Actuals.slots, Actuals.once, LoopArgs.slotsWith, Slots.block, Slots.all,
      Args.toList, Args.map, ReadArg.erase, PlaceArg.erase, WireArg.erase, Walk.erase,
      Src.erase, Lang.Place.erase, Path.erase, Var.loc, Var.ix, Env.pointer, Loc.base,
      hR, hW, hQ, mapSlots, Slot.setup, Access.bind]
  have h1_env : ((σ1.slots E).env E).R = [.mem (.lit a_bits)] ∧
      ((σ1.slots E).env E).W = [.mem (.lit a_ep), .mem (.lit a_sb)] ∧
      ((σ1.slots E).env E).Q = [.mem (.lit 0)] := by
    simp [σ1, Actuals.slots, Actuals.once, LoopArgs.slotsWith, Slots.env,
      Args.toList, Args.map, ReadArg.erase, PlaceArg.erase, WireArg.erase, Walk.erase,
      Src.erase, Lang.Place.erase, Path.erase, Var.loc, Var.ix, Env.pointer, Loc.base,
      hR, hW, hQ, mapSlots, Slot.loc, Access.bind]
  have h2_blk : (σ2.slots E).block E Slot.setup = [] := by
    simp [σ2, Actuals.slots, Actuals.once, LoopArgs.slotsWith, Slots.block, Slots.all,
      Args.toList, Args.map, ReadArg.erase, PlaceArg.erase, Walk.erase,
      Src.erase, Lang.Place.erase, Path.erase, Var.loc, Var.ix, hW, mapSlots, Slot.setup, Access.bind]
  have h2_env : ((σ2.slots E).env E).R = [.mem (.lit a_sb)] ∧
      ((σ2.slots E).env E).W = [.mem (.lit a_all)] := by
    simp [σ2, Actuals.slots, Actuals.once, LoopArgs.slotsWith, Slots.env,
      Args.toList, Args.map, ReadArg.erase, PlaceArg.erase, Walk.erase,
      Src.erase, Lang.Place.erase, Path.erase, Var.loc, Var.ix, hW, mapSlots, Slot.loc, Access.bind]
  have hcp_bnd := copyLayerBankProc_overhead_and_cost_le L B layer hlayer a_sb a_all
    ha_sb ha_all hB64 hlB ((σ2.slots E).env E) h2_env.1 h2_env.2 p A
  have hcode : (multiLayerStepProc m_in L B N layer hlayer layerStmt).code E =
      Code.seq (layerStmt.code ((σ1.slots E).env E))
        ((copyLayerBankProc L B layer hlayer).code ((σ2.slots E).env E)) := by
    change Code.seq (((σ1.slots E).block E Slot.setup).andThen (layerStmt.code ((σ1.slots E).env E)))
      (((σ2.slots E).block E Slot.setup).andThen ((copyLayerBankProc L B layer hlayer).code ((σ2.slots E).env E))) = _
    rw [h1_blk, h2_blk]; rfl
  have hcost : (multiLayerStepProc m_in L B N layer hlayer layerStmt).cost p E A =
      layerStmt.cost p ((σ1.slots E).env E) A +
        (copyLayerBankProc L B layer hlayer).cost p ((σ2.slots E).env E) A := by
    change (((σ1.slots E).block E Slot.setup).cost _ _ + layerStmt.cost p ((σ1.slots E).env E) A) +
      (((σ2.slots E).block E Slot.setup).cost _ _ +
        (copyLayerBankProc L B layer hlayer).cost p ((σ2.slots E).env E) A) = _
    rw [h1_blk, h2_blk]; simp [Block.cost]
  refine ⟨(σ1.slots E).env E, h1_env.1, h1_env.2.1, h1_env.2.2, ?_, ?_⟩
  · rw [hcode]
    have hs := Code.overhead_seq_le (layerStmt.code ((σ1.slots E).env E))
      ((copyLayerBankProc L B layer hlayer).code ((σ2.slots E).env E))
    omega
  · rw [hcost]; omega

/-- **Symbolic `.code.overhead` and `.cost` Upper Bounds for `multiLayerStepProc`**:
parametrized purely by per-layer `(ov_layer, cost_layer)` bounds at the matching `(R, W, Q)` layout! -/
theorem multiLayerStepProc_overhead_and_cost_le (m_in L B N layer : ℕ) (hlayer : layer < L)
    (layerStmt : Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one)]
      [.vec 0 .one])
    (a_bits a_ep a_sb a_all : ℕ)
    (ha_sb : a_sb < 2 ^ 64) (ha_all : a_all < 2 ^ 64) (hB64 : B < 2 ^ 64) (hlB : layer * B < 2 ^ 64)
    (E : Env)
    (hR : E.R = [.mem (.lit a_bits)])
    (hW : E.W = [.mem (.lit a_ep), .mem (.lit a_sb), .mem (.lit a_all)])
    (hQ : E.Q = [.mem (.lit 0)])
    (p : Prices (Adjoin Empty) Empty) (A : Bounds)
    (ov_layer cost_layer : ℕ)
    (hlayer_bnd : ∀ E_l : Env,
      E_l.R = [.mem (.lit a_bits)] →
      E_l.W = [.mem (.lit a_ep), .mem (.lit a_sb)] →
      E_l.Q = [.mem (.lit 0)] →
      (layerStmt.code E_l).overhead ≤ ov_layer ∧ layerStmt.cost p E_l A ≤ cost_layer) :
    ((multiLayerStepProc m_in L B N layer hlayer layerStmt).code E).overhead ≤ ov_layer + 35 ∧
    (multiLayerStepProc m_in L B N layer hlayer layerStmt).cost p E A ≤ cost_layer + (3 + 11 * B) := by
  obtain ⟨E_l, h1, h2, h3, hov, hcost⟩ := multiLayerStepProc_overhead_and_cost_exists_env m_in L B N layer
    hlayer layerStmt a_bits a_ep a_sb a_all ha_sb ha_all hB64 hlB E hR hW hQ p A
  have h := hlayer_bnd E_l h1 h2 h3
  exact ⟨by omega, by omega⟩

/-- **Combined Overhead + Cost Bound for `multiLayerRangeStmt`** parametrized by a single per-layer
`C_layer ≥ ((layers i).code E_l).overhead + (layers i).cost p E_l A` (zero double-counting!). -/
theorem multiLayerRangeStmt_runtime_le (m_in L B N : ℕ)
    (layers : Fin L → Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one)]
      [.vec 0 .one])
    (a_bits a_ep a_sb a_all : ℕ)
    (ha_sb : a_sb < 2 ^ 64) (ha_all : a_all < 2 ^ 64) (hB64 : B < 2 ^ 64) (hLB : L * B < 2 ^ 64)
    (E : Env)
    (hR : E.R = [.mem (.lit a_bits)])
    (hW : E.W = [.mem (.lit a_ep), .mem (.lit a_sb), .mem (.lit a_all)])
    (hQ : E.Q = [.mem (.lit 0)])
    (p : Prices (Adjoin Empty) Empty) (A : Bounds)
    (C_layer : ℕ)
    (hlayers : ∀ (i : Fin L) (E_l : Env),
      E_l.R = [.mem (.lit a_bits)] →
      E_l.W = [.mem (.lit a_ep), .mem (.lit a_sb)] →
      E_l.Q = [.mem (.lit 0)] →
      ((layers i).code E_l).overhead + (layers i).cost p E_l A ≤ C_layer) :
    ∀ (start len : ℕ) (hlen : start + len ≤ L),
      ((multiLayerRangeStmt m_in L B N layers start len hlen).code E).overhead +
        (multiLayerRangeStmt m_in L B N layers start len hlen).cost p E A ≤
        len * (C_layer + 38 + 11 * B)
  | _, 0, _ => by
    simp [multiLayerRangeStmt, Stmt.code, Stmt.cost, Code.overhead, Code.length, Code.pool, pool_empty_len]
  | start, len + 1, hlen => by
    have hlB : start * B < 2 ^ 64 := lt_of_le_of_lt (Nat.mul_le_mul_right B (by omega)) hLB
    obtain ⟨E_l, h1, h2, h3, hov, hcost⟩ := multiLayerStepProc_overhead_and_cost_exists_env
      m_in L B N start (by omega) (layers ⟨start, by omega⟩)
      a_bits a_ep a_sb a_all ha_sb ha_all hB64 hlB E hR hW hQ p A
    have hc := hlayers ⟨start, by omega⟩ E_l h1 h2 h3
    have hrest := multiLayerRangeStmt_runtime_le m_in L B N layers
      a_bits a_ep a_sb a_all ha_sb ha_all hB64 hLB E hR hW hQ p A C_layer hlayers
      (start + 1) len (by omega)
    simp only [multiLayerRangeStmt, Stmt.code, Stmt.cost]
    have hseq := Code.overhead_seq_le
      ((multiLayerStepProc m_in L B N start (by omega) (layers ⟨start, by omega⟩)).code E)
      ((multiLayerRangeStmt m_in L B N layers (start + 1) len (by omega)).code E)
    calc _ ≤ (C_layer + 38 + 11 * B) + len * (C_layer + 38 + 11 * B) := by omega
      _ = (len + 1) * (C_layer + 38 + 11 * B) := by ring

/-- **Symbolic `.code.overhead` and `.cost` Upper Bounds for `multiLayerRangeStmt`**:
linear in `len` with zero kernel traversal of any layer statement! -/
theorem multiLayerRangeStmt_overhead_and_cost_le (m_in L B N : ℕ)
    (layers : Fin L → Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one)]
      [.vec 0 .one])
    (a_bits a_ep a_sb a_all : ℕ)
    (ha_sb : a_sb < 2 ^ 64) (ha_all : a_all < 2 ^ 64) (hB64 : B < 2 ^ 64) (hLB : L * B < 2 ^ 64)
    (E : Env)
    (hR : E.R = [.mem (.lit a_bits)])
    (hW : E.W = [.mem (.lit a_ep), .mem (.lit a_sb), .mem (.lit a_all)])
    (hQ : E.Q = [.mem (.lit 0)])
    (p : Prices (Adjoin Empty) Empty) (A : Bounds)
    (ov_layer cost_layer : ℕ)
    (hlayers : ∀ (i : Fin L) (E_l : Env),
      E_l.R = [.mem (.lit a_bits)] →
      E_l.W = [.mem (.lit a_ep), .mem (.lit a_sb)] →
      E_l.Q = [.mem (.lit 0)] →
      ((layers i).code E_l).overhead ≤ ov_layer ∧ (layers i).cost p E_l A ≤ cost_layer) :
    ∀ (start len : ℕ) (hlen : start + len ≤ L),
      ((multiLayerRangeStmt m_in L B N layers start len hlen).code E).overhead ≤ len * (ov_layer + 35) ∧
      (multiLayerRangeStmt m_in L B N layers start len hlen).cost p E A ≤ len * (cost_layer + (3 + 11 * B))
  | _, 0, _ => by
    refine ⟨?_, ?_⟩
    · simp [multiLayerRangeStmt, Stmt.code, Code.overhead, Code.length, Code.pool, pool_empty_len]
    · simp [multiLayerRangeStmt, Stmt.cost]
  | start, len + 1, hlen => by
    have hlB : start * B < 2 ^ 64 := lt_of_le_of_lt (Nat.mul_le_mul_right B (by omega)) hLB
    have hstep := multiLayerStepProc_overhead_and_cost_le m_in L B N start (by omega)
      (layers ⟨start, by omega⟩) a_bits a_ep a_sb a_all ha_sb ha_all hB64 hlB E hR hW hQ p A
      ov_layer cost_layer (hlayers ⟨start, by omega⟩)
    have hrest := multiLayerRangeStmt_overhead_and_cost_le m_in L B N layers
      a_bits a_ep a_sb a_all ha_sb ha_all hB64 hLB E hR hW hQ p A ov_layer cost_layer hlayers
      (start + 1) len (by omega)
    simp only [multiLayerRangeStmt, Stmt.code, Stmt.cost]
    have hseq := Code.overhead_seq_le
      ((multiLayerStepProc m_in L B N start (by omega) (layers ⟨start, by omega⟩)).code E)
      ((multiLayerRangeStmt m_in L B N layers (start + 1) len (by omega)).code E)
    refine ⟨?_, ?_⟩
    · calc _ ≤ (ov_layer + 35) + len * (ov_layer + 35) := by omega
        _ = (len + 1) * (ov_layer + 35) := by ring
    · calc _ ≤ (cost_layer + (3 + 11 * B)) + len * (cost_layer + (3 + 11 * B)) := by omega
        _ = (len + 1) * (cost_layer + (3 + 11 * B)) := by ring

/-- **Symbolic `.code.overhead` and `.cost` Upper Bounds for `multiLayerBankStage2Stmt`**:
handles the two local zero-initialized `var`s (`singleBank : vec B`, `ep : vec N`) and the
`L`-layer range loop completely symbolically, with zero kernel traversal! -/
theorem multiLayerBankStage2Stmt_overhead_and_cost_le (m_in L B N : ℕ)
    (layers : Fin L → Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one)]
      [.vec 0 .one])
    (a_bits a_all t : ℕ)
    (ha_all : a_all < 2 ^ 64) (htBN : t + B + N < maxWord) (hLB : L * B < 2 ^ 64)
    (E : Env)
    (hR : E.R = [.mem (.lit a_bits)])
    (hW : E.W = [.mem (.lit a_all)])
    (hQ : E.Q = [.mem (.lit 0)])
    (htop : E.top = .lit t)
    (p : Prices (Adjoin Empty) Empty) (A : Bounds)
    (ov_layer cost_layer : ℕ)
    (hlayers : ∀ (i : Fin L) (E_l : Env) (A_l : Bounds),
      E_l.R = [.mem (.lit a_bits)] →
      E_l.W = [.mem (.lit (t + B)), .mem (.lit t)] →
      E_l.Q = [.mem (.lit 0)] →
      ((layers i).code E_l).overhead ≤ ov_layer ∧ (layers i).cost p E_l A_l ≤ cost_layer) :
    ((multiLayerBankStage2Stmt m_in L B N layers).code E).overhead ≤
      L * (ov_layer + 35) + 30 ∧
    (multiLayerBankStage2Stmt m_in L B N layers).cost p E A ≤
      L * (cost_layer + (3 + 11 * B)) + 4 * B + 4 * N + 4 := by
  have hmw : maxWord < 2 ^ 64 := by decide
  have htB : t + B < maxWord := by omega
  have hB64 : B < 2 ^ 64 := by omega
  have ht64 : t < 2 ^ 64 := by omega
  let eB : Exp [.data (.vec m_in .one)] [.data (.vec (L * B) .one)] (.data (.vec B .one)) :=
    .zero (.vec B .one) ⟨.lit B, by simp⟩
  let E1 := eB.envW E
  have hE1_top : E1.top = .lit (t + B) := by
    simp only [E1, eB, Exp.envW, Exp.alloc, htop, Ix.erase]
    cases B <;> rfl
  have hE1_W : E1.W = [.mem (.lit t), .mem (.lit a_all)] := by
    simp [E1, eB, Exp.envW, Exp.loc, htop, hW]
  have hE1_R : E1.R = [.mem (.lit a_bits)] := hR
  have hE1_Q : E1.Q = [.mem (.lit 0)] := hQ
  let eN : Exp [.data (.vec m_in .one)]
      [.data (.vec B .one), .data (.vec (L * B) .one)] (.data (.vec N .one)) :=
    .zero (.vec N .one) ⟨.lit N, by simp⟩
  let E2 := eN.envW E1
  have hE2_W : E2.W = [.mem (.lit (t + B)), .mem (.lit t), .mem (.lit a_all)] := by
    simp [E2, eN, Exp.envW, Exp.loc, hE1_top, hE1_W]
  have hE2_R : E2.R = [.mem (.lit a_bits)] := hE1_R
  have hE2_Q : E2.Q = [.mem (.lit 0)] := hE1_Q
  have hdB := exp_zero_declare_overhead_and_cost_le (R := [.data (.vec m_in .one)])
    (W := [.data (.vec (L * B) .one)]) B t htB E htop A
  have hdN := exp_zero_declare_overhead_and_cost_le (R := [.data (.vec m_in .one)])
    (W := [.data (.vec B .one), .data (.vec (L * B) .one)]) N (t + B) htBN E1 hE1_top (A.push eB.stack)
  have hrange := multiLayerRangeStmt_overhead_and_cost_le m_in L B N layers
    a_bits (t + B) t a_all ht64 ha_all hB64 hLB E2 hE2_R hE2_W hE2_Q p ((A.push eB.stack).push eN.stack)
    ov_layer cost_layer (fun i E_l h1 h2 h3 => hlayers i E_l ((A.push eB.stack).push eN.stack) h1 h2 h3)
    0 L (by omega)
  refine ⟨?_, ?_⟩
  · have hcode : (multiLayerBankStage2Stmt m_in L B N layers).code E =
        Code.seq (eB.declare E true)
          (Code.seq (eN.declare E1 true)
            ((multiLayerRangeStmt m_in L B N layers 0 L (by omega)).code E2)) := rfl
    rw [hcode]
    have h1 := Code.overhead_seq_le (eB.declare (Ω := Adjoin Empty) (Ξ := Empty) E true)
      (Code.seq (eN.declare E1 true) ((multiLayerRangeStmt m_in L B N layers 0 L (by omega)).code E2))
    have h2 := Code.overhead_seq_le (eN.declare (Ω := Adjoin Empty) (Ξ := Empty) E1 true)
      ((multiLayerRangeStmt m_in L B N layers 0 L (by omega)).code E2)
    have hdB1 : (eB.declare (Ω := Adjoin Empty) (Ξ := Empty) E true).overhead ≤ 15 := hdB.1
    have hdN1 : (eN.declare (Ω := Adjoin Empty) (Ξ := Empty) E1 true).overhead ≤ 15 := hdN.1
    omega
  · have hcost : (multiLayerBankStage2Stmt m_in L B N layers).cost p E A =
        eB.declareCost E A true +
          (eN.declareCost E1 (A.push eB.stack) true +
            (multiLayerRangeStmt m_in L B N layers 0 L (by omega)).cost p E2 ((A.push eB.stack).push eN.stack)) := rfl
    rw [hcost]
    have hdB2 : eB.declareCost E A true ≤ 2 + 4 * B := hdB.2
    have hdN2 : eN.declareCost E1 (A.push eB.stack) true ≤ 2 + 4 * N := hdN.2
    omega

/-- **Combined Overhead + Cost Bound for `multiLayerBankStage2Stmt`** parametrized by a single
per-layer `C_layer ≥ ((layers i).code E_l).overhead + (layers i).cost p E_l A_l` (zero double-counting!). -/
theorem multiLayerBankStage2Stmt_runtime_le (m_in L B N : ℕ)
    (layers : Fin L → Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)]
      [.data (.vec N .one), .data (.vec B .one)]
      [.vec 0 .one])
    (a_bits a_all t : ℕ)
    (ha_all : a_all < 2 ^ 64) (htBN : t + B + N < maxWord) (hLB : L * B < 2 ^ 64)
    (E : Env)
    (hR : E.R = [.mem (.lit a_bits)])
    (hW : E.W = [.mem (.lit a_all)])
    (hQ : E.Q = [.mem (.lit 0)])
    (htop : E.top = .lit t)
    (p : Prices (Adjoin Empty) Empty) (A : Bounds)
    (C_layer : ℕ)
    (hlayers : ∀ (i : Fin L) (E_l : Env) (A_l : Bounds),
      E_l.R = [.mem (.lit a_bits)] →
      E_l.W = [.mem (.lit (t + B)), .mem (.lit t)] →
      E_l.Q = [.mem (.lit 0)] →
      ((layers i).code E_l).overhead + (layers i).cost p E_l A_l ≤ C_layer) :
    ((multiLayerBankStage2Stmt m_in L B N layers).code E).overhead +
      (multiLayerBankStage2Stmt m_in L B N layers).cost p E A ≤
      L * (C_layer + 38 + 11 * B) + 4 * B + 4 * N + 34 := by
  have hmw : maxWord < 2 ^ 64 := by decide
  have htB : t + B < maxWord := by omega
  have hB64 : B < 2 ^ 64 := by omega
  have ht64 : t < 2 ^ 64 := by omega
  let eB : Exp [.data (.vec m_in .one)] [.data (.vec (L * B) .one)] (.data (.vec B .one)) :=
    .zero (.vec B .one) ⟨.lit B, by simp⟩
  let E1 := eB.envW E
  have hE1_top : E1.top = .lit (t + B) := by
    simp only [E1, eB, Exp.envW, Exp.alloc, htop, Ix.erase]
    cases B <;> rfl
  have hE1_W : E1.W = [.mem (.lit t), .mem (.lit a_all)] := by
    simp [E1, eB, Exp.envW, Exp.loc, htop, hW]
  have hE1_R : E1.R = [.mem (.lit a_bits)] := hR
  have hE1_Q : E1.Q = [.mem (.lit 0)] := hQ
  let eN : Exp [.data (.vec m_in .one)]
      [.data (.vec B .one), .data (.vec (L * B) .one)] (.data (.vec N .one)) :=
    .zero (.vec N .one) ⟨.lit N, by simp⟩
  let E2 := eN.envW E1
  have hE2_W : E2.W = [.mem (.lit (t + B)), .mem (.lit t), .mem (.lit a_all)] := by
    simp [E2, eN, Exp.envW, Exp.loc, hE1_top, hE1_W]
  have hE2_R : E2.R = [.mem (.lit a_bits)] := hE1_R
  have hE2_Q : E2.Q = [.mem (.lit 0)] := hE1_Q
  have hdB := exp_zero_declare_overhead_and_cost_le (R := [.data (.vec m_in .one)])
    (W := [.data (.vec (L * B) .one)]) B t htB E htop A
  have hdN := exp_zero_declare_overhead_and_cost_le (R := [.data (.vec m_in .one)])
    (W := [.data (.vec B .one), .data (.vec (L * B) .one)]) N (t + B) htBN E1 hE1_top (A.push eB.stack)
  have hrange := multiLayerRangeStmt_runtime_le m_in L B N layers
    a_bits (t + B) t a_all ht64 ha_all hB64 hLB E2 hE2_R hE2_W hE2_Q p ((A.push eB.stack).push eN.stack)
    C_layer (fun i E_l h1 h2 h3 => hlayers i E_l ((A.push eB.stack).push eN.stack) h1 h2 h3)
    0 L (by omega)
  have hcode : (multiLayerBankStage2Stmt m_in L B N layers).code E =
      Code.seq (eB.declare E true)
        (Code.seq (eN.declare E1 true)
          ((multiLayerRangeStmt m_in L B N layers 0 L (by omega)).code E2)) := rfl
  have hcost : (multiLayerBankStage2Stmt m_in L B N layers).cost p E A =
      eB.declareCost E A true +
        (eN.declareCost E1 (A.push eB.stack) true +
          (multiLayerRangeStmt m_in L B N layers 0 L (by omega)).cost p E2 ((A.push eB.stack).push eN.stack)) := rfl
  rw [hcode, hcost]
  have h1 := Code.overhead_seq_le (eB.declare (Ω := Adjoin Empty) (Ξ := Empty) E true)
    (Code.seq (eN.declare E1 true) ((multiLayerRangeStmt m_in L B N layers 0 L (by omega)).code E2))
  have h2 := Code.overhead_seq_le (eN.declare (Ω := Adjoin Empty) (Ξ := Empty) E1 true)
    ((multiLayerRangeStmt m_in L B N layers 0 L (by omega)).code E2)
  have hdB1 : (eB.declare (Ω := Adjoin Empty) (Ξ := Empty) E true).overhead ≤ 15 := hdB.1
  have hdN1 : (eN.declare (Ω := Adjoin Empty) (Ξ := Empty) E1 true).overhead ≤ 15 := hdN.1
  have hdB2 : eB.declareCost E A true ≤ 2 + 4 * B := hdB.2
  have hdN2 : eN.declareCost E1 (A.push eB.stack) true ≤ 2 + 4 * N := hdN.2
  omega

/-- **End-to-End Symbolic Combined Overhead + Cost Bound for `multiLayerBankStage2Stmt` Instantiated
with `sampleBankBlocksStmt`**:
for `L` layers each running `numBlocks` blocks of `s` slots (`numBlocks * s ≤ K`, `B = K * m`),
parametrized purely by the per-episode `(ep.code E).overhead + ep.cost p E A ≤ C_ep` bound
(zero kernel traversal of gate lists, zero double-counting of `C_ep`)! -/
theorem multiLayerBankStage2Stmt_of_sampleBankBlocks_runtime_le
    (m_in L K m N s numBlocks : ℕ) (hm : m ≤ N) (hK : numBlocks * s ≤ K)
    (episodes : Fin L → Stmt Arity.empty.withCoin.qsig
      [.data (.vec m_in .one)] [.data (.vec N .one)] [.vec 0 .one])
    (a_bits a_all t : ℕ)
    (ha_all : a_all < 2 ^ 64)
    (htBN : t + K * m + N < maxWord)
    (hLKm : L * (K * m) < 2 ^ 64)
    (E : Env)
    (hR : E.R = [.mem (.lit a_bits)])
    (hW : E.W = [.mem (.lit a_all)])
    (hQ : E.Q = [.mem (.lit 0)])
    (htop : E.top = .lit t)
    (p : Prices (Adjoin Empty) Empty) (A : Bounds)
    (C_ep : ℕ)
    (hep : ∀ (i : Fin L) (E_ep : Env) (A_ep : Bounds),
      E_ep.R = [.mem (.lit a_bits)] →
      E_ep.W = [.mem (.lit (t + K * m))] →
      E_ep.Q = [.mem (.lit 0)] →
      ((episodes i).code E_ep).overhead + (episodes i).cost p E_ep A_ep ≤ C_ep) :
    let layers : Fin L → Stmt Arity.empty.withCoin.qsig
        [.data (.vec m_in .one)] [.data (.vec N .one), .data (.vec (K * m) .one)] [.vec 0 .one] :=
      fun i => sampleBankBlocksStmt m_in K m N s hm (episodes i) 0 numBlocks (by omega)
    let stg2 := multiLayerBankStage2Stmt m_in L (K * m) N layers
    (stg2.code E).overhead + stg2.cost p E A ≤
      L * ((numBlocks * s) * (C_ep + 38 + 11 * m) + 38 + 11 * (K * m)) + 4 * (K * m) + 4 * N + 34 := by
  intro layers stg2
  have hmw : maxWord < 2 ^ 64 := by decide
  have ht_ep : t + K * m < 2 ^ 64 := by omega
  have ht_sb : t < 2 ^ 64 := by omega
  have hKm64 : K * m < 2 ^ 64 := by omega
  have hm64 : m < 2 ^ 64 := by omega
  exact multiLayerBankStage2Stmt_runtime_le m_in L (K * m) N layers
    a_bits a_all t ha_all htBN hLKm E hR hW hQ htop p A
    ((numBlocks * s) * (C_ep + 38 + 11 * m))
    (fun i E_l A_l h1 h2 h3 =>
      sampleBankBlocksStmt_runtime_le m_in K m N s hm (episodes i)
        a_bits (t + K * m) t ht_ep ht_sb hm64 hKm64 E_l h1 h2 h3 p A_l C_ep
        (fun E_ep hR' hW' hQ' => hep i E_ep A_l hR' hW' hQ')
        0 numBlocks (by omega))

/-- **Symbolic Overhead + Cost Bound for `compilePlacedEpisode q hq l`**:
for ANY `0 < q`, `b + q < maxWord`, `E.W = [.mem (.lit b)]`, `E.Q = [.mem (.lit 0)]`, and ANY
native circuit `l : List (Placed q Crypto.Gate)`, with **zero kernel traversal of `l` or `q`**
and completely independent of `Bounds`:
```
((compilePlacedEpisode q hq l).code E).overhead + (compilePlacedEpisode q hq l).cost p E B
  ≤ 15 * q + 60 + 14 * l.length
```
Plugs directly into `multiLayerBankStage2Stmt_of_sampleBankBlocks_runtime_le`! -/
theorem compilePlacedEpisode_overhead_and_cost_le {R : Lang.Ctx} (q : ℕ) (hq : 0 < q)
    (l : List (Placed q Crypto.Gate)) (b : ℕ) (hb : b + q < maxWord)
    (E : Env) (hW : E.W = [.mem (.lit b)]) (hQ : E.Q = [.mem (.lit 0)])
    (p : Prices (Adjoin Empty) Empty) (B : Bounds) :
    ((compilePlacedEpisode (R := R) q hq l).code E).overhead +
      (compilePlacedEpisode (R := R) q hq l).cost p E B ≤
      15 * q + 60 + 14 * l.length := by
  have hqw : q < maxWord := by omega
  have hW' : (E.fresh (Arith.lit (q * 1))).W = [.mem (.lit b)] := hW
  have hQ' : (E.fresh (Arith.lit (q * 1))).Q = .mem (.lit 0) :: _ := rfl
  have hfresh_blk : (freshSlots E (Arith.lit q)).block E Slot.setup = [] := by
    simp only [freshSlots, Slots.block, Slots.all, hQ, List.nil_append, List.append_nil,
      List.map_cons, List.map_nil, mapSlots, Slot.setup, Loc.base]
    cases q <;> rfl
  have hmeas := measureAll_overhead_and_cost_le (R := R) q b hb hqw
    (E.fresh (Arith.lit (q * 1))) hW' hQ' p (B.fresh q)
  have hgc_ov : ((compileGates (R := R) (W := [.data (.vec q .one)]) (ofPlacedList l)).code
      (E.fresh (Arith.lit (q * 1)))).overhead ≤ 13 * l.length := by
    have h := compileGates_overhead_le (R := R) (W := [.data (.vec q .one)])
      (ofPlacedList l) (E.fresh (Arith.lit (q * 1))) 13
      (fun dg _ => compileGate_overhead_le_thirteen hqw (E.fresh (Arith.lit (q * 1))) rfl dg)
    rwa [ofPlacedList_length] at h
  have hcost : (compilePlacedEpisode (R := R) q hq l).cost p E B ≤ 4 * q + 15 + l.length := by
    have hce := compileEpisode_cost_closed_form (R := R) q hq (ofPlacedList l) p E B hQ hW
    rw [ofPlacedList_length] at hce
    have hbit : Crypto.bitLen q ≤ 64 := by
      unfold Crypto.bitLen
      by_cases h0 : q = 0
      · omega
      · exact (Nat.log2_lt h0).2 (hqw.trans (by decide : maxWord < 2 ^ 64))
    have hawt : Prog.awt q ≤ 1 := by
      unfold Prog.awt Prog.wt Crypto.words wordBits; omega
    have hwords : Crypto.words q ≤ q := by
      unfold Crypto.words wordBits; omega
    have halloc_c : Code.allocCost q ≤ 2 * q + 13 := by
      unfold Code.allocCost; omega
    change (compileEpisode (R := R) q hq (ofPlacedList l)).cost p E B ≤ 4 * q + 15 + l.length
    rw [hce]; omega
  have hov : ((compilePlacedEpisode (R := R) q hq l).code E).overhead ≤ 10 * q + 40 + 13 * l.length := by
    have hfresh_blk1 : (freshSlots E (Arith.lit (q * 1))).block E Slot.setup = [] := by
      simpa [Nat.mul_one] using hfresh_blk
    let inner : Code (Adjoin Empty) Empty :=
      ((compileGates (R := R) (W := [.data (.vec q .one)]) (ofPlacedList l)).code
        (E.fresh (Arith.lit (q * 1)))).seq
        ((measureAll (R := R) q).code (E.fresh (Arith.lit (q * 1))))
    have hcode : (compilePlacedEpisode (R := R) q hq l).code E = Code.alloc (.lit (q * 1)) inner := by
      simp only [compilePlacedEpisode, compileEpisode, Stmt.code, freshCode, Crypto.Lang.Shape.size,
        Ix.erase, hfresh_blk1, List.nil_append, Arith.addr, Arith.gen, Block.andThen]
      rfl
    have hinner : inner.overhead ≤ 10 * q + 13 * l.length := by
      have h1 := Code.overhead_seq_le
        ((compileGates (R := R) (W := [.data (.vec q .one)]) (ofPlacedList l)).code (E.fresh (Arith.lit (q * 1))))
        ((measureAll (R := R) q).code (E.fresh (Arith.lit (q * 1))))
      dsimp only [inner]; omega
    have halloc_skip : (Code.alloc (Ω := Adjoin Empty) (Ξ := Empty) (.lit (q * 1)) .skip).overhead ≤ 40 := by
      have hlen : (Code.alloc (Ω := Adjoin Empty) (Ξ := Empty) (.lit (q * 1)) .skip).length = 3 := by
        simp [Code.alloc, Code.length, Finset.univ_unique, Prog.length]
      have h0p : (AOp.pool (.lit 0)).length ≤ 2 :=
        aop_pool_length_le_two' (.lit 0) (fun k hk => by cases hk; decide)
      have hdp : (DOp.pool (.lit 0)).length ≤ 1 := dop_pool_length_le_one (.lit 0)
      have hqp : (AOp.pool (.lit (q * 1))).length ≤ 2 :=
        aop_pool_length_le_two' (.lit (q * 1)) (fun k hk => by cases hk; omega)
      have hpl : (Code.alloc (Ω := Adjoin Empty) (Ξ := Empty) (.lit (q * 1)) .skip).pool.length ≤ 18 := by
        simp only [Code.alloc, Code.pool, Atom.pool, Finset.univ_unique, Finset.fold_singleton]
        let fr : Frame := ⟨.lit 0, .lit 0, .lit (q * 1), .lit 0⟩
        have hqbp : fr.qubitPool.length ≤ 2 := by
          unfold Frame.qubitPool fr; dsimp only; split
          · rw [pool_empty_len]; omega
          · exact hqp
        have h1 := Pool.length_union_le
          (((AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ fr.qubitPool) ∪
            AOp.pool (.lit 0)) ∪
            (AOp.pool (.lit (q * 1)) ∪ AOp.pool (.lit 0) ∪ (∅ : Pool) ∪ (∅ : Pool)))
          ((∅ : Pool) ∪ DOp.pool (.lit 0) ∪ (∅ : Pool))
        have h2 := Pool.length_union_le
          ((AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ fr.qubitPool) ∪
            AOp.pool (.lit 0))
          (AOp.pool (.lit (q * 1)) ∪ AOp.pool (.lit 0) ∪ (∅ : Pool) ∪ (∅ : Pool))
        have h3 := Pool.length_union_le
          (AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ fr.qubitPool)
          (AOp.pool (.lit 0))
        have h4 := Pool.length_union_le
          (AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ AOp.pool (.lit 0))
          fr.qubitPool
        have h5 := Pool.length_union_le (AOp.pool (.lit 0) ∪ AOp.pool (.lit 0)) (AOp.pool (.lit 0))
        have h6 := Pool.length_union_le (AOp.pool (.lit 0)) (AOp.pool (.lit 0))
        have h7 := Pool.length_union_le (AOp.pool (.lit (q * 1)) ∪ AOp.pool (.lit 0) ∪ (∅ : Pool)) (∅ : Pool)
        have h8 := Pool.length_union_le (AOp.pool (.lit (q * 1)) ∪ AOp.pool (.lit 0)) (∅ : Pool)
        have h9 := Pool.length_union_le (AOp.pool (.lit (q * 1))) (AOp.pool (.lit 0))
        have h10 := Pool.length_union_le ((∅ : Pool) ∪ DOp.pool (.lit 0)) (∅ : Pool)
        have h11 := Pool.length_union_le (∅ : Pool) (DOp.pool (.lit 0))
        rw [pool_empty_len] at h7 h8 h10 h11
        change ((((AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ AOp.pool (.lit 0) ∪ fr.qubitPool) ∪
            AOp.pool (.lit 0)) ∪
            (AOp.pool (.lit (q * 1)) ∪ AOp.pool (.lit 0) ∪ (∅ : Pool) ∪ (∅ : Pool))) ∪
          ((∅ : Pool) ∪ DOp.pool (.lit 0) ∪ (∅ : Pool))).length ≤ 18
        omega
      simp only [Code.overhead, hlen]; omega
    have hrep := code_replace_skip inner
    have halloc := code_alloc_replace_le (.lit (q * 1)) inner .skip inner.length inner.pool hrep.1 hrep.2
    have hov_all := code_overhead_of_len_pool_le _ _ inner.length inner.pool halloc.1 halloc.2
    have hinner_eq : inner.length + 2 * inner.pool.length = inner.overhead := rfl
    rw [hcode]; omega
  omega

end QL.MLKEMn256

end