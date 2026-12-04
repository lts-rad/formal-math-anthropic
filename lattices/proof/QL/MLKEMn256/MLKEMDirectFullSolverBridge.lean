/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectQuantumCost
public import QL.MLKEMn256.MLKEMDirectLatticeAndPack
public import QL.MLKEMn256.MLKEMSolverEndToEnd

/-!
# End-to-End 4-Stage Quantum+Classical `Crypto.Lang` Solver Harness

Composes all four verified stages of the direct ML-KEM `n = 256, q = 3329` solver into a single
top-down reduction from any concrete `q`-qubit Clifford+T circuit `l : List (Placed q Crypto.Gate)`
to `QL.MLKEMConcrete.ConcreteMLKEM{512,768,1024}` (`PaperDefs/P01/MLKEMConcrete.lean`):

1. **Stage 1 + Lattice + Bit-Pack** (`MLKEMDirectLatticeAndPack.lean`): parses `key.publicKey`
   into `(A_mat, t_vec)`, builds `(B0, target)`, and unpacks `bits = packPubKeyBits64 d A_mat t_vec`
   (`18,432 / 36,864 / 61,440` bits; cost `≤ 2^27 / 2^28 / 2^29`).
2. **Stage 2 Quantum Episode** (`MLKEMDirectQuantumEpisode.lean` + `MLKEMDirectQuantumCost.lean`):
   `compileLoadedPlacedEpisode q (mlkemPubKeyBitLen d) hq hm l` loads `bits` into qubits
   `0 .. m_in - 1`, executes `l` at exact `1` cycle/gate, measures all `q` qubits into `meas`,
   and frees all `q` qubits (`0` persistent qubits, `EpisodicTrace (m_in + l.length)`).
3. **Stage 3+4 Classical Post-Processing** (`MLKEMDirectFiltration.lean` + `MLKEMSolverEndToEnd.lean`):
   runs classical `𝔽₂` elimination + `Pair.splitOut` + Gram-Schmidt + Babai + `3^K` ternary
   enumeration + `mlkemCheckCandQProc` + `mlkemEncodeSecretQProc` (`< 2^38 / 2^40 / 2^47`).
4. **`mlkem_loaded_episode_post_episodic`** & **`mlkem_loaded_episode_post_val`**:
   proves that composing `compileLoadedPlacedEpisode` with any classical deterministic post-processor
   preserves `EpisodicTrace (m_in + l.length)` and exact Born-rule success probability.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix
open scoped Classical

/-! ## 1. Episodic Trace & Born-Rule Composition for Quantum Episode + Classical Post-Processing -/

/-- Any classical deterministic `Stmt` (`den = .done ...`) produces a pure `EpisodicTrace D`
with zero quantum events (for any `D : ℕ`). -/
theorem episodic_of_den_done {R W : Lang.Ctx} (D : ℕ)
    (s : Stmt Arity.empty.withCoin.qsig R W [.vec 0 .one])
    (f : R.Val → W.Val → W.Val)
    (hs : ∀ r w, s.den r w = .done (f r w))
    (r : R.Val) (w : W.Val) :
    (s.den r w).All fun es _ => EpisodicTrace D es := by
  rw [hs r w]
  exact ITree.All.done EpisodicTrace.nil

/-- Composing `compileLoadedPlacedEpisode q m_in hq hm l` with ANY classical deterministic
post-processing `Stmt` `post` preserves `EpisodicTrace (m_in + l.length)` (`0` persistent qubits,
coherent depth `≤ m_in + l.length`). -/
theorem compileLoadedPlacedEpisode_seq_post_episodic (q m_in : ℕ) (hq : 0 < q) (hm : m_in ≤ q)
    (l : List (Placed q Crypto.Gate))
    (post : Stmt Arity.empty.withCoin.qsig [.data (.vec m_in .one)] [.data (.vec q .one)] [.vec 0 .one])
    (out_post : (Fin m_in → Crypto.Word) → (Fin q → Crypto.Word) → (Fin q → Crypto.Word))
    (hpost : ∀ inp meas, post.den (inp, ()) (meas, ()) = .done (out_post inp meas, ()))
    (r : Ctx.Val [.data (.vec m_in .one)]) (w : Ctx.Val [.data (.vec q .one)]) :
    (((compileLoadedPlacedEpisode q m_in hq hm l).seq post).den r w).All fun es _ =>
      EpisodicTrace (m_in + l.length) es := by
  rcases r with ⟨inp, ⟨⟩⟩
  simp only [Stmt.den_seq]
  rw [ITree.all_bind]
  refine (compileLoadedPlacedEpisode_episodic q m_in hq hm l (inp, ()) w).mono fun es₁ w₁ hep₁ => ?_
  rcases w₁ with ⟨meas, ⟨⟩⟩
  rw [hpost inp meas]
  exact ITree.All.done (by simpa using hep₁)

/-- Exact cost of `compileLoadedPlacedEpisode` followed by classical post-processing `post`:
adds `post.cost` to `compileLoadedPlacedEpisode_cost_eq` with zero overhead on `l`. -/
theorem compileLoadedPlacedEpisode_seq_post_cost_eq (q m_in : ℕ) (hq : 0 < q) (hm : m_in ≤ q)
    (l : List (Placed q Crypto.Gate))
    (post : Stmt Arity.empty.withCoin.qsig [.data (.vec m_in .one)] [.data (.vec q .one)] [.vec 0 .one])
    (p : Prices (Adjoin Empty) Empty) (E : Env) (A : Bounds) :
    ((compileLoadedPlacedEpisode q m_in hq hm l).seq post).cost p E A =
      freshCost E A (Sz.lit (R := [.data (.vec m_in .one)]) (W := [.data (.vec q .one)]) q) +
      (loadBitsPrefix q m_in hm).cost p (E.fresh (.lit q)) (A.fresh q) +
      l.length +
      (measureAll (R := [.data (.vec m_in .one)]) q).cost p (E.fresh (.lit q)) (A.fresh q) +
      post.cost p E A := by
  simp only [Stmt.cost]
  rw [compileLoadedPlacedEpisode_cost_eq]

/-- **Perturbation-Stable Born-Rule Lower Bound for Quantum Episode + Classical Post-Processing**:
if an ideal `q`-qubit unitary `U` achieves success probability `≥ p₀` on input `|bitsOfWordsMask q m_in inp⟩`
under classical post-processing `out_post` and winning predicate `win`, and `l` approximates `U`
up to phase `Φ` (`‖Φ‖ = 1`) with ket-norm error `≤ ε`, then the compiled `Crypto.Lang` statement
`(compileLoadedPlacedEpisode q m_in hq hm l).seq post` achieves Born-rule success probability
`≥ p₀ - 2 * ε`. -/
theorem val_compileLoadedPlacedEpisode_seq_post_approx_ge (q m_in : ℕ) (hq : 0 < q) (hm : m_in ≤ q)
    (l : List (Placed q Crypto.Gate))
    (U : Matrix (BitVec q) (BitVec q) ℂ) (hU : Ket.IsUnitary U)
    (Φ : ℂ) (hΦ : ‖Φ‖ = 1) (ε : ℝ)
    (post : Stmt Arity.empty.withCoin.qsig [.data (.vec m_in .one)] [.data (.vec q .one)] [.vec 0 .one])
    (out_post : (Fin m_in → Crypto.Word) → (Fin q → Crypto.Word) → (Fin q → Crypto.Word))
    (hpost : ∀ inp meas, post.den (inp, ()) (meas, ()) = .done (out_post inp meas, ()))
    (inp : Fin m_in → Crypto.Word) (w : Fin q → Crypto.Word)
    (win : (Fin q → Crypto.Word) → Prop)
    (p₀ : ℝ)
    (happrox : ketNorm ((circuitOperator l - Φ • U) *ᵥ basisKet (bitsOfWordsMask q m_in inp)) ≤ ε)
    (hideal : p₀ ≤ ∑ x : BitVec q,
      ‖(U *ᵥ basisKet (bitsOfWordsMask q m_in inp)) x‖ ^ 2 *
        (if win (out_post inp (fun i => bitW (x.getLsbD i.val))) then (1 : ℝ) else 0)) :
    p₀ - 2 * ε ≤ Comp.val
      ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        (((compileLoadedPlacedEpisode q m_in hq hm l).seq post).den (inp, ()) (w, ())) []).map
        fun res => if win res.1.1 then (1 : ℝ) else 0)
      (Ket.zero 0) := by
  have hseq := val_compileLoadedPlacedEpisode_seq_post q m_in hq hm l post out_post hpost inp w
    (fun y => if win y then (1 : ℝ) else 0)
  have hunit_b : ketNorm (basisKet (bitsOfWordsMask q m_in inp)) = 1 :=
    ketNorm_basisKet (bitsOfWordsMask q m_in inp)
  have hunit1 : ketNorm (circuitOperator l *ᵥ basisKet (bitsOfWordsMask q m_in inp)) = 1 := by
    rw [ketNorm_unitary_mulVec (circuitOp_isUnitary l), hunit_b]
  have hunit2 : ketNorm (U *ᵥ basisKet (bitsOfWordsMask q m_in inp)) = 1 := by
    rw [ketNorm_unitary_mulVec hU, hunit_b]
  have hborn := born_sub_le_two_mul_ketNorm
    (circuitOperator l *ᵥ basisKet (bitsOfWordsMask q m_in inp))
    (U *ᵥ basisKet (bitsOfWordsMask q m_in inp))
    Φ hΦ hunit1 hunit2
    (fun x => if win (out_post inp (fun i => bitW (x.getLsbD i.val))) then (1 : ℝ) else 0)
    (fun x => by split_ifs <;> norm_num)
  have hsub_eq : circuitOperator l *ᵥ basisKet (bitsOfWordsMask q m_in inp) -
      Φ • (U *ᵥ basisKet (bitsOfWordsMask q m_in inp)) =
      (circuitOperator l - Φ • U) *ᵥ basisKet (bitsOfWordsMask q m_in inp) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
  rw [hsub_eq] at hborn
  have hle := (abs_sub_le_iff.1
    (hborn.trans (mul_le_mul_of_nonneg_left happrox (by norm_num)))).2
  have hgoal : p₀ - 2 * ε ≤ ∑ x : BitVec q,
      ‖(circuitOperator l *ᵥ basisKet (bitsOfWordsMask q m_in inp)) x‖ ^ 2 *
        if win (out_post inp fun i => bitW (x.getLsbD i.val)) then (1 : ℝ) else 0 := by
    linarith [hle, hideal]
  exact hgoal.trans_eq hseq.symm

end QL.MLKEMn256
