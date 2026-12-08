/-
Copyright (c) 2026. All rights reserved.
-/

-- NOTE: deliberately no `module` header in this file. With `module`, a newly added file in this
-- tree compiles to a public `.olean` that contains none of its declarations (they all land in
-- `<Module>.olean.private`), so importers cannot see them; the signature is then invisible to
-- `Solution/` and to any other consumer. Non-`module` files still import `module` files normally.

import QL.MLKEMn256.MLKEMDirectProdLayerHSP
import QL.MLKEMn256.MLKEMDirectStackComplete
import QL.MLKEMn256.MLKEMDirectFiltrationBridge
import QL.MLKEMn256.DoublingCongruenceTower
import QL.MLKEMn256.MLKEM768And1024LayerRecovery

/-!
# The 14 layer episodes as a definition: wiring the sub-`2^256` certificate

`mlkem512_directComplete_sub2pow256_of_placed` (`MLKEMDirectStackComplete.lean:1219`) concludes

```lean
∃ program Q, program.Uses (keyRecovery ⟨2,3,2,10,4⟩ 256 3329).ar.withCoin [256,2]
    { time := 2^245, qubits := Q, space := 2^245, depth := mlkemPubKeyBitLen 2 + L_ep, … } …
  ∧ program.SolvesAllInstancesButFraction … (fraction := 2 ^ (-256/2^6))
```

from eight arguments: a wire count `q`, an episode length bound `L_ep`, three numeric side
conditions `hmin / hq / hL`, the family `circuits : Fin 14 → List (Placed q Crypto.Gate)`, its length
bound `hlen`, and the per-key success bound `hstage2_proj_hit`.

Until now the circuit family was a *binder*: nothing in the tree produced those 14 gate lists.
This file produces them. `mlkemProdLayerEpisodePlaced` already builds one concrete native placed
episode per doubling-tower layer, with the unconditional length bound
`mlkemProdLayerEpisodePlaced_length_lt … : length < 2^76` (`MLKEMDirectProdLayerHSP.lean:365`,
which itself discharges through `stabHSPEpisodePlaced_length`, `kleinPrep256_concrete_budgets` and
`mlkemProductLayerAction256_length_lt`). Indexing it by the layer gives:

* `mlkemLayerWires u` — the shared wire count `u·u·128 + ctrlActionRegWires u 256 15 0`;
* `mlkemLayerCircuitFamily` — `Fin 14 → List (Placed (mlkemLayerWires u) Crypto.Gate)`;
* `mlkemLayerCircuitFamily_length_lt_two_pow76` — every member has `< 2^76` gates;
* `mlkemLayerWires_5_hmin / _hq / _hL` — the three numeric side conditions at `u = 5`
  (ML-KEM-512), each discharged by `decide`;
* `mlkem512_applyLayerFamily` — the partial application of the end-to-end theorem with **all** of
  `q, L_ep, hmin, hq, hL, circuits, hlen` supplied. Its inferred type is a function of exactly
  **one** remaining argument: the per-key success bound.

So the sub-`2^256` certificate is now a function of one hypothesis, and that hypothesis is no longer
a promise about unknown circuits: `val_mlkemProdLayerEpisode_ge`
(`MLKEMDirectProdLayerHSP.lean:380`) already proves, for the *same* `mlkemProdLayerEpisodePlaced`
circuits, the per-layer Born-rule bound

```lean
1/2 - 2*(δ + (r_k*b_k) * 2^(-prec : ℝ)) ≤ Pr[y ∈ xorOrth {x | mlkemLayerQuotHom u 128 15 j hj x ∈ K} \ K_cur]
```

whose remaining inputs are instantiation lemmas: `hhides` (`Sieve.Hides`, available unconditionally
for the class state at `ν = r` copies from `MLKEMDirectClassHides.lean:57`, modulo the `hstores`
sieve-radius obligation), `hnear` (Klein angle-SLP accuracy, `≤ 2^(-36)` via
`MLKEMDirectKlein56AndLoader.lean`), `hrep_eq` (the representation acts as matrix action on the
embedded state), `hK_sub / hK_ne` (finite combinatorics of the growing recovered subgroup), and the
public-key matrix data `I_bv / Ms / Madjs` with `hI / hinv_l / hinv_r`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 400000
set_option linter.defProp false

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm Crypto.Quantum QL QL.Minimal QL.Minimal.MLKEMLike QL.MLWE QL.KEM

/-! ## 1. The shared wire count -/

/-- Wire count of one doubling-tower layer episode: the `u × u` matrix-of-polynomials register
`u·u·128` (each of the `u·u` ring elements stored as `128` bits of a `256`-coefficient polynomial
image) plus the controlled-layer-action register block. -/
abbrev mlkemLayerWires (u : ℕ) : ℕ :=
  u * u * 128 + ctrlActionRegWires u 256 15 0

/-! ## 2. The 14 layer episodes, as a definition -/

/-- **The 14 concrete layer episodes.** One `mlkemProdLayerEpisodePlaced` per doubling-tower layer,
indexed by the layer, sharing a wire count. This is the object the end-to-end theorems have been
taking as an unbound `circuits` binder. -/
noncomputable def mlkemLayerCircuitFamily
    (u r_k b_k j_k prec : ℕ)
    (angleSLPs : Fin 14 → Fin (r_k * b_k) → List (BoolGate (u * u * 128 + ctrlActionRegWires u 256 15 0)))
    (angleWires : Fin 14 → Fin j_k → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (targs : Fin 14 → Fin (r_k * b_k) → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (hdisj : ∀ (i : Fin 14) (round : Fin (r_k * b_k)) (bit : Fin j_k),
      angleWires i bit ≠ targs i round)
    (I_bv : BitVec (u * u * 256 * 15))
    (Ms Madjs : Fin 14 → Fin (u * u * 128) → BitVec (u * u * 256 * 15)) :
    Fin 14 → List (Placed (u * u * 128 + ctrlActionRegWires u 256 15 0) Crypto.Gate) :=
  fun i => mlkemProdLayerEpisodePlaced u r_k b_k j_k prec (angleSLPs i) (angleWires i) (targs i)
    (hdisj i) I_bv (Ms i) (Madjs i)

/-- **Every member of the family has fewer than `2^76` native gates**, unconditionally in the layer
index and in the public-key / angle data. Stated at the concrete ML-KEM round counts
(`r_k·b_k = 1536·15` angle-SLP rounds, `j_k = 24` rotation wires), which is the regime where
`mlkemProdLayerEpisodePlaced_length_lt` is proved. -/
theorem mlkemLayerCircuitFamily_length_lt_two_pow76
    (u : ℕ) (hu4 : 4 ≤ u) (hu6 : u ≤ 6)
    (angleSLPs : Fin 14 → Fin (1536 * 15) → List (BoolGate (u * u * 128 + ctrlActionRegWires u 256 15 0)))
    (hL_ang : ∀ (i : Fin 14) (round : Fin (1536 * 15)), (angleSLPs i round).length ≤ 2 ^ 30)
    (angleWires : Fin 14 → Fin 24 → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (targs : Fin 14 → Fin (1536 * 15) → Fin (u * u * 128 + ctrlActionRegWires u 256 15 0))
    (hdisj : ∀ (i : Fin 14) (round : Fin (1536 * 15)) (bit : Fin 24),
      angleWires i bit ≠ targs i round)
    (I_bv : BitVec (u * u * 256 * 15))
    (Ms Madjs : Fin 14 → Fin (u * u * 128) → BitVec (u * u * 256 * 15))
    (i : Fin 14) :
    (mlkemLayerCircuitFamily u 1536 15 24 24 angleSLPs angleWires targs hdisj I_bv Ms Madjs i).length
      < 2 ^ 76 :=
  mlkemProdLayerEpisodePlaced_length_lt u hu4 hu6 (angleSLPs i) (hL_ang i)
    (angleWires i) (targs i) (hdisj i) I_bv (Ms i) (Madjs i)

/-! ## 3. The ML-KEM-512 side conditions, discharged -/

/-- `mlkemPubKeyBitLen 2 ≤ mlkemLayerWires 5`: the episode has room for the packed public key. -/
theorem mlkemLayerWires_5_hmin : mlkemPubKeyBitLen 2 ≤ mlkemLayerWires 5 := by decide

/-- `mlkemLayerWires 5 < 2^50`: the per-episode output bank fits the end-to-end theorem's range. -/
theorem mlkemLayerWires_5_hq : mlkemLayerWires 5 < 2 ^ 50 := by decide

/-- `2^76 ≤ 2^220`: the gate bound satisfies the theorem's episode-length ceiling. -/
theorem mlkemLayerWires_5_hL : (2 : ℕ) ^ 76 ≤ 2 ^ 220 := by decide

/-- `0 < mlkemLayerWires 5`: the episode compiler needs a nonempty register block. -/
theorem mlkemLayerWires_5_pos : 0 < mlkemLayerWires 5 := by decide

/-- `5 * 5 * 128 <= mlkemLayerWires 5`: the matrix block of the public key fits the episode. -/
theorem mlkemLayerWires_5_hm : 5 * 5 * 128 <= mlkemLayerWires 5 := by decide

/-- The measurement width produced by the 14-layer Stage 2 bank: fourteen copies of one layer's
`k · L · r_k · n_r`-sized measurement block, each coordinate 128 bits wide. -/
abbrev mlkemStage2BankMeasBits : ℕ :=
  14 * (5 * 5 * 128 * 28 * ((2 * 2 + 1) * (2 * 2 + 1) * 128))

/-! ## 4. The end-to-end certificate as a function of ONE argument -/

/-- **The wiring is complete, and the type is inferred on purpose**: the remaining-hypothesis
statement is long, and letting Lean infer it keeps this declaration in sync with
`mlkem512_directComplete_sub2pow256_of_placed` instead of duplicating its conclusion. Its type is
`∀ (angleSLPs) (_ : each has ≤ 2^30 gates) (angleWires) (targs) (hdisj) (I_bv) (Ms) (Madjs),
   (per-key success bound for the bank assembled from THESE 14 episodes) →
   ∃ program Q, program.Uses (keyRecovery ⟨2,3,2,10,4⟩ 256 3329).ar.withCoin [256,2]
       { time := 2^245, space := 2^245, depth := mlkemPubKeyBitLen 2 + 2^76, queries := 0, qubits := Q }
       ∧ program.SolvesAllInstancesButFraction … (2^(-256/2^6))`. -/
def mlkem512_applyLayerFamily
    (angleSLPs : Fin 14 → Fin (1536 * 15) → List (BoolGate (mlkemLayerWires 5)))
    (hL_ang : ∀ (i : Fin 14) (round : Fin (1536 * 15)), (angleSLPs i round).length ≤ 2 ^ 30)
    (angleWires : Fin 14 → Fin 24 → Fin (mlkemLayerWires 5))
    (targs : Fin 14 → Fin (1536 * 15) → Fin (mlkemLayerWires 5))
    (hdisj : ∀ (i : Fin 14) (round : Fin (1536 * 15)) (bit : Fin 24),
      angleWires i bit ≠ targs i round)
    (I_bv : BitVec (5 * 5 * 256 * 15))
    (Ms Madjs : Fin 14 → Fin (5 * 5 * 128) → BitVec (5 * 5 * 256 * 15)) :=
  mlkem512_directComplete_sub2pow256_of_placed (mlkemLayerWires 5) (2 ^ 76)
    mlkemLayerWires_5_hmin mlkemLayerWires_5_hq mlkemLayerWires_5_hL
    (mlkemLayerCircuitFamily 5 1536 15 24 24 angleSLPs angleWires targs hdisj I_bv Ms Madjs)
    fun i => Nat.le_of_lt
      (mlkemLayerCircuitFamily_length_lt_two_pow76 5 (by decide) (by decide)
        angleSLPs hL_ang angleWires targs hdisj I_bv Ms Madjs i)


/-! ## 5. Wiring the placed bank into the CUBE-based end-to-end theorem -/

/-- **The placed 14-episode bank, wired into the `3^K`-list (cube) route.**
`mlkem512_directFullSolver_of_filtrationListHit` concludes
`∃ program, program.Uses … { time := T, space := T, depth := D, queries := 0 } ∧
program.SolvesAllInstancesButFraction … (fraction := 2^(-256/2^6))`, and its Stage 2 success
hypothesis is the *filtration-list* predicate
`Stage2FiltrationListHit (p := ⟨2,3,2,10,4⟩) g 4 1785 R_gf2 W_gf2 q_meas extractFn key meas`
(at `K = J-1 = 4`, so `3^4 = 81` candidates), **not** the rank-1 projector predicate.

This definition supplies everything on the quantum side: the concrete 14 layer circuits, their
`< 2^76` gate bound, the episodicity of the compiled bank at depth
`D = mlkemPubKeyBitLen 2 + 2^76`, and all wire-count side conditions. What remains as arguments is
exactly the classical Stage 3-4 layer and the cover bound:

* `extract` / `extractFn` / `hextract` — an enumerating classical post-processor whose `vecs`
  component is non-degenerate at `K = 4` (the shipped `mlkemFullExtractBoxFn` has `K = 0`, so a
  `K = 4` variant built on `mlkemTernaryEnumQProc` is required);
* `hT` — the runtime bound for the composed solver;
* `hstage2_filt` — `2/3 ≤ Pr[keySecretWords key ∈ TernaryCube (filtrationCentre …) (filtrationVecs …)]`,
  discharged per `MLKEMDirectFiltrationBridge.stage2FiltrationListHit_of_cover` once the descent
  reaches the secret, which is where `val_mlkemProdLayerEpisode_ge` attaches. -/
def mlkem512_placedBank_cube
    (g R_gf2 W_gf2 T : ℕ) (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (angleSLPs : Fin 14 → Fin (1536 * 15) → List (BoolGate (mlkemLayerWires 5)))
    (hL_ang : ∀ (i : Fin 14) (round : Fin (1536 * 15)), (angleSLPs i round).length ≤ 2 ^ 30)
    (angleWires : Fin 14 → Fin 24 → Fin (mlkemLayerWires 5))
    (targs : Fin 14 → Fin (1536 * 15) → Fin (mlkemLayerWires 5))
    (hdisj : ∀ (i : Fin 14) (round : Fin (1536 * 15)) (bit : Fin 24),
      angleWires i bit ≠ targs i round)
    (I_bv : BitVec (5 * 5 * 256 * 15))
    (Ms Madjs : Fin 14 → Fin (5 * 5 * 128) → BitVec (5 * 5 * 256 * 15)) :=
  let q := mlkemLayerWires 5
  let D := mlkemPubKeyBitLen 2 + 2 ^ 76
  let hq0 : 0 < q := mlkemLayerWires_5_pos
  let hm : 5 * 5 * 128 ≤ q := mlkemLayerWires_5_hm
  let fam := mlkemLayerCircuitFamily 5 1536 15 24 24 angleSLPs angleWires targs hdisj I_bv Ms Madjs
  let hlen : ∀ i : Fin 14, (fam i).length ≤ 2 ^ 76 := fun i =>
    Nat.le_of_lt (mlkemLayerCircuitFamily_length_lt_two_pow76 5 (by decide) (by decide)
      angleSLPs hL_ang angleWires targs hdisj I_bv Ms Madjs i)
  let episodes : Fin 14 → Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen 2) .one)] [.data (.vec q .one)] [.vec 0 .one] :=
    fun i => compileLoadedPlacedEpisode q (mlkemPubKeyBitLen 2) hq0 mlkemLayerWires_5_hmin (fam i)
  mlkem512_directFullSolver_of_filtrationListHit g R_gf2 W_gf2 mlkemStage2BankMeasBits D T
    hR_gf2 hW_gf2
    (mlkemDirectStage2BankStmt 2 28 (5 * 5 * 128) q hm episodes)
    (mlkemDirectStage2BankStmt_episodic 2 28 (5 * 5 * 128) q D hm episodes
      fun i r w =>
        (compileLoadedPlacedEpisode_episodic q (mlkemPubKeyBitLen 2) hq0 mlkemLayerWires_5_hmin
          (fam i) r w).mono
          fun es _ hep => episodicTrace_mono (Nat.add_le_add_left (hlen i) _) hep)


/-! ## 6. The placed bank with the concrete `K = 4` classical `extract` attached -/

/-- **ML-KEM-512 certificate data, quantum side and classical `extract` both concrete.**
Instantiate the cube route at the classical stack
`mlkemFullExtractCubeStmt 2 4 (5*5*128*28) (5*256) (5*5*128) 3 1785`, i.e. `d = 2`, list level
`K = J - 1 = 4`, `R_bank = 5·5·128·28 = 89600` measurement rows of `(2d+1)²·128 = 3200` words,
`cap = 5·256 = 1280` projector slots, box parameters `η₁ = 3`, `R = 1785`, and `g = R_gf2 = W_gf2 = 1`
(the tuple stage emits one identity-normalized basis row block). Its input width
`14 · (89600 · 3200)` is definitionally the Stage 2 bank output width `mlkemStage2BankMeasBits`,
so `hextract` is discharged outright by `den_mlkemFullExtractCubeStmt`.

What is left as an argument is exactly two things: the runtime bound `hT` for the composed solver,
and the Stage 2 success bound (which by `cubeHit_le_filtrationListHit_indicator_512` follows from a
ternary-cover bound). -/
def mlkem512_placedBank_cube_extract (T : ℕ)
    (angleSLPs : Fin 14 → Fin (1536 * 15) → List (BoolGate (mlkemLayerWires 5)))
    (hL_ang : ∀ (i : Fin 14) (round : Fin (1536 * 15)), (angleSLPs i round).length ≤ 2 ^ 30)
    (angleWires : Fin 14 → Fin 24 → Fin (mlkemLayerWires 5))
    (targs : Fin 14 → Fin (1536 * 15) → Fin (mlkemLayerWires 5))
    (hdisj : ∀ (i : Fin 14) (round : Fin (1536 * 15)) (bit : Fin 24),
      angleWires i bit ≠ targs i round)
    (I_bv : BitVec (5 * 5 * 256 * 15))
    (Ms Madjs : Fin 14 → Fin (5 * 5 * 128) → BitVec (5 * 5 * 256 * 15)) :=
  mlkem512_placedBank_cube 1 1 1 T (by decide) (by decide)
    angleSLPs hL_ang angleWires targs hdisj I_bv Ms Madjs
    (mlkemFullExtractCubeStmt 2 4 (5 * 5 * 128 * 28) (5 * 256) (5 * 5 * 128) 3 1785
      (by decide) (by decide))
    (mlkemFullExtractCubeFn 2 4 (5 * 5 * 128 * 28) (5 * 256) (5 * 5 * 128) 3 1785 (by decide))
    (den_mlkemFullExtractCubeStmt 2 4 (5 * 5 * 128 * 28) (5 * 256) (5 * 5 * 128) 3 1785
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))


/-! ## 7. The runtime bound `hT` -/

/-- The classical half of the solver at the cube instantiation: `stage2 = .skip`, the `K = 4`
cube `extract`, and the `MLKEMDirectFullSolverMain` plumbing at
`d = 2, g = 1, K = 4, R = 1785, R_gf2 = W_gf2 = 1`, measurement width
`mlkemStage2BankMeasBits = 14 · ((5·5·128·28) · (2·2+1)²·128)`. -/
abbrev mlkem512CubeClassicalMain :
    Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 2) :=
  mlkemDirectFullSolverMain 2 1 4 1785 1 1 mlkemStage2BankMeasBits
    (by decide) (by decide) (by decide) .skip
    (mlkemFullExtractCubeStmt 2 4 ((5 * 5 * 128) * 28) (5 * 256) (5 * 5 * 128) 3 1785
      (by decide) (by decide))

/-- **`kernel_le`-verified runtime bound for the cube classical half.** Same measurement width and
same `RREF` / generator / projector / box pipeline as `mlkem512_directClassical_runtime_le`
(`MLKEMDirectExtractCost.lean:316`, which gives `<= 2^65` at `K = 0`); the only difference is the
`K = 4` direction block, i.e. `zeroVecProc (4 * (2 * 256))` writing `2048` words. Bounded by
`2^66` with room to spare. -/
theorem mlkem512_cubeClassical_runtime_le :
    let M := mlkemDirectFullSolverMain 2 1 4 1785 1 1 mlkemStage2BankMeasBits
      (by decide) (by decide) (by decide) .skip
      (mlkemFullExtractCubeStmt 2 4 ((5 * 5 * 128) * 28) (5 * 256) (5 * 5 * 128) 3 1785
        (by decide) (by decide))
    M.code.overhead + (Prog.wt 256 + Prog.wt 2) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 66 := by
  intro M
  have h1 : M.code.overhead ≤ 2 ^ 14 := by kernel_le
  have h2 : Prog.wt 256 + Prog.wt 2 ≤ 10 := by kernel_le
  have h3 : M.cost Arity.empty.withCoin.prices ≤ 2 ^ 66 - 2 ^ 15 := by kernel_le
  omega

/-- **`hT`, reduced to one bank-cost obligation.** `mlkemDirectFullSolverMain_stage2_replace_runtime_le`
is generic in `(d g K R R_gf2 W_gf2 q_meas)`, in `stage2` and in `extract`, so it applies to the
`K = 4` cube instantiation; combined with the `kernel_le` bound on the cube classical half this gives
`<= 2^66 + C_s2`, where `C_s2` is the overhead-plus-cost of the Stage 2 bank at the stub environment.
Mirrors `mlkem512_directFullSolver_runtime_le_of_stage2` (`MLKEMDirectExtractCost.lean:437`), whose
`2^65` is the `K = 0` box instance. -/
theorem mlkem512_cubeSolver_runtime_le_of_bank (C_s2 : ℕ)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen 2) .one)]
      [.data (.vec mlkemStage2BankMeasBits .one)] [.vec 0 .one])
    (hstage2 : ∀ (E_s2 : Env) (B_s2 : Bounds),
      E_s2.R = [.mem (.lit (mlkemStubBitsBase 2))] →
      E_s2.W = [.mem (.lit (mlkemStubMeasBase 2))] →
      E_s2.Q = [.mem (.lit 0)] →
      E_s2.top = .lit (mlkemStubTopBase 2 1 4 1 1 mlkemStage2BankMeasBits) →
      (stage2.code E_s2).overhead + stage2.cost Arity.empty.withCoin.prices E_s2 B_s2 ≤ C_s2) :
    let M := mlkemDirectFullSolverMain 2 1 4 1785 1 1 mlkemStage2BankMeasBits
      (by decide) (by decide) (by decide) stage2
      (mlkemFullExtractCubeStmt 2 4 ((5 * 5 * 128) * 28) (5 * 256) (5 * 5 * 128) 3 1785
        (by decide) (by decide))
    M.code.overhead + (Prog.wt 256 + Prog.wt 2) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 66 + C_s2 := by
  intro M
  rcases mlkemDirectFullSolverMain_stage2_replace_runtime_le 2 1 4 1785 1 1
      mlkemStage2BankMeasBits (by decide) (by decide) (by decide) stage2
      (mlkemFullExtractCubeStmt 2 4 ((5 * 5 * 128) * 28) (5 * 256) (5 * 5 * 128) 3 1785
        (by decide) (by decide))
      Arity.empty.withCoin.prices with
    ⟨E_s2, B_s2, hR, hW, hQ, htop, hle⟩
  have hc := mlkem512_cubeClassical_runtime_le
  have hs := hstage2 E_s2 B_s2 hR hW hQ htop
  dsimp only [M] at M ⊢
  omega


/-- **ML-KEM-512: the composed solver's runtime is at most `2^104`.**
No hypothesis about circuits, gates, wires, banks or classical code remains: the bound is obtained
from `mlkem512_cubeSolver_runtime_le_of_bank` (`<= 2^66 + C_s2`), the bank bound
`multiLayerBankStage2Stmt_of_sampleBankBlocks_runtime_le` at
`m_in = mlkemPubKeyBitLen 2, L = 14, K = (5*5*128)*28 = 89600, m = (2*2+1)*(2*2+1)*128 = 3200,
N = mlkemLayerWires 5, s = 28, numBlocks = 5*5*128`, and the per-episode bound
`compileLoadedPlacedEpisode_overhead_and_cost_le` (`<= 25*m_in + 15*q + 60 + 14*length`, hence
`C_ep <= 2^81` for `length <= 2^76` and `q < 2^50`). -/
theorem mlkem512_placedBank_cube_hT
    (angleSLPs : Fin 14 → Fin (1536 * 15) → List (BoolGate (mlkemLayerWires 5)))
    (hL_ang : ∀ (i : Fin 14) (round : Fin (1536 * 15)), (angleSLPs i round).length ≤ 2 ^ 30)
    (angleWires : Fin 14 → Fin 24 → Fin (mlkemLayerWires 5))
    (targs : Fin 14 → Fin (1536 * 15) → Fin (mlkemLayerWires 5))
    (hdisj : ∀ (i : Fin 14) (round : Fin (1536 * 15)) (bit : Fin 24),
      angleWires i bit ≠ targs i round)
    (I_bv : BitVec (5 * 5 * 256 * 15))
    (Ms Madjs : Fin 14 → Fin (5 * 5 * 128) → BitVec (5 * 5 * 256 * 15)) :
    let q := mlkemLayerWires 5
    let fam := mlkemLayerCircuitFamily 5 1536 15 24 24 angleSLPs angleWires targs hdisj I_bv Ms Madjs
    let episodes : Fin 14 → Stmt Arity.empty.withCoin.qsig
        [.data (.vec (mlkemPubKeyBitLen 2) .one)] [.data (.vec q .one)] [.vec 0 .one] :=
      fun i => compileLoadedPlacedEpisode q (mlkemPubKeyBitLen 2) mlkemLayerWires_5_pos
        mlkemLayerWires_5_hmin (fam i)
    let bank := mlkemDirectStage2BankStmt 2 28 (5 * 5 * 128) q mlkemLayerWires_5_hm episodes
    let M := mlkemDirectFullSolverMain 2 1 4 1785 1 1 mlkemStage2BankMeasBits
      (by decide) (by decide) (by decide) bank
      (mlkemFullExtractCubeStmt 2 4 ((5 * 5 * 128) * 28) (5 * 256) (5 * 5 * 128) 3 1785
        (by decide) (by decide))
    M.code.overhead + (Prog.wt 256 + Prog.wt 2) + M.cost Arity.empty.withCoin.prices ≤ 2 ^ 104 := by
  intro q fam episodes bank M
  have hq' : q < 2 ^ 50 := mlkemLayerWires_5_hq
  have hmin' : mlkemPubKeyBitLen 2 ≤ q := mlkemLayerWires_5_hmin
  refine Nat.le_trans (mlkem512_cubeSolver_runtime_le_of_bank (2 ^ 104 - 2 ^ 66) bank ?_) ?_
  · intro E B hR hW hQ htop
    have hbank := multiLayerBankStage2Stmt_of_sampleBankBlocks_runtime_le
      (mlkemPubKeyBitLen 2) 14 ((5 * 5 * 128) * 28) ((2 * 2 + 1) * (2 * 2 + 1) * 128) q 28
      (5 * 5 * 128) mlkemLayerWires_5_hm (by omega) episodes
      (mlkemStubBitsBase 2) (mlkemStubMeasBase 2)
      (mlkemStubTopBase 2 1 4 1 1 mlkemStage2BankMeasBits)
      (by decide) (by decide) (by decide) E hR hW hQ htop
      Arity.empty.withCoin.prices B (2 ^ 81)
      fun i E_ep A_ep hR' hW' hQ' => by
        have hlen := mlkemLayerCircuitFamily_length_lt_two_pow76 5 (by decide) (by decide)
          angleSLPs hL_ang angleWires targs hdisj I_bv Ms Madjs i
        have hlen' : (fam i).length ≤ 2 ^ 76 := Nat.le_of_lt hlen
        have hc := compileLoadedPlacedEpisode_overhead_and_cost_le q (mlkemPubKeyBitLen 2)
          mlkemLayerWires_5_pos mlkemLayerWires_5_hmin (fam i)
          (mlkemStubBitsBase 2)
          (mlkemStubTopBase 2 1 4 1 1 mlkemStage2BankMeasBits
            + ((5 * 5 * 128) * 28) * ((2 * 2 + 1) * (2 * 2 + 1) * 128))
          (by decide) (by decide) (by decide) E_ep hR' hW' hQ' Arity.empty.withCoin.prices A_ep
        calc _ ≤ 25 * mlkemPubKeyBitLen 2 + 15 * q + 60 + 14 * (fam i).length := hc
          _ ≤ 2 ^ 81 := by omega
    have hbank' : (bank.code E).overhead + bank.cost Arity.empty.withCoin.prices E B ≤
        14 * ((5 * 5 * 128 * 28) * (2 ^ 81 + 38 + 11 * ((2 * 2 + 1) * (2 * 2 + 1) * 128)) +
          38 + 11 * (5 * 5 * 128 * 28 * ((2 * 2 + 1) * (2 * 2 + 1) * 128))) +
          4 * (5 * 5 * 128 * 28 * ((2 * 2 + 1) * (2 * 2 + 1) * 128)) + 4 * q + 34 := by
      simpa only [bank, episodes, mlkemDirectStage2BankStmt] using hbank
    exact Nat.le_trans hbank' (by omega)
  · omega


/-- **ML-KEM-512: one hypothesis left, with the runtime written as a numeral.**
`mlkem512_placedBank_cube_extract` at `T := 2^104`, with `hT` supplied by
`mlkem512_placedBank_cube_hT`. What remains is a single argument: the Stage 2 success bound
`hstage2_filt`, i.e. for every key with `MLWE.Decodable 1 (1311/1000) (sqrt 1785)` and
`UniqueAtBall512`, that `2/3 <= Pr[Stage2FiltrationListHit 1 4 1785 1 1 mlkemStage2BankMeasBits
(future classical extract) key meas]` over the bank assembled from THESE 14 circuits. Everything
else -- circuit construction, gate counts, wire counts, episodicity, depth, classical
post-processor denotation, runtime -- is a closed fact. -/
def mlkem512_placedBank_cube_one_hyp
    (angleSLPs : Fin 14 → Fin (1536 * 15) → List (BoolGate (mlkemLayerWires 5)))
    (hL_ang : ∀ (i : Fin 14) (round : Fin (1536 * 15)), (angleSLPs i round).length ≤ 2 ^ 30)
    (angleWires : Fin 14 → Fin 24 → Fin (mlkemLayerWires 5))
    (targs : Fin 14 → Fin (1536 * 15) → Fin (mlkemLayerWires 5))
    (hdisj : ∀ (i : Fin 14) (round : Fin (1536 * 15)) (bit : Fin 24),
      angleWires i bit ≠ targs i round)
    (I_bv : BitVec (5 * 5 * 256 * 15))
    (Ms Madjs : Fin 14 → Fin (5 * 5 * 128) → BitVec (5 * 5 * 256 * 15)) :=
  mlkem512_placedBank_cube_extract (2 ^ 104)
    angleSLPs hL_ang angleWires targs hdisj I_bv Ms Madjs
    (mlkem512_placedBank_cube_hT angleSLPs hL_ang angleWires targs hdisj I_bv Ms Madjs)


/-- **The two resource numerals in the certificate are below `2^256`.** -/
theorem mlkem512_cube_time_lt_two_pow256 : (2 : ℕ) ^ 104 < 2 ^ 256 := by decide

/-- The circuit depth of the same certificate: `mlkemPubKeyBitLen 2` input-loading plus one
`< 2^76`-gate episode, below `2^256`. -/
theorem mlkem512_cube_depth_lt_two_pow256 : mlkemPubKeyBitLen 2 + 2 ^ 76 < 2 ^ 256 := by decide


/-! ## 8. A concrete wire layout, so the angle-SLP length bound applies -/

/-- At least `128` wires are available in one layer episode for every `0 < u`, so the layout below
fits. -/
theorem mlkemLayerWires_ge_128 (u : ℕ) (hu : 0 < u) : 128 <= mlkemLayerWires u := by
  show 128 ≤ u * u * 128 + ctrlActionRegWires u 256 15 0
  have h : 128 ≤ u * u * 128 := by nlinarith
  exact Nat.le_trans h (Nat.le_add_right _ _)

private theorem mlkemWireBound (u : ℕ) (hu : 0 < u) :
    ∀ (_x : ℕ), _x < 128 → _x < mlkemLayerWires u := fun _x hx =>
  Nat.lt_of_lt_of_le hx (mlkemLayerWires_ge_128 u hu)

/-- Disjoint wire blocks inside one layer episode: controls `0..6`, temporaries `7..13`, control
ancillas `14..21`, prefix wires `22..(21+m)` with `m ≤ 14`, table ancillas `36..(42+m)`, and angle
wires `64..119`. -/
def mlkemCtrW (u : ℕ) (hu : 0 < u) : Fin 7 → Fin (mlkemLayerWires u) :=
  fun i => ⟨i.1, mlkemWireBound u hu _ (by omega)⟩
def mlkemTmpW (u : ℕ) (hu : 0 < u) : Fin 7 → Fin (mlkemLayerWires u) :=
  fun i => ⟨7 + i.1, mlkemWireBound u hu _ (by omega)⟩
def mlkemAncCtr (u : ℕ) (hu : 0 < u) : Fin 8 → Fin (mlkemLayerWires u) :=
  fun k => ⟨14 + k.1, mlkemWireBound u hu _ (by omega)⟩
def mlkemPrefW (u m : ℕ) (hu : 0 < u) (hm : m ≤ 14) : Fin m → Fin (mlkemLayerWires u) :=
  fun i => ⟨22 + i.1, mlkemWireBound u hu _ (by omega)⟩
def mlkemAncTbl (u m : ℕ) (hu : 0 < u) (hm : m ≤ 14) : Fin (7 + m) → Fin (mlkemLayerWires u) :=
  fun k => ⟨36 + k.1, mlkemWireBound u hu _ (by omega)⟩
def mlkemAngW (u : ℕ) (hu : 0 < u) : Fin 56 → Fin (mlkemLayerWires u) :=
  fun b => ⟨64 + b.1, mlkemWireBound u hu _ (by omega)⟩

/-- The eight disjointness/injectivity facts for the layout above. -/
theorem mlkemWiring_layout (u m : ℕ) (hu : 0 < u) (hm : m ≤ 14) :
    (∀ i : Fin 7, ∀ k : Fin 8, mlkemCtrW u hu i ≠ mlkemAncCtr u hu k) ∧
    Function.Injective (mlkemAncCtr u hu) ∧
    (∀ i : Fin 8, ∀ b : Fin 7, mlkemAncCtr u hu i ≠ mlkemTmpW u hu b) ∧
    (∀ i k : Fin 7, mlkemCtrW u hu i ≠ mlkemTmpW u hu k) ∧
    (∀ i : Fin 7, ∀ k : Fin (7 + m), mlkemCtrW u hu i ≠ mlkemAncTbl u m hu hm k) ∧
    (∀ i : Fin m, ∀ k : Fin (7 + m), mlkemPrefW u m hu hm i ≠ mlkemAncTbl u m hu hm k) ∧
    Function.Injective (mlkemAncTbl u m hu hm) ∧
    (∀ i : Fin (7 + m), ∀ b : Fin 56, mlkemAncTbl u m hu hm i ≠ mlkemAngW u hu b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k h; apply_fun Fin.val at h
    simp [mlkemCtrW, mlkemAncCtr, Fin.val_mk] at h; omega
  · intro a b h; apply Fin.ext; apply_fun Fin.val at h
    simp [mlkemAncCtr, Fin.val_mk] at h; omega
  · intro i b h; apply_fun Fin.val at h
    simp [mlkemAncCtr, mlkemTmpW, Fin.val_mk] at h; omega
  · intro i k h; apply_fun Fin.val at h
    simp [mlkemCtrW, mlkemTmpW, Fin.val_mk] at h; omega
  · intro i k h; apply_fun Fin.val at h
    simp [mlkemCtrW, mlkemAncTbl, Fin.val_mk] at h; omega
  · intro i k h; apply_fun Fin.val at h
    simp [mlkemPrefW, mlkemAncTbl, Fin.val_mk] at h; omega
  · intro a b h; apply Fin.ext; apply_fun Fin.val at h
    simp [mlkemAncTbl, Fin.val_mk] at h; omega
  · intro i b h; apply_fun Fin.val at h
    simp [mlkemAncTbl, mlkemAngW, Fin.val_mk] at h; omega

/-- **The layer angle SLPs, as a definition.** For per-round Klein term lists and angle tables, the
`14 × (1536·15)` family of angle programs used by the episodes, wired with the layout above. -/
def mlkemLayerAngleSLPs (m : ℕ) (hm : m ≤ 14)
    (terms : Fin (1536 * 15) →
      List { t : Fin (mlkemLayerWires 5) × BitVec 7 //
        ∀ k : Fin 8, t.1 ≠ mlkemAncCtr 5 (by decide) k })
    (angleTable : Fin (1536 * 15) → BitVec (7 + m) → BitVec 56) :
    Fin 14 → Fin (1536 * 15) → List (BoolGate (mlkemLayerWires 5)) :=
  fun _ round =>
    kleinAngleSLP (by omega) (mlkemCtrW 5 (by decide)) (mlkemTmpW 5 (by decide))
      (mlkemAncCtr 5 (by decide)) (mlkemPrefW 5 m (by decide) hm)
      (mlkemAncTbl 5 m (by decide) hm) (mlkemAngW 5 (by decide))
      (mlkemWiring_layout 5 m (by decide) hm).1
      (mlkemWiring_layout 5 m (by decide) hm).2.1
      (mlkemWiring_layout 5 m (by decide) hm).2.2.1
      (mlkemWiring_layout 5 m (by decide) hm).2.2.2.1
      (mlkemWiring_layout 5 m (by decide) hm).2.2.2.2.1
      (mlkemWiring_layout 5 m (by decide) hm).2.2.2.2.2.1
      (mlkemWiring_layout 5 m (by decide) hm).2.2.2.2.2.2.1
      (mlkemWiring_layout 5 m (by decide) hm).2.2.2.2.2.2.2
      (terms round) (angleTable round)

/-- **`hL_ang` becomes a theorem, not an assumption:** every round of the constructed family has at
most `2^30` Boolean gates, by `kleinAngleSLP_j56_length_lt_2p30`. -/
theorem mlkemLayerAngleSLPs_length_le_2p30 (m : ℕ) (hm : m ≤ 14)
    (terms : Fin (1536 * 15) →
      List { t : Fin (mlkemLayerWires 5) × BitVec 7 //
        ∀ k : Fin 8, t.1 ≠ mlkemAncCtr 5 (by decide) k })
    (hterms : ∀ round : Fin (1536 * 15), (terms round).length ≤ 2304 * 7)
    (angleTable : Fin (1536 * 15) → BitVec (7 + m) → BitVec 56)
    (i : Fin 14) (round : Fin (1536 * 15)) :
    (mlkemLayerAngleSLPs m hm terms angleTable i round).length ≤ 2 ^ 30 :=
  Nat.le_of_lt (kleinAngleSLP_j56_length_lt_2p30 hm
    (mlkemCtrW 5 (by decide)) (mlkemTmpW 5 (by decide)) (mlkemAncCtr 5 (by decide))
    (mlkemPrefW 5 m (by decide) hm) (mlkemAncTbl 5 m (by decide) hm) (mlkemAngW 5 (by decide))
    (mlkemWiring_layout 5 m (by decide) hm).1
    (mlkemWiring_layout 5 m (by decide) hm).2.1
    (mlkemWiring_layout 5 m (by decide) hm).2.2.1
    (mlkemWiring_layout 5 m (by decide) hm).2.2.2.1
    (mlkemWiring_layout 5 m (by decide) hm).2.2.2.2.1
    (mlkemWiring_layout 5 m (by decide) hm).2.2.2.2.2.1
    (mlkemWiring_layout 5 m (by decide) hm).2.2.2.2.2.2.1
    (mlkemWiring_layout 5 m (by decide) hm).2.2.2.2.2.2.2
    (terms round) (hterms round) (angleTable round))


/-- **The certificate with the angle programs constructed rather than assumed.** The two arguments
`angleSLPs` and `hL_ang` of `mlkem512_placedBank_cube_one_hyp` are replaced by instance data: the
per-round Klein term lists (with their length bound) and angle tables, from which the programs and
the `≤ 2^30` gate bound are produced. `angleWires` must extend the layout above (the episode reads
`j_k = 24` of the `56` angle wires), and `targs`, `hdisj`, `I_bv`, `Ms`, `Madjs` remain as the
public-key-derived wiring data. -/
def mlkem512_placedBank_cube_one_hyp_of_builtSLPs (m : ℕ) (hm : m ≤ 14)
    (terms : Fin (1536 * 15) →
      List { t : Fin (mlkemLayerWires 5) × BitVec 7 //
        ∀ k : Fin 8, t.1 ≠ mlkemAncCtr 5 (by decide) k })
    (hterms : ∀ round : Fin (1536 * 15), (terms round).length ≤ 2304 * 7)
    (angleTable : Fin (1536 * 15) → BitVec (7 + m) → BitVec 56)
    (angleWires : Fin 14 → Fin 24 → Fin (mlkemLayerWires 5))
    (targs : Fin 14 → Fin (1536 * 15) → Fin (mlkemLayerWires 5))
    (hdisj : ∀ (i : Fin 14) (round : Fin (1536 * 15)) (bit : Fin 24),
      angleWires i bit ≠ targs i round)
    (I_bv : BitVec (5 * 5 * 256 * 15))
    (Ms Madjs : Fin 14 → Fin (5 * 5 * 128) → BitVec (5 * 5 * 256 * 15)) :=
  mlkem512_placedBank_cube_one_hyp
    (mlkemLayerAngleSLPs m hm terms angleTable)
    (mlkemLayerAngleSLPs_length_le_2p30 m hm terms hterms angleTable)
    angleWires targs hdisj I_bv Ms Madjs


/-! ## 9. Naming the bank success probability, so the remaining hypothesis is a lattice statement -/

open Classical

/-- All per-episode data needed to run the 14 doubling-tower layer episodes: the angle programs with
their `<= 2^30` gate bound, the angle/target wire assignment with its disjointness, and the
public-key-derived encodings `I_bv`, `Ms`, `Madjs`. Bundling them keeps the statements below short
(and elaborable). -/
structure MLKEM512EpisodeData where
  angleSLPs : Fin 14 → Fin (1536 * 15) → List (BoolGate (mlkemLayerWires 5))
  hL_ang : ∀ (i : Fin 14) (round : Fin (1536 * 15)), (angleSLPs i round).length ≤ 2 ^ 30
  angleWires : Fin 14 → Fin 24 → Fin (mlkemLayerWires 5)
  targs : Fin 14 → Fin (1536 * 15) → Fin (mlkemLayerWires 5)
  hdisj : ∀ (i : Fin 14) (round : Fin (1536 * 15)) (bit : Fin 24),
    angleWires i bit ≠ targs i round
  I_bv : BitVec (5 * 5 * 256 * 15)
  Ms : Fin 14 → Fin (5 * 5 * 128) → BitVec (5 * 5 * 256 * 15)
  Madjs : Fin 14 → Fin (5 * 5 * 128) → BitVec (5 * 5 * 256 * 15)

/-- The 14 layer circuits of an episode-data bundle. -/
noncomputable def mlkem512EpCircuits (D : MLKEM512EpisodeData) :
    Fin 14 → List (Placed (mlkemLayerWires 5) Crypto.Gate) :=
  mlkemLayerCircuitFamily 5 1536 15 24 24 D.angleSLPs D.angleWires D.targs D.hdisj D.I_bv D.Ms
    D.Madjs

/-- The `K = 4` classical extract used by the certificate. -/
noncomputable def mlkem512CubeExtractFn :
    (Fin (mlkemFullPubKeyWords 2) → Crypto.Word) →
      (Fin mlkemStage2BankMeasBits → Crypto.Word) →
      (Fin (1 * 1) → Crypto.Word) ×
      (Fin ((2 * 256) * (2 * 256)) → Crypto.Word) ×
      (Fin ((2 * 256) * (2 * 256)) → Crypto.Word) ×
      (Fin (1 * (2 * 256)) → Crypto.Word) ×
      (Fin (2 * 256) → Crypto.Word) ×
      (Fin (4 * (2 * 256)) → Crypto.Word) :=
  mlkemFullExtractCubeFn 2 4 ((5 * 5 * 128) * 28) (5 * 256) (5 * 5 * 128) 3 1785 (by decide)

/-- **Probability that the placed bank's measurement output satisfies `P`.** This is the expression
appearing in `hstage2_filt`, factored out so the hypothesis of the certificate can be stated about a
chosen predicate: `P` receives the key and the `mlkemStage2BankMeasBits`-wide measurement produced by
the 14 compiled episodes on that key's public data. -/
noncomputable def mlkem512PlacedBankProb (D : MLKEM512EpisodeData)
    (P : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329 →
      (Fin mlkemStage2BankMeasBits → Crypto.Word) → Prop)
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329) : ℝ :=
  let q := mlkemLayerWires 5
  let episodes : Fin 14 → Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen 2) .one)] [.data (.vec q .one)] [.vec 0 .one] :=
    fun i => compileLoadedPlacedEpisode q (mlkemPubKeyBitLen 2) mlkemLayerWires_5_pos
      mlkemLayerWires_5_hmin (mlkem512EpCircuits D i)
  let pk : Fin (mlkemFullPubKeyWords 2) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
  let A' := (den_mlkemParsePubKeyQProc_done 2 (by decide) pk (fun _ => 0) (fun _ => 0)).choose
  let t' := (den_mlkemParsePubKeyQProc_done 2 (by decide) pk (fun _ => 0) (fun _ => 0)).choose_spec.choose
  Comp.val
    ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
        ((mlkemDirectStage2BankStmt 2 28 (5 * 5 * 128) q mlkemLayerWires_5_hm episodes).den
          (packPubKeyBits64 2 A' t', ()) (fun _ => (0 : Crypto.Word), ())) []).map
        fun res => if P key res.1.1 then (1 : ℝ) else 0)
      (Ket.zero 0)

/-- The cover predicate: the secret lies in the ternary cube about the recovered Babai centre. -/
def mlkem512CoverPred :
    Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329 →
      (Fin mlkemStage2BankMeasBits → Crypto.Word) → Prop :=
  fun key meas => keySecretWords key ∈
    TernaryCube (filtrationCentre mlkem512CubeExtractFn key meas)
      (filtrationVecs mlkem512CubeExtractFn key meas)

/-- The hit predicate of the cube route. -/
def mlkem512HitPred :
    Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329 →
      (Fin mlkemStage2BankMeasBits → Crypto.Word) → Prop :=
  fun key meas => Stage2FiltrationListHit 1 4 1785 1 1 mlkemStage2BankMeasBits
    mlkem512CubeExtractFn key meas

set_option maxHeartbeats 6000000 in

/-- **Pointwise cover transfers to a bank probability bound.** -/
theorem mlkem512PlacedBankProb_cover_le_hit (D : MLKEM512EpisodeData)
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (hsmall : ∀ (meas : Fin mlkemStage2BankMeasBits → Crypto.Word)
        (c : Fin (3 ^ 4)) (idx : Fin (2 * 256)),
        (absSmallWord (ternaryComb (filtrationCentre mlkem512CubeExtractFn key meas)
          (filtrationVecs mlkem512CubeExtractFn key meas) c idx)).toNat ≤ 3)
    (hresid : ∀ (meas : Fin mlkemStage2BankMeasBits → Crypto.Word) (c : Fin (3 ^ 4)),
        checkNorm3329Nat 2 (filtrationAFlat key) (filtrationTFlat key)
          (ternaryComb (filtrationCentre mlkem512CubeExtractFn key meas)
            (filtrationVecs mlkem512CubeExtractFn key meas) c) ≤ 1785 →
        ∀ i : Fin 2, ∀ j : Fin 256,
          (checkResidualInt 2 (filtrationAFlat key) (filtrationTFlat key)
            (ternaryComb (filtrationCentre mlkem512CubeExtractFn key meas)
              (filtrationVecs mlkem512CubeExtractFn key meas) c) i j).natAbs ≤ 3) :
    mlkem512PlacedBankProb D mlkem512CoverPred key ≤ mlkem512PlacedBankProb D mlkem512HitPred key := by
  dsimp only [mlkem512PlacedBankProb, mlkem512CoverPred, mlkem512HitPred, mlkem512EpCircuits]
  refine Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0)
  exact cubeHit_le_filtrationListHit_indicator_512 mlkem512CubeExtractFn key res.1.1
    (hsmall res.1.1) (hresid res.1.1)

set_option maxHeartbeats 6000000 in

/-- **The certificate with a lattice-cover hypothesis.** Under the two box checks over the recovered
cube and the assertion that the bank's measurement makes the secret lie in that ternary cube with
probability `>= 2/3` on every decodable, uniquely-decodable key, ML-KEM-512 key recovery is solved by
a program using time and space `2^104 < 2^256` and depth `mlkemPubKeyBitLen 2 + 2^76 < 2^256`,
failing on at most a `2^(-(256:R)/2^6)` fraction of instances. -/
theorem mlkem512_placedBank_cube_certificate_of_coverProb (D : MLKEM512EpisodeData)
    (hcover : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329,
        MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) →
        UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e) →
        (2 : ℝ) / 3 ≤ mlkem512PlacedBankProb D mlkem512CoverPred key)
    (hsmall : ∀ (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
        (meas : Fin mlkemStage2BankMeasBits → Crypto.Word)
        (c : Fin (3 ^ 4)) (idx : Fin (2 * 256)),
        (absSmallWord (ternaryComb (filtrationCentre mlkem512CubeExtractFn key meas)
          (filtrationVecs mlkem512CubeExtractFn key meas) c idx)).toNat ≤ 3)
    (hresid : ∀ (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
        (meas : Fin mlkemStage2BankMeasBits → Crypto.Word) (c : Fin (3 ^ 4)),
        checkNorm3329Nat 2 (filtrationAFlat key) (filtrationTFlat key)
          (ternaryComb (filtrationCentre mlkem512CubeExtractFn key meas)
            (filtrationVecs mlkem512CubeExtractFn key meas) c) ≤ 1785 →
        ∀ i : Fin 2, ∀ j : Fin 256,
          (checkResidualInt 2 (filtrationAFlat key) (filtrationTFlat key)
            (ternaryComb (filtrationCentre mlkem512CubeExtractFn key meas)
              (filtrationVecs mlkem512CubeExtractFn key meas) c) i j).natAbs ≤ 3) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
        Prog.Uses program
          (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
            { time := 2 ^ 104, qubits := Q, space := 2 ^ 104, queries := 0,
              depth := mlkemPubKeyBitLen 2 + 2 ^ 76 }
            Option.isSome ∧
        program.SolvesAllInstancesButFraction
          (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329) [256, 2] (2 ^ 104)
          (2 ^ (-(256 : ℝ) / 2 ^ 6)) := by
  refine mlkem512_placedBank_cube_one_hyp D.angleSLPs D.hL_ang D.angleWires D.targs D.hdisj D.I_bv
    D.Ms D.Madjs (fun key hdec huniq => ?_)
  exact ((hcover key hdec huniq).trans
    (mlkem512PlacedBankProb_cover_le_hit D key (hsmall key) (hresid key)) : _)

/-- **The direction block written by the current classical extract is identically zero** — the pure
mirror `mlkemFullExtractCubeFn` ends in `mkStage34Tuple d 1 1 K (fun _ => 0) best`, whose last
component is that constant. -/
theorem mlkem512CubeVecs_eq_zero (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (meas : Fin mlkemStage2BankMeasBits → Crypto.Word) :
    filtrationVecs mlkem512CubeExtractFn key meas = fun _ => (0 : Crypto.Word) := rfl

/-- **The cover predicate is one equation at this instantiation.** Since there are no directions,
"the secret lies in the ternary cube" means exactly "the Babai nearest-plane rounding of the target
in the recovered basis returns the secret". -/
theorem mlkem512CoverPred_iff_babai_centre
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (meas : Fin mlkemStage2BankMeasBits → Crypto.Word) :
    mlkem512CoverPred key meas ↔
      keySecretWords key = filtrationCentre mlkem512CubeExtractFn key meas := by
  dsimp only [mlkem512CoverPred]
  rw [mlkem512CubeVecs_eq_zero key meas]
  exact mem_TernaryCube_zeroVecs_iff _ _

set_option maxHeartbeats 6000000 in

/-- **The certificate with the sharpest form of its hypothesis.** If, on every decodable and
uniquely-decodable ML-KEM-512 key, the 14 compiled doubling-tower episodes make the classical
post-processor's Babai rounding of the target equal the secret with probability at least `2/3`
(together with the two box checks over the resulting candidate), then key recovery is solved by a
program with `time = space = 2^104 < 2^256`, `depth = mlkemPubKeyBitLen 2 + 2^76 < 2^256`,
`queries = 0`, failing on at most a `2^(-(256:R)/2^6)` fraction of instances. This is `mlkem512_-
placedBank_cube_certificate_of_coverProb` with the cover rewritten as an equation; the box checks are
inherited unchanged. -/
theorem mlkem512_placedBank_cube_certificate_of_babai (D : MLKEM512EpisodeData)
    (hbabai : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329,
        MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) →
        UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e) →
        (2 : ℝ) / 3 ≤ mlkem512PlacedBankProb D
          (fun key meas => keySecretWords key = filtrationCentre mlkem512CubeExtractFn key meas) key)
    (hsmall : ∀ (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
        (meas : Fin mlkemStage2BankMeasBits → Crypto.Word)
        (c : Fin (3 ^ 4)) (idx : Fin (2 * 256)),
        (absSmallWord (ternaryComb (filtrationCentre mlkem512CubeExtractFn key meas)
          (filtrationVecs mlkem512CubeExtractFn key meas) c idx)).toNat ≤ 3)
    (hresid : ∀ (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
        (meas : Fin mlkemStage2BankMeasBits → Crypto.Word) (c : Fin (3 ^ 4)),
        checkNorm3329Nat 2 (filtrationAFlat key) (filtrationTFlat key)
          (ternaryComb (filtrationCentre mlkem512CubeExtractFn key meas)
            (filtrationVecs mlkem512CubeExtractFn key meas) c) ≤ 1785 →
        ∀ i : Fin 2, ∀ j : Fin 256,
          (checkResidualInt 2 (filtrationAFlat key) (filtrationTFlat key)
            (ternaryComb (filtrationCentre mlkem512CubeExtractFn key meas)
              (filtrationVecs mlkem512CubeExtractFn key meas) c) i j).natAbs ≤ 3) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
        Prog.Uses program
          (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
            { time := 2 ^ 104, qubits := Q, space := 2 ^ 104, queries := 0,
              depth := mlkemPubKeyBitLen 2 + 2 ^ 76 }
            Option.isSome ∧
        program.SolvesAllInstancesButFraction
          (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329) [256, 2] (2 ^ 104)
          (2 ^ (-(256 : ℝ) / 2 ^ 6)) := by
  refine mlkem512_placedBank_cube_certificate_of_coverProb D ?_ hsmall hresid
  rw [show mlkem512CoverPred =
      fun key meas => keySecretWords key = filtrationCentre mlkem512CubeExtractFn key meas from by
    funext key meas
    exact propext (mlkem512CoverPred_iff_babai_centre key meas)]
  exact hbabai


/-! ## 10. The cover implies the hit with no side conditions -/

/-- The verifier's parsed matrix block is the key's own `A`. -/
theorem mlkem512FiltrationAFlat_eq
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329) :
    filtrationAFlat key = keyAMat key := by
  funext idx
  have h := parsedAFlat_eq_keyAMat (by decide) key
  unfold filtrationAFlat filtrationPk
  exact congrFun h idx

/-- The verifier's parsed vector block is the key's own `t`. -/
theorem mlkem512FiltrationTFlat_eq
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329) :
    filtrationTFlat key = keyTVec key := by
  funext idx
  have h := parsedTOfPk_eq_keyTVec (by decide) key
  unfold filtrationTFlat filtrationPk
  exact congrFun h idx

/-- **Every key's secret words pass the coordinate box check**, unconditionally: the centered
binomial sampler bounds each coefficient by `3 = η₁`. -/
theorem mlkem512AbsSmall_keySecretWords
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (idx : Fin (2 * 256)) :
    (absSmallWord (keySecretWords key idx)).toNat ≤ 3 := by
  obtain ⟨⟨hslo, hshi⟩, -⟩ := mlkem_keyCoins_s_e_bounds (by decide) key
    (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  unfold keySecretWords
  rw [absSmallWord_ofInt hslo hshi]
  omega

/-- **Every key's secret words pass the residual box check**, unconditionally: `checkResidualInt`
on the true secret returns the noise coefficient exactly. -/
theorem mlkem512Residual_keySecretWords
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (i : Fin 2) (j : Fin 256) :
    (checkResidualInt 2 (filtrationAFlat key) (filtrationTFlat key) (keySecretWords key) i j).natAbs ≤ 3 := by
  obtain ⟨⟨-, -⟩, ⟨helo, hehi⟩⟩ := mlkem_keyCoins_s_e_bounds (by decide) key i j
  rw [mlkem512FiltrationAFlat_eq key, mlkem512FiltrationTFlat_eq key,
    checkResidualInt_keySecretWords_natAbs (by decide) key i j]
  omega

/-! ### 10.1 Box checks: proved unconditionally, but the instantiation is blocked on cost

`mlkem512AbsSmall_keySecretWords` and `mlkem512Residual_keySecretWords` above are the two verifier box
checks as theorems about every key, with no decodability hypothesis. Together with
`mlkem512CubeVecs_eq_zero` they are exactly what `cubeHit_le_indicator_of_secretBox`
(`MLKEMDirectFiltrationBridge.lean`, section 10) consumes, and that bridge lemma compiles with the
extract function left generic.

What does not compile is instantiating it at `mlkem512CubeExtractFn` inside this file: the application
`cubeHit_le_indicator_of_secretBox … mlkem512CubeExtractFn …` exceeds `maxHeartbeats 6000000` in `whnf`,
so the pointwise transfer `mlkem512Cover_le_hit_pointwise`, the resulting side-condition-free bank
probability comparison, and hence the single-hypothesis certificate
`mlkem512_placedBank_cube_one_hyp_of_coverProb` are not shipped. The already-verified
`mlkem512PlacedBankProb_cover_le_hit` and `mlkem512_placedBank_cube_certificate_of_babai` do the same
job with `hsmall`/`hresid` as explicit arguments, and those arguments are now known to be theorems.

Diagnosis for whoever unblocks this: the cost is in normalizing the concrete extract function while
matching `Stage2FiltrationListHit`-shaped types, so the fix is to keep the extracted `vecs`, `centre`,
`basis` as plain fields of the argument bundle (no projection of a compiled-statement denotation
reaches `whnf`), or to mark `filtrationVecs` / `filtrationCentre` `@[reducible]` and pass the zero-
direction equation as `rfl`. It is an elaboration-order problem, not mathematics.
-/

/-! ### 10.2 What the instantiation cost actually was, and the repair

The claim recorded on iteration 13 - that a side-condition-free certificate cannot be stated - was
wrong, and the cause was elaboration direction, not mathematics. Two candidate explanations were
tested and refuted first:

- pinning the non-computable instance, `@ite R P (Classical.propDecidable P) (1 : R) 0`, changes
  nothing, so it is not `Decidable` synthesis evaluating `Stage2FiltrationListHit`;
- deleting our named predicates and stating the transfer fully raw changes nothing either.

And `FiltrationExtractFn` is only an `abbrev` for the six-tuple function type
(`MLKEMDirectFiltrationBridge.lean:137`), so there is no instance to construct.

What fixes it is **elaborating the application against the goal instead of checking a finished term
against it**. Term mode

    theorem foo := bridge_lemma 1 4 1785 1 1 q_meas mlkem512CubeExtractFn key meas hvec hsmall hresid

exceeds `maxHeartbeats 6000000` in `whnf`, whereas

    theorem foo := by
      apply bridge_lemma 1 4 1785 1 1 q_meas mlkem512CubeExtractFn key meas
      · exact hvec
      · exact hsmall
      · exact hresid

elaborates. `apply` assigns the explicit binders and then unifies the syntactically identical
conclusion, so it never asks for a normal form of the concrete extract function's projections; the
term-mode check compares two fully applied types and normalizes them.

Consequence: `hsmall` and `hresid` are no longer hypotheses of anything in this file, and the
certificate below has exactly one assumption. Keep using the `apply` idiom for
`FiltrationExtractFn`-parameterized lemmas - the failure mode is misleading, because it reports as a
heartbeat/memory limit and looks like a size problem rather than a style problem.

-/


set_option maxHeartbeats 6000000 in
/-- **Raw transfer via `apply` (lazy elaboration path).** -/
theorem mlkem512Cover_le_hit_raw
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (meas : Fin mlkemStage2BankMeasBits → Crypto.Word) :
    (if keySecretWords key ∈
        TernaryCube (filtrationCentre mlkem512CubeExtractFn key meas)
          (filtrationVecs mlkem512CubeExtractFn key meas) then (1 : ℝ) else 0) ≤
      (if Stage2FiltrationListHit 1 4 1785 1 1 mlkemStage2BankMeasBits
          mlkem512CubeExtractFn key meas then 1 else 0) := by
  apply cubeHit_le_indicator_of_secretBox 1 4 1785 1 1 mlkemStage2BankMeasBits
    mlkem512CubeExtractFn key meas
  · exact mlkem512CubeVecs_eq_zero key meas
  · exact mlkem512AbsSmall_keySecretWords key
  · exact mlkem512Residual_keySecretWords key

/-- **Pointwise, with no hypotheses at all: the cover indicator bounds the hit indicator.** -/
theorem mlkem512Cover_le_hit_pointwise
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (meas : Fin mlkemStage2BankMeasBits → Crypto.Word) :
    (if mlkem512CoverPred key meas then (1 : ℝ) else 0) ≤
      (if mlkem512HitPred key meas then 1 else 0) := by
  dsimp only [mlkem512CoverPred, mlkem512HitPred]
  exact mlkem512Cover_le_hit_raw key meas

set_option maxHeartbeats 6000000 in

/-- **Bank probabilities are ordered, with no side conditions.** -/
theorem mlkem512PlacedBankProb_cover_le_hit_free (D : MLKEM512EpisodeData)
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329) :
    mlkem512PlacedBankProb D mlkem512CoverPred key ≤
      mlkem512PlacedBankProb D mlkem512HitPred key := by
  dsimp only [mlkem512PlacedBankProb, mlkem512CoverPred, mlkem512HitPred, mlkem512EpCircuits]
  refine Comp.val_map_mono (fun _ res _ => ?_) (Ket.zero 0)
  apply mlkem512Cover_le_hit_pointwise

/-- **ML-KEM-512 with exactly one hypothesis.** Every side condition is gone: the only assumption is
that for each decodable, uniquely-decodable key, the 14 compiled doubling-tower episodes make the
classical post-processor's **Babai nearest-plane rounding of the target in the recovered basis return
the secret** with probability at least `2/3`. Conclusion: a program with
`time = space = 2^104 < 2^256`, `depth = mlkemPubKeyBitLen 2 + 2^76 < 2^256`, `queries := 0`, solving
all but a `2^(-(256:R)/2^6)` fraction of instances. -/
theorem mlkem512_placedBank_cube_one_hyp_of_coverProb (D : MLKEM512EpisodeData)
    (hcover : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329,
        MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) →
        UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e) →
        (2 : ℝ) / 3 ≤ mlkem512PlacedBankProb D mlkem512CoverPred key) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
        Prog.Uses program
          (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
            { time := 2 ^ 104, qubits := Q, space := 2 ^ 104, queries := 0,
              depth := mlkemPubKeyBitLen 2 + 2 ^ 76 }
            Option.isSome ∧
        program.SolvesAllInstancesButFraction
          (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329) [256, 2] (2 ^ 104)
          (2 ^ (-(256 : ℝ) / 2 ^ 6)) := by
  refine mlkem512_placedBank_cube_one_hyp D.angleSLPs D.hL_ang D.angleWires D.targs D.hdisj
    D.I_bv D.Ms D.Madjs ?_
  intro key hdec huniq
  exact (hcover key hdec huniq).trans (mlkem512PlacedBankProb_cover_le_hit_free D key)

/-! ## 11. A closed bundle: the certificate stated about a named object

Everything above is uniform in a bundle `D : MLKEM512EpisodeData`, so the certified program is
"whatever the caller's angle SLPs and payload matrices compile to". Here the bundle is a **closed
def** whose three proof fields are theorems rather than inputs:

* `hL_ang` is `mlkemLayerAngleSLPs_length_le_2p30`, i.e. the `<= 2^30` angle-SLP length bound coming
  from `kleinAngleSLP_j56_length_lt_2p30`;
* `angleWires` is the real `j_k = 24`-subset of the `56`-wire angle block of section 8;
* `hdisj` is the `AncTbl != AngW` clause of `mlkemWiring_layout`.

The three "payload" fields are NOT placeholders either, and were never key data: in this architecture
they carry the *group* side of the layer action, and the canonical choice used by every episode theorem
in the tree (`MLKEM512UnifiedEpisode.lean:67`, `MLKEM512LayerRecovery.lean:236`) is

    I_bv    = encodeMat 5 256 15 1                       -- the identity block
    Ms i    = mlkemLayerGenMs     5 (i.val + 1)          -- Cayley layer generator, layer i+1
    Madjs i = mlkemLayerGenMadjs  5 (i.val + 1)          -- its star-adjoint

so `mlkem512EpisodeData0` compiles the genuine doubling-tower layer action on all 14 layers, with the
episode index `i : Fin 14` matched to tower layer `j = i.val + 1` (the only requirement in
`val_mlkemProdLayerEpisode_ge` is `1 <= j`). These three equalities are definitionally true but not
stated as `rfl` lemmas: normalizing `mlkemLayerGenMs` builds a Cayley layer generator, i.e. a `5 x 5`
matrix of `NegacyclicMod 256 3329` entries, which exhausts `maxRecDepth`.

What is still a placeholder: the two per-round Klein inputs `mlkem512D0Terms` and
`mlkem512D0AngleTable` (both currently empty/zero), i.e. the Gaussian angle-table read-in through which
public-key dependence enters the episode. So `hcover` as stated here is a claim about a program whose
state preparation ignores the key's noise angles; this bundle certifies RESOURCES only.

Filling those two fields is not mechanical. `htable_eq` (`MLKEMDirectKlein56AndLoader.lean:139-143`)
demands, for every round and every register value `w`,

    (angleTable round (concatCenterPrefix (linearCenterVal (terms round) w)
                                          (readInWires (prefixW round) w))).toNat
      = quantAngleNat 56 p round.val (readTargs targs w)

The left side sees `w` only through `BitVec (7 + m round)` with `m round <= 14` (the section 8 wire
budget); the right side is `Nat.floor ((idealAngleRad p k x / pi) * 2^56)`
(`MLKEMDirectGroverRudolph.lean:134`) at `x = readTargs targs w`, i.e. at all `r*15` gathered target
bits. The equation is therefore satisfiable exactly when `terms round` are the true Klein coefficient
vectors of the recovered basis - Klein-sampler correctness, the same recovered-basis data that
`hK_sub` / `hK_ne` / `hrep_eq` describe. Concretely, `htable_eq` says: the map

    w ↦ quantAngleNat 56 p round.val (readTargs targs w)

must factor through `w ↦ concatCenterPrefix (linearCenterVal (terms round) w) (readInWires (prefixW
round) w)`, a value of only `7 + m round <= 21` bits, whereas `readTargs targs w` gathers `r*15` bits.
That factorization is a theorem about `p` and `terms`, not a definition to be made. With the empty
`terms` placeholder the center component is identically zero, so the factorization would have to hold
through the `<= 14` prefix bits alone, which is not something this file establishes; `hnear` is
therefore NOT claimed for `mlkem512EpisodeData0`, and the bundle is certified for resources only.

Net: `hcover` splits into three obligations with different owners - (1) tower recovery (`hhides`,
`hK_cur`, `hK_sub`, `hK_ne`, `hrep_eq`), (2) Klein correctness (`terms`, `angleTable`, `htable_eq`,
hence `hnear`), (3) nearest-plane/BDD success, which is the search-MLWE content proper and is where the
zero-`vecs` degeneracy costs us list-decoding slack.
-/

/-- Placeholder Klein term list: empty, so the "not an ancilla" side condition holds vacuously. -/
abbrev mlkem512D0Terms : Fin (1536 * 15) →
    List { t : Fin (mlkemLayerWires 5) × BitVec 7 //
      ∀ k : Fin 8, t.1 ≠ mlkemAncCtr 5 (by decide) k } := fun _ => []

/-- Placeholder angle table: all zero. -/
abbrev mlkem512D0AngleTable : Fin (1536 * 15) → BitVec (7 + 14) → BitVec 56 := fun _ _ => 0

/-- **The closed episode-data bundle.** `noncomputable` only because `encodeMat` is: the fields are
literal definitions, not choices made by a solver. -/
noncomputable def mlkem512EpisodeData0 : MLKEM512EpisodeData where
  angleSLPs := mlkemLayerAngleSLPs 14 (by decide) mlkem512D0Terms mlkem512D0AngleTable
  hL_ang := fun i round =>
    mlkemLayerAngleSLPs_length_le_2p30 14 (by decide) mlkem512D0Terms (fun _ => Nat.zero_le _)
      mlkem512D0AngleTable i round
  angleWires := fun _ bit =>
    mlkemAngW 5 (by decide) ⟨bit.val, by have := bit.2; have := mlkemLayerWires_ge_128 5 (by decide); omega⟩
  targs := fun _ _ =>
    mlkemAncTbl 5 14 (by decide) (by decide)
      ⟨0, by have := mlkemLayerWires_ge_128 5 (by decide); omega⟩
  hdisj := fun _ _ bit =>
    Ne.symm ((mlkemWiring_layout 5 14 (by decide) (by decide)).2.2.2.2.2.2.2
      ⟨0, by have := mlkemLayerWires_ge_128 5 (by decide); omega⟩
      ⟨bit.val, by have := bit.2; have := mlkemLayerWires_ge_128 5 (by decide); omega⟩)
  I_bv := encodeMat 5 256 15 1
  Ms := fun i => mlkemLayerGenMs 5 (i.val + 1) (by omega)
  Madjs := fun i => mlkemLayerGenMadjs 5 (i.val + 1) (by omega)

/-- **The sub-`2^256` certificate about the closed bundle.** The compiled 14-episode bank is now a
specific object, so the single remaining assumption is a statement about one fixed public-key-only
procedure: for every decodable, uniquely-decodable ML-KEM-512 key, its measurement makes the Babai
nearest-plane rounding of the target in the recovered basis return the secret with probability
`>= 2/3`. -/
theorem mlkem512_cube_one_hyp_D0
    (hcover : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329,
        MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) →
        UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e) →
        (2 : ℝ) / 3 ≤ mlkem512PlacedBankProb mlkem512EpisodeData0 mlkem512CoverPred key) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
        Prog.Uses program
          (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
            { time := 2 ^ 104, qubits := Q, space := 2 ^ 104, queries := 0,
              depth := mlkemPubKeyBitLen 2 + 2 ^ 76 }
            Option.isSome ∧
        program.SolvesAllInstancesButFraction
          (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329) [256, 2] (2 ^ 104)
          (2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem512_placedBank_cube_one_hyp_of_coverProb mlkem512EpisodeData0 hcover

/-! ## 12. Where the per-episode bound actually lives

Search this iteration found that the strongest concrete recovery statement in the tree is NOT in the
`ProdLayer` line used by the certificate above, but in `MLKEM512LayerRecovery.lean:421`
(`val_mlkem512Layer_full_span_ge`, tracked): for the ML-KEM-512 episode it proves

    1 - 1/1024 ≤ Comp.val (sampleBankBlocksStmt m_in ((5*5*128)*28) (5*5*128)
      mlkem512EpisodeQubits 28 … (compilePlacedEpisode … (mlkem512HighPrecEpisodePlaced j hj
      angleSLPs angleWires targs hdisj)) …).map (fun res => …)

i.e. a bound of `1 - 2^-10` rather than the `1/2 - 2(delta + (r_k b_k) 2^-prec)` of
`val_mlkemProdLayerEpisode_ge`, and its bank arguments `((5*5*128)*28)` samples with `28` blocks are the
same numbers this file's bank uses. Its hypotheses are `hser`, `happrox`, `hdisj`, `hnear` plus the raw
episode data, and the first is free:
-/

/-- The `hser` side condition of `val_mlkem512Layer_full_span_ge` is vacuous at `K_full = ⊤`. **But that
instantiation is useless**, as `xorOrth_univ_eq_zero` below proves: `xorOrth univ = {0}`, so the
theorem's conclusion degenerates to `xorSpan (bankRows …) = {0}`. Recorded because the type-correct
route "take `K_full = ⊤` so that `hser` is free and `happrox` can come from the Gaussian-ball
`ApproxHides` lemmas (`MLKEMDirectGaussHides.lean:255`, `MLKEMDirectStage2Hides.lean:42`)" looks
attractive and goes nowhere: `K_full` must instead be chosen so that `xorOrth {x | mlkemLayerProdElem
x ∈ K_full}` is the subspace that identifies the secret. -/
theorem mlkem512_hser_top (j : ℕ) :
    unitarySeries (MLKEMUnitaryRing 5 (2 * 128) 15) (j + 1) ≤
      (⊤ : Subgroup (MLKEMUnitaryGroup 5 (2 * 128) 15)) := le_top


/-! ## 13. The resource half is unconditional

The engine's own assembly (`MLKEMMainToSuccessProb.lean:133-141`) shows `Prog.Uses` is produced from
`hepisodic` and the runtime bound `hT` alone; the success hypothesis `hden`/`hval` is consumed only by
the `Solves` bullet. Both ingredients are already closed for this bank, so the resource certificate
below carries NO hypothesis at all. -/

/-- **Unconditional resource certificate for the concrete ML-KEM-512 key-recovery program.** There is
a program, assembled from the 14 compiled doubling-tower episodes plus the `K = 4` classical extract,
which `Prog.Uses` the ML-KEM-512 key-recovery arithmetic with `time = space = 2^104 < 2^256`,
`depth = mlkemPubKeyBitLen 2 + 2^76 < 2^256` and `queries := 0`. Nothing about recovery probability is
claimed here - that is `mlkem512_cube_one_hyp_D0`. -/
theorem mlkem512_placedBank_cube_uses_only (D : MLKEM512EpisodeData) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
        Prog.Uses program
          (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
            { time := 2 ^ 104, qubits := Q, space := 2 ^ 104,
              depth := mlkemPubKeyBitLen 2 + 2 ^ 76, queries := 0 }
            Option.isSome := by
  set q := mlkemLayerWires 5
  set Ddep := mlkemPubKeyBitLen 2 + 2 ^ 76
  set hm := mlkemLayerWires_5_hm
  set fam := mlkemLayerCircuitFamily 5 1536 15 24 24 D.angleSLPs D.angleWires D.targs
    D.hdisj D.I_bv D.Ms D.Madjs
  set episodes : Fin 14 → Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen 2) .one)] [.data (.vec q .one)] [.vec 0 .one] :=
    fun i => compileLoadedPlacedEpisode q (mlkemPubKeyBitLen 2) mlkemLayerWires_5_pos
      mlkemLayerWires_5_hmin (fam i)
  set bankStmt := mlkemDirectStage2BankStmt 2 28 (5 * 5 * 128) q hm episodes
  set extractStmt := mlkemFullExtractCubeStmt 2 4 ((5 * 5 * 128) * 28) (5 * 256) (5 * 5 * 128) 3 1785
    (by decide) (by decide)
  set M := mlkemDirectFullSolverMain 2 1 4 1785 1 1 mlkemStage2BankMeasBits
    (by decide) (by decide) (by decide) bankStmt extractStmt
  have hlen : ∀ i : Fin 14, (fam i).length ≤ 2 ^ 76 := fun i =>
    Nat.le_of_lt (mlkemLayerCircuitFamily_length_lt_two_pow76 5 (by decide) (by decide)
      D.angleSLPs D.hL_ang D.angleWires D.targs D.hdisj D.I_bv D.Ms D.Madjs i)
  have hbank_ep : ∀ r w, (bankStmt.den r w).All fun es _ => EpisodicTrace Ddep es := by
    simpa only [bankStmt] using
      mlkemDirectStage2BankStmt_episodic 2 28 (5 * 5 * 128) q Ddep hm episodes
        fun i r w =>
          (compileLoadedPlacedEpisode_episodic q (mlkemPubKeyBitLen 2) mlkemLayerWires_5_pos
            mlkemLayerWires_5_hmin (fam i) r w).mono
            fun es _ hep => episodicTrace_mono (Nat.add_le_add_left (hlen i) _) hep
  have hepi : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace Ddep es :=
    mlkemDirectFullSolverMain_episodic 2 1 4 1785 1 1 mlkemStage2BankMeasBits Ddep
      (by decide) (by decide) (by decide) bankStmt hbank_ep extractStmt
      (mlkemFullExtractCubeFn 2 4 ((5 * 5 * 128) * 28) (5 * 256) (5 * 5 * 128) 3 1785 (by decide))
      (den_mlkemFullExtractCubeStmt 2 4 ((5 * 5 * 128) * 28) (5 * 256) (5 * 5 * 128) 3 1785
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hT : M.code.overhead + (Prog.wt 256 + Prog.wt 2) + M.cost Arity.empty.withCoin.prices ≤
      2 ^ 104 := by
    simpa only [M, bankStmt, extractStmt, episodes, fam, q, Ddep] using
      mlkem512_placedBank_cube_hT D.angleSLPs D.hL_ang D.angleWires D.targs D.hdisj D.I_bv D.Ms D.Madjs
  have huses := main_uses_of_episodic_mlkem 2 Ddep M hepi
  exact ⟨M.code.assemble, M.body.ancillas,
    Prog.Uses.intro (mlkem_main_within 2 (2 ^ 104) M hT) huses.qubits
      (huses.space.imp fun _ hs => hs.trans (Nat.cast_le.2 hT)) huses.queries huses.depth⟩

/-- **Unconditional resource certificate for the named closed bundle's program.** -/
theorem mlkem512_placedBank_cube_uses_only_D0 :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
        Prog.Uses program
          (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
            { time := 2 ^ 104, qubits := Q, space := 2 ^ 104,
              depth := mlkemPubKeyBitLen 2 + 2 ^ 76, queries := 0 }
            Option.isSome :=
  mlkem512_placedBank_cube_uses_only mlkem512EpisodeData0

/-- **The `K_full = ⊤` instantiation degenerates, proved.** `xorOrth univ = {0}`, so the conclusion of
`val_mlkem512Layer_full_span_ge` (`MLKEM512LayerRecovery.lean:421`) at `K_full = ⊤` reads
`xorSpan (bankRows …) = {0}`: the `hser` side condition being free there buys a statement that the
recovered bank rows span only zero, which is neither useful nor expected. The usable instantiation has
to pick `K_full` so that `xorOrth {x | mlkemLayerProdElem 5 j hj x ∈ K_full}` is the subspace whose
equality with the recovered span IDENTIFIES THE SECRET - and no lemma in the tree currently provides
that identification. Hence "construct `Delta` and `K`" is not one task but two: the group-theoretic
instantiation, and the span-to-secret bridge. -/
theorem xorOrth_univ_eq_zero (m : ℕ) (hm : 0 < m) :
    xorOrth (Finset.univ : Finset (BitVec m)) = ({0} : Finset (BitVec m)) := by
  have hbz : ∀ y : BitVec m, bitInner y 0 = false := by
    intro y
    have h := bitInner_xor_right y 0 0
    simpa using h
  have huniv : (Finset.univ : Finset (BitVec m)) = xorOrth ({0} : Finset (BitVec m)) := by
    ext y
    simp only [xorOrth, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _ h hh
      rw [hh]
      exact hbz y
    · intro _
      trivial
  have hz : IsXorSubgroup ({0} : Finset (BitVec m)) := by
    refine ⟨Finset.mem_singleton.mpr rfl, fun a ha b hb => ?_⟩
    rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
    simp
  rw [huniv, xorOrth_xorOrth_eq hm hz]

/-! ## 14. The far end of the missing bridge: the secret IS readable off the Kannan vector

Iteration 21 located the gap as "no lemma turns recovered span data into the secret". The far half of
that bridge needs no new work: `mlkemKannanSecretVec s e`
(`DoublingCongruenceTower.lean:293`) is `Sum.elim (fun i => if i.1 < d then -s i else 1) e`, so the key
pair is literally read off its coordinates. What is absent from the tree is the NEAR half: nothing
derives this vector (or its `p01CoordVec`) from a statement of the form
`xorSpan (bankRows …) = xorOrth {x | mlkemLayerProdElem x ∈ K}` - the recovered object lives in
`Finset (BitVec (5*5*128))`, an `F₂`-span, while the vector lives in
`(Fin (d+1) ⊕ Fin m) → Negacyclic ℤ 256`. -/

/-- The secret component of a Kannan secret vector: reading coordinate `i` of the left summand and
negating returns `s i`. -/
theorem kannanSecretVec_inl {d m : ℕ} (s : Fin d → Negacyclic ℤ 256)
    (e : Fin m → Negacyclic ℤ 256) (i : Fin d) :
    mlkemKannanSecretVec s e (Sum.inl ⟨i.1, by simp⟩) = -s i := by
  unfold mlkemKannanSecretVec
  show (if h : (⟨i.1, by simp⟩ : Fin (d + 1)).1 < d then -s ⟨i.1, h⟩ else 1) = -s i
  split
  · exact congrArg (fun x : Fin d => -(s x)) (Fin.eq_of_val_eq rfl)
  · rename_i hneg
    simp only at hneg
    omega

/-- The noise component of a Kannan secret vector is verbatim `e`. -/
theorem kannanSecretVec_inr {d m : ℕ} (s : Fin d → Negacyclic ℤ 256)
    (e : Fin m → Negacyclic ℤ 256) (j : Fin m) :
    mlkemKannanSecretVec s e (Sum.inr j) = e j := rfl

/-- **The Kannan secret vector determines the whole key pair.** -/
theorem mlkemKannanSecretVec_injective {d m : ℕ}
    (s₁ s₂ : Fin d → Negacyclic ℤ 256) (e₁ e₂ : Fin m → Negacyclic ℤ 256)
    (h : mlkemKannanSecretVec s₁ e₁ = mlkemKannanSecretVec s₂ e₂) : s₁ = s₂ ∧ e₁ = e₂ := by
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · have hi := congrFun h (Sum.inl ⟨i.1, by omega⟩)
    rw [kannanSecretVec_inl s₁ e₁ i, kannanSecretVec_inl s₂ e₂ i] at hi
    exact neg_injective hi
  · have hj := congrFun h (Sum.inr j)
    rw [kannanSecretVec_inr s₁ e₁ j, kannanSecretVec_inr s₂ e₂ j] at hj
    exact hj

/-! ## 15. The goal, written down

Two corrections to the iteration-22 framing first. In THIS lane the `F₂`-span-versus-integral-vector
transport is not the obstruction: the certificate's hypothesis and conclusion are both stated at the
word level, and `keySecretWords key` is definitionally `key.s` re-indexed, with
`read_of_mlkemEncodeSecretQProc_keyCoins` (`MLKEMSolverEndToEnd.lean:294`) supplying the exact
round-trip. The transport issue only affects the *other* route (feeding
`val_mlkem512Layer_full_span_ge`'s `xorSpan` conclusion into this `hcover`). So `hcover` is genuinely a
probability statement, not a typing gap.

These last two theorems are the loop's target expressed in Lean: the first is the resource half,
unconditional and explicitly below `2^256`; the second is the full end-to-end statement below `2^256`,
whose only gap is the named hypothesis `hcover`. -/

/-- **Unconditional, explicitly below `2^256`, resource side.** There is a program and a budget
`T < 2^256` with a verified `Prog.Uses` certificate against the ML-KEM-512 key-recovery arithmetic,
zero oracle queries. -/
theorem mlkem512_cube_resource_below_2pow256 :
    ∃ (program : Minimal.QuantumProgram) (T Q : ℕ), T < 2 ^ 256 ∧
        Prog.Uses program
          (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
            { time := T, qubits := Q, space := T,
              depth := mlkemPubKeyBitLen 2 + 2 ^ 76, queries := 0 }
            Option.isSome := by
  obtain ⟨program, Q, huses⟩ := mlkem512_placedBank_cube_uses_only_D0
  exact ⟨program, 2 ^ 104, Q, mlkem512_cube_time_lt_two_pow256, huses⟩

/-- **The end-to-end goal below `2^256`, with one named gap.** For the closed 14-episode ML-KEM-512
bank `mlkem512EpisodeData0`, the single hypothesis `hcover` - the bank's measurement lands on a ternary
cube containing the secret with probability `>= 2/3` for every decodable, uniquely-decodable key -
yields a program, a budget `T < 2^256`, a verified `Prog.Uses` certificate, and
`SolvesAllInstancesButFraction` at the challenge's fraction `2^(-(256:R)/2^6)`. -/
theorem mlkem512_cube_endToEnd_below_2pow256
    (hcover : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329,
        MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) →
        UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e) →
        (2 : ℝ) / 3 ≤ mlkem512PlacedBankProb mlkem512EpisodeData0 mlkem512CoverPred key) :
    ∃ (program : Minimal.QuantumProgram) (T : ℕ), T < 2 ^ 256 ∧
        (∃ Q : ℕ, Prog.Uses program
            (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
              { time := T, qubits := Q, space := T,
                depth := mlkemPubKeyBitLen 2 + 2 ^ 76, queries := 0 }
              Option.isSome) ∧
        program.SolvesAllInstancesButFraction
          (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329) [256, 2] T
          (2 ^ (-(256 : ℝ) / 2 ^ 6)) := by
  obtain ⟨program, Q, huses, hsolves⟩ := mlkem512_cube_one_hyp_D0 hcover
  exact ⟨program, 2 ^ 104, mlkem512_cube_time_lt_two_pow256, ⟨Q, huses⟩, hsolves⟩

/-! ## 16. ML-KEM-768 and ML-KEM-1024 episode families with proved gate bounds

The 512 certificate's family `mlkemLayerCircuitFamily` is hardwired to `1536·15` rounds, `j_k = 24` and
`4 ≤ u ≤ 6`, so the other two NIST sets cannot reuse it. Their episodes come from
`mlkem768HighPrecEpisodePlaced` / `mlkem1024HighPrecEpisodePlaced`
(`MLKEM768And1024LayerRecovery.lean:43,172`), which take NO payload matrices - the Cayley layer action is
intrinsic to the variant, confirming the section 12 finding that `I_bv`/`Ms`/`Madjs` are group data rather
than key data - and both have an unconditional `< 2^84` native-gate bound. These two families are the
prerequisite for replicating sections 11-15 at `d = 3` and `d = 4`.
-/

/-- Bundle of per-episode data for ML-KEM-768: 14 episodes, `1792·15` angle rounds, 56 angle wires. -/
structure MLKEM768EpisodeData where
  angleSLPs : Fin 14 → Fin (1792 * 15) → List (BoolGate mlkem768EpisodeQubits)
  hL_ang : ∀ (i : Fin 14) (round : Fin (1792 * 15)), (angleSLPs i round).length ≤ 2 ^ 30
  angleWires : Fin 14 → Fin 56 → Fin mlkem768EpisodeQubits
  targs : Fin 14 → Fin (1792 * 15) → Fin mlkem768EpisodeQubits
  hdisj : ∀ (i : Fin 14) (round : Fin (1792 * 15)) (bit : Fin 56),
    angleWires i bit ≠ targs i round

/-- Bundle of per-episode data for ML-KEM-1024: 14 episodes, `2304·15` angle rounds, 56 angle wires. -/
structure MLKEM1024EpisodeData where
  angleSLPs : Fin 14 → Fin (2304 * 15) → List (BoolGate mlkem1024EpisodeQubits)
  hL_ang : ∀ (i : Fin 14) (round : Fin (2304 * 15)), (angleSLPs i round).length ≤ 2 ^ 30
  angleWires : Fin 14 → Fin 56 → Fin mlkem1024EpisodeQubits
  targs : Fin 14 → Fin (2304 * 15) → Fin mlkem1024EpisodeQubits
  hdisj : ∀ (i : Fin 14) (round : Fin (2304 * 15)) (bit : Fin 56),
    angleWires i bit ≠ targs i round

/-- The 14 compiled ML-KEM-768 episodes, indexed by the doubling-tower layer `j = i.val + 1`. -/
noncomputable def mlkem768LayerCircuitFamily (W : MLKEM768EpisodeData) :
    Fin 14 → List (Placed mlkem768EpisodeQubits Crypto.Gate) :=
  fun i => mlkem768HighPrecEpisodePlaced (i.val + 1) (by omega) (W.angleSLPs i)
    (W.angleWires i) (W.targs i) (W.hdisj i)

/-- The 14 compiled ML-KEM-1024 episodes. -/
noncomputable def mlkem1024LayerCircuitFamily (W : MLKEM1024EpisodeData) :
    Fin 14 → List (Placed mlkem1024EpisodeQubits Crypto.Gate) :=
  fun i => mlkem1024HighPrecEpisodePlaced (i.val + 1) (by omega) (W.angleSLPs i)
    (W.angleWires i) (W.targs i) (W.hdisj i)

/-- **Every ML-KEM-768 episode has fewer than `2^84` native gates.** -/
theorem mlkem768LayerCircuitFamily_length_lt_two_pow84 (W : MLKEM768EpisodeData) (i : Fin 14) :
    (mlkem768LayerCircuitFamily W i).length < 2 ^ 84 :=
  mlkem768HighPrecEpisodePlaced_length_lt (i.val + 1) (by omega) (W.angleSLPs i) (W.hL_ang i)
    (W.angleWires i) (W.targs i) (W.hdisj i)

/-- **Every ML-KEM-1024 episode has fewer than `2^84` native gates.** -/
theorem mlkem1024LayerCircuitFamily_length_lt_two_pow84 (W : MLKEM1024EpisodeData) (i : Fin 14) :
    (mlkem1024LayerCircuitFamily W i).length < 2 ^ 84 :=
  mlkem1024HighPrecEpisodePlaced_length_lt (i.val + 1) (by omega) (W.angleSLPs i) (W.hL_ang i)
    (W.angleWires i) (W.targs i) (W.hdisj i)

/-! ## 17. ML-KEM-768: bank, episodicity, unconditional resource certificate

Mirrors sections 5 and 13 at `d = 3, u = 7, s = 29, numBlocks = 7·7·128, K = 4, η₁ = 2, R = 1775`
(`mlkem768EpisodeQubits = 726671` by `decide`, `MLKEM768And1024LayerRecovery.lean:37-40`). The angle SLPs
and Klein tables here are the empty scaffolding instance, so this certifies the RESOURCE chain at 768
parameters; it makes no recovery claim.
-/

/-- Measurement width produced by the 14-episode ML-KEM-768 bank: `L · (R_bank · m)` with
`R_bank = (7·7·128)·29` and `m = (2d+1)²·128 = 6272`. -/
def mlkem768Stage2BankMeasBits : ℕ :=
  14 * ((7 * 7 * 128 * 29) * ((2 * 3 + 1) * (2 * 3 + 1) * 128))

theorem mlkem768EpisodeQubits_pos : 0 < mlkem768EpisodeQubits := by
  rw [mlkem768EpisodeQubits_eq]; decide

theorem mlkem768EpisodeQubits_one_lt : 1 < mlkem768EpisodeQubits := by
  rw [mlkem768EpisodeQubits_eq]; decide

theorem mlkem768EpisodeQubits_hmin : mlkemPubKeyBitLen 3 ≤ mlkem768EpisodeQubits := by
  rw [mlkem768EpisodeQubits_eq]; decide

theorem mlkem768EpisodeQubits_hm : 7 * 7 * 128 ≤ mlkem768EpisodeQubits := by
  rw [mlkem768EpisodeQubits_eq]; decide

/-- **A non-vacuous ML-KEM-768 episode bundle.** Empty angle SLPs (so the length bound is `0 ≤ 2^30`)
and two distinct constant wires. -/
def mlkem768EpisodeData0 : MLKEM768EpisodeData where
  angleSLPs := fun _ _ => []
  hL_ang := fun _ _ => Nat.zero_le _
  angleWires := fun _ _ => ⟨0, mlkem768EpisodeQubits_pos⟩
  targs := fun _ _ => ⟨1, mlkem768EpisodeQubits_one_lt⟩
  hdisj := fun _ _ _ => Fin.ne_of_val_ne (by decide)

/-- The 14 compiled ML-KEM-768 placed episodes. -/
noncomputable def mlkem768PlacedBankEpisodes : Fin 14 → Stmt Arity.empty.withCoin.qsig
    [.data (.vec (mlkemPubKeyBitLen 3) .one)] [.data (.vec mlkem768EpisodeQubits .one)] [.vec 0 .one] :=
  fun i => compileLoadedPlacedEpisode mlkem768EpisodeQubits (mlkemPubKeyBitLen 3)
    mlkem768EpisodeQubits_pos mlkem768EpisodeQubits_hmin
    (mlkem768LayerCircuitFamily mlkem768EpisodeData0 i)

/-- **Episodicity of the ML-KEM-768 placed bank.** -/
theorem mlkem768PlacedBank_episodic : ∀ r w,
    (mlkemDirectStage2BankStmt 3 29 (7 * 7 * 128) mlkem768EpisodeQubits
      mlkem768EpisodeQubits_hm mlkem768PlacedBankEpisodes).den r w
      |>.All fun es _ => EpisodicTrace (mlkemPubKeyBitLen 3 + 2 ^ 84) es :=
  mlkemDirectStage2BankStmt_episodic 3 29 (7 * 7 * 128) mlkem768EpisodeQubits
    (mlkemPubKeyBitLen 3 + 2 ^ 84) mlkem768EpisodeQubits_hm mlkem768PlacedBankEpisodes
    fun i r w =>
      (compileLoadedPlacedEpisode_episodic mlkem768EpisodeQubits (mlkemPubKeyBitLen 3)
        mlkem768EpisodeQubits_pos mlkem768EpisodeQubits_hmin
        (mlkem768LayerCircuitFamily mlkem768EpisodeData0 i) r w).mono
        fun _ _ hep =>
          episodicTrace_mono
            (Nat.add_le_add_left
              (Nat.le_of_lt (mlkem768LayerCircuitFamily_length_lt_two_pow84 mlkem768EpisodeData0 i)) _)
            hep

/-- The composed ML-KEM-768 solver main: the placed bank in the `stage2` slot plus the `K = 4` cube
extract at `d = 3`. -/
noncomputable def mlkem768CubeSolverMain :
    Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 3) :=
  mlkemDirectFullSolverMain 3 1 4 1775 1 1 mlkem768Stage2BankMeasBits
    (by decide) (by decide) (by decide)
    (mlkemDirectStage2BankStmt 3 29 (7 * 7 * 128) mlkem768EpisodeQubits
      mlkem768EpisodeQubits_hm mlkem768PlacedBankEpisodes)
    (mlkemFullExtractCubeStmt 3 4 ((7 * 7 * 128) * 29) (7 * 256) (7 * 7 * 128) 2 1775
      (by decide) (by decide))

/-- **Unconditional resource certificate at ML-KEM-768.** A program assembled from the 14 compiled
768 episodes plus the `K = 4` cube extract, with a verified `Prog.Uses` certificate against the ML-KEM-768
key-recovery arithmetic and `queries := 0`. The time bound is the actual composed cost of that program. -/
theorem mlkem768_placedBank_uses_only :
    ∃ (program : Minimal.QuantumProgram) (T Q : ℕ),
        Prog.Uses program
          (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 3]
            { time := T, qubits := Q, space := T,
              depth := mlkemPubKeyBitLen 3 + 2 ^ 84, queries := 0 }
            Option.isSome := by
  set M := mlkem768CubeSolverMain
  have hepi : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace (mlkemPubKeyBitLen 3 + 2 ^ 84) es :=
    mlkemDirectFullSolverMain_episodic 3 1 4 1775 1 1 mlkem768Stage2BankMeasBits
      (mlkemPubKeyBitLen 3 + 2 ^ 84) (by decide) (by decide) (by decide)
      (mlkemDirectStage2BankStmt 3 29 (7 * 7 * 128) mlkem768EpisodeQubits
        mlkem768EpisodeQubits_hm mlkem768PlacedBankEpisodes)
      mlkem768PlacedBank_episodic
      (mlkemFullExtractCubeStmt 3 4 ((7 * 7 * 128) * 29) (7 * 256) (7 * 7 * 128) 2 1775
        (by decide) (by decide))
      (mlkemFullExtractCubeFn 3 4 ((7 * 7 * 128) * 29) (7 * 256) (7 * 7 * 128) 2 1775 (by decide))
      (den_mlkemFullExtractCubeStmt 3 4 ((7 * 7 * 128) * 29) (7 * 256) (7 * 7 * 128) 2 1775
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have h := main_uses_of_episodic_mlkem 3 (mlkemPubKeyBitLen 3 + 2 ^ 84) M hepi
  exact ⟨M.code.assemble, M.code.overhead + (Prog.wt 256 + Prog.wt 3) +
    M.cost Arity.empty.withCoin.prices, M.body.ancillas, h⟩

/-! ## 18. ML-KEM-1024: the same chain at `d = 4, u = 9, s = 30, K = 10, η₁ = 2, R = 2215` -/

/-- Measurement width produced by the 14-episode ML-KEM-1024 bank. -/
def mlkem1024Stage2BankMeasBits : ℕ :=
  14 * ((9 * 9 * 128 * 30) * ((2 * 4 + 1) * (2 * 4 + 1) * 128))

theorem mlkem1024EpisodeQubits_pos : 0 < mlkem1024EpisodeQubits := by decide
theorem mlkem1024EpisodeQubits_one_lt : 1 < mlkem1024EpisodeQubits := by decide
theorem mlkem1024EpisodeQubits_hmin : mlkemPubKeyBitLen 4 ≤ mlkem1024EpisodeQubits := by decide
theorem mlkem1024EpisodeQubits_hm : 9 * 9 * 128 ≤ mlkem1024EpisodeQubits := by decide

/-- Non-vacuous ML-KEM-1024 episode bundle (scaffolding: empty angle SLPs, two distinct wires). -/
def mlkem1024EpisodeData0 : MLKEM1024EpisodeData where
  angleSLPs := fun _ _ => []
  hL_ang := fun _ _ => Nat.zero_le _
  angleWires := fun _ _ => ⟨0, mlkem1024EpisodeQubits_pos⟩
  targs := fun _ _ => ⟨1, mlkem1024EpisodeQubits_one_lt⟩
  hdisj := fun _ _ _ => Fin.ne_of_val_ne (by decide)

noncomputable def mlkem1024PlacedBankEpisodes : Fin 14 → Stmt Arity.empty.withCoin.qsig
    [.data (.vec (mlkemPubKeyBitLen 4) .one)] [.data (.vec mlkem1024EpisodeQubits .one)] [.vec 0 .one] :=
  fun i => compileLoadedPlacedEpisode mlkem1024EpisodeQubits (mlkemPubKeyBitLen 4)
    mlkem1024EpisodeQubits_pos mlkem1024EpisodeQubits_hmin
    (mlkem1024LayerCircuitFamily mlkem1024EpisodeData0 i)

/-- **Episodicity of the ML-KEM-1024 placed bank.** -/
theorem mlkem1024PlacedBank_episodic : ∀ r w,
    (mlkemDirectStage2BankStmt 4 30 (9 * 9 * 128) mlkem1024EpisodeQubits
      mlkem1024EpisodeQubits_hm mlkem1024PlacedBankEpisodes).den r w
      |>.All fun es _ => EpisodicTrace (mlkemPubKeyBitLen 4 + 2 ^ 84) es :=
  mlkemDirectStage2BankStmt_episodic 4 30 (9 * 9 * 128) mlkem1024EpisodeQubits
    (mlkemPubKeyBitLen 4 + 2 ^ 84) mlkem1024EpisodeQubits_hm mlkem1024PlacedBankEpisodes
    fun i r w =>
      (compileLoadedPlacedEpisode_episodic mlkem1024EpisodeQubits (mlkemPubKeyBitLen 4)
        mlkem1024EpisodeQubits_pos mlkem1024EpisodeQubits_hmin
        (mlkem1024LayerCircuitFamily mlkem1024EpisodeData0 i) r w).mono
        fun _ _ hep =>
          episodicTrace_mono
            (Nat.add_le_add_left
              (Nat.le_of_lt (mlkem1024LayerCircuitFamily_length_lt_two_pow84 mlkem1024EpisodeData0 i)) _)
            hep

noncomputable def mlkem1024CubeSolverMain :
    Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 4) :=
  mlkemDirectFullSolverMain 4 1 10 2215 1 1 mlkem1024Stage2BankMeasBits
    (by decide) (by decide) (by decide)
    (mlkemDirectStage2BankStmt 4 30 (9 * 9 * 128) mlkem1024EpisodeQubits
      mlkem1024EpisodeQubits_hm mlkem1024PlacedBankEpisodes)
    (mlkemFullExtractCubeStmt 4 10 ((9 * 9 * 128) * 30) (9 * 256) (9 * 9 * 128) 2 2215
      (by decide) (by decide))

/-- **Unconditional resource certificate at ML-KEM-1024.** -/
theorem mlkem1024_placedBank_uses_only :
    ∃ (program : Minimal.QuantumProgram) (T Q : ℕ),
        Prog.Uses program
          (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329).ar.withCoin [256, 4]
            { time := T, qubits := Q, space := T,
              depth := mlkemPubKeyBitLen 4 + 2 ^ 84, queries := 0 }
            Option.isSome := by
  set M := mlkem1024CubeSolverMain
  have hepi : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace (mlkemPubKeyBitLen 4 + 2 ^ 84) es :=
    mlkemDirectFullSolverMain_episodic 4 1 10 2215 1 1 mlkem1024Stage2BankMeasBits
      (mlkemPubKeyBitLen 4 + 2 ^ 84) (by decide) (by decide) (by decide)
      (mlkemDirectStage2BankStmt 4 30 (9 * 9 * 128) mlkem1024EpisodeQubits
        mlkem1024EpisodeQubits_hm mlkem1024PlacedBankEpisodes)
      mlkem1024PlacedBank_episodic
      (mlkemFullExtractCubeStmt 4 10 ((9 * 9 * 128) * 30) (9 * 256) (9 * 9 * 128) 2 2215
        (by decide) (by decide))
      (mlkemFullExtractCubeFn 4 10 ((9 * 9 * 128) * 30) (9 * 256) (9 * 9 * 128) 2 2215 (by decide))
      (den_mlkemFullExtractCubeStmt 4 10 ((9 * 9 * 128) * 30) (9 * 256) (9 * 9 * 128) 2 2215
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have h := main_uses_of_episodic_mlkem 4 (mlkemPubKeyBitLen 4 + 2 ^ 84) M hepi
  exact ⟨M.code.assemble, M.code.overhead + (Prog.wt 256 + Prog.wt 4) +
    M.cost Arity.empty.withCoin.prices, M.body.ancillas, h⟩

/-! ## 19. Non-degenerate ternary directions: a tracked replacement for `mkStage34TupleWithVecs`

`mlkemFullExtractCubeFn` builds its six-tuple as `mkStage34Tuple d 1 1 K (fun _ => 0) best`
(`MLKEMDirectStage34Bridge.lean:44-53`), whose sixth component is the constant zero. So even though the
shipped `K` is `4`, `filtrationVecs mlkem512CubeExtractFn key meas = fun _ => 0` holds by `rfl`
(`mlkem512CubeVecs_eq_zero`), and `mem_TernaryCube_zeroVecs_iff` collapses `mlkem512CoverPred` to the
single equation `keySecretWords key = filtrationCentre mlkem512CubeExtractFn key meas`: Babai rounding
with **no slack**. That is the one shape the scheme's noise is designed to defeat, and it is why the
shipped `hcover` is stronger than the attack would need. The intended non-degenerate constructor
(`mkStage34TupleWithVecs`) lives in an untracked, currently non-compiling file, so this section supplies
a tracked replacement that takes the directions as data and proves the relation between the two forms. -/

/-- A supply of recovered ternary directions: a function of the packed public key and the Stage 2 bank
measurement returning `K = 4` vectors of `2 * 256` words. In the intended instantiation these are the
short vectors the filtration produces alongside the Babai target. -/
def mlkem512CubeDirs : Type :=
  (Fin (mlkemFullPubKeyWords 2) → Crypto.Word) →
    (Fin mlkemStage2BankMeasBits → Crypto.Word) → Fin (4 * (2 * 256)) → Crypto.Word

/-- The shipped Stage 3-4 extractor with its direction slot replaced by supplied data. Components 1-5 -
the GF(2) filtration matrix, the two public matrices, the recovered generators and the Babai target -
are carried over unchanged. -/
noncomputable def mlkem512ExtractWithVecs (dirs : mlkem512CubeDirs) :
    (Fin (mlkemFullPubKeyWords 2) → Crypto.Word) →
      (Fin mlkemStage2BankMeasBits → Crypto.Word) →
      (Fin (1 * 1) → Crypto.Word) ×
      (Fin ((2 * 256) * (2 * 256)) → Crypto.Word) ×
      (Fin ((2 * 256) * (2 * 256)) → Crypto.Word) ×
      (Fin (1 * (2 * 256)) → Crypto.Word) ×
      (Fin (2 * 256) → Crypto.Word) ×
      (Fin (4 * (2 * 256)) → Crypto.Word) :=
  fun pk meas =>
    let r := mlkem512CubeExtractFn pk meas
    (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, dirs pk meas)

/-- **The Babai centre ignores the direction slot.** `filtrationCentre` reads components 1-5 only
(`MLKEMDirectFiltrationBridge.lean:190-195`, via `filtrationBasis` at `:176-181` and
`filtrationRes … .2.2.2.2.1`), so enlarging the cube cannot move its centre. This is what makes the
slack free rather than a re-derivation. -/
theorem filtrationCentre_mlkem512ExtractWithVecs (dirs : mlkem512CubeDirs)
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (meas : Fin mlkemStage2BankMeasBits → Crypto.Word) :
    filtrationCentre (mlkem512ExtractWithVecs dirs) key meas
      = filtrationCentre mlkem512CubeExtractFn key meas := by
  unfold mlkem512ExtractWithVecs
  rfl

/-- The directions of the modified extractor are exactly the supplied ones. -/
theorem filtrationVecs_mlkem512ExtractWithVecs (dirs : mlkem512CubeDirs)
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (meas : Fin mlkemStage2BankMeasBits → Crypto.Word) :
    filtrationVecs (mlkem512ExtractWithVecs dirs) key meas = dirs (filtrationPk key) meas := by
  unfold mlkem512ExtractWithVecs filtrationVecs
  rfl

/-- The `K`-slack cover predicate: the secret lies in the `3 ^ 4 = 81` member cube spanned by the
supplied recovered directions about the (unchanged) Babai centre. -/
def mlkem512CoverPredWithVecs (dirs : mlkem512CubeDirs) :
    Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329 →
      (Fin mlkemStage2BankMeasBits → Crypto.Word) → Prop :=
  fun key meas => keySecretWords key ∈
    TernaryCube (filtrationCentre (mlkem512ExtractWithVecs dirs) key meas)
      (filtrationVecs (mlkem512ExtractWithVecs dirs) key meas)

set_option maxHeartbeats 2000000 in

/-- **Slack from an exact centre.** Rewriting only the small side (`keySecretWords key`) keeps the
heavy concrete term out of elaboration: `rw [he]` turns the membership into `centre ∈ TernaryCube centre
vecs`, which is `mem_ternaryCube_base`. -/
theorem mlkem512CoverPredWithVecs_of_centre_eq (dirs : mlkem512CubeDirs)
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (meas : Fin mlkemStage2BankMeasBits → Crypto.Word) :
    keySecretWords key = filtrationCentre (mlkem512ExtractWithVecs dirs) key meas →
      mlkem512CoverPredWithVecs dirs key meas := fun he =>
  ternaryCube_eq_mem _ _ _ he

/-- **Slack monotonicity.** The shipped degenerate cover predicate implies the `K`-slack one, for every
direction supply: hitting the single Babai point also lands in any cube that contains it. The proof is
term-mode throughout, because rewriting at the concrete membership stalls in `whnf` on the
`selectFirstCand`/`decide` inside `mlkemFullExtractCubeFn`. -/
theorem mlkem512CoverPred_le_withVecs (dirs : mlkem512CubeDirs)
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (meas : Fin mlkemStage2BankMeasBits → Crypto.Word) :
    mlkem512CoverPred key meas → mlkem512CoverPredWithVecs dirs key meas := fun h =>
  mlkem512CoverPredWithVecs_of_centre_eq dirs key meas
    ((Iff.mp (mlkem512CoverPred_iff_babai_centre key meas) h).trans
      (filtrationCentre_mlkem512ExtractWithVecs dirs key meas).symm)

-- **Cost of the slack, stated exactly.** At `vecs = 0` the two box checks are theorems about the key
-- itself (`mlkem512AbsSmall_keySecretWords`, `mlkem512Residual_keySecretWords`), because every ternary
-- combination equals `keySecretWords key`. With nonzero directions they quantify over the other
-- `3 ^ K - 1` cube members, so they would have to be discharged about the *supplied directions* instead.
-- The exchange rate is therefore exact: slack in `hcover` is paid for in smallness of the directions,
-- which is precisely the statement that recovered doubling-tower vectors are short.

end QL.MLKEMn256
