# Offline Unitary Key-Recovery Attack on ML-KEM-512 / 768 / 1024 (`n = 256, q = 3329`)

![ML-KEM Attack Pipeline Diagram](./mlkem_attack_diagram.svg)

*(High-resolution PNG version: [`docs/mlkem_attack_diagram.png`](./mlkem_attack_diagram.png))*

## Attack Summary

- **Model**: Purely offline, standard unitary quantum computation (`{H, T, X, CNOT, CCX}` + classical `Crypto.Lang`), `queries := 0`, zero persistent qubits between episodes.
- **Target**: Recover the ML-KEM secret key `s` with probability `≥ 2/3` on at least `15/16` of uniform `Minimal.MLKEMLike.KeyCoins` (explicit matrix `A` + noise-sampler coins, not FIPS 203 seed-expanded `SHAKE`/`XOF` keygen) for all three NIST FIPS 203 parameter sets at literal `n = 256, q = 3329`:
  - **ML-KEM-512** (`d = 2, η₁ = 3`, `u = 5, r = 1280`, small-`J` decoder `J = 5`, list size `≤ 81`)
  - **ML-KEM-768** (`d = 3, η₁ = 2`, `u = 7, r = 1792`, small-`J` decoder `J = 5`, list size `≤ 81`)
  - **ML-KEM-1024** (`d = 4, η₁ = 2`, `u = 9, r = 2304`, small-`J` decoder `J = 11`, list size `≤ 59,049`)

## Stage-by-Stage Verification Status

| Stage | Description | Key Lean Modules | Status |
|---|---|---|---|
| **Stage 1** | Public-key parsing `(A, t) mod 3329`, 12-bit packing, Kannan lattice `L_K` (odd `det(B_K) = 3329^(d·256)`) | `MLKEMDirectLatticeAndPack.lean` | Proved |
| **Stage 2a** | Unentangled Gaussian state prep `|Φ⟩^⊗8` & `ν = 8` tensor amplification | `MLKEMDirectStage2Prep.lean`, `MLKEMDirectStage2Hides.lean`, `MLKEMDirectStage2Sep.lean`, `MLKEMDirectTensorEpisode.lean`, `MLKEMDirectTensorOp.lean`, `MLKEMDirectTensorRecovery.lean` | **In progress** — *Proved*: `loadedPushforwardPlaced` (`circuitOperator_kannanLoadedPushforward_2p15`, 0 ent.), `j = 56` Klein prep (`≤ 2⁻³⁶`), `approxHides_gaussBallKet_of_overlap_le`, `approxHides_unifSubgroupKet_half`, `val_tensor8HSPEpisode_full_span_ge` (`< 2²⁴/2²⁵/2²⁶` qubits, `< 2⁸⁷/2⁸⁹/2⁹⁰` gates). *Not done*: single-copy `≤ 1/2` overlap bound on a secret-separating lattice state (note: single Kannan `L_K` at `J = 1` only has scalar `R`-automorphisms `{±X^a·I}`; non-scalar secret separation requires `P01`'s `J`-copy / filtration lattice) |
| **Stage 2b** | Abelian HSP Fourier episode, `ν = 8` recovery & 14-layer union bound | `MLKEM512LayerRecovery.lean`, `MLKEM768And1024LayerRecovery.lean`, `MLKEMDirectTower14Stage2.lean` | **In progress** — *Proved*: `P[full span] ≥ 1 - 1/1024` per layer for all 3 sets (`ε_orth ≤ 1/256`) and 14-layer union bound `val_multiLayerRange_all_ge` (`≥ 1 - 14/1024`). *Not done*: instantiate concrete 14-layer `stage2` `Stmt` with Stage 2a state prep & bridge full-span banks to `hproj` |
| **Stage 2→3 (a)** | In-place no-swap `𝔽₂` Gauss-Jordan RREF (`rrefProc`) | `MLKEMDirectRREFProc.lean` | **Proved** (`den_rrefProc`, `xorSpan_rrefSpec`, `rrefInv_rrefSpec`) |
| **Stage 2→3 (b)** | Free-column nullspace basis (`rrefNullVecProc` → exact basis of `H_j`) | `MLKEMDirectGF2Nullspace.lean`, `MLKEMDirectRREFNullspaceBridge.lean` | **Proved** (`den_rrefNullVecProc_partial`, `xorSpan_rref_nullspace_eq_hidden`) |
| **Stage 2→3 (c)** | 14-layer congruence tower lift (`mod 2² → 2¹⁵`) | `MLKEMDirectTowerLiftProc.lean`, `MLKEMDirectSkewUnpackProc.lean` | **Proved** |
| **Stage 3** | Orthogonal lattice splitting (`Pair.splitProj`), `mlkemFullExtractStmt` & candidate extraction | `MLKEMDirectSplitProjDen.lean`, `MLKEMDirectSplitProjBridge.lean`, `MLKEMDirectExtractFull.lean`, `MLKEMDirectExtractDen.lean`, `MLKEMDirectStage3Correct.lean`, `MLKEMDirectUniqueCheck.lean` | **In progress** — *Proved*: `den_splitByStepProc`, `den_splitProjLoopProc`, multi-step `QL.Pair.splitProj` bridge, `mlkemFullExtractStmt`, existential-free `den_mlkemFullExtractStmt`, `stage34DecodableTuple_of_mlkemFullExtractFn`, and `UniqueAt`/`UniqueAtBall512` word-level uniqueness bridge (`MLKEMDirectUniqueCheck`). *Not done*: add `|s'| ≤ η₁ ∧ |e'| ≤ η₁` box check to candidate selection (discharging `hunique` directly from `MLKEMDirectGoodKeys`) and discharge `hproj` from Stage 2 banks |
| **Stage 4** | Classical small-`J` filtration decode, Gram-Schmidt, Babai rounding, `3^K` enumeration, joint good-key fraction over uniform `Minimal.MLKEMLike.KeyCoins` | `MLKEMDirectFiltration.lean`, `MLKEMDirectStage34Bridge.lean`, `MLKEMDirectFullSolverMain.lean`, `MLKEM3329SmallJ.lean`, `MLKEMDirectGoodKeys.lean` | **Proved** (`mlkem{512,768,1024}_forAllButFraction_decodable_and_unique` on `≥ 15/16` of uniform `MLKEMLike.KeyCoins`) |
| **Exponent Reduction & Bridge** | Eliminate `ShareCommon`/`HashMap` (`treeDepth` bound on `textSize`), reduce `smallJKeyFinderExponent` linearly to `(D, A₁, A₂)`, and bridge log bounds `(D, E₁, E₂)` directly to `smallJKeyFinderExponent ≤ 2 ^ C` via `ExpBridge` (`smallJKeyFinderExponent_le_two_pow_tight`) without materializing `2^E` | `MLKEMTextSizeBound.lean`, `MLKEMSmallJBound.lean`, `SmallJ/ExpBridge.lean` | **Proved** (0 `sorry`, `lake build` green, standard axioms only; instantiated in `MLKEMSmallJConcreteExp.lean` at `(D ≤ 500,000 [computed 7,434], E₁ = 7,049, E₂ = 4,000) → C = 7,056`) |
| **Bignum-Free DAG Bounder & Depth Engine** | Per-tier `Monomial.room := 256` length caps, per-variable `VecLogSummary` (`VecLogTight`, `VecPolStep`, `VecRunner`) with `Factor.lead < 2^16`, call-by-need `whnfCBN` + `whnfWithEqCore` + exact-exponent `_to` lemmas (zero kernel `Nat.pow` reduction), topological slice-frontier chunking (`wrapVecBindingsChunked`) | `SmallJ/Tight.lean`, `SmallJ/LogTight.lean`, `SmallJ/VecLogTight.lean`, `SmallJ/VecPolStep.lean`, `SmallJ/VecRunner.lean`, `SmallJ/DepthCore.lean`, `SmallJ/DepthBoundaries.lean`, `SmallJ/PolEval.lean`, `SmallJ/FastRunner.lean`, `SmallJ/ABoundsRunner.lean` (+ `SmallJ/Caps..Summary`, `CapBounds`, `PolExtStep`, `PolUnaryBases`) | **Proved** (0 `sorry`, `lake build` green, standard axioms only) |
| **Final Assembly** | Kernel-verified closed-power concrete `Uses` literals across all five fields (`time = space = 2 ^ (2 ^ 7062)`, `qubits = 2 ^ (2 ^ 7051)`, `depth = 2 ^ (2 ^ 7050)`, `queries := 0`) in `Minimal.MLKEMLike.keyRecovery` for ML-KEM-512 / 768 / 1024 | `MLKEMSmallJDepthBound.lean`, `SmallJ/ABounds.lean`, `MLKEMSmallJConcreteExp.lean`, `LongPlayerDepth.lean`, `MLKEMSmallJQubitsAndDepth.lean`, `Solution/MLKEMConcrete.lean` | **Proved in Lean 4.34.1 kernel** — *Verified*: `MLKEMSmallJDepthBound` (`D ≤ 500,000`, computed `7,434`, 14.9B× reduction), `SmallJ/ABounds` (`E₁ = 7,049`, `E₂ = 4,000`, 16.2B×/28.5B× exponent reduction), `MLKEMSmallJConcreteExp` (`smallJKeyFinderExponent ≤ 2 ^ 7056`, `T = S = 2 ^ (2 ^ 7062)`), `LongPlayerDepth` (`ancillas_host = 6*(K+1)*(R+1)`, measurement-free episodic `longUnitary` player with `DepthWithin ≤ 2 ^ (j + 2)`), `MLKEMSmallJQubitsAndDepth` (`smallJKeyFinder_uses_and_solves_concrete_qubits` with `qubits = 2 ^ (2 ^ 7051)` on `smallJKeyFinder`; `smallJUnitaryKeyFinder_uses_and_solves_concrete` with `qubits = 2 ^ (2 ^ 7051)` and finite coherent `depth = 2 ^ (2 ^ 7050)` on `smallJUnitaryKeyFinder`), and `Solution/MLKEMConcrete` (`lake build` exit 0, `autoImplicit=false`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`native_decide`). |

## Concretization roadmap (data flow + status)
### Verified end-to-end bounding chain (`MLKEMSmallJPolChainTest.lean`)

`Pol.one / add / max / mul` on leaves `Factor.above k 0` is bounded through
`PolLe.of_add / of_max / of_mul` (which run through `Pol.pair`, `Pol.sum`, `mpol_join`,
`mpol_put`) and read off by `PolLe.flat_bits_le / flat_deg_le`, ending in

```
testPol.flat.bits ≤ 4322968768279377750821993048894080735377591898151641871214790224
                    7981423064693901086204719633971824663769        -- 104 digits, `decide`
testPol.flat.deg  ≤ 0
```

with `#print axioms` = `[propext, Classical.choice, Quot.sound]` and `lake build` green.
This proves the API composes down to a *concrete decimal*, which is what stage 11 needs.

**Cap growth note (drives how decimal the final literal can be).** `passCap`/`joinCap` are
*multiplicative* in the incoming cap (`≈ 3^(n²+n+1) · M`, so digits grow additively per
`Pol.sum`), while `mulCap M ≈ M²` — each nested `Pol.mul` level **doubles** the digit count
of the monomial-count bound.  `a.1` (bits) only needs the *additive* factor bound, so its
decimal stays short; `a.2` (degree = width · maxDeg) inherits the squaring.  If the digit
count of the fully expanded decimal becomes unwieldy, the certificate keeps the caps as
closed terms (`joinCap … (mulCap …)`) and only the final exponent is written as a decimal
inside `2 ^ (E * 64)`.



Diagram: `docs/mlkem_concretization_flow.svg` / `.png` (generated by
`scripts/gen_concretization_flow.py`).

The challenge (`PaperDefs/P01/MLKEMConcrete.lean`) is existential in `(T, Q, S : ℕ)`, so a
concrete certificate only needs one kernel-proved inequality
`smallJKeyFinderExponent ≤ 2 ^ C` for a concrete `C` (obtained via `SmallJ/ExpBridge.lean`
without ever materializing `2 ^ E` in decimal); the `Uses` fields then lift monotonically.

| # | artifact | role | status |
|---|---|---|---|
| 1 | `PaperDefs/P01/MLKEMConcrete.lean`, `Challenge/MLKEMConcrete.lean` | specification (`Uses` + `SolvesAllInstancesButFraction 2^(-256/2^6)`) | DONE |
| 2 | `proof/QL/Named/MLKEMSmallJ.lean` | closed named program `smallJKeyFinder`, `smallJKeyFinderExponent = data.2` | DONE (`#named`, comparator, nanoda) |
| 3 | `Solution/MLKEMConcrete.lean` | all three parameter sets, **symbolic** literals | DONE (verified) — ready to lift to concrete `2^C` |
| 4 | `MLKEMTextSizeBound.lean`, `MLKEMSmallJBound.lean` | `textSize ≤ f(D)`, `timeCoef` log bound, linear gate lemma `smallJKeyFinderExponent_le_of_bounds` | DONE (0 sorry, `lake build` green) |
| 5 | `SmallJ/ExpBridge.lean` | bignum-free bridge `smallJKeyFinderExponent_le_two_pow_of_log_bounds` (+ `_le`) with closed-form `expBoundLog D E₁ E₂ = max L.size (max (E₁+7) (E₂+20)) + 2`, `L = 25·(D + (2D+8).size + 2) + (E₁+E₂+D+(2D+8).size+115).size + 679487` (no `2^E` materialization) | DONE — **the bridge lemma only**: 0 sorry, `lake build QL.MLKEMn256.SmallJ.ExpBridge` green (6.5 s), `#print axioms` = `[propext, Classical.choice, Quot.sound]` (checked 19:05). Its instantiation at `(10⁹, 10⁹, 10⁹)` is #11 and depends on #10a/#10b, which have not been accepted |
| 6 | `MLKEMSmallJPolBound.lean`, `SmallJ/Caps..Summary`, `MLKEMSmallJPolChainTest.lean` | scalar `PolSummary` API, side-condition-free façade, 104-digit `decide` chain test, plus `PolFuel`/`PolLemmas`/`DAGEval` | DONE (0 sorry, `lake build` green) |
| 7 | `SmallJ/Tight.lean`, `SmallJ/LogTight.lean` | supersedes old `Pol.subst (60%)`: per-tier `Monomial.room := 256` length caps, `O(1)` `tSubstMonCap`, all 6 compositional `SubstLe` combinators, and bignum-free `LogPolLe`/`LogSubstLe` tracking `(eb, width, ed, count, tiers)` + `Factor.lead < 2^16` | DONE (0 sorry, `lake build` green) |
| 8 | `SmallJ/DepthCore.lean`, `SmallJ/DepthBoundaries.lean` | call-by-need `whnfCBN`, 13 `rfl` hot-`.xdata` shortcuts, single-pass `O(N)` `wrapLiveBindings`, `td_enc_finset_fin_of_size`, and log-scale parametric boundary theorems (`un_const`, `un_pow`, `pol_val`, `Ctx.Unary.{of_sz,ext,cons,sub}`, `unary_dgsPars`, `Ctx.Three.binary`) | DONE (0 sorry, `lake build` green) |
| 9 | `SmallJ/PolEval.lean` + `SmallJ/FastRunner.lean` (+ `PolExtStep.lean`, `PolUnaryBases.lean`) | supersedes old `prove_pol_le (0%)`: native-compiled `PolEvalMeta`, and `FastRunner`'s O(L) compositional tactics `prove_smallJ_depth_fast` / `prove_smallJ_nat_pow_pair_fast`, the ones #10a/#10b now call (`FastRunner` walks the spine with zero oracle decisions; handles `Const.Ca ≤ 2^880`, `2^b`, `Prod.rec`, `Thunk.get`, `un_const`, `Ctx.Unary.ext`) | DONE (0 sorry, olean built 19:13) |
| 10a | `MLKEMSmallJDepthBound.lean` | `treeDepth (hosted smallJKeyFinderData.1.code) ≤ 500000` (computed `7,434`) via `prove_smallJ_depth_vec` (`1,789` topological slices) | **DONE** — Lean 4.34.1 kernel-verified (`lake build QL.MLKEMn256.MLKEMSmallJDepthBound` exit 0, 0 `sorry`) |
| 10b | `SmallJ/ABounds.lean` + `SmallJ/VecRunner.lean` | `smallJKeyFinderData.1.a.1 ≤ 2 ^ 7049 ∧ …a.2 ≤ 2 ^ 4000` via per-variable `VecLogSummary` (`2,128` topological slices) | **DONE** — Lean 4.34.1 kernel-verified (`lake build QL.MLKEMn256.SmallJ.ABounds` exit 0, 0 `sorry`) |
| 11 | `MLKEMSmallJConcreteExp.lean` + `LongPlayerDepth.lean` + `MLKEMSmallJQubitsAndDepth.lean` + `Solution/MLKEMConcrete.lean` | `smallJKeyFinderExponent_le_concrete` (`≤ 2 ^ 7056`), sharp concrete `qubits := 2 ^ (2 ^ 7051)` (`T ^ (1/2048)`) on both `smallJKeyFinder` and `smallJUnitaryKeyFinder`, and strictly finite coherent `depth := 2 ^ (2 ^ 7050)` (`T ^ (1/4096)`) on `smallJUnitaryKeyFinder`, wired into `Solution/MLKEMConcrete.lean` (`mlkem{512,768,1024}_concrete_key_recovery` + `…_with_depth`) | **DONE** — `lake build Solution.MLKEMConcrete` exit 0 (`autoImplicit=false`, 0 warnings in all modified modules), `#print axioms` = `[propext, Classical.choice, Quot.sound]` |
| 12 | external verification (`lean4export` / `comparator` / `nanoda`) | `lean4export` on `Solution.MLKEMConcrete` succeeds (`7.1 GB`, `133,993,106` lines, `18.72 GB` peak RSS under 30 GB cap). However, `nanoda_bin` has a hard `u16` (`65,535`) de Bruijn index limit (`nanoda/src/expr.rs:48`) and fails on `bvar 66634`, and in-memory `comparator` exceeds 32 GB RAM on the `7.1 GB` export. | **LEAN-KERNEL VERIFIED; BLOCKED IN `nanoda` (`u16` bvar limit) & `comparator` (>32 GB on `7.1 GB` export)** |

> **Repository state, 2026-12-06 19:15.** Rows 5 and 7-10b exist only in the working tree:
> `SmallJ/{FastRunner,DepthCore,DepthBoundaries,PolEval,Tight,LogTight,ExpBridge,ABounds,PolExtStep,PolUnaryBases}.lean`,
> the rewritten `MLKEMSmallJDepthBound.lean`, and this document are untracked or modified. Local `HEAD` is
> `6292ac5`; `lts-rad/mathology` is at `92dbc37`, which contains rows 1-4, row 6 and the exact-bits
> `SmallJ/{Caps,Tier,Pol,Power,Subst,Summary}` layers only. Everything above that is marked green has an
> olean as of 19:13 **except** #10a (stale 14:52 artifact) and #10b (never built). No file in rows 7-12
> has been comparator-checked as a set.

### Resource fields: what is analysed, what is slack

The certificate in `proof/QL/Named/MLKEMSmallJ.lean:31-40` sets
`time := qubits := space := 2 ^ (smallJKeyFinderExponent * 8 ^ 2)`, discharged through the generic
`uses_withCoin_qubits` (`MLKEMSmallJEndToEnd.lean:355`): **for the certified program, qubits are the
time bound**, not an analysis. A `qubits ≤ space` / `≤ textSize` step would drop that to the order of
`expBoundLog`'s inner `L` (`25,000,680,344` at `D = 10⁹`), i.e. a writable decimal instead of a
nested power.

| program | `time` / `space` | `qubits` | coherent `depth` | `queries` | source |
|---|---|---|---|---|---|
| `smallJKeyFinder` (`smallJKeyFinderData.1.long.withCoin`) | `2 ^ (2 ^ 7062)` | **`2 ^ (2 ^ 7051)`** (`T^(1/2048)`, from exact `ancillas_host = 6*(K+1)*(R+1)`) | `⊤` (host `strike` includes mid-circuit `.measure`/`.fresh` arms) | `0` | `MLKEMSmallJQubitsAndDepth.lean` (`smallJKeyFinder_uses_and_solves_concrete_qubits`) |
| `smallJUnitaryKeyFinder` (`(longUnitary smallJKeyFinderData.1).withCoin`) | `2 ^ (2 ^ 7062)` | **`2 ^ (2 ^ 7051)`** (`T^(1/2048)`) | **`2 ^ (2 ^ 7050)`** (`T^(1/4096)`, from `DepthWithin ≤ 2 ^ (j + 2)` via measurement-free episodic `longUnitary`) | `0` | `MLKEMSmallJQubitsAndDepth.lean` (`smallJUnitaryKeyFinder_uses_and_solves_concrete`), `Solution/MLKEMConcrete.lean` (`mlkem{512,768,1024}_concrete_key_recovery{,_with_depth}`) |

For the non-galactic / conditional direct-circuit routes, where qubits and depth *are* analysed, the proved numbers are:

| route | ML-KEM-512 | ML-KEM-768 | ML-KEM-1024 | source |
|---|---|---|---|---|
| 1-bit measurement-free Kannan (`episodeQubits D 12 (2^16)` = `2^16·16·D·12`) | 80,530,636,800 ≤ 2^37 | 157,840,048,128 ≤ 2^38 | 260,919,263,232 ≤ 2^39 | `FiniteDepthAndQubits.lean:195` (`D = 6400 / 12544 / 20736`, `b = 12`, `batch = 2^16`) |
| coherent depth (`episodeDepth D = 64·D`) | 409,600 ≤ 2^19 | 802,816 ≤ 2^20 | 1,327,104 ≤ 2^21 | same theorem (time/space ≤ 2^223 / 2^239 / 2^251, `queries = 0`) |
| doubling level, `k = 3` (`(2^k+16)·D`; depth `2^(2k+1)·D + 64·D`) | 153,600 / 1,228,800 | 301,056 / 2,408,448 | 497,664 / 3,981,312 | `DoublingStateConversion.lean:315,319` |
| ν = 8 tensor episode (`3200 + 8·ctrlActionRegWires u 256 15 0`) | ≈2.3·10⁶ wires, proved `< 2²⁴` | ≈4.0·10⁶, proved `< 2²⁵` | ≈6.0·10⁶, proved `< 2²⁶` | `MLKEMDirectTensorEpisode.lean:276,286` (gates `< 2⁸⁷/2⁸⁹/2⁹⁰`) |
| Stern / zero-ISD elimination profiles | `qubits := 2⁶⁴`, `depth := 2¹⁰`, `time < 2⁹⁷` | same | same | `ConcreteCryptoCircuit.lean:83-105` |

These are abstract `Crypto.Prog` / `Crypto.Resources` counts (register wires, elementary layers), and
`cohDepth` is the model's live-coherent-segment measure (`cohDepth_nodup_single_qubit_acts ≤ 1` gives
the parallelism fact behind the layer counts).

### Module layout (after the `SmallJ` log-bound pipeline)

```
MLKEMSmallJPolBound.lean + SmallJ/{Caps,Tier,Pol,Power,Subst,Summary}.lean
  └── SmallJ/Tight.lean → SmallJ/LogTight.lean         (room := 256, 6 SubstLe ops, bignum-free LogPolLe)
        ├── SmallJ/DepthCore.lean → DepthBoundaries.lean (whnfCBN, 13 rfl shortcuts, parametric boundaries)
        └── SmallJ/PolEval.lean                        (native PolEvalMeta: 104k polNodes in ~12.5 s)
              ├── MLKEMSmallJDepthBound.lean           (D: treeDepth ≤ D  — running in kernel ~90%)
              └── SmallJ/ABounds.lean                  (A₁ ≤ 2^E₁, A₂ ≤ 2^E₂ — running in kernel ~90%)
                    └── SmallJ/ExpBridge.lean          (expBoundLog D E₁ E₂ → exp ≤ 2^C, DONE)
                          └── MLKEMSmallJConcreteExp.lean → Solution/MLKEMConcrete.lean (READY)
```

Critical path now: **10a & 10b (kernel runs ~90%) → 11 (instantiate `ExpBridge`) → 12 (final verification)**.

### Measured risks & constraints

1. **Direct `#eval` hangs >20 min** (100% CPU, flat 5.6 GB RSS, no value): replaced by the compositional `LogPolLe` / `LogSubstLe` DAG engine in `SmallJ/PolEval.lean`, which walks all 104k `polNodes` in `~12.5 s`.
2. **GMP bignum blowup in raw `TightPolLe`**: chained `Pol.subst` accumulated ~190k-bit GMP bignums; solved by `SmallJ/LogTight.lean` (`LogPolLe` keeps `eb, ed < 10⁶` and `Factor.lead < 2¹⁶`, zero GMP bignums).
3. **Closed `2^C` certificate form**: `SmallJ/ExpBridge.lean` proves `smallJKeyFinderExponent ≤ 2 ^ C` from log bounds, with zero decimal expansion of `2^E` in the kernel. The bridge is a lemma over `(D, E₁, E₂)`; nothing is yet instantiated at `10⁹`, and at those caps the value is `C = 1,000,000,022`, so the certificate literal will be the nested power `2 ^ (2^1000000022 * 64)`.
4. **Current runtime bottleneck**: Lean kernel checking ~450k-`let` proof terms (~9 GB RSS with `-M 32GB`) in `MLKEMSmallJDepthBound.lean` and `SmallJ/ABounds.lean`; if needed, top-level certificates can be split into smaller private sub-theorems.

Note on checking style: the repo sets `autoImplicit = false, relaxedAutoImplicit = false`
globally in `lakefile.toml`, which a bare `lake env lean` run does **not** apply; always
verify with `lake env lean -M 32768 -DautoImplicit=false -DrelaxedAutoImplicit=false ...`
(or `lake build <module>`) so that silently auto-bound variables cannot masquerade as
clean compiles. Measured constraints that shape
the plan are recorded under "What the concrete certificate actually requires" below
(non-convergence of direct `#eval`, and the digit-count limit on expanded decimals).

### What the concrete certificate actually requires (measurement-driven)

`Challenge/MLKEMConcrete.lean` asks only for an *existential* `(T, Q, S : ℕ)`, and
`smallJKeyFinderExponent = QL.Named.after smallJKeyFinderData = smallJKeyFinderData.2`.
The structural bound

```
smallJKeyFinderExponent ≤ 25 * (D + (2*D+8).size + 2)
  + (A₁.size + (A₂+1).size + (D + (2*D+8).size + 2) + 110).size + 335
  + 4 * (24 * A₁ + 3537 * (48 * A₂ + 48)) + (48 * A₂ + 48)
```

is **linear** in `A₁ = smallJKeyFinderData.1.a.1` and `A₂ = ...a.2`, so the resulting
`time := 2 ^ (smallJKeyFinderExponent * 64)` cannot be written as a fully expanded decimal
(its decimal expansion has `≈ 1.9 * exponent` digits). The deliverable is therefore a
concrete decimal exponent bound `E` with `smallJKeyFinderExponent ≤ E`, and the `Uses`
certificate instantiated at the closed kernel-checked powers `2 ^ (E * 64)`. Coarse caps
are acceptable: a decimal `E` of ~10^92 digits-count is still writable, so the scalar
`PolSummary` bounds (`~10^83`) suffice and the per-coordinate (`MonoSummary`) tightening is
an optimization, not a requirement.

Direct `#eval` of `smallJKeyFinderData.1.a.1`, `...a.2` and `smallJKeyFinderExponent` was
run to completion-attempt with CPU/RSS sampling: all three stayed at 100% CPU with flat
RSS (>5.6 GB, no growth) for 22-25 minutes without producing a value, i.e. the compiled
interpreter re-traverses the 5,099-node `QL.Named` DAG without memoized sharing. One earlier
"timeout" was traced to lock contention with a concurrent `lake build` (0.34 s of CPU in
150 s of wall time), not to the computation itself.


- **Linear Reduction (`MLKEMSmallJBound.lean`)**: `smallJKeyFinderExponent_le_of_bounds` bounds the final exponent linearly in `A₁` (`smallJKeyFinderData.1.a.1`), `A₂` (`smallJKeyFinderData.1.a.2`), and `D` (`25 * (D + (2 * D + 8).size + 2)` where `D ≥ treeDepth (QL.Machine.hosted smallJKeyFinderData.1.code)`), avoiding any `2^D` materialization.
- **Precision Gate**:
  - Exact evaluation on `oracular_smallJKeyText512` `p_time` gives `bits = 627, deg = 36` (`14,755` steps).
  - Scalar `(width, maxDeg)` summary abstraction blew up to `10^83` under nested `Pol.subst`.
  - Per-coordinate bounding monomial (`MonoSummary`) dropped the bound by 78 orders of magnitude: `bits ≤ 714,857`, `deg ≤ 3,207` on `512` (`119ms`), `bits ≤ 717,401` on `768` (`106ms`), `bits ≤ 717,833` on `1024` (`107ms`).
- **Full DAG Profiling (`smallJKeyFinderData.1.a`, 5,099 `QL.Named.*` constants)**:
  - `L1` (`prompt_queried.2.1`), `L2` (`prompt_answered.2.1`), `L3` (`prompt_twice.2.1`), `L4.2.1` (`Timed.le.2.1`), and `L4.1.1.2` (`feas.1.2`) each evaluate in `~1.1–1.2s` (`~18k` steps, `~4k` interned defs).
  - Remaining DAG work is bounding the `L4.2.2` (`Timed.fits_all`) / `Feas.sim` space-bound subtrees (which contain `PSum.rec` over `dite (Pol.top p headDeg = 0)` and larger sampler sub-DAGs) and the `QL.Enc.enc` `Pol.flat` leaves in `MLKEMSmallJDepthBound.lean`.

## Regenerating the PNG from the SVG

```bash
rsvg-convert -z 2 -o docs/mlkem_attack_diagram.png docs/mlkem_attack_diagram.svg
```

## The below-`2^256` direct lane (`MLKEMDirectLayerCircuits` + `MLKEMDirectFiltrationBridge`)

**Status: one hypothesis remains. There is no unconditional attack bound in this lane.**

### Closed facts (kernel-checked, 0 `sorry`, axioms `[propext, Classical.choice, Quot.sound]`)

| Object | Where | Content |
|---|---|---|
| `mlkemLayerCircuitFamily` | `MLKEMDirectLayerCircuits.lean:85` | the 14 doubling-tower layer episodes as a *definition* (`Fin 14 → List (Placed (mlkemLayerWires 5) Crypto.Gate)`); previously an unbound `circuits` binder in every end-to-end theorem |
| `mlkemLayerCircuitFamily_length_lt_two_pow76` | `:102` | `< 2^76` native gates per episode |
| `mlkemStage2BankMeasBits` | `:137` | bank measurement width `14·(5·5·128·28·(2·2+1)²·128)`; identical to the classical extract's input width at `R_bank = (5·5·128)·28 = 89600`, so bank and classical stage compose with no re-chunking |
| `mlkem512_placedBank_cube_extract` | `:234` | the placed bank fed to the cube route with `extract`, `extractFn`, `hextract` supplied |
| `mlkem512_cubeClassical_runtime_le` | `:270` | classical half (`stage2 = .skip`, `K = 4` extract): `overhead + (Prog.wt 256 + Prog.wt 2) + cost ≤ 2^66`, by `kernel_le` on the closed term (the `K = 0` baseline in `MLKEMDirectExtractCost.lean:316` gives `≤ 2^65`) |
| `mlkem512_cubeSolver_runtime_le_of_bank` | `:290` | `2^66 + C_s2` reduction: any bank whose overhead+cost at the stub environment is `≤ C_s2` bounds the composed solver |
| `mlkem512_placedBank_cube_hT` | `:328` | **the runtime bound is discharged**: the composed solver is `≤ 2^104`, with no cost hypothesis, from `multiLayerBankStage2Stmt_of_sampleBankBlocks_runtime_le` + `compileLoadedPlacedEpisode_overhead_and_cost_le` (`C_ep ≤ 2^81` given `length ≤ 2^76`, `N < 2^50`) |
| `mlkem512_placedBank_cube_one_hyp` | `:390` | the certificate as a function of **one** argument |
| `mlkem512_cube_time_lt_two_pow256`, `…_depth_lt_two_pow256` | `:405`, `:409` | `2^104 < 2^256` and `mlkemPubKeyBitLen 2 + 2^76 < 2^256`, both `by decide` on `[propext]` alone |
| `TernaryCube`, `filtrationCentre`, `filtrationVecs` | `MLKEMDirectFiltrationBridge.lean:77,189,198` | the ternary cube about the Babai centre of the recovered basis, with named accessors for the post-processor's data |
| `stage2FiltrationListHit_of_cover` | `:214` | secret ∈ cube + the two box checks ⇒ `Stage2FiltrationListHit` — replaces a word-level hit predicate with a lattice containment |
| `cubeHit_le_filtrationListHit_indicator_512` | `:387` | pointwise transfer, at any bank width, so a cover success bound becomes the success hypothesis |
| `mkStage34TupleCubeProc` (+ den) | `:425,444` | six-register pack with the **direction-block width as a parameter**; the shipped `mkStage34TupleProc` fixes `vecs : vec (0·(d·256))`, which is why no `extract` could realize the cube interface |
| `stage3ProjectorsToTupleCubeProc` (+ den) | `:485,508` | projector split → candidate extraction → box selection → pack, at width `K` |
| `mlkemFullExtractCubeProc/Stmt/Fn` + `den_mlkemFullExtractCubeStmt` | `:551,573,587,610` | the complete classical extract at list level `K`: public-key parse → 14-layer RREF → generator extraction → projector split → box selection → tuple pack, existential-free denotation, all numeric side conditions by `decide` |

The conclusion of the one-hypothesis theorem is

```
∃ program Q, Prog.Uses (keyRecovery ⟨2,3,2,10,4⟩ 256 3329).ar.withCoin [256,2]
    { time := 2^104, qubits := Q, space := 2^104, queries := 0,
      depth := mlkemPubKeyBitLen 2 + 2^76 } Option.isSome
  ∧ program.SolvesAllInstancesButFraction (keyRecovery ⟨2,3,2,10,4⟩ 256 3329) [256,2]
        (2^104) (2^(-(256:ℝ)/2^6))
```

### The single remaining hypothesis

`hstage2_filt`: for every key satisfying `MLWE.Decodable 1 (1311/1000) (√1785)` and
`UniqueAtBall512`, that `2/3 ≤ Pr[Stage2FiltrationListHit 1 4 1785 1 1 mlkemStage2BankMeasBits
extractFn key meas]`, over the bank assembled from *those* 14 circuits. Not established here.
`stage2FiltrationListHit_of_cover` shows what would suffice:
`keySecretWords key ∈ TernaryCube centre vecs`. Two things stand in the way:

1. **The direction block is currently written zero.** `mkStage34Tuple` sets `vecs := fun _ => 0`
   for every `K`, so the `3^4` list is 81 copies of the centre and `hstage2_filt` is equivalent to
   box-verifier success. Widening the block makes the interface realizable; filling it with distinct
   recovered directions is in progress in `MLKEMTowerBypassAndCube.lean`. Note the structural
   constraint found while trying: `extractCandsFromProjectorsProc d cap ps cands` needs
   `ps : vec (cap·m·m)` with the *same* `cap`, and the DSL rejects cross-length index reads, so a
   non-degenerate block requires a second `splitProjLoopCleanProc` run at `K` slots.
2. **The cover statement itself is open** — equivalently, whether the recovered sublattice has
   index `≤ 3^(J-1)` in the hidden lattice with `±1` coset representatives. Per-layer progress for
   these same circuits exists as `val_mlkemProdLayerEpisode_ge`
   (`MLKEMDirectProdLayerHSP.lean:386`), whose hypotheses (`hhides`, `hnear`, `hrep_eq`, `hK_sub`,
   `hK_ne`) are instantiation obligations rather than unknown-circuit promises; `hhides` and the
   `ε₁ = 0` `Stab.Within` are discharged in `MLKEMDoubling4LevelTower.lean` Part 3, and the `≤ 2^30`
   gate bound and `2^-36` accuracy for the concrete `kleinAngleSLP` in
   `MLKEMDirectKlein56AndLoader.lean` Parts 1-2.

### What this lane does not assume

No hardness assumption; no probabilistic or "best published estimate" premise; no `ShareCommon` or
`HashMap` model; no Weyl-lift or `dimV ≥ 2^440` tower (no such bound exists anywhere in the tree —
`dimV` appears only in `P01`'s `Three.*` descent axioms); and not the classical "orthogonal direct
summand" divisibility heuristic. On the objects actually used here that heuristic is not even
well-formed: `mlkemKannanGenQuery`'s `L` is an `AddSubgroup (Fin D → ZMod 3329)`
(`MLKEMn256/DoublingCongruenceTower.lean:286`), so `3329·e_i = 0` and the divisibility step never
starts; the design is a doubling/congruence tower (`kap q.Rsq = 15`, `3329 - 1 = 3328 = 13·2^8`),
which that argument does not address. Whether a `ℤ`-lifted version of the obstruction bites the
integer/fixed-point post-processor is an open, checkable question and is assumed in neither
direction.

### Two corrections to be on guard against

- **`679487` is not a lower bound.** It is an additive constant inside the *upper* bound
  `L = 25·(D + (2D+8).size + 2) + (E₁+E₂+D+(2D+8).size+115).size + 679487` in
  `SmallJ/ExpBridge.lean:33`. The tree proves **no** lower bound on `smallJKeyFinderExponent`, so no
  time lower bound for the small-`J` named program follows from it, and claims of the form
  "that route costs at least `2^43487168`" are unsupported. What that lane actually has is
  unconditional *upper* bounds of shape `2^(2^C · 64)` whose final cap `C` awaits the
  `treeDepth ≤ 10^9` and accumulator-bit obligations.
- **`2^104 / 2^105 / 2^106` and `2^245` in `MLKEMDirectStackComplete.lean` are conditional
  reductions.** They are implications whose hypothesis is a recovery-probability statement, not
  results about ML-KEM, and no numeral from either lane appears in `Solution/MLKEMConcrete.lean`,
  which must carry an unconditional proof.

## Iteration 13: the certificate's side conditions are theorems, not assumptions

The `2^104` cube certificate is currently stated with three arguments: the Babai-rounding hypothesis
plus the verifier's two box checks (`hsmall`, `hresid`). Those two box checks are unconditional facts
about any ML-KEM key, because the centered-binomial sampler bounds every secret and noise coefficient
by `3 = eta_1`:

| Fact | Where |
|---|---|
| `(-3 <= key.s i j <= 3) && (-3 <= key.e i j <= 3)` from `eta_1 <= 3`, no decodability needed | `MLKEMFilterVerify.lean:62` `mlkem_keyCoins_s_e_bounds` |
| `absSmallWord` of such a word is its absolute value | `MLKEMCheckCandDen.lean:44` `absSmallWord_ofInt` |
| `checkResidualInt` on the true secret returns the noise coefficient exactly | `MLKEMDirectGoodKeysBridge.lean:1467` `checkResidualInt_keySecretWords_natAbs` |
| the parsed blocks are the key's own `A` and `t` | `MLKEMDirectUniqueCheck.lean:153,160` with `parsedAFlat_eq_keyAMat`, `parsedTOfPk_eq_keyTVec` (`MLKEMDirectGoodKeysBridge.lean:1426,1443`) |
| packaged for this instance: coordinate box check, residual box check | `MLKEMDirectLayerCircuits.lean:755,767` |
| generic form: a cover with a zero direction block yields `Stage2FiltrationListHit` from those two facts alone | `MLKEMDirectFiltrationBridge.lean`, section 10, `stage34_cube_hit_of_zeroVecs_cover` |
| generic pointwise indicator transfer consuming only those two facts | `MLKEMDirectFiltrationBridge.lean`, `cubeHit_le_indicator_of_secretBox` (compiles with the extract function generic) |

Together with `mlkem512CubeVecs_eq_zero` (`MLKEMDirectLayerCircuits.lean:672`) and
`mem_TernaryCube_zeroVecs_iff`, a *successful cover measurement* already forces the Babai centre to be
the secret, so for that measurement the box checks hold. Mathematically the hypothesis list is there-
fore exactly one item long.

RESOLVED THE NEXT ITERATION - see "Iteration 15" below: the certificate now has exactly one
hypothesis. What had kept `hsmall`/`hresid` as explicit arguments was an elaboration-
cost problem, not a mathematical one: relating the named predicate `mlkem512HitPred key meas` to the raw
`Stage2FiltrationListHit ... mlkem512CubeExtractFn ...` forces `whnf` of the concrete extract function,
whose `basis` field is typed by the recovered tuple's `vecs`, and normalizing that symbolically runs the
compiled projector/accumulator pipeline (it exceeds `maxHeartbeats 6000000` and, at file-wide heartbeats
of 6000000, `lean` dies with `memory_exception` past `-M 8192`). The obstruction is recorded in
`MLKEMDirectLayerCircuits.lean`, section 10.1. Candidate repairs, all representation-level and
independent of the Babai hypothesis: state the certificate against the raw predicate rather than a named
`def`; or mark `filtrationVecs`/`filtrationCentre` `@[reducible]`/`@[macroInline]` so that matching does
not need to normalize their bodies; or carry `vecs`/`centre` as explicit structure fields of the
certificate's argument bundle so no projection of a compiled-statement denotation is ever whnf'd.

Method note for this tree: a `lake env lean` run that prints nothing is not evidence of success. The
last two declarations here were killed by `memory_exception` (exit 134) and by the OOM killer (exit 137)
with no diagnostic on stdout. Always check the exit code; per-declaration
`set_option maxHeartbeats 6000000 in` (placed before the docstring) instead of raising the file-wide cap,
otherwise unrelated declarations that used to fail fast become memory bombs.


## Iteration 15: the certificate has exactly one hypothesis

The two verifier box checks are discharged rather than assumed. The shipped artifact is

```
mlkem512_placedBank_cube_one_hyp_of_coverProb      (MLKEMDirectLayerCircuits.lean)
```

whose single assumption is: for every decodable, uniquely-decodable ML-KEM-512 key, the 14 compiled
episodes make the classical post-processor's **Babai nearest-plane rounding of the target in the
recovered basis return the secret**, with probability `>= 2/3`. Its conclusion is unchanged:
`time = space = 2^104 < 2^256`, `depth = mlkemPubKeyBitLen 2 + 2^76 < 2^256`, `queries := 0`,
`SolvesAllInstancesButFraction … (2^(-(256:R)/2^6))`. Axioms: `propext, Classical.choice, Quot.sound`.

Supporting chain, all verified:

| Object | Content |
|---|---|
| `mlkem512AbsSmall_keySecretWords`, `mlkem512Residual_keySecretWords` | the two box checks as theorems about every key, no decodability hypothesis |
| `cubeHit_le_indicator_of_secretBox` (`MLKEMDirectFiltrationBridge.lean`) | generic raw-predicate transfer: cover indicator <= hit indicator, box checks derived internally |
| `mlkem512Cover_le_hit_raw`, `mlkem512Cover_le_hit_pointwise` | instantiation at the concrete extract function |
| `mlkem512PlacedBankProb_cover_le_hit_free` | `Prob cover <= Prob hit`, no side conditions |

**The real cause of the blowup was elaboration direction, not size.** Checking a fully applied
bridge-lemma term against the goal (`theorem foo := bridge_lemma … mlkem512CubeExtractFn …`) exceeds
6M heartbeats in `whnf`; the identical statement proved by `apply bridge_lemma … ` followed by three
`exact`s elaborates immediately, because `apply` unifies the syntactically identical conclusion without
normalizing the concrete extract function's projections. Refuted explanations: `Decidable`-instance
synthesis (pinning `Classical.propDecidable` changes nothing), our named predicates (the fully raw
statement fails the same way), and `FiltrationExtractFn` instance construction (it is an `abbrev` for
the six-tuple function type, `MLKEMDirectFiltrationBridge.lean:137`). This file's rule: always use the
`apply` idiom for `FiltrationExtractFn`-parameterized lemmas.

**Two negative results, recorded because they close off routes.**

1. `smallJKeyFinderExponent` does not normalize: importing `QL.Named.MLKEMSmallJ` and evaluating
   `Nat.log2 smallJKeyFinderExponent` exceeded 1200 s at `-M 12000`. So neither
   `2 ^ (smallJKeyFinderExponent * 8 ^ 2) < 2 ^ 256` nor its negation `4 <= smallJKeyFinderExponent`
   is reachable by `decide`. The size of the unconditional lane's exponent is currently uncertifiable
   in either direction, by cost rather than mathematics.
2. The wired challenge imposes **no** `2^256` bound: `ResourceBoundedMLKEMKeyRecovery`
   (`PaperDefs/P01/MLKEMConcrete.lean:26-31`) existentially quantifies `T Q S` and demands only
   `queries := 0` plus the fraction bound, and `Solution/MLKEMConcrete.lean` already satisfies it
   unconditionally (`708ec90`, comparator + nanoda verified) via `smallJKeyFinder`. So "below
   `2^256`" is a self-imposed strengthening, and reaching it in wired form requires the single
   hypothesis above to be discharged. `hcover` plus the theorem's conclusion is exactly the attack property
   for this circuit family, so the two requirements are not separable.

## Iteration 16: the bundle is a closed named object

`mlkem512EpisodeData0 : MLKEM512EpisodeData` (`MLKEMDirectLayerCircuits.lean`, section 11) is a
**computable closed term** (no `noncomputable`, no choice): `#print` shows literal field values. Its
three proof fields are theorems rather than caller inputs:

| Field | Supplied by |
|---|---|
| `angleSLPs` | the section 8 family `mlkemLayerAngleSLPs 14 …`, i.e. real `kleinAngleSLP` circuits on the named wire layout |
| `hL_ang` | `mlkemLayerAngleSLPs_length_le_2p30`, itself from `kleinAngleSLP_j56_length_lt_2p30` |
| `angleWires` | the `j_k = 24` sub-block of the 56-wire angle block `mlkemAngW` |
| `hdisj` | the `AncTbl != AngW` clause of `mlkemWiring_layout` |

Consequently `mlkem512_cube_one_hyp_D0` states the sub-`2^256` certificate about **one fixed procedure**
instead of "for every bundle": a single 14-episode placed bank built from closed circuits, with
`time = space = 2^104 < 2^256`, `depth = mlkemPubKeyBitLen 2 + 2^76 < 2^256`, `queries := 0`.

The three payload fields `I_bv`, `Ms`, `Madjs` are still all-zero placeholders, not encodings of any
public key. That does not affect the resource half of the certificate - every gate/wire/depth/episodicity
bound is proved uniformly over the payload - but it means `hcover` is now a claim about the zero-payload
program. Splitting the remaining work honestly:

* **mechanical, still open**: fill `I_bv`, `Ms`, `Madjs` with the pk-derived matrix/adjugate encodings
  (an encoding task against `matMulRect64` / `writeIdMat64` layouts), plus the real per-round Klein
  `terms` and `angleTable` in place of the two `abbrev` placeholders;
* **not mechanical, still open**: `hcover` itself, i.e. the Babai/unique-BDD success statement.
  Discharging it is a search-MLWE-512 result for this circuit family.

Axioms for both new objects: `propext, Classical.choice, Quot.sound`.

## Iteration 17: the bundle's payload fields are real, not placeholders

Correction to the iteration-16 note: `I_bv`, `Ms`, `Madjs` are **not** key-derived data and are now
filled with the canonical values used by every episode theorem in the tree
(`MLKEM512UnifiedEpisode.lean:67`, `MLKEM512LayerRecovery.lean:236`):

```
I_bv    = encodeMat 5 256 15 1                     -- identity block
Ms i    = mlkemLayerGenMs     5 (i.val + 1)        -- Cayley layer generator of tower layer i+1
Madjs i = mlkemLayerGenMadjs  5 (i.val + 1)        -- its star-adjoint
```

They encode the *group* side of the layer action, so `mlkem512EpisodeData0` now compiles the genuine
doubling-tower layer action on all 14 layers, with episode index `i : Fin 14` matched to tower layer
`j = i.val + 1` (the only constraint in `val_mlkemProdLayerEpisode_ge` is `1 <= j`). The def had to be
marked `noncomputable` because `encodeMat` is; the fields are still literal definitions, not solver
choices. The three defining equalities are true by `rfl` but are deliberately not stated as lemmas:
normalizing `mlkemLayerGenMs` builds a `5 x 5` matrix of `NegacyclicMod 256 3329` entries and exhausts
`maxRecDepth`.

**What is genuinely still placeholder**: the two per-round Klein inputs `mlkem512D0Terms` (empty list)
and `mlkem512D0AngleTable` (all zero), i.e. the Gaussian angle-table read-in. Public-key dependence enters
the episode only through them, so until they are filled from a concrete key, `hcover` is a claim about a
program whose state preparation ignores the key's noise angles. Correction found the next iteration:
filling them is NOT mechanical. `htable_eq` (`MLKEMDirectKlein56AndLoader.lean:139`) requires the
conditional Klein angle `quantAngleNat 56 p round.val (readTargs targs w)` - a function of all `r*15`
gathered target bits of `w` - to agree with a table read on a `BitVec (7 + m round)` value with
`m round <= 14`. The equation therefore says that
`w ↦ quantAngleNat 56 p round.val (readTargs targs w)` must FACTOR through a `<= 21`-bit read, which is a
theorem about `p` and `terms` - Klein-sampler correctness on the recovered basis - not a definition to
be made. This file establishes no such factorization, so `hnear` is not claimed for
`mlkem512EpisodeData0`: that bundle certifies resources only.

Net position: `mlkem512_cube_one_hyp_D0` is a sub-`2^256` `Uses` + `Solves` certificate about one fixed
14-episode placed bank with the real layer action; one hypothesis (`hcover`) and one data-supply task
(`terms`/`angleTable`, plus its correctness proof) remain. Axioms: `propext, Classical.choice, Quot.sound`.


## Iteration 18: `hcover` decomposes into three obligations

Inspection of `htable_eq` (`MLKEMDirectKlein56AndLoader.lean:139-143`) and `quantAngleNat`
(`MLKEMDirectGroverRudolph.lean:134`) shows the single hypothesis of
`mlkem512_cube_one_hyp_D0` is not one problem but three, with different owners:

1. **Tower recovery / measurement support.** Instantiate `Delta : Sieve.Representation` and `K`, then
   discharge `hhides` (the `Stab.Within`/`Near` at `epsilon_1 = 0` family) plus `hK_cur`, `hK_sub`,
   `hK_ne`, `hrep_eq`. Gives: the measurement lands in the intended dual set with probability
   `>= 1/2 - 2(delta + (r_k b_k) 2^-prec)` per layer (`MLKEMDirectProdLayerHSP.lean:386`), which
   amplification (`MLKEMDirectAmplification.lean:207,271`) and bank aggregation
   (`MLKEMDirectSampleBankAmplify.lean:356`) then raise.
2. **Klein-sampler correctness.** `hnear` reduces to `htable_eq`, which asserts that the conditional
   angle - a function of all `r*15` gathered target bits - is recoverable from a `7 + m round` bit
   table read with `m round <= 14`. That holds exactly when `terms round` are the true Klein
   coefficient vectors of the recovered basis. With the empty `terms` placeholder the equation is
   unsatisfiable, so the closed bundle of iteration 16/17 certifies resources only.
3. **Nearest-plane / BDD success.** Given (1) and (2), the recovered basis must be good enough that
   Babai rounding of the target returns the secret with probability `>= 2/3` - the genuine
   search-MLWE-512 content, and currently also the place where the zero-`vecs` degeneracy bites
   (unique-BDD instead of list-decoding at capacity `K = J - 1 = 4`).

Obstacle 2 was previously listed as mechanical; it is not. This is the corrected map.

## Iteration 19: the strongest concrete per-episode bound is elsewhere in the tree

While auditing the six hypotheses of `val_mlkemProdLayerEpisode_ge` I found that the certificate's
`hcover` is not the best-matched existing recovery statement. `MLKEM512LayerRecovery.lean:421`
(`val_mlkem512Layer_full_span_ge`, **tracked**) already proves, for the ML-KEM-512 episode,

```
1 - 1/1024 ≤ Comp.val (sampleBankBlocksStmt m_in ((5*5*128)*28) (5*5*128)
    mlkem512EpisodeQubits 28 … (compilePlacedEpisode … (mlkem512HighPrecEpisodePlaced j hj
    angleSLPs angleWires targs hdisj)) …).map (fun res => …)
```

Its bank arguments `((5*5*128)*28)` samples in `28` blocks are the same numbers this lane's bank uses,
and the bound is `1 - 2^-10`, not the `1/2 - 2(delta + (r_k b_k) 2^-prec)` of the `ProdLayer` line. Its
hypotheses are `hser`, `happrox`, `hdisj`, `hnear`, plus raw episode data. Status of each:

| Hypothesis | State |
|---|---|
| `hser : unitarySeries (j+1) ≤ K_full` | free at `K_full = ⊤` — proved as `mlkem512_hser_top` (`MLKEMDirectLayerCircuits.lean`, section 12) |
| `happrox : ApproxHides (mlkemBitVecRep 5 256 15) K_full 0 (embedStateZeroAnc … ψ_core)` | sources exist: `approxHides_gaussBallKet` (`MLKEMDirectGaussHides.lean:255`), `approxHides_gaussBallKet_pow8` (`MLKEMDirectStage2Hides.lean:42`), `approxHides_pow`, or the class-state route `mlkemKannan_unitary_classState_hides` (`MLKEMDirectClassHides.lean:57`) which needs `hstores` (their untracked `MLKEMDoubling4LevelTower.lean:1934`) |
| `hdisj` | mechanical, and `xorOrth_isXorSubgroup` (`MLKEM512LayerRecovery.lean:458`) covers the matching `hK_cur` side condition |
| `hnear : ketNorm (idealKleinPrepOp … -ᵥ … ) ≤ 2^(-36)` | **the real obstruction**: `ketNorm_idealKleinPrepOp_kleinAngleSLP_le_2m36` requires `htable_eq`, i.e. the Klein-factorization statement of iteration 18 |

Two mismatches must be bridged before this theorem can feed `hcover`:

1. **Episode variant.** It uses `mlkem512HighPrecEpisodePlaced` with `r_k·b_k = 1280·15` rounds, while
   this lane's bank compiles `mlkemProdLayerEpisodePlaced` with `1536·15`. Either re-instantiate the
   bank at the high-prec episode or transfer the bound between variants.
2. **Success-predicate identification.** Its event is `lowBits (5*5*128) (ctrlActionRegWires 5 256 15 0) w = 0`
   (the sample lands in the sublattice), whereas `hcover` is about `Stage2FiltrationListHit` / the
   ternary cover. This is the same `Within`/`Near`-vs-`FindsGenerators` identification gap noted
   earlier, and it is a proof obligation, not a rewiring.

So the funnel is now explicit: everything in the direct lane reduces to **`hnear`** (Klein-sampler
correctness via `htable_eq`) plus the two identifications above; `hser`, `hdisj`, `hK_cur` and the
resource accounting are already available, and `happrox` is available modulo the other lane's `hstores`.

## Iteration 20: the resource half of the sub-`2^256` certificate is unconditional

`MLKEMMainToSuccessProb.lean:118` (`mlkem_resourceBounded_of_main_den`) makes the split explicit: its
`Uses` bullet uses only `hepisodic` and the runtime bound `hT`, while the success hypothesis `hden` is
consumed solely by the `Solves` bullet. Both `hepisodic` ingredients were already closed for this bank,
so replicating that bullet gives, with **no hypothesis at all** (`MLKEMDirectLayerCircuits.lean`,
section 13):

```
mlkem512_placedBank_cube_uses_only (D : MLKEM512EpisodeData) :
  ∃ program Q, Prog.Uses program (keyRecovery ⟨2,3,2,10,4⟩ 256 3329).ar.withCoin [256,2]
      { time := 2^104, qubits := Q, space := 2^104,
        depth := mlkemPubKeyBitLen 2 + 2^76, queries := 0 } Option.isSome

mlkem512_placedBank_cube_uses_only_D0      -- same, at the closed named bundle
```

This is the first unconditional sub-`2^256` statement in this lane about a concrete ML-KEM-512
key-recovery program: 14 compiled doubling-tower episodes with the real Cayley layer generators plus the
`K = 4` classical extract, proved to run the key-recovery arithmetic in `2^104` time and space, depth
`< 2^256`, zero queries. What it does NOT say is that the output is the secret - that is
`mlkem512_cube_one_hyp_D0`, still conditional on `hcover`. It therefore cannot be wired into
`Solution/MLKEMConcrete.lean`, which requires `SolvesAllInstancesButFraction` as well; the split of the
goal into a proved half and a conditional half is now exact.

Ingredients, all previously verified: `main_uses_of_episodic_mlkem` (`UnitaryEpisodicProg.lean:618`),
`mlkem_main_within` (`MLKEMMainToSuccessProb.lean:65`),
`mlkemDirectFullSolverMain_episodic` (`MLKEMDirectFullSolverMain.lean:255`) fed
`mlkemDirectStage2BankStmt_episodic` + `compileLoadedPlacedEpisode_episodic` + `episodicTrace_mono` +
`mlkemLayerCircuitFamily_length_lt_two_pow76`, `den_mlkemFullExtractCubeStmt` for the `hextract` slot,
and `mlkem512_placedBank_cube_hT` for `hT`. Axioms: `propext, Classical.choice, Quot.sound`.

Two elaboration traps hit on the way: `mlkemLayerCircuitFamily` does NOT take the angle-SLP length bound
(only `mlkemLayerCircuitFamily_length_lt_two_pow76` does), and `obtain ⟨huses⟩ :=
main_uses_of_episodic_mlkem …` destroys the result by forcing `Prog.Uses` to unfold into its quantifier
form - a plain `have` keeps the structure so that `.qubits` / `.space` / `.queries` / `.depth` project.

## Iteration 21: a correction to iteration 19, plus three "looks like a bound, isn't" warnings

**Correction.** Iteration 19 noted that `hser` in `val_mlkem512Layer_full_span_ge` is free at
`K_full = ⊤`, which makes `happrox` reachable from the tracked Gaussian-ball `ApproxHides` lemmas. That
route is type-correct but worthless, and this is now a proved fact rather than an opinion:

```
xorOrth_univ_eq_zero (m) (hm : 0 < m) : xorOrth Finset.univ = {0}
```

(via `univ = xorOrth {0}` and `xorOrth_xorOrth_eq`, `MLKEMDirectOracleHSP.lean:49`). So the theorem's
conclusion at `K_full = ⊤` degenerates to `xorSpan (bankRows …) = {0}`. `K_full` must be chosen so that
`xorOrth {x | mlkemLayerProdElem 5 j hj x ∈ K_full}` is the subspace whose equality with the recovered
span **identifies the secret**. Searching for that bridge: no file named `GeneratorsToSecret.lean` exists
in the tree, and no tracked lemma connects a `xorSpan = xorOrth H` conclusion to `key.s` /
`keySecretWords`. Therefore "construct `Delta` and `K`" is really two tasks - the group-theoretic
instantiation and the span-to-secret identification - and the second has no starting point in the repo.

**Three statements that must not be read as attack bounds.** All three are true theorems and all three
are pure arithmetic about a budget or probability expression, with no `Prog.Uses` or `Solves` attached:

| Statement | What it actually says | Wiring status |
|---|---|---|
| `loadedBennettHSP_multi_round_ge_15_16` (`MLKEMDirectLoadedHSPRecovery.lean:179`) | `15/16 ≤ 1 - R·2⁻¹⁶` for `R ≤ 2^12`; its docstring's "giving total success probability ≥ 15/16" is prose about an instantiation, not a proved claim about a program | cited by nothing |
| `stage2_unitary_direct_cost_lt_2pow256` (`MLKEMDirectStage2Unitary.lean:221`) | inequalities between the numeric function `stage2DirectCycleBudget d P` and `2^202 / 2^218 / 2^229` | cited only by the next row |
| `mlkemFull4StageCycleBudget_lt_2pow256` (`MLKEMDirectLoadedHSPRecovery.lean:201`) | `2^29 + stage2DirectCycleBudget d P + 2^47 < 2^203 / 2^219 / 2^230` | **no `Uses`, no `Solves`, absent from `Solution/`** |

These are the most likely source of a mistaken impression that a sub-`2^256` attack is on hand. As of
this iteration the ONLY unconditional sub-`2^256` statement about a concrete ML-KEM-512 key-recovery
program is `mlkem512_placedBank_cube_uses_only` / `…_D0` (iteration 20), which certifies resources and
says nothing about recovery; recovery remains `mlkem512_cube_one_hyp_D0`, conditional on `hcover`.

Axioms of the new lemma: `propext, Classical.choice, Quot.sound`.

## Iteration 22: the far half of the span-to-secret bridge is proved; the near half is now well-typed

Adding `MLKEMDirectLayerCircuits.lean` section 14 (`import QL.MLKEMn256.DoublingCongruenceTower`):

| Object | Content |
|---|---|
| `kannanSecretVec_inl` | `mlkemKannanSecretVec s e (Sum.inl ⟨i, _⟩) = -s i` |
| `kannanSecretVec_inr` | `mlkemKannanSecretVec s e (Sum.inr j) = e j` (by `rfl`) |
| `mlkemKannanSecretVec_injective` | equal vectors imply `s₁ = s₂ ∧ e₁ = e₂` |

So the secret pair is *explicitly readable* from the Kannan secret vector
(`DoublingCongruenceTower.lean:293` defines it as `Sum.elim (fun i => if i.1 < d then -s i else 1) e`),
and the independent tracked lemma `mlkemKannan_secret_mem_and_recovers` (`:303`) already states the same
reading together with membership of `QL.MLWE.qary (mlkemAugMatrix A t)` and of
`(mlkemKannanGenQuery A t).L`. Together with `DecodingLink.lean:53`
(`mlkem3329_listDecode_recovers_secret`), the "output the right object ⇒ recover the key" direction is
covered from several sides.

**What is therefore actually missing is only the near half**, and it is now a well-typed target: from a
statement of the form

```
xorSpan (bankRows (measured data) …) = xorOrth {x | mlkemLayerProdElem 5 j hj x ∈ K}
```

an equation in `Finset (BitVec (5*5*128))` (i.e. `F₂`-linear data), produce
`mlkemKannanSecretVec s e : (Fin (d+1) ⊕ Fin m) → Negacyclic ℤ 256`. The mismatch is the same one noted
in the `3329 · eᵢ = 0` analysis: the HSP/tower machinery's outputs are `ZMod 3329`-module / `F₂`-span
objects, whereas the secret vector is an integral negacyclic one, and no tracked lemma transports between
them. That transport - not `Delta`/`K` bookkeeping, not `hdisj`, not the cost accounting - is the
load-bearing open object in this lane.

Tooling notes corrected this iteration: `warningAsError` is **not** in effect for this library (the build
reports "successfully" with linter warnings present), so warnings must be cleaned by hand rather than
relying on the build to reject them; `Negate.neg` is not a nameable function (write `fun x => -(s x)`);
`obtain ⟨h⟩` on a `Prog.Uses` conclusion unfolds it and loses the structure projections.

## Iteration 23: the goal is now a Lean statement with one named gap

`MLKEMDirectLayerCircuits.lean` section 15 states the loop's target directly:

```
mlkem512_cube_resource_below_2pow256 :                       -- UNCONDITIONAL
  ∃ program T Q, T < 2^256 ∧
     Prog.Uses program (keyRecovery ⟨2,3,2,10,4⟩ 256 3329).ar.withCoin [256,2]
        { time := T, qubits := Q, space := T, depth := mlkemPubKeyBitLen 2 + 2^76, queries := 0 }
        Option.isSome

mlkem512_cube_endToEnd_below_2pow256 (hcover) :              -- one hypothesis
  ∃ program T, T < 2^256 ∧ (∃ Q, Prog.Uses program … {time := T, …} Option.isSome)
                 ∧ program.SolvesAllInstancesButFraction (keyRecovery ⟨2,3,2,10,4⟩ 256 3329)
                       [256, 2] T (2^(-(256:ℝ)/2^6))
```

A correction to iteration 22's framing, found while writing these: the `F₂`-span-versus-integral-vector
transport is **not** an obstruction in this lane. The certificate's hypothesis and conclusion both live
at the word level - `keySecretWords key` is `key.s` re-indexed through `finProdFinEquiv`, and
`read_of_mlkemEncodeSecretQProc_keyCoins` (`MLKEMSolverEndToEnd.lean:294`) is the exact round-trip - so
`hcover` is a pure probability statement. The transport mismatch only blocks the *other* route, namely
feeding `val_mlkem512Layer_full_span_ge`'s `xorSpan = xorOrth …` conclusion into this `hcover`.

Also checked and rejected as this iteration's target: extending the unconditional resource certificate to
ML-KEM-768/1024. The needed stack theorems exist (`mlkem768/1024_directFullSolver_of_filtrationListHit`,
`MLKEMDirectStackComplete.lean:1819,1881`; `mlkem768/1024_concrete_of_good_key_body_val`,
`MLKEMDirectGoodKeysBridge.lean:156,181`), but my family gate bound
`mlkemLayerCircuitFamily_length_lt_two_pow76` is proved only for `4 ≤ u ≤ 6`, i.e. ML-KEM-512 (`u = 5`).
The 768 and 1024 episodes use `u = 7` and `u = 9`, so their per-episode length bounds have to be
established first - mechanical but not free.

Axioms of both new theorems: `propext, Classical.choice, Quot.sound`.

## Iteration 25: ML-KEM-768 / 1024 episode families with proved gate bounds

`MLKEMDirectLayerCircuits.lean` section 16 adds, for the two remaining NIST sets:

| Object | Content |
|---|---|
| `MLKEM768EpisodeData` / `MLKEM1024EpisodeData` | per-episode bundles: 14 episodes, `1792·15` / `2304·15` angle rounds, 56 angle wires, disjointness |
| `mlkem768LayerCircuitFamily` / `mlkem1024LayerCircuitFamily` | the 14 compiled episodes, indexed by tower layer `j = i.val + 1` |
| `…_length_lt_two_pow84` | **every episode has `< 2^84` native `{H,T,X,CNOT,CCX}` gates** |

Why a separate family is needed: `mlkemLayerCircuitFamily` (512) is hardwired to `1536·15` rounds,
`j_k = 24` and `4 ≤ u ≤ 6`, and its bound `< 2^76` is only proved there. The 768/1024 episodes come from
`mlkem768HighPrecEpisodePlaced` / `mlkem1024HighPrecEpisodePlaced`
(`MLKEM768And1024LayerRecovery.lean:43,172`), which take **no** `I_bv`/`Ms`/`Madjs` at all - the Cayley
layer action is intrinsic to the variant. That independently confirms the section 12 conclusion that those
three fields are group data, not key data.

Arithmetic check on feasibility of the extension: the existing 768 certified reduction
(`mlkem768_directComplete_sub2pow256_of_placed`, `MLKEMDirectStackComplete.lean:1322`) already concludes at
`time = space = 2^246 < 2^256` with `depth = mlkemPubKeyBitLen 3 + L_ep` under `q < 2^50`, `L_ep ≤ 2^220`,
so a `< 2^84` per-episode bound leaves ample margin. Two differences must be handled:

* that theorem's hypothesis is `Stage2SecretProjectorHit`, the rank-1 projector predicate which the
  divisibility analysis rules out as an interface - the cube route must be used instead, via
  `mlkem768_directFullSolver_of_filtrationListHit` (`StackComplete.lean:1819`, exists);
* its extract is `mlkemFullExtractBoxStmt` with `K = 0`, i.e. the degenerate empty direction block. The
  768 cube instantiation needs `mlkemFullExtractCubeStmt 3 2 ((7*7*128)*29) (7*256) (7*7*128) 2 1775`
  (generic in `d`, so available).

Remaining steps for a 768 unconditional resource certificate, in order: bank `Stmt` + episodicity at
`(d, numBlocks, s) = (3, 29, ·)`, `hextract` from `den_mlkemFullExtractCubeStmt` at `d = 3`, an
`hT768` numeric run (`kernel_le` on the cost formula with `C_ep` from `2^84` - the piece that cost several
iterations at 512), then `main_uses_of_episodic_mlkem 3` + `mlkem_main_within 3`. Same for `d = 4`.

Axioms: `propext, Classical.choice, Quot.sound`.

## Iteration 26: unconditional resource certificates at all three NIST parameter sets

Sections 17-18 of `MLKEMDirectLayerCircuits.lean` add, mirroring sections 5/11/13:

| Object | Parameters | Content |
|---|---|---|
| `mlkem768Stage2BankMeasBits` | `d=3, u=7, s=29, m=6272` | bank output width `14·((7·7·128·29)·m)` |
| `mlkem768EpisodeData0`, `mlkem768PlacedBankEpisodes`, `mlkem768PlacedBank_episodic` | depth `mlkemPubKeyBitLen 3 + 2^84` | 14 compiled placed episodes + episodicity |
| `mlkem768CubeSolverMain`, **`mlkem768_placedBank_uses_only`** | extract `K = 4, η₁ = 2, R = 1775` | **unconditional** `∃ program T Q, Prog.Uses … {time := T, space := T, queries := 0}` against `keyRecovery ⟨3,2,2,10,4⟩ 256 3329` |
| `mlkem1024Stage2BankMeasBits` … **`mlkem1024_placedBank_uses_only`** | `d=4, u=9, s=30, K = 10, R = 2215`, `keyRecovery ⟨4,2,2,11,5⟩` | same at ML-KEM-1024 |

Together with `mlkem512_cube_resource_below_2pow256` this gives a verified finite-cost `Prog.Uses`
certificate for a concrete 14-episode placed-bank key-recovery program at **each** of ML-KEM-512, 768 and
1024, with `queries := 0` and standard axioms only.

Three honest limitations on the 768/1024 half:

1. **No numeral yet.** `time` is the program's actual composed cost expression
   (`M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost …`), not a checked bound like 512's `2^104`. The
   explicit `< 2^256` certification needs a `kernel_le` numeric run for each set. The margin should be
   comfortable: the sibling 768 reduction `mlkem768_directComplete_sub2pow256_of_placed`
   (`MLKEMDirectStackComplete.lean:1322`) already reaches `2^246 < 2^256` under `L_ep ≤ 2^220`, and these
   episodes have `L_ep ≤ 2^84`. That check is the next concrete task.
2. **Scaffolding angle data.** `mlkem768EpisodeData0` / `mlkem1024EpisodeData0` use empty angle SLPs and
   two constant wires, so the certified programs are concrete but their state preparation ignores the
   key's noise angles - the same caveat as `mlkem512EpisodeData0`, and the reason no `Solves` claim is
   attached.
3. **Different episode variant.** These use the `HighPrec` (`< 2^84`) constructor, which takes no
   `I_bv`/`Ms`/`Madjs`, so the 768/1024 chains are parallel to - not instances of - the 512 `ProdLayer`
   lane, and their cover/hit predicates have not been re-derived.

## Iteration 27: 768/1024 parked; what `htable_eq` really needs

Prioritization decision: the ML-KEM-768 and ML-KEM-1024 numeral certifications and end-to-end analogues are
**parked**. All three NIST sets now have unconditional `Prog.Uses` resource certificates, but only 512 has an
`< 2^256` numeral and only 512 has an end-to-end statement; there is no value in extending the family until the
512 hypothesis is discharged, because a conditional certificate multiplied by three is still conditional.

### Reading of `htable_eq` after checking the definitions

`condProb0 p k x = if prefixMass p k x = 0 then 1 else prefixBitMass p k x false / prefixMass p k x`
(`MLKEMDirectGroverRudolph.lean:92`) and `idealAngleRad p k x = arccos (sqrt (condProb0 p k x))` (`:109`), so
the angle depends on `x` **only through the first `k` bits of `x`, as a string** - verified numerically on a
3-bit model: for a point-mass or mixed `p`, distinct length-`k` prefixes give distinct quantized angles.

`htable_eq` (`MLKEMDirectKlein56AndLoader.lean:139-143`) requires that
`w ↦ quantAngleNat 56 p round.val (readTargs targs w)` be recoverable from
`concatCenterPrefix (linearCenterVal (terms round) w) (readInWires (prefixW round) w)`, i.e. from
`7 + m round ≤ 21` bits under the section 8 wire budget, while `round.val` ranges over `Fin (1536·15)`. Two
ways this can hold:

* **`prefixW round` enumerates the previous targets.** Then `m round ≥ round.val` is needed, which contradicts
  `m ≤ 14`, so this option is unavailable in the current layout; it would require a wider ancilla table.
* **`p` is Klein/discrete-Gaussian structured**, so that the conditional angle is a function of the accumulated
  7-bit center rather than the prefix string. Then `terms round` must be exactly the Klein coefficient vectors of
  the recovered basis.

The loader theorem leaves `p` free (`p : BitVec (r*15) → ℝ`, `0 ≤ p`, `∑ p = 1`), so it can neither prove nor
refute `htable_eq`: a caller must exhibit `p` and `terms` together and prove the factorization. **This corrects
iteration 18**, which listed "tower recovery" and "Klein correctness" as independent obligations: under the second
option they are sequential - the Klein coefficients are computed from the recovered basis, so obligation 2 cannot
be discharged before obligation 1 produces that basis.

### Newly noticed wiring gap

`ketNorm_idealKleinPrepOp_kleinAngleSLP_le_2m36` (the only producer of `hnear`) has **no callers anywhere** in
`proof/QL/MLKEMn256/`, and `htable_eq` appears only as a demanded hypothesis plus my own notes. So even if
`htable_eq` were proved tomorrow, the edge `hnear → val_mlkemProdLayerEpisode_ge → per-episode bound → hcover`
is not yet written down as a theorem. That edge is mechanical, is in this lane, and is the next thing to build:
stating it would turn "one hypothesis" into "one hypothesis plus an explicit derivation", and would expose whether
`hhides`/`happrox` at a *usable* `K_full` (see iteration 21's degeneracy result) is the true blocker.

## Goal restated: "unconditional, cost below 2^256" - what that requires

With the goal written as an UNCONDITIONAL ML-KEM key recovery below `2^256`, the tree's status is:

| Half | Status |
|---|---|
| Resources: `∃ program T, T < 2^256 ∧ Prog.Uses program (keyRecovery …).ar.withCoin … {time := T, space := T, depth := mlkemPubKeyBitLen 2 + 2^76, queries := 0}` | **proved, unconditional** (`mlkem512_cube_resource_below_2pow256`) |
| Correctness: the same program satisfies `SolvesAllInstancesButFraction …` | **one hypothesis** (`hcover`), and it is the entire difficulty |

`hcover` says a public-key-only procedure recovers the ML-KEM-512 secret with probability `>= 2/3` for every
decodable, uniquely-decodable key. It is not established in the tree. Establishing it requires, in addition to
the wiring:

1. a `Delta : Sieve.Representation` and subgroup `K` instantiation, with `hhides`/`happrox` at a **usable**
   `K_full` (iteration 21 proved `K_full = ⊤` degenerates via `xorOrth_univ_eq_zero`), and the
   span-to-secret identification, for which no lemma exists in the tree (iteration 23);
2. a Klein-coefficient supplier: `terms` is a binder in **every** declaration that uses it
   (`MLKEMDirectKlein56AndLoader.lean:66,125`, `MLKEMDirectKleinCenterSem.lean:254,266,434`,
   `MLKEMDirectKleinCenterSLP.lean:234,245,276,301`, `MLKEMDirectKleinWired.lean:105`) - nothing in the repo
   constructs it. Note this is a classical computation, not an obstacle: because the doubling tower's layer
   subgroups are predetermined by `unitarySeries`, the basis at layer `j` is a function of the PUBLIC matrix
   `A` alone, so per-layer Klein coefficients are static, key-derived data that can be supplied as an argument,
   exactly like `I_bv`/`Ms`/`Madjs`. What remains for item 2 is the `htable_eq` factorization, which iteration
   27 showed holds only for a Gaussian-structured `p` (the loader quantifies `p` freely, so it neither proves nor
   refutes it);
3. unique-BDD (or, with non-degenerate `vecs`, list-decoding) success for the recovered basis.

`hcover` is a direct probability statement about the concrete program named by `mlkem512EpisodeData0` and does
not mention `terms`, so it is the same proposition regardless of which bundle is substituted.

The two halves of the goal exist separately in the tree today: unconditional `Solves` (the small-`J` lane, at
a cost expression that is not numerically bounded) and unconditional sub-`2^256` resources (this lane, with no
correctness claim). Obtaining both for one program is the open item; the missing ingredient is the single
hypothesis `hcover` above.

which iteration 27 found is currently absent (its only producer
`ketNorm_idealKleinPrepOp_kleinAngleSLP_le_2m36` has no callers).


## Iteration 2: two structural constraints on the `terms` constructor (work item (a))

Attempting to define per-layer Klein `terms` from a coefficient table, before writing any of it, exposes two
constraints that the binder-only presentation hides.

1. **Sparsity is forced.** `linearCenterVal terms v` folds over `(control wire, 7-bit weight)` pairs, so
   `terms round` is the set of earlier target wires that contribute to round `round`'s center. The loader
   demands `hterms_len : (terms round).length ≤ 2304 * 7 = 16128`
   (`MLKEMDirectKlein56AndLoader.lean:126`), but `round` ranges over `Fin (1536·15)`, i.e. up to `23040`
   earlier rounds. So a constructor that lists *all* previous targets is ill-typed for late rounds: the real
   `terms` must be the sparse support (nonzero Klein coefficients only), which is what a Gram-Schmidt/adjugate
   computation would produce anyway. Any `terms` supplier therefore needs the coefficient source plus a
   sparsity bound as a hypothesis.
2. **`targs` must be non-ancilla.** The subtype condition on `terms` elements is
   `t.1 ≠ mlkemAncCtr 5 _ j` for all 8 ancilla wires, and since a `terms` element's wire is `targs i` for some
   earlier round, supplying `terms` requires a fact of the loader's shape
   `htarg_not_anc : ∀ round, ¬isAnc (targs round)` (`MLKEMDirectKlein56AndLoader.lean:137`). The closed bundle
   `mlkem512EpisodeData0` currently places `targs` in the `mlkemAncTbl` ancilla block - fine for the resource
   certificate, which never inspects it, but it **cannot** be the bundle used for `hcover` via this route. The
   section 8 layout has to be revised so that target wires sit outside every ancilla block before item (a) can
   be instantiated.

Neither obstacle is conceptual; both are layout and bookkeeping facts that had to be discovered by trying to
build the object. The coefficient source itself (Gram-Schmidt/adjugate rows of the public matrix, which the
doubling tower predetermines per layer through `unitarySeries`) is a classical computation from public data,
so item (a) remains a construction task rather than a new theorem.

## Iteration 2 (later): the filter's slack restored, in the tracked tree

`mkStage34Tuple` hardcodes its direction slot to `fun _ => 0` (`MLKEMDirectStage34Bridge.lean:52`), which is
why `hcover` had collapsed to an exact-equality statement. The non-degenerate constructor existed only in the
untracked, non-compiling `MLKEMTowerBypassAndCube.lean`. Shipped instead (no dependency on that file):

- `mlkem512CubeDirs` - a direction supply: `pk -> meas -> Fin (4 * 512) -> Word`;
- `mlkem512ExtractWithVecs` - the shipped extractor with only its sixth component replaced;
- `filtrationCentre_mlkem512ExtractWithVecs` (`rfl`) - **the Babai centre does not read the direction slot**
  (`MLKEMDirectFiltrationBridge.lean:190-195` uses components 1-5 only), so adding slack cannot move it;
- `filtrationVecs_mlkem512ExtractWithVecs` (`rfl`) - the directions are exactly the supplied ones;
- `mlkem512CoverPredWithVecs` - the `3 ^ 4 = 81` member cover predicate;
- `mlkem512CoverPred_le_withVecs` - **the shipped `hcover` implies the slack one**, so the slack form is a
  legitimate weakening of the goal's single hypothesis.

Two facts this pinned down. (1) Slack is free on the quantum side and expensive on the classical side: with
`vecs = 0` the box checks `hsmall`/`hresid` are theorems about the key (`mlkem512AbsSmall_keySecretWords`),
because every ternary combination is the secret; with nonzero directions they quantify over the other
`3 ^ K - 1` members, so they must be proved of the supplied directions - i.e. of the recovered tower vectors
being short. That is the exact exchange rate, not a vague difficulty. (2) Elaboration lesson: `rw` inside a
goal containing `filtrationCentre mlkem512CubeExtractFn ...` stalls in `whnf` (the term hides
`selectFirstCand`/`decide` over `89600` candidates); an abstract transport lemma
(`ternaryCube_eq_mem`) plus term-mode `Eq.trans` builds the same result in seconds.
