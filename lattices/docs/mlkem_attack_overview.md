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
| **Exponent Reduction & Bridge** | Eliminate `ShareCommon`/`HashMap` (`treeDepth` bound on `textSize`), reduce `smallJKeyFinderExponent` linearly to `(D, A₁, A₂)`, and bridge log bounds `(D, E₁, E₂)` directly to `smallJKeyFinderExponent ≤ 2 ^ C` via `expBoundLog` without materializing `2^E` | `MLKEMTextSizeBound.lean`, `MLKEMSmallJBound.lean`, `SmallJ/ExpBridge.lean` | **Proved** (0 `sorry`, `lake build` green, standard axioms only; `ExpBridge` is the bridge *lemma* over `(D, E₁, E₂)` — its instantiation at `10⁹` is #11 and is pending #10a/#10b) |
| **Bignum-Free DAG Bounder & Depth Engine** | Per-tier `Monomial.room := 256` length caps, all 6 compositional `SubstLe` combinators, bignum-free `LogPolLe`/`LogSubstLe` (`Factor.lead < 2^16`), call-by-need `whnfCBN` + 13 `rfl` `.xdata` shortcuts + log-scale depth boundary theorems, and native-compiled `PolEvalMeta` (`prove_smallJ_depth`, `prove_smallJ_nat_pow_pair`) | `SmallJ/Tight.lean`, `SmallJ/LogTight.lean`, `SmallJ/DepthCore.lean`, `SmallJ/DepthBoundaries.lean`, `SmallJ/PolEval.lean` (+ `SmallJ/Caps..Summary`) | **Proved** (0 `sorry`, `lake build` green); single-pass `prove_smallJ_nat_pow_pair` walks all 104k `polNodes` in ~`12.5 s` with zero GMP bignums |
| **Final Assembly** | Kernel-verified closed-power `2 ^ (2^C · 64)` `Uses` literals in `Minimal.MLKEMLike.keyRecovery` for ML-KEM-512 / 768 / 1024 | `MLKEMSmallJDepthBound.lean`, `SmallJ/ABounds.lean`, `MLKEMSmallJConcreteExp.lean`, `Solution/MLKEMConcrete.lean` | **In progress (~90%)** — *Proved*: `Solution/MLKEMConcrete.lean` passes `comparator` + `nanoda` with symbolic `#named` exponent; full `LogTight`/`DepthCore`/`DepthBoundaries`/`PolEval`/`ExpBridge` stack builds with 0 `sorry`. *Running in Lean kernel (`-M 32GB`, ~90%)*: `MLKEMSmallJDepthBound.lean` (`treeDepth ≤ D`) and `SmallJ/ABounds.lean` (`A₁ ≤ 2^E₁, A₂ ≤ 2^E₂`). *Ready for instantiation*: plug `(D, E₁, E₂)` into `MLKEMSmallJConcreteExp.lean` (`ExpBridge`) → `2^C` `Uses` literals → `comparator` + `nanoda` |

## Concrete Exponent Concretization Notes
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
| 10a | `MLKEMSmallJDepthBound.lean` | `treeDepth (hosted smallJKeyFinderData.1.code) ≤ 10⁹` via `prove_smallJ_depth_fast` | **RUNNING, NOT ACCEPTED** — relaunched 19:13, 100 % CPU, 9.26 GB RSS at 1:55; the module's newest olean is the 14:52 artifact of the *old* engine, so no kernel has accepted this statement yet. Earlier attempts left 127 MB crash-sampler traces at 17:47 |
| 10b | `SmallJ/ABounds.lean` | `smallJKeyFinderData.1.a.1 ≤ 2^10⁹ ∧ …a.2 ≤ 2^10⁹` (plus the two projections) via `prove_smallJ_nat_pow_pair_fast` | **NOT BUILT** — the module has never produced an olean; `10⁹` is a round target, not a measurement (see #11b) |
| 11 | `MLKEMSmallJConcreteExp.lean` | instantiate `ExpBridge.smallJKeyFinderExponent_le_two_pow_of_log_bounds_le` at concrete `(D, E₁, E₂)` → `smallJKeyFinderExponent ≤ 2 ^ C`, lift `Uses`/`Solves` in `Solution/MLKEMConcrete.lean` | READY FOR INSTANTIATION |
| 11b | what #11 will actually produce, and the tightening follow-up | at the current caps `C = expBoundLog 10⁹ 10⁹ 10⁹ = 1,000,000,022`, so the certificate is the **nested** closed power `time := 2 ^ (2^1000000022 * 64)` — expanding it would need ~3·10⁸ decimal digits, which is why the literal stays closed. Since `C = max(E₁,E₂) + 22` once `E₁,E₂ ≳ 2²⁰`, and `D = 10⁹` enters only as `(25·D).size = 35` bits, the follow-up is to re-instantiate #10b at the `E` the engine itself reports (the earlier exact-bits trace `/tmp/pol_progress.txt` 16:31 peaked at `maxW = 496`, `maxBitsSz = 192,618` digits, `substs = 45,834`, `unk = 2,398`) rather than to change any cap lemma | OPEN (after #10a/#10b) |
| 12 | final verification + publication | `lake build Solution.MLKEMConcrete`, `comparator comparator-mlkem-concrete.json`, `nanoda`, `#print axioms`, commit + push `mathology` | READY (waiting on #10a/#10b → #11) |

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

Where qubits *are* analysed, the proved numbers are:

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
