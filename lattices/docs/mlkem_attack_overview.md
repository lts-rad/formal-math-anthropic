# Offline Unitary Key-Recovery Attack on ML-KEM-512 / 768 / 1024 (`n = 256, q = 3329`)

![ML-KEM Attack Pipeline Diagram](./mlkem_attack_diagram.svg)

*(High-resolution PNG version: [`docs/mlkem_attack_diagram.png`](./mlkem_attack_diagram.png))*

## Attack Summary

- **Model**: Purely offline, standard unitary quantum computation (`{H, T, X, CNOT, CCX}` + classical `Crypto.Lang`), `queries := 0`, zero persistent qubits between episodes.
- **Target**: Recover the ML-KEM secret key `s` with probability `≥ 2/3` on at least `15/16` of keys for all three NIST FIPS 203 parameter sets at literal `n = 256, q = 3329`:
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
| **Stage 4** | Classical small-`J` filtration decode, Gram-Schmidt, Babai rounding, `3^K` enumeration, joint good-key fraction | `MLKEMDirectFiltration.lean`, `MLKEMDirectStage34Bridge.lean`, `MLKEMDirectFullSolverMain.lean`, `MLKEM3329SmallJ.lean`, `MLKEMDirectGoodKeys.lean` | **Proved** (`mlkem{512,768,1024}_forAllButFraction_decodable_and_unique` on `≥ 15/16` of keys) |
| **Exponent Reduction** | Eliminate `ShareCommon`/`HashMap` (`treeDepth` bound on `textSize`) and reduce `smallJKeyFinderExponent ≤ C` linearly (no `2^D` materialization) to three structural bounds `(D, A₁, A₂)` on `smallJKeyFinderData.1` | `MLKEMTextSizeBound.lean`, `MLKEMSmallJBound.lean` | **Proved** (`textSize_le_of_depth_le`, `timeCoef_250_1_size_le`, `smallJKeyFinderExponent_le_of_bounds`) |
| **Final Assembly** | Kernel-verified concrete decimal `Uses` literals in `Minimal.MLKEMLike.keyRecovery` for ML-KEM-512 / 768 / 1024 | `proof/QL/Named/MLKEMSmallJ.lean`, `Solution/MLKEMConcrete.lean` | **In progress** — *Proved*: `Solution/MLKEMConcrete.lean` passes `comparator` + `nanoda` with closed `J = 5 / 5 / 11` program `smallJKeyFinder` and symbolic `#named` exponent `smallJKeyFinderExponent`. *Not done*: discharge `(D, A₁, A₂)` via memoized `.xdata` DAG kernel proof, plug into `smallJKeyFinderExponent_le_of_bounds`, and wire concrete decimal `Uses` literals into `Solution/MLKEMConcrete.lean` |

## Regenerating the PNG from the SVG

```bash
rsvg-convert -z 2 -o docs/mlkem_attack_diagram.png docs/mlkem_attack_diagram.svg
```
