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
| **Exponent Reduction** | Eliminate `ShareCommon`/`HashMap` (`treeDepth` bound on `textSize`) and reduce `smallJKeyFinderExponent ≤ C` linearly (no `2^D` materialization) to three structural bounds `(D, A₁, A₂)` on `smallJKeyFinderData.1` | `MLKEMTextSizeBound.lean`, `MLKEMSmallJBound.lean` | **Proved** (`textSize_le_of_depth_le`, `timeCoef_250_1_size_le`, `smallJKeyFinderExponent_le_of_bounds`) |
| **DAG Bounder Infrastructure** | Fuel-based `rfl`-reducible `QL.Pol` mirrors, O(1)-AST congruence lemmas, memoized `MetaM` DAG evaluator (`whnfDefeq`), and sound `Factor`/`Monomial`/`Tier`/`Pol` bound library | `MLKEMSmallJPolFuel.lean`, `MLKEMSmallJPolLemmas.lean`, `MLKEMSmallJDAGEval.lean`, `MLKEMSmallJPolBound.lean` | **Proved** (0 `sorry`, standard axioms only); exact `512` `p_time` benchmark verified (`bits = 627, deg = 36`), per-coordinate `MonoSummary` precision gate passes (`512/768/1024` in ~`110ms`, `L1`–`L4.2.1` in `1.1s`) |
| **Final Assembly** | Kernel-verified concrete decimal `Uses` literals in `Minimal.MLKEMLike.keyRecovery` for ML-KEM-512 / 768 / 1024 | `proof/QL/Named/MLKEMSmallJ.lean`, `Solution/MLKEMConcrete.lean` | **In progress** — *Proved*: `Solution/MLKEMConcrete.lean` passes `comparator` + `nanoda` with closed `J = 5 / 5 / 11` program `smallJKeyFinder` and symbolic `#named` exponent `smallJKeyFinderExponent`. *Not done*: complete per-coordinate `MonoSummary` op transfer lemmas, finish DAG bounding across `L4.2.2` (`fits`) and `QL.Enc.enc` leaves (`treeDepth ≤ D`), plug `(D, A₁, A₂)` into `smallJKeyFinderExponent_le_of_bounds`, and wire concrete decimal `Uses` literals into `Solution/MLKEMConcrete.lean` |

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
decimal certificate only needs one kernel-proved inequality
`smallJKeyFinderExponent ≤ E` for a concrete decimal `E`; the `Uses` fields are then the
closed powers `2 ^ (E * 64)`.

| # | artifact | role | status |
|---|---|---|---|
| 1 | `PaperDefs/P01/MLKEMConcrete.lean`, `Challenge/MLKEMConcrete.lean` | specification (`Uses` + `SolvesAllInstancesButFraction 2^(-256/2^6)`) | DONE |
| 2 | `proof/QL/Named/MLKEMSmallJ.lean` | closed named program `smallJKeyFinder`, `smallJKeyFinderExponent = data.2` | DONE (`#named`, comparator, nanoda) |
| 3 | `Solution/MLKEMConcrete.lean` | all three parameter sets, **symbolic** literals | DONE (verified) — decimal literals OPEN |
| 4 | `MLKEMSmallJBound.lean :: smallJKeyFinderExponent_le_of_bounds` | gate lemma `exponent ≤ f(D, A₁, A₂)` | lemma DONE, **arguments undischarged** |
| 5 | `MLKEMTextSizeBound.lean` | `textSize ≤ f(D)`, `timeCoef` log bound (feeds #4) | DONE |
| 6 | `MLKEMSmallJPolBound.lean` | scalar `PolSummary/TierLe/PolLe`, factor-bit lemmas, `flat_bits_le/flat_deg_le` | DONE |
| 7 | `SmallJ/Caps.lean` → `Tier.lean` → `Pol.lean` → `Power.lean` → `Subst.lean` (split of `MLKEMSmallJPolOps.lean`, now a re-export façade) | caps `putStep/putIter/passCap/joinCap/mulCap`; `MTierLe` + cede/add/max/mul/pow/shift; `mpol_put/foldr/pass/join/sum/pair`; `PolLe.of_add/of_max/of_mul/of_pow/of_min/of_one/of_map/of_ite/of_shift` | DONE (`lake build` green, 0 sorry, standard axioms) |
| 7c | `SmallJ/Summary.lean` | **side-condition-free façade**: `safe/join/SummaryLE/PolLe.mono_le` + one cap function and one transfer lemma per operation (`addCap/maxCap/mulCapS/powCap/powerCap/lgCap/oneCap/iteCap/minCap/shiftCap`), so a consumer threads one `PolSummary` and passes no `4 ≤ b` / `1 ≤ n` hypotheses | DONE (verified) |
| 7d | `SmallJ/Power.lean`, `SmallJ/Subst.lean`, extended `SmallJ/Summary.lean` | `Tier.parts`/`Tier.powers` linearity, `mem_powers_length_le`, `mtier_power_le`, `PolLe.of_power`, `PolLe.of_lg` and the side-condition-free `powerCap`/`lgCap`; substitution layer: `SubstLe`/`RecallLe` (what σ and its thunk table supply), `maxPower` with `tierPowerBits_mono`/`tierPowerDeg_mono`, and `prodCap` — the `mulCapS` iterate with `PolLe.of_prod`/`of_prod_le` (plus `mulCap_mono` in `Caps.lean`) | `power`/`lg` **DONE** (0 sorry, standard axioms, 5 s elaborate); **IN PROGRESS ~60%** — `substMon` (a degree-`0` factor is `Pol.one 1 []`, whose width cap needs `1 ≤ s.width`), then `largest`, then `subst` |
| 7b | `MLKEMSmallJPolChainTest.lean` | end-to-end check, both routes: squared-summary lemmas, and three façade calls with no side conditions ⇒ concrete 104-digit decimal bound on `Tier.bits (Pol.flat …)` | DONE (verified) |
| 8 | `MLKEMSmallJDAGEval.lean`, `MLKEMSmallJPolLemmas.lean`, `MLKEMSmallJPolFuel.lean` | `prove_nat_eq`, transport lemmas, fuel mirror (exact 512 `p_time`: bits 627, deg 36) | DONE |
| 9 | `prove_pol_le` (bound-emitting DAG evaluator) | walks the `data.1.a.1` / `data.1.a.2` spine threading ONE `PolSummary`, calling only the stage-7c ops, then `PolLe.flat_bits_le/flat_deg_le`; unresolved `Pol.isOne` conditions become `PolLe.of_ite'` joins | NOT STARTED (next major build); blocked only on stage 7d |
| 10 | `MLKEMSmallJDepthBound.lean` | `treeDepth (hosted data.1.code) ≤ D` | IN PROGRESS ~82%: the module **builds** and the two structural defects that made it die are fixed. (a) *Selector peeling*: `peelNamedProj?` uses `getProjectionFnInfo?` + `projectCore?` to strip `QL.Machine.Source.code` / `Prod.fst` **before** delta-unfolding, exposing only the receiver, so no `structure.casesOn` redex is ever created and the node is returned untouched; class projections are skipped, which keeps `Enc.enc` available to the encoder rule. Delta is now limited to explicitly named administrative wrappers (`.xdata`/`.xcore`/`keep`/`memo`/`remember`) — "a definition whose value is a bare constant" also admits `QL.enc`, `OfNat.ofNat`, `instOfNatNat` and hangs the walk. (b) *Cost control*: `Meta.reduce` at `.all` transparency is deleted; numerals are evaluated only inside a recognized closed-arithmetic grammar (literals ≤ 10¹², `Nat.pow` ≤ 2²⁰/2¹²), because "mentions no program-data name" is not a cost bound. Encoder leaves are priced by bit width, not value (`depth_enc_nat_le_budget : n.size + 1 ≤ B → treeDepth (QL.enc n) ≤ B`, so `enc 2^1000 ≤ 1002`). Runtime exceptions (recursion depth / heartbeats) are caught with `tryCatchRuntimeEx` and attributed to the last node entered; unresolved widths and unanalysed subtrees become **shared synthetic obligations** (`mkFreshExprSyntheticOpaqueMVar` per distinct type, `replaceMainGoal`), never admits. OPEN: the root walk has not yet completed (so `D` is unmeasured), the encoder widths are Pol-derived so `D` stays conditional on `A₁, A₂` (edge #9 → #10), and `closedNat` is not reached on the `enc 256` path |
| 11 | `MLKEMSmallJConcreteExp.lean` | instantiate #4, `norm_num` the RHS → decimal `E`, rewrite `Uses`/`Solves` along `exponent ≤ E` | NOT STARTED |
| 10b | `scratch/` (parked, outside the build) | `MLKEMSmallJJoin` per-coordinate tightening; `DepthProbe` instantiation experiments | PARKED — moved out of `proof/` so `lake build` stays green |
| 12 | final gate | `lake build Solution.MLKEMConcrete`, `comparator comparator-mlkem-concrete.json`, `nanoda`, `#print axioms`, commit + push `mathology` | PARTLY DONE: full `lake build` green (9398 jobs) and the comparator PASSed on this statement set; local work through `e8e8eff` is pushed as `3d6058d`. Decimal `E` still OPEN |
| — | `MLKEMSmallJMono/MSum/Join.lean` | per-coordinate (`MonoVecLe`) tightening | committed DONE (Mono/MSum); Join PARKED ~40% — **not required** since scalar caps already yield writable decimals |

### Module layout (after the `SmallJ` refactor)

```
MLKEMSmallJPolBound.lean          factor/MonoLe/TierLe/PolLe + flat_bits_le / flat_deg_le
        └── SmallJ/Caps.lean      pure-ℕ caps: putStep, putIter, passCap, joinCap, mulCap (+ mulCap_mono)
              └── SmallJ/Tier.lean   MTierLe and per-tier transfers (cede/add/max/mul/pow/shift)
                    └── SmallJ/Pol.lean  Pol.put/pass/join/sum/pair + squared-summary of_*
                          ├── SmallJ/Power.lean   Tier.parts/powers, mtier_power_le, of_power, of_lg
                          ├── SmallJ/Subst.lean   SubstLe/RecallLe, maxPower, prodCap, of_prod_le
                          │     (both re-exported by the MLKEMSmallJPolOps.lean façade)
                          └── SmallJ/Summary.lean  cap functions on whole PolSummary, NO side conditions
                                └── prove_pol_le (stage 9)  one fold over the DAG  →  A₁, A₂
                                      └── MLKEMSmallJConcreteExp.lean (stage 11)  →  decimal E
```

`MLKEMSmallJPolOps.lean` is kept as a 20-line re-export module so that already-verified
consumers (`MLKEMSmallJConcreteExp.lean`, `MLKEMSmallJPolChainTest.lean`) are unchanged by the
split.  The reason for the split is composability: the lower layers carry the invariant
`bits = count ≥ 4`, `tiers ≥ 1` as explicit hypotheses (`hb`, `hn`), which is cheap to prove once
but hopeless to thread through a 5,000-node fold.  `SmallJ/Summary.lean` absorbs that invariant
into the cap functions (`safe`, `join`, `sBits`, `sTiers`), so every transfer lemma at the top is
`PolLe P s → PolLe Q t → PolLe (P ⊕ Q) (opCap s t)` with nothing else to discharge.  The
chain test demonstrates the difference: the same expression is bounded in one line through the
façade, with no side conditions, and both routes give the same shape of decimal conclusion.

Critical path now: **9 → 11 → 12**, with **10** in parallel (7 is closed).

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
