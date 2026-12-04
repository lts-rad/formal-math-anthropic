/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectMainAssembly
public import QL.MLKEMn256.MLKEMCheckCandExec
public import PaperDefs.P01.MLKEMConcrete
import QL.MLKEMn256.MLKEMFilterVerify
import QL.Tactic.Kernel.Le

/-!
# Top-Down End-to-End Integration Target for `Solution/MLKEMConcrete.lean`

Directly connects the concrete `J = 5 / 5 / 11` decodability + uniqueness fraction on
`Minimal.MLKEMLike.KeyCoins p 256 3329` and any closed episodic `Crypto.Lang.Main` solver `M`
to `QL.MLKEMConcrete.ResourceBoundedMLKEMKeyRecovery` (`PaperDefs/P01/MLKEMConcrete.lean`)
with a **concrete literal `T : ℕ`**.

1. **`mlkem_resourceBounded_concrete_of_main`**: lifts any episodic `Crypto.Lang.Main` solver `M`
   with `M.code.overhead + (Prog.wt 256 + Prog.wt p.rank) + M.cost ≤ T` and `Comp.val ≥ 2/3`
   on every `J = 5 / 5 / 11`-decodable key directly to:
   - `program.Uses ... { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome`
   - `program.SolvesAllInstancesButFraction ... (time := T) (fraction := 2^(-256/64))`
   - `QL.MLKEMConcrete.ResourceBoundedMLKEMKeyRecovery p` (with concrete literal `T`!).
2. **`mlkem512_concrete_of_body_val`**, **`mlkem768_concrete_of_body_val`**,
   **`mlkem1024_concrete_of_body_val`**: exact top-down targets for ML-KEM-512, ML-KEM-768,
   and ML-KEM-1024 plugging straight into `Solution/MLKEMConcrete.lean`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL.Minimal QL.Minimal.MLKEMLike QL.MLWE QL.KEM

/-- **ML-KEM-512 Top-Down Target for `Solution/MLKEMConcrete.lean`**:
Any closed episodic `Crypto.Lang.Main` program `M` with literal cost `≤ T` and `Comp.val ≥ 2/3`
on every `J = 5`-decodable ML-KEM-512 key (`γ₀ = 1.345, R = 1785`) yields a closed
`Minimal.QuantumProgram` satisfying `QL.MLKEMConcrete.ConcreteMLKEM512` with literal runtime `≤ T`. -/
theorem mlkem512_concrete_of_body_val (D T : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 2))
    (hepisodic : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace D es)
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt 2) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hval : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) →
      2 / 3 ≤ Comp.val
        ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (M.body.den (M.layout.readR (memOf key.publicKey)) (M.layout.readW (memOf key.publicKey))) []).map
          fun res =>
            if Minimal.read 256
                (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).outLen
                  (M.result.get (M.layout.readR (memOf key.publicKey)) res.1 res.1)) = key.s
            then (1 : ℝ) else 0)
        (Ket.zero 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329)
        (told := [256, 2]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem512_resourceBounded_of_decodable_den D T M hepisodic hT fun key hdec =>
    mlkem_problem_prob_ge_two_thirds_of_body_val ⟨2, 3, 2, 10, 4⟩ M key (hval key hdec)

/-- **ML-KEM-768 Top-Down Target for `Solution/MLKEMConcrete.lean`**:
Any closed episodic `Crypto.Lang.Main` program `M` with literal cost `≤ T` and `Comp.val ≥ 2/3`
on every `J = 5`-decodable ML-KEM-768 key (`γ₀ = 1.311, R = 1775`) yields a closed
`Minimal.QuantumProgram` satisfying `QL.MLKEMConcrete.ConcreteMLKEM768` with literal runtime `≤ T`. -/
theorem mlkem768_concrete_of_body_val (D T : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 3))
    (hepisodic : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace D es)
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt 3) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hval : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e) →
      2 / 3 ≤ Comp.val
        ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (M.body.den (M.layout.readR (memOf key.publicKey)) (M.layout.readW (memOf key.publicKey))) []).map
          fun res =>
            if Minimal.read 256
                (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329).outLen
                  (M.result.get (M.layout.readR (memOf key.publicKey)) res.1 res.1)) = key.s
            then (1 : ℝ) else 0)
        (Ket.zero 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 3]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨3, 2, 2, 10, 4⟩ 256 3329)
        (told := [256, 3]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem768_resourceBounded_of_decodable_den D T M hepisodic hT fun key hdec =>
    mlkem_problem_prob_ge_two_thirds_of_body_val ⟨3, 2, 2, 10, 4⟩ M key (hval key hdec)

/-- **ML-KEM-1024 Top-Down Target for `Solution/MLKEMConcrete.lean`**:
Any closed episodic `Crypto.Lang.Main` program `M` with literal cost `≤ T` and `Comp.val ≥ 2/3`
on every `J = 11`-decodable ML-KEM-1024 key (`γ₀ = 1.170, R = 2215`) yields a closed
`Minimal.QuantumProgram` satisfying `QL.MLKEMConcrete.ConcreteMLKEM1024` with literal runtime `≤ T`. -/
theorem mlkem1024_concrete_of_body_val (D T : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 4))
    (hepisodic : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace D es)
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt 4) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hval : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329,
      MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e) →
      2 / 3 ≤ Comp.val
        ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          (M.body.den (M.layout.readR (memOf key.publicKey)) (M.layout.readW (memOf key.publicKey))) []).map
          fun res =>
            if Minimal.read 256
                (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329).outLen
                  (M.result.get (M.layout.readR (memOf key.publicKey)) res.1 res.1)) = key.s
            then (1 : ℝ) else 0)
        (Ket.zero 0)) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329).ar.withCoin [256, 4]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨4, 2, 2, 11, 5⟩ 256 3329)
        (told := [256, 4]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) :=
  mlkem1024_resourceBounded_of_decodable_den D T M hepisodic hT fun key hdec =>
    mlkem_problem_prob_ge_two_thirds_of_body_val ⟨4, 2, 2, 11, 5⟩ M key (hval key hdec)

/-! ## Stage 3: Executable Candidate-List Selector (`mlkemSelectValidCandProc`) -/

/-- Executable `Crypto.Lang` procedure over `Arity.empty.withCoin.qsig` scanning `L` candidate
secret vectors (`L = 81` for ML-KEM-512/768, `L = 59,049` for ML-KEM-1024), verifying each
candidate with `mlkemCheckCandQProc d R`, and storing the first passing candidate into `best`. -/
@[expose] proc mlkemSelectValidCandProc (d L R : ℕ)
    (in A_mat : vec (d * (d * 256)))
    (in t_vec : vec (d * 256))
    (in cands : vec (L * (d * 256)))
    (var best : vec (d * 256))
    using Arity.empty.withCoin.qsig :=
  var ok : vec 1
  var found : vec 1
  found[0] := 0
  for cand in chunk L (d * 256) cands do
    if found[0] = 0 then
      mlkemCheckCandQProc d R A_mat t_vec cand ok
      if ok[0] = 1 then
        for i in range (d * 256) do
          best[i] := cand[i]
        found[0] := 1

/-- Closed `Crypto.Lang.Main` benchmarking the complete Stage 3 candidate-list selector
(`mlkemSelectValidCandProc`) at literal ML-KEM-512/768/1024 parameters. -/
@[expose] proc mlkemSelectValidCandBody (d L R : ℕ)
    (in A_mat : vec (d * (d * 256)))
    (in t_vec : vec (d * 256))
    (in cands : vec (L * (d * 256)))
    (var best : vec (d * 256))
    using Arity.empty.withCoin.qsig :=
  mlkemSelectValidCandProc d L R A_mat t_vec cands best

@[expose] def mlkemSelectValidCandMain (d L R : ℕ) :
    Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [] (d * 256) where
  layout := layout%
  body := mlkemSelectValidCandBody d L R
  result := place% (var best) => best

/-- **`kernel_le`-Verified Concrete `Crypto.Lang` Cost of Stage 3 (`mlkemSelectValidCandMain`)**:
- ML-KEM-512 (`d = 2, L = 81, R = 1785`): **`< 2^36`** elementary machine steps!
- ML-KEM-768 (`d = 3, L = 81, R = 1775`): **`< 2^37`** elementary machine steps!
- ML-KEM-1024 (`d = 4, L = 59049, R = 2215`): **`< 2^47`** elementary machine steps! -/
theorem mlkemSelectValidCand_cost_bounds :
    (mlkemSelectValidCandMain 2 81 1785).code.overhead +
      (mlkemSelectValidCandMain 2 81 1785).cost Arity.empty.withCoin.prices < 2 ^ 36 ∧
    (mlkemSelectValidCandMain 3 81 1775).code.overhead +
      (mlkemSelectValidCandMain 3 81 1775).cost Arity.empty.withCoin.prices < 2 ^ 37 ∧
    (mlkemSelectValidCandMain 4 59049 2215).code.overhead +
      (mlkemSelectValidCandMain 4 59049 2215).cost Arity.empty.withCoin.prices < 2 ^ 47 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (mlkemSelectValidCandMain 2 81 1785).code.overhead ≤ 2 ^ 25 := by kernel_le
    have h2 : (mlkemSelectValidCandMain 2 81 1785).cost Arity.empty.withCoin.prices ≤ 2 ^ 35 := by kernel_le
    omega
  · have h1 : (mlkemSelectValidCandMain 3 81 1775).code.overhead ≤ 2 ^ 25 := by kernel_le
    have h2 : (mlkemSelectValidCandMain 3 81 1775).cost Arity.empty.withCoin.prices ≤ 2 ^ 36 := by kernel_le
    omega
  · have h1 : (mlkemSelectValidCandMain 4 59049 2215).code.overhead ≤ 2 ^ 25 := by kernel_le
    have h2 : (mlkemSelectValidCandMain 4 59049 2215).cost Arity.empty.withCoin.prices ≤ 2 ^ 46 := by kernel_le
    omega

/-! ## Stage 1 + Stage 3 + Stage 4 Unified Classical I/O + Filter + Encode (`Arity.empty.withCoin.qsig`) -/

/-- Stage 1 parser over `Arity.empty.withCoin.qsig`: extracts word `0` of every `256`-word
coefficient block of `A` and `t` from `Minimal.MLKEMLike.KeyCoins.publicKey`. -/
@[expose] proc mlkemParsePubKeyQProc (d : ℕ) (_hd : 1 ≤ d)
    (in pk : vec (mlkemFullPubKeyWords d))
    (var A_out : vec (d * (d * 256)))
    (var t_out : vec (d * 256))
    using Arity.empty.withCoin.qsig :=
  for aBlock in chunk (d * (d * 256)) 256 pk[256 ..+ d * (d * 256) * 256], aOut in A_out do
    aOut := aBlock[0]
  for tBlock in chunk (d * 256) 256 pk[256 + d * (d * 256) * 256 ..+ d * 256 * 256], tOut in t_out do
    tOut := tBlock[0]

/-- Exact denotational semantics of `mlkemParsePubKeyQProc`: extracts word `0` of every
`256`-word coefficient block of `A` (starting at word `256`) and every `256`-word coefficient
block of `t` (starting at word `256 + d * (d * 256) * 256`). -/
theorem den_mlkemParsePubKeyQProc (d : ℕ) (hd : 1 ≤ d)
    (pk : Fin (mlkemFullPubKeyWords d) → Crypto.Word)
    (A_out : Fin (d * (d * 256)) → Crypto.Word) (t_out : Fin (d * 256) → Crypto.Word) :
    ⟦mlkemParsePubKeyQProc d hd⟧ { pk } { A_out, t_out } =
      .done {
        A_out := fun i => pk ⟨256 + 256 * i.1, by
          have hi := i.2; unfold mlkemFullPubKeyWords; nlinarith⟩
        t_out := fun i => pk ⟨256 + d * (d * 256) * 256 + 256 * i.1, by
          have hi := i.2; unfold mlkemFullPubKeyWords; nlinarith⟩ } := by
  run_proc [mlkemParsePubKeyQProc]
  congr 1
  simp [Crypto.Lang.slice, finProdFinEquiv]

/-- Stage 4 encoder over `Arity.empty.withCoin.qsig`: sign-extends each 64-bit secret coefficient
in `[-3, 3]` to `256` words so `Minimal.read 256` recovers `key.s` identically. -/
@[expose] proc mlkemEncodeSecretQProc (d : ℕ) (_hd : 1 ≤ d)
    (in cand : vec (d * 256))
    (var out : vec (mlkemFullSecretWords d))
    using Arity.empty.withCoin.qsig :=
  for c in cand, blk in chunk (d * 256) 256 out do
    blk[0] := c
    var signExt : vec 1
    if c < 4 then
      signExt[0] := 0
    else
      signExt[0] := 0 - 1
    for x in blk[1 ..+ 255] do
      x := signExt[0]

/-- Exact semantics of `mlkemEncodeSecretQProc`: matches `signExtend256Words cand` identically,
so `read_of_mlkemEncodeSecret` applies verbatim! -/
theorem den_mlkemEncodeSecretQProc (d : ℕ) (hd : 1 ≤ d)
    (cand : Fin (d * 256) → Crypto.Word) (out : Fin (mlkemFullSecretWords d) → Crypto.Word) :
    ⟦mlkemEncodeSecretQProc d hd⟧ { cand } { out } =
      .done { out := signExtend256Words cand } := by
  run_proc [mlkemEncodeSecretQProc]
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  funext k
  simp only [signExtend256Words, Crypto.Lang.Shape.Iso.chunk, Crypto.Lang.splice,
    finProdFinEquiv, Fin.divNat, Fin.modNat]
  by_cases h0 : k.1 % 256 = 0
  · by_cases hc : cand ⟨k.1 / 256, by have hk := k.2; unfold mlkemFullSecretWords at hk; omega⟩ < 4#64 <;>
      simp [h0, hc]
  · have hpos : 1 ≤ k.1 % 256 ∧ k.1 % 256 < 256 := ⟨by omega, Nat.mod_lt _ (by omega)⟩
    by_cases hc : cand ⟨k.1 / 256, by have hk := k.2; unfold mlkemFullSecretWords at hk; omega⟩ < 4#64
    · simp [h0, hpos, hc]
    · simp [h0, hpos, hc]; rfl

/-- Complete Stage 1 (`Parse`) + Stage 3 (`SelectValidCand`) + Stage 4 (`Encode`) body
parameterized by an arbitrary `L`-candidate input array `cands`. -/
@[expose] proc mlkemStage134Body (d L R : ℕ) (hd : 1 ≤ d)
    (in pk : vec (mlkemFullPubKeyWords d))
    (in cands : vec (L * (d * 256)))
    (var out : vec (mlkemFullSecretWords d))
    using Arity.empty.withCoin.qsig :=
  var A_mat : vec (d * (d * 256))
  var t_vec : vec (d * 256)
  var best : vec (d * 256)
  mlkemParsePubKeyQProc d hd pk A_mat t_vec
  mlkemSelectValidCandProc d L R A_mat t_vec cands best
  mlkemEncodeSecretQProc d hd best out

@[expose] def mlkemStage134Main (d L R : ℕ) (hd : 1 ≤ d) :
    Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [] (mlkemFullSecretWords d) where
  layout := layout%
  body := mlkemStage134Body d L R hd
  result := place% (var out) => out

/-- **`kernel_le`-Verified Concrete `Crypto.Lang` Cost of Full Stage 1 + Stage 3 + Stage 4**:
- ML-KEM-512 (`d = 2, L = 81, R = 1785`): **`< 2^36`** elementary machine steps!
- ML-KEM-768 (`d = 3, L = 81, R = 1775`): **`< 2^37`** elementary machine steps!
- ML-KEM-1024 (`d = 4, L = 59049, R = 2215`): **`< 2^47`** elementary machine steps! -/
theorem mlkemStage134_cost_bounds :
    (mlkemStage134Main 2 81 1785 (by decide)).code.overhead +
      (mlkemStage134Main 2 81 1785 (by decide)).cost Arity.empty.withCoin.prices < 2 ^ 36 ∧
    (mlkemStage134Main 3 81 1775 (by decide)).code.overhead +
      (mlkemStage134Main 3 81 1775 (by decide)).cost Arity.empty.withCoin.prices < 2 ^ 37 ∧
    (mlkemStage134Main 4 59049 2215 (by decide)).code.overhead +
      (mlkemStage134Main 4 59049 2215 (by decide)).cost Arity.empty.withCoin.prices < 2 ^ 47 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (mlkemStage134Main 2 81 1785 (by decide)).code.overhead ≤ 2 ^ 25 := by kernel_le
    have h2 : (mlkemStage134Main 2 81 1785 (by decide)).cost Arity.empty.withCoin.prices ≤ 2 ^ 35 := by kernel_le
    omega
  · have h1 : (mlkemStage134Main 3 81 1775 (by decide)).code.overhead ≤ 2 ^ 25 := by kernel_le
    have h2 : (mlkemStage134Main 3 81 1775 (by decide)).cost Arity.empty.withCoin.prices ≤ 2 ^ 36 := by kernel_le
    omega
  · have h1 : (mlkemStage134Main 4 59049 2215 (by decide)).code.overhead ≤ 2 ^ 25 := by kernel_le
    have h2 : (mlkemStage134Main 4 59049 2215 (by decide)).cost Arity.empty.withCoin.prices ≤ 2 ^ 46 := by kernel_le
    omega

/-! ## Exact Denotational Correctness of Stage 1 + Stage 3 + Stage 4 -/

/-- Exact word-level secret vector `ofInt64 key.s` (`Fin (d * 256) → Crypto.Word`). -/
@[expose] def keySecretWords {p : Minimal.MLKEMLike.ParameterSet}
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) : Fin (p.rank * 256) → Crypto.Word :=
  fun idx => BitVec.ofInt 64 (key.s (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)

/-- Exact round-trip: running `mlkemEncodeSecretQProc` on `keySecretWords key` produces `out`
whose `Minimal.read 256 (Crypto.bitsOfWords _ out)` equals `key.s` identically! -/
theorem read_of_mlkemEncodeSecretQProc_keyCoins {p : Minimal.MLKEMLike.ParameterSet}
    (hd : 1 ≤ p.rank) (hη : p.η₁ ≤ 3) (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (out : Fin (mlkemFullSecretWords p.rank) → Crypto.Word) :
    ∃ out' : Fin (mlkemFullSecretWords p.rank) → Crypto.Word,
      ⟦mlkemEncodeSecretQProc p.rank hd⟧ { cand := keySecretWords key } { out } =
        .done { out := out' } ∧
      Minimal.read 256
        (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery p 256 3329).outLen out') = key.s := by
  refine ⟨signExtend256Words (keySecretWords key), den_mlkemEncodeSecretQProc p.rank hd _ _, ?_⟩
  funext i j
  have hs := fun i' j' => (mlkem_keyCoins_s_e_bounds hη key i' j').1
  exact read_of_mlkemEncodeSecret key.s hs i j

/-- Exact public-key parsing on `key.publicKey`: `mlkemParsePubKeyQProc` extracts exact mod-`3329`
words of `key.A` and `key.t` from `memOf key.publicKey`. -/
theorem mlkemParsePubKeyQProc_on_keyCoins {p : Minimal.MLKEMLike.ParameterSet}
    (hd : 1 ≤ p.rank) (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (A_out : Fin (p.rank * (p.rank * 256)) → Crypto.Word)
    (t_out : Fin (p.rank * 256) → Crypto.Word) :
    let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word :=
      fun idx => (memOf key.publicKey) idx.1
    ∃ (A' : Fin (p.rank * (p.rank * 256)) → Crypto.Word)
      (t' : Fin (p.rank * 256) → Crypto.Word),
      ⟦mlkemParsePubKeyQProc p.rank hd⟧ { pk } { A_out, t_out } = .done { A_out := A', t_out := t' } ∧
      (∀ (idx : Fin (p.rank * (p.rank * 256))),
        let idx' : Fin (p.rank * p.rank * 256) := ⟨idx.1, by have := idx.2; nlinarith⟩
        A' idx = BitVec.ofInt 64 ((key.A idx'.divNat.divNat idx'.divNat.modNat idx'.modNat : ℕ) : ℤ)) ∧
      (∀ (idx : Fin (p.rank * 256)),
        t' idx = BitVec.ofInt 64 (key.t idx.divNat idx.modNat)) := by
  intro pk
  refine ⟨fun idx => pk ⟨256 + 256 * idx.1, by
      have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩,
    fun idx => pk ⟨256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1, by
      have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩,
    den_mlkemParsePubKeyQProc p.rank hd pk A_out t_out, ?_, ?_⟩
  · intro idx
    have hparse := mlkemParsePubKey_on_keyCoins hd key
    exact hparse.1 ⟨idx.1, by have := idx.2; nlinarith⟩
  · intro idx
    have hparse := mlkemParsePubKey_on_keyCoins hd key
    have heq_idx : 256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1 =
        256 + p.rank * p.rank * 256 * 256 + 256 * idx.1 := by ring
    calc pk ⟨256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1, _⟩
        = key.publicKey.getD (256 + p.rank * p.rank * 256 * 256 + 256 * idx.1) 0#64 := by
          dsimp only [pk, memOf]; rw [heq_idx]; rfl
      _ = BitVec.ofInt 64 (key.t idx.divNat idx.modNat) := hparse.2 idx

/-- Slice the `c`-th candidate (`Fin (d * 256) → Crypto.Word`) out of `cands : Fin (L * (d * 256)) → Crypto.Word`. -/
@[expose] def candChunk {d L : ℕ} (cands : Fin (L * (d * 256)) → Crypto.Word) (c : Fin L) :
    Fin (d * 256) → Crypto.Word :=
  fun i => cands (finProdFinEquiv (c, i))

/-- Pure specification of `mlkemSelectValidCandProc`: folds over `c = 0, ..., L - 1` and selects
the first candidate `candChunk cands c` for which `check` returns `true`. -/
@[expose] def selectFirstCand {d L : ℕ} (check : (Fin (d * 256) → Crypto.Word) → Bool)
    (cands : Fin (L * (d * 256)) → Crypto.Word) (initBest : Fin (d * 256) → Crypto.Word) :
    Bool × (Fin (d * 256) → Crypto.Word) :=
  Fin.foldl L (fun st c =>
    if st.1 then st
    else if check (candChunk cands c) then (true, candChunk cands c)
    else st) (false, initBest)

/-- If `c* : Fin L` is the unique (or first) candidate in `cands` passing `check`, then
`selectFirstCand check cands initBest = (true, candChunk cands c*)`. -/
theorem selectFirstCand_eq_of_first {d L : ℕ} (check : (Fin (d * 256) → Crypto.Word) → Bool)
    (cands : Fin (L * (d * 256)) → Crypto.Word) (initBest : Fin (d * 256) → Crypto.Word)
    (cStar : Fin L) (hpass : check (candChunk cands cStar) = true)
    (hfirst : ∀ c : Fin L, c.1 < cStar.1 → check (candChunk cands c) = false) :
    selectFirstCand check cands initBest = (true, candChunk cands cStar) := by
  unfold selectFirstCand
  suffices h : ∀ (k : ℕ) (hk : k ≤ L),
      Fin.foldl k (fun st (c : Fin k) =>
        let c' : Fin L := ⟨c.1, Nat.lt_of_lt_of_le c.2 hk⟩
        if st.1 then st
        else if check (candChunk cands c') then (true, candChunk cands c')
        else st) (false, initBest) =
      if k ≤ cStar.1 then (false, initBest) else (true, candChunk cands cStar) by
    have hL := h L le_rfl
    have hnot : ¬L ≤ cStar.1 := Nat.not_le.2 cStar.2
    simpa [hnot] using hL
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    have hle : k ≤ L := Nat.le_of_succ_le hk
    have ihk := ih hle
    have hfold_eq : Fin.foldl k (fun st (c : Fin k) =>
        if st.1 then st
        else if check (candChunk cands ⟨c.1, Nat.lt_of_lt_of_le c.2 hle⟩) then
          (true, candChunk cands ⟨c.1, Nat.lt_of_lt_of_le c.2 hle⟩)
        else st) (false, initBest) =
      Fin.foldl k (fun st (c : Fin k) =>
        if st.1 then st
        else if check (candChunk cands ⟨(Fin.castSucc c).1, Nat.lt_of_lt_of_le (Fin.castSucc c).2 hk⟩) then
          (true, candChunk cands ⟨(Fin.castSucc c).1, Nat.lt_of_lt_of_le (Fin.castSucc c).2 hk⟩)
        else st) (false, initBest) := rfl
    rw [← hfold_eq, ihk]
    by_cases hlt : k < cStar.1
    · have hk1 : k ≤ cStar.1 := Nat.le_of_lt hlt
      have hk2 : k + 1 ≤ cStar.1 := hlt
      have hf := hfirst ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ hlt
      simp [hk1, hk2, hf]
    · by_cases heq : k = cStar.1
      · have hk1 : k ≤ cStar.1 := le_of_eq heq
        have hk2 : ¬k + 1 ≤ cStar.1 := by omega
        have hfin : (⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ : Fin L) = cStar :=
          Fin.ext heq
        simp only [hk1, ↓reduceIte, hk2, Bool.false_eq_true, Fin.val_last]
        rw [hfin, hpass]
        rfl
      · have hk1 : ¬k ≤ cStar.1 := by omega
        have hk2 : ¬k + 1 ≤ cStar.1 := by omega
        simp [hk1, hk2]

/-- Exact denotational semantics of `mlkemSelectValidCandProc` given any deterministic
specification `check` of `mlkemCheckCandQProc d R`. -/
theorem den_mlkemSelectValidCandProc_of_check (d L R : ℕ)
    (A_mat : Fin (d * (d * 256)) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word)
    (cands : Fin (L * (d * 256)) → Crypto.Word)
    (best : Fin (d * 256) → Crypto.Word)
    (check : (Fin (d * 256) → Crypto.Word) → Bool)
    (hcheck : ∀ (i : Fin L) (ok : Fin 1 → Crypto.Word),
      ⟦mlkemCheckCandQProc d R⟧ { A_mat, t_vec, cand := candChunk cands i } { ok } =
        .done { ok := fun _ => if check (candChunk cands i) then 1#64 else 0#64 }) :
    ⟦mlkemSelectValidCandProc d L R⟧ { A_mat, t_vec, cands } { best } =
      .done { best := (selectFirstCand check cands best).2 } := by
  run_proc [mlkemSelectValidCandProc]
  have hchunk : ∀ (i : Fin L),
      (Shape.Iso.chunk L (d * 256) Shape.one).hom cands i = candChunk cands i := fun _ => rfl
  -- Replace each step of `Crypto.forM` by a pure deterministic state transition `.done (step i w')`.
  let step (i : Fin L)
      (w' : (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin (d * 256) → Crypto.Word) × Unit) :
      (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin (d * 256) → Crypto.Word) × Unit :=
    if w'.1 0 = 0 then
      if check (candChunk cands i) = true then
        (Function.update w'.1 0 1, fun _ => 1#64, candChunk cands i, ())
      else
        (w'.1, fun _ => 0#64, w'.2.2.1, ())
    else
      (w'.1, w'.2.1, w'.2.2.1, ())
  have hbody : ∀ (i : Fin L) w',
      ITree.map (fun x => (x.2.2.1, x.2.1, x.1, w'.2.2.2))
        (if w'.1 ⟨0, by decide⟩ = 0 then
          ITree.map
            (fun a =>
              if (a.1 ⟨0, by decide⟩ : Crypto.Word) ^^^ 1#64 = 0#64 then
                (fun i_1 => cands (finProdFinEquiv (i, i_1)), a.1, Function.update w'.1 ⟨0, by decide⟩ 1, ())
              else (w'.2.2.1, a.1, w'.1, ()))
            (⟦mlkemCheckCandQProc d R⟧ (A_mat, t_vec, (Shape.Iso.chunk L (d * 256) Shape.one).hom cands i, ())
              (w'.2.1, ()))
        else ITree.done (w'.2.2.1, w'.2.1, w'.1, ())) =
      ITree.done (step i w') := by
    intro i w'
    dsimp only [step]
    by_cases hw : w'.1 ⟨0, by decide⟩ = 0
    · have hw' : w'.1 0 = 0 := hw
      simp only [hw, hw', ↓reduceIte, hchunk, hcheck, ITree.map]
      by_cases hc : check (candChunk cands i) = true
      · simp only [hc, ↓reduceIte]
        have h11 : (1#64 : Crypto.Word) ^^^ 1#64 = 0#64 := by decide
        simp only [h11, ↓reduceIte]
        rfl
      · have hcf : check (candChunk cands i) = false := Bool.eq_false_iff.2 hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        have h01 : ¬((0#64 : Crypto.Word) ^^^ 1#64 = 0#64) := by decide
        simp only [h01, ↓reduceIte]
    · have hw' : ¬w'.1 0 = 0 := hw
      simp only [hw, hw', ↓reduceIte]
      rfl
  trans ITree.map (fun a => a.2.2)
    (Crypto.forM (fun (i : Fin L) w' => ITree.done (step i w'))
      (fun _ => 0, fun _ => 0, best, ()))
  · congr 1; congr 1; funext i w'; exact hbody i w'
  rw [Crypto.forM_done, ITree.map]
  -- Track the invariant relating the `Fin.foldl` state of `step` to `selectFirstCand`.
  have hinv : ∀ (k : ℕ) (hk : k ≤ L),
      let res := Fin.foldl k (fun a (i : Fin k) => step ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ a)
        (fun _ => 0, fun _ => 0, best, ())
      let spec := Fin.foldl k (fun st (i : Fin k) =>
        let c : Fin L := ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
        if st.1 then st
        else if check (candChunk cands c) then (true, candChunk cands c)
        else st) (false, best)
      (res.1 0 = if spec.1 then 1#64 else 0#64) ∧ res.2.2.1 = spec.2 := by
    intro k hk
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have hle : k ≤ L := Nat.le_of_succ_le hk
      obtain ⟨ih1, ih2⟩ := ih hle
      dsimp only
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      set res_k := Fin.foldl k (fun a (i : Fin k) => step ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ a)
        (fun _ => 0, fun _ => 0, best, ())
      set spec_k := Fin.foldl k (fun st (i : Fin k) =>
        if st.1 then st
        else if check (candChunk cands ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩) then
          (true, candChunk cands ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩)
        else st) (false, best)
      change (step ⟨k, hk⟩ res_k).1 0 =
          (if (if spec_k.1 then spec_k
            else if check (candChunk cands ⟨k, hk⟩) = true then (true, candChunk cands ⟨k, hk⟩)
            else spec_k).1 then 1#64 else 0#64) ∧
        (step ⟨k, hk⟩ res_k).2.2.1 =
          (if spec_k.1 then spec_k
            else if check (candChunk cands ⟨k, hk⟩) = true then (true, candChunk cands ⟨k, hk⟩)
            else spec_k).2
      dsimp only [step]
      cases hs : spec_k.1
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at ih1 ⊢
        rw [ih1]
        by_cases hc : check (candChunk cands ⟨k, hk⟩) = true
        · simp [hc]
        · simp [hc, hs, ih1, ih2]
      · simp only [hs, ↓reduceIte] at ih1 ⊢
        rw [ih1]
        have h10 : (1#64 : Crypto.Word) ≠ 0#64 := by decide
        simp [h10, ih1, ih2]
  have hL := (hinv L le_rfl).2
  exact congrArg (fun b => ITree.done (b, ())) hL

/-- **Complete End-to-End Denotational Correctness of Stage 1 + Stage 3 + Stage 4**:
For EVERY ML-KEM-512/768/1024 key `key : KeyCoins p 256 3329` (`1 ≤ p.rank`, `p.η₁ ≤ 3`) and
any `L`-candidate array `cands` whose first passing candidate under `mlkemCheckCandQProc` is
`keySecretWords key`, executing `mlkemStage134Body` on `memOf key.publicKey` and `cands`
deterministically produces `out'` with **`Minimal.read 256 (Crypto.bitsOfWords _ out') = key.s`**! -/
theorem den_mlkemStage134Body_of_check {p : Minimal.MLKEMLike.ParameterSet}
    (hd : 1 ≤ p.rank) (hη : p.η₁ ≤ 3) (L R : ℕ)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (cands : Fin (L * (p.rank * 256)) → Crypto.Word)
    (out : Fin (mlkemFullSecretWords p.rank) → Crypto.Word)
    (check : (Fin (p.rank * 256) → Crypto.Word) → Bool)
    (cStar : Fin L) (hstar : candChunk cands cStar = keySecretWords key)
    (hpass : check (keySecretWords key) = true)
    (hfirst : ∀ c : Fin L, c.1 < cStar.1 → check (candChunk cands c) = false)
    (hcheck :
      let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A' : Fin (p.rank * (p.rank * 256)) → Crypto.Word := fun idx =>
        pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
      let t' : Fin (p.rank * 256) → Crypto.Word := fun idx =>
        pk ⟨256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1, by
          have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
      ∀ (i : Fin L) (ok : Fin 1 → Crypto.Word),
        ⟦mlkemCheckCandQProc p.rank R⟧ { A_mat := A', t_vec := t', cand := candChunk cands i } { ok } =
          .done { ok := fun _ => if check (candChunk cands i) then 1#64 else 0#64 }) :
    let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
    ∃ out' : Fin (mlkemFullSecretWords p.rank) → Crypto.Word,
      ⟦mlkemStage134Body p.rank L R hd⟧ { pk, cands } { out } = .done { out := out' } ∧
      Minimal.read 256
        (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery p 256 3329).outLen out') = key.s := by
  intro pk
  let A' : Fin (p.rank * (p.rank * 256)) → Crypto.Word := fun idx =>
    pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
  let t' : Fin (p.rank * 256) → Crypto.Word := fun idx =>
    pk ⟨256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1, by
      have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
  obtain ⟨out', hout', hread⟩ := read_of_mlkemEncodeSecretQProc_keyCoins hd hη key out
  refine ⟨out', ?_, hread⟩
  have h1 := den_mlkemParsePubKeyQProc p.rank hd pk (fun _ => 0) (fun _ => 0)
  have h2 := den_mlkemSelectValidCandProc_of_check p.rank L R A' t' cands (fun _ => 0) check hcheck
  have hsel : (selectFirstCand check cands (fun _ => 0)).2 = keySecretWords key := by
    rw [selectFirstCand_eq_of_first check cands (fun _ => 0) cStar (hstar.symm ▸ hpass) hfirst, hstar]
  rw [hsel] at h2
  run_proc [mlkemStage134Body]
  rw [h1]
  simp only [ITree.done_bind]
  rw [h2]
  simp only [ITree.done_bind]
  rw [hout']
  rfl

/-! ## Piece D: Exact Denotational Semantics of `mlkemCheckCandQProc` -/

/-- Exact `Fin.foldl` sum of natural numbers inside 64-bit unsigned arithmetic. -/
private lemma foldl_word_add_nat {n : ℕ} (f : Fin n → ℕ) (init : ℕ) :
    Fin.foldl n (fun (acc : Crypto.Word) i => acc + BitVec.ofNat 64 (f i)) (BitVec.ofNat 64 init) =
      BitVec.ofNat 64 (init + ∑ i : Fin n, f i) := by
  induction n generalizing init with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.sum_univ_succ]
    have hstep : BitVec.ofNat 64 init + BitVec.ofNat 64 (f 0) = BitVec.ofNat 64 (init + f 0) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]
    rw [hstep, ih (fun i => f i.succ) (init + f 0), add_assoc]

/-- Exact `Fin.foldl` sum of natural numbers modulo `3329` inside 64-bit unsigned arithmetic. -/
private lemma foldl_mod3329_eq {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i, f i < 2 ^ 32)
    (init : ℕ) (hinit : init < 3329) :
    Fin.foldl n (fun (acc : Crypto.Word) i => (acc + BitVec.ofNat 64 (f i)) % 3329#64)
      (BitVec.ofNat 64 init) =
      BitVec.ofNat 64 ((init + ∑ i : Fin n, f i) % 3329) := by
  induction n generalizing init with
  | zero =>
    rw [Fin.foldl_zero]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.mod_eq_of_lt hinit]
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.sum_univ_succ]
    have hstep : (BitVec.ofNat 64 init + BitVec.ofNat 64 (f 0)) % 3329#64 =
        BitVec.ofNat 64 ((init + f 0) % 3329) := by
      apply BitVec.eq_of_toNat_eq
      have h0 := hf 0
      simp only [BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : init % 2 ^ 64 = init := Nat.mod_eq_of_lt (by omega)
      have h2 : f 0 % 2 ^ 64 = f 0 := Nat.mod_eq_of_lt (by omega)
      have h3 : (init + f 0) % 2 ^ 64 = init + f 0 := Nat.mod_eq_of_lt (by omega)
      have h4 : 3329 % 2 ^ 64 = 3329 := by decide
      have h5 : (init + f 0) % 3329 % 2 ^ 64 = (init + f 0) % 3329 :=
        Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
      rw [h1, h2, h3, h4, h5]
    rw [hstep, ih (fun i => f i.succ) (fun i => hf i.succ) ((init + f 0) % 3329)
      (Nat.mod_lt _ (by decide))]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

/-- Helper: `Fin.foldl` over a `Fin 1 → Crypto.Word` accumulator updating index `0`. -/
private lemma foldl_vec1_apply_zero {n : ℕ} (step : Crypto.Word → Fin n → Crypto.Word)
    (init : Fin 1 → Crypto.Word) :
    (Fin.foldl n (fun (v : Fin 1 → Crypto.Word) i => Function.update v 0 (step (v 0) i)) init) 0 =
      Fin.foldl n step (init 0) := by
  induction n generalizing init with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ]
    simpa [Function.update_self] using ih (fun w i => step w i.succ) (Function.update init 0 (step (init 0) 0))

/-- Helper: `Fin.foldl` over `Fin 1 → Crypto.Word` with a `Fin 1 → Crypto.Word` step returning
`Function.update v 0 (step (v 0) i)`. Works for any `z : Fin 1` (matching both `0` and `⟨0, _⟩`). -/
private lemma foldl_vec1_congr_zero {n : ℕ} (z : Fin 1)
    (f : (Fin 1 → Crypto.Word) → Fin n → (Fin 1 → Crypto.Word))
    (step : Crypto.Word → Fin n → Crypto.Word)
    (h : ∀ v i, (f v i) z = step (v z) i)
    (init : Fin 1 → Crypto.Word) :
    (Fin.foldl n f init) z = Fin.foldl n step (init z) := by
  induction n generalizing init with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ, ← h init 0]
    exact ih (fun v i => f v i.succ) (fun w i => step w i.succ) (fun v i => h v i.succ) (f init 0)

/-- Helper: `mod3329SmallWord w` has `.toNat < 3329` whenever `(absSmallWord w).toNat ≤ 3`. -/
private lemma mod3329SmallWord_toNat_lt {w : Crypto.Word} (hw : (absSmallWord w).toNat ≤ 3) :
    (mod3329SmallWord w).toNat < 3329 := by
  unfold absSmallWord at hw
  unfold mod3329SmallWord
  split_ifs with hlt
  · have : w.toNat < 4 := by simpa [BitVec.lt_def] using hlt
    omega
  · have hsub : (0#64 - w).toNat ≤ 3 := by simpa [hlt, Crypto.wordBits] using hw
    have hw_ge4 : 4 ≤ w.toNat := by
      have : ¬(w.toNat < 4) := by simpa [BitVec.lt_def] using hlt
      omega
    have hwlt : w.toNat < 2 ^ 64 := w.isLt
    have hwrap : (0#64 - w).toNat = 2 ^ 64 - w.toNat := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, Nat.zero_mod]
      omega
    have hadd : (3329#64 + w).toNat = 3329 - (2 ^ 64 - w.toNat) := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
      have h3329 : 3329 % 2 ^ 64 = 3329 := by decide
      rw [h3329]
      have hsum : 3329 + w.toNat = 2 ^ 64 + (3329 - (2 ^ 64 - w.toNat)) := by omega
      rw [hsum, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    omega

/-- Helper: single `cand` word contribution equals `BitVec.ofNat 64 ((absSmallWord w).toNat ^ 2)`. -/
private lemma cand_sq_word_eq (w : Crypto.Word) :
    (if w < 4#64 then w * w else (0#64 - w) * (0#64 - w)) =
      BitVec.ofNat 64 ((absSmallWord w).toNat ^ 2) := by
  by_cases hlt : w < 4#64
  · simp only [hlt, ↓reduceIte, absSmallWord]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, pow_two]
  · simp only [hlt, ↓reduceIte, absSmallWord]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, pow_two]

/-- Helper: `(256 + j - l) % 256 = (j - l).1` for `j, l : Fin 256`. -/
private lemma fin256_sub_eq (j l : Fin 256) :
    (⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩ : Fin 256) = j - l := by
  ext
  simp only [Fin.val_sub]
  have hj := j.2; have hl := l.2
  by_cases hlj : l.1 ≤ j.1
  · have h1 : (256 + j.1 - l.1) % 256 = j.1 - l.1 := by omega
    have h2 : (256 - l.1 + j.1) % 256 = j.1 - l.1 := by omega
    omega
  · have h1 : (256 + j.1 - l.1) % 256 = 256 + j.1 - l.1 := by omega
    have h2 : (256 - l.1 + j.1) % 256 = 256 - l.1 + j.1 := by omega
    omega

/-- Helper: Pass 1 of `mlkemCheckCandQProc` computes `BitVec.ofNat 64 (∑ idx, (absSmallWord (cand idx)).toNat ^ 2)`. -/
private lemma mlkemCheckCand_pass1_eq {d : ℕ} (cand : Fin (d * 256) → Crypto.Word) :
    (Fin.foldl (d * 256)
      (fun (x : Fin 1 → Crypto.Word) (idx : Fin (d * 256)) =>
        (if cand idx < 4#64 then
          (Function.update x ⟨0, Nat.zero_lt_one⟩ (x ⟨0, Nat.zero_lt_one⟩ + cand idx * cand idx), ())
        else
          (Function.update x ⟨0, Nat.zero_lt_one⟩ (x ⟨0, Nat.zero_lt_one⟩ + (0#64 - cand idx) * (0#64 - cand idx)), ())).1)
      (fun _ => (0 : Crypto.Word))) ⟨0, Nat.zero_lt_one⟩ =
      BitVec.ofNat 64 (∑ idx : Fin (d * 256), (absSmallWord (cand idx)).toNat ^ 2) := by
  rw [foldl_vec1_congr_zero ⟨0, Nat.zero_lt_one⟩ _ (fun w idx => w + BitVec.ofNat 64 ((absSmallWord (cand idx)).toNat ^ 2))
    (fun v idx => by
      by_cases hlt : cand idx < 4#64
      · simp only [hlt, ↓reduceIte, Function.update_self]
        rw [← cand_sq_word_eq]; simp [hlt]
      · simp only [hlt, ↓reduceIte, Function.update_self]
        rw [← cand_sq_word_eq]; simp [hlt])]
  simpa using foldl_word_add_nat (fun idx : Fin (d * 256) => (absSmallWord (cand idx)).toNat ^ 2) 0

/-- Helper: inner negacyclic accumulator of `mlkemCheckCandQProc` computes `BitVec.ofNat 64 (acc % 3329)`. -/
private lemma mlkemCheckCand_acc_eq {d : ℕ}
    (A_mat : Fin (d * (d * 256)) → Crypto.Word)
    (cand : Fin (d * 256) → Crypto.Word)
    (hcand : ∀ idx, (absSmallWord (cand idx)).toNat ≤ 3)
    (i : Fin d) (j : Fin 256) :
    let A_flat : Fin (d * d * 256) → Crypto.Word :=
      fun idx => A_mat ⟨idx.1, by have := idx.2; nlinarith⟩
    (Fin.foldl d
      (fun (x_2 : Fin 1 → Crypto.Word) (k : Fin d) =>
        Fin.foldl 256
          (fun (x_3 : Fin 1 → Crypto.Word) (l : Fin 256) =>
            (if ¬j.1 < l.1 then
              if cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) < 4 then
                (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                  ((x_3 ⟨0, Nat.zero_lt_one⟩ + (A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) % 3329) *
                    cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩))) % 3329), ())
              else
                (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                  ((x_3 ⟨0, Nat.zero_lt_one⟩ + (A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) % 3329) *
                    (3329 + cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)))) % 3329), ())
            else
              if cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) < 4 then
                (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                  ((x_3 ⟨0, Nat.zero_lt_one⟩ + (3329 - A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) % 3329) *
                    cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩))) % 3329), ())
              else
                (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                  ((x_3 ⟨0, Nat.zero_lt_one⟩ + (3329 - A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) % 3329) *
                    (3329 + cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)))) % 3329), ())).1)
          x_2)
      (fun _ => (0 : Crypto.Word))) ⟨0, Nat.zero_lt_one⟩ =
    BitVec.ofNat 64 ((∑ k : Fin d, ∑ l : Fin 256,
      let a := (A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by
        have := i.2; have := k.2; have := l.2; nlinarith⟩).toNat % 3329
      if l.1 ≤ j.1 then
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
          have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        a * c
      else
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
          have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        (3329 - a) * c) % 3329) := by
  intro A_flat
  let term (k : Fin d) (l : Fin 256) : ℕ :=
    let a := (A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by
      have := i.2; have := k.2; have := l.2; nlinarith⟩).toNat % 3329
    let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
      have := k.2; have := (j - l).2; nlinarith⟩)).toNat
    if l.1 ≤ j.1 then a * c else (3329 - a) * c
  have hterm_lt : ∀ k l, term k l < 2 ^ 32 := by
    intro k l; dsimp only [term]
    have ha : (A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by have := i.2; have := k.2; have := l.2; nlinarith⟩).toNat % 3329 < 3329 :=
      Nat.mod_lt _ (by decide)
    have hc : (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by have := k.2; have := (j - l).2; nlinarith⟩)).toNat < 3329 :=
      mod3329SmallWord_toNat_lt (hcand _)
    by_cases hlj : l.1 ≤ j.1
    · simp only [hlj, ↓reduceIte]; nlinarith
    · simp only [hlj, ↓reduceIte]
      have hle : 3329 - (A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by have := i.2; have := k.2; have := l.2; nlinarith⟩).toNat % 3329 ≤ 3329 :=
        Nat.sub_le _ _
      nlinarith
  have hterm_eq : ∀ (k : Fin d) (l : Fin 256) (acc : Crypto.Word),
      (if ¬j.1 < l.1 then
        if cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) < 4 then
          (acc + (A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) % 3329) *
            cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩))) % 3329
        else
          (acc + (A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) % 3329) *
            (3329 + cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)))) % 3329
      else
        if cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) < 4 then
          (acc + (3329 - A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) % 3329) *
            cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩))) % 3329
        else
          (acc + (3329 - A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) % 3329) *
            (3329 + cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)))) % 3329) =
      (acc + BitVec.ofNat 64 (term k l)) % 3329#64 := by
    intro k l acc
    have hA_idx : A_mat (finProdFinEquiv (i, finProdFinEquiv (k, l))) =
        A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by have := i.2; have := k.2; have := l.2; nlinarith⟩ := by
      dsimp only [A_flat]; apply congrArg A_mat; apply Fin.ext; simp [finProdFinEquiv]; ring
    have hc_idx : cand (finProdFinEquiv (k, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) =
        cand ⟨k.1 * 256 + (j - l).1, by have := k.2; have := (j - l).2; nlinarith⟩ := by
      rw [fin256_sub_eq j l]; apply congrArg cand; apply Fin.ext; simp [finProdFinEquiv]; ring
    rw [hA_idx, hc_idx]
    set aW := A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by have := i.2; have := k.2; have := l.2; nlinarith⟩
    set cW := cand ⟨k.1 * 256 + (j - l).1, by have := k.2; have := (j - l).2; nlinarith⟩
    have ha_eq : (aW % 3329).toNat = aW.toNat % 3329 := by simp [BitVec.toNat_umod]
    have ha_lt : aW.toNat % 3329 < 3329 := Nat.mod_lt _ (by decide)
    have hsub_eq : (3329 - aW % 3329).toNat = 3329 - aW.toNat % 3329 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha_eq]; exact ha_lt.le)]; simp
    have hle_iff : (¬j.1 < l.1) ↔ l.1 ≤ j.1 := Nat.not_lt
    dsimp only [term]
    simp only [hle_iff, mod3329SmallWord]
    by_cases hlj : l.1 ≤ j.1 <;> by_cases hc : cW < 4 <;>
      have hc' : (cW < 4#64) ↔ (cW < 4) := Iff.rfl
    all_goals
      simp only [hlj, hc, ↓reduceIte]
      apply congrArg (· % 3329#64)
      apply congrArg (acc + ·)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, ha_eq, hsub_eq, Crypto.wordBits]
      simp only [aW, cW, hc, hc', ↓reduceIte]
      try rfl
  have houter : ∀ (k : ℕ) (hk : k ≤ d),
      (Fin.foldl k (fun (x_2 : Fin 1 → Crypto.Word) (r : Fin k) =>
          Fin.foldl 256 (fun (x_3 : Fin 1 → Crypto.Word) (l : Fin 256) =>
            (if ¬j.1 < l.1 then
              if cand (finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) < 4 then
                (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                  ((x_3 ⟨0, Nat.zero_lt_one⟩ + (A_mat (finProdFinEquiv (i, finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, l))) % 3329) *
                    cand (finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩))) % 3329), ())
              else
                (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                  ((x_3 ⟨0, Nat.zero_lt_one⟩ + (A_mat (finProdFinEquiv (i, finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, l))) % 3329) *
                    (3329 + cand (finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)))) % 3329), ())
            else
              if cand (finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) < 4 then
                (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                  ((x_3 ⟨0, Nat.zero_lt_one⟩ + (3329 - A_mat (finProdFinEquiv (i, finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, l))) % 3329) *
                    cand (finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩))) % 3329), ())
              else
                (Function.update x_3 ⟨0, Nat.zero_lt_one⟩
                  ((x_3 ⟨0, Nat.zero_lt_one⟩ + (3329 - A_mat (finProdFinEquiv (i, finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, l))) % 3329) *
                    (3329 + cand (finProdFinEquiv (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)))) % 3329), ())).1)
            x_2)
        (fun _ => (0 : Crypto.Word))) ⟨0, Nat.zero_lt_one⟩ =
      BitVec.ofNat 64 ((∑ r : Fin k, ∑ l : Fin 256, term ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩ l) % 3329) := by
    intro k hk
    induction k with
    | zero => simp [Fin.foldl_zero]
    | succ k ih =>
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      dsimp only [Fin.val_last, Fin.val_castSucc]
      have hprev := ih (Nat.le_of_succ_le hk)
      rw [foldl_vec1_congr_zero ⟨0, Nat.zero_lt_one⟩ _ (fun acc l => (acc + BitVec.ofNat 64 (term ⟨k, hk⟩ l)) % 3329#64)
        (fun x_3 l => by
          have hs := hterm_eq ⟨k, hk⟩ l (x_3 ⟨0, Nat.zero_lt_one⟩)
          by_cases h1 : j.1 < l.1 <;>
            by_cases h2 : cand (finProdFinEquiv (⟨k, hk⟩, ⟨(256 + j.1 - l.1) % 256, Nat.mod_lt _ (by decide)⟩)) < 4 <;>
            simp only [h1, h2, not_true_eq_false, not_false_eq_true, ↓reduceIte, Function.update_self] at hs ⊢ <;> exact hs),
        hprev, foldl_mod3329_eq (fun l => term ⟨k, hk⟩ l) (fun l => hterm_lt ⟨k, hk⟩ l) _ (Nat.mod_lt _ (by decide))]
      apply congrArg (BitVec.ofNat 64)
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  simpa only [term] using houter d le_rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2000 in
/-- Exact denotational semantics of `mlkemCheckCandQProc d R`:
whenever `d ≤ 4`, `R < 2^64`, and every entry of `cand` satisfies `(absSmallWord (cand idx)).toNat ≤ 3`,
`mlkemCheckCandQProc d R` terminates with `ok[0] = 1` iff `checkNorm3329Nat d A_flat t_vec cand ≤ R`! -/
theorem den_mlkemCheckCandQProc (d R : ℕ) (hd : d ≤ 4) (hR : R < 2 ^ 64)
    (A_mat : Fin (d * (d * 256)) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word)
    (cand : Fin (d * 256) → Crypto.Word)
    (hcand : ∀ idx, (absSmallWord (cand idx)).toNat ≤ 3)
    (ok : Fin 1 → Crypto.Word) :
    let A_flat : Fin (d * d * 256) → Crypto.Word :=
      fun idx => A_mat ⟨idx.1, by have := idx.2; nlinarith⟩
    ⟦mlkemCheckCandQProc d R⟧ { A_mat, t_vec, cand } { ok } =
      .done { ok := fun _ => if checkNorm3329Nat d A_flat t_vec cand ≤ R then 1#64 else 0#64 } := by
  intro A_flat
  have hlt64 : checkNorm3329Nat d A_flat t_vec cand < 2 ^ 64 :=
    (checkNorm3329Nat_lt_two_pow_32 hd A_flat t_vec cand hcand).trans (by decide)
  have hdiff_eq : ∀ (i : Fin d) (j : Fin 256),
      let acc := (∑ k : Fin d, ∑ l : Fin 256,
        let a := (A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by
          have := i.2; have := k.2; have := l.2; nlinarith⟩).toNat % 3329
        if l.1 ≤ j.1 then
          let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
            have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          a * c
        else
          let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
            have := k.2; have := (j - l).2; nlinarith⟩)).toNat
          (3329 - a) * c) % 3329
      let t := (t_vec ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).toNat % 3329
      (t_vec (finProdFinEquiv (i, j)) % 3329 + ((3329 : ℕ) : Crypto.Word) - BitVec.ofNat 64 acc) % 3329 =
        BitVec.ofNat 64 ((t + 3329 - acc) % 3329) := by
    intro i j acc t
    have ht_idx : t_vec (finProdFinEquiv (i, j)) =
        t_vec ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩ := by
      congr 1; ext; simp [finProdFinEquiv]; ring
    rw [ht_idx]
    have ht_eq : (t_vec ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩ % 3329).toNat = t := by
      simp [t, BitVec.toNat_umod]
    have ht_lt : t < 3329 := Nat.mod_lt _ (by decide)
    have hacc_lt : acc < 3329 := Nat.mod_lt _ (by decide)
    have h3329 : (3329 : Crypto.Word).toNat = 3329 := by decide
    have h3329c : ((3329 : ℕ) : Crypto.Word).toNat = 3329 := by decide
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_sub_of_le]
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ht_eq, h3329, h3329c, Crypto.wordBits]
      have h1 : (t + 3329) % 2 ^ 64 = t + 3329 := Nat.mod_eq_of_lt (by omega)
      have h2 : acc % 2 ^ 64 = acc := Nat.mod_eq_of_lt (by omega)
      have h4 : (t + 3329 - acc) % 3329 % 2 ^ 64 = (t + 3329 - acc) % 3329 :=
        Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
      rw [h1, h2, h4]
    · rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat, ht_eq, h3329c]
      have h1 : (t + 3329) % 2 ^ 64 = t + 3329 := Nat.mod_eq_of_lt (by omega)
      have h2 : acc % 2 ^ 64 = acc := Nat.mod_eq_of_lt (by omega)
      omega
  run_proc [mlkemCheckCandQProc]
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  funext z
  have hz : z = 0 := Subsingleton.elim z 0
  subst hz
  let resSq (i : Fin d) (j : Fin 256) : ℕ :=
    let acc := (∑ k : Fin d, ∑ l : Fin 256,
      let a := (A_flat ⟨(i.1 * d + k.1) * 256 + l.1, by
        have := i.2; have := k.2; have := l.2; nlinarith⟩).toNat % 3329
      if l.1 ≤ j.1 then
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
          have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        a * c
      else
        let c := (mod3329SmallWord (cand ⟨k.1 * 256 + (j - l).1, by
          have := k.2; have := (j - l).2; nlinarith⟩)).toNat
        (3329 - a) * c) % 3329
    let t := (t_vec ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).toNat % 3329
    (absCentered3329 (BitVec.ofNat 64 ((t + 3329 - acc) % 3329))).toNat ^ 2
  -- Directly reduce the outer `Fin.foldl d` produced by `run_proc` without duplicating its body!
  have hgoal_cond : ∀ {α : Type} (w : Crypto.Word) (a b : α),
      w = BitVec.ofNat 64 (checkNorm3329Nat d A_flat t_vec cand) →
      (Prod.snd (if ¬((R : Crypto.Word) < w) then (a, Function.update ok ⟨0, Nat.zero_lt_one⟩ 1#64, ())
        else (b, Function.update ok ⟨0, Nat.zero_lt_one⟩ 0#64, ()))).1 ⟨0, Nat.zero_lt_one⟩ =
        if checkNorm3329Nat d A_flat t_vec cand ≤ R then 1#64 else 0#64 := by
    intro _ w a b hw
    rw [hw]
    have hR_cast : (R : Crypto.Word) = BitVec.ofNat 64 R := rfl
    have hle_iff : (¬((R : Crypto.Word) < BitVec.ofNat 64 (checkNorm3329Nat d A_flat t_vec cand))) ↔
        checkNorm3329Nat d A_flat t_vec cand ≤ R := by
      rw [hR_cast, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hR, Nat.not_lt]
    by_cases h : checkNorm3329Nat d A_flat t_vec cand ≤ R
    · have h' : ¬((R : Crypto.Word) < BitVec.ofNat 64 (checkNorm3329Nat d A_flat t_vec cand)) := hle_iff.2 h
      simp only [h', h, ↓reduceIte]; rfl
    · have h' : (R : Crypto.Word) < BitVec.ofNat 64 (checkNorm3329Nat d A_flat t_vec cand) :=
        Classical.byContradiction fun hn => h (hle_iff.1 hn)
      simp only [h', h, not_true_eq_false, ↓reduceIte]; rfl
  refine hgoal_cond _ _ _ ?_
  -- Reduce the outer `Fin.foldl d` step-by-step using `foldl_vec1_congr_zero`.
  apply Eq.trans (foldl_vec1_congr_zero ⟨0, Nat.zero_lt_one⟩ _
    (fun w i => w + BitVec.ofNat 64 (∑ j : Fin 256, resSq i j)) _ _)
  · exact (congrArg (Fin.foldl d (fun w i => w + BitVec.ofNat 64 (∑ j : Fin 256, resSq i j)))
      (mlkemCheckCand_pass1_eq cand)).trans
      (foldl_word_add_nat (fun i : Fin d => ∑ j : Fin 256, resSq i j)
        (∑ idx : Fin (d * 256), (absSmallWord (cand idx)).toNat ^ 2))
  · intro v i
    apply Eq.trans (foldl_vec1_congr_zero ⟨0, Nat.zero_lt_one⟩ _
      (fun w j => w + BitVec.ofNat 64 (resSq i j)) _ v)
    · have hv0 : v ⟨0, Nat.zero_lt_one⟩ = BitVec.ofNat 64 (v ⟨0, Nat.zero_lt_one⟩).toNat :=
        BitVec.eq_of_toNat_eq (by simp [Crypto.wordBits])
      rw [hv0, foldl_word_add_nat]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Crypto.wordBits]
      rw [Nat.add_mod]
    · intro x_1 j
      have htest : ∀ {α : Type} (c : Prop) [Decidable c] (a b : α) (f g : Fin 1 → Crypto.Word),
          (if c then (a, f, ()) else (b, g, ())).2.1 ⟨0, Nat.zero_lt_one⟩ =
            if c then f ⟨0, Nat.zero_lt_one⟩ else g ⟨0, Nat.zero_lt_one⟩ := by
        intro _ c _ a b f g; split_ifs <;> rfl
      rw [htest]
      simp only [Function.update_self]
      have hite_eq : ∀ (w w' : Crypto.Word), w = w' →
          (if w < 1665 then x_1 ⟨0, Nat.zero_lt_one⟩ + w * w
           else x_1 ⟨0, Nat.zero_lt_one⟩ + (3329 - w) * (3329 - w)) =
          (if w' < 1665 then x_1 ⟨0, Nat.zero_lt_one⟩ + w' * w'
           else x_1 ⟨0, Nat.zero_lt_one⟩ + (3329 - w') * (3329 - w')) := fun _ _ h => by subst h; rfl
      set dW : Crypto.Word := BitVec.ofNat 64
        (((t_vec ⟨i.1 * 256 + j.1, by have := i.2; have := j.2; nlinarith⟩).toNat % 3329 + 3329 -
          (∑ k' : Fin d, ∑ l : Fin 256,
            let a := (A_flat ⟨(i.1 * d + k'.1) * 256 + l.1, by have := i.2; have := k'.2; have := l.2; nlinarith⟩).toNat % 3329
            if l.1 ≤ j.1 then
              a * (mod3329SmallWord (cand ⟨k'.1 * 256 + (j - l).1, by have := k'.2; have := (j - l).2; nlinarith⟩)).toNat
            else
              (3329 - a) * (mod3329SmallWord (cand ⟨k'.1 * 256 + (j - l).1, by have := k'.2; have := (j - l).2; nlinarith⟩)).toNat) % 3329) % 3329)
      refine (hite_eq _ dW ?_).trans ?_
      · refine (congrArg (fun w => (t_vec (finProdFinEquiv (i, j)) % 3329 + ((3329 : ℕ) : Crypto.Word) - w) % 3329) ?_).trans (hdiff_eq i j)
        exact mlkemCheckCand_acc_eq A_mat cand hcand i j
      · change (if dW < 1665 then x_1 ⟨0, Nat.zero_lt_one⟩ + dW * dW
            else x_1 ⟨0, Nat.zero_lt_one⟩ + (3329 - dW) * (3329 - dW)) =
          x_1 ⟨0, Nat.zero_lt_one⟩ + BitVec.ofNat 64 ((absCentered3329 dW).toNat ^ 2)
        dsimp only [absCentered3329]
        by_cases hlt : dW < 1665
        · have hlt' : dW < 1665#64 := hlt
          simp only [hlt, hlt', ↓reduceIte]
          apply congrArg (x_1 ⟨0, Nat.zero_lt_one⟩ + ·)
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, pow_two]
        · have hlt' : ¬(dW < 1665#64) := hlt
          simp only [hlt, hlt', ↓reduceIte]
          apply congrArg (x_1 ⟨0, Nat.zero_lt_one⟩ + ·)
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, pow_two]; rfl

/-- **Unconditional End-to-End Stage 1 + Stage 3 + Stage 4 Denotational Correctness (Piece D Complete)**:
combines `den_mlkemParsePubKeyQProc`, `den_mlkemSelectValidCandProc_of_check`, `den_mlkemCheckCandQProc`,
and `den_mlkemEncodeSecretQProc` to prove unconditionally (with zero `hcheck` hypothesis!) that for
any ML-KEM-512/768/1024 key (`1 ≤ p.rank ≤ 4, p.η₁ ≤ 3, R < 2^64`) and any candidate list `cands`
whose entries satisfy `(absSmallWord _).toNat ≤ 3` and whose first entry passing `checkNorm3329Nat ≤ R`
is `keySecretWords key`, `mlkemStage134Body` deterministically outputs `out'` satisfying
**`Minimal.read 256 (Crypto.bitsOfWords _ out') = key.s`**! -/
theorem den_mlkemStage134Body_exact {p : Minimal.MLKEMLike.ParameterSet}
    (hd1 : 1 ≤ p.rank) (hd4 : p.rank ≤ 4) (hη : p.η₁ ≤ 3) (L R : ℕ) (hR : R < 2 ^ 64)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (cands : Fin (L * (p.rank * 256)) → Crypto.Word)
    (hcands_small : ∀ c idx, (absSmallWord (candChunk cands c idx)).toNat ≤ 3)
    (out : Fin (mlkemFullSecretWords p.rank) → Crypto.Word)
    (cStar : Fin L) (hstar : candChunk cands cStar = keySecretWords key)
    (hpass :
      let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A_flat : Fin (p.rank * p.rank * 256) → Crypto.Word := fun idx =>
        pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
      let t' : Fin (p.rank * 256) → Crypto.Word := fun idx =>
        pk ⟨256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1, by
          have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
      checkNorm3329Nat p.rank A_flat t' (keySecretWords key) ≤ R)
    (hfirst :
      let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A_flat : Fin (p.rank * p.rank * 256) → Crypto.Word := fun idx =>
        pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
      let t' : Fin (p.rank * 256) → Crypto.Word := fun idx =>
        pk ⟨256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1, by
          have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
      ∀ c : Fin L, c.1 < cStar.1 →
        ¬(checkNorm3329Nat p.rank A_flat t' (candChunk cands c) ≤ R)) :
    let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
    ∃ out' : Fin (mlkemFullSecretWords p.rank) → Crypto.Word,
      ⟦mlkemStage134Body p.rank L R hd1⟧ { pk, cands } { out } = .done { out := out' } ∧
      Minimal.read 256
        (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery p 256 3329).outLen out') = key.s := by
  intro pk
  let A' : Fin (p.rank * (p.rank * 256)) → Crypto.Word := fun idx =>
    pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
  let A_flat : Fin (p.rank * p.rank * 256) → Crypto.Word := fun idx =>
    A' ⟨idx.1, by have := idx.2; nlinarith⟩
  let t' : Fin (p.rank * 256) → Crypto.Word := fun idx =>
    pk ⟨256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1, by
      have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
  let check : (Fin (p.rank * 256) → Crypto.Word) → Bool :=
    fun cand => decide (checkNorm3329Nat p.rank A_flat t' cand ≤ R)
  have hAflat_eq : A_flat = fun idx =>
      pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩ := rfl
  refine den_mlkemStage134Body_of_check hd1 hη L R key cands out check cStar hstar ?_ ?_ ?_
  · exact decide_eq_true hpass
  · intro c hc
    exact decide_eq_false (hfirst c hc)
  · intro _ _ _ c ok
    rw [den_mlkemCheckCandQProc p.rank R hd4 hR A' t' (candChunk cands c) (hcands_small c) ok]
    refine congrArg ITree.done (Prod.ext (funext fun _ => ?_) rfl)
    simp [check, A_flat]

end QL.MLKEMn256
