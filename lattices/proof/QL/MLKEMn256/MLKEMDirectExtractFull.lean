/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectStage3Den
public import QL.MLKEMn256.MLKEMDirectRREFNullspaceBridge
public import QL.MLKEMn256.MLKEMDirectTowerLiftProc

/-!
# Complete Executable Stage 2→3→4 Classical `extract` Procedure for `mlkemDirectFullSolverMain`

Assembles every verified Stage 2→3 and Stage 3 `Crypto.Lang` procedure into a single closed
classical extraction `Stmt` matching the exact `extract` signature of `mlkemDirectFullSolverMain`
(`MLKEMDirectFullSolverMain.lean`), decomposed into clean loop-free / single-loop helpers for
fast existential-free denotational proofs (`MLKEMDirectExtractDen.lean`):

1. **`rrefCleanProc`** & **`den_rrefCleanProc`**: local-scratch wrapper around `rrefProc`.
2. **`doublingTowerLift14CleanProc`** & **`den_doublingTowerLift14CleanProc`**: local-scratch
   wrapper around `doublingTowerLift14Proc`.
3. **`rrefNullVecDynProc`**: dynamic-column `partialNullVecSpec` procedure matching
   `xorSpan_rref_nullspace_eq_hidden` (`MLKEMDirectRREFNullspaceBridge.lean`).
4. **`negMat2p15ToDenseProc`** & **`unpackSkewNullVecProc`**: negacyclic-to-dense expansion and
   skew-Hermitian coordinate unpacking.
5. **`rrefLayerStepProc`**, **`extractGenLayerStepProc`**, **`extractGenStepProc`**, and
   **`mlkemFullExtractProc`** / **`mlkemFullExtractStmt`**: full Stage 2→3→4 classical `extract`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm QL
open scoped Classical

/-! ## 1. Clean Local-Scratch Wrappers for `rrefProc`, `rrefNullVecDynProc`, `doublingTowerLift14Proc` -/

/-- Local-scratch 2-`var` wrapper around `rrefProc`. -/
@[expose] proc rrefCleanProc (R C : ℕ)
    (var M : vec (R * C))
    (var pivCol : vec R)
    using Arity.empty.withCoin.qsig :=
  var found : word
  rrefProc R C M pivCol found

theorem den_rrefCleanProc (R C : ℕ)
    (M : Fin (R * C) → Crypto.Word) (pivCol : Fin R → Crypto.Word) :
    ⟦rrefCleanProc R C⟧ {} { M, pivCol } =
      .done { M := (rrefSpec R C M).1, pivCol := (rrefSpec R C M).2 } := by
  have ⟨found', hden⟩ := den_rrefProc R C M pivCol 0
  run_proc [rrefCleanProc, hden]

/-! ## 2. Negacyclic-to-Dense Expansion & Skew-Hermitian Unpacking -/

/-- Centered signed representative in `[-2^14, 2^14 - 1]` of a mod-`2^15` word `w`. -/
@[expose] def centerMod2p15Word (w : Crypto.Word) : Crypto.Word :=
  let v := w % 32768
  if v < 16384 then v else v - 32768

/-- Pure specification expanding a packed `u × u` negacyclic matrix `M` (`u * u * 256` words)
into the dense `(u * 256) × (u * 256)` signed matrix `D`. -/
@[expose] def negMat2p15ToDenseSpec (u : ℕ)
    (M : Fin (u * u * 256) → Crypto.Word) :
    Fin ((u * 256) * (u * 256)) → Crypto.Word :=
  fun idx =>
    let m := u * 256
    let row := idx.val / m
    let col := idx.val % m
    let br := row / 256
    let i := row % 256
    let bc := col / 256
    let j := col % 256
    let coeffIdx := (256 + i - j) % 256
    let c := centerMod2p15Word (M ⟨(br * u + bc) * 256 + coeffIdx, by
      have hm : 0 < m := by
        by_contra h
        have h0 : u * 256 = 0 := by dsimp [m] at h; omega
        rw [h0, mul_zero] at idx; exact Fin.elim0 idx
      have hrow : row < u * 256 := Nat.div_lt_of_lt_mul (by dsimp [m]; exact idx.isLt)
      have hcol : col < u * 256 := Nat.mod_lt _ hm
      have hbr : br < u := Nat.div_lt_of_lt_mul (by dsimp [row] at hrow ⊢; linarith)
      have hbc : bc < u := Nat.div_lt_of_lt_mul (by dsimp [col] at hcol ⊢; linarith)
      have hc : coeffIdx < 256 := Nat.mod_lt _ (by omega)
      nlinarith⟩)
    if j ≤ i then c else (0 : Crypto.Word) - c

/-- Inner cell helper for `negMat2p15ToDenseProc`. -/
@[expose] proc negMat2p15ToDenseCellProc (u : ℕ)
    (in raw : word) (in negFlag : word)
    (var out : word)
    using Arity.empty.withCoin.qsig :=
  let v := raw % 32768
  var c : word
  if v < 16384 then
    c := v
  else
    c := v - 32768
  if negFlag = 0 then
    out := c
  else
    out := 0 - c

/-- Expand one `N`-coeff negacyclic polynomial `poly` into an `N × N` dense block `blk`. -/
@[expose] proc negPoly2p15ToBlockProc (u N : ℕ) (hN : 2 * N < 2 ^ 64)
    (in poly : vec N)
    (var blk : vec (N * N))
    using Arity.empty.withCoin.qsig :=
  for i in range N do
    for j in range N do
      let coeffIdx := (N + i - j) % N
      var cell : word
      if j <= i then
        negMat2p15ToDenseCellProc u (poly[coeffIdx]) 0 cell
      else
        negMat2p15ToDenseCellProc u (poly[coeffIdx]) 1 cell
      blk[i * N + j] := cell

/-- Executable `Crypto.Lang` procedure expanding a packed `u × u` negacyclic matrix mod `2^15`
into its dense `(u * 256) × (u * 256)` signed matrix representation. -/
@[expose] proc negMat2p15ToDenseProc (u : ℕ)
    (in M : vec (u * u * 256))
    (var dense : vec ((u * 256) * (u * 256)))
    using Arity.empty.withCoin.qsig :=
  let m := u * 256
  for br in range u do
    for bc in range u do
      var poly : vec 256
      var blk : vec (256 * 256)
      for k in range 256 do
        poly[k] := M[(br * u + bc) * 256 + k]
      negPoly2p15ToBlockProc u 256 (by norm_num) poly blk
      for i in range 256 do
        for j in range 256 do
          dense[(br * 256 + i) * m + (bc * 256 + j)] := blk[i * 256 + j]

/-- Unpack a `u * u * 128`-bit skew-Hermitian nullspace vector `v` into `(upper, diag)`
inputs for `skewCoordsToMat2p15Proc u`. -/
@[expose] proc unpackSkewNullVecProc (u : ℕ)
    (in v : vec (u * u * 128))
    (var upper : vec (u * u * 256))
    (var diag : vec (u * 128))
    using Arity.empty.withCoin.qsig :=
  for idx in range (u * u * 256) do
    upper[idx] := 0
  for r in range u do
    for k in range 128 do
      diag[r * 128 + k] := v[(r * u + r) * 128 + k]
  for r in range u do
    for c in range u do
      if r < c then
        for k in range 128 do
          upper[(r * u + c) * 256 + k] := v[(r * u + c) * 128 + k]
          upper[(r * u + c) * 256 + 128 + k] := v[(c * u + r) * 128 + k]

/-- Local-scratch 1-`var` wrapper around `doublingTowerLift14Proc`. -/
@[expose] proc doublingTowerLift14CleanProc (u : ℕ)
    (in layers : vec (14 * (u * u * 256)))
    (var acc : vec (u * u * 256))
    using Arity.empty.withCoin.qsig :=
  var X : vec (u * u * 256)
  var g : vec (u * u * 256)
  var tmp : vec (u * u * 256)
  var blkA : vec 256
  var blkB : vec 256
  var prod : vec 256
  var accP : vec 256
  var tmpP : vec 256
  doublingTowerLift14Proc u layers acc X g tmp blkA blkB prod accP tmpP

theorem den_doublingTowerLift14CleanProc (u : ℕ)
    (layers : Fin (14 * (u * u * 256)) → Crypto.Word)
    (acc : Fin (u * u * 256) → Crypto.Word) :
    ⟦doublingTowerLift14CleanProc u⟧ { layers } { acc } =
      .done { acc := doublingTowerLift14Spec u (getLayer2p15 layers) } := by
  have ⟨X', g', tmp', blkA', blkB', prod', accP', tmpP', hden⟩ :=
    den_doublingTowerLift14Proc u layers acc (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  run_proc [doublingTowerLift14CleanProc, hden]

/-- Dynamic-column version of `rrefNullVecProc`: computes `partialNullVecSpec R C M pivCol f`
for a runtime index `f : Crypto.Word` (`f.toNat < C`), directly matching
`xorSpan_rref_nullspace_eq_hidden` (`MLKEMDirectRREFNullspaceBridge.lean`). -/
@[expose] proc rrefNullVecDynProc (R C : ℕ)
    (in M : vec (R * C))
    (in pivCol : vec R)
    (in f : word)
    (var out : vec C)
    using Arity.empty.withCoin.qsig :=
  for c in range C do
    if f = (c : Crypto.Word) then
      out[c] := 1
    else
      out[c] := 0
  for r in range R do
    var bit : word
    bit := 0
    for j in range C do
      if f = (j : Crypto.Word) then
        bit := M[r * C + j] &&& 1
    for c in range C do
      if pivCol[r] = (c : Crypto.Word) then
        out[c] := bit

/-! ## 3. Clean Step Helpers & Complete Stage 2→3→4 `mlkemFullExtractProc` -/

/-- Step 2 inner helper: given layer `M_l`, `piv_l`, and generator index `t`, compute
the unpacked skew-Hermitian matrix `mat_l` mod `2^15` via `rrefNullVecDynProc`,
`unpackSkewNullVecProc`, and `skewCoordsToMat2p15Proc`. -/
@[expose] proc extractGenLayerCoreProc (u R_bank : ℕ) (hu : 1 ≤ u)
    (in M_l : vec (R_bank * (u * u * 128)))
    (in piv_l : vec R_bank)
    (in t : word)
    (var mat_l : vec (u * u * 256))
    using Arity.empty.withCoin.qsig :=
  var null_v : vec (u * u * 128)
  var upper : vec (u * u * 256)
  var diag : vec (u * 128)
  rrefNullVecDynProc R_bank (u * u * 128) M_l piv_l t null_v
  unpackSkewNullVecProc u null_v upper diag
  skewCoordsToMat2p15Proc u hu upper diag mat_l

/-- Step 2 outer helper: lift 14 packed layers mod `2^15` and expand to dense `(u*256) × (u*256)`. -/
@[expose] proc liftAndExpandGenProc (u : ℕ)
    (in layers : vec (14 * (u * u * 256)))
    (var dense : vec ((u * 256) * (u * 256)))
    using Arity.empty.withCoin.qsig :=
  var lifted : vec (u * u * 256)
  doublingTowerLift14CleanProc u layers lifted
  negMat2p15ToDenseProc u lifted dense

/-- Step 1 standalone helper: RREF all 14 measurement banks. -/
@[expose] proc rrefAll14LayersProc (u R_bank : ℕ)
    (in meas : vec (14 * (R_bank * (u * u * 128))))
    (var rrefBanks : vec (14 * (R_bank * (u * u * 128))))
    (var pivCols : vec (14 * R_bank))
    using Arity.empty.withCoin.qsig :=
  for l in range 14 do
    var M_l : vec (R_bank * (u * u * 128))
    var piv_l : vec R_bank
    for idx in range (R_bank * (u * u * 128)) do
      M_l[idx] := meas[l * (R_bank * (u * u * 128)) + idx]
    rrefCleanProc R_bank (u * u * 128) M_l piv_l
    for idx in range (R_bank * (u * u * 128)) do
      rrefBanks[l * (R_bank * (u * u * 128)) + idx] := M_l[idx]
    for r in range R_bank do
      pivCols[l * R_bank + r] := piv_l[r]

/-- Step 2 standalone helper: extract all `k` lifted dense stabilizer generators `gs`. -/
@[expose] proc extractAllGensProc (u R_bank k : ℕ) (hu : 1 ≤ u)
    (in rrefBanks : vec (14 * (R_bank * (u * u * 128))))
    (in pivCols : vec (14 * R_bank))
    (var gs : vec (k * ((u * 256) * (u * 256))))
    using Arity.empty.withCoin.qsig :=
  for t in range k do
    var layers : vec (14 * (u * u * 256))
    var dense : vec ((u * 256) * (u * 256))
    for l in range 14 do
      var M_l : vec (R_bank * (u * u * 128))
      var piv_l : vec R_bank
      var mat_l : vec (u * u * 256)
      for idx in range (R_bank * (u * u * 128)) do
        M_l[idx] := rrefBanks[l * (R_bank * (u * u * 128)) + idx]
      for r in range R_bank do
        piv_l[r] := pivCols[l * R_bank + r]
      extractGenLayerCoreProc u R_bank hu M_l piv_l (t : Crypto.Word) mat_l
      for idx in range (u * u * 256) do
        layers[l * (u * u * 256) + idx] := mat_l[idx]
    liftAndExpandGenProc u layers dense
    for idx in range ((u * 256) * (u * 256)) do
      gs[t * ((u * 256) * (u * 256)) + idx] := dense[idx]

/-- **Complete Closed Stage 2→3→4 Classical `extract` Procedure** matching the EXACT `extract`
`Stmt` signature of `mlkemDirectFullSolverMain` (`MLKEMDirectFullSolverMain.lean`). -/
@[expose] proc mlkemFullExtractProc (d R_bank cap k R_norm : ℕ)
    (hd : 1 ≤ d) (_hk : k ≤ (2 * d + 1) * (2 * d + 1) * 128)
    (in pk : vec (mlkemFullPubKeyWords d))
    (in meas : vec (14 * (R_bank * ((2 * d + 1) * (2 * d + 1) * 128))))
    (var gf2_in : vec (1 * 1))
    (var Q : vec ((d * 256) * (d * 256)))
    (var P : vec ((d * 256) * (d * 256)))
    (var B0 : vec (1 * (d * 256)))
    (var target : vec (d * 256))
    (var vecs : vec (0 * (d * 256)))
    using Arity.empty.withCoin.qsig :=
  var A_mat : vec (d * (d * 256))
  var t_vec : vec (d * 256)
  var gs : vec (k * (((2 * d + 1) * 256) * ((2 * d + 1) * 256)))
  var rrefBanks : vec (14 * (R_bank * ((2 * d + 1) * (2 * d + 1) * 128)))
  var pivCols : vec (14 * R_bank)
  mlkemParsePubKeyQProc d hd pk A_mat t_vec
  rrefAll14LayersProc (2 * d + 1) R_bank meas rrefBanks pivCols
  extractAllGensProc (2 * d + 1) R_bank k (by omega) rrefBanks pivCols gs
  stage3ProjectorsToTupleProc d cap k R_norm A_mat t_vec gs gf2_in Q P B0 target vecs

/-- `mlkemFullExtractProc` has the exact `extract` `Stmt` type required by
`mlkemDirectFullSolverMain` (`MLKEMDirectFullSolverMain.lean`)! -/
@[expose] def mlkemFullExtractStmt (d R_bank cap k R_norm : ℕ)
    (hd : 1 ≤ d) (hk : k ≤ (2 * d + 1) * (2 * d + 1) * 128) :
    Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords d) .one),
       .data (.vec (14 * (R_bank * ((2 * d + 1) * (2 * d + 1) * 128))) .one)]
      [.data (.vec (1 * 1) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec (1 * (d * 256)) .one),
       .data (.vec (d * 256) .one),
       .data (.vec (0 * (d * 256)) .one)] [] :=
  mlkemFullExtractProc d R_bank cap k R_norm hd hk

end QL.MLKEMn256

end
