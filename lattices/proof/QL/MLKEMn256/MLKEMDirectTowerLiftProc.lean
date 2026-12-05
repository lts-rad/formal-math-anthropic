/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectSkewUnpackProc

/-!
# Executable 14-Layer Doubling-Tower Lift `∏_{j=1}^{14} (I + 2^j * X_j) (mod 2^15)`

Composes `skewCoordsToMat2p15Spec` (`MLKEMDirectSkewUnpackProc.lean`), `cayleyMatLift2p15Proc`
(`MLKEMDirectCayleyLiftProc.lean`), and `matMul2p15Proc` (`MLKEMDirectMatMul2p15Proc.lean`)
into the complete executable 14-layer doubling-tower generator recovery procedure:

1. **`doublingTowerStepSpec`** & **`doublingTowerStepProc`**: given accumulator `acc` and
   skew-Hermitian matrix `X` at layer `j` (`j < 64`), lifts `g = I + 2^j * X (mod 2^15)` and
   updates `acc := acc * g (mod 2^15)`.
2. **`den_doublingTowerStepProc`** & **`wordMatToNeg2p15_doublingTowerStep`**: proves exact
   denotational equality and exact algebraic identity
   `wordMatToNeg2p15 (doublingTowerStepSpec u j acc X) = wordMatToNeg2p15 acc * (1 + (2^j) • wordMatToNeg2p15 X)`.
3. **`doublingTowerLift14Proc`** & **`den_doublingTowerLift14Proc`**: chains `14` doubling
   layers (`j = 1 .. 14`) from `I_u` into the full lifted element of `MLKEMUnitaryGroup u 256 15`,
   with exact algebraic product theorem **`wordMatToNeg2p15_doublingTowerLift14`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm QL Matrix
open scoped Classical

/-! ## 1. Identity Matrix `I_u` in Packed `u * u * 256` Layout -/

/-- Packed `u * u * 256` identity matrix `I_u` over `(ℤ / 2^15 ℤ)[X] / (X^256 + 1)`. -/
@[expose] def idMat2p15Spec (u : ℕ) : Fin (u * u * 256) → Crypto.Word :=
  cayleyMatLift2p15Spec u 0 (fun _ => (0 : Crypto.Word))

theorem wordMatToNeg2p15_idMat (u : ℕ) :
    wordMatToNeg2p15 (idMat2p15Spec u) =
      (1 : Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2 ^ 15)) 256)) := by
  unfold idMat2p15Spec
  rw [wordMatToNeg2p15_cayleyMatLift]
  have hzero : wordMatToNeg2p15 (u := u) (fun _ => (0 : Crypto.Word)) = 0 := by
    apply Matrix.ext; intro r c
    apply Negacyclic.coefficients_injective; funext k
    simp [wordMatToNeg2p15, wordPolyToNeg2p15, getPolyBlock2p15, Negacyclic.coefficients_ofCoefficients]
  rw [hzero, smul_zero, add_zero]

/-! ## 2. Single Doubling-Tower Layer Step `acc := acc * (I + 2^j * X) (mod 2^15)` -/

/-- Pure specification of one doubling-tower layer step `acc * (I + 2^j * X) (mod 2^15)`. -/
@[expose] def doublingTowerStepSpec (u j : ℕ)
    (acc X : Fin (u * u * 256) → Crypto.Word) : Fin (u * u * 256) → Crypto.Word :=
  matMul2p15Spec u acc (cayleyMatLift2p15Spec u j X)

theorem wordMatToNeg2p15_doublingTowerStep (u j : ℕ)
    (acc X : Fin (u * u * 256) → Crypto.Word) :
    wordMatToNeg2p15 (doublingTowerStepSpec u j acc X) =
      wordMatToNeg2p15 acc *
        ((1 : Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2 ^ 15)) 256)) +
         ((2 ^ j : ℕ) : ZMod (2 ^ 15)) • wordMatToNeg2p15 X) := by
  unfold doublingTowerStepSpec
  rw [wordMatToNeg2p15_mul, wordMatToNeg2p15_cayleyMatLift]

/-- Executable `Crypto.Lang` procedure performing one doubling-tower layer step:
lifts `g := I + 2^j * X (mod 2^15)`, multiplies `tmp := acc * g (mod 2^15)`, and copies `tmp` into `acc`. -/
@[expose] proc doublingTowerStepProc (u j : ℕ) (hj : j < 64)
    (in X : vec (u * u * 256))
    (var acc : vec (u * u * 256))
    (var g : vec (u * u * 256))
    (var tmp : vec (u * u * 256))
    (var blkA : vec 256)
    (var blkB : vec 256)
    (var prod : vec 256)
    (var accP : vec 256)
    (var tmpP : vec 256)
    using Arity.empty.withCoin.qsig :=
  cayleyMatLift2p15Proc u j hj X g
  matMul2p15Proc u acc g tmp blkA blkB prod accP tmpP
  copyVecProc (u * u * 256) tmp acc

theorem den_doublingTowerStepProc (u j : ℕ) (hj : j < 64)
    (X acc g tmp : Fin (u * u * 256) → Crypto.Word)
    (blkA blkB prod accP tmpP : Fin 256 → Crypto.Word) :
    ∃ g' tmp' blkA' blkB' prod' accP' tmpP',
      ⟦doublingTowerStepProc u j hj⟧ { X } { acc, g, tmp, blkA, blkB, prod, accP, tmpP } =
        .done { acc := doublingTowerStepSpec u j acc X, g := g', tmp := tmp',
                blkA := blkA', blkB := blkB', prod := prod', accP := accP', tmpP := tmpP' } := by
  obtain ⟨blkA', blkB', prod', accP', tmpP', hmul⟩ :=
    den_matMul2p15Proc u acc (cayleyMatLift2p15Spec u j X) tmp blkA blkB prod accP tmpP
  refine ⟨cayleyMatLift2p15Spec u j X, doublingTowerStepSpec u j acc X,
    blkA', blkB', prod', accP', tmpP', ?_⟩
  run_proc [doublingTowerStepProc, den_cayleyMatLift2p15Proc, hmul, den_copyVecProc]
  rfl

/-! ## 3. Full 14-Layer Doubling-Tower Product (`j = 1 .. 14`) -/

/-- Pure 14-layer doubling-tower product `∏_{j=1}^{14} (I + 2^j * X_j) (mod 2^15)`. -/
@[expose] def doublingTowerLift14Spec (u : ℕ)
    (Xs : Fin 14 → Fin (u * u * 256) → Crypto.Word) : Fin (u * u * 256) → Crypto.Word :=
  Fin.foldl 14
    (fun acc (t : Fin 14) => doublingTowerStepSpec u (t.val + 1) acc (Xs t))
    (idMat2p15Spec u)

/-- Exact algebraic theorem: `wordMatToNeg2p15 (doublingTowerLift14Spec u Xs)` equals the
ordered product `∏_{j=1}^{14} (1 + 2^j • wordMatToNeg2p15 (Xs (j-1)))` in
`Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2^15)) 256)`! -/
theorem wordMatToNeg2p15_doublingTowerLift14 (u : ℕ)
    (Xs : Fin 14 → Fin (u * u * 256) → Crypto.Word) :
    wordMatToNeg2p15 (doublingTowerLift14Spec u Xs) =
      Fin.foldl 14
        (fun acc (t : Fin 14) =>
          acc * ((1 : Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2 ^ 15)) 256)) +
                 ((2 ^ (t.val + 1) : ℕ) : ZMod (2 ^ 15)) • wordMatToNeg2p15 (Xs t)))
        (1 : Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2 ^ 15)) 256)) := by
  unfold doublingTowerLift14Spec
  have hgen : ∀ (m : ℕ) (hm : m ≤ 14),
      wordMatToNeg2p15 (Fin.foldl m
        (fun acc (t : Fin m) => doublingTowerStepSpec u (t.val + 1) acc (Xs ⟨t.val, by omega⟩))
        (idMat2p15Spec u)) =
      Fin.foldl m
        (fun acc (t : Fin m) =>
          acc * ((1 : Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2 ^ 15)) 256)) +
                 ((2 ^ (t.val + 1) : ℕ) : ZMod (2 ^ 15)) • wordMatToNeg2p15 (Xs ⟨t.val, by omega⟩)))
        (1 : Matrix (Fin u) (Fin u) (Negacyclic (ZMod (2 ^ 15)) 256)) := by
    intro m; induction m with
    | zero => intro _; exact wordMatToNeg2p15_idMat u
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [wordMatToNeg2p15_doublingTowerStep, ih (by omega)]
  have hfull := hgen 14 le_rfl
  simpa only [Fin.eta] using hfull

/-- Extract layer `k < 14` (`u * u * 256` words) from packed `14 * (u * u * 256)` array `layers`. -/
@[expose] def getLayer2p15 {u : ℕ} (layers : Fin (14 * (u * u * 256)) → Crypto.Word) (k : Fin 14) :
    Fin (u * u * 256) → Crypto.Word :=
  fun idx => layers ⟨k.val * (u * u * 256) + idx.val, by
    have h1 : (k.val + 1) * (u * u * 256) ≤ 14 * (u * u * 256) :=
      Nat.mul_le_mul_right _ k.isLt
    nlinarith [idx.isLt]⟩

/-- Executable `Crypto.Lang` procedure extracting layer `k < 14` from `layers` into `X`. -/
@[expose] proc extractLayer2p15Proc (u k : ℕ) (hk : k < 14)
    (in layers : vec (14 * (u * u * 256)))
    (var X : vec (u * u * 256))
    using Arity.empty.withCoin.qsig :=
  for idx in range (u * u * 256) do
    X[idx] := layers[k * (u * u * 256) + idx]

theorem den_extractLayer2p15Proc (u k : ℕ) (hk : k < 14)
    (layers : Fin (14 * (u * u * 256)) → Crypto.Word)
    (X : Fin (u * u * 256) → Crypto.Word) :
    ⟦extractLayer2p15Proc u k hk⟧ { layers } { X } =
      .done { X := getLayer2p15 layers ⟨k, hk⟩ } := by
  run_proc [extractLayer2p15Proc]
  have h : ∀ (m : ℕ) (hm : m ≤ u * u * 256),
      Fin.foldl m (fun (x : Fin (u * u * 256) → Crypto.Word) (idx : Fin m) =>
        Function.update x ⟨idx.val, by omega⟩
          (layers ⟨k * (u * u * 256) + idx.val, by
            have : (k + 1) * (u * u * 256) ≤ 14 * (u * u * 256) := Nat.mul_le_mul_right _ hk
            nlinarith [idx.isLt]⟩)) X =
      fun j : Fin (u * u * 256) => if j.val < m then getLayer2p15 layers ⟨k, hk⟩ j else X j := by
    intro m; induction m with
    | zero => intro _; funext j; simp
    | succ s ih =>
      intro hs
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      funext j
      by_cases hjs : j = ⟨s, hs⟩
      · subst hjs; simp [getLayer2p15]
      · rw [Function.update_of_ne hjs]
        have hne : j.val ≠ s := fun h => hjs (Fin.ext h)
        by_cases hlt : j.val < s
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have hge : ¬(j.val < s + 1) := by omega
          simp [hlt, hge]
  refine congrArg (fun f => ITree.done (f, ())) ?_
  funext j
  have := congrFun (h (u * u * 256) le_rfl) j
  change Fin.foldl (u * u * 256) (fun (x : Fin (u * u * 256) → Crypto.Word) (idx : Fin (u * u * 256)) =>
      Function.update x idx (layers ⟨k * (u * u * 256) + idx.val, by
        have : (k + 1) * (u * u * 256) ≤ 14 * (u * u * 256) := Nat.mul_le_mul_right _ hk
        nlinarith [idx.isLt]⟩)) X j = getLayer2p15 layers ⟨k, hk⟩ j
  simpa [j.isLt] using this

/-- Executable `Crypto.Lang` procedure computing the full 14-layer doubling-tower product
`∏_{j=1}^{14} (I + 2^j * X_j) (mod 2^15)` from a packed `14`-layer array `layers : vec (14 * (u * u * 256))`. -/
@[expose] proc doublingTowerLift14Proc (u : ℕ)
    (in layers : vec (14 * (u * u * 256)))
    (var acc : vec (u * u * 256))
    (var X : vec (u * u * 256))
    (var g : vec (u * u * 256))
    (var tmp : vec (u * u * 256))
    (var blkA : vec 256)
    (var blkB : vec 256)
    (var prod : vec 256)
    (var accP : vec 256)
    (var tmpP : vec 256)
    using Arity.empty.withCoin.qsig :=
  zeroVecProc (u * u * 256) X
  cayleyMatLift2p15Proc u 0 (by decide) X acc
  extractLayer2p15Proc u 0 (by decide) layers X
  doublingTowerStepProc u 1 (by decide) X acc g tmp blkA blkB prod accP tmpP
  extractLayer2p15Proc u 1 (by decide) layers X
  doublingTowerStepProc u 2 (by decide) X acc g tmp blkA blkB prod accP tmpP
  extractLayer2p15Proc u 2 (by decide) layers X
  doublingTowerStepProc u 3 (by decide) X acc g tmp blkA blkB prod accP tmpP
  extractLayer2p15Proc u 3 (by decide) layers X
  doublingTowerStepProc u 4 (by decide) X acc g tmp blkA blkB prod accP tmpP
  extractLayer2p15Proc u 4 (by decide) layers X
  doublingTowerStepProc u 5 (by decide) X acc g tmp blkA blkB prod accP tmpP
  extractLayer2p15Proc u 5 (by decide) layers X
  doublingTowerStepProc u 6 (by decide) X acc g tmp blkA blkB prod accP tmpP
  extractLayer2p15Proc u 6 (by decide) layers X
  doublingTowerStepProc u 7 (by decide) X acc g tmp blkA blkB prod accP tmpP
  extractLayer2p15Proc u 7 (by decide) layers X
  doublingTowerStepProc u 8 (by decide) X acc g tmp blkA blkB prod accP tmpP
  extractLayer2p15Proc u 8 (by decide) layers X
  doublingTowerStepProc u 9 (by decide) X acc g tmp blkA blkB prod accP tmpP
  extractLayer2p15Proc u 9 (by decide) layers X
  doublingTowerStepProc u 10 (by decide) X acc g tmp blkA blkB prod accP tmpP
  extractLayer2p15Proc u 10 (by decide) layers X
  doublingTowerStepProc u 11 (by decide) X acc g tmp blkA blkB prod accP tmpP
  extractLayer2p15Proc u 11 (by decide) layers X
  doublingTowerStepProc u 12 (by decide) X acc g tmp blkA blkB prod accP tmpP
  extractLayer2p15Proc u 12 (by decide) layers X
  doublingTowerStepProc u 13 (by decide) X acc g tmp blkA blkB prod accP tmpP
  extractLayer2p15Proc u 13 (by decide) layers X
  doublingTowerStepProc u 14 (by decide) X acc g tmp blkA blkB prod accP tmpP

/-- Exact end-to-end denotation of `doublingTowerLift14Proc`: outputs `doublingTowerLift14Spec`! -/
theorem den_doublingTowerLift14Proc (u : ℕ)
    (layers : Fin (14 * (u * u * 256)) → Crypto.Word)
    (acc X g tmp : Fin (u * u * 256) → Crypto.Word)
    (blkA blkB prod accP tmpP : Fin 256 → Crypto.Word) :
    ∃ X' g' tmp' blkA' blkB' prod' accP' tmpP',
      ⟦doublingTowerLift14Proc u⟧ { layers } { acc, X, g, tmp, blkA, blkB, prod, accP, tmpP } =
        .done { acc := doublingTowerLift14Spec u (getLayer2p15 layers),
                X := X', g := g', tmp := tmp',
                blkA := blkA', blkB := blkB', prod := prod', accP := accP', tmpP := tmpP' } := by
  let a0 := cayleyMatLift2p15Spec u 0 (fun _ => (0 : Crypto.Word))
  let a1 := doublingTowerStepSpec u 1 a0 (getLayer2p15 layers ⟨0, by decide⟩)
  let a2 := doublingTowerStepSpec u 2 a1 (getLayer2p15 layers ⟨1, by decide⟩)
  let a3 := doublingTowerStepSpec u 3 a2 (getLayer2p15 layers ⟨2, by decide⟩)
  let a4 := doublingTowerStepSpec u 4 a3 (getLayer2p15 layers ⟨3, by decide⟩)
  let a5 := doublingTowerStepSpec u 5 a4 (getLayer2p15 layers ⟨4, by decide⟩)
  let a6 := doublingTowerStepSpec u 6 a5 (getLayer2p15 layers ⟨5, by decide⟩)
  let a7 := doublingTowerStepSpec u 7 a6 (getLayer2p15 layers ⟨6, by decide⟩)
  let a8 := doublingTowerStepSpec u 8 a7 (getLayer2p15 layers ⟨7, by decide⟩)
  let a9 := doublingTowerStepSpec u 9 a8 (getLayer2p15 layers ⟨8, by decide⟩)
  let a10 := doublingTowerStepSpec u 10 a9 (getLayer2p15 layers ⟨9, by decide⟩)
  let a11 := doublingTowerStepSpec u 11 a10 (getLayer2p15 layers ⟨10, by decide⟩)
  let a12 := doublingTowerStepSpec u 12 a11 (getLayer2p15 layers ⟨11, by decide⟩)
  let a13 := doublingTowerStepSpec u 13 a12 (getLayer2p15 layers ⟨12, by decide⟩)
  obtain ⟨g1, t1, ba1, bb1, p1, ap1, tp1, h1⟩ := den_doublingTowerStepProc u 1 (by decide) (getLayer2p15 layers ⟨0, by decide⟩) a0 g tmp blkA blkB prod accP tmpP
  obtain ⟨g2, t2, ba2, bb2, p2, ap2, tp2, h2⟩ := den_doublingTowerStepProc u 2 (by decide) (getLayer2p15 layers ⟨1, by decide⟩) a1 g1 t1 ba1 bb1 p1 ap1 tp1
  obtain ⟨g3, t3, ba3, bb3, p3, ap3, tp3, h3⟩ := den_doublingTowerStepProc u 3 (by decide) (getLayer2p15 layers ⟨2, by decide⟩) a2 g2 t2 ba2 bb2 p2 ap2 tp2
  obtain ⟨g4, t4, ba4, bb4, p4, ap4, tp4, h4⟩ := den_doublingTowerStepProc u 4 (by decide) (getLayer2p15 layers ⟨3, by decide⟩) a3 g3 t3 ba3 bb3 p3 ap3 tp3
  obtain ⟨g5, t5, ba5, bb5, p5, ap5, tp5, h5⟩ := den_doublingTowerStepProc u 5 (by decide) (getLayer2p15 layers ⟨4, by decide⟩) a4 g4 t4 ba4 bb4 p4 ap4 tp4
  obtain ⟨g6, t6, ba6, bb6, p6, ap6, tp6, h6⟩ := den_doublingTowerStepProc u 6 (by decide) (getLayer2p15 layers ⟨5, by decide⟩) a5 g5 t5 ba5 bb5 p5 ap5 tp5
  obtain ⟨g7, t7, ba7, bb7, p7, ap7, tp7, h7⟩ := den_doublingTowerStepProc u 7 (by decide) (getLayer2p15 layers ⟨6, by decide⟩) a6 g6 t6 ba6 bb6 p6 ap6 tp6
  obtain ⟨g8, t8, ba8, bb8, p8, ap8, tp8, h8⟩ := den_doublingTowerStepProc u 8 (by decide) (getLayer2p15 layers ⟨7, by decide⟩) a7 g7 t7 ba7 bb7 p7 ap7 tp7
  obtain ⟨g9, t9, ba9, bb9, p9, ap9, tp9, h9⟩ := den_doublingTowerStepProc u 9 (by decide) (getLayer2p15 layers ⟨8, by decide⟩) a8 g8 t8 ba8 bb8 p8 ap8 tp8
  obtain ⟨g10, t10, ba10, bb10, p10, ap10, tp10, h10⟩ := den_doublingTowerStepProc u 10 (by decide) (getLayer2p15 layers ⟨9, by decide⟩) a9 g9 t9 ba9 bb9 p9 ap9 tp9
  obtain ⟨g11, t11, ba11, bb11, p11, ap11, tp11, h11⟩ := den_doublingTowerStepProc u 11 (by decide) (getLayer2p15 layers ⟨10, by decide⟩) a10 g10 t10 ba10 bb10 p10 ap10 tp10
  obtain ⟨g12, t12, ba12, bb12, p12, ap12, tp12, h12⟩ := den_doublingTowerStepProc u 12 (by decide) (getLayer2p15 layers ⟨11, by decide⟩) a11 g11 t11 ba11 bb11 p11 ap11 tp11
  obtain ⟨g13, t13, ba13, bb13, p13, ap13, tp13, h13⟩ := den_doublingTowerStepProc u 13 (by decide) (getLayer2p15 layers ⟨12, by decide⟩) a12 g12 t12 ba12 bb12 p12 ap12 tp12
  obtain ⟨g14, t14, ba14, bb14, p14, ap14, tp14, h14⟩ := den_doublingTowerStepProc u 14 (by decide) (getLayer2p15 layers ⟨13, by decide⟩) a13 g13 t13 ba13 bb13 p13 ap13 tp13
  refine ⟨getLayer2p15 layers ⟨13, by decide⟩, g14, t14, ba14, bb14, p14, ap14, tp14, ?_⟩
  have hmap : ∀ {α β : Type} (f : α → β) (x : α),
      ITree.map (S := Arity.empty.withCoin.qsig.effects) f (ITree.done x) = ITree.done (f x) := fun _ _ => rfl
  have hbind : ∀ {α β : Type} (x : α) (f : α → ITree Arity.empty.withCoin.qsig.effects β),
      ITree.bind (ITree.done x) f = f x := fun _ _ => rfl
  run_proc [doublingTowerLift14Proc, den_zeroVecProc, den_cayleyMatLift2p15Proc,
    den_extractLayer2p15Proc]
  dsimp only [a0] at h1
  rw [h1, hbind]
  rw [h2, hbind]
  rw [h3, hbind]
  rw [h4, hbind]
  rw [h5, hbind]
  rw [h6, hbind]
  rw [h7, hbind]
  rw [h8, hbind]
  rw [h9, hbind]
  rw [h10, hbind]
  rw [h11, hbind]
  rw [h12, hbind]
  rw [h13, hbind]
  rw [h14, hmap]
  rfl

end QL.MLKEMn256

end
