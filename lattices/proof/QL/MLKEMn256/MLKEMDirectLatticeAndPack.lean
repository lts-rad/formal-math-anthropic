/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectFiltration
import QL.Tactic.Kernel.Le

/-!
# Runtime Lattice-Basis Builder & Quantum-Input Bit-Packer in `Crypto.Lang`

Constructs the runtime `(A_mat, t_vec)`-driven bridge between Stage 1 (`mlkemParsePubKeyQProc`),
Piece A (`compileLoadedPlacedEpisode`), and Pieces B+C+D (`mlkemFiltDecodeStage134Body`):

1. **`mlkemBuildTargetQProc m`**: builds the `(m + m)`-entry target vector `target = (0, t_vec)`
   directly from `t_vec : vec m` (instantiated at `m = d * 256`).
2. **`mlkemBuildBasisQProc d`**: builds the `(2*d*256) × (2*d*256)` MLWE lattice basis
   `B0 = [[3329·I, 0], [A_rot, I]]` directly from `A_mat`.
3. **`mlkemPackPubKeyBitsQProc d`**: unpacks all `(d * (d * 256) + d * 256)` 12-bit coefficients
   of `(A_mat, t_vec)` into `(d * (d * 256) + d * 256) * 12` 1-bit words (`0` or `1`) ready for
   `compileLoadedPlacedEpisode` (`MLKEMDirectQuantumEpisode.lean`).
4. **`den_mlkemBuildTargetQProc` & `den_mlkemPackPubKeyBitsQProc`**: exact denotational
   semantics matching `buildLatticeTarget64` and `packPubKeyBits64`.
5. **`mlkemStage1LatticePack_cost_bounds`**: `kernel_le`-verified concrete `overhead + cost`
   bounds across ML-KEM-512, ML-KEM-768, and ML-KEM-1024.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang

/-! ## 1. Pure Specifications -/

/-- Number of 1-bit classical input words encoding `(A_mat, t_vec)` for rank `d`
(`12` bits per `ℤ/3329ℤ` coefficient): `18,432` (512), `36,864` (768), `61,440` (1024). -/
@[expose] abbrev mlkemPubKeyBitLen (d : ℕ) : ℕ :=
  (d * (d * 256) + d * 256) * 12

/-- Pure `(m + m)`-entry target vector `target = (0, t_vec)`. -/
@[expose] def buildLatticeTarget64 (m : ℕ) (t_vec : Fin m → Crypto.Word) :
    Fin (m + m) → Crypto.Word :=
  fun idx =>
    if h : idx.val < m then 0
    else t_vec ⟨idx.val - m, by omega⟩

/-- Pure 1-bit unpacking of `(A_mat, t_vec)` into `(d * (d * 256) + d * 256) * 12` words (`0` or `1`). -/
@[expose] def packPubKeyBits64 (d : ℕ)
    (A_mat : Fin (d * (d * 256)) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word) :
    Fin (mlkemPubKeyBitLen d) → Crypto.Word :=
  fun idx =>
    let coeffIdx := idx.val / 12
    let bitIdx := idx.val % 12
    if h : coeffIdx < d * (d * 256) then
      (A_mat ⟨coeffIdx, h⟩ >>> bitIdx) &&& 1
    else
      (t_vec ⟨coeffIdx - d * (d * 256), by
        have hlt := idx.isLt
        dsimp only [mlkemPubKeyBitLen] at hlt
        omega⟩ >>> bitIdx) &&& 1

/-! ## 2. Executable `Crypto.Lang` Procedures -/

/-- Executable `Crypto.Lang` procedure building the `(m + m)`-entry target vector
`target = (0, t_vec)` directly from `t_vec`. -/
@[expose] proc mlkemBuildTargetQProc (m : ℕ)
    (in t_vec : vec m)
    (var target : vec (m + m))
    using Arity.empty.withCoin.qsig :=
  for i in range m do
    target[i] := 0
    target[i + m] := t_vec[i]

/-- Executable `Crypto.Lang` procedure writing the `(2*(d*256)) × (2*(d*256))` MLWE lattice basis
`B0 = [[3329·I, 0], [A_rot, I]]` directly from `A_mat`. -/
@[expose] proc mlkemBuildBasisQProc (d : ℕ)
    (in A_mat : vec (d * (d * 256)))
    (var B0 : vec ((2 * (d * 256)) * (2 * (d * 256))))
    using Arity.empty.withCoin.qsig :=
  for idx in range ((2 * (d * 256)) * (2 * (d * 256))) do
    B0[idx] := 0
  for k in range (d * 256) do
    B0[k * (2 * (d * 256)) + k] := 3329
    B0[(k + d * 256) * (2 * (d * 256)) + (k + d * 256)] := 1
  for i in range d do
    for j in range d do
      for r in range 256 do
        for c in range 256 do
          let row := i * 256 + r + d * 256
          let col := j * 256 + c
          let aVal := A_mat[i * (d * 256) + j * 256 + (256 + r - c) % 256]
          if c <= r then
            B0[row * (2 * (d * 256)) + col] := aVal
          else
            B0[row * (2 * (d * 256)) + col] := 0 - aVal

/-- Executable `Crypto.Lang` procedure unpacking `(A_mat, t_vec)` into
`(d * (d * 256) + d * 256) * 12` 1-bit words (`0` or `1`) ready for `compileLoadedPlacedEpisode`. -/
@[expose] proc mlkemPackPubKeyBitsQProc (d : ℕ)
    (in A_mat : vec (d * (d * 256)))
    (in t_vec : vec (d * 256))
    (var bits : vec (mlkemPubKeyBitLen d))
    using Arity.empty.withCoin.qsig :=
  for k in range (d * (d * 256)) do
    for b in range 12 do
      bits[k * 12 + b] := (A_mat[k] >>> b) &&& 1
  for k in range (d * 256) do
    for b in range 12 do
      bits[(k + d * (d * 256)) * 12 + b] := (t_vec[k] >>> b) &&& 1

/-- Composed Stage 1 + lattice basis/target builder + 1-bit quantum-input packer body. -/
@[expose] proc mlkemStage1LatticePackBody (d : ℕ) (hd : 1 ≤ d)
    (in pk : vec (mlkemFullPubKeyWords d))
    (var bits : vec (mlkemPubKeyBitLen d))
    using Arity.empty.withCoin.qsig :=
  var A_mat : vec (d * (d * 256))
  var t_vec : vec (d * 256)
  var B0 : vec ((2 * (d * 256)) * (2 * (d * 256)))
  var target : vec (d * 256 + d * 256)
  mlkemParsePubKeyQProc d hd pk A_mat t_vec
  mlkemBuildBasisQProc d A_mat B0
  mlkemBuildTargetQProc (d * 256) t_vec target
  mlkemPackPubKeyBitsQProc d A_mat t_vec bits

/-- Closed `Crypto.Lang.Main` wrapper for `mlkemStage1LatticePackBody`. -/
@[expose] def mlkemStage1LatticePackMain (d : ℕ) (hd : 1 ≤ d) :
    Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [] (mlkemPubKeyBitLen d) where
  layout := layout%
  body := mlkemStage1LatticePackBody d hd
  result := place% (var bits) => bits

/-! ## 3. Exact Denotational Proofs -/

theorem den_mlkemBuildTargetQProc (m : ℕ)
    (t_vec : Fin m → Crypto.Word)
    (target : Fin (m + m) → Crypto.Word) :
    ⟦mlkemBuildTargetQProc m⟧ { t_vec } { target } =
      .done { target := buildLatticeTarget64 m t_vec } := by
  run_proc [mlkemBuildTargetQProc]
  have hfold : ∀ (k : ℕ) (hk : k ≤ m),
      (∀ idx : Fin (m + m), idx.val < k →
        (Fin.foldl k (fun acc (i : Fin k) =>
          Function.update (Function.update acc ⟨i.val, by omega⟩ (0 : Crypto.Word))
            ⟨i.val + m, by omega⟩ (t_vec ⟨i.val, by omega⟩)) target) idx = 0) ∧
      (∀ idx : Fin (m + m), m ≤ idx.val → idx.val < k + m →
        (Fin.foldl k (fun acc (i : Fin k) =>
          Function.update (Function.update acc ⟨i.val, by omega⟩ (0 : Crypto.Word))
            ⟨i.val + m, by omega⟩ (t_vec ⟨i.val, by omega⟩)) target) idx =
          t_vec ⟨idx.val - m, by omega⟩) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h1 h2 => by omega⟩
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_last, Fin.val_castSucc]
      constructor
      · intro idx hlt
        have hne1 : idx ≠ ⟨k + m, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Function.update_of_ne hne1]
        by_cases heq : idx.val = k
        · have hidx : idx = ⟨k, by omega⟩ := Fin.ext heq
          rw [hidx, Function.update_self]
        · have hne0 : idx ≠ ⟨k, by omega⟩ := fun h => heq (congrArg Fin.val h)
          rw [Function.update_of_ne hne0]
          exact ih0 idx (by omega)
      · intro idx hge hlt
        by_cases heq : idx.val = k + m
        · have hidx : idx = ⟨k + m, by omega⟩ := Fin.ext heq
          rw [hidx, Function.update_self]
          congr 1; apply Fin.ext; dsimp; omega
        · have hne1 : idx ≠ ⟨k + m, by omega⟩ := fun h => heq (congrArg Fin.val h)
          have hne0 : idx ≠ ⟨k, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [Function.update_of_ne hne1, Function.update_of_ne hne0]
          exact ih1 idx hge (by omega)
  obtain ⟨h0, h1⟩ := hfold m le_rfl
  refine congrArg (fun f => ITree.done (f, ())) (funext fun idx => ?_)
  simp only [buildLatticeTarget64]
  split_ifs with hlt
  · exact h0 idx hlt
  · exact h1 idx (by omega) (by omega)

theorem den_mlkemPackPubKeyBitsQProc (d : ℕ)
    (A_mat : Fin (d * (d * 256)) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word)
    (bits : Fin (mlkemPubKeyBitLen d) → Crypto.Word) :
    ⟦mlkemPackPubKeyBitsQProc d⟧ { A_mat, t_vec } { bits } =
      .done { bits := packPubKeyBits64 d A_mat t_vec } := by
  run_proc [mlkemPackPubKeyBitsQProc]
  have hinner : ∀ (base : ℕ) (hb : base + 12 ≤ mlkemPubKeyBitLen d)
      (w : Crypto.Word) (cur : Fin (mlkemPubKeyBitLen d) → Crypto.Word)
      (idx : Fin (mlkemPubKeyBitLen d)),
      (Fin.foldl 12 (fun acc (b : Fin 12) =>
        Function.update acc ⟨base + b.val, by omega⟩ ((w >>> (b.val : ℕ)) &&& 1)) cur) idx =
      if base ≤ idx.val ∧ idx.val < base + 12 then
        (w >>> (idx.val - base)) &&& 1
      else cur idx := by
    intro base hb w cur
    have hstep : ∀ (n : ℕ) (hn : n ≤ 12) (idx : Fin (mlkemPubKeyBitLen d)),
        (Fin.foldl n (fun acc (b : Fin n) =>
          Function.update acc ⟨base + b.val, by omega⟩ ((w >>> (b.val : ℕ)) &&& 1)) cur) idx =
        if base ≤ idx.val ∧ idx.val < base + n then
          (w >>> (idx.val - base)) &&& 1
        else cur idx := by
      intro n hn
      induction n with
      | zero =>
        intro idx
        simp [Fin.foldl_zero]
      | succ n ih =>
        intro idx
        rw [Fin.foldl_succ_last]
        simp only [Fin.val_last, Fin.val_castSucc]
        by_cases heq : idx.val = base + n
        · have hidx : idx = ⟨base + n, by omega⟩ := Fin.ext heq
          rw [hidx, Function.update_self]
          have hcond : base ≤ base + n ∧ base + n < base + (n + 1) := by omega
          simp [hcond]
        · have hne : idx ≠ ⟨base + n, by omega⟩ := fun h => heq (congrArg Fin.val h)
          rw [Function.update_of_ne hne, ih (by omega) idx]
          have hiff : (base ≤ idx.val ∧ idx.val < base + n) ↔
              (base ≤ idx.val ∧ idx.val < base + (n + 1)) := by omega
          simp [hiff]
    exact hstep 12 le_rfl
  have hloopA : ∀ (k : ℕ) (hk : k ≤ d * (d * 256)) (idx : Fin (mlkemPubKeyBitLen d)),
      (Fin.foldl k (fun acc (j : Fin k) =>
        Fin.foldl 12 (fun acc' (b : Fin 12) =>
          Function.update acc' ⟨j.val * 12 + b.val, by
            dsimp only [mlkemPubKeyBitLen]; omega⟩
            ((A_mat ⟨j.val, by omega⟩ >>> (b.val : ℕ)) &&& 1)) acc) bits) idx =
      if h : idx.val < k * 12 then
        (A_mat ⟨idx.val / 12, by omega⟩ >>> (idx.val % 12)) &&& 1
      else bits idx := by
    intro k hk
    induction k with
    | zero => intro idx; simp [Fin.foldl_zero]
    | succ k ih =>
      intro idx
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [hinner (k * 12) (by dsimp only [mlkemPubKeyBitLen]; omega)]
      by_cases hc : k * 12 ≤ idx.val ∧ idx.val < k * 12 + 12
      · simp only [hc, ↓reduceIte]
        have hlt : idx.val < (k + 1) * 12 := by omega
        have hdiv : idx.val / 12 = k := by omega
        have hmod : idx.val % 12 = idx.val - k * 12 := by omega
        simp [hlt, hdiv, hmod]
      · simp only [hc]
        rw [ih (by omega) idx]
        have hiff : idx.val < k * 12 ↔ idx.val < (k + 1) * 12 := by omega
        by_cases hlt : idx.val < k * 12
        · have hlt2 : idx.val < (k + 1) * 12 := hiff.1 hlt
          simp [hlt, hlt2]
        · have hlt2 : ¬(idx.val < (k + 1) * 12) := mt hiff.2 hlt
          simp [hlt, hlt2]
  have hloopT : ∀ (start : Fin (mlkemPubKeyBitLen d) → Crypto.Word)
      (k : ℕ) (hk : k ≤ d * 256) (idx : Fin (mlkemPubKeyBitLen d)),
      (Fin.foldl k (fun acc (j : Fin k) =>
        Fin.foldl 12 (fun acc' (b : Fin 12) =>
          Function.update acc' ⟨(j.val + d * (d * 256)) * 12 + b.val, by
            dsimp only [mlkemPubKeyBitLen]; omega⟩
            ((t_vec ⟨j.val, by omega⟩ >>> (b.val : ℕ)) &&& 1)) acc) start) idx =
      if h : d * (d * 256) * 12 ≤ idx.val ∧ idx.val < (k + d * (d * 256)) * 12 then
        (t_vec ⟨idx.val / 12 - d * (d * 256), by omega⟩ >>> (idx.val % 12)) &&& 1
      else start idx := by
    intro start k hk
    induction k with
    | zero =>
      intro idx
      simp [Fin.foldl_zero]
    | succ k ih =>
      intro idx
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [hinner ((k + d * (d * 256)) * 12) (by dsimp only [mlkemPubKeyBitLen]; omega)]
      by_cases hc : (k + d * (d * 256)) * 12 ≤ idx.val ∧ idx.val < (k + d * (d * 256)) * 12 + 12
      · simp only [hc, ↓reduceIte]
        have hcond : d * (d * 256) * 12 ≤ idx.val ∧ idx.val < (k + 1 + d * (d * 256)) * 12 := by omega
        have hdiv : idx.val / 12 - d * (d * 256) = k := by omega
        have hmod : idx.val % 12 = idx.val - (k + d * (d * 256)) * 12 := by omega
        simp [hcond, hdiv, hmod]
      · simp only [hc]
        rw [ih (by omega) idx]
        have hiff : (d * (d * 256) * 12 ≤ idx.val ∧ idx.val < (k + d * (d * 256)) * 12) ↔
            (d * (d * 256) * 12 ≤ idx.val ∧ idx.val < (k + 1 + d * (d * 256)) * 12) := by omega
        by_cases h1 : d * (d * 256) * 12 ≤ idx.val ∧ idx.val < (k + d * (d * 256)) * 12
        · have h2 := hiff.1 h1; simp [h1, h2]
        · have h2 := mt hiff.2 h1; simp [h1, h2]
  refine congrArg (fun f => ITree.done (f, ())) (funext fun idx => ?_)
  have hT := hloopT
    (Fin.foldl (d * (d * 256))
      (fun acc (j : Fin (d * (d * 256))) =>
        Fin.foldl 12 (fun acc' (b : Fin 12) =>
          Function.update acc' ⟨j.val * 12 + b.val, by
            dsimp only [mlkemPubKeyBitLen]; omega⟩
            ((A_mat j >>> (b.val : ℕ)) &&& 1)) acc) bits)
    (d * 256) le_rfl idx
  have hA := hloopA (d * (d * 256)) le_rfl idx
  simp only [Fin.eta] at hT hA
  refine (hT.trans ?_)
  rw [hA]
  simp only [packPubKeyBits64]
  have hlt := idx.isLt
  dsimp only [mlkemPubKeyBitLen] at hlt
  by_cases hc : idx.val / 12 < d * (d * 256)
  · have h1 : ¬(d * (d * 256) * 12 ≤ idx.val ∧ idx.val < (d * 256 + d * (d * 256)) * 12) := by omega
    have h2 : idx.val < d * (d * 256) * 12 := by omega
    simp [h1, h2, hc]
  · have h1 : d * (d * 256) * 12 ≤ idx.val ∧ idx.val < (d * 256 + d * (d * 256)) * 12 := by omega
    simp [h1, hc]

/-! ## 4. `kernel_le`-Verified Concrete Cost Bounds -/

/-- `kernel_le`-verified concrete `overhead + cost` bounds for Stage 1 + lattice basis/target
builder + 1-bit quantum-input packer across all three FIPS 203 ML-KEM parameter sets:
- **ML-KEM-512** (`d = 2`): `< 2 ^ 27`
- **ML-KEM-768** (`d = 3`): `< 2 ^ 28`
- **ML-KEM-1024** (`d = 4`): `< 2 ^ 29` -/
theorem mlkemStage1LatticePack_cost_bounds :
    (mlkemStage1LatticePackMain 2 (by decide)).code.overhead +
      (mlkemStage1LatticePackMain 2 (by decide)).cost Arity.empty.withCoin.prices ≤ 2 ^ 27 ∧
    (mlkemStage1LatticePackMain 3 (by decide)).code.overhead +
      (mlkemStage1LatticePackMain 3 (by decide)).cost Arity.empty.withCoin.prices ≤ 2 ^ 28 ∧
    (mlkemStage1LatticePackMain 4 (by decide)).code.overhead +
      (mlkemStage1LatticePackMain 4 (by decide)).cost Arity.empty.withCoin.prices ≤ 2 ^ 29 := by
  refine ⟨?_, ?_, ?_⟩ <;> kernel_le

end QL.MLKEMn256
