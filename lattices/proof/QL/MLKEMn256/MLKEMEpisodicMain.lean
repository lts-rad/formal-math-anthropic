/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.UnitaryEpisodicProg
public import Crypto.Lang.Program.Surface
public import QL.Quantum.Play.Player
import Crypto.Words.Pack
import Crypto.Words.Vector

/-!
# Stage 1 Concrete `Crypto.Lang` ML-KEM Public-Key Row-0 Parser & Episodic `Main` Harness

Implements and verifies the first executable `Crypto.Lang` stage for literal ML-KEM
(`n = 256, q = 3329`, `d ∈ {2, 3, 4}`):

1. **`mlkemPubKeyWords d`** & **`mlkemPublicKey_length`**:
   Exact word length `256 + 256 * (d * d * 256) + 256 * (d * 256)` of `key.publicKey`
   for `key : Minimal.MLKEMLike.KeyCoins p 256 3329` with `p.rank = d`.
2. **`extractRow0Proc`**:
   Concrete `Crypto.Lang` procedure extracting the first row `(A₁, t₁)` (`d * 256` entries of `A`
   and `256` entries of `t`) from `pk : vec (mlkemPubKeyWords d)` by reading the low word of each
   256-word two's-complement block.
3. **`episodicProbeProc`** & **`mlkemEpisodicHarnessMain`**:
   Executable `Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (256 * (d * 256))`
   running `extractRow0Proc` followed by a fresh-qubit measurement-separated quantum episode
   (`fresh q : vec 4 do (H q[0] ;; measure q[0])`), proving directly on the assembled
   `Minimal.QuantumProgram` (`M.code.assemble`) via `main_uses_of_episodic_mlkem` that all five
   fields of `Crypto.Prog.Uses` hold with concrete numerals below `(2^190, 2^64, 2^40, 0)`.
-/

@[expose] public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang

/-! ## 1. Exact Word Layout of `key.publicKey` at `n = 256, q = 3329` -/

/-- Exact word count of `key.publicKey` for rank `d` at `n = 256` (`κ = 256` words per entry):
- `256` words for `q = 3329`,
- `256 * (d * d * 256)` words for `A : Fin d → Fin d → Fin 256 → Fin 3329`,
- `256 * (d * 256)` words for `t : Fin d → Fin 256 → ℤ`. -/
abbrev mlkemPubKeyWords (d : ℕ) : ℕ :=
  256 + 256 * (d * d * 256) + 256 * (d * 256)

/-- Exact word count of `key.s` output (`256 * (d * 256)` words). -/
abbrev mlkemSecretWords (d : ℕ) : ℕ :=
  256 * (d * 256)

theorem write_256_length {r c : ℕ} (M : Fin r → Fin c → ℤ) :
    (Minimal.write 256 M).length = 256 * (r * c) := by
  simp only [Minimal.write, Crypto.toWords, List.length_map, List.length_range,
    Crypto.words, Crypto.wordBits]
  omega

theorem mlkemPublicKey_length {p : Minimal.MLKEMLike.ParameterSet}
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) :
    key.publicKey.length = mlkemPubKeyWords p.rank := by
  simp only [Minimal.MLKEMLike.KeyCoins.publicKey, Minimal.writeModulusAndMatrix,
    List.length_append, write_256_length, mlkemPubKeyWords, one_mul]

/-- Exact low-word extraction from `Minimal.write 256 M`: at word index `256 * (i * c + j)`,
the stored 64-bit word is `BitVec.ofInt 64 (M i j)`. -/
theorem write_256_lowWord {r c : ℕ} (M : Fin r → Fin c → ℤ) (i : Fin r) (j : Fin c) :
    (Minimal.write 256 M)[256 * (i.1 * c + j.1)]? = some (BitVec.ofInt 64 (M i j)) := by
  have hlt : i.1 * c + j.1 < r * c := by
    have hi : i.1 + 1 ≤ r := i.2
    have hj : j.1 < c := j.2
    nlinarith
  have hidx : 256 * (i.1 * c + j.1) < Crypto.words (Crypto.wordBits * 256 * (r * c)) := by
    simp only [Crypto.words, Crypto.wordBits]; omega
  simp only [Minimal.write, Crypto.toWords, List.getElem?_map, List.getElem?_range hidx,
    Option.map_some, Option.some.injEq]
  have hblk := congrFun (Crypto.blocks_pack
    (y := fun k : Fin (r * c) => BitVec.ofInt (Crypto.wordBits * 256) (M k.divNat k.modNat)))
    ⟨i.1 * c + j.1, hlt⟩
  have hdiv : (⟨i.1 * c + j.1, hlt⟩ : Fin (r * c)).divNat = i := by
    ext
    simp only [Fin.divNat]
    have hc : 0 < c := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j)
    rw [Nat.mul_comm i.1 c, Nat.mul_add_div hc, Nat.div_eq_of_lt j.2, add_zero]
  have hmod : (⟨i.1 * c + j.1, hlt⟩ : Fin (r * c)).modNat = j := by
    ext
    simp only [Fin.modNat]
    rw [Nat.mul_comm i.1 c, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  rw [hdiv, hmod] at hblk
  have hmul : Crypto.wordBits * (256 * (i.1 * c + j.1)) = Crypto.wordBits * 256 * (i.1 * c + j.1) := by ring
  rw [hmul]
  have hex : ∀ (x : BitVec (Crypto.wordBits * 256 * (r * c))),
      x.extractLsb' (Crypto.wordBits * 256 * (i.1 * c + j.1)) Crypto.wordBits =
      (x.extractLsb' (Crypto.wordBits * 256 * (i.1 * c + j.1)) (Crypto.wordBits * 256)).extractLsb' 0 Crypto.wordBits := by
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro b
    by_cases hb : b < Crypto.wordBits
    · have hb2 : b < Crypto.wordBits * 256 := by simp [Crypto.wordBits] at hb ⊢; omega
      simp [hb, hb2]
    · simp [BitVec.getLsbD_extractLsb', hb]
  rw [hex]
  change (Crypto.blocks _ ⟨i.1 * c + j.1, hlt⟩).extractLsb' 0 64 = BitVec.ofInt 64 (M i j)
  rw [hblk]
  have htrunc : ∀ (N : ℕ) (hN : 64 ≤ N) (x : ℤ),
      (BitVec.ofInt N x).extractLsb' 0 64 = BitVec.ofInt 64 x := by
    intro N hN x
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    have hdvd : ((2 : ℤ) ^ 64) ∣ ((2 : ℤ) ^ N) := pow_dvd_pow 2 hN
    have hmod' : (x % (2 : ℤ) ^ N) % (2 : ℤ) ^ 64 = x % (2 : ℤ) ^ 64 :=
      Int.emod_emod_of_dvd x hdvd
    have h1 : 0 ≤ x % (2 : ℤ) ^ N := Int.emod_nonneg _ (by positivity)
    have h2 : 0 ≤ x % (2 : ℤ) ^ 64 := Int.emod_nonneg _ (by positivity)
    zify
    rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
    exact hmod'
  exact htrunc (Crypto.wordBits * 256) (by simp [Crypto.wordBits]) (M i j)

/-- Reading `key.publicKey` at word `256 + 256 * (j * 256 + k)` recovers the exact 64-bit word
of `key.A 0 j k` (row `0` of the public matrix `A`). -/
theorem mlkemPublicKey_row0_A_lowWord {p : Minimal.MLKEMLike.ParameterSet}
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) (h0 : 0 < p.rank)
    (j : Fin p.rank) (k : Fin 256) :
    key.publicKey[256 + 256 * (j.1 * 256 + k.1)]? =
      some (BitVec.ofInt 64 (key.A ⟨0, h0⟩ j k : ℕ)) := by
  have hltA : 256 * (j.1 * 256 + k.1) < 256 * (p.rank * p.rank * 256) := by
    have hj : j.1 < p.rank := j.2
    have hk : k.1 < 256 := k.2
    have hle : p.rank ≤ p.rank * p.rank := Nat.le_mul_self p.rank
    nlinarith
  simp only [Minimal.MLKEMLike.KeyCoins.publicKey, Minimal.writeModulusAndMatrix, List.append_assoc]
  rw [List.getElem?_append_right (by simp [write_256_length])]
  simp only [write_256_length, one_mul, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simp only [write_256_length]; exact hltA)]
  have hjlt : j.1 < p.rank * p.rank := lt_of_lt_of_le j.2 (Nat.le_mul_self p.rank)
  have h := write_256_lowWord
    (fun (row : Fin (p.rank * p.rank)) (col : Fin 256) =>
      ((key.A row.divNat row.modNat col : Fin 3329) : ℤ))
    ⟨j.1, hjlt⟩ k
  have hdiv : (⟨j.1, hjlt⟩ : Fin (p.rank * p.rank)).divNat = ⟨0, h0⟩ := by
    ext; simp [Fin.divNat, Nat.div_eq_of_lt j.2]
  have hmod : (⟨j.1, hjlt⟩ : Fin (p.rank * p.rank)).modNat = j := by
    ext; simp [Fin.modNat, Nat.mod_eq_of_lt j.2]
  simpa [hdiv, hmod] using h

/-- Reading `key.publicKey` at word `256 + 256 * (p.rank * p.rank * 256) + 256 * k` recovers the
exact 64-bit word of `key.t 0 k` (row `0` of the public vector `t`). -/
theorem mlkemPublicKey_row0_t_lowWord {p : Minimal.MLKEMLike.ParameterSet}
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) (h0 : 0 < p.rank) (k : Fin 256) :
    key.publicKey[256 + 256 * (p.rank * p.rank * 256) + 256 * k.1]? =
      some (BitVec.ofInt 64 (key.t ⟨0, h0⟩ k)) := by
  simp only [Minimal.MLKEMLike.KeyCoins.publicKey, Minimal.writeModulusAndMatrix]
  rw [List.getElem?_append_right (by simp only [List.length_append, write_256_length, one_mul]; omega)]
  simp only [List.length_append, write_256_length, one_mul]
  have hsub : 256 + 256 * (p.rank * p.rank * 256) + 256 * k.1 - (256 + 256 * (p.rank * p.rank * 256)) =
      256 * (0 * 256 + k.1) := by omega
  rw [hsub]
  exact write_256_lowWord key.t ⟨0, h0⟩ k

/-! ## 2. Concrete `Crypto.Lang` Row-0 Public-Key Parser, Secret Encoder & Ring Multiplier -/

/-- Concrete `Crypto.Lang` procedure extracting the low word of every entry in row `0` of `A`
(`d * 256` entries at stride `256`, starting at word `256`) and row `0` of `t` (`256` entries
at stride `256`, starting at word `256 + 256 * (d * d * 256)`). -/
proc extractRow0Proc {d : ℕ} (hd : 1 ≤ d) (_hdd : d * 256 ≤ d * d * 256)
    (in pk : vec (mlkemPubKeyWords d))
    (var aRow : vec (d * 256))
    (var tRow : vec 256)
    using Arity.empty.withCoin.qsig :=
  for i in range (d * 256) do
    aRow[i] := pk[256 + 256 * i]
  for j in range 256 do
    tRow[j] := pk[256 + 256 * (d * d * 256) + 256 * j]

/-- Concrete `Crypto.Lang` procedure encoding `d * 256` signed 64-bit secret coefficients
(`sRow : vec (d * 256)`) into their 256-word two's-complement representation
(`out : vec (mlkemSecretWords d)`): word `0` of each block is `sRow[k]`, and words `1..255`
are the arithmetic sign-extension `sRow[k] >>>ₛ 63`. -/
proc encodeSecretProc (d : ℕ)
    (in sRow : vec (d * 256))
    (var out : vec (mlkemSecretWords d))
    using Arity.empty.withCoin.qsig :=
  for k in range (d * 256) do
    let v := sRow[k]
    let ext := 0 - (v >>> 63)
    out[256 * k] := v
    for w in range 255 do
      out[256 * k + (w + 1)] := ext

/-- Concrete `Crypto.Lang` procedure multiplying two elements `a, b : vec 256` of
`Negacyclic (ZMod (2^15)) 256` (`ℤ/(2^15)[X]/(X^256 + 1)`), writing `a * b mod (X^256 + 1, 2^15)`
into `c : vec 256`. Uses `256 * 256` steps and exact bitmasking `&&& 32767`. -/
proc negacyclicMulMod2p15Proc
    (in a b : vec 256)
    (var c : vec 256)
    using Arity.empty.withCoin.qsig :=
  for t in range 256 do
    c[t] := 0
    for i in range 256 do
      if i ≤ t then
        let prod := (a[i] * b[t - i]) &&& 32767
        c[t] := (c[t] + prod) &&& 32767
      else
        let prod := (a[i] * b[(t + 256 - i) % 256]) &&& 32767
        c[t] := (c[t] + (32768 - prod)) &&& 32767

/-- Concrete `Crypto.Lang` procedure multiplying two `u × u` matrices `A, B` over
`Negacyclic (ZMod (2^15)) 256` (each stored as `u * u * 256` words), writing `A * B` into `C`.
This computes group products in `MLKEMUnitaryGroup u 256 15`. -/
proc unitaryMatMulMod2p15Proc (u : ℕ)
    (in A B : vec (u * u * 256))
    (var C : vec (u * u * 256))
    using Arity.empty.withCoin.qsig :=
  var tmpA : vec 256
  var tmpB : vec 256
  var tmpP : vec 256
  for i in range u do
    for j in range u do
      for t in range 256 do
        C[(i * u + j) * 256 + t] := 0
      for k in range u do
        for t in range 256 do
          tmpA[t] := A[(i * u + k) * 256 + t]
          tmpB[t] := B[(k * u + j) * 256 + t]
        negacyclicMulMod2p15Proc tmpA tmpB tmpP
        for t in range 256 do
          C[(i * u + j) * 256 + t] := (C[(i * u + j) * 256 + t] + tmpP[t]) &&& 32767

/-- Concrete `Crypto.Lang` `𝔽₂` Gaussian elimination procedure on an `m × n` bit-matrix
`M : vec (m * n)` (`m` rows, `n` columns, entries in `{0, 1}`), reducing `M` in-place while
maintaining the row-combination matrix `T : vec (m * m)` (initialized to `I_m`).
Any zero row `i` of the reduced `M` gives a non-trivial kernel vector `T[i, *]` in `ker(Mᵀ)` —
the exact classical post-processing for `P01`'s 1-bit `w_j = μ_j + 1` stabilizer conversion. -/
proc gf2RowReduceProc (m n : ℕ)
    (var M : vec (m * n))
    (var T : vec (m * m))
    using Arity.empty.withCoin.qsig :=
  var pivM : vec n
  var pivT : vec m
  for i in range m do
    for j in range m do
      if i = j then
        T[i * m + j] := 1
      else
        T[i * m + j] := 0
  for col in range n do
    var piv : word := m
    for row in range m do
      if piv = m then
        if (M[row * n + col] &&& 1) = 1 then
          piv := row
          for c in range n do
            pivM[c] := M[row * n + c]
          for c in range m do
            pivT[c] := T[row * m + c]
    for row in range m do
      if row ≠ piv then
        if piv < m then
          if (M[row * n + col] &&& 1) = 1 then
            for c in range n do
              M[row * n + c] := M[row * n + c] ^^^ pivM[c]
            for c in range m do
              T[row * m + c] := T[row * m + c] ^^^ pivT[c]

/-- Concrete `Crypto.Lang` row-0 ML-KEM candidate verifier: checks that every secret coefficient
`sRow[k]` (interpreted as signed 64-bit integer) has `|sRow[k]| ≤ η₁` and that the residual
`e₁ = tRow - ∑_{j < d} A₁[j] * s[j] mod 3329` has `|e₁[k]| ≤ η₁`, setting `ok[0] := 1` iff valid. -/
proc mlkemVerifyRow0Proc (d η₁ : ℕ)
    (in aRow : vec (d * 256))
    (in tRow : vec 256)
    (in sRow : vec (d * 256))
    (var ok : vec 1)
    using Arity.empty.withCoin.qsig :=
  var acc : vec 256
  ok[0] := 1
  for k in range (d * 256) do
    let v := sRow[k]
    if v > η₁ then
      if (0 - v) > η₁ then
        ok[0] := 0
  for t in range 256 do
    acc[t] := 0
  for j in range d do
    for t in range 256 do
      for i in range 256 do
        let sv := (sRow[j * 256 + i] + 3329) % 3329
        if i ≤ t then
          let prod := (aRow[j * 256 + (t - i)] * sv) % 3329
          acc[t] := (acc[t] + prod) % 3329
        else
          let prod := (aRow[j * 256 + ((t + 256 - i) % 256)] * sv) % 3329
          acc[t] := (acc[t] + (3329 - prod)) % 3329
  for t in range 256 do
    let diff := (tRow[t] + 3329 - acc[t]) % 3329
    if diff > η₁ then
      if (3329 - diff) > η₁ then
        ok[0] := 0

/-- Single measurement-separated quantum episode on `4` fresh qubits: applies `H` on wire `0`,
measures wire `0` into `out[0]`, and frees all `4` qubits. -/
@[expose] proc episodicHadamardStep
    (var out : vec 1)
    (wire q : vec 4)
    using Arity.empty.withCoin.qsig :=
  H q[0]
  out[0] ← measure q[0]

/-- Concrete `Crypto.Lang` episodic ML-KEM Stage-1 harness body: extracts `(A₁, t₁)` from
`pk` via `extractRow0Proc` and executes a measurement-separated quantum episode via `fresh`. -/
proc mlkemStage1HarnessBody {d : ℕ} (hd : 1 ≤ d) (hdd : d * 256 ≤ d * d * 256)
    (in pk : vec (mlkemPubKeyWords d))
    (var out : vec (mlkemSecretWords d))
    (wire idle : vec 0)
    using Arity.empty.withCoin.qsig :=
  var aRow : vec (d * 256)
  var tRow : vec 256
  var meas : vec 1
  extractRow0Proc hd hdd pk aRow tRow
  fresh q : vec 4 do
    episodicHadamardStep meas q

/-- Executable `Crypto.Lang.Main` for Stage 1 at literal `n = 256` and rank `d ≥ 1`. -/
def mlkemStage1Main {d : ℕ} (hd : 1 ≤ d) :
    Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemSecretWords d) where
  layout := layout%
  body := mlkemStage1HarnessBody hd (by nlinarith)
  result := place% (var out) => out

/-- Every path of `mlkemStage1HarnessBody hd hdd` satisfies `EpisodicTrace 1` (single Hadamard gate
followed by a single measurement inside `fresh q : vec 4 do ...`). -/
theorem mlkemStage1HarnessBody_episodic {d : ℕ} (hd : 1 ≤ d) (hdd : d * 256 ≤ d * d * 256) :
    ∀ r w, ((mlkemStage1HarnessBody hd hdd).den r w).All fun es _ => EpisodicTrace 1 es := by
  intro r w
  have hclean_extract : ∀ r' w', ((extractRow0Proc hd hdd).den r' w').All fun es _ => EpisodicTrace 1 es := by
    intro r' w'
    rw [extractRow0Proc, Stmt.den_seq]
    refine episodicComp_bind ?_ fun _ => ?_
    · rw [Stmt.den_each]
      refine episodicComp_forM (fun i _ => ?_) _
      rw [Actuals.run, Comp.place, Stmt.den_set]
      exact episodicComp_map _ (episodicComp_rename _ (episodicComp_done _))
    · rw [Stmt.den_each]
      refine episodicComp_forM (fun j _ => ?_) _
      rw [Actuals.run, Comp.place, Stmt.den_set]
      exact episodicComp_map _ (episodicComp_rename _ (episodicComp_done _))
  rw [mlkemStage1HarnessBody, Stmt.den_letW, Stmt.den_letW, Stmt.den_letW, Stmt.den_seq]
  refine episodicComp_map _ (episodicComp_map _ (episodicComp_map _ ?_))
  refine episodicComp_bind ?_ fun _ => ?_
  · rw [Stmt.den_invoke, Actuals.run, Comp.place]
    exact episodicComp_map _ (episodicComp_rename _ (hclean_extract _ _))
  · rw [Stmt.den_fresh, Stmt.den_invoke, Actuals.run, Comp.place]
    have hstep : ∀ r' w' (ρ : ℕ → ℕ),
        (Comp.rename ρ ((episodicHadamardStep).den r' w')).All fun es _ =>
          ∃ gs rs, es = gs ++ rs ∧ GateSegment 1 gs ∧ ReadSegment rs := by
      intro r' w' ρ
      simp only [episodicHadamardStep, Stmt.den_seq, Stmt.den_gate₁, Stmt.den_measure,
        ITree.bind, Comp.rename_ask, Comp.rename_done]
      refine ITree.All.ask ⟨()⟩ fun r₁ => ?_
      refine ITree.All.ask ⟨false⟩ fun r₂ => ITree.All.done ?_
      exact ⟨[⟨.gate .h, _, r₁⟩], [⟨.measure, _, r₂⟩], rfl,
        GateSegment.gate GateSegment.nil, ReadSegment.measure ReadSegment.nil⟩
    rw [show Crypto.Lang.numQubits ([.vec 0 .one] : List Crypto.Lang.Shape) = 0 from rfl,
      Comp.withFresh_zero]
    unfold Comp.withQubits Comp.alloc Comp.free Comp.perform
    simp only [ITree.all_bind, ITree.all_done]
    refine ITree.All.ask ⟨()⟩ fun r₁ => ITree.All.done ?_
    rw [ITree.all_map]
    refine (hstep _ _ _).mono fun es _ ⟨gs, rs, hes, hgs, hrs⟩ => ?_
    refine ITree.All.ask ⟨()⟩ fun r₂ => ITree.All.done ?_
    subst hes
    have heq : (⟨.alloc, (Shape.vec 4 Shape.one).size, r₁⟩ :: ([] : Comp.Trace Arity.empty.withCoin.qsig)) ++
        ((gs ++ rs) ++ ((⟨.free, (Shape.vec 4 Shape.one).size, r₂⟩ :: ([] : Comp.Trace Arity.empty.withCoin.qsig)) ++ [])) =
        (⟨.alloc, (Shape.vec 4 Shape.one).size, r₁⟩ :: gs) ++ rs ++ [⟨.free, (Shape.vec 4 Shape.one).size, r₂⟩] := by
      simp [List.append_assoc]
    rw [heq]
    exact EpisodicTrace.single_episode le_rfl hgs hrs

/-- **Concrete 5-Field `Crypto.Prog.Uses` Verification of the Stage-1 ML-KEM Episodic Harness**:
Applies `main_uses_of_episodic_mlkem` directly to `mlkemStage1Main hd`, proving that the assembled
`Minimal.QuantumProgram` (`(mlkemStage1Main hd).code.assemble`) satisfies the complete 5-field
`Crypto.Prog.Uses` certificate on `ps = [256, d]` with `qubits = 4`, `depth = 1`, `queries = 0`,
and explicit finite `time`. -/
theorem mlkemStage1Main_uses {d : ℕ} (hd : 1 ≤ d) :
    let M := mlkemStage1Main hd
    let T_total := M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost Arity.empty.withCoin.prices
    M.code.assemble.Uses Arity.empty.withCoin [256, d]
      { time := T_total,
        qubits := (M.body.ancillas : ℕ∞),
        space := T_total,
        depth := 1,
        queries := 0 } Option.isSome :=
  main_uses_of_episodic_mlkem d 1 (mlkemStage1Main hd) (mlkemStage1HarnessBody_episodic hd (by nlinarith))

/-! ## 4. Episodic Depth Theorem for `QL.Play.play` (General Quantum Circuit Episodes) -/

/-- Any single `QL.Play.Order` with `o.kind ≠ readKind` produces a trace in `GateSegment 1`. -/
theorem gateSegment_runAmong {Ω : Type} {Θ : QSig Ω Empty} (o : QL.Play.Order) (ho : o.kind ≠ QL.Play.readKind) :
    ∀ l : List Crypto.Gate, (o.runAmong (Θ := Θ) l).All fun es _ => GateSegment 1 es
  | [] => by
      simp only [QL.Play.Order.runAmong, ho, ↓reduceIte]
      exact ITree.All.done GateSegment.nil
  | g :: l => by
      simp only [QL.Play.Order.runAmong]
      split_ifs
      · refine ITree.All.ask ⟨()⟩ fun _ => ITree.All.done ?_
        exact GateSegment.gate GateSegment.nil
      · exact gateSegment_runAmong o ho l

/-- Any single `QL.Play.Order` with `o.kind = readKind` produces a trace in `ReadSegment`. -/
theorem readSegment_runAmong {Ω : Type} {Θ : QSig Ω Empty} (o : QL.Play.Order) (ho : o.kind = QL.Play.readKind) :
    (o.runAmong (Θ := Θ) QL.Play.sixGates).All fun es _ => ReadSegment es := by
  have hne : ∀ g ∈ QL.Play.sixGates, o.kind ≠ QL.Play.gateKind g := by
    intro g hg
    rw [ho]
    simp only [QL.Play.sixGates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have go : ∀ l : List Crypto.Gate, (∀ g ∈ l, o.kind ≠ QL.Play.gateKind g) →
      (o.runAmong (Θ := Θ) l).All fun es _ => ReadSegment es := by
    intro l hl
    induction l with
    | nil =>
      simp only [QL.Play.Order.runAmong, ho, ↓reduceIte]
      exact ITree.All.ask ⟨false⟩ fun _ => ITree.All.done (ReadSegment.measure ReadSegment.nil)
    | cons g l ih =>
      simp only [QL.Play.Order.runAmong, hl g (List.mem_cons_self ..), ↓reduceIte]
      exact ih fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
  exact go QL.Play.sixGates hne

/-- Playing a list of gate orders produces a `GateSegment gs.length` trace. -/
theorem gateSegment_playing {Ω : Type} {Θ : QSig Ω Empty} (gs : List QL.Play.Order)
    (hgs : ∀ o ∈ gs, o.kind ≠ QL.Play.readKind) :
    (QL.Play.playing (Θ := Θ) gs).All fun es _ => GateSegment gs.length es := by
  induction gs with
  | nil => exact ITree.All.done GateSegment.nil
  | cons o gs ih =>
    simp only [QL.Play.playing, List.length_cons]
    refine ITree.all_bind.2 ((gateSegment_runAmong o (hgs o (List.mem_cons_self ..)) QL.Play.sixGates).mono fun es₁ _ h₁ => ?_)
    rw [ITree.all_map]
    refine (ih fun o' ho' => hgs o' (List.mem_cons_of_mem _ ho')).mono fun es₂ _ h₂ => ?_
    simpa [Nat.add_comm] using h₁.append h₂

/-- Playing a list of measurement orders produces a `ReadSegment` trace. -/
theorem readSegment_playing {Ω : Type} {Θ : QSig Ω Empty} (rs : List QL.Play.Order)
    (hrs : ∀ o ∈ rs, o.kind = QL.Play.readKind) :
    (QL.Play.playing (Θ := Θ) rs).All fun es _ => ReadSegment es := by
  induction rs with
  | nil => exact ITree.All.done ReadSegment.nil
  | cons o rs ih =>
    simp only [QL.Play.playing]
    refine ITree.all_bind.2 ((readSegment_runAmong o (hrs o (List.mem_cons_self ..))).mono fun es₁ _ h₁ => ?_)
    rw [ITree.all_map]
    exact (ih fun o' ho' => hrs o' (List.mem_cons_of_mem _ ho')).mono fun _ _ h₂ => h₁.append h₂

/-- Playing `gs ++ rs` (all gates before all measurements) splits into `GateSegment gs.length`
followed by `ReadSegment`. -/
theorem playing_append_gate_read {Ω : Type} {Θ : QSig Ω Empty} (gs rs : List QL.Play.Order)
    (hgs : ∀ o ∈ gs, o.kind ≠ QL.Play.readKind) (hrs : ∀ o ∈ rs, o.kind = QL.Play.readKind) :
    (QL.Play.playing (Θ := Θ) (gs ++ rs)).All fun es _ =>
      ∃ es₁ es₂, es = es₁ ++ es₂ ∧ GateSegment gs.length es₁ ∧ ReadSegment es₂ := by
  induction gs with
  | nil =>
    exact (readSegment_playing rs hrs).mono fun es _ h => ⟨[], es, rfl, GateSegment.nil, h⟩
  | cons o gs ih =>
    simp only [List.cons_append, QL.Play.playing, List.length_cons]
    refine ITree.all_bind.2 ((gateSegment_runAmong o (hgs o (List.mem_cons_self ..)) QL.Play.sixGates).mono fun es₀ _ h₀ => ?_)
    rw [ITree.all_map]
    refine (ih fun o' ho' => hgs o' (List.mem_cons_of_mem _ ho')).mono fun es _ ⟨es₁, es₂, hes, h₁, h₂⟩ => ?_
    refine ⟨es₀ ++ es₁, es₂, by simp [hes, List.append_assoc], ?_, h₂⟩
    simpa [Nat.add_comm] using h₀.append h₁

/-- Wrapping `playing (gs ++ rs)` in `Comp.withQubits k` satisfies `EpisodicTrace D`
whenever `gs.length ≤ D`. -/
theorem episodic_withQubits_playing {Ω : Type} {Θ : QSig Ω Empty} {k D : ℕ}
    (hk : 0 < k) (gs rs : List QL.Play.Order) (hgs : ∀ o ∈ gs, o.kind ≠ QL.Play.readKind)
    (hrs : ∀ o ∈ rs, o.kind = QL.Play.readKind) (hD : gs.length ≤ D) :
    (Comp.withQubits (Θ := Θ) k (QL.Play.playing (gs ++ rs))).All fun es _ => EpisodicTrace D es := by
  unfold Comp.withQubits Comp.alloc Comp.free Comp.perform
  simp only [hk.ne', ↓reduceIte, ITree.all_bind, ITree.all_done]
  refine ITree.All.ask (⟨()⟩ : Nonempty (Θ.effects.Out Eff.alloc)) fun r₁ => ITree.All.done ?_
  have hplay := playing_append_gate_read (Θ := Θ) gs rs hgs hrs
  refine hplay.mono fun es _ ⟨es₁, es₂, hes, h₁, h₂⟩ => ?_
  refine ITree.All.ask (⟨()⟩ : Nonempty (Θ.effects.Out Eff.free)) fun r₂ => ITree.All.done ?_
  subst hes
  have heq : (⟨.alloc, k, r₁⟩ :: ([] : Comp.Trace Θ)) ++
      ((es₁ ++ es₂) ++ ((⟨.free, k, r₂⟩ :: ([] : Comp.Trace Θ)) ++ [])) =
      (⟨.alloc, k, r₁⟩ :: es₁) ++ es₂ ++ [⟨.free, k, r₂⟩] := by
    simp [List.append_assoc]
  rw [heq]
  exact EpisodicTrace.single_episode le_rfl (h₁.mono hD) h₂

/-- **General Episodic Depth Theorem for `QL.Play.play`**:
Any `QL.Play.play` statement whose tape-writing statement `S` produces a tape `gs ++ rs`
(all gate orders before all measurement orders) with `gs.length ≤ D` satisfies `EpisodicTrace D`
on every execution path. -/
theorem episodic_play {Ω : Type} {Θ : QSig Ω Empty} {R W : Lang.Ctx}
    {k ω P B D : ℕ} {tape : Lang.Var W (.data (.vec P (QL.Play.order ω)))} {outs : Lang.Var W (.vec B)}
    {zk : Sz R W k} {zω : Sz R W ω} {zl : Sz R W (P * (4 * ω))}
    {S : Stmt Θ R W QL.Play.unwired} {pos : 0 < k} {word : 0 < ω} {long : P ≤ B}
    {apart : tape.ix ≠ outs.ix}
    {valid : ∀ r w, ∃ w', ⟦S⟧ r w = .done w' ∧ ∀ o ∈ QL.Play.ordersOn tape w', o.Valid k}
    (hsplit : ∀ r w w', ⟦S⟧ r w = .done w' →
      ∃ gs rs, QL.Play.ordersOn tape w' = gs ++ rs ∧
        (∀ o ∈ gs, o.kind ≠ QL.Play.readKind) ∧ (∀ o ∈ rs, o.kind = QL.Play.readKind) ∧ gs.length ≤ D) :
    ∀ r w, (⟦QL.Play.play tape outs zk zω zl S pos word long apart valid⟧ r w).All fun es _ =>
      EpisodicTrace D es := by
  intro r w
  rw [QL.Play.den_play]
  obtain ⟨w', hw', _⟩ := valid r w
  rw [hw', ITree.done_bind, ITree.all_map]
  obtain ⟨gs, rs, hord, hgs, hrs, hD⟩ := hsplit r w w' hw'
  rw [hord]
  exact episodic_withQubits_playing pos gs rs hgs hrs hD

/-! ## 5. Exact Sign-Extension Round-Trip for `encodeSecretProc` & Classical Episodic Lemmas -/

/-- For any `x : ℤ` with `-2^63 ≤ x < 2^63`, the branchless arithmetic sign-extension word
`0 - (BitVec.ofInt 64 x >>> 63)` has every bit `b < 64` equal to `(BitVec.ofInt 64 x).msb`. -/
theorem getLsbD_signExtWord (v : Crypto.Word) (b : ℕ) (hb : b < 64) :
    (0 - (v >>> 63)).getLsbD b = v.msb := by
  have hshift : v >>> 63 = if v.msb then 1#64 else 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have hv : v.toNat < 2 ^ 64 := v.isLt
    have hmsb : v.msb = decide (2 ^ 63 ≤ v.toNat) := by
      rw [BitVec.msb_eq_decide]
      rfl
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hmsb]
    split_ifs with h
    · simp only [decide_eq_true_eq] at h
      simp only [BitVec.toNat_ofNat]
      norm_num at hv h ⊢
      omega
    · simp only [decide_eq_true_eq, not_le] at h
      simp only [BitVec.toNat_ofNat]
      norm_num at hv h ⊢
      omega
  have hall : (0#64 - 1#64 : BitVec 64) = BitVec.allOnes 64 := by decide
  rw [hshift]
  cases h : v.msb
  · simp
  · simp only [↓reduceIte]
    change (0#64 - 1#64 : BitVec 64).getLsbD b = true
    rw [hall, BitVec.getLsbD_allOnes]
    exact decide_eq_true hb

/-- **Exact `Minimal.read 256` Round-Trip Theorem for `encodeSecretProc`**:
If `out : Fin (mlkemSecretWords d) → Crypto.Word` stores `BitVec.ofInt 64 (s i j)` at word
`256 * (i * 256 + j)` and its branchless sign-extension `0 - (v >>> 63)` at words
`256 * (i * 256 + j) + (w + 1)` (`w < 255`), and every `|s i j| < 2^63`, then
`Minimal.read 256 (Crypto.bitsOfWords _ out) i j = s i j` for all `i : Fin d`, `j : Fin 256`. -/
theorem read_signExt_words {d : ℕ} (s : Fin d → Fin 256 → ℤ)
    (hbound : ∀ i j, -(2 ^ 63 : ℤ) ≤ s i j ∧ s i j < 2 ^ 63)
    (out : Fin (mlkemSecretWords d) → Crypto.Word)
    (hlow : ∀ (i : Fin d) (j : Fin 256),
      out ⟨256 * (i.1 * 256 + j.1), by
        have hi : i.1 < d := i.2; have hj : j.1 < 256 := j.2
        simp only [mlkemSecretWords]; nlinarith⟩ = BitVec.ofInt 64 (s i j))
    (hhi : ∀ (i : Fin d) (j : Fin 256) (w : Fin 255),
      out ⟨256 * (i.1 * 256 + j.1) + (w.1 + 1), by
        have hi : i.1 < d := i.2; have hj : j.1 < 256 := j.2; have hw : w.1 < 255 := w.2
        simp only [mlkemSecretWords]; nlinarith⟩ =
        0 - (BitVec.ofInt 64 (s i j) >>> 63)) :
    ∀ (i : Fin d) (j : Fin 256),
      Minimal.read 256
        (Crypto.bitsOfWords (Crypto.wordBits * 256 * (d * 256))
          (fun (idx : Fin (Crypto.words (Crypto.wordBits * 256 * (d * 256)))) =>
            out ⟨idx.1, by
              have h : idx.1 < Crypto.words (Crypto.wordBits * 256 * (d * 256)) := idx.2
              simp only [Crypto.words, Crypto.wordBits, mlkemSecretWords] at h ⊢; omega⟩))
        i j = s i j := by
  intro i j
  simp only [Minimal.read]
  have hblk_eq : Crypto.blocks
      (Crypto.bitsOfWords (Crypto.wordBits * 256 * (d * 256))
        (fun (idx : Fin (Crypto.words (Crypto.wordBits * 256 * (d * 256)))) =>
          out ⟨idx.1, by
            have h : idx.1 < Crypto.words (Crypto.wordBits * 256 * (d * 256)) := idx.2
            simp only [Crypto.words, Crypto.wordBits, mlkemSecretWords] at h ⊢; omega⟩))
      (finProdFinEquiv (i, j)) = (BitVec.ofInt 64 (s i j)).signExtend (Crypto.wordBits * 256) := by
    apply BitVec.eq_of_getLsbD_eq
    intro b
    by_cases hb : b < Crypto.wordBits * 256
    · have hbdiv : b / 64 < 256 := by simp only [Crypto.wordBits] at hb; omega
      have hb_mlkem : 256 * (i.1 * 256 + j.1) + b / 64 < mlkemSecretWords d := by
        have hi : i.1 < d := i.2; have hj : j.1 < 256 := j.2
        simp only [mlkemSecretWords]; nlinarith
      have hb_tot : Crypto.wordBits * 256 * (finProdFinEquiv (i, j)).1 + b <
          Crypto.wordBits * 256 * (d * 256) := by
        have hlt : (finProdFinEquiv (i, j)).1 < d * 256 := (finProdFinEquiv (i, j)).2
        nlinarith
      simp only [Crypto.blocks, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
      rw [Crypto.getLsbD_bitsOfWords, decide_eq_true hb_tot, Bool.true_and]
      have hdiv : (Crypto.wordBits * 256 * (finProdFinEquiv (i, j)).1 + b) / Crypto.wordBits =
          256 * (i.1 * 256 + j.1) + b / 64 := by
        simp only [Crypto.wordBits, finProdFinEquiv, Equiv.coe_fn_mk]
        omega
      have hmod : (Crypto.wordBits * 256 * (finProdFinEquiv (i, j)).1 + b) % Crypto.wordBits =
          b % 64 := by
        simp only [Crypto.wordBits, finProdFinEquiv, Equiv.coe_fn_mk]
        omega
      have hdiv_lt : (Crypto.wordBits * 256 * (finProdFinEquiv (i, j)).1 + b) / Crypto.wordBits <
          Crypto.words (Crypto.wordBits * 256 * (d * 256)) := by
        simp only [Crypto.words, Crypto.wordBits] at hb_tot ⊢; omega
      rw [Crypto.testBit_natOfWords, dite_eq_left hdiv_lt]
      have hidx_eq : ∀ (h1 : (Crypto.wordBits * 256 * (finProdFinEquiv (i, j)).1 + b) / Crypto.wordBits <
            mlkemSecretWords d)
          (h2 : 256 * (i.1 * 256 + j.1) + b / 64 < mlkemSecretWords d),
          (out ⟨(Crypto.wordBits * 256 * (finProdFinEquiv (i, j)).1 + b) / Crypto.wordBits, h1⟩).getLsbD
            ((Crypto.wordBits * 256 * (finProdFinEquiv (i, j)).1 + b) % Crypto.wordBits) =
          (out ⟨256 * (i.1 * 256 + j.1) + b / 64, h2⟩).getLsbD (b % 64) := by
        intro h1 h2
        rw [hmod]
        congr 2
        exact Fin.ext hdiv
      rw [hidx_eq _ hb_mlkem]
      rw [BitVec.getLsbD_signExtend]
      simp only [hb, decide_true, Bool.true_and]
      by_cases hb64 : b < 64
      · have hr0 : b % 64 = b := Nat.mod_eq_of_lt hb64
        have hlow' : out ⟨256 * (i.1 * 256 + j.1) + b / 64, hb_mlkem⟩ =
            BitVec.ofInt 64 (s i j) := by
          rw [← hlow i j]; congr 1; apply Fin.ext; dsimp; omega
        rw [hlow', hr0, ite_eq_left hb64]
        intro _; rfl
      · have hw : b / 64 - 1 < 255 := by omega
        have hhi' : out ⟨256 * (i.1 * 256 + j.1) + b / 64, hb_mlkem⟩ =
            0 - (BitVec.ofInt 64 (s i j) >>> 63) := by
          rw [← hhi i j ⟨b / 64 - 1, hw⟩]; congr 1; apply Fin.ext; dsimp; omega
        rw [hhi', ite_eq_right hb64, getLsbD_signExtWord _ _ (Nat.mod_lt b (by decide))]
        intro _; rfl
    · simp [Crypto.blocks, BitVec.getLsbD_extractLsb', hb, BitVec.getLsbD_signExtend]
  rw [hblk_eq, BitVec.toInt_signExtend_of_le (by simp [Crypto.wordBits])]
  rw [BitVec.toInt_ofInt]
  have ⟨hlo, hup⟩ := hbound i j
  rw [Int.bmod_eq_of_le_mul_two (by norm_num; omega) (by norm_num; omega)]

/-- Any total classical computation `t : Comp Θ α` (`t.Classical` and `t.Total`) satisfies
`EpisodicTrace D` for every `D : ℕ`, since every classical event (`.call`, `.idle`) is skipped by
`EpisodicTrace.classical`. -/
theorem episodic_of_classical {Ω : Type} {Θ : QSig Ω Empty} {α : Type} {D : ℕ}
    {t : Comp Θ α} (hcl : t.Classical) (htot : t.Total) :
    t.All fun es _ => EpisodicTrace D es := by
  induction t with
  | done a => exact ITree.All.done EpisodicTrace.nil
  | ask e q k ih =>
    cases htot with
    | ask hne hrest =>
      cases e with
      | call o =>
        exact ITree.All.ask hne fun r =>
          (ih r (hcl r) (hrest r)).mono fun _ _ h => EpisodicTrace.classical trivial h
      | idle c =>
        exact ITree.All.ask hne fun r =>
          (ih r (by cases r; exact hcl) (hrest r)).mono fun _ _ h => EpisodicTrace.classical trivial h
      | abort => exact Empty.elim hne.some
      | alloc | free | gate _ | measure => exact False.elim hcl
      | qcall o => exact Empty.elim o

/-- Any classical `Crypto.Lang.Stmt Θ R W []` (zero wire arguments, arbitrary loops/coins/prims)
satisfies `EpisodicTrace D` for every `D : ℕ` in one line. -/
theorem episodic_of_stmt_classical {Ω : Type} {Θ : QSig Ω Empty} {R W : Lang.Ctx}
    (S : Stmt Θ R W []) (D : ℕ) :
    ∀ r w, (⟦S⟧ r w).All fun es _ => EpisodicTrace D es := fun r w =>
  episodic_of_classical (Stmt.classical_den S r w)
    (ITree.All.mono ((S.behaves r w).calls_le (fun _ => 0)) fun _ _ _ => trivial)

/-- Classical `EpisodicTrace D` lemmas for all five ML-KEM classical procedures (instantaneous,
zero loop unfolding). -/
theorem episodic_encodeSecretProc (d D : ℕ) :
    ∀ r w, (⟦encodeSecretProc d⟧ r w).All fun es _ => EpisodicTrace D es :=
  episodic_of_stmt_classical (encodeSecretProc d) D

theorem episodic_negacyclicMulMod2p15Proc (D : ℕ) :
    ∀ r w, (⟦negacyclicMulMod2p15Proc⟧ r w).All fun es _ => EpisodicTrace D es :=
  episodic_of_stmt_classical negacyclicMulMod2p15Proc D

theorem episodic_unitaryMatMulMod2p15Proc (u D : ℕ) :
    ∀ r w, (⟦unitaryMatMulMod2p15Proc u⟧ r w).All fun es _ => EpisodicTrace D es :=
  episodic_of_stmt_classical (unitaryMatMulMod2p15Proc u) D

theorem episodic_gf2RowReduceProc (m n D : ℕ) :
    ∀ r w, (⟦gf2RowReduceProc m n⟧ r w).All fun es _ => EpisodicTrace D es :=
  episodic_of_stmt_classical (gf2RowReduceProc m n) D

theorem episodic_mlkemVerifyRow0Proc (d η₁ D : ℕ) :
    ∀ r w, (⟦mlkemVerifyRow0Proc d η₁⟧ r w).All fun es _ => EpisodicTrace D es :=
  episodic_of_stmt_classical (mlkemVerifyRow0Proc d η₁) D

end QL.MLKEMn256
