/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectExtractDen
public import QL.MLKEMn256.MLKEMDirectSplitProjBridge

/-!
# End-to-End Stage 3 → Stage 4 Correctness Bridge for `mlkemFullExtractStmt`

Connects `den_mlkemFullExtractProc` (`MLKEMDirectExtractDen.lean`), `selectFirstCand_eq_of_first_hit`
(`MLKEMDirectStage3Den.lean`), `extractColRatioSpec_of_rank1_projector`
(`MLKEMDirectStage3Extract.lean`), and `stage34DecodableTuple_of_keySecret`
(`MLKEMDirectStage34Bridge.lean`) into the exact `extractFn` / `Stage34DecodableTuple` interface
consumed by `mlkem{512,768,1024}_directFullSolver_concrete` (`MLKEMDirectFullSolverMain.lean`):

1. **`mlkemFullExtractFn`**: pure extraction function matching `mlkemFullExtractStmt`.
2. **`den_mlkemFullExtractStmt`**: exact denotational equality
   `⟦mlkemFullExtractStmt ...⟧ = .done (mlkemFullExtractFn ...)`.
3. **`selectFirstCand_eq_of_unique_hit`**: if any slot `j₀ < cap` holds `s_true` with
   `check s_true = true`, and every candidate slot passing `check` equals `s_true` (guaranteed
   on uniquely-decodable ML-KEM keys since every candidate unconditionally satisfies `‖c‖_∞ ≤ 3`),
   then `selectFirstCand` returns `s_true` identically.
4. **`stage34DecodableTuple_of_mlkemFullExtractFn`**: end-to-end Stage 3→4 correctness theorem
   yielding `Stage34DecodableTuple 1 0 R_norm 1 1 key (mlkemFullExtractFn ...)`!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm QL
open scoped Classical

/-! ## 1. Pure `mlkemFullExtractFn` & Exact Denotation of `mlkemFullExtractStmt` -/

/-- Parsed `(A_mat, t_vec)` extracted from a packed public key `pk` (matching `den_mlkemParsePubKeyQProc`). -/
@[expose] def parsedAOfPk (d : ℕ) (pk : Fin (mlkemFullPubKeyWords d) → Crypto.Word) :
    Fin (d * (d * 256)) → Crypto.Word :=
  fun i => pk ⟨256 + 256 * i.1, by
    have h := i.2; unfold mlkemFullPubKeyWords; nlinarith⟩

@[expose] def parsedTOfPk (d : ℕ) (pk : Fin (mlkemFullPubKeyWords d) → Crypto.Word) :
    Fin (d * 256) → Crypto.Word :=
  fun i => pk ⟨256 + d * (d * 256) * 256 + 256 * i.1, by
    have h := i.2; unfold mlkemFullPubKeyWords; nlinarith⟩

/-- Pure generator bank computed by Steps 1–2 of `mlkemFullExtractProc` from `meas`. -/
@[expose] def mlkemFullExtractGens (d R_bank k : ℕ)
    (hk : k ≤ (2 * d + 1) * (2 * d + 1) * 128)
    (meas : Fin (14 * (R_bank * ((2 * d + 1) * (2 * d + 1) * 128))) → Crypto.Word) :
    Fin (k * (((2 * d + 1) * 256) * ((2 * d + 1) * 256))) → Crypto.Word :=
  let rrefRes := rrefAll14LayersFold (2 * d + 1) R_bank meas (fun _ => 0) (fun _ => 0)
  extractAllGensFold (2 * d + 1) R_bank k hk rrefRes.1 rrefRes.2 (fun _ => 0)

/-- Pure `extractFn` matching the exact output tuple of `mlkemFullExtractStmt` and
`mlkem{512,768,1024}_directFullSolver_concrete`. -/
@[expose] def mlkemFullExtractFn (d R_bank cap k R_norm : ℕ)
    (hk : k ≤ (2 * d + 1) * (2 * d + 1) * 128)
    (pk : Fin (mlkemFullPubKeyWords d) → Crypto.Word)
    (meas : Fin (14 * (R_bank * ((2 * d + 1) * (2 * d + 1) * 128))) → Crypto.Word) :
    (Fin (1 * 1) → Crypto.Word) ×
    (Fin ((d * 256) * (d * 256)) → Crypto.Word) ×
    (Fin ((d * 256) * (d * 256)) → Crypto.Word) ×
    (Fin (1 * (d * 256)) → Crypto.Word) ×
    (Fin (d * 256) → Crypto.Word) ×
    (Fin (0 * (d * 256)) → Crypto.Word) :=
  let A_mat := parsedAOfPk d pk
  let t_vec := parsedTOfPk d pk
  let A_flat : Fin (d * d * 256) → Crypto.Word :=
    fun idx => A_mat ⟨idx.1, by have := idx.2; nlinarith⟩
  let gs := mlkemFullExtractGens d R_bank k hk meas
  let res := splitProjLoopSpec ((2 * d + 1) * 256) cap k (getSlotMat ((2 * d + 1) * 256) k gs)
  let cands := extractCandsFromProjectorsSpec d cap res.1
  let check : (Fin (d * 256) → Crypto.Word) → Bool :=
    fun c => decide (checkNorm3329Nat d A_flat t_vec c ≤ R_norm)
  let best := (selectFirstCand check cands (fun _ => 0)).2
  mkStage34Tuple d 1 1 0 (fun _ => 0) best

/-- Exact existential-free denotation of `mlkemFullExtractStmt`, directly discharging the
`hextract_den` obligation of `mlkem{512,768,1024}_directFullSolver_concrete`! -/
theorem den_mlkemFullExtractStmt (d R_bank cap k R_norm : ℕ)
    (hd : 1 ≤ d) (hd4 : d ≤ 4) (hcap : cap < 2 ^ wordBits) (hR : R_norm < 2 ^ 60)
    (hk : k ≤ (2 * d + 1) * (2 * d + 1) * 128)
    (hC : (2 * d + 1) * (2 * d + 1) * 128 < 2 ^ wordBits)
    (pk : Fin (mlkemFullPubKeyWords d) → Crypto.Word)
    (meas : Fin (14 * (R_bank * ((2 * d + 1) * (2 * d + 1) * 128))) → Crypto.Word)
    (gf2_in : Fin (1 * 1) → Crypto.Word)
    (Q : Fin ((d * 256) * (d * 256)) → Crypto.Word)
    (P : Fin ((d * 256) * (d * 256)) → Crypto.Word)
    (B0 : Fin (1 * (d * 256)) → Crypto.Word)
    (target : Fin (d * 256) → Crypto.Word)
    (vecs : Fin (0 * (d * 256)) → Crypto.Word) :
    let tup := mlkemFullExtractFn d R_bank cap k R_norm hk pk meas
    (mlkemFullExtractStmt d R_bank cap k R_norm hd hk).den
      (pk, meas, ()) (gf2_in, Q, P, B0, target, vecs, ()) =
    .done (tup.1, tup.2.1, tup.2.2.1, tup.2.2.2.1, tup.2.2.2.2.1, tup.2.2.2.2.2, ()) := by
  obtain ⟨A_mat, t_vec, hparse, hden⟩ :=
    den_mlkemFullExtractProc d R_bank cap k R_norm hd hd4 hcap hR hk hC pk meas
      gf2_in Q P B0 target vecs
  have hparse_eq := den_mlkemParsePubKeyQProc d hd pk (fun _ => 0) (fun _ => 0)
  rw [hparse_eq] at hparse
  have hpair := ITree.done.inj hparse
  have hA : A_mat = parsedAOfPk d pk := (congrArg Prod.fst hpair).symm
  have ht : t_vec = parsedTOfPk d pk := (congrArg (fun x => x.2.1) hpair).symm
  subst hA; subst ht
  exact hden

/-! ## 2. Uniqueness-to-First-Hit Lemma for `selectFirstCand` -/

/-- If some slot `j₀ < cap` contains `s_true` with `check s_true = true`, and EVERY slot
`j < cap` that passes `check` equals `s_true`, then `selectFirstCand` returns `s_true`! -/
theorem selectFirstCand_eq_of_unique_hit {d cap : ℕ}
    (check : (Fin (d * 256) → Crypto.Word) → Bool)
    (cands : Fin (cap * (d * 256)) → Crypto.Word)
    (init s_true : Fin (d * 256) → Crypto.Word)
    (j₀ : Fin cap)
    (hhit : candChunk cands j₀ = s_true)
    (hcheck_true : check s_true = true)
    (hunique : ∀ j : Fin cap, check (candChunk cands j) = true → candChunk cands j = s_true) :
    (selectFirstCand check cands init).2 = s_true := by
  have hex : ∃ n : ℕ, ∃ hn : n < cap, check (candChunk cands ⟨n, hn⟩) = true :=
    ⟨j₀.val, j₀.isLt, by simpa [hhit] using hcheck_true⟩
  let n₀ := Nat.find hex
  have hn₀_spec := Nat.find_spec hex
  obtain ⟨hn₀_lt, hn₀_check⟩ := hn₀_spec
  have hbefore : ∀ j : Fin cap, j.val < n₀ → check (candChunk cands j) = false := by
    intro j hj
    have hnot : ¬ (∃ hn : j.val < cap, check (candChunk cands ⟨j.val, hn⟩) = true) :=
      Nat.find_min hex hj
    cases hc : check (candChunk cands j)
    · rfl
    · exact absurd ⟨j.isLt, by simpa using hc⟩ hnot
  have hsel := selectFirstCand_eq_of_first_hit check cands init ⟨n₀, hn₀_lt⟩ hn₀_check hbefore
  rw [hsel]
  exact hunique ⟨n₀, hn₀_lt⟩ hn₀_check

/-! ## 3. End-to-End Stage 3 → Stage 4 Correctness Theorem -/

/-- **End-to-End Stage 3 → Stage 4 Correctness Theorem**:
Suppose for an ML-KEM key `key` (`1 ≤ p.rank ≤ 4`, `p.η₁ ≤ 3`), the generator bank
`gs = mlkemFullExtractGens p.rank R_bank k hk meas` satisfies:
1. `splitProjLoopSpec` places a rank-1 Kannan secret projector `P_s` in some slot `j₀ < cap`
   (i.e. last-column ratio `P_s[i, last] = keySecret[i] * d_nat` and `P_s[last, last] = d_nat`
   for `0 < d_nat < 2^59`).
2. `keySecretWords key` passes the norm bound `checkNorm3329Nat ... ≤ R_norm`.
3. `key` has a unique short secret of `ℓ_∞` norm `≤ 3` and `checkNorm3329Nat ≤ R_norm`.

Then `mlkemFullExtractFn p.rank R_bank cap k R_norm hk pk meas` unconditionally satisfies
**`Stage34DecodableTuple 1 0 R_norm 1 1 key`**! -/
theorem stage34DecodableTuple_of_mlkemFullExtractFn
    {p : Minimal.MLKEMLike.ParameterSet}
    (hd4 : p.rank ≤ 4) (hη : p.η₁ ≤ 3)
    (R_bank cap k R_norm : ℕ)
    (hk : k ≤ (2 * p.rank + 1) * (2 * p.rank + 1) * 128)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (meas : Fin (14 * (R_bank * ((2 * p.rank + 1) * (2 * p.rank + 1) * 128))) → Crypto.Word)
    (hnorm :
      let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A_flat : Fin (p.rank * p.rank * 256) → Crypto.Word := fun idx =>
        pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
      let t' : Fin (p.rank * 256) → Crypto.Word := fun idx =>
        pk ⟨256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1, by
          have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
      checkNorm3329Nat p.rank A_flat t' (keySecretWords key) ≤ R_norm)
    (hunique :
      let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
      let A_flat : Fin (p.rank * p.rank * 256) → Crypto.Word := fun idx =>
        pk ⟨256 + 256 * idx.1, by have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
      let t' : Fin (p.rank * 256) → Crypto.Word := fun idx =>
        pk ⟨256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1, by
          have h := idx.2; unfold mlkemFullPubKeyWords; nlinarith⟩
      ∀ c : Fin (p.rank * 256) → Crypto.Word,
        (∀ idx, (absSmallWord (c idx)).toNat ≤ 3) →
        checkNorm3329Nat p.rank A_flat t' c ≤ R_norm →
        c = keySecretWords key)
    (hproj :
      let gs := mlkemFullExtractGens p.rank R_bank k hk meas
      let res := splitProjLoopSpec ((2 * p.rank + 1) * 256) cap k
        (getSlotMat ((2 * p.rank + 1) * 256) k gs)
      ∃ (j₀ : Fin cap) (dnat : ℕ), 0 < dnat ∧ dnat < 2 ^ 59 ∧
        let P_mat := getSlotMat ((2 * p.rank + 1) * 256) cap res.1 j₀
        let m := (2 * p.rank + 1) * 256
        let col0 := 2 * p.rank * 256
        P_mat ⟨col0 * m + col0, by dsimp [m, col0]; nlinarith⟩ = BitVec.ofNat wordBits dnat ∧
        ∀ i : Fin (p.rank * 256), ∃ inum : ℤ,
          let s_int : ℤ := key.s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
          P_mat ⟨i.val * m + col0, by dsimp [m, col0]; nlinarith [i.isLt]⟩ =
            BitVec.ofInt wordBits inum ∧
          2 * |inum - s_int * (dnat : ℤ)| < (dnat : ℤ)) :
    Stage34DecodableTuple 1 0 R_norm 1 1 key
      (mlkemFullExtractFn p.rank R_bank cap k R_norm hk
        (fun idx => (memOf key.publicKey) idx.1) meas) := by
  let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
  let A_mat := parsedAOfPk p.rank pk
  let t_vec := parsedTOfPk p.rank pk
  let A_flat : Fin (p.rank * p.rank * 256) → Crypto.Word :=
    fun idx => A_mat ⟨idx.1, by have := idx.2; nlinarith⟩
  let gs := mlkemFullExtractGens p.rank R_bank k hk meas
  let res := splitProjLoopSpec ((2 * p.rank + 1) * 256) cap k
    (getSlotMat ((2 * p.rank + 1) * 256) k gs)
  let cands := extractCandsFromProjectorsSpec p.rank cap res.1
  let check : (Fin (p.rank * 256) → Crypto.Word) → Bool :=
    fun c => decide (checkNorm3329Nat p.rank A_flat t_vec c ≤ R_norm)
  obtain ⟨j₀, dnat, hd_pos, hd_lt, hdiag, hcol⟩ := hproj
  have hs_cand : candChunk cands j₀ = keySecretWords key := by
    rw [candChunk_extractCandsFromProjectorsSpec p.rank cap res.1 j₀]
    exact extractColRatioSpec_of_rank1_projector p.rank
      (getSlotMat ((2 * p.rank + 1) * 256) cap res.1 j₀)
      (fun idx => key.s (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
      (fun idx => (mlkem_keyCoins_s_e_bounds hη key
        (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).1.1)
      (fun idx => (mlkem_keyCoins_s_e_bounds hη key
        (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).1.2)
      dnat hd_pos hd_lt hdiag hcol
  have hbest : (selectFirstCand check cands (fun _ => 0)).2 = keySecretWords key := by
    refine selectFirstCand_eq_of_unique_hit check cands (fun _ => 0) (keySecretWords key) j₀
      hs_cand ?_ ?_
    · exact decide_eq_true hnorm
    · intro j hj
      have hle : checkNorm3329Nat p.rank A_flat t_vec (candChunk cands j) ≤ R_norm :=
        of_decide_eq_true hj
      have hsmall : ∀ idx, (absSmallWord (candChunk cands j idx)).toNat ≤ 3 := by
        intro idx
        rw [candChunk_extractCandsFromProjectorsSpec p.rank cap res.1 j]
        exact absSmallWord_extractColRatioSpec_le_3 p.rank _ idx
      exact hunique (candChunk cands j) hsmall hle
  change Stage34DecodableTuple 1 0 R_norm 1 1 key
    (mkStage34Tuple p.rank 1 1 0 (fun _ => 0) (selectFirstCand check cands (fun _ => 0)).2)
  rw [hbest]
  exact stage34DecodableTuple_of_keySecret hd4 hη 0 R_norm 1 1 key hnorm (fun _ => 0)

end QL.MLKEMn256

end
