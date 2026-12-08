/-
Copyright (c) 2026. All rights reserved.
-/

-- NOTE: deliberately no `module` header in this file. With `module`, a newly added file in this
-- tree compiles to a public `.olean` that contains none of its declarations (they all land in
-- `<Module>.olean.private`), so importers cannot see them; the signature is then invisible to
-- `Solution/` and to any other consumer. Non-`module` files still import `module` files normally.

import Std.Tactic.BVDecide
import QL.MLKEMn256.MLKEMDirectStackComplete
import QL.MLKEMn256.MLKEMDirectStage34PackStmt

/-!
# From a lattice-theoretic ternary cover to `Stage2FiltrationListHit`

`Stage2FiltrationListHit` (`MLKEMDirectStackComplete.lean` §10) is a predicate on *words*: it asks
that the six-tuple produced by the classical `extractFn` induce a `3^K` Babai-rounded ternary list
which (i) has entrywise-small members, (ii) has small residuals after the norm pass, and (iii)
contains `keySecretWords key` at some index.

Only conjunct (iii) can ever be the quantum stage's responsibility, and as written it is buried in
word arithmetic. This file names the objects and restates it as a statement about lattices.
Writing

* `filtrationBasis  = B₀ · (P · Q)`  — the recovered, projected sublattice basis,
* `filtrationCentre`                 — the exact Babai nearest-plane rounding of `target` in it,
* `filtrationVecs`                   — the `K` recovered short directions,

we introduce `TernaryCube centre vecs`: the vectors reachable from the Babai centre by adding or
subtracting each recovered direction at most once. Then

Membership is by construction indexed by a choice `σ : Fin K → Fin 3`, so the cube has at most
`3^K` elements — `81 / 81 / 59049` at `J = 5 / 5 / 11`: the set the descent must hit is finite and
small. This is immediate from `TernaryCube`'s definition and is not restated as a lemma.
* `stage2FiltrationListHit_of_cover` — **the bridge**: `keySecretWords key ∈ TernaryCube centre vecs`
  plus the two box checks gives `Stage2FiltrationListHit`;
* `stage34DecodableTuple_of_cover_512 / _768 / _1024` — composing with the existing filtration-list
  bridges, **the secret is recovered from a cover statement alone**.

## What the tower now owes

After `stage34DecodableTuple_of_cover_*`, the only remaining obligation on the quantum side is

> `keySecretWords key ∈ TernaryCube (filtrationCentre …) (filtrationVecs …)`,

i.e. the secret vector differs from the Babai centre by an integer combination of the recovered
directions with coefficients in `{-1, 0, +1}`. Both objects are lattice-theoretic: the centre is a
rounding of `target` in the lattice with the recovered basis, and the directions are lattice
vectors. So the claim is *containment in a small ternary neighbourhood of a lattice point* — the
shape of what a central-series / congruence-tower descent produces (level subquotients supply short
lattice vectors; the destabilizing filtration term pins the secret direction, via
`isDestabilizing_term_one`).

In particular it is **not** a claim that some unknown cheap quantum circuit exists, and it imposes
no orthogonal direct summand on the Kannan lattice: no rank-1 projector, no denominator, no
integrality question.

The two box checks are classical: `MLWE.Decodable` + `UniqueAt` make every member of the `3^K` list
pass the smallness and residual bounds (`MLKEMDirectGoodKeys.lean`, `DecodingLink.lean`), and those
hold for at least `15/16` of uniform `KeyCoins`
(`mlkem3329_all_params_bad_key_fraction_le_one_sixteenth`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm Crypto.Quantum QL QL.Minimal QL.Minimal.MLKEMLike QL.MLWE QL.KEM

/-! ## 1. The ternary cube about a centre -/

/-- **The ternary cube.** `TernaryCube base vecs` is the set of vectors reachable from the centre
`base` by adding or subtracting each of the `K` recovered directions at most once — the image of the
`3^K`-element enumeration `ternaryComb`. Membership is the lattice-theoretic content of the Stage 2
hit predicate. -/
def TernaryCube {d K : ℕ} (base : Fin (d * 256) → Crypto.Word)
    (vecs : Fin (K * (d * 256)) → Crypto.Word) : Set (Fin (d * 256) → Crypto.Word) :=
  { x | ∃ σ : Fin K → Fin 3, ∀ idx : Fin (d * 256),
      x idx = ternaryComb base vecs (ternaryCode σ) idx }

theorem mem_TernaryCube {d K : ℕ} (base : Fin (d * 256) → Crypto.Word)
    (vecs : Fin (K * (d * 256)) → Crypto.Word) (x : Fin (d * 256) → Crypto.Word) :
    x ∈ TernaryCube base vecs ↔
      ∃ σ : Fin K → Fin 3, ∀ idx, x idx = ternaryComb base vecs (ternaryCode σ) idx :=
  Iff.rfl

/-- A fold whose step ignores its argument is the identity. -/
private lemma Fin.foldl_idStep {α : Sort _} (a : α) :
    ∀ K : ℕ, Fin.foldl K (fun acc _ => acc) a = a
  | 0 => rfl
  | K + 1 => by
      rw [Fin.foldl_succ_last]
      simpa using Fin.foldl_idStep a K

/-- If every base-3 digit of the enumeration index is zero, the enumeration returns the centre. -/
theorem ternaryComb_of_digits_zero {d K : ℕ} (base : Fin (d * 256) → Crypto.Word)
    (vecs : Fin (K * (d * 256)) → Crypto.Word) (c : Fin (3 ^ K))
    (hd : ∀ n : ℕ, ternaryDigit c.1 n = 0) (idx : Fin (d * 256)) :
    ternaryComb base vecs c idx = base idx := by
  unfold ternaryComb
  have hstep : (fun acc r =>
      ternaryStepWord (ternaryDigit c.1 r.1) acc (vecs (finProdFinEquiv (r, idx)))) =
      (fun acc _ => acc) := by
    funext acc r
    simp only [hd, ternaryStepWord]
    rw [ite_eq_right (by decide : ¬((0 : ℕ) = 1)), ite_eq_right (by decide : ¬((0 : ℕ) = 2))]
  rw [hstep]
  exact Fin.foldl_idStep (base idx) K

/-- **Enumerating with all digits zero returns the centre.** -/
theorem ternaryComb_zeroCode {d K : ℕ} (base : Fin (d * 256) → Crypto.Word)
    (vecs : Fin (K * (d * 256)) → Crypto.Word) (idx : Fin (d * 256)) :
    ternaryComb base vecs (ternaryCode fun _ => (0 : Fin 3)) idx = base idx :=
  ternaryComb_of_digits_zero base vecs (ternaryCode fun _ => (0 : Fin 3))
    (fun n => by
      have hz : (ternaryCode (fun _ : Fin K => (0 : Fin 3))).1 = 0 := by
        show (∑ r : Fin K, ((0 : Fin 3) : ℕ) * 3 ^ (r : ℕ)) = 0
        simp
      rw [hz]
      simp [ternaryDigit])
    idx

/-- **The cube contains its centre**, so it is never empty. At `K = 0` the cube *is* the centre:
this is the case the shipped `mlkemFullExtractBoxFn` instantiates (`mkStage34Tuple d 1 1 0`, so
`vecs : Fin (0 * (d * 256)) → Crypto.Word` is empty and the "list" has one member). -/
theorem mem_ternaryCube_base {d K : ℕ} (base : Fin (d * 256) → Crypto.Word)
    (vecs : Fin (K * (d * 256)) → Crypto.Word) : base ∈ TernaryCube base vecs :=
  ⟨fun _ => ⟨0, by positivity⟩, fun idx => (ternaryComb_zeroCode base vecs idx).symm⟩

/-- **Anything equal to the centre lies in the cube.** The abstract transport used to move a cover
statement from a degenerate cube to a slack one without rewriting inside concrete extractor terms. -/
theorem ternaryCube_eq_mem {d K : ℕ} (base : Fin (d * 256) → Crypto.Word)
    (vecs : Fin (K * (d * 256)) → Crypto.Word) (x : Fin (d * 256) → Crypto.Word)
    (h : x = base) : x ∈ TernaryCube base vecs := by
  obtain rfl := h
  exact mem_ternaryCube_base _ _

/-! ## 2. Naming the classical post-processor's data -/

/-- The type of the polymorphic classical Stage 3-4 post-processor: it reads the packed public key
and the Stage 2 measurement output, and returns
`(gf2_in, Q, P, B₀, target, vecs)`. -/
abbrev FiltrationExtractFn (p : Minimal.MLKEMLike.ParameterSet)
    (g K R_gf2 W_gf2 q_meas : ℕ) : Type :=
  (Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word) → (Fin q_meas → Crypto.Word) →
    (Fin (R_gf2 * W_gf2) → Crypto.Word) ×
    (Fin (p.rank * 256 * (p.rank * 256)) → Crypto.Word) ×
    (Fin (p.rank * 256 * (p.rank * 256)) → Crypto.Word) ×
    (Fin (g * (p.rank * 256)) → Crypto.Word) ×
    (Fin (p.rank * 256) → Crypto.Word) ×
    (Fin (K * (p.rank * 256)) → Crypto.Word)

/-- The packed public key of `key`, as words. -/
def filtrationPk {p : Minimal.MLKEMLike.ParameterSet}
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) :
    Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word :=
  fun idx => (memOf key.publicKey) idx.1

/-- The public matrix `A`, flattened, read off the packed public key. -/
def filtrationAFlat {p : Minimal.MLKEMLike.ParameterSet}
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) : Fin (p.rank * p.rank * 256) → Crypto.Word :=
  fun idx => filtrationPk key ⟨256 + 256 * idx.1, by
    have h := idx.2
    unfold mlkemFullPubKeyWords
    nlinarith⟩

/-- The public vector `t`, read off the packed public key. -/
def filtrationTFlat {p : Minimal.MLKEMLike.ParameterSet}
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) : Fin (p.rank * 256) → Crypto.Word :=
  fun idx => filtrationPk key ⟨256 + p.rank * (p.rank * 256) * 256 + 256 * idx.1, by
    have h := idx.2
    unfold mlkemFullPubKeyWords
    nlinarith⟩

/-- The raw six-tuple returned by the post-processor on `(pk, meas)`. -/
def filtrationRes {p : Minimal.MLKEMLike.ParameterSet} {g K R_gf2 W_gf2 q_meas : ℕ}
    (extractFn : FiltrationExtractFn p g K R_gf2 W_gf2 q_meas)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) (meas : Fin q_meas → Crypto.Word) :=
  extractFn (filtrationPk key) meas

/-- **The recovered sublattice basis** `B = B₀ · (P · Q)`. -/
def filtrationBasis {p : Minimal.MLKEMLike.ParameterSet} {g K R_gf2 W_gf2 q_meas : ℕ}
    (extractFn : FiltrationExtractFn p g K R_gf2 W_gf2 q_meas)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) (meas : Fin q_meas → Crypto.Word) :
    Fin (g * (p.rank * 256)) → Crypto.Word :=
  let res := filtrationRes extractFn key meas
  matMulRect64 g (p.rank * 256) res.2.2.2.1 (matMul64 (p.rank * 256) res.2.1 res.2.2.1)

/-- The exact Gram-Schmidt data of the recovered basis. -/
def filtrationGS {p : Minimal.MLKEMLike.ParameterSet} {g K R_gf2 W_gf2 q_meas : ℕ}
    (extractFn : FiltrationExtractFn p g K R_gf2 W_gf2 q_meas)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) (meas : Fin q_meas → Crypto.Word) :=
  gramSchmidtSpec g (p.rank * 256) (filtrationBasis extractFn key meas) (fun _ => 0) (fun _ => 0)

/-- **The Babai centre**: nearest-plane rounding of `target` in the recovered basis. -/
def filtrationCentre {p : Minimal.MLKEMLike.ParameterSet} {g K R_gf2 W_gf2 q_meas : ℕ}
    (extractFn : FiltrationExtractFn p g K R_gf2 W_gf2 q_meas)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) (meas : Fin q_meas → Crypto.Word) :
    Fin (p.rank * 256) → Crypto.Word :=
  (babaiRoundSpec g (p.rank * 256) (filtrationBasis extractFn key meas)
    (filtrationGS extractFn key meas).1 (filtrationGS extractFn key meas).2
    (filtrationRes extractFn key meas).2.2.2.2.1).1

/-- **The recovered short directions**: the `K` vectors spanning the ternary cube. -/
def filtrationVecs {p : Minimal.MLKEMLike.ParameterSet} {g K R_gf2 W_gf2 q_meas : ℕ}
    (extractFn : FiltrationExtractFn p g K R_gf2 W_gf2 q_meas)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329) (meas : Fin q_meas → Crypto.Word) :
    Fin (K * (p.rank * 256)) → Crypto.Word :=
  (filtrationRes extractFn key meas).2.2.2.2.2

/-! ## 3. The bridge -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in

/-- **Bridge lemma.** The secret lying in the ternary cube about the Babai centre of the recovered
basis (`hcover` — the lattice-theoretic obligation, and the only one the quantum stage can be
responsible for), together with the two box checks over the cube's members (`hsmall`, `hresid` —
classical consequences of `MLWE.Decodable` + `UniqueAt`), gives the Stage 2 hit predicate
`Stage2FiltrationListHit`. -/
theorem stage2FiltrationListHit_of_cover {p : Minimal.MLKEMLike.ParameterSet}
    (g K R R_gf2 W_gf2 q_meas : ℕ)
    (extractFn : FiltrationExtractFn p g K R_gf2 W_gf2 q_meas)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (meas : Fin q_meas → Crypto.Word)
    (hcover : keySecretWords key ∈
      TernaryCube (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas))
    (hsmall : ∀ (c : Fin (3 ^ K)) (idx : Fin (p.rank * 256)),
      (absSmallWord (ternaryComb (filtrationCentre extractFn key meas)
        (filtrationVecs extractFn key meas) c idx)).toNat ≤ p.η₁)
    (hresid : ∀ (c : Fin (3 ^ K)),
      checkNorm3329Nat p.rank (filtrationAFlat key) (filtrationTFlat key)
        (ternaryComb (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas) c) ≤ R →
        ∀ i : Fin p.rank, ∀ j : Fin 256,
          (checkResidualInt p.rank (filtrationAFlat key) (filtrationTFlat key)
            (ternaryComb (filtrationCentre extractFn key meas)
              (filtrationVecs extractFn key meas) c) i j).natAbs ≤ p.η₁) :
    Stage2FiltrationListHit g K R R_gf2 W_gf2 q_meas extractFn key meas := by
  refine ⟨hsmall, hresid, ?_⟩
  obtain ⟨σ, hσ⟩ := hcover
  exact ⟨σ, funext fun idx => (hσ idx).symm⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in

/-- **ML-KEM-512: the secret is recovered from a ternary cover.** Composing the bridge with the
box-verifier equivalence for good keys, membership of `keySecretWords key` in the ternary cube (plus
the two classical box checks) yields `Stage34DecodableTuple`, i.e. the certified classical decoder
outputs the secret. -/
theorem stage34DecodableTuple_of_cover_512
    (g K R_gf2 W_gf2 q_meas : ℕ)
    (extractFn : FiltrationExtractFn ⟨2, 3, 2, 10, 4⟩ g K R_gf2 W_gf2 q_meas)
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (hdec : MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e))
    (huniq : UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e))
    (meas : Fin q_meas → Crypto.Word)
    (hcover : keySecretWords key ∈
      TernaryCube (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas))
    (hsmall : ∀ (c : Fin (3 ^ K)) (idx : Fin (2 * 256)),
      (absSmallWord (ternaryComb (filtrationCentre extractFn key meas)
        (filtrationVecs extractFn key meas) c idx)).toNat ≤ 3)
    (hresid : ∀ (c : Fin (3 ^ K)),
      checkNorm3329Nat 2 (filtrationAFlat key) (filtrationTFlat key)
        (ternaryComb (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas) c) ≤ 1785 →
        ∀ i : Fin 2, ∀ j : Fin 256,
          (checkResidualInt 2 (filtrationAFlat key) (filtrationTFlat key)
            (ternaryComb (filtrationCentre extractFn key meas)
              (filtrationVecs extractFn key meas) c) i j).natAbs ≤ 3) :
    Stage34DecodableTuple g K 1785 R_gf2 W_gf2 key
      (extractFn (fun idx => (memOf key.publicKey) idx.1) meas) :=
  stage34DecodableTuple_of_filtrationListHit_512 g K R_gf2 W_gf2 q_meas extractFn key hdec huniq meas
    (stage2FiltrationListHit_of_cover g K 1785 R_gf2 W_gf2 q_meas extractFn key meas
      hcover hsmall hresid)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in

/-- **ML-KEM-768: the secret is recovered from a ternary cover.** -/
theorem stage34DecodableTuple_of_cover_768
    (g K R_gf2 W_gf2 q_meas : ℕ)
    (extractFn : FiltrationExtractFn ⟨3, 2, 2, 10, 4⟩ g K R_gf2 W_gf2 q_meas)
    (key : Minimal.MLKEMLike.KeyCoins ⟨3, 2, 2, 10, 4⟩ 256 3329)
    (hdec : MLWE.Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e))
    (huniq : UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e))
    (meas : Fin q_meas → Crypto.Word)
    (hcover : keySecretWords key ∈
      TernaryCube (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas))
    (hsmall : ∀ (c : Fin (3 ^ K)) (idx : Fin (3 * 256)),
      (absSmallWord (ternaryComb (filtrationCentre extractFn key meas)
        (filtrationVecs extractFn key meas) c idx)).toNat ≤ 2)
    (hresid : ∀ (c : Fin (3 ^ K)),
      checkNorm3329Nat 3 (filtrationAFlat key) (filtrationTFlat key)
        (ternaryComb (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas) c) ≤ 1775 →
        ∀ i : Fin 3, ∀ j : Fin 256,
          (checkResidualInt 3 (filtrationAFlat key) (filtrationTFlat key)
            (ternaryComb (filtrationCentre extractFn key meas)
              (filtrationVecs extractFn key meas) c) i j).natAbs ≤ 2) :
    Stage34DecodableTuple g K 1775 R_gf2 W_gf2 key
      (extractFn (fun idx => (memOf key.publicKey) idx.1) meas) :=
  stage34DecodableTuple_of_filtrationListHit_768 g K R_gf2 W_gf2 q_meas extractFn key hdec huniq meas
    (stage2FiltrationListHit_of_cover g K 1775 R_gf2 W_gf2 q_meas extractFn key meas
      hcover hsmall hresid)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in

/-- **ML-KEM-1024: the secret is recovered from a ternary cover.** -/
theorem stage34DecodableTuple_of_cover_1024
    (g K R_gf2 W_gf2 q_meas : ℕ)
    (extractFn : FiltrationExtractFn ⟨4, 2, 2, 11, 5⟩ g K R_gf2 W_gf2 q_meas)
    (key : Minimal.MLKEMLike.KeyCoins ⟨4, 2, 2, 11, 5⟩ 256 3329)
    (hdec : MLWE.Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e))
    (huniq : UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e))
    (meas : Fin q_meas → Crypto.Word)
    (hcover : keySecretWords key ∈
      TernaryCube (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas))
    (hsmall : ∀ (c : Fin (3 ^ K)) (idx : Fin (4 * 256)),
      (absSmallWord (ternaryComb (filtrationCentre extractFn key meas)
        (filtrationVecs extractFn key meas) c idx)).toNat ≤ 2)
    (hresid : ∀ (c : Fin (3 ^ K)),
      checkNorm3329Nat 4 (filtrationAFlat key) (filtrationTFlat key)
        (ternaryComb (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas) c) ≤ 2215 →
        ∀ i : Fin 4, ∀ j : Fin 256,
          (checkResidualInt 4 (filtrationAFlat key) (filtrationTFlat key)
            (ternaryComb (filtrationCentre extractFn key meas)
              (filtrationVecs extractFn key meas) c) i j).natAbs ≤ 2) :
    Stage34DecodableTuple g K 2215 R_gf2 W_gf2 key
      (extractFn (fun idx => (memOf key.publicKey) idx.1) meas) :=
  stage34DecodableTuple_of_filtrationListHit_1024 g K R_gf2 W_gf2 q_meas extractFn key hdec huniq meas
    (stage2FiltrationListHit_of_cover g K 2215 R_gf2 W_gf2 q_meas extractFn key meas
      hcover hsmall hresid)

/-! ## 5. The degenerate `K = 0` case used by the shipped `extractFn` -/

/-- **`K = 0` (shipped box verifier).** `mlkemFullExtractBoxFn` ends in
`mkStage34Tuple d 1 1 0 (fun _ => 0) best`, so its `vecs : Fin (0 * (p.rank * 256)) → Crypto.Word`
component is empty, `3^K = 1`, and the ternary cube collapses to its centre. Hence for that
`extractFn` the cover hypothesis is just "the Babai centre *is* the secret" — i.e. the concrete
pipeline today selects a single candidate (from `extractCandsFromProjectorsSpec`, the split-projection
slots) and the box verifier checks it. The genuinely relaxed `3^K = 81 / 81 / 59049` interface
requires the enumerating `extractFn` (`mlkemTernaryEnumQProc`, `mlkemEnumStage134Body`). -/
theorem stage2FiltrationListHit_of_centre_eq {p : Minimal.MLKEMLike.ParameterSet}
    (g R R_gf2 W_gf2 q_meas : ℕ)
    (extractFn : FiltrationExtractFn p g 0 R_gf2 W_gf2 q_meas)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (meas : Fin q_meas → Crypto.Word)
    (hcentre : filtrationCentre extractFn key meas = keySecretWords key)
    (hsmall : ∀ (idx : Fin (p.rank * 256)),
      (absSmallWord (filtrationCentre extractFn key meas idx)).toNat ≤ p.η₁)
    (hresid : checkNorm3329Nat p.rank (filtrationAFlat key) (filtrationTFlat key)
        (filtrationCentre extractFn key meas) ≤ R →
        ∀ i : Fin p.rank, ∀ j : Fin 256,
          (checkResidualInt p.rank (filtrationAFlat key) (filtrationTFlat key)
            (filtrationCentre extractFn key meas) i j).natAbs ≤ p.η₁) :
    Stage2FiltrationListHit g 0 R R_gf2 W_gf2 q_meas extractFn key meas := by
  obtain ⟨σ, hσ⟩ := mem_ternaryCube_base (filtrationCentre extractFn key meas)
    (filtrationVecs extractFn key meas)
  refine stage2FiltrationListHit_of_cover g 0 R R_gf2 W_gf2 q_meas extractFn key meas
    ⟨σ, by rw [← hcentre]; exact hσ⟩ ?_ ?_
  · intro c idx
    have hc0 : c.1 = 0 := by omega
    have hz : ∀ n : ℕ, ternaryDigit c.1 n = 0 := by
      rw [hc0]; intro n; simp [ternaryDigit]
    have hre : ternaryComb (filtrationCentre extractFn key meas)
        (filtrationVecs extractFn key meas) c idx = filtrationCentre extractFn key meas idx :=
      ternaryComb_of_digits_zero _ _ c hz idx
    rw [hre]
    exact hsmall idx
  · intro c hc i j
    have hc0 : c.1 = 0 := by omega
    have hz : ∀ n : ℕ, ternaryDigit c.1 n = 0 := by
      rw [hc0]; intro n; simp [ternaryDigit]
    have hre : ternaryComb (filtrationCentre extractFn key meas)
        (filtrationVecs extractFn key meas) c = filtrationCentre extractFn key meas :=
      funext fun idx => ternaryComb_of_digits_zero _ _ c hz idx
    rw [hre] at hc
    exact hresid hc i j

/-! ## 6. Transferring a cover success bound into `hstage2_filt` for the concrete bank -/

open Classical

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in

/-- **Pointwise transfer at the concrete bank width.** For ML-KEM-512 with the fixed list level
`K = J - 1 = 4` (so a `3^4 = 81` element ternary list) and the verifier radius `R = 1785`, at an
arbitrary measurement width `q_meas` (instantiate it at the concrete bank width), the
indicator of "the secret lies in the ternary cube about the recovered Babai centre" is at most the
indicator of `Stage2FiltrationListHit`, provided the two box checks over the cube's members hold.
Feeding this pointwise bound through `Comp.val_map_mono` turns a lattice-cover success bound into
the `hstage2_filt` argument of `mlkem512_placedBank_cube`, so the probability statement in the
certificate is about *short vectors of the recovered lattice* rather than about a rank-1 projector. -/
theorem cubeHit_le_filtrationListHit_indicator_512
    {g R_gf2 W_gf2 q_meas : ℕ}
    (extractFn : FiltrationExtractFn ⟨2, 3, 2, 10, 4⟩ g 4 R_gf2 W_gf2 q_meas)
    (key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329)
    (meas : Fin q_meas → Crypto.Word)
    (hsmall : ∀ (c : Fin (3 ^ 4)) (idx : Fin (2 * 256)),
      (absSmallWord (ternaryComb (filtrationCentre extractFn key meas)
        (filtrationVecs extractFn key meas) c idx)).toNat ≤ 3)
    (hresid : ∀ (c : Fin (3 ^ 4)),
      checkNorm3329Nat 2 (filtrationAFlat key) (filtrationTFlat key)
        (ternaryComb (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas) c) ≤
        1785 →
        ∀ i : Fin 2, ∀ j : Fin 256,
          (checkResidualInt 2 (filtrationAFlat key) (filtrationTFlat key)
            (ternaryComb (filtrationCentre extractFn key meas)
              (filtrationVecs extractFn key meas) c) i j).natAbs ≤ 3) :
    (if keySecretWords key ∈
        TernaryCube (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas)
      then (1 : ℝ) else 0) ≤
      (if Stage2FiltrationListHit g 4 1785 R_gf2 W_gf2 q_meas extractFn key meas
        then 1 else 0) := by
  by_cases hcube : keySecretWords key ∈
      TernaryCube (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas)
  · rw [ite_eq_left hcube,
      ite_eq_left (stage2FiltrationListHit_of_cover g 4 1785 R_gf2 W_gf2
        q_meas extractFn key meas hcube hsmall hresid)]
  · rw [ite_eq_right hcube]
    exact ite_nonneg zero_le_one le_rfl

/-! ## 7. A `K`-generic pack procedure

`mkStage34TupleProc` (`MLKEMDirectStage34PackStmt.lean:59`) declares
`var vecs : vec (0 * (d * 256))`, so it cannot be used as the tail of an `extract` procedure whose
output block is `3^K`-wide, which is what `Stage2FiltrationListHit ... K ...` needs. This clone makes
that block width a parameter. It writes the zero directions, so the resulting `3^K`-element
enumeration is `3^K` copies of the centre: the *type* of the cube interface is now realizable, while
a cube with genuinely distinct members still needs the directions filled in (see the note below). -/

proc mkStage34TupleCubeProc (d K : ℕ)
    (in s_cand : vec (d * 256))
    (var gf2_in : vec (1 * 1))
    (var Q : vec ((d * 256) * (d * 256)))
    (var P : vec ((d * 256) * (d * 256)))
    (var B0 : vec (1 * (d * 256)))
    (var target : vec (d * 256))
    (var vecs : vec (K * (d * 256)))
    using Arity.empty.withCoin.qsig :=
  zeroVecProc (1 * 1) gf2_in
  writeIdMat64Proc (d * 256) Q
  writeIdMat64Proc (d * 256) P
  for i in range (d * 256) do
    B0[i] := s_cand[i]
  copyVecProc (d * 256) s_cand target
  zeroVecProc (K * (d * 256)) vecs

/-- Exact denotation of the `K`-generic pack procedure: the same tuple as `mkStage34Tuple d 1 1 K`,
with the `vecs` block zeroed. -/
theorem den_mkStage34TupleCubeProc (d K : ℕ)
    (s_cand : Fin (d * 256) → Crypto.Word)
    (gf2_in : Fin (1 * 1) → Crypto.Word)
    (Q P : Fin ((d * 256) * (d * 256)) → Crypto.Word)
    (B0 : Fin (1 * (d * 256)) → Crypto.Word)
    (target : Fin (d * 256) → Crypto.Word)
    (vecs : Fin (K * (d * 256)) → Crypto.Word) :
    ⟦mkStage34TupleCubeProc d K⟧ { s_cand } { gf2_in, Q, P, B0, target, vecs } =
      .done (let res := mkStage34Tuple d 1 1 K (fun _ => 0) s_cand
             (res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2, ())) := by
  run_proc [mkStage34TupleCubeProc, den_zeroVecProc, den_writeIdMat64Proc, den_copyVecProc]
  simp only [mkStage34Tuple]
  congr 1; congr 1; congr 1; congr 1; congr 1
  funext idx
  have hB0 : ∀ (k : ℕ) (hk : k ≤ d * 256),
      Fin.foldl k (fun acc (i : Fin k) =>
        Function.update acc ⟨i.val, by omega⟩ (s_cand ⟨i.val, by omega⟩)) B0 =
      fun j : Fin (1 * (d * 256)) => if j.val < k then s_cand ⟨j.val, by omega⟩ else B0 j := by
    intro k; induction k with
    | zero => intro _; funext j; simp
    | succ m ih =>
        intro hm
        rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        funext j
        by_cases hjm : j = ⟨m, by omega⟩
        · subst hjm; simp
        · rw [Function.update_of_ne hjm]
          have hne : j.val ≠ m := fun h => hjm (Fin.ext h)
          by_cases hlt : j.val < m
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · have hge : ¬(j.val < m + 1) := by omega
            simp [hlt, hge]
  have := congrFun (hB0 (d * 256) le_rfl) idx
  have hlt : idx.val < d * 256 := by omega
  change Fin.foldl (d * 256) (fun acc (i : Fin (d * 256)) =>
    Function.update acc ⟨i.val, by omega⟩ (s_cand i)) B0 idx = s_cand ⟨idx.val, by omega⟩
  simpa [hlt] using this

/-- **`K`-generic Stage 3 projector-to-tuple procedure**: the box procedure of
`MLKEMDirectStackComplete.lean:56` with the direction block widened from `0` to `K`. -/
proc stage3ProjectorsToTupleCubeProc (d K cap k η₁ R : ℕ)
    (in A_mat : vec (d * (d * 256)))
    (in t_vec : vec (d * 256))
    (in gs : vec (k * (((2 * d + 1) * 256) * ((2 * d + 1) * 256))))
    (var gf2_in : vec (1 * 1))
    (var Q : vec ((d * 256) * (d * 256)))
    (var P : vec ((d * 256) * (d * 256)))
    (var B0 : vec (1 * (d * 256)))
    (var target : vec (d * 256))
    (var vecs : vec (K * (d * 256)))
    using Arity.empty.withCoin.qsig :=
  var ps : vec (cap * (((2 * d + 1) * 256) * ((2 * d + 1) * 256)))
  var active : vec cap
  var sumP : vec (((2 * d + 1) * 256) * ((2 * d + 1) * 256))
  var cands : vec (cap * (d * 256))
  var best : vec (d * 256)
  splitProjLoopCleanProc ((2 * d + 1) * 256) cap k gs ps active sumP
  extractCandsFromProjectorsProc d cap ps cands
  mlkemSelectValidCandBoxProc d cap η₁ R A_mat t_vec cands best
  mkStage34TupleCubeProc d K best gf2_in Q P B0 target vecs

/-- Exact denotation of `stage3ProjectorsToTupleCubeProc`, at the same `splitProjLoopSpec` /
`extractCandsFromProjectorsSpec` / box-selection semantics as the box version. -/
theorem den_stage3ProjectorsToTupleCubeProc (d K cap k η₁ R : ℕ)
    (hd : d ≤ 4) (hη : η₁ ≤ 3) (hcap : cap < 2 ^ wordBits) (hR : R < 2 ^ 64)
    (A_mat : Fin (d * (d * 256)) → Crypto.Word)
    (t_vec : Fin (d * 256) → Crypto.Word)
    (gs : Fin (k * (((2 * d + 1) * 256) * ((2 * d + 1) * 256))) → Crypto.Word)
    (gf2_in : Fin (1 * 1) → Crypto.Word)
    (Q : Fin ((d * 256) * (d * 256)) → Crypto.Word)
    (P : Fin ((d * 256) * (d * 256)) → Crypto.Word)
    (B0 : Fin (1 * (d * 256)) → Crypto.Word)
    (target : Fin (d * 256) → Crypto.Word)
    (vecs : Fin (K * (d * 256)) → Crypto.Word) :
    let A_flat : Fin (d * d * 256) → Crypto.Word :=
      fun idx => A_mat ⟨idx.1, by have := idx.2; nlinarith⟩
    let res := splitProjLoopSpec ((2 * d + 1) * 256) cap k (getSlotMat ((2 * d + 1) * 256) k gs)
    let cands := extractCandsFromProjectorsSpec d cap res.1
    let check : (Fin (d * 256) → Crypto.Word) → Bool :=
      fun c => decide (checkCandBoxProp d η₁ R A_flat t_vec c)
    let best := (selectFirstCand check cands (fun _ => 0)).2
    let tup := mkStage34Tuple d 1 1 K (fun _ => 0) best
    ⟦stage3ProjectorsToTupleCubeProc d K cap k η₁ R⟧
        { A_mat, t_vec, gs } { gf2_in, Q, P, B0, target, vecs } =
      .done { gf2_in := tup.1, Q := tup.2.1, P := tup.2.2.1,
              B0 := tup.2.2.2.1, target := tup.2.2.2.2.1, vecs := tup.2.2.2.2.2 } := by
  intro A_flat res cands check best tup
  have hsel := den_mlkemSelectValidCandBoxProc d cap η₁ R hd hη hR A_mat t_vec cands (fun _ => 0)
  dsimp only [A_flat, res, cands, check, best] at hsel ⊢
  run_proc [stage3ProjectorsToTupleCubeProc,
    den_splitProjLoopCleanProc ((2 * d + 1) * 256) cap k hcap,
    den_extractCandsFromProjectorsProc d cap]
  rw [hsel]
  run_proc [den_mkStage34TupleCubeProc d K]

/-! ## 8. The complete `K`-wide classical `extract`

`mlkemFullExtractBoxProc` / `mlkemFullExtractBoxStmt` / `mlkemFullExtractBoxFn`
(`MLKEMDirectStackComplete.lean:110,133,147`) are the `K = 0` instance. Cloning them with `K` as a
parameter gives the `extract`, `extractFn` and `hextract` arguments of
`mlkem512_directFullSolver_of_filtrationListHit`. The measurement-register count becomes `k · L`
(for ML-KEM-512: `5·5·128 · 28 = 89600` rows of `(2d+1)²·128 = 3200` words), which makes the input
width `14 · (89600 · 3200) = 14 · (5·5·128 · 28 · 3200)` — exactly the width produced by the
14-layer Stage 2 bank, so the two compose without a re-chunking step. -/

/-- Public-key parse + 14-layer RREF + generator extraction + `K`-wide projector/tuple stage. -/
proc mlkemFullExtractCubeProc (d K R_bank cap k η₁ R_norm : ℕ)
    (hd : 1 ≤ d) (_hk : k ≤ (2 * d + 1) * (2 * d + 1) * 128)
    (in pk : vec (mlkemFullPubKeyWords d))
    (in meas : vec (14 * (R_bank * ((2 * d + 1) * (2 * d + 1) * 128))))
    (var gf2_in : vec (1 * 1))
    (var Q : vec ((d * 256) * (d * 256)))
    (var P : vec ((d * 256) * (d * 256)))
    (var B0 : vec (1 * (d * 256)))
    (var target : vec (d * 256))
    (var vecs : vec (K * (d * 256)))
    using Arity.empty.withCoin.qsig :=
  var A_mat : vec (d * (d * 256))
  var t_vec : vec (d * 256)
  var gs : vec (k * (((2 * d + 1) * 256) * ((2 * d + 1) * 256)))
  var rrefBanks : vec (14 * (R_bank * ((2 * d + 1) * (2 * d + 1) * 128)))
  var pivCols : vec (14 * R_bank)
  mlkemParsePubKeyQProc d hd pk A_mat t_vec
  rrefAll14LayersProc (2 * d + 1) R_bank meas rrefBanks pivCols
  extractAllGensProc (2 * d + 1) R_bank k (by omega) rrefBanks pivCols gs
  stage3ProjectorsToTupleCubeProc d K cap k η₁ R_norm A_mat t_vec gs gf2_in Q P B0 target vecs

/-- `mlkemFullExtractCubeProc` packaged as the exact `extract` `Stmt`. -/
def mlkemFullExtractCubeStmt (d K R_bank cap k η₁ R_norm : ℕ)
    (hd : 1 ≤ d) (hk : k ≤ (2 * d + 1) * (2 * d + 1) * 128) :
    Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords d) .one),
       .data (.vec (14 * (R_bank * ((2 * d + 1) * (2 * d + 1) * 128))) .one)]
      [.data (.vec (1 * 1) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec (1 * (d * 256)) .one),
       .data (.vec (d * 256) .one),
       .data (.vec (K * (d * 256)) .one)] [] :=
  mlkemFullExtractCubeProc d K R_bank cap k η₁ R_norm hd hk

/-- Pure `extractFn` matching `mlkemFullExtractCubeStmt`. -/
noncomputable def mlkemFullExtractCubeFn (d K R_bank cap k η₁ R_norm : ℕ)
    (hk : k ≤ (2 * d + 1) * (2 * d + 1) * 128)
    (pk : Fin (mlkemFullPubKeyWords d) → Crypto.Word)
    (meas : Fin (14 * (R_bank * ((2 * d + 1) * (2 * d + 1) * 128))) → Crypto.Word) :
    (Fin (1 * 1) → Crypto.Word) ×
    (Fin ((d * 256) * (d * 256)) → Crypto.Word) ×
    (Fin ((d * 256) * (d * 256)) → Crypto.Word) ×
    (Fin (1 * (d * 256)) → Crypto.Word) ×
    (Fin (d * 256) → Crypto.Word) ×
    (Fin (K * (d * 256)) → Crypto.Word) :=
  let A_mat := parsedAOfPk d pk
  let t_vec := parsedTOfPk d pk
  let A_flat : Fin (d * d * 256) → Crypto.Word :=
    fun idx => A_mat ⟨idx.1, by have := idx.2; nlinarith⟩
  let gs := mlkemFullExtractGens d R_bank k hk meas
  let res := splitProjLoopSpec ((2 * d + 1) * 256) cap k (getSlotMat ((2 * d + 1) * 256) k gs)
  let cands := extractCandsFromProjectorsSpec d cap res.1
  let check : (Fin (d * 256) → Crypto.Word) → Bool :=
    fun c => decide (checkCandBoxProp d η₁ R_norm A_flat t_vec c)
  let best := (selectFirstCand check cands (fun _ => 0)).2
  mkStage34Tuple d 1 1 K (fun _ => 0) best

/-- Exact existential-free denotation of `mlkemFullExtractCubeStmt`, i.e. the `hextract` argument. -/
theorem den_mlkemFullExtractCubeStmt (d K R_bank cap k η₁ R_norm : ℕ)
    (hd : 1 ≤ d) (hd4 : d ≤ 4) (hη : η₁ ≤ 3) (hcap : cap < 2 ^ wordBits) (hR : R_norm < 2 ^ 64)
    (hk : k ≤ (2 * d + 1) * (2 * d + 1) * 128)
    (hC : (2 * d + 1) * (2 * d + 1) * 128 < 2 ^ wordBits)
    (pk : Fin (mlkemFullPubKeyWords d) → Crypto.Word)
    (meas : Fin (14 * (R_bank * ((2 * d + 1) * (2 * d + 1) * 128))) → Crypto.Word)
    (w0 : Ctx.Val
      [.data (.vec (1 * 1) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec (1 * (d * 256)) .one),
       .data (.vec (d * 256) .one),
       .data (.vec (K * (d * 256)) .one)]) :
    let tup := mlkemFullExtractCubeFn d K R_bank cap k η₁ R_norm hk pk meas
    (mlkemFullExtractCubeStmt d K R_bank cap k η₁ R_norm hd hk).den (pk, meas, ()) w0 =
      .done (tup.1, tup.2.1, tup.2.2.1, tup.2.2.2.1, tup.2.2.2.2.1, tup.2.2.2.2.2, ()) := by
  rcases w0 with ⟨gf2_in, Q, P, B0, target, vecs, ⟨⟩⟩
  have hparse := den_mlkemParsePubKeyQProc d hd pk (fun _ => 0) (fun _ => 0)
  have hrref := den_rrefAll14LayersProc (2 * d + 1) R_bank meas (fun _ => 0) (fun _ => 0)
  dsimp only at hrref
  have hgens := den_extractAllGensProc (2 * d + 1) R_bank k (by omega) hk hC
    (rrefAll14LayersFold (2 * d + 1) R_bank meas (fun _ => 0) (fun _ => 0)).1
    (rrefAll14LayersFold (2 * d + 1) R_bank meas (fun _ => 0) (fun _ => 0)).2 (fun _ => 0)
  change ⟦mlkemFullExtractCubeProc d K R_bank cap k η₁ R_norm hd hk⟧ { pk, meas }
      { gf2_in, Q, P, B0, target, vecs } = _
  run_proc [mlkemFullExtractCubeProc, hparse, hrref, hgens,
    den_stage3ProjectorsToTupleCubeProc d K cap k η₁ R_norm hd4 hη hcap hR]
  rfl

/-! ## 9. The cube with a zero direction block is its centre -/

/-- Adding or subtracting the zero word leaves a word unchanged. -/
private theorem ternaryStepWord_zero (d : ℕ) (acc : Crypto.Word) :
    ternaryStepWord d acc (0 : Crypto.Word) = acc := by
  unfold ternaryStepWord
  by_cases h1 : d = 1
  · rw [ite_eq_left h1]; bv_decide
  · rw [ite_eq_right h1]
    by_cases h2 : d = 2
    · rw [ite_eq_left h2]; bv_decide
    · rw [ite_eq_right h2]

/-- **Enumerating with a zero direction block returns the centre at every index** (compare
`ternaryComb_zeroCode`, which does so for one index). -/
theorem ternaryComb_zeroVecs {d K : ℕ} (base : Fin (d * 256) → Crypto.Word)
    (c : Fin (3 ^ K)) (idx : Fin (d * 256)) :
    ternaryComb base (fun _ => (0 : Crypto.Word)) c idx = base idx := by
  unfold ternaryComb
  have hstep : (fun (acc : Crypto.Word) (r : Fin K) =>
      ternaryStepWord (ternaryDigit c.1 r.1) acc
        ((fun _ => (0 : Crypto.Word)) (finProdFinEquiv (r, idx)))) =
      (fun (_acc : Crypto.Word) (_r : Fin K) => _acc) := by
    funext acc r
    show ternaryStepWord (ternaryDigit c.1 r.1) acc (0 : Crypto.Word) = acc
    exact ternaryStepWord_zero _ acc
  rw [hstep]
  exact Fin.foldl_idStep (base idx) K

/-- **The cube about a centre with no directions is the singleton `{centre}`**, so membership is an
equation. Combined with `mkStage34Tuple`'s zero direction block this is what the current
instantiation of the cover hypothesis really says. -/
theorem mem_TernaryCube_zeroVecs_iff {d K : ℕ} (base : Fin (d * 256) → Crypto.Word)
    (x : Fin (d * 256) → Crypto.Word) :
    x ∈ TernaryCube base ((fun _ => (0 : Crypto.Word)) :
        Fin (K * (d * 256)) → Crypto.Word) ↔ x = base := by
  constructor
  · rintro ⟨σ, hσ⟩
    funext idx
    rw [hσ idx, ternaryComb_zeroVecs]
  · intro h
    subst h
    exact mem_ternaryCube_base _ _

/-! ## 10. Cover with a zero direction block, in fully generic form -/

/-- **Generic zero-direction cover lemma.** With `extractFn` left as a parameter (so no definition
needs to be unfolded to elaborate this), a cover statement whose direction block is zero turns into
`Stage2FiltrationListHit` using only per-coordinate facts about the secret words themselves. -/
theorem stage34_cube_hit_of_zeroVecs_cover {p : Minimal.MLKEMLike.ParameterSet}
    (g K R R_gf2 W_gf2 q_meas : ℕ)
    (extractFn : FiltrationExtractFn p g K R_gf2 W_gf2 q_meas)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (meas : Fin q_meas → Crypto.Word)
    (hvec : filtrationVecs extractFn key meas = fun _ => (0 : Crypto.Word))
    (hsmall0 : ∀ idx : Fin (p.rank * 256),
      (absSmallWord (keySecretWords key idx)).toNat ≤ p.η₁)
    (hresid0 : ∀ i : Fin p.rank, ∀ j : Fin 256,
      (checkResidualInt p.rank (filtrationAFlat key) (filtrationTFlat key)
        (keySecretWords key) i j).natAbs ≤ p.η₁) :
    keySecretWords key ∈
        TernaryCube (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas) →
      Stage2FiltrationListHit g K R R_gf2 W_gf2 q_meas extractFn key meas := by
  intro hcov
  have hcov0 : keySecretWords key ∈
      TernaryCube (filtrationCentre extractFn key meas)
        ((fun _ => (0 : Crypto.Word)) : Fin (K * (p.rank * 256)) → Crypto.Word) := by
    rw [← hvec]
    exact hcov
  have hsec : keySecretWords key = filtrationCentre extractFn key meas :=
    Iff.mp (mem_TernaryCube_zeroVecs_iff _ _) hcov0
  refine stage2FiltrationListHit_of_cover g K R R_gf2 W_gf2 q_meas extractFn key meas hcov ?_ ?_
  · intro c idx
    rw [hvec, ternaryComb_zeroVecs, ← hsec]
    exact hsmall0 idx
  · intro c _hn i j
    have heq : ternaryComb (filtrationCentre extractFn key meas)
        ((fun _ => (0 : Crypto.Word)) : Fin (K * (p.rank * 256)) → Crypto.Word) c =
        keySecretWords key := by
      funext idx
      rw [ternaryComb_zeroVecs, ← hsec]
    rw [hvec, heq]
    exact hresid0 i j

/-- **Pointwise indicator transfer with the box checks derived internally.** Generic in the extract
function, so applying it costs nothing: the cover indicator bounds the hit indicator provided the
direction block is zero and the secret words themselves pass the two box checks - which they always
do, by `MLKEMFilterVerify.lean:62`. -/
theorem cubeHit_le_indicator_of_secretBox {p : Minimal.MLKEMLike.ParameterSet}
    (g K R R_gf2 W_gf2 q_meas : ℕ)
    (extractFn : FiltrationExtractFn p g K R_gf2 W_gf2 q_meas)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (meas : Fin q_meas → Crypto.Word)
    (hvec : filtrationVecs extractFn key meas = fun _ => (0 : Crypto.Word))
    (hsmall0 : ∀ idx : Fin (p.rank * 256),
      (absSmallWord (keySecretWords key idx)).toNat ≤ p.η₁)
    (hresid0 : ∀ i : Fin p.rank, ∀ j : Fin 256,
      (checkResidualInt p.rank (filtrationAFlat key) (filtrationTFlat key)
        (keySecretWords key) i j).natAbs ≤ p.η₁) :
    (if keySecretWords key ∈
        TernaryCube (filtrationCentre extractFn key meas)
          (filtrationVecs extractFn key meas) then (1 : ℝ) else 0) ≤
      (if Stage2FiltrationListHit g K R R_gf2 W_gf2 q_meas extractFn key meas then 1 else 0) := by
  by_cases hcov : keySecretWords key ∈
      TernaryCube (filtrationCentre extractFn key meas) (filtrationVecs extractFn key meas)
  · refine le_of_eq ?_
    rw [ite_eq_left hcov, ite_eq_left]
    exact stage34_cube_hit_of_zeroVecs_cover g K R R_gf2 W_gf2 q_meas extractFn key meas
      hvec hsmall0 hresid0 hcov
  · rw [ite_eq_right hcov]
    exact ite_nonneg zero_le_one le_rfl

end QL.MLKEMn256
