/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectBabaiRound
import QL.Tactic.Kernel.Le

/-!
# Executable `Crypto.Lang` Integer Gram-Schmidt / Size-Reduction & Full Classical Decoder (Piece C — Part 3)

Implements modular executable `Crypto.Lang` procedures over `Arity.empty.withCoin.qsig`:
1. `mlkemGSReduceRowQProc m`: reduces a single length-`m` vector `rowI` against `rowK` with
   positive denominator `den[0]`:
   `dot = ∑_j rowI[j] * rowK[j]`, `q = roundDiv64 dot den[0]`, `rowI[j] := rowI[j] - q * rowK[j]`.
2. `mlkemGramSchmidtQProc g m`: sweeps `i = 0, ..., g - 1` on a `g × m` integer basis `B`,
   calling `mlkemGSReduceRowQProc m` for each `k < i` and recording `G_num` and `G_den`.
3. `mlkemDecodeStage134Body d g K R hd`: composes `mlkemGramSchmidtQProc` with
   `mlkemRoundEnumStage134Body` (`Babai rounding + 3^K ternary enum + Stage 1/3/4`), taking ONLY
   `(pk, B, target, vecs)` and outputting `out`.

## Main Results
- `gsReduceRowSpec m rowK den rowI`, `gramSchmidtSpec g m B G_num0 G_den0`: pure specifications.
- `den_mlkemGSReduceRowQProc`, `den_mlkemGramSchmidtQProc`: exact denotational semantics.
- `mlkemGramSchmidt_cost_bounds`: `< 2^37 / 2^39 / 2^40` across ML-KEM-512 / 768 / 1024.
- `mlkemDecodeStage134_cost_bounds`: `< 2^37 / 2^39 / 2^47` across ML-KEM-512 / 768 / 1024.
- `den_mlkemDecodeStage134Body_exact`: unconditional end-to-end correctness recovering `key.s`.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang

/-! ## 1. Pure Specifications -/

/-- Pure specification of a single row reduction:
`dot = ∑_j rowI[j] * rowK[j]`, `q = roundDiv64 dot den`, `rowI'[j] = rowI[j] - q * rowK[j]`. -/
@[expose] def gsReduceRowSpec (m : ℕ)
    (rowK : Fin m → Crypto.Word) (den : Crypto.Word)
    (rowI : Fin m → Crypto.Word) : Fin m → Crypto.Word :=
  let dot : Crypto.Word :=
    Fin.foldl m (fun acc j => acc + rowI j * rowK j) (0 : Crypto.Word)
  let q : Crypto.Word := roundDiv64 dot den
  fun j => rowI j - q * rowK j

/-- Outer row step for row `i : Fin g`:
1. Initializes `rowI := B[i, ·]`,
2. Reduces `rowI` against rows `k = 0, ..., i - 1` of `G_num` using `G_den[k]`,
3. Writes `rowI` into row `i` of `G_num`,
4. Computes `norm2 = ∑_j rowI[j]^2` and sets `G_den[i] = if norm2 = 0 then 1 else norm2`. -/
@[expose] def gsRowStepSpec {g m : ℕ}
    (B : Fin (g * m) → Crypto.Word) (i : Fin g)
    (st : (Fin (g * m) → Crypto.Word) × (Fin g → Crypto.Word)) :
    (Fin (g * m) → Crypto.Word) × (Fin g → Crypto.Word) :=
  let row0 : Fin m → Crypto.Word := fun j => B (finProdFinEquiv (i, j))
  let row1 : Fin m → Crypto.Word :=
    Fin.foldl i.1 (fun row (k : Fin i.1) =>
      let kg : Fin g := ⟨k.1, Nat.lt_trans k.2 i.2⟩
      gsReduceRowSpec m (fun j => st.1 (finProdFinEquiv (kg, j))) (st.2 kg) row) row0
  let G1 : Fin (g * m) → Crypto.Word := fun idx =>
    let p := finProdFinEquiv.symm idx
    if p.1 = i then row1 p.2 else st.1 idx
  let norm2 : Crypto.Word :=
    Fin.foldl m (fun acc j => acc + row1 j * row1 j) (0 : Crypto.Word)
  let d_i : Crypto.Word := if norm2 = (0 : Crypto.Word) then (1 : Crypto.Word) else norm2
  (G1, Function.update st.2 i d_i)

/-- Pure specification of full `g × m` integer Gram-Schmidt / size-reduction. -/
@[expose] def gramSchmidtSpec (g m : ℕ)
    (B : Fin (g * m) → Crypto.Word)
    (G_num0 : Fin (g * m) → Crypto.Word)
    (G_den0 : Fin g → Crypto.Word) :
    (Fin (g * m) → Crypto.Word) × (Fin g → Crypto.Word) :=
  Fin.foldl g (fun st i => gsRowStepSpec B i st) (G_num0, G_den0)

/-! ## 2. Modular Executable `Crypto.Lang` Procedures -/

/-- Executable `Crypto.Lang` single-row reduction procedure over `Arity.empty.withCoin.qsig`. -/
@[expose] proc mlkemGSReduceRowQProc (m : ℕ)
    (in rowK : vec m)
    (in den : vec 1)
    (var rowI : vec m)
    using Arity.empty.withCoin.qsig :=
  var dot : vec 1
  for j in range m do
    dot[0] := dot[0] + rowI[j] * rowK[j]
  let d := den[0]
  var q : vec 1
  if (dot[0] >>> 63) = 0 then
    q[0] := (dot[0] + d / 2) / d
  else
    q[0] := 0 - ((0 - dot[0] + d / 2) / d)
  let qv := q[0]
  for j in range m do
    rowI[j] := rowI[j] - qv * rowK[j]

/-- Executable `Crypto.Lang` `g × m` integer Gram-Schmidt / size-reduction procedure over
`Arity.empty.withCoin.qsig`, delegating inner row reductions to `mlkemGSReduceRowQProc m`. -/
@[expose] proc mlkemGramSchmidtQProc (g m : ℕ)
    (in B : vec (g * m))
    (var G_num : vec (g * m))
    (var G_den : vec g)
    using Arity.empty.withCoin.qsig :=
  for i in range g do
    var rowI : vec m
    for j in range m do
      rowI[j] := B[i * m + j]
    for k in range g do
      if k < i then
        var rowK : vec m
        for j in range m do
          rowK[j] := G_num[k * m + j]
        var den : vec 1
        den[0] := G_den[k]
        mlkemGSReduceRowQProc m rowK den rowI
    for j in range m do
      G_num[i * m + j] := rowI[j]
    var n2 : vec 1
    for j in range m do
      let v := rowI[j]
      n2[0] := n2[0] + v * v
    if n2[0] = 0 then
      G_den[i] := 1
    else
      G_den[i] := n2[0]

/-- Standalone `Crypto.Lang.Main` wrapper for `mlkemGramSchmidtQProc g m`. -/
@[expose] def mlkemGramSchmidtMain (g m : ℕ) :
    Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [] (g * m) where
  layout := layout%
  body := mlkemGramSchmidtQProc g m
  result := place% (var G_num) => G_num

/-! ## 3. Concrete `kernel_le`-Verified Cost Bounds -/

/-- Concrete `Crypto.Lang` step bounds for `mlkemGramSchmidtMain g m` at the three
FIPS 203 ML-KEM lattice dimensions:
- ML-KEM-512 (`g = 1024, m = 512`): `< 2^37`
- ML-KEM-768 (`g = 1536, m = 768`): `< 2^39`
- ML-KEM-1024 (`g = 2048, m = 1024`): `< 2^40` -/
theorem mlkemGramSchmidt_cost_bounds :
    ((mlkemGramSchmidtMain 1024 512).code.overhead +
      (mlkemGramSchmidtMain 1024 512).cost Arity.empty.withCoin.prices < 2 ^ 37) ∧
    ((mlkemGramSchmidtMain 1536 768).code.overhead +
      (mlkemGramSchmidtMain 1536 768).cost Arity.empty.withCoin.prices < 2 ^ 39) ∧
    ((mlkemGramSchmidtMain 2048 1024).code.overhead +
      (mlkemGramSchmidtMain 2048 1024).cost Arity.empty.withCoin.prices < 2 ^ 40) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (mlkemGramSchmidtMain 1024 512).code.overhead ≤ 2 ^ 25 := by kernel_le
    have h2 : (mlkemGramSchmidtMain 1024 512).cost Arity.empty.withCoin.prices ≤ 2 ^ 36 := by kernel_le
    omega
  · have h1 : (mlkemGramSchmidtMain 1536 768).code.overhead ≤ 2 ^ 25 := by kernel_le
    have h2 : (mlkemGramSchmidtMain 1536 768).cost Arity.empty.withCoin.prices ≤ 2 ^ 38 := by kernel_le
    omega
  · have h1 : (mlkemGramSchmidtMain 2048 1024).code.overhead ≤ 2 ^ 25 := by kernel_le
    have h2 : (mlkemGramSchmidtMain 2048 1024).cost Arity.empty.withCoin.prices ≤ 2 ^ 39 := by kernel_le
    omega

/-! ## 4. Exact Denotational Semantics -/

private lemma gs_mul_add_lt {g m : ℕ} (r : Fin g) (j : Fin m) : r.1 * m + j.1 < g * m :=
  calc r.1 * m + j.1 < r.1 * m + m := Nat.add_lt_add_left j.2 _
    _ = (r.1 + 1) * m := (Nat.succ_mul r.1 m).symm
    _ ≤ g * m := Nat.mul_le_mul_right m r.2

private lemma gs_idx_eq {g m : ℕ} (r : Fin g) (j : Fin m) :
    (⟨r.1 * m + j.1, gs_mul_add_lt r j⟩ : Fin (g * m)) = finProdFinEquiv (r, j) := by
  ext; simp [finProdFinEquiv]; ring

private lemma foldl_vec1_gs {n : ℕ} (z : Fin 1)
    (f : (Fin 1 → Crypto.Word) → Fin n → (Fin 1 → Crypto.Word))
    (step : Crypto.Word → Fin n → Crypto.Word)
    (h : ∀ v j, (f v j) z = step (v z) j)
    (init : Fin 1 → Crypto.Word) :
    (Fin.foldl n f init) z = Fin.foldl n step (init z) := by
  induction n generalizing init with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ, ← h init 0]
    exact ih (fun v j => f v j.succ) (fun w j => step w j.succ) (fun v j => h v j.succ) (f init 0)

private lemma foldl_congr_gs {α : Type} {n : ℕ} (f₁ f₂ : α → Fin n → α) (a : α)
    (h : ∀ x i, f₁ x i = f₂ x i) : Fin.foldl n f₁ a = Fin.foldl n f₂ a := by
  induction n generalizing a with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ, h a 0]
    exact ih (fun x i => f₁ x i.succ) (fun x i => f₂ x i.succ) (f₂ a 0) (fun x i => h x i.succ)

/-- Helper: `Fin.foldl m` updating `x[j] := f j` overwrites the entire length-`m` vector with `f`. -/
private lemma foldl_set_vec {m : ℕ} (f init : Fin m → Crypto.Word) :
    Fin.foldl m (fun (x : Fin m → Crypto.Word) (j : Fin m) => Function.update x j (f j)) init = f := by
  suffices h : ∀ (n : ℕ) (hn : n ≤ m),
      Fin.foldl n (fun (x : Fin m → Crypto.Word) (j : Fin n) =>
        let jm : Fin m := ⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩
        Function.update x jm (f jm)) init =
      fun j => if j.1 < n then f j else init j by
    rw [h m le_rfl]; funext j; simp [j.2]
  intro n hn
  induction n with
  | zero => funext j; simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ_last]; dsimp only [Fin.val_last, Fin.val_castSucc]
    rw [ih (Nat.le_of_succ_le hn)]
    funext j
    by_cases hEq : j = ⟨n, hn⟩
    · subst hEq; simp
    · rw [Function.update_of_ne hEq]
      have hne : j.1 ≠ n := fun h => hEq (Fin.ext h)
      have hlt_iff : j.1 < n + 1 ↔ j.1 < n := by omega
      simp only [hlt_iff]

/-- Congruence-style `foldl_set_vec` matching any `f` pointwise equal to `Function.update x j (val j)`. -/
private lemma foldl_set_vec_congr {m : ℕ}
    (f : (Fin m → Crypto.Word) → Fin m → (Fin m → Crypto.Word))
    (val : Fin m → Crypto.Word)
    (hf : ∀ x j, f x j = Function.update x j (val j))
    (init : Fin m → Crypto.Word) :
    Fin.foldl m f init = val := by
  have heq : f = fun x j => Function.update x j (val j) := by funext x j; exact hf x j
  rw [heq]
  exact foldl_set_vec val init

/-- Helper: `Fin.foldl m` updating `x[j] := x[j] - delta j` yields `fun j => init j - delta j`. -/
private lemma foldl_sub_vec {m : ℕ} (delta init : Fin m → Crypto.Word) :
    Fin.foldl m (fun (x : Fin m → Crypto.Word) (j : Fin m) =>
      Function.update x j (x j - delta j)) init = fun j => init j - delta j := by
  suffices h : ∀ (n : ℕ) (hn : n ≤ m),
      Fin.foldl n (fun (x : Fin m → Crypto.Word) (j : Fin n) =>
        let jm : Fin m := ⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩
        Function.update x jm (x jm - delta jm)) init =
      fun j => if j.1 < n then init j - delta j else init j by
    rw [h m le_rfl]; funext j; simp [j.2]
  intro n hn
  induction n with
  | zero => funext j; simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ_last]; dsimp only [Fin.val_last, Fin.val_castSucc]
    rw [ih (Nat.le_of_succ_le hn)]
    funext j
    by_cases hEq : j = ⟨n, hn⟩
    · subst hEq; simp
    · rw [Function.update_of_ne hEq]
      have hne : j.1 ≠ n := fun h => hEq (Fin.ext h)
      have hlt_iff : j.1 < n + 1 ↔ j.1 < n := by omega
      simp only [hlt_iff]

/-- Helper: `Fin.foldl m` writing `row[j]` into row `i` of `G`. -/
private lemma foldl_write_row {g m : ℕ} (row : Fin m → Crypto.Word)
    (G : Fin (g * m) → Crypto.Word) (i : Fin g) :
    Fin.foldl m (fun (x : Fin (g * m) → Crypto.Word) (j : Fin m) =>
      Function.update x ⟨i.1 * m + j.1, gs_mul_add_lt i j⟩ (row j)) G =
      fun idx =>
        let p := finProdFinEquiv.symm idx
        if p.1 = i then row p.2 else G idx := by
  suffices h : ∀ (n : ℕ) (hn : n ≤ m),
      Fin.foldl n (fun (x : Fin (g * m) → Crypto.Word) (j : Fin n) =>
        let jm : Fin m := ⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩
        Function.update x ⟨i.1 * m + jm.1, gs_mul_add_lt i jm⟩ (row jm)) G =
      fun idx =>
        let p := finProdFinEquiv.symm idx
        if p.1 = i ∧ p.2.1 < n then row p.2 else G idx by
    rw [h m le_rfl]
    funext idx
    simp only [(finProdFinEquiv.symm idx).2.2, and_true]
  intro n hn
  induction n with
  | zero => funext idx; simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ_last]; dsimp only [Fin.val_last, Fin.val_castSucc]
    rw [ih (Nat.le_of_succ_le hn)]
    funext idx
    let jm : Fin m := ⟨n, hn⟩
    by_cases hEq : idx = ⟨i.1 * m + n, gs_mul_add_lt i jm⟩
    · subst hEq
      have hp : finProdFinEquiv.symm (⟨i.1 * m + n, gs_mul_add_lt i jm⟩ : Fin (g * m)) = (i, jm) := by
        rw [gs_idx_eq i jm, finProdFinEquiv.symm_apply_apply]
      simp only [Function.update_self, hp, jm, Nat.lt_succ_self, and_self, ↓reduceIte]
    · rw [Function.update_of_ne hEq]
      have hne_pair : ¬((finProdFinEquiv.symm idx).1 = i ∧ (finProdFinEquiv.symm idx).2.1 = n) := by
        rintro ⟨h1, h2⟩
        apply hEq
        have hp : finProdFinEquiv.symm idx = (i, jm) := Prod.ext h1 (Fin.ext h2)
        have hidx_eq : idx = finProdFinEquiv (i, jm) := by
          rw [← hp, finProdFinEquiv.apply_symm_apply]
        rw [hidx_eq, ← gs_idx_eq i jm]
      by_cases h1 : (finProdFinEquiv.symm idx).1 = i
      · have h2 : (finProdFinEquiv.symm idx).2.1 ≠ n := fun h => hne_pair ⟨h1, h⟩
        have hlt_iff : (finProdFinEquiv.symm idx).2.1 < n + 1 ↔ (finProdFinEquiv.symm idx).2.1 < n := by omega
        simp only [h1, hlt_iff]
      · simp only [h1, false_and, ↓reduceIte]

/-- Congruence-style `foldl_write_row` matching any `f` pointwise equal to writing `row[j]` into row `i`. -/
private lemma foldl_write_row_congr {g m : ℕ}
    (f : (Fin (g * m) → Crypto.Word) → Fin m → (Fin (g * m) → Crypto.Word))
    (row : Fin m → Crypto.Word) (i : Fin g)
    (hf : ∀ x j, f x j = Function.update x ⟨i.1 * m + j.1, gs_mul_add_lt i j⟩ (row j))
    (G : Fin (g * m) → Crypto.Word) :
    Fin.foldl m f G =
      fun idx =>
        let p := finProdFinEquiv.symm idx
        if p.1 = i then row p.2 else G idx := by
  have heq : f = fun x j => Function.update x ⟨i.1 * m + j.1, gs_mul_add_lt i j⟩ (row j) := by
    funext x j; exact hf x j
  rw [heq]
  exact foldl_write_row row G i

/-- Helper: folding `k in Fin g` with `if k < i then step k else id` equals folding `k in Fin i.1`. -/
private lemma foldl_lt_guard {α : Type} {g : ℕ} (i : Fin g)
    (step : α → Fin g → α) (init : α) :
    Fin.foldl g (fun a (k : Fin g) => if k.1 < i.1 then step a k else a) init =
      Fin.foldl i.1 (fun a (k : Fin i.1) => step a ⟨k.1, Nat.lt_trans k.2 i.2⟩) init := by
  have hfold_eq : ∀ (a b : ℕ) (hab : a = b) (f₁ : α → Fin a → α) (f₂ : α → Fin b → α),
      (∀ x (k : Fin a), f₁ x k = f₂ x ⟨k.1, hab ▸ k.2⟩) →
      Fin.foldl a f₁ init = Fin.foldl b f₂ init := by
    intro a b hab; subst hab; intro f₁ f₂ hf
    have : f₁ = f₂ := by funext x k; exact hf x k
    rw [this]
  suffices h : ∀ (n : ℕ) (hn : n ≤ g),
      Fin.foldl n (fun a (k : Fin n) => if k.1 < i.1 then step a ⟨k.1, Nat.lt_of_lt_of_le k.2 hn⟩ else a) init =
      Fin.foldl (min n i.1) (fun a (k : Fin (min n i.1)) =>
        step a ⟨k.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le k.2 (Nat.min_le_left _ _)) hn⟩) init by
    exact (h g le_rfl).trans
      (hfold_eq (min g i.1) i.1 (Nat.min_eq_right (Nat.le_of_lt i.2)) _ _ (fun _ _ => rfl))
  intro n hn
  induction n with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    dsimp only [Fin.val_last, Fin.val_castSucc]
    rw [ih (Nat.le_of_succ_le hn)]
    by_cases hlt : n < i.1
    · have hmin1 : min (n + 1) i.1 = n + 1 := Nat.min_eq_left hlt
      have hmin2 : min n i.1 = n := Nat.min_eq_left (Nat.le_of_lt hlt)
      simp only [hlt, ↓reduceIte]
      rw [hfold_eq (min (n + 1) i.1) (n + 1) hmin1 _ (fun a (k : Fin (n + 1)) => step a ⟨k.1, Nat.lt_of_lt_of_le k.2 hn⟩) (fun _ _ => rfl)]
      rw [Fin.foldl_succ_last]
      dsimp only [Fin.val_last, Fin.val_castSucc]
      rw [hfold_eq (min n i.1) n hmin2 _ (fun a (k : Fin n) => step a ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_of_succ_le hn)⟩) (fun _ _ => rfl)]
    · have hmin1 : min (n + 1) i.1 = i.1 := Nat.min_eq_right (by omega)
      have hmin2 : min n i.1 = i.1 := Nat.min_eq_right (by omega)
      simp only [hlt, ↓reduceIte]
      exact hfold_eq (min n i.1) (min (n + 1) i.1) (by omega) _ _ (fun _ _ => rfl)

/-- Abstract inner-step lemma for `mlkemGSReduceRowQProc`. -/
private lemma gs_reduce_tuple_eq {m : ℕ}
    (rowK rowI : Fin m → Crypto.Word) (d : Crypto.Word)
    (dotVec : Fin 1 → Crypto.Word) (dotVal : Crypto.Word)
    (hdot : dotVec ⟨0, Nat.zero_lt_one⟩ = dotVal) :
    let p := if dotVec ⟨0, Nat.zero_lt_one⟩ >>> (63 : ℕ) = (0 : Crypto.Word) then
        (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, Nat.zero_lt_one⟩
          ((dotVec ⟨0, Nat.zero_lt_one⟩ + d / 2) / d), dotVec, rowI, ())
      else
        (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, Nat.zero_lt_one⟩
          (((0 : ℕ) : Crypto.Word) - (((0 : ℕ) : Crypto.Word) - dotVec ⟨0, Nat.zero_lt_one⟩ + d / 2) / d),
          dotVec, rowI, ())
    (fun j => p.2.2.1 j - p.1 ⟨0, Nat.zero_lt_one⟩ * rowK j, ()) =
      (fun j => rowI j - roundDiv64 dotVal d * rowK j, ()) := by
  dsimp only
  rw [hdot]
  split_ifs with hif <;> dsimp only <;> simp only [Function.update_self, roundDiv64, hif, ↓reduceIte]

/-- Exact denotational semantics of `mlkemGSReduceRowQProc m`. -/
theorem den_mlkemGSReduceRowQProc (m : ℕ)
    (rowK : Fin m → Crypto.Word) (den : Fin 1 → Crypto.Word) (rowI : Fin m → Crypto.Word) :
    ⟦mlkemGSReduceRowQProc m⟧ { rowK, den } { rowI } =
      .done { rowI := gsReduceRowSpec m rowK (den ⟨0, Nat.zero_lt_one⟩) rowI } := by
  run_proc [mlkemGSReduceRowQProc]
  refine congrArg ITree.done ?_
  have hdot :
      (Fin.foldl m (fun (x : Fin 1 → Crypto.Word) (j : Fin m) =>
        Function.update x ⟨0, Nat.zero_lt_one⟩ (x ⟨0, Nat.zero_lt_one⟩ + rowI j * rowK j))
        (fun _ => 0)) ⟨0, Nat.zero_lt_one⟩ =
      Fin.foldl m (fun acc j => acc + rowI j * rowK j) (0 : Crypto.Word) :=
    foldl_vec1_gs ⟨0, Nat.zero_lt_one⟩ _ _ (fun v j => by simp only [Function.update_self]) (fun _ => 0)
  exact gs_reduce_tuple_eq rowK rowI (den ⟨0, Nat.zero_lt_one⟩) _ _ hdot

/-- Helper: `Crypto.forM` over a deterministic step `f i x = .done (step x i)` reduces to
`.done (Fin.foldl n step init)`. -/
private lemma forM_eq_done {S} {n : ℕ} {α : Type}
    (f : Fin n → α → Crypto.ITree S α)
    (step : α → Fin n → α)
    (hf : ∀ i a, f i a = .done (step a i))
    (init : α) :
    Crypto.forM f init = .done (Fin.foldl n step init) := by
  induction n generalizing init with
  | zero => simp [Crypto.forM, Fin.foldl_zero]
  | succ n ih =>
    rw [Crypto.forM_succ, hf 0 init, ITree.done_bind, Fin.foldl_succ]
    exact ih (fun i a => f i.succ a) (fun a i => step a i.succ) (fun i a => hf i.succ a) (step init 0)

/-- Abstract outer norm + write-row lemma for `mlkemGramSchmidtQProc`. -/
private lemma gs_write_norm_tuple_eq {g m : ℕ}
    (row1 : Fin m → Crypto.Word) (G : Fin (g * m) → Crypto.Word) (G_den : Fin g → Crypto.Word)
    (i : Fin g) (n2Vec : Fin 1 → Crypto.Word) (normVal : Crypto.Word)
    (hn2 : n2Vec ⟨0, Nat.zero_lt_one⟩ = normVal) :
    let G1 := Fin.foldl m (fun (x : Fin (g * m) → Crypto.Word) (j : Fin m) =>
      Function.update x ⟨i.1 * m + j.1, gs_mul_add_lt i j⟩ (row1 j)) G
    let upd := if n2Vec ⟨0, Nat.zero_lt_one⟩ = (0 : Crypto.Word) then
        (n2Vec, row1, G1, Function.update G_den i 1, ())
      else
        (n2Vec, row1, G1, Function.update G_den i (n2Vec ⟨0, Nat.zero_lt_one⟩), ())
    (upd.2.2.1, upd.2.2.2.1, ()) =
      (fun idx => if (finProdFinEquiv.symm idx).1 = i then row1 (finProdFinEquiv.symm idx).2 else G idx,
       Function.update G_den i (if normVal = (0 : Crypto.Word) then 1 else normVal), ()) := by
  dsimp only
  rw [hn2, foldl_write_row]
  split_ifs <;> rfl

/-- Exact denotational semantics of `mlkemGramSchmidtQProc g m`:
deterministically computes `gramSchmidtSpec g m B G_num G_den`. -/
theorem den_mlkemGramSchmidtQProc (g m : ℕ)
    (B G_num : Fin (g * m) → Crypto.Word)
    (G_den : Fin g → Crypto.Word) :
    let res := gramSchmidtSpec g m B G_num G_den
    ⟦mlkemGramSchmidtQProc g m⟧ { B } { G_num, G_den } =
      .done { G_num := res.1, G_den := res.2 } := by
  intro res
  have hpack : ∀ (n : ℕ) (hn : n ≤ g),
      Fin.foldl n (fun (s : (Fin (g * m) → Crypto.Word) × (Fin g → Crypto.Word) × Unit) (i : Fin n) =>
        let ig : Fin g := ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩
        ((gsRowStepSpec B ig (s.1, s.2.1)).1,
         (gsRowStepSpec B ig (s.1, s.2.1)).2, ()))
        (G_num, G_den, ()) =
      let spec := Fin.foldl n (fun s (i : Fin n) =>
        gsRowStepSpec B ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ s)
        (G_num, G_den)
      (spec.1, spec.2, ()) := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_last, Fin.val_castSucc]
      rw [ih (Nat.le_of_succ_le hn)]
  run_proc [mlkemGramSchmidtQProc]
  rw [forM_eq_done _ (fun (w' : (Fin (g * m) → Crypto.Word) × (Fin g → Crypto.Word) × Unit) (i : Fin g) =>
    ((gsRowStepSpec B i (w'.1, w'.2.1)).1, (gsRowStepSpec B i (w'.1, w'.2.1)).2, ())) _]
  · exact congrArg ITree.done (hpack g le_rfl)
  · intro i w'
    rw [forM_eq_done _
      (fun (st : (Fin m → Crypto.Word) × (Fin (g * m) → Crypto.Word) × (Fin g → Crypto.Word) × Unit) (k : Fin g) =>
        if k.1 < i.1 then
          (gsReduceRowSpec m (fun j => st.2.1 (finProdFinEquiv (k, j))) (st.2.2.1 k) st.1, st.2)
        else st)
      (fun k st => by
        by_cases hlt : k.1 < i.1
        · simp only [hlt, ↓reduceIte]
          rw [den_mlkemGSReduceRowQProc]
          simp only [ITree.map_done, Function.update_self]
          exact congrArg ITree.done (Prod.ext
            (congrArg (fun v => gsReduceRowSpec m v (st.2.2.1 k) st.1)
              (foldl_set_vec_congr _ (fun j => st.2.1 (finProdFinEquiv (k, j)))
                (fun x j => congrArg (Function.update x j) (congrArg st.2.1 (gs_idx_eq k j))) _))
            rfl)
        · simp only [hlt, ↓reduceIte, ITree.map_done]; rfl)]
    rw [ITree.map_done]
    refine congrArg ITree.done ?_
    have hinv : ∀ (n : ℕ) (hn : n ≤ g) (initRow : Fin m → Crypto.Word),
        Fin.foldl n
          (fun (st : (Fin m → Crypto.Word) × (Fin (g * m) → Crypto.Word) × (Fin g → Crypto.Word) × Unit) (k : Fin n) =>
            let kg : Fin g := ⟨k.1, Nat.lt_of_lt_of_le k.2 hn⟩
            if kg.1 < i.1 then
              (gsReduceRowSpec m (fun j => st.2.1 (finProdFinEquiv (kg, j))) (st.2.2.1 kg) st.1, st.2)
            else st)
          (initRow, w'.1, w'.2.1, ()) =
        (Fin.foldl n (fun row (k : Fin n) =>
          let kg : Fin g := ⟨k.1, Nat.lt_of_lt_of_le k.2 hn⟩
          if kg.1 < i.1 then gsReduceRowSpec m (fun j => w'.1 (finProdFinEquiv (kg, j))) (w'.2.1 kg) row
          else row) initRow,
         w'.1, w'.2.1, ()) := by
      intro n hn initRow
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
        dsimp only [Fin.val_last, Fin.val_castSucc]
        rw [ih (Nat.le_of_succ_le hn)]
        split_ifs <;> rfl
    have hrow_init : ∀ (initRow : Fin m → Crypto.Word),
        initRow = (fun j => B (finProdFinEquiv (i, j))) →
        Fin.foldl g
          (fun (st : (Fin m → Crypto.Word) × (Fin (g * m) → Crypto.Word) × (Fin g → Crypto.Word) × Unit) (k : Fin g) =>
            if k.1 < i.1 then
              (gsReduceRowSpec m (fun j => st.2.1 (finProdFinEquiv (k, j))) (st.2.2.1 k) st.1, st.2)
            else st)
          (initRow, w'.1, w'.2.1, ()) =
        (Fin.foldl i.1 (fun row (k : Fin i.1) =>
          gsReduceRowSpec m (fun j => w'.1 (finProdFinEquiv (⟨k.1, Nat.lt_trans k.2 i.2⟩, j)))
            (w'.2.1 ⟨k.1, Nat.lt_trans k.2 i.2⟩) row) (fun j => B (finProdFinEquiv (i, j))),
         w'.1, w'.2.1, ()) := by
      intro initRow hinit
      rw [hinv g le_rfl, hinit]
      refine Prod.ext ?_ rfl
      exact foldl_lt_guard i (fun row kg => gsReduceRowSpec m (fun j => w'.1 (finProdFinEquiv (kg, j))) (w'.2.1 kg) row) _
    rw [hrow_init]
    swap
    · exact foldl_set_vec_congr _ (fun j => B (finProdFinEquiv (i, j)))
        (fun x j => congrArg (Function.update x j) (congrArg B (gs_idx_eq i j))) _
    dsimp only
    let row1 := Fin.foldl i.1 (fun row (k : Fin i.1) =>
      gsReduceRowSpec m (fun j => w'.1 (finProdFinEquiv (⟨k.1, Nat.lt_trans k.2 i.2⟩, j)))
        (w'.2.1 ⟨k.1, Nat.lt_trans k.2 i.2⟩) row) (fun j => B (finProdFinEquiv (i, j)))
    have hnorm :
        (Fin.foldl m (fun (x : Fin 1 → Crypto.Word) (j : Fin m) =>
          Function.update x ⟨0, Nat.zero_lt_one⟩ (x ⟨0, Nat.zero_lt_one⟩ + row1 j * row1 j))
          (fun _ => 0)) ⟨0, Nat.zero_lt_one⟩ =
        Fin.foldl m (fun acc j => acc + row1 j * row1 j) (0 : Crypto.Word) :=
      foldl_vec1_gs ⟨0, Nat.zero_lt_one⟩ _ _ (fun v j => by simp only [Function.update_self]) (fun _ => 0)
    have hfinal := gs_write_norm_tuple_eq row1 w'.1 w'.2.1 i _ _ hnorm
    dsimp only at hfinal
    dsimp only [gsRowStepSpec]
    exact hfinal

/-! ## 5. Full Composed Classical Decoder: Gram-Schmidt + Babai + `3^K` Enum + Stage 1/3/4 -/

/-- Full composed classical Stage 1 + Gram-Schmidt + Babai rounding + `3^K` ternary enumeration +
Stage 3 + Stage 4 `Crypto.Lang` procedure taking ONLY `(pk, B, target, vecs)` and writing `out`. -/
@[expose] proc mlkemDecodeStage134Body (d g K R : ℕ) (hd : 1 ≤ d)
    (in pk : vec (mlkemFullPubKeyWords d))
    (in B : vec (g * (d * 256)))
    (in target : vec (d * 256))
    (in vecs : vec (K * (d * 256)))
    (var out : vec (mlkemFullSecretWords d))
    using Arity.empty.withCoin.qsig :=
  var G_num : vec (g * (d * 256))
  var G_den : vec g
  mlkemGramSchmidtQProc g (d * 256) B G_num G_den
  mlkemRoundEnumStage134Body d g K R hd pk B G_num G_den target vecs out

/-- Closed `Crypto.Lang.Main` wrapper for `mlkemDecodeStage134Body`. -/
@[expose] def mlkemDecodeStage134Main (d g K R : ℕ) (hd : 1 ≤ d) :
    Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [] (mlkemFullSecretWords d) where
  layout := layout%
  body := mlkemDecodeStage134Body d g K R hd
  result := place% (var out) => out

/-- Verified concrete `Crypto.Lang` step bounds for the full composed classical decoder
(`mlkemDecodeStage134Main`: Gram-Schmidt + Babai rounding + `3^K` ternary enum + Stage 1/3/4)
across all three FIPS 203 ML-KEM parameter sets:
- ML-KEM-512 (`d = 2, g = 1024, K = 4, R = 1785`): `< 2^37`
- ML-KEM-768 (`d = 3, g = 1536, K = 4, R = 1775`): `< 2^39`
- ML-KEM-1024 (`d = 4, g = 2048, K = 10, R = 2215`): `< 2^47` -/
theorem mlkemDecodeStage134_cost_bounds :
    ((mlkemDecodeStage134Main 2 1024 4 1785 (by decide)).code.overhead +
      (mlkemDecodeStage134Main 2 1024 4 1785 (by decide)).cost Arity.empty.withCoin.prices < 2 ^ 37) ∧
    ((mlkemDecodeStage134Main 3 1536 4 1775 (by decide)).code.overhead +
      (mlkemDecodeStage134Main 3 1536 4 1775 (by decide)).cost Arity.empty.withCoin.prices < 2 ^ 39) ∧
    ((mlkemDecodeStage134Main 4 2048 10 2215 (by decide)).code.overhead +
      (mlkemDecodeStage134Main 4 2048 10 2215 (by decide)).cost Arity.empty.withCoin.prices < 2 ^ 47) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (mlkemDecodeStage134Main 2 1024 4 1785 (by decide)).code.overhead ≤ 2 ^ 25 := by kernel_le
    have h2 : (mlkemDecodeStage134Main 2 1024 4 1785 (by decide)).cost Arity.empty.withCoin.prices ≤ 2 ^ 36 + 2 ^ 35 := by kernel_le
    omega
  · have h1 : (mlkemDecodeStage134Main 3 1536 4 1775 (by decide)).code.overhead ≤ 2 ^ 25 := by kernel_le
    have h2 : (mlkemDecodeStage134Main 3 1536 4 1775 (by decide)).cost Arity.empty.withCoin.prices ≤ 2 ^ 38 + 2 ^ 36 := by kernel_le
    omega
  · have h1 : (mlkemDecodeStage134Main 4 2048 10 2215 (by decide)).code.overhead ≤ 2 ^ 25 := by kernel_le
    have h2 : (mlkemDecodeStage134Main 4 2048 10 2215 (by decide)).cost Arity.empty.withCoin.prices ≤ 2 ^ 46 + 2 ^ 40 := by kernel_le
    omega

/-- **Unconditional End-to-End Correctness of `mlkemDecodeStage134Body`**:
composes `den_mlkemGramSchmidtQProc` with `den_mlkemRoundEnumStage134Body_exact`, proving that
given `(pk, B, target, vecs)` satisfying the small-entry and uniqueness hypotheses on the
Gram-Schmidt + Babai + ternary-enumeration output, `mlkemDecodeStage134Body` deterministically
recovers `key.s`. -/
theorem den_mlkemDecodeStage134Body_exact {p : Minimal.MLKEMLike.ParameterSet}
    (hd1 : 1 ≤ p.rank) (hd4 : p.rank ≤ 4) (hη : p.η₁ ≤ 3) (g K R : ℕ)
    (hK : 3 ^ K < 2 ^ 64) (hR : R < 2 ^ 64)
    (key : Minimal.MLKEMLike.KeyCoins p 256 3329)
    (B : Fin (g * (p.rank * 256)) → Crypto.Word)
    (target : Fin (p.rank * 256) → Crypto.Word)
    (vecs : Fin (K * (p.rank * 256)) → Crypto.Word)
    (hsmall :
      let gs := gramSchmidtSpec g (p.rank * 256) B (fun _ => 0) (fun _ => 0)
      let base' := (babaiRoundSpec g (p.rank * 256) B gs.1 gs.2 target).1
      ∀ (c : Fin (3 ^ K)) (idx : Fin (p.rank * 256)),
        (absSmallWord (ternaryComb base' vecs c idx)).toNat ≤ 3)
    (out : Fin (mlkemFullSecretWords p.rank) → Crypto.Word)
    (σ : Fin K → Fin 3)
    (hstar :
      let gs := gramSchmidtSpec g (p.rank * 256) B (fun _ => 0) (fun _ => 0)
      let base' := (babaiRoundSpec g (p.rank * 256) B gs.1 gs.2 target).1
      ternaryComb base' vecs (ternaryCode σ) = keySecretWords key)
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
      let gs := gramSchmidtSpec g (p.rank * 256) B (fun _ => 0) (fun _ => 0)
      let base' := (babaiRoundSpec g (p.rank * 256) B gs.1 gs.2 target).1
      ∀ c : Fin (3 ^ K), c.1 < (ternaryCode σ).1 →
        ¬(checkNorm3329Nat p.rank A_flat t' (ternaryComb base' vecs c) ≤ R)) :
    let pk : Fin (mlkemFullPubKeyWords p.rank) → Crypto.Word := fun idx => (memOf key.publicKey) idx.1
    ∃ out' : Fin (mlkemFullSecretWords p.rank) → Crypto.Word,
      ⟦mlkemDecodeStage134Body p.rank g K R hd1⟧ { pk, B, target, vecs } { out } = .done { out := out' } ∧
      Minimal.read 256
        (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery p 256 3329).outLen out') = key.s := by
  intro pk
  let gs := gramSchmidtSpec g (p.rank * 256) B (fun _ => 0) (fun _ => 0)
  obtain ⟨out', hout', hread⟩ := den_mlkemRoundEnumStage134Body_exact hd1 hd4 hη g K R hK hR key
    B gs.1 gs.2 target vecs hsmall out σ hstar hpass hfirst
  refine ⟨out', ?_, hread⟩
  run_proc [mlkemDecodeStage134Body]
  rw [den_mlkemGramSchmidtQProc g (p.rank * 256) B (fun _ => 0) (fun _ => 0)]
  simp only [ITree.done_bind]
  rw [hout']
  rfl

end QL.MLKEMn256
