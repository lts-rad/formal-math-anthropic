/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.Quantum.Long.Run
public import QL.Quantum.Long.Closings.Told
public import QL.Host.Device.Prologue
public import QL.MLKEMn256.PlayHostDepth
import Crypto.Machine.Paths
import Batteries.Data.BitVec.Lemmas
import QL.Tactic.Kernel.Le
import QL.Poly.Tactic.Reuse.Unpack

/-!
# Exact Qubit Count for `QL.Long.host` and Finite-Coherent-Depth Unitary `QL.Long` Player

Establishes:
1. **Exact Ancillas of `QL.Long.host` (`ancillas_host`)**:
   `(QL.Long.host L M R T K).ancillas = 6 * (K + 1) * (R + 1)`, giving a sharp `QubitsWithin` bound
   on `Machine.Source.long` (`smallJKeyFinder`) without loosening qubits to total time.
2. **Measurement-Free Unitary `QL.Long` Device (`unitaryDevice`, `unitaryNoting`, `longUnitary`)**:
   Identical to `QL.Long.device` except `unitaryStrike` executes only gates `k ∈ {1..6}` (omitting
   mid-circuit `.measure` and `.fresh` reset). Every quantum call is syntactically a single
   measurement-free episode (`alloc → ≤ T gates → finalReads → free`), proving unconditionally on
   every input and every syntactic path:
   - `DepthWithin ≤ 2 ^ (j + 2)` (strictly finite coherent gate depth!),
   - `QubitsWithin ≤ 6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1)`,
   - identical `Within` time bound `timeCoef * timeAt`.
3. **Exact Semantic Equivalence on `Stream.Lists` (`obeys_unitaryProgram`, `carries_unitary_of_follows`)**:
   Because `Packs (j + 2) (j + 1) j L` satisfies `T = 2 ^ (j + 2) ≤ limit (R + 1) ((R + 1) * 3) (K + 1)`,
   every `.fresh k` order in a `Stream.Lists` stream acts on a fresh untouched `|0⟩` ring qubit, so
   `unitaryDevice` implements the exact Born-rule distribution `J.law` of every `Stream.Lists` circuit.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Comp Crypto.Quantum ITree Matrix
open QL.Long QL.Machine
open Asm (addendOps addendOps_def addendOps_le)
open scoped ENNReal

/-! ## 1. Exact Ancilla Count of `QL.Long.host` -/

private theorem ancillas_opening (M n m T K : ℕ) (pos : 0 < n) :
    (opening (Θ := noOracle) M n m T K pos).ancillas = 0 := by kernel_rfl

private theorem ancillas_locate (M n m T K : ℕ) :
    (locate (Θ := noOracle) M n m T K (compile M stepEx)).ancillas = 0 := by kernel_rfl

private theorem ancillas_obey (M n m T K : ℕ) (pos : 0 < n) :
    (obey (Θ := noOracle) M n m T K pos).ancillas = 0 := by kernel_rfl

private theorem ancillas_closing (M n m T K : ℕ) (cells : 0 < K) :
    (closing (Θ := noOracle) M n m T K cells).ancillas = 0 := by kernel_rfl

/-- Exact ancilla count of `QL.Long.host`: `6 * (K + 1) * (R + 1)` (the two `(K+1)`-cell rings). -/
theorem ancillas_host (L M R T K : ℕ) :
    (QL.Long.host L M R T K).ancillas = 6 * (K + 1) * (R + 1) := by
  have hplayer : (QL.Long.coreOf M R T K).ancillas = 6 * (K + 1) * (R + 1) := by
    dsimp only [coreOf, player, walk]
    simp only [Stmt.ancillas, ancillas_opening, ancillas_locate, ancillas_obey, ancillas_closing,
      max_self, add_zero, numQubits_rings]
    ring
  have hsub : (QL.Long.host L M R T K).ancillas = (QL.Long.coreOf M R T K).ancillas := by
    dsimp only [QL.Long.host, hostOf, Long.hostWith, Long.sample]
    have h1 : (Machine.get (Θ := noOracle) (M := M)).ancillas = 0 := by kernel_rfl
    have h2 : (Machine.test (Θ := noOracle) (M := M)).ancillas = 0 := by kernel_rfl
    have h3 : (Machine.advance (Θ := noOracle) M).ancillas = 0 := by kernel_rfl
    have h4 : (Machine.readBits (Θ := noOracle) M (R + 1)).ancillas = 0 := by kernel_rfl
    have h5 : (Machine.toMask (Θ := noOracle) M (R + 1)).ancillas = 0 := by kernel_rfl
    have h6 : (Crypto.Lang.fill (Θ := noOracle) (n := R + 1)).ancillas = 0 := by kernel_rfl
    have h7 : (thirds (Θ := noOracle) (R + 1)).ancillas = 0 := by kernel_rfl
    have h8 : (Machine.pushBits (Θ := noOracle) M (R + 1)).ancillas = 0 := by kernel_rfl
    simp [Stmt.ancillas, h1, h2, h3, h4, h5, h6, h7, h8]
  exact hsub.trans hplayer

/-! ## 2. Unitary (Measurement-Free) `QL.Long` Player & Device -/

/-- Gates `1..6` only (`X, H, S, T, CNOT, CCX`); no mid-circuit measurement or reset. -/
@[expose] proc unitaryStrike (in k : word) (var z : word) (wire a b d : qubit) :=
  z := 0
  if k = 1 then X a else
  if k = 2 then H a else
  if k = 3 then S a else
  if k = 4 then T a else
  if k = 5 then CNOT a b else
  if k = 6 then CCX a b d

/-- Unitary round body matching `obey`'s classical state update (`st[0] := 0` when `k = 7`). -/
@[expose] proc unitaryObey (M n m T K : ℕ) (pos : 0 < n) (size M n m T K) (in c top : vec M)
    (in A B : vec M (vec M)) (in ones : vec n)
    (var p q r : vec n) (var k : word) (var one lim neg st mask : vec n) (var y : vec m)
    (wire a b d : qubit) :=
  var z : word := 0
  unitaryStrike k z a b d
  if k = 7 then st[0] := z

variable (Θ : QSig Empty Empty) in
/-- Gate-only semantics of `unitaryStrike`. -/
@[expose] def unitaryStruck (k : Crypto.Word) : Comp Θ Bool :=
  if k = 1 then .ask (.gate .x) (fun _ => 0) fun _ => .done false else
  if k = 2 then .ask (.gate .h) (fun _ => 0) fun _ => .done false else
  if k = 3 then .ask (.gate .s) (fun _ => 0) fun _ => .done false else
  if k = 4 then .ask (.gate .t) (fun _ => 0) fun _ => .done false else
  if k = 5 then .ask (.gate .cnot) ![0, 1] fun _ => .done false else
  if k = 6 then .ask (.gate .ccx) ![0, 1, 2] fun _ => .done false
  else .done false

theorem den_unitaryObey {Θ : QSig Empty Empty} {M n m T K : ℕ} {pos : 0 < n}
    (x) (p q r : Fin n → Crypto.Word) (k : Crypto.Word) (one lim neg st mk : Fin n → Crypto.Word)
    (y : Fin m → Crypto.Word) :
    ⟦unitaryObey (Θ := Θ) M n m T K pos⟧ x (p, q, r, k, one, lim, neg, st, mk, y, ()) =
      (unitaryStruck Θ k).map fun z =>
        (p, q, r, k, one, lim, neg, if k = 7 then Function.update st ⟨0, pos⟩ (bitW z) else st, mk, y, ()) := by
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, c, top, A, B, ones, ⟨⟩⟩ := x
  have hit (z : Crypto.Word) : ⟦unitaryStrike (Θ := Θ)⟧ (k, ()) (z, ()) =
      (unitaryStruck Θ k).map fun z => (bitW z, ()) := by
    run_proc [unitaryStrike]
    simp only [unitaryStruck, apply_ite (ITree.map _)]
    iterate 6 refine ite_congr (propext BitVec.xor_eq_zero_iff) (fun _ => rfl) fun _ => ?_
    rfl
  have same : placement (fun x => if x < 1 then x else if x - 1 < 1 then 1 + (x - 1) else
      if x - 1 - 1 < 1 then 2 + (x - 1 - 1) else x - 1 - 1 - 1) 3 3 = _root_.id := by
    funext x
    simp only [placement, id_eq]
    split_ifs <;> omega
  run_proc [unitaryObey, hit, Comp.place, same, rename_id, BitVec.xor_eq_zero_iff]
  split <;> simp_all

section SizesHelper

variable {Θ : QSig Empty Empty} {n m K : ℕ}

private theorem small_val (pos : 0 < n) {v : ℕ} (hv : v ≤ 2 ^ n * 16) : v < 2 ^ (64 * n) :=
  hv.trans_lt (by rw [show 16 = 2 ^ 4 from rfl, ← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega))

private theorem val_wordsOfNat (pos : 0 < n) {v : ℕ} (hv : v ≤ 2 ^ n * 16) : natOfWords (wordsOfNat n v) = v :=
  (natOfWords_wordsOfNat v).trans (Nat.mod_eq_of_lt (small_val pos hv))

private theorem natOfWords_not_eq (x : Fin n → Crypto.Word) :
    natOfWords (fun i => ~~~x i) + natOfWords x + 1 = 2 ^ (64 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih fun i => x i.succ
    have := (x 0).isLt
    simp only [natOfWords_succ, BitVec.toNat_not, Nat.mul_succ, pow_add, wordBits] at *
    omega

private theorem den_sumUp_aux (pos : 0 < n) (short : m ≤ n * 3) : ⟦sumUp (Θ := Θ) n K⟧
    ((), (), wordsOfNat n m, wordsOfNat n (4 * 2 ^ n), ()) (wordsOfNat n (limit n m 0), ()) =
      .done (wordsOfNat n (limit n m K), ()) := by
  have power := n.lt_two_pow_self
  run_proc [sumUp]
  suffices ∃ s, Crypto.forM _ _ = ITree.done s ∧ s = (wordsOfNat n (limit n m K), ()) from
    this.elim fun _ h => h.2 ▸ h.1
  refine forM_inv (fun k s => s = (wordsOfNat n (limit n m k), ())) rfl ?_
  rintro i _ rfl
  have low : limit n m i ≤ 4 * 2 ^ n := min_le_right ..
  have next : limit n m (i + 1) = if 4 * 2 ^ n < limit n m i + m then 4 * 2 ^ n else limit n m i + m := by
    simp only [limit, Nat.succ_mul]
    split <;> omega
  run_proc [addUp, val_wordsOfNat pos (v := 4 * 2 ^ n) (by omega), val_wordsOfNat pos (v := m) (by omega),
    val_wordsOfNat pos (v := limit n m i) (by omega), val_wordsOfNat pos (v := limit n m i + m) (by omega)]
  by_cases over : 4 * 2 ^ n < limit n m i + m <;> simp [over, next]

private theorem den_sizes_aux (pos : 0 < n) (short : m ≤ n * 3) (one lim neg : Fin n → Crypto.Word) :
    ⟦sizes (Θ := Θ) n m K pos⟧ {} (one, lim, neg, ()) = .done (wordsOfNat n 1, wordsOfNat n (limit n m K),
      wordsOfNat n (2 ^ (64 * n) - limit n m K), ()) := by
  have unit (v : Crypto.Word) (small : v.toNat ≤ 4) :
      Function.update (fun _ : Fin n => (0 : Crypto.Word)) ⟨0, pos⟩ v = wordsOfNat n v.toNat := by
    refine natOfWords_inj.1 (.trans ?_ (val_wordsOfNat pos (by have := n.two_pow_pos; omega)).symm)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 pos
    simp [natOfWords_succ, Fin.succ_ne_zero]
  have power := n.lt_two_pow_self
  let σ := Ctx.Val [.word, .vec n, .vec n, .vec n, .vec n, .vec n, .vec n]
  let I (k j : ℕ) (s : σ) := s.2.2.1 = wordsOfNat n (4 * 2 ^ k) ∧ s.2.2.2.1 = wordsOfNat n m ∧
    s.2.2.2.2.1 = wordsOfNat n 1 ∧ s.2.2.2.2.2.1 = wordsOfNat n (limit n m j)
  run_proc [sizes, unit 1 (by decide), unit 4 (by decide)]
  generalize counted : Fin.foldl m _ _ = s₀
  have h₀ : I 0 0 s₀ := counted ▸ foldl_inv (fun k (s : σ) => s.2.2.1 = wordsOfNat n (4 * 2 ^ 0) ∧
    s.2.2.2.1 = wordsOfNat n k ∧ s.2.2.2.2.1 = wordsOfNat n 1 ∧ s.2.2.2.2.2.1 = wordsOfNat n (limit n m 0))
      ⟨rfl, by simp, rfl, by simp⟩ fun i s h => ⟨h.1, natOfWords_inj.1 (by simp [h]), h.2.2⟩
  generalize doubled : Crypto.forM _ s₀ = t
  obtain ⟨s₁, rfl, h₁⟩ : ∃ s, t = .done s ∧ I n 0 s := doubled ▸ forM_inv (I · 0) h₀ fun i s h => by
    run_proc [sizes.double, h.1]
    exact ⟨_, rfl, natOfWords_inj.1 (by simp [pow_succ, mul_two, mul_add]), h.2⟩
  obtain ⟨_, _, _, _, _, _, _, ⟨⟩⟩ := s₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h₁
  have low : limit n m K ≤ 4 * 2 ^ n := min_le_right ..
  have sum := natOfWords_not_eq (wordsOfNat n (limit n m K))
  rw [val_wordsOfNat pos (by omega)] at sum
  simp only [done_bind, den_sumUp_aux pos short, ITree.map_done, val_wordsOfNat pos (v := 1) (by omega), ← sum]
  congr 5
  omega

private theorem forM_measure_aux {σ : Type} (q : Fin m → ℕ) (put : Fin m → Bool → σ → σ) (w : σ) :
    Crypto.forM (fun i w => (.ask .measure (q i) fun b => .done (put i b w) : Comp Θ σ)) w =
      (QL.measureAll Θ (.ofFn q)).map fun l => Fin.foldl m (fun w i => put i (l.getD i false) w) w := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih => simp [forM_succ, List.ofFn_succ, QL.measureAll, ih, Fin.foldl_succ]

private theorem place_measureAll_aux {α : Type} (a : ℕ) {ρ : ℕ → ℕ} (h : ∀ x < m, ρ x = a + x) (N) (f : List Bool → α) :
    Comp.place ρ m N ((QL.measureAll Θ (.range m)).map f) = (QL.measureAll Θ (.range' a m)).map f := by
  have rename_measureAll (qs : List ℕ) :
      rename (placement ρ m N) (QL.measureAll Θ qs) = QL.measureAll Θ (qs.map (placement ρ m N)) := by
    induction qs <;> simp [QL.measureAll, renameQuery, rename_map, *]
  rw [Comp.place, rename_map, rename_measureAll]
  congr 2
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_range', placement]
  have hi' : i < m := by simpa using hi
  simp [hi', h i hi']

private theorem den_measureBits_aux (y : Fin m → Crypto.Word) : ⟦measureBits (Θ := Θ) (n := m)⟧ ((), ()) (y, ()) =
    (QL.measureAll Θ (.range m)).map fun l => (fun i : Fin m => bitW (l.getD i false), ()) := by
  run_proc [measureBits, measureBits.round]
  refine (forM_measure_aux Fin.val (fun i b (w : Ctx.Val [.vec m]) => (Function.update w.1 i (bitW b), w.2)) _).trans ?_
  have hof : List.ofFn (fun i : Fin m => i.1) = List.range m :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hof]
  refine congrArg (ITree.map · _) (funext fun l => Prod.ext (funext fun i => ?_) rfl)
  exact (foldl_inv (fun k (w : Ctx.Val [.vec m]) => ∀ j : Fin m, j < k → w.1 j = bitW (l.getD j false))
    nofun fun j w ih j' lt => by
      obtain hEq | lt' := (Nat.lt_succ_iff_lt_or_eq.1 lt).symm
      · have hfin : j' = j := Fin.ext hEq
        subst hfin
        exact Function.update_self ..
      · exact (Function.update_of_ne (Fin.ne_of_lt lt') ..).trans (ih j' lt')) i i.2

private theorem den_skimTape_aux : ⟦skimTape (Θ := Θ) K m⟧ {} () = (QL.measureAll Θ (.range (K * m))).map fun _ => () := by
  have one : ⟦skim (Θ := Θ) m⟧ {} () = (QL.measureAll Θ (.range m)).map fun _ => () := by
    run_proc [skim, den_measureBits_aux]
  run_proc [skimTape, one]
  have cell (i : ℕ) := place_measureAll_aux (Θ := Θ) (m := m) (i * m) (ρ := fun x => if x < m then i * m + x else x - m)
    (fun _ lt => by simp [lt]) (K * m) fun _ => ()
  simp only [cell, ITree.map_map]
  clear cell
  induction K with
  | zero => simp [QL.measureAll]
  | succ K ih =>
    simp [forM_succ_last, ih, Nat.succ_mul, List.range_add, QL.measureAll_append, ← List.range'_eq_map_range]

private theorem den_closing_aux {M T : ℕ} (cells : 0 < K) (x) (a : LoopWords n m) :
    (⟦closing (Θ := Θ) M n m T K cells⟧ x a).map (·.2.2.2.2.2.2.2) =
      (QL.measureAll Θ (finalReads m K)).map fun l =>
        (a.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2.1, fun i : Fin m => bitW (l.getD i false), ()) := by
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, _, _, _, _, _, ⟨⟩⟩ := x
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ := a
  run_proc [closing, den_measureBits_aux, den_skimTape_aux]
  rw [place_measureAll_aux 0 (by simp +contextual), place_measureAll_aux 0 (by simp +contextual),
    place_measureAll_aux (K * m) (by simp +contextual), finalReads, List.range_add, ← List.range'_eq_map_range]
  simp only [QL.measureAll_append, ITree.map_bind, ITree.bind_map, ITree.map_map, ← List.range_eq_range']
  refine bind_congr_path fun _ l path => congrArg _ (funext fun _ => congrArg (ITree.map · _) (funext fun _ => ?_))
  have len : l.length = m := by simpa using (QL.all_measureAll.path path).1
  simp [List.getElem?_append_left, len]

end SizesHelper

theorem unitaryLocates {Θ : QSig Empty Empty} {M n T K : ℕ} (pos : 0 < n) (cells : 0 < K) :
    Locates (fun w => ∃ p q r k v, w = withSizes K p q r k v)
      (opening M n (n * 3) T K pos) (locate M n (n * 3) T K (compile (Θ := Θ) M stepEx))
      (unitaryObey M n (n * 3) T K pos) where
  start := by
    rintro ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, c, top, A, B, ones, ⟨⟩⟩ ⟨p, q, r, k, one, lim, neg, st, mk, y, ⟨⟩⟩
    run_proc [opening, den_sizes_aux pos le_rfl]
    exact .done ⟨_, _, _, _, _, rfl⟩
  place := by
    rintro x _ ⟨p, q, r, k, v, rfl⟩
    obtain ⟨_, _, _, _, _, found, aims⟩ := exists_locate (Θ := Θ) (T := T) pos cells x p q r k v
    exact found ▸ .done ⟨⟨_, _, _, _, _, rfl⟩, aims⟩
  act := by
    rintro x _ ⟨p, q, r, k, ⟨st, mk, y, ⟨⟩⟩, rfl⟩
    exact ((Stmt.total ..).of_path fun _ _ path => have ⟨_, _, e⟩ := path_map.1 (den_unitaryObey .. ▸ path)
      ⟨_, _, _, _, _, e⟩)

/-- Measurement-free `T`-round quantum player. -/
@[expose] def unitaryPlayer (Θ : QSig Empty Empty) (M n T K : ℕ) (pos : 0 < n) (cells : 0 < K) :
    WalkStmt Θ M n (n * 3) T K :=
  walk (I := fun w => ∃ p q r k v, w = withSizes K p q r k v) (S₀ := opening M n (n * 3) T K pos)
    (S₁ := locate M n (n * 3) T K (compile M stepEx)) (S₂ := unitaryObey M n (n * 3) T K pos) (.s (.s (.s .z)))
    (.s (.s (.s (.s .z)))) (.s (.s .z)) (.s .z) (three_le pos cells) (unitaryLocates pos cells)
    (closing M n (n * 3) T K cells)

abbrev unitaryCoreOf (M R T K : ℕ) : WalkStmt noOracle M (R + 1) ((R + 1) * 3) T (K + 1) :=
  unitaryPlayer noOracle M (R + 1) T (K + 1) R.succ_pos K.succ_pos

/-- Unitary (measurement-free) host handler for streams. -/
@[expose] def unitaryHost (L M R T K : ℕ) : MainHandler noOracle 0 L M R T K :=
  hostOf L M R T K (unitaryCoreOf M R T K)

private theorem ancillas_unitaryObey (M n m T K : ℕ) (pos : 0 < n) :
    (unitaryObey (Θ := noOracle) M n m T K pos).ancillas = 0 := by kernel_rfl

/-- Exact ancilla count of `unitaryHost`: `6 * (K + 1) * (R + 1)`. -/
theorem ancillas_unitaryHost (L M R T K : ℕ) :
    (unitaryHost L M R T K).ancillas = 6 * (K + 1) * (R + 1) := by
  have hplayer : (unitaryCoreOf M R T K).ancillas = 6 * (K + 1) * (R + 1) := by
    dsimp only [unitaryCoreOf, unitaryPlayer, walk]
    simp only [Stmt.ancillas, ancillas_opening, ancillas_locate, ancillas_unitaryObey, ancillas_closing,
      max_self, add_zero, numQubits_rings]
    ring
  have hsub : (unitaryHost L M R T K).ancillas = (unitaryCoreOf M R T K).ancillas := by
    dsimp only [unitaryHost, hostOf, Long.hostWith, Long.sample]
    have h1 : (Machine.get (Θ := noOracle) (M := M)).ancillas = 0 := by kernel_rfl
    have h2 : (Machine.test (Θ := noOracle) (M := M)).ancillas = 0 := by kernel_rfl
    have h3 : (Machine.advance (Θ := noOracle) M).ancillas = 0 := by kernel_rfl
    have h4 : (Machine.readBits (Θ := noOracle) M (R + 1)).ancillas = 0 := by kernel_rfl
    have h5 : (Machine.toMask (Θ := noOracle) M (R + 1)).ancillas = 0 := by kernel_rfl
    have h6 : (Crypto.Lang.fill (Θ := noOracle) (n := R + 1)).ancillas = 0 := by kernel_rfl
    have h7 : (thirds (Θ := noOracle) (R + 1)).ancillas = 0 := by kernel_rfl
    have h8 : (Machine.pushBits (Θ := noOracle) M (R + 1)).ancillas = 0 := by kernel_rfl
    simp [Stmt.ancillas, h1, h2, h3, h4, h5, h6, h7, h8]
  exact hsub.trans hplayer

theorem code_unitaryHost (L M R T K : ℕ) : (unitaryHost L M R T K).code = (unitaryHost 0 0 0 0 0).code := by
  have loop : (unitaryCoreOf M R T K).code = (unitaryCoreOf 0 0 0 0).code :=
    congr(walkCode _ _ _ _ $(by same_code) $(by same_code) $(by same_code) $(by same_code))
  unfold unitaryHost hostOf
  generalize unitaryCoreOf M R T K = U, unitaryCoreOf 0 0 0 0 = U' at *
  same_code

theorem short_unitaryHost : Handlers.Short (Θ := fun _ => noOracle) unitaryHost := by kernel_le

section UnitaryMeasures

variable {R W : Lang.Ctx} {Q : List Crypto.Lang.Shape} {M n T K x k k' a a' : ℕ}

private abbrev ULinear (S : Stmt noOracle R W Q) (k x T K a : ℕ) : Prop :=
  S.Measured (k * (2 ^ 46 * (x ^ 9 * (T + K + 1)))) (k * (2 ^ 41 * (x ^ 6 * (T + 1))))
    (k * (2 ^ 65 * (x ^ 3 * (T + K + 1)))) (k * (2 ^ 24 * x ^ 3)) (k * (2 ^ 24 * x ^ 3) + a)

private theorem ule_mul_succ (y N : ℕ) : y ≤ y * (N + 1) := Nat.le_mul_of_pos_right _ N.succ_pos

private theorem ulinear_of_tame {S : Stmt noOracle R W Q} (h : Machine.Tame S x) : ULinear S 1 x T K 0 := by
  refine h.mono ?_ ?_ ?_ (by omega) (by omega)
  · grw [← ule_mul_succ]; omega
  · grw [← ule_mul_succ]; omega
  · grw [← ule_mul_succ]; omega

private theorem ULinear.within {R' W' Q' e} {P : Stmt noOracle R' W' Q'} {S U : Stmt noOracle R W Q}
    (part : ULinear P k x T K a)
    (place : ∀ {o c p s a}, Stmt.Within 1 o c p s a P.code P .skip → Stmt.Within 1 o c p s a e S U)
    (rest : ULinear U k' x T K a') :
    ULinear S (k' + k) x T K (a' + a) := by
  refine ((place (.hole part)).measured rest).mono ?_ ?_ ?_ ?_ ?_ <;> exact le_of_eq (by ring)

private theorem ULinear.light {S : Stmt noOracle R W Q} (h : ULinear S 16 x T (K + 1) a)
    (ha : a ≤ 24 * x * (K + 1)) : Light S x T K := by
  have cells : T + (K + 1) + 1 ≤ 2 * (T + K + 1) := by omega
  have le_cube : x ≤ x ^ 3 := Nat.le_self_pow (by decide) x
  refine h.mono ?_ ?_ ?_ (by omega) (by omega)
  · grw [cells]; ring_nf; omega
  · rw [mul_assoc]; omega
  · grw [cells]; ring_nf; omega

local notation "UX₁" => NatPoly.ofList [1, 1]
local notation "UX₃" => NatPoly.ofList [3, 3]

variable (hM : M ≤ x) (hn : n ≤ x + 1) (hx : 1 ≤ x)
include hn

private theorem ule_eval_bound : n ≤ (UX₁).eval x := by simp [NatPoly.ofList, NatPoly.eval]; omega
private theorem ule_eval_triple : n * 3 ≤ (UX₃).eval x := by simp [NatPoly.ofList, NatPoly.eval]; omega

include hx

private theorem usizes_le (j : ℕ) (hj : j ≠ 0 := by decide) : T + K * n + K + n + 1 ≤ 3 * (x ^ j * (T + K + 1)) :=
  calc T + K * n + K + n + 1 ≤ (n + 1) * (T + K + 1) := by ring_nf; omega
    _ ≤ 3 * x * (T + K + 1) := by gcongr; omega
    _ ≤ 3 * x ^ j * (T + K + 1) := by gcongr; exact Nat.le_self_pow hj x
    _ = 3 * (x ^ j * (T + K + 1)) := mul_assoc ..

private theorem ulinear_of_sizes {S : Stmt noOracle R W Q}
    (h : S.Measured (1000 * (T + K * n + K + n + 1)) 0 (3 * (T + K * n + K + n + 1)) 0 a) : ULinear S 1 x T K a := by
  refine h.mono ?_ (Nat.zero_le _) ?_ (Nat.zero_le _) (Nat.le_add_left ..)
  · grw [usizes_le hn hx 9]; omega
  · grw [usizes_le hn hx 3]; omega

private theorem ulinear_each {R' W' Q'} {P : Stmt noOracle R' W' Q'} {S U : Stmt noOracle R W Q}
    (tame : Machine.Tame P x) (calls : P.calls 1 = 0) {e}
    (place : ∀ {o c p s a}, Stmt.Within 1 o c p s a P.code P .skip → Stmt.Within 1 (K * o) (K * c) p s a e S U)
    (rest : U.Measured (1000 * (T + K * n + K + n + 1)) 0 (3 * (T + K * n + K + n + 1)) 0 0) : ULinear S 2 x T K 0 := by
  refine ((place (.hole { tame with calls := calls.le })).measured
    (ulinear_of_sizes (T := T) hn hx rest)).mono ?_ ?_ ?_ ?_ ?_
  · ring_nf; omega
  · omega
  · have le_peak : x ^ 3 ≤ x ^ 3 * (T + K + 1) := ule_mul_succ ..
    omega
  · omega
  · omega

private theorem ulinear_skimTape : ULinear (skimTape K (n * 3)) 2 x T K 0 := by
  refine ulinear_each hn hx (P := skim (n * 3)) (.of_growth hx ⟨[UX₃], []⟩ (by simp [ule_eval_triple hn]) (by simp)
    (by kernel_rfl)) (by simp only [static]) (fun h => .each (.invoke h)) ?_
  have addend : K * addendOps (n * 3) ≤ K * (n * 3 + 1) := Nat.mul_le_mul_left K (addendOps_le _)
  have := addendOps_le (n * 3)
  have := addendOps_le K
  have := addendOps_le (K * (n * 3))
  constructor <;> simp only [static]
  · norm_cast
    simp only [Nat.mul_add K, Nat.mul_left_comm K _ (addendOps _), ← Nat.mul_assoc K n] at *
    omega
  all_goals omega

private theorem ulinear_sumUp : ULinear (sumUp n K) 2 x T K 0 := by
  refine ulinear_each hn hx (P := addUp n) (.of_growth hx ⟨[UX₁, 0, 0], [0]⟩ (by simp [ule_eval_bound hn]) (by simp)
    (by kernel_rfl)) (by simp only [static]) (fun h => .each (.invoke h)) ?_
  have := addendOps_le K
  constructor <;> simp only [static]
  · norm_cast; omega
  all_goals omega

private theorem ulinear_closing (cells) : ULinear (closing M n (n * 3) T K cells) (1 + 2 + 2) x T K (0 + 0 + 0) := by
  have clear : ULinear (skimTape K (n * 3)) 2 x T K 0 := ulinear_skimTape hn hx
  apply clear.within fun h => .right <| .left <| .invoke h
  apply clear.within fun h => .right <| .right <| .invoke h
  exact ulinear_of_tame <| .of_growth hx ⟨[.C M, UX₁, UX₃, .C T, .C K, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (by simp [ule_eval_bound hn, ule_eval_triple hn]) (by simp) (by kernel_rfl)

private theorem ulinear_opening (pos) : ULinear (opening M n (n * 3) T K pos) (1 + 2) x T K (0 + 0) := by
  apply (ulinear_sumUp hn hx).within fun h => .invoke <| .letW <| .letW <| .letW <| .letW <| .right <| .right <|
    .right <| .right <| .right <| .right <| .left <| .invoke h
  exact ulinear_of_tame <| .of_growth hx ⟨[.C M, UX₁, UX₃, .C T, .C K, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (by simp [ule_eval_bound hn, ule_eval_triple hn]) (by simp) (by kernel_rfl)

include hM in
private theorem ulinear_acts (cells pos) :
    ULinear (unitaryPlayer noOracle M n T K pos cells) 13 x T K (numQubits (Rings K (n * 3))) := by
  have first := ulinear_opening (M := M) (T := T) (K := K) hn hx pos
  have last := ulinear_closing (M := M) (T := T) (K := K) hn hx cells
  have place : Machine.Tame (locate M n (n * 3) T K (compile (Θ := noOracle) M stepEx)) (2 * x) :=
    .of_growth (by omega) ⟨[.X, .X, .C (n * 3), .C T, .C K, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
      (by simp; omega) (by simp) (by kernel_rfl)
  have act : Machine.Tame (unitaryObey (Θ := noOracle) M n (n * 3) T K pos) (2 * x) :=
    .of_growth (by omega) ⟨[.X, .X, .C (n * 3), .C T, .C K, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
      (by simp; omega) (by simp) (by kernel_rfl)
  have round : 10 * (n + 1) + (2 ^ 37 * (2 * x) ^ 9 + 2 ^ 37 * (2 * x) ^ 9) ≤ 3 * 2 ^ 46 * x ^ 9 := by
    have le_pow : x ≤ x ^ 9 := Nat.le_self_pow (by decide) x
    rw [mul_pow]; omega
  have setup : T + K * n + K + n + 1 ≤ 3 * (x ^ 9 * (T + K + 1)) := usizes_le hn hx 9
  have range : T + K * n + K + n + 1 ≤ 3 * (x ^ 3 * (T + K + 1)) := usizes_le hn hx 3
  have wires : numQubits (Rings K (n * 3)) = 6 * (K * n) := by rw [numQubits_rings]; ring
  refine ⟨(ops_walk ..).trans_le ?_, ?_, max_le (by omega) (max_le (max_le ?_ ?_) (max_le ?_ ?_)),
    max_le (max_le ?_ ?_) (max_le ?_ ?_), (Nat.add_comm ..).trans_le (Nat.add_le_add_right
      (max_le (max_le ?_ ?_) (max_le ?_ ?_)) _)⟩
  · grw [first.ops, last.ops, place.ops, act.ops]
    norm_cast
    grw [round]
    ring_nf at setup ⊢
    omega
  · change _ + _ + T * (_ + _) ≤ _
    grw [first.calls, last.calls, place.calls, act.calls]
    ring_nf; omega
  map_tacs [grw [first.peak]; grw [last.peak]; grw [place.peak, ← ule_mul_succ]; grw [act.peak, ← ule_mul_succ];
    grw [first.stack]; grw [last.stack]; grw [place.stack]; grw [act.stack];
    grw [first.ancillas]; grw [last.ancillas]; grw [place.ancillas]; grw [act.ancillas]]
  all_goals ring_nf; omega

include hM in
private theorem ULinear.sample {P : WalkStmt noOracle M n (n * 3) T K} (h : ULinear P k x T K a) :
    ULinear (Long.sample M n T K P) (1 + k) x T K (0 + a) := by
  apply h.within fun h => .letR <| .letW <| .letW <| .letW <| .letW <| .letW <| .letW <| .letW <| .invoke h
  exact ulinear_of_tame <| .of_growth hx ⟨[.X, UX₁, .C T, .C K, 0, 0, 0, 0, 0], [0, 0, 0]⟩
    (by simp [ule_eval_bound hn, hM]) (by simp) (by kernel_rfl)

include hM in
private theorem ULinear.hostWith {P : WalkStmt noOracle M n (n * 3) T K} (h : ULinear (Long.sample M n T K P) k x T K a) :
    ULinear (Long.hostWith M n T K P) (1 + k) x T K (0 + a) := by
  apply h.within fun h => .letW <| .letW <| .letW <| .letW <| .letW <| .letW <| .letW <| .letW <|
    .right <| .right <| .right <| .right <| .right <| .right <| .right <| .right <| .right <| .left <| .invoke h
  exact ulinear_of_tame <| .of_growth hx ⟨[.X, UX₁, .C T, .C K, 0], [0, 0, 0, 0]⟩
    (by simp [ule_eval_bound hn, hM]) (by simp) (by kernel_rfl)

end UnitaryMeasures

theorem light_unitaryHost {L M R T K x : ℕ} (hM : M ≤ x) (hR : R ≤ x) (hx : 1 ≤ x) :
    Light (unitaryHost L M R T K) x T K := by
  have hn : R + 1 ≤ x + 1 := by omega
  have host := ((ulinear_acts (T := T) hM hn hx K.succ_pos R.succ_pos).sample hM hn hx).hostWith hM hn hx
  refine (host.within (S := hostOf L M R T K _) (fun h => .letR (.letR (.invoke h)))
    (ulinear_of_sizes (a := 0) hn hx ?_)).light ?_
  · constructor <;> simp only [static]
    · norm_cast; omega
    all_goals omega
  · simp [Lang.numQubits]
    nlinarith

/-- Measurement-free unitary device matching `QL.Long.device` on all `Stream.Lists` circuits. -/
@[expose] def unitaryDevice : Device Empty where
  ar _ := .empty
  H := unitaryHost
  prices _ := Subsingleton.elim ..
  uniform := by exact code_unitaryHost
  light := by exact fun _ _ _ hM hR hx => light_unitaryHost hM hR hx
  short := by exact short_unitaryHost

/-- The unitary device with the recorder. -/
abbrev unitaryNoting : Device (Adjoin Empty) := unitaryDevice.noting true

/-- Measurement-free episodic version of `Machine.Source.long`, compiled from the exact same `Source`. -/
@[expose] def longUnitary (s : Machine.Source) : Prog Empty Empty :=
  silence (unitaryNoting.parCode (hosted s.code) s.a s.level).assemble

/-! ## 3. Unconditional Finite Coherent Depth (`EpisodicTrace T`) of `unitaryDevice` -/

/-- `T` rounds of `unitaryObey` with arbitrary `ones` vector. -/
noncomputable abbrev unitaryRoundsGen (Θ : QSig Empty Empty) {M n : ℕ} (T K : ℕ) (μ : Mem.Val M)
    (c : Fin M → Crypto.Word) (ones : Fin n → Crypto.Word) (pos : 0 < n) (k : ℕ) :
    LoopWords n (n * 3) → Comp Θ (LoopWords n (n * 3)) :=
  walkM (locate M n (n * 3) T K (compile M stepEx)) (unitaryObey M n (n * 3) T K pos)
    ((), (), (), (), (), c, μ.top, μ.A, μ.B, ones, ()) k

/-- `T` rounds of `unitaryObey`. -/
noncomputable abbrev unitaryRounds (Θ : QSig Empty Empty) {M n : ℕ} (T K : ℕ) (μ : Mem.Val M)
    (c : Fin M → Crypto.Word) (pos : 0 < n) (k : ℕ) : LoopWords n (n * 3) → Comp Θ (LoopWords n (n * 3)) :=
  unitaryRoundsGen Θ T K μ c (fun _ => (1 : Crypto.Word)) pos k

theorem den_unitarySample_gen {Θ : QSig Empty Empty} {M n T K : ℕ} (pos : 0 < n) (cells : 0 < K)
    (μ : Mem.Val M) (c : Fin M → Crypto.Word) (ones : Fin n → Crypto.Word) (st mk y) :
    ⟦Long.sample M n T K (unitaryPlayer Θ M n T K pos cells)⟧
      ((), (), (), (), c, μ.top, μ.A, μ.B, ones, ()) (st, mk, y, ()) =
      withQubits (K * (n * 3) + K * (n * 3)) (((unitaryRoundsGen Θ T K μ c ones pos T
        (withSizes K (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 (st, mk, y, ()))).map (·.2.2.2.2.2.2.2)).bind fun a =>
          (QL.measureAll Θ (finalReads (n * 3) K)).map fun l =>
            (a.1, a.2.1, fun i : Fin (n * 3) => bitW (l.getD i false), ())) := by
  have start (x) (w : LoopWords n (n * 3)) : ⟦opening (Θ := Θ) M n (n * 3) T K pos⟧ x w =
      .done (withSizes K w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.2.2.2) := by
    obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, _, _, _, _, _, ⟨⟩⟩ := x
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ := w
    run_proc [opening, den_sizes_aux pos le_rfl]
  run_proc [Long.sample, unitaryPlayer, den_walk, start]
  simp only [← den_closing_aux (M := M) (T := T) cells ((), (), (), (), (), c, μ.top, μ.A, μ.B, ones, ())]
  simp [withQubits, ITree.bind_assoc]
  rfl

theorem den_unitarySample {Θ : QSig Empty Empty} {M n T K : ℕ} (pos : 0 < n) (cells : 0 < K)
    (μ : Mem.Val M) (c : Fin M → Crypto.Word) (st mk y) :
    ⟦Long.sample M n T K (unitaryPlayer Θ M n T K pos cells)⟧
      ((), (), (), (), c, μ.top, μ.A, μ.B, fun _ => (1 : Crypto.Word), ()) (st, mk, y, ()) =
      withQubits (K * (n * 3) + K * (n * 3)) (((unitaryRounds Θ T K μ c pos T
        (withSizes K (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 (st, mk, y, ()))).map (·.2.2.2.2.2.2.2)).bind fun a =>
          (QL.measureAll Θ (finalReads (n * 3) K)).map fun l =>
            (a.1, a.2.1, fun i : Fin (n * 3) => bitW (l.getD i false), ())) :=
  den_unitarySample_gen pos cells μ c (fun _ => (1 : Crypto.Word)) st mk y

private theorem gateSegment_rename {Ω : Type} {Θ : QSig Ω Empty} {d : ℕ} {α : Type} (ρ : ℕ → ℕ) {t : Comp Θ α}
    (h : t.All fun es _ => GateSegment d es) :
    (Comp.rename ρ t).All fun es _ => GateSegment d es := by
  induction t generalizing d with
  | done a =>
    cases h with | done h0 => exact ITree.All.done h0
  | ask e q k ih =>
    cases h with
    | ask hne hk =>
      cases e with
      | gate g =>
        simp only [Comp.rename_ask, renameQuery]
        refine ITree.All.ask hne fun r => ?_
        have hsub : (k r).All fun es _ => GateSegment (d - 1) es := by
          refine (hk r).mono fun es _ hseg => ?_
          cases hseg with
          | gate h' => simpa using h'
          | classical hc => exact hc.elim
        have hrec := ih r hsub
        refine hrec.mono fun es _ hseg => ?_
        have hd : 1 ≤ d := by
          obtain ⟨es0, a0, hp⟩ := (hk r).total.exists_path
          have h0 := (hk r).path hp
          cases h0 with
          | gate _ => omega
          | classical hc => exact hc.elim
        rw [show d = (d - 1) + 1 by omega]
        exact GateSegment.gate hseg
      | call o =>
        simp only [Comp.rename_ask]
        exact ITree.All.ask hne fun r => (ih r ((hk r).mono fun es _ hseg => by
          cases hseg with | classical _ h' => exact h')).mono fun es _ hseg => GateSegment.classical trivial hseg
      | idle c =>
        simp only [Comp.rename_ask]
        exact ITree.All.ask hne fun r => (ih r ((hk r).mono fun es _ hseg => by
          cases hseg with | classical _ h' => exact h')).mono fun es _ hseg => GateSegment.classical trivial hseg
      | abort => exact Empty.elim hne.some
      | measure | alloc | free =>
        obtain ⟨r⟩ := hne
        obtain ⟨es0, a0, hp⟩ := (hk r).total.exists_path
        have h0 := (hk r).path hp
        cases h0 with | classical hc => exact hc.elim
      | qcall o => exact Empty.elim o

private theorem gateSegment_append {Ω : Type} {Θ : QSig Ω Empty} {d₁ d₂ : ℕ} {es₁ es₂ : Comp.Trace Θ}
    (h₁ : GateSegment d₁ es₁) (h₂ : GateSegment d₂ es₂) : GateSegment (d₁ + d₂) (es₁ ++ es₂) := by
  induction h₁ with
  | nil => simpa using h₂.mono (Nat.le_add_left d₂ _)
  | gate _ ih =>
    rw [List.cons_append, Nat.succ_add]
    exact GateSegment.gate ih
  | classical hc _ ih =>
    rw [List.cons_append]
    exact GateSegment.classical hc ih

private theorem gateSegment_unitaryStruck (k : Crypto.Word) :
    (unitaryStruck noOracle k).All fun es _ => GateSegment 1 es := by
  unfold unitaryStruck
  split_ifs
  all_goals try exact ITree.All.ask ⟨()⟩ fun _ => ITree.All.done (GateSegment.gate GateSegment.nil)
  exact ITree.All.done GateSegment.nil

private theorem gateSegment_unitaryRounds_gen {M n T K : ℕ} (pos : 0 < n) (cells : 0 < K)
    (μ : Mem.Val M) (c : Fin M → Crypto.Word) (ones : Fin n → Crypto.Word) (k : ℕ) (p q r j w) :
    (unitaryRoundsGen noOracle T K μ c ones pos k (withSizes K p q r j w)).All fun es _ => GateSegment k es := by
  induction k generalizing p q r j w with
  | zero => exact ITree.All.done GateSegment.nil
  | succ k ih =>
    obtain ⟨p', q', r', k', ⟨st, mk, y, ⟨⟩⟩, found, aims⟩ := exists_locate (Θ := noOracle) (T := T) pos cells
      ((), (), (), (), (), c, μ.top, μ.A, μ.B, ones, ()) p q r j w
    rw [unitaryRoundsGen, walkM, found, done_bind, den_unitaryObey]
    simp only [Comp.place, rename_map, ITree.bind_map]
    refine ITree.all_bind.2 ?_
    refine (gateSegment_rename _ (gateSegment_unitaryStruck k')).mono fun es₁ z h₁ => ?_
    refine (ih p' q' r' k' _).mono fun es₂ a h₂ => ?_
    rw [Nat.add_comm k 1]
    exact gateSegment_append h₁ h₂

private theorem readSegment_measureAll {Θ : QSig Empty Empty} (qs : List ℕ) :
    (QL.measureAll Θ qs).All fun es _ => ReadSegment es := by
  induction qs with
  | nil => exact ITree.All.done ReadSegment.nil
  | cons q qs ih =>
    simp only [QL.measureAll]
    refine ITree.All.ask ⟨false⟩ fun b => ?_
    rw [ITree.all_map]
    exact ih.mono fun es _ h => ReadSegment.measure h

private theorem episodic_unitarySample {M n T K : ℕ} (pos : 0 < n) (cells : 0 < K)
    (μ : Mem.Val M) (c : Fin M → Crypto.Word) (ones : Fin n → Crypto.Word) (st mk y) :
    (⟦Long.sample M n T K (unitaryPlayer noOracle M n T K pos cells)⟧
      ((), (), (), (), c, μ.top, μ.A, μ.B, ones, ()) (st, mk, y, ())).All
      fun es _ => EpisodicTrace T es := by
  rw [den_unitarySample_gen pos cells μ c ones st mk y]
  unfold Comp.withQubits Comp.alloc Comp.free Comp.perform
  have hpos : 0 < K * (n * 3) + K * (n * 3) := by positivity
  simp only [hpos.ne', ↓reduceIte, ITree.all_bind, ITree.all_done]
  refine ITree.All.ask ⟨()⟩ fun r₁ => ITree.All.done ?_
  rw [ITree.all_map]
  refine (gateSegment_unitaryRounds_gen pos cells μ c ones T _ _ _ _ _).mono fun es₁ a hgates => ?_
  rw [ITree.all_map]
  refine (readSegment_measureAll (Θ := noOracle) (finalReads (n * 3) K)).mono fun es₂ l hreads => ?_
  refine ITree.All.ask ⟨()⟩ fun r₂ => ITree.All.done ?_
  have heq : (⟨.alloc, K * (n * 3) + K * (n * 3), r₁⟩ :: ([] : Comp.Trace noOracle)) ++
      ((es₁ ++ es₂) ++ ((⟨.free, K * (n * 3) + K * (n * 3), r₂⟩ :: ([] : Comp.Trace noOracle)) ++ [])) =
      (⟨.alloc, K * (n * 3) + K * (n * 3), r₁⟩ :: es₁) ++ es₂ ++ [⟨.free, K * (n * 3) + K * (n * 3), r₂⟩] := by
    simp [List.append_assoc]
  rw [heq]
  exact EpisodicTrace.single_episode le_rfl hgates hreads

private theorem episodic_of_classical_comp {Ω : Type} {Θ : QSig Ω Empty} {α : Type} {D : ℕ}
    {t : Comp Θ α} (hcl : t.Classical) (htot : t.Total) :
    t.All fun es _ => EpisodicTrace D es := by
  induction t with
  | done a => exact ITree.All.done EpisodicTrace.nil
  | ask e q k ih =>
    cases htot with
    | ask hne hk =>
      cases e with
      | call o => exact ITree.All.ask hne fun r => (ih r (hcl r) (hk r)).mono fun _ _ h => EpisodicTrace.classical trivial h
      | idle c => exact ITree.All.ask hne fun r => (ih r hcl (hk r)).mono fun _ _ h => EpisodicTrace.classical trivial h
      | abort => exact Empty.elim hne.some
      | gate _ | measure | alloc | free => exact False.elim hcl
      | qcall o => exact Empty.elim o

/-- Map a `noOracle` trace into any `QSig Ω Empty` (identical quantum events, empty calls). -/
private def liftNoOracleEv {Ω : Type} {Θ' : QSig Ω Empty} :
    ITree.Event noOracle.effects → ITree.Event Θ'.effects
  | ⟨.gate g, q, r⟩ => ⟨.gate g, q, r⟩
  | ⟨.measure, q, r⟩ => ⟨.measure, q, r⟩
  | ⟨.alloc, q, r⟩ => ⟨.alloc, q, r⟩
  | ⟨.free, q, r⟩ => ⟨.free, q, r⟩
  | ⟨.abort, q, r⟩ => ⟨.abort, q, r⟩
  | ⟨.call o, _, _⟩ => Empty.elim o
  | ⟨.qcall o, _, _⟩ => Empty.elim o
  | ⟨.idle o, _, _⟩ => Empty.elim o

private theorem gateSegment_liftNoOracle {Ω : Type} {Θ' : QSig Ω Empty} {d : ℕ} {es : Comp.Trace noOracle}
    (h : GateSegment d es) : GateSegment d (es.map (liftNoOracleEv (Θ' := Θ'))) := by
  induction h with
  | nil => exact GateSegment.nil
  | gate _ ih => exact GateSegment.gate ih
  | @classical _ e _ hc _ ih =>
    rcases e with ⟨ev, q, r⟩
    cases ev with
    | abort => exact GateSegment.classical trivial ih
    | call o | qcall o | idle o => exact Empty.elim o
    | gate _ | measure | alloc | free => exact hc.elim

private theorem readSegment_liftNoOracle {Ω : Type} {Θ' : QSig Ω Empty} {es : Comp.Trace noOracle}
    (h : ReadSegment es) : ReadSegment (es.map (liftNoOracleEv (Θ' := Θ'))) := by
  induction h with
  | nil => exact ReadSegment.nil
  | measure _ ih => exact ReadSegment.measure ih
  | @classical e _ hc _ ih =>
    rcases e with ⟨ev, q, r⟩
    cases ev with
    | abort => exact ReadSegment.classical trivial ih
    | call o | qcall o | idle o => exact Empty.elim o
    | gate _ | measure | alloc | free => exact hc.elim

private theorem episodicTrace_liftNoOracle {Ω : Type} {Θ' : QSig Ω Empty} {D : ℕ} {es : Comp.Trace noOracle}
    (h : EpisodicTrace D es) : EpisodicTrace D (es.map (liftNoOracleEv (Θ' := Θ'))) := by
  induction h with
  | nil => exact EpisodicTrace.nil
  | @classical e _ hc _ ih =>
    rcases e with ⟨ev, q, r⟩
    cases ev with
    | abort => exact EpisodicTrace.classical trivial ih
    | call o | qcall o | idle o => exact Empty.elim o
    | gate _ | measure | alloc | free => exact hc.elim
  | episode hd hg hr _ ih =>
    simpa [List.map_append, liftNoOracleEv] using
      EpisodicTrace.episode hd (gateSegment_liftNoOracle hg) (readSegment_liftNoOracle hr) ih

private theorem episodic_mapNames_noOracle {Ω : Type} {Θ' : QSig Ω Empty}
    (φ : noOracle.Hom Θ') {α : Type} {D : ℕ} {t : Comp noOracle α}
    (h : t.All fun es _ => EpisodicTrace D es) :
    (Comp.mapNames φ t).All fun es _ => EpisodicTrace D es := by
  have hlift : ∀ {t : Comp noOracle α} {P : Comp.Trace noOracle → α → Prop},
      t.All P → (Comp.mapNames φ t).All fun es' a => ∃ es, P es a ∧ es' = es.map (liftNoOracleEv (Θ' := Θ')) := by
    intro t
    induction t with
    | done a =>
      intro P ht; cases ht with | done hp => exact ITree.All.done ⟨[], hp, rfl⟩
    | ask e q k ih =>
      intro P ht
      cases ht with
      | ask hne hk =>
        cases e with
        | call o | qcall o | idle o => exact Empty.elim o
        | abort => exact Empty.elim hne.some
        | gate g =>
          refine ITree.All.ask hne fun r => (ih r (hk r)).mono fun es' a ⟨es, hp, heq⟩ =>
            ⟨⟨.gate g, q, r⟩ :: es, hp, by simp [heq, liftNoOracleEv]⟩
        | measure =>
          refine ITree.All.ask hne fun r => (ih r (hk r)).mono fun es' a ⟨es, hp, heq⟩ =>
            ⟨⟨.measure, q, r⟩ :: es, hp, by simp [heq, liftNoOracleEv]⟩
        | alloc =>
          refine ITree.All.ask hne fun r => (ih r (hk r)).mono fun es' a ⟨es, hp, heq⟩ =>
            ⟨⟨.alloc, q, r⟩ :: es, hp, by simp [heq, liftNoOracleEv]⟩
        | free =>
          refine ITree.All.ask hne fun r => (ih r (hk r)).mono fun es' a ⟨es, hp, heq⟩ =>
            ⟨⟨.free, q, r⟩ :: es, hp, by simp [heq, liftNoOracleEv]⟩
  exact (hlift h).mono fun _ _ ⟨_, hp, heq⟩ => heq ▸ episodicTrace_liftNoOracle hp

private theorem episodic_unitaryHost {L M R T K : ℕ} (w : Slots.Val M) :
    (⟦unitaryHost L M R T K⟧ ((), (), (), (), (), ()) w).All fun es _ => EpisodicTrace T es := by
  have hhost : ⟦unitaryHost L M R T K⟧ ((), (), (), (), (), ()) w =
      (⟦Long.hostWith M (R + 1) T (K + 1) (unitaryCoreOf M R T K)⟧
        ((), (), (), (), w.query, ()) (w.out, heap w)).map fun y => Machine.answered w y.1 y.2 := by
    unpack w
    run_proc [unitaryCoreOf, unitaryHost, hostOf]
  rw [hhost, ITree.all_map]
  have hcl : ∀ {R' W' : Lang.Ctx} (S : Stmt noOracle R' W' []) (r w'),
      (⟦S⟧ r w').All fun es _ => EpisodicTrace T es := fun S r w' =>
    episodic_of_classical_comp (S.classical_den r w') (S.total r w')
  unfold Long.hostWith
  simp only [Stmt.den_letW, ITree.all_map]
  repeat (first
    | (rw [Stmt.den_seq]; refine episodicComp_bind ?_ fun _ => ?_)
    | (rw [Stmt.den_ite]; split_ifs)
    | (rw [Stmt.den_invoke, Actuals.run, Comp.place];
       refine episodicComp_map _ (episodicComp_rename _ ?_))
    | (rw [Stmt.den_skip]; exact episodicComp_done _)
    | exact episodicComp_done _
    | exact hcl ..
    | exact episodic_unitarySample R.succ_pos K.succ_pos _ _ _ _ _ _)

private theorem episodic_record_handler {Ω : Type} {ar : Arity Ω Empty} {w L M R T K D : ℕ} (z : Slots.Val M) :
    (⟦Record.handler ar w L M R T K⟧ ((), (), (), (), (), ()) z).All fun es _ => EpisodicTrace D es := by
  dsimp only [Record.handler, Stmt.den_invoke, Actuals.run, Comp.place]
  exact episodicComp_map _ (episodicComp_rename _
    (episodic_of_classical_comp (Stmt.classical_den ..) (Stmt.total ..)))

private theorem episodic_record_echo {Ω : Type} {ar : Arity Ω Empty} {w L M R T K D : ℕ} (z : Slots.Val M) :
    (⟦Record.echo ar w L M R T K⟧ ((), (), (), (), (), ()) z).All fun es _ => EpisodicTrace D es := by
  dsimp only [Record.echo, Stmt.den_invoke, Actuals.run, Comp.place]
  exact episodicComp_map _ (episodicComp_rename _
    (episodic_of_classical_comp (Stmt.classical_den ..) (Stmt.total ..)))

private theorem episodic_body {Ω : Type} {Θ : QSig Ω Empty} {D w L M R T K : ℕ}
    (e : Machine.Code Θ M) (N H : MainHandler Θ w L M R T K)
    (hN : ∀ r z, (⟦N⟧ r z).All fun es _ => EpisodicTrace D es)
    (hH : ∀ r z, (⟦H⟧ r z).All fun es _ => EpisodicTrace D es)
    (r) (y) :
    (⟦Machine.body w L M R T K e N H⟧ r y).All fun es _ => EpisodicTrace D es := by
  have hcl : ∀ {R' W' : Lang.Ctx} (S : Stmt Θ R' W' []) (r' w'),
      (⟦S⟧ r' w').All fun es _ => EpisodicTrace D es := fun S r' w' =>
    episodic_of_classical_comp (S.classical_den r' w') (S.total r' w')
  have hlook : ∀ {Γ' Q'} (r' w'),
      (⟦Machine.look (Θ := Θ) (Γ := Γ') (Q := Q') M⟧ r' w').All fun es _ => EpisodicTrace D es := by
    intro Γ' Q' r' w'
    unfold Machine.look
    rw [Stmt.den_seq]
    refine episodicComp_bind ?_ fun _ => ?_
    · rw [Stmt.den_invoke, Actuals.run, Comp.place]; exact episodicComp_map _ (episodicComp_rename _ (hcl ..))
    · rw [Stmt.den_invoke, Actuals.run, Comp.place]; exact episodicComp_map _ (episodicComp_rename _ (hcl ..))
  have hstepOn : ∀ {Γ' Q'} (r' w'),
      (⟦Machine.stepOn (Θ := Θ) (Γ := Γ') (Q := Q') M⟧ r' w').All fun es _ => EpisodicTrace D es := by
    intro Γ' Q' r' w'
    unfold Machine.stepOn
    rw [Stmt.den_seq]
    refine episodicComp_bind ?_ fun _ => ?_
    · rw [Stmt.den_invoke, Actuals.run, Comp.place]; exact episodicComp_map _ (episodicComp_rename _ (hcl ..))
    · rw [Stmt.den_invoke, Actuals.run, Comp.place]; exact episodicComp_map _ (episodicComp_rename _ (hcl ..))
  have hfetch : ∀ {Γ' Q'} (r' w'),
      (⟦Machine.fetch (Θ := Θ) (Γ := Γ') (Q := Q') M⟧ r' w').All fun es _ => EpisodicTrace D es := by
    intro Γ' Q' r' w'
    unfold Machine.fetch
    rw [Stmt.den_seq]
    refine episodicComp_bind ?_ fun _ => ?_
    · rw [Stmt.den_invoke, Actuals.run, Comp.place]; exact episodicComp_map _ (episodicComp_rename _ (hcl ..))
    · rw [Stmt.den_invoke, Actuals.run, Comp.place]; exact episodicComp_map _ (episodicComp_rename _ (hcl ..))
  have hresume : ∀ {Γ' Q'} (r' w'),
      (⟦Machine.resume (Θ := Θ) (Γ := Γ') (Q := Q') M⟧ r' w').All fun es _ => EpisodicTrace D es := by
    intro Γ' Q' r' w'
    unfold Machine.resume
    rw [Stmt.den_invoke, Actuals.run, Comp.place]; exact episodicComp_map _ (episodicComp_rename _ (hcl ..))
  have hlookMark : ∀ {Γ' Q'} (r' w'),
      (⟦Machine.lookMark (Θ := Θ) (Γ := Γ') (Q := Q') M⟧ r' w').All fun es _ => EpisodicTrace D es := by
    intro Γ' Q' r' w'
    unfold Machine.lookMark
    rw [Stmt.den_seq]
    refine episodicComp_bind ?_ fun _ => ?_
    · rw [Stmt.den_invoke, Actuals.run, Comp.place]; exact episodicComp_map _ (episodicComp_rename _ (hcl ..))
    · rw [Stmt.den_seq]
      refine episodicComp_bind ?_ fun _ => ?_
      · rw [Stmt.den_invoke, Actuals.run, Comp.place]; exact episodicComp_map _ (episodicComp_rename _ (hcl ..))
      · rw [Stmt.den_invoke, Actuals.run, Comp.place]; exact episodicComp_map _ (episodicComp_rename _ (hcl ..))
  have hround : ∀ r' z, (⟦Machine.round N H⟧ r' z).All fun es _ => EpisodicTrace D es := by
    intro r' z
    unfold Machine.round
    rw [Stmt.den_seq]
    refine episodicComp_bind (hlook ..) fun _ => ?_
    rw [Stmt.den_ite]
    split_ifs
    · rw [Stmt.den_seq]
      refine episodicComp_bind (hlookMark ..) fun _ => ?_
      rw [Stmt.den_seq]
      refine episodicComp_bind ?_ fun _ => hstepOn ..
      rw [Stmt.den_ite]
      split_ifs
      · rw [Stmt.den_skip]; exact episodicComp_done _
      · exact hN _ _
    · rw [Stmt.den_seq]
      refine episodicComp_bind (hfetch ..) fun _ => ?_
      rw [Stmt.den_seq]
      exact episodicComp_bind (hH _ _) fun _ => hresume ..
  unfold Machine.body
  simp only [Stmt.den_letR, Stmt.den_letW, ITree.all_map]
  rw [Stmt.den_seq]
  refine episodicComp_bind ?_ fun _ => ?_
  · rw [Stmt.den_invoke, Actuals.run, Comp.place]; exact episodicComp_map _ (episodicComp_rename _ (hcl ..))
  · rw [Stmt.den_seq]
    refine episodicComp_bind ?_ fun _ => ?_
    · rw [Stmt.den_each]
      refine episodicComp_forM (fun _ _ => ?_) _
      rw [Actuals.run, Comp.place]
      refine episodicComp_map _ (episodicComp_rename _ ?_)
      rw [Stmt.den_invoke, Actuals.run, Comp.place]
      exact episodicComp_map _ (episodicComp_rename _ (hround _ _))
    · rw [Stmt.den_invoke, Actuals.run, Comp.place]; exact episodicComp_map _ (episodicComp_rename _ (hcl ..))

/-- **Unconditional Episodic Depth of `unitaryNoting.den`**:
For ANY binary tree `c`, ANY level `Λ`, and ANY memory `μ`, every path of `unitaryNoting.den c Λ μ`
is `EpisodicTrace ((Machine.lead .var).eval Λ)`! -/
theorem episodic_unitaryNoting_den (c : QL.BinaryTree) (Λ : ℕ) (μ : ℕ → Crypto.Word) :
    (unitaryNoting.den c Λ μ).All fun es _ => EpisodicTrace ((Machine.lead .var).eval Λ) es := by
  rw [Device.den]
  dsimp only [Device.program, mainOf, Main.den]
  rw [ITree.all_map]
  dsimp only [Machine.whole, Stmt.den_invoke, Actuals.run, Comp.place]
  refine episodicComp_map _ (episodicComp_rename _ ?_)
  refine episodic_body _ _ _ (fun r z => ?_) (fun r z => ?_) _ _
  · rcases r with ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
    exact episodic_record_handler z
  · rcases r with ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
    dsimp only [Device.served, unitaryNoting, unitaryDevice, Device.noting, Device.besides, Device.echoes,
      Bool.cond_true]
    rw [Stmt.den_seq]
    refine episodicComp_bind ?_ fun z' => ?_
    · rw [Stmt.den_mapNames]
      exact episodic_mapNames_noOracle _ (episodic_unitaryHost z)
    · exact episodic_record_echo z'

/-- **Generic `Makes` → `DepthWithin` Bridge (with `withCoin` lift)**. -/
theorem depthWithin_withCoin_of_makes {P : Prog Empty Empty} {ps : List ℕ} {N s B : ℕ} {D : ℕ∞}
    {t : List Crypto.Word → Comp noOracle (Fin B → Crypto.Word)}
    (hmakes : ∀ input, Makes P ps input N s (t input))
    (hdepth : ∀ input, (t input).All fun es _ => Comp.Trace.depth nofun 0 es ≤ D) :
    P.withCoin.DepthWithin Arity.empty.withCoin ps 0 D := by
  intro fuel O R input _ r hr hhalt
  obtain ⟨_, es, l, hp, halong⟩ := Prog.path_of_halted hr hhalt
  rw [halong.depth]
  rw [Prog.withCoin, Prog.tree_mapNames Arity.empty.toWithCoin] at hp
  have hqeq : ∀ {t : Comp Arity.empty.qsig (Prog.Store × Crypto.Cost)} (top : ℕ) {es' l'},
      (Comp.mapNames Arity.empty.toWithCoin t).Path es' l' →
      ∃ es₀, t.Path es₀ l' ∧
        Comp.Trace.qevents Arity.empty.withCoin.qdepth top es' = Comp.Trace.qevents Arity.empty.qdepth top es₀ := by
    intro t
    induction t with
    | done a =>
      intro top es' l' hp'; cases hp'; exact ⟨[], ITree.Path.done a, rfl⟩
    | ask e q k ih =>
      intro top es' l' hp'
      cases e with
      | call o => exact o.elim
      | qcall o => exact o.elim
      | abort =>
        simp only [Comp.mapNames] at hp'
        cases hp' with | ask r _ => exact r.elim
      | idle c => exact c.elim
      | gate g =>
        simp only [Comp.mapNames] at hp'
        cases hp' with
        | ask r hrest =>
          obtain ⟨es₀, hp₀, hq⟩ := ih r top hrest
          exact ⟨⟨.gate g, q, r⟩ :: es₀,
            @ITree.Path.ask Arity.empty.qsig.effects _ (.gate g) q k r es₀ l' hp₀,
            by simp [Comp.Trace.qevents, hq]⟩
      | measure =>
        simp only [Comp.mapNames] at hp'
        cases hp' with
        | ask r hrest =>
          obtain ⟨es₀, hp₀, hq⟩ := ih r top hrest
          exact ⟨⟨.measure, q, r⟩ :: es₀,
            @ITree.Path.ask Arity.empty.qsig.effects _ .measure q k r es₀ l' hp₀,
            by simp [Comp.Trace.qevents, hq]⟩
      | alloc =>
        simp only [Comp.mapNames] at hp'
        cases hp' with
        | ask r hrest =>
          obtain ⟨es₀, hp₀, hq⟩ := ih r (top + q) hrest
          exact ⟨⟨.alloc, q, r⟩ :: es₀,
            @ITree.Path.ask Arity.empty.qsig.effects _ .alloc q k r es₀ l' hp₀,
            by simp [Comp.Trace.qevents, hq]⟩
      | free =>
        simp only [Comp.mapNames] at hp'
        cases hp' with
        | ask r hrest =>
          obtain ⟨es₀, hp₀, hq⟩ := ih r (top - q) hrest
          exact ⟨⟨.free, q, r⟩ :: es₀,
            @ITree.Path.ask Arity.empty.qsig.effects _ .free q k r es₀ l' hp₀,
            by simp [Comp.Trace.qevents, hq]⟩
  obtain ⟨es₀, hp₀, hq⟩ := hqeq 0 hp
  rw [Comp.Trace.depth, hq]
  set T := max fuel N
  have hpT : (P.tree Arity.empty.qsig 0 0 (.start ps input) T).Path es₀ l :=
    Prog.path_tree_mono hp₀ (le_max_left fuel N)
  have hout : (P.outputWords Arity.empty.qsig ps 0 T B input).Path es₀ (l.1.words B) :=
    ITree.path_map.2 ⟨l, hpT, rfl⟩
  rw [(hmakes input).output T (le_max_right fuel N)] at hout
  exact (hdepth input).path hout

/-- Generic `Makes` → `QubitsWithin` on `P.withCoin`. -/
theorem qubitsWithin_withCoin_of_makes {P : Prog Empty Empty} {ps : List ℕ} {N s B : ℕ}
    {t : List Crypto.Word → Comp noOracle (Fin B → Crypto.Word)}
    (hmakes : ∀ input, Makes P ps input N s (t input)) :
    P.withCoin.QubitsWithin Arity.empty.withCoin ps s := by
  have hhalts : QL.HaltsWithin P ps s N :=
    uses_of_keeps (fun input => (hmakes input).toKeeps) le_rfl
  exact (hhalts.uses_withCoin_qubits le_rfl Option.isSome).qubits

/-- Explicit `Λ = packed (j + 2) (j + 1) j L` witness for `Device.parCode` (exposes all four
components `(lead, width, mid, low)` simultaneously!). -/
theorem makes_par_packed {Ω : Type} [DecidableEq Ω] (D : Device Ω) (c₀ : QL.BinaryTree) (a : ℕ × ℕ) (e : Par)
    {ps : List ℕ} {L c sz N : ℕ}
    (hps : Informed ps (L + c + 2))
    (hL : e.eval (Par.params ps) = L)
    (hT : e.Below (Par.params ps) (L + c + 2))
    (hsz : e.size ≤ sz)
    (hN : timeCoef (textSize c₀) a sz c * timeAt a L ≤ N) :
    let j := (2 ^ a.1 * (L + 2) ^ (a.2 + 1) + (3 * textSize c₀ + 5)).log2 + 1
    let Λ := packed (j + 2) (j + 1) j L
    Packs (j + 2) (j + 1) j L ∧
    roundsAt a L + (3 * textSize c₀ + 5) ≤ 2 ^ j ∧
    ∀ input q, (D.handler Λ).ancillas ≤ q →
      Makes (D.parCode c₀ a e).assemble ps input N q (D.den c₀ Λ (Prog.memOf input)) := by
  intro j Λ
  obtain ⟨b, deg⟩ := a
  set X := 2 ^ b * (L + 2) ^ (deg + 1)
  have habove : X + (3 * textSize c₀ + 5) < 2 ^ j := Nat.lt_log2_self
  have hlevel : L + 2 ≤ X :=
    (Nat.le_self_pow deg.succ_ne_zero _).trans (Nat.le_mul_of_pos_left _ b.two_pow_pos)
  have hrounds : roundsAt (b, deg) L ≤ X :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) deg.le_succ)
  have hbelow : 2 ^ j ≤ (6 * textSize c₀ + 12) * X := by
    have half := Nat.log2_self_le (n := X + (3 * textSize c₀ + 5)) (by omega)
    have htxt : textSize c₀ ≤ textSize c₀ * X := Nat.le_mul_of_pos_right _ (by omega)
    change 2 ^ ((X + (3 * textSize c₀ + 5)).log2 + 1) ≤ _
    rw [pow_succ, Nat.add_mul, Nat.mul_assoc]
    omega
  have hpacks : Packs (j + 2) (j + 1) j L := ⟨by omega, j.lt_succ_self, (j + 1).lt_succ_self⟩
  have hval : (Par.short (3 * textSize c₀ + 5) b deg e).eval (Par.params ps) = Λ := by
    rw [Par.short, Par.eval, Par.eval, Par.eval_num, Par.eval_wide, Par.eval_digit, hL]
    change 6 * 2 ^ j + (2 ^ j + L) = packed (j + 2) (j + 1) j L
    rw [packed, pow_add 2 j 2, pow_add 2 j 1]
    ring
  have hlarger : L ≤ Λ :=
    (Nat.le_add_left ..).trans ((Nat.le_add_left ..).trans (Nat.le_add_left ..))
  have hsize_short : (Par.short (3 * textSize c₀ + 5) b deg e).size ≤
      3 * sz + 8 * (b.size + (deg + 1).size + (3 * textSize c₀ + 5).size) + 46 := by
    rw [Par.size_short]; omega
  have hparts : (Par.short (3 * textSize c₀ + 5) b deg e).Below (Par.params ps) (Λ + c + 2) :=
    .short (hT.mono (by omega)) (hval.trans_le (by omega))
  -- Time bound from `Device.time_le` + `Par.cost`
  have htime_lt : (D.program c₀).time Λ 1 +
      (Par.short (3 * textSize c₀ + 5) b deg e).cost (Λ + c + 2) + 4 * (L + c + 2 + 1) <
      timeCoef (textSize c₀) (b, deg) sz c * timeAt (b, deg) L := by
    have hsmall := hpacks.packed_lt
    have hdigits : j + 2 + 1 ≤ 4 * 2 ^ j := by have := j.lt_two_pow_self; omega
    have htime := D.time_le (c := c₀) hpacks
    have hpow24 : ∀ i ≤ 24, (2 ^ j) ^ i ≤ (2 ^ j) ^ 24 := fun i hi =>
      Nat.pow_le_pow_right j.two_pow_pos hi
    have hstep1 : (D.program c₀).time Λ 1 +
        (Par.short (3 * textSize c₀ + 5) b deg e).cost (Λ + c + 2) + 4 * (L + c + 2 + 1) <
        (2 ^ 204 * textSize c₀ +
          (3 * sz + 8 * (b.size + (deg + 1).size + (3 * textSize c₀ + 5).size) + 47) *
            (140 * (c + 11) ^ 3)) * (2 ^ j) ^ 24 := by
      rw [pow_add 2 j] at hsmall htime
      set y := 2 ^ j
      rw [Nat.add_mul _ _ (y ^ 24), Nat.add_assoc]
      refine Nat.add_lt_add_of_le_of_lt (htime.trans ?_) ?_
      · calc 2 ^ 200 * textSize c₀ * (y ^ 19 * (y * 2 ^ 2 * (j + 2 + 1)))
            ≤ 2 ^ 200 * textSize c₀ * (y ^ 19 * (y * 2 ^ 2 * (4 * y))) := by gcongr
          _ = 2 ^ 204 * textSize c₀ * y ^ 21 := by ring
          _ ≤ 2 ^ 204 * textSize c₀ * y ^ 24 := Nat.mul_le_mul_left _ (hpow24 21 (by decide))
      · set s' := 3 * sz + 8 * (b.size + (deg + 1).size + (3 * textSize c₀ + 5).size) + 46
        have hΛ_parts : Λ + c + 2 + 1 + 1 ≤ (c + 11) * y := by
          have hy1 : 1 ≤ y := j.two_pow_pos
          nlinarith
        have htold : 4 * (L + c + 2 + 1) < (s' + 1) * (140 * (Λ + c + 2 + 1)) := by nlinarith
        calc (Par.short (3 * textSize c₀ + 5) b deg e).cost (Λ + c + 2) + 4 * (L + c + 2 + 1)
            ≤ (s' + 1) * (140 * (Λ + c + 2 + 1) ^ 3) + 4 * (L + c + 2 + 1) := by rw [Par.cost]; gcongr
          _ < (s' + 1) * (140 * ((Λ + c + 2 + 1) ^ 3 + (Λ + c + 2 + 1))) := by
              rw [mul_add 140, mul_add (s' + 1)]; exact Nat.add_lt_add_left htold _
          _ ≤ (s' + 1) * (140 * (Λ + c + 2 + 1 + 1) ^ 3) := by
              gcongr
              generalize Λ + c + 2 + 1 = z
              nlinarith [Nat.zero_le (z ^ 2)]
          _ ≤ (s' + 1) * (140 * ((c + 11) * y) ^ 3) := by gcongr
          _ = (s' + 1) * (140 * (c + 11) ^ 3) * y ^ 3 := by ring
          _ ≤ (s' + 1) * (140 * (c + 11) ^ 3) * y ^ 24 := Nat.mul_le_mul_left _ (hpow24 3 (by decide))
    have hpower : timeAt (b, deg) L = X ^ 24 := by
      rw [timeAt, mul_pow, ← pow_mul, ← pow_mul, mul_comm b, add_mul deg, mul_comm deg]
    refine hstep1.trans_le ?_
    rw [timeCoef, hpower, mul_assoc _ _ (X ^ 24), ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbelow 24)
  refine ⟨hpacks, by omega, fun input q hq => ?_⟩
  have hrun : (D.parCode c₀ (b, deg) e).Runs (D.Θ (low.eval Λ)) (D.ar (low.eval Λ)).prices ⊤ 0 (.start ps input)
      (D.den c₀ Λ (Prog.memOf input)) fun x E k => x = E.words (mid.eval Λ) ∧
        (D.parCode c₀ (b, deg) e).overhead + k + (ps.map Prog.wt).sum ≤ N := by
    have hbefore := Par.runs_before (Par.aregs_start ps input) hparts (fun E hE mem => by
      have hdev := @Device.runs _ _ D c₀ Λ E (hE.trans hval) 0 le_rfl
      simpa [mem, Comp.place_zero] using hdev)
    refine hbefore.mono fun x E k ⟨hx, hk⟩ => ⟨hx, ?_⟩
    have htold := hps.words_le
    change ((Par.short (3 * textSize c₀ + 5) b deg e).before (D.program c₀).code).overhead + k +
      (ps.map Prog.wt).sum ≤ N
    omega
  exact Makes.of_code hps.four (Nat.zero_add q ▸ Device.qubitsWithin_den hq _ :) hrun

/-- **Sharp Exact `QubitsWithin` for `s.long.withCoin` (`smallJKeyFinder`)**:
`qubits ≤ 6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1)`. -/
theorem long_qubitsWithin_exact (s : Machine.Source) {ps : List ℕ} {L c sz N : ℕ}
    (hps : Informed ps (L + c + 2))
    (hL : s.level.eval (Par.params ps) = L)
    (hT : s.level.Below (Par.params ps) (L + c + 2))
    (hsz : s.level.size ≤ sz)
    (hN : timeCoef (textSize (hosted s.code)) s.a sz c * timeAt s.a L ≤ N) :
    let j := (2 ^ s.a.1 * (L + 2) ^ (s.a.2 + 1) + (3 * textSize (hosted s.code) + 5)).log2 + 1
    s.long.withCoin.QubitsWithin Arity.empty.withCoin ps (6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1)) := by
  intro j
  obtain ⟨hpacks, -, hmakes⟩ := makes_par_packed Long.noting (hosted s.code) s.a s.level hps hL hT hsz hN
  obtain ⟨-, hwidth, hmid, -⟩ := hpacks.eval
  have hanc : (Long.noting.handler (packed (j + 2) (j + 1) j L)).ancillas =
      6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1) := by
    dsimp only [Device.handler, Long.noting, Long.device, Device.noting, Device.besides]
    rw [Stmt.ancillas_mapNames, ancillas_host, hwidth, hmid]
  exact qubitsWithin_withCoin_of_makes fun input => (hmakes input _ hanc.le).silence

/-- **Unconditional Concrete `Within`, `QubitsWithin`, and Finite `DepthWithin` for `longUnitary s`**:
On EVERY input and EVERY syntactic path:
- `time ≤ N`,
- `qubits ≤ 6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1)`,
- `depth ≤ 2 ^ (j + 2)` (strictly finite!). -/
theorem longUnitary_within_qubits_depth (s : Machine.Source) {ps : List ℕ} {L c sz N : ℕ}
    (hps : Informed ps (L + c + 2))
    (hL : s.level.eval (Par.params ps) = L)
    (hT : s.level.Below (Par.params ps) (L + c + 2))
    (hsz : s.level.size ≤ sz)
    (hN : timeCoef (textSize (hosted s.code)) s.a sz c * timeAt s.a L ≤ N) :
    let j := (2 ^ s.a.1 * (L + 2) ^ (s.a.2 + 1) + (3 * textSize (hosted s.code) + 5)).log2 + 1
    (longUnitary s).withCoin.Within Arity.empty.withCoin ps 0 N ∧
    (longUnitary s).withCoin.QubitsWithin Arity.empty.withCoin ps (6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1)) ∧
    (longUnitary s).withCoin.DepthWithin Arity.empty.withCoin ps 0 (2 ^ (j + 2) : ℕ) := by
  intro j
  obtain ⟨hpacks, -, hmakes⟩ := makes_par_packed unitaryNoting (hosted s.code) s.a s.level hps hL hT hsz hN
  obtain ⟨hlead, hwidth, hmid, -⟩ := hpacks.eval
  have hanc : (unitaryNoting.handler (packed (j + 2) (j + 1) j L)).ancillas =
      6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1) := by
    dsimp only [Device.handler, unitaryNoting, unitaryDevice, Device.noting, Device.besides]
    rw [Stmt.ancillas_mapNames, ancillas_unitaryHost, hwidth, hmid]
  have hsil : ∀ input, Makes (longUnitary s) ps input N (6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1))
      (mute (unitaryNoting.den (hosted s.code) (packed (j + 2) (j + 1) j L) (Prog.memOf input))) :=
    fun input => (hmakes input _ hanc.le).silence
  have hhalts : QL.HaltsWithin (longUnitary s) ps (6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1)) N :=
    uses_of_keeps (fun input => (hsil input).toKeeps) le_rfl
  refine ⟨(hhalts.uses_withCoin Option.isSome).time, qubitsWithin_withCoin_of_makes hsil,
    depthWithin_withCoin_of_makes hsil fun input => ?_⟩
  have hepi := episodic_unitaryNoting_den (hosted s.code) (packed (j + 2) (j + 1) j L) (Prog.memOf input)
  rw [hlead] at hepi
  exact depth_mute (hepi.mono fun _ _ h => h.depth_le nofun)

/-! ## 4. `eraseMeas` & Exact Semantic Equivalence on `Stream.Lists` -/

/-- Erase all `.measure` queries by taking the `false` branch (leaves all gates intact). -/
def eraseMeas {α : Type} : Comp noOracle α → Comp noOracle α
  | .done a => .done a
  | .ask .measure _ k => eraseMeas (k false)
  | .ask e q k => .ask e q fun r => eraseMeas (k r)

private theorem eraseMeas_map {α β : Type} (f : α → β) (t : Comp noOracle α) :
    eraseMeas (t.map f) = (eraseMeas t).map f := by
  induction t with
  | done a => rfl
  | ask e q k ih => cases e <;> simp [eraseMeas, ITree.map, ih]

private theorem eraseMeas_bind {α β : Type} (t : Comp noOracle α) (k : α → Comp noOracle β) :
    eraseMeas (t.bind k) = (eraseMeas t).bind fun a => eraseMeas (k a) := by
  induction t with
  | done a => rfl
  | ask e q k' ih => cases e <;> simp [eraseMeas, ITree.bind, ih]

private theorem eraseMeas_rename {α : Type} (ρ : ℕ → ℕ) (t : Comp noOracle α) :
    eraseMeas (Comp.rename ρ t) = Comp.rename ρ (eraseMeas t) := by
  induction t with
  | done a => rfl
  | ask e q k ih => cases e <;> simp [eraseMeas, Comp.rename_ask, ih]

private theorem eraseMeas_struck (k : Crypto.Word) :
    eraseMeas (struck noOracle k) = unitaryStruck noOracle k := by
  unfold struck unitaryStruck
  split_ifs <;> rfl

private theorem eraseMeas_rounds {M n T K : ℕ} (pos : 0 < n) (cells : 0 < K)
    (μ : Mem.Val M) (c : Fin M → Crypto.Word) (k : ℕ) (p q r j w) :
    eraseMeas (Long.rounds noOracle T K μ c pos k (withSizes K p q r j w)) =
      unitaryRounds noOracle T K μ c pos k (withSizes K p q r j w) := by
  induction k generalizing p q r j w with
  | zero => rfl
  | succ k ih =>
    obtain ⟨p', q', r', k', ⟨st, mk, y, ⟨⟩⟩, found, aims⟩ := exists_locate (Θ := noOracle) (T := T) pos cells
      ((), (), (), (), (), c, μ.top, μ.A, μ.B, fun _ => (1 : Crypto.Word), ()) p q r j w
    rw [Long.rounds, unitaryRounds, unitaryRoundsGen, walkM, walkM, found, done_bind, done_bind, den_obey, den_unitaryObey]
    simp only [Comp.place, rename_map, ITree.bind_map]
    rw [eraseMeas_bind, eraseMeas_rename, eraseMeas_struck]
    refine congrArg (ITree.bind _) (funext fun z => ?_)
    exact ih p' q' r' k' _

/-- Strip `.fresh` orders to `.idle` (identical gates, zero mid-circuit resets). -/
@[expose] def stripFresh : QL.Order → QL.Order
  | .fresh _ => .idle
  | o => o

private theorem stripFresh_gates (l : List QL.Order) :
    (l.map stripFresh).flatMap QL.Order.gates = l.flatMap QL.Order.gates := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    cases o <;> simp [stripFresh, QL.Order.gates, ih]

private theorem eraseMeas_order_play {L : ℕ} {o : QL.Order} (ho : o.reads = false) :
    eraseMeas (o.play noOracle L) = (stripFresh o).play noOracle L := by
  cases o with
  | idle => rfl
  | gate g ws => simp [QL.Order.play, stripFresh, eraseMeas]
  | read w => simp [QL.Order.reads] at ho
  | fresh k => simp [QL.Order.play, stripFresh, eraseMeas]

private theorem eraseMeas_plot_ofList {L : ℕ} {orders : List QL.Order} {s : List Bool}
    (hreads : ∀ o ∈ orders, o.reads = false) :
    eraseMeas ((QL.Plot.ofList orders s).play noOracle L) =
      (QL.Plot.ofList (orders.map stripFresh) s).play noOracle L := by
  induction orders with
  | nil => rfl
  | cons o orders ih =>
    simp only [QL.Plot.ofList, List.foldr_cons, List.map_cons, QL.Plot.play]
    have ho : o.reads = false := hreads o (List.mem_cons_self ..)
    have hso : (stripFresh o).reads = false := by cases o <;> simp [stripFresh, QL.Order.reads] at ho ⊢
    rw [eraseMeas_bind, eraseMeas_order_play ho]
    refine congrArg (ITree.bind _) (funext fun _ => ?_)
    have hrest := ih fun o' ho' => hreads o' (List.mem_cons_of_mem _ ho')
    exact hrest

/-- Length of the deterministic default (`false`/`()`) path of a `Comp noOracle α`. -/
private def defaultLen {α : Type} : Comp noOracle α → ℕ
  | .done _ => 0
  | .ask .measure _ k => 1 + defaultLen (k false)
  | .ask (.gate _) _ k => 1 + defaultLen (k ())
  | .ask .alloc _ k => 1 + defaultLen (k ())
  | .ask .free _ k => 1 + defaultLen (k ())
  | .ask .abort _ _ => 0
  | .ask (.call o) _ _ => Empty.elim o
  | .ask (.qcall o) _ _ => Empty.elim o
  | .ask (.idle o) _ _ => Empty.elim o

/-- Value at the end of the deterministic default path of a `Comp noOracle α` (`none` if `.abort`). -/
private def defaultVal? {α : Type} : Comp noOracle α → Option α
  | .done a => some a
  | .ask .measure _ k => defaultVal? (k false)
  | .ask (.gate _) _ k => defaultVal? (k ())
  | .ask .alloc _ k => defaultVal? (k ())
  | .ask .free _ k => defaultVal? (k ())
  | .ask .abort _ _ => none
  | .ask (.call o) _ _ => Empty.elim o
  | .ask (.qcall o) _ _ => Empty.elim o
  | .ask (.idle o) _ _ => Empty.elim o

private theorem defaultLen_measureAll {α : Type} (qs : List ℕ) (f : List Bool → α) :
    defaultLen ((QL.measureAll noOracle qs).map f) = qs.length := by
  induction qs generalizing f with
  | nil => rfl
  | cons q qs ih =>
    simp only [QL.measureAll, ITree.map_ask, defaultLen, ITree.map_map, List.length_cons]
    rw [ih]
    omega

private theorem defaultVal?_measureAll {α : Type} (qs : List ℕ) (f : List Bool → α) :
    defaultVal? ((QL.measureAll noOracle qs).map f) = some (f (List.replicate qs.length false)) := by
  induction qs generalizing f with
  | nil => rfl
  | cons q qs ih =>
    simp only [QL.measureAll, ITree.map_ask, ITree.map_map, defaultVal?, List.length_cons, List.replicate_succ]
    exact ih (fun l => f (false :: l))

private theorem defaultLen_bind_measureAll {α β : Type} (t : Comp noOracle α) (qs : List ℕ)
    (f : α → List Bool → β) (ht : t.Total) :
    defaultLen (t.bind fun a => (QL.measureAll noOracle qs).map (f a)) = defaultLen t + qs.length := by
  induction t with
  | done a => simp [defaultLen, defaultLen_measureAll]
  | ask e q k ih =>
    cases ht with
    | ask hne hk =>
      cases e with
      | call o | qcall o | idle o => exact Empty.elim o
      | abort => exact Empty.elim hne.some
      | measure => simp only [ITree.bind, defaultLen, ih false (hk false)]; omega
      | gate _ => simp only [ITree.bind, defaultLen, ih () (hk ())]; omega
      | alloc => simp only [ITree.bind, defaultLen, ih () (hk ())]; omega
      | free => simp only [ITree.bind, defaultLen, ih () (hk ())]; omega

private theorem bind_measureAll_inj {α β : Type} {qs : List ℕ} {f : α → List Bool → β}
    (hf : ∀ a₁ a₂ l, f a₁ l = f a₂ l → a₁ = a₂)
    {t₁ t₂ : Comp noOracle α} (ht₁ : t₁.Total) (ht₂ : t₂.Total)
    (heq : (t₁.bind fun a => (QL.measureAll noOracle qs).map (f a)) =
           (t₂.bind fun a => (QL.measureAll noOracle qs).map (f a))) :
    t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | done a₁ =>
    cases t₂ with
    | done a₂ =>
      have hval := congrArg defaultVal? heq
      simp only [ITree.bind, defaultVal?_measureAll, Option.some.injEq] at hval
      exact congrArg ITree.done (hf a₁ a₂ _ hval)
    | ask e q k =>
      have hlen := congrArg defaultLen heq
      rw [defaultLen_bind_measureAll (.done a₁) qs f ht₁, defaultLen_bind_measureAll (.ask e q k) qs f ht₂] at hlen
      cases ht₂ with
      | ask hne _ =>
        cases e with
        | call o | qcall o | idle o => exact Empty.elim o
        | abort => exact Empty.elim hne.some
        | measure | gate _ | alloc | free => simp [defaultLen] at hlen
  | ask e₁ q₁ k₁ ih =>
    cases t₂ with
    | done a₂ =>
      have hlen := congrArg defaultLen heq
      rw [defaultLen_bind_measureAll (.ask e₁ q₁ k₁) qs f ht₁, defaultLen_bind_measureAll (.done a₂) qs f ht₂] at hlen
      cases ht₁ with
      | ask hne _ =>
        cases e₁ with
        | call o | qcall o | idle o => exact Empty.elim o
        | abort => exact Empty.elim hne.some
        | measure | gate _ | alloc | free => simp [defaultLen] at hlen
    | ask e₂ q₂ k₂ =>
      cases ht₁ with
      | ask hne₁ hk₁ =>
        cases ht₂ with
        | ask hne₂ hk₂ =>
          simp only [ITree.bind, ITree.ask.injEq] at heq
          obtain ⟨rfl, hq, hk⟩ := heq
          have hq' : q₁ = q₂ := eq_of_heq hq
          subst hq'
          have hk' : ∀ r, (k₁ r).bind (fun a => (QL.measureAll noOracle qs).map (f a)) =
              (k₂ r).bind (fun a => (QL.measureAll noOracle qs).map (f a)) := by
            have hk_eq : (fun r => (k₁ r).bind (fun a => (QL.measureAll noOracle qs).map (f a))) =
                (fun r => (k₂ r).bind (fun a => (QL.measureAll noOracle qs).map (f a))) := eq_of_heq hk
            exact congrFun hk_eq
          exact congrArg (ITree.ask e₁ q₁) (funext fun r => ih r (hk₁ r) (hk₂ r) (hk' r))

private theorem withQubits_inj {α : Type} {N : ℕ} (hN : 0 < N) {t₁ t₂ : Comp noOracle α}
    (ht₁ : t₁.Total) (ht₂ : t₂.Total) (heq : Comp.withQubits N t₁ = Comp.withQubits N t₂) :
    t₁ = t₂ := by
  unfold Comp.withQubits Comp.alloc Comp.free Comp.perform at heq
  simp only [hN.ne', ↓reduceIte, ITree.bind] at heq
  have hk : (t₁.bind fun x => ITree.ask .free N fun _ => .done x) =
      (t₂.bind fun x => ITree.ask .free N fun _ => .done x) := by
    have h1 := eq_of_heq (ITree.ask.inj heq).2.2
    exact congrFun h1 ()
  have hlen_bind : ∀ (t : Comp noOracle α), t.Total →
      defaultLen (t.bind fun x => ITree.ask .free N fun _ => .done x) = defaultLen t + 1 := by
    intro t ht
    induction t with
    | done a => rfl
    | ask e q k ih =>
      cases ht with
      | ask hne hk =>
        cases e with
        | call o | qcall o | idle o => exact Empty.elim o
        | abort => exact Empty.elim hne.some
        | measure => simp only [ITree.bind, defaultLen, ih false (hk false)]; omega
        | gate _ => simp only [ITree.bind, defaultLen, ih () (hk ())]; omega
        | alloc => simp only [ITree.bind, defaultLen, ih () (hk ())]; omega
        | free => simp only [ITree.bind, defaultLen, ih () (hk ())]; omega
  have hfree_inj : ∀ {t₁ t₂ : Comp noOracle α}, t₁.Total → t₂.Total →
      (t₁.bind fun x => ITree.ask .free N fun _ => .done x) =
      (t₂.bind fun x => ITree.ask .free N fun _ => .done x) → t₁ = t₂ := by
    intro t₁
    induction t₁ with
    | done a₁ =>
      intro t₂ ht₁ ht₂ hk'
      cases t₂ with
      | done a₂ =>
        simp only [ITree.bind] at hk'
        have h1 := congrFun (eq_of_heq (ITree.ask.inj hk').2.2) ()
        exact congrArg ITree.done (ITree.done.inj h1)
      | ask e q k =>
        have hlen := congrArg defaultLen hk'
        rw [hlen_bind (.done a₁) ht₁, hlen_bind (.ask e q k) ht₂] at hlen
        cases ht₂ with
        | ask hne _ =>
          cases e with
          | call o | qcall o | idle o => exact Empty.elim o
          | abort => exact Empty.elim hne.some
          | measure | gate _ | alloc | free => simp [defaultLen] at hlen
    | ask e₁ q₁ k₁ ih =>
      intro t₂ ht₁ ht₂ hk'
      cases t₂ with
      | done a₂ =>
        have hlen := congrArg defaultLen hk'
        rw [hlen_bind (.ask e₁ q₁ k₁) ht₁, hlen_bind (.done a₂) ht₂] at hlen
        cases ht₁ with
        | ask hne _ =>
          cases e₁ with
          | call o | qcall o | idle o => exact Empty.elim o
          | abort => exact Empty.elim hne.some
          | measure | gate _ | alloc | free => simp [defaultLen] at hlen
      | ask e₂ q₂ k₂ =>
        cases ht₁ with
        | ask hne₁ hk₁ =>
          cases ht₂ with
          | ask hne₂ hk₂ =>
            simp only [ITree.bind, ITree.ask.injEq] at hk'
            obtain ⟨rfl, hq, hkk⟩ := hk'
            have hq' : q₁ = q₂ := eq_of_heq hq
            subst hq'
            have hkk' : ∀ r, (k₁ r).bind (fun x => ITree.ask .free N fun _ => .done x) =
                (k₂ r).bind (fun x => ITree.ask .free N fun _ => .done x) := congrFun (eq_of_heq hkk)
            exact congrArg (ITree.ask e₁ q₁) (funext fun r => ih r (hk₁ r) (hk₂ r) (hkk' r))
  exact hfree_inj ht₁ ht₂ hk

/-- A stream is a purely unitary `Stream.Lists` circuit (no `Order.read` / `Reacts`) within `(B, M, W)`. -/
@[expose] def Stream.FitsLists (B M W : ℕ) (J : QL.Stream) : Prop :=
  J.b ≤ B ∧ ∃ l, J.Lists l ∧ l.length ≤ M ∧ QL.Order.Tidy (W * (J.b * 3)) l 0

theorem Stream.FitsLists.mono {B M W B' M' W' : ℕ} {J : QL.Stream} (h : Stream.FitsLists B M W J)
    (hB : B ≤ B') (hM : M ≤ M') (hW : W ≤ W') : Stream.FitsLists B' M' W' J :=
  ⟨h.1.trans hB, h.2.imp fun _ ⟨hl, hlen, htidy⟩ =>
    ⟨hl, hlen.trans hM, htidy.mono (Nat.mul_le_mul_right _ hW)⟩⟩

theorem Stream.FitsLists.of_fits_and_lists {B M W : ℕ} {J : QL.Stream}
    (hfits : J.Fits B M W) (hlists : ∃ l, J.Lists l) : Stream.FitsLists B M W J := by
  refine ⟨hfits.1, ?_⟩
  rcases hfits.2 with hleft | ⟨-, μ, hreacts⟩
  · exact hleft
  · obtain ⟨l, hl⟩ := hlists
    exact False.elim (hl.not_reacts ⟨μ, M, hreacts⟩)

private theorem order_tidy_stripFresh {L : ℕ} :
    ∀ {l : List QL.Order} {top₁ top₂ : ℕ},
      QL.Order.Tidy L l top₁ → top₁ + l.length ≤ top₂ → top₂ ≤ L →
      QL.Order.Tidy L (l.map stripFresh) top₂
  | [], _, _, _, _, _ => trivial
  | o :: l, top₁, top₂, ⟨hnear, hrest⟩, htop, hL => by
    have htaken : o.taken top₁ + l.length ≤ (stripFresh o).taken top₂ := by
      cases o <;> simp [stripFresh, QL.Order.taken] at htop ⊢ <;> omega
    have htop₂' : (stripFresh o).taken top₂ ≤ L := by
      cases o <;> simp [stripFresh, QL.Order.taken] at hL ⊢ <;> omega
    refine ⟨?_, order_tidy_stripFresh hrest htaken htop₂'⟩
    cases o with
    | idle => exact nofun
    | fresh k => exact nofun
    | gate g ws =>
      intro w hw
      have hlive := hnear w hw
      obtain ⟨_ | _, m⟩ := w <;> simp only [QL.Spot.Live, Bool.cond_true, Bool.cond_false] at hlive ⊢ <;> omega
    | read w =>
      intro w' hw'
      have hlive := hnear w' hw'
      obtain ⟨_ | _, m⟩ := w' <;> simp only [QL.Spot.Live, Bool.cond_true, Bool.cond_false] at hlive ⊢ <;> omega

private theorem order_fits_stripFresh {b : ℕ} {o : QL.Order} (h : o.Fits b) : (stripFresh o).Fits b := by
  cases o with
  | fresh _ => exact ⟨nofun, nofun⟩
  | idle | gate _ _ | read _ => exact h

private theorem plot_ofList_cons (o : QL.Order) (l : List QL.Order) (s : List Bool) :
    QL.Plot.ofList (o :: l) s = .next o fun _ => QL.Plot.ofList l s := rfl

private theorem plot_ofList_stripFresh_kraus {L N b : ℕ} (pos : 0 < L) (room : 2 * L ≤ N)
    {orders : List QL.Order} {s : List Bool} {top : ℕ}
    (hreads : ∀ o ∈ orders, o.reads = false)
    (htidy : (QL.Plot.ofList (orders.map stripFresh) s).Tidy b L top)
    (g : List Bool → (ℕ → Bool) → ℝ≥0∞) :
    let t' := QL.Plot.ofList (orders.map stripFresh) s
    ∑ w, ∑ x, ENNReal.ofReal (‖QL.Obeyed.kraus L N (t'.moves w) x 0‖ ^ 2) *
        g (t'.last w) (fun q => decide (q < L) && x.getLsbD q) =
      t'.mean (fun s y => g s fun q => decide (q < L) && y (false, q)) (.ket fun _ => false) := by
  intro t'
  -- Every order in `orders.map stripFresh` is `.idle` or `.gate`, so `t'` has a unique real way (all `false`)
  have hno_meas : ∀ o ∈ orders.map stripFresh, o.measures = false := by
    intro o ho
    obtain ⟨o₀, ho₀, rfl⟩ := List.mem_map.1 ho
    have hr := hreads o₀ ho₀
    cases o₀ <;> simp [stripFresh, QL.Order.measures, QL.Order.reads] at hr ⊢
  have hm_all_gen : ∀ (ls : List QL.Order) (w : (QL.Plot.ofList ls s).Way),
      (∀ x ∈ ls, x.measures = false) →
      ∀ m ∈ (QL.Plot.ofList ls s).moves w, m.1.measures = false := by
    intro ls
    induction ls with
    | nil => intro _ _ _ hm; exact False.elim (List.not_mem_nil hm)
    | cons o' l' ihl =>
      intro w hls m hm
      rcases List.mem_cons.1 hm with rfl | hm'
      · exact hls o' (List.mem_cons_self ..)
      · exact ihl w.2 (fun x hx => hls x (List.mem_cons_of_mem _ hx)) m hm'
  -- Construct the unique all-`false` way through `Plot.ofList l s`
  have hway_sum : ∀ (l : List QL.Order) (htl : (QL.Plot.ofList l s).Tidy b L top)
      (hnm : ∀ o ∈ l, o.measures = false) (hnr : ∀ o ∈ l, o.reads = false),
      ∃ w₀ : (QL.Plot.ofList l s).Way,
        (∀ m ∈ (QL.Plot.ofList l s).moves w₀, m.Real) ∧
        (QL.Plot.ofList l s).last w₀ = s ∧
        ((QL.Plot.ofList l s).moves w₀).foldl (fun ψ m => m.act ψ) (.ket fun _ => false) =
          QL.Circ.act (l.flatMap QL.Order.gates) (.ket fun _ => false) ∧
        ∀ w ≠ w₀, QL.Obeyed.kraus L N ((QL.Plot.ofList l s).moves w) = 0 := by
    intro l
    induction l with
    | nil =>
      intro _ _ _
      exact ⟨(), nofun, rfl, rfl, fun w hw => (hw (by cases w; rfl)).elim⟩
    | cons o l ih =>
      intro htl hnm hnr
      have ho_m : o.measures = false := hnm o (List.mem_cons_self ..)
      have ho_r : o.reads = false := hnr o (List.mem_cons_self ..)
      have ho_taken : o.taken top = top := by cases o <;> simp [QL.Order.measures, QL.Order.taken] at ho_m ⊢
      obtain ⟨w₀, hreal, hlast, hact, hzero⟩ := ih (by simpa [QL.Plot.ofList, QL.Plot.Tidy, ho_taken] using htl.2 false)
        (fun o' ho' => hnm o' (List.mem_cons_of_mem _ ho'))
        (fun o' ho' => hnr o' (List.mem_cons_of_mem _ ho'))
      refine ⟨⟨false, w₀⟩, ?_, hlast, ?_, ?_⟩
      · intro m hm
        rcases List.mem_cons.1 hm with rfl | hm'
        · exact nofun
        · exact hreal m hm'
      · simp only [plot_ofList_cons, QL.Plot.moves, List.foldl_cons, List.flatMap_cons, QL.Circ.act_append]
        have hact0 : QL.Obeyed.act (o, false) (.ket fun _ => false) = QL.Circ.act o.gates (.ket fun _ => false) := by
          cases o <;> simp [QL.Order.measures, QL.Obeyed.act, QL.Order.gates] at ho_m ⊢
        -- Use linearity of `foldl` on the rest!
        have hfold_eq : ∀ (ψ : QL.Amp QL.Spot) (ms : List QL.Obeyed),
            (∀ m ∈ ms, m.1.measures = false) →
            ms.foldl (fun ψ m => m.act ψ) ψ = QL.Circ.act (ms.flatMap fun m => m.1.gates) ψ := by
          intro ψ ms hms
          induction ms generalizing ψ with
          | nil => rfl
          | cons m ms ihm =>
            have hm0 := hms m (List.mem_cons_self ..)
            have hactm : m.act ψ = QL.Circ.act m.1.gates ψ := by
              cases m1 : m.1 <;> simp [m1, QL.Order.measures, QL.Obeyed.act, QL.Order.gates] at hm0 ⊢
            simp only [List.foldl_cons, List.flatMap_cons, QL.Circ.act_append, hactm]
            exact ihm _ fun m' hm' => hms m' (List.mem_cons_of_mem _ hm')
        have hm_gates_gen : ∀ (ls : List QL.Order) (w : (QL.Plot.ofList ls s).Way),
            ((QL.Plot.ofList ls s).moves w).flatMap (fun m => m.1.gates) = ls.flatMap QL.Order.gates := by
          intro ls
          induction ls with
          | nil => intro _; rfl
          | cons o' l' ihl =>
            intro w
            simp only [plot_ofList_cons, QL.Plot.moves, List.flatMap_cons]
            exact congrArg (o'.gates ++ ·) (ihl w.2)
        have hm_all := hm_all_gen l w₀ (fun x hx => hnm x (List.mem_cons_of_mem _ hx))
        have hm_gates := hm_gates_gen l w₀
        rw [hact0, hfold_eq _ _ hm_all, hm_gates]
      · intro w hne
        obtain ⟨z, w'⟩ := w
        cases z with
        | true =>
          simp only [plot_ofList_cons, QL.Plot.moves, QL.Obeyed.kraus, List.foldr_cons]
          have hkz : o.kraus L N true = 0 := by
            cases o <;> simp [QL.Order.measures, QL.Order.kraus] at ho_m ⊢
          rw [hkz, Matrix.mul_zero]
        | false =>
          have hne' : (w' : (QL.Plot.ofList l s).Way) ≠ w₀ := fun h => hne (by subst h; rfl)
          simp only [plot_ofList_cons, QL.Plot.moves, QL.Obeyed.kraus, List.foldr_cons]
          change QL.Obeyed.kraus L N ((QL.Plot.ofList l s).moves w') * o.kraus L N false = 0
          rw [hzero w' hne', Matrix.zero_mul]
  have hnr' : ∀ o ∈ orders.map stripFresh, o.reads = false := by
    intro o ho
    obtain ⟨o₀, ho₀, rfl⟩ := List.mem_map.1 ho
    have hr := hreads o₀ ho₀
    cases o₀ <;> simp [stripFresh, QL.Order.reads] at hr ⊢
  obtain ⟨w₀, hreal, hlast, hact, hzero⟩ := hway_sum (orders.map stripFresh) htidy hno_meas hnr'
  -- Collapse the `w`-sum to `w₀`!
  rw [Finset.sum_eq_single w₀ (fun w _ hne => by dsimp only [t']; rw [hzero w hne]; simp)
    (fun h => (h (Finset.mem_univ _)).elim)]
  -- Use `Plot.kraus_moves` on `w₀`!
  have hused : QL.Amp.Used L top (.ket fun _ => false) := by
    intro y hy w hw
    obtain rfl : y = fun _ => false := by_contra fun other => hy (by simp [QL.Amp.ket, other])
    cases hw
  have haside : QL.Spot.Aside L N top (fun _ => false) := ⟨fun _ => rfl, fun _ _ => rfl⟩
  have hkm := (QL.Plot.kraus_moves pos room htidy w₀ hreal hused haside).2
  have hfold_top : ((QL.Plot.ofList (orders.map stripFresh) s).moves w₀).foldl
      (fun (r : ℕ × (QL.Spot → Bool)) m => (m.1.taken r.1, m.gone L r.1 r.2))
      (top, fun _ => false) = (top, fun _ => false) := by
    have hno_m_moves := hm_all_gen (orders.map stripFresh) w₀ hno_meas
    have hgo : ∀ (ms : List QL.Obeyed), (∀ m ∈ ms, m.1.measures = false) →
        ms.foldl (fun (r : ℕ × (QL.Spot → Bool)) m => (m.1.taken r.1, m.gone L r.1 r.2)) (top, fun _ => false) =
          (top, fun _ => false) := by
      intro ms hms
      induction ms with
      | nil => rfl
      | cons m ms ihm =>
        have hm0 := hms m (List.mem_cons_self ..)
        have hstep : (m.1.taken top, m.gone L top (fun _ => false)) = (top, fun _ => false) := by
          rcases m with ⟨m1, m2⟩
          cases m1 <;> simp [QL.Order.measures, QL.Order.taken, QL.Obeyed.gone] at hm0 ⊢
        simp only [List.foldl_cons, hstep]
        exact ihm fun m' hm' => hms m' (List.mem_cons_of_mem _ hm')
    exact hgo _ hno_m_moves
  rw [hfold_top, hact] at hkm
  have hslice0 : QL.Spot.slice L N top (.ket fun _ => false) (fun _ => false) = Pi.single 0 1 := by
    rw [QL.Spot.slice_ket (fun _ => rfl), ite_eq_left (show QL.Spot.left L N top _ = _ from Function.extend_const ..)]
    congr
    exact BitVec.eq_of_getLsbD_eq fun i hi => by simp [QL.Spot.getLsbD_held]
  rw [hslice0] at hkm
  have hcol : ∀ x : BitVec N, QL.Obeyed.kraus L N (t'.moves w₀) x 0 =
      QL.Spot.slice L N top (QL.Circ.act ((orders.map stripFresh).flatMap QL.Order.gates) (.ket fun _ => false))
        (fun _ => false) x := by
    intro x
    have hx := congrFun hkm x
    dsimp only [t'] at hx ⊢
    rw [Matrix.mulVec, dotProduct] at hx
    simpa [Pi.single_apply] using hx
  simp_rw [hcol]
  dsimp only [t']
  rw [hlast]
  rw [QL.Plot.mean_ofList hnr']
  -- Now compare the finite sum over `BitVec N` with the `tsum` over `Spot → Bool`!
  set Ψ := QL.Circ.act ((orders.map stripFresh).flatMap QL.Order.gates) (.ket fun _ => false)
  have hwires : ∀ w ∈ QL.Circ.wires ((orders.map stripFresh).flatMap QL.Order.gates),
      w ∈ Set.range (QL.Spot.seats L N top) := by
    intro w hw
    rw [QL.Circ.wires, List.mem_flatMap] at hw
    obtain ⟨γ, hγ, hwg⟩ := hw
    rw [List.mem_flatMap] at hγ
    obtain ⟨o, ho, hγo⟩ := hγ
    have hfit_o : o.Fits b := (QL.Plot.tidy_ofList_iff.1 htidy).1 o ho
    have hw_in : w ∈ o.wires := hfit_o.wf.2 (by rw [QL.Circ.wires]; exact List.mem_flatMap.2 ⟨γ, hγo, hwg⟩)
    have hnear_o : o.Near L top := by
      have hord := (QL.Plot.tidy_ofList_iff.1 htidy).2
      clear htidy hkm hcol hact hzero hreal hlast hway_sum hnr' hfit_o hw_in hγo hwg
      generalize orders.map stripFresh = ls at hord ho hno_meas
      induction ls with
      | nil => cases ho
      | cons o' ls ih =>
        rcases List.mem_cons.1 ho with rfl | ho'
        · exact hord.1
        · have hm0 : o'.measures = false := hno_meas o' (List.mem_cons_self ..)
          have htk : o'.taken top = top := by
            cases o' <;> simp [QL.Order.measures, QL.Order.taken] at hm0 ⊢
          exact ih (htk ▸ hord.2) ho' (fun x hx => hno_meas x (List.mem_cons_of_mem _ hx))
    have hlive : w.Live L top := by
      have hm_o := hno_meas o ho
      cases o with
      | fresh _ => simp [QL.Order.measures] at hm_o
      | idle | gate _ _ | read _ => exact hnear_o w hw_in
    exact ⟨⟨w.place L, QL.Spot.place_lt pos room w⟩, hlive.seat⟩
  have hblank : ∀ y, Ψ y ≠ 0 → ∀ w ∉ Set.range (QL.Spot.seats L N top), y w = false := by
    intro y hy w hw
    refine QL.Circ.act_blank (fun hmem => hw (hwires w hmem)) (fun x hx => ?_) y hy
    by_contra hne
    exact hx (by simp [QL.Amp.ket, show x ≠ fun _ => false by rintro rfl; exact hne rfl])
  rw [QL.Amp.tsum_eq_sum_extend QL.Spot.seats_injective hblank]
  let eBV : BitVec N ≃ (Fin N → Bool) :=
    { toFun := fun x i => x[i]
      invFun := fun y => BitVec.ofFnLE y
      left_inv := fun x => BitVec.eq_of_getElem_eq fun i hi => by simp [BitVec.getElem_ofFnLE]
      right_inv := fun y => funext fun i => by simp [BitVec.getElem_ofFnLE] }
  refine (Fintype.sum_equiv eBV _ _ fun x => ?_).trans rfl
  refine congrArg₂ (· * ·) rfl (congrArg (g s) (funext fun q => ?_))
  by_cases hq : q < L
  · have hqN : q < N := by omega
    have hseat : QL.Spot.seats L N top ⟨q, hqN⟩ = (false, q) := QL.Spot.seat_of_lt hq
    have hext : Function.extend (QL.Spot.seats L N top) (eBV x) (fun _ => false) (false, q) = x[q]'hqN := by
      rw [← hseat, QL.Spot.seats_injective.extend_apply]
      rfl
    simp [hq, hext, BitVec.getLsbD_eq_getElem hqN]
  · simp [hq]

/-- `unitarySample` executes any `Stream.Lists` stream with exact Born-rule distribution `J.law`
whenever `T ≤ limit (R + 1) ((R + 1) * 3) (K + 1)`. -/
theorem acts_unitarySample {M R T K : ℕ} {m : Mem.Val M} {g : Heap} {J : QL.Stream}
    (fits : Stream.FitsLists (R + 1) T K J)
    (hTL : T ≤ limit (R + 1) ((R + 1) * 3) (K + 1))
    (h : Good m g) {c : Fin M → Crypto.Word} (hc : g.Pts c J.code) (room : g.top + 15 * (R + 1) + 3 ≤ M) :
    ∃ (ι : Type) (_ : Fintype ι) (amp : ι → ℂ)
      (w : ι → Ctx.Val [.vec (R + 1), .vec (R + 1), .vec ((R + 1) * 3)]),
      Comp.Acts 0 (Comp.close nofun (⟦Long.sample M (R + 1) T (K + 1) (unitaryCoreOf M R T K)⟧
        ((), (), (), (), c, m.top, m.A, m.B, fun _ => (1 : Crypto.Word), ())
        (spelt (R + 1) J.state, mask (R + 1) J.state.length, fun _ => (0 : Crypto.Word), ()))) (fun i => amp i • 1) w ∧
      ∀ f : List Bool → ℝ≥0∞, ∑' o, J.law o * f o = ∑ i, ENNReal.ofReal (‖amp i‖ ^ 2) * f (answerOf J.reports J.b (w i)) := by
  obtain ⟨hb, l, lists, hlen, htidy_l⟩ := fits
  obtain ⟨s_fin, hleads, hrests⟩ := lists.yields
  set orders := l ++ List.replicate (T - l.length) .idle
  have hall : QL.Stream.Leads J.b J.code J.state orders s_fin := hleads.trans (hrests.leads (T - l.length))
  have hlen_ord : orders.length = T := by simp [orders, hlen]
  have hgrows : QL.Stream.Grows J.b J.code T J.state (QL.Plot.ofList orders s_fin) := by
    have hg := hall.grows hrests
    rwa [hlen_ord] at hg
  have hreads_ord : ∀ o ∈ orders, o.reads = false := fun o ho => (hall.fits o ho).2
  have hfits_ord : ∀ o ∈ orders, o.Fits J.b := fun o ho => (hall.fits o ho).1
  have htidy_ord : QL.Order.Tidy ((K + 1) * ((R + 1) * 3)) orders 0 := by
    have hidle : ∀ k top, QL.Order.Tidy ((K + 1) * ((R + 1) * 3)) (List.replicate k .idle) top :=
      fun k => k.rec (fun _ => trivial) (fun _ ih _ => ⟨nofun, ih _⟩)
    exact QL.Order.tidy_append.2 ⟨htidy_l.mono (Nat.mul_le_mul (Nat.le_succ K) (Nat.mul_le_mul_right 3 hb)), hidle ..⟩
  have hplot_tidy : (QL.Plot.ofList orders s_fin).Tidy J.b ((K + 1) * ((R + 1) * 3)) 0 :=
    QL.Plot.tidy_ofList_iff.2 ⟨hfits_ord, htidy_ord⟩
  obtain ⟨hlow, hwide, hnear, hden⟩ :=
    den_sample_of_grows (Θ := noOracle) (n := R + 1) (K := K + 1) R.succ_pos K.succ_pos h hc room
      hb hgrows hplot_tidy
  set L_ring := limit (R + 1) ((R + 1) * 3) (K + 1)
  set N := (K + 1) * ((R + 1) * 3) + (K + 1) * ((R + 1) * 3)
  have hNpos : 0 < N := by positivity
  rw [den_sample] at hden
  set rLHS : Comp noOracle ((Fin (R + 1) → Crypto.Word) × (Fin (R + 1) → Crypto.Word)) :=
    (Long.rounds noOracle T (K + 1) m c R.succ_pos T
      (withSizes (K + 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0
        (spelt (R + 1) J.state, mask (R + 1) J.state.length, fun _ => (0 : Crypto.Word), ()))).map
          (fun w => (w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1))
  set rRHS : Comp noOracle ((Fin (R + 1) → Crypto.Word) × (Fin (R + 1) → Crypto.Word)) :=
    ((QL.Plot.ofList orders s_fin).play noOracle L_ring).map
      (fun s => (spelt (R + 1) s, mask (R + 1) s.length))
  have hden' : withQubits N (rLHS.bind fun a => (QL.measureAll noOracle (finalReads ((R + 1) * 3) (K + 1))).map
      fun l => (a.1, a.2, fun i : Fin ((R + 1) * 3) => bitW (l.getD i false), ())) =
    withQubits N (rRHS.bind fun a => (QL.measureAll noOracle (finalReads ((R + 1) * 3) (K + 1))).map
      fun l => (a.1, a.2, fun i : Fin ((R + 1) * 3) => bitW (l.getD i false), ())) := by
    simp only [rLHS, rRHS, ITree.bind_map]
    simp only [ITree.bind_map] at hden
    exact hden
  have htot_meas : ∀ qs, (QL.measureAll noOracle qs).Total := by
    intro qs; induction qs with
    | nil => exact ITree.All.done trivial
    | cons _ _ ih => exact ITree.All.ask ⟨false⟩ fun _ => ITree.all_map.2 ih
  have htot_rename : ∀ {α : Type} (ρ : ℕ → ℕ) {t : Comp noOracle α}, t.Total → (Comp.rename ρ t).Total := by
    intro α ρ t ht
    induction t with
    | done a => exact ITree.All.done trivial
    | ask e q k ih =>
      cases ht with
      | ask hne hk =>
        simp only [Comp.rename_ask]
        exact ITree.All.ask hne fun r => ih r (hk r)
  have htot_rLHS : rLHS.Total := by
    have hw : (Long.rounds noOracle T (K + 1) m c R.succ_pos T
        (withSizes (K + 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0
          (spelt (R + 1) J.state, mask (R + 1) J.state.length, fun _ => (0 : Crypto.Word), ()))).Total := by
      have htot_gen : ∀ (k : ℕ) (p q r j w), (Long.rounds noOracle T (K + 1) m c R.succ_pos k (withSizes (K + 1) p q r j w)).Total := by
        intro k
        induction k with
        | zero => intro _ _ _ _ _; exact ITree.All.done trivial
        | succ k ih =>
          intro p q r j w
          obtain ⟨p', q', r', k', ⟨st, mk, y, ⟨⟩⟩, found, aims⟩ := exists_locate (Θ := noOracle) (T := T) R.succ_pos K.succ_pos
            ((), (), (), (), (), c, m.top, m.A, m.B, fun _ => (1 : Crypto.Word), ()) p q r j w
          rw [Long.rounds, walkM, found, done_bind, den_obey]
          simp only [Comp.place, rename_map, ITree.bind_map]
          have hst : (struck noOracle k').Total := by
            unfold struck; split_ifs
            all_goals try exact ITree.All.ask ⟨()⟩ fun _ => ITree.All.done trivial
            all_goals try exact ITree.All.ask ⟨false⟩ fun _ => ITree.All.done trivial
            all_goals try exact ITree.All.ask ⟨false⟩ fun b => by cases b <;> first | exact ITree.All.done trivial | exact ITree.All.ask ⟨()⟩ fun _ => ITree.All.done trivial
            exact ITree.All.done trivial
          exact ITree.all_bind.2 ((htot_rename _ hst).mono fun _ _ _ => ih p' q' r' k' _)
      exact htot_gen T _ _ _ _ _
    exact ITree.all_map.2 hw
  have htot_rRHS : rRHS.Total :=
    ITree.all_map.2 (QL.Plot.scoped_play (Θ := noOracle) (by omega) hwide hnear).2
  have hbind_eq := withQubits_inj hNpos
    (ITree.all_bind.2 (htot_rLHS.mono fun _ _ _ => ITree.all_map.2 (htot_meas _)))
    (ITree.all_bind.2 (htot_rRHS.mono fun _ _ _ => ITree.all_map.2 (htot_meas _))) hden'
  have hr_eq : rLHS = rRHS := bind_measureAll_inj
    (fun a₁ a₂ l h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1) htot_rLHS htot_rRHS hbind_eq
  have herase := congrArg eraseMeas hr_eq
  simp only [rLHS, rRHS, eraseMeas_map, eraseMeas_plot_ofList hreads_ord] at herase
  rw [eraseMeas_rounds R.succ_pos K.succ_pos] at herase
  set t' := QL.Plot.ofList (orders.map stripFresh) s_fin
  have hden_u : ⟦Long.sample M (R + 1) T (K + 1) (unitaryCoreOf M R T K)⟧
      ((), (), (), (), c, m.top, m.A, m.B, fun _ => (1 : Crypto.Word), ())
      (spelt (R + 1) J.state, mask (R + 1) J.state.length, fun _ => (0 : Crypto.Word), ()) =
      withQubits N (((t'.play noOracle L_ring).map fun s => (spelt (R + 1) s, mask (R + 1) s.length,
          fun _ : Fin ((R + 1) * 3) => (0 : Crypto.Word), ())).bind fun a =>
        (QL.measureAll noOracle (finalReads ((R + 1) * 3) (K + 1))).map fun l =>
          (a.1, a.2.1, fun i : Fin ((R + 1) * 3) => bitW (l.getD i false), ())) := by
    rw [unitaryCoreOf, den_unitarySample R.succ_pos K.succ_pos]
    congr 1
    simpa only [ITree.bind_map] using congrArg (fun u => u.bind fun a =>
      (QL.measureAll noOracle (finalReads ((R + 1) * 3) (K + 1))).map fun l =>
        (a.1, a.2, fun i : Fin ((R + 1) * 3) => bitW (l.getD i false), ())) herase
  have htidy_t' : t'.Tidy (R + 1) L_ring T := by
    have hnear_ord := QL.Plot.tidy_ofList_iff.1 hnear
    refine QL.Plot.tidy_ofList_iff.2 ⟨fun o ho => ?_, ?_⟩
    · obtain ⟨o₀, ho₀, rfl⟩ := List.mem_map.1 ho
      exact order_fits_stripFresh (hnear_ord.1 o₀ ho₀)
    · exact order_tidy_stripFresh hnear_ord.2 (by omega) hTL
  have hwide' : 2 * L_ring ≤ 0 + N := by omega
  have hinside : ∀ q, q ∈ finalReads ((R + 1) * 3) (K + 1) ↔ q < 0 + N := by
    intro q; simpa only [Nat.zero_add] using mem_finalReads (m := (R + 1) * 3) (K := K) (q := q)
  have hrun := ((QL.Plot.acts_play (Θ := noOracle) (t := t') (F := nofun) (by omega) hwide' htidy_t').map
      fun s : List Bool => (spelt (R + 1) s, mask (R + 1) s.length, fun _ : Fin ((R + 1) * 3) => (0 : Crypto.Word), ())).bind
    (f := fun x => (Comp.close nofun (QL.measureAll noOracle (finalReads ((R + 1) * 3) (K + 1)))).map
      fun l => (x.1, x.2.1, fun i : Fin ((R + 1) * 3) => bitW (l.getD i false), ()))
    fun _ => (QL.acts_measureAll (N := 0 + N) hinside).map _
  refine ⟨Σ _ : t'.Way, BitVec (0 + N), inferInstance,
    fun i => QL.Obeyed.kraus L_ring (0 + N) (t'.moves i.1) i.2 0,
    fun i => (spelt (R + 1) (t'.last i.1), mask (R + 1) (t'.last i.1).length,
      fun j : Fin ((R + 1) * 3) => bitW ((finalReads ((R + 1) * 3) (K + 1)).map i.2.getLsbD |>.getD j false), ()),
    ?_, fun f => ?_⟩
  · rw [hden_u, close_withQubits, close_bind, close_map]
    simp only [close_map]
    refine hrun.withQubits (z := fun i => i.2.setWidth N) fun i => Matrix.ext fun x y => ?_
    have same : glue y (i.2.setWidth N) = i.2 := BitVec.eq_of_getLsbD_eq fun q lt => by simp [getLsbD_glue]; omega
    have blank : glue y 0#N = 0 := BitVec.eq_of_getLsbD_eq fun q lt => by simp [getLsbD_glue]
    rw [Matrix.mul_smul, Matrix.mul_one, mul_funMatrix_apply, Matrix.smul_apply, funMatrix_apply, same, blank]
    by_cases x = i.2 <;> simp [mul_apply, single_apply, eq_comm (a := i.2), *]
  · have hmean := plot_ofList_stripFresh_kraus (b := R + 1) (by omega) hwide' hreads_ord htidy_t'
      (fun s y => f (J.answer s fun w => y w.2))
    rw [Fintype.sum_sigma]
    have hsum_eq : (∑ w : t'.Way, ∑ x : BitVec (0 + N),
        ENNReal.ofReal (‖QL.Obeyed.kraus L_ring (0 + N) (t'.moves w) x 0‖ ^ 2) *
          f (answerOf J.reports J.b (spelt (R + 1) (t'.last w), mask (R + 1) (t'.last w).length,
            fun j : Fin ((R + 1) * 3) => bitW (((finalReads ((R + 1) * 3) (K + 1)).map x.getLsbD).getD j false), ()))) =
      t'.mean (fun s y => f (J.answer s fun w => decide (w.2 < L_ring) && y (false, w.2))) (.ket fun _ => false) := by
      rw [← hmean]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => congrArg _ (congrArg f ?_)
      rw [answerOf_eq hb (y := fun w => decide (w.2 < L_ring) && x.getLsbD w.2) _ _ _
        fun k hk => by
          have hget := getD_finalReads (m := (R + 1) * 3) (K := K + 1) (y := x.getLsbD) (by omega : 3 * k < (R + 1) * 3)
          simp only [show 3 * k < L_ring by omega, decide_true, Bool.true_and]
          exact hget]
    rw [hsum_eq]
    have hnr' : ∀ o ∈ orders.map stripFresh, o.reads = false := by
      intro o ho; obtain ⟨o₀, ho₀, rfl⟩ := List.mem_map.1 ho
      have hr := hreads_ord o₀ ho₀; cases o₀ <;> simp [stripFresh, QL.Order.reads] at hr ⊢
    rw [QL.Plot.mean_ofList hnr', stripFresh_gates, lists.law_eq, lists.yields.wf.tsum_read]
    have hord_gates : orders.flatMap QL.Order.gates = l.flatMap QL.Order.gates := by
      simp [orders, List.flatMap_append, List.flatMap_replicate, QL.Order.gates]
    rw [hord_gates]
    refine tsum_congr fun y => congrArg _ (congrArg f ?_)
    simp only [QL.Stream.answer, lists.silent, Bool.cond_false, QL.Stream.outs, List.map_map]
    refine List.map_congr_left fun k hk => ?_
    have hk' := List.mem_range.1 hk
    simp [show 3 * k < L_ring by omega]

/-- Service of purely unitary `Stream.Lists` circuits. -/
noncomputable abbrev serviceLists (B M W : ℕ) : Service Arity.empty QL.runSig :=
  sampling QL.runLaws QL.runAns (Stream.FitsLists B M W)

private theorem renderedBy_unitaryHost {L M R T K B : ℕ} (hB : B ≤ R)
    (hTL : T ≤ limit (R + 1) ((R + 1) * 3) (K + 1)) :
    (serviceLists B T K).RenderedBy (unitaryHost L M R T K) ((), (), (), (), ()) 0 (400 * R + 400) := by
  refine sampling_renderedBy
    (d := fun s => ⟦Long.hostWith M (R + 1) T (K + 1) (unitaryCoreOf M R T K)⟧ ((), (), (), (), s, ()))
    (fun w => ?_) (fun J s out m g h hs room _ y path => ?_) fun J s out m g fits h hs room => ?_
  · unpack w
    run_proc [unitaryCoreOf, unitaryHost, hostOf]
  all_goals obtain ⟨c, φ, code, den, stored⟩ := den_hostWith (S := unitaryCoreOf M R T K) h hs (by omega) out
  · obtain ⟨y, -, rfl⟩ := path_map.1 (den ▸ path :)
    obtain ⟨g', h', ext, answer⟩ := stored y
    exact ⟨_, g', (length_answerOf _).trans_le ((min_le_left ..).trans (QL.BinaryTree.un_ofUnary _).le),
      h', ext.mono (by omega), QL.enc_bits _ ▸ answer⟩
  · rw [den]
    simp only [QL.InterfaceCode.q, QL.Stream.raw, QL.BinaryTree.hd_cons, QL.BinaryTree.tl_cons,
      QL.BinaryTree.unbits_bits, un_bits, QL.BinaryTree.un_ofUnary, raised_enc] at stored code ⊢
    obtain ⟨ι, _, amp, w, sampled, law⟩ := acts_unitarySample (fits.mono (hB.trans R.le_succ) le_rfl le_rfl) hTL h code (by omega)
    refine ⟨ι, _, amp, fun i => φ (w i), fun i => answerOf J.reports J.b (w i), J.law, rfl, ?_, fun i => ?_,
      fun f => (law f).ge⟩
    · rw [Comp.close_map]
      exact (sampled.map φ :)
    · obtain ⟨g', h', ext, answer⟩ := stored (w i)
      exact ⟨g', h', ext.mono (by omega), QL.enc_bits _ ▸ answer⟩

/-- At `Packs (j + 2) (j + 1) j L` with `1 ≤ j`, the ring limit strictly exceeds `T = 2 ^ (j + 2)`. -/
private theorem two_pow_add_two_le_limit {j L : ℕ} (hj : 1 ≤ j) :
    2 ^ (j + 2) ≤ limit (2 ^ j + L + 1) ((2 ^ j + L + 1) * 3) (2 ^ (j + 1) + 1) := by
  unfold limit
  refine le_min ?_ ?_
  · have h1 : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    have h2 : 2 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right two_pos (show 1 ≤ j + 1 by omega)
    nlinarith [j.two_pow_pos]
  · have h1 : j + 1 ≤ 2 ^ j + L + 1 := by have := j.lt_two_pow_self; omega
    have h2 : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    have h3 : 2 ^ j ≤ 2 ^ (2 ^ j + L + 1) := Nat.pow_le_pow_right two_pos (by omega)
    nlinarith

/-- `unitaryDevice` obeys `serviceLists` at `Packs (j + 2) (j + 1) j L` (`1 ≤ j`). -/
theorem obeys_unitaryProgram (c : QL.BinaryTree) {j L : ℕ} (hj : 1 ≤ j) (h : Packs (j + 2) (j + 1) j L)
    (hc : 3 * textSize c + 5 ≤ 2 ^ j) {μ : ℕ → Crypto.Word} {l : List Crypto.Word}
    (hμ : ∀ i < L, μ i = l.getD i 0) :
    Obeys (serviceLists (2 ^ j) (2 ^ (j + 2)) (2 ^ (j + 1))) 0
      (6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1)) (mid.eval (packed (j + 2) (j + 1) j L)) (start L l)
      (c ⫶ .nil) (mute (ar := .empty) (unitaryNoting.den c (packed (j + 2) (j + 1) j L) μ)) := by
  obtain ⟨acts, cells, rounds, words⟩ := h.eval
  have hTL : (Machine.lead .var).eval (packed (j + 2) (j + 1) j L) ≤
      limit (mid.eval (packed (j + 2) (j + 1) j L) + 1)
        ((mid.eval (packed (j + 2) (j + 1) j L) + 1) * 3)
        (width.eval (packed (j + 2) (j + 1) j L) + 1) := by
    rw [acts, rounds, cells]
    exact two_pow_add_two_le_limit hj
  have hanc : (unitaryNoting.handler (packed (j + 2) (j + 1) j L)).ancillas ≤
      6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1) := by
    dsimp only [Device.handler, unitaryNoting, unitaryDevice, Device.noting, Device.besides]
    rw [Stmt.ancillas_mapNames, ancillas_unitaryHost, cells, rounds]
  have hobeys := Device.obeys_mute (D := unitaryDevice) (c := c) (μ := μ) (l := l)
    (renderedBy_unitaryHost (B := 2 ^ j) (by omega) hTL) hanc (by omega) (words.symm ▸ hμ)
  rwa [acts, cells, words] at hobeys

/-- **End-to-End Semantic + Resource Theorem for `longUnitary s`**:
Whenever `s.code` simulates `t input` via `Follows` and `t input` only asks `Stream.Lists` circuits
within `B ≤ 2 ^ j`, `longUnitary s` achieves:
1. `Carries` (exact same Born-rule output probabilities as `s.long`),
2. `Within` time `N`,
3. `QubitsWithin` exact `6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1)`,
4. `DepthWithin` strictly finite `2 ^ (j + 2)`! -/
theorem carries_unitary_of_follows (s : Machine.Source) {ps : List ℕ} {L c sz N E : ℕ}
    (hps : Informed ps (L + c + 2))
    (hL : s.level.eval (Par.params ps) = L)
    (hT : s.level.Below (Par.params ps) (L + c + 2))
    (hsz : s.level.size ≤ sz)
    (hN : timeCoef (textSize (hosted s.code)) s.a sz c * timeAt s.a L ≤ N)
    {t : List Crypto.Word → QL.Alg QL.runSig (List Bool)}
    (hfollows : ∀ input, Follows QL.runLaws.ans s.code input L E (roundsAt s.a L) (t input))
    (hasks : ∀ input, (t input).Asks QL.runLaws.ans
      (Stream.FitsLists
        (2 ^ ((2 ^ s.a.1 * (L + 2) ^ (s.a.2 + 1) + (3 * textSize (hosted s.code) + 5)).log2 + 1))
        (2 ^ ((2 ^ s.a.1 * (L + 2) ^ (s.a.2 + 1) + (3 * textSize (hosted s.code) + 5)).log2 + 1 + 2))
        (2 ^ ((2 ^ s.a.1 * (L + 2) ^ (s.a.2 + 1) + (3 * textSize (hosted s.code) + 5)).log2 + 1 + 1)))) :
    let j := (2 ^ s.a.1 * (L + 2) ^ (s.a.2 + 1) + (3 * textSize (hosted s.code) + 5)).log2 + 1
    ∀ input, QL.Long.Carries (longUnitary s) ps input L E N (6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1)) (t input) := by
  intro j input
  obtain ⟨hpacks, hrounds, hmakes⟩ := makes_par_packed unitaryNoting (hosted s.code) s.a s.level hps hL hT hsz hN
  obtain ⟨-, hwidth, hmid, -⟩ := hpacks.eval
  have hj : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le _)
  have hanc : (unitaryNoting.handler (packed (j + 2) (j + 1) j L)).ancillas =
      6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1) := by
    dsimp only [Device.handler, unitaryNoting, unitaryDevice, Device.noting, Device.besides]
    rw [Stmt.ancillas_mapNames, ancillas_unitaryHost, hwidth, hmid]
  have hsil := (hmakes input _ hanc.le).silence
  have hobeys := obeys_unitaryProgram (hosted s.code) hj hpacks (by dsimp only [j]; omega) (l := input) (μ := Prog.memOf input)
    fun _ _ => rfl
  have hplays := hsil.plays hobeys
  have hlawful : ∀ J a, QL.runLaws.ans J a → QL.runLaws.ans J a := fun _ _ h => h
  exact (hfollows input).carries QL.Stream.raw_injective hlawful (hasks input) (by rw [hmid]; omega) (by rw [hmid]; omega) hplays

end QL.MLKEMn256
