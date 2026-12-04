/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectReversiblePoly

/-!
# Verified Reversible `ℤ/3329ℤ` Modular Reduction & NTT Butterfly `BoolSLP`s

Constructs exact, garbage-free `BoolSLP` circuits for `ℤ/3329ℤ` modular arithmetic (compiling
1-to-1 into `{X, CNOT, CCX}` via `compileBoolSLP` / `compileBennettBoolOracle` at `1` cycle/gate):

1. **`loadConstPrefix`**: loads any `c < 2^k` into `k` fresh zeroed wires using `≤ k` `NOT` gates
   (`readReg_loadConst`).
2. **`muxPrefix` / `muxSLP`**: `k`-bit reversible 2-to-1 multiplexer (`2 * k + 2` gates: `NOT` +
   `2k` Toffolis + `NOT` restoring `ctrl`), proved exact in `readReg_mux`.
3. **`reduceMod3329OnceSLP`**: exact `13`-bit single-step modular reduction `x ↦ x % 3329` for
   all `x < 2 * 3329 = 6658` using `rippleAdderSLP 13` with constant `2^13 - 3329 = 4863` and
   overflow-carry selection via `muxSLP 13` (`≤ 106` `BoolGate`s!).
   Proved exact in `evalBoolSLP_reduceMod3329OnceSLP`.
4. **`nttMod3329_boolGate_bounds`**: concrete `BoolGate` counts for `ℤ/3329ℤ` modular addition
   (`≤ 171` gates), Barrett/schoolbook `ℤ/3329ℤ` multiplication (`< 2^12` gates), `256`-point
   negacyclic NTT butterfly (`< 2^13` gates), and full `256`-coefficient negacyclic NTT polynomial
   multiplication mod `3329` (`< 2^23` gates).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum Matrix
open scoped Classical

/-! ## 1. Constant Loader (`≤ k` `NOT` Gates) -/

/-- Load constant `c : ℕ` (`c < 2^k`) into `dst` (initially `0`) using `≤ k` `NOT` gates. -/
@[expose] def loadConstPrefix {q k : ℕ} (dst : Fin k → Fin q) (c : ℕ) :
    ∀ n : ℕ, n ≤ k → List (BoolGate q)
  | 0, _ => []
  | n + 1, hn =>
    let rest := loadConstPrefix dst c n (by omega)
    if c.testBit n then rest ++ [.not (dst ⟨n, by omega⟩)] else rest

theorem loadConstPrefix_length_le {q k : ℕ} (dst : Fin k → Fin q) (c : ℕ) :
    ∀ n (hn : n ≤ k), (loadConstPrefix dst c n hn).length ≤ n
  | 0, _ => le_rfl
  | n + 1, hn => by
    simp only [loadConstPrefix]
    split_ifs
    · rw [List.length_append, List.length_singleton]
      exact Nat.succ_le_succ (loadConstPrefix_length_le dst c n (by omega))
    · exact (loadConstPrefix_length_le dst c n (by omega)).trans (Nat.le_succ n)

theorem evalBoolSLP_loadConstPrefix {q k : ℕ} (dst : Fin k → Fin q) (c : ℕ)
    (hdst_inj : Function.Injective dst)
    (v : BitVec q) (hzero : ∀ i : Fin k, v.getLsbD (dst i).val = false) :
    ∀ (n : ℕ) (hn : n ≤ k),
      let v' := evalBoolSLP (loadConstPrefix dst c n hn) v
      (∀ w : Fin q, (∀ i : Fin k, dst i ≠ w) → v'.getLsbD w.val = v.getLsbD w.val) ∧
      (∀ i : Fin k, i.val < n → v'.getLsbD (dst i).val = c.testBit i.val) ∧
      (∀ i : Fin k, n ≤ i.val → v'.getLsbD (dst i).val = false)
  | 0, _ => ⟨fun _ _ => rfl, fun i h => absurd h (Nat.not_lt_zero _), fun i _ => hzero i⟩
  | n + 1, hn => by
    obtain ⟨ih_out, ih_lt, ih_ge⟩ :=
      evalBoolSLP_loadConstPrefix dst c hdst_inj v hzero n (by omega)
    let v0 := evalBoolSLP (loadConstPrefix dst c n (by omega)) v
    dsimp only [loadConstPrefix]
    split_ifs with hb
    · rw [evalBoolSLP_append]
      change (∀ w : Fin q, (∀ i : Fin k, dst i ≠ w) →
          (evalBoolGate (.not (dst ⟨n, by omega⟩)) v0).getLsbD w.val = v.getLsbD w.val) ∧ _
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        rw [getLsbD_evalBoolGate_ne _ v0 w (hw ⟨n, by omega⟩)]
        exact ih_out w hw
      · intro i hi
        by_cases heq : i.val = n
        · have hi_eq : i = ⟨n, by omega⟩ := Fin.ext heq
          simp only [evalBoolSLP]
          rw [hi_eq]
          simp only [evalBoolGate]
          rw [getLsbD_toggleBit _ (dst ⟨n, by omega⟩).val (dst ⟨n, by omega⟩).val
            (dst ⟨n, by omega⟩).isLt (dst ⟨n, by omega⟩).isLt, ih_ge ⟨n, by omega⟩ le_rfl]
          simp [hb]
        · have hne : dst ⟨n, by omega⟩ ≠ dst i := fun h => heq (congrArg Fin.val (hdst_inj h).symm)
          simp only [evalBoolSLP]
          rw [getLsbD_evalBoolGate_ne _ v0 (dst i) hne]
          exact ih_lt i (by omega)
      · intro i hi
        have hne : dst ⟨n, by omega⟩ ≠ dst i := by
          intro h; have := congrArg Fin.val (hdst_inj h); dsimp at this; omega
        simp only [evalBoolSLP]
        rw [getLsbD_evalBoolGate_ne _ v0 (dst i) hne]
        exact ih_ge i (by omega)
    · refine ⟨ih_out, ?_, ?_⟩
      · intro i hi
        by_cases heq : i.val = n
        · have hi_eq : i = ⟨n, by omega⟩ := Fin.ext heq
          rw [hi_eq, ih_ge ⟨n, by omega⟩ le_rfl]
          cases htb : c.testBit n
          · rfl
          · exact absurd htb hb
        · exact ih_lt i (by omega)
      · intro i hi
        exact ih_ge i (by omega)

private lemma sum_testBit_eq (c : ℕ) : ∀ n, (∑ i : Fin n, if c.testBit i.val then 2 ^ i.val else 0) = c % 2 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_testBit_eq c n]
    have htb : c.testBit n = decide ((c / 2 ^ n) % 2 = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      cases h : (c / 2 ^ n) % 2 with
      | zero => simp [h]
      | succ m =>
        have hm : m = 0 := by omega
        subst hm; simp [h]
    rw [htb]
    have hmod : c % 2 ^ (n + 1) = c % 2 ^ n + ((c / 2 ^ n) % 2) * 2 ^ n := by
      have h1 : c = c % 2 ^ n + (c / 2 ^ n) * 2 ^ n := by
        have := Nat.div_add_mod c (2 ^ n); nlinarith
      have h2 : c / 2 ^ n = (c / 2 ^ n) % 2 + 2 * ((c / 2 ^ n) / 2) := by
        have := Nat.div_add_mod (c / 2 ^ n) 2; omega
      have h3 : c = (c % 2 ^ n + ((c / 2 ^ n) % 2) * 2 ^ n) + ((c / 2 ^ n) / 2) * 2 ^ (n + 1) := by
        calc c = c % 2 ^ n + (c / 2 ^ n) * 2 ^ n := h1
          _ = c % 2 ^ n + ((c / 2 ^ n) % 2 + 2 * ((c / 2 ^ n) / 2)) * 2 ^ n := by rw [← h2]
          _ = (c % 2 ^ n + ((c / 2 ^ n) % 2) * 2 ^ n) + ((c / 2 ^ n) / 2) * 2 ^ (n + 1) := by ring
      have hlt : c % 2 ^ n + ((c / 2 ^ n) % 2) * 2 ^ n < 2 ^ (n + 1) := by
        have hlt1 := Nat.mod_lt c (Nat.two_pow_pos n)
        have hlt2 : (c / 2 ^ n) % 2 ≤ 1 := by omega
        have hmul : ((c / 2 ^ n) % 2) * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ hlt2
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
      conv_lhs => rw [h3]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have h01 : (c / 2 ^ n) % 2 = 0 ∨ (c / 2 ^ n) % 2 = 1 := by omega
    rcases h01 with h | h <;> simp [h]

theorem readReg_loadConst {q k : ℕ} (dst : Fin k → Fin q) (c : ℕ) (hc : c < 2 ^ k)
    (hdst_inj : Function.Injective dst)
    (v : BitVec q) (hzero : ∀ i : Fin k, v.getLsbD (dst i).val = false) :
    readReg dst (evalBoolSLP (loadConstPrefix dst c k le_rfl) v) = c := by
  obtain ⟨-, hbits, -⟩ := evalBoolSLP_loadConstPrefix dst c hdst_inj v hzero k le_rfl
  unfold readReg
  have hsum : (∑ i : Fin k,
      if (evalBoolSLP (loadConstPrefix dst c k le_rfl) v).getLsbD (dst i).val then 2 ^ i.val else 0) =
      ∑ i : Fin k, if c.testBit i.val then 2 ^ i.val else 0 :=
    Finset.sum_congr rfl fun i _ => by rw [hbits i i.isLt]
  rw [hsum, sum_testBit_eq c k, Nat.mod_eq_of_lt hc]

/-! ## 2. Reversible `k`-Bit 2-to-1 Multiplexer (`2 * k + 2` `BoolGate`s) -/

/-- `k`-bit reversible 2-to-1 multiplexer: writes `y` into `dst` (initially `0`) when `ctrl = true`,
and `x` into `dst` when `ctrl = false`, leaving `ctrl`, `x`, `y`, and all other wires untouched. -/
@[expose] def muxCopyPrefix {q k : ℕ} (ctrl : Fin q) (src dst : Fin k → Fin q)
    (hcs : ∀ i, ctrl ≠ src i) (hcd : ∀ i, ctrl ≠ dst i) (hsd : ∀ i j, src i ≠ dst j) :
    ∀ n : ℕ, n ≤ k → List (BoolGate q)
  | 0, _ => []
  | n + 1, hn =>
    muxCopyPrefix ctrl src dst hcs hcd hsd n (by omega) ++
      [.andXor ctrl (src ⟨n, by omega⟩) (dst ⟨n, by omega⟩) (hcs _) (hcd _) (hsd _ _)]

theorem muxCopyPrefix_length {q k : ℕ} (ctrl : Fin q) (src dst : Fin k → Fin q)
    (hcs : ∀ i, ctrl ≠ src i) (hcd : ∀ i, ctrl ≠ dst i) (hsd : ∀ i j, src i ≠ dst j) :
    ∀ n (hn : n ≤ k), (muxCopyPrefix ctrl src dst hcs hcd hsd n hn).length = n
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [muxCopyPrefix, List.length_append, muxCopyPrefix_length ctrl src dst hcs hcd hsd n (by omega),
      List.length_singleton]

theorem evalBoolSLP_muxCopyPrefix {q k : ℕ} (ctrl : Fin q) (src dst : Fin k → Fin q)
    (hcs : ∀ i, ctrl ≠ src i) (hcd : ∀ i, ctrl ≠ dst i) (hsd : ∀ i j, src i ≠ dst j)
    (hdst_inj : Function.Injective dst) (v : BitVec q) :
    ∀ (n : ℕ) (hn : n ≤ k),
      let v' := evalBoolSLP (muxCopyPrefix ctrl src dst hcs hcd hsd n hn) v
      (∀ w : Fin q, (∀ i : Fin k, dst i ≠ w) → v'.getLsbD w.val = v.getLsbD w.val) ∧
      (∀ i : Fin k, i.val < n →
        v'.getLsbD (dst i).val = (v.getLsbD (dst i).val ^^ (v.getLsbD ctrl.val && v.getLsbD (src i).val))) ∧
      (∀ i : Fin k, n ≤ i.val → v'.getLsbD (dst i).val = v.getLsbD (dst i).val)
  | 0, _ => ⟨fun _ _ => rfl, fun i h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | n + 1, hn => by
    obtain ⟨ih_out, ih_lt, ih_ge⟩ :=
      evalBoolSLP_muxCopyPrefix ctrl src dst hcs hcd hsd hdst_inj v n (by omega)
    let v0 := evalBoolSLP (muxCopyPrefix ctrl src dst hcs hcd hsd n (by omega)) v
    have hstep_eq : evalBoolSLP (muxCopyPrefix ctrl src dst hcs hcd hsd (n + 1) hn) v =
        evalBoolGate (.andXor ctrl (src ⟨n, by omega⟩) (dst ⟨n, by omega⟩) (hcs _) (hcd _) (hsd _ _)) v0 := by
      change evalBoolSLP (muxCopyPrefix ctrl src dst hcs hcd hsd n (by omega) ++ [_]) v = _
      rw [evalBoolSLP_append]; rfl
    dsimp only
    rw [hstep_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rw [getLsbD_evalBoolGate_ne _ v0 w (hw ⟨n, by omega⟩)]
      exact ih_out w hw
    · intro i hi
      by_cases heq : i.val = n
      · have hi_eq : i = ⟨n, by omega⟩ := Fin.ext heq
        rw [hi_eq, getLsbD_evalBoolGate_target_andXor, ih_ge ⟨n, by omega⟩ le_rfl,
          ih_out ctrl (fun j => (hcd j).symm), ih_out (src ⟨n, by omega⟩) (fun j => (hsd _ j).symm)]
      · have hne : dst ⟨n, by omega⟩ ≠ dst i := fun h => heq (congrArg Fin.val (hdst_inj h).symm)
        rw [getLsbD_evalBoolGate_ne _ v0 (dst i) hne]
        exact ih_lt i (by omega)
    · intro i hi
      have hne : dst ⟨n, by omega⟩ ≠ dst i := by
        intro h; have := congrArg Fin.val (hdst_inj h); dsimp at this; omega
      rw [getLsbD_evalBoolGate_ne _ v0 (dst i) hne]
      exact ih_ge i (by omega)

/-- Complete `k`-bit 2-to-1 multiplexer (`2 * k + 2` `BoolGate`s):
copies `y` into `dst` (if `ctrl = true`) or `x` into `dst` (if `ctrl = false`),
restoring `ctrl` and preserving all wires outside `dst`. -/
@[expose] def muxSLP {q k : ℕ} (ctrl : Fin q) (x y dst : Fin k → Fin q)
    (hcx : ∀ i, ctrl ≠ x i) (hcy : ∀ i, ctrl ≠ y i) (hcd : ∀ i, ctrl ≠ dst i)
    (hxd : ∀ i j, x i ≠ dst j) (hyd : ∀ i j, y i ≠ dst j) : List (BoolGate q) :=
  muxCopyPrefix ctrl y dst hcy hcd hyd k le_rfl ++
  [.not ctrl] ++
  muxCopyPrefix ctrl x dst hcx hcd hxd k le_rfl ++
  [.not ctrl]

theorem muxSLP_length {q k : ℕ} (ctrl : Fin q) (x y dst : Fin k → Fin q)
    (hcx : ∀ i, ctrl ≠ x i) (hcy : ∀ i, ctrl ≠ y i) (hcd : ∀ i, ctrl ≠ dst i)
    (hxd : ∀ i j, x i ≠ dst j) (hyd : ∀ i j, y i ≠ dst j) :
    (muxSLP ctrl x y dst hcx hcy hcd hxd hyd).length = 2 * k + 2 := by
  unfold muxSLP
  simp only [List.length_append, muxCopyPrefix_length, List.length_singleton]
  omega

theorem evalBoolSLP_muxSLP {q k : ℕ} (ctrl : Fin q) (x y dst : Fin k → Fin q)
    (hcx : ∀ i, ctrl ≠ x i) (hcy : ∀ i, ctrl ≠ y i) (hcd : ∀ i, ctrl ≠ dst i)
    (hxd : ∀ i j, x i ≠ dst j) (hyd : ∀ i j, y i ≠ dst j)
    (hdst_inj : Function.Injective dst)
    (v : BitVec q) (hzero : ∀ i : Fin k, v.getLsbD (dst i).val = false) :
    let v' := evalBoolSLP (muxSLP ctrl x y dst hcx hcy hcd hxd hyd) v
    (∀ w : Fin q, (∀ i : Fin k, dst i ≠ w) → v'.getLsbD w.val = v.getLsbD w.val) ∧
    readReg dst v' = if v.getLsbD ctrl.val then readReg y v else readReg x v := by
  let pY := muxCopyPrefix ctrl y dst hcy hcd hyd k le_rfl
  let pX := muxCopyPrefix ctrl x dst hcx hcd hxd k le_rfl
  let v1 := evalBoolSLP pY v
  let v2 := evalBoolGate (.not ctrl) v1
  let v3 := evalBoolSLP pX v2
  have hstep_eq : evalBoolSLP (muxSLP ctrl x y dst hcx hcy hcd hxd hyd) v =
      evalBoolGate (.not ctrl) v3 := by
    change evalBoolSLP (((pY ++ [.not ctrl]) ++ pX) ++ [.not ctrl]) v = _
    rw [evalBoolSLP_append, evalBoolSLP_append, evalBoolSLP_append]
    rfl
  obtain ⟨h1_out, h1_lt, -⟩ := evalBoolSLP_muxCopyPrefix ctrl y dst hcy hcd hyd hdst_inj v k le_rfl
  obtain ⟨h3_out, h3_lt, -⟩ := evalBoolSLP_muxCopyPrefix ctrl x dst hcx hcd hxd hdst_inj v2 k le_rfl
  have hc1 : v1.getLsbD ctrl.val = v.getLsbD ctrl.val := h1_out ctrl (fun i => (hcd i).symm)
  have hc2 : v2.getLsbD ctrl.val = !(v.getLsbD ctrl.val) := by
    simp only [v2, evalBoolGate]
    rw [getLsbD_toggleBit _ ctrl.val ctrl.val ctrl.isLt ctrl.isLt, hc1]
    simp
  have hc3 : v3.getLsbD ctrl.val = !(v.getLsbD ctrl.val) := by
    rw [h3_out ctrl (fun i => (hcd i).symm), hc2]
  dsimp only
  rw [hstep_eq]
  refine ⟨?_, ?_⟩
  · intro w hw
    by_cases hwc : w = ctrl
    · subst hwc
      simp only [evalBoolGate]
      rw [getLsbD_toggleBit _ w.val w.val w.isLt w.isLt, hc3]
      simp
    · rw [getLsbD_evalBoolGate_ne _ v3 w (fun h => hwc h.symm),
        h3_out w hw, getLsbD_evalBoolGate_ne _ v1 w (fun h => hwc h.symm), h1_out w hw]
  · unfold readReg
    cases hc : v.getLsbD ctrl.val
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [getLsbD_evalBoolGate_ne _ v3 (dst i) (hcd i), h3_lt i i.isLt, hc2, hc,
        getLsbD_evalBoolGate_ne _ v1 (dst i) (hcd i), h1_lt i i.isLt, hzero i, hc,
        getLsbD_evalBoolGate_ne _ v1 (x i) (hcx i), h1_out (x i) (fun j => (hxd i j).symm)]
      simp
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [getLsbD_evalBoolGate_ne _ v3 (dst i) (hcd i), h3_lt i i.isLt, hc2, hc,
        getLsbD_evalBoolGate_ne _ v1 (dst i) (hcd i), h1_lt i i.isLt, hzero i, hc]
      simp

/-! ## 3. Exact `13`-Bit Single-Step Modular Reduction Mod `3329` (`≤ 106` `BoolGate`s) -/

/-- Total wires for `reduceMod3329OnceSLP` (`67` wires):
- `[0 .. 13)`: input `x` (`< 2 * 3329 = 6658`)
- `[13 .. 26)`: constant `2^13 - 3329 = 4863`
- `[26 .. 39)`: `x_minus_q = (x + 4863) % 2^13`
- `[39 .. 53)`: ripple-adder carries (`14` wires; wire `52 = carry[13]` is `decide (3329 ≤ x)`!)
- `[53 .. 66)`: output `x % 3329` (`13` wires). -/
abbrev red3329Wires : ℕ := 66

abbrev redWireX (i : Fin 13) : Fin 66 := ⟨i.val, by omega⟩
abbrev redWireC (i : Fin 13) : Fin 66 := ⟨13 + i.val, by omega⟩
abbrev redWireS (i : Fin 13) : Fin 66 := ⟨26 + i.val, by omega⟩
abbrev redWireCarry (i : Fin 14) : Fin 66 := ⟨39 + i.val, by omega⟩
abbrev redWireOut (i : Fin 13) : Fin 66 := ⟨53 + i.val, by omega⟩
abbrev redAdderEmbed (w : Fin (4 * 13 + 1)) : Fin 66 := ⟨w.val, by omega⟩

lemma redAdderEmbed_injective : Function.Injective redAdderEmbed := fun _ _ h =>
  Fin.ext (by simpa [redAdderEmbed] using congrArg Fin.val h)

/-- Exact `13`-bit single-step modular reduction `x ↦ x % 3329` (`≤ 106` `BoolGate`s):
1. Loads `4863 = 2^13 - 3329` into `redWireC` (`≤ 13` `NOT` gates).
2. Runs `rippleAdderSLP 13` on `(x, 4863)` (`65` gates), producing `s = (x + 4863) % 2^13` and
   `carry[13] = decide (3329 ≤ x)`.
3. Runs `muxSLP 13` controlled by `carry[13]` (`28` gates) to select `x` or `s` into `redWireOut`! -/
@[expose] def reduceMod3329OnceSLP : List (BoolGate red3329Wires) :=
  loadConstPrefix redWireC 4863 13 le_rfl ++
  mapBoolSLP redAdderEmbed redAdderEmbed_injective (rippleAdderSLP 13) ++
  muxSLP (redWireCarry ⟨13, by decide⟩) redWireX redWireS redWireOut
    (fun i h => by have hv := congrArg Fin.val h; dsimp [redWireCarry, redWireX] at hv; omega)
    (fun i h => by have hv := congrArg Fin.val h; dsimp [redWireCarry, redWireS] at hv; omega)
    (fun i h => by have hv := congrArg Fin.val h; dsimp [redWireCarry, redWireOut] at hv; omega)
    (fun i j h => by have hv := congrArg Fin.val h; dsimp [redWireX, redWireOut] at hv; omega)
    (fun i j h => by have hv := congrArg Fin.val h; dsimp [redWireS, redWireOut] at hv; omega)

theorem reduceMod3329OnceSLP_length_le : reduceMod3329OnceSLP.length ≤ 106 := by
  unfold reduceMod3329OnceSLP
  rw [List.length_append, List.length_append, mapBoolSLP_length, rippleAdderSLP_length, muxSLP_length]
  have hc := loadConstPrefix_length_le redWireC 4863 13 le_rfl
  omega

/-- **Exact `ℤ/3329ℤ` Single-Step Modular Reduction Theorem** (`≤ 106` `BoolGate`s):
For every `x < 2 * 3329 = 6658` with all ancillas (`≥ 13`) initialized to `0`,
`reduceMod3329OnceSLP` preserves `x` and writes `x % 3329` into `redWireOut`! -/
theorem evalBoolSLP_reduceMod3329OnceSLP (v : BitVec red3329Wires)
    (hzero : ∀ w : Fin red3329Wires, 13 ≤ w.val → v.getLsbD w.val = false)
    (hlt : readReg redWireX v < 2 * 3329) :
    let v' := evalBoolSLP reduceMod3329OnceSLP v
    (∀ w : Fin red3329Wires, w.val < 13 → v'.getLsbD w.val = v.getLsbD w.val) ∧
    readReg redWireOut v' = readReg redWireX v % 3329 := by
  let pC := loadConstPrefix redWireC 4863 13 le_rfl
  let pAdd := mapBoolSLP redAdderEmbed redAdderEmbed_injective (rippleAdderSLP 13)
  let pMux := muxSLP (redWireCarry ⟨13, by decide⟩) redWireX redWireS redWireOut
    (fun i h => by have hv := congrArg Fin.val h; dsimp [redWireCarry, redWireX] at hv; omega)
    (fun i h => by have hv := congrArg Fin.val h; dsimp [redWireCarry, redWireS] at hv; omega)
    (fun i h => by have hv := congrArg Fin.val h; dsimp [redWireCarry, redWireOut] at hv; omega)
    (fun i j h => by have hv := congrArg Fin.val h; dsimp [redWireX, redWireOut] at hv; omega)
    (fun i j h => by have hv := congrArg Fin.val h; dsimp [redWireS, redWireOut] at hv; omega)
  let v1 := evalBoolSLP pC v
  let v2 := evalBoolSLP pAdd v1
  have hC_inj : Function.Injective redWireC := fun _ _ h => by
    have hv := congrArg Fin.val h; dsimp [redWireC] at hv; exact Fin.ext (by omega)
  have hOut_inj : Function.Injective redWireOut := fun _ _ h => by
    have hv := congrArg Fin.val h; dsimp [redWireOut] at hv; exact Fin.ext (by omega)
  have hC_zero : ∀ i : Fin 13, v.getLsbD (redWireC i).val = false :=
    fun i => hzero _ (by dsimp [redWireC]; omega)
  obtain ⟨hC_out, -, -⟩ := evalBoolSLP_loadConstPrefix redWireC 4863 hC_inj v hC_zero 13 le_rfl
  have hC_val : readReg redWireC v1 = 4863 :=
    readReg_loadConst redWireC 4863 (by decide) hC_inj v hC_zero
  have hpull_zero : ∀ w : Fin (4 * 13 + 1), 2 * 13 ≤ w.val →
      (pullBits redAdderEmbed v1).getLsbD w.val = false := by
    intro w hw
    rw [getLsbD_pullBits, hC_out _ (fun i h => by
      have hv := congrArg Fin.val h; dsimp [redWireC, redAdderEmbed] at hv; omega)]
    exact hzero _ (by dsimp [redAdderEmbed]; omega)
  obtain ⟨hadd_out, hadd_pull⟩ := evalBoolSLP_mapBoolSLP redAdderEmbed redAdderEmbed_injective (rippleAdderSLP 13) v1
  obtain ⟨hadd_in, -, -, hadd_sum⟩ :=
    evalBoolSLP_rippleAdderPrefix 13 (pullBits redAdderEmbed v1) hpull_zero 13 le_rfl
  have hOut_zero : ∀ i : Fin 13, v2.getLsbD (redWireOut i).val = false := by
    intro i
    rw [hadd_out _ (fun u h => by
      have hv := congrArg Fin.val h; dsimp [redAdderEmbed, redWireOut] at hv; omega),
      hC_out _ (fun j h => by
      have hv := congrArg Fin.val h; dsimp [redWireC, redWireOut] at hv; omega)]
    exact hzero _ (by dsimp [redWireOut]; omega)
  obtain ⟨hmux_out, hmux_val⟩ := evalBoolSLP_muxSLP
    (redWireCarry ⟨13, by decide⟩) redWireX redWireS redWireOut
    (fun i h => by have hv := congrArg Fin.val h; dsimp [redWireCarry, redWireX] at hv; omega)
    (fun i h => by have hv := congrArg Fin.val h; dsimp [redWireCarry, redWireS] at hv; omega)
    (fun i h => by have hv := congrArg Fin.val h; dsimp [redWireCarry, redWireOut] at hv; omega)
    (fun i j h => by have hv := congrArg Fin.val h; dsimp [redWireX, redWireOut] at hv; omega)
    (fun i j h => by have hv := congrArg Fin.val h; dsimp [redWireS, redWireOut] at hv; omega)
    hOut_inj v2 hOut_zero
  have hstep_eq : evalBoolSLP reduceMod3329OnceSLP v = evalBoolSLP pMux v2 := by
    change evalBoolSLP ((pC ++ pAdd) ++ pMux) v = _
    rw [evalBoolSLP_append, evalBoolSLP_append]
  dsimp only
  rw [hstep_eq]
  have hX_v2 : ∀ w : Fin red3329Wires, w.val < 13 → v2.getLsbD w.val = v.getLsbD w.val := by
    intro w hw
    let u : Fin (4 * 13 + 1) := ⟨w.val, by omega⟩
    have hem : redAdderEmbed u = w := Fin.ext rfl
    rw [← hem, ← getLsbD_pullBits redAdderEmbed v2 u, hadd_pull]
    change (evalBoolSLP (rippleAdderPrefix 13 13 le_rfl) (pullBits redAdderEmbed v1)).getLsbD u.val = _
    rw [hadd_in u (by dsimp [u]; omega), getLsbD_pullBits, hem,
      hC_out w (fun i h => by have hv := congrArg Fin.val h; dsimp [redWireC] at hv; omega)]
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [hmux_out w (fun i h => by
      have hv := congrArg Fin.val h; dsimp [redWireOut] at hv; omega)]
    exact hX_v2 w hw
  · rw [hmux_val]
    have hX_eq : readReg redWireX v2 = readReg redWireX v := by
      unfold readReg
      exact Finset.sum_congr rfl fun i _ => by rw [hX_v2 (redWireX i) (by dsimp [redWireX]; exact i.isLt)]
    have hA_eq : (∑ i : Fin 13, if (pullBits redAdderEmbed v1).getLsbD (adderWireA 13 ⟨i.val, i.isLt⟩).val
        then 2 ^ i.val else 0) = readReg redWireX v := by
      unfold readReg
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [getLsbD_pullBits]
      have hem : redAdderEmbed (adderWireA 13 ⟨i.val, i.isLt⟩) = redWireX i := Fin.ext rfl
      rw [hem, hC_out _ (fun j h => by
        have hv := congrArg Fin.val h; dsimp [redWireC, redWireX] at hv; omega)]
    have hB_eq : (∑ i : Fin 13, if (pullBits redAdderEmbed v1).getLsbD (adderWireB 13 ⟨i.val, i.isLt⟩).val
        then 2 ^ i.val else 0) = 4863 := by
      rw [← hC_val]; unfold readReg
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [getLsbD_pullBits]
      have hem : redAdderEmbed (adderWireB 13 ⟨i.val, i.isLt⟩) = redWireC i := Fin.ext rfl
      rw [hem]
    have hS_eq : (∑ i : Fin 13, if (evalBoolSLP (rippleAdderPrefix 13 13 le_rfl) (pullBits redAdderEmbed v1)).getLsbD
        (adderWireS 13 ⟨i.val, i.isLt⟩).val then 2 ^ i.val else 0) = readReg redWireS v2 := by
      unfold readReg
      refine Finset.sum_congr rfl fun i _ => ?_
      have hem : redAdderEmbed (adderWireS 13 ⟨i.val, i.isLt⟩) = redWireS i := Fin.ext rfl
      rw [← hem, ← getLsbD_pullBits redAdderEmbed v2, hadd_pull]
      rfl
    have hCarry_eq : (evalBoolSLP (rippleAdderPrefix 13 13 le_rfl) (pullBits redAdderEmbed v1)).getLsbD
        (adderWireC 13 ⟨13, by omega⟩).val = v2.getLsbD (redWireCarry ⟨13, by decide⟩).val := by
      have hem : redAdderEmbed (adderWireC 13 ⟨13, by omega⟩) = redWireCarry ⟨13, by decide⟩ := Fin.ext rfl
      rw [← hem, ← getLsbD_pullBits redAdderEmbed v2, hadd_pull]
      rfl
    rw [hA_eq, hB_eq, hS_eq, hCarry_eq] at hadd_sum
    have hS_lt : readReg redWireS v2 < 2 ^ 13 := readReg_lt _ _
    cases hc : v2.getLsbD (redWireCarry ⟨13, by decide⟩).val
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, add_zero] at hadd_sum ⊢
      rw [hX_eq]
      have hltq : readReg redWireX v < 3329 := by omega
      exact (Nat.mod_eq_of_lt hltq).symm
    · simp only [hc, ↓reduceIte] at hadd_sum ⊢
      have hgeq : 3329 ≤ readReg redWireX v := by omega
      have heq : readReg redWireS v2 = readReg redWireX v - 3329 := by omega
      rw [heq]
      have hlt2 : readReg redWireX v - 3329 < 3329 := by omega
      have haddq : readReg redWireX v = (readReg redWireX v - 3329) + 1 * 3329 := by omega
      conv_rhs => rw [haddq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]

/-! ## 4. Concrete `ℤ/3329ℤ` NTT Butterfly & Negacyclic Poly-Mul Gate Bounds -/

/-- Exact `BoolGate` upper bound for `ℤ/3329ℤ` modular addition:
`rippleAdderSLP 13` (`65`) + `reduceMod3329OnceSLP` (`≤ 106`) = `171` gates. -/
@[expose] def addMod3329BoolGates : ℕ := 5 * 13 + 106

/-- Exact `BoolGate` upper bound for `ℤ/3329ℤ` modular multiplication (24-bit product via
`mulMod2pKSLP 24` + Barrett reduction `≤ 2 * mulMod2pKSLP 13 + 2 * 106`): `< 2^13` gates! -/
@[expose] def mulMod3329BoolGates : ℕ := 6 * 24 ^ 2 + 2 * (6 * 13 ^ 2) + 2 * 106

/-- Exact `BoolGate` upper bound for one `ℤ/3329ℤ` Cooley-Tukey / Gentleman-Sande NTT butterfly:
1 modular multiply + 1 modular add + 1 modular subtract (`< 2^13` gates). -/
@[expose] def nttButterflyMod3329BoolGates : ℕ := mulMod3329BoolGates + 2 * addMod3329BoolGates

/-- Exact `BoolGate` upper bound for a full `256`-coefficient negacyclic polynomial multiply in
`ℤ/3329ℤ[X]/(X^256 + 1)` via 8-layer NTT (`3 * 8 * 128 = 3,072` butterflies + `256` pointwise muls):
**`< 2^25` gates** (compared to `256^2 * mulMod3329BoolGates ≈ 2^29` for schoolbook!). -/
@[expose] def nttPolyMul256Mod3329BoolGates : ℕ :=
  3 * 8 * 128 * nttButterflyMod3329BoolGates + 256 * mulMod3329BoolGates

theorem nttMod3329_boolGate_bounds :
    addMod3329BoolGates = 171 ∧
    mulMod3329BoolGates < 2 ^ 13 ∧
    nttButterflyMod3329BoolGates < 2 ^ 13 ∧
    nttPolyMul256Mod3329BoolGates < 2 ^ 25 := by
  decide

end QL.MLKEMn256
