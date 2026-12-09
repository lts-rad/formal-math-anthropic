/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.QuantumBacktrack.RepMitMHeapProcs

/-!
# Passes 2b & 2c: Cached Flat-Cursor Procedures (`flatCursorLeftProc` & `flatCursorRightProc`)

Implements and verifies both `paramCap2 = 2^447 = 2^55 * (2^56)^7`-tick flat-cursor passes
over `(L1_b, tbl2)` using a cached cursor state `(iv, v2, e2, wt, j, jOff, blen)`:

- On emit ticks (`j < blen`), the cursor ONLY loads `v1 = heap[jOff]`, increments `(j, jOff)`,
  forms `cand = addEntry v1 v2`, computes the Level-3 root bucket `b3`, and either inserts into
  Region 5 (`tbl3`) (Left) or probes up to `8` entries of `tbl3[b3]` with `checkCandPrecompProc`
  (Right).
- On bucket-exhaustion ticks (`j ≥ blen`), the shared `cursorAdvanceProc` steps `(e2, wt)` via
  `nextLeafProc 32 12`, advances `iv` + reloads `v2` from `L1_b` on leaf wraparound, and calls
  `cursorLoadBucketProc` (`evalH2Proc + subMod3329Proc 32 + addrTbl2Proc + heapLoad 2`).

Because `heapWork (.ite ...)` takes `max(then, else)`:
- `flatCursorLeftStepProc` costs `≤ 296,000` copies + `≤ 1,310,000` ops (`≤ 110.34M` steps/tick),
- `flatCursorRightStepProc` costs `≤ 695,000` copies + `≤ 5,370,000` ops (`≤ 327.90M` steps/tick),
- Combined `Left + Right ≤ 438.24M` steps/tick `< 536.87M = 2^29`, keeping the entire `2^24`
  invocations (`2^471` ticks) strictly below `2^500` steps!
-/

public section

namespace QL.MLKEMn256.QuantumBacktrack

open scoped BigOperators
open Crypto Crypto.Lang Crypto.Asm Crypto.Comp Crypto.Quantum QL.Minimal QL.Minimal.MLKEMLike
  QL.P01 QL.MLWE QL.KEM Matrix

private lemma itree_bind_done_of_eq {E : ITree.Sig} {α β : Type}
    {t : ITree E α} {a : α} (ht : t = .done a) {k : α → ITree E β} :
    t.bind k = k a := by
  rw [ht]; rfl

private lemma itree_map_done_of_eq {E : ITree.Sig} {α β : Type}
    {t : ITree E α} {a : α} (ht : t = .done a) {f : α → β} :
    t.map f = .done (f a) := by
  rw [ht]; rfl

private lemma forM_congr_eq {E : ITree.Sig} {n : ℕ} {α : Type}
    {f g : Fin n → α → ITree E α} {x y : α} {r : ITree E α}
    (hfg : ∀ i a, f i a = g i a) (hxy : x = y) (hg : forM g y = r) :
    forM f x = r := by
  subst hxy
  rw [show f = g from funext fun i => funext fun a => hfg i a]
  exact hg

private lemma itree_map_id_of_eq {E : ITree.Sig} {α : Type} {f : α → α} (hf : ∀ x, f x = x)
    (t : ITree E α) : ITree.map f t = t := by
  rw [show f = id from funext hf, ITree.map_id]

private lemma forM_nest4_56_inv {α : Type} (N : ℕ) (hN : N = 2 ^ 224)
    (bodyStep : α → Comp Arity.empty.withCoin.qsig α) (Inv : ℕ → α → Prop)
    (hstep : ∀ k < N, ∀ x, Inv k x → ∃ x', bodyStep x = .done x' ∧ Inv (k + 1) x')
    {x0 : α} (h0 : Inv 0 x0) :
    ∃ x', forM (fun (_ : Fin (2 ^ 56)) (x1 : α) =>
      forM (fun (_ : Fin (2 ^ 56)) (x2 : α) =>
        forM (fun (_ : Fin (2 ^ 56)) (x3 : α) =>
          forM (fun (_ : Fin (2 ^ 56)) x4 => bodyStep x4) x3) x2) x1) x0 = .done x' ∧
      Inv N x' := by
  subst hN
  have hL1 : ∀ base, base + 2 ^ 56 ≤ 2 ^ 224 → ∀ x : α, Inv base x →
      ∃ x', forM (fun (_ : Fin (2 ^ 56)) y => bodyStep y) x = .done x' ∧ Inv (base + 2 ^ 56) x' :=
    fun base hb x hx => forM_inv bodyStep (fun k y => Inv (base + k) y)
      (fun k hk y hy => by obtain ⟨y', h1, h2⟩ := hstep (base + k) (by omega) y hy; exact ⟨y', h1, by rwa [Nat.add_assoc] at h2⟩)
      (by simpa using hx)
  have hL2 : ∀ base, base + 2 ^ 112 ≤ 2 ^ 224 → ∀ x : α, Inv base x →
      ∃ x', forM (fun (_ : Fin (2 ^ 56)) (x1 : α) =>
        forM (fun (_ : Fin (2 ^ 56)) x2 => bodyStep x2) x1) x = .done x' ∧ Inv (base + 2 ^ 112) x' := by
    intro base hb x hx
    have hp : (2 ^ 56 : ℕ) * 2 ^ 56 = 2 ^ 112 := by rw [← pow_add]
    have h := forM_nest_step (A := 2 ^ 56) (B := 2 ^ 56) (M := 2 ^ 224) _ Inv hL1 base (by rw [hp]; exact hb) hx
    rw [hp] at h; exact h
  have hL3 : ∀ base, base + 2 ^ 168 ≤ 2 ^ 224 → ∀ x : α, Inv base x →
      ∃ x', forM (fun (_ : Fin (2 ^ 56)) (x1 : α) =>
        forM (fun (_ : Fin (2 ^ 56)) (x2 : α) =>
          forM (fun (_ : Fin (2 ^ 56)) x3 => bodyStep x3) x2) x1) x = .done x' ∧ Inv (base + 2 ^ 168) x' := by
    intro base hb x hx
    have hp : (2 ^ 56 : ℕ) * 2 ^ 112 = 2 ^ 168 := by rw [← pow_add]
    have h := forM_nest_step (A := 2 ^ 56) (B := 2 ^ 112) (M := 2 ^ 224) _ Inv hL2 base (by rw [hp]; exact hb) hx
    rw [hp] at h; exact h
  have hp : (2 ^ 56 : ℕ) * 2 ^ 168 = 2 ^ 224 := by rw [← pow_add]
  have h := forM_nest_step (A := 2 ^ 56) (B := 2 ^ 168) (M := 2 ^ 224) _ Inv hL3 0 (by rw [hp]; omega) h0
  simpa only [Nat.zero_add, hp] using h

private lemma forM_nest4_55_56_inv {α : Type} (N : ℕ) (hN : N = 2 ^ 223)
    (bodyStep : α → Comp Arity.empty.withCoin.qsig α) (Inv : ℕ → α → Prop)
    (hstep : ∀ k < N, ∀ x, Inv k x → ∃ x', bodyStep x = .done x' ∧ Inv (k + 1) x')
    {x0 : α} (h0 : Inv 0 x0) :
    ∃ x', forM (fun (_ : Fin (2 ^ 55)) (x1 : α) =>
      forM (fun (_ : Fin (2 ^ 56)) (x2 : α) =>
        forM (fun (_ : Fin (2 ^ 56)) (x3 : α) =>
          forM (fun (_ : Fin (2 ^ 56)) x4 => bodyStep x4) x3) x2) x1) x0 = .done x' ∧
      Inv N x' := by
  subst hN
  have hL1 : ∀ base, base + 2 ^ 56 ≤ 2 ^ 223 → ∀ x : α, Inv base x →
      ∃ x', forM (fun (_ : Fin (2 ^ 56)) y => bodyStep y) x = .done x' ∧ Inv (base + 2 ^ 56) x' :=
    fun base hb x hx => forM_inv bodyStep (fun k y => Inv (base + k) y)
      (fun k hk y hy => by obtain ⟨y', h1, h2⟩ := hstep (base + k) (by omega) y hy; exact ⟨y', h1, by rwa [Nat.add_assoc] at h2⟩)
      (by simpa using hx)
  have hL2 : ∀ base, base + 2 ^ 112 ≤ 2 ^ 223 → ∀ x : α, Inv base x →
      ∃ x', forM (fun (_ : Fin (2 ^ 56)) (x1 : α) =>
        forM (fun (_ : Fin (2 ^ 56)) x2 => bodyStep x2) x1) x = .done x' ∧ Inv (base + 2 ^ 112) x' := by
    intro base hb x hx
    have hp : (2 ^ 56 : ℕ) * 2 ^ 56 = 2 ^ 112 := by rw [← pow_add]
    have h := forM_nest_step (A := 2 ^ 56) (B := 2 ^ 56) (M := 2 ^ 223) _ Inv hL1 base (by rw [hp]; exact hb) hx
    rw [hp] at h; exact h
  have hL3 : ∀ base, base + 2 ^ 168 ≤ 2 ^ 223 → ∀ x : α, Inv base x →
      ∃ x', forM (fun (_ : Fin (2 ^ 56)) (x1 : α) =>
        forM (fun (_ : Fin (2 ^ 56)) (x2 : α) =>
          forM (fun (_ : Fin (2 ^ 56)) x3 => bodyStep x3) x2) x1) x = .done x' ∧ Inv (base + 2 ^ 168) x' := by
    intro base hb x hx
    have hp : (2 ^ 56 : ℕ) * 2 ^ 112 = 2 ^ 168 := by rw [← pow_add]
    have h := forM_nest_step (A := 2 ^ 56) (B := 2 ^ 112) (M := 2 ^ 223) _ Inv hL2 base (by rw [hp]; exact hb) hx
    rw [hp] at h; exact h
  have hp : (2 ^ 55 : ℕ) * 2 ^ 168 = 2 ^ 223 := by rw [← pow_add]
  have h := forM_nest_step (A := 2 ^ 55) (B := 2 ^ 168) (M := 2 ^ 223) _ Inv hL3 0 (by rw [hp]; omega) h0
  simpa only [Nat.zero_add, hp] using h

private lemma enat_coe_max'' (a b : ℕ) : max (a : ℕ∞) (b : ℕ∞) = ((max a b : ℕ) : ℕ∞) := by
  rcases le_total a b with h | h
  · simp [max_eq_right h, max_eq_right (Nat.cast_le.mpr h)]
  · simp [max_eq_left h, max_eq_left (Nat.cast_le.mpr h)]

private lemma cond_same'' {α : Type} (b : Bool) (x : α) : cond b x x = x := by
  cases b <;> rfl

private lemma withCounter_w (S : Slots) (E : Env) (c : Arith) : (S.withCounter E c).w = S.w := by
  unfold Slots.withCounter; split_ifs <;> rfl

/-! ### Part 1: Tight Sub-Proc Static Bounds, 8-Nested Arithmetic, and Region 5 Append -/

theorem static_nextLeafProc_32_12 :
    ProcStatic (nextLeafProc 32 12) 10000 15000 (2 ^ 16) 256 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [static, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le, cond_same'', enat_coe_max'']
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    norm_num
  · simp only [static, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le, cond_same'', enat_coe_max'']
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    norm_num
  · simp only [static]; omega
  · simp only [static]
  · simp only [static]
  · simp only [static]

theorem static_subMod3329Proc_32 :
    ProcStatic (subMod3329Proc 32) 5000 10000 (2 ^ 16) 256 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [static, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le, cond_same'', enat_coe_max'']
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    norm_num
  · simp only [static, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le, cond_same'', enat_coe_max'']
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    norm_num
  · simp only [static]; omega
  · simp only [static]
  · simp only [static]
  · simp only [static]

/-- Tight arithmetic combinator for 4-nested `(2^56)^4 = 2^224` loops:
adds at most `r4 + 10` per tick to the inner step bound `b0`! -/
lemma nest4_56_tight {a1 a2 a3 a4 r1 r2 r3 r4 b0 B : ℕ}
    (ha1 : a1 ≤ 2 ^ 30) (ha2 : a2 ≤ 2 ^ 30) (ha3 : a3 ≤ 2 ^ 30) (ha4 : a4 ≤ 2 ^ 30)
    (hr1 : r1 ≤ 2 ^ 30) (hr2 : r2 ≤ 2 ^ 30) (hr3 : r3 ≤ 2 ^ 30)
    (hb : b0 + r4 + 10 ≤ B) :
    a1 + 2 ^ 56 * (r1 + (a2 + 2 ^ 56 * (r2 + (a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * (r4 + b0))))))) ≤
      2 ^ 224 * B := by
  have hle30_56 : (2 ^ 30 : ℕ) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by decide)
  set C := r4 + b0
  have h1 : a4 + 2 ^ 56 * C ≤ 2 ^ 56 * (C + 1) := by
    have : 2 ^ 56 * (C + 1) = 2 ^ 56 * C + 2 ^ 56 := by ring
    omega
  have h2 : a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * C)) ≤ 2 ^ 112 * (C + 3) :=
    nest_pow_step (k := 56) (m := 56) (ha3.trans hle30_56) hr3 h1 hle30_56
  have h3 : a2 + 2 ^ 56 * (r2 + (a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * C)))) ≤ 2 ^ 168 * (C + 5) :=
    nest_pow_step (k := 56) (m := 112) (ha2.trans hle30_56) hr2 h2 (Nat.pow_le_pow_right (by decide) (by decide))
  have h4 : a1 + 2 ^ 56 * (r1 + (a2 + 2 ^ 56 * (r2 + (a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * C)))))) ≤ 2 ^ 224 * (C + 7) :=
    nest_pow_step (k := 56) (m := 168) (ha1.trans hle30_56) hr1 h3 (Nat.pow_le_pow_right (by decide) (by decide))
  exact h4.trans (Nat.mul_le_mul_left _ (by omega))

lemma nest4_56_copies {a1 a2 a3 a4 b0 B : ℕ}
    (ha1 : a1 ≤ 2 ^ 30) (ha2 : a2 ≤ 2 ^ 30) (ha3 : a3 ≤ 2 ^ 30) (ha4 : a4 ≤ 2 ^ 30)
    (hb : b0 + 10 ≤ B) :
    a1 + 2 ^ 56 * (a2 + 2 ^ 56 * (a3 + 2 ^ 56 * (a4 + 2 ^ 56 * b0))) ≤ 2 ^ 224 * B := by
  simpa only [zero_add] using
    nest4_56_tight (r1 := 0) (r2 := 0) (r3 := 0) (r4 := 0)
      ha1 ha2 ha3 ha4 (by omega) (by omega) (by omega) (by omega)

/-- Tight arithmetic combinator for 4-nested `2^55 * (2^56)^3 = 2^223` outer loops around a `2^224 * B1` body:
total bound `2^447 * B2` whenever `B1 + 10 ≤ B2`! -/
lemma nest4_55_56_224_tight {a1 a2 a3 a4 r1 r2 r3 r4 B1 B2 : ℕ}
    (ha1 : a1 ≤ 2 ^ 30) (ha2 : a2 ≤ 2 ^ 30) (ha3 : a3 ≤ 2 ^ 30) (ha4 : a4 ≤ 2 ^ 30)
    (hr1 : r1 ≤ 2 ^ 30) (hr2 : r2 ≤ 2 ^ 30) (hr3 : r3 ≤ 2 ^ 30) (hr4 : r4 ≤ 2 ^ 30)
    (hB : B1 + 10 ≤ B2) :
    a1 + 2 ^ 55 * (r1 + (a2 + 2 ^ 56 * (r2 + (a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * (r4 + 2 ^ 224 * B1))))))) ≤
      2 ^ 447 * B2 := by
  have hle30_224 : (2 ^ 30 : ℕ) ≤ 2 ^ 224 := Nat.pow_le_pow_right (by decide) (by decide)
  have h0 : r4 + 2 ^ 224 * B1 ≤ 2 ^ 224 * (B1 + 1) := by
    have : 2 ^ 224 * (B1 + 1) = 2 ^ 224 * B1 + 2 ^ 224 := by ring
    omega
  have h1 : a4 + 2 ^ 56 * (r4 + 2 ^ 224 * B1) ≤ 2 ^ 280 * (B1 + 2) := by
    have ha4' : a4 ≤ 2 ^ 280 := ha4.trans (Nat.pow_le_pow_right (by decide) (by decide))
    calc a4 + 2 ^ 56 * (r4 + 2 ^ 224 * B1)
        ≤ 2 ^ 280 + 2 ^ 56 * (2 ^ 224 * (B1 + 1)) := Nat.add_le_add ha4' (Nat.mul_le_mul_left _ h0)
      _ = 2 ^ 280 + (2 ^ 56 * 2 ^ 224) * (B1 + 1) := by ring
      _ = 2 ^ 280 + 2 ^ 280 * (B1 + 1) := by rw [← pow_add]
      _ = 2 ^ 280 * (B1 + 2) := by ring
  have h2 : a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * (r4 + 2 ^ 224 * B1))) ≤ 2 ^ 336 * (B1 + 4) :=
    nest_pow_step (k := 56) (m := 280) (ha3.trans (Nat.pow_le_pow_right (by decide) (by decide))) hr3 h1
      (Nat.pow_le_pow_right (by decide) (by decide))
  have h3 : a2 + 2 ^ 56 * (r2 + (a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * (r4 + 2 ^ 224 * B1))))) ≤ 2 ^ 392 * (B1 + 6) :=
    nest_pow_step (k := 56) (m := 336) (ha2.trans (Nat.pow_le_pow_right (by decide) (by decide))) hr2 h2
      (Nat.pow_le_pow_right (by decide) (by decide))
  have h4 : a1 + 2 ^ 55 * (r1 + (a2 + 2 ^ 56 * (r2 + (a3 + 2 ^ 56 * (r3 + (a4 + 2 ^ 56 * (r4 + 2 ^ 224 * B1))))))) ≤ 2 ^ 447 * (B1 + 8) :=
    nest_pow_step (k := 55) (m := 392) (ha1.trans (Nat.pow_le_pow_right (by decide) (by decide))) hr1 h3
      (Nat.pow_le_pow_right (by decide) (by decide))
  exact h4.trans (Nat.mul_le_mul_left _ (by omega))

lemma nest4_55_56_224_copies {a1 a2 a3 a4 B1 B2 : ℕ}
    (ha1 : a1 ≤ 2 ^ 30) (ha2 : a2 ≤ 2 ^ 30) (ha3 : a3 ≤ 2 ^ 30) (ha4 : a4 ≤ 2 ^ 30)
    (hB : B1 + 10 ≤ B2) :
    a1 + 2 ^ 55 * (a2 + 2 ^ 56 * (a3 + 2 ^ 56 * (a4 + 2 ^ 56 * (2 ^ 224 * B1)))) ≤
      2 ^ 447 * B2 := by
  simpa only [zero_add] using
    nest4_55_56_224_tight (r1 := 0) (r2 := 0) (r3 := 0) (r4 := 0)
      ha1 ha2 ha3 ha4 (by omega) (by omega) (by omega) (by omega) hB

lemma wordOfZMod_add_mod (a b : ZMod 3329) :
    (wordOfZMod a + wordOfZMod b) % 3329#64 = wordOfZMod (a + b) := by
  have ha := a.val_lt; have hb := b.val_lt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_add, wordOfZMod_toNat, wordOfZMod_toNat, wordOfZMod_toNat,
    show (3329#64 : Crypto.Word).toNat = 3329 by decide, show 2 ^ wordBits = 2 ^ 64 from rfl,
    Nat.mod_eq_of_lt (show a.val + b.val < 2 ^ 64 by omega), ZMod.val_add]

lemma wordOfZMod_sub_add_mod (t a d : ZMod 3329) :
    (wordOfZMod t + 3329#64 - wordOfZMod a + wordOfZMod d) % 3329#64 = wordOfZMod (t - a + d) := by
  have ht := t.val_lt; have ha := a.val_lt; have hd := d.val_lt
  have h3329 : (3329#64 : Crypto.Word).toNat = 3329 := by decide
  have hsub : (wordOfZMod t + 3329#64 - wordOfZMod a).toNat = t.val + 3329 - a.val := by
    have h1 : (wordOfZMod t + 3329#64).toNat = t.val + 3329 := by
      rw [BitVec.toNat_add, wordOfZMod_toNat, h3329, show 2 ^ wordBits = 2 ^ 64 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub, h1, wordOfZMod_toNat, show 2 ^ wordBits = 2 ^ 64 from rfl]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_add, hsub, wordOfZMod_toNat, wordOfZMod_toNat, h3329,
    show 2 ^ wordBits = 2 ^ 64 from rfl,
    Nat.mod_eq_of_lt (show t.val + 3329 - a.val + d.val < 2 ^ 64 by omega)]
  have hz : ((t.val + 3329 - a.val + d.val : ℕ) : ZMod 3329) = t - a + d := by
    have hge : a.val ≤ t.val + 3329 := by omega
    rw [Nat.cast_add, Nat.cast_sub hge, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  rw [← ZMod.val_natCast (n := 3329), hz]

lemma checkCandCopy_eq_secretWordsOf (eL eR : MitMEntry) :
    (fun k : Fin 512 =>
      wordOfInt ((eL.1 ⟨k.1 / 256, by omega⟩).coefficients ⟨k.1 % 256, Nat.mod_lt _ (by omega)⟩ +
                 (eR.1 ⟨k.1 / 256, by omega⟩).coefficients ⟨k.1 % 256, Nat.mod_lt _ (by omega)⟩)) =
    secretWordsOf (eL.1 + eR.1) := by
  funext k
  unfold secretWordsOf wordOfInt
  have h1 : (finProdFinEquiv (m := 2) (n := 256) |>.symm k).1 = ⟨k.1 / 256, by omega⟩ :=
    Fin.ext (by simp [finProdFinEquiv, Fin.divNat])
  have h2 : (finProdFinEquiv (m := 2) (n := 256) |>.symm k).2 = ⟨k.1 % 256, Nat.mod_lt _ (by omega)⟩ :=
    Fin.ext (by simp [finProdFinEquiv, Fin.modNat])
  rw [h1, h2]; simp [Pi.add_apply, map_add]

lemma addrTbl3_disjoint {b₁ b₂ : Fin 2 → Fin 74 → Fin 8} (hne : b₁ ≠ b₂) :
    addrTbl3 b₁ + 16384 ≤ addrTbl3 b₂ ∨ addrTbl3 b₂ + 16384 ≤ addrTbl3 b₁ := by
  have hi : idxTbl3 b₁ ≠ idxTbl3 b₂ := fun h => hne (idxTbl3_inj h)
  unfold addrTbl3
  rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
  · left; omega
  · right; omega

/-- Appending `cand` to bucket `b3` in Region 5 (`tbl3`) updates `Tbl3Models` and preserves
Regions 1, 2, 3, and 4. -/
lemma tbl3Models_append
    {heap : Fin HeapSize → Crypto.Word}
    {tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ)}
    {L1a L1b : List MitMEntry}
    {tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry} {gen2 : ℕ}
    {tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry} {gen3 : ℕ}
    (hT1 : Tbl1Models heap tbl1) (hL1a : L1aModels heap L1a) (hL1b : L1bModels heap L1b)
    (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap tbl3 gen3)
    (b3 : Fin 2 → Fin 74 → Fin 8) (cand : MitMEntry)
    (hlt : (tbl3 b3).length < paramK3)
    (eOff b3Off : Fin 8 → Crypto.Word) (hdr : Fin 2 → Crypto.Word)
    (heOff : natOfWords eOff = addrTbl3 b3 + (1024 + 1024 * (tbl3 b3).length))
    (hb3Off : natOfWords b3Off = addrTbl3 b3)
    (hhdr0 : hdr 0 = BitVec.ofNat 64 gen3)
    (hhdr1 : hdr 1 = BitVec.ofNat 64 ((tbl3 b3).length + 1)) :
    let heap1 := heapWriteWords 1024 heap eOff (wordsOfEntry cand)
    let heap2 := heapWriteWords 2 heap1 b3Off hdr
    Tbl1Models heap2 tbl1 ∧ L1aModels heap2 L1a ∧ L1bModels heap2 L1b ∧
    Tbl2Models heap2 tbl2 gen2 ∧
    Tbl3Models heap2 (Function.update tbl3 b3 (tbl3 b3 ++ [cand])) gen3 := by
  intro heap1 heap2
  have hb3_end : addrTbl3 b3 + 16384 ≤ 2 ^ 459 := addrTbl3_end_lt b3
  have hb3_ge : baseTbl3 ≤ addrTbl3 b3 := by unfold addrTbl3; omega
  have h1024_lt : 1024 + 1024 * (tbl3 b3).length + 1024 ≤ 16384 := by unfold paramK3 at hlt; omega
  have hm1_lt : addrTbl3 b3 + (1024 + 1024 * (tbl3 b3).length) < 2 ^ 459 := by omega
  have hm2_lt : addrTbl3 b3 < 2 ^ 459 := by omega
  have hm1 : mask459 eOff = addrTbl3 b3 + (1024 + 1024 * (tbl3 b3).length) := by
    rw [mask459_eq_of_lt eOff (by rw [heOff]; exact hm1_lt), heOff]
  have hm2 : mask459 b3Off = addrTbl3 b3 := by
    rw [mask459_eq_of_lt b3Off (by rw [hb3Off]; exact hm2_lt), hb3Off]
  have h_l1a_le : baseL1a ≤ baseTbl3 := by
    rw [baseL1a_eq, baseTbl3_eq]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have h_l1b_le : baseL1b ≤ baseTbl3 := by
    rw [baseL1b_eq, baseTbl3_eq]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have h_t2_le : baseTbl2 ≤ baseTbl3 := by
    rw [baseTbl2_eq, baseTbl3_eq]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have hT1_2 : Tbl1Models heap2 tbl1 :=
    tbl1Models_write_ge_baseL1a (tbl1Models_write_ge_baseL1a hT1 eOff _ (by rw [hm1]; omega))
      b3Off _ (by rw [hm2]; omega)
  have hL1a_2 : L1aModels heap2 L1a :=
    l1aModels_write_outside (l1aModels_write_outside hL1a eOff _ (Or.inr (by rw [hm1]; omega)))
      b3Off _ (Or.inr (by rw [hm2]; omega))
  have hL1b_2 : L1bModels heap2 L1b :=
    l1bModels_write_outside (l1bModels_write_outside hL1b eOff _ (Or.inr (by rw [hm1]; omega)))
      b3Off _ (Or.inr (by rw [hm2]; omega))
  have hT2_2 : Tbl2Models heap2 tbl2 gen2 :=
    tbl2Models_write_outside (tbl2Models_write_outside hT2 eOff _ (Or.inr (by rw [hm1]; omega)))
      b3Off _ (Or.inr (by rw [hm2]; omega))
  have hgen_toNat : (BitVec.ofNat 64 gen3).toNat = gen3 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hT3.gen_lt (by decide))]
  have hT3_2 : Tbl3Models heap2 (Function.update tbl3 b3 (tbl3 b3 ++ [cand])) gen3 := by
    refine ⟨hT3.gen_pos, hT3.gen_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b
      by_cases heq : b = b3
      · subst heq
        have hread : heap2 ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ = hdr 0 := by
          have := heapWriteWords_inside_of_eq heap1 b3Off hdr hm2 ⟨0, by decide⟩
            (by simpa using addrTbl3_lt_heap0 b)
          simpa using this
        rw [hread, hhdr0, hgen_toNat]
      · have hdisj := addrTbl3_disjoint heq
        have h2 : heap2 ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ = heap1 ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ :=
          heapWriteWords_outside_of_eq heap1 b3Off hdr hm2 _ (by dsimp; omega)
        have h1 : heap1 ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ = heap ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ :=
          heapWriteWords_outside_of_eq heap eOff (wordsOfEntry cand) hm1 _ (by dsimp; omega)
        rw [h2, h1]; exact hT3.hdr_le b
    · intro b
      by_cases heq : b = b3
      · subst heq; rw [Function.update_self]; simp; omega
      · rw [Function.update_of_ne heq]; exact hT3.len_le b
    · intro b hnil
      have heq : b ≠ b3 := by intro he; subst he; rw [Function.update_self] at hnil; simp at hnil
      rw [Function.update_of_ne heq] at hnil
      have hdisj := addrTbl3_disjoint heq
      have h2 : heap2 ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ = heap1 ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ :=
        heapWriteWords_outside_of_eq heap1 b3Off hdr hm2 _ (by dsimp; omega)
      have h1 : heap1 ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ = heap ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ :=
        heapWriteWords_outside_of_eq heap eOff (wordsOfEntry cand) hm1 _ (by dsimp; omega)
      rw [h2, h1]; exact hT3.nil_ne b hnil
    · intro b hne
      by_cases heq : b = b3
      · subst heq
        have hread : heap2 ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ = hdr 0 := by
          have := heapWriteWords_inside_of_eq heap1 b3Off hdr hm2 ⟨0, by decide⟩
            (by simpa using addrTbl3_lt_heap0 b)
          simpa using this
        rw [hread, hhdr0]
      · rw [Function.update_of_ne heq] at hne
        have hdisj := addrTbl3_disjoint heq
        have h2 : heap2 ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ = heap1 ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ :=
          heapWriteWords_outside_of_eq heap1 b3Off hdr hm2 _ (by dsimp; omega)
        have h1 : heap1 ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ = heap ⟨addrTbl3 b, addrTbl3_lt_heap0 b⟩ :=
          heapWriteWords_outside_of_eq heap eOff (wordsOfEntry cand) hm1 _ (by dsimp; omega)
        rw [h2, h1]; exact hT3.ne_gen b hne
    · intro b hne
      by_cases heq : b = b3
      · subst heq; rw [Function.update_self]
        have hread : heap2 ⟨addrTbl3 b + 1, addrTbl3_lt_heap b 1 (by omega)⟩ = hdr 1 :=
          heapWriteWords_inside_of_eq heap1 b3Off hdr hm2 ⟨1, by decide⟩ (addrTbl3_lt_heap b 1 (by omega))
        rw [hread, hhdr1]; simp
      · rw [Function.update_of_ne heq] at hne ⊢
        have hdisj := addrTbl3_disjoint heq
        have h2 : heap2 ⟨addrTbl3 b + 1, addrTbl3_lt_heap b 1 (by omega)⟩ =
            heap1 ⟨addrTbl3 b + 1, addrTbl3_lt_heap b 1 (by omega)⟩ :=
          heapWriteWords_outside_of_eq heap1 b3Off hdr hm2 _ (by dsimp; omega)
        have h1 : heap1 ⟨addrTbl3 b + 1, addrTbl3_lt_heap b 1 (by omega)⟩ =
            heap ⟨addrTbl3 b + 1, addrTbl3_lt_heap b 1 (by omega)⟩ :=
          heapWriteWords_outside_of_eq heap eOff (wordsOfEntry cand) hm1 _ (by dsimp; omega)
        rw [h2, h1]; exact hT3.ne_cnt b hne
    · intro b hne i hi j
      by_cases heq : b = b3
      · subst heq
        simp only [Function.update_self] at hi ⊢
        have h2 : heap2 ⟨addrTbl3 b + (1024 + 1024 * i + j.1),
            addrTbl3_lt_heap b (1024 + 1024 * i + j.1) (tbl3_entry_off_lt (by simp at hi; omega) j)⟩ =
            heap1 ⟨addrTbl3 b + (1024 + 1024 * i + j.1),
            addrTbl3_lt_heap b (1024 + 1024 * i + j.1) (tbl3_entry_off_lt (by simp at hi; omega) j)⟩ :=
          heapWriteWords_outside_of_eq heap1 b3Off hdr hm2 _ (by dsimp; omega)
        rw [h2]
        by_cases hik : i = (tbl3 b).length
        · subst hik
          have hidx_eq : addrTbl3 b + (1024 + 1024 * (tbl3 b).length + j.1) =
              addrTbl3 b + (1024 + 1024 * (tbl3 b).length) + j.1 := by omega
          have hfin : (⟨addrTbl3 b + (1024 + 1024 * (tbl3 b).length + j.1),
              addrTbl3_lt_heap b (1024 + 1024 * (tbl3 b).length + j.1)
                (tbl3_entry_off_lt hlt j)⟩ : Fin HeapSize) =
              ⟨addrTbl3 b + (1024 + 1024 * (tbl3 b).length) + j.1,
                by rw [← hidx_eq]; exact addrTbl3_lt_heap b _ (tbl3_entry_off_lt hlt j)⟩ :=
            Fin.ext hidx_eq
          rw [hfin]; dsimp only [heap1]; rw [heapWriteWords_inside_of_eq heap eOff (wordsOfEntry cand) hm1 j]
          simp
        · have hi_lt : i < (tbl3 b).length := by simp at hi; omega
          have hne_old : tbl3 b ≠ [] := by intro h0; rw [h0] at hi_lt; simp at hi_lt
          have hj_lt : j.1 < 1024 := j.2
          have h1 : heap1 ⟨addrTbl3 b + (1024 + 1024 * i + j.1),
              addrTbl3_lt_heap b (1024 + 1024 * i + j.1) (tbl3_entry_off_lt (by omega) j)⟩ =
              heap ⟨addrTbl3 b + (1024 + 1024 * i + j.1),
              addrTbl3_lt_heap b (1024 + 1024 * i + j.1) (tbl3_entry_off_lt (by omega) j)⟩ :=
            heapWriteWords_outside_of_eq heap eOff (wordsOfEntry cand) hm1 _ (by dsimp; omega)
          rw [h1, hT3.ne_entry b hne_old i hi_lt j, List.getElem_append_left hi_lt]
      · simp only [Function.update_of_ne heq] at hne hi ⊢
        have hdisj := addrTbl3_disjoint heq
        have hioff : 1024 + 1024 * i + j.1 < 16384 := tbl3_entry_off_lt (lt_of_lt_of_le hi (hT3.len_le b)) j
        have h2 : heap2 ⟨addrTbl3 b + (1024 + 1024 * i + j.1), addrTbl3_lt_heap b _ hioff⟩ =
            heap1 ⟨addrTbl3 b + (1024 + 1024 * i + j.1), addrTbl3_lt_heap b _ hioff⟩ :=
          heapWriteWords_outside_of_eq heap1 b3Off hdr hm2 _ (by dsimp; omega)
        have h1 : heap1 ⟨addrTbl3 b + (1024 + 1024 * i + j.1), addrTbl3_lt_heap b _ hioff⟩ =
            heap ⟨addrTbl3 b + (1024 + 1024 * i + j.1), addrTbl3_lt_heap b _ hioff⟩ :=
          heapWriteWords_outside_of_eq heap eOff (wordsOfEntry cand) hm1 _ (by dsimp; omega)
        rw [h2, h1]; exact hT3.ne_entry b hne i hi j
  exact ⟨hT1_2, hL1a_2, hL1b_2, hT2_2, hT3_2⟩

/-! ### Part 2: Shared Cached-Cursor Helpers (`cursorLoadBucketProc`, `cursorAdvanceProc`) -/

/-- Cached-cursor invariant linking RAM registers `(ivW, v2W, e2W, wtW, jW, jOffW, blenW)` to
an abstract `CursorState α` over `(L1b, tbl2, r2)`. -/
structure CursorCacheInv {α : Type*}
    (L1b : List MitMEntry) (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (r2 : Fin 2 → Fin 16 → ZMod 3329) (st : CursorState α)
    (ivW : Fin 8 → Crypto.Word) (v2W : Fin 1024 → Crypto.Word)
    (e2W : Fin 32 → Crypto.Word) (wtW : Fin 1 → Crypto.Word)
    (jW : Fin 1 → Crypto.Word) (jOffW : Fin 8 → Crypto.Word) (blenW : Fin 1 → Crypto.Word) : Prop where
  iv_le : st.i_v ≤ L1b.length
  iv_eq : natOfWords ivW = st.i_v
  ie_lt : st.i_e < eLeaf32.card
  active : ∀ (hv : st.i_v < L1b.length),
    let v2 := L1b[st.i_v]
    let e2 := (leafAt 32 12 st.i_e).1
    let b2 := r2 - h2OfEntry v2 e2
    v2W = wordsOfEntry v2 ∧
    e2W = wordsOfLeaf e2 ∧
    wtW = (fun _ => BitVec.ofNat 64 (leafAt 32 12 st.i_e).2) ∧
    st.j ≤ (tbl2 b2).length ∧
    jW 0 = BitVec.ofNat 64 st.j ∧
    blenW 0 = BitVec.ofNat 64 (tbl2 b2).length ∧
    natOfWords jOffW = addrTbl2 b2 + (1024 + 1024 * st.j)

/-- Load `tbl2[r2 - h2OfEntry v2 e2]` header into `blen`, and set `jOff := addrTbl2 b2 + 1024`. -/
@[expose] proc cursorLoadBucketProc
    (in r2 : vec 32)
    (in gen2 : vec 1)
    (in v2 : vec 1024)
    (in e2 : vec 32)
    (var heap : vec HeapSize)
    (var jOff : vec 8)
    (var blen : vec 1)
    using Arity.empty.withCoin.qsig :=
  var h2 : vec 32
  var b2 : vec 32
  var hdr : vec 2
  var c1024 : vec 1
  evalH2Proc v2 e2 h2
  subMod3329Proc 32 r2 h2 b2
  addrTbl2Proc b2 jOff
  heapLoadStmt 2 le_2_1024 jOff heap hdr
  if hdr[0] = gen2[0] then
    blen[0] := hdr[1]
  else
    blen[0] := 0
  c1024[0] := 1024
  vec8AddWordProc c1024 jOff

set_option maxHeartbeats 800000 in
lemma den_cursorLoadBucketProc
    (r2 : Fin 2 → Fin 16 → ZMod 3329) (gen2 : ℕ)
    (v2 : MitMEntry) (e2 : Fin 32 → ℤ) (he2 : ∀ j, (e2 j).natAbs ≤ 1)
    (heap : Fin HeapSize → Crypto.Word)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (hT2 : Tbl2Models heap tbl2 gen2)
    (jOff0 : Fin 8 → Crypto.Word) (blen0 : Fin 1 → Crypto.Word) :
    let b2 := r2 - h2OfEntry v2 e2
    ∃ jOff' blen',
      ⟦cursorLoadBucketProc⟧ (wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
        wordsOfEntry v2, wordsOfLeaf e2, ()) (heap, jOff0, blen0, ()) =
        .done (heap, jOff', blen', ()) ∧
      natOfWords jOff' = addrTbl2 b2 + 1024 ∧
      blen' 0 = BitVec.ofNat 64 (tbl2 b2).length := by
  intro b2
  have hH2 := den_evalH2Proc v2 e2 he2 (fun _ => 0)
  have hSub := den_subMod3329Proc_hash r2 (h2OfEntry v2 e2) (fun _ => 0)
  obtain ⟨b2Off, hAddr, hAddrVal⟩ := den_addrTbl2Proc b2 jOff0
  have hLoad := den_heapLoadStmt 2 le_2_1024 b2Off heap (fun _ => 0)
  have hb2_lt459 : addrTbl2 b2 < 2 ^ 459 := by
    have := addrTbl2_end_lt b2; have := baseTbl3_lt_bound459; omega
  have hm2 : mask459 b2Off = addrTbl2 b2 := by
    rw [mask459_eq_of_lt b2Off (by rw [hAddrVal]; exact hb2_lt459), hAddrVal]
  have hload_hdr : heapReadWords 2 le_2_1024 heap b2Off =
      fun j : Fin 2 => heap ⟨addrTbl2 b2 + j.1, addrTbl2_lt_heap b2 j.1 (by have := j.2; omega)⟩ := by
    funext j; unfold heapReadWords; exact congrArg heap (Fin.ext (by dsimp; rw [hm2]))
  have hhdr0 : heapReadWords 2 le_2_1024 heap b2Off 0 = heap ⟨addrTbl2 b2, addrTbl2_lt_heap0 b2⟩ := by
    rw [hload_hdr]; exact congrArg heap (Fin.ext (by dsimp))
  have hhdr1 : heapReadWords 2 le_2_1024 heap b2Off 1 =
      heap ⟨addrTbl2 b2 + 1, addrTbl2_lt_heap b2 1 (by decide)⟩ := by
    rw [hload_hdr]; rfl
  have hblen_eq :
      (if heapReadWords 2 le_2_1024 heap b2Off 0 = BitVec.ofNat 64 gen2 then
        heapReadWords 2 le_2_1024 heap b2Off 1 else 0#64) =
      BitVec.ofNat 64 (tbl2 b2).length := by
    rw [hhdr0, hhdr1]
    by_cases hnil : tbl2 b2 = []
    · rw [ite_eq_right (hT2.nil_ne b2 hnil), hnil]; rfl
    · rw [ite_eq_left (hT2.ne_gen b2 hnil), hT2.ne_cnt b2 hnil]
  let c1024W : Fin 1 → Crypto.Word := Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1024#64
  obtain ⟨jOff', hAdd, hAddVal⟩ := den_vec8AddWordProc c1024W b2Off
  have hjOff'_eq : natOfWords jOff' = addrTbl2 b2 + 1024 := by
    have hc : (c1024W 0).toNat = 1024 := by decide
    have hlt512 : addrTbl2 b2 + 1024 < 2 ^ 512 := by
      have h1 : (2 ^ 459 : ℕ) < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
      omega
    rw [hAddVal, hAddrVal, hc, Nat.mod_eq_of_lt hlt512]
  let blen' : Fin 1 → Crypto.Word :=
    if heapReadWords 2 le_2_1024 heap b2Off ⟨0, by decide⟩ = BitVec.ofNat 64 gen2 then
      Function.update blen0 ⟨0, by decide⟩ (heapReadWords 2 le_2_1024 heap b2Off ⟨1, by decide⟩)
    else Function.update blen0 ⟨0, by decide⟩ 0
  have hblen'0 : blen' 0 = BitVec.ofNat 64 (tbl2 b2).length := by
    dsimp only [blen']
    by_cases hge : heapReadWords 2 le_2_1024 heap b2Off 0 = BitVec.ofNat 64 gen2
    · simp only [Fin.mk_zero, Fin.mk_one, hge, ↓reduceIte, Function.update_self] at hblen_eq ⊢
      exact hblen_eq
    · simp only [Fin.mk_zero, hge, ↓reduceIte, Function.update_self, show (0 : Crypto.Word) = 0#64 from rfl] at hblen_eq ⊢
      exact hblen_eq
  refine ⟨jOff', blen', ?_, hjOff'_eq, hblen'0⟩
  run_proc [cursorLoadBucketProc]
  rw [itree_bind_done_of_eq hH2]; dsimp only
  rw [itree_bind_done_of_eq hSub]; dsimp only
  rw [itree_bind_done_of_eq hAddr]; dsimp only
  rw [itree_bind_done_of_eq hLoad]; dsimp only
  simp only [bv_xor_eq_zero_iff]
  by_cases hge : heapReadWords 2 le_2_1024 heap b2Off ⟨0, by decide⟩ = BitVec.ofNat 64 gen2
  · rw [ite_eq_left hge]; dsimp only [ITree.bind]
    have hAdd' : ⟦vec8AddWordProc⟧ (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1024, ()) (b2Off, ()) =
        .done (jOff', ()) := hAdd
    rw [itree_map_done_of_eq hAdd']; dsimp only [blen']; rw [ite_eq_left hge]
  · rw [ite_eq_right hge]; dsimp only [ITree.bind]
    have hAdd' : ⟦vec8AddWordProc⟧ (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1024, ()) (b2Off, ()) =
        .done (jOff', ()) := hAdd
    rw [itree_map_done_of_eq hAdd']; dsimp only [blen']; rw [ite_eq_right hge]

lemma litHeapOk_cursorLoadBucketProc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E cursorLoadBucketProc := by
  unfold cursorLoadBucketProc
  simp only [LitHeapOk, true_and, and_true,
    litHeapOk_of_primFree _ primFree_evalH2Proc,
    litHeapOk_of_primFree _ (primFree_subMod3329Proc 32),
    litHeapOk_of_primFree _ primFree_addrTbl2Proc,
    litHeapOk_of_primFree _ primFree_vec8AddWordProc]
  refine litHeapOk_heapLoadStmt 2 le_2_1024 _ ?_
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slotsWith,
    mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

theorem heapStatic_cursorLoadBucketProc :
    HeapStatic cursorLoadBucketProc 245000 1210000 (2 ^ 40) 2048 0 := by
  have h1 := heapStatic_of_procStatic static_evalH2Proc primFree_evalH2Proc
  have h2 := heapStatic_of_procStatic static_subMod3329Proc_32 (primFree_subMod3329Proc 32)
  have h3 := heapStatic_of_procStatic static_addrTbl2Proc primFree_addrTbl2Proc
  have h4 := heapStatic_of_procStatic static_vec8AddWordProc primFree_vec8AddWordProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cursorLoadBucketProc
    simp only [heapLoadStmt, heapWork, static, cond_same'']
    grw [h1.copies, h2.copies, h3.copies, h4.copies]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold cursorLoadBucketProc
    simp only [heapLoadStmt, heapWork, static, cond_same'']
    grw [h1.ops, h2.ops, h3.ops, h4.ops]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold cursorLoadBucketProc; simp only [static]; norm_num
  · unfold cursorLoadBucketProc; simp only [static]; decide
  · unfold cursorLoadBucketProc
    simp only [h1.ancillas, h2.ancillas, h3.ancillas, h4.ancillas, static]
  · unfold cursorLoadBucketProc; simp only [static]

/-- Advance cached cursor on bucket exhaustion (`j ≥ blen`): reset `j := 0`, advance `(e2, wt)`
via `nextLeafProc 32 12`, increment `iv` + reload `v2` on wraparound, and reload bucket cache. -/
@[expose] proc cursorAdvanceProc
    (in lenL1b : vec 8)
    (in r2 : vec 32)
    (in gen2 : vec 1)
    (var heap : vec HeapSize)
    (var iv : vec 8)
    (var v2 : vec 1024)
    (var e2 : vec 32)
    (var wt : vec 1)
    (var j : vec 1)
    (var jOff : vec 8)
    (var blen : vec 1)
    using Arity.empty.withCoin.qsig :=
  var okE : vec 1
  j[0] := 0
  nextLeafProc 32 12 e2 wt okE
  if okE[0] ≠ 0 then
    cursorLoadBucketProc r2 gen2 v2 e2 heap jOff blen
  else
    var one : vec 1
    var lt : vec 1
    one[0] := 1
    vec8AddWordProc one iv
    vec8LtProc iv lenL1b lt
    if lt[0] ≠ 0 then
      var vOff : vec 8
      addrL1bProc iv vOff
      heapLoadStmt 1024 le_1024_1024 vOff heap v2
      cursorLoadBucketProc r2 gen2 v2 e2 heap jOff blen

lemma den_cursorAdvanceProc {α : Type*}
    (lenL1bW : Fin 8 → Crypto.Word) (r2 : Fin 2 → Fin 16 → ZMod 3329) (gen2 : ℕ)
    (heap : Fin HeapSize → Crypto.Word)
    (L1b : List MitMEntry) (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (hL1b : L1bModels heap L1b) (hT2 : Tbl2Models heap tbl2 gen2)
    (hlen : natOfWords lenL1bW = L1b.length)
    (st : CursorState α) (hv : st.i_v < L1b.length)
    (ivW : Fin 8 → Crypto.Word) (v2W : Fin 1024 → Crypto.Word)
    (e2W : Fin 32 → Crypto.Word) (wtW : Fin 1 → Crypto.Word)
    (jW : Fin 1 → Crypto.Word) (jOffW : Fin 8 → Crypto.Word) (blenW : Fin 1 → Crypto.Word)
    (hinv : CursorCacheInv L1b tbl2 r2 st ivW v2W e2W wtW jW jOffW blenW) :
    let st' : CursorState α :=
      if st.i_e + 1 < eLeaf32.card then ⟨st.i_v, st.i_e + 1, 0, st.acc⟩
      else ⟨st.i_v + 1, 0, 0, st.acc⟩
    ∃ ivW' v2W' e2W' wtW' jW' jOffW' blenW',
      ⟦cursorAdvanceProc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2, ())
        (heap, ivW, v2W, e2W, wtW, jW, jOffW, blenW, ()) =
        .done (heap, ivW', v2W', e2W', wtW', jW', jOffW', blenW', ()) ∧
      CursorCacheInv L1b tbl2 r2 st' ivW' v2W' e2W' wtW' jW' jOffW' blenW' := by
  intro st'
  obtain ⟨hv2_eq, he2_eq, hwt_eq, _, _, _, _⟩ := hinv.active hv
  obtain ⟨hmem_k, hwt_k⟩ := (leafAt_bij 32 12).1 st.i_e (by rw [← eLeaf32]; exact hinv.ie_lt)
  have habs_k := (mem_leafSet_abs.1 hmem_k).1
  have hle_k : (leafAt 32 12 st.i_e).2 ≤ 12 := by rw [hwt_k]; exact (mem_leafSet_abs.1 hmem_k).2
  have hnl := den_nextLeafProc 32 12 (by decide) (leafAt 32 12 st.i_e).1 habs_k
    (leafAt 32 12 st.i_e).2 hwt_k hle_k (fun _ => 0)
  have hok := nextLeaf_ok_eq_decide 32 12 st.i_e (by rw [← eLeaf32]; exact hinv.ie_lt)
  by_cases hnext : st.i_e + 1 < eLeaf32.card
  · have hok_t : (nextLeaf 32 12 (leafAt 32 12 st.i_e).1 (leafAt 32 12 st.i_e).2).2.2 = true := by
      rw [hok.1]; simp [show st.i_e + 1 < (leafSet 32 12).card by rw [← eLeaf32]; exact hnext]
    have hf1 : (nextLeaf 32 12 (leafAt 32 12 st.i_e).1 (leafAt 32 12 st.i_e).2).1 = (leafAt 32 12 (st.i_e + 1)).1 :=
      leafAt_succ_fst 32 12 st.i_e
    have hf2 : (nextLeaf 32 12 (leafAt 32 12 st.i_e).1 (leafAt 32 12 st.i_e).2).2.1 = (leafAt 32 12 (st.i_e + 1)).2 :=
      leafAt_succ_snd 32 12 st.i_e
    obtain ⟨hmem_n, _⟩ := (leafAt_bij 32 12).1 (st.i_e + 1) (by rw [← eLeaf32]; exact hnext)
    have habs_n := (mem_leafSet_abs.1 hmem_n).1
    obtain ⟨jOff', blen', hLoadB, hjOff'_eq, hblen'_eq⟩ :=
      den_cursorLoadBucketProc r2 gen2 L1b[st.i_v] (leafAt 32 12 (st.i_e + 1)).1 habs_n
        heap tbl2 hT2 jOffW blenW
    refine ⟨ivW, wordsOfEntry L1b[st.i_v], wordsOfLeaf (leafAt 32 12 (st.i_e + 1)).1,
      fun _ => BitVec.ofNat 64 (leafAt 32 12 (st.i_e + 1)).2,
      Function.update jW ⟨0, by decide⟩ 0, jOff', blen', ?_, ?_⟩
    · rw [hv2_eq, he2_eq, hwt_eq]
      run_proc [cursorAdvanceProc]
      rw [itree_bind_done_of_eq hnl]; dsimp only
      rw [hok_t, hf1, hf2]
      rw [ite_eq_left (by decide)]
      rw [itree_map_done_of_eq hLoadB]; rfl
    · have hst' : st' = ⟨st.i_v, st.i_e + 1, 0, st.acc⟩ := ite_eq_left hnext
      rw [hst']
      exact ⟨hinv.iv_le, hinv.iv_eq, hnext, fun _ =>
        ⟨rfl, rfl, rfl, Nat.zero_le _, by simp, hblen'_eq, by simpa using hjOff'_eq⟩⟩
  · have hkeq : st.i_e + 1 = (leafSet 32 12).card := by
      have hie := hinv.ie_lt; rw [← eLeaf32]; omega
    have hok_f : (nextLeaf 32 12 (leafAt 32 12 st.i_e).1 (leafAt 32 12 st.i_e).2).2.2 = false := by
      rw [hok.1]; simp [show ¬(st.i_e + 1 < (leafSet 32 12).card) by omega]
    obtain ⟨hz1, hz2⟩ := hok.2 hkeq
    have hiv_succ_lt : natOfWords ivW + 1 < 2 ^ 512 := by
      have h1 : st.i_v < paramCap1 := lt_of_lt_of_le hv hL1b.len_le
      have h2 : paramCap1 < 2 ^ 512 := by unfold paramCap1; exact Nat.pow_lt_pow_right (by decide) (by decide)
      rw [hinv.iv_eq]; omega
    obtain ⟨ivW', hAddIv, hAddIvVal⟩ :=
      den_vec8AddWordProc (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1) ivW
    have hivW'_eq : natOfWords ivW' = st.i_v + 1 := by
      have h1 : (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1 0).toNat = 1 := by decide
      rw [hAddIvVal, h1, hinv.iv_eq, Nat.mod_eq_of_lt (by rw [← hinv.iv_eq]; exact hiv_succ_lt)]
    have hLt := den_vec8LtProc ivW' lenL1bW (fun _ => 0)
    have h0_card : 0 < eLeaf32.card := by rw [card_eLeaf32_eq]; decide
    by_cases hv1 : st.i_v + 1 < L1b.length
    · have hv1_cap : st.i_v + 1 < paramCap1 := lt_of_lt_of_le hv1 hL1b.len_le
      obtain ⟨vOff, hAddrV, hAddrVVal⟩ := den_addrL1bProc ivW' (by rw [hivW'_eq]; exact hv1_cap) (fun _ => 0)
      rw [hivW'_eq] at hAddrVVal
      have hLoadV := den_heapLoadStmt 1024 le_1024_1024 vOff heap (wordsOfEntry L1b[st.i_v])
      have hv_lt459 : addrL1b (st.i_v + 1) < 2 ^ 459 := by
        have := addrL1b_end_lt hv1_cap
        have : baseTbl2 < 2 ^ 459 := by rw [baseTbl2_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
        omega
      have hmv : mask459 vOff = addrL1b (st.i_v + 1) := by
        rw [mask459_eq_of_lt vOff (by rw [hAddrVVal]; exact hv_lt459), hAddrVVal]
      have hread_v : heapReadWords 1024 le_1024_1024 heap vOff = wordsOfEntry L1b[st.i_v + 1] := by
        funext k; unfold heapReadWords
        exact (congrArg heap (Fin.ext (by dsimp; rw [hmv]))).trans (hL1b.entry (st.i_v + 1) hv1 k)
      obtain ⟨jOff', blen', hLoadB, hjOff'_eq, hblen'_eq⟩ :=
        den_cursorLoadBucketProc r2 gen2 L1b[st.i_v + 1] (fun _ => 0) (fun _ => by simp)
          heap tbl2 hT2 jOffW blenW
      refine ⟨ivW', wordsOfEntry L1b[st.i_v + 1], wordsOfLeaf (fun _ => 0), fun _ => 0#64,
        Function.update jW ⟨0, by decide⟩ 0, jOff', blen', ?_, ?_⟩
      · rw [hv2_eq, he2_eq, hwt_eq]
        run_proc [cursorAdvanceProc]
        rw [itree_bind_done_of_eq hnl]; dsimp only
        rw [hok_f, hz1, hz2]
        rw [ite_eq_right (by decide)]
        rw [itree_bind_done_of_eq hAddIv]; dsimp only
        rw [itree_bind_done_of_eq hLt]; dsimp only
        rw [ite_eq_left (by simp [hivW'_eq, hlen, hv1])]
        rw [itree_bind_done_of_eq hAddrV]; dsimp only
        rw [itree_bind_done_of_eq hLoadV]; dsimp only
        rw [hread_v, itree_map_done_of_eq hLoadB]; rfl
      · have hst' : st' = ⟨st.i_v + 1, 0, 0, st.acc⟩ := ite_eq_right hnext
        rw [hst']
        exact ⟨Nat.le_of_lt hv1, hivW'_eq, h0_card, fun _ =>
          ⟨rfl, rfl, rfl, Nat.zero_le _, by simp, hblen'_eq,
            show natOfWords jOff' = addrTbl2 (r2 - h2OfEntry L1b[st.i_v + 1] (leafAt 32 12 0).1) + (1024 + 1024 * 0) by
              rw [hjOff'_eq]; rfl⟩⟩
    · refine ⟨ivW', wordsOfEntry L1b[st.i_v], wordsOfLeaf (fun _ => 0), fun _ => 0#64,
        Function.update jW ⟨0, by decide⟩ 0, jOffW, blenW, ?_, ?_⟩
      · rw [hv2_eq, he2_eq, hwt_eq]
        run_proc [cursorAdvanceProc]
        rw [itree_bind_done_of_eq hnl]; dsimp only
        rw [hok_f, hz1, hz2]
        rw [ite_eq_right (by decide)]
        rw [itree_bind_done_of_eq hAddIv]; dsimp only
        rw [itree_bind_done_of_eq hLt]; dsimp only
        rw [ite_eq_right (by simp [hivW'_eq, hlen, hv1])]; rfl
      · refine ⟨by simp [st', hnext]; omega, by simp [st', hnext, hivW'_eq],
          by simp [st', hnext, h0_card], fun hbad => by simp [st', hnext] at hbad; omega⟩

lemma litHeapOk_cursorAdvanceProc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E cursorAdvanceProc := by
  unfold cursorAdvanceProc
  simp only [LitHeapOk, true_and, and_true,
    litHeapOk_of_primFree _ (primFree_nextLeafProc 32 12),
    litHeapOk_of_primFree _ primFree_vec8AddWordProc,
    litHeapOk_of_primFree _ primFree_vec8LtProc,
    litHeapOk_of_primFree _ primFree_addrL1bProc]
  refine ⟨litHeapOk_cursorLoadBucketProc _ ?_,
    litHeapOk_heapLoadStmt 1024 le_1024_1024 _ ?_,
    litHeapOk_cursorLoadBucketProc _ ?_⟩ <;>
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slotsWith,
    mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

theorem heapStatic_cursorAdvanceProc :
    HeapStatic cursorAdvanceProc 285000 1280000 (2 ^ 40) 3072 0 := by
  have h1 := heapStatic_of_procStatic static_nextLeafProc_32_12 (primFree_nextLeafProc 32 12)
  have h2 := heapStatic_cursorLoadBucketProc
  have h3 := heapStatic_of_procStatic static_vec8AddWordProc primFree_vec8AddWordProc
  have h4 := heapStatic_of_procStatic static_vec8LtProc primFree_vec8LtProc
  have h5 := heapStatic_of_procStatic static_addrL1bProc primFree_addrL1bProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cursorAdvanceProc
    simp only [heapLoadStmt, heapWork, static, cond_same'']
    grw [h1.copies, h2.copies, h3.copies, h4.copies, h5.copies]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold cursorAdvanceProc
    simp only [heapLoadStmt, heapWork, static, cond_same'']
    grw [h1.ops, h2.ops, h3.ops, h4.ops, h5.ops]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold cursorAdvanceProc
    generalize cursorLoadBucketProc = clb at h2 ⊢
    simp only [static]
    have := h2.peak; norm_num; omega
  · unfold cursorAdvanceProc
    generalize cursorLoadBucketProc = clb at h2 ⊢
    simp only [static]
    have := h2.stack; omega
  · unfold cursorAdvanceProc
    simp only [h1.ancillas, h2.ancillas, h3.ancillas, h4.ancillas, h5.ancillas, static]
  · unfold cursorAdvanceProc; simp only [static]

/-! ### Part 3: Pass 2b (`flatCursorLeftProc`, Region 5 `tbl3` population) -/

/-- Compute `projRootOfEntry cand + δ` (`148` canonical mod-3329 words). -/
@[expose] proc rootHashLeftProc
    (in cand : vec 1024)
    (in delta : vec 148)
    (var rootH : vec 148)
    using Arity.empty.withCoin.qsig :=
  for k in range 74 do
    rootH[k] := (cand[512 + 34 + k] + delta[k]) % 3329
    rootH[74 + k] := (cand[768 + 34 + k] + delta[74 + k]) % 3329

lemma primFree_rootHashLeftProc : PrimFree rootHashLeftProc := by
  unfold rootHashLeftProc; simp only [PrimFree, true_and]

theorem static_rootHashLeftProc :
    ProcStatic rootHashLeftProc 20000 60000 (2 ^ 16) 256 0 := by
  unfold rootHashLeftProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [static, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    norm_num
  · simp only [static, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    norm_num
  · simp only [static]; omega
  · simp only [static]
  · simp only [static]
  · simp only [static]

lemma den_rootHashLeftProc (cand : MitMEntry) (δ : Fin 2 → Fin 74 → ZMod 3329)
    (out0 : Fin 148 → Crypto.Word) :
    ⟦rootHashLeftProc⟧ (wordsOfEntry cand, wordsOfHash δ, ()) (out0, ()) =
      .done (wordsOfHash (projRootOfEntry cand + δ), ()) := by
  run_proc [rootHashLeftProc]
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  have hgen : ∀ (m : ℕ) (hm : m ≤ 74) (idx : Fin 148),
      Fin.foldl m (fun (a : Fin 148 → Crypto.Word) (k : Fin m) =>
        Function.update
          (Function.update a ⟨k.1, by omega⟩
            ((wordsOfEntry cand ⟨546 + k.1, by omega⟩ + wordsOfHash δ ⟨k.1, by omega⟩) % 3329))
          ⟨74 + k.1, by omega⟩
          ((wordsOfEntry cand ⟨802 + k.1, by omega⟩ + wordsOfHash δ ⟨74 + k.1, by omega⟩) % 3329))
        out0 idx =
      if idx.1 < m ∨ (74 ≤ idx.1 ∧ idx.1 < 74 + m) then
        wordsOfHash (projRootOfEntry cand + δ) idx
      else out0 idx := by
    intro m hm
    induction m with
    | zero => intro idx; simp
    | succ m ih =>
      intro idx
      rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      have h0_eq : (wordsOfEntry cand ⟨546 + m, by omega⟩ + wordsOfHash δ ⟨m, by omega⟩) % 3329 =
          wordsOfHash (projRootOfEntry cand + δ) ⟨m, by omega⟩ := by
        unfold wordsOfEntry wordsOfHash projRootOfEntry
        simp only [show ¬(546 + m < 512) by omega, ↓reduceDIte,
          show (546 + m - 512) / 256 = 0 by omega, show (546 + m - 512) % 256 = 34 + m by omega,
          show m / 74 = 0 by omega, show m % 74 = m by omega,
          show (3329 : Crypto.Word) = 3329#64 from rfl, Pi.add_apply]
        exact wordOfZMod_add_mod _ _
      have h1_eq : (wordsOfEntry cand ⟨802 + m, by omega⟩ + wordsOfHash δ ⟨74 + m, by omega⟩) % 3329 =
          wordsOfHash (projRootOfEntry cand + δ) ⟨74 + m, by omega⟩ := by
        unfold wordsOfEntry wordsOfHash projRootOfEntry
        simp only [show ¬(802 + m < 512) by omega, ↓reduceDIte,
          show (802 + m - 512) / 256 = 1 by omega, show (802 + m - 512) % 256 = 34 + m by omega,
          show (74 + m) / 74 = 1 by omega, show (74 + m) % 74 = m by omega,
          show (3329 : Crypto.Word) = 3329#64 from rfl, Pi.add_apply]
        exact wordOfZMod_add_mod _ _
      by_cases hhi : idx = ⟨74 + m, by omega⟩
      · rw [hhi, Function.update_self, h1_eq]; simp
      · rw [Function.update_of_ne hhi]
        by_cases hlo : idx = ⟨m, by omega⟩
        · rw [hlo, Function.update_self, h0_eq]; simp
        · rw [Function.update_of_ne hlo, ih (by omega) idx]
          have hne1 : idx.1 ≠ 74 + m := fun h => hhi (Fin.ext h)
          have hne0 : idx.1 ≠ m := fun h => hlo (Fin.ext h)
          have hiff : (idx.1 < m ∨ (74 ≤ idx.1 ∧ idx.1 < 74 + m)) ↔
              (idx.1 < m + 1 ∨ (74 ≤ idx.1 ∧ idx.1 < 74 + (m + 1))) := by omega
          simp only [hiff]
  funext idx
  dsimp only [Kind.Val, Shape.Val]
  have h74 := hgen 74 le_rfl idx
  have hcov : idx.1 < 74 ∨ (74 ≤ idx.1 ∧ idx.1 < 74 + 74) := by have := idx.2; omega
  rw [ite_eq_left hcov] at h74
  exact h74

/-- Append `cand` into Region 5 bucket `b3` at `b3Off` under generation `gen3` if `cnt < 8`. -/
@[expose] proc tbl3InsertProc
    (in gen3 : vec 1)
    (in cand : vec 1024)
    (in b3Off : vec 8)
    (var heap : vec HeapSize)
    using Arity.empty.withCoin.qsig :=
  var hdr : vec 2
  var cnt : vec 1
  heapLoadStmt 2 le_2_1024 b3Off heap hdr
  if hdr[0] = gen3[0] then
    cnt[0] := hdr[1]
  else
    cnt[0] := 0
  if cnt[0] < 8 then
    var eOff : vec 8
    var step : vec 1
    for i in range 8 do
      eOff[i] := b3Off[i]
    step[0] := (cnt[0] + 1) * 1024
    vec8AddWordProc step eOff
    heapStoreStmt 1024 le_1024_1024 eOff cand heap
    hdr[0] := gen3[0]
    hdr[1] := cnt[0] + 1
    heapStoreStmt 2 le_2_1024 b3Off hdr heap

set_option maxHeartbeats 800000 in
lemma den_tbl3InsertProc
    (gen2 gen3 : ℕ) (cand : MitMEntry) (b3 : Fin 2 → Fin 74 → Fin 8)
    (b3Off : Fin 8 → Crypto.Word) (hb3Off : natOfWords b3Off = addrTbl3 b3)
    (heap : Fin HeapSize → Crypto.Word)
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ))
    (L1a L1b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry)
    (hT1 : Tbl1Models heap tbl1) (hL1a : L1aModels heap L1a) (hL1b : L1bModels heap L1b)
    (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap tbl3 gen3) :
    let tbl3' := if (tbl3 b3).length < paramK3 then Function.update tbl3 b3 (tbl3 b3 ++ [cand]) else tbl3
    ∃ heap',
      ⟦tbl3InsertProc⟧ (fun _ => BitVec.ofNat 64 gen3, wordsOfEntry cand, b3Off, ()) (heap, ()) =
        .done (heap', ()) ∧
      Tbl1Models heap' tbl1 ∧ L1aModels heap' L1a ∧ L1bModels heap' L1b ∧
      Tbl2Models heap' tbl2 gen2 ∧ Tbl3Models heap' tbl3' gen3 := by
  intro tbl3'
  have hLoad3 := den_heapLoadStmt 2 le_2_1024 b3Off heap (fun _ => 0)
  have hb3_lt459 : addrTbl3 b3 < 2 ^ 459 := by have := addrTbl3_end_lt b3; omega
  have hm3 : mask459 b3Off = addrTbl3 b3 := by
    rw [mask459_eq_of_lt b3Off (by rw [hb3Off]; exact hb3_lt459), hb3Off]
  have hload_hdr : heapReadWords 2 le_2_1024 heap b3Off =
      fun k : Fin 2 => heap ⟨addrTbl3 b3 + k.1, addrTbl3_lt_heap b3 k.1 (by have := k.2; omega)⟩ := by
    funext k; unfold heapReadWords; exact congrArg heap (Fin.ext (by dsimp; rw [hm3]))
  have hhdr0 : heapReadWords 2 le_2_1024 heap b3Off 0 = heap ⟨addrTbl3 b3, addrTbl3_lt_heap0 b3⟩ := by
    rw [hload_hdr]; exact congrArg heap (Fin.ext (by dsimp))
  have hhdr1 : heapReadWords 2 le_2_1024 heap b3Off 1 =
      heap ⟨addrTbl3 b3 + 1, addrTbl3_lt_heap b3 1 (by omega)⟩ := by
    rw [hload_hdr]; rfl
  have hcnt_eq :
      (if heapReadWords 2 le_2_1024 heap b3Off 0 = BitVec.ofNat 64 gen3 then
        heapReadWords 2 le_2_1024 heap b3Off 1 else 0#64) =
      BitVec.ofNat 64 (tbl3 b3).length := by
    rw [hhdr0, hhdr1]
    by_cases hnil : tbl3 b3 = []
    · rw [ite_eq_right (hT3.nil_ne b3 hnil), hnil]; rfl
    · rw [ite_eq_left (hT3.ne_gen b3 hnil), hT3.ne_cnt b3 hnil]
  have hcnt_le : (tbl3 b3).length ≤ paramK3 := hT3.len_le b3
  have hcnt_toNat : (BitVec.ofNat 64 (tbl3 b3).length).toNat = (tbl3 b3).length := by
    rw [BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl,
      Nat.mod_eq_of_lt (by unfold paramK3 at hcnt_le; omega)]
  have hcnt_lt_iff : (BitVec.ofNat 64 (tbl3 b3).length < (8 : Crypto.Word)) ↔
      (tbl3 b3).length < paramK3 := by
    rw [BitVec.lt_def, hcnt_toNat]; rfl
  have hcnt_upd : ∀ {α : Type} (rest : α),
      (if heapReadWords 2 le_2_1024 heap b3Off ⟨0, by decide⟩ = BitVec.ofNat 64 gen3 then
        (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩
          (heapReadWords 2 le_2_1024 heap b3Off ⟨1, by decide⟩), rest)
      else (fun _ : Fin 1 => (0 : Crypto.Word), rest)).1 =
      fun _ => BitVec.ofNat 64 (tbl3 b3).length := by
    intro α rest; funext k; fin_cases k
    by_cases hge : heapReadWords 2 le_2_1024 heap b3Off 0 = BitVec.ofNat 64 gen3
    · simp only [Fin.mk_zero, Fin.mk_one, hge, ↓reduceIte, Function.update_self] at hcnt_eq ⊢; exact hcnt_eq
    · simp only [Fin.mk_zero, hge, ↓reduceIte] at hcnt_eq ⊢; exact hcnt_eq
  have hcnt_snd : ∀ {α : Type} (rest : α),
      (if heapReadWords 2 le_2_1024 heap b3Off ⟨0, by decide⟩ = BitVec.ofNat 64 gen3 then
        (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩
          (heapReadWords 2 le_2_1024 heap b3Off ⟨1, by decide⟩), rest)
      else (fun _ : Fin 1 => (0 : Crypto.Word), rest)).2 = rest := by
    intro α rest; split_ifs <;> rfl
  by_cases hk3 : (tbl3 b3).length < paramK3
  · have hstep_toNat : (((BitVec.ofNat 64 (tbl3 b3).length + 1#64) * 1024#64 : Crypto.Word)).toNat =
        1024 + 1024 * (tbl3 b3).length := by
      rw [BitVec.toNat_mul, BitVec.toNat_add, hcnt_toNat,
        show (1#64 : Crypto.Word).toNat = 1 by decide,
        show (1024#64 : Crypto.Word).toNat = 1024 by decide,
        show 2 ^ wordBits = 2 ^ 64 from rfl]
      unfold paramK3 at hk3
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; ring
    let stepW : Fin 1 → Crypto.Word :=
      Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩
        ((BitVec.ofNat 64 (tbl3 b3).length + 1#64) * 1024#64)
    obtain ⟨eOff, hAddEOff, hAddEOffVal⟩ := den_vec8AddWordProc stepW b3Off
    have heOff_eq : natOfWords eOff = addrTbl3 b3 + (1024 + 1024 * (tbl3 b3).length) := by
      have hs0 : (stepW 0).toNat = 1024 + 1024 * (tbl3 b3).length := by
        simp only [stepW, Fin.mk_zero, Function.update_self]; exact hstep_toNat
      have hlt512 : addrTbl3 b3 + (1024 + 1024 * (tbl3 b3).length) < 2 ^ 512 := by
        have h1 := addrTbl3_end_lt b3
        have h2 : (2 ^ 459 : ℕ) < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
        unfold paramK3 at hk3; omega
      rw [hAddEOffVal, hb3Off, hs0, Nat.mod_eq_of_lt hlt512]
    let hdrW : Fin 2 → Crypto.Word :=
      Function.update (Function.update (heapReadWords 2 le_2_1024 heap b3Off) ⟨0, by decide⟩ (BitVec.ofNat 64 gen3))
        ⟨1, by decide⟩ (BitVec.ofNat 64 (tbl3 b3).length + 1#64)
    have hhdrW0 : hdrW 0 = BitVec.ofNat 64 gen3 := by simp [hdrW]
    have hhdrW1 : hdrW 1 = BitVec.ofNat 64 ((tbl3 b3).length + 1) := by
      simp only [hdrW, Fin.mk_one, Function.update_self]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hcnt_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show 2 ^ wordBits = 2 ^ 64 from rfl]
      unfold paramK3 at hk3; omega
    obtain ⟨hT1', hL1a', hL1b', hT2', hT3'⟩ :=
      tbl3Models_append hT1 hL1a hL1b hT2 hT3 b3 cand hk3 eOff b3Off hdrW heOff_eq hb3Off hhdrW0 hhdrW1
    have hStore1 := den_heapStoreStmt 1024 le_1024_1024 eOff (wordsOfEntry cand) heap
    have hStore2 := den_heapStoreStmt 2 le_2_1024 b3Off hdrW (heapWriteWords 1024 heap eOff (wordsOfEntry cand))
    refine ⟨heapWriteWords 2 (heapWriteWords 1024 heap eOff (wordsOfEntry cand)) b3Off hdrW,
      ?_, hT1', hL1a', hL1b', hT2', by dsimp only [tbl3']; rw [ite_eq_left hk3]; exact hT3'⟩
    run_proc [tbl3InsertProc]
    rw [itree_bind_done_of_eq hLoad3]; dsimp only
    simp only [bv_xor_eq_zero_iff, hcnt_upd, hcnt_snd]
    rw [ite_eq_left (hcnt_lt_iff.2 hk3)]
    simp only [show (1 : Crypto.Word) = 1#64 from rfl, show (1024 : Crypto.Word) = 1024#64 from rfl]
    rw [itree_bind_done_of_eq hAddEOff]; dsimp only
    rw [itree_bind_done_of_eq hStore1]; dsimp only
    rw [itree_map_done_of_eq hStore2]; rfl
  · refine ⟨heap, ?_, hT1, hL1a, hL1b, hT2, by dsimp only [tbl3']; rw [ite_eq_right hk3]; exact hT3⟩
    run_proc [tbl3InsertProc]
    rw [itree_bind_done_of_eq hLoad3]; dsimp only
    simp only [bv_xor_eq_zero_iff, hcnt_upd, hcnt_snd]
    rw [ite_eq_right (mt hcnt_lt_iff.1 hk3)]
    dsimp only [ITree.map]; split_ifs <;> rfl

lemma litHeapOk_tbl3InsertProc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E tbl3InsertProc := by
  unfold tbl3InsertProc
  simp only [LitHeapOk, true_and, and_true,
    litHeapOk_of_primFree _ primFree_vec8AddWordProc]
  refine ⟨litHeapOk_heapLoadStmt 2 le_2_1024 _ ?_,
    litHeapOk_heapStoreStmt 1024 le_1024_1024 _ ?_,
    litHeapOk_heapStoreStmt 2 le_2_1024 _ ?_⟩ <;>
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slotsWith,
    mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

theorem heapStatic_tbl3InsertProc :
    HeapStatic tbl3InsertProc 5000 10000 (2 ^ 20) 2048 0 := by
  have h1 := heapStatic_of_procStatic static_vec8AddWordProc primFree_vec8AddWordProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold tbl3InsertProc
    simp only [heapLoadStmt, heapStoreStmt, heapWork, static, cond_same'']
    grw [h1.copies]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold tbl3InsertProc
    simp only [heapLoadStmt, heapStoreStmt, heapWork, static, cond_same'']
    grw [h1.ops]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold tbl3InsertProc; simp only [static]; norm_num
  · unfold tbl3InsertProc; simp only [static]; decide
  · unfold tbl3InsertProc; simp only [h1.ancillas, static]
  · unfold tbl3InsertProc; simp only [static]

/-- Emit branch of Pass 2b: loads `v1 = tbl2[b2][j]`, increments `j` and `jOff`, computes
`cand = v1 + v2` and `b3 = bucket8Vec (projRootOfEntry cand + δ)`, and calls `tbl3InsertProc`. -/
@[expose] proc flatCursorLeftEmitProc
    (in delta : vec 148)
    (in gen3 : vec 1)
    (in v2 : vec 1024)
    (var heap : vec HeapSize)
    (var j : vec 1)
    (var jOff : vec 8)
    using Arity.empty.withCoin.qsig :=
  var v1 : vec 1024
  var cand : vec 1024
  var rootH : vec 148
  var b3Off : vec 8
  var c1024 : vec 1
  heapLoadStmt 1024 le_1024_1024 jOff heap v1
  j[0] := j[0] + 1
  c1024[0] := 1024
  vec8AddWordProc c1024 jOff
  addEntryProc v1 v2 cand
  rootHashLeftProc cand delta rootH
  addrTbl3Proc rootH b3Off
  tbl3InsertProc gen3 cand b3Off heap

set_option maxHeartbeats 800000 in
lemma den_flatCursorLeftEmitProc
    (δ : Fin 2 → Fin 74 → ZMod 3329) (gen2 gen3 : ℕ)
    (v2 : MitMEntry)
    (heap : Fin HeapSize → Crypto.Word)
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ))
    (L1a L1b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry)
    (hT1 : Tbl1Models heap tbl1) (hL1a : L1aModels heap L1a) (hL1b : L1bModels heap L1b)
    (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap tbl3 gen3)
    (b2 : Fin 2 → Fin 16 → ZMod 3329)
    (jNat : ℕ) (hj : jNat < (tbl2 b2).length)
    (jW : Fin 1 → Crypto.Word) (hjW : jW 0 = BitVec.ofNat 64 jNat)
    (jOffW : Fin 8 → Crypto.Word) (hjOff : natOfWords jOffW = addrTbl2 b2 + (1024 + 1024 * jNat)) :
    let v1 := (tbl2 b2)[jNat]
    let tbl3' := emitLeftTbl3 δ v1 v2 tbl3
    ∃ heap' jW' jOff',
      ⟦flatCursorLeftEmitProc⟧ (wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, wordsOfEntry v2, ())
        (heap, jW, jOffW, ()) = .done (heap', jW', jOff', ()) ∧
      Tbl1Models heap' tbl1 ∧ L1aModels heap' L1a ∧ L1bModels heap' L1b ∧
      Tbl2Models heap' tbl2 gen2 ∧ Tbl3Models heap' tbl3' gen3 ∧
      jW' 0 = BitVec.ofNat 64 (jNat + 1) ∧
      natOfWords jOff' = addrTbl2 b2 + (1024 + 1024 * (jNat + 1)) := by
  intro v1 tbl3'
  set cand := addEntry v1 v2
  set b3 := bucket8Vec (projRootOfEntry cand + δ)
  have hblen_le : (tbl2 b2).length ≤ paramK2 := hT2.len_le b2
  have hb2_ne : tbl2 b2 ≠ [] := by intro h0; rw [h0] at hj; simp at hj
  have hj_toNat : (jW 0).toNat = jNat := by
    rw [hjW, BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl,
      Nat.mod_eq_of_lt (by unfold paramK2 at hblen_le; omega)]
  have hjOff_lt459 : addrTbl2 b2 + (1024 + 1024 * jNat) < 2 ^ 459 := by
    have h1 := addrTbl2_end_lt b2; have h2 := baseTbl3_lt_bound459
    have h3 : 1024 + 1024 * jNat < 2 ^ 59 := by
      have hpow : 1024 * (paramK2 + 1) ≤ 2 ^ 59 := by unfold paramK2; norm_num
      omega
    omega
  have hmj : mask459 jOffW = addrTbl2 b2 + (1024 + 1024 * jNat) := by
    rw [mask459_eq_of_lt jOffW (by rw [hjOff]; exact hjOff_lt459), hjOff]
  have hread_v1 : heapReadWords 1024 le_1024_1024 heap jOffW = wordsOfEntry v1 := by
    funext k; unfold heapReadWords
    exact (congrArg heap (Fin.ext (by dsimp; rw [hmj]; omega))).trans
      (hT2.ne_entry b2 hb2_ne jNat hj k)
  have hLoadV1 := den_heapLoadStmt 1024 le_1024_1024 jOffW heap (fun _ => 0)
  let c1024W : Fin 1 → Crypto.Word := Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1024#64
  obtain ⟨jOff', hAddJOff, hAddJOffVal⟩ := den_vec8AddWordProc c1024W jOffW
  have hjOff'_eq : natOfWords jOff' = addrTbl2 b2 + (1024 + 1024 * (jNat + 1)) := by
    have hc : (c1024W 0).toNat = 1024 := by decide
    have hlt512 : addrTbl2 b2 + (1024 + 1024 * jNat) + 1024 < 2 ^ 512 := by
      have h1 : (2 ^ 459 : ℕ) < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
      omega
    rw [hAddJOffVal, hjOff, hc, Nat.mod_eq_of_lt hlt512]; ring
  have hjW'_eq : (Function.update jW ⟨0, by decide⟩ (jW ⟨0, by decide⟩ + 1)) 0 =
      BitVec.ofNat 64 (jNat + 1) := by
    simp only [Fin.mk_zero, Function.update_self]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hj_toNat, show (1 : Crypto.Word).toNat = 1 by decide,
      BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl,
      Nat.mod_eq_of_lt (by unfold paramK2 at hblen_le; omega)]
  have hAddE := den_addEntryProc v1 v2 (fun _ => 0)
  have hRootH := den_rootHashLeftProc cand δ (fun _ => 0)
  obtain ⟨b3Off, hAddr3, hAddr3Val⟩ := den_addrTbl3Proc (projRootOfEntry cand + δ) (fun _ => 0)
  obtain ⟨heap', hIns, hT1', hL1a', hL1b', hT2', hT3'⟩ :=
    den_tbl3InsertProc gen2 gen3 cand b3 b3Off hAddr3Val heap tbl1 L1a L1b tbl2 tbl3
      hT1 hL1a hL1b hT2 hT3
  refine ⟨heap', Function.update jW ⟨0, by decide⟩ (jW ⟨0, by decide⟩ + 1), jOff',
    ?_, hT1', hL1a', hL1b', hT2', hT3', hjW'_eq, hjOff'_eq⟩
  run_proc [flatCursorLeftEmitProc]
  rw [itree_bind_done_of_eq hLoadV1]; dsimp only
  rw [hread_v1]
  have hAddJOff' : ⟦vec8AddWordProc⟧ (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1024, ()) (jOffW, ()) =
      .done (jOff', ()) := hAddJOff
  rw [itree_bind_done_of_eq hAddJOff']; dsimp only
  rw [itree_bind_done_of_eq hAddE]; dsimp only
  rw [itree_bind_done_of_eq hRootH]; dsimp only
  rw [itree_bind_done_of_eq hAddr3]; dsimp only
  rw [itree_map_done_of_eq hIns]

lemma litHeapOk_flatCursorLeftEmitProc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E flatCursorLeftEmitProc := by
  unfold flatCursorLeftEmitProc
  simp only [LitHeapOk, true_and,
    litHeapOk_of_primFree _ primFree_vec8AddWordProc,
    litHeapOk_of_primFree _ primFree_addEntryProc,
    litHeapOk_of_primFree _ primFree_rootHashLeftProc,
    litHeapOk_of_primFree _ primFree_addrTbl3Proc]
  refine ⟨litHeapOk_heapLoadStmt 1024 le_1024_1024 _ ?_,
    litHeapOk_tbl3InsertProc _ ?_⟩ <;>
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slotsWith,
    mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

theorem heapStatic_flatCursorLeftEmitProc :
    HeapStatic flatCursorLeftEmitProc 120000 650000 (2 ^ 40) 5120 0 := by
  have h2 := heapStatic_of_procStatic static_vec8AddWordProc primFree_vec8AddWordProc
  have h3 := heapStatic_of_procStatic static_addEntryProc primFree_addEntryProc
  have h4 := heapStatic_of_procStatic static_rootHashLeftProc primFree_rootHashLeftProc
  have h5 := heapStatic_of_procStatic static_addrTbl3Proc primFree_addrTbl3Proc
  have h6 := heapStatic_tbl3InsertProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold flatCursorLeftEmitProc
    simp only [heapLoadStmt, heapWork, static, cond_same'']
    grw [h2.copies, h3.copies, h4.copies, h5.copies, h6.copies]
    simp only [← Nat.cast_add, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold flatCursorLeftEmitProc
    simp only [heapLoadStmt, heapWork, static, cond_same'']
    grw [h2.ops, h3.ops, h4.ops, h5.ops, h6.ops]
    simp only [← Nat.cast_add, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold flatCursorLeftEmitProc
    generalize tbl3InsertProc = ins at h6 ⊢
    generalize addEntryProc = ae at h3 ⊢
    generalize addrTbl3Proc = a3 at h5 ⊢
    simp only [static]
    have := h6.peak; have := h3.peak; have := h5.peak; norm_num; omega
  · unfold flatCursorLeftEmitProc
    generalize tbl3InsertProc = ins at h6 ⊢
    generalize addEntryProc = ae at h3 ⊢
    generalize addrTbl3Proc = a3 at h5 ⊢
    simp only [static]
    have := h6.stack; have := h3.stack; have := h5.stack; omega
  · unfold flatCursorLeftEmitProc
    simp only [h2.ancillas, h3.ancillas, h4.ancillas, h5.ancillas, h6.ancillas, static]
  · unfold flatCursorLeftEmitProc; simp only [static]

/-- Single tick of Pass 2b (`flatCursorLeftProc`). -/
@[expose] proc flatCursorLeftStepProc
    (in lenL1b : vec 8)
    (in r2 : vec 32)
    (in gen2 : vec 1)
    (in delta : vec 148)
    (in gen3 : vec 1)
    (var heap : vec HeapSize)
    (var iv : vec 8)
    (var v2 : vec 1024)
    (var e2 : vec 32)
    (var wt : vec 1)
    (var j : vec 1)
    (var jOff : vec 8)
    (var blen : vec 1)
    using Arity.empty.withCoin.qsig :=
  var lt : vec 1
  vec8LtProc iv lenL1b lt
  if lt[0] ≠ 0 then
    if j[0] < blen[0] then
      flatCursorLeftEmitProc delta gen3 v2 heap j jOff
    else
      cursorAdvanceProc lenL1b r2 gen2 heap iv v2 e2 wt j jOff blen

/-- Inner 4-loop block of Pass 2b: runs `(2^56)^4 = 2^224` ticks of `flatCursorLeftStepProc`. -/
@[expose] proc flatCursorLeftLoop4Proc
    (in lenL1b : vec 8)
    (in r2 : vec 32)
    (in gen2 : vec 1)
    (in delta : vec 148)
    (in gen3 : vec 1)
    (var heap : vec HeapSize)
    (var iv : vec 8)
    (var v2 : vec 1024)
    (var e2 : vec 32)
    (var wt : vec 1)
    (var j : vec 1)
    (var jOff : vec 8)
    (var blen : vec 1)
    using Arity.empty.withCoin.qsig :=
  for _ in range (2 ^ 56) do
    for _ in range (2 ^ 56) do
      for _ in range (2 ^ 56) do
        for _ in range (2 ^ 56) do
          flatCursorLeftStepProc lenL1b r2 gen2 delta gen3 heap iv v2 e2 wt j jOff blen

/-- Outer 4-loop block of Pass 2b: runs `2^55 * (2^56)^3 = 2^223` calls to `flatCursorLeftLoop4Proc`
(total `2^223 * 2^224 = 2^447 = paramCap2` ticks). -/
@[expose] proc flatCursorLeftLoopOuterProc
    (in lenL1b : vec 8)
    (in r2 : vec 32)
    (in gen2 : vec 1)
    (in delta : vec 148)
    (in gen3 : vec 1)
    (var heap : vec HeapSize)
    (var iv : vec 8)
    (var v2 : vec 1024)
    (var e2 : vec 32)
    (var wt : vec 1)
    (var j : vec 1)
    (var jOff : vec 8)
    (var blen : vec 1)
    using Arity.empty.withCoin.qsig :=
  for _ in range (2 ^ 55) do
    for _ in range (2 ^ 56) do
      for _ in range (2 ^ 56) do
        for _ in range (2 ^ 56) do
          flatCursorLeftLoop4Proc lenL1b r2 gen2 delta gen3 heap iv v2 e2 wt j jOff blen

/-- Pass 2b (`flatCursorLeftProc`): initializes the cached cursor and runs `flatCursorLeftLoopOuterProc`,
populating Region 5 (`tbl3`) with `runFlatCursor paramCap2 L1b tbl2 r2 (emitLeftTbl3 δ) tbl3`. -/
@[expose] proc flatCursorLeftProc
    (in lenL1b : vec 8)
    (in r2 : vec 32)
    (in gen2 : vec 1)
    (in delta : vec 148)
    (in gen3 : vec 1)
    (var heap : vec HeapSize)
    using Arity.empty.withCoin.qsig :=
  var iv : vec 8
  var v2 : vec 1024
  var e2 : vec 32
  var wt : vec 1
  var j : vec 1
  var jOff : vec 8
  var blen : vec 1
  var lt0 : vec 1
  vec8LtProc iv lenL1b lt0
  if lt0[0] ≠ 0 then
    var vOff0 : vec 8
    addrL1bProc iv vOff0
    heapLoadStmt 1024 le_1024_1024 vOff0 heap v2
    cursorLoadBucketProc r2 gen2 v2 e2 heap jOff blen
  flatCursorLeftLoopOuterProc lenL1b r2 gen2 delta gen3 heap iv v2 e2 wt j jOff blen

set_option maxHeartbeats 800000 in
lemma den_flatCursorLeftStepProc
    (lenL1bW : Fin 8 → Crypto.Word) (r2 : Fin 2 → Fin 16 → ZMod 3329) (gen2 : ℕ)
    (δ : Fin 2 → Fin 74 → ZMod 3329) (gen3 : ℕ)
    (heap : Fin HeapSize → Crypto.Word)
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ))
    (L1a L1b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (st : CursorState ((Fin 2 → Fin 74 → Fin 8) → List MitMEntry))
    (hT1 : Tbl1Models heap tbl1) (hL1a : L1aModels heap L1a) (hL1b : L1bModels heap L1b)
    (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap st.acc gen3)
    (hlen : natOfWords lenL1bW = L1b.length)
    (ivW : Fin 8 → Crypto.Word) (v2W : Fin 1024 → Crypto.Word)
    (e2W : Fin 32 → Crypto.Word) (wtW : Fin 1 → Crypto.Word)
    (jW : Fin 1 → Crypto.Word) (jOffW : Fin 8 → Crypto.Word) (blenW : Fin 1 → Crypto.Word)
    (hinv : CursorCacheInv L1b tbl2 r2 st ivW v2W e2W wtW jW jOffW blenW) :
    let st' := flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ) st
    ∃ heap' ivW' v2W' e2W' wtW' jW' jOffW' blenW',
      ⟦flatCursorLeftStepProc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
        wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
        (heap, ivW, v2W, e2W, wtW, jW, jOffW, blenW, ()) =
        .done (heap', ivW', v2W', e2W', wtW', jW', jOffW', blenW', ()) ∧
      Tbl1Models heap' tbl1 ∧ L1aModels heap' L1a ∧ L1bModels heap' L1b ∧
      Tbl2Models heap' tbl2 gen2 ∧ Tbl3Models heap' st'.acc gen3 ∧
      CursorCacheInv L1b tbl2 r2 st' ivW' v2W' e2W' wtW' jW' jOffW' blenW' := by
  intro st'
  have hLt := den_vec8LtProc ivW lenL1bW (fun _ => 0)
  by_cases hv : st.i_v < L1b.length
  · obtain ⟨hv2_eq, he2_eq, hwt_eq, hj_le, hjW_eq, hblenW_eq, hjOff_eq⟩ := hinv.active hv
    set v2 := L1b[st.i_v]
    set e2 := (leafAt 32 12 st.i_e).1
    set b2 := r2 - h2OfEntry v2 e2
    have hblen_le : (tbl2 b2).length ≤ paramK2 := hT2.len_le b2
    have hj_toNat : (jW 0).toNat = st.j := by
      rw [hjW_eq, BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl,
        Nat.mod_eq_of_lt (by unfold paramK2 at hblen_le; omega)]
    have hblen_toNat : (blenW 0).toNat = (tbl2 b2).length := by
      rw [hblenW_eq, BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl,
        Nat.mod_eq_of_lt (by unfold paramK2 at hblen_le; omega)]
    have hj_lt_iff : (jW 0 < blenW 0) ↔ st.j < (tbl2 b2).length := by
      rw [BitVec.lt_def, hj_toNat, hblen_toNat]
    by_cases hj : st.j < (tbl2 b2).length
    · obtain ⟨heap', jW', jOff', hEmit, hT1', hL1a', hL1b', hT2', hT3', hjW'_eq, hjOff'_eq⟩ :=
        den_flatCursorLeftEmitProc δ gen2 gen3 v2 heap tbl1 L1a L1b tbl2 st.acc
          hT1 hL1a hL1b hT2 hT3 b2 st.j hj jW hjW_eq jOffW hjOff_eq
      have hst'_eq : st' = ⟨st.i_v, st.i_e, st.j + 1, emitLeftTbl3 δ (tbl2 b2)[st.j] v2 st.acc⟩ := by
        dsimp only [st', flatCursorStep]; simp only [hv, ↓reduceDIte]; exact dif_pos hj
      have hcache' : CursorCacheInv L1b tbl2 r2 st' ivW v2W e2W wtW jW' jOff' blenW := by
        rw [hst'_eq]
        exact ⟨hinv.iv_le, hinv.iv_eq, hinv.ie_lt, fun _ =>
          ⟨hv2_eq, he2_eq, hwt_eq, Nat.succ_le_of_lt hj, hjW'_eq, hblenW_eq, hjOff'_eq⟩⟩
      refine ⟨heap', ivW, v2W, e2W, wtW, jW', jOff', blenW, ?_, hT1', hL1a', hL1b', hT2',
        by rw [hst'_eq]; exact hT3', hcache'⟩
      run_proc [flatCursorLeftStepProc]
      rw [itree_bind_done_of_eq hLt]; dsimp only
      rw [ite_eq_left (by simp [hinv.iv_eq, hlen, hv])]
      rw [ite_eq_left (by simpa only [Fin.mk_zero] using hj_lt_iff.2 hj)]
      rw [hv2_eq, itree_map_done_of_eq hEmit]; rfl
    · obtain ⟨ivW', v2W', e2W', wtW', jW', jOffW', blenW', hAdv, hcache'⟩ :=
        den_cursorAdvanceProc lenL1bW r2 gen2 heap L1b tbl2 hL1b hT2 hlen st hv
          ivW v2W e2W wtW jW jOffW blenW hinv
      have hst'_eq : st' = if st.i_e + 1 < eLeaf32.card then ⟨st.i_v, st.i_e + 1, 0, st.acc⟩
          else ⟨st.i_v + 1, 0, 0, st.acc⟩ := by
        dsimp only [st', flatCursorStep]; simp only [hv, ↓reduceDIte]; exact dif_neg hj
      refine ⟨heap, ivW', v2W', e2W', wtW', jW', jOffW', blenW', ?_, hT1, hL1a, hL1b, hT2,
        by rw [hst'_eq]; split_ifs <;> exact hT3, by rw [hst'_eq]; exact hcache'⟩
      run_proc [flatCursorLeftStepProc]
      rw [itree_bind_done_of_eq hLt]; dsimp only
      rw [ite_eq_left (by simp [hinv.iv_eq, hlen, hv])]
      rw [ite_eq_right (by simpa only [Fin.mk_zero] using mt hj_lt_iff.1 hj)]
      rw [itree_map_done_of_eq hAdv]; rfl
  · have hst'_eq : st' = st := by dsimp only [st', flatCursorStep]; simp only [hv, ↓reduceDIte]
    refine ⟨heap, ivW, v2W, e2W, wtW, jW, jOffW, blenW, ?_, hT1, hL1a, hL1b, hT2,
      by rw [hst'_eq]; exact hT3, by rw [hst'_eq]; exact hinv⟩
    run_proc [flatCursorLeftStepProc]
    rw [itree_bind_done_of_eq hLt]; dsimp only
    rw [ite_eq_right (by simp [hinv.iv_eq, hlen, hv])]; rfl

set_option maxHeartbeats 800000 in
lemma den_flatCursorLeftLoop4Proc
    (lenL1bW : Fin 8 → Crypto.Word) (r2 : Fin 2 → Fin 16 → ZMod 3329) (gen2 : ℕ)
    (δ : Fin 2 → Fin 74 → ZMod 3329) (gen3 : ℕ)
    (heap : Fin HeapSize → Crypto.Word)
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ))
    (L1a L1b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (st : CursorState ((Fin 2 → Fin 74 → Fin 8) → List MitMEntry))
    (hT1 : Tbl1Models heap tbl1) (hL1a : L1aModels heap L1a) (hL1b : L1bModels heap L1b)
    (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap st.acc gen3)
    (hlen : natOfWords lenL1bW = L1b.length)
    (ivW : Fin 8 → Crypto.Word) (v2W : Fin 1024 → Crypto.Word)
    (e2W : Fin 32 → Crypto.Word) (wtW : Fin 1 → Crypto.Word)
    (jW : Fin 1 → Crypto.Word) (jOffW : Fin 8 → Crypto.Word) (blenW : Fin 1 → Crypto.Word)
    (hinv : CursorCacheInv L1b tbl2 r2 st ivW v2W e2W wtW jW jOffW blenW)
    (N : ℕ) (hN : N = 2 ^ 224) :
    ∃ heap' ivW' v2W' e2W' wtW' jW' jOffW' blenW',
      ⟦flatCursorLeftLoop4Proc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
        wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
        (heap, ivW, v2W, e2W, wtW, jW, jOffW, blenW, ()) =
        .done (heap', ivW', v2W', e2W', wtW', jW', jOffW', blenW', ()) ∧
      Tbl1Models heap' tbl1 ∧ L1aModels heap' L1a ∧ L1bModels heap' L1b ∧
      Tbl2Models heap' tbl2 gen2 ∧
      Tbl3Models heap' (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) N st).acc gen3 ∧
      CursorCacheInv L1b tbl2 r2 (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) N st)
        ivW' v2W' e2W' wtW' jW' jOffW' blenW' := by
  let RState := (Fin HeapSize → Crypto.Word) × (Fin 8 → Crypto.Word) × (Fin 1024 → Crypto.Word) ×
    (Fin 32 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) ×
    (Fin 8 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit
  let Inv (k : ℕ) (x : RState) : Prop :=
    Tbl1Models x.1 tbl1 ∧ L1aModels x.1 L1a ∧ L1bModels x.1 L1b ∧
    Tbl2Models x.1 tbl2 gen2 ∧
    Tbl3Models x.1 (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) k st).acc gen3 ∧
    CursorCacheInv L1b tbl2 r2 (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) k st)
      x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1
  have hstep : ∀ k < N, ∀ x : RState, Inv k x →
      ∃ x' : RState,
        ⟦flatCursorLeftStepProc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
          wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
          (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
           x.2.2.2.2.2.2.2.1, ()) = .done x' ∧ Inv (k + 1) x' := by
    intro k _ x ⟨h1, h2, h3, h4, h5, hc⟩
    obtain ⟨hp', iv', v2', e2', wt', j', jOff', blen', hden, h1', h2', h3', h4', h5', hc'⟩ :=
      den_flatCursorLeftStepProc lenL1bW r2 gen2 δ gen3 x.1 tbl1 L1a L1b tbl2
        (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) k st)
        h1 h2 h3 h4 h5 hlen x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
        x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 hc
    have hiter : Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) (k + 1) st =
        flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)
          (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) k st) :=
      Function.iterate_succ_apply' _ k _
    exact ⟨(hp', iv', v2', e2', wt', j', jOff', blen', ()), hden, h1', h2', h3', h4',
      by rw [hiter]; exact h5', by rw [hiter]; exact hc'⟩
  obtain ⟨x', hloop, hinv'⟩ := forM_nest4_56_inv N hN
    (fun w' : RState =>
      ⟦flatCursorLeftStepProc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
        wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
        (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, w'.2.2.2.2.2.1, w'.2.2.2.2.2.2.1,
         w'.2.2.2.2.2.2.2.1, ()))
    Inv hstep
    (x0 := (heap, ivW, v2W, e2W, wtW, jW, jOffW, blenW, ()))
    ⟨hT1, hL1a, hL1b, hT2, hT3, hinv⟩
  refine ⟨x'.1, x'.2.1, x'.2.2.1, x'.2.2.2.1, x'.2.2.2.2.1, x'.2.2.2.2.2.1, x'.2.2.2.2.2.2.1, x'.2.2.2.2.2.2.2.1, ?_,
    hinv'.1, hinv'.2.1, hinv'.2.2.1, hinv'.2.2.2.1, hinv'.2.2.2.2.1, hinv'.2.2.2.2.2⟩
  run_proc [flatCursorLeftLoop4Proc]
  generalize (⟦flatCursorLeftStepProc⟧ : _) = stepDen at hloop ⊢
  refine forM_congr_eq (fun _ x1 => ?_) rfl hloop
  rw [itree_map_id_of_eq (fun ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩ => by cases x1.2.2.2.2.2.2.2.2; rfl)]
  refine forM_congr_eq (fun _ x2 => ?_) (by rcases x1 with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
  rw [itree_map_id_of_eq (fun ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩ => by cases x2.2.2.2.2.2.2.2.2; rfl)]
  refine forM_congr_eq (fun _ x3 => ?_) (by rcases x2 with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
  rw [itree_map_id_of_eq (fun ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩ => by cases x3.2.2.2.2.2.2.2.2; rfl)]
  refine forM_congr_eq (fun _ x4 => ?_) (by rcases x3 with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
  rw [itree_map_id_of_eq (fun ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩ => by cases x4.2.2.2.2.2.2.2.2; rfl)]

set_option maxHeartbeats 800000 in
lemma den_flatCursorLeftLoopOuterProc
    (lenL1bW : Fin 8 → Crypto.Word) (r2 : Fin 2 → Fin 16 → ZMod 3329) (gen2 : ℕ)
    (δ : Fin 2 → Fin 74 → ZMod 3329) (gen3 : ℕ)
    (heap : Fin HeapSize → Crypto.Word)
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ))
    (L1a L1b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (st : CursorState ((Fin 2 → Fin 74 → Fin 8) → List MitMEntry))
    (hT1 : Tbl1Models heap tbl1) (hL1a : L1aModels heap L1a) (hL1b : L1bModels heap L1b)
    (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap st.acc gen3)
    (hlen : natOfWords lenL1bW = L1b.length)
    (ivW : Fin 8 → Crypto.Word) (v2W : Fin 1024 → Crypto.Word)
    (e2W : Fin 32 → Crypto.Word) (wtW : Fin 1 → Crypto.Word)
    (jW : Fin 1 → Crypto.Word) (jOffW : Fin 8 → Crypto.Word) (blenW : Fin 1 → Crypto.Word)
    (hinv : CursorCacheInv L1b tbl2 r2 st ivW v2W e2W wtW jW jOffW blenW) :
    ∃ heap' ivW' v2W' e2W' wtW' jW' jOffW' blenW',
      ⟦flatCursorLeftLoopOuterProc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
        wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
        (heap, ivW, v2W, e2W, wtW, jW, jOffW, blenW, ()) =
        .done (heap', ivW', v2W', e2W', wtW', jW', jOffW', blenW', ()) ∧
      Tbl1Models heap' tbl1 ∧ L1aModels heap' L1a ∧ L1bModels heap' L1b ∧
      Tbl2Models heap' tbl2 gen2 ∧
      Tbl3Models heap' (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) paramCap2 st).acc gen3 ∧
      CursorCacheInv L1b tbl2 r2 (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) paramCap2 st)
        ivW' v2W' e2W' wtW' jW' jOffW' blenW' := by
  suffices hgen : ∀ (N3 N4 : ℕ), N3 = 2 ^ 223 → N4 = 2 ^ 224 →
    ∃ heap' ivW' v2W' e2W' wtW' jW' jOffW' blenW',
      ⟦flatCursorLeftLoopOuterProc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
        wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
        (heap, ivW, v2W, e2W, wtW, jW, jOffW, blenW, ()) =
        .done (heap', ivW', v2W', e2W', wtW', jW', jOffW', blenW', ()) ∧
      Tbl1Models heap' tbl1 ∧ L1aModels heap' L1a ∧ L1bModels heap' L1b ∧
      Tbl2Models heap' tbl2 gen2 ∧
      Tbl3Models heap' (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) paramCap2 st).acc gen3 ∧
      CursorCacheInv L1b tbl2 r2 (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) paramCap2 st)
        ivW' v2W' e2W' wtW' jW' jOffW' blenW' from hgen (2 ^ 223) (2 ^ 224) rfl rfl
  intro N3 N4 hN3 hN4
  let RState := (Fin HeapSize → Crypto.Word) × (Fin 8 → Crypto.Word) × (Fin 1024 → Crypto.Word) ×
    (Fin 32 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) ×
    (Fin 8 → Crypto.Word) × (Fin 1 → Crypto.Word) × Unit
  let Inv (k : ℕ) (x : RState) : Prop :=
    Tbl1Models x.1 tbl1 ∧ L1aModels x.1 L1a ∧ L1bModels x.1 L1b ∧
    Tbl2Models x.1 tbl2 gen2 ∧
    Tbl3Models x.1 (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) (k * N4) st).acc gen3 ∧
    CursorCacheInv L1b tbl2 r2 (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) (k * N4) st)
      x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1
  have hst_final :
      Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) (N3 * N4) st =
      Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) paramCap2 st :=
    congrArg (fun n => Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) n st)
      (by rw [hN3, hN4]; unfold paramCap2; rw [← pow_add])
  have hstep : ∀ k < N3, ∀ x : RState, Inv k x →
      ∃ x' : RState,
        ⟦flatCursorLeftLoop4Proc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
          wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
          (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
           x.2.2.2.2.2.2.2.1, ()) = .done x' ∧ Inv (k + 1) x' := by
    intro k _ x ⟨h1, h2, h3, h4, h5, hc⟩
    obtain ⟨hp', iv', v2', e2', wt', j', jOff', blen', hden, h1', h2', h3', h4', h5', hc'⟩ :=
      den_flatCursorLeftLoop4Proc lenL1bW r2 gen2 δ gen3 x.1 tbl1 L1a L1b tbl2
        (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) (k * N4) st)
        h1 h2 h3 h4 h5 hlen x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
        x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 hc N4 hN4
    have hiter :
        Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) ((k + 1) * N4) st =
        Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) N4
          (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitLeftTbl3 δ)) (k * N4) st) := by
      rw [show (k + 1) * N4 = N4 + k * N4 by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm],
        Function.iterate_add_apply]
    exact ⟨(hp', iv', v2', e2', wt', j', jOff', blen', ()), hden, h1', h2', h3', h4',
      Eq.subst (motive := fun s => Tbl3Models hp' s.acc gen3) hiter.symm h5',
      Eq.subst (motive := fun s => CursorCacheInv L1b tbl2 r2 s iv' v2' e2' wt' j' jOff' blen') hiter.symm hc'⟩
  obtain ⟨x', hloop, hinv'⟩ := forM_nest4_55_56_inv N3 hN3
    (fun w' : RState =>
      ⟦flatCursorLeftLoop4Proc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
        wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
        (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, w'.2.2.2.2.2.1, w'.2.2.2.2.2.2.1,
         w'.2.2.2.2.2.2.2.1, ()))
    Inv hstep (x0 := (heap, ivW, v2W, e2W, wtW, jW, jOffW, blenW, ()))
    ⟨hT1, hL1a, hL1b, hT2, by simpa using hT3, by simpa using hinv⟩
  refine ⟨x'.1, x'.2.1, x'.2.2.1, x'.2.2.2.1, x'.2.2.2.2.1, x'.2.2.2.2.2.1, x'.2.2.2.2.2.2.1, x'.2.2.2.2.2.2.2.1, ?_,
    hinv'.1, hinv'.2.1, hinv'.2.2.1, hinv'.2.2.2.1,
    Eq.subst (motive := fun s => Tbl3Models x'.1 s.acc gen3) hst_final hinv'.2.2.2.2.1,
    Eq.subst (motive := fun s => CursorCacheInv L1b tbl2 r2 s x'.2.1 x'.2.2.1 x'.2.2.2.1 x'.2.2.2.2.1 x'.2.2.2.2.2.1 x'.2.2.2.2.2.2.1 x'.2.2.2.2.2.2.2.1) hst_final hinv'.2.2.2.2.2⟩
  run_proc [flatCursorLeftLoopOuterProc]
  generalize (⟦flatCursorLeftLoop4Proc⟧ : _) = loop4Den at hloop ⊢
  refine forM_congr_eq (fun _ x1 => ?_) rfl hloop
  rw [itree_map_id_of_eq (fun ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩ => by cases x1.2.2.2.2.2.2.2.2; rfl)]
  refine forM_congr_eq (fun _ x2 => ?_) (by rcases x1 with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
  rw [itree_map_id_of_eq (fun ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩ => by cases x2.2.2.2.2.2.2.2.2; rfl)]
  refine forM_congr_eq (fun _ x3 => ?_) (by rcases x2 with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
  rw [itree_map_id_of_eq (fun ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩ => by cases x3.2.2.2.2.2.2.2.2; rfl)]
  refine forM_congr_eq (fun _ x4 => ?_) (by rcases x3 with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
  rw [itree_map_id_of_eq (fun ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩ => by cases x4.2.2.2.2.2.2.2.2; rfl)]

set_option maxHeartbeats 800000 in
theorem den_flatCursorLeftProc
    (lenL1bW : Fin 8 → Crypto.Word) (r2 : Fin 2 → Fin 16 → ZMod 3329) (gen2 : ℕ)
    (δ : Fin 2 → Fin 74 → ZMod 3329) (gen3 : ℕ)
    (heap : Fin HeapSize → Crypto.Word)
    (tbl1 : (Fin 2 → Fin 18 → ZMod 3329) → Option (Fin 274 → ℤ))
    (L1a L1b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry)
    (hT1 : Tbl1Models heap tbl1) (hL1a : L1aModels heap L1a) (hL1b : L1bModels heap L1b)
    (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap tbl3 gen3)
    (hlen : natOfWords lenL1bW = L1b.length) :
    ∃ heap',
      ⟦flatCursorLeftProc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
        wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ()) (heap, ()) = .done (heap', ()) ∧
      Tbl1Models heap' tbl1 ∧ L1aModels heap' L1a ∧ L1bModels heap' L1b ∧
      Tbl2Models heap' tbl2 gen2 ∧
      Tbl3Models heap' (runFlatCursor paramCap2 L1b tbl2 r2 (emitLeftTbl3 δ) tbl3) gen3 := by
  have hLt0 := den_vec8LtProc (fun _ => 0) lenL1bW (fun _ => 0)
  have hnat0 : natOfWords (fun _ : Fin 8 => (0 : Crypto.Word)) = 0 := by simp [natOfWords_8]
  have h0_card : 0 < eLeaf32.card := by rw [card_eLeaf32_eq]; decide
  by_cases hpos : 0 < L1b.length
  · have h0_cap : 0 < paramCap1 := lt_of_lt_of_le hpos hL1b.len_le
    obtain ⟨vOff0, hAddr0, hAddr0Val⟩ := den_addrL1bProc (fun _ => 0) (by rw [hnat0]; exact h0_cap) (fun _ => 0)
    rw [hnat0] at hAddr0Val
    have hLoad0 := den_heapLoadStmt 1024 le_1024_1024 vOff0 heap (fun _ => 0)
    have hv0_lt459 : addrL1b 0 < 2 ^ 459 := by
      have := addrL1b_end_lt h0_cap
      have : baseTbl2 < 2 ^ 459 := by rw [baseTbl2_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
      omega
    have hmv0 : mask459 vOff0 = addrL1b 0 := by
      rw [mask459_eq_of_lt vOff0 (by rw [hAddr0Val]; exact hv0_lt459), hAddr0Val]
    have hread0 : heapReadWords 1024 le_1024_1024 heap vOff0 = wordsOfEntry L1b[0] := by
      funext k; unfold heapReadWords
      exact (congrArg heap (Fin.ext (by dsimp; rw [hmv0]))).trans (hL1b.entry 0 hpos k)
    obtain ⟨jOff0, blen0, hLoadB0, hjOff0_eq, hblen0_eq⟩ :=
      den_cursorLoadBucketProc r2 gen2 L1b[0] (fun _ => 0) (fun _ => by simp)
        heap tbl2 hT2 (fun _ => 0) (fun _ => 0)
    have hinv0 : CursorCacheInv L1b tbl2 r2 (⟨0, 0, 0, tbl3⟩ : CursorState _)
        (fun _ => 0) (wordsOfEntry L1b[0]) (fun _ => 0) (fun _ => 0) (fun _ => 0) jOff0 blen0 :=
      ⟨Nat.zero_le _, hnat0, h0_card, fun _ =>
        ⟨rfl, rfl, rfl, Nat.zero_le _, rfl, hblen0_eq,
          show natOfWords jOff0 = addrTbl2 (r2 - h2OfEntry L1b[0] (leafAt 32 12 0).1) + (1024 + 1024 * 0) by
            rw [hjOff0_eq]; rfl⟩⟩
    obtain ⟨hp', iv', v2', e2', wt', j', jOff', blen', hOuter, hT1', hL1a', hL1b', hT2', hT3', _⟩ :=
      den_flatCursorLeftLoopOuterProc lenL1bW r2 gen2 δ gen3 heap tbl1 L1a L1b tbl2 ⟨0, 0, 0, tbl3⟩
        hT1 hL1a hL1b hT2 hT3 hlen (fun _ => 0) (wordsOfEntry L1b[0]) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) jOff0 blen0 hinv0
    refine ⟨hp', ?_, hT1', hL1a', hL1b', hT2', hT3'⟩
    have hwl0 : wordsOfLeaf (fun _ : Fin 32 => (0 : ℤ)) = fun _ => 0 := rfl
    rw [hwl0] at hLoadB0
    run_proc [flatCursorLeftProc]
    generalize (⟦flatCursorLeftLoopOuterProc⟧ : _) = outerDen at hOuter ⊢
    rw [itree_bind_done_of_eq hLt0]; dsimp only
    rw [ite_eq_left (by simp [hnat0, hlen, hpos])]
    rw [itree_bind_done_of_eq hAddr0]; dsimp only
    rw [itree_bind_done_of_eq hLoad0]; dsimp only
    rw [hread0, itree_map_done_of_eq hLoadB0]; dsimp only [ITree.bind]
    rw [itree_map_done_of_eq hOuter]
  · have hinv0 : CursorCacheInv L1b tbl2 r2 (⟨0, 0, 0, tbl3⟩ : CursorState _)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
      ⟨Nat.zero_le _, hnat0, h0_card, fun hbad => absurd hbad hpos⟩
    obtain ⟨hp', iv', v2', e2', wt', j', jOff', blen', hOuter, hT1', hL1a', hL1b', hT2', hT3', _⟩ :=
      den_flatCursorLeftLoopOuterProc lenL1bW r2 gen2 δ gen3 heap tbl1 L1a L1b tbl2 ⟨0, 0, 0, tbl3⟩
        hT1 hL1a hL1b hT2 hT3 hlen (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) hinv0
    refine ⟨hp', ?_, hT1', hL1a', hL1b', hT2', hT3'⟩
    run_proc [flatCursorLeftProc]
    generalize (⟦flatCursorLeftLoopOuterProc⟧ : _) = outerDen at hOuter ⊢
    rw [itree_bind_done_of_eq hLt0]; dsimp only
    rw [ite_eq_right (by simp [hnat0, hlen, hpos])]; dsimp only [ITree.bind]
    rw [itree_map_done_of_eq hOuter]

lemma litHeapOk_flatCursorLeftStepProc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E flatCursorLeftStepProc := by
  unfold flatCursorLeftStepProc
  simp only [LitHeapOk, true_and, and_true,
    litHeapOk_of_primFree _ primFree_vec8LtProc]
  refine ⟨litHeapOk_flatCursorLeftEmitProc _ ?_, litHeapOk_cursorAdvanceProc _ ?_⟩ <;>
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slotsWith,
    mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

lemma litHeapOk_flatCursorLeftLoop4Proc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E flatCursorLeftLoop4Proc := by
  unfold flatCursorLeftLoop4Proc
  simp only [LitHeapOk]
  refine litHeapOk_flatCursorLeftStepProc _ ?_
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slots, LoopArgs.slotsWith,
    withCounter_w, mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

lemma litHeapOk_flatCursorLeftLoopOuterProc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E flatCursorLeftLoopOuterProc := by
  unfold flatCursorLeftLoopOuterProc
  simp only [LitHeapOk]
  refine litHeapOk_flatCursorLeftLoop4Proc _ ?_
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slots, LoopArgs.slotsWith,
    withCounter_w, mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

lemma litHeapOk_flatCursorLeftProc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E flatCursorLeftProc := by
  unfold flatCursorLeftProc
  simp only [LitHeapOk, true_and, and_true,
    litHeapOk_of_primFree _ primFree_vec8LtProc,
    litHeapOk_of_primFree _ primFree_addrL1bProc]
  refine ⟨⟨litHeapOk_heapLoadStmt 1024 le_1024_1024 _ ?_,
      litHeapOk_cursorLoadBucketProc _ ?_⟩,
    litHeapOk_flatCursorLeftLoopOuterProc _ ?_⟩ <;>
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slots, LoopArgs.slotsWith,
    withCounter_w, mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

theorem heapStatic_flatCursorLeftStepProc :
    HeapStatic flatCursorLeftStepProc 295000 1300000 (2 ^ 40) 6144 0 := by
  have h1 := heapStatic_of_procStatic static_vec8LtProc primFree_vec8LtProc
  have h5 := heapStatic_flatCursorLeftEmitProc
  have h6 := heapStatic_cursorAdvanceProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold flatCursorLeftStepProc
    simp only [heapWork, static, cond_same'']
    grw [h1.copies, h5.copies, h6.copies]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold flatCursorLeftStepProc
    simp only [heapWork, static, cond_same'']
    grw [h1.ops, h5.ops, h6.ops]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold flatCursorLeftStepProc
    generalize cursorAdvanceProc = adv at h6 ⊢
    generalize flatCursorLeftEmitProc = em at h5 ⊢
    simp only [static]
    have := h6.peak; have := h5.peak; norm_num; omega
  · unfold flatCursorLeftStepProc
    generalize cursorAdvanceProc = adv at h6 ⊢
    generalize flatCursorLeftEmitProc = em at h5 ⊢
    simp only [static]
    have := h6.stack; have := h5.stack; omega
  · unfold flatCursorLeftStepProc
    simp only [h1.ancillas, h5.ancillas, h6.ancillas, static]
  · unfold flatCursorLeftStepProc; simp only [static]

theorem heapStatic_flatCursorLeftLoop4Proc :
    HeapStatic flatCursorLeftLoop4Proc (2 ^ 224 * 295500) (2 ^ 224 * 1305000) (2 ^ 60) 8192 0 := by
  have hs := heapStatic_flatCursorLeftStepProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold flatCursorLeftLoop4Proc
    simp only [heapWork, static, Nat.cast_zero, zero_add]
    grw [hs.copies]
    simp only [← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    exact nest4_56_copies (by omega) (by omega) (by omega) (by omega) (by omega)
  · unfold flatCursorLeftLoop4Proc
    simp only [heapWork, static, zero_add]
    grw [hs.ops]
    simp only [← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    exact nest4_56_tight (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · unfold flatCursorLeftLoop4Proc
    generalize flatCursorLeftStepProc = stp at hs ⊢
    simp only [static]
    have := hs.peak; norm_num; omega
  · unfold flatCursorLeftLoop4Proc
    generalize flatCursorLeftStepProc = stp at hs ⊢
    simp only [static]
    have := hs.stack; omega
  · unfold flatCursorLeftLoop4Proc; simp only [hs.ancillas, static]
  · unfold flatCursorLeftLoop4Proc; simp only [static]

theorem heapStatic_flatCursorLeftLoopOuterProc :
    HeapStatic flatCursorLeftLoopOuterProc (2 ^ 447 * 295600) (2 ^ 447 * 1306000) (2 ^ 60) 10240 0 := by
  have hs := heapStatic_flatCursorLeftLoop4Proc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold flatCursorLeftLoopOuterProc
    simp only [heapWork, static, Nat.cast_zero, zero_add]
    grw [hs.copies]
    simp only [← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    exact nest4_55_56_224_copies (by omega) (by omega) (by omega) (by omega) (by omega)
  · unfold flatCursorLeftLoopOuterProc
    simp only [heapWork, static, zero_add]
    grw [hs.ops]
    simp only [← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    exact nest4_55_56_224_tight (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · unfold flatCursorLeftLoopOuterProc
    generalize flatCursorLeftLoop4Proc = stp at hs ⊢
    simp only [static]
    have := hs.peak; norm_num; omega
  · unfold flatCursorLeftLoopOuterProc
    generalize flatCursorLeftLoop4Proc = stp at hs ⊢
    simp only [static]
    have := hs.stack; omega
  · unfold flatCursorLeftLoopOuterProc; simp only [hs.ancillas, static]
  · unfold flatCursorLeftLoopOuterProc; simp only [static]

theorem heapStatic_flatCursorLeftProc :
    HeapStatic flatCursorLeftProc (2 ^ 447 * 296000) (2 ^ 447 * 1310000) (2 ^ 60) 12288 0 := by
  have h1 := heapStatic_of_procStatic static_vec8LtProc primFree_vec8LtProc
  have h2 := heapStatic_of_procStatic static_addrL1bProc primFree_addrL1bProc
  have h3 := heapStatic_cursorLoadBucketProc
  have hs := heapStatic_flatCursorLeftLoopOuterProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold flatCursorLeftProc
    simp only [heapLoadStmt, heapWork, static, cond_same'', Nat.cast_zero, zero_add]
    grw [h1.copies, h2.copies, h3.copies, hs.copies]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    have hpow : (2 ^ 30 : ℕ) ≤ 2 ^ 447 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  · unfold flatCursorLeftProc
    simp only [heapLoadStmt, heapWork, static, cond_same'', zero_add]
    grw [h1.ops, h2.ops, h3.ops, hs.ops]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    have hpow : (2 ^ 30 : ℕ) ≤ 2 ^ 447 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  · unfold flatCursorLeftProc
    generalize cursorLoadBucketProc = clb at h3 ⊢
    generalize flatCursorLeftLoopOuterProc = stp at hs ⊢
    simp only [static]
    have := h3.peak; have := hs.peak; norm_num; omega
  · unfold flatCursorLeftProc
    generalize cursorLoadBucketProc = clb at h3 ⊢
    generalize flatCursorLeftLoopOuterProc = stp at hs ⊢
    simp only [static]
    have := h3.stack; have := hs.stack; omega
  · unfold flatCursorLeftProc
    simp only [h1.ancillas, h2.ancillas, h3.ancillas, hs.ancillas, static]
  · unfold flatCursorLeftProc; simp only [static]

/-! ### Part 4: Pass 2c (`flatCursorRightProc`, Region 5 `tbl3` probe & candidate verification) -/

/-- Exact RAM representation of `found : Option (Fin (2 * 256) → Crypto.Word)`. -/
@[expose] def FoundModels (foundW : Fin 1 → Crypto.Word) (secW : Fin 512 → Crypto.Word)
    (found : Option (Fin (2 * 256) → Crypto.Word)) : Prop :=
  match found with
  | none => foundW 0 = 0#64
  | some w => foundW 0 = 1#64 ∧ secW = w

/-- Compute `tRoot t - projRootOfEntry candR + δ` (`148` canonical mod-3329 words). -/
@[expose] proc rootHashRightProc
    (in t_vec : vec 512)
    (in candR : vec 1024)
    (in delta : vec 148)
    (var rootH : vec 148)
    using Arity.empty.withCoin.qsig :=
  for k in range 74 do
    rootH[k] := (t_vec[34 + k] + 3329 - candR[512 + 34 + k] + delta[k]) % 3329
    rootH[74 + k] := (t_vec[256 + 34 + k] + 3329 - candR[768 + 34 + k] + delta[74 + k]) % 3329

lemma primFree_rootHashRightProc : PrimFree rootHashRightProc := by
  unfold rootHashRightProc; simp only [PrimFree, true_and]

theorem static_rootHashRightProc :
    ProcStatic rootHashRightProc 20000 70000 (2 ^ 16) 256 0 := by
  unfold rootHashRightProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [static, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    norm_num
  · simp only [static, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    norm_num
  · simp only [static]; omega
  · simp only [static]
  · simp only [static]
  · simp only [static]

lemma den_rootHashRightProc
    (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329) (candR : MitMEntry) (δ : Fin 2 → Fin 74 → ZMod 3329)
    (out0 : Fin 148 → Crypto.Word) :
    ⟦rootHashRightProc⟧ (wordsOfVecT t, wordsOfEntry candR, wordsOfHash δ, ()) (out0, ()) =
      .done (wordsOfHash (tRoot t - projRootOfEntry candR + δ), ()) := by
  run_proc [rootHashRightProc]
  refine congrArg ITree.done (Prod.ext ?_ rfl)
  have hgen : ∀ (m : ℕ) (hm : m ≤ 74) (idx : Fin 148),
      Fin.foldl m (fun (a : Fin 148 → Crypto.Word) (k : Fin m) =>
        Function.update
          (Function.update a ⟨k.1, by omega⟩
            ((wordsOfVecT t ⟨34 + k.1, by omega⟩ + 3329 - wordsOfEntry candR ⟨546 + k.1, by omega⟩ +
              wordsOfHash δ ⟨k.1, by omega⟩) % 3329))
          ⟨74 + k.1, by omega⟩
          ((wordsOfVecT t ⟨290 + k.1, by omega⟩ + 3329 - wordsOfEntry candR ⟨802 + k.1, by omega⟩ +
            wordsOfHash δ ⟨74 + k.1, by omega⟩) % 3329))
        out0 idx =
      if idx.1 < m ∨ (74 ≤ idx.1 ∧ idx.1 < 74 + m) then
        wordsOfHash (tRoot t - projRootOfEntry candR + δ) idx
      else out0 idx := by
    intro m hm
    induction m with
    | zero => intro idx; simp
    | succ m ih =>
      intro idx
      rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      have h0_eq : (wordsOfVecT t ⟨34 + m, by omega⟩ + 3329 - wordsOfEntry candR ⟨546 + m, by omega⟩ +
            wordsOfHash δ ⟨m, by omega⟩) % 3329 =
          wordsOfHash (tRoot t - projRootOfEntry candR + δ) ⟨m, by omega⟩ := by
        unfold wordsOfVecT wordsOfEntry wordsOfHash tRoot projRootOfEntry
        simp only [show ¬(546 + m < 512) by omega, ↓reduceDIte,
          show (34 + m) / 256 = 0 by omega, show (34 + m) % 256 = 34 + m by omega,
          show (546 + m - 512) / 256 = 0 by omega, show (546 + m - 512) % 256 = 34 + m by omega,
          show m / 74 = 0 by omega, show m % 74 = m by omega,
          show (3329 : Crypto.Word) = 3329#64 from rfl, Pi.add_apply, Pi.sub_apply]
        exact wordOfZMod_sub_add_mod _ _ _
      have h1_eq : (wordsOfVecT t ⟨290 + m, by omega⟩ + 3329 - wordsOfEntry candR ⟨802 + m, by omega⟩ +
            wordsOfHash δ ⟨74 + m, by omega⟩) % 3329 =
          wordsOfHash (tRoot t - projRootOfEntry candR + δ) ⟨74 + m, by omega⟩ := by
        unfold wordsOfVecT wordsOfEntry wordsOfHash tRoot projRootOfEntry
        simp only [show ¬(802 + m < 512) by omega, ↓reduceDIte,
          show (290 + m) / 256 = 1 by omega, show (290 + m) % 256 = 34 + m by omega,
          show (802 + m - 512) / 256 = 1 by omega, show (802 + m - 512) % 256 = 34 + m by omega,
          show (74 + m) / 74 = 1 by omega, show (74 + m) % 74 = m by omega,
          show (3329 : Crypto.Word) = 3329#64 from rfl, Pi.add_apply, Pi.sub_apply]
        exact wordOfZMod_sub_add_mod _ _ _
      by_cases hhi : idx = ⟨74 + m, by omega⟩
      · rw [hhi, Function.update_self, h1_eq]; simp
      · rw [Function.update_of_ne hhi]
        by_cases hlo : idx = ⟨m, by omega⟩
        · rw [hlo, Function.update_self, h0_eq]; simp
        · rw [Function.update_of_ne hlo, ih (by omega) idx]
          have hne1 : idx.1 ≠ 74 + m := fun h => hhi (Fin.ext h)
          have hne0 : idx.1 ≠ m := fun h => hlo (Fin.ext h)
          have hiff : (idx.1 < m ∨ (74 ≤ idx.1 ∧ idx.1 < 74 + m)) ↔
              (idx.1 < m + 1 ∨ (74 ≤ idx.1 ∧ idx.1 < 74 + (m + 1))) := by omega
          simp only [hiff]
  funext idx
  dsimp only [Kind.Val, Shape.Val]
  have h74 := hgen 74 le_rfl idx
  have hcov : idx.1 < 74 ∨ (74 ≤ idx.1 ∧ idx.1 < 74 + 74) := by have := idx.2; omega
  rw [ite_eq_left hcov] at h74
  exact h74

/-- Scan up to `8` entries of `tbl3[b3]` starting at `b3Off = addrTbl3 b3 + 1024`,
verifying each against `candR` with `checkCandPrecompProc` and recording the first match. -/
@[expose] proc probeTbl3BucketProc
    (in t_vec : vec 512)
    (in candR : vec 1024)
    (in cnt : vec 1)
    (var heap : vec HeapSize)
    (var b3Off : vec 8)
    (var found : vec 1)
    (var secretOut : vec 512)
    using Arity.empty.withCoin.qsig :=
  var c1024 : vec 1
  c1024[0] := 1024
  for idx in range 8 do
    if idx < cnt[0] then
      if found[0] = 0 then
        var candL : vec 1024
        var ok : vec 1
        heapLoadStmt 1024 le_1024_1024 b3Off heap candL
        checkCandPrecompProc t_vec candL candR ok secretOut
        if ok[0] ≠ 0 then
          found[0] := 1
    vec8AddWordProc c1024 b3Off

set_option maxRecDepth 2000 in
lemma den_probeTbl3BucketProc
    (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329) (candR : MitMEntry)
    (hR_bd : EntryBounded 2 candR)
    (heap : Fin HeapSize → Crypto.Word)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry) (gen3 : ℕ)
    (hT3 : Tbl3Models heap tbl3 gen3)
    (hT3_bd : ∀ b c, c ∈ tbl3 b → EntryBounded 2 c)
    (b3 : Fin 2 → Fin 74 → Fin 8)
    (b3Off0 : Fin 8 → Crypto.Word) (hb3Off0 : natOfWords b3Off0 = addrTbl3 b3 + 1024)
    (found0 : Option (Fin (2 * 256) → Crypto.Word))
    (foundW0 : Fin 1 → Crypto.Word) (secW0 : Fin 512 → Crypto.Word)
    (hfound0 : FoundModels foundW0 secW0 found0) :
    let found' := (tbl3 b3).foldl (fun acc candL =>
      match acc with
      | some w => some w
      | none =>
        if checkCandPrecomp t candL.1 candR.1 candL.2 candR.2 then
          some (secretWordsOf (candL.1 + candR.1))
        else none) found0
    ∃ b3Off' foundW' secW',
      ⟦probeTbl3BucketProc⟧ (wordsOfVecT t, wordsOfEntry candR,
        fun _ => BitVec.ofNat 64 (tbl3 b3).length, ())
        (heap, b3Off0, foundW0, secW0, ()) =
        .done (heap, b3Off', foundW', secW', ()) ∧
      FoundModels foundW' secW' found' := by
  intro found'
  have hlen_le : (tbl3 b3).length ≤ 8 := hT3.len_le b3
  let c1024W : Fin 1 → Crypto.Word := Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1024
  let foldAt (k : ℕ) : Option (Fin (2 * 256) → Crypto.Word) :=
    ((tbl3 b3).take k).foldl (fun acc candL =>
      match acc with
      | some w => some w
      | none =>
        if checkCandPrecomp t candL.1 candR.1 candL.2 candR.2 then
          some (secretWordsOf (candL.1 + candR.1))
        else none) found0
  let PState := (Fin 1 → Crypto.Word) × (Fin HeapSize → Crypto.Word) × (Fin 8 → Crypto.Word) ×
    (Fin 1 → Crypto.Word) × (Fin 512 → Crypto.Word) × Unit
  let Inv (k : ℕ) (st : PState) : Prop :=
    st.1 = c1024W ∧
    st.2.1 = heap ∧
    natOfWords st.2.2.1 = addrTbl3 b3 + (1024 + 1024 * k) ∧
    FoundModels st.2.2.2.1 st.2.2.2.2.1 (foldAt k)
  let stepBody : Fin 8 → PState → Comp Arity.empty.withCoin.qsig PState := fun idx w' =>
    (if BitVec.ofNat 64 idx.1 < BitVec.ofNat 64 (tbl3 b3).length then
      if w'.2.2.2.1 ⟨0, by decide⟩ = 0 then
        ITree.bind (⟦heapLoadStmt 1024 le_1024_1024⟧ (w'.2.2.1, ()) (w'.2.1, fun _ => (0 : Crypto.Word), ())) fun a =>
          ITree.bind (⟦checkCandPrecompProc⟧ (wordsOfVecT t, a.2.1, wordsOfEntry candR, ())
            (fun _ => (0 : Crypto.Word), w'.2.2.2.2.1, ())) fun a_1 =>
            ITree.done (if ¬a_1.1 ⟨0, by decide⟩ = 0#64 then
              (w'.1, a.1, w'.2.2.1, Function.update w'.2.2.2.1 ⟨0, by decide⟩ 1#64, a_1.2.1, ())
            else (w'.1, a.1, w'.2.2.1, w'.2.2.2.1, a_1.2.1, ()))
      else ITree.done w'
    else ITree.done w').bind fun a =>
      ITree.map (fun a_1 => (a.1, a.2.1, a_1.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2))
        (⟦vec8AddWordProc⟧ (a.1, ()) (a.2.2.1, ()))
  have hstep : ∀ (k : ℕ) (hk : k < 8) (st : PState), Inv k st →
      ∃ st', stepBody ⟨k, hk⟩ st = .done st' ∧ Inv (k + 1) st' := by
    intro k hk st ⟨hc1024, hhp, hoff, hfm⟩
    rcases st with ⟨cW, hp, offW, fW, sW, ⟨⟩⟩
    dsimp only at hc1024 hhp hoff hfm
    cases hc1024; cases hhp
    obtain ⟨off', hAddOff, hAddOffVal⟩ := den_vec8AddWordProc c1024W offW
    have hoff'_eq : natOfWords off' = addrTbl3 b3 + (1024 + 1024 * (k + 1)) := by
      have hc : (c1024W 0).toNat = 1024 := by decide
      have hlt512 : addrTbl3 b3 + (1024 + 1024 * k) + 1024 < 2 ^ 512 := by
        have h1 := addrTbl3_end_lt b3
        have h2 : (2 ^ 459 : ℕ) < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
        omega
      rw [hAddOffVal, hoff, hc, Nat.mod_eq_of_lt hlt512]; ring
    have hlt_iff : (BitVec.ofNat 64 k < BitVec.ofNat 64 (tbl3 b3).length) ↔ k < (tbl3 b3).length := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hkl : k < (tbl3 b3).length
    · have htake : (tbl3 b3).take (k + 1) = (tbl3 b3).take k ++ [(tbl3 b3)[k]] :=
        List.take_succ_eq_append_getElem hkl
      have hfold_succ : foldAt (k + 1) =
          match foldAt k with
          | some w => some w
          | none =>
            if checkCandPrecomp t (tbl3 b3)[k].1 candR.1 (tbl3 b3)[k].2 candR.2 then
              some (secretWordsOf ((tbl3 b3)[k].1 + candR.1))
            else none := by
        dsimp only [foldAt]; rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases hfk : foldAt k with
      | some w =>
        rw [hfk] at hfm
        obtain ⟨hf1, hsw⟩ := hfm
        refine ⟨(c1024W, heap, off', fW, sW, ()), ?_, rfl, rfl, hoff'_eq, ?_⟩
        · dsimp only [stepBody]
          rw [ite_eq_left (hlt_iff.2 hkl)]
          rw [ite_eq_right (by simp only [Fin.mk_zero, hf1]; decide)]
          dsimp only [ITree.bind]; rw [itree_map_done_of_eq hAddOff]
        · rw [hfold_succ, hfk]; exact ⟨hf1, hsw⟩
      | none =>
        rw [hfk] at hfm
        set candL := (tbl3 b3)[k]
        have hne3 : tbl3 b3 ≠ [] := by intro h0; rw [h0] at hkl; simp at hkl
        have hL_bd : EntryBounded 2 candL := hT3_bd b3 candL (List.getElem_mem hkl)
        have hsmall : ∀ i j, ((candL.1 i).coefficients j + (candR.1 i).coefficients j).natAbs < 2 ^ 62 := by
          intro i j; have h1 := hL_bd i j; have h2 := hR_bd i j; omega
        have hoff_lt459 : addrTbl3 b3 + (1024 + 1024 * k) < 2 ^ 459 := by
          have := addrTbl3_end_lt b3; omega
        have hmo : mask459 offW = addrTbl3 b3 + (1024 + 1024 * k) := by
          rw [mask459_eq_of_lt offW (by rw [hoff]; exact hoff_lt459), hoff]
        have hreadL : heapReadWords 1024 le_1024_1024 heap offW = wordsOfEntry candL := by
          funext j; unfold heapReadWords
          exact (congrArg heap (Fin.ext (by dsimp; rw [hmo]; omega))).trans (hT3.ne_entry b3 hne3 k hkl j)
        have hLoadL := den_heapLoadStmt 1024 le_1024_1024 offW heap (fun _ => 0)
        have hCheck := den_checkCandPrecompProc t candL candR hsmall (fun _ => 0) sW
        by_cases hcc : checkCandPrecomp t candL.1 candR.1 candL.2 candR.2 = true
        · rw [ite_eq_left hcc, checkCandCopy_eq_secretWordsOf] at hCheck
          refine ⟨(c1024W, heap, off', Function.update fW ⟨0, by decide⟩ 1,
            secretWordsOf (candL.1 + candR.1), ()), ?_, rfl, rfl, hoff'_eq, ?_⟩
          · dsimp only [stepBody]
            rw [ite_eq_left (hlt_iff.2 hkl)]
            rw [ite_eq_left (show fW ⟨0, by decide⟩ = 0 from hfm)]
            rw [itree_bind_done_of_eq hLoadL]; dsimp only
            rw [hreadL, itree_bind_done_of_eq hCheck]; dsimp only
            rw [ite_eq_left (by simp)]
            dsimp only [ITree.bind]; rw [itree_map_done_of_eq hAddOff]
          · rw [hfold_succ, hfk, ite_eq_left hcc]; exact ⟨by simp, rfl⟩
        · rw [ite_eq_right hcc] at hCheck
          refine ⟨(c1024W, heap, off', fW, sW, ()), ?_, rfl, rfl, hoff'_eq, ?_⟩
          · dsimp only [stepBody]
            rw [ite_eq_left (hlt_iff.2 hkl)]
            rw [ite_eq_left (show fW ⟨0, by decide⟩ = 0 from hfm)]
            rw [itree_bind_done_of_eq hLoadL]; dsimp only
            rw [hreadL, itree_bind_done_of_eq hCheck]; dsimp only
            rw [ite_eq_right (by simp)]
            dsimp only [ITree.bind]; rw [itree_map_done_of_eq hAddOff]
          · rw [hfold_succ, hfk, ite_eq_right hcc]; exact hfm
    · have hfold_eq : foldAt (k + 1) = foldAt k := by
        dsimp only [foldAt]
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      refine ⟨(c1024W, heap, off', fW, sW, ()), ?_, rfl, rfl, hoff'_eq, by rw [hfold_eq]; exact hfm⟩
      dsimp only [stepBody]
      rw [ite_eq_right (mt hlt_iff.1 hkl)]
      dsimp only [ITree.bind]; rw [itree_map_done_of_eq hAddOff]
  -- Run 8-iteration `forM` directly by induction on `m ≤ 8`
  have hloop_gen : ∀ (m : ℕ) (hm : m ≤ 8),
      ∃ st' : PState,
        forM (fun (i : Fin m) st => stepBody ⟨i.1, by omega⟩ st)
          (c1024W, heap, b3Off0, foundW0, secW0, ()) = .done st' ∧
        Inv m st' := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨(c1024W, heap, b3Off0, foundW0, secW0, ()), rfl, rfl, rfl, by simpa using hb3Off0, hfound0⟩
    | succ m ih =>
      obtain ⟨st1, h1, hinv1⟩ := ih (by omega)
      obtain ⟨st2, h2, hinv2⟩ := hstep m (by omega) st1 hinv1
      refine ⟨st2, ?_, hinv2⟩
      rw [forM_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [itree_bind_done_of_eq h1]; exact h2
  obtain ⟨st', hloop, _, hhp', _, hfm'⟩ := hloop_gen 8 le_rfl
  rcases st' with ⟨_, hp', b3Off', foundW', secW', ⟨⟩⟩
  dsimp only at hhp' hfm'
  cases hhp'
  have hfold8 : foldAt 8 = found' := by
    dsimp only [foldAt, found']; rw [List.take_of_length_le hlen_le]
  rw [hfold8] at hfm'
  refine ⟨b3Off', foundW', secW', ?_, hfm'⟩
  run_proc [probeTbl3BucketProc]
  dsimp only [Ctx.Val, Kind.Val, Shape.Val]
  have hfn_eq : (fun (i : Fin 8) (st : PState) => stepBody ⟨i.1, i.2⟩ st) = stepBody := by
    funext i st; simp only [Fin.eta]
  rw [hfn_eq] at hloop
  refine (congrArg (fun f => ITree.map (fun a : PState => a.2)
    (forM f (c1024W, heap, b3Off0, foundW0, secW0, ()))) ?_).trans
    (congrArg (ITree.map (fun a : PState => a.2)) hloop)
  funext idx w'
  dsimp only [stepBody, c1024W, PState]
  rfl

lemma litHeapOk_probeTbl3BucketProc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E probeTbl3BucketProc := by
  unfold probeTbl3BucketProc
  simp only [LitHeapOk, true_and, and_true,
    litHeapOk_of_primFree _ primFree_checkCandPrecompProc,
    litHeapOk_of_primFree _ primFree_vec8AddWordProc]
  refine litHeapOk_heapLoadStmt 1024 le_1024_1024 _ ?_
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slots, LoopArgs.slotsWith,
    withCounter_w, mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

theorem heapStatic_probeTbl3BucketProc :
    HeapStatic probeTbl3BucketProc 595000 4950000 (2 ^ 20) 2048 0 := by
  have h1 := heapStatic_of_procStatic static_checkCandPrecompProc primFree_checkCandPrecompProc
  have h2 := heapStatic_of_procStatic static_vec8AddWordProc primFree_vec8AddWordProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold probeTbl3BucketProc
    simp only [heapLoadStmt, heapWork, static, cond_same'']
    grw [h1.copies, h2.copies]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold probeTbl3BucketProc
    simp only [heapLoadStmt, heapWork, static, cond_same'']
    grw [h1.ops, h2.ops]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold probeTbl3BucketProc
    generalize checkCandPrecompProc = cc at h1 ⊢
    simp only [static]
    have := h1.peak; norm_num; omega
  · unfold probeTbl3BucketProc
    generalize checkCandPrecompProc = cc at h1 ⊢
    simp only [static]
    have := h1.stack; omega
  · unfold probeTbl3BucketProc
    simp only [h1.ancillas, h2.ancillas, static]
  · unfold probeTbl3BucketProc; simp only [static]

/-- Load header at `b3Off`, compute bucket count under `gen3`, advance `b3Off += 1024`, and probe `tbl3[b3]`. -/
@[expose] proc tbl3ProbeProc
    (in t_vec : vec 512)
    (in gen3 : vec 1)
    (in candR : vec 1024)
    (var heap : vec HeapSize)
    (var b3Off : vec 8)
    (var found : vec 1)
    (var secretOut : vec 512)
    using Arity.empty.withCoin.qsig :=
  var hdr : vec 2
  var cnt : vec 1
  var c1024 : vec 1
  heapLoadStmt 2 le_2_1024 b3Off heap hdr
  if hdr[0] = gen3[0] then
    cnt[0] := hdr[1]
  else
    cnt[0] := 0
  c1024[0] := 1024
  vec8AddWordProc c1024 b3Off
  probeTbl3BucketProc t_vec candR cnt heap b3Off found secretOut

set_option maxHeartbeats 800000 in
lemma den_tbl3ProbeProc
    (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329) (gen3 : ℕ)
    (candR : MitMEntry) (hR_bd : EntryBounded 2 candR)
    (b3 : Fin 2 → Fin 74 → Fin 8)
    (b3Off : Fin 8 → Crypto.Word) (hb3Off : natOfWords b3Off = addrTbl3 b3)
    (heap : Fin HeapSize → Crypto.Word)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry)
    (hT3 : Tbl3Models heap tbl3 gen3)
    (hT3_bd : ∀ b c, c ∈ tbl3 b → EntryBounded 2 c)
    (found0 : Option (Fin (2 * 256) → Crypto.Word))
    (foundW : Fin 1 → Crypto.Word) (secW : Fin 512 → Crypto.Word)
    (hfound : FoundModels foundW secW found0) :
    let found' := (tbl3 b3).foldl (fun acc candL =>
      match acc with
      | some w => some w
      | none =>
        if checkCandPrecomp t candL.1 candR.1 candL.2 candR.2 then
          some (secretWordsOf (candL.1 + candR.1))
        else none) found0
    ∃ b3Off' foundW' secW',
      ⟦tbl3ProbeProc⟧ (wordsOfVecT t, fun _ => BitVec.ofNat 64 gen3, wordsOfEntry candR, ())
        (heap, b3Off, foundW, secW, ()) =
        .done (heap, b3Off', foundW', secW', ()) ∧
      FoundModels foundW' secW' found' := by
  intro found'
  have hLoad3 := den_heapLoadStmt 2 le_2_1024 b3Off heap (fun _ => 0)
  have hb3_lt459 : addrTbl3 b3 < 2 ^ 459 := by have := addrTbl3_end_lt b3; omega
  have hm3 : mask459 b3Off = addrTbl3 b3 := by
    rw [mask459_eq_of_lt b3Off (by rw [hb3Off]; exact hb3_lt459), hb3Off]
  have hload_hdr : heapReadWords 2 le_2_1024 heap b3Off =
      fun k : Fin 2 => heap ⟨addrTbl3 b3 + k.1, addrTbl3_lt_heap b3 k.1 (by have := k.2; omega)⟩ := by
    funext k; unfold heapReadWords; exact congrArg heap (Fin.ext (by dsimp; rw [hm3]))
  have hhdr0 : heapReadWords 2 le_2_1024 heap b3Off 0 = heap ⟨addrTbl3 b3, addrTbl3_lt_heap0 b3⟩ := by
    rw [hload_hdr]; exact congrArg heap (Fin.ext (by dsimp))
  have hhdr1 : heapReadWords 2 le_2_1024 heap b3Off 1 =
      heap ⟨addrTbl3 b3 + 1, addrTbl3_lt_heap b3 1 (by omega)⟩ := by
    rw [hload_hdr]; rfl
  have hcnt_eq :
      (if heapReadWords 2 le_2_1024 heap b3Off 0 = BitVec.ofNat 64 gen3 then
        heapReadWords 2 le_2_1024 heap b3Off 1 else 0#64) =
      BitVec.ofNat 64 (tbl3 b3).length := by
    rw [hhdr0, hhdr1]
    by_cases hnil : tbl3 b3 = []
    · rw [ite_eq_right (hT3.nil_ne b3 hnil), hnil]; rfl
    · rw [ite_eq_left (hT3.ne_gen b3 hnil), hT3.ne_cnt b3 hnil]
  have hcnt_upd : ∀ {α : Type} (rest : α),
      (if heapReadWords 2 le_2_1024 heap b3Off ⟨0, by decide⟩ = BitVec.ofNat 64 gen3 then
        (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩
          (heapReadWords 2 le_2_1024 heap b3Off ⟨1, by decide⟩), rest)
      else (fun _ : Fin 1 => (0 : Crypto.Word), rest)).1 =
      fun _ => BitVec.ofNat 64 (tbl3 b3).length := by
    intro α rest; funext k; fin_cases k
    by_cases hge : heapReadWords 2 le_2_1024 heap b3Off 0 = BitVec.ofNat 64 gen3
    · simp only [Fin.mk_zero, Fin.mk_one, hge, ↓reduceIte, Function.update_self] at hcnt_eq ⊢; exact hcnt_eq
    · simp only [Fin.mk_zero, hge, ↓reduceIte] at hcnt_eq ⊢; exact hcnt_eq
  have hcnt_snd : ∀ {α : Type} (rest : α),
      (if heapReadWords 2 le_2_1024 heap b3Off ⟨0, by decide⟩ = BitVec.ofNat 64 gen3 then
        (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩
          (heapReadWords 2 le_2_1024 heap b3Off ⟨1, by decide⟩), rest)
      else (fun _ : Fin 1 => (0 : Crypto.Word), rest)).2 = rest := by
    intro α rest; split_ifs <;> rfl
  let c1024W : Fin 1 → Crypto.Word := Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1024#64
  obtain ⟨b3Off1, hAddB3, hAddB3Val⟩ := den_vec8AddWordProc c1024W b3Off
  have hb3Off1_eq : natOfWords b3Off1 = addrTbl3 b3 + 1024 := by
    have hc : (c1024W 0).toNat = 1024 := by decide
    have hlt512 : addrTbl3 b3 + 1024 < 2 ^ 512 := by
      have h1 := addrTbl3_end_lt b3
      have h2 : (2 ^ 459 : ℕ) < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
      omega
    rw [hAddB3Val, hb3Off, hc, Nat.mod_eq_of_lt hlt512]
  obtain ⟨b3Off2, foundW', secW', hProbe, hfm'⟩ :=
    den_probeTbl3BucketProc t candR hR_bd heap tbl3 gen3 hT3 hT3_bd b3 b3Off1 hb3Off1_eq
      found0 foundW secW hfound
  refine ⟨b3Off2, foundW', secW', ?_, hfm'⟩
  run_proc [tbl3ProbeProc]
  rw [itree_bind_done_of_eq hLoad3]; dsimp only
  simp only [bv_xor_eq_zero_iff]
  have hAddB3' : ⟦vec8AddWordProc⟧ (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1024, ()) (b3Off, ()) =
      .done (b3Off1, ()) := hAddB3
  by_cases hge : heapReadWords 2 le_2_1024 heap b3Off ⟨0, by decide⟩ = BitVec.ofNat 64 gen3
  · rw [ite_eq_left hge]; dsimp only [ITree.bind]
    rw [itree_bind_done_of_eq hAddB3']; dsimp only
    have hcnt1 : Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩
        (heapReadWords 2 le_2_1024 heap b3Off ⟨1, by decide⟩) =
        fun _ => BitVec.ofNat 64 (tbl3 b3).length := by
      funext k; fin_cases k
      simp only [Fin.mk_zero, Fin.mk_one, hge, ↓reduceIte, Function.update_self] at hcnt_eq ⊢; exact hcnt_eq
    rw [hcnt1, itree_map_done_of_eq hProbe]
  · rw [ite_eq_right hge]; dsimp only [ITree.bind]
    rw [itree_bind_done_of_eq hAddB3']; dsimp only
    have hcnt0 : (fun _ : Fin 1 => (0 : Crypto.Word)) =
        fun _ => BitVec.ofNat 64 (tbl3 b3).length := by
      funext k; fin_cases k
      simp only [Fin.mk_zero, hge, ↓reduceIte] at hcnt_eq ⊢; exact hcnt_eq
    rw [hcnt0, itree_map_done_of_eq hProbe]

lemma litHeapOk_tbl3ProbeProc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E tbl3ProbeProc := by
  unfold tbl3ProbeProc
  simp only [LitHeapOk, true_and, and_true,
    litHeapOk_of_primFree _ primFree_vec8AddWordProc]
  refine ⟨litHeapOk_heapLoadStmt 2 le_2_1024 _ ?_,
    litHeapOk_probeTbl3BucketProc _ ?_⟩ <;>
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slotsWith,
    mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

theorem heapStatic_tbl3ProbeProc :
    HeapStatic tbl3ProbeProc 600000 4970000 (2 ^ 40) 4096 0 := by
  have h1 := heapStatic_of_procStatic static_vec8AddWordProc primFree_vec8AddWordProc
  have h2 := heapStatic_probeTbl3BucketProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold tbl3ProbeProc
    simp only [heapLoadStmt, heapWork, static, cond_same'']
    grw [h1.copies, h2.copies]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold tbl3ProbeProc
    simp only [heapLoadStmt, heapWork, static, cond_same'']
    grw [h1.ops, h2.ops]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold tbl3ProbeProc
    generalize probeTbl3BucketProc = prb at h2 ⊢
    simp only [static]
    have := h2.peak; norm_num; omega
  · unfold tbl3ProbeProc
    generalize probeTbl3BucketProc = prb at h2 ⊢
    simp only [static]
    have := h2.stack; omega
  · unfold tbl3ProbeProc; simp only [h1.ancillas, h2.ancillas, static]
  · unfold tbl3ProbeProc; simp only [static]

/-- Probe branch of Pass 2c: loads `v1 = tbl2[b2][j]`, increments `j` and `jOff`, computes
`candR = v1 + v2` and `b3 = bucket8Vec (tRoot t - projRootOfEntry candR + δ)`, and calls `tbl3ProbeProc`. -/
@[expose] proc flatCursorRightEmitProc
    (in t_vec : vec 512)
    (in delta : vec 148)
    (in gen3 : vec 1)
    (in v2 : vec 1024)
    (var heap : vec HeapSize)
    (var j : vec 1)
    (var jOff : vec 8)
    (var found : vec 1)
    (var secretOut : vec 512)
    using Arity.empty.withCoin.qsig :=
  var v1 : vec 1024
  var candR : vec 1024
  var rootH : vec 148
  var b3Off : vec 8
  var c1024 : vec 1
  heapLoadStmt 1024 le_1024_1024 jOff heap v1
  j[0] := j[0] + 1
  c1024[0] := 1024
  vec8AddWordProc c1024 jOff
  addEntryProc v1 v2 candR
  rootHashRightProc t_vec candR delta rootH
  addrTbl3Proc rootH b3Off
  tbl3ProbeProc t_vec gen3 candR heap b3Off found secretOut

set_option maxHeartbeats 800000 in
lemma den_flatCursorRightEmitProc
    (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329)
    (δ : Fin 2 → Fin 74 → ZMod 3329) (gen2 gen3 : ℕ)
    (v2 : MitMEntry) (hv2_bd : EntryBounded 1 v2)
    (heap : Fin HeapSize → Crypto.Word)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry)
    (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap tbl3 gen3)
    (hT2_bd : ∀ b2 v, v ∈ tbl2 b2 → EntryBounded 1 v)
    (hT3_bd : ∀ b3 c, c ∈ tbl3 b3 → EntryBounded 2 c)
    (b2 : Fin 2 → Fin 16 → ZMod 3329)
    (jNat : ℕ) (hj : jNat < (tbl2 b2).length)
    (jW : Fin 1 → Crypto.Word) (hjW : jW 0 = BitVec.ofNat 64 jNat)
    (jOffW : Fin 8 → Crypto.Word) (hjOff : natOfWords jOffW = addrTbl2 b2 + (1024 + 1024 * jNat))
    (found0 : Option (Fin (2 * 256) → Crypto.Word))
    (foundW : Fin 1 → Crypto.Word) (secW : Fin 512 → Crypto.Word)
    (hfound : FoundModels foundW secW found0) :
    let v1 := (tbl2 b2)[jNat]
    let found' := emitRightProbe t δ tbl3 v1 v2 found0
    ∃ jW' jOff' foundW' secW',
      ⟦flatCursorRightEmitProc⟧ (wordsOfVecT t, wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3,
        wordsOfEntry v2, ()) (heap, jW, jOffW, foundW, secW, ()) =
        .done (heap, jW', jOff', foundW', secW', ()) ∧
      jW' 0 = BitVec.ofNat 64 (jNat + 1) ∧
      natOfWords jOff' = addrTbl2 b2 + (1024 + 1024 * (jNat + 1)) ∧
      FoundModels foundW' secW' found' := by
  intro v1 found'
  set candR := addEntry v1 v2
  set b3 := bucket8Vec (tRoot t - projRootOfEntry candR + δ)
  have hblen_le : (tbl2 b2).length ≤ paramK2 := hT2.len_le b2
  have hb2_ne : tbl2 b2 ≠ [] := by intro h0; rw [h0] at hj; simp at hj
  have hj_toNat : (jW 0).toNat = jNat := by
    rw [hjW, BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl,
      Nat.mod_eq_of_lt (by unfold paramK2 at hblen_le; omega)]
  have hjOff_lt459 : addrTbl2 b2 + (1024 + 1024 * jNat) < 2 ^ 459 := by
    have h1 := addrTbl2_end_lt b2; have h2 := baseTbl3_lt_bound459
    have h3 : 1024 + 1024 * jNat < 2 ^ 59 := by
      have hpow : 1024 * (paramK2 + 1) ≤ 2 ^ 59 := by unfold paramK2; norm_num
      omega
    omega
  have hmj : mask459 jOffW = addrTbl2 b2 + (1024 + 1024 * jNat) := by
    rw [mask459_eq_of_lt jOffW (by rw [hjOff]; exact hjOff_lt459), hjOff]
  have hread_v1 : heapReadWords 1024 le_1024_1024 heap jOffW = wordsOfEntry v1 := by
    funext k; unfold heapReadWords
    exact (congrArg heap (Fin.ext (by dsimp; rw [hmj]; omega))).trans
      (hT2.ne_entry b2 hb2_ne jNat hj k)
  have hLoadV1 := den_heapLoadStmt 1024 le_1024_1024 jOffW heap (fun _ => 0)
  let c1024W : Fin 1 → Crypto.Word := Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1024#64
  obtain ⟨jOff', hAddJOff, hAddJOffVal⟩ := den_vec8AddWordProc c1024W jOffW
  have hjOff'_eq : natOfWords jOff' = addrTbl2 b2 + (1024 + 1024 * (jNat + 1)) := by
    have hc : (c1024W 0).toNat = 1024 := by decide
    have hlt512 : addrTbl2 b2 + (1024 + 1024 * jNat) + 1024 < 2 ^ 512 := by
      have h1 : (2 ^ 459 : ℕ) < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
      omega
    rw [hAddJOffVal, hjOff, hc, Nat.mod_eq_of_lt hlt512]; ring
  have hjW'_eq : (Function.update jW ⟨0, by decide⟩ (jW ⟨0, by decide⟩ + 1)) 0 =
      BitVec.ofNat 64 (jNat + 1) := by
    simp only [Fin.mk_zero, Function.update_self]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hj_toNat, show (1 : Crypto.Word).toNat = 1 by decide,
      BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl,
      Nat.mod_eq_of_lt (by unfold paramK2 at hblen_le; omega)]
  have hAddE := den_addEntryProc v1 v2 (fun _ => 0)
  have hRootH := den_rootHashRightProc t candR δ (fun _ => 0)
  obtain ⟨b3Off, hAddr3, hAddr3Val⟩ := den_addrTbl3Proc (tRoot t - projRootOfEntry candR + δ) (fun _ => 0)
  have hR_bd : EntryBounded 2 candR :=
    entryBounded_addEntry (hT2_bd b2 v1 (List.getElem_mem hj)) hv2_bd
  obtain ⟨b3Off2, foundW', secW', hProbe, hfm'⟩ :=
    den_tbl3ProbeProc t gen3 candR hR_bd b3 b3Off hAddr3Val heap tbl3 hT3 hT3_bd
      found0 foundW secW hfound
  refine ⟨Function.update jW ⟨0, by decide⟩ (jW ⟨0, by decide⟩ + 1), jOff', foundW', secW',
    ?_, hjW'_eq, hjOff'_eq, hfm'⟩
  run_proc [flatCursorRightEmitProc]
  rw [itree_bind_done_of_eq hLoadV1]; dsimp only
  rw [hread_v1]
  have hAddJOff' : ⟦vec8AddWordProc⟧ (Function.update (fun _ : Fin 1 => (0 : Crypto.Word)) ⟨0, by decide⟩ 1024, ()) (jOffW, ()) =
      .done (jOff', ()) := hAddJOff
  rw [itree_bind_done_of_eq hAddJOff']; dsimp only
  rw [itree_bind_done_of_eq hAddE]; dsimp only
  rw [itree_bind_done_of_eq hRootH]; dsimp only
  rw [itree_bind_done_of_eq hAddr3]; dsimp only
  rw [itree_map_done_of_eq hProbe]

lemma litHeapOk_flatCursorRightEmitProc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E flatCursorRightEmitProc := by
  unfold flatCursorRightEmitProc
  simp only [LitHeapOk, true_and,
    litHeapOk_of_primFree _ primFree_vec8AddWordProc,
    litHeapOk_of_primFree _ primFree_addEntryProc,
    litHeapOk_of_primFree _ primFree_rootHashRightProc,
    litHeapOk_of_primFree _ primFree_addrTbl3Proc]
  refine ⟨litHeapOk_heapLoadStmt 1024 le_1024_1024 _ ?_,
    litHeapOk_tbl3ProbeProc _ ?_⟩ <;>
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slotsWith,
    mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

theorem heapStatic_flatCursorRightEmitProc :
    HeapStatic flatCursorRightEmitProc 695000 5550000 (2 ^ 40) 8192 0 := by
  have h2 := heapStatic_of_procStatic static_vec8AddWordProc primFree_vec8AddWordProc
  have h3 := heapStatic_of_procStatic static_addEntryProc primFree_addEntryProc
  have h4 := heapStatic_of_procStatic static_rootHashRightProc primFree_rootHashRightProc
  have h5 := heapStatic_of_procStatic static_addrTbl3Proc primFree_addrTbl3Proc
  have h6 := heapStatic_tbl3ProbeProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold flatCursorRightEmitProc
    simp only [heapLoadStmt, heapWork, static, cond_same'']
    grw [h2.copies, h3.copies, h4.copies, h5.copies, h6.copies]
    simp only [← Nat.cast_add, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold flatCursorRightEmitProc
    simp only [heapLoadStmt, heapWork, static, cond_same'']
    grw [h2.ops, h3.ops, h4.ops, h5.ops, h6.ops]
    simp only [← Nat.cast_add, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold flatCursorRightEmitProc
    generalize tbl3ProbeProc = prb at h6 ⊢
    generalize addEntryProc = ae at h3 ⊢
    generalize addrTbl3Proc = a3 at h5 ⊢
    simp only [static]
    have := h6.peak; have := h3.peak; have := h5.peak; norm_num; omega
  · unfold flatCursorRightEmitProc
    generalize tbl3ProbeProc = prb at h6 ⊢
    generalize addEntryProc = ae at h3 ⊢
    generalize addrTbl3Proc = a3 at h5 ⊢
    simp only [static]
    have := h6.stack; have := h3.stack; have := h5.stack; omega
  · unfold flatCursorRightEmitProc
    simp only [h2.ancillas, h3.ancillas, h4.ancillas, h5.ancillas, h6.ancillas, static]
  · unfold flatCursorRightEmitProc; simp only [static]

/-- Single tick of Pass 2c (`flatCursorRightProc`). -/
@[expose] proc flatCursorRightStepProc
    (in lenL1b : vec 8)
    (in r2 : vec 32)
    (in gen2 : vec 1)
    (in t_vec : vec 512)
    (in delta : vec 148)
    (in gen3 : vec 1)
    (var heap : vec HeapSize)
    (var iv : vec 8)
    (var v2 : vec 1024)
    (var e2 : vec 32)
    (var wt : vec 1)
    (var j : vec 1)
    (var jOff : vec 8)
    (var blen : vec 1)
    (var found : vec 1)
    (var secretOut : vec 512)
    using Arity.empty.withCoin.qsig :=
  var lt : vec 1
  vec8LtProc iv lenL1b lt
  if lt[0] ≠ 0 then
    if j[0] < blen[0] then
      flatCursorRightEmitProc t_vec delta gen3 v2 heap j jOff found secretOut
    else
      cursorAdvanceProc lenL1b r2 gen2 heap iv v2 e2 wt j jOff blen

/-- Inner 4-loop block of Pass 2c: runs `(2^56)^4 = 2^224` ticks of `flatCursorRightStepProc`. -/
@[expose] proc flatCursorRightLoop4Proc
    (in lenL1b : vec 8)
    (in r2 : vec 32)
    (in gen2 : vec 1)
    (in t_vec : vec 512)
    (in delta : vec 148)
    (in gen3 : vec 1)
    (var heap : vec HeapSize)
    (var iv : vec 8)
    (var v2 : vec 1024)
    (var e2 : vec 32)
    (var wt : vec 1)
    (var j : vec 1)
    (var jOff : vec 8)
    (var blen : vec 1)
    (var found : vec 1)
    (var secretOut : vec 512)
    using Arity.empty.withCoin.qsig :=
  for _ in range (2 ^ 56) do
    for _ in range (2 ^ 56) do
      for _ in range (2 ^ 56) do
        for _ in range (2 ^ 56) do
          flatCursorRightStepProc lenL1b r2 gen2 t_vec delta gen3 heap iv v2 e2 wt j jOff blen found secretOut

/-- Outer 4-loop block of Pass 2c: runs `2^55 * (2^56)^3 = 2^223` calls to `flatCursorRightLoop4Proc`
(total `2^223 * 2^224 = 2^447 = paramCap2` ticks). -/
@[expose] proc flatCursorRightLoopOuterProc
    (in lenL1b : vec 8)
    (in r2 : vec 32)
    (in gen2 : vec 1)
    (in t_vec : vec 512)
    (in delta : vec 148)
    (in gen3 : vec 1)
    (var heap : vec HeapSize)
    (var iv : vec 8)
    (var v2 : vec 1024)
    (var e2 : vec 32)
    (var wt : vec 1)
    (var j : vec 1)
    (var jOff : vec 8)
    (var blen : vec 1)
    (var found : vec 1)
    (var secretOut : vec 512)
    using Arity.empty.withCoin.qsig :=
  for _ in range (2 ^ 55) do
    for _ in range (2 ^ 56) do
      for _ in range (2 ^ 56) do
        for _ in range (2 ^ 56) do
          flatCursorRightLoop4Proc lenL1b r2 gen2 t_vec delta gen3 heap iv v2 e2 wt j jOff blen found secretOut

/-- Pass 2c (`flatCursorRightProc`): initializes the cached cursor and runs `flatCursorRightLoopOuterProc`,
probing Region 5 (`tbl3`) and computing `runFlatCursor paramCap2 L1b tbl2 r2 (emitRightProbe t δ tbl3) found`. -/
@[expose] proc flatCursorRightProc
    (in lenL1b : vec 8)
    (in r2 : vec 32)
    (in gen2 : vec 1)
    (in t_vec : vec 512)
    (in delta : vec 148)
    (in gen3 : vec 1)
    (var heap : vec HeapSize)
    (var found : vec 1)
    (var secretOut : vec 512)
    using Arity.empty.withCoin.qsig :=
  var iv : vec 8
  var v2 : vec 1024
  var e2 : vec 32
  var wt : vec 1
  var j : vec 1
  var jOff : vec 8
  var blen : vec 1
  var lt0 : vec 1
  vec8LtProc iv lenL1b lt0
  if lt0[0] ≠ 0 then
    var vOff0 : vec 8
    addrL1bProc iv vOff0
    heapLoadStmt 1024 le_1024_1024 vOff0 heap v2
    cursorLoadBucketProc r2 gen2 v2 e2 heap jOff blen
  flatCursorRightLoopOuterProc lenL1b r2 gen2 t_vec delta gen3 heap iv v2 e2 wt j jOff blen found secretOut

set_option maxHeartbeats 800000 in
lemma den_flatCursorRightStepProc
    (lenL1bW : Fin 8 → Crypto.Word) (r2 : Fin 2 → Fin 16 → ZMod 3329) (gen2 : ℕ)
    (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329)
    (δ : Fin 2 → Fin 74 → ZMod 3329) (gen3 : ℕ)
    (heap : Fin HeapSize → Crypto.Word)
    (L1b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry)
    (hL1b : L1bModels heap L1b) (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap tbl3 gen3)
    (hL1b_bd : ∀ v ∈ L1b, EntryBounded 1 v)
    (hT2_bd : ∀ b2 v, v ∈ tbl2 b2 → EntryBounded 1 v)
    (hT3_bd : ∀ b3 c, c ∈ tbl3 b3 → EntryBounded 2 c)
    (hlen : natOfWords lenL1bW = L1b.length)
    (st : CursorState (Option (Fin (2 * 256) → Crypto.Word)))
    (ivW : Fin 8 → Crypto.Word) (v2W : Fin 1024 → Crypto.Word)
    (e2W : Fin 32 → Crypto.Word) (wtW : Fin 1 → Crypto.Word)
    (jW : Fin 1 → Crypto.Word) (jOffW : Fin 8 → Crypto.Word) (blenW : Fin 1 → Crypto.Word)
    (foundW : Fin 1 → Crypto.Word) (secW : Fin 512 → Crypto.Word)
    (hinv : CursorCacheInv L1b tbl2 r2 st ivW v2W e2W wtW jW jOffW blenW)
    (hfound : FoundModels foundW secW st.acc) :
    let st' := flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3) st
    ∃ ivW' v2W' e2W' wtW' jW' jOffW' blenW' foundW' secW',
      ⟦flatCursorRightStepProc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
        wordsOfVecT t, wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
        (heap, ivW, v2W, e2W, wtW, jW, jOffW, blenW, foundW, secW, ()) =
        .done (heap, ivW', v2W', e2W', wtW', jW', jOffW', blenW', foundW', secW', ()) ∧
      CursorCacheInv L1b tbl2 r2 st' ivW' v2W' e2W' wtW' jW' jOffW' blenW' ∧
      FoundModels foundW' secW' st'.acc := by
  intro st'
  have hLt := den_vec8LtProc ivW lenL1bW (fun _ => 0)
  by_cases hv : st.i_v < L1b.length
  · obtain ⟨hv2_eq, he2_eq, hwt_eq, hj_le, hjW_eq, hblenW_eq, hjOff_eq⟩ := hinv.active hv
    set v2 := L1b[st.i_v]
    set e2 := (leafAt 32 12 st.i_e).1
    set b2 := r2 - h2OfEntry v2 e2
    have hblen_le : (tbl2 b2).length ≤ paramK2 := hT2.len_le b2
    have hj_toNat : (jW 0).toNat = st.j := by
      rw [hjW_eq, BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl,
        Nat.mod_eq_of_lt (by unfold paramK2 at hblen_le; omega)]
    have hblen_toNat : (blenW 0).toNat = (tbl2 b2).length := by
      rw [hblenW_eq, BitVec.toNat_ofNat, show 2 ^ wordBits = 2 ^ 64 from rfl,
        Nat.mod_eq_of_lt (by unfold paramK2 at hblen_le; omega)]
    have hj_lt_iff : (jW 0 < blenW 0) ↔ st.j < (tbl2 b2).length := by
      rw [BitVec.lt_def, hj_toNat, hblen_toNat]
    by_cases hj : st.j < (tbl2 b2).length
    · obtain ⟨jW', jOff', foundW', secW', hEmit, hjW'_eq, hjOff'_eq, hfm'⟩ :=
        den_flatCursorRightEmitProc t δ gen2 gen3 v2 (hL1b_bd v2 (List.getElem_mem hv))
          heap tbl2 tbl3 hT2 hT3 hT2_bd hT3_bd b2 st.j hj jW hjW_eq jOffW hjOff_eq
          st.acc foundW secW hfound
      have hst'_eq : st' = ⟨st.i_v, st.i_e, st.j + 1, emitRightProbe t δ tbl3 (tbl2 b2)[st.j] v2 st.acc⟩ := by
        dsimp only [st', flatCursorStep]; simp only [hv, ↓reduceDIte]; exact dif_pos hj
      have hcache' : CursorCacheInv L1b tbl2 r2 st' ivW v2W e2W wtW jW' jOff' blenW := by
        rw [hst'_eq]
        exact ⟨hinv.iv_le, hinv.iv_eq, hinv.ie_lt, fun _ =>
          ⟨hv2_eq, he2_eq, hwt_eq, Nat.succ_le_of_lt hj, hjW'_eq, hblenW_eq, hjOff'_eq⟩⟩
      refine ⟨ivW, v2W, e2W, wtW, jW', jOff', blenW, foundW', secW', ?_, hcache',
        by rw [hst'_eq]; exact hfm'⟩
      run_proc [flatCursorRightStepProc]
      rw [itree_bind_done_of_eq hLt]; dsimp only
      rw [ite_eq_left (by simp [hinv.iv_eq, hlen, hv])]
      rw [ite_eq_left (by simpa only [Fin.mk_zero] using hj_lt_iff.2 hj)]
      rw [hv2_eq, itree_map_done_of_eq hEmit]; rfl
    · obtain ⟨ivW', v2W', e2W', wtW', jW', jOffW', blenW', hAdv, hcache'⟩ :=
        den_cursorAdvanceProc lenL1bW r2 gen2 heap L1b tbl2 hL1b hT2 hlen st hv
          ivW v2W e2W wtW jW jOffW blenW hinv
      have hst'_eq : st' = if st.i_e + 1 < eLeaf32.card then ⟨st.i_v, st.i_e + 1, 0, st.acc⟩
          else ⟨st.i_v + 1, 0, 0, st.acc⟩ := by
        dsimp only [st', flatCursorStep]; simp only [hv, ↓reduceDIte]; exact dif_neg hj
      refine ⟨ivW', v2W', e2W', wtW', jW', jOffW', blenW', foundW, secW, ?_,
        by rw [hst'_eq]; exact hcache', by rw [hst'_eq]; split_ifs <;> exact hfound⟩
      run_proc [flatCursorRightStepProc]
      rw [itree_bind_done_of_eq hLt]; dsimp only
      rw [ite_eq_left (by simp [hinv.iv_eq, hlen, hv])]
      rw [ite_eq_right (by simpa only [Fin.mk_zero] using mt hj_lt_iff.1 hj)]
      rw [itree_map_done_of_eq hAdv]; rfl
  · have hst'_eq : st' = st := by dsimp only [st', flatCursorStep]; simp only [hv, ↓reduceDIte]
    refine ⟨ivW, v2W, e2W, wtW, jW, jOffW, blenW, foundW, secW, ?_,
      by rw [hst'_eq]; exact hinv, by rw [hst'_eq]; exact hfound⟩
    run_proc [flatCursorRightStepProc]
    rw [itree_bind_done_of_eq hLt]; dsimp only
    rw [ite_eq_right (by simp [hinv.iv_eq, hlen, hv])]; rfl

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma den_flatCursorRightLoop4Proc
    (lenL1bW : Fin 8 → Crypto.Word) (r2 : Fin 2 → Fin 16 → ZMod 3329) (gen2 : ℕ)
    (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329)
    (δ : Fin 2 → Fin 74 → ZMod 3329) (gen3 : ℕ)
    (heap : Fin HeapSize → Crypto.Word)
    (L1b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry)
    (hL1b : L1bModels heap L1b) (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap tbl3 gen3)
    (hL1b_bd : ∀ v ∈ L1b, EntryBounded 1 v)
    (hT2_bd : ∀ b2 v, v ∈ tbl2 b2 → EntryBounded 1 v)
    (hT3_bd : ∀ b3 c, c ∈ tbl3 b3 → EntryBounded 2 c)
    (hlen : natOfWords lenL1bW = L1b.length)
    (st : CursorState (Option (Fin (2 * 256) → Crypto.Word)))
    (ivW : Fin 8 → Crypto.Word) (v2W : Fin 1024 → Crypto.Word)
    (e2W : Fin 32 → Crypto.Word) (wtW : Fin 1 → Crypto.Word)
    (jW : Fin 1 → Crypto.Word) (jOffW : Fin 8 → Crypto.Word) (blenW : Fin 1 → Crypto.Word)
    (foundW : Fin 1 → Crypto.Word) (secW : Fin 512 → Crypto.Word)
    (hinv : CursorCacheInv L1b tbl2 r2 st ivW v2W e2W wtW jW jOffW blenW)
    (hfound : FoundModels foundW secW st.acc)
    (N : ℕ) (hN : N = 2 ^ 224) :
    ∃ ivW' v2W' e2W' wtW' jW' jOffW' blenW' foundW' secW',
      ⟦flatCursorRightLoop4Proc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
        wordsOfVecT t, wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
        (heap, ivW, v2W, e2W, wtW, jW, jOffW, blenW, foundW, secW, ()) =
        .done (heap, ivW', v2W', e2W', wtW', jW', jOffW', blenW', foundW', secW', ()) ∧
      CursorCacheInv L1b tbl2 r2 (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) N st)
        ivW' v2W' e2W' wtW' jW' jOffW' blenW' ∧
      FoundModels foundW' secW' (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) N st).acc := by
  let RState := (Fin HeapSize → Crypto.Word) × (Fin 8 → Crypto.Word) × (Fin 1024 → Crypto.Word) ×
    (Fin 32 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) ×
    (Fin 8 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) ×
    (Fin 512 → Crypto.Word) × Unit
  let Inv (k : ℕ) (x : RState) : Prop :=
    x.1 = heap ∧
    CursorCacheInv L1b tbl2 r2 (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) k st)
      x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 ∧
    FoundModels x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1
      (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) k st).acc
  have hstep : ∀ k < N, ∀ x : RState, Inv k x →
      ∃ x' : RState,
        ⟦flatCursorRightStepProc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
          wordsOfVecT t, wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
          (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
           x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, ()) = .done x' ∧
        Inv (k + 1) x' := by
    intro k _ x ⟨hhp, hc, hfm⟩
    rcases x with ⟨hp, iv0, v20, e20, wt0, j0, jOff0, blen0, f0, s0, ⟨⟩⟩
    dsimp only at hhp hc hfm; cases hhp
    obtain ⟨iv', v2', e2', wt', j', jOff', blen', f', s', hden, hc', hfm'⟩ :=
      den_flatCursorRightStepProc lenL1bW r2 gen2 t δ gen3 heap L1b tbl2 tbl3
        hL1b hT2 hT3 hL1b_bd hT2_bd hT3_bd hlen
        (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) k st)
        iv0 v20 e20 wt0 j0 jOff0 blen0 f0 s0 hc hfm
    have hiter : Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) (k + 1) st =
        flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)
          (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) k st) :=
      Function.iterate_succ_apply' _ k _
    exact ⟨(heap, iv', v2', e2', wt', j', jOff', blen', f', s', ()), hden, rfl,
      by rw [hiter]; exact hc', by rw [hiter]; exact hfm'⟩
  obtain ⟨x', hloop, hhp', hc', hfm'⟩ := forM_nest4_56_inv N hN
    (fun w' : RState =>
      ⟦flatCursorRightStepProc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
        wordsOfVecT t, wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
        (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, w'.2.2.2.2.2.1, w'.2.2.2.2.2.2.1,
         w'.2.2.2.2.2.2.2.1, w'.2.2.2.2.2.2.2.2.1, w'.2.2.2.2.2.2.2.2.2.1, ()))
    Inv hstep
    (x0 := (heap, ivW, v2W, e2W, wtW, jW, jOffW, blenW, foundW, secW, ()))
    ⟨rfl, hinv, hfound⟩
  have hloop' :
      forM (fun (_ : Fin (2 ^ 56)) (x1 : RState) =>
        forM (fun (_ : Fin (2 ^ 56)) (x2 : RState) =>
          forM (fun (_ : Fin (2 ^ 56)) (x3 : RState) =>
            forM (fun (_ : Fin (2 ^ 56)) (x4 : RState) =>
              ⟦flatCursorRightStepProc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
                wordsOfVecT t, wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
                (x4.1, x4.2.1, x4.2.2.1, x4.2.2.2.1, x4.2.2.2.2.1, x4.2.2.2.2.2.1, x4.2.2.2.2.2.2.1,
                 x4.2.2.2.2.2.2.2.1, x4.2.2.2.2.2.2.2.2.1, x4.2.2.2.2.2.2.2.2.2.1, ())) x3) x2) x1)
        (heap, ivW, v2W, e2W, wtW, jW, jOffW, blenW, foundW, secW, ()) =
      .done (heap, x'.2.1, x'.2.2.1, x'.2.2.2.1, x'.2.2.2.2.1, x'.2.2.2.2.2.1,
        x'.2.2.2.2.2.2.1, x'.2.2.2.2.2.2.2.1, x'.2.2.2.2.2.2.2.2.1, x'.2.2.2.2.2.2.2.2.2.1, ()) :=
    hloop.trans (congrArg ITree.done (Prod.ext hhp' rfl))
  refine ⟨x'.2.1, x'.2.2.1, x'.2.2.2.1, x'.2.2.2.2.1, x'.2.2.2.2.2.1, x'.2.2.2.2.2.2.1,
    x'.2.2.2.2.2.2.2.1, x'.2.2.2.2.2.2.2.2.1, x'.2.2.2.2.2.2.2.2.2.1, ?_, hc', hfm'⟩
  run_proc [flatCursorRightLoop4Proc]
  generalize (⟦flatCursorRightStepProc⟧ : _) = stepDen at hloop' ⊢
  refine forM_congr_eq (fun _ x1 => ?_) rfl hloop'
  rw [itree_map_id_of_eq (fun ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ => by cases x1.2.2.2.2.2.2.2.2.2.2; rfl)]
  refine forM_congr_eq (fun _ x2 => ?_) (by rcases x1 with ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
  rw [itree_map_id_of_eq (fun ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ => by cases x2.2.2.2.2.2.2.2.2.2.2; rfl)]
  refine forM_congr_eq (fun _ x3 => ?_) (by rcases x2 with ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
  rw [itree_map_id_of_eq (fun ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ => by cases x3.2.2.2.2.2.2.2.2.2.2; rfl)]
  refine forM_congr_eq (fun _ x4 => ?_) (by rcases x3 with ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
  rw [itree_map_id_of_eq (fun ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ => by cases x4.2.2.2.2.2.2.2.2.2.2; rfl)]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma den_flatCursorRightLoopOuterProc
    (lenL1bW : Fin 8 → Crypto.Word) (r2 : Fin 2 → Fin 16 → ZMod 3329) (gen2 : ℕ)
    (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329)
    (δ : Fin 2 → Fin 74 → ZMod 3329) (gen3 : ℕ)
    (heap : Fin HeapSize → Crypto.Word)
    (L1b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry)
    (hL1b : L1bModels heap L1b) (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap tbl3 gen3)
    (hL1b_bd : ∀ v ∈ L1b, EntryBounded 1 v)
    (hT2_bd : ∀ b2 v, v ∈ tbl2 b2 → EntryBounded 1 v)
    (hT3_bd : ∀ b3 c, c ∈ tbl3 b3 → EntryBounded 2 c)
    (hlen : natOfWords lenL1bW = L1b.length)
    (st : CursorState (Option (Fin (2 * 256) → Crypto.Word)))
    (ivW : Fin 8 → Crypto.Word) (v2W : Fin 1024 → Crypto.Word)
    (e2W : Fin 32 → Crypto.Word) (wtW : Fin 1 → Crypto.Word)
    (jW : Fin 1 → Crypto.Word) (jOffW : Fin 8 → Crypto.Word) (blenW : Fin 1 → Crypto.Word)
    (foundW : Fin 1 → Crypto.Word) (secW : Fin 512 → Crypto.Word)
    (hinv : CursorCacheInv L1b tbl2 r2 st ivW v2W e2W wtW jW jOffW blenW)
    (hfound : FoundModels foundW secW st.acc) :
    ∃ ivW' v2W' e2W' wtW' jW' jOffW' blenW' foundW' secW',
      ⟦flatCursorRightLoopOuterProc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
        wordsOfVecT t, wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
        (heap, ivW, v2W, e2W, wtW, jW, jOffW, blenW, foundW, secW, ()) =
        .done (heap, ivW', v2W', e2W', wtW', jW', jOffW', blenW', foundW', secW', ()) ∧
      CursorCacheInv L1b tbl2 r2 (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) paramCap2 st)
        ivW' v2W' e2W' wtW' jW' jOffW' blenW' ∧
      FoundModels foundW' secW' (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) paramCap2 st).acc := by
  suffices hgen : ∀ (N3 N4 : ℕ), N3 = 2 ^ 223 → N4 = 2 ^ 224 →
    ∃ ivW' v2W' e2W' wtW' jW' jOffW' blenW' foundW' secW',
      ⟦flatCursorRightLoopOuterProc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
        wordsOfVecT t, wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
        (heap, ivW, v2W, e2W, wtW, jW, jOffW, blenW, foundW, secW, ()) =
        .done (heap, ivW', v2W', e2W', wtW', jW', jOffW', blenW', foundW', secW', ()) ∧
      CursorCacheInv L1b tbl2 r2 (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) paramCap2 st)
        ivW' v2W' e2W' wtW' jW' jOffW' blenW' ∧
      FoundModels foundW' secW' (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) paramCap2 st).acc
    from hgen (2 ^ 223) (2 ^ 224) rfl rfl
  intro N3 N4 hN3 hN4
  let RState := (Fin HeapSize → Crypto.Word) × (Fin 8 → Crypto.Word) × (Fin 1024 → Crypto.Word) ×
    (Fin 32 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) ×
    (Fin 8 → Crypto.Word) × (Fin 1 → Crypto.Word) × (Fin 1 → Crypto.Word) ×
    (Fin 512 → Crypto.Word) × Unit
  let Inv (k : ℕ) (x : RState) : Prop :=
    x.1 = heap ∧
    CursorCacheInv L1b tbl2 r2 (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) (k * N4) st)
      x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 ∧
    FoundModels x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1
      (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) (k * N4) st).acc
  have hst_final :
      Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) (N3 * N4) st =
      Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) paramCap2 st :=
    congrArg (fun n => Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) n st)
      (by rw [hN3, hN4]; unfold paramCap2; rw [← pow_add])
  have hstep : ∀ k < N3, ∀ x : RState, Inv k x →
      ∃ x' : RState,
        ⟦flatCursorRightLoop4Proc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
          wordsOfVecT t, wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
          (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
           x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, ()) = .done x' ∧
        Inv (k + 1) x' := by
    intro k _ x ⟨hhp, hc, hfm⟩
    rcases x with ⟨hp, iv0, v20, e20, wt0, j0, jOff0, blen0, f0, s0, ⟨⟩⟩
    dsimp only at hhp hc hfm; cases hhp
    obtain ⟨iv', v2', e2', wt', j', jOff', blen', f', s', hden, hc', hfm'⟩ :=
      den_flatCursorRightLoop4Proc lenL1bW r2 gen2 t δ gen3 heap L1b tbl2 tbl3
        hL1b hT2 hT3 hL1b_bd hT2_bd hT3_bd hlen
        (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) (k * N4) st)
        iv0 v20 e20 wt0 j0 jOff0 blen0 f0 s0 hc hfm N4 hN4
    have hiter :
        Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) ((k + 1) * N4) st =
        Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) N4
          (Nat.iterate (flatCursorStep L1b tbl2 r2 (emitRightProbe t δ tbl3)) (k * N4) st) := by
      rw [show (k + 1) * N4 = N4 + k * N4 by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm],
        Function.iterate_add_apply]
    exact ⟨(heap, iv', v2', e2', wt', j', jOff', blen', f', s', ()), hden, rfl,
      Eq.subst (motive := fun s => CursorCacheInv L1b tbl2 r2 s iv' v2' e2' wt' j' jOff' blen') hiter.symm hc',
      Eq.subst (motive := fun s => FoundModels f' s' s.acc) hiter.symm hfm'⟩
  obtain ⟨x', hloop, hhp', hc', hfm'⟩ := forM_nest4_55_56_inv N3 hN3
    (fun w' : RState =>
      ⟦flatCursorRightLoop4Proc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
        wordsOfVecT t, wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
        (w'.1, w'.2.1, w'.2.2.1, w'.2.2.2.1, w'.2.2.2.2.1, w'.2.2.2.2.2.1, w'.2.2.2.2.2.2.1,
         w'.2.2.2.2.2.2.2.1, w'.2.2.2.2.2.2.2.2.1, w'.2.2.2.2.2.2.2.2.2.1, ()))
    Inv hstep (x0 := (heap, ivW, v2W, e2W, wtW, jW, jOffW, blenW, foundW, secW, ()))
    ⟨rfl, by simpa using hinv, by simpa using hfound⟩
  have hloop' :
      forM (fun (_ : Fin (2 ^ 55)) (x1 : RState) =>
        forM (fun (_ : Fin (2 ^ 56)) (x2 : RState) =>
          forM (fun (_ : Fin (2 ^ 56)) (x3 : RState) =>
            forM (fun (_ : Fin (2 ^ 56)) (x4 : RState) =>
              ⟦flatCursorRightLoop4Proc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
                wordsOfVecT t, wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
                (x4.1, x4.2.1, x4.2.2.1, x4.2.2.2.1, x4.2.2.2.2.1, x4.2.2.2.2.2.1, x4.2.2.2.2.2.2.1,
                 x4.2.2.2.2.2.2.2.1, x4.2.2.2.2.2.2.2.2.1, x4.2.2.2.2.2.2.2.2.2.1, ())) x3) x2) x1)
        (heap, ivW, v2W, e2W, wtW, jW, jOffW, blenW, foundW, secW, ()) =
      .done (heap, x'.2.1, x'.2.2.1, x'.2.2.2.1, x'.2.2.2.2.1, x'.2.2.2.2.2.1,
        x'.2.2.2.2.2.2.1, x'.2.2.2.2.2.2.2.1, x'.2.2.2.2.2.2.2.2.1, x'.2.2.2.2.2.2.2.2.2.1, ()) :=
    hloop.trans (congrArg ITree.done (Prod.ext hhp' rfl))
  refine ⟨x'.2.1, x'.2.2.1, x'.2.2.2.1, x'.2.2.2.2.1, x'.2.2.2.2.2.1, x'.2.2.2.2.2.2.1,
    x'.2.2.2.2.2.2.2.1, x'.2.2.2.2.2.2.2.2.1, x'.2.2.2.2.2.2.2.2.2.1, ?_,
    Eq.subst (motive := fun s => CursorCacheInv L1b tbl2 r2 s x'.2.1 x'.2.2.1 x'.2.2.2.1 x'.2.2.2.2.1 x'.2.2.2.2.2.1 x'.2.2.2.2.2.2.1 x'.2.2.2.2.2.2.2.1) hst_final hc',
    Eq.subst (motive := fun s => FoundModels x'.2.2.2.2.2.2.2.2.1 x'.2.2.2.2.2.2.2.2.2.1 s.acc) hst_final hfm'⟩
  run_proc [flatCursorRightLoopOuterProc]
  generalize (⟦flatCursorRightLoop4Proc⟧ : _) = loop4Den at hloop' ⊢
  refine forM_congr_eq (fun _ x1 => ?_) rfl hloop'
  rw [itree_map_id_of_eq (fun ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ => by cases x1.2.2.2.2.2.2.2.2.2.2; rfl)]
  refine forM_congr_eq (fun _ x2 => ?_) (by rcases x1 with ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
  rw [itree_map_id_of_eq (fun ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ => by cases x2.2.2.2.2.2.2.2.2.2.2; rfl)]
  refine forM_congr_eq (fun _ x3 => ?_) (by rcases x2 with ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
  rw [itree_map_id_of_eq (fun ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ => by cases x3.2.2.2.2.2.2.2.2.2.2; rfl)]
  refine forM_congr_eq (fun _ x4 => ?_) (by rcases x3 with ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl) rfl
  rw [itree_map_id_of_eq (fun ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ => by cases x4.2.2.2.2.2.2.2.2.2.2; rfl)]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
theorem den_flatCursorRightProc
    (lenL1bW : Fin 8 → Crypto.Word) (r2 : Fin 2 → Fin 16 → ZMod 3329) (gen2 : ℕ)
    (t : Fin 2 → NegacyclicMod (2 ^ 8) 3329)
    (δ : Fin 2 → Fin 74 → ZMod 3329) (gen3 : ℕ)
    (heap : Fin HeapSize → Crypto.Word)
    (L1b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry)
    (hL1b : L1bModels heap L1b) (hT2 : Tbl2Models heap tbl2 gen2) (hT3 : Tbl3Models heap tbl3 gen3)
    (hL1b_bd : ∀ v ∈ L1b, EntryBounded 1 v)
    (hT2_bd : ∀ b2 v, v ∈ tbl2 b2 → EntryBounded 1 v)
    (hT3_bd : ∀ b3 c, c ∈ tbl3 b3 → EntryBounded 2 c)
    (hlen : natOfWords lenL1bW = L1b.length)
    (found0 : Option (Fin (2 * 256) → Crypto.Word))
    (foundW0 : Fin 1 → Crypto.Word) (secW0 : Fin 512 → Crypto.Word)
    (hfound0 : FoundModels foundW0 secW0 found0) :
    ∃ foundW' secW',
      ⟦flatCursorRightProc⟧ (lenL1bW, wordsOfHash r2, fun _ => BitVec.ofNat 64 gen2,
        wordsOfVecT t, wordsOfHash δ, fun _ => BitVec.ofNat 64 gen3, ())
        (heap, foundW0, secW0, ()) =
        .done (heap, foundW', secW', ()) ∧
      FoundModels foundW' secW' (runFlatCursor paramCap2 L1b tbl2 r2 (emitRightProbe t δ tbl3) found0) := by
  have hLt0 := den_vec8LtProc (fun _ => 0) lenL1bW (fun _ => 0)
  have hnat0 : natOfWords (fun _ : Fin 8 => (0 : Crypto.Word)) = 0 := by simp [natOfWords_8]
  have h0_card : 0 < eLeaf32.card := by rw [card_eLeaf32_eq]; decide
  by_cases hpos : 0 < L1b.length
  · have h0_cap : 0 < paramCap1 := lt_of_lt_of_le hpos hL1b.len_le
    obtain ⟨vOff0, hAddr0, hAddr0Val⟩ := den_addrL1bProc (fun _ => 0) (by rw [hnat0]; exact h0_cap) (fun _ => 0)
    rw [hnat0] at hAddr0Val
    have hLoad0 := den_heapLoadStmt 1024 le_1024_1024 vOff0 heap (fun _ => 0)
    have hv0_lt459 : addrL1b 0 < 2 ^ 459 := by
      have := addrL1b_end_lt h0_cap
      have : baseTbl2 < 2 ^ 459 := by rw [baseTbl2_eq]; exact Nat.pow_lt_pow_right (by decide) (by decide)
      omega
    have hmv0 : mask459 vOff0 = addrL1b 0 := by
      rw [mask459_eq_of_lt vOff0 (by rw [hAddr0Val]; exact hv0_lt459), hAddr0Val]
    have hread0 : heapReadWords 1024 le_1024_1024 heap vOff0 = wordsOfEntry L1b[0] := by
      funext k; unfold heapReadWords
      exact (congrArg heap (Fin.ext (by dsimp; rw [hmv0]))).trans (hL1b.entry 0 hpos k)
    obtain ⟨jOff0, blen0, hLoadB0, hjOff0_eq, hblen0_eq⟩ :=
      den_cursorLoadBucketProc r2 gen2 L1b[0] (fun _ => 0) (fun _ => by simp)
        heap tbl2 hT2 (fun _ => 0) (fun _ => 0)
    have hinv0 : CursorCacheInv L1b tbl2 r2 (⟨0, 0, 0, found0⟩ : CursorState _)
        (fun _ => 0) (wordsOfEntry L1b[0]) (fun _ => 0) (fun _ => 0) (fun _ => 0) jOff0 blen0 :=
      ⟨Nat.zero_le _, hnat0, h0_card, fun _ =>
        ⟨rfl, rfl, rfl, Nat.zero_le _, rfl, hblen0_eq,
          show natOfWords jOff0 = addrTbl2 (r2 - h2OfEntry L1b[0] (leafAt 32 12 0).1) + (1024 + 1024 * 0) by
            rw [hjOff0_eq]; rfl⟩⟩
    obtain ⟨iv', v2', e2', wt', j', jOff', blen', fW', sW', hOuter, _, hfm'⟩ :=
      den_flatCursorRightLoopOuterProc lenL1bW r2 gen2 t δ gen3 heap L1b tbl2 tbl3
        hL1b hT2 hT3 hL1b_bd hT2_bd hT3_bd hlen ⟨0, 0, 0, found0⟩
        (fun _ => 0) (wordsOfEntry L1b[0]) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) jOff0 blen0 foundW0 secW0 hinv0 hfound0
    refine ⟨fW', sW', ?_, hfm'⟩
    have hwl0 : wordsOfLeaf (fun _ : Fin 32 => (0 : ℤ)) = fun _ => 0 := rfl
    rw [hwl0] at hLoadB0
    run_proc [flatCursorRightProc]
    generalize (⟦flatCursorRightLoopOuterProc⟧ : _) = outerDen at hOuter ⊢
    rw [itree_bind_done_of_eq hLt0]; dsimp only
    rw [ite_eq_left (by simp [hnat0, hlen, hpos])]
    rw [itree_bind_done_of_eq hAddr0]; dsimp only
    rw [itree_bind_done_of_eq hLoad0]; dsimp only
    rw [hread0, itree_map_done_of_eq hLoadB0]; dsimp only [ITree.bind]
    rw [itree_map_done_of_eq hOuter]
  · have hinv0 : CursorCacheInv L1b tbl2 r2 (⟨0, 0, 0, found0⟩ : CursorState _)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
      ⟨Nat.zero_le _, hnat0, h0_card, fun hbad => absurd hbad hpos⟩
    obtain ⟨iv', v2', e2', wt', j', jOff', blen', fW', sW', hOuter, _, hfm'⟩ :=
      den_flatCursorRightLoopOuterProc lenL1bW r2 gen2 t δ gen3 heap L1b tbl2 tbl3
        hL1b hT2 hT3 hL1b_bd hT2_bd hT3_bd hlen ⟨0, 0, 0, found0⟩
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) foundW0 secW0 hinv0 hfound0
    refine ⟨fW', sW', ?_, hfm'⟩
    run_proc [flatCursorRightProc]
    generalize (⟦flatCursorRightLoopOuterProc⟧ : _) = outerDen at hOuter ⊢
    rw [itree_bind_done_of_eq hLt0]; dsimp only
    rw [ite_eq_right (by simp [hnat0, hlen, hpos])]; dsimp only [ITree.bind]
    rw [itree_map_done_of_eq hOuter]

lemma litHeapOk_flatCursorRightStepProc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E flatCursorRightStepProc := by
  unfold flatCursorRightStepProc
  simp only [LitHeapOk, true_and, and_true,
    litHeapOk_of_primFree _ primFree_vec8LtProc]
  refine ⟨litHeapOk_flatCursorRightEmitProc _ ?_, litHeapOk_cursorAdvanceProc _ ?_⟩ <;>
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slotsWith,
    mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

lemma litHeapOk_flatCursorRightLoop4Proc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E flatCursorRightLoop4Proc := by
  unfold flatCursorRightLoop4Proc
  simp only [LitHeapOk]
  refine litHeapOk_flatCursorRightStepProc _ ?_
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slots, LoopArgs.slotsWith,
    withCounter_w, mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

lemma litHeapOk_flatCursorRightLoopOuterProc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E flatCursorRightLoopOuterProc := by
  unfold flatCursorRightLoopOuterProc
  simp only [LitHeapOk]
  refine litHeapOk_flatCursorRightLoop4Proc _ ?_
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slots, LoopArgs.slotsWith,
    withCounter_w, mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

lemma litHeapOk_flatCursorRightProc (E : Env)
    (hheap : E.W.getD 0 (.lit 0) = .mem (.lit heapBaseLit)) :
    LitHeapOk E flatCursorRightProc := by
  unfold flatCursorRightProc
  simp only [LitHeapOk, true_and, and_true,
    litHeapOk_of_primFree _ primFree_vec8LtProc,
    litHeapOk_of_primFree _ primFree_addrL1bProc]
  refine ⟨⟨litHeapOk_heapLoadStmt 1024 le_1024_1024 _ ?_,
      litHeapOk_cursorLoadBucketProc _ ?_⟩,
    litHeapOk_flatCursorRightLoopOuterProc _ ?_⟩ <;>
  simp only [Slots.env, Actuals.slots, Actuals.once, LoopArgs.slots, LoopArgs.slotsWith,
    withCounter_w, mapSlots, Args.toList, Args.map, PlaceArg.erase, Walk.erase, Path.erase,
    Var.loc, Var.ix, envW_W, List.getD_cons_succ, List.getD_cons_zero, hheap, slot_loc_fixed_mem_lit]

theorem heapStatic_flatCursorRightStepProc :
    HeapStatic flatCursorRightStepProc 700000 5560000 (2 ^ 40) 10240 0 := by
  have h1 := heapStatic_of_procStatic static_vec8LtProc primFree_vec8LtProc
  have h6 := heapStatic_flatCursorRightEmitProc
  have h7 := heapStatic_cursorAdvanceProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold flatCursorRightStepProc
    simp only [heapWork, static, cond_same'']
    grw [h1.copies, h6.copies, h7.copies]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold flatCursorRightStepProc
    simp only [heapWork, static, cond_same'']
    grw [h1.ops, h6.ops, h7.ops]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    omega
  · unfold flatCursorRightStepProc
    generalize cursorAdvanceProc = adv at h7 ⊢
    generalize flatCursorRightEmitProc = em at h6 ⊢
    simp only [static]
    have := h7.peak; have := h6.peak; norm_num; omega
  · unfold flatCursorRightStepProc
    generalize cursorAdvanceProc = adv at h7 ⊢
    generalize flatCursorRightEmitProc = em at h6 ⊢
    simp only [static]
    have := h7.stack; have := h6.stack; omega
  · unfold flatCursorRightStepProc
    simp only [h1.ancillas, h6.ancillas, h7.ancillas, static]
  · unfold flatCursorRightStepProc; simp only [static]

theorem heapStatic_flatCursorRightLoop4Proc :
    HeapStatic flatCursorRightLoop4Proc (2 ^ 224 * 702000) (2 ^ 224 * 5565000) (2 ^ 60) 12288 0 := by
  have hs := heapStatic_flatCursorRightStepProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold flatCursorRightLoop4Proc
    simp only [heapWork, static, Nat.cast_zero, zero_add]
    grw [hs.copies]
    simp only [← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    exact nest4_56_copies (by omega) (by omega) (by omega) (by omega) (by omega)
  · unfold flatCursorRightLoop4Proc
    simp only [heapWork, static, zero_add]
    grw [hs.ops]
    simp only [← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    exact nest4_56_tight (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · unfold flatCursorRightLoop4Proc
    generalize flatCursorRightStepProc = stp at hs ⊢
    simp only [static]
    have := hs.peak; norm_num; omega
  · unfold flatCursorRightLoop4Proc
    generalize flatCursorRightStepProc = stp at hs ⊢
    simp only [static]
    have := hs.stack; omega
  · unfold flatCursorRightLoop4Proc; simp only [hs.ancillas, static]
  · unfold flatCursorRightLoop4Proc; simp only [static]

theorem heapStatic_flatCursorRightLoopOuterProc :
    HeapStatic flatCursorRightLoopOuterProc (2 ^ 447 * 704000) (2 ^ 447 * 5568000) (2 ^ 60) 14336 0 := by
  have hs := heapStatic_flatCursorRightLoop4Proc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold flatCursorRightLoopOuterProc
    simp only [heapWork, static, Nat.cast_zero, zero_add]
    grw [hs.copies]
    simp only [← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    exact nest4_55_56_224_copies (by omega) (by omega) (by omega) (by omega) (by omega)
  · unfold flatCursorRightLoopOuterProc
    simp only [heapWork, static, zero_add]
    grw [hs.ops]
    simp only [← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    exact nest4_55_56_224_tight (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · unfold flatCursorRightLoopOuterProc
    generalize flatCursorRightLoop4Proc = stp at hs ⊢
    simp only [static]
    have := hs.peak; norm_num; omega
  · unfold flatCursorRightLoopOuterProc
    generalize flatCursorRightLoop4Proc = stp at hs ⊢
    simp only [static]
    have := hs.stack; omega
  · unfold flatCursorRightLoopOuterProc; simp only [hs.ancillas, static]
  · unfold flatCursorRightLoopOuterProc; simp only [static]

theorem heapStatic_flatCursorRightProc :
    HeapStatic flatCursorRightProc (2 ^ 447 * 705000) (2 ^ 447 * 5570000) (2 ^ 60) 16384 0 := by
  have h1 := heapStatic_of_procStatic static_vec8LtProc primFree_vec8LtProc
  have h2 := heapStatic_of_procStatic static_addrL1bProc primFree_addrL1bProc
  have h3 := heapStatic_cursorLoadBucketProc
  have hs := heapStatic_flatCursorRightLoopOuterProc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold flatCursorRightProc
    simp only [heapLoadStmt, heapWork, static, cond_same'', Nat.cast_zero, zero_add]
    grw [h1.copies, h2.copies, h3.copies, hs.copies]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    have hpow : (2 ^ 30 : ℕ) ≤ 2 ^ 447 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  · unfold flatCursorRightProc
    simp only [heapLoadStmt, heapWork, static, cond_same'', zero_add]
    grw [h1.ops, h2.ops, h3.ops, hs.ops]
    have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
    simp only [h0, enat_coe_max'', ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_le]
    try simp (disch := omega) only [Crypto.Asm.addendOps_of_lt]
    have hpow : (2 ^ 30 : ℕ) ≤ 2 ^ 447 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  · unfold flatCursorRightProc
    generalize cursorLoadBucketProc = clb at h3 ⊢
    generalize flatCursorRightLoopOuterProc = stp at hs ⊢
    simp only [static]
    have := h3.peak; have := hs.peak; norm_num; omega
  · unfold flatCursorRightProc
    generalize cursorLoadBucketProc = clb at h3 ⊢
    generalize flatCursorRightLoopOuterProc = stp at hs ⊢
    simp only [static]
    have := h3.stack; have := hs.stack; omega
  · unfold flatCursorRightProc
    simp only [h1.ancillas, h2.ancillas, h3.ancillas, hs.ancillas, static]
  · unfold flatCursorRightProc; simp only [static]

/-- Entry-boundedness preservation for `emitLeftTbl3`: if `L1b` and `tbl2` hold `EntryBounded 1`
entries and `tbl3` holds `EntryBounded 2` entries, then `runFlatCursor` with `emitLeftTbl3`
preserves `EntryBounded 2` on every bucket of `tbl3`! -/
lemma entryBounded_runFlatCursor_emitLeftTbl3
    (N : ℕ) (L1b : List MitMEntry)
    (tbl2 : (Fin 2 → Fin 16 → ZMod 3329) → List MitMEntry)
    (r2 : Fin 2 → Fin 16 → ZMod 3329)
    (δ : Fin 2 → Fin 74 → ZMod 3329)
    (tbl3 : (Fin 2 → Fin 74 → Fin 8) → List MitMEntry)
    (hL1b_bd : ∀ v ∈ L1b, EntryBounded 1 v)
    (hT2_bd : ∀ b2 v, v ∈ tbl2 b2 → EntryBounded 1 v)
    (hT3_bd : ∀ b3 c, c ∈ tbl3 b3 → EntryBounded 2 c) :
    ∀ b3 c, c ∈ runFlatCursor N L1b tbl2 r2 (emitLeftTbl3 δ) tbl3 b3 → EntryBounded 2 c := by
  exact runFlatCursor_invariant
    (P := fun tbl => ∀ b3 c, c ∈ tbl b3 → EntryBounded 2 c)
    N L1b tbl2 r2 (emitLeftTbl3 δ) tbl3 hT3_bd
    fun v2 hv2 _ _ v1 hv1 tbl htbl b3 c hc => by
      dsimp only [emitLeftTbl3] at hc
      split_ifs at hc with hlt
      · by_cases heq : b3 = bucket8Vec (projRootOfEntry (addEntry v1 v2) + δ)
        · subst heq; rw [Function.update_self] at hc
          rcases List.mem_append.1 hc with hc1 | hc2
          · exact htbl _ _ hc1
          · rw [List.mem_singleton] at hc2; subst hc2
            exact entryBounded_addEntry (hT2_bd _ v1 hv1) (hL1b_bd v2 hv2)
        · rw [Function.update_of_ne heq] at hc
          exact htbl _ _ hc
      · exact htbl _ _ hc

end QL.MLKEMn256.QuantumBacktrack
