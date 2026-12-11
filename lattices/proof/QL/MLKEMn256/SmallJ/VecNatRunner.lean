/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.VecNatStep
import QL.MLKEMn256.SmallJ.VecRunner

/-!
# Per-Variable Exact-`Nat` Proof Engine (`VecNatRunner`)

Mirrors `QL.MLKEMn256.SmallJ.VecRunner`, replacing log-space `VecLogSummary` / `e ≤ 2 ^ k`
with exact-`Nat` `VecNatSummary` / `e ≤ N` on top of `VecNatTight` and `VecNatStep`.

Eliminates all `2 ^ eb` bit-doubling and `2 ^ ed` degree-doubling across the entire proof DAG,
and finishes `e ≤ 2 ^ E` via `N.size ≤ E` without ever materializing `2 ^ E`.

Exports tactics:
- `prove_smallJ_nat_pow_exact`
- `prove_smallJ_nat_pow_pair_exact`
-/

namespace QL.MLKEMn256

open QL QL.BinaryTree

/-! ## 0. Exact-`Nat` Bound Lemmas & `VecNatSummary → LogSummary` Bridge -/

theorem nat_le_of_eq {a b N : ℕ} (heq : a = b) (h : b ≤ N) : a ≤ N := heq ▸ h

theorem nat_le_of_keep {a N : ℕ} (h : a ≤ N) : QL.Named.keep a ≤ N := h

theorem nat_add_le_to {a b A B N : ℕ} (ha : a ≤ A) (hb : b ≤ B)
    (hN : Nat.ble (Nat.add A B) N = true) : a + b ≤ N :=
  le_trans (Nat.add_le_add ha hb) (by have := Nat.ble_eq.mp hN; simpa [Nat.add_eq] using this)

theorem nat_succ_le_to {a A N : ℕ} (ha : a ≤ A)
    (hN : Nat.ble (Nat.add A 1) N = true) : a.succ ≤ N :=
  le_trans (Nat.succ_le_succ ha) (by have := Nat.ble_eq.mp hN; simpa [Nat.add_eq] using this)

theorem nat_mul_le_to {a b A B N : ℕ} (ha : a ≤ A) (hb : b ≤ B)
    (hN : Nat.ble (Nat.mul A B) N = true) : a * b ≤ N :=
  le_trans (Nat.mul_le_mul ha hb) (by have := Nat.ble_eq.mp hN; simpa [Nat.mul_eq] using this)

theorem nat_sub_le_to {a b A N : ℕ} (ha : a ≤ A)
    (hN : Nat.ble A N = true) : a - b ≤ N :=
  le_trans (le_trans (Nat.sub_le a b) ha) (Nat.ble_eq.mp hN)

theorem nat_div_le_to {a b A N : ℕ} (ha : a ≤ A)
    (hN : Nat.ble A N = true) : a / b ≤ N :=
  le_trans (le_trans (Nat.div_le_self a b) ha) (Nat.ble_eq.mp hN)

theorem nat_mod_le_to {a b A N : ℕ} (ha : a ≤ A)
    (hN : Nat.ble A N = true) : a % b ≤ N :=
  le_trans (le_trans (Nat.mod_le a b) ha) (Nat.ble_eq.mp hN)

theorem nat_max_le_to {a b A B N : ℕ} (ha : a ≤ A) (hb : b ≤ B)
    (hN : Nat.ble (fastMax A B) N = true) : Max.max a b ≤ N :=
  le_trans (max_le (le_trans ha (le_fastMax_left A B)) (le_trans hb (le_fastMax_right A B)))
    (Nat.ble_eq.mp hN)

theorem nat_min_le_to {a b A B N : ℕ} (ha : a ≤ A) (hb : b ≤ B)
    (hN : Nat.ble (cond (Nat.ble A B) A B) N = true) : Min.min a b ≤ N := by
  have h := Nat.ble_eq.mp hN
  cases hle : Nat.ble A B
  · simp only [hle, Bool.cond_false] at h
    exact le_trans (min_le_right a b) (le_trans hb h)
  · simp only [hle, Bool.cond_true] at h
    exact le_trans (min_le_left a b) (le_trans ha h)

theorem nat_pow_le_to {a b A N : ℕ} (ha : a ≤ A)
    (hN : Nat.ble (Nat.pow A b) N = true) : a ^ b ≤ N :=
  le_trans (Nat.pow_le_pow_left ha b) (Nat.ble_eq.mp hN)

theorem nat_pow_le_both_to {a b A B N : ℕ} (ha : a ≤ A) (hb : b ≤ B)
    (hA : Nat.ble 1 A = true) (hN : Nat.ble (Nat.pow A B) N = true) : a ^ b ≤ N :=
  le_trans (Nat.pow_le_pow_left ha b)
    (le_trans (Nat.pow_le_pow_right (Nat.ble_eq.mp hA) hb) (Nat.ble_eq.mp hN))

theorem nat_pow2_le_to {b N : ℕ} (hN : Nat.ble (Nat.pow 2 b) N = true) :
    (2 : ℕ) ^ b ≤ N :=
  Nat.ble_eq.mp hN

theorem nat_size_le_of_lt_pow {n K : ℕ} (h : Nat.ble (Nat.add n 1) (Nat.pow 2 K) = true) :
    n.size ≤ K := by
  have h1 : n + 1 ≤ 2 ^ K := by simpa [Nat.add_eq] using Nat.ble_eq.mp h
  exact Nat.size_le.mpr (by omega)

theorem nat_size_le_to {a A K N : ℕ} (ha : a ≤ A)
    (hK : Nat.ble (Nat.add A 1) (Nat.pow 2 K) = true)
    (hN : Nat.ble K N = true) : a.size ≤ N :=
  le_trans (Nat.size_le_size ha) (le_trans (nat_size_le_of_lt_pow hK) (Nat.ble_eq.mp hN))

theorem nat_log2_le_to {a A K N : ℕ} (ha : a ≤ A)
    (hK : Nat.ble (Nat.add A 1) (Nat.pow 2 K) = true)
    (hN : Nat.ble K N = true) : a.log2 ≤ N := by
  have hlog : a.log2 ≤ a.size := by
    by_cases ha0 : a = 0
    · subst ha0; decide
    · have h1 : 2 ^ a.log2 ≤ a := Nat.log2_self_le ha0
      have h2 : a < 2 ^ a.size := Nat.lt_size_self a
      have h3 : 2 ^ a.log2 < 2 ^ a.size := lt_of_le_of_lt h1 h2
      by_contra hgt
      have hle : a.size ≤ a.log2 := by omega
      have hpow : 2 ^ a.size ≤ 2 ^ a.log2 := Nat.pow_le_pow_right (by omega) hle
      omega
  exact le_trans hlog (le_trans (Nat.size_le_size ha) (le_trans (nat_size_le_of_lt_pow hK) (Nat.ble_eq.mp hN)))

theorem nat_ite_le_to {c : Prop} [Decidable c] {a b A B N : ℕ}
    (ha : a ≤ A) (hb : b ≤ B) (hN : Nat.ble (fastMax A B) N = true) :
    (if c then a else b) ≤ N := by
  split
  · exact le_trans ha (le_trans (le_fastMax_left A B) (Nat.ble_eq.mp hN))
  · exact le_trans hb (le_trans (le_fastMax_right A B) (Nat.ble_eq.mp hN))

theorem const_Ca_le : QL.Const.Ca ≤ 2 ^ 880 := const_Ca_le_pow

theorem const_Ca_le_to (N : ℕ) (hN : Nat.ble (2 ^ 880) N = true) : QL.Const.Ca ≤ N :=
  le_trans const_Ca_le_pow (Nat.ble_eq.mp hN)

theorem leafCount_nat_le_to {n A K N : ℕ} (hn : n ≤ A)
    (hK : Nat.ble (Nat.add A 1) (Nat.pow 2 K) = true)
    (hN : Nat.ble (Nat.pow 2 (Nat.add K 1)) N = true) :
    QL.leafCount n ≤ N :=
  le_trans (treeSize_le_two_pow_of_depth (td_enc_nat_of_le hn))
    (le_trans (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (nat_size_le_of_lt_pow hK) 1))
      (Nat.ble_eq.mp hN))

theorem leafCount_unaryNumber_mod64_le (n : ℕ) :
    QL.leafCount (QL.UnaryNumber.mk (n % 64)) ≤ 9223372036854775808 :=
  leafCount_unaryNumber_mod64_le_pow n

theorem treeSize_le_of_depth_nat {t : BinaryTree} {d N : ℕ}
    (hd : treeDepth t ≤ d) (hN : Nat.ble (Nat.pow 2 d) N = true) :
    t.size ≤ N :=
  le_trans (treeSize_le_two_pow_of_depth hd) (Nat.ble_eq.mp hN)

theorem vnleafCount_pol_val_list_le_nat_to (d : Pol) (s : VecNatSummary) (hd : VecNatPolLe d s) (N : ℕ)
    (hN : Nat.ble (Nat.pow 2 (Nat.add s.tiers (fastMax 19 (fastMax (Nat.add (fastSizeWide s.bits) 3)
      (Nat.add (Nat.add s.count (fastSizeWide s.maxCoordDeg)) 13))))) N = true) :
    QL.leafCount (d.tiers.map fun t => (t.factor.lead + 1, t.factor.exp, t.monos.map pol_spread)) ≤ N :=
  le_trans (vnleafCount_pol_val_list_le_pow_to d s hd _ (Nat.ble_eq.mpr (le_refl _)))
    (Nat.ble_eq.mp hN)

theorem nat_le_two_pow_of_le {a N E : ℕ} (h : a ≤ N) (hE : Nat.ble N (Nat.pow 2 E) = true) :
    a ≤ 2 ^ E :=
  le_trans h (Nat.ble_eq.mp hE)

theorem factor_bits_one_le_nat : (1 : Factor).bits ≤ 0 := by decide

theorem factor_bits_above_nat_to {n e N K E B : ℕ} (hn : n ≤ N) (he : e ≤ E)
    (hK : Nat.ble (Nat.add N 1) (Nat.pow 2 K) = true)
    (hB : Nat.ble (Nat.add (Nat.add K E) 4) B = true) :
    (Factor.above n e).bits ≤ B := by
  have h1 := factor_bits_above_le n e
  have h2 : n.size ≤ K := le_trans (Nat.size_le_size hn) (nat_size_le_of_lt_pow hK)
  have h3 := Nat.ble_eq.mp hB
  simp only [Nat.add_eq] at h3; omega

theorem factor_bits_mk_nat_to {l e L E B : ℕ} (hl : l ≤ L) (he : e ≤ E)
    (hB : Nat.ble (Nat.add (fastSizeWide L) E) B = true) :
    (Factor.mk l e).bits ≤ B := by
  unfold Factor.bits; dsimp only
  have h2 : l.size ≤ fastSizeWide L := le_trans (Nat.size_le_size hl) (size_le_fastSizeWide L)
  have h3 := Nat.ble_eq.mp hB
  simp only [Nat.add_eq] at h3; omega

theorem VecNatPolLe.of_one_above_to {n e N K E B : ℕ} (hn : n ≤ N) (he : e ≤ E)
    (hK : Nat.ble (Nat.add N 1) (Nat.pow 2 K) = true)
    (hB : Nat.ble (Nat.add (Nat.add K E) 4) B = true) :
    VecNatPolLe (Pol.one (Factor.above n e) []) ⟨B, 0, [], [], 0, 1⟩ :=
  VecNatPolLe.of_one_const (factor_above_lead_lt n e) (factor_bits_above_nat_to hn he hK hB)

theorem VecNatPolLe.of_pbd_const_to {c C K B : ℕ} (hc : c ≤ C)
    (hK : Nat.ble (Nat.add C 2) (Nat.pow 2 K) = true)
    (hB : Nat.ble (Nat.add K 4) B = true) :
    VecNatPolLe (QL.Named.Library.Poly.QL.PBd.const.xdata c) ⟨B, 0, [], [], 0, 1⟩ := by
  have h := VecNatPolLe.of_one_above (Nat.succ_le_succ hc) (le_refl 0)
  have hsz : C.succ.size ≤ K := nat_size_le_of_lt_pow (by simpa [Nat.add_eq, Nat.add_assoc] using hK)
  have hB' := Nat.ble_eq.mp hB
  exact h.mono_le ⟨by change C.succ.size + 0 + 4 ≤ B; simp only [Nat.add_eq] at hB'; omega,
    le_refl _, listNatLe_refl _, listNatLe_refl _, le_refl _, le_refl _⟩

/-! ### Depth Bridges for `runDepthInVecNat` -/

def VecNatSummary.toLogSummary (s : VecNatSummary) : LogSummary :=
  ⟨fastSizeWide s.bits, s.width, fastSizeWide s.maxCoordDeg, s.count, s.tiers⟩

theorem VecNatPolLe.toLogPolLe {P : Pol} {s : VecNatSummary} (h : VecNatPolLe P s) :
    LogPolLe P s.toLogSummary := by
  refine ⟨⟨h.1, fun t ht => ?_⟩, fun t ht => (h.2 t ht).2.1⟩
  let ⟨hb, _, hl, hm⟩ := h.2 t ht
  have hb' : t.factor.bits ≤ 2 ^ fastSizeWide s.bits :=
    le_trans hb (le_trans (Nat.lt_size_self s.bits).le (Nat.pow_le_pow_right (by omega) (size_le_fastSizeWide s.bits)))
  have hd' : s.maxCoordDeg ≤ 2 ^ fastSizeWide s.maxCoordDeg :=
    le_trans (Nat.lt_size_self s.maxCoordDeg).le (Nat.pow_le_pow_right (by omega) (size_le_fastSizeWide s.maxCoordDeg))
  refine ⟨hb', hl, fun a ha => ?_⟩
  let ⟨hw, hdeg⟩ := (hm a ha).toMonoLe
  exact ⟨hw, fun e he => le_trans (hdeg e he) hd'⟩

theorem td_enc_nat_of_le_to {n A K D : ℕ} (hn : n ≤ A)
    (hK : Nat.ble (Nat.add A 1) (Nat.pow 2 K) = true)
    (hD : Nat.ble (Nat.add K 1) D = true) :
    treeDepth (QL.enc n) ≤ D :=
  le_trans (td_enc_nat_of_le hn)
    (le_trans (Nat.add_le_add_right (nat_size_le_of_lt_pow hK) 1) (Nat.ble_eq.mp hD))

theorem treeDepth_un_const_xcore_of_le_to {c C K D : ℕ} (hc : c ≤ C)
    (hK : Nat.ble (Nat.add C 1) (Nat.pow 2 K) = true)
    (hD : Nat.ble (Nat.add K 88) D = true) :
    treeDepth (QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata c).1.1 ≤ D :=
  le_trans (treeDepth_un_const_xcore_of_le hc)
    (le_trans (Nat.add_le_add_right (nat_size_le_of_lt_pow hK) 88) (Nat.ble_eq.mp hD))

theorem treeDepth_un_pow_xcore_of_le_to {k K B D : ℕ} (hk : k ≤ K)
    (hB : Nat.ble (Nat.add K 1) (Nat.pow 2 B) = true)
    (hD : Nat.ble (Nat.add B 104) D = true) :
    treeDepth (QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata k).1.1 ≤ D :=
  le_trans ((treeDepth_un_pow_xcore_le k).trans (Nat.add_le_add_right (Nat.size_le_size hk) 104))
    (le_trans (Nat.add_le_add_right (nat_size_le_of_lt_pow hB) 104) (Nat.ble_eq.mp hD))

theorem td_enc_pol_val_list_vn_to (d : Pol) (s : VecNatSummary) (hd : VecNatPolLe d s) (D : ℕ)
    (hD : Nat.ble (Nat.add s.tiers (fastMax 19 (fastMax (Nat.add (fastSizeWide s.bits) 3)
      (Nat.add (Nat.add s.count (fastSizeWide s.maxCoordDeg)) 13)))) D = true) :
    treeDepth (QL.enc (d.tiers.map fun t => (t.factor.lead + 1, t.factor.exp, t.monos.map pol_spread))) ≤ D := by
  have h1 := hd.td_enc_pol_val_list_le
  have h2 := Nat.ble_eq.mp hD
  have hb := size_le_fastSizeWide s.bits
  have hm := size_le_fastSizeWide s.maxCoordDeg
  simp only [fastMax_eq_max, Nat.add_eq] at h2
  omega

namespace VecNatRunnerMeta

open Lean Meta DepthCoreMeta PolEvalMeta FastRunnerMeta VecRunnerMeta

/-! ## 1. `VecNatSummary` Literal Expr Builders & State -/

def mkListNatExpr (xs : List Nat) : Expr :=
  xs.foldr (fun n acc => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkNatLit n) acc)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))

def mkVecNatSummaryExpr (s : VecNatSummary) : Expr :=
  mkApp6 (mkConst ``VecNatSummary.mk)
    (mkNatLit s.bits)
    (mkNatLit s.width)
    (mkListNatExpr s.degs)
    (mkListNatExpr s.tails)
    (mkNatLit s.count)
    (mkNatLit s.tiers)

def mkVecNatPolLeType (p : Expr) (s : VecNatSummary) : Expr :=
  mkApp2 (mkConst ``VecNatPolLe) p (mkVecNatSummaryExpr s)

structure VecNatState where

  vPolCache        : Std.HashMap Expr (VecNatSummary × Expr) := {}
  vSubstCache      : Std.HashMap (Expr × Nat) (List (VecNatSummary × VecNatSummary) × Expr) := {}
  vPairCache       : Std.HashMap Expr (VecNatSummary × VecNatSummary × Expr) := {}
  vUnaryPolCache   : Std.HashMap (Expr × VecNatSummary) (VecNatSummary × VecNatSummary × Expr) := {}
  vNatCache        : Std.HashMap Expr (Nat × Expr) := {}
  vUnaryDepthCache : Std.HashMap (Expr × VecNatSummary) (Nat × Expr) := {}
  vSumCache        : Std.HashMap VecNatSummary Expr := {}
  vListCache       : Std.HashMap (List (VecNatSummary × VecNatSummary)) Expr := {}
  vPolNodes        : Nat := 0
  vSubstNodes      : Nat := 0
  vNatNodes        : Nat := 0

abbrev VecNatM := ReaderT (IO.Ref VecNatState) PolM

/-- Heap-share `VecNatSummary` literals via `vSumCache` (zero extra `let` binders). -/
def getVecNatSum (s : VecNatSummary) : VecNatM Expr := do
  if let some e := (← (← read).get).vSumCache[s]? then return e
  let lit := mkVecNatSummaryExpr s
  (← read).modify fun st => { st with vSumCache := st.vSumCache.insert s lit }
  return lit

/-- Heap-share small lists (`length ≤ 2`) and `let`-intern larger `List (VecNatSummary × VecNatSummary)`
values (`length ≥ 3`) so kernel ASTs stay tiny. -/
def getVecNatList (es : List (VecNatSummary × VecNatSummary)) : VecNatM Expr := do
  let ty := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``VecNatSummary) (mkConst ``VecNatSummary)
  if es.isEmpty then return mkApp (mkConst ``List.nil [0]) ty
  if let some e := (← (← read).get).vListCache[es]? then return e
  let mut acc := mkApp (mkConst ``List.nil [0]) ty
  for p in es.reverse do
    let e1 ← getVecNatSum p.1
    let e2 ← getVecNatSum p.2
    let pExpr := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``VecNatSummary) (mkConst ``VecNatSummary) e1 e2
    acc := mkApp3 (mkConst ``List.cons [0]) ty pExpr acc
  let res ←
    if es.length < 3 then pure acc
    else
      let listTy := mkApp (mkConst ``List [0]) ty
      liftM (emitEntry "_vel" listTy acc)
  (← read).modify fun st => { st with vListCache := st.vListCache.insert es res }
  return res

def emitVNPolProof (p : Expr) (s : VecNatSummary) (pf : Expr) : VecNatM (VecNatSummary × Expr) := do
  let sExpr ← getVecNatSum s
  let fv ← liftM (emitEntry "_vp" (mkApp2 (mkConst ``VecNatPolLe) p sExpr) pf)
  (← read).modify fun st => { st with vPolCache := st.vPolCache.insert p (s, fv) }
  return (s, fv)

def emitVNSubstProof (σ : Expr) (w : Nat) (es : List (VecNatSummary × VecNatSummary)) (pf : Expr) :
    VecNatM (List (VecNatSummary × VecNatSummary) × Expr) := do
  let esExpr ← getVecNatList es
  let fv ← liftM (emitEntry "_vs" (mkApp2 (mkConst ``VecNatSubstLe) σ esExpr) pf)
  (← read).modify fun st => { st with vSubstCache := st.vSubstCache.insert (σ, w) (es, fv) }
  return (es, fv)

def emitVNPairProof (x : Expr) (s1 s2 : VecNatSummary) (pf : Expr) :
    VecNatM (VecNatSummary × VecNatSummary × Expr) := do
  let s1E ← getVecNatSum s1
  let s2E ← getVecNatSum s2
  let fv ← liftM (emitEntry "_vpr" (mkApp3 (mkConst ``VecNatPolPair2Le) x s1E s2E) pf)
  (← read).modify fun st => { st with vPairCache := st.vPairCache.insert x (s1, s2, fv) }
  return (s1, s2, fv)

def emitVNUnaryPolProof (h : Expr) (s s1 s2 : VecNatSummary) (pf : Expr) :
    VecNatM (VecNatSummary × VecNatSummary × Expr) := do
  let sE ← getVecNatSum s
  let s1E ← getVecNatSum s1
  let s2E ← getVecNatSum s2
  let ty :=
    mkForall `q .default (mkConst ``QL.Pol) <|
    mkForall `hq .default (mkApp2 (mkConst ``VecNatPolLe) (mkBVar 0) sE) <|
    mkApp3 (mkConst ``VecNatPolPair2Le) (mkApp h (mkBVar 1)) s1E s2E
  let fv ← liftM (emitEntry "_vup" ty pf)
  (← read).modify fun st => { st with vUnaryPolCache := st.vUnaryPolCache.insert (h, s) (s1, s2, fv) }
  return (s1, s2, fv)

def emitVNNatProof (e : Expr) (n : Nat) (pf : Expr) : VecNatM (Nat × Expr) := do
  let ty := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) e (mkNatLit n)
  let fv ← liftM (emitEntry "_vn" ty pf)
  (← read).modify fun st => { st with vNatCache := st.vNatCache.insert e (n, fv) }
  return (n, fv)

def emitVNUnaryDepthProof (vecRef : IO.Ref VecNatState) (h : Expr) (s : VecNatSummary) (dOut : Nat) (pf : Expr) :
    DepthCoreMeta.M (Nat × Expr) := do
  let ty :=
    mkForall `q .default (mkConst ``QL.Pol) <|
    mkForall `hq .default (mkVecNatPolLeType (mkBVar 0) s) <|
    mkApp2 (mkConst ``TreeDepthOf) (mkApp h (mkBVar 1)) (mkNatLit dOut)
  let fid ← mkFreshFVarId
  let fv := mkFVar fid
  modify fun st =>
    let idx := st.nextPfId
    { st with
      entries := st.entries.push { fvar := fid, name := Name.mkSimple s!"_vud_{idx}", type := ty, val := pf }
      nextPfId := idx + 1 }
  vecRef.modify fun st => { st with vUnaryDepthCache := st.vUnaryDepthCache.insert (h, s) (dOut, fv) }
  return (dOut, fv)

/-! ## 2. Exact Monomial List Summary Helper -/

def vecNatSummaryOfMonos (b : Nat) (ms : List (List (Nat × Nat))) : VecNatSummary := Id.run do
  let mut maxW : Nat := 0
  let mut degs : Array Nat := #[]
  let mut tails : Array Nat := #[]
  for a in ms do
    maxW := max maxW a.length
    for idx in [:a.length] do
      let (ln, lg) := a.getD idx (0, 0)
      let d := ln + lg
      if d > 0 then
        if idx + 1 == a.length then
          while tails.size <= idx do tails := tails.push 0
          tails := tails.set! idx (fastMax tails[idx]! d)
        else
          while degs.size <= idx do degs := degs.push 0
          degs := degs.set! idx (fastMax degs[idx]! d)
  return ⟨b, maxW, trimNat degs.toList, trimNat tails.toList, ms.length, 1⟩

/-! ## 3. Core Mutual Exact-`Nat` Per-Variable Engine -/

mutual

partial def runDepthInVecNat (t : Expr) : VecNatM (Nat × Expr) := do
  let vecRef ← read
  let stP0 ← liftM (get : PolM PolEvalMeta.State)
  if let some (.const d, pf) := stP0.depthCache[t]? then
    return (d, pf)
  let dc := stP0.depthCalls + 1
  if dc ≤ 10 || dc % 500 == 0 then
    let stV ← vecRef.get
    traceLog s!"[runDepthInVecNat #{dc}] vPolNodes={stV.vPolNodes} depthCache={stP0.depthCache.size} head={t.getAppFn}"
  let oldEntries := stP0.entries
  let dCache := stP0.depthCache
  let dWhnf := stP0.depthWhnfCache
  let fDef := stP0.fvarDef
  let v2f := stP0.valToFVar
  let nextV := stP0.nextValId
  liftM ((set ({} : PolEvalMeta.State)) : PolM Unit)
  let polRef ← IO.mkRef { stP0 with
    entries := #[],
    fvarDef := {},
    valToFVar := {},
    depthCache := {},
    depthWhnfCache := {},
    depthCalls := dc,
    extraStopPol := stP0.extraStopPol }
  let ((b, pfD), stD) ← (DepthCoreMeta.proveDepthCore boundaryStop (vecNatBoundaryHook polRef vecRef) t
      (some (depthExpose polRef))).run
    { fvarDef := fDef,
      valToFVar := v2f,
      nextValId := nextV,
      depthCache := dCache,
      whnfCache := dWhnf }
  let stP1 ← polRef.get
  polRef.set {}
  liftM ((set { stP1 with
    entries := oldEntries ++ stD.entries,
    fvarDef := stD.fvarDef,
    valToFVar := stD.valToFVar,
    nextValId := stD.nextValId,
    depthCache := stD.depthCache,
    depthWhnfCache := stD.whnfCache }) : PolM Unit)
  match b with
  | .const d => return (d, pfD)
  | .param _ => throwError "runDepthInVecNat: unexpected param depth for {t}"

partial def proveVecNatDepthUnaryAt (polRef : IO.Ref PolEvalMeta.State) (vecRef : IO.Ref VecNatState)
    (h : Expr) (s : VecNatSummary) : DepthCoreMeta.M (Nat × Expr) := do
  if let some res := (← vecRef.get).vUnaryDepthCache[(h, s)]? then return res
  let (hv, heq?) ← whnfDepthWithEq polRef boundaryStop h
  let sExpr := mkVecNatSummaryExpr s
  let wrapResult (dOut : Nat) (fvHv : Expr) : DepthCoreMeta.M (Nat × Expr) := do
    match heq? with
    | none =>
      if hv != h then
        vecRef.modify fun st => { st with vUnaryDepthCache := st.vUnaryDepthCache.insert (h, s) (dOut, fvHv) }
      return (dOut, fvHv)
    | some heq =>
      let pfH := mkApp6 (mkConst ``treeDepthOf_unary_of_eq_vn) h hv sExpr (mkNatLit dOut) heq fvHv
      emitVNUnaryDepthProof vecRef h s dOut pfH
  if hv != h then
    if let some (dOut, fvHv) := (← vecRef.get).vUnaryDepthCache[(hv, s)]? then
      return ← wrapResult dOut fvHv
  let fn := hv.getAppFn
  let args := hv.getAppArgs
  let (dOut, fvHv) ←
    if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata && args.size == 1 then
      let d0 := args[0]!
      let (b0, pf0) ← proveDepthCore boundaryStop (vecNatBoundaryHook polRef vecRef) (.proj ``Prod 0 (.proj ``Prod 0 d0))
        (some (depthExpose polRef))
      let d0Val ← match b0 with
        | .const d => pure d
        | .param _ => throwError "proveVecNatDepthUnaryAt: param d0"
      let pf0 := mkApp3 (mkConst ``td_fst11_of_proj11) d0 (mkNatLit d0Val) pf0
      let ls := s.toLogSummary
      let dOut := logUnaryOfSzBound d0Val ls
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkVecNatPolLeType (mkBVar 0) s) <|
        mkApp6 (mkConst ``treeDepthOf_unary_of_sz_log_le) d0 (mkBVar 1) (mkNatLit d0Val)
          (mkLogSummaryExpr ls) pf0 (mkApp3 (mkConst ``VecNatPolLe.toLogPolLe) (mkBVar 1) sExpr (mkBVar 0))
      emitVNUnaryDepthProof vecRef hv s dOut pf
    else if fn.isConstOf unaryDgsParsName && args.size == 0 then
      let ls := s.toLogSummary
      let dOut := logUnaryDgsParsBound ls
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkVecNatPolLeType (mkBVar 0) s) <|
        mkApp3 (mkConst ``treeDepthOf_unary_dgsPars_log_le) (mkBVar 1) (mkLogSummaryExpr ls)
          (mkApp3 (mkConst ``VecNatPolLe.toLogPolLe) (mkBVar 1) sExpr (mkBVar 0))
      emitVNUnaryDepthProof vecRef hv s dOut pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata && args.size == 1 then
      let h' := args[0]!
      let (dH, hh') ← proveVecNatDepthUnaryAt polRef vecRef h' s
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkVecNatPolLeType (mkBVar 0) s) <|
        mkApp4 (mkConst ``treeDepthOf_unary_sub_le) h' (mkBVar 1) (mkNatLit dH)
          (mkApp2 hh' (mkBVar 1) (mkBVar 0))
      emitVNUnaryDepthProof vecRef hv s dH pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata && args.size == 1 then
      let h' := args[0]!
      let sArg := vnExtArgCap s
      let (dH, hh') ← proveVecNatDepthUnaryAt polRef vecRef h' sArg
      let dOut := Nat.add (fastMax dH (Nat.add (fastSizeWide s.headDeg) 105)) 200
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkVecNatPolLeType (mkBVar 0) s) <|
        mkApp6 (mkConst ``treeDepthOf_unary_ext_vn_at) h' (mkBVar 1) sExpr (mkNatLit dH) (mkBVar 0) hh'
      emitVNUnaryDepthProof vecRef hv s dOut pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata && args.size == 1 then
      let h' := args[0]!
      let sSub := vnConsSelfCap s
      let sArg := vnExtArgCap sSub
      let (dH, hh') ← proveVecNatDepthUnaryAt polRef vecRef h' sArg
      let dOut := Nat.add (fastMax dH (Nat.add (fastSizeWide sSub.headDeg) 105)) 212
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkVecNatPolLeType (mkBVar 0) s) <|
        mkApp6 (mkConst ``treeDepthOf_unary_cons_vn_at) h' (mkBVar 1) sExpr (mkNatLit dH) (mkBVar 0) hh'
      emitVNUnaryDepthProof vecRef hv s dOut pf
    else match hv with
      | .lam _ _ body _ =>
        let rec zetaBody : Expr → Expr
          | .letE _ _ v b _ => zetaBody (b.instantiate1 v)
          | .mdata _ b => zetaBody b
          | e => e
        let zb := zetaBody body
        if zb.isApp && zb.appArg! == .bvar 0 && !zb.appFn!.hasLooseBVar 0 then
          proveVecNatDepthUnaryAt polRef vecRef zb.appFn! s
        else if zb.getAppFn.isConstOf `QL.Named.Library.Poly.QL.PolyU.le.xdata && zb.getAppNumArgs == 2 then
          let arg0 := zb.getAppArgs[0]!
          let cExpr := zb.getAppArgs[1]!
          if arg0.isApp && arg0.appArg! == .bvar 0 && !arg0.appFn!.hasLooseBVar 0 && !cExpr.hasLooseBVar 0 then
            let h' := arg0.appFn!
            let (bc, pfc) ← proveDepthCore boundaryStop (vecNatBoundaryHook polRef vecRef) (.proj ``Prod 0 (.proj ``Prod 0 cExpr))
              (some (depthExpose polRef))
            let dc ← match bc with | .const d => pure d | .param _ => throwError "proveVecNatDepthUnaryAt: param dc"
            let pfc := mkApp3 (mkConst ``td_fst11_of_proj11_ctx) cExpr (mkNatLit dc) pfc
            let (dH, hh') ← proveVecNatDepthUnaryAt polRef vecRef h' s
            let dOut := Nat.add (fastMax 7 (Nat.add (fastMax dc dH) 1)) 1
            let pf :=
              mkLambda `q .default (mkConst ``QL.Pol) <|
              mkLambda `hq .default (mkVecNatPolLeType (mkBVar 0) s) <|
              mkAppN (mkConst ``treeDepthOf_unary_polyU_le_vn_at)
                #[h', cExpr, mkBVar 1, sExpr, mkNatLit dc, mkNatLit dH, pfc, mkBVar 0, hh']
            emitVNUnaryDepthProof vecRef hv s dOut pf
          else throwError "proveVecNatDepthUnaryAt: unhandled PolyU.le lambda: {zb}"
        else if zb.getAppFn.isConstOf `QL.Named.Library.Poly.QL.PolyU.of_bd.xdata && zb.getAppNumArgs == 2 then
          let a1 := zb.getAppArgs[0]!
          let a2 := zb.getAppArgs[1]!
          match matchProdProj? a1, matchProdProj? a2 with
          | some (0, .app f1 (.bvar 0)), some (1, .app f2 (.bvar 0)) =>
            if f1 == f2 && !f1.hasLooseBVar 0 then
              let fv ← whnfCBN (fun nm => boundaryStop nm || nm == `QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata) f1
              if fv.getAppFn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata && fv.getAppNumArgs == 3 then
                let hx := fv.getAppArgs[0]!
                let hy := fv.getAppArgs[1]!
                let hz := fv.getAppArgs[2]!
                let (bx, pfx) ← proveDepthCore boundaryStop (vecNatBoundaryHook polRef vecRef) (.proj ``Prod 0 (.proj ``Prod 0 hx)) (some (depthExpose polRef))
                let (by_, pfy) ← proveDepthCore boundaryStop (vecNatBoundaryHook polRef vecRef) (.proj ``Prod 0 (.proj ``Prod 0 hy)) (some (depthExpose polRef))
                let (bz, pfz) ← proveDepthCore boundaryStop (vecNatBoundaryHook polRef vecRef) (.proj ``Prod 0 (.proj ``Prod 0 hz)) (some (depthExpose polRef))
                let dx ← match bx with | .const d => pure d | .param _ => throwError "proveVecNatDepthUnaryAt: param dx"
                let dy ← match by_ with | .const d => pure d | .param _ => throwError "proveVecNatDepthUnaryAt: param dy"
                let dz ← match bz with | .const d => pure d | .param _ => throwError "proveVecNatDepthUnaryAt: param dz"
                let pfx := mkApp3 (mkConst ``td_fst11_of_proj11) hx (mkNatLit dx) pfx
                let pfy := mkApp3 (mkConst ``td_fst11_of_proj11) hy (mkNatLit dy) pfy
                let pfz := mkApp3 (mkConst ``td_fst11_of_proj11) hz (mkNatLit dz) pfz
                let ls := s.toLogSummary
                let dOut := logUnaryThreeBinaryBound dx dy dz ls
                let pf :=
                  mkLambda `q .default (mkConst ``QL.Pol) <|
                  mkLambda `hq .default (mkVecNatPolLeType (mkBVar 0) s) <|
                  mkAppN (mkConst ``treeDepthOf_of_bd_three_binary_log_le)
                    #[hx, hy, hz, mkBVar 1, mkNatLit dx, mkNatLit dy, mkNatLit dz, mkLogSummaryExpr ls,
                      pfx, pfy, pfz, mkApp3 (mkConst ``VecNatPolLe.toLogPolLe) (mkBVar 1) sExpr (mkBVar 0)]
                emitVNUnaryDepthProof vecRef hv s dOut pf
              else throwError "proveVecNatDepthUnaryAt: unhandled of_bd inner fn: {fv}"
            else throwError "proveVecNatDepthUnaryAt: unhandled of_bd lambda: {zb}"
          | _, _ => throwError "proveVecNatDepthUnaryAt: unhandled of_bd args: {zb}"
        else throwError "proveVecNatDepthUnaryAt: unhandled lambda: {hv}"
      | _ => throwError "proveVecNatDepthUnaryAt: unhandled base: {hv}"
  wrapResult dOut fvHv

partial def vecNatBoundaryHook (polRef : IO.Ref PolEvalMeta.State) (vecRef : IO.Ref VecNatState) (tv : Expr) :
    DepthCoreMeta.M (Option (Bound × Expr)) := do
  if tv.getAppFn.isConstOf ``QL.Enc.enc && tv.getAppNumArgs >= 3 then
    let args := tv.getAppArgs
    let α ← DepthCoreMeta.expandSynth 128 args[0]!
    if α.isConstOf ``Nat then
      let a := args[2]!
      if (natLit? a).isSome then return none
      let (na, ha) ← runPolInDepth polRef ((proveVecNatBound a).run vecRef)
      let ka := na.size
      let d := Nat.add ka 1
      let pf := mkApp7 (mkConst ``td_enc_nat_of_le_to) a (mkNatLit na) (mkNatLit ka) (mkNatLit d) ha boolTrueRefl boolTrueRefl
      return some (.const d, pf)
    else if α.isConstOf ``QL.UnaryNumber then
      let a := args[2]!
      let aV ← DepthCoreMeta.whnfCBN boundaryStop a
      if aV.getAppFn.isConstOf ``QL.UnaryNumber.mk && aV.getAppNumArgs == 1 then
        if let some n := natLit? aV.getAppArgs[0]! then
          return some (.const n, mkApp (mkConst ``td_enc_unaryNumber) a)
      return none
    else
      let aV ← DepthCoreMeta.whnfCBN boundaryStop args[2]!
      if let some d := matchPolValList? aV then
        let (s, hP) ← runPolInDepth polRef ((proveVecNatPol d).run vecRef)
        let bound := Nat.add s.tiers (fastMax 19 (fastMax (Nat.add (fastSizeWide s.bits) 3)
          (Nat.add (Nat.add s.count (fastSizeWide s.maxCoordDeg)) 13)))
        let pf := mkApp5 (mkConst ``td_enc_pol_val_list_vn_to) d (mkVecNatSummaryExpr s) hP (mkNatLit bound) boolTrueRefl
        return some (.const bound, pf)
  if let some nm := tv.getAppFn.constName? then
    if nm.toString.endsWith ".ifNil" then
      if let some (.defnInfo info) := (← getEnv).find? nm then
        let lvls := match tv.getAppFn with | .const _ ls => ls | _ => []
        let body := info.value.instantiateLevelParams info.levelParams lvls
        let args := tv.getAppArgs
        let next ← if body.isLambda && args.size > 0 then DepthCoreMeta.cbnHeadBeta body args else pure (mkAppN body args)
        let res ← proveDepthCore boundaryStop (vecNatBoundaryHook polRef vecRef) next (some (depthExpose polRef))
        return some res
  match matchProdProj? tv with
  | some (0, outer) =>
    let (ov, heqOuter?) ← whnfDepthWithEq polRef boundaryStop outer
    match matchProdProj? ov with
    | some (0, inner) =>
      let (iv, heqInner?) ← whnfDepthWithEq polRef boundaryStop inner
      let tvRaw := match tv.consumeMData with | .proj ``Prod 0 _ => true | _ => false
      let ovRaw := match ov.consumeMData with | .proj ``Prod 0 _ => true | _ => false
      let wrapPairEq (d : Nat) (pf : Expr) : DepthCoreMeta.M (Option (Bound × Expr)) := do
        let dExpr := mkNatLit d
        let pfOv := match tvRaw, ovRaw with
          | true, true =>
            let p0 := mkApp3 (mkConst ``td_proj11_of_fst11) iv dExpr pf
            match heqInner? with
            | none => p0
            | some heq => mkApp5 (mkConst ``treeDepth_of_pair_eq) inner iv dExpr heq p0
          | true, false =>
            let p0 := mkApp3 (mkConst ``td_proj1_fst_of_fst11) iv dExpr pf
            match heqInner? with
            | none => p0
            | some heq => mkApp5 (mkConst ``treeDepth_of_proj1_fst_eq) inner iv dExpr heq p0
          | false, true =>
            let p0 := mkApp3 (mkConst ``td_fst_proj1_of_fst11) iv dExpr pf
            match heqInner? with
            | none => p0
            | some heq => mkApp5 (mkConst ``treeDepth_of_fst_proj1_eq) inner iv dExpr heq p0
          | false, false =>
            match heqInner? with
            | none => pf
            | some heq => mkApp5 (mkConst ``treeDepth_of_fst11_eq) inner iv dExpr heq pf
        let pfTv := match heqOuter? with
          | none => pfOv
          | some heqO =>
            if tvRaw then mkApp5 (mkConst ``treeDepth_of_proj1_eq) outer ov dExpr heqO pfOv
            else mkApp5 (mkConst ``treeDepth_of_fst_eq) outer ov dExpr heqO pfOv
        return some (.const d, pfTv)
      let fn := iv.getAppFn
      let args := iv.getAppArgs
      if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata && args.size == 1 then
        let c := args[0]!
        let (nc, hc) ← runPolInDepth polRef ((proveVecNatBound c).run vecRef)
        let kc := nc.size
        let d := Nat.add kc 88
        let pf := mkApp7 (mkConst ``treeDepth_un_const_xcore_of_le_to) c (mkNatLit nc) (mkNatLit kc) (mkNatLit d) hc boolTrueRefl boolTrueRefl
        wrapPairEq d pf
      else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata && args.size == 1 then
        let k := args[0]!
        let (nk, hk) ← runPolInDepth polRef ((proveVecNatBound k).run vecRef)
        let bk := nk.size
        let d := Nat.add bk 104
        let pf := mkApp7 (mkConst ``treeDepth_un_pow_xcore_of_le_to) k (mkNatLit nk) (mkNatLit bk) (mkNatLit d) hk boolTrueRefl boolTrueRefl
        wrapPairEq d pf
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata && args.size == 1 then
        let dPol := args[0]!
        let (s, hd) ← runPolInDepth polRef ((proveVecNatPol dPol).run vecRef)
        let ls := s.toLogSummary
        let d := logPolValHole ls + 400
        let hdLog := mkApp3 (mkConst ``VecNatPolLe.toLogPolLe) dPol (mkVecNatSummaryExpr s) hd
        let pf := mkApp3 (mkConst ``treeDepth_pol_val_xcore_log_le) dPol (mkLogSummaryExpr ls) hdLog
        wrapPairEq d pf
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata && args.size == 2 then
        let d0 := args[0]!
        let p := args[1]!
        let (b0, pf0) ← proveDepthCore boundaryStop (vecNatBoundaryHook polRef vecRef) (.proj ``Prod 0 (.proj ``Prod 0 d0))
          (some (depthExpose polRef))
        let d0Val ← match b0 with | .const d => pure d | .param _ => throwError "vecNatBoundaryHook: param d0"
        let pf0 := mkApp3 (mkConst ``td_fst11_of_proj11) d0 (mkNatLit d0Val) pf0
        let (s, hp) ← runPolInDepth polRef ((proveVecNatPol p).run vecRef)
        let ls := s.toLogSummary
        let d := logUnaryOfSzBound d0Val ls
        let hpLog := mkApp3 (mkConst ``VecNatPolLe.toLogPolLe) p (mkVecNatSummaryExpr s) hp
        let pf := mkApp6 (mkConst ``treeDepth_unary_of_sz_log_le) d0 p (mkNatLit d0Val) (mkLogSummaryExpr ls) pf0 hpLog
        wrapPairEq d pf
      else if fn.isConstOf unaryDgsParsName && args.size == 1 then
        let p := args[0]!
        let (s, hp) ← runPolInDepth polRef ((proveVecNatPol p).run vecRef)
        let ls := s.toLogSummary
        let d := logUnaryDgsParsBound ls
        let hpLog := mkApp3 (mkConst ``VecNatPolLe.toLogPolLe) p (mkVecNatSummaryExpr s) hp
        let pf := mkApp3 (mkConst ``treeDepth_unary_dgsPars_log_le) p (mkLogSummaryExpr ls) hpLog
        wrapPairEq d pf
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata && args.size == 2 then
        let h := args[0]!
        let p := args[1]!
        let (s, hp) ← runPolInDepth polRef ((proveVecNatPol p).run vecRef)
        let (d, hh) ← proveVecNatDepthUnaryAt polRef vecRef h s
        let pf := mkApp4 (mkConst ``treeDepth_unary_sub_le) h p (mkNatLit d) (.proj ``TreeDepthOf 0 (mkApp2 hh p hp))
        wrapPairEq d pf
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata && args.size == 2 then
        let h := args[0]!
        let p := args[1]!
        let (s, hp) ← runPolInDepth polRef ((proveVecNatPol p).run vecRef)
        let sArg := vnExtArgCap s
        let (dH, hh) ← proveVecNatDepthUnaryAt polRef vecRef h sArg
        let d := Nat.add (fastMax dH (Nat.add (fastSizeWide s.headDeg) 105)) 200
        let pfOf := mkApp6 (mkConst ``treeDepthOf_unary_ext_vn_at) h p (mkVecNatSummaryExpr s) (mkNatLit dH) hp hh
        wrapPairEq d (.proj ``TreeDepthOf 0 pfOf)
      else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata && args.size == 2 then
        let h := args[0]!
        let p := args[1]!
        let (s, hp) ← runPolInDepth polRef ((proveVecNatPol p).run vecRef)
        let sSub := vnConsSelfCap s
        let sArg := vnExtArgCap sSub
        let (dH, hh) ← proveVecNatDepthUnaryAt polRef vecRef h sArg
        let d := Nat.add (fastMax dH (Nat.add (fastSizeWide sSub.headDeg) 105)) 212
        let pfOf := mkApp6 (mkConst ``treeDepthOf_unary_cons_vn_at) h p (mkVecNatSummaryExpr s) (mkNatLit dH) hp hh
        wrapPairEq d (.proj ``TreeDepthOf 0 pfOf)
      else return none
    | _ => return none
  | _ => return none

partial def proveVecNatBound (e : Expr) : VecNatM (Nat × Expr) := do
  if let some res := (← (← read).get).vNatCache[e]? then return res
  (← read).modify fun st => { st with vNatNodes := st.vNatNodes + 1 }
  let (tv, heq?) ← liftM (whnfPolWithEq e true (some (mkConst ``Nat, Lean.Level.one)))
  let wrapNat (res : Nat × Expr) : VecNatM (Nat × Expr) := do
    match heq? with
    | none =>
      if tv != e then
        (← read).modify fun st => { st with vNatCache := st.vNatCache.insert e res }
      return res
    | some heq =>
      let (n, hTv) := res
      let pfE := mkApp5 (mkConst ``nat_le_of_eq) e tv (mkNatLit n) heq hTv
      emitVNNatProof e n pfE
  if tv != e then
    if let some res := (← (← read).get).vNatCache[tv]? then
      return ← wrapNat res
  let (nOut, pf) ← do
    if let some n := natLit? tv then
      pure (n, mkApp (mkConst ``Nat.le_refl) (mkNatLit n))
    else
      let fn := tv.getAppFn
      let args := tv.getAppArgs
      if fn.isConstOf ``QL.Named.keep && args.size == 2 then
        let (na, pfa) ← proveVecNatBound args[1]!
        pure (na, mkApp3 (mkConst ``nat_le_of_keep) args[1]! (mkNatLit na) pfa)
      else if fn.isConstOf ``QL.Const.Ca && args.size == 0 then
        let nCa : Nat := Nat.pow 2 880
        pure (nCa, mkApp2 (mkConst ``const_Ca_le_to) (mkNatLit nCa) boolTrueRefl)
      else if (fn.isConstOf ``Nat.add && args.size == 2) ||
              (fn.isConstOf ``HAdd.hAdd && args.size == 6) then
        let a := if fn.isConstOf ``Nat.add then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.add then args[1]! else args[5]!
        let (na, pfa) ← proveVecNatBound a
        let (nb, pfb) ← proveVecNatBound b
        let n := Nat.add na nb
        pure (n, mkAppN (mkConst ``nat_add_le_to)
          #[a, b, mkNatLit na, mkNatLit nb, mkNatLit n, pfa, pfb, boolTrueRefl])
      else if fn.isConstOf ``Nat.succ && args.size == 1 then
        let a := args[0]!
        let (na, pfa) ← proveVecNatBound a
        let n := Nat.add na 1
        pure (n, mkApp5 (mkConst ``nat_succ_le_to) a (mkNatLit na) (mkNatLit n) pfa boolTrueRefl)
      else if (fn.isConstOf ``Nat.mul && args.size == 2) ||
              (fn.isConstOf ``HMul.hMul && args.size == 6) then
        let a := if fn.isConstOf ``Nat.mul then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.mul then args[1]! else args[5]!
        let (na, pfa) ← proveVecNatBound a
        let (nb, pfb) ← proveVecNatBound b
        let n := Nat.mul na nb
        pure (n, mkAppN (mkConst ``nat_mul_le_to)
          #[a, b, mkNatLit na, mkNatLit nb, mkNatLit n, pfa, pfb, boolTrueRefl])
      else if (fn.isConstOf ``Nat.sub && args.size == 2) ||
              (fn.isConstOf ``HSub.hSub && args.size == 6) then
        let a := if fn.isConstOf ``Nat.sub then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.sub then args[1]! else args[5]!
        let (na, pfa) ← proveVecNatBound a
        pure (na, mkApp6 (mkConst ``nat_sub_le_to) a b (mkNatLit na) (mkNatLit na) pfa boolTrueRefl)
      else if (fn.isConstOf ``Nat.div && args.size == 2) ||
              (fn.isConstOf ``HDiv.hDiv && args.size == 6) then
        let a := if fn.isConstOf ``Nat.div then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.div then args[1]! else args[5]!
        let (na, pfa) ← proveVecNatBound a
        pure (na, mkApp6 (mkConst ``nat_div_le_to) a b (mkNatLit na) (mkNatLit na) pfa boolTrueRefl)
      else if (fn.isConstOf ``Nat.mod && args.size == 2) ||
              (fn.isConstOf ``HMod.hMod && args.size == 6) then
        let a := if fn.isConstOf ``Nat.mod then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.mod then args[1]! else args[5]!
        let (na, pfa) ← proveVecNatBound a
        pure (na, mkApp6 (mkConst ``nat_mod_le_to) a b (mkNatLit na) (mkNatLit na) pfa boolTrueRefl)
      else if (fn.isConstOf ``Nat.max && args.size == 2) ||
              (fn.isConstOf ``Max.max && args.size == 4) then
        let a := if fn.isConstOf ``Nat.max then args[0]! else args[2]!
        let b := if fn.isConstOf ``Nat.max then args[1]! else args[3]!
        let (na, pfa) ← proveVecNatBound a
        let (nb, pfb) ← proveVecNatBound b
        let n := fastMax na nb
        pure (n, mkAppN (mkConst ``nat_max_le_to)
          #[a, b, mkNatLit na, mkNatLit nb, mkNatLit n, pfa, pfb, boolTrueRefl])
      else if (fn.isConstOf ``Nat.min && args.size == 2) ||
              (fn.isConstOf ``Min.min && args.size == 4) then
        let a := if fn.isConstOf ``Nat.min then args[0]! else args[2]!
        let b := if fn.isConstOf ``Nat.min then args[1]! else args[3]!
        let (na, pfa) ← proveVecNatBound a
        let (nb, pfb) ← proveVecNatBound b
        let n := cond (Nat.ble na nb) na nb
        pure (n, mkAppN (mkConst ``nat_min_le_to)
          #[a, b, mkNatLit na, mkNatLit nb, mkNatLit n, pfa, pfb, boolTrueRefl])
      else if (fn.isConstOf ``Nat.pow && args.size == 2) ||
              (fn.isConstOf ``HPow.hPow && args.size == 6) then
        let a := if fn.isConstOf ``Nat.pow then args[0]! else args[4]!
        let b := if fn.isConstOf ``Nat.pow then args[1]! else args[5]!
        match ← liftM (evalSmallClosedNat? b) with
        | some bLit =>
          if natLit? a == some 2 then
            let n := Nat.pow 2 bLit
            pure (n, mkApp3 (mkConst ``nat_pow2_le_to) b (mkNatLit n) boolTrueRefl)
          else
            let (na, pfa) ← proveVecNatBound a
            let n := Nat.pow na bLit
            pure (n, mkApp6 (mkConst ``nat_pow_le_to) a b (mkNatLit na) (mkNatLit n) pfa boolTrueRefl)
        | none =>
          let (na, pfa) ← proveVecNatBound a
          let (nb, pfb) ← proveVecNatBound b
          let na' := fastMax na 1
          let pfa' := if na >= 1 then pfa
            else mkAppN (mkConst ``nat_max_le_to) #[a, mkNatLit 0, mkNatLit na, mkNatLit 0, mkNatLit na', pfa, mkApp (mkConst ``Nat.le_refl) (mkNatLit 0), boolTrueRefl]
          let n := Nat.pow na' nb
          pure (n, mkAppN (mkConst ``nat_pow_le_both_to)
            #[a, b, mkNatLit na', mkNatLit nb, mkNatLit n, pfa', pfb, boolTrueRefl, boolTrueRefl])
      else if fn.isConstOf ``Nat.size && args.size == 1 then
        let a := args[0]!
        let (na, pfa) ← proveVecNatBound a
        let k := na.size
        pure (k, mkApp7 (mkConst ``nat_size_le_to) a (mkNatLit na) (mkNatLit k) (mkNatLit k) pfa boolTrueRefl boolTrueRefl)
      else if fn.isConstOf ``Nat.log2 && args.size == 1 then
        let a := args[0]!
        let (na, pfa) ← proveVecNatBound a
        let k := na.size
        pure (k, mkApp7 (mkConst ``nat_log2_le_to) a (mkNatLit na) (mkNatLit k) (mkNatLit k) pfa boolTrueRefl boolTrueRefl)
      else if fn.isConstOf ``ite && args.size == 5 then
        let (na, pfa) ← proveVecNatBound args[3]!
        let (nb, pfb) ← proveVecNatBound args[4]!
        let n := fastMax na nb
        pure (n, mkAppN (mkConst ``nat_ite_le_to)
          #[args[1]!, args[2]!, args[3]!, args[4]!, mkNatLit na, mkNatLit nb, mkNatLit n, pfa, pfb, boolTrueRefl])
      else if fn.isConstOf ``QL.Tier.bits && args.size == 1 then
        let t ← liftM (whnfPol args[0]!)
        if t.getAppFn.isConstOf ``QL.Pol.flat && t.getAppNumArgs == 1 then
          let p := t.getAppArgs[0]!
          let (s, hP) ← proveVecNatPol p
          let n := Nat.add s.bits (Nat.mul 3 s.tiers)
          pure (n, mkApp5 (mkConst ``vnpol_flat_bits_le_to) p (← getVecNatSum s) hP (mkNatLit n) boolTrueRefl)
        else throwError "proveVecNatBound: unexpected Tier.bits arg: {t}"
      else if fn.isConstOf ``QL.Tier.deg && args.size == 1 then
        let t ← liftM (whnfPol args[0]!)
        if t.getAppFn.isConstOf ``QL.Pol.flat && t.getAppNumArgs == 1 then
          let p := t.getAppArgs[0]!
          let (s, hP) ← proveVecNatPol p
          let n := s.maxDeg
          pure (n, mkApp5 (mkConst ``vnpol_flat_deg_le_to) p (← getVecNatSum s) hP (mkNatLit n) boolTrueRefl)
        else throwError "proveVecNatBound: unexpected Tier.deg arg: {t}"
      else if fn.isConstOf ``QL.Tier.top && args.size == 2 then
        let t ← liftM (whnfPol args[0]!)
        if t.getAppFn.isConstOf ``QL.Pol.flat && t.getAppNumArgs == 1 then
          let p := t.getAppArgs[0]!
          match args[1]! with
          | .lam _ _ (.app (.app (.const ``QL.Monomial.degAt _) (.bvar 0)) jExpr) _ =>
            let (s, hP) ← proveVecNatPol p
            let n := s.maxDeg
            pure (n, mkApp6 (mkConst ``vnpol_flat_top_degAt_le_to) p jExpr (← getVecNatSum s) hP (mkNatLit n) boolTrueRefl)
          | _ => throwError "proveVecNatBound: unexpected Tier.top fn: {args[1]!}"
        else throwError "proveVecNatBound: unexpected Tier.top arg: {t}"
      else if fn.isConstOf ``QL.Pol.top && args.size == 2 then
        let p := args[0]!
        let (s, hP) ← proveVecNatPol p
        let n := s.headDeg
        pure (n, mkApp5 (mkConst ``vnpol_top_headD_deg_le_to) p (← getVecNatSum s) hP (mkNatLit n) boolTrueRefl)
      else if let some d := matchPolValE? tv then
        let (s, hP) ← proveVecNatPol d
        let n := fastMax s.bits s.maxDeg
        pure (n, mkApp5 (mkConst ``vnpol_val_E_le_to) d (← getVecNatSum s) hP (mkNatLit n) boolTrueRefl)
      else if fn.isConstOf ``QL.leafCount && args.size == 3 then
        let α ← liftM (PolEvalMeta.expandSynth 128 args[0]!)
        let a := args[2]!
        if α.isConstOf ``Nat then
          let (na, pfa) ← proveVecNatBound a
          let k := na.size
          let n := Nat.pow 2 (Nat.add k 1)
          pure (n, mkApp7 (mkConst ``leafCount_nat_le_to) a (mkNatLit na) (mkNatLit k) (mkNatLit n) pfa boolTrueRefl boolTrueRefl)
        else if α.isConstOf ``QL.UnaryNumber then
          let av ← liftM (whnfPol a)
          if av.getAppFn.isConstOf ``QL.UnaryNumber.mk && av.getAppNumArgs == 1 then
            let inner ← liftM (whnfPol av.getAppArgs[0]!)
            if (inner.getAppFn.isConstOf ``HMod.hMod && inner.getAppNumArgs == 6 &&
                natLit? inner.getAppArgs[5]! == some 64) then
              pure (9223372036854775808, mkApp (mkConst ``leafCount_unaryNumber_mod64_le) inner.getAppArgs[4]!)
            else if (inner.getAppFn.isConstOf ``Nat.mod && inner.getAppNumArgs == 2 &&
                natLit? inner.getAppArgs[1]! == some 64) then
              pure (9223372036854775808, mkApp (mkConst ``leafCount_unaryNumber_mod64_le) inner.getAppArgs[0]!)
            else
              match ← liftM (evalSmallClosedNat? tv) with
              | some n => pure (n, mkApp (mkConst ``Nat.le_refl) (mkNatLit n))
              | none => throwError "proveVecNatBound: non-closed leafCount UnaryNumber: {av}"
          else
            match ← liftM (evalSmallClosedNat? tv) with
            | some n => pure (n, mkApp (mkConst ``Nat.le_refl) (mkNatLit n))
            | none => throwError "proveVecNatBound: non-closed leafCount UnaryNumber: {av}"
        else if let some d := matchPolValList? (← liftM (whnfPol a)) then
          let (s, hP) ← proveVecNatPol d
          let e := Nat.add s.tiers (fastMax 19 (fastMax (Nat.add (fastSizeWide s.bits) 3)
            (Nat.add (Nat.add s.count (fastSizeWide s.maxCoordDeg)) 13)))
          let n := Nat.pow 2 e
          pure (n, mkApp5 (mkConst ``vnleafCount_pol_val_list_le_nat_to) d (← getVecNatSum s) hP (mkNatLit n) boolTrueRefl)
        else
          match ← liftM (evalSmallClosedNat? tv) with
          | some n => pure (n, mkApp (mkConst ``Nat.le_refl) (mkNatLit n))
          | none =>
            let encExpr := mkApp3 (mkConst ``QL.Enc.enc) args[0]! args[1]! args[2]!
            let (d, pfD) ← runDepthInVecNat encExpr
            let n := Nat.pow 2 d
            pure (n, mkApp5 (mkConst ``treeSize_le_of_depth_nat) encExpr (mkNatLit d) (mkNatLit n) pfD boolTrueRefl)
      else if fn.isConstOf ``QL.BinaryTree.size && args.size == 1 then
        let t := args[0]!
        let (d, pfD) ← runDepthInVecNat t
        let n := Nat.pow 2 d
        pure (n, mkApp5 (mkConst ``treeSize_le_of_depth_nat) t (mkNatLit d) (mkNatLit n) pfD boolTrueRefl)
      else
        match ← liftM (evalSmallClosedNat? tv) with
        | some n => pure (n, mkApp (mkConst ``Nat.le_refl) (mkNatLit n))
        | none => throwError "proveVecNatBound: unhandled Nat expression: {tv}"
  let resTv ← emitVNNatProof tv nOut pf
  wrapNat resTv

partial def proveVecNatFactorBound (c : Expr) : VecNatM (Nat × Expr × Expr) := do
  let cv ← liftM (whnfPol c)
  let fn := cv.getAppFn
  let args := cv.getAppArgs
  if fn.isConstOf ``OfNat.ofNat && natLit? cv == some 1 then
    return (0, mkConst ``factor_one_lead_lt, mkConst ``factor_bits_one_le_nat)
  else if fn.isConstOf ``QL.Factor.above && args.size == 2 then
    let (nn, hN) ← proveVecNatBound args[0]!
    let (ne, hE) ← proveVecNatBound args[1]!
    let kn := nn.size
    let b := Nat.add (Nat.add kn ne) 4
    let hlead := mkApp2 (mkConst ``factor_above_lead_lt) args[0]! args[1]!
    let hbits := mkAppN (mkConst ``factor_bits_above_nat_to)
      #[args[0]!, args[1]!, mkNatLit nn, mkNatLit kn, mkNatLit ne, mkNatLit b, hN, hE, boolTrueRefl, boolTrueRefl]
    return (b, hlead, hbits)
  else if fn.isConstOf ``QL.Factor.mk && args.size == 2 then
    let lExp ← liftM (PolEvalMeta.expandSynth 128 (← whnfPol args[0]!))
    if let some lLit := natLit? lExp then
      if lLit < 65536 then
        let (ne, hE) ← proveVecNatBound args[1]!
        let b := Nat.add (fastSizeWide lLit) ne
        let ltProp := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit lLit) (mkNatPow2 16)
        let ltDec := mkApp2 (mkConst ``Nat.decLt) (mkNatLit lLit) (mkNatPow2 16)
        let hlead := mkApp3 (mkConst ``of_decide_eq_true) ltProp ltDec boolTrueRefl
        let hL := mkApp (mkConst ``Nat.le_refl) (mkNatLit lLit)
        let hbits := mkAppN (mkConst ``factor_bits_mk_nat_to)
          #[args[0]!, args[1]!, mkNatLit lLit, mkNatLit ne, mkNatLit b, hL, hE, boolTrueRefl]
        return (b, hlead, hbits)
    throwError "proveVecNatFactorBound: Factor.mk with non-small lead: {cv}"
  else
    let cExp ← liftM (PolEvalMeta.expandSynth 128 cv)
    let lead? ← liftM (evalSmallClosedNat? (mkApp (mkConst ``QL.Factor.lead) cExp))
    let bits? ← liftM (evalSmallClosedNat? (mkApp (mkConst ``QL.Factor.bits) cExp))
    match lead?, bits? with
    | some l, some b =>
      if l < 65536 then
        let ltProp := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat)
          (mkApp (mkConst ``QL.Factor.lead) c) (mkNatPow2 16)
        let ltDec := mkApp2 (mkConst ``Nat.decLt) (mkApp (mkConst ``QL.Factor.lead) c) (mkNatPow2 16)
        let hlead := mkApp3 (mkConst ``of_decide_eq_true) ltProp ltDec boolTrueRefl
        let leProp := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat)
          (mkApp (mkConst ``QL.Factor.bits) c) (mkNatLit b)
        let leDec := mkApp2 (mkConst ``Nat.decLe) (mkApp (mkConst ``QL.Factor.bits) c) (mkNatLit b)
        let hbits := mkApp3 (mkConst ``of_decide_eq_true) leProp leDec boolTrueRefl
        return (b, hlead, hbits)
      else throwError "proveVecNatFactorBound: closed factor lead ≥ 2^16: {l}"
    | _, _ => throwError "proveVecNatFactorBound: unhandled Factor: {cExp}"

partial def proveVecNatSubst (σ : Expr) (w : Nat) : VecNatM (List (VecNatSummary × VecNatSummary) × Expr) := do
  if w == 0 then
    return ([], mkApp (mkConst ``VecNatSubstLe.nil) σ)
  if let some res := (← (← read).get).vSubstCache[(σ, w)]? then return res
  (← read).modify fun st => { st with vSubstNodes := st.vSubstNodes + 1 }
  let substTy := mkForall `n .default (mkConst ``Nat) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``QL.Pol) (mkConst ``QL.Pol))
  let (tv, heq?) ← liftM (whnfPolWithEq σ true (some (substTy, Lean.Level.one)))
  let wrapSubst (res : List (VecNatSummary × VecNatSummary) × Expr) :
      VecNatM (List (VecNatSummary × VecNatSummary) × Expr) := do
    match heq? with
    | none =>
      if tv != σ then
        (← read).modify fun st => { st with vSubstCache := st.vSubstCache.insert (σ, w) res }
      return res
    | some heq =>
      let (es, hTv) := res
      let pfσ := mkApp5 (mkConst ``VecNatSubstLe.of_eq) σ tv (← getVecNatList es) heq hTv
      emitVNSubstProof σ w es pfσ
  if tv != σ then
    if let some res := (← (← read).get).vSubstCache[(tv, w)]? then
      return ← wrapSubst res
  let fn := tv.getAppFn
  let args := tv.getAppArgs
  let (es, pf) ← do
    if fn.isConstOf ``QL.Named.keep && args.size == 2 then
      let (es1, h1) ← proveVecNatSubst args[1]! w
      pure (es1, mkApp3 (mkConst ``VecNatSubstLe.of_keep) args[1]! (← getVecNatList es1) h1)
    else if fn.isConstOf ``QL.Pol.self && args.size == 0 then
      pure (vnSelfEntries w, mkApp (mkConst ``VecNatSubstLe.of_self) (mkNatLit w))
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.same.xdata && args.size == 0 then
      pure (vnSelfEntries w, mkApp (mkConst ``VecNatSubstLe.of_bounds_same) (mkNatLit w))
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.of_parts.xdata && args.size == 0 then
      pure (vnSelfEntries w, mkApp (mkConst ``VecNatSubstLe.of_bounds_of_parts) (mkNatLit w))
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.refl.xdata && args.size == 0 then
      pure (vnSelfEntries w, mkApp (mkConst ``VecNatSubstLe.of_bounds_refl) (mkNatLit w))
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.toOver.xdata && args.size == 2 then
      let τ := args[0]!
      let p := args[1]!
      let (sP, hP) ← proveVecNatPol p
      let (esτ, hτ) ← proveVecNatSubst τ (Max.max (w - 1) 1)
      match esτ with
      | (s01, s02) :: rest =>
        let esOut := ((sP, vnAddCap sP s02) :: (s01, s02) :: rest).take w
        let pf := mkAppN (mkConst ``VecNatSubstLe.of_bounds_toOver)
          #[τ, p, mkNatLit w, (← getVecNatSum sP), (← getVecNatSum s01), (← getVecNatSum s02),
            (← getVecNatList rest), hP, hτ]
        pure (esOut, pf)
      | [] => throwError "proveVecNatSubst: impossible empty esτ in toOver"
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.older.xdata && args.size == 1 then
      let σ' := args[0]!
      let (es', h') ← proveVecNatSubst σ' w
      let esOut := es'.map fun p => (vnShiftCap p.1, vnShiftCap p.2)
      pure (esOut, mkApp3 (mkConst ``VecNatSubstLe.of_bounds_older) σ' (← getVecNatList es') h')
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.trans.xdata && args.size == 2 then
      let σ' := args[0]!
      let τ' := args[1]!
      let (esτ, hτ) ← proveVecNatSubst τ' w
      let wNeed := vnEntriesMaxWidth esτ
      let (esσ, hσ) ← proveVecNatSubst σ' wNeed
      let esOut := esτ.map fun p => (vnSubstCap p.1 esσ, vnSubstCap p.2 esσ)
      let hw := mkNatLeProof wNeed esσ.length
      pure (esOut, mkAppN (mkConst ``VecNatSubstLe.of_bounds_trans)
        #[σ', τ', (← getVecNatList esτ), (← getVecNatList esσ), hτ, hσ, hw])
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.of_sz.xdata && args.size == 1 then
      let p := args[0]!
      let (sP, hP) ← proveVecNatPol p
      pure (List.replicate w (sP, sP),
        mkApp4 (mkConst ``VecNatSubstLe.of_bounds_of_sz) p (mkNatLit w) (← getVecNatSum sP) hP)
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Bounds.pull.xdata && args.size == 1 then
      let σ' := args[0]!
      let (es', h') ← proveVecNatSubst σ' w
      pure (es', mkApp3 (mkConst ``VecNatSubstLe.of_bounds_pull) σ' (← getVecNatList es') h')
    else if fn.isConstOf ``QL.Pol.recall && args.size == 2 then
      let tbl ← liftM (whnfPol args[0]!)
      if tbl.getAppFn.isConstOf ``QL.Pol.table && tbl.getAppNumArgs == 2 then
        let nExpr := tbl.getAppArgs[0]!
        let τ := args[1]!
        let (esτ, hτ) ← proveVecNatSubst τ w
        pure (esτ, mkApp4 (mkConst ``VecNatSubstLe.of_recall) nExpr τ (← getVecNatList esτ) hτ)
      else throwError "proveVecNatSubst: unexpected Pol.recall table: {tbl}"
    else if fn.isConstOf ``QL.Pol.cons && args.size == 2 then
      let p := args[0]!
      let τ := args[1]!
      let (sP, hP) ← proveVecNatPol p
      let (esτ, hτ) ← proveVecNatSubst τ (Max.max (w - 1) 1)
      match esτ with
      | (s01, s02) :: rest =>
        let esOut := ((sP, vnAddCap sP s02) :: (s01, s02) :: rest).take w
        let pf := mkAppN (mkConst ``VecNatSubstLe.of_cons_take)
          #[p, τ, (← getVecNatSum sP), (← getVecNatSum s01), (← getVecNatSum s02),
            (← getVecNatList rest), mkNatLit w, hP, hτ]
        pure (esOut, pf)
      | [] => throwError "proveVecNatSubst: impossible empty esτ in Pol.cons"
    else if fn.isConstOf ``QL.Pol.consWith && args.size == 3 then
      let p := args[0]!
      let sThunk := args[1]!
      let τ := args[2]!
      let (sP, hP) ← proveVecNatPol p
      let sGetExpr := mkApp2 (mkConst ``Thunk.get [0]) (mkConst ``QL.Pol) sThunk
      let (sS, hS) ← proveVecNatPol sGetExpr
      let (esτ, hτ) ← proveVecNatSubst τ (w - 1)
      let esOut := (sP, sS) :: esτ
      pure (esOut, mkAppN (mkConst ``VecNatSubstLe.of_consWith)
        #[p, sThunk, τ, (← getVecNatSum sP), (← getVecNatSum sS), (← getVecNatList esτ), hP, hS, hτ])
    else match tv with
      | .lam _ _ body _ =>
        if !body.hasLooseBVar 0 then
          let bv ← liftM (whnfPol body)
          if bv.getAppFn.isConstOf ``Prod.mk && bv.getAppNumArgs == 4 then
            let bargs := bv.getAppArgs
            let p1 := bargs[2]!
            let p2 := bargs[3]!
            let (s1, h1) ← proveVecNatPol p1
            let (s2, h2) ← proveVecNatPol p2
            pure (List.replicate w (s1, s2),
              mkAppN (mkConst ``VecNatSubstLe.of_const)
                #[p1, p2, (← getVecNatSum s1), (← getVecNatSum s2), mkNatLit w, h1, h2])
          else throwError "proveVecNatSubst: non-Prod constant lambda: {bv}"
        else
          match body with
          | .app (.app (.app (.app (.const ``Prod.mk _) _) _) p1) p2 =>
            match p1, p2 with
            | .app (.const ``QL.Pol.shift _) x1, .app (.const ``QL.Pol.shift _) x2 =>
              match matchProdProj? x1, matchProdProj? x2 with
              | some (0, .app σ' (.bvar 0)), some (1, .app σ'' (.bvar 0)) =>
                if σ' == σ'' then
                  let (es', h') ← proveVecNatSubst σ' w
                  let esOut := es'.map fun p => (vnShiftCap p.1, vnShiftCap p.2)
                  pure (esOut, mkApp3 (mkConst ``VecNatSubstLe.of_shift) σ' (← getVecNatList es') h')
                else throwError "proveVecNatSubst: shift mismatch"
              | _, _ => throwError "proveVecNatSubst: unexpected shift lambda body: {p1}"
            | .app (.app (.const ``QL.Pol.subst _) x1) τ1, .app (.app (.const ``QL.Pol.subst _) x2) τ2 =>
              match matchProdProj? x1, matchProdProj? x2 with
              | some (0, .app σ' (.bvar 0)), some (1, .app σ'' (.bvar 0)) =>
                if σ' == σ'' && τ1 == τ2 then
                  let (es', h') ← proveVecNatSubst σ' w
                  let wNeed := vnEntriesMaxWidth es'
                  let (esτ, hτ) ← proveVecNatSubst τ1 wNeed
                  let esOut := es'.map fun p => (vnSubstCap p.1 esτ, vnSubstCap p.2 esτ)
                  let hw := mkNatLeProof wNeed esτ.length
                  pure (esOut, mkAppN (mkConst ``VecNatSubstLe.of_trans)
                    #[σ', τ1, (← getVecNatList es'), (← getVecNatList esτ), h', hτ, hw])
                else throwError "proveVecNatSubst: trans mismatch"
              | _, _ => throwError "proveVecNatSubst: unexpected trans lambda body: {p1}"
            | _, _ => throwError "proveVecNatSubst: unexpected Prod.mk lambda: {body}"
          | _ =>
            if body.isApp && body.appArg! == .bvar 0 && !body.appFn!.hasLooseBVar 0 then
              proveVecNatSubst body.appFn! w
            else throwError "proveVecNatSubst: unhandled lambda body: {body}"
      | _ => throwError "proveVecNatSubst: unhandled substitution term: {tv}"
  let resTv ← emitVNSubstProof tv w es pf
  wrapSubst resTv

partial def proveVecNatUnaryAt (h : Expr) (s : VecNatSummary) :
    VecNatM (VecNatSummary × VecNatSummary × Expr) := do
  if let some res := (← (← read).get).vUnaryPolCache[(h, s)]? then return res
  let (hv, heq?) ← liftM (whnfPolWithEq h)
  let sExpr ← getVecNatSum s
  let wrapResult (s1 s2 : VecNatSummary) (fvHv : Expr) : VecNatM (VecNatSummary × VecNatSummary × Expr) := do
    match heq? with
    | none =>
      if hv != h then
        (← read).modify fun st => { st with vUnaryPolCache := st.vUnaryPolCache.insert (h, s) (s1, s2, fvHv) }
      return (s1, s2, fvHv)
    | some heq =>
      let pfH := mkApp7 (mkConst ``VecNatPolPair2Le.unary_of_eq) h hv sExpr
        (← getVecNatSum s1) (← getVecNatSum s2) heq fvHv
      emitVNUnaryPolProof h s s1 s2 pfH
  if hv != h then
    if let some (s1, s2, fvHv) := (← (← read).get).vUnaryPolCache[(hv, s)]? then
      return ← wrapResult s1 s2 fvHv
  let fn := hv.getAppFn
  let args := hv.getAppArgs
  let (s1, s2, fvHv) ←
    if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata && args.size == 1 then
      let d0 := args[0]!
      let (sd12, hd) ← proveVecNatPol (.proj ``Prod 1 (.proj ``Prod 0 d0))
      let s1 := vnUnaryOfSz12Cap sd12 s
      let s2 := vnUnaryOfSz2Cap s
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkApp2 (mkConst ``VecNatPolLe) (mkBVar 0) sExpr) <|
        mkApp6 (mkConst ``vnPair2_unary_of_sz) d0 (mkBVar 1) (← getVecNatSum sd12) sExpr hd (mkBVar 0)
      emitVNUnaryPolProof hv s s1 s2 pf
    else if fn.isConstOf unaryDgsParsName && args.size == 0 then
      let s1 := vnUnaryDgsPars12Cap s
      let s2 := vnUnaryDgsPars2Cap s
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkApp2 (mkConst ``VecNatPolLe) (mkBVar 0) sExpr) <|
        mkApp3 (mkConst ``vnPair2_unary_dgsPars) (mkBVar 1) sExpr (mkBVar 0)
      emitVNUnaryPolProof hv s s1 s2 pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata && args.size == 1 then
      let h' := args[0]!
      let (sH1, sH2, hh') ← proveVecNatUnaryAt h' s
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkApp2 (mkConst ``VecNatPolLe) (mkBVar 0) sExpr) <|
        mkApp7 (mkConst ``vnPair2_unary_sub_at) h' (mkBVar 1) sExpr
          (← getVecNatSum sH1) (← getVecNatSum sH2) (mkBVar 0) hh'
      emitVNUnaryPolProof hv s sH1 sH2 pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata && args.size == 1 then
      let h' := args[0]!
      let sArg := vnExtArgCap s
      let (sH1, sH2, hh') ← proveVecNatUnaryAt h' sArg
      let s1 := vnUnaryExt12Cap sH1 sH2 s.headDeg
      let s2 := vnUnaryExt2Cap sH2 s.headDeg
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkApp2 (mkConst ``VecNatPolLe) (mkBVar 0) sExpr) <|
        mkApp7 (mkConst ``vnPair2_unary_ext_at) h' (mkBVar 1) sExpr
          (← getVecNatSum sH1) (← getVecNatSum sH2) (mkBVar 0) hh'
      emitVNUnaryPolProof hv s s1 s2 pf
    else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata && args.size == 1 then
      let h' := args[0]!
      let sSub := vnConsSelfCap s
      let sArg := vnExtArgCap sSub
      let (sH1, sH2, hh') ← proveVecNatUnaryAt h' sArg
      let s1 := vnUnaryCons12Cap sH1 sH2 s
      let s2 := vnUnaryCons2Cap sH2 s
      let pf :=
        mkLambda `q .default (mkConst ``QL.Pol) <|
        mkLambda `hq .default (mkApp2 (mkConst ``VecNatPolLe) (mkBVar 0) sExpr) <|
        mkApp7 (mkConst ``vnPair2_unary_cons_at) h' (mkBVar 1) sExpr
          (← getVecNatSum sH1) (← getVecNatSum sH2) (mkBVar 0) hh'
      emitVNUnaryPolProof hv s s1 s2 pf
    else match hv with
      | .lam _ _ body _ =>
        let rec zetaBody : Expr → Expr
          | .letE _ _ v b _ => zetaBody (b.instantiate1 v)
          | .mdata _ b => zetaBody b
          | e => e
        let zb := zetaBody body
        if zb.isApp && zb.appArg! == .bvar 0 && !zb.appFn!.hasLooseBVar 0 then
          proveVecNatUnaryAt zb.appFn! s
        else if zb.getAppFn.isConstOf `QL.Named.Library.Poly.QL.PolyU.le.xdata && zb.getAppNumArgs == 2 then
          let arg0 := zb.getAppArgs[0]!
          let cExpr := zb.getAppArgs[1]!
          if arg0.isApp && arg0.appArg! == .bvar 0 && !arg0.appFn!.hasLooseBVar 0 && !cExpr.hasLooseBVar 0 then
            let h' := arg0.appFn!
            let (sH1, sH2, hh') ← proveVecNatUnaryAt h' s
            let wNeed := fastMax sH1.width sH2.width
            let (sc1, hc1) ← proveVecNatPol (.proj ``Prod 1 (.proj ``Prod 0 cExpr))
            let (entries, hc2) ← proveVecNatSubst (.proj ``Prod 1 cExpr) wNeed
            let s1 := vnUnaryPolyULe12Cap sH1 sc1 entries
            let s2 := vnUnaryPolyULe2Cap sH2 entries
            let hw1 := mkNatLeProof sH1.width entries.length
            let hw2 := mkNatLeProof sH2.width entries.length
            let pf :=
              mkLambda `q .default (mkConst ``QL.Pol) <|
              mkLambda `hq .default (mkApp2 (mkConst ``VecNatPolLe) (mkBVar 0) sExpr) <|
              mkAppN (mkConst ``vnPair2_unary_polyU_le_at)
                #[h', cExpr, mkBVar 1, sExpr, (← getVecNatSum sH1), (← getVecNatSum sH2),
                  (← getVecNatSum sc1), (← getVecNatList entries), mkBVar 0, hc1, hc2, hw1, hw2, hh']
            emitVNUnaryPolProof hv s s1 s2 pf
          else throwError "proveVecNatUnaryAt: unhandled PolyU.le lambda: {zb}"
        else if zb.getAppFn.isConstOf `QL.Named.Library.Poly.QL.PolyU.of_bd.xdata && zb.getAppNumArgs == 2 then
          let a1 := zb.getAppArgs[0]!
          let a2 := zb.getAppArgs[1]!
          match matchProdProj? a1, matchProdProj? a2 with
          | some (0, .app f1 (.bvar 0)), some (1, .app f2 (.bvar 0)) =>
            if f1 == f2 && !f1.hasLooseBVar 0 then
              let fv ← liftM (exposeThreeBinary 64 f1)
              if fv.getAppFn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Three.binary.xdata && fv.getAppNumArgs == 3 then
                let hx := fv.getAppArgs[0]!
                let hy := fv.getAppArgs[1]!
                let hz := fv.getAppArgs[2]!
                let (sx12, hhx1) ← proveVecNatPol (.proj ``Prod 1 (.proj ``Prod 0 hx))
                let (sx2, hhx2) ← proveVecNatPol (.proj ``Prod 1 hx)
                let (sy12, hhy1) ← proveVecNatPol (.proj ``Prod 1 (.proj ``Prod 0 hy))
                let (sy2, hhy2) ← proveVecNatPol (.proj ``Prod 1 hy)
                let (sz12, hhz1) ← proveVecNatPol (.proj ``Prod 1 (.proj ``Prod 0 hz))
                let (sz2, hhz2) ← proveVecNatPol (.proj ``Prod 1 hz)
                let s1 := vnThreeBinaryOfBd12Cap sx12 sx2 sy12 sy2 sz12 sz2 s
                let s2 := vnThreeBinaryOfBd2Cap sx2 sy2 sz2 s
                let pf :=
                  mkLambda `q .default (mkConst ``QL.Pol) <|
                  mkLambda `hq .default (mkApp2 (mkConst ``VecNatPolLe) (mkBVar 0) sExpr) <|
                  mkAppN (mkConst ``vnPair2_of_bd_three_binary)
                    #[hx, hy, hz, mkBVar 1,
                      (← getVecNatSum sx12), (← getVecNatSum sx2),
                      (← getVecNatSum sy12), (← getVecNatSum sy2),
                      (← getVecNatSum sz12), (← getVecNatSum sz2),
                      sExpr, hhx1, hhx2, hhy1, hhy2, hhz1, hhz2, mkBVar 0]
                emitVNUnaryPolProof hv s s1 s2 pf
              else throwError "proveVecNatUnaryAt: unhandled of_bd inner fn: {fv}"
            else throwError "proveVecNatUnaryAt: unhandled of_bd lambda: {zb}"
          | _, _ => throwError "proveVecNatUnaryAt: unhandled of_bd args: {zb}"
        else throwError "proveVecNatUnaryAt: unhandled lambda: {hv}"
      | _ => throwError "proveVecNatUnaryAt: unhandled base: {hv}"
  wrapResult s1 s2 fvHv

partial def proveVecNatPair? (x : Expr) : VecNatM (Option (VecNatSummary × VecNatSummary × Expr)) := do
  if let some res := (← (← read).get).vPairCache[x]? then return some res
  let provePair (a : Expr) : VecNatM (VecNatSummary × VecNatSummary × Expr) := do
    if let some res := (← (← read).get).vPairCache[a]? then return res
    let (av, heq?) ← liftM (whnfPolWithEq a)
    let (s1, s2, fvAv) ← do
      if let some res ← proveVecNatPair? av then pure res
      else
        let (s1, h1) ← proveVecNatPol (.proj ``Prod 1 (.proj ``Prod 0 av))
        let (s2, h2) ← proveVecNatPol (.proj ``Prod 1 av)
        let pf := mkApp5 (mkConst ``vnPair2_of_parts) av (← getVecNatSum s1) (← getVecNatSum s2) h1 h2
        emitVNPairProof av s1 s2 pf
    match heq? with
    | none => return (s1, s2, fvAv)
    | some heq =>
      let pfA := mkApp6 (mkConst ``VecNatPolPair2Le.of_eq) a av (← getVecNatSum s1) (← getVecNatSum s2) heq fvAv
      emitVNPairProof a s1 s2 pfA
  let fn := x.getAppFn
  let args := x.getAppArgs
  if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_const.xcore.xdata && args.size == 1 then
    let c := args[0]!
    let (nc, hc) ← proveVecNatBound c
    let s1 := vnUnConstXCore12Cap nc
    let s2 := vnUnConstXCore2Cap nc
    let pf := mkApp3 (mkConst ``vnPair2_un_const_xcore) c (mkNatLit nc) hc
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_const.xdata && args.size == 1 then
    let c := args[0]!
    let (nc, hc) ← proveVecNatBound c
    let s1 := vnUnConst12Cap nc
    let s2 := vnUnConst2Cap nc
    let pf := mkApp3 (mkConst ``vnPair2_un_const) c (mkNatLit nc) hc
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_pow.xcore.xdata && args.size == 1 then
    let k := args[0]!
    let (nk, hk) ← proveVecNatBound k
    let s1 := vnUnPowXCore12Cap nk
    let s2 := vnUnPowXCore2Cap nk
    let pf := mkApp3 (mkConst ``vnPair2_un_pow_xcore) k (mkNatLit nk) hk
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_pow.xdata && args.size == 2 then
    let a := args[0]!
    let c := args[1]!
    let (sA1, sA2, hA) ← provePair a
    let (nc, hc) ← proveVecNatBound c
    let s1 := vnUnPow12Cap sA1 sA2 nc
    let s2 := vnUnPow2Cap sA2 nc
    let pf := mkApp7 (mkConst ``vnPair2_un_pow) a (← getVecNatSum sA1) (← getVecNatSum sA2) hA c (mkNatLit nc) hc
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_add.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sA1, sA2, hA) ← provePair a
    let (sB1, sB2, hB) ← provePair b
    let s1 := vnUnAdd12Cap sA1 sA2 sB1 sB2
    let s2 := vnAddCap sA2 sB2
    let pf := mkAppN (mkConst ``vnPair2_un_add)
      #[a, b, (← getVecNatSum sA1), (← getVecNatSum sA2), (← getVecNatSum sB1), (← getVecNatSum sB2), hA, hB]
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_mul.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sA1, sA2, hA) ← provePair a
    let (sB1, sB2, hB) ← provePair b
    let s1 := vnUnMul12Cap sA1 sA2 sB1 sB2
    let s2 := vnUnMul2Cap sA2 sB2
    let pf := mkAppN (mkConst ``vnPair2_un_mul)
      #[a, b, (← getVecNatSum sA1), (← getVecNatSum sA2), (← getVecNatSum sB1), (← getVecNatSum sB2), hA, hB]
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.un_succ.xdata && args.size == 1 then
    let a := args[0]!
    let (sA1, sA2, hA) ← provePair a
    let s1 := vnUnSucc12Cap sA1
    let s2 := vnAddCap vnConst1 sA2
    let pf := mkApp4 (mkConst ``vnPair2_un_succ) a (← getVecNatSum sA1) (← getVecNatSum sA2) hA
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.PolyU.of_bd.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sa12, ha1) ← proveVecNatPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveVecNatPol (.proj ``Prod 1 a)
    let (sb, hb) ← proveVecNatPol b
    let s1 := vnOfBd12Cap sa12 sa2 sb
    let s2 := vnOfBd2Cap sa2 sb
    let pf := mkAppN (mkConst ``vnPair2_of_bd)
      #[a, b, (← getVecNatSum sa12), (← getVecNatSum sa2), (← getVecNatSum sb), ha1, ha2, hb]
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.PolyU.toPoly.xdata && args.size == 1 then
    let a := args[0]!
    let (sa12, ha1) ← proveVecNatPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveVecNatPol (.proj ``Prod 1 a)
    let s1 := vnToPoly12Cap sa12 sa2
    let s2 := vnToPoly2Cap sa2
    let pf := mkApp5 (mkConst ``vnPair2_toPoly) a (← getVecNatSum sa12) (← getVecNatSum sa2) ha1 ha2
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.nat_mul.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sa12, ha1) ← proveVecNatPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveVecNatPol (.proj ``Prod 1 a)
    let (sb12, hb1) ← proveVecNatPol (.proj ``Prod 1 (.proj ``Prod 0 b))
    let (sb2, hb2) ← proveVecNatPol (.proj ``Prod 1 b)
    let s1 := vnNatMul12Cap sa12 sa2 sb12 sb2
    let s2 := vnNatMul2Cap sa2 sb2
    let pf := mkAppN (mkConst ``vnPair2_nat_mul)
      #[a, b, (← getVecNatSum sa12), (← getVecNatSum sa2), (← getVecNatSum sb12), (← getVecNatSum sb2), ha1, ha2, hb1, hb2]
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.nat_pow.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sa12, ha1) ← proveVecNatPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveVecNatPol (.proj ``Prod 1 a)
    let (sb12, hb1) ← proveVecNatPol (.proj ``Prod 1 (.proj ``Prod 0 b))
    let (sb2, hb2) ← proveVecNatPol (.proj ``Prod 1 b)
    let s1 := vnNatPow12Cap sa12 sa2 sb12 sb2
    let s2 := vnNatPow2Cap sa2 sb2
    let pf := mkAppN (mkConst ``vnPair2_nat_pow)
      #[a, b, (← getVecNatSum sa12), (← getVecNatSum sa2), (← getVecNatSum sb12), (← getVecNatSum sb2), ha1, ha2, hb1, hb2]
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.nat_sub.xdata && args.size == 2 then
    let a := args[0]!
    let b := args[1]!
    let (sa12, ha1) ← proveVecNatPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveVecNatPol (.proj ``Prod 1 a)
    let (sb12, hb1) ← proveVecNatPol (.proj ``Prod 1 (.proj ``Prod 0 b))
    let (sb2, hb2) ← proveVecNatPol (.proj ``Prod 1 b)
    let s1 := vnNatSub12Cap sa12 sa2 sb12 sb2
    let s2 := vnNatSub2Cap sa2 sb2
    let pf := mkAppN (mkConst ``vnPair2_nat_sub)
      #[a, b, (← getVecNatSum sa12), (← getVecNatSum sa2), (← getVecNatSum sb12), (← getVecNatSum sb2), ha1, ha2, hb1, hb2]
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Poly.QL.Poly.nat_succ.xdata && args.size == 1 then
    let a := args[0]!
    let (sa12, ha1) ← proveVecNatPol (.proj ``Prod 1 (.proj ``Prod 0 a))
    let (sa2, ha2) ← proveVecNatPol (.proj ``Prod 1 a)
    let s1 := vnNatSucc12Cap sa12 sa2
    let s2 := vnNatSucc2Cap sa2
    let pf := mkApp5 (mkConst ``vnPair2_nat_succ) a (← getVecNatSum sa12) (← getVecNatSum sa2) ha1 ha2
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Poly.pol_val.xcore.xdata && args.size == 1 then
    let d := args[0]!
    let (s, hd) ← proveVecNatPol d
    let s1 := vnPolValXCore12Cap s
    let s2 := vnPolValXCore2Cap s
    let pf := mkApp3 (mkConst ``vnPair2_pol_val_xcore) d (← getVecNatSum s) hd
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.of_sz.xdata && args.size == 2 then
    let d0 := args[0]!
    let p := args[1]!
    let (sd12, hd) ← proveVecNatPol (.proj ``Prod 1 (.proj ``Prod 0 d0))
    let (s, hp) ← proveVecNatPol p
    let s1 := vnUnaryOfSz12Cap sd12 s
    let s2 := vnUnaryOfSz2Cap s
    let pf := mkApp6 (mkConst ``vnPair2_unary_of_sz) d0 p (← getVecNatSum sd12) (← getVecNatSum s) hd hp
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf unaryDgsParsName && args.size == 1 then
    let p := args[0]!
    let (s, hp) ← proveVecNatPol p
    let s1 := vnUnaryDgsPars12Cap s
    let s2 := vnUnaryDgsPars2Cap s
    let pf := mkApp3 (mkConst ``vnPair2_unary_dgsPars) p (← getVecNatSum s) hp
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.sub.xdata && args.size == 2 then
    let h := args[0]!
    let p := args[1]!
    let (s, hp) ← proveVecNatPol p
    let (sH1, sH2, hh) ← proveVecNatUnaryAt h s
    let pf := mkApp7 (mkConst ``vnPair2_unary_sub_at) h p (← getVecNatSum s)
      (← getVecNatSum sH1) (← getVecNatSum sH2) hp hh
    return some (← emitVNPairProof x sH1 sH2 pf)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.ext.xdata && args.size == 2 then
    let h := args[0]!
    let p := args[1]!
    let (s, hp) ← proveVecNatPol p
    let sArg := vnExtArgCap s
    let (sH1, sH2, hh) ← proveVecNatUnaryAt h sArg
    let s1 := vnUnaryExt12Cap sH1 sH2 s.headDeg
    let s2 := vnUnaryExt2Cap sH2 s.headDeg
    let pf := mkApp7 (mkConst ``vnPair2_unary_ext_at) h p (← getVecNatSum s)
      (← getVecNatSum sH1) (← getVecNatSum sH2) hp hh
    return some (← emitVNPairProof x s1 s2 pf)
  else if fn.isConstOf `QL.Named.Library.Texts.QL.Ctx.Unary.cons.xdata && args.size == 2 then
    let h := args[0]!
    let p := args[1]!
    let (s, hp) ← proveVecNatPol p
    let sSub := vnConsSelfCap s
    let sArg := vnExtArgCap sSub
    let (sH1, sH2, hh) ← proveVecNatUnaryAt h sArg
    let s1 := vnUnaryCons12Cap sH1 sH2 s
    let s2 := vnUnaryCons2Cap sH2 s
    let pf := mkApp7 (mkConst ``vnPair2_unary_cons_at) h p (← getVecNatSum s)
      (← getVecNatSum sH1) (← getVecNatSum sH2) hp hh
    return some (← emitVNPairProof x s1 s2 pf)
  else return none

partial def proveVecNatPol (e : Expr) : VecNatM (VecNatSummary × Expr) := do
  if let some res := (← (← read).get).vPolCache[e]? then return res
  (← read).modify fun st => { st with vPolNodes := st.vPolNodes + 1 }
  let pn := (← (← read).get).vPolNodes
  if pn % 50000 == 0 then
    let stV ← (← read).get
    let stP ← liftM (get : PolM PolEvalMeta.State)
    traceLog s!"[vnpol] vPolNodes={pn} vSubstNodes={stV.vSubstNodes} vNatNodes={stV.vNatNodes} vPair={stV.vPairCache.size} entries={stP.entries.size}"
  let (tv, heq?) ← liftM (whnfPolWithEq e true (some (mkConst ``QL.Pol, Lean.Level.one)))
  let wrapPol (res : VecNatSummary × Expr) : VecNatM (VecNatSummary × Expr) := do
    match heq? with
    | none =>
      if tv != e then
        (← read).modify fun st => { st with vPolCache := st.vPolCache.insert e res }
      return res
    | some heq =>
      let (s, hTv) := res
      let pfE := mkApp5 (mkConst ``VecNatPolLe.of_eq) e tv (← getVecNatSum s) heq hTv
      emitVNPolProof e s pfE
  if tv != e then
    if let some res := (← (← read).get).vPolCache[tv]? then
      return ← wrapPol res
  let fn := tv.getAppFn
  let args := tv.getAppArgs
  -- A stage may export bounds for only some projections. For a cache miss,
  -- unfold just its head definition, leaving the other stage boundaries intact.
  let missedProjection := fun (projection : String) => do
    let mut root := tv
    while let some (_, inner) := matchProdProj? root do
      root := inner
    if let some n := root.getAppFn.constName? then
      let st ← liftM (get : PolM PolEvalMeta.State)
      if st.extraStopPol n && !fastExtraStop n then
        if let some expanded ← unfoldDefinition? root then
          let next := tv.replace fun t => if t == root then some expanded else none
          if next != tv then return ← proveVecNatPol next
    throwError "proveVecNatPol: unhandled {projection} projection: {tv}"
  let (s, pf) ← do
    if fn.isConstOf ``QL.Named.keep && args.size == 2 then
      let (s1, h1) ← proveVecNatPol args[1]!
      pure (s1, mkApp3 (mkConst ``VecNatPolLe.of_keep) args[1]! (← getVecNatSum s1) h1)
    else
    match matchProdProj? tv with
    | some (0, inner) =>
      let iv ← liftM (whnfPol inner)
      if iv.getAppFn.isConstOf ``QL.Pol.self && iv.getAppNumArgs == 1 then
        match ← liftM (evalSmallClosedNat? iv.getAppArgs[0]!) with
        | some k => pure (vnSelf1Summary k, mkApp (mkConst ``VecNatPolLe.of_self_fst) iv.getAppArgs[0]!)
        | none => throwError "proveVecNatPol: non-closed Pol.self index: {iv}"
      else missedProjection ".1"
    | some (1, inner) =>
      let (iv, heqInner?) ← liftM (whnfPolWithEq inner)
      if let some (s1, s2, hPair) ← proveVecNatPair? iv then
        let s1E ← getVecNatSum s1
        let s2E ← getVecNatSum s2
        let (xPair, hPair') ← match heqInner? with
          | none => pure (iv, hPair)
          | some heq =>
            let pfEq := mkApp6 (mkConst ``VecNatPolPair2Le.of_eq) inner iv s1E s2E heq hPair
            pure (inner, (← emitVNPairProof inner s1 s2 pfEq).2.2)
        let pfOut := match tv.consumeMData with
          | .proj ``Prod 1 _ => mkApp4 (mkConst ``VecNatPolPair2Le.p2_proj) xPair s1E s2E hPair'
          | _ => .proj ``VecNatPolPair2Le 1 hPair'
        pure (s2, pfOut)
      else if iv.getAppFn.isConstOf ``QL.Pol.self && iv.getAppNumArgs == 1 then
        match ← liftM (evalSmallClosedNat? iv.getAppArgs[0]!) with
        | some k => pure (vnSelf2Summary k, mkApp (mkConst ``VecNatPolLe.of_self_snd) iv.getAppArgs[0]!)
        | none => throwError "proveVecNatPol: non-closed Pol.self index: {iv}"
      else
        match matchProdProj? iv with
        | some (0, inner2) =>
          let (iv2, heqInner2?) ← liftM (whnfPolWithEq inner2)
          if let some (s1, s2, hPair) ← proveVecNatPair? iv2 then
            let s1E ← getVecNatSum s1
            let s2E ← getVecNatSum s2
            let (xPair, hPair') ← match heqInner2? with
              | none => pure (iv2, hPair)
              | some heq =>
                let pfEq := mkApp6 (mkConst ``VecNatPolPair2Le.of_eq) inner2 iv2 s1E s2E heq hPair
                pure (inner2, (← emitVNPairProof inner2 s1 s2 pfEq).2.2)
            let isRawProj12 := match tv.consumeMData, iv.consumeMData with
              | .proj ``Prod 1 _, .proj ``Prod 0 _ => true
              | _, _ => false
            let pfBase :=
              if isRawProj12 then
                mkApp4 (mkConst ``VecNatPolPair2Le.p12_proj) xPair s1E s2E hPair'
              else
                .proj ``VecNatPolPair2Le 0 hPair'
            let pfOut := match heqInner?, tv.consumeMData with
              | some heqOuter, .proj ``Prod 1 _ =>
                mkApp5 (mkConst ``VecNatPolLe.of_proj2_eq) inner iv s1E heqOuter pfBase
              | _, _ => pfBase
            pure (s1, pfOut)
          else missedProjection ".1.2"
        | _ => missedProjection ".2"
    | some (_, _) => throwError "proveVecNatPol: unexpected Prod projection index: {tv}"
    | none =>
      if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.add.xdata && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (s2, h2) ← proveVecNatPol args[1]!
        pure (vnAddCap s1 s2,
          mkApp6 (mkConst ``VecNatPolLe.of_pbd_add) args[0]! args[1]! (← getVecNatSum s1) (← getVecNatSum s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.max.xdata && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (s2, h2) ← proveVecNatPol args[1]!
        pure (vnMaxCap s1 s2,
          mkApp6 (mkConst ``VecNatPolLe.of_pbd_max) args[0]! args[1]! (← getVecNatSum s1) (← getVecNatSum s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.min.xdata && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (s2, h2) ← proveVecNatPol args[1]!
        pure (VecNatSummary.max s1 s2,
          mkApp6 (mkConst ``VecNatPolLe.of_pbd_min) args[0]! args[1]! (← getVecNatSum s1) (← getVecNatSum s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.mul.xdata && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (s2, h2) ← proveVecNatPol args[1]!
        pure (vnPbdMulCap s1 s2,
          mkApp6 (mkConst ``VecNatPolLe.of_pbd_mul) args[0]! args[1]! (← getVecNatSum s1) (← getVecNatSum s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.succ_mul.xdata && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (s2, h2) ← proveVecNatPol args[1]!
        pure (vnMulCap s1 s2,
          mkApp6 (mkConst ``VecNatPolLe.of_pbd_succ_mul) args[0]! args[1]! (← getVecNatSum s1) (← getVecNatSum s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.along.xdata && args.size == 2 then
        let (sP, hP) ← proveVecNatPol args[0]!
        let (es, hσ) ← proveVecNatSubst args[1]! sP.width
        let hw := mkNatLeProof sP.width es.length
        pure (vnSubstCap sP es,
          mkApp7 (mkConst ``VecNatPolLe.of_pbd_along) args[0]! args[1]! (← getVecNatSum sP) (← getVecNatList es) hP hσ hw)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.le.xdata && args.size == 2 then
        let (sP, hP) ← proveVecNatPol args[0]!
        let (es, hσ) ← proveVecNatSubst (.proj ``Prod 1 args[1]!) sP.width
        let hw := mkNatLeProof sP.width es.length
        pure (vnSubstCap sP es,
          mkApp7 (mkConst ``VecNatPolLe.of_pbd_le) args[0]! args[1]! (← getVecNatSum sP) (← getVecNatList es) hP hσ hw)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_bounds.xdata && args.size == 2 then
        let (sP, hP) ← proveVecNatPol args[0]!
        let (es, hσ) ← proveVecNatSubst args[1]! sP.width
        let hw := mkNatLeProof sP.width es.length
        pure (vnSubstCap sP es,
          mkApp7 (mkConst ``VecNatPolLe.of_pbd_of_bounds) args[0]! args[1]! (← getVecNatSum sP) (← getVecNatList es) hP hσ hw)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.older.xdata && args.size == 1 then
        let (s1, h1) ← proveVecNatPol args[0]!
        pure (vnShiftCap s1, mkApp3 (mkConst ``VecNatPolLe.of_pbd_older) args[0]! (← getVecNatSum s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.succ_pow.xdata && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (nk, hk) ← proveVecNatBound args[1]!
        pure (vnPowerCap s1 nk,
          mkApp6 (mkConst ``VecNatPolLe.of_pbd_succ_pow) args[0]! (← getVecNatSum s1) args[1]! (mkNatLit nk) h1 hk)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.lg.xdata && args.size == 1 then
        let (s1, h1) ← proveVecNatPol args[0]!
        pure (vnLgCap s1, mkApp3 (mkConst ``VecNatPolLe.of_pbd_lg) args[0]! (← getVecNatSum s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.const.xdata && args.size == 1 then
        let (nc, hc) ← proveVecNatBound args[0]!
        let kc := (Nat.add nc 1).size
        let b := Nat.add kc 4
        pure (⟨b, 0, [], [], 0, 1⟩,
          mkApp7 (mkConst ``VecNatPolLe.of_pbd_const_to) args[0]! (mkNatLit nc) (mkNatLit kc) (mkNatLit b)
            hc boolTrueRefl boolTrueRefl)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.two_pow.xdata && args.size == 1 then
        let (nk, hk) ← proveVecNatBound args[0]!
        pure (⟨nk, 0, [], [], 0, 1⟩,
          mkApp3 (mkConst ``VecNatPolLe.of_pbd_two_pow) args[0]! (mkNatLit nk) hk)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.sz.xdata && args.size == 0 then
        pure (vnSzSummary, mkConst ``VecNatPolLe.of_pbd_sz)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.part.xdata && args.size == 1 then
        match ← liftM (evalSmallClosedNat? args[0]!) with
        | some j => pure (vnSelf1Summary j, mkApp (mkConst ``VecNatPolLe.of_pbd_part) args[0]!)
        | none => throwError "proveVecNatPol: non-closed PBd.part index: {tv}"
      else if (fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_over.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_ext.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_ext_fun.xdata) && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (s2, h2) ← proveVecNatPol args[1]!
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_over.xdata then ``VecNatPolLe.of_pbd_of_over
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_ext.xdata then ``VecNatPolLe.of_pbd_of_ext
          else ``VecNatPolLe.of_pbd_of_ext_fun
        pure (vnPbdOfOverCap s1 s2,
          mkApp6 (mkConst lem) args[0]! args[1]! (← getVecNatSum s1) (← getVecNatSum s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.sum_mem.xdata && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (s2, h2) ← proveVecNatPol args[1]!
        pure (vnPbdSumMemCap s1 s2,
          mkApp6 (mkConst ``VecNatPolLe.of_pbd_sum_mem) args[0]! args[1]! (← getVecNatSum s1) (← getVecNatSum s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.pol_val.xdata && args.size == 4 then
        let (s0, h0) ← proveVecNatPol args[0]!
        let (s1, h1) ← proveVecNatPol args[1]!
        let (s2, h2) ← proveVecNatPol args[2]!
        let (s3, h3) ← proveVecNatPol args[3]!
        pure (vnPbdPolValCap s0 s1 s2 s3,
          mkAppN (mkConst ``VecNatPolLe.of_pbd_pol_val)
            #[args[0]!, args[1]!, args[2]!, args[3]!,
              (← getVecNatSum s0), (← getVecNatSum s1), (← getVecNatSum s2), (← getVecNatSum s3),
              h0, h1, h2, h3])
      else if (fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_fiber.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.via.xdata) && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (s2, h2) ← proveVecNatPol args[1]!
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_fiber.xdata then ``VecNatPolLe.of_pbd_of_fiber
          else ``VecNatPolLe.of_pbd_via
        pure (vnSubstCap s1 (List.replicate s1.width (s2, s2)),
          mkApp6 (mkConst lem) args[0]! args[1]! (← getVecNatSum s1) (← getVecNatSum s2) h1 h2)
      else if (fn.isConstOf `QL.Named.Library.Poly.QL.PBd.cases.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.cond.xdata) && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (s2, h2) ← proveVecNatPol args[1]!
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.cases.xdata then ``VecNatPolLe.of_pbd_cases
          else ``VecNatPolLe.of_pbd_cond
        pure (vnMaxCap s1 s2,
          mkApp6 (mkConst lem) args[0]! args[1]! (← getVecNatSum s1) (← getVecNatSum s2) h1 h2)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.better.xdata && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (s2, h2) ← proveVecNatPol args[1]!
        pure (VecNatSummary.max s1 s2,
          mkApp6 (mkConst ``VecNatPolLe.of_pbd_better) args[0]! args[1]! (← getVecNatSum s1) (← getVecNatSum s2) h1 h2)
      else if (fn.isConstOf `QL.Named.Library.Poly.QL.PBd.give.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.weaken.xdata ||
               fn.isConstOf `QL.Named.Library.Poly.QL.PBd.allow.xdata) && args.size == 1 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.give.xdata then ``VecNatPolLe.of_pbd_give
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.weaken.xdata then ``VecNatPolLe.of_pbd_weaken
          else ``VecNatPolLe.of_pbd_allow
        pure (vnShiftCap s1, mkApp3 (mkConst lem) args[0]! (← getVecNatSum s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.clog_two.xdata && args.size == 1 then
        let (s1, h1) ← proveVecNatPol args[0]!
        pure (vnLgCap s1, mkApp3 (mkConst ``VecNatPolLe.of_pbd_clog_two) args[0]! (← getVecNatSum s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.leafCount_un.xdata && args.size == 1 then
        let (s1, h1) ← proveVecNatPol args[0]!
        pure (vnAddCap s1 vnConst1,
          mkApp3 (mkConst ``VecNatPolLe.of_pbd_leafCount_un) args[0]! (← getVecNatSum s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.bitSize.xdata && args.size == 1 then
        let (s1, h1) ← proveVecNatPol args[0]!
        pure (vnPbdMulCap vnConst2 s1,
          mkApp3 (mkConst ``VecNatPolLe.of_pbd_bitSize) args[0]! (← getVecNatSum s1) h1)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.pow.xdata && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (nk, hk) ← proveVecNatBound args[1]!
        pure (vnMaxCap (vnPowerCap s1 nk) ⟨1, 0, [], [], 0, 1⟩,
          mkApp6 (mkConst ``VecNatPolLe.of_pbd_pow) args[0]! (← getVecNatSum s1) args[1]! (mkNatLit nk) h1 hk)
      else if fn.isConstOf `QL.Named.Library.Texts.QL.PBd.monomial.xdata && args.size == 3 then
        let (sd, hd) ← proveVecNatPol args[0]!
        let (nk, hk) ← proveVecNatBound args[1]!
        let (nd1, hd1) ← proveVecNatBound args[2]!
        pure (vnPBdMonomialCap sd nk nd1,
          mkAppN (mkConst ``VecNatPolLe.of_pbd_monomial)
            #[args[0]!, (← getVecNatSum sd), args[1]!, args[2]!, mkNatLit nk, mkNatLit nd1, hd, hk, hd1])
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.newest.xdata && args.size == 0 then
        pure (vnSelf1Summary 0, mkConst ``VecNatPolLe.of_pbd_newest)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.var.xdata && args.size == 0 then
        pure (vnSelf1Summary 0, mkConst ``VecNatPolLe.of_pbd_var)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.allowed.xdata && args.size == 0 then
        pure (vnSelf1Summary 0, mkConst ``VecNatPolLe.of_pbd_allowed)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.one_of_two.xdata && args.size == 0 then
        pure (vnSelf1Summary 0, mkConst ``VecNatPolLe.of_pbd_one_of_two)
      else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.two_of_two.xdata && args.size == 0 then
        pure (vnShiftCap vnSzSummary, mkConst ``VecNatPolLe.of_pbd_two_of_two)
      else if args.size == 1 && (
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.div.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.fin_val.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.min_left.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.min_right.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_le.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_lt.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_pull.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_sub.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.pull.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.sub.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.val.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.weakenSub.xdata) then
        let (s1, h1) ← proveVecNatPol args[0]!
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.div.xdata then ``VecNatPolLe.of_pbd_id_div
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.fin_val.xdata then ``VecNatPolLe.of_pbd_id_fin_val
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.min_left.xdata then ``VecNatPolLe.of_pbd_id_min_left
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.min_right.xdata then ``VecNatPolLe.of_pbd_id_min_right
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_le.xdata then ``VecNatPolLe.of_pbd_id_of_le
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_lt.xdata then ``VecNatPolLe.of_pbd_id_of_lt
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_pull.xdata then ``VecNatPolLe.of_pbd_id_of_pull
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.of_sub.xdata then ``VecNatPolLe.of_pbd_id_of_sub
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.pull.xdata then ``VecNatPolLe.of_pbd_id_pull
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.sub.xdata then ``VecNatPolLe.of_pbd_id_sub
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.val.xdata then ``VecNatPolLe.of_pbd_id_val
          else ``VecNatPolLe.of_pbd_id_weakenSub
        pure (s1, mkApp3 (mkConst lem) args[0]! (← getVecNatSum s1) h1)
      else if args.size == 1 && (
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.size.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.length.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.card_fin.xdata ||
        fn.isConstOf `QL.Named.Library.Poly.QL.PBd.cells.xdata) then
        let (s1, h1) ← proveVecNatPol (.proj ``Prod 1 args[0]!)
        let lem :=
          if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.size.xdata then ``VecNatPolLe.of_pbd_size
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.length.xdata then ``VecNatPolLe.of_pbd_length
          else if fn.isConstOf `QL.Named.Library.Poly.QL.PBd.card_fin.xdata then ``VecNatPolLe.of_pbd_card_fin
          else ``VecNatPolLe.of_pbd_cells
        pure (s1, mkApp3 (mkConst lem) args[0]! (← getVecNatSum s1) h1)
      else if fn.isConstOf ``QL.Pol.add && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (s2, h2) ← proveVecNatPol args[1]!
        pure (vnAddCap s1 s2,
          mkApp6 (mkConst ``VecNatPolLe.of_add) args[0]! args[1]! (← getVecNatSum s1) (← getVecNatSum s2) h1 h2)
      else if fn.isConstOf ``QL.Pol.max && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (s2, h2) ← proveVecNatPol args[1]!
        pure (vnMaxCap s1 s2,
          mkApp6 (mkConst ``VecNatPolLe.of_max) args[0]! args[1]! (← getVecNatSum s1) (← getVecNatSum s2) h1 h2)
      else if fn.isConstOf ``QL.Pol.mul && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (s2, h2) ← proveVecNatPol args[1]!
        pure (vnMulCap s1 s2,
          mkApp6 (mkConst ``VecNatPolLe.of_mul) args[0]! args[1]! (← getVecNatSum s1) (← getVecNatSum s2) h1 h2)
      else if fn.isConstOf ``QL.Pol.min && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (s2, h2) ← proveVecNatPol args[1]!
        pure (VecNatSummary.max s1 s2,
          mkApp6 (mkConst ``VecNatPolLe.of_min) args[0]! args[1]! (← getVecNatSum s1) (← getVecNatSum s2) h1 h2)
      else if fn.isConstOf ``QL.Pol.shift && args.size == 1 then
        let (s1, h1) ← proveVecNatPol args[0]!
        pure (vnShiftCap s1, mkApp3 (mkConst ``VecNatPolLe.of_shift) args[0]! (← getVecNatSum s1) h1)
      else if fn.isConstOf ``QL.Pol.lg && args.size == 1 then
        let (s1, h1) ← proveVecNatPol args[0]!
        pure (vnLgCap s1, mkApp3 (mkConst ``VecNatPolLe.of_lg) args[0]! (← getVecNatSum s1) h1)
      else if fn.isConstOf ``QL.Pol.sumHead && args.size == 1 then
        let (s1, h1) ← proveVecNatPol args[0]!
        pure (vnSumHeadCap s1, mkApp3 (mkConst ``VecNatPolLe.of_sumHead) args[0]! (← getVecNatSum s1) h1)
      else if fn.isConstOf ``QL.Pol.side && args.size == 2 then
        let sideFn := args[0]!
        let (s1, h1) ← proveVecNatPol args[1]!
        if sideFn.isConstOf ``QL.Tier.low then
          pure (vnSideCap s1, mkApp3 (mkConst ``VecNatPolLe.of_side_low) args[1]! (← getVecNatSum s1) h1)
        else if sideFn.isConstOf ``QL.Tier.high then
          pure (vnSideCap s1, mkApp3 (mkConst ``VecNatPolLe.of_side_high) args[1]! (← getVecNatSum s1) h1)
        else throwError "proveVecNatPol: unexpected Pol.side fn: {sideFn}"
      else if fn.isConstOf ``QL.Pol.pow && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let (nk, hk) ← proveVecNatBound args[1]!
        pure (vnPowerCap s1 nk,
          mkApp6 (mkConst ``VecNatPolLe.of_pow) args[0]! (← getVecNatSum s1) args[1]! (mkNatLit nk) h1 hk)
      else if fn.isConstOf ``QL.Pol.power && args.size == 2 then
        let (s1, h1) ← proveVecNatPol args[0]!
        let degExpr := mkApp (mkConst ``QL.Power.deg) args[1]!
        let (nd0, hd0) ← proveVecNatBound degExpr
        pure (vnPowerCap s1 nd0,
          mkApp6 (mkConst ``VecNatPolLe.of_power) args[0]! (← getVecNatSum s1) args[1]! (mkNatLit nd0) h1 hd0)
      else if fn.isConstOf ``QL.Pol.subst && args.size == 2 then
        let (sP, hP) ← proveVecNatPol args[0]!
        let (es, hσ) ← proveVecNatSubst args[1]! sP.width
        let hw := mkNatLeProof sP.width es.length
        pure (vnSubstCap sP es,
          mkApp7 (mkConst ``VecNatPolLe.of_subst) args[0]! args[1]! (← getVecNatSum sP) (← getVecNatList es) hP hσ hw)
      else if fn.isConstOf ``ite && args.size == 5 then
        let (s1, h1) ← proveVecNatPol args[3]!
        let (s2, h2) ← proveVecNatPol args[4]!
        pure (VecNatSummary.max s1 s2,
          mkAppN (mkConst ``VecNatPolLe.of_ite)
            #[args[1]!, args[2]!, args[3]!, args[4]!, (← getVecNatSum s1), (← getVecNatSum s2), h1, h2])
      else if fn.isConstOf ``QL.Pol.one && args.size == 2 then
        let cExpr := args[0]!
        let aExpr := args[1]!
        let aV ← liftM (whnfPol aExpr)
        if aV.getAppFn.isConstOf ``List.nil then
          let cv ← liftM (whnfPol cExpr)
          if cv.getAppFn.isConstOf ``OfNat.ofNat && natLit? cv == some 1 then
            pure (vnOneUnit, mkConst ``VecNatPolLe.of_one_1_nil)
          else if cv.getAppFn.isConstOf ``QL.Factor.above && cv.getAppNumArgs == 2 then
            let (nn, hN) ← proveVecNatBound cv.getAppArgs[0]!
            let (ne, hE) ← proveVecNatBound cv.getAppArgs[1]!
            let kn := nn.size
            let b := Nat.add (Nat.add kn ne) 4
            let sOut : VecNatSummary := ⟨b, 0, [], [], 0, 1⟩
            pure (sOut, mkAppN (mkConst ``VecNatPolLe.of_one_above_to)
              #[cv.getAppArgs[0]!, cv.getAppArgs[1]!, mkNatLit nn, mkNatLit kn, mkNatLit ne, mkNatLit b, hN, hE, boolTrueRefl, boolTrueRefl])
          else if cv.getAppFn.isConstOf ``QL.Factor.mk && cv.getAppNumArgs == 2 &&
                  natLit? (← liftM (PolEvalMeta.expandSynth 128 (← whnfPol cv.getAppArgs[0]!))) == some 0 then
            let (ne, hE) ← proveVecNatBound cv.getAppArgs[1]!
            pure (⟨ne, 0, [], [], 0, 1⟩,
              mkApp3 (mkConst ``VecNatPolLe.of_one_mk0) cv.getAppArgs[1]! (mkNatLit ne) hE)
          else
            let (b, hlead, hbits) ← proveVecNatFactorBound cExpr
            let hm := mkApp (mkConst ``Nat.le_refl) (mkNatLit 0)
            pure (⟨b, 0, [], [], 0, 1⟩,
              mkAppN (mkConst ``VecNatPolLe.of_one_vec_general)
                #[cExpr, aExpr, mkNatLit b, mkNatLit 0, mkNatLit 0,
                  mkListNatExpr [], mkListNatExpr [], hlead, hbits, hm, boolTrueRefl])
        else
          let (b, hlead, hbits) ← proveVecNatFactorBound cExpr
          match ← liftM (parseClosedMonomialList? aV) with
          | some ms =>
            let sOut := vecNatSummaryOfMonos b ms
            let hmProp := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat)
              (mkApp2 (mkConst ``List.length [0]) (mkConst ``QL.Monomial) aExpr) (mkNatLit sOut.count)
            let hmDec := mkApp2 (mkConst ``Nat.decLe)
              (mkApp2 (mkConst ``List.length [0]) (mkConst ``QL.Monomial) aExpr) (mkNatLit sOut.count)
            let hm := mkApp3 (mkConst ``of_decide_eq_true) hmProp hmDec boolTrueRefl
            pure (sOut,
              mkAppN (mkConst ``VecNatPolLe.of_one_vec_general)
                #[cExpr, aExpr, mkNatLit b, mkNatLit sOut.width, mkNatLit sOut.count,
                  mkListNatExpr sOut.degs, mkListNatExpr sOut.tails, hlead, hbits, hm, boolTrueRefl])
          | none =>
            throwError "proveVecNatPol: non-closed monomial list in Pol.one: {aV}"
      else throwError "proveVecNatPol: unhandled Pol expression: {tv}"
  let resTv ← emitVNPolProof tv s pf
  wrapPol resTv

end

/-! ## 4. Exported Tactics -/

open Elab Tactic in
elab "prove_smallJ_nat_pow_exact" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let some (lhs, rhs) := matchLe? gType
      | throwError "prove_smallJ_nat_pow_exact: goal is not an inequality: {gType}"
    let rhsC := rhs.consumeMData
    let eTarget? :=
      if rhsC.getAppFn.isConstOf ``Nat.pow && rhsC.getAppNumArgs == 2 then natLit? rhsC.getAppArgs[1]!
      else if rhsC.getAppFn.isConstOf ``HPow.hPow && rhsC.getAppNumArgs == 6 then natLit? rhsC.getAppArgs[5]!
      else none
    let some eTarget := eTarget?
      | throwError "prove_smallJ_nat_pow_exact: RHS is not `2 ^ E`: {rhs}"
    let t0 ← IO.monoMsNow
    let (nVal, eSize, nEntries, nPol, _nSubst, nPair, entries, pf) ← do
      let vecRef ← IO.mkRef ({} : VecNatState)
      let ((nVal, pf), stP) ← ((proveVecNatBound lhs).run vecRef).run { extraStopPol := fastExtraStop }
      let stV ← vecRef.get
      let nEntries := stP.entries.size
      let nPol := stV.vPolNodes
      let nSubst := stV.vSubstNodes
      let nPair := stV.vPairCache.size
      let entries := stP.entries
      vecRef.set {}
      let t1 ← IO.monoMsNow
      let eSize := nVal.size
      traceLog s!"[nat_pow_exact] walk done in {t1 - t0} ms: N.size={eSize}, entries={nEntries}, vPol={nPol}, vSubst={nSubst}, vPair={nPair}"
      if eSize > eTarget then
        throwError "prove_smallJ_nat_pow_exact: computed N.size = {eSize} > target {eTarget}"
      let pfPow := mkApp5 (mkConst ``nat_le_two_pow_of_le) lhs (mkNatLit nVal) (mkNatLit eTarget) pf boolTrueRefl
      pure (nVal, eSize, nEntries, nPol, nSubst, nPair, entries, pfPow)
    let (fullPf, liveCnt, emitCnt, chunks) ← do
      let t1 ← IO.monoMsNow
      let res ← wrapVecBindingsChunked entries pf (sliceStep := 25000)
      let t2 ← IO.monoMsNow
      traceLog s!"[nat_pow_exact] wrapVecBindingsChunked done in {t2 - t1} ms: chunks={res.2.2.2}, live={res.2.1}, emitted={res.2.2.1}"
      pure res
    logInfo m!"prove_smallJ_nat_pow_exact: computed N.size = {eSize} (target {eTarget}, N_bits={nVal.size}), entries={nEntries}, chunks={chunks}, live={liveCnt}, emitted={emitCnt}, vPol={nPol}, vPair={nPair}"
    let auxName ← Lean.mkAuxDeclName (kind := `_smallJ_vn_nat)
    Lean.addDecl (Declaration.thmDecl {
      name := auxName
      levelParams := []
      type := gType
      value := fullPf
    })
    goal.assign (mkConst auxName)

open Elab Tactic in
elab "prove_smallJ_nat_pow_pair_exact" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let .app (.app (.const ``And _) g1) g2 := gType.consumeMData
      | throwError "prove_smallJ_nat_pow_pair_exact: expected `a ≤ 2 ^ E1 ∧ b ≤ 2 ^ E2`, got {gType}"
    let some (lhs1, rhs1) := matchLe? g1 | throwError "prove_smallJ_nat_pow_pair_exact: bad g1"
    let some (lhs2, rhs2) := matchLe? g2 | throwError "prove_smallJ_nat_pow_pair_exact: bad g2"
    let getExp (rhs : Expr) : Option Nat :=
      let rhsC := rhs.consumeMData
      if rhsC.getAppFn.isConstOf ``Nat.pow && rhsC.getAppNumArgs == 2 then natLit? rhsC.getAppArgs[1]!
      else if rhsC.getAppFn.isConstOf ``HPow.hPow && rhsC.getAppNumArgs == 6 then natLit? rhsC.getAppArgs[5]!
      else none
    let some eT1 := getExp rhs1 | throwError "prove_smallJ_nat_pow_pair_exact: rhs1 not 2^E: {rhs1}"
    let some eT2 := getExp rhs2 | throwError "prove_smallJ_nat_pow_pair_exact: rhs2 not 2^E: {rhs2}"
    let t0 ← IO.monoMsNow
    let (e1, e2, nEntries, nPol, nSubst, nPair, nSums, nLists, entries, pairPf) ← do
      let vecRef ← IO.mkRef ({} : VecNatState)
      let (((n1, pf1), (n2, pf2)), stP) ← ((do
        let r1 ← proveVecNatBound lhs1
        let r2 ← proveVecNatBound lhs2
        return (r1, r2)).run vecRef).run { extraStopPol := fastExtraStop }
      let stV ← vecRef.get
      let nEntries := stP.entries.size
      let nPol := stV.vPolNodes
      let nSubst := stV.vSubstNodes
      let nPair := stV.vPairCache.size
      let nSums := stV.vSumCache.size
      let nLists := stV.vListCache.size
      let entries := stP.entries
      vecRef.set {}
      let t1 ← IO.monoMsNow
      let e1 := n1.size
      let e2 := n2.size
      traceLog s!"[nat_pow_pair_exact] walk done in {t1 - t0} ms: (N1.size, N2.size)=({e1}, {e2}), entries={nEntries}, vPol={nPol}, vSubst={nSubst}, vPair={nPair}, vSums={nSums}, vLists={nLists}"
      if e1 > eT1 then
        throwError "prove_smallJ_nat_pow_pair_exact: computed (N1.size, N2.size) = ({e1}, {e2}), N1.size > target {eT1}"
      if e2 > eT2 then
        throwError "prove_smallJ_nat_pow_pair_exact: computed (N1.size, N2.size) = ({e1}, {e2}), N2.size > target {eT2}"
      let pf1' := mkApp5 (mkConst ``nat_le_two_pow_of_le) lhs1 (mkNatLit n1) (mkNatLit eT1) pf1 boolTrueRefl
      let pf2' := mkApp5 (mkConst ``nat_le_two_pow_of_le) lhs2 (mkNatLit n2) (mkNatLit eT2) pf2 boolTrueRefl
      let pairPf := mkApp4 (mkConst ``And.intro) g1 g2 pf1' pf2'
      pure (e1, e2, nEntries, nPol, nSubst, nPair, nSums, nLists, entries, pairPf)
    let (fullPf, liveCnt, emitCnt, chunks) ← do
      let t1 ← IO.monoMsNow
      let res ← wrapVecBindingsChunked entries pairPf (sliceStep := 25000)
      let t2 ← IO.monoMsNow
      traceLog s!"[nat_pow_pair_exact] wrapVecBindingsChunked done in {t2 - t1} ms: chunks={res.2.2.2}, finalLive={res.2.1}, finalEmit={res.2.2.1}"
      pure res
    let t3 ← IO.monoMsNow
    let auxName ← Lean.mkAuxDeclName (kind := `_smallJ_vn_pair)
    Lean.addDecl (Declaration.thmDecl {
      name := auxName
      levelParams := []
      type := gType
      value := fullPf
    })
    let t4 ← IO.monoMsNow
    traceLog s!"[nat_pow_pair_exact] final Lean.addDecl ({auxName}) KERNEL OK in {t4 - t3} ms!"
    logInfo m!"prove_smallJ_nat_pow_pair_exact: computed (N1.size, N2.size) = ({e1}, {e2}) (targets ({eT1}, {eT2})), entries={nEntries}, chunks={chunks}, finalLive={liveCnt}, finalEmit={emitCnt}, vPol={nPol}, vSubst={nSubst}, vPair={nPair}, vSums={nSums}, vLists={nLists}"
    goal.assign (mkConst auxName)

/-! ## Compositional Pre-Seeding & Multi-Goal `VecNatPolLe` Tactics -/

private partial def toProdProj (e : Expr) : Expr :=
  match e.consumeMData with
  | .app (.app (.app (.const ``Prod.fst _) _) _) x => .proj ``Prod 0 (toProdProj x)
  | .app (.app (.app (.const ``Prod.snd _) _) _) x => .proj ``Prod 1 (toProdProj x)
  | .proj sn i x => .proj sn i (toProdProj x)
  | e' => e'

private partial def evalNatExpr? (e : Expr) : MetaM (Option Nat) := do
  let e := e.consumeMData
  if let some n := natLit? e then return some n
  let e' ← whnf e
  return natLit? e'

private partial def evalListNatExpr? (e : Expr) : MetaM (Option (List Nat)) := do
  let e ← whnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``List.nil then return some []
  if fn.isConstOf ``List.cons && args.size == 3 then
    let some h ← evalNatExpr? args[1]! | return none
    let some t ← evalListNatExpr? args[2]! | return none
    return some (h :: t)
  return none

private def evalVecNatSummaryExpr? (e : Expr) : MetaM (Option VecNatSummary) := do
  let e ← whnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``VecNatSummary.mk && args.size == 6 then
    let some bVal ← evalNatExpr? args[0]!     | return none
    let some wVal ← evalNatExpr? args[1]!     | return none
    let some dVal ← evalListNatExpr? args[2]! | return none
    let some tVal ← evalListNatExpr? args[3]! | return none
    let some cVal ← evalNatExpr? args[4]!     | return none
    let some rVal ← evalNatExpr? args[5]!     | return none
    return some { bits := bVal, width := wVal, degs := dVal, tails := tVal, count := cVal, tiers := rVal }
  return none

private partial def preseedFromProof (ty pf : Expr) : VecNatM Nat := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``And 2 then
    let a := ty.getAppArgs[0]!
    let b := ty.getAppArgs[1]!
    let pfL := mkApp3 (mkConst ``And.left) a b pf
    let pfR := mkApp3 (mkConst ``And.right) a b pf
    let n1 ← preseedFromProof a pfL
    let n2 ← preseedFromProof b pfR
    return n1 + n2
  if ty.isAppOfArity ``VecNatPolLe 2 then
    let pExpr := ty.getAppArgs[0]!
    let sExpr := ty.getAppArgs[1]!
    let some sVal ← evalVecNatSummaryExpr? sExpr
      | throwError "preseedFromProof: could not evaluate VecNatSummary literal: {sExpr}"
    let tv ← liftM (whnfPol pExpr true)
    let pProj := toProdProj pExpr
    let tvProj := toProdProj tv
    (← read).modify fun st =>
      let m := st.vPolCache
      let m := m.insert pExpr (sVal, pf)
      let m := m.insert pProj (sVal, pf)
      let m := m.insert tv (sVal, pf)
      let m := m.insert tvProj (sVal, pf)
      { st with vPolCache := m }
    return 1
  throwError "preseedFromProof: expected VecNatPolLe or And thereof, got {ty}"

private def preseedThmNames (thmNames : Array Name) : VecNatM Nat := do
  let mut total := 0
  for nm in thmNames do
    let info ← getConstInfo nm
    total := total + (← preseedFromProof info.type (mkConst nm))
  return total

private partial def proveVecNatPolConjGoal (gType : Expr) : VecNatM Expr := do
  let gType := gType.consumeMData
  if gType.isAppOfArity ``And 2 then
    let g1 := gType.getAppArgs[0]!
    let g2 := gType.getAppArgs[1]!
    let pf1 ← proveVecNatPolConjGoal g1
    let pf2 ← proveVecNatPolConjGoal g2
    return mkApp4 (mkConst ``And.intro) g1 g2 pf1 pf2
  if gType.isAppOfArity ``VecNatPolLe 2 then
    let pExpr := gType.getAppArgs[0]!
    let targetSExpr := gType.getAppArgs[1]!
    let some targetS ← evalVecNatSummaryExpr? targetSExpr
      | throwError "prove_vecnat_pol_conj: target VecNatSummary not a closed literal: {targetSExpr}"
    let (sComp, pfComp) ← proveVecNatPol pExpr
    if !sComp.ble targetS then
      throwError "prove_vecnat_pol_conj: computed summary {repr sComp} is not ≤ target {repr targetS}"
    if sComp == targetS then
      return pfComp
    else
      let sCompE ← getVecNatSum sComp
      return mkApp5 (mkConst ``VecNatPolLe.mono_ble) pExpr sCompE targetSExpr pfComp boolTrueRefl
  throwError "prove_vecnat_pol_conj: expected VecNatPolLe or And thereof, got {gType}"

open Elab Tactic in
elab "prove_vecnat_pol_conj" "[" stops:ident,* "]" "[" seeds:ident,* "]" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let mut extraStops : Array Name := #[]
    for idStx in stops.getElems do
      let nm ← resolveGlobalConstNoOverload idStx
      extraStops := extraStops.push nm
    let stopFn : Name → Bool := fun n => fastExtraStop n || extraStops.contains n
    let mut seedNames : Array Name := #[]
    for idStx in seeds.getElems do
      let nm ← resolveGlobalConstNoOverload idStx
      seedNames := seedNames.push nm
    let t0 ← IO.monoMsNow
    let (nSeeds, nEntries, nPol, nSubst, nPair, nSums, nLists, entries, conjPf) ← do
      let vecRef ← IO.mkRef ({} : VecNatState)
      let ((nSeeds, conjPf), stP) ← ((do
        let nSeeds ← preseedThmNames seedNames
        let pf ← proveVecNatPolConjGoal gType
        return (nSeeds, pf)).run vecRef).run { extraStopPol := stopFn }
      let stV ← vecRef.get
      let nEntries := stP.entries.size
      let nPol := stV.vPolNodes
      let nSubst := stV.vSubstNodes
      let nPair := stV.vPairCache.size
      let nSums := stV.vSumCache.size
      let nLists := stV.vListCache.size
      let entries := stP.entries
      vecRef.set {}
      let t1 ← IO.monoMsNow
      traceLog s!"[vecnat_pol_conj] walk done in {t1 - t0} ms: seeds={nSeeds}, entries={nEntries}, vPol={nPol}, vSubst={nSubst}, vPair={nPair}, vSums={nSums}, vLists={nLists}"
      pure (nSeeds, nEntries, nPol, nSubst, nPair, nSums, nLists, entries, conjPf)
    let (fullPf, liveCnt, emitCnt, chunks) ← do
      let t1 ← IO.monoMsNow
      let res ← wrapVecBindingsChunked entries conjPf (sliceStep := 25000)
      let t2 ← IO.monoMsNow
      traceLog s!"[vecnat_pol_conj] wrapVecBindingsChunked done in {t2 - t1} ms: chunks={res.2.2.2}, finalLive={res.2.1}, finalEmit={res.2.2.1}"
      pure res
    let t3 ← IO.monoMsNow
    let auxName ← Lean.mkAuxDeclName (kind := `_smallJ_vn_conj)
    Lean.addDecl (Declaration.thmDecl {
      name := auxName
      levelParams := []
      type := gType
      value := fullPf
    })
    let t4 ← IO.monoMsNow
    traceLog s!"[vecnat_pol_conj] final Lean.addDecl ({auxName}) KERNEL OK in {t4 - t3} ms!"
    logInfo m!"prove_vecnat_pol_conj: OK! seeds={nSeeds}, entries={nEntries}, chunks={chunks}, finalLive={liveCnt}, finalEmit={emitCnt}, vPol={nPol}, vSubst={nSubst}, vPair={nPair}, vSums={nSums}, vLists={nLists}"
    goal.assign (mkConst auxName)

open Elab Tactic in
elab "prove_smallJ_nat_pow_pair_comp" "[" stops:ident,* "]" "[" seeds:ident,* "]" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let .app (.app (.const ``And _) g1) g2 := gType.consumeMData
      | throwError "prove_smallJ_nat_pow_pair_comp: expected `a ≤ 2 ^ E1 ∧ b ≤ 2 ^ E2`, got {gType}"
    let some (lhs1, rhs1) := matchLe? g1 | throwError "prove_smallJ_nat_pow_pair_comp: bad g1"
    let some (lhs2, rhs2) := matchLe? g2 | throwError "prove_smallJ_nat_pow_pair_comp: bad g2"
    let getExp (rhs : Expr) : Option Nat :=
      let rhsC := rhs.consumeMData
      if rhsC.getAppFn.isConstOf ``Nat.pow && rhsC.getAppNumArgs == 2 then natLit? rhsC.getAppArgs[1]!
      else if rhsC.getAppFn.isConstOf ``HPow.hPow && rhsC.getAppNumArgs == 6 then natLit? rhsC.getAppArgs[5]!
      else none
    let some eT1 := getExp rhs1 | throwError "prove_smallJ_nat_pow_pair_comp: rhs1 not 2^E: {rhs1}"
    let some eT2 := getExp rhs2 | throwError "prove_smallJ_nat_pow_pair_comp: rhs2 not 2^E: {rhs2}"
    let mut extraStops : Array Name := #[]
    for idStx in stops.getElems do
      let nm ← resolveGlobalConstNoOverload idStx
      extraStops := extraStops.push nm
    let stopFn : Name → Bool := fun n => fastExtraStop n || extraStops.contains n
    let mut seedNames : Array Name := #[]
    for idStx in seeds.getElems do
      let nm ← resolveGlobalConstNoOverload idStx
      seedNames := seedNames.push nm
    let t0 ← IO.monoMsNow
    let (nSeeds, e1, e2, nEntries, nPol, nSubst, nPair, nSums, nLists, entries, pairPf) ← do
      let vecRef ← IO.mkRef ({} : VecNatState)
      let ((nSeeds, (n1, pf1), (n2, pf2)), stP) ← ((do
        let nSeeds ← preseedThmNames seedNames
        let r1 ← proveVecNatBound lhs1
        let r2 ← proveVecNatBound lhs2
        return (nSeeds, r1, r2)).run vecRef).run { extraStopPol := stopFn }
      let stV ← vecRef.get
      let nEntries := stP.entries.size
      let nPol := stV.vPolNodes
      let nSubst := stV.vSubstNodes
      let nPair := stV.vPairCache.size
      let nSums := stV.vSumCache.size
      let nLists := stV.vListCache.size
      let entries := stP.entries
      vecRef.set {}
      let t1 ← IO.monoMsNow
      let e1 := n1.size
      let e2 := n2.size
      traceLog s!"[nat_pow_pair_comp] walk done in {t1 - t0} ms: seeds={nSeeds}, (N1.size, N2.size)=({e1}, {e2}), entries={nEntries}, vPol={nPol}, vSubst={nSubst}, vPair={nPair}, vSums={nSums}, vLists={nLists}"
      if e1 > eT1 then
        throwError "prove_smallJ_nat_pow_pair_comp: computed (N1.size, N2.size) = ({e1}, {e2}), N1.size > target {eT1}"
      if e2 > eT2 then
        throwError "prove_smallJ_nat_pow_pair_comp: computed (N1.size, N2.size) = ({e1}, {e2}), N2.size > target {eT2}"
      let pf1' := mkApp5 (mkConst ``nat_le_two_pow_of_le) lhs1 (mkNatLit n1) (mkNatLit eT1) pf1 boolTrueRefl
      let pf2' := mkApp5 (mkConst ``nat_le_two_pow_of_le) lhs2 (mkNatLit n2) (mkNatLit eT2) pf2 boolTrueRefl
      let pairPf := mkApp4 (mkConst ``And.intro) g1 g2 pf1' pf2'
      pure (nSeeds, e1, e2, nEntries, nPol, nSubst, nPair, nSums, nLists, entries, pairPf)
    let (fullPf, liveCnt, emitCnt, chunks) ← do
      let t1 ← IO.monoMsNow
      let res ← wrapVecBindingsChunked entries pairPf (sliceStep := 25000)
      let t2 ← IO.monoMsNow
      traceLog s!"[nat_pow_pair_comp] wrapVecBindingsChunked done in {t2 - t1} ms: chunks={res.2.2.2}, finalLive={res.2.1}, finalEmit={res.2.2.1}"
      pure res
    let t3 ← IO.monoMsNow
    let auxName ← Lean.mkAuxDeclName (kind := `_smallJ_vn_pair_comp)
    Lean.addDecl (Declaration.thmDecl {
      name := auxName
      levelParams := []
      type := gType
      value := fullPf
    })
    let t4 ← IO.monoMsNow
    traceLog s!"[nat_pow_pair_comp] final Lean.addDecl ({auxName}) KERNEL OK in {t4 - t3} ms!"
    logInfo m!"prove_smallJ_nat_pow_pair_comp: computed (N1.size, N2.size) = ({e1}, {e2}) (targets ({eT1}, {eT2})), seeds={nSeeds}, entries={nEntries}, chunks={chunks}, finalLive={liveCnt}, finalEmit={emitCnt}, vPol={nPol}, vSubst={nSubst}, vPair={nPair}, vSums={nSums}, vLists={nLists}"
    goal.assign (mkConst auxName)

open Elab Command in
/-- Certify a list of polynomial projections together. The theorem records the
computed summaries so consumers can seed their evaluator with this single result. -/
elab "certify_vecnat_fields " thm:ident "[" fields:term,+ "]"
    "[" stops:ident,* "]" "[" seeds:ident,* "]" "through" percent:num : command => liftTermElabM do
  let name := (← getCurrNamespace) ++ thm.getId
  let ps ← fields.getElems.mapM fun field => do
    let p ← Term.elabTermEnsuringType field (mkConst ``QL.Pol)
    Term.synthesizeSyntheticMVarsNoPostponing
    let p ← instantiateMVars p
    if p.hasMVar || p.hasFVar then
      throwErrorAt field "a closed polynomial is required"
    pure p
  let stops ← stops.getElems.mapM resolveGlobalConstNoOverload
  let seeds ← seeds.getElems.mapM resolveGlobalConstNoOverload
  let stopFn := fun n => fastExtraStop n || stops.contains n
  let (ty, pf, entries) ← do
    let ref ← IO.mkRef ({} : VecNatState)
    let (parts, st) ← ((do
      let _ ← preseedThmNames seeds
      ps.mapM fun p => do
        let (s, pf) ← proveVecNatPol p
        return (mkVecNatPolLeType p s, pf)).run ref).run { extraStopPol := stopFn }
    ref.set {}
    let mut (ty, pf) := parts.back!
    for (left, h) in parts.pop.reverse do
      pf := mkApp4 (mkConst ``And.intro) left ty h pf
      ty := mkApp2 (mkConst ``And) left ty
    pure (ty, pf, st.entries)
  if ty.hasMVar || pf.hasMVar then throwError "unresolved metavariable in field certificate"
  for entry in entries do
    if entry.type.hasMVar || entry.val.hasMVar then
      throwError "unresolved metavariable in {entry.name}"
  match ← checkVecSlices entries pf 25000 name percent.getNat with
  | .saved n total => logInfo m!"{name}: saved {n}/{total} cuts"
  | .complete cert _ _ chunks =>
    Lean.addDecl (.thmDecl { name, levelParams := [], type := ty, value := cert })
    logInfo m!"{name}: checked {ps.size} fields; {chunks} new chunks"

end VecNatRunnerMeta

end QL.MLKEMn256
