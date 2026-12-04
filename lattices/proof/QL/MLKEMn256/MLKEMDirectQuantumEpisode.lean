/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectApproxExpand

/-!
# Runtime Classical-Bit-Loaded Episodic Quantum Circuit (`compileLoadedPlacedEpisode`, Piece A)

Extends `compilePlacedEpisode` (`MLKEMDirectPlacedBridge.lean`) and
`val_compileApproxExpandedEpisode_sub_le` (`MLKEMDirectApproxExpand.lean`) to a **single,
input-independent `Crypto.Lang.Stmt`** that takes classical input bits `inp : Fin m_in → Crypto.Word`
at runtime (e.g., parsed bits of an ML-KEM public key `(A_mat, t_vec)`), loads them into qubits
`0 .. m_in - 1` via classical-conditioned Pauli-`X` gates (`Stmt.ifZ`), executes any `P01` circuit
`l : List (Placed q Crypto.Gate)` on all `q` qubits, measures all `q` qubits into `out`, and frees
all `q` qubits (`0` persistent qubits).

## Main Results
- `bitsOfWordsMask q m_in inp : BitVec q`: computational basis bitstring loaded from `inp`.
- `loadBitsPrefix q m_in hm`: `Crypto.Lang.Stmt` loading `inp` into qubits `0 .. m_in - 1`.
- `compileLoadedPlacedEpisode q m_in hq hm l`: complete runtime-loaded episodic quantum `Stmt`.
- `val_compileLoadedPlacedEpisode`: exact Born-rule semantics on `circuitOperator l *ᵥ Ket.basis (bitsOfWordsMask q m_in inp)`.
- `val_compileLoadedApproxEpisode_sub_le`: approximate Solovay-Kitaev Born-rule error `≤ 2 * l.length * δ`
  for any `P01` gate-set circuit `l : List (Placed q 𝒢.Gate)`.
- `compileLoadedPlacedEpisode_ancillas`, `compileLoadedPlacedEpisode_stack`: exact qubit/stack bounds.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Quantum QL Matrix
open scoped Classical

/-! ## 1. Runtime Classical-Bit Loading into Qubits `0 .. m_in - 1` -/

/-- Computational basis state `|b⟩ : Ket q` for `b : BitVec q`. -/
@[expose] def basisKet {q : ℕ} (b : BitVec q) : Ket q :=
  Pi.single b 1

@[simp] theorem ketNorm_basisKet {q : ℕ} (b : BitVec q) : ketNorm (basisKet b) = 1 := by
  have hsq : ketNorm (basisKet b) ^ 2 = 1 := by
    rw [ketNorm_sq, Finset.sum_eq_single b]
    · simp [basisKet]
    · intro x _ hx; simp [basisKet, Pi.single_eq_of_ne hx]
    · intro h; exact absurd (Finset.mem_univ b) h
  nlinarith [ketNorm_nonneg (basisKet b)]

/-- Construct a `BitVec q` from a bit predicate `f : Fin q → Bool`. -/
@[expose] def mkBitVec {q : ℕ} (f : Fin q → Bool) : BitVec q :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem getLsbD_mkBitVec {q : ℕ} (f : Fin q → Bool) (i : ℕ) :
    (mkBitVec f).getLsbD i = if h : i < q then f ⟨i, h⟩ else false := by
  simp only [mkBitVec, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  by_cases h : i < q
  · simp [h]
  · simp [h]

/-- Bitvector of length `q` whose bit `i < m_in` is `decide (inp ⟨i, _⟩ ≠ 0)` and whose bit `i ≥ m_in`
is `false`. -/
@[expose] def bitsOfWordsMask (q m_in : ℕ) (inp : Fin m_in → Crypto.Word) : BitVec q :=
  mkBitVec fun i : Fin q =>
    if h : i.val < m_in then decide (inp ⟨i.val, h⟩ ≠ (0 : Crypto.Word)) else false

/-- Prefix bitvector with only bits `j < cutoff` loaded from `inp`. -/
@[expose] def bitsOfWordsPrefix (q m_in : ℕ) (inp : Fin m_in → Crypto.Word) (cutoff : ℕ) : BitVec q :=
  mkBitVec fun i : Fin q =>
    if h : i.val < cutoff ∧ i.val < m_in then decide (inp ⟨i.val, h.2⟩ ≠ (0 : Crypto.Word)) else false

@[simp] theorem bitsOfWordsPrefix_zero (q m_in : ℕ) (inp : Fin m_in → Crypto.Word) :
    bitsOfWordsPrefix q m_in inp 0 = 0#q := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [bitsOfWordsPrefix, getLsbD_mkBitVec]

@[simp] theorem bitsOfWordsPrefix_self (q m_in : ℕ) (inp : Fin m_in → Crypto.Word) :
    bitsOfWordsPrefix q m_in inp m_in = bitsOfWordsMask q m_in inp := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [bitsOfWordsPrefix, bitsOfWordsMask, getLsbD_mkBitVec]

/-- Applying Pauli `X` on wire `i < q` flips bit `i` of `basisKet b`. -/
theorem gateX_mulVec_basisKet {q : ℕ} (i : Fin q) (b : BitVec q) :
    onWires Crypto.Gate.x.mat (fun _ : Fin 1 => i.val) q *ᵥ basisKet b =
      basisKet (b ^^^ (1#q <<< i.val)) := by
  have hvalid : (∀ _ : Fin 1, i.val < q) ∧ Function.Injective (fun _ : Fin 1 => i.val) :=
    ⟨fun _ => i.isLt, fun a b _ => Subsingleton.elim a b⟩
  ext x
  simp only [Matrix.mulVec, dotProduct, basisKet, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold onWires onQubits
  rw [dif_pos hvalid]
  dsimp only
  have hxor_bit : ∀ k : ℕ, k < q →
      (b ^^^ (1#q <<< i.val)).getLsbD k =
        if k = i.val then !b.getLsbD k else b.getLsbD k := by
    intro k hk
    have hq0 : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, hk, decide_true,
      Bool.true_and]
    by_cases hki : k = i.val
    · subst hki; simp [Nat.sub_self, hq0]
    · by_cases hle : i.val ≤ k
      · have hne : k - i.val ≠ 0 := by omega
        simp [hki, hle, hne]
      · have hlt : k < i.val := by omega
        simp [hki, hlt]
  simp only [Matrix.of_apply]
  have hagree : AgreeOff (fun _ : Fin 1 => i) x b ↔ ∀ k : Fin q, k.val ≠ i.val → x.getLsbD k.val = b.getLsbD k.val := by
    unfold AgreeOff
    constructor
    · intro h k hk; exact h k (fun _ heq => hk (congrArg Fin.val heq).symm)
    · intro h k hk; exact h k (fun heq => hk ⟨0, Nat.zero_lt_one⟩ (Fin.ext heq.symm))
  by_cases hsame : ∀ k : Fin q, k.val ≠ i.val → x.getLsbD k.val = b.getLsbD k.val
  · rw [if_pos (hagree.2 hsame)]
    have hgate : Crypto.Gate.x.mat (pick (fun _ : Fin 1 => i) x)
        (pick (fun _ : Fin 1 => i) b) =
        if x.getLsbD i.val = !b.getLsbD i.val then 1 else 0 := by
      have hp1 : ∀ (v : BitVec q),
          pick (fun _ : Fin 1 => i) v = if v.getLsbD i.val then 1#1 else 0#1 := by
        intro v
        have hbv1 : ∀ u w : BitVec 1, u.getLsbD 0 = w.getLsbD 0 → u = w := by decide
        apply hbv1
        have hpk : (pick (fun _ : Fin 1 => i) v).getLsbD 0 = v.getLsbD i.val := by
          rw [BitVec.getLsbD_eq_getElem i.isLt]
          have h0 : ∀ f : Fin 1 → Bool, (BitVec.ofFnLE f).getLsbD 0 = f ⟨0, Nat.zero_lt_one⟩ := by
            intro f
            cases hf : f ⟨0, Nat.zero_lt_one⟩
            · have : f = fun _ => false := funext fun j => by rw [Subsingleton.elim j ⟨0, Nat.zero_lt_one⟩, hf]
              rw [this]; decide
            · have : f = fun _ => true := funext fun j => by rw [Subsingleton.elim j ⟨0, Nat.zero_lt_one⟩, hf]
              rw [this]; decide
          exact h0 (fun _ => v[i.val]'(i.isLt))
        rw [hpk]
        cases hv : v.getLsbD i.val <;> rfl
      rw [hp1 x, hp1 b]
      cases hx : x.getLsbD i.val <;> cases hb : b.getLsbD i.val <;>
        simp [Crypto.Gate.mat, classicalU]
    rw [hgate]
    by_cases hxi : x.getLsbD i.val = !b.getLsbD i.val
    · have hxeq : x = b ^^^ (1#q <<< i.val) := by
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        rw [hxor_bit k hk]
        by_cases hki : k = i.val
        · subst hki; simp only [↓reduceIte]; exact hxi
        · simp only [hki, ↓reduceIte]; exact hsame ⟨k, hk⟩ hki
      simp [hxi, hxeq]
    · have hxne : x ≠ b ^^^ (1#q <<< i.val) := by
        intro heq; apply hxi
        have h := congrArg (fun v : BitVec q => v.getLsbD i.val) heq
        rw [hxor_bit i.val i.isLt] at h
        simpa using h
      rw [if_neg hxi, if_neg hxne]
  · rw [if_neg (mt hagree.1 hsame)]
    have hxne : x ≠ b ^^^ (1#q <<< i.val) := by
      intro heq; apply hsame; intro k hk
      have h := congrArg (fun v : BitVec q => v.getLsbD k.val) heq
      rw [hxor_bit k.val k.isLt] at h
      simpa [hk] using h
    rw [if_neg hxne]

/-- Classical-conditioned bit-loading `Crypto.Lang.Stmt`: for `j = m_in - k, ..., m_in - 1`,
if `inp[j] ≠ 0`, applies Pauli `X` to qubit `j`. -/
@[expose] def loadBitsFrom (q m_in : ℕ) (hm : m_in ≤ q) :
    ∀ k : ℕ, k ≤ m_in →
      Stmt Arity.empty.withCoin.qsig [.data (.vec m_in .one)] [.data (.vec q .one)] [.vec q .one, .vec 0 .one]
  | 0, _ => .skip
  | k + 1, hk =>
    let idx : Fin m_in := ⟨m_in - (k + 1), by omega⟩
    let qidx : Fin q := ⟨m_in - (k + 1), by omega⟩
    let cond : Cond [.data (.vec m_in .one)] [.data (.vec q .one)] :=
      .zero (.get (.r (Lang.Place.sub (.var .z) (.elem (.lit idx.val idx.isLt) .one))))
    (Stmt.ite cond .skip (Stmt.gate .x (fun _ => qWire qidx) (fun _ _ a b _ => Subsingleton.elim a b))).seq
      (loadBitsFrom q m_in hm k (by omega))

/-- Load all `m_in` classical words `inp : Fin m_in → Crypto.Word` into qubits `0 .. m_in - 1`. -/
@[expose] def loadBitsPrefix (q m_in : ℕ) (hm : m_in ≤ q) :
    Stmt Arity.empty.withCoin.qsig [.data (.vec m_in .one)] [.data (.vec q .one)] [.vec q .one, .vec 0 .one] :=
  loadBitsFrom q m_in hm m_in le_rfl

/-- Exact state-evolution theorem for `loadBitsFrom`:
starting from `basisKet (bitsOfWordsPrefix q m_in inp (m_in - k))`, `loadBitsFrom q m_in hm k hk`
deterministically leaves classical memory `w` unchanged and maps the quantum state to
`basisKet (bitsOfWordsMask q m_in inp)`. -/
theorem val_loadBitsFrom (q m_in : ℕ) (hm : m_in ≤ q)
    (inp : Fin m_in → Crypto.Word) (w : Fin q → Crypto.Word)
    (cont : Ctx.Val [.data (.vec q .one)] → Transcript Arity.empty → Comp world ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m_in) (cs : Transcript Arity.empty),
      Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) q
        ((loadBitsFrom q m_in hm k hk).den (inp, ()) (w, ())) cs).bind fun res =>
          cont res.1 res.2)
        (basisKet (bitsOfWordsPrefix q m_in inp (m_in - k))) =
      Comp.val (cont (w, ()) cs) (basisKet (bitsOfWordsMask q m_in inp))
  | 0, hk, cs => by
    simp only [loadBitsFrom, Stmt.den_skip, Comp.simulate, ITree.done_bind, Nat.sub_zero,
      bitsOfWordsPrefix_self]
  | k + 1, hk, cs => by
    let idx : Fin m_in := ⟨m_in - (k + 1), by omega⟩
    let qidx : Fin q := ⟨m_in - (k + 1), by omega⟩
    let cond : Cond [.data (.vec m_in .one)] [.data (.vec q .one)] :=
      .zero (.get (.r (Lang.Place.sub (.var .z) (.elem (.lit idx.val idx.isLt) .one))))
    have hsc : ((Stmt.ite cond .skip
        (Stmt.gate (Θ := Arity.empty.withCoin.qsig) (R := [.data (.vec m_in .one)])
          (W := [.data (.vec q .one)]) (Q := [.vec q .one, .vec 0 .one]) .x (fun _ => qWire qidx)
          (fun _ _ a b _ => Subsingleton.elim a b))).den
        (inp, ()) (w, ())).Scoped q := by
      have hq' : Crypto.Lang.numQubits ([.vec q .one, .vec 0 .one] : List Crypto.Lang.Shape) = q := by
        simp [Crypto.Lang.numQubits]
      simpa only [hq'] using (Stmt.ite cond .skip
        (Stmt.gate (Θ := Arity.empty.withCoin.qsig) (R := [.data (.vec m_in .one)])
          (W := [.data (.vec q .one)]) (Q := [.vec q .one, .vec 0 .one]) .x (fun _ => qWire qidx)
          (fun _ _ a b _ => Subsingleton.elim a b))).isScoped
        (inp, ()) (w, ())
    simp only [loadBitsFrom, Stmt.den_seq]
    rw [Comp.simulate_bind hsc, ITree.bind_assoc]
    have hcond : Cond.eval (R := [.data (.vec m_in .one)]) (W := [.data (.vec q .one)])
        (inp, ()) (w, ()) cond = decide (inp idx = (0 : Crypto.Word)) := by
      rfl
    simp only [Stmt.den_ite, hcond]
    by_cases h0 : inp idx = (0 : Crypto.Word)
    · simp only [h0, decide_true, ↓reduceIte, Stmt.den_skip, Comp.simulate, ITree.done_bind]
      have hpref : bitsOfWordsPrefix q m_in inp (m_in - (k + 1)) =
          bitsOfWordsPrefix q m_in inp (m_in - k) := by
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp only [bitsOfWordsPrefix, getLsbD_mkBitVec, hj, ↓reduceDIte]
        by_cases hj_eq : j = m_in - (k + 1)
        · subst hj_eq
          have hlt2 : m_in - (k + 1) < m_in - k := by omega
          have hlt3 : m_in - (k + 1) < m_in := by omega
          simp [hlt2, hlt3, h0, idx]
        · have hiff : (j < m_in - (k + 1) ∧ j < m_in) ↔ (j < m_in - k ∧ j < m_in) := by omega
          by_cases hc : j < m_in - (k + 1) ∧ j < m_in
          · have hc2 : j < m_in - k ∧ j < m_in := hiff.1 hc
            simp [hc, hc2]
          · have hc2 : ¬(j < m_in - k ∧ j < m_in) := mt hiff.2 hc
            simp [hc, hc2]
      rw [hpref]
      exact val_loadBitsFrom q m_in hm inp w cont k (by omega) cs
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Stmt.den, Comp.simulate,
        ITree.bind, Comp.val, qWire_first, Oracle.withCoin, Nat.add_zero]
      rw [gateX_mulVec_basisKet]
      have hpref : bitsOfWordsPrefix q m_in inp (m_in - (k + 1)) ^^^ (1#q <<< qidx.val) =
          bitsOfWordsPrefix q m_in inp (m_in - k) := by
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        have hq0 : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, hj,
          decide_true, Bool.true_and, bitsOfWordsPrefix, getLsbD_mkBitVec, ↓reduceDIte]
        by_cases hj_eq : j = m_in - (k + 1)
        · subst hj_eq
          have hlt2 : m_in - (k + 1) < m_in - k := by omega
          have hlt3 : m_in - (k + 1) < m_in := by omega
          have hsub0 : m_in - (k + 1) - qidx.val = 0 := by dsimp [qidx]; omega
          have hnlt : ¬(m_in - (k + 1) < qidx.val) := by dsimp [qidx]; omega
          have hidx_eq : (⟨m_in - (k + 1), hlt3⟩ : Fin m_in) = idx := rfl
          simp [hnlt, hsub0, hq0, hlt2, hlt3, hidx_eq]
          exact h0
        · have hnot : (!decide (j < qidx.val) && (decide (0 < q) && decide (j - qidx.val = 0))) = false := by
            by_cases hlt : j < qidx.val
            · simp [hlt]
            · have hne : j - qidx.val ≠ 0 := by
                have hqv : qidx.val = m_in - (k + 1) := rfl
                omega
              simp [hlt, hne]
          rw [hnot, Bool.xor_false]
          have hiff : (j < m_in - (k + 1) ∧ j < m_in) ↔ (j < m_in - k ∧ j < m_in) := by omega
          by_cases hc : j < m_in - (k + 1) ∧ j < m_in
          · have hc2 : j < m_in - k ∧ j < m_in := hiff.1 hc
            simp [hc, hc2]
          · have hc2 : ¬(j < m_in - k ∧ j < m_in) := mt hiff.2 hc
            simp [hc, hc2]
      rw [hpref]
      exact val_loadBitsFrom q m_in hm inp w cont k (by omega) cs

/-! ## 2. Complete Runtime-Loaded Episodic Quantum Circuit (`compileLoadedPlacedEpisode`) -/

/-- **Complete Runtime Classical-Bit-Loaded Episodic Quantum Circuit (`0` Persistent Qubits)**:
Allocates `q` fresh qubits in `|0...0⟩`, loads classical input `inp : Fin m_in → Crypto.Word`
into qubits `0 .. m_in - 1`, executes `l : List (Placed q Crypto.Gate)` 1-to-1 via `Stmt.gate`,
measures all `q` qubits into `out : Fin q → Crypto.Word`, and frees all `q` qubits! -/
@[expose] def compileLoadedPlacedEpisode (q m_in : ℕ) (hq : 0 < q) (hm : m_in ≤ q)
    (l : List (Placed q Crypto.Gate)) :
    Stmt Arity.empty.withCoin.qsig [.data (.vec m_in .one)] [.data (.vec q .one)] [.vec 0 .one] :=
  .fresh (.vec q .one) (.lit (Shape.vec q .one).size) (by simpa [Shape.size] using hq) (by simp)
    ((loadBitsPrefix q m_in hm).seq ((compileGates (ofPlacedList l)).seq (measureAll q)))

/-- **Exact Born-Rule Theorem for `compileLoadedPlacedEpisode`**:
Given runtime classical input `inp : Fin m_in → Crypto.Word`, outputs `x : BitVec q` with exact
Born-rule probability `‖(circuitOperator l *ᵥ basisKet (bitsOfWordsMask q m_in inp)) x‖ ^ 2`! -/
theorem val_compileLoadedPlacedEpisode (q m_in : ℕ) (hq : 0 < q) (hm : m_in ≤ q)
    (l : List (Placed q Crypto.Gate)) (inp : Fin m_in → Crypto.Word) (w : Fin q → Crypto.Word)
    (f : (Fin q → Crypto.Word) → ℝ) :
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((compileLoadedPlacedEpisode q m_in hq hm l).den (inp, ()) (w, ())) []).map fun res => f res.1.1)
      (Ket.zero 0) =
    ∑ x : BitVec q, ‖(circuitOperator l *ᵥ basisKet (bitsOfWordsMask q m_in inp)) x‖ ^ 2 *
      f (fun i => bitW (x.getLsbD i.val)) := by
  have hsc_load : ((loadBitsPrefix q m_in hm).den (inp, ()) (w, ())).Scoped q := by
    have hq' : Crypto.Lang.numQubits ([.vec q .one, .vec 0 .one] : List Crypto.Lang.Shape) = q := by
      simp [Crypto.Lang.numQubits]
    simpa only [hq'] using (loadBitsPrefix q m_in hm).isScoped (inp, ()) (w, ())
  have hsc_gates : ((compileGates (R := [.data (.vec m_in .one)]) (W := [.data (.vec q .one)])
      (ofPlacedList l)).den (inp, ()) (w, ())).Scoped q := by
    have hq' : Crypto.Lang.numQubits ([.vec q .one, .vec 0 .one] : List Crypto.Lang.Shape) = q := by
      simp [Crypto.Lang.numQubits]
    simpa only [hq'] using (compileGates (R := [.data (.vec m_in .one)]) (W := [.data (.vec q .one)])
      (ofPlacedList l)).isScoped (inp, ()) (w, ())
  have hsz : (Shape.vec q .one).size = q := by simp
  have h0sz : (Shape.vec 0 .one).size = 0 := by simp
  have halloc : (Comp.alloc (Θ := Arity.empty.withCoin.qsig) q) =
      ITree.ask (S := Arity.empty.withCoin.qsig.effects) Eff.alloc q .done := by
    simp [Comp.alloc, hq.ne']
  have hex : Comp.exchange 0 q = id := by
    funext i; simp only [Comp.exchange, id]; split_ifs <;> omega
  simp only [compileLoadedPlacedEpisode, Stmt.den_fresh, Comp.withFresh, Comp.withQubits, hsz,
    Crypto.Lang.numQubits, h0sz, Nat.add_zero, hex, Comp.rename_id, Stmt.den_seq]
  rw [halloc]
  simp only [ITree.bind, Comp.simulate, ITree.map, Comp.val, Nat.zero_add]
  have h0' : extendK 0 q *ᵥ Ket.zero 0 = Ket.zero (0 + q) := by
    ext x
    simp only [extendK, Ket.zero, funMatrix, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (0#0 : BitVec 0)]
    · have hglue : glue (0#0) (0#q) = 0#(0 + q) := by ext i hi; simp [glue]
      simp [hglue, Pi.single_apply]
    · intro u _ hu; exact absurd (Subsingleton.elim u 0#0) hu
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0']
  have hval_eq : ∀ {n m : ℕ} (_ : n = m) (t : Comp world ℝ),
      Comp.val t (Ket.zero n) = Comp.val t (Ket.zero m) := by
    rintro n _ rfl _; rfl
  rw [hval_eq (Nat.zero_add q)]
  have hmf : ∀ w' : Ctx.Val [.data (.vec q .one)],
      (Comp.free (Θ := Arity.empty.withCoin.qsig) q).bind (fun _ => .done w') =
      (Comp.free (Θ := Arity.empty.withCoin.qsig) q).map (fun _ => w') := fun w' => by
    simp [Comp.free, hq.ne', ITree.map]
  simp_rw [hmf]
  have hket0 : Ket.zero q = basisKet (bitsOfWordsPrefix q m_in inp (m_in - m_in)) := by
    rw [Nat.sub_self, bitsOfWordsPrefix_zero]; rfl
  rw [hket0, ITree.bind_assoc, Comp.simulate_bind hsc_load, ITree.map_bind]
  dsimp only [loadBitsPrefix]
  rw [val_loadBitsFrom q m_in hm inp w (fun w1 cs1 =>
    ITree.map (fun res => f res.1.1)
      (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) q
        ((((compileGates (R := [.data (.vec m_in .one)]) (W := [.data (.vec q .one)]) (ofPlacedList l)).seq
          (measureAll (R := [.data (.vec m_in .one)]) q)).den (inp, ()) w1).bind fun a => (Comp.free q).map fun _ => a) cs1))
    m_in le_rfl []]
  simp only [Stmt.den_seq]
  rw [ITree.bind_assoc, Comp.simulate_bind hsc_gates, ITree.map_bind]
  refine (val_compileGates (R := [.data (.vec m_in .one)]) (W := [.data (.vec q .one)])
    (ofPlacedList l) (inp, ()) (w, ())
    (fun a => ITree.map (fun res => f res.1.1)
      (Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) q
        (((measureAll (R := [.data (.vec m_in .one)]) q).den (inp, ()) a.1).bind fun a =>
          (Comp.free q).map fun _ => a) a.2)) [] _).trans ?_
  rw [unitaryOfGates_ofPlacedList]
  have hmeas := val_measureFrom_free (R := [.data (.vec m_in .one)]) q (inp, ()) f q le_rfl w
    (circuitOperator l *ᵥ basisKet (bitsOfWordsMask q m_in inp))
  have hw0 : ∀ x : BitVec q, writeBitsFrom 0 w x = fun i => bitW (x.getLsbD i.val) :=
    fun x => funext fun i => by simp [writeBitsFrom]
  simp only [Nat.sub_self, hw0] at hmeas
  exact hmeas

/-- **Approximate Solovay-Kitaev Born-Rule Theorem for Runtime-Loaded `compileLoadedPlacedEpisode`**:
Compiling any `P01` gate-set circuit `l : List (Placed q 𝒢.Gate)` with a `δ`-approximate
Clifford+T dictionary `word` preserves every `[0, 1]`-bounded observable on the runtime-loaded
input state `basisKet (bitsOfWordsMask q m_in inp)` to within **`2 * l.length * δ`**! -/
theorem val_compileLoadedApproxEpisode_sub_le {𝒢 : GateSet} (q m_in : ℕ) (hq : 0 < q) (hm : m_in ≤ q)
    (word : ∀ g : 𝒢.Gate, List (Placed (Gates.arity g) Crypto.Gate))
    (φ : 𝒢.Gate → ℂ) (hnorm : ∀ g, ‖φ g‖ = 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (happrox : ∀ (g : 𝒢.Gate) (ψ : Ket (Gates.arity g)),
      ketNorm ((circuitOperator (word g) - φ g • Gates.Matrices.mat g) *ᵥ ψ) ≤ δ * ketNorm ψ)
    (l : List (Placed q 𝒢.Gate)) (inp : Fin m_in → Crypto.Word) (w : Fin q → Crypto.Word)
    (f : (Fin q → Crypto.Word) → ℝ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    |Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((compileLoadedPlacedEpisode q m_in hq hm (expandPlacedList word l)).den (inp, ()) (w, ())) []).map
      fun res => f res.1.1) (Ket.zero 0) -
     ∑ x : BitVec q, ‖(circuitOperator l *ᵥ basisKet (bitsOfWordsMask q m_in inp)) x‖ ^ 2 *
      f (fun i => bitW (x.getLsbD i.val))| ≤
    2 * (l.length : ℝ) * δ := by
  have hval := val_compileLoadedPlacedEpisode q m_in hq hm (expandPlacedList word l) inp w f
  obtain ⟨Φ, hΦ, hket⟩ := ketNorm_expandPlacedList_approx word φ hnorm δ hδ happrox l
  let bket := basisKet (bitsOfWordsMask q m_in inp)
  have h1 : ketNorm (circuitOperator (expandPlacedList word l) *ᵥ bket) = 1 := by
    rw [ketNorm_unitary_mulVec (circuitOp_isUnitary _), ketNorm_basisKet]
  have h2 : ketNorm (circuitOperator l *ᵥ bket) = 1 := by
    rw [ketNorm_unitary_mulVec (circuitOp_isUnitary _), ketNorm_basisKet]
  have hborn := born_sub_le_two_mul_ketNorm
    (circuitOperator (expandPlacedList word l) *ᵥ bket)
    (circuitOperator l *ᵥ bket) Φ hΦ h1 h2
    (fun x => f (fun i => bitW (x.getLsbD i.val)))
    (fun x => hf _)
  have hk0 := hket bket
  rw [ketNorm_basisKet, mul_one, Matrix.sub_mulVec, Matrix.smul_mulVec] at hk0
  calc |Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
          ((compileLoadedPlacedEpisode q m_in hq hm (expandPlacedList word l)).den (inp, ()) (w, ())) []).map
          fun res => f res.1.1) (Ket.zero 0) -
        ∑ x : BitVec q, ‖(circuitOperator l *ᵥ bket) x‖ ^ 2 *
          f (fun i => bitW (x.getLsbD i.val))|
      = |∑ x : BitVec q, ‖(circuitOperator (expandPlacedList word l) *ᵥ bket) x‖ ^ 2 *
          f (fun i => bitW (x.getLsbD i.val)) -
        ∑ x : BitVec q, ‖(circuitOperator l *ᵥ bket) x‖ ^ 2 *
          f (fun i => bitW (x.getLsbD i.val))| := by
        exact congrArg (fun t => |t - ∑ x : BitVec q, ‖(circuitOperator l *ᵥ bket) x‖ ^ 2 *
          f (fun i => bitW (x.getLsbD i.val))|) hval
    _ ≤ 2 * ketNorm (circuitOperator (expandPlacedList word l) *ᵥ bket -
          Φ • (circuitOperator l *ᵥ bket)) := hborn
    _ ≤ 2 * ((l.length : ℝ) * δ) := by linarith
    _ = 2 * (l.length : ℝ) * δ := by ring

/-! ## 3. Exact Ancilla & Stack Resource Bounds for `compileLoadedPlacedEpisode` -/

theorem loadBitsFrom_ancillas (q m_in : ℕ) (hm : m_in ≤ q) :
    ∀ k (hk : k ≤ m_in), (loadBitsFrom q m_in hm k hk).ancillas = 0
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [loadBitsFrom, Stmt.ancillas, loadBitsFrom_ancillas q m_in hm k (by omega), max_self]

theorem loadBitsFrom_stack (q m_in : ℕ) (hm : m_in ≤ q) :
    ∀ k (hk : k ≤ m_in), (loadBitsFrom q m_in hm k hk).stack = 0
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [loadBitsFrom, Stmt.stack, loadBitsFrom_stack q m_in hm k (by omega), max_self]

private theorem measureFrom_ancillas_zero {R : Lang.Ctx} (q : ℕ) :
    ∀ k (hk : k ≤ q), (measureFrom (R := R) q k hk).ancillas = 0
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [measureFrom, Stmt.ancillas, measureFrom_ancillas_zero q k (by omega), max_self]

private theorem measureFrom_stack_zero {R : Lang.Ctx} (q : ℕ) :
    ∀ k (hk : k ≤ q), (measureFrom (R := R) q k hk).stack = 0
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [measureFrom, Stmt.stack, measureFrom_stack_zero q k (by omega), max_self]

private theorem compileGates_ancillas_zero {R W : Lang.Ctx} {q : ℕ} :
    ∀ gs : List (DirectGate q), (compileGates (R := R) (W := W) gs).ancillas = 0
  | [] => rfl
  | _ :: gs => by
    simp only [compileGates, Stmt.ancillas, compileGate, compileGates_ancillas_zero gs, max_self]

private theorem compileGates_stack_zero {R W : Lang.Ctx} {q : ℕ} :
    ∀ gs : List (DirectGate q), (compileGates (R := R) (W := W) gs).stack = 0
  | [] => rfl
  | _ :: gs => by
    simp only [compileGates, Stmt.stack, compileGate, compileGates_stack_zero gs, max_self]

theorem compileLoadedPlacedEpisode_ancillas (q m_in : ℕ) (hq : 0 < q) (hm : m_in ≤ q)
    (l : List (Placed q Crypto.Gate)) :
    (compileLoadedPlacedEpisode q m_in hq hm l).ancillas = q := by
  simp [compileLoadedPlacedEpisode, Stmt.ancillas, loadBitsPrefix, loadBitsFrom_ancillas,
    compileGates_ancillas_zero, measureAll, measureFrom_ancillas_zero]

theorem compileLoadedPlacedEpisode_stack (q m_in : ℕ) (hq : 0 < q) (hm : m_in ≤ q)
    (l : List (Placed q Crypto.Gate)) :
    (compileLoadedPlacedEpisode q m_in hq hm l).stack = 0 := by
  simp only [compileLoadedPlacedEpisode, Stmt.stack, loadBitsPrefix, loadBitsFrom_stack,
    compileGates_stack_zero, measureAll, measureFrom_stack_zero, max_self]

end QL.MLKEMn256
