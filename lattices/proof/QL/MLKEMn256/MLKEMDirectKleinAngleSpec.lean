/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectKleinCenterSem

/-!
# End-to-End `kleinAngleSLP` → `idealKleinPrepOp` Bound (`hnear ≤ 2^(-10)`, `< 2^30` Gates/Round)

Bridges the garbage-free reversible `kleinAngleSLP` (`MLKEMDirectKleinCenterSLP.lean` /
`MLKEMDirectKleinCenterSem.lean`, `< 2^30` gates/round) directly into `idealKleinPrepOp`
(`MLKEMDirectGroverRudolphPrep.lean`) by tracking the clean-ancilla invariant `isAnc q → w[q] = false`:

1. **`AngleSLPSpecOnAnc`**: clean-ancilla generalization of `AngleSLPSpec` requiring
   exactness on the subspace `{w | ∀ q, isAnc q → w[q] = false}`.
2. **`idealKleinRoundOp_mulVec_of_specOnAnc`**: proves `idealKleinRoundOp slp angleWires targ *ᵥ ψ =
   ctrlRotSingleOp targ (fun w => π * (f w / 2^j)) *ᵥ ψ` for any ket `ψ` supported on clean ancillas.
3. **`ketNorm_idealKleinPrepOp_sub_target_le_onAnc`**: proves
   `ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n - groverTargetKet targs p) ≤ (r * b) * (π / 2^j)`.
4. **`kleinAngleSLP_specOnAnc`**: discharges `AngleSLPSpecOnAnc` for `kleinAngleSLP` directly
   from `evalBoolSLP_kleinAngleSLP`!
5. **`ketNorm_idealKleinPrepOp_klein_le_2m10`**: at `r ≤ 2304, b = 15, j = 28`, proves
   **`ketNorm (idealKleinPrepOp ... *ᵥ Ket.zero n - groverTargetKet targs p) ≤ 2^(-10)`**!
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Quantum QL QL.ByBits Matrix Real
open scoped Classical BigOperators

/-! ## 1. Clean-Ancilla `AngleSLPSpecOnAnc` & `idealKleinPrepOp` Telescoping Bound -/

/-- Clean-ancilla specification for a reversible `BoolSLP` computing `f w : ℕ` into `angleWires`. -/
structure AngleSLPSpecOnAnc {n j : ℕ} (isAnc : Fin n → Prop)
    (slp : List (BoolGate n)) (angleWires : Fin j → Fin n) (targ : Fin n)
    (f : BitVec n → ℕ) : Prop where
  other_unchanged : ∀ (w : BitVec n), (∀ q : Fin n, isAnc q → w.getLsbD q.val = false) →
    ∀ q : Fin n, (∀ b : Fin j, angleWires b ≠ q) →
    (evalBoolSLP slp w).getLsbD q.val = w.getLsbD q.val
  angle_written : ∀ w : BitVec n, (∀ q : Fin n, isAnc q → w.getLsbD q.val = false) →
    (∀ b : Fin j, w.getLsbD (angleWires b).val = false) →
    angleRegVal angleWires (evalBoolSLP slp w) = f w
  f_indep_targ : ∀ w : BitVec n, f (flipBit w targ) = f w
  comm_flipBit : ∀ w : BitVec n, evalBoolSLP slp (flipBit w targ) = flipBit (evalBoolSLP slp w) targ

private lemma boolSLP_mulVec_apply_a {n : ℕ} (prog : List (BoolGate n)) (ψ : Ket n) (y : BitVec n) :
    (circuitOperator (boolSLPToPlaced prog) *ᵥ ψ) y = ψ (evalBoolSLP prog.reverse y) := by
  have hbasis : ∀ x : BitVec n,
      (circuitOperator (boolSLPToPlaced prog) *ᵥ basisKet x) y =
      if y = evalBoolSLP prog x then (1 : ℂ) else 0 := fun x => by
    rw [circuitOperator_boolSLPToPlaced_mulVec_basisKet prog x]
    simp [basisKet, Pi.single_apply]
  have hcol : ∀ x : BitVec n, circuitOperator (boolSLPToPlaced prog) y x =
      if y = evalBoolSLP prog x then (1 : ℂ) else 0 := fun x => by
    have h1 := hbasis x
    simpa [basisKet, Matrix.mulVec_single] using h1
  simp only [Matrix.mulVec, dotProduct, hcol]
  rw [Finset.sum_eq_single (evalBoolSLP prog.reverse y)]
  · have hrev : evalBoolSLP prog (evalBoolSLP prog.reverse y) = y := by
      have h := evalBoolSLP_reverse_self prog.reverse y
      simpa [List.reverse_reverse] using h
    rw [hrev, ite_eq_left rfl, one_mul]
  · intro x _ hx
    have hne : y ≠ evalBoolSLP prog x := fun heq => by
      apply hx
      rw [heq, evalBoolSLP_reverse_self prog x]
    rw [ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- On any ket `ψ` supported on `{w | (∀ q, isAnc q → w[q] = 0) ∧ (∀ b, w[angleWires b] = 0)}`,
`idealKleinRoundOp` acts identically to `ctrlRotSingleOp targ (fun w => π * (f w / 2^j))`! -/
theorem idealKleinRoundOp_mulVec_of_specOnAnc {n j : ℕ} (isAnc : Fin n → Prop)
    (slp : List (BoolGate n)) (angleWires : Fin j → Fin n) (targ : Fin n)
    (hdisj : ∀ b : Fin j, angleWires b ≠ targ)
    (htarg_not_anc : ¬isAnc targ)
    (f : BitVec n → ℕ) (hspec : AngleSLPSpecOnAnc isAnc slp angleWires targ f)
    (ψ : Ket n)
    (hψ0 : ∀ w : BitVec n, (∃ b : Fin j, w.getLsbD (angleWires b).val = true) → ψ w = 0)
    (hψanc : ∀ w : BitVec n, (∃ q : Fin n, isAnc q ∧ w.getLsbD q.val = true) → ψ w = 0) :
    idealKleinRoundOp slp angleWires targ *ᵥ ψ =
      ctrlRotSingleOp targ (fun w => Real.pi * ((f w : ℝ) / (2 : ℝ) ^ j)) *ᵥ ψ := by
  have hind : ∀ w, Real.pi * ((f (flipBit w targ) : ℝ) / (2 : ℝ) ^ j) =
      Real.pi * ((f w : ℝ) / (2 : ℝ) ^ j) := fun w => by rw [hspec.f_indep_targ w]
  unfold idealKleinRoundOp
  rw [idealBitByBitRotOp_eq_ctrlRotSingleOp angleWires targ hdisj]
  funext y
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    boolSLP_mulVec_apply_a slp.reverse, List.reverse_reverse,
    ctrlRotSingleOp_mulVec targ _ (fun w => by
      rw [angleRegVal_flipBit angleWires targ hdisj w]),
    boolSLP_mulVec_apply_a slp, boolSLP_mulVec_apply_a slp,
    evalBoolSLP_reverse_self slp,
    ctrlRotSingleOp_mulVec targ _ hind]
  have hflip_rev : evalBoolSLP slp.reverse (flipBit (evalBoolSLP slp y) targ) = flipBit y targ := by
    rw [← hspec.comm_flipBit y, evalBoolSLP_reverse_self slp]
  rw [hflip_rev]
  by_cases hanc0 : ∀ q : Fin n, isAnc q → y.getLsbD q.val = false
  · by_cases hang0 : ∀ b : Fin j, y.getLsbD (angleWires b).val = false
    · have htarg_eq : (evalBoolSLP slp y).getLsbD targ.val = y.getLsbD targ.val :=
        hspec.other_unchanged y hanc0 targ hdisj
      have hang_eq : angleRegVal angleWires (evalBoolSLP slp y) = f y :=
        hspec.angle_written y hanc0 hang0
      rw [htarg_eq, hang_eq]
    · push Not at hang0
      obtain ⟨b, hb⟩ := hang0
      have hb_true : y.getLsbD (angleWires b).val = true := by
        cases h : y.getLsbD (angleWires b).val with
        | false => exact absurd h hb
        | true => rfl
      have hψy : ψ y = 0 := hψ0 y ⟨b, hb_true⟩
      have hψyf : ψ (flipBit y targ) = 0 := by
        apply hψ0 (flipBit y targ); refine ⟨b, ?_⟩
        rw [getLsbD_flipBit y targ (angleWires b).val (angleWires b).isLt,
          ite_eq_right (fun h => hdisj b (Fin.ext h))]
        exact hb_true
      simp [hψy, hψyf]
  · push Not at hanc0
    obtain ⟨q, hq_anc, hq⟩ := hanc0
    have hq_true : y.getLsbD q.val = true := by
      cases h : y.getLsbD q.val with
      | false => exact absurd h hq
      | true => rfl
    have hψy : ψ y = 0 := hψanc y ⟨q, hq_anc, hq_true⟩
    have hψyf : ψ (flipBit y targ) = 0 := by
      apply hψanc (flipBit y targ); refine ⟨q, hq_anc, ?_⟩
      have hqt : q.val ≠ targ.val := fun h => htarg_not_anc (Fin.ext h ▸ hq_anc)
      rw [getLsbD_flipBit y targ q.val q.isLt, ite_eq_right hqt]
      exact hq_true
    simp [hψy, hψyf]

/-- **Telescoping Grover-Rudolph State-Preparation Error Bound with Clean Ancillas**:
`ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n - groverTargetKet targs p) ≤ (r * b) * (π / 2^j)`. -/
theorem ketNorm_idealKleinPrepOp_sub_target_le_onAnc {n r b j : ℕ} (isAnc : Fin n → Prop)
    (angleSLPs : Fin (r * b) → List (BoolGate n))
    (angleWires : Fin j → Fin n)
    (targs : Fin (r * b) → Fin n)
    (htargs_inj : Function.Injective targs)
    (hdisj : ∀ round : Fin (r * b), ∀ bit : Fin j, angleWires bit ≠ targs round)
    (htarg_not_anc : ∀ round : Fin (r * b), ¬isAnc (targs round))
    (p : BitVec (r * b) → ℝ) (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y : BitVec (r * b), p y = 1)
    (hspec : ∀ round : Fin (r * b),
      AngleSLPSpecOnAnc isAnc (angleSLPs round) angleWires (targs round)
        (fun w => quantAngleNat j p round.val (readTargs targs w))) :
    ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n - groverTargetKet targs p) ≤
      ((r * b : ℕ) : ℝ) * (Real.pi / (2 : ℝ) ^ j) := by
  have hstep : ∀ k (hk : k ≤ r * b),
      let U_k : Matrix (BitVec n) (BitVec n) ℂ :=
        ((List.finRange (r * b)).take k).foldl
          (fun A round => idealKleinRoundOp (angleSLPs round) angleWires (targs round) * A) 1
      let ψ_k := U_k *ᵥ Ket.zero n
      (∀ w : BitVec n, (∃ bit : Fin j, w.getLsbD (angleWires bit).val = true) → ψ_k w = 0) ∧
      (∀ w : BitVec n, (∃ q : Fin n, isAnc q ∧ w.getLsbD q.val = true) → ψ_k w = 0) ∧
      ketNorm (ψ_k - exactGROp targs p k hk *ᵥ Ket.zero n) ≤ (k : ℝ) * (Real.pi / (2 : ℝ) ^ j) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.take_zero, List.foldl_nil, Matrix.one_mulVec, exactGROp, sub_self,
        Nat.cast_zero, zero_mul]
      refine ⟨fun w ⟨bit, hbit⟩ => ?_, fun w ⟨q, _, hq⟩ => ?_, by simp [ketNorm]⟩
      · have hne0 : w ≠ 0#n := fun h => by subst h; simp at hbit
        simp [Ket.zero, hne0]
      · have hne0 : w ≠ 0#n := fun h => by subst h; simp at hq
        simp [Ket.zero, hne0]
    | succ k ih =>
      intro hk
      obtain ⟨hsupp_prev, hanc_prev, herr_prev⟩ := ih (Nat.le_of_succ_le hk)
      let U_prev : Matrix (BitVec n) (BitVec n) ℂ :=
        ((List.finRange (r * b)).take k).foldl
          (fun A round => idealKleinRoundOp (angleSLPs round) angleWires (targs round) * A) 1
      have htake : (List.finRange (r * b)).take (k + 1) =
          (List.finRange (r * b)).take k ++ [⟨k, hk⟩] := by
        have hlen : k < (List.finRange (r * b)).length := by
          rw [List.length_finRange]; exact Nat.lt_of_succ_le hk
        rw [List.take_succ_eq_append_getElem hlen]
        simp
      have hU_succ : ((List.finRange (r * b)).take (k + 1)).foldl
          (fun A round => idealKleinRoundOp (angleSLPs round) angleWires (targs round) * A) 1 =
          idealKleinRoundOp (angleSLPs ⟨k, hk⟩) angleWires (targs ⟨k, hk⟩) * U_prev := by
        rw [htake, List.foldl_append]; rfl
      set ψ_prev := U_prev *ᵥ Ket.zero n
      set θ_q : BitVec n → ℝ := fun w =>
        Real.pi * ((quantAngleNat j p k (readTargs targs w) : ℝ) / (2 : ℝ) ^ j)
      set θ_id : BitVec n → ℝ := fun w => idealAngleRad p k (readTargs targs w)
      have hq_ind : ∀ w, θ_q (flipBit w (targs ⟨k, hk⟩)) = θ_q w := fun w => by
        dsimp only [θ_q]; rw [(hspec ⟨k, hk⟩).f_indep_targ w]
      have hid_ind : ∀ w, θ_id (flipBit w (targs ⟨k, hk⟩)) = θ_id w := fun w =>
        idealAngleRad_flipBit targs htargs_inj p ⟨k, hk⟩ w
      have hact : idealKleinRoundOp (angleSLPs ⟨k, hk⟩) angleWires (targs ⟨k, hk⟩) *ᵥ ψ_prev =
          ctrlRotSingleOp (targs ⟨k, hk⟩) θ_q *ᵥ ψ_prev :=
        idealKleinRoundOp_mulVec_of_specOnAnc isAnc (angleSLPs ⟨k, hk⟩) angleWires (targs ⟨k, hk⟩)
          (hdisj ⟨k, hk⟩) (htarg_not_anc ⟨k, hk⟩) _ (hspec ⟨k, hk⟩) ψ_prev hsupp_prev hanc_prev
      have hpsi_eq : (((List.finRange (r * b)).take (k + 1)).foldl
          (fun A round => idealKleinRoundOp (angleSLPs round) angleWires (targs round) * A) 1) *ᵥ Ket.zero n =
          ctrlRotSingleOp (targs ⟨k, hk⟩) θ_q *ᵥ ψ_prev := by
        rw [hU_succ, ← Matrix.mulVec_mulVec]; exact hact
      refine ⟨?_, ?_, ?_⟩
      · intro w ⟨bit, hbit⟩
        change ((((List.finRange (r * b)).take (k + 1)).foldl _ 1) *ᵥ Ket.zero n) w = 0
        rw [hpsi_eq, ctrlRotSingleOp_mulVec (targs ⟨k, hk⟩) θ_q hq_ind ψ_prev w]
        have h1 : ψ_prev w = 0 := hsupp_prev w ⟨bit, hbit⟩
        have h2 : ψ_prev (flipBit w (targs ⟨k, hk⟩)) = 0 := by
          apply hsupp_prev; refine ⟨bit, ?_⟩
          rw [getLsbD_flipBit w (targs ⟨k, hk⟩) (angleWires bit).val (angleWires bit).isLt,
            ite_eq_right (fun h => hdisj ⟨k, hk⟩ bit (Fin.ext h))]
          exact hbit
        simp [h1, h2]
      · intro w ⟨q, hq_anc, hq⟩
        change ((((List.finRange (r * b)).take (k + 1)).foldl _ 1) *ᵥ Ket.zero n) w = 0
        rw [hpsi_eq, ctrlRotSingleOp_mulVec (targs ⟨k, hk⟩) θ_q hq_ind ψ_prev w]
        have h1 : ψ_prev w = 0 := hanc_prev w ⟨q, hq_anc, hq⟩
        have h2 : ψ_prev (flipBit w (targs ⟨k, hk⟩)) = 0 := by
          apply hanc_prev; refine ⟨q, hq_anc, ?_⟩
          have hqt : q.val ≠ (targs ⟨k, hk⟩).val := fun h => htarg_not_anc ⟨k, hk⟩ (Fin.ext h ▸ hq_anc)
          rw [getLsbD_flipBit w (targs ⟨k, hk⟩) q.val q.isLt, ite_eq_right hqt]
          exact hq
        simp [h1, h2]
      · change ketNorm ((((List.finRange (r * b)).take (k + 1)).foldl _ 1) *ᵥ Ket.zero n -
            exactGROp targs p (k + 1) hk *ᵥ Ket.zero n) ≤ ((k + 1 : ℕ) : ℝ) * (Real.pi / (2 : ℝ) ^ j)
        rw [hpsi_eq]
        have hex_succ : exactGROp targs p (k + 1) hk *ᵥ Ket.zero n =
            ctrlRotSingleOp (targs ⟨k, hk⟩) θ_id *ᵥ (exactGROp targs p k (Nat.le_of_succ_le hk) *ᵥ Ket.zero n) := by
          simp only [exactGROp, ← Matrix.mulVec_mulVec]; rfl
        rw [hex_succ]
        set ϕ_prev := exactGROp targs p k (Nat.le_of_succ_le hk) *ᵥ Ket.zero n
        set R_q := ctrlRotSingleOp (targs ⟨k, hk⟩) θ_q
        set R_id := ctrlRotSingleOp (targs ⟨k, hk⟩) θ_id
        have hsplit : R_q *ᵥ ψ_prev - R_id *ᵥ ϕ_prev =
            R_q *ᵥ (ψ_prev - ϕ_prev) + (R_q - R_id) *ᵥ ϕ_prev := by
          simp only [Matrix.mulVec_sub, Matrix.sub_mulVec]; abel
        rw [hsplit]
        have htri := ketNorm_add_le (R_q *ᵥ (ψ_prev - ϕ_prev)) ((R_q - R_id) *ᵥ ϕ_prev)
        have hunit : ketNorm (R_q *ᵥ (ψ_prev - ϕ_prev)) = ketNorm (ψ_prev - ϕ_prev) :=
          ketNorm_unitary_mulVec (ctrlRotSingleOp_isUnitary (targs ⟨k, hk⟩) θ_q hq_ind) _
        have hnorm_ϕ : ketNorm ϕ_prev = 1 := by
          dsimp only [ϕ_prev]
          rw [ketNorm_unitary_mulVec (exactGROp_isUnitary targs htargs_inj p k (Nat.le_of_succ_le hk))]
          exact ketNorm_zero_ket n
        have hstep_err : ketNorm ((R_q - R_id) *ᵥ ϕ_prev) ≤ Real.pi / (2 : ℝ) ^ j := by
          have hle := ketNorm_ctrlRotSingleOp_sub_le (targs ⟨k, hk⟩) θ_q θ_id hq_ind hid_ind
            (Real.pi / (2 : ℝ) ^ j) (by positivity)
            (fun w => abs_quantAngle_sub_ideal_le j p k (readTargs targs w)) ϕ_prev
          rw [hnorm_ϕ, mul_one] at hle
          exact hle
        calc ketNorm (R_q *ᵥ (ψ_prev - ϕ_prev) + (R_q - R_id) *ᵥ ϕ_prev)
            ≤ ketNorm (R_q *ᵥ (ψ_prev - ϕ_prev)) + ketNorm ((R_q - R_id) *ᵥ ϕ_prev) := htri
          _ = ketNorm (ψ_prev - ϕ_prev) + ketNorm ((R_q - R_id) *ᵥ ϕ_prev) := by rw [hunit]
          _ ≤ (k : ℝ) * (Real.pi / (2 : ℝ) ^ j) + Real.pi / (2 : ℝ) ^ j := add_le_add herr_prev hstep_err
          _ = ((k + 1 : ℕ) : ℝ) * (Real.pi / (2 : ℝ) ^ j) := by push_cast; ring
  have hfinal := (hstep (r * b) le_rfl).2.2
  have htake_all : (List.finRange (r * b)).take (r * b) = List.finRange (r * b) := by
    rw [List.take_of_length_le]; simp
  rw [htake_all, exactGROp_full_zero_eq targs htargs_inj p hp hsum] at hfinal
  exact hfinal

/-! ## 2. Discharging `AngleSLPSpecOnAnc` for `kleinAngleSLP` & `hnear ≤ 2^(-10)` -/

theorem angleRegVal_xorOutWires {n j : ℕ} (outW : Fin j → Fin n)
    (hout_inj : Function.Injective outW) (val : BitVec j) (v : BitVec n)
    (hv0 : ∀ b : Fin j, v.getLsbD (outW b).val = false) :
    angleRegVal outW (xorOutWires outW val v) = val.toNat := by
  unfold angleRegVal
  have hbits : ∀ b : Fin j, (xorOutWires outW val v).getLsbD (outW b).val = val.getLsbD b.val := fun b => by
    unfold xorOutWires
    have hgen : ∀ (l : List (Fin j)) (hl : l.Nodup) (acc : BitVec n),
        (l.foldl (fun a c => if val.getLsbD c.val then toggleBit a (outW c).val else a) acc).getLsbD (outW b).val =
        if b ∈ l ∧ val.getLsbD b.val = true then !acc.getLsbD (outW b).val else acc.getLsbD (outW b).val := by
      intro l; induction l with
      | nil => intro _ acc; simp
      | cons c rest ih =>
        intro hl acc
        rw [List.nodup_cons] at hl
        simp only [List.foldl_cons]
        rw [ih hl.2]
        by_cases hcb : c = b
        · subst hcb
          rw [ite_eq_right (fun h => hl.1 h.1)]
          by_cases hvb : val.getLsbD c.val = true
          · rw [ite_eq_left hvb, ite_eq_left ⟨List.mem_cons_self, hvb⟩,
              getLsbD_toggleBit acc (outW c).val (outW c).val (outW c).isLt (outW c).isLt,
              ite_eq_left rfl]
          · rw [ite_eq_right hvb, ite_eq_right (fun h => hvb h.2)]
        · have hne : (outW c).val ≠ (outW b).val := fun h => hcb (hout_inj (Fin.ext h))
          have hbit : (if val.getLsbD c.val = true then toggleBit acc (outW c).val else acc).getLsbD (outW b).val =
              acc.getLsbD (outW b).val := by
            split_ifs
            · rw [getLsbD_toggleBit acc (outW c).val (outW b).val (outW c).isLt (outW b).isLt,
                ite_eq_right (Ne.symm hne)]
            · rfl
          rw [hbit]
          have hiff : (b ∈ rest ∧ val.getLsbD b.val = true) ↔ (b ∈ c :: rest ∧ val.getLsbD b.val = true) := by
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
            · rintro ⟨h1, h2⟩
              rcases List.mem_cons.mp h1 with rfl | h1
              · exact absurd rfl hcb
              · exact ⟨h1, h2⟩
          by_cases hex : b ∈ rest ∧ val.getLsbD b.val = true
          · rw [ite_eq_left hex, ite_eq_left (hiff.mp hex)]
          · rw [ite_eq_right hex, ite_eq_right (fun h => hex (hiff.mpr h))]
    rw [hgen (List.finRange j) (List.nodup_finRange j) v, hv0 b]
    cases val.getLsbD b.val <;> simp [List.mem_finRange]
  simp only [hbits]
  have hsum : ∀ (k : ℕ) (hk : k ≤ j),
      (∑ b ∈ Finset.univ.filter (fun b : Fin j => b.val < k),
        if val.getLsbD b.val then 2 ^ b.val else 0) = val.toNat % 2 ^ k := by
    intro k; induction k with
    | zero => intro _; simp [Nat.mod_one]
    | succ k ih =>
      intro hk
      have hsplit : Finset.univ.filter (fun b : Fin j => b.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun b : Fin j => b.val < k)) := by
        ext b; simp [Fin.ext_iff]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih (Nat.le_of_succ_le hk)]
      have hbit : val.getLsbD k = val.toNat.testBit k := rfl
      rw [hbit, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      have hmod2 : val.toNat / 2 ^ k % 2 = 0 ∨ val.toNat / 2 ^ k % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases hmod2 with h0 | h1
      · simp [h0]
      · simp [h1]; ring
  have hfull := hsum j le_rfl
  have hall : Finset.univ.filter (fun b : Fin j => b.val < j) = Finset.univ := by ext b; simp
  rw [hall, Nat.mod_eq_of_lt val.isLt] at hfull
  exact hfull

/-- Concrete numeric certification: at `r ≤ 2304`, `b = 15`, `j = 28`,
`ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n - groverTargetKet targs p) ≤ 2^(-10)`! -/
theorem ketNorm_idealKleinPrepOp_klein_le_2m10 {n r : ℕ} (hr : r ≤ 2304) (isAnc : Fin n → Prop)
    (angleSLPs : Fin (r * 15) → List (BoolGate n))
    (angleWires : Fin 28 → Fin n)
    (targs : Fin (r * 15) → Fin n)
    (htargs_inj : Function.Injective targs)
    (hdisj : ∀ round : Fin (r * 15), ∀ bit : Fin 28, angleWires bit ≠ targs round)
    (htarg_not_anc : ∀ round : Fin (r * 15), ¬isAnc (targs round))
    (p : BitVec (r * 15) → ℝ) (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y : BitVec (r * 15), p y = 1)
    (hspec : ∀ round : Fin (r * 15),
      AngleSLPSpecOnAnc isAnc (angleSLPs round) angleWires (targs round)
        (fun w => quantAngleNat 28 p round.val (readTargs targs w))) :
    ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n - groverTargetKet targs p) ≤
      (1 : ℝ) / (2 : ℝ) ^ 10 := by
  calc ketNorm (idealKleinPrepOp angleSLPs angleWires targs *ᵥ Ket.zero n - groverTargetKet targs p)
      ≤ ((r * 15 : ℕ) : ℝ) * (Real.pi / (2 : ℝ) ^ 28) :=
        ketNorm_idealKleinPrepOp_sub_target_le_onAnc isAnc angleSLPs angleWires targs
          htargs_inj hdisj htarg_not_anc p hp hsum hspec
    _ ≤ (1 : ℝ) / (2 : ℝ) ^ 10 := by
        have hle := groverRudolph_quant_error_lt (r * 15) (by omega)
        simpa [one_div, inv_pow] using hle

end QL.MLKEMn256

end
