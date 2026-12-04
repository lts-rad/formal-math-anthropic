/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMSmallJResources
public import QL.Quantum.Play.Host

/-!
# Canonical `QL.Play.Dims` (`mlkemReadsDims`) & Generic `Dims.time` Bound

Provides the single canonical `QL.Play.Dims` (`mlkemReadsDims`) covering all three NIST FIPS 203
ML-KEM parameter sets (`ℓ = 2^21 ≥ 1,310,976` words, `V = 2^18 = 262,144` words, `q = 2^22`
qubits, `total = 2,359,296` words), together with:

1. **`mul_lt_pow_add`**: shared power-of-two product helper `a < 2^m → b < 2^n → m + n ≤ k → a * b < 2^k`.
2. **`dims_unit_le`** & **`dims_time_lt_2pow2048`**: generic `QL.Play.Dims.time` upper bound.
3. **`mlkemReadsDims_time_lt_2pow2048`** & **`mlkem_play_host_concrete_bound`**: direct
   specialization of `QL.Play.exists_run` with concrete runtime `< 2 ^ 2048` and `≤ 2 ^ 22` qubits.
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang QL.Play QL.Machine

/-! ## 1. Shared Power-of-Two & `opCost` Helpers -/

theorem mul_lt_pow_add {a b m n k : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ n) (hsum : m + n ≤ k) :
    a * b < 2 ^ k :=
  ((Nat.mul_lt_mul_of_lt_of_lt ha hb).trans_eq (pow_add 2 m n).symm).trans_le
    (Nat.pow_le_pow_right (by omega) hsum)

theorem opCost_le_of_lt_pow64 {x k : ℕ} (hk : 0 < k) (hx : x < 2 ^ (64 * k)) :
    Crypto.Asm.opCost x ≤ 30 * k := by
  unfold Crypto.Asm.opCost Prog.awt
  have hwt : Prog.wt x ≤ k := Prog.wt_le_iff.2 ⟨hk, hx⟩
  have h1 : 1 ≤ Prog.wt x := Prog.one_le_wt x
  omega

/-! ## 2. Canonical `mlkemReadsDims` for All Three ML-KEM Parameter Sets -/

/-- Exact `QL.Play.Dims` satisfying `Reads` with `C = 1, C' = 0` and full ML-KEM-512/768/1024
public-key (`ℓ = 2^21 ≥ 1,310,976`) and secret-key (`V = 2^18 = 262,144`) capacities. -/
def mlkemReadsDims : QL.Play.Dims where
  ℓ := 2 ^ 21
  V := 2 ^ 18
  U := 2 ^ 12
  x := 4
  ω := 4
  N := 2 ^ 16
  q := 2 ^ 22
  π := 32
  S := 38
  J := (64 * (36 + 2 ^ 12 + 2 ^ 18 + 10)) ^ 3
  pos := ⟨by decide, by decide, by decide⟩
  small := by
    have h1 : 7 ≤ 2 ^ 4 := by decide
    have h2 : (2 ^ 4 : ℕ) ≤ 2 ^ (64 * 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  seen := by omega
  room := by
    have hq : 2 ^ 22 ≤ 2 ^ (64 * 4 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 12 + 4 * 2 ^ 22 ≤ 2 ^ 25 := by omega
    have h2 : (2 ^ 25 : ℕ) ≤ 2 ^ (64 * 4 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem mlkemReadsDims_total : mlkemReadsDims.total = 2359296 := by
  simp only [QL.Play.Dims.total, mlkemReadsDims]; decide

theorem mlkemReadsDims_J_gt_2pow60 : 2 ^ 60 ≤ mlkemReadsDims.J := by
  show 2 ^ 60 ≤ (64 * (36 + 2 ^ 12 + 2 ^ 18 + 10)) ^ 3
  have hbase : 2 ^ 20 ≤ 64 * (36 + 2 ^ 12 + 2 ^ 18 + 10) := by omega
  calc 2 ^ 60 = (2 ^ 20) ^ 3 := by rw [← pow_mul]
    _ ≤ (64 * (36 + 2 ^ 12 + 2 ^ 18 + 10)) ^ 3 := Nat.pow_le_pow_left hbase 3

theorem mlkemReadsDims_J_le_2pow75 : mlkemReadsDims.J ≤ 2 ^ 75 := by
  show (64 * (36 + 2 ^ 12 + 2 ^ 18 + 10)) ^ 3 ≤ 2 ^ 75
  have hbase : 64 * (36 + 2 ^ 12 + 2 ^ 18 + 10) ≤ 2 ^ 25 := by omega
  calc (64 * (36 + 2 ^ 12 + 2 ^ 18 + 10)) ^ 3 ≤ (2 ^ 25) ^ 3 := Nat.pow_le_pow_left hbase 3
    _ = 2 ^ 75 := by rw [← pow_mul]

/-! ## 3. Generic `QL.Play.Dims.time` Bound (`dims_unit_le`, `dims_time_lt_2pow2048`) -/

theorem dims_unit_le (D : QL.Play.Dims) {k : ℕ} (hM : D.M ≤ 2 ^ k) :
    D.unit ≤ 2 ^ (43 + 14 * k) := by
  unfold QL.Play.Dims.unit
  have h14 : D.M ^ 14 ≤ (2 ^ k) ^ 14 := Nat.pow_le_pow_left hM 14
  calc 2 ^ 43 * D.M ^ 14
      ≤ 2 ^ 43 * (2 ^ k) ^ 14 := Nat.mul_le_mul_left _ h14
    _ = 2 ^ (43 + 14 * k) := by
        rw [← pow_mul, ← pow_add]
        exact congrArg (2 ^ ·) (by omega)

theorem dims_time_lt_2pow2048 (D : QL.Play.Dims) {F T Q : ℕ}
    (hbulk : D.bulk < 2 ^ 23) (hM : D.M ≤ 2 ^ 83)
    (hF : F ≤ 2 ^ 90) (hT : T ≤ 2 ^ 122) (hQ : Q ≤ 2 ^ 122) :
    D.time F T Q < 2 ^ 2048 := by
  have hunit : D.unit < 2 ^ 1250 :=
    lt_of_le_of_lt (dims_unit_le D hM) (Nat.pow_lt_pow_right (by omega) (by omega))
  have hF1 : F + 1 < 2 ^ 91 := by
    have : 1 < 2 ^ 90 := Nat.one_lt_pow (by omega) (by omega)
    calc F + 1 < 2 ^ 90 + 2 ^ 90 := Nat.add_lt_add_of_le_of_lt hF this
      _ = 2 ^ 91 := by rw [← two_mul, ← pow_succ']
  have hQ1 : Q + 1 < 2 ^ 123 := by
    have : 1 < 2 ^ 122 := Nat.one_lt_pow (by omega) (by omega)
    calc Q + 1 < 2 ^ 122 + 2 ^ 122 := Nat.add_lt_add_of_le_of_lt hQ this
      _ = 2 ^ 123 := by rw [← two_mul, ← pow_succ']
  have hQbulk : (Q + 1) * D.bulk < 2 ^ 146 := mul_lt_pow_add hQ1 hbulk (by omega)
  have hTQ : T + (Q + 1) * D.bulk < 2 ^ 147 := by
    have hT' : T < 2 ^ 146 := lt_of_le_of_lt hT (Nat.pow_lt_pow_right (by omega) (by omega))
    calc T + (Q + 1) * D.bulk < 2 ^ 146 + 2 ^ 146 := Nat.add_lt_add hT' hQbulk
      _ = 2 ^ 147 := by rw [← two_mul, ← pow_succ']
  have hbu : D.bulk * D.unit < 2 ^ 1273 := mul_lt_pow_add hbulk hunit (by omega)
  have hop_arg : (F + 1) * 2 ^ 15 * (D.bulk * D.unit) < 2 ^ 1380 := by
    have h1 : (F + 1) * 2 ^ 15 < 2 ^ 106 := by
      calc (F + 1) * 2 ^ 15 < 2 ^ 91 * 2 ^ 15 := Nat.mul_lt_mul_of_pos_right hF1 (by positivity)
        _ = 2 ^ 106 := by rw [← pow_add]
    exact mul_lt_pow_add h1 hbu (by omega)
  have hop1 : Asm.opCost ((F + 1) * 2 ^ 15 * (D.bulk * D.unit)) + 1 < 2 ^ 10 := by
    have harg' : (F + 1) * 2 ^ 15 * (D.bulk * D.unit) < 2 ^ (64 * 22) :=
      hop_arg.trans (Nat.pow_lt_pow_right (by omega) (by omega))
    have hcost := opCost_le_of_lt_pow64 (by omega) harg'
    omega
  unfold QL.Play.Dims.time
  have h1 : (F + 1) * 2 ^ 20 < 2 ^ 111 := by
    calc (F + 1) * 2 ^ 20 < 2 ^ 91 * 2 ^ 20 := Nat.mul_lt_mul_of_pos_right hF1 (by positivity)
      _ = 2 ^ 111 := by rw [← pow_add]
  have h2 : (T + (Q + 1) * D.bulk) * D.unit < 2 ^ 1397 := mul_lt_pow_add hTQ hunit (by omega)
  have h3 : (T + (Q + 1) * D.bulk) * D.unit *
      (Asm.opCost ((F + 1) * 2 ^ 15 * (D.bulk * D.unit)) + 1) < 2 ^ 1407 :=
    mul_lt_pow_add h2 hop1 (by omega)
  exact mul_lt_pow_add h1 h3 (by omega)

/-- Concrete `mlkemReadsDims` host runtime bound: `mlkemReadsDims.time F T Q < 2 ^ 2048`. -/
theorem mlkemReadsDims_time_lt_2pow2048 {F T Q : ℕ}
    (hF : F ≤ 2 ^ 90) (hT : T ≤ 2 ^ 122) (hQ : Q ≤ 2 ^ 122) :
    mlkemReadsDims.time F T Q < 2 ^ 2048 := by
  have hbulk : mlkemReadsDims.bulk < 2 ^ 23 := by
    change mlkemReadsDims.N + mlkemReadsDims.q + mlkemReadsDims.ℓ + 1 < 2 ^ 23
    dsimp only [mlkemReadsDims]; omega
  have hM : mlkemReadsDims.M ≤ 2 ^ 83 := by
    change 256 * mlkemReadsDims.J ≤ 2 ^ 83
    calc 256 * mlkemReadsDims.J = 2 ^ 8 * mlkemReadsDims.J := by decide
      _ ≤ 2 ^ 8 * 2 ^ 75 := Nat.mul_le_mul_left _ mlkemReadsDims_J_le_2pow75
      _ = 2 ^ 83 := by rw [← pow_add]
  exact dims_time_lt_2pow2048 mlkemReadsDims hbulk hM hF hT hQ

/-! ## 4. Direct Specialization of `QL.Play.exists_run` at `< 2 ^ 2048` Steps -/

/-- Direct specialization of `QL.Play.exists_run` to `mlkemReadsDims`, producing a closed
`Minimal.QuantumProgram` halting in `< 2 ^ 2048` steps and `≤ 2 ^ 22` qubits. -/
theorem mlkem_play_host_concrete_bound
    {L : QL.Play.Level} {x C C' Λ Λ₀ : ℕ} {D₀ : QL.Play.Dims}
    (h : QL.Play.Reads L x C C' Λ mlkemReadsDims)
    (h₀ : QL.Play.Reads L x C C' Λ₀ D₀)
    {c : QL.BinaryTree} {tab : List (List ℕ)}
    (w : QL.Play.Writes mlkemReadsDims c tab)
    (hfixed : h₀.fixed c ≤ 2 ^ 90)
    (hwt : Prog.wt Λ ≤ 2 ^ 120)
    {T₀ : ℕ} (hT₀ : T₀ ≤ 2 ^ 120)
    {P : Prog (Adjoin (Adjoin Empty)) Empty}
    {input : List Crypto.Word} (len : input.length ≤ mlkemReadsDims.ℓ)
    (halts : HaltsWith (oracleAndCoin (64 * mlkemReadsDims.total)) P [Λ] T₀ input) :
    let H := silence ((QL.Play.wrapAt h₀ c).text.plug (louder P))
    HaltsOn H [Λ] input (2 ^ 2048) ∧
    QubitsOn H [Λ] input ((2 ^ 22 : ℕ) : ℝ) ∧
    (∀ m ≤ 64 * mlkemReadsDims.V, ∀ good : BitVec m → Prop,
      ENNReal.ofReal (outputWeight H [Λ] (2 ^ 2048) input good) =
        (QL.Play.kernel (64 * mlkemReadsDims.U)
          (mlkemReadsDims.gates tab) mlkemReadsDims.reads).law.prob
          P [Λ] T₀ input fun r => good r.out) := by
  have hT_le : 2 * T₀ + Prog.wt Λ ≤ 2 ^ 122 := by
    have h2 : 2 * T₀ ≤ 2 ^ 121 := by
      calc 2 * T₀ ≤ 2 * 2 ^ 120 := Nat.mul_le_mul_left 2 hT₀
        _ = 2 ^ 121 := by rw [← pow_succ']
    have hwt' : Prog.wt Λ ≤ 2 ^ 121 := hwt.trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc 2 * T₀ + Prog.wt Λ ≤ 2 ^ 121 + 2 ^ 121 := Nat.add_le_add h2 hwt'
      _ = 2 ^ 122 := by rw [← two_mul, ← pow_succ']
  have hQ_le : 2 * T₀ / mlkemReadsDims.total ≤ 2 ^ 122 := by
    have hdiv : 2 * T₀ / mlkemReadsDims.total ≤ 2 * T₀ := Nat.div_le_self _ _
    exact hdiv.trans (Nat.le_trans (Nat.le_add_right _ _) hT_le)
  have hfast : mlkemReadsDims.time (h₀.fixed c) (2 * T₀ + Prog.wt Λ)
      (2 * T₀ / mlkemReadsDims.total) ≤ 2 ^ 2048 :=
    (mlkemReadsDims_time_lt_2pow2048 hfixed hT_le hQ_le).le
  have hrun := QL.Play.exists_run h h₀ w halts len hfast
  have hqeq : (max mlkemReadsDims.q 64 : ℕ) = 2 ^ 22 := by
    dsimp [mlkemReadsDims]; decide
  have hqub : QubitsOn (silence ((QL.Play.wrapAt h₀ c).text.plug (louder P))) [Λ] input
      ((max mlkemReadsDims.q 64 : ℕ) : ℝ) := hrun.2.1
  rw [hqeq] at hqub
  exact ⟨hrun.1, hqub, hrun.2.2.1⟩

end QL.MLKEMn256
