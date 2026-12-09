import QL.MLKEMn256.MLKEMDirectCircuitCompiler
import QL.MLKEMn256.MLKEMDirectGoodKeysBridge
import QL.MLKEMn256.QuantumBacktrack.LatticeEnumeration

/-!
# Exact `Crypto.Lang` QPE-0 Circuit Compilation & ML-KEM-512 `< 2^500` Resource Bridge

Compiles Montanaro's QPE-0 phase-detection circuit directly to elementary `Crypto.Gate` gates
(`DirectGate` → `compileEpisode` in `Crypto.Lang.Stmt`, zero QRAM) and connects the exact
Born-rule measurement semantics to our Montanaro backtracking theorems (`SpectralGap`, `TreeWalk`,
`PhaseEstimation`, `LatticeEnumeration`) and `mlkem512_resourceBounded_of_good_key_den`:

1. **Exact Hadamard Layer (`hadamardPrefix`) & QPE-0 Circuit (`qpeZeroCircuit`)**:
   - `hGate i : DirectGate q`: single `Crypto.Gate.h` gate on wire `i : Fin q`.
   - `hadamardPrefix k hk : List (DirectGate q)`: Hadamard gates on wires `0, 1, ..., k - 1`.
   - `qpeZeroCircuit n s ctrlWalk`: `H^{⊗ s} ++ ctrlWalk ++ H^{⊗ s}` on `n + s` qubits.
   - `val_compileQPEZeroEpisode_eq_qpeZeroProb`: proves that whenever `ctrlWalk` implements
     controlled powers of a unitary `U` on `EuclideanSpace ℂ (BitVec n)`, the exact `Crypto.Lang`
     Born-rule probability of measuring `0^s` on the `s` phase qubits in
     `compileEpisode (n + s) hq (qpeZeroCircuit n s ctrlWalk)` equals
     **`qpeZeroProb U (2 ^ s) (ket (0#n))`**!
   - `val_compileQPEZeroEpisode_montanaro`: direct `Crypto.Lang` circuit-level corollary of
     Montanaro's Detection Theorem (`≥ 1/2` marked vs `≤ 1/4` unmarked).

2. **Concrete `< 2^500` Gate Budgets & `mlkem512_resourceBounded_of_good_key_den` Bridge**:
   - `mlkem512_binarySplit_gate_budget_lt_two_pow_500`: proves concrete `< 2^500` total gate
     budgets for both the Minkowski `w₄` regime (`Cov ≤ 2^900`, `s = 465`, `< 2^490` walk steps)
     and the Blichfeldt `w₄` regime (`Cov ≤ 2^730`, `s = 380`, `< 2^405` walk steps).
   - `mlkem512_quantumBacktrack_resourceBounded`: clean bridge lifting any episodic `Crypto.Lang.Main`
     realizing the `< 2^500` Montanaro backtracking solver into `Minimal.QuantumProgram.Uses`
     (`time := 2^500`, `queries := 0`) and `SolvesAllInstancesButFraction` (`fraction := 2^(-256/64)`).

Zero `sorry`, zero `admit`, zero `native_decide`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical BigOperators InnerProductSpace ComplexConjugate

namespace QL.MLKEMn256.QuantumBacktrack

open Crypto Crypto.Lang Crypto.Quantum Matrix QL QL.Minimal QL.Minimal.MLKEMLike QL.KEM QL.MLKEMn256

/-! ## Section 1: Exact `DirectGate` Hadamard Layer and QPE-0 Circuit -/

section QPECircuit

/-- Elementary Hadamard gate `Crypto.Gate.h` acting on wire `i : Fin q`. -/
def hGate {q : ℕ} (i : Fin q) : DirectGate q where
  g := .h
  wires := fun _ => i
  hinj := fun a b _ => Subsingleton.elim a b

/-- Hadamard gates on wires `0, 1, ..., k - 1` of a `q`-qubit register (`k ≤ q`),
built via right-append so `unitaryOfGates (hadamardPrefix (k + 1) hk) = (hGate k).mat * unitaryOfGates (hadamardPrefix k _)`. -/
def hadamardPrefix {q : ℕ} : (k : ℕ) → k ≤ q → List (DirectGate q)
  | 0, _ => []
  | k + 1, hk => hadamardPrefix k (Nat.le_of_succ_le hk) ++ [hGate ⟨k, hk⟩]

theorem length_hadamardPrefix {q : ℕ} : ∀ (k : ℕ) (hk : k ≤ q),
    (hadamardPrefix (q := q) k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
      simp [hadamardPrefix, length_hadamardPrefix k (Nat.le_of_succ_le hk)]

theorem unitaryOfGates_append {q : ℕ} (gs₁ gs₂ : List (DirectGate q)) :
    unitaryOfGates (gs₁ ++ gs₂) = unitaryOfGates gs₂ * unitaryOfGates gs₁ := by
  induction gs₁ with
  | nil => simp [unitaryOfGates]
  | cons dg gs ih =>
    simp [unitaryOfGates, ih, Matrix.mul_assoc]

theorem unitaryOfGates_hadamardPrefix_succ {q : ℕ} (k : ℕ) (hk : k + 1 ≤ q) :
    unitaryOfGates (hadamardPrefix (q := q) (k + 1) hk) =
      (hGate ⟨k, hk⟩).mat * unitaryOfGates (hadamardPrefix (q := q) k (Nat.le_of_succ_le hk)) := by
  simp [hadamardPrefix, unitaryOfGates_append, unitaryOfGates]

/-- Exact action of a single Hadamard gate `hGate i` on a state vector `ψ : BitVec q → ℂ`. -/
theorem hGate_mat_mulVec {q : ℕ} (i : Fin q) (ψ : BitVec q → ℂ) (u : BitVec q) :
    ((hGate i).mat *ᵥ ψ) u =
      ((Real.sqrt 2 : ℂ)⁻¹) *
        (ψ (setBits (fun _ : Fin 1 => i) 0#1 u) +
          (if u[i.1] then (-1 : ℂ) else 1) *
            ψ (setBits (fun _ : Fin 1 => i) 1#1 u)) := by
  have hlt : ∀ j : Fin (Crypto.Gate.h).numQubits, ((hGate i).wires j).val < q :=
    fun j => ((hGate i).wires j).isLt
  have hinj : Function.Injective (fun j : Fin (Crypto.Gate.h).numQubits => ((hGate i).wires j).val) :=
    fun a b _ => Subsingleton.elim a b
  have hmat : (hGate i).mat = onQubits Crypto.Gate.h.mat (fun _ : Fin 1 => i) := by
    unfold DirectGate.mat
    exact onWires_eq Crypto.Gate.h.mat hlt hinj
  rw [hmat, onQubits_mulVec_apply (fun a b _ => Subsingleton.elim a b), sum_bv1]
  have hpick : pick (fun _ : Fin 1 => i) u = if u[i.1] then 1#1 else 0#1 := by
    ext j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [getElem_pick']
    split_ifs with hb
    · simpa using hb
    · simpa using hb
  rw [hpick]
  split_ifs with hb
  · simp [Crypto.Gate.mat]; ring
  · simp [Crypto.Gate.mat]; ring

/-- Split a `(n + s)`-bit vector into `(high n bits, low s bits)` via `BitVec.append` (`++`). -/
def splitSN {n s : ℕ} (x : BitVec (n + s)) : BitVec n × BitVec s :=
  (BitVec.extractLsb' s n x, BitVec.setWidth s x)

theorem append_splitSN {n s : ℕ} (x : BitVec (n + s)) :
    (splitSN x).1 ++ (splitSN x).2 = x := by
  ext j hj
  simp only [splitSN, BitVec.getElem_append, BitVec.getElem_extractLsb', BitVec.getElem_setWidth]
  split_ifs with hjs
  · rfl
  · rw [BitVec.getLsbD_eq_getElem (by omega)]
    congr 1; omega

theorem splitSN_append {n s : ℕ} (y : BitVec n) (t : BitVec s) :
    splitSN (y ++ t) = (y, t) := by
  refine Prod.ext ?_ ?_
  · ext j hj
    simp only [splitSN, BitVec.getElem_extractLsb']
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_append]
    have hge : ¬ (s + j < s) := by omega
    rw [dite_eq_right hge]
    congr 1; omega
  · ext j hj
    simp only [splitSN, BitVec.getElem_setWidth]
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_append, dite_eq_left hj]

/-- Equivalence `BitVec (n + s) ≃ BitVec n × BitVec s` sending `y ++ t ↔ (y, t)`. -/
def bitVecAppendEquiv (n s : ℕ) : BitVec (n + s) ≃ BitVec n × BitVec s where
  toFun := splitSN
  invFun p := p.1 ++ p.2
  left_inv := append_splitSN
  right_inv p := splitSN_append p.1 p.2

/-- Set the low `k` wires `0 .. k - 1` of `u : BitVec q` to `t : BitVec k`. -/
def setLowBits {q : ℕ} (k : ℕ) (hk : k ≤ q) (t : BitVec k) (u : BitVec q) : BitVec q :=
  setBits (fun i : Fin k => ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) t u

theorem setLowBits_inj {q : ℕ} (k : ℕ) (hk : k ≤ q) :
    Function.Injective (fun i : Fin k => (⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ : Fin q)) :=
  fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)

theorem getElem_setLowBits_lt {q : ℕ} {k : ℕ} (hk : k ≤ q) (t : BitVec k) (u : BitVec q)
    {j : ℕ} (hj : j < k) :
    (setLowBits k hk t u)[j]'(Nat.lt_of_lt_of_le hj hk) = t[j] :=
  getElem_setBits_at (setLowBits_inj k hk) t u ⟨j, hj⟩ rfl

theorem getElem_setLowBits_ge {q : ℕ} {k : ℕ} (hk : k ≤ q) (t : BitVec k) (u : BitVec q)
    {j : ℕ} (hjk : k ≤ j) (hjq : j < q) :
    (setLowBits k hk t u)[j] = u[j] :=
  getElem_setBits_off _ t u hjq (fun i => by dsimp only; omega)

/-- Exact action of `hadamardPrefix k hk` on `Ket.zero q`:
maps `|0^q⟩` to the uniform superposition over all `u : BitVec q` whose bits `≥ k` are `0`,
with amplitude `(√2)⁻¹ ^ k`. -/
theorem unitaryOfGates_hadamardPrefix_zero {q : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ q) (u : BitVec q),
      (unitaryOfGates (hadamardPrefix (q := q) k hk) *ᵥ Ket.zero q) u =
        if ∀ j : ℕ, k ≤ j → (hj : j < q) → u[j] = false then
          ((Real.sqrt 2 : ℂ)⁻¹) ^ k
        else 0
  | 0, _, u => by
      simp only [hadamardPrefix, unitaryOfGates, Matrix.one_mulVec, Ket.zero]
      by_cases hu : u = (0 : BitVec q)
      · subst hu
        rw [Pi.single_eq_same, ite_eq_left]
        · simp
        · intro j _ hj; simp
      · rw [Pi.single_eq_of_ne hu, ite_eq_right]
        intro hall
        apply hu
        ext j hj
        simpa using hall j (Nat.zero_le j) hj
  | k + 1, hk, u => by
      rw [unitaryOfGates_hadamardPrefix_succ, ← Matrix.mulVec_mulVec, hGate_mat_mulVec,
        unitaryOfGates_hadamardPrefix_zero k (Nat.le_of_succ_le hk),
        unitaryOfGates_hadamardPrefix_zero k (Nat.le_of_succ_le hk)]
      have hinj1 : Function.Injective (fun _ : Fin 1 => (⟨k, hk⟩ : Fin q)) :=
        fun a b _ => Subsingleton.elim a b
      have hset0 : (∀ j : ℕ, k ≤ j → (hj : j < q) →
            (setBits (fun _ : Fin 1 => (⟨k, hk⟩ : Fin q)) 0#1 u)[j] = false) ↔
          (∀ j : ℕ, k + 1 ≤ j → (hj : j < q) → u[j] = false) := by
        constructor
        · intro h j hj1 hjq
          have h1 := h j (by omega) hjq
          rwa [getElem_setBits_off _ 0#1 u hjq (fun _ => by dsimp only; omega)] at h1
        · intro h j hjk hjq
          by_cases heq : j = k
          · subst heq
            rw [getElem_setBits_at hinj1 0#1 u 0 rfl]
            rfl
          · rw [getElem_setBits_off _ 0#1 u hjq (fun _ => by dsimp only; omega)]
            exact h j (by omega) hjq
      have hset1 : ¬ (∀ j : ℕ, k ≤ j → (hj : j < q) →
            (setBits (fun _ : Fin 1 => (⟨k, hk⟩ : Fin q)) 1#1 u)[j] = false) := by
        intro h
        have h1 := h k le_rfl hk
        rw [getElem_setBits_at hinj1 1#1 u 0 rfl] at h1
        exact Bool.noConfusion h1
      rw [ite_eq_right hset1, mul_zero, add_zero]
      by_cases hall : ∀ j : ℕ, k + 1 ≤ j → (hj : j < q) → u[j] = false
      · rw [ite_eq_left (hset0.mpr hall), ite_eq_left hall, pow_succ']
      · rw [ite_eq_right (mt hset0.mp hall), ite_eq_right hall, mul_zero]

/-- Exact action of `hadamardPrefix k hk` on any state `φ : BitVec q → ℂ` evaluated at `u` whose
low `k` bits are `0`:
`((H^{⊗ k}) *ᵥ φ) u = ((√2)⁻¹ ^ k) * ∑ t : BitVec k, φ (setLowBits k hk t u)`. -/
theorem unitaryOfGates_hadamardPrefix_eval_zero {q : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ q) (φ : BitVec q → ℂ) (u : BitVec q),
      (∀ j : ℕ, (hj : j < k) → u[j]'(Nat.lt_of_lt_of_le hj hk) = false) →
      (unitaryOfGates (hadamardPrefix (q := q) k hk) *ᵥ φ) u =
        ((Real.sqrt 2 : ℂ)⁻¹) ^ k * ∑ t : BitVec k, φ (setLowBits k hk t u)
  | 0, hk, φ, u, _ => by
      simp only [hadamardPrefix, unitaryOfGates, Matrix.one_mulVec, pow_zero, one_mul]
      rw [Finset.sum_eq_single (0#0 : BitVec 0)]
      · congr 1
        ext j hj
        rw [getElem_setLowBits_ge hk 0#0 u (Nat.zero_le j) hj]
      · intro t _ ht; exact absurd (Subsingleton.elim t 0#0) ht
      · intro h; exact absurd (Finset.mem_univ _) h
  | k + 1, hk, φ, u, hu => by
      rw [unitaryOfGates_hadamardPrefix_succ, ← Matrix.mulVec_mulVec, hGate_mat_mulVec]
      have huk : u[k]'hk = false := hu k (Nat.lt_succ_self k)
      simp only [huk, Bool.false_eq_true, ite_false, one_mul]
      have hinj1 : Function.Injective (fun _ : Fin 1 => (⟨k, hk⟩ : Fin q)) :=
        fun a b _ => Subsingleton.elim a b
      have hu0 : ∀ j : ℕ, (hj : j < k) →
          (setBits (fun _ : Fin 1 => (⟨k, hk⟩ : Fin q)) 0#1 u)[j]'(Nat.lt_of_lt_of_le hj (Nat.le_of_succ_le hk)) = false := by
        intro j hj
        rw [getElem_setBits_off _ 0#1 u _ (fun _ => by dsimp only; omega)]
        exact hu j (Nat.lt_succ_of_lt hj)
      have hu1 : ∀ j : ℕ, (hj : j < k) →
          (setBits (fun _ : Fin 1 => (⟨k, hk⟩ : Fin q)) 1#1 u)[j]'(Nat.lt_of_lt_of_le hj (Nat.le_of_succ_le hk)) = false := by
        intro j hj
        rw [getElem_setBits_off _ 1#1 u _ (fun _ => by dsimp only; omega)]
        exact hu j (Nat.lt_succ_of_lt hj)
      rw [unitaryOfGates_hadamardPrefix_eval_zero k (Nat.le_of_succ_le hk) φ _ hu0,
        unitaryOfGates_hadamardPrefix_eval_zero k (Nat.le_of_succ_le hk) φ _ hu1]
      rw [← mul_add, ← mul_assoc, ← pow_succ']
      congr 1
      -- Combine the `b = false` and `b = true` sums into `∑ t' : BitVec (k + 1)`.
      have hset_cons : ∀ (b : Bool) (t : BitVec k),
          setLowBits k (Nat.le_of_succ_le hk) t
            (setBits (fun _ : Fin 1 => (⟨k, hk⟩ : Fin q)) (if b then 1#1 else 0#1) u) =
          setLowBits (k + 1) hk (BitVec.cons b t) u := by
        intro b t
        ext j hj
        by_cases hjk : j < k
        · rw [getElem_setLowBits_lt (Nat.le_of_succ_le hk) t _ hjk,
            getElem_setLowBits_lt hk (BitVec.cons b t) u (Nat.lt_succ_of_lt hjk),
            BitVec.getElem_cons]
          simp [Nat.ne_of_lt hjk]
        · by_cases heq : j = k
          · subst heq
            rw [getElem_setLowBits_ge (Nat.le_of_succ_le hk) t _ le_rfl hj,
              getElem_setLowBits_lt hk (BitVec.cons b t) u (Nat.lt_succ_self j),
              getElem_setBits_at hinj1 _ u 0 rfl, BitVec.getElem_cons]
            cases b <;> simp
          · have hgt : k + 1 ≤ j := by omega
            rw [getElem_setLowBits_ge (Nat.le_of_succ_le hk) t _ (by omega) hj,
              getElem_setBits_off _ _ u hj (fun _ => by dsimp only; omega),
              getElem_setLowBits_ge hk (BitVec.cons b t) u hgt hj]
      have h0eq : ∀ t : BitVec k,
          setLowBits k (Nat.le_of_succ_le hk) t (setBits (fun _ : Fin 1 => (⟨k, hk⟩ : Fin q)) 0#1 u) =
          setLowBits (k + 1) hk (BitVec.cons false t) u := fun t => by
        simpa using hset_cons false t
      have h1eq : ∀ t : BitVec k,
          setLowBits k (Nat.le_of_succ_le hk) t (setBits (fun _ : Fin 1 => (⟨k, hk⟩ : Fin q)) 1#1 u) =
          setLowBits (k + 1) hk (BitVec.cons true t) u := fun t => by
        simpa using hset_cons true t
      simp_rw [h0eq, h1eq]
      have hbij : ∑ t' : BitVec (k + 1), φ (setLowBits (k + 1) hk t' u) =
          (∑ t' ∈ Finset.univ.filter (fun t' : BitVec (k + 1) => t'[k] = false),
            φ (setLowBits (k + 1) hk t' u)) +
          (∑ t' ∈ Finset.univ.filter (fun t' : BitVec (k + 1) => ¬ t'[k] = false),
            φ (setLowBits (k + 1) hk t' u)) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hbij]
      congr 1
      · refine Finset.sum_bij (fun t _ => BitVec.cons false t)
          (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [BitVec.getElem_cons]⟩)
          (fun t₁ _ t₂ _ h => by
            ext j hj
            have h1 := congrArg (fun v : BitVec (k + 1) => v[j]'(Nat.lt_succ_of_lt hj)) h
            simpa [BitVec.getElem_cons, Nat.ne_of_lt hj] using h1)
          (fun t' ht' => ⟨BitVec.setWidth k t', Finset.mem_univ _, by
            ext j hj
            by_cases hjk : j = k
            · subst hjk
              simp [BitVec.getElem_cons, (Finset.mem_filter.mp ht').2]
            · have hlt : j < k := by omega
              simp [BitVec.getElem_cons, hjk, BitVec.getElem_setWidth,
                BitVec.getLsbD_eq_getElem (Nat.lt_succ_of_lt hlt)]⟩)
          (fun _ _ => rfl)
      · refine Finset.sum_bij (fun t _ => BitVec.cons true t)
          (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [BitVec.getElem_cons]⟩)
          (fun t₁ _ t₂ _ h => by
            ext j hj
            have h1 := congrArg (fun v : BitVec (k + 1) => v[j]'(Nat.lt_succ_of_lt hj)) h
            simpa [BitVec.getElem_cons, Nat.ne_of_lt hj] using h1)
          (fun t' ht' => ⟨BitVec.setWidth k t', Finset.mem_univ _, by
            ext j hj
            by_cases hjk : j = k
            · subst hjk
              have hne : t'[j] = true := by
                have h := (Finset.mem_filter.mp ht').2
                cases hb : t'[j] <;> simp_all
              simp [BitVec.getElem_cons, hne]
            · have hlt : j < k := by omega
              simp [BitVec.getElem_cons, hjk, BitVec.getElem_setWidth,
                BitVec.getLsbD_eq_getElem (Nat.lt_succ_of_lt hlt)]⟩)
          (fun _ _ => rfl)

/-- Complete QPE-0 gate circuit `H^{⊗ s} ++ ctrlWalk ++ H^{⊗ s}` on `n + s` qubits
(wires `0 .. s - 1` hold the `s` phase-estimation qubits; wires `s .. n + s - 1` hold the `n`
system qubits). -/
def qpeZeroCircuit (n s : ℕ) (ctrlWalk : List (DirectGate (n + s))) : List (DirectGate (n + s)) :=
  hadamardPrefix (q := n + s) s (Nat.le_add_left s n) ++
    ctrlWalk ++
    hadamardPrefix (q := n + s) s (Nat.le_add_left s n)

theorem length_qpeZeroCircuit (n s : ℕ) (ctrlWalk : List (DirectGate (n + s))) :
    (qpeZeroCircuit n s ctrlWalk).length = 2 * s + ctrlWalk.length := by
  simp [qpeZeroCircuit, length_hadamardPrefix]
  omega

/-- Specification that a `DirectGate (n + s)` circuit `ctrlWalk` implements controlled powers of
a unitary `U` on `EuclideanSpace ℂ (BitVec n)`: when the phase register holds `t : BitVec s` and
the system register starts in `|0^n⟩`, `ctrlWalk` maps `|0^n ++ t⟩` to `|(U^{t.toNat} |0^n⟩) ++ t⟩`. -/
def ImplementsCtrlWalk {n s : ℕ} (U : EuclideanSpace ℂ (BitVec n) →ₗ[ℂ] EuclideanSpace ℂ (BitVec n))
    (ctrlWalk : List (DirectGate (n + s))) : Prop :=
  ∀ (φ : BitVec (n + s) → ℂ) (c : ℂ),
    (∀ (y : BitVec n) (t : BitVec s), φ (y ++ t) = if y = 0#n then c else 0) →
    ∀ (y : BitVec n) (t : BitVec s),
      (unitaryOfGates ctrlWalk *ᵥ φ) (y ++ t) = c * (iterOp U t.toNat (ket (0#n))).ofLp y

/-- Indicator testing whether all `s` phase-register output words equal `bitW false`. -/
def phaseZeroIndicator (n s : ℕ) (out : Fin (n + s) → Crypto.Word) : ℝ :=
  if ∀ i : Fin s, out ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_left s n)⟩ = bitW false
  then (1 : ℝ) else 0

/-- **Exact `Crypto.Lang` Born-Rule Theorem for QPE-0**:
Compiling `qpeZeroCircuit n s ctrlWalk` via `compileEpisode` into `Crypto.Lang.Stmt` and testing
whether all `s` phase-register measurement outcomes equal `0` (`bitW false`) yields an exact
`Comp.val` Born-rule probability equal to `qpeZeroProb U (2 ^ s) (ket (0#n))`! -/
theorem val_compileQPEZeroEpisode_eq_qpeZeroProb {R : Lang.Ctx} {n s : ℕ} (hq : 0 < n + s)
    (U : EuclideanSpace ℂ (BitVec n) →ₗ[ℂ] EuclideanSpace ℂ (BitVec n))
    (ctrlWalk : List (DirectGate (n + s)))
    (hctrl : ImplementsCtrlWalk U ctrlWalk)
    (r : R.Val) (w : Fin (n + s) → Crypto.Word) :
    Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((compileEpisode (R := R) (n + s) hq (qpeZeroCircuit n s ctrlWalk)).den r (w, ())) []).map
        fun res => phaseZeroIndicator n s res.1.1) (Ket.zero 0) =
    qpeZeroProb U (2 ^ s) (ket (0#n)) := by
  refine (val_compileEpisode (R := R) (n + s) hq (qpeZeroCircuit n s ctrlWalk) r w (phaseZeroIndicator n s)).trans ?_
  -- Re-index the Born sum over `BitVec (n + s)` as `(y, t) : BitVec n × BitVec s`.
  rw [← (bitVecAppendEquiv n s).symm.sum_comp]
  dsimp only [bitVecAppendEquiv, Equiv.coe_fn_symm_mk]
  rw [Fintype.sum_prod_type]
  -- Only `t = 0#s` passes the phase-register zero indicator!
  have hind : ∀ (y : BitVec n) (t : BitVec s),
      phaseZeroIndicator n s (fun i => bitW ((y ++ t).getLsbD i.1)) =
      if t = 0#s then 1 else 0 := by
    intro y t
    unfold phaseZeroIndicator
    have hiff : (∀ i : Fin s, bitW ((y ++ t).getLsbD i.1) = bitW false) ↔ t = 0#s := by
      constructor
      · intro h
        ext j hj
        have h1 := h ⟨j, hj⟩
        have hbit : (y ++ t).getLsbD j = false := by
          cases hget : (y ++ t).getLsbD j
          · rfl
          · rw [hget] at h1; simp [bitW] at h1
        rw [BitVec.getLsbD_eq_getElem (Nat.lt_of_lt_of_le hj (Nat.le_add_left s n)),
          BitVec.getElem_append, dite_eq_left hj] at hbit
        simpa using hbit
      · rintro rfl i
        rw [BitVec.getLsbD_eq_getElem (Nat.lt_of_lt_of_le i.2 (Nat.le_add_left s n)),
          BitVec.getElem_append, dite_eq_left i.2]
        simp
    by_cases ht : t = 0#s
    · rw [ite_eq_left (hiff.mpr ht), ite_eq_left ht]
    · rw [ite_eq_right (mt hiff.mp ht), ite_eq_right ht]
  simp_rw [hind]
  have hsum_y : ∑ y : BitVec n, ∑ t : BitVec s,
        ‖(unitaryOfGates (qpeZeroCircuit n s ctrlWalk) *ᵥ Ket.zero (n + s)) (y ++ t)‖ ^ 2 *
          (if t = 0#s then (1 : ℝ) else 0) =
      ∑ y : BitVec n,
        ‖(unitaryOfGates (qpeZeroCircuit n s ctrlWalk) *ᵥ Ket.zero (n + s)) (y ++ 0#s)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (0#s)]
    · simp
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_y]
  -- Compute the exact amplitude at `(y ++ 0#s)`.
  have hamp : ∀ y : BitVec n,
      (unitaryOfGates (qpeZeroCircuit n s ctrlWalk) *ᵥ Ket.zero (n + s)) (y ++ 0#s) =
      (qpeZeroState U (2 ^ s) (ket (0#n))).ofLp y := by
    intro y
    unfold qpeZeroCircuit
    rw [unitaryOfGates_append, unitaryOfGates_append, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    set φ₁ := unitaryOfGates (hadamardPrefix (q := n + s) s (Nat.le_add_left s n)) *ᵥ Ket.zero (n + s)
    have hφ₁ : ∀ (y' : BitVec n) (t : BitVec s),
        φ₁ (y' ++ t) = if y' = 0#n then ((Real.sqrt 2 : ℂ)⁻¹) ^ s else 0 := by
      intro y' t
      dsimp only [φ₁]
      rw [unitaryOfGates_hadamardPrefix_zero]
      have hiff : (∀ j : ℕ, s ≤ j → (hj : j < n + s) → (y' ++ t)[j] = false) ↔ y' = 0#n := by
        constructor
        · intro h
          ext j hj
          have h1 := h (s + j) (Nat.le_add_right s j) (by omega)
          have hge : ¬ (s + j < s) := by omega
          rw [BitVec.getElem_append, dite_eq_right hge] at h1
          simpa [Nat.add_sub_cancel_left] using h1
        · rintro rfl j hjs hjns
          have hge : ¬ (j < s) := by omega
          rw [BitVec.getElem_append, dite_eq_right hge]
          simp
      by_cases hy' : y' = 0#n
      · rw [ite_eq_left (hiff.mpr hy'), ite_eq_left hy']
      · rw [ite_eq_right (mt hiff.mp hy'), ite_eq_right hy']
    rw [unitaryOfGates_hadamardPrefix_eval_zero s (Nat.le_add_left s n) _ (y ++ 0#s)
      (fun j hj => by rw [BitVec.getElem_append, dite_eq_left hj]; simp)]
    have hset_eq : ∀ t : BitVec s,
        setLowBits s (Nat.le_add_left s n) t (y ++ 0#s) = y ++ t := by
      intro t
      ext j hj
      by_cases hjs : j < s
      · rw [getElem_setLowBits_lt (Nat.le_add_left s n) t _ hjs, BitVec.getElem_append, dite_eq_left hjs]
      · rw [getElem_setLowBits_ge (Nat.le_add_left s n) t _ (Nat.le_of_not_lt hjs) hj,
          BitVec.getElem_append, dite_eq_right hjs, BitVec.getElem_append, dite_eq_right hjs]
    simp_rw [hset_eq, hctrl φ₁ (((Real.sqrt 2 : ℂ)⁻¹) ^ s) hφ₁ y]
    rw [← Finset.mul_sum, ← mul_assoc]
    have hinv_pow : ((Real.sqrt 2 : ℂ)⁻¹) ^ s * ((Real.sqrt 2 : ℂ)⁻¹) ^ s = (((2 ^ s : ℕ) : ℂ))⁻¹ := by
      rw [← mul_pow, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simp [inv_pow]
    rw [hinv_pow]
    -- Re-index `∑ t : BitVec s` to `∑ m ∈ Finset.range (2 ^ s)`.
    have hbij : ∑ t : BitVec s, (iterOp U t.toNat (ket (0#n))).ofLp y =
        ∑ m ∈ Finset.range (2 ^ s), (iterOp U m (ket (0#n))).ofLp y := by
      refine Finset.sum_bij (fun t _ => t.toNat)
        (fun t _ => Finset.mem_range.mpr t.isLt)
        (fun t₁ _ t₂ _ h => BitVec.eq_of_toNat_eq h)
        (fun m hm => ⟨BitVec.ofNat s m, Finset.mem_univ _, by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Finset.mem_range.mp hm)]⟩)
        (fun _ _ => rfl)
    rw [hbij]
    unfold qpeZeroState
    rw [← inner_ket_left, inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_ket_left]
  simp_rw [hamp]
  unfold qpeZeroProb
  rw [EuclideanSpace.norm_sq_eq]

/-- **Circuit-Level Montanaro Detection (Marked & Unmarked)** directly in `Crypto.Lang.Stmt`:
When `ctrlWalk` implements controlled powers of `walkOp T marked` on a tree with `root = 0#n`,
the compiled `Crypto.Lang` QPE-0 episode accepts with exact Born-rule probability `≥ 1/2` if a
marked vertex exists, and `≤ 1/4` if no vertex is marked (for `16 √(maxDepth · 2^n) ≤ 2^s`). -/
theorem val_compileQPEZeroEpisode_montanaro {R : Lang.Ctx} {n s : ℕ} (hq : 0 < n + s)
    (T : RootedTree (BitVec n)) (hroot : T.root = 0#n)
    (marked : BitVec n → Prop) [DecidablePred marked]
    (ctrlWalk : List (DirectGate (n + s)))
    (hctrl : ImplementsCtrlWalk (walkOp T marked) ctrlWalk)
    (r : R.Val) (w : Fin (n + s) → Crypto.Word) :
    let prob := Comp.val ((Comp.simulate (Oracle.withCoin (ar := Arity.empty) nofun) 0
      ((compileEpisode (R := R) (n + s) hq (qpeZeroCircuit n s ctrlWalk)).den r (w, ())) []).map
        fun res => phaseZeroIndicator n s res.1.1) (Ket.zero 0)
    ((∃ m : BitVec n, marked m) → (1 / 2 : ℝ) ≤ prob) ∧
    ((∀ x : BitVec n, ¬ marked x) →
      16 * Real.sqrt ((T.maxDepth : ℝ) * (Fintype.card (BitVec n) : ℝ)) ≤ ((2 ^ s : ℕ) : ℝ) →
      prob ≤ (1 / 4 : ℝ)) := by
  intro prob
  have hprob : prob = qpeZeroProb (walkOp T marked) (2 ^ s) (ket T.root) := by
    rw [hroot]
    exact val_compileQPEZeroEpisode_eq_qpeZeroProb hq (walkOp T marked) ctrlWalk hctrl r w
  rw [hprob]
  exact ⟨fun hm => montanaro_detect_marked T marked (by positivity) hm,
    fun hu hM => montanaro_detect_unmarked T marked hM hu⟩

end QPECircuit

/-! ## Section 2: Concrete ML-KEM-512 `< 2^500` Gate Budgets & `Minimal.QuantumProgram` Bridge -/

section MLKEM512CircuitBridge

/-- **Concrete ML-KEM-512 Binary-Split Gate Budget (`< 2^500`)**:
1. **Minkowski `w₄` regime** (`Cov ≤ 2^900`, `s = 465`, binary-split `maxDepth = 15360`,
   `maxDeg = 2`, `k = 4 * 19 = 76`): union-bound error `≤ 1 / 3` and total walk steps `< 2^490`,
   so any per-step reversible circuit of `≤ 1024` gates stays strictly below `2^500` total gates!
2. **Blichfeldt `w₄` regime** (`Cov ≤ 2^730`, `s = 380`, same binary-split parameters):
   total walk steps `< 2^405`, allowing up to `2^90` elementary `{x, h, s, t, cnot, ccx}` gates
   per walk step strictly below `2^500` total gates! -/
theorem mlkem512_binarySplit_gate_budget_lt_two_pow_500 :
    ((15360 * 2 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ (4 * 19) ≤ 1 / 3 ∧
    montanaroFindWalkSteps 15360 2 (4 * 19) (2 ^ 465) * 1024 < 2 ^ 500 ∧
    montanaroFindWalkSteps 15360 2 (4 * 19) (2 ^ 380) * 2 ^ 90 < 2 ^ 500 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := montanaroFind_error_le_third (maxDepth := 15360) (maxDeg := 2) (m := 19) (by norm_num)
    have hcast : ((15360 * 2 : ℕ) : ℝ) = (15360 : ℝ) * (2 : ℕ) := by norm_num
    rw [hcast]
    exact h
  · unfold montanaroFindWalkSteps
    calc
      15360 * 2 * (8 * (4 * 19)) * 2 ^ 465 * 1024
          = (15360 * 2 * (8 * (4 * 19)) * 1024) * 2 ^ 465 := by ring
      _ < 2 ^ 35 * 2 ^ 465 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 2 ^ 500 := by rw [← pow_add]
  · unfold montanaroFindWalkSteps
    calc
      15360 * 2 * (8 * (4 * 19)) * 2 ^ 380 * 2 ^ 90
          = (15360 * 2 * (8 * (4 * 19))) * (2 ^ 380 * 2 ^ 90) := by ring
      _ = (15360 * 2 * (8 * (4 * 19))) * 2 ^ 470 := by rw [← pow_add]
      _ < 2 ^ 30 * 2 ^ 470 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 2 ^ 500 := by rw [← pow_add]

/-- **ML-KEM-512 `< 2^500` Resource-Bounded Bridge**:
Directly wires any episodic `Crypto.Lang.Main` program whose total cost satisfies `≤ T`
(with `T ≤ 2 ^ 500`, e.g. from `mlkem512_binarySplit_gate_budget_lt_two_pow_500`) and whose
good-key (`Decodable ∧ UniqueAtBall512`) recovery probability is `≥ 2 / 3` into
`mlkem512_resourceBounded_of_good_key_den`. -/
theorem mlkem512_quantumBacktrack_resourceBounded (D T : ℕ)
    (M : Crypto.Lang.Main Arity.empty.withCoin.qsig 256 [.vec 0 .one] (mlkemFullSecretWords 2))
    (hepisodic : ∀ r w, (M.body.den r w).All fun es _ => EpisodicTrace D es)
    (hT : M.code.overhead + (Prog.wt 256 + Prog.wt 2) + M.cost Arity.empty.withCoin.prices ≤ T)
    (hT_lt : T < 2 ^ 500)
    (hden : ∀ key : Minimal.MLKEMLike.KeyCoins ⟨2, 3, 2, 10, 4⟩ 256 3329,
      MLWE.Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e) →
      UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e) →
      2 / 3 ≤ Problem.prob (A := Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329) key 0
        ((M.den (memOf key.publicKey)).map
          (Crypto.bitsOfWords (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).outLen))) :
    ∃ (program : Minimal.QuantumProgram) (Q : ℕ),
      T < 2 ^ 500 ∧
      program.Uses (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329).ar.withCoin [256, 2]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      program.SolvesAllInstancesButFraction (Minimal.MLKEMLike.keyRecovery ⟨2, 3, 2, 10, 4⟩ 256 3329)
        (told := [256, 2]) (time := T) (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) := by
  rcases mlkem512_resourceBounded_of_good_key_den D T M hepisodic hT hden with ⟨p, Q, hU, hS⟩
  exact ⟨p, Q, hT_lt, hU, hS⟩

end MLKEM512CircuitBridge

end QL.MLKEMn256.QuantumBacktrack
