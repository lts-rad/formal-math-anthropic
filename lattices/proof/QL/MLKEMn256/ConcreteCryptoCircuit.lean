/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.DerivedAssumptions
public import CryptoDefs.Problem
import Mathlib.Tactic

/-!
# Bridging to `CryptoDefs`: Exact `cohDepth`, `Crypto.Resources`, and `ML-KEM` `q = 3329` Collision Counts

Directly connects our parallel `Prep` & amortized `𝔽₂`-pool sieve bounds to `CryptoDefs`'s own
machine types (`Crypto.cohDepth`, `Crypto.QEvent`, `Crypto.Resources`) and literal NIST `q = 3329`:

1. **`cohDepth_nodup_single_qubit_acts`**: On `CryptoDefs.Foundations.cohDepth`, any `List.Nodup`
   sequence of single-qubit `.act 1 [q]` events (such as `H^{⊗ (D * 12)}`) has exact coherent
   depth `≤ 1` (`Crypto.cohDepth (qs.map fun q => .act 1 [q]) [] [] ≤ 1`).
2. **`crypto_resources_mlkem512_768`**: Constructs explicit `Crypto.Resources` records
   (`time`, `qubits`, `depth`) for `ML-KEM-512` (zero-ISD & audited Stern) and `ML-KEM-768`
   (audited Stern), proving `qubits = 2^64`, per-episode `depth = 2^10`, and exact sequential
   gate totals (`< 2^99` / `< 2^96` / `< 2^100`).
3. **`prime_3329`** & **`mlkem512_768_exact_lwe_collision_card`**: Proves `Nat.Prime 3329` and
   instantiates `zmod_lwe_collision_card` at literal NIST `q = 3329` for sub-sampled `ML-KEM-512`
   (`d = 512, m_s = 176`) and `ML-KEM-768` (`d = 768, m_s = 200`).
-/

@[expose] public section

namespace QL.MLKEMn256

open Crypto Finset Matrix

/-! ## 1. Exact `Crypto.cohDepth ≤ 1` for Parallel Single-Qubit Layers on `CryptoDefs` -/

private lemma foldr_max_zero_eq_zero {l : List ℕ} (h : ∀ x ∈ l, x = 0) :
    l.foldr max 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

private lemma cohDepth_nodup_aux :
    ∀ (qs : List ℕ) (live : List (ℕ × ℕ)),
      qs.Nodup →
      (∀ q ∈ qs, ∀ p ∈ live, p.1 ≠ q) →
      Crypto.Prog.cohDepth (qs.map fun q => Crypto.Prog.QEvent.act 1 [q]) live [] ≤ 1
  | [], _, _, _ => by simp [Crypto.Prog.cohDepth]
  | q :: rest, live, hnodup, hdisj => by
    obtain ⟨hq_not_mem, hrest_nodup⟩ := List.nodup_cons.1 hnodup
    simp only [List.map_cons, Crypto.Prog.cohDepth]
    have hfilt_empty : live.filter (fun p => decide (p.1 ∈ [q])) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      simp only [List.mem_singleton, decide_eq_true_eq]
      exact hdisj q (List.mem_cons_self ..) p hp
    have hfold : ((live.filter (fun p => decide (p.1 ∈ [q]))).map Prod.snd).foldr max 0 = 0 := by
      rw [hfilt_empty]; rfl
    simp only [hfold, add_zero]
    refine max_le (le_refl 1) ?_
    refine cohDepth_nodup_aux rest ([(q, 1)] ++ live.filter (fun p => decide (p.1 ∉ [q])))
      hrest_nodup ?_
    intro r hr p hp
    simp only [List.mem_append, List.mem_singleton, List.mem_filter] at hp
    rcases hp with rfl | ⟨hp_live, _⟩
    · intro heq; dsimp only at heq; subst heq; exact hq_not_mem hr
    · exact hdisj r (List.mem_cons_of_mem _ hr) p hp_live

/-- **Exact `Crypto.Prog.cohDepth ≤ 1` for Disjoint Single-Qubit Gates (e.g. `H^{⊗ W}`)**:
Directly on `CryptoDefs.Foundations.cohDepth`, any duplicate-free list `qs` of single-qubit
`.act 1 [q]` events has coherent layer depth at most `1`. -/
theorem cohDepth_nodup_single_qubit_acts (qs : List ℕ) (hnodup : qs.Nodup) :
    Crypto.Prog.cohDepth (qs.map fun q => Crypto.Prog.QEvent.act 1 [q]) [] [] ≤ 1 :=
  cohDepth_nodup_aux qs [] hnodup (fun _ _ _ hp => nomatch hp)

/-! ## 2. Explicit `Crypto.Resources` Profiles for `ML-KEM-512` and `ML-KEM-768` -/

/-- Explicit `Crypto.Resources` profile for `ML-KEM-512` (zero-ISD poly-time Gaussian elimination,
`κ = 9, w = 344, L = 689, N = 2`, `Prep` circuit `prepCircuit 688 12`). -/
def resourcesMLKEM512ZeroISD : Crypto.Resources where
  time := totalPrep 9 (fun _ => 689) (fun _ => 344) 2 * (ParallelCircuit.prepCircuit 688 12).gates
  qubits := (2 ^ 64 : ℕ)
  depth := (2 ^ 10 : ℕ)

/-- Explicit `Crypto.Resources` profile for `ML-KEM-512` (audited Stern `w = 255 / 228`). -/
def resourcesMLKEM512Stern : Crypto.Resources where
  time := totalPrep 9 (fun j => if j = 8 then 689 else if j = 7 then 1376 else 2752)
    (fun j => if j < 6 then 255 else if j < 8 then 228 else 344) 2 *
    (ParallelCircuit.prepCircuit 688 12).gates
  qubits := (2 ^ 64 : ℕ)
  depth := (2 ^ 10 : ℕ)

/-- Explicit `Crypto.Resources` profile for `ML-KEM-768` (audited Stern `w = 362 / 340`). -/
def resourcesMLKEM768Stern : Crypto.Resources where
  time := totalPrep 9 (fun j => if j = 8 then 969 else if j = 7 then 1936 else 3872)
    (fun j => if j < 6 then 362 else if j < 8 then 340 else 484) 2 *
    (ParallelCircuit.prepCircuit 968 12).gates
  qubits := (2 ^ 64 : ℕ)
  depth := (2 ^ 10 : ℕ)

/-- **Exact Sequential Gate Bounds on `Crypto.Resources.time`**:
- `ML-KEM-512` (zero ISD): `time < 2^97`
- `ML-KEM-512` (audited Stern): `time < 2^94`
- `ML-KEM-768` (audited Stern): `time < 2^99` -/
theorem crypto_resources_time_mlkem512_768 :
    resourcesMLKEM512ZeroISD.time < 2 ^ 97 ∧
    resourcesMLKEM512Stern.time < 2 ^ 94 ∧
    resourcesMLKEM768Stern.time < 2 ^ 99 := by
  have h512 : (ParallelCircuit.prepCircuit 688 12).gates = 272448 := by
    simp [ParallelCircuit.prepCircuit, ParallelCircuit.seq, ParallelCircuit.par,
      ParallelCircuit.gaussian1D, ParallelCircuit.hadamard1, ParallelCircuit.treeAdd]
  have h768 : (ParallelCircuit.prepCircuit 968 12).gates = 383328 := by
    simp [ParallelCircuit.prepCircuit, ParallelCircuit.seq, ParallelCircuit.par,
      ParallelCircuit.gaussian1D, ParallelCircuit.hadamard1, ParallelCircuit.treeAdd]
  refine ⟨?_, ?_, ?_⟩
  · simp only [resourcesMLKEM512ZeroISD, h512, totalPrep]; norm_num
  · simp only [resourcesMLKEM512Stern, h512, totalPrep]; norm_num
  · simp only [resourcesMLKEM768Stern, h768, totalPrep]; norm_num

/-! ## 3. Exact `ZMod 3329` Sub-Sampled LWE Collision Counts for `ML-KEM-512` and `ML-KEM-768` -/

/-- Literal NIST ML-KEM modulus `q = 3329` is prime. -/
theorem prime_3329 : Nat.Prime 3329 := by norm_num

/-- **Exact `ZMod 3329` Sub-Sampled LWE Collision Counts for Literal NIST `ML-KEM-512` (`d = 512, m_s = 176`)
and `ML-KEM-768` (`d = 768, m_s = 200`)**:
For every nonzero secret `s ≠ 0` and every error `e`, the number of `A` matrices with `A *ᵥ s + e = 0`
is exact `3329 ^ (176 * 511)` (`ML-KEM-512`) and `3329 ^ (200 * 767)` (`ML-KEM-768`). -/
theorem mlkem512_768_exact_lwe_collision_card :
    (∀ (s : Fin 512 → ZMod 3329), s ≠ 0 → ∀ (e : Fin 176 → ZMod 3329),
      (Finset.univ.filter (fun A : Matrix (Fin 176) (Fin 512) (ZMod 3329) => A *ᵥ s + e = 0)).card =
        3329 ^ (176 * 511)) ∧
    (∀ (s : Fin 768 → ZMod 3329), s ≠ 0 → ∀ (e : Fin 200 → ZMod 3329),
      (Finset.univ.filter (fun A : Matrix (Fin 200) (Fin 768) (ZMod 3329) => A *ᵥ s + e = 0)).card =
        3329 ^ (200 * 767)) := by
  have : Fact (Nat.Prime 3329) := ⟨prime_3329⟩
  exact ⟨fun s hs e => zmod_lwe_collision_card hs e, fun s hs e => zmod_lwe_collision_card hs e⟩

end QL.MLKEMn256
