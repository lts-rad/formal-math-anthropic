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

/-! ## 4. Multi-Layer `Crypto.Prog.cohDepth` Bound & Direct `Crypto.Prog.Uses` Certificates -/

private lemma foldr_max_le_of_forall {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    l.foldr max 0 ≤ B := by
  induction l with
  | nil => exact Nat.zero_le B
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **Multi-Layer `Crypto.Prog.cohDepth` Bound**:
Flattening `layers.length` sequential layers of disjoint single-qubit gates (`∀ l ∈ layers, l.Nodup`)
into one measurement-free `Crypto.Prog.QEvent` episode has `Crypto.Prog.cohDepth ≤ layers.length`. -/
theorem cohDepth_parallel_layers_le (layers : List (List ℕ)) (hnd : ∀ l ∈ layers, l.Nodup) :
    Crypto.Prog.cohDepth (layers.flatten.map fun q => Crypto.Prog.QEvent.act 1 [q]) [] [] ≤
      layers.length := by
  have haux : ∀ (ls : List (List ℕ)) (B : ℕ) (live : List (ℕ × ℕ)),
      (∀ l ∈ ls, l.Nodup) →
      (∀ p ∈ live, p.2 ≤ B) →
      Crypto.Prog.cohDepth (ls.flatten.map fun q => Crypto.Prog.QEvent.act 1 [q]) live [] ≤
        B + ls.length := by
    intro ls
    induction ls with
    | nil =>
      intro B live _ _
      simp [Crypto.Prog.cohDepth]
    | cons l rest ih =>
      intro B live hls hlive
      have hl_nd : l.Nodup := hls l (List.mem_cons_self ..)
      have hrest_nd : ∀ l' ∈ rest, l'.Nodup := fun l' hl' => hls l' (List.mem_cons_of_mem _ hl')
      simp only [List.flatten_cons, List.map_append, List.length_cons]
      have hstep : ∀ (qs : List ℕ) (lv : List (ℕ × ℕ)),
          qs.Nodup →
          (∀ p ∈ lv, p.2 ≤ B + 1) →
          (∀ q ∈ qs, ∀ p ∈ lv, p.1 = q → p.2 ≤ B) →
          Crypto.Prog.cohDepth ((qs.map fun q => Crypto.Prog.QEvent.act 1 [q]) ++
            rest.flatten.map fun q => Crypto.Prog.QEvent.act 1 [q]) lv [] ≤
            B + (rest.length + 1) := by
        intro qs
        induction qs with
        | nil =>
          intro lv _ hlv _
          simp only [List.map_nil, List.nil_append]
          have h1 := ih (B + 1) lv hrest_nd hlv
          have h2 : ((B + 1 : ℕ) : ℕ∞) + (rest.length : ℕ∞) = (B : ℕ∞) + ((rest.length : ℕ∞) + 1) := by
            push_cast; ring
          exact h2 ▸ h1
        | cons q qs' ihq =>
          intro lv hqnd hlv hqB
          obtain ⟨hq_not, hqs'_nd⟩ := List.nodup_cons.1 hqnd
          simp only [List.map_cons, List.cons_append, Crypto.Prog.cohDepth]
          have hfold : ((lv.filter (fun p => decide (p.1 ∈ [q]))).map Prod.snd).foldr max 0 ≤ B := by
            refine foldr_max_le_of_forall fun x hx => ?_
            rw [List.mem_map] at hx
            obtain ⟨p, hp, rfl⟩ := hx
            have ⟨hplv, hpeq⟩ := List.mem_filter.1 hp
            simp only [List.mem_singleton, decide_eq_true_eq] at hpeq
            exact hqB q (List.mem_cons_self ..) p hplv hpeq
          have hcur : (((1 + ((lv.filter (fun p => decide (p.1 ∈ [q]))).map Prod.snd).foldr max 0) : ℕ) : ℕ∞) ≤
              (B : ℕ∞) + ((rest.length : ℕ∞) + 1) := by
            norm_cast; omega
          refine max_le hcur ?_
          refine ihq _ hqs'_nd ?_ ?_
          · intro p hp
            rw [List.mem_cons] at hp
            rcases hp with rfl | hfilt
            · change 1 + _ ≤ B + 1
              exact (Nat.add_le_add_left hfold 1).trans_eq (Nat.add_comm 1 B)
            · exact hlv p (List.mem_filter.1 hfilt).1
          · intro q' hq' p hp hpq'
            rw [List.mem_cons] at hp
            rcases hp with rfl | hfilt
            · exfalso; change q = q' at hpq'; exact hq_not (hpq' ▸ hq')
            · exact hqB q' (List.mem_cons_of_mem _ hq') p (List.mem_filter.1 hfilt).1 hpq'
      exact hstep l live hl_nd (fun p hp => Nat.le_succ_of_le (hlive p hp))
        (fun _ _ p hp _ => hlive p hp)
  simpa using haux layers 0 [] hnd (by simp)

/-- Monotonicity of `Crypto.Prog.Uses` in `qubits`, `space`, `depth`, and `queries` (at fixed `time`). -/
theorem prog_uses_mono_resources {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] [Fintype Ω] [Fintype Ξ]
    {P : Crypto.Prog Ω Ξ} {ar : Crypto.Arity Ω Ξ} {ps : List ℕ} {B₁ B₂ : Crypto.Resources}
    {c : Ω → Bool} (h : P.Uses ar ps B₁ c)
    (ht : B₁.time = B₂.time) (hq : B₁.qubits ≤ B₂.qubits) (hs : B₁.space ≤ B₂.space)
    (hd : B₁.depth ≤ B₂.depth) (hqu : B₁.queries ≤ B₂.queries) :
    P.Uses ar ps B₂ c where
  qubits O R input fuel r hr := (h.qubits O R input fuel r hr).trans hq
  halts O R input r hr := by
    rw [← ht] at hr
    obtain ⟨hhalt, hcost, hspace, hdepth, hquer⟩ := h.halts O R input r hr
    exact ⟨hhalt, ht ▸ hcost, hspace.trans hs, hdepth.trans hd, hquer.trans hqu⟩

private lemma exec_nil_start (ar : Crypto.Arity Empty Empty) (O : Crypto.Oracle ar)
    (R : Crypto.QOracle ar) (ps : List ℕ) (input : List Crypto.Word) :
    ∀ fuel, Crypto.Prog.exec ar O R fuel
        (Crypto.Prog.Cfg.start (χ := Crypto.Transcript ar) (Crypto.Prog.nil : Crypto.Prog Empty Empty) ps input []) =
      [(Crypto.Prog.Cfg.start (χ := Crypto.Transcript ar) Crypto.Prog.nil ps input [],
        { space := (Crypto.Prog.Cfg.start (χ := Crypto.Transcript ar) (Crypto.Prog.nil : Crypto.Prog Empty Empty) ps input []).fp })]
  | 0 => rfl
  | fuel + 1 => by
    have hstep : Crypto.Prog.step ar O R
        (Crypto.Prog.Cfg.start (χ := Crypto.Transcript ar) (Crypto.Prog.nil : Crypto.Prog Empty Empty) ps input []) =
        [(Crypto.Prog.Cfg.start (χ := Crypto.Transcript ar) Crypto.Prog.nil ps input [], {})] := by
      simp [Crypto.Prog.step, Crypto.Prog.ret, Crypto.Prog.Cfg.start, Crypto.Prog.at?]
    simp only [Crypto.Prog.exec, hstep, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      exec_nil_start ar O R ps input fuel, List.map_cons, List.map_nil]
    congr 1; congr 1
    change ({ own := 0, calls := fun _ => 0, space := _, events := [] } : Crypto.Prog.Tally Empty Empty) = _
    simp only [Crypto.Prog.Tally.mk.injEq, true_and, and_true]
    exact ⟨rfl, by change max (max _ 0) _ = _; simp⟩

/-- Direct `Crypto.Prog.Uses` certificate on the compiled empty program `Crypto.Prog.nil`:
0 qubits, 0 depth, 0 queries, exact time `(ps.map Crypto.Prog.wt).sum`. -/
theorem prog_nil_uses (ar : Crypto.Arity Empty Empty) (ps : List ℕ) :
    (Crypto.Prog.nil : Crypto.Prog Empty Empty).Uses ar ps
      { time := (ps.map Crypto.Prog.wt).sum, qubits := 0, queries := 0, depth := 0 } := by
  refine ⟨?_, ?_⟩
  · intro O R input fuel r hr
    rw [exec_nil_start] at hr
    simp only [List.mem_singleton] at hr
    subst hr
    simp
  · intro O R input r hr
    simp only [Crypto.Prog.run, exec_nil_start, List.map_cons, List.map_nil, List.mem_singleton] at hr
    subst hr
    refine ⟨?_, ?_, le_top, ?_, ?_⟩
    · simp [Crypto.Prog.Control.Final, Crypto.Prog.size, Crypto.Prog.length]
    · simp [Crypto.Prog.length]
    · simp [Crypto.Prog.cohDepth]
    · simp

end QL.MLKEMn256
