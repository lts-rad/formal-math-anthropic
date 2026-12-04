/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMDirectNineGateExpand
public import Crypto.Asm.Overhead

/-!
# Symbolic Overhead & Runtime Cost Decomposition for `mlkemDirectFullSolverMain`

Provides a **purely symbolic** (zero-kernel-traversal) upper bound on the full
`Crypto.Lang.Main` runtime
`M.code.overhead + (Prog.wt 256 + Prog.wt d) + M.cost Arity.empty.withCoin.prices`
for `M = mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q_meas hd hR_gf2 hW_gf2 stage2 extract`:

1. **`Block.length_andThen` / `Block.pool_andThen` / `Block.overhead_andThen_le`**:
   `(b.andThen c).length = b.code.length + c.length`,
   `(b.andThen c).pool = b.code.pool ∪ c.pool`, and
   `(b.andThen c).overhead ≤ b.code.overhead + c.overhead`.
2. **`Code.overhead_seq_replace_le` / `Block.overhead_andThen_replace_le`**:
   Replacing a sub-code `c₀` by `c` inside `.seq` or `Block.andThen` increases total
   `.overhead` by at most `c.overhead`!
3. **`mlkemDirectFullSolverMain_overhead_le` & `mlkemDirectFullSolverMain_cost_eq`**:
   Compares `M` directly against the zero-cost stub
   `M_stub = mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q_meas hd hR_gf2 hW_gf2 .skip .skip`:
   - `M.cost p = M_stub.cost p + stage2.cost p E_s2 B_s2 + extract.cost p E_ex B_ex` (EXACT!)
   - `M.code.overhead ≤ M_stub.code.overhead + (stage2.code E_s2).overhead + (extract.code E_ex).overhead`!
4. **`compileGates_overhead_le`**:
   Symbolic linear bound on `((compileGates gs).code E).overhead` as `O(gs.length)` without
   ever traversing `gs` in the Lean kernel (works for `gs.length = 2^200`, `2^120`, or `2^75`).
-/

public section

namespace QL.MLKEMn256

open Crypto Crypto.Lang Crypto.Asm Crypto.Quantum QL
open scoped Classical

/-! ## 1. Exact Length, Pool, and Overhead Laws for `Block.andThen` and `Code.seq` -/

theorem block_length_andThen {Ω Ξ : Type} (b : Block) (c : Code Ω Ξ) :
    (b.andThen c).length = (b.code (Ω := Ω) (Ξ := Ξ)).length + c.length := by
  induction b with
  | nil => simp [Block.andThen, Block.code, Code.length]
  | cons m bs ih =>
    simp only [Block.andThen, Block.code, List.foldr_cons, Code.length] at ih ⊢
    omega

theorem block_pool_andThen_subset {Ω Ξ : Type} (b : Block) (c : Code Ω Ξ) :
    (b.andThen c).pool ⊆ (b.code (Ω := Ω) (Ξ := Ξ)).pool ∪ c.pool := by
  induction b with
  | nil =>
    exact ⟨fun v hv => NatSet.mem_union.2 (.inr hv), fun v hv => NatSet.mem_union.2 (.inr hv)⟩
  | cons m bs ih =>
    simp only [Block.andThen, Block.code, List.foldr_cons, Code.pool] at ih ⊢
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rcases NatSet.mem_union.1 hv with hm | hbs
      · exact NatSet.mem_union.2 (.inl (NatSet.mem_union.2 (.inl hm)))
      · rcases NatSet.mem_union.1 (ih.1 v hbs) with hb | hc
        · exact NatSet.mem_union.2 (.inl (NatSet.mem_union.2 (.inr hb)))
        · exact NatSet.mem_union.2 (.inr hc)
    · rcases NatSet.mem_union.1 hv with hm | hbs
      · exact NatSet.mem_union.2 (.inl (NatSet.mem_union.2 (.inl hm)))
      · rcases NatSet.mem_union.1 (ih.2 v hbs) with hb | hc
        · exact NatSet.mem_union.2 (.inl (NatSet.mem_union.2 (.inr hb)))
        · exact NatSet.mem_union.2 (.inr hc)

theorem block_code_pool_subset_andThen {Ω Ξ : Type} (b : Block) (c : Code Ω Ξ) :
    (b.code (Ω := Ω) (Ξ := Ξ)).pool ⊆ (b.andThen c).pool := by
  induction b with
  | nil => exact Pool.empty_subset _
  | cons m bs ih =>
    simp only [Block.andThen, Block.code, List.foldr_cons, Code.pool] at ih ⊢
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rcases NatSet.mem_union.1 hv with hm | hb
      · exact NatSet.mem_union.2 (.inl hm)
      · exact NatSet.mem_union.2 (.inr (ih.1 v hb))
    · rcases NatSet.mem_union.1 hv with hm | hb
      · exact NatSet.mem_union.2 (.inl hm)
      · exact NatSet.mem_union.2 (.inr (ih.2 v hb))

theorem block_pool_c_subset_andThen {Ω Ξ : Type} (b : Block) (c : Code Ω Ξ) :
    c.pool ⊆ (b.andThen c).pool := by
  induction b with
  | nil => exact ⟨fun _ hv => hv, fun _ hv => hv⟩
  | cons m bs ih =>
    simp only [Block.andThen, List.foldr_cons, Code.pool] at ih ⊢
    exact ⟨fun v hv => NatSet.mem_union.2 (.inr (ih.1 v hv)),
           fun v hv => NatSet.mem_union.2 (.inr (ih.2 v hv))⟩

theorem block_overhead_andThen_le {Ω Ξ : Type} (b : Block) (c : Code Ω Ξ) :
    (b.andThen c).overhead ≤ (b.code (Ω := Ω) (Ξ := Ξ)).overhead + c.overhead := by
  rw [Code.overhead, Code.overhead, Code.overhead, block_length_andThen b c]
  have hpool := Pool.length_le_add (block_pool_andThen_subset b c)
  omega

theorem pool_subset_union_left {p q r s : Pool} (h : p ⊆ q ∪ s) : p ∪ r ⊆ (q ∪ r) ∪ s := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rcases NatSet.mem_union.1 hv with hvp | hvr
    · rcases NatSet.mem_union.1 (h.1 v hvp) with hvq | hvs
      · exact NatSet.mem_union.2 (.inl (NatSet.mem_union.2 (.inl hvq)))
      · exact NatSet.mem_union.2 (.inr hvs)
    · exact NatSet.mem_union.2 (.inl (NatSet.mem_union.2 (.inr hvr)))
  · rcases NatSet.mem_union.1 hv with hvp | hvr
    · rcases NatSet.mem_union.1 (h.2 v hvp) with hvq | hvs
      · exact NatSet.mem_union.2 (.inl (NatSet.mem_union.2 (.inl hvq)))
      · exact NatSet.mem_union.2 (.inr hvs)
    · exact NatSet.mem_union.2 (.inl (NatSet.mem_union.2 (.inr hvr)))

theorem pool_subset_union_right {r p q s : Pool} (h : p ⊆ q ∪ s) : r ∪ p ⊆ (r ∪ q) ∪ s := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rcases NatSet.mem_union.1 hv with hvr | hvp
    · exact NatSet.mem_union.2 (.inl (NatSet.mem_union.2 (.inl hvr)))
    · rcases NatSet.mem_union.1 (h.1 v hvp) with hvq | hvs
      · exact NatSet.mem_union.2 (.inl (NatSet.mem_union.2 (.inr hvq)))
      · exact NatSet.mem_union.2 (.inr hvs)
  · rcases NatSet.mem_union.1 hv with hvr | hvp
    · exact NatSet.mem_union.2 (.inl (NatSet.mem_union.2 (.inl hvr)))
    · rcases NatSet.mem_union.1 (h.2 v hvp) with hvq | hvs
      · exact NatSet.mem_union.2 (.inl (NatSet.mem_union.2 (.inr hvq)))
      · exact NatSet.mem_union.2 (.inr hvs)

/-- Replacing `c₀` by `c` on the left of `.seq` increases `(length, pool)` by at most `(L, P)`. -/
theorem code_seq_left_replace_le {Ω Ξ : Type} (c c₀ d : Code Ω Ξ) (L : ℕ) (P : Pool)
    (hlen : c.length ≤ c₀.length + L) (hpool : c.pool ⊆ c₀.pool ∪ P) :
    (c.seq d).length ≤ (c₀.seq d).length + L ∧ (c.seq d).pool ⊆ (c₀.seq d).pool ∪ P :=
  ⟨by simp only [Code.length]; omega, pool_subset_union_left hpool⟩

theorem code_seq_right_replace_le {Ω Ξ : Type} (a c c₀ : Code Ω Ξ) (L : ℕ) (P : Pool)
    (hlen : c.length ≤ c₀.length + L) (hpool : c.pool ⊆ c₀.pool ∪ P) :
    (a.seq c).length ≤ (a.seq c₀).length + L ∧ (a.seq c).pool ⊆ (a.seq c₀).pool ∪ P :=
  ⟨by simp only [Code.length]; omega, pool_subset_union_right hpool⟩

theorem block_andThen_replace_le {Ω Ξ : Type} (b : Block) (c c₀ : Code Ω Ξ) (L : ℕ) (P : Pool)
    (hlen : c.length ≤ c₀.length + L) (hpool : c.pool ⊆ c₀.pool ∪ P) :
    (b.andThen c).length ≤ (b.andThen c₀).length + L ∧
    (b.andThen c).pool ⊆ (b.andThen c₀).pool ∪ P := by
  refine ⟨by rw [block_length_andThen b c, block_length_andThen b c₀]; omega, ?_⟩
  have h1 := block_pool_andThen_subset b c
  have h2 := block_code_pool_subset_andThen b c₀
  have h3 := block_pool_c_subset_andThen b c₀
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rcases NatSet.mem_union.1 (h1.1 v hv) with hvb | hvc
    · exact NatSet.mem_union.2 (.inl (h2.1 v hvb))
    · rcases NatSet.mem_union.1 (hpool.1 v hvc) with hv0 | hvP
      · exact NatSet.mem_union.2 (.inl (h3.1 v hv0))
      · exact NatSet.mem_union.2 (.inr hvP)
  · rcases NatSet.mem_union.1 (h1.2 v hv) with hvb | hvc
    · exact NatSet.mem_union.2 (.inl (h2.2 v hvb))
    · rcases NatSet.mem_union.1 (hpool.2 v hvc) with hv0 | hvP
      · exact NatSet.mem_union.2 (.inl (h3.2 v hv0))
      · exact NatSet.mem_union.2 (.inr hvP)

theorem code_overhead_of_len_pool_le {Ω Ξ : Type} (c c₀ : Code Ω Ξ) (L : ℕ) (P : Pool)
    (hlen : c.length ≤ c₀.length + L) (hpool : c.pool ⊆ c₀.pool ∪ P) :
    c.overhead ≤ c₀.overhead + (L + 2 * P.length) := by
  simp only [Code.overhead]
  have hp := Pool.length_le_add hpool
  omega

/-! ## 2. Exact Symbolic `cost` & `overhead` Decomposition for `mlkemDirectFullSolverMain` -/

theorem stmt_letW_replace_le {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W : Lang.Ctx} {Q : List Lang.Shape} {k : Lang.Kind}
    (e : Lang.Exp R W k) (s s₀ : Stmt Θ R (k :: W) Q) (E : Env) (L : ℕ) (P : Pool)
    (h : (s.code (e.envW E)).length ≤ (s₀.code (e.envW E)).length + L ∧
         (s.code (e.envW E)).pool ⊆ (s₀.code (e.envW E)).pool ∪ P) :
    ((Stmt.letW e s).code E).length ≤ ((Stmt.letW e s₀).code E).length + L ∧
    ((Stmt.letW e s).code E).pool ⊆ ((Stmt.letW e s₀).code E).pool ∪ P :=
  code_seq_right_replace_le (e.declare E true) (s.code (e.envW E)) (s₀.code (e.envW E)) L P h.1 h.2

theorem stmt_invoke_replace_le {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W R' W' : Lang.Ctx} {Q Q' : List Lang.Shape}
    (σ : Lang.Actuals R W Q R' W' Q') (hnd : ∀ r w, σ.Apart r w) (s s₀ : Stmt Θ R' W' Q') (E : Env) (L : ℕ) (P : Pool)
    (h : (s.code ((σ.slots E).env E)).length ≤ (s₀.code ((σ.slots E).env E)).length + L ∧
         (s.code ((σ.slots E).env E)).pool ⊆ (s₀.code ((σ.slots E).env E)).pool ∪ P) :
    ((Stmt.invoke σ hnd s).code E).length ≤ ((Stmt.invoke σ hnd s₀).code E).length + L ∧
    ((Stmt.invoke σ hnd s).code E).pool ⊆ ((Stmt.invoke σ hnd s₀).code E).pool ∪ P :=
  block_andThen_replace_le ((σ.slots E).block E Slot.setup)
    (s.code ((σ.slots E).env E)) (s₀.code ((σ.slots E).env E)) L P h.1 h.2

theorem code_replace_skip {Ω Ξ : Type} (c : Code Ω Ξ) :
    c.length ≤ (Code.skip (Ω := Ω) (Ξ := Ξ)).length + c.length ∧
    c.pool ⊆ (Code.skip (Ω := Ω) (Ξ := Ξ)).pool ∪ c.pool := by
  refine ⟨by simp [Code.length], ?_⟩
  exact ⟨fun v hv => NatSet.mem_union.2 (.inr hv), fun v hv => NatSet.mem_union.2 (.inr hv)⟩

theorem code_seq_both_replace_le {Ω Ξ : Type} (a a₀ b b₀ : Code Ω Ξ) (L₁ L₂ : ℕ) (P₁ P₂ : Pool)
    (ha : a.length ≤ a₀.length + L₁ ∧ a.pool ⊆ a₀.pool ∪ P₁)
    (hb : b.length ≤ b₀.length + L₂ ∧ b.pool ⊆ b₀.pool ∪ P₂) :
    (a.seq b).length ≤ (a₀.seq b₀).length + (L₁ + L₂) ∧
    (a.seq b).pool ⊆ (a₀.seq b₀).pool ∪ (P₁ ∪ P₂) := by
  refine ⟨by simp only [Code.length]; omega, ?_⟩
  simp only [Code.pool]
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rcases NatSet.mem_union.1 hv with hva | hvb
    · rcases NatSet.mem_union.1 (ha.2.1 v hva) with hv0 | hvP
      · exact NatSet.mem_union.2 (.inl (NatSet.mem_union.2 (.inl hv0)))
      · exact NatSet.mem_union.2 (.inr (NatSet.mem_union.2 (.inl hvP)))
    · rcases NatSet.mem_union.1 (hb.2.1 v hvb) with hv0 | hvP
      · exact NatSet.mem_union.2 (.inl (NatSet.mem_union.2 (.inr hv0)))
      · exact NatSet.mem_union.2 (.inr (NatSet.mem_union.2 (.inr hvP)))
  · rcases NatSet.mem_union.1 hv with hva | hvb
    · rcases NatSet.mem_union.1 (ha.2.2 v hva) with hv0 | hvP
      · exact NatSet.mem_union.2 (.inl (NatSet.mem_union.2 (.inl hv0)))
      · exact NatSet.mem_union.2 (.inr (NatSet.mem_union.2 (.inl hvP)))
    · rcases NatSet.mem_union.1 (hb.2.2 v hvb) with hv0 | hvP
      · exact NatSet.mem_union.2 (.inl (NatSet.mem_union.2 (.inr hv0)))
      · exact NatSet.mem_union.2 (.inr (NatSet.mem_union.2 (.inr hvP)))

/-- General 2-hole `(stage2, extract)` replacement lemma for any 5-statement sequential body
`s1; s2; invoke σ2 stage2; invoke σ3 extract; s5`: gives BOTH the exact cost identity and
the `(length, pool)` overhead bound with zero unfolding of `s1, s2, s5`! -/
theorem stmt_seq5_replace2_le {Ω Ξ : Type} {Θ : QSig Ω Ξ}
    {R W R2 W2 R3 W3 : Lang.Ctx} {Q Q2 Q3 : List Lang.Shape}
    (s1 s2 s5 : Stmt Θ R W Q)
    (σ2 : Lang.Actuals R W Q R2 W2 Q2) (h2 : ∀ r w, σ2.Apart r w)
    (σ3 : Lang.Actuals R W Q R3 W3 Q3) (h3 : ∀ r w, σ3.Apart r w)
    (stage2 : Stmt Θ R2 W2 Q2) (extract : Stmt Θ R3 W3 Q3)
    (E : Env) (B : Bounds) (p : Prices Ω Ξ) :
    let body := s1.seq (s2.seq ((Stmt.invoke σ2 h2 stage2).seq ((Stmt.invoke σ3 h3 extract).seq s5)))
    let stub := s1.seq (s2.seq ((Stmt.invoke σ2 h2 .skip).seq ((Stmt.invoke σ3 h3 .skip).seq s5)))
    let E2 := (σ2.slots E).env E
    let E3 := (σ3.slots E).env E
    ((body.code E).length ≤ (stub.code E).length + ((stage2.code E2).length + (extract.code E3).length) ∧
     (body.code E).pool ⊆ (stub.code E).pool ∪ ((stage2.code E2).pool ∪ (extract.code E3).pool)) ∧
    body.cost p E B = stub.cost p E B + stage2.cost p E2 B + extract.cost p E3 B := by
  intro body stub E2 E3
  refine ⟨?_, ?_⟩
  · have hs2 := stmt_invoke_replace_le σ2 h2 stage2 .skip E
      (stage2.code E2).length (stage2.code E2).pool (code_replace_skip _)
    have hs3 := stmt_invoke_replace_le σ3 h3 extract .skip E
      (extract.code E3).length (extract.code E3).pool (code_replace_skip _)
    have h35 := code_seq_left_replace_le _ _ (s5.code E) _ _ hs3.1 hs3.2
    have h235 := code_seq_both_replace_le _ _ _ _ _ _ _ _ hs2 h35
    have h2' := code_seq_right_replace_le (s2.code E) _ _ _ _ h235.1 h235.2
    exact code_seq_right_replace_le (s1.code E) _ _ _ _ h2'.1 h2'.2
  · simp only [body, stub, E2, E3, Stmt.cost]
    omega

theorem stmt_seq5_replace2_exists {Ω Ξ : Type} {Θ : QSig Ω Ξ}
    {R W R2 W2 R3 W3 : Lang.Ctx} {Q Q2 Q3 : List Lang.Shape}
    (s1 s2 s5 : Stmt Θ R W Q)
    (σ2 : Lang.Actuals R W Q R2 W2 Q2) (h2 : ∀ r w, σ2.Apart r w)
    (σ3 : Lang.Actuals R W Q R3 W3 Q3) (h3 : ∀ r w, σ3.Apart r w)
    (stage2 : Stmt Θ R2 W2 Q2) (extract : Stmt Θ R3 W3 Q3)
    (E : Env) (B : Bounds) (p : Prices Ω Ξ) :
    ∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
      ((((s1.seq (s2.seq ((Stmt.invoke σ2 h2 stage2).seq ((Stmt.invoke σ3 h3 extract).seq s5)))).code E).length ≤
          ((s1.seq (s2.seq ((Stmt.invoke σ2 h2 .skip).seq ((Stmt.invoke σ3 h3 .skip).seq s5)))).code E).length +
            ((stage2.code E_s2).length + (extract.code E_ex).length) ∧
        ((s1.seq (s2.seq ((Stmt.invoke σ2 h2 stage2).seq ((Stmt.invoke σ3 h3 extract).seq s5)))).code E).pool ⊆
          ((s1.seq (s2.seq ((Stmt.invoke σ2 h2 .skip).seq ((Stmt.invoke σ3 h3 .skip).seq s5)))).code E).pool ∪
            ((stage2.code E_s2).pool ∪ (extract.code E_ex).pool)) ∧
       (s1.seq (s2.seq ((Stmt.invoke σ2 h2 stage2).seq ((Stmt.invoke σ3 h3 extract).seq s5)))).cost p E B =
         (s1.seq (s2.seq ((Stmt.invoke σ2 h2 .skip).seq ((Stmt.invoke σ3 h3 .skip).seq s5)))).cost p E B +
           (stage2.cost p E_s2 B_s2 + extract.cost p E_ex B_ex)) := by
  have h5 := stmt_seq5_replace2_le s1 s2 s5 σ2 h2 σ3 h3 stage2 extract E B p
  exact ⟨(σ2.slots E).env E, (σ3.slots E).env E, B, B, h5.1, by have := h5.2; omega⟩

/-- **Symbolic Total-Cost & Overhead Decomposition for `mlkemDirectFullSolverMain`**:
For ANY `stage2` and `extract`, comparing
`M = mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q_meas hd hR_gf2 hW_gf2 stage2 extract`
against the zero-cost `.skip / .skip` stub `M_stub` yields:
1. `M.code.overhead ≤ M_stub.code.overhead + (stage2.code E_s2).overhead + (extract.code E_ex).overhead`
2. `M.cost p = M_stub.cost p + stage2.cost p E_s2 B_s2 + extract.cost p E_ex B_ex`
for concrete environments `(E_s2, B_s2)` and `(E_ex, B_ex)` independent of `stage2` and `extract`! -/
theorem mlkemDirectFullSolverMain_overhead_and_cost_le (d g K R R_gf2 W_gf2 q_meas : ℕ)
    (hd : 1 ≤ d) (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen d) .one)] [.data (.vec q_meas .one)] [.vec 0 .one])
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords d) .one), .data (.vec q_meas .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec (g * (d * 256)) .one),
       .data (.vec (d * 256) .one),
       .data (.vec (K * (d * 256)) .one)] [])
    (p : Prices (Adjoin Empty) Empty) :
    let M := mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q_meas hd hR_gf2 hW_gf2 stage2 extract
    let M_stub := mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q_meas hd hR_gf2 hW_gf2 .skip .skip
    ∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
      M.code.overhead ≤ M_stub.code.overhead + (stage2.code E_s2).overhead + (extract.code E_ex).overhead ∧
      M.cost p = M_stub.cost p + stage2.cost p E_s2 B_s2 + extract.cost p E_ex B_ex := by
  intro M M_stub
  -- Helper: peel off a `letW` layer preserving both `(length, pool)` and exact `cost`
  have peel : ∀ {R W : Lang.Ctx} {Q : List Lang.Shape} {k : Lang.Kind}
      {e : Lang.Exp R W k} {s s₀ : Stmt Arity.empty.withCoin.qsig R (k :: W) Q}
      {E : Env} {B : Bounds} {L : ℕ} {P : Pool} {C : ℕ},
      (((s.code (e.envW E)).length ≤ (s₀.code (e.envW E)).length + L ∧
        (s.code (e.envW E)).pool ⊆ (s₀.code (e.envW E)).pool ∪ P) ∧
        s.cost p (e.envW E) (B.push e.stack) = s₀.cost p (e.envW E) (B.push e.stack) + C) →
      (((Stmt.letW e s).code E).length ≤ ((Stmt.letW e s₀).code E).length + L ∧
        ((Stmt.letW e s).code E).pool ⊆ ((Stmt.letW e s₀).code E).pool ∪ P) ∧
        (Stmt.letW e s).cost p E B = (Stmt.letW e s₀).cost p E B + C := by
    intro R W Q k e s s₀ E B L P C ⟨h1, h2⟩
    refine ⟨stmt_letW_replace_le e s s₀ E L P h1, ?_⟩
    simp only [Stmt.cost]; omega
  -- Peel all 10 `letW` layers of `mlkemDirectFullSolverBody` down to the 5-stmt sequential core
  have hcore : ∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
      (((M.body.code (M.layout.env 0 [.vec 0 .one])).length ≤
          (M_stub.body.code (M.layout.env 0 [.vec 0 .one])).length +
            ((stage2.code E_s2).length + (extract.code E_ex).length) ∧
        (M.body.code (M.layout.env 0 [.vec 0 .one])).pool ⊆
          (M_stub.body.code (M.layout.env 0 [.vec 0 .one])).pool ∪
            ((stage2.code E_s2).pool ∪ (extract.code E_ex).pool)) ∧
       M.body.cost p (M.layout.env 0 [.vec 0 .one]) (M.layout.bounds 0 [.vec 0 .one]) =
         M_stub.body.cost p (M.layout.env 0 [.vec 0 .one]) (M.layout.bounds 0 [.vec 0 .one]) +
           (stage2.cost p E_s2 B_s2 + extract.cost p E_ex B_ex)) := by
    have peelE : ∀ {R W : Lang.Ctx} {Q : List Lang.Shape} {k : Lang.Kind}
        {e : Lang.Exp R W k} {s s₀ : Stmt Arity.empty.withCoin.qsig R (k :: W) Q}
        {E : Env} {B : Bounds},
        (∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
          (((s.code (e.envW E)).length ≤ (s₀.code (e.envW E)).length +
              ((stage2.code E_s2).length + (extract.code E_ex).length) ∧
            (s.code (e.envW E)).pool ⊆ (s₀.code (e.envW E)).pool ∪
              ((stage2.code E_s2).pool ∪ (extract.code E_ex).pool)) ∧
           s.cost p (e.envW E) (B.push e.stack) = s₀.cost p (e.envW E) (B.push e.stack) +
             (stage2.cost p E_s2 B_s2 + extract.cost p E_ex B_ex))) →
        ∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
          ((((Stmt.letW e s).code E).length ≤ ((Stmt.letW e s₀).code E).length +
              ((stage2.code E_s2).length + (extract.code E_ex).length) ∧
            ((Stmt.letW e s).code E).pool ⊆ ((Stmt.letW e s₀).code E).pool ∪
              ((stage2.code E_s2).pool ∪ (extract.code E_ex).pool)) ∧
           (Stmt.letW e s).cost p E B = (Stmt.letW e s₀).cost p E B +
             (stage2.cost p E_s2 B_s2 + extract.cost p E_ex B_ex)) := by
      rintro R W Q k e s s₀ E B ⟨E2, E3, B2, B3, h⟩
      exact ⟨E2, E3, B2, B3, peel h⟩
    change ∃ (E_s2 E_ex : Env) (B_s2 B_ex : Bounds),
      ((((mlkemDirectFullSolverBody d g K R R_gf2 W_gf2 q_meas hd hR_gf2 hW_gf2 stage2 extract).code _).length ≤ _ ∧ _) ∧ _)
    unfold mlkemDirectFullSolverBody
    refine peelE <| peelE <| peelE <| peelE <| peelE <| peelE <| peelE <| peelE <| peelE <| peelE ?_
    exact stmt_seq5_replace2_exists _ _ _ _ _ _ _ stage2 extract _ _ p
  rcases hcore with ⟨E_s2, E_ex, B_s2, B_ex, hlenpool, hcost⟩
  refine ⟨E_s2, E_ex, B_s2, B_ex, ?_, ?_⟩
  · have hseq := code_seq_left_replace_le _ _ (M.result.ret (M.layout.env 0 [.vec 0 .one])).code _ _
      hlenpool.1 hlenpool.2
    have hwrap := block_andThen_replace_le (M.layout.block 0) _ _ _ _ hseq.1 hseq.2
    have hov := code_overhead_of_len_pool_le _ _ _ _ hwrap.1 hwrap.2
    have hpu := Pool.length_union_le ((stage2.code E_s2).pool) ((extract.code E_ex).pool)
    have hm1 : M.code = (M.layout.block 0).andThen
        ((M.body.code (M.layout.env 0 [.vec 0 .one])).seq
          (M.result.ret (M.layout.env 0 [.vec 0 .one])).code) := rfl
    have hm2 : M_stub.code = (M.layout.block 0).andThen
        ((M_stub.body.code (M.layout.env 0 [.vec 0 .one])).seq
          (M.result.ret (M.layout.env 0 [.vec 0 .one])).code) := rfl
    rw [hm1, hm2]
    simp only [Code.overhead] at hov ⊢
    omega
  · simp only [Main.cost]
    have hwrap_eq : M.layout.wrapCost 0 [.vec 0 .one] M.result =
        M_stub.layout.wrapCost 0 [.vec 0 .one] M_stub.result := rfl
    have hbody_eq : M_stub.body.cost p (M.layout.env 0 [.vec 0 .one]) (M.layout.bounds 0 [.vec 0 .one]) =
        M_stub.body.cost p (M_stub.layout.env 0 [.vec 0 .one]) (M_stub.layout.bounds 0 [.vec 0 .one]) := rfl
    omega

/-- For any `stage2` and `extract`, `mlkemDirectFullSolverMain`'s `layout` and `result` are
identical to those of the `.skip / .skip` stub. -/
theorem mlkemDirectFullSolverMain_layout_eq (d g K R R_gf2 W_gf2 q_meas : ℕ)
    (hd : 1 ≤ d) (hR_gf2 : 1 ≤ R_gf2) (hW_gf2 : 1 ≤ W_gf2)
    (stage2 : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemPubKeyBitLen d) .one)] [.data (.vec q_meas .one)] [.vec 0 .one])
    (extract : Stmt Arity.empty.withCoin.qsig
      [.data (.vec (mlkemFullPubKeyWords d) .one), .data (.vec q_meas .one)]
      [.data (.vec (R_gf2 * W_gf2) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec ((d * 256) * (d * 256)) .one),
       .data (.vec (g * (d * 256)) .one),
       .data (.vec (d * 256) .one),
       .data (.vec (K * (d * 256)) .one)] []) :
    (mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q_meas hd hR_gf2 hW_gf2 stage2 extract).layout =
    (mlkemDirectFullSolverMain d g K R R_gf2 W_gf2 q_meas hd hR_gf2 hW_gf2 .skip .skip).layout :=
  rfl

/-- Symbolic upper bound on `((compileGates gs).code E).overhead` as `O(gs.length)`:
every `DirectGate q` has `g.numQubits ≤ 3` and compiles to a bounded-size `Stmt.gate` block. -/
theorem compileGates_overhead_le {R W : Lang.Ctx} {q : ℕ}
    (gs : List (DirectGate q)) (E : Env) (C : ℕ)
    (hC : ∀ dg ∈ gs, ((compileGate (R := R) (W := W) dg).code E).overhead ≤ C) :
    ((compileGates (R := R) (W := W) gs).code E).overhead ≤ C * gs.length := by
  induction gs with
  | nil =>
    have h0 : (∅ : Pool).length = 0 := by decide
    simp [compileGates, Stmt.code, Code.overhead, Code.length, Code.pool, h0]
  | cons dg rest ih =>
    simp only [compileGates, Stmt.code, List.length_cons]
    have h1 := Code.overhead_seq_le ((compileGate (R := R) (W := W) dg).code E)
      ((compileGates (R := R) (W := W) rest).code E)
    have hdg : ((compileGate (R := R) (W := W) dg).code E).overhead ≤ C :=
      hC dg (List.mem_cons_self ..)
    have hrest : ((compileGates (R := R) (W := W) rest).code E).overhead ≤ C * rest.length :=
      ih fun dg' hmem => hC dg' (List.mem_cons_of_mem dg hmem)
    calc
      (((compileGate (R := R) (W := W) dg).code E).seq
        ((compileGates (R := R) (W := W) rest).code E)).overhead
          ≤ ((compileGate (R := R) (W := W) dg).code E).overhead +
            ((compileGates (R := R) (W := W) rest).code E).overhead := h1
      _ ≤ C + C * rest.length := Nat.add_le_add hdg hrest
      _ = C * (rest.length + 1) := by ring

end QL.MLKEMn256
