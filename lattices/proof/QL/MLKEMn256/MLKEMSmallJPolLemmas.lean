/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.MLKEMSmallJPolFuel

/-!
# Congruence Lemmas for Memoized Kernel Evaluation of `QL.Pol`, `Nat`, and `BinaryTree.size`

Provides small, O(1)-AST congruence lemmas so that a memoized DAG evaluator can build
kernel-checked equality proofs `e = <concrete literal>` using `let`-bindings without
triggering exponential unfolding in Lean's kernel.
-/

namespace QL.MLKEMn256

open QL QL.Pol QL.MLKEMn256.PolFuel

/-! ## 1. `QL.Pol` Congruence Lemmas (via `rfl`-reducible `PolFuel` mirrors) -/

theorem pol_max_eq {p₁ p₂ L₁ L₂ L : Pol}
    (h₁ : p₁ = L₁) (h₂ : p₂ = L₂) (h : polMaxFuel L₁ L₂ = L) :
    Pol.max p₁ p₂ = L := by rw [h₁, h₂, polMax_eq_fuel, h]

theorem pol_min_eq {p₁ p₂ L₁ L₂ L : Pol}
    (h₁ : p₁ = L₁) (h₂ : p₂ = L₂) (h : Pol.min L₁ L₂ = L) :
    Pol.min p₁ p₂ = L := by rw [h₁, h₂, h]

theorem pol_pow_eq {p L₀ L : Pol} {c C : ℕ}
    (h₁ : p = L₀) (h₂ : c = C) (h : polPowFuel L₀ C = L) :
    Pol.pow p c = L := by rw [h₁, h₂, polPow_eq_fuel, h]

theorem pol_power_eq {p L₀ L : Pol} {e : Power}
    (h₁ : p = L₀) (h : polPowerFuel L₀ e = L) :
    Pol.power p e = L := by rw [h₁, polPower_eq_fuel, h]

theorem pol_lg_eq {p L₀ L : Pol}
    (h₁ : p = L₀) (h : polLgFuel L₀ = L) :
    Pol.lg p = L := by rw [h₁, polLg_eq_fuel, h]

theorem pol_sumHead_eq {p L₀ L : Pol}
    (h₁ : p = L₀) (h : polSumHeadFuel L₀ = L) :
    Pol.sumHead p = L := by rw [h₁, polSumHead_eq_fuel, h]

theorem pol_side_eq {f : Monomial → List Monomial} {p L₀ L : Pol}
    (h₁ : p = L₀) (h : polSideFuel f L₀ = L) :
    Pol.side f p = L := by rw [h₁, polSide_eq_fuel, h]

theorem pol_add_eq {p₁ p₂ L₁ L₂ L : Pol}
    (h₁ : p₁ = L₁) (h₂ : p₂ = L₂) (h : polAddFuel L₁ L₂ = L) :
    Pol.add p₁ p₂ = L := by rw [h₁, h₂, polAdd_eq_fuel, h]

theorem pol_mul_eq {p₁ p₂ L₁ L₂ L : Pol}
    (h₁ : p₁ = L₁) (h₂ : p₂ = L₂) (h : polMulFuel L₁ L₂ = L) :
    Pol.mul p₁ p₂ = L := by rw [h₁, h₂, polMul_eq_fuel, h]

theorem pol_shift_eq {p L₀ L : Pol}
    (h₁ : p = L₀) (h : Pol.shift L₀ = L) :
    Pol.shift p = L := by rw [h₁, h]

theorem pol_isOne_eq {p L₀ : Pol} {b : Bool}
    (h₁ : p = L₀) (h : Pol.isOne L₀ = b) :
    Pol.isOne p = b := by rw [h₁, h]

theorem pol_flat_eq {p L₀ : Pol} {T : Tier}
    (h₁ : p = L₀) (h : polFlatFuel L₀ = T) :
    Pol.flat p = T := by rw [h₁, polFlat_eq_fuel, h]

theorem tier_bits_eq {t T : Tier} {n : ℕ}
    (h₁ : t = T) (h : Tier.bits T = n) :
    Tier.bits t = n := by rw [h₁, h]

theorem tier_deg_eq {t T : Tier} {n : ℕ}
    (h₁ : t = T) (h : Tier.deg T = n) :
    Tier.deg t = n := by rw [h₁, h]

theorem pol_one_eq {f F : Factor} {m M : List Monomial} {L : Pol}
    (h₁ : f = F) (h₂ : m = M) (h : Pol.one F M = L) :
    Pol.one f m = L := by rw [h₁, h₂, h]

theorem factor_above_eq {a b A B : ℕ} {F : Factor}
    (h₁ : a = A) (h₂ : b = B) (h : Factor.above A B = F) :
    Factor.above a b = F := by rw [h₁, h₂, h]

theorem pol_recall_eq (n : ℕ) (σ : ℕ → Pol × Pol) (j : ℕ) :
    Pol.recall (Pol.table n σ) σ j = σ j := by
  rw [Pol.recall_table]

theorem pol_cons_zero_eq (P : Pol) (σ : ℕ → Pol × Pol) :
    Pol.cons P σ 0 = (P, P.add (σ 0).2) := by
  rfl

theorem pol_cons_succ_eq (P : Pol) (σ : ℕ → Pol × Pol) (k : ℕ) :
    Pol.cons P σ (k + 1) = σ k := by
  rfl

/-! ## 2. `QL.Pol.subst` Bounded-Support Congruence -/

private theorem substMon_congr_lt {σ σ' : ℕ → Pol × Pol} :
    ∀ (j : ℕ) (m : Monomial),
      (∀ k, j ≤ k → k < j + m.length → σ k = σ' k) →
      Pol.substMon σ j m = Pol.substMon σ' j m
  | _, [], _ => rfl
  | j, [t], h => by
    simp only [Pol.substMon]
    split_ifs
    · rfl
    · have hj : σ j = σ' j := h j (le_refl j) (by simp)
      rw [hj]
  | j, a :: b :: r, h => by
    simp only [Pol.substMon]
    have hrec : Pol.substMon σ (j + 1) (b :: r) = Pol.substMon σ' (j + 1) (b :: r) :=
      substMon_congr_lt (j + 1) (b :: r) (fun k hk1 hk2 =>
        h k (by omega) (by simp only [List.length_cons] at hk2 ⊢; omega))
    split_ifs
    · exact hrec
    · have hj : σ j = σ' j := h j (le_refl j) (by simp)
      rw [hj, hrec]

private theorem list_length_le_top {P : Pol} {t : Tier} {m : Monomial}
    (ht : t ∈ P.tiers) (hm : m ∈ t.monos) :
    m.length ≤ P.top List.length := by
  -- `P.top f = (P.tiers.map (·.top f)).foldr max 0`
  -- `t.top f = (t.monos.map f).foldr max 0`
  have h1 : ∀ {α : Type} (l : List α) (f : α → ℕ) (x : α), x ∈ l → f x ≤ (l.map f).foldr Max.max 0 := by
    intro α l f x hx
    induction l with
    | nil => cases hx
    | cons a tl ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | htl
      · exact le_max_left _ _
      · exact le_trans (ih htl) (le_max_right _ _)
  have hm_le : m.length ≤ t.top List.length := h1 t.monos List.length m hm
  have ht_le : t.top List.length ≤ P.top List.length := h1 P.tiers (·.top List.length) t ht
  exact le_trans hm_le ht_le

theorem pol_subst_eq_of_lt {p₀ L₀ L : Pol} {σ σ' : ℕ → Pol × Pol} {n : ℕ}
    (hp : p₀ = L₀)
    (hlen : L₀.top List.length = n)
    (hσ : ∀ j < n, σ j = σ' j)
    (h : polSubstFuel L₀ σ' = L) :
    Pol.subst p₀ σ = L := by
  subst hp
  rw [← h, ← polSubst_eq_fuel]
  simp only [Pol.subst, Pol.recall_table]
  congr 1
  refine List.flatMap_congr fun t ht => ?_
  congr 3
  refine List.map_congr_left fun m hm => ?_
  refine substMon_congr_lt 0 m fun k _ hk => ?_
  have hlen' : m.length ≤ p₀.top List.length := list_length_le_top ht hm
  exact hσ k (by omega)

/-- Lookup function from a list of `Pol × Pol` pairs. -/
def polPairLookup (defVal : Pol × Pol) : List (Pol × Pol) → ℕ → Pol × Pol
  | [], _ => defVal
  | v :: _, 0 => v
  | _ :: tl, j + 1 => polPairLookup defVal tl j

/-- Prove `∀ j < n, σ (off + j) = polPairLookup defVal vs j` in O(n) steps. -/
theorem forall_lt_polPairLookup_nil {σ : ℕ → Pol × Pol} {defVal : Pol × Pol} {off : ℕ} :
    ∀ j < 0, σ (off + j) = polPairLookup defVal [] j :=
  fun _ hj => absurd hj (Nat.not_lt_zero _)

theorem forall_lt_polPairLookup_cons {σ : ℕ → Pol × Pol} {defVal v : Pol × Pol}
    {vs : List (Pol × Pol)} {off off' n : ℕ}
    (hoff : off + 1 = off')
    (hv : σ off = v)
    (htl : ∀ j < n, σ (off' + j) = polPairLookup defVal vs j) :
    ∀ j < n + 1, σ (off + j) = polPairLookup defVal (v :: vs) j := by
  subst hoff
  intro j hj
  cases j with
  | zero => simpa [polPairLookup] using hv
  | succ k =>
    have hk : k < n := Nat.lt_of_succ_lt_succ hj
    have h := htl k hk
    simpa [polPairLookup, Nat.add_assoc, Nat.add_comm 1 k] using h

theorem forall_lt_of_off_zero {σ σ' : ℕ → Pol × Pol} {n : ℕ}
    (h : ∀ j < n, σ (0 + j) = σ' j) : ∀ j < n, σ j = σ' j := by
  intro j hj
  simpa using h j hj

/-! ## 3. `Nat`, `Bool`, `Prod`, `ite`, and `BinaryTree.size` Congruence Lemmas -/

theorem prod_mk_eq {α β : Type} {a a' : α} {b b' : β}
    (ha : a = a') (hb : b = b') : (a, b) = (a', b') := by rw [ha, hb]

theorem prod_eq_of_fst_snd {α β : Type} {p : α × β} {a : α} {b : β}
    (h1 : p.1 = a) (h2 : p.2 = b) : p = (a, b) := Prod.ext h1 h2

theorem nat_add_eq {a b A B C : ℕ} (h₁ : a = A) (h₂ : b = B) (h : A + B = C) :
    a + b = C := by rw [h₁, h₂, h]

theorem nat_mul_eq {a b A B C : ℕ} (h₁ : a = A) (h₂ : b = B) (h : A * B = C) :
    a * b = C := by rw [h₁, h₂, h]

theorem nat_sub_eq {a b A B C : ℕ} (h₁ : a = A) (h₂ : b = B) (h : A - B = C) :
    a - b = C := by rw [h₁, h₂, h]

theorem nat_max_eq {a b A B C : ℕ} (h₁ : a = A) (h₂ : b = B) (h : max A B = C) :
    max a b = C := by rw [h₁, h₂, h]

theorem nat_pow_eq {a b A B C : ℕ} (h₁ : a = A) (h₂ : b = B) (h : A ^ B = C) :
    a ^ b = C := by rw [h₁, h₂, h]

theorem nat_size_eq {a A C : ℕ} (h₁ : a = A) (h : A.size = C) :
    a.size = C := by rw [h₁, h]

theorem ite_bool_true_eq {α : Type} {b : Bool} {t e r : α}
    (hb : b = true) (ht : t = r) :
    (if b = true then t else e) = r := by simp [hb, ht]

theorem ite_bool_false_eq {α : Type} {b : Bool} {t e r : α}
    (hb : b = false) (he : e = r) :
    (if b = true then t else e) = r := by simp [hb, he]

theorem binaryTree_size_nil : BinaryTree.nil.size = 1 := rfl

theorem binaryTree_size_cons_eq {a b : BinaryTree} {sa sb s : ℕ}
    (ha : a.size = sa) (hb : b.size = sb) (h : sa + sb = s) :
    (a ⫶ b).size = s := by
  change a.size + b.size = s
  rw [ha, hb, h]

theorem binaryTree_size_quote_eq {a : BinaryTree} {sa s : ℕ}
    (ha : a.size = sa) (h : 2 + sa = s) :
    (BinaryTree.quote a).size = s := by
  have h1 : (BinaryTree.ofUnary 1).size = 2 := by decide
  change (BinaryTree.ofUnary 1).size + a.size = s
  rw [h1, ha, h]

theorem binaryTree_size_pair_eq {a b : BinaryTree} {sa sb s : ℕ}
    (ha : a.size = sa) (hb : b.size = sb) (h : 5 + (sa + sb) = s) :
    (BinaryTree.pair a b).size = s := by
  have h4 : (BinaryTree.ofUnary 4).size = 5 := by decide
  change (BinaryTree.ofUnary 4).size + (a.size + b.size) = s
  rw [h4, ha, hb, h]

theorem binaryTree_size_comp_eq {a b : BinaryTree} {sa sb s : ℕ}
    (ha : a.size = sa) (hb : b.size = sb) (h : 8 + (sa + sb) = s) :
    (BinaryTree.comp a b).size = s := by
  have h7 : (BinaryTree.ofUnary 7).size = 8 := by decide
  change (BinaryTree.ofUnary 7).size + (a.size + b.size) = s
  rw [h7, ha, hb, h]

theorem binaryTree_size_cond_eq {a b : BinaryTree} {sa sb s : ℕ}
    (ha : a.size = sa) (hb : b.size = sb) (h : 9 + (sa + sb) = s) :
    (BinaryTree.cond a b).size = s := by
  have h8 : (BinaryTree.ofUnary 8).size = 9 := by decide
  change (BinaryTree.ofUnary 8).size + (a.size + b.size) = s
  rw [h8, ha, hb, h]

theorem binaryTree_size_loop_eq {a : BinaryTree} {sa s : ℕ}
    (ha : a.size = sa) (h : 10 + sa = s) :
    (BinaryTree.loop a).size = s := by
  have h9 : (BinaryTree.ofUnary 9).size = 10 := by decide
  change (BinaryTree.ofUnary 9).size + a.size = s
  rw [h9, ha, h]

theorem binaryTree_size_id : BinaryTree.id.size = 2 := by decide
theorem binaryTree_size_fst : BinaryTree.fst.size = 4 := by decide
theorem binaryTree_size_snd : BinaryTree.snd.size = 5 := by decide
theorem binaryTree_size_apply : BinaryTree.apply.size = 12 := by decide

end QL.MLKEMn256
