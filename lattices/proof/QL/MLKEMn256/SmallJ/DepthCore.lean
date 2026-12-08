/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.MLKEMSmallJBound
import QL.Tree.Size.Nat
import QL.Run.Short.Sim.Stacks
import QL.Run.Inside.Basic
import QL.Tree.Ex
import Lean

/-!
# Core `treeDepth` Combinators, `Enc` Bounds, `.xdata` Shortcuts, and Call-by-Need Proof Builder

Provides:
1. Structural `treeDepth` lemmas for `BinaryTree` primitives, combinators (`before`, `seq`, `feed`,
   `Tape.entering`, `hosted`), and closed machine constants (`circ`, `spillC`, …, `allCode`).
2. Structural `treeDepth` bounds for `QL.Enc.enc` (`BinaryTree`, `Nat`, `Bool`, `Unit`, `Prod`,
   `Sum`, `Option`, `List`, `UnaryNumber`, `Int`, `Rat`, `Fin`, `Finset (Fin n)`).
3. 1-line `rfl`-backed `treeDepth` shortcuts for the 13 most frequent `.xdata` combinators
   (`Computes.cons`, `Computes.le`, `PolyT.le`, `Poly.le`, `Ctx.Le.toOver`, `Ctx.Le.give`,
   `Stk.intro`, `PolyT.cons`, `Poly.resize`, `Computes.beside`, `Computes.weaken`, `Poly.mk`,
   `Poly.weaken`), eliminating ~390k redundant `.xdata` unfolds.
4. A call-by-need (`let`-fvar sharing + dead-fvar pruning) proof-producing DAG bounder that
   supports both concrete bounds (`treeDepth e ≤ D`) and parametric-hole bounds
   (`treeDepth e ≤ B + C` for a symbolic `B : ℕ`).
-/

namespace QL.MLKEMn256

open QL QL.BinaryTree

/-! ## 1. Primitive & Combinator `treeDepth` Lemmas -/

theorem td_nil : treeDepth BinaryTree.nil ≤ 0 := le_refl 0
theorem td_id : treeDepth BinaryTree.id ≤ 1 := by decide
theorem td_fst : treeDepth BinaryTree.fst ≤ 3 := by decide
theorem td_snd : treeDepth BinaryTree.snd ≤ 4 := by decide
theorem td_apply : treeDepth BinaryTree.apply ≤ 11 := by decide

theorem td_ofUnary (n : ℕ) : treeDepth (BinaryTree.ofUnary n) ≤ n := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    change max (treeDepth BinaryTree.nil) (treeDepth (BinaryTree.ofUnary k)) + 1 ≤ k + 1
    simp only [treeDepth]; omega

theorem td_mono {a : BinaryTree} {d₁ d₂ : ℕ} (h1 : treeDepth a ≤ d₁) (h12 : d₁ ≤ d₂) :
    treeDepth a ≤ d₂ := le_trans h1 h12

theorem td_of_eq {x y : BinaryTree} {d : ℕ} (heq : x = y) (h : treeDepth y ≤ d) :
    treeDepth x ≤ d := heq ▸ h

theorem td_of_eq_p {x y : BinaryTree} {B d : ℕ} (heq : x = y) (h : treeDepth y ≤ B + d) :
    treeDepth x ≤ B + d := heq ▸ h

theorem td_cons {a b : BinaryTree} {da db : ℕ}
    (ha : treeDepth a ≤ da) (hb : treeDepth b ≤ db) :
    treeDepth (a ⫶ b) ≤ max da db + 1 := by
  simp only [treeDepth]; omega

theorem td_quote {a : BinaryTree} {da : ℕ} (ha : treeDepth a ≤ da) :
    treeDepth (BinaryTree.quote a) ≤ max 1 da + 1 := by
  have h1 : treeDepth (ofUnary 1) = 1 := by decide
  change treeDepth (ofUnary 1 ⫶ a) ≤ _
  simp only [treeDepth, h1]; omega

theorem td_pair {a b : BinaryTree} {da db : ℕ}
    (ha : treeDepth a ≤ da) (hb : treeDepth b ≤ db) :
    treeDepth (BinaryTree.pair a b) ≤ max 4 (max da db + 1) + 1 := by
  have h4 : treeDepth (ofUnary 4) = 4 := by decide
  change treeDepth (ofUnary 4 ⫶ (a ⫶ b)) ≤ _
  simp only [treeDepth, h4]; omega

theorem td_comp {a b : BinaryTree} {da db : ℕ}
    (ha : treeDepth a ≤ da) (hb : treeDepth b ≤ db) :
    treeDepth (BinaryTree.comp a b) ≤ max 7 (max da db + 1) + 1 := by
  have h7 : treeDepth (ofUnary 7) = 7 := by decide
  change treeDepth (ofUnary 7 ⫶ (a ⫶ b)) ≤ _
  simp only [treeDepth, h7]; omega

theorem td_cond {a b : BinaryTree} {da db : ℕ}
    (ha : treeDepth a ≤ da) (hb : treeDepth b ≤ db) :
    treeDepth (BinaryTree.cond a b) ≤ max 8 (max da db + 1) + 1 := by
  have h8 : treeDepth (ofUnary 8) = 8 := by decide
  change treeDepth (ofUnary 8 ⫶ (a ⫶ b)) ≤ _
  simp only [treeDepth, h8]; omega

theorem td_loop {a : BinaryTree} {da : ℕ} (ha : treeDepth a ≤ da) :
    treeDepth (BinaryTree.loop a) ≤ max 9 da + 1 := by
  have h9 : treeDepth (ofUnary 9) = 9 := by decide
  change treeDepth (ofUnary 9 ⫶ a) ≤ _
  simp only [treeDepth, h9]; omega

theorem td_hosted {c : BinaryTree} {d : ℕ} (hc : treeDepth c ≤ d) :
    treeDepth (QL.Machine.hosted c) ≤ max 7 (max 15 d + 1) + 1 := by
  have hcirc : treeDepth (QL.BinaryTree.circ.quote.pair QL.BinaryTree.id) = 15 := by decide
  have h7 : treeDepth (ofUnary 7) = 7 := by decide
  change treeDepth (ofUnary 7 ⫶ ((QL.BinaryTree.circ.quote.pair QL.BinaryTree.id) ⫶ c)) ≤ _
  simp only [treeDepth, hcirc, h7]; omega

theorem td_before {z c : BinaryTree} {dz dc : ℕ}
    (hz : treeDepth z ≤ dz) (hc : treeDepth c ≤ dc) :
    treeDepth (BinaryTree.before z c) ≤
      max 7 (max (max 4 (max 3 (max 7 (max 4 dz + 1) + 1) + 1) + 1) dc + 1) + 1 := by
  unfold BinaryTree.before
  exact td_comp (td_pair td_fst (td_comp td_snd hz)) hc

theorem td_feed {k d : BinaryTree} {dk dd : ℕ}
    (hk : treeDepth k ≤ dk) (hd : treeDepth d ≤ dd) :
    treeDepth (BinaryTree.feed k d) ≤
      max 7 (max (max 4 (max (max 1 dk + 1) 1 + 1) + 1) dd + 1) + 1 := by
  unfold BinaryTree.feed
  exact td_comp (td_pair (td_quote hk) td_id) hd

theorem td_seq {c d : BinaryTree} {dc dd : ℕ}
    (hc : treeDepth c ≤ dc) (hd : treeDepth d ≤ dd) :
    treeDepth (BinaryTree.seq c d) ≤ max (max dc dd) 12 + 8 := by
  unfold BinaryTree.seq
  have h1 := td_pair td_id hc
  have h2 := td_comp (td_pair (td_comp td_fst td_fst) (td_pair (td_comp td_fst td_snd) td_snd)) hd
  have h3 := td_comp h1 h2
  omega

theorem td_ite {c : Prop} [Decidable c] {t e : BinaryTree} {dt de : ℕ}
    (ht : treeDepth t ≤ dt) (he : treeDepth e ≤ de) :
    treeDepth (if c then t else e) ≤ max dt de := by
  split
  · exact le_trans ht (le_max_left _ _)
  · exact le_trans he (le_max_right _ _)

/-! ## 2. Closed Machine Constants -/

theorem td_circ : treeDepth BinaryTree.circ ≤ 12 := by decide
theorem td_spillC : treeDepth BinaryTree.spillC ≤ 32 := by decide
theorem td_stampC : treeDepth BinaryTree.stampC ≤ 16 := by decide
theorem td_noteC : treeDepth BinaryTree.noteC ≤ 34 := by decide
theorem td_stopC : treeDepth BinaryTree.stopC ≤ 17 := by decide
theorem td_turnC : treeDepth BinaryTree.turnC ≤ 18 := by decide
theorem td_popC : treeDepth BinaryTree.popC ≤ 14 := by decide
theorem td_pushC : treeDepth BinaryTree.pushC ≤ 13 := by decide
theorem td_endC : treeDepth BinaryTree.endC ≤ 15 := by decide
theorem td_ghostCode : treeDepth QL.Tm.ghostCode ≤ 38 := by decide
theorem td_layC : treeDepth BinaryTree.layC ≤ 21 := by decide
theorem td_allCode : treeDepth QL.allCode ≤ 19 := by decide
theorem td_bits_true : treeDepth (BinaryTree.bits [true]) ≤ 2 := by decide

theorem td_entering {I c : BinaryTree} {dI dc : ℕ}
    (hI : treeDepth I ≤ dI) (hc : treeDepth c ≤ dc) :
    treeDepth (QL.Tape.entering I c) ≤ max (max dI dc) 20 + 14 := by
  unfold QL.Tape.entering
  have hL := td_pair (td_pair (td_pair td_fst (td_comp td_snd td_fst)) (td_comp td_snd td_snd))
    (td_comp td_snd (td_comp td_fst (td_pair (td_pair (td_quote td_circ) td_id)
      (td_pair (td_quote hc) (td_pair (td_quote td_stopC) td_id)))))
  have hAll := td_comp hL hI
  omega

/-! ## 3. `Enc` Structural `treeDepth` Lemmas -/

theorem td_list {xs : List BinaryTree} {B : ℕ}
    (h : ∀ x ∈ xs, treeDepth x ≤ B) :
    treeDepth (BinaryTree.list xs) ≤ xs.length + B := by
  induction xs with
  | nil => simp [BinaryTree.list, treeDepth]
  | cons a tl ih =>
    have ha : treeDepth a ≤ B := h a (List.mem_cons_self ..)
    have htl : treeDepth (BinaryTree.list tl) ≤ tl.length + B :=
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [BinaryTree.list, List.foldr_cons, treeDepth, List.length_cons] at htl ⊢
    omega

theorem td_enc_unit (u : Unit) : treeDepth (QL.enc u) ≤ 0 := le_refl 0

theorem td_enc_bool (b : Bool) : treeDepth (QL.enc b) ≤ 1 := by
  cases b <;> decide

theorem td_enc_nat (n : ℕ) : treeDepth (QL.enc n) ≤ n.size + 1 := by
  change treeDepth (BinaryTree.list (List.map QL.enc n.bits)) ≤ n.size + 1
  have h1 := td_list (xs := List.map QL.enc n.bits) (B := 1) (by
    intro x hx; rcases List.mem_map.mp hx with ⟨b, _, rfl⟩; exact td_enc_bool b)
  have hlen : (List.map QL.enc n.bits).length = n.size := by
    rw [List.length_map, Nat.size_eq_bits_len]
  omega

theorem td_enc_nat_of_size {n B : ℕ} (h : n.size ≤ B) : treeDepth (QL.enc n) ≤ B + 1 :=
  (td_enc_nat n).trans (Nat.succ_le_succ h)

theorem td_enc_nat_of_le {n N : ℕ} (h : n ≤ N) : treeDepth (QL.enc n) ≤ N.size + 1 :=
  td_enc_nat_of_size (Nat.size_le_size h)

theorem td_enc_prod {α β : Type} [Enc α] [Enc β] {a : α} {b : β} {da db : ℕ}
    (ha : treeDepth (QL.enc a) ≤ da) (hb : treeDepth (QL.enc b) ≤ db) :
    treeDepth (QL.enc (a, b)) ≤ max da db + 1 :=
  td_cons ha hb

theorem td_enc_list {α : Type} [Enc α] {xs : List α} {B : ℕ}
    (h : ∀ x ∈ xs, treeDepth (QL.enc x) ≤ B) :
    treeDepth (QL.enc xs) ≤ xs.length + B := by
  change treeDepth (BinaryTree.list (xs.map QL.enc)) ≤ xs.length + B
  have h1 := td_list (xs := xs.map QL.enc) (B := B) (by
    intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact h x hx)
  rw [List.length_map] at h1
  exact h1

theorem td_enc_unaryNumber (u : QL.UnaryNumber) :
    treeDepth (QL.enc u) ≤ u.n :=
  td_ofUnary u.n

theorem td_enc_unaryNumber_of_le {u : QL.UnaryNumber} {N : ℕ} (h : u.n ≤ N) :
    treeDepth (QL.enc u) ≤ N :=
  (td_enc_unaryNumber u).trans h

theorem td_enc_fin {n : ℕ} (i : Fin n) : treeDepth (QL.enc i) ≤ n.size + 1 :=
  td_enc_nat_of_le (le_of_lt i.isLt)

theorem td_enc_fin_of_size {n k : ℕ} (hk : n.size ≤ k) (i : Fin n) :
    treeDepth (QL.enc i) ≤ k + 1 :=
  td_enc_nat_of_size ((Nat.size_le_size (le_of_lt i.isLt)).trans hk)

theorem td_enc_finset_fin_of_size {n k : ℕ} (hk : n.size ≤ k) (s : Finset (Fin n)) :
    treeDepth (QL.enc s) ≤ n + k + 1 := by
  change treeDepth (BinaryTree.list (List.map QL.enc
    ((Multiset.map QL.enc s.val).sort fun x1 x2 => x1 ≤ x2))) ≤ n + k + 1
  have h1 := td_list
    (xs := List.map QL.enc ((Multiset.map QL.enc s.val).sort fun x1 x2 => x1 ≤ x2))
    (B := k + 1) (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      rw [Multiset.mem_sort] at ht
      rcases Multiset.mem_map.mp ht with ⟨i, _, rfl⟩
      change treeDepth (QL.enc i.val) ≤ k + 1
      exact td_enc_nat_of_size ((Nat.size_le_size (le_of_lt i.isLt)).trans hk))
  have hlen : (List.map QL.enc ((Multiset.map QL.enc s.val).sort fun x1 x2 => x1 ≤ x2)).length ≤ n := by
    rw [List.length_map, Multiset.length_sort, Multiset.card_map]
    calc s.card ≤ Fintype.card (Fin n) := Finset.card_le_univ s
      _ = n := Fintype.card_fin n
  omega

/-! ## 4. Parametric-`B` Arithmetic Helpers (for symbolic-hole proofs `treeDepth e ≤ B + c`) -/

theorem td_lift_const {a : BinaryTree} {c : ℕ} (h : treeDepth a ≤ c) (B : ℕ) :
    treeDepth a ≤ B + c := le_trans h (Nat.le_add_left c B)

theorem td_param_mono {a : BinaryTree} {B c₁ c₂ : ℕ} (h : treeDepth a ≤ B + c₁) (hle : c₁ ≤ c₂) :
    treeDepth a ≤ B + c₂ := le_trans h (Nat.add_le_add_left hle B)

theorem td_cons_cp {a b : BinaryTree} {B ca cb : ℕ}
    (ha : treeDepth a ≤ ca) (hb : treeDepth b ≤ B + cb) :
    treeDepth (a ⫶ b) ≤ B + (max ca cb + 1) := by
  have := td_cons ha hb; omega

theorem td_cons_pc {a b : BinaryTree} {B ca cb : ℕ}
    (ha : treeDepth a ≤ B + ca) (hb : treeDepth b ≤ cb) :
    treeDepth (a ⫶ b) ≤ B + (max ca cb + 1) := by
  have := td_cons ha hb; omega

theorem td_cons_pp {a b : BinaryTree} {B ca cb : ℕ}
    (ha : treeDepth a ≤ B + ca) (hb : treeDepth b ≤ B + cb) :
    treeDepth (a ⫶ b) ≤ B + (max ca cb + 1) := by
  have := td_cons ha hb; omega

theorem td_quote_p {a : BinaryTree} {B ca : ℕ} (ha : treeDepth a ≤ B + ca) :
    treeDepth (BinaryTree.quote a) ≤ B + (max 1 ca + 1) := by
  have := td_quote ha; omega

theorem td_loop_p {a : BinaryTree} {B ca : ℕ} (ha : treeDepth a ≤ B + ca) :
    treeDepth (BinaryTree.loop a) ≤ B + (max 9 ca + 1) := by
  have := td_loop ha; omega

theorem td_pair_cp {a b : BinaryTree} {B ca cb : ℕ}
    (ha : treeDepth a ≤ ca) (hb : treeDepth b ≤ B + cb) :
    treeDepth (BinaryTree.pair a b) ≤ B + (max 4 (max ca cb + 1) + 1) := by
  have := td_pair ha hb; omega

theorem td_pair_pc {a b : BinaryTree} {B ca cb : ℕ}
    (ha : treeDepth a ≤ B + ca) (hb : treeDepth b ≤ cb) :
    treeDepth (BinaryTree.pair a b) ≤ B + (max 4 (max ca cb + 1) + 1) := by
  have := td_pair ha hb; omega

theorem td_pair_pp {a b : BinaryTree} {B ca cb : ℕ}
    (ha : treeDepth a ≤ B + ca) (hb : treeDepth b ≤ B + cb) :
    treeDepth (BinaryTree.pair a b) ≤ B + (max 4 (max ca cb + 1) + 1) := by
  have := td_pair ha hb; omega

theorem td_comp_cp {a b : BinaryTree} {B ca cb : ℕ}
    (ha : treeDepth a ≤ ca) (hb : treeDepth b ≤ B + cb) :
    treeDepth (BinaryTree.comp a b) ≤ B + (max 7 (max ca cb + 1) + 1) := by
  have := td_comp ha hb; omega

theorem td_comp_pc {a b : BinaryTree} {B ca cb : ℕ}
    (ha : treeDepth a ≤ B + ca) (hb : treeDepth b ≤ cb) :
    treeDepth (BinaryTree.comp a b) ≤ B + (max 7 (max ca cb + 1) + 1) := by
  have := td_comp ha hb; omega

theorem td_comp_pp {a b : BinaryTree} {B ca cb : ℕ}
    (ha : treeDepth a ≤ B + ca) (hb : treeDepth b ≤ B + cb) :
    treeDepth (BinaryTree.comp a b) ≤ B + (max 7 (max ca cb + 1) + 1) := by
  have := td_comp ha hb; omega

theorem td_cond_cp {a b : BinaryTree} {B ca cb : ℕ}
    (ha : treeDepth a ≤ ca) (hb : treeDepth b ≤ B + cb) :
    treeDepth (BinaryTree.cond a b) ≤ B + (max 8 (max ca cb + 1) + 1) := by
  have := td_cond ha hb; omega

theorem td_cond_pc {a b : BinaryTree} {B ca cb : ℕ}
    (ha : treeDepth a ≤ B + ca) (hb : treeDepth b ≤ cb) :
    treeDepth (BinaryTree.cond a b) ≤ B + (max 8 (max ca cb + 1) + 1) := by
  have := td_cond ha hb; omega

theorem td_cond_pp {a b : BinaryTree} {B ca cb : ℕ}
    (ha : treeDepth a ≤ B + ca) (hb : treeDepth b ≤ B + cb) :
    treeDepth (BinaryTree.cond a b) ≤ B + (max 8 (max ca cb + 1) + 1) := by
  have := td_cond ha hb; omega

theorem td_before_cp {z c : BinaryTree} {B dz dc : ℕ}
    (hz : treeDepth z ≤ dz) (hc : treeDepth c ≤ B + dc) :
    treeDepth (BinaryTree.before z c) ≤
      B + (max 7 (max (max 4 (max 3 (max 7 (max 4 dz + 1) + 1) + 1) + 1) dc + 1) + 1) := by
  have := td_before hz hc; omega

theorem td_before_pc {z c : BinaryTree} {B dz dc : ℕ}
    (hz : treeDepth z ≤ B + dz) (hc : treeDepth c ≤ dc) :
    treeDepth (BinaryTree.before z c) ≤
      B + (max 7 (max (max 4 (max 3 (max 7 (max 4 dz + 1) + 1) + 1) + 1) dc + 1) + 1) := by
  have := td_before hz hc; omega

theorem td_before_pp {z c : BinaryTree} {B dz dc : ℕ}
    (hz : treeDepth z ≤ B + dz) (hc : treeDepth c ≤ B + dc) :
    treeDepth (BinaryTree.before z c) ≤
      B + (max 7 (max (max 4 (max 3 (max 7 (max 4 dz + 1) + 1) + 1) + 1) dc + 1) + 1) := by
  have := td_before hz hc; omega

theorem td_seq_cp {c d : BinaryTree} {B dc dd : ℕ}
    (hc : treeDepth c ≤ dc) (hd : treeDepth d ≤ B + dd) :
    treeDepth (BinaryTree.seq c d) ≤ B + (max (max dc dd) 12 + 8) := by
  have := td_seq hc hd; omega

theorem td_seq_pc {c d : BinaryTree} {B dc dd : ℕ}
    (hc : treeDepth c ≤ B + dc) (hd : treeDepth d ≤ dd) :
    treeDepth (BinaryTree.seq c d) ≤ B + (max (max dc dd) 12 + 8) := by
  have := td_seq hc hd; omega

theorem td_seq_pp {c d : BinaryTree} {B dc dd : ℕ}
    (hc : treeDepth c ≤ B + dc) (hd : treeDepth d ≤ B + dd) :
    treeDepth (BinaryTree.seq c d) ≤ B + (max (max dc dd) 12 + 8) := by
  have := td_seq hc hd; omega

theorem td_feed_cp {k d : BinaryTree} {B dk dd : ℕ}
    (hk : treeDepth k ≤ dk) (hd : treeDepth d ≤ B + dd) :
    treeDepth (BinaryTree.feed k d) ≤
      B + (max 7 (max (max 4 (max (max 1 dk + 1) 1 + 1) + 1) dd + 1) + 1) := by
  have := td_feed hk hd; omega

theorem td_feed_pc {k d : BinaryTree} {B dk dd : ℕ}
    (hk : treeDepth k ≤ B + dk) (hd : treeDepth d ≤ dd) :
    treeDepth (BinaryTree.feed k d) ≤
      B + (max 7 (max (max 4 (max (max 1 dk + 1) 1 + 1) + 1) dd + 1) + 1) := by
  have := td_feed hk hd; omega

theorem td_feed_pp {k d : BinaryTree} {B dk dd : ℕ}
    (hk : treeDepth k ≤ B + dk) (hd : treeDepth d ≤ B + dd) :
    treeDepth (BinaryTree.feed k d) ≤
      B + (max 7 (max (max 4 (max (max 1 dk + 1) 1 + 1) + 1) dd + 1) + 1) := by
  have := td_feed hk hd; omega

theorem td_entering_cp {I c : BinaryTree} {B dI dc : ℕ}
    (hI : treeDepth I ≤ dI) (hc : treeDepth c ≤ B + dc) :
    treeDepth (QL.Tape.entering I c) ≤ B + (max (max dI dc) 20 + 14) := by
  have := td_entering hI hc; omega

theorem td_entering_pc {I c : BinaryTree} {B dI dc : ℕ}
    (hI : treeDepth I ≤ B + dI) (hc : treeDepth c ≤ dc) :
    treeDepth (QL.Tape.entering I c) ≤ B + (max (max dI dc) 20 + 14) := by
  have := td_entering hI hc; omega

theorem td_entering_pp {I c : BinaryTree} {B dI dc : ℕ}
    (hI : treeDepth I ≤ B + dI) (hc : treeDepth c ≤ B + dc) :
    treeDepth (QL.Tape.entering I c) ≤ B + (max (max dI dc) 20 + 14) := by
  have := td_entering hI hc; omega

theorem td_ite_cp {c : Prop} [Decidable c] {t e : BinaryTree} {B dt de : ℕ}
    (ht : treeDepth t ≤ dt) (he : treeDepth e ≤ B + de) :
    treeDepth (if c then t else e) ≤ B + max dt de := by
  have := td_ite (c := c) ht he; omega

theorem td_ite_pc {c : Prop} [Decidable c] {t e : BinaryTree} {B dt de : ℕ}
    (ht : treeDepth t ≤ B + dt) (he : treeDepth e ≤ de) :
    treeDepth (if c then t else e) ≤ B + max dt de := by
  have := td_ite (c := c) ht he; omega

theorem td_ite_pp {c : Prop} [Decidable c] {t e : BinaryTree} {B dt de : ℕ}
    (ht : treeDepth t ≤ B + dt) (he : treeDepth e ≤ B + de) :
    treeDepth (if c then t else e) ≤ B + max dt de := by
  have := td_ite (c := c) ht he; omega

/-! ## 5. 1-Line `rfl` Shortcuts for the 13 Most-Called `.xdata` Combinators -/

theorem xdata_computes_cons_eq (a b : BinaryTree × Pol) :
    (QL.Named.Library.Poly.QL.Computes.cons.xdata a b).1 = BinaryTree.pair a.1 b.1 := rfl

theorem xdata_computes_le_eq (a : BinaryTree × Pol)
    (f : (BinaryTree × Pol) × (ℕ → Pol × Pol)) :
    (QL.Named.Library.Poly.QL.Computes.le.xdata a f).1 = BinaryTree.comp f.1.1 a.1 := rfl

theorem xdata_polyT_le_eq (a : (BinaryTree × Pol) × Pol)
    (f : (BinaryTree × Pol) × (ℕ → Pol × Pol)) :
    (QL.Named.Library.Poly.QL.PolyT.le.xdata a f).1.1 = BinaryTree.comp f.1.1 a.1.1 := rfl

theorem xdata_poly_le_eq (a : (BinaryTree × Pol) × Pol)
    (f : (BinaryTree × Pol) × (ℕ → Pol × Pol)) :
    (QL.Named.Library.Poly.QL.Poly.le.xdata a f).1.1 = BinaryTree.comp f.1.1 a.1.1 := rfl

theorem xdata_ctx_le_toOver_eq (f : (BinaryTree × Pol) × (ℕ → Pol × Pol))
    (a : BinaryTree × Pol) (p : Pol) :
    (QL.Named.Library.Poly.QL.Ctx.Le.toOver.xdata f a p).1.1 = a.1 := rfl

theorem xdata_ctx_le_give_eq (f : (BinaryTree × Pol) × (ℕ → Pol × Pol))
    (a : (BinaryTree × Pol) × Pol) :
    (QL.Named.Library.Poly.QL.Ctx.Le.give.xdata f a).1.1 = BinaryTree.pair f.1.1 a.1.1 := rfl

theorem xdata_stk_intro_eq {c : BinaryTree} (p₀ p₁ p₂ p₃ : Pol) :
    (@QL.Named.Library.Poly.QL.Stk.intro.xdata c p₀ p₁ p₂ p₃).1.1 = c := rfl

theorem xdata_polyT_cons_eq (a b : (BinaryTree × Pol) × Pol) :
    (QL.Named.Library.Poly.QL.PolyT.cons.xdata a b).1.1 = BinaryTree.pair a.1.1 b.1.1 := rfl

theorem xdata_poly_resize_eq (a : (BinaryTree × Pol) × Pol) (p : Pol) :
    (QL.Named.Library.Poly.QL.Poly.resize.xdata a p).1.1 = a.1.1 := rfl

theorem xdata_computes_beside_eq (a : BinaryTree × Pol) :
    (QL.Named.Library.Poly.QL.Computes.beside.xdata a).1 = BinaryTree.comp BinaryTree.fst a.1 := rfl

theorem xdata_computes_weaken_eq (a : BinaryTree × Pol) :
    (QL.Named.Library.Poly.QL.Computes.weaken.xdata a).1 = BinaryTree.comp BinaryTree.fst a.1 := rfl

theorem xdata_poly_mk_eq (a b : (BinaryTree × Pol) × Pol) :
    (QL.Named.Library.Poly.QL.Poly.mk.xdata a b).1.1 = BinaryTree.pair a.1.1 b.1.1 := rfl

theorem xdata_poly_weaken_eq (a : (BinaryTree × Pol) × Pol) :
    (QL.Named.Library.Poly.QL.Poly.weaken.xdata a).1.1 = BinaryTree.comp BinaryTree.fst a.1.1 := rfl

/-! ## 6. Call-by-Need, Parametric-`B` Proof Builder (`DepthCoreMeta`) -/

namespace DepthCoreMeta

open Lean Meta

/-- Result of bounding `treeDepth e`: either a pure constant `≤ c`, or parametric `≤ B + c`. -/
inductive Bound where
  | const (c : Nat)
  | param (c : Nat)
  deriving BEq, Repr

def Bound.toExpr (bVar? : Option Expr) : Bound → Expr
  | .const c => mkNatLit c
  | .param c =>
    match bVar? with
    | some bVar => mkApp2 (mkConst ``Nat.add) bVar (mkNatLit c)
    | none => mkNatLit c

/-- A `let` binding to emit in the final proof term (either a shared value or a proof). -/
structure LetEntry where
  fvar : FVarId
  name : Name
  type : Expr
  val  : Expr
  deriving Inhabited

/-- Optional custom boundary handler invoked on an exposed `BinaryTree` expression `tv`
before falling back to primitive combinators. -/
abbrev BoundaryHook (M : Type → Type) := Expr → M (Option (Bound × Expr))

structure State where
  /-- Optional symbolic variable `B : ℕ` for parametric bounds `treeDepth e ≤ B + c`. -/
  bVar?      : Option Expr := none
  /-- Synthetic value `fvar`s created by call-by-need `let`/beta: `fid ↦ (type, val)`. -/
  fvarDef    : Std.HashMap FVarId (Expr × Expr) := {}
  /-- Deduplication cache for interned values `val ↦ fvarExpr`. -/
  valToFVar  : Std.HashMap Expr Expr := {}
  /-- Chronological list of ALL `let` entries (values AND proofs) in topological order. -/
  entries    : Array LetEntry := #[]
  /-- Memoized `treeDepth e ≤ bound` results: `e ↦ (bound, proofFVar)`. -/
  depthCache : Std.HashMap Expr (Bound × Expr) := {}
  /-- Memoized selector/wrapper exposure: `e ↦ tv`. -/
  whnfCache  : Std.HashMap Expr Expr := {}
  /-- Cycle guard for `whnfTree`. -/
  active     : Std.HashSet Expr := {}
  /-- Counters. -/
  nextValId  : Nat := 0
  nextPfId   : Nat := 0
  steps      : Nat := 0
  fuel       : Nat := 10000000

abbrev M := StateRefT State MetaM

def natLit? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  e.rawNatLit? <|> e.nat?

def isSmallAtom (e : Expr) : Bool :=
  match e with
  | .fvar _ | .const _ _ | .lit _ | .sort _ => true
  | _ => (natLit? e).isSome

/-- Constants that must never be unfolded by `whnfTree`. -/
def mustStayLeaf (nm : Name) : MetaM Bool := do
  let some (.defnInfo _) := (← getEnv).find? nm | return true
  if ← isIrreducible nm then return true
  if (← getReducibilityStatus nm) == .instanceReducible then return true
  if (← getProjectionFnInfo? nm).any (·.fromClass) then return true
  return false

def isStopHead (nm : Name) : Bool :=
  nm == ``QL.BinaryTree.nil || nm == ``QL.BinaryTree.cons ||
  nm == ``QL.BinaryTree.quote || nm == ``QL.BinaryTree.pair ||
  nm == ``QL.BinaryTree.comp || nm == ``QL.BinaryTree.cond ||
  nm == ``QL.BinaryTree.loop || nm == ``QL.BinaryTree.id ||
  nm == ``QL.BinaryTree.fst || nm == ``QL.BinaryTree.snd ||
  nm == ``QL.BinaryTree.apply || nm == ``QL.BinaryTree.ofUnary ||
  nm == ``QL.BinaryTree.before || nm == ``QL.BinaryTree.seq ||
  nm == ``QL.BinaryTree.feed || nm == ``QL.Tape.entering ||
  nm == ``QL.BinaryTree.circ || nm == ``QL.BinaryTree.spillC ||
  nm == ``QL.BinaryTree.stampC || nm == ``QL.BinaryTree.noteC ||
  nm == ``QL.BinaryTree.stopC || nm == ``QL.BinaryTree.turnC ||
  nm == ``QL.BinaryTree.popC || nm == ``QL.BinaryTree.pushC ||
  nm == ``QL.BinaryTree.endC || nm == ``QL.BinaryTree.layC ||
  nm == ``QL.allCode || nm == ``QL.Tm.ghostCode || nm == ``QL.BinaryTree.bits ||
  nm == ``QL.TreeEx.code ||
  nm == ``QL.Machine.hosted || nm == ``QL.Enc.enc ||
  nm == ``Prod.mk || nm == ``ite || nm == ``dite

/-- Administrative `.xdata` / sharing wrappers safe to unfold. -/
def isAdminDef (nm : Name) : Bool :=
  nm == ``QL.Named.keep || nm == ``QL.Named.memo || nm == ``QL.Named.remember ||
  nm == ``QL.MLKEMn256.smallJKeyFinderData ||
  nm.toString.endsWith ".xdata" || nm.toString.endsWith ".xcore"

/-- Intern a non-atomic value `v` of type `ty` as a synthetic `let`-fvar in `entries`. -/
def internVal (ty v : Expr) : M Expr := do
  let v := v.consumeMData
  if isSmallAtom v then return v
  if let some fv := (← get).valToFVar[v]? then return fv
  let fid ← mkFreshFVarId
  let idx := (← get).nextValId
  let nm := Name.mkSimple s!"_v_{idx}"
  let fv := mkFVar fid
  modify fun s => { s with
    fvarDef := s.fvarDef.insert fid (ty, v)
    valToFVar := s.valToFVar.insert v fv
    entries := s.entries.push { fvar := fid, name := nm, type := ty, val := v }
    nextValId := idx + 1 }
  return fv

/-- Emit a memoized `treeDepth e ≤ bound` proof `let`-binding. -/
def traceLog (msg : String) : IO Unit := do
  IO.FS.withFile "/tmp/smallj_trace.log" .append fun h => do
    h.putStrLn msg
    h.flush

/-- Truly enforce a local heartbeat budget (`hb` in thousands of ticks, matching `maxHeartbeats`). -/
def withHeartbeatBudget {α : Type} (hb : Nat) (x : MetaM α) : MetaM α := do
  let curr ← IO.getNumHeartbeats
  withTheReader Core.Context (fun ctx => { ctx with initHeartbeats := curr, maxHeartbeats := hb * 1000 }) x

def emitProof (e : Expr) (b : Bound) (pf : Expr) : M (Bound × Expr) := do
  let st ← get
  let idx := st.nextPfId
  if idx > 0 && idx % 25000 == 0 then
    traceLog s!"[depthCore] pf={idx} entries={st.entries.size} steps={st.steps}"
  let nm := Name.mkSimple s!"_hd_{idx}"
  let rhs := b.toExpr st.bVar?
  let ty := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat)
    (mkApp (mkConst ``QL.MLKEMn256.treeDepth) e) rhs
  let fid ← mkFreshFVarId
  let fv := mkFVar fid
  modify fun s => { s with
    depthCache := s.depthCache.insert e (b, fv)
    entries := s.entries.push { fvar := fid, name := nm, type := ty, val := pf }
    nextPfId := idx + 1 }
  return (b, fv)

/-- Return `true` if `bvar idx` occurs at most once in `e` and never under a lambda/forall binder
(so direct substitution cannot duplicate work). Uses O(1) `hasLooseBVar` pruning. -/
def usesBVarAtMostOnce (idx : Nat) (e : Expr) : Bool :=
  let rec go (d : Nat) (x : Expr) (seen : Nat) : Nat :=
    if seen >= 2 then 2
    else if !x.hasLooseBVar d then seen
    else match x with
    | .bvar i => if i == d then seen + 1 else seen
    | .app f a =>
      let s1 := go d f seen
      if s1 >= 2 then 2 else go d a s1
    | .proj _ _ s => go d s seen
    | .mdata _ b => go d b seen
    | .letE _ _ v b _ =>
      let s1 := go d v seen
      if s1 >= 2 then 2 else go (d + 1) b s1
    | .lam .. | .forallE .. => 2
    | _ => seen
  go idx e 0 <= 1

/-- Call-by-need head beta: only interns arguments referenced multiple times in the body,
substituting linear/unused arguments directly without bloating `entries` or `fvarDef`. -/
def cbnHeadBeta (fn : Expr) (args : Array Expr) : M Expr := do
  let mut cur := fn
  let mut doms : Array Expr := #[]
  let mut i := 0
  while i < args.size && cur.isLambda do
    doms := doms.push cur.bindingDomain!
    cur := cur.bindingBody!
    i := i + 1
  let k := doms.size
  let mut subst : Array Expr := #[]
  for j in [:k] do
    let arg := args[j]!
    let bIdx := k - 1 - j
    if isSmallAtom arg || usesBVarAtMostOnce bIdx cur then
      subst := subst.push arg
    else
      let dom := doms[j]!.instantiateRev subst
      let fv ← internVal dom arg
      subst := subst.push fv
  return mkAppN (cur.instantiateRev subst) (args.extract k args.size)

/-- Fast 1-step `rfl` projection peel for the 13 hottest `.xdata` combinators. -/
def peelHotXData? (e : Expr) : Option Expr :=
  match e with
  -- `.1` on `(BinaryTree × Pol)`
  | .proj ``Prod 0 s =>
    let fn := s.getAppFn
    let args := s.getAppArgs
    if fn.isConstOf `QL.Named.Library.Poly.QL.Computes.cons.xdata && args.size == 2 then
      some (mkApp2 (mkConst ``QL.BinaryTree.pair) (.proj ``Prod 0 args[0]!) (.proj ``Prod 0 args[1]!))
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Computes.le.xdata && args.size == 2 then
      some (mkApp2 (mkConst ``QL.BinaryTree.comp) (.proj ``Prod 0 (.proj ``Prod 0 args[1]!)) (.proj ``Prod 0 args[0]!))
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Computes.beside.xdata && args.size == 1 then
      some (mkApp2 (mkConst ``QL.BinaryTree.comp) (mkConst ``QL.BinaryTree.fst) (.proj ``Prod 0 args[0]!))
    else if fn.isConstOf `QL.Named.Library.Poly.QL.Computes.weaken.xdata && args.size == 1 then
      some (mkApp2 (mkConst ``QL.BinaryTree.comp) (mkConst ``QL.BinaryTree.fst) (.proj ``Prod 0 args[0]!))
    else
      -- `.1.1` on `((BinaryTree × Pol) × _)`
      match s with
      | .proj ``Prod 0 inner =>
        let ifn := inner.getAppFn
        let iargs := inner.getAppArgs
        if (ifn.isConstOf `QL.Named.Library.Poly.QL.PolyT.le.xdata ||
            ifn.isConstOf `QL.Named.Library.Poly.QL.Poly.le.xdata) && iargs.size == 2 then
          some (mkApp2 (mkConst ``QL.BinaryTree.comp)
            (.proj ``Prod 0 (.proj ``Prod 0 iargs[1]!))
            (.proj ``Prod 0 (.proj ``Prod 0 iargs[0]!)))
        else if ifn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Le.toOver.xdata && iargs.size == 3 then
          some (.proj ``Prod 0 iargs[1]!)
        else if ifn.isConstOf `QL.Named.Library.Poly.QL.Ctx.Le.give.xdata && iargs.size == 2 then
          some (mkApp2 (mkConst ``QL.BinaryTree.pair)
            (.proj ``Prod 0 (.proj ``Prod 0 iargs[0]!))
            (.proj ``Prod 0 (.proj ``Prod 0 iargs[1]!)))
        else if ifn.isConstOf `QL.Named.Library.Poly.QL.Stk.intro.xdata && iargs.size == 5 then
          some iargs[0]!
        else if (ifn.isConstOf `QL.Named.Library.Poly.QL.PolyT.cons.xdata ||
                 ifn.isConstOf `QL.Named.Library.Poly.QL.Poly.mk.xdata) && iargs.size == 2 then
          some (mkApp2 (mkConst ``QL.BinaryTree.pair)
            (.proj ``Prod 0 (.proj ``Prod 0 iargs[0]!))
            (.proj ``Prod 0 (.proj ``Prod 0 iargs[1]!)))
        else if ifn.isConstOf `QL.Named.Library.Poly.QL.Poly.resize.xdata && iargs.size == 2 then
          some (.proj ``Prod 0 (.proj ``Prod 0 iargs[0]!))
        else if ifn.isConstOf `QL.Named.Library.Poly.QL.Poly.weaken.xdata && iargs.size == 1 then
          some (mkApp2 (mkConst ``QL.BinaryTree.comp) (mkConst ``QL.BinaryTree.fst)
            (.proj ``Prod 0 (.proj ``Prod 0 iargs[0]!)))
        else none
      | _ => none
  | _ => none

partial def peelNamedProj? (e : Expr) (expose : Expr → M Expr) : M (Option Expr) := do
  let some f := e.getAppFn.constName? | return none
  let some p ← getProjectionFnInfo? f | return none
  if p.fromClass then return none
  let args := e.getAppArgs
  let some major := args[p.numParams]? | return none
  let v ← expose major
  unless v.getAppFn.isConstOf p.ctorName do return none
  let some field ← projectCore? v p.i | return none
  return some (mkAppN field (args.extract (p.numParams + 1) args.size))

/-- Call-by-need exposure with an optional extra stop predicate `extraStop`. -/
partial def whnfCBN (extraStop : Name → Bool := fun _ => false) (e : Expr) : M Expr := do
  let st ← get
  if let some r := st.whnfCache[e]? then return r
  if st.active.contains e || st.fuel == 0 then return e
  modify fun s => { s with steps := s.steps + 1, fuel := s.fuel - 1, active := s.active.insert e }
  let r ← do
    if let some hot := peelHotXData? e then
      whnfCBN extraStop hot
    else if let some r1 ← peelNamedProj? e (whnfCBN extraStop) then
      whnfCBN extraStop r1
    else match e with
      | .letE _ ty v b _ =>
        if isSmallAtom v || usesBVarAtMostOnce 0 b then
          whnfCBN extraStop (b.instantiate1 v)
        else
          let fv ← internVal ty v
          whnfCBN extraStop (b.instantiate1 fv)
      | .mdata _ b => whnfCBN extraStop b
      | .fvar fid =>
        match (← get).fvarDef[fid]? with
        | some (_, v) => whnfCBN extraStop v
        | none => return e
      | .proj sn idx s =>
        let sv ← whnfCBN extraStop s
        -- Check hot `.xdata` on the newly exposed `sv` too!
        if let some hot := peelHotXData? (.proj sn idx sv) then
          whnfCBN extraStop hot
        else match (← getEnv).find? sn with
          | some (.inductInfo ind) =>
            match ind.ctors with
            | [ctor] =>
              if sv.getAppFn.isConstOf ctor then
                let args := sv.getAppArgs
                let i := ind.numParams + idx
                if h : i < args.size then whnfCBN extraStop args[i] else return .proj sn idx sv
              else return .proj sn idx sv
            | _ => return .proj sn idx sv
          | _ => return .proj sn idx sv
      | _ =>
        let fn := e.getAppFn
        let args := e.getAppArgs
        match fn with
        | .lam .. =>
          let r ← cbnHeadBeta fn args
          if r != e then whnfCBN extraStop r else return e
        | .fvar fid =>
          match (← get).fvarDef[fid]? with
          | some (_, v) =>
            let fn' ← whnfCBN extraStop v
            if fn' != v || fn' != fn then
              if fn'.isLambda then whnfCBN extraStop (← cbnHeadBeta fn' args)
              else whnfCBN extraStop (mkAppN fn' args)
            else return e
          | none => return e
        | .const nm lvls =>
          if isStopHead nm || extraStop nm then return e
          else if ← mustStayLeaf nm then return e
          else if nm == ``QL.Named.keep && args.size >= 2 then
            whnfCBN extraStop (mkAppN args[1]! args[2:])
          else if nm == ``QL.Named.memo && args.size >= 4 then
            whnfCBN extraStop (mkAppN (mkApp args[3]! (mkConst ``Unit.unit)) args[4:])
          else if nm == ``QL.Named.remember && args.size >= 3 then
            let f := args[2]!
            let fTy := mkForall `x .default args[0]! args[1]!
            let p := mkApp4 (mkConst ``Prod.mk [0, 0]) fTy (mkConst ``Unit) f (mkConst ``Unit.unit)
            whnfCBN extraStop (mkAppN p args[3:])
          else if isAdminDef nm then
            match (← getEnv).find? nm with
            | some (.defnInfo info) =>
              let body := info.value.instantiateLevelParams info.levelParams lvls
              if body.isLambda && args.size > 0 then
                whnfCBN extraStop (← cbnHeadBeta body args)
              else
                whnfCBN extraStop (mkAppN body args)
            | _ => return e
          else return e
        | _ =>
          if fn == e then return e
          let fn' ← whnfCBN extraStop fn
          if fn' != fn then
            if fn'.isLambda then whnfCBN extraStop (← cbnHeadBeta fn' args)
            else whnfCBN extraStop (mkAppN fn' args)
          else return e
  modify fun s => { s with whnfCache := s.whnfCache.insert e r, active := s.active.erase e }
  return r

/-- Single-pass O(|e|) fvar abstraction using precomputed topological depth map `idxOf`. -/
private partial def abstractFVars (idxOf : Std.HashMap FVarId Nat) (depth : Nat) (e : Expr) : Expr :=
  if !e.hasFVar then e
  else match e with
  | .fvar fid =>
    match idxOf[fid]? with
    | some idx => if idx < depth then .bvar (depth - 1 - idx) else e
    | none => e
  | .app f a => e.updateApp! (abstractFVars idxOf depth f) (abstractFVars idxOf depth a)
  | .lam _ d b _ => e.updateLambdaE! (abstractFVars idxOf depth d) (abstractFVars idxOf (depth + 1) b)
  | .forallE _ d b _ => e.updateForallE! (abstractFVars idxOf depth d) (abstractFVars idxOf (depth + 1) b)
  | .letE _ t v b _ => e.updateLetE! (abstractFVars idxOf depth t) (abstractFVars idxOf depth v) (abstractFVars idxOf (depth + 1) b)
  | .mdata _ b => e.updateMData! (abstractFVars idxOf depth b)
  | .proj _ _ b => e.updateProj! (abstractFVars idxOf depth b)
  | _ => e

/-- Count syntactic occurrences of each `FVarId` in `e` (clamped at 2; occurrences under `lam`/`forallE`
are conservatively bumped to 2 so they are never inlined across binders). -/
private partial def countFVars (counts : Std.HashMap FVarId Nat) (underBinder : Bool) (e : Expr) :
    Std.HashMap FVarId Nat :=
  if !e.hasFVar then counts
  else match e with
  | .fvar fid =>
    let prev := counts.getD fid 0
    if prev >= 2 then counts
    else counts.insert fid (if underBinder then 2 else prev + 1)
  | .app f a => countFVars (countFVars counts underBinder f) underBinder a
  | .lam _ d b _ => countFVars (countFVars counts underBinder d) true b
  | .forallE _ d b _ => countFVars (countFVars counts underBinder d) true b
  | .letE _ t v b _ => countFVars (countFVars (countFVars counts underBinder t) underBinder v) true b
  | .mdata _ b => countFVars counts underBinder b
  | .proj _ _ b => countFVars counts underBinder b
  | _ => counts

/-- Substitute inlined single-use fvars into `e`, returning `(e', maxDepth, approxNodes)`. -/
private partial def substInlined (inlineMap : Std.HashMap FVarId (Expr × Nat × Nat)) (e : Expr) :
    Expr × Nat × Nat :=
  if !e.hasFVar then (e, 0, 1)
  else match e with
  | .fvar fid =>
    match inlineMap[fid]? with
    | some v => v
    | none => (e, 0, 1)
  | .app f a =>
    let (f', df, nf) := substInlined inlineMap f
    let (a', da, na) := substInlined inlineMap a
    (e.updateApp! f' a', max df da, nf + na + 1)
  | .lam _ d b _ =>
    let (d', dd, nd) := substInlined inlineMap d
    let (b', db, nb) := substInlined inlineMap b
    (e.updateLambdaE! d' b', max dd db, nd + nb + 1)
  | .forallE _ d b _ =>
    let (d', dd, nd) := substInlined inlineMap d
    let (b', db, nb) := substInlined inlineMap b
    (e.updateForallE! d' b', max dd db, nd + nb + 1)
  | .letE _ t v b _ =>
    let (t', dt, nt) := substInlined inlineMap t
    let (v', dv, nv) := substInlined inlineMap v
    let (b', db, nb) := substInlined inlineMap b
    (e.updateLetE! t' v' b', max (max dt dv) db, nt + nv + nb + 1)
  | .mdata _ b =>
    let (b', db, nb) := substInlined inlineMap b
    (e.updateMData! b', db, nb)
  | .proj _ _ b =>
    let (b', db, nb) := substInlined inlineMap b
    (e.updateProj! b', db, nb + 1)
  | _ => (e, 0, 1)

/-- Prune unused `LetEntry`s (backward liveness + refcount pass from `body`), inline depth-capped
single-use bindings (`refCount == 1`, `depth ≤ 12`, `nodes ≤ 128`) so the nested `let` spine stays
far below Lean 4's 20-bit `looseBVarRange` limit (`2^20`), and wrap in O(N) total time. -/
def wrapLiveBindingsWithStats (entries : Array LetEntry) (body : Expr) : Expr × Nat × Nat := Id.run do
  let mut refCount : Std.HashMap FVarId Nat := {}
  refCount := countFVars refCount false body
  let mut keptRev : Array LetEntry := #[]
  for i in [:entries.size] do
    let b := entries[entries.size - 1 - i]!
    if refCount.getD b.fvar 0 > 0 then
      keptRev := keptRev.push b
      refCount := countFVars (countFVars refCount false b.type) false b.val
  let liveCount := keptRev.size
  -- Forward pass: inline single-use bindings up to depth 12 / 128 nodes
  let mut inlineMap : Std.HashMap FVarId (Expr × Nat × Nat) := {}
  let mut emitted : Array LetEntry := #[]
  for j in [:liveCount] do
    let b := keptRev[liveCount - 1 - j]!
    let (ty', _, _) := substInlined inlineMap b.type
    let (val', dv, nv) := substInlined inlineMap b.val
    if refCount.getD b.fvar 0 == 1 && dv < 12 && nv <= 128 then
      inlineMap := inlineMap.insert b.fvar (val', dv + 1, nv)
    else
      emitted := emitted.push { b with type := ty', val := val' }
  let (body', _, _) := substInlined inlineMap body
  let k := emitted.size
  let mut idxOf : Std.HashMap FVarId Nat := {}
  for j in [:k] do
    idxOf := idxOf.insert emitted[j]!.fvar j
  let mut acc := abstractFVars idxOf k body'
  for revIdx in [:k] do
    let j := k - 1 - revIdx
    let b := emitted[j]!
    let ty'' := abstractFVars idxOf j b.type
    let val'' := abstractFVars idxOf j b.val
    acc := mkLet b.name ty'' val'' acc
  return (acc, liveCount, k)

def wrapLiveBindings (entries : Array LetEntry) (body : Expr) : Expr :=
  (wrapLiveBindingsWithStats entries body).1

private def isProofBindingName (nm : Name) : Bool :=
  let s := nm.toString
  s.startsWith "_hd_" || s.startsWith "_hp_" || s.startsWith "_hq_" ||
  s.startsWith "_hs_" || s.startsWith "_hn_" || s.startsWith "_hu_" ||
  s.startsWith "_hdu_" || s.startsWith "_heq_" || s.startsWith "_hdef_"

private partial def collectFVarsArray (out : Array FVarId) (e : Expr) : Array FVarId :=
  if !e.hasFVar then out
  else match e with
  | .fvar fid => out.push fid
  | .app f a => collectFVarsArray (collectFVarsArray out f) a
  | .lam _ d b _ => collectFVarsArray (collectFVarsArray out d) b
  | .forallE _ d b _ => collectFVarsArray (collectFVarsArray out d) b
  | .letE _ t v b _ => collectFVarsArray (collectFVarsArray (collectFVarsArray out t) v) b
  | .mdata _ b => collectFVarsArray out b
  | .proj _ _ b => collectFVarsArray out b
  | _ => out

/-- Wrap the exact transitive live cone of `rootVal` inside `kept`, replacing any `FVarId`
present in `constMap` by its already-kernel-checked top-level auxiliary theorem constant. -/
private def wrapCone (kept : Array LetEntry) (fvarToIdx : Std.HashMap FVarId Nat)
    (rootVal : Expr) (constMap : Std.HashMap FVarId Expr) : Expr × Nat × Nat := Id.run do
  let mut refCount : Std.HashMap FVarId Nat := countFVars {} false rootVal
  let mut visited : Std.HashSet Nat := {}
  let mut idxs : Array Nat := #[]
  let mut stack : Array Nat := #[]
  for fid in collectFVarsArray #[] rootVal do
    if !constMap.contains fid then
      if let some idx := fvarToIdx[fid]? then
        if !visited.contains idx then
          visited := visited.insert idx
          stack := stack.push idx
  while !stack.isEmpty do
    let idx := stack.back!
    stack := stack.pop
    idxs := idxs.push idx
    let b := kept[idx]!
    refCount := countFVars (countFVars refCount false b.type) false b.val
    for fid in collectFVarsArray (collectFVarsArray #[] b.type) b.val do
      if !constMap.contains fid then
        if let some depIdx := fvarToIdx[fid]? then
          if !visited.contains depIdx then
            visited := visited.insert depIdx
            stack := stack.push depIdx
  let sorted := idxs.qsort (· < ·)
  let liveCount := sorted.size
  let mut inlineMap : Std.HashMap FVarId (Expr × Nat × Nat) := {}
  for (fid, cExpr) in constMap.toList do
    inlineMap := inlineMap.insert fid (cExpr, 0, 1)
  let mut emitted : Array LetEntry := #[]
  for idx in sorted do
    let b := kept[idx]!
    let (ty', _, _) := substInlined inlineMap b.type
    let (val', dv, nv) := substInlined inlineMap b.val
    if refCount.getD b.fvar 0 == 1 && dv < 12 && nv <= 128 then
      inlineMap := inlineMap.insert b.fvar (val', dv + 1, nv)
    else
      emitted := emitted.push { b with type := ty', val := val' }
  let (body', _, _) := substInlined inlineMap rootVal
  let k := emitted.size
  let mut idxOf : Std.HashMap FVarId Nat := {}
  for j in [:k] do
    idxOf := idxOf.insert emitted[j]!.fvar j
  let mut acc := abstractFVars idxOf k body'
  for revIdx in [:k] do
    let j := k - 1 - revIdx
    let b := emitted[j]!
    let ty'' := abstractFVars idxOf j b.type
    let val'' := abstractFVars idxOf j b.val
    acc := mkLet b.name ty'' val'' acc
  return (acc, liveCount, k)

/-- Fast bounded BFS returning `(totalInCone, newUncovered, visitedIdxs, gen')` for `rootExpr`,
stopping at `constMap` or as soon as `totalInCone >= limit`. Uses an O(1) generation-stamped
`Array UInt32` (`gen`) instead of allocating a `Std.HashSet` on every probe (~30x faster!). -/
private def coneStatsFast (kept : Array LetEntry) (fvarToIdx : Std.HashMap FVarId Nat)
    (rootExpr : Expr) (constMap : Std.HashMap FVarId Expr) (covered : Array Bool)
    (gen : Array UInt32) (curGen : UInt32) (limit : Nat) :
    Nat × Nat × Array Nat × Array UInt32 := Id.run do
  let mut gen := gen
  let mut idxs : Array Nat := #[]
  let mut stack : Array Nat := #[]
  let mut newCnt : Nat := 0
  for fid in collectFVarsArray #[] rootExpr do
    if !constMap.contains fid then
      if let some idx := fvarToIdx[fid]? then
        if gen[idx]! != curGen then
          gen := gen.set! idx curGen
          idxs := idxs.push idx
          if !covered[idx]! then newCnt := newCnt + 1
          stack := stack.push idx
  while !stack.isEmpty do
    if idxs.size >= limit then return (idxs.size, newCnt, idxs, gen)
    let idx := stack.back!
    stack := stack.pop
    let b := kept[idx]!
    for fid in collectFVarsArray (collectFVarsArray #[] b.type) b.val do
      if !constMap.contains fid then
        if let some depIdx := fvarToIdx[fid]? then
          if gen[depIdx]! != curGen then
            gen := gen.set! depIdx curGen
            idxs := idxs.push depIdx
            if !covered[depIdx]! then newCnt := newCnt + 1
            stack := stack.push depIdx
  return (idxs.size, newCnt, idxs, gen)

/-- O(N) closed-theorem chunking wrapper: scans live entries in topological order with a
`covered`-set + stride guard (at most `m / skipStep` BFS probes total, < 5s) and extracts
closed `Prop` cones that cover `≥ minNewLive` brand-new entries (with `emit ≤ maxEmit < 2^20`)
as standalone kernel-checked private `Declaration.thmDecl`s via `Lean.addDecl`. -/
def wrapLiveBindingsChunked (entries : Array LetEntry) (body : Expr)
    (minNewLive : Nat := 100000) (maxConeLive : Nat := 2400000) (maxEmit : Nat := 850000) :
    MetaM (Expr × Nat × Nat × Nat) := do
  -- Pass 1: global backward liveness from `body`
  let mut refCount : Std.HashMap FVarId Nat := countFVars {} false body
  let mut keptRev : Array LetEntry := #[]
  for i in [:entries.size] do
    let b := entries[entries.size - 1 - i]!
    if refCount.getD b.fvar 0 > 0 then
      keptRev := keptRev.push b
      refCount := countFVars (countFVars refCount false b.type) false b.val
  let m := keptRev.size
  let mut kept : Array LetEntry := Array.mkEmpty m
  let mut fvarToIdx : Std.HashMap FVarId Nat := {}
  for j in [:m] do
    let b := keptRev[m - 1 - j]!
    kept := kept.push b
    fvarToIdx := fvarToIdx.insert b.fvar j
  -- Fast path: if total live entries <= 1.8M, wrap directly in one shot
  if m <= 1800000 then
    let (pf, lc, ec) := wrapCone kept fvarToIdx body {}
    traceLog s!"[chunked] single-shot totalLive={m} emit={ec}"
    return (pf, lc, ec, 0)
  -- Pass 2: linear-time bottom-up size estimate `est` (filters out tiny closed leaves in O(1))
  let mut est : Array Nat := Array.replicate m 0
  let mut closedCount : Nat := 0
  for j in [:m] do
    let b := kept[j]!
    let mut w : Nat := 1
    let mut seenDep : Std.HashSet Nat := {}
    for fid in collectFVarsArray (collectFVarsArray #[] b.type) b.val do
      if let some depIdx := fvarToIdx[fid]? then
        if !seenDep.contains depIdx then
          seenDep := seenDep.insert depIdx
          w := min 3000000 (w + est[depIdx]!)
    est := est.set! j w
    if isProofBindingName b.name && !b.type.hasFVar && !b.type.hasMVar && !b.type.hasLevelParam then
      closedCount := closedCount + 1
  traceLog s!"[chunked] totalLive={m} (entries={entries.size}), closedProps={closedCount}"
  -- Pass 3: stride-bounded covered-set extraction (O(1) generation-stamped BFS!)
  let mut constMap : Std.HashMap FVarId Expr := {}
  let mut covered : Array Bool := Array.replicate m false
  let mut gen : Array UInt32 := Array.replicate m 0
  let mut curGen : UInt32 := 0
  let mut nextProbeIdx : Nat := 0
  let mut chunks : Nat := 0
  for j in [:m] do
    if j < nextProbeIdx then continue
    if est[j]! < minNewLive then continue
    let b := kept[j]!
    if !(isProofBindingName b.name && !b.type.hasFVar && !b.type.hasMVar && !b.type.hasLevelParam) then
      continue
    curGen := curGen + 1
    let (totLive, newLive, coneIdxs, gen') := coneStatsFast kept fvarToIdx b.val constMap covered gen curGen (maxConeLive + 1)
    gen := gen'
    if totLive > maxConeLive then
      nextProbeIdx := j + 150000
      continue
    if newLive < minNewLive then
      nextProbeIdx := j + 100000
      continue
    let (conePf, coneLive, coneEmit) := wrapCone kept fvarToIdx b.val constMap
    if coneEmit > maxEmit then
      nextProbeIdx := j + 50000
      continue
    let t0 ← IO.monoMsNow
    let auxName ← Lean.mkAuxDeclName (kind := `_smallJ_chunk)
    Lean.addDecl (Declaration.thmDecl {
      name := auxName
      levelParams := []
      type := b.type
      value := conePf
    })
    let t1 ← IO.monoMsNow
    chunks := chunks + 1
    traceLog s!"[chunk #{chunks}] {auxName} (idx={j}/{m}) live={coneLive} newLive={newLive} emit={coneEmit} addDecl={t1 - t0}ms"
    constMap := constMap.insert b.fvar (mkConst auxName)
    for k in coneIdxs do
      covered := covered.set! k true
    covered := covered.set! j true
    nextProbeIdx := j + 50000
  let (finalPf, finalLive, finalEmit) := wrapCone kept fvarToIdx body constMap
  traceLog s!"[chunked] done: chunks={chunks}, finalLive={finalLive}, finalEmit={finalEmit}"
  return (finalPf, finalLive, finalEmit, chunks)

/-- Combine unary combinator proof for both `.const` and `.param` bounds. -/
def mkUnaryProof (bVar? : Option Expr) (cConst cParam : Name) (fConst : Nat → Nat)
    (arg : Expr) (b : Bound) (pf : Expr) : Bound × Expr :=
  match b with
  | .const d => (.const (fConst d), mkApp3 (mkConst cConst) arg (mkNatLit d) pf)
  | .param d =>
    match bVar? with
    | some bVar => (.param (fConst d), mkApp4 (mkConst cParam) arg bVar (mkNatLit d) pf)
    | none => (.const (fConst d), mkApp3 (mkConst cConst) arg (mkNatLit d) pf)

/-- Combine binary combinator proof for all 4 combinations of `.const`/`.param`. -/
def mkBinaryProof (bVar? : Option Expr) (cCC cCP cPC cPP : Name) (fBin : Nat → Nat → Nat)
    (a b : Expr) (ba bb : Bound) (pfa pfb : Expr) : Bound × Expr :=
  match ba, bb, bVar? with
  | .const da, .const db, _ =>
    (.const (fBin da db), mkApp6 (mkConst cCC) a b (mkNatLit da) (mkNatLit db) pfa pfb)
  | .const da, .param db, some bVar =>
    (.param (fBin da db), mkAppN (mkConst cCP) #[a, b, bVar, mkNatLit da, mkNatLit db, pfa, pfb])
  | .param da, .const db, some bVar =>
    (.param (fBin da db), mkAppN (mkConst cPC) #[a, b, bVar, mkNatLit da, mkNatLit db, pfa, pfb])
  | .param da, .param db, some bVar =>
    (.param (fBin da db), mkAppN (mkConst cPP) #[a, b, bVar, mkNatLit da, mkNatLit db, pfa, pfb])
  | .const da, .param db, none =>
    (.const (fBin da db), mkApp6 (mkConst cCC) a b (mkNatLit da) (mkNatLit db) pfa pfb)
  | .param da, .const db, none =>
    (.const (fBin da db), mkApp6 (mkConst cCC) a b (mkNatLit da) (mkNatLit db) pfa pfb)
  | .param da, .param db, none =>
    (.const (fBin da db), mkApp6 (mkConst cCC) a b (mkNatLit da) (mkNatLit db) pfa pfb)

/-- Match `lhs ≤ rhs` robustly (ignoring `mdata`). -/
def matchLe? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf ``LE.le && e.getAppNumArgs == 4 then
    let args := e.getAppArgs
    some (args[2]!, args[3]!)
  else none

/-- Normalize named `Prod.fst`/`Prod.snd` to `.proj` for structural comparison in hypothesis lookup. -/
partial def normProj (e : Expr) : Expr :=
  match e.consumeMData with
  | .app f a =>
    let fn := e.consumeMData.getAppFn
    let args := e.consumeMData.getAppArgs
    if fn.isConstOf ``Prod.fst && args.size >= 3 then
      mkAppN (.proj ``Prod 0 (normProj args[2]!)) (args.extract 3 args.size |>.map normProj)
    else if fn.isConstOf ``Prod.snd && args.size >= 3 then
      mkAppN (.proj ``Prod 1 (normProj args[2]!)) (args.extract 3 args.size |>.map normProj)
    else
      .app (normProj f) (normProj a)
  | .proj s i x => .proj s i (normProj x)
  | x => x

/-- Resolve `fvarDef` with DAG memoization and a node budget (never blows up exponentially on shared DAGs!). -/
partial def expandSynth (fuel : Nat) (e : Expr) : M Expr := do
  let fvarDef := (← get).fvarDef
  let rec go (d : Nat) (x : Expr) : StateM (Std.HashMap Expr Expr × Nat) Expr := do
    if d == 0 || !x.hasFVar then return x
    let (memo, rem) ← get
    if rem == 0 then return x
    if let some r := memo[x]? then return r
    set (memo, rem - 1)
    let r ← match x with
      | .fvar fid =>
        match fvarDef[fid]? with
        | some (_, v) => go (d - 1) v
        | none => pure x
      | .app f a => pure (.app (← go (d - 1) f) (← go (d - 1) a))
      | .proj s i y => pure (.proj s i (← go (d - 1) y))
      | .mdata _ b => go d b
      | _ => pure x
    modify fun (m, rem') => (m.insert x r, rem')
    return r
  return (go fuel e).run' ({}, 4000)

/-- Find a local hypothesis `h : treeDepth tv ≤ B` (or `≤ B + c` or `≤ k`) in the local context. -/
def findTreeDepthHyp? (tv : Expr) : M (Option (Bound × Expr)) := do
  let bVar? := (← get).bVar?
  let tvExp ← expandSynth 8 tv
  let tvNorm := normProj tvExp
  let tvHead := tvNorm.getAppFn
  for d? in (← getLCtx).decls do
    if let some d := d? then
      if d.isAuxDecl || d.isImplementationDetail then continue
      if let some (lhs, rhs) := matchLe? d.type then
        if let .app (.const ``QL.MLKEMn256.treeDepth _) t := lhs.consumeMData then
          let tNorm := normProj t
          let matched ← do
            if t == tv || tNorm == tvNorm then pure true
            else if tNorm.getAppFn == tvHead || tvHead.isProj || tNorm.isProj then
              withTransparency .reducible (isDefEq t tvExp)
            else pure false
          if matched then
            if let some k := natLit? rhs then
              return some (.const k, d.toExpr)
            if let some bVar := bVar? then
              if rhs == bVar then
                return some (.param 0, d.toExpr)
              if let .app (.app (.const ``Nat.add _) b') kExpr := rhs.consumeMData then
                if b' == bVar then
                  if let some k := natLit? kExpr then
                    return some (.param k, d.toExpr)
              if let .app (.app (.app (.app (.app (.app (.const ``HAdd.hAdd _) _) _) _) _) b') kExpr := rhs.consumeMData then
                if b' == bVar then
                  if let some k := natLit? kExpr then
                    return some (.param k, d.toExpr)
  return none

/-- Prove `n.size ≤ k` via GMP `Nat.decLt n (2 ^ k)` + `Nat.size_le.mpr` (zero `Nat.size` reduction). -/
def mkNatSizeLeProof (n k : Nat) : Expr :=
  let twoPowK := mkApp2 (mkConst ``Nat.pow) (mkNatLit 2) (mkNatLit k)
  let ltProp := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit n) twoPowK
  let ltDec := mkApp2 (mkConst ``Nat.decLt) (mkNatLit n) twoPowK
  let hlt := mkApp3 (mkConst ``of_decide_eq_true) ltProp ltDec
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  mkApp4 (mkConst ``Iff.mpr)
    (mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat)
      (mkApp (mkConst ``Nat.size) (mkNatLit n)) (mkNatLit k))
    ltProp
    (mkApp2 (mkConst ``Nat.size_le) (mkNatLit n) (mkNatLit k))
    hlt

/-- Prove `a ≤ b` on `Nat` literals via GMP `Nat.decLe`. -/
def mkNatLeProof (a b : Nat) : Expr :=
  let pProp := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) (mkNatLit a) (mkNatLit b)
  let decInst := mkApp2 (mkConst ``Nat.decLe) (mkNatLit a) (mkNatLit b)
  mkApp3 (mkConst ``of_decide_eq_true) pProp decInst
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))

/-- Core recursive `treeDepth` proof producer. -/
partial def proveDepthCore (extraStop : Name → Bool) (hook : BoundaryHook M) (e : Expr)
    (expose? : Option (Expr → M (Expr × Option Expr)) := none) :
    M (Bound × Expr) := do
  if let some res := (← get).depthCache[e]? then return res
  -- Check local hypothesis BEFORE unfolding (supports `h : treeDepth d.1.1 ≤ B`!).
  if let some hyp ← findTreeDepthHyp? e then
    modify fun s => { s with depthCache := s.depthCache.insert e hyp }
    return hyp
  let (tv, heq?) ← match expose? with
    | some expose => expose e
    | none => pure (← whnfCBN extraStop e, none)
  let wrapEq (res : Bound × Expr) : M (Bound × Expr) := do
    match heq? with
    | none =>
      if tv != e then modify fun s => { s with depthCache := s.depthCache.insert e res }
      return res
    | some heq =>
      let (b, pf) := res
      let bVar? := (← get).bVar?
      let pf' := match b, bVar? with
        | .const d, _ => mkApp5 (mkConst ``td_of_eq) e tv (mkNatLit d) heq pf
        | .param d, some bVar => mkApp6 (mkConst ``td_of_eq_p) e tv bVar (mkNatLit d) heq pf
        | .param d, none => mkApp5 (mkConst ``td_of_eq) e tv (mkNatLit d) heq pf
      emitProof e b pf'
  if tv != e then
    if let some res := (← get).depthCache[tv]? then
      return ← wrapEq res
    if let some hyp ← findTreeDepthHyp? tv then
      modify fun s => { s with depthCache := s.depthCache.insert tv hyp }
      return ← wrapEq hyp
  -- Custom boundary hook (for `un_const.xcore`, `un_pow.xcore`, `pol_val.xcore`, `Ctx.Unary.*`, etc.)
  if let some (b, pf) ← hook tv then
    let res ← emitProof tv b pf
    return ← wrapEq res
  let bVar? := (← get).bVar?
  let fn := tv.getAppFn
  let args := tv.getAppArgs
  let (b, pf) ← do
    if fn.isConstOf ``QL.Enc.enc && args.size >= 3 then
      let α ← expandSynth 128 args[0]!
      let a := args[2]!
      if α.isConstOf ``QL.BinaryTree then
        let res ← proveDepthCore extraStop hook a expose?
        return ← wrapEq res
      else if α.isConstOf ``Unit then
        pure (.const 0, mkApp (mkConst ``td_enc_unit) a)
      else if α.isConstOf ``Bool then
        pure (.const 1, mkApp (mkConst ``td_enc_bool) a)
      else if let .app (.const ``Fin _) nExpr := α.consumeMData then
        let nExp ← expandSynth 64 nExpr
        if let some n := natLit? nExp then
          let k := Nat.size n
          pure (.const (k + 1),
            mkApp4 (mkConst ``td_enc_fin_of_size) nExpr (mkNatLit k) (mkNatSizeLeProof n k) a)
        else
          throwError "proveDepthCore: non-literal n in Enc (Fin n): {nExp}"
      else if let .app (.const ``Finset _) (.app (.const ``Fin _) nExpr) := α.consumeMData then
        let nExp ← expandSynth 64 nExpr
        if let some n := natLit? nExp then
          let k := Nat.size n
          pure (.const (n + k + 1),
            mkApp4 (mkConst ``td_enc_finset_fin_of_size) nExpr (mkNatLit k) (mkNatSizeLeProof n k) a)
        else
          throwError "proveDepthCore: non-literal n in Enc (Finset (Fin n)): {nExp}"
      else if α.isConstOf ``Nat then
        let aExp ← expandSynth 128 a
        if let some n := natLit? aExp then
          let k := Nat.size n
          pure (.const (k + 1), mkApp3 (mkConst ``td_enc_nat_of_size) a (mkNatLit k) (mkNatSizeLeProof n k))
        else
          -- Check local context for `h : a.size ≤ B` or `h : a.size ≤ k`
          let mut found? : Option (Bound × Expr) := none
          let aNorm := normProj aExp
          for d? in (← getLCtx).decls do
            if found?.isNone then
              if let some d := d? then
                if d.isAuxDecl || d.isImplementationDetail then continue
                if let some (lhs, rhs) := matchLe? d.type then
                  if let .app (.const ``Nat.size _) n' := lhs.consumeMData then
                    let matched ← do
                      if n' == a || n' == aExp || normProj n' == aNorm then pure true
                      else withTransparency .reducible (isDefEq n' aExp)
                    if matched then
                      if let some k := natLit? rhs then
                        found? := some (.const (k + 1),
                          mkApp3 (mkConst ``td_enc_nat_of_size) a (mkNatLit k) d.toExpr)
                      else if bVar? == some rhs then
                        found? := some (.param 1,
                          mkApp3 (mkConst ``td_enc_nat_of_size) a rhs d.toExpr)
          match found? with
          | some res => pure res
          | none =>
            -- Closed small Nat constant fallback (e.g. `QL.Const.CA`, `2^k`, `QL.Compile.spot ...`)
            if aExp.hasFVar then
              throwError "proveDepthCore: Nat in QL.enc has fvar after expandSynth: {aExp}"
            let r ← withHeartbeatBudget 50000 <|
              withTransparency .default (Meta.reduce aExp (explicitOnly := false) (skipProofs := true))
            if let some n := natLit? r then
              let k := Nat.size n
              pure (.const (k + 1), mkApp3 (mkConst ``td_enc_nat_of_size) a (mkNatLit k) (mkNatSizeLeProof n k))
            else
              throwError "proveDepthCore: non-closed Nat in QL.enc: {aExp}"
      else
        -- Closed small constant `QL.enc c` of any other type (Int, Rat, List Nat, Crypto.Gate, etc.)
        let tvExp ← expandSynth 128 tv
        if tvExp.hasFVar then
          throwError "proveDepthCore: Enc node of type {α} has fvar after expandSynth: {tvExp}"
        let tdExpr := mkApp (mkConst ``QL.MLKEMn256.treeDepth) tvExp
        let r1 ← tryCatchRuntimeEx
          (withHeartbeatBudget 100000 <|
            withTransparency .default (Meta.reduce tdExpr (explicitOnly := false) (skipProofs := true)))
          (fun _ => pure (mkConst ``Unit.unit))
        if let some d := natLit? r1 then
          pure (.const d, mkApp (mkConst ``Nat.le_refl) (mkNatLit d))
        else
          let r2 ← tryCatchRuntimeEx
            (withHeartbeatBudget 100000 <|
              withTransparency .all (Meta.reduce tdExpr (explicitOnly := false) (skipProofs := true)))
            (fun _ => pure (mkConst ``Unit.unit))
          if let some d := natLit? r2 then
            pure (.const d, mkApp (mkConst ``Nat.le_refl) (mkNatLit d))
          else
            throwError "proveDepthCore: could not reduce closed Enc node of type {α}: {tvExp}"
    else match tv with
      | .const ``QL.BinaryTree.nil _ => pure (.const 0, mkConst ``td_nil)
      | .const ``QL.BinaryTree.id _ => pure (.const 1, mkConst ``td_id)
      | .const ``QL.BinaryTree.fst _ => pure (.const 3, mkConst ``td_fst)
      | .const ``QL.BinaryTree.snd _ => pure (.const 4, mkConst ``td_snd)
      | .const ``QL.BinaryTree.apply _ => pure (.const 11, mkConst ``td_apply)
      | .const ``QL.BinaryTree.circ _ => pure (.const 12, mkConst ``td_circ)
      | .const ``QL.BinaryTree.spillC _ => pure (.const 32, mkConst ``td_spillC)
      | .const ``QL.BinaryTree.stampC _ => pure (.const 16, mkConst ``td_stampC)
      | .const ``QL.BinaryTree.noteC _ => pure (.const 34, mkConst ``td_noteC)
      | .const ``QL.BinaryTree.stopC _ => pure (.const 17, mkConst ``td_stopC)
      | .const ``QL.BinaryTree.turnC _ => pure (.const 18, mkConst ``td_turnC)
      | .const ``QL.BinaryTree.popC _ => pure (.const 14, mkConst ``td_popC)
      | .const ``QL.BinaryTree.pushC _ => pure (.const 13, mkConst ``td_pushC)
      | .const ``QL.BinaryTree.endC _ => pure (.const 15, mkConst ``td_endC)
      | .const ``QL.BinaryTree.layC _ => pure (.const 21, mkConst ``td_layC)
      | .const ``QL.allCode _ => pure (.const 19, mkConst ``td_allCode)
      | .const ``QL.Tm.ghostCode _ => pure (.const 38, mkConst ``td_ghostCode)
      | .app (.const ``QL.BinaryTree.ofUnary _) nExpr =>
        let nExp ← expandSynth 6 nExpr
        if let some n := natLit? nExp then
          pure (.const n, mkApp (mkConst ``td_ofUnary) nExpr)
        else
          throwError "proveDepthCore: non-literal ofUnary: {nExp}"
      | .app (.const ``QL.Machine.hosted _) c =>
        let (bc, pfc) ← proveDepthCore extraStop hook c expose?
        match bc with
        | .const dc => pure (.const (max 7 (max 15 dc + 1) + 1), mkApp3 (mkConst ``td_hosted) c (mkNatLit dc) pfc)
        | .param _ => throwError "proveDepthCore: parametric hosted not expected"
      | .app (.const ``QL.BinaryTree.quote _) a =>
        let (ba, pfa) ← proveDepthCore extraStop hook a expose?
        pure (mkUnaryProof bVar? ``td_quote ``td_quote_p (fun d => max 1 d + 1) a ba pfa)
      | .app (.const ``QL.BinaryTree.loop _) a =>
        let (ba, pfa) ← proveDepthCore extraStop hook a expose?
        pure (mkUnaryProof bVar? ``td_loop ``td_loop_p (fun d => max 9 d + 1) a ba pfa)
      | .app (.app (.const ``QL.BinaryTree.cons _) a) b =>
        let (ba, pfa) ← proveDepthCore extraStop hook a expose?
        let (bb, pfb) ← proveDepthCore extraStop hook b expose?
        pure (mkBinaryProof bVar? ``td_cons ``td_cons_cp ``td_cons_pc ``td_cons_pp
          (fun da db => max da db + 1) a b ba bb pfa pfb)
      | .app (.app (.const ``QL.BinaryTree.pair _) a) b =>
        let (ba, pfa) ← proveDepthCore extraStop hook a expose?
        let (bb, pfb) ← proveDepthCore extraStop hook b expose?
        pure (mkBinaryProof bVar? ``td_pair ``td_pair_cp ``td_pair_pc ``td_pair_pp
          (fun da db => max 4 (max da db + 1) + 1) a b ba bb pfa pfb)
      | .app (.app (.const ``QL.BinaryTree.comp _) a) b =>
        let (ba, pfa) ← proveDepthCore extraStop hook a expose?
        let (bb, pfb) ← proveDepthCore extraStop hook b expose?
        pure (mkBinaryProof bVar? ``td_comp ``td_comp_cp ``td_comp_pc ``td_comp_pp
          (fun da db => max 7 (max da db + 1) + 1) a b ba bb pfa pfb)
      | .app (.app (.const ``QL.BinaryTree.cond _) a) b =>
        let (ba, pfa) ← proveDepthCore extraStop hook a expose?
        let (bb, pfb) ← proveDepthCore extraStop hook b expose?
        pure (mkBinaryProof bVar? ``td_cond ``td_cond_cp ``td_cond_pc ``td_cond_pp
          (fun da db => max 8 (max da db + 1) + 1) a b ba bb pfa pfb)
      | .app (.app (.const ``QL.BinaryTree.before _) z) c =>
        let (bz, pfz) ← proveDepthCore extraStop hook z expose?
        let (bc, pfc) ← proveDepthCore extraStop hook c expose?
        pure (mkBinaryProof bVar? ``td_before ``td_before_cp ``td_before_pc ``td_before_pp
          (fun dz dc => max 7 (max (max 4 (max 3 (max 7 (max 4 dz + 1) + 1) + 1) + 1) dc + 1) + 1)
          z c bz bc pfz pfc)
      | .app (.app (.const ``QL.BinaryTree.feed _) k) d =>
        let (bk, pfk) ← proveDepthCore extraStop hook k expose?
        let (bd, pfd) ← proveDepthCore extraStop hook d expose?
        pure (mkBinaryProof bVar? ``td_feed ``td_feed_cp ``td_feed_pc ``td_feed_pp
          (fun dk dd => max 7 (max (max 4 (max (max 1 dk + 1) 1 + 1) + 1) dd + 1) + 1)
          k d bk bd pfk pfd)
      | .app (.app (.const ``QL.BinaryTree.seq _) c) d =>
        let (bc, pfc) ← proveDepthCore extraStop hook c expose?
        let (bd, pfd) ← proveDepthCore extraStop hook d expose?
        pure (mkBinaryProof bVar? ``td_seq ``td_seq_cp ``td_seq_pc ``td_seq_pp
          (fun dc dd => max (max dc dd) 12 + 8) c d bc bd pfc pfd)
      | .app (.app (.const ``QL.Tape.entering _) I) c =>
        let (bI, pfI) ← proveDepthCore extraStop hook I expose?
        let (bc, pfc) ← proveDepthCore extraStop hook c expose?
        pure (mkBinaryProof bVar? ``td_entering ``td_entering_cp ``td_entering_pc ``td_entering_pp
          (fun dI dc => max (max dI dc) 20 + 14) I c bI bc pfI pfc)
      | _ =>
        if fn.isConstOf ``ite && args.size == 5 then
          let cProp := args[1]!
          let decInst := args[2]!
          let tBr := args[3]!
          let eBr := args[4]!
          let (bt, pft) ← proveDepthCore extraStop hook tBr expose?
          let (be, pfe) ← proveDepthCore extraStop hook eBr expose?
          match bt, be, bVar? with
          | .const dt, .const de, _ =>
            pure (.const (max dt de),
              mkAppN (mkConst ``td_ite) #[cProp, decInst, tBr, eBr, mkNatLit dt, mkNatLit de, pft, pfe])
          | .const dt, .param de, some bVar =>
            pure (.param (max dt de),
              mkAppN (mkConst ``td_ite_cp) #[cProp, decInst, tBr, eBr, bVar, mkNatLit dt, mkNatLit de, pft, pfe])
          | .param dt, .const de, some bVar =>
            pure (.param (max dt de),
              mkAppN (mkConst ``td_ite_pc) #[cProp, decInst, tBr, eBr, bVar, mkNatLit dt, mkNatLit de, pft, pfe])
          | .param dt, .param de, some bVar =>
            pure (.param (max dt de),
              mkAppN (mkConst ``td_ite_pp) #[cProp, decInst, tBr, eBr, bVar, mkNatLit dt, mkNatLit de, pft, pfe])
          | _, _, none =>
            let dt := match bt with | .const d | .param d => d
            let de := match be with | .const d | .param d => d
            pure (.const (max dt de),
              mkAppN (mkConst ``td_ite) #[cProp, decInst, tBr, eBr, mkNatLit dt, mkNatLit de, pft, pfe])
        else if fn.isConstOf ``QL.BinaryTree.bits && args.size == 1 then
          let tvExp ← expandSynth 128 tv
          if tvExp.hasFVar then
            throwError "proveDepthCore: BinaryTree.bits has fvar: {tvExp}"
          let tdExpr := mkApp (mkConst ``QL.MLKEMn256.treeDepth) tvExp
          let r ← tryCatchRuntimeEx
            (withHeartbeatBudget 100000 <|
              withTransparency .default (Meta.reduce tdExpr (explicitOnly := false) (skipProofs := true)))
            (fun _ => pure (mkConst ``Unit.unit))
          if let some d := natLit? r then
            pure (.const d, mkApp (mkConst ``Nat.le_refl) (mkNatLit d))
          else
            throwError "proveDepthCore: could not reduce BinaryTree.bits: {tvExp}"
        else if fn.isConstOf ``QL.TreeEx.code && args.size == 1 then
          let tvExp ← expandSynth 128 tv
          if tvExp.hasFVar then
            throwError "proveDepthCore: TreeEx.code has fvar: {tvExp}"
          let tdExpr := mkApp (mkConst ``QL.MLKEMn256.treeDepth) tvExp
          let r ← tryCatchRuntimeEx
            (withHeartbeatBudget 200000 <|
              withTransparency .default (Meta.reduce tdExpr (explicitOnly := false) (skipProofs := true)))
            (fun _ => pure (mkConst ``Unit.unit))
          if let some d := natLit? r then
            pure (.const d, mkApp (mkConst ``Nat.le_refl) (mkNatLit d))
          else
            throwError "proveDepthCore: could not reduce TreeEx.code: {tvExp}"
        else
          -- Safe closed-constant BinaryTree fallback (e.g. small fixed helper codes)
          let tvExp ← expandSynth 64 tv
          let bad := tvExp.hasFVar || (tvExp.find? fun sub =>
            match sub with
            | .const nm _ =>
              let s := nm.toString
              s.endsWith ".xdata" || s.endsWith ".xcore" || s.startsWith "QL.Pol." ||
              s.startsWith "QL.MLKEMn256.smallJ"
            | _ => false).isSome
          if !bad then
            let tdExpr := mkApp (mkConst ``QL.MLKEMn256.treeDepth) tvExp
            let r ← tryCatchRuntimeEx
              (withHeartbeatBudget 100000 <|
                withTransparency .default (Meta.reduce tdExpr (explicitOnly := false) (skipProofs := true)))
              (fun _ => pure (mkConst ``Unit.unit))
            if let some d := natLit? r then
              pure (.const d, mkApp (mkConst ``Nat.le_refl) (mkNatLit d))
            else
              throwError "proveDepthCore: unhandled BinaryTree node: {tv}"
          else
            throwError "proveDepthCore: unhandled BinaryTree node: {tv}"
  let res ← emitProof tv b pf
  return ← wrapEq res

end DepthCoreMeta

end QL.MLKEMn256
