/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.MLKEMn256.SmallJ.Summary

/-!
# `Pol.subst`: the substitution table, `substMon`, and products of bounds

`Pol.subst P σ` replaces every size index by a bound for it:

    subst P σ = sum (P.tiers.flatMap fun t =>
      (mul (one t.factor []) (largest (t.monos.map (substMon (recall known σ) 0)))).tiers)

with `known = table P.top.length σ`.  `substMon` walks a monomial and multiplies, for each of its
factors `a`, a `Power a` of the corresponding substitution component; `largest` then collapses the
list of bounds.

Two things are hypotheses rather than computations, deliberately:

* the substitution: `SubstLe σ s` says every `σ j` is bounded, `RecallLe t σ s` says the same of
  whatever the memoization table `t` hands back (a table *is* `σ`, forced lazily, so this is the
  same content, but phrased so that no `Array.get?`/`Thunk` plumbing is needed);
* the product of a monomial's factors, priced by `prodCap k s`, the `k`-fold iterate of `mulCapS`.

Each factor is a `Power` of a substitution component, and `tierPowerBits` is monotone in both
`e.lin` and `e.log` — which are both at most the monomial's degree bound — so every factor can be
priced once, at `maxPower d`.
-/

namespace QL.MLKEMn256

open QL

/-! ## 1. What the substitution supplies -/

/-- Every component of every `σ j` is bounded by `s`. -/
def SubstLe (σ : ℕ → Pol × Pol) (s : PolSummary) : Prop :=
  ∀ j, PolLe (σ j).1 s ∧ PolLe (σ j).2 s

/-- Every value the memoization table can hand back is bounded by `s`: `SubstLe` read at the
`Pol.recall` function, which is exactly what `Pol.substMon` is applied to. -/
def RecallLe (t : Array (Thunk (Pol × Pol))) (σ : ℕ → Pol × Pol) (s : PolSummary) : Prop :=
  SubstLe (Pol.recall t σ) s

/-- A table whose every thunk is bounded, over a bounded `σ`, satisfies `RecallLe`.  For
`Pol.table n σ` the thunks force exactly the `σ j`, so this is the shape that discharges it. -/
theorem recallLe_of {t : Array (Thunk (Pol × Pol))} {σ : ℕ → Pol × Pol} {s : PolSummary}
    (h : ∀ x : Thunk (Pol × Pol), PolLe x.get.1 s ∧ PolLe x.get.2 s) (hσ : SubstLe σ s) :
    RecallLe t σ s := by
  intro j
  have key : ∀ o : Option (Thunk (Pol × Pol)),
      PolLe (match o with | some x => x.get | none => σ j).1 s ∧
        PolLe (match o with | some x => x.get | none => σ j).2 s := by
    intro o
    cases o with
    | none =>
      show PolLe (σ j).1 s ∧ PolLe (σ j).2 s
      exact ⟨(hσ j).1, (hσ j).2⟩
    | some x =>
      show PolLe x.get.1 s ∧ PolLe x.get.2 s
      exact ⟨(h x).1, (h x).2⟩
  exact key (t[j]?)

/-! ## 2. Pricing one `Power` of a bounded polynomial -/

/-- The worst exponent pair whose two components are at most `d`. -/
@[reducible] def maxPower (d : ℕ) : Power := ⟨d, d⟩

theorem lin_le_deg (e : Power) : e.lin ≤ e.deg := by
  unfold Power.deg
  exact Nat.le_add_right _ _

theorem log_le_deg (e : Power) : e.log ≤ e.deg := by
  unfold Power.deg
  exact Nat.le_add_left _ _

theorem lin_le_maxPower (e : Power) {d : ℕ} (h : e.deg ≤ d) : e.lin ≤ (maxPower d).lin :=
  Nat.le_trans (lin_le_deg e) h

theorem log_le_maxPower (e : Power) {d : ℕ} (h : e.deg ≤ d) : e.log ≤ (maxPower d).log :=
  Nat.le_trans (log_le_deg e) h

/-- `tierPowerBits` is monotone in the exponent. -/
theorem tierPowerBits_mono (M w d : ℕ) {e f : Power} (h1 : e.lin ≤ f.lin) (h2 : e.log ≤ f.log) :
    tierPowerBits M w d e ≤ tierPowerBits M w d f := by
  unfold tierPowerBits
  have k1 : e.lin * (M + 6) ≤ f.lin * (M + 6) := Nat.mul_le_mul_right _ h1
  have k2 : e.log * ((M + Max.max (w * d) 1).size + 6) ≤
      f.log * ((M + Max.max (w * d) 1).size + 6) := Nat.mul_le_mul_right _ h2
  omega

/-- `tierPowerDeg` is monotone in the exponent. -/
theorem tierPowerDeg_mono {w d : ℕ} {e f : Power} (h1 : e.lin ≤ f.lin) (h2 : e.log ≤ f.log) :
    tierPowerDeg w d e ≤ tierPowerDeg w d f := by
  unfold tierPowerDeg
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)

/-- The bits cap of one factor of a monomial of degree bound `d`, priced once and for all. -/
@[reducible] def substFactorBits (s : PolSummary) (d : ℕ) : ℕ :=
  powerBits s (maxPower d)

/-- The tier cap of one factor of a monomial of degree bound `d`. -/
@[reducible] def substFactor (s : PolSummary) (d : ℕ) : PolSummary :=
  powerCap s (maxPower d)

theorem SummaryLE.trans {r s t : PolSummary} (h₁ : SummaryLE r s) (h₂ : SummaryLE s t) :
    SummaryLE r t :=
  ⟨le_trans h₁.1 h₂.1, le_trans h₁.2.1 h₂.2.1, le_trans h₁.2.2.1 h₂.2.2.1,
    le_trans h₁.2.2.2.1 h₂.2.2.2.1, le_trans h₁.2.2.2.2 h₂.2.2.2.2⟩

theorem le_max_max {a b c d : ℕ} (h₁ : a ≤ c) (h₂ : b ≤ d) : Max.max a b ≤ Max.max c d :=
  Nat.max_le.2 ⟨Nat.le_trans h₁ (Nat.le_max_left _ _), Nat.le_trans h₂ (Nat.le_max_right _ _)⟩

/-- The cap for a product of at most `k` polynomials, each bounded by `s`: `Pol.mul` applies
`mulCap` to the bits and multiplies the tier counts, so the cap is the corresponding iterate. -/
@[reducible] def prodCap : ℕ → PolSummary → PolSummary
  | 0, _ => oneCap 1 0 0 0
  | k + 1, s => mulCapS s (prodCap k s)

/-- The `k`-fold iterate of `mulCapS`, at the two arguments this file needs. -/
theorem prodCap_zero (s : PolSummary) : prodCap 0 s = oneCap 1 0 0 0 := rfl

theorem prodCap_succ (k : ℕ) (s : PolSummary) : prodCap (k + 1) s = mulCapS s (prodCap k s) := rfl

/-- `sBits` and `sTiers` are monotone in the summary order. -/
theorem sBits_mono {s t : PolSummary} (o : SummaryLE s t) : sBits s ≤ sBits t :=
  le_max_max (le_max_max o.1 o.2.2.2.1) (Nat.le_refl 4)

theorem sTiers_mono {s t : PolSummary} (o : SummaryLE s t) : sTiers s ≤ sTiers t :=
  le_max_max o.2.2.2.2 (Nat.le_refl 1)

/-- `mulCapS` is monotone in its second summary. -/
theorem SummaryLE.mulCapS_right {s t₁ t₂ : PolSummary} (o : SummaryLE t₁ t₂) :
    SummaryLE (mulCapS s t₁) (mulCapS s t₂) := by
  have hb : jBits s t₁ ≤ jBits s t₂ := le_max_max (Nat.le_refl _) (sBits_mono o)
  have ht : jTiers s t₁ ≤ jTiers s t₂ := le_max_max (Nat.le_refl _) (sTiers_mono o)
  have hd : jDeg s t₁ ≤ jDeg s t₂ := le_max_max (Nat.le_refl _) o.2.2.1
  refine ⟨le_trans (joinCap_mono 6 _ (mulCap_mono hb)) (joinCap_mono_left (Nat.mul_le_mul ht ht)),
    le_max_max (Nat.le_refl _) o.2.1, Nat.add_le_add hd hd,
    le_trans (joinCap_mono 6 _ (mulCap_mono hb)) (joinCap_mono_left (Nat.mul_le_mul ht ht)),
    Nat.mul_le_mul ht ht⟩

/-- Adding one more factor only raises the cap; no side condition on `s` is needed, because
`jTiers` is at least one whatever `s` is. -/
theorem le_prodCap (k : ℕ) {s : PolSummary} : SummaryLE (prodCap k s) (prodCap (k + 1) s) := by
  induction k with
  | zero =>
    refine ⟨le_trans (le_trans (four_le_jBits s _) (mulCap_ge _)) (joinCap_ge _ _ _),
      Nat.le_max_right _ _, Nat.zero_le _,
      le_trans (le_trans (four_le_jBits s _) (mulCap_ge _)) (joinCap_ge _ _ _),
      Nat.le_trans (by decide : (1 : ℕ) ≤ 1 * 1)
        (Nat.mul_le_mul (one_le_jTiers _ _) (one_le_jTiers _ _))⟩
  | succ k ih => exact SummaryLE.mulCapS_right ih

/-- `prodCap` is monotone in the number of factors. -/
theorem prodCap_mono {k₁ k₂ : ℕ} {s : PolSummary} (h : k₁ ≤ k₂) :
    SummaryLE (prodCap k₁ s) (prodCap k₂ s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction m with
  | zero =>
    exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | succ m ih =>
    rw [← Nat.add_assoc]
    exact SummaryLE.trans ih (le_prodCap (k₁ + m))

-- The degenerate factors of `substMon` (a monomial element of degree `0`, or the empty monomial)
-- produce `Pol.one 1 []`, whose width cap is `1`; a `prodCap` over an arbitrary `s` does not
-- control that component, so the unit is priced at `of_prod`'s base case, where the cap is the
-- closed `oneCap 1 0 0 0`.  Pricing `substMon` will therefore carry `1 ≤ s.width` explicitly.

/-- A product of exactly `l.length` polynomials, each bounded by `s`. -/
theorem PolLe.of_prod {l : List Pol} {s : PolSummary}
    (h : ∀ P ∈ l, PolLe P s) :
    PolLe (l.foldr Pol.mul (Pol.one 1 [])) (prodCap l.length s) := by
  induction l with
  | nil =>
    show PolLe (Pol.one 1 []) (oneCap 1 0 0 0)
    exact PolLe.of_one' (by decide) (by simp) (by simp) (by simp)
  | cons x r ih =>
    show PolLe (x.mul (r.foldr Pol.mul (Pol.one 1 []))) (prodCap (r.length + 1) s)
    rw [prodCap_succ]
    exact of_mul' (h x (by simp)) (ih (fun P hp => h P (by simp [hp])))

/-- A product of at most `k` polynomials, each bounded by `s`. -/
theorem PolLe.of_prod_le {l : List Pol} {s : PolSummary} {k : ℕ}
    (h : ∀ P ∈ l, PolLe P s) (hl : l.length ≤ k) :
    PolLe (l.foldr Pol.mul (Pol.one 1 [])) (prodCap k s) :=
  (of_prod h).mono_le (prodCap_mono hl)

end QL.MLKEMn256
