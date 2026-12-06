/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.MLKEMn256.SmallJ.Pol
import QL.MLKEMn256.SmallJ.Power

/-!
# Side-condition-free `PolSummary` API

The layer the stage-9 DAG evaluator talks to.  The lower modules (`SmallJ/Caps`,
`SmallJ/Tier`, `SmallJ/Pol`) are written with a *squared* summary `⟨b, w, d, b, n⟩` and carry
side conditions `4 ≤ b`, `1 ≤ n`, because that is what makes their internal inductions cheap.
Here each operation becomes a plain function on whole summaries,

    addCap maxCap mulCapS powCap shiftCap oneCap iteCap minCap : PolSummary → … → PolSummary

with a matching transfer lemma

    PolLe.of_add' : PolLe P s → PolLe Q t → PolLe (P.add Q) (addCap s t)

and **no side conditions at all**.  Those are discharged once and for all by closing a summary
upward under `safe` (one cap for bits and count, at least `4`, and at least one tier) and by
taking componentwise maxima under `join`.  A consumer therefore threads a single `PolSummary`
along a term, which is exactly the shape a fold needs.

Weakening is first-class too: `SummaryLE` is the componentwise order and `PolLe.mono_le` moves
a proof up it, so an evaluator can widen a computed summary without touching five hypotheses.

All the cap definitions are `@[reducible]`, and their fields are written out as `Max.max`
terms rather than behind `PolSummary.max`, so that a generated goal unifies against them
without any unfolding.
-/

namespace QL.MLKEMn256

open QL

/-! ## 1. Upward closure, join, and the componentwise order -/

/-- The bits/count cap of the upward closure of a summary. -/
@[reducible] def sBits (s : PolSummary) : ℕ := Max.max (Max.max s.bits s.count) 4

/-- The tier cap of the upward closure of a summary. -/
@[reducible] def sTiers (s : PolSummary) : ℕ := Max.max s.tiers 1

/-- `s` closed upward so that the squared-summary lemmas apply to it. -/
@[reducible] def safe (s : PolSummary) : PolSummary :=
  ⟨sBits s, s.width, s.maxDeg, sBits s, sTiers s⟩

theorem le_sBits (s : PolSummary) : s.bits ≤ sBits s := le_trans (le_max_left _ _) (le_max_left _ _)
theorem le_sBits' (s : PolSummary) : s.count ≤ sBits s :=
  le_trans (le_max_right _ _) (le_max_left _ _)
theorem le_sTiers (s : PolSummary) : s.tiers ≤ sTiers s := le_max_left _ _
theorem four_le_sBits (s : PolSummary) : (4 : ℕ) ≤ sBits s := le_max_right _ _
theorem one_le_sTiers (s : PolSummary) : (1 : ℕ) ≤ sTiers s := le_max_right _ _

/-- Every polynomial bounded by `s` is bounded by the upward closure of `s`. -/
theorem PolLe.to_safe {P : Pol} {s : PolSummary} (h : PolLe P s) : PolLe P (safe s) :=
  PolLe.mono h (le_sBits _) (le_refl _) (le_refl _) (le_sBits' _) (le_sTiers _)

@[reducible] def jBits (s t : PolSummary) : ℕ := Max.max (sBits s) (sBits t)
@[reducible] def jWidth (s t : PolSummary) : ℕ := Max.max s.width t.width
@[reducible] def jDeg (s t : PolSummary) : ℕ := Max.max s.maxDeg t.maxDeg
@[reducible] def jTiers (s t : PolSummary) : ℕ := Max.max (sTiers s) (sTiers t)

/-- Componentwise order on summaries. -/
def SummaryLE (s t : PolSummary) : Prop :=
  s.bits ≤ t.bits ∧ s.width ≤ t.width ∧ s.maxDeg ≤ t.maxDeg ∧ s.count ≤ t.count ∧
    s.tiers ≤ t.tiers

theorem PolLe.mono_le {P : Pol} {s t : PolSummary} (h : PolLe P s) (o : SummaryLE s t) :
    PolLe P t :=
  PolLe.mono h o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2

/-- The common upward closure of two summaries. -/
@[reducible] def join (s t : PolSummary) : PolSummary :=
  ⟨jBits s t, jWidth s t, jDeg s t, jBits s t, jTiers s t⟩

theorem le_jBits_left (s t : PolSummary) : s.bits ≤ jBits s t :=
  le_trans (le_sBits _) (le_max_left _ _)
theorem le_jBits_right (s t : PolSummary) : t.bits ≤ jBits s t :=
  le_trans (le_sBits _) (le_max_right _ _)
theorem le_jCount_left (s t : PolSummary) : s.count ≤ jBits s t :=
  le_trans (le_sBits' _) (le_max_left _ _)
theorem le_jCount_right (s t : PolSummary) : t.count ≤ jBits s t :=
  le_trans (le_sBits' _) (le_max_right _ _)
theorem four_le_jBits (s t : PolSummary) : (4 : ℕ) ≤ jBits s t :=
  le_trans (four_le_sBits _) (le_max_left _ _)
theorem one_le_jTiers (s t : PolSummary) : (1 : ℕ) ≤ jTiers s t :=
  le_trans (one_le_sTiers _) (le_max_left _ _)

/-- Both summaries embed into their join. -/
theorem SummaryLE_join_left (s t : PolSummary) : SummaryLE s (join s t) :=
  ⟨le_jBits_left _ _, le_max_left _ _, le_max_left _ _, le_jCount_left _ _,
    le_trans (le_sTiers _) (le_max_left _ _)⟩

theorem SummaryLE_join_right (s t : PolSummary) : SummaryLE t (join s t) :=
  ⟨le_jBits_right _ _, le_max_right _ _, le_max_right _ _, le_jCount_right _ _,
    le_trans (le_sTiers _) (le_max_right _ _)⟩

theorem PolLe.to_join {P Q : Pol} {s t : PolSummary} (hP : PolLe P s) (hQ : PolLe Q t) :
    PolLe P (join s t) ∧ PolLe Q (join s t) :=
  ⟨hP.mono_le (SummaryLE_join_left _ _), hQ.mono_le (SummaryLE_join_right _ _)⟩

/-- The join is above both arguments, so caps grow monotonically. -/
theorem join_le_join {s₁ s₂ t₁ t₂ : PolSummary} (hs : SummaryLE s₁ s₂) (ht : SummaryLE t₁ t₂) :
    SummaryLE (join s₁ t₁) (join s₂ t₂) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hs
  obtain ⟨b1, b2, b3, b4, b5⟩ := ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [jBits, jWidth, jDeg, jTiers, sBits, sTiers] <;> omega

/-! ## 2. One cap and one transfer lemma per operation -/

/-- `Pol.add`: the tiers of both sides are merged by `Pol.sum`. -/
@[reducible] def addCap (s t : PolSummary) : PolSummary :=
  ⟨joinCap 6 (jTiers s t + jTiers s t) (jBits s t), jWidth s t, jDeg s t,
    joinCap 6 (jTiers s t + jTiers s t) (jBits s t), jTiers s t + jTiers s t⟩

/-- Adding `Pol.add` caps. -/
theorem PolLe.of_add' {P Q : Pol} {s t : PolSummary} (hP : PolLe P s) (hQ : PolLe Q t) :
    PolLe (P.add Q) (addCap s t) := by
  obtain ⟨hp, hq⟩ := PolLe.to_join hP hQ
  exact hp.of_add hq (four_le_jBits _ _) (one_le_jTiers _ _)

/-- `Pol.max`: like `add`, with one extra `Pol.put` step per tier. -/
@[reducible] def maxCap (s t : PolSummary) : PolSummary :=
  ⟨joinCap 6 (jTiers s t + jTiers s t) (putStep (jBits s t)), jWidth s t, jDeg s t,
    joinCap 6 (jTiers s t + jTiers s t) (putStep (jBits s t)), jTiers s t + jTiers s t⟩

theorem PolLe.of_max' {P Q : Pol} {s t : PolSummary} (hP : PolLe P s) (hQ : PolLe Q t) :
    PolLe (P.max Q) (maxCap s t) := by
  obtain ⟨hp, hq⟩ := PolLe.to_join hP hQ
  exact hp.of_max hq (four_le_jBits _ _) (one_le_jTiers _ _)

/-- `Pol.mul`: tier counts multiply, degrees add. -/
@[reducible] def mulCapS (s t : PolSummary) : PolSummary :=
  ⟨joinCap 6 (jTiers s t * jTiers s t) (mulCap (jBits s t)), jWidth s t,
    jDeg s t + jDeg s t, joinCap 6 (jTiers s t * jTiers s t) (mulCap (jBits s t)),
    jTiers s t * jTiers s t⟩

theorem PolLe.of_mul' {P Q : Pol} {s t : PolSummary} (hP : PolLe P s) (hQ : PolLe Q t) :
    PolLe (P.mul Q) (mulCapS s t) := by
  obtain ⟨hp, hq⟩ := PolLe.to_join hP hQ
  exact hp.of_mul hq (four_le_jBits _ _) (one_le_jTiers _ _)

/-- The bits cap produced by `Pol.pow`. -/
@[reducible] def powBits (s : PolSummary) (c : ℕ) : ℕ :=
  c * (mulCap (Max.max (sBits s) ((sTiers s).size + 1)) + 6) + 2 +
    mulCap (Max.max (sBits s) ((sTiers s).size + 1))

/-- `Pol.pow P c`. -/
@[reducible] def powCap (s : PolSummary) (c : ℕ) : PolSummary :=
  ⟨joinCap 6 (sTiers s) (powBits s c), Max.max s.width 1, c * s.maxDeg,
    joinCap 6 (sTiers s) (powBits s c), sTiers s⟩

theorem PolLe.of_pow' {P : Pol} {s : PolSummary} (hP : PolLe P s) (c : ℕ) :
    PolLe (P.pow c) (powCap s c) :=
  hP.to_safe.of_pow (four_le_sBits _) (one_le_sTiers _)

/-- A leaf `Pol.one c A`: one tier, whose factor bits, monomial lengths, degrees and count are
given. -/
@[reducible] def oneCap (bits wmax deg len : ℕ) : PolSummary :=
  ⟨Max.max (Max.max bits len) 4, Max.max wmax 1, deg, Max.max (Max.max bits len) 4, 1⟩

theorem PolLe.of_one' {c : Factor} {A : List Monomial} {bits wmax deg len : ℕ}
    (hb : c.bits ≤ bits) (hw : ∀ m ∈ A, m.length ≤ wmax)
    (hd : ∀ m ∈ A, ∀ e ∈ m, e.deg ≤ deg) (hl : A.length ≤ len) :
    PolLe (Pol.one c A) (oneCap bits wmax deg len) :=
  PolLe.of_one (le_trans hb (le_trans (le_max_left _ _) (le_max_left _ _)))
    (le_trans hl (le_trans (le_max_right _ _) (le_max_left _ _)))
    (fun m hm => ⟨le_trans (hw m hm) (le_max_left _ _), fun e he => hd m hm e he⟩)

/-- `Pol.shift`, one more power per monomial. -/
@[reducible] def shiftCap (s : PolSummary) : PolSummary :=
  ⟨sBits s, s.width + 1, s.maxDeg, sBits s, sTiers s⟩

theorem PolLe.of_shift' {P : Pol} {s : PolSummary} (hP : PolLe P s) :
    PolLe (Pol.shift P) (shiftCap s) := hP.to_safe.of_shift

/-! ## `Pol.power` and `Pol.lg` -/

/-- The bits cap of `Pol.power P e`: the tier cap is first raised by `mulCap` (the same step
`Pol.pow` and `Pol.mul` need), then charged for the factor powers, the `Factor.above` sizing, and
the monomials `Tier.powers` produces. -/
@[reducible] def powerBits (s : PolSummary) (e : Power) : ℕ :=
  tierPowerBits (mulCap (Max.max (sBits s) ((sTiers s).size + 1))) (Max.max s.width 1) s.maxDeg e

/-- `Pol.power P e`, at the level of whole summaries. -/
@[reducible] def powerCap (s : PolSummary) (e : Power) : PolSummary :=
  ⟨joinCap 6 (sTiers s) (powerBits s e),
    Max.max (Max.max s.width 1 * Max.max s.width 1) 1,
    tierPowerDeg (Max.max s.width 1) s.maxDeg e,
    joinCap 6 (sTiers s) (powerBits s e), sTiers s⟩

theorem PolLe.of_power' {P : Pol} {s : PolSummary} (hP : PolLe P s) (e : Power) :
    PolLe (Pol.power P e) (powerCap s e) :=
  hP.to_safe.of_power (four_le_sBits _) (one_le_sTiers _) e

/-- `Pol.lg P = Pol.power P Power.digits`: the binary-digit logarithm, costed as a `power`. -/
@[reducible] def lgCap (s : PolSummary) : PolSummary := powerCap s Power.digits

theorem PolLe.of_lg' {P : Pol} {s : PolSummary} (hP : PolLe P s) : PolLe (Pol.lg P) (lgCap s) :=
  hP.of_power' Power.digits
