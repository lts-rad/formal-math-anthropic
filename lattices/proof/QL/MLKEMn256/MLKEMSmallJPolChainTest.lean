/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.MLKEMn256.MLKEMSmallJPolOps
import QL.MLKEMn256.SmallJ.Summary

/-!
# End-to-end check of the scalar bounding chain

Builds a real `Pol` out of `Pol.one / add / max / mul`, bounds it with a concrete
`PolSummary` through `PolLe.of_add / of_max / of_mul` (which run through `Pol.pair` and
`Pol.sum`), and reads off `Tier.bits (Pol.flat …)` and `Tier.deg (Pol.flat …)` — exactly the
two shapes that `smallJKeyFinderExponent_le_of_bounds` consumes as `A₁` and `A₂`.

The final theorem converts the structural caps into one explicit decimal, which is the form
the certificate needs.  Guards against regressions in the `MTierLe ↔ PolLe` conversions and
in the `joinCap` arithmetic.
-/

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace QL.MLKEMn256

open QL

private def PLeaf (k : ℕ) : Pol := Pol.one (Factor.above k 0) []

private theorem leaf_le (k : ℕ) :
    PolLe (PLeaf k) ⟨k.size + 1, 1, 0, k.size + 1, 1⟩ :=
  PolLe.of_one (le_trans (factor_bits_above_le k 0) (Nat.le_add_right _ _))
    (by simp) (fun m hm => absurd hm (by simp))

/-- The common leaf cap used in this test: `256.size + 1 = 10`, `3329.size + 1 = 13`,
`64.size + 1 = 8`, all at most `16`. -/
private theorem h256 : PolLe (PLeaf 256) ⟨16, 1, 0, 16, 1⟩ :=
  (leaf_le 256).mono_summary (by decide) (by decide)

private theorem h3329 : PolLe (PLeaf 3329) ⟨16, 1, 0, 16, 1⟩ :=
  (leaf_le 3329).mono_summary (by decide) (by decide)

private theorem h64 : PolLe (PLeaf 64) ⟨16, 1, 0, 16, 1⟩ :=
  (leaf_le 64).mono_summary (by decide) (by decide)

/-- The test expression: `((256 + 3329) * (max 64 256))` at the `Pol` level. -/
def testPol : Pol :=
  Pol.mul (Pol.add (PLeaf 256) (PLeaf 3329)) (Pol.max (PLeaf 64) (PLeaf 256))

private def Aadd : ℕ := joinCap 6 (1 + 1) 16
private def Amax : ℕ := joinCap 6 (1 + 1) (putStep 16)
private def Ac : ℕ := Max.max Aadd Amax
private def Amul : ℕ := joinCap 6 (2 * 2) (mulCap Ac)

private theorem hAadd : Aadd ≤ Ac := le_max_left _ _
private theorem hAmax : Amax ≤ Ac := le_max_right _ _
private theorem h16Ac : (16 : ℕ) ≤ Ac :=
  le_trans (putStep_ge 16 |>.trans (joinCap_ge _ _ _)) (le_max_right _ _)

private theorem add_le : PolLe (Pol.add (PLeaf 256) (PLeaf 3329)) ⟨Ac, 1, 0, Ac, 2⟩ :=
  (h256.of_add h3329 (by omega) (by omega)).mono_summary hAadd (by omega)

private theorem max_le : PolLe (Pol.max (PLeaf 64) (PLeaf 256)) ⟨Ac, 1, 0, Ac, 2⟩ :=
  (h64.of_max h256 (by omega) (by omega)).mono_summary hAmax (by omega)

/-- The structural bound on the whole test expression. -/
theorem testPol_le : PolLe testPol ⟨Amul, 1, 0, Amul, 4⟩ :=
  add_le.of_mul max_le (le_trans (by omega : (4 : ℕ) ≤ 16) h16Ac) (by omega)

/-- `Tier.bits (Pol.flat …)` is bounded by an explicit decimal (104 digits). -/
theorem testPol_flat_bits :
    testPol.flat.bits ≤ 43229687682793777508219930488940807353775918981516418712147902247981423064693901086204719633971824663769 :=
  le_trans testPol_le.flat_bits_le (by
    show Amul + 3 * 4 ≤
        43229687682793777508219930488940807353775918981516418712147902247981423064693901086204719633971824663769
    decide)

/-- `Tier.deg (Pol.flat …)` collapses to `0` because every leaf has degree bound `0`. -/
theorem testPol_flat_deg : testPol.flat.deg ≤ 0 :=
  le_trans testPol_le.flat_deg_le (by simp)

/-! ## Through the side-condition-free `SmallJ/Summary` façade -/

private def s256 : PolSummary := oneCap 10 1 0 1
private def s3329 : PolSummary := oneCap 13 1 0 1
private def s64 : PolSummary := oneCap 8 1 0 1

private theorem h256' : PolLe (PLeaf 256) s256 :=
  PolLe.of_one' (le_trans (factor_bits_above_le 256 0) (by decide)) (by simp) (by simp) (by simp)

private theorem h3329' : PolLe (PLeaf 3329) s3329 :=
  PolLe.of_one' (le_trans (factor_bits_above_le 3329 0) (by decide)) (by simp) (by simp) (by simp)

private theorem h64' : PolLe (PLeaf 64) s64 :=
  PolLe.of_one' (le_trans (factor_bits_above_le 64 0) (by decide)) (by simp) (by simp) (by simp)

/-- The same expression as `testPol`, bounded with **three** calls and no side conditions: the
cap functions carry the invariants. -/
theorem testPol_le' :
    PolLe testPol (mulCapS (addCap s256 s3329) (maxCap s64 s256)) :=
  (h256'.of_add' h3329').of_mul' (h64'.of_max' h256')

/-- Reading the two numbers that feed `smallJKeyFinderExponent_le_of_bounds`. -/
theorem testPol_bits' :
    testPol.flat.bits ≤
      (mulCapS (addCap s256 s3329) (maxCap s64 s256)).bits
        + 3 * (mulCapS (addCap s256 s3329) (maxCap s64 s256)).tiers :=
  testPol_le'.flat_bits_le

theorem testPol_deg' :
    testPol.flat.deg ≤
      (mulCapS (addCap s256 s3329) (maxCap s64 s256)).width
        * (mulCapS (addCap s256 s3329) (maxCap s64 s256)).maxDeg :=
  testPol_le'.flat_deg_le

end QL.MLKEMn256
