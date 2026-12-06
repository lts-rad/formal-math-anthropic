/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.MLKEMn256.SmallJ.Pol
import QL.MLKEMn256.SmallJ.Power
import QL.MLKEMn256.SmallJ.Summary
import QL.MLKEMn256.SmallJ.Subst

/-!
# Scalar `PolLe` transfer lemmas for the `Pol` operations

Re-export module.  The content now lives in three dependency-ordered modules:

* `SmallJ/Caps.lean` - the pure arithmetic caps `putStep / putIter / passCap / joinCap / mulCap`.
* `SmallJ/Tier.lean` - `MTierLe` and the per-tier transfers (`add / max / cede / mul / pow / shift`).
* `SmallJ/Pol.lean`  - `Pol.put / join / sum / pair` and the `PolLe` transfers for
  `add / max / mul / min / one / map / ite / shift / alone / pow`.

* `SmallJ/Power.lean`   - `Tier.powers`, `Pol.power`, `Pol.lg`.
* `SmallJ/Subst.lean`   - the substitution layer: `SubstLe`/`RecallLe`, `prodCap`, `PolLe.of_prod`.
* `SmallJ/Summary.lean` - the side-condition-free API: `addCap / maxCap / mulCapS / powCap /
  powerCap / lgCap / shiftCap / oneCap / iteCap / minCap` with `PolLe.of_*'` transfers.

Splitting the file this way is what makes the remaining pieces of `subst` (`substMon`, `largest`)
and the stage-9 DAG evaluator thin: each new module imports only the layer below it.
-/
