/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.MLKEMn256.SmallJ.Pol

/-!
# Scalar `PolLe` transfer lemmas for the `Pol` operations

Re-export module.  The content now lives in three dependency-ordered modules:

* `SmallJ/Caps.lean` - the pure arithmetic caps `putStep / putIter / passCap / joinCap / mulCap`.
* `SmallJ/Tier.lean` - `MTierLe` and the per-tier transfers (`add / max / cede / mul / pow / shift`).
* `SmallJ/Pol.lean`  - `Pol.put / join / sum / pair` and the `PolLe` transfers for
  `add / max / mul / min / one / map / ite / shift / alone / pow`.

Splitting the file this way is what makes the remaining operations (`power`, `lg`, `subst`)
and the stage-9 DAG evaluator thin: each new module imports only the layer below it.
-/
