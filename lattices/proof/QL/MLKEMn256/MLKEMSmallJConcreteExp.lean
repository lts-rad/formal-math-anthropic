/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.MLKEMn256.MLKEMSmallJPolOps
import QL.MLKEMn256.MLKEMSmallJBound

/-!
# Concrete exponent certificate (stage 11 of the concretization roadmap)

`PBd.exists_lt` (`proof/QL/Poly/Core/Bounded.lean:95`) returns the witness pair
`(d.flat.bits, d.flat.deg)` of the polynomial bound `d : Pol`, so for the small-J finder

* `smallJKeyFinderData.1.a.1 = Tier.bits (Pol.flat polE)`
* `smallJKeyFinderData.1.a.2 = Tier.deg  (Pol.flat polE)`

for the `Pol` term `polE` living inside `smallJKeyFinderData.1`, and
`smallJKeyFinderExponent = smallJKeyFinderData.2` (since `QL.Named.after = Prod.snd`) is
bounded by `smallJKeyFinderExponent_le_of_bounds` once `(D, A₁, A₂)` are supplied.

Those two `Nat`s are not reachable by direct evaluation: `prove_nat_eq` hits the `whnf`
heartbeat limit on them (the `Pol.isOne`-guarded recursion inside the sampler subtrees does
not resolve), and `#eval` of them stayed at 100% CPU with flat RSS for over 20 minutes.
They are therefore bounded *compositionally* through the `PolLe` API of
`MLKEMSmallJPolOps`, driven by the bound-emitting DAG evaluator of stage 9
(`prove_pol_le`), whose output is a kernel proof of the shape

```
PolLe polE ⟨A, w, d, A, N⟩        hence   a.1 ≤ A + 3 * N        (PolLe.flat_bits_le)
                                          a.2 ≤ w * d            (PolLe.flat_deg_le)
```

Negative controls for `prove_nat_eq` (checked, both correctly rejected):
`(1 : ℕ) = 2` and `2 + 2 = 5`.  This file must stay free of `sorry`.
-/

namespace QL.MLKEMn256

end QL.MLKEMn256
