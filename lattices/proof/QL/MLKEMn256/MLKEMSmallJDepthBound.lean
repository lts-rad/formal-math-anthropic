/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.FastRunner

/-!
# Kernel-Verified `treeDepth` Upper Bound on `QL.Machine.hosted smallJKeyFinderData.1.code`

Uses the compiled, bignum-free, O(L) compositional `FastRunner` engine
to produce a kernel-verified, `let`-memoized, dead-binding-pruned proof of
`treeDepth (QL.Machine.hosted smallJKeyFinderData.1.code) ≤ D`.
-/

namespace QL.MLKEMn256

set_option Elab.async false in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem smallJKeyFinderData_code_depth_le :
    treeDepth (QL.Machine.hosted smallJKeyFinderData.1.code) ≤ 110722284408244 := by
  prove_smallJ_depth_fast

end QL.MLKEMn256
