import QL.MLKEMn256.SmallJ.FastRunner

namespace QL.MLKEMn256

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem smallJKeyFinderData_a_le :
    smallJKeyFinderData.1.a.1 ≤ 2 ^ 87456063736577 ∧ smallJKeyFinderData.1.a.2 ≤ 2 ^ 87456063736400 := by
  prove_smallJ_nat_pow_pair_fast

theorem smallJKeyFinderData_a1_le :
    smallJKeyFinderData.1.a.1 ≤ 2 ^ 87456063736577 :=
  smallJKeyFinderData_a_le.1

theorem smallJKeyFinderData_a2_le :
    smallJKeyFinderData.1.a.2 ≤ 2 ^ 87456063736400 :=
  smallJKeyFinderData_a_le.2

end QL.MLKEMn256
