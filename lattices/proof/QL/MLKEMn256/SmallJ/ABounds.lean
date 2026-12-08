import QL.MLKEMn256.SmallJ.ABoundsRunner

namespace QL.MLKEMn256

set_option Elab.async false in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem smallJKeyFinderData_a_le :
    smallJKeyFinderData.1.a.1 ≤ 2 ^ 114183642914334 ∧ smallJKeyFinderData.1.a.2 ≤ 2 ^ 114183642914070 := by
  prove_smallJ_nat_pow_pair_abounds

theorem smallJKeyFinderData_a1_le :
    smallJKeyFinderData.1.a.1 ≤ 2 ^ 114183642914334 :=
  smallJKeyFinderData_a_le.1

theorem smallJKeyFinderData_a2_le :
    smallJKeyFinderData.1.a.2 ≤ 2 ^ 114183642914070 :=
  smallJKeyFinderData_a_le.2

end QL.MLKEMn256
