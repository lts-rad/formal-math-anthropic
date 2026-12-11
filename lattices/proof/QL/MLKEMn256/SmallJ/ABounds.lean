import QL.MLKEMn256.SmallJ.CompPrompt
import QL.MLKEMn256.SmallJ.CompPromptFields

namespace QL.MLKEMn256

set_option Elab.async false in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem smallJ_conducts_a_le :
    (@QL.Named.End.QL.Machine.exists_conducts_two.xdata
      (4 * 25)
      (8 * max (max (max (2 + 2 + 1) (2 * 5 - 1))
        (max (max (3 + 3 + 1) (2 * 5 - 1)) (max (4 + 4 + 1) (2 * 11 - 1)))) 2 ^ 2)
      1
      (QL.Named.MinimalLWE.QL.Minimal.prompt_twice.xdata smallJAnsweredData)).source.a.1 ≤ 2 ^ 442 ∧
    (@QL.Named.End.QL.Machine.exists_conducts_two.xdata
      (4 * 25)
      (8 * max (max (max (2 + 2 + 1) (2 * 5 - 1))
        (max (max (3 + 3 + 1) (2 * 5 - 1)) (max (4 + 4 + 1) (2 * 11 - 1)))) 2 ^ 2)
      1
      (QL.Named.MinimalLWE.QL.Minimal.prompt_twice.xdata smallJAnsweredData)).source.a.2 ≤ 2 ^ 434 := by
  unfold smallJAnsweredData
  prove_smallJ_nat_pow_pair_comp [QL.Named.End.QL.prompt_answered.xdata]
    [comp_prompt_bounds, comp_prompt_remaining]

theorem smallJKeyFinderData_a_le :
    smallJKeyFinderData.1.a.1 ≤ 2 ^ 442 ∧ smallJKeyFinderData.1.a.2 ≤ 2 ^ 434 := by
  unfold smallJKeyFinderData QL.Named.MLKEMSmallJ.QL.MLKEMn256.mlkem3329_smallJ_exists_data.xdata
    QL.Named.MinimalKEM.QL.Minimal.exists_runsTwice.xdata QL.Named.keep
  exact smallJ_conducts_a_le

theorem smallJKeyFinderData_a1_le :
    smallJKeyFinderData.1.a.1 ≤ 2 ^ 442 :=
  smallJKeyFinderData_a_le.1

theorem smallJKeyFinderData_a2_le :
    smallJKeyFinderData.1.a.2 ≤ 2 ^ 434 :=
  smallJKeyFinderData_a_le.2

end QL.MLKEMn256
