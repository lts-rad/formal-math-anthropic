import QL.MLKEMn256.SmallJ.CompDegreeFields
import QL.MLKEMn256.SmallJ.CompD1
import QL.MLKEMn256.SmallJ.CompD2
import QL.MLKEMn256.SmallJ.CompD3

namespace QL.MLKEMn256

-- Expose the named stage once so the evaluator can match projection keys.
scoped elab "smallJ_answered_stage%" : term => do
  return (← Lean.getConstInfo ``smallJAnsweredData).value!

open Lean in
macro "check_prompt_fields " thm:ident " through " pct:num : command =>
  `(certify_vecnat_fields $thm
  [(smallJ_answered_stage%).1.1.1.2.2.1, (smallJ_answered_stage%).1.1.1.2.2.2, (smallJ_answered_stage%).1.2.1,
   (smallJ_answered_stage%).2.2.1, (smallJ_answered_stage%).2.2.2]
  [QL.Named.MinimalKEM.QL.OracularTold.withoutFirstRow.xdata]
  [comp_d1_bounds, comp_d2_bounds, comp_d3_bounds, comp_degree_remaining] through $pct)

end QL.MLKEMn256
