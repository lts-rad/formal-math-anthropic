import QL.MLKEMn256.MLKEMDirectStage34PackStmt

set_option autoImplicit false

namespace ScratchMLKEMAccumulator

open Crypto Crypto.Lang QL QL.MLKEMn256

proc retainSampleProc (width : ℕ)
    (in sample : vec width)
    (in accept : vec 1)
    (var saved : vec width)
    (var complete : vec 1)
    using Arity.empty.withCoin.qsig :=
  if complete[0] = 0 then
    if accept[0] = 0 then
      skip
    else
      copyVecProc width sample saved
      complete[0] := 1

theorem den_retainSampleProc (width : ℕ)
    (sample saved : Fin width → Crypto.Word)
    (accept complete : Fin 1 → Crypto.Word) :
    ⟦retainSampleProc width⟧ { sample, accept } { saved, complete } =
      .done (if complete 0 = 0 ∧ accept 0 ≠ 0 then
        (sample, Function.update complete 0 1, ()) else (saved, complete, ())) := by
  run_proc [retainSampleProc, den_copyVecProc]
  change ITree.done (if complete 0 = 0 then
      if accept 0 = 0 then (saved, complete, ())
      else (sample, Function.update complete 0 1, ())
    else (saved, complete, ())) = _
  split_ifs <;> first | rfl | contradiction | simp_all only [ne_eq, not_true_eq_false, not_false_eq_true, and_self]

theorem retainSample_preserves_complete (width : ℕ)
    (sample saved : Fin width → Crypto.Word)
    (accept complete : Fin 1 → Crypto.Word) (hcomplete : complete 0 ≠ 0) :
    ⟦retainSampleProc width⟧ { sample, accept } { saved, complete } =
      .done { saved, complete } := by
  rw [den_retainSampleProc]
  simp only [hcomplete, false_and, ite_false]

theorem retainSample_accepts_first (width : ℕ)
    (sample saved : Fin width → Crypto.Word)
    (accept complete : Fin 1 → Crypto.Word)
    (hcomplete : complete 0 = 0) (haccept : accept 0 ≠ 0) :
    ⟦retainSampleProc width⟧ { sample, accept } { saved, complete } =
      .done { saved := sample, complete := Function.update complete 0 1 } := by
  rw [den_retainSampleProc]
  rw [ite_eq_left ⟨hcomplete, haccept⟩]

#print axioms retainSample_preserves_complete
#print axioms retainSample_accepts_first

end ScratchMLKEMAccumulator
