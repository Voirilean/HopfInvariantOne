import HopfInvariantOne.Specs.SecOpsCalcV3FamAux
import HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamDiff.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamStep.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamTransfer

open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux

/-- Reduction of `M10M_SYS_VAL_FAMTRANS` from the two children `M10M_SYS_VAL_FAMDIFF`
(algebraic decomposition of the difference of standard cycles) and `M10M_SYS_VAL_FAMSTEP`
(transfer of the Theorem 4.5.1 evaluations along such a decomposition). -/
theorem transfer
    (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations)
    (α : HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodAction S)
    (σ : HopfInvariantOne.Specs.SecondaryOpsV2.SuspensionStructure S) :
    TransferStatement S α σ :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamStep.transferOfDecomp S α σ
    (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamDiff.stdCycleDiffDecompStatement S α)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamTransfer
