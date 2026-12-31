import HopfInvariantOne.Specs.SecOpsCalcV3FamAux
import HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamStepExist.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamStepCur.Basic

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamStep

/-- Adams 1960, Theorem 4.5.1 and §4.2 p. 89 (independence of the standard cycle):
the conditional transfer step is an immediate corollary of the existence of a particular
operation `Φ_{0,k}` realising the Theorem 4.5.1 evaluations for every standard cycle
(card `M10M_SYS_VAL_FAMOP`). -/
theorem transferOfDecomp :
    ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S)
      (σ : SuspensionStructure S),
      StdCycleDiffDecompStatement S α → TransferStatement S α σ :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamStepCur.transferOfExist
    (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamStepExist.existOpEvalStd)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamStep
