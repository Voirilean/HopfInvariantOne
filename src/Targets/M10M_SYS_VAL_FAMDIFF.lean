import HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamDiff.Basic

theorem verify_m10m_sys_val_famtrans_diff :
    ∀ (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations)
      (α : HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodAction S),
      HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux.StdCycleDiffDecompStatement S α :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamDiff.stdCycleDiffDecompStatement
