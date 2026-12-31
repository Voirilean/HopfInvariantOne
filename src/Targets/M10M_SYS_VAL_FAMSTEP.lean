import HopfInvariantOne.Specs.SecOpsCalcV3FamAux
import HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamStep.Basic

theorem verify_m10m_sys_val_famtrans_step :
    ∀ (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations)
      (α : HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodAction S)
      (σ : HopfInvariantOne.Specs.SecondaryOpsV2.SuspensionStructure S),
      HopfInvariantOne.Specs.SecOpsCalcV3FamTransferAux.StdCycleDiffDecompStatement S α →
      HopfInvariantOne.Specs.SecOpsCalcV3FamAux.TransferStatement S α σ :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamStep.transferOfDecomp
