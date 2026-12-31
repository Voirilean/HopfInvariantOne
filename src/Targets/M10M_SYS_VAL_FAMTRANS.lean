import HopfInvariantOne.Specs.SecOpsCalcV3FamAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamTransfer.Basic

theorem verify_m10m_sys_val_famtrans :
    ∀ (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations)
      (α : HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodAction S)
      (σ : HopfInvariantOne.Specs.SecondaryOpsV2.SuspensionStructure S),
      HopfInvariantOne.Specs.SecOpsCalcV3FamAux.TransferStatement S α σ :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamTransfer.transfer
