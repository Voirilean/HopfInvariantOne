import HopfInvariantOne.Specs.SecOpsCalcV3FamAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamBase.Basic

theorem verify_m10m_sys_val_fambase :
    ∀ (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations)
      (α : HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodAction S)
      (σ : HopfInvariantOne.Specs.SecondaryOpsV2.SuspensionStructure S),
      HopfInvariantOne.Specs.SecOpsCalcV3FamAux.BaseEvalStatement S α σ :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamBase.baseEval
