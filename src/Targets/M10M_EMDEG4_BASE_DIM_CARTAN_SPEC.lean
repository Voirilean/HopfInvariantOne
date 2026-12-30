import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.BaseDim.CartanSpec.Basic

theorem verify_m10m_emdeg4_base_dim_cartan_spec :
    ∃ f : HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit.SimpCohomology
        (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit.emSimpSet 4) 8 →ₗ[ZMod 2]
        (HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit.CartanMonomial 4 8 → ZMod 2),
      Function.Injective f :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.BaseDim.CartanSpec.Basic.emSimpCartanDimBound4_8
