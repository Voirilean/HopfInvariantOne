import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.K2H6.Cartan.Basic

theorem verify_m10m_browder_ker_e2prime_k2_h6_cartan :
    ∃ f : HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit.SimpCohomology
        (HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit.emSimpSet 2) 6 →ₗ[ZMod 2]
      (HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit.CartanMonomial 2 6 → ZMod 2),
      Function.Injective f :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Thm441.Browder.Ker.E2Prime.K2H6.Cartan.Basic.emSimpCartanDimBound2_6
