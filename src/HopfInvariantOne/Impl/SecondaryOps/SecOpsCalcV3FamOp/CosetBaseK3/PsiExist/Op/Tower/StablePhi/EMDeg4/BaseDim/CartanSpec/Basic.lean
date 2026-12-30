import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.BaseDim.CartanSpec.Basic

open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanDimSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Basic

/-- Cartan-Serre simplicial cohomology dimension upper bound for `K(ℤ₂, 4)` in degree `8`,
obtained by specializing `emSimpCartanDimBound` at `n = 4, k = 8`. -/
theorem emSimpCartanDimBound4_8 :
    ∃ f : SimpCohomology (emSimpSet 4) 8 →ₗ[ZMod 2] (CartanMonomial 4 8 → ZMod 2),
      Function.Injective f :=
  emSimpCartanDimBound 4 (by omega) 8

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.StablePhi.EMDeg4.BaseDim.CartanSpec.Basic
