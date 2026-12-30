import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableMapsSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Add.Basic

open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableMapsSplit

/-- H-space addition on Eilenberg-MacLane spaces `K(ℤ/2, q)` (`q ≥ 1`) inducing cohomology sum
on the fundamental class, directly reusing the verified `emSpaceHAddExists` construction. -/
theorem emSpaceAddExists : EMSpaceAddExists :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.KMap.Add.EMAdd.Basic.emSpaceHAddExists

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StableMaps.Add.Basic
