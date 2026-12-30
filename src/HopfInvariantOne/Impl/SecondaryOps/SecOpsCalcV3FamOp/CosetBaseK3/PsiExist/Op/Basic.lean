import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiExistSplit
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Tower.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Build.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Basic

open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiExistSplit

theorem universalCosetOpK2OfCycle : UniversalCosetOpK2OfCycle := by
  intro S α σ hS hα hσ ι d₂
  obtain ⟨T⟩ := Tower.Basic.universalTowerK2Exists S α σ hS hα hσ ι d₂
  exact Build.Basic.universalCosetOpK2OfTower S α σ hS hα hσ ι d₂ T

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Basic
