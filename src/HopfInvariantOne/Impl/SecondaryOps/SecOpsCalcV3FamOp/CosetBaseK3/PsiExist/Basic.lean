import HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiExistSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Cycle.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Op.Basic

/-!
# Reduction of `M10M_SQFAM_COSET_BASE_K3_PSI_EXIST`

Combines the pure Steenrod-algebra existence of a `k = 2` standard minimal cycle
(`StdCycleK2Exists`) with the universal two-stage Postnikov construction
(`UniversalCosetOpK2OfCycle`) to obtain `UniversalCosetPsiExists`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Basic

open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiExistSplit

theorem universalCosetPsiExists : UniversalCosetPsiExists := by
  intro S α σ hS hα hσ ι
  obtain ⟨d₂⟩ := Cycle.Basic.stdCycleK2Exists S α hS hα
  exact ⟨d₂, Op.Basic.universalCosetOpK2OfCycle S α σ hS hα hσ ι d₂⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiExist.Basic
