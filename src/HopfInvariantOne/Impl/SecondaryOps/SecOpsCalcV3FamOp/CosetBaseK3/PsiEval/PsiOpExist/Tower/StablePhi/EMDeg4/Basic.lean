import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.EMDeg4.Reduction
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.EMDeg4.BaseDim.Basic

/-!
# Assembly of `StableEMDeg4SpanPsi`

Assembles `stableEMDeg4SpanPsi` from the reduction `stableEMDeg4SpanPsi_of_baseDim`
and the Serre (1953) base-degree dimension bound `emSpaceDeg4BaseDimBound`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.EMDeg4.Basic

open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpExistTowerStablePhiSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.EMDeg4
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.EMDeg4.BaseDim.Basic

/-- Every cohomology class in `H^{m+4}(K(ℤ₂, m); ℤ₂)` (`m ≥ 6`) lies in `indeterminacyPsi S m`. -/
theorem stableEMDeg4SpanPsi : StableEMDeg4SpanPsi :=
  stableEMDeg4SpanPsi_of_baseDim emSpaceDeg4BaseDimBound

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.PsiOpExist.Tower.StablePhi.EMDeg4.Basic
