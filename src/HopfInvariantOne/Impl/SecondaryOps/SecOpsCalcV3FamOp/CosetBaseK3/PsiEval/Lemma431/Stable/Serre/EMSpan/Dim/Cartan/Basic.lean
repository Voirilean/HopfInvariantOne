import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431EM10DimSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Basic

/-!
# Cartan–Serre simplicial cohomology dimension upper bound for `K(ℤ₂, 10)` in degree 20

Direct specialization of `emSimpCartanDimBound` at `n = 10, k = 20`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.Dim.Cartan.Basic

open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431EM10DimSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistTowerStablePhi.EMSpan.Dim.Cartan.Basic

theorem emSimpCartanDimBound10 : EMSimpCartanDimBound10 :=
  emSimpCartanDimBound 10 (by omega) 20

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.PsiEval.Lemma431.Stable.Serre.EMSpan.Dim.Cartan.Basic
