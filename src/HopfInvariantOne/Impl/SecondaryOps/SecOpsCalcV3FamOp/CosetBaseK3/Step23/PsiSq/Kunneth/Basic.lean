import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Kunneth.Basic

open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit

theorem step23PsiKunneth : Step23PsiKunneth :=
  ⟨HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Basic.step23PsiKunnethSpan,
   HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethAsym.Basic.step23PsiCrossProdAsym⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.Kunneth.Basic
