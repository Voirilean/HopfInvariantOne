import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Basic

/-!
# Reduction for `M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_KUNNETH_SPAN`

Combines the general mod-2 Künneth spanning theorem for spaces with finite-dimensional cohomology
(`KunnethSpanOfFiniteCohom`) with finite-dimensionality of `H^p(E₈; ℤ₂)` for `p ≤ 20`
(`Step23E8FiniteCohom`) to obtain `Step23PsiKunnethSpan`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Basic

open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanSplit

theorem step23PsiKunnethSpan : Step23PsiKunnethSpan := by
  intro S α σ hS hα hσ ι d₂ u₂ E₈ n hn
  exact
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.EZ.Basic.kunnethSpanOfFiniteCohom
      n (fun p hp =>
        HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Fin.Basic.step23E8FiniteCohom
          S α σ hS hα hσ ι d₂ u₂ p (le_trans hp hn))

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.PsiSq.KunnethSpan.Basic
