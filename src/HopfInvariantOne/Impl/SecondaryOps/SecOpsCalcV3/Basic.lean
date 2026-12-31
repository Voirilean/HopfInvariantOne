import HopfInvariantOne.Specs.SecondaryOpsV3
import HopfInvariantOne.Specs.SecOpsCalcV3Std
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3Val.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3CPVal.Basic

/-!
# Reduction of `M10M_SYS` from the two flat children `M10M_SYS_VAL` and `M10M_SYS_CPV`

From a system `sys` of stable secondary cohomology operations with its Theorem 3.7.1 linearity
(`SysLin`) and the per-cycle Theorem 4.5.1 evaluations on the standard cycles of `ℂP^∞`
(`FamilyEvalStd`), the `CPValue` contract holds for every standard syzygy, giving Adams's
`SecOpsCalcNaturalStatement`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3

open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3Std

theorem secOpsCalcNaturalStatement :
    HopfInvariantOne.Specs.SecondaryOpsV3.SecOpsCalcNaturalStatement := by
  intro P hP S hS α hα σ hσ
  obtain ⟨sys, hlin, heval⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3Val.secOpsValuesStatement S hS α hα σ hσ
  exact ⟨sys, hlin,
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3CPVal.cpValueFromEvalStatement
      P hP S hS α hα σ hσ sys heval⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3
