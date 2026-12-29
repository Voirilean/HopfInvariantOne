import HopfInvariantOne.Specs.SecOpsAlgSpanDualCalc
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2DCalc.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2DSq.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2DNsq.Basic

/-!
# Reduction of `M10L_SECOPS_ALG_SPAN_P2D` from the calculus and the two complementary cases

`DualSpanningExactness` (the dual form of Adams 1960, §4.2, Lemma 2.2.1) is assembled
from the calculus bundle `DualCalc` and the square / non-square cases, by the classical
dichotomy on whether the cycle `q` is a square in the Milnor dual `A*`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2Dual

/-- Assembly of `DualSpanningExactness` from the square and non-square cases. -/
theorem dualExactness :
    HopfInvariantOne.Specs.SecOpsAlgSpan.DualSpanningExactness := by
  intro J d hJ q hq hlow hJ0
  rcases Classical.em (∃ r : HopfInvariantOne.Specs.SteenrodAlgebra.MilnorDual,
      q = r ^ 2) with hs | hs
  · exact AlgSpanP2DSq.ofSquare AlgSpanP2DCalc.dualCalc J d hJ q hs hq hlow hJ0
  · exact AlgSpanP2DNsq.ofNonSquare AlgSpanP2DCalc.dualCalc J d hJ q hs hq hlow hJ0

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2Dual
