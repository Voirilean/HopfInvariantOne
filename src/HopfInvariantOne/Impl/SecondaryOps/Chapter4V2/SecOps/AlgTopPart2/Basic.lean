import HopfInvariantOne.Specs.SecOpsAlgSpanPart2
import HopfInvariantOne.Specs.SecOpsAlgSpanPart2Dual
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2Dual.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2Bridge.Basic

/-!
# Split reduction for `M10L_SECOPS_ALG_SPAN_P2`

The `J ≥ 1` spanning clause follows from the dual exactness statement
(`M10L_SECOPS_ALG_SPAN_P2D`) via the Milnor-pairing bridge
(`M10L_SECOPS_ALG_SPAN_P2B`).
-/

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgTopPart2

open HopfInvariantOne.Specs.SecOpsAlgSpan

/-- The `J ≥ 1` clause of the top-coefficient spanning lemma, obtained by applying the
Milnor-duality bridge to the dual exactness theorem. -/
theorem spanPart2Lemma : TopCoefficientSpanningPart2 :=
  HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2Bridge.bridge
    HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2Dual.dualExactness

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgTopPart2
