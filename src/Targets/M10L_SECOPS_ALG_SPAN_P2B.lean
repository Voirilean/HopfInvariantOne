import HopfInvariantOne.Specs.SecOpsAlgSpanPart2Dual
import HopfInvariantOne.Specs.SecOpsAlgSpanPart2
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2Bridge.Basic

theorem verify_m10l_secops_alg_span_p2b :
    HopfInvariantOne.Specs.SecOpsAlgSpan.DualSpanningExactness →
      HopfInvariantOne.Specs.SecOpsAlgSpan.TopCoefficientSpanningPart2 :=
  HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSpanP2Bridge.bridge
