import HopfInvariantOne.Specs.SecOpsAlgSpanNsqPlan
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJet.Basic

theorem verify_jet (hc : HopfInvariantOne.Specs.SecOpsAlgSpan.DualCalc)
    (h : HopfInvariantOne.Specs.SecOpsAlgSpan.MonoCalc) :
    HopfInvariantOne.Specs.SecOpsAlgSpan.JetExactnessOfNonSquare :=
  HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJet.ofMonoCalc hc h
