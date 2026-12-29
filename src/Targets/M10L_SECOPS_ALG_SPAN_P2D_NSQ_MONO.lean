import HopfInvariantOne.Specs.SecOpsAlgSpanNsqPlan
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqMonoCalc.Basic

theorem verify_mono (hc : HopfInvariantOne.Specs.SecOpsAlgSpan.DualCalc) :
    HopfInvariantOne.Specs.SecOpsAlgSpan.MonoCalc :=
  HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqMonoCalc.ofDualCalc hc
