import HopfInvariantOne.Specs.SecOpsAlgSpanNsqJetAux
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetFrob.Basic

theorem verify_frob (hc : HopfInvariantOne.Specs.SecOpsAlgSpan.DualCalc)
    (h : HopfInvariantOne.Specs.SecOpsAlgSpan.MonoCalc) :
    HopfInvariantOne.Specs.SecOpsAlgSpan.NsqFrob :=
  HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetFrob.frob hc h
