import HopfInvariantOne.Specs.SecOpsAlgSpanNsqJetAux
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetKosz.Basic

theorem verify_kosz (hc : HopfInvariantOne.Specs.SecOpsAlgSpan.DualCalc)
    (h : HopfInvariantOne.Specs.SecOpsAlgSpan.MonoCalc) :
    HopfInvariantOne.Specs.SecOpsAlgSpan.NsqKosz :=
  HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.NsqJetKosz.koszul hc h
