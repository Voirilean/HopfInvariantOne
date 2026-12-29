import HopfInvariantOne.Specs.Chapter4V2SecOpsAux
import HopfInvariantOne.Specs.SecOpsAlgSpan
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgMain.Basic

theorem verify_m10l_secops_alg_main
    (hspan : HopfInvariantOne.Specs.SecOpsAlgSpan.TopCoefficientSpanning)
    (hsqgen : HopfInvariantOne.Specs.SecOpsAlgSpan.SqGenSpanning)
    (hnorm : HopfInvariantOne.Specs.SecOpsAlgSpan.PairNormIdentity) :
    HopfInvariantOne.Specs.Chapter4V2SecOpsAux.AlgSyzygyStatement :=
  HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgMain.main hspan hsqgen hnorm
