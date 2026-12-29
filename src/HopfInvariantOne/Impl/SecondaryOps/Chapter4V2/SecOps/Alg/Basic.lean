import HopfInvariantOne.Specs.Chapter4V2SecOpsAux
import HopfInvariantOne.Specs.SecOpsAlgSpan
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgTop.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSqGen.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgNorm.Basic
import HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgMain.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Alg

theorem algSyzygy :
    HopfInvariantOne.Specs.Chapter4V2SecOpsAux.AlgSyzygyStatement :=
  HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgMain.main
    HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgTop.spanLemma
    HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgSqGen.sqGenLemma
    HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.AlgNorm.pairNormIdentity

end HopfInvariantOne.Impl.SecondaryOps.Chapter4V2.SecOps.Alg
