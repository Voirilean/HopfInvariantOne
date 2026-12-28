import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.CupCommAux
import HopfInvariantOne.Impl.Cohomology.CupComm.Descent

theorem verify_m3e4
    (h1 : HopfInvariantOne.Specs.CupCommAux.ReverseChainMapBundle)
    (h2 : HopfInvariantOne.Specs.CupCommAux.ReverseHomotopyBundle)
    (h3 : HopfInvariantOne.Specs.CupCommAux.CupReverseBundle) :
    HopfInvariantOne.Specs.CohomologyBundles.CupCommBundle :=
  HopfInvariantOne.Impl.Cohomology.CupComm.Descent.bundle h1 h2 h3
