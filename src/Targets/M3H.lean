import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.Main

theorem verify_m3h
    (hHI : HopfInvariantOne.Specs.CohomologyBundles.HomotopyInvarianceBundle)
    (hLES : HopfInvariantOne.Specs.CohomologyBundles.PairExactnessBundle)
    (hEXC : HopfInvariantOne.Specs.CohomologyBundles.ExcisionBundle)
    (hCUPS : HopfInvariantOne.Specs.CohomologyBundles.CupStructBundle)
    (hCUPC : HopfInvariantOne.Specs.CohomologyBundles.CupCommBundle)
    (hSPH : HopfInvariantOne.Specs.CohomologyBundles.SphereCohomologyBundle)
    (hCELL : HopfInvariantOne.Specs.CohomologyBundles.TwoCellCohomologyBundle) :
    HopfInvariantOne.Specs.CohomologyBundles.HopfConstructionBundle :=
  HopfInvariantOne.Impl.Cohomology.HopfConstruction.bundle hHI hLES hEXC hCUPS hCUPC hSPH hCELL
