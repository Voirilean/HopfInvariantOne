import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Impl.Cohomology.TwoCell.Main

theorem verify_m3g
    (hHI : HopfInvariantOne.Specs.CohomologyBundles.HomotopyInvarianceBundle)
    (hLES : HopfInvariantOne.Specs.CohomologyBundles.PairExactnessBundle)
    (hEXC : HopfInvariantOne.Specs.CohomologyBundles.ExcisionBundle)
    (hSPH : HopfInvariantOne.Specs.CohomologyBundles.SphereCohomologyBundle) :
    HopfInvariantOne.Specs.CohomologyBundles.TwoCellCohomologyBundle :=
  HopfInvariantOne.Impl.Cohomology.TwoCell.bundle hHI hLES hEXC hSPH
