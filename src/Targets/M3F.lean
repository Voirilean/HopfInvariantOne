import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Impl.Cohomology.SphereCoho.Main

theorem verify_m3f
    (hHI : HopfInvariantOne.Specs.CohomologyBundles.HomotopyInvarianceBundle)
    (hLES : HopfInvariantOne.Specs.CohomologyBundles.PairExactnessBundle)
    (hEXC : HopfInvariantOne.Specs.CohomologyBundles.ExcisionBundle) :
    HopfInvariantOne.Specs.CohomologyBundles.SphereCohomologyBundle :=
  HopfInvariantOne.Impl.Cohomology.SphereCoho.bundle hHI hLES hEXC
