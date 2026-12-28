import HopfInvariantOne.Specs.BottomClassAux
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.DiskRel.Main

theorem verify_m3h2b
    (hHI : HopfInvariantOne.Specs.CohomologyBundles.HomotopyInvarianceBundle)
    (hLES : HopfInvariantOne.Specs.CohomologyBundles.PairExactnessBundle)
    (hSPH : HopfInvariantOne.Specs.CohomologyBundles.SphereCohomologyBundle)
    (n : ℕ) (hn : 2 ≤ n) :
    HopfInvariantOne.Specs.BottomClassAux.DiskSphereRelVanishing n :=
  HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.DiskRel.vanishing
    hHI hLES hSPH n hn
