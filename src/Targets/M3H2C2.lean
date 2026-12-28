import HopfInvariantOne.Specs.BottomClassAux
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.DiskCollar.Main

theorem verify_m3h2c2 (n : ℕ)
    (hHI : HopfInvariantOne.Specs.CohomologyBundles.HomotopyInvarianceBundle) :
    HopfInvariantOne.Specs.ConeRelAux.CohoInclBijective
      (HopfInvariantOne.Specs.BottomClassAux.diskBoundary n) (HopfInvariantOne.Specs.ConeRelAux.diskCollar n) :=
  HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.DiskCollar.diskCollarCohoInclBijective n hHI
