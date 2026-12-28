import HopfInvariantOne.Specs.BottomClassAux
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeCollar.Main

theorem verify_m3h2c3 (n : ℕ)
    (f : C(HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere (2 * n - 1),
      HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere n))
    (hHI : HopfInvariantOne.Specs.CohomologyBundles.HomotopyInvarianceBundle) :
    HopfInvariantOne.Specs.ConeRelAux.CohoInclBijective
      (HopfInvariantOne.Specs.BottomClassAux.bottomSet n f) (HopfInvariantOne.Specs.ConeRelAux.coneCollar n f) :=
  HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeCollar.coneCollarCohoInclBijective n f hHI
