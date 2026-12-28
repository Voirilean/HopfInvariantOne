import HopfInvariantOne.Specs.BottomClassAux
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ExcisedPair.Main

theorem verify_m3h2c5
    (hEXC : HopfInvariantOne.Specs.CohomologyBundles.ExcisionBundle)
    (n : ℕ) (f : C(HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere (2 * n - 1),
      HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere n)) (k : ℕ) :
    Nonempty (HopfInvariantOne.Specs.SingularCohomology.RelSingCohomology
        (HopfInvariantOne.Specs.ConeRelAux.coneExcised n f) (HopfInvariantOne.Specs.ConeRelAux.coneExcisedSub n f) k ≃ₗ[ZMod 2]
      HopfInvariantOne.Specs.SingularCohomology.RelSingCohomology
        (HopfInvariantOne.Specs.HopfInvariantOneGoal.ClosedBall (HopfInvariantOne.Specs.BottomClassAux.coneDiskDim n))
        (HopfInvariantOne.Specs.ConeRelAux.diskCollar n) k) :=
  HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ExcisedPair.excisedPairEquiv hEXC n f k
