import HopfInvariantOne.Specs.BottomClassAux
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeExcision.Main

theorem verify_m3h2c4
    (hEXC : HopfInvariantOne.Specs.CohomologyBundles.ExcisionBundle)
    (n : ℕ) (f : C(HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere (2 * n - 1),
      HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere n)) (k : ℕ) :
    Nonempty (HopfInvariantOne.Specs.SingularCohomology.RelSingCohomology
        (HopfInvariantOne.Specs.HopfInvariantOneGoal.MappingCone f)
        (HopfInvariantOne.Specs.ConeRelAux.coneCollar n f) k ≃ₗ[ZMod 2]
      HopfInvariantOne.Specs.SingularCohomology.RelSingCohomology
        (HopfInvariantOne.Specs.ConeRelAux.coneExcised n f) (HopfInvariantOne.Specs.ConeRelAux.coneExcisedSub n f) k) :=
  HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeExcision.coneExcisionEquiv hEXC n f k
