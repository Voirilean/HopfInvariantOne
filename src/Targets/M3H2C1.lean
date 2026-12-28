import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.ConeRelAux
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken.Main

theorem verify_m3h2c1 {X : Type} [TopologicalSpace X] (A B : Set X)
    (hCB : HopfInvariantOne.Specs.ConeRelAux.CohoInclBijective A B)
    (hHI : HopfInvariantOne.Specs.CohomologyBundles.HomotopyInvarianceBundle)
    (hLES : HopfInvariantOne.Specs.CohomologyBundles.PairExactnessBundle) (k : ℕ) :
    Nonempty (HopfInvariantOne.Specs.SingularCohomology.RelSingCohomology X A k ≃ₗ[ZMod 2]
      HopfInvariantOne.Specs.SingularCohomology.RelSingCohomology X B k) :=
  HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Thicken.thickenRelEquiv A B hCB hHI hLES k
