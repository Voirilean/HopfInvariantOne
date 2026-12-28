import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.HopfConstructionAux
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Main

theorem verify_m3h2
    (hHI : HopfInvariantOne.Specs.CohomologyBundles.HomotopyInvarianceBundle)
    (hLES : HopfInvariantOne.Specs.CohomologyBundles.PairExactnessBundle)
    (hEXC : HopfInvariantOne.Specs.CohomologyBundles.ExcisionBundle)
    (hSPH : HopfInvariantOne.Specs.CohomologyBundles.SphereCohomologyBundle)
    (hCELL : HopfInvariantOne.Specs.CohomologyBundles.TwoCellCohomologyBundle)
    (n : ℕ) (hn : 2 ≤ n)
    (f : C(HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere (2 * n - 1),
        HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere n)) :
    ∃ u : HopfInvariantOne.Specs.SingularCohomology.SingCohomology
        (HopfInvariantOne.Specs.HopfInvariantOneGoal.MappingCone f) n,
      HopfInvariantOne.Specs.HopfConstructionAux.RestrictsToBottomCell n f u :=
  HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.exists_bottomClass
    hHI hLES hEXC hSPH hCELL n hn f
