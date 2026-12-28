import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.HopfConstructionAux
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.Main

theorem verify_m3h3
    (hHI : HopfInvariantOne.Specs.CohomologyBundles.HomotopyInvarianceBundle)
    (hLES : HopfInvariantOne.Specs.CohomologyBundles.PairExactnessBundle)
    (hEXC : HopfInvariantOne.Specs.CohomologyBundles.ExcisionBundle)
    (hCUPS : HopfInvariantOne.Specs.CohomologyBundles.CupStructBundle)
    (hCUPC : HopfInvariantOne.Specs.CohomologyBundles.CupCommBundle)
    (hSPH : HopfInvariantOne.Specs.CohomologyBundles.SphereCohomologyBundle)
    (hCELL : HopfInvariantOne.Specs.CohomologyBundles.TwoCellCohomologyBundle)
    (n : ℕ) (hn : 2 ≤ n)
    (μ : HopfInvariantOne.Specs.HopfInvariantOneGoal.ContinuousProductWithUnit
      (HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere (n - 1)))
    (f : C(HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere (2 * n - 1),
        HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere n))
    (hf : HopfInvariantOne.Specs.HopfConstructionAux.IsHopfConstruction n μ f)
    (u : HopfInvariantOne.Specs.SingularCohomology.SingCohomology
        (HopfInvariantOne.Specs.HopfInvariantOneGoal.MappingCone f) n)
    (hu : HopfInvariantOne.Specs.HopfConstructionAux.RestrictsToBottomCell n f u) :
    HopfInvariantOne.Specs.SingularCohomology.cupProduct n n u u ≠ 0 :=
  HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.cupSquare_ne_zero
    hHI hLES hEXC hCUPS hCUPC hSPH hCELL n hn μ f hf u hu
