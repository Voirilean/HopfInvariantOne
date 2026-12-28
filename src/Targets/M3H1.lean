import HopfInvariantOne.Specs.HopfConstructionAux
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.Map.Main

theorem verify_m3h1 (n : ℕ) (hn : 2 ≤ n)
    (μ : HopfInvariantOne.Specs.HopfInvariantOneGoal.ContinuousProductWithUnit
      (HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere (n - 1))) :
    ∃ f : C(HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere (2 * n - 1),
        HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere n),
      HopfInvariantOne.Specs.HopfConstructionAux.IsHopfConstruction n μ f :=
  HopfInvariantOne.Impl.Cohomology.HopfConstruction.Map.exists_hopfConstruction n hn μ
