import HopfInvariantOne.Specs.BottomClassAux
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeRel.Main

theorem verify_m3h2c
    (hHI : HopfInvariantOne.Specs.CohomologyBundles.HomotopyInvarianceBundle)
    (hLES : HopfInvariantOne.Specs.CohomologyBundles.PairExactnessBundle)
    (hEXC : HopfInvariantOne.Specs.CohomologyBundles.ExcisionBundle)
    (n : ℕ) (hn : 2 ≤ n)
    (f : C(HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere (2 * n - 1),
        HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere n)) :
    HopfInvariantOne.Specs.BottomClassAux.MappingConeDiskRelEquiv n f :=
  HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.ConeRel.relEquiv
    hHI hLES hEXC n hn f
