import HopfInvariantOne.Specs.BottomClassAux
import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Embedding.Main

theorem verify_m3h2a (n : ℕ)
    (f : C(HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere (2 * n - 1),
        HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere n)) :
    HopfInvariantOne.Specs.BottomClassAux.BottomCellClosedEmbedding n f :=
  HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Embedding.closedEmbedding n f
