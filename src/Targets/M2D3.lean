import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Impl.ExtCobar.Part2Spanning
import Mathlib.LinearAlgebra.Dimension.Finrank

open HopfInvariantOne.Specs.CobarComplex

theorem verify_m2d_spanning_all :
    Submodule.span (ZMod 2)
      (Set.range (fun q : ℕ × ℕ =>
        cobarCup 1 1 (hClass q.2) (hClass q.1))) = ⊤ :=
  HopfInvariantOne.Impl.ExtCobar.Part2Spanning.spanning_all
