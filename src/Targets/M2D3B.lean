import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.CobarPart2
import HopfInvariantOne.Impl.ExtCobar.Part2SpanningXi1

open HopfInvariantOne.Specs.CobarComplex

theorem verify_m2d3_xi1_spanning
    (y : CobarTerm 2) (hy1 : y ∈ HopfInvariantOne.Specs.CobarPart2.pureXi1Pair)
    (hy2 : cobarDiff 2 y = 0) :
    toCobarClass 2 (⟨y, hy2⟩ : LinearMap.ker (cobarDiff 2)) ∈
      Submodule.span (ZMod 2)
        (Set.range (fun q : ℕ × ℕ => cobarCup 1 1 (hClass q.2) (hClass q.1))) :=
  HopfInvariantOne.Impl.ExtCobar.Part2SpanningXi1.xi1_spanning y hy1 hy2
