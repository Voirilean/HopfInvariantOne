import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.CobarPart2
import HopfInvariantOne.Impl.ExtCobar.Part2SpanningReduce

open HopfInvariantOne.Specs.CobarComplex

theorem verify_m2d3_reduce_to_xi1 :
    ∀ z : CobarTerm 2, cobarDiff 2 z = 0 →
      ∃ w : CobarTerm 1, z - cobarDiff 1 w ∈ HopfInvariantOne.Specs.CobarPart2.pureXi1Pair :=
  HopfInvariantOne.Impl.ExtCobar.Part2SpanningReduce.reduce_to_xi1
