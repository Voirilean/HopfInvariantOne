import HopfInvariantOne.Specs.CobarPart2
import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogXi1

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams

theorem verify_m2d3aba_xi1_subcobar :
    ∀ z : CobarTerm 2,
      z ∈ subCobar2 1 →
        z ∈ HopfInvariantOne.Specs.CobarPart2.pureXi1Pair :=
  HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogXi1.subCobar2_one_le_pureXi1Pair
