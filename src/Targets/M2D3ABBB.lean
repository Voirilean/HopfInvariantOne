import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogBasis

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams

theorem verify_m2d3abbb_basis_reduce :
    ∀ n : ℕ, 1 ≤ n →
      AdamsQnInvariant (n + 1) →
      ∀ z : CobarTerm 2, z ∈ subCobar2 (n + 1) → cobarDiff 2 z = 0 →
        ∃ w : CobarTerm 1, z - cobarDiff 1 w ∈ subCobar2 n :=
  HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogBasis.basis_reduce_subCobar2
