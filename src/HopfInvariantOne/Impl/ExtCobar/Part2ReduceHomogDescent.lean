import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogQnAll
import HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogBasis

/-!
# Descent of `2`-cocycles from `F²(A_{n+1}*)` to `F²(A_n*)` (`M2D3ABB`)

Reduces `descend_subCobar2` to `M2D3ABBA` (`AdamsQnInvariant n` for all `n ≥ 1`)
and `M2D3ABBB` (basis reduction modulo coboundaries).
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogDescent

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams

/-- Descent of `2`-cocycles from `F²(A_{n+1}*)` to `F²(A_n*)` (`M2D3ABB`). -/
theorem descend_subCobar2 :
    ∀ n : ℕ, 1 ≤ n →
      ∀ z : CobarTerm 2, z ∈ subCobar2 (n + 1) → cobarDiff 2 z = 0 →
        ∃ w : CobarTerm 1, z - cobarDiff 1 w ∈ subCobar2 n :=
  fun n hn =>
    HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogBasis.basis_reduce_subCobar2
      n hn (HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogQnAll.adamsQnInvariant_all (n + 1) (by omega))

end HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogDescent
