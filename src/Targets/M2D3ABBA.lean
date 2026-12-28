import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogQnAll

open HopfInvariantOne.Specs.SubCobarAdams

theorem verify_m2d3abba_qn_all :
    ∀ n : ℕ, 1 ≤ n → AdamsQnInvariant n :=
  HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogQnAll.adamsQnInvariant_all
