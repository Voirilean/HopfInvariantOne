import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Impl.ExtCobar.SubCobarAllQn

open HopfInvariantOne.Specs.SubCobarAdams

theorem verify_m2e3b2_all_qn :
    ∀ n : ℕ, 1 ≤ n → AdamsQnInvariant n :=
  HopfInvariantOne.Impl.ExtCobar.SubCobarAllQn.theorem_all_qn
