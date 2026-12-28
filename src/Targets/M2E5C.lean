import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Impl.ExtCobar.SubCobarStepQn

open HopfInvariantOne.Specs.SubCobarAdams

theorem verify_m2e5c_step_qn :
    ∀ n : ℕ, 1 ≤ n → AdamsQnInvariant n → AdamsQnInvariant (n + 1) :=
  HopfInvariantOne.Impl.ExtCobar.SubCobarStepQn.theorem_step_qn
