import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Impl.ExtCobar.SubCobarBaseQ1

open HopfInvariantOne.Specs.SubCobarAdams

theorem verify_m2e5b_base_q1 :
    AdamsQnInvariant 1 :=
  HopfInvariantOne.Impl.ExtCobar.SubCobarBaseQ1.theorem_base_q1
