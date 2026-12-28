import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Impl.ExtCobar.SubCobarExhaustion

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams

theorem verify_m2e5a_exhaustion :
    ∀ u : CobarTerm 2, ∃ n : ℕ, 1 ≤ n ∧ u ∈ subCobar2 n :=
  HopfInvariantOne.Impl.ExtCobar.SubCobarExhaustion.theorem_exhaustion
