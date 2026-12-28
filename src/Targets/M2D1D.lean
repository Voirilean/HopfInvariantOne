import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.M2D1Aux
import HopfInvariantOne.Impl.ExtCobar.Part2NonvanishCobar

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.M2D1Aux

theorem verify_m2d1d :
    ∀ i j : ℕ, HasGoodB i j → cobarCup 1 1 (hClass j) (hClass i) ≠ 0 :=
  HopfInvariantOne.Impl.ExtCobar.Part2NonvanishCobar.cobarCup_ne_zero_of_goodB
