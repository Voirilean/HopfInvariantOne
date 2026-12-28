import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.M2D1Aux
import HopfInvariantOne.Impl.ExtCobar.Part2NonvanishBilinear

open HopfInvariantOne.Specs.M2D1Aux

theorem verify_m2d1c :
    ∀ i j : ℕ, HasGoodF i j → HasGoodB i j :=
  HopfInvariantOne.Impl.ExtCobar.Part2NonvanishBilinear.goodB_of_goodF
