import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.M2D1Aux
import HopfInvariantOne.Impl.ExtCobar.Part2NonvanishDual

open HopfInvariantOne.Specs.M2D1Aux

theorem verify_m2d1b :
    ∀ i j : ℕ, PolyNonMem i j → HasGoodF i j :=
  HopfInvariantOne.Impl.ExtCobar.Part2NonvanishDual.goodF_of_poly_nonmem
