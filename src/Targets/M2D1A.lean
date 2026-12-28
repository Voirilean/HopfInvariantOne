import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.M2D1Aux
import HopfInvariantOne.Impl.ExtCobar.Part2NonvanishPoly

open HopfInvariantOne.Specs.M2D1Aux

theorem verify_m2d1a :
    ∀ i j : ℕ, i ≤ j → j ≠ i + 1 → PolyNonMem i j :=
  HopfInvariantOne.Impl.ExtCobar.Part2NonvanishPoly.poly_nonmem
