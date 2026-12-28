import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.M2D1Aux
import HopfInvariantOne.Impl.ExtCobar.Part2NonvanishPoly
import HopfInvariantOne.Impl.ExtCobar.Part2NonvanishDual
import HopfInvariantOne.Impl.ExtCobar.Part2NonvanishBilinear
import HopfInvariantOne.Impl.ExtCobar.Part2NonvanishCobar

/-!
# `M2D1`: Nonvanishing of `h_j h_i` (`j ≥ i`, `j ≠ i + 1`) in `H²(A)`

Assembly of the four flat sub-cards:

* `M2D1A`: polynomial non-membership `PolyNonMem i j` (substitution chain);
* `M2D1B`: finite-dimensional duality `PolyNonMem i j → HasGoodF i j`;
* `M2D1C`: bilinear pairing on `Ā*` from a good weight function;
* `M2D1D`: cobar assembly `HasGoodB i j → h_j h_i ≠ 0`.

See `notes/M2D1.tex` for the detailed mathematics
(Adams 1960, Theorem 2.5.1(2), p. 45).
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part2Nonvanishing

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.M2D1Aux

theorem nonvanishing :
    ∀ p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 },
      cobarCup 1 1 (hClass p.1.2) (hClass p.1.1) ≠ 0 := by
  intro p
  exact HopfInvariantOne.Impl.ExtCobar.Part2NonvanishCobar.cobarCup_ne_zero_of_goodB
    p.1.1 p.1.2
    (HopfInvariantOne.Impl.ExtCobar.Part2NonvanishBilinear.goodB_of_goodF p.1.1 p.1.2
      (HopfInvariantOne.Impl.ExtCobar.Part2NonvanishDual.goodF_of_poly_nonmem p.1.1 p.1.2
        (HopfInvariantOne.Impl.ExtCobar.Part2NonvanishPoly.poly_nonmem p.1.1 p.1.2
          p.2.1 p.2.2)))

end HopfInvariantOne.Impl.ExtCobar.Part2Nonvanishing
