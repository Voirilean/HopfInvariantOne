import HopfInvariantOne.Specs.SteenrodSquaresCartan
import HopfInvariantOne.Specs.SteenrodSquaresCartanComb
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.Translation

theorem verify_m4c1b
    (h : HopfInvariantOne.Specs.SteenrodSquares.CartanComb.CombCartanWitnessStatement) :
    HopfInvariantOne.Specs.SteenrodSquares.CartanCoboundaryStatement :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.comb_to_coboundary h
