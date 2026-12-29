import HopfInvariantOne.Specs.SteenrodSquaresCupI
import HopfInvariantOne.Specs.SteenrodSquaresCartan
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.Main

theorem verify_m4c1 :
    HopfInvariantOne.Specs.SteenrodSquares.CartanCoboundaryStatement :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.cartan_defect_coboundary
