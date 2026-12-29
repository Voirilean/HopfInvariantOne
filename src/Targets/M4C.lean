import HopfInvariantOne.Specs.SteenrodSquaresCupI
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Main

theorem verify_m4c
    (hb : HopfInvariantOne.Specs.SteenrodSquares.CupIBasicBundle)
    (hc : HopfInvariantOne.Specs.SteenrodSquares.CupICoboundaryBundle)
    (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations)
    (hS : HopfInvariantOne.Specs.SteenrodSquares.SqAgreesWithCupI hc S) :
    HopfInvariantOne.Specs.SteenrodSquares.SteenrodCartanAxiom S :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.cartan_formula hb hc S hS
