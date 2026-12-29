import HopfInvariantOne.Specs.SteenrodSquaresCupI
import HopfInvariantOne.Impl.SteenrodSquares.Adem.Main

theorem verify_m4d
    (hb : HopfInvariantOne.Specs.SteenrodSquares.CupIBasicBundle)
    (hc : HopfInvariantOne.Specs.SteenrodSquares.CupICoboundaryBundle)
    (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations)
    (hS : HopfInvariantOne.Specs.SteenrodSquares.SqAgreesWithCupI hc S) :
    HopfInvariantOne.Specs.SteenrodSquares.SteenrodAdemAxiom S :=
  HopfInvariantOne.Impl.SteenrodSquares.Adem.adem_relations hb hc S hS
