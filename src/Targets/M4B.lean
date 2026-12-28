import HopfInvariantOne.Specs.SteenrodSquaresCupI
import HopfInvariantOne.Impl.SteenrodSquares.Basic.Main

theorem verify_m4b
    (hb : HopfInvariantOne.Specs.SteenrodSquares.CupIBasicBundle)
    (hc : HopfInvariantOne.Specs.SteenrodSquares.CupICoboundaryBundle) :
    ∃ S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations,
      HopfInvariantOne.Specs.SteenrodSquares.SteenrodBasicAxioms S ∧
        HopfInvariantOne.Specs.SteenrodSquares.SqAgreesWithCupI hc S :=
  HopfInvariantOne.Impl.SteenrodSquares.Basic.basic_steenrodSquares hb hc
