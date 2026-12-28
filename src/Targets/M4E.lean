import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Impl.SteenrodSquares.AdemNotPowTwo.Main

theorem verify_m4e
    (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations)
    (hS : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquaresAxioms S) :
    HopfInvariantOne.Specs.SteenrodSquares.AdemNotPowTwo S :=
  HopfInvariantOne.Impl.SteenrodSquares.AdemNotPowTwo.adem_notPowTwo S hS
