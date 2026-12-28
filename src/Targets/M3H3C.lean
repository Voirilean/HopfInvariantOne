import HopfInvariantOne.Specs.HopfCupSquareAux
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.Main

theorem verify_m3h3c
    (hDISK : HopfInvariantOne.Specs.HopfCupSquareAux.HopfDiskModelBundle) :
    HopfInvariantOne.Specs.HopfCupSquareAux.UnitalSliceBundle :=
  HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.bundle hDISK
