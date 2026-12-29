import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReductionSurj
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjStructure

open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReductionSurj

theorem verify_m4c1a2b2ca (p q K : ℕ) (hK : K ≤ p + q) (hpos : 0 < p + q + K)
    (Q : CartanQuadrupleData (NN p q K))
    (hQ : tableRedQuadrupleValid p q K Q) :
    SurjStructure p q K Q :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjStructurePart.surj_structure p q K hK hpos Q hQ
