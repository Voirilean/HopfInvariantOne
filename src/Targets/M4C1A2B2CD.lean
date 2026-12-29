import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReductionSurj
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjCut

open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReductionSurj

theorem verify_m4c1a2b2cd (p q K : ℕ) (hK : K ≤ p + q) (hpos : 0 < p + q + K)
    (Q : CartanQuadrupleData (NN p q K))
    (hQ : tableRedQuadrupleValid p q K Q)
    (hA : SurjStructure p q K Q) (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q) :
    CutValidClaim p q K Q :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjCutPart.surj_cut_valid p q K hK hpos Q hQ hA hB hC
