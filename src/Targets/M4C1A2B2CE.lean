import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReductionSurj
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjFaces

open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReductionSurj

theorem verify_m4c1a2b2ce (p q K : ℕ) (hK : K ≤ p + q) (hpos : 0 < p + q + K)
    (Q : CartanQuadrupleData (NN p q K))
    (hQ : tableRedQuadrupleValid p q K Q)
    (hA : SurjStructure p q K Q) (hB : SurjBlock p q K Q) (hC : SurjWord p q K Q) :
    FacesClaim p q K Q :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.SurjFacesPart.surj_faces p q K hK hpos Q hQ hA hB hC
