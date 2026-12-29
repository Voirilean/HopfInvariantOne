import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitnessAux
import HopfInvariantOne.Specs.SteenrodSquaresCartanTableExpansion
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion

open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableExpansion

theorem verify_m4c1a2b2 (p q K : ℕ) (hK : K ≤ p + q)
    (hpos : 0 < p + q + K)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) :
    trFSum p q K a b = cartanQuadrupleSum p q K a b :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.trFSum_eq_quadrupleSum p q K hK hpos a b
