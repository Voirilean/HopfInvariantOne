import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitnessAux
import HopfInvariantOne.Specs.SteenrodSquaresCartanTableExpansion
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.CupIExpansion

open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableExpansion

theorem verify_m4c1a2b1 (p q K : ℕ)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) :
    cartanTerm1 p q K a b = cartanQuadrupleSum p q K a b :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.CupIExpansion.cartanTerm1_eq_quadrupleSum p q K a b
