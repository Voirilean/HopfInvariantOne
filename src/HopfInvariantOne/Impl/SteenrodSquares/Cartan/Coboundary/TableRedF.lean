import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitnessAux
import HopfInvariantOne.Specs.SteenrodSquaresCartanTableExpansion
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.CupIExpansion
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion

open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux
open HopfInvariantOne.Specs.SteenrodSquares.CartanTableExpansion

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary

theorem trFSum_eq_cartanTerm1 (p q K : ℕ) (hK : K ≤ p + q)
    (hpos : 0 < p + q + K)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) :
    trFSum p q K a b = cartanTerm1 p q K a b := by
  calc
    trFSum p q K a b = cartanQuadrupleSum p q K a b :=
      HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.trFSum_eq_quadrupleSum
        p q K hK hpos a b
    _ = cartanTerm1 p q K a b :=
      (HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.CupIExpansion.cartanTerm1_eq_quadrupleSum
        p q K a b).symm

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary
