import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitnessAux
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF

open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux

theorem verify_m4c1a2b :
    ∀ (p q K : ℕ) (hK : K ≤ p + q) (hpos : 0 < p + q + K)
      (a b : Finset (Fin (p + q + K + 1)) → ZMod 2),
      trFSum p q K a b = cartanTerm1 p q K a b :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.trFSum_eq_cartanTerm1
