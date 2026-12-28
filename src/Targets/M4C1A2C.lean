import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitnessAux
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.Alternating

open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux

theorem verify_m4c1a2c :
    ∀ (p q K : ℕ) (hK : K ≤ p + q) (hpos : 0 < p + q + K)
      (a b : Finset (Fin (p + q + K + 1)) → ZMod 2),
      concatSum p q K a b = cartanTerm2 p q K a b :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.concatSum_eq_cartanTerm2
