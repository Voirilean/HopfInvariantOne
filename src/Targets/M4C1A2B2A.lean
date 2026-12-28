import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitnessAux
import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReduction
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Flatten

open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux

theorem verify_m4c1a2b2a (p q K : ℕ)
    (a b : Finset (Fin (p + q + K + 1)) → ZMod 2) :
    trFSum p q K a b = tableRedCutSum p q K a b :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Flatten.trFSum_eq_tableRedCutSum p q K a b
