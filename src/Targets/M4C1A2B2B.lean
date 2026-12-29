import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReduction
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Forward

open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction

theorem verify_m4c1a2b2b (p q K : ℕ)
    (hK : K ≤ p + q) (hpos : 0 < p + q + K) :
    (∀ d : TableRedCutData p q K, tableRedQuadrupleValid p q K
      (tableRedCutQuadruple p q K d)) ∧
    Function.Injective (tableRedCutQuadruple p q K) :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Forward.tableRedCutQuadruple_valid_injective p q K hK hpos
