import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReduction
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Surjective

open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction

theorem verify_m4c1a2b2c (p q K : ℕ)
    (hK : K ≤ p + q) (hpos : 0 < p + q + K) :
    ∀ Q : CartanQuadrupleData (p + q + K + 1),
      tableRedQuadrupleValid p q K Q →
      ∃ d : TableRedCutData p q K, tableRedCutQuadruple p q K d = Q :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Surjective.tableRedCutQuadruple_surjective p q K hK hpos
