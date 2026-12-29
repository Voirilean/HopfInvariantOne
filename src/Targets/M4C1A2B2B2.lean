import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReduction
import HopfInvariantOne.Specs.SteenrodSquaresCartanWordStructure
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Valid

open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
open HopfInvariantOne.Specs.CartanWordTools

theorem verify_m4c1a2b2b2 (hb : WordBundle) (p q K : ℕ)
    (hK : K ≤ p + q) (hpos : 0 < p + q + K) :
    ∀ d : TableRedCutData p q K,
      tableRedQuadrupleValid p q K (tableRedCutQuadruple p q K d) :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Valid.tableRedCutQuadruple_valid hb p q K hK hpos
