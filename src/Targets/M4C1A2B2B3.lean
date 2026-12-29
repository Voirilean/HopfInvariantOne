import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReduction
import HopfInvariantOne.Specs.SteenrodSquaresCartanWordStructure
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Injective

open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
open HopfInvariantOne.Specs.CartanWordTools

theorem verify_m4c1a2b2b3 (hb : WordBundle) (p q K : ℕ)
    (hK : K ≤ p + q) (hpos : 0 < p + q + K) :
    Function.Injective (tableRedCutQuadruple p q K) :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Injective.tableRedCutQuadruple_injective hb p q K hK hpos
