import HopfInvariantOne.Specs.SteenrodSquaresCartanTableReduction
import HopfInvariantOne.Specs.SteenrodSquaresCartanWordStructure
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Structure
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Valid
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Injective

open HopfInvariantOne.Specs.SteenrodSquares.CartanTableReduction
open HopfInvariantOne.Specs.CartanWordTools

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Forward

theorem tableRedCutQuadruple_valid_injective (p q K : ℕ)
    (hK : K ≤ p + q) (hpos : 0 < p + q + K) :
    (∀ d : TableRedCutData p q K, tableRedQuadrupleValid p q K
      (tableRedCutQuadruple p q K d)) ∧
    Function.Injective (tableRedCutQuadruple p q K) :=
  ⟨HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Valid.tableRedCutQuadruple_valid
      HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Structure.trFWord_goodBundle p q K hK hpos,
   HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Injective.tableRedCutQuadruple_injective
      HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Structure.trFWord_goodBundle p q K hK hpos⟩

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF.WordExpansion.Forward
