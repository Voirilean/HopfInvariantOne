import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitness
import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitnessAux
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.BoundaryDecomp
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.TableRedF
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.Alternating

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary

open HopfInvariantOne.Specs.SteenrodSquares.CartanComb
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness
open HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitnessAux

theorem boundary_witness : BoundaryWitnessStatement := by
  intro p q K hK hpos a b ha hb
  have h1 := boundary_decomp p q K hK hpos a b ha hb
  have h2 := trFSum_eq_cartanTerm1 p q K hK hpos a b
  have h3 := concatSum_eq_cartanTerm2 p q K hK hpos a b
  rw [h1, h2, h3]
  exact (cartanDefectComb_eq_terms p q K hK a b).symm

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary
