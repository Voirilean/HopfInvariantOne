import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitness
import HopfInvariantOne.Specs.CartanWordChains
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.JoinBoundary
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.CutDiagonal
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.WordAssemble

/-!
# Leibniz rule for the Surjection word action (`M4C1A1`)

Reduction of `WordCoboundaryStatement` from the three flat direct sub-cards of
`M4C1A1` (McClure–Smith, *Multivariable cochain operations and little `n`-cubes*,
Proposition 2.18; Berger–Fresse, *Combinatorial operad actions on cochains*,
§2.2):

* `join_boundary` — the join boundary formula for the disjoint-union convolution
  of normalized `F₂`-chains;
* `cut_diagonal_chain_map` — the iterated interval-cut diagonal commutes with
  the chain boundary;
* `word_assemble` — assembly of the cochain-level Leibniz rule from these two
  chain identities.
-/

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary

theorem word_coboundary :
    HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness.WordCoboundaryStatement :=
  word_assemble join_boundary cut_diagonal_chain_map

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary
