import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitness
import HopfInvariantOne.Specs.CartanWordChains
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.WordAssemble

theorem verify_m4c1a1c
    (hJoin : HopfInvariantOne.Specs.CartanWordChains.JoinBoundaryStatement)
    (hDiag : HopfInvariantOne.Specs.CartanWordChains.CutDiagonalChainMapStatement) :
    HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness.WordCoboundaryStatement :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.word_assemble hJoin hDiag
