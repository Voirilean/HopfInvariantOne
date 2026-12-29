import HopfInvariantOne.Specs.CartanWordChains
import HopfInvariantOne.Specs.WordCoboundarySplit
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.WordAssemblePositive

theorem verify_m4c1a1c1
    (hJoin : HopfInvariantOne.Specs.CartanWordChains.JoinBoundaryStatement)
    (hDiag : HopfInvariantOne.Specs.CartanWordChains.CutDiagonalChainMapStatement) :
    HopfInvariantOne.Specs.WordCoboundarySplit.WordCoboundaryPositiveStatement :=
  HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.word_assemble_positive hJoin hDiag
