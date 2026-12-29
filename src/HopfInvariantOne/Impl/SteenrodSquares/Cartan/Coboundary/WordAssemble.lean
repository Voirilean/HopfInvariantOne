import HopfInvariantOne.Specs.CartanWordChains
import HopfInvariantOne.Specs.SteenrodSquaresCartanCombWitness
import HopfInvariantOne.Specs.WordCoboundarySplit
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.WordAssembleZero
import HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary.WordAssemblePositive

namespace HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary

theorem word_assemble
    (hJoin : HopfInvariantOne.Specs.CartanWordChains.JoinBoundaryStatement)
    (hDiag : HopfInvariantOne.Specs.CartanWordChains.CutDiagonalChainMapStatement) :
    HopfInvariantOne.Specs.SteenrodSquares.CartanCombWitness.WordCoboundaryStatement := by
  intro s p q N a b ha hb
  cases N with
  | zero =>
      exact word_assemble_zero s p q a b ha hb
  | succ n =>
      exact word_assemble_positive hJoin hDiag s p q (n + 1) (Nat.succ_pos n) a b ha hb

end HopfInvariantOne.Impl.SteenrodSquares.Cartan.Coboundary
