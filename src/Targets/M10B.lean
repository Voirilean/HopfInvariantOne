import HopfInvariantOne.Specs.SecondaryOpsBundles
import HopfInvariantOne.Impl.SecondaryOps.Existence.Basic

theorem verify_m10b (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations)
    (α : HopfInvariantOne.Specs.SecondaryOpsBundles.SteenrodActionData S) : HopfInvariantOne.Specs.SecondaryOpsBundles.SecondaryExistenceStatement S α :=
  HopfInvariantOne.Impl.SecondaryOps.Existence.secondaryExistence S α
