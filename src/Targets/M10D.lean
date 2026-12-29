import HopfInvariantOne.Specs.SecondaryOpsBundles
import HopfInvariantOne.Impl.SecondaryOps.Particular.Basic

theorem verify_m10d (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations)
    (α : HopfInvariantOne.Specs.SecondaryOpsBundles.SteenrodActionData S) : HopfInvariantOne.Specs.SecondaryOpsBundles.ParticularOperationsStatement S α :=
  HopfInvariantOne.Impl.SecondaryOps.Particular.particularOperations S α
