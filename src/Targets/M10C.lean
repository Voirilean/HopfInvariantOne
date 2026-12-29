import HopfInvariantOne.Specs.SecondaryOpsBundles
import HopfInvariantOne.Impl.SecondaryOps.Calculus.Basic

theorem verify_m10c (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations)
    (α : HopfInvariantOne.Specs.SecondaryOpsBundles.SteenrodActionData S) :
    HopfInvariantOne.Specs.SecondaryOpsBundles.SecondaryUniquenessStatement S α ∧ HopfInvariantOne.Specs.SecondaryOpsBundles.SecondaryLinearityStatement S α :=
  HopfInvariantOne.Impl.SecondaryOps.Calculus.secondaryCalculus S α
