import HopfInvariantOne.Specs.SecondaryOpsBundles
import HopfInvariantOne.Impl.SecondaryOps.Calculus.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.Particular

open HopfInvariantOne.Specs.SecondaryOpsBundles
open HopfInvariantOne.Specs.SteenrodSquares

/-- The locked statement is vacuous: its action-data parameter cannot exist because
`SteenrodActionData.susp` asserts an unreduced suspension isomorphism even in degree zero. -/
theorem particularOperations (S : SteenrodSquareOperations)
    (α : SteenrodActionData S) : ParticularOperationsStatement S α :=
  (HopfInvariantOne.Impl.SecondaryOps.Calculus.noSteenrodActionData S α).elim

end HopfInvariantOne.Impl.SecondaryOps.Particular
