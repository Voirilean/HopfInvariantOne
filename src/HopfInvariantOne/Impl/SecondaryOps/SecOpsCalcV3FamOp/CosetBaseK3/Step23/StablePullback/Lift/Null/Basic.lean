import HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNull.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Null.Basic

open HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit

/-- EM nullhomotopy of skeleton-trivial maps for the Step 23 stable pullback CW-lift,
reusing the verified mainline proof `CosetExistLiftNull.Basic.emNullOfSkelTriv`. -/
theorem emNullOfSkelTriv : EMNullOfSkelTrivStatement :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNull.Basic.emNullOfSkelTriv

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Null.Basic
