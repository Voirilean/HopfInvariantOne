import HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Skel.Basic

/-!
# EM Skeleton Collapse for Step23 Stable Pullback CW-Lift

Proves `EMSkelCollapseStatement` (`M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_PULLBACK_LIFT_SKEL`)
directly from the already-established skeletal compression theorem
`CosetCartanLift.Skel.Basic.skelCompressAndExtendEM`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Skel.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Skel.Basic

theorem emSkelCollapse : EMSkelCollapseStatement := by
  intro S q hq h
  obtain ⟨h', hhom, hh'⟩ := (skelCompressAndExtendEM S q hq).1 h
  exact ⟨h', hhom, fun d hd σ t => hh' _ ⟨d, by omega, σ, t, rfl⟩⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetBaseK3.Step23.StablePullback.Lift.Skel.Basic
