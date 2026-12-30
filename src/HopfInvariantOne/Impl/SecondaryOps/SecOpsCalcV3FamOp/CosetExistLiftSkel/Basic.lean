import HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Skel.Basic

/-!
# Collapsing the `(q - 1)`-skeleton of `|S|` to the basepoint in `emSpace q`

Proves `EMSkelCollapseStatement` (`M10M_SQFAM_COSET_EXIST_LIFT_SKEL`) directly from the
skeletal compression half of `CosetCartanLift.Skel.Basic.skelCompressAndExtendEM`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftSkel.Basic

open HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetCartanLift.Skel.Basic

/-- Every continuous map `h : |S| → emSpace q` (`q ≥ 1`) is homotopic to a map sending the
`(q - 1)`-skeleton of `|S|` to `emBasepoint q`. -/
theorem emSkelCollapse : EMSkelCollapseStatement := by
  intro S q hq h
  obtain ⟨h', hhom, hskel⟩ := (skelCompressAndExtendEM S q hq).1 h
  refine ⟨h', hhom, fun d hd σ t => ?_⟩
  exact hskel _ ⟨d, by omega, σ, t, rfl⟩

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftSkel.Basic
