import HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit
import HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
import HopfInvariantOne.Specs.SecOpsCosetExistLiftNullSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullPin.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullExt.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNull.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit
open HopfInvariantOne.Specs.SecOpsCosetCartanLiftSplit
open HopfInvariantOne.Specs.SecOpsCosetExistLiftNullSplit

theorem emNullOfSkelTriv : EMNullOfSkelTrivStatement := by
  intro S q hq ι hι h hskel hcoho
  have hskel' : ∀ y ∈ geomRealSkel S (q - 1), h y = emBasepoint q := by
    rintro y ⟨d, hd, σ, t, rfl⟩
    exact hskel d (by omega) σ t
  obtain ⟨h', hhom, h'skel⟩ :=
    HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullObs.Basic.killDimQObstruction
      HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullPin.Basic.sphereNullhomotopicInEM
      S q hq ι hι h hskel' hcoho
  exact hhom.trans
    (HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNullExt.Basic.extendNullAboveQ
      S q hq h' h'skel)

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNull.Basic
