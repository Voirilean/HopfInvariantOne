import HopfInvariantOne.Specs.SecOpsCosetExistSplit
import HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLift.CoordLift
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftSkel.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNull.Basic

/-!
# Assembly of `HomotopyFiberLiftStatement` from `EMSkelCollapseStatement` and `EMNullOfSkelTrivStatement`
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLift.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetExistSplit
open HopfInvariantOne.Specs.SecOpsCosetExistLiftSplit
open HopfInvariantOne.Impl.Cohomology.Main
open HopfInvariantOne.Impl.Cohomology.HomotopyInvariance
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLift.CoordLift
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftSkel.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLiftNull.Basic

theorem homotopyFiberLift : HomotopyFiberLiftStatement := by
  intro S α σ hS _ _ ι k d m hm U X _ u hu
  obtain ⟨φ, hφ⟩ := rep_on_cwApprox ι m hm u
  let f : C(GeomReal (singSimpSet X), emSpace m) := geomRealMap φ
  have hnull : ∀ r : Fin (d.J + 1),
      ContinuousMap.Homotopic ((emProdProj m d.J r).comp (U.kMap.comp f))
        (ContinuousMap.const (GeomReal (singSimpSet X)) (emBasepoint (m + 2 ^ r.1))) := by
    intro r
    have hq : 1 ≤ m + 2 ^ r.1 := by have := Nat.two_pow_pos r.1; omega
    let hr := (emProdProj m d.J r).comp (U.kMap.comp f)
    have hzero : cohomologyMap hr (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) = 0 :=
      coord_cohomology_zero hS U u hu f hφ r
    obtain ⟨h', hhom, hskel⟩ := emSkelCollapse (singSimpSet X) (m + 2 ^ r.1) hq hr
    obtain ⟨H⟩ := hhom
    have hzero' : cohomologyMap h' (m + 2 ^ r.1) (ι.ι (m + 2 ^ r.1)) = 0 := by
      have heq := congrArg (fun L => L (ι.ι (m + 2 ^ r.1)))
        (bundle.homotopy_invariance H (m + 2 ^ r.1))
      exact heq.symm.trans hzero
    exact ContinuousMap.Homotopic.trans ⟨H⟩
      (emNullOfSkelTriv (singSimpSet X) (m + 2 ^ r.1) hq (ι.ι (m + 2 ^ r.1))
        (ι.hι (m + 2 ^ r.1)) h' hskel hzero')
  obtain ⟨g, hg⟩ := lift_of_coord_nullhomotopic U f hnull
  refine ⟨g, ?_⟩
  rw [hg]
  exact hφ

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetExistLift.Basic
