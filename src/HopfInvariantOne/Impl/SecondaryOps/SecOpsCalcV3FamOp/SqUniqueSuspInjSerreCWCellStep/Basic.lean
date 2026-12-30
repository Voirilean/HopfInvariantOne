import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellExcision.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellConnVanish.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SerreCWCellDiskProd.Basic

/-!
# Reduction of `M10M_SQFAM_SQ_UNIQUE_SUSP_INJ_SERRE_CWCELL_STEP`

Assembles `PullbackCellStepStatement` from three independent sub-obligations:
1. `PullbackCellExcisionStatement` (excision + radial trivialization to `(D^{p+1} × F, S^p × F)`)
2. `ConnectedCohomologyVanishingStatement` (`IsNConnected m F → H^k(F) = 0` for `1 ≤ k ≤ m`)
3. `DiskProductRelCohomologyStatement` (projection map on `(D^{p+1} × F, S^p × F)`)
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCellStep.Basic

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueSuspInjAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSerreCWCellStepAux

theorem pullbackCellStep : PullbackCellStepStatement := by
  intro n hn B _ b₀ X p hnp g f' hF
  have hp : 1 ≤ p := le_trans hn hnp
  let F := PathFiber B b₀ (f' (mappingConeInl g (closedBallCenter (p + 1))))
  have hPath : PathConnectedSpace F := hF.1
  have hExc := SerreCWCellExcision.Basic.pullbackCellExcision b₀ X p hp g f'
  have hConn := SerreCWCellConnVanish.Basic.connectedCohomologyVanishing (n - 1) F hF
  have hDisk := SerreCWCellDiskProd.Basic.diskProductRelCohomology p hp F hPath
  constructor
  · intro q hq
    apply (hExc q).1
    by_cases hqp : q ≤ p + 1
    · exact (hDisk q).2.1 hqp
    · have hlt : p + 1 < q := Nat.lt_of_not_ge hqp
      have hk1 : 1 ≤ q - (p + 1) := by omega
      have hkm : q - (p + 1) ≤ n - 1 := by omega
      exact (hDisk q).2.2 hlt (hConn (q - (p + 1)) hk1 hkm)
  · exact (hExc (2 * n + 1)).2 (hDisk (2 * n + 1)).1

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUniqueSuspInjSerreCWCellStep.Basic
