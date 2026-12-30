import HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Reduce.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.CupSq.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidBase.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.MidStep.Basic

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Basic

open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishSplit
open HopfInvariantOne.Specs.SecOpsCosetSquaringCongStableAuxVanishStdFibCondSplit

theorem auxStdCycleVanish_of_emSpan : AuxStableEMSpan → AuxStdCycleVanish := by
  intro hEM
  have htwo : ∀ r : ℕ, 2 ≤ r → TwoStageStdCycleVanishAt r := by
    intro r hr
    refine Nat.le_induction ?_ ?_ r hr
    · exact CupSq.Basic.auxStdFibCupSquareStep 2 (le_refl 2) MidBase.Basic.auxStdFibMidBase
    · intro n hn ih
      have hmid : MidDegPullbackVanishAt (n + 1) :=
        MidStep.Basic.auxStdFibMidStep hEM (n + 1) (by omega) (by simpa using ih)
      exact CupSq.Basic.auxStdFibCupSquareStep (n + 1) (by omega) hmid
  exact Reduce.Basic.auxStdFibReduceToTwoStage hEM htwo

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.CosetSquaring.Cong.Stable.AuxVanish.StdFib.Cond.Basic
