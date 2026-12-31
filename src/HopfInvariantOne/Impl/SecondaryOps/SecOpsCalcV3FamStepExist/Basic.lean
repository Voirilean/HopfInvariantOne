import HopfInvariantOne.Specs.SecOpsCalcV3FamAux
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.Basic

/-!
# Existence of a particular operation with the `ℂP^∞` evaluations for every standard cycle

Directly applies `HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.opEvalStd`
(proved in card `M10M_SYS_VAL_FAMOP`) to establish `existOpEvalStd`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamStepExist

/-- **Adams 1960, Theorem 4.5.1 (`M10M_SYS_VAL_FAMSTEP_EXIST`)**: for every family `S` of
mod 2 Steenrod squares with `SteenrodSquaresAxioms S`, every compatible left action `α`
(`SteenrodActionProps S α`), every natural suspension structure `σ` (`SuspensionPropsV3 S σ`),
every `k ≥ 3`, and every standard cycle datum `d : StdCycle S α k`, there exists a particular
stable secondary operation `op : SecondaryOp S α σ d.z d.N d.hN d.J` satisfying `OpEvalStd`. -/
theorem existOpEvalStd :
    ∀ (S : HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquareOperations)
      (α : HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodAction S)
      (σ : HopfInvariantOne.Specs.SecondaryOpsV2.SuspensionStructure S),
      HopfInvariantOne.Specs.SteenrodSquares.SteenrodSquaresAxioms S →
      HopfInvariantOne.Specs.SecondaryOpsV2.SteenrodActionProps S α →
      HopfInvariantOne.Specs.SecondaryOpsV3.SuspensionPropsV3 S σ →
      ∀ (k : ℕ) (hk : 3 ≤ k)
        (d : HopfInvariantOne.Specs.SecOpsCalcV3FamAux.StdCycle S α k),
        ∃ op : HopfInvariantOne.Specs.SecondaryOpsV2.SecondaryOp S α σ
            d.z d.N d.hN d.J,
          HopfInvariantOne.Specs.SecOpsCalcV3FamAux.OpEvalStd S α σ k hk
            d.z d.N d.hN d.J op :=
  HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.opEvalStd

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamStepExist
