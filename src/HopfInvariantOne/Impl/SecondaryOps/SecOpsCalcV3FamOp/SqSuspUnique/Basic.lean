import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqFamSplit
import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqSuspSplit
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.Basic
import HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUnique.Basic

/-!
# Reduction of `M10M_SQFAM_SQ_SUSP_UNIQUE`

Combines `SteenrodSquaresUnique` (`S₁ = S₂`) and `SuspensionUnique` (pointwise equality of
`σ₁.susp` and `σ₂.susp`) to conclude `∃ hS : S₁ = S₂, HEq σ₁ σ₂`.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqSuspUnique.Basic

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqFamSplit
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SuspUnique.Basic
open HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqUnique.Basic

theorem steenrodSqSuspUnique : SteenrodSqSuspUnique := by
  intro S₁ S₂ σ₁ σ₂ hS₁ hS₂ hσ₁ hσ₂
  have hS : S₁ = S₂ := steenrodSquaresUnique S₁ S₂ hS₁ hS₂
  refine ⟨hS, ?_⟩
  subst hS
  have hσ : σ₁ = σ₂ := by
    cases σ₁ with
    | mk s₁ =>
      cases σ₂ with
      | mk s₂ =>
        congr 1
        funext X inst n hn
        letI : TopologicalSpace X := inst
        exact LinearEquiv.ext (fun x =>
          suspensionUnique S₁ S₁ ⟨s₁⟩ ⟨s₂⟩ hS₁ hS₁ hσ₁ hσ₂ (X := X) (n := n) hn x)
  rw [hσ]

end HopfInvariantOne.Impl.SecondaryOps.SecOpsCalcV3FamOp.SqSuspUnique.Basic
