import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_EXT`

Decomposes `PsiLoopFiberExtExists` into two flat, independent obligations:
1. `PsiLoopFiberExtX5Exists`: primitive fiber-extension class `x₅ ∈ H^5(ΩE_3; ℤ₂)` restricting to `e₅`.
2. `PsiLoopFiberExtX4Exists`: fiber-extension class `x₄ ∈ H^4(ΩE_3; ℤ₂)` restricting to `e₄` with
   reduced Hopf coproduct `π₁^*(u₂) ∪ π₂^*(u₂)`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_EXT_X5`):
existence of a primitive class `x₅ ∈ H^5(ΩE_3; ℤ₂)` restricting to `e₅`. -/
def PsiLoopFiberExtX5Exists : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      ∃ x₅ : SingCohomology (psiLoopSpace S σ ι ψ) 5,
        cohomologyMap (psiOmegaFiberIncl S σ ι ψ) 5 x₅ =
          psiOmegaFiberClass S σ ι ψ 2 ∧
        cohomologyMap (loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)) 5 x₅ =
          cohomologyMap ContinuousMap.fst 5 x₅ + cohomologyMap ContinuousMap.snd 5 x₅

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_EXT_X4`):
existence of `x₄ ∈ H^4(ΩE_3; ℤ₂)` restricting to `e₄` with reduced coproduct `u₂ ⊗ u₂`. -/
def PsiLoopFiberExtX4Exists : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      ∃ x₄ : SingCohomology (psiLoopSpace S σ ι ψ) 4,
        cohomologyMap (psiOmegaFiberIncl S σ ι ψ) 4 x₄ =
          psiOmegaFiberClass S σ ι ψ 1 ∧
        cohomologyMap (loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)) 4 x₄ -
          (cohomologyMap ContinuousMap.fst 4 x₄ + cohomologyMap ContinuousMap.snd 4 x₄) =
          cupProduct 2 2
            (cohomologyMap ContinuousMap.fst 2 (psiLoopU2 S σ ι ψ))
            (cohomologyMap ContinuousMap.snd 2 (psiLoopU2 S σ ι ψ))

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtSplit
