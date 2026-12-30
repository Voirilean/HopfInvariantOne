import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4Split

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_EXT_X4_NONPRIM`

Decomposes `PsiLoopFiberExtX4NonPrim` into two flat, independent proof obligations:
1. `PsiLoopH4Span`: `H⁴(Ω E_3; ℤ₂)` is spanned by `u₂²` and any `x₄` restricting to `e₄`.
2. `LoopSqZeroExistsNonPrim`: if `z ∈ H³(Y; ℤ₂)` has `z² = 0` and its cohomology suspension
   `u ∈ H²(ΩY; ℤ₂)` has `u² ≠ 0`, then `H⁴(ΩY; ℤ₂)` contains a non-primitive class.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4Split

/-- Child 1 (`M10M_BROWDER_X4_NONPRIM_H4SPAN`):
`H⁴(Ω E_3; ℤ₂)` is spanned by `u₂²` and any class `x₄` restricting to `e₄` along `Ω i_3`. -/
def PsiLoopH4Span : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
      (x₄ : SingCohomology (psiLoopSpace S σ ι ψ) 4),
      cohomologyMap (psiOmegaFiberIncl S σ ι ψ) 4 x₄ = psiOmegaFiberClass S σ ι ψ 1 →
      ∀ (w : SingCohomology (psiLoopSpace S σ ι ψ) 4),
        ∃ a b : ZMod 2,
          w = a • cupProduct 2 2 (psiLoopU2 S σ ι ψ) (psiLoopU2 S σ ι ψ) + b • x₄

/-- Child 2 (`M10M_BROWDER_X4_NONPRIM_P2`):
for any pointed space `(Y, y₀)` and `z ∈ H³(Y; ℤ₂)` with `z² = 0` whose cohomology suspension
`u = σ⁻¹(ev^*(z)) ∈ H²(ΩY; ℤ₂)` has `u² ≠ 0`, there exists a non-primitive class in `H⁴(ΩY; ℤ₂)`. -/
def LoopSqZeroExistsNonPrim : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (Y : Type) [TopologicalSpace Y] (y₀ : Y)
      (z : SingCohomology Y 3),
      cupProduct 3 3 z z = 0 →
      let u : SingCohomology (LoopSpace Y y₀) 2 :=
        (σ.susp 2 (by decide)).symm (cohomologyMap (evalLoop Y y₀) 3 z)
      cupProduct 2 2 u u ≠ 0 →
      ∃ w : SingCohomology (LoopSpace Y y₀) 4,
        cohomologyMap (loopMul Y y₀) 4 w ≠
          cohomologyMap ContinuousMap.fst 4 w + cohomologyMap ContinuousMap.snd 4 w

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4NonPrimSplit
