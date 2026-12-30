import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanSplit

/-!
# Split contracts for `M10M_BROWDER_X4_NONPRIM_H4SPAN_E2PRIME`

Decomposes `PsiLoopE2PrimeH4Span` (`H^4(ΩE'_2; ℤ₂) = ℤ₂{(u'_2)²}`) into two flat,
independent obligations:
1. `PsiE2PrimeH5Span`: `H^5(E'_2; ℤ₂)` is spanned by `Sq²(p'_2^*(ι_3))`.
2. `PsiE2PrimeEvalLoopSurj4`: `σ⁻¹ ∘ (evalLoop)^* : H^5(E'_2; ℤ₂) → H^4(ΩE'_2; ℤ₂)` is surjective.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit

/-- Child 1 (`M10M_BROWDER_X4_NONPRIM_H4SPAN_E2PRIME_H5`): every class in `H^5(E'_2; ℤ₂)`
is a `ℤ₂`-multiple of `Sq²(p'_2^*(ι_3))`. -/
def PsiE2PrimeH5Span : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
      (x : SingCohomology (psiE2Prime S σ ι ψ) 5),
      ∃ a : ZMod 2,
        x = a • S.sq 2 3
          (cohomologyMap
            (homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3)))
            3 (ι.ι 3))

/-- Child 2 (`M10M_BROWDER_X4_NONPRIM_H4SPAN_E2PRIME_LOOP`): the loop-suspension map
`σ⁻¹ ∘ (evalLoop)^* : H^5(E'_2; ℤ₂) → H^4(ΩE'_2; ℤ₂)` is surjective. -/
def PsiE2PrimeEvalLoopSurj4 : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
      (c : SingCohomology (psiLoopE2Prime S σ ι ψ) 4),
      ∃ x : SingCohomology (psiE2Prime S σ ι ψ) 5,
        (σ.susp 4 (by decide)).symm
          (cohomologyMap (evalLoop (psiE2Prime S σ ι ψ) (psiE2PrimeBase S σ ι ψ)) 5 x) = c

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanE2PrimeSplit
