import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit

/-!
# Split contracts for `M10M_BROWDER_X4_NONPRIM_H4SPAN`

Isolates two flat, independent obligations for `PsiLoopH4Span`:
1. `PsiLoopH4ProdSplit`: degree-4 cohomology product splitting `Φ : |Sing(ΩE'_2)| × Y_{4,5} → ΩE_3`
   compatible with `u₂` and `u'_2`.
2. `PsiLoopE2PrimeH4Span`: degree-4 cohomology of `ΩE'_2` is spanned by `(u'_2)²`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiOpStablePropsSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit

/-- Child 1 (`M10M_BROWDER_X4_NONPRIM_H4SPAN_SPLIT`): map `Φ : |Sing(ΩE'_2)| × Y_{4,5} → ΩE_3`
inducing a bijection on `H^4(-; ℤ₂)` and compatible with `u₂` and `u'_2`. -/
def PsiLoopH4ProdSplit : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      ∃ (x₀ : GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ)))
        (Φ : C(GeomReal (singSimpSet (psiLoopE2Prime S σ ι ψ)) × psiLoopY45 S σ ι ψ,
               psiLoopSpace S σ ι ψ)),
        Function.Bijective (cohomologyMap Φ 4) ∧
        (cohomologyMap (Φ.comp (prodInl (psiLoopY45Base S σ ι ψ))) 2 (psiLoopU2 S σ ι ψ) =
          cohomologyMap (geomRealCounit (psiLoopE2Prime S σ ι ψ)) 2 (psiLoopU2Prime S σ ι ψ)) ∧
        (cohomologyMap (Φ.comp (prodInr x₀)) 2 (psiLoopU2 S σ ι ψ) = 0)

/-- Child 2 (`M10M_BROWDER_X4_NONPRIM_H4SPAN_E2PRIME`): every class in `H^4(ΩE'_2; ℤ₂)`
is a `ℤ₂`-multiple of `(u'_2)²`. -/
def PsiLoopE2PrimeH4Span : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
      (c : SingCohomology (psiLoopE2Prime S σ ι ψ) 4),
      ∃ a : ZMod 2,
        c = a • cupProduct 2 2 (psiLoopU2Prime S σ ι ψ) (psiLoopU2Prime S σ ι ψ)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4H4SpanSplit
