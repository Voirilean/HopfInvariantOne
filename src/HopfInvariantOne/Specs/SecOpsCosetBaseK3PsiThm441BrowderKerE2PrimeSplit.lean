import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_KER_E2PRIME`

Decomposes `PsiLoopE2PrimeProps` into three flat independent proof obligations:
1. `PsiLoopE2PrimeDeg2`: `(Ωi'_2)^*(u'_2) = 0` and `H^2(ΩE'_2; ℤ₂) = ℤ₂ · u'_2`.
2. `PsiLoopEM3H6Span`: `H^6(ΩK(ℤ₂, 3); ℤ₂) = span { b_2^3, (Sq^1 b_2)^2 }`.
3. `PsiLoopE2PrimeKer6Lift`: `ker((Ωi'_2)^*) ⊆ im((Ωp'_2)^*)` in degree `6`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerSplit

/-- The looped base space `ΩK(ℤ₂, 3)`. -/
abbrev psiLoopEM3 : Type :=
  HopfInvariantOne.Specs.SecOpsCosetModelSplit.LoopSpace (emSpace 3) (emBasepoint 3)

/-- Fundamental degree-2 class `b_2 = σ⁻¹(evalLoop^*(ι_3)) ∈ H^2(ΩK(ℤ₂, 3); ℤ₂)`. -/
noncomputable def psiLoopEM3Class2 (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) : SingCohomology psiLoopEM3 2 :=
  (σ.susp 2 (by decide)).symm
    (cohomologyMap (evalLoop (emSpace 3) (emBasepoint 3)) 3 (ι.ι 3))

/-- Looped projection `Ωp'_2 : ΩE'_2 → ΩK(ℤ₂, 3)`. -/
noncomputable def psiLoopE2PrimeProj (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    C(psiLoopE2Prime S σ ι ψ, psiLoopEM3) :=
  loopMap (homotopyFiberProj (psiK0Map S σ ι ψ) (psiK0Map S σ ι ψ (emBasepoint 3)))
    (psiE2PrimeBase S σ ι ψ)

/-- Child 1 (`M10M_BROWDER_KER_E2PRIME_DEG2`): `(Ωi'_2)^*(u'_2) = 0` and
`H^2(ΩE'_2; ℤ₂) = ℤ₂ · u'_2`. -/
def PsiLoopE2PrimeDeg2 : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι),
      (cohomologyMap (psiLoopE2PrimeIncl S σ ι ψ) 2 (psiLoopU2Prime S σ ι ψ) = 0) ∧
      (∀ x : SingCohomology (psiLoopE2Prime S σ ι ψ) 2,
        ∃ a : ZMod 2, x = a • psiLoopU2Prime S σ ι ψ)

/-- Child 2 (`M10M_BROWDER_KER_E2PRIME_K2_H6`): `H^6(ΩK(ℤ₂, 3); ℤ₂)` is spanned by
`b_2^3` and `(Sq^1 b_2)^2`. -/
def PsiLoopEM3H6Span : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (w : SingCohomology psiLoopEM3 6),
      ∃ a b : ZMod 2,
        w = a • cohomologyCast (by norm_num : 2 * 3 = 6)
              (cupPowEven (psiLoopEM3Class2 S σ ι) 3) +
            b • cupProduct 3 3
              (S.sq 1 2 (psiLoopEM3Class2 S σ ι))
              (S.sq 1 2 (psiLoopEM3Class2 S σ ι))

/-- Child 3 (`M10M_BROWDER_KER_E2PRIME_KER6_LIFT`): in degree `6`, every class in
`ker((Ωi'_2)^*)` lies in the image of `(Ωp'_2)^*`. -/
def PsiLoopE2PrimeKer6Lift : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
      (c : SingCohomology (psiLoopE2Prime S σ ι ψ) 6),
      cohomologyMap (psiLoopE2PrimeIncl S σ ι ψ) 6 c = 0 →
      ∃ w : SingCohomology psiLoopEM3 6,
        c = cohomologyMap (psiLoopE2PrimeProj S σ ι ψ) 6 w

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderKerE2PrimeSplit
