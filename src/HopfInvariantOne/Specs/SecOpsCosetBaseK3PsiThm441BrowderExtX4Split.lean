import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_EXT_X4`

Decomposes `PsiLoopFiberExtX4Exists` into two flat, independent obligations:
1. `PsiLoopAxisKerSpan4`: any degree-4 class on `Ω E_3 × Ω E_3` vanishing on both
   coordinate axes is a `ℤ₂`-multiple of `π₁^*(u₂) ∪ π₂^*(u₂)`.
2. `PsiLoopFiberExtX4NonPrim`: any degree-4 class `x₄` on `Ω E_3` restricting to `e₄`
   along `Ω i_3` is non-primitive under `loopMul`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4Split

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiEvalSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtSplit

/-- Constant-loop basepoint of `Ω E_3`. -/
def psiLoopBase (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) : psiLoopSpace S σ ι ψ :=
  ⟨ContinuousMap.const _ (psiE3Base S σ ι ψ), rfl, rfl⟩

/-- Left coordinate-axis inclusion `γ ↦ (γ, e₀)` into `Ω E_3 × Ω E_3`. -/
def psiLoopAxisLeft (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    C(psiLoopSpace S σ ι ψ, psiLoopSpace S σ ι ψ × psiLoopSpace S σ ι ψ) :=
  (ContinuousMap.id _).prodMk (ContinuousMap.const _ (psiLoopBase S σ ι ψ))

/-- Right coordinate-axis inclusion `γ ↦ (e₀, γ)` into `Ω E_3 × Ω E_3`. -/
def psiLoopAxisRight (S : SteenrodSquareOperations) (σ : SuspensionStructure S)
    (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι) :
    C(psiLoopSpace S σ ι ψ, psiLoopSpace S σ ι ψ × psiLoopSpace S σ ι ψ) :=
  (ContinuousMap.const _ (psiLoopBase S σ ι ψ)).prodMk (ContinuousMap.id _)

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_EXT_X4_SPAN`):
the degree-4 kernel of both coordinate-axis restrictions on `Ω E_3 × Ω E_3` is spanned
by `π₁^*(u₂) ∪ π₂^*(u₂)`. -/
def PsiLoopAxisKerSpan4 : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
      (w : SingCohomology (psiLoopSpace S σ ι ψ × psiLoopSpace S σ ι ψ) 4),
      cohomologyMap (psiLoopAxisLeft S σ ι ψ) 4 w = 0 →
      cohomologyMap (psiLoopAxisRight S σ ι ψ) 4 w = 0 →
      ∃ c : ZMod 2,
        w = c • cupProduct 2 2
          (cohomologyMap ContinuousMap.fst 2 (psiLoopU2 S σ ι ψ))
          (cohomologyMap ContinuousMap.snd 2 (psiLoopU2 S σ ι ψ))

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_THM441_BROWDER_EXT_X4_NONPRIM`):
every class `x₄ ∈ H^4(Ω E_3; ℤ₂)` restricting to `e₄` along `Ω i_3` is non-primitive
under `loopMul`. -/
def PsiLoopFiberExtX4NonPrim : Prop :=
  ∀ (S : SteenrodSquareOperations) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (ψ : UniversalPsiOp S σ ι)
      (x₄ : SingCohomology (psiLoopSpace S σ ι ψ) 4),
      cohomologyMap (psiOmegaFiberIncl S σ ι ψ) 4 x₄ = psiOmegaFiberClass S σ ι ψ 1 →
      cohomologyMap (loopMul (psiE3 S σ ι ψ) (psiE3Base S σ ι ψ)) 4 x₄ ≠
        cohomologyMap ContinuousMap.fst 4 x₄ + cohomologyMap ContinuousMap.snd 4 x₄

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiThm441BrowderExtX4Split
