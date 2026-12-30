import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit

/-!
# Revised split contracts for `M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ`

Replaces the mathematically false `Step23PsiE8Vanish` (which erroneously claimed
`H^{10}(E₈; ℤ₂) = 0`) with two mathematically valid, flat proof obligations:
1. `Step23PsiE8LowVanish`: `H^q(E₈; ℤ₂) = 0` for `1 ≤ q ≤ 7` (7-connectedness of `E₈`).
2. `Step23PsiE8Deg10Pullback`: for any lift `g₈ : |Sing(ℂP^∞)| → E₈` of `q*(y^4)`,
   `g₈* : H^{10}(E₈; ℤ₂) → H^{10}(|Sing(ℂP^∞)|; ℤ₂)` is zero.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqV2Split

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit

/-- Child (`M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_E8LOW`): cohomology vanishing
`H^q(E₈; ℤ₂) = 0` for `1 ≤ q ≤ 7`. -/
def Step23PsiE8LowVanish : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (u₂ : UniversalCosetOpK2 S α σ ι d₂),
      let E₈ := HomotopyFiber (u₂.univ 8 (by omega)).kMap
        ((u₂.univ 8 (by omega)).kMap (emBasepoint 8))
      ∀ q : ℕ, 1 ≤ q → q ≤ 7 → Subsingleton (SingCohomology E₈ q)

/-- Child (`M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_DEG10`): for any lift
`g₈ : |Sing(ℂP^∞)| → E₈` of `q*(y^4)`, the induced map `g₈*` vanishes on `H^{10}(E₈; ℤ₂)`. -/
def Step23PsiE8Deg10Pullback : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (u₂ : UniversalCosetOpK2 S α σ ι d₂)
      (CP : ComplexProjectiveSpaceData), ComplexProjectiveSpaceAxioms S CP →
      let E₈ := HomotopyFiber (u₂.univ 8 (by omega)).kMap
        ((u₂.univ 8 (by omega)).kMap (emBasepoint 8))
      ∀ (g₈ : C(GeomReal (singSimpSet CP.space), E₈)),
        cohomologyMap ((homotopyFiberProj _ _).comp g₈) 8 (ι.ι 8) =
          cohomologyMap (geomRealCounit CP.space) 8 (cupPowEven CP.y 4) →
        ∀ w : SingCohomology E₈ 10, cohomologyMap g₈ 10 w = 0

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqV2Split
