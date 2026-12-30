import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_KUNNETH`

Decomposes `Step23PsiKunneth` into two flat, parallel proof obligations:
1. `Step23PsiKunnethSpan`: Künneth cross-product spanning on `E₈ × E₈` in degrees `≤ 20`.
2. `Step23PsiCrossProdAsym`: asymmetry `u × v ≠ v × u` in `H^{20}(X × X; ℤ₂)` for nonzero
   `u ∈ H^{12}(X; ℤ₂)` and `v ∈ H^8(X; ℤ₂)`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqSplit

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_KUNNETH_SPAN`): Künneth cross-product
spanning on `E₈ × E₈` in degrees `≤ 20`. -/
def Step23PsiKunnethSpan : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (u₂ : UniversalCosetOpK2 S α σ ι d₂),
      let E₈ := HomotopyFiber (u₂.univ 8 (by omega)).kMap
        ((u₂.univ 8 (by omega)).kMap (emBasepoint 8))
      ∀ n : ℕ, n ≤ 20 → crossProdSpan E₈ E₈ n = ⊤

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_KUNNETH_ASYM`): cross-product asymmetry
`u × v ≠ v × u` in `H^{20}(X × X; ℤ₂)` for nonzero `u ∈ H^{12}(X; ℤ₂)` and `v ∈ H^8(X; ℤ₂)`. -/
def Step23PsiCrossProdAsym : Prop :=
  ∀ {X : Type} [TopologicalSpace X]
    (u : SingCohomology X 12) (v : SingCohomology X 8),
    u ≠ 0 → v ≠ 0 →
    crossProd 12 8 u v ≠ cohomologyCast (by omega : 8 + 12 = 12 + 8) (crossProd 8 12 v u)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSplit
