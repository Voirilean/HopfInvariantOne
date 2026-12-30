import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_KUNNETH_SPAN`

Decomposes `Step23PsiKunnethSpan` into two flat, independent proof obligations:
1. `KunnethSpanOfFiniteCohom`: general mod-2 Künneth cross-product spanning on `X × Y`
   in degree `n` whenever `H^p(X; ℤ₂)` is finite for all `p ≤ n`.
2. `Step23E8FiniteCohom`: finiteness of `H^p(E₈; ℤ₂)` for all `p ≤ 20`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanSplit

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

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_KUNNETH_SPAN_EZ`): general mod-2
Künneth cross-product spanning on `X × Y` in degree `n` whenever `H^p(X; ℤ₂)` is finite
for all `p ≤ n`. -/
def KunnethSpanOfFiniteCohom : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ),
    (∀ p ≤ n, Finite (SingCohomology X p)) →
    crossProdSpan X Y n = ⊤

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_STEP23_PSI_SQ_KUNNETH_SPAN_FIN`): finiteness of
`H^p(E₈; ℤ₂)` for all `p ≤ 20`. -/
def Step23E8FiniteCohom : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2) (u₂ : UniversalCosetOpK2 S α σ ι d₂),
      let E₈ := HomotopyFiber (u₂.univ 8 (by omega)).kMap
        ((u₂.univ 8 (by omega)).kMap (emBasepoint 8))
      ∀ p : ℕ, p ≤ 20 → Finite (SingCohomology E₈ p)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23PsiSqKunnethSpanSplit
