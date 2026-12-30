import HopfInvariantOne.Specs.SecOpsCosetBaseK3Split

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_EXIST`

Separates `UniversalCosetPsiExists` into:
1. `StdCycleK2Exists`: pure Steenrod-algebra existence of a `k = 2` standard minimal cycle `d₂`.
2. `UniversalCosetOpK2OfCycle`: topological construction of `UniversalCosetOpK2 S α σ ι d₂`
   for any `k = 2` standard minimal cycle `d₂`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiExistSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamAux
open HopfInvariantOne.Specs.SecOpsCosetModelSplit
open HopfInvariantOne.Specs.SecOpsCosetBaseK3Split

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_CYCLE`): pure Steenrod-algebra existence of a `k = 2`
standard minimal cycle `d₂ : StdCycle S α 2`. -/
def StdCycleK2Exists : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α →
    Nonempty (StdCycle S α 2)

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_OP`): existence of a universal two-stage Postnikov
coset secondary operation for any `k = 2` standard minimal cycle `d₂`. -/
def UniversalCosetOpK2OfCycle : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α → SuspensionPropsV3 S σ →
    ∀ (ι : EMFundClasses) (d₂ : StdCycle S α 2),
      Nonempty (UniversalCosetOpK2 S α σ ι d₂)

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiExistSplit
