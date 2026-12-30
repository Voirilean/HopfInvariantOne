import HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_PSI_L431_STABLE_SERRE_EMSPAN`

Decomposes `Lemma431StableSerreEMSpan` (Serre 1953, Theorem 2 in stable degree 24 on `K(ℤ₂, 14)`:
`H^{24}(K(ℤ₂, 14); ℤ₂) = A_{10} · ι_{14}`) into two flat, independent proof obligations:
1. `Lemma431EMActionInj`: faithfulness of the left `A_{10}`-action on `ι_{14} ∈ H^{14}(K(ℤ₂, 14); ℤ₂)`,
   i.e., `c · ι_{14} = 0 → c = 0` for `c ∈ steenrodDegreePiece 10`.
2. `Lemma431EM10DimBound`: Serre (1953) base-degree dimension bound
   `dim_{ℤ₂} H^{20}(K(ℤ₂, 10); ℤ₂) ≤ dim_{ℤ₂} A_{10}`, expressed as the existence of an injective
   `ℤ₂`-linear map `SingCohomology (emSpace 10) 20 →ₗ[ZMod 2] ↥(steenrodDegreePiece 10)`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreEMSpanSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_PSI_L431_STABLE_SERRE_EMSPAN_ACTINJ`):
Faithfulness of the left `A_{10}`-action on `ι_{14} ∈ H^{14}(K(ℤ₂, 14); ℤ₂)`. -/
def Lemma431EMActionInj : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α →
    ∀ (ι : EMFundClasses) (c : ↥(steenrodDegreePiece 10)),
      α.act 10 c 14 (ι.ι 14) = 0 → c = 0

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_PSI_L431_STABLE_SERRE_EMSPAN_DIM`):
Serre (1953) base-degree dimension bound `dim_{ℤ₂} H^{20}(K(ℤ₂, 10); ℤ₂) ≤ dim_{ℤ₂} A_{10}`. -/
def Lemma431EM10DimBound : Prop :=
  ∃ f : SingCohomology (emSpace 10) 20 →ₗ[ZMod 2] ↥(steenrodDegreePiece 10),
    Function.Injective f

end HopfInvariantOne.Specs.SecOpsCosetBaseK3PsiLemma431StableSerreEMSpanSplit
