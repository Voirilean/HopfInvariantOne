import HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE_EMSPAN`

Decomposes `Step23StableSerreEMSpan` (Serre 1953, Theorem 2 in stable degree 40 on `K(ℤ₂, 24)`:
`H^{40}(K(ℤ₂, 24); ℤ₂) = A_{16} · ι_{24}`) into two flat, independent proof obligations:
1. `Step23EMActionInj`: faithfulness of the left `A_{16}`-action on `ι_{24} ∈ H^{24}(K(ℤ₂, 24); ℤ₂)`,
   i.e., `c · ι_{24} = 0 → c = 0` for `c ∈ steenrodDegreePiece 16`.
2. `Step23EM16DimBound`: Serre (1953) base-degree dimension bound
   `dim_{ℤ₂} H^{32}(K(ℤ₂, 16); ℤ₂) ≤ dim_{ℤ₂} A_{16}`, expressed as the existence of an injective
   `ℤ₂`-linear map `SingCohomology (emSpace 16) 32 →ₗ[ZMod 2] ↥(steenrodDegreePiece 16)`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreEMSpanSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-- Child 1 (`M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE_EMSPAN_ACTINJ`):
Faithfulness of the left `A_{16}`-action on `ι_{24} ∈ H^{24}(K(ℤ₂, 24); ℤ₂)`. -/
def Step23EMActionInj : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α →
    ∀ (ι : EMFundClasses) (c : ↥(steenrodDegreePiece 16)),
      α.act 16 c 24 (ι.ι 24) = 0 → c = 0

/-- Child 2 (`M10M_SQFAM_COSET_BASE_K3_STEP23_STABLE_SERRE_EMSPAN_DIM`):
Serre (1953) base-degree dimension bound `dim_{ℤ₂} H^{32}(K(ℤ₂, 16); ℤ₂) ≤ dim_{ℤ₂} A_{16}`. -/
def Step23EM16DimBound : Prop :=
  ∃ f : SingCohomology (emSpace 16) 32 →ₗ[ZMod 2] ↥(steenrodDegreePiece 16),
    Function.Injective f

end HopfInvariantOne.Specs.SecOpsCosetBaseK3Step23StableSerreEMSpanSplit
