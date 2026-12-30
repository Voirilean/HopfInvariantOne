import HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiSplit

/-!
# Split contracts for `M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN`

Decomposes `StableEMSpan` (`H^{m+q}(K(ℤ₂, m); ℤ₂) = A_q · ι_m` for `1 ≤ q`, `q + 2 ≤ m`)
into two independent obligations:
1. `StableEMActInjective` (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN_INDEP`):
   injectivity of `a ↦ α.act q a m (ι.ι m)` on `A_q` in the stable range.
2. `StableEMThresholdDimBound` (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN_DIM`):
   dimension upper bound at the Serre threshold `m = q + 1`, stated as an injective
   `ℤ₂`-linear map `H^{2q+1}(K(ℤ₂, q+1); ℤ₂) →ₗ[ℤ₂] A_q`.
-/

namespace HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanSplit

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqUniqueEMSplit
open HopfInvariantOne.Specs.SecOpsCosetModelSplit

/-- Child 1 (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN_INDEP`): in the stable range
`1 ≤ q`, `q + 2 ≤ m`, the Steenrod action `a ↦ α.act q a m (ι.ι m)` on `A_q` is injective. -/
def StableEMActInjective : Prop :=
  ∀ (S : SteenrodSquareOperations) (α : SteenrodAction S),
    SteenrodSquaresAxioms S → SteenrodActionProps S α →
    ∀ (ι : EMFundClasses) (q m : ℕ), 1 ≤ q → q + 2 ≤ m →
      Function.Injective (fun a : ↥(steenrodDegreePiece q) => α.act q a m (ι.ι m))

/-- Child 2 (`M10M_SQFAM_COSET_EXIST_TOWER_STABLE_PHI_EMSPAN_DIM`): Serre threshold
dimension bound `dim H^{2q+1}(K(ℤ₂, q+1); ℤ₂) ≤ dim A_q` for `1 ≤ q`. -/
def StableEMThresholdDimBound : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    ∃ f : SingCohomology (emSpace (q + 1)) (2 * q + 1) →ₗ[ZMod 2] ↥(steenrodDegreePiece q),
      Function.Injective f

end HopfInvariantOne.Specs.SecOpsCosetExistTowerStablePhiEMSpanSplit
