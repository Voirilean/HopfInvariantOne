import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqFamSplit

/-!
# Split contracts for `M10M_SQFAM_SQ_SUSP_UNIQUE`

Factors `SteenrodSqSuspUnique` into two independent obligations:
1. `SuspensionUnique`: pointwise uniqueness of the natural mod 2 suspension isomorphism `σ`
   under `SuspensionPropsV3`.
2. `SteenrodSquaresUnique`: Steenrod–Epstein uniqueness of mod 2 Steenrod squares `S`
   under `SteenrodSquaresAxioms`.
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqSuspSplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3

/-- Pointwise uniqueness of natural mod 2 suspension isomorphisms satisfying
`SuspensionPropsV3`. -/
def SuspensionUnique : Prop :=
  ∀ (S₁ S₂ : SteenrodSquareOperations)
    (σ₁ : SuspensionStructure S₁) (σ₂ : SuspensionStructure S₂),
    SteenrodSquaresAxioms S₁ → SteenrodSquaresAxioms S₂ →
    SuspensionPropsV3 S₁ σ₁ → SuspensionPropsV3 S₂ σ₂ →
    ∀ {X : Type} [TopologicalSpace X] {n : ℕ} (hn : 1 ≤ n) (x : SingCohomology X n),
      σ₁.susp n hn x = σ₂.susp n hn x

/-- Steenrod–Epstein uniqueness of mod 2 Steenrod squares under `SteenrodSquaresAxioms`. -/
def SteenrodSquaresUnique : Prop :=
  ∀ (S₁ S₂ : SteenrodSquareOperations),
    SteenrodSquaresAxioms S₁ → SteenrodSquaresAxioms S₂ →
    S₁ = S₂

end HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqSuspSplit
