import HopfInvariantOne.Specs.SecOpsCalcV3FamOpSquaring

/-!
# Split contracts for `M10M_SYS_VAL_FAMOP_EXIST_SQFAM`

Factors `AdamsSquaringFamilyStatement` into three independent obligations:
1. `SteenrodActionUnique`: uniqueness of the graded left `SteenrodAlgebra` action `α`
   for a fixed `S : SteenrodSquareOperations`.
2. `SteenrodSqSuspUnique`: uniqueness of `(S, σ)` under `SteenrodSquaresAxioms` and
   `SuspensionPropsV3` (Steenrod–Epstein uniqueness + natural mod 2 suspension uniqueness).
3. `CanonicalAdamsSquaringFamilyExists`: existence of a single concrete model `(S, α, σ)`
   carrying `AdamsSquaringFamily S α σ` (Adams 1960, §§3.3–3.6, 3.9, 4.4–4.5).
-/

namespace HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqFamSplit

open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SecondaryOpsV3
open HopfInvariantOne.Specs.SecOpsCalcV3FamOpSquaring

/-- For any family `S` of Steenrod squares, any two compatible graded left actions of the
mod 2 Steenrod algebra on singular cohomology are equal. -/
def SteenrodActionUnique : Prop :=
  ∀ (S : SteenrodSquareOperations) (α₁ α₂ : SteenrodAction S),
    SteenrodActionProps S α₁ → SteenrodActionProps S α₂ → α₁ = α₂

/-- Uniqueness of `(S, σ)` under `SteenrodSquaresAxioms` and `SuspensionPropsV3`. -/
def SteenrodSqSuspUnique : Prop :=
  ∀ (S₁ S₂ : SteenrodSquareOperations)
    (σ₁ : SuspensionStructure S₁) (σ₂ : SuspensionStructure S₂),
    SteenrodSquaresAxioms S₁ → SteenrodSquaresAxioms S₂ →
    SuspensionPropsV3 S₁ σ₁ → SuspensionPropsV3 S₂ σ₂ →
    ∃ hS : S₁ = S₂, HEq σ₁ σ₂

/-- Existence of a single concrete triple `(S, α, σ)` satisfying the axioms and carrying
an `AdamsSquaringFamily` (Adams 1960, §§3.3–3.6, 3.9, 4.4–4.5). -/
def CanonicalAdamsSquaringFamilyExists : Prop :=
  ∃ (S : SteenrodSquareOperations) (α : SteenrodAction S) (σ : SuspensionStructure S),
    SteenrodSquaresAxioms S ∧ SteenrodActionProps S α ∧ SuspensionPropsV3 S σ ∧
    Nonempty (AdamsSquaringFamily S α σ)

end HopfInvariantOne.Specs.SecOpsCalcV3FamOpSqFamSplit
