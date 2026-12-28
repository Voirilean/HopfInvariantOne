import HopfInvariantOne.Specs.ProjectiveSpaces

/-!
# Split interfaces for Milestone M6 (`ℂP^∞` and `ℝP^∞`)

Separates the topological cohomology-ring constructions (`ComplexProjectiveRingAxioms`
and `RealProjectiveRingAxioms`) from the purely algebraic derivation of Steenrod square
formulas (`SteenrodFormulasStatement`) via the Cartan formula.
-/

namespace HopfInvariantOne.Specs.ProjectiveSpacesSplit

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.ProjectiveSpaces

/-- Cohomology-ring portion of `ComplexProjectiveSpaceAxioms`, independent of `S`. -/
structure ComplexProjectiveRingAxioms (CP : ComplexProjectiveSpaceData) : Prop where
  even_finrank : ∀ k : ℕ, Module.finrank (ZMod 2) (SingCohomology CP.space (2 * k)) = 1
  odd_subsingleton : ∀ k : ℕ, Subsingleton (SingCohomology CP.space (2 * k + 1))
  pow_ne_zero : ∀ t : ℕ, cupPowEven CP.y t ≠ 0

/-- Cohomology-ring portion of `RealProjectiveSpaceAxioms`, independent of `S`. -/
structure RealProjectiveRingAxioms (RP : RealProjectiveSpaceData) : Prop where
  finrank : ∀ k : ℕ, Module.finrank (ZMod 2) (SingCohomology RP.space k) = 1
  pow_ne_zero : ∀ t : ℕ, cupPowOdd RP.x t ≠ 0

/-- Algebraic derivation of the Steenrod square formulas on `ℂP^∞` and `ℝP^∞` from
`SteenrodSquaresAxioms` and the cohomology-ring axioms. -/
def SteenrodFormulasStatement : Prop :=
  ∀ S : SteenrodSquareOperations, SteenrodSquaresAxioms S →
    (∀ CP : ComplexProjectiveSpaceData,
      ComplexProjectiveRingAxioms CP → ComplexProjectiveSpaceAxioms S CP) ∧
    (∀ RP : RealProjectiveSpaceData,
      RealProjectiveRingAxioms RP → RealProjectiveSpaceAxioms S RP)

end HopfInvariantOne.Specs.ProjectiveSpacesSplit
