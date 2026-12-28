import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SteenrodSquares
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Mod 2 cohomology and Steenrod squares of `ℂP^∞` and `ℝP^∞`

Specification of the cohomology rings `H^*(ℂP^∞; ℤ₂) ≅ ℤ₂[y]` and
`H^*(ℝP^∞; ℤ₂) ≅ ℤ₂[x]` together with the Steenrod square formulas
(Adams 1960, §4.5, p. 97; `ℂP^∞ = K(ℤ₂, 2)` and `ℝP^∞ = K(ℤ₂, 1)`).
-/

namespace HopfInvariantOne.Specs.ProjectiveSpaces

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares

/-- `y^t ∈ H^{2t}(X; ℤ₂)` for `y ∈ H^2(X; ℤ₂)`, defined by iterated cup product. -/
noncomputable def cupPowEven {X : Type} [TopologicalSpace X] (y : SingCohomology X 2) :
    ∀ t : ℕ, SingCohomology X (2 * t)
  | 0 => cohomologyCast (by omega : 0 = 2 * 0) (cohomologyOne X)
  | t + 1 => cohomologyCast (by omega : 2 + 2 * t = 2 * (t + 1))
      (cupProduct 2 (2 * t) y (cupPowEven y t))

/-- `x^t ∈ H^t(X; ℤ₂)` for `x ∈ H^1(X; ℤ₂)`, defined by iterated cup product. -/
noncomputable def cupPowOdd {X : Type} [TopologicalSpace X] (x : SingCohomology X 1) :
    ∀ t : ℕ, SingCohomology X t
  | 0 => cohomologyCast (by omega : 0 = 0) (cohomologyOne X)
  | t + 1 => cohomologyCast (by omega : 1 + t = t + 1)
      (cupProduct 1 t x (cupPowOdd x t))

/-- Data of an infinite complex projective space `ℂP^∞` together with a class
`y ∈ H^2(ℂP^∞; ℤ₂)`. -/
structure ComplexProjectiveSpaceData where
  space : Type
  [top : TopologicalSpace space]
  y : SingCohomology space 2

attribute [instance] ComplexProjectiveSpaceData.top

/-- Axioms for `H^*(ℂP^∞; ℤ₂) = ℤ₂[y]` (`|y| = 2`) and for the Steenrod squares on
`H^*(ℂP^∞; ℤ₂)` (Adams 1960, §4.5, p. 97):
`Sq^{2k+1}(y^t) = 0` and `Sq^{2k}(y^t) = C(t, k) y^{t+k}` (mod 2). -/
structure ComplexProjectiveSpaceAxioms (S : SteenrodSquareOperations)
    (CP : ComplexProjectiveSpaceData) : Prop where
  /-- `H^{2k}(ℂP^∞; ℤ₂) ≅ ℤ₂` for all `k`. -/
  even_finrank : ∀ k : ℕ, Module.finrank (ZMod 2) (SingCohomology CP.space (2 * k)) = 1
  /-- `H^{2k+1}(ℂP^∞; ℤ₂) = 0` for all `k`. -/
  odd_subsingleton : ∀ k : ℕ, Subsingleton (SingCohomology CP.space (2 * k + 1))
  /-- `y^t ≠ 0` for all `t` (the powers of `y` generate the cohomology ring). -/
  pow_ne_zero : ∀ t : ℕ, cupPowEven CP.y t ≠ 0
  /-- `Sq^{2k}(y^t) = C(t, k) · y^{t+k}`. -/
  sq_even : ∀ t k : ℕ,
    S.sq (2 * k) (2 * t) (cupPowEven CP.y t) =
      cohomologyCast (by omega : 2 * (t + k) = 2 * t + 2 * k)
        (((Nat.choose t k : ℕ) : ZMod 2) • cupPowEven CP.y (t + k))
  /-- `Sq^{2k+1}(y^t) = 0`. -/
  sq_odd : ∀ t k : ℕ,
    S.sq (2 * k + 1) (2 * t) (cupPowEven CP.y t) = 0

/-- Data of an infinite real projective space `ℝP^∞` together with a class
`x ∈ H^1(ℝP^∞; ℤ₂)`. -/
structure RealProjectiveSpaceData where
  space : Type
  [top : TopologicalSpace space]
  x : SingCohomology space 1

attribute [instance] RealProjectiveSpaceData.top

/-- Axioms for `H^*(ℝP^∞; ℤ₂) = ℤ₂[x]` (`|x| = 1`) and for the Steenrod squares on
`H^*(ℝP^∞; ℤ₂)`: `Sq^k(x^t) = C(t, k) x^{t+k}` (mod 2). -/
structure RealProjectiveSpaceAxioms (S : SteenrodSquareOperations)
    (RP : RealProjectiveSpaceData) : Prop where
  /-- `H^k(ℝP^∞; ℤ₂) ≅ ℤ₂` for all `k`. -/
  finrank : ∀ k : ℕ, Module.finrank (ZMod 2) (SingCohomology RP.space k) = 1
  /-- `x^t ≠ 0` for all `t` (the powers of `x` generate the cohomology ring). -/
  pow_ne_zero : ∀ t : ℕ, cupPowOdd RP.x t ≠ 0
  /-- `Sq^k(x^t) = C(t, k) · x^{t+k}`. -/
  sq : ∀ t k : ℕ,
    S.sq k t (cupPowOdd RP.x t) =
      ((Nat.choose t k : ℕ) : ZMod 2) • cupPowOdd RP.x (t + k)

/-- The full Wave-2 projective-space statement: for any family `S` of Steenrod squares
satisfying the Steenrod axioms, there exist models of `ℂP^∞` and `ℝP^∞` with the
stated mod 2 cohomology rings and Steenrod square formulas. -/
def ProjectiveSpacesStatement : Prop :=
  ∀ S : SteenrodSquareOperations, SteenrodSquaresAxioms S →
    (∃ CP : ComplexProjectiveSpaceData, ComplexProjectiveSpaceAxioms S CP) ∧
    (∃ RP : RealProjectiveSpaceData, RealProjectiveSpaceAxioms S RP)

/-! ### Positive and negative witnesses -/

/-- `cupProduct` vanishes on the zero class in the first variable. -/
theorem cupProduct_zero_left {X : Type} [TopologicalSpace X] (p q : ℕ)
    (z : SingCohomology X q) :
    cupProduct p q (0 : SingCohomology X p) z = 0 := by
  have h : cupProduct p q (0 : SingCohomology X p) = 0 :=
    (cupProduct p q).map_zero
  rw [h]
  rfl

/-- Negative witness: if `y = 0` then `y^1 = 0`, so the nonvanishing axiom
`pow_ne_zero` of `ComplexProjectiveSpaceData` is not vacuous; the zero class does not
satisfy the axioms. -/
theorem cupPowEven_zero_one {X : Type} [TopologicalSpace X] :
    cupPowEven (0 : SingCohomology X 2) 1 = 0 := by
  simp only [cupPowEven, cupProduct_zero_left]
  exact (cohomologyCast _).map_zero

/-- Positive witness: `ComplexProjectiveSpaceData` is nonempty (with `y = 0` and
`space = PUnit`). -/
theorem complexProjectiveSpaceData_nonempty : Nonempty ComplexProjectiveSpaceData :=
  ⟨{ space := PUnit, top := inferInstance, y := 0 }⟩

/-- Positive witness: `RealProjectiveSpaceData` is nonempty (with `x = 0` and
`space = PUnit`). -/
theorem realProjectiveSpaceData_nonempty : Nonempty RealProjectiveSpaceData :=
  ⟨{ space := PUnit, top := inferInstance, x := 0 }⟩

end HopfInvariantOne.Specs.ProjectiveSpaces
