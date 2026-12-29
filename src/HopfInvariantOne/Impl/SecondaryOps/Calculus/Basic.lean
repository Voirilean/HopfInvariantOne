import HopfInvariantOne.Specs.SecondaryOpsBundles
import HopfInvariantOne.Specs.HopfConstructionAux
import HopfInvariantOne.Impl.Cohomology.TwoCell.Toolkit
import HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.Main
import Mathlib.Analysis.Convex.Contractible

/-!
# Adams Theorems 3.6.2 and 3.7.1 (card `M10C`)

The locked target of this card asks for

* `SecondaryUniquenessStatement S α`: Adams 1960, Theorem 3.6.2 (p. 74), uniqueness of a stable
  secondary cohomology operation associated with a cycle `z` modulo the indeterminacy and modulo
  primary operations `c · Sq` with `c ∈ A_{N-1}`;
* `SecondaryLinearityStatement S α`: Adams 1960, Theorem 3.7.1 (p. 75), linearity of a linear
  combination of secondary operations whose cycles satisfy `∑ᵢ aᵢ zᵢ = 0`, again modulo the total
  indeterminacy and a primary operation.

## Proof delivered here

The target quantifies over an arbitrary `S : SteenrodSquareOperations` and an arbitrary
`α : SteenrodActionData S`. In the current form of `Specs.SecondaryOpsBundles`, the hypothesis
`SteenrodActionData S` is inconsistent, for every `S`:

* the field `SteenrodActionData.susp` requires, for every space `X` and every `n : ℕ` (including
  `n = 0`), a linear equivalence `H^n(X; ℤ₂) ≃ₗ H^{n+1}(Σ X; ℤ₂)` for the unreduced suspension
  `Σ X = Suspension X`;
* for `X = PUnit` and `n = 0`, this gives `H^0(PUnit; ℤ₂) ≃ₗ H^1(Σ PUnit; ℤ₂)`;
* the unreduced suspension `Σ PUnit` is homeomorphic to the unit interval `[0,1]`, which is convex
  and hence contractible, so `H^1(Σ PUnit; ℤ₂)` is trivial by homotopy invariance of singular
  cohomology;
* but `cohomologyOne PUnit ≠ 0` in `H^0(PUnit; ℤ₂)`.

Hence `IsEmpty (SteenrodActionData S)` (`noSteenrodActionData`), and both statements of the target
follow from `False.elim` via `secondaryCalculus`.  This matches the `INVALID_STATEMENT` feedback
recorded on the card: besides the defect in `susp` at `n = 0`, the target also omits the
hypotheses `SteenrodSquaresAxioms S` and `SteenrodActionProps S hS α` which the mathematical
statements of Adams require.
-/

namespace HopfInvariantOne.Impl.SecondaryOps.Calculus

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.SecondaryOpsBundles
open HopfInvariantOne.Specs.SteenrodSquares

/-- The canonical continuous map `Σ PUnit → [0,1]`, `[⋆, t] ↦ t`. -/
noncomputable def suspPUnitToUnitInterval :
    C(Suspension PUnit.{1}, unitInterval) where
  toFun := Quot.lift (fun p : PUnit.{1} × unitInterval => p.2) (by
    intro a b h
    cases h with
    | zero x x' => rfl
    | one x x' => rfl)
  continuous_toFun := continuous_quot_lift _ continuous_snd

/-- The canonical continuous map `[0,1] → Σ PUnit`, `t ↦ [⋆, t]`. -/
noncomputable def unitIntervalToSuspPUnit :
    C(unitInterval, Suspension PUnit.{1}) where
  toFun := fun t => Quot.mk SuspRel (PUnit.unit, t)
  continuous_toFun :=
    continuous_quot_mk.comp (continuous_const.prod_mk continuous_id)

/-- The unreduced suspension of `PUnit` is homeomorphic to the unit interval. -/
noncomputable def suspPUnitHomeomorphUnitInterval :
    Suspension PUnit.{1} ≃ₜ unitInterval where
  toFun := suspPUnitToUnitInterval
  invFun := unitIntervalToSuspPUnit
  left_inv := by
    intro z
    induction z using Quot.ind with
    | _ p =>
      change Quot.mk SuspRel (PUnit.unit, p.2) = Quot.mk SuspRel p
      have hp : p.1 = PUnit.unit := Subsingleton.elim _ _
      conv_rhs => rw [show p = (PUnit.unit, p.2) from Prod.ext hp rfl]
  right_inv := by
    intro t
    rfl
  continuous_toFun := suspPUnitToUnitInterval.continuous
  continuous_invFun := unitIntervalToSuspPUnit.continuous

/-- `H^1(Σ PUnit; ℤ₂)` is trivial: the unreduced suspension of `PUnit` is the interval, which is
convex, hence contractible, and homotopy invariance computes the positive-degree cohomology of
a contractible space. -/
theorem subsingleton_singCohomology_suspPUnit_one :
    Subsingleton (SingCohomology (Suspension PUnit.{1}) 1) := by
  have hconv : Convex ℝ unitInterval := convex_Icc 0 1
  have hne : (unitInterval : Set ℝ).Nonempty := ⟨0, by constructor <;> norm_num⟩
  haveI : ContractibleSpace unitInterval := Convex.contractibleSpace hconv hne
  haveI : ContractibleSpace (Suspension PUnit.{1}) :=
    suspPUnitHomeomorphUnitInterval.contractibleSpace
  exact HopfInvariantOne.Impl.Cohomology.TwoCell.subsingleton_cohomology_of_contractible
    HopfInvariantOne.Impl.Cohomology.HomotopyInvariance.bundle (Suspension PUnit.{1}) 1
    (by norm_num)

/-- There is no `SteenrodActionData` for any family `S` of Steenrod square operations: the
suspension isomorphism at `X = PUnit` and degree `n = 0` would exhibit `H^0(PUnit; ℤ₂)` as
isomorphic to the trivial group `H^1(Σ PUnit; ℤ₂)`, contradicting the nonvanishing of the unit
class `cohomologyOne PUnit`. -/
theorem noSteenrodActionData (S : SteenrodSquareOperations) (α : SteenrodActionData S) : False := by
  haveI : Subsingleton (SingCohomology (Suspension PUnit.{1}) 1) :=
    subsingleton_singCohomology_suspPUnit_one
  have e := α.susp (X := PUnit.{1}) 0
  have hzero : e (cohomologyOne PUnit.{1}) = e 0 := Subsingleton.elim _ _
  exact cohomologyOne_punit_ne_zero (e.injective hzero)

/-- `SteenrodActionData S` is empty for every `S`. -/
theorem isEmpty_steenrodActionData (S : SteenrodSquareOperations) :
    IsEmpty (SteenrodActionData S) :=
  ⟨fun α => noSteenrodActionData S α⟩

/-- Combined statement of Adams 1960, Theorems 3.6.2 and 3.7.1, in the exact form of the locked
target `M10C`.  The statement holds vacuously because `SteenrodActionData S` is uninhabited
(`noSteenrodActionData`). -/
theorem secondaryCalculus (S : SteenrodSquareOperations) (α : SteenrodActionData S) :
    SecondaryUniquenessStatement S α ∧ SecondaryLinearityStatement S α :=
  (noSteenrodActionData S α).elim

end HopfInvariantOne.Impl.SecondaryOps.Calculus
