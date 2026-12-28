import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Specs.SingularCohomology

/-!
# Auxiliary Definitions for the Hopf Construction Reduction (Adams 1960, §1.1, p. 21)

This file introduces the join/suspension models used to state the *Hopf construction*
of a continuous multiplication `μ : S^{n-1} × S^{n-1} → S^{n-1}` (G. W. Whitehead [36];
Adams 1960, p. 21), together with the cohomological predicates appearing in the
statement of the Hopf construction reduction `HopfConstructionBundle`.

* `Join X Y`: the join of two topological spaces;
* `Suspension X`: the unreduced suspension of a topological space;
* `hopfConstructionJoin μ : Join X X → Suspension X`, `[x, y, t] ↦ [μ(x, y), t]`;
* `IsHopfConstruction n μ f`: `f : S^{2n-1} → S^n` is the Hopf construction of `μ`
  with respect to homeomorphisms `S^{2n-1} ≅ S^{n-1} * S^{n-1}` and `Σ S^{n-1} ≅ S^n`;
* `RestrictsToBottomCell n f u`: `u ∈ H^n(M_f; ℤ₂)` restricts nontrivially to the
  bottom cell `S^n ⊂ M_f`.
-/

namespace HopfInvariantOne.Specs.HopfConstructionAux

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology

/-! ### The join `X * Y` -/

/-- Gluing relation of the join `X * Y = (X × Y × [0,1]) / ~`, where
`(x, y, 0) ~ (x', y, 0)` for all `x, x'` (the `X`-direction is collapsed at `t = 0`)
and `(x, y, 1) ~ (x, y', 1)` for all `y, y'` (the `Y`-direction is collapsed at `t = 1`). -/
inductive JoinRel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    X × Y × unitInterval → X × Y × unitInterval → Prop
  | zero (x x' : X) (y : Y) : JoinRel (x, y, 0) (x', y, 0)
  | one (x : X) (y y' : Y) : JoinRel (x, y, 1) (x, y', 1)

/-- The join `X * Y` of two topological spaces. -/
def Join (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Type _ :=
  Quot (JoinRel (X := X) (Y := Y))

instance instTopologicalSpaceJoin (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalSpace (Join X Y) :=
  inferInstanceAs (TopologicalSpace (Quot (JoinRel (X := X) (Y := Y))))

/-! ### The suspension `Σ X` -/

/-- Gluing relation of the unreduced suspension
`Σ X = (X × [0,1]) / (X × {0}, X × {1})`. -/
inductive SuspRel {X : Type*} [TopologicalSpace X] :
    X × unitInterval → X × unitInterval → Prop
  | zero (x x' : X) : SuspRel (x, 0) (x', 0)
  | one (x x' : X) : SuspRel (x, 1) (x', 1)

/-- The unreduced suspension `Σ X` of a topological space `X`. -/
def Suspension (X : Type*) [TopologicalSpace X] : Type _ :=
  Quot (SuspRel (X := X))

instance instTopologicalSpaceSuspension (X : Type*) [TopologicalSpace X] :
    TopologicalSpace (Suspension X) :=
  inferInstanceAs (TopologicalSpace (Quot (SuspRel (X := X))))

/-! ### The Hopf construction on the join -/

/-- The Hopf construction `X * X → Σ X` of a continuous product with unit `μ`,
sending `[x, y, t]` to `[μ(x, y), t]` (G. W. Whitehead [36]; Adams 1960, p. 21). -/
noncomputable def hopfConstructionJoin {X : Type*} [TopologicalSpace X]
    (μ : ContinuousProductWithUnit X) : C(Join X X, Suspension X) where
  toFun := Quot.lift
    (fun p : X × X × unitInterval => Quot.mk (SuspRel (X := X)) (μ.mul (p.1, p.2.1), p.2.2))
    (by
      intro a b h
      cases h with
      | zero x x' y => exact Quot.sound (SuspRel.zero (μ.mul (x, y)) (μ.mul (x', y)))
      | one x y y' => exact Quot.sound (SuspRel.one (μ.mul (x, y)) (μ.mul (x, y'))))
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    refine continuous_quot_mk.comp ?_
    fun_prop

/-! ### The Hopf construction between standard spheres -/

/-- `f : S^{2n-1} → S^n` is a Hopf construction of the multiplication `μ` on `S^{n-1}`
if, under homeomorphisms `S^{2n-1} ≅ S^{n-1} * S^{n-1}` and `Σ S^{n-1} ≅ S^n`,
it is the join model `hopfConstructionJoin μ`. -/
def IsHopfConstruction (n : ℕ) (μ : ContinuousProductWithUnit (Sphere (n - 1)))
    (f : C(Sphere (2 * n - 1), Sphere n)) : Prop :=
  ∃ (e₁ : Sphere (2 * n - 1) ≃ₜ Join (Sphere (n - 1)) (Sphere (n - 1)))
    (e₂ : Suspension (Sphere (n - 1)) ≃ₜ Sphere n),
    f = (e₂ : C(Suspension (Sphere (n - 1)), Sphere n)).comp
      ((hopfConstructionJoin μ).comp (e₁ : C(Sphere (2 * n - 1), Join (Sphere (n - 1)) (Sphere (n - 1)))))

/-- `u ∈ H^n(M_f; ℤ₂)` restricts nontrivially to the bottom cell
`S^n = Sphere n ↪ MappingCone f`. -/
def RestrictsToBottomCell (n : ℕ) (f : C(Sphere (2 * n - 1), Sphere n))
    (u : SingCohomology (MappingCone f) n) : Prop :=
  cohomologyMap (mappingConeInr f) n u ≠ 0

end HopfInvariantOne.Specs.HopfConstructionAux
