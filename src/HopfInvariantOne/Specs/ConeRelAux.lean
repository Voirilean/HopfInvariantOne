import HopfInvariantOne.Specs.BottomClassAux
import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Specs.SingularCohomology

/-!
# Auxiliary contracts for the relative excision isomorphism `H^*(M_f, S^n) ≃ H^*(D^{2n}, S^{2n-1})`

Shared definitions for the flat split of card `M3H2C` (Hatcher, *Algebraic Topology*,
Prop. 2.22; Eilenberg–Steenrod [15]; Adams 1960, §1.1, p. 21).
-/

namespace HopfInvariantOne.Specs.ConeRelAux

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.BottomClassAux

/-- Points of the disk `D^{2n}` at distance at least `1/2` from the centre: the closed collar
of the boundary sphere `S^{2n-1} = diskBoundary n`. -/
def diskCollar (n : ℕ) : Set (ClosedBall (coneDiskDim n)) :=
  {x | (1 / 2 : ℝ) ≤ ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖}

/-- Points of the disk `D^{2n}` at distance greater than `3/4` from the centre; excising this
open set from the pair `(D^{2n}, diskCollar n)` leaves the pair `(diskExcised n, diskExcisedSub n)`. -/
def diskOpen (n : ℕ) : Set (ClosedBall (coneDiskDim n)) :=
  {x | (3 / 4 : ℝ) < ‖(x : EuclideanSpace ℝ (Fin (coneDiskDim n)))‖}

/-- The closed collar of the bottom cell inside the mapping cone `M_f`: the image of
`diskCollar n` under the characteristic map, together with the bottom cell `S^n` itself. -/
def coneCollar (n : ℕ) (f : C(Sphere (2 * n - 1), Sphere n)) : Set (MappingCone f) :=
  (mappingConeInl f) '' (diskCollar n) ∪ bottomSet n f

/-- The excisable open subset of `M_f`: the image of `diskOpen n` under the characteristic map,
together with the bottom cell. Its closure is contained in the interior of `coneCollar n f`. -/
def coneOpen (n : ℕ) (f : C(Sphere (2 * n - 1), Sphere n)) : Set (MappingCone f) :=
  (mappingConeInl f) '' (diskOpen n) ∪ bottomSet n f

/-- The subspace `A ∖ U` of `X ∖ U`, exactly as it appears as the second component of the
excised pair in `HopfInvariantOne.Specs.CohomologyBundles.ExcisionBundle`. -/
def excisedSub {X : Type} [TopologicalSpace X] (U A : Set X) : Set ↥(Uᶜ : Set X) :=
  {x : ↥(Uᶜ : Set X) | (x : X) ∈ A}

/-- The excised disk `{x : D^{2n} | ‖x‖ ≤ 3/4}`. -/
abbrev diskExcised (n : ℕ) : Type := ↥((diskOpen n)ᶜ : Set (ClosedBall (coneDiskDim n)))

/-- The excised disk collar `{x : D^{2n} | 1/2 ≤ ‖x‖ ≤ 3/4}`. -/
abbrev diskExcisedSub (n : ℕ) : Set (diskExcised n) := excisedSub (diskOpen n) (diskCollar n)

/-- The excised cone `M_f ∖ coneOpen n f`. -/
abbrev coneExcised (n : ℕ) (f : C(Sphere (2 * n - 1), Sphere n)) : Type :=
  ↥((coneOpen n f)ᶜ : Set (MappingCone f))

/-- The excised cone collar `coneCollar n f ∖ coneOpen n f`. -/
abbrev coneExcisedSub (n : ℕ) (f : C(Sphere (2 * n - 1), Sphere n)) : Set (coneExcised n f) :=
  excisedSub (coneOpen n f) (coneCollar n f)

/-- Canonical inclusion of a subspace into a larger subspace. -/
def subIncl {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B) : C(↥A, ↥B) where
  toFun x := ⟨x.1, hAB x.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- `A` is a strong deformation retract of `B` inside `X` (Hatcher, *Algebraic Topology*,
p. 2 and Prop. 0.16; the case used here is the collar retraction of Hatcher's proof of
Prop. 2.22): there is a continuous retraction `r : B → A` with `r ∘ i = id_A`, together with
a homotopy `i ∘ r ≃ id_B`. -/
def IsDeformRetract {X : Type} [TopologicalSpace X] (A B : Set X) : Prop :=
  ∃ (hAB : A ⊆ B) (r : C(↥B, ↥A)),
    (∀ x : ↥A, r (subIncl hAB x) = x) ∧
    Nonempty (ContinuousMap.Homotopy ((subIncl hAB).comp r) (ContinuousMap.id ↥B))

/-- The inclusion `A ↪ B` of subspaces of `X` induces a bijection on mod 2 singular cohomology
in every degree (as happens when `A` is a deformation retract of `B`). -/
def CohoInclBijective {X : Type} [TopologicalSpace X] (A B : Set X) : Prop :=
  ∃ hAB : A ⊆ B, ∀ k : ℕ,
    Function.Bijective (cohomologyMap (subIncl hAB : C(↥A, ↥B)) k)

/-! ### Functoriality of `cohomologyMap` and the deformation-retract criterion -/

/-- The identity continuous map acts as the identity on cohomology. -/
theorem cohomologyMap_id {X : Type} [TopologicalSpace X] (k : ℕ) :
    cohomologyMap (ContinuousMap.id X) k = LinearMap.id := by
  cases k with
  | zero =>
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      ext σ
      rfl
  | succ k =>
      apply LinearMap.ext
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ φ => rfl

/-- `cohomologyMap` is contravariantly functorial. -/
theorem cohomologyMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (k : ℕ) :
    cohomologyMap (g.comp f) k = (cohomologyMap f k).comp (cohomologyMap g k) := by
  cases k with
  | zero =>
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      ext σ
      rfl
  | succ k =>
      apply LinearMap.ext
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ φ => rfl

/-- A strong deformation retract induces bijections on mod 2 singular cohomology
(homotopy invariance, Eilenberg–Steenrod property 1). -/
theorem CohoInclBijective.of_deformRetract {X : Type} [TopologicalSpace X] {A B : Set X}
    (hDR : IsDeformRetract A B)
    (hHI : HopfInvariantOne.Specs.CohomologyBundles.HomotopyInvarianceBundle) :
    CohoInclBijective A B := by
  obtain ⟨hAB, r, hri, ⟨hH⟩⟩ := hDR
  refine ⟨hAB, fun k => ?_⟩
  have hcomp1 : r.comp (subIncl hAB) = ContinuousMap.id ↥A := by
    ext x
    exact congrArg (fun y : ↥A => (y : X)) (hri x)
  have hEq1 : cohomologyMap (r.comp (subIncl hAB)) k = LinearMap.id := by
    rw [hcomp1, cohomologyMap_id]
  have hEq2 : cohomologyMap ((subIncl hAB).comp r) k = LinearMap.id := by
    rw [hHI.homotopy_invariance hH k, cohomologyMap_id]
  have key : ∀ y : SingCohomology ↥B k,
      cohomologyMap r k (cohomologyMap (subIncl hAB) k y) = y := by
    intro y
    have h := LinearMap.congr_fun hEq2 y
    rw [cohomologyMap_comp] at h
    simpa using h
  have key' : ∀ y : SingCohomology ↥A k,
      cohomologyMap (subIncl hAB) k (cohomologyMap r k y) = y := by
    intro y
    have h := LinearMap.congr_fun hEq1 y
    rw [cohomologyMap_comp] at h
    simpa using h
  constructor
  · intro y₁ y₂ hy
    have h1 : cohomologyMap r k (cohomologyMap (subIncl hAB) k y₁) =
        cohomologyMap r k (cohomologyMap (subIncl hAB) k y₂) := by rw [hy]
    rw [key y₁, key y₂] at h1
    exact h1
  · intro y
    exact ⟨cohomologyMap r k y, key' y⟩

end HopfInvariantOne.Specs.ConeRelAux
