import HopfInvariantOne.Specs.HopfCupSquareAux
import HopfInvariantOne.Specs.CohomologyBundles

/-!
# Auxiliary contracts for card `M3H3C` (unital slices and the cup square)

The final deliverable `UnitalSliceBundle` of `HopfCupSquareAux` is factored through
three independent statements:

* `SliceModelBundle` (topology): the characteristic map of the Hopf construction
  identifies the two axial disks `D^n × {e}` and `{e} × D^n` of the disk product
  with the two hemispheres of the bottom cell `S^n` (Kirsche, Claim 2.6;
  Haynes, Lecture 15, Lemma 15.6).
* `CupSquareFromSlicesBundle` (cohomology): if the characteristic map has the
  unital slice behaviour above, then the cup square of any class restricting
  nontrivially to the bottom cell is nonzero in `H^{2n}(M_f; ℤ₂)`
  (Haynes, Lecture 15, Lemma 15.6, items 1–4).
* `RelativeLiftBundle` (linear algebra): a nonzero class in `H^{2n}(M_f; ℤ₂)`
  lifts to a nonzero relative class in `H^{2n}(M_f, S^n; ℤ₂)` because the
  bottom-cell collapse is an isomorphism in degree `2n` (`M3H3A`).
-/

namespace HopfInvariantOne.Specs.UnitalSliceAux

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.HopfCupSquareAux
open HopfInvariantOne.Specs.CohomologyBundles

/-- The unit `e ∈ S^{n-1}` of `μ`, viewed as a boundary point of the closed disk `D^n`. -/
noncomputable def unitPoint {n : ℕ} (hn : 2 ≤ n)
    (μ : ContinuousProductWithUnit (Sphere (n - 1))) : ClosedBall n :=
  (congrArg ClosedBall (by omega : (n - 1) + 1 = n)) ▸ (sphereToClosedBall (n - 1) μ.one)

/-- The axial disk `D^n × {e} ⊆ D^n × D^n` (inside the boundary of the product). -/
noncomputable def axialSliceFirst (n : ℕ) (hn : 2 ≤ n)
    (μ : ContinuousProductWithUnit (Sphere (n - 1))) :
    Set (ClosedBall n × ClosedBall n) :=
  {p | p.2 = unitPoint hn μ}

/-- The axial disk `{e} × D^n ⊆ D^n × D^n` (inside the boundary of the product). -/
noncomputable def axialSliceSecond (n : ℕ) (hn : 2 ≤ n)
    (μ : ContinuousProductWithUnit (Sphere (n - 1))) :
    Set (ClosedBall n × ClosedBall n) :=
  {p | p.1 = unitPoint hn μ}

/-- The lower closed cone `{[x, t] | t ≤ 1/2}` of the unreduced suspension. -/
def suspLower (n : ℕ) : Set (Suspension (Sphere (n - 1))) :=
  {z | ∃ (x : Sphere (n - 1)) (t : unitInterval),
      (t : ℝ) ≤ 1 / 2 ∧ z = Quot.mk (SuspRel (X := Sphere (n - 1))) (x, t)}

/-- The upper closed cone `{[x, t] | t ≥ 1/2}` of the unreduced suspension. -/
def suspUpper (n : ℕ) : Set (Suspension (Sphere (n - 1))) :=
  {z | ∃ (x : Sphere (n - 1)) (t : unitInterval),
      1 / 2 ≤ (t : ℝ) ∧ z = Quot.mk (SuspRel (X := Sphere (n - 1))) (x, t)}

/-- A slice-compatible disk model of a Hopf construction: a relative homeomorphism
`(D^n × D^n, ∂) → (M_f, S^n)` whose restrictions to the two axial slices
`D^n × {e}`, `{e} × D^n` are homeomorphisms onto the lower and upper suspension
hemispheres of the bottom cell. -/
structure UnitalSliceModel (n : ℕ) (hn : 2 ≤ n)
    (μ : ContinuousProductWithUnit (Sphere (n - 1)))
    (f : C(Sphere (2 * n - 1), Sphere n)) : Type where
  char : C(ClosedBall n × ClosedBall n, MappingCone f)
  relHomeo : RelativeHomeomorph (diskProductBoundary n) (bottomCell f) char
  e₁ : Sphere (2 * n - 1) ≃ₜ Join (Sphere (n - 1)) (Sphere (n - 1))
  e₂ : Suspension (Sphere (n - 1)) ≃ₜ Sphere n
  hf : f = (e₂ : C(Suspension (Sphere (n - 1)), Sphere n)).comp
      ((hopfConstructionJoin μ).comp
        (e₁ : C(Sphere (2 * n - 1), Join (Sphere (n - 1)) (Sphere (n - 1)))))
  sliceFirst_image : char '' axialSliceFirst n hn μ =
      mappingConeInr f '' (e₂ '' suspLower n)
  sliceSecond_image : char '' axialSliceSecond n hn μ =
      mappingConeInr f '' (e₂ '' suspUpper n)
  sliceFirst_inj : Set.InjOn char (axialSliceFirst n hn μ)
  sliceSecond_inj : Set.InjOn char (axialSliceSecond n hn μ)

/-- Bundle (1): existence of a slice-compatible disk model for every Hopf construction
of a two-sided unital multiplication. -/
structure SliceModelBundle : Prop where
  slice_model :
    ∀ (n : ℕ) (hn : 2 ≤ n) (μ : ContinuousProductWithUnit (Sphere (n - 1)))
      (f : C(Sphere (2 * n - 1), Sphere n)),
      IsHopfConstruction n μ f → Nonempty (UnitalSliceModel n hn μ f)

/-- Bundle (2): the relative-diagonal / axial-slice computation detects the cup square.
Given a slice-compatible disk model, the cup square `u ⌣ u` of any class `u` restricting
nontrivially to the bottom cell is nonzero in `H^{2n}(M_f; ℤ₂)`. -/
structure CupSquareFromSlicesBundle : Prop where
  cup_nonzero :
    ∀ (n : ℕ) (hn : 2 ≤ n) (μ : ContinuousProductWithUnit (Sphere (n - 1)))
      (f : C(Sphere (2 * n - 1), Sphere n)),
      IsHopfConstruction n μ f → ∀ (_model : UnitalSliceModel n hn μ f)
      (u : SingCohomology (MappingCone f) n),
      RestrictsToBottomCell n f u → cupProduct n n u u ≠ 0

/-- Bundle (3): lifting a nonzero absolute class in degree `2n` to a nonzero relative
class `H^{2n}(M_f, S^n; ℤ₂)`. -/
structure RelativeLiftBundle : Prop where
  lift :
    ∀ (_hHI : HomotopyInvarianceBundle) (_hLES : PairExactnessBundle)
      (_hEXC : ExcisionBundle) (_hSPH : SphereCohomologyBundle)
      (_hCELL : TwoCellCohomologyBundle)
      (n : ℕ) (_hn : 2 ≤ n) (f : C(Sphere (2 * n - 1), Sphere n))
      (u : SingCohomology (MappingCone f) n),
      cupProduct n n u u ≠ 0 →
        ∃ v : RelSingCohomology (MappingCone f) (bottomCell f) (n + n),
          relToAbsMap (MappingCone f) (bottomCell f) (n + n) v =
            cupProduct n n u u ∧ v ≠ 0

end HopfInvariantOne.Specs.UnitalSliceAux
