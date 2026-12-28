import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.HopfConstructionAux
import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Specs.SingularCohomology
import Mathlib.Topology.Homeomorph

/-!
# Auxiliary contracts for the cup square of a Hopf construction

Shared definitions and `Prop`-bundles used to split card `M3H3`
(*cup square of the Hopf construction*, Adams 1960, §1.1 p. 21, citing
Whitehead [36], Steenrod [31] and Hopf [17]).

The mathematical route is the relative-diagonal computation of the Hopf
invariant of a Hopf construction:

* H. Miller, *Vector Fields on Spheres, etc.*, pp. 5–6 (join model and
  Hopf construction `h(μ)[x, t, y] = [μ(x, y), t]`);
* course notes, Lecture 15, Lemma 15.6 (relative diagonal; Hopf invariant
  `± ab`);
* Z. Kirsche, *Topological K-theory*, Claim 2.6 (two-sided unit ⇒ Hopf
  invariant `± 1`).
-/

namespace HopfInvariantOne.Specs.HopfCupSquareAux

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.CohomologyBundles

/-- The image of the bottom cell `S^n ↪ MappingCone f`. -/
def bottomCell {n : ℕ} (f : C(Sphere (2 * n - 1), Sphere n)) : Set (MappingCone f) :=
  Set.range (mappingConeInr f)

/-- Boundary of the product of disks `∂(D^n × D^n) = D^n × S^{n-1} ∪ S^{n-1} × D^n`. -/
def diskProductBoundary (n : ℕ) : Set (ClosedBall n × ClosedBall n) :=
  { p | p.1.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∨
        p.2.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 }

/-- Step 1 (Haynes notes, Lecture 15, Lemma 15.6, item 2).
For `n ≥ 2` and any `f : S^{2n-1} → S^n`, collapsing the bottom cell induces a
bijection `H^{n+n}(M_f, S^n; ℤ₂) ≃ H^{n+n}(M_f; ℤ₂)`. -/
structure BottomCollapseBundle : Prop where
  bijective_relToAbs :
    ∀ (_hHI : HomotopyInvarianceBundle) (_hLES : PairExactnessBundle)
      (_hEXC : ExcisionBundle) (_hSPH : SphereCohomologyBundle)
      (_hCELL : TwoCellCohomologyBundle)
      (n : ℕ), 2 ≤ n →
      ∀ f : C(Sphere (2 * n - 1), Sphere n),
        Function.Bijective (relToAbsMap (MappingCone f) (bottomCell f) (n + n))

/-- A continuous map of pairs that is a homeomorphism on the complementary
subspaces. Used to record that the characteristic map of a Hopf construction
is a relative homeomorphism `(D^n × D^n, ∂) → (M_f, S^n)`. -/
structure RelativeHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (Φ : C(X, Y)) : Prop where
  mapsTo : Set.MapsTo Φ A B
  mapsTo_compl : Set.MapsTo Φ Aᶜ Bᶜ
  inv_continuous :
    ∃ Ψ : C({ y : Y // y ∉ B }, { x : X // x ∉ A }),
      (∀ x : { x : X // x ∉ A }, Ψ ⟨Φ x.1, mapsTo_compl x.2⟩ = x) ∧
      (∀ y : { y : Y // y ∉ B }, Φ (Ψ y).1 = y.1)

/-- Step 2 (Miller, *Vector Fields on Spheres*, pp. 5–6; Haynes Lecture 15).
A Hopf construction of a multiplication on `S^{n-1}` extends to a relative
homeomorphism from the disk product `(D^n × D^n, ∂(D^n × D^n))` onto
`(MappingCone f, S^n)`. -/
structure HopfDiskModelBundle : Prop where
  exists_characteristic :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (μ : ContinuousProductWithUnit (Sphere (n - 1)))
        (f : C(Sphere (2 * n - 1), Sphere n)),
        IsHopfConstruction n μ f →
          ∃ Φ : C(ClosedBall n × ClosedBall n, MappingCone f),
            RelativeHomeomorph (diskProductBoundary n) (bottomCell f) Φ

/-- Step 3 (Haynes Lemma 15.6; Kirsche Claim 2.6).
Because `μ` has a two-sided unit, the two axial slices of the characteristic
map of the Hopf construction are identity maps. Consequently, if `u` restricts
nontrivially to the bottom cell, the cup square `u ⌣ u` is the image of a
nonzero relative class in `H^{n+n}(M_f, S^n; ℤ₂)`. -/
structure UnitalSliceBundle : Prop where
  relative_cup_ne_zero :
    ∀ (_hHI : HomotopyInvarianceBundle) (_hLES : PairExactnessBundle)
      (_hEXC : ExcisionBundle) (_hSPH : SphereCohomologyBundle)
      (_hCELL : TwoCellCohomologyBundle) (_hDISK : HopfDiskModelBundle)
      (n : ℕ), 2 ≤ n →
      ∀ (μ : ContinuousProductWithUnit (Sphere (n - 1)))
        (f : C(Sphere (2 * n - 1), Sphere n)),
        IsHopfConstruction n μ f →
          ∀ (u : SingCohomology (MappingCone f) n),
            RestrictsToBottomCell n f u →
              ∃ v : RelSingCohomology (MappingCone f) (bottomCell f) (n + n),
                relToAbsMap (MappingCone f) (bottomCell f) (n + n) v =
                  cupProduct n n u u ∧ v ≠ 0

end HopfInvariantOne.Specs.HopfCupSquareAux
