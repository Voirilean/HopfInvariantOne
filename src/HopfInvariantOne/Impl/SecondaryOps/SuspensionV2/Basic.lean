import HopfInvariantOne.Specs.SecondaryOpsV2
import HopfInvariantOne.Impl.SteenrodSquares.Adem.Reduction
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.Basic
import HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab.Basic

open HopfInvariantOne.Specs.SecondaryOpsV2
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Impl.SteenrodSquares.Adem

namespace HopfInvariantOne.Impl.SecondaryOps.SuspensionV2

/-- Build the suspension structure from bijectivity of `suspCohomMap`. -/
noncomputable def suspensionStructure (S : SteenrodSquareOperations)
    (hbij : ∀ {X : Type} [TopologicalSpace X] (n : ℕ), 1 ≤ n →
      Function.Bijective (suspCohomMap (X := X) n)) : SuspensionStructure S where
  susp := fun {X} _ n hn => LinearEquiv.ofBijective (suspCohomMap (X := X) n) (hbij n hn)

/-- Adams 1960, §3.4–3.5 (`M10K`): existence of suspension isomorphisms commuting
with all Steenrod squares, assembled from the geometric child `M10K_A` and the
stability child `M10K_B`. -/
theorem suspensionStatement : SuspensionStatement := by
  intro S hS
  have hbij : ∀ {X : Type} [TopologicalSpace X] (n : ℕ), 1 ≤ n →
      Function.Bijective (suspCohomMap (X := X) n) :=
    HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Eq.suspCohomMap_bijective
  refine ⟨suspensionStructure S hbij, ?_⟩
  constructor
  intro X _ k n hn x
  exact HopfInvariantOne.Impl.SecondaryOps.SuspensionV2Stab.suspCohomMap_sq S hS k n hn x

end HopfInvariantOne.Impl.SecondaryOps.SuspensionV2
