import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Specs.HopfConstructionAux
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.Map.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.Main

/-!
# Hopf Construction Reduction (`M3H`)

Assembly of the classical reduction of J. F. Adams, *On the non-existence of elements
of Hopf invariant one*, Annals of Mathematics 72 (1960), §1.1, p. 21 (attributed there
to G. W. Whitehead [36] and N. E. Steenrod [31]):

if `n ≥ 2` and `S^{n-1}` is an `H`-space, then the Hopf construction of a continuous
product with unit on `S^{n-1}` produces a map `f : S^{2n-1} → S^n` and a class
`u ∈ H^n(MappingCone f; ℤ₂)` with `u ⌣ u ≠ 0` (i.e. `f` has Hopf invariant one).

The proof is the flat assembly of three independent child cards:
* `HopfConstruction.Map` — the Hopf construction map `f` (join model);
* `HopfConstruction.BottomClass` — existence of `u` restricting to the bottom cell;
* `HopfConstruction.CupSquare` — the cup square computation `u ⌣ u ≠ 0`.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.HopfConstructionAux

/-- The Hopf construction reduction: if `S^{n-1}` (`n ≥ 2`) is an `H`-space, then some
`f : S^{2n-1} → S^n` has Hopf invariant one, given the Eilenberg–Steenrod bundles and
the two-cell cohomology bundle. -/
theorem bundle
    (hHI : HomotopyInvarianceBundle)
    (hLES : PairExactnessBundle)
    (hEXC : ExcisionBundle)
    (hCUPS : CupStructBundle)
    (hCUPC : CupCommBundle)
    (hSPH : SphereCohomologyBundle)
    (hCELL : TwoCellCohomologyBundle) :
    HopfConstructionBundle := by
  refine ⟨fun n hn hH => ?_⟩
  obtain ⟨μ⟩ := hH
  obtain ⟨f, hf⟩ :=
    HopfInvariantOne.Impl.Cohomology.HopfConstruction.Map.exists_hopfConstruction n hn μ
  obtain ⟨u, hu⟩ :=
    HopfInvariantOne.Impl.Cohomology.HopfConstruction.BottomClass.exists_bottomClass
      hHI hLES hEXC hSPH hCELL n hn f
  exact ⟨f, u,
    HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.cupSquare_ne_zero
      hHI hLES hEXC hCUPS hCUPC hSPH hCELL n hn μ f hf u hu⟩

end HopfInvariantOne.Impl.Cohomology.HopfConstruction
