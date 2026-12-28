import HopfInvariantOne.Specs.HopfCupSquareAux
import HopfInvariantOne.Specs.UnitalSliceAux
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.SliceModel.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.CupSquare.Main
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.Lift.Main

/-!
# Unital slices: cup square of the bottom class is the image of a nonzero relative class

Reduction of card `M3H3C` from the three flat direct children:

* `SliceModel` (`M3H3C1`): existence of a slice-compatible disk model of the Hopf
  construction (Kirsche, Claim 2.6; Haynes, Lecture 15, Lemma 15.6).
* `CupSquare` (`M3H3C2`): the relative diagonal / axial slice computation shows that
  `u ⌣ u ≠ 0` in `H^{2n}(M_f; ℤ₂)`.
* `Lift` (`M3H3C3`): the bottom-cell collapse isomorphism of `M3H3A` lifts the nonzero
  absolute class `u ⌣ u` to a nonzero relative class in `H^{2n}(M_f, S^n; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfConstructionAux
open HopfInvariantOne.Specs.HopfCupSquareAux
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.UnitalSliceAux

/-- Main deliverable for `M3H3C`: assuming the disk model contract `hDISK`, the cup
square of a class `u` restricting nontrivially to the bottom cell is the image of a
nonzero relative class in `H^{n+n}(M_f, S^n; ℤ₂)`. -/
theorem bundle (hDISK : HopfDiskModelBundle) : UnitalSliceBundle where
  relative_cup_ne_zero hHI hLES hEXC hSPH hCELL _hDISK n hn μ f hf u hu := by
    obtain ⟨model⟩ := SliceModel.sliceModel.slice_model n hn μ f hf
    have hcup : cupProduct n n u u ≠ 0 :=
      CupSquare.cupNonzero.cup_nonzero n hn μ f hf model u hu
    exact Lift.relativeLift.lift hHI hLES hEXC hSPH hCELL n hn f u hcup

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice
