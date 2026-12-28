import HopfInvariantOne.Specs.UnitalSliceAux
import HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.BottomCollapse.Main

/-!
# Relative lift of the nonzero cup square in degree `2n` (`M3H3C3`)

For `n ≥ 2`, any attaching map `f : S^{2n-1} → S^n`, and any class
`u ∈ H^n(M_f; ℤ₂)` with `u ⌣ u ≠ 0`, the bottom-cell collapse isomorphism
`relToAbsMap : H^{n+n}(M_f, S^n; ℤ₂) → H^{n+n}(M_f; ℤ₂)` proved in `M3H3A`
lifts `u ⌣ u` to a nonzero relative class `v ∈ H^{n+n}(M_f, S^n; ℤ₂)`.
-/

namespace HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.Lift

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.HopfCupSquareAux
open HopfInvariantOne.Specs.CohomologyBundles
open HopfInvariantOne.Specs.UnitalSliceAux

/-- Lifting a nonzero cup square `u ⌣ u ∈ H^{n+n}(M_f; ℤ₂)` to a nonzero relative class
`v ∈ H^{n+n}(M_f, S^n; ℤ₂)` via the bottom-cell collapse isomorphism of `M3H3A`. -/
theorem relativeLift : RelativeLiftBundle where
  lift hHI hLES hEXC hSPH hCELL n hn f u hcup := by
    have hbij :=
      HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.BottomCollapse.bundle.bijective_relToAbs
        hHI hLES hEXC hSPH hCELL n hn f
    obtain ⟨v, hv⟩ := hbij.surjective (cupProduct n n u u)
    refine ⟨v, hv, ?_⟩
    intro hv0
    apply hcup
    rw [← hv, hv0, map_zero]

end HopfInvariantOne.Impl.Cohomology.HopfConstruction.CupSquare.UnitalSlice.Lift
