import HopfInvariantOne.Specs.SteenrodAlgebra
import HopfInvariantOne.Specs.SteenrodMilnorFacts
import HopfInvariantOne.Impl.SteenrodMilnor.Grading
import Mathlib.Algebra.DirectSum.Decomposition

open HopfInvariantOne.Specs.SteenrodAlgebra
open HopfInvariantOne.Specs.SteenrodMilnorFacts

/-- Card `M1A` (Adams 1960, §2.4, p. 42): the mod 2 Steenrod algebra `A` is a connected
graded algebra — `A = ⊕_n A_n` and `A_m · A_n ⊆ A_{m+n}`. -/
theorem verify_m1a_steenrod_grading : SteenrodGrading :=
  HopfInvariantOne.Impl.SteenrodMilnor.Grading.steenrodGrading
