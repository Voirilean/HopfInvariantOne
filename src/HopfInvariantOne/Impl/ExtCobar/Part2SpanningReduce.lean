import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.CobarPart2
import HopfInvariantOne.Specs.CobarReduceLead
import HopfInvariantOne.Impl.ExtCobar.Part2ReduceGrade
import HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomog

/-!
# Reduction of `2`-cocycles to pure `ξ₁`-pairs

Assembly of the grade decomposition and the homogeneous normal-form reduction.
This is the reduction step for Adams (1960), Theorem 2.5.1(2), p. 45.
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part2SpanningReduce

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.CobarPart2
open HopfInvariantOne.Specs.CobarReduceLead
open HopfInvariantOne.Impl.ExtCobar.Part2ReduceGrade
open HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomog

/-- Every cobar `2`-cocycle is cohomologous to a pure `ξ₁`-pair cochain. -/
theorem reduce_to_xi1 :
    ∀ z : CobarTerm 2, cobarDiff 2 z = 0 →
      ∃ w : CobarTerm 1, z - cobarDiff 1 w ∈ pureXi1Pair := by
  intro z hz
  classical
  obtain ⟨s, f, hzsum, hfhom, hfcoc⟩ := grade_decomp.decomp z
  have hcoc : ∀ t ∈ s, cobarDiff 2 (f t) = 0 := hfcoc hz
  have hex : ∀ t ∈ s, ∃ w : CobarTerm 1, f t - cobarDiff 1 w ∈ pureXi1Pair := by
    intro t ht
    exact homog_reduce.reduce t (f t) (hfhom t ht) (hcoc t ht)
  let w : ℕ → CobarTerm 1 := fun t =>
    if ht : t ∈ s then Classical.choose (hex t ht) else 0
  refine ⟨∑ t ∈ s, w t, ?_⟩
  have hsum :
      z - cobarDiff 1 (∑ t ∈ s, w t) = ∑ t ∈ s, (f t - cobarDiff 1 (w t)) := by
    rw [hzsum, grade_decomp.diff_sum, Finset.sum_sub_distrib]
  rw [hsum]
  refine Submodule.sum_mem _ ?_
  intro t ht
  have hw : w t = Classical.choose (hex t ht) := by
    simp [w, ht]
  rw [hw]
  exact Classical.choose_spec (hex t ht)

end HopfInvariantOne.Impl.ExtCobar.Part2SpanningReduce
