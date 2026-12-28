import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.CobarPart2
import HopfInvariantOne.Impl.ExtCobar.Part2SpanningReduce
import HopfInvariantOne.Impl.ExtCobar.Part2SpanningXi1
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Spanning of `H²(A)` by the cup products `h_j h_i` (Adams 1960, Theorem 2.5.1(2))

Assembly layer: every `2`-cocycle of the cobar complex `F(A*)` is cohomologous to a
`2`-cocycle in the `ξ₁`-subalgebra (`Part2SpanningReduce.reduce_to_xi1`), and the
classes of pure `ξ₁` cocycles are spanned by the products `h_j h_i`
(`Part2SpanningXi1.xi1_spanning`).
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part2Spanning

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.CobarPart2

theorem spanning_all :
    Submodule.span (ZMod 2)
      (Set.range (fun q : ℕ × ℕ => cobarCup 1 1 (hClass q.2) (hClass q.1))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  have hsurj : Function.Surjective (toCobarClass 2) := by
    simpa using Submodule.mkQ_surjective (LinearMap.range (cobarDiffToKer 1))
  obtain ⟨z, rfl⟩ := hsurj x
  obtain ⟨w, hw⟩ := Part2SpanningReduce.reduce_to_xi1 z.1 z.2
  set y : CobarTerm 2 := z.1 - cobarDiff 1 w with hy_def
  have hy_coc : cobarDiff 2 y = 0 := by
    have hc : cobarDiff 2 (cobarDiff 1 w) = 0 := by
      have h := LinearMap.congr_fun (cobarDiff_comp_cobarDiff 1) w
      simpa using h
    have hz0 : cobarDiff 2 z.1 = 0 := z.2
    rw [hy_def, map_sub, hc, hz0, sub_zero]
  have hz_eq : toCobarClass 2 z =
      toCobarClass 2 (⟨y, hy_coc⟩ : LinearMap.ker (cobarDiff 2)) := by
    change Submodule.Quotient.mk z =
      Submodule.Quotient.mk (⟨y, hy_coc⟩ : LinearMap.ker (cobarDiff 2))
    rw [Submodule.Quotient.eq]
    refine ⟨w, ?_⟩
    apply Subtype.ext
    show cobarDiff 1 w = z.1 - y
    simp [y]
  rw [hz_eq]
  exact Part2SpanningXi1.xi1_spanning y hw hy_coc

end HopfInvariantOne.Impl.ExtCobar.Part2Spanning
