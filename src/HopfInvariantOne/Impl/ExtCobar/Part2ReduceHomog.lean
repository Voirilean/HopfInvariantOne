import HopfInvariantOne.Specs.CobarReduceLead
import HopfInvariantOne.Specs.CobarPart2
import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Impl.ExtCobar.SubCobarExhaustion
import HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogXi1
import HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogDescent

/-!
# Homogeneous 2-cocycles reduce to pure `ξ₁`-pairs (Adams 1960, Theorem 2.5.1(2))

Reduction of `CobarHomogReduce` from:
* exhaustion `F²(A*) = ⋃_n F²(A_n*)` (completed card `M2E5A`);
* identification `F²(A_1*) ⊆ pureXi1Pair` (child `M2D3ABA`);
* one-step descent of cocycles `F²(A_{n+1}*) ↝ F²(A_n*)` (child `M2D3ABB`).

The filtration by the Milnor subalgebras `A_n* = ℤ₂[ξ₁, …, ξ_n]` is the dual of
Adams's inductive computation of `H²(Q_n)` in §2.5.
-/

namespace HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomog

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.CobarPart2
open HopfInvariantOne.Specs.CobarReduceLead
open HopfInvariantOne.Specs.SubCobarAdams

private lemma cobarDiff_sub_coboundary {z : CobarTerm 2} {w : CobarTerm 1}
    (hz : cobarDiff 2 z = 0) :
    cobarDiff 2 (z - cobarDiff 1 w) = 0 := by
  have hcomp : cobarDiff 2 (cobarDiff 1 w) = 0 :=
    LinearMap.congr_fun (cobarDiff_comp_cobarDiff 1) w
  rw [map_sub, hz, hcomp, sub_self]

private lemma reduce_in_subCobar2 :
    ∀ n : ℕ, 1 ≤ n →
      ∀ z : CobarTerm 2, z ∈ subCobar2 n → cobarDiff 2 z = 0 →
        ∃ w : CobarTerm 1, z - cobarDiff 1 w ∈ subCobar2 1 := by
  intro n
  induction n with
  | zero =>
      intro hn
      exact (Nat.not_succ_le_zero 0 hn).elim
  | succ n ih =>
      intro _hn z hz hδ
      by_cases h0 : n = 0
      · subst h0
        refine ⟨0, ?_⟩
        simpa using hz
      · have hn' : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
        obtain ⟨w, hw⟩ :=
          HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogDescent.descend_subCobar2
            n hn' z hz hδ
        have hδ' : cobarDiff 2 (z - cobarDiff 1 w) = 0 :=
          cobarDiff_sub_coboundary hδ
        obtain ⟨w', hw'⟩ := ih hn' (z - cobarDiff 1 w) hw hδ'
        refine ⟨w + w', ?_⟩
        have hrew :
            z - cobarDiff 1 (w + w') =
              (z - cobarDiff 1 w) - cobarDiff 1 w' := by
          rw [map_add, sub_add_eq_sub_sub]
        rwa [hrew]

/-- Every homogeneous 2-cocycle is cohomologous to a pure `ξ₁`-pair.
The homogeneity hypothesis is recorded for the parent contract; the argument
applies to an arbitrary 2-cocycle. -/
theorem homog_reduce : CobarHomogReduce where
  reduce := by
    intro _t z _hz hδ
    obtain ⟨n, hn, hmem⟩ :=
      HopfInvariantOne.Impl.ExtCobar.SubCobarExhaustion.theorem_exhaustion z
    obtain ⟨w, hw⟩ := reduce_in_subCobar2 n hn z hmem hδ
    exact ⟨w,
      HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomogXi1.subCobar2_one_le_pureXi1Pair
        (z - cobarDiff 1 w) hw⟩

end HopfInvariantOne.Impl.ExtCobar.Part2ReduceHomog
