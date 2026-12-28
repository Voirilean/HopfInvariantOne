import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Impl.ExtCobar.PartComm
import HopfInvariantOne.Impl.ExtCobar.Part2Nonvanishing
import HopfInvariantOne.Impl.ExtCobar.Part2LinInd
import HopfInvariantOne.Impl.ExtCobar.Part2Spanning
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Adams (1960), Theorem 2.5.1(2): Structure of `H²(A)`

This file is the reduction (assembly) layer for card `M2D`. It proves

`theorem_2_5_1_part2` : in `H²(A) = CobarCohomology 2`,
* `h_{i+1} h_i = 0` for all `i` (already proved in the specification as `cobarCup_h_succ_h`);
* the products `h_j h_i` with `i ≤ j`, `j ≠ i + 1` are linearly independent over `ℤ₂`;
* those products span `H²(A)`.

The proof uses three flat child cards:
* `M2D1` (`Part2Nonvanishing`): nonvanishing of every basis product `h_j h_i`;
* `M2D2` (`Part2LinInd`): nonvanishing implies linear independence;
* `M2D3` (`Part2Spanning`): all products `h_j h_i` (over `ℕ × ℕ`) span `H²(A)`.

Spanning by the restricted family is deduced from `M2D3` using commutativity
`h_j h_i = h_i h_j` (`PartComm.cobarCup_h_comm`, Adams 1960, §2.2, formalized by card `M2C`)
and the relation `h_{i+1} h_i = 0`.
-/

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Impl.ExtCobar.PartComm

namespace HopfInvariantOne.Impl.ExtCobar.Part2

/-- If the cup products `h_j h_i` over all ordered pairs span `H²(A)`, then the subfamily
indexed by `{(i, j) | i ≤ j, j ≠ i + 1}` spans `H²(A)`.

Indeed, for a pair `(i, j)`:
* if `i ≤ j` and `j = i + 1`, the product is `h_{i+1} h_i = 0`;
* if `i ≤ j` and `j ≠ i + 1`, the product is one of the restricted generators;
* if `j < i`, commutativity `h_j h_i = h_i h_j` reduces to the previous two cases. -/
theorem spanning_of_all_products
    (h : Submodule.span (ZMod 2)
      (Set.range (fun q : ℕ × ℕ => cobarCup 1 1 (hClass q.2) (hClass q.1))) = ⊤) :
    Submodule.span (ZMod 2)
      (Set.range (fun p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 } =>
        cobarCup 1 1 (hClass p.1.2) (hClass p.1.1))) = ⊤ := by
  rw [eq_top_iff, ← h]
  apply Submodule.span_le.mpr
  rintro _ ⟨q, rfl⟩
  change cobarCup 1 1 (hClass q.2) (hClass q.1) ∈
    Submodule.span (ZMod 2)
      (Set.range (fun p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 } =>
        cobarCup 1 1 (hClass p.1.2) (hClass p.1.1)))
  by_cases hle : q.1 ≤ q.2
  · by_cases hne : q.2 = q.1 + 1
    · rw [hne, cobarCup_h_succ_h q.1]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨q, ⟨hle, hne⟩⟩, rfl⟩
  · have hlt : q.2 < q.1 := Nat.lt_of_not_ge hle
    rw [← cobarCup_h_comm q.2 q.1]
    by_cases hne : q.1 = q.2 + 1
    · rw [hne, cobarCup_h_succ_h q.2]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨(q.2, q.1), ⟨le_of_lt hlt, hne⟩⟩, rfl⟩

/-- Adams (1960), Theorem 2.5.1(2), p. 45: in `H²(A)` one has `h_{i+1} h_i = 0`, and
`H²(A)` has as a `ℤ₂`-basis the products `h_j h_i` with `j ≥ i ≥ 0` and `j ≠ i + 1`. -/
theorem theorem_2_5_1_part2 :
    (∀ i : ℕ, cobarCup 1 1 (hClass (i + 1)) (hClass i) = 0) ∧
    LinearIndependent (ZMod 2)
      (fun p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 } =>
        cobarCup 1 1 (hClass p.1.2) (hClass p.1.1)) ∧
    Submodule.span (ZMod 2)
      (Set.range (fun p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 } =>
        cobarCup 1 1 (hClass p.1.2) (hClass p.1.1))) = ⊤ :=
  ⟨cobarCup_h_succ_h,
    HopfInvariantOne.Impl.ExtCobar.Part2LinInd.linearIndependent_of_nonvanishing
      HopfInvariantOne.Impl.ExtCobar.Part2Nonvanishing.nonvanishing,
    spanning_of_all_products
      HopfInvariantOne.Impl.ExtCobar.Part2Spanning.spanning_all⟩

end HopfInvariantOne.Impl.ExtCobar.Part2
