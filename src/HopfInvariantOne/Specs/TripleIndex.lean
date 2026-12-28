import HopfInvariantOne.Specs.CobarComplex

/-!
# Index Set and Internal Degree of the Surviving Triple Products in `H^3(A)`

This file packages the index type of the triple products `h_k h_j h_i ∈ H^3(A)`
that survive in Adams (1960), Theorem 2.5.1(3) (p. 45), together with their
internal degree `2^i + 2^j + 2^k`.

These definitions are shared by the flat sub-cards decomposing `M2E`.

For `t = (i, j, k)` with `i ≤ j ≤ k`, the triple is admissible when
* `j ≠ i + 1` (removing `h_k h_{i+1} h_i`, since `h_{i+1} h_i = 0` in `H^2(A)`),
* `k ≠ j + 1` (removing `h_{j+1} h_j h_i`),
* `¬ (j = i ∧ k = i + 2)` (removing `h_{i+2} h_i²`, identified with `h_{i+1}³`),
* `¬ (j = i + 2 ∧ k = i + 2)` (removing `h_{i+2}² h_i`, which is `0`).
-/

namespace HopfInvariantOne.Specs.TripleIndex

open HopfInvariantOne.Specs.CobarComplex

/-- The index set of surviving triple products `h_k h_j h_i ∈ H^3(A)`
(Adams 1960, Theorem 2.5.1(3), p. 45): triples `t = (i, j, k)` with `i ≤ j ≤ k`
after removing the four relation families. -/
def AllowedTriple (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
  t.2.1 ≠ t.1 + 1 ∧ t.2.2 ≠ t.2.1 + 1 ∧
  ¬ (t.2.1 = t.1 ∧ t.2.2 = t.1 + 2) ∧
  ¬ (t.2.1 = t.1 + 2 ∧ t.2.2 = t.1 + 2)

/-- The subtype of indices of surviving triple products. -/
abbrev TripleIdx : Type := { t : ℕ × ℕ × ℕ // AllowedTriple t }

/-- The cohomology class `h_k h_j h_i = [ξ₁^{2^k} | ξ₁^{2^j} | ξ₁^{2^i}] ∈ H^3(A)`
associated to a surviving triple `t = (i, j, k)`. -/
noncomputable def tripleClass (t : TripleIdx) : CobarCohomology 3 :=
  cobarCup 1 2 (hClass t.1.2.2) (cobarCup 1 1 (hClass t.1.2.1) (hClass t.1.1))

/-- The internal degree `2^i + 2^j + 2^k` of `tripleClass t`. -/
def tripleWeight (t : TripleIdx) : ℕ :=
  2 ^ t.1.1 + 2 ^ t.1.2.1 + 2 ^ t.1.2.2

/-! ### Positive and negative witnesses for `AllowedTriple` -/

/-- Positive witness: `(1, 1, 1)` is admissible (`h₁³` survives). -/
theorem allowedTriple_pos_witness : AllowedTriple (1, 1, 1) := by
  unfold AllowedTriple; decide

/-- Negative witness: `(0, 0, 2)` is removed (`h₂ h₀² = h₁³`). -/
theorem allowedTriple_neg_witness : ¬ AllowedTriple (0, 0, 2) := by
  unfold AllowedTriple; decide

/-- Negative witness: `(0, 1, 5)` is removed since `h₁ h₀ = 0`. -/
theorem allowedTriple_neg_witness' : ¬ AllowedTriple (0, 1, 5) := by
  unfold AllowedTriple; decide

/-- The positive witness `(1, 1, 1)` gives a nonempty index type. -/
theorem tripleIdx_nonempty : Nonempty TripleIdx :=
  ⟨⟨(1, 1, 1), allowedTriple_pos_witness⟩⟩

end HopfInvariantOne.Specs.TripleIndex
