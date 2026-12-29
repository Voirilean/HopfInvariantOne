import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Specs.HopfInvariantOneGoal

/-!
# Decomposability of the Steenrod square `Sq^{2^{k+1}}` for `k ≥ 3`

Formal statement of the output of Chapters 3 and 4 of J. F. Adams,
*On the non-existence of elements of Hopf invariant one*, Ann. of Math. **72** (1960),
20–104.

Adams proves (Adams 1960, §1.2, p. 22, and Theorem 4.6.1, p. 99): for `k ≥ 3`,
`Sq^{2^{k+1}}` is decomposable in terms of secondary cohomology operations
`Φ_{i,j}` (`0 ≤ i ≤ j ≤ k`, `j ≠ i + 1`) associated with the relations of the
minimal resolution of `ℤ₂` over the mod 2 Steenrod algebra `A`
(Adams, Theorems 3.6.1–3.6.2, 3.7.1–3.7.2, 3.9.4, 4.3.1–4.3.4, 4.4.1, 4.5.1).

The consequence needed for the Hopf invariant one theorem (§1.2, p. 22) is:
if `u ∈ H^m(X; ℤ₂)` is a class whose intermediate cohomology groups
`H^{m+t}(X; ℤ₂)`, `0 < t < 2^{k+1}`, are trivial (in particular, if
`Sq^{2^r} u = 0` for `0 ≤ r ≤ k` and `X` is a two-cell complex
`S^m ∪_f E^{m + 2^{k+1}}`), then `Sq^{2^{k+1}} u = 0`.
-/

namespace HopfInvariantOne.Specs.PowerOfTwoDecomposability

open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.HopfInvariantOneGoal

/-- Adams 1960, §1.2 and Theorem 4.6.1: for `k ≥ 3`, the square `Sq^{2^{k+1}}` vanishes on
classes `u ∈ H^m(X; ℤ₂)` whose intermediate cohomology groups `H^{m+t}(X; ℤ₂)`,
`0 < t < 2^{k+1}`, are trivial. -/
def PowerOfTwoDecomposable (S : SteenrodSquareOperations) : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    ∀ (X : Type) [TopologicalSpace X] (m : ℕ), 1 ≤ m →
      ∀ (u : SingCohomology X m),
        (∀ t : ℕ, 0 < t → t < 2 ^ (k + 1) → Subsingleton (SingCohomology X (m + t))) →
        S.sq (2 ^ (k + 1)) m u = 0

/-- The Chapter 3–4 statement of Adams 1960: every family of mod 2 Steenrod square
operations satisfying the Steenrod square axioms satisfies the decomposability property
`PowerOfTwoDecomposable`. -/
def SecondaryOperationDecomposabilityStatement : Prop :=
  ∀ S : SteenrodSquareOperations, SteenrodSquaresAxioms S → PowerOfTwoDecomposable S

/-- Adams 1960, Theorem 1.1.1 (power-of-two branch, `r ≥ 4`): for `n = 2^r ≥ 16` the
sphere `S^{n-1}` is not an H-space. -/
def HopfInvariantOnePowerOfTwoStatement : Prop :=
  ∀ n : ℕ, 16 ≤ n → (∃ r : ℕ, n = 2 ^ r) → ¬ IsHSpace (Sphere (n - 1))

/-- Positive witness (non-vacuity): the identically zero family of operations satisfies
`PowerOfTwoDecomposable`. -/
theorem powerOfTwoDecomposable_zeroOps : PowerOfTwoDecomposable zeroOps := by
  intro k hk X hX m hm u hu
  rfl

/-- Negative witness (non-triviality of the Steenrod square hypotheses): the zero family of
operations does not satisfy the Steenrod square axioms, so the hypothesis
`SteenrodSquaresAxioms S` in `SecondaryOperationDecomposabilityStatement` is not vacuous. -/
theorem zeroOps_not_steenrodSquaresAxioms : ¬ SteenrodSquaresAxioms zeroOps :=
  zeroOps_not_axioms

end HopfInvariantOne.Specs.PowerOfTwoDecomposability
