import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Impl.AdamsConclusion.Main
import HopfInvariantOne.Impl.AdamsFinal.Main

/-!
# Adams Theorem 1.1.1(a): The Hopf Invariant One Theorem (`TERMINAL`)

Final assembly of J. F. Adams,
*On the non-existence of elements of Hopf invariant one*,
Annals of Mathematics **72** (1960), Theorem 1.1.1(a), p. 20:

> For every `n ≥ 1`, if the unit sphere `S^{n-1}` admits an H-space structure
> (a continuous product with two-sided unit), then `n ∈ {1, 2, 4, 8}`.

This module combines the two completed branches of Adams's proof:
* `M9` (`HopfInvariantOne.Impl.AdamsConclusion.Main.no_hspace_non_power_of_two`):
  for every `n ≥ 2` not a power of `2`, `S^{n-1}` is not an H-space (via the Hopf
  construction `M3` and Adem's decomposability theorem `M4`).
* `M11` (`HopfInvariantOne.Impl.AdamsFinal.Main.hopfInvariantOnePowerOfTwo`):
  for every `n = 2^r ≥ 16`, `S^{n-1}` is not an H-space (via the Hopf construction
  `M3`, Steenrod squares `M4`, and secondary cohomology operation decomposability
  `M10` built on the algebraic/topological milestones `M1`, `M2`, `M6`, `M7`, `M8`).

Hence any `n ≥ 1` with `IsHSpace (Sphere (n - 1))` must be a power of `2` strictly
less than `16`, leaving only `n = 1, 2, 4, 8`.
-/

namespace HopfInvariantOne.Impl.MainTheorem.Main

open HopfInvariantOne.Specs.HopfInvariantOneGoal

/-- **Adams, Theorem 1.1.1(a) (Hopf Invariant One Theorem)**: for every `n ≥ 1`,
if the sphere `S^{n-1}` is an H-space, then `n = 1`, `2`, `4`, or `8`. -/
theorem hopfInvariantOneHSpace : HopfInvariantOneHSpaceStatement := by
  intro n hn hHSpace
  by_cases h1 : n = 1
  · exact Or.inl h1
  · by_cases hpow : ∃ r : ℕ, n = 2 ^ r
    · rcases hpow with ⟨r, hr⟩
      by_cases hr4 : 4 ≤ r
      · have h16 : 16 ≤ n := by
          rw [hr]
          exact Nat.le_trans (show 16 ≤ 2 ^ 4 by decide) (Nat.pow_le_pow_right (by decide) hr4)
        exact False.elim
          (HopfInvariantOne.Impl.AdamsFinal.Main.hopfInvariantOnePowerOfTwo n h16 ⟨r, hr⟩ hHSpace)
      · have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl
        · exact Or.inl hr
        · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr (Or.inl hr))
        · exact Or.inr (Or.inr (Or.inr hr))
    · have hnotpow : ∀ r : ℕ, n ≠ 2 ^ r := fun r hr => hpow ⟨r, hr⟩
      exact False.elim
        (HopfInvariantOne.Impl.AdamsConclusion.Main.no_hspace_non_power_of_two n (by omega) hnotpow hHSpace)

end HopfInvariantOne.Impl.MainTheorem.Main
