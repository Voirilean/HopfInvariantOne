import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SteenrodSquares.Main

/-!
# Adams' conclusion for exponents that are not powers of two (`M9`)

This module is the *reduction layer* assembling milestone `M9`
(*Adams Theorem 1.1.1(d): exclude non-powers of two from H-space spheres*,
J. F. Adams, *On the non-existence of elements of Hopf invariant one*,
Ann. of Math. 72 (1960), §1.2 and Theorem 1.1.1(d), pp. 20–22) from the two
already completed milestones `M3` and `M4`:

| milestone | provides |
| --- | --- |
| `M3` | `hopf_construction_reduction`: if `S^{n-1}` is an H-space (`n ≥ 2`), there are `f : S^{2n-1} → S^n` and `u ∈ H^n(C_f; ℤ₂)` with `u ⌣ u ≠ 0` |
| `M4` | `steenrodSquaresStatement`: Steenrod squares `Sq^k` with the standard axioms (in particular `Sq^{deg} x = x ⌣ x`) and Adem's vanishing theorem `Sq^n(u) = 0` for `n ≠ 2^r` on two-cell complexes |

No new mathematics happens here: if `n ≥ 2` is not a power of `2` and `S^{n-1}` were an
H-space, `M3` would supply a two-cell complex `C_f = S^n ∪_f E^{2n}` and a class
`u ∈ H^n(C_f; ℤ₂)` with `u ⌣ u ≠ 0`. Adem's theorem (`M4`) gives `Sq^n(u) = 0`, while
the top-square axiom gives `Sq^n(u) = u ⌣ u ≠ 0` — a contradiction. Hence `S^{n-1}` is
not an H-space. This is the non-power-of-two branch of Adams' Theorem 1.1.1; the
remaining power-of-two cases are deliberately left for a later wave.
-/

namespace HopfInvariantOne.Impl.AdamsConclusion.Main

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares

/-- **Adams, Theorem 1.1.1(d) (non-power-of-two branch)**: for every `n ≥ 2` which is
not a power of `2`, the sphere `S^{n-1}` is not an H-space. -/
theorem no_hspace_non_power_of_two :
    ∀ n : ℕ, 2 ≤ n → (∀ r : ℕ, n ≠ 2 ^ r) →
      ¬ HopfInvariantOne.Specs.HopfInvariantOneGoal.IsHSpace
        (HopfInvariantOne.Specs.HopfInvariantOneGoal.Sphere (n - 1)) := by
  intro n hn hpow h
  -- Steenrod squares with all standard axioms and Adem's vanishing theorem (`M4`).
  obtain ⟨S, hSax, adem⟩ :=
    HopfInvariantOne.Impl.SteenrodSquares.Main.steenrodSquaresStatement
  -- The Hopf construction reduction (`M3`).
  obtain ⟨f, u, huu⟩ :=
    HopfInvariantOne.Impl.Cohomology.Main.hopf_construction_reduction n hn h
  -- Adem's vanishing theorem applies to the two-cell complex `C_f` with `m = n`.
  have hsq : S.sq n n u = 0 := by
    have hgen : ∀ k : ℕ, n + n - 1 = k →
        ∀ (g : C(Sphere k, Sphere n)) (v : SingCohomology (MappingCone g) n),
          S.sq n n v = 0 := by
      intro k hk g v
      subst hk
      exact adem n (by omega) hpow n (by omega) g v
    exact hgen _ (by omega) f u
  -- The top-square axiom turns this into `u ⌣ u = 0`, contradicting `M3`.
  rw [hSax.sq_degree_eq_cup n u] at hsq
  exact huu hsq

end HopfInvariantOne.Impl.AdamsConclusion.Main
