import HopfInvariantOne.Specs.HopfInvariantOneGoal
import HopfInvariantOne.Specs.PowerOfTwoDecomposability
import HopfInvariantOne.Specs.SteenrodSquares
import HopfInvariantOne.Impl.Cohomology.Main
import HopfInvariantOne.Impl.SteenrodSquares.Main
import HopfInvariantOne.Impl.SecondaryOps.Main

/-!
# Adams Theorem 1.1.1 (power-of-two branch, `n = 2^r ≥ 16`, Milestone `M11`)

Assembles the power-of-two branch of J. F. Adams,
*On the non-existence of elements of Hopf invariant one*, Ann. of Math. **72** (1960),
§1.1–1.2 and Theorem 1.1.1, pp. 20–22, from the completed milestones `M3`, `M4`, and `M10`:

* `M3` (`hopf_construction_reduction`, `two_cell_mappingCone_cohomology`): if `S^{n-1}` is an
  H-space (`n ≥ 2`), there exist `f : S^{2n-1} → S^n` and `u ∈ H^n(C_f; ℤ₂)` with `u ⌣ u ≠ 0`,
  and all intermediate cohomology groups `H^{n+t}(C_f; ℤ₂)` (`0 < t < n`) are trivial.
* `M4` (`steenrodSquaresStatement`): existence of mod 2 Steenrod squares `S` satisfying
  `SteenrodSquaresAxioms S` (in particular `Sq^n u = u ⌣ u`).
* `M10` (`secondaryOperationDecomposability`): for every `k ≥ 3`, `Sq^{2^{k+1}} u = 0` whenever
  all intermediate cohomology groups `H^{m+t}(X; ℤ₂)` (`0 < t < 2^{k+1}`) vanish.

Combining these for `n = 2^r ≥ 16` (so `k = r - 1 ≥ 3` and `n = 2^{k+1}`) yields
`u ⌣ u = Sq^{2^{k+1}} u = 0`, contradicting `u ⌣ u ≠ 0`.
-/

namespace HopfInvariantOne.Impl.AdamsFinal.Main

open HopfInvariantOne.Specs.HopfInvariantOneGoal
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.SteenrodSquares
open HopfInvariantOne.Specs.PowerOfTwoDecomposability

/-- **Adams, Theorem 1.1.1 (power-of-two branch, `r ≥ 4`)**: for every `n = 2^r ≥ 16`,
the sphere `S^{n-1}` is not an H-space. -/
theorem hopfInvariantOnePowerOfTwo : HopfInvariantOnePowerOfTwoStatement := by
  intro n hn ⟨r, hr⟩ hHSpace
  have hr4 : 4 ≤ r := by
    by_contra hlt
    have hpow : 2 ^ r ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set k : ℕ := r - 1
  have hk3 : 3 ≤ k := by omega
  have hneq : n = 2 ^ (k + 1) := by
    rw [hr]
    congr 1
    omega
  subst hneq
  -- Steenrod squares satisfying all standard axioms (`M4`).
  obtain ⟨S, hSax, _⟩ :=
    HopfInvariantOne.Impl.SteenrodSquares.Main.steenrodSquaresStatement
  -- Secondary-operation decomposability of `Sq^{2^{k+1}}` for `k ≥ 3` (`M10`).
  have hdecomp : PowerOfTwoDecomposable S :=
    HopfInvariantOne.Impl.SecondaryOps.Main.secondaryOperationDecomposability S hSax
  -- Hopf construction reduction (`M3`): two-cell complex `C_f` with `u ⌣ u ≠ 0`.
  obtain ⟨f, u, huu⟩ :=
    HopfInvariantOne.Impl.Cohomology.Main.hopf_construction_reduction (2 ^ (k + 1)) (by omega) hHSpace
  -- Intermediate cohomology of `C_f = S^{2^{k+1}} ∪_f E^{2 · 2^{k+1}}` vanishes (`M3`).
  have htriv : ∀ t : ℕ, 0 < t → t < 2 ^ (k + 1) →
      Subsingleton (SingCohomology (MappingCone f) (2 ^ (k + 1) + t)) := by
    intro t htpos htlt
    have hgen : ∀ d : ℕ, 2 ^ (k + 1) + 2 ^ (k + 1) - 1 = d →
        ∀ g : C(Sphere d, Sphere (2 ^ (k + 1))),
          Subsingleton (SingCohomology (MappingCone g) (2 ^ (k + 1) + t)) := by
      intro d hd g
      subst hd
      exact (HopfInvariantOne.Impl.Cohomology.Main.two_cell_mappingCone_cohomology
        (2 ^ (k + 1)) (2 ^ (k + 1)) (by omega) (by omega) g (2 ^ (k + 1) + t)).2
        (by omega) (by omega) (by omega)
    exact hgen (2 * 2 ^ (k + 1) - 1) (by omega) f
  -- Apply `M10` to get `Sq^{2^{k+1}} u = 0`, contradicting `Sq^n u = u ⌣ u ≠ 0`.
  have hsq : S.sq (2 ^ (k + 1)) (2 ^ (k + 1)) u = 0 :=
    hdecomp k hk3 (MappingCone f) (2 ^ (k + 1)) (by omega) u htriv
  rw [hSax.sq_degree_eq_cup (2 ^ (k + 1)) u] at hsq
  exact huu hsq

end HopfInvariantOne.Impl.AdamsFinal.Main
