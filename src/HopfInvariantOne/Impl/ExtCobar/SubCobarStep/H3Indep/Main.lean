import HopfInvariantOne.Specs.SubCobarStepQn
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.NoF
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.NoGH
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.Triples

/-!
# Linear independence in `H³(Q_{n+1})` (`M2E5C5`)

Combines the three stages of Adams (1960), Lemmas 2.5.5–2.5.6(i):
1. `NoF.step_h3_no_f` eliminates all `f_{n+1, i}` terms via the symmetric `E₂^{2,1}` functional.
2. `NoGH.step_h3_no_gh_surviving` eliminates all surviving `g_{n+1, j} h_i` terms (`2 ≤ n ∨ i ≠ j + 1`)
   via the `E₂^{1,2}` projection into `H²(Q_{n+1})`.
3. `Triples.step_h3_triples` descends the remaining triple-product (and `n = 1` `g_{2, j} h_{j+1}`)
   relation from `subCobar2 (n + 1)` to `subCobar2 n` via `Descent.subCobar2_descent` and concludes
   using `AdamsQnInvariant n` and (for `n = 1`) the polynomial functional `phi3` on `Q₁`.
-/

open scoped TensorProduct

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn

/-- Adams (1960), Lemmas 2.5.5–2.5.6(i) (pp. 48–49): linear independence in `H³(Q_{n+1})`
of `{f_{n+1, i}}`, `{g_{n+1, j} h_i | j ≠ i + 1}`, and the surviving triple products. -/
theorem step_h3_indep : AdamsStepH3Indep := by
  intro n hn hQn hTrans hRel s hs hmem
  rcases hmem with ⟨w, hw, heq⟩
  have hnoF : ∀ i : ℕ, AdamsH3Idx.f i ∉ s :=
    NoF.step_h3_no_f n hn s w hw heq.symm
  have hnoGH : ∀ j i : ℕ, ∀ hne : j ≠ i + 1, (2 ≤ n ∨ i ≠ j + 1) →
      AdamsH3Idx.gh j i hne ∉ s :=
    NoGH.step_h3_no_gh_surviving n hn hQn hTrans hRel s w hw hnoF heq.symm
  exact Triples.step_h3_triples n hn hQn hTrans hRel s hs w hw hnoF hnoGH heq.symm

end HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep
