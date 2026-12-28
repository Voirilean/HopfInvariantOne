import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Specs.SubCobarStepQn
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.Cocycles.Main
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H1H2Indep.Main
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.Relations.Main
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span.Main
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.Main

/-!
# Reduction of the Adams §2.5 inductive step `Q_n → Q_{n+1}`

Assembles `AdamsQnInvariant (n + 1)` from the five flat children of `M2E5C`,
following Adams (1960), Lemmas 2.5.2–2.5.6 (pp. 45–49).
-/

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarStepQn

open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn

/-- Adams (1960), Lemmas 2.5.2–2.5.6: the inductive step
`AdamsQnInvariant n → AdamsQnInvariant (n + 1)` for every `n ≥ 1`. -/
theorem theorem_step_qn :
    ∀ n : ℕ, 1 ≤ n → AdamsQnInvariant n → AdamsQnInvariant (n + 1) := by
  intro n hn hInv
  have hCoc : AdamsTransgressiveCocycles :=
    HopfInvariantOne.Impl.ExtCobar.SubCobarStep.Cocycles.adams_transgressive_cocycles
  have hRel : AdamsQnRelations :=
    HopfInvariantOne.Impl.ExtCobar.SubCobarStep.Relations.adams_qn_relations
  have h12 :=
    HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H1H2Indep.step_h1_h2_indep
      n hn hInv hCoc
  have h2s :=
    HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span.step_h2_span
      n hn hInv hCoc hRel
  have h3i :=
    HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.step_h3_indep
      n hn hInv hCoc hRel
  exact
    { h1_span := h12.1
      h2_span := h2s
      h2_indep := h12.2
      h3_indep := h3i }

end HopfInvariantOne.Impl.ExtCobar.SubCobarStepQn
