import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Impl.ExtCobar.SubCobarBaseQ1
import HopfInvariantOne.Impl.ExtCobar.SubCobarStepQn

/-!
# All-n Adams §2.5 Invariant `AdamsQnInvariant n` (`M2E3B2`)

Combines the base case `AdamsQnInvariant 1` (`M2E5B`) and the inductive step
`AdamsQnInvariant n → AdamsQnInvariant (n + 1)` (`M2E5C`) by induction on `n ≥ 1`.
-/

namespace HopfInvariantOne.Impl.ExtCobar.SubCobarAllQn

open HopfInvariantOne.Specs.SubCobarAdams

/-- Adams (1960), §2.5, Lemmas 2.5.3 & 2.5.6: `AdamsQnInvariant n` holds for all `n ≥ 1`. -/
theorem theorem_all_qn : ∀ n : ℕ, 1 ≤ n → AdamsQnInvariant n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      exact HopfInvariantOne.Impl.ExtCobar.SubCobarBaseQ1.theorem_base_q1
    | succ k =>
      exact HopfInvariantOne.Impl.ExtCobar.SubCobarStepQn.theorem_step_qn
        (k + 1) (Nat.succ_pos k) (ih (Nat.succ_pos k))

end HopfInvariantOne.Impl.ExtCobar.SubCobarAllQn
