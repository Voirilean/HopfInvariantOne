import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Impl.ExtCobar.Part3Rel2

open HopfInvariantOne.Specs.CobarComplex

theorem verify_m2e2_rel2 :
    ∀ i : ℕ,
      cobarCup 1 2 (hClass (i + 2)) (cobarCup 1 1 (hClass (i + 2)) (hClass i)) = 0 :=
  HopfInvariantOne.Impl.ExtCobar.Part3Rel2.theorem_rel2
