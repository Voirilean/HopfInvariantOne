import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Impl.ExtCobar.Part3Rel1

open HopfInvariantOne.Specs.CobarComplex

theorem verify_m2e1_rel1 :
    ∀ i : ℕ,
      cobarCup 1 2 (hClass (i + 2)) (cobarCup 1 1 (hClass i) (hClass i)) =
      cobarCup 1 2 (hClass (i + 1)) (cobarCup 1 1 (hClass (i + 1)) (hClass (i + 1))) :=
  HopfInvariantOne.Impl.ExtCobar.Part3Rel1.theorem_rel1
