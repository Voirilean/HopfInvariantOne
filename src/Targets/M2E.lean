import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Impl.ExtCobar.Part3
import Mathlib.LinearAlgebra.Dimension.Finrank

open HopfInvariantOne.Specs.CobarComplex

theorem verify_m2e_part3 :
    (∀ i : ℕ,
      cobarCup 1 2 (hClass (i + 2)) (cobarCup 1 1 (hClass i) (hClass i)) =
      cobarCup 1 2 (hClass (i + 1)) (cobarCup 1 1 (hClass (i + 1)) (hClass (i + 1)))) ∧
    (∀ i : ℕ,
      cobarCup 1 2 (hClass (i + 2)) (cobarCup 1 1 (hClass (i + 2)) (hClass i)) = 0) ∧
    LinearIndependent (ZMod 2)
      (fun t : { t : ℕ × ℕ × ℕ //
          t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
          t.2.1 ≠ t.1 + 1 ∧ t.2.2 ≠ t.2.1 + 1 ∧
          ¬ (t.2.1 = t.1 ∧ t.2.2 = t.1 + 2) ∧
          ¬ (t.2.1 = t.1 + 2 ∧ t.2.2 = t.1 + 2) } =>
        cobarCup 1 2 (hClass t.1.2.2) (cobarCup 1 1 (hClass t.1.2.1) (hClass t.1.1))) ∧
    (∀ k : ℕ, 3 ≤ k →
      cobarCup 1 2 (hClass k) (cobarCup 1 1 (hClass k) (hClass 0)) ≠ 0) :=
  HopfInvariantOne.Impl.ExtCobar.Part3.theorem_2_5_1_part3
