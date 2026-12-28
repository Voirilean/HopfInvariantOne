import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Impl.ExtCobar.Part2
import Mathlib.LinearAlgebra.Dimension.Finrank

open HopfInvariantOne.Specs.CobarComplex

theorem verify_m2d_part2 :
    (∀ i : ℕ, cobarCup 1 1 (hClass (i + 1)) (hClass i) = 0) ∧
    LinearIndependent (ZMod 2)
      (fun p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 } =>
        cobarCup 1 1 (hClass p.1.2) (hClass p.1.1)) ∧
    Submodule.span (ZMod 2)
      (Set.range (fun p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 } =>
        cobarCup 1 1 (hClass p.1.2) (hClass p.1.1))) = ⊤ :=
  HopfInvariantOne.Impl.ExtCobar.Part2.theorem_2_5_1_part2
