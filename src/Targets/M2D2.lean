import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Impl.ExtCobar.Part2LinInd
import Mathlib.LinearAlgebra.Dimension.Finrank

open HopfInvariantOne.Specs.CobarComplex

theorem verify_m2d_linearIndependent
    (h : ∀ p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 },
      cobarCup 1 1 (hClass p.1.2) (hClass p.1.1) ≠ 0) :
    LinearIndependent (ZMod 2)
      (fun p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≠ p.1 + 1 } =>
        cobarCup 1 1 (hClass p.1.2) (hClass p.1.1)) :=
  HopfInvariantOne.Impl.ExtCobar.Part2LinInd.linearIndependent_of_nonvanishing h
