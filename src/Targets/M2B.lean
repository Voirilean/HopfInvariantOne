import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Impl.ExtCobar.Part1
import Mathlib.LinearAlgebra.Dimension.Finrank

open HopfInvariantOne.Specs.CobarComplex

theorem verify_m2b_part1 :
    LinearIndependent (ZMod 2) hClass ∧
    Submodule.span (ZMod 2) (Set.range hClass) = ⊤ :=
  HopfInvariantOne.Impl.ExtCobar.Part1.theorem_2_5_1_part1
