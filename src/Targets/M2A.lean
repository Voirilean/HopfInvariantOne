import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Impl.ExtCobar.Part0
import Mathlib.LinearAlgebra.Dimension.Finrank

open HopfInvariantOne.Specs.CobarComplex

theorem verify_m2a_part0 :
    LinearIndependent (ZMod 2) (fun _ : Unit => cobarOne) ∧
    Submodule.span (ZMod 2) ({cobarOne} : Set (CobarCohomology 0)) = ⊤ :=
  HopfInvariantOne.Impl.ExtCobar.Part0.theorem_2_5_1_part0
