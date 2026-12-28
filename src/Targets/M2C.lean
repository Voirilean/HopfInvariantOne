import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Impl.ExtCobar.PartComm
import Mathlib.LinearAlgebra.Dimension.Finrank

open HopfInvariantOne.Specs.CobarComplex

theorem verify_m2c_cobarCup_h_comm (i j : ℕ) :
    cobarCup 1 1 (hClass j) (hClass i) = cobarCup 1 1 (hClass i) (hClass j) :=
  HopfInvariantOne.Impl.ExtCobar.PartComm.cobarCup_h_comm i j
