import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Specs.SubCobarStepQn
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.Main

open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn

theorem verify_m2e5c5_h3_indep : AdamsStepH3Indep :=
  HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H3Indep.step_h3_indep
