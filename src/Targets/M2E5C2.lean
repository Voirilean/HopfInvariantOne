import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Specs.SubCobarStepQn
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H1H2Indep.Main

open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn

theorem verify_m2e5c2_h1_h2_indep : AdamsStepH1H2Indep :=
  HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H1H2Indep.step_h1_h2_indep
