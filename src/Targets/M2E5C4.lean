import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Specs.SubCobarStepQn
import HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span.Main

open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Specs.SubCobarStepQn

theorem verify_m2e5c4_h2_span : AdamsStepH2Span :=
  HopfInvariantOne.Impl.ExtCobar.SubCobarStep.H2Span.step_h2_span
