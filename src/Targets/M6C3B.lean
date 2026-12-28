import HopfInvariantOne.Specs.RPInf
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Stabilize.StepStab.Main

open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.SingularCohomology

theorem verify_m6c3b :
    ∀ (m j : ℕ), j < m →
      ∀ (f : C(RPFin m, RPFin (m + 1))),
        (rpFinToInf (m + 1)).comp f = rpFinToInf m →
        Function.Bijective (cohomologyMap f j) :=
  HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Stabilize.StepStab.step_stabilization
