import HopfInvariantOne.Specs.RPInf
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Stabilize.Main

open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.SingularCohomology

theorem verify_m6c3 :
    ∀ (n k : ℕ), k < n →
      Function.Bijective (cohomologyMap (rpFinToInf n) k) :=
  HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Stabilize.stabilize_theorem
