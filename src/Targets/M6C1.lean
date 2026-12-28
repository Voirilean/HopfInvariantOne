import HopfInvariantOne.Specs.RPInf
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.Main

open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.SingularCohomology

theorem verify_m6c1 :
    ∀ (n k : ℕ), k ≤ n →
      Module.finrank (ZMod 2) (SingCohomology (RPFin n) k) = 1 :=
  HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Finrank.finrank_theorem
