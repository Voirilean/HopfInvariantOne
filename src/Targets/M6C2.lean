import HopfInvariantOne.Specs.RPInf
import HopfInvariantOne.Specs.SingularCohomology
import HopfInvariantOne.Specs.ProjectiveSpaces
import HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Pow.Main

open HopfInvariantOne.Specs.RPInf
open HopfInvariantOne.Specs.SingularCohomology
open HopfInvariantOne.Specs.ProjectiveSpaces

theorem verify_m6c2 :
    ∀ (n t : ℕ), 1 ≤ n → t ≤ n →
      ∀ y : SingCohomology (RPFin n) 1, y ≠ 0 → cupPowOdd y t ≠ 0 :=
  HopfInvariantOne.Impl.ProjectiveSpaces.RPInf.Pow.pow_theorem
