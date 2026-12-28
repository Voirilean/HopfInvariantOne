import HopfInvariantOne.Specs.CupCommAux
import HopfInvariantOne.Specs.ReversePrism
import HopfInvariantOne.Impl.Cohomology.CupComm.PrismDegreeOne
import HopfInvariantOne.Impl.Cohomology.CupComm.PrismHigher

/-!
# Reduction of `M3E2` to the degree-1 and higher-degree reverse-prism identities
-/

namespace HopfInvariantOne.Impl.Cohomology.CupComm.PrismHomotopy

open HopfInvariantOne.Specs.CupCommAux
open HopfInvariantOne.Specs.ReversePrism
open HopfInvariantOne.Specs.SingularCohomology

/-- Assemble `ReverseHomotopyBundle` from the two degree blocks. -/
theorem bundle : ReverseHomotopyBundle where
  homotopy := by
    intro X _
    refine ⟨reversePrismOp, ?_⟩
    intro n φ
    cases n with
    | zero =>
        exact HopfInvariantOne.Impl.Cohomology.CupComm.PrismDegreeOne.identity φ
    | succ n =>
        exact HopfInvariantOne.Impl.Cohomology.CupComm.PrismHigher.identity n φ

end HopfInvariantOne.Impl.Cohomology.CupComm.PrismHomotopy
