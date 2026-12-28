import HopfInvariantOne.Specs.CohomologyBundles
import HopfInvariantOne.Impl.Cohomology.CupComm.ReverseChain
import HopfInvariantOne.Impl.Cohomology.CupComm.PrismHomotopy
import HopfInvariantOne.Impl.Cohomology.CupComm.CupReverse
import HopfInvariantOne.Impl.Cohomology.CupComm.Descent

/-!
# Graded commutativity of the mod 2 cup product (Card `M3E`)

Reduction of `CupCommBundle` from the four flat children `M3E1`–`M3E4`,
following A. Hatcher, *Algebraic Topology*, §3.2, Theorem 3.11, over `ℤ₂`.
-/

namespace HopfInvariantOne.Impl.Cohomology.CupComm

/-- Card `M3E`: graded commutativity of the Alexander–Whitney cup product
on mod 2 singular cohomology. -/
theorem bundle : HopfInvariantOne.Specs.CohomologyBundles.CupCommBundle :=
  Descent.bundle ReverseChain.bundle PrismHomotopy.bundle CupReverse.bundle

end HopfInvariantOne.Impl.Cohomology.CupComm
