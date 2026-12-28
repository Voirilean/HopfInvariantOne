import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex
import HopfInvariantOne.Impl.ExtCobar.Part3Separation

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex

theorem verify_m2e5_separation :
    ∀ s t : TripleIdx, s ≠ t → tripleWeight s = tripleWeight t →
      tripleClass s ≠ tripleClass t :=
  HopfInvariantOne.Impl.ExtCobar.Part3Separation.theorem_separation
