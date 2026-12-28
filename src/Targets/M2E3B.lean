import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex
import HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseB

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex

theorem verify_m2e3b :
    ∀ t : TripleIdx, t.1.2.1 = t.1.1 + 2 → tripleClass t ≠ 0 :=
  HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseB.theorem_caseB
