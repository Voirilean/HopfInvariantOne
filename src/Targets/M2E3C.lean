import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex
import HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseC

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex

theorem verify_m2e3c :
    ∀ t : TripleIdx, t.1.1 + 3 ≤ t.1.2.1 → tripleClass t ≠ 0 :=
  HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseC.theorem_caseC
