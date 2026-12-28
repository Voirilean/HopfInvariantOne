import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex
import HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseA

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex

theorem verify_m2e3a :
    ∀ t : TripleIdx, t.1.2.1 = t.1.1 → tripleClass t ≠ 0 :=
  HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseA.theorem_caseA
