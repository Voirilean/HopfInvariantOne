import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex
import HopfInvariantOne.Impl.ExtCobar.Part3Nonzero

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex

theorem verify_m2e3_nonzero :
    ∀ t : TripleIdx, tripleClass t ≠ 0 :=
  HopfInvariantOne.Impl.ExtCobar.Part3Nonzero.theorem_nonzero
