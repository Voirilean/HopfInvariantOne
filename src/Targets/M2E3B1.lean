import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex
import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Impl.ExtCobar.TripleCocycleRep

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex
open HopfInvariantOne.Specs.SubCobarAdams

theorem verify_m2e3b1_tripleCocycleRep :
    ∀ t : TripleIdx,
      tripleClass t =
        toCobarClass 3
          ⟨hTripleCocycle t.1.1 t.1.2.1 t.1.2.2,
           hTripleCocycle_isCocycle t.1.1 t.1.2.1 t.1.2.2⟩ :=
  HopfInvariantOne.Impl.ExtCobar.TripleCocycleRep.theorem_tripleCocycleRep
