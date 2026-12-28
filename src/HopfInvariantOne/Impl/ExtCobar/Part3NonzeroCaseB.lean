import HopfInvariantOne.Specs.CobarComplex
import HopfInvariantOne.Specs.TripleIndex
import HopfInvariantOne.Specs.SubCobarAdams
import HopfInvariantOne.Impl.ExtCobar.SubCobarExhaustion
import HopfInvariantOne.Impl.ExtCobar.TripleCocycleRep
import HopfInvariantOne.Impl.ExtCobar.SubCobarAllQn

namespace HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseB

open HopfInvariantOne.Specs.CobarComplex
open HopfInvariantOne.Specs.TripleIndex
open HopfInvariantOne.Specs.SubCobarAdams
open HopfInvariantOne.Impl.ExtCobar.SubCobarExhaustion
open HopfInvariantOne.Impl.ExtCobar.TripleCocycleRep
open HopfInvariantOne.Impl.ExtCobar.SubCobarAllQn

theorem theorem_caseB :
    ∀ t : TripleIdx, t.1.2.1 = t.1.1 + 2 → tripleClass t ≠ 0 := by
  intro t _ hzero
  rw [theorem_tripleCocycleRep t] at hzero
  have hmem :
      (⟨hTripleCocycle t.1.1 t.1.2.1 t.1.2.2,
        hTripleCocycle_isCocycle t.1.1 t.1.2.1 t.1.2.2⟩ : LinearMap.ker (cobarDiff 3)) ∈
        LinearMap.range (cobarDiffToKer 2) :=
    (Submodule.Quotient.mk_eq_zero _).mp hzero
  rcases hmem with ⟨u, hu⟩
  have hdiff : cobarDiff 2 u = hTripleCocycle t.1.1 t.1.2.1 t.1.2.2 :=
    congrArg Subtype.val hu
  rcases theorem_exhaustion u with ⟨n, hn, hu_sub⟩
  have hinv := theorem_all_qn n hn
  have hind := hinv.h3_indep {AdamsH3Idx.triple t} (Finset.singleton_nonempty _)
  apply hind
  refine ⟨u, hu_sub, ?_⟩
  simpa [adamsH3Cocycle] using hdiff

end HopfInvariantOne.Impl.ExtCobar.Part3NonzeroCaseB
